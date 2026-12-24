import OMAStatements.S_mo_286695
import Mathlib

/-!
# Disproof of `OMA.S_mo_286695.main`: skew-primitives are not detected by `Rep(H)`

We construct, over any algebraically closed field `k` of characteristic zero (instantiated as
`AlgebraicClosure (ULift.{u} ℚ)` in every universe `u`), two 64-dimensional `k`-Hopf algebras `H`
and `H'` with identical underlying `k`-algebra `k[C₂ × D₈] ⋉ Λ(z, w)`:

* `C₂ × D₈ = ⟨a, r, s | a² = r⁴ = s² = 1, a central, s r s = r³⟩`;
* `Λ(z, w) = ⟨z, w | z² = w² = 0, w z = -z w⟩`;
* `a z = z a`, `a w = w a`, `r z = -z r`, `r w = -w r`, `s z = w s`, `s w = z s`.

On `H`, the elements `a, r, s` are grouplike, `Δ(z) = 1 ⊗ z + z ⊗ r`, and
`Δ(w) = 1 ⊗ w + w ⊗ r³`, so `z` is a nontrivial `(1, r)`-skew-primitive element.

On `H' = H^J`, we twist `H` by the involutive counital Drinfeld 2-cocycle
`J = 2⁻¹ • (1 ⊗ 1 + 1 ⊗ s + a ⊗ 1 - a ⊗ s) ∈ H ⊗[k] H`,
with twisted coproduct `Δ_J(h) = J * Δ(h) * J`, unchanged counit `ε`, and twisted antipode
`S_J(h) = u * S(h) * u` where `u = 2⁻¹ • (1 + s + a - a s)` satisfies `u² = 1`.

1. `H ≃ₐ[k] H'` via `AlgEquiv.refl`.
2. The identity functor `BialgRep k H ⥤ BialgRep k H'` equipped with the monoidal structure
   `μ_{M, N} = pairAction M N J` and `ε = 𝟙` is a `k`-linear strong monoidal equivalence.
3. In `H'`, twisting by `J` destroys all grouplike elements with odd `r`-exponent, leaving only the
   eight grouplikes `a^i r^{2j} s^l` (`i, j, l ∈ {0, 1}`). Using the `Λ(z, w)`-degree and the parity
   of the `r`-exponent, every `(g, h)`-skew-primitive element of `H'` is of the trivial form
   `c • (g - h)`. Hence `H'` admits no nontrivial skew-primitive element (and in particular is not
   isomorphic to `H` as a Hopf algebra).
-/

namespace MO286695Proof

open scoped TensorProduct

universe u

/-! ## 1. The 64-dimensional smash-product algebra `k[C₂ × D₈] ⋉ Λ(z, w)` -/

/-- Elements of `G = C₂ × D₈`: `(ea, er, es)` represents `a^ea r^er s^es`. -/
abbrev Grp := ZMod 2 × ZMod 4 × ZMod 2

/-- Basis monomials of `Λ(z, w)`: `(ez, ew)` represents `z^ez w^ew`. -/
abbrev Ext := Bool × Bool

/-- Basis indices of `H = k[G] ⋉ Λ(z, w)` (64 elements). -/
abbrev Idx := Grp × Ext

/-- Group multiplication on `G = C₂ × D₈`. -/
def grpMul (g₁ g₂ : Grp) : Grp :=
  (g₁.1 + g₂.1, g₁.2.1 + (if g₁.2.2 = 1 then -g₂.2.1 else g₂.2.1), g₁.2.2 + g₂.2.2)

/-- Group identity in `G`. -/
def grpOne : Grp := (0, 0, 0)

/-- Group inverse in `G`. -/
def grpInv (g : Grp) : Grp :=
  (g.1, if g.2.2 = 1 then g.2.1 else -g.2.1, g.2.2)

/-- Parity of `er ∈ ZMod 4` as a `Bool` (`true` iff odd). -/
def oddR (er : ZMod 4) : Bool := decide (er.val % 2 = 1)

private lemma oddR_neg (er : ZMod 4) : oddR (-er) = oddR er := by
  fin_cases er <;> rfl

private lemma oddR_add (x y : ZMod 4) : oddR (x + y) = xor (oddR x) (oddR y) := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma zmod2_add_eq_one (x y : ZMod 2) :
    decide (x + y = 1) = xor (decide (x = 1)) (decide (y = 1)) := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma grpMul_assoc (g₁ g₂ g₃ : Grp) :
    grpMul (grpMul g₁ g₂) g₃ = grpMul g₁ (grpMul g₂ g₃) := by
  rcases g₁ with ⟨a₁, r₁, s₁⟩
  rcases g₂ with ⟨a₂, r₂, s₂⟩
  rcases g₃ with ⟨a₃, r₃, s₃⟩
  simp only [grpMul, Prod.mk.injEq]
  refine ⟨add_assoc a₁ a₂ a₃, ?_, add_assoc s₁ s₂ s₃⟩
  fin_cases s₁ <;> fin_cases s₂
  · change (r₁ + r₂) + r₃ = r₁ + (r₂ + r₃); ring
  · change (r₁ + r₂) + -r₃ = r₁ + (r₂ + -r₃); ring
  · change (r₁ + -r₂) + -r₃ = r₁ + -(r₂ + r₃); ring
  · change (r₁ + -r₂) + r₃ = r₁ + -(r₂ + -r₃); ring

private lemma grpOne_mul (g : Grp) : grpMul grpOne g = g := by
  rcases g with ⟨a, r, s⟩
  simp [grpMul, grpOne]

private lemma grpMul_one (g : Grp) : grpMul g grpOne = g := by
  rcases g with ⟨a, r, s⟩
  simp [grpMul, grpOne]

/-- Signed right conjugation action of `(oddR er, es = 1)` on `Λ(z, w)`:
`e * g = ± g * actE e g`. Returns `(neg, e')`. -/
def actEPair (e : Ext) (ro so : Bool) : Bool × Ext :=
  let s₁ : Bool := ro && xor e.1 e.2
  if so then
    if e.1 && e.2 then (xor s₁ true, (true, true))
    else (s₁, (e.2, e.1))
  else (s₁, e)

def actE (e : Ext) (g : Grp) : Bool × Ext :=
  actEPair e (oddR g.2.1) (decide (g.2.2 = 1))

private lemma actEPair_false (e : Ext) : actEPair e false false = (false, e) := by
  rcases e with ⟨z, w⟩; cases z <;> cases w <;> rfl

private lemma actEPair_comp (e : Ext) (r₁ s₁ r₂ s₂ : Bool) :
    let p := actEPair e r₁ s₁
    let q := actEPair p.2 r₂ s₂
    (xor p.1 q.1, q.2) = actEPair e (xor r₁ r₂) (xor s₁ s₂) := by
  rcases e with ⟨z, w⟩
  cases z <;> cases w <;> cases r₁ <;> cases s₁ <;> cases r₂ <;> cases s₂ <;> rfl

private lemma actE_mul (e : Ext) (g₁ g₂ : Grp) :
    let p := actE e g₁
    let q := actE p.2 g₂
    (xor p.1 q.1, q.2) = actE e (grpMul g₁ g₂) := by
  have hr : oddR (grpMul g₁ g₂).2.1 = xor (oddR g₁.2.1) (oddR g₂.2.1) := by
    simp only [grpMul, oddR_add]
    split_ifs <;> simp [oddR_neg]
  have hs : decide ((grpMul g₁ g₂).2.2 = 1) =
      xor (decide (g₁.2.2 = 1)) (decide (g₂.2.2 = 1)) := zmod2_add_eq_one g₁.2.2 g₂.2.2
  simp only [actE, hr, hs]
  exact actEPair_comp e _ _ _ _

/-- Multiplication of basis monomials in `Λ(z, w)`: `none` for `0`, `some (neg, e)` for `± e`. -/
def extMul (e₁ e₂ : Ext) : Option (Bool × Ext) :=
  if (e₁.1 && e₂.1) || (e₁.2 && e₂.2) then none
  else some (e₁.2 && e₂.1, (xor e₁.1 e₂.1, xor e₁.2 e₂.2))

private lemma extMul_assoc (e₁ e₂ e₃ : Ext) :
    ((extMul e₁ e₂).bind fun p => (extMul p.2 e₃).map fun q => (xor p.1 q.1, q.2)) =
    ((extMul e₂ e₃).bind fun p => (extMul e₁ p.2).map fun q => (xor p.1 q.1, q.2)) := by
  rcases e₁ with ⟨z₁, w₁⟩; rcases e₂ with ⟨z₂, w₂⟩; rcases e₃ with ⟨z₃, w₃⟩
  cases z₁ <;> cases w₁ <;> cases z₂ <;> cases w₂ <;> cases z₃ <;> cases w₃ <;> rfl

private lemma actEPair_extMul (e₁ e₂ : Ext) (ro so : Bool) :
    ((extMul e₁ e₂).map fun p =>
      let q := actEPair p.2 ro so
      (xor p.1 q.1, q.2)) =
    (let p₁ := actEPair e₁ ro so
     let p₂ := actEPair e₂ ro so
     (extMul p₁.2 p₂.2).map fun q => (xor (xor p₁.1 p₂.1) q.1, q.2)) := by
  rcases e₁ with ⟨z₁, w₁⟩; rcases e₂ with ⟨z₂, w₂⟩
  cases z₁ <;> cases w₁ <;> cases z₂ <;> cases w₂ <;> cases ro <;> cases so <;> rfl

/-- Multiplication of two basis elements of `H`. -/
def mulIdx (u v : Idx) : Option (Bool × Idx) :=
  let p := actE u.2 v.1
  (extMul p.2 v.2).map fun q => (xor p.1 q.1, (grpMul u.1 v.1, q.2))

/-- Identity basis element of `H`. -/
def oneIdx : Idx := (grpOne, (false, false))

private lemma oneIdx_mul (u : Idx) : mulIdx oneIdx u = some (false, u) := by
  rcases u with ⟨g, z, w⟩
  simp only [mulIdx, oneIdx, actE, grpOne_mul]
  have : actEPair (false, false) (oddR g.2.1) (decide (g.2.2 = 1)) = (false, (false, false)) := by
    cases oddR g.2.1 <;> cases decide (g.2.2 = 1) <;> rfl
  rw [this]
  cases z <;> cases w <;> rfl

private lemma mul_oneIdx (u : Idx) : mulIdx u oneIdx = some (false, u) := by
  rcases u with ⟨g, z, w⟩
  change (let p := actEPair (z, w) (oddR 0) (decide ((0 : ZMod 2) = 1))
    (extMul p.2 (false, false)).map fun q => (xor p.1 q.1, (grpMul g grpOne, q.2))) = _
  rw [grpMul_one]
  cases z <;> cases w <;> rfl

private lemma mulIdx_assoc (u v w : Idx) :
    ((mulIdx u v).bind fun p => (mulIdx p.2 w).map fun q => (xor p.1 q.1, q.2)) =
    ((mulIdx v w).bind fun p => (mulIdx u p.2).map fun q => (xor p.1 q.1, q.2)) := by
  rcases u with ⟨g₁, e₁⟩; rcases v with ⟨g₂, e₂⟩; rcases w with ⟨g₃, e₃⟩
  have hact := actEPair_extMul (actE e₁ g₂).2 e₂ (oddR g₃.2.1) (decide (g₃.2.2 = 1))
  have hcomp := actE_mul e₁ g₂ g₃
  have h123_2 : (actE e₁ (grpMul g₂ g₃)).2 = (actE (actE e₁ g₂).2 g₃).2 :=
    (congrArg Prod.snd hcomp).symm
  have h123_1 : (actE e₁ (grpMul g₂ g₃)).1 = xor (actE e₁ g₂).1 (actE (actE e₁ g₂).2 g₃).1 :=
    (congrArg Prod.fst hcomp).symm
  have hL : ((mulIdx (g₁, e₁) (g₂, e₂)).bind fun p =>
      (mulIdx p.2 (g₃, e₃)).map fun q => (xor p.1 q.1, q.2)) =
      (((extMul (actE e₁ g₂).2 e₂).map fun x =>
          let r := actEPair x.2 (oddR g₃.2.1) (decide (g₃.2.2 = 1))
          (xor x.1 r.1, r.2)).bind fun y =>
        (extMul y.2 e₃).map fun q =>
          (xor (actE e₁ g₂).1 (xor y.1 q.1), (grpMul g₁ (grpMul g₂ g₃), q.2))) := by
    dsimp only [mulIdx, actE]
    cases extMul (actEPair e₁ (oddR g₂.2.1) (decide (g₂.2.2 = 1))).2 e₂ with
    | none => rfl
    | some x =>
      dsimp only [Option.map_some, Option.bind_some]
      cases extMul (actEPair x.2 (oddR g₃.2.1) (decide (g₃.2.2 = 1))).2 e₃ with
      | none => rfl
      | some q => simp [grpMul_assoc]
  have hR : ((mulIdx (g₂, e₂) (g₃, e₃)).bind fun p =>
      (mulIdx (g₁, e₁) p.2).map fun q => (xor p.1 q.1, q.2)) =
      ((extMul (actE e₂ g₃).2 e₃).bind fun x =>
        (extMul (actE (actE e₁ g₂).2 g₃).2 x.2).map fun q =>
          (xor (xor (actE e₁ g₂).1 (actE (actE e₁ g₂).2 g₃).1)
            (xor (actE e₂ g₃).1 (xor x.1 q.1)), (grpMul g₁ (grpMul g₂ g₃), q.2))) := by
    dsimp only [mulIdx]
    cases extMul (actE e₂ g₃).2 e₃ with
    | none => rfl
    | some x =>
      dsimp only [Option.map_some, Option.bind_some]
      rw [h123_1, h123_2]
      cases extMul (actE (actE e₁ g₂).2 g₃).2 x.2 with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        congr 2
        generalize (actE e₁ g₂).1 = b1
        generalize (actE (actE e₁ g₂).2 g₃).1 = b2
        generalize (actE e₂ g₃).1 = b3
        cases b1 <;> cases b2 <;> cases b3 <;> cases x.1 <;> cases q.1 <;> rfl
  rw [hL, hact, hR]; dsimp only [actE] at *
  generalize (actEPair e₁ (oddR g₂.2.1) (decide (g₂.2.2 = 1))).1 = b1
  generalize (actEPair e₁ (oddR g₂.2.1) (decide (g₂.2.2 = 1))).2 = d1
  generalize actEPair d1 (oddR g₃.2.1) (decide (g₃.2.2 = 1)) = p1
  generalize actEPair e₂ (oddR g₃.2.1) (decide (g₃.2.2 = 1)) = p2
  rcases p1 with ⟨s1, z1, w1⟩; rcases p2 with ⟨s2, z2, w2⟩; rcases e₃ with ⟨z3, w3⟩
  cases b1 <;> cases s1 <;> cases s2 <;>
    cases z1 <;> cases w1 <;> cases z2 <;> cases w2 <;> cases z3 <;> cases w3 <;> rfl

/-- The underlying 64-dimensional `k`-vector space of `H`. -/
structure H (k : Type u) where
  coeff : Idx → k

instance instFunLikeH {k : Type u} : CoeFun (H k) (fun _ => Idx → k) := ⟨H.coeff⟩

private lemma H_ext {k : Type u} {x y : H k} (h : ∀ u : Idx, x u = y u) : x = y := by
  cases x; cases y; congr; exact funext h

instance instAddCommGroupH {k : Type u} [Field k] : AddCommGroup (H k) :=
  let inj : Function.Injective (H.coeff : H k → Idx → k) := fun _ _ h => H_ext (congrFun h)
  letI : Zero (H k) := ⟨⟨0⟩⟩
  letI : Add (H k) := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
  letI : Neg (H k) := ⟨fun x => ⟨-x.coeff⟩⟩
  letI : Sub (H k) := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩
  letI : SMul ℕ (H k) := ⟨fun n x => ⟨n • x.coeff⟩⟩
  letI : SMul ℤ (H k) := ⟨fun n x => ⟨n • x.coeff⟩⟩
  inj.addCommGroup H.coeff rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleH {k : Type u} [Field k] : Module k (H k) :=
  let inj : Function.Injective (H.coeff : H k → Idx → k) := fun _ _ h => H_ext (congrFun h)
  letI : SMul k (H k) := ⟨fun c x => ⟨c • x.coeff⟩⟩
  inj.module k ⟨⟨H.coeff, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp] private lemma H_zero_apply {k : Type u} [Field k] (u : Idx) : (0 : H k) u = 0 := rfl
@[simp] private lemma H_add_apply {k : Type u} [Field k] (x y : H k) (u : Idx) :
    (x + y : H k) u = x u + y u := rfl
@[simp] private lemma H_neg_apply {k : Type u} [Field k] (x : H k) (u : Idx) :
    (-x : H k) u = -x u := rfl
@[simp] private lemma H_sub_apply {k : Type u} [Field k] (x y : H k) (u : Idx) :
    (x - y : H k) u = x u - y u := rfl
@[simp] private lemma H_smul_apply {k : Type u} [Field k] (c : k) (x : H k) (u : Idx) :
    (c • x : H k) u = c * x u := rfl
@[simp] private lemma H_sum_apply {k : Type u} [Field k] {ι : Type*} (s : Finset ι)
    (f : ι → H k) (u : Idx) : (∑ i ∈ s, f i : H k) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

section AlgebraStruct

variable {k : Type u} [Field k]

/-- Standard basis vector `eb u` of `H k`. -/
def eb (u : Idx) : H k := ⟨fun v => if v = u then 1 else 0⟩

@[simp] private lemma eb_apply' (u v : Idx) : (eb u : H k) v = if v = u then 1 else 0 := rfl

/-- Signed scalar `(-1)^s` in `k`. -/
def bsign (k : Type u) [Field k] (s : Bool) : k := if s then -1 else 1

private lemma bsign_mul (s₁ s₂ : Bool) :
    bsign k (xor s₁ s₂) = bsign k s₁ * bsign k s₂ := by
  cases s₁ <;> cases s₂ <;> simp [bsign]

/-- Realization of a signed basis element in `H k`. -/
def evalOpt : Option (Bool × Idx) → H k
  | none => 0
  | some (s, u) => bsign k s • eb u

/-- Bilinear multiplication on `H k`. -/
def hmul (x y : H k) : H k :=
  ∑ u : Idx, ∑ v : Idx, (x u * y v) • evalOpt (k := k) (mulIdx u v)

private lemma hmul_zero (x : H k) : hmul x 0 = 0 := by
  simp [hmul]

private lemma zero_hmul (x : H k) : hmul 0 x = 0 := by
  simp [hmul]

private lemma hmul_add (x y z : H k) : hmul x (y + z) = hmul x y + hmul x z := by
  simp only [hmul, H_add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private lemma add_hmul (x y z : H k) : hmul (x + y) z = hmul x z + hmul y z := by
  simp only [hmul, H_add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private lemma smul_hmul (c : k) (x y : H k) : hmul (c • x) y = c • hmul x y := by
  simp only [hmul, H_smul_apply, mul_assoc, Finset.smul_sum, smul_smul]

private lemma hmul_smul (c : k) (x y : H k) : hmul x (c • y) = c • hmul x y := by
  simp only [hmul, H_smul_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm]

private lemma hmul_eb (u v : Idx) : hmul (eb (k := k) u) (eb v) = evalOpt (mulIdx u v) := by
  rw [hmul, Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro v' _ hv'; simp [hv']
  · intro h; exact absurd (Finset.mem_univ v) h
  · intro u' _ hu'; refine Finset.sum_eq_zero fun v' _ => ?_; simp [hu']
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma hmul_evalOpt_left (t : Option (Bool × Idx)) (w : Idx) :
    hmul (evalOpt (k := k) t) (eb w) =
      evalOpt (t.bind fun p => (mulIdx p.2 w).map fun q => (xor p.1 q.1, q.2)) := by
  cases t with
  | none => simp [evalOpt, zero_hmul]
  | some p =>
    simp only [evalOpt, smul_hmul, hmul_eb, Option.bind_some]
    cases mulIdx p.2 w with
    | none => simp
    | some q => simp [bsign_mul, smul_smul]

private lemma hmul_evalOpt_right (u : Idx) (t : Option (Bool × Idx)) :
    hmul (eb (k := k) u) (evalOpt t) =
      evalOpt (t.bind fun p => (mulIdx u p.2).map fun q => (xor p.1 q.1, q.2)) := by
  cases t with
  | none => simp [evalOpt, hmul_zero]
  | some p =>
    simp only [evalOpt, hmul_smul, hmul_eb, Option.bind_some]
    cases mulIdx u p.2 with
    | none => simp
    | some q => simp [bsign_mul, smul_smul]

private lemma decomp (x : H k) : x = ∑ u : Idx, x u • eb u := by
  refine H_ext fun v => ?_; simp

private lemma hmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → H k) (y : H k) :
    hmul (∑ i ∈ s, f i) y = ∑ i ∈ s, hmul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_hmul]
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_hmul, ih]

private lemma hmul_sum_right {ι : Type*} (s : Finset ι) (x : H k) (f : ι → H k) :
    hmul x (∑ i ∈ s, f i) = ∑ i ∈ s, hmul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hmul_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, hmul_add, ih]

private lemma hmul_assoc (x y z : H k) : hmul (hmul x y) z = hmul x (hmul y z) := by
  conv_lhs => rw [decomp x, decomp y, decomp z]
  conv_rhs => rw [decomp x, decomp y, decomp z]
  simp only [hmul_sum_left, hmul_sum_right, smul_hmul, hmul_smul, hmul_eb,
    hmul_evalOpt_left, hmul_evalOpt_right, mulIdx_assoc, Finset.smul_sum, smul_smul, mul_assoc]

private lemma one_hmul (x : H k) : hmul (eb oneIdx) x = x := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  simp [hmul_sum_right, hmul_smul, hmul_eb, oneIdx_mul, evalOpt, bsign]

private lemma hmul_one (x : H k) : hmul x (eb oneIdx) = x := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  simp [hmul_sum_left, smul_hmul, hmul_eb, mul_oneIdx, evalOpt, bsign]

private lemma exists_hmul (k : Type u) [Field k] :
    ∃ m : H k → H k → H k,
      (∀ x, m x 0 = 0) ∧ (∀ x, m 0 x = 0) ∧
      (∀ x y z, m x (y + z) = m x y + m x z) ∧
      (∀ x y z, m (x + y) z = m x z + m y z) ∧
      (∀ (c : k) x y, m (c • x) y = c • m x y) ∧
      (∀ (c : k) x y, m x (c • y) = c • m x y) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ x, m (eb oneIdx) x = x) ∧ (∀ x, m x (eb oneIdx) = x) ∧
      (∀ u v, m (eb u) (eb v) = evalOpt (mulIdx u v)) :=
  ⟨hmul, hmul_zero, zero_hmul, hmul_add, add_hmul, smul_hmul, hmul_smul,
    hmul_assoc, one_hmul, hmul_one, hmul_eb⟩

private noncomputable def hmulOp (k : Type u) [Field k] : H k → H k → H k :=
  (exists_hmul k).choose

private noncomputable def hpow : ℕ → H k → H k
  | 0, _ => eb oneIdx
  | n + 1, x => hmulOp k (hpow n x) x

instance instOneH : One (H k) := ⟨eb oneIdx⟩
noncomputable instance instMulH : Mul (H k) := ⟨hmulOp k⟩

noncomputable instance instRingH : Ring (H k) where
  __ := instAddCommGroupH (k := k)
  mul := (· * ·)
  one := 1
  zero_mul := (exists_hmul k).choose_spec.2.1
  mul_zero := (exists_hmul k).choose_spec.1
  left_distrib := (exists_hmul k).choose_spec.2.2.1
  right_distrib := (exists_hmul k).choose_spec.2.2.2.1
  mul_assoc := (exists_hmul k).choose_spec.2.2.2.2.2.2.1
  one_mul := (exists_hmul k).choose_spec.2.2.2.2.2.2.2.1
  mul_one := (exists_hmul k).choose_spec.2.2.2.2.2.2.2.2.1
  npow := hpow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := (n : k) • (1 : H k)
  natCast_zero := by rw [Nat.cast_zero, zero_smul]
  natCast_succ n := by rw [Nat.cast_succ, add_smul, one_smul]
  intCast z := (z : k) • (1 : H k)
  intCast_ofNat n := by change ((n : ℤ) : k) • (1 : H k) = (n : k) • 1; rw [Int.cast_natCast]
  intCast_negSucc n := by
    change (Int.negSucc n : k) • (1 : H k) = -(((n + 1 : ℕ) : k) • 1)
    rw [Int.cast_negSucc, neg_smul]

private lemma one_def : (1 : H k) = eb oneIdx := rfl

noncomputable instance instAlgebraH : Algebra k (H k) :=
  Algebra.ofModule (exists_hmul k).choose_spec.2.2.2.2.1 (exists_hmul k).choose_spec.2.2.2.2.2.1

private lemma algebraMap_eq (c : k) : algebraMap k (H k) c = c • (1 : H k) :=
  Algebra.algebraMap_eq_smul_one c

private lemma hmulOp_eq_hmul (x y : H k) : x * y = hmul x y := by
  change (exists_hmul k).choose x y = hmul x y
  have hspec := (exists_hmul k).choose_spec
  generalize (exists_hmul k).choose = m at hspec ⊢
  rcases hspec with ⟨hz1, hz2, hadd1, hadd2, hsm1, hsm2, _, _, _, heb⟩
  have hsumL : ∀ (s : Finset Idx) (f : Idx → H k) (z : H k),
      m (∑ i ∈ s, f i) z = ∑ i ∈ s, m (f i) z := by
    intro s f z; classical
    induction s using Finset.induction_on with
    | empty => exact hz2 z
    | @insert a s ha ih => rw [Finset.sum_insert ha, hadd2, ih, Finset.sum_insert ha]
  have hsumR : ∀ (s : Finset Idx) (z : H k) (f : Idx → H k),
      m z (∑ i ∈ s, f i) = ∑ i ∈ s, m z (f i) := by
    intro s z f; classical
    induction s using Finset.induction_on with
    | empty => exact hz1 z
    | @insert a s ha ih => rw [Finset.sum_insert ha, hadd1, ih, Finset.sum_insert ha]
  conv_lhs => rw [decomp x, decomp y]
  rw [hsumL, hmul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hsumR]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hsm1, hsm2, heb, smul_smul]

/-! ## 2. Generators and multiplication identities in `H k` -/

def ia : Idx := ((1, 0, 0), (false, false))
def ir : Idx := ((0, 1, 0), (false, false))
def ir3 : Idx := ((0, 3, 0), (false, false))
def is_ : Idx := ((0, 0, 1), (false, false))
def iz : Idx := ((0, 0, 0), (true, false))
def iw : Idx := ((0, 0, 0), (false, true))

def ga (k : Type u) [Field k] : H k := eb ia
def gr (k : Type u) [Field k] : H k := eb ir
def gr3 (k : Type u) [Field k] : H k := eb ir3
def gs (k : Type u) [Field k] : H k := eb is_
def gz (k : Type u) [Field k] : H k := eb iz
def gw (k : Type u) [Field k] : H k := eb iw

private lemma eb_mul (u v : Idx) : (eb u : H k) * eb v = evalOpt (mulIdx u v) :=
  (exists_hmul k).choose_spec.2.2.2.2.2.2.2.2.2 u v

private lemma evalOpt_false (u : Idx) : evalOpt (k := k) (some (false, u)) = eb u :=
  one_smul k (eb u)

private lemma evalOpt_true (u : Idx) : evalOpt (k := k) (some (true, u)) = -eb u :=
  neg_one_smul k (eb u)

private lemma ga_sq : (ga k) * ga k = 1 := by rw [ga, eb_mul]; exact evalOpt_false oneIdx
private lemma gs_sq : (gs k) * gs k = 1 := by rw [gs, eb_mul]; exact evalOpt_false oneIdx
private lemma gr_gr3 : (gr k) * gr3 k = 1 := by rw [gr, gr3, eb_mul]; exact evalOpt_false oneIdx
private lemma gr3_gr : (gr3 k) * gr k = 1 := by rw [gr3, gr, eb_mul]; exact evalOpt_false oneIdx
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide +revert

private lemma gr_pow_val (n : ZMod 4) : (gr k) ^ n.val = eb ((0, n, 0), (false, false)) := by
  rcases zmod4_cases n with rfl | rfl | rfl | rfl
  · rfl
  · exact pow_one _
  · rw [show (2 : ZMod 4).val = 2 from rfl, sq, gr, eb_mul]; exact evalOpt_false _
  · rw [show (3 : ZMod 4).val = 3 from rfl, pow_succ, sq, gr, eb_mul]
    change evalOpt (some (false, ((0, 2, 0), (false, false)))) * eb ir = _
    rw [evalOpt_false, eb_mul]; exact evalOpt_false _

private lemma gr3_eq_pow3 : (gr3 k) = (gr k) ^ 3 := (gr_pow_val (k := k) 3).symm
private lemma gr_pow4 : (gr k) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, ← gr3_eq_pow3, gr_gr3]

private lemma ga_pow_val (n : ZMod 2) : (ga k) ^ n.val = eb ((n, 0, 0), (false, false)) := by
  fin_cases n
  · rfl
  · exact pow_one _

private lemma gs_pow_val (n : ZMod 2) : (gs k) ^ n.val = eb ((0, 0, n), (false, false)) := by
  fin_cases n
  · rfl
  · exact pow_one _

private lemma eb_factor (u : Idx) :
    (eb u : H k) = (ga k) ^ u.1.1.val * (gr k) ^ u.1.2.1.val * (gs k) ^ u.1.2.2.val *
      (if u.2.1 then gz k else 1) * (if u.2.2 then gw k else 1) := by
  rcases u with ⟨⟨ea, er, es⟩, ⟨ez, ew⟩⟩
  rw [ga_pow_val, gr_pow_val, gs_pow_val]
  have h1 : (eb ((ea, 0, 0), (false, false)) : H k) * eb ((0, er, 0), (false, false)) =
      eb ((ea, er, 0), (false, false)) := by
    rw [eb_mul]; simp [mulIdx, actE, actEPair, extMul, grpMul, evalOpt, bsign]
  have h2 : (eb ((ea, er, 0), (false, false)) : H k) * eb ((0, 0, es), (false, false)) =
      eb ((ea, er, es), (false, false)) := by
    rw [eb_mul]; simp [mulIdx, actE, actEPair, extMul, grpMul, evalOpt, bsign]
  rw [h1, h2]
  have hr0 : oddR 0 = false := rfl
  cases ez <;> cases ew <;>
    simp [gz, gw, iz, iw, eb_mul, mulIdx, actE, hr0, actEPair, extMul, grpMul, evalOpt, bsign]

private lemma ga_comm_eb (u : Idx) : (ga k) * eb u = eb u * ga k := by
  rcases u with ⟨⟨ea, er, es⟩, ⟨ez, ew⟩⟩
  rw [ga, eb_mul, eb_mul]
  have h1 : oddR 0 = false := rfl
  simp [ia, mulIdx, actE, h1, actEPair, extMul, grpMul, add_comm]

private lemma ga_comm (x : H k) : (ga k) * x = x * ga k := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  simp [Finset.mul_sum, Finset.sum_mul, ga_comm_eb]

private lemma ga_gs : (ga k) * gs k = gs k * ga k := ga_comm (gs k)

/-! ## 3. Generic algebra homomorphism constructor on `H k` -/

/-- Underlying `k`-linear map for `liftAlg`. -/
noncomputable def liftLin {A : Type u} [Ring A] [Algebra k A] (Aa Ar As Az Aw : A) :
    H k →ₗ[k] A where
  toFun x := ∑ u : Idx, x u •
    (Aa ^ u.1.1.val * Ar ^ u.1.2.1.val * As ^ u.1.2.2.val *
      ((if u.2.1 then Az else 1) * (if u.2.2 then Aw else 1)))
  map_add' x y := by simp only [H_add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [H_smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma liftLin_eb {A : Type u} [Ring A] [Algebra k A] (Aa Ar As Az Aw : A) (u : Idx) :
    liftLin (k := k) Aa Ar As Az Aw (eb u) =
      Aa ^ u.1.1.val * Ar ^ u.1.2.1.val * As ^ u.1.2.2.val *
        ((if u.2.1 then Az else 1) * (if u.2.2 then Aw else 1)) := by
  simp only [liftLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single u]
  · simp only [eb_apply', ↓reduceIte, one_smul]
  · intro v _ hv; simp only [eb_apply', if_neg hv, zero_smul]
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma liftLin_gens {A : Type u} [Ring A] [Algebra k A] (Aa Ar As Az Aw : A) :
    liftLin (k := k) Aa Ar As Az Aw (ga k) = Aa ∧
    liftLin (k := k) Aa Ar As Az Aw (gr k) = Ar ∧
    liftLin (k := k) Aa Ar As Az Aw (gs k) = As ∧
    liftLin (k := k) Aa Ar As Az Aw (gz k) = Az ∧
    liftLin (k := k) Aa Ar As Az Aw (gw k) = Aw := by
  have v02 : (0 : ZMod 2).val = 0 := rfl
  have v12 : (1 : ZMod 2).val = 1 := rfl
  have v04 : (0 : ZMod 4).val = 0 := rfl
  have v14 : (1 : ZMod 4).val = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ga, gr, gs, gz, gw, liftLin_eb, ia, ir, is_, iz, iw, v02, v12, v04, v14,
      pow_zero, pow_one, one_mul, mul_one, ↓reduceIte, Bool.false_eq_true]

/-- Build a `k`-algebra map `H k →ₐ[k] A` from elements `A_a, A_r, A_s, A_z, A_w : A` satisfying
the defining relations of `k[C₂ × D₈] ⋉ Λ(z, w)`. -/
noncomputable def liftAlg {A : Type u} [Ring A] [Algebra k A]
    (Aa Ar As Az Aw : A)
    (ha2 : Aa * Aa = 1) (hr4 : Ar ^ 4 = 1) (hs2 : As * As = 1)
    (har : Aa * Ar = Ar * Aa) (has : Aa * As = As * Aa)
    (haz : Aa * Az = Az * Aa) (haw : Aa * Aw = Aw * Aa)
    (hsr : As * Ar = Ar ^ 3 * As)
    (hz2 : Az * Az = 0) (hw2 : Aw * Aw = 0) (hwz : Aw * Az = -(Az * Aw))
    (hzr : Az * Ar = -(Ar * Az)) (hwr : Aw * Ar = -(Ar * Aw))
    (hzs : Az * As = As * Aw) (hws : Aw * As = As * Az) :
    H k →ₐ[k] A :=
  AlgHom.ofLinearMap (liftLin Aa Ar As Az Aw)
    (by
      rw [one_def, liftLin_eb]
      have v02 : (0 : ZMod 2).val = 0 := rfl
      have v04 : (0 : ZMod 4).val = 0 := rfl
      simp only [oneIdx, grpOne, v02, v04, pow_zero, one_mul, ↓reduceIte, Bool.false_eq_true])
    (by
      let fG : Grp → A := fun g => Aa ^ g.1.val * Ar ^ g.2.1.val * As ^ g.2.2.val
      let fE : Ext → A := fun e => (if e.1 then Az else 1) * (if e.2 then Aw else 1)
      let fIdx : Idx → A := fun u => fG u.1 * fE u.2
      have hAa_pow : ∀ m n : ℕ, Aa ^ m * Aa ^ n = Aa ^ ((m + n) % 2) := fun m n => by
        rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod (m + n) 2]
        rw [pow_add, pow_mul, show Aa ^ 2 = 1 by rw [sq, ha2], one_pow, one_mul]
      have hAs_pow : ∀ m n : ℕ, As ^ m * As ^ n = As ^ ((m + n) % 2) := fun m n => by
        rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod (m + n) 2]
        rw [pow_add, pow_mul, show As ^ 2 = 1 by rw [sq, hs2], one_pow, one_mul]
      have hAr_mod : ∀ t : ℕ, Ar ^ t = Ar ^ (t % 4) := fun t => by
        conv_lhs => rw [← Nat.div_add_mod t 4]
        rw [pow_add, pow_mul, hr4, one_pow, one_mul]
      have hAs_Ar : ∀ n : ℕ, As * Ar ^ n = Ar ^ (3 * n) * As := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← mul_assoc, ih, mul_assoc, hsr, ← mul_assoc, ← pow_add,
            show 3 * n + 3 = 3 * (n + 1) by omega]
      have hfG_mul : ∀ g₁ g₂ : Grp, fG g₁ * fG g₂ = fG (grpMul g₁ g₂) := by
        rintro ⟨a₁, r₁, s₁⟩ ⟨a₂, r₂, s₂⟩
        simp only [fG, grpMul]
        have hc1 : Commute Aa Ar := har
        have hc2 : Commute Aa As := has
        have hmoveA : (Ar ^ r₁.val * As ^ s₁.val) * Aa ^ a₂.val =
            Aa ^ a₂.val * (Ar ^ r₁.val * As ^ s₁.val) :=
          (((hc1.pow_right r₁.val).mul_right (hc2.pow_right s₁.val)).pow_left a₂.val).eq.symm
        calc (Aa ^ a₁.val * Ar ^ r₁.val * As ^ s₁.val) *
              (Aa ^ a₂.val * Ar ^ r₂.val * As ^ s₂.val)
            = Aa ^ a₁.val * ((Ar ^ r₁.val * As ^ s₁.val) * Aa ^ a₂.val) *
                (Ar ^ r₂.val * As ^ s₂.val) := by simp only [mul_assoc]
          _ = (Aa ^ a₁.val * Aa ^ a₂.val) *
                (Ar ^ r₁.val * (As ^ s₁.val * Ar ^ r₂.val) * As ^ s₂.val) := by
                rw [hmoveA]; simp only [mul_assoc]
          _ = Aa ^ (a₁ + a₂).val *
                (Ar ^ (r₁ + (if s₁ = 1 then -r₂ else r₂)).val * As ^ (s₁ + s₂).val) := by
                rw [hAa_pow, ← ZMod.val_add]; congr 1
                rcases zmod2_cases s₁ with rfl | rfl
                · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_mul, ← pow_add, hAr_mod,
                    if_neg (by decide : (0 : ZMod 2) ≠ 1), zero_add, ZMod.val_add]
                · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, hAs_Ar, ← mul_assoc, ← pow_add,
                    mul_assoc, if_pos rfl]
                  congr 1
                  · rw [hAr_mod]; congr 1
                    rcases zmod4_cases r₁ with rfl | rfl | rfl | rfl <;>
                      rcases zmod4_cases r₂ with rfl | rfl | rfl | rfl <;> rfl
                  · rw [show As * As ^ s₂.val = As ^ 1 * As ^ s₂.val by rw [pow_one], hAs_pow]
                    rcases zmod2_cases s₂ with rfl | rfl <;> rfl
          _ = _ := by rw [mul_assoc]
      have hfE_mul : ∀ e₁ e₂ : Ext, fE e₁ * fE e₂ =
          match extMul e₁ e₂ with
          | none => 0
          | some (s, e) => bsign k s • fE e := by
        rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩
        cases z₁ <;> cases w₁ <;> cases z₂ <;> cases w₂ <;>
          simp [fE, extMul, bsign, hz2, hw2]
        · exact hwz
        · rw [← mul_assoc, hwz, neg_mul, mul_assoc, hw2, mul_zero, neg_zero]
        · rw [← mul_assoc, hz2, zero_mul]
        · rw [mul_assoc, hw2, mul_zero]
        · rw [mul_assoc, hwz, mul_neg, ← mul_assoc, hz2, zero_mul, neg_zero]
        · rw [mul_assoc Az Aw (Az * Aw), ← mul_assoc Aw Az Aw, hwz, neg_mul,
            mul_assoc Az Aw Aw, hw2, mul_zero, neg_zero, mul_zero]
      have hfE_Aa : ∀ e : Ext, fE e * Aa = Aa * fE e := by
        rintro ⟨z, w⟩
        have hcz : Commute Az Aa := haz.symm
        have hcw : Commute Aw Aa := haw.symm
        cases z <;> cases w <;> simp [fE, hcz.eq, hcw.eq, (hcz.mul_left hcw).eq]
      have hfE_Ar : ∀ e : Ext, fE e * Ar = bsign k (xor e.1 e.2) • (Ar * fE e) := by
        rintro ⟨z, w⟩
        cases z <;> cases w <;> simp [fE, bsign, hzr, hwr]
        rw [mul_assoc, hwr, mul_neg, ← mul_assoc, hzr, neg_mul, neg_neg, mul_assoc]
      have hfE_Ar_pow : ∀ (e : Ext) (n : ℕ),
          fE e * Ar ^ n = bsign k (decide (n % 2 = 1) && xor e.1 e.2) • (Ar ^ n * fE e) := by
        intro e n; induction n with
        | zero => simp [bsign]
        | succ n ih =>
          rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hfE_Ar e,
            mul_smul_comm, smul_smul, ← bsign_mul, ← mul_assoc]
          congr 2
          rcases Nat.mod_two_eq_zero_or_one n with hn | hn
          · have hn1 : (n + 1) % 2 = 1 := by omega
            simp [hn, hn1]
          · rw [decide_eq_true hn, decide_eq_false (by omega : ¬ (n + 1) % 2 = 1)]
            cases xor e.1 e.2 <;> rfl
      have hfE_As : ∀ e : Ext, fE e * As =
          if e.1 && e.2 then -(As * fE (true, true)) else As * fE (e.2, e.1) := by
        rintro ⟨z, w⟩
        cases z <;> cases w <;> simp [fE, hzs, hws]
        rw [mul_assoc, hws, ← mul_assoc, hzs, mul_assoc, hwz, mul_neg]
      have hfE_fG : ∀ (e : Ext) (g : Grp),
          fE e * fG g = bsign k (actE e g).1 • (fG g * fE (actE e g).2) := by
        rintro e ⟨a, r, s⟩
        simp only [fG, actE, actEPair, oddR]
        have hca : fE e * Aa ^ a.val = Aa ^ a.val * fE e :=
          ((show Commute (fE e) Aa from hfE_Aa e).pow_right a.val).eq
        rw [mul_assoc (Aa ^ a.val), ← mul_assoc (fE e), hca, mul_assoc (Aa ^ a.val),
          ← mul_assoc (fE e), hfE_Ar_pow e r.val, smul_mul_assoc, mul_smul_comm,
          mul_assoc (Ar ^ r.val) (fE e)]
        rcases zmod2_cases s with rfl | rfl
        · have hs0 : decide ((0 : ZMod 2) = 1) = false := rfl
          simp only [show (0 : ZMod 2).val = 0 from rfl, pow_zero, mul_one, hs0,
            Bool.false_eq_true, ↓reduceIte, mul_assoc]
        · have hs1 : decide ((1 : ZMod 2) = 1) = true := rfl
          rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, hfE_As e, hs1]
          rcases e with ⟨z, w⟩
          cases z <;> cases w <;> cases decide (r.val % 2 = 1) <;>
            simp [bsign, mul_assoc]
      have hfIdx_mul : ∀ u v : Idx, fIdx u * fIdx v =
          match mulIdx u v with
          | none => 0
          | some (s, w) => bsign k s • fIdx w := by
        rintro ⟨g₁, e₁⟩ ⟨g₂, e₂⟩
        change (fG g₁ * fE e₁) * (fG g₂ * fE e₂) = _
        calc (fG g₁ * fE e₁) * (fG g₂ * fE e₂)
            = fG g₁ * (fE e₁ * fG g₂) * fE e₂ := by simp only [mul_assoc]
          _ = bsign k (actE e₁ g₂).1 • ((fG g₁ * fG g₂) * (fE (actE e₁ g₂).2 * fE e₂)) := by
              rw [hfE_fG, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
          _ = _ := by
              rw [hfG_mul, hfE_mul]; simp only [mulIdx]
              cases extMul (actE e₁ g₂).2 e₂ with
              | none => simp
              | some q => simp [fIdx, smul_smul, bsign_mul]
      have hlin_opt : ∀ t : Option (Bool × Idx), liftLin (k := k) Aa Ar As Az Aw (evalOpt (k := k) t) =
          match t with
          | none => 0
          | some (s, w) => bsign k s • fIdx w := by
        rintro (_ | ⟨s, w⟩)
        · exact map_zero _
        · rw [evalOpt, map_smul, liftLin_eb]
      intro x y
      rw [hmulOp_eq_hmul]
      change liftLin Aa Ar As Az Aw (hmul x y) =
        (∑ u : Idx, x u • fIdx u) * (∑ v : Idx, y v • fIdx v)
      simp only [hmul, map_sum, map_smul, hlin_opt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hfIdx_mul])

/-- Opaque algebra-homomorphism existence wrapper (prevents kernel unfolding of `liftAlg`). -/
private lemma exists_liftAlg {A : Type u} [Ring A] [Algebra k A]
    (Aa Ar As Az Aw : A)
    (ha2 : Aa * Aa = 1) (hr4 : Ar ^ 4 = 1) (hs2 : As * As = 1)
    (har : Aa * Ar = Ar * Aa) (has : Aa * As = As * Aa)
    (haz : Aa * Az = Az * Aa) (haw : Aa * Aw = Aw * Aa)
    (hsr : As * Ar = Ar ^ 3 * As)
    (hz2 : Az * Az = 0) (hw2 : Aw * Aw = 0) (hwz : Aw * Az = -(Az * Aw))
    (hzr : Az * Ar = -(Ar * Az)) (hwr : Aw * Ar = -(Ar * Aw))
    (hzs : Az * As = As * Aw) (hws : Aw * As = As * Az) :
    ∃ F : H k →ₐ[k] A,
      F (ga k) = Aa ∧ F (gr k) = Ar ∧ F (gs k) = As ∧ F (gz k) = Az ∧ F (gw k) = Aw :=
  ⟨liftAlg Aa Ar As Az Aw ha2 hr4 hs2 har has haz haw hsr hz2 hw2 hwz hzr hwr hzs hws,
    liftLin_gens Aa Ar As Az Aw⟩

/-- Two `k`-algebra homomorphisms out of `H k` agree if they agree on `ga, gr, gs, gz, gw`. -/
private lemma algHom_ext_gens {A : Type*} [Semiring A] [Algebra k A]
    {f g : H k →ₐ[k] A}
    (ha : f (ga k) = g (ga k)) (hr : f (gr k) = g (gr k)) (hs : f (gs k) = g (gs k))
    (hz : f (gz k) = g (gz k)) (hw : f (gw k) = g (gw k)) : f = g := by
  ext x
  rw [decomp x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, eb_factor u]
  simp only [map_mul, map_pow, ha, hr, hs]
  cases u.2.1 <;> cases u.2.2 <;> simp [hz, hw]

/-! ## 4. The untwisted Hopf algebra structure on `H k` -/

private lemma gr_relations :
    (gs k) * gr k = (gr k) ^ 3 * gs k ∧
    (gz k) * gz k = 0 ∧ (gw k) * gw k = 0 ∧ (gw k) * gz k = -((gz k) * gw k) ∧
    (gz k) * gr k = -((gr k) * gz k) ∧ (gw k) * gr k = -((gr k) * gw k) ∧
    (gz k) * gs k = (gs k) * gw k ∧ (gw k) * gs k = (gs k) * gz k := by
  rw [← gr3_eq_pow3]
  have hr1 : oddR 1 = true := rfl
  have hr0 : oddR 0 = false := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gs, gr, gr3, eb_mul, eb_mul]; exact (evalOpt_false _).trans (evalOpt_false _).symm
  · rw [gz, eb_mul]; rfl
  · rw [gw, eb_mul]; rfl
  · rw [gw, gz, eb_mul, eb_mul]
    simp [iw, iz, mulIdx, actE, hr0, actEPair, extMul, grpMul, evalOpt, bsign]
  · rw [gz, gr, eb_mul, eb_mul]
    simp [iz, ir, mulIdx, actE, hr0, hr1, actEPair, extMul, grpMul, evalOpt, bsign]
  · rw [gw, gr, eb_mul, eb_mul]
    simp [iw, ir, mulIdx, actE, hr0, hr1, actEPair, extMul, grpMul, evalOpt, bsign]
  · rw [gz, gs, gw, eb_mul, eb_mul]
    simp [iz, is_, iw, mulIdx, actE, hr0, actEPair, extMul, grpMul, evalOpt, bsign]
  · rw [gw, gs, gz, eb_mul, eb_mul]
    simp [iw, is_, iz, mulIdx, actE, hr0, actEPair, extMul, grpMul, evalOpt, bsign]

private lemma gr3_z : (gz k) * gr3 k = -((gr3 k) * gz k) := by
  rw [gz, gr3, eb_mul, eb_mul]
  exact (evalOpt_true ((0, 3, 0), (true, false))).trans
    (congrArg Neg.neg (evalOpt_false _).symm)

private lemma gr3_w : (gw k) * gr3 k = -((gr3 k) * gw k) := by
  rw [gw, gr3, eb_mul, eb_mul]
  exact (evalOpt_true ((0, 3, 0), (false, true))).trans
    (congrArg Neg.neg (evalOpt_false _).symm)

private lemma gs_gr3 : (gs k) * gr3 k = (gr k) * gs k := by
  rw [gs, gr3, gr, eb_mul, eb_mul]
  exact (evalOpt_false ((0, 1, 1), (false, false))).trans (evalOpt_false _).symm

private lemma exists_hComul (k : Type u) [Field k] :
    ∃ F : H k →ₐ[k] H k ⊗[k] H k,
      F (ga k) = ga k ⊗ₜ ga k ∧ F (gr k) = gr k ⊗ₜ gr k ∧ F (gs k) = gs k ⊗ₜ gs k ∧
      F (gz k) = 1 ⊗ₜ gz k + gz k ⊗ₜ gr k ∧ F (gw k) = 1 ⊗ₜ gw k + gw k ⊗ₜ gr3 k :=
  exists_liftAlg
    (ga k ⊗ₜ ga k) (gr k ⊗ₜ gr k) (gs k ⊗ₜ gs k)
    (1 ⊗ₜ gz k + gz k ⊗ₜ gr k) (1 ⊗ₜ gw k + gw k ⊗ₜ gr3 k)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, ga_sq, Algebra.TensorProduct.one_def])
    (by
      calc (gr k ⊗ₜ[k] gr k) ^ 4 = (gr k ^ 4) ⊗ₜ[k] (gr k ^ 4) := by
            simp [pow_succ, pow_zero, Algebra.TensorProduct.tmul_mul_tmul]
        _ = 1 := by rw [gr_pow4]; rfl)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, gs_sq, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, ga_comm])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, ga_comm])
    (by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, ga_comm])
    (by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, ga_comm])
    (by
      have hp3 : (gr k ⊗ₜ[k] gr k) ^ 3 = (gr k ^ 3) ⊗ₜ[k] (gr k ^ 3) := by
        simp [pow_succ, pow_zero, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hp3]; simp [Algebra.TensorProduct.tmul_mul_tmul, gr_relations.1])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        gr_relations.2.1, TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero,
        gr_relations.2.2.2.2.1, TensorProduct.tmul_neg]; exact add_neg_cancel _)
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        gr_relations.2.2.1, TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_add, add_zero,
        gr3_w, TensorProduct.tmul_neg]; exact add_neg_cancel _)
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        gr_relations.2.2.2.1, gr_gr3, gr3_gr, gr_relations.2.2.2.2.2.1, gr3_z,
        TensorProduct.tmul_neg, TensorProduct.neg_tmul]; abel)
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        gr_relations.2.2.2.2.1, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_add_rev]; abel)
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        gr_relations.2.2.2.2.2.1, show gr3 k * gr k = gr k * gr3 k by rw [gr3_gr, gr_gr3],
        TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_add_rev]; abel)
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        gr_relations.2.2.2.2.2.2.1, gs_gr3])
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        gr_relations.2.2.2.2.2.2.2, gr_relations.1, ← gr3_eq_pow3])

/-- Comultiplication `Δ : H k →ₐ[k] H k ⊗[k] H k`. -/
noncomputable def hComulAlg (k : Type u) [Field k] : H k →ₐ[k] H k ⊗[k] H k :=
  (exists_hComul k).choose

private lemma hComul_gens :
    hComulAlg k (ga k) = ga k ⊗ₜ ga k ∧
    hComulAlg k (gr k) = gr k ⊗ₜ gr k ∧
    hComulAlg k (gs k) = gs k ⊗ₜ gs k ∧
    hComulAlg k (gz k) = 1 ⊗ₜ gz k + gz k ⊗ₜ gr k ∧
    hComulAlg k (gw k) = 1 ⊗ₜ gw k + gw k ⊗ₜ gr3 k :=
  (exists_hComul k).choose_spec

private lemma hComul_gr3 : hComulAlg k (gr3 k) = gr3 k ⊗ₜ gr3 k := by
  rw [gr3_eq_pow3, map_pow, hComul_gens.2.1]
  simp only [pow_succ, pow_zero, one_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma exists_hCounit (k : Type u) [Field k] :
    ∃ F : H k →ₐ[k] k,
      F (ga k) = 1 ∧ F (gr k) = 1 ∧ F (gs k) = 1 ∧ F (gz k) = 0 ∧ F (gw k) = 0 :=
  exists_liftAlg 1 1 1 0 0
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Counit `ε : H k →ₐ[k] k`. -/
noncomputable def hCounitAlg (k : Type u) [Field k] : H k →ₐ[k] k :=
  (exists_hCounit k).choose

private lemma hCounit_gens :
    hCounitAlg k (ga k) = 1 ∧ hCounitAlg k (gr k) = 1 ∧ hCounitAlg k (gs k) = 1 ∧
    hCounitAlg k (gz k) = 0 ∧ hCounitAlg k (gw k) = 0 :=
  (exists_hCounit k).choose_spec

private lemma hCounit_gr3 : hCounitAlg k (gr3 k) = 1 := by
  rw [gr3_eq_pow3, map_pow, hCounit_gens.2.1, one_pow]

private lemma hCounit_eb (u : Idx) :
    hCounitAlg k (eb u) = if u.2 = (false, false) then 1 else 0 := by
  rw [eb_factor u]
  rcases hCounit_gens (k := k) with ⟨ha, hr, hs, hz, hw⟩
  simp only [map_mul, map_pow, ha, hr, hs, one_pow, one_mul]
  rcases u with ⟨_, z, w⟩
  cases z <;> cases w <;> simp [hz, hw]

/-- Untwisted `Bialgebra k (H k)` instance. -/
noncomputable instance instCoalgebraH : Coalgebra k (H k) where
  comul := (hComulAlg k).toLinearMap
  counit := (hCounitAlg k).toLinearMap
  coassoc := by
    let lhs : H k →ₐ[k] H k ⊗[k] (H k ⊗[k] H k) :=
      (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)).toAlgHom.comp
        ((Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k))).comp (hComulAlg k))
    let rhs : H k →ₐ[k] H k ⊗[k] (H k ⊗[k] H k) :=
      (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k)).comp (hComulAlg k)
    suffices h : lhs = rhs from LinearMap.ext fun x => AlgHom.congr_fun h x
    rcases hComul_gens (k := k) with ⟨ha, hr, hs, hz, hw⟩
    apply algHom_ext_gens
    · simp [lhs, rhs, ha]
    · simp [lhs, rhs, hr]
    · simp [lhs, rhs, hs]
    · simp [lhs, rhs, hz, hr, Algebra.TensorProduct.one_def, add_assoc,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
    · simp [lhs, rhs, hw, hComul_gr3 (k := k), Algebra.TensorProduct.one_def, add_assoc,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
  rTensor_counit_comp_comul := by
    let lhs : H k →ₐ[k] H k :=
      (Algebra.TensorProduct.lid k (H k)).toAlgHom.comp
        ((Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k))).comp (hComulAlg k))
    have heq : lhs = AlgHom.id k (H k) := by
      rcases hComul_gens (k := k) with ⟨ha, hr, hs, hz, hw⟩
      rcases hCounit_gens (k := k) with ⟨ea, er, es, ez, ew⟩
      apply algHom_ext_gens <;> simp [lhs, ha, hr, hs, hz, hw, ea, er, es, ez, ew]
    ext x
    apply (TensorProduct.lid k (H k)).injective
    have h1 : TensorProduct.lid k (H k)
        (((hCounitAlg k).toLinearMap.rTensor (H k)) (hComulAlg k x)) = lhs x := by
      simp only [lhs, AlgHom.comp_apply]
      generalize hComulAlg k x = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    exact (h1.trans (AlgHom.congr_fun heq x)).trans (one_smul k x).symm
  lTensor_counit_comp_comul := by
    let lhs : H k →ₐ[k] H k :=
      (Algebra.TensorProduct.rid k k (H k)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k)).comp (hComulAlg k))
    have heq : lhs = AlgHom.id k (H k) := by
      rcases hComul_gens (k := k) with ⟨ha, hr, hs, hz, hw⟩
      rcases hCounit_gens (k := k) with ⟨ea, er, es, ez, ew⟩
      apply algHom_ext_gens <;>
        simp [lhs, ha, hr, hs, hz, hw, ea, er, es, ez, ew, hCounit_gr3 (k := k)]
    ext x
    apply (TensorProduct.rid k (H k)).injective
    have h1 : TensorProduct.rid k (H k)
        (((hCounitAlg k).toLinearMap.lTensor (H k)) (hComulAlg k x)) = lhs x := by
      simp only [lhs, AlgHom.comp_apply]
      generalize hComulAlg k x = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    exact (h1.trans (AlgHom.congr_fun heq x)).trans (one_smul k x).symm

noncomputable instance instBialgebraH : Bialgebra k (H k) where
  counit_one := (hCounitAlg k).map_one
  mul_compr₂_counit := LinearMap.ext₂ (hCounitAlg k).map_mul
  comul_one := (hComulAlg k).map_one
  mul_compr₂_comul := LinearMap.ext₂ (hComulAlg k).map_mul

private lemma exists_hAntipodeOp (k : Type u) [Field k] :
    ∃ F : H k →ₐ[k] (H k)ᵐᵒᵖ,
      F (ga k) = MulOpposite.op (ga k) ∧ F (gr k) = MulOpposite.op (gr3 k) ∧
      F (gs k) = MulOpposite.op (gs k) ∧ F (gz k) = MulOpposite.op (gr3 k * gz k) ∧
      F (gw k) = MulOpposite.op (gr k * gw k) :=
  exists_liftAlg
    (MulOpposite.op (ga k)) (MulOpposite.op (gr3 k)) (MulOpposite.op (gs k))
    (MulOpposite.op (gr3 k * gz k)) (MulOpposite.op (gr k * gw k))
    (congrArg MulOpposite.op ga_sq)
    (by
      rw [← MulOpposite.op_pow]; refine congrArg MulOpposite.op ?_
      rw [gr3_eq_pow3, ← pow_mul, show 3 * 4 = 4 * 3 from rfl, pow_mul, gr_pow4, one_pow])
    (congrArg MulOpposite.op gs_sq)
    (congrArg MulOpposite.op (ga_comm _).symm)
    (congrArg MulOpposite.op (ga_comm _).symm)
    (congrArg MulOpposite.op (ga_comm _).symm)
    (congrArg MulOpposite.op (ga_comm _).symm)
    (by
      have hp3 : (gr3 k) ^ 3 = gr k := by
        rw [gr3_eq_pow3, ← pow_mul, show 3 * 3 = 4 * 2 + 1 from rfl, pow_add, pow_mul,
          gr_pow4, one_pow, one_mul, pow_one]
      rw [← MulOpposite.op_pow, hp3, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (by rw [gr3_eq_pow3, gr_relations.1]) )
    (by
      rw [← MulOpposite.op_mul]; refine (congrArg MulOpposite.op ?_).trans MulOpposite.op_zero
      rw [mul_assoc, ← mul_assoc (gz k), gr3_z, neg_mul, mul_assoc, gr_relations.2.1,
        mul_zero, neg_zero, mul_zero])
    (by
      rw [← MulOpposite.op_mul]; refine (congrArg MulOpposite.op ?_).trans MulOpposite.op_zero
      rw [mul_assoc, ← mul_assoc (gw k), gr_relations.2.2.2.2.2.1, neg_mul, mul_assoc,
        gr_relations.2.2.1, mul_zero, neg_zero, mul_zero])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_neg]
      refine congrArg MulOpposite.op ?_
      have hL : (gr3 k * gz k) * (gr k * gw k) = -((gz k) * gw k) := by
        rw [mul_assoc (gr3 k), ← mul_assoc (gz k), gr_relations.2.2.2.2.1, neg_mul, mul_neg,
          ← mul_assoc (gr3 k) (gr k * gz k) (gw k), ← mul_assoc (gr3 k) (gr k) (gz k),
          gr3_gr, one_mul]
      have hR : -((gr k * gw k) * (gr3 k * gz k)) = -((gz k) * gw k) := by
        rw [mul_assoc (gr k), ← mul_assoc (gw k), gr3_w, neg_mul, mul_neg, neg_neg,
          ← mul_assoc (gr k) (gr3 k * gw k) (gz k), ← mul_assoc (gr k) (gr3 k) (gw k),
          gr_gr3, one_mul, gr_relations.2.2.2.1]
      exact hL.trans hR.symm)
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_neg]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc (gr3 k) (gz k) (gr3 k), gr3_z, mul_neg, neg_neg])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_neg]
      refine congrArg MulOpposite.op ?_
      rw [← mul_assoc (gr3 k), gr3_gr, one_mul, mul_assoc (gr k), gr3_w, mul_neg, neg_neg,
        ← mul_assoc, gr_gr3, one_mul])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]; refine congrArg MulOpposite.op ?_
      rw [← mul_assoc (gs k), gs_gr3, mul_assoc, ← gr_relations.2.2.2.2.2.2.2, ← mul_assoc])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]; refine congrArg MulOpposite.op ?_
      rw [← mul_assoc (gs k), gr_relations.1, ← gr3_eq_pow3, mul_assoc,
        ← gr_relations.2.2.2.2.2.2.1, ← mul_assoc])

/-- Antipode `S : H k →ₐ[k] (H k)ᵐᵒᵖ`. -/
noncomputable def hAntipodeOp (k : Type u) [Field k] : H k →ₐ[k] (H k)ᵐᵒᵖ :=
  (exists_hAntipodeOp k).choose

/-- Antipode `S : H k →ₗ[k] H k`. -/
noncomputable def hAntipode (k : Type u) [Field k] : H k →ₗ[k] H k :=
  (MulOpposite.opLinearEquiv k (M := H k)).symm.toLinearMap.comp (hAntipodeOp k).toLinearMap

private lemma hAntipode_one : hAntipode k 1 = 1 :=
  congrArg MulOpposite.unop (map_one (hAntipodeOp k))

private lemma hAntipode_mul (x y : H k) :
    hAntipode k (x * y) = hAntipode k y * hAntipode k x :=
  congrArg MulOpposite.unop (map_mul (hAntipodeOp k) x y)

private lemma hAntipode_gens :
    hAntipode k (ga k) = ga k ∧ hAntipode k (gr k) = gr3 k ∧ hAntipode k (gs k) = gs k ∧
    hAntipode k (gz k) = gr3 k * gz k ∧ hAntipode k (gw k) = gr k * gw k := by
  have h := (exists_hAntipodeOp k).choose_spec
  exact ⟨congrArg MulOpposite.unop h.1, congrArg MulOpposite.unop h.2.1,
    congrArg MulOpposite.unop h.2.2.1, congrArg MulOpposite.unop h.2.2.2.1,
    congrArg MulOpposite.unop h.2.2.2.2⟩

private lemma hAntipode_gr3 : hAntipode k (gr3 k) = gr k := by
  have : hAntipode k (gr3 k) * gr3 k = 1 := by
    conv_rhs => rw [← hAntipode_one (k := k), ← gr_gr3 (k := k)]
    rw [hAntipode_mul, hAntipode_gens.2.1]
  calc hAntipode k (gr3 k) = hAntipode k (gr3 k) * (gr3 k * gr k) := by rw [gr3_gr, mul_one]
    _ = (hAntipode k (gr3 k) * gr3 k) * gr k := (mul_assoc _ _ _).symm
    _ = gr k := by rw [this, one_mul]

/-- Closure of left/right antipode identities under multiplication for an anti-multiplicative `S`. -/
private lemma antipode_left_mul (x y : H k)
    (hx : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k x)) =
      algebraMap k (H k) (hCounitAlg k x))
    (hy : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k y)) =
      algebraMap k (H k) (hCounitAlg k y)) :
    LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (x * y))) =
      algebraMap k (H k) (hCounitAlg k (x * y)) := by
  have step : ∀ s t : H k ⊗[k] H k,
      LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (s * t)) =
        LinearMap.mul' k (H k)
          (TensorProduct.map (hAntipode k) (LinearMap.mulLeft k
            (LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) s))) t) := by
    intro s t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hAntipode_mul, mul_assoc]
      | add s₁ s₂ hs₁ hs₂ =>
        have hml : ∀ a b : H k,
            LinearMap.mulLeft k (a + b) = LinearMap.mulLeft k a + LinearMap.mulLeft k b :=
          fun a b => LinearMap.ext fun c => add_mul a b c
        simp [add_mul, map_add, hs₁, hs₂, hml, TensorProduct.map_add_right]
    | add t₁ t₂ ht₁ ht₂ => simp [mul_add, map_add, ht₁, ht₂]
  rw [map_mul, step, hx, algebraMap_eq]
  have hscalar : ∀ (c : k) (t : H k ⊗[k] H k),
      LinearMap.mul' k (H k)
        (TensorProduct.map (hAntipode k) (LinearMap.mulLeft k (c • (1 : H k))) t) =
        c • LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) t) := by
    intro c t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ => simp
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
  rw [hscalar, hy, map_mul, algebraMap_eq, algebraMap_eq, smul_smul]

private lemma antipode_right_mul (x y : H k)
    (hx : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k x)) =
      algebraMap k (H k) (hCounitAlg k x))
    (hy : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k y)) =
      algebraMap k (H k) (hCounitAlg k y)) :
    LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (x * y))) =
      algebraMap k (H k) (hCounitAlg k (x * y)) := by
  have step : ∀ s t : H k ⊗[k] H k,
      LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (s * t)) =
        LinearMap.mul' k (H k)
          (TensorProduct.map (LinearMap.mulRight k
            (LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) t))) (hAntipode k) s) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b₁ b₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hAntipode_mul, mul_assoc]
      | add t₁ t₂ ht₁ ht₂ =>
        have hmr : ∀ a b : H k,
            LinearMap.mulRight k (a + b) = LinearMap.mulRight k a + LinearMap.mulRight k b :=
          fun a b => LinearMap.ext fun c => mul_add c a b
        simp [mul_add, map_add, ht₁, ht₂, hmr, TensorProduct.map_add_left]
    | add s₁ s₂ hs₁ hs₂ => simp [add_mul, map_add, hs₁, hs₂]
  rw [map_mul, step, hy, algebraMap_eq]
  have hscalar : ∀ (c : k) (s : H k ⊗[k] H k),
      LinearMap.mul' k (H k)
        (TensorProduct.map (LinearMap.mulRight k (c • (1 : H k))) (hAntipode k) s) =
        c • LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) s) := by
    intro c s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ => simp
    | add s₁ s₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
  rw [hscalar, hx, map_mul, algebraMap_eq, algebraMap_eq, smul_smul, mul_comm]

noncomputable instance instHopfAlgebraH : HopfAlgebra k (H k) where
  antipode := hAntipode k
  mul_antipode_rTensor_comul := by
    rcases hComul_gens (k := k) with ⟨ca, cr, cs, cz, cw⟩
    rcases hCounit_gens (k := k) with ⟨ea, er, es, ez, ew⟩
    rcases hAntipode_gens (k := k) with ⟨sa, sr, ss, sz, sw⟩
    have hone : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k 1)) =
        algebraMap k (H k) (hCounitAlg k 1) := by
      simp [map_one, Algebra.TensorProduct.one_def, hAntipode_one]
    have hpow : ∀ g : H k,
        LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k g)) =
          algebraMap k (H k) (hCounitAlg k g) →
        ∀ n : ℕ, LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (g ^ n))) =
          algebraMap k (H k) (hCounitAlg k (g ^ n)) := by
      intro g hg n; induction n with
      | zero => simpa using hone
      | succ n ih => rw [pow_succ]; exact antipode_left_mul _ _ ih hg
    have ha : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (ga k))) =
        algebraMap k (H k) (hCounitAlg k (ga k)) := by simp [ca, ea, sa, ga_sq]
    have hr : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (gr k))) =
        algebraMap k (H k) (hCounitAlg k (gr k)) := by simp [cr, er, sr, gr3_gr]
    have hs : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (gs k))) =
        algebraMap k (H k) (hCounitAlg k (gs k)) := by simp [cs, es, ss, gs_sq]
    have hz : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (gz k))) =
        algebraMap k (H k) (hCounitAlg k (gz k)) := by
      rw [cz, ez, map_zero, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, hAntipode_one, one_mul, sz,
        mul_assoc (gr3 k), gr_relations.2.2.2.2.1, mul_neg, ← mul_assoc, gr3_gr, one_mul,
        add_neg_cancel]
    have hw : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k (gw k))) =
        algebraMap k (H k) (hCounitAlg k (gw k)) := by
      rw [cw, ew, map_zero, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, hAntipode_one, one_mul, sw,
        mul_assoc (gr k), gr3_w, mul_neg, ← mul_assoc, gr_gr3, one_mul, add_neg_cancel]
    ext x
    change LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k x)) =
      (Algebra.linearMap k (H k)) (hCounitAlg k x)
    rw [decomp x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun u _ => congrArg (x u • ·) ?_
    rw [eb_factor u]
    refine antipode_left_mul _ _ (antipode_left_mul _ _
      (antipode_left_mul _ _ (antipode_left_mul _ _ (hpow _ ha _) (hpow _ hr _)) (hpow _ hs _))
      ?_) ?_
    · cases u.2.1; exacts [hone, hz]
    · cases u.2.2; exacts [hone, hw]
  mul_antipode_lTensor_comul := by
    rcases hComul_gens (k := k) with ⟨ca, cr, cs, cz, cw⟩
    rcases hCounit_gens (k := k) with ⟨ea, er, es, ez, ew⟩
    rcases hAntipode_gens (k := k) with ⟨sa, sr, ss, sz, sw⟩
    have hone : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k 1)) =
        algebraMap k (H k) (hCounitAlg k 1) := by
      simp [map_one, Algebra.TensorProduct.one_def, hAntipode_one]
    have hpow : ∀ g : H k,
        LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k g)) =
          algebraMap k (H k) (hCounitAlg k g) →
        ∀ n : ℕ, LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (g ^ n))) =
          algebraMap k (H k) (hCounitAlg k (g ^ n)) := by
      intro g hg n; induction n with
      | zero => simpa using hone
      | succ n ih => rw [pow_succ]; exact antipode_right_mul _ _ ih hg
    have ha : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (ga k))) =
        algebraMap k (H k) (hCounitAlg k (ga k)) := by simp [ca, ea, sa, ga_sq]
    have hr : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (gr k))) =
        algebraMap k (H k) (hCounitAlg k (gr k)) := by simp [cr, er, sr, gr_gr3]
    have hs : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (gs k))) =
        algebraMap k (H k) (hCounitAlg k (gs k)) := by simp [cs, es, ss, gs_sq]
    have hz : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (gz k))) =
        algebraMap k (H k) (hCounitAlg k (gz k)) := by
      rw [cz, ez, map_zero, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, sz, sr, gr3_z,
        add_neg_cancel]
    have hw : LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k (gw k))) =
        algebraMap k (H k) (hCounitAlg k (gw k)) := by
      rw [cw, ew, map_zero, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, sw, hAntipode_gr3 (k := k),
        gr_relations.2.2.2.2.2.1, add_neg_cancel]
    ext x
    change LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) (hComulAlg k x)) =
      (Algebra.linearMap k (H k)) (hCounitAlg k x)
    rw [decomp x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun u _ => congrArg (x u • ·) ?_
    rw [eb_factor u]
    refine antipode_right_mul _ _ (antipode_right_mul _ _
      (antipode_right_mul _ _ (antipode_right_mul _ _ (hpow _ ha _) (hpow _ hr _)) (hpow _ hs _))
      ?_) ?_
    · cases u.2.1; exacts [hone, hz]
    · cases u.2.2; exacts [hone, hw]

/-! ## 5. The Drinfeld 2-cocycle twist `J` and the twisted Hopf algebra `HJ k` -/

/-- Orthogonal idempotents `e₊ = 2⁻¹(1 + s)` and `e₋ = 2⁻¹(1 - s)` in `H k`. -/
noncomputable def ep (k : Type u) [Field k] : H k := (2 : k)⁻¹ • (1 + gs k)
noncomputable def em (k : Type u) [Field k] : H k := (2 : k)⁻¹ • (1 - gs k)

/-- The involutive Drinfeld 2-cocycle `J = 1 ⊗ e₊ + a ⊗ e₋ = 2⁻¹(1⊗1 + 1⊗s + a⊗1 - a⊗s)`. -/
noncomputable def twistJ (k : Type u) [Field k] : H k ⊗[k] H k :=
  1 ⊗ₜ ep k + ga k ⊗ₜ em k

/-- The Drinfeld antipode element `u = e₊ + a * e₋ = 2⁻¹(1 + s + a - a s)`. -/
noncomputable def twistU (k : Type u) [Field k] : H k :=
  ep k + ga k * em k

private lemma ep_em : ep k * em k = 0 := by
  have h : (1 + gs k) * (1 - gs k) = 0 := by
    rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, gs_sq]; abel
  rw [ep, em, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

private lemma em_ep : em k * ep k = 0 := by
  have h : (1 - gs k) * (1 + gs k) = 0 := by
    rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, gs_sq]; abel
  rw [em, ep, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

private lemma counit_em : hCounitAlg k (em k) = 0 := by
  simp [em, map_smul, map_sub, map_one, hCounit_gens.2.2.1]

private lemma antipode_ep : hAntipode k (ep k) = ep k := by
  simp [ep, map_smul, map_add, hAntipode_one, hAntipode_gens.2.2.1]

private lemma antipode_em : hAntipode k (em k) = em k := by
  simp [em, map_smul, map_sub, hAntipode_one, hAntipode_gens.2.2.1]

section TwistProps

variable [CharZero k]

private lemma two_ne : (2 : k) ≠ 0 := two_ne_zero

private lemma ep_add_em : ep k + em k = 1 := by
  simp only [ep, em, ← smul_add]
  have : (1 + gs k) + (1 - gs k) = (2 : k) • (1 : H k) := by rw [two_smul]; abel
  rw [this, smul_smul, inv_mul_cancel₀ two_ne, one_smul]

private lemma ep_sq : ep k * ep k = ep k := by
  simp only [ep, smul_mul_assoc, mul_smul_comm, smul_smul]
  have : (1 + gs k) * (1 + gs k) = (2 : k) • (1 + gs k) := by
    simp [mul_add, add_mul, gs_sq, two_smul]; abel
  rw [this, smul_smul]; congr 1; field_simp [two_ne]

private lemma em_sq : em k * em k = em k := by
  simp only [em, smul_mul_assoc, mul_smul_comm, smul_smul]
  have : (1 - gs k) * (1 - gs k) = (2 : k) • (1 - gs k) := by
    simp [mul_sub, sub_mul, gs_sq, two_smul]; abel
  rw [this, smul_smul]; congr 1; field_simp [two_ne]

private lemma twistJ_sq : twistJ k * twistJ k = 1 := by
  simp only [twistJ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, ga_sq, ep_sq, em_sq, ep_em, em_ep, TensorProduct.tmul_zero,
    add_zero, zero_add, ← TensorProduct.tmul_add, ep_add_em, Algebra.TensorProduct.one_def]

private lemma comul_ep : hComulAlg k (ep k) = ep k ⊗ₜ ep k + em k ⊗ₜ em k := by
  have hsum : (1 + gs k) ⊗ₜ[k] (1 + gs k) + (1 - gs k) ⊗ₜ[k] (1 - gs k) =
      (2 : k) • ((1 : H k) ⊗ₜ[k] 1 + gs k ⊗ₜ[k] gs k) := by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, two_smul]
    abel
  have htmul : ∀ x y : H k,
      ((2 : k)⁻¹ • x) ⊗ₜ[k] ((2 : k)⁻¹ • y) = ((2 : k)⁻¹ * (2 : k)⁻¹) • (x ⊗ₜ[k] y) := by
    intro x y; rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  have h1 : ep k ⊗ₜ[k] ep k + em k ⊗ₜ[k] em k =
      ((2 : k)⁻¹ * (2 : k)⁻¹) • ((2 : k) • ((1 : H k) ⊗ₜ[k] 1 + gs k ⊗ₜ[k] gs k)) := by
    rw [ep, em, htmul, htmul, ← smul_add, hsum]
  rw [h1, smul_smul, mul_assoc, inv_mul_cancel₀ two_ne, mul_one]
  simp [ep, map_smul, map_add, map_one, hComul_gens.2.2.1, Algebra.TensorProduct.one_def]

private lemma comul_em : hComulAlg k (em k) = ep k ⊗ₜ em k + em k ⊗ₜ ep k := by
  have hsum : (1 + gs k) ⊗ₜ[k] (1 - gs k) + (1 - gs k) ⊗ₜ[k] (1 + gs k) =
      (2 : k) • ((1 : H k) ⊗ₜ[k] 1 - gs k ⊗ₜ[k] gs k) := by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, two_smul]
    abel
  have htmul : ∀ x y : H k,
      ((2 : k)⁻¹ • x) ⊗ₜ[k] ((2 : k)⁻¹ • y) = ((2 : k)⁻¹ * (2 : k)⁻¹) • (x ⊗ₜ[k] y) := by
    intro x y; rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  have h1 : ep k ⊗ₜ[k] em k + em k ⊗ₜ[k] ep k =
      ((2 : k)⁻¹ * (2 : k)⁻¹) • ((2 : k) • ((1 : H k) ⊗ₜ[k] 1 - gs k ⊗ₜ[k] gs k)) := by
    rw [ep, em, htmul, htmul, ← smul_add, hsum]
  rw [h1, smul_smul, mul_assoc, inv_mul_cancel₀ two_ne, mul_one]
  simp [em, map_smul, map_sub, map_one, hComul_gens.2.2.1, Algebra.TensorProduct.one_def]

private lemma counit_ep : hCounitAlg k (ep k) = 1 := by
  rw [ep, map_smul, map_add, map_one, hCounit_gens.2.2.1, smul_eq_mul,
    show (1 : k) + 1 = 2 from one_add_one_eq_two, inv_mul_cancel₀ two_ne]

private lemma twistJ_counit_left :
    Algebra.TensorProduct.lid k (H k)
      (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) (twistJ k)) = 1 := by
  simp [twistJ, map_add, hCounit_gens.1, ep_add_em]

private lemma twistJ_counit_right :
    Algebra.TensorProduct.rid k k (H k)
      (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) (twistJ k)) = 1 := by
  simp [twistJ, map_add, counit_ep, counit_em]

/-- The Drinfeld 2-cocycle equation `(J ⊗ 1)(Δ ⊗ id)(J) = (1 ⊗ J)(id ⊗ Δ)(J)` in `H ⊗ (H ⊗ H)`. -/
private lemma twistJ_cocycle :
    (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k) (twistJ k ⊗ₜ[k] (1 : H k))) *
      (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
        (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k))) =
    ((1 : H k) ⊗ₜ[k] twistJ k) *
      (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k)) := by
  have hJ12 : Algebra.TensorProduct.assoc k k k (H k) (H k) (H k) (twistJ k ⊗ₜ[k] (1 : H k)) =
      (1 : H k) ⊗ₜ[k] (ep k ⊗ₜ[k] (1 : H k)) + ga k ⊗ₜ[k] (em k ⊗ₜ[k] (1 : H k)) := by
    simp [twistJ, TensorProduct.add_tmul]
  have hd1J : Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
        (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k)) =
      (1 : H k) ⊗ₜ[k] ((1 : H k) ⊗ₜ[k] ep k) + ga k ⊗ₜ[k] (ga k ⊗ₜ[k] em k) := by
    simp [twistJ, map_add, map_one, hComul_gens.1, Algebra.TensorProduct.one_def]
  have hJ23 : ((1 : H k) ⊗ₜ[k] twistJ k) =
      (1 : H k) ⊗ₜ[k] ((1 : H k) ⊗ₜ[k] ep k) + (1 : H k) ⊗ₜ[k] (ga k ⊗ₜ[k] em k) := by
    simp [twistJ, TensorProduct.tmul_add]
  have hd2J : Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k) =
      (1 : H k) ⊗ₜ[k] (ep k ⊗ₜ[k] ep k) + ((1 : H k) ⊗ₜ[k] (em k ⊗ₜ[k] em k) +
      (ga k ⊗ₜ[k] (ep k ⊗ₜ[k] em k) + ga k ⊗ₜ[k] (em k ⊗ₜ[k] ep k))) := by
    simp only [twistJ, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      comul_ep, comul_em, TensorProduct.tmul_add, add_assoc]
  have hga_ep : ep k * ga k = ga k * ep k := (ga_comm (ep k)).symm
  have hga_em : em k * ga k = ga k * em k := (ga_comm (em k)).symm
  have hLHS :
      (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k) (twistJ k ⊗ₜ[k] (1 : H k))) *
        (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
          (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k))) =
      (1 : H k) ⊗ₜ[k] (ep k ⊗ₜ[k] ep k) + ga k ⊗ₜ[k] (em k ⊗ₜ[k] ep k) +
      ga k ⊗ₜ[k] ((ga k * ep k) ⊗ₜ[k] em k) + (1 : H k) ⊗ₜ[k] ((ga k * em k) ⊗ₜ[k] em k) := by
    rw [hJ12, hd1J]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ga_sq, hga_ep, hga_em]
    abel
  have hRHS :
      ((1 : H k) ⊗ₜ[k] twistJ k) *
        (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k)) =
      (1 : H k) ⊗ₜ[k] (ep k ⊗ₜ[k] ep k) + ga k ⊗ₜ[k] (em k ⊗ₜ[k] ep k) +
      ga k ⊗ₜ[k] ((ga k * ep k) ⊗ₜ[k] em k) + (1 : H k) ⊗ₜ[k] ((ga k * em k) ⊗ₜ[k] em k) := by
    let _ : Ring (H k ⊗[k] (H k ⊗[k] H k)) := Algebra.TensorProduct.instRing
    calc ((1 : H k) ⊗ₜ[k] twistJ k) *
          (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k))
        = ((1 : H k) ⊗ₜ[k] ((1 : H k) ⊗ₜ[k] ep k) + (1 : H k) ⊗ₜ[k] (ga k ⊗ₜ[k] em k)) *
          ((1 : H k) ⊗ₜ[k] (ep k ⊗ₜ[k] ep k) + ((1 : H k) ⊗ₜ[k] (em k ⊗ₜ[k] em k) +
          (ga k ⊗ₜ[k] (ep k ⊗ₜ[k] em k) + ga k ⊗ₜ[k] (em k ⊗ₜ[k] ep k)))) := by rw [hJ23, hd2J]
      _ = _ := by
          simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            ep_sq, em_sq, ep_em, em_ep, TensorProduct.tmul_zero, add_zero, zero_add]
          abel
  exact hLHS.trans hRHS.symm

private lemma inv_comm_of_invol {R : Type*} [Monoid R] {a b c d : R}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1) (h : a * b = c * d) :
    b * a = d * c := by
  have hL : (b * a) * (a * b) = 1 := by rw [mul_assoc b, ← mul_assoc a, ha, one_mul, hb]
  have hR : (c * d) * (d * c) = 1 := by rw [mul_assoc c, ← mul_assoc d, hd, one_mul, hc]
  calc b * a = (b * a) * ((c * d) * (d * c)) := by rw [hR, mul_one]
    _ = ((b * a) * (a * b)) * (d * c) := by rw [← h]; simp only [mul_assoc]
    _ = d * c := by rw [hL, one_mul]

/-- The inverted 2-cocycle equation `(Δ ⊗ id)(J)(J ⊗ 1) = (id ⊗ Δ)(J)(1 ⊗ J)`. -/
private lemma twistJ_cocycle_inv :
    (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
        (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k))) *
      (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k) (twistJ k ⊗ₜ[k] (1 : H k))) =
    (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k)) *
      ((1 : H k) ⊗ₜ[k] twistJ k) :=
  inv_comm_of_invol
    (by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, twistJ_sq, mul_one,
        ← Algebra.TensorProduct.one_def, map_one])
    (by rw [← map_mul, ← map_mul, twistJ_sq, map_one, map_one])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, twistJ_sq,
        ← Algebra.TensorProduct.one_def])
    (by rw [← map_mul, twistJ_sq, map_one])
    twistJ_cocycle

private lemma twistU_sq : twistU k * twistU k = 1 := by
  have h1 : ga k * em k = em k * ga k := ga_comm (em k)
  simp only [twistU, add_mul, mul_add]
  have h2 : ep k * (ga k * em k) = 0 := by rw [h1, ← mul_assoc, ep_em, zero_mul]
  have h3 : (ga k * em k) * ep k = 0 := by rw [mul_assoc, em_ep, mul_zero]
  have h4 : (ga k * em k) * (ga k * em k) = em k := by
    rw [mul_assoc, ← mul_assoc (em k), ← h1, mul_assoc, em_sq, ← mul_assoc, ga_sq, one_mul]
  rw [ep_sq, h2, h3, h4, add_zero, zero_add, ep_add_em]

private lemma twistU_comm_ep : twistU k * ep k = ep k := by
  simp [twistU, add_mul, ep_sq, mul_assoc, em_ep]

private lemma ep_mul_twistU : ep k * twistU k = ep k := by
  simp [twistU, mul_add, ep_sq, ga_comm (em k), ← mul_assoc, ep_em]

private lemma twistU_mul_em : twistU k * em k = ga k * em k := by
  simp [twistU, add_mul, ep_em, mul_assoc, em_sq]

private lemma em_mul_twistU : em k * twistU k = ga k * em k := by
  rw [twistU, mul_add, em_ep, zero_add, ← mul_assoc, ← ga_comm (em k), mul_assoc, em_sq]

/-- Twisted comultiplication `Δ_J(h) = J * Δ(h) * J`. -/
noncomputable def hjComulAlg (k : Type u) [Field k] [CharZero k] : H k →ₐ[k] H k ⊗[k] H k where
  toFun h := twistJ k * hComulAlg k h * twistJ k
  map_one' := by rw [map_one, mul_one, twistJ_sq]
  map_mul' x y := by
    rw [map_mul]
    calc twistJ k * (hComulAlg k x * hComulAlg k y) * twistJ k
        = (twistJ k * hComulAlg k x) * (1 * (hComulAlg k y * twistJ k)) := by
          simp only [one_mul, mul_assoc]
      _ = (twistJ k * hComulAlg k x * twistJ k) * (twistJ k * hComulAlg k y * twistJ k) := by
          rw [← twistJ_sq]; simp only [mul_assoc]
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' x y := by rw [map_add, mul_add, add_mul]
  commutes' c := by
    rw [(hComulAlg k).commutes c, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, twistJ_sq]

/-- Twisted antipode `S_J(h) = u * S(h) * u`. -/
noncomputable def hjAntipode (k : Type u) [Field k] [CharZero k] : H k →ₗ[k] H k where
  toFun h := twistU k * hAntipode k h * twistU k
  map_add' x y := by rw [map_add, mul_add, add_mul]
  map_smul' c x := by rw [map_smul, mul_smul_comm, smul_mul_assoc]; rfl

end TwistProps

end AlgebraStruct

/-- Type copy of `H k` carrying the same ring and `k`-algebra structure, and the `J`-twisted
`k`-Hopf algebra structure. -/
structure HJ (k : Type u) where
  val : H k

private lemma hj_ext {k : Type u} {x y : HJ k} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

section HJRing

variable {k : Type u} [Field k]

noncomputable instance instRingHJ : Ring (HJ k) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := hj_ext (add_assoc _ _ _)
  zero_add _ := hj_ext (zero_add _)
  add_zero _ := hj_ext (add_zero _)
  add_comm _ _ := hj_ext (add_comm _ _)
  nsmul_zero _ := hj_ext (zero_smul _ _)
  nsmul_succ n x := hj_ext (succ_nsmul x.val n)
  sub_eq_add_neg _ _ := hj_ext (sub_eq_add_neg _ _)
  zsmul_zero' x := hj_ext (zero_smul _ x.val)
  zsmul_succ' n x := hj_ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := hj_ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := hj_ext (neg_add_cancel x.val)
  left_distrib _ _ _ := hj_ext (mul_add _ _ _)
  right_distrib _ _ _ := hj_ext (add_mul _ _ _)
  zero_mul _ := hj_ext (zero_mul _)
  mul_zero _ := hj_ext (mul_zero _)
  mul_assoc _ _ _ := hj_ext (mul_assoc _ _ _)
  one_mul _ := hj_ext (one_mul _)
  mul_one _ := hj_ext (mul_one _)
  npow_zero _ := hj_ext (pow_zero _)
  npow_succ _ _ := hj_ext (pow_succ _ _)
  natCast_zero := hj_ext Nat.cast_zero
  natCast_succ n := hj_ext (Nat.cast_succ n)
  intCast_ofNat n := hj_ext (Int.cast_natCast n)
  intCast_negSucc n := hj_ext (Int.cast_negSucc n)

noncomputable instance instAlgebraHJ : Algebra k (HJ k) where
  smul c x := ⟨c • x.val⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k (H k) c⟩
      map_one' := hj_ext (map_one _)
      map_mul' := fun a b => hj_ext (map_mul _ a b)
      map_zero' := hj_ext (map_zero _)
      map_add' := fun a b => hj_ext (map_add _ a b) }
  commutes' c x := hj_ext (Algebra.commutes c x.val)
  smul_def' c x := hj_ext (Algebra.smul_def c x.val)

/-- The identity `k`-algebra isomorphism `H k ≃ₐ[k] HJ k`. -/
noncomputable def hToHJAlgEquiv (k : Type u) [Field k] : H k ≃ₐ[k] HJ k where
  toFun := HJ.mk
  invFun := HJ.val
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end HJRing

section HJInstances

variable {k : Type u} [Field k] [CharZero k]

noncomputable instance instCoalgebraHJ : Coalgebra k (HJ k) where
  comul :=
    let e := (hToHJAlgEquiv k).toLinearMap
    (TensorProduct.map e e).comp (hjComulAlg k).toLinearMap |>.comp
      (hToHJAlgEquiv k).symm.toLinearMap
  counit := (hCounitAlg k).toLinearMap.comp (hToHJAlgEquiv k).symm.toLinearMap
  coassoc := by
    let e := hToHJAlgEquiv k
    let e3 : H k ⊗[k] (H k ⊗[k] H k) →ₐ[k] HJ k ⊗[k] (HJ k ⊗[k] HJ k) :=
      Algebra.TensorProduct.map e.toAlgHom (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
    have hcoassocH : ∀ t : H k,
        Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
          (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (hComulAlg k t)) =
        Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (hComulAlg k t) :=
      fun t => Coalgebra.coassoc_apply (R := k) (A := H k) t
    have hcoassocJ : ∀ t : H k,
        Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
          (Algebra.TensorProduct.map (hjComulAlg k) (AlgHom.id k (H k)) (hjComulAlg k t)) =
        Algebra.TensorProduct.map (AlgHom.id k (H k)) (hjComulAlg k) (hjComulAlg k t) := by
      intro t
      let _ : Ring (H k ⊗[k] (H k ⊗[k] H k)) := Algebra.TensorProduct.instRing
      let assoc := Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
      let J12 : H k ⊗[k] (H k ⊗[k] H k) := assoc (twistJ k ⊗ₜ 1)
      let d1J : H k ⊗[k] (H k ⊗[k] H k) :=
        assoc (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k))
      let J23 : H k ⊗[k] (H k ⊗[k] H k) := 1 ⊗ₜ twistJ k
      let d2J : H k ⊗[k] (H k ⊗[k] H k) :=
        Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k)
      have hmapL : ∀ s : H k ⊗[k] H k,
          assoc (Algebra.TensorProduct.map (hjComulAlg k) (AlgHom.id k (H k)) s) =
            J12 * assoc (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) s) * J12 := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, mul_zero, zero_mul]
        | tmul a b =>
          have htm : hjComulAlg k a ⊗ₜ[k] b =
              (twistJ k ⊗ₜ[k] (1 : H k)) * (hComulAlg k a ⊗ₜ[k] b) *
                (twistJ k ⊗ₜ[k] (1 : H k)) := by
            change (twistJ k * hComulAlg k a * twistJ k) ⊗ₜ[k] b = _
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          change assoc (hjComulAlg k a ⊗ₜ[k] b) =
            J12 * assoc (hComulAlg k a ⊗ₜ[k] b) * J12
          rw [htm, map_mul, map_mul]
        | add s₁ s₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂, map_add, map_add, mul_add, add_mul]
      have hmapR : ∀ s : H k ⊗[k] H k,
          Algebra.TensorProduct.map (AlgHom.id k (H k)) (hjComulAlg k) s =
            J23 * Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) s * J23 := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, mul_zero, zero_mul]
        | tmul a b =>
          change a ⊗ₜ[k] (twistJ k * hComulAlg k b * twistJ k) =
            J23 * (a ⊗ₜ[k] hComulAlg k b) * J23
          dsimp only [J23]
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        | add s₁ s₂ h₁ h₂ =>
          rw [map_add, h₁, h₂, map_add, mul_add, add_mul]
      rw [hmapL, hmapR]
      change J12 * assoc (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k))
          (twistJ k * hComulAlg k t * twistJ k)) * J12 =
        J23 * Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k)
          (twistJ k * hComulAlg k t * twistJ k) * J23
      simp only [map_mul]
      change J12 * (d1J * assoc (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k))
              (hComulAlg k t)) * d1J) * J12 =
        J23 * (d2J * Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k)
              (hComulAlg k t) * d2J) * J23
      have hc1 : J12 * d1J = J23 * d2J := twistJ_cocycle
      have hc2 : d1J * J12 = d2J * J23 := twistJ_cocycle_inv
      have hmid := hcoassocH t
      generalize assoc (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k))
        (hComulAlg k t)) = mL at hmid ⊢
      generalize Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k)
        (hComulAlg k t) = mR at hmid ⊢
      have hassoc : ∀ x y z : H k ⊗[k] (H k ⊗[k] H k),
          x * (y * z * y) * x = (x * y) * z * (y * x) := fun x y z => by
        simp only [mul_assoc]
      rw [hassoc, hassoc, hc1, hc2, hmid]
    refine LinearMap.ext fun ⟨t⟩ => ?_
    have ht := congrArg e3 (hcoassocJ t)
    have hL : ∀ s : H k ⊗[k] H k,
        TensorProduct.assoc k (HJ k) (HJ k) (HJ k)
          ((TensorProduct.map ((TensorProduct.map e.toLinearMap e.toLinearMap).comp
              (hjComulAlg k).toLinearMap |>.comp e.symm.toLinearMap) LinearMap.id)
            (TensorProduct.map e.toLinearMap e.toLinearMap s)) =
        e3 (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
          (Algebra.TensorProduct.map (hjComulAlg k) (AlgHom.id k (H k)) s)) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change TensorProduct.assoc k _ _ _
          (TensorProduct.map e.toLinearMap e.toLinearMap (hjComulAlg k a) ⊗ₜ e b) =
          e3 (Algebra.TensorProduct.assoc k k k (H k) (H k) (H k) (hjComulAlg k a ⊗ₜ b))
        generalize hjComulAlg k a = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => rfl
        | add u v hu hv => simp [map_add, TensorProduct.add_tmul, hu, hv]
      | add u v hu hv => simp [map_add, hu, hv]
    have hR : ∀ s : H k ⊗[k] H k,
        (TensorProduct.map LinearMap.id ((TensorProduct.map e.toLinearMap e.toLinearMap).comp
            (hjComulAlg k).toLinearMap |>.comp e.symm.toLinearMap))
          (TensorProduct.map e.toLinearMap e.toLinearMap s) =
        e3 (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hjComulAlg k) s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change e a ⊗ₜ TensorProduct.map e.toLinearMap e.toLinearMap (hjComulAlg k b) =
          e3 (a ⊗ₜ hjComulAlg k b)
        generalize hjComulAlg k b = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => rfl
        | add u v hu hv => simp [map_add, TensorProduct.tmul_add, hu, hv]
      | add u v hu hv => simp [map_add, hu, hv]
    exact (hL (hjComulAlg k t)).trans (ht.trans (hR (hjComulAlg k t)).symm)
  rTensor_counit_comp_comul := by
    let e := hToHJAlgEquiv k
    refine LinearMap.ext fun ⟨t⟩ => ?_
    have h1 : Algebra.TensorProduct.lid k (H k)
        (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) (hjComulAlg k t)) = t := by
      change (Algebra.TensorProduct.lid k (H k)).toAlgHom
        (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k))
          (twistJ k * hComulAlg k t * twistJ k)) = t
      simp only [map_mul]
      change Algebra.TensorProduct.lid k (H k) _ * Algebra.TensorProduct.lid k (H k) _ *
        Algebra.TensorProduct.lid k (H k) _ = t
      rw [twistJ_counit_left, one_mul, mul_one]
      have hc := congrArg (TensorProduct.lid k (H k))
        (Coalgebra.rTensor_counit_comul (R := k) (A := H k) t)
      have heq : Algebra.TensorProduct.lid k (H k)
            (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) (hComulAlg k t)) =
          TensorProduct.lid k (H k)
            ((Coalgebra.counit (R := k)).rTensor (H k) (Coalgebra.comul t)) := by
        change Algebra.TensorProduct.lid k (H k)
            (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) (hComulAlg k t)) =
          TensorProduct.lid k (H k) (((hCounitAlg k).toLinearMap.rTensor (H k)) (hComulAlg k t))
        generalize hComulAlg k t = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      exact heq.trans (hc.trans (one_smul k t))
    have h2 : ∀ s : H k ⊗[k] H k,
        ((hCounitAlg k).toLinearMap.comp e.symm.toLinearMap).rTensor (HJ k)
          (TensorProduct.map e.toLinearMap e.toLinearMap s) =
        TensorProduct.map LinearMap.id e.toLinearMap
          (Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    change ((hCounitAlg k).toLinearMap.comp e.symm.toLinearMap).rTensor (HJ k)
      (TensorProduct.map e.toLinearMap e.toLinearMap (hjComulAlg k t)) = 1 ⊗ₜ e t
    rw [h2]; conv_rhs => rw [← h1]
    generalize Algebra.TensorProduct.map (hCounitAlg k) (AlgHom.id k (H k)) (hjComulAlg k t) = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
      change c ⊗ₜ[k] e x = (1 : k) ⊗ₜ[k] e (c • x)
      rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add u v hu hv => simp [map_add, TensorProduct.tmul_add, hu, hv]
  lTensor_counit_comp_comul := by
    let e := hToHJAlgEquiv k
    refine LinearMap.ext fun ⟨t⟩ => ?_
    have h1 : Algebra.TensorProduct.rid k k (H k)
        (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) (hjComulAlg k t)) = t := by
      change (Algebra.TensorProduct.rid k k (H k)).toAlgHom
        (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k)
          (twistJ k * hComulAlg k t * twistJ k)) = t
      simp only [map_mul]
      change Algebra.TensorProduct.rid k k (H k) _ * Algebra.TensorProduct.rid k k (H k) _ *
        Algebra.TensorProduct.rid k k (H k) _ = t
      rw [twistJ_counit_right, one_mul, mul_one]
      have hc := congrArg (TensorProduct.rid k (H k))
        (Coalgebra.lTensor_counit_comul (R := k) (A := H k) t)
      have heq : Algebra.TensorProduct.rid k k (H k)
            (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) (hComulAlg k t)) =
          TensorProduct.rid k (H k)
            ((Coalgebra.counit (R := k)).lTensor (H k) (Coalgebra.comul t)) := by
        change Algebra.TensorProduct.rid k k (H k)
            (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) (hComulAlg k t)) =
          TensorProduct.rid k (H k) (((hCounitAlg k).toLinearMap.lTensor (H k)) (hComulAlg k t))
        generalize hComulAlg k t = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      exact heq.trans (hc.trans (one_smul k t))
    have h2 : ∀ s : H k ⊗[k] H k,
        ((hCounitAlg k).toLinearMap.comp e.symm.toLinearMap).lTensor (HJ k)
          (TensorProduct.map e.toLinearMap e.toLinearMap s) =
        TensorProduct.map e.toLinearMap LinearMap.id
          (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp [map_add, hu, hv]
    change ((hCounitAlg k).toLinearMap.comp e.symm.toLinearMap).lTensor (HJ k)
      (TensorProduct.map e.toLinearMap e.toLinearMap (hjComulAlg k t)) = e t ⊗ₜ 1
    rw [h2]; conv_rhs => rw [← h1]
    generalize Algebra.TensorProduct.map (AlgHom.id k (H k)) (hCounitAlg k) (hjComulAlg k t) = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x c =>
      change e x ⊗ₜ[k] c = e (c • x) ⊗ₜ[k] (1 : k)
      rw [map_smul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add u v hu hv => simp [map_add, TensorProduct.add_tmul, hu, hv]

noncomputable instance instBialgebraHJ : Bialgebra k (HJ k) where
  counit_one := (hCounitAlg k).map_one
  mul_compr₂_counit := LinearMap.ext₂ fun x y => (hCounitAlg k).map_mul x.val y.val
  comul_one := by
    let e := (hToHJAlgEquiv k).toLinearMap
    change TensorProduct.map e e (hjComulAlg k 1) = 1
    rw [map_one]; rfl
  mul_compr₂_comul := by
    let e := hToHJAlgEquiv k
    let e2 : H k ⊗[k] H k →ₐ[k] HJ k ⊗[k] HJ k := Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
    exact LinearMap.ext₂ fun x y => by
      change e2 (hjComulAlg k (x.val * y.val)) = e2 (hjComulAlg k x.val) * e2 (hjComulAlg k y.val)
      rw [map_mul, map_mul]

private lemma hjAntipode_left (t : H k) :
    LinearMap.mul' k (H k) ((hjAntipode k).rTensor (H k) (hjComulAlg k t)) =
      algebraMap k (H k) (hCounitAlg k t) := by
  have hmid : ∀ s : H k ⊗[k] H k,
      LinearMap.mul' k (H k) ((hjAntipode k).rTensor (H k) (twistJ k * s * twistJ k)) =
        twistU k * LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) s) * twistU k := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hexp : twistJ k * (a ⊗ₜ[k] b) * twistJ k =
          (1 * a * 1) ⊗ₜ (ep k * b * ep k) + (1 * a * ga k) ⊗ₜ (ep k * b * em k) +
          (ga k * a * 1) ⊗ₜ (em k * b * ep k) + (ga k * a * ga k) ⊗ₜ (em k * b * em k) := by
        simp only [twistJ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]; abel
      rw [hexp]
      simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hjAntipode,
        LinearMap.coe_mk, AddHom.coe_mk, one_mul, mul_one, hAntipode_mul, hAntipode_gens.1]
      have hL1 : twistU k * ep k + (ga k * twistU k) * em k = 1 := by
        rw [twistU_comm_ep, mul_assoc, twistU_mul_em, ← mul_assoc, ga_sq, one_mul, ep_add_em]
      have hR1 : ∀ m : H k,
          twistU k * m * ep k + (twistU k * ga k) * m * em k = twistU k * m * twistU k := by
        intro m
        rw [show (twistU k * ga k) * m * em k = twistU k * m * (ga k * em k) by
          rw [mul_assoc (twistU k) (ga k) m, ga_comm m]; noncomm_ring,
          ← mul_add, ← twistU]
      calc twistU k * hAntipode k a * twistU k * (ep k * b * ep k) +
            twistU k * (ga k * hAntipode k a) * twistU k * (ep k * b * em k) +
            twistU k * (hAntipode k a * ga k) * twistU k * (em k * b * ep k) +
            twistU k * (ga k * (hAntipode k a * ga k)) * twistU k * (em k * b * em k)
          = twistU k * (hAntipode k a * (twistU k * ep k + (ga k * twistU k) * em k) * b) * ep k +
            (twistU k * ga k) * (hAntipode k a * (twistU k * ep k + (ga k * twistU k) * em k) * b) *
              em k := by noncomm_ring
        _ = twistU k * (hAntipode k a * b) * twistU k := by rw [hL1, mul_one, hR1]
    | add u v hu hv =>
      simp only [mul_add, add_mul, map_add, hu, hv]
  rw [show hjComulAlg k t = twistJ k * hComulAlg k t * twistJ k from rfl, hmid]
  have hH : LinearMap.mul' k (H k) ((hAntipode k).rTensor (H k) (hComulAlg k t)) =
      algebraMap k (H k) (hCounitAlg k t) :=
    LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H k)) t
  rw [hH, algebraMap_eq, mul_smul_comm, smul_mul_assoc, mul_one, twistU_sq]

private lemma hjAntipode_right (t : H k) :
    LinearMap.mul' k (H k) ((hjAntipode k).lTensor (H k) (hjComulAlg k t)) =
      algebraMap k (H k) (hCounitAlg k t) := by
  have hmid' : ∀ s : H k ⊗[k] H k,
      LinearMap.mul' k (H k) ((hjAntipode k).lTensor (H k) (twistJ k * s * twistJ k)) =
        LinearMap.mul' k (H k) ((hAntipode k).lTensor (H k) s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hexp : twistJ k * (a ⊗ₜ[k] b) * twistJ k =
          (1 * a * 1) ⊗ₜ (ep k * b * ep k) + (1 * a * ga k) ⊗ₜ (ep k * b * em k) +
          (ga k * a * 1) ⊗ₜ (em k * b * ep k) + (ga k * a * ga k) ⊗ₜ (em k * b * em k) := by
        simp only [twistJ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]; abel
      rw [hexp]
      simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply, hjAntipode,
        LinearMap.coe_mk, AddHom.coe_mk, one_mul, mul_one, hAntipode_mul, antipode_ep, antipode_em]
      have hM : twistU k * ep k + ga k * (twistU k * em k) = 1 := by
        rw [twistU_comm_ep, twistU_mul_em, ← mul_assoc, ga_sq, one_mul, ep_add_em]
      calc a * (twistU k * (ep k * (hAntipode k b * ep k)) * twistU k) +
            a * ga k * (twistU k * (em k * (hAntipode k b * ep k)) * twistU k) +
            ga k * a * (twistU k * (ep k * (hAntipode k b * em k)) * twistU k) +
            ga k * a * ga k * (twistU k * (em k * (hAntipode k b * em k)) * twistU k)
          = a * (twistU k * ep k + ga k * (twistU k * em k)) * hAntipode k b *
              (ep k * twistU k) +
            ga k * (a * (twistU k * ep k + ga k * (twistU k * em k)) * hAntipode k b) *
              (em k * twistU k) := by noncomm_ring
        _ = (a * hAntipode k b) * (ep k * twistU k) +
              ga k * (a * hAntipode k b) * (em k * twistU k) := by rw [hM, mul_one]
        _ = a * hAntipode k b := by
            rw [ep_mul_twistU, em_mul_twistU]
            have : ga k * (a * hAntipode k b) * (ga k * em k) = (a * hAntipode k b) * em k := by
              rw [mul_assoc (ga k), ← mul_assoc (a * hAntipode k b), ← ga_comm _,
                ← mul_assoc, ← mul_assoc, ga_sq, one_mul]
            rw [this, ← mul_add, ep_add_em, mul_one]
    | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv]
  rw [show hjComulAlg k t = twistJ k * hComulAlg k t * twistJ k from rfl, hmid']
  exact LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H k)) t

noncomputable instance instHopfAlgebraHJ : HopfAlgebra k (HJ k) where
  antipode :=
    (hToHJAlgEquiv k).toLinearMap.comp (hjAntipode k) |>.comp (hToHJAlgEquiv k).symm.toLinearMap
  mul_antipode_rTensor_comul := by
    let e := hToHJAlgEquiv k
    refine LinearMap.ext fun ⟨t⟩ => ?_
    have h1 : ∀ s : H k ⊗[k] H k,
        LinearMap.mul' k (HJ k)
          (((e.toLinearMap.comp (hjAntipode k)).comp e.symm.toLinearMap).rTensor (HJ k)
            (TensorProduct.map e.toLinearMap e.toLinearMap s)) =
        e (LinearMap.mul' k (H k) ((hjAntipode k).rTensor (H k) s)) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hjComulAlg k t)).trans (by rw [hjAntipode_left]; rfl)
  mul_antipode_lTensor_comul := by
    let e := hToHJAlgEquiv k
    refine LinearMap.ext fun ⟨t⟩ => ?_
    have h1 : ∀ s : H k ⊗[k] H k,
        LinearMap.mul' k (HJ k)
          (((e.toLinearMap.comp (hjAntipode k)).comp e.symm.toLinearMap).lTensor (HJ k)
            (TensorProduct.map e.toLinearMap e.toLinearMap s)) =
        e (LinearMap.mul' k (H k) ((hjAntipode k).lTensor (H k) s)) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hjComulAlg k t)).trans (by rw [hjAntipode_right]; rfl)

end HJInstances

/-! ## 6. Skew-primitives of `H k` and `HJ k` -/

/-- Exterior degree `0, 1, 2` of a basis element in `Λ(z, w)`. -/
def extDeg (u : Idx) : ℕ := (if u.2.1 then 1 else 0) + (if u.2.2 then 1 else 0)

section SkewPrimBase

variable {k : Type u} [Field k]

/-- Bilinear coordinate functional on `H k ⊗[k] H k`. -/
noncomputable def tcoeff (k : Type u) [Field k] (p q : Idx) : (H k ⊗[k] H k) →ₗ[k] k :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => x p * y q
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun _ _ => by simp [mul_left_comm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [mul_assoc] }

@[simp] private lemma tcoeff_tmul (p q : Idx) (x y : H k) :
    tcoeff k p q (x ⊗ₜ y) = x p * y q := rfl

/-- The element `gz ∈ H k` is a nontrivial `(1, gr)`-skew-primitive. -/
lemma hasNontrivialSkewPrim_H :
    IsGroupLikeElem k (1 : H k) ∧ IsGroupLikeElem k (gr k) ∧
      Coalgebra.comul (R := k) (gz k) = (1 : H k) ⊗ₜ[k] gz k + gz k ⊗ₜ[k] gr k ∧
      ¬ ∃ c : k, gz k = c • ((1 : H k) - gr k) := by
  refine ⟨IsGroupLikeElem.one,
    ⟨hCounit_gens.2.1, hComul_gens.2.1⟩, hComul_gens.2.2.2.1, ?_⟩
  rintro ⟨c, hc⟩
  have := congrArg (fun f : H k => f iz) hc
  simp [gz, gr, one_def, iz, oneIdx, grpOne, ir] at this

private lemma eb_mul_deg (u v w : Idx) (h : (eb (k := k) u * eb (k := k) v) w ≠ 0) :
    extDeg w = extDeg u + extDeg v := by
  rw [eb_mul] at h
  rcases u with ⟨g₁, z₁, w₁⟩; rcases v with ⟨g₂, z₂, w₂⟩
  simp only [mulIdx, actE] at h
  generalize oddR g₂.2.1 = ro at h
  generalize decide (g₂.2.2 = 1) = so at h
  cases z₁ <;> cases w₁ <;> cases z₂ <;> cases w₂ <;> cases ro <;> cases so <;>
    simp [actEPair, extMul, evalOpt] at h <;>
    (rw [bsign] at h; simp at h; rcases h with ⟨rfl, _⟩; rfl)

private lemma eb_mul_oddR (u v w : Idx) (h : (eb (k := k) u * eb (k := k) v) w ≠ 0) :
    oddR w.1.2.1 = xor (oddR u.1.2.1) (oddR v.1.2.1) := by
  rw [eb_mul] at h
  cases hmv : mulIdx u v with
  | none => simp [hmv, evalOpt] at h
  | some q =>
    rw [hmv, evalOpt, bsign] at h
    simp only [H_smul_apply, eb_apply'] at h
    have hw : w = q.2 := by by_contra hne; simp [hne] at h
    have hq : q.2.1 = grpMul u.1 v.1 := by
      simp only [mulIdx, Option.map_eq_some_iff] at hmv
      rcases hmv with ⟨_, _, rfl⟩; rfl
    rw [hw, hq]; simp only [grpMul, oddR_add]
    split_ifs <;> simp [oddR_neg]

private lemma hComul_eb_deg0 (g : Grp) :
    hComulAlg k (eb (k := k) (g, (false, false))) =
      (eb (k := k) (g, (false, false)) : H k) ⊗ₜ[k] eb (k := k) (g, (false, false)) := by
  have hf := eb_factor (k := k) (g, (false, false))
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hf
  rw [hf]
  rcases hComul_gens (k := k) with ⟨ca, cr, cs, _, _⟩
  simp only [map_mul, map_pow, ca, cr, cs]
  have hpa : (ga k ⊗ₜ[k] ga k) ^ g.1.val = (ga k ^ g.1.val) ⊗ₜ[k] (ga k ^ g.1.val) := by
    rcases zmod2_cases g.1 with h | h <;>
      simp [h, show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
        Algebra.TensorProduct.one_def]
  have hpr : (gr k ⊗ₜ[k] gr k) ^ g.2.1.val = (gr k ^ g.2.1.val) ⊗ₜ[k] (gr k ^ g.2.1.val) := by
    rcases zmod4_cases g.2.1 with h | h | h | h <;>
      simp [h, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
        pow_succ, pow_zero, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  have hps : (gs k ⊗ₜ[k] gs k) ^ g.2.2.val = (gs k ^ g.2.2.val) ⊗ₜ[k] (gs k ^ g.2.2.val) := by
    rcases zmod2_cases g.2.2 with h | h <;>
      simp [h, show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
        Algebra.TensorProduct.one_def]
  rw [hpa, hpr, hps, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma add_ne_zero_or {a b : k} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2, add_zero])

private lemma hComul_eb_deg (u p q : Idx) (h : tcoeff k p q (hComulAlg k (eb (k := k) u)) ≠ 0) :
    extDeg p + extDeg q = extDeg u := by
  rcases u with ⟨g, ez, ew⟩
  have hg := hComul_eb_deg0 (k := k) g
  have hfac : eb (k := k) (g, (ez, ew)) =
      eb (k := k) (g, (false, false)) * (if ez then gz k else 1) * (if ew then gw k else 1) := by
    rw [eb_factor (g, (ez, ew)), eb_factor (g, (false, false))]; simp
  rw [hfac, map_mul (hComulAlg k), map_mul (hComulAlg k), hg] at h
  rcases hComul_gens (k := k) with ⟨_, _, _, cz, cw⟩
  have hterm : ∀ a b : Idx,
      extDeg a + extDeg b = extDeg (g, (ez, ew)) →
      (eb (k := k) (g, (false, false)) * eb (k := k) a) p *
        (eb (k := k) (g, (false, false)) * eb (k := k) b) q ≠ 0 →
      extDeg p + extDeg q = extDeg (g, (ez, ew)) := by
    intro a b hab hne
    have h1 := eb_mul_deg (g, (false, false)) a p (left_ne_zero_of_mul hne)
    have h2 := eb_mul_deg (g, (false, false)) b q (right_ne_zero_of_mul hne)
    have h0 : extDeg (g, (false, false)) = 0 := rfl
    omega
  cases ez <;> cases ew
  · simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one, cw, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul] at h
    rcases add_ne_zero_or h with h | h
    · exact hterm oneIdx iw rfl (by rw [← one_def, mul_one]; exact h)
    · exact hterm iw ir3 rfl h
  · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one, cz, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul] at h
    rcases add_ne_zero_or h with h | h
    · exact hterm oneIdx iz rfl (by rw [← one_def, mul_one]; exact h)
    · exact hterm iz ir rfl h
  · simp only [↓reduceIte, cz, cw, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      map_add, tcoeff_tmul, mul_one, mul_assoc] at h
    rcases add_ne_zero_or h with h | h
    · rcases add_ne_zero_or h with h | h
      · have hzw : gz k * gw k = eb (k := k) ((0, 0, 0), (true, true)) := by
          rw [gz, gw, eb_mul]; exact evalOpt_false _
        rw [hzw] at h
        exact hterm oneIdx ((0, 0, 0), (true, true)) rfl (by rw [← one_def, mul_one]; exact h)
      · have hrw : gr k * gw k = eb (k := k) ((0, 1, 0), (false, true)) := by
          rw [gr, gw, eb_mul]; exact evalOpt_false _
        rw [hrw] at h
        exact hterm iz ((0, 1, 0), (false, true)) rfl h
    · rcases add_ne_zero_or h with h | h
      · have hzr3 : gz k * gr3 k = -eb (k := k) ((0, 3, 0), (true, false)) := by
          rw [gz, gr3, eb_mul]; exact evalOpt_true _
        rw [hzr3, mul_neg, H_neg_apply, mul_neg, neg_ne_zero] at h
        exact hterm iw ((0, 3, 0), (true, false)) rfl h
      · have hzw : gz k * gw k = eb (k := k) ((0, 0, 0), (true, true)) := by
          rw [gz, gw, eb_mul]; exact evalOpt_false _
        rw [hzw, gr_gr3, mul_one] at h
        exact hterm ((0, 0, 0), (true, true)) oneIdx rfl (by rw [← one_def, mul_one]; exact h)

end SkewPrimBase

section SkewPrimHJ

variable {k : Type u} [Field k] [CharZero k]

private lemma mul_J_deg_supp (s : H k ⊗[k] H k) (p q : Idx)
    (hs : ∀ p' q' : Idx, extDeg p' = extDeg p → extDeg q' = extDeg q →
      tcoeff k p' q' s = 0) :
    tcoeff k p q (twistJ k * s * twistJ k) = 0 := by
  have hL : ∀ (a b : H k) (t : H k ⊗[k] H k),
      (∀ u w, (a * eb (k := k) w) u ≠ 0 → extDeg w = extDeg u) →
      (∀ u w, (b * eb (k := k) w) u ≠ 0 → extDeg w = extDeg u) →
      (∀ p' q', extDeg p' = extDeg p → extDeg q' = extDeg q → tcoeff k p' q' t = 0) →
      ∀ p' q', extDeg p' = extDeg p → extDeg q' = extDeg q →
        tcoeff k p' q' ((a ⊗ₜ[k] b) * t) = 0 := by
    intro a b t ha hb ht p' q' hp' hq'
    have hlin : (tcoeff k p' q').comp (LinearMap.mulLeft k (a ⊗ₜ[k] b)) =
        ∑ u : Idx, ∑ v : Idx, ((a * eb (k := k) u) p' * (b * eb (k := k) v) q') • tcoeff k u v := by
      refine TensorProduct.ext' fun x y => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, tcoeff_tmul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      have hx : (a * x) p' = ∑ u : Idx, (a * eb (k := k) u) p' * x u := by
        conv_lhs => rw [decomp x]
        simp only [Finset.mul_sum, mul_smul_comm, H_sum_apply, H_smul_apply, mul_comm]
      have hy : (b * y) q' = ∑ v : Idx, (b * eb (k := k) v) q' * y v := by
        conv_lhs => rw [decomp y]
        simp only [Finset.mul_sum, mul_smul_comm, H_sum_apply, H_smul_apply, mul_comm]
      rw [hx, hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have := LinearMap.congr_fun hlin t
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hau : (a * eb (k := k) u) p' = 0
    · simp [hau]
    by_cases hbv : (b * eb (k := k) v) q' = 0
    · simp [hbv]
    rw [ht u v ((ha p' u hau).trans hp') ((hb q' v hbv).trans hq'), mul_zero]
  have hdeg0 : ∀ g ∈ ({1, ga k, ep k, em k} : Set (H k)),
      ∀ u w : Idx, (g * eb (k := k) w) u ≠ 0 → extDeg w = extDeg u := by
    rintro g (rfl | rfl | rfl | rfl) u w h
    · rw [one_mul, eb_apply'] at h; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h)
    · exact ((eb_mul_deg ia w u h).trans (zero_add _)).symm
    · simp only [ep, smul_mul_assoc, add_mul, one_mul, H_smul_apply, H_add_apply] at h
      have h' : eb (k := k) w u ≠ 0 ∨ ((gs k) * eb (k := k) w) u ≠ 0 := by
        by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2]; simp)
      rcases h' with h' | h'
      · rw [eb_apply'] at h'; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h')
      · exact ((eb_mul_deg is_ w u h').trans (zero_add _)).symm
    · simp only [em, smul_mul_assoc, sub_mul, one_mul, H_smul_apply, H_sub_apply] at h
      have h' : eb (k := k) w u ≠ 0 ∨ ((gs k) * eb (k := k) w) u ≠ 0 := by
        by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2]; simp)
      rcases h' with h' | h'
      · rw [eb_apply'] at h'; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h')
      · exact ((eb_mul_deg is_ w u h').trans (zero_add _)).symm
  have hdeg0R : ∀ g ∈ ({1, ga k, ep k, em k} : Set (H k)),
      ∀ u w : Idx, (eb (k := k) w * g) u ≠ 0 → extDeg w = extDeg u := by
    rintro g (rfl | rfl | rfl | rfl) u w h
    · rw [mul_one, eb_apply'] at h; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h)
    · exact ((eb_mul_deg w ia u h).trans (add_zero _)).symm
    · simp only [ep, mul_smul_comm, mul_add, mul_one, H_smul_apply, H_add_apply] at h
      have h' : eb (k := k) w u ≠ 0 ∨ (eb (k := k) w * gs k) u ≠ 0 := by
        by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2]; simp)
      rcases h' with h' | h'
      · rw [eb_apply'] at h'; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h')
      · exact ((eb_mul_deg w is_ u h').trans (add_zero _)).symm
    · simp only [em, mul_smul_comm, mul_sub, mul_one, H_smul_apply, H_sub_apply] at h
      have h' : eb (k := k) w u ≠ 0 ∨ (eb (k := k) w * gs k) u ≠ 0 := by
        by_contra hc; push Not at hc; exact h (by rw [hc.1, hc.2]; simp)
      rcases h' with h' | h'
      · rw [eb_apply'] at h'; exact (if heq : u = w then heq ▸ rfl else absurd (by simp [heq]) h')
      · exact ((eb_mul_deg w is_ u h').trans (add_zero _)).symm
  have hJs : ∀ p' q', extDeg p' = extDeg p → extDeg q' = extDeg q →
      tcoeff k p' q' (twistJ k * s) = 0 := by
    intro p' q' hp' hq'
    rw [twistJ, add_mul, map_add,
      hL 1 (ep k) s (hdeg0 1 (by simp)) (hdeg0 (ep k) (by simp)) hs p' q' hp' hq',
      hL (ga k) (em k) s (hdeg0 (ga k) (by simp)) (hdeg0 (em k) (by simp))
        hs p' q' hp' hq', add_zero]
  have hR : ∀ (a b : H k) (t : H k ⊗[k] H k),
      (∀ u w, (eb (k := k) w * a) u ≠ 0 → extDeg w = extDeg u) →
      (∀ u w, (eb (k := k) w * b) u ≠ 0 → extDeg w = extDeg u) →
      (∀ p' q', extDeg p' = extDeg p → extDeg q' = extDeg q → tcoeff k p' q' t = 0) →
      tcoeff k p q (t * (a ⊗ₜ[k] b)) = 0 := by
    intro a b t ha hb ht
    have hlin : (tcoeff k p q).comp (LinearMap.mulRight k (a ⊗ₜ[k] b)) =
        ∑ u : Idx, ∑ v : Idx, ((eb (k := k) u * a) p * (eb (k := k) v * b) q) • tcoeff k u v := by
      refine TensorProduct.ext' fun x y => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, tcoeff_tmul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      have hx : (x * a) p = ∑ u : Idx, (eb (k := k) u * a) p * x u := by
        conv_lhs => rw [decomp x]
        simp only [Finset.sum_mul, smul_mul_assoc, H_sum_apply, H_smul_apply]
        exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      have hy : (y * b) q = ∑ v : Idx, (eb (k := k) v * b) q * y v := by
        conv_lhs => rw [decomp y]
        simp only [Finset.sum_mul, smul_mul_assoc, H_sum_apply, H_smul_apply]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [hx, hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have := LinearMap.congr_fun hlin t
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hau : (eb (k := k) u * a) p = 0
    · simp [hau]
    by_cases hbv : (eb (k := k) v * b) q = 0
    · simp [hbv]
    rw [ht u v (ha p u hau) (hb q v hbv), mul_zero]
  rw [show twistJ k * s * twistJ k = twistJ k * s * (1 ⊗ₜ[k] ep k) + twistJ k * s * (ga k ⊗ₜ[k] em k) by rw [twistJ, mul_add], map_add,
    hR 1 (ep k) _ (hdeg0R 1 (by simp)) (hdeg0R (ep k) (by simp)) hJs,
    hR (ga k) (em k) _ (hdeg0R (ga k) (by simp)) (hdeg0R (em k) (by simp)) hJs, add_zero]

private lemma hjComul_eb_deg (u p q : Idx) (h : tcoeff k p q (hjComulAlg k (eb (k := k) u)) ≠ 0) :
    extDeg p + extDeg q = extDeg u := by
  by_contra hne
  apply h
  exact mul_J_deg_supp (hComulAlg k (eb (k := k) u)) p q fun p' q' hp' hq' => by
    by_contra hne'
    exact hne (hp' ▸ hq' ▸ hComul_eb_deg u p' q' hne')

/-- For `extDeg u ≤ 1`, every nonzero `(p, q)` term of `hjComulAlg k (eb (k := k) u)` satisfies:
- if `extDeg p = 0`, then `oddR p.1.2.1 = oddR q.1.2.1`;
- if `extDeg p = 1` and `extDeg q = 0`, then `oddR p.1.2.1 = !oddR q.1.2.1`. -/
private lemma hjComul_eb_oddR (u p q : Idx) (hu : extDeg u ≤ 1)
    (h : tcoeff k p q (hjComulAlg k (eb (k := k) u)) ≠ 0) :
    (extDeg p = 0 → oddR p.1.2.1 = oddR q.1.2.1) ∧
    (extDeg p = 1 → extDeg q = 0 → oddR p.1.2.1 = !oddR q.1.2.1) := by
  have hsupp : ∃ p' q' : Idx,
      extDeg p' = extDeg p ∧ extDeg q' = extDeg q ∧
      oddR p'.1.2.1 = oddR p.1.2.1 ∧ oddR q'.1.2.1 = oddR q.1.2.1 ∧
      tcoeff k p' q' (hComulAlg k (eb (k := k) u)) ≠ 0 := by
    have hpres : ∀ (s : H k ⊗[k] H k),
        tcoeff k p q (twistJ k * s * twistJ k) ≠ 0 →
        ∃ p' q' : Idx,
          extDeg p' = extDeg p ∧ extDeg q' = extDeg q ∧
          oddR p'.1.2.1 = oddR p.1.2.1 ∧ oddR q'.1.2.1 = oddR q.1.2.1 ∧
          tcoeff k p' q' s ≠ 0 := by
      intro s hne
      have hmem : ∀ g ∈ ({1, ga k, ep k, em k} : Set (H k)),
          ∀ a w : Idx, ((g * eb (k := k) w) a ≠ 0 ∨ (eb (k := k) w * g) a ≠ 0) →
            extDeg w = extDeg a ∧ oddR w.1.2.1 = oddR a.1.2.1 := by
        have hbase : ∀ idx ∈ ({oneIdx, ia, is_} : Set Idx),
            ∀ a w : Idx, ((eb (k := k) idx) * eb (k := k) w) a ≠ 0 ∨ ((eb (k := k) w) * eb (k := k) idx) a ≠ 0 →
              extDeg w = extDeg a ∧ oddR w.1.2.1 = oddR a.1.2.1 := by
          rintro idx (rfl | rfl | rfl) a w (hw | hw)
          · exact ⟨((eb_mul_deg oneIdx w a hw).trans (zero_add _)).symm, ((eb_mul_oddR oneIdx w a hw).trans (Bool.false_xor _)).symm⟩
          · exact ⟨((eb_mul_deg w oneIdx a hw).trans (add_zero _)).symm,
              ((eb_mul_oddR w oneIdx a hw).trans (Bool.xor_false _)).symm⟩
          · exact ⟨((eb_mul_deg ia w a hw).trans (zero_add _)).symm, ((eb_mul_oddR ia w a hw).trans (Bool.false_xor _)).symm⟩
          · exact ⟨((eb_mul_deg w ia a hw).trans (add_zero _)).symm,
              ((eb_mul_oddR w ia a hw).trans (Bool.xor_false _)).symm⟩
          · exact ⟨((eb_mul_deg is_ w a hw).trans (zero_add _)).symm, ((eb_mul_oddR is_ w a hw).trans (Bool.false_xor _)).symm⟩
          · exact ⟨((eb_mul_deg w is_ a hw).trans (add_zero _)).symm,
              ((eb_mul_oddR w is_ a hw).trans (Bool.xor_false _)).symm⟩
        rintro g (rfl | rfl | rfl | rfl) a w (hw | hw)
        · exact hbase oneIdx (by simp) a w (Or.inl hw)
        · exact hbase oneIdx (by simp) a w (Or.inr hw)
        · exact hbase ia (by simp) a w (Or.inl hw)
        · exact hbase ia (by simp) a w (Or.inr hw)
        · simp only [ep, smul_mul_assoc, add_mul, one_def, gs, H_smul_apply, H_add_apply] at hw
          have h2 := right_ne_zero_of_mul hw
          rcases add_ne_zero_or h2 with h' | h'
          · exact hbase oneIdx (by simp) a w (Or.inl h')
          · exact hbase is_ (by simp) a w (Or.inl h')
        · rw [ep, mul_smul_comm, H_smul_apply] at hw
          have h2 := right_ne_zero_of_mul hw
          rw [mul_add, one_def, gs, H_add_apply] at h2
          rcases add_ne_zero_or h2 with h' | h'
          · exact hbase oneIdx (by simp) a w (Or.inr h')
          · exact hbase is_ (by simp) a w (Or.inr h')
        · rw [em, smul_mul_assoc, H_smul_apply] at hw
          have h2 := right_ne_zero_of_mul hw
          rw [sub_mul, one_def, gs, H_sub_apply, sub_eq_add_neg] at h2
          rcases add_ne_zero_or h2 with h' | h'
          · exact hbase oneIdx (by simp) a w (Or.inl h')
          · exact hbase is_ (by simp) a w (Or.inl (neg_ne_zero.mp h'))
        · rw [em, mul_smul_comm, H_smul_apply] at hw
          have h2 := right_ne_zero_of_mul hw
          rw [mul_sub, one_def, gs, H_sub_apply, sub_eq_add_neg] at h2
          rcases add_ne_zero_or h2 with h' | h'
          · exact hbase oneIdx (by simp) a w (Or.inr h')
          · exact hbase is_ (by simp) a w (Or.inr (neg_ne_zero.mp h'))
      have unR : ∀ (a b : H k) (t : H k ⊗[k] H k),
          a ∈ ({1, ga k, ep k, em k} : Set (H k)) →
          b ∈ ({1, ga k, ep k, em k} : Set (H k)) →
          tcoeff k p q (t * (a ⊗ₜ b)) ≠ 0 →
          ∃ p1 q1 : Idx,
            extDeg p1 = extDeg p ∧ extDeg q1 = extDeg q ∧
            oddR p1.1.2.1 = oddR p.1.2.1 ∧ oddR q1.1.2.1 = oddR q.1.2.1 ∧
            tcoeff k p1 q1 t ≠ 0 := by
        intro a b t ha hb ht
        by_contra hall; push Not at hall; apply ht
        have hlin : (tcoeff k p q).comp (LinearMap.mulRight k (a ⊗ₜ[k] b)) =
            ∑ i : Idx, ∑ j : Idx, ((eb (k := k) i * a) p * (eb (k := k) j * b) q) • tcoeff k i j := by
          refine TensorProduct.ext' fun x y => ?_
          simp only [LinearMap.comp_apply, LinearMap.mulRight_apply,
            Algebra.TensorProduct.tmul_mul_tmul, tcoeff_tmul, LinearMap.sum_apply,
            LinearMap.smul_apply, smul_eq_mul]
          have hx : (x * a) p = ∑ i : Idx, (eb (k := k) i * a) p * x i := by
            conv_lhs => rw [decomp x]
            simp only [Finset.sum_mul, smul_mul_assoc, H_sum_apply, H_smul_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hy : (y * b) q = ∑ j : Idx, (eb (k := k) j * b) q * y j := by
            conv_lhs => rw [decomp y]
            simp only [Finset.sum_mul, smul_mul_assoc, H_sum_apply, H_smul_apply]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hx, hy, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hv := LinearMap.congr_fun hlin t
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul] at hv
        rw [hv]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : (eb (k := k) i * a) p = 0; · simp [hi]
        by_cases hj : (eb (k := k) j * b) q = 0; · simp [hj]
        rcases hmem a ha p i (Or.inr hi) with ⟨hdi, hoi⟩
        rcases hmem b hb q j (Or.inr hj) with ⟨hdj, hoj⟩
        rw [hall i j hdi hdj hoi hoj, mul_zero]
      have unL : ∀ (p1 q1 : Idx) (a b : H k),
          a ∈ ({1, ga k, ep k, em k} : Set (H k)) →
          b ∈ ({1, ga k, ep k, em k} : Set (H k)) →
          tcoeff k p1 q1 ((a ⊗ₜ b) * s) ≠ 0 →
          ∃ p2 q2 : Idx,
            extDeg p2 = extDeg p1 ∧ extDeg q2 = extDeg q1 ∧
            oddR p2.1.2.1 = oddR p1.1.2.1 ∧ oddR q2.1.2.1 = oddR q1.1.2.1 ∧
            tcoeff k p2 q2 s ≠ 0 := by
        intro p1 q1 a b ha hb ht
        by_contra hall; push Not at hall; apply ht
        have hlin : (tcoeff k p1 q1).comp (LinearMap.mulLeft k (a ⊗ₜ[k] b)) =
            ∑ i : Idx, ∑ j : Idx, ((a * eb (k := k) i) p1 * (b * eb (k := k) j) q1) • tcoeff k i j := by
          refine TensorProduct.ext' fun x y => ?_
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
            Algebra.TensorProduct.tmul_mul_tmul, tcoeff_tmul, LinearMap.sum_apply,
            LinearMap.smul_apply, smul_eq_mul]
          have hx : (a * x) p1 = ∑ i : Idx, (a * eb (k := k) i) p1 * x i := by
            conv_lhs => rw [decomp x]
            simp only [Finset.mul_sum, mul_smul_comm, H_sum_apply, H_smul_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hy : (b * y) q1 = ∑ j : Idx, (b * eb (k := k) j) q1 * y j := by
            conv_lhs => rw [decomp y]
            simp only [Finset.mul_sum, mul_smul_comm, H_sum_apply, H_smul_apply]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hx, hy, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hv := LinearMap.congr_fun hlin s
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul] at hv
        rw [hv]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : (a * eb (k := k) i) p1 = 0; · simp [hi]
        by_cases hj : (b * eb (k := k) j) q1 = 0; · simp [hj]
        rcases hmem a ha p1 i (Or.inl hi) with ⟨hdi, hoi⟩
        rcases hmem b hb q1 j (Or.inl hj) with ⟨hdj, hoj⟩
        rw [hall i j hdi hdj hoi hoj, mul_zero]
      rw [twistJ, mul_add, map_add] at hne
      obtain ⟨p1, q1, dp1, dq1, op1, oq1, h1⟩ :
          ∃ p1 q1, extDeg p1 = extDeg p ∧ extDeg q1 = extDeg q ∧
            oddR p1.1.2.1 = oddR p.1.2.1 ∧ oddR q1.1.2.1 = oddR q.1.2.1 ∧
            tcoeff k p1 q1 (twistJ k * s) ≠ 0 := by
        rcases add_ne_zero_or hne with hne | hne
        · exact unR 1 (ep k) _ (by simp) (by simp) hne
        · exact unR (ga k) (em k) _ (by simp) (by simp) hne
      rw [twistJ, add_mul, map_add] at h1
      obtain ⟨p2, q2, dp2, dq2, op2, oq2, h2⟩ :
          ∃ p2 q2, extDeg p2 = extDeg p1 ∧ extDeg q2 = extDeg q1 ∧
            oddR p2.1.2.1 = oddR p1.1.2.1 ∧ oddR q2.1.2.1 = oddR q1.1.2.1 ∧
            tcoeff k p2 q2 s ≠ 0 := by
        rcases add_ne_zero_or h1 with h1 | h1
        · exact unL p1 q1 1 (ep k) (by simp) (by simp) h1
        · exact unL p1 q1 (ga k) (em k) (by simp) (by simp) h1
      exact ⟨p2, q2, dp2.trans dp1, dq2.trans dq1, op2.trans op1, oq2.trans oq1, h2⟩
    exact hpres (hComulAlg k (eb (k := k) u)) h
  rcases hsupp with ⟨p', q', dp, dq, op, oq, h'⟩
  rw [← dp, ← dq, ← op, ← oq]
  rcases u with ⟨g, ez, ew⟩
  have hg := hComul_eb_deg0 (k := k) g
  have hfac : (eb (k := k) (g, (ez, ew)) : H k) =
      eb (k := k) (g, (false, false)) * (if ez then gz k else 1) * (if ew then gw k else 1) := by
    rw [eb_factor (g, (ez, ew)), eb_factor (g, (false, false))]; simp
  rw [hfac, map_mul (hComulAlg k), map_mul (hComulAlg k), hg] at h'
  rcases hComul_gens (k := k) with ⟨_, _, _, cz, cw⟩
  cases ez <;> cases ew
  · simp [eb_apply'] at h'; rcases h' with ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, fun h1 => absurd h1 (by simp [extDeg])⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one, cw, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul] at h'
    rcases add_ne_zero_or h' with h' | h'
    · have hp1 : p' = (g, (false, false)) := by
        have := left_ne_zero_of_mul h'; rw [eb_apply'] at this
        by_contra hne; simp [hne] at this
      have hq1 := eb_mul_oddR (g, (false, false)) iw q' (right_ne_zero_of_mul h')
      subst hp1
      exact ⟨fun _ => (hq1.trans (Bool.xor_false _)).symm, fun h1 => absurd h1 (by simp [extDeg])⟩
    · have hp1 := eb_mul_oddR (g, (false, false)) iw p' (left_ne_zero_of_mul h')
      have hq1 := eb_mul_oddR (g, (false, false)) ir3 q' (right_ne_zero_of_mul h')
      have hdp := eb_mul_deg (g, (false, false)) iw p' (left_ne_zero_of_mul h')
      refine ⟨fun h0 => absurd (h0.symm.trans hdp) (by simp [extDeg, iw]), fun _ _ => ?_⟩
      rw [hp1, hq1, show oddR iw.1.2.1 = false from rfl, show oddR ir3.1.2.1 = true from rfl]
      cases oddR g.2.1 <;> rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one, cz, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul] at h'
    rcases add_ne_zero_or h' with h' | h'
    · have hp1 : p' = (g, (false, false)) := by
        have := left_ne_zero_of_mul h'; rw [eb_apply'] at this
        by_contra hne; simp [hne] at this
      have hq1 := eb_mul_oddR (g, (false, false)) iz q' (right_ne_zero_of_mul h')
      subst hp1
      exact ⟨fun _ => (hq1.trans (Bool.xor_false _)).symm, fun h1 => absurd h1 (by simp [extDeg])⟩
    · have hp1 := eb_mul_oddR (g, (false, false)) iz p' (left_ne_zero_of_mul h')
      have hq1 := eb_mul_oddR (g, (false, false)) ir q' (right_ne_zero_of_mul h')
      have hdp := eb_mul_deg (g, (false, false)) iz p' (left_ne_zero_of_mul h')
      refine ⟨fun h0 => absurd (h0.symm.trans hdp) (by simp [extDeg, iz]), fun _ _ => ?_⟩
      rw [hp1, hq1, show oddR iz.1.2.1 = false from rfl, show oddR ir.1.2.1 = true from rfl]
      cases oddR g.2.1 <;> rfl
  · exfalso; exact absurd hu (by simp [extDeg])

/-- Explicit formula for `hjComulAlg k` on every degree-0 basis element `eb (k := k) ((ea, er, es), (F, F))`. -/
private lemma hjComul_deg0 (ea : ZMod 2) (er : ZMod 4) (es : ZMod 2) :
    let b := fun a r => (eb (k := k) ((a, r, es), (false, false)) : H k)
    hjComulAlg k (b ea er) =
      if oddR er = false then b ea er ⊗ₜ b ea er
      else (2 : k)⁻¹ •
        (b 0 er ⊗ₜ b ea er +
         bsign k (decide (ea = 1)) • (b 0 er ⊗ₜ b ea (-er)) +
         b 1 er ⊗ₜ b ea er +
         bsign k (!decide (ea = 1)) • (b 1 er ⊗ₜ b ea (-er))) := by
  intro b
  have hD : hComulAlg k (b ea er) = b ea er ⊗ₜ b ea er := hComul_eb_deg0 (ea, er, es)
  change twistJ k * hComulAlg k (b ea er) * twistJ k = _
  rw [hD]
  have hs_conj : gs k * b ea er * gs k = b ea (-er) := by
    have h0 : oddR 0 = false := rfl
    dsimp only [gs, b, is_]
    rw [eb_mul, show evalOpt (k := k) (mulIdx ((0, 0, 1), (false, false)) ((ea, er, es), (false, false))) =
      eb (k := k) ((ea, -er, 1 + es), (false, false)) by
        simp [mulIdx, actE, actEPair, extMul, grpMul, evalOpt, bsign], eb_mul]
    have hadd : (1 : ZMod 2) + es + 1 = es := by rcases zmod2_cases es with rfl | rfl <;> rfl
    simp [mulIdx, actE, h0, actEPair, extMul, grpMul, hadd, evalOpt, bsign]
  have ha_one : ga k * b ea er = b (ea + 1) er := by
    dsimp only [ga, b, ia]; rw [eb_mul]
    simp [mulIdx, actE, actEPair, extMul, grpMul, add_comm (1 : ZMod 2) ea, evalOpt, bsign]
  have hconj4 : ∀ x : H k,
      (1 + gs k) * x * (1 + gs k) = (x + gs k * x * gs k) * (1 + gs k) ∧
      (1 - gs k) * x * (1 - gs k) = (x + gs k * x * gs k) * (1 - gs k) ∧
      (1 + gs k) * x * (1 - gs k) = (x - gs k * x * gs k) * (1 - gs k) ∧
      (1 - gs k) * x * (1 + gs k) = (x - gs k * x * gs k) * (1 + gs k) := fun x => by
    have hgs : gs k * x * gs k * gs k = gs k * x := by rw [mul_assoc, gs_sq, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hgs]; abel)
  rcases hconj4 (b ea er) with ⟨hc1, hc2, hc3, hc4⟩
  rw [hs_conj] at hc1 hc2 hc3 hc4
  have hep_conj : ep k * b ea er * ep k = (2 : k)⁻¹ • (b ea er + b ea (-er)) * ep k := by
    simp only [ep, smul_mul_assoc, mul_smul_comm, hc1]
  have hem_conj : em k * b ea er * em k = (2 : k)⁻¹ • (b ea er + b ea (-er)) * em k := by
    simp only [em, smul_mul_assoc, mul_smul_comm, hc2]
  have hepm_conj : ep k * b ea er * em k = (2 : k)⁻¹ • (b ea er - b ea (-er)) * em k := by
    simp only [ep, em, smul_mul_assoc, mul_smul_comm, hc3]
  have hemp_conj : em k * b ea er * ep k = (2 : k)⁻¹ • (b ea er - b ea (-er)) * ep k := by
    simp only [ep, em, smul_mul_assoc, mul_smul_comm, hc4]
  have hexp : twistJ k * (b ea er ⊗ₜ[k] b ea er) * twistJ k =
      b ea er ⊗ₜ ((2 : k)⁻¹ • (b ea er + b ea (-er))) +
      b (ea + 1) er ⊗ₜ ((2 : k)⁻¹ • (b ea er - b ea (-er))) := by
    have ha_oneR : b ea er * ga k = b (ea + 1) er := (ga_comm (b ea er)).symm.trans ha_one
    have ha_two : b (ea + 1) er * ga k = b ea er := by rw [← ha_oneR, mul_assoc, ga_sq, mul_one]
    have hexp4 : twistJ k * (b ea er ⊗ₜ[k] b ea er) * twistJ k =
        (b ea er ⊗ₜ[k] (ep k * b ea er * ep k) + b ea er ⊗ₜ[k] (em k * b ea er * em k)) +
        (b (ea + 1) er ⊗ₜ[k] (ep k * b ea er * em k) +
         b (ea + 1) er ⊗ₜ[k] (em k * b ea er * ep k)) := by
      simp only [twistJ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        ha_one, ha_oneR, ha_two]
      abel
    rw [hexp4, hep_conj, hem_conj, hepm_conj, hemp_conj]
    simp only [← TensorProduct.tmul_add, ← mul_add, ep_add_em, add_comm (em k) (ep k), mul_one]
  rw [hexp]
  by_cases hodd : oddR er = false
  · have hneg : -er = er := by
      rcases zmod4_cases er with rfl | rfl | rfl | rfl <;> (try rfl) <;> exact absurd hodd (by decide)
    rw [if_pos hodd, hneg, sub_self, smul_zero, TensorProduct.tmul_zero, add_zero,
      ← two_smul k (b ea er), smul_smul, inv_mul_cancel₀ two_ne, one_smul]
  · rw [if_neg hodd]
    rcases zmod2_cases ea with rfl | rfl
    · dsimp only [b]
      rw [show (0 : ZMod 2) + 1 = 1 from rfl, show decide ((0 : ZMod 2) = 1) = false from rfl]
      simp only [bsign, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_smul, neg_one_smul,
        TensorProduct.tmul_smul, TensorProduct.tmul_add,
        TensorProduct.tmul_neg, smul_add, sub_eq_add_neg]
      abel
    · dsimp only [b]
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, show decide ((1 : ZMod 2) = 1) = true from rfl]
      simp only [bsign, ↓reduceIte, Bool.not_true, Bool.false_eq_true, one_smul, neg_one_smul,
        TensorProduct.tmul_smul, TensorProduct.tmul_add,
        TensorProduct.tmul_neg, smul_add, sub_eq_add_neg]
      abel

/-- Complete classification of grouplikes of `HJ k`: they are precisely `eb (k := k) u` with `extDeg u = 0`
and `oddR u.1.2.1 = false` (the 8 even elements of `C₂ × D₈`). -/
lemma grouplike_HJ_iff (g : H k) :
    (hjComulAlg k g = g ⊗ₜ[k] g ∧ hCounitAlg k g = 1) →
    ∃ u : Idx, extDeg u = 0 ∧ oddR u.1.2.1 = false ∧ g = eb (k := k) u := by
  rintro ⟨hcom, hcoun⟩
  -- Step 1: g vanishes on extDeg = 2.
  have hdeg2 : ∀ p : Idx, extDeg p = 2 → g p = 0 := by
    intro p hp
    have h1 := congrArg (tcoeff k p p) hcom
    rw [tcoeff_tmul] at h1; conv_lhs at h1 => rw [decomp g, map_sum, map_sum]
    have h0 : ∑ u : Idx, tcoeff k p p (hjComulAlg k (g u • eb (k := k) u)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      suffices tcoeff k p p (hjComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
      by_contra hne
      have hd := hjComul_eb_deg u p p hne
      have hle : extDeg u ≤ 2 := by rcases u with ⟨_, z, w⟩; cases z <;> cases w <;> simp [extDeg]
      omega
    rw [h0] at h1
    exact mul_self_eq_zero.mp h1.symm
  -- Step 2: g vanishes on extDeg = 1.
  have hdeg1 : ∀ p : Idx, extDeg p = 1 → g p = 0 := by
    intro p hp
    have h1 := congrArg (tcoeff k p p) hcom
    rw [tcoeff_tmul] at h1
    have h0 : tcoeff k p p (hjComulAlg k g) = 0 := by
      conv_lhs => rw [decomp g]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hu2 : extDeg u = 2
      · rw [hdeg2 u hu2, zero_mul]
      · suffices tcoeff k p p (hjComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
        by_contra hne
        have hd := hjComul_eb_deg u p p hne
        have hle : extDeg u ≤ 2 := by rcases u with ⟨_, z, w⟩; cases z <;> cases w <;> simp [extDeg]
        omega
    rw [h0] at h1
    exact mul_self_eq_zero.mp h1.symm
  have hdeg_pos : ∀ u : Idx, extDeg u ≠ 0 → g u = 0 := by
    intro u hu
    have hle : extDeg u ≤ 2 := by rcases u with ⟨_, z, w⟩; cases z <;> cases w <;> simp [extDeg]
    rcases (show extDeg u = 1 ∨ extDeg u = 2 by omega) with h1 | h2
    · exact hdeg1 u h1
    · exact hdeg2 u h2
  -- Helper: compute tcoeff on deg-0 elements directly from hjComul_deg0!
  have hsum0 : hjComulAlg k g =
      ∑ a : ZMod 2, ∑ r : ZMod 4, ∑ s : ZMod 2,
        g ((a, r, s), (false, false)) • hjComulAlg k (eb (k := k) ((a, r, s), (false, false))) := by
    conv_lhs => rw [decomp g]
    rw [map_sum]
    have : ∑ u : Idx, g u • hjComulAlg k (eb (k := k) u) =
        ∑ u : Idx, if u.2 = (false, false) then g u • hjComulAlg k (eb (k := k) u) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rfl
      · have hdu : extDeg u ≠ 0 := by
          rcases u with ⟨_, z, w⟩; cases z <;> cases w <;> simp [extDeg] at hu ⊢
        simp [hdeg_pos u hdu]
    simp only [map_smul]; rw [this]
    have hsplit : (∑ u : Idx, if u.2 = (false, false)
          then g u • hjComulAlg k (eb (k := k) u) else 0) =
        ∑ x : Grp, g (x, (false, false)) • hjComulAlg k (eb (k := k) (x, (false, false))) := by
      refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => ?_)
      rw [Finset.sum_eq_single (false, false)]
      · simp
      · intro e _ he; simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _)
  -- Step 3: g vanishes on odd er in deg 0!
  have hodd0 : ∀ (es : ZMod 2) (ea : ZMod 2) (er : ZMod 4),
      oddR er = true → g ((ea, er, es), (false, false)) = 0 := by
    intro es
    let idx := fun (a : ZMod 2) (r : ZMod 4) => ((a, r, es), (false, false))
    let c := fun (a : ZMod 2) (r : ZMod 4) => g (idx a r)
    have hcoeff : ∀ (a₁ a₂ : ZMod 2) (r₁ r₂ : ZMod 4),
        oddR r₁ = true → oddR r₂ = true →
        c a₁ r₁ * c a₂ r₂ =
          (2 : k)⁻¹ * (if r₂ = r₁ then 1 else bsign k (xor (decide (a₁ = 1)) (decide (a₂ = 1)))) *
            c a₂ r₁ := by
      intro a₁ a₂ r₁ r₂ hr₁ hr₂
      have h1 := congrArg (tcoeff k (idx a₁ r₁) (idx a₂ r₂)) hcom
      rw [tcoeff_tmul, hsum0] at h1
      simp only [map_sum, map_smul, smul_eq_mul] at h1
      rw [← h1]
      rw [Finset.sum_eq_single a₂, Finset.sum_eq_single r₁, Finset.sum_eq_single es]
      · rw [hjComul_deg0 a₂ r₁ es, if_neg (by rw [hr₁]; decide)]
        have h1odd : ∀ r : ZMod 4, oddR r = true → r = 1 ∨ r = 3 := by
          intro r hr; rcases zmod4_cases r with rfl | rfl | rfl | rfl
          · exact absurd hr (by decide)
          · exact Or.inl rfl
          · exact absurd hr (by decide)
          · exact Or.inr rfl
        have hnr : -r₁ ≠ r₁ := by rcases h1odd r₁ hr₁ with rfl | rfl <;> decide
        have hr₂_cases : r₂ = r₁ ∨ r₂ = -r₁ := by
          rcases h1odd r₁ hr₁ with rfl | rfl <;> rcases h1odd r₂ hr₂ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        simp only [map_smul, map_add, tcoeff_tmul, smul_eq_mul, idx, eb_apply', Prod.mk.injEq,
          and_true, true_and]
        rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl <;>
          (rcases hr₂_cases with rfl | rfl
           · simp [if_neg (Ne.symm hnr), bsign, c, idx]; ring
           · simp [if_neg hnr, bsign, c, idx]; ring)
      · intro s' _ hs'
        rw [hjComul_deg0 a₂ r₁ s']
        split_ifs <;> simp [idx, eb_apply', Ne.symm hs']
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun s' _ => ?_
        rw [hjComul_deg0 a₂ r' s']
        split_ifs <;> simp [idx, eb_apply', Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun s' _ => ?_
        rw [hjComul_deg0 a' r' s']
        split_ifs <;> simp [idx, eb_apply', Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc01 : c 0 1 = 0 := by
      by_contra hne
      have h31 : (3 : ZMod 4) ≠ 1 := by decide
      have hd0 : decide ((0 : ZMod 2) = 1) = false := rfl
      have e1 := hcoeff 0 0 1 1 rfl rfl; simp only [↓reduceIte, mul_one] at e1
      have e2 := hcoeff 0 0 1 3 rfl rfl
      simp only [if_neg h31, hd0, Bool.xor_self, bsign, Bool.false_eq_true, ↓reduceIte, mul_one] at e2
      have e3 := hcoeff 1 0 1 1 rfl rfl; simp only [↓reduceIte, mul_one] at e3
      have e4 := hcoeff 1 0 1 3 rfl rfl
      rw [if_neg h31, show bsign k (xor (decide ((1 : ZMod 2) = 1)) (decide ((0 : ZMod 2) = 1))) = -1 from rfl, mul_neg, mul_one] at e4
      have v01 : c 0 1 = (2 : k)⁻¹ := mul_right_cancel₀ hne e1
      have v03 : c 0 3 = (2 : k)⁻¹ := mul_left_cancel₀ hne (by rw [e2, v01])
      have v11 : c 1 1 = (2 : k)⁻¹ := mul_right_cancel₀ hne e3
      rw [v11, v03, v01] at e4
      have hne2 : (2 : k)⁻¹ * (2 : k)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero two_ne) (inv_ne_zero two_ne)
      exact hne2 (CharZero.eq_neg_self_iff.mp (by simpa only [neg_mul] using e4))
    have hc03 : c 0 3 = 0 := by
      have e := hcoeff 0 0 3 1 rfl rfl
      have h13 : (1 : ZMod 4) ≠ 3 := by decide
      have hd0 : decide ((0 : ZMod 2) = 1) = false := rfl
      simp only [if_neg h13, hd0, Bool.xor_self, bsign, Bool.false_eq_true, ↓reduceIte, mul_one,
        hc01, mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero two_ne)
    have hc11 : c 1 1 = 0 := by
      have e := hcoeff 0 1 1 1 rfl rfl
      simp only [↓reduceIte, mul_one, hc01, zero_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero two_ne)
    have hc13 : c 1 3 = 0 := by
      have e := hcoeff 0 1 3 3 rfl rfl
      simp only [↓reduceIte, mul_one, hc03, zero_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero two_ne)
    intro ea er her
    rcases zmod2_cases ea with rfl | rfl <;> rcases zmod4_cases er with rfl | rfl | rfl | rfl
    · exact absurd her (by decide)
    · exact hc01
    · exact absurd her (by decide)
    · exact hc03
    · exact absurd her (by decide)
    · exact hc11
    · exact absurd her (by decide)
    · exact hc13
  -- Step 4: g is supported on the 8 even deg-0 elements S, where hjComulAlg (eb (k := k) u) = eb (k := k) u ⊗ eb (k := k) u!
  let isEven0 : Idx → Prop := fun u => extDeg u = 0 ∧ oddR u.1.2.1 = false
  have hsupp_even : ∀ u : Idx, ¬ isEven0 u → g u = 0 := by
    intro u hu
    by_cases hd : extDeg u = 0
    · have ho : oddR u.1.2.1 = true := by
        cases h : oddR u.1.2.1
        · exact absurd ⟨hd, h⟩ hu
        · rfl
      rcases u with ⟨⟨a, r, s⟩, z, w⟩
      have hzw : (z, w) = (false, false) := by cases z <;> cases w <;> simp [extDeg] at hd ⊢
      rcases Prod.mk.inj hzw with ⟨rfl, rfl⟩; exact hodd0 s a r ho
    · exact hdeg_pos u hd
  have heven_com : ∀ u : Idx, isEven0 u → hjComulAlg k (eb (k := k) u) = eb (k := k) u ⊗ₜ eb (k := k) u := by
    rintro ⟨⟨a, r, s⟩, z, w⟩ ⟨hd, ho⟩
    have hzw : (z, w) = (false, false) := by cases z <;> cases w <;> simp [extDeg] at hd ⊢
    rcases Prod.mk.inj hzw with ⟨rfl, rfl⟩
    have := hjComul_deg0 (k := k) a r s
    simp only [ho, ↓reduceIte] at this
    exact this
  have hdiag : ∀ p q : Idx, g p * g q = if p = q then g p else 0 := by
    intro p q
    have h1 := congrArg (tcoeff k p q) hcom
    rw [tcoeff_tmul] at h1
    rw [← h1]
    have hgs : tcoeff k p q (hjComulAlg k g) =
        ∑ u : Idx, tcoeff k p q (hjComulAlg k (g u • eb (k := k) u)) := by
      conv_lhs => rw [decomp g]
      rw [map_sum, map_sum]
    rw [hgs]
    simp only [map_smul, smul_eq_mul]
    have hterm : ∀ u : Idx, g u * tcoeff k p q (hjComulAlg k (eb (k := k) u)) =
        if u = p ∧ p = q then g p else 0 := by
      intro u
      by_cases hu : isEven0 u
      · rw [heven_com u hu, tcoeff_tmul, eb_apply', eb_apply']
        by_cases hup : u = p
        · subst hup
          by_cases hpq : u = q
          · subst hpq; simp
          · simp [Ne.symm hpq, hpq]
        · simp [Ne.symm hup, hup]
      · rw [hsupp_even u hu, zero_mul]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; exact (hsupp_even u hu).symm
        · rfl
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  have hne : ∃ u : Idx, isEven0 u ∧ g u ≠ 0 := by
    by_contra hall; push Not at hall
    have hg0 : g = 0 := by
      refine H_ext fun u => ?_; by_cases hu : isEven0 u; exacts [hall u hu, hsupp_even u hu]
    rw [hg0, map_zero] at hcoun
    exact zero_ne_one hcoun
  rcases hne with ⟨u, ⟨hdu, hou⟩, hgu⟩
  refine ⟨u, hdu, hou, ?_⟩
  have hgu1 : g u = 1 := mul_left_cancel₀ hgu (by simpa using hdiag u u)
  refine H_ext fun v => ?_
  rw [eb_apply']
  by_cases hvu : v = u
  · rw [hvu, if_pos rfl, hgu1]
  · rw [if_neg hvu]
    have := hdiag u v
    rw [if_neg (Ne.symm hvu), hgu1, one_mul] at this
    exact this

/-- Degree-(1,1) projection on `H k ⊗[k] H k`. -/
noncomputable def proj11 (k : Type u) [Field k] : (H k ⊗[k] H k) →ₗ[k] (H k ⊗[k] H k) :=
  let p1 : H k →ₗ[k] H k :=
    { toFun := fun x => ⟨fun u => if extDeg u = 1 then x u else 0⟩
      map_add' := fun x y => H_ext fun u => by
        change (if extDeg u = 1 then x u + y u else 0) =
          (if extDeg u = 1 then x u else 0) + (if extDeg u = 1 then y u else 0)
        split_ifs <;> simp
      map_smul' := fun c x => H_ext fun u => by
        change (if extDeg u = 1 then c * x u else 0) = c * (if extDeg u = 1 then x u else 0)
        split_ifs <;> simp }
  TensorProduct.map p1 p1

private lemma proj11_comm_J (s : H k ⊗[k] H k) :
    proj11 k (twistJ k * s * twistJ k) = twistJ k * proj11 k s * twistJ k := by
  let p1 : H k →ₗ[k] H k :=
    { toFun := fun x => ⟨fun u => if extDeg u = 1 then x u else 0⟩
      map_add' := fun x y => H_ext fun u => by
        change (if extDeg u = 1 then x u + y u else 0) =
          (if extDeg u = 1 then x u else 0) + (if extDeg u = 1 then y u else 0)
        split_ifs <;> simp
      map_smul' := fun c x => H_ext fun u => by
        change (if extDeg u = 1 then c * x u else 0) = c * (if extDeg u = 1 then x u else 0)
        split_ifs <;> simp }
  have hp1_eb : ∀ u : Idx, p1 (eb (k := k) u) = if extDeg u = 1 then eb (k := k) u else 0 := by
    intro u; refine H_ext fun v => ?_
    change (if extDeg v = 1 then eb (k := k) u v else 0) = (if extDeg u = 1 then eb (k := k) u else 0 : H k) v
    by_cases hvu : v = u
    · subst hvu; split_ifs <;> simp
    · split_ifs <;> simp [hvu]
  have hp1_idx : ∀ idx ∈ ({oneIdx, ia, is_} : Set Idx), ∀ x : H k,
      p1 (eb (k := k) idx * x) = eb (k := k) idx * p1 x ∧ p1 (x * eb (k := k) idx) = p1 x * eb (k := k) idx := by
    intro idx hidx x
    have hdeg_idx : extDeg idx = 0 := by rcases hidx with rfl | rfl | rfl <;> rfl
    have hL : ∀ u : Idx, p1 (eb (k := k) idx * eb (k := k) u) = eb (k := k) idx * p1 (eb (k := k) u) := by
      intro u
      rw [hp1_eb, eb_mul]
      cases hm : mulIdx idx u with
      | none => split_ifs <;> simp [evalOpt, eb_mul, hm]
      | some q =>
        have hne : (eb (k := k) idx * eb (k := k) u) q.2 ≠ 0 := by
          rw [eb_mul, hm, evalOpt, bsign]; split_ifs <;> simp [eb_apply']
        have hd : extDeg q.2 = extDeg u := by rw [eb_mul_deg idx u q.2 hne, hdeg_idx, zero_add]
        simp only [evalOpt, map_smul, hp1_eb, hd]
        split_ifs <;> simp [eb_mul, hm, evalOpt]
    have hR : ∀ u : Idx, p1 (eb (k := k) u * eb (k := k) idx) = p1 (eb (k := k) u) * eb (k := k) idx := by
      intro u
      rw [hp1_eb, eb_mul]
      cases hm : mulIdx u idx with
      | none => split_ifs <;> simp [evalOpt, eb_mul, hm]
      | some q =>
        have hne : (eb (k := k) u * eb (k := k) idx) q.2 ≠ 0 := by
          rw [eb_mul, hm, evalOpt, bsign]; split_ifs <;> simp [eb_apply']
        have hd : extDeg q.2 = extDeg u := by rw [eb_mul_deg u idx q.2 hne, hdeg_idx, add_zero]
        simp only [evalOpt, map_smul, hp1_eb, hd]
        split_ifs <;> simp [eb_mul, hm, evalOpt]
    constructor
    · conv_lhs => rw [decomp x]
      conv_rhs => rw [decomp x]
      simp [Finset.mul_sum, map_sum, map_smul, hL]
    · conv_lhs => rw [decomp x]
      conv_rhs => rw [decomp x]
      simp [Finset.sum_mul, map_sum, map_smul, hR]
  have hp1_g : ∀ g ∈ ({1, ga k, ep k, em k} : Set (H k)), ∀ x : H k,
      p1 (g * x) = g * p1 x ∧ p1 (x * g) = p1 x * g := by
    rintro g (rfl | rfl | rfl | rfl) x
    · exact ⟨by simp, by simp⟩
    · exact hp1_idx ia (by simp) x
    · simp [ep, add_mul, mul_add, gs,
        (hp1_idx is_ (by simp) x).1, (hp1_idx is_ (by simp) x).2]
    · simp [em, sub_mul, mul_sub, gs,
        (hp1_idx is_ (by simp) x).1, (hp1_idx is_ (by simp) x).2]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hexp : ∀ a b : H k, twistJ k * (a ⊗ₜ[k] b) * twistJ k =
        (1 * a * 1) ⊗ₜ (ep k * b * ep k) + (1 * a * ga k) ⊗ₜ (ep k * b * em k) +
        (ga k * a * 1) ⊗ₜ (em k * b * ep k) + (ga k * a * ga k) ⊗ₜ (em k * b * em k) := by
      intro a b; simp only [twistJ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]; abel
    change TensorProduct.map p1 p1 (twistJ k * (x ⊗ₜ y) * twistJ k) =
      twistJ k * (p1 x ⊗ₜ p1 y) * twistJ k
    rw [hexp x y, hexp (p1 x) (p1 y)]
    simp only [map_add, TensorProduct.map_tmul, one_mul, mul_one,
      (hp1_g (ga k) (by simp) _).1, (hp1_g (ga k) (by simp) _).2,
      (hp1_g (ep k) (by simp) _).1, (hp1_g (ep k) (by simp) _).2,
      (hp1_g (em k) (by simp) _).1, (hp1_g (em k) (by simp) _).2]
  | add u v hu hv => simp [mul_add, add_mul, map_add, hu, hv]

/-- `HJ k` admits NO nontrivial skew-primitive elements: every `(g, h)`-skew-primitive in `HJ k`
is of the form `c • (g - h)`. -/
lemma noNontrivialSkewPrim_HJ (g h x : H k)
    (hg : hjComulAlg k g = g ⊗ₜ[k] g ∧ hCounitAlg k g = 1)
    (hh : hjComulAlg k h = h ⊗ₜ[k] h ∧ hCounitAlg k h = 1)
    (hx : hjComulAlg k x = g ⊗ₜ[k] x + x ⊗ₜ[k] h) :
    ∃ c : k, x = c • (g - h) := by
  obtain ⟨p₀, hdp₀, hop₀, rfl⟩ := grouplike_HJ_iff g hg
  obtain ⟨q₀, hdq₀, hoq₀, rfl⟩ := grouplike_HJ_iff h hh
  -- Step 1: x vanishes on extDeg = 2 (using proj11).
  have hx_deg2 : ∀ g₀ : Grp, x (g₀, (true, true)) = 0 := by
    have hp_rhs : proj11 k (eb (k := k) p₀ ⊗ₜ[k] x + x ⊗ₜ[k] eb (k := k) q₀) = 0 := by
      have hp0 : ∀ u : Idx, extDeg u = 0 →
          (⟨fun v : Idx => if extDeg v = 1 then eb (k := k) u v else 0⟩ : H k) = 0 := by
        intro u hu; refine H_ext fun v => ?_
        change (if extDeg v = 1 then eb (k := k) u v else 0) = 0
        rw [eb_apply']; by_cases hvu : v = u
        · subst hvu; rw [if_neg (by omega)]
        · simp [hvu]
      simp only [proj11, map_add, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        hp0 p₀ hdp₀, hp0 q₀ hdq₀, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    have hp_lhs := congrArg (proj11 k) hx
    rw [hp_rhs] at hp_lhs
    change proj11 k (twistJ k * hComulAlg k x * twistJ k) = 0 at hp_lhs
    rw [proj11_comm_J] at hp_lhs
    have hp_com : proj11 k (hComulAlg k x) = 0 := by
      have := congrArg (fun t => twistJ k * t * twistJ k) hp_lhs
      simpa only [mul_zero, zero_mul, ← mul_assoc, twistJ_sq, one_mul,
        mul_assoc (proj11 k (hComulAlg k x)), mul_one] using this
    have ht11 : ∀ p q : Idx, extDeg p = 1 → extDeg q = 1 →
        tcoeff k p q (proj11 k (hComulAlg k x)) = tcoeff k p q (hComulAlg k x) := by
      intro p q hp hq
      generalize hComulAlg k x = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [proj11, hp, hq]
      | add u v hu hv => simp [map_add, hu, hv]
    intro g₀
    let p₁ : Idx := (g₀, (true, false))
    let q₁ : Idx := (grpMul g₀ (0, 1, 0), (false, true))
    have heq0 : tcoeff k p₁ q₁ (hComulAlg k x) = 0 := by
      rw [← ht11 p₁ q₁ rfl rfl, hp_com, map_zero]
    have hsum : tcoeff k p₁ q₁ (hComulAlg k x) =
        ∑ u : Idx, tcoeff k p₁ q₁ (hComulAlg k (x u • eb (k := k) u)) := by
      conv_lhs => rw [decomp x]
      rw [map_sum, map_sum]
    rw [hsum, Finset.sum_eq_single (g₀, (true, true))] at heq0
    · simp only [map_smul, smul_eq_mul] at heq0
      have hterm : tcoeff k p₁ q₁ (hComulAlg k (eb (k := k) (g₀, (true, true)))) = 1 := by
        have hfac : (eb (k := k) (g₀, (true, true)) : H k) = eb (k := k) (g₀, (false, false)) * gz k * gw k := by
          rw [eb_factor (g₀, (true, true)), eb_factor (g₀, (false, false))]; simp
        have hg := hComul_eb_deg0 (k := k) g₀
        rw [hfac, map_mul (hComulAlg k), map_mul (hComulAlg k), hg,
          hComul_gens.2.2.2.1, hComul_gens.2.2.2.2]
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul,
          mul_one]
        have hm1 : (eb (k := k) (g₀, (false, false)) : H k) * gz k = eb (k := k) p₁ := by
          simp [gz, iz, p₁, eb_mul, mulIdx, actE, oddR, actEPair, extMul, grpMul, evalOpt, bsign]
        have hm2 : (eb (k := k) (g₀, (false, false)) : H k) * gw k = eb (k := k) (g₀, (false, true)) := by
          simp [gw, iw, eb_mul, mulIdx, actE, oddR, actEPair, extMul, grpMul, evalOpt, bsign]
        have hm3 : (eb (k := k) p₁ : H k) * gw k = eb (k := k) (g₀, (true, true)) := by
          rw [← hm1, hfac]
        have hm4 : (eb (k := k) (g₀, (false, false)) : H k) * (gr k * gw k) = eb (k := k) q₁ := by
          have : (gr k) * gw k = eb (k := k) ((0, 1, 0), (false, true)) := by rw [gr, gw, eb_mul]; exact evalOpt_false _
          rw [this, eb_mul]
          simp [q₁, mulIdx, actE, oddR, actEPair, extMul, evalOpt, bsign]
        simp [mul_assoc, hm1, hm2, hm3, hm4, p₁, q₁, eb_apply']
      rw [hterm, mul_one] at heq0
      exact heq0
    · intro u _ hu
      simp only [map_smul, smul_eq_mul]
      suffices tcoeff k p₁ q₁ (hComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
      by_cases hdu : extDeg u = 2
      · rcases u with ⟨g', z, w⟩
        have hzw : (z, w) = (true, true) := by cases z <;> cases w <;> simp [extDeg] at hdu ⊢
        rcases Prod.mk.inj hzw with ⟨rfl, rfl⟩
        have hne_g : g' ≠ g₀ := fun h => hu (by rw [h])
        have hfac : (eb (k := k) (g', (true, true)) : H k) = eb (k := k) (g', (false, false)) * gz k * gw k := by
          rw [eb_factor (g', (true, true)), eb_factor (g', (false, false))]; simp
        have hg := hComul_eb_deg0 (k := k) g'
        rw [hfac, map_mul (hComulAlg k), map_mul (hComulAlg k), hg,
          hComul_gens.2.2.2.1, hComul_gens.2.2.2.2]
        have hm1 : (eb (k := k) (g', (false, false)) : H k) * gz k = eb (k := k) (g', (true, false)) := by
          simp [gz, iz, eb_mul, mulIdx, actE, oddR, actEPair, extMul, grpMul, evalOpt, bsign]
        have hm2 : (eb (k := k) (g', (false, false)) : H k) * gw k = eb (k := k) (g', (false, true)) := by
          simp [gw, iw, eb_mul, mulIdx, actE, oddR, actEPair, extMul, grpMul, evalOpt, bsign]
        have hm3 : (eb (k := k) (g', (true, false)) : H k) * gw k = eb (k := k) (g', (true, true)) := by
          rw [← hm1, hfac]
        simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, tcoeff_tmul,
          mul_one, mul_assoc, hm1, hm2, hm3, p₁, eb_apply', Ne.symm hne_g]
      · by_contra hne
        have := hComul_eb_deg u p₁ q₁ hne
        exact hdu this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hx_le1 : ∀ u : Idx, ¬ extDeg u ≤ 1 → x u = 0 := by
    rintro ⟨g₀, z, w⟩ hu
    cases z <;> cases w
    · exact absurd (Nat.zero_le 1) hu
    · exact absurd le_rfl hu
    · exact absurd le_rfl hu
    · exact hx_deg2 g₀
  -- Step 2a: x vanishes on (extDeg = 1, oddR = true) via tcoeff p₀ b!
  have hx_deg1_odd : ∀ b : Idx, extDeg b = 1 → oddR b.1.2.1 = true → x b = 0 := by
    intro b hdb hob
    have h1 := congrArg (tcoeff k p₀ b) hx
    have hbq : b ≠ q₀ := fun heq => by rw [heq] at hdb; omega
    rw [map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', eb_apply', if_pos rfl, if_neg hbq,
      one_mul, mul_zero, add_zero] at h1
    rw [← h1]
    conv_lhs => rw [decomp x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [map_smul, smul_eq_mul]
    by_cases hu : extDeg u ≤ 1
    · suffices tcoeff k p₀ b (hjComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
      by_contra hne
      have hpar := (hjComul_eb_oddR u p₀ b hu hne).1 hdp₀
      rw [hop₀, hob] at hpar; exact Bool.false_ne_true hpar
    · rw [hx_le1 u hu, zero_mul]
  -- Step 2b: x vanishes on (extDeg = 1, oddR = false) via tcoeff b q₀!
  have hx_deg1_even : ∀ b : Idx, extDeg b = 1 → oddR b.1.2.1 = false → x b = 0 := by
    intro b hdb hob
    have h1 := congrArg (tcoeff k b q₀) hx
    have hbp : b ≠ p₀ := fun heq => by rw [heq] at hdb; omega
    rw [map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', eb_apply', if_neg hbp, if_pos rfl,
      zero_mul, mul_one, zero_add] at h1
    rw [← h1]
    conv_lhs => rw [decomp x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [map_smul, smul_eq_mul]
    by_cases hu : extDeg u ≤ 1
    · suffices tcoeff k b q₀ (hjComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
      by_contra hne
      have hpar := (hjComul_eb_oddR u b q₀ hu hne).2 hdb hdq₀
      rw [hob, hoq₀] at hpar; exact Bool.false_ne_true hpar
    · rw [hx_le1 u hu, zero_mul]
  -- Step 3a: x vanishes on (extDeg = 0, oddR = true) via tcoeff p₀ b!
  have hx_deg0_odd : ∀ b : Idx, extDeg b = 0 → oddR b.1.2.1 = true → x b = 0 := by
    intro b hdb hob
    have h1 := congrArg (tcoeff k p₀ b) hx
    have hbq : b ≠ q₀ := fun heq => by rw [heq, hoq₀] at hob; exact Bool.false_ne_true hob
    rw [map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', eb_apply', if_pos rfl, if_neg hbq,
      one_mul, mul_zero, add_zero] at h1
    rw [← h1]
    conv_lhs => rw [decomp x]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [map_smul, smul_eq_mul]
    by_cases hu : extDeg u ≤ 1
    · suffices tcoeff k p₀ b (hjComulAlg k (eb (k := k) u)) = 0 by rw [this, mul_zero]
      by_contra hne
      have hpar := (hjComul_eb_oddR u p₀ b hu hne).1 hdp₀
      rw [hop₀, hob] at hpar; exact Bool.false_ne_true hpar
    · rw [hx_le1 u hu, zero_mul]
  -- Step 3b: x is supported on the 8 even deg-0 indices, where hjComulAlg (eb (k := k) u) = eb (k := k) u ⊗ eb (k := k) u!
  have hx_supp : ∀ u : Idx, ¬ (extDeg u = 0 ∧ oddR u.1.2.1 = false) → x u = 0 := by
    intro u hu
    have hle : extDeg u ≤ 2 := by rcases u with ⟨_, z, w⟩; cases z <;> cases w <;> simp [extDeg]
    rcases (show extDeg u = 0 ∨ extDeg u = 1 ∨ extDeg u = 2 by omega) with h0 | h1 | h2
    · cases ho : oddR u.1.2.1
      · exact absurd ⟨h0, ho⟩ hu
      · exact hx_deg0_odd u h0 ho
    · cases ho : oddR u.1.2.1
      · exact hx_deg1_even u h1 ho
      · exact hx_deg1_odd u h1 ho
    · exact hx_le1 u (by omega)
  have ht_lhs : ∀ p q : Idx, tcoeff k p q (hjComulAlg k x) = if p = q then x p else 0 := by
    intro p q
    conv_lhs => rw [decomp x]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hterm : ∀ u : Idx, x u * tcoeff k p q (hjComulAlg k (eb (k := k) u)) =
        if u = p ∧ p = q then x p else 0 := by
      intro u
      by_cases hu : extDeg u = 0 ∧ oddR u.1.2.1 = false
      · have hev : hjComulAlg k (eb (k := k) u) = eb (k := k) u ⊗ₜ eb (k := k) u := by
          rcases u with ⟨⟨a, r, s⟩, z, w⟩
          have hzw : (z, w) = (false, false) := by
            cases z <;> cases w <;> simp [extDeg] at hu ⊢
          rcases Prod.mk.inj hzw with ⟨rfl, rfl⟩
          simpa [hu.2] using hjComul_deg0 (k := k) a r s
        rw [hev, tcoeff_tmul, eb_apply', eb_apply']
        by_cases hup : u = p
        · subst hup
          by_cases hpq : u = q
          · subst hpq; simp
          · simp [Ne.symm hpq, hpq]
        · simp [Ne.symm hup, hup]
      · rw [hx_supp u hu, zero_mul]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; exact (hx_supp u hu).symm
        · rfl
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  have hx_other : ∀ u : Idx, u ≠ p₀ → u ≠ q₀ → x u = 0 := by
    intro u hup huq
    have h1 := congrArg (tcoeff k u u) hx
    rw [ht_lhs, if_pos rfl, map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', eb_apply',
      if_neg hup, if_neg huq, zero_mul, mul_zero, add_zero] at h1
    exact h1
  by_cases hpq : p₀ = q₀
  · subst hpq
    refine ⟨0, ?_⟩
    have hxp : x p₀ = 0 := by
      have h1 := congrArg (tcoeff k p₀ p₀) hx
      rw [ht_lhs, if_pos rfl, map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', if_pos rfl,
        one_mul, mul_one] at h1
      exact add_eq_left.mp h1.symm
    refine H_ext fun u => ?_
    simp only [zero_smul, H_zero_apply]
    by_cases hu : u = p₀
    · exact hu ▸ hxp
    · exact hx_other u hu hu
  · refine ⟨x p₀, ?_⟩
    have hxq : x q₀ = -x p₀ := by
      have h1 := congrArg (tcoeff k p₀ q₀) hx
      rw [ht_lhs, if_neg hpq, map_add, tcoeff_tmul, tcoeff_tmul, eb_apply', eb_apply',
        if_pos rfl, if_pos rfl, one_mul, mul_one] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    refine H_ext fun u => ?_
    rw [H_smul_apply, H_sub_apply, eb_apply', eb_apply']
    by_cases hup : u = p₀
    · subst hup; rw [if_pos rfl, if_neg hpq, sub_zero, mul_one]
    · by_cases huq : u = q₀
      · subst huq; rw [if_neg (Ne.symm hpq), if_pos rfl, zero_sub, mul_neg, mul_one, hxq]
      · rw [if_neg hup, if_neg huq, sub_zero, mul_zero, hx_other u hup huq]

end SkewPrimHJ

/-! ## 7. `k`-linear strong monoidal equivalence `BialgRep k (H k) ≌ BialgRep k (HJ k)` -/

section MonoidalEquiv

open CategoryTheory MonoidalCategory OMA.S_mo_286695

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
private lemma bialgRepHom_ext {A : Type u} [Ring A] [Bialgebra k A]
    {M N : BialgRep k A} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨fh, fi⟩
  rcases g with ⟨gh, gi⟩
  cases h
  rfl

/-- Transport of left representations along the identity algebra isomorphism `H k ≃ₐ[k] HJ k`. -/
noncomputable def twistFunctor (k : Type u) [Field k] [CharZero k] :
    BialgRep k (H k) ⥤ BialgRep k (HJ k) where
  obj M :=
    { V := M.V
      addCommGroup := M.addCommGroup
      module := M.module
      ρ := M.ρ.comp (hToHJAlgEquiv k).symm.toAlgHom }
  map f := { hom := f.hom, comm := fun h => f.comm h.val }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor transporting `HJ k`-representations back to `H k`-representations. -/
noncomputable def untwistFunctor (k : Type u) [Field k] [CharZero k] :
    BialgRep k (HJ k) ⥤ BialgRep k (H k) where
  obj N :=
    { V := N.V
      addCommGroup := N.addCommGroup
      module := N.module
      ρ := N.ρ.comp (hToHJAlgEquiv k).toAlgHom }
  map g := { hom := g.hom, comm := fun h => g.comm ⟨h⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Categorical equivalence `BialgRep k (H k) ≌ BialgRep k (HJ k)`. -/
noncomputable def twistEquivalence (k : Type u) [Field k] [CharZero k] :
    BialgRep k (H k) ≌ BialgRep k (HJ k) where
  functor := twistFunctor k
  inverse := untwistFunctor k
  unitIso := NatIso.ofComponents
    (fun _ =>
      { hom := { hom := LinearMap.id, comm := fun _ => rfl }
        inv := { hom := LinearMap.id, comm := fun _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun _ =>
      { hom := { hom := LinearMap.id, comm := fun h => by cases h; rfl }
        inv := { hom := LinearMap.id, comm := fun h => by cases h; rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)
  functor_unitIso_comp _ := rfl

lemma twistFunctor_isEquivalence : (twistFunctor k).IsEquivalence :=
  (twistEquivalence k).isEquivalence_functor

noncomputable instance twistFunctor_linear : (twistFunctor k).Linear k where
  map_smul _ _ := rfl

/-- Monoidal tensorator isomorphism `F(M) ⊗ F(N) ≅ F(M ⊗ N)` given by the action of `twistJ k`. -/
noncomputable def twistMuIso (M N : BialgRep k (H k)) :
    (twistFunctor k).obj M ⊗ (twistFunctor k).obj N ≅ (twistFunctor k).obj (M ⊗ N) :=
  let jEnd : Module.End k (M.V ⊗[k] N.V) := pairAction M N (twistJ k)
  have hjSq : jEnd * jEnd = 1 := by
    change pairAction M N (twistJ k) * pairAction M N (twistJ k) = 1
    rw [← map_mul, twistJ_sq, map_one]
  let jEquiv : (M.V ⊗[k] N.V) ≃ₗ[k] (M.V ⊗[k] N.V) :=
    { toLinearMap := jEnd
      invFun := jEnd
      left_inv := fun v => congrArg (fun f : Module.End k (M.V ⊗[k] N.V) => f v) hjSq
      right_inv := fun v => congrArg (fun f : Module.End k (M.V ⊗[k] N.V) => f v) hjSq }
  bialgIsoOfLinearEquiv
    (M := (twistFunctor k).obj M ⊗ (twistFunctor k).obj N)
    (N := (twistFunctor k).obj (M ⊗ N))
    jEquiv
    (fun h => by
      have hact :
          (((twistFunctor k).obj M ⊗ (twistFunctor k).obj N).ρ h : Module.End k (M.V ⊗[k] N.V)) =
          pairAction M N (hjComulAlg k h.val) :=
        let e := (hToHJAlgEquiv k).toLinearMap
        let fL : (H k ⊗[k] H k) →ₗ[k] Module.End k (M.V ⊗[k] N.V) :=
          (pairAction ((twistFunctor k).obj M) ((twistFunctor k).obj N)).toLinearMap.comp
            (TensorProduct.map e e)
        LinearMap.congr_fun
          (show fL = (pairAction M N).toLinearMap from TensorProduct.ext' fun _ _ => rfl)
          (hjComulAlg k h.val)
      show jEnd.comp (((twistFunctor k).obj M ⊗ (twistFunctor k).obj N).ρ h) =
        (pairAction M N (hComulAlg k h.val)).comp jEnd
      rw [hact]
      change pairAction M N (twistJ k) * pairAction M N (twistJ k * hComulAlg k h.val * twistJ k) =
        pairAction M N (hComulAlg k h.val) * pairAction M N (twistJ k)
      rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, twistJ_sq, one_mul])

/-- Strong monoidal structure on `twistFunctor k` induced by the Drinfeld 2-cocycle `twistJ k`. -/
noncomputable def twistCoreMonoidal (k : Type u) [Field k] [CharZero k] :
    (twistFunctor k).CoreMonoidal where
  εIso :=
    { hom := { hom := LinearMap.id, comm := fun _ => rfl }
      inv := { hom := LinearMap.id, comm := fun _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  μIso := twistMuIso
  μIso_hom_natural_left {M₁ M₂} f N := bialgRepHom_ext <|
    show (pairAction M₂ N (twistJ k)).comp (TensorProduct.map f.hom (LinearMap.id (M := N.V))) =
      (TensorProduct.map f.hom (LinearMap.id (M := N.V))).comp (pairAction M₁ N (twistJ k)) from
    let q : (M₁.V ⊗[k] N.V) →ₗ[k] (M₂.V ⊗[k] N.V) := TensorProduct.map f.hom LinearMap.id
    have hlin : ((LinearMap.llcomp k _ _ _).flip q).comp (pairAction M₂ N).toLinearMap =
        (LinearMap.llcomp k _ _ _ q).comp (pairAction M₁ N).toLinearMap :=
      TensorProduct.ext' fun a b => TensorProduct.ext' fun m n =>
        congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (f.comm a) m).symm rfl
    LinearMap.congr_fun hlin (twistJ k)
  μIso_hom_natural_right {N₁ N₂} M g := bialgRepHom_ext <|
    show (pairAction M N₂ (twistJ k)).comp (TensorProduct.map (LinearMap.id (M := M.V)) g.hom) =
      (TensorProduct.map (LinearMap.id (M := M.V)) g.hom).comp (pairAction M N₁ (twistJ k)) from
    let q : (M.V ⊗[k] N₁.V) →ₗ[k] (M.V ⊗[k] N₂.V) := TensorProduct.map LinearMap.id g.hom
    have hlin : ((LinearMap.llcomp k _ _ _).flip q).comp (pairAction M N₂).toLinearMap =
        (LinearMap.llcomp k _ _ _ q).comp (pairAction M N₁).toLinearMap :=
      TensorProduct.ext' fun a b => TensorProduct.ext' fun m n =>
        congrArg₂ (· ⊗ₜ[k] ·) rfl (LinearMap.congr_fun (g.comm b) n).symm
    LinearMap.congr_fun hlin (twistJ k)
  associativity L M N := bialgRepHom_ext <|
    show (TensorProduct.assoc k L.V M.V N.V).toLinearMap.comp
        ((pairAction (bialgTensorObj L M) N (twistJ k)).comp
          (TensorProduct.map (pairAction L M (twistJ k)) (LinearMap.id (M := N.V)))) =
      (pairAction L (bialgTensorObj M N) (twistJ k)).comp
        ((TensorProduct.map (LinearMap.id (M := L.V)) (pairAction M N (twistJ k))).comp
          (TensorProduct.assoc k L.V M.V N.V).toLinearMap) by
    let act3 : (H k ⊗[k] (H k ⊗[k] H k)) →ₐ[k] Module.End k (L.V ⊗[k] (M.V ⊗[k] N.V)) :=
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := L.V) (N := M.V ⊗[k] N.V)).comp
        (Algebra.TensorProduct.map L.ρ (pairAction M N))
    let assocH := Algebra.TensorProduct.assoc k k k (H k) (H k) (H k)
    let assocV := TensorProduct.assoc k L.V M.V N.V
    let J12 : H k ⊗[k] (H k ⊗[k] H k) := assocH (twistJ k ⊗ₜ[k] (1 : H k))
    let d1J : H k ⊗[k] (H k ⊗[k] H k) :=
      assocH (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k)) (twistJ k))
    let J23 : H k ⊗[k] (H k ⊗[k] H k) := (1 : H k) ⊗ₜ[k] twistJ k
    let d2J : H k ⊗[k] (H k ⊗[k] H k) :=
      Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k) (twistJ k)
    have hstep1 : ∀ (l : L.V) (m : M.V) (n : N.V),
        assocV (pairAction L M (twistJ k) (l ⊗ₜ[k] m) ⊗ₜ[k] n) =
          act3 J12 (l ⊗ₜ[k] (m ⊗ₜ[k] n)) := fun l m n =>
      let fL : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        assocV.toLinearMap.comp
          ((TensorProduct.mk k (L.V ⊗[k] M.V) N.V).flip n |>.comp
            ((LinearMap.applyₗ (R := k) (l ⊗ₜ[k] m)).comp (pairAction L M).toLinearMap))
      let fR : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        (LinearMap.applyₗ (R := k) (l ⊗ₜ[k] (m ⊗ₜ[k] n))).comp
          (act3.toLinearMap.comp
            (assocH.toLinearMap.comp ((TensorProduct.mk k (H k ⊗[k] H k) (H k)).flip (1 : H k))))
      have hfg : fL = fR := TensorProduct.ext' fun a b => by
        change L.ρ a l ⊗ₜ[k] (M.ρ b m ⊗ₜ[k] n) = L.ρ a l ⊗ₜ[k] (M.ρ b m ⊗ₜ[k] N.ρ 1 n)
        rw [map_one]; rfl
      LinearMap.congr_fun hfg (twistJ k)
    have hstep2 : ∀ w : (L.V ⊗[k] M.V) ⊗[k] N.V,
        assocV (pairAction (bialgTensorObj L M) N (twistJ k) w) = act3 d1J (assocV w) := fun w =>
      let fL : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        assocV.toLinearMap.comp
          ((LinearMap.applyₗ (R := k) (w : (bialgTensorObj L M).V ⊗[k] N.V)).comp
            (pairAction (bialgTensorObj L M) N).toLinearMap)
      let fR : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        (LinearMap.applyₗ (R := k) (assocV w)).comp
          (act3.toLinearMap.comp
            (assocH.toLinearMap.comp
              (Algebra.TensorProduct.map (hComulAlg k) (AlgHom.id k (H k))).toLinearMap))
      have hfg : fL = fR := TensorProduct.ext' fun a b => by
        let mapLMN := TensorProduct.AlgebraTensorModule.homTensorHomMap k k k
          (L.V ⊗[k] M.V) N.V (L.V ⊗[k] M.V) N.V
        let gL : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
          assocV.toLinearMap.comp
            ((LinearMap.applyₗ (R := k) w).comp
              (mapLMN.comp
                (((TensorProduct.mk k (Module.End k (L.V ⊗[k] M.V))
                    (Module.End k N.V)).flip (N.ρ b)).comp
                  (pairAction L M).toLinearMap)))
        let gR : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
          (LinearMap.applyₗ (R := k) (assocV w)).comp
            (act3.toLinearMap.comp
              (assocH.toLinearMap.comp ((TensorProduct.mk k (H k ⊗[k] H k) (H k)).flip b)))
        have hg : gL = gR := TensorProduct.ext' fun p q =>
          have h3 : assocV.toLinearMap.comp
                (TensorProduct.map (TensorProduct.map (L.ρ p) (M.ρ q)) (N.ρ b)) =
              (TensorProduct.map (L.ρ p) (TensorProduct.map (M.ρ q) (N.ρ b))).comp
                assocV.toLinearMap :=
            TensorProduct.ext_threefold fun _ _ _ => rfl
          LinearMap.congr_fun h3 w
        exact LinearMap.congr_fun hg (hComulAlg k a)
      LinearMap.congr_fun hfg (twistJ k)
    have hstep3 : ∀ (l : L.V) (m : M.V) (n : N.V),
        l ⊗ₜ[k] pairAction M N (twistJ k) (m ⊗ₜ[k] n) = act3 J23 (l ⊗ₜ[k] (m ⊗ₜ[k] n)) :=
      fun l m n => by
        change l ⊗ₜ[k] pairAction M N (twistJ k) (m ⊗ₜ[k] n) =
          L.ρ 1 l ⊗ₜ[k] pairAction M N (twistJ k) (m ⊗ₜ[k] n)
        rw [map_one]; rfl
    have hstep4 : ∀ z : L.V ⊗[k] (M.V ⊗[k] N.V),
        pairAction L (bialgTensorObj M N) (twistJ k) z = act3 d2J z := fun z =>
      let fL : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        (LinearMap.applyₗ (R := k) (z : L.V ⊗[k] (bialgTensorObj M N).V)).comp
          (pairAction L (bialgTensorObj M N)).toLinearMap
      let fR : (H k ⊗[k] H k) →ₗ[k] L.V ⊗[k] (M.V ⊗[k] N.V) :=
        (LinearMap.applyₗ (R := k) z).comp
          (act3.toLinearMap.comp
            (Algebra.TensorProduct.map (AlgHom.id k (H k)) (hComulAlg k)).toLinearMap)
      LinearMap.congr_fun (show fL = fR from TensorProduct.ext' fun _ _ => rfl) (twistJ k)
    refine TensorProduct.ext_threefold fun l m n => ?_
    have hmid : act3 d1J (act3 J12 (l ⊗ₜ[k] (m ⊗ₜ[k] n))) =
        act3 d2J (act3 J23 (l ⊗ₜ[k] (m ⊗ₜ[k] n))) := by
      let _ : Ring (H k ⊗[k] (H k ⊗[k] H k)) := Algebra.TensorProduct.instRing
      have hcoc : d1J * J12 = d2J * J23 := twistJ_cocycle_inv
      have h1 : act3 d1J (act3 J12 (l ⊗ₜ[k] (m ⊗ₜ[k] n))) =
          act3 (d1J * J12) (l ⊗ₜ[k] (m ⊗ₜ[k] n)) :=
        congrArg (fun f : Module.End k _ => f (l ⊗ₜ[k] (m ⊗ₜ[k] n))) (map_mul act3 d1J J12).symm
      have h2 : act3 (d2J * J23) (l ⊗ₜ[k] (m ⊗ₜ[k] n)) =
          act3 d2J (act3 J23 (l ⊗ₜ[k] (m ⊗ₜ[k] n))) :=
        congrArg (fun f : Module.End k _ => f (l ⊗ₜ[k] (m ⊗ₜ[k] n))) (map_mul act3 d2J J23)
      exact h1.trans ((congrArg (fun s => act3 s (l ⊗ₜ[k] (m ⊗ₜ[k] n))) hcoc).trans h2)
    exact (hstep2 (pairAction L M (twistJ k) (l ⊗ₜ[k] m) ⊗ₜ[k] n)).trans
      ((congrArg (act3 d1J) (hstep1 l m n)).trans
        (hmid.trans
          ((congrArg (act3 d2J) (hstep3 l m n).symm).trans
            (hstep4 (l ⊗ₜ[k] pairAction M N (twistJ k) (m ⊗ₜ[k] n))).symm)))
  left_unitality M := by
    let _ : AddCommGroup M.V := M.addCommGroup
    let _ : Module k M.V := M.module
    refine bialgRepHom_ext (TensorProduct.ext' fun (c : k) (m : M.V) => ?_)
    change (TensorProduct.lid k M.V) (c ⊗ₜ[k] m) =
      (TensorProduct.lid k M.V)
        (pairAction (bialgTensorUnit k (H k)) M (twistJ k)
          ((c : (bialgTensorUnit k (H k)).V) ⊗ₜ[k] m))
    have heval : TensorProduct.lid k M.V
          (pairAction (bialgTensorUnit k (H k)) M (twistJ k)
            ((c : (bialgTensorUnit k (H k)).V) ⊗ₜ[k] m)) =
        (hCounitAlg k 1 * c) • M.ρ (ep k) m + (hCounitAlg k (ga k) * c) • M.ρ (em k) m :=
      map_add (TensorProduct.lid k M.V) _ _
    refine (heval.trans ?_).symm
    rw [map_one, hCounit_gens.1, one_mul, ← smul_add, ← LinearMap.add_apply, ← map_add,
      ep_add_em, map_one, Module.End.one_apply, TensorProduct.lid_tmul]
  right_unitality M := by
    let _ : AddCommGroup M.V := M.addCommGroup
    let _ : Module k M.V := M.module
    refine bialgRepHom_ext (TensorProduct.ext' fun (m : M.V) (c : k) => ?_)
    change (TensorProduct.rid k M.V) (m ⊗ₜ[k] c) =
      (TensorProduct.rid k M.V)
        (pairAction M (bialgTensorUnit k (H k)) (twistJ k)
          (m ⊗ₜ[k] (c : (bialgTensorUnit k (H k)).V)))
    have heval : TensorProduct.rid k M.V
          (pairAction M (bialgTensorUnit k (H k)) (twistJ k)
            (m ⊗ₜ[k] (c : (bialgTensorUnit k (H k)).V))) =
        (hCounitAlg k (ep k) * c) • M.ρ 1 m + (hCounitAlg k (em k) * c) • M.ρ (ga k) m :=
      map_add (TensorProduct.rid k M.V) _ _
    refine (heval.trans ?_).symm
    rw [counit_ep, counit_em, one_mul, zero_mul, zero_smul, add_zero, map_one,
      Module.End.one_apply, TensorProduct.rid_tmul]

lemma nonempty_twistMonoidal (k : Type u) [Field k] [CharZero k] :
    Nonempty (twistFunctor k).Monoidal :=
  ⟨(twistCoreMonoidal k).toMonoidal⟩

omit [CharZero k] in
lemma exists_nontrivial_H : ∃ x : H k, IsNontrivialSkewPrimitive k x := by
  rcases hasNontrivialSkewPrim_H (k := k) with ⟨h1, hr, hcom, hnot⟩
  exact ⟨gz k, 1, gr k, ⟨h1, hr, hcom⟩, hnot⟩

lemma not_exists_nontrivial_HJ : ¬ ∃ x : HJ k, IsNontrivialSkewPrimitive k x := by
  rintro ⟨⟨x⟩, ⟨g⟩, ⟨h⟩, ⟨⟨hgc, hgd⟩, ⟨hhc, hhd⟩, hxd⟩, hnot⟩
  let inv := (hToHJAlgEquiv k).symm.toLinearMap
  let e := (hToHJAlgEquiv k).toLinearMap
  have hcancel : ∀ s : H k ⊗[k] H k,
      TensorProduct.map inv inv (TensorProduct.map e e s) = s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add u v hu hv => simp [map_add, hu, hv]
  have hgd' : hjComulAlg k g = g ⊗ₜ[k] g := by
    have := congrArg (TensorProduct.map inv inv) hgd
    exact (hcancel (hjComulAlg k g)).symm.trans this
  have hhd' : hjComulAlg k h = h ⊗ₜ[k] h := by
    have := congrArg (TensorProduct.map inv inv) hhd
    exact (hcancel (hjComulAlg k h)).symm.trans this
  have hxd' : hjComulAlg k x = g ⊗ₜ[k] x + x ⊗ₜ[k] h := by
    have := congrArg (TensorProduct.map inv inv) hxd
    rw [map_add] at this
    exact (hcancel (hjComulAlg k x)).symm.trans this
  obtain ⟨c, hc⟩ := noNontrivialSkewPrim_HJ g h x ⟨hgd', hgc⟩ ⟨hhd', hhc⟩ hxd'
  exact hnot ⟨c, hj_ext hc⟩

/-- Universe-polymorphic `CharZero` instance on `ULift.{u} ℚ`. -/
lemma charZero_ulift_rat : CharZero (ULift.{u} ℚ) :=
  ⟨fun m n h => Nat.cast_injective (R := ℚ) (by
    have hcast : ∀ t : ℕ, (t : ULift.{u} ℚ).down = (t : ℚ) := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ih
    exact (hcast m).symm.trans ((congrArg ULift.down h).trans (hcast n)))⟩

end MonoidalEquiv

end MO286695Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286695.main) := by
  intro hmain
  have : CharZero (ULift ℚ) := MO286695Proof.charZero_ulift_rat
  let k := AlgebraicClosure (ULift ℚ)
  have hiff := hmain k (MO286695Proof.H k) (MO286695Proof.HJ k)
    ⟨MO286695Proof.hToHJAlgEquiv k⟩
    ⟨MO286695Proof.twistFunctor k, MO286695Proof.twistFunctor_isEquivalence,
      inferInstance, MO286695Proof.nonempty_twistMonoidal k⟩
  exact MO286695Proof.not_exists_nontrivial_HJ (k := k)
    (hiff.mp (MO286695Proof.exists_nontrivial_H (k := k)))
