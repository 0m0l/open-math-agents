import Mathlib.Logic.Equiv.Defs

/-!
# `mo-258234` — Chern isomorphism theorem in odd theory

Formalization of MathOverflow 258234
(<https://mathoverflow.net/questions/258234>):
Given the natural even Chern character isomorphism
$K^0(X) \otimes k \cong H^{\mathrm{ev}}(X; k)$, how does one deduce the odd Chern
character isomorphism $K^1(M) \otimes k \cong H^{\mathrm{odd}}(M; k)$ via suspension,
and where does the apparent extra copy of $k$ come from when using the unreduced
suspension $SM$?

1. **Reduced & Odd Chern Character Isomorphism**:
   For any `ChernSuspensionSystem` (encoding the even Chern isomorphisms on `SM` and `pt`,
   basepoint split retractions `i : pt → SM`, `r : SM → pt`, naturality `iH ∘ ch_SM = ch_pt ∘ iK`
   and `rH ∘ ch_pt = ch_SM ∘ rK`, and reduced suspension isomorphisms
   `K¹(M) ≅ K̃⁰(SM) = ker(iK)` and `H^odd(M) ≅ H̃^ev(SM) = ker(iH)`), `ch_SM` restricts
   canonically to an isomorphism `ch_red : ker(iK) ≅ ker(iH)` and induces the canonical
   odd Chern isomorphism `ch_odd : K¹(M) ≅ H^odd(M)`.
2. **Exact Splitting of the Unreduced Suspension (Cancellation of the Extra Copy of $k$)**:
   Both unreduced groups split canonically as `K⁰(SM) ≅ K¹(M) ⊕ K⁰(pt)` and
   `H^ev(SM) ≅ H^odd(M) ⊕ H^ev(pt)`, and under these splittings `ch_SM` decomposes as
   `ch_odd ⊕ ch_pt`: the extra copy of $k$ (`K⁰(pt) ≅ H^ev(pt)`) appears identically on
   both sides and cancels upon passing to reduced theories.
3. **Naturality of `ch_odd`**:
   Every morphism of `ChernSuspensionSystem` commutes with the induced odd Chern isomorphism.
4. **Positive Witness ($M = S^1$, $SM = S^2$)**:
   Explicit `circleChernSys` with `K¹(S¹) = H^odd(S¹) = ℤ` and `K⁰(S²) = H^ev(S²) = ℤ × ℤ`,
   where `ch_odd` is a non-trivial isomorphism (`ch_odd 1 ≠ 0`) while the unreduced
   `K⁰(S²) = ℤ × ℤ` is not isomorphic to `H^odd(S¹) = ℤ`.
5. **Negative / Extra-Copy Diagnosis Witness ($M = \mathrm{pt}$)**:
   Explicit `ptChernSys` with `K¹(pt) = H^odd(pt) = 0` and `K⁰(S(pt)) = H^ev(S(pt)) = ℤ`,
   where passing to reduced theories gives `ch_odd : 0 ≅ 0`, while forgetting to reduce
   leaves the single extra copy `ℤ ≇ 0`.
-/

namespace OMA.S_mo_258234

/-- Abelian group (lightweight standalone algebraic structure). -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Group homomorphism between `AbGroup`s. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

def AbHom.id (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

def AbHom.comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]

/-- Explicit isomorphism of `AbGroup`s. -/
structure AbIso (A B : AbGroup) where
  fwd : AbHom A B
  bwd : AbHom B A
  left_inv : ∀ x, bwd.toFun (fwd.toFun x) = x
  right_inv : ∀ y, fwd.toFun (bwd.toFun y) = y

/-- Kernel of an `AbHom` as an `AbGroup` (models reduced cohomology / reduced K-theory). -/
def AbKernel {A B : AbGroup} (f : AbHom A B) : AbGroup where
  Carrier := { x : A.Carrier // f.toFun x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add := fun x y => ⟨A.add x.val y.val, by rw [f.map_add, x.property, y.property, B.zero_add]⟩
  neg := fun x => ⟨A.neg x.val, by
    have h0 : B.add (f.toFun (A.neg x.val)) (f.toFun x.val) = B.zero := by
      rw [← f.map_add, A.add_left_neg, f.map_zero]
    rw [x.property, B.add_zero] at h0
    exact h0⟩
  add_assoc := fun x y z => Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add := fun x => Subtype.ext (A.zero_add x.val)
  add_zero := fun x => Subtype.ext (A.add_zero x.val)
  add_left_neg := fun x => Subtype.ext (A.add_left_neg x.val)
  add_comm := fun x y => Subtype.ext (A.add_comm x.val y.val)

/-- Direct sum `A ⊕ B` of two `AbGroup`s. -/
def AbProd (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun p q r => Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero := fun p => Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg := fun p => Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm := fun p q => Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

/-- Axiomatic package for deducing the odd Chern isomorphism from the even Chern
isomorphism on a suspension `SM` with basepoint `pt`:
- `iK, rK` and `iH, rH` are the split basepoint restriction/pullback maps on `SM`,
- `suspK : K¹(M) ≅ ker(iK) = K̃⁰(SM)` and `suspH : H^odd(M) ≅ ker(iH) = H̃^ev(SM)`
  are the reduced suspension isomorphisms,
- `ch_SM : K⁰(SM) ≅ H^ev(SM)` and `ch_pt : K⁰(pt) ≅ H^ev(pt)` are the even Chern
  isomorphisms natural with respect to `i` and `r`. -/
structure ChernSuspensionSystem where
  K0_SM : AbGroup
  K0_pt : AbGroup
  K1_M : AbGroup
  H_ev_SM : AbGroup
  H_ev_pt : AbGroup
  H_odd_M : AbGroup
  iK : AbHom K0_SM K0_pt
  rK : AbHom K0_pt K0_SM
  iK_rK : ∀ u, iK.toFun (rK.toFun u) = u
  iH : AbHom H_ev_SM H_ev_pt
  rH : AbHom H_ev_pt H_ev_SM
  iH_rH : ∀ v, iH.toFun (rH.toFun v) = v
  suspK : AbIso K1_M (AbKernel iK)
  suspH : AbIso H_odd_M (AbKernel iH)
  ch_SM : AbIso K0_SM H_ev_SM
  ch_pt : AbIso K0_pt H_ev_pt
  nat_i : ∀ x, iH.toFun (ch_SM.fwd.toFun x) = ch_pt.fwd.toFun (iK.toFun x)
  nat_r : ∀ u, ch_SM.fwd.toFun (rK.toFun u) = rH.toFun (ch_pt.fwd.toFun u)

/-- Morphism of `ChernSuspensionSystem`s (induced by a map of spaces `M₂ → M₁`). -/
structure ChernSysHom (S₁ S₂ : ChernSuspensionSystem) where
  fK0 : AbHom S₁.K0_SM S₂.K0_SM
  fK1 : AbHom S₁.K1_M S₂.K1_M
  fH0 : AbHom S₁.H_ev_SM S₂.H_ev_SM
  fHodd : AbHom S₁.H_odd_M S₂.H_odd_M
  comm_ch : ∀ x, fH0.toFun (S₁.ch_SM.fwd.toFun x) = S₂.ch_SM.fwd.toFun (fK0.toFun x)
  comm_suspK : ∀ x, (S₂.suspK.fwd.toFun (fK1.toFun x)).val = fK0.toFun (S₁.suspK.fwd.toFun x).val
  comm_suspH : ∀ y, (S₂.suspH.fwd.toFun (fHodd.toFun y)).val = fH0.toFun (S₁.suspH.fwd.toFun y).val

/-- Trivial abelian group `0`. -/
abbrev zeroAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Additive group of integers `ℤ`. -/
abbrev intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- Positive witness: `M = S¹`, `SM = S²`, with `K¹(S¹) = H^odd(S¹) = ℤ` and
`K⁰(S²) = H^ev(S²) = ℤ × ℤ` (first coordinate reduced/odd class, second basepoint class). -/
abbrev circleChernSys : ChernSuspensionSystem where
  K0_SM := AbProd intAb intAb
  K0_pt := intAb
  K1_M := intAb
  H_ev_SM := AbProd intAb intAb
  H_ev_pt := intAb
  H_odd_M := intAb
  iK := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
  rK := ⟨fun u => (0, u), rfl, fun _ _ => rfl⟩
  iK_rK := fun _ => rfl
  iH := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
  rH := ⟨fun v => (0, v), rfl, fun _ _ => rfl⟩
  iH_rH := fun _ => rfl
  suspK :=
    { fwd := ⟨fun x => ⟨(x, 0), rfl⟩, rfl, fun _ _ => rfl⟩
      bwd := ⟨fun p => p.val.1, rfl, fun _ _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm) }
  suspH :=
    { fwd := ⟨fun x => ⟨(x, 0), rfl⟩, rfl, fun _ _ => rfl⟩
      bwd := ⟨fun p => p.val.1, rfl, fun _ _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm) }
  ch_SM :=
    { fwd := AbHom.id (AbProd intAb intAb)
      bwd := AbHom.id (AbProd intAb intAb)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ch_pt :=
    { fwd := AbHom.id intAb
      bwd := AbHom.id intAb
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_i := fun _ => rfl
  nat_r := fun _ => rfl

/-- Negative / extra-copy witness: `M = pt`, with `K¹(pt) = H^odd(pt) = 0` and
`K⁰(S(pt)) = H^ev(S(pt)) = ℤ` (purely the basepoint summand). -/
abbrev ptChernSys : ChernSuspensionSystem where
  K0_SM := intAb
  K0_pt := intAb
  K1_M := zeroAb
  H_ev_SM := intAb
  H_ev_pt := intAb
  H_odd_M := zeroAb
  iK := AbHom.id intAb
  rK := AbHom.id intAb
  iK_rK := fun _ => rfl
  iH := AbHom.id intAb
  rH := AbHom.id intAb
  iH_rH := fun _ => rfl
  suspK :=
    { fwd := ⟨fun _ => ⟨0, rfl⟩, rfl, fun _ _ => rfl⟩
      bwd := ⟨fun _ => (), rfl, fun _ _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext p.property.symm }
  suspH :=
    { fwd := ⟨fun _ => ⟨0, rfl⟩, rfl, fun _ _ => rfl⟩
      bwd := ⟨fun _ => (), rfl, fun _ _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext p.property.symm }
  ch_SM :=
    { fwd := AbHom.id intAb
      bwd := AbHom.id intAb
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ch_pt :=
    { fwd := AbHom.id intAb
      bwd := AbHom.id intAb
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_i := fun _ => rfl
  nat_r := fun _ => rfl

/-- Main theorem for `mo-258234`: deducing the odd Chern isomorphism from the even
Chern isomorphism via reduced suspension, exact direct-sum splitting explaining the
cancellation of the extra basepoint copy, naturality, and non-degenerate witnesses. -/
theorem main :
    /- 1. Reduced & odd Chern isomorphism canonically induced from `ch_SM` -/
    (∀ S : ChernSuspensionSystem,
      ∃ (ch_red : AbIso (AbKernel S.iK) (AbKernel S.iH))
        (ch_odd : AbIso S.K1_M S.H_odd_M),
        (∀ x, (ch_red.fwd.toFun x).val = S.ch_SM.fwd.toFun x.val) ∧
        (∀ x, ch_odd.fwd.toFun x = S.suspH.bwd.toFun (ch_red.fwd.toFun (S.suspK.fwd.toFun x)))) ∧
    /- 2. Unreduced suspension splitting `K⁰(SM) ≅ K¹(M) ⊕ K⁰(pt)` and `H^ev(SM) ≅ H^odd(M) ⊕ H^ev(pt)`
          under which `ch_SM` decomposes as `ch_odd ⊕ ch_pt` -/
    (∀ S : ChernSuspensionSystem,
      ∃ (splitK : AbIso S.K0_SM (AbProd S.K1_M S.K0_pt))
        (splitH : AbIso S.H_ev_SM (AbProd S.H_odd_M S.H_ev_pt))
        (ch_odd : AbIso S.K1_M S.H_odd_M),
        (∀ x, (splitK.fwd.toFun x).2 = S.iK.toFun x) ∧
        (∀ y, (splitH.fwd.toFun y).2 = S.iH.toFun y) ∧
        (∀ x, splitH.fwd.toFun (S.ch_SM.fwd.toFun x) =
          (ch_odd.fwd.toFun (splitK.fwd.toFun x).1, S.ch_pt.fwd.toFun (splitK.fwd.toFun x).2))) ∧
    /- 3. Naturality of the induced odd Chern isomorphism -/
    (∀ (S₁ S₂ : ChernSuspensionSystem) (Φ : ChernSysHom S₁ S₂)
        (ch₁ : AbIso S₁.K1_M S₁.H_odd_M) (ch₂ : AbIso S₂.K1_M S₂.H_odd_M),
      (∀ x, (S₁.suspH.fwd.toFun (ch₁.fwd.toFun x)).val = S₁.ch_SM.fwd.toFun (S₁.suspK.fwd.toFun x).val) →
      (∀ x, (S₂.suspH.fwd.toFun (ch₂.fwd.toFun x)).val = S₂.ch_SM.fwd.toFun (S₂.suspK.fwd.toFun x).val) →
      ∀ x, Φ.fHodd.toFun (ch₁.fwd.toFun x) = ch₂.fwd.toFun (Φ.fK1.toFun x)) ∧
    /- 4. Positive witness (`M = S¹`, `SM = S²`): non-trivial odd Chern iso, while unreduced `K⁰(S²) ≇ H^odd(S¹)` -/
    ((∃ ch_odd : AbIso circleChernSys.K1_M circleChernSys.H_odd_M,
        ch_odd.fwd.toFun (1 : Int) = (1 : Int) ∧
        ch_odd.fwd.toFun (1 : Int) ≠ circleChernSys.H_odd_M.zero) ∧
      ¬ Nonempty (AbIso circleChernSys.K0_SM circleChernSys.H_odd_M)) ∧
    /- 5. Negative / extra-copy witness (`M = pt`): unreduced `K⁰(S(pt)) = ℤ` fails to match `H^odd(pt) = 0` -/
    (Nonempty (AbIso ptChernSys.K1_M ptChernSys.H_odd_M) ∧
      ¬ Nonempty (AbIso ptChernSys.K0_SM ptChernSys.H_odd_M)) := by
  sorry

end OMA.S_mo_258234
