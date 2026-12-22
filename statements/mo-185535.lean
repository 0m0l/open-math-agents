import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_185535

/-- A small abelian group (additive notation). -/
structure AbGroup where
  ty : Type
  zero : ty
  add : ty → ty → ty
  neg : ty → ty
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
abbrev AbHom (G H : AbGroup) : Type :=
  { f : G.ty → H.ty // f G.zero = H.zero ∧ ∀ x y, f (G.add x y) = H.add (f x) (f y) }

/-- Bijectivity (isomorphism) of an abelian group homomorphism. -/
def IsAbIso {G H : AbGroup} (f : AbHom G H) : Prop :=
  (∀ x y, f.val x = f.val y → x = y) ∧ (∀ y, ∃ x, f.val x = y)

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.val (f.val a) = C.zero) ∧ (∀ b, g.val b = C.zero → ∃ a, f.val a = b)

/-- A short exact sequence `0 → A --f--> B --g--> C → 0`. -/
def ShortExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x y, f.val x = f.val y → x = y) ∧ ExactAt f g ∧ (∀ c, ∃ b, g.val b = c)

/-- A trivial (zero) abelian group predicate. -/
def IsZeroAb (G : AbGroup) : Prop :=
  ∀ x : G.ty, x = G.zero

/-- Kernel subgroup `ker(f) ⊆ G` of an abelian group homomorphism `f : G → H`. -/
def KerAb {G H : AbGroup} (f : AbHom G H) : AbGroup where
  ty := { x : G.ty // f.val x = H.zero }
  zero := ⟨G.zero, f.property.1⟩
  add := fun x y => ⟨G.add x.val y.val, by
    rw [f.property.2, x.property, y.property, H.zero_add]⟩
  neg := fun x => ⟨G.neg x.val, by
    have az : ∀ a, H.add a H.zero = a := fun a => (H.add_comm a H.zero).trans (H.zero_add a)
    have h0 : H.add (f.val (G.neg x.val)) (f.val x.val) = H.zero := by
      rw [← f.property.2, G.add_left_neg, f.property.1]
    rw [x.property, az] at h0
    exact h0⟩
  add_assoc := fun x y z => Subtype.ext (G.add_assoc x.val y.val z.val)
  add_comm := fun x y => Subtype.ext (G.add_comm x.val y.val)
  zero_add := fun x => Subtype.ext (G.zero_add x.val)
  add_left_neg := fun x => Subtype.ext (G.add_left_neg x.val)

/-- A truncated Postnikov homology exact couple above a base Postnikov truncation `g = τ_{≤k} h`:
    - `D s t` models `(τ_{≤k+s} h)_t(X)` for `s : Nat`, with `D 0 t = g_t(X)`;
    - `E s t` models the `s`-th fiber layer (`E 0 t = g_t(X)` and `E (s+1) t = H_{t-(k+s+1)}(X; π_{k+s+1} h)`);
    - For `s = 0`, `i0 : E 0 t ⇄ D 0 t : i0Inv` is an isomorphism of abelian groups;
    - For each `s : Nat` and `t : Int`, we have the long exact sequence of the Postnikov fiber
      `E (s+1) (t+1) --i--> D (s+1) (t+1) --p--> D s (t+1) --kInv--> E (s+1) t --i--> D (s+1) t`. -/
structure PostnikovTower where
  D : Nat → Int → AbGroup
  E : Nat → Int → AbGroup
  i0 : ∀ t, AbHom (E 0 t) (D 0 t)
  i0Inv : ∀ t, AbHom (D 0 t) (E 0 t)
  i0_left : ∀ t x, (i0Inv t).val ((i0 t).val x) = x
  i0_right : ∀ t y, (i0 t).val ((i0Inv t).val y) = y
  i : ∀ s t, AbHom (E (s + 1) t) (D (s + 1) t)
  p : ∀ s t, AbHom (D (s + 1) t) (D s t)
  kInv : ∀ s t, AbHom (D s (t + 1)) (E (s + 1) t)
  exact_ip : ∀ s t, ExactAt (i s t) (p s t)
  exact_pk : ∀ s t, ExactAt (p s (t + 1)) (kInv s t)
  exact_ki : ∀ s t, ExactAt (kInv s t) (i s t)

/-- The `E^1`-page differential `d^1 : E_{s, t+1} → E_{s+1, t}` of the generalized
    Atiyah–Hirzebruch spectral sequence from `g = τ_{≤k} h`, defined by `d^1_0 = kInv_0 ∘ i_0`
    and `d^1_{s+1} = kInv_{s+1} ∘ i_s`. -/
def d1 (T : PostnikovTower) : ∀ (s : Nat) (t : Int), AbHom (T.E s (t + 1)) (T.E (s + 1) t)
  | 0, t =>
      ⟨fun x => (T.kInv 0 t).val ((T.i0 (t + 1)).val x),
       ⟨by dsimp only; rw [(T.i0 (t + 1)).property.1, (T.kInv 0 t).property.1],
        fun x y => by dsimp only; rw [(T.i0 (t + 1)).property.2, (T.kInv 0 t).property.2]⟩⟩
  | s + 1, t =>
      ⟨fun x => (T.kInv (s + 1) t).val ((T.i s (t + 1)).val x),
       ⟨by dsimp only; rw [(T.i s (t + 1)).property.1, (T.kInv (s + 1) t).property.1],
        fun x y => by dsimp only; rw [(T.i s (t + 1)).property.2, (T.kInv (s + 1) t).property.2]⟩⟩

/-- **Generalized Atiyah–Hirzebruch spectral sequence from a Postnikov truncation
    `g = τ_{≤k} h` (MO 185535).**

    1. *Exact Couple Differential (`d^1 ∘ d^1 = 0`)*: For EVERY `PostnikovTower` `T`,
       every `s : Nat`, and every `t : Int`, the composite
       `E_{s, t+2} --d^1--> E_{s+1, t+1} --d^1--> E_{s+2, t}` is identically zero,
       so `(E^1, d^1)` is a chain complex with `E^1_{0, t} ≅ g_t(X)`.
    2. *Tower Stabilization*: If all higher Postnikov layers vanish above stage `N`
       (`∀ s ≥ N, ∀ t, IsZeroAb (T.E (s + 1) t)`), then `p s t : D (s + 1) t → D s t`
       is an isomorphism for all `s ≥ N` and all `t : Int`.
    3. *2-Stage Convergence to `h = τ_{≤k+1} h` (`E^2`-Exact Sequence)*: For any `PostnikovTower`
       `T` and degree `t : Int`, the edge map `p 0 (t + 1) : D 1 (t + 1) → D 0 (t + 1)` factors
       through an induced surjective homomorphism `pBar : D 1 (t + 1) → KerAb (d1 T 0 t)` fitting
       into the exact `E^2`-convergence sequence
       `E 0 (t+2) --d^1--> E 1 (t+1) --i--> D 1 (t+1) --pBar--> KerAb (d^1_{0,t}) → 0`.
       In particular, when `d^1_{0, t} = 0` and `d^1_{0, t+1} = 0` (trivial `k`-invariants),
       `0 → E 1 (t + 1) → D 1 (t + 1) → D 0 (t + 1) → 0` is short exact.
    4. *Non-Degenerate Positive & Negative Witness (Non-Trivial `k`-Invariant `ℤ → ℤ/2ℤ`)*:
       There exists a `PostnikovTower` `T` stabilizing at `N = 1` (`∀ s ≥ 1, ∀ t, IsZeroAb (T.E (s+1) t)`)
       such that:
       - (4a) *Non-trivial differential*: `∃ x, (d1 T 0 0).val x ≠ (T.E 1 0).zero`;
       - (4b) *Negative witness*: the raw edge map `T.p 0 1 : D 1 1 → D 0 1` is NOT surjective
         (so `E^1` does not collapse to `h` without passing to `E^2`);
       - (4c) *Positive witness*: after passing to `E^2_{0, 1} = KerAb (d1 T 0 0)`, the induced
         map `D 1 1 → KerAb (d1 T 0 0)` IS an isomorphism! -/
theorem main :
    -- (1) d^1 ∘ d^1 = 0 universally
    (∀ (T : PostnikovTower) (s : Nat) (t : Int) (x : (T.E s (t + 1 + 1)).ty),
      (d1 T (s + 1) t).val ((d1 T s (t + 1)).val x) = (T.E (s + 2) t).zero) ∧
    -- (2) Stabilization: vanishing layers above N force p_s to be isomorphisms for s ≥ N
    (∀ (T : PostnikovTower) (N : Nat),
      (∀ s, N ≤ s → ∀ t, IsZeroAb (T.E (s + 1) t)) →
      ∀ s, N ≤ s → ∀ t, IsAbIso (T.p s t)) ∧
    -- (3a) 2-stage E^2-convergence sequence: E_{0,t+2} --d^1--> E_{1,t+1} --i--> D_{1,t+1} --pBar--> Ker(d^1_{0,t}) → 0
    (∀ (T : PostnikovTower) (t : Int),
      ∃ pBar : AbHom (T.D 1 (t + 1)) (KerAb (d1 T 0 t)),
        (∀ y, (T.i0 (t + 1)).val (pBar.val y).val = (T.p 0 (t + 1)).val y) ∧
        ExactAt (d1 T 0 (t + 1)) (T.i 0 (t + 1)) ∧
        ExactAt (T.i 0 (t + 1)) pBar ∧
        (∀ z, ∃ y, pBar.val y = z)) ∧
    -- (3b) Collapse criterion: trivial d^1 at t and t+1 yields ShortExact (i 0 (t+1)) (p 0 (t+1))
    (∀ (T : PostnikovTower) (t : Int),
      (∀ x, (d1 T 0 t).val x = (T.E 1 t).zero) →
      (∀ x, (d1 T 0 (t + 1)).val x = (T.E 1 (t + 1)).zero) →
      ShortExact (T.i 0 (t + 1)) (T.p 0 (t + 1))) ∧
    -- (4) Concrete 2-stage Postnikov witness with non-trivial k-invariant ℤ → ℤ/2ℤ
    (∃ T : PostnikovTower,
      (∀ s, 1 ≤ s → ∀ t, IsZeroAb (T.E (s + 1) t)) ∧
      (∃ x, (d1 T 0 0).val x ≠ (T.E 1 0).zero) ∧
      (¬ ∀ y : (T.D 0 1).ty, ∃ x : (T.D 1 1).ty, (T.p 0 1).val x = y) ∧
      (∃ pBar : AbHom (T.D 1 1) (KerAb (d1 T 0 0)),
        (∀ y, (T.i0 1).val (pBar.val y).val = (T.p 0 1).val y) ∧
        IsAbIso pBar)) := by
  sorry

end OMA.S_mo_185535
