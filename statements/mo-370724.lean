import Mathlib

/-!
# Normalization-Conductor Unit Cokernel for the Line Configuration `ℓ_n × 𝔸^m`

Source: https://mathoverflow.net/questions/370724 (answer, score 1)

For a field `k`, an integer `n = r + 3 ≥ 3`, an integer `m ≥ 0`, and an injective family
of slopes `c : Fin (r + 2) → k`, let `ℓ_n ⊂ 𝔸²_k` be the union of the `r + 2` lines
`x = c_i y` through the origin together with the transversal line `y = 1` meeting them
at `(c_i, 1)`. Over `S = k[z_1, ..., z_m]` (`MvPolynomial (Fin m) k`), the coordinate ring
of `ℓ_n ×_k 𝔸^m_k` is the image `A` of the normalization map

  `ι : S[x, y] → B := (Fin (r + 2) → Polynomial S) × Polynomial S`

sending `x ↦ (fun i => C (C (c i)) * X, X)`, `y ↦ (fun _ => X, 1)`, and `s ∈ S` diagonally.

This statement formalizes the normalization-conductor square and unit-cokernel computation
from the answer:
1. The exact conductor ideal `cond = {b ∈ B | ∀ b' ∈ B, b * b' ∈ ι.range}` equals
   `{b ∈ B | (∀ i, (X - 1) * X^(r+1) ∣ b.1 i) ∧ (∏ i, (X - C (C (c i)))) ∣ b.2}`.
2. Assuming `ringChar k = 0 ∨ r < ringChar k`, the local unipotent contribution
   `U_m = ker(B0ˣ → (Fin (r + 2) → kˣ)) ⧸ ker(A0ˣ → kˣ)` (where
   `B0 = Fin (r + 2) → S[t]/(t^(r+1))` and `A0` is the image of `S[x, y] → B0`) is
   isomorphic as a group to `Multiplicative (Fin ((r + 1).choose 2) → S)`, and the full
   Milnor unit cokernel `(B ⧸ cond)ˣ ⧸ (range(Bˣ) ⊔ range((A ⧸ cond_A)ˣ))` is isomorphic
   to `(Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → S)`.
3. Under the polynomial extension `m ↦ m + 1` induced by `MvPolynomial.rename Fin.castSucc`,
   the induced map on Milnor unit cokernels is bijective when `r = 0` (`n = 3`), and is
   split injective and not surjective for every `r ≥ 1` (`n ≥ 4`) and every `m ≥ 0`.

Note: `k` is in `Type 0` so `theorem main` has no stray universe polymorphism issues.
What is not stated: the algebraic `K_0` group itself, the Quillen-Suslin and `SK_1`
identifications `K_0(ℓ_n × 𝔸^m) ≅ ℤ ⊕ Pic(ℓ_n × 𝔸^m)`, the Milnor patching isomorphism
`Pic(A) ≃* coker`, the explicit line bundle witness for a missing class, and the
small-characteristic (`0 < ringChar k ≤ r`) description of `U_m`.

Credit: @yhay81
-/

namespace OMA.S_mo_370724

abbrev PolyS (k : Type) [CommRing k] (m : ℕ) :=
  MvPolynomial (Fin m) k

abbrev NormRing (k : Type) [CommRing k] (r m : ℕ) :=
  (Fin (r + 2) → Polynomial (PolyS k m)) × Polynomial (PolyS k m)

noncomputable def normHom (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    MvPolynomial (Fin 2) (PolyS k m) →+* NormRing k r m :=
  MvPolynomial.eval₂Hom
    (RingHom.prod (RingHom.pi fun _ => Polynomial.C) Polynomial.C)
    ![(fun i => Polynomial.C (MvPolynomial.C (c i)) * Polynomial.X, Polynomial.X),
      (fun _ => Polynomial.X, 1)]

noncomputable def curveRing (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Subring (NormRing k r m) :=
  (normHom k r m c).range

noncomputable def conductor (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Ideal (NormRing k r m) where
  carrier := { b | ∀ b', b * b' ∈ curveRing k r m c }
  add_mem' ha hb b' := by
    rw [add_mul]
    exact (curveRing k r m c).add_mem (ha b') (hb b')
  zero_mem' b' := by
    rw [zero_mul]
    exact (curveRing k r m c).zero_mem
  smul_mem' a b hb b' := by
    show (a * b) * b' ∈ curveRing k r m c
    rw [mul_comm a b, mul_assoc]
    exact hb (a * b')

noncomputable def conductorA (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Ideal (curveRing k r m c) :=
  (conductor k r m c).comap (curveRing k r m c).subtype

abbrev truncRing (k : Type) [CommRing k] (r m : ℕ) :=
  Polynomial (PolyS k m) ⧸
    Ideal.span ({Polynomial.X ^ (r + 1)} : Set (Polynomial (PolyS k m)))

abbrev b0Ring (k : Type) [CommRing k] (r m : ℕ) :=
  Fin (r + 2) → truncRing k r m

noncomputable def ev0Hom (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    MvPolynomial (Fin 2) (PolyS k m) →+* b0Ring k r m :=
  MvPolynomial.eval₂Hom
    (RingHom.pi fun _ => (Ideal.Quotient.mk _).comp Polynomial.C)
    ![fun i => Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.C (c i)) * Polynomial.X),
      fun _ => Ideal.Quotient.mk _ Polynomial.X]

noncomputable def a0Ring (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Subring (b0Ring k r m) :=
  (ev0Hom k r m c).range

noncomputable def evalConstT (k : Type) [CommRing k] (r m : ℕ) :
    truncRing k r m →+* PolyS k m :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp)

noncomputable def unipB (k : Type) [CommRing k] (r m : ℕ) : Subgroup (b0Ring k r m)ˣ where
  carrier := { u | ∀ i, evalConstT k r m (u.val i) = 1 }
  mul_mem' {a b} ha hb i := by
    change evalConstT k r m (a.val i * b.val i) = 1
    rw [map_mul, ha i, hb i, one_mul]
  one_mem' i := by
    change evalConstT k r m 1 = 1
    exact map_one _
  inv_mem' {a} ha i := by
    have hmul : a.val i * (a⁻¹).val i = 1 := congr_fun a.val_inv i
    have h := congr_arg (evalConstT k r m) hmul
    rw [map_mul, ha i, one_mul, map_one] at h
    exact h

noncomputable def unipA (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Subgroup (unipB k r m) where
  carrier := { u | u.val.val ∈ a0Ring k r m c }
  mul_mem' ha hb := (a0Ring k r m c).mul_mem ha hb
  one_mem' := (a0Ring k r m c).one_mem
  inv_mem' {u} ha := by
    rcases ha with ⟨F, hF⟩
    refine ⟨∑ j ∈ Finset.range (r + 1), (1 - F) ^ j, ?_⟩
    funext i
    have hw : (ev0Hom k r m c (1 - F)) i = 1 - u.val.val i := by
      rw [map_sub, map_one, hF]; rfl
    have hsum : (ev0Hom k r m c (∑ j ∈ Finset.range (r + 1), (1 - F) ^ j)) i =
        ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, Pi.pow_apply, hw]
    have hpow0 : (1 - u.val.val i) ^ (r + 1) = 0 := by
      have hx : evalConstT k r m (1 - u.val.val i) = 0 := by
        rw [map_sub, map_one, u.property i, sub_self]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (1 - u.val.val i)
      have hxp : p.eval 0 = 0 := by
        change evalConstT k r m (Ideal.Quotient.mk _ p) = 0; rwa [hp]
      rcases (Polynomial.dvd_iff_isRoot.mpr hxp) with ⟨q, hq⟩
      rw [← hp, hq, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨q ^ (r + 1), by rw [mul_pow, map_zero, sub_zero]⟩)
    have hgeom : u.val.val i * ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j = 1 := by
      have hg := mul_neg_geom_sum (1 - u.val.val i) (r + 1)
      have hsub : 1 - (1 - u.val.val i) = u.val.val i := by ring
      rw [hsub, hpow0, sub_zero] at hg
      exact hg
    have h2 : u⁻¹.val.val i * u.val.val i = 1 := congr_fun u.val.inv_val i
    rw [hsum]
    calc ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j
        = 1 * ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j := by
            obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
              (∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j)
            rw [← hq]; change Ideal.Quotient.mk _ q = Ideal.Quotient.mk _ (1 * q); rw [one_mul]
      _ = (u⁻¹.val.val i * u.val.val i) * ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j := by
          rw [h2]
      _ = u⁻¹.val.val i * (u.val.val i * ∑ j ∈ Finset.range (r + 1), (1 - u.val.val i) ^ j) :=
          mul_assoc _ _ _
      _ = u⁻¹.val.val i * 1 := by rw [hgeom]
      _ = u⁻¹.val.val i := by
          obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (u⁻¹.val.val i)
          rw [← hq]; change Ideal.Quotient.mk _ (q * 1) = Ideal.Quotient.mk _ q; rw [mul_one]

instance (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    (unipA k r m c).Normal :=
  ⟨fun n hn g => by
    have hc : g * n = n * g := by
      apply Subtype.ext; apply Units.ext; funext i
      exact mul_comm (g.val.val i) (n.val.val i)
    have : g * n * g⁻¹ = n := by rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    rwa [this]⟩

noncomputable def condInclA (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    (curveRing k r m c ⧸ conductorA k r m c) →+* (NormRing k r m ⧸ conductor k r m c) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (conductor k r m c)).comp
    (curveRing k r m c).subtype) (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

noncomputable def milnorSubgroup (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    Subgroup (NormRing k r m ⧸ conductor k r m c)ˣ :=
  (Units.map (Ideal.Quotient.mk (conductor k r m c)).toMonoidHom).range ⊔
    (Units.map (condInclA k r m c).toMonoidHom).range

instance (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    (milnorSubgroup k r m c).Normal :=
  ⟨fun n hn g => by
    have hc : g * n = n * g := by
      apply Units.ext
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective g.val
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective n.val
      change g.val * n.val = n.val * g.val
      rw [← ha, ← hb, ← map_mul, ← map_mul]
      exact congr_arg _ (mul_comm a b)
    have : g * n * g⁻¹ = n := by rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    rwa [this]⟩

abbrev milnorCoker (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :=
  (NormRing k r m ⧸ conductor k r m c)ˣ ⧸ milnorSubgroup k r m c

noncomputable def mapNormSucc (k : Type) [Field k] (r m : ℕ) :
    NormRing k r m →+* NormRing k r (m + 1) :=
  let ρ : PolyS k m →+* PolyS k (m + 1) :=
    (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
  let pρ : Polynomial (PolyS k m) →+* Polynomial (PolyS k (m + 1)) :=
    Polynomial.mapRingHom ρ
  { toFun := fun b => (fun i => pρ (b.1 i), pρ b.2)
    map_one' := by ext i <;> simp
    map_mul' := fun a b => by
      apply Prod.ext
      · funext i; simp
      · simp
    map_zero' := by ext i <;> simp
    map_add' := fun a b => by
      apply Prod.ext
      · funext i; simp
      · simp }

theorem main :
    ∀ (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k),
      Function.Injective c →
      (∀ b : NormRing k r m,
        b ∈ conductor k r m c ↔
          (∀ i : Fin (r + 2), (Polynomial.X - 1) * Polynomial.X ^ (r + 1) ∣ b.1 i) ∧
          (∏ i : Fin (r + 2), (Polynomial.X - Polynomial.C (MvPolynomial.C (c i)))) ∣ b.2) ∧
      ((ringChar k = 0 ∨ r < ringChar k) →
        Nonempty (unipB k r m ⧸ unipA k r m c ≃*
          Multiplicative (Fin ((r + 1).choose 2) → PolyS k m)) ∧
        Nonempty (milnorCoker k r m c ≃*
          (Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → PolyS k m))) ∧
      ((ringChar k = 0 ∨ r < ringChar k) →
        ∃ f : milnorCoker k r m c →* milnorCoker k r (m + 1) c,
          (∀ x : (NormRing k r m ⧸ conductor k r m c)ˣ,
            ∀ y : (NormRing k r (m + 1) ⧸ conductor k r (m + 1) c)ˣ,
              (∀ b : NormRing k r m,
                Ideal.Quotient.mk (conductor k r m c) b = x.val →
                Ideal.Quotient.mk (conductor k r (m + 1) c) (mapNormSucc k r m b) = y.val) →
              f (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
          (r = 0 → Function.Bijective f) ∧
          (1 ≤ r →
            (∃ g : milnorCoker k r (m + 1) c →* milnorCoker k r m c,
              g.comp f = MonoidHom.id _) ∧
            ¬ Function.Surjective f)) := by
  sorry

end OMA.S_mo_370724
