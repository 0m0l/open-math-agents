import OMAStatements.S_mo_348340

namespace OMA.R_mo_348340_R1

open OMA.S_mo_348340 (QuiverConnected HasQuiver RepFinite GlDimLE)

-- Credit: @bigdegenenergy

/-- Bounded dimension over a finite field gives finitely many algebra isomorphism classes,
without any restriction on the quiver, representation type, or global dimension. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (D : ℕ),
    ∃ (N : ℕ) (B : Fin N → AlgCat.{0} K),
      ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
        Module.finrank K A ≤ D → ∃ k, Nonempty (A ≃ₐ[K] B k)

/-- The algebras of interest for a fixed field and quiver have uniformly bounded dimension.
This is asked over both finite and infinite fields, so the same bound can be used in either case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (a : Fin n → Fin n → ℕ), QuiverConnected a →
    ∃ D : ℕ, ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
      HasQuiver K A a → RepFinite A → (∃ d : ℕ, GlDimLE A d) → Module.finrank K A ≤ D

/-- Over an infinite field the remaining finiteness problem is confined to bounded dimension. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n : ℕ) (a : Fin n → Fin n → ℕ),
    QuiverConnected a → ∀ D : ℕ,
      ∃ (N : ℕ) (B : Fin N → AlgCat.{0} K),
        ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A], HasQuiver K A a →
          RepFinite A → (∃ d : ℕ, GlDimLE A d) → Module.finrank K A ≤ D →
          ∃ k, Nonempty (A ≃ₐ[K] B k)

/-- Code each algebra by its addition, multiplication, and scalar embedding on a standard
finite carrier. Two realizations of the same code are isomorphic. -/
theorem boundedFiniteField : H1 := by
  classical
  intro K _ _ D
  letI : Fintype K := Fintype.ofFinite K
  let M := Fintype.card K ^ D
  let Code := Σ m : Fin (M + 1),
    (Fin m.val → Fin m.val → Fin m.val) × (Fin m.val → Fin m.val → Fin m.val) ×
      (K → Fin m.val)
  letI : Fintype Code := by
    dsimp [Code]
    infer_instance
  let realizes (B : AlgCat.{0} K) (c : Code) : Prop :=
    ∃ e : B ≃ Fin c.1.val,
      (∀ x y, e (x + y) = c.2.1 (e x) (e y)) ∧
      (∀ x y, e (x * y) = c.2.2.1 (e x) (e y)) ∧
      (∀ r, e (algebraMap K B r) = c.2.2.2 r)
  have same (B C : AlgCat.{0} K) (c : Code) (hB : realizes B c) (hC : realizes C c) :
      Nonempty (B ≃ₐ[K] C) := by
    obtain ⟨e, heAdd, heMul, heMap⟩ := hB
    obtain ⟨f, hfAdd, hfMul, hfMap⟩ := hC
    refine ⟨{ toEquiv := e.trans f.symm
              map_mul' := ?_
              map_add' := ?_
              commutes' := ?_ }⟩
    · intro x y
      apply f.injective
      change f (f.symm (e (x * y))) = f (f.symm (e x) * f.symm (e y))
      simp only [Equiv.apply_symm_apply, heMul, hfMul]
    · intro x y
      apply f.injective
      change f (f.symm (e (x + y))) = f (f.symm (e x) + f.symm (e y))
      simp only [Equiv.apply_symm_apply, heAdd, hfAdd]
    · intro r
      apply f.injective
      change f (f.symm (e (algebraMap K B r))) = f (algebraMap K C r)
      simp only [Equiv.apply_symm_apply, heMap, hfMap]
  let T := {c : Code // ∃ B : AlgCat.{0} K, realizes B c}
  letI : Fintype T := Fintype.ofFinite T
  let pick (c : T) : AlgCat.{0} K := Classical.choose c.property
  have hpick (c : T) : realizes (pick c) c.val := Classical.choose_spec c.property
  let enum := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => pick (enum i), ?_⟩
  intro A _ _ _ hA
  letI : Finite A := Module.finite_iff_finite.mp (inferInstance : Module.Finite K A)
  letI : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A ≤ M := by
    rw [Module.card_eq_pow_finrank (K := K) (V := A)]
    exact pow_right_mono₀ (Fintype.card_pos : 1 ≤ Fintype.card K) hA
  let m : Fin (M + 1) := ⟨Fintype.card A, Nat.lt_succ_of_le hcard⟩
  let e : A ≃ Fin m.val := Fintype.equivFin A
  let c : Code := ⟨m, (fun x y => e (e.symm x + e.symm y)),
    (fun x y => e (e.symm x * e.symm y)), (fun r => e (algebraMap K A r))⟩
  have hc : realizes (AlgCat.of K A) c := by
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x y
      change e (x + y) = e (e.symm (e x) + e.symm (e y))
      simp only [Equiv.symm_apply_apply]
    · intro x y
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp only [Equiv.symm_apply_apply]
    · intro r
      rfl
  let t : T := ⟨c, ⟨AlgCat.of K A, hc⟩⟩
  obtain ⟨i, hi⟩ := enum.surjective t
  refine ⟨i, ?_⟩
  change Nonempty (A ≃ₐ[K] pick (enum i))
  rw [hi]
  exact same (AlgCat.of K A) (pick t) c hc (hpick t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_348340.main := by
  classical
  intro h₁ h₂ h₃ K _ n a ha
  obtain ⟨D, hD⟩ := h₂ K n a ha
  by_cases hK : Finite K
  · letI : Finite K := hK
    obtain ⟨N, B, hB⟩ := h₁ K D
    refine ⟨N, B, ?_⟩
    intro A _ _ _ hQ hrep hgl
    exact hB A (hD A hQ hrep hgl)
  · letI : Infinite K := not_finite_iff_infinite.mp hK
    obtain ⟨N, B, hB⟩ := h₃ K n a ha D
    refine ⟨N, B, ?_⟩
    intro A _ _ _ hQ hrep hgl
    exact hB A hQ hrep hgl (hD A hQ hrep hgl)

end OMA.R_mo_348340_R1
