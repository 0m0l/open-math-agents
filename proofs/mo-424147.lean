import OMAStatements.S_mo_424147
import Mathlib

/-!
# Disproof for MathOverflow 424147 (question (b))

Counterexample with `n = 4`, `D = 1`, `R = ℤ_4[x^{±1}]`. Let `A = C = R / 2R`, both quasi-free
(`R / 2R ≅ R ⊗ (ℤ_4 / 2)`). Let `B = R² / N` with `N` spanned by `(2, 0)` and `(x - 1, 2)`; this is
the module `im [[2, 0], [1 - x, 2]]` from the asker's own comment, presented by generators
`a = [(1, 0)]`, `c = [(0, 1)]` with `2a = 0` and `(x - 1)a = -2c`.
The maps are `f (r mod 2) = [(r, 0)]` and `g [(r, s)] = s mod 2`.

`B` is not quasi-free: multiplication by `x - 1` on `R` has a `ℤ_4`-linear left inverse `ρ`
(a geometric-sum map), hence so does multiplication by `x - 1` on any `R ⊗ M₀`. In a quasi-free
`B` this would give `a = -2u` for some `u`, i.e. `(1, 0) + 2(r, s) ∈ N`, which is refuted by the
augmentation `x ↦ 1` on the first coordinate (`1 + 2t = 2t'` has no solution in `ℤ_4`).

So `C` and `A` are quasi-free while `B` is not, and the equivalence fails.
The relevant module comes from the asker's comment under the question; the answer posted on
MathOverflow suggests a similar extension (a nontrivial extension of `x`-twisted modules),
worked out there over a prime `n = p`, where it in fact splits.
-/

open TensorProduct OMA.S_mo_424147

namespace MO424147

abbrev G : Type := Fin 1 → ℤ

abbrev R : Type := LaurentRing 4 1

/-- The variable `x`. -/
noncomputable def X : R := AddMonoidAlgebra.single (1 : G) 1

/-- The monomial `x^j`. -/
noncomputable def T (j : ℤ) : R := AddMonoidAlgebra.single (fun _ : Fin 1 => j) 1

/-- Geometric sums: `S k = 1 + x + ⋯ + x^{k-1}` for `k ≥ 0` and
`S k = -(x^{-1} + ⋯ + x^{k})` for `k < 0`, so that `S (k + 1) = S k + x^k`. -/
noncomputable def S : ℤ → R
  | Int.ofNat m => ∑ j ∈ Finset.range m, T j
  | Int.negSucc m => -∑ j ∈ Finset.range (m + 1), T (Int.negSucc j)

theorem S_ofNat (m : ℕ) : S (m : ℤ) = ∑ j ∈ Finset.range m, T j := rfl

theorem S_negSucc (m : ℕ) :
    S (Int.negSucc m) = -∑ j ∈ Finset.range (m + 1), T (Int.negSucc j) := rfl

theorem S_succ (k : ℤ) : S (k + 1) = S k + T k := by
  rcases k with m | m
  · show S ((m : ℤ) + 1) = S (m : ℤ) + T (m : ℤ)
    rw [← Nat.cast_succ, S_ofNat, S_ofNat, Finset.sum_range_succ]
  · rcases m with _ | m
    · show S (Int.negSucc 0 + 1) = S (Int.negSucc 0) + T (Int.negSucc 0)
      rw [show Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) from rfl, S_ofNat, S_negSucc]
      simp
    · show S (Int.negSucc (m + 1) + 1) = S (Int.negSucc (m + 1)) + T (Int.negSucc (m + 1))
      have hm : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
        rw [Int.negSucc_eq, Int.negSucc_eq]
        omega
      rw [hm, S_negSucc, S_negSucc, Finset.sum_range_succ _ (m + 1)]
      abel

theorem single_eq (g : G) (c : ZMod 4) : AddMonoidAlgebra.single g c = c • T (g 0) := by
  have hg : g = fun _ => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [T, AddMonoidAlgebra.smul_single', mul_one, ← hg]

/-- A `ℤ_4`-linear left inverse of multiplication by `x - 1`: `x^k ↦ S k`. -/
noncomputable def ρ : R →ₗ[ZMod 4] R :=
  Finsupp.linearCombination (ZMod 4) (fun g : G => S (g 0)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv (ZMod 4)).toLinearMap

theorem ρ_single (g : G) (c : ZMod 4) : ρ (AddMonoidAlgebra.single g c) = c • S (g 0) := by
  change Finsupp.linearCombination (ZMod 4) (fun g : G => S (g 0))
    (AddMonoidAlgebra.single g c).coeff = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem ρ_mul (r : R) : ρ ((X - 1) * r) = r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy]
  | single g c =>
    rw [sub_mul, one_mul, X, AddMonoidAlgebra.single_mul_single, one_mul, map_sub, ρ_single,
      ρ_single, single_eq g c]
    have h1 : (1 + g) 0 = g 0 + 1 := by rw [Pi.add_apply, Pi.one_apply, add_comm]
    rw [h1, S_succ, smul_add, add_sub_cancel_left]

theorem Φ_inv {M₀ : Type} [AddCommGroup M₀] [Module (ZMod 4) M₀] (t : R ⊗[ZMod 4] M₀) :
    TensorProduct.map ρ LinearMap.id ((X - 1) • t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero]
  | tmul r m => rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, smul_eq_mul, ρ_mul,
      LinearMap.id_apply]
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

/-- The augmentation `x ↦ 1`. -/
noncomputable def ε : R →ₐ[ZMod 4] ZMod 4 := AddMonoidAlgebra.lift (ZMod 4) (ZMod 4) G 1

theorem ε_X1 : ε (X - 1) = 0 := by
  simp [ε, X, AddMonoidAlgebra.lift_single]

/-- The ideal `2R`, written as the extension of `2ℤ_4`. -/
noncomputable def J : Ideal R := (Ideal.span {(2 : ZMod 4)}).map (algebraMap (ZMod 4) R)

theorem J_eq : J = Ideal.span {(2 : R)} := by
  rw [J, Ideal.map_span, Set.image_singleton, map_ofNat]

theorem qf_A : QuasiFree 4 1 (R ⧸ J) :=
  ⟨ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.quotIdealMapEquivTensorQuot R
      (Ideal.span {(2 : ZMod 4)})).toLinearEquiv⟩⟩

/-- The relations of `B`: `(2, 0)` and `(x - 1, 2)`. -/
noncomputable def N : Submodule R (R × R) := Submodule.span R {((2 : R), (0 : R)), (X - 1, (2 : R))}

theorem hN1 : ((2 : R), (0 : R)) ∈ N := Submodule.subset_span (Set.mem_insert _ _)

theorem hN2 : (X - 1, (2 : R)) ∈ N :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem hf : J ≤ LinearMap.ker (N.mkQ ∘ₗ LinearMap.inl R R R) := by
  rw [J_eq]
  simp only [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.inl_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hN1

theorem hg : N ≤ LinearMap.ker (Submodule.mkQ J ∘ₗ LinearMap.snd R R R) := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · simp
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [J_eq]
    exact Ideal.subset_span (Set.mem_singleton _)

/-- `f (r mod 2) = [(r, 0)]`. -/
noncomputable def f : R ⧸ J →ₗ[R] (R × R) ⧸ N :=
  Submodule.liftQ J (N.mkQ ∘ₗ LinearMap.inl R R R) hf

/-- `g [(r, s)] = s mod 2`. -/
noncomputable def g : (R × R) ⧸ N →ₗ[R] R ⧸ J :=
  Submodule.liftQ N (Submodule.mkQ J ∘ₗ LinearMap.snd R R R) hg

/-- Half of an element of `ℤ_4` killed by `2`. -/
def half (t : ZMod 4) : ZMod 4 := if t = 2 then 1 else 0

theorem half_zero : half 0 = 0 := by decide

/-- In `R`, the annihilator of `2` is `2R` (checked coefficientwise). -/
theorem ann2 (y : R) (hy : y * 2 = 0) : ∃ z : R, y = z * 2 := by
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange half half_zero y.coeff), ?_⟩
  rw [mul_two] at hy ⊢
  ext k
  have hk := congrArg (fun w : R => w.coeff k) hy
  have key : ∀ t : ZMod 4, t + t = 0 → t = half t + half t := by decide
  exact key (y.coeff k) hk

theorem f_inj : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr ?_
  intro a ha
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective J a
  simp only [f, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.inl_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
  rw [Submodule.Quotient.mk_eq_zero, J_eq, Ideal.mem_span_singleton']
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp ha
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨z, rfl⟩ := ann2 β h2
  exact ⟨α + z * (X - 1), by rw [← h1]; ring⟩

theorem g_surj : Function.Surjective g := by
  intro c
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective J c
  refine ⟨Submodule.Quotient.mk ((0 : R), s), ?_⟩
  simp only [g, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    Submodule.mkQ_apply]

theorem exact_fg : LinearMap.range f = LinearMap.ker g := by
  ext b
  obtain ⟨⟨r, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective N b
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hb
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective J a
    rw [← ha, LinearMap.mem_ker]
    simp only [f, g, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.snd_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_zero]
  · intro hb
    rw [LinearMap.mem_ker] at hb
    simp only [g, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
    rw [J_eq, Ideal.mem_span_singleton'] at hb
    obtain ⟨t, rfl⟩ := hb
    refine LinearMap.mem_range.mpr ⟨Submodule.Quotient.mk (r - t * (X - 1)), ?_⟩
    simp only [f, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hv : (r - t * (X - 1), (0 : R)) - (r, t * 2) = (-t) • (X - 1, (2 : R)) := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [hv]
    exact N.smul_mem _ hN2

/-- The generator `a = [(1, 0)]` of `B`. -/
noncomputable def a0 : (R × R) ⧸ N := Submodule.Quotient.mk ((1 : R), (0 : R))

/-- The generator `c = [(0, 1)]` of `B`. -/
noncomputable def c0 : (R × R) ⧸ N := Submodule.Quotient.mk ((0 : R), (1 : R))

theorem hac : (X - 1) • a0 + (2 : R) • c0 = 0 := by
  rw [a0, c0, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  have hv : (X - 1) • ((1 : R), (0 : R)) + (2 : R) • ((0 : R), (1 : R)) = (X - 1, (2 : R)) := by
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_one, mul_zero, add_zero, zero_add]
  rw [hv]
  exact hN2

theorem B_not_qf : ¬ QuasiFree 4 1 ((R × R) ⧸ N) := by
  rintro ⟨M₀, i₁, i₂, ⟨e⟩⟩
  have h0 : (X - 1) • a0 = -(c0 + c0) := by
    rw [← two_smul R c0]
    exact eq_neg_of_add_eq_zero_left hac
  have h1 : (X - 1) • e a0 = -(e c0 + e c0) := by
    calc (X - 1) • e a0 = e ((X - 1) • a0) := (map_smul e (X - 1) a0).symm
      _ = e (-(c0 + c0)) := by rw [h0]
      _ = -(e c0 + e c0) := by rw [map_neg, map_add]
  have h2 := Φ_inv (e a0)
  rw [h1, map_neg, map_add] at h2
  have h3 := congrArg e.symm h2
  rw [LinearEquiv.symm_apply_apply, map_neg, map_add] at h3
  obtain ⟨⟨r, s⟩, hu⟩ :=
    Submodule.Quotient.mk_surjective N (e.symm (TensorProduct.map ρ LinearMap.id (e c0)))
  rw [← hu] at h3
  have h4 : ((1 : R), (0 : R)) + ((r, s) + (r, s)) ∈ N := by
    refine (Submodule.Quotient.mk_eq_zero N).mp ?_
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
    change a0 + _ = 0
    rw [← h3, neg_add_cancel]
  obtain ⟨α, β, h5⟩ := Submodule.mem_span_pair.mp h4
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at h5
  obtain ⟨h6, -⟩ := h5
  have h7 := congrArg ε h6
  simp only [map_add, map_mul, map_one, ε_X1, mul_zero, add_zero, map_ofNat] at h7
  revert h7
  generalize ε α = p
  generalize ε r = q
  revert p q
  decide

end MO424147

open MO424147 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424147.main) := by
  intro h
  exact B_not_qf ((h 4 1 (by norm_num) (R ⧸ J) ((R × R) ⧸ N) (R ⧸ J) f g f_inj g_surj
    exact_fg qf_A).mp qf_A)
