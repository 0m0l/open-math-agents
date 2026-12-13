import OMAStatements.S_mo_155224

-- Credit: @UlteriorAI
-- The finite-circle obstruction and Hilbert-function argument adapt AxiomMath/Stacks
-- at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under the Apache License 2.0.

section Worker3AbstractEuler

open scoped TensorProduct

private theorem TensorProduct.inductionOn {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

/- Adapted from AxiomMath/Stacks, commit f56a316d, Apache-2.0. -/


section Worker3External1

/- StacksFrontier.RingTheory.TensorProduct.IsBaseChangeSpan -/


/-!
# A base change is spanned by the image of its source

If `f : M →ₗ[R] N` exhibits `N` as the base change of `M` along `R → S`, then the image of `M`
spans `N` over `S`.

## Main results

* `IsBaseChange.span_range_eq_top`: the image of `M` spans the base change `N` over `S`.
-/



namespace IsBaseChange

/-- If `N` is the base change of `M` along `R → S`, the image of `M` spans `N` over `S`. -/
theorem span_range_eq_top {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Submodule.span S (Set.range f) = ⊤ :=
  eq_top_iff.2 fun n _ =>
    hf.inductionOn n (· ∈ Submodule.span S (Set.range f)) (Submodule.zero_mem _)
      (fun m => Submodule.subset_span ⟨m, rfl⟩)
      (fun s _ hn => Submodule.smul_mem _ s hn) (fun _ _ => Submodule.add_mem _)

end IsBaseChange


end Worker3External1


section Worker3External2

/- StacksFrontier.RingTheory.DeRham.Basic -/


open ExteriorAlgebra
namespace DeRhamBaseChange

section IsAlt

variable {S N P : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
  [AddCommMonoid P] [Module S P]

/-- A bilinear map vanishing on the diagonal of an additively closed spanning set is
alternating.  Additive closure is all that is used of the set: polarisation applied to
`x + y` gives antisymmetry on it, antisymmetry is a linear condition and hence holds on all
of `N`, and with `b` antisymmetric the `y` with `b y y = 0` form a submodule. -/
lemma isAlt_of_span_eq_top {b : N →ₗ[S] N →ₗ[S] P} {s : AddSubmonoid N}
    (hs : Submodule.span S (s : Set N) = ⊤) (h : ∀ x ∈ s, b x x = 0) : b.IsAlt := by
  have hanti : b + b.flip = 0 :=
    LinearMap.ext_on hs fun x hx ↦ LinearMap.ext_on hs fun y hy ↦ by
      have h0 := h (x + y) (add_mem hx hy)
      simp only [map_add, LinearMap.add_apply, h x hx, h y hy, zero_add, add_zero] at h0
      simpa [add_comm] using h0
  intro y
  have hy : y ∈ Submodule.span S (s : Set N) := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add y z _ _ hy hz =>
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun hanti y) z
    simp only [map_add, LinearMap.add_apply, hy, hz, zero_add, add_zero]
    simpa [add_comm] using h0
  | smul a y _ hy => simp [hy]

end IsAlt

/-- Two distinct points can be carried to any two distinct points by a permutation. -/
lemma exists_perm_apply_eq {α : Type*} {i j k l : α} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm α, σ i = k ∧ σ j = l := by
  classical
  have hτi : Equiv.swap i k i = k := Equiv.swap_apply_left i k
  have hτj : Equiv.swap i k j ≠ k := fun h ↦ hij ((Equiv.swap i k).injective (hτi.trans h.symm))
  refine ⟨(Equiv.swap i k).trans (Equiv.swap (Equiv.swap i k j) l), ?_, ?_⟩
  · rw [Equiv.trans_apply, hτi]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτj) hkl
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

section BaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

variable {Q : Type*} [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]

omit [Module R Q] [IsScalarTower R S Q] in
/-- Two `S`-multilinear maps on `N` agreeing on tuples from the image of `f` are equal. -/
lemma multilinearMap_ext {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {β₁ β₂ : MultilinearMap S (fun _ : Fin n ↦ N) Q}
    (h : ∀ v : Fin n → M, (β₁ fun i ↦ f (v i)) = β₂ fun i ↦ f (v i)) : β₁ = β₂ :=
  MultilinearMap.ext_of_span_eq_top (γ := fun _ ↦ M) (g := fun _ m ↦ f m)
    (fun _ ↦ by simpa using IsBaseChange.span_range_eq_top hf) h

/-- An `R`-multilinear map on `M` extends to an `S`-multilinear map on the base change `N`,
one slot at a time: the extension in `n + 1` slots is the `S`-linear extension of the map
sending `x : M` to the extension of `α.curryLeft x`. -/
lemma exists_multilinearMap {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (α : MultilinearMap R (fun _ : Fin n ↦ M) Q) :
    ∃ β : MultilinearMap S (fun _ : Fin n ↦ N) Q,
      ∀ v : Fin n → M, (β fun i ↦ f (v i)) = α v := by
  induction n with
  | zero =>
    refine ⟨MultilinearMap.constOfIsEmpty S _ (α 0), fun v ↦ ?_⟩
    rw [Subsingleton.elim (0 : Fin 0 → M) v]
    rfl
  | succ n ih =>
    have : IsScalarTower R S (MultilinearMap S (fun _ : Fin n ↦ N) Q) :=
      ⟨fun r s β ↦ by ext v; exact smul_assoc r s (β v)⟩
    choose F hF using fun x : M ↦ ih (α.curryLeft x)
    let F' : M →ₗ[R] MultilinearMap S (fun _ : Fin n ↦ N) Q :=
      { toFun := F
        map_add' := fun x y ↦ multilinearMap_ext hf fun v ↦ by
          simp only [hF, add_apply, MultilinearMap.curryLeft_apply]
          exact MultilinearMap.cons_add α v x y
        map_smul' := fun r x ↦ multilinearMap_ext hf fun v ↦ by
          simp only [hF, smul_apply, MultilinearMap.curryLeft_apply]
          exact MultilinearMap.cons_smul α v r x }
    refine ⟨LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) ↦ N) (hf.lift F'), fun v ↦ ?_⟩
    have h1 : LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) ↦ N) (hf.lift F')
        (fun i ↦ f (v i)) = F (v 0) (fun i ↦ f (v i.succ)) := by
      rw [LinearMap.uncurryLeft_apply, hf.lift_eq]
      rfl
    rw [h1, hF, MultilinearMap.curryLeft_apply]
    exact congrArg α (Fin.cons_self_tail v)

omit [IsScalarTower R S Q] in
/-- The multilinear extension of an alternating map vanishes on tuples whose first two
entries agree.  Read in its first two slots as a bilinear map with values in the multilinear
maps in the remaining slots, the extension vanishes on the diagonal of the image of `f`
because `α` is alternating, hence is alternating by `isAlt_of_span_eq_top`. -/
lemma extension_eq_zero_of_zero_eq_one {m : ℕ} {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) (α : M [⋀^Fin (m + 2)]→ₗ[R] Q)
    (β : MultilinearMap S (fun _ : Fin (m + 2) ↦ N) Q)
    (hβ : ∀ v : Fin (m + 2) → M, (β fun i ↦ f (v i)) = α v)
    (u : Fin (m + 2) → N) (hu : u 0 = u 1) : β u = 0 := by
  set b : N →ₗ[S] N →ₗ[S] MultilinearMap S (fun _ : Fin m ↦ N) Q :=
    (multilinearCurryLeftEquiv S (fun _ : Fin (m + 1) ↦ N) Q).toLinearMap ∘ₗ β.curryLeft
  have hb : ∀ (y z : N) (v : Fin m → N), b y z v = β (Fin.cons y (Fin.cons z v)) :=
    fun _ _ _ ↦ rfl
  have halt : b.IsAlt := by
    refine isAlt_of_span_eq_top (s := (LinearMap.range f).toAddSubmonoid)
      (by simpa [LinearMap.coe_range] using IsBaseChange.span_range_eq_top hf) ?_
    rintro _ ⟨x, rfl⟩
    refine multilinearMap_ext hf fun v ↦ ?_
    have hvec : (Fin.cons (f x) (Fin.cons (f x) fun i ↦ f (v i)) : Fin (m + 2) → N)
        = fun i ↦ f ((Fin.cons x (Fin.cons x v) : Fin (m + 2) → M) i) := by
      simp only [← Function.comp_def, Fin.comp_cons]
    rw [hb, hvec, hβ, zero_apply]
    exact α.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by simp)
  have hvec : (Fin.cons (u 0) (Fin.cons (u 1) (Fin.tail (Fin.tail u))) : Fin (m + 2) → N) = u := by
    rw [show u 1 = Fin.tail u 0 by simp [Fin.tail], Fin.cons_self_tail, Fin.cons_self_tail]
  rw [← hvec, ← hu, ← hb, halt.self_eq_zero, zero_apply]

/-- Base change for alternating maps: an alternating `R`-multilinear map on `M` extends to an
alternating `S`-multilinear map on the base change `N`.  Any two slots of the extension can
be moved into the first two by a permutation, where `extension_eq_zero_of_zero_eq_one`
applies. -/
lemma exists_alternatingMap {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (α : M [⋀^Fin n]→ₗ[R] Q) :
    ∃ β : N [⋀^Fin n]→ₗ[S] Q, ∀ v : Fin n → M, (β fun i ↦ f (v i)) = α v := by
  obtain ⟨β, hβ⟩ := exists_multilinearMap hf α.toMultilinearMap
  refine ⟨{ β with map_eq_zero_of_eq' := ?_ }, hβ⟩
  intro u i j hu hij
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    have hi := i.isLt
    have hj := j.isLt
    have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    exact ⟨n - 2, by omega⟩
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_apply_eq hij (show (0 : Fin (m + 2)) ≠ 1 by simp)
  have hi' : σ.symm 0 = i := by rw [← hσi, Equiv.symm_apply_apply]
  have hj' : σ.symm 1 = j := by rw [← hσj, Equiv.symm_apply_apply]
  have key := extension_eq_zero_of_zero_eq_one hf (α.domDomCongr σ) (β.domDomCongr σ)
    (fun v ↦ hβ fun i ↦ v (σ i)) (u ∘ σ.symm) (by simp only [Function.comp_apply, hi', hj', hu])
  rw [MultilinearMap.domDomCongr_apply] at key
  simpa [Equiv.symm_apply_apply] using key

/-- Taking exterior powers commutes with base change: a map `Φ` in degree `n` compatible with
`ιMulti` and with a base change `f` in degree one is itself a base change. -/
lemma isBaseChange_exteriorPower {n : ℕ} {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (Φ : ⋀[R]^n M →ₗ[R] ⋀[S]^n N)
    (hΦ : ∀ v : Fin n → M, Φ (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n fun i ↦ f (v i)) :
    IsBaseChange S Φ := by
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ?_
  let _ := Module.addCommMonoidToAddCommGroup S (M := Q)
  obtain ⟨β, hβ⟩ := exists_alternatingMap hf (exteriorPower.alternatingMapLinearEquiv.symm g)
  refine ⟨exteriorPower.alternatingMapLinearEquiv β, ?_, fun g' hg' ↦ ?_⟩
  · refine exteriorPower.linearMap_ext ?_
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply, hΦ,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hβ,
      exteriorPower.alternatingMapLinearEquiv_symm_apply]
  · refine LinearMap.ext_on
      (exteriorPower.ιMulti_span_of_span (R := S) (n := n) (M := N)
        (IsBaseChange.span_range_eq_top hf)) ?_
    rintro _ ⟨a, ha, rfl⟩
    choose v hv using fun i ↦ ha (Set.mem_range_self i)
    rw [show a = fun i ↦ f (v i) from funext fun i ↦ (hv i).symm,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hβ,
      exteriorPower.alternatingMapLinearEquiv_symm_apply, ← hΦ]
    exact LinearMap.congr_fun hg' _

end BaseChange
end DeRhamBaseChange


end Worker3External2


section Worker3External3

/- StacksFrontier.LinearAlgebra.ExteriorPower.Localization -/


/-!
# Exterior powers of a localized module

Let `S` be a multiplicative subset of a commutative ring `R`, let `Rₛ` be a localization of `R`
at `S`, and let `f : M →ₗ[R] M'` exhibit `M'` as the localization of the `R`-module `M` at `S`.
**Then the induced map `⋀ⁿ_R(M) → ⋀ⁿ_{Rₛ}(M')` exhibits the `Rₛ`-module `⋀ⁿ_{Rₛ}(M')` as the
localization of `⋀ⁿ_R(M)` at `S`.**

This is the exterior counterpart of `IsLocalization.isLocalizedModule_tensorMap`, which is
[Stacks, Tag 00DL], and it is stated in the same style: for an *abstract* localization `Rₛ` of
`R` and an *abstract* localization map `f`, not for the concrete `Localization S` and
`LocalizedModule.mkLinearMap`.

## Main definitions

* `IsLocalization.exteriorPowerAlt`: the `R`-alternating map
  `v ↦ f (v 0) ∧ ⋯ ∧ f (v (n-1))` with values in `⋀ⁿ_{Rₛ}(M')`.
* `IsLocalization.exteriorPowerMap`: **the canonical comparison**
  `⋀ⁿ_R(M) →ₗ[R] ⋀ⁿ_{Rₛ}(M')`, the `R`-linear map it induces.

## Main results

* `IsLocalization.isLocalizedModule_of_exteriorPower`: **any** `R`-linear map
  `⋀ⁿ_R(M) → ⋀ⁿ_{Rₛ}(M')` carrying a wedge of elements to the wedge of their images under `f`
  is a localization map.
* `IsLocalization.isLocalizedModule_exteriorPowerMap`: the canonical comparison is a
  localization map.

## Implementation notes

**The target is an exterior power over `Rₛ`, not over `R`**, so `exteriorPower.map` cannot be
used: it produces `⋀ⁿ_R(M) →ₗ[R] ⋀ⁿ_R(M')`, an exterior power over the wrong ring.  The
comparison is therefore built directly from the universal property of the exterior power through
`exteriorPower.alternatingMapLinearEquiv`, exactly as `ExteriorAlgebra.exteriorPowerBaseChangeMap`
is.

**No new mathematics.** `DeRhamBaseChange.isBaseChange_exteriorPower` already says that a
degree-`n` map compatible with `exteriorPower.ιMulti` and with a base change in degree one is
itself a base change — and it says it for an abstract target, not only for `Rₛ ⊗[R] M` — so all
that is needed is to pass through `isLocalizedModule_iff_isBaseChange` in both directions.  In
particular no flatness, finiteness or characteristic hypothesis appears.

Nothing is said here about the multiplication of the exterior algebra, nor about the graded
algebra `⋀_{Rₛ}(M')` as a whole; only the individual homogeneous pieces are compared.

## References

* [Stacks Project, Tag 00DL](https://stacks.math.columbia.edu/tag/00DL)
* [Stacks Project, Tag 0C6F](https://stacks.math.columbia.edu/tag/0C6F)
-/


noncomputable section

open scoped TensorProduct

variable {R : Type*} [CommRing R]
  (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ]
  {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module Rₛ M'] [IsScalarTower R Rₛ M']
  (f : M →ₗ[R] M') (n : ℕ)

/-- The `R`-alternating map `v ↦ f (v 0) ∧ ⋯ ∧ f (v (n-1))` with values in the `n`-th exterior
power of `M'` over `Rₛ`. -/
def IsLocalization.exteriorPowerAlt : M [⋀^Fin n]→ₗ[R] ↥(⋀[Rₛ]^n M') where
  toMultilinearMap :=
    ((exteriorPower.ιMulti Rₛ n).toMultilinearMap.restrictScalars R).compLinearMap fun _ ↦ f
  map_eq_zero_of_eq' _v _i _j hv hij :=
    (exteriorPower.ιMulti Rₛ n).map_eq_zero_of_eq _ (congrArg f hv) hij

/-- **The canonical comparison `⋀ⁿ_R(M) → ⋀ⁿ_{Rₛ}(M')`** induced by a map `f : M →ₗ[R] M'` into
an `Rₛ`-module. -/
def IsLocalization.exteriorPowerMap : ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[Rₛ]^n M') :=
  exteriorPower.alternatingMapLinearEquiv (IsLocalization.exteriorPowerAlt Rₛ f n)

/-- The canonical comparison `IsLocalization.exteriorPowerMap` sends the wedge
`v 0 ∧ ⋯ ∧ v (n-1)` to the wedge `f (v 0) ∧ ⋯ ∧ f (v (n-1))`. -/
@[simp]
theorem IsLocalization.exteriorPowerMap_ιMulti (v : Fin n → M) :
    IsLocalization.exteriorPowerMap Rₛ f n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti Rₛ n fun i ↦ f (v i) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- **The `n`-th exterior power of a localization is a localization of the `n`-th exterior
power**, for any comparison map carrying a wedge to the wedge of the images.

The hypothesis on `Φ` determines it: the wedges `exteriorPower.ιMulti R n v` span `⋀ⁿ_R(M)`. -/
theorem IsLocalization.isLocalizedModule_of_exteriorPower (S : Submonoid R)
    [IsLocalization S Rₛ] [IsLocalizedModule S f]
    (Φ : ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[Rₛ]^n M'))
    (hΦ : ∀ v : Fin n → M, Φ (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti Rₛ n fun i ↦ f (v i)) :
    IsLocalizedModule S Φ :=
  (isLocalizedModule_iff_isBaseChange S Rₛ Φ).2
    (DeRhamBaseChange.isBaseChange_exteriorPower
      ((isLocalizedModule_iff_isBaseChange S Rₛ f).1 inferInstance) Φ hΦ)

/-- **The canonical comparison is a localization map.** -/
instance IsLocalization.isLocalizedModule_exteriorPowerMap (S : Submonoid R)
    [IsLocalization S Rₛ] [IsLocalizedModule S f] :
    IsLocalizedModule S (IsLocalization.exteriorPowerMap Rₛ f n) :=
  IsLocalization.isLocalizedModule_of_exteriorPower Rₛ f n S _
    (IsLocalization.exteriorPowerMap_ιMulti Rₛ f n)

end


end Worker3External3


section Worker3External4

/- StacksFrontier.LinearAlgebra.ExteriorAlgebra.Prod -/


open scoped DirectSum
variable {R : Type*} [CommRing R]
/-- `ExteriorAlgebra.map f` sends `(range ι)^n`, that is `⋀^n`, into `(range ι)^n`. -/
theorem map_mem_extPow_aux {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (f : N₁ →ₗ[R] N₂) (n : ℕ) (x : ExteriorAlgebra R N₁)
    (hx : x ∈ (LinearMap.range (ExteriorAlgebra.ι R : N₁ →ₗ[R] _)) ^ n) :
    (ExteriorAlgebra.map f) x ∈ (LinearMap.range (ExteriorAlgebra.ι R : N₂ →ₗ[R] _)) ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, pow_zero]; exact Submodule.algebraMap_mem r
  | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
      rw [map_mul]
      obtain ⟨v, rfl⟩ := hm
      rw [ExteriorAlgebra.map_apply_ι, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

/-- Graded commutativity of the exterior algebra: for `α ∈ (range ι)^i` and `β ∈ (range ι)^j`,
`α * β = (-1)^(j*i) • (β * α)`. -/
theorem exteriorPower_mul_comm_aux {N₁ : Type*} [AddCommGroup N₁] [Module R N₁] :
    ∀ {i j : ℕ} (α : ExteriorAlgebra R N₁),
      α ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ i →
      ∀ (β : ExteriorAlgebra R N₁), β ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ j →
      α * β = ((-1 : ℤˣ) ^ (j * i)) • (β * α) := by
  have single_gen_comm : ∀ (g : ExteriorAlgebra R N₁),
      g ∈ LinearMap.range (ExteriorAlgebra.ι R) →
      ∀ {j : ℕ} (β : ExteriorAlgebra R N₁), β ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ j →
        g * β = ((-1 : ℤˣ) ^ j) • (β * g) := by
    intro g hg j β hβ
    induction hβ using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [pow_zero, one_smul, Algebra.commutes]
    | add x y i hx hy ihx ihy => rw [mul_add, add_mul, smul_add, ihx, ihy]
    | mem_mul m hm i x hx ih =>
        obtain ⟨v, rfl⟩ := hm
        obtain ⟨u, rfl⟩ := hg
        have anti : (ExteriorAlgebra.ι R) u * (ExteriorAlgebra.ι R) v
            = - ((ExteriorAlgebra.ι R) v * (ExteriorAlgebra.ι R) u) := by
          have hsq : (ExteriorAlgebra.ι R (u + v)) * (ExteriorAlgebra.ι R (u + v)) = 0 :=
            ExteriorAlgebra.ι_sq_zero _
          simp only [map_add, mul_add, add_mul, ExteriorAlgebra.ι_sq_zero] at hsq
          linear_combination (norm := noncomm_ring) hsq
        rw [← mul_assoc, anti, neg_mul, mul_assoc, ih, mul_smul_comm, ← mul_assoc, pow_succ,
          mul_smul]
        simp [Units.smul_def]
  intro i j α hα β hβ
  induction hα using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Nat.mul_zero, pow_zero, one_smul, Algebra.commutes]
  | add x y i hx hy ihx ihy => rw [add_mul, mul_add, smul_add, ihx, ihy]
  | mem_mul m hm i x hx ih =>
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, single_gen_comm m hm β hβ, smul_mul_assoc,
        smul_smul, mul_assoc, ← pow_add, Nat.mul_succ]

/-- The projection of the `ℕ × ℕ`-indexed direct sum onto the total-degree-`n` block
`⨁_{p+q=n}`, sending the components with `p + q ≠ n` to zero. -/
noncomputable def blockProj (n : ℕ)
    (X : ℕ × ℕ → Type*) [∀ pq, AddCommGroup (X pq)] [∀ pq, Module R (X pq)] :
    (⨁ (pq : ℕ × ℕ), X pq) →ₗ[R]
      (⨁ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}), X pq.1) :=
  DirectSum.toModule R _ _ (fun pq =>
    if h : pq.1 + pq.2 = n then
      DirectSum.lof R _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} => X pq.1) ⟨pq, h⟩
    else 0)

/-- Inclusion of the total-degree-`n` block back into the global ℕ×ℕ-indexed direct
sum (right inverse to `blockProj`). -/
noncomputable def blockIncl (n : ℕ)
    (X : ℕ × ℕ → Type*) [∀ pq, AddCommGroup (X pq)] [∀ pq, Module R (X pq)] :
    (⨁ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}), X pq.1) →ₗ[R]
      (⨁ (pq : ℕ × ℕ), X pq) :=
  DirectSum.toModule R _ _
    (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} =>
      (DirectSum.lof R (ℕ × ℕ) X pq.1 : X pq.1 →ₗ[R] (⨁ (pq : ℕ × ℕ), X pq)))

/-- `blockProj ∘ blockIncl = id` on the total-degree-`n` block. -/
theorem blockProj_blockIncl (n : ℕ)
    (X : ℕ × ℕ → Type*) [∀ pq, AddCommGroup (X pq)] [∀ pq, Module R (X pq)] :
    (blockProj (R := R) n X).comp (blockIncl (R := R) n X) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro pq
  apply LinearMap.ext
  intro x
  obtain ⟨⟨p, q⟩, h⟩ := pq
  simp only [LinearMap.comp_apply, blockIncl, blockProj, LinearMap.id_coe, id_eq,
    DirectSum.toModule_lof]
  simp only [h, dif_pos]


end Worker3External4


section Worker3External5

/- StacksFrontier.LinearAlgebra.ExteriorPower.Prod -/


/-!
# The exterior algebra and the exterior powers of a direct sum

For modules `M` and `N` over a commutative ring `R`, the exterior algebra `Λ(M × N)` is
isomorphic as an algebra to the Koszul-signed graded tensor product `Λ M ⊗̂ Λ N`, and in degree
`n` this gives `⋀ⁿ (M × N) ≃ ⨁_{p + q = n} ⋀ᵖ M ⊗ ⋀^q N`.

## Main definitions

* `ExteriorAlgebra.prodAlgEquiv`: the `R`-algebra isomorphism `Λ(M × N) ≅ Λ M ⊗̂ Λ N`.
* `exteriorPower.prodEquivDirectSum`: the `R`-linear isomorphism
  `⋀ⁿ (M × N) ≃ ⨁_{p + q = n} ⋀ᵖ M ⊗ ⋀^q N`.
-/



open scoped DirectSum TensorProduct

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The ℕ-graded Koszul-signed tensor product `Λ M ⊗̂ Λ N` of two exterior algebras.  Its
degree-`n` part is `⨁_{p+q=n} ⋀ᵖ M ⊗ ⋀^q N`, and multiplication carries the Koszul sign
`(-1)^{|y||x'|}`. -/
abbrev gradedTensorProd (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (N : Type*) [AddCommGroup N] [Module R N] : Type _ :=
  GradedTensorProduct R (fun p : ℕ => (⋀[R]^p M)) (fun q : ℕ => (⋀[R]^q N))

/-- The `R`-linear map `η : M × N → Λ M ⊗̂ Λ N`, `η (m, n) = ι m ⊗ 1 + 1 ⊗ ι n`. -/
noncomputable def prodEta : (M × N) →ₗ[R] gradedTensorProd R M N :=
  (GradedTensorProduct.includeLeft (R := R) _ _).toLinearMap.comp
      ((ExteriorAlgebra.ι R).comp (LinearMap.fst R M N))
    + (GradedTensorProduct.includeRight (R := R) _ _).toLinearMap.comp
      ((ExteriorAlgebra.ι R).comp (LinearMap.snd R M N))

/-- `ι v` lies in the degree-one exterior power `⋀¹ M`. -/
private theorem ι_mem_extPow_one (v : M) : ExteriorAlgebra.ι R v ∈ (⋀[R]^1 M : Submodule R _) := by
  change ExteriorAlgebra.ι R v ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ v

/-- The product of an element of `⋀ⁱ M` and an element of `⋀ʲ M` lies in `⋀ⁱ⁺ʲ M`. -/
private theorem mul_mem_extPow {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ (⋀[R]^i M : Submodule R _)) (hy : y ∈ (⋀[R]^j M : Submodule R _)) :
    x * y ∈ (⋀[R]^(i + j) M : Submodule R _) := by
  rw [show (⋀[R]^(i + j) M : Submodule R _) = (LinearMap.range (ExteriorAlgebra.ι R)) ^ (i + j)
    from rfl, pow_add]
  exact Submodule.mul_mem_mul hx hy

/-- The map `η` squares to zero: `η a * η a = 0` for every `a : M × N`. -/
theorem prodEta_sq_zero (a : M × N) :
    prodEta (R := R) a * prodEta (R := R) a = 0 := by
  obtain ⟨v, w⟩ := a
  simp only [prodEta, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  set L := (GradedTensorProduct.includeLeft (R := R)
    (fun p : ℕ => (⋀[R]^p M)) (fun q : ℕ => (⋀[R]^q N))) ((ExteriorAlgebra.ι R) v) with hL
  set Rr := (GradedTensorProduct.includeRight (R := R)
    (fun p : ℕ => (⋀[R]^p M)) (fun q : ℕ => (⋀[R]^q N))) ((ExteriorAlgebra.ι R) w) with hRr
  have hLL : L * L = 0 := by
    rw [hL, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
  have hRR : Rr * Rr = 0 := by
    rw [hRr, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
  have hcross : L * Rr + Rr * L = 0 := by
    rw [hL, hRr, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    have e1 : (ExteriorAlgebra.ι R v)
        = ((⟨ExteriorAlgebra.ι R v, ι_mem_extPow_one v⟩ : (⋀[R]^1 M)) : ExteriorAlgebra R M) := rfl
    have e2 : (ExteriorAlgebra.ι R w)
        = ((⟨ExteriorAlgebra.ι R w, ι_mem_extPow_one w⟩ : (⋀[R]^1 N)) : ExteriorAlgebra R N) := rfl
    rw [e1, e2, GradedTensorProduct.tmul_one_mul_one_tmul,
      GradedTensorProduct.tmul_coe_mul_coe_tmul]
    simp
  have expand : (L + Rr) * (L + Rr) = (L * L) + (L * Rr + Rr * L) + Rr * Rr := by
    noncomm_ring
  rw [expand, hLL, hRR, hcross]
  simp

/-- The forward `R`-algebra hom `Λ(M × N) → Λ M ⊗̂ Λ N` determined by
`ι (m, n) ↦ ι m ⊗ 1 + 1 ⊗ ι n`. -/
noncomputable def prodToGradedTensorProd :
    ExteriorAlgebra R (M × N) →ₐ[R] gradedTensorProd R M N :=
  ExteriorAlgebra.lift R ⟨prodEta, prodEta_sq_zero⟩

/-- Graded commutation of the two functorial embeddings `Λ M → Λ(M × N)` and `Λ N → Λ(M × N)`:
for `a ∈ ⋀ⁱ M` and `b ∈ ⋀ʲ N`, `(Λ inl) a * (Λ inr) b = (-1)^{ji} * (Λ inr) b * (Λ inl) a`. -/
theorem map_inl_mul_map_inr_comm :
    ∀ ⦃i j : ℕ⦄ (a : (⋀[R]^i M)) (b : (⋀[R]^j N)),
      (ExteriorAlgebra.map (LinearMap.inl R M N)) (a : ExteriorAlgebra R M) *
          (ExteriorAlgebra.map (LinearMap.inr R M N)) (b : ExteriorAlgebra R N)
        = ((-1 : ℤˣ) ^ (j * i)) •
            ((ExteriorAlgebra.map (LinearMap.inr R M N)) (b : ExteriorAlgebra R N) *
              (ExteriorAlgebra.map (LinearMap.inl R M N)) (a : ExteriorAlgebra R M)) := by
  intro i j a b
  exact exteriorPower_mul_comm_aux _
    (map_mem_extPow_aux (R := R) (N₂ := M × N) (LinearMap.inl R M N) i _ a.2) _
    (map_mem_extPow_aux (R := R) (N₂ := M × N) (LinearMap.inr R M N) j _ b.2)

/-- The backward `R`-algebra hom `Λ M ⊗̂ Λ N → Λ(M × N)`,
`x ⊗ y ↦ (Λ inl) x * (Λ inr) y`. -/
noncomputable def gradedTensorProdToProd :
    gradedTensorProd R M N →ₐ[R] ExteriorAlgebra R (M × N) :=
  GradedTensorProduct.lift _ _
    (ExteriorAlgebra.map (LinearMap.inl R M N)) (ExteriorAlgebra.map (LinearMap.inr R M N))
    map_inl_mul_map_inr_comm

/-- `gradedTensorProdToProd` is a left inverse of `prodToGradedTensorProd`. -/
theorem gradedTensorProdToProd_comp_prodToGradedTensorProd :
    (gradedTensorProdToProd (R := R) (M := M) (N := N)).comp prodToGradedTensorProd
      = AlgHom.id R _ := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v, w⟩ := x
  simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.id_apply]
  rw [prodToGradedTensorProd, ExteriorAlgebra.lift_ι_apply]
  simp only [prodEta, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  rw [map_add, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
    gradedTensorProdToProd, GradedTensorProduct.lift_tmul, GradedTensorProduct.lift_tmul]
  simp only [map_one, mul_one, one_mul]
  rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ← map_add]
  simp

/-- `gradedTensorProdToProd` is a right inverse of `prodToGradedTensorProd`. -/
theorem prodToGradedTensorProd_comp_gradedTensorProdToProd :
    (prodToGradedTensorProd (R := R) (M := M) (N := N)).comp gradedTensorProdToProd
      = AlgHom.id R _ := by
  apply GradedTensorProduct.algHom_ext
  · apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.id_apply]
    rw [GradedTensorProduct.includeLeft_apply, gradedTensorProdToProd,
      GradedTensorProduct.lift_tmul]
    simp only [map_one, mul_one]
    rw [ExteriorAlgebra.map_apply_ι, prodToGradedTensorProd, ExteriorAlgebra.lift_ι_apply]
    simp only [prodEta, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.inl_apply, map_zero]
    rw [GradedTensorProduct.includeLeft_apply]
    simp
  · apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro w
    simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.id_apply]
    rw [GradedTensorProduct.includeRight_apply, gradedTensorProdToProd,
      GradedTensorProduct.lift_tmul]
    simp only [map_one, one_mul]
    rw [ExteriorAlgebra.map_apply_ι, prodToGradedTensorProd, ExteriorAlgebra.lift_ι_apply]
    simp only [prodEta, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.inr_apply, map_zero]
    rw [GradedTensorProduct.includeRight_apply]
    simp

/-- **The exterior algebra of a direct sum.** The canonical `R`-algebra isomorphism
`Λ(M × N) ≅ Λ M ⊗̂ Λ N` onto the Koszul-signed graded tensor product. -/
noncomputable def prodAlgEquiv :
    ExteriorAlgebra R (M × N) ≃ₐ[R] gradedTensorProd R M N :=
  AlgEquiv.ofAlgHom prodToGradedTensorProd gradedTensorProdToProd
    prodToGradedTensorProd_comp_gradedTensorProdToProd
    gradedTensorProdToProd_comp_prodToGradedTensorProd

/-- `prodAlgEquiv.symm` carries a pure tensor to the product of the two embedded factors. -/
theorem prodAlgEquiv_symm_tmul (x : ExteriorAlgebra R M) (y : ExteriorAlgebra R N) :
    (prodAlgEquiv (R := R) (M := M) (N := N)).symm
        (GradedTensorProduct.tmul R x y : gradedTensorProd R M N)
      = (ExteriorAlgebra.map (LinearMap.inl R M N)) x
          * (ExteriorAlgebra.map (LinearMap.inr R M N)) y := by
  change gradedTensorProdToProd (GradedTensorProduct.tmul R x y : gradedTensorProd R M N) = _
  rw [gradedTensorProdToProd]
  exact GradedTensorProduct.lift_tmul _ _ _ _ _ _ _

end ExteriorAlgebra

namespace exteriorPower

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The `R`-linear isomorphism `Λ M ⊗̂ Λ N ≃ ⨁_{(p,q) : ℕ × ℕ} ⋀ᵖ M ⊗ ⋀^q N` induced by the
grading decompositions of the two exterior algebras. -/
noncomputable def gradedTensorProdDecomposition :
    ExteriorAlgebra.gradedTensorProd R M N ≃ₗ[R]
      (⨁ (pq : ℕ × ℕ), TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) :=
  (GradedTensorProduct.of R (fun p : ℕ => (⋀[R]^p M)) (fun q : ℕ => (⋀[R]^q N))).symm ≪≫ₗ
    (TensorProduct.congr
        (DirectSum.decomposeLinearEquiv (fun p : ℕ => (⋀[R]^p M)))
        (DirectSum.decomposeLinearEquiv (fun q : ℕ => (⋀[R]^q N))) ≪≫ₗ
      TensorProduct.directSum R R (fun p : ℕ => (⋀[R]^p M)) (fun q : ℕ => (⋀[R]^q N)))

/-- `gradedTensorProdDecomposition` sends the pure tensor `↑a ⊗ ↑b`, for `a ∈ ⋀ᵖ M` and
`b ∈ ⋀^q N`, to the single component `lof (p, q) (a ⊗ b)`. -/
theorem gradedTensorProdDecomposition_tmul (p q : ℕ) (a : (⋀[R]^p M)) (b : (⋀[R]^q N)) :
    gradedTensorProdDecomposition
        (GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N)
          : ExteriorAlgebra.gradedTensorProd R M N)
      = DirectSum.lof R (ℕ × ℕ)
          (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) (p, q) (a ⊗ₜ[R] b) := by
  rw [gradedTensorProdDecomposition, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [show (GradedTensorProduct.of R (fun p : ℕ => (⋀[R]^p M))
        (fun q : ℕ => (⋀[R]^q N))).symm
      (GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N))
      = (a : ExteriorAlgebra R M) ⊗ₜ[R] (b : ExteriorAlgebra R N) from rfl]
  rw [TensorProduct.congr_tmul, DirectSum.decomposeLinearEquiv_apply_coe,
    DirectSum.decomposeLinearEquiv_apply_coe, TensorProduct.directSum_lof_tmul_lof]

/-- The `R`-linear isomorphism `Λ(M × N) ≃ ⨁_{(p,q) : ℕ × ℕ} ⋀ᵖ M ⊗ ⋀^q N`, the composite of
`ExteriorAlgebra.prodAlgEquiv` with `gradedTensorProdDecomposition`. -/
noncomputable def prodDecomposition :
    ExteriorAlgebra R (M × N) ≃ₗ[R]
      (⨁ (pq : ℕ × ℕ), TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) :=
  (ExteriorAlgebra.prodAlgEquiv (R := R) (M := M) (N := N)).toLinearEquiv ≪≫ₗ
    gradedTensorProdDecomposition

/-- The degree-`n` extraction map `⋀ⁿ (M × N) →ₗ ⨁_{p+q=n} ⋀ᵖ M ⊗ ⋀^q N`: include `⋀ⁿ (M × N)`
into `Λ(M × N)`, apply `prodDecomposition`, and project onto the `{p + q = n}` block. -/
noncomputable def prodToDirectSum (n : ℕ) :
    (⋀[R]^n (M × N)) →ₗ[R] DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) :=
  (blockProj n (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))).comp
    (prodDecomposition.toLinearMap.comp (Submodule.subtype (⋀[R]^n (M × N))))

/-- For `p + q = n`, `a ∈ ⋀ᵖ M` and `b ∈ ⋀^q N`, the preimage under `prodDecomposition` of the
block generator `lof ⟨(p, q), h⟩ (a ⊗ b)` is the product `(Λ inl) ↑a * (Λ inr) ↑b` of the two
embedded factors. -/
theorem prodDecomposition_symm_lof_tmul (n p q : ℕ) (h : p + q = n)
    (a : (⋀[R]^p M)) (b : (⋀[R]^q N)) :
    prodDecomposition.symm (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))
        (DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N))
          ⟨(p, q), h⟩ (a ⊗ₜ[R] b)))
      = (ExteriorAlgebra.map (LinearMap.inl R M N)) (a : ExteriorAlgebra R M)
          * (ExteriorAlgebra.map (LinearMap.inr R M N)) (b : ExteriorAlgebra R N) := by
  have hPhi : (gradedTensorProdDecomposition (R := R) (M := M) (N := N)).symm
      (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))
        (DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N))
          ⟨(p, q), h⟩ (a ⊗ₜ[R] b)))
      = (GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N)
          : ExteriorAlgebra.gradedTensorProd R M N) := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [blockIncl, DirectSum.toModule_lof]
    rw [gradedTensorProdDecomposition_tmul]
  rw [prodDecomposition, LinearEquiv.trans_symm, LinearEquiv.trans_apply, hPhi,
    ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.coe_toLinearEquiv]
  exact ExteriorAlgebra.prodAlgEquiv_symm_tmul _ _

/-- For `p + q = n`, `a ∈ ⋀ᵖ M` and `b ∈ ⋀^q N`, the preimage under `prodDecomposition` of the
block generator `lof ⟨(p, q), h⟩ (a ⊗ b)` lies in `⋀ⁿ (M × N)`. -/
theorem prodDecomposition_symm_lof_tmul_mem (n p q : ℕ) (h : p + q = n)
    (a : (⋀[R]^p M)) (b : (⋀[R]^q N)) :
    prodDecomposition.symm (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))
        (DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N))
          ⟨(p, q), h⟩ (a ⊗ₜ[R] b)))
      ∈ (⋀[R]^n (M × N)) := by
  rw [prodDecomposition_symm_lof_tmul]
  subst h
  exact ExteriorAlgebra.mul_mem_extPow
    (map_mem_extPow_aux (R := R) (N₂ := M × N) (LinearMap.inl R M N) p _ a.2)
    (map_mem_extPow_aux (R := R) (N₂ := M × N) (LinearMap.inr R M N) q _ b.2)

/-- The preimage under `prodDecomposition` of a single block generator lies in `⋀ⁿ (M × N)`. -/
theorem prodDecomposition_symm_blockIncl_mem (n : ℕ)
    (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (t : TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) :
    prodDecomposition.symm (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))
        (DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
          (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) pq t))
      ∈ (⋀[R]^n (M × N)) := by
  obtain ⟨⟨p, q⟩, h⟩ := pq
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ hx hy
  | tmul a b => exact prodDecomposition_symm_lof_tmul_mem n p q h a b

/-- `prodToDirectSum` maps the preimage of a block element (when in `⋀ⁿ (M × N)`) back to it. -/
private theorem prodToDirectSum_symm_blockIncl (n : ℕ)
    (y : DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)))
    (hy : prodDecomposition.symm (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) y) ∈ (⋀[R]^n (M × N))) :
    prodToDirectSum (R := R) (M := M) (N := N) n
      ⟨prodDecomposition.symm (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) y), hy⟩ = y := by
  rw [prodToDirectSum]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact congrFun (congrArg (fun (f : _ →ₗ[R] _) ↦ (f : _ → _))
    (blockProj_blockIncl (R := R) n
      (fun pq ↦ TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)))) y

/-- The degree-`n` extraction map `prodToDirectSum` is surjective. -/
theorem prodToDirectSum_surjective (n : ℕ) :
    Function.Surjective (prodToDirectSum (R := R) (M := M) (N := N) n) := by
  intro y
  have hmem : ∀ z : DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)),
      prodDecomposition.symm (blockIncl (R := R) n
          (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) z)
        ∈ (⋀[R]^n (M × N)) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of pq t => exact prodDecomposition_symm_blockIncl_mem n pq t
    | add x w hx hw => rw [map_add, map_add]; exact Submodule.add_mem _ hx hw
  exact ⟨_, prodToDirectSum_symm_blockIncl n y (hmem y)⟩

/-- The bidegree-`k` span inside `Λ M ⊗̂ Λ N`: the submodule generated by the pure tensors
`↑a ⊗ ↑b` with `a ∈ ⋀ᵖ M`, `b ∈ ⋀^q N` and `p + q = k`. -/
noncomputable def bidegSpanProd (k : ℕ) :
    Submodule R (ExteriorAlgebra.gradedTensorProd R M N) :=
  Submodule.span R
    {z | ∃ (p q : ℕ) (_ : p + q = k) (a : ⋀[R]^p M) (b : ⋀[R]^q N),
      z = GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N)}

/-- The bidegree-`k` span is the span of the pure tensors `↑a ⊗ ↑b` with `a ∈ ⋀ᵖ M`, `b ∈ ⋀^q N`
and `p + q = k`. -/
theorem bidegSpanProd_eq (k : ℕ) :
    bidegSpanProd (R := R) (M := M) (N := N) k = Submodule.span R
      {z | ∃ (p q : ℕ) (_ : p + q = k) (a : ⋀[R]^p M) (b : ⋀[R]^q N),
        z = GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N)} :=
  rfl

/-- A pure tensor `↑a ⊗ ↑b` with `a ∈ ⋀ᵖ M` and `b ∈ ⋀^q N` lies in the bidegree-`(p + q)`
span. -/
theorem tmul_mem_bidegSpanProd {p q : ℕ} (a : ⋀[R]^p M) (b : ⋀[R]^q N) :
    (GradedTensorProduct.tmul R (a : ExteriorAlgebra R M) (b : ExteriorAlgebra R N)
      : ExteriorAlgebra.gradedTensorProd R M N) ∈ bidegSpanProd (p + q) :=
  Submodule.subset_span ⟨p, q, rfl, a, b, rfl⟩

/-- `gradedTensorProdDecomposition` sends the bidegree-`k` span into the total-degree-`k` block,
i.e. into the range of `blockIncl`. -/
theorem gradedTensorProdDecomposition_bidegSpanProd_le (k : ℕ) :
    Submodule.map (gradedTensorProdDecomposition (R := R) (M := M) (N := N)).toLinearMap
        (bidegSpanProd k)
      ≤ LinearMap.range (blockIncl (R := R) k
          (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))) := by
  rw [bidegSpanProd_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨z, ⟨p, q, h, a, b, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, LinearEquiv.coe_toLinearMap, gradedTensorProdDecomposition_tmul]
  refine ⟨DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = k}
      (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) ⟨(p, q), h⟩ (a ⊗ₜ[R] b), ?_⟩
  simp only [blockIncl, DirectSum.toModule_lof]

/-- `1` lies in the bidegree-`0` span. -/
theorem one_mem_bidegSpanProd :
    (1 : ExteriorAlgebra.gradedTensorProd R M N) ∈ bidegSpanProd (R := R) (M := M) (N := N) 0 := by
  have h := tmul_mem_bidegSpanProd (p := 0) (q := 0) (1 : ⋀[R]^0 M) (1 : ⋀[R]^0 N)
  have e1 : ((1 : ⋀[R]^0 M) : ExteriorAlgebra R M) = 1 := rfl
  have e2 : ((1 : ⋀[R]^0 N) : ExteriorAlgebra R N) = 1 := rfl
  rwa [e1, e2] at h

/-- The bidegree spans are closed under the multiplication of the graded tensor product:
`bidegSpanProd p * bidegSpanProd q ≤ bidegSpanProd (p + q)`. -/
theorem bidegSpanProd_mul_le (p q : ℕ) :
    (bidegSpanProd (R := R) (M := M) (N := N) p) * bidegSpanProd q
      ≤ bidegSpanProd (p + q) := by
  apply Submodule.mul_le.mpr
  rw [bidegSpanProd_eq p, bidegSpanProd_eq q]
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
      induction hv using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨i, j, rfl, a, b, rfl⟩ := hu
          obtain ⟨i', j', rfl, a', b', rfl⟩ := hv
          rw [GradedTensorProduct.tmul_coe_mul_coe_tmul]
          have hmem := tmul_mem_bidegSpanProd
            (⟨(a : ExteriorAlgebra R M) * (a' : ExteriorAlgebra R M),
              ExteriorAlgebra.mul_mem_extPow a.2 a'.2⟩ : ⋀[R]^(i + i') M)
            (⟨(b : ExteriorAlgebra R N) * (b' : ExteriorAlgebra R N),
              ExteriorAlgebra.mul_mem_extPow b.2 b'.2⟩ : ⋀[R]^(j + j') N)
          rw [show (i + i') + (j + j') = (i + j) + (i' + j') by lia] at hmem
          exact Submodule.smul_mem _ _ hmem
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

/-- `ExteriorAlgebra.prodEta` lands in the bidegree-`1` span. -/
theorem prodEta_mem_bidegSpanProd (vw : M × N) :
    ExteriorAlgebra.prodEta (R := R) vw ∈ bidegSpanProd (R := R) (M := M) (N := N) 1 := by
  obtain ⟨v, w⟩ := vw
  simp only [ExteriorAlgebra.prodEta, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  apply Submodule.add_mem
  · have h := tmul_mem_bidegSpanProd (p := 1) (q := 0)
      (⟨ExteriorAlgebra.ι R v, ExteriorAlgebra.ι_mem_extPow_one v⟩ : ⋀[R]^1 M) (1 : ⋀[R]^0 N)
    have e2 : ((1 : ⋀[R]^0 N) : ExteriorAlgebra R N) = 1 := rfl
    rwa [e2] at h
  · have h := tmul_mem_bidegSpanProd (p := 0) (q := 1)
      (1 : ⋀[R]^0 M) (⟨ExteriorAlgebra.ι R w, ExteriorAlgebra.ι_mem_extPow_one w⟩ : ⋀[R]^1 N)
    have e1 : ((1 : ⋀[R]^0 M) : ExteriorAlgebra R M) = 1 := rfl
    rwa [e1] at h

/-- The forward algebra hom `ExteriorAlgebra.prodToGradedTensorProd` carries `⋀^k (M × N)` into
the bidegree-`k` span. -/
theorem prodToGradedTensorProd_mem_bidegSpanProd :
    ∀ {k : ℕ} (x : ExteriorAlgebra R (M × N)),
      x ∈ (LinearMap.range (ExteriorAlgebra.ι R)) ^ k →
        ExteriorAlgebra.prodToGradedTensorProd x ∈ bidegSpanProd (R := R) (M := M) (N := N) k := by
  intro k x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ one_mem_bidegSpanProd
  | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
      obtain ⟨vw, rfl⟩ := hm
      rw [map_mul]
      have hηmem : ExteriorAlgebra.prodToGradedTensorProd (R := R) (M := M) (N := N)
          (ExteriorAlgebra.ι R vw) ∈ bidegSpanProd 1 := by
        rw [ExteriorAlgebra.prodToGradedTensorProd, ExteriorAlgebra.lift_ι_apply]
        exact prodEta_mem_bidegSpanProd vw
      have hle := bidegSpanProd_mul_le (R := R) (M := M) (N := N) 1 i
        (Submodule.mul_mem_mul hηmem ih)
      rwa [Nat.add_comm] at hle

/-- The degree-`n` extraction map `prodToDirectSum` is injective. -/
theorem prodToDirectSum_injective (n : ℕ) :
    Function.Injective (prodToDirectSum (R := R) (M := M) (N := N) n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [prodToDirectSum] at hx
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at hx
  have hsupp : prodDecomposition (x : ExteriorAlgebra R (M × N))
      ∈ LinearMap.range (blockIncl (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))) := by
    have halg : ExteriorAlgebra.prodToGradedTensorProd (x : ExteriorAlgebra R (M × N))
        ∈ bidegSpanProd (R := R) (M := M) (N := N) n :=
      prodToGradedTensorProd_mem_bidegSpanProd _ x.2
    have hmap : prodDecomposition (x : ExteriorAlgebra R (M × N))
        = gradedTensorProdDecomposition
            (ExteriorAlgebra.prodToGradedTensorProd (x : ExteriorAlgebra R (M × N))) := by
      rw [prodDecomposition, LinearEquiv.trans_apply]
      rfl
    rw [hmap]
    exact gradedTensorProdDecomposition_bidegSpanProd_le n ⟨_, halg, rfl⟩
  obtain ⟨w, hw⟩ := hsupp
  have hwzero : w = 0 := by
    have hxx : (blockProj (R := R) n
        (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)))
        (prodDecomposition (x : ExteriorAlgebra R (M × N))) = 0 := hx
    rw [← hw] at hxx
    have hid := LinearMap.congr_fun (blockProj_blockIncl (R := R) n
      (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N))) w
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq] at hid
    rwa [hid] at hxx
  rw [hwzero, map_zero] at hw
  have hxval : (x : ExteriorAlgebra R (M × N)) = 0 := by
    apply prodDecomposition.injective
    rw [map_zero, ← hw]
  exact Subtype.ext hxval

/-- **The exterior power of a direct sum.** For modules `M` and `N` over a commutative ring `R`,
the `R`-linear isomorphism `⋀ⁿ (M × N) ≃ ⨁_{p + q = n} ⋀ᵖ M ⊗ ⋀^q N`, the degree-`n` part of the
algebra isomorphism `Λ(M × N) ≅ Λ M ⊗̂ Λ N`. -/
noncomputable def prodEquivDirectSum (n : ℕ) :
    (⋀[R]^n (M × N)) ≃ₗ[R] DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) :=
  LinearEquiv.ofBijective (prodToDirectSum n)
    ⟨prodToDirectSum_injective n, prodToDirectSum_surjective n⟩

/-- `prodEquivDirectSum` is given by `prodToDirectSum`. -/
theorem prodEquivDirectSum_apply (n : ℕ) (x : ⋀[R]^n (M × N)) :
    prodEquivDirectSum (N := N) n x = prodToDirectSum n x :=
  rfl

/-- The inverse of `prodEquivDirectSum` sends the block generator `lof ⟨(p, q), h⟩ (a ⊗ b)` to the
product of the two embedded factors `(Λ inl) ↑a * (Λ inr) ↑b`. -/
theorem prodEquivDirectSum_symm_lof_tmul_coe (n p q : ℕ) (h : p + q = n)
    (a : (⋀[R]^p M)) (b : (⋀[R]^q N)) :
    (((prodEquivDirectSum (R := R) (M := M) (N := N) n).symm
          (DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
            (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N))
            ⟨(p, q), h⟩ (a ⊗ₜ[R] b)) : ⋀[R]^n (M × N)) : ExteriorAlgebra R (M × N))
      = (ExteriorAlgebra.map (LinearMap.inl R M N)) (a : ExteriorAlgebra R M)
          * (ExteriorAlgebra.map (LinearMap.inr R M N)) (b : ExteriorAlgebra R N) := by
  set y := DirectSum.lof R {pq : ℕ × ℕ // pq.1 + pq.2 = n}
    (fun pq => TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 N)) ⟨(p, q), h⟩ (a ⊗ₜ[R] b) with hy
  have hmem := prodDecomposition_symm_lof_tmul_mem (R := R) n p q h a b
  rw [← hy] at hmem
  have hsymm : ((prodEquivDirectSum (R := R) (M := M) (N := N) n).symm y)
      = ⟨prodDecomposition.symm (blockIncl (R := R) n
          (fun pq => TensorProduct R (⋀[R]^pq.1 M) (⋀[R]^pq.2 N)) y), hmem⟩ := by
    apply (prodEquivDirectSum (R := R) (M := M) (N := N) n).injective
    rw [LinearEquiv.apply_symm_apply, prodEquivDirectSum_apply,
      prodToDirectSum_symm_blockIncl n y hmem]
  rw [hsymm]
  exact prodDecomposition_symm_lof_tmul n p q h a b

end exteriorPower


end Worker3External5


section Worker3External6

/- StacksFrontier.LinearAlgebra.ExteriorPower.VanishingOfSpan -/


/-!
# Exterior powers of a module spanned by few elements

If a module `M` over a commutative ring is spanned by `r` elements, then `⋀^n M = 0` for `n > r`:
an `n`-fold wedge of combinations of `r` generators expands into wedges of `n` generators, each of
which repeats a generator.
-/

section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **`⋀^n M = 0` for `n` larger than the number of generators of `M`.** -/
theorem subsingleton_of_span_eq_top {r : ℕ} (g : Fin r → M)
    (hg : Submodule.span R (Set.range g) = ⊤) {n : ℕ} (hrn : r < n) :
    Subsingleton (⋀[R]^n M) := by
  classical
  have key : ∀ v : Fin n → M, ιMulti R n v = 0 := by
    intro v
    choose c hc using fun i ↦
      (Submodule.mem_span_range_iff_exists_fun R).1 (hg ▸ Submodule.mem_top : v i ∈ _)
    obtain rfl : v = fun i ↦ ∑ j, c i j • g j := funext fun i ↦ (hc i).symm
    change (ιMulti R n).toMultilinearMap (fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin r)),
      c i j • g j) = 0
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt σ (by simpa using hrn)
    change _ • (ιMulti R n) (fun k ↦ g (σ k)) = 0
    rw [(ιMulti R n).map_eq_zero_of_eq _ (by simp [hij]) hne, smul_zero]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hmem : x ∈ (⊤ : Submodule R (⋀[R]^n M)) := Submodule.mem_top
  rw [← ιMulti_span R n M] at hmem
  refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
    (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, add_zero]) (fun a _ _ h ↦ by rw [h, smul_zero]) hmem
  rintro _ ⟨v, rfl⟩
  exact key v

end exteriorPower

end


end Worker3External6


section Worker3External7

/- StacksFrontier.LinearAlgebra.ExteriorPower.ProdInvertible -/


/-!
# Exterior powers of a product with an invertible module

Let `R` be a commutative ring, `M` an `R`-module and `L` an invertible `R`-module. Since `L` is
locally free of rank one, `⋀ʲ L = 0` for `j ≥ 2`, and the decomposition
`⋀ⁿ (M × L) ≃ ⨁_{p + q = n} ⋀ᵖ M ⊗ ⋀^q L` has only two nonzero summands:

`⋀ᵏ⁺¹ (M × L) ≃ ⋀ᵏ⁺¹ M × (⋀ᵏ M ⊗ L)`.

For `L = R` this reads `⋀ᵏ⁺¹ (M × R) ≃ ⋀ᵏ⁺¹ M × ⋀ᵏ M`; in degree zero `⋀⁰ (M × L) ≃ R` is
`exteriorPower.zeroEquiv`.

## Main definitions

* `DirectSum.linearEquivProdOfSubsingleton`: a direct sum all of whose summands but two are
  zero is the product of those two.
* `exteriorPower.prodEquivOfInvertible`: `⋀ᵏ⁺¹ (M × L) ≃ ⋀ᵏ⁺¹ M × (⋀ᵏ M ⊗ L)` for an
  invertible module `L`.
* `exteriorPower.prodRingEquiv`: `⋀ᵏ⁺¹ (M × R) ≃ ⋀ᵏ⁺¹ M × ⋀ᵏ M`.

## Main results

* `exteriorPower.subsingleton_of_invertible`: `⋀ʲ⁺² L = 0` for an invertible module `L`.

## Implementation notes

The vanishing of `⋀ʲ⁺² L` is checked at the maximal ideals: the exterior powers commute with
localization (`IsLocalization.isLocalizedModule_exteriorPowerMap`), and over a local ring an
invertible module is free of rank one, hence spanned by one element.
-/

section

open scoped DirectSum TensorProduct

namespace DirectSum

variable {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] (F : ι → Type*)
  [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)]

/-- A direct sum of modules all of whose summands other than `F i₀` and `F i₁` are zero is
the product `F i₀ × F i₁`, through the two projections. -/
noncomputable def linearEquivProdOfSubsingleton (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (h : ∀ i, i ≠ i₀ → i ≠ i₁ → Subsingleton (F i)) :
    (⨁ i, F i) ≃ₗ[R] F i₀ × F i₁ :=
  LinearEquiv.ofLinearMap ((component R ι F i₀).prod (component R ι F i₁))
    ((lof R ι F i₀).coprod (lof R ι F i₁))
    (by
      refine LinearMap.ext fun p => ?_
      obtain ⟨x, y⟩ := p
      refine Prod.ext ?_ ?_
      · change component R ι F i₀ (lof R ι F i₀ x + lof R ι F i₁ y) = x
        rw [map_add, component.lof_self, component.of, dif_neg hne.symm, add_zero]
      · change component R ι F i₁ (lof R ι F i₀ x + lof R ι F i₁ y) = y
        rw [map_add, component.lof_self, component.of, dif_neg hne, zero_add])
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      change lof R ι F i₀ (component R ι F i₀ (lof R ι F i x)) +
          lof R ι F i₁ (component R ι F i₁ (lof R ι F i x)) = lof R ι F i x
      rcases eq_or_ne i i₀ with rfl | h0
      · rw [component.lof_self, component.of, dif_neg hne, map_zero, add_zero]
      · rcases eq_or_ne i i₁ with rfl | h1
        · rw [component.lof_self, component.of, dif_neg h0, map_zero, zero_add]
        · have := h i h0 h1
          simp only [Subsingleton.elim x 0, map_zero, add_zero])

end DirectSum

namespace exteriorPower

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A module isomorphic to the ring is spanned by one element. -/
private theorem span_range_symm_one_eq_top {A X : Type*} [CommSemiring A] [AddCommMonoid X]
    [Module A X] (e : X ≃ₗ[A] A) :
    Submodule.span A (Set.range fun _ : Fin 1 => e.symm 1) = ⊤ := by
  rw [Set.range_const, Submodule.eq_top_iff']
  intro x
  rw [Submodule.mem_span_singleton]
  refine ⟨e x, ?_⟩
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- **The exterior powers of degree at least two of an invertible module vanish.** -/
theorem subsingleton_of_invertible (L : Type*) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] (j : ℕ) : Subsingleton (⋀[R]^(j + 2) L) := by
  refine Module.subsingleton_of_localization_maximal
    (Mₚ := fun P _ => ⋀[Localization.AtPrime P]^(j + 2) (LocalizedModule P.primeCompl L))
    (f := fun P _ => IsLocalization.exteriorPowerMap (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl L) (j + 2)) (fun P _ => ?_)
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl L))
  exact subsingleton_of_span_eq_top (fun _ : Fin 1 => e.symm 1)
    (span_range_symm_one_eq_top e) (by omega)

variable {L : Type*} [AddCommGroup L] [Module R L]

/-- In `⋀ᵏ⁺¹ (M × L) ≃ ⨁_{p + q = k + 1} ⋀ᵖ M ⊗ ⋀^q L` every summand other than those of
bidegrees `(k + 1, 0)` and `(k, 1)` vanishes, `L` being invertible. -/
theorem subsingleton_prodSummand [Module.Invertible R L] (k : ℕ)
    (i : {pq : ℕ × ℕ // pq.1 + pq.2 = k + 1})
    (h0 : i ≠ ⟨(k + 1, 0), rfl⟩) (h1 : i ≠ ⟨(k, 1), rfl⟩) :
    Subsingleton (TensorProduct R (⋀[R]^i.1.1 M) (⋀[R]^i.1.2 L)) := by
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  have hpq' : p + q = k + 1 := hpq
  by_cases hq0 : q = 0
  · subst hq0
    obtain rfl : p = k + 1 := by omega
    exact (h0 rfl).elim
  by_cases hq1 : q = 1
  · subst hq1
    obtain rfl : p = k := by omega
    exact (h1 rfl).elim
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
  have := subsingleton_of_invertible (R := R) L j
  exact (inferInstance : Subsingleton (⋀[R]^p M ⊗[R] ⋀[R]^(j + 2) L))

/-- The bidegrees `(k + 1, 0)` and `(k, 1)` are distinct. -/
theorem prodSummand_ne (k : ℕ) :
    (⟨(k + 1, 0), rfl⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = k + 1}) ≠ ⟨(k, 1), rfl⟩ := by
  intro h
  have h2 := congrArg (fun x : {pq : ℕ × ℕ // pq.1 + pq.2 = k + 1} => x.1.2) h
  exact absurd h2 Nat.zero_ne_one

/-- **The exterior powers of a product with an invertible module.** For an invertible
`R`-module `L`, `⋀ᵏ⁺¹ (M × L) ≃ ⋀ᵏ⁺¹ M × (⋀ᵏ M ⊗ L)`: the summands of bidegrees `(k + 1, 0)`
and `(k, 1)` of `exteriorPower.prodEquivDirectSum`, with `⋀⁰ L ≃ R` and `⋀¹ L ≃ L`. -/
noncomputable def prodEquivOfInvertible [Module.Invertible R L] (k : ℕ) :
    ⋀[R]^(k + 1) (M × L) ≃ₗ[R] ⋀[R]^(k + 1) M × (⋀[R]^k M ⊗[R] L) :=
  prodEquivDirectSum (R := R) (M := M) (N := L) (k + 1) ≪≫ₗ
    DirectSum.linearEquivProdOfSubsingleton (R := R)
      (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k + 1} =>
        TensorProduct R (⋀[R]^pq.1.1 M) (⋀[R]^pq.1.2 L))
      ⟨(k + 1, 0), rfl⟩ ⟨(k, 1), rfl⟩ (prodSummand_ne k)
      (fun i h0 h1 => subsingleton_prodSummand (M := M) (L := L) k i h0 h1) ≪≫ₗ
    LinearEquiv.prodCongr
      (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^(k + 1) M)) (zeroEquiv R L) ≪≫ₗ
        TensorProduct.rid R (⋀[R]^(k + 1) M))
      (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^k M)) (oneEquiv R L))

variable (R M) in
/-- **The exterior powers of `M × R`.** `⋀ᵏ⁺¹ (M × R) ≃ ⋀ᵏ⁺¹ M × ⋀ᵏ M`. -/
noncomputable def prodRingEquiv (k : ℕ) :
    ⋀[R]^(k + 1) (M × R) ≃ₗ[R] ⋀[R]^(k + 1) M × ⋀[R]^k M :=
  prodEquivOfInvertible (R := R) (M := M) (L := R) k ≪≫ₗ
    LinearEquiv.prodCongr (LinearEquiv.refl R (⋀[R]^(k + 1) M)) (TensorProduct.rid R (⋀[R]^k M))

end exteriorPower

end


end Worker3External7


section Worker3External8

/- StacksFrontier.Examples.Algebra.RankOneSumNotLocallyFree.EulerClass -/


/-!
# Multiplication by `1 + t` on sequences modulo two

For a sequence `c : ℕ → G` in an additive group, `shiftAdd c` is the sequence of coefficients of
`(1 + t) · ∑ c k t ^ k`, that is `shiftAdd c 0 = c 0` and `shiftAdd c (k + 1) = c (k + 1) + c k`.
This operation is injective, and over `ZMod 2` the sum of the coefficients of `shiftAdd b` vanishes
for every finitely supported `b`, which is the evaluation of `(1 + t) · B(t)` at `t = 1 = -1`.

Consequently, if `(1 + t) ^ n · A(t) = (1 + t) ^ (n + 1) · B(t)` with `B` a polynomial, then the
coefficients of `A` sum to zero modulo two. This is the cancellation step of the argument that a
module `Q` with `R ^ n × Q ≃ R ^ (n + 1) × P'` has vanishing mod-two Euler class
`∑ k, φ (⋀^k Q)`, for any invariant `φ` additive on products.

## Main definitions

* `Stacks.Examples.ModTwoInvariant`: a `ZMod 2`-valued function on `B`-modules, invariant under
  isomorphism and additive on short exact sequences of finite modules.
* `Stacks.Examples.ModTwoInvariant.eulerSeq`: the sequence `k ↦ φ (⋀^k X)`.

## Main results

* `Stacks.Examples.ModTwoInvariant.sum_eulerSeq_eq_zero`: if `B ^ n × Q ≃ B ^ (n + 1) × P'` with
  `Q` and `P'` finite, then `∑ k, φ (⋀^k Q) = 0` over any range beyond the vanishing of the
  exterior powers of `P'`.
* `Stacks.Examples.shiftAdd_injective`: `shiftAdd` is injective.
* `Stacks.Examples.sum_range_eq_zero_of_iterate_shiftAdd_eq`: if `shiftAdd^[n] a` equals
  `shiftAdd^[n + 1] b` for a sequence `b` vanishing from `N` on, then `∑ k < N + 1, a k = 0` in
  `ZMod 2`.
-/



namespace Stacks.Examples

open Finset

variable {G : Type*} [AddCommGroup G]

/-- The coefficients of `(1 + t) · ∑ c k t ^ k`. -/
def shiftAdd (c : ℕ → G) : ℕ → G
  | 0 => c 0
  | k + 1 => c (k + 1) + c k

@[simp]
theorem shiftAdd_zero (c : ℕ → G) : shiftAdd c 0 = c 0 := rfl

@[simp]
theorem shiftAdd_succ (c : ℕ → G) (k : ℕ) : shiftAdd c (k + 1) = c (k + 1) + c k := rfl

theorem shiftAdd_sub (a b : ℕ → G) : shiftAdd (a - b) = shiftAdd a - shiftAdd b := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    change (a (k + 1) - b (k + 1)) + (a k - b k) = (a (k + 1) + a k) - (b (k + 1) + b k)
    abel

theorem eq_zero_of_shiftAdd_eq_zero (c : ℕ → G) (h : shiftAdd c = 0) : c = 0 := by
  have key : ∀ k, c k = 0 := by
    intro k
    induction k with
    | zero => exact congrFun h 0
    | succ k ih =>
      have hk : c (k + 1) + c k = 0 := congrFun h (k + 1)
      rw [ih, add_zero] at hk
      exact hk
  funext k
  exact key k

/-- Multiplication by `1 + t` is injective. -/
theorem shiftAdd_injective : Function.Injective (shiftAdd (G := G)) := by
  intro a b hab
  have h : shiftAdd (a - b) = 0 := by rw [shiftAdd_sub, hab, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_shiftAdd_eq_zero _ h)

/-- Over `ZMod 2`, the coefficients of `(1 + t) · B(t)` sum to zero. -/
theorem sum_range_shiftAdd_eq_zero (b : ℕ → ZMod 2) (N : ℕ) (hb : ∀ k, N ≤ k → b k = 0) :
    ∑ k ∈ range (N + 1), shiftAdd b k = 0 := by
  have h1 : ∑ k ∈ range (N + 1), shiftAdd b k =
      (∑ k ∈ range N, b (k + 1)) + (∑ k ∈ range N, b k) + b 0 := by
    rw [sum_range_succ', shiftAdd_zero]
    simp only [shiftAdd_succ, sum_add_distrib]
  have h2 : ∑ k ∈ range (N + 1), b k = (∑ k ∈ range N, b (k + 1)) + b 0 :=
    sum_range_succ' b N
  have h3 : ∑ k ∈ range (N + 1), b k = ∑ k ∈ range N, b k := by
    rw [sum_range_succ, hb N le_rfl, add_zero]
  rw [h1, add_right_comm, ← h2, h3, CharTwo.add_self_eq_zero]

/-- **Cancellation of `(1 + t) ^ n` modulo two.** If `(1 + t) ^ n · A = (1 + t) ^ (n + 1) · B`
with `B` vanishing from degree `N` on, then the coefficients of `A` of degree at most `N` sum to
zero in `ZMod 2`. -/
theorem sum_range_eq_zero_of_iterate_shiftAdd_eq (a b : ℕ → ZMod 2) (N n : ℕ)
    (hb : ∀ k, N ≤ k → b k = 0) (h : shiftAdd^[n] a = shiftAdd^[n + 1] b) :
    ∑ k ∈ range (N + 1), a k = 0 := by
  rw [Function.iterate_succ_apply] at h
  have ha : a = shiftAdd b := (shiftAdd_injective.iterate n) h
  rw [ha]
  exact sum_range_shiftAdd_eq_zero b N hb

/-! ### Invariants of modules and exterior powers -/

universe u

/-- A function from `B`-modules to `ZMod 2` which is invariant under isomorphism, additive on
products of finite modules and additive on short exact sequences of finite modules. -/
structure ModTwoInvariant (B : Type u) [CommRing B] where
  /-- The value of the invariant on a module. -/
  toFun : (X : Type u) → [AddCommGroup X] → [Module B X] → ZMod 2
  /-- Isomorphic modules have the same value. -/
  congr' : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y],
    (X ≃ₗ[B] Y) → toFun X = toFun Y
  /-- The value on a product of finite modules is the sum of the values. -/
  prod' : ∀ (X Y : Type u) [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y],
    Module.Finite B X → Module.Finite B Y → toFun (X × Y) = toFun X + toFun Y
  /-- The value is additive on short exact sequences of finite modules. -/
  shortExact' : ∀ (X Y Z : Type u) [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    [AddCommGroup Z] [Module B Z], Module.Finite B X → Module.Finite B Y → Module.Finite B Z →
    ∀ (f : X →ₗ[B] Y) (g : Y →ₗ[B] Z), Function.Injective f → Function.Exact f g →
      Function.Surjective g → toFun Y = toFun X + toFun Z

/-- The linear equivalence of exterior powers induced by a linear equivalence. -/
noncomputable def exteriorPowerCongr {B : Type u} [CommRing B] {X Y : Type u} [AddCommGroup X]
    [Module B X] [AddCommGroup Y] [Module B Y] (k : ℕ) (e : X ≃ₗ[B] Y) :
    ⋀[B]^k X ≃ₗ[B] ⋀[B]^k Y :=
  LinearEquiv.ofLinearMap (exteriorPower.map k e.toLinearMap)
    (exteriorPower.map k e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- The exterior powers of a finite module vanish in all large degrees. -/
theorem exists_subsingleton_exteriorPower (B : Type u) [CommRing B] (X : Type u)
    [AddCommGroup X] [Module B X] [Module.Finite B X] :
    ∃ N : ℕ, ∀ k, N ≤ k → Subsingleton (⋀[B]^k X) := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := X)
  refine ⟨m + 1, fun k hk => ?_⟩
  refine exteriorPower.subsingleton_of_span_eq_top (R := B) s hs ?_
  omega

/-- `(Fin (n + 1) → B) × X` is `((Fin n → B) × X) × B`. -/
noncomputable def finSuccProdEquiv (B : Type u) [CommRing B] (n : ℕ) (X : Type u)
    [AddCommGroup X] [Module B X] :
    ((Fin (n + 1) → B) × X) ≃ₗ[B] ((Fin n → B) × X) × B :=
  LinearEquiv.prodCongr
      (LinearEquiv.piCongrLeft B (fun _ : Option (Fin n) => B) (finSuccEquiv n) ≪≫ₗ
        LinearEquiv.piOptionEquivProd (R := B))
      (LinearEquiv.refl B X) ≪≫ₗ
    LinearEquiv.prodAssoc B B (Fin n → B) X ≪≫ₗ LinearEquiv.prodComm B B ((Fin n → B) × X)

namespace ModTwoInvariant

variable {B : Type u} [CommRing B] (φ : ModTwoInvariant B)

/-- The invariant vanishes on a finite module with one element. -/
theorem eq_zero_of_subsingleton (X : Type u) [AddCommGroup X] [Module B X] [Module.Finite B X]
    [Subsingleton X] : φ.toFun X = 0 := by
  have h1 : φ.toFun X = φ.toFun (X × X) := φ.congr' (LinearEquiv.ofSubsingleton X (X × X))
  rw [φ.prod' X X inferInstance inferInstance, CharTwo.add_self_eq_zero] at h1
  exact h1

/-- The sequence `k ↦ φ (⋀^k X)`, the coefficients of the mod-two Euler polynomial of `X`. -/
noncomputable def eulerSeq (X : Type u) [AddCommGroup X] [Module B X] : ℕ → ZMod 2 :=
  fun k => φ.toFun (⋀[B]^k X)

theorem eulerSeq_congr {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y]
    [Module B Y] (e : X ≃ₗ[B] Y) : φ.eulerSeq X = φ.eulerSeq Y :=
  funext fun k => φ.congr' (exteriorPowerCongr k e)

/-- Adding a free summand of rank one multiplies the Euler polynomial by `1 + t`. -/
theorem eulerSeq_prod_self (X : Type u) [AddCommGroup X] [Module B X] [Module.Finite B X] :
    φ.eulerSeq (X × B) = shiftAdd (φ.eulerSeq X) := by
  funext k
  cases k with
  | zero =>
    change φ.toFun (⋀[B]^0 (X × B)) = φ.toFun (⋀[B]^0 X)
    exact (φ.congr' (exteriorPower.zeroEquiv B (X × B))).trans
      (φ.congr' (exteriorPower.zeroEquiv B X)).symm
  | succ k =>
    change φ.toFun (⋀[B]^(k + 1) (X × B)) = φ.toFun (⋀[B]^(k + 1) X) + φ.toFun (⋀[B]^k X)
    rw [φ.congr' (exteriorPower.prodRingEquiv B X k)]
    exact φ.prod' _ _ inferInstance inferInstance

/-- Adding a free summand of rank `n` multiplies the Euler polynomial by `(1 + t) ^ n`. -/
theorem eulerSeq_pi_prod (X : Type u) [AddCommGroup X] [Module B X] [Module.Finite B X] :
    ∀ n : ℕ, φ.eulerSeq ((Fin n → B) × X) = shiftAdd^[n] (φ.eulerSeq X) := by
  intro n
  induction n with
  | zero => exact φ.eulerSeq_congr (LinearEquiv.uniqueProd (R := B) (M := X) (M₂ := Fin 0 → B))
  | succ n ih =>
    rw [φ.eulerSeq_congr (finSuccProdEquiv B n X), φ.eulerSeq_prod_self _, ih,
      Function.iterate_succ_apply']

/-- **The mod-two Euler class of a stably split module vanishes.** If
`B ^ n × Q ≃ B ^ (n + 1) × P'` for finite modules `Q` and `P'`, and the exterior powers of `P'`
vanish from degree `N` on, then `∑_{k ≤ N} φ (⋀^k Q) = 0`. -/
theorem sum_eulerSeq_eq_zero (n N : ℕ) (Q P' : Type u) [AddCommGroup Q] [Module B Q]
    [Module.Finite B Q] [AddCommGroup P'] [Module B P'] [Module.Finite B P']
    (hP' : ∀ k, N ≤ k → Subsingleton (⋀[B]^k P'))
    (e : ((Fin n → B) × Q) ≃ₗ[B] ((Fin (n + 1) → B) × P')) :
    ∑ k ∈ range (N + 1), φ.toFun (⋀[B]^k Q) = 0 := by
  have h := φ.eulerSeq_congr e
  rw [φ.eulerSeq_pi_prod Q n, φ.eulerSeq_pi_prod P' (n + 1)] at h
  refine sum_range_eq_zero_of_iterate_shiftAdd_eq (φ.eulerSeq Q) (φ.eulerSeq P') N n
    (fun k hk => ?_) h
  have := hP' k hk
  exact φ.eq_zero_of_subsingleton _

end ModTwoInvariant

end Stacks.Examples


end Worker3External8


section Worker3External9

/- StacksFrontier.Examples.Algebra.RankOneSumNotLocallyFree.Koszul -/


/-!
# The mod-two Euler class of a product of invertible ideals

Let `I 0, I 1, …` be invertible ideals of a commutative ring `B`, let `J j = I 0 ⊔ ⋯ ⊔ I (j - 1)`
and let `Q j = I 0 × ⋯ × I (j - 1)`. For a `ZMod 2`-valued invariant `φ` additive on short exact
sequences of finite modules, and assuming that each multiplication map
`I j ⊗ (B ⧸ J j) → B ⧸ J j` is injective (a Tor-independence condition), we show

  `∑ k, φ (⋀^k (Q j) ⊗ Y) = φ (Y ⊗ (B ⧸ J j))`

for every finite flat module `Y`. With `Y = B` the left side is the mod-two Euler class of `Q j`,
and the right side is the value of `φ` on `B ⧸ J j`. This is the Koszul complex of the sections
`1 ∈ (I i)⁻¹` read in `G₀` modulo two.

## Main results

* `Stacks.Examples.ModTwoInvariant.sum_exteriorPower_idealPi_tensor`: the identity above.
* `Stacks.Examples.ModTwoInvariant.subsingleton_exteriorPower_idealPi`: `⋀^k (Q j) = 0` for
  `j < k`.
-/



namespace Stacks.Examples

open Finset TensorProduct LinearMap

universe u

namespace ModTwoInvariant

variable {B : Type u} [CommRing B] (I : ℕ → Ideal B)

/-- `partialSup I j = I 0 ⊔ ⋯ ⊔ I (j - 1)`. -/
def partialSup : ℕ → Ideal B
  | 0 => ⊥
  | j + 1 => partialSup j ⊔ I j

/-- The product `I 0 × ⋯ × I (j - 1)` of the first `j` ideals, as a module. -/
abbrev idealPi (j : ℕ) : Type u := (i : Fin j) → ↥(I i)

/-- The multiplication map `I j ⊗ (B ⧸ partialSup I j) → B ⧸ partialSup I j`. -/
noncomputable def mulMap (j : ℕ) :
    ↥(I j) ⊗[B] (B ⧸ partialSup I j) →ₗ[B] B ⧸ partialSup I j :=
  TensorProduct.lift ((LinearMap.lsmul B (B ⧸ partialSup I j)).comp (I j).subtype)

/-- `I 0 × ⋯ × I j` is `(I 0 × ⋯ × I (j - 1)) × I j`. -/
def idealPiSuccEquiv (j : ℕ) : idealPi I (j + 1) ≃ₗ[B] idealPi I j × ↥(I j) where
  toFun x := (fun i => x i.castSucc, x (Fin.last j))
  invFun p := Fin.snoc (α := fun i : Fin (j + 1) => ↥(I i)) p.1 p.2
  left_inv x := Fin.snoc_init_self (α := fun i : Fin (j + 1) => ↥(I i)) x
  right_inv p := by
    obtain ⟨p₁, p₂⟩ := p
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sequence `I j ⊗ (B ⧸ J j) → B ⧸ J j → B ⧸ J (j + 1) → 0` is exact. -/
theorem exact_mulMap_factor (j : ℕ) :
    Function.Exact (mulMap I j)
      (Submodule.factor (le_sup_left : partialSup I j ≤ partialSup I j ⊔ I j)) := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro x hx
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.factor_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨(⟨z, hz⟩ : ↥(I j)) ⊗ₜ Submodule.mkQ (partialSup I j) 1, ?_⟩
    rw [mulMap, TensorProduct.lift.tmul, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.lsmul_apply, ← LinearMap.map_smul, smul_eq_mul, mul_one, map_add]
    have hy0 : Submodule.mkQ (partialSup I j) y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [hy0, zero_add]
  · rw [LinearMap.range_le_ker_iff]
    apply TensorProduct.ext'
    intro a x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.comp_apply, mulMap, TensorProduct.lift.tmul, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.lsmul_apply, ← LinearMap.map_smul, Submodule.factor_mk,
      Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right b (I j) a.2)

variable [∀ i, Module.Invertible B (I i)]

/-- The exterior powers of `I 0 × ⋯ × I (j - 1)` vanish above degree `j`. -/
theorem subsingleton_exteriorPower_idealPi :
    ∀ j k : ℕ, j < k → Subsingleton (⋀[B]^k (idealPi I j)) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    refine exteriorPower.subsingleton_of_span_eq_top (R := B)
      (fun _ : Fin 0 => (0 : idealPi I 0)) ?_ ?_
    · refine eq_top_iff.mpr fun x _ => ?_
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · exact hk
  | succ j ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
    have := ih (k + 1) (by omega)
    have := ih k (by omega)
    exact (exteriorPowerCongr (k + 1) (idealPiSuccEquiv I j) ≪≫ₗ
      exteriorPower.prodEquivOfInvertible (M := idealPi I j) (L := ↥(I j)) k).toEquiv.subsingleton

variable (φ : ModTwoInvariant B)

/-- **The Koszul identity modulo two.** If the multiplication maps
`I j ⊗ (B ⧸ J j) → B ⧸ J j` are injective for `j < m`, then for every `j ≤ m` and every finite
flat module `Y`, `∑_{k ≤ j} φ (⋀^k (I 0 × ⋯ × I (j - 1)) ⊗ Y) = φ (Y ⊗ (B ⧸ J j))`. -/
theorem sum_exteriorPower_idealPi_tensor (m : ℕ)
    (hinj : ∀ j, j < m → Function.Injective (mulMap I j)) :
    ∀ (j : ℕ), j ≤ m → ∀ (Y : Type u) [AddCommGroup Y] [Module B Y] [Module.Finite B Y]
      [Module.Flat B Y], ∑ k ∈ range (j + 1), φ.toFun (⋀[B]^k (idealPi I j) ⊗[B] Y) =
        φ.toFun (Y ⊗[B] (B ⧸ partialSup I j)) := by
  intro j
  induction j with
  | zero =>
    intro _ Y _ _ _ _
    rw [sum_range_one]
    exact φ.congr' (TensorProduct.congr (exteriorPower.zeroEquiv B (idealPi I 0))
        (LinearEquiv.refl B Y) ≪≫ₗ TensorProduct.lid B Y ≪≫ₗ (TensorProduct.rid B Y).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl B Y)
        (Submodule.quotEquivOfEqBot (partialSup I 0) rfl).symm)
  | succ j ih' =>
    intro hjm Y _ _ _ _
    have ih := ih' (by omega)
    have hsplit : ∀ k : ℕ, φ.toFun (⋀[B]^(k + 1) (idealPi I (j + 1)) ⊗[B] Y) =
        φ.toFun (⋀[B]^(k + 1) (idealPi I j) ⊗[B] Y) +
          φ.toFun (⋀[B]^k (idealPi I j) ⊗[B] (↥(I j) ⊗[B] Y)) := by
      intro k
      let X := ↥(⋀[B]^(k + 1) (idealPi I j))
      let Z := ↥(⋀[B]^k (idealPi I j))
      let L := ↥(I j)
      letI : AddCommGroup X := (inferInstance : AddCommGroup ↥(⋀[B]^(k + 1) (idealPi I j)))
      letI : AddCommGroup Z := (inferInstance : AddCommGroup ↥(⋀[B]^k (idealPi I j)))
      letI : AddCommGroup L := (inferInstance : AddCommGroup ↥(I j))
      let e₁ : ↥(⋀[B]^(k + 1) (idealPi I (j + 1))) ≃ₗ[B] X × (Z ⊗[B] L) :=
        (exteriorPowerCongr (k + 1) (idealPiSuccEquiv I j)).trans
          (exteriorPower.prodEquivOfInvertible (M := idealPi I j) (L := L) k)
      let e₂ : (X × (Z ⊗[B] L)) ⊗[B] Y ≃ₗ[B] (X ⊗[B] Y) × ((Z ⊗[B] L) ⊗[B] Y) :=
        TensorProduct.prodLeft B B X (Z ⊗[B] L) Y
      calc
        _ = φ.toFun ((X ⊗[B] Y) × ((Z ⊗[B] L) ⊗[B] Y)) :=
          φ.congr' ((TensorProduct.congr e₁ (LinearEquiv.refl B Y)).trans e₂)
        _ = φ.toFun (X ⊗[B] Y) + φ.toFun ((Z ⊗[B] L) ⊗[B] Y) :=
          φ.prod' _ _ inferInstance inferInstance
        _ = _ :=
          congrArg (φ.toFun (X ⊗[B] Y) + ·) (φ.congr' (TensorProduct.assoc B Z L Y))
    have h0 : φ.toFun (⋀[B]^0 (idealPi I (j + 1)) ⊗[B] Y) =
        φ.toFun (⋀[B]^0 (idealPi I j) ⊗[B] Y) :=
      φ.congr' (TensorProduct.congr ((exteriorPower.zeroEquiv B _).trans
        (exteriorPower.zeroEquiv B _).symm) (LinearEquiv.refl B Y))
    have htop : φ.toFun (⋀[B]^(j + 1) (idealPi I j) ⊗[B] Y) = 0 := by
      have := subsingleton_exteriorPower_idealPi I j (j + 1) (by omega)
      exact φ.eq_zero_of_subsingleton _
    have hsumY : ∑ k ∈ range (j + 1), φ.toFun (⋀[B]^(k + 1) (idealPi I j) ⊗[B] Y) +
        φ.toFun (⋀[B]^0 (idealPi I j) ⊗[B] Y) = φ.toFun (Y ⊗[B] (B ⧸ partialSup I j)) := by
      rw [← sum_range_succ' (fun k => φ.toFun (⋀[B]^k (idealPi I j) ⊗[B] Y)) (j + 1),
        sum_range_succ, htop, add_zero]
      exact ih Y
    have hC : φ.toFun ((↥(I j) ⊗[B] Y) ⊗[B] (B ⧸ partialSup I j)) =
        φ.toFun (Y ⊗[B] (↥(I j) ⊗[B] (B ⧸ partialSup I j))) :=
      φ.congr' (TensorProduct.congr (TensorProduct.comm B _ Y) (LinearEquiv.refl B _) ≪≫ₗ
        TensorProduct.assoc B Y _ _)
    have hses : φ.toFun (Y ⊗[B] (B ⧸ partialSup I j)) =
        φ.toFun (Y ⊗[B] (↥(I j) ⊗[B] (B ⧸ partialSup I j))) +
          φ.toFun (Y ⊗[B] (B ⧸ partialSup I (j + 1))) :=
      φ.shortExact' _ _ _ inferInstance inferInstance inferInstance
        ((mulMap I j).lTensor Y)
        ((Submodule.factor (le_sup_left : partialSup I j ≤ partialSup I j ⊔ I j)).lTensor Y)
        (Module.Flat.lTensor_preserves_injective_linearMap _ (hinj j (by omega)))
        (lTensor_exact Y (exact_mulMap_factor I j) (Submodule.factor_surjective _))
        (LinearMap.lTensor_surjective Y (Submodule.factor_surjective _))
    rw [sum_range_succ', h0]
    simp only [hsplit, sum_add_distrib]
    rw [ih (↥(I j) ⊗[B] Y), add_right_comm, hsumY, hC, hses, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]

end ModTwoInvariant

end Stacks.Examples


end Worker3External9

end Worker3AbstractEuler

section Worker3FiniteCircleKernel

open scoped TensorProduct DirectSum nonZeroDivisors
open Polynomial

namespace Worker6Mo155224

/-- The quadratic algebra that trivializes all the circle point ideals at once. -/
abbrev Quadratic (A : Type*) [CommRing A] := AdjoinRoot ((X : A[X]) ^ 2 + 1)

private theorem quadratic_monic (A : Type*) [CommRing A] [Nontrivial A] :
    ((X : A[X]) ^ 2 + 1).Monic := by
  apply Monic.add_of_left (monic_X_pow 2)
  simp

private theorem quadratic_nontrivial (A : Type*) [CommRing A] [Nontrivial A] :
    Nontrivial (Quadratic A) := by
  let b := AdjoinRoot.powerBasis' (quadratic_monic A)
  have hd : ((X : A[X]) ^ 2 + 1).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hi : Nonempty (Fin b.dim) := ⟨⟨0, by
    change 0 < ((X : A[X]) ^ 2 + 1).natDegree
    omega⟩⟩
  exact b.basis.repr.toEquiv.nontrivial

private theorem quadratic_faithfullyFlat (A : Type*) [CommRing A] [Nontrivial A] :
    Module.FaithfullyFlat A (Quadratic A) := by
  let := quadratic_nontrivial A
  let := (quadratic_monic A).free_adjoinRoot
  infer_instance

/-- The extension of the point ideal is generated by `x + i*y - 1`. -/
private theorem span_circle_point (B : Type*) [CommRing B] (x y j : B)
    (hc : x ^ 2 + y ^ 2 = 1) (hj : j ^ 2 = -1) (h2 : IsUnit (2 : B)) :
    Ideal.span ({x - 1, y} : Set B) = Ideal.span ({x + j * y - 1} : Set B) := by
  let z := x + j * y
  let w := x - j * y
  have hzw : z * w = 1 := by
    dsimp [z, w]
    linear_combination hc - y ^ 2 * hj
  have hJ : IsUnit j := by
    exact ⟨⟨j, -j, by linear_combination -hj, by linear_combination -hj⟩, rfl⟩
  let P := Ideal.span ({z - 1} : Set B)
  change Ideal.span ({x - 1, y} : Set B) = P
  have hz : z - 1 ∈ P := Ideal.subset_span (Set.mem_singleton _)
  have hw : w - 1 ∈ P := by
    have h : w - 1 = -w * (z - 1) := by linear_combination hzw
    rw [h]
    exact P.mul_mem_left (-w) hz
  apply le_antisymm
  · rw [Ideal.span_le]
    intro a ha
    rcases ha with rfl | ha
    · apply (P.unit_mul_mem_iff_mem h2).mp
      convert P.add_mem hz hw using 1
      dsimp [z, w]
      ring
    · obtain rfl : a = y := ha
      apply (P.unit_mul_mem_iff_mem (h2.mul hJ)).mp
      convert P.sub_mem hz hw using 1
      dsimp [z, w]
      ring
  · apply Ideal.span_le.mpr
    intro a ha
    obtain rfl : a = z - 1 := ha
    have hx : x - 1 ∈ Ideal.span ({x - 1, y} : Set B) := Ideal.subset_span (by simp)
    have hy : y ∈ Ideal.span ({x - 1, y} : Set B) := Ideal.subset_span (by simp)
    change z - 1 ∈ Ideal.span ({x - 1, y} : Set B)
    have he : z - 1 = (x - 1) + j * y := by dsimp [z]; ring
    rw [he]
    exact (Ideal.span ({x - 1, y} : Set B)).add_mem hx
      ((Ideal.span ({x - 1, y} : Set B)).mul_mem_left j hy)

private theorem circle_generator_regular (B : Type*) [CommRing B] (x y j : B)
    (hc : x ^ 2 + y ^ 2 = 1) (hj : j ^ 2 = -1) (h2 : IsUnit (2 : B))
    (hx : x - 1 ∈ B⁰) : x + j * y - 1 ∈ B⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun a ha => ?_
  have hp : (x - j * y - 1) * (x + j * y - 1) = -(2 : B) * (x - 1) := by
    linear_combination hc - y ^ 2 * hj
  have h : (-(2 : B)) * ((x - 1) * a) = 0 := by
    rw [← mul_assoc, ← hp, mul_assoc, ha, mul_zero]
  exact mem_nonZeroDivisors_iff_left.mp hx a (h2.neg.mul_left_cancel (h.trans (mul_zero _).symm))

private noncomputable def spanSingletonEquiv {B : Type*} [CommRing B] (z : B) (hz : z ∈ B⁰) :
    B ≃ₗ[B] (Ideal.span ({z} : Set B)) := by
  have hi : Function.Injective (LinearMap.toSpanSingleton B B z) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro b hb
    exact mem_nonZeroDivisors_iff_right.mp hz b hb
  exact (LinearEquiv.ofInjective _ hi).trans
    (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range B B z).symm)

/-- Tensoring an ideal inclusion with a flat algebra identifies the tensor with the extended ideal. -/
private noncomputable def flatIdealEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) : B ⊗[A] I ≃ₗ[B] I.map (algebraMap A B) := by
  let f := (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap.comp
    (I.subtype.baseChange B)
  have hinj : Function.Injective f :=
    (TensorProduct.AlgebraTensorModule.rid A B B).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
  have hgen (b : B) (a : I) : f (b ⊗ₜ[A] a) = b * algebraMap A B a := by
    simp [f, Algebra.smul_def, mul_comm]
  have hr : LinearMap.range f = (I.map (algebraMap A B) : Submodule B B) := by
    apply le_antisymm
    · rintro b ⟨p, rfl⟩
      induction p with
      | zero => simp
      | tmul b a =>
        rw [hgen]
        exact Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem _ a.property)
      | add p q hp hq =>
        rw [map_add]
        exact (I.map (algebraMap A B)).add_mem hp hq
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      exact ⟨1 ⊗ₜ[A] (⟨a, ha⟩ : I), by rw [hgen, one_mul]⟩
  exact (LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hr)

/-- The point-ideal direct sum is free after the single finitely presented quadratic extension. -/
theorem quadratic_trivializes_circle_sum {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A]
    (x y : ℕ → A) (hc : ∀ k, x k ^ 2 + y k ^ 2 = 1) (hx : ∀ k, x k - 1 ∈ A⁰) :
    Module.FaithfullyFlat A (Quadratic A) ∧ Algebra.FinitePresentation A (Quadratic A) ∧
    Module.Free (Quadratic A) ((Quadratic A) ⊗[A] (⨁ k : ℕ, Ideal.span ({x k - 1, y k} : Set A))) := by
  let B := Quadratic A
  let := quadratic_faithfullyFlat A
  refine ⟨inferInstance, inferInstance, ?_⟩
  let I (k : ℕ) := Ideal.span ({x k - 1, y k} : Set A)
  let j : B := AdjoinRoot.root ((X : A[X]) ^ 2 + 1)
  have hj : j ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h : AdjoinRoot.mk ((X : A[X]) ^ 2 + 1) ((X : A[X]) ^ 2 + 1) = 0 := AdjoinRoot.mk_self
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
    exact h
  have h2 : IsUnit (2 : B) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    let f := (algebraMap A B).comp (algebraMap ℚ A)
    have hu := hq.map f
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast] at hu
    exact hu
  let e (k : ℕ) : B ⊗[A] I k ≃ₗ[B] B := by
    let u := algebraMap A B (x k)
    let v := algebraMap A B (y k)
    have hcv : u ^ 2 + v ^ 2 = 1 := by
      simpa [u, v] using congrArg (algebraMap A B) (hc k)
    have hxv : u - 1 ∈ B⁰ := by
      apply mem_nonZeroDivisors_iff_left.mpr
      intro b hb
      have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (hx k)
      apply hreg
      simp [Algebra.smul_def, u, hb]
    have hr : (I k).map (algebraMap A B) = Ideal.span ({u + j * v - 1} : Set B) := by
      change (Ideal.span ({x k - 1, y k} : Set A)).map (algebraMap A B) = _
      rw [Ideal.map_span]
      simp only [Set.image_insert_eq, Set.image_singleton, map_sub, map_one]
      exact span_circle_point B u v j hcv hj h2
    exact (flatIdealEquiv (I k)).trans ((LinearEquiv.ofEq _ _ (congrArg (fun J : Ideal B => (J : Submodule B B)) hr)).trans
      (spanSingletonEquiv _ (circle_generator_regular B u v j hcv hj h2 hxv)).symm)
  let (k : ℕ) : Module.Free B (B ⊗[A] I k) := Module.Free.of_equiv (e k).symm
  exact Module.Free.of_equiv (TensorProduct.directSumRight A B B fun k : ℕ => I k).symm

end Worker6Mo155224

/-
The torus presentation, regularity and nonlocal-freeness reduction are adapted from
Circle.lean, BaseChange.lean and Reduction.lean in AxiomMath/Stacks,
StacksFrontier/Examples/Algebra/RankOneSumNotLocallyFree at f56a316d
(Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0).
The adaptation isolates the declarations needed for quadratic trivialization.
-/

namespace Stacks.Examples.CircleTorus

/-- The ideal of relations `u_i² + v_i² - 1` of the torus indexed by `σ`, where `u_i` and `v_i`
are the variables `(i, 0)` and `(i, 1)`. -/
noncomputable def relIdeal (σ : Type) : Ideal (MvPolynomial (σ × Fin 2) ℚ) :=
  Ideal.span (Set.range fun i : σ =>
    MvPolynomial.X (i, 0) ^ 2 + MvPolynomial.X (i, 1) ^ 2 - 1)

/-- The coordinate ring `ℚ[u_i, v_i : i ∈ σ]/(u_i² + v_i² - 1)` of a product of circles. -/
def torus (σ : Type) : Type := MvPolynomial (σ × Fin 2) ℚ ⧸ relIdeal σ

noncomputable instance (σ : Type) : CommRing (torus σ) :=
  inferInstanceAs (CommRing (MvPolynomial (σ × Fin 2) ℚ ⧸ relIdeal σ))

noncomputable instance (σ : Type) : Algebra ℚ (torus σ) :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (σ × Fin 2) ℚ ⧸ relIdeal σ))

variable {σ : Type}

/-- The first coordinate `u_i` of the `i`-th circle. -/
noncomputable def u (i : σ) : torus σ := Ideal.Quotient.mk (relIdeal σ) (MvPolynomial.X (i, 0))

/-- The second coordinate `v_i` of the `i`-th circle. -/
noncomputable def v (i : σ) : torus σ := Ideal.Quotient.mk (relIdeal σ) (MvPolynomial.X (i, 1))

theorem u_sq_add_v_sq (i : σ) : u i ^ 2 + v i ^ 2 = 1 := by
  have h : Ideal.Quotient.mk (relIdeal σ)
      (MvPolynomial.X (i, 0) ^ 2 + MvPolynomial.X (i, 1) ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_sub, map_add, map_pow, map_pow, map_one, sub_eq_zero] at h
  exact h

/-- Two `ℚ`-algebra maps out of `torus σ` agreeing on all coordinates are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra ℚ A] {f g : torus σ →ₐ[ℚ] A}
    (hu : ∀ i, f (u i) = g (u i)) (hv : ∀ i, f (v i) = g (v i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i, k⟩
  fin_cases k
  · exact hu i
  · exact hv i

/-- **Universal property of the torus.** Points `(a i, b i)` on the circle in a `ℚ`-algebra `A`
define a `ℚ`-algebra map `torus σ → A` sending `u i ↦ a i` and `v i ↦ b i`. -/
noncomputable def lift {A : Type*} [CommRing A] [Algebra ℚ A] (a b : σ → A)
    (h : ∀ i, a i ^ 2 + b i ^ 2 = 1) : torus σ →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ (relIdeal σ)
    (MvPolynomial.aeval fun p : σ × Fin 2 => if p.2 = 0 then a p.1 else b p.1) (fun x hx => by
      have hle : relIdeal σ ≤ RingHom.ker
          (MvPolynomial.aeval (R := ℚ) fun p : σ × Fin 2 => if p.2 = 0 then a p.1 else b p.1) := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        simp [h i]
      exact RingHom.mem_ker.mp (hle hx))

section Lift

variable {A : Type*} [CommRing A] [Algebra ℚ A] (a b : σ → A) (h : ∀ i, a i ^ 2 + b i ^ 2 = 1)

@[simp]
theorem lift_u (i : σ) : lift a b h (u i) = a i := by
  change MvPolynomial.aeval (fun p : σ × Fin 2 => if p.2 = 0 then a p.1 else b p.1)
    (MvPolynomial.X (i, 0)) = a i
  simp

@[simp]
theorem lift_v (i : σ) : lift a b h (v i) = b i := by
  change MvPolynomial.aeval (fun p : σ × Fin 2 => if p.2 = 0 then a p.1 else b p.1)
    (MvPolynomial.X (i, 1)) = b i
  simp

end Lift

/-- The map of tori induced by a map of index types, `u j ↦ u (e j)`, `v j ↦ v (e j)`. -/
noncomputable def torusMap {τ : Type} (e : τ → σ) : torus τ →ₐ[ℚ] torus σ :=
  lift (fun j => u (e j)) (fun j => v (e j)) fun j => u_sq_add_v_sq (e j)

@[simp]
theorem torusMap_u {τ : Type} (e : τ → σ) (j : τ) : torusMap e (u j) = u (e j) :=
  lift_u _ _ _ j

@[simp]
theorem torusMap_v {τ : Type} (e : τ → σ) (j : τ) : torusMap e (v j) = v (e j) :=
  lift_v _ _ _ j

/-! ### `u i - 1` is a nonzerodivisor -/

section NonZeroDivisor

abbrev OtherPoly (i : σ) := Polynomial (torus {j : σ // j ≠ i})

/-- The polynomial `y² + (x² - 1)` over `T[x]`, `T` the torus on the coordinates other than
`i`; its quotient is a presentation of `torus σ`. -/
noncomputable def splitPoly (i : σ) : Polynomial (Polynomial (torus {j : σ // j ≠ i})) :=
  Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 - 1)

theorem splitPoly_monic (i : σ) : (splitPoly i).Monic :=
  Polynomial.monic_X_pow_add_C _ two_ne_zero

/-- The map `T[x] → torus σ` sending `x ↦ u i`, `T` the torus on the coordinates other than
`i`. -/
noncomputable def splitBaseMap (i : σ) : Polynomial (torus {j : σ // j ≠ i}) →ₐ[ℚ] torus σ :=
  Polynomial.aevalTower (torusMap Subtype.val) (u i)

theorem splitBaseMap_X (i : σ) : splitBaseMap i Polynomial.X = u i :=
  Polynomial.aevalTower_X _ _

theorem splitBaseMap_C (i : σ) (c : torus {j : σ // j ≠ i}) :
    splitBaseMap i (Polynomial.C c) = torusMap Subtype.val c :=
  Polynomial.aevalTower_C _ _ c

/-- The map `torus σ → T[x][y]/(y² + x² - 1)` sending `u i ↦ x`, `v i ↦ y`. -/
noncomputable def toAdjoinRoot [DecidableEq σ] (i : σ) :
    torus σ →ₐ[ℚ] AdjoinRoot (R := OtherPoly i) (splitPoly i) :=
  lift (A := AdjoinRoot (R := OtherPoly i) (splitPoly i))
    (fun j => if h : j = i then AdjoinRoot.of (R := OtherPoly i) (splitPoly i) Polynomial.X
      else AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.C (u ⟨j, h⟩)))
    (fun j => if h : j = i then AdjoinRoot.root (R := OtherPoly i) (splitPoly i)
      else AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.C (v ⟨j, h⟩)))
    (fun j => by
      by_cases h : j = i
      · simp only [dif_pos h]
        have h0 : AdjoinRoot.mk (R := OtherPoly i) (splitPoly i)
            (Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 - 1)) = 0 := AdjoinRoot.mk_self
        rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_sub, map_pow, map_one] at h0
        linear_combination h0
      · simp only [dif_neg h]
        have h1 := congrArg (fun x => AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.C x))
          (u_sq_add_v_sq (⟨j, h⟩ : {j : σ // j ≠ i}))
        simpa only [map_add, map_pow, map_one] using h1)

theorem toAdjoinRoot_u [DecidableEq σ] (i j : σ) :
    toAdjoinRoot i (u j) = if h : j = i then AdjoinRoot.of (R := OtherPoly i) (splitPoly i) Polynomial.X
      else AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.C (u ⟨j, h⟩)) :=
  lift_u _ _ _ j

theorem toAdjoinRoot_v [DecidableEq σ] (i j : σ) :
    toAdjoinRoot i (v j) = if h : j = i then AdjoinRoot.root (R := OtherPoly i) (splitPoly i)
      else AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.C (v ⟨j, h⟩)) :=
  lift_v _ _ _ j

/-- The map `T[x][y]/(y² + x² - 1) → torus σ` sending `x ↦ u i`, `y ↦ v i`. -/
noncomputable def fromAdjoinRoot (i : σ) : AdjoinRoot (R := OtherPoly i) (splitPoly i) →ₐ[ℚ] torus σ :=
  AdjoinRoot.liftAlgHom (R := OtherPoly i) (S := ℚ) (T := torus σ) (splitPoly i) (splitBaseMap i) (v i) (by
    change Polynomial.eval₂ (splitBaseMap i : Polynomial (torus {j : σ // j ≠ i}) →+* torus σ)
      (v i) (Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 - 1)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
      map_sub, map_pow, map_one, splitBaseMap_X]
    linear_combination u_sq_add_v_sq i)

theorem fromAdjoinRoot_of (i : σ) (r : Polynomial (torus {j : σ // j ≠ i})) :
    fromAdjoinRoot i (AdjoinRoot.of (R := OtherPoly i) (splitPoly i) r) = splitBaseMap i r :=
  AdjoinRoot.liftAlgHom_of ..

theorem fromAdjoinRoot_root (i : σ) : fromAdjoinRoot i (AdjoinRoot.root (R := OtherPoly i) (splitPoly i)) = v i :=
  AdjoinRoot.liftAlgHom_root ..

theorem fromAdjoinRoot_comp_toAdjoinRoot [DecidableEq σ] (i : σ) :
    (fromAdjoinRoot i).comp (toAdjoinRoot i) = AlgHom.id ℚ (torus σ) := by
  refine algHom_ext (fun j => ?_) (fun j => ?_)
  · rw [AlgHom.comp_apply, toAdjoinRoot_u, AlgHom.id_apply]
    by_cases h : j = i
    · rw [dif_pos h, fromAdjoinRoot_of, splitBaseMap_X, h]
    · rw [dif_neg h, fromAdjoinRoot_of, splitBaseMap_C, torusMap_u]
  · rw [AlgHom.comp_apply, toAdjoinRoot_v, AlgHom.id_apply]
    by_cases h : j = i
    · rw [dif_pos h, fromAdjoinRoot_root, h]
    · rw [dif_neg h, fromAdjoinRoot_of, splitBaseMap_C, torusMap_v]

/-- A nonzerodivisor of `T[x]` stays a nonzerodivisor in `T[x][y]/(y² + x² - 1)`, which is free
over `T[x]`. -/
theorem eq_zero_of_of_mul_eq_zero (i : σ) {r : Polynomial (torus {j : σ // j ≠ i})}
    (hr : r ∈ nonZeroDivisors _) {y : AdjoinRoot (R := OtherPoly i) (splitPoly i)}
    (hy : AdjoinRoot.of (R := OtherPoly i) (splitPoly i) r * y = 0) : y = 0 := by
  let b := (AdjoinRoot.powerBasis' (R := OtherPoly i) (splitPoly_monic i)).basis
  have hy' : r • y = 0 := (Algebra.smul_def r y).trans hy
  have hrepr : b.repr y = 0 := by
    refine Finsupp.ext fun k => ?_
    have h1 : b.repr (r • y) k = r * b.repr y k := by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hy', map_zero, Finsupp.zero_apply] at h1
    rw [Finsupp.zero_apply]
    exact mem_nonZeroDivisors_iff_left.mp hr _ h1.symm
  exact b.repr.injective (hrepr.trans (map_zero b.repr).symm)

/-- **`u i - 1` is a nonzerodivisor of `torus σ`.** -/
theorem u_sub_one_mem_nonZeroDivisors (i : σ) : u i - 1 ∈ nonZeroDivisors (torus σ) := by
  classical
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
  have h2 : toAdjoinRoot i (u i - 1) =
      AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.X - Polynomial.C 1) := by
    rw [map_sub (toAdjoinRoot i), map_one (toAdjoinRoot i), toAdjoinRoot_u,
      dif_pos (rfl : i = i), map_sub (AdjoinRoot.of (R := OtherPoly i) (splitPoly i)), Polynomial.C_1,
      map_one (AdjoinRoot.of (R := OtherPoly i) (splitPoly i))]
  have h1 : AdjoinRoot.of (R := OtherPoly i) (splitPoly i) (Polynomial.X - Polynomial.C 1) * toAdjoinRoot i x = 0 := by
    rw [← h2, ← map_mul, hx, map_zero]
  have h3 := eq_zero_of_of_mul_eq_zero i
    (Polynomial.monic_X_sub_C (1 : torus {j : σ // j ≠ i})).mem_nonZeroDivisors h1
  have h4 := congrArg (fromAdjoinRoot i) h3
  rwa [← AlgHom.comp_apply, fromAdjoinRoot_comp_toAdjoinRoot, AlgHom.id_apply, map_zero] at h4

end NonZeroDivisor

/-! ### The ideal of the point `(1, 0)` -/

/-- The ideal `(u_i - 1, v_i)` of the rational point `(1, 0)` on the `i`-th circle. -/
noncomputable def pointIdeal (i : σ) : Ideal (torus σ) := Ideal.span {u i - 1, v i}


/-- **An ideal dividing a principal ideal generated by a nonzerodivisor is invertible.** If
`I * J = (a)` with `a` a nonzerodivisor, then `I` is an invertible `R`-module: in `R[1/a]` the
submodule `I` has inverse `a⁻¹ J`. -/
theorem invertible_of_mul_eq_span_singleton {R : Type*} [CommRing R] (I J : Ideal R) {a : R}
    (ha : a ∈ nonZeroDivisors R) (h : I * J = Ideal.span {a}) : Module.Invertible R I := by
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective (Localization.Away a) (Submonoid.powers_le.mpr ha)
  have : FaithfulSMul R (Localization.Away a) :=
    (faithfulSMul_iff_algebraMap_injective R (Localization.Away a)).mpr hinj
  let f : R →ₐ[R] Localization.Away a := Algebra.ofId R (Localization.Away a)
  let b : Localization.Away a := IsLocalization.Away.invSelf (S := Localization.Away a) a
  have hab : algebraMap R (Localization.Away a) a * b = 1 := IsLocalization.Away.mul_invSelf a
  let I' : Submodule R (Localization.Away a) := Submodule.map f.toLinearMap I
  let J' : Submodule R (Localization.Away a) :=
    Submodule.span R {b} * Submodule.map f.toLinearMap J
  have h1 : I' * Submodule.map f.toLinearMap J =
      Submodule.span R {algebraMap R (Localization.Away a) a} := by
    rw [show I' * Submodule.map f.toLinearMap J = Submodule.map f.toLinearMap (I * J) from
      (Submodule.map_mul I J f).symm, h, ← Ideal.submodule_span_eq, Submodule.map_span,
      Set.image_singleton]
    rfl
  have hIJ : I' * J' = 1 := by
    calc I' * J' = Submodule.span R {b} * (I' * Submodule.map f.toLinearMap J) :=
          mul_left_comm _ _ _
      _ = 1 := by
          rw [h1, Submodule.span_mul_span, Set.singleton_mul_singleton, mul_comm b, hab,
            ← Submodule.one_eq_span]
  let U : (Submodule R (Localization.Away a))ˣ := ⟨I', J', hIJ, by rw [mul_comm]; exact hIJ⟩
  let e : I ≃ₗ[R] (U : Submodule R (Localization.Away a)) :=
    Submodule.equivMapOfInjective f.toLinearMap (fun x y hxy => hinj hxy) I
  have : Module.Invertible R (U : Submodule R (Localization.Away a)) :=
    Module.Invertible.left (Submodule.tensorInvEquiv U)
  exact Module.Invertible.congr e.symm

theorem u_sub_one_mem_pointIdeal (i : σ) : u i - 1 ∈ pointIdeal i :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem v_mem_pointIdeal (i : σ) : v i ∈ pointIdeal i :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- **The square of the ideal of the point is principal**: `(u_i - 1, v_i)² = (u_i - 1)`. -/
theorem pointIdeal_mul_self (i : σ) : pointIdeal i * pointIdeal i = Ideal.span {u i - 1} := by
  have h := u_sq_add_v_sq i
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro r hr s hs
    rw [pointIdeal] at hr hs
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hr
    obtain ⟨e, f, rfl⟩ := Ideal.mem_span_pair.mp hs
    refine Ideal.mem_span_singleton'.mpr
      ⟨c * e * (u i - 1) + (c * f + d * e) * v i - d * f * (u i + 1), ?_⟩
    linear_combination (-(d * f)) * h
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    obtain ⟨c, hc⟩ : ∃ c : torus σ, c + c = 1 :=
      ⟨algebraMap ℚ (torus σ) (1 / 2), by rw [← map_add, add_halves, map_one]⟩
    have key : u i - 1 = -c * ((u i - 1) * (u i - 1)) + -c * (v i * v i) := by
      linear_combination c * h + (1 - u i) * hc
    rw [key]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (u_sub_one_mem_pointIdeal i) (u_sub_one_mem_pointIdeal i)))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (v_mem_pointIdeal i) (v_mem_pointIdeal i)))

/-- **The ideal of the point is invertible.** -/
instance invertible_pointIdeal (i : σ) : Module.Invertible (torus σ) (pointIdeal i) :=
  invertible_of_mul_eq_span_singleton _ _ (u_sub_one_mem_nonZeroDivisors i)
    (pointIdeal_mul_self i)

noncomputable def evalAll (σ : Type) : torus σ →ₐ[ℚ] ℚ :=
  lift (fun _ => 1) (fun _ => 0) (by simp)

/-! ### The point ideal over an algebra where the point is evaluated -/

section Evaluated

variable {σ : Type} {B : Type*} [CommRing B] [Algebra (torus σ) B]

/-- The map `B → B ⊗ pointIdeal k`, `b ↦ b ⊗ v_k`. -/
noncomputable def tensorPointGen (k : σ) : B →ₗ[B] B ⊗[torus σ] ↥(pointIdeal k) :=
  LinearMap.toSpanSingleton B _ ((1 : B) ⊗ₜ (⟨v k, v_mem_pointIdeal k⟩ : ↥(pointIdeal k)))

/-- If `u_k ↦ 1` and `v_k ↦ 0` in `B`, then `B ⊗ pointIdeal k` is generated by `1 ⊗ v_k`. -/
theorem surjective_tensorPointGen {k : σ} (hu : algebraMap (torus σ) B (u k) = 1)
    (hv : algebraMap (torus σ) B (v k) = 0) : Function.Surjective (tensorPointGen (B := B) k) := by
  intro z
  induction z with
  | zero => exact ⟨0, map_zero _⟩
  | tmul b x =>
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.mp
      (show (x : torus σ) ∈ Ideal.span {u k - 1, v k} from x.2)
    obtain ⟨h, hh⟩ : ∃ h : torus σ, h + h = 1 :=
      ⟨algebraMap ℚ (torus σ) (1 / 2), by rw [← map_add, add_halves, map_one]⟩
    have hx : (-(h * a * (u k - 1))) • (⟨u k - 1, u_sub_one_mem_pointIdeal k⟩ : ↥(pointIdeal k)) +
        (c - h * a * v k) • (⟨v k, v_mem_pointIdeal k⟩ : ↥(pointIdeal k)) = x := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      rw [← hac]
      linear_combination (-(h * a)) * u_sq_add_v_sq k + (a * (u k - 1)) * hh
    have h0 : algebraMap (torus σ) B (-(h * a * (u k - 1))) = 0 := by
      rw [map_neg, map_mul, map_sub, hu, map_one, sub_self, mul_zero, neg_zero]
    have h1 : algebraMap (torus σ) B (c - h * a * v k) = algebraMap (torus σ) B c := by
      rw [map_sub, map_mul, hv, mul_zero, sub_zero]
    refine ⟨algebraMap (torus σ) B c * b, ?_⟩
    rw [← hx, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, h0, h1, zero_mul, TensorProduct.zero_tmul, zero_add,
      tensorPointGen, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨y₁, rfl⟩ := h₁
    obtain ⟨y₂, rfl⟩ := h₂
    exact ⟨y₁ + y₂, map_add _ _ _⟩

/-- **The ideal of the point becomes free where the point is evaluated.** If `u_k ↦ 1` and
`v_k ↦ 0` in `B`, then `B ⊗ pointIdeal k ≃ B`, the inverse sending `b` to `b ⊗ v_k`. -/
noncomputable def tensorPointEquivSelf (k : σ) (hu : algebraMap (torus σ) B (u k) = 1)
    (hv : algebraMap (torus σ) B (v k) = 0) : B ⊗[torus σ] ↥(pointIdeal k) ≃ₗ[B] B :=
  (LinearEquiv.ofBijective (tensorPointGen k)
    (Module.Invertible.bijective_of_surjective (surjective_tensorPointGen hu hv))).symm

end Evaluated

/-! ### The point ideal over a torus where the coordinate is kept -/

section Kept

variable {σ τ : Type} [Algebra (torus σ) (torus τ)]

/-- If `u_k ↦ u_j` and `v_k ↦ v_j`, then `pointIdeal k` maps into `pointIdeal j`. -/
theorem algebraMap_mem_pointIdeal {k : σ} {j : τ}
    (hu : algebraMap (torus σ) (torus τ) (u k) = u j)
    (hv : algebraMap (torus σ) (torus τ) (v k) = v j) (x : ↥(pointIdeal k)) :
    algebraMap (torus σ) (torus τ) x ∈ pointIdeal j := by
  obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.mp
    (show (x : torus σ) ∈ Ideal.span {u k - 1, v k} from x.2)
  rw [← hac, map_add, map_mul, map_mul, map_sub, map_one, hu, hv]
  exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- The multiplication map `torus τ ⊗ pointIdeal k → pointIdeal j`, `b ⊗ x ↦ b x`, when
`u_k ↦ u_j` and `v_k ↦ v_j`. -/
noncomputable def tensorPointMap {k : σ} {j : τ}
    (hu : algebraMap (torus σ) (torus τ) (u k) = u j)
    (hv : algebraMap (torus σ) (torus τ) (v k) = v j) :
    torus τ ⊗[torus σ] ↥(pointIdeal k) →ₗ[torus τ] ↥(pointIdeal j) :=
  LinearMap.codRestrict (pointIdeal j)
    (((Algebra.linearMap (torus σ) (torus τ)).comp (pointIdeal k).subtype).liftBaseChange
      (torus τ))
    (fun z => by
      induction z with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul b x =>
        rw [LinearMap.liftBaseChange_tmul]
        exact Submodule.smul_mem _ b (algebraMap_mem_pointIdeal hu hv x)
      | add z₁ z₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

/-- `tensorPointMap` sends `b ⊗ x` to `b x`. -/
theorem coe_tensorPointMap_tmul {k : σ} {j : τ}
    (hu : algebraMap (torus σ) (torus τ) (u k) = u j)
    (hv : algebraMap (torus σ) (torus τ) (v k) = v j) (b : torus τ) (x : ↥(pointIdeal k)) :
    (tensorPointMap hu hv (b ⊗ₜ x) : torus τ) = b * algebraMap (torus σ) (torus τ) x :=
  rfl

/-- The multiplication map `torus τ ⊗ pointIdeal k → pointIdeal j` is surjective: its image
contains the generators `u_j - 1` and `v_j`. -/
theorem surjective_tensorPointMap {k : σ} {j : τ}
    (hu : algebraMap (torus σ) (torus τ) (u k) = u j)
    (hv : algebraMap (torus σ) (torus τ) (v k) = v j) :
    Function.Surjective (tensorPointMap hu hv) := by
  intro y
  obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.mp
    (show (y : torus τ) ∈ Ideal.span {u j - 1, v j} from y.2)
  refine ⟨a ⊗ₜ (⟨u k - 1, u_sub_one_mem_pointIdeal k⟩ : ↥(pointIdeal k)) +
    c ⊗ₜ (⟨v k, v_mem_pointIdeal k⟩ : ↥(pointIdeal k)), Subtype.ext ?_⟩
  rw [map_add, Submodule.coe_add, coe_tensorPointMap_tmul, coe_tensorPointMap_tmul, ← hac]
  change a * algebraMap (torus σ) (torus τ) (u k - 1) + c * algebraMap (torus σ) (torus τ) (v k) =
    a * (u j - 1) + c * v j
  rw [map_sub, map_one, hu, hv]

/-- **The ideal of the point is preserved where the coordinate is kept.** If `u_k ↦ u_j` and
`v_k ↦ v_j`, then `torus τ ⊗ pointIdeal k ≃ pointIdeal j` by multiplication. -/
noncomputable def tensorPointEquiv {k : σ} {j : τ}
    (hu : algebraMap (torus σ) (torus τ) (u k) = u j)
    (hv : algebraMap (torus σ) (torus τ) (v k) = v j) :
    torus τ ⊗[torus σ] ↥(pointIdeal k) ≃ₗ[torus τ] ↥(pointIdeal j) :=
  LinearEquiv.ofBijective (tensorPointMap hu hv)
    (Module.Invertible.bijective_of_surjective (surjective_tensorPointMap hu hv))

end Kept

/-! ### Finite pieces of a direct sum -/

section Truncation

variable (R : Type*) [CommRing R] (L : ℕ → Type*) [∀ k, AddCommGroup (L k)] [∀ k, Module R (L k)]

/-- The projection of `⨁ k, L k` onto the product of its first `N` summands. -/
noncomputable def truncate (N : ℕ) : DirectSum ℕ L →ₗ[R] ((i : Fin N) → L i) :=
  LinearMap.pi fun i => DirectSum.component R ℕ L i

/-- The inclusion of the product of the first `N` summands into `⨁ k, L k`. -/
noncomputable def extend (N : ℕ) : ((i : Fin N) → L i) →ₗ[R] DirectSum ℕ L :=
  ∑ i : Fin N, (DirectSum.lof R ℕ L i).comp (LinearMap.proj i)

/-- The `k`-th component of `extend R L N y` is `y k` for `k < N` and `0` otherwise. -/
theorem component_extend (N k : ℕ) (y : (i : Fin N) → L i) :
    DirectSum.component R ℕ L k (extend R L N y) = if h : k < N then y ⟨k, h⟩ else 0 := by
  rw [extend, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin N)]
    · exact DirectSum.component.lof_self R _ _
    · intro i _ hi
      rw [DirectSum.component.of, dif_neg]
      intro hik
      exact hi (Fin.ext hik)
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [DirectSum.component.of, dif_neg]
    intro hik
    exact h (lt_of_eq_of_lt hik.symm i.2)

/-- An element of `⨁ k, L k` whose components vanish from `N` on is fixed by
`extend ∘ truncate`. -/
theorem extend_truncate (N : ℕ) (x : DirectSum ℕ L)
    (hx : ∀ k, N ≤ k → DirectSum.component R ℕ L k x = 0) :
    extend R L N (truncate R L N x) = x := by
  refine DirectSum.ext_component R fun k => ?_
  rw [component_extend]
  split_ifs with h
  · rw [truncate, LinearMap.pi_apply]
  · exact (hx k (not_lt.mp h)).symm

/-- Every element of `⨁ k, L k` is fixed by `extend ∘ truncate` in all large degrees. -/
theorem exists_extend_truncate (x : DirectSum ℕ L) :
    ∃ N₀, ∀ N, N₀ ≤ N → extend R L N (truncate R L N x) = x := by
  classical
  obtain ⟨N₀, hN₀⟩ := Finset.exists_nat_subset_range (DFinsupp.support (x : Π₀ k, L k))
  refine ⟨N₀, fun N hN => extend_truncate R L N x fun k hk => ?_⟩
  have hk' : k ∉ DFinsupp.support (x : Π₀ k, L k) := fun hmem => by
    have := Finset.mem_range.mp (hN₀ hmem)
    omega
  exact DFinsupp.notMem_support_iff.mp hk'

/-- The projection onto the first `N` summands kills the summands of index at least `N`. -/
theorem truncate_lof_of_le (N k : ℕ) (hk : N ≤ k) (y : L k) :
    truncate R L N (DirectSum.lof R ℕ L k y) = 0 := by
  funext i
  rw [truncate, LinearMap.pi_apply, DirectSum.component.of, dif_neg, Pi.zero_apply]
  intro h
  have := i.2
  omega

/-- Every element of `A ⊗ ⨁ k, L k` is fixed by the base change of `extend ∘ truncate` in all
large degrees. -/
theorem exists_baseChange_extend_truncate (A : Type*) [CommRing A] [Algebra R A]
    (z : A ⊗[R] DirectSum ℕ L) :
    ∃ N₀, ∀ N, N₀ ≤ N → (extend R L N).baseChange A ((truncate R L N).baseChange A z) = z := by
  induction z with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
    obtain ⟨N₀, h⟩ := exists_extend_truncate R L x
    exact ⟨N₀, fun N hN => by
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h N hN]⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨N₁, h₁⟩ := h₁
    obtain ⟨N₂, h₂⟩ := h₂
    exact ⟨max N₁ N₂, fun N hN => by
      rw [map_add, map_add, h₁ N (le_of_max_le_left hN), h₂ N (le_of_max_le_right hN)]⟩

/-- **A free summand in a finite piece.** Let `b` be a basis of `A ⊗ ⨁ k, L k` and `e` an
injective family of `c` of its indices. For `N` large, `A ⊗ ∏_{i < N} L i` is isomorphic to
`A ^ c × P` for a finite `A`-module `P`. -/
theorem exists_linearEquiv_pi_prod {A κ : Type*} [CommRing A] [Algebra R A]
    [∀ k, Module.Finite R (L k)] (b : Module.Basis κ A (A ⊗[R] DirectSum ℕ L))
    {c : ℕ}
    (e : Fin c → κ) (he : Function.Injective e) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ P : Submodule A (A ⊗[R] ((i : Fin N) → L i)),
      Module.Finite A P ∧ Nonempty ((A ⊗[R] ((i : Fin N) → L i)) ≃ₗ[A] (Fin c → A) × P) := by
  classical
  choose N' hN' using fun j : Fin c => exists_baseChange_extend_truncate R L A (b (e j))
  refine ⟨Finset.univ.sup N', fun N hN => ?_⟩
  have hfix : ∀ j, (extend R L N).baseChange A ((truncate R L N).baseChange A (b (e j))) =
      b (e j) := fun j => hN' j N ((Finset.le_sup (Finset.mem_univ j)).trans hN)
  let s : (Fin c → A) →ₗ[A] A ⊗[R] ((i : Fin N) → L i) :=
    ∑ j : Fin c, (LinearMap.proj j : (Fin c → A) →ₗ[A] A).smulRight
      ((truncate R L N).baseChange A (b (e j)))
  let t : (A ⊗[R] ((i : Fin N) → L i)) →ₗ[A] (Fin c → A) :=
    LinearMap.pi fun j => (b.coord (e j)).comp ((extend R L N).baseChange A)
  have hts : t ∘ₗ s = LinearMap.id := by
    refine LinearMap.ext fun a => funext fun j => ?_
    simp only [t, s, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum, map_smul, hfix,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.id_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [Finsupp.single_apply, if_neg (fun h => hij (he h)), smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  let ex := (LinearMap.exact_subtype_ker_map t).splitSurjectiveEquiv
    (Submodule.injective_subtype _) ⟨s, hts⟩
  refine ⟨LinearMap.ker t, ?_, ⟨ex.1 ≪≫ₗ LinearEquiv.prodComm A _ _⟩⟩
  refine Module.Finite.of_surjective ((LinearMap.fst A _ _).comp ex.1.toLinearMap)
    fun p => ⟨ex.1.symm (p, 0), ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.fst_apply]

end Truncation

/-! ### The sum of the ideals of the point over `torus ℕ` -/

/-- The ideal of the point in the `k`-th coordinate of `torus ℕ`, as a module. -/
abbrev pointFam (k : ℕ) : Type := ↥(pointIdeal (σ := ℕ) k)

/-- The direct sum `⨁ k, pointIdeal k` over `torus ℕ`. -/
abbrev pointSum : Type := DirectSum ℕ pointFam

/-- The product of the first `N` ideals of the point, over `torus ℕ`. -/
abbrev pointPi (N : ℕ) : Type := (i : Fin N) → pointFam (i : ℕ)

/-! ### Evaluation outside a window of coordinates -/

section Window

/-- Evaluation at the point sends `u_k` to `1`. -/
theorem evalAll_u {σ : Type} (k : σ) : evalAll σ (u k) = 1 := by
  exact lift_u _ _ _ k

/-- Evaluation at the point sends `v_k` to `0`. -/
theorem evalAll_v {σ : Type} (k : σ) : evalAll σ (v k) = 0 := by
  exact lift_v _ _ _ k

/-- The torus is a nonzero ring: it has a ring map to `ℚ`. -/
theorem nontrivial_torus (τ : Type) : Nontrivial (torus τ) :=
  (evalAll τ).toRingHom.domain_nontrivial

/-- The map `torus ℕ → torus (Fin r)` sending the coordinates `n + t`, `t < r`, to the coordinates
`t` and evaluating all other coordinates at the point `(1, 0)`. -/
noncomputable def windowMap (n r : ℕ) : torus ℕ →ₐ[ℚ] torus (Fin r) :=
  lift (fun k => if h : n ≤ k ∧ k < n + r then u ⟨k - n, Nat.sub_lt_left_of_lt_add h.1 h.2⟩
      else 1)
    (fun k => if h : n ≤ k ∧ k < n + r then v ⟨k - n, Nat.sub_lt_left_of_lt_add h.1 h.2⟩
      else 0)
    (fun k => by
      by_cases h : n ≤ k ∧ k < n + r
      · simp only [dif_pos h]
        exact u_sq_add_v_sq _
      · simp only [dif_neg h]
        ring)

/-- Outside the window, `windowMap` sends `u_k` to `1`. -/
theorem windowMap_u_of_notMem (n r k : ℕ) (h : ¬(n ≤ k ∧ k < n + r)) :
    windowMap n r (u k) = 1 := by
  simp only [windowMap, lift_u, dif_neg h]

/-- Outside the window, `windowMap` sends `v_k` to `0`. -/
theorem windowMap_v_of_notMem (n r k : ℕ) (h : ¬(n ≤ k ∧ k < n + r)) :
    windowMap n r (v k) = 0 := by
  simp only [windowMap, lift_v, dif_neg h]

/-- Inside the window, `windowMap` sends `u_k` to `u_{k - n}`. -/
theorem windowMap_u_of_mem (n r k : ℕ) (h : n ≤ k ∧ k < n + r) :
    windowMap n r (u k) = u ⟨k - n, Nat.sub_lt_left_of_lt_add h.1 h.2⟩ := by
  simp only [windowMap, lift_u, dif_pos h]

/-- Inside the window, `windowMap` sends `v_k` to `v_{k - n}`. -/
theorem windowMap_v_of_mem (n r k : ℕ) (h : n ≤ k ∧ k < n + r) :
    windowMap n r (v k) = v ⟨k - n, Nat.sub_lt_left_of_lt_add h.1 h.2⟩ := by
  simp only [windowMap, lift_v, dif_pos h]

/-- `windowMap n r` sends `u_{n + t}` to `u_t`. -/
theorem windowMap_u_add (n r : ℕ) (t : Fin r) : windowMap n r (u (n + (t : ℕ))) = u t := by
  rw [windowMap_u_of_mem n r (n + t) ⟨Nat.le_add_right n t, Nat.add_lt_add_left t.2 n⟩]
  exact congrArg u (Fin.ext (Nat.add_sub_cancel_left n (t : ℕ)))

/-- `windowMap n r` sends `v_{n + t}` to `v_t`. -/
theorem windowMap_v_add (n r : ℕ) (t : Fin r) : windowMap n r (v (n + (t : ℕ))) = v t := by
  rw [windowMap_v_of_mem n r (n + t) ⟨Nat.le_add_right n t, Nat.add_lt_add_left t.2 n⟩]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel_left n (t : ℕ)))

/-- The value at the point `((1, 0), (1, 0), …)`, as an element of `torus (Fin r)`. -/
noncomputable def evalComparison (r : ℕ) : torus ℕ →ₐ[ℚ] torus (Fin r) :=
  (Algebra.ofId ℚ (torus (Fin r))).comp (evalAll ℕ)

/-- `evalComparison r` sends `u_k` to `1`. -/
theorem evalComparison_u (r k : ℕ) : evalComparison r (u k) = 1 := by
  rw [evalComparison, AlgHom.comp_apply, evalAll_u, map_one]

/-- `evalComparison r` sends `v_k` to `0`. -/
theorem evalComparison_v (r k : ℕ) : evalComparison r (v k) = 0 := by
  rw [evalComparison, AlgHom.comp_apply, evalAll_v, map_zero]

/-- **Every element of `torus ℕ` depends on finitely many coordinates**: for `n` large,
`windowMap n r x` is the value of `x` at the point `((1, 0), (1, 0), …)`. -/
noncomputable def mkTorus (σ : Type) : MvPolynomial (σ × Fin 2) ℚ →ₐ[ℚ] torus σ :=
  Ideal.Quotient.mkₐ ℚ (relIdeal σ)

theorem exists_windowMap_eq (x : torus ℕ) :
    ∃ n, ∀ n' r, n ≤ n' → windowMap n' r x = evalComparison r x := by
  have hs : Function.Surjective (mkTorus ℕ) := Ideal.Quotient.mkₐ_surjective ℚ (relIdeal ℕ)
  obtain ⟨p, rfl⟩ := hs x
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun n' r _ => ?_⟩
    change ((windowMap n' r).comp (mkTorus ℕ)) (MvPolynomial.C a) =
      ((evalComparison r).comp (mkTorus ℕ)) (MvPolynomial.C a)
    rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C]
  | add p q hp hq =>
    obtain ⟨n₁, h₁⟩ := hp
    obtain ⟨n₂, h₂⟩ := hq
    refine ⟨max n₁ n₂, fun n' r hn' => ?_⟩
    rw [map_add, map_add, map_add, h₁ n' r (le_of_max_le_left hn'),
      h₂ n' r (le_of_max_le_right hn')]
  | mul_X p kj hp =>
    obtain ⟨n₁, h₁⟩ := hp
    obtain ⟨k, j⟩ := kj
    refine ⟨max n₁ (k + 1), fun n' r hn' => ?_⟩
    have hk : ¬(n' ≤ k ∧ k < n' + r) := fun h => by
      have := le_of_max_le_right hn'
      have := h.1
      omega
    rw [map_mul, map_mul, map_mul, h₁ n' r (le_of_max_le_left hn')]
    congr 1
    fin_cases j
    · change windowMap n' r (u k) = evalComparison r (u k)
      rw [windowMap_u_of_notMem n' r k hk, evalComparison_u]
    · change windowMap n' r (v k) = evalComparison r (v k)
      rw [windowMap_v_of_notMem n' r k hk, evalComparison_v]

end Window

/-- The finite obstruction proved by the parity of the Euler characteristic in AxiomMath/Stacks. -/
def CircleObstruction : Prop :=
  ∀ (r n : ℕ) (P' : Type) [AddCommGroup P'] [Module (torus (Fin r)) P']
    [Module.Finite (torus (Fin r)) P'],
    ¬ Nonempty (((Fin n → torus (Fin r)) × ((t : Fin r) → ↥(pointIdeal t)))
      ≃ₗ[torus (Fin r)] ((Fin (n + 1) → torus (Fin r)) × P'))

/-! ### The reduction to the Euler class -/

/-- A free summand of rank `n + 1` of the base change of `∏_{k < n + r} L_k` to a localization
`A`, transported further to `B = torus (Fin r)` along a map keeping the coordinates in
`[n, n + r)` and evaluating those below `n`, contradicts `not_nonempty_linearEquiv_idealPi`. -/
theorem false_of_linearEquiv_window (hobs : CircleObstruction) (n r : ℕ) {A : Type} [CommRing A] [Algebra (torus ℕ) A]
    [Algebra (torus ℕ) (torus (Fin r))] [Algebra A (torus (Fin r))]
    [IsScalarTower (torus ℕ) A (torus (Fin r))]
    (hu₁ : ∀ k, k < n → algebraMap (torus ℕ) (torus (Fin r)) (u k) = 1)
    (hv₁ : ∀ k, k < n → algebraMap (torus ℕ) (torus (Fin r)) (v k) = 0)
    (hu₂ : ∀ t : Fin r, algebraMap (torus ℕ) (torus (Fin r)) (u (n + (t : ℕ))) = u t)
    (hv₂ : ∀ t : Fin r, algebraMap (torus ℕ) (torus (Fin r)) (v (n + (t : ℕ))) = v t)
    (P : Submodule A (A ⊗[torus ℕ] pointPi (n + r))) [Module.Finite A P]
    (eP : (A ⊗[torus ℕ] pointPi (n + r)) ≃ₗ[A] (Fin (n + 1) → A) × P) : False := by
  let e₁ : (torus (Fin r) ⊗[torus ℕ] pointPi (n + r)) ≃ₗ[torus (Fin r)]
      (Fin (n + 1) → torus (Fin r)) × (torus (Fin r) ⊗[A] P) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (torus ℕ) A (torus (Fin r))
        (torus (Fin r)) (pointPi (n + r))).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (torus (Fin r)) (torus (Fin r)))
        eP ≪≫ₗ
      TensorProduct.prodRight A (torus (Fin r)) (torus (Fin r)) (Fin (n + 1) → A) P ≪≫ₗ
      LinearEquiv.prodCongr
        (TensorProduct.piScalarRight A (torus (Fin r)) (torus (Fin r)) (Fin (n + 1)))
        (LinearEquiv.refl _ _)
  let f₁ := TensorProduct.piRight (torus ℕ) (torus (Fin r)) (torus (Fin r))
    (fun i : Fin (n + r) => pointFam (i : ℕ))
  let f₂ := (LinearEquiv.piCongrLeft (torus (Fin r))
    (fun i : Fin (n + r) => torus (Fin r) ⊗[torus ℕ] pointFam (i : ℕ)) finSumFinEquiv).symm
  let f₃ := LinearEquiv.sumPiEquivProdPi (torus (Fin r)) (Fin n) (Fin r)
    (fun s => torus (Fin r) ⊗[torus ℕ] pointFam ((finSumFinEquiv s : Fin (n + r)) : ℕ))
  let f₄ : ((s : Fin n) →
        torus (Fin r) ⊗[torus ℕ] pointFam ((finSumFinEquiv (Sum.inl s) : Fin (n + r)) : ℕ))
      ≃ₗ[torus (Fin r)] (Fin n → torus (Fin r)) :=
    LinearEquiv.piCongrRight fun s => tensorPointEquivSelf _ (hu₁ _ s.2) (hv₁ _ s.2)
  let f₅ : ((t : Fin r) →
        torus (Fin r) ⊗[torus ℕ] pointFam ((finSumFinEquiv (Sum.inr t) : Fin (n + r)) : ℕ))
      ≃ₗ[torus (Fin r)] ((t : Fin r) → ↥(pointIdeal t)) :=
    LinearEquiv.piCongrRight fun t => tensorPointEquiv (hu₂ t) (hv₂ t)
  let e₂ : (torus (Fin r) ⊗[torus ℕ] pointPi (n + r)) ≃ₗ[torus (Fin r)]
      (Fin n → torus (Fin r)) × ((t : Fin r) → ↥(pointIdeal t)) :=
    f₁ ≪≫ₗ f₂ ≪≫ₗ f₃ ≪≫ₗ f₄.prodCongr f₅
  exact hobs r n (torus (Fin r) ⊗[A] P) ⟨e₂.symm ≪≫ₗ e₁⟩

/-- If the composite `A ⊗ ⨁ k, L_k → A ⊗ ∏_{k < N} L_k → A ⊗ ⨁ k, L_k` is the identity, then
`L_N ⊗ B = 0` for every `A`-algebra `B`; this is impossible when `u_N ↦ 1` and `v_N ↦ 0` in a
nonzero `B`. -/
theorem false_of_comp_eq_id {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    [Algebra (torus ℕ) A] [Algebra (torus ℕ) B] [Algebra A B] [IsScalarTower (torus ℕ) A B]
    (N : ℕ)
    (hid : ((extend (torus ℕ) pointFam N).baseChange A).comp
      ((truncate (torus ℕ) pointFam N).baseChange A) = LinearMap.id)
    (hu : algebraMap (torus ℕ) B (u N) = 1) (hv : algebraMap (torus ℕ) B (v N) = 0) : False := by
  have hz : (1 : A) ⊗ₜ[torus ℕ]
      DirectSum.lof (torus ℕ) ℕ pointFam N ⟨v N, v_mem_pointIdeal N⟩ = 0 := by
    have h := LinearMap.congr_fun hid
      ((1 : A) ⊗ₜ[torus ℕ] DirectSum.lof (torus ℕ) ℕ pointFam N ⟨v N, v_mem_pointIdeal N⟩)
    rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, truncate_lof_of_le (torus ℕ) pointFam N N le_rfl, map_zero,
      TensorProduct.tmul_zero] at h
    exact h.symm
  let θ : A ⊗[torus ℕ] pointSum →ₗ[torus ℕ] B ⊗[torus ℕ] pointFam N :=
    TensorProduct.map (IsScalarTower.toAlgHom (torus ℕ) A B).toLinearMap
      (DirectSum.component (torus ℕ) ℕ pointFam N)
  have h₁ : θ ((1 : A) ⊗ₜ[torus ℕ]
      DirectSum.lof (torus ℕ) ℕ pointFam N ⟨v N, v_mem_pointIdeal N⟩) =
      (1 : B) ⊗ₜ[torus ℕ] (⟨v N, v_mem_pointIdeal N⟩ : pointFam N) := by
    simp only [θ, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
      DirectSum.component.lof_self]
  rw [hz, map_zero] at h₁
  have hinj := (Module.Invertible.bijective_of_surjective
    (surjective_tensorPointGen (B := B) hu hv)).injective
  have h₂ : tensorPointGen (B := B) N 1 = tensorPointGen (B := B) N 0 := by
    rw [map_zero, tensorPointGen, LinearMap.toSpanSingleton_apply_one]
    exact h₁.symm
  exact one_ne_zero (hinj h₂)

/-- A localization `(torus ℕ)_g` with `g(P) ≠ 0` over which `⨁ k, L_k` has a finite basis does
not exist. -/
theorem false_of_finite_basis (n : ℕ) (g : torus ℕ) (hg : IsUnit (windowMap n 0 g)) {κ : Type}
    [Finite κ]
    (b : Module.Basis κ (Localization.Away g) (Localization.Away g ⊗[torus ℕ] pointSum)) :
    False := by
  classical
  have := Fintype.ofFinite κ
  choose N' hN' using fun j =>
    exists_baseChange_extend_truncate (torus ℕ) pointFam (Localization.Away g) (b j)
  obtain ⟨N, hN, hnN⟩ : ∃ N, Finset.univ.sup N' ≤ N ∧ n ≤ N :=
    ⟨Finset.univ.sup N' + n, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hid : ((extend (torus ℕ) pointFam N).baseChange (Localization.Away g)).comp
      ((truncate (torus ℕ) pointFam N).baseChange (Localization.Away g)) = LinearMap.id :=
    b.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      exact hN' j N ((Finset.le_sup (Finset.mem_univ j)).trans hN)
  let : Algebra (torus ℕ) (torus (Fin 0)) := (windowMap n 0).toRingHom.toAlgebra
  let : Algebra (Localization.Away g) (torus (Fin 0)) :=
    (IsLocalization.Away.lift (S := Localization.Away g) g
      (g := algebraMap (torus ℕ) (torus (Fin 0))) hg).toAlgebra
  have : IsScalarTower (torus ℕ) (Localization.Away g) (torus (Fin 0)) :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := Localization.Away g) g
      (g := algebraMap (torus ℕ) (torus (Fin 0))) hg).symm
  have := nontrivial_torus (Fin 0)
  exact false_of_comp_eq_id (A := Localization.Away g) (B := torus (Fin 0)) N hid
    (windowMap_u_of_notMem n 0 N fun h => absurd h.2 (by omega))
    (windowMap_v_of_notMem n 0 N fun h => absurd h.2 (by omega))

/-- The reduction step: a free summand of rank `n + 1` of the base change of `∏_{k < n + r} L_k`
to `(torus ℕ)_g`, where `windowMap n r g` is a unit, does not exist. -/
theorem false_of_window (hobs : CircleObstruction) (n r : ℕ) (g : torus ℕ) (hg : IsUnit (windowMap n r g))
    (P : Submodule (Localization.Away g) (Localization.Away g ⊗[torus ℕ] pointPi (n + r)))
    [Module.Finite (Localization.Away g) P]
    (eP : (Localization.Away g ⊗[torus ℕ] pointPi (n + r)) ≃ₗ[Localization.Away g]
      (Fin (n + 1) → Localization.Away g) × P) : False := by
  let : Algebra (torus ℕ) (torus (Fin r)) := (windowMap n r).toRingHom.toAlgebra
  let : Algebra (Localization.Away g) (torus (Fin r)) :=
    (IsLocalization.Away.lift (S := Localization.Away g) g
      (g := algebraMap (torus ℕ) (torus (Fin r))) hg).toAlgebra
  have : IsScalarTower (torus ℕ) (Localization.Away g) (torus (Fin r)) :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := Localization.Away g) g
      (g := algebraMap (torus ℕ) (torus (Fin r))) hg).symm
  exact false_of_linearEquiv_window hobs n r
    (fun k hk => windowMap_u_of_notMem n r k fun h => absurd h.1 (by omega))
    (fun k hk => windowMap_v_of_notMem n r k fun h => absurd h.1 (by omega))
    (fun t => windowMap_u_add n r t) (fun t => windowMap_v_add n r t) P eP

/-- **The direct sum of the ideals of the points is not locally free.** -/
theorem not_isLocallyFree_pointSum_of_obstruction (hobs : CircleObstruction) :
    ¬ OMA.S_mo_155224.Module.IsZariskiLocallyFree (torus ℕ) pointSum := by
  rintro ⟨ι, f, hspan, hfree⟩
  obtain ⟨i, hi⟩ : ∃ i, evalAll ℕ (f i) ≠ 0 := by
    by_contra h
    push Not at h
    have hle : Ideal.span (Set.range f) ≤ RingHom.ker (evalAll ℕ) :=
      Ideal.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        exact RingHom.mem_ker.mpr (h j))
    rw [hspan] at hle
    have h₁ : evalAll ℕ 1 = 0 := RingHom.mem_ker.mp (hle Submodule.mem_top)
    rw [map_one] at h₁
    exact one_ne_zero h₁
  obtain ⟨n, hn⟩ := exists_windowMap_eq (f i)
  have hunit : ∀ r, IsUnit (windowMap n r (f i)) := fun r => by
    rw [hn n r le_rfl]
    exact (Ne.isUnit hi).map (Algebra.ofId ℚ (torus (Fin r)))
  have : Module.Free (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) pointSum) := hfree i
  have hbase := (IsLocalizedModule.isBaseChange (Submonoid.powers (f i))
    (Localization.Away (f i)) (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) pointSum)).equiv
  have : Module.Free (Localization.Away (f i)) (Localization.Away (f i) ⊗[torus ℕ] pointSum) :=
    Module.Free.of_equiv hbase.symm
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Module.Free.ChooseBasisIndex (Localization.Away (f i))
      (Localization.Away (f i) ⊗[torus ℕ] pointSum), Function.Injective e := by
    by_cases hκ : Finite (Module.Free.ChooseBasisIndex (Localization.Away (f i))
      (Localization.Away (f i) ⊗[torus ℕ] pointSum))
    · have := hκ
      exact (false_of_finite_basis n (f i) (hunit 0) (Module.Free.chooseBasis _ _)).elim
    · have := not_finite_iff_infinite.mp hκ
      exact ⟨fun j => Infinite.natEmbedding _ j,
        (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩
  obtain ⟨N₀, hN₀⟩ := exists_linearEquiv_pi_prod (torus ℕ) pointFam
    (Module.Free.chooseBasis (Localization.Away (f i))
      (Localization.Away (f i) ⊗[torus ℕ] pointSum)) e he
  obtain ⟨P, hP, ⟨eP⟩⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have := hP
  exact false_of_window hobs n N₀ (f i) (hunit N₀) P eP

end Stacks.Examples.CircleTorus


open scoped TensorProduct
open OMA.S_mo_155224
open TensorProduct.AlgebraTensorModule

namespace Worker6Mo155224

universe u v

private theorem pullback_free_tensor {A' A M' M L' L : Type*}
    [CommRing A'] [CommRing A] [CommRing L'] [CommRing L] [Algebra A' L'] [Algebra A L]
    [AddCommGroup M'] [Module A' M'] [AddCommGroup M] [Module A M]
    (eA : A' ≃+* A) (eM : M' ≃+ M)
    (hem : ∀ (r : A') (m : M'), eM (r • m) = eA r • eM m)
    (S' : Submonoid A') (S : Submonoid A) (hS : S'.map eA = S)
    [IsLocalization S' L'] [IsLocalization S L] [Module.Free L' (L' ⊗[A'] M')] :
    Module.Free L (L ⊗[A] M) := by
  let : Algebra A' A := eA.toRingHom.toAlgebra
  let : Module A' M := Module.compHom M eA.toRingHom
  let : IsScalarTower A' A M := ⟨fun x y m => mul_smul (eA x) y m⟩
  let : Algebra A' L := ((algebraMap A L).comp eA.toRingHom).toAlgebra
  let : IsScalarTower A' A L := IsScalarTower.of_algebraMap_eq' (R := A') (S := A) (A := L) rfl
  let : IsLocalization S' L := IsLocalization.of_ringEquiv_left eA hS (fun _ => rfl)
  let eL : L' ≃ₐ[A'] L := IsLocalization.algEquiv S' L' L
  let : Algebra L' L := eL.toRingHom.toAlgebra
  let : IsScalarTower A' L' L :=
    IsScalarTower.of_algebraMap_eq (R := A') (S := L') (A := L) (fun x => (eL.commutes x).symm)
  let : Module.Free L (L ⊗[L'] (L' ⊗[A'] M')) := inferInstance
  let : Module.Free L (L ⊗[A'] M') := Module.Free.of_equiv (cancelBaseChange A' L' L L M')
  let e₁ : M' ≃ₗ[A'] M := { toAddEquiv := eM, map_smul' := hem }
  let e₂ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) e₁
  let : TensorProduct.CompatibleSMul A' A L M := by
    constructor
    intro r t m
    have h₁ : eA.symm r • t = r • t := by
      rw [Algebra.smul_def (eA.symm r), Algebra.smul_def r]
      congr 1
      change algebraMap A L (eA (eA.symm r)) = algebraMap A L r
      rw [eA.apply_symm_apply]
    have h₂ : eA.symm r • m = r • m := by
      change eA (eA.symm r) • m = r • m
      rw [eA.apply_symm_apply]
    rw [← h₁, ← h₂]
    exact TensorProduct.smul_tmul (eA.symm r) t m
  let e₃ := TensorProduct.equivOfCompatibleSMul A A' L L M
  exact Module.Free.of_equiv (e₂.trans e₃)

private theorem pullback_locally_free {A' A M' M : Type*}
    [CommRing A'] [CommRing A] [AddCommGroup M'] [Module A' M']
    [AddCommGroup M] [Module A M] (eA : A' ≃+* A)
    (eM : M' ≃+ M)
    (hem : ∀ (r : A') (m : M'), eM (r • m) = eA r • eM m)
    (h : Module.IsZariskiLocallyFree A' M') : Module.IsZariskiLocallyFree A M := by
  obtain ⟨n, s, hspan, hfree⟩ := h
  refine ⟨n, eA ∘ s, ?_, ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span, hspan, Ideal.map_top]
  · intro i
    let g := s i
    let a := eA g
    let L := Localization.Away a
    let L' := Localization.Away g
    let f' := LocalizedModule.mkLinearMap (Submonoid.powers g) M'
    let e' := (IsLocalizedModule.isBaseChange (Submonoid.powers g) L' f').equiv
    let := hfree i
    let : Module.Free L' (L' ⊗[A'] M') := Module.Free.of_equiv e'.symm
    have hpow : (Submonoid.powers g).map eA = Submonoid.powers a :=
      Submonoid.map_powers eA.toMonoidHom g
    let : Module.Free L (L ⊗[A] M) :=
      pullback_free_tensor (L' := L') (L := L) eA eM hem _ _ hpow
    let e := (IsLocalizedModule.isBaseChange (Submonoid.powers a) L
      (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).equiv
    change Module.Free L (LocalizedModule.Away a M)
    exact Module.Free.of_equiv (σ := RingHom.id L) (σ' := RingHom.id L) e

theorem disproof_of_small_counterexample {A B M : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Nontrivial B] [Module.Free A B] [Algebra.FinitePresentation A B]
    [AddCommGroup M] [Module A M] [Module.Free B (B ⊗[A] M)]
    (hnot : ¬ Module.IsZariskiLocallyFree A M) :
    ¬ (type_of% @OMA.S_mo_155224.main.{u,v}) := by
  intro descent
  let A' := ULift.{u} A
  let B' := ULift.{u} B
  let M' := ULift.{v} M
  let eA : A' ≃+* A := ULift.ringEquiv
  let eB : B' ≃+* B := ULift.ringEquiv
  let : Algebra A' B' := ULift.algebra' A B'
  let : Algebra B B' := ULift.algebra
  let : SMulCommClass A' B B' := ⟨fun a b x => by simp only [Algebra.smul_def, mul_left_comm]⟩
  let : RingHomInvPair eA.toRingHom eA.symm.toRingHom := RingHomInvPair.of_ringEquiv eA
  let : RingHomInvPair eA.symm.toRingHom eA.toRingHom := RingHomInvPair.of_ringEquiv_symm eA
  let : RingHomInvPair eB.toRingHom eB.symm.toRingHom := RingHomInvPair.of_ringEquiv eB
  let : RingHomInvPair eB.symm.toRingHom eB.toRingHom := RingHomInvPair.of_ringEquiv_symm eB
  let e : LinearEquiv eA.symm.toRingHom (σ' := eA.toRingHom) B B' :=
    { toAddEquiv := (AddEquiv.ulift : B' ≃+ B).symm
      map_smul' := fun _ _ => rfl }
  let : Module.Free A' B' := Module.Free.of_equiv (σ' := eA.toRingHom) e
  let : Module.FaithfullyFlat A' B' := inferInstance
  let : Algebra.FinitePresentation A' B' := by
    apply (RingHom.finitePresentation_algebraMap (A := A') (B := B')).mp
    change (eB.symm.toRingHom.comp ((algebraMap A B).comp eA.toRingHom)).FinitePresentation
    have hAB : (algebraMap A B).FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
    exact (RingHom.FinitePresentation.of_bijective eB.symm.bijective).comp
      (hAB.comp (RingHom.FinitePresentation.of_bijective eA.bijective))
  let t₀ : (B ⊗[A] M) ≃ₗ[B] ULift.{0} (B ⊗[A] M) := ULift.moduleEquiv.symm
  let t : (B ⊗[A] M) ≃ₗ[B] (B' ⊗[A'] M') :=
    t₀.trans (TensorProduct.AlgebraTensorModule.uliftEquiv A B B M)
  let et : LinearEquiv eB.symm.toRingHom (σ' := eB.toRingHom) (B ⊗[A] M) (B' ⊗[A'] M') :=
    { toAddEquiv := t.toAddEquiv
      map_smul' := fun b x => by
        change t (b • x) = b • t x
        exact map_smul t b x }
  exact hnot (pullback_locally_free eA (AddEquiv.ulift : M' ≃+ M) (fun _ _ => rfl)
    (descent A' B' M' (Module.Free.of_equiv (σ' := eB.toRingHom) et)))


end Worker6Mo155224

namespace Stacks.Examples.CircleTorus

open Worker6Mo155224

/-- The polarity and universes of the published statement follow from the finite circle obstruction. -/
theorem disproof_of_obstruction (h : CircleObstruction) :
    ¬ (type_of% @OMA.S_mo_155224.main) := by
  let A := torus ℕ
  let B := Quadratic A
  let := nontrivial_torus ℕ
  let : Nontrivial B := quadratic_nontrivial A
  let : Module.Free A B := (quadratic_monic A).free_adjoinRoot
  obtain ⟨_, hfp, hfree⟩ := quadratic_trivializes_circle_sum
    (A := A) u v u_sq_add_v_sq u_sub_one_mem_nonZeroDivisors
  let := hfp
  have : Module.Free B (B ⊗[A] pointSum) := hfree
  exact disproof_of_small_counterexample (A := A) (B := B) (M := pointSum)
    (not_isLocallyFree_pointSum_of_obstruction h)

end Stacks.Examples.CircleTorus


section Worker3FiniteCircle
open scoped TensorProduct nonZeroDivisors Pointwise
namespace Stacks.Examples.CircleTorus
variable {σ : Type}

/-- **Tensoring with an ideal whose square is principal.** Let `I` be a flat ideal of `R` with
`I * I = (a)`, and let `Q` be an `R`-module on which `a` acts injectively. Then the
multiplication map `I ⊗[R] Q → Q` is injective. -/
theorem injective_lid_comp_rTensor_subtype {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] (I : Ideal R) [Module.Flat R I] {a : R} (hI : I * I = Ideal.span {a})
    (ha : ∀ q : Q, a • q = 0 → q = 0) :
    Function.Injective
      ((TensorProduct.lid R Q).toLinearMap ∘ₗ (Submodule.subtype I).rTensor Q) := by
  let m : I ⊗[R] Q →ₗ[R] Q :=
    (TensorProduct.lid R Q).toLinearMap ∘ₗ (Submodule.subtype I).rTensor Q
  have hm : ∀ (y : I) (q : Q), m (y ⊗ₜ[R] q) = (y : R) • q := fun y q => by simp [m]
  have haI : a ∈ I :=
    Ideal.mul_le_right (show a ∈ I * I by rw [hI]; exact Ideal.mem_span_singleton_self a)
  have key : ∀ x : I ⊗[R] Q, ∀ b ∈ I,
      ∃ z : Q, b • x = (⟨a, haI⟩ : I) ⊗ₜ[R] z ∧ a • z = b • m x := by
    intro x b hb
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul y q =>
      have hby : b * (y : R) ∈ Ideal.span {a} := by
        rw [← hI]; exact Ideal.mul_mem_mul hb y.2
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hby
      refine ⟨c • q, ?_, ?_⟩
      · have hy : b • y = c • (⟨a, haI⟩ : I) :=
          Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; exact hc.symm)
        rw [TensorProduct.smul_tmul', hy, TensorProduct.smul_tmul]
      · rw [hm, smul_smul, smul_smul, mul_comm a c, hc]
    | add x x' hx hx' =>
      obtain ⟨z, hz1, hz2⟩ := hx
      obtain ⟨z', hz1', hz2'⟩ := hx'
      exact ⟨z + z', by rw [smul_add, hz1, hz1', TensorProduct.tmul_add], by
        rw [smul_add, hz2, hz2', map_add, smul_add]⟩
  have hreg : Function.Injective ((LinearMap.lsmul R Q a).lTensor I) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (fun q q' hqq' =>
      sub_eq_zero.mp (ha _ (by rw [smul_sub, sub_eq_zero]; exact hqq')))
  have hg : ∀ x : I ⊗[R] Q, (LinearMap.lsmul R Q a).lTensor I x = a • x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y q => rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul]
    | add x x' hx hx' => rw [map_add, hx, hx', smul_add]
  refine (injective_iff_map_eq_zero m).mpr fun x hx => ?_
  obtain ⟨z, hz1, hz2⟩ := key x a haI
  rw [hx, smul_zero] at hz2
  rw [ha z hz2, TensorProduct.tmul_zero, ← hg] at hz1
  exact hreg (hz1.trans (map_zero _).symm)

/-! ### Evaluation at the point -/

section EvalAt

variable (S : Set σ) [DecidablePred (· ∈ S)]

/-- Evaluation of the coordinates indexed by `S` at the point `(1, 0)`: the map
`torus σ → torus (σ ∖ S)` with `u j ↦ 1`, `v j ↦ 0` for `j ∈ S` and `u j ↦ u j`, `v j ↦ v j`
otherwise. -/
noncomputable def evalAt : torus σ →ₐ[ℚ] torus {j : σ // j ∉ S} :=
  lift (fun j => if h : j ∈ S then 1 else u ⟨j, h⟩) (fun j => if h : j ∈ S then 0 else v ⟨j, h⟩)
    (fun j => by
      by_cases h : j ∈ S
      · simp only [dif_pos h]; ring
      · simp only [dif_neg h]; exact u_sq_add_v_sq _)

variable {S}

theorem evalAt_u_of_mem {j : σ} (h : j ∈ S) : evalAt S (u j) = 1 := by
  simp only [evalAt, lift_u, dif_pos h]

theorem evalAt_v_of_mem {j : σ} (h : j ∈ S) : evalAt S (v j) = 0 := by
  simp only [evalAt, lift_v, dif_pos h]

theorem evalAt_u_of_not_mem {j : σ} (h : j ∉ S) : evalAt S (u j) = u ⟨j, h⟩ := by
  simp only [evalAt, lift_u, dif_neg h]

theorem evalAt_v_of_not_mem {j : σ} (h : j ∉ S) : evalAt S (v j) = v ⟨j, h⟩ := by
  simp only [evalAt, lift_v, dif_neg h]

variable (S)

/-- The inclusion of the remaining coordinates is a section of `evalAt S`. -/
theorem evalAt_comp_torusMap_val :
    (evalAt S).comp (torusMap (Subtype.val : {j : σ // j ∉ S} → σ)) = AlgHom.id ℚ _ := by
  refine algHom_ext (fun j => ?_) (fun j => ?_)
  · rw [AlgHom.comp_apply, torusMap_u, evalAt_u_of_not_mem j.2, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, torusMap_v, evalAt_v_of_not_mem j.2, AlgHom.id_apply]

theorem evalAt_surjective : Function.Surjective (evalAt S) := fun y =>
  ⟨torusMap Subtype.val y, by
    rw [← AlgHom.comp_apply, evalAt_comp_torusMap_val, AlgHom.id_apply]⟩

/-- **The kernel of evaluation at the point** is the sum of the ideals of the point in the
coordinates indexed by `S`. -/
theorem ker_evalAt : RingHom.ker (evalAt S) = ⨆ j ∈ S, pointIdeal j := by
  have hu : ∀ j ∈ S, u j - 1 ∈ ⨆ j ∈ S, pointIdeal j := fun j hj =>
    le_iSup₂ (f := fun j (_ : j ∈ S) => pointIdeal j) j hj (u_sub_one_mem_pointIdeal j)
  have hv : ∀ j ∈ S, v j ∈ ⨆ j ∈ S, pointIdeal j := fun j hj =>
    le_iSup₂ (f := fun j (_ : j ∈ S) => pointIdeal j) j hj (v_mem_pointIdeal j)
  apply le_antisymm
  · intro x hx
    have key : (Ideal.Quotient.mkₐ ℚ (⨆ j ∈ S, pointIdeal j)).comp
        ((torusMap (Subtype.val : {j : σ // j ∉ S} → σ)).comp (evalAt S)) =
          Ideal.Quotient.mkₐ ℚ (⨆ j ∈ S, pointIdeal j) := by
      refine algHom_ext (fun j => ?_) (fun j => ?_)
      · by_cases hj : j ∈ S
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, evalAt_u_of_mem hj, map_one, map_one,
            Ideal.Quotient.mkₐ_eq_mk]
          exact ((Ideal.Quotient.eq.mpr (hu j hj)).trans (map_one _)).symm
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, evalAt_u_of_not_mem hj, torusMap_u]
      · by_cases hj : j ∈ S
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, evalAt_v_of_mem hj, map_zero, map_zero,
            Ideal.Quotient.mkₐ_eq_mk]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hv j hj)).symm
        · rw [AlgHom.comp_apply, AlgHom.comp_apply, evalAt_v_of_not_mem hj, torusMap_v]
    have h := AlgHom.congr_fun key x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero, map_zero,
      Ideal.Quotient.mkₐ_eq_mk] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · refine iSup₂_le fun j hj => ?_
    rw [pointIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨RingHom.mem_ker.mpr (by rw [map_sub, map_one, evalAt_u_of_mem hj, sub_self]),
      RingHom.mem_ker.mpr (evalAt_v_of_mem hj)⟩

end EvalAt

end Stacks.Examples.CircleTorus
end Worker3FiniteCircle

end Worker3FiniteCircleKernel

section Worker3CircleSaturation

open scoped TensorProduct nonZeroDivisors
namespace Stacks.Examples.CircleTorus

variable {σ : Type}

noncomputable def pointIdealSum (S : Set σ) : Ideal (torus σ) := ⨆ j ∈ S, pointIdeal j

/-- Imposing the point equations in selected coordinates leaves the other
point-coordinate nonzerodivisors regular. -/
theorem pointIdealSum_saturated (S : Set σ) {i : σ} (hi : i ∉ S) {x : torus σ}
    (hx : (u i - 1) * x ∈ pointIdealSum S) : x ∈ pointIdealSum S := by
  classical
  have hker : pointIdealSum S = RingHom.ker (evalAt S) := (ker_evalAt S).symm
  have hzero := (RingHom.mem_ker.mp (hker ▸ hx) :
    evalAt S ((u i - 1) * x) = 0)
  rw [map_mul, map_sub, map_one, evalAt_u_of_not_mem hi] at hzero
  let index : {j : σ // j ∉ S} := ⟨i, hi⟩
  have hreg : u index - 1 ∈ nonZeroDivisors (torus {j : σ // j ∉ S}) :=
    u_sub_one_mem_nonZeroDivisors index
  have hxzero : evalAt S x = 0 :=
    (mem_nonZeroDivisors_iff_left.mp hreg) (evalAt S x) hzero
  exact hker.symm ▸ RingHom.mem_ker.mpr hxzero


end Stacks.Examples.CircleTorus

end Worker3CircleSaturation

section Worker3CircleTensor

open scoped TensorProduct
namespace Stacks.Examples.CircleTorus

private theorem quotient_smul_regular {R : Type*} [CommRing R] (J : Ideal R) (a : R)
    (ha : ∀ x : R, a * x ∈ J → x ∈ J) :
    ∀ q : R ⧸ J, a • q = 0 → q = 0 := by
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
  apply (Submodule.Quotient.mk_eq_zero J).mpr
  apply ha
  apply (Submodule.Quotient.mk_eq_zero J).mp
  simpa only [← smul_eq_mul, Submodule.Quotient.mk_smul] using hq

variable {σ : Type}

/-- Tensoring the point ideal with the quotient in independent coordinates
preserves injectivity of its inclusion. -/
theorem injective_pointIdeal_tensor_quotient (S : Set σ) {i : σ} (hi : i ∉ S) :
    let Q := (torus σ) ⧸ pointIdealSum S
    Function.Injective
      ((TensorProduct.lid (torus σ) Q).toLinearMap ∘ₗ (pointIdeal i).subtype.rTensor Q) :=
  injective_lid_comp_rTensor_subtype (pointIdeal i) (pointIdeal_mul_self i)
    (quotient_smul_regular (pointIdealSum S) (u i - 1) fun _ hx => pointIdealSum_saturated S hi hx)

end Stacks.Examples.CircleTorus

end Worker3CircleTensor

section Worker3CircleBridge

open scoped TensorProduct
open ExteriorAlgebra
namespace Stacks.Examples.CircleTorus

/-! ### The Euler class of a product of ideals of points -/

/-- The ideal of the point in the `i`-th coordinate of `torus (Fin r)` for `i < r`, and the unit
ideal for `i ≥ r`. -/
noncomputable def pointIdeals (r i : ℕ) : Ideal (torus (Fin r)) :=
  if h : i < r then pointIdeal ⟨i, h⟩ else ⊤

/-- For `i < r`, `pointIdeals r i` is the ideal of the point in the `i`-th coordinate. -/
theorem pointIdeals_of_lt {r i : ℕ} (h : i < r) : pointIdeals r i = pointIdeal ⟨i, h⟩ :=
  dif_pos h

/-- Each `pointIdeals r i` is an invertible module. -/
instance invertible_pointIdeals (r i : ℕ) :
    Module.Invertible (torus (Fin r)) (pointIdeals r i) := by
  by_cases h : i < r
  · rw [pointIdeals_of_lt h]
    infer_instance
  · rw [pointIdeals, dif_neg h]
    exact Module.Invertible.congr
      (Submodule.topEquiv : (⊤ : Ideal (torus (Fin r))) ≃ₗ[torus (Fin r)] torus (Fin r)).symm

/-- `I 0 ⊔ ⋯ ⊔ I (j - 1) ≤ X` if and only if `I i ≤ X` for all `i < j`. -/
theorem partialSup_le_iff {B : Type*} [CommRing B] (I : ℕ → Ideal B) (X : Ideal B) :
    ∀ j, ModTwoInvariant.partialSup I j ≤ X ↔ ∀ i < j, I i ≤ X
  | 0 => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => bot_le⟩
  | j + 1 => by
    change ModTwoInvariant.partialSup I j ⊔ I j ≤ X ↔ _
    rw [sup_le_iff, partialSup_le_iff I X j]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h₁ i hi
      · exact h₂
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩

/-- For `j ≤ r`, `I_0 + ⋯ + I_{j - 1}` is the supremum of the ideals of the point in the
coordinates below `j`. -/
theorem partialSup_pointIdeals (r j : ℕ) (hj : j ≤ r) :
    ModTwoInvariant.partialSup (pointIdeals r) j =
      ⨆ j' ∈ {j' : Fin r | (j' : ℕ) < j}, pointIdeal j' := by
  apply le_antisymm
  · refine (partialSup_le_iff _ _ j).mpr fun i hi => ?_
    have hir : i < r := lt_of_lt_of_le hi hj
    rw [pointIdeals_of_lt hir]
    exact le_iSup₂ (f := fun (j' : Fin r) (_ : j' ∈ {j' : Fin r | (j' : ℕ) < j}) =>
      pointIdeal j') ⟨i, hir⟩ hi
  · refine iSup₂_le fun j' hj' => ?_
    have h := (partialSup_le_iff (pointIdeals r) _ j).mp le_rfl (j' : ℕ) hj'
    rwa [pointIdeals_of_lt j'.2] at h

/-- The multiplication maps `I_j ⊗ (B ⧸ (I_0 + ⋯ + I_{j - 1})) → B ⧸ (I_0 + ⋯ + I_{j - 1})` are
injective for `j < r`. -/
theorem injective_mulMap_pointIdeals (r j : ℕ) (hj : j < r) :
    Function.Injective (ModTwoInvariant.mulMap (pointIdeals r) j) := by
  have hS : (⟨j, hj⟩ : Fin r) ∉ {j' : Fin r | (j' : ℕ) < j} := fun h => lt_irrefl j h
  have key := injective_pointIdeal_tensor_quotient {j' : Fin r | (j' : ℕ) < j} hS
  have hmul : ModTwoInvariant.mulMap (pointIdeals r) j =
      (TensorProduct.lid (torus (Fin r))
          (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) j)).toLinearMap ∘ₗ
        (pointIdeals r j).subtype.rTensor
          (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) j) :=
    TensorProduct.ext' fun x y => by
      simp only [ModTwoInvariant.mulMap, TensorProduct.lift.tmul, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.lsmul_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  let InjectiveMul (I J : Ideal (torus (Fin r))) : Prop :=
    Function.Injective ((TensorProduct.lid (torus (Fin r)) (torus (Fin r) ⧸ J)).toLinearMap ∘ₗ
      I.subtype.rTensor (torus (Fin r) ⧸ J))
  have hI : pointIdeals r j = pointIdeal (⟨j, hj⟩ : Fin r) := pointIdeals_of_lt hj
  have hJ : ModTwoInvariant.partialSup (pointIdeals r) j =
      pointIdealSum {j' : Fin r | (j' : ℕ) < j} := partialSup_pointIdeals r j hj.le
  have hmulInj : InjectiveMul (pointIdeals r j) (ModTwoInvariant.partialSup (pointIdeals r) j) :=
    (congrArg₂ InjectiveMul hI hJ).mpr key
  rw [hmul]
  exact hmulInj

/-- **The Euler class contradiction.** Let `φ` be a mod-two invariant of `torus (Fin r)`-modules
with `φ (B ⧸ (I_0 + ⋯ + I_{r - 1})) = 1`. Then there is no isomorphism
`B^n × (I_0 × ⋯ × I_{r - 1}) ≃ B^{n + 1} × P'` with `P'` finite. -/
theorem not_nonempty_linearEquiv_idealPi_of_eq_one {r : ℕ} (φ : ModTwoInvariant (torus (Fin r)))
    (hφ : φ.toFun (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r) = 1) (n : ℕ)
    (P' : Type) [AddCommGroup P'] [Module (torus (Fin r)) P'] [Module.Finite (torus (Fin r)) P'] :
    ¬ Nonempty (((Fin n → torus (Fin r)) × ModTwoInvariant.idealPi (pointIdeals r) r)
      ≃ₗ[torus (Fin r)] ((Fin (n + 1) → torus (Fin r)) × P')) := by
  rintro ⟨e⟩
  obtain ⟨N₀, hN₀⟩ := exists_subsingleton_exteriorPower (torus (Fin r)) P'
  have h₁ := φ.sum_eulerSeq_eq_zero n (N₀ + r) (ModTwoInvariant.idealPi (pointIdeals r) r) P'
    (fun k hk => hN₀ k (le_trans (Nat.le_add_right N₀ r) hk)) e
  have hK := ModTwoInvariant.sum_exteriorPower_idealPi_tensor (pointIdeals r) φ r
    (fun j hj => injective_mulMap_pointIdeals r j hj) r le_rfl (torus (Fin r))
  have h₂ : ∑ k ∈ Finset.range (r + 1),
      φ.toFun (⋀[torus (Fin r)]^k (ModTwoInvariant.idealPi (pointIdeals r) r)) = 1 := by
    rw [← hφ, ← φ.congr' (TensorProduct.lid (torus (Fin r))
      (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r)), ← hK]
    exact Finset.sum_congr rfl fun k _ => φ.congr' (TensorProduct.rid (torus (Fin r)) _).symm
  have h₃ : ∑ k ∈ Finset.range (N₀ + r + 1),
        φ.toFun (⋀[torus (Fin r)]^k (ModTwoInvariant.idealPi (pointIdeals r) r)) =
      ∑ k ∈ Finset.range (r + 1),
        φ.toFun (⋀[torus (Fin r)]^k (ModTwoInvariant.idealPi (pointIdeals r) r)) := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_).symm
    have hrk : r < k := by
      rw [Finset.mem_range] at hk
      omega
    have := ModTwoInvariant.subsingleton_exteriorPower_idealPi (pointIdeals r) r k hrk
    exact φ.eq_zero_of_subsingleton _
  rw [h₃, h₂] at h₁
  exact one_ne_zero h₁

/-- It suffices to construct an additive mod-two invariant taking value one on the
    rational point of each finite product of circles. -/
theorem circleObstruction_of_eulerInvariant
    (h : ∀ r : ℕ, ∃ φ : ModTwoInvariant (torus (Fin r)),
      φ.toFun (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r) = 1) :
    CircleObstruction := by
  intro r n P' _ _ _ iso
  obtain ⟨φ, hφ⟩ := h r
  obtain ⟨e⟩ := iso
  let identify : ((t : Fin r) → ↥(pointIdeal t)) ≃ₗ[torus (Fin r)]
      ModTwoInvariant.idealPi (pointIdeals r) r :=
    LinearEquiv.piCongrRight fun t =>
      LinearEquiv.ofEq _ _ (pointIdeals_of_lt t.isLt).symm
  exact not_nonempty_linearEquiv_idealPi_of_eq_one φ hφ n P'
    ⟨(LinearEquiv.prodCongr (LinearEquiv.refl _ _) identify.symm).trans e⟩

/-- A mod-two Euler invariant with the prescribed value refutes the full fppf descent statement. -/
theorem disproof_of_eulerInvariant
    (h : ∀ r : ℕ, ∃ φ : ModTwoInvariant (torus (Fin r)),
      φ.toFun (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r) = 1) :
    ¬ (type_of% @OMA.S_mo_155224.main) :=
  disproof_of_obstruction (circleObstruction_of_eulerInvariant h)

end Stacks.Examples.CircleTorus

end Worker3CircleBridge

section Worker3PointResidue

namespace Stacks.Examples.CircleTorus

private noncomputable def emptyTorusEquiv (τ : Type) [IsEmpty τ] : torus τ ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofAlgHom
    (lift (fun j => isEmptyElim j) (fun j => isEmptyElim j) fun j => isEmptyElim j)
    (Algebra.ofId ℚ (torus τ)) (Subsingleton.elim _ _)
    (algHom_ext (fun j => isEmptyElim j) (fun j => isEmptyElim j))

theorem pointIdealSum_univ_eq_ker (σ : Type) :
    pointIdealSum (Set.univ : Set σ) = RingHom.ker (evalAll σ) := by
  classical
  let e : torus {j : σ // j ∉ (Set.univ : Set σ)} ≃ₐ[ℚ] ℚ :=
    haveI : IsEmpty {j : σ // j ∉ (Set.univ : Set σ)} := ⟨fun j => j.2 (Set.mem_univ _)⟩
    emptyTorusEquiv _
  have he : e.toAlgHom.comp (evalAt (Set.univ : Set σ)) = evalAll σ := by
    refine algHom_ext (fun j => ?_) (fun j => ?_)
    · rw [AlgHom.comp_apply, evalAt_u_of_mem (Set.mem_univ j), map_one, evalAll, lift_u]
    · rw [AlgHom.comp_apply, evalAt_v_of_mem (Set.mem_univ j), map_zero, evalAll, lift_v]
  change (⨆ j ∈ (Set.univ : Set σ), pointIdeal j) = RingHom.ker (evalAll σ)
  rw [← ker_evalAt, ← he]
  ext x
  simp only [RingHom.mem_ker, AlgHom.comp_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => e.injective (h.trans (map_zero e).symm)⟩

theorem partialSup_pointIdeals_eq_ker (r : ℕ) :
    ModTwoInvariant.partialSup (pointIdeals r) r = RingHom.ker (evalAll (Fin r)) := by
  rw [← pointIdealSum_univ_eq_ker, partialSup_pointIdeals r r le_rfl]
  change (⨆ (j : Fin r) (_ : (j : ℕ) < r), pointIdeal j) =
    ⨆ j ∈ (Set.univ : Set (Fin r)), pointIdeal j
  exact iSup_congr fun j => by rw [iSup_pos j.2, iSup_pos (Set.mem_univ j)]

theorem pointResidue_finrank (r : ℕ) :
    Module.finrank ℚ (torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r) = 1 := by
  rw [partialSup_pointIdeals_eq_ker]
  have hsurj : Function.Surjective (evalAll (Fin r)) := fun c =>
    ⟨algebraMap ℚ (torus (Fin r)) c,
      (AlgHom.commutes (evalAll (Fin r)) c).trans (Algebra.algebraMap_self_apply c)⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℚ)

/-- It suffices to construct an Euler invariant that agrees with dimension modulo two
    on finite-dimensional rational modules. -/
theorem disproof_of_eulerCharacter
    (h : ∀ r : ℕ, ∃ φ : ModTwoInvariant (torus (Fin r)),
      ∀ (X : Type) [AddCommGroup X] [Module (torus (Fin r)) X] [Module ℚ X]
        [IsScalarTower ℚ (torus (Fin r)) X] [Module.Finite ℚ X],
        φ.toFun X = (Module.finrank ℚ X : ZMod 2)) :
    ¬ (type_of% @OMA.S_mo_155224.main) := by
  apply disproof_of_eulerInvariant
  intro r
  obtain ⟨φ, hφ⟩ := h r
  let Q := torus (Fin r) ⧸ ModTwoInvariant.partialSup (pointIdeals r) r
  have hdim : Module.finrank ℚ Q = 1 := pointResidue_finrank r
  letI : Module.Finite ℚ Q := Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.zero_lt_one)
  exact ⟨φ, (hφ Q).trans (by rw [hdim, Nat.cast_one])⟩

end Stacks.Examples.CircleTorus

end Worker3PointResidue

open scoped TensorProduct

section Worker3EulerSource22

/- Adapted from StacksFrontier.RingTheory.NumericalPolynomial, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Numerical polynomials

A function `f : ℤ → A` taking values in an abelian group `A` is a *numerical polynomial* if there
exist a natural number `r` and elements `a₀, …, aᵣ ∈ A` such that
`f n = ∑_{i = 0}^r (n choose i) • aᵢ` for all `n ≫ 0`.

## Main definitions

* `IsNumericalPolynomial`: the predicate of being a numerical polynomial.

## Main results

* `numerical_polynomial_functorial`: if `φ : A →+ A'` is a homomorphism of abelian groups and `f`
  is a numerical polynomial, then so is `n ↦ φ (f n)`.
* `main_00JZ`: if the backward difference `n ↦ f n - f (n - 1)` is a numerical polynomial, then so
  is `f`.
-/

section


open Filter

variable {A : Type*} [AddCommGroup A]

/-- A function `f : ℤ → A` (with `A` an additive abelian group) is a
*numerical polynomial* if there exist `r : ℕ` and elements
`a : Fin (r + 1) → A` such that
`f n = ∑_{i = 0}^{r} (n choose i) • a i` holds for all sufficiently large
integers `n`. -/
def IsNumericalPolynomial (f : ℤ → A) : Prop :=
  ∃ (r : ℕ) (a : Fin (r + 1) → A), ∀ᶠ n in atTop, f n = ∑ i : Fin (r + 1), Ring.choose n i • a i

/-- Being a numerical polynomial only depends on the values of `f` for `n ≫ 0`. -/
theorem IsNumericalPolynomial.congr {f g : ℤ → A} (hf : IsNumericalPolynomial f)
    (hfg : f =ᶠ[atTop] g) : IsNumericalPolynomial g :=
  let ⟨r, a, h⟩ := hf
  ⟨r, a, hfg.symm.trans h⟩

/-- Every constant function is a numerical polynomial. -/
theorem IsNumericalPolynomial.const (c : A) : IsNumericalPolynomial (fun _ : ℤ => c) :=
  ⟨0, fun _ => c, .of_forall fun _ => by simp [Ring.choose]⟩

/-- The zero function is a numerical polynomial. -/
theorem IsNumericalPolynomial.zero : IsNumericalPolynomial (fun _ : ℤ => (0 : A)) :=
  .const 0

/-- For any tuple of coefficients `a : Fin (r + 1) → A`, the function
`n ↦ ∑_{i=0}^{r} (n choose i) • a i` is itself a numerical polynomial. -/
theorem IsNumericalPolynomial.binomial_sum (r : ℕ) (a : Fin (r + 1) → A) :
    IsNumericalPolynomial fun n : ℤ => ∑ i : Fin (r + 1), Ring.choose n i • a i :=
  ⟨r, a, .of_forall fun _ => rfl⟩

end

/-!
## Functoriality
-/

section

open Filter in
/-- `f : ℤ → A` is a numerical polynomial iff there are a degree bound `r` and coefficients
`a : Fin (r+1) → A` such that `f n = ∑ i, Ring.choose n i • a i` for all sufficiently large
integers `n`. -/
theorem isNumericalPolynomial_iff {A : Type*} [AddCommGroup A] (f : ℤ → A) :
    IsNumericalPolynomial f ↔
      ∃ (r : ℕ) (a : Fin (r + 1) → A),
        ∀ᶠ (n : ℤ) in atTop, f n = ∑ i : Fin (r + 1), Ring.choose n (i : ℕ) • a i :=
  Iff.rfl

/-- Numerical polynomials are functorial: if `φ : A →+ A'` is a homomorphism of abelian groups
and `f : ℤ → A` is a numerical polynomial, then `n ↦ φ (f n)` is a numerical polynomial valued in
`A'`. -/
theorem numerical_polynomial_functorial
    {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    (φ : A →+ A') (f : ℤ → A) (hf : IsNumericalPolynomial f) :
    IsNumericalPolynomial (fun n => φ (f n)) := by
  rw [isNumericalPolynomial_iff] at hf ⊢
  obtain ⟨r, a, hN⟩ := hf
  refine ⟨r, fun i => φ (a i), ?_⟩
  filter_upwards [hN] with n hn
  simp only [hn, map_sum, map_zsmul]

end

/-!
## Functions whose backward difference is a numerical polynomial
-/

section
/-- `f : ℤ → A` satisfies `IsNP'` if there are `m : ℕ` and `c : ℕ → A` with
`f n = ∑_{i<m} (n choose i) • c i` for all sufficiently large `n`. -/
def IsNP' {A : Type*} [AddCommGroup A] (f : ℤ → A) : Prop :=
  ∃ (m : ℕ) (c : ℕ → A), ∀ᶠ n in Filter.atTop,
    f n = ∑ i ∈ Finset.range m, Ring.choose n i • c i

/-- `IsNumericalPolynomial` agrees with its `Finset.range`-based reformulation `IsNP'`. -/
theorem isNP'_iff {A : Type*} [AddCommGroup A] (f : ℤ → A) :
    IsNumericalPolynomial f ↔ IsNP' f := by
  rw [isNumericalPolynomial_iff]
  constructor
  · rintro ⟨r, a, ha⟩
    refine ⟨r + 1, fun i => if h : i < r + 1 then a ⟨i, h⟩ else 0, ?_⟩
    filter_upwards [ha] with n hn
    rw [hn, ← Fin.sum_univ_eq_sum_range
      (fun i => Ring.choose n i • (if h : i < r + 1 then a ⟨i, h⟩ else 0)) (r + 1)]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  · rintro ⟨m, c, hc⟩
    refine ⟨m, fun i => if (i : ℕ) < m then c (i : ℕ) else 0, ?_⟩
    filter_upwards [hc] with n hn
    rw [hn, Fin.sum_univ_eq_sum_range
      (fun i => Ring.choose n i • (if i < m then c i else 0)) (m + 1), Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

/-- Closure of `IsNP'` under eventual equality. -/
theorem IsNP'.congr_eventuallyEq {A : Type*} [AddCommGroup A] {f g : ℤ → A}
    (h : f =ᶠ[Filter.atTop] g) (hg : IsNP' g) : IsNP' f := by
  obtain ⟨m, c, hc⟩ := hg
  exact ⟨m, c, by filter_upwards [h, hc] with n h1 h2 using h1.trans h2⟩

/-- A constant function is numerical (`IsNP'`). -/
theorem IsNP'.const {A : Type*} [AddCommGroup A] (c : A) :
    IsNP' (fun _ : ℤ => c) :=
  ⟨1, fun _ => c, .of_forall fun _ => by simp⟩

/-- Extend a `range`-sum to a larger `range` by padding the coefficients with
zeros. -/
theorem sum_range_pad {A : Type*} [AddCommGroup A] (n : ℤ) (c : ℕ → A)
    (m M : ℕ) (hm : m ≤ M) :
    ∑ i ∈ Finset.range m, Ring.choose n i • c i
      = ∑ i ∈ Finset.range M, Ring.choose n i • (if i < m then c i else 0) := by
  rw [← Finset.sum_subset (Finset.range_mono hm)]
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  · intro x _ hx
    simp [Nat.not_lt.mpr (not_lt.mp (Finset.mem_range.not.mp hx))]

/-- Closure of `IsNP'` under pointwise addition. -/
theorem IsNP'.add {A : Type*} [AddCommGroup A] {f g : ℤ → A}
    (hf : IsNP' f) (hg : IsNP' g) : IsNP' (fun n => f n + g n) := by
  obtain ⟨mf, cf, hcf⟩ := hf
  obtain ⟨mg, cg, hcg⟩ := hg
  refine ⟨max mf mg,
    fun i => (if i < mf then cf i else 0) + (if i < mg then cg i else 0), ?_⟩
  filter_upwards [hcf, hcg] with n h1 h2
  rw [h1, h2,
    sum_range_pad n cf mf (max mf mg) (le_max_left mf mg),
    sum_range_pad n cg mg (max mf mg) (le_max_right mf mg),
    ← Finset.sum_add_distrib]
  simp only [smul_add]

/-- Shifting the binomial index by one preserves `IsNP'`: the function
`n ↦ ∑_{i<m} (n choose (i+1)) • c i` is numerical. -/
theorem IsNP'.shift {A : Type*} [AddCommGroup A] (m : ℕ) (c : ℕ → A) :
    IsNP' (fun n => ∑ i ∈ Finset.range m, Ring.choose n (i + 1) • c i) := by
  refine ⟨m + 1, fun j => if j = 0 then 0 else c (j - 1), ?_⟩
  filter_upwards with n
  simp [Finset.sum_range_succ']

/-- The Pascal antidifference identity, summed: the backward difference (in the
upper argument) of `n ↦ ∑_{i<m} (n choose (i+1)) • c i` is
`n ↦ ∑_{i<m} (n choose i) • c i`. -/
theorem sum_pascal_diff {A : Type*} [AddCommGroup A] (n : ℤ) (m : ℕ) (c : ℕ → A) :
    (∑ i ∈ Finset.range m, Ring.choose (n + 1) (i + 1) • c i)
      - (∑ i ∈ Finset.range m, Ring.choose n (i + 1) • c i)
      = ∑ i ∈ Finset.range m, Ring.choose n i • c i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Ring.choose_succ_succ n i, add_smul]; abel

/-- If `g n = g (n - 1)` for all `n ≥ N`, then `g n = g (N - 1)` for all `n ≥ N - 1`. -/
theorem eventually_const_of_diff_zero {A : Type*} [AddCommGroup A] (g : ℤ → A)
    (N : ℤ) (h : ∀ n ≥ N, g n = g (n - 1)) :
    ∀ n ≥ N - 1, g n = g (N - 1) := by
  intro n hn
  induction n, hn using Int.leInduction with
  | base => rfl
  | succ k hk ih => rw [← ih, h (k + 1) (by omega), add_sub_cancel_right]

/-- Let `A` be an abelian group and `f : ℤ → A`. If the backward difference
`n ↦ f n - f (n - 1)` is a numerical polynomial, then so is `f`. -/
theorem main_00JZ {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (hdiff : IsNumericalPolynomial (fun n => f n - f (n - 1))) :
    IsNumericalPolynomial f := by
  rw [isNP'_iff] at hdiff ⊢
  obtain ⟨m, c, hc⟩ := hdiff
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  set g : ℤ → A := fun n => f n - ∑ i ∈ Finset.range m, Ring.choose (n + 1) (i + 1) • c i
    with hg
  have hdiffg : ∀ n ≥ N, g n = g (n - 1) := by
    intro n hn
    simp only [hg, sub_add_cancel]
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact (hN n hn).trans (sum_pascal_diff n m c).symm
  have hfeq : ∀ n ≥ N - 1, f n
      = g (N - 1) + ∑ i ∈ Finset.range m, Ring.choose (n + 1) (i + 1) • c i := by
    intro n hn
    have := eventually_const_of_diff_zero g N hdiffg n hn
    simp only [hg] at this ⊢
    rw [← this]
    abel
  refine IsNP'.congr_eventuallyEq (g := fun n => (g (N - 1))
    + ((∑ i ∈ Finset.range m, Ring.choose n i • c i)
      + (∑ i ∈ Finset.range m, Ring.choose n (i + 1) • c i))) ?_ ?_
  · exact Filter.eventually_atTop.2 ⟨N - 1, fun n hn => by
      rw [hfeq n hn, eq_add_of_sub_eq (sum_pascal_diff n m c)]⟩
  · have hbase : IsNP' (fun n => ∑ i ∈ Finset.range m, Ring.choose n i • c i) :=
      ⟨m, c, .of_forall fun _ => rfl⟩
    exact (IsNP'.const _).add (hbase.add (IsNP'.shift m c))

end


end Worker3EulerSource22

section Worker3EulerSource23

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.Basic, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# The Hilbert function of a finite graded module is a numerical polynomial

We work in commutative ring theory following the Stacks Project (Tag 00K1,
Section 10.58 "Noetherian graded rings", conventions from Section 10.56
"Graded rings"). All rings are commutative with `1`.

A *graded ring* `S` is a ring with a direct sum decomposition of its underlying
abelian group `S = ⨁_{d ≥ 0} S_d` indexed by `d ∈ ℤ_{≥ 0}` with
`S_d · S_e ⊆ S_{d+e}`; there are no nonzero elements in negative degrees
(`S_d = 0` for `d < 0`). The degree-zero part `S_0` is a subring and each `S_d`
is an `S_0`-module. The irrelevant ideal is `S_+ = ⨁_{d > 0} S_d`.

A *graded module* `M` over `S` is an `S`-module with a direct sum decomposition
`M = ⨁_{n ∈ ℤ} M_n` (indexed by *all* integers) such that
`S_d · M_n ⊆ M_{n+d}`. It is *finite* if it is finitely generated as an
`S`-module. Each `M_n` is an `S_0`-module.

`S_+` is *generated in degree 1* if `S_+` is generated as an ideal by `S_1`.

`S` is a *Noetherian graded ring* if the ring `S` is a Noetherian ring.

`K'_0(R)` is the *Grothendieck group of finite `R`-modules*: the quotient of the
free abelian group on isomorphism classes `[N]` of finite `R`-modules by the
subgroup generated by `[N] - [N'] - [N'']` for short exact sequences
`0 → N' → N → N'' → 0`.

A function `f : ℤ → A` (`A` an abelian group) is a *numerical polynomial* if
there exist `r ≥ 0` and `a_0, …, a_r ∈ A` with
`f(n) = ∑_{i=0}^r binom(n,i) · a_i` for all `n ≫ 0`, where
`binom(n,i) = n(n-1)⋯(n-i+1)/i!`.

## Main results
Let `S` be a Noetherian graded ring, `M` a finite graded `S`-module. Since `S`
is Noetherian, each `M_n` is a finite `S_0`-module, giving `φ : ℤ → K'_0(S_0)`,
`φ(n) = [M_n]`. If moreover `S_+` is generated by elements of degree `1`, then
`φ` is a numerical polynomial.

## Modeling notes

* The graded ring is modeled, following Mathlib's internal-grading convention,
  by `𝒮 : ℤ → AddSubgroup S` with `[GradedRing 𝒮]`. The `GradedRing` typeclass
  bundles `SetLike.GradedMonoid 𝒮` (giving `1 ∈ 𝒮 0`, `𝒮 i · 𝒮 j ⊆ 𝒮 (i+j)`)
  *together with* `DirectSum.Decomposition 𝒮` (the internal direct-sum
  decomposition `S = ⨁ d, 𝒮 d`), so the direct-sum decomposition of the ring is
  part of the hypotheses (cf. `DirectSum.Decomposition.isInternal`).
* We use a `ℤ`-grading on the ring and impose nonnegativity explicitly as
  `∀ d < 0, 𝒮 d = ⊥` (Definition 1). This lets the ring grading (`ℤ`) and module
  grading (`ℤ`) share the same index group so that `SetLike.GradedSMul 𝒮 ℳ`
  expresses `S_d · M_n ⊆ M_{d+n}` directly (the index action `d +ᵥ n` is `d + n`
  in `ℤ`).
* The grade-zero ring `S_0` is `↥(𝒮 0)`, automatically a `CommRing` via
  `SetLike.GradeZero.instCommRing`. The conclusion `K'_0(S_0)` is stated as
  `KPrime0 ↥(𝒮 0)`, faithfully using the degree-zero piece (not an abstract
  base ring).
* The graded `S`-module `M` is modeled, following
  `Mathlib/Algebra/Module/GradedModule.lean`, by `ℳ : ℤ → AddSubgroup M` with
  `[SetLike.GradedSMul 𝒮 ℳ]` (the action `S_d · M_n ⊆ M_{n+d}`) and
  `[DirectSum.Decomposition ℳ]` (the internal direct-sum decomposition
  `M = ⨁ n, ℳ n`). Each `↥(ℳ n)` is given its natural `↥(𝒮 0)`-module structure
  (`gradePieceModule` below).
* `S_+` generated in degree `1` (Definition 3) is encoded directly: the
  irrelevant ideal `S_+` (`irrelevantIdeal`) is generated as an ideal by `𝒮 1`.
* The generalized binomial coefficient `binom(n,i)` for `n : ℤ`, `i : ℕ` is
  `Ring.choose (n : ℤ) i : ℤ`, acting on group elements via the `ℤ`-action
  `zsmul`.
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

/-! ## The Grothendieck group `K'_0(R)` of finite modules

`Mathlib` has `Algebra.GrothendieckGroup`, but that is merely the group
completion of a commutative monoid and does *not* impose the short-exact-sequence
relations.  The Grothendieck group `K'_0(R)` of finitely generated modules is
therefore constructed by hand here. -/

/-- A bundled finitely generated `R`-module (with carrier in a fixed universe). -/
structure FinModule (R : Type u) [Ring R] where
  /-- The underlying carrier type. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]

namespace FinModule


instance {R : Type u} [Ring R] (M : FinModule R) : AddCommGroup M.carrier := M.addCommGroup
instance {R : Type u} [Ring R] (M : FinModule R) : Module R M.carrier := M.module
instance {R : Type u} [Ring R] (M : FinModule R) : Module.Finite R M.carrier := M.finite


variable (R : Type u) [Ring R]

/-- The generating relations defining `K'_0(R)`: isomorphic modules are
identified, and a short exact sequence `0 → N' → N → N'' → 0` yields the relation
`[N] - [N'] - [N''] = 0`. -/
inductive Rel : FreeAbelianGroup (FinModule R) → Prop
  |
  iso (N N' : FinModule R) (e : N.carrier ≃ₗ[R] N'.carrier) :
    Rel (FreeAbelianGroup.of N - FreeAbelianGroup.of N')
  |
  ses (N N' N'' : FinModule R) (f : N'.carrier →ₗ[R] N.carrier) (g : N.carrier →ₗ[R] N''.carrier)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    Rel (FreeAbelianGroup.of N - FreeAbelianGroup.of N' - FreeAbelianGroup.of N'')

/-- The subgroup of relations generated by `FinModule.Rel`. -/
def relSubgroup : AddSubgroup (FreeAbelianGroup (FinModule R)) :=
  AddSubgroup.closure {x | Rel R x}

end FinModule

/-- The Grothendieck group `K'_0(R)` of finite `R`-modules. -/
def KPrime0 (R : Type u) [Ring R] :=
  FreeAbelianGroup (FinModule R) ⧸ FinModule.relSubgroup R

namespace KPrime0

/-- `K'_0(R)` is an additive commutative group, inherited from the quotient. -/
instance (R : Type u) [Ring R] : AddCommGroup (KPrime0 R) := by
  unfold KPrime0; infer_instance

end KPrime0

/-- The class `[N] ∈ K'_0(R)` of a finite `R`-module. -/
def FinModule.cls {R : Type u} [Ring R] (N : FinModule R) : KPrime0 R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of N)

/-! ### Correctness statements characterizing `K'_0(R)` -/

/-- Correctness (isomorphism invariance): isomorphic finite modules have equal
classes in `K'_0(R)`. -/
theorem FinModule.cls_eq_of_linearEquiv {R : Type u} [Ring R] (N N' : FinModule R)
    (e : N.carrier ≃ₗ[R] N'.carrier) : N.cls = N'.cls := by
  change (QuotientAddGroup.mk (FreeAbelianGroup.of N) :
    FreeAbelianGroup (FinModule R) ⧸ FinModule.relSubgroup R) =
      QuotientAddGroup.mk (FreeAbelianGroup.of N')
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (FinModule.Rel.iso N N' e)

/-- Correctness (additivity): a short exact sequence `0 → N' → N → N'' → 0` of
finite `R`-modules induces `[N] = [N'] + [N'']` in `K'_0(R)`. -/
theorem FinModule.cls_add_of_ses {R : Type u} [Ring R] (N N' N'' : FinModule R)
    (f : N'.carrier →ₗ[R] N.carrier) (g : N.carrier →ₗ[R] N''.carrier) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hexact : LinearMap.range f = LinearMap.ker g) :
    N.cls = N'.cls + N''.cls := by
  let q : FreeAbelianGroup (FinModule R) →+ KPrime0 R :=
    QuotientAddGroup.mk' (FinModule.relSubgroup R)
  have hmem :
      FreeAbelianGroup.of N - (FreeAbelianGroup.of N' + FreeAbelianGroup.of N'') ∈
        FinModule.relSubgroup R := by
    rw [sub_add_eq_sub_sub]
    exact AddSubgroup.subset_closure (FinModule.Rel.ses N N' N'' f g hf hg hexact)
  change q (FreeAbelianGroup.of N) = q (FreeAbelianGroup.of N') + q (FreeAbelianGroup.of N'')
  apply sub_eq_zero.mp
  rw [← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

/-- A finite `R`-module with trivial (subsingleton) carrier has class `0` in
`K'_0(R)`: apply additivity to the short exact sequence `0 → N → N → N → 0` with
zero maps, giving `[N] = [N] + [N]`, hence `[N] = 0`. -/
theorem FinModule.cls_zero_of_subsingleton {R : Type u} [Ring R] (N : FinModule R)
    [Subsingleton N.carrier] : N.cls = 0 := by
  have h :=
    FinModule.cls_add_of_ses N N N (0 : N.carrier →ₗ[R] N.carrier) (0 : N.carrier →ₗ[R] N.carrier)
      ?_ ?_ ?_
  · have hsum : N.cls + N.cls = N.cls := h.symm
    simpa using add_right_cancel (a := N.cls) (b := N.cls) (c := 0) (by simpa using hsum)
  · intro a b _; exact Subsingleton.elim a b
  · intro a; exact ⟨0, Subsingleton.elim _ _⟩
  · ext x; simp [Subsingleton.elim x 0]

/-- Correctness (universal property — existence): for any abelian group `A`, an
additive function on finite `R`-modules (an assignment `N ↦ a N` that is
isomorphism invariant and satisfies `a N = a N' + a N''` for short exact
sequences) factors through a group homomorphism `K'_0(R) → A`. -/
theorem KPrime0.universalProperty_existence {R : Type u} [Ring R] {A : Type*} [AddCommGroup A]
    (a : FinModule R → A)
    (hiso : ∀ (N N' : FinModule R), (N.carrier ≃ₗ[R] N'.carrier) → a N = a N')
    (hses :
      ∀ (N N' N'' : FinModule R) (f : N'.carrier →ₗ[R] N.carrier)
        (g : N.carrier →ₗ[R] N''.carrier),
        Function.Injective f →
          Function.Surjective g → LinearMap.range f = LinearMap.ker g → a N = a N' + a N'') :
    ∃ φ : KPrime0 R →+ A, ∀ N : FinModule R, φ N.cls = a N := by
  -- Lift `a` to a hom out of the free abelian group.
  let F : FreeAbelianGroup (FinModule R) →+ A := FreeAbelianGroup.lift a
  -- Show the relation subgroup is contained in the kernel of `F`.
  have hker : FinModule.relSubgroup R ≤ F.ker := by
    unfold FinModule.relSubgroup
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
    cases hx with
    | iso N N' e =>
      simp only [F, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact hiso N N' e
    | ses N N' N'' f g hf hg hexact =>
      simp only [F, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [hses N N' N'' f g hf hg hexact, add_sub_cancel_left]
  -- Descend to the quotient.
  refine ⟨QuotientAddGroup.lift (FinModule.relSubgroup R) F hker, fun N => ?_⟩
  change
    QuotientAddGroup.lift (FinModule.relSubgroup R) F hker
        (QuotientAddGroup.mk (FreeAbelianGroup.of N)) =
      a N
  rw [QuotientAddGroup.lift_mk']
  simp only [F, FreeAbelianGroup.lift_apply_of]

/-- Correctness (universal property — uniqueness): a group homomorphism out of
`K'_0(R)` is determined by its values on the classes `[N]`.  Together with
`KPrime0.universalProperty_existence` this expresses that additive functions on
finite `R`-modules correspond *bijectively* to group homomorphisms
`K'_0(R) → A`. -/
theorem KPrime0.hom_ext {R : Type u} [Ring R] {A : Type*} [AddCommGroup A] (φ ψ : KPrime0 R →+ A)
    (h : ∀ N : FinModule R, φ N.cls = ψ N.cls) : φ = ψ := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (FinModule.relSubgroup R) x
  -- y : FreeAbelianGroup (FinModule R)
  have key :
    (φ.comp (QuotientAddGroup.mk' (FinModule.relSubgroup R))) =
      (ψ.comp (QuotientAddGroup.mk' (FinModule.relSubgroup R))) :=
    FreeAbelianGroup.lift_ext _ _ h
  exact DFunLike.congr_fun key y

/-! ## Numerical polynomials -/

open Filter in
/-- A function `f : ℤ → A` valued in an abelian group `A` is a *numerical
polynomial* if there exist `r : ℕ` and coefficients `a : ℕ → A` such that for all
sufficiently large `n`,
`f n = ∑_{i=0}^{r} binom(n,i) • (a i)`, where `binom(n,i) = Ring.choose n i ∈ ℤ`
is the generalized binomial coefficient `n(n-1)⋯(n-i+1)/i!`, acting via the
integer action `zsmul`. -/
def IsEventualNumericalPolynomial {A : Type*} [AddCommGroup A] (f : ℤ → A) : Prop :=
  ∃ (r : ℕ) (a : ℕ → A),
    ∀ᶠ n in atTop, f n = ∑ i ∈ Finset.range (r + 1), (Ring.choose (n : ℤ) i) • a i

/-! ### Closure properties of numerical polynomials

These two facts about numerical polynomials are purely combinatorial (they only
involve the generalized binomial coefficients `Ring.choose` and finite sums in an
abelian group) and are completely independent of the graded-ring theory.  They
are the engine that converts the inductive step's "first difference is a
numerical polynomial" conclusion into the desired statement for `φ` itself. -/

open Filter in
/-- A function that is eventually zero is a numerical polynomial (take `r = 0`,
`a ≡ 0`). This is the base-case packaging: when `M_n = 0` for `n ≫ 0`, the
Hilbert function is the zero numerical polynomial.  PROVED. -/
theorem numpoly_of_eventually_zero {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (h : ∀ᶠ n in atTop, f n = 0) : IsEventualNumericalPolynomial f := by
  refine ⟨0, (fun _ => 0), ?_⟩
  filter_upwards [h] with n hn
  simp [hn]

open Filter in
/-- A numerical polynomial plus a (pointwise eventual) constant is a numerical
polynomial: if `f` is a numerical polynomial then so is `n ↦ f n + c`, since the
constant `c` is `Ring.choose n 0 • c` (`Ring.choose n 0 = 1`).  Used to absorb the
integration constant in `numpoly_of_diff`.

PROOF STRATEGY (Mathlib-closable): given `f n = ∑_{i≤r} choose(n,i) • a i` for
`n ≫ 0`, set `a' 0 := a 0 + c` and `a' i := a i` for `i ≥ 1`; then for `n ≫ 0`,
`f n + c = ∑_{i≤r} choose(n,i) • a' i` because `choose(n,0) = 1`
(`Ring.choose_zero_right`) so the `i = 0` term picks up the extra `c`. Split the
range-sum off the `0` term with `Finset.sum_range_succ'` / `Finset.range_eq_Ico`,
or just `Finset.sum_congr` after rewriting `a'`. -/
theorem numpoly_add_const {A : Type*} [AddCommGroup A] (f : ℤ → A) (c : A)
    (hf : IsEventualNumericalPolynomial f) : IsEventualNumericalPolynomial (fun n => f n + c) := by
  obtain ⟨r, a, ha⟩ := hf
  refine ⟨r, (fun i => if i = 0 then a 0 + c else a i), ?_⟩
  filter_upwards [ha] with n hn
  rw [hn]
  rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ' _ r]
  simp only [Ring.choose_zero_right, one_zsmul, Nat.succ_ne_zero, ite_false, ite_true]
  rw [add_assoc]

/-- If `P` holds eventually, then so does `n ↦ P (n + c)`. -/
private theorem eventually_atTop_add_const {P : ℤ → Prop} (h : ∀ᶠ n in Filter.atTop, P n) (c : ℤ) :
    ∀ᶠ n in Filter.atTop, P (n + c) :=
  (Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id).eventually h

open Filter in
/-- Shifting the argument by `+1` preserves the numerical-polynomial property.
Re-expand each `Ring.choose (n+1) i` via Pascal's rule `Ring.choose_succ_succ`
(a finite triangular recombination of the coefficients). -/
theorem numpoly_shift {A : Type*} [AddCommGroup A] (p : ℤ → A)
    (h : IsEventualNumericalPolynomial p) :
    IsEventualNumericalPolynomial (fun n => p (n + 1)) := by
  obtain ⟨r, a, ha⟩ := h
  refine ⟨r, (fun j => a j + (if j < r then a (j + 1) else 0)), ?_⟩
  filter_upwards [eventually_atTop_add_const ha 1] with n hn
  rw [hn]
  have key :
    ∑ i ∈ Finset.range (r + 1), Ring.choose (n + 1) i • a i =
      (∑ j ∈ Finset.range (r + 1), Ring.choose n j • a j) +
        (∑ i ∈ Finset.range r, Ring.choose n i • a (i + 1)) := by
    rw [Finset.sum_range_succ' (fun i => Ring.choose (n + 1) i • a i) r]
    rw [Finset.sum_range_succ' (fun j => Ring.choose n j • a j) r]
    simp only [Ring.choose_zero_right, one_smul]
    rw [add_assoc, add_comm (a 0), ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Ring.choose_succ_succ n i, add_smul]; abel
  rw [key]
  rw [show
      (∑ j ∈ Finset.range (r + 1), Ring.choose n j • (a j + if j < r then a (j + 1) else 0)) =
        (∑ j ∈ Finset.range (r + 1), Ring.choose n j • a j) +
          (∑ j ∈ Finset.range (r + 1), Ring.choose n j • (if j < r then a (j + 1) else 0))
      from by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; rw [smul_add]]
  congr 1
  rw [Finset.sum_range_succ (fun j => Ring.choose n j • (if j < r then a (j + 1) else 0)) r]
  simp only [lt_irrefl, ite_false, smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [if_pos hi]

/-- Negation preserves numerical polynomials (negate the coefficient family). -/
theorem numpoly_neg {A : Type*} [AddCommGroup A] (p : ℤ → A)
    (h : IsEventualNumericalPolynomial p) : IsEventualNumericalPolynomial (fun n => -p n) := by
  obtain ⟨r, a, ha⟩ := h
  refine ⟨r, (fun j => -a j), ?_⟩
  filter_upwards [ha] with n hn
  rw [hn]
  simp only [smul_neg]
  rw [Finset.sum_neg_distrib]

/-- Pascal's rule in the form `choose (n + 1) (i + 1) - choose n (i + 1) = choose n i`. -/
private theorem choose_succ_sub_choose (n : ℤ) (i : ℕ) :
    Ring.choose (n + 1) (i + 1) - Ring.choose n (i + 1) = Ring.choose n i := by
  rw [Ring.choose_succ_succ]; abel

/-- Dropping a term past the end of a range: the `if i = k` modification is invisible
on `range m` when `m ≤ k`. -/
private theorem sum_range_smul_ite_of_le {A : Type*} [AddCommGroup A] (f : ℕ → ℤ) (a : ℕ → A)
    (x : A) {m k : ℕ} (hmk : m ≤ k) :
    ∑ i ∈ Finset.range m, f i • (if i = k then x else a i) = ∑ i ∈ Finset.range m, f i • a i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_right_iff.mpr fun h => absurd h (by have := Finset.mem_range.mp hi; omega)]

/-- Down-shift by one preserves numerical polynomials: `p` numerical ⇒ `n ↦ p (n-1)`
numerical. Analogue of `numpoly_shift` (which does `n ↦ p (n+1)`); same Pascal
`Ring.choose_succ_succ` recombination of coefficients (here in the downward direction).
Mathlib hints: `Ring.choose_succ_succ`, `Finset.sum_range_succ'`,
`tendsto_atTop_add_const_right atTop (-1)`. -/
theorem numpoly_shift_down {A : Type*} [AddCommGroup A] (p : ℤ → A)
    (h : IsEventualNumericalPolynomial p) :
    IsEventualNumericalPolynomial (fun n => p (n - 1)) := by
  obtain ⟨r, a, ha⟩ := h
  -- Key combinatorial fact: the down-shifted sum is again a range-sum, with
  -- transformed coefficients.  Proved by induction on the degree `R`, peeling the
  -- top term and using Pascal's rule `choose (n-1) (R+1) = choose n (R+1) - choose (n-1) R`.
  have key :
    ∀ (R : ℕ) (a : ℕ → A),
      ∃ c : ℕ → A,
        ∀ n : ℤ,
          ∑ i ∈ Finset.range (R + 1), Ring.choose ((n : ℤ) - 1) i • a i =
            ∑ j ∈ Finset.range (R + 1), Ring.choose (n : ℤ) j • c j := by
    intro R
    induction R with
    | zero =>
      intro a
      refine ⟨a, ?_⟩
      intro n
      simp []
    | succ R ih =>
      intro a
      -- coefficients fed to IH: same as `a` except the top one absorbs `- a (R+1)`.
      obtain ⟨c', hc'⟩ := ih (fun i => if i = R then a R - a (R + 1) else a i)
      refine ⟨fun j => if j = R + 1 then a (R + 1) else c' j, ?_⟩
      intro n
      -- peel the top term i = R+1 from the LHS
      rw [Finset.sum_range_succ (fun i => Ring.choose ((n : ℤ) - 1) i • a i) (R + 1)]
      -- Pascal: choose (n-1) (R+1) = choose n (R+1) - choose (n-1) R
      have hpascal :
        Ring.choose ((n : ℤ) - 1) (R + 1) =
          Ring.choose (n : ℤ) (R + 1) - Ring.choose ((n : ℤ) - 1) R := by
        have := choose_succ_sub_choose ((n : ℤ) - 1) R
        rw [sub_add_cancel] at this
        linarith
      rw [hpascal, sub_smul]
      -- Now LHS = (∑_{i<R+1} choose(n-1) i • a i) + (choose n (R+1) • a(R+1) - choose(n-1) R •
      -- a(R+1))
      -- rewrite the inner sum to match the IH input
      have hsum_eq :
        ∑ i ∈ Finset.range (R + 1), Ring.choose ((n : ℤ) - 1) i • a i =
          (∑ i ∈ Finset.range (R + 1),
              Ring.choose ((n : ℤ) - 1) i • (if i = R then a R - a (R + 1) else a i)) +
            Ring.choose ((n : ℤ) - 1) R • a (R + 1) := by
        rw [Finset.sum_range_succ (fun i => Ring.choose ((n : ℤ) - 1) i • a i) R]
        rw [Finset.sum_range_succ
            (fun i => Ring.choose ((n : ℤ) - 1) i • (if i = R then a R - a (R + 1) else a i)) R]
        rw [sum_range_smul_ite_of_le _ a _ le_rfl, if_pos rfl, smul_sub]
        abel
      rw [hsum_eq, hc']
      -- peel the top term j = R+1 from the RHS
      rw [Finset.sum_range_succ
          (fun j => Ring.choose (n : ℤ) j • (if j = R + 1 then a (R + 1) else c' j)) (R + 1)]
      simp only []
      rw [sum_range_smul_ite_of_le _ c' _ le_rfl]
      abel
  obtain ⟨c, hc⟩ := key r a
  refine ⟨r, c, ?_⟩
  filter_upwards [eventually_atTop_add_const ha (-1)] with n hn
  rw [← hc n]
  simpa [← sub_eq_add_neg] using hn

open Filter in
/-- The function `m ↦ ∑_{i≤r} choose(m,i+1) • b i` is a numerical polynomial: it is
literally of the required form with shifted coefficients `a 0 = 0`, `a (j+1) = b j`
(via `Finset.sum_range_succ'`). -/
theorem numpoly_succ_index {A : Type*} [AddCommGroup A] (r : ℕ) (b : ℕ → A) :
    IsEventualNumericalPolynomial
      (fun m => ∑ i ∈ Finset.range (r + 1), Ring.choose m (i + 1) • b i) := by
  refine ⟨r + 1, (fun j => if j = 0 then 0 else b (j - 1)), ?_⟩
  filter_upwards with n
  rw [Finset.sum_range_succ' (fun j => Ring.choose n j • (if j = 0 then (0 : A) else b (j - 1)))
      (r + 1)]
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, ite_true, Ring.choose_zero_right,
    smul_zero, add_zero]

open Filter in
/-- **Stacks Lemma 10.58.5 (Tag 00JV / numerical-polynomial integration).**
If the first difference `n ↦ f n - f (n-1)` is a numerical polynomial, then so is
`f`.  This is the combinatorial heart that "integrates" the inductive step.

RIGOROUS ARGUMENT.  Suppose `f n - f (n-1) = ∑_{i=0}^{r} choose(n,i) • b i` for
all `n ≥ N`.  The key binomial identity (Pascal's rule, `Ring.choose_succ_succ`
in the form `choose(n, i+1) - choose(n-1, i+1) = choose(n-1, i)`, equivalently
after re-indexing `choose(n+1,i+1) - choose(n,i+1) = choose(n,i)`) shows that the
*difference operator* `Δ` sends `n ↦ choose(n, i+1)` to `n ↦ choose(n-1, i)`.
A second application of the same identity, summed/telescoped, shows more usefully
that `Δ (n ↦ choose(n, i+1)) = (n ↦ choose(n, i))` *up to* a numerical polynomial
of strictly smaller degree; iterating, the ℤ-span of `{n ↦ choose(n,i)}_{i≤r+1}`
is closed under `Δ` and `Δ` is "upper triangular with unit shift" on this basis.
Concretely: define `g n := ∑_{i=0}^{r+1} choose(n,i) • c i` where the `c i` are
obtained by back-substitution so that `Δ g = Δ f` on `[N, ∞)` (this is a finite
upper-triangular linear system over `ℤ`, solvable because each `choose(·,i+1)` has
`Δ` equal to `choose(·,i)` plus lower terms with leading coefficient `1`).  Then
`Δ (f - g) = 0` for `n > N`, so `f - g` is eventually constant, say `= e`;
hence `f n = g n + e = ∑_{i=0}^{r+1} choose(n,i) • c i + e` for `n ≫ 0`, and
absorbing `e` into the `i = 0` coefficient via `numpoly_add_const` exhibits `f`
as a numerical polynomial of degree `≤ r+1`.

The cleanest Lean route: prove the single-step basis identity
`Ring.choose (n) (i+1) - Ring.choose (n-1) (i+1) = Ring.choose (n-1) i`
(a rearrangement of `Ring.choose_succ_succ` with `r := n-1`, `k := i`), then
induct on `r` (the degree of the difference). Natural decomposition: this lemma
should be branched into (a) the basis difference identity and (b) the telescoping
induction on `r`. -/
theorem numpoly_of_diff {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (h : IsEventualNumericalPolynomial (fun n => f n - f (n - 1))) :
    IsEventualNumericalPolynomial f := by
  -- incl. negative args; eventual/atTop quantifier benign). Mathlib-tractable,
  -- no ring theory needed.
  obtain ⟨r, b, hb⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  -- The "antiderivative": g n := ∑_{i≤r} choose(n+1,i+1) • b i.
  set g : ℤ → A := fun n => ∑ i ∈ Finset.range (r + 1), Ring.choose (n + 1) (i + 1) • b i with hg
  -- Lemma A (Pascal / discrete first difference of g).
  have hA : ∀ n : ℤ, g n - g (n - 1) = ∑ i ∈ Finset.range (r + 1), Ring.choose n i • b i := by
    intro n
    simp only [hg]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_add_cancel, ← sub_smul, choose_succ_sub_choose]
  -- `f - g` has zero first difference on `[N, ∞)`, hence is eventually constant.
  have hconst : ∀ n : ℤ, N ≤ n → f n - g n = f N - g N := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rfl
    | succ m hm
      ih =>
      have hfdiff :
        f (m + 1) - f m = ∑ i ∈ Finset.range (r + 1), Ring.choose (m + 1 : ℤ) i • b i := by
        simpa using hN (m + 1) (by omega)
      have hgdiff :
        g (m + 1) - g m = ∑ i ∈ Finset.range (r + 1), Ring.choose (m + 1 : ℤ) i • b i := by
        have := hA (m + 1)
        rwa [show (m + 1) - 1 = m by ring] at this
      have hdiff : f (m + 1) - f m = g (m + 1) - g m := by rw [hfdiff, hgdiff]
      have hstep : f (m + 1) - g (m + 1) = f m - g m := sub_eq_sub_iff_sub_eq_sub.mp hdiff
      rw [hstep, ih]
  -- `g` is a numerical polynomial (shift of `numpoly_succ_index`).
  have hg_poly : IsEventualNumericalPolynomial g := by
    have h1 := numpoly_succ_index r b
    have h2 := numpoly_shift _ h1
    convert h2 using 1
  -- Absorb the integration constant `e := f N - g N` via `numpoly_add_const`.
  set e : A := f N - g N with he
  have hfg : IsEventualNumericalPolynomial (fun n => g n + e) := numpoly_add_const g e hg_poly
  have hev : ∀ᶠ n : ℤ in atTop, f n = g n + e := by
    rw [eventually_atTop]
    refine ⟨N, ?_⟩
    intro n hn
    have hcn := hconst n hn
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp hcn
  obtain ⟨s, c, hc⟩ := hfg
  refine ⟨s, c, ?_⟩
  filter_upwards [hev, hc] with n h1 h2
  rw [h1, h2]


end Worker3EulerSource23

section Worker3EulerSource24

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.GradedPieces, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Graded pieces, the Hilbert function, and graded quotients

The `S_0`-module structure on the graded pieces `M_n`, the irrelevant ideal `S_+`,
finiteness of the graded pieces over `S_0` (Stacks Lemma 10.58.6, Tag 00K0), the Hilbert
function `hilbertFun`, the quotient grading of a graded module by a homogeneous submodule,
and the vanishing of the Hilbert function when `S_1 = 0` (the base case of the proof of
Stacks Proposition 10.58.7, Tag 00K1).
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

/-! ## Graded ring / graded module setup and the grade-zero module structure -/

section GradeZeroModule

variable {S M : Type u}
variable [CommRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M]
variable (ℳ : ℤ → AddSubgroup M)
variable [SetLike.GradedSMul 𝒮 ℳ]

/-- The natural scalar multiplication of the degree-zero ring `↥(𝒮 0)` on each
homogeneous piece `↥(ℳ n)`, coming from `S_0 · M_n ⊆ M_{0+n} = M_n`. -/
instance gradePieceSMul (n : ℤ) : SMul ↥(𝒮 0) ↥(ℳ n) where
  smul s m :=
    ⟨(s : S) • (m : M), by
      have := SetLike.GradedSMul.smul_mem s.property m.property
      simpa using this⟩

omit [GradedRing 𝒮] in
/-- The action of `s ∈ ↥(𝒮 0)` on `m ∈ ↥(ℳ n)`, viewed in `M`, is `(s : S) • (m : M)`. -/
@[simp]
lemma gradePieceSMul_coe (n : ℤ) (s : ↥(𝒮 0)) (m : ↥(ℳ n)) :
    ((s • m : ↥(ℳ n)) : M) = (s : S) • (m : M) :=
  rfl

/-- Each homogeneous piece `↥(ℳ n)` is a module over the degree-zero ring
`↥(𝒮 0)`. -/
instance gradePieceModule (n : ℤ) : Module ↥(𝒮 0) ↥(ℳ n) where
  one_smul m := by
    ext; simp
  mul_smul s t m := by
    ext
    simp only [gradePieceSMul_coe]
    rw [SetLike.GradeZero.coe_mul, mul_smul]
  smul_zero s := by
    ext; simp
  smul_add s m₁ m₂ := by
    ext; simp [smul_add]
  add_smul s t m := by
    ext
    simp only [gradePieceSMul_coe, AddMemClass.coe_add]
    rw [add_smul]
  zero_smul m := by
    ext
    simp only [gradePieceSMul_coe, ZeroMemClass.coe_zero, zero_smul]

end GradeZeroModule

/-! ## The irrelevant ideal and degree-one generation -/

section Irrelevant

variable {S : Type u} [CommRing S]

/-- The irrelevant ideal `S_+ = ⨁_{d > 0} S_d`, defined as the ideal of `S`
generated by all homogeneous elements of positive degree. -/
def irrelevantIdeal (𝒮 : ℤ → AddSubgroup S) : Ideal S :=
  Ideal.span {s : S | ∃ d : ℤ, 0 < d ∧ s ∈ 𝒮 d}

/-- `S_+` is *generated in degree 1* if the irrelevant ideal is generated, as an
ideal of `S`, by the degree-`1` homogeneous elements `S_1`. -/
def GeneratedInDegreeOne (𝒮 : ℤ → AddSubgroup S) : Prop :=
  irrelevantIdeal 𝒮 = Ideal.span (𝒮 1 : Set S)

end Irrelevant

/-- The `j`-th component of a decomposed element is nonzero when `j` lies in its support. -/
private theorem coe_decompose_ne_zero {M : Type u} [AddCommGroup M] (ℳ : ℤ → AddSubgroup M)
    [DirectSum.Decomposition ℳ] [∀ (i : ℤ) (x : ℳ i), Decidable (x ≠ 0)] {x : M} {j : ℤ}
    (hj : j ∈ (DirectSum.decompose ℳ x).support) : (DirectSum.decompose ℳ x j : M) ≠ 0 :=
  fun h => DFinsupp.mem_support_iff.mp hj (Subtype.ext h)

/-- A component of `s • x` is the sum of the components of `s` times the homogeneous parts
of `x`. -/
private theorem coe_decompose_smul_eq_sum {S M : Type u} [CommRing S] [AddCommGroup M]
    [Module S M] (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]
    [∀ (i : ℤ) (x : ℳ i), Decidable (x ≠ 0)] (s : S) (x : M) (k : ℤ) :
    (DirectSum.decompose ℳ (s • x) k : M) = ∑ j ∈ (DirectSum.decompose ℳ x).support,
      (DirectSum.decompose ℳ (s • (DirectSum.decompose ℳ x j : M)) k : M) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x, Finset.smul_sum]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]

/-- In a nonnegatively graded ring, the degree-`k` component of `s • m`, for `m ∈ ℳ j` with
`k ≤ j`, is `s₀ • m` if `j = k` and `0` otherwise. -/
private theorem coe_decompose_smul_of_le {S M : Type u} [CommRing S] [AddCommGroup M]
    [Module S M] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮] (ℳ : ℤ → AddSubgroup M)
    [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
    (s : S) {m : M} {j k : ℤ} (hm : m ∈ ℳ j) (hk : k ≤ j) :
    (DirectSum.decompose ℳ (s • m) k : M) =
      if j = k then (DirectSum.decompose 𝒮 s 0 : S) • m else 0 := by
  classical
  have hmem : ∀ d : ℤ, ((DirectSum.decompose 𝒮 s d : 𝒮 d) : S) • m ∈ ℳ (d + j) := fun d =>
    SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒮 s d).property hm
  have hterm : ∀ d ∈ (DirectSum.decompose 𝒮 s).support, d ≠ 0 →
      (DirectSum.decompose ℳ ((DirectSum.decompose 𝒮 s d : S) • m) k : M) = 0 := by
    intro d _ hd
    rcases lt_or_gt_of_ne hd with h | h
    · have hz : ((DirectSum.decompose 𝒮 s d : 𝒮 d) : S) ∈ 𝒮 d :=
        (DirectSum.decompose 𝒮 s d).property
      simp only [hneg d h, AddSubgroup.mem_bot] at hz
      simp [hz]
    · exact DirectSum.decompose_of_mem_ne ℳ (hmem d) (by omega)
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮 s, Finset.sum_smul]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single 0 hterm]
  · have h0 : ((DirectSum.decompose 𝒮 s 0 : 𝒮 0) : S) • m ∈ ℳ j := by simpa using hmem 0
    split_ifs with h
    · subst h
      exact DirectSum.decompose_of_mem_same ℳ h0
    · exact DirectSum.decompose_of_mem_ne ℳ h0 h
  · intro h0
    have : DirectSum.decompose 𝒮 s 0 = 0 := by simpa using h0
    simp [this]

/-! ## The Hilbert function and the main statement (core definitions)

`gradedPiece_finite`, `gradedFinModule`, and `hilbertFun` are placed here, *before*
any `def` whose signature abstracts the `M`-side `AddSubgroupClass.toAddSubmonoidClass`
auxiliary (from `[DirectSum.Decomposition ℳ]`) or the `S`-side `SetLike.GradeZero.instRing`
auxiliary (from `FinModule ↥(𝒮 0)`).  This guarantees that `gradedFinModule` itself owns the
auto-generated DATA-instance auxiliaries `gradedFinModule._proof_1/2`, matching the
elaboration of the reference statement exactly (any earlier `def` mentioning
`[DirectSum.Decomposition ℳ]` in its type would otherwise steal these auxiliaries, breaking that
match under
`set_option backward.isDefEq.respectTransparency false`).  The finiteness proof is therefore
kept self-contained (the reusable `gp_*` helpers live further down, after `hilbertFun`). -/

section MainPieces

variable {S M : Type u}
variable [CommRing S] [IsNoetherianRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M] [Module.Finite S M]
variable (ℳ : ℤ → AddSubgroup M)
variable [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ]

/- **Finiteness of homogeneous pieces (Stacks Lemma 10.58.6, Tag 00K0).**
For a Noetherian graded ring `S` and a finite graded `S`-module `M`, each
homogeneous piece `M_n = ℳ n` is a finite module over the degree-zero ring
`S_0 = ↥(𝒮 0)`.  This is the input that makes each class `[M_n]` a well-defined
element of `K'_0(S_0)`.

This proof is intentionally self-contained (it does not reference any reusable
graded-projection `def`, all of which would otherwise appear earlier and steal
the auxiliaries) so that `gradedFinModule` remains the first `def` to abstract the
graded-decomposition auxiliaries. -/
-- this proof's elaboration needs more than the default heartbeat budget
/-- Each graded piece `ℳ n` of a finite graded module over a nonnegatively graded ring is
a finite module over the degree-zero part `𝒮 0`. -/
theorem gradedPiece_finite (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (n : ℤ) :
    Module.Finite ↥(𝒮 0) ↥(ℳ n) := by
  classical
  -- local projection M →+ ↥(ℳ k)
  let pn : (k : ℤ) → M →+ ↥(ℳ k) := fun k =>
    (DFinsupp.evalAddMonoidHom k).comp (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom
  have pn_coe : ∀ (k : ℤ) (x : M), ((pn k x : ↥(ℳ k)) : M) = (DirectSum.decompose ℳ x k : M) :=
    fun k x => rfl
  have pn_of_mem : ∀ (k : ℤ) (m : M) (hm : m ∈ ℳ k), (pn k m : ↥(ℳ k)) = ⟨m, hm⟩ := by
    intro k m hm; apply Subtype.ext; rw [pn_coe]; exact DirectSum.decompose_of_mem_same ℳ hm
  -- submodule of elements supported in degrees ≥ k
  let Mge : ℤ → Submodule S M := fun k =>
    { carrier := {x : M | ∀ i : ℤ, i < k → (DirectSum.decompose ℳ x i : M) = 0}
      add_mem' := by
        intro a b ha hb i hi
        simp [DirectSum.decompose_add, ha i hi, hb i hi]
      zero_mem' := by
        intro i hi; simp
      smul_mem' := by
        intro c x hx i hi
        change (DirectSum.decompose ℳ (c • x) i : M) = 0
        rw [coe_decompose_smul_eq_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hjk : k ≤ j := by
          by_contra h
          exact coe_decompose_ne_zero ℳ hj (hx j (not_le.mp h))
        rw [coe_decompose_smul_of_le 𝒮 ℳ hneg c (DirectSum.decompose ℳ x j).property (by omega),
          if_neg (by omega)] }
  have mem_Mge_of_mem : ∀ (k : ℤ) (m : M), m ∈ ℳ k → m ∈ Mge k := fun k m hm => fun i hi =>
    DirectSum.decompose_of_mem_ne ℳ hm (by omega)
  -- pn (s • m) = s₀ • pn m for m ∈ Mge n
  have pn_smul_mem :
    ∀ (s : S) (x : M),
      x ∈ Mge n →
        (pn n (s • x) : ↥(ℳ n)) =
          (⟨(DirectSum.decompose 𝒮 s 0 : S), (DirectSum.decompose 𝒮 s 0).property⟩ : ↥(𝒮 0)) •
            pn n x := by
    intro s x hx
    apply Subtype.ext
    have h1 := coe_decompose_smul_eq_sum ℳ (1 : S) x n
    simp only [one_smul] at h1
    rw [pn_coe, gradePieceSMul_coe, pn_coe, coe_decompose_smul_eq_sum, h1, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hxj := (DirectSum.decompose ℳ x j).property
    have hj' : n ≤ j := by
      by_contra h
      exact coe_decompose_ne_zero ℳ hj (hx j (not_le.mp h))
    rw [coe_decompose_smul_of_le 𝒮 ℳ hneg s hxj hj']
    by_cases hjn : j = n
    · subst hjn
      rw [if_pos rfl, DirectSum.decompose_of_mem_same ℳ hxj]
    · rw [if_neg hjn, DirectSum.decompose_of_mem_ne ℳ hxj hjn, smul_zero]
  -- main argument
  have hNoeth : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  obtain ⟨G, hG⟩ := (isNoetherian_def.mp hNoeth) (Mge n)
  rw [Module.finite_def]
  refine ⟨G.image (fun g => pn n g), ?_⟩
  rw [eq_top_iff]
  intro m _
  have hmMge : (m : M) ∈ Mge n := mem_Mge_of_mem n m m.property
  have hmspan : (m : M) ∈ Submodule.span S (G : Set M) := hG ▸ hmMge
  have hmpn : m = pn n (m : M) := (pn_of_mem n m m.property).symm
  rw [hmpn]
  have key :
    ∀ x ∈ Submodule.span S (G : Set M),
      (pn n x : ↥(ℳ n)) ∈ Submodule.span ↥(𝒮 0) (↑(G.image (fun g => pn n g)) : Set ↥(ℳ n)) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro z hz
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨z, hz, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro s x hx ihx
      have hxMge : x ∈ Mge n := hG ▸ hx
      rw [pn_smul_mem s x hxMge]
      exact Submodule.smul_mem _ _ ihx
  exact key (m : M) hmspan

/-- The `n`-th homogeneous piece `M_n = ℳ n`, packaged as a finite
`↥(𝒮 0)`-module, using finiteness over the degree-zero ring. -/
def gradedFinModule (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (n : ℤ) : FinModule ↥(𝒮 0) where
  carrier := ↥(ℳ n)
  finite := gradedPiece_finite 𝒮 ℳ hneg n

/-- The Hilbert function `φ : ℤ → K'_0(S_0)`, `φ(n) = [M_n]`, of a finite graded
module over a Noetherian graded ring. -/
noncomputable def hilbertFun (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) : ℤ → KPrime0 ↥(𝒮 0) := fun n =>
  (gradedFinModule 𝒮 ℳ hneg n).cls

end MainPieces

/-! ## Generic graded-quotient bundle

For a homogeneous submodule `N ⊆ M` of a graded module `(M, ℳ)` over a graded ring
`(S, 𝒮)`, the quotient `M ⧸ N` inherits a graded-module structure: a grading
`quotGrading ℳ N`, a `DirectSum.Decomposition`, a `SetLike.GradedSMul`, and
`Module.Finite`.  Mathlib only provides the homogeneity *predicate*
`Submodule.IsHomogeneous`; the graded-decomposition instance on the quotient is
built here by hand.  This is the central piece of infrastructure missing from
Mathlib that the `·xʳ` four-term-sequence argument (Stacks 00K1) needs in order to
even *state* the Hilbert function of `M/xʳM`. -/

section GradedQuotient

open DirectSum

variable {S M : Type u} [CommRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M]
variable (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]

/-- The grading on `M ⧸ N` induced from `ℳ`: the `i`-th piece is the image of
`ℳ i` under the quotient map `M → M ⧸ N`. -/
noncomputable def quotGrading (N : Submodule S M) : ℤ → AddSubgroup (M ⧸ N) := fun i =>
  (ℳ i).map (N.mkQ.toAddMonoidHom)

omit [Decomposition ℳ] in
/-- The class of a degree-`i` element lies in the degree-`i` piece of the quotient grading. -/
theorem quotGrading_mem (N : Submodule S M) (i : ℤ) (m : M) (hm : m ∈ ℳ i) :
    (N.mkQ m) ∈ quotGrading ℳ N i :=
  ⟨m, hm, rfl⟩

/-- The fibre map `ℳ i →+ (quotGrading ℳ N) i` given by `mkQ`. -/
noncomputable def quotFiber (N : Submodule S M) (i : ℤ) : ↥(ℳ i) →+ ↥(quotGrading ℳ N i) :=
  AddMonoidHom.codRestrict ((N.mkQ.toAddMonoidHom).comp (AddSubmonoidClass.subtype (ℳ i)))
    (quotGrading ℳ N i) (fun z => ⟨z, z.property, rfl⟩)

/-- The decompose map of `M` into the quotient pieces, prior to descending through `N`. -/
noncomputable def quotDecompM (N : Submodule S M) : M →+ ⨁ i, ↥(quotGrading ℳ N i) :=
  (DirectSum.map (quotFiber ℳ N)).comp (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom

omit [Decomposition ℳ] in
/-- `quotFiber` is the quotient map on underlying elements. -/
theorem quotFiber_coe (N : Submodule S M) (i : ℤ) (z : ↥(ℳ i)) :
    ((quotFiber ℳ N i z : ↥(quotGrading ℳ N i)) : M ⧸ N) = N.mkQ (z : M) :=
  rfl

/-- For a homogeneous submodule `N`, the map `quotDecompM` vanishes on `N`, so it descends
to `M ⧸ N`. -/
theorem quotDecompM_ker (N : Submodule S M) (hN : N.IsHomogeneous ℳ) (m : M) (hm : m ∈ N) :
    quotDecompM ℳ N m = 0 := by
  classical
  rw [quotDecompM]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  ext i
  rw [DirectSum.map_apply]
  change ((quotFiber ℳ N i (DirectSum.decompose ℳ m i) : ↥(quotGrading ℳ N i)) : M ⧸ N) = _
  rw [quotFiber_coe, show ((0 : ⨁ i, ↥(quotGrading ℳ N i)) i : M ⧸ N) = 0 by simp,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (Submodule.IsHomogeneous.mem_iff ℳ hN).mp hm i

omit [Decomposition ℳ] in
/-- Summing the fibrewise quotient maps agrees with taking the quotient of the sum. -/
theorem coe_map_quotFiber (N : Submodule S M) (y : ⨁ i, ↥(ℳ i)) :
    DirectSum.coeAddMonoidHom (quotGrading ℳ N) (DirectSum.map (quotFiber ℳ N) y) =
      N.mkQ (DirectSum.coeAddMonoidHom ℳ y) := by
  classical
    induction y using DirectSum.induction_on with
  | zero => simp
  | of i z =>
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of,
      quotFiber_coe]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]

omit [Decomposition ℳ] in
/-- Each fibre map `ℳ i → (quotGrading ℳ N) i` is surjective. -/
theorem quotFiber_surj (N : Submodule S M) (i : ℤ) : Function.Surjective (quotFiber ℳ N i) := by
  rintro ⟨q, hq⟩
  simp only [quotGrading, AddSubgroup.mem_map] at hq
  obtain ⟨m, hm, rfl⟩ := hq
  exact ⟨⟨m, hm⟩, rfl⟩

/-- The decompose map descended to the quotient `M ⧸ N` (well-defined because `N` is
homogeneous, so `quotDecompM` kills `N`). -/
noncomputable def quotDecomp' (N : Submodule S M) (hN : N.IsHomogeneous ℳ) :
    (M ⧸ N) →+ ⨁ i, ↥(quotGrading ℳ N i) :=
  QuotientAddGroup.lift N.toAddSubgroup (quotDecompM ℳ N) (fun m hm => quotDecompM_ker ℳ N hN m hm)

/-- `quotDecomp'` computes on a class `N.mkQ m` by applying `quotDecompM` to `m`. -/
theorem quotDecomp'_mk (N : Submodule S M) (hN : N.IsHomogeneous ℳ) (m : M) :
    quotDecomp' ℳ N hN (N.mkQ m) = quotDecompM ℳ N m :=
  rfl

omit [Decomposition ℳ] in
/-- The direct sum of the fibre maps is surjective. -/
theorem map_quotFiber_surj (N : Submodule S M) :
    Function.Surjective (DirectSum.map (quotFiber ℳ N)) := by
  classical
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of i z =>
    obtain ⟨w, rfl⟩ := quotFiber_surj ℳ N i z
    exact ⟨DirectSum.of _ i w, by rw [DirectSum.map_of]⟩
  | add a b ha hb =>
    obtain ⟨wa, rfl⟩ := ha; obtain ⟨wb, rfl⟩ := hb
    exact ⟨wa + wb, by rw [map_add]⟩

/-- **The graded `DirectSum.Decomposition` on the quotient `M ⧸ N`** for a
homogeneous submodule `N`.  This is the key construction absent from Mathlib. -/
noncomputable abbrev quotDecomposition (N : Submodule S M) (hN : N.IsHomogeneous ℳ) :
    DirectSum.Decomposition (quotGrading ℳ N)
    where
  decompose' := quotDecomp' ℳ N hN
  left_inv := by
    intro q
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    rw [quotDecomp'_mk]
    change DirectSum.coeAddMonoidHom (quotGrading ℳ N) (quotDecompM ℳ N m) = N.mkQ m
    rw [quotDecompM]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [coe_map_quotFiber]
    congr 1
    exact DirectSum.Decomposition.left_inv (ℳ := ℳ) m
  right_inv := by
    intro y
    obtain ⟨z, rfl⟩ := map_quotFiber_surj ℳ N y
    change
      quotDecomp' ℳ N hN
          (DirectSum.coeAddMonoidHom (quotGrading ℳ N) (DirectSum.map (quotFiber ℳ N) z)) =
        _
    rw [coe_map_quotFiber]
    show quotDecomp' ℳ N hN (N.mkQ (DirectSum.coeAddMonoidHom ℳ z)) = _
    rw [quotDecomp'_mk, quotDecompM]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [show (DirectSum.decomposeAddEquiv ℳ) (DirectSum.coeAddMonoidHom ℳ z) = z from
        DirectSum.Decomposition.right_inv (ℳ := ℳ) z]

/-- **The graded scalar multiplication on the quotient `M ⧸ N`.** -/
instance quotGradedSMul [SetLike.GradedSMul 𝒮 ℳ] (N : Submodule S M) :
    SetLike.GradedSMul 𝒮 (quotGrading ℳ N)
    where
  smul_mem := by
    intro d i s q hs hq
    simp only [quotGrading, AddSubgroup.mem_map] at hq ⊢
    obtain ⟨m, hm, rfl⟩ := hq
    refine ⟨s • m, SetLike.GradedSMul.smul_mem (A := 𝒮) (B := ℳ) hs hm, ?_⟩
    simp only [Submodule.mkQ_apply, LinearMap.toAddMonoidHom_coe]
    rw [Submodule.Quotient.mk_smul]

end GradedQuotient

/-! ## The Hilbert function and the main statement -/

section Main

/- `S` is a commutative Noetherian ring, graded by `ℤ` via
`𝒮 : ℤ → AddSubgroup S` with `[GradedRing 𝒮]` (which includes the internal
direct-sum decomposition `S = ⨁ d, 𝒮 d`).  Nonnegativity of the grading is
imposed as a separate hypothesis `∀ d < 0, 𝒮 d = ⊥`.  The degree-zero ring is
`↥(𝒮 0)`.

`M` is a finite `S`-module, graded by `ℤ` via `ℳ : ℤ → AddSubgroup M` with
`[SetLike.GradedSMul 𝒮 ℳ]` (the compatibility `S_d · M_n ⊆ M_{n+d}`) and
`[DirectSum.Decomposition ℳ]` (the internal direct-sum decomposition
`M = ⨁ n, ℳ n`).  Each `↥(ℳ n)` is an `↥(𝒮 0)`-module via `gradePieceModule`. -/
variable {S M : Type u}
variable [CommRing S] [IsNoetherianRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M] [Module.Finite S M]
variable (ℳ : ℤ → AddSubgroup M)
variable [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ]

omit [IsNoetherianRing S] [GradedRing 𝒮] [Module.Finite S M] [DirectSum.Decomposition ℳ] in
/-- Degree-shift for the graded scalar action: `S_d · M_j ⊆ M_{d+j}`. -/
theorem gp_hsmul_mem (d j : ℤ) (s : S) (hs : s ∈ 𝒮 d) (m : M) (hm : m ∈ ℳ j) :
    s • m ∈ ℳ (d + j) :=
  SetLike.GradedSMul.smul_mem hs hm

omit [IsNoetherianRing S] [GradedRing 𝒮] in
/-- **Base case (Stacks 00K1).** If the degree-one part `S_1` is trivial, then —
since `S_+` is generated in degree `1` — the irrelevant ideal `S_+` is zero, so
`S = S_0` and every positive-degree piece `S_d` (`d ≥ 1`) vanishes. A finite
graded `S = S_0`-module is concentrated in finitely many degrees, hence
`M_n = 0` for `n ≫ 0`; thus the Hilbert function is eventually `0`.

RIGOROUS ARGUMENT. `GeneratedInDegreeOne 𝒮` gives `S_+ = Ideal.span (𝒮 1)`.
If `𝒮 1 = ⊥` then `S_+ = 0`, so for every `d ≥ 1` we have `S_d ⊆ S_+ = 0`, i.e.
`𝒮 d = ⊥`. Combined with `hneg` (`𝒮 d = ⊥` for `d < 0`), the ring is supported
only in degree `0`. `M` is generated by finitely many homogeneous elements (cf.
`module_homogeneous_generators` from `gradedPiece_finite`); since `S_d · M_n ⊆
M_{n+d}` and `S_d = 0` for `d ≠ 0`, the `S`-submodule generated by a homogeneous
element of degree `e` lives entirely in degree `e`. Hence `M = ⊕_{e ∈ D} M_e`
for the finite set `D` of generator degrees, so `M_n = 0` for `n ∉ D`, in
particular for `n` larger than `max D`.

Natural decomposition: split off
`Sd_bot_of_S1_bot : 𝒮 1 = ⊥ → ∀ d, 1 ≤ d → 𝒮 d = ⊥` and the eventual-vanishing
`Mn_eventually_bot`. -/
theorem Sd_bot_of_S1_bot (hgen : GeneratedInDegreeOne 𝒮) (hS1 : 𝒮 1 = ⊥) :
    ∀ d : ℤ, 1 ≤ d → 𝒮 d = ⊥ := by
  -- The irrelevant ideal is ⊥.
  have hbot : irrelevantIdeal 𝒮 = ⊥ := by
    rw [hgen]
    have : (𝒮 1 : Set S) = {0} := Set.ext fun x => by simp [hS1]
    rw [this, Ideal.span_singleton_eq_bot.mpr rfl]
  intro d hd
  rw [eq_bot_iff]
  intro s hs
  have hsmem : s ∈ irrelevantIdeal 𝒮 := Ideal.subset_span ⟨d, by omega, hs⟩
  rw [hbot] at hsmem
  simpa using hsmem

omit [IsNoetherianRing S] in
/-- Every element of `S` lies in the degree-zero piece when all other graded
pieces vanish. -/
theorem mem_grade_zero (hS0 : ∀ d : ℤ, d ≠ 0 → 𝒮 d = ⊥) (s : S) : s ∈ 𝒮 0 := by
  classical
  have hsum := DirectSum.sum_support_decompose 𝒮 s
  rw [← hsum]
  apply AddSubgroup.sum_mem
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0; exact (DirectSum.decompose 𝒮 s 0).property
  · have hmem : ((DirectSum.decompose 𝒮 s d : 𝒮 d) : S) ∈ 𝒮 d :=
      (DirectSum.decompose 𝒮 s d).property
    have hz : ((DirectSum.decompose 𝒮 s d : 𝒮 d) : S) = 0 := by
      have hsub : (𝒮 d : AddSubgroup S) = ⊥ := hS0 d hd0
      simp only [hsub, AddSubgroup.mem_bot] at hmem; exact hmem
    rw [hz]; exact AddSubgroup.zero_mem _

omit [IsNoetherianRing S] [GradedRing 𝒮] [Module.Finite S M] [DirectSum.Decomposition ℳ] in
/-- A degree-zero scalar preserves the homogeneous degree of a module element. -/
theorem smul_mem_grade (s : S) (hs : s ∈ 𝒮 0) (j : ℤ) (m : M) (hm : m ∈ ℳ j) : s • m ∈ ℳ j := by
  simpa using gp_hsmul_mem 𝒮 ℳ 0 j s hs m hm

omit [IsNoetherianRing S] [Module.Finite S M] in
/-- If `x` has homogeneous support contained in a finite set `D` and the ring is
concentrated in degree `0`, then `s • x` also has support in `D` (multiplication
by a scalar does not move the degrees). -/
theorem decompose_smul_eq_zero_of_not_mem (hS0 : ∀ d : ℤ, d ≠ 0 → 𝒮 d = ⊥) (D : Finset ℤ) (s : S)
    (x : M) (hx : ∀ k : ℤ, k ∉ D → (DirectSum.decompose ℳ x k : M) = 0) (k : ℤ) (hk : k ∉ D) :
    (DirectSum.decompose ℳ (s • x) k : M) = 0 := by
  classical
  have hs0 : s ∈ 𝒮 0 := mem_grade_zero 𝒮 hS0 s
  rw [coe_decompose_smul_eq_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hjk : j ≠ k := by
    rintro rfl
    exact coe_decompose_ne_zero ℳ hj (hx j (fun hjD => hk hjD))
  exact DirectSum.decompose_of_mem_ne ℳ
    (smul_mem_grade 𝒮 ℳ s hs0 j _ (DirectSum.decompose ℳ x j).property) hjk

omit [IsNoetherianRing S] in
/-- **Eventual vanishing of `M_n`.** When the ring is concentrated in degree `0`
(every `𝒮 d` with `d ≠ 0` is trivial), a finite graded `S`-module is supported in
finitely many degrees, so `M_n = ⊥` for `n` large. -/
theorem Mn_eventually_bot (hS0 : ∀ d : ℤ, d ≠ 0 → 𝒮 d = ⊥) : ∀ᶠ n in Filter.atTop, ℳ n = ⊥ := by
  classical
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule S M).FG)
  set D : Finset ℤ := t.biUnion (fun x => (DirectSum.decompose ℳ x).support) with hD
  have hkey : ∀ n : ℤ, n ∉ D → ℳ n = ⊥ := by
    intro n hn
    rw [eq_bot_iff]
    intro y hy
    have hytop : y ∈ (⊤ : Submodule S M) := Submodule.mem_top
    rw [← ht] at hytop
    have hC :
      ∀ x ∈ Submodule.span S (t : Set M),
        ∀ k : ℤ, k ∉ D → (DirectSum.decompose ℳ x k : M) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro z hz k hk
        have hzD : (DirectSum.decompose ℳ z).support ⊆ D := by
          intro i hi
          rw [hD]
          exact Finset.mem_biUnion.mpr ⟨z, hz, hi⟩
        have hknz : k ∉ (DirectSum.decompose ℳ z).support := fun h => hk (hzD h)
        simp only [DFinsupp.mem_support_toFun, ne_eq, not_not] at hknz
        rw [hknz]; rfl
      · intro k hk; simp
      · intro a b _ _ ha hb k hk
        have hadd :
          (DirectSum.decompose ℳ (a + b) k : M) =
            (DirectSum.decompose ℳ a k : M) + (DirectSum.decompose ℳ b k : M) := by
          rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
        rw [hadd, ha k hk, hb k hk, add_zero]
      · intro s a _ ha k hk
        exact decompose_smul_eq_zero_of_not_mem 𝒮 ℳ hS0 D s a ha k hk
    have hyn := hC y hytop n hn
    rw [DirectSum.decompose_of_mem_same ℳ hy] at hyn
    rw [AddSubgroup.mem_bot]; exact hyn
  rw [Filter.eventually_atTop]
  by_cases hDe : D.Nonempty
  · refine ⟨D.max' hDe + 1, ?_⟩
    intro n hn
    apply hkey
    intro hnD
    have hle : n ≤ D.max' hDe := Finset.le_max' D n hnD
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hDe
    refine ⟨0, ?_⟩
    intro n _
    apply hkey
    rw [hDe]; simp

/-- If the irrelevant ideal is generated in degree one and `𝒮 1 = ⊥`, then the ring is
concentrated in degree `0` and the Hilbert function vanishes for large `n`. -/
theorem hilbertFun_eventually_zero_of_S1_bot (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
    (hgen : GeneratedInDegreeOne 𝒮) (hS1 : 𝒮 1 = ⊥) :
    ∀ᶠ n in Filter.atTop, hilbertFun 𝒮 ℳ hneg n = 0 := by
  -- The ring is concentrated in degree 0: 𝒮 d = ⊥ for d ≠ 0.
  have hSd : ∀ d : ℤ, 1 ≤ d → 𝒮 d = ⊥ := Sd_bot_of_S1_bot 𝒮 hgen hS1
  have hS0 : ∀ d : ℤ, d ≠ 0 → 𝒮 d = ⊥ := by
    intro d hd
    rcases lt_or_gt_of_ne hd with h | h
    · exact hneg d h
    · exact hSd d (by omega)
  -- Hence M_n = ⊥ for n large.
  have hM := Mn_eventually_bot 𝒮 ℳ hS0
  filter_upwards [hM] with n hn
  -- when ℳ n = ⊥, the graded piece is subsingleton, so its class is 0.
  have hsub : Subsingleton ↥(ℳ n) := by
    rw [hn]
    infer_instance
  change (gradedFinModule 𝒮 ℳ hneg n).cls = 0
  have : Subsingleton (gradedFinModule 𝒮 ℳ hneg n).carrier := hsub
  exact FinModule.cls_zero_of_subsingleton (gradedFinModule 𝒮 ℳ hneg n)

end Main


end Worker3EulerSource24

section Worker3EulerSource25

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.ModuleInduction, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# The module-level induction engine for the Hilbert function

Finite degree-one generation of `S_+`, the base case `S_+ · M = 0`, homogeneity of the
`x`-torsion submodules, the quotient-only induction route, and the per-degree
multiplication-by-`xʳ` maps and their kernels, which enter the four-term sequence.
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

section Main

variable {S M : Type u}
variable [CommRing S] [IsNoetherianRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M] [Module.Finite S M]
variable (ℳ : ℤ → AddSubgroup M)
variable [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ]

/- **Inductive engine / first-difference is a numerical polynomial (Stacks
00K1, the heart of Prop 10.58.7).** Overview of the decomposition realized below
by `irrelevant_fg_degree_one`, `hilbertDiff_numpoly_aux`, and
`hilbertFun_diff_isNumericalPolynomial`. Under the standing hypotheses, the first
difference `n ↦ φ(n) - φ(n-1)` of the Hilbert function is a numerical polynomial.

RIGOROUS ARGUMENT (induction on the minimal number `k` of `S_0`-module
generators of `S_1`; this lemma is the inductive step, with the *outer* induction
hypothesis being the Main statement for graded modules whose `S_1` needs fewer
generators).
  • If `k = 0`, i.e. `S_1 = ⊥`, the difference is eventually `0` (base case
    `hilbertFun_eventually_zero_of_S1_bot`), hence a numerical polynomial.
  • If `k ≥ 1`, pick `x ∈ S_1` from a minimal generating set.
    – Let `M' ⊆ M` be the largest graded submodule on which multiplication by `x`
      is locally nilpotent (`M' = ⋃_r ker(x^r : M → M)`, a graded `S`-submodule
      because `x` is homogeneous). Using additivity
      `[M_d] = [M'_d] + [(M/M')_d]` in `K'_0(S_0)` (`FinModule.cls_add_of_ses`
      applied to the degreewise-exact `0 → M'_d → M_d → (M/M')_d → 0`), and the
      fact that `M'` is annihilated by a power `x^N` so is a graded module over
      `S/x^N S` — whose `S_1` is generated by `< k` elements — the outer IH makes
      `n ↦ [M'_n]` and its difference numerical polynomials; thus it suffices to
      treat `M/M'`, on which `x` acts INJECTIVELY.
    – Assume now `x : M → M` is injective. Put `M̄ = M/xM`. For each `d`, the
      degree-shifted multiplication-by-`x` and the quotient give a short exact
      sequence of `S_0`-modules
        `0 → M_d --(·x)--> M_{d+1} → M̄_{d+1} → 0`
      (left-exact because `x` is injective; right-exact by definition of `M̄`;
      `·x` lands in degree `d+1` since `x ∈ S_1`). By `FinModule.cls_add_of_ses`,
        `[M_{d+1}] = [M_d] + [M̄_{d+1}]`,  i.e.  `φ(d+1) - φ(d) = [M̄_{d+1}]`.
    – `M̄ = M/xM` is a finite graded module over `S/xS`, whose degree-one part is
      generated by `k - 1` elements. By the outer induction hypothesis (the Main
      statement for `M̄` over `S/xS`), `n ↦ [M̄_n]` is a numerical polynomial; in
      particular `n ↦ [M̄_{n}]`, reindexed, equals `n ↦ φ(n) - φ(n-1)` up to the
      shift handled by `M' `, so the first difference of `φ` is a numerical
      polynomial.

Natural decomposition (each a separate lemma):
  • `xNilpotentSubmodule` and the additivity reduction to `x` injective;
  • `ses_mul_x` : the degree-shift SES `0 → M_d →(·x) M_{d+1} → M̄_{d+1} → 0`;
  • `quotient_graded_over_quotient_ring` : `M/xM` is graded over `S/xS` with
    `S_1` needing one fewer generator (the index for the outer induction);
  • the outer `Nat.strong_induction` on the generator count, which forces this
    lemma to be restated with that count as an explicit parameter and the Main
    theorem proven simultaneously. -/
omit [GradedRing 𝒮] in
/-- **`S_1` is a finite generating set for the irrelevant ideal (degree-1 case).**
Under `GeneratedInDegreeOne 𝒮`, the irrelevant ideal `S_+` is `Ideal.span (𝒮 1)`.
Since `S` is Noetherian, `S_+` is a finitely generated ideal, and one can choose a
finite generating set consisting of degree-one elements (because `𝒮 1` spans `S_+`
and a Noetherian ideal is generated by finitely many elements of any spanning set).
This finite set's cardinality is the induction parameter `k` for Stacks 00K1.

Note: `IsNoetherian.noetherian`/`Ideal.fg_of_isNoetherian` gives an
arbitrary finite generating set `G`; intersect with the degree-one spanning set via
`Submodule.fg_iff_exists_fin_generating_family` / `Ideal.span` membership, expressing
each generator as a finite `S`-combination of elements of `𝒮 1` and collecting those
degree-one elements. Mathlib: `isNoetherian_def`, `Ideal.fg_span_of_finite` is the
wrong direction; the right tool is to start from `IsNoetherianRing` ⇒ `(S_+).FG`
(`IsNoetherian.noetherian` on `Submodule S S`), then refine to degree-one generators
using `Ideal.span (𝒮 1)` membership of each generator (`Submodule.mem_span_finset`). -/
theorem irrelevant_fg_degree_one (hgen : GeneratedInDegreeOne 𝒮) :
    ∃ t : Finset S, (∀ x ∈ t, x ∈ 𝒮 1) ∧ irrelevantIdeal 𝒮 = Ideal.span (t : Set S) := by
  classical
  -- `hgen` : irrelevantIdeal 𝒮 = Ideal.span (𝒮 1 : Set S).
  -- `S` Noetherian ⟹ this ideal is FG.
  have hfg : (Ideal.span (𝒮 1 : Set S)).FG := IsNoetherian.noetherian _
  obtain ⟨G, hG⟩ := hfg
  -- Each generator g ∈ G lies in span (𝒮 1), hence in span of a finite subset of 𝒮 1.
  have hgmem : ∀ g ∈ G, g ∈ Ideal.span (𝒮 1 : Set S) := by
    intro g hg
    rw [← hG]
    exact Ideal.subset_span hg
  have hfin : ∀ g ∈ G, ∃ tt : Finset S, ↑tt ⊆ (𝒮 1 : Set S) ∧ g ∈ Ideal.span (tt : Set S) := by
    intro g hg
    exact Submodule.mem_span_finite_of_mem_span (hgmem g hg)
  choose! tt htt_sub htt_mem using hfin
  refine ⟨G.biUnion tt, ?_, ?_⟩
  · -- every element of the biUnion is in 𝒮 1
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨g, hg, hxg⟩ := hx
    exact htt_sub g hg hxg
  · -- irrelevantIdeal 𝒮 = Ideal.span (biUnion)
    rw [hgen]
    apply le_antisymm
    · -- span (𝒮 1) = span G ⊆ span (biUnion)
      rw [← hG, Ideal.span_le]
      intro g hg
      refine Ideal.span_mono (fun y hy => ?_) (htt_mem g hg)
      rw [Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨g, by simpa using ⟨hg, hy⟩⟩
    · -- span (biUnion) ⊆ span (𝒮 1) since biUnion ⊆ 𝒮 1
      rw [Ideal.span_le]
      intro x hx
      rw [Finset.coe_biUnion, Set.mem_iUnion] at hx
      obtain ⟨g, hg⟩ := hx
      rw [Set.mem_iUnion] at hg
      obtain ⟨hgG, hxg⟩ := hg
      exact Ideal.subset_span (htt_sub g hgG hxg)

/- **Generalized inductive engine (Stacks 00K1, Proposition 10.58.7).** (ORIGINAL
base-change outline; SUPERSEDED below by the module-level no-base-change engine.)
The statement is quantified over the graded ring/module data and a bound `k` on the
number of degree-one ideal generators of the irrelevant ideal, so that the outer
induction (on `k`) can recurse through a *different* ring `S/xS` (and module `M/xM`).
The conclusion is that the first difference of the Hilbert function is a numerical
polynomial.

RIGOROUS ARGUMENT — `Nat.strong_induction` on `k`:
  • **Base (`k = 0`).** Then `irrelevantIdeal 𝒮 = Ideal.span ∅ = ⊥`, so in
    particular `𝒮 1 = ⊥` (every element of `𝒮 1` lies in `S_+`). By
    `hilbertFun_eventually_zero_of_S1_bot` the Hilbert function is eventually `0`,
    hence so is its first difference (`numpoly_of_eventually_zero`).
  • **Step (`k = j+1`).** Pick `x` in the generating set `t` (`x ∈ 𝒮 1`).
    – `x`-nilpotent reduction: let `M' = ⋃_r ker (x^r · : M → M)`, the largest
      graded submodule on which `x` is locally nilpotent. The degreewise short exact
      sequences `0 → M'_d → M_d → (M/M')_d → 0` give, via `FinModule.cls_add_of_ses`,
      `[M_d] = [M'_d] + [(M/M')_d]`; `M'` is a module over `S/x^N S` (`x^N M' = 0`)
      whose `S_+` needs `≤ j` degree-one generators, and `M/M'` has `x` acting
      injectively. Both reduce to strictly fewer generators (outer IH) or to the
      injective case.
    – Injective case: with `M̄ = M/xM`, the SES of `S_0`-modules
      `0 → M_d --(·x)--> M_{d+1} → M̄_{d+1} → 0` gives
      `φ(d+1) - φ(d) = [M̄_{d+1}]` (`FinModule.cls_add_of_ses`). `M̄` is a finite
      graded `S/xS`-module whose irrelevant ideal needs `≤ j` degree-one generators,
      so by the outer IH `n ↦ [M̄_n]` has numerical-polynomial first difference; a
      shift identifies `n ↦ φ(n) - φ(n-1)` with (a reindex of) `n ↦ [M̄_n]`.

DECOMPOSITION CANDIDATES (each a separate open-goal lemma to be branched):
  • `xNilpotentSubmodule` + additivity reduction to `x` injective;
  • `ses_mul_x` : the degree-shift SES `0 → M_d →(·x) M_{d+1} → M̄_{d+1} → 0`;
  • `quotient_ring_graded` : `S/xS` is a Noetherian graded ring with `S_+` needing
    one fewer degree-one generator, and `M/xM` is a finite graded `S/xS`-module
    (the base-ring change — the genuine Mathlib gap);
  • the `Nat.strong_induction` wrapper itself. -/

/-! ### Module-level induction engine (NO base-ring change)

There is a genuine Mathlib gap here: constructing the
graded quotient ring `S/xS` (with fresh `GradedRing`, `DirectSum.Decomposition`,
`SetLike.GradedSMul` instances for `M/xM`) is absent from Mathlib and is the only
obstruction to the standard Stacks proof.

KEY INSIGHT: the base-ring change
is AVOIDABLE. Promote the induction parameter from "number of degree-one generators
of the ring ideal `S_+`" to the **module-level invariant**
`S_+ · M = ∑_{x ∈ t} x · M` (in Lean: `irrelevantIdeal 𝒮 • (⊤ : Submodule S M)
= Ideal.span ↑t • (⊤ : Submodule S M)`). This invariant is
  • monotone under quotients (replaces "M/xM is still a graded S/xS-module"), and
  • **drops by one when `x` annihilates the module** (replaces "S/xS has one fewer
    degree-one generator") — because if `x · N = 0` then `x · N = 0` contributes
    nothing to `S_+ · N = x·N + ∑_{y∈t'} y·N = ∑_{y∈t'} y·N`.
Everything stays over the FIXED ring `S`; the only new infrastructure is gradedness
of the `x`-power-torsion submodule and of `x·M`, `M/xM` as graded `S`-modules
(inheriting `DirectSum.Decomposition` from `M`), which needs no new ring.

The engine `hilbertDiff_numpoly_module_aux` carries the module-level invariant and
is proven by strong induction on `k`. `hilbertDiff_numpoly_aux` reduces to it by the
trivial observation that under `GeneratedInDegreeOne` a ring-level degree-one
generating set `t` of `S_+` automatically satisfies the module invariant. -/

/-- The degree-`k` component of a finite sum is the sum of the degree-`k` components. -/
private theorem coe_decompose_sum {ι R σ κ : Type*} [DecidableEq ι] [AddCommMonoid R]
    [SetLike σ R] [AddSubmonoidClass σ R] (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
    (s : Finset κ) (f : κ → R) (k : ι) :
    (DirectSum.decompose ℳ (∑ j ∈ s, f j) k : R) =
      ∑ j ∈ s, (DirectSum.decompose ℳ (f j) k : R) := by
  simp [DirectSum.decompose_sum]

/-- For `s ∈ 𝒮 d`, the degree-`(d+n)` component of `s • m` is `s` times the degree-`n`
component of `m`. -/
private theorem coe_decompose_smul_homog {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]
    (𝒜 : ℤ → AddSubgroup R) (𝒩 : ℤ → AddSubgroup N) [SetLike.GradedSMul 𝒜 𝒩]
    [DirectSum.Decomposition 𝒩] (d : ℤ) (s : R) (hs : s ∈ 𝒜 d) (m : N) (n : ℤ) :
    (DirectSum.decompose 𝒩 (s • m) (d + n) : N) = s • (DirectSum.decompose 𝒩 m n : N) := by
  classical
  induction m using DirectSum.Decomposition.inductionOn 𝒩 with
  | zero => simp
  | @homogeneous j m =>
    have h := gp_hsmul_mem 𝒜 𝒩 d j s hs _ m.property
    by_cases hjn : j = n
    · subst hjn
      rw [DirectSum.decompose_of_mem_same 𝒩 h, DirectSum.decompose_of_mem_same 𝒩 m.property]
    · rw [DirectSum.decompose_of_mem_ne 𝒩 h (by omega),
        DirectSum.decompose_of_mem_ne 𝒩 m.property hjn, smul_zero]
  | add x y hx hy => simp [smul_add, hx, hy]

omit [IsNoetherianRing S] in
/-- **Module-level base case (Sub-lemma B).** If the irrelevant ideal annihilates
`M` in the sense `S_+ · M = 0`, then every homogeneous piece `M_n` vanishes for
`n` large, so the Hilbert function is eventually `0`.

RIGOROUS ARGUMENT: `S_+ · M = 0` means `S_d · M = 0` for every `d > 0`. `M` is a
finite graded `S`-module, hence generated by finitely many homogeneous elements of
degrees `≤ D` (some `D`). For `n > D`, any `m ∈ M_n` is an `S`-combination
`∑ sᵢ gᵢ` of the generators `gᵢ` (degree `dᵢ ≤ D`); projecting to degree `n` only
the components with coefficient in `S_{n-dᵢ}` survive, and `n - dᵢ > 0` so that
coefficient lies in `S_+`; since `S_+ · M = 0`, `m = 0`. Hence `M_n = ⊥` for `n > D`.
Mathlib hints: `Module.Finite.fg_top`, the support-degree bound as in
`Mn_eventually_bot`, `DirectSum.decompose`, `Submodule.smul_mem_smul`. -/
theorem module_smul_top_eq_bot_eventually_zero (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
    (hann : irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = ⊥) : ∀ᶠ n in Filter.atTop, ℳ n = ⊥ := by
  classical
  -- Every positive-degree homogeneous scalar annihilates `M` (from `hann`).
  have hkill : ∀ d : ℤ, 0 < d → ∀ sd : S, sd ∈ 𝒮 d → ∀ m : M, sd • m = 0 := by
    intro d hd sd hsd m
    have hmem : sd ∈ irrelevantIdeal 𝒮 := Ideal.subset_span (Set.mem_ofPred.mpr ⟨d, hd, hsd⟩)
    have hsm : sd • m ∈ irrelevantIdeal 𝒮 • (⊤ : Submodule S M) :=
      Submodule.smul_mem_smul hmem Submodule.mem_top
    rw [hann] at hsm
    rwa [Submodule.mem_bot] at hsm
  -- Variant of `decompose_smul_eq_zero_of_not_mem`: when `x` is supported in `D`,
  -- so is `s • x`.  Positive-degree pieces of `s` annihilate (via `hann`/`hkill`);
  -- negative-degree pieces vanish (via `hneg`); the degree-`0` piece preserves
  -- degree, hence support.
  have hsmulsupp :
    ∀ (D : Finset ℤ) (s : S) (x : M),
      (∀ k : ℤ, k ∉ D → (DirectSum.decompose ℳ x k : M) = 0) →
        ∀ (k : ℤ), k ∉ D → (DirectSum.decompose ℳ (s • x) k : M) = 0 := by
    intro D s x hx k hk
    rw [← DirectSum.sum_support_decompose 𝒮 s, Finset.sum_smul, coe_decompose_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hsdmem := (DirectSum.decompose 𝒮 s d).property
    generalize ((DirectSum.decompose 𝒮 s d : 𝒮 d) : S) = sd at hsdmem ⊢
    by_cases hdpos : 0 < d
    · rw [hkill d hdpos sd hsdmem x]; simp
    · rcases (not_lt.1 hdpos).lt_or_eq with hdneg | rfl
      · rw [hneg d hdneg, AddSubgroup.mem_bot] at hsdmem
        simp [hsdmem]
      · rw [← zero_add k, coe_decompose_smul_homog 𝒮 ℳ 0 sd hsdmem x k, hx k hk, smul_zero]
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule S M).FG)
  set D : Finset ℤ := t.biUnion (fun x => (DirectSum.decompose ℳ x).support) with hD
  have hkey : ∀ n : ℤ, n ∉ D → ℳ n = ⊥ := by
    intro n hn
    rw [eq_bot_iff]
    intro y hy
    have hytop : y ∈ (⊤ : Submodule S M) := Submodule.mem_top
    rw [← ht] at hytop
    have hC :
      ∀ x ∈ Submodule.span S (t : Set M),
        ∀ k : ℤ, k ∉ D → (DirectSum.decompose ℳ x k : M) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro z hz k hk
        have hzD : (DirectSum.decompose ℳ z).support ⊆ D := by
          intro i hi
          rw [hD]
          exact Finset.mem_biUnion.mpr ⟨z, hz, hi⟩
        have hknz : k ∉ (DirectSum.decompose ℳ z).support := fun h => hk (hzD h)
        simp only [DFinsupp.mem_support_toFun, ne_eq, not_not] at hknz
        rw [hknz]; rfl
      · intro k hk; simp
      · intro a b _ _ ha hb k hk
        simp [ha k hk, hb k hk]
      · intro s a _ ha k hk
        exact hsmulsupp D s a ha k hk
    have hyn := hC y hytop n hn
    rw [DirectSum.decompose_of_mem_same ℳ hy] at hyn
    rw [AddSubgroup.mem_bot]; exact hyn
  rw [Filter.eventually_atTop]
  by_cases hDe : D.Nonempty
  · refine ⟨D.max' hDe + 1, ?_⟩
    intro n hn
    apply hkey
    intro hnD
    have hle : n ≤ D.max' hDe := Finset.le_max' D n hnD
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hDe
    refine ⟨0, ?_⟩
    intro n _
    apply hkey
    rw [hDe]; simp

omit [IsNoetherianRing S] [GradedRing 𝒮] [Module.Finite S M] in
/-- For a homogeneous scalar `s ∈ 𝒮 d`, the degree-`(d+n)` component of `s • m`
equals `s` times the degree-`n` component of `m`. -/
theorem gp_decompose_smul_homog (d : ℤ) (s : S) (hs : s ∈ 𝒮 d) (m : M) (n : ℤ) :
    (DirectSum.decompose ℳ (s • m) (d + n) : M) = s • (DirectSum.decompose ℳ m n : M) :=
  coe_decompose_smul_homog 𝒮 ℳ d s hs m n

omit [IsNoetherianRing S] [Module.Finite S M] in
/-- **Graded `x`-power-torsion submodule (Sub-lemma C, structural).** For a
homogeneous `x ∈ 𝒮 1`, the set of `x`-power-torsion elements
`{m | ∃ r, x^r • m = 0}` is a graded `S`-submodule of `M`; equivalently it carries
an inherited `DirectSum.Decomposition`. We package only the (homogeneous-closed)
submodule here; gradedness is used to obtain degreewise short exact sequences. -/
theorem xtorsion_isHomogeneous (x : S) (hx : x ∈ 𝒮 1) :
    ∃ N : Submodule S M,
      (∀ m : M, m ∈ N ↔ ∃ r : ℕ, x ^ r • m = 0) ∧
        (∀ m ∈ N, ∀ n : ℤ, (DirectSum.decompose ℳ m n : M) ∈ N) := by
  classical
  refine
    ⟨{  carrier := {m : M | ∃ r : ℕ, x ^ r • m = 0}
        add_mem' := ?_
        zero_mem' := ?_
        smul_mem' := ?_ }, ?_, ?_⟩
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨max r s, ?_⟩
    have ha : x ^ (max r s) • a = 0 := by
      rw [show max r s = (max r s - r) + r by omega, pow_add, mul_smul, hr, smul_zero]
    have hb : x ^ (max r s) • b = 0 := by
      rw [show max r s = (max r s - s) + s by omega, pow_add, mul_smul, hs, smul_zero]
    rw [smul_add, ha, hb, add_zero]
  · exact ⟨0, by rw [pow_zero, one_smul]⟩
  · rintro c a ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [smul_comm, hr, smul_zero]
  · intro m
    rfl
  · rintro m ⟨r, hr⟩ n
    refine ⟨r, ?_⟩
    have hxr : x ^ r ∈ 𝒮 r := by simpa using SetLike.pow_mem_graded r hx
    have hkey := gp_decompose_smul_homog 𝒮 ℳ r (x ^ r) hxr m n
    have hzero : (DirectSum.decompose ℳ (x ^ r • m) (r + n) : M) = 0 := by
      rw [hr]; simp
    rw [hzero] at hkey
    exact hkey.symm

/-- **Closure of numerical polynomials under addition.** Purely combinatorial:
pad both coefficient families to the larger degree and add coefficientwise. EASY
(Mathlib-only; mirror `numpoly_add_const`/`numpoly_shift` padding pattern). -/
theorem eventualNumpoly_add {A : Type*} [AddCommGroup A] (f g : ℤ → A)
    (hf : IsEventualNumericalPolynomial f) (hg : IsEventualNumericalPolynomial g) :
    IsEventualNumericalPolynomial (fun n => f n + g n) := by
  obtain ⟨rf, a, ha⟩ := hf
  obtain ⟨rg, b, hb⟩ := hg
  classical
  refine ⟨max rf rg, fun i => (if i ≤ rf then a i else 0) + (if i ≤ rg then b i else 0), ?_⟩
  -- padding helper: a degree-r expansion equals a degree-(max)-expansion with zero-padded coeffs
  have pad :
    ∀ (r : ℕ) (c : ℕ → A),
      r ≤ max rf rg →
        ∀ n : ℤ,
          (∑ i ∈ Finset.range (r + 1), Ring.choose n i • c i) =
            ∑ i ∈ Finset.range (max rf rg + 1), Ring.choose n i • (if i ≤ r then c i else 0) := by
    intro r c hr n
    have hsub : Finset.range (r + 1) ⊆ Finset.range (max rf rg + 1) :=
      Finset.range_subset_range.mpr (Nat.succ_le_succ hr)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      rw [if_pos hi]
    · intro i _ hni
      rw [Finset.mem_range, Nat.lt_succ_iff] at hni
      rw [if_neg hni, smul_zero]
  filter_upwards [ha, hb] with n hfn hgn
  rw [hfn, hgn]
  rw [pad rf a (le_max_left rf rg) n, pad rg b (le_max_right rf rg) n]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_add]

omit [IsNoetherianRing S] [Module.Finite S M] in
/-- **`x` annihilates `M` ⇒ drop `x` from the module-generation witness.**
If `x • m = 0` for all `m`, then `Ideal.span ↑t • ⊤ = Ideal.span ↑(t.erase x) • ⊤`
as submodules of `M` (the generator `x` contributes nothing to the action). EASY,
pure submodule/ideal algebra (`Submodule.smul_le`, `Submodule.span_smul`,
`Finset.coe_erase`, `Ideal.span` monotonicity; the `x` term is killed by `hxann`). -/
theorem module_inv_drop_annihilator [DecidableEq S] (x : S) (t : Finset S)
    (hxann : ∀ m : M, x • m = (0 : M)) :
    Ideal.span (t : Set S) • (⊤ : Submodule S M) =
      Ideal.span ((t.erase x : Finset S) : Set S) • (⊤ : Submodule S M) := by
  classical
  by_cases hx : x ∈ t
  · have hcoe : (t : Set S) = insert x ((t.erase x : Finset S) : Set S) := by
      rw [Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
    have hxtop : Ideal.span {x} • (⊤ : Submodule S M) = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [Submodule.smul_le]
      intro r hr n _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [Submodule.mem_bot, mul_smul, hxann (c • n)]
    rw [hcoe, Ideal.span_insert, Submodule.sup_smul, hxtop, bot_sup_eq]
  · rw [Finset.erase_eq_of_notMem hx]

/- ⛔ DEAD STRATEGY (branch-5, UNSOUND): the additive x-torsion split
`hilbertFun_split_of_xtorsion` + `hilbertDiff_xinjective` + `hilbertDiff_xnilpotent`
required the x-torsion SUBMODULE to inherit the module-generation invariant
(`module_inv_restrict`), which is FALSE (verified counterexample
`S=k[x,y,z]`, `t={y,z}`, `r₀=2`; `e₀∈N` torsion but `x·e₀=ye₁+ze₂ ∉ J·N`).
These three lemmas have been REMOVED from the critical path and replaced by the
SOUND quotient-only route below. -/

/-! ### SOUND quotient-only route (replaces the dead torsion-split)

The inductive step is now proved WITHOUT ever forming the x-power-torsion submodule
and WITHOUT any generation witness on a submodule of `M`. The decisive device
is:

* Four-term degreewise exact sequence for `·xʳ` (`x ∈ 𝒮 1`, raises degree by `r`):
  `0 → (ker xʳ)_n → M_n →^{·xʳ} M_{n+r} → (M/xʳM)_{n+r} → 0`,
  so by `K'_0(S_0)` additivity `[ker xʳ_n] = [M_n] − [M_{n+r}] + [(M/xʳM)_{n+r}]`.
* The kernel chain `ker xʳ` STABILIZES (`M` Noetherian): `ker x^{r₀+1} = ker x^{r₀}`.
  Subtracting the additivity identity at `r₀+1` and `r₀` KILLS the kernel term, giving,
  for all `m ∈ ℤ`,  `Δφ_M(m) = c_{r₀}(m−1) − c_{r₀+1}(m)`, where `c_r := φ_{M/xʳM}`.
* Each `c_r = φ_{M/xʳM}` is the Hilbert function of a QUOTIENT of `M`. It is a numerical
  polynomial because `M/xʳM` has a finite filtration by the graded subquotients
  `P_j := xʲM/x^{j+1}M` (`j = 0..r−1`), each a QUOTIENT of `M` (via `xʲ : M ↠ xʲM ↠ P_j`)
  with `x·P_j = 0`; so `module_inv_quotient` + `module_inv_drop_annihilator` give `P_j` the
  witness `t.erase x` (size `< k`), the strong `IH` gives `Δφ_{P_j}` numerical, and
  `numpoly_of_diff` upgrades to `φ_{P_j}` numerical. Then `φ_{M/xʳM} = Σⱼ φ_{P_j}` (finite
  `K'_0` additivity along the filtration) is numerical (`eventualNumpoly_add`).

No submodule ever needs a witness; the false counterexample is therefore never invoked.
The two new open-goal sub-lemmas below isolate (i) the x-annihilated quotient IH-consumer and
(ii) the four-term/stabilization identity producing the two quotient gradings. -/

/-- **(N1) x-annihilated quotient is numerical (the IH consumer).** Self-quantified
over the graded data so it can be applied to a fresh `S`-module. If `x ∈ 𝒮 1`,
`x ∈ t`, `t.card ≤ k`, `x` annihilates `Q` (`∀ q, x • q = 0`), and `Q` carries the
module-generation invariant with witness `t`, then, given the strong `IH`, the Hilbert
function `φ_Q` itself is a numerical polynomial.

PROOF (clean, no further infra): `x · Q = 0` ⇒ by `module_inv_drop_annihilator` the
invariant holds with `t' = t.erase x`, `|t'| = t.card − 1 < k` (since `x ∈ t`); the
strong `IH` at `m = t'.card` gives `Δφ_Q` numerical; `numpoly_of_diff` (with `Q_n = 0`
for `n ≪ 0`, from `Module.Finite` + nonneg grading) upgrades `Δφ_Q` to `φ_Q`. -/
theorem hilbertFun_xann_quotient_isNumpoly (k : ℕ)
    (IH :
      ∀ m : ℕ,
        m < k →
          ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
            [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
            [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
            (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ m) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
            (_ :
              irrelevantIdeal 𝒮 • (⊤ : Submodule S M) =
                Ideal.span (t : Set S) • (⊤ : Submodule S M)),
            IsEventualNumericalPolynomial
              (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1))) :
    ∀ {S Q : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
      [AddCommGroup Q] [Module S Q] [Module.Finite S Q] (𝒬 : ℤ → AddSubgroup Q)
      [SetLike.GradedSMul 𝒮 𝒬] [DirectSum.Decomposition 𝒬] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮) (x : S) (_ : x ∈ 𝒮 1) (t : Finset S) (_ : x ∈ t)
      (_ : t.card ≤ k) (_ : ∀ y ∈ t, y ∈ 𝒮 1) (_ : ∀ q : Q, x • q = (0 : Q))
      (_ : irrelevantIdeal 𝒮 • (⊤ : Submodule S Q) = Ideal.span (t : Set S) • (⊤ : Submodule S Q)),
      IsEventualNumericalPolynomial (hilbertFun 𝒮 𝒬 hneg) := by
  intro S Q _ _ 𝒮 _ _ _ _ 𝒬 _ _ hneg hgen x hx t hxt hcard ht1 hxann hinv
  classical
  set t' : Finset S := t.erase x with ht'
  have hdrop :
    Ideal.span (t : Set S) • (⊤ : Submodule S Q) =
      Ideal.span ((t' : Finset S) : Set S) • (⊤ : Submodule S Q) :=
    module_inv_drop_annihilator x t hxann
  have hinv' :
    irrelevantIdeal 𝒮 • (⊤ : Submodule S Q) =
      Ideal.span ((t' : Finset S) : Set S) • (⊤ : Submodule S Q) := by
    rw [hinv, hdrop]
  have hcard' : t'.card < k := by
    have he : t'.card = t.card - 1 := Finset.card_erase_of_mem hxt
    have hpos : 1 ≤ t.card := Finset.one_le_card.mpr ⟨x, hxt⟩
    omega
  have ht1' : ∀ y ∈ t', y ∈ 𝒮 1 := fun y hy => ht1 y (Finset.mem_of_mem_erase hy)
  have hdiff := IH t'.card hcard' 𝒮 𝒬 hneg hgen t' (le_refl t'.card) ht1' hinv'
  exact numpoly_of_diff (hilbertFun 𝒮 𝒬 hneg) hdiff

omit [IsNoetherianRing S] in
omit [Module.Finite S M] in
/-- **(N2a) `Ideal.span {xʳ} • ⊤` is a homogeneous submodule of `M`.** For `x ∈ 𝒮 1`,
`xʳ ∈ 𝒮 r`, so every element of `Ideal.span {xʳ} • ⊤` has its graded components again in
the submodule (using `gp_decompose_smul_homog` to move the degree-`r` scalar `xʳ` past the
projection). This is what lets the generic `quotGrading`/`quotDecomposition`/`quotGradedSMul`
bundle equip `M ⧸ (Ideal.span {xʳ} • ⊤)` with its graded `S`-module structure.

PROOF SKETCH: an element of `Ideal.span {xʳ} • ⊤` is a finite sum `∑ cᵢ • (xʳ • mᵢ)`; each
`decompose ℳ (xʳ • m) n` is `xʳ • decompose ℳ m (n-r)` (shifted `gp_decompose_smul_homog`
with `d = r`, `xʳ ∈ 𝒮 r` via `SetLike.pow_mem_graded`), hence again in
`Ideal.span {xʳ} • ⊤`. Use `Submodule.smul_induction_on` / `Submodule.IsHomogeneous`
componentwise membership + `decompose` additivity. Mirror the homogeneity part of
`xtorsion_isHomogeneous`. -/
theorem idealSpanPow_smul_top_homog (x : S) (hx : x ∈ 𝒮 1) (r : ℕ) :
    (Ideal.span {x ^ r} • (⊤ : Submodule S M)).IsHomogeneous ℳ := by
  classical
  intro n m hm
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro a ha b _
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    have hxr : x ^ r ∈ 𝒮 r := by simpa using SetLike.pow_mem_graded r hx
    have hcomm : (x ^ r * c) • b = x ^ r • (c • b) := by rw [mul_smul]
    rw [hcomm]
    have hkey := gp_decompose_smul_homog 𝒮 ℳ r (x ^ r) hxr (c • b) (n - r)
    rw [show (r : ℤ) + (n - r) = n by ring] at hkey
    rw [hkey]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [Ideal.mem_span_singleton]
  · intro y z hy hz
    simpa using Submodule.add_mem _ hy hz

omit [IsNoetherianRing S] [GradedRing 𝒮] [Module.Finite S M] in
/-- **(N2b) The module-generation invariant descends to a homogeneous quotient.**
If `N ⊆ M` is `ℳ`-homogeneous and `M` carries the witness `t`, then so does `M ⧸ N`
(the `module_inv_quotient` of the informal proof). PROOF: for any ideal `I`,
`Submodule.map N.mkQ (I • ⊤_M) = I • Submodule.map N.mkQ ⊤_M = I • ⊤_{M⧸N}` (the last step
because `N.mkQ` is surjective so `Submodule.map N.mkQ ⊤ = ⊤`); apply `Submodule.map N.mkQ`
to both sides of `hinv`. Mathlib: `Submodule.map_smul''`, `Submodule.map_top`,
`Submodule.mkQ_surjective`/`Submodule.range_mkQ`. -/
theorem module_inv_quotient (t : Finset S) (N : Submodule S M)
    (hinv :
      irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M)) :
    irrelevantIdeal 𝒮 • (⊤ : Submodule S (M ⧸ N)) =
      Ideal.span (t : Set S) • (⊤ : Submodule S (M ⧸ N)) := by
  have hmap :
    ∀ (I : Ideal S),
      Submodule.map N.mkQ (I • (⊤ : Submodule S M)) = I • (⊤ : Submodule S (M ⧸ N)) := by
    intro I
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  calc
    irrelevantIdeal 𝒮 • (⊤ : Submodule S (M ⧸ N)) =
        Submodule.map N.mkQ (irrelevantIdeal 𝒮 • (⊤ : Submodule S M)) :=
      (hmap _).symm
    _ = Submodule.map N.mkQ (Ideal.span (t : Set S) • (⊤ : Submodule S M)) := by rw [hinv]
    _ = Ideal.span (t : Set S) • (⊤ : Submodule S (M ⧸ N)) := hmap _

/- **(N2c) `φ_Q` is a numerical polynomial for an `xʳ`-annihilated quotient `Q = M/xʳM`
(consumes IH).** Stated over an abstract finite graded `S`-module `Q` carrying the witness
`t` and annihilated by `xʳ` (the caller `hilbertDiff_eq_xpow_quot` instantiates
`Q = M ⧸ (Ideal.span {xʳ} • ⊤)`), to avoid threading the quotient bundle's
`DirectSum.Decomposition` instance through this signature.

PROOF (fixing the `x` versus `xʳ` gap): refine `Q` by the finite filtration
with subquotients `P_j = xʲQ / x^{j+1}Q` (`j = 0..r-1`); each `P_j` is a QUOTIENT of `Q`
(hence of `M`), x-annihilated (`x · P_j = 0`), carrying witness `t` (`module_inv_quotient`),
hence witness `t.erase x` of card `< k` (`module_inv_drop_annihilator`);
`hilbertFun_xann_quotient_isNumpoly k IH … P_j` gives `φ_{P_j}` numerical; finite `K'_0`
additivity along the filtration `φ_Q = Σⱼ φ_{P_j}` (`FinModule.cls_add_of_ses`) +
`eventualNumpoly_add` ⇒ numerical. (Needs the graded structures on `xʲQ`, `P_j` from the `quot*`
bundle + `idealSpanPow_smul_top_homog`.) -/

/-! ### Per-degree `·xʳ` multiplication map and its kernel (for the four-term sequence) -/

/-- **The degree-zero subring `𝒮 0` of a non-negatively graded Noetherian ring is Noetherian.**
For non-negative gradings (`hneg`) the degree-0 projection `S → 𝒮 0` is a surjective ring
homomorphism (cross terms of a product of degree-0 elements land in nonzero degrees, so it
respects multiplication), whence `𝒮 0` is Noetherian as a quotient of the Noetherian `S`.
(Mathlib's `GradedRing.projZeroRingHom'_surjective` / `GradedRing.GradeZero.isNoetherianRing`
both require `CanonicallyOrderedAdd ι`, unavailable for `ι = ℤ`; this rebuilds the projection
ring hom using `hneg`.) -/
theorem gradeZero_isNoetherianRing (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) :
    IsNoetherianRing ↥(𝒮 0) := by
  classical
  -- The degree-0 projection respects multiplication (the place where `hneg` is essential).
  have hmul :
    ∀ a b : S,
      (DirectSum.decompose 𝒮 (a * b) 0 : S) =
        (DirectSum.decompose 𝒮 a 0 : S) * (DirectSum.decompose 𝒮 b 0 : S) := by
    intro a b
    -- A homogeneous factor of strictly positive degree contributes nothing to the
    -- degree-0 component of a product (its cross terms land in nonzero degrees).
    have hpos :
      ∀ (d : ℤ), 0 < d → ∀ (c : S), c ∈ 𝒮 d → (DirectSum.decompose 𝒮 (c * b) 0 : S) = 0 := by
      intro d hd c hc
      rw [← DirectSum.sum_support_decompose 𝒮 b, Finset.mul_sum, coe_decompose_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he0 : e < 0
      · have hsub : (𝒮 e : AddSubgroup S) = ⊥ := hneg e he0
        have hmem : ((DirectSum.decompose 𝒮 b e : 𝒮 e) : S) ∈ 𝒮 e :=
          (DirectSum.decompose 𝒮 b e).property
        simp only [hsub, AddSubgroup.mem_bot] at hmem
        rw [hmem, mul_zero]; simp
      · push Not at he0
        have hbe : ((DirectSum.decompose 𝒮 b e : 𝒮 e) : S) ∈ 𝒮 e :=
          (DirectSum.decompose 𝒮 b e).property
        have hcbe : c * ((DirectSum.decompose 𝒮 b e : 𝒮 e) : S) ∈ 𝒮 (d + e) :=
          SetLike.mul_mem_graded hc hbe
        have hne : d + e ≠ 0 := by omega
        exact DirectSum.decompose_of_mem_ne 𝒮 hcbe hne
    set a0 : S := (DirectSum.decompose 𝒮 a 0 : S) with ha0def
    have ha0mem : a0 ∈ 𝒮 0 := (DirectSum.decompose 𝒮 a 0).property
    set a' : S := a - a0 with ha'def
    have hga' : (DirectSum.decompose 𝒮 a' 0 : S) = 0 := by
      simp [ha'def, ha0def]
    have habsplit : a * b = a0 * b + a' * b := by
      rw [ha'def]; ring
    have key1 : (DirectSum.decompose 𝒮 (a0 * b) 0 : S) = a0 * (DirectSum.decompose 𝒮 b 0 : S) :=
      DirectSum.coe_decompose_mul_of_left_mem_zero 𝒮 ha0mem
    have key2 : (DirectSum.decompose 𝒮 (a' * b) 0 : S) = 0 := by
      rw [← DirectSum.sum_support_decompose 𝒮 a', Finset.sum_mul, coe_decompose_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [DFinsupp.mem_support_toFun] at hd
      have hmemd : ((DirectSum.decompose 𝒮 a' d : 𝒮 d) : S) ∈ 𝒮 d :=
        (DirectSum.decompose 𝒮 a' d).property
      by_cases hdneg : d < 0
      · exfalso
        have hsub : (𝒮 d : AddSubgroup S) = ⊥ := hneg d hdneg
        apply hd; apply Subtype.ext
        simp only [hsub, AddSubgroup.mem_bot] at hmemd
        simp [hmemd]
      · push Not at hdneg
        by_cases hd0 : d = 0
        · exfalso; apply hd; subst hd0
          exact
            Subtype.ext
              (by
                rw [hga']; rfl)
        · have hdpos : 0 < d := lt_of_le_of_ne hdneg (Ne.symm hd0)
          exact hpos d hdpos _ hmemd
    rw [habsplit, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, key1, key2,
      add_zero, ha0def]
  -- The degree-0 component of `1` is `1`.
  have hone : (DirectSum.decompose 𝒮 (1 : S) 0 : S) = 1 :=
    DirectSum.decompose_of_mem_same 𝒮 (SetLike.one_mem_graded 𝒮)
  -- Assemble the degree-0 projection as a surjective ring homomorphism `S →+* ↥(𝒮 0)`.
  let π : S →+* ↥(𝒮 0) :=
    { toFun := fun a => ⟨(DirectSum.decompose 𝒮 a 0 : S), (DirectSum.decompose 𝒮 a 0).property⟩
      map_one' := by
        apply Subtype.ext; simpa using hone
      map_mul' := by
        intro a b; apply Subtype.ext; simpa using hmul a b
      map_zero' := by
        apply Subtype.ext; simp
      map_add' := by
        intro a b; apply Subtype.ext; simp }
  have hsurj : Function.Surjective π := by
    intro y
    refine ⟨(y : S), ?_⟩
    apply Subtype.ext
    change (DirectSum.decompose 𝒮 (y : S) 0 : S) = (y : S)
    exact DirectSum.decompose_of_mem_same 𝒮 y.property
  exact isNoetherianRing_of_surjective S ↥(𝒮 0) π hsurj

/-- For `x ∈ 𝒮 1`, multiplication by `xʳ` sends `ℳ n` into `ℳ (n+r)` (degree shift by `r`),
giving an `𝒮 0`-linear map `μ_{r,n} : ℳ n → ℳ (n+r)`. -/
noncomputable def xpowDegMap (x : S) (hx : x ∈ 𝒮 1) (r : ℕ) (n : ℤ) :
    ↥(ℳ n) →ₗ[↥(𝒮 0)] ↥(ℳ (n + r)) where
  toFun m :=
    ⟨x ^ r • (m : M), by
      have hxr : x ^ r ∈ 𝒮 r := by simpa using SetLike.pow_mem_graded r hx
      have := gp_hsmul_mem 𝒮 ℳ r n (x ^ r) hxr (m : M) m.property
      simpa [add_comm] using this⟩
  map_add' a b := by
    ext; simp [smul_add]
  map_smul' s m := by
    ext
    simp only [gradePieceSMul_coe, RingHom.id_apply]
    rw [smul_comm]

/-- The kernel submodule of `μ_{r,n}` (a submodule of the finite `𝒮 0`-module `ℳ n`). -/
noncomputable def xpowDegKerSub (x : S) (hx : x ∈ 𝒮 1) (r : ℕ) (n : ℤ) : Submodule ↥(𝒮 0) ↥(ℳ n) :=
  LinearMap.ker (xpowDegMap 𝒮 ℳ x hx r n)

/-- The kernel of `μ_{r,n}`, packaged as a finite `𝒮 0`-module (it is a submodule of the
finite module `ℳ n`, and `𝒮 0` is Noetherian since `S` is). -/
noncomputable def xpowDegKerFin (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (x : S) (hx : x ∈ 𝒮 1) (r : ℕ)
    (n : ℤ) : FinModule ↥(𝒮 0)
    where
  carrier := ↥(xpowDegKerSub 𝒮 ℳ x hx r n)
  finite := by
    have : Module.Finite ↥(𝒮 0) ↥(ℳ n) := gradedPiece_finite 𝒮 ℳ hneg n
    have : IsNoetherianRing ↥(𝒮 0) := gradeZero_isNoetherianRing 𝒮 hneg
    have : IsNoetherian ↥(𝒮 0) ↥(ℳ n) := isNoetherian_of_isNoetherianRing_of_finite _ _
    exact Module.Finite.of_injective (xpowDegKerSub 𝒮 ℳ x hx r n).subtype Subtype.val_injective
end Main


end Worker3EulerSource25

section Worker3EulerSource26

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.Polynomiality, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# The Hilbert function is a numerical polynomial

The four-term class identity for multiplication by `xʳ`, the `x`-power induction step, and
the main theorem `hilbertFun_isNumericalPolynomial` (Stacks Proposition 10.58.7, Tag 00K1).
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

/-- The fibre map `ℳ i → quotGrading ℳ N i` is `𝒮 0`-linear and surjective, with kernel `N`. -/
private theorem exists_quotFiber_linearMap {S M : Type u} [CommRing S] (𝒮 : ℤ → AddSubgroup S)
    [GradedRing 𝒮] [AddCommGroup M] [Module S M] (ℳ : ℤ → AddSubgroup M)
    [SetLike.GradedSMul 𝒮 ℳ] (N : Submodule S M) (i : ℤ) :
    ∃ g : ↥(ℳ i) →ₗ[↥(𝒮 0)] ↥(quotGrading ℳ N i),
      Function.Surjective g ∧ ∀ m : ↥(ℳ i), g m = 0 ↔ (m : M) ∈ N := by
  refine ⟨{ toFun := fun m => quotFiber ℳ N i m
            map_add' := fun a b => by simp
            map_smul' := fun s m => by
              apply Subtype.ext
              rw [RingHom.id_apply, quotFiber_coe, gradePieceSMul_coe, gradePieceSMul_coe,
                quotFiber_coe, Submodule.mkQ_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_smul] }, quotFiber_surj ℳ N i, fun m => ?_⟩
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero N

/-- `a` annihilates the quotient of a module by `Ideal.span {a} • ⊤`. -/
private theorem smul_eq_zero_of_mem_quot_span_smul_top {S M : Type u} [CommRing S]
    [AddCommGroup M] [Module S M] (a : S)
    (q : M ⧸ (Ideal.span {a} • (⊤ : Submodule S M))) : a • q = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The Hilbert function vanishes in degrees whose graded piece is a subsingleton. -/
private theorem hilbertFun_eq_zero_of_subsingleton {S M : Type u} [CommRing S]
    [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮] [AddCommGroup M] [Module S M]
    [Module.Finite S M] (ℳ : ℤ → AddSubgroup M) [SetLike.GradedSMul 𝒮 ℳ]
    [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (n : ℤ)
    [Subsingleton ↥(ℳ n)] : hilbertFun 𝒮 ℳ hneg n = 0 := by
  have : Subsingleton (gradedFinModule 𝒮 ℳ hneg n).carrier := ‹Subsingleton ↥(ℳ n)›
  exact FinModule.cls_zero_of_subsingleton (gradedFinModule 𝒮 ℳ hneg n)

section Main

variable {S M : Type u}
variable [CommRing S] [IsNoetherianRing S]
variable (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
variable [AddCommGroup M] [Module S M] [Module.Finite S M]
variable (ℳ : ℤ → AddSubgroup M)
variable [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ]

/-- **(4a) Per-degree four-term `·xʳ` additivity identity.** For `x ∈ 𝒮 1`,
`r : ℕ`, a homogeneous `N = Ideal.span {xʳ} • ⊤` with its quotient grading `𝒬 = quotGrading ℳ N`
(decomposition supplied as `dec`), and any degree `n`:
`[ker μ_{r,n}] = [ℳ n] − [ℳ (n+r)] + [(M/xʳM)_{n+r}]` in `K'_0(𝒮 0)`.

PROOF: two SES of finite `𝒮 0`-modules together with `FinModule.cls_add_of_ses`:
(i) `0 → ker μ → ℳ n → im μ → 0` ⇒ `[ℳ n] = [ker μ] + [im μ]`;
(ii) `0 → im μ → ℳ (n+r) → (M/xʳM)_{n+r} → 0` ⇒ `[ℳ (n+r)] = [im μ] + [(M/xʳM)_{n+r}]`,
using `(xʳM)_{n+r} = xʳ·M_n = im μ` (homogeneous decomposition uniqueness, `(∗)`) and the
quotient-grading identification `(M/xʳM)_{n+r} ≅ M_{n+r}/(xʳM)_{n+r}` (`(∗∗)`, the `quotGrading`
bundle). Eliminate `[im μ]`. -/
theorem xpow_four_term_class (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (x : S) (hx : x ∈ 𝒮 1) (r : ℕ)
    (n : ℤ)
    [dec : DirectSum.Decomposition (quotGrading ℳ (Ideal.span {x ^ r} • (⊤ : Submodule S M)))] :
    (xpowDegKerFin 𝒮 ℳ hneg x hx r n).cls =
      hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n + r) +
        hilbertFun 𝒮 (quotGrading ℳ (Ideal.span {x ^ r} • (⊤ : Submodule S M))) hneg (n + r) := by
  -- two SES + FinModule.cls_add_of_ses.
  classical
  have : IsNoetherianRing ↥(𝒮 0) := gradeZero_isNoetherianRing 𝒮 hneg
  set N : Submodule S M := Ideal.span {x ^ r} • (⊤ : Submodule S M) with hN
  have hNhomog : N.IsHomogeneous ℳ := idealSpanPow_smul_top_homog 𝒮 ℳ x hx r
  set μ := xpowDegMap 𝒮 ℳ x hx r n with hμ
  -- coercion fact for μ
  have hμcoe : ∀ m : ↥(ℳ n), ((μ m : ↥(ℳ (n + r))) : M) = x ^ r • (m : M) := fun m => rfl
  -- finiteness of ℳ (n+r) over 𝒮 0
  have hfinnr : Module.Finite ↥(𝒮 0) ↥(ℳ (n + r)) := gradedPiece_finite 𝒮 ℳ hneg (n + r)
  have : IsNoetherian ↥(𝒮 0) ↥(ℳ (n + r)) := isNoetherian_of_isNoetherianRing_of_finite _ _
  -- the image FinModule
  have himfin : Module.Finite ↥(𝒮 0) ↥(LinearMap.range μ) :=
    Module.Finite.of_injective (LinearMap.range μ).subtype Subtype.val_injective
  let imFin : FinModule ↥(𝒮 0) := { carrier := ↥(LinearMap.range μ), finite := himfin }
  -- SES (I): 0 → ker μ → ℳ n → im μ → 0
  have hI :
    (gradedFinModule 𝒮 ℳ hneg n).cls = (xpowDegKerFin 𝒮 ℳ hneg x hx r n).cls + imFin.cls := by
    refine
      FinModule.cls_add_of_ses (gradedFinModule 𝒮 ℳ hneg n) (xpowDegKerFin 𝒮 ℳ hneg x hx r n) imFin
        (LinearMap.ker μ).subtype μ.rangeRestrict Subtype.val_injective μ.surjective_rangeRestrict
        ?_
    exact (Submodule.range_subtype (LinearMap.ker μ)).trans (LinearMap.ker_rangeRestrict μ).symm
  -- the surjection g : ℳ (n+r) → (quotGrading)_{n+r}, with kernel `N ∩ ℳ (n+r)`
  obtain ⟨g, hgsurj, hg0⟩ := exists_quotFiber_linearMap 𝒮 ℳ N (n + r)
  -- range μ = ker g (the (∗) identification)
  have hkerg : LinearMap.range μ = LinearMap.ker g := by
    ext w
    rw [LinearMap.mem_ker, hg0]
    constructor
    · rintro ⟨m, rfl⟩
      rw [hμcoe, hN]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    · -- the homogeneity argument (∗)
      intro hwN
      -- (w:M) = x^r • y for some y
      have hex : ∃ y : M, (w : M) = x ^ r • y := by
        rw [hN] at hwN
        refine Submodule.smul_induction_on hwN ?_ ?_
        · intro a ha b _
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨c, rfl⟩ := ha
          exact ⟨c • b, by rw [mul_smul]⟩
        · rintro y z ⟨py, hpy⟩ ⟨pz, hpz⟩
          exact ⟨py + pz, by rw [smul_add, ← hpy, ← hpz]⟩
      obtain ⟨y, hy⟩ := hex
      -- the degree-n component of y maps onto w
      set yn : M := (DirectSum.decompose ℳ y n : M) with hyn
      have hynmem : yn ∈ ℳ n := (DirectSum.decompose ℳ y n).property
      have hxr : x ^ r ∈ 𝒮 r := by simpa using SetLike.pow_mem_graded r hx
      have hwhomog : (DirectSum.decompose ℳ (w : M) (n + r) : M) = (w : M) :=
        DirectSum.decompose_of_mem_same ℳ w.property
      have hkey : (DirectSum.decompose ℳ (x ^ r • y) (r + n) : M) = x ^ r • yn :=
        gp_decompose_smul_homog 𝒮 ℳ r (x ^ r) hxr y n
      have hwxy : (w : M) = x ^ r • yn := by
        rw [← hwhomog, hy, show n + (r : ℤ) = r + n by ring, hkey]
      exact ⟨⟨yn, hynmem⟩, Subtype.ext (by rw [hμcoe]; exact hwxy.symm)⟩
  -- SES (II): 0 → im μ → ℳ (n+r) → (quotGrading)_{n+r} → 0
  have hII :
    (gradedFinModule 𝒮 ℳ hneg (n + r)).cls =
      imFin.cls + (gradedFinModule 𝒮 (quotGrading ℳ N) hneg (n + r)).cls := by
    refine
      FinModule.cls_add_of_ses (gradedFinModule 𝒮 ℳ hneg (n + r)) imFin
        (gradedFinModule 𝒮 (quotGrading ℳ N) hneg (n + r)) (LinearMap.range μ).subtype g
        Subtype.val_injective hgsurj ?_
    exact (Submodule.range_subtype (LinearMap.range μ)).trans hkerg
  -- combine: hilbertFun unfolds to gradedFinModule.cls
  change (xpowDegKerFin 𝒮 ℳ hneg x hx r n).cls = _
  rw [hilbertFun, hilbertFun, hilbertFun]
  -- hI: [ℳ n] = ker.cls + imFin.cls ; hII: [ℳ(n+r)] = imFin.cls + [quot]
  change
    (xpowDegKerFin 𝒮 ℳ hneg x hx r n).cls =
      (gradedFinModule 𝒮 ℳ hneg n).cls - (gradedFinModule 𝒮 ℳ hneg (n + r)).cls +
        (gradedFinModule 𝒮 (quotGrading ℳ N) hneg (n + r)).cls
  rw [hI, hII]; abel
/-- **(N2c-step identity) One step of the x-power induction, as a class identity.**
For `x ∈ 𝒮 1` and a finite graded module `Q` with `x^{r+1} • Q = 0`, with the two
homogeneous submodules `xQ := Ideal.span {x} • ⊤` and `K := LinearMap.ker (·x : Q →ₗ Q)`
(both homogeneous), one has, for ALL `m : ℤ`,
  `φ_Q(m) = φ_{Q/K}(m-1) + φ_{Q/xQ}(m)`,
where `Q/K` carries the `quotGrading` `quotDecomposition` from `hK` and `Q/xQ` from `hxQ`.

PROOF: the four-term `·x` identity `xpow_four_term_class` at
exponent `1` and degree `n = m-1` gives `[ker μ_{1,n}] = φ_Q(n) - φ_Q(n+1) + φ_{Q/xQ}(n+1)`;
the SES `0 → (K)_n → Q_n → (Q/K)_n → 0` (the `quotGrading` of `K` at degree `n`)
gives `φ_{Q/K}(n) = φ_Q(n) - [ker μ_{1,n}]` (here `(K)_n = ker μ_{1,n}` since `K = ker(·x)`).
Substitute and reindex `m = n+1`. -/
theorem hilbertFun_xpow_step_identity (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (x : S) (hx : x ∈ 𝒮 1)
    [decxQ : DirectSum.Decomposition (quotGrading ℳ (Ideal.span {x} • (⊤ : Submodule S M)))]
    [decK :
      DirectSum.Decomposition (quotGrading ℳ (LinearMap.ker (DistribSMul.toLinearMap S M x)))] :
    ∀ m : ℤ,
      hilbertFun 𝒮 ℳ hneg m =
        hilbertFun 𝒮 (quotGrading ℳ (LinearMap.ker (DistribSMul.toLinearMap S M x))) hneg (m - 1) +
          hilbertFun 𝒮 (quotGrading ℳ (Ideal.span {x} • (⊤ : Submodule S M))) hneg m := by
  classical
  have : IsNoetherianRing ↥(𝒮 0) := gradeZero_isNoetherianRing 𝒮 hneg
  intro m
  set n : ℤ := m - 1 with hndef
  have hn1 : n + (1 : ℤ) = m := by
    rw [hndef]; ring
  set N : Submodule S M := Ideal.span {x} • (⊤ : Submodule S M) with hN
  set K : Submodule S M := LinearMap.ker (DistribSMul.toLinearMap S M x) with hK
  -- Step A: the four-term identity at exponent 1.
  let decN1 :
    DirectSum.Decomposition (quotGrading ℳ (Ideal.span {x ^ 1} • (⊤ : Submodule S M))) := by
    rw [pow_one]; exact decxQ
  have hA := xpow_four_term_class 𝒮 ℳ hneg x hx 1 n (dec := decN1)
  -- Reconcile span {x^1} with span {x} = N.
  -- now hA : (xpowDegKerFin … 1 n).cls
  --        = hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n + 1)
  --          + hilbertFun 𝒮 (quotGrading ℳ N) hneg (n + 1)
  -- Step B: the SES 0 → ker μ → ℳ n → (M/K)_n → 0.
  set μ := xpowDegMap 𝒮 ℳ x hx 1 n with hμ
  have hμcoe : ∀ q : ↥(ℳ n), ((μ q : ↥(ℳ (n + 1))) : M) = x ^ 1 • (q : M) := fun q => rfl
  -- the surjection g : ℳ n → (quotGrading ℳ K) n, with kernel `K ∩ ℳ n`
  obtain ⟨g, hgsurj, hg0⟩ := exists_quotFiber_linearMap 𝒮 ℳ K n
  -- ker μ = ker g
  have hkerμg : LinearMap.ker μ = LinearMap.ker g := by
    ext q
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hg0, Subtype.ext_iff, hμcoe, ZeroMemClass.coe_zero,
      hK, LinearMap.mem_ker, pow_one]
    rfl
  -- SES (B): [ℳ n] = [ker μ] + [(M/K)_n]
  have hB :
    (gradedFinModule 𝒮 ℳ hneg n).cls =
      (xpowDegKerFin 𝒮 ℳ hneg x hx 1 n).cls +
        (gradedFinModule 𝒮 (quotGrading ℳ K) hneg n).cls := by
    refine
      FinModule.cls_add_of_ses (gradedFinModule 𝒮 ℳ hneg n) (xpowDegKerFin 𝒮 ℳ hneg x hx 1 n)
        (gradedFinModule 𝒮 (quotGrading ℳ K) hneg n) (LinearMap.ker μ).subtype g
        Subtype.val_injective hgsurj ?_
    exact (Submodule.range_subtype (LinearMap.ker μ)).trans hkerμg
  -- Step C: assemble. First convert hA's `span {x^1}` term and index `n+1` to `N`, `m`.
  have hspan : (Ideal.span {x ^ 1} • (⊤ : Submodule S M)) = N := by rw [hN, pow_one]
  have hidx : n + ((1 : ℕ) : ℤ) = m := by
    push_cast; rw [hndef]; ring
  -- Transport the quotient-piece hilbertFun across the submodule equality `span{x^1}•⊤ = N`.
  have htrans :
    ∀ (P : Submodule S M) [instP : DirectSum.Decomposition (quotGrading ℳ P)],
      P = N → hilbertFun 𝒮 (quotGrading ℳ P) hneg m = hilbertFun 𝒮 (quotGrading ℳ N) hneg m := by
    intro P instP hPN
    subst hPN
    congr 1
  -- Build hA in the N, m form.
  have hA' :
    (xpowDegKerFin 𝒮 ℳ hneg x hx 1 n).cls =
      hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg m + hilbertFun 𝒮 (quotGrading ℳ N) hneg m := by
    rw [hidx] at hA
    rw [hA]
    rw [htrans (Ideal.span {x ^ 1} • (⊤ : Submodule S M)) hspan]
  -- unfold hilbertFun everywhere to gradedFinModule classes
  change hilbertFun 𝒮 ℳ hneg m = _
  -- goal index m-1 = n (defeq), m
  simp only [hilbertFun] at hA' ⊢
  rw [hB] at hA'
  -- hA' : kerfin.cls = (kerfin.cls + (gp (quot K) n).cls) - (gp ℳ m).cls + (gp (quot N) m).cls
  -- goal : (gp ℳ m).cls = (gp (quot K) n).cls + (gp (quot N) m).cls
  -- AddCommGroup algebra: cancel kerfin.cls and solve for (gp ℳ m).cls.
  change
    (gradedFinModule 𝒮 ℳ hneg m).cls =
      (gradedFinModule 𝒮 (quotGrading ℳ K) hneg n).cls +
        (gradedFinModule 𝒮 (quotGrading ℳ N) hneg m).cls
  have hzero :
    (gradedFinModule 𝒮 (quotGrading ℳ K) hneg n).cls - (gradedFinModule 𝒮 ℳ hneg m).cls +
        (gradedFinModule 𝒮 (quotGrading ℳ N) hneg m).cls =
      0 := by
    have h := hA'
    -- h : kerfin = kerfin + (K - M + N), so the parenthesized part is 0
    rw [eq_comm, ← sub_eq_zero] at h
    rw [← h]; abel
  rw [← sub_eq_zero]
  have hrw :
    (gradedFinModule 𝒮 ℳ hneg m).cls -
        ((gradedFinModule 𝒮 (quotGrading ℳ K) hneg n).cls +
          (gradedFinModule 𝒮 (quotGrading ℳ N) hneg m).cls) =
      -((gradedFinModule 𝒮 (quotGrading ℳ K) hneg n).cls - (gradedFinModule 𝒮 ℳ hneg m).cls +
          (gradedFinModule 𝒮 (quotGrading ℳ N) hneg m).cls) := by
    abel
  rw [hrw, hzero, neg_zero]

/-- **(N2c-aux) Generalized x-power-annihilated quotient is numerical (induction on the
exponent `r`).** Self-quantified over fresh graded data so the recursion at exponent `r`
applies to a fresh quotient. If `x^r • Q = 0` then `φ_Q` is a numerical polynomial.

PROOF (induction on `r`):
* `r = 0`: `x^0 • q = q = 0`, so `Q` is `Subsingleton`, each `Q_n` subsingleton,
  `φ_Q ≡ 0` (`FinModule.cls_zero_of_subsingleton`), numpoly (`numpoly_of_eventually_zero`).
* `r+1`: `x^{r+1} • Q = 0`. Let `xQ = span{x}•⊤`, `K = ker(·x)`.
  - `Q/xQ` is x-annihilated (quotient ⇒ witness `t`); `hilbertFun_xann_quotient_isNumpoly`
    ⇒ `φ_{Q/xQ}` numpoly.
  - `Q/K` is a quotient (witness `t`) and `x^r`-annihilated (`x^{r+1}q=0` ⇒ `x^r q ∈ K`);
    the IH at `r` gives `φ_{Q/K}` numpoly.
  - `hilbertFun_xpow_step_identity` ⇒ `φ_Q(m) = φ_{Q/K}(m-1) + φ_{Q/xQ}(m)`, so
    `φ_Q = numpoly_shift_down φ_{Q/K} + φ_{Q/xQ}` numpoly (`eventualNumpoly_add`). -/
theorem hilbertFun_xpowann_isNumpoly_aux (k : ℕ)
    (IH :
      ∀ m : ℕ,
        m < k →
          ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
            [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
            [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
            (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ m) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
            (_ :
              irrelevantIdeal 𝒮 • (⊤ : Submodule S M) =
                Ideal.span (t : Set S) • (⊤ : Submodule S M)),
            IsEventualNumericalPolynomial
              (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1))) :
    ∀ (r : ℕ) {S Q : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S)
      [GradedRing 𝒮] [AddCommGroup Q] [Module S Q] [Module.Finite S Q] (𝒬 : ℤ → AddSubgroup Q)
      [SetLike.GradedSMul 𝒮 𝒬] [DirectSum.Decomposition 𝒬] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮) (x : S) (_ : x ∈ 𝒮 1) (t : Finset S) (_ : x ∈ t)
      (_ : t.card ≤ k) (_ : ∀ y ∈ t, y ∈ 𝒮 1) (_ : ∀ q : Q, x ^ r • q = (0 : Q))
      (_ : irrelevantIdeal 𝒮 • (⊤ : Submodule S Q) = Ideal.span (t : Set S) • (⊤ : Submodule S Q)),
      IsEventualNumericalPolynomial (hilbertFun 𝒮 𝒬 hneg) := by
  intro r
  induction r with
  | zero =>
    intro S Q _ _ 𝒮 _ _ _ _ 𝒬 _ _ hneg hgen x hx t hxt hcard ht1 hxann hinv
    have hsub0 : Subsingleton Q :=
      ⟨fun a b => by
        have ha : x ^ 0 • a = 0 := hxann a
        have hb : x ^ 0 • b = 0 := hxann b
        simp only [pow_zero, one_smul] at ha hb
        rw [ha, hb]⟩
    apply numpoly_of_eventually_zero
    apply Filter.Eventually.of_forall
    intro n
    have : Subsingleton ↥(𝒬 n) := ⟨fun a b => Subtype.ext (hsub0.elim _ _)⟩
    exact hilbertFun_eq_zero_of_subsingleton 𝒮 𝒬 hneg n
  | succ r IHr =>
    intro S Q _ _ 𝒮 _ _ _ _ 𝒬 _ _ hneg hgen x hx t hxt hcard ht1 hxann hinv
    classical
    set xQ : Submodule S Q := Ideal.span {x} • (⊤ : Submodule S Q) with hxQdef
    set K : Submodule S Q := LinearMap.ker (DistribSMul.toLinearMap S Q x) with hKdef
    -- Homogeneity of xQ
    have hxQhomog : xQ.IsHomogeneous 𝒬 := by
      simpa [hxQdef, pow_one] using idealSpanPow_smul_top_homog 𝒮 𝒬 x hx 1
    -- Homogeneity of K = ker(·x)
    have hKhomog : K.IsHomogeneous 𝒬 := by
      intro n q hq
      rw [hKdef, LinearMap.mem_ker] at hq
      have hxq : x • q = 0 := by simpa using hq
      rw [hKdef, LinearMap.mem_ker]
      change x • (DirectSum.decompose 𝒬 q n : Q) = 0
      have hkey := gp_decompose_smul_homog 𝒮 𝒬 1 x hx q n
      rw [show (1 : ℤ) + n = 1 + n by rfl] at hkey
      rw [← hkey, hxq]
      simp
    -- Decomposition instances for the two quotients
    let decxQ : DirectSum.Decomposition (quotGrading 𝒬 xQ) := quotDecomposition 𝒬 xQ hxQhomog
    let decK : DirectSum.Decomposition (quotGrading 𝒬 K) := quotDecomposition 𝒬 K hKhomog
    -- Q/xQ is x-annihilated
    have hxann_xQ : ∀ qb : Q ⧸ xQ, x • qb = 0 := smul_eq_zero_of_mem_quot_span_smul_top x
    have hinv_xQ := module_inv_quotient 𝒮 t xQ hinv
    have hQxQ :=
      hilbertFun_xann_quotient_isNumpoly k IH 𝒮 (quotGrading 𝒬 xQ) hneg hgen x hx t hxt hcard ht1
        hxann_xQ hinv_xQ
    -- Q/K is x^r-annihilated
    have hxann_K : ∀ qb : Q ⧸ K, x ^ r • qb = 0 := by
      intro qb
      obtain ⟨q, rfl⟩ := K.mkQ_surjective qb
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hKdef,
        LinearMap.mem_ker]
      change x • (x ^ r • q) = 0
      rw [← mul_smul, ← pow_succ']
      exact hxann q
    have hinv_K := module_inv_quotient 𝒮 t K hinv
    have hQK := IHr 𝒮 (quotGrading 𝒬 K) hneg hgen x hx t hxt hcard ht1 hxann_K hinv_K
    -- Step identity
    have hstep := hilbertFun_xpow_step_identity 𝒮 𝒬 hneg x hx
    -- Assemble
    have heq :
      (hilbertFun 𝒮 𝒬 hneg) = fun m =>
        hilbertFun 𝒮 (quotGrading 𝒬 K) hneg (m - 1) + hilbertFun 𝒮 (quotGrading 𝒬 xQ) hneg m := by
      funext m; exact hstep m
    rw [heq]
    exact eventualNumpoly_add _ _ (numpoly_shift_down _ hQK) hQxQ

/-- Inductive step for a module annihilated by a power of a degree-one element: the Hilbert
function of such a quotient is eventually a numerical polynomial. -/
theorem hilbertFun_quot_xpow_isNumpoly (k : ℕ)
    (IH :
      ∀ m : ℕ,
        m < k →
          ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
            [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
            [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
            (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ m) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
            (_ :
              irrelevantIdeal 𝒮 • (⊤ : Submodule S M) =
                Ideal.span (t : Set S) • (⊤ : Submodule S M)),
            IsEventualNumericalPolynomial
              (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1))) :
    ∀ {S Q : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
      [AddCommGroup Q] [Module S Q] [Module.Finite S Q] (𝒬 : ℤ → AddSubgroup Q)
      [SetLike.GradedSMul 𝒮 𝒬] [DirectSum.Decomposition 𝒬] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮) (x : S) (_ : x ∈ 𝒮 1) (r : ℕ) (t : Finset S) (_ : x ∈ t)
      (_ : t.card ≤ k) (_ : ∀ y ∈ t, y ∈ 𝒮 1) (_ : ∀ q : Q, x ^ r • q = (0 : Q))
      (_ : irrelevantIdeal 𝒮 • (⊤ : Submodule S Q) = Ideal.span (t : Set S) • (⊤ : Submodule S Q)),
      IsEventualNumericalPolynomial (hilbertFun 𝒮 𝒬 hneg) := by
  intro S Q _ _ 𝒮 _ _ _ _ 𝒬 _ _ hneg hgen x hx r t hxt hcard ht1 hxann hinv
  exact hilbertFun_xpowann_isNumpoly_aux k IH r 𝒮 𝒬 hneg hgen x hx t hxt hcard ht1 hxann hinv

omit [DirectSum.Decomposition ℳ] in
/-- **(4b) Noetherian kernel stabilization.** Since `M` is a finite
module over the Noetherian ring `S`, the ascending chain `ker(xʳ : M → M)` stabilizes: there is
`r₀` with `ker(x^{r₀+1} : M → M) = ker(x^{r₀} : M → M)` (as `S`-submodules of `M`). Consequently
the per-degree kernels of `μ_{r₀+1,n}` and `μ_{r₀,n}` coincide (as `𝒮 0`-submodules of `ℳ n`).

PROOF: `IsNoetherian S M` (from `[IsNoetherianRing S]` + `[Module.Finite S M]`); apply
`LinearMap.eventually_iSup_ker_pow_eq` (or `monotone`-chain stabilization) to
`LinearMap.toSpanSingleton`/`(LinearMap.mulLeft ...)`-style `·x` map; the degreewise statement
follows since `m ∈ ℳ n` with `x^{r₀+1} • m = 0` ⇔ `x^{r₀} • m = 0` once the submodule kernels
are equal. -/
theorem xpow_ker_stabilizes (x : S) (hx : x ∈ 𝒮 1) :
    ∃ r₀ : ℕ, ∀ (n : ℤ), xpowDegKerSub 𝒮 ℳ x hx (r₀ + 1) n = xpowDegKerSub 𝒮 ℳ x hx r₀ n := by
  have : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  -- multiplication-by-x map and the fact that its r-th power is multiplication by x^r
  set f : M →ₗ[S] M := LinearMap.lsmul S M x with hf
  have hfpow : ∀ (r : ℕ) (y : M), (f ^ r) y = x ^ r • y := by
    intro r
    induction r with
    | zero =>
      intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih, hf, LinearMap.lsmul_apply, pow_succ, mul_smul]
  -- coercion fact for the degreewise map
  have hcoe :
    ∀ (r : ℕ) (n : ℤ) (m : ↥(ℳ n)),
      ((xpowDegMap 𝒮 ℳ x hx r n m : ↥(ℳ (n + r))) : M) = x ^ r • (m : M) :=
    fun r n m => rfl
  -- the global kernel chain stabilizes
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_iSup_ker_pow_eq f)
  refine ⟨N, ?_⟩
  intro n
  have hglob : LinearMap.ker (f ^ (N + 1)) = LinearMap.ker (f ^ N) := by
    have h1 := hN (N + 1) (Nat.le_succ N)
    have h2 := hN N (le_refl N)
    rw [← h1, ← h2]
  apply Submodule.ext
  intro m
  rw [xpowDegKerSub, xpowDegKerSub, LinearMap.mem_ker, LinearMap.mem_ker]
  rw [Subtype.ext_iff, Subtype.ext_iff, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, hcoe, hcoe]
  have e1 : x ^ (N + 1) • (m : M) = 0 ↔ (m : M) ∈ LinearMap.ker (f ^ (N + 1)) := by
    rw [LinearMap.mem_ker, hfpow]
  have e2 : x ^ N • (m : M) = 0 ↔ (m : M) ∈ LinearMap.ker (f ^ N) := by
    rw [LinearMap.mem_ker, hfpow]
  rw [e1, e2, hglob]

/-- **(N2d) The four-term `·xʳ` additivity identity + Noetherian kernel cancellation.**
Pure `K'_0` additivity + Noetherian stabilization, NO `IH`. Produces the exponent `r₀` and
two fresh finite graded `S`-modules `Q1, Q2` (intended `Q1 = M/x^{r₀}M`, `Q2 = M/x^{r₀+1}M`)
each `xʳ`-annihilated (`r = r₀`, resp. `r₀+1`) and carrying the witness `t`, such that for
all `m`:  `Δφ_M(m) = φ_{Q2}(m) − φ_{Q1}(m−1)`. Bundles the quotient construction (via
`idealSpanPow_smul_top_homog` + `quotGrading`/`quotDecomposition`/`quotGradedSMul` +
`module_inv_quotient`) with the four-term/stabilization identity, so that
`hilbertDiff_eq_xpow_quot` only combines it with `hilbertFun_quot_xpow_isNumpoly`.

PROOF (Step 2): four-term degreewise exact sequence for `·xʳ`
`0 → (ker xʳ)_n → M_n →^{·xʳ} M_{n+r} → (M/xʳM)_{n+r} → 0` ⇒ (twice `FinModule.cls_add_of_ses`)
`[ker xʳ_n] = [M_n] − [M_{n+r}] + [(M/xʳM)_{n+r}]`; `ker xʳ` stabilizes (Noetherian,
`LinearMap.eventually_iSup_ker_pow_eq`) at `r₀` ⇒ subtracting at `r₀+1`,`r₀` cancels the
kernel term ⇒ the identity (reindex `m = n+r₀+1`). The witness on each quotient is
`module_inv_quotient`; `xʳ`-annihilation is `x^r • (M/xʳM) = 0` (immediate). -/
theorem hilbertDiff_xpow_quot_identity (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (x : S) (hx : x ∈ 𝒮 1)
    (t : Finset S)
    (hinv :
      irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M)) :
    ∃ (r₀ : ℕ) (Q1 : Type u) (_ : AddCommGroup Q1) (_ : Module S Q1) (_ : Module.Finite S Q1) (𝒬1 :
      ℤ → AddSubgroup Q1) (_ : SetLike.GradedSMul 𝒮 𝒬1) (_ : DirectSum.Decomposition 𝒬1) (Q2 :
      Type u) (_ : AddCommGroup Q2) (_ : Module S Q2) (_ : Module.Finite S Q2) (𝒬2 :
      ℤ → AddSubgroup Q2) (_ : SetLike.GradedSMul 𝒮 𝒬2) (_ : DirectSum.Decomposition 𝒬2),
      (∀ q : Q1, x ^ r₀ • q = (0 : Q1)) ∧
        (∀ q : Q2, x ^ (r₀ + 1) • q = (0 : Q2)) ∧
        (irrelevantIdeal 𝒮 • (⊤ : Submodule S Q1) =
          Ideal.span (t : Set S) • (⊤ : Submodule S Q1)) ∧
        (irrelevantIdeal 𝒮 • (⊤ : Submodule S Q2) =
          Ideal.span (t : Set S) • (⊤ : Submodule S Q2)) ∧
        (∀ m : ℤ,
          hilbertFun 𝒮 ℳ hneg m - hilbertFun 𝒮 ℳ hneg (m - 1) =
            hilbertFun 𝒮 𝒬2 hneg m - hilbertFun 𝒮 𝒬1 hneg (m - 1)) := by
  classical
  -- Stabilization exponent for the `·xʳ` kernel chain.
  obtain ⟨r₀, hstab⟩ := xpow_ker_stabilizes 𝒮 ℳ x hx
  -- The two homogeneous submodules `N1 = x^{r₀}M`, `N2 = x^{r₀+1}M`.
  set N1 : Submodule S M := Ideal.span {x ^ r₀} • (⊤ : Submodule S M) with hN1def
  set N2 : Submodule S M := Ideal.span {x ^ (r₀ + 1)} • (⊤ : Submodule S M) with hN2def
  have hN1homog : N1.IsHomogeneous ℳ := idealSpanPow_smul_top_homog 𝒮 ℳ x hx r₀
  have hN2homog : N2.IsHomogeneous ℳ := idealSpanPow_smul_top_homog 𝒮 ℳ x hx (r₀ + 1)
  -- Graded-quotient bundles.
  let dec1 : DirectSum.Decomposition (quotGrading ℳ N1) := quotDecomposition ℳ N1 hN1homog
  let dec2 : DirectSum.Decomposition (quotGrading ℳ N2) := quotDecomposition ℳ N2 hN2homog
  refine
    ⟨r₀, (M ⧸ N1), inferInstance, inferInstance, inferInstance, quotGrading ℳ N1, inferInstance,
      dec1, (M ⧸ N2), inferInstance, inferInstance, inferInstance, quotGrading ℳ N2, inferInstance,
      dec2, ?_, ?_, ?_, ?_, ?_⟩
  · -- `x ^ r₀` annihilates `M ⧸ N1`.
    exact smul_eq_zero_of_mem_quot_span_smul_top (x ^ r₀)
  · -- `x ^ (r₀+1)` annihilates `M ⧸ N2`.
    exact smul_eq_zero_of_mem_quot_span_smul_top (x ^ (r₀ + 1))
  · -- Witness `t` descends to `M ⧸ N1`.
    exact module_inv_quotient 𝒮 t N1 hinv
  · -- Witness `t` descends to `M ⧸ N2`.
    exact module_inv_quotient 𝒮 t N2 hinv
  · -- The identity, via the four-term additivity at `r₀` and `r₀+1` + kernel cancellation.
    intro m
    -- Per-degree four-term identities at degree `n = m - (r₀+1)`.
    set n : ℤ := m - (r₀ + 1) with hn
    have hr0 : n + (r₀ : ℤ) = m - 1 := by
      rw [hn]; ring
    have hr1 : n + ((r₀ + 1 : ℕ) : ℤ) = m := by
      rw [hn]; push_cast; ring
    have h4a0 := xpow_four_term_class 𝒮 ℳ hneg x hx r₀ n (dec := dec1)
    have h4a1 := xpow_four_term_class 𝒮 ℳ hneg x hx (r₀ + 1) n (dec := dec2)
    rw [hr0] at h4a0
    rw [hr1] at h4a1
    -- Kernel classes coincide by stabilization.
    have hkereq :
      (xpowDegKerFin 𝒮 ℳ hneg x hx (r₀ + 1) n).cls = (xpowDegKerFin 𝒮 ℳ hneg x hx r₀ n).cls :=
      FinModule.cls_eq_of_linearEquiv _ _ <|
        LinearEquiv.ofEq (xpowDegKerSub 𝒮 ℳ x hx (r₀ + 1) n) (xpowDegKerSub 𝒮 ℳ x hx r₀ n)
          (hstab n)
    -- Combine.
    rw [hkereq] at h4a1
    -- h4a0 : [ker r₀ n] = φ_M n - φ_M (m-1) + φ_{Q1} (m-1)
    -- h4a1 : [ker r₀ n] = φ_M n - φ_M m   + φ_{Q2} m
    have hcombine := h4a0.symm.trans h4a1
    -- φ_M n - φ_M (m-1) + φ_{Q1}(m-1) = φ_M n - φ_M m + φ_{Q2} m
    change
      hilbertFun 𝒮 ℳ hneg m - hilbertFun 𝒮 ℳ hneg (m - 1) =
        hilbertFun 𝒮 (quotGrading ℳ N2) hneg m - hilbertFun 𝒮 (quotGrading ℳ N1) hneg (m - 1)
    have := hcombine
    abel_nf at this ⊢
    linear_combination (norm := abel) this

/-- **(N2) Four-term `·xʳ` sequence + Noetherian kernel stabilization.** For `x ∈ 𝒮 1`
and `M` with the module-generation witness `t`, there is an exponent `r₀` and, for both
`r = r₀` and `r = r₀+1`, a fresh finite graded `S`-module `Q_r = M/xʳM` (with grading `𝒬_r`)
that is x-annihilated AFTER the filtration refinement (we only need `φ_{Q_r}` numerical,
supplied separately) and carries the witness `t`, such that for ALL `m ∈ ℤ`
  `Δφ_M(m) = φ_{Q_{r₀}}(m−1) − φ_{Q_{r₀+1}}(m)`.

PROOF: build `Q_r = M ⧸ (Ideal.span {xʳ} • ⊤)` (homogeneous quotient via
`gradedQuotient_bundle`), use the four-term additivity (`gradedSES_cls_additivity`-style
for `·xʳ`) and the Noetherian stabilization of `ker xʳ` to cancel the kernel class.
This lemma carries NO `IH` — it is pure `K'_0` additivity + Noetherian stabilization.
NOTE: the conjunct that each `Q_r` carries the invariant `t` is `module_inv_quotient`. -/
theorem hilbertDiff_eq_xpow_quot (k : ℕ)
    (IH :
      ∀ m : ℕ,
        m < k →
          ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
            [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
            [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
            (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ m) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
            (_ :
              irrelevantIdeal 𝒮 • (⊤ : Submodule S M) =
                Ideal.span (t : Set S) • (⊤ : Submodule S M)),
            IsEventualNumericalPolynomial
              (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)))
    (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥) (hgen : GeneratedInDegreeOne 𝒮) (x : S) (hx : x ∈ 𝒮 1)
    (t : Finset S) (hxt : x ∈ t) (hcard : t.card ≤ k) (ht1 : ∀ y ∈ t, y ∈ 𝒮 1)
    (hinv :
      irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M)) :
    ∃ (_ : ℕ) (Q1 : Type u) (_ : AddCommGroup Q1) (_ : Module S Q1) (_ : Module.Finite S Q1) (𝒬1 :
      ℤ → AddSubgroup Q1) (_ : SetLike.GradedSMul 𝒮 𝒬1) (_ : DirectSum.Decomposition 𝒬1) (Q2 :
      Type u) (_ : AddCommGroup Q2) (_ : Module S Q2) (_ : Module.Finite S Q2) (𝒬2 :
      ℤ → AddSubgroup Q2) (_ : SetLike.GradedSMul 𝒮 𝒬2) (_ : DirectSum.Decomposition 𝒬2),
      IsEventualNumericalPolynomial (hilbertFun 𝒮 𝒬1 hneg) ∧
        IsEventualNumericalPolynomial (hilbertFun 𝒮 𝒬2 hneg) ∧
        (∀ m : ℤ,
          hilbertFun 𝒮 ℳ hneg m - hilbertFun 𝒮 ℳ hneg (m - 1) =
            hilbertFun 𝒮 𝒬2 hneg m - hilbertFun 𝒮 𝒬1 hneg (m - 1)) := by
  -- off-by-sign refutation of the previous form and the worked k[x], k[x]/(x²) checks).
  -- ASSEMBLY: `hilbertDiff_xpow_quot_identity` builds the two graded quotients
  -- Q1 = M/x^{r₀}M, Q2 = M/x^{r₀+1}M (each xʳ-annihilated, carrying the witness t) plus the
  -- four-term/stabilization identity; `hilbertFun_quot_xpow_isNumpoly` (consuming IH) shows
  -- each `φ_{Qᵢ}` is a numerical polynomial.
  obtain
    ⟨r₀, Q1, _, _, _, 𝒬1, _, _, Q2, _, _, _, 𝒬2, _, _, hxann1, hxann2, hinv1, hinv2, hidentity⟩ :=
    hilbertDiff_xpow_quot_identity 𝒮 ℳ hneg x hx t hinv
  refine ⟨r₀, Q1, _, _, _, 𝒬1, _, _, Q2, _, _, _, 𝒬2, _, _, ?_, ?_, hidentity⟩
  · exact hilbertFun_quot_xpow_isNumpoly k IH 𝒮 𝒬1 hneg hgen x hx r₀ t hxt hcard ht1 hxann1 hinv1
  · exact
      hilbertFun_quot_xpow_isNumpoly k IH 𝒮 𝒬2 hneg hgen x hx (r₀ + 1) t hxt hcard ht1 hxann2 hinv2

/- **Module-level induction engine (Stacks 00K1 heart, no base-ring change).**
Generalized over all graded data and a bound `k` on the size of a degree-one set
`t ⊆ 𝒮 1` that generates the action of `S_+` on `M`
(`irrelevantIdeal 𝒮 • ⊤ = Ideal.span ↑t • ⊤`). The first difference of the Hilbert
function is a numerical polynomial.

RIGOROUS ARGUMENT — `Nat.strong_induction` on `k`:
  • Base (`t = ∅`): `hinv` ⇒ `S_+ · M = ⊥`; `module_smul_top_eq_bot_eventually_zero`
    ⇒ `φ` eventually `0` ⇒ difference eventually `0` (`numpoly_of_eventually_zero`).
  • Step (`t ≠ ∅`): pick `x ∈ t`, `t' = t.erase x` (`|t'| < k`). Split
    `M = M'`(x-power-torsion)`⊕`-additively `M'' = M/M'` via `FinModule.cls_add_of_ses`
    (`xtorsion_isHomogeneous` gives the graded submodule, hence degreewise SES):
    `Δφ_M = Δφ_{M'} + Δφ_{M''}`.
    – `M''` (x injective): degree-shift SES `0 → M''_d →(·x) M''_{d+1} → (M''/xM'')_{d+1} → 0`
      ⇒ `Δφ_{M''}(d+1) = φ_{M''/xM''}(d+1)`. `N = M''/xM''` has `x·N = 0`, so the module
      invariant for `N` holds with the smaller witness `t'` (the `x·N=0` drop); IH at
      `|t'| < k` on `N` (plus the antidifference `numpoly_of_diff` to pass from
      `Δφ_N` to `φ_N`) ⇒ `Δφ_{M''}` numerical.
    – `M'` (x globally nilpotent, `x^r·M'=0`): secondary induction on `r` using the SES
      `0 → x·M' → M' → M'/x·M' → 0`; the `r=1` layer has `x` annihilating it ⇒ witness
      `t'`, IH at `|t'| < k`; `x·M'` is a quotient of `M'` (via `·x`) with exponent
      `r-1` ⇒ secondary IH. Sum ⇒ `Δφ_{M'}` numerical.
    Sum the two ⇒ `Δφ_M` numerical. -/
/-- **Inductive STEP of the module-level engine (Stacks 00K1, `t ≠ ∅` case) —
SOUND quotient-only route.** The strong-induction recursion is threaded through the
explicit hypothesis `IH`. Here `t` is nonempty; pick `x ∈ t`, `t' = t.erase x`
(so `|t'| < k`).

RIGOROUS ARGUMENT (replacing the false torsion-split): the four-term `·xʳ` exact
sequence together with Noetherian kernel stabilization
gives an exponent `r₀` and two x-annihilated quotients `Q1 = M/x^{r₀}M`,
`Q2 = M/x^{r₀+1}M` of `M` (each carrying the witness `t` by `module_inv_quotient`) with
  `Δφ_M(m) = φ_{Q1}(m−1) − φ_{Q2}(m)`  for all `m`  (`hilbertDiff_eq_xpow_quot`).
Each `φ_{Qᵢ}` is a numerical polynomial via `hilbertFun_xann_quotient_isNumpoly`
(consuming the strong `IH` at `|t'| < k`). Then `Δφ_M` is the difference of a
down-shifted numpoly and a numpoly, hence numpoly (`numpoly_shift_down` + `eventualNumpoly_add`
+ negation). NO torsion submodule, NO submodule witness — the false counterexample is
never invoked. -/
theorem hilbertDiff_module_step (k : ℕ)
    (IH :
      ∀ m : ℕ,
        m < k →
          ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
            [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
            [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
            (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ m) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
            (_ :
              irrelevantIdeal 𝒮 • (⊤ : Submodule S M) =
                Ideal.span (t : Set S) • (⊤ : Submodule S M)),
            IsEventualNumericalPolynomial
              (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1))) :
    ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
      [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
      [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ k) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
      (_ : t.Nonempty)
      (_ : irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M)),
      IsEventualNumericalPolynomial
        (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)) := by
  intro S M inst1 inst2 𝒮 inst3 inst4 inst5 inst6 ℳ inst7 inst8 hneg hgen t hcard ht1 hne hinv
  -- Pick a degree-one generator `x ∈ t`.
  obtain ⟨x, hxt⟩ := hne
  have hx1 : x ∈ 𝒮 1 := ht1 x hxt
  -- Four-term `·xʳ` sequence + Noetherian stabilization: produce r₀ and the two
  -- quotients Q1 = M/x^{r₀}M, Q2 = M/x^{r₀+1}M with the identity AND the numpoly-ness
  -- of `φ_{Q1}`, `φ_{Q2}` (each via the `P_j`-filtration consuming the strong `IH`).
  obtain ⟨r₀, Q1, _, _, _, 𝒬1, _, _, Q2, _, _, _, 𝒬2, _, _, hQ1, hQ2, hidentity⟩ :=
    hilbertDiff_eq_xpow_quot 𝒮 ℳ k IH hneg hgen x hx1 t hxt hcard ht1 hinv
  -- `m ↦ -φ_{Q1}(m-1)` is numpoly (down-shift + negation); `m ↦ φ_{Q2}(m)` is numpoly.
  have hQ1shiftneg : IsEventualNumericalPolynomial (fun m => -hilbertFun 𝒮 𝒬1 hneg (m - 1)) :=
    numpoly_neg _ (numpoly_shift_down _ hQ1)
  -- Δφ_M(m) = φ_{Q2}(m) - φ_{Q1}(m-1) = φ_{Q2}(m) + (-φ_{Q1}(m-1)).
  have hsum := eventualNumpoly_add _ _ hQ2 hQ1shiftneg
  have hcongr :
    (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)) =
      (fun m => hilbertFun 𝒮 𝒬2 hneg m + (-hilbertFun 𝒮 𝒬1 hneg (m - 1))) := by
    funext m
    rw [hidentity m]
    abel
  rw [hcongr]
  exact hsum

/-- The module-level induction engine: for a finite graded module whose irrelevant-ideal
action is generated by at most `k` degree-one elements, the first difference of the Hilbert
function is eventually a numerical polynomial. -/
theorem hilbertDiff_numpoly_module_aux (k : ℕ) :
    ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
      [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
      [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮) (t : Finset S) (_ : t.card ≤ k) (_ : ∀ x ∈ t, x ∈ 𝒮 1)
      (_ : irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M)),
      IsEventualNumericalPolynomial
        (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)) := by
  -- Strong induction on `k`. Base case `t = ∅` is discharged inline via
  -- `module_smul_top_eq_bot_eventually_zero`; the nonempty step is delegated to
  -- `hilbertDiff_module_step`, threading the strong IH as its hypothesis.
  induction k using Nat.strong_induction_on with
  | _ k
    IH =>
    intro S M inst1 inst2 𝒮 inst3 inst4 inst5 inst6 ℳ inst7 inst8 hneg hgen t hcard ht1 hinv
    rcases t.eq_empty_or_nonempty with hempty | hne
    · -- Base case: t = ∅ ⇒ S_+ · M = ⊥ ⇒ M_n eventually ⊥ ⇒ difference eventually 0.
      subst hempty
      have hann : irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = ⊥ := by
        rw [hinv]; simp
      have hM := module_smul_top_eq_bot_eventually_zero 𝒮 ℳ hneg hann
      rw [Filter.eventually_atTop] at hM
      obtain ⟨N, hN⟩ := hM
      apply numpoly_of_eventually_zero
      rw [Filter.eventually_atTop]
      refine ⟨N + 1, fun n hn => ?_⟩
      have hsub : Subsingleton ↥(ℳ n) := by
        rw [hN n (by omega)]; infer_instance
      have hsub' : Subsingleton ↥(ℳ (n - 1)) := by
        rw [hN (n - 1) (by omega)]; infer_instance
      simp [hilbertFun_eq_zero_of_subsingleton 𝒮 ℳ hneg n,
        hilbertFun_eq_zero_of_subsingleton 𝒮 ℳ hneg (n - 1)]
    · -- Inductive step: delegate to `hilbertDiff_module_step`.
      exact hilbertDiff_module_step k IH 𝒮 ℳ hneg hgen t hcard ht1 hne hinv

/-- Ring-level form of the induction engine: if the irrelevant ideal is spanned by at most
`k` degree-one elements, the first difference of the Hilbert function is eventually a
numerical polynomial. -/
theorem hilbertDiff_numpoly_aux (k : ℕ) :
    ∀ {S M : Type u} [CommRing S] [IsNoetherianRing S] (𝒮 : ℤ → AddSubgroup S) [GradedRing 𝒮]
      [AddCommGroup M] [Module S M] [Module.Finite S M] (ℳ : ℤ → AddSubgroup M)
      [SetLike.GradedSMul 𝒮 ℳ] [DirectSum.Decomposition ℳ] (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
      (_ : GeneratedInDegreeOne 𝒮)
      (_ :
        ∃ t : Finset S,
          t.card ≤ k ∧ (∀ x ∈ t, x ∈ 𝒮 1) ∧ irrelevantIdeal 𝒮 = Ideal.span (t : Set S)),
      IsEventualNumericalPolynomial
        (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)) := by
  -- REDUCTION TO THE MODULE-LEVEL ENGINE (no base-ring change). A ring-level
  -- degree-one generating set `t` of `S_+` (`irrelevantIdeal 𝒮 = Ideal.span ↑t`)
  -- automatically satisfies the module-level invariant
  -- `irrelevantIdeal 𝒮 • ⊤ = Ideal.span ↑t • ⊤` (apply `(· • ⊤)` to both sides).
  intro S M inst1 inst2 𝒮 inst3 inst4 inst5 inst6 ℳ inst7 inst8 hneg hgen hk
  obtain ⟨t, hcard, ht1, htspan⟩ := hk
  have hinv :
    irrelevantIdeal 𝒮 • (⊤ : Submodule S M) = Ideal.span (t : Set S) • (⊤ : Submodule S M) := by
    rw [htspan]
  exact hilbertDiff_numpoly_module_aux k 𝒮 ℳ hneg hgen t hcard ht1 hinv

/-- The first difference `n ↦ H(n) - H(n-1)` of the Hilbert function of a finite graded
module is eventually a numerical polynomial. -/
theorem hilbertFun_diff_isNumericalPolynomial (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
    (hgen : GeneratedInDegreeOne 𝒮) :
    IsEventualNumericalPolynomial
      (fun n => hilbertFun 𝒮 ℳ hneg n - hilbertFun 𝒮 ℳ hneg (n - 1)) := by
  -- ASSEMBLY: choose a finite degree-one generating set of the irrelevant ideal
  -- (`irrelevant_fg_degree_one`), take `k = t.card`, and apply the generalized
  -- inductive engine `hilbertDiff_numpoly_aux` at that bound.
  obtain ⟨t, ht1, htspan⟩ := irrelevant_fg_degree_one 𝒮 hgen
  exact hilbertDiff_numpoly_aux t.card 𝒮 ℳ hneg hgen ⟨t, le_rfl, ht1, htspan⟩

/-- **Main statement (Stacks Tag 00K1, Proposition 10.58.7).**
Let `S` be a Noetherian graded ring with degree-zero ring `S_0 = ↥(𝒮 0)`, graded
nonnegatively (`𝒮 d = 0` for `d < 0`), and let `M` be a finite graded `S`-module.
Assume the irrelevant ideal `S_+` is generated by elements of degree `1`
(`GeneratedInDegreeOne 𝒮`).  Then the Hilbert function
`n ↦ [M_n] ∈ K'_0(S_0)` is a numerical polynomial. -/
theorem hilbertFun_isNumericalPolynomial (hneg : ∀ d : ℤ, d < 0 → 𝒮 d = ⊥)
    (hgen : GeneratedInDegreeOne 𝒮) : IsEventualNumericalPolynomial (hilbertFun 𝒮 ℳ hneg) := by
  -- ASSEMBLY of the sketch. The first difference of `φ` is a numerical
  -- polynomial (`hilbertFun_diff_isNumericalPolynomial`); the combinatorial
  -- integration lemma `numpoly_of_diff` then upgrades this to `φ` itself being
  -- a numerical polynomial. (The base case `𝒮 1 = ⊥` is already absorbed inside
  -- `hilbertFun_diff_isNumericalPolynomial`, but `numpoly_of_diff` closes the
  -- argument uniformly.)
  exact numpoly_of_diff (hilbertFun 𝒮 ℳ hneg) (hilbertFun_diff_isNumericalPolynomial 𝒮 ℳ hneg hgen)

end Main


end Worker3EulerSource26

section Worker3EulerSource27

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.PolynomialQuotient, AxiomMath/Stacks f56a316d (Apache-2.0). -/

-- ===== merged from StacksDraft.Ch10.Sec58.Tag00K3 =====

/-!
# The Hilbert function of a graded quotient of a polynomial ring

Throughout, `k` is a field and `d ≥ 1` is a positive integer. Let
`S = k[X_1, …, X_d]` be the polynomial ring in `d` variables, regarded as a
graded `k`-algebra with the standard grading in which each variable `X_i` has
degree `1`. For an integer `n ≥ 0`, the degree-`n` graded piece `S_n` is the
`k`-vector space of homogeneous polynomials of degree `n` (together with `0`);
for `n < 0` we set `S_n = 0`.

We formalize the following (Stacks Lemma 10.58.10, Tag 00K3):

  Let `k` be a field, let `d ≥ 1`, and let `S = k[X_1, …, X_d]` with the standard
  grading. Let `I ⊆ S` be a *nonzero* graded ideal and set `M = S / I`. Then the
  Hilbert function `H_M(n) = dim_k(M_n)` is a numerical polynomial whose degree is
  strictly less than `d - 1`.

In particular there exist a polynomial `P ∈ ℚ[T]` with `deg P < d - 1` and an
integer `N` such that `dim_k(M_n) = P(n)` for all `n ≥ N`. (Here `deg P < d - 1`
allows `P` to be the zero polynomial, whose degree is taken to be `-∞`; this is
modeled in Lean by `Polynomial.degree`, which sends the zero polynomial to `⊥`.)
When `d = 1`, the bound `deg P < 0` forces `P = 0`, equivalently
`dim_k(M_n) = 0` for all sufficiently large `n`.
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

namespace Stacks.HilbertFunction.PolynomialQuotient

/-! ## Background and setup

We model `S = k[X_1, …, X_d]` as `MvPolynomial (Fin d) k`. The standard grading is
the total-degree grading, whose degree-`n` piece is the `k`-submodule
`MvPolynomial.homogeneousSubmodule (Fin d) k n` of homogeneous polynomials of
degree `n`. The total-degree grading makes `S` a graded algebra via
`MvPolynomial.gradedAlgebra` (registered as an instance below so that
`Ideal.IsHomogeneous` can refer to it). -/

/-- The total-degree grading turns `k[X_1, …, X_d]` into a graded algebra.
This is `MvPolynomial.gradedAlgebra`, registered here as an instance so that the
homogeneity predicate `Ideal.IsHomogeneous` is available for ideals of
`MvPolynomial (Fin d) k`. -/
noncomputable instance instGradedAlgebra (k : Type*) [Field k] (d : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin d) k) :=
  MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k] {d : ℕ}

/-- The degree-`n` graded piece of
`S = k[X_1, …, X_d]`: the `k`-vector space of homogeneous polynomials of degree
`n`. -/
noncomputable def gradedPieceS (k : Type*) [Field k] (d : ℕ) (n : ℕ) :
    Submodule k (MvPolynomial (Fin d) k) :=
  MvPolynomial.homogeneousSubmodule (Fin d) k n

/-- For an ideal `I ⊆ S`, its
degree-`n` graded piece, viewed as a `k`-vector space: the intersection of `I`
(restricted to a `k`-submodule) with the degree-`n` piece `S_n`. When `I` is a
graded ideal this is the `n`-th graded piece of `I` in the usual sense. -/
noncomputable def gradedPieceI (I : Ideal (MvPolynomial (Fin d) k)) (n : ℕ) :
    Submodule k (MvPolynomial (Fin d) k) :=
  (I.restrictScalars k) ⊓ gradedPieceS k d n

/-- The Hilbert function of `M = S / I`,
defined by `H_M(n) = dim_k(M_n) = dim_k(S_n) - dim_k(I_n)`. Since `I_n ⊆ S_n` and
both are finite dimensional, the truncated subtraction on `ℕ` agrees with the
honest difference `dim_k(M_n)`. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin d) k)) (n : ℕ) : ℕ :=
  Module.finrank k (gradedPieceS k d n) - Module.finrank k (gradedPieceI I n)

/-! ## Correctness statements for the definitions

These auxiliary statements pin down the definitions above and connect them to the
standard descriptions of the Hilbert function. -/

/-- Correctness of `gradedPieceS`: the degree-`n` piece has dimension
`binomial(n + d - 1, n)`, the standard dimension count for the number of
monomials of total degree `n` in `d` variables (equivalently the number of
weak compositions of `n` into `d` parts). We use the form `(n + d - 1).choose n`
rather than `(n + d - 1).choose (d - 1)` because the former is valid for *all*
`d ≥ 0`: for `d = 0` it gives dimension `1` when `n = 0` (the constants `k`) and
`0` when `n > 0`, matching `S = k[]`, whereas `(n + d - 1).choose (d - 1)` would
incorrectly give `1` for `d = 0`, `n > 0`. The two forms agree for `d ≥ 1`. -/
theorem finrank_gradedPieceS (k : Type*) [Field k] (d : ℕ) (n : ℕ) :
    Module.finrank k (gradedPieceS k d n) = (n + d - 1).choose n := by
  -- STRATEGY (self-contained combinatorics, independent of `I`):
  -- `gradedPieceS k d n = homogeneousSubmodule (Fin d) k n`, and by
  -- `MvPolynomial.homogeneousSubmodule_eq_finsupp_supported` this equals
  -- `Finsupp.supported k k {f : Fin d →₀ ℕ | Finsupp.degree f = n}`.
  -- The monomials `{X^f | Finsupp.degree f = n}` form a `k`-basis of this submodule
  -- (a free module on the index set `s := {f | f.degree = n}`); use
  -- `Finsupp.supportedEquivFinsupp s : ↥(Finsupp.supported k k s) ≃ₗ[k] (↥s →₀ k)`
  -- together with `Finsupp.basisSingleOne`/`Module.Basis.ofVectorSpace`-style
  -- `Finsupp` basis to get `finrank k = Fintype.card ↥s = s.toFinset.card`.
  -- Then it remains to count weak compositions:
  --   `Fintype.card {f : Fin d →₀ ℕ // Finsupp.degree f = n} = (n + d - 1).choose n`.
  -- This count is `Nat.multichoose d n` (number of multisets of size `n` from `d`
  -- elements): `Sym.card_sym_eq_multichoose (Fin d) n` gives
  -- `Fintype.card (Sym (Fin d) n) = (Fintype.card (Fin d)).multichoose n = d.multichoose n`,
  -- and `Nat.multichoose_eq d n : d.multichoose n = (d + n - 1).choose n`; finally
  -- `(d + n - 1).choose n = (n + d - 1).choose n` by `add_comm`. The remaining glue
  -- is the bijection `{f : Fin d →₀ ℕ // f.degree = n} ≃ Sym (Fin d) n` (a finsupp
  -- valued in ℕ with total `n` ⇄ the multiset of its variables with multiplicity),
  -- which can be assembled from `Finsupp`/`Multiset` API (`Finsupp.toMultiset`,
  -- `Multiset.toFinsupp`) restricted to total degree `n`.
  -- NOTE: `d = 0` edge case is consistent: for `d = 0`, `S = k[]`, `S_0 = k`
  -- (dim 1 = `(0-1).choose 0 = 1` with ℕ truncated subtraction giving `0.choose 0`)
  -- and `S_n = 0` for `n > 0` (`(n-1).choose n = 0`).
  unfold gradedPieceS
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let myEquiv :
    { f : Fin d →₀ ℕ // f ∈ {f : Fin d →₀ ℕ | Finsupp.degree f = n} } ≃ Sym (Fin d) n :=
    { toFun := fun f =>
        ⟨Finsupp.toMultiset f.val, by
          have h : (Finsupp.toMultiset f.val).card = Finsupp.degree f.val :=
            Finsupp.card_toMultiset f.val
          rw [h]; exact f.property⟩
      invFun := fun s =>
        ⟨Multiset.toFinsupp s.val, by
          change Finsupp.degree (Multiset.toFinsupp s.val) = n
          have h :
            Finsupp.degree (Multiset.toFinsupp s.val) =
              (Finsupp.toMultiset (Multiset.toFinsupp s.val)).card := by
            rw [Finsupp.card_toMultiset]; rfl
          rw [h, Multiset.toFinsupp_toMultiset]
          exact s.property⟩
      left_inv := fun f => by
        apply Subtype.ext
        simp
      right_inv := fun s => by
        apply Subtype.ext
        simp }
  let : Fintype { f : Fin d →₀ ℕ // f ∈ {f : Fin d →₀ ℕ | Finsupp.degree f = n} } :=
    Fintype.ofEquiv _ myEquiv.symm
  have hcard :
    Fintype.card { f : Fin d →₀ ℕ // f ∈ {f : Fin d →₀ ℕ | Finsupp.degree f = n} } =
      (n + d - 1).choose n := by
    rw [Fintype.card_congr myEquiv, Sym.card_sym_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, add_comm]
  rw [← hcard]
  exact
    (LinearEquiv.finrank_eq
          (AddMonoidAlgebra.supportedEquivFinsupp {f : Fin d →₀ ℕ | Finsupp.degree f = n})).trans
      (Module.finrank_finsupp_self k)

/-- Correctness of `hilbertFunction`: it really computes `dim_k (S_n / I_n)`, the
dimension of the `n`-th graded piece `M_n = S_n / I_n` of the quotient module
`M = S / I`. -/
theorem hilbertFunction_eq_finrank_quotient (I : Ideal (MvPolynomial (Fin d) k)) (n : ℕ) :
    hilbertFunction I n =
      Module.finrank k
        ((gradedPieceS k d n) ⧸
          (Submodule.comap (gradedPieceS k d n).subtype (gradedPieceI I n))) := by
  -- STRATEGY (rank–nullity on the inclusion `gradedPieceI I n ⊆ gradedPieceS k d n`):
  -- Write `Sn := gradedPieceS k d n`, `In := gradedPieceI I n`. By definition
  -- `gradedPieceI I n = I.restrictScalars k ⊓ Sn ≤ Sn`, so
  -- `p := Submodule.comap Sn.subtype In` is a submodule of `↥Sn` and
  --   `Module.finrank k ↥p = Module.finrank k ↥In`
  -- via the linear equivalence `Sn.subtype` restricted to `In` (an injection of
  -- `In` into `↥Sn` with image `p`); use `Submodule.comap_subtype_equiv_of_le`
  -- (needs `In ≤ Sn`) or `LinearEquiv.finrank_eq` on
  -- `Submodule.comapSubtypeEquivOfLe`.
  -- `↥Sn` is finite dimensional (it sits inside `S_n`, dimension `(n+d-1).choose n`),
  -- so by `Submodule.finrank_quotient_add_finrank p`:
  --   finrank (↥Sn ⧸ p) + finrank p = finrank ↥Sn.
  -- Therefore
  --   finrank (↥Sn ⧸ p) = finrank ↥Sn - finrank p = finrank Sn - finrank In,
  -- where the ℕ truncated subtraction is exact because `finrank p = finrank In ≤
  -- finrank Sn`. The left side is the goal's RHS, the right side is
  -- `hilbertFunction I n` by definition. Key lemmas:
  -- `Submodule.finrank_quotient_add_finrank`, `LinearEquiv.finrank_eq`,
  -- `Submodule.comapSubtypeEquivOfLe`, and `inf_le_right` for `In ≤ Sn`.
  set Sn := gradedPieceS k d n with hSn
  set In := gradedPieceI I n with hIn
  have hle : In ≤ Sn := by
    rw [hIn, hSn, gradedPieceI]
    exact inf_le_right
  set p := Submodule.comap Sn.subtype In with hp
  have : FiniteDimensional k Sn := by
    rw [hSn, gradedPieceS, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    have hfin : Finite {x : Fin d →₀ ℕ | Finsupp.degree x = n} := by
      apply
        Finite.of_injective (f := fun (x : {x : Fin d →₀ ℕ | Finsupp.degree x = n}) (i : Fin d) =>
          (⟨(x : Fin d →₀ ℕ) i, by
              have hx : Finsupp.degree (x : Fin d →₀ ℕ) = n := x.property
              have hle : (x : Fin d →₀ ℕ) i ≤ Finsupp.degree (x : Fin d →₀ ℕ) :=
                Finsupp.le_degree i _
              omega⟩ :
            Fin (n + 1)))
      intro a b hab
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      have := congrFun hab i
      simpa using congrArg Fin.val this
    have : Fintype {x : Fin d →₀ ℕ | Finsupp.degree x = n} := Fintype.ofFinite _
    exact
      LinearEquiv.finiteDimensional
        (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
            {x : Fin d →₀ ℕ | Finsupp.degree x = n}).symm
  have hpIn : Module.finrank k p = Module.finrank k In :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have hrn := Submodule.finrank_quotient_add_finrank p
  unfold hilbertFunction
  rw [← hSn, ← hIn, ← hpIn]
  omega

/-! ## Decomposition lemmas for the main theorem

The main theorem is reduced to the lemmas below. The proof idea (Stacks) is:
pick a nonzero homogeneous `f ∈ I` of degree `e`; multiplication by `f` injects
`S_{n-e}` into `I_n`, so `dim I_n ≥ dim S_{n-e}`, giving an upper bound on `H_M`
by a binomial difference of degree `< d-1`; combine with the background fact that
`H_M` is a numerical polynomial to bound the *degree* of its representing
polynomial. -/

/-- If `I` is a homogeneous
ideal containing a nonzero homogeneous element of degree `e`, then for every
`n ≥ e` the dimension of the degree-`n` piece `I_n` is at least the dimension of
`S_{n-e}`. Concretely there is an integer `e` (the degree of a chosen nonzero
homogeneous generator) with, for all `n ≥ e`,
`finrank (gradedPieceI I n) ≥ (n - e + d - 1).choose (n - e)`.

INFORMAL ARGUMENT. Since `I ≠ 0` is homogeneous, `I` has a nonzero homogeneous
element `f` of some degree `e` (extract from a nonzero element via its
homogeneous components: a nonzero element has a nonzero homogeneous component,
which lies in `I` by homogeneity). For `n ≥ e`, multiplication by `f`,
`g ↦ f * g`, is a `k`-linear map `S_{n-e} → S_n`. It lands in `I_n`: `f * g ∈ I`
since `f ∈ I`, and `f * g` is homogeneous of degree `e + (n-e) = n`, so
`f * g ∈ I ∩ S_n = I_n`. It is *injective* because `MvPolynomial (Fin d) k` is an
integral domain (`k` a field) and `f ≠ 0`, so `f * g = 0 ⟹ g = 0`. An injective
`k`-linear map gives `finrank (I_n) ≥ finrank (S_{n-e})`
(`LinearMap.finrank_le_finrank_of_injective` / `Submodule.finrank_mono` on the
range), and `finrank (S_{n-e}) = (n - e + d - 1).choose (n - e)` by
`finrank_gradedPieceS`. -/
theorem exists_finrank_gradedPieceI_ge (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I)
    (hI_ne : I ≠ ⊥) :
    ∃ e : ℕ,
      ∀ n : ℕ, e ≤ n → (n - e + d - 1).choose (n - e) ≤ Module.finrank k (gradedPieceI I n) := by
  -- helper: finiteness of gradedPieceS
  have hSfin : ∀ m : ℕ, Module.Finite k (gradedPieceS k d m) := by
    intro m
    have degree_eq_card : ∀ (f : Fin d →₀ ℕ), Finsupp.degree f = (Finsupp.toMultiset f).card :=
      fun f => by
      rw [Finsupp.card_toMultiset]; rfl
    let myEquiv :
      { f : Fin d →₀ ℕ // f ∈ {f : Fin d →₀ ℕ | Finsupp.degree f = m} } ≃ Sym (Fin d) m :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨Finsupp.toMultiset f, by
            rw [← degree_eq_card]; exact hf⟩
        invFun := fun s =>
          ⟨Multiset.toFinsupp s.val, by
            rw [Set.mem_ofPred_eq, degree_eq_card, Multiset.toFinsupp_toMultiset];
            exact s.property⟩
        left_inv := by
          rintro ⟨f, hf⟩; simp
        right_inv := by
          rintro ⟨s, hs⟩; apply Subtype.ext; simp }
    let : Fintype ↥{f : Fin d →₀ ℕ | Finsupp.degree f = m} := Fintype.ofEquiv _ myEquiv.symm
    rw [gradedPieceS, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    exact
      Module.Finite.equiv
        (AddMonoidAlgebra.supportedEquivFinsupp (S := k) (R := k)
            {f : Fin d →₀ ℕ | Finsupp.degree f = m}).symm
  rw [Submodule.ne_bot_iff] at hI_ne
  obtain ⟨p, hpI, hp0⟩ := hI_ne
  -- find a nonzero homogeneous component
  have hex :
    ∃ e : ℕ,
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) p e :
          MvPolynomial (Fin d) k) ≠
        0 := by
    by_contra h
    push Not at h
    apply hp0
    have hz : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) p = 0 := by
      apply DFinsupp.ext
      intro e
      apply Subtype.ext
      rw [h e]; rfl
    have h2 :=
      congrArg (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin d) k)).symm hz
    simpa using h2
  obtain ⟨e, hfe⟩ := hex
  set f : MvPolynomial (Fin d) k :=
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) p e :
      MvPolynomial (Fin d) k) with
    hf_def
  have hfI : f ∈ I := hI_hom e hpI
  have hfhom : f.IsHomogeneous e := by
    have := (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) p e).property
    rwa [MvPolynomial.mem_homogeneousSubmodule] at this
  refine ⟨e, fun n hen => ?_⟩
  have : Module.Finite k (gradedPieceS k d n) := hSfin n
  have : Module.Finite k (gradedPieceI I n) := by
    have hle : gradedPieceI I n ≤ gradedPieceS k d n := inf_le_right
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  -- the multiplication-by-`f` map `S_{n-e} → I_n`
  have hdeg : e + (n - e) = n := by omega
  let φ : gradedPieceS k d (n - e) →ₗ[k] gradedPieceI I n :=
    { toFun := fun g =>
        ⟨f * (g : MvPolynomial (Fin d) k), by
          refine ⟨Ideal.mul_mem_right _ _ hfI, ?_⟩
          have hmul := hfhom.mul ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.property)
          rw [hdeg] at hmul
          exact (MvPolynomial.mem_homogeneousSubmodule n _).mpr hmul⟩
      map_add' := fun g h => Subtype.ext (by simp [mul_add])
      map_smul' := fun c g => Subtype.ext (by simp) }
  have hinj : Function.Injective φ := by
    intro g h hgh
    apply Subtype.ext
    have heq : f * (g : MvPolynomial (Fin d) k) = f * (h : MvPolynomial (Fin d) k) := by
      simpa [φ] using Subtype.ext_iff.mp hgh
    exact mul_left_cancel₀ hfe heq
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_gradedPieceS] at hrank

/-- With `e` as in
`exists_finrank_gradedPieceI_ge`, for all `n ≥ e` the Hilbert function is bounded
by the binomial difference
`H_M(n) ≤ (n + d - 1).choose n - (n - e + d - 1).choose (n - e)`.

INFORMAL ARGUMENT. By definition `H_M(n) = finrank S_n - finrank I_n` (truncated
ℕ subtraction). Using `finrank_gradedPieceS` for `finrank S_n = (n+d-1).choose n`
and the lower bound `finrank I_n ≥ (n-e+d-1).choose(n-e)` from
`exists_finrank_gradedPieceI_ge`, monotonicity of truncated subtraction
(`Nat.sub_le_sub_left`) gives the claim. -/
theorem hilbertFunction_le_choose_diff (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I)
    (hI_ne : I ≠ ⊥) :
    ∃ e : ℕ,
      ∀ n : ℕ,
        e ≤ n → hilbertFunction I n ≤ (n + d - 1).choose n - (n - e + d - 1).choose (n - e) := by
  -- Take `e` from `exists_finrank_gradedPieceI_ge`. Unfold `hilbertFunction`,
  -- rewrite `finrank (gradedPieceS k d n) = (n+d-1).choose n` via
  -- `finrank_gradedPieceS`, and apply `Nat.sub_le_sub_left` with the lower bound
  -- on `finrank (gradedPieceI I n)`.
  obtain ⟨e, he⟩ := exists_finrank_gradedPieceI_ge I hI_hom hI_ne
  refine ⟨e, fun n hn => ?_⟩
  unfold hilbertFunction
  rw [finrank_gradedPieceS]
  exact Nat.sub_le_sub_left (he n hn) ((n + d - 1).choose n)

/-- For any `e` and `d ≥ 1`, the function
`n ↦ (n + d - 1).choose (d - 1) - (n - e + d - 1).choose (d - 1)` agrees, for
`n ≥ e`, with a polynomial `Q ∈ ℚ[T]` of degree `≤ d - 2` (i.e. `< d - 1`); when
`d = 1` or `e = 0` it is identically `0`.

INFORMAL ARGUMENT. Over ℚ, `m ↦ (m + d - 1).choose (d - 1)` is the polynomial
`B_d(m) = (m+d-1)(m+d-2)···(m+1)/(d-1)!`, monic of degree `d - 1` in `m`. The
difference `B_d(n) - B_d(n - e)` is `B_d(X) - B_d(X - e)` evaluated at `n`; since
`B_d` has degree `d - 1` and leading term `X^{d-1}/(d-1)!`, the degree-`(d-1)`
terms cancel (`X^{d-1} - (X-e)^{d-1}` has degree `d - 2`), so the difference has
degree `≤ d - 2 = (d-1) - 1 < d - 1`. For `d = 1`, `B_1 ≡ 1`, so the difference
is `1 - 1 = 0`. Note for `n ≥ e ≥ 1` and `d ≥ 1` the ℕ binomials equal these ℚ
values: `(n + d - 1).choose (d-1)` with `n + d - 1 ≥ d - 1`, and the `n` and
`d-1` forms of `choose` agree (`(n+d-1).choose n = (n+d-1).choose (d-1)` since
`(n+d-1) - n = d - 1`). -/
theorem exists_polynomial_choose_diff (e : ℕ) (hd : 1 ≤ d) :
    ∃ Q : Polynomial ℚ,
      Q.degree < ((d - 1 : ℕ) : WithBot ℕ) ∧
        ∀ n : ℕ,
          e ≤ n →
            ((((n + d - 1).choose (d - 1) : ℕ) : ℚ) - (((n - e + d - 1).choose (d - 1) : ℕ) : ℚ)) =
              Q.eval (n : ℚ) := by
  -- Build `B : ℚ[X]` with `B.eval m = (m+d-1).choose (d-1)` for all `m : ℕ`,
  -- e.g. `B = ∏ i in Finset.range (d-1), (X + (i+1))  /  (d-1)!` (the ascending
  -- factorial). `Polynomial.ascPochhammer`/`Polynomial.descPochhammer` and
  -- `Nat.choose`–`ascPochhammer` bridge lemmas give `B.eval n = (n+d-1).choose (d-1)`.
  -- Set `Q := B.comp X - B.comp (X - C e)`. Then:
  --   * `Q.eval n = B(n) - B(n-e)` for `n ≥ e` (compatibility of ℚ-subtraction).
  --   * `B` has degree `d-1` with leading coeff `1/(d-1)!`; `B.comp (X - C e)` has
  --     the same degree and leading coeff, so the `X^{d-1}` terms cancel in `Q`,
  --     giving `Q.degree ≤ d-2 < d-1` (`Polynomial.degree_sub_lt` when degrees and
  --     leading coeffs agree). For `d = 1`, `B = C 1`, so `Q = 0`, `degree = ⊥`.
  set B : Polynomial ℚ :=
    Polynomial.C (((d - 1).factorial : ℚ))⁻¹ *
      (ascPochhammer ℚ (d - 1)).comp (Polynomial.X + 1) with
    hB
  have hBeval : ∀ m : ℕ, B.eval (m : ℚ) = ((m + d - 1).choose (d - 1) : ℚ) := by
    intro m
    rw [hB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hcast : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hcast, ← ascPochhammer_eval_cast ℚ (d - 1) (m + 1), ascPochhammer_nat_eq_ascFactorial]
    have harith :
      (m + d - 1).choose (d - 1) = (m + 1).ascFactorial (d - 1) / (d - 1).factorial := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      congr 1
      rw [show m + d - 1 = m + (d - 1) by omega]
      exact Nat.add_descFactorial_eq_ascFactorial m (d - 1)
    rw [harith, Nat.cast_div (Nat.factorial_dvd_ascFactorial (m + 1) (d - 1))]
    · rw [div_eq_inv_mul]
    · exact_mod_cast (Nat.factorial_ne_zero (d - 1))
  have hdegB : B.degree = ((d - 1 : ℕ) : WithBot ℕ) := by
    have hc : (((d - 1).factorial : ℚ))⁻¹ ≠ 0 := by simp [Nat.factorial_ne_zero]
    rw [hB, Polynomial.degree_C_mul hc, Polynomial.degree_comp]
    · have hap : (ascPochhammer ℚ (d - 1)).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (monic_ascPochhammer ℚ (d - 1)).ne_zero,
          ascPochhammer_natDegree]
      have hx1 : (Polynomial.X + 1 : Polynomial ℚ).degree = 1 := by
        rw [show (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C (-1) by
            rw [map_neg, map_one, sub_neg_eq_add],
          Polynomial.degree_X_sub_C]
      rw [hap, hx1, mul_one]
    · rw [show (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C (-1) by
          rw [map_neg, map_one, sub_neg_eq_add],
        Polynomial.degree_X_sub_C]
      norm_num
  have hdegcomp : (B.comp (Polynomial.X - Polynomial.C (e : ℚ))).degree = B.degree := by
    rcases eq_or_ne B 0 with h | h
    · simp [h]
    rw [Polynomial.degree_comp]
    · rw [Polynomial.degree_X_sub_C, mul_one]
    · rw [Polynomial.degree_X_sub_C]; norm_num
  have hlccomp : (B.comp (Polynomial.X - Polynomial.C (e : ℚ))).leadingCoeff = B.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp]
    · rw [(Polynomial.monic_X_sub_C (e : ℚ)).leadingCoeff, one_pow, mul_one]
    · rw [Polynomial.natDegree_X_sub_C]; norm_num
  refine ⟨B - B.comp (Polynomial.X - Polynomial.C (e : ℚ)), ?_, ?_⟩
  · rcases eq_or_ne (B - B.comp (Polynomial.X - Polynomial.C (e : ℚ))) 0 with hQ | hQ
    · rw [hQ]; simp only [Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hBne : B ≠ 0 := by
        intro h0; apply hQ; rw [h0]; simp
      have hlt := Polynomial.degree_sub_lt_left hdegcomp.symm hBne hlccomp.symm
      rwa [hdegB] at hlt
  · intro n hn
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hBeval n]
    have hne : ((n : ℚ) - (e : ℚ)) = ((n - e : ℕ) : ℚ) := by rw [Nat.cast_sub hn]
    rw [hne, hBeval (n - e)]

/-- Auxiliary: the rational binomial polynomial `X·(X-1)···(X-i+1)/i!`, whose
evaluation at `q : ℚ` equals `Ring.choose q i`. -/
noncomputable def binomialPoly (i : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / (i.factorial : ℚ)) * descPochhammer ℚ i

open Polynomial in
/-- Evaluation of the rational binomial polynomial equals `Ring.choose`. -/
theorem binomialPoly_eval (i : ℕ) (q : ℚ) : (binomialPoly i).eval q = Ring.choose q i := by
  unfold binomialPoly
  rw [eval_mul, eval_C]
  have hdp : (descPochhammer ℚ i).eval q = (i.factorial : ℚ) * Ring.choose q i := by
    rw [← descPochhammer_map (algebraMap ℤ ℚ), ← eval₂_eq_eval_map, ← aeval_def, aeval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  rw [hdp]; field_simp

open Polynomial Filter in
/-- If a rational polynomial is eventually nonnegative along the integers, its
leading coefficient is nonnegative. -/
theorem leadingCoeff_nonneg_of_eventually_nonneg (P : Polynomial ℚ)
    (h : ∀ᶠ n : ℤ in atTop, 0 ≤ P.eval (n : ℚ)) :
    0 ≤ P.leadingCoeff := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt P.degree 0 with hd | hd
  · obtain ⟨n, hn⟩ := h.exists
    have hconst : P.eval (n : ℚ) = P.leadingCoeff := by
      conv_lhs => rw [eq_C_of_degree_le_zero hd]
      conv_rhs => rw [eq_C_of_degree_le_zero hd]
      rw [eval_C, leadingCoeff_C]
    rw [hconst] at hn
    exact absurd hn (not_le.mpr hlt)
  · have htb : Tendsto (fun x => eval x P) atTop atBot :=
      tendsto_atBot_of_leadingCoeff_nonpos P hd hlt.le
    have hcomp : Tendsto (fun n : ℤ => eval (n : ℚ) P) atTop atBot :=
      htb.comp tendsto_intCast_atTop_atTop
    have hev : ∀ᶠ n : ℤ in atTop, eval (n : ℚ) P < 0 := hcomp.eventually_lt_atBot 0
    obtain ⟨n, hn1, hn2⟩ := (h.and hev).exists
    exact absurd hn1 (not_le.mpr hn2)

open Polynomial Filter in
/-- If a rational polynomial is eventually nonpositive along the integers, its
leading coefficient is nonpositive. -/
theorem leadingCoeff_nonpos_of_eventually_nonpos (P : Polynomial ℚ)
    (h : ∀ᶠ n : ℤ in atTop, P.eval (n : ℚ) ≤ 0) :
    P.leadingCoeff ≤ 0 := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt P.degree 0 with hd | hd
  · obtain ⟨n, hn⟩ := h.exists
    have hconst : P.eval (n : ℚ) = P.leadingCoeff := by
      conv_lhs => rw [eq_C_of_degree_le_zero hd]
      conv_rhs => rw [eq_C_of_degree_le_zero hd]
      rw [eval_C, leadingCoeff_C]
    rw [hconst] at hn
    exact absurd hn (not_le.mpr hlt)
  · have htt : Tendsto (fun x => eval x P) atTop atTop :=
      tendsto_atTop_of_leadingCoeff_nonneg P hd hlt.le
    have hcomp : Tendsto (fun n : ℤ => eval (n : ℚ) P) atTop atTop :=
      htt.comp tendsto_intCast_atTop_atTop
    have hev : ∀ᶠ n : ℤ in atTop, 0 < eval (n : ℚ) P := hcomp.eventually_gt_atTop 0
    obtain ⟨n, hn1, hn2⟩ := (h.and hev).exists
    exact absurd hn1 (not_le.mpr hn2)

open Polynomial Filter in
/-- If `0 ≤ P` and `P ≤ Q` eventually along the integers, then `deg P ≤ deg Q`. -/
theorem degree_le_of_eventually_le (P Q : Polynomial ℚ) (h0 : ∀ᶠ n : ℤ in atTop, 0 ≤ P.eval (n : ℚ))
    (hle : ∀ᶠ n : ℤ in atTop, P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) : P.degree ≤ Q.degree := by
  by_contra hdeg
  rw [not_le] at hdeg
  have hDlead : (P - Q).leadingCoeff = P.leadingCoeff := leadingCoeff_sub_of_degree_lt hdeg
  have hPne : P ≠ 0 := by
    intro hP0
    rw [hP0, degree_zero] at hdeg
    exact absurd hdeg (by simp)
  have hDle : ∀ᶠ n : ℤ in atTop, (P - Q).eval (n : ℚ) ≤ 0 := by
    filter_upwards [hle] with n hn
    rw [eval_sub]; linarith
  have h1 : P.leadingCoeff ≤ 0 := by
    rw [← hDlead]; exact leadingCoeff_nonpos_of_eventually_nonpos (P - Q) hDle
  have h2 : 0 ≤ P.leadingCoeff := leadingCoeff_nonneg_of_eventually_nonneg P h0
  have : P.leadingCoeff = 0 := le_antisymm h1 h2
  rw [leadingCoeff_eq_zero] at this
  exact hPne this

open Polynomial Filter in
/-- If `f : ℤ → ℤ` is an eventually nonnegative numerical polynomial with `f n ≤ Q(n)`
for `n ≫ 0`, where `Q ∈ ℚ[T]` has `deg Q < d - 1`, then `f` agrees for large `n` with a
polynomial `P ∈ ℚ[T]` of degree `< d - 1`. -/
theorem isNumericalPolynomial_degree_lt_of_le (f : ℤ → ℤ) (hf : IsNumericalPolynomial f)
    (hf_nonneg : ∀ᶠ n : ℤ in Filter.atTop, 0 ≤ f n) (Q : Polynomial ℚ)
    (hQ : Q.degree < ((d - 1 : ℕ) : WithBot ℕ))
    (hle : ∀ᶠ n : ℤ in Filter.atTop, (f n : ℚ) ≤ Q.eval (n : ℚ)) :
    ∃ (P : Polynomial ℚ) (N : ℕ),
      P.degree < ((d - 1 : ℕ) : WithBot ℕ) ∧ ∀ n : ℕ, N ≤ n → (f n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨r, a, ha⟩ := hf
  set P : Polynomial ℚ := ∑ i : Fin (r + 1), C (a i : ℚ) * binomialPoly ↑i with hP
  have hPeval : ∀ᶠ n : ℤ in atTop, (f n : ℚ) = P.eval (n : ℚ) := by
    filter_upwards [ha] with n hn
    rw [hn, hP, eval_finsetSum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, binomialPoly_eval, zsmul_eq_mul]
    push_cast
    rw [mul_comm]
    congr 1
    simpa using Ring.map_choose (Int.castRingHom ℚ) n i
  have h0P : ∀ᶠ n : ℤ in atTop, 0 ≤ P.eval (n : ℚ) := by
    filter_upwards [hf_nonneg, hPeval] with n hnn heq
    rw [← heq]; exact_mod_cast hnn
  have hPQ : ∀ᶠ n : ℤ in atTop, P.eval (n : ℚ) ≤ Q.eval (n : ℚ) := by
    filter_upwards [hle, hPeval] with n hn heq
    rw [← heq]; exact hn
  have hdegPQ : P.degree ≤ Q.degree := degree_le_of_eventually_le P Q h0P hPQ
  rw [eventually_atTop] at hPeval
  obtain ⟨N₀, hN₀⟩ := hPeval
  refine ⟨P, N₀.toNat, lt_of_le_of_lt hdegPQ hQ, fun n hn => ?_⟩
  have hcast : N₀ ≤ (n : ℤ) := by
    calc
      N₀ ≤ (N₀.toNat : ℤ) := Int.self_le_toNat N₀
      _ ≤ (n : ℤ) := by exact_mod_cast hn
  exact hN₀ n hcast

end Stacks.HilbertFunction.PolynomialQuotient


end Worker3EulerSource27

section Worker3EulerSource28

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.AdmissibleModule, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Numerical polynomials in natural arguments and admissible graded modules

The `ℕ`-indexed notion `IsNumericalPolynomialByNaturalArgs` with its closure lemmas and the
first-difference criterion `numerical_polynomial_of_difference`; admissible graded modules
over `k[X_1, …, X_d]`; and admissibility of the kernel of multiplication by the last
variable.
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

namespace Stacks.HilbertFunction.PolynomialQuotient

variable {k : Type*} [Field k] {d : ℕ}

/-! ## Background fact (Stacks Proposition 10.58.7 / Example 10.58.9, Tags 00K1, 00K2)

For `M = S / I` with `I` a graded ideal, the Hilbert function `H_M`, extended by
`0` to negative degrees, is a numerical polynomial in the sense of
`IsNumericalPolynomial` (Stacks Definition 10.58.3, Tag 00JX). This holds for
every graded ideal, including `I = 0`; the main theorem below strengthens it, for
*nonzero* `I`, with the degree bound `< d - 1`. It is used as an input to the main
theorem (it supplies the representing polynomial whose degree we bound), so it is
placed before it.

It follows from the `ℕ`-indexed statement
`isNumericalPolynomialByNaturalArgs_hilbertFunction`, proved by induction on the
number of variables via the multiplication-by-`X_d` first-difference identity, and
the extension-by-zero lemma
`IsNumericalPolynomialByNaturalArgs.isNumericalPolynomial_extend`. -/

/-- **`ℕ`-indexed numerical polynomial (Stacks Definition, Tag 00JZ).**
`f : ℕ → ℤ` is a numerical polynomial in the `ℕ`-indexed sense if it is eventually
equal to a finite integer combination of binomial coefficients
`n ↦ ∑ i, (n.choose i) • a i`. -/
def IsNumericalPolynomialByNaturalArgs (f : ℕ → ℤ) : Prop :=
  ∃ (r : ℕ) (a : Fin (r + 1) → ℤ),
    ∀ᶠ n in Filter.atTop, f n = ∑ i : Fin (r + 1), (n.choose (i : ℕ)) • a i

/-- If `g : ℕ → ℤ` is a numerical polynomial in the `ℕ`-indexed sense, then its
extension by `0` to `ℤ` is a numerical polynomial in the sense of
`IsNumericalPolynomial`. -/
theorem IsNumericalPolynomialByNaturalArgs.isNumericalPolynomial_extend (g : ℕ → ℤ)
    (h : IsNumericalPolynomialByNaturalArgs g) :
    IsNumericalPolynomial (fun n : ℤ => if 0 ≤ n then (g n.toNat) else 0) := by
  obtain ⟨r, a, ha⟩ := h
  refine ⟨r, a, ?_⟩
  rw [Filter.eventually_atTop] at ha ⊢
  obtain ⟨N, hN⟩ := ha
  refine ⟨(N : ℤ), fun n hn => ?_⟩
  simp only
  have h0 : 0 ≤ n := le_trans (Int.natCast_nonneg N) hn
  rw [if_pos h0]
  have htoNat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg h0
  have hNle : N ≤ n.toNat := by
    have : (N : ℤ) ≤ (n.toNat : ℤ) := by
      rw [htoNat]; exact hn
    exact_mod_cast this
  rw [hN n.toNat hNle]
  apply Finset.sum_congr rfl
  intro i _
  have hc : Ring.choose n (i : ℕ) = ((n.toNat.choose (i : ℕ) : ℕ) : ℤ) := by
    conv_lhs =>
      rw [← htoNat]; rw [Ring.choose_natCast]
  rw [hc, natCast_zsmul]

/-! ### CORE LEMMA overview (Stacks Proposition 10.58.7, Tags 00K1/00K2)

For `M = S / I` with `I` a graded ideal, the Hilbert function
`n ↦ H_M(n) = dim_k(M_n)`, as a `ℕ`-indexed function, is a numerical polynomial in
the `ℕ`-indexed sense.

Argument. Prove the more general
statement that the Hilbert function of *any* finitely generated graded
`S^{(d)} = k[X_1,…,X_d]`-module that is bounded-below with finite-dimensional
graded pieces ("admissible") is a numerical polynomial, by induction on `d`.

* Base `d = 0`: `S^{(0)} = k`, an admissible graded `k`-module is supported in
  finitely many degrees, so `H_M(n) = 0` for `n ≫ 0` — numerical (`binomial_sum`
  with zero coefficients).
* Step `d ≥ 1`: let `x = X_d`. `K = ker(·x)` and `C = M / xM` are admissible
  graded modules over `S^{(d)}/(X_d) ≅ S^{(d-1)}`, so by IH `H_K`, `H_C` are
  numerical. The degreewise rank–nullity identity for `·x : M_{n-1} → M_n` gives
  `H_M(n) - H_M(n-1) = H_C(n) - H_K(n-1)`. The right-hand side is numerical by the
  inductive hypothesis and the closure lemmas below. Hence the first difference of
  `H_M` is numerical, so by `numerical_polynomial_of_difference` `H_M` is numerical. -/

/-! ### Closure lemmas for `IsNumericalPolynomialByNaturalArgs`

`ℕ`-indexed numerical polynomials are closed under eventual equality, addition,
negation, subtraction, and the unit shift `n ↦ g (n - 1)`. -/

/-- If `f = g` eventually and `g` is a
`ℕ`-indexed numerical polynomial, so is `f`. -/
theorem IsNumericalPolynomialByNaturalArgs.congr {f g : ℕ → ℤ}
    (h : ∀ᶠ n in Filter.atTop, f n = g n)
    (hg : IsNumericalPolynomialByNaturalArgs g) : IsNumericalPolynomialByNaturalArgs f := by
  obtain ⟨r, a, ha⟩ := hg
  exact ⟨r, a, h.and ha |>.mono (fun n ⟨h1, h2⟩ => h1.trans h2)⟩

/-- Range-sum reformulation of `IsNumericalPolynomialByNaturalArgs`: `f` is a
`ℕ`-indexed numerical polynomial iff it is eventually a finite range-sum
`∑ i ∈ range (t+1), n.choose i • c i` for some length `t` and coefficient
function `c : ℕ → ℤ`. This is the convenient shape for padding to a common length. -/
theorem isNumericalPolynomialByNaturalArgs_iff_range (f : ℕ → ℤ) :
    IsNumericalPolynomialByNaturalArgs f ↔
      ∃ (t : ℕ) (c : ℕ → ℤ),
        ∀ᶠ n in Filter.atTop, f n = ∑ i ∈ Finset.range (t + 1), n.choose i • c i := by
  constructor
  · rintro ⟨r, a, ha⟩
    refine ⟨r, fun i => if h : i < r + 1 then a ⟨i, h⟩ else 0, ha.mono (fun n hn => ?_)⟩
    rw [hn, Finset.sum_range fun i => n.choose i • (if h : i < r + 1 then a ⟨i, h⟩ else (0 : ℤ))]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  · rintro ⟨t, c, hc⟩
    refine ⟨t, fun i => c (i : ℕ), hc.mono (fun n hn => ?_)⟩
    rw [hn, Finset.sum_range fun i => n.choose i • c i]

/-- Zero-padding a range-sum representation out to a longer range. -/
private theorem npba_pad (t T : ℕ) (hT : t + 1 ≤ T + 1) (c : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (t + 1), n.choose i • c i =
      ∑ i ∈ Finset.range (T + 1), n.choose i • (if i < t + 1 then c i else 0) := by
  have hsub : Finset.range (t + 1) ⊆ Finset.range (T + 1) := by
    intro x hx; rw [Finset.mem_range] at hx ⊢; omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; simp [hi]
  · intro i _ hi
    rw [Finset.mem_range] at hi; simp [hi]

/-- Additive closure. -/
theorem IsNumericalPolynomialByNaturalArgs.add {f g : ℕ → ℤ}
    (hf : IsNumericalPolynomialByNaturalArgs f) (hg : IsNumericalPolynomialByNaturalArgs g) :
    IsNumericalPolynomialByNaturalArgs (fun n => f n + g n) := by
  rw [isNumericalPolynomialByNaturalArgs_iff_range] at hf hg ⊢
  obtain ⟨t, c, hc⟩ := hf
  obtain ⟨s, e, he⟩ := hg
  refine ⟨max t s, fun i => (if i < t + 1 then c i else 0) + (if i < s + 1 then e i else 0), ?_⟩
  filter_upwards [hc, he] with n hcn hen
  rw [hcn, hen]
  rw [npba_pad t (max t s) (by omega) c n, npba_pad s (max t s) (by omega) e n]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [smul_add]

/-- Negation closure. -/
theorem IsNumericalPolynomialByNaturalArgs.neg {f : ℕ → ℤ}
    (hf : IsNumericalPolynomialByNaturalArgs f) :
    IsNumericalPolynomialByNaturalArgs (fun n => -f n) := by
  rw [isNumericalPolynomialByNaturalArgs_iff_range] at hf ⊢
  obtain ⟨t, c, hc⟩ := hf
  refine ⟨t, fun i => -c i, hc.mono (fun n hn => ?_)⟩
  rw [hn]
  simp only [smul_neg]
  exact (Finset.sum_neg_distrib _).symm

/-- Subtraction closure. -/
theorem IsNumericalPolynomialByNaturalArgs.sub {f g : ℕ → ℤ}
    (hf : IsNumericalPolynomialByNaturalArgs f) (hg : IsNumericalPolynomialByNaturalArgs g) :
    IsNumericalPolynomialByNaturalArgs (fun n => f n - g n) :=
  (hf.add hg.neg).congr (Filter.Eventually.of_forall fun n => by ring)

/-- The constant range-sum function is a numerical polynomial (the `binomial_sum`
primitive transported to the `ℕ`-indexed range-sum shape). -/
theorem isNumericalPolynomialByNaturalArgs_binomial_sum (t : ℕ) (c : ℕ → ℤ) :
    IsNumericalPolynomialByNaturalArgs
      (fun n => ∑ i ∈ Finset.range (t + 1), n.choose i • c i) := by
  rw [isNumericalPolynomialByNaturalArgs_iff_range]
  exact ⟨t, c, Filter.Eventually.of_forall (fun _ => rfl)⟩

/-- A constant function is a `ℕ`-indexed numerical polynomial. -/
private theorem npba_const (K : ℤ) : IsNumericalPolynomialByNaturalArgs (fun _ : ℕ => K) := by
  refine (isNumericalPolynomialByNaturalArgs_binomial_sum 0 (fun _ => K)).congr ?_
  apply Filter.Eventually.of_forall; intro n; simp

/-- A single binomial coefficient `n ↦ n.choose i` is a `ℕ`-indexed numerical polynomial. -/
private theorem npba_choose (i : ℕ) :
    IsNumericalPolynomialByNaturalArgs (fun n => (n.choose i : ℤ)) := by
  refine (isNumericalPolynomialByNaturalArgs_binomial_sum i
    (fun j => if j = i then 1 else 0)).congr ?_
  apply Filter.Eventually.of_forall
  intro n
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; rw [Finset.mem_range] at hmem; omega

/-- Scalar-multiplication closure: if `f` is a `ℕ`-indexed numerical polynomial then
so is `n ↦ m * f n` (multiply the coefficient function by `m`). -/
private theorem npba_smul (m : ℤ) {f : ℕ → ℤ} (hf : IsNumericalPolynomialByNaturalArgs f) :
    IsNumericalPolynomialByNaturalArgs (fun n => m * f n) := by
  rw [isNumericalPolynomialByNaturalArgs_iff_range] at hf ⊢
  obtain ⟨t, c, hc⟩ := hf
  refine ⟨t, fun i => m * c i, hc.mono (fun n hn => ?_)⟩
  rw [hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A single shifted binomial `n ↦ (n-1).choose i` is a `ℕ`-indexed numerical
polynomial, by induction on `i` via Pascal's rule. -/
private theorem npba_shiftBinom (i : ℕ) :
    IsNumericalPolynomialByNaturalArgs (fun n => ((n - 1).choose i : ℤ)) := by
  induction i with
  | zero =>
    refine (npba_const 1).congr ?_
    apply Filter.Eventually.of_forall
    intro n
    simp
  | succ i
    ih =>
    have hsub := IsNumericalPolynomialByNaturalArgs.sub (npba_choose (i + 1)) ih
    refine IsNumericalPolynomialByNaturalArgs.congr ?_ hsub
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left]
    rw [Nat.add_comm 1 m, Nat.choose_succ_succ]
    push_cast
    ring

/-- A finite range-indexed sum of `ℕ`-indexed numerical polynomials is one. -/
private theorem npba_sum_range (N : ℕ) (F : ℕ → ℕ → ℤ)
    (hF : ∀ i ∈ Finset.range N, IsNumericalPolynomialByNaturalArgs (fun n => F i n)) :
    IsNumericalPolynomialByNaturalArgs (fun n => ∑ i ∈ Finset.range N, F i n) := by
  induction N with
  | zero => simpa using npba_const 0
  | succ N
    ih =>
    have hrest : IsNumericalPolynomialByNaturalArgs (fun n => ∑ i ∈ Finset.range N, F i n) :=
      ih fun i hi => hF i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    refine IsNumericalPolynomialByNaturalArgs.congr (.of_forall fun n => ?_)
      (IsNumericalPolynomialByNaturalArgs.add hrest (hF N (Finset.self_mem_range_succ N)))
    rw [Finset.sum_range_succ]

/-- The unit shift `n ↦ g (n - 1)` of an `ℕ`-indexed numerical polynomial is again one. -/
theorem IsNumericalPolynomialByNaturalArgs.comp_sub_one {g : ℕ → ℤ}
    (hg : IsNumericalPolynomialByNaturalArgs g) :
    IsNumericalPolynomialByNaturalArgs (fun n => g (n - 1)) := by
  rw [isNumericalPolynomialByNaturalArgs_iff_range] at hg
  obtain ⟨t, c, hc⟩ := hg
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  -- For `n ≥ N+1`, `g (n-1) = ∑ i ∈ range (t+1), (n-1).choose i • c i`, a finite sum
  -- of `c i`-multiples of the shifted binomials `npba_shiftBinom i`.
  have hsum :
    IsNumericalPolynomialByNaturalArgs
      (fun n => ∑ i ∈ Finset.range (t + 1), ((n - 1).choose i : ℤ) • c i) := by
    have hmul :
      IsNumericalPolynomialByNaturalArgs
        (fun n => ∑ i ∈ Finset.range (t + 1), c i * ((n - 1).choose i : ℤ)) :=
      npba_sum_range _ _ fun i _ => npba_smul (c i) (npba_shiftBinom i)
    refine IsNumericalPolynomialByNaturalArgs.congr (.of_forall fun n => ?_) hmul
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul, mul_comm]
  refine IsNumericalPolynomialByNaturalArgs.congr ?_ hsum
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : N ≤ n - 1 := by omega
  rw [hN (n - 1) hn1]
  simp only [natCast_zsmul]

/-- **Antidifference closure (Stacks Lemma, Tag 00JZ).** If the first difference
`n ↦ f n - f (n-1)` of `f : ℕ → ℤ` is a `ℕ`-indexed numerical polynomial, then so
is `f`. -/
theorem numerical_polynomial_of_difference (f : ℕ → ℤ)
    (h : IsNumericalPolynomialByNaturalArgs (fun n => f n - f (n - 1))) :
    IsNumericalPolynomialByNaturalArgs f := by
  -- Reformulate the difference as a range sum.
  rw [isNumericalPolynomialByNaturalArgs_iff_range] at h
  obtain ⟨t, c, hc⟩ := h
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  -- The antidifference candidate: `F n = ∑ i, c i • (n.choose (i+1) + n.choose i)`.
  -- Its first difference is `∑ i, n.choose i • c i = f n - f (n-1)` for `n ≥ N+1`.
  set F : ℕ → ℤ := fun n =>
    ∑ i ∈ Finset.range (t + 1), c i * ((n.choose (i + 1) : ℤ) + (n.choose i : ℤ)) with hF
  -- `F` is a `ℕ`-indexed numerical polynomial.
  have hFnpba : IsNumericalPolynomialByNaturalArgs F := by
    rw [hF]
    apply npba_sum_range
    intro i _
    apply npba_smul
    exact (npba_choose (i + 1)).add (npba_choose i)
  -- The first difference of `F` equals `f n - f (n-1)` for `n ≥ N+1`.
  have hdiff : ∀ n, N + 1 ≤ n → F n - F (n - 1) = f n - f (n - 1) := by
    intro n hn
    rw [hN n (by omega)]
    rw [hF]
    simp only
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    -- write n = m + 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ' m i]
    push_cast
    ring
  -- Hence `f - F` is eventually constant equal to `K := f (N+1) - F (N+1)`.
  set K : ℤ := f (N + 1) - F (N + 1) with hK
  have hconst : ∀ n, N + 1 ≤ n → f n - F n = K := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge (N + 1) (m + 1) with hlt | hge
      · -- m + 1 > N + 1, so m ≥ N + 1
        have hmge : N + 1 ≤ m := by omega
        have hd := hdiff (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hd
        have := ih hmge
        linarith [hd, this]
      · -- m + 1 = N + 1
        have : m + 1 = N + 1 := by omega
        rw [this, hK]
  -- So `f n = F n + K` eventually; both are numerical, so `f` is.
  have hsum := IsNumericalPolynomialByNaturalArgs.add hFnpba (npba_const K)
  refine IsNumericalPolynomialByNaturalArgs.congr ?_ hsum
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have := hconst n hn
  change f n = F n + K
  linarith [this]

/-! ### The analytic core: the generalized graded-module Hilbert–Serre induction

By `numerical_polynomial_of_difference`, to show `H_M` is a numerical polynomial it
suffices to show its first difference `n ↦ H_M(n) - H_M(n-1)` is one. The
first-difference fact is the genuine content of Stacks Prop 10.58.7: it is proved by
induction on the number of variables `d` via the multiplication-by-`X_d`
rank–nullity identity `H_M(n) - H_M(n-1) = H_C(n) - H_K(n-1)`, where `K = ker(·X_d)`
and `C = M/X_d M` are admissible graded `S^{(d-1)}`-modules.
Carrying out that induction faithfully requires generalizing
from `S/I` to arbitrary finitely generated admissible graded modules. We set up that
generalization here: an `AdmissibleGradedModule` datum, the generalized Hilbert
function `hilb`, the induction `isNumericalPolynomialByNaturalArgs_hilb`, and the
specialization to `M = S/I`. -/

/-- An **admissible graded module** over `S = MvPolynomial (Fin d) k`: a module `M`
equipped with an internal `ℕ`-grading `Mgr : ℕ → Submodule k M` (by `k`-submodules),
compatible with multiplication by the variables (which raise degree by `1`), with
finite-dimensional graded pieces, and finitely generated as an `S`-module. This is
exactly the package the Hilbert-function induction on `d` needs; it specializes to
`M = S/I`. (Encoding choice: an `ℕ`-grading suffices because all modules in the
argument are non-negatively graded; the negative pieces are `0`. The universe of `M`
is pinned to that of `k` via `.{u}` so existential statements over
`AdmissibleGradedModule k d` carry no free universe metavariable.) -/
structure AdmissibleGradedModule (k : Type u) [Field k] (d : ℕ) where
  /-- the underlying module -/
  M : Type u
  [addCommGroup : AddCommGroup M]
  [moduleK : Module k M]
  [moduleS : Module (MvPolynomial (Fin d) k) M]
  [tower : IsScalarTower k (MvPolynomial (Fin d) k) M]
  /-- the `ℕ`-grading by `k`-submodules -/
  Mgr : ℕ → Submodule k M
  /-- the grading is internally independent (direct) -/
  iSupIndep : iSupIndep Mgr
  /-- the grading spans `M` -/
  iSup_eq : iSup Mgr = ⊤
  /-- each graded piece is finite-dimensional over `k` -/
  finite : ∀ n, Module.Finite k (Mgr n)
  /-- multiplication by a variable sends `M_n` into `M_{n+1}` -/
  smul_mem :
    ∀ (i : Fin d) (n : ℕ) (x : M),
      x ∈ Mgr n → ((MvPolynomial.X i : MvPolynomial (Fin d) k) • x) ∈ Mgr (n + 1)
  /-- `M` is finitely generated as an `S`-module -/
  fg : Module.Finite (MvPolynomial (Fin d) k) M


instance {k : Type u} [Field k] {d : ℕ} (A : AdmissibleGradedModule k d) :
    AddCommGroup A.M := A.addCommGroup
instance {k : Type u} [Field k] {d : ℕ} (A : AdmissibleGradedModule k d) :
    Module k A.M := A.moduleK
instance {k : Type u} [Field k] {d : ℕ} (A : AdmissibleGradedModule k d) :
    Module (MvPolynomial (Fin d) k) A.M := A.moduleS
instance {k : Type u} [Field k] {d : ℕ} (A : AdmissibleGradedModule k d) :
    IsScalarTower k (MvPolynomial (Fin d) k) A.M := A.tower


/-- The **generalized Hilbert function** of an admissible graded module:
`H_M(n) = dim_k(M_n)`, as a `ℤ`-valued function. -/
noncomputable def AdmissibleGradedModule.hilb {d : ℕ} (A : AdmissibleGradedModule k d) (n : ℕ) :
    ℤ :=
  (Module.finrank k (A.Mgr n) : ℤ)

/-- An admissible graded module over `S^{(0)} = k` is finite-dimensional, hence
supported in finitely many degrees, so its Hilbert function is eventually `0`. -/
theorem AdmissibleGradedModule.hilb_eventually_eq_zero (A : AdmissibleGradedModule k 0) :
    ∀ᶠ n in Filter.atTop, A.hilb n = 0 := by
  -- `MvPolynomial (Fin 0) k` is finite over `k`, so via the scalar tower and `A.fg`,
  -- `A.M` is finite-dimensional over `k`.
  have hSfin : Module.Finite k (MvPolynomial (Fin 0) k) :=
    Module.Finite.of_surjective (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearMap
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective
  have hfgS : Module.Finite (MvPolynomial (Fin 0) k) A.M := A.fg
  have hMfin : Module.Finite k A.M := Module.Finite.trans (MvPolynomial (Fin 0) k) A.M
  -- The independent family `A.Mgr` has finite non-⊥ support.
  have hfin : {n | A.Mgr n ≠ ⊥}.Finite := WellFoundedLT.finite_ne_bot_of_iSupIndep A.iSupIndep
  -- Bound the support.
  obtain ⟨N, hN⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have hbot : A.Mgr n = ⊥ := by
    by_contra h
    have : n ≤ N := hN h
    omega
  change (Module.finrank k (A.Mgr n) : ℤ) = 0
  rw [hbot]
  simp [finrank_bot]

/-- The degreewise **multiplication-by-`X_{last}`** map `A.Mgr m → A.Mgr (m+1)` for an
admissible graded `S^{(d+1)}`-module `A`. It is `k`-linear; `A.smul_mem` guarantees that
multiplying an element of `A.Mgr m` by the last variable lands in `A.Mgr (m+1)`. The
kernel of this map (in degree `m`) is the degree-`m` piece of `K = ker(·X_last)`, and its
cokernel `A.Mgr (m+1) / range` is the degree-`(m+1)` piece of `C = M/(X_last·M)`. -/
noncomputable def mulXLastDeg {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) (m : ℕ) :
    A.Mgr m →ₗ[k] A.Mgr (m + 1)
    where
  toFun x :=
    ⟨(MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (x : A.M),
      A.smul_mem (Fin.last d) m x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change
      (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • ((x : A.M) + y) =
        (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (x : A.M) +
          (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (y : A.M)
    rw [smul_add]
  map_smul' c x := by
    apply Subtype.ext
    change
      (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (c • (x : A.M)) =
        c • ((MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (x : A.M))
    rw [smul_comm]

/- The graded kernel as an admissible `S^{(d)}`-module.
For an admissible graded `S^{(d+1)}`-module `A`, the kernel `K = ker(·X_last)` is an
admissible graded `S^{(d)}`-module whose degree-`m` Hilbert value equals the dimension of
the kernel of the degreewise map `mulXLastDeg A m : A.Mgr m → A.Mgr (m+1)`.

Construction: `K = ker(·X_last) ⊆ A.M` is a graded submodule (its homogeneous pieces are
`K_m = ker(mulXLastDeg A m)`, mapped into `A.M`); `X_last` annihilates `K`, so the
`S^{(d+1)}`-action factors through `S^{(d+1)}/(X_last) ≅ S^{(d)}` (`MvPolynomial.finSuccEquiv`
/ rename), making `K` an `S^{(d)}`-module; it is f.g. (submodule of a Noetherian f.g.
module) and finite-dim degreewise (sits inside `A.Mgr`). -/
/-- **Homogeneity of the kernel of a degree-shifting linear map.** If `T : M → M` raises
degree by one (`T (p n) ⊆ p (n+1)`) for an independent spanning grading `p`, then any
`y` with `T y = 0` decomposes into homogeneous pieces each lying in `ker T`. -/
theorem ker_homogeneous {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ → Submodule R M) (T : M →ₗ[R] M) (hindep : iSupIndep p) (htop : iSup p = ⊤)
    (hshift : ∀ (n : ℕ) (x : M), x ∈ p n → T x ∈ p (n + 1)) (y : M) (hy : T y = 0) :
    y ∈ ⨆ n, (p n ⊓ LinearMap.ker T) := by
  classical
  have hymem : y ∈ ⨆ n, p n := htop ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hymem
  obtain ⟨f, hf⟩ := hymem
  set L := DFinsupp.lsum ℕ (fun n => (p n).subtype) with hL
  have hLeq : ∀ (φ : Π₀ n, p n), L φ = φ.sum (fun n b => (b : M)) := by
    intro φ
    simp only [hL, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]; rfl
  set g : Π₀ n, p n :=
    f.sum
      (fun i fi =>
        DFinsupp.single (i + 1) (⟨T (fi : M), hshift i fi fi.property⟩ : p (i + 1))) with
    hg
  have hLg : L g = T y := by
    rw [hg, map_dfinsuppSum]
    rw [← hf, hLeq, map_dfinsuppSum]
    have hfun :
      (fun a (b : p a) =>
          L (DFinsupp.single (a + 1) (⟨T (b : M), hshift a b b.property⟩ : p (a + 1)))) =
        (fun a (b : p a) => T (b : M)) := by
      funext a b
      rw [hL, DFinsupp.lsum_single]
      rfl
    rw [hfun]
  have hg0 : g = 0 := by
    apply hindep.dfinsupp_lsum_injective
    rw [← hL, hLg, hy]; simp
  have hfker : ∀ i, T (f i : M) = 0 := by
    intro i
    have hgi : g (i + 1) = 0 := by
      rw [hg0]; rfl
    have hval : ((g (i + 1) : p (i + 1)) : M) = T (f i : M) := by
      rw [hg, DFinsupp.sum_apply]
      let h₀ : (j : ℕ) → p j → p (i + 1) := fun j fj =>
        (DFinsupp.single (j + 1) (⟨T (fj : M), hshift j fj fj.property⟩ : p (j + 1)) :
            Π₀ n, ↥(p n))
          (i + 1)
      have hpush := map_dfinsuppSum (AddSubmonoidClass.subtype (p (i + 1))) f h₀
      change (AddSubmonoidClass.subtype (p (i + 1))) (f.sum h₀) = T (f i : M)
      rw [hpush]
      rw [show
          (f.sum fun j (fj : p j) => (AddSubmonoidClass.subtype (p (i + 1))) (h₀ j fj)) =
            ∑ j ∈ f.support, (AddSubmonoidClass.subtype (p (i + 1))) (h₀ j (f j))
          from rfl]
      rw [Finset.sum_eq_single i]
      · change ((h₀ i (f i) : p (i + 1)) : M) = T (f i : M)
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_pos rfl]
      · intro j _ hji
        change ((h₀ j (f j) : p (i + 1)) : M) = 0
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_neg (by omega)]
        simp
      · intro hni
        rw [DFinsupp.mem_support_toFun] at hni
        have hfi0 : f i = 0 := by simpa using hni
        change ((h₀ i (f i) : p (i + 1)) : M) = 0
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_pos rfl]
        rw [hfi0]
        simp
    rw [← hval, hgi]; simp
  rw [← hf, hLeq]
  refine Submodule.dfinsuppSum_mem _ f _ ?_
  intro i _
  refine Submodule.mem_iSup_of_mem i ?_
  refine Submodule.mem_inf.mpr ⟨(f i).property, ?_⟩
  rw [LinearMap.mem_ker]
  exact hfker i

/-- Independence of a family is preserved under `comap` along an injective linear map. -/
theorem iSupIndep_comap_of_injective {ι R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (φ : M →ₗ[R] N) (hφ : Function.Injective φ)
    {p : ι → Submodule R N}
    (h : iSupIndep p) : iSupIndep (fun n => Submodule.comap φ (p n)) := by
  rw [iSupIndep_def] at h ⊢
  intro i
  have hle :
    (⨆ (j : ι) (_ : j ≠ i), Submodule.comap φ (p j)) ≤
      Submodule.comap φ (⨆ (j : ι) (_ : j ≠ i), p j) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => p j) j hj)
  refine Disjoint.mono_right hle ?_
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  rw [Submodule.mem_comap] at hx1 hx2
  have hd := h i
  rw [Submodule.disjoint_def] at hd
  have := hd (φ x) hx1 hx2
  exact hφ (by simpa using this)

/-- The `k`-algebra map `S^{(d+1)} → S^{(d)}` sending the last variable to `0` and the
remaining variables to themselves. -/
noncomputable def qmap (k : Type*) [Field k] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin d) k) MvPolynomial.X)

/-- Setting the last variable to zero is a left inverse of adjoining it: `qmap` undoes
`rename Fin.castSucc`. -/
theorem qmap_rename_castSucc (k : Type*) [Field k] (d : ℕ) (p : MvPolynomial (Fin d) k) :
    qmap k d (MvPolynomial.rename Fin.castSucc p) = p := by
  rw [qmap, MvPolynomial.aeval_rename]
  rw [show
      (Fin.lastCases (0 : MvPolynomial (Fin d) k) MvPolynomial.X) ∘ Fin.castSucc =
        MvPolynomial.X
      by
      funext i; simp [Fin.lastCases_castSucc]]
  rw [MvPolynomial.aeval_X_left]; rfl

/-- The map setting the last variable to zero is surjective. -/
theorem qmap_surjective (k : Type*) [Field k] (d : ℕ) : Function.Surjective (qmap k d) := fun p =>
  ⟨MvPolynomial.rename Fin.castSucc p, qmap_rename_castSucc k d p⟩

/-- The difference `s - rename(castSucc)(qmap s)` lies in the ideal generated by the last
variable; hence it annihilates anything killed by the last variable. -/
theorem sub_rename_qmap_mem_span_X_last (k : Type*) [Field k] (d : ℕ)
    (s : MvPolynomial (Fin (d + 1)) k) :
    s - (MvPolynomial.rename Fin.castSucc) (qmap k d s) ∈
      Ideal.span {(MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k)} := by
  induction s using MvPolynomial.induction_on with
  | C
    a =>
    simp only [qmap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C,
      sub_self]
    exact Submodule.zero_mem _
  | add p q hp
    hq =>
    have heq :
      (p + q) - (MvPolynomial.rename Fin.castSucc) (qmap k d (p + q)) =
        (p - (MvPolynomial.rename Fin.castSucc) (qmap k d p)) +
          (q - (MvPolynomial.rename Fin.castSucc) (qmap k d q)) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    induction j using Fin.lastCases with
    | last =>
      rw [map_mul]
      have hq0 : qmap k d (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) = 0 := by
        simp [qmap, Fin.lastCases_last]
      rw [hq0, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.mem_span_singleton_self _)
    | cast i =>
      rw [map_mul]
      have hqc :
        qmap k d (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) k) =
          MvPolynomial.X i := by
        simp [qmap, Fin.lastCases_castSucc]
      rw [hqc, map_mul, MvPolynomial.rename_X]
      rw [show
          p * MvPolynomial.X (Fin.castSucc i) -
              (MvPolynomial.rename Fin.castSucc) (qmap k d p) * MvPolynomial.X (Fin.castSucc i) =
            (p - (MvPolynomial.rename Fin.castSucc) (qmap k d p)) * MvPolynomial.X (Fin.castSucc i)
          by ring]
      exact Ideal.mul_mem_right _ _ hp

/-- The kernel of multiplication by the last variable on an admissible graded module over
`d + 1` variables is again admissible, over `d` variables, with the expected dimensions. -/
theorem exists_kernel_admissible {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ Kmod : AdmissibleGradedModule k d,
      ∀ m : ℕ, Kmod.hilb m = (Module.finrank k (LinearMap.ker (mulXLastDeg A m)) : ℤ) := by
  classical
  set ren : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
    MvPolynomial.rename Fin.castSucc with hren
  set lXS : A.M →ₗ[MvPolynomial (Fin (d + 1)) k] A.M :=
    LinearMap.lsmul (MvPolynomial (Fin (d + 1)) k) A.M (MvPolynomial.X (Fin.last d)) with hlXS
  set lX : A.M →ₗ[k] A.M := lXS.restrictScalars k with hlX
  set K : Submodule (MvPolynomial (Fin (d + 1)) k) A.M := LinearMap.ker lXS with hK
  -- instances on ↥K
  let smulS₀ : SMul (MvPolynomial (Fin d) k) K := ⟨fun r x => (ren r) • x⟩
  letI moduleS₀ : Module (MvPolynomial (Fin d) k) K := Module.compHom (M := K) ren.toRingHom
  let tower₀ : IsScalarTower k (MvPolynomial (Fin d) k) K := by
    refine ⟨fun c r x => ?_⟩
    change (ren (c • r)) • x = c • ((ren r) • x)
    rw [map_smul, smul_assoc]
  -- grading
  set Kgr : ℕ → Submodule k K := fun m =>
    Submodule.comap ((K.subtype).restrictScalars k) (A.Mgr m) with hKgr
  -- the k-linear subtype embedding ↥K → A.M
  set ι : K →ₗ[k] A.M := (K.subtype).restrictScalars k with hι
  have hι_inj : Function.Injective ι := by
    rw [hι]; exact Subtype.coe_injective
  -- key: lX x = X_last • x and membership in K means X_last • x = 0
  have hlX_apply :
    ∀ x : A.M, lX x = (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • x := by
    intro x; rfl
  refine
    ⟨{  M := K
        Mgr := Kgr
        iSupIndep := ?_
        iSup_eq := ?_
        finite := ?_
        smul_mem := ?_
        fg := ?_ }, ?_⟩
  · -- iSupIndep
    exact iSupIndep_comap_of_injective ι hι_inj A.iSupIndep
  · -- iSup_eq
    -- shift fact for lX
    have hshiftlX : ∀ (n : ℕ) (x : A.M), x ∈ A.Mgr n → lX x ∈ A.Mgr (n + 1) := by
      intro n x hx
      rw [hlX_apply]
      exact A.smul_mem (Fin.last d) n x hx
    -- range ι = ker lX
    have hrange : LinearMap.range ι = LinearMap.ker lX := by
      rw [hι, LinearMap.range_restrictScalars, Submodule.range_subtype, hlX,
        LinearMap.ker_restrictScalars, hK]
    -- reduce via injectivity of map ι
    apply Submodule.map_injective_of_injective hι_inj
    rw [Submodule.map_iSup, Submodule.map_top]
    have hmc : ∀ n, Submodule.map ι (Kgr n) = LinearMap.ker lX ⊓ A.Mgr n := by
      intro n
      rw [hKgr, Submodule.map_comap_eq, hrange]
    rw [iSup_congr hmc]
    -- ⨆ (ker lX ⊓ A.Mgr n) = range ι = ker lX
    rw [hrange]
    apply le_antisymm
    · exact iSup_le fun n => inf_le_left
    · intro w hw
      have hwker : lX w = 0 := hw
      have hmem := ker_homogeneous A.Mgr lX A.iSupIndep A.iSup_eq hshiftlX w hwker
      have hcongr : (⨆ n, (A.Mgr n ⊓ LinearMap.ker lX)) = ⨆ n, (LinearMap.ker lX ⊓ A.Mgr n) :=
        iSup_congr fun n => inf_comm _ _
      rwa [hcongr] at hmem
  · -- finite
    intro n
    have : Module.Finite k (A.Mgr n) := A.finite n
    -- embed Kgr n into A.Mgr n
    let e : Kgr n →ₗ[k] A.Mgr n :=
      LinearMap.codRestrict (A.Mgr n) (ι ∘ₗ (Kgr n).subtype) fun y => y.property
    have he : Function.Injective e := by
      intro a b hab
      have : ι ((Kgr n).subtype a) = ι ((Kgr n).subtype b) := by
        simpa [e, LinearMap.codRestrict] using congrArg (Subtype.val) hab
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val (hι_inj this)))
    exact Module.Finite.of_injective e he
  · -- smul_mem
    intro i n x hx
    change (MvPolynomial.X i • x) ∈ Submodule.comap ((K.subtype).restrictScalars k) (A.Mgr (n + 1))
    rw [Submodule.mem_comap]
    have hxmem : (x : A.M) ∈ A.Mgr n := hx
    have hcoe1 :
      ((K.subtype).restrictScalars k) ((MvPolynomial.X i : MvPolynomial (Fin d) k) • x) =
        ren (MvPolynomial.X i : MvPolynomial (Fin d) k) • (x : A.M) :=
      rfl
    rw [hcoe1, hren, MvPolynomial.rename_X]
    exact A.smul_mem (Fin.castSucc i) n (x : A.M) hxmem
  · -- fg
    -- K is f.g. over R₁ = S^(d+1) (Noetherian)
    have hR1fin : Module.Finite (MvPolynomial (Fin (d + 1)) k) A.M := A.fg
    have hnoeth : IsNoetherian (MvPolynomial (Fin (d + 1)) k) A.M :=
      isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial (Fin (d + 1)) k) A.M
    have hKfin1 : Module.Finite (MvPolynomial (Fin (d + 1)) k) K :=
      Module.Finite.iff_fg.mpr ((isNoetherian_def.mp hnoeth) K)
    -- key semilinearity: s • v = qmap(s) •_R₀ v for v ∈ K
    have hsurj : RingHomSurjective (qmap k d).toRingHom := ⟨qmap_surjective k d⟩
    have hkey : ∀ (s : MvPolynomial (Fin (d + 1)) k) (x : K), ((qmap k d s) • x : K) = s • x := by
      intro s x
      apply Subtype.ext
      change ren (qmap k d s) • (x : A.M) = s • (x : A.M)
      have hxk : (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • (x : A.M) = 0 := by
        have hx2 : lXS (x : A.M) = 0 := LinearMap.mem_ker.mp x.property
        rwa [hlXS] at hx2
      have hmem := sub_rename_qmap_mem_span_X_last k d s
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨h, hh⟩ := hmem
      have : (s - ren (qmap k d s)) • (x : A.M) = 0 := by
        rw [hren] at *
        rw [hh, mul_comm, mul_smul, hxk, smul_zero]
      rw [sub_smul, sub_eq_zero] at this
      exact this.symm
    -- the qmap-semilinear identity map K → K
    let f : K →ₛₗ[(qmap k d).toRingHom] K :=
      { toFun := id
        map_add' := fun a b => rfl
        map_smul' := fun s x => (hkey s x).symm }
    exact Module.Finite.of_surjective f (fun x => ⟨x, rfl⟩)
  · -- hilb
    intro m
    change
      (Module.finrank k (Kgr m) : ℤ) = (Module.finrank k (LinearMap.ker (mulXLastDeg A m)) : ℤ)
    have hfr : Module.finrank k (Kgr m) = Module.finrank k (LinearMap.ker (mulXLastDeg A m)) := by
      apply LinearEquiv.finrank_eq
      -- build equiv Kgr m ≃ₗ[k] ker (mulXLastDeg A m)
      refine
        LinearEquiv.ofLinearMap (?_ : Kgr m →ₗ[k] LinearMap.ker (mulXLastDeg A m))
          (?_ : LinearMap.ker (mulXLastDeg A m) →ₗ[k] Kgr m) ?_ ?_
      · -- forward
        refine
          LinearMap.codRestrict (LinearMap.ker (mulXLastDeg A m))
            ({  toFun := fun y => ⟨ι ((Kgr m).subtype y), y.property⟩
                map_add' := fun a b => by
                  apply Subtype.ext; rfl
                map_smul' := fun c a => by
                  apply Subtype.ext; rfl } :
              Kgr m →ₗ[k] A.Mgr m) ?_
        intro y
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change
          (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) •
              (ι ((Kgr m).subtype y) : A.M) =
            0
        have hx2 : lXS (ι ((Kgr m).subtype y) : A.M) = 0 :=
          LinearMap.mem_ker.mp ((Kgr m).subtype y).property
        rwa [hlXS] at hx2
      · -- backward
        refine
          { toFun := fun z => ⟨⟨((z : A.Mgr m) : A.M), ?_⟩, ?_⟩
            map_add' := fun a b => by
              apply Subtype.ext; apply Subtype.ext; rfl
            map_smul' := fun c a => by
              apply Subtype.ext; apply Subtype.ext; rfl }
        · -- ((z:A.Mgr m):A.M) ∈ K
          rw [hK, LinearMap.mem_ker, hlXS]
          exact congrArg (Subtype.val) (LinearMap.mem_ker.mp z.property)
        · -- ∈ Kgr m
          change ι _ ∈ A.Mgr m
          exact (z : A.Mgr m).property
      · -- right inverse
        apply LinearMap.ext; intro z
        apply Subtype.ext; apply Subtype.ext; rfl
      · -- left inverse
        apply LinearMap.ext; intro y
        apply Subtype.ext; apply Subtype.ext; rfl
    rw [hfr]

end Stacks.HilbertFunction.PolynomialQuotient


end Worker3EulerSource28

section Worker3EulerSource29

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.BoundaryParity, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Parity of Hilbert functions of modules killed by sums of two squares

Let `k` be a field in which `-1` is not a square and let `A` be an admissible graded module
over `S = k[X_0, …, X_{d-1}]`. Fix indices `w` and `u i, v i` for `i < r`. Suppose that
`X_w` acts as `0` on `A`, that `X_{u i}^2 + X_{v i}^2` acts as `0` for every `i`, and that every
variable other than `w, u i, v i` acts as `0`. Then `dim_k A_n` is even for all large `n`.

The proof is by induction on the set of pairs `(u i, v i)` which may act nontrivially. For one
such pair `(u, v)` put `T = ker(v^j)` for `j` large (an ascending chain of graded submodules
of a Noetherian module). On `N = A/T` multiplication by `v` is injective, and on
`W = vN + uN` the rule `J (v a + u b) = u a - v b` is a well defined degree preserving
`k`-linear map with `J^2 = -1`; hence every `W_n` is even dimensional. The quotients `N/W`,
and the subquotients of `T` cut out by `ker v^m` and by multiplication by `u`, are killed by
both `u` and `v`, so the induction hypothesis applies to them.

We work throughout with *graded families*: families `F n ≤ A_n` of `k`-subspaces stable
under the variables. A pair `P ≤ Q` of graded families stands for the graded subquotient
`Q/P`, and `dim (Q/P)_n ≡ dim Q_n + dim P_n (mod 2)`, so parities add along chains without
forming quotient modules.

## Main definitions

* `AdmissibleGradedModule.IsGradedFamily`: a family of subspaces `F n ≤ A_n` stable under
  multiplication by the variables.
* `AdmissibleGradedModule.SMulMapsTo`: `p • Q_n ⊆ P_{n+e}` for all `n`.
* `AdmissibleGradedModule.vTorsion`: the elements `x ∈ Q_n` with `X_i^j • x ∈ P_{n+j}`.

## Main results

* `even_finrank_of_comp_self_eq_neg`: if `-1` is not a square in `K`, a finite dimensional
  `K`-space carrying an endomorphism `J` with `J ∘ J = -1` has even dimension.
* `AdmissibleGradedModule.eventually_even_finrank_iff_of_pairs`: the inductive statement for
  graded subquotients.
* `AdmissibleGradedModule.eventually_even_finrank_mgr` and
  `AdmissibleGradedModule.eventually_even_hilb`: the evenness lemma.
-/



open Module

namespace Stacks.HilbertFunction.PolynomialQuotient

/-! ### Linear algebra: endomorphisms squaring to `-1` -/

/-- If `-1` is not a square in the field `K`, then a finite dimensional `K`-vector space with an
endomorphism `J` satisfying `J (J x) = -x` is even dimensional: `det(J)^2 = (-1)^dim`. -/
theorem even_finrank_of_comp_self_eq_neg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hK : ¬ IsSquare (-1 : K)) (J : V →ₗ[K] V)
    (hJ : ∀ x, J (J x) = -x) : Even (finrank K V) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h1 : J * J = (-1 : K) • (LinearMap.id : V →ₗ[K] V) := by
    ext x
    rw [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul, hJ]
  have h2 : LinearMap.det (J * J) = -1 := by
    rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, hodd.neg_one_pow]
  exact hK ⟨LinearMap.det J, by rw [← h2, map_mul]⟩

/-- Let `Φ : V → W` be linear with `V` finite dimensional, `T ≤ W` finite dimensional, and
`J : V → V` with `J ∘ J = -1` preserving `Φ⁻¹(T)`. If `-1` is not a square in `K`, then
`dim (T + Φ(V)) ≡ dim T (mod 2)`: indeed `dim (T + Φ V) - dim T = dim V - dim Φ⁻¹(T)`, and
both `V` and `Φ⁻¹(T)` carry `J`. -/
theorem even_finrank_sup_range_add_finrank {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (hK : ¬ IsSquare (-1 : K)) (Φ : V →ₗ[K] W) (T : Submodule K W) [FiniteDimensional K T]
    (J : V →ₗ[K] V) (hJ : ∀ x, J (J x) = -x) (hJT : ∀ x, Φ x ∈ T → Φ (J x) ∈ T) :
    Even (finrank K ↥(T ⊔ LinearMap.range Φ) + finrank K ↥T) := by
  have hJK : ∀ x ∈ T.comap Φ, J x ∈ T.comap Φ := fun x hx => hJT x hx
  have hevV : Even (finrank K V) := even_finrank_of_comp_self_eq_neg hK J hJ
  have hevK : Even (finrank K ↥(T.comap Φ)) := by
    refine even_finrank_of_comp_self_eq_neg hK (J.restrict hJK) fun x => ?_
    apply Subtype.ext
    exact hJ (x : V)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T (LinearMap.range Φ)
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ
  have h3 := LinearMap.finrank_range_add_finrank_ker (Φ ∘ₗ (T.comap Φ).subtype)
  have h4 : LinearMap.range (Φ ∘ₗ (T.comap Φ).subtype) = T ⊓ LinearMap.range Φ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq, inf_comm]
  have hle : LinearMap.ker Φ ≤ T.comap Φ := fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact T.zero_mem
  have h5 : finrank K ↥(LinearMap.ker (Φ ∘ₗ (T.comap Φ).subtype)) =
      finrank K ↥(LinearMap.ker Φ) := by
    rw [LinearMap.ker_comp]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h4, h5] at h3
  rw [Nat.even_iff] at hevV hevK ⊢
  omega

/-- The rotation `(a, b) ↦ (-b, a)` of `V × V`; it squares to `-1`. -/
def prodRotation (K V : Type*) [Ring K] [AddCommGroup V] [Module K V] :
    (V × V) →ₗ[K] (V × V) :=
  LinearMap.prod (-(LinearMap.snd K V V)) (LinearMap.fst K V V)

/-- `prodRotation` sends `(a, b)` to `(-b, a)`. -/
theorem prodRotation_apply {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] (a b : V) :
    prodRotation K V (a, b) = (-b, a) :=
  rfl

/-- `prodRotation` squares to `-1`. -/
theorem prodRotation_prodRotation {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (x : V × V) : prodRotation K V (prodRotation K V x) = -x := by
  obtain ⟨a, b⟩ := x
  rfl

variable {k : Type*} [Field k] {d : ℕ}

namespace AdmissibleGradedModule

/-! ### Graded families -/

section Defs

variable (A : AdmissibleGradedModule k d)

/-- Multiplication by `p : k[X]` on an admissible graded module, as a `k`-linear map. -/
noncomputable def smulK (p : MvPolynomial (Fin d) k) : A.M →ₗ[k] A.M :=
  (LinearMap.lsmul (MvPolynomial (Fin d) k) A.M p).restrictScalars k

/-- A **graded family** of an admissible graded module `A`: subspaces `F n ≤ A_n` with
`X_i • F n ⊆ F (n + 1)` for every variable. It stands for the graded submodule `⊕ F n`. -/
structure IsGradedFamily (F : ℕ → Submodule k A.M) : Prop where
  /-- each member lies in the corresponding graded piece -/
  le_mgr : ∀ n, F n ≤ A.Mgr n
  /-- the variables raise the index by one -/
  smul_mem : ∀ (i : Fin d) (n : ℕ) (x : A.M), x ∈ F n →
    (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ F (n + 1)

/-- `p • Q n ⊆ P (n + e)` for all `n`: for graded families `P ≤ Q`, multiplication by `p`
(homogeneous of degree `e`) acts as zero on the graded subquotient `Q / P`. -/
def SMulMapsTo (P Q : ℕ → Submodule k A.M) (p : MvPolynomial (Fin d) k) (e : ℕ) : Prop :=
  ∀ (n : ℕ) (x : A.M), x ∈ Q n → p • x ∈ P (n + e)

/-- The image of a family under multiplication by the variable `X_i`, shifted by one:
`varImage F i 0 = 0` and `varImage F i (n + 1) = X_i • F n`. -/
noncomputable def varImage (F : ℕ → Submodule k A.M) (i : Fin d) : ℕ → Submodule k A.M
  | 0 => ⊥
  | n + 1 => (F n).map (A.smulK (MvPolynomial.X i))

/-- The family `m ↦ Q m` for `m ≤ N` and `m ↦ P m` for `m > N`. -/
def truncFamily (P Q : ℕ → Submodule k A.M) (N m : ℕ) : Submodule k A.M :=
  if m ≤ N then Q m else P m

/-- The `X_i^j`-torsion of `Q` modulo `P`: the elements `x ∈ Q n` with `X_i^j • x ∈ P (n + j)`.
-/
noncomputable def vTorsion (P Q : ℕ → Submodule k A.M) (i : Fin d) (j n : ℕ) :
    Submodule k A.M :=
  Q n ⊓ (P (n + j)).comap (A.smulK ((MvPolynomial.X i : MvPolynomial (Fin d) k) ^ j))

/-- The pair map `(a, b) ↦ X_v • a + X_u • b` on `Q × Q`. -/
noncomputable def pairMap (Q : Submodule k A.M) (iv iu : Fin d) : (↥Q × ↥Q) →ₗ[k] A.M :=
  ((A.smulK (MvPolynomial.X iv)) ∘ₗ Q.subtype).coprod ((A.smulK (MvPolynomial.X iu)) ∘ₗ Q.subtype)

/-- The `k`-submodule `D`, closed under the variables, viewed as a `k[X]`-submodule. -/
noncomputable def toSubmoduleOfXSMul (D : Submodule k A.M)
    (hD : ∀ (i : Fin d) (x : A.M), x ∈ D → (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ D)
    : Submodule (MvPolynomial (Fin d) k) A.M where
  carrier := D
  add_mem' := D.add_mem
  zero_mem' := D.zero_mem
  smul_mem' c x hx := by
    induction c using MvPolynomial.induction_on generalizing x with
    | C a =>
      change (MvPolynomial.C a : MvPolynomial (Fin d) k) • x ∈ D
      rw [MvPolynomial.C_eq_smul_one, smul_assoc, one_smul]
      exact D.smul_mem a hx
    | add p q hp hq =>
      change (p + q) • x ∈ D
      rw [add_smul]
      exact D.add_mem (hp x hx) (hq x hx)
    | mul_X p i hp =>
      change (p * MvPolynomial.X i) • x ∈ D
      rw [mul_smul]
      exact hp _ (hD i x hx)

end Defs

variable {A : AdmissibleGradedModule k d}

/-- `smulK p` is multiplication by `p`. -/
theorem smulK_apply (p : MvPolynomial (Fin d) k) (x : A.M) : A.smulK p x = p • x :=
  rfl

/-- Membership in `varImage F i (n + 1) = X_i • F n`. -/
theorem mem_varImage_succ {F : ℕ → Submodule k A.M} {i : Fin d} {n : ℕ} {x : A.M} :
    x ∈ A.varImage F i (n + 1) ↔
      ∃ y ∈ F n, (MvPolynomial.X i : MvPolynomial (Fin d) k) • y = x := by
  exact Iff.rfl

/-- Membership in the torsion family `vTorsion P Q i j`. -/
theorem mem_vTorsion {P Q : ℕ → Submodule k A.M} {i : Fin d} {j n : ℕ} {x : A.M} :
    x ∈ A.vTorsion P Q i j n ↔
      x ∈ Q n ∧ (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ j • x ∈ P (n + j) := by
  exact Iff.rfl

/-- Membership in `toSubmoduleOfXSMul D hD` is membership in `D`. -/
theorem mem_toSubmoduleOfXSMul {D : Submodule k A.M}
    {hD : ∀ (i : Fin d) (x : A.M), x ∈ D → (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ D}
    {x : A.M} : x ∈ A.toSubmoduleOfXSMul D hD ↔ x ∈ D :=
  Iff.rfl

/-- `pairMap Q iv iu (a, b) = X_iv • a + X_iu • b`. -/
theorem pairMap_apply (Q : Submodule k A.M) (iv iu : Fin d) (a b : ↥Q) :
    A.pairMap Q iv iu (a, b) =
      (MvPolynomial.X iv : MvPolynomial (Fin d) k) • (a : A.M) +
        (MvPolynomial.X iu : MvPolynomial (Fin d) k) • (b : A.M) :=
  rfl

/-- The range of `pairMap Q iv iu` is `X_iv • Q + X_iu • Q`. -/
theorem range_pairMap (Q : Submodule k A.M) (iv iu : Fin d) :
    LinearMap.range (A.pairMap Q iv iu) =
      Q.map (A.smulK (MvPolynomial.X iv)) ⊔ Q.map (A.smulK (MvPolynomial.X iu)) := by
  rw [pairMap, LinearMap.range_coprod, LinearMap.range_comp, LinearMap.range_comp,
    Submodule.range_subtype]

/-- `SMulMapsTo` passes to a smaller subquotient. -/
theorem SMulMapsTo.mono {P Q P' Q' : ℕ → Submodule k A.M} {p : MvPolynomial (Fin d) k}
    {e : ℕ} (h : A.SMulMapsTo P Q p e) (hP : ∀ n, P n ≤ P' n) (hQ : ∀ n, Q' n ≤ Q n) :
    A.SMulMapsTo P' Q' p e := by
  intro n x hx
  exact hP _ (h n x (hQ n hx))

/-- A power `X_i ^ j` raises the index of a graded family by `j`. -/
theorem IsGradedFamily.pow_smul_mem {F : ℕ → Submodule k A.M} (hF : A.IsGradedFamily F)
    (i : Fin d) (j : ℕ) {n : ℕ} {x : A.M} (hx : x ∈ F n) :
    (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ j • x ∈ F (n + j) := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul]
    exact hx
  | succ j ih =>
    rw [pow_succ', mul_smul]
    exact hF.smul_mem i (n + j) _ ih

/-- The grading itself is a graded family. -/
theorem isGradedFamily_mgr (A : AdmissibleGradedModule k d) : A.IsGradedFamily A.Mgr :=
  ⟨fun _ => le_rfl, A.smul_mem⟩

/-- The zero family is a graded family. -/
theorem isGradedFamily_bot (A : AdmissibleGradedModule k d) :
    A.IsGradedFamily (fun _ => ⊥) where
  le_mgr _ := bot_le
  smul_mem i n x hx := by
    have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
    rw [hx0, smul_zero]
    exact Submodule.zero_mem _

/-- The termwise sum of two graded families is a graded family. -/
theorem IsGradedFamily.sup {F E : ℕ → Submodule k A.M} (hF : A.IsGradedFamily F)
    (hE : A.IsGradedFamily E) : A.IsGradedFamily (fun n => F n ⊔ E n) where
  le_mgr n := sup_le (hF.le_mgr n) (hE.le_mgr n)
  smul_mem i n x hx := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add]
    exact Submodule.add_mem_sup (hF.smul_mem i n y hy) (hE.smul_mem i n z hz)

/-- The shifted image `X_i • F` of a graded family is a graded family. -/
theorem isGradedFamily_varImage {F : ℕ → Submodule k A.M} (hF : A.IsGradedFamily F)
    (i : Fin d) : A.IsGradedFamily (A.varImage F i) where
  le_mgr n := by
    intro x hx
    cases n with
    | zero =>
      rw [(Submodule.mem_bot k).mp hx]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨y, hy, rfl⟩ := mem_varImage_succ.mp hx
      exact A.smul_mem i n y (hF.le_mgr n hy)
  smul_mem j n x hx := by
    cases n with
    | zero =>
      rw [(Submodule.mem_bot k).mp hx, smul_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨y, hy, rfl⟩ := mem_varImage_succ.mp hx
      exact mem_varImage_succ.mpr ⟨_, hF.smul_mem j n y hy, smul_comm _ _ _⟩

/-- For a graded family `F`, `X_i • F (n - 1) ≤ F n`. -/
theorem IsGradedFamily.varImage_le {F : ℕ → Submodule k A.M} (hF : A.IsGradedFamily F)
    (i : Fin d) (n : ℕ) : A.varImage F i n ≤ F n := by
  intro x hx
  cases n with
  | zero =>
    rw [(Submodule.mem_bot k).mp hx]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y, hy, rfl⟩ := mem_varImage_succ.mp hx
    exact hF.smul_mem i n y hy

/-! ### Homogeneity and the Noetherian property -/

/-- If `F m ≤ A_m` for all `m`, an element of `A_n` lying in `⨆ m, F m` lies in `F n`. -/
theorem mem_of_mem_iSup_of_mem_mgr {F : ℕ → Submodule k A.M} (hF : ∀ n, F n ≤ A.Mgr n)
    {n : ℕ} {x : A.M} (hx : x ∈ ⨆ m, F m) (hxn : x ∈ A.Mgr n) : x ∈ F n := by
  rw [iSup_split_single F n, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hle : (⨆ (m) (_ : m ≠ n), F m) ≤ ⨆ (m) (_ : m ≠ n), A.Mgr m :=
    iSup₂_mono fun m _ => hF m
  have hz' : z ∈ ⨆ (m) (_ : m ≠ n), A.Mgr m := hle hz
  have hzn : z ∈ A.Mgr n := by
    have hzeq : z = (y + z) - y := by abel
    rw [hzeq]
    exact Submodule.sub_mem _ hxn (hF n hy)
  have hz0 : z = 0 := (Submodule.disjoint_def.mp (iSupIndep_def.mp A.iSupIndep n)) z hzn hz'
  rw [hz0, add_zero]
  exact hy

/-- The span `⨆ n, F n` of a graded family is closed under the variables. -/
theorem IsGradedFamily.iSup_X_smul_mem {F : ℕ → Submodule k A.M} (hF : A.IsGradedFamily F)
    (i : Fin d) (x : A.M) (hx : x ∈ ⨆ n, F n) :
    (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ ⨆ n, F n := by
  refine Submodule.iSup_induction F
    (motive := fun y => (MvPolynomial.X i : MvPolynomial (Fin d) k) • y ∈ ⨆ n, F n) hx ?_ ?_ ?_
  · intro n y hy
    exact Submodule.mem_iSup_of_mem (n + 1) (hF.smul_mem i n y hy)
  · change (MvPolynomial.X i : MvPolynomial (Fin d) k) • (0 : A.M) ∈ ⨆ n, F n
    rw [smul_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    show (MvPolynomial.X i : MvPolynomial (Fin d) k) • (y + z) ∈ ⨆ n, F n
    rw [smul_add]
    exact Submodule.add_mem _ hy hz

/-- An increasing sequence `F 0 ≤ F 1 ≤ …` of graded families is eventually constant: the
spans `⨆ n, F j n` form an ascending chain of submodules of the Noetherian module `A`. -/
theorem exists_stable_of_monotone (F : ℕ → ℕ → Submodule k A.M)
    (hF : ∀ j, A.IsGradedFamily (F j)) (hmono : ∀ j n, F j n ≤ F (j + 1) n) :
    ∃ J, ∀ j, J ≤ j → ∀ n, F j n ≤ F J n := by
  have : Module.Finite (MvPolynomial (Fin d) k) A.M := A.fg
  have : IsNoetherian (MvPolynomial (Fin d) k) A.M :=
    isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial (Fin d) k) A.M
  have hc : Monotone fun j => A.toSubmoduleOfXSMul (⨆ n, F j n) (hF j).iSup_X_smul_mem := by
    refine monotone_nat_of_le_succ fun j => ?_
    intro x hx
    exact (iSup_mono (hmono j) : (⨆ n, F j n) ≤ ⨆ n, F (j + 1) n) hx
  obtain ⟨J, hJ⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin d) k)
    (M := A.M)).mpr inferInstance ⟨_, hc⟩
  refine ⟨J, fun j hj n x hx => ?_⟩
  have h1 : x ∈ A.toSubmoduleOfXSMul (⨆ n, F j n) (hF j).iSup_X_smul_mem :=
    Submodule.mem_iSup_of_mem n hx
  have h2 : A.toSubmoduleOfXSMul (⨆ n, F J n) (hF J).iSup_X_smul_mem =
      A.toSubmoduleOfXSMul (⨆ n, F j n) (hF j).iSup_X_smul_mem :=
    hJ j hj
  rw [← h2] at h1
  exact mem_of_mem_iSup_of_mem_mgr (hF J).le_mgr h1 ((hF j).le_mgr n hx)

/-- **Base case.** If every variable maps the graded family `Q` into `P ≤ Q`, then `P n = Q n`
for all large `n` (a finitely generated module killed by the irrelevant ideal is
concentrated in finitely many degrees). -/
theorem eventually_eq_of_forall_X {P Q : ℕ → Submodule k A.M} (hP : A.IsGradedFamily P)
    (hQ : A.IsGradedFamily Q) (hPQ : ∀ n, P n ≤ Q n)
    (hX : ∀ i : Fin d, A.SMulMapsTo P Q (MvPolynomial.X i) 1) :
    ∀ᶠ n in Filter.atTop, P n = Q n := by
  have hF : ∀ N, A.IsGradedFamily (A.truncFamily P Q N) := by
    intro N
    refine ⟨fun m => ?_, fun i m x hx => ?_⟩
    · change (if m ≤ N then Q m else P m) ≤ A.Mgr m
      split_ifs
      · exact hQ.le_mgr m
      · exact hP.le_mgr m
    · change (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈
        (if m + 1 ≤ N then Q (m + 1) else P (m + 1))
      have hx' : x ∈ (if m ≤ N then Q m else P m) := hx
      have hPm : (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ P (m + 1) := by
        split_ifs at hx'
        · exact hX i m x hx'
        · exact hP.smul_mem i m x hx'
      split_ifs
      · exact hPQ _ hPm
      · exact hPm
  have hmono : ∀ N m, A.truncFamily P Q N m ≤ A.truncFamily P Q (N + 1) m := by
    intro N m
    change (if m ≤ N then Q m else P m) ≤ (if m ≤ N + 1 then Q m else P m)
    by_cases h1 : m ≤ N
    · simp only [if_pos h1, if_pos (show m ≤ N + 1 by omega), le_refl]
    · by_cases h2 : m ≤ N + 1
      · simp only [if_neg h1, if_pos h2]
        exact hPQ m
      · simp only [if_neg h1, if_neg h2, le_refl]
  obtain ⟨J, hJ⟩ := exists_stable_of_monotone (A.truncFamily P Q) hF hmono
  rw [Filter.eventually_atTop]
  refine ⟨J + 1, fun n hn => le_antisymm (hPQ n) ?_⟩
  have h1 : A.truncFamily P Q n n ≤ A.truncFamily P Q J n := hJ n (by omega) n
  have h2 : A.truncFamily P Q n n = Q n := by
    change (if n ≤ n then Q n else P n) = Q n
    exact if_pos le_rfl
  have h3 : A.truncFamily P Q J n = P n := by
    change (if n ≤ J then Q n else P n) = P n
    exact if_neg (by omega)
  rw [h2, h3] at h1
  exact h1

/-! ### Torsion for a power of a variable -/

/-- The torsion family lies in `Q`. -/
theorem vTorsion_le {P Q : ℕ → Submodule k A.M} {i : Fin d} {j n : ℕ} :
    A.vTorsion P Q i j n ≤ Q n :=
  fun _ hx => (mem_vTorsion.mp hx).1

/-- The torsion family contains `P`. -/
theorem le_vTorsion {P Q : ℕ → Submodule k A.M} (hP : A.IsGradedFamily P)
    (hPQ : ∀ n, P n ≤ Q n) (i : Fin d) (j n : ℕ) : P n ≤ A.vTorsion P Q i j n :=
  fun _ hx => mem_vTorsion.mpr ⟨hPQ n hx, hP.pow_smul_mem i j hx⟩

/-- The `X_i^0`-torsion of `Q` modulo `P` is `P`. -/
theorem vTorsion_zero {P Q : ℕ → Submodule k A.M} (hPQ : ∀ n, P n ≤ Q n) {i : Fin d}
    {n : ℕ} : A.vTorsion P Q i 0 n = P n := by
  apply le_antisymm
  · intro x hx
    have h := (mem_vTorsion.mp hx).2
    rw [pow_zero, one_smul] at h
    exact h
  · intro x hx
    refine mem_vTorsion.mpr ⟨hPQ n hx, ?_⟩
    rw [pow_zero, one_smul]
    exact hx

/-- The torsion family increases with the exponent. -/
theorem vTorsion_mono {P Q : ℕ → Submodule k A.M} (hP : A.IsGradedFamily P) (i : Fin d)
    (j n : ℕ) : A.vTorsion P Q i j n ≤ A.vTorsion P Q i (j + 1) n := by
  intro x hx
  rw [mem_vTorsion] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [pow_succ', mul_smul]
  exact hP.smul_mem i (n + j) _ hx.2

/-- The torsion family is a graded family. -/
theorem isGradedFamily_vTorsion {P Q : ℕ → Submodule k A.M} (hP : A.IsGradedFamily P)
    (hQ : A.IsGradedFamily Q) (i : Fin d) (j : ℕ) :
    A.IsGradedFamily (A.vTorsion P Q i j) where
  le_mgr n := fun x hx => hQ.le_mgr n (mem_vTorsion.mp hx).1
  smul_mem l n x hx := by
    rw [mem_vTorsion] at hx ⊢
    refine ⟨hQ.smul_mem l n x hx.1, ?_⟩
    rw [smul_comm]
    have h := hP.smul_mem l (n + j) _ hx.2
    rw [show n + 1 + j = n + j + 1 by omega]
    exact h

/-- `X_i` maps the `X_i^(j+1)`-torsion into the `X_i^j`-torsion. -/
theorem X_smul_mem_vTorsion {P Q : ℕ → Submodule k A.M} (hQ : A.IsGradedFamily Q)
    {i : Fin d} {j n : ℕ} {x : A.M} (hx : x ∈ A.vTorsion P Q i (j + 1) n) :
    (MvPolynomial.X i : MvPolynomial (Fin d) k) • x ∈ A.vTorsion P Q i j (n + 1) := by
  rw [mem_vTorsion] at hx ⊢
  refine ⟨hQ.smul_mem i n x hx.1, ?_⟩
  rw [← mul_smul, ← pow_succ, show n + 1 + j = n + (j + 1) by omega]
  exact hx.2

/-! ### The rotation step -/

/-- **The rotation step.** Let `T ≤ Q` be graded families and `u = X_iu`, `v = X_iv` such
that `v a + u b ∈ T` implies `u a - v b ∈ T` for `a, b ∈ Q`. Then in every positive degree
the subquotient `(T + vQ + uQ)/T` is even dimensional. -/
theorem even_finrank_sup_varImage_add {Q T : ℕ → Submodule k A.M} (hk : ¬ IsSquare (-1 : k))
    (hQ : A.IsGradedFamily Q) (hT : A.IsGradedFamily T) (iu iv : Fin d)
    (hrot : ∀ (n : ℕ) (a b : A.M), a ∈ Q n → b ∈ Q n →
      (MvPolynomial.X iv : MvPolynomial (Fin d) k) • a +
          (MvPolynomial.X iu : MvPolynomial (Fin d) k) • b ∈ T (n + 1) →
        (MvPolynomial.X iv : MvPolynomial (Fin d) k) • (-b) +
          (MvPolynomial.X iu : MvPolynomial (Fin d) k) • a ∈ T (n + 1))
    (n : ℕ) :
    Even (finrank k ↥(T (n + 1) ⊔ (A.varImage Q iv (n + 1) ⊔ A.varImage Q iu (n + 1))) +
      finrank k ↥(T (n + 1))) := by
  have : FiniteDimensional k ↥(A.Mgr n) := A.finite n
  have : FiniteDimensional k ↥(A.Mgr (n + 1)) := A.finite (n + 1)
  have : FiniteDimensional k ↥(Q n) := Submodule.finiteDimensional_of_le (hQ.le_mgr n)
  have : FiniteDimensional k ↥(T (n + 1)) :=
    Submodule.finiteDimensional_of_le (hT.le_mgr (n + 1))
  have hJT : ∀ x, A.pairMap (Q n) iv iu x ∈ T (n + 1) →
      A.pairMap (Q n) iv iu (prodRotation k ↥(Q n) x) ∈ T (n + 1) := by
    rintro ⟨a, b⟩ h
    rw [pairMap_apply] at h
    rw [prodRotation_apply, pairMap_apply]
    exact hrot n a b a.2 b.2 h
  have key := even_finrank_sup_range_add_finrank hk (A.pairMap (Q n) iv iu) (T (n + 1))
    (prodRotation k ↥(Q n)) prodRotation_prodRotation hJT
  rw [range_pairMap] at key
  exact key

/-! ### The induction -/

section Main

variable (A)

/-- **Inductive form of the evenness lemma.** Let `-1` be a nonsquare in `k`, `u v : Fin r → Fin d`
and `s` a set of pair indices. Let `P ≤ Q` be graded families such that every variable
which is none of `u i, v i` (`i ∈ s`) maps `Q` into `P`, and `X_{u i}^2 + X_{v i}^2` maps `Q`
into `P` for `i ∈ s`. Then `dim P_n ≡ dim Q_n (mod 2)` for all large `n`. -/
theorem eventually_even_finrank_iff_of_pairs (hk : ¬ IsSquare (-1 : k)) {r : ℕ}
    (u v : Fin r → Fin d) (s : Finset (Fin r)) :
    ∀ P Q : ℕ → Submodule k A.M, A.IsGradedFamily P → A.IsGradedFamily Q →
      (∀ n, P n ≤ Q n) →
      (∀ j : Fin d, (∀ i ∈ s, j ≠ u i ∧ j ≠ v i) → A.SMulMapsTo P Q (MvPolynomial.X j) 1) →
      (∀ i ∈ s, A.SMulMapsTo P Q
        ((MvPolynomial.X (u i) : MvPolynomial (Fin d) k) ^ 2 + MvPolynomial.X (v i) ^ 2) 2) →
      ∀ᶠ n in Filter.atTop, (Even (finrank k ↥(P n)) ↔ Even (finrank k ↥(Q n))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro P Q hP hQ hPQ hvar _
    have hX : ∀ j : Fin d, A.SMulMapsTo P Q (MvPolynomial.X j) 1 :=
      fun j => hvar j (fun i hi => absurd hi (Finset.notMem_empty i))
    filter_upwards [eventually_eq_of_forall_X hP hQ hPQ hX] with n hn
    rw [hn]
  | insert a s ha ih =>
    intro P Q hP hQ hPQ hvar hpair
    -- subquotients of `Q / P` killed by both variables of the pair `a`
    have key : ∀ P' Q' : ℕ → Submodule k A.M, A.IsGradedFamily P' → A.IsGradedFamily Q' →
        (∀ n, P' n ≤ Q' n) → (∀ n, P n ≤ P' n) → (∀ n, Q' n ≤ Q n) →
        A.SMulMapsTo P' Q' (MvPolynomial.X (u a)) 1 →
        A.SMulMapsTo P' Q' (MvPolynomial.X (v a)) 1 →
        ∀ᶠ n in Filter.atTop, (Even (finrank k ↥(P' n)) ↔ Even (finrank k ↥(Q' n))) := by
      intro P' Q' hP' hQ' hPQ' hPP' hQ'Q hu hv
      refine ih P' Q' hP' hQ' hPQ' (fun j hj => ?_) (fun i hi => ?_)
      · by_cases hju : j = u a
        · rw [hju]
          exact hu
        · by_cases hjv : j = v a
          · rw [hjv]
            exact hv
          · refine (hvar j (fun i hi => ?_)).mono hPP' hQ'Q
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact ⟨hju, hjv⟩
            · exact hj i hi
      · exact (hpair i (Finset.mem_insert_of_mem hi)).mono hPP' hQ'Q
    have hpa := hpair a (Finset.mem_insert_self a s)
    have hTgr : ∀ j, A.IsGradedFamily (A.vTorsion P Q (v a) j) :=
      fun j => isGradedFamily_vTorsion hP hQ (v a) j
    -- consecutive torsion levels differ by pieces killed by both `u` and `v`
    have hstep : ∀ m, ∀ᶠ n in Filter.atTop,
        (Even (finrank k ↥(A.vTorsion P Q (v a) m n)) ↔
          Even (finrank k ↥(A.vTorsion P Q (v a) (m + 1) n))) := by
      intro m
      have hT0 := hTgr m
      have hT1 := hTgr (m + 1)
      have hmid := hT0.sup (isGradedFamily_varImage hT1 (u a))
      have hvk : ∀ n x, x ∈ A.vTorsion P Q (v a) (m + 1) n →
          (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • x ∈
            A.vTorsion P Q (v a) m (n + 1) :=
        fun n x hx => X_smul_mem_vTorsion hQ hx
      have hu2 : ∀ n x, x ∈ A.vTorsion P Q (v a) (m + 1) n →
          (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) •
              (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • x ∈
            A.vTorsion P Q (v a) m (n + 2) := by
        intro n x hx
        have e1 := le_vTorsion hP hPQ (v a) m (n + 2) (hpa n x (mem_vTorsion.mp hx).1)
        have e2 := hT0.smul_mem (v a) (n + 1) _ (hvk n x hx)
        have e : (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) •
              (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • x =
            ((MvPolynomial.X (u a) : MvPolynomial (Fin d) k) ^ 2 +
                MvPolynomial.X (v a) ^ 2) • x -
              (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) •
                (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • x := by
          module
        rw [e]
        exact Submodule.sub_mem _ e1 e2
      have hU1 : A.SMulMapsTo (A.vTorsion P Q (v a) m)
          (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
          (MvPolynomial.X (u a)) 1 := by
        intro n x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        rw [smul_add]
        refine Submodule.add_mem _ (hT0.smul_mem (u a) n y hy) ?_
        cases n with
        | zero =>
          rw [(Submodule.mem_bot k).mp hz, smul_zero]
          exact Submodule.zero_mem _
        | succ n =>
          obtain ⟨z', hz', rfl⟩ := mem_varImage_succ.mp hz
          exact hu2 n z' hz'
      have hV1 : A.SMulMapsTo (A.vTorsion P Q (v a) m)
          (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
          (MvPolynomial.X (v a)) 1 := by
        intro n x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        rw [smul_add]
        refine Submodule.add_mem _ (hT0.smul_mem (v a) n y hy) ?_
        cases n with
        | zero =>
          rw [(Submodule.mem_bot k).mp hz, smul_zero]
          exact Submodule.zero_mem _
        | succ n =>
          obtain ⟨z', hz', rfl⟩ := mem_varImage_succ.mp hz
          rw [smul_comm]
          exact hT0.smul_mem (u a) (n + 1) _ (hvk n z' hz')
      have hU2 : A.SMulMapsTo
          (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
          (A.vTorsion P Q (v a) (m + 1)) (MvPolynomial.X (u a)) 1 := by
        intro n x hx
        exact Submodule.mem_sup_right (mem_varImage_succ.mpr ⟨x, hx, rfl⟩)
      have hV2 : A.SMulMapsTo
          (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
          (A.vTorsion P Q (v a) (m + 1)) (MvPolynomial.X (v a)) 1 := by
        intro n x hx
        exact Submodule.mem_sup_left (hvk n x hx)
      have h1 := key (A.vTorsion P Q (v a) m)
        (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
        hT0 hmid (fun n => le_sup_left) (fun n => le_vTorsion hP hPQ (v a) m n)
        (fun n => sup_le vTorsion_le (le_trans (hT1.varImage_le (u a) n) vTorsion_le)) hU1 hV1
      have h2 := key
        (fun n => A.vTorsion P Q (v a) m n ⊔ A.varImage (A.vTorsion P Q (v a) (m + 1)) (u a) n)
        (A.vTorsion P Q (v a) (m + 1)) hmid hT1
        (fun n => sup_le (vTorsion_mono hP (v a) m n) (hT1.varImage_le (u a) n))
        (fun n => le_trans (le_vTorsion hP hPQ (v a) m n) le_sup_left)
        (fun n => vTorsion_le) hU2 hV2
      filter_upwards [h1, h2] with n h1n h2n
      exact h1n.trans h2n
    have hchain : ∀ m, ∀ᶠ n in Filter.atTop,
        (Even (finrank k ↥(P n)) ↔ Even (finrank k ↥(A.vTorsion P Q (v a) m n))) := by
      intro m
      induction m with
      | zero =>
        refine Filter.Eventually.of_forall fun n => ?_
        rw [vTorsion_zero hPQ]
      | succ m ihm =>
        filter_upwards [ihm, hstep m] with n h1 h2
        exact h1.trans h2
    -- the torsion stabilizes
    obtain ⟨J, hJ⟩ := exists_stable_of_monotone (A.vTorsion P Q (v a)) hTgr
      (fun j n => vTorsion_mono hP (v a) j n)
    have hTJ := hTgr J
    -- the rotation `J (v x + u y) = u x - v y` is well defined modulo the stable torsion
    have hrot : ∀ (n : ℕ) (x y : A.M), x ∈ Q n → y ∈ Q n →
        (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • x +
            (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • y ∈
          A.vTorsion P Q (v a) J (n + 1) →
        (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • (-y) +
            (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • x ∈
          A.vTorsion P Q (v a) J (n + 1) := by
      intro n x y hx hy hxy
      refine hJ (J + 1) (Nat.le_succ J) (n + 1) ?_
      rw [mem_vTorsion] at hxy ⊢
      refine ⟨?_, ?_⟩
      · refine Submodule.add_mem _ ?_ (hQ.smul_mem _ _ _ hx)
        rw [smul_neg]
        exact Submodule.neg_mem _ (hQ.smul_mem _ _ _ hy)
      · have e : (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) ^ (J + 1) •
              ((MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • (-y) +
                (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • x) =
            (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) •
                ((MvPolynomial.X (v a) : MvPolynomial (Fin d) k) ^ J •
                  ((MvPolynomial.X (v a) : MvPolynomial (Fin d) k) • x +
                    (MvPolynomial.X (u a) : MvPolynomial (Fin d) k) • y)) -
              (MvPolynomial.X (v a) : MvPolynomial (Fin d) k) ^ J •
                (((MvPolynomial.X (u a) : MvPolynomial (Fin d) k) ^ 2 +
                  MvPolynomial.X (v a) ^ 2) • y) := by
          module
        rw [e]
        refine Submodule.sub_mem _ ?_ ?_
        · exact hP.smul_mem (u a) _ _ hxy.2
        · rw [show n + 1 + (J + 1) = n + 2 + J by omega]
          exact hP.pow_smul_mem (v a) J (hpa n y hy)
    -- `W = T + v Q + u Q`
    have hW := hTJ.sup ((isGradedFamily_varImage hQ (v a)).sup (isGradedFamily_varImage hQ (u a)))
    have hTW : ∀ᶠ n in Filter.atTop, (Even (finrank k ↥(A.vTorsion P Q (v a) J n)) ↔
        Even (finrank k ↥(A.vTorsion P Q (v a) J n ⊔
          (A.varImage Q (v a) n ⊔ A.varImage Q (u a) n)))) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := even_finrank_sup_varImage_add hk hQ hTJ (u a) (v a) hrot m
      exact (Nat.even_add.mp h).symm
    have hWU : A.SMulMapsTo
        (fun n => A.vTorsion P Q (v a) J n ⊔ (A.varImage Q (v a) n ⊔ A.varImage Q (u a) n))
        Q (MvPolynomial.X (u a)) 1 := by
      intro n x hx
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (mem_varImage_succ.mpr ⟨x, hx, rfl⟩))
    have hWV : A.SMulMapsTo
        (fun n => A.vTorsion P Q (v a) J n ⊔ (A.varImage Q (v a) n ⊔ A.varImage Q (u a) n))
        Q (MvPolynomial.X (v a)) 1 := by
      intro n x hx
      exact Submodule.mem_sup_right (Submodule.mem_sup_left
        (mem_varImage_succ.mpr ⟨x, hx, rfl⟩))
    have hWQ := key
      (fun n => A.vTorsion P Q (v a) J n ⊔ (A.varImage Q (v a) n ⊔ A.varImage Q (u a) n)) Q
      hW hQ
      (fun n => sup_le vTorsion_le (sup_le (hQ.varImage_le (v a) n) (hQ.varImage_le (u a) n)))
      (fun n => le_trans (le_vTorsion hP hPQ (v a) J n) le_sup_left)
      (fun n => le_rfl) hWU hWV
    filter_upwards [hchain J, hTW, hWQ] with n h1 h2 h3
    exact h1.trans (h2.trans h3)

/-- **The evenness lemma.** Let `-1` be a nonsquare in `k` (e.g. `k = ℚ`) and `A` an admissible
graded module over `k[X_0, …, X_{d-1}]`. Let `w : Fin d` and `u v : Fin r → Fin d`. If `X_w`
acts as `0`, every `X_{u i}^2 + X_{v i}^2` acts as `0`, and every variable other than
`w, u i, v i` acts as `0`, then `dim_k A_n` is even for all large `n`. -/
theorem eventually_even_finrank_mgr (hk : ¬ IsSquare (-1 : k)) {r : ℕ} (u v : Fin r → Fin d)
    (w : Fin d) (hw : ∀ x : A.M, (MvPolynomial.X w : MvPolynomial (Fin d) k) • x = 0)
    (huv : ∀ (i : Fin r) (x : A.M),
      ((MvPolynomial.X (u i) : MvPolynomial (Fin d) k) ^ 2 + MvPolynomial.X (v i) ^ 2) • x = 0)
    (hother : ∀ j : Fin d, j ≠ w → (∀ i, j ≠ u i ∧ j ≠ v i) →
      ∀ x : A.M, (MvPolynomial.X j : MvPolynomial (Fin d) k) • x = 0) :
    ∀ᶠ n in Filter.atTop, Even (finrank k ↥(A.Mgr n)) := by
  have hzero : ∀ (p : MvPolynomial (Fin d) k) (e : ℕ), (∀ x : A.M, p • x = 0) →
      A.SMulMapsTo (fun _ => ⊥) A.Mgr p e := by
    intro p e hp n x _
    rw [hp x]
    exact Submodule.zero_mem _
  have h := eventually_even_finrank_iff_of_pairs A hk u v Finset.univ (fun _ => ⊥) A.Mgr
    A.isGradedFamily_bot A.isGradedFamily_mgr (fun n => bot_le)
    (fun j hj => by
      by_cases hjw : j = w
      · rw [hjw]
        exact hzero _ 1 hw
      · exact hzero _ 1 (hother j hjw fun i => hj i (Finset.mem_univ i)))
    (fun i _ => hzero _ 2 (huv i))
  filter_upwards [h] with n hn
  have hb : Even (finrank k ↥(⊥ : Submodule k A.M)) := by
    rw [finrank_bot]
    exact Even.zero
  exact hn.mp hb

/-- **The evenness lemma**, for the Hilbert function `A.hilb`. -/
theorem eventually_even_hilb (hk : ¬ IsSquare (-1 : k)) {r : ℕ} (u v : Fin r → Fin d)
    (w : Fin d) (hw : ∀ x : A.M, (MvPolynomial.X w : MvPolynomial (Fin d) k) • x = 0)
    (huv : ∀ (i : Fin r) (x : A.M),
      ((MvPolynomial.X (u i) : MvPolynomial (Fin d) k) ^ 2 + MvPolynomial.X (v i) ^ 2) • x = 0)
    (hother : ∀ j : Fin d, j ≠ w → (∀ i, j ≠ u i ∧ j ≠ v i) →
      ∀ x : A.M, (MvPolynomial.X j : MvPolynomial (Fin d) k) • x = 0) :
    ∀ᶠ n in Filter.atTop, Even (A.hilb n) := by
  filter_upwards [eventually_even_finrank_mgr A hk u v w hw huv hother] with n hn
  exact (Int.even_coe_nat _).mpr hn

end Main

end AdmissibleGradedModule

end Stacks.HilbertFunction.PolynomialQuotient


end Worker3EulerSource29

section Worker3EulerSource30

/- Adapted from StacksFrontier.Examples.Algebra.RankOneSumNotLocallyFree.EulerCharMod2.Rees, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Generated filtrations and their Rees modules

Let `k` be a field, `B` a commutative `k`-algebra and `b_0, …, b_{d-1} ∈ B`. For a `B`-module `X`
and a set `s ⊆ X` we consider the filtration of `X` by the `k`-subspaces

  `F_0 = span_k s`,  `F_{n+1} = ∑_j b_j F_n`.

When `s` is finite every `F_n` is finite dimensional. When some `b_w = 1`, the `b_j` generate `B`
as a `k`-algebra and `s` generates `X` as a `B`-module, the filtration is increasing and
exhaustive.

The *Rees module* of the filtration is `⊕_n F_n T^n ⊆ X[T]`, a module over the polynomial ring
`S = k[X_0, …, X_{d-1}]` in which `X_j` acts as `b_j T`. It is generated by the finitely many
elements `x T^0` (`x ∈ s`), and the degree `n` piece is a copy of `F_n`. Hence it is an
admissible graded `S`-module, whose Hilbert function is `n ↦ dim_k F_n`. Families `G_n ≤ F_n`
stable under the `b_j` give graded families of the Rees module.

## Main definitions

* `Stacks.Examples.CircleTorus.genFiltration`: the filtration `F_n` generated by `s`.
* `Stacks.Examples.CircleTorus.ReesAmb`: the polynomial module `X[T]` as an `S`-module.
* `Stacks.Examples.CircleTorus.reesAdmissible`: the Rees module, an admissible graded module.
* `Stacks.Examples.CircleTorus.reesFamily`: the graded family of the Rees module attached to a
  family `G_n ≤ F_n`.

## Main results

* `Stacks.Examples.CircleTorus.exists_mem_genFiltration`: the filtration is exhaustive.
* `Stacks.Examples.CircleTorus.map_genFiltration`: the image of the filtration generated by `s`
  under a `B`-linear map `g` is the filtration generated by `g '' s`.
* `Stacks.Examples.CircleTorus.finrank_reesGrading`: the Hilbert function of the Rees module.
* `Stacks.Examples.CircleTorus.isGradedFamily_reesFamily`,
  `Stacks.Examples.CircleTorus.smulMapsTo_reesFamily_X`,
  `Stacks.Examples.CircleTorus.smulMapsTo_reesFamily_sq`: transport of families.
-/



open Module

namespace Stacks.Examples.CircleTorus

open Stacks.HilbertFunction.PolynomialQuotient

universe u

section Filtration

variable (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B]
  {X : Type u} [AddCommGroup X] [Module B X] [Module k X] [IsScalarTower k B X]
  {d : ℕ} (b : Fin d → B)

/-- Multiplication by `b j`, as a `k`-linear endomorphism. -/
noncomputable def smulK (j : Fin d) : X →ₗ[k] X :=
  (LinearMap.lsmul B X (b j)).restrictScalars k

theorem smulK_apply (j : Fin d) (x : X) : smulK k b j x = b j • x :=
  rfl

/-- The filtration generated by `s`: `F_0 = span_k s` and `F_{n+1} = ∑_j b_j F_n`. -/
noncomputable def genFiltration (s : Set X) : ℕ → Submodule k X
  | 0 => Submodule.span k s
  | n + 1 => ⨆ j : Fin d, (genFiltration s n).map (smulK k b j)

theorem genFiltration_zero (s : Set X) : genFiltration k b s 0 = Submodule.span k s :=
  rfl

theorem genFiltration_succ (s : Set X) (n : ℕ) :
    genFiltration k b s (n + 1) = ⨆ j : Fin d, (genFiltration k b s n).map (smulK k b j) :=
  rfl

variable {k b}

theorem smul_mem_genFiltration {s : Set X} (j : Fin d) {n : ℕ} {x : X}
    (hx : x ∈ genFiltration k b s n) : b j • x ∈ genFiltration k b s (n + 1) := by
  rw [genFiltration_succ]
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem (f := smulK k b j) hx)

theorem genFiltration_le_succ {w : Fin d} (hw : b w = 1) (s : Set X) (n : ℕ) :
    genFiltration k b s n ≤ genFiltration k b s (n + 1) := fun x hx => by
  have h := smul_mem_genFiltration (k := k) (b := b) w hx
  rwa [hw, one_smul] at h

theorem genFiltration_mono {w : Fin d} (hw : b w = 1) (s : Set X) :
    Monotone (genFiltration k b s) :=
  monotone_nat_of_le_succ (genFiltration_le_succ hw s)

theorem genFiltration_mono_set {s t : Set X} (h : s ⊆ t) :
    ∀ n, genFiltration k b s n ≤ genFiltration k b t n
  | 0 => by
    rw [genFiltration_zero, genFiltration_zero]
    exact Submodule.span_mono h
  | n + 1 => by
    rw [genFiltration_succ, genFiltration_succ]
    exact iSup_mono fun j => Submodule.map_mono (genFiltration_mono_set h n)

theorem finiteDimensional_genFiltration {s : Set X} (hs : s.Finite) :
    ∀ n, FiniteDimensional k (genFiltration k b s n)
  | 0 => by
    rw [genFiltration_zero]
    exact Module.Finite.span_of_finite k hs
  | n + 1 => by
    have := finiteDimensional_genFiltration hs n
    rw [genFiltration_succ]
    infer_instance

/-- The image of the filtration generated by `s` under a `B`-linear map `g` is the filtration
generated by `g '' s`. -/
theorem map_genFiltration {Y : Type u} [AddCommGroup Y] [Module B Y] [Module k Y]
    [IsScalarTower k B Y] (g : X →ₗ[B] Y) (s : Set X) :
    ∀ n, (genFiltration k b s n).map (g.restrictScalars k) = genFiltration k b (g '' s) n
  | 0 => by
    rw [genFiltration_zero, genFiltration_zero, Submodule.map_span]
    rfl
  | n + 1 => by
    rw [genFiltration_succ, genFiltration_succ, Submodule.map_iSup]
    refine iSup_congr fun j => ?_
    rw [← map_genFiltration g s n, ← Submodule.map_comp, ← Submodule.map_comp]
    have hcomm : (g.restrictScalars k).comp (smulK k b j) =
        (smulK k b j).comp (g.restrictScalars k) :=
      LinearMap.ext fun x => map_smul g (b j) x
    rw [hcomm]

theorem exists_mem_genFiltration_add {w : Fin d} (hw : b w = 1) (s : Set X) {x y : X}
    (hx : ∃ n, x ∈ genFiltration k b s n) (hy : ∃ n, y ∈ genFiltration k b s n) :
    ∃ n, x + y ∈ genFiltration k b s n := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨max n m, Submodule.add_mem _ (genFiltration_mono hw s (le_max_left n m) hn)
    (genFiltration_mono hw s (le_max_right n m) hm)⟩

theorem exists_mem_genFiltration_smul {w : Fin d} (hw : b w = 1)
    (hb : Function.Surjective (MvPolynomial.aeval (R := k) b)) (s : Set X) (c : B) (x : X)
    (hx : ∃ n, x ∈ genFiltration k b s n) : ∃ n, c • x ∈ genFiltration k b s n := by
  obtain ⟨p, rfl⟩ := hb c
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    rw [MvPolynomial.aeval_C, algebraMap_smul]
    exact Submodule.smul_mem _ a hn
  | add p q hp hq =>
    rw [map_add, add_smul]
    exact exists_mem_genFiltration_add hw s (hp x hx) (hq x hx)
  | mul_X p j hp =>
    obtain ⟨n, hn⟩ := hx
    rw [map_mul, MvPolynomial.aeval_X, mul_smul]
    exact hp (b j • x) ⟨n + 1, smul_mem_genFiltration j hn⟩

/-- **The generated filtration is exhaustive** if some `b w = 1`, the `b_j` generate `B` as a
`k`-algebra and `s` generates `X` as a `B`-module. -/
theorem exists_mem_genFiltration {w : Fin d} (hw : b w = 1)
    (hb : Function.Surjective (MvPolynomial.aeval (R := k) b)) {s : Set X}
    (hs : Submodule.span B s = ⊤) (x : X) : ∃ n, x ∈ genFiltration k b s n := by
  let P : Submodule B X :=
    { carrier := {x | ∃ n, x ∈ genFiltration k b s n}
      add_mem' := fun hx hy => exists_mem_genFiltration_add hw s hx hy
      zero_mem' := (⟨0, Submodule.zero_mem _⟩ : ∃ n, (0 : X) ∈ genFiltration k b s n)
      smul_mem' := by
        intro c x hx
        exact exists_mem_genFiltration_smul hw hb s c x hx }
  have hsP : s ⊆ P := fun y hy =>
    (⟨0, Submodule.subset_span hy⟩ : ∃ n, y ∈ genFiltration k b s n)
  have hP : (⊤ : Submodule B X) ≤ P := by
    rw [← hs]
    exact Submodule.span_le.mpr hsP
  exact hP Submodule.mem_top

/-- The supremum of the generated filtration is everything. -/
theorem iSup_genFiltration {w : Fin d} (hw : b w = 1)
    (hb : Function.Surjective (MvPolynomial.aeval (R := k) b)) {s : Set X}
    (hs : Submodule.span B s = ⊤) : ⨆ n, genFiltration k b s n = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨n, hn⟩ := exists_mem_genFiltration hw hb hs x
  exact Submodule.mem_iSup_of_mem n hn

/-- On a finite dimensional module the generated filtration is eventually everything. -/
theorem eventually_genFiltration_eq_top [Module.Finite k X] {w : Fin d} (hw : b w = 1)
    (hb : Function.Surjective (MvPolynomial.aeval (R := k) b)) {s : Set X}
    (hs : Submodule.span B s = ⊤) : ∀ᶠ n in Filter.atTop, genFiltration k b s n = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule k X).FG)
  choose nx hnx using exists_mem_genFiltration (k := k) hw hb hs
  rw [Filter.eventually_atTop]
  refine ⟨t.sup nx, fun n hn => eq_top_iff.mpr ?_⟩
  rw [← ht, Submodule.span_le]
  intro x hx
  exact genFiltration_mono hw s (le_trans (Finset.le_sup hx) hn) (hnx x)

end Filtration

/-! ### The Rees module -/

section Rees

variable (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B]
  (X : Type u) [AddCommGroup X] [Module B X] [Module k X] [IsScalarTower k B X]
  {d : ℕ} (b : Fin d → B)

/-- The `k`-algebra map `k[X_0, …, X_{d-1}] → B[T]`, `X_j ↦ b_j T`. -/
noncomputable def reesHom : MvPolynomial (Fin d) k →ₐ[k] Polynomial B :=
  MvPolynomial.aeval fun j => Polynomial.monomial 1 (b j)

/-- The polynomial module `X[T]`, regarded as a module over `k[X_0, …, X_{d-1}]` through
`X_j ↦ b_j T`. -/
def ReesAmb (_b : Fin d → B) : Type u :=
  PolynomialModule B X

noncomputable instance : AddCommGroup (ReesAmb X b) :=
  inferInstanceAs (AddCommGroup (PolynomialModule B X))

noncomputable instance : Module k (ReesAmb X b) :=
  inferInstanceAs (Module k (PolynomialModule B X))

noncomputable instance : Module (Polynomial B) (ReesAmb X b) :=
  inferInstanceAs (Module (Polynomial B) (PolynomialModule B X))

instance : IsScalarTower k (Polynomial B) (ReesAmb X b) :=
  inferInstanceAs (IsScalarTower k (Polynomial B) (PolynomialModule B X))

noncomputable instance : Module (MvPolynomial (Fin d) k) (ReesAmb X b) :=
  Module.compHom _ (reesHom k b).toRingHom

instance : IsScalarTower k (MvPolynomial (Fin d) k) (ReesAmb X b) where
  smul_assoc c p z := by
    change (reesHom k b (c • p)) • z = c • ((reesHom k b p) • z)
    rw [map_smul, smul_assoc]

variable {X}

/-- The element `x T^n` of `X[T]`. -/
noncomputable def reesSingle (n : ℕ) : X →ₗ[k] ReesAmb X b :=
  (PolynomialModule.coeffLinearEquiv B k).symm.toLinearMap.comp (Finsupp.lsingle n)

/-- The coefficient of `T^n`. -/
noncomputable def reesCoeff (n : ℕ) : ReesAmb X b →ₗ[k] X :=
  (Finsupp.lapply n).comp (PolynomialModule.coeffLinearEquiv B k).toLinearMap

omit [Algebra k B] [IsScalarTower k B X] in
theorem reesSingle_apply (n : ℕ) (x : X) :
    reesSingle k b n x = (PolynomialModule.single B n x : PolynomialModule B X) :=
  rfl

omit [Algebra k B] [IsScalarTower k B X] in
theorem reesCoeff_apply (n : ℕ) (z : ReesAmb X b) :
    reesCoeff k b n z = (z : PolynomialModule B X).coeff n :=
  rfl

omit [Module k X] [IsScalarTower k B X] in
theorem mvPolynomial_smul_reesAmb (p : MvPolynomial (Fin d) k) (z : ReesAmb X b) :
    p • z = reesHom k b p • z :=
  rfl

omit [Algebra k B] [IsScalarTower k B X] in
theorem reesCoeff_reesSingle (n m : ℕ) (x : X) :
    reesCoeff k b n (reesSingle k b m x) = if m = n then x else 0 := by
  rw [reesCoeff_apply, reesSingle_apply, PolynomialModule.coeff_single]
  exact Finsupp.single_apply

omit [IsScalarTower k B X] in
/-- `X_j` acts as `b_j T`. -/
theorem X_smul_reesSingle (j : Fin d) (n : ℕ) (x : X) :
    (MvPolynomial.X j : MvPolynomial (Fin d) k) • reesSingle k b n x =
      reesSingle k b (n + 1) (b j • x) := by
  have h : reesHom k b (MvPolynomial.X j) = Polynomial.monomial 1 (b j) :=
    MvPolynomial.aeval_X _ _
  rw [mvPolynomial_smul_reesAmb, h, reesSingle_apply, reesSingle_apply]
  exact (PolynomialModule.monomial_smul_single 1 (b j) n x).trans (by rw [Nat.add_comm])

variable (s : Set X)

/-- The Rees module of the filtration generated by `s`: the `k[X]`-span of `x T^0`, `x ∈ s`. -/
noncomputable def reesSubmodule : Submodule (MvPolynomial (Fin d) k) (ReesAmb X b) :=
  Submodule.span (MvPolynomial (Fin d) k) (reesSingle k b 0 '' s)

theorem reesSingle_mem : ∀ (n : ℕ) (x : X), x ∈ genFiltration k b s n →
    reesSingle k b n x ∈ reesSubmodule k b s
  | 0, x, hx => by
    have h : Submodule.span k s ≤
        ((reesSubmodule k b s).restrictScalars k).comap (reesSingle k b 0) :=
      Submodule.span_le.mpr fun y hy =>
        (Submodule.subset_span (Set.mem_image_of_mem (reesSingle k b 0) hy) :
          reesSingle k b 0 y ∈
            Submodule.span (MvPolynomial (Fin d) k) (reesSingle k b 0 '' s))
    exact h hx
  | n + 1, x, hx => by
    rw [genFiltration_succ] at hx
    refine Submodule.iSup_induction (fun j => (genFiltration k b s n).map (smulK k b j))
      (motive := fun y => reesSingle k b (n + 1) y ∈ reesSubmodule k b s) hx ?_ ?_ ?_
    · intro j y hy
      obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
      change reesSingle k b (n + 1) (b j • y') ∈ reesSubmodule k b s
      rw [← X_smul_reesSingle]
      exact Submodule.smul_mem _ _ (reesSingle_mem n y' hy')
    · show reesSingle k b (n + 1) 0 ∈ reesSubmodule k b s
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro y y' h h'
      show reesSingle k b (n + 1) (y + y') ∈ reesSubmodule k b s
      rw [map_add]
      exact Submodule.add_mem _ h h'

/-- The inclusion of `F_n` as the degree `n` piece of the Rees module. -/
noncomputable def reesIncl (n : ℕ) : genFiltration k b s n →ₗ[k] reesSubmodule k b s where
  toFun y := ⟨reesSingle k b n (y : X), reesSingle_mem k b s n (y : X) y.2⟩
  map_add' y y' := Subtype.ext (map_add (reesSingle k b n) (y : X) y')
  map_smul' c y := Subtype.ext (map_smul (reesSingle k b n) c (y : X))

theorem coe_reesIncl (n : ℕ) (y : genFiltration k b s n) :
    ((reesIncl k b s n y : reesSubmodule k b s) : ReesAmb X b) = reesSingle k b n (y : X) :=
  rfl

theorem reesIncl_injective (n : ℕ) : Function.Injective (reesIncl k b s n) := by
  intro y y' h
  have h1 : reesCoeff k b n (reesSingle k b n (y : X)) =
      reesCoeff k b n (reesSingle k b n (y' : X)) :=
    congrArg (fun a : reesSubmodule k b s => reesCoeff k b n (a : ReesAmb X b)) h
  rw [reesCoeff_reesSingle, reesCoeff_reesSingle, if_pos rfl, if_pos rfl] at h1
  exact Subtype.ext h1

theorem X_smul_reesIncl (j : Fin d) (n : ℕ) (y : genFiltration k b s n) :
    (MvPolynomial.X j : MvPolynomial (Fin d) k) • reesIncl k b s n y =
      reesIncl k b s (n + 1) ⟨b j • (y : X), smul_mem_genFiltration j y.2⟩ := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_reesIncl, coe_reesIncl]
  exact X_smul_reesSingle k b j n (y : X)

/-- The degree `n` piece of the Rees module. -/
noncomputable def reesGrading (n : ℕ) : Submodule k (reesSubmodule k b s) :=
  LinearMap.range (reesIncl k b s n)

theorem finrank_reesGrading (n : ℕ) :
    finrank k (reesGrading k b s n) = finrank k (genFiltration k b s n) :=
  LinearMap.finrank_range_of_inj (reesIncl_injective k b s n)

theorem reesGrading_iSupIndep : iSupIndep (reesGrading k b s) := by
  classical
  rw [iSupIndep_def]
  intro n
  let K : Submodule k (reesSubmodule k b s) :=
    LinearMap.ker ((reesCoeff k b n).comp ((reesSubmodule k b s).subtype.restrictScalars k))
  have hK : (⨆ (j) (_ : j ≠ n), reesGrading k b s j) ≤ K := by
    refine iSup₂_le fun j hj => ?_
    intro a ha
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ha
    rw [LinearMap.mem_ker]
    change reesCoeff k b n (reesSingle k b j (y : X)) = 0
    rw [reesCoeff_reesSingle, if_neg hj]
  rw [Submodule.disjoint_def]
  intro a ha ha'
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ha
  have h0 := hK ha'
  rw [LinearMap.mem_ker] at h0
  have h1 : reesCoeff k b n (reesSingle k b n (y : X)) = 0 := h0
  rw [reesCoeff_reesSingle, if_pos rfl] at h1
  have hy0 : y = 0 := Subtype.ext h1
  rw [hy0, map_zero]

theorem X_smul_mem_iSup_reesGrading (j : Fin d) {a : reesSubmodule k b s}
    (ha : a ∈ ⨆ n, reesGrading k b s n) :
    (MvPolynomial.X j : MvPolynomial (Fin d) k) • a ∈ ⨆ n, reesGrading k b s n := by
  refine Submodule.iSup_induction (reesGrading k b s)
    (motive := fun a => (MvPolynomial.X j : MvPolynomial (Fin d) k) • a ∈
      ⨆ n, reesGrading k b s n) ha ?_ ?_ ?_
  · intro n a ha
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp ha
    show (MvPolynomial.X j : MvPolynomial (Fin d) k) • reesIncl k b s n y ∈
      ⨆ n, reesGrading k b s n
    rw [X_smul_reesIncl]
    exact Submodule.mem_iSup_of_mem (n + 1) (LinearMap.mem_range_self (reesIncl k b s (n + 1)) _)
  · change (MvPolynomial.X j : MvPolynomial (Fin d) k) • (0 : reesSubmodule k b s) ∈
      ⨆ n, reesGrading k b s n
    rw [smul_zero]
    exact Submodule.zero_mem _
  · intro a a' h h'
    change (MvPolynomial.X j : MvPolynomial (Fin d) k) • (a + a') ∈ ⨆ n, reesGrading k b s n
    rw [smul_add]
    exact Submodule.add_mem _ h h'

theorem smul_mem_iSup_reesGrading (p : MvPolynomial (Fin d) k) (a : reesSubmodule k b s)
    (ha : a ∈ ⨆ n, reesGrading k b s n) : p • a ∈ ⨆ n, reesGrading k b s n := by
  induction p using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [MvPolynomial.C_eq_smul_one, smul_assoc, one_smul]
    exact Submodule.smul_mem _ c ha
  | add p q hp hq =>
    rw [add_smul]
    exact Submodule.add_mem _ (hp _ ha) (hq _ ha)
  | mul_X p j hp =>
    rw [mul_smul]
    exact hp _ (X_smul_mem_iSup_reesGrading k b s j ha)

theorem mem_iSup_reesGrading {z : ReesAmb X b}
    (hz : z ∈ Submodule.span (MvPolynomial (Fin d) k) (reesSingle k b 0 '' s)) :
    (⟨z, hz⟩ : reesSubmodule k b s) ∈ ⨆ n, reesGrading k b s n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem 0
      (LinearMap.mem_range.mpr ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul p x hx ih => exact smul_mem_iSup_reesGrading k b s p _ ih

theorem reesGrading_iSup_eq : iSup (reesGrading k b s) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨z, hz⟩ := a
  exact mem_iSup_reesGrading k b s hz

/-- **The Rees module** of the filtration generated by a finite set `s`, an admissible graded
module over `k[X_0, …, X_{d-1}]`. -/
noncomputable def reesAdmissible (hs : s.Finite) : AdmissibleGradedModule k d where
  M := ↥(reesSubmodule k b s)
  tower := Submodule.isScalarTower _
  Mgr := reesGrading k b s
  iSupIndep := reesGrading_iSupIndep k b s
  iSup_eq := reesGrading_iSup_eq k b s
  finite n := by
    have := finiteDimensional_genFiltration (k := k) (b := b) hs n
    change Module.Finite k (LinearMap.range (reesIncl k b s n))
    infer_instance
  smul_mem i n x hx := by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    change (MvPolynomial.X i : MvPolynomial (Fin d) k) • reesIncl k b s n y ∈
      LinearMap.range (reesIncl k b s (n + 1))
    rw [X_smul_reesIncl]
    exact LinearMap.mem_range_self (reesIncl k b s (n + 1)) _
  fg := Module.Finite.span_of_finite _ (hs.image _)

theorem finrank_reesAdmissible_mgr (hs : s.Finite) (n : ℕ) :
    finrank k ((reesAdmissible k b s hs).Mgr n) = finrank k (genFiltration k b s n) :=
  finrank_reesGrading k b s n

/-! ### Families of subspaces of the filtration -/

/-- The graded family of the Rees module attached to a family `G n ≤ F_n`. -/
noncomputable def reesFamily (G : ℕ → Submodule k X) (n : ℕ) :
    Submodule k (reesSubmodule k b s) :=
  (Submodule.comap (genFiltration k b s n).subtype (G n)).map (reesIncl k b s n)

variable {k b s}

theorem mem_reesFamily {G : ℕ → Submodule k X} {n : ℕ} {a : reesSubmodule k b s} :
    a ∈ reesFamily k b s G n ↔
      ∃ y : genFiltration k b s n, (y : X) ∈ G n ∧ reesIncl k b s n y = a := by
  rw [reesFamily, Submodule.mem_map]
  exact Iff.rfl

theorem reesFamily_le {G G' : ℕ → Submodule k X} (h : ∀ n, G n ≤ G' n) (n : ℕ) :
    reesFamily k b s G n ≤ reesFamily k b s G' n :=
  Submodule.map_mono (Submodule.comap_mono (h n))

theorem le_of_reesFamily_le {G G' : ℕ → Submodule k X} {n : ℕ}
    (hG : G n ≤ genFiltration k b s n) (h : reesFamily k b s G n ≤ reesFamily k b s G' n) :
    G n ≤ G' n := by
  intro x hx
  obtain ⟨y', hy', heq⟩ := mem_reesFamily.mp (h (mem_reesFamily.mpr ⟨⟨x, hG hx⟩, hx, rfl⟩))
  have hy : y' = ⟨x, hG hx⟩ := reesIncl_injective k b s n heq
  rw [hy] at hy'
  exact hy'

theorem finrank_reesFamily {G : ℕ → Submodule k X} {n : ℕ}
    (hG : G n ≤ genFiltration k b s n) :
    finrank k (reesFamily k b s G n) = finrank k (G n) := by
  have e1 := (Submodule.equivMapOfInjective (reesIncl k b s n) (reesIncl_injective k b s n)
    (Submodule.comap (genFiltration k b s n).subtype (G n))).finrank_eq
  have e2 := (Submodule.comapSubtypeEquivOfLe hG).finrank_eq
  rw [reesFamily, ← e1, e2]

theorem isGradedFamily_reesFamily (hs : s.Finite) {G : ℕ → Submodule k X}
    (hG : ∀ (j : Fin d) (n : ℕ) (x : X), x ∈ G n → b j • x ∈ G (n + 1)) :
    (reesAdmissible k b s hs).IsGradedFamily (reesFamily k b s G) where
  le_mgr n := by
    change reesFamily k b s G n ≤ reesGrading k b s n
    rw [reesFamily]
    exact LinearMap.map_le_range
  smul_mem i n a ha := by
    obtain ⟨y, hy, rfl⟩ := mem_reesFamily.mp ha
    exact mem_reesFamily.mpr ⟨⟨b i • (y : X), smul_mem_genFiltration i y.2⟩, hG i n y hy,
      (X_smul_reesIncl k b s i n y).symm⟩

theorem smulMapsTo_reesFamily_X (hs : s.Finite) {P Q : ℕ → Submodule k X} (j : Fin d)
    (hPQ : ∀ (n : ℕ) (x : X), x ∈ Q n → b j • x ∈ P (n + 1)) :
    (reesAdmissible k b s hs).SMulMapsTo (reesFamily k b s P) (reesFamily k b s Q)
      (MvPolynomial.X j) 1 := by
  intro n a ha
  obtain ⟨y, hy, rfl⟩ := mem_reesFamily.mp ha
  exact mem_reesFamily.mpr ⟨⟨b j • (y : X), smul_mem_genFiltration j y.2⟩, hPQ n y hy,
    (X_smul_reesIncl k b s j n y).symm⟩

theorem smulMapsTo_reesFamily_sq (hs : s.Finite) {P Q : ℕ → Submodule k X} (i₁ i₂ : Fin d)
    (hPQ : ∀ (n : ℕ) (x : X), x ∈ Q n → b i₁ • b i₁ • x + b i₂ • b i₂ • x ∈ P (n + 2)) :
    (reesAdmissible k b s hs).SMulMapsTo (reesFamily k b s P) (reesFamily k b s Q)
      ((MvPolynomial.X i₁ : MvPolynomial (Fin d) k) ^ 2 + MvPolynomial.X i₂ ^ 2) 2 := by
  intro n a ha
  obtain ⟨y, hy, rfl⟩ := mem_reesFamily.mp ha
  have m₁ : b i₁ • b i₁ • (y : X) ∈ genFiltration k b s (n + 1 + 1) :=
    smul_mem_genFiltration i₁ (smul_mem_genFiltration i₁ y.2)
  have m₂ : b i₂ • b i₂ • (y : X) ∈ genFiltration k b s (n + 1 + 1) :=
    smul_mem_genFiltration i₂ (smul_mem_genFiltration i₂ y.2)
  let z : genFiltration k b s (n + 1 + 1) :=
    ⟨b i₁ • b i₁ • (y : X) + b i₂ • b i₂ • (y : X), Submodule.add_mem _ m₁ m₂⟩
  have key : ((MvPolynomial.X i₁ : MvPolynomial (Fin d) k) ^ 2 + MvPolynomial.X i₂ ^ 2) •
      reesIncl k b s n y = reesIncl k b s (n + 1 + 1) z := by
    rw [add_smul, pow_two, pow_two, mul_smul, mul_smul, X_smul_reesIncl, X_smul_reesIncl,
      X_smul_reesIncl, X_smul_reesIncl, ← map_add]
    rfl
  exact mem_reesFamily.mpr ⟨z, hPQ n y hy, key.symm⟩

end Rees

end Stacks.Examples.CircleTorus


end Worker3EulerSource30

section Worker3EulerSource31

/- Adapted from StacksFrontier.RingTheory.HilbertFunction.DegreeBound, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# The degree bound for the Hilbert function of `k[X_1, …, X_d]/I`

Admissibility of the cokernel of multiplication by the last variable, the Hilbert–Serre
induction for admissible graded modules, and the main result `hilbertFunction_degree_lt`
(Stacks Lemma 10.58.10, Tag 00K3).
-/


-- needed file-wide: `FinModule.cls_eq_of_linearEquiv`, `FinModule.cls_add_of_ses`,
-- `KPrime0.hom_ext`, `xpow_four_term_class` and `hilbertFun_xpow_step_identity` all rewrite
-- through the `FinModule`/`KPrime0` quotient wrappers and the graded-piece subgroup coercions,
-- which only unfold with defeq transparency relaxed.  See also the note before
-- `section MainPieces`, which depends on this option holding for the whole file.
universe u

namespace Stacks.HilbertFunction.PolynomialQuotient

variable {k : Type*} [Field k] {d : ℕ}

/-- **Homogeneity of the image of a degree-shifting linear map.** For an independent
spanning grading `p` and a degree-raising map `T`, the degree-`(m+1)` piece of the range
of `T` is exactly the image of the degree-`m` piece. -/
theorem image_homogeneous {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ → Submodule R M) (T : M →ₗ[R] M) (hindep : iSupIndep p) (htop : iSup p = ⊤)
    (hshift : ∀ (n : ℕ) (x : M), x ∈ p n → T x ∈ p (n + 1)) (m : ℕ) :
    LinearMap.range T ⊓ p (m + 1) = Submodule.map T (p m) := by
  classical
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_inf] at hz
    obtain ⟨hzr, hzp⟩ := hz
    rw [LinearMap.mem_range] at hzr
    obtain ⟨y, rfl⟩ := hzr
    have hymem : y ∈ ⨆ n, p n := htop ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hymem
    obtain ⟨f, hf⟩ := hymem
    set L := DFinsupp.lsum ℕ (fun n => (p n).subtype) with hL
    have hLeq : ∀ (φ : Π₀ n, p n), L φ = φ.sum (fun n b => (b : M)) := by
      intro φ
      simp only [hL, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]; rfl
    set g : Π₀ n, p n :=
      f.sum
        (fun i fi =>
          DFinsupp.single (i + 1) (⟨T (fi : M), hshift i fi fi.property⟩ : p (i + 1))) with
      hg
    have hLg : L g = T y := by
      rw [hg, map_dfinsuppSum]
      rw [← hf, hLeq, map_dfinsuppSum]
      have hfun :
        (fun a (b : p a) =>
            L (DFinsupp.single (a + 1) (⟨T (b : M), hshift a b b.property⟩ : p (a + 1)))) =
          (fun a (b : p a) => T (b : M)) := by
        funext a b
        rw [hL, DFinsupp.lsum_single]
        rfl
      rw [hfun]
    -- the single concentrated at m+1
    set s : Π₀ n, p n := DFinsupp.single (m + 1) (⟨T y, hzp⟩ : p (m + 1)) with hs
    have hLs : L s = T y := by
      rw [hs, hL, DFinsupp.lsum_single]; rfl
    have hgs : g = s := by
      apply hindep.dfinsupp_lsum_injective
      rw [← hL, hLg, hLs]
    -- read off component m+1
    have hgm : ((g (m + 1) : p (m + 1)) : M) = T y := by
      rw [hgs, hs, DFinsupp.single_apply, dif_pos rfl]
    -- also g (m+1) = T (f m)
    have hcomp : ((g (m + 1) : p (m + 1)) : M) = T (f m : M) := by
      rw [hg, DFinsupp.sum_apply]
      let h₀ : (j : ℕ) → p j → p (m + 1) := fun j fj =>
        (DFinsupp.single (j + 1) (⟨T (fj : M), hshift j fj fj.property⟩ : p (j + 1)) :
            Π₀ n, ↥(p n))
          (m + 1)
      have hpush := map_dfinsuppSum (AddSubmonoidClass.subtype (p (m + 1))) f h₀
      change (AddSubmonoidClass.subtype (p (m + 1))) (f.sum h₀) = T (f m : M)
      rw [hpush]
      rw [show
          (f.sum fun j (fj : p j) => (AddSubmonoidClass.subtype (p (m + 1))) (h₀ j fj)) =
            ∑ j ∈ f.support, (AddSubmonoidClass.subtype (p (m + 1))) (h₀ j (f j))
          from rfl]
      rw [Finset.sum_eq_single m]
      · change ((h₀ m (f m) : p (m + 1)) : M) = T (f m : M)
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_pos rfl]
      · intro j _ hjm
        change ((h₀ j (f j) : p (m + 1)) : M) = 0
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_neg (by omega)]
        simp
      · intro hni
        rw [DFinsupp.mem_support_toFun] at hni
        have hfm0 : f m = 0 := by simpa using hni
        change ((h₀ m (f m) : p (m + 1)) : M) = 0
        simp only [h₀]
        rw [DFinsupp.single_apply, dif_pos rfl]
        rw [hfm0]
        simp
    -- conclude
    have : T y = T (f m : M) := by rw [← hgm, hcomp]
    rw [this]
    exact Submodule.mem_map_of_mem (f m).property
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    exact ⟨LinearMap.mem_range.mpr ⟨x, rfl⟩, hshift m x hx⟩

/-- Component extraction: if `a` is homogeneous of degree `i`, `b` lives in the other
degrees, and `a - b` lies in `⨆ n, Q n` with `Q n ≤ p n` for an independent grading `p`,
then `a ∈ Q i`. -/
theorem homog_component_mem {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : ι → Submodule R M) (Q : ι → Submodule R M) (hQ : ∀ n, Q n ≤ p n) (hindep : iSupIndep p)
    (i : ι) (a b : M) (ha : a ∈ p i) (hb : b ∈ ⨆ (j : ι) (_ : j ≠ i), p j)
    (hab : a - b ∈ ⨆ n, Q n) : a ∈ Q i := by
  classical
  rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hab
  obtain ⟨q, hq⟩ := hab
  -- q i ∈ Q i
  -- a - q i  ∈ p i ⊓ (⨆ j≠i p j) = ⊥
  set L := DFinsupp.lsum ℕ (fun n => (Q n).subtype) with hL
  -- decompose: a - b = ∑ q n
  -- so a - (q i) = b + ∑_{n≠i} q n  ∈ ⨆ j≠i p j
  have hdisj : Disjoint (p i) (⨆ (j : ι) (_ : j ≠ i), p j) := (iSupIndep_def.mp hindep) i
  -- show a - (q i : M) ∈ p i
  have h1 : (a - (q i : M)) ∈ p i := Submodule.sub_mem _ ha (hQ i (q i).property)
  -- show a - (q i : M) ∈ ⨆ j≠i p j
  have h2 : (a - (q i : M)) ∈ ⨆ (j : ι) (_ : j ≠ i), p j := by
    -- a - q i = b + (∑ q n - q i) = b + ∑_{n≠i} q n
    have hsum : (a - b) = L q := hq.symm
    -- a - q i = b + ((a-b) - q i) ... actually a - q i = (a - b) + b - q i
    have hrw : a - (q i : M) = b + ((L q) - (q i : M)) := by
      rw [← hsum]; abel
    rw [hrw]
    apply Submodule.add_mem
    · exact hb
    · -- (∑ q n) - q i = ∑_{n≠i} q n ∈ ⨆ j≠i p j
      have hLsum : L q = ∑ n ∈ q.support, ((q n : M)) := by
        rw [hL, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
        rfl
      rw [hLsum]
      have hmem_erase : (∑ n ∈ q.support.erase i, ((q n : M))) ∈ ⨆ (j : ι) (_ : j ≠ i), p j := by
        apply Submodule.sum_mem
        intro n hn
        have hni : n ≠ i := Finset.ne_of_mem_erase hn
        exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hni (hQ n (q n).property))
      by_cases hi : i ∈ q.support
      · rwa [Finset.sum_erase_eq_sub hi] at hmem_erase
      · have hqi0 : (q i : M) = 0 := by
          have h0 := DFinsupp.notMem_support_iff.mp hi
          rw [h0]; rfl
        rw [hqi0, sub_zero, ← Finset.erase_eq_of_notMem hi]
        exact hmem_erase
  have : (a - (q i : M)) = 0 := (Submodule.disjoint_def.mp hdisj) _ h1 h2
  have : a = (q i : M) := by
    rw [sub_eq_zero] at this; exact this
  rw [this]; exact (q i).property

/-- Images of an independent grading under a linear map are independent, provided the
kernel of the map is homogeneous. -/
theorem iSupIndep_map_of_ker_le {ι R M C : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup C] [Module R C] (φ : M →ₗ[R] C) (p : ι → Submodule R M) (hindep : iSupIndep p)
    (hker : LinearMap.ker φ ≤ ⨆ n, (LinearMap.ker φ ⊓ p n)) :
    iSupIndep (fun n => Submodule.map φ (p n)) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro c hci hcrest
  -- c ∈ map φ (p i)
  rw [Submodule.mem_map] at hci
  obtain ⟨a, ha, hac⟩ := hci
  -- c ∈ ⨆ j≠i, map φ (p j) = map φ (⨆ j≠i p j)
  have hsupeq :
    (⨆ (j : ι) (_ : j ≠ i), Submodule.map φ (p j)) =
      Submodule.map φ (⨆ (j : ι) (_ : j ≠ i), p j) := by
    rw [Submodule.map_iSup]
    apply iSup_congr; intro j; rw [Submodule.map_iSup]
  rw [hsupeq, Submodule.mem_map] at hcrest
  obtain ⟨b, hb, hbc⟩ := hcrest
  -- φ (a - b) = 0
  have hab0 : φ (a - b) = 0 := by rw [map_sub, hac, hbc, sub_self]
  have habker : a - b ∈ LinearMap.ker φ := LinearMap.mem_ker.mpr hab0
  -- apply homog_component_mem with Q n = ker φ ⊓ p n
  have hain : a ∈ LinearMap.ker φ ⊓ p i :=
    homog_component_mem p (fun n => LinearMap.ker φ ⊓ p n) (fun n => inf_le_right) hindep i a b ha
      hb (hker habker)
  have : φ a = 0 := LinearMap.mem_ker.mp hain.left
  rw [← hac, this]

/-- The range of a degree-raising map is homogeneous: contained in the sup of its graded
intersections. -/
theorem range_homogeneous {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ → Submodule R M) (T : M →ₗ[R] M) (hindep : iSupIndep p) (htop : iSup p = ⊤)
    (hshift : ∀ (n : ℕ) (x : M), x ∈ p n → T x ∈ p (n + 1)) :
    LinearMap.range T ≤ ⨆ n, (LinearMap.range T ⊓ p n) := by
  intro z hz
  have hzr : z ∈ Submodule.map T (⨆ n, p n) := by
    rw [htop]
    rw [LinearMap.mem_range] at hz
    obtain ⟨y, rfl⟩ := hz
    exact Submodule.mem_map_of_mem Submodule.mem_top
  rw [Submodule.map_iSup] at hzr
  -- z ∈ ⨆ n, map T (p n)
  have hle : ∀ n, Submodule.map T (p n) ≤ ⨆ m, (LinearMap.range T ⊓ p m) := by
    intro n
    rw [image_homogeneous p T hindep htop hshift n |>.symm]
    exact le_iSup (fun m => LinearMap.range T ⊓ p m) (n + 1)
  exact iSup_le hle hzr

/-- Rank–nullity for the restriction of a linear map to a finite-dimensional submodule `P`:
`dim π(P) + dim (P ∩ ker π) = dim P`. -/
private theorem finrank_map_add_finrank_comap_ker {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (π : M →ₗ[k] N) (P : Submodule k M) [Module.Finite k P] :
    Module.finrank k (P.map π) + Module.finrank k ((LinearMap.ker π).comap P.subtype) =
      Module.finrank k P := by
  have := LinearMap.finrank_range_add_finrank_ker (π.submoduleMap P)
  rwa [LinearMap.range_eq_top.mpr (π.submoduleMap_surjective P), finrank_top,
    LinearMap.ker_submoduleMap] at this

/-- For an admissible graded `S^{(d+1)}`-module `A`, the cokernel `C = M/(X_last·M)` is an
admissible graded `S^{(d)}`-module whose degree-`n` Hilbert value (for `n ≥ 1`) equals
`dim_k (A.Mgr n) - dim_k (range (mulXLastDeg A (n-1)))`, i.e. the dimension of the
cokernel of the degreewise map `mulXLastDeg A (n-1) : A.Mgr (n-1) → A.Mgr n`. In degree
`0` (where there is no incoming map) `C_0 = A.Mgr 0`.

Construction: dual to the kernel — `C = A.M / (X_last · A.M)` is a graded quotient with
`C_n = A.Mgr n / range(mulXLastDeg A (n-1))`; `X_last` annihilates `C`, descend the action
to `S^{(d)}`; quotient of f.g. is f.g.; finite-dim degreewise. -/
theorem exists_cokernel_admissible {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ Cmod : AdmissibleGradedModule k d,
      ∀ n : ℕ,
        1 ≤ n →
          Cmod.hilb n =
            (Module.finrank k (A.Mgr n) : ℤ) -
              (Module.finrank k (LinearMap.range (mulXLastDeg A (n - 1))) : ℤ) := by
  classical
  set ren : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
    MvPolynomial.rename Fin.castSucc with hren
  set lXS : A.M →ₗ[MvPolynomial (Fin (d + 1)) k] A.M :=
    LinearMap.lsmul (MvPolynomial (Fin (d + 1)) k) A.M (MvPolynomial.X (Fin.last d)) with hlXS
  set lX : A.M →ₗ[k] A.M := lXS.restrictScalars k with hlX
  set XM : Submodule (MvPolynomial (Fin (d + 1)) k) A.M := LinearMap.range lXS with hXM
  -- C = A.M / XM
  -- S^(d)-module structure on the quotient via ren
  letI moduleS₀ : Module (MvPolynomial (Fin d) k) (A.M ⧸ XM) :=
    Module.compHom (M := A.M ⧸ XM) ren.toRingHom
  have tower₀ : IsScalarTower k (MvPolynomial (Fin d) k) (A.M ⧸ XM) := by
    refine ⟨fun c r x => ?_⟩
    change (ren (c • r)) • x = c • ((ren r) • x)
    rw [map_smul, smul_assoc]
  -- the k-linear quotient map
  set π : A.M →ₗ[k] (A.M ⧸ XM) := (XM.mkQ).restrictScalars k with hπ
  -- grading
  set Cgr : ℕ → Submodule k (A.M ⧸ XM) := fun n => Submodule.map π (A.Mgr n) with hCgr
  -- lX raises degree
  have hshiftlX : ∀ (n : ℕ) (x : A.M), x ∈ A.Mgr n → lX x ∈ A.Mgr (n + 1) :=
    fun n x hx => A.smul_mem (Fin.last d) n x hx
  -- ker π = XM.restrictScalars k = range lX
  have hkerπ : LinearMap.ker π = LinearMap.range lX := by
    rw [hπ, LinearMap.ker_restrictScalars, Submodule.ker_mkQ, hXM, hlX,
      LinearMap.range_restrictScalars]
  refine
    ⟨{  M := A.M ⧸ XM
        Mgr := Cgr
        iSupIndep := ?_
        iSup_eq := ?_
        finite := ?_
        smul_mem := ?_
        fg := ?_ }, ?_⟩
  · -- iSupIndep
    apply iSupIndep_map_of_ker_le π A.Mgr A.iSupIndep
    rw [hkerπ]
    exact range_homogeneous A.Mgr lX A.iSupIndep A.iSup_eq hshiftlX
  · -- iSup_eq
    rw [hCgr, ← Submodule.map_iSup, A.iSup_eq, Submodule.map_top, hπ,
      LinearMap.range_restrictScalars, Submodule.range_mkQ, Submodule.restrictScalars_top]
  · -- finite
    intro n
    have : Module.Finite k (A.Mgr n) := A.finite n
    exact Module.Finite.map (A.Mgr n) π
  · -- smul_mem
    intro i n x hx
    rw [hCgr] at hx ⊢
    rw [Submodule.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Submodule.mem_map]
    refine
      ⟨(MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) k) • a,
        A.smul_mem (Fin.castSucc i) n a ha, ?_⟩
    -- π (X(castSucc i) • a) = X i • π a
    have hsm :
      (MvPolynomial.X i : MvPolynomial (Fin d) k) • (π a) =
        (ren (MvPolynomial.X i : MvPolynomial (Fin d) k)) • (π a) :=
      rfl
    rw [hsm, hren, MvPolynomial.rename_X]
    change
      π ((MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) k) • a) =
        (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) k) • (π a)
    rw [hπ]
    exact (XM.mkQ.map_smul _ _).symm ▸ rfl
  · -- fg
    -- C is f.g. over S₁ = S^(d+1) (quotient of f.g.)
    have hR1fin : Module.Finite (MvPolynomial (Fin (d + 1)) k) A.M := A.fg
    have hCfin1 : Module.Finite (MvPolynomial (Fin (d + 1)) k) (A.M ⧸ XM) :=
      Module.Finite.of_surjective XM.mkQ (Submodule.mkQ_surjective XM)
    -- X_last annihilates C
    have hXlast0 :
      ∀ c : (A.M ⧸ XM), (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • c = 0 := by
      intro c
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective XM c
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hXM]
      exact ⟨a, rfl⟩
    -- key semilinearity: qmap(s) • c = s • c
    have hsurj : RingHomSurjective (qmap k d).toRingHom := ⟨qmap_surjective k d⟩
    have hkey :
      ∀ (s : MvPolynomial (Fin (d + 1)) k) (c : (A.M ⧸ XM)),
        ((qmap k d s) • c : (A.M ⧸ XM)) = s • c := by
      intro s c
      change (ren (qmap k d s)) • c = s • c
      have hmem := sub_rename_qmap_mem_span_X_last k d s
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨h, hh⟩ := hmem
      have hz : (s - ren (qmap k d s)) • c = 0 := by
        rw [hren] at *
        rw [hh, mul_comm, mul_smul, hXlast0, smul_zero]
      rw [sub_smul, sub_eq_zero] at hz
      exact hz.symm
    -- qmap-semilinear identity map C → C
    let f : (A.M ⧸ XM) →ₛₗ[(qmap k d).toRingHom] (A.M ⧸ XM) :=
      { toFun := id
        map_add' := fun a b => rfl
        map_smul' := fun s x => (hkey s x).symm }
    exact Module.Finite.of_surjective f (fun x => ⟨x, rfl⟩)
  · -- hilb
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change
      (Module.finrank k ((A.Mgr (m + 1)).map π) : ℤ) =
        (Module.finrank k (A.Mgr (m + 1)) : ℤ) -
          (Module.finrank k (LinearMap.range (mulXLastDeg A m)) : ℤ)
    have : Module.Finite k (A.Mgr (m + 1)) := A.finite (m + 1)
    -- the kernel of `π` on `A.Mgr (m+1)` is the range of `mulXLastDeg A m`
    have hkereq : (LinearMap.ker π).comap (A.Mgr (m + 1)).subtype =
        LinearMap.range (mulXLastDeg A m) := by
      apply le_antisymm
      · rintro ⟨x, hx⟩ hxk
        have hxrange : x ∈ LinearMap.range lX := by
          rw [← hkerπ]; exact hxk
        -- x ∈ range lX ⊓ A.Mgr (m+1) = map lX (A.Mgr m)
        have hxinf : x ∈ LinearMap.range lX ⊓ A.Mgr (m + 1) := ⟨hxrange, hx⟩
        rw [image_homogeneous A.Mgr lX A.iSupIndep A.iSup_eq hshiftlX m] at hxinf
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hxinf
        exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
      · rintro _ ⟨⟨y, hy⟩, rfl⟩
        have hmem :
          (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • y ∈ LinearMap.range lX :=
          ⟨y, rfl⟩
        rw [← hkerπ] at hmem
        exact hmem
    have hrn := finrank_map_add_finrank_comap_ker π (A.Mgr (m + 1))
    rw [hkereq] at hrn
    omega

/-- Rank–nullity for multiplication by the last variable: the kernel and cokernel are
admissible graded modules over `d` variables whose Hilbert functions compute the first
difference of the Hilbert function of `A`. -/
theorem exists_kernel_cokernel_firstDifference {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ (Kmod Cmod : AdmissibleGradedModule k d),
      ∀ n : ℕ, 1 ≤ n → A.hilb n - A.hilb (n - 1) = Cmod.hilb n - Kmod.hilb (n - 1) := by
  -- Obtain the kernel and cokernel admissible modules with their dimension formulas.
  obtain ⟨Kmod, hK⟩ := exists_kernel_admissible A
  obtain ⟨Cmod, hC⟩ := exists_cokernel_admissible A
  refine ⟨Kmod, Cmod, fun n hn => ?_⟩
  -- Let `m := n - 1`, so `n = m + 1`. The degreewise map is `μ := mulXLastDeg A m`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Rewrite the kernel/cokernel Hilbert values via `hK`, `hC`.
  rw [hK m, hC (m + 1) (by omega)]
  -- Now the goal is, with `μ := mulXLastDeg A m : A.Mgr m → A.Mgr (m+1)`:
  --   A.hilb (m+1) - A.hilb m
  --     = (finrank (A.Mgr (m+1)) - finrank (range μ)) - finrank (ker μ).
  -- Unfold `A.hilb` and apply rank–nullity `finrank (range μ) + finrank (ker μ) =
  --   finrank (A.Mgr m)` (`LinearMap.finrank_range_add_finrank_ker`, valid since the
  --   pieces are finite-dim over the field k by `A.finite`).
  change
    (Module.finrank k (A.Mgr (m + 1)) : ℤ) - (Module.finrank k (A.Mgr m) : ℤ) =
      ((Module.finrank k (A.Mgr (m + 1)) : ℤ) -
          (Module.finrank k (LinearMap.range (mulXLastDeg A m)) : ℤ)) -
        (Module.finrank k (LinearMap.ker (mulXLastDeg A m)) : ℤ)
  -- The arithmetic reduces to: finrank (A.Mgr m) = finrank (range μ) + finrank (ker μ).
  have hrn :
    Module.finrank k (LinearMap.range (mulXLastDeg A m)) +
        Module.finrank k (LinearMap.ker (mulXLastDeg A m)) =
      Module.finrank k (A.Mgr m) := by
    have := A.finite m
    have := A.finite (m + 1)
    exact LinearMap.finrank_range_add_finrank_ker (mulXLastDeg A m)
  have :
    (Module.finrank k (A.Mgr m) : ℤ) =
      (Module.finrank k (LinearMap.range (mulXLastDeg A m)) : ℤ) +
        (Module.finrank k (LinearMap.ker (mulXLastDeg A m)) : ℤ) := by
    rw [← hrn]; push_cast; ring
  rw [this]; ring

/-- **Hilbert–Serre for admissible graded modules.** The Hilbert function of any
admissible graded `S^{(d)}`-module is a `ℕ`-indexed numerical polynomial. -/
theorem isNumericalPolynomialByNaturalArgs_hilb :
    ∀ (d : ℕ) (A : AdmissibleGradedModule k d), IsNumericalPolynomialByNaturalArgs A.hilb := by
  intro d
  induction d with
  | zero =>
    intro A
    exact
      IsNumericalPolynomialByNaturalArgs.congr (AdmissibleGradedModule.hilb_eventually_eq_zero A)
        (by simpa using (isNumericalPolynomialByNaturalArgs_binomial_sum 0 (fun _ => 0)))
  | succ d ih =>
    intro A
    obtain ⟨Kmod, Cmod, hid⟩ := exists_kernel_cokernel_firstDifference A
    have hK : IsNumericalPolynomialByNaturalArgs Kmod.hilb := ih Kmod
    have hC : IsNumericalPolynomialByNaturalArgs Cmod.hilb := ih Cmod
    have hdiff : IsNumericalPolynomialByNaturalArgs (fun n => Cmod.hilb n - Kmod.hilb (n - 1)) :=
      IsNumericalPolynomialByNaturalArgs.sub hC (IsNumericalPolynomialByNaturalArgs.comp_sub_one hK)
    have hAdiff : IsNumericalPolynomialByNaturalArgs (fun n => A.hilb n - A.hilb (n - 1)) := by
      refine IsNumericalPolynomialByNaturalArgs.congr ?_ hdiff
      rw [Filter.eventually_atTop]
      exact ⟨1, fun n hn => hid n hn⟩
    exact numerical_polynomial_of_difference A.hilb hAdiff

/-- **Specialization to `M = S/I`.** For a homogeneous ideal `I ⊆ S = k[X_1..X_d]`,
the quotient `S/I` with its quotient grading is an admissible graded `S`-module whose
generalized Hilbert function agrees with `hilbertFunction I`. -/
theorem exists_admissible_of_ideal (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    ∃ A : AdmissibleGradedModule k d, ∀ n : ℕ, A.hilb n = (hilbertFunction I n : ℤ) := by
  classical
  -- the k-linear quotient map S → S/I
  set π : MvPolynomial (Fin d) k →ₗ[k] (MvPolynomial (Fin d) k ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).toLinearMap with hπ
  -- kernel of π = I.restrictScalars k
  have hkerπ : LinearMap.ker π = I.restrictScalars k := by
    ext x
    simp only [hπ, LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Submodule.restrictScalars_mem, Ideal.Quotient.eq_zero_iff_mem]
  -- grading on S/I
  set Mgr : ℕ → Submodule k (MvPolynomial (Fin d) k ⧸ I) := fun n =>
    Submodule.map π (gradedPieceS k d n) with hMgr
  -- homogeneity of the grading of S
  have hSint : DirectSum.IsInternal (MvPolynomial.homogeneousSubmodule (Fin d) k) :=
    DirectSum.Decomposition.isInternal _
  have hindepS : iSupIndep (fun n => gradedPieceS k d n) := hSint.submodule_iSupIndep
  have htopS : iSup (fun n => gradedPieceS k d n) = ⊤ := hSint.submodule_iSup_eq_top
  -- homogeneity of the kernel
  have hkerhom : LinearMap.ker π ≤ ⨆ n, (LinearMap.ker π ⊓ gradedPieceS k d n) := by
    rw [hkerπ]
    intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    have hdecomp := DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) x
    rw [← hdecomp]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.mem_iSup_of_mem i
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [Submodule.restrictScalars_mem]
      exact hI_hom i hx
    · exact (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) x i).property
  -- semilinearity: π (s • a) = s • π a
  have hsmul : ∀ (s a : MvPolynomial (Fin d) k), π (s • a) = s • (π a) := by
    intro s a
    simp only [hπ, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, smul_eq_mul]
    rw [map_mul]; rfl
  -- finiteness of each graded piece S_n
  have hSnfin : ∀ n, Module.Finite k (gradedPieceS k d n) := by
    intro n
    rw [gradedPieceS]
    have hle :
      MvPolynomial.homogeneousSubmodule (Fin d) k n ≤
        MvPolynomial.restrictTotalDegree (Fin d) k n := by
      intro p hp
      rw [MvPolynomial.mem_homogeneousSubmodule] at hp
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact hp.totalDegree_le
    have : Module.Finite k (MvPolynomial.restrictTotalDegree (Fin d) k n) := inferInstance
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  refine
    ⟨{  M := MvPolynomial (Fin d) k ⧸ I
        Mgr := Mgr
        iSupIndep := ?_
        iSup_eq := ?_
        finite := ?_
        smul_mem := ?_
        fg := ?_ }, ?_⟩
  · -- iSupIndep
    exact iSupIndep_map_of_ker_le π (gradedPieceS k d) hindepS hkerhom
  · -- iSup_eq
    rw [hMgr, ← Submodule.map_iSup, htopS, Submodule.map_top]
    rw [hπ]
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩
  · -- finite
    intro n
    have : Module.Finite k (gradedPieceS k d n) := hSnfin n
    exact Module.Finite.map (gradedPieceS k d n) π
  · -- smul_mem
    intro i n x hx
    rw [hMgr] at hx ⊢
    rw [Submodule.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Submodule.mem_map]
    refine ⟨(MvPolynomial.X i : MvPolynomial (Fin d) k) • a, ?_, ?_⟩
    · -- X i • a ∈ S_{n+1}
      rw [gradedPieceS, MvPolynomial.mem_homogeneousSubmodule] at ha ⊢
      rw [smul_eq_mul]
      have hXi : (MvPolynomial.X i : MvPolynomial (Fin d) k).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X k i
      have := hXi.mul ha
      rwa [add_comm 1 n] at this
    · exact (hsmul (MvPolynomial.X i) a).symm
  · -- fg
    exact Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  · -- hilb identity
    intro n
    change (Module.finrank k ((gradedPieceS k d n).map π) : ℤ) = (hilbertFunction I n : ℤ)
    have : Module.Finite k (gradedPieceS k d n) := hSnfin n
    have hkereq : (LinearMap.ker π).comap (gradedPieceS k d n).subtype =
        (gradedPieceI I n).comap (gradedPieceS k d n).subtype := by
      ext y
      rw [hkerπ, gradedPieceI, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
      exact ⟨fun h => ⟨h, y.property⟩, fun h => h.1⟩
    have hcomap_rank :
      Module.finrank k ((gradedPieceI I n).comap (gradedPieceS k d n).subtype) =
        Module.finrank k (gradedPieceI I n) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_right)
    have hrn := finrank_map_add_finrank_comap_ker π (gradedPieceS k d n)
    rw [hkereq, hcomap_rank] at hrn
    -- hilbertFunction I n = finrank S_n - finrank I_n
    rw [hilbertFunction]
    omega

/-- The first difference of the Hilbert function of `S/I` is a `ℕ`-indexed
numerical polynomial. -/
theorem isNumericalPolynomialByNaturalArgs_hilbertFunction_sub
    (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    IsNumericalPolynomialByNaturalArgs
      (fun n : ℕ => (hilbertFunction I n : ℤ) - (hilbertFunction I (n - 1) : ℤ)) := by
  -- Realize `hilbertFunction I` as the Hilbert function of an admissible graded module.
  obtain ⟨A, hA⟩ := exists_admissible_of_ideal I hI_hom
  -- `hilbertFunction I` is a numerical polynomial by the generalized induction.
  have hHil : IsNumericalPolynomialByNaturalArgs (fun n : ℕ => (hilbertFunction I n : ℤ)) :=
    (isNumericalPolynomialByNaturalArgs_hilb d A).congr
      (Filter.Eventually.of_forall fun n => (hA n).symm)
  simpa using hHil.sub hHil.comp_sub_one

/-- The Hilbert function of `S ⧸ I` for a homogeneous ideal `I`, as a function of a natural
number argument, is a numerical polynomial. -/
theorem isNumericalPolynomialByNaturalArgs_hilbertFunction (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    IsNumericalPolynomialByNaturalArgs (fun n : ℕ => (hilbertFunction I n : ℤ)) := by
  -- Reduce to the first-difference fact via the antidifference closure
  -- `numerical_polynomial_of_difference` (Stacks Tag 00JZ).
  exact
    numerical_polynomial_of_difference (fun n : ℕ => (hilbertFunction I n : ℤ))
      (isNumericalPolynomialByNaturalArgs_hilbertFunction_sub I hI_hom)

/-- The Hilbert function of `S ⧸ I`, extended by `0` to negative degrees, is a numerical
polynomial in the sense of tag 00JX. -/
theorem isNumericalPolynomial_hilbertFunction (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    IsNumericalPolynomial
      (fun n : ℤ => (if 0 ≤ n then (hilbertFunction I n.toNat : ℤ) else 0)) :=
  (isNumericalPolynomialByNaturalArgs_hilbertFunction I hI_hom).isNumericalPolynomial_extend

/-! ## Main results

(Stacks Lemma 10.58.10, Tag 00K3.) -/

/-- **Main Theorem (Stacks Lemma 10.58.10, Tag 00K3).**
Let `k` be a field, `d ≥ 1`, and `S = k[X_1, …, X_d]` with the standard grading.
Let `I ⊆ S` be a *nonzero* graded ideal and set `M = S / I`. Then the Hilbert
function `H_M(n) = dim_k(M_n)` is, for large `n`, given by a rational polynomial
`P` whose degree is strictly less than `d - 1`.

Concretely: there exist `P ∈ ℚ[T]` with `deg P < d - 1` and an integer `N` such
that `dim_k(M_n) = P(n)` for all `n ≥ N`. The degree bound `deg P < d - 1` is
expressed using `Polynomial.degree : ℚ[X] → WithBot ℕ`, which sends the zero
polynomial to `⊥`; thus `deg P < d - 1` automatically allows `P = 0` (the case
`-∞ < d - 1`), and when `d = 1` it forces `P = 0`. -/
theorem hilbertFunction_degree_lt (hd : 1 ≤ d) (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I)
    (hI_ne : I ≠ ⊥) :
    ∃ (P : Polynomial ℚ) (N : ℕ),
      P.degree < ((d - 1 : ℕ) : WithBot ℕ) ∧
        ∀ n : ℕ, N ≤ n → (hilbertFunction I n : ℚ) = P.eval (n : ℚ) := by
  -- PROOF SKETCH (assembles the decomposition lemmas above). Let
  --   f : ℤ → ℤ := fun n => if 0 ≤ n then (hilbertFunction I n.toNat : ℤ) else 0
  -- the extended Hilbert function.
  classical
  set f : ℤ → ℤ := fun n => if 0 ≤ n then (hilbertFunction I n.toNat : ℤ) else 0 with hf_def
  -- (1) `f` is a numerical polynomial — the background fact (Tags 00K1/00K2).
  have hf_num : IsNumericalPolynomial f := isNumericalPolynomial_hilbertFunction I hI_hom
  -- (2) `f` is eventually nonnegative (it is a cast of a ℕ-valued function for n ≥ 0).
  have hf_nonneg : ∀ᶠ n : ℤ in Filter.atTop, 0 ≤ f n := by
    -- For `n ≥ 0`, `f n = (hilbertFunction I n.toNat : ℤ) ≥ 0`.
    rw [Filter.eventually_atTop]
    refine ⟨0, fun n hn => ?_⟩
    simp only [hf_def]
    rw [if_pos hn]
    exact Int.natCast_nonneg _
  -- (3) Upper bound by the binomial difference. From `hilbertFunction_le_choose_diff`
  --     get `e` and the bound `H_M(n) ≤ (n+d-1).choose n - (n-e+d-1).choose (n-e)`.
  obtain ⟨e, he_bound⟩ := hilbertFunction_le_choose_diff I hI_hom hI_ne
  -- (4) The binomial difference is (eventually) a polynomial `Q` of degree `< d-1`
  --     (valid for any `e ≥ 0`; for `e = 0` it is the zero polynomial).
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_polynomial_choose_diff (d := d) e hd
  -- Relate the `choose n` / `choose (d-1)` forms: for `n ≥ e`, `d ≥ 1`,
  --   `(n+d-1).choose n = (n+d-1).choose (d-1)` and likewise for `n-e`, so the
  -- ℕ bound from (3) matches `Q.eval n` in ℚ.
  have hle : ∀ᶠ n : ℤ in Filter.atTop, (f n : ℚ) ≤ Q.eval (n : ℚ) := by
    -- For large `n ≥ e`: `f n = (hilbertFunction I n.toNat : ℤ)`, cast to ℚ;
    -- chain `he_bound`, the `choose`-form identity, and `hQ_eval`. Truncated ℕ
    -- subtraction `≤` the ℚ subtraction since the subtrahend `(n-e+d-1).choose(d-1)`
    -- is `≤` the minuend `(n+d-1).choose(d-1)` for `n ≥ e`.
    rw [Filter.eventually_atTop]
    refine ⟨(e : ℤ), fun n hn => ?_⟩
    have hn0 : 0 ≤ n := le_trans (Int.natCast_nonneg e) hn
    -- set m := n.toNat
    set m : ℕ := n.toNat with hm
    have hmn : (m : ℤ) = n := Int.toNat_of_nonneg hn0
    have hem : e ≤ m := by
      have : (e : ℤ) ≤ (m : ℤ) := by
        rw [hmn]; exact hn
      exact_mod_cast this
    -- f n = (hilbertFunction I m : ℤ)
    have hfn : f n = (hilbertFunction I m : ℤ) := by
      simp only [hf_def]; rw [if_pos hn0]
    rw [hfn]
    -- rewrite (n : ℚ) = (m : ℚ)
    have hnq : (n : ℚ) = (m : ℚ) := by
      rw [← hmn]; push_cast; ring
    rw [hnq, ← hQ_eval m hem]
    -- Now goal: ((hilbertFunction I m : ℤ) : ℚ) ≤ ((m+d-1).choose (d-1):ℚ) - ((m-e+d-1).choose
    -- (d-1):ℚ)
    push_cast
    -- choose-form identities
    have hsub1 : (m + d - 1) - m = d - 1 := by omega
    have hc1 : (m + d - 1).choose m = (m + d - 1).choose (d - 1) := by
      rw [← hsub1, Nat.choose_symm (by omega)]
    have hsub2 : (m - e + d - 1) - (m - e) = d - 1 := by omega
    have hc2 : (m - e + d - 1).choose (m - e) = (m - e + d - 1).choose (d - 1) := by
      rw [← hsub2, Nat.choose_symm (by omega)] -- monotonicity: subtrahend ≤ minuend
    have hmono : (m - e + d - 1).choose (d - 1) ≤ (m + d - 1).choose (d - 1) :=
      Nat.choose_le_choose (d - 1) (by omega)
    have hbound := he_bound m hem
    rw [hc1, hc2] at hbound
    -- cast the ℕ bound to ℚ
    have :
      (hilbertFunction I m : ℚ) ≤
        ((m + d - 1).choose (d - 1) : ℚ) - ((m - e + d - 1).choose (d - 1) : ℚ) := by
      have h2 :
        ((((m + d - 1).choose (d - 1)) - ((m - e + d - 1).choose (d - 1)) : ℕ) : ℚ) =
          ((m + d - 1).choose (d - 1) : ℚ) - ((m - e + d - 1).choose (d - 1) : ℚ) := by
        rw [Nat.cast_sub hmono]
      rw [← h2]
      exact_mod_cast hbound
    convert this using 2
  -- (5) Conclude via the degree-comparison lemma: a nonnegative numerical polynomial
  --     bounded above by a degree-`<d-1` polynomial is itself degree `< d-1`.
  obtain ⟨P, N, hP_deg, hP_eval⟩ :=
    isNumericalPolynomial_degree_lt_of_le (d := d) f hf_num hf_nonneg Q hQ_deg hle
  -- Transport `hP_eval` (about `f`) back to `hilbertFunction I n` for `n ≥ N`,
  -- using `f n = (hilbertFunction I n.toNat)` and `(↑n).toNat = n` for `n : ℕ`.
  refine ⟨P, N, hP_deg, fun n hn => ?_⟩
  have := hP_eval n hn
  -- `f (n:ℤ) = (hilbertFunction I n : ℤ)` since `(0:ℤ) ≤ n` and `(↑n).toNat = n`.
  simpa [hf_def, Int.toNat_natCast] using this


/-- **Main Theorem, special case `d = 1`.**
When `d = 1`, the Hilbert function of `S / I` for a nonzero graded ideal `I`
vanishes for all sufficiently large `n`. This is the special case `d = 1` of the
degree bound `deg P < d - 1 = 0`, where `deg P < 0` forces `P = 0`. -/
theorem hilbertFunction_eventually_zero_of_dim_one (I : Ideal (MvPolynomial (Fin 1) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 1) k) I)
    (hI_ne : I ≠ ⊥) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → hilbertFunction I n = 0 := by
  -- PROOF SKETCH. Apply the main theorem with `d = 1`: get `P : ℚ[X]` and `N` with
  -- `P.degree < ((1 - 1 : ℕ) : WithBot ℕ) = (0 : WithBot ℕ)` and
  -- `(hilbertFunction I n : ℚ) = P.eval n` for `n ≥ N`. `degree P < 0` (in
  -- `WithBot ℕ`, `(0 : WithBot ℕ)` is `↑(0:ℕ)`) forces `P = 0`
  -- (`Polynomial.degree_lt_zero_iff`-style: only `⊥ < 0`, and `degree = ⊥ ↔ P = 0`
  -- via `Polynomial.degree_eq_bot`). Hence `(hilbertFunction I n : ℚ) = 0` for
  -- `n ≥ N`, and since `hilbertFunction I n : ℕ`, the cast being `0` gives
  -- `hilbertFunction I n = 0` (`Nat.cast_eq_zero`).
  obtain ⟨P, N, hP_deg, hP_eval⟩ :=
    hilbertFunction_degree_lt (k := k) (d := 1) le_rfl I hI_hom hI_ne
  refine ⟨N, fun n hn => ?_⟩
  have hP0 : P = 0 := by
    -- `((1 - 1 : ℕ) : WithBot ℕ) = (0 : WithBot ℕ)`; `P.degree < 0` ⟹ `P.degree = ⊥`
    -- ⟹ `P = 0`.
    have hlt : P.degree < (0 : WithBot ℕ) := by simpa using hP_deg
    exact Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hlt)
  exact_mod_cast (by rw [hP_eval n hn, hP0, Polynomial.eval_zero] : (hilbertFunction I n : ℚ) = 0)

end Stacks.HilbertFunction.PolynomialQuotient


end Worker3EulerSource31

section Worker3EulerSource32

/- Adapted from StacksFrontier.Examples.Algebra.RankOneSumNotLocallyFree.EulerCharMod2.Comparison, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# Comparison of filtrations modulo two

Let `k` be a field in which `-1` is not a square, and let `B` be a commutative `k`-algebra
generated by elements `b_0, …, b_{d-1}` which are of three kinds: `b_w = 1`, pairs
`(b_{u i}, b_{v i})` with `b_{u i}^2 + b_{v i}^2 = 1`, and further elements equal to `1`
(`Stacks.Examples.CircleTorus.CircleData`). For a `B`-module `X` let `F_n` be the filtration
generated by a finite set and let `Z_n` be any increasing family of subspaces stable under the
`b_j`. Then `dim (F_n ∩ Z_n)` and `dim (F_n ∩ ⋃ Z)` have the same parity for all large `n`.

The proof works in the Rees module of `F`. The families `G_j = (F_n ∩ Z_{n+j})_n` increase with
`j` and stabilize by noetherianity at `F ∩ ⋃ Z`; between `G_j` and `G_{j+1}` the variable `w`
maps `G_{j+1}` into `G_j`, and `u_i^2 + v_i^2` acts as `w^2`, so the evenness lemma
`AdmissibleGradedModule.eventually_even_finrank_iff_of_pairs` applies.

Two consequences are that the parity of `dim F_n` does not depend, for large `n`, on the
finite generating set, and that it is additive on short exact sequences up to the comparison of
the induced filtration on a submodule with a generated one.

We also record the value modulo two along `n = 2 ^ K` of a numerical polynomial: if
`f n = ∑_i C(n, i) a_i` for large `n`, then `f (2 ^ K) ≡ a_0 (mod 2)` for large `K`, since
`C(2 ^ K, i)` is even for `0 < i < 2 ^ K`. This defines the invariant `evenLimit`.

## Main definitions

* `Stacks.Examples.CircleTorus.CircleData`: the generators of `B`.
* `Stacks.Examples.CircleTorus.evenLimit`: the eventual value of `f (2 ^ K)` modulo two.

## Main results

* `Stacks.Examples.CircleTorus.eventually_even_finrank_inf_iff`: the comparison lemma.
* `Stacks.Examples.CircleTorus.eventually_natCast_finrank_genFiltration_eq`: independence of
  the generating set modulo two.
* `Stacks.Examples.CircleTorus.evenLimit_eq_of_numerical`: `evenLimit` of a numerical polynomial
  is its constant coefficient modulo two.
* `Stacks.Examples.CircleTorus.exists_eventually_finrank_genFiltration_pow_two`: the eventual
  value exists for a generated filtration (Hilbert–Serre).
* `Stacks.Examples.CircleTorus.not_isSquare_neg_one_rat`: `-1` is not a square in `ℚ`.
-/



open Module Filter

namespace Stacks.Examples.CircleTorus

open Stacks.HilbertFunction.PolynomialQuotient

universe u

/-- `-1` is not a square in `ℚ`. -/
theorem not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  have h := mul_self_nonneg r
  linarith

/-- Generators `b_0, …, b_{d-1}` of a `k`-algebra `B`: `b_w = 1`, pairs `(b_{u i}, b_{v i})`
on the circle `x^2 + y^2 = 1`, and every other generator equal to `1`. -/
structure CircleData (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] where
  /-- the number of generators -/
  d : ℕ
  /-- the generators -/
  b : Fin d → B
  /-- the number of pairs -/
  r : ℕ
  /-- the first coordinate of each pair -/
  u : Fin r → Fin d
  /-- the second coordinate of each pair -/
  v : Fin r → Fin d
  /-- the index of the generator `1` -/
  w : Fin d
  /-- the generator `b w` is `1` -/
  b_w : b w = 1
  /-- the generators outside the pairs are `1` -/
  b_other : ∀ j : Fin d, (∀ i, j ≠ u i ∧ j ≠ v i) → b j = 1
  /-- each pair lies on the circle -/
  b_sq : ∀ i, b (u i) * b (u i) + b (v i) * b (v i) = 1
  /-- the generators generate `B` as a `k`-algebra -/
  surj : Function.Surjective (MvPolynomial.aeval (R := k) b)

/-! ### The comparison lemma -/

section Comparison

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
  {X : Type u} [AddCommGroup X] [Module B X] [Module k X] [IsScalarTower k B X]

/-- The family `n ↦ Y n ⊓ Z (j + n)`. -/
def shiftInf (Y Z : ℕ → Submodule k X) (j n : ℕ) : Submodule k X :=
  Y n ⊓ Z (j + n)

theorem mem_shiftInf {Y Z : ℕ → Submodule k X} {j n : ℕ} {x : X} :
    x ∈ shiftInf Y Z j n ↔ x ∈ Y n ∧ x ∈ Z (j + n) :=
  Submodule.mem_inf

theorem shiftInf_zero (Y Z : ℕ → Submodule k X) (n : ℕ) : shiftInf Y Z 0 n = Y n ⊓ Z n := by
  rw [shiftInf, Nat.zero_add]

theorem shiftInf_le_left (Y Z : ℕ → Submodule k X) (j n : ℕ) : shiftInf Y Z j n ≤ Y n :=
  inf_le_left

theorem shiftInf_mono_left {Y Z : ℕ → Submodule k X} (hZ : Monotone Z) {j j' : ℕ} (h : j ≤ j')
    (n : ℕ) : shiftInf Y Z j n ≤ shiftInf Y Z j' n :=
  inf_le_inf_left _ (hZ (Nat.add_le_add_right h n))

theorem shiftInf_succ_le {Y Z : ℕ → Submodule k X} (hY : Monotone Y) (j n : ℕ) :
    shiftInf Y Z (j + 1) n ≤ shiftInf Y Z j (n + 1) := by
  intro x hx
  rw [mem_shiftInf] at hx ⊢
  have h : j + 1 + n = j + (n + 1) := by omega
  rw [h] at hx
  exact ⟨hY (Nat.le_succ n) hx.1, hx.2⟩

theorem shiftInf_le_succ {Y Z : ℕ → Submodule k X} (hY : Monotone Y) (hZ : Monotone Z)
    (j n : ℕ) : shiftInf Y Z j n ≤ shiftInf Y Z j (n + 1) :=
  inf_le_inf (hY (Nat.le_succ n)) (hZ (Nat.le_succ (j + n)))

variable (D : CircleData k B)

/-- **Comparison lemma.** Let `F` be the filtration generated by a finite set `s` and `Z` an
increasing family of subspaces with `b_j Z_n ⊆ Z_{n+1}`. Then `dim (F_n ∩ Z_n)` and
`dim (F_n ∩ ⋃ Z)` have the same parity for all large `n`. -/
theorem eventually_even_finrank_inf_iff (hk : ¬ IsSquare (-1 : k)) {s : Set X}
    (hs : s.Finite) (Z : ℕ → Submodule k X) (hZmono : Monotone Z)
    (hZ : ∀ (j : Fin D.d) (n : ℕ) (x : X), x ∈ Z n → D.b j • x ∈ Z (n + 1)) :
    ∀ᶠ n in atTop, (Even (finrank k ↥(genFiltration k D.b s n ⊓ Z n)) ↔
      Even (finrank k ↥(genFiltration k D.b s n ⊓ ⨆ m, Z m))) := by
  classical
  have hYmono : Monotone (genFiltration k D.b s) := genFiltration_mono D.b_w s
  let A := reesAdmissible k D.b s hs
  let G : ℕ → ℕ → Submodule k X := shiftInf (genFiltration k D.b s) Z
  have hGle : ∀ j n, G j n ≤ genFiltration k D.b s n := fun j n =>
    shiftInf_le_left (genFiltration k D.b s) Z j n
  have hGgr : ∀ j (i : Fin D.d) (n : ℕ) (x : X), x ∈ G j n → D.b i • x ∈ G j (n + 1) := by
    intro j i n x hx
    have hx' := mem_shiftInf.mp hx
    exact mem_shiftInf.mpr ⟨smul_mem_genFiltration i hx'.1, hZ i (j + n) x hx'.2⟩
  have hmonoG : ∀ j n, G j n ≤ G (j + 1) n := fun j n =>
    shiftInf_mono_left hZmono (Nat.le_succ j) n
  have hfam : ∀ j, A.IsGradedFamily (reesFamily k D.b s (G j)) := fun j =>
    isGradedFamily_reesFamily hs (hGgr j)
  -- one step of the chain
  have step : ∀ j, ∀ᶠ n in atTop,
      (Even (finrank k (G j n)) ↔ Even (finrank k (G (j + 1) n))) := by
    intro j
    have h := AdmissibleGradedModule.eventually_even_finrank_iff_of_pairs A hk D.u D.v
      Finset.univ (reesFamily k D.b s (G j)) (reesFamily k D.b s (G (j + 1))) (hfam j)
      (hfam (j + 1)) (reesFamily_le (hmonoG j))
      (fun i hi => smulMapsTo_reesFamily_X hs i fun n x hx => by
        have hb : D.b i = 1 := D.b_other i fun i' => hi i' (Finset.mem_univ i')
        rw [hb, one_smul]
        exact shiftInf_succ_le hYmono j n hx)
      (fun i _ => smulMapsTo_reesFamily_sq hs (D.u i) (D.v i) fun n x hx => by
        rw [← mul_smul, ← mul_smul, ← add_smul, D.b_sq i, one_smul]
        exact shiftInf_le_succ hYmono hZmono j (n + 1) (shiftInf_succ_le hYmono j n hx))
    filter_upwards [h] with n hn
    have e1 : finrank k (reesFamily k D.b s (G j) n) = finrank k (G j n) :=
      finrank_reesFamily (hGle j n)
    have e2 : finrank k (reesFamily k D.b s (G (j + 1)) n) = finrank k (G (j + 1) n) :=
      finrank_reesFamily (hGle (j + 1) n)
    rw [← e1, ← e2]
    exact hn
  -- the chain from `G 0` to `G j`
  have chain : ∀ j, ∀ᶠ n in atTop, (Even (finrank k (G 0 n)) ↔ Even (finrank k (G j n))) := by
    intro j
    induction j with
    | zero => exact Eventually.of_forall fun n => Iff.rfl
    | succ j ih =>
      filter_upwards [ih, step j] with n h1 h2
      exact h1.trans h2
  -- stabilization
  obtain ⟨J, hJ⟩ := AdmissibleGradedModule.exists_stable_of_monotone (A := A)
    (fun j => reesFamily k D.b s (G j)) hfam (fun j => reesFamily_le (hmonoG j))
  have hGJ : ∀ n, G J n = genFiltration k D.b s n ⊓ ⨆ m, Z m := by
    intro n
    apply le_antisymm
    · intro x hx
      have hx' := mem_shiftInf.mp hx
      exact Submodule.mem_inf.mpr ⟨hx'.1, Submodule.mem_iSup_of_mem (J + n) hx'.2⟩
    · intro x hx
      have hx' := Submodule.mem_inf.mp hx
      obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed Z hZmono.directed_le).mp hx'.2
      have h1 : x ∈ G m n := mem_shiftInf.mpr ⟨hx'.1, hZmono (Nat.le_add_right m n) hm⟩
      have h2 : x ∈ G (max J m) n := shiftInf_mono_left hZmono (le_max_right J m) n h1
      exact le_of_reesFamily_le (hGle (max J m) n) (hJ (max J m) (le_max_left J m) n) h2
  have h0 : ∀ n, G 0 n = genFiltration k D.b s n ⊓ Z n := fun n =>
    shiftInf_zero (genFiltration k D.b s) Z n
  filter_upwards [chain J] with n hn
  rw [hGJ n, h0 n] at hn
  exact hn

/-! ### Independence of the generating set -/

/-- A parity equivalence gives an equality in `ZMod 2`. -/
theorem natCast_eq_of_even_iff {a c : ℕ} (h : Even a ↔ Even c) : (a : ZMod 2) = (c : ZMod 2) := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.even_iff, Nat.even_iff] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · rw [ha, hc]
  · exact absurd (h.mp ha) (by omega)
  · exact absurd (h.mpr hc) (by omega)
  · rw [ha, hc]

/-- For a finite generating set `s` and any finite set `t`, the filtrations generated by `s` and
by `s ∪ t` have dimensions of the same parity in all large degrees. -/
theorem eventually_natCast_finrank_genFiltration_union (hk : ¬ IsSquare (-1 : k)) {s t : Set X}
    (hs : s.Finite) (ht : t.Finite) (hspan : Submodule.span B s = ⊤) :
    ∀ᶠ n in atTop, (finrank k (genFiltration k D.b s n) : ZMod 2) =
      finrank k (genFiltration k D.b (s ∪ t) n) := by
  have h := eventually_even_finrank_inf_iff D hk (hs.union ht) (genFiltration k D.b s)
    (genFiltration_mono D.b_w s) (fun j n x hx => smul_mem_genFiltration j hx)
  rw [iSup_genFiltration D.b_w D.surj hspan] at h
  filter_upwards [h] with n hn
  rw [inf_top_eq, inf_eq_right.mpr (genFiltration_mono_set Set.subset_union_left n)] at hn
  exact natCast_eq_of_even_iff hn

/-- **Independence of the generating set**: two finite generating sets give filtrations whose
dimensions agree modulo two in all large degrees. -/
theorem eventually_natCast_finrank_genFiltration_eq (hk : ¬ IsSquare (-1 : k)) {s t : Set X}
    (hs : s.Finite) (ht : t.Finite) (hspans : Submodule.span B s = ⊤)
    (hspant : Submodule.span B t = ⊤) :
    ∀ᶠ n in atTop, (finrank k (genFiltration k D.b s n) : ZMod 2) =
      finrank k (genFiltration k D.b t n) := by
  filter_upwards [eventually_natCast_finrank_genFiltration_union D hk hs ht hspans,
    eventually_natCast_finrank_genFiltration_union D hk ht hs hspant] with n h1 h2
  rw [Set.union_comm t s] at h2
  rw [h1, h2]

end Comparison

/-! ### The value modulo two along powers of two -/

open Classical in
/-- The eventual value of `f (2 ^ K)` modulo two, and `0` if there is none. For a numerical
polynomial `f n = ∑_i C(n, i) a_i` it is `a_0` modulo two (`evenLimit_eq_of_numerical`). -/
noncomputable def evenLimit (f : ℕ → ℕ) : ZMod 2 :=
  if h : ∃ e : ZMod 2, ∀ᶠ K in atTop, (f (2 ^ K) : ZMod 2) = e then h.choose else 0

theorem evenLimit_eq {f : ℕ → ℕ} {e : ZMod 2} (h : ∀ᶠ K in atTop, (f (2 ^ K) : ZMod 2) = e) :
    evenLimit f = e := by
  have hex : ∃ e : ZMod 2, ∀ᶠ K in atTop, (f (2 ^ K) : ZMod 2) = e := ⟨e, h⟩
  rw [evenLimit, dif_pos hex]
  obtain ⟨K, hK⟩ := (hex.choose_spec.and h).exists
  exact hK.1.symm.trans hK.2

theorem eventually_pow_two {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ K in atTop, p (2 ^ K) := by
  rw [eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun K hK => hN _ (hK.trans (Nat.lt_two_pow_self (n := K)).le)⟩

/-- Eventually congruent functions have the same `evenLimit`, provided one of them has an
eventual value. -/
theorem evenLimit_eq_of_eventually {f g : ℕ → ℕ}
    (hg : ∃ e : ZMod 2, ∀ᶠ K in atTop, (g (2 ^ K) : ZMod 2) = e)
    (h : ∀ᶠ n in atTop, (f n : ZMod 2) = g n) : evenLimit f = evenLimit g := by
  obtain ⟨e, he⟩ := hg
  rw [evenLimit_eq he]
  apply evenLimit_eq
  filter_upwards [eventually_pow_two h, he] with K h1 h2
  rw [h1, h2]

theorem evenLimit_add {f g : ℕ → ℕ}
    (hf : ∃ e : ZMod 2, ∀ᶠ K in atTop, (f (2 ^ K) : ZMod 2) = e)
    (hg : ∃ e : ZMod 2, ∀ᶠ K in atTop, (g (2 ^ K) : ZMod 2) = e) :
    evenLimit (fun n => f n + g n) = evenLimit f + evenLimit g := by
  obtain ⟨e₁, h₁⟩ := hf
  obtain ⟨e₂, h₂⟩ := hg
  rw [evenLimit_eq h₁, evenLimit_eq h₂]
  apply evenLimit_eq
  filter_upwards [h₁, h₂] with K hK₁ hK₂
  show ((f (2 ^ K) + g (2 ^ K) : ℕ) : ZMod 2) = e₁ + e₂
  rw [Nat.cast_add, hK₁, hK₂]

/-- Modulo two, a numerical polynomial `∑_i C(n, i) a_i` takes the value `a_0` at `n = 2 ^ K`
for all large `K`. -/
theorem eventually_natCast_pow_two_eq {f : ℕ → ℕ} {t : ℕ} {a : Fin (t + 1) → ℤ}
    (ha : ∀ᶠ n in atTop, (f n : ℤ) = ∑ i : Fin (t + 1), (n.choose (i : ℕ)) • a i) :
    ∀ᶠ K in atTop, (f (2 ^ K) : ZMod 2) = (a 0 : ZMod 2) := by
  have hK : ∀ᶠ K in atTop, t < 2 ^ K :=
    eventually_atTop.mpr ⟨t, fun K hK => lt_of_le_of_lt hK (Nat.lt_two_pow_self (n := K))⟩
  filter_upwards [eventually_pow_two ha, hK] with K hK1 hK2
  have h1 : (f (2 ^ K) : ZMod 2) = (((f (2 ^ K) : ℕ) : ℤ) : ZMod 2) := (Int.cast_natCast _).symm
  rw [h1, hK1, Int.cast_sum, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · simp only [Fin.val_zero, Nat.choose_zero_right, one_smul]
  · intro i _
    have hne0 : ((i.succ : Fin (t + 1)) : ℕ) ≠ 0 := by
      rw [Fin.val_succ]
      omega
    have hne : ((i.succ : Fin (t + 1)) : ℕ) ≠ 2 ^ K := by
      rw [Fin.val_succ]
      have := i.isLt
      omega
    have hdvd : 2 ∣ (2 ^ K).choose ((i.succ : Fin (t + 1)) : ℕ) :=
      Nat.Prime.dvd_choose_pow Nat.prime_two hne0 hne
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
      zero_mul]

/-- **`evenLimit` of a numerical polynomial** is its constant coefficient modulo two. -/
theorem evenLimit_eq_of_numerical {f : ℕ → ℕ} {t : ℕ} {a : Fin (t + 1) → ℤ}
    (ha : ∀ᶠ n in atTop, (f n : ℤ) = ∑ i : Fin (t + 1), (n.choose (i : ℕ)) • a i) :
    evenLimit f = (a 0 : ZMod 2) :=
  evenLimit_eq (eventually_natCast_pow_two_eq ha)

section Existence

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
  {X : Type u} [AddCommGroup X] [Module B X] [Module k X] [IsScalarTower k B X]
  {d : ℕ} (b : Fin d → B)

/-- **Hilbert–Serre**: for the filtration generated by a finite set, `dim F_n` is a numerical
polynomial, so its value modulo two along `n = 2 ^ K` is eventually constant. -/
theorem exists_eventually_finrank_genFiltration_pow_two {s : Set X} (hs : s.Finite) :
    ∃ e : ZMod 2, ∀ᶠ K in atTop, (finrank k (genFiltration k b s (2 ^ K)) : ZMod 2) = e := by
  obtain ⟨t, a, ha⟩ := isNumericalPolynomialByNaturalArgs_hilb d (reesAdmissible k b s hs)
  refine ⟨(a 0 : ZMod 2), eventually_natCast_pow_two_eq (t := t) (a := a) (f := fun n =>
    finrank k (genFiltration k b s n)) ?_⟩
  filter_upwards [ha] with n hn
  rw [← hn]
  change (finrank k (genFiltration k b s n) : ℤ) =
    (finrank k ((reesAdmissible k b s hs).Mgr n) : ℤ)
  rw [finrank_reesAdmissible_mgr]

end Existence

end Stacks.Examples.CircleTorus


end Worker3EulerSource32

section Worker3EulerSource33

/- Adapted from StacksFrontier.Examples.Algebra.RankOneSumNotLocallyFree.EulerCharMod2, AxiomMath/Stacks f56a316d (Apache-2.0). -/

/-!
# The mod-two Euler characteristic of modules over a product of circles

Let `k` be a field in which `-1` is not a square and `B` a `k`-algebra generated by `1` and pairs
`(u_i, v_i)` with `u_i^2 + v_i^2 = 1` (`CircleData`). For a finite `B`-module `X` choose a finite
generating set `s` and let `F_n = (span_k {1, u_i, v_i})^n · span_k s` be the induced
filtration of `X`. By Hilbert–Serre, applied to the Rees module `⊕ F_n`, the function
`n ↦ dim_k F_n` is eventually a numerical polynomial `∑_i C(n, i) a_i`. We put

  `φ(X) = a_0 mod 2`,

computed as the eventual value of `dim_k F_{2^K}` modulo two (`evenLimit`).

`φ(X)` does not depend on `s`: by the comparison lemma (built on the evenness lemma for graded
modules killed by `w` and by `u_i^2 + v_i^2`), the dimensions of two such filtrations agree
modulo two in all large degrees. It is invariant under isomorphism and additive on short exact
sequences `0 → X → Y → Z → 0`: filtering `Y` by a generating set containing the image of one of
`X`, the induced filtrations of `Z` and of `X` are, respectively, generated and comparable with a
generated one. On `B ⧸ I` with `B ⧸ I ≅ k` the filtration is `k` in every degree, so `φ = 1`.

For `B = torus (Fin r)`, the coordinate ring of `r` circles over `ℚ`, this gives
`eulerCharModTwo r` with `φ(torus (Fin r) ⧸ (I_0 + ⋯ + I_{r-1})) = 1`, `I_i` the ideal of the
rational point `(1, 0)` of the `i`-th circle.

## Main definitions

* `Stacks.Examples.CircleTorus.eulerCharModTwoOf`: the invariant for a `CircleData`.
* `Stacks.Examples.CircleTorus.torusData`: the generators `1, u_i, v_i` of `torus (Fin r)`.
* `Stacks.Examples.CircleTorus.eulerCharModTwo`: the invariant on `torus (Fin r)`-modules.

## Main results

* `Stacks.Examples.CircleTorus.eulerCharAux_eq`: the value is computed by any finite generating
  set.
* `Stacks.Examples.CircleTorus.eulerCharAux_eq_finrank`: on a finite dimensional module the
  value is the dimension modulo two.
* `Stacks.Examples.CircleTorus.eulerCharAux_shortExact`: additivity on short exact sequences.
* `Stacks.Examples.CircleTorus.partialSup_pointIdeal_eq_ker`: `I_0 + ⋯ + I_{r-1}` is the kernel
  of evaluation at the point `((1, 0), …, (1, 0))`.
* `Stacks.Examples.CircleTorus.eulerCharModTwo_point`: `φ(torus (Fin r) ⧸ (I_0 + ⋯ + I_{r-1}))
  = 1`.

## References

* [Stacks Project, Tag 05WL](https://stacks.math.columbia.edu/tag/05WL)
-/



open Module Filter

namespace Stacks.Examples.CircleTorus

open Stacks.HilbertFunction.PolynomialQuotient

universe u

/-- **Rank–nullity for a subspace**: `dim p = dim φ(p) + dim (p ∩ ker φ)`. -/
theorem finrank_eq_finrank_map_add_finrank_inf_ker {k : Type u} [Field k] {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (φ : V →ₗ[k] W)
    (p : Submodule k V) [FiniteDimensional k p] :
    finrank k p = finrank k (p.map φ) + finrank k (p ⊓ LinearMap.ker φ : Submodule k V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank k (Submodule.comap p.subtype (LinearMap.ker φ)) =
      finrank k (p ⊓ LinearMap.ker φ : Submodule k V) := by
    have hc : Submodule.comap p.subtype (LinearMap.ker φ) =
        Submodule.comap p.subtype (p ⊓ LinearMap.ker φ) := by
      rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    rw [hc]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  rw [← h2]
  exact h.symm

section Invariant

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

open Classical in
/-- A finite generating set of a finite `B`-module, and `∅` if the module is not finite. -/
noncomputable def finGenSet (B : Type u) [CommRing B] (X : Type u) [AddCommGroup X]
    [Module B X] : Set X :=
  if h : Module.Finite B X then ↑(Classical.choose h.fg_top) else ∅

theorem finGenSet_finite (X : Type u) [AddCommGroup X] [Module B X] [h : Module.Finite B X] :
    (finGenSet B X).Finite := by
  rw [finGenSet, dif_pos h]
  exact Finset.finite_toSet _

theorem span_finGenSet (X : Type u) [AddCommGroup X] [Module B X] [h : Module.Finite B X] :
    Submodule.span B (finGenSet B X) = ⊤ := by
  rw [finGenSet, dif_pos h]
  exact Classical.choose_spec h.fg_top

open Classical in
/-- The mod-two Euler characteristic of a finite `B`-module: the eventual parity of
`dim_k F_{2^K}` for the filtration generated by `finGenSet B X`, which is the constant
coefficient modulo two of its Hilbert polynomial; and `0` on modules which are not finite. -/
noncomputable def eulerCharAux (D : CircleData k B) (X : Type u) [AddCommGroup X] [Module B X] :
    ZMod 2 :=
  if Module.Finite B X then
    letI : Module k X := Module.compHom X (algebraMap k B)
    haveI : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    evenLimit fun n => finrank k (genFiltration k D.b (finGenSet B X) n)
  else 0

variable (D : CircleData k B) (hk : ¬ IsSquare (-1 : k))
include hk

/-- **The invariant is computed by any finite generating set**, for any `k`-module structure
compatible with the `B`-module structure. -/
theorem eulerCharAux_eq (X : Type u) [AddCommGroup X] [Module B X] [instK : Module k X]
    [IsScalarTower k B X] [hX : Module.Finite B X] {s : Set X} (hs : s.Finite)
    (hspan : Submodule.span B s = ⊤) :
    eulerCharAux D X = evenLimit fun n => finrank k (genFiltration k D.b s n) := by
  have hinst : instK = Module.compHom X (algebraMap k B) :=
    Module.ext' _ _ fun c x => (algebraMap_smul B c x).symm
  subst hinst
  rw [eulerCharAux, if_pos hX]
  let : Module k X := Module.compHom X (algebraMap k B)
  have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact evenLimit_eq_of_eventually
    (f := fun n => finrank k (genFiltration k D.b (finGenSet B X) n))
    (g := fun n => finrank k (genFiltration k D.b s n))
    (exists_eventually_finrank_genFiltration_pow_two (k := k) D.b hs)
    (eventually_natCast_finrank_genFiltration_eq D hk (finGenSet_finite (B := B) X) hs
      (span_finGenSet (B := B) X) hspan)

/-- On a finite dimensional module the invariant is the dimension modulo two. -/
theorem eulerCharAux_eq_finrank (X : Type u) [AddCommGroup X] [Module B X] [Module k X]
    [IsScalarTower k B X] [Module.Finite k X] : eulerCharAux D X = (finrank k X : ZMod 2) := by
  have : Module.Finite B X := Module.Finite.of_restrictScalars_finite k B X
  rw [eulerCharAux_eq D hk X (finGenSet_finite (B := B) X)
    (span_finGenSet (B := B) X)]
  apply evenLimit_eq
  filter_upwards [eventually_pow_two
    (eventually_genFiltration_eq_top D.b_w D.surj (span_finGenSet (B := B) X))] with K hK
  show (finrank k (genFiltration k D.b (finGenSet B X) (2 ^ K)) : ZMod 2) = (finrank k X : ZMod 2)
  rw [hK, finrank_top]

/-- **Invariance under isomorphism.** -/
theorem eulerCharAux_congr {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y]
    [Module B Y] (e : X ≃ₗ[B] Y) : eulerCharAux D X = eulerCharAux D Y := by
  by_cases hX : Module.Finite B X
  · have := hX
    have : Module.Finite B Y := Module.Finite.equiv e
    let : Module k X := Module.compHom X (algebraMap k B)
    let : Module k Y := Module.compHom Y (algebraMap k B)
    have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower k B Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let g : X →ₗ[B] Y := e
    have hs := finGenSet_finite (B := B) X
    have hspan := span_finGenSet (B := B) X
    have hsY : (g '' finGenSet B X).Finite := hs.image g
    have hspanY : Submodule.span B (g '' finGenSet B X) = ⊤ := by
      rw [← Submodule.map_span, hspan, Submodule.map_top,
        LinearMap.range_eq_top_of_surjective g e.surjective]
    rw [eulerCharAux_eq D hk X hs hspan, eulerCharAux_eq D hk Y hsY hspanY]
    congr 1
    funext n
    rw [← map_genFiltration g (finGenSet B X) n]
    exact (Submodule.equivMapOfInjective (g.restrictScalars k) e.injective _).finrank_eq
  · have hY : ¬ Module.Finite B Y := fun h => hX (haveI := h; Module.Finite.equiv e.symm)
    rw [eulerCharAux, eulerCharAux, if_neg hX, if_neg hY]

/-- **Additivity on short exact sequences** `0 → X → Y → Z → 0` of finite modules. -/
theorem eulerCharAux_shortExact {X Y Z : Type u} [AddCommGroup X] [Module B X] [Module k X]
    [IsScalarTower k B X] [AddCommGroup Y] [Module B Y] [Module k Y] [IsScalarTower k B Y]
    [AddCommGroup Z] [Module B Z] [Module k Z] [IsScalarTower k B Z] [Module.Finite B X]
    [Module.Finite B Y] [Module.Finite B Z] (f : X →ₗ[B] Y) (g : Y →ₗ[B] Z)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    eulerCharAux D Y = eulerCharAux D X + eulerCharAux D Z := by
  classical
  have hsX := finGenSet_finite (B := B) X
  have hspanX := span_finGenSet (B := B) X
  let s : Set Y := f '' finGenSet B X ∪ finGenSet B Y
  have hsub : f '' finGenSet B X ⊆ s := fun y hy => Or.inl hy
  have hs : s.Finite := (hsX.image f).union (finGenSet_finite (B := B) Y)
  have hspan : Submodule.span B s = ⊤ :=
    eq_top_iff.mpr ((span_finGenSet (B := B) Y).symm.le.trans
      (Submodule.span_mono fun y hy => Or.inr hy))
  have hsZ : (g '' s).Finite := hs.image g
  have hspanZ : Submodule.span B (g '' s) = ⊤ := by
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  have hfk : Function.Injective (f.restrictScalars k) := hf
  -- the union of the image filtration is the kernel of `g`
  have hrange : (⨆ m, genFiltration k D.b (f '' finGenSet B X) m) =
      LinearMap.ker (g.restrictScalars k) := by
    have h1 : ∀ m, genFiltration k D.b (f '' finGenSet B X) m =
        (genFiltration k D.b (finGenSet B X) m).map (f.restrictScalars k) := fun m =>
      (map_genFiltration f _ m).symm
    rw [iSup_congr h1, ← Submodule.map_iSup, iSup_genFiltration D.b_w D.surj hspanX,
      Submodule.map_top]
    exact ((LinearMap.exact_iff (f := f.restrictScalars k) (g := g.restrictScalars k)).mp
      hfg).symm
  have hcmp := eventually_even_finrank_inf_iff D hk hs
    (genFiltration k D.b (f '' finGenSet B X)) (genFiltration_mono D.b_w _)
    (fun j n x hx => smul_mem_genFiltration j hx)
  rw [hrange] at hcmp
  have eX := exists_eventually_finrank_genFiltration_pow_two (k := k) D.b hsX
  have eZ := exists_eventually_finrank_genFiltration_pow_two (k := k) D.b hsZ
  rw [eulerCharAux_eq D hk Y hs hspan, eulerCharAux_eq D hk X hsX hspanX,
    eulerCharAux_eq D hk Z hsZ hspanZ,
    ← evenLimit_add (f := fun n => finrank k (genFiltration k D.b (finGenSet B X) n))
      (g := fun n => finrank k (genFiltration k D.b (g '' s) n)) eX eZ]
  refine (evenLimit_eq_of_eventually
    (f := fun n => finrank k (genFiltration k D.b (finGenSet B X) n) +
      finrank k (genFiltration k D.b (g '' s) n))
    (g := fun n => finrank k (genFiltration k D.b s n))
    (exists_eventually_finrank_genFiltration_pow_two (k := k) D.b hs) ?_).symm
  filter_upwards [hcmp] with n hn
  have := finiteDimensional_genFiltration (k := k) (b := D.b) hs n
  rw [inf_eq_right.mpr (genFiltration_mono_set hsub n)] at hn
  have h1 : finrank k (genFiltration k D.b (f '' finGenSet B X) n) =
      finrank k (genFiltration k D.b (finGenSet B X) n) := by
    rw [← map_genFiltration f _ n]
    exact (Submodule.equivMapOfInjective _ hfk _).finrank_eq.symm
  rw [h1] at hn
  have h2 := finrank_eq_finrank_map_add_finrank_inf_ker (g.restrictScalars k)
    (genFiltration k D.b s n)
  rw [map_genFiltration g s n] at h2
  change ((finrank k (genFiltration k D.b (finGenSet B X) n) +
      finrank k (genFiltration k D.b (g '' s) n) : ℕ) : ZMod 2) =
    (finrank k (genFiltration k D.b s n) : ZMod 2)
  rw [h2, Nat.cast_add, Nat.cast_add, natCast_eq_of_even_iff hn, add_comm]

/-- **The mod-two Euler characteristic** on modules over a `k`-algebra with `CircleData`. -/
noncomputable def eulerCharModTwoOf : ModTwoInvariant B where
  toFun X _ _ := eulerCharAux D X
  congr' e := eulerCharAux_congr D hk e
  prod' X Y _ _ _ _ hX hY := by
    have := hX
    have := hY
    let : Module k X := Module.compHom X (algebraMap k B)
    let : Module k Y := Module.compHom Y (algebraMap k B)
    have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower k B Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact eulerCharAux_shortExact D hk (LinearMap.inl B X Y) (LinearMap.snd B X Y)
      LinearMap.inl_injective Function.Exact.inl_snd LinearMap.snd_surjective
  shortExact' X Y Z _ _ _ _ _ _ hX hY hZ f g hf hfg hg := by
    have := hX
    have := hY
    have := hZ
    let : Module k X := Module.compHom X (algebraMap k B)
    let : Module k Y := Module.compHom Y (algebraMap k B)
    let : Module k Z := Module.compHom Z (algebraMap k B)
    have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower k B Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower k B Z := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact eulerCharAux_shortExact D hk f g hf hfg hg

theorem eulerCharModTwoOf_apply (X : Type u) [AddCommGroup X] [Module B X] :
    (eulerCharModTwoOf D hk).toFun X = eulerCharAux D X :=
  rfl

end Invariant

/-! ### The torus -/

/-- The index of `u_i` among the generators `u_0, v_0, …, u_{r-1}, v_{r-1}, 1`. -/
def torusU (r : ℕ) (i : Fin r) : Fin (r * 2 + 1) :=
  (finProdFinEquiv (i, 0)).castSucc

/-- The index of `v_i` among the generators `u_0, v_0, …, u_{r-1}, v_{r-1}, 1`. -/
def torusV (r : ℕ) (i : Fin r) : Fin (r * 2 + 1) :=
  (finProdFinEquiv (i, 1)).castSucc

/-- The generators `u_0, v_0, …, u_{r-1}, v_{r-1}, 1` of `torus (Fin r)`. -/
noncomputable def torusGen (r : ℕ) (j : Fin (r * 2 + 1)) : torus (Fin r) :=
  Fin.lastCases (motive := fun _ => torus (Fin r)) 1
    (fun i => mkTorus (Fin r) (MvPolynomial.X (finProdFinEquiv.symm i))) j

theorem torusGen_last (r : ℕ) : torusGen r (Fin.last (r * 2)) = 1 := by
  unfold torusGen
  exact Fin.lastCases_last

theorem torusGen_castSucc (r : ℕ) (p : Fin r × Fin 2) :
    torusGen r (finProdFinEquiv p).castSucc =
      Ideal.Quotient.mk (relIdeal (Fin r)) (MvPolynomial.X p) := by
  unfold torusGen
  rw [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  rfl

theorem torusGen_torusU (r : ℕ) (i : Fin r) : torusGen r (torusU r i) = u i :=
  torusGen_castSucc r (i, 0)

theorem torusGen_torusV (r : ℕ) (i : Fin r) : torusGen r (torusV r i) = v i :=
  torusGen_castSucc r (i, 1)

/-- The generators `1, u_i, v_i` of `torus (Fin r)` as a `CircleData`. -/
noncomputable def torusData (r : ℕ) : CircleData ℚ (torus (Fin r)) where
  d := r * 2 + 1
  b := torusGen r
  r := r
  u := torusU r
  v := torusV r
  w := Fin.last (r * 2)
  b_w := torusGen_last r
  b_other j hj := by
    induction j using Fin.lastCases with
    | last => exact torusGen_last r
    | cast j =>
      exfalso
      have hj' : j = finProdFinEquiv (finProdFinEquiv.symm j) :=
        (Equiv.apply_symm_apply _ _).symm
      rcases hc : finProdFinEquiv.symm j with ⟨i, c⟩
      rw [hc] at hj'
      have hc2 : c = 0 ∨ c = 1 := by
        rcases c with ⟨c, hc'⟩
        interval_cases c
        · left
          rfl
        · right
          rfl
      rcases hc2 with rfl | rfl
      · exact (hj i).1 (congrArg Fin.castSucc hj')
      · exact (hj i).2 (congrArg Fin.castSucc hj')
  b_sq i := by
    change torusGen r (torusU r i) * torusGen r (torusU r i) +
      torusGen r (torusV r i) * torusGen r (torusV r i) = 1
    rw [torusGen_torusU, torusGen_torusV, ← pow_two, ← pow_two]
    exact u_sq_add_v_sq i
  surj := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨MvPolynomial.rename (fun q : Fin r × Fin 2 => (finProdFinEquiv q).castSucc) p, ?_⟩
    change MvPolynomial.aeval (torusGen r)
      (MvPolynomial.rename (fun q : Fin r × Fin 2 => (finProdFinEquiv q).castSucc) p) =
        Ideal.Quotient.mk (relIdeal (Fin r)) p
    rw [MvPolynomial.aeval_rename]
    have hfun : torusGen r ∘ (fun q : Fin r × Fin 2 => (finProdFinEquiv q).castSucc) =
        (mkTorus (Fin r)) ∘ MvPolynomial.X := by
      funext q
      exact torusGen_castSucc r q
    rw [hfun, ← MvPolynomial.aeval_unique]
    rfl

/-- **The mod-two Euler characteristic** of modules over `torus (Fin r)`: for a finite module
`M` with a good filtration `M_d` (by total degree in the `u_i, v_i`), the constant coefficient
modulo two of the Hilbert polynomial of `d ↦ dim_ℚ M_d`. -/
noncomputable def eulerCharModTwo (r : ℕ) : ModTwoInvariant (torus (Fin r)) :=
  eulerCharModTwoOf (torusData r) not_isSquare_neg_one_rat

end Stacks.Examples.CircleTorus


end Worker3EulerSource33


namespace Stacks.Examples.CircleTorus

theorem disproof_with_concrete_eulerCharacter : ¬ (type_of% @OMA.S_mo_155224.main) := by
  apply disproof_of_eulerCharacter
  intro r
  refine ⟨eulerCharModTwo r, ?_⟩
  intro X _ _ _ _ _
  exact eulerCharAux_eq_finrank (torusData r) not_isSquare_neg_one_rat X

end Stacks.Examples.CircleTorus

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155224.main) :=
  Stacks.Examples.CircleTorus.disproof_with_concrete_eulerCharacter
