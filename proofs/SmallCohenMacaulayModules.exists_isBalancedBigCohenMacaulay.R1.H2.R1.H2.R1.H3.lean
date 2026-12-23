import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.MixedBcm)
-- Credit: @Oceanswave

/-!
# Mixed-Characteristic Modification Non-Collapse from Conductor Denominator Clearing

Proof of Stage 3 (`H3`) of mixed-characteristic balanced big Cohen-Macaulay modules:
given `A = MvPowerSeries (Fin m) (WittVector p k)`, an `A`-algebra `R₁` via `φ : A →+* R₁`,
a nonzero `g : A`, and a `p`-completely faithfully flat `A`-algebra `B₀` on which
`(p, X_0, ..., X_{m-1})` is weakly regular and `p * g` is regular, admitting for every `r ≥ 1`
a `p^r`-th root `π_r` of `u_pg * (p * g)` clearing all denominators of a ring homomorphism
`ψ₀ : R₁ →+* Localization.Away (p * g)` extending `A → B₀`, Hochster's iterated algebra
modification `ColimMod R₁ x_R₁ R₁` does not collapse modulo `(p, φ(X_0), ..., φ(X_{m-1}))`.
Hence `ColimMod R₁ x_R₁ R₁` is an `R₁`-algebra on which `(p, φ(X_0), ..., φ(X_{m-1}))` is regular.
-/

namespace MixedBcmH3

universe u v

open RingTheory.Sequence

namespace AlgebraModification

section Helpers

variable {R : Type u} [CommRing R]

/-- Elements of `Ideal.ofList ys • ⊤` inside an `R`-algebra `B` are `B`-linear combinations of the
entries of `ys`. -/
theorem mem_ofList_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (ys : List R) (b : B) :
    b ∈ (Ideal.ofList ys • (⊤ : Submodule R B)) ↔
      ∃ r : Fin ys.length → B, b = ∑ j : Fin ys.length, algebraMap R B ys[j] * r j := by
  rw [Ideal.smul_top_eq_map]
  change b ∈ Ideal.map (algebraMap R B) (Ideal.ofList ys) ↔ _
  rw [Ideal.map_ofList, Ideal.ofList]
  have hset : {r | r ∈ ys.map (algebraMap R B)} =
      Set.range (fun j : Fin ys.length ↦ algebraMap R B ys[j]) := by
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ys[j], List.getElem_mem j.isLt, rfl⟩
  rw [hset, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- Variant of `mem_ofList_smul_top_iff` for `ys.take k`. -/
theorem mem_ofList_take_smul_top_iff {B : Type v} [CommRing B] [Algebra R B]
    (x : List R) (k : Fin x.length) (b : B) :
    b ∈ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R B)) ↔
      ∃ r : Fin k.val → B,
        b = ∑ j : Fin k.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
  have hlen : (x.take k.val).length = k.val := List.length_take_of_le (le_of_lt k.isLt)
  let e : Fin (x.take k.val).length ≃ Fin k.val := Fin.castOrderIso hlen |>.toEquiv
  rw [mem_ofList_smul_top_iff]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨fun j ↦ r (e.symm j), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).trans rfl
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    simp only [Equiv.symm_apply_apply, heq]
  · rintro ⟨r, rfl⟩
    refine ⟨fun i ↦ r (e i), ?_⟩
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have heq : (x.take k.val)[i] = x.get ⟨(e i).val, lt_trans (e i).isLt k.isLt⟩ := by
      simp [e, List.getElem_take]
    rw [heq]

/-- A list `x : List R` is weakly regular on an `R`-algebra `C` iff every syzygy
`x[k] * a = ∑ j < k, x[j] * r j` has `a ∈ (x.take k) • C`. -/
theorem isWeaklyRegular_iff_syzygy {C : Type v} [CommRing C] [Algebra R C] (x : List R) :
    IsWeaklyRegular C x ↔
      ∀ (k : Fin x.length) (a : C) (r : Fin k.val → C),
        algebraMap R C x[k] * a =
          ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j →
        ∃ q : Fin k.val → C,
          a = ∑ j : Fin k.val, algebraMap R C (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * q j := by
  rw [isWeaklyRegular_iff_Fin]
  constructor
  · intro h k a r hrel
    have hsmul : x[k] • (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Algebra.smul_def (A := C), hrel]
      exact (mem_ofList_take_smul_top_iff x k _).mpr ⟨r, rfl⟩
    have ha0 : (Submodule.Quotient.mk a :
        C ⧸ (Ideal.ofList (x.take k.val) • (⊤ : Submodule R C))) = 0 :=
      @h k _ 0 (by simpa only [smul_zero] using hsmul)
    rw [Submodule.Quotient.mk_eq_zero] at ha0
    exact (mem_ofList_take_smul_top_iff x k a).mp ha0
  · intro h k q₁ q₂ hq
    have hdiff : x[k] • (q₁ - q₂) = 0 := by
      dsimp only at hq
      rw [smul_sub, hq, sub_self]
    apply sub_eq_zero.mp
    induction hqd : q₁ - q₂ using Submodule.Quotient.induction_on with | H a =>
    rw [hqd, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Algebra.smul_def (A := C), mem_ofList_take_smul_top_iff] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    obtain ⟨q', hq'⟩ := h k a r hr
    rw [Submodule.Quotient.mk_eq_zero, mem_ofList_take_smul_top_iff]
    exact ⟨q', hq'⟩

end Helpers

/- ### Simultaneous One-Step Modification and Colimit -/

section ModificationColimit

/-- A syzygy relation `x[idx] * elem = ∑ j < idx, x[j] * coeffs j` inside an `R`-algebra `B`. -/
structure BadRel (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] where
  /-- Index `idx` where regularity fails. -/
  idx : Fin x.length
  /-- Element `elem` killed modulo previous entries of `x`. -/
  elem : B
  /-- Coefficients witnessing `x[idx] * elem ∈ (x.take idx) • B`. -/
  coeffs : Fin idx.val → B
  /-- The syzygy equation in `B`. -/
  rel : algebraMap R B x[idx] * elem =
    ∑ j : Fin idx.val, algebraMap R B (x.get ⟨j.val, lt_trans j.isLt idx.isLt⟩) * coeffs j

/-- Universal modification polynomial for a `BadRel`. -/
noncomputable def badRelPoly {R : Type u} [CommRing R] (x : List R)
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  MvPolynomial.C b.elem -
    ∑ j : Fin b.idx.val,
      MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩)) *
        MvPolynomial.X ⟨b, j⟩

/-- Defining ideal of the simultaneous one-step algebra modification of `B` relative to `x`. -/
noncomputable def allModIdeal (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Ideal (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  Ideal.span (Set.range (badRelPoly x (B := B)))

/-- Simultaneous one-step Hochster algebra modification of `B`, remaining in `Type u`. -/
abbrev AllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : Type u :=
  MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B ⧸ allModIdeal R x B

/-- Canonical `B`-algebra map `B →ₐ[R] AllMod R x B`. -/
noncomputable def toAllMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] : B →ₐ[R] AllMod R x B :=
  (Ideal.Quotient.mkₐ R (allModIdeal R x B)).comp
    (IsScalarTower.toAlgHom R B (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B))

lemma toAllMod_apply {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (a : B) :
    toAllMod R x B a = Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C a) := rfl

lemma toAllMod_badRel_mem {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] (b : BadRel R x B) :
    ∃ y : Fin b.idx.val → AllMod R x B,
      toAllMod R x B b.elem =
        ∑ j : Fin b.idx.val,
          algebraMap R (AllMod R x B) (x.get ⟨j.val, lt_trans j.isLt b.idx.isLt⟩) * y j := by
  refine ⟨fun j ↦ Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.X ⟨b, j⟩), ?_⟩
  have hmem : badRelPoly x b ∈ allModIdeal R x B := Ideal.subset_span ⟨b, rfl⟩
  have h0 : Ideal.Quotient.mk (allModIdeal R x B) (badRelPoly x b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [badRelPoly, map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, ← toAllMod_apply, AlgHom.commutes]

/-- Single-step helper packing `AllMod R x B` with its ring and `R`-algebra instances. -/
noncomputable def nextIterMod (R : Type u) [CommRing R] (x : List R)
    (B : Type u) [CommRing B] [Algebra R B] :
    Σ (B' : Type u), Σ' (_ : CommRing B'), Algebra R B' :=
  ⟨AllMod R x B, ⟨inferInstance, inferInstance⟩⟩

/-- Recursive tower of simultaneous algebra modifications `B_n` over `B₀`. -/
noncomputable def IterModData (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    ℕ → Σ (B : Type u), Σ' (_ : CommRing B), Algebra R B
  | 0 => ⟨B₀, ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
    let prev := IterModData R x B₀ n
    @nextIterMod R _ x prev.1 prev.2.1 prev.2.2

/-- Carrier ring at stage `n` of the iterated modification tower. -/
abbrev IterModRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) : Type u :=
  (IterModData R x B₀ n).1

noncomputable instance iterModCommRing (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    CommRing (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.1

noncomputable instance iterModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    Algebra R (IterModRing R x B₀ n) :=
  (IterModData R x B₀ n).2.2

/-- Single transition map `IterModRing n →ₐ[R] IterModRing (n + 1)`. -/
noncomputable def iterModStep (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + 1) :=
  @toAllMod R _ x (IterModRing R x B₀ n) (iterModCommRing R x B₀ n)
    (iterModAlgebra R x B₀ n)

/-- Transition map shifted by `k` steps `IterModRing n →ₐ[R] IterModRing (n + k)`. -/
noncomputable def iterModShift (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) :
    ∀ k : ℕ, IterModRing R x B₀ n →ₐ[R] IterModRing R x B₀ (n + k)
  | 0 => AlgHom.id R _
  | k + 1 => (iterModStep R x B₀ (n + k)).comp (iterModShift R x B₀ n k)

/-- General transition map `IterModRing m →ₐ[R] IterModRing n` for `m ≤ n`. -/
noncomputable def iterModTrans (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {m n : ℕ} (h : m ≤ n) :
    IterModRing R x B₀ m →ₐ[R] IterModRing R x B₀ n :=
  (Nat.add_sub_of_le h) ▸ iterModShift R x B₀ m (n - m)

private lemma iterModStep_cast (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] {u v : ℕ} (h : u = v)
    (z : IterModRing R x B₀ u) :
    iterModStep R x B₀ v (h ▸ z) = congrArg (· + 1) h ▸ iterModStep R x B₀ u z := by
  subst h; rfl

private lemma iterModShift_add (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m a b : ℕ) (z : IterModRing R x B₀ m) :
    iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z) =
      (Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z := by
  induction b with
  | zero => simp [iterModShift]
  | succ b ih =>
    calc iterModShift R x B₀ (m + a) (b + 1) (iterModShift R x B₀ m a z)
        = iterModStep R x B₀ (m + a + b)
            (iterModShift R x B₀ (m + a) b (iterModShift R x B₀ m a z)) := rfl
      _ = iterModStep R x B₀ (m + a + b)
            ((Nat.add_assoc m a b) ▸ iterModShift R x B₀ m (a + b) z) := by rw [ih]
      _ = (Nat.add_assoc m a (b + 1)) ▸
            iterModStep R x B₀ (m + (a + b)) (iterModShift R x B₀ m (a + b) z) :=
            (iterModStep_cast R x B₀ (Nat.add_assoc m a b).symm _).symm ▸ rfl
      _ = (Nat.add_assoc m a (b + 1)) ▸ iterModShift R x B₀ m (a + b + 1) z := rfl

private lemma iterModShift_cast {R : Type u} [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (m d : ℕ) {k : ℕ} (hk : m + d = k)
    (z : IterModRing R x B₀ m) :
    (hk ▸ iterModShift R x B₀ m d) z = hk ▸ (iterModShift R x B₀ m d z) := by
  subst hk; rfl

private lemma iterModTrans_succ (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] (n : ℕ) (z : IterModRing R x B₀ n) :
    iterModTrans R x B₀ (Nat.le_succ n) z = iterModStep R x B₀ n z := by
  have h : ∀ (d : ℕ) (hd : n + d = n + 1),
      (hd ▸ iterModShift R x B₀ n d) z = iterModStep R x B₀ n z := by
    intro d hd
    obtain rfl : d = 1 := by omega
    rfl
  exact h ((n + 1) - n) (Nat.add_sub_of_le (Nat.le_succ n))

instance iterModDirectedSystem (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    DirectedSystem (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) where
  map_self m z := by
    change ((Nat.add_sub_of_le (le_refl m)) ▸ iterModShift R x B₀ m (m - m)) z = z
    have haux : ∀ (d : ℕ) (hd : m + d = m), (hd ▸ iterModShift R x B₀ m d) z = z := by
      intro d hd
      obtain rfl : d = 0 := by omega
      rfl
    exact haux (m - m) (Nat.add_sub_of_le (le_refl m))
  map_map {k n m} hmn hnk z := by
    have hmk : m ≤ k := le_trans hmn hnk
    change ((Nat.add_sub_of_le hnk ▸ iterModShift R x B₀ n (k - n))
      ((Nat.add_sub_of_le hmn ▸ iterModShift R x B₀ m (n - m)) z)) =
      (Nat.add_sub_of_le hmk ▸ iterModShift R x B₀ m (k - m)) z
    have haux : ∀ (d₁ d₂ d₃ : ℕ) (h₁ : m + d₁ = n) (h₂ : n + d₂ = k) (h₃ : m + d₃ = k),
        ((h₂ ▸ iterModShift R x B₀ n d₂) ((h₁ ▸ iterModShift R x B₀ m d₁) z)) =
          (h₃ ▸ iterModShift R x B₀ m d₃) z := by
      intro d₁ d₂ d₃ h₁ h₂ h₃
      obtain rfl : d₃ = d₁ + d₂ := by omega
      subst h₁ h₂
      rw [iterModShift_add, iterModShift_cast]
    exact haux (n - m) (k - n) (k - m)
      (Nat.add_sub_of_le hmn) (Nat.add_sub_of_le hnk) (Nat.add_sub_of_le hmk)

/-- Hochster's colimit algebra modification `ColimMod R x B₀` in the same universe as `B₀`. -/
abbrev ColimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Type u :=
  Ring.DirectLimit (IterModRing R x B₀) (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom)

/-- Canonical `R`-algebra structure on `ColimMod R x B₀`. -/
noncomputable abbrev colimModAlgebra (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] : Algebra R (ColimMod R x B₀) :=
  ((Ring.DirectLimit.of (IterModRing R x B₀)
      (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) 0).comp
    (algebraMap R B₀)).toAlgebra

lemma colimMod_of_algebraMap {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (n : ℕ) (r : R) :
    let _ := colimModAlgebra R x B₀
    Ring.DirectLimit.of (IterModRing R x B₀)
        (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (algebraMap R (IterModRing R x B₀ n) r) =
      algebraMap R (ColimMod R x B₀) r := by
  let _ := colimModAlgebra R x B₀
  have h0n : 0 ≤ n := Nat.zero_le n
  calc Ring.DirectLimit.of _ _ n (algebraMap R (IterModRing R x B₀ n) r)
      = Ring.DirectLimit.of _ _ n
          (iterModTrans R x B₀ h0n (algebraMap R (IterModRing R x B₀ 0) r)) := by
          rw [(iterModTrans R x B₀ h0n).commutes]
    _ = Ring.DirectLimit.of _ _ 0 (algebraMap R (IterModRing R x B₀ 0) r) :=
          Ring.DirectLimit.of_f (G := IterModRing R x B₀)
            (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h0n _
    _ = algebraMap R (ColimMod R x B₀) r := rfl

/-- Any finite tuple of elements in `ColimMod R x B₀` lifts to a single finite stage `n`. -/
lemma colimMod_exists_common_stage {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ {l : ℕ} (z : Fin l → ColimMod R x B₀),
      ∃ (n : ℕ) (y : Fin l → IterModRing R x B₀ n),
        ∀ a : Fin l,
          Ring.DirectLimit.of (IterModRing R x B₀)
            (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n (y a) = z a
  | 0, _ => ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, z => by
    obtain ⟨n₁, y₁, hy₁⟩ := colimMod_exists_common_stage (fun a : Fin l ↦ z a.castSucc)
    obtain ⟨n₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (z (Fin.last l))
    let k := max n₁ n₂
    have h₁k : n₁ ≤ k := le_max_left _ _
    have h₂k : n₂ ≤ k := le_max_right _ _
    refine ⟨k, Fin.snoc (fun a ↦ iterModTrans R x B₀ h₁k (y₁ a))
      (iterModTrans R x B₀ h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
        (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) h₁k (y₁ b)).trans (hy₁ b)

/-- `x` is weakly regular on the colimit modification algebra `ColimMod R x B₀`. -/
theorem isWeaklyRegular_colimMod (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    IsWeaklyRegular (ColimMod R x B₀) x := by
  let _ := colimModAlgebra R x B₀
  rw [isWeaklyRegular_iff_syzygy]
  intro k a r hrel
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  obtain ⟨n₁, a₁, ha₁⟩ := Ring.DirectLimit.exists_of a
  obtain ⟨n₂, r₂, hr₂⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let n₀ := max n₁ n₂
  let a₀ := iterModTrans R x B₀ (le_max_left n₁ n₂) a₁
  let r₀ := fun j ↦ iterModTrans R x B₀ (le_max_right n₁ n₂) (r₂ j)
  have ha₀ : ofC n₀ a₀ = a :=
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_left n₁ n₂) a₁).trans ha₁
  have hr₀ : ∀ j, ofC n₀ (r₀ j) = r j := fun j ↦
    (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (le_max_right n₁ n₂) (r₂ j)).trans
      (hr₂ j)
  have hzero : ofC n₀ (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
      ∑ j : Fin k.val,
        algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j) = 0 := by
    rw [map_sub, map_mul, map_sum, colimMod_of_algebraMap, ha₀]
    have hsum : (∑ j : Fin k.val, ofC n₀
        (algebraMap R _ (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * r j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hr₀]
    rw [hsum, hrel, sub_self]
  obtain ⟨n, hn₀, hdiff⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hnrel : algebraMap R (IterModRing R x B₀ n) x[k] * iterModTrans R x B₀ hn₀ a₀ =
      ∑ j : Fin k.val,
        algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
          iterModTrans R x B₀ hn₀ (r₀ j) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hn₀
        (algebraMap R (IterModRing R x B₀ n₀) x[k] * a₀ -
          ∑ j : Fin k.val,
            algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
              r₀ j) = 0 := hdiff
    rw [map_sub, map_mul, map_sum, (iterModTrans R x B₀ hn₀).commutes] at hmap
    have hsum : (∑ j : Fin k.val,
        iterModTrans R x B₀ hn₀
          (algebraMap R (IterModRing R x B₀ n₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            r₀ j)) =
        ∑ j : Fin k.val,
          algebraMap R (IterModRing R x B₀ n) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            iterModTrans R x B₀ hn₀ (r₀ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hn₀).commutes]
    rw [hsum] at hmap
    exact hmap
  let b : BadRel R x (IterModRing R x B₀ n) :=
    ⟨k, iterModTrans R x B₀ hn₀ a₀, fun j ↦ iterModTrans R x B₀ hn₀ (r₀ j), hnrel⟩
  obtain ⟨y, hy⟩ := toAllMod_badRel_mem b
  let φ : AllMod R x (IterModRing R x B₀ n) →+* ColimMod R x B₀ := ofC (n + 1)
  refine ⟨fun j ↦ φ (y j), ?_⟩
  have hof_succ : ofC n b.elem = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := by
    change ofC n b.elem = ofC (n + 1) (iterModStep R x B₀ n b.elem)
    rw [← iterModTrans_succ]
    exact (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
      (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) (Nat.le_succ n) b.elem).symm
  have hy_all : φ (toAllMod R x (IterModRing R x B₀ n) b.elem) =
      φ (∑ j : Fin k.val,
        algebraMap R (AllMod R x (IterModRing R x B₀ n))
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) :=
    congrArg φ hy
  calc a = ofC n₀ a₀ := ha₀.symm
    _ = ofC n b.elem :=
        (Ring.DirectLimit.of_f (G := IterModRing R x B₀)
          (f := fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) hn₀ a₀).symm
    _ = φ (toAllMod R x (IterModRing R x B₀ n) b.elem) := hof_succ
    _ = φ (∑ j : Fin k.val,
          algebraMap R (AllMod R x (IterModRing R x B₀ n))
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * y j) := hy_all
    _ = ∑ j : Fin k.val,
          algebraMap R (ColimMod R x B₀) (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) *
            φ (y j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        exact congrArg (· * φ (y j)) (colimMod_of_algebraMap (n + 1) _)

end ModificationColimit

/- ### Finite Modification Witnesses and Weighted Degrees -/

section ModWitnessSection

/-- Index type for variables added during the first `k` steps of a finite modification witness. -/
abbrev VarIdx {xLen len : ℕ} (idx : Fin len → Fin xLen) (k : ℕ) (hk : k ≤ len) : Type 0 :=
  Σ s : Fin k, Fin (idx ⟨s.val, lt_of_lt_of_le s.isLt hk⟩).val

/-- Inclusion of variables from prefix `s` to prefix `t` (`s ≤ t ≤ len`). -/
def varLift {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) :
    VarIdx idx s hs → VarIdx idx t ht :=
  fun ⟨u, j⟩ ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩

/-- A finite triangular modification witness showing `1 ∈ Ideal.ofList x • ⊤` in a finite sequence
of single algebra modifications starting at `B₀`. -/
structure ModWitness (R : Type u) [CommRing R] (x : List R)
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] where
  /-- Number of modification steps. -/
  len : ℕ
  /-- Index `idx t < x.length` for step `t`. -/
  idx : Fin len → Fin x.length
  /-- Polynomial representing the killed element `a_t` in variables `< t`. -/
  stepA : ∀ t : Fin len, MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Polynomials representing the syzygy coefficients `r_{t, j}` in variables `< t`. -/
  stepR : ∀ t : Fin len, Fin (idx t).val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Cofactors witnessing `x[idx t] * a_t - ∑ x[j] * r_{t,j} ∈ (rel_0, ..., rel_{t-1})`. -/
  stepH : ∀ t : Fin len, Fin t.val →
    MvPolynomial (VarIdx idx t.val (le_of_lt t.isLt)) B₀
  /-- Exactness of each syzygy modulo prior modification relations. -/
  stepEq : ∀ t : Fin len,
    MvPolynomial.C (algebraMap R B₀ x[idx t]) * stepA t -
      ∑ j : Fin (idx t).val,
        MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
          stepR t j =
      ∑ s : Fin t.val,
        stepH t s *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
                (le_of_lt s.isLt))
              (stepA ⟨s.val, lt_trans s.isLt t.isLt⟩) -
            ∑ j : Fin (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B₀
                    (x.get ⟨j.val, lt_trans j.isLt (idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)
  /-- Solution polynomials `solQ` expressing `1` as `∑ x_k * solQ_k` modulo all relations. -/
  solQ : Fin x.length → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Cofactors witnessing `1 - ∑ x_k * solQ_k ∈ (rel_0, ..., rel_{len-1})`. -/
  solK : Fin len → MvPolynomial (VarIdx idx len (le_refl len)) B₀
  /-- Exactness of `1 ∈ (x)` modulo the modification relations. -/
  solEq :
    (1 : MvPolynomial (VarIdx idx len (le_refl len)) B₀) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B₀ x[k]) * solQ k =
      ∑ t : Fin len,
        solK t *
          (MvPolynomial.rename
              (varLift idx (hs := le_of_lt t.isLt) (ht := le_refl len) (le_of_lt t.isLt))
              (stepA t) -
            ∑ j : Fin (idx t).val,
              MvPolynomial.C (algebraMap R B₀ (x.get ⟨j.val, lt_trans j.isLt (idx t).isLt⟩)) *
                MvPolynomial.X ⟨t, j⟩)

@[simp]
lemma varLift_apply {xLen len : ℕ} (idx : Fin len → Fin xLen) {s t : ℕ}
    {hs : s ≤ len} {ht : t ≤ len} (hst : s ≤ t) (u : Fin s)
    (j : Fin (idx ⟨u.val, lt_of_lt_of_le u.isLt hs⟩).val) :
    varLift idx (hs := hs) (ht := ht) hst ⟨u, j⟩ = ⟨⟨u.val, lt_of_lt_of_le u.isLt hst⟩, j⟩ := rfl

/-- Weighted degree of a monomial `α` with respect to stage weights `wt : ℕ → ℕ`. -/
def wdegMono {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) : ℕ :=
  α.sum fun v e ↦ wt v.1.val * e

lemma wdegMono_eq_sum {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} {hk : k ≤ len} (α : VarIdx idx k hk →₀ ℕ) :
    wdegMono wt α = α.sum fun v e ↦ e * wt v.1.val := by
  dsimp only [wdegMono]
  congr 1; funext v e; exact mul_comm _ _

/-- Weighted total degree of a multivariate polynomial over `B₀`. -/
noncomputable def wdegPoly {B₀ : Type u} [CommRing B₀] {xLen len : ℕ} {idx : Fin len → Fin xLen}
    (wt : ℕ → ℕ) {k : ℕ} {hk : k ≤ len} (P : MvPolynomial (VarIdx idx k hk) B₀) : ℕ :=
  P.support.sup (wdegMono wt)

lemma wdegPoly_rename_varLift_eq {B₀ : Type u} [CommRing B₀] {xLen len : ℕ}
    {idx : Fin len → Fin xLen} (wt₁ wt₂ : ℕ → ℕ) {k : ℕ} {hk : k ≤ len}
    (hwt : ∀ s < k, wt₁ s = wt₂ s) (P : MvPolynomial (VarIdx idx k hk) B₀) :
    wdegPoly wt₁ P = wdegPoly wt₂ P := by
  simp only [wdegPoly]
  congr 1
  ext α
  simp only [wdegMono]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [hwt v.1.val v.1.isLt]

/-- Combinatorial stage weights assigned recursively up to prefix `k`. -/
noncomputable def stepWtUpTo {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let wt := stepWtUpTo w k
    if hk : k < w.len then
      let t : Fin w.len := ⟨k, hk⟩
      let d := max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val))
      fun n ↦ if n = k then d + 1 else wt n
    else wt

lemma stepWtUpTo_succ_of_lt {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k : ℕ} (hk : k < w.len) :
    let wt := stepWtUpTo w k
    let t : Fin w.len := ⟨k, hk⟩
    stepWtUpTo w (k + 1) k =
      max (wdegPoly wt (w.stepA t))
        (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
          (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
  dsimp only [stepWtUpTo]
  simp [hk]

lemma stepWtUpTo_agree {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀)
    {k₁ k₂ s : ℕ} (h₁ : s < k₁) (h₂ : s < k₂) :
    stepWtUpTo w k₁ s = stepWtUpTo w k₂ s := by
  have hle : ∀ m k, k ≤ m → s < k → stepWtUpTo w k s = stepWtUpTo w m s := by
    intro m k hkm hsk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hk : k = m + 1
      · subst hk; rfl
      · have hle' : k ≤ m := by omega
        rw [ih hle']
        dsimp only [stepWtUpTo]
        split_ifs with hm
        · dsimp only
          simp [show s ≠ m by omega]
        · rfl
  exact (hle (max k₁ k₂) k₁ (le_max_left _ _) h₁).trans
    (hle (max k₁ k₂) k₂ (le_max_right _ _) h₂).symm

/-- Combinatorial weight of a `ModWitness`, independent of denominator-clearing data. -/
noncomputable def ModWitness.witnessWeight {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] (w : ModWitness R x B₀) : ℕ :=
  let wt := stepWtUpTo w w.len
  max (Finset.univ.sup fun k : Fin x.length ↦ wdegPoly wt (w.solQ k))
    (Finset.univ.sup fun t : Fin w.len ↦ wdegPoly wt (w.solK t) + wt t.val)

end ModWitnessSection

/- ### Witness Extraction from `ColimMod` -/

section WitnessExtraction

private lemma exists_finset_badRel_eq {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    {g : MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B}
    (hg : Ideal.Quotient.mk (allModIdeal R x B) g = 0) :
    ∃ (F : Finset (BadRel R x B))
      (c : BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B),
      g = ∑ b ∈ F, c b * badRelPoly x b := by
  classical
  have hg' : g ∈ allModIdeal R x B := Ideal.Quotient.eq_zero_iff_mem.mp hg
  change g ∈ Ideal.span (Set.range (badRelPoly x (B := B))) at hg'
  rw [Ideal.span, Submodule.mem_span_set] at hg'
  obtain ⟨c, hc_supp, hc_sum⟩ := hg'
  let bFn : c.support → BadRel R x B := fun f ↦ Classical.choose (hc_supp f.2)
  have hbFn : ∀ f : c.support, badRelPoly x (bFn f) = f.1 :=
    fun f ↦ Classical.choose_spec (hc_supp f.2)
  refine ⟨Finset.univ.image bFn, fun r ↦ ∑ f : c.support with bFn f = r, c f.1, ?_⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image bFn) (g := bFn)
    (fun f _ ↦ Finset.mem_image_of_mem bFn (Finset.mem_univ f))
    (fun f ↦ c f.1 * badRelPoly x (bFn f))
  have horig : (∑ f : c.support, c f.1 * badRelPoly x (bFn f)) = g := by
    rw [← hc_sum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hbFn f, smul_eq_mul]
  rw [← horig, ← hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [(Finset.mem_filter.mp hf).2]

private lemma eq_sum_mul_C_of_coeff_eq {σ : Type} {P : Type u} [CommRing P]
    {ι : Type u} [DecidableEq ι] (S : Finset ι) (Q : MvPolynomial σ P)
    (F : (σ →₀ ℕ) → Finset ι) (c : (σ →₀ ℕ) → ι → P) (f : ι → P)
    (hF : ∀ α ∈ Q.support, F α ⊆ S)
    (hc : ∀ α ∈ Q.support, Q.coeff α = ∑ b ∈ F α, c α b * f b) :
    Q = ∑ b ∈ S,
      (∑ α ∈ Q.support, if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  have h1 : ∀ α ∈ Q.support, MvPolynomial.monomial α (Q.coeff α) =
      ∑ b ∈ S, (if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
    intro α hα
    rw [hc α hα, map_sum]
    conv_lhs => rw [← Finset.inter_eq_right.mpr (hF α hα), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ F α
    · simp only [hb, ↓reduceIte, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
        add_zero]
    · simp [hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial σ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  ∑ α ∈ Q.support,
    MvPolynomial.monomial α (Classical.choose (Ideal.Quotient.mk_surjective (Q.coeff α)))

private lemma map_liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (liftPolyAllMod Q) = Q := by
  classical
  rw [liftPolyAllMod, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum Q]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial, Classical.choose_spec (Ideal.Quotient.mk_surjective (Q.coeff α))]

section LiftHelpers

variable {R : Type u} [CommRing R] {x : List R} {B : Type u} [CommRing B] [Algebra R B]

private lemma algebraMap_allMod_eq_mk_C (r : R) :
    algebraMap R (AllMod R x B) r =
      Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C (algebraMap R B r)) := by
  rw [← toAllMod_apply, AlgHom.commutes]

private noncomputable def diffStep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len) :
    MvPolynomial (VarIdx w.idx t.val (le_of_lt t.isLt))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  MvPolynomial.C (MvPolynomial.C (algebraMap R B x[w.idx t])) * liftPolyAllMod (w.stepA t) -
    ∑ j : Fin (w.idx t).val,
      MvPolynomial.C
          (MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
        liftPolyAllMod (w.stepR t j) -
    ∑ s : Fin t.val,
      liftPolyAllMod (w.stepH t s) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
              (le_of_lt s.isLt))
            (liftPolyAllMod (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
          ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B
                    (x.get ⟨j.val, lt_trans j.isLt
                      (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩))) *
              MvPolynomial.X ⟨s, j⟩)

private lemma diffStep_coeff_eq_zero (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffStep w t).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffStep w t) = 0 := by
    simp only [diffStep, map_sub, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.map_rename, map_liftPolyAllMod, ← algebraMap_allMod_eq_mk_C]
    rw [w.stepEq t, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def diffSol (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (VarIdx w.idx w.len (le_refl w.len))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  (1 : MvPolynomial _ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) -
    ∑ k : Fin x.length,
      MvPolynomial.C (MvPolynomial.C (algebraMap R B x[k])) * liftPolyAllMod (w.solQ k) -
    ∑ t : Fin w.len,
      liftPolyAllMod (w.solK t) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (liftPolyAllMod (w.stepA t)) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
              MvPolynomial.X ⟨t, j⟩)

private lemma diffSol_coeff_eq_zero (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffSol w).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffSol w) = 0 := by
    simp only [diffSol, map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.map_rename, map_liftPolyAllMod,
      ← algebraMap_allMod_eq_mk_C]
    rw [w.solEq, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def liftFstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α))

private noncomputable def liftCstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private lemma liftStep_rep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    (diffStep w t).coeff α = ∑ b ∈ liftFstep w t α, liftCstep w t α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private noncomputable def liftFsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α))

private noncomputable def liftCsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private lemma liftSol_rep (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    (diffSol w).coeff α = ∑ b ∈ liftFsol w α, liftCsol w α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private noncomputable def liftS (w : ModWitness R x (AllMod R x B)) : Finset (BadRel R x B) :=
  let _ := Classical.decEq (BadRel R x B)
  (Finset.univ.biUnion fun t : Fin w.len ↦ (diffStep w t).support.biUnion (liftFstep w t)) ∪
    (diffSol w).support.biUnion (liftFsol w)

private noncomputable def liftM (w : ModWitness R x (AllMod R x B)) : ℕ :=
  (liftS w).card

private noncomputable def liftE (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w) ≃ liftS w :=
  (liftS w).equivFin.symm

private noncomputable def liftIdx (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w + w.len) → Fin x.length := fun i ↦
  if hi : i.val < liftM w then ((liftE w) ⟨i.val, hi⟩).1.idx
  else w.idx ⟨i.val - liftM w, by omega⟩

private lemma liftIdx_lt (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w)) :
    liftIdx w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      ((liftE w) i).1.idx := by
  simp only [liftIdx, i.isLt, dite_true]

private lemma liftIdx_ge (w : ModWitness R x (AllMod R x B)) {i : ℕ}
    (hi : i < liftM w + w.len) (him : ¬ i < liftM w) :
    liftIdx w ⟨i, hi⟩ = w.idx ⟨i - liftM w, by omega⟩ := by
  simp only [liftIdx, him, dite_false]

private noncomputable def liftEv (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B →+*
      MvPolynomial (VarIdx (liftIdx w) (liftM w) (Nat.le_add_right _ _)) B := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    if hv : v.1 ∈ liftS w then
      let i₀ : Fin (liftM w) := (liftE w).symm ⟨v.1, hv⟩
      have hidx : v.1.idx =
          liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ := by
        have he0 : ((liftE w) i₀).1 = v.1 :=
          congrArg Subtype.val ((liftE w).apply_symm_apply ⟨v.1, hv⟩)
        rw [liftIdx_lt w i₀, he0]
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩, Fin.cast (congrArg Fin.val hidx) v.2⟩
    else 0

private lemma liftEv_C (w : ModWitness R x (AllMod R x B)) (b : B) :
    liftEv w (MvPolynomial.C b) = MvPolynomial.C b := by
  dsimp only [liftEv]
  exact MvPolynomial.eval₂_C _ _ b

private lemma liftEv_X (w : ModWitness R x (AllMod R x B)) (i₀ : Fin (liftM w))
    (j : Fin ((liftE w) i₀).1.idx.val) :
    liftEv w (MvPolynomial.X ⟨((liftE w) i₀).1, j⟩) =
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩,
        Fin.cast (congrArg Fin.val (liftIdx_lt w i₀).symm) j⟩ := by
  dsimp only [liftEv]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  simp only [((liftE w) i₀).2, dite_true]
  congr 1
  refine Sigma.ext (Fin.ext (congrArg Fin.val ((liftE w).symm_apply_apply i₀))) ?_
  refine (Fin.heq_ext_iff ?_).mpr rfl
  exact congrArg Fin.val (congrArg (fun k : Fin (liftM w) ↦
    liftIdx w ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
    ((liftE w).symm_apply_apply i₀))

private noncomputable def liftPhi (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) :
    MvPolynomial (VarIdx w.idx k hk)
        (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) →+*
      MvPolynomial (VarIdx (liftIdx w) n hn) B :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) (by omega))).toRingHom.comp
      (liftEv w))
    fun ⟨u, j⟩ ↦
      have hmu : liftM w + u.val < liftM w + w.len := by have := u.isLt; omega
      have hidx : w.idx ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ =
          liftIdx w ⟨liftM w + u.val, hmu⟩ := by
        rw [liftIdx_ge w hmu (by omega)]
        congr 1
        ext
        dsimp only
        omega
      MvPolynomial.X ⟨⟨liftM w + u.val, by have := u.isLt; omega⟩,
        Fin.cast (congrArg Fin.val hidx) j⟩

private lemma liftPhi_C_alg (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) (r : R) :
    liftPhi w k n hk hn hmk (MvPolynomial.C (MvPolynomial.C (algebraMap R B r))) =
      MvPolynomial.C (algebraMap R B r) := by
  simp [liftPhi, liftEv_C]

private lemma liftPhi_rename (w : ModWitness R x (AllMod R x B))
    (s t n₁ n₂ : ℕ) (hs : s ≤ w.len) (ht : t ≤ w.len) (hst : s ≤ t)
    (hn₁ : n₁ ≤ liftM w + w.len) (hn₂ : n₂ ≤ liftM w + w.len) (hn₁₂ : n₁ ≤ n₂)
    (h1 : liftM w + s ≤ n₁) (h2 : liftM w + t ≤ n₂)
    (Q : MvPolynomial (VarIdx w.idx s hs)
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) :
    liftPhi w t n₂ ht hn₂ h2
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst) Q) =
      MvPolynomial.rename (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)
        (liftPhi w s n₁ hs hn₁ h1 Q) := by
  have hcomp :
      (liftPhi w t n₂ ht hn₂ h2).comp
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst)).toRingHom =
      (MvPolynomial.rename
        (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)).toRingHom.comp
        (liftPhi w s n₁ hs hn₁ h1) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        MvPolynomial.rename_rename]
      congr 1
    · rintro ⟨u, j⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.rename_X]
      rfl
  exact congrArg (fun φ : _ →+* _ ↦ φ Q) hcomp

private noncomputable def liftStepA (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).1.elem
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepA t))

private noncomputable def liftStepR (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (j : Fin (liftIdx w i).val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    have hidx : (liftIdx w i).val = ((liftE w) ⟨i.val, hi⟩).1.idx.val :=
      congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)
    MvPolynomial.C (((liftE w) ⟨i.val, hi⟩).1.coeffs (Fin.cast hidx j))
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hidx : (liftIdx w i).val = (w.idx t).val := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepR t (Fin.cast hidx j)))

private noncomputable def liftStepH (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (s : Fin i.val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B := by
  classical
  exact if hi : i.val < liftM w then 0
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    if hs : s.val < liftM w then
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (∑ α ∈ (diffStep w t).support,
          if ((liftE w) ⟨s.val, hs⟩).1 ∈ liftFstep w t α then
            MvPolynomial.monomial α (liftCstep w t α ((liftE w) ⟨s.val, hs⟩).1)
          else 0)
    else
      let u : Fin t.val := ⟨s.val - liftM w, by dsimp [t]; omega⟩
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (liftPolyAllMod (w.stepH t u))

private noncomputable def liftSolQ (w : ModWitness R x (AllMod R x B)) (k : Fin x.length) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B :=
  liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
    (liftPolyAllMod (w.solQ k))

private noncomputable def liftSolK (w : ModWitness R x (AllMod R x B))
    (s : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B := by
  classical
  exact if hs : s.val < liftM w then
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (∑ α ∈ (diffSol w).support,
        if ((liftE w) ⟨s.val, hs⟩).1 ∈ liftFsol w α then
          MvPolynomial.monomial α (liftCsol w α ((liftE w) ⟨s.val, hs⟩).1)
        else 0)
  else
    let t : Fin w.len := ⟨s.val - liftM w, by omega⟩
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (liftPolyAllMod (w.solK t))

private lemma liftRel_eval (w : ModWitness R x (AllMod R x B))
    (n : ℕ) (hn : n ≤ liftM w + w.len) (hm : liftM w ≤ n) (i₀ : Fin (liftM w)) :
    MvPolynomial.rename
        (varLift (liftIdx w)
          (hs := le_of_lt (Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn))
          (ht := hn) (le_of_lt (lt_of_lt_of_le i₀.isLt hm)))
        (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩) -
      ∑ j : Fin (liftIdx w ⟨i₀.val,
          Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (⟨⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩, j⟩ :
            VarIdx (liftIdx w) n hn) =
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) hm)
        (liftEv w (badRelPoly x ((liftE w) i₀).1)) := by
  have hi₀ : i₀.val < n := lt_of_lt_of_le i₀.isLt hm
  have hbad : badRelPoly x ((liftE w) i₀).1 =
      MvPolynomial.C ((liftE w) i₀).1.elem -
        ∑ j : Fin ((liftE w) i₀).1.idx.val,
          MvPolynomial.C (algebraMap R B
              (x.get ⟨j.val, lt_trans j.isLt ((liftE w) i₀).1.idx.isLt⟩)) *
            MvPolynomial.X ⟨((liftE w) i₀).1, j⟩ := rfl
  rw [hbad, map_sub, map_sum, liftEv_C, map_sub, map_sum, MvPolynomial.rename_C]
  have hstepA_i₀ :
      liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩ =
        MvPolynomial.C ((liftE w) i₀).1.elem := by
    simp only [liftStepA, i₀.isLt, dite_true]
  rw [hstepA_i₀, MvPolynomial.rename_C]
  congr 1
  let iso : Fin ((liftE w) i₀).1.idx.val ≃
      Fin (liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩).val :=
    Fin.castOrderIso (congrArg Fin.val (liftIdx_lt w i₀).symm) |>.toEquiv
  refine (Fintype.sum_equiv iso _ _ fun j ↦ ?_).symm
  rw [map_mul, map_mul, liftEv_C, MvPolynomial.rename_C, liftEv_X w i₀ j, MvPolynomial.rename_X]
  rfl

private lemma liftRel_eval_hi (w : ModWitness R x (AllMod R x B))
    (k n : ℕ) (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n)
    (u : Fin k) :
    let hu : liftM w + u.val < n := by have := u.isLt; omega
    let s : Fin n := ⟨liftM w + u.val, hu⟩
    let u' : Fin w.len := ⟨u.val, lt_of_lt_of_le u.isLt hk⟩
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := le_of_lt (lt_of_lt_of_le hu hn)) (ht := hn) (le_of_lt hu))
        (liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩) -
      ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val,
        MvPolynomial.C (σ := VarIdx (liftIdx w) n hn)
            (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (R := B) (⟨s, j⟩ : VarIdx (liftIdx w) n hn) =
    liftPhi w k n hk hn hmk
      (MvPolynomial.rename
          (varLift w.idx (hs := le_of_lt u'.isLt) (ht := hk) (le_of_lt u.isLt))
          (liftPolyAllMod (w.stepA u')) -
        ∑ j : Fin (w.idx u').val,
          MvPolynomial.C (σ := VarIdx w.idx k hk)
              (MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx u').isLt⟩))) *
            MvPolynomial.X (⟨u, j⟩ : VarIdx w.idx k hk)) := by
  intro hu s u'
  have hstepA_u : liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ =
      liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
        (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
    simp only [liftStepA, show ¬ liftM w + u.val < liftM w by omega, dite_false]
    have hval_eq : liftM w + u.val - liftM w = u.val := Nat.add_sub_cancel_left _ _
    have heq_step : ∀ (a : ℕ) (ha : a < w.len) (h1 : a ≤ w.len)
        (h2 : liftM w + a ≤ liftM w + u.val), a = u.val →
        liftPhi w a (liftM w + u.val) h1 (le_of_lt (lt_of_lt_of_le hu hn)) h2
          (liftPolyAllMod (w.stepA ⟨a, ha⟩)) =
        liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
          (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
      rintro _ ha h1 h2 rfl
      rfl
    exact heq_step _ _ _ (by omega) hval_eq
  rw [hstepA_u, ← liftPhi_rename w u.val k (liftM w + u.val) n (le_of_lt u'.isLt) hk
    (le_of_lt u.isLt) (le_of_lt (lt_of_lt_of_le hu hn)) hn (le_of_lt hu) (le_refl _) hmk,
    map_sub]
  congr 1
  rw [map_sum]
  have hidx_eq : liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ = w.idx u' := by
    rw [liftIdx_ge w (lt_of_lt_of_le hu hn) (by omega)]
    congr 1
    ext
    dsimp only [u']
    omega
  let iso : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val ≃
      Fin (w.idx u').val :=
    Fin.castOrderIso (congrArg Fin.val hidx_eq) |>.toEquiv
  refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
  rw [map_mul, liftPhi_C_alg]
  simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  congr 1

private lemma liftStepEq (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w + w.len)) :
    MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
      ∑ j : Fin (liftIdx w i).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
          liftStepR w i j =
    ∑ s : Fin i.val,
      liftStepH w i s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
              (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
            (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  by_cases hi : i.val < liftM w
  · simp only [liftStepA, liftStepR, liftStepH, hi, dite_true]
    conv_rhs => rw [Finset.sum_eq_zero (fun _ _ ↦ zero_mul _)]
    have hidx_i : liftIdx w i = ((liftE w) ⟨i.val, hi⟩).1.idx := liftIdx_lt w ⟨i.val, hi⟩
    have hrel := congrArg (MvPolynomial.C (σ := VarIdx (liftIdx w) i.val (le_of_lt i.isLt)))
      (sub_eq_zero.mpr ((liftE w) ⟨i.val, hi⟩).1.rel)
    rw [map_sub, map_mul, map_sum, MvPolynomial.C_0] at hrel
    refine Eq.trans ?_ hrel
    refine congrArg₂ (· - ·) ?_ ?_
    · exact congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]) *
        MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).1.elem) hidx_i
    · let iso : Fin (liftIdx w i).val ≃ Fin ((liftE w) ⟨i.val, hi⟩).1.idx.val :=
        Fin.castOrderIso (congrArg Fin.val hidx_i) |>.toEquiv
      refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
      rw [map_mul]
      have hx_eq : x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩ =
          x.get ⟨(iso j).val,
            lt_trans (iso j).isLt ((liftE w) ⟨i.val, hi⟩).1.idx.isLt⟩ := rfl
      have hj_eq : Fin.cast (congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)) j = iso j := by
        ext; simp [iso]
      rw [hx_eq, hj_eq]
  · let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hmi : liftM w + t.val = i.val := by dsimp only [t]; omega
    have hidx_i : liftIdx w i = w.idx t := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    have hlt_m : ∀ i₀ : Fin (liftM w), i₀.val < liftM w + w.len :=
      fun i₀ ↦ Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)
    have hi₀_lt : ∀ i₀ : Fin (liftM w), i₀.val < i.val := fun i₀ ↦ by
      have := i₀.isLt; omega
    have hu_lt : ∀ u : Fin t.val, liftM w + u.val < i.val := fun u ↦ by
      have := u.isLt; dsimp only [t] at *; omega
    have hΦ_diff :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          ∑ i₀ : Fin (liftM w),
            liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                    (le_of_lt (hi₀_lt i₀)))
                  (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
                ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩) := by
      classical
      have hsum_rel : diffStep w t = ∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b) :=
        eq_sum_mul_C_of_coeff_eq (liftS w) (diffStep w t) (liftFstep w t) (liftCstep w t)
          (badRelPoly x)
          (fun α hα b hb ↦ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_biUnion.mpr ⟨α, hα, hb⟩⟩))
          (fun α _ ↦ liftStep_rep w t α)
      have hS_fin : (∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b)) =
          ∑ i₀ : Fin (liftM w),
            (∑ α ∈ (diffStep w t).support,
              if ((liftE w) i₀).1 ∈ liftFstep w t α then
                MvPolynomial.monomial α (liftCstep w t α ((liftE w) i₀).1)
              else 0) *
              MvPolynomial.C (badRelPoly x ((liftE w) i₀).1) :=
        (Finset.sum_coe_sort (liftS w) _).symm.trans
          (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
      rw [hS_fin] at hsum_rel
      conv_lhs => rw [hsum_rel, map_sum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [liftStepH, hi, dite_false, i₀.isLt, dite_true]
        rfl
      · rw [liftRel_eval w i.val (le_of_lt i.isLt) (by omega) i₀]
        simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
        rfl
    have hΦ_lhs :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          (MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
            ∑ j : Fin (liftIdx w i).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
                liftStepR w i j) -
            ∑ u : Fin t.val,
              liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
                (MvPolynomial.rename
                    (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                      (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                    (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
                  ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                    MvPolynomial.C
                        (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                      MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩) := by
      rw [diffStep, map_sub, map_sub, map_mul, liftPhi_C_alg, map_sum, map_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · refine congrArg₂ (· * ·) (congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]))
          hidx_i.symm) ?_
        simp only [liftStepA, hi, dite_false]
        rfl
      · let iso : Fin (w.idx t).val ≃ Fin (liftIdx w i).val :=
          Fin.castOrderIso (congrArg Fin.val hidx_i.symm) |>.toEquiv
        refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
        rw [map_mul, liftPhi_C_alg]
        simp only [liftStepR, hi, dite_false]
        have hx_eq : x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ =
            x.get ⟨(iso j).val, lt_trans (iso j).isLt (liftIdx w i).isLt⟩ := rfl
        have hj_eq : Fin.cast (congrArg Fin.val hidx_i) (iso j) = j := by
          ext; simp [iso]
        rw [hx_eq, hj_eq]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul]
        have hH_eq :
            liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
              (liftPolyAllMod (w.stepH t u)) =
            liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ := by
          simp only [liftStepH, hi, dite_false,
            show ¬ liftM w + u.val < liftM w by omega, dite_false]
          have hu_eq :
              (⟨liftM w + u.val - liftM w, by dsimp only [t]; omega⟩ : Fin t.val) = u :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hu_eq]
        exact congrArg₂ (· * ·) hH_eq
          (liftRel_eval_hi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt)
            (le_of_eq hmi) u).symm
    have hsplit : (∑ s : Fin i.val,
        liftStepH w i s *
          (MvPolynomial.rename
              (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
                (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
              (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
            ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)) =
        (∑ i₀ : Fin (liftM w),
          liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                  (le_of_lt (hi₀_lt i₀)))
                (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩)) +
        (∑ u : Fin t.val,
          liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                  (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
              ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩)) := by
      let iso : Fin (liftM w + t.val) ≃ Fin i.val := Fin.castOrderIso hmi |>.toEquiv
      refine (Fintype.sum_equiv iso _ _ (fun _ ↦ rfl)).symm.trans ?_
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have hsub := sub_eq_iff_eq_add.mp hΦ_lhs.symm
    exact (hsub.trans (congrArg (· + _) hΦ_diff)).trans hsplit.symm

private lemma liftSolEq (w : ModWitness R x (AllMod R x B)) :
    (1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k =
    ∑ s : Fin (liftM w + w.len),
      liftSolK w s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt s.isLt) (ht := le_refl _) (le_of_lt s.isLt))
            (liftStepA w s) -
          ∑ j : Fin (liftIdx w s).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w s).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  classical
  have hsolK_lt : ∀ i₀ : Fin (liftM w),
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).1 ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).1)
            else 0) := fun i₀ ↦ by
    simp only [liftSolK, i₀.isLt, dite_true]
  have hsolK_ge : ∀ t : Fin w.len,
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (liftPolyAllMod (w.solK t)) := fun t ↦ by
    simp only [liftSolK, show ¬ liftM w + t.val < liftM w by omega, dite_false]
    have ht_eq :
        (⟨liftM w + t.val - liftM w, by have := t.isLt; omega⟩ : Fin w.len) = t :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [ht_eq]
  have hΦ_diff :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ∑ i₀ : Fin (liftM w),
          liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w)
                  (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
                  (ht := le_refl (liftM w + w.len))
                  (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
                (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val,
                  Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val,
                    Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) := by
    classical
    have hsum_rel : diffSol w = ∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b) :=
      eq_sum_mul_C_of_coeff_eq (liftS w) (diffSol w) (liftFsol w) (liftCsol w) (badRelPoly x)
        (fun α hα b hb ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨α, hα, hb⟩))
        (fun α _ ↦ liftSol_rep w α)
    have hS_fin : (∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b)) =
        ∑ i₀ : Fin (liftM w),
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).1 ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).1)
            else 0) *
            MvPolynomial.C (badRelPoly x ((liftE w) i₀).1) :=
      (Finset.sum_coe_sort (liftS w) _).symm.trans
        (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
    rw [hS_fin] at hsum_rel
    conv_lhs => rw [hsum_rel, map_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_mul]
    refine congrArg₂ (· * ·) (hsolK_lt i₀).symm ?_
    rw [liftRel_eval w (liftM w + w.len) (le_refl _) (Nat.le_add_right _ _) i₀]
    simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
    rfl
  have hΦ_lhs :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ((1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
          ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k) -
          ∑ t : Fin w.len,
            liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w)
                    (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
                    (ht := le_refl (liftM w + w.len))
                    (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
                  (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
                ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨liftM w + t.val,
                      Nat.add_lt_add_left t.isLt _⟩, j⟩) := by
    rw [diffSol, map_sub, map_sub, map_one, map_sum, map_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_))
      (Finset.sum_congr rfl fun t _ ↦ ?_)
    · rw [map_mul, liftPhi_C_alg]
      rfl
    · rw [map_mul, hsolK_ge t,
        liftRel_eval_hi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) t]
  rw [Fin.sum_univ_add]
  have hsplit_lo : ∀ i₀ : Fin (liftM w),
      liftSolK w (Fin.castAdd w.len i₀) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.castAdd w.len i₀).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.castAdd w.len i₀).isLt))
            (liftStepA w ⟨(Fin.castAdd w.len i₀).val, (Fin.castAdd w.len i₀).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.castAdd w.len i₀).val,
              (Fin.castAdd w.len i₀).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.castAdd w.len i₀, j⟩) =
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w)
              (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
            (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
          ∑ j : Fin (liftIdx w ⟨i₀.val,
              Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X
                ⟨⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) :=
    fun _ ↦ rfl
  have hsplit_hi : ∀ t : Fin w.len,
      liftSolK w (Fin.natAdd (liftM w) t) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.natAdd (liftM w) t).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.natAdd (liftM w) t).isLt))
            (liftStepA w ⟨(Fin.natAdd (liftM w) t).val, (Fin.natAdd (liftM w) t).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.natAdd (liftM w) t).val,
              (Fin.natAdd (liftM w) t).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.natAdd (liftM w) t, j⟩) =
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
            (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
          ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩, j⟩) :=
    fun _ ↦ rfl
  rw [Finset.sum_congr rfl (fun i₀ _ ↦ hsplit_lo i₀),
    Finset.sum_congr rfl (fun t _ ↦ hsplit_hi t), ← hΦ_diff]
  exact sub_eq_iff_eq_add.mp hΦ_lhs.symm

end LiftHelpers

private noncomputable def modWitnessLiftAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    (w : ModWitness R x (AllMod R x B)) : ModWitness R x B where
  len := liftM w + w.len
  idx := liftIdx w
  stepA := liftStepA w
  stepR := liftStepR w
  stepH := liftStepH w
  stepEq := liftStepEq w
  solQ := liftSolQ w
  solK := liftSolK w
  solEq := liftSolEq w

private lemma exists_modWitness_lift_iterMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ (n : ℕ), ModWitness R x (IterModRing R x B₀ n) → Nonempty (ModWitness R x B₀)
  | 0, w => ⟨w⟩
  | n + 1, w => exists_modWitness_lift_iterMod n (modWitnessLiftAllMod w)

/-- If `1 ∈ Ideal.ofList x • ⊤` inside `ColimMod R x B₀`, then there exists a finite
`ModWitness` over `B₀`. -/
theorem exists_modWitness_of_one_mem_colimMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    (1 : ColimMod R x B₀) ∈ (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x B₀))) →
      Nonempty (ModWitness R x B₀) := by
  intro _ hmem
  rw [mem_ofList_smul_top_iff] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨N, rN, hrN⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  have hzero : ofC N ((1 : IterModRing R x B₀ N) -
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := by
    rw [map_sub, map_one, map_sum]
    have hsum : (∑ k : Fin x.length,
        ofC N (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) = 1 := by
      rw [hr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hrN k]
    rw [hsum, sub_self]
  obtain ⟨n, hNn, hn⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hn1 : (1 : IterModRing R x B₀ n) =
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
        iterModTrans R x B₀ hNn (rN k) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hNn ((1 : IterModRing R x B₀ N) -
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := hn
    rw [map_sub, map_one, map_sum] at hmap
    have hsum : (∑ k : Fin x.length,
        iterModTrans R x B₀ hNn (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) =
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
          iterModTrans R x B₀ hNn (rN k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hNn).commutes]
    rwa [hsum] at hmap
  refine exists_modWitness_lift_iterMod n
    { len := 0
      idx := Fin.elim0
      stepA := fun t ↦ Fin.elim0 t
      stepR := fun t ↦ Fin.elim0 t
      stepH := fun t ↦ Fin.elim0 t
      stepEq := fun t ↦ Fin.elim0 t
      solQ := fun k ↦ MvPolynomial.C (iterModTrans R x B₀ hNn (rN k))
      solK := fun t ↦ Fin.elim0 t
      solEq := by
        simp only [Fin.sum_univ_zero, sub_eq_zero]
        rw [← map_one MvPolynomial.C, hn1, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul] }

end WitnessExtraction

end AlgebraModification

/- ### Uniform Denominator-Clearing Bound for Modification Witnesses -/

section ScaledWitness

open AlgebraModification

private noncomputable def scaledEval {R₁ B₀ : Type u} [CommRing R₁] [CommRing B₀]
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (π : B₀) (clear : R₁ → B₀)
    (wt : ℕ → ℕ) {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) : B₀ :=
  ∑ α ∈ P.support,
    clear (P.coeff α) * π ^ (D - 1 - wdegMono wt α) * α.prod fun v e ↦ (y v) ^ e

private lemma scaledEval_spec {R₁ B₀ L₀ : Type u}
    [CommRing R₁] [CommRing B₀] [CommRing L₀] [Algebra B₀ L₀]
    (ψ₀ : R₁ →+* L₀) {π : B₀} {u_π : L₀ˣ}
    (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π) (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s)
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) (hD : wdegPoly wt P + 1 ≤ D) :
    algebraMap B₀ L₀ (scaledEval π clear wt hk y D P) =
      (algebraMap B₀ L₀ π) ^ D *
        MvPolynomial.eval₂ ψ₀
          (fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val) P := by
  classical
  let yL : VarIdx idx k hk → L₀ :=
    fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
  have heval_sum : MvPolynomial.eval₂ ψ₀ yL P =
      ∑ α ∈ P.support, ψ₀ (P.coeff α) * α.prod fun v e ↦ (yL v) ^ e := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial]
  rw [scaledEval, map_sum, heval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hwα : wdegMono wt α + 1 ≤ D := by
    have hα_le : wdegMono wt α ≤ wdegPoly wt P := Finset.le_sup (f := wdegMono wt) hα
    omega
  rw [map_mul, map_mul, hclear, map_pow, map_finsuppProd]
  simp_rw [map_pow]
  have hprod_eq : (α.prod fun v e ↦ (algebraMap B₀ L₀ (y v)) ^ e) =
      (u_π : L₀) ^ (wdegMono wt α) * (α.prod fun v e ↦ (yL v) ^ e) := by
    have hpow_wdeg : (u_π : L₀) ^ (wdegMono wt α) =
        α.prod fun v e ↦ ((u_π : L₀) ^ wt v.1.val) ^ e := by
      rw [wdegMono_eq_sum, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [mul_comm (α v), pow_mul]
    rw [hpow_wdeg, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun v _ ↦ ?_
    dsimp only [yL]
    rw [← mul_pow, mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hexp : 1 + (D - 1 - wdegMono wt α) + wdegMono wt α = D := by omega
  calc (algebraMap B₀ L₀ π * ψ₀ (P.coeff α)) *
        (algebraMap B₀ L₀ π) ^ (D - 1 - wdegMono wt α) *
        (α.prod fun v e ↦ (algebraMap B₀ L₀ (y v)) ^ e)
      = ((u_π : L₀) * ψ₀ (P.coeff α)) * (u_π : L₀) ^ (D - 1 - wdegMono wt α) *
          ((u_π : L₀) ^ (wdegMono wt α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [← hu_π, hprod_eq]
    _ = ((u_π : L₀) ^ (1 + (D - 1 - wdegMono wt α) + wdegMono wt α)) *
          (ψ₀ (P.coeff α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [pow_add, pow_add, pow_one]; ring
    _ = (algebraMap B₀ L₀ π) ^ D *
          (ψ₀ (P.coeff α) * (α.prod fun v e ↦ (yL v) ^ e)) := by
          rw [hexp, hu_π]

private lemma scaledEval_spec' {R₁ B₀ L₀ : Type u}
    [CommRing R₁] [CommRing B₀] [CommRing L₀] [Algebra B₀ L₀]
    (ψ₀ : R₁ →+* L₀) {π : B₀} {u_π : L₀ˣ}
    (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π) (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s)
    {xLen len : ℕ} {idx : Fin len → Fin xLen} (wt : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ len) (y : VarIdx idx k hk → B₀) (D : ℕ)
    (P : MvPolynomial (VarIdx idx k hk) R₁) (hD : wdegPoly wt P + 1 ≤ D) :
    algebraMap B₀ L₀ (scaledEval π clear wt hk y D P) =
      (u_π : L₀) ^ D *
        MvPolynomial.eval₂ ψ₀
          (fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val) P :=
  (scaledEval_spec ψ₀ hu_π clear hclear wt hk y D P hD).trans (by rw [hu_π])

/-- Uniform denominator-clearing bound for a `ModWitness` pushed to `L₀` along `ψ₀`:
if every `R₁`-scalar can be cleared into `B₀` by a fixed `π` unit in `L₀` and `x_B` is weakly
regular on `B₀`, then `π ^ max 1 (w.witnessWeight + 1) ∈ (Ideal.ofList x_A).map (algebraMap A₀ B₀)`. -/
theorem modWitness_clear_denom_pow {A₀ R₁ B₀ L₀ : Type u}
    [CommRing A₀] [CommRing R₁] [Algebra A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀] [CommRing L₀] [Algebra B₀ L₀]
    (hL₀_inj : Function.Injective (algebraMap B₀ L₀))
    (ψ₀ : R₁ →+* L₀)
    (hψ₀ : ∀ x : A₀,
      ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x))
    {x_A : List A₀}
    (hweak : IsWeaklyRegular B₀ (x_A.map (algebraMap A₀ B₀)))
    (w : ModWitness R₁ (x_A.map (algebraMap A₀ R₁)) R₁)
    (π : B₀) (u_π : L₀ˣ) (hu_π : (u_π : L₀) = algebraMap B₀ L₀ π)
    (clear : R₁ → B₀)
    (hclear : ∀ s : R₁, algebraMap B₀ L₀ (clear s) = algebraMap B₀ L₀ π * ψ₀ s) :
    π ^ max 1 (w.witnessWeight + 1) ∈ (Ideal.ofList x_A).map (algebraMap A₀ B₀) := by
  let x_R₁ : List R₁ := x_A.map (algebraMap A₀ R₁)
  let x_B : List B₀ := x_A.map (algebraMap A₀ B₀)
  let _ : Algebra B₀ B₀ := Algebra.id B₀
  have hsyz := (isWeaklyRegular_iff_syzygy (R := B₀) x_B).mp hweak
  let wt : ℕ → ℕ := stepWtUpTo w w.len
  have hwt_step : ∀ (t : Fin w.len),
      wt t.val =
        max (wdegPoly wt (w.stepA t))
          (max (Finset.univ.sup fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.univ.sup fun s : Fin t.val ↦ wdegPoly wt (w.stepH t s) + wt s.val)) + 1 := by
    intro t
    have heq1 : wt t.val = stepWtUpTo w (t.val + 1) t.val :=
      stepWtUpTo_agree w t.isLt (Nat.lt_succ_self t.val)
    rw [heq1, stepWtUpTo_succ_of_lt w t.isLt]
    have hagree : ∀ s < t.val, stepWtUpTo w t.val s = wt s := fun s hs ↦
      stepWtUpTo_agree w hs (lt_trans hs t.isLt)
    congr 1
    refine congrArg₂ max (wdegPoly_rename_varLift_eq _ _ hagree _) (congrArg₂ max ?_ ?_)
    · refine Finset.sup_congr rfl fun j _ ↦ wdegPoly_rename_varLift_eq _ _ hagree _
    · refine Finset.sup_congr rfl fun s _ ↦ ?_
      rw [wdegPoly_rename_varLift_eq _ _ hagree _, hagree s.val s.isLt]
  have hx_eq : ∀ (k : Fin x_R₁.length), ψ₀ x_R₁[k] =
      algebraMap B₀ L₀ (x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt)) := by
    intro k
    simp only [x_R₁, x_B, Fin.getElem_fin, List.getElem_map, hψ₀]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ y : VarIdx w.idx k hk → B₀,
        ∀ s : Fin k,
          let yS : VarIdx w.idx s.val (le_of_lt (lt_of_lt_of_le s.isLt hk)) → B₀ :=
            fun v ↦ y (varLift w.idx (ht := hk) (le_of_lt s.isLt) v)
          let t : Fin w.len := ⟨s.val, lt_of_lt_of_le s.isLt hk⟩
          scaledEval π clear wt (le_of_lt t.isLt) yS (wt s.val) (w.stepA t) =
            ∑ j : Fin (w.idx t).val,
              x_B[j.val]'(by
                have hj : j.val < x_R₁.length := lt_trans j.isLt (w.idx t).isLt
                simpa [x_B, x_R₁] using hj) * y ⟨⟨s.val, s.isLt⟩, j⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun ⟨s, _⟩ ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hk
      obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hk)
      let t : Fin w.len := ⟨k, hk⟩
      let yL₀ : VarIdx w.idx k (le_of_lt t.isLt) → L₀ :=
        fun v ↦ algebraMap B₀ L₀ (y₀ v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
      have hdA : wdegPoly wt (w.stepA t) + 1 ≤ wt k := by
        change wdegPoly wt (w.stepA t) + 1 ≤ wt t.val
        rw [hwt_step t]
        omega
      have hdR : ∀ j : Fin (w.idx t).val, wdegPoly wt (w.stepR t j) + 1 ≤ wt k := fun j ↦ by
        change wdegPoly wt (w.stepR t j) + 1 ≤ wt t.val
        have hj : wdegPoly wt (w.stepR t j) ≤
            Finset.univ.sup (fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j)) :=
          Finset.le_sup (f := fun j : Fin (w.idx t).val ↦ wdegPoly wt (w.stepR t j))
            (Finset.mem_univ j)
        rw [hwt_step t]
        omega
      let aVal : B₀ := scaledEval π clear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepA t)
      let rVal : Fin (w.idx t).val → B₀ :=
        fun j ↦ scaledEval π clear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepR t j)
      have ha_L : algebraMap B₀ L₀ aVal =
          (u_π : L₀) ^ wt k * MvPolynomial.eval₂ ψ₀ yL₀ (w.stepA t) :=
        scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) y₀ (wt k) (w.stepA t) hdA
      have hr_L : ∀ j : Fin (w.idx t).val,
          algebraMap B₀ L₀ (rVal j) =
            (u_π : L₀) ^ wt k * MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) :=
        fun j ↦ scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) y₀ (wt k)
          (w.stepR t j) (hdR j)
      have hev_stepEq : MvPolynomial.eval₂ ψ₀ yL₀
          (MvPolynomial.C (algebraMap R₁ R₁ x_R₁[w.idx t]) * w.stepA t -
            ∑ j : Fin (w.idx t).val,
              MvPolynomial.C
                  (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
                w.stepR t j) = 0 := by
        have heq := congrArg (MvPolynomial.eval₂ ψ₀ yL₀) (w.stepEq t)
        rw [heq, MvPolynomial.eval₂_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hy_s := hy₀ s
        have hy_sL := congrArg (algebraMap B₀ L₀) hy_s
        let s' : Fin w.len := ⟨s.val, lt_trans s.isLt hk⟩
        have hsA : wdegPoly wt (w.stepA s') + 1 ≤ wt s.val := by
          change wdegPoly wt (w.stepA s') + 1 ≤ wt s'.val
          rw [hwt_step s']
          omega
        let yS := fun v ↦
          y₀ (varLift w.idx (hs := le_of_lt s'.isLt) (ht := Nat.le_of_succ_le hk)
            (le_of_lt s.isLt) v)
        have hstep_sL : algebraMap B₀ L₀
            (scaledEval π clear wt (le_of_lt s'.isLt) yS (wt s.val) (w.stepA s')) =
            (u_π : L₀) ^ wt s.val *
              MvPolynomial.eval₂ ψ₀
                (yL₀ ∘ varLift w.idx (hs := le_of_lt s'.isLt) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (w.stepA s') := by
          have h := scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt s'.isLt) yS (wt s.val)
            (w.stepA s') hsA
          exact h.trans rfl
        rw [hstep_sL, map_sum] at hy_sL
        have hsum_L : (∑ j : Fin (w.idx s').val, algebraMap B₀ L₀
            (x_B[j.val]'(by
              have hj := lt_trans j.isLt (w.idx s').isLt
              simpa [x_B, x_R₁] using hj) * y₀ ⟨⟨s.val, s.isLt⟩, j⟩)) =
            (u_π : L₀) ^ wt s.val *
              ∑ j : Fin (w.idx s').val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) *
                  yL₀ ⟨s, j⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_B : j.val < x_B.length := by
            have hj := lt_trans j.isLt (w.idx s').isLt
            simpa [x_B, x_R₁] using hj
          have hxj : ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) =
              algebraMap B₀ L₀ (x_B[j.val]'hj_B) := by
            simpa [List.get_eq_getElem] using hx_eq ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩
          rw [map_mul, hxj]
          dsimp only [yL₀]
          have hcoeff_pow : (u_π : L₀) ^ wt s.val *
              ((algebraMap B₀ L₀ (x_B[j.val]'hj_B)) *
                (algebraMap B₀ L₀ (y₀ ⟨s, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt s.val)) =
              algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y₀ ⟨s, j⟩) := by
            calc (u_π : L₀) ^ wt s.val *
                  ((algebraMap B₀ L₀ (x_B[j.val]'hj_B)) *
                    (algebraMap B₀ L₀ (y₀ ⟨s, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt s.val))
                = (algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                      algebraMap B₀ L₀ (y₀ ⟨s, j⟩)) *
                    (((u_π : L₀) * (u_π⁻¹ : L₀ˣ)) ^ wt s.val) := by rw [mul_pow]; ring
              _ = algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                    algebraMap B₀ L₀ (y₀ ⟨s, j⟩) := by
                    rw [Units.mul_inv, one_pow, mul_one]
          exact hcoeff_pow.symm
        rw [hsum_L] at hy_sL
        have hdiff_zero : MvPolynomial.eval₂ ψ₀ yL₀
            (MvPolynomial.rename
                (varLift w.idx (hs := le_of_lt s'.isLt) (ht := le_of_lt t.isLt)
                  (le_of_lt s.isLt))
                (w.stepA s') -
              ∑ j : Fin (w.idx s').val,
                MvPolynomial.C
                    (algebraMap R₁ R₁
                      (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩) = 0 := by
          rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_sum]
          have hren_sum : (∑ j : Fin (w.idx s').val,
              MvPolynomial.eval₂ ψ₀ yL₀
                (MvPolynomial.C
                    (algebraMap R₁ R₁
                      (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩)) *
                  MvPolynomial.X ⟨s, j⟩)) =
              ∑ j : Fin (w.idx s').val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx s').isLt⟩) *
                  yL₀ ⟨s, j⟩ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
              Algebra.algebraMap_self, RingHom.id_apply]
          rw [hren_sum]
          exact sub_eq_zero.mpr ((u_π.isUnit.pow (wt s.val)).mul_left_cancel hy_sL)
        rw [MvPolynomial.eval₂_mul, hdiff_zero, mul_zero]
      have hsyz_B₀ : algebraMap B₀ B₀ (x_B[(w.idx t).val]'(by
            have ht_idx := (w.idx t).isLt
            simpa [x_B, x_R₁] using ht_idx)) * aVal =
          ∑ j : Fin (w.idx t).val,
            algebraMap B₀ B₀ (x_B.get ⟨j.val, by
              have hj := lt_trans j.isLt (w.idx t).isLt
              simpa [x_B, x_R₁] using hj⟩) * rVal j := by
        apply hL₀_inj
        apply sub_eq_zero.mp
        rw [← map_sub]
        have heq_mul : algebraMap B₀ L₀
            ((x_B[(w.idx t).val]'(by
                have ht_idx := (w.idx t).isLt
                simpa [x_B, x_R₁] using ht_idx)) * aVal -
              ∑ j : Fin (w.idx t).val,
                (x_B[j.val]'(by
                  have hj := lt_trans j.isLt (w.idx t).isLt
                  simpa [x_B, x_R₁] using hj)) * rVal j) = 0 := by
          rw [map_sub, map_mul, map_sum, ha_L, ← hx_eq (w.idx t)]
          have hsum_R : (∑ j : Fin (w.idx t).val,
              algebraMap B₀ L₀ ((x_B[j.val]'(by
                have hj := lt_trans j.isLt (w.idx t).isLt
                simpa [x_B, x_R₁] using hj)) * rVal j)) =
              (u_π : L₀) ^ wt k *
                ∑ j : Fin (w.idx t).val,
                  ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                    MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, hr_L j, ← hx_eq ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩]
            simp only [List.get_eq_getElem, Fin.getElem_fin]
            ring
          rw [hsum_R]
          have hev' := congrArg ((u_π : L₀) ^ wt k * ·) hev_stepEq
          rw [mul_zero] at hev'
          simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_sum, Algebra.algebraMap_self, RingHom.id_apply] at hev'
          rw [mul_sub, ← mul_assoc, mul_comm ((u_π : L₀) ^ wt k) (ψ₀ x_R₁[w.idx t]),
            mul_assoc, Finset.mul_sum] at hev'
          have hrew : (∑ j : Fin (w.idx t).val,
              (u_π : L₀) ^ wt k *
                (ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j))) =
              (u_π : L₀) ^ wt k * ∑ j : Fin (w.idx t).val,
                ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) *
                  MvPolynomial.eval₂ ψ₀ yL₀ (w.stepR t j) := (Finset.mul_sum _ _ _).symm
          rw [hrew] at hev'
          exact hev'
        simpa [Algebra.algebraMap_self] using heq_mul
      let idxFin : Fin x_B.length := ⟨(w.idx t).val, by
        have ht_idx := (w.idx t).isLt
        simpa [x_B, x_R₁] using ht_idx⟩
      obtain ⟨yk, hyk⟩ := hsyz idxFin aVal rVal hsyz_B₀
      let y₁ : VarIdx w.idx (k + 1) hk → B₀ := fun ⟨s, j⟩ ↦
        if hs : s.val < k then y₀ ⟨⟨s.val, hs⟩, j⟩
        else yk (Fin.cast (by
          have hs_lt := s.isLt
          have : s.val = k := by omega
          congr 2; exact Fin.ext this) j)
      refine ⟨y₁, fun s ↦ ?_⟩
      by_cases hs : s.val < k
      · have hcast :
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt (lt_of_lt_of_le s.isLt hk))
              (ht := hk) (le_of_lt s.isLt) v)) =
            fun v ↦ y₀ (varLift w.idx
              (hs := le_of_lt (lt_of_lt_of_le hs (Nat.le_of_succ_le hk)))
              (ht := Nat.le_of_succ_le hk) (le_of_lt hs) v) := by
          ext ⟨u, ju⟩
          simp [y₁, varLift_apply, lt_trans u.isLt hs]
        have hstep_eq : scaledEval π clear wt (le_of_lt (lt_of_lt_of_le s.isLt hk))
            (fun v ↦ y₁ (varLift w.idx (ht := hk) (le_of_lt s.isLt) v))
            (wt s.val) (w.stepA ⟨s.val, lt_of_lt_of_le s.isLt hk⟩) =
            scaledEval π clear wt (le_of_lt (lt_of_lt_of_le hs (Nat.le_of_succ_le hk)))
            (fun v ↦ y₀ (varLift w.idx (ht := Nat.le_of_succ_le hk) (le_of_lt hs) v))
            (wt s.val) (w.stepA ⟨s.val, lt_of_lt_of_le hs (Nat.le_of_succ_le hk)⟩) := by
          simp_rw [hcast]
        dsimp only
        rw [hstep_eq, hy₀ ⟨s.val, hs⟩]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, hs]
      · have hs_lt := s.isLt
        have hsk : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        subst hsk
        dsimp only
        have hcast :
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt t.isLt) (ht := hk)
              (Nat.le_succ k) v)) = y₀ := by
          ext ⟨u, ju⟩
          simp only [y₁, varLift_apply]
          split_ifs with hu
          · rfl
          · exact absurd (u.isLt : u.val < k) hu
        have heval_eq : scaledEval π clear wt (le_of_lt t.isLt)
            (fun v ↦ y₁ (varLift w.idx (hs := le_of_lt t.isLt) (ht := hk)
              (Nat.le_succ k) v)) (wt k) (w.stepA t) =
            aVal := by
          dsimp only [aVal]
          simp_rw [hcast]
        rw [heval_eq, hyk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y₁, Algebra.algebraMap_self]
  obtain ⟨y, hy⟩ := hbuild w.len (le_refl w.len)
  let N := max 1 (w.witnessWeight + 1)
  let yL : VarIdx w.idx w.len (le_refl w.len) → L₀ :=
    fun v ↦ algebraMap B₀ L₀ (y v) * (u_π⁻¹ : L₀ˣ) ^ wt v.1.val
  have hsol_zero : MvPolynomial.eval₂ ψ₀ yL
      ((1 : MvPolynomial (VarIdx w.idx w.len (le_refl w.len)) R₁) -
        ∑ k : Fin x_R₁.length,
          MvPolynomial.C (algebraMap R₁ R₁ x_R₁[k]) * w.solQ k) = 0 := by
    have heq := congrArg (MvPolynomial.eval₂ ψ₀ yL) w.solEq
    rw [heq, MvPolynomial.eval₂_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht := congrArg (algebraMap B₀ L₀) (hy t)
    have htA : wdegPoly wt (w.stepA t) + 1 ≤ wt t.val := by
      have ht_eq := hwt_step t
      omega
    let yT := fun v ↦ y (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len)
      (le_of_lt t.isLt) v)
    have hstep_tL : algebraMap B₀ L₀
        (scaledEval π clear wt (le_of_lt t.isLt) yT (wt t.val) (w.stepA t)) =
        (u_π : L₀) ^ wt t.val *
          MvPolynomial.eval₂ ψ₀
            (yL ∘ varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) :=
      scaledEval_spec' ψ₀ hu_π clear hclear wt (le_of_lt t.isLt) yT (wt t.val) (w.stepA t) htA
    rw [hstep_tL, map_sum] at ht
    have hsum_L : (∑ j : Fin (w.idx t).val, algebraMap B₀ L₀
        (x_B[j.val]'(by
          have hj := lt_trans j.isLt (w.idx t).isLt
          simpa [x_B, x_R₁] using hj) * y ⟨t, j⟩)) =
        (u_π : L₀) ^ wt t.val *
          ∑ j : Fin (w.idx t).val,
            ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * yL ⟨t, j⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_B : j.val < x_B.length := by
        have hj := lt_trans j.isLt (w.idx t).isLt
        simpa [x_B, x_R₁] using hj
      have hxj : ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) =
          algebraMap B₀ L₀ (x_B[j.val]'hj_B) := by
        simpa [List.get_eq_getElem] using hx_eq ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩
      rw [map_mul, hxj]
      dsimp only [yL]
      calc algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y ⟨t, j⟩)
          = algebraMap B₀ L₀ (x_B[j.val]'hj_B) * algebraMap B₀ L₀ (y ⟨t, j⟩) *
              (((u_π : L₀) * (u_π⁻¹ : L₀ˣ)) ^ wt t.val) := by
              rw [Units.mul_inv, one_pow, mul_one]
        _ = (u_π : L₀) ^ wt t.val *
              (algebraMap B₀ L₀ (x_B[j.val]'hj_B) *
                (algebraMap B₀ L₀ (y ⟨t, j⟩) * (u_π⁻¹ : L₀ˣ) ^ wt t.val)) := by
              rw [mul_pow]; ring
    rw [hsum_L] at ht
    have hdiff_zero : MvPolynomial.eval₂ ψ₀ yL
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (w.stepA t) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C
                (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩) = 0 := by
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_sum]
      have hren_sum : (∑ j : Fin (w.idx t).val,
          MvPolynomial.eval₂ ψ₀ yL
            (MvPolynomial.C
                (algebraMap R₁ R₁ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩)) *
              MvPolynomial.X ⟨t, j⟩)) =
          ∑ j : Fin (w.idx t).val,
            ψ₀ (x_R₁.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩) * yL ⟨t, j⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hren_sum]
      exact sub_eq_zero.mpr ((u_π.isUnit.pow (wt t.val)).mul_left_cancel ht)
    rw [MvPolynomial.eval₂_mul, hdiff_zero, mul_zero]
  have hdQ : ∀ k : Fin x_R₁.length, wdegPoly wt (w.solQ k) + 1 ≤ N := fun k ↦ by
    have hk12 : wdegPoly wt (w.solQ k) ≤ w.witnessWeight :=
      le_trans (Finset.le_sup (f := fun k ↦ wdegPoly wt (w.solQ k)) (Finset.mem_univ k))
        (le_max_left _ _)
    dsimp only [N]
    omega
  have hsol_B₀ : π ^ N =
      ∑ k : Fin x_R₁.length,
        x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt) *
          scaledEval π clear wt (le_refl w.len) y N (w.solQ k) := by
    apply hL₀_inj
    apply sub_eq_zero.mp
    rw [map_pow, map_sum, ← hu_π]
    have hsum_Q : (∑ k : Fin x_R₁.length, algebraMap B₀ L₀
        (x_B[k.val]'(by simpa [x_B, x_R₁] using k.isLt) *
          scaledEval π clear wt (le_refl w.len) y N (w.solQ k))) =
        (u_π : L₀) ^ N *
          ∑ k : Fin x_R₁.length,
            ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← hx_eq k,
        scaledEval_spec' ψ₀ hu_π clear hclear wt (le_refl w.len) y N (w.solQ k) (hdQ k)]
      ring
    rw [hsum_Q]
    have hev' := congrArg ((u_π : L₀) ^ N * ·) hsol_zero
    rw [mul_zero] at hev'
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hev'
    rw [mul_sub, mul_one, Finset.mul_sum] at hev'
    have hrew : (∑ k : Fin x_R₁.length, (u_π : L₀) ^ N *
        (ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k))) =
        (u_π : L₀) ^ N * ∑ k : Fin x_R₁.length,
          ψ₀ x_R₁[k] * MvPolynomial.eval₂ ψ₀ yL (w.solQ k) := (Finset.mul_sum _ _ _).symm
    rw [hrew] at hev'
    exact hev'
  have hmem_xB : π ^ N ∈ Ideal.ofList x_B := by
    have h1 := (mem_ofList_smul_top_iff (R := B₀) x_B (π ^ N)).mpr
      ⟨fun k ↦ scaledEval π clear wt (le_refl w.len) y N
        (w.solQ ⟨k.val, by simpa [x_B, x_R₁] using k.isLt⟩), by
        rw [hsol_B₀]
        let eFin : Fin x_R₁.length ≃ Fin x_B.length :=
          Fin.castOrderIso (by simp [x_B, x_R₁]) |>.toEquiv
        refine (Fintype.sum_equiv eFin _ _ fun k ↦ ?_)
        simp [eFin, Algebra.algebraMap_self]⟩
    rwa [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self] at h1
  rwa [Ideal.map_ofList]

end ScaledWitness

/- ### Non-Collapse via Faithfully Flat Descent and Krull Intersection -/

section NonCollapse

open IsLocalRing AlgebraModification
open scoped nonZeroDivisors

private lemma not_exists_modWitness_of_conductor_clear
    (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁)
    (g : MvPowerSeries (Fin m) (WittVector p k))
    (B₀ : Type) [CommRing B₀] [Algebra (MvPowerSeries (Fin m) (WittVector p k)) B₀]
    (hg_ne : g ≠ 0)
    (hAB₀_ff : ∀ N : ℕ,
      Module.FaithfullyFlat
        (MvPowerSeries (Fin m) (WittVector p k) ⧸
          Ideal.span {(p : MvPowerSeries (Fin m) (WittVector p k)) ^ N})
        (B₀ ⧸
          (Ideal.span {(p : MvPowerSeries (Fin m) (WittVector p k)) ^ N}).map
            (algebraMap (MvPowerSeries (Fin m) (WittVector p k)) B₀)))
    (hweak_B₀ : IsWeaklyRegular B₀
      (((p : MvPowerSeries (Fin m) (WittVector p k)) ::
          List.ofFn (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) (WittVector p k))).map
        (algebraMap (MvPowerSeries (Fin m) (WittVector p k)) B₀)))
    (hpg_reg_B₀ : IsSMulRegular B₀
      (algebraMap (MvPowerSeries (Fin m) (WittVector p k)) B₀
        ((p : MvPowerSeries (Fin m) (WittVector p k)) * g)))
    (hclear_all : ∀ r : ℕ, 1 ≤ r →
      let A := MvPowerSeries (Fin m) (WittVector p k)
      let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
      ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
        π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
        (∀ a : A, ψ₀ (φ a) = algebraMap B₀ L₀ (algebraMap A B₀ a)) ∧
        (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)) :
    ¬ Nonempty (ModWitness R₁
      (((p : MvPowerSeries (Fin m) (WittVector p k)) ::
          List.ofFn (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) (WittVector p k))).map φ)
      R₁) := by
  classical
  rintro ⟨w⟩
  let A := MvPowerSeries (Fin m) (WittVector p k)
  let _ : Algebra A R₁ := φ.toAlgebra
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let x_A : List A := (p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)
  let N_w := max 1 (w.witnessWeight + 1)
  let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
  have hL₀_inj : Function.Injective (algebraMap B₀ L₀) :=
    IsLocalization.injective (M := Submonoid.powers (algebraMap A B₀ ((p : A) * g))) L₀
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff.mpr ⟨
        fun b hb ↦ hpg_reg_B₀ (by
          dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hb),
        fun b hb ↦ hpg_reg_B₀ (by
          dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_comm]; exact hb)⟩))
  have hp_mem_max : (p : A) ∈ maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      map_natCast]
    intro hu
    have h0 : IsUnit (WittVector.constantCoeff (p : WittVector p k)) :=
      hu.map WittVector.constantCoeff
    rw [map_natCast, CharP.cast_eq_zero] at h0
    exact not_isUnit_zero h0
  have hX_mem_max : ∀ i : Fin m, (MvPowerSeries.X i : A) ∈ maximalIdeal A := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hx_le_max : Ideal.ofList x_A ≤ maximalIdeal A := by
    rw [Ideal.ofList, Ideal.span_le]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzX
    · exact hp_mem_max
    · rw [List.mem_ofFn] at hzX
      obtain ⟨i, rfl⟩ := hzX
      exact hX_mem_max i
  have hpg_pow : ∀ r : ℕ, 1 ≤ r → ((p : A) * g) ^ N_w ∈ (maximalIdeal A) ^ (p ^ r) := by
    intro r hr
    obtain ⟨π_r, u_pg, ψ₀, hπ_pow, hψ₀_alg, hclear_exists⟩ := hclear_all r hr
    choose clear hclear using hclear_exists
    have hπ_unit : IsUnit (algebraMap B₀ L₀ π_r) := by
      have hpow_u : IsUnit ((algebraMap B₀ L₀ π_r) ^ (p ^ r)) := by
        rw [← map_pow, hπ_pow]
        have hm : algebraMap B₀ L₀ ((u_pg : B₀) * algebraMap A B₀ ((p : A) * g)) =
            algebraMap B₀ L₀ (u_pg : B₀) *
              algebraMap B₀ L₀ (algebraMap A B₀ ((p : A) * g)) :=
          map_mul _ _ _
        rw [hm]
        exact (u_pg.isUnit.map (algebraMap B₀ L₀)).mul (IsLocalization.Away.algebraMap_isUnit _)
      have hsucc : p ^ r = (p ^ r - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_pow r p (Fact.out : p.Prime).pos)).symm
      rw [hsucc, pow_succ] at hpow_u
      exact (IsUnit.mul_iff.mp hpow_u).2
    obtain ⟨u_π, hu_π⟩ := hπ_unit
    have hπN_xA : π_r ^ N_w ∈ (Ideal.ofList x_A).map (algebraMap A B₀) :=
      modWitness_clear_denom_pow hL₀_inj ψ₀ hψ₀_alg hweak_B₀ w π_r u_π hu_π clear hclear
    have hπN_max : π_r ^ N_w ∈ (maximalIdeal A).map (algebraMap A B₀) :=
      Ideal.map_mono hx_le_max hπN_xA
    have hpow_mem : algebraMap A B₀ (((p : A) * g) ^ N_w) ∈
        ((maximalIdeal A) ^ (p ^ r)).map (algebraMap A B₀) := by
      have h1 :
          (π_r ^ N_w) ^ (p ^ r) ∈ ((maximalIdeal A) ^ (p ^ r)).map (algebraMap A B₀) := by
        rw [Ideal.map_pow]
        exact Ideal.pow_mem_pow hπN_max (p ^ r)
      have h2 : (π_r ^ N_w) ^ (p ^ r) =
          ((u_pg : B₀) ^ N_w) * algebraMap A B₀ (((p : A) * g) ^ N_w) := by
        rw [← pow_mul, mul_comm N_w, pow_mul, hπ_pow, mul_pow, map_pow]
      rw [h2] at h1
      have h3 := Ideal.mul_mem_left _ ((u_pg⁻¹ : B₀ˣ) ^ N_w : B₀) h1
      rwa [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at h3
    let M := p ^ r
    let pMA : Ideal A := Ideal.span {(p : A) ^ M}
    let pMB₀ : Ideal B₀ := pMA.map (algebraMap A B₀)
    have hffM : Module.FaithfullyFlat (A ⧸ pMA) (B₀ ⧸ pMB₀) := hAB₀_ff M
    have hpMA_le : pMA ≤ (maximalIdeal A) ^ M :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hp_mem_max M)
    let IM_mod : Ideal (A ⧸ pMA) := ((maximalIdeal A) ^ M).map (Ideal.Quotient.mk pMA)
    have hmem_mod_B₀ : algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)
        (Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w)) ∈
        IM_mod.map (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)) := by
      have hmap_I : IM_mod.map (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)) =
          (((maximalIdeal A) ^ M).map (algebraMap A B₀)).map (Ideal.Quotient.mk pMB₀) := by
        dsimp only [IM_mod]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : (algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)).comp (Ideal.Quotient.mk pMA) =
            (Ideal.Quotient.mk pMB₀).comp (algebraMap A B₀) := RingHom.ext fun c ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply A (A ⧸ pMA), IsScalarTower.algebraMap_apply A B₀,
            Ideal.Quotient.algebraMap_eq]
        rw [hcomp]
      rw [hmap_I]
      have halg : algebraMap (A ⧸ pMA) (B₀ ⧸ pMB₀)
          (Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w)) =
          Ideal.Quotient.mk pMB₀ (algebraMap A B₀ (((p : A) * g) ^ N_w)) := by
        rw [← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply A (A ⧸ pMA), IsScalarTower.algebraMap_apply A B₀,
          Ideal.Quotient.algebraMap_eq]
      rw [halg]
      exact Ideal.mem_map_of_mem _ hpow_mem
    have hmem_mod_A : Ideal.Quotient.mk pMA (((p : A) * g) ^ N_w) ∈ IM_mod := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B₀ ⧸ pMB₀) IM_mod]
      exact hmem_mod_B₀
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod_A
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod_A
    have hdiff : ((p : A) * g) ^ N_w - w₀ ∈ pMA :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
    have heq : ((p : A) * g) ^ N_w = w₀ + (((p : A) * g) ^ N_w - w₀) := by ring
    rw [heq]
    exact Ideal.add_mem _ hw₀_mem (hpMA_le hdiff)
  have hpg_all : ((p : A) * g) ^ N_w ∈ ⨅ n : ℕ, (maximalIdeal A) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    let r := max 1 n
    have hr : 1 ≤ r := le_max_left 1 n
    have hnr : n ≤ p ^ r := le_trans (le_max_right 1 n)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r))
    exact Ideal.pow_le_pow_right hnr (hpg_pow r hr)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (Ideal.IsMaximal.ne_top inferInstance), Ideal.mem_bot] at hpg_all
  have hp_ne : (p : A) ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : A ↦ (MvPowerSeries.constantCoeff f).coeff 1) h
    simp only [map_natCast, map_zero, WittVector.zero_coeff, WittVector.coeff_p_one] at h1
    exact one_ne_zero h1
  exact pow_ne_zero N_w (mul_ne_zero hp_ne hg_ne) hpg_all

end NonCollapse

end MixedBcmH3

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H3 := by
  intro p m _ k _ _ _ R₁ _ _ φ g B₀ _ _ A hg_ne hff hweak_B₀ hpg_reg hclear_all
  let x_A : List A := (p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)
  let x_R₁ : List R₁ := (p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))
  have hx_eq : x_A.map φ = x_R₁ := by
    simp only [x_A, x_R₁, List.map_cons, List.map_ofFn, map_natCast]
    rfl
  let _ : Algebra R₁ (MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁) :=
    MixedBcmH3.AlgebraModification.colimModAlgebra R₁ x_R₁ R₁
  have hweak : RingTheory.Sequence.IsWeaklyRegular
      (MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁) x_R₁ :=
    MixedBcmH3.AlgebraModification.isWeaklyRegular_colimMod R₁ x_R₁ R₁
  have hnot1 : (1 : MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁) ∉
      (Ideal.ofList x_R₁ • (⊤ : Submodule R₁ (MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁))) := by
    intro h1
    obtain ⟨w⟩ := MixedBcmH3.AlgebraModification.exists_modWitness_of_one_mem_colimMod
      (R := R₁) (x := x_R₁) (B₀ := R₁) h1
    have hnotW := MixedBcmH3.not_exists_modWitness_of_conductor_clear
      p m k R₁ φ g B₀ hg_ne hff hweak_B₀ hpg_reg hclear_all
    exact hnotW ⟨hx_eq ▸ w⟩
  have hne_top :
      (Ideal.ofList x_R₁ • (⊤ : Submodule R₁ (MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁))) ≠ ⊤ :=
    fun htop ↦ hnot1 (by rw [htop]; trivial)
  have hreg : RingTheory.Sequence.IsRegular
      (MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁) x_R₁ :=
    (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
  exact ⟨MixedBcmH3.AlgebraModification.ColimMod R₁ x_R₁ R₁, inferInstance,
    MixedBcmH3.AlgebraModification.colimModAlgebra R₁ x_R₁ R₁, hreg⟩
