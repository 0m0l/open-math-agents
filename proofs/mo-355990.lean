import OMAStatements.S_mo_355990
import Mathlib

-- Problem: an infinite locally finite group of finite exponent that is not a direct product
-- (MathOverflow 355990, Question 2)
-- Upstream: formal-conjectures statements/mo-355990.lean (declaration OMA.S_mo_355990.main)
-- G = the sequences in D₃ whose terms are all rotations or all reflections (the generalized
-- dihedral group of (Z/3)^ℕ). Exponent 6; infinite; every finitely generated subgroup of a power
-- of a finite group is finite (its elements are constant on the classes of indices where all
-- generators agree). Two distinct nontrivial commuting elements are both rotations, so in a
-- splitting G ≅ A × B with A, B nontrivial every element would be a rotation.

namespace OMA.P355990

/-- Whether an element of `D₃` is a rotation. -/
def isRot : DihedralGroup 3 → Bool
  | .r _ => true
  | .sr _ => false

theorem isRot_mul : ∀ x y : DihedralGroup 3, isRot (x * y) = (isRot x == isRot y) := by decide

theorem isRot_inv : ∀ x : DihedralGroup 3, isRot x⁻¹ = isRot x := by decide

theorem pow_six : ∀ x : DihedralGroup 3, x ^ 6 = 1 := by decide

theorem comm_refl : ∀ u v : DihedralGroup 3, isRot u = false → u * v = v * u →
    (isRot v = true → v = 1) ∧ (isRot v = false → v = u) := by decide

/-- The generalized dihedral group of `(Z/3)^ℕ` inside `ℕ → D₃`. -/
def Gs : Subgroup (ℕ → DihedralGroup 3) where
  carrier := {f | ∀ i j, isRot (f i) = isRot (f j)}
  mul_mem' := by
    intro a b ha hb i j
    simp only [Pi.mul_apply, isRot_mul, ha i j, hb i j]
  one_mem' := fun i j => rfl
  inv_mem' := by
    intro a ha i j
    simp only [Pi.inv_apply, isRot_inv, ha i j]

theorem locFin {D : Type} [Group D] [Finite D] (K : Subgroup (ℕ → D)) (H : Subgroup K)
    (hH : H.FG) : Finite H := by
  obtain ⟨S, hS⟩ := hH
  let τ : ℕ → (S → D) := fun i s => (s.1 : ℕ → D) i
  have key : ∀ h ∈ Subgroup.closure (S : Set K), ∀ i j, τ i = τ j →
      (h : ℕ → D) i = (h : ℕ → D) j := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx => intro i j e; exact congrFun e ⟨x, hx⟩
    | one => intro i j _; rfl
    | mul x y _ _ hx hy =>
      intro i j e
      simp only [Subgroup.coe_mul, Pi.mul_apply, hx i j e, hy i j e]
    | inv x _ hx =>
      intro i j e
      simp only [Subgroup.coe_inv, Pi.inv_apply, hx i j e]
  have hfin : Finite (Set.range τ) := Subtype.finite
  let Φ : H → (Set.range τ → D) := fun h t => ((h : K) : ℕ → D) t.2.choose
  refine Finite.of_injective Φ ?_
  intro h h' e
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have e1 := congrFun e ⟨τ i, i, rfl⟩
  have hc : τ (⟨τ i, i, rfl⟩ : Set.range τ).2.choose = τ i :=
    (⟨τ i, i, rfl⟩ : Set.range τ).2.choose_spec
  have k1 := key (h : K) (hS ▸ h.2) _ _ hc
  have k2 := key (h' : K) (hS ▸ h'.2) _ _ hc
  simp only [Φ] at e1
  rw [← k1, ← k2]
  exact e1

theorem refl_comm (x y : Gs) (hx : isRot ((x : ℕ → DihedralGroup 3) 0) = false)
    (hxy : x * y = y * x) : y = 1 ∨ y = x := by
  have hxi : ∀ i, isRot ((x : ℕ → DihedralGroup 3) i) = false := fun i => (x.2 i 0).trans hx
  have hc : ∀ i, (x : ℕ → DihedralGroup 3) i * (y : ℕ → DihedralGroup 3) i =
      (y : ℕ → DihedralGroup 3) i * (x : ℕ → DihedralGroup 3) i := fun i =>
    congrFun (congrArg Subtype.val hxy) i
  cases hy : isRot ((y : ℕ → DihedralGroup 3) 0) with
  | true =>
    left
    apply Subtype.ext
    funext i
    exact (comm_refl _ _ (hxi i) (hc i)).1 ((y.2 i 0).trans hy)
  | false =>
    right
    apply Subtype.ext
    funext i
    exact (comm_refl _ _ (hxi i) (hc i)).2 ((y.2 i 0).trans hy)

/-- Two distinct nontrivial commuting elements are rotations. -/
theorem comm_rot (x y : Gs) (hxy : x * y = y * x) (hx : x ≠ 1) (hy : y ≠ 1) (hne : x ≠ y) :
    isRot ((x : ℕ → DihedralGroup 3) 0) = true := by
  by_contra h
  rcases refl_comm x y (by simpa using h) hxy with h1 | h1
  · exact hy h1
  · exact hne h1.symm

end OMA.P355990

open OMA.P355990 in
theorem OMA.solution : type_of% @OMA.S_mo_355990.main := by
  refine ⟨Gs, inferInstance, ?_, fun H hH => locFin Gs H hH, ⟨6, by norm_num, fun g => ?_⟩, ?_⟩
  · let f : ℕ → Gs := fun n => ⟨fun i => if i = n then DihedralGroup.r 1 else 1, by
      intro i j
      by_cases hi : i = n <;> by_cases hj : j = n <;> simp [hi, hj] <;> rfl⟩
    refine Infinite.of_injective f ?_
    intro m n e
    by_contra hmn
    have := congrFun (congrArg Subtype.val e) m
    simp only [f, if_true, if_neg hmn] at this
    exact absurd this (by decide)
  · apply Subtype.ext
    funext i
    simp only [SubmonoidClass.coe_pow, Pi.pow_apply, OneMemClass.coe_one, Pi.one_apply]
    exact pow_six _
  · intro A B _ _ ⟨e⟩
    by_contra hcon
    rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hcon
    obtain ⟨hA, hB⟩ := hcon
    have rotA : ∀ a : A, a ≠ 1 → isRot ((e.symm (a, 1) : ℕ → DihedralGroup 3) 0) = true := by
      intro a ha
      obtain ⟨b, hb⟩ := exists_ne (1 : B)
      refine comm_rot _ (e.symm (1, b)) ?_ ?_ ?_ ?_
      · rw [← map_mul, ← map_mul]
        congr 1
        simp
      · simpa [Prod.ext_iff] using ha
      · simpa [Prod.ext_iff] using hb
      · simp [Prod.ext_iff, ha]
    have rotB : ∀ b : B, b ≠ 1 → isRot ((e.symm (1, b) : ℕ → DihedralGroup 3) 0) = true := by
      intro b hb
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      refine comm_rot _ (e.symm (a, 1)) ?_ ?_ ?_ ?_
      · rw [← map_mul, ← map_mul]
        congr 1
        simp
      · simpa [Prod.ext_iff] using hb
      · simpa [Prod.ext_iff] using ha
      · simp [Prod.ext_iff, hb]
    let z : Gs := ⟨fun _ => DihedralGroup.sr 0, fun _ _ => rfl⟩
    have hz : isRot ((z : ℕ → DihedralGroup 3) 0) = false := rfl
    have hzsplit : z = e.symm ((e z).1, 1) * e.symm (1, (e z).2) := by
      rw [← map_mul]
      simp
    by_cases ha : (e z).1 = 1
    · have hb : (e z).2 ≠ 1 := by
        intro hb
        have : e z = 1 := Prod.ext ha hb
        have hz1 : z = 1 := by simpa using congrArg e.symm this
        rw [hz1] at hz
        exact absurd hz (by decide)
      have h1 : z = e.symm (1, (e z).2) := by
        rw [← ha]
        simp
      have := rotB _ hb
      rw [← h1] at this
      rw [hz] at this
      exact absurd this (by decide)
    · by_cases hb : (e z).2 = 1
      · have h1 : z = e.symm ((e z).1, 1) := by
          rw [← hb]
          simp
        have := rotA _ ha
        rw [← h1, hz] at this
        exact absurd this (by decide)
      · have h1 := rotA _ ha
        have h2 := rotB _ hb
        have h3 : isRot ((z : ℕ → DihedralGroup 3) 0) = true := by
          rw [hzsplit, Subgroup.coe_mul, Pi.mul_apply, isRot_mul, h1, h2]
          rfl
        rw [hz] at h3
        exact absurd h3 (by decide)
