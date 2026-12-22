import Mathlib

/-!
# Is Hochschild cohomology finitely generated?

Source: https://mathoverflow.net/questions/139501
Credit: @Andyi955

Let `k` be a field, `A` a finitely generated commutative `k`-algebra, and `M` a finitely
generated `A`-module (viewed as a symmetric `A`-bimodule). Are the Hochschild cohomology
groups `HH^n(A, M)` finitely generated as `A`-modules for every `n : ℕ`?

Conventions:
* `HochschildCochain k A M n` is the `A`-module of `k`-multilinear maps `A^n → M`
  (canonically isomorphic to `Hom_k(A^{⊗_k n}, M)`).
* `hochschildCoboundary k A M n` is the standard Hochschild coboundary
  `d^n : C^n(A, M) →ₗ[A] C^{n+1}(A, M)` for the symmetric `A`-bimodule `M`:
  `(d^n f)(a_0, ..., a_n) = a_0 • f(a_1, ..., a_n)
    + ∑_{j : Fin n} (-1)^{j+1} f(a_0, ..., a_j * a_{j+1}, ..., a_n)
    + (-1)^{n+1} a_n • f(a_0, ..., a_{n-1})`.
* `HochschildCohomology k A M n` is the `A`-module `ker d^n ⧸ im d^{n-1}` (with `im d^{-1} = ⊥`).
-/

namespace OMA.S_mo_139501

/-- The `n`-th Hochschild cochain module `C^n(A, M) = MultilinearMap k (fun _ : Fin n => A) M`. -/
abbrev HochschildCochain (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ) : Type :=
  MultilinearMap k (fun _ : Fin n => A) M

/-- Multiply the `j`-th and `(j + 1)`-th entries of an `(n + 1)`-tuple in `A`. -/
def mergePair {A : Type} [Mul A] {n : ℕ} (j : Fin n) (a : Fin (n + 1) → A) : Fin n → A :=
  fun i => if i < j then a i.castSucc else if i = j then a j.castSucc * a j.succ else a i.succ

/-- Left face term `(a_0, ..., a_n) ↦ a_0 • f(a_1, ..., a_n)` of the Hochschild coboundary. -/
def hochschildLeftFace (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ)
    (f : HochschildCochain k A M n) : HochschildCochain k A M (n + 1) where
  toFun a := a 0 • f (a ∘ Fin.succ)
  map_update_add' a p x y := by
    classical
    refine Fin.cases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
        intro z; ext i; simp [Function.update]
      simp [hu, add_smul]
    · intro q
      have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ = Function.update (a ∘ Fin.succ) q z := by
        intro z; ext i; by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update, hi, Fin.succ_inj]
      have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero q).symm z a
      simp [hu, h0, f.map_update_add, smul_add]
  map_update_smul' a p c x := by
    classical
    refine Fin.cases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a 0 z ∘ Fin.succ = a ∘ Fin.succ := by
        intro z; ext i; simp [Function.update]
      simp [hu, smul_assoc]
    · intro q
      have hu : ∀ z : A, Function.update a q.succ z ∘ Fin.succ = Function.update (a ∘ Fin.succ) q z := by
        intro z; ext i; by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update, hi, Fin.succ_inj]
      have h0 : ∀ z : A, Function.update a q.succ z 0 = a 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero q).symm z a
      rw [hu, hu, h0, h0, f.map_update_smul, smul_comm]

/-- Inner face term `(a_0, ..., a_n) ↦ f(a_0, ..., a_j * a_{j+1}, ..., a_n)` of the Hochschild coboundary. -/
def hochschildMidFace (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ) (j : Fin n)
    (f : HochschildCochain k A M n) : HochschildCochain k A M (n + 1) where
  toFun a := f (mergePair j a)
  map_update_add' a p x y := by
    classical
    by_cases hp1 : p.1 < j.1
    · let i0 : Fin n := ⟨p.1, lt_trans hp1 j.2⟩
      have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
        intro z; ext i; unfold mergePair
        by_cases hi : i = i0
        · subst hi
          have hlt : i0 < j := hp1
          have hpeq : i0.castSucc = p := Fin.ext rfl
          simp [hlt, hpeq]
        · rw [Function.update_of_ne hi]
          by_cases hlt : i < j
          · have hne : i.castSucc ≠ p := fun h => hi (Fin.ext (by simpa [i0] using congrArg Fin.val h))
            simp [hlt, Function.update_of_ne hne]
          · by_cases heq : i = j
            · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
            · have hne4 : i.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, heq, Function.update_of_ne hne4]
      simp [hu, f.map_update_add]
    · by_cases hp2 : p = j.castSucc
      · subst hp2
        have hu : ∀ z : A, mergePair j (Function.update a j.castSucc z) =
            Function.update (mergePair j a) j (z * a j.succ) := by
          intro z; ext i; unfold mergePair
          by_cases hi : i = j
          · subst hi
            have hne : i.succ ≠ i.castSucc := fun h => by have := congrArg Fin.val h; simp at this
            simp [Function.update_of_ne hne]
          · rw [Function.update_of_ne hi]
            by_cases hlt : i < j
            · have hne : i.castSucc ≠ j.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
              simp [hlt, Function.update_of_ne hne]
            · have hne4 : i.succ ≠ j.castSucc := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, hi, Function.update_of_ne hne4]
        simp [hu, add_mul, f.map_update_add]
      · by_cases hp3 : p = j.succ
        · subst hp3
          have hu : ∀ z : A, mergePair j (Function.update a j.succ z) =
              Function.update (mergePair j a) j (a j.castSucc * z) := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = j
            · subst hi
              have hne : i.castSucc ≠ i.succ := fun h => by have := congrArg Fin.val h; simp at this
              simp [Function.update_of_ne hne]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ j.succ := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · simp [hlt, hi]
          simp [hu, mul_add, f.map_update_add]
        · have hp4 : j.1 + 1 < p.1 := by
            have h1 : p.1 ≠ j.1 := fun h => hp2 (Fin.ext h)
            have h2 : p.1 ≠ j.1 + 1 := fun h => hp3 (Fin.ext h)
            omega
          let i0 : Fin n := ⟨p.1 - 1, by omega⟩
          have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = i0
            · subst hi
              have hlt : ¬ (i0 < j) := by show ¬ (p.1 - 1 < j.1); omega
              have hne : i0 ≠ j := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
              have hpeq : i0.succ = p := Fin.ext (by simp [i0]; omega)
              simp [hlt, hne, hpeq]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · by_cases heq : i = j
                · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
                · have hne4 : i.succ ≠ p := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [i0] at this ⊢; omega))
                  simp [hlt, heq, Function.update_of_ne hne4]
          simp [hu, f.map_update_add]
  map_update_smul' a p c x := by
    classical
    by_cases hp1 : p.1 < j.1
    · let i0 : Fin n := ⟨p.1, lt_trans hp1 j.2⟩
      have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
        intro z; ext i; unfold mergePair
        by_cases hi : i = i0
        · subst hi
          have hlt : i0 < j := hp1
          have hpeq : i0.castSucc = p := Fin.ext rfl
          simp [hlt, hpeq]
        · rw [Function.update_of_ne hi]
          by_cases hlt : i < j
          · have hne : i.castSucc ≠ p := fun h => hi (Fin.ext (by simpa [i0] using congrArg Fin.val h))
            simp [hlt, Function.update_of_ne hne]
          · by_cases heq : i = j
            · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
            · have hne4 : i.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, heq, Function.update_of_ne hne4]
      simp [hu, f.map_update_smul]
    · by_cases hp2 : p = j.castSucc
      · subst hp2
        have hu : ∀ z : A, mergePair j (Function.update a j.castSucc z) =
            Function.update (mergePair j a) j (z * a j.succ) := by
          intro z; ext i; unfold mergePair
          by_cases hi : i = j
          · subst hi
            have hne : i.succ ≠ i.castSucc := fun h => by have := congrArg Fin.val h; simp at this
            simp [Function.update_of_ne hne]
          · rw [Function.update_of_ne hi]
            by_cases hlt : i < j
            · have hne : i.castSucc ≠ j.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
              simp [hlt, Function.update_of_ne hne]
            · have hne4 : i.succ ≠ j.castSucc := fun h => by
                have := congrArg Fin.val h; simp at this
                have : j.1 ≤ i.1 := Nat.not_lt.mp hlt; omega
              simp [hlt, hi, Function.update_of_ne hne4]
        simp [hu, f.map_update_smul]
      · by_cases hp3 : p = j.succ
        · subst hp3
          have hu : ∀ z : A, mergePair j (Function.update a j.succ z) =
              Function.update (mergePair j a) j (a j.castSucc * z) := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = j
            · subst hi
              have hne : i.castSucc ≠ i.succ := fun h => by have := congrArg Fin.val h; simp at this
              simp [Function.update_of_ne hne]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ j.succ := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · simp [hlt, hi]
          simp [hu, f.map_update_smul]
        · have hp4 : j.1 + 1 < p.1 := by
            have h1 : p.1 ≠ j.1 := fun h => hp2 (Fin.ext h)
            have h2 : p.1 ≠ j.1 + 1 := fun h => hp3 (Fin.ext h)
            omega
          let i0 : Fin n := ⟨p.1 - 1, by omega⟩
          have hu : ∀ z : A, mergePair j (Function.update a p z) = Function.update (mergePair j a) i0 z := by
            intro z; ext i; unfold mergePair
            by_cases hi : i = i0
            · subst hi
              have hlt : ¬ (i0 < j) := by show ¬ (p.1 - 1 < j.1); omega
              have hne : i0 ≠ j := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
              have hpeq : i0.succ = p := Fin.ext (by simp [i0]; omega)
              simp [hlt, hne, hpeq]
            · rw [Function.update_of_ne hi]
              by_cases hlt : i < j
              · have hne : i.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; have : i.1 < j.1 := hlt; omega
                simp [hlt, Function.update_of_ne hne]
              · by_cases heq : i = j
                · have hne2 : j.castSucc ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  have hne3 : j.succ ≠ p := fun h => by have := congrArg Fin.val h; simp at this; omega
                  simp [heq, Function.update_of_ne hne2, Function.update_of_ne hne3]
                · have hne4 : i.succ ≠ p := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [i0] at this ⊢; omega))
                  simp [hlt, heq, Function.update_of_ne hne4]
          simp [hu, f.map_update_smul]

/-- Right face term `(a_0, ..., a_n) ↦ a_n • f(a_0, ..., a_{n-1})` of the Hochschild coboundary. -/
def hochschildRightFace (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ)
    (f : HochschildCochain k A M n) : HochschildCochain k A M (n + 1) where
  toFun a := a (Fin.last n) • f (a ∘ Fin.castSucc)
  map_update_add' a p x y := by
    classical
    refine Fin.lastCases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a (Fin.last n) z ∘ Fin.castSucc = a ∘ Fin.castSucc := by
        intro z; ext i; simp [Function.update, Fin.castSucc_ne_last]
      simp [hu, add_smul]
    · intro q
      have hu : ∀ z : A, Function.update a q.castSucc z ∘ Fin.castSucc = Function.update (a ∘ Fin.castSucc) q z := by
        intro z; ext i; by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update, hi, Fin.castSucc_inj]
      have hl : ∀ z : A, Function.update a q.castSucc z (Fin.last n) = a (Fin.last n) := fun z =>
        Function.update_of_ne (Fin.castSucc_ne_last q).symm z a
      simp [hu, hl, f.map_update_add, smul_add]
  map_update_smul' a p c x := by
    classical
    refine Fin.lastCases ?_ ?_ p
    · have hu : ∀ z : A, Function.update a (Fin.last n) z ∘ Fin.castSucc = a ∘ Fin.castSucc := by
        intro z; ext i; simp [Function.update, Fin.castSucc_ne_last]
      simp [hu, smul_assoc]
    · intro q
      have hu : ∀ z : A, Function.update a q.castSucc z ∘ Fin.castSucc = Function.update (a ∘ Fin.castSucc) q z := by
        intro z; ext i; by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update, hi, Fin.castSucc_inj]
      have hl : ∀ z : A, Function.update a q.castSucc z (Fin.last n) = a (Fin.last n) := fun z =>
        Function.update_of_ne (Fin.castSucc_ne_last q).symm z a
      rw [hu, hu, hl, hl, f.map_update_smul, smul_comm]

/-- The `n`-th Hochschild coboundary map `d^n : C^n(A, M) →ₗ[A] C^{n+1}(A, M)`. -/
def hochschildCoboundary (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ) :
    HochschildCochain k A M n →ₗ[A] HochschildCochain k A M (n + 1) where
  toFun f :=
    hochschildLeftFace k A M n f +
      (∑ j : Fin n, ((-1 : ℤ) ^ (j.1 + 1)) • hochschildMidFace k A M n j f) +
      ((-1 : ℤ) ^ (n + 1)) • hochschildRightFace k A M n f
  map_add' f g := by
    ext a
    simp only [add_apply, smul_apply, sum_apply,
      hochschildLeftFace, hochschildMidFace, hochschildRightFace, MultilinearMap.coe_mk,
      smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext a
    simp only [add_apply, smul_apply, sum_apply,
      hochschildLeftFace, hochschildMidFace, hochschildRightFace, MultilinearMap.coe_mk,
      RingHom.id_apply, smul_add, Finset.smul_sum]
    congr 1
    · congr 1
      · rw [smul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]
    · rw [smul_comm (a (Fin.last n)) r, smul_comm ((-1 : ℤ) ^ (n + 1)) r]

/-- The submodule of `n`-coboundaries inside `C^n(A, M)` (`⊥` for `n = 0`, `range d^{n-1}` for `n ≥ 1`). -/
def hochschildCoboundaries (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] :
    (n : ℕ) → Submodule A (HochschildCochain k A M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildCoboundary k A M n)

/-- The `n`-th Hochschild cohomology `HH^n(A, M)` as an `A`-module. -/
abbrev HochschildCohomology (k A M : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (n : ℕ) : Type :=
  (LinearMap.ker (hochschildCoboundary k A M n)) ⧸
    ((hochschildCoboundaries k A M n).comap
      (LinearMap.ker (hochschildCoboundary k A M n)).subtype)

/-- For a field `k`, a finitely generated commutative `k`-algebra `A`, and a finitely
generated `A`-module `M`, every Hochschild cohomology module `HH^n(A, M)` is finitely
generated as an `A`-module. -/
theorem main :
    ∀ (k : Type) [Field k]
      (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [Module.Finite A M] (n : ℕ),
      Module.Finite A (HochschildCohomology k A M n) := by
  sorry

end OMA.S_mo_139501
