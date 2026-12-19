import OMAStatements.S_mo_194247

open OMA.S_mo_194247
open RegularWreathProduct

namespace Proof194247

private abbrev Q := Multiplicative ℤ
private abbrev W := RegularWreathProduct Q Q
private abbrev t : Q := Multiplicative.ofAdd 1

private noncomputable def A : W := RegularWreathProduct.inl t

private noncomputable def B : W := by
  classical
  exact ⟨fun x => if x = 1 then t else 1, t⁻¹⟩

private noncomputable def f : FreeGroup (Fin 2) →* W :=
  FreeGroup.lift fun i => if i = 0 then A else B

private theorem fa : f (FreeGroup.of (0 : Fin 2)) = A := by simp [f]
private theorem fb : f (FreeGroup.of (1 : Fin 2)) = B := by simp [f]

private theorem d00 : d (0 : Fin 2) (FreeGroup.of 0) = 1 := by
  simp [d]
private theorem d01 : d (0 : Fin 2) (FreeGroup.of 1) = FreeGroup.of 0 := by
  simp [d]
private theorem d10 : d (1 : Fin 2) (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [d]
private theorem d11 : d (1 : Fin 2) (FreeGroup.of 1) = 1 := by
  simp [d]

private theorem right_one {x : FreeGroup (Fin 2)} (hx : x ∈ E 1) :
    (f x).right = 1 := by
  let h : FreeGroup (Fin 1) →* Q := FreeGroup.lift fun _ => t
  have he : (RegularWreathProduct.rightHom.comp f) =
      (h.comp (d 1)) * (h.comp (d 0))⁻¹ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp [fa, d10, d00, A, h, RegularWreathProduct.rightHom]
    · simp [fb, d11, d01, B, h, RegularWreathProduct.rightHom]
  have hh : d (0 : Fin 2) x = d (1 : Fin 2) x :=
    (Subgroup.mem_iInf.mp hx 1)
  have hv := DFunLike.congr_fun he x
  change (f x).right = h (d 1 x) * (h (d 0 x))⁻¹ at hv
  rw [hh, mul_inv_cancel] at hv
  exact hv

private def supp (w : W) : Set Q := {q | w.left q ≠ 1}

private theorem finite_mul {x y : W} (hx : (supp x).Finite) (hy : (supp y).Finite) :
    (supp (x * y)).Finite := by
  have hy' : ((fun q : Q => x.right⁻¹ * q) ⁻¹' supp y).Finite :=
    hy.preimage (fun a _ b _ h => mul_left_cancel h)
  apply (hx.union hy').subset
  intro q hq
  by_contra hn
  have h1 : x.left q = 1 := by
    by_contra h
    exact hn (Or.inl h)
  have h2 : y.left (x.right⁻¹ * q) = 1 := by
    by_contra h
    exact hn (Or.inr h)
  exact hq (by simp [RegularWreathProduct.mul_left, h1, h2])

private theorem finite_inv {x : W} (hx : (supp x).Finite) :
    (supp x⁻¹).Finite := by
  apply (hx.preimage (f := fun q : Q => x.right * q)
    (fun a _ b _ h => mul_left_cancel h)).subset
  intro q hq
  change x.left (x.right * q) ≠ 1
  intro h
  exact hq (by simp [RegularWreathProduct.inv_left, h])

private theorem finite_f (x : FreeGroup (Fin 2)) : (supp (f x)).Finite := by
  classical
  induction x using FreeGroup.induction_on with
  | C1 => simp [supp]
  | of i =>
    fin_cases i
    · simp [fa, supp, A]
    · change (supp (f (FreeGroup.of (1 : Fin 2)))).Finite
      rw [fb]
      apply (Set.finite_singleton (1 : Q)).subset
      intro q hq
      by_contra hn
      exact hq (by simp [B, show q ≠ 1 from hn])
  | inv_of i ih => rw [map_inv]; exact finite_inv ih
  | mul x y hx hy => rw [map_mul]; exact finite_mul hx hy

private theorem witness (q : Q) :
    ∃ x ∈ E 1, (f x).left q ≠ 1 := by
  classical
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let n : ℤ := q.toAdd
  have hq : t ^ n = q := by
    apply Multiplicative.toAdd.injective
    simp [n]
  refine ⟨a ^ n * (b * a) * (a ^ n)⁻¹, ?_, ?_⟩
  · apply Subgroup.mem_iInf.mpr
    intro i
    fin_cases i
    · rfl
    · change d (0 : Fin 2) _ = d (1 : Fin 2) _
      simp only [map_mul, map_inv, map_zpow, a, b, d00, d01, d10, d11, one_zpow,
        mul_one, one_mul, inv_one]
      group
  · have ha : A ^ n = (RegularWreathProduct.inl q : W) := by
      rw [A, ← map_zpow, hq]
    simp only [map_mul, map_inv, map_zpow, a, b, fa, fb, ha]
    simp [B, A, RegularWreathProduct.mul_left, RegularWreathProduct.inv_left,
      show t ≠ 1 by decide]

end Proof194247

open Proof194247

theorem OMA.solution : type_of% @OMA.S_mo_194247.main := by
  classical
  intro hf
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff _).mp hf
  have hU : (⋃ x ∈ s, supp (f x)).Finite :=
    hfin.biUnion fun x _ => finite_f x
  obtain ⟨q, hq⟩ := hU.exists_notMem
  let H : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := {x | (f x).right = 1 ∧ (f x).left q = 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change (f x).right = 1 ∧ (f x).left q = 1 at hx
        change (f y).right = 1 ∧ (f y).left q = 1 at hy
        change (f (x * y)).right = 1 ∧ (f (x * y)).left q = 1
        simp [hx, hy]
      inv_mem' := by
        intro x hx
        change (f x).right = 1 ∧ (f x).left q = 1 at hx
        change (f x⁻¹).right = 1 ∧ (f x⁻¹).left q = 1
        simp [hx] }
  have hle : E 1 ≤ H := by
    rw [← hs, Subgroup.closure_le]
    intro x hx
    refine ⟨right_one (hs ▸ Subgroup.subset_closure hx), ?_⟩
    by_contra hn
    exact hq (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hn⟩⟩)
  obtain ⟨x, hx, hne⟩ := witness q
  exact hne (hle hx).2
