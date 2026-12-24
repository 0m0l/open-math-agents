import OMAStatements.S_mo_54962
import Mathlib

/-!
# Disproof of MO 54962: Cohomologies associated to residually torsion-free nilpotent groups

Source: https://mathoverflow.net/questions/54962

We refute both Question 1 and Question 2 (`¬ (Q1 ∨ Q2)`) via the explicit finitely generated
residually torsion-free nilpotent group `G0 = ker(parity : F2 × F2 → ℤ/2ℤ)` and the Lie algebra
`L0 = FreeLieAlgebra ℚ (Fin 2) × FreeLieAlgebra ℚ (Fin 2)`:
* Part A: `G0` is finitely generated (5 generators) and residually torsion-free nilpotent
  (via the Magnus embedding of `F2` into unipotent truncated noncommutative power series).
* Part B: `dim_ℚ H²(G0, ℚ) ≥ 5` via five explicit `ℚ`-linearly independent 2-cocycles
  (four cross-factor cup products plus one parity-twisted cocycle from an affine `AffQ` extension).
* Part C: `dim_ℚ H²(L0, ℚ) ≤ 4` via the 4-dimensional cross-generator evaluation map on
  Chevalley-Eilenberg 2-cocycles (free Lie algebras have `H² = 0` by freeness of central
  extensions), hence `¬ GradedCohomologyIso G0 L0`.
* Part D: `G0` is 1-formal with Malcev associated graded `L0`:
  `MalcevLie G0 ≃ MalcevLie (F2 × F2) ≃ (MalcevLie F2)² ≃ (CompletedLie FL2)² ≃ CompletedLie Q4`
  where `Q4 ≃ L0` is the quadratic Lie algebra on 4 generators with 4 cross-commutator relations.
-/

noncomputable section

namespace Mo54962Proof

open OMA.S_mo_54962
instance instDecEqFreeMonoidFin2 : DecidableEq (FreeMonoid (Fin 2)) :=
  inferInstanceAs (DecidableEq (List (Fin 2)))

/-! ### Part A: The counterexample group `G0`, finite generation, and RTFN -/

abbrev F2 : Type := FreeGroup (Fin 2)
abbrev P2 : Type := F2 × F2

/-- Parity homomorphism `F2 →* Multiplicative (ZMod 2)` sending `0 ↦ 0, 1 ↦ 1`. -/
def parityF2 : F2 →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd (1 : ZMod 2)

/-- Product parity homomorphism `F2 × F2 →* Multiplicative (ZMod 2)`. -/
def parityP2 : P2 →* Multiplicative (ZMod 2) :=
  (parityF2.comp (MonoidHom.fst F2 F2)) * (parityF2.comp (MonoidHom.snd F2 F2))

/-- The index-2 subgroup `G0 = ker(parityP2) ≤ F2 × F2`. -/
def G0Sub : Subgroup P2 := parityP2.ker

abbrev G0 : Type := G0Sub

private lemma parityF2_of0 : parityF2 (FreeGroup.of 0) = 1 := by
  simp [parityF2]

private lemma parityF2_of1 : parityF2 (FreeGroup.of 1) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [parityF2]

private lemma zmod2_sq (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x) =
    Multiplicative.ofAdd (0 : ZMod 2)
  congr 1
  generalize ha : Multiplicative.toAdd x = a
  fin_cases a <;> rfl

private lemma zmod2_inv (x : Multiplicative (ZMod 2)) : x⁻¹ = x := by
  rw [inv_eq_iff_mul_eq_one, zmod2_sq]

private lemma mem_G0Sub_iff (u v : F2) : (u, v) ∈ G0Sub ↔ parityF2 u = parityF2 v := by
  change parityF2 u * parityF2 v = 1 ↔ parityF2 u = parityF2 v
  rw [mul_eq_one_iff_eq_inv, zmod2_inv]

private lemma parityF2_eq_or (w : F2) :
    parityF2 w = 1 ∨ parityF2 w = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : Multiplicative.toAdd (parityF2 w) = 0 ∨ Multiplicative.toAdd (parityF2 w) = 1 := by
    generalize ha : Multiplicative.toAdd (parityF2 w) = a
    fin_cases a <;> (dsimp only; first | (left; rfl) | (right; rfl))
  rcases h with h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; exact Multiplicative.toAdd.injective h

/-- The 5 explicit generators of `G0` inside `F2 × F2`. -/
def genSetP2 : Set P2 :=
  {(FreeGroup.of 0, 1), (FreeGroup.of 1 ^ 2, 1), (1, FreeGroup.of 0),
   (1, FreeGroup.of 1 ^ 2), (FreeGroup.of 1, FreeGroup.of 1)}

private lemma closure_genSetP2_eq_G0Sub : Subgroup.closure genSetP2 = G0Sub := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [genSetP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · change (FreeGroup.of 0, (1 : F2)) ∈ G0Sub; rw [mem_G0Sub_iff]; simp [parityF2_of0]
    · change (FreeGroup.of 1 ^ 2, (1 : F2)) ∈ G0Sub
      rw [mem_G0Sub_iff]; simp [sq, zmod2_sq]
    · change ((1 : F2), FreeGroup.of 0) ∈ G0Sub; rw [mem_G0Sub_iff]; simp [parityF2_of0]
    · change ((1 : F2), FreeGroup.of 1 ^ 2) ∈ G0Sub
      rw [mem_G0Sub_iff]; simp [sq, zmod2_sq]
    · change (FreeGroup.of 1, FreeGroup.of 1) ∈ G0Sub; rw [mem_G0Sub_iff]
  · set H := Subgroup.closure genSetP2
    have hga : ((FreeGroup.of 0 : F2), (1 : F2)) ∈ H :=
      Subgroup.subset_closure (by simp [genSetP2])
    have hgb2 : ((FreeGroup.of 1 ^ 2 : F2), (1 : F2)) ∈ H :=
      Subgroup.subset_closure (by simp [genSetP2])
    have hgc : ((1 : F2), (FreeGroup.of 0 : F2)) ∈ H :=
      Subgroup.subset_closure (by simp [genSetP2])
    have hgd2 : ((1 : F2), (FreeGroup.of 1 ^ 2 : F2)) ∈ H :=
      Subgroup.subset_closure (by simp [genSetP2])
    have hgbd : ((FreeGroup.of 1 : F2), (FreeGroup.of 1 : F2)) ∈ H :=
      Subgroup.subset_closure (by simp [genSetP2])
    have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
      intro h; exact absurd (congrArg Multiplicative.toAdd h) (by decide)
    have hleft : ∀ w : F2,
        (parityF2 w = 1 → (w, (1 : F2)) ∈ H) ∧
        (parityF2 w ≠ 1 → (w, (FreeGroup.of 1 : F2)) ∈ H) := by
      intro w
      refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
      · exact ⟨fun _ => H.one_mem, fun h => (h (map_one _)).elim⟩
      · intro i
        fin_cases i
        · exact ⟨fun _ => hga, fun h => (h parityF2_of0).elim⟩
        · exact ⟨fun h => (hne1 (parityF2_of1.symm.trans h)).elim, fun _ => hgbd⟩
      · intro i ih
        have hinv_p : parityF2 (FreeGroup.of i)⁻¹ = parityF2 (FreeGroup.of i) := by
          rw [map_inv, zmod2_inv]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hinv_p] at h
          have hm : (FreeGroup.of i, (1 : F2))⁻¹ ∈ H := H.inv_mem (ih.1 h)
          simpa using hm
        · rw [hinv_p] at h
          have hm : (FreeGroup.of i, (FreeGroup.of 1 : F2))⁻¹ * (1, FreeGroup.of 1 ^ 2) ∈ H :=
            H.mul_mem (H.inv_mem (ih.2 h)) hgd2
          have hsimp : (FreeGroup.of i, (FreeGroup.of 1 : F2))⁻¹ * (1, FreeGroup.of 1 ^ 2) =
              ((FreeGroup.of i)⁻¹, FreeGroup.of 1) := by
            ext <;> simp [sq]
          exact hsimp ▸ hm
      · intro x y ihx ihy
        rcases parityF2_eq_or x with hx | hx <;> rcases parityF2_eq_or y with hy | hy
        · have hxy : parityF2 (x * y) = 1 := by rw [map_mul, hx, hy, mul_one]
          refine ⟨fun _ => ?_, fun h => (h hxy).elim⟩
          simpa using H.mul_mem (ihx.1 hx) (ihy.1 hy)
        · have hne : parityF2 y ≠ 1 := hy.symm ▸ hne1
          have hxy : parityF2 (x * y) ≠ 1 := by rw [map_mul, hx, one_mul]; exact hne
          refine ⟨fun h => (hxy h).elim, fun _ => ?_⟩
          simpa using H.mul_mem (ihx.1 hx) (ihy.2 hne)
        · have hne : parityF2 x ≠ 1 := hx.symm ▸ hne1
          have hxy : parityF2 (x * y) ≠ 1 := by rw [map_mul, hy, mul_one]; exact hne
          refine ⟨fun h => (hxy h).elim, fun _ => ?_⟩
          simpa using H.mul_mem (ihx.2 hne) (ihy.1 hy)
        · have hnex : parityF2 x ≠ 1 := hx.symm ▸ hne1
          have hney : parityF2 y ≠ 1 := hy.symm ▸ hne1
          have hxy : parityF2 (x * y) = 1 := by rw [map_mul, hx, hy, zmod2_sq]
          refine ⟨fun _ => ?_, fun h => (h hxy).elim⟩
          have hm : ((x, (FreeGroup.of 1 : F2)) * (y, (FreeGroup.of 1 : F2))) *
              ((1 : F2), (FreeGroup.of 1 : F2) ^ 2)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem (ihx.2 hnex) (ihy.2 hney)) (H.inv_mem hgd2)
          have hsimp : ((x, (FreeGroup.of 1 : F2)) * (y, (FreeGroup.of 1 : F2))) *
              ((1 : F2), (FreeGroup.of 1 : F2) ^ 2)⁻¹ = (x * y, (1 : F2)) := by
            ext <;> simp [sq]
          exact hsimp ▸ hm
    have hright : ∀ w : F2,
        (parityF2 w = 1 → ((1 : F2), w) ∈ H) ∧
        (parityF2 w ≠ 1 → ((FreeGroup.of 1 : F2), w) ∈ H) := by
      intro w
      refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
      · exact ⟨fun _ => H.one_mem, fun h => (h (map_one _)).elim⟩
      · intro i
        fin_cases i
        · exact ⟨fun _ => hgc, fun h => (h parityF2_of0).elim⟩
        · exact ⟨fun h => (hne1 (parityF2_of1.symm.trans h)).elim, fun _ => hgbd⟩
      · intro i ih
        have hinv_p : parityF2 (FreeGroup.of i)⁻¹ = parityF2 (FreeGroup.of i) := by
          rw [map_inv, zmod2_inv]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [hinv_p] at h
          have hm : ((1 : F2), FreeGroup.of i)⁻¹ ∈ H := H.inv_mem (ih.1 h)
          simpa using hm
        · rw [hinv_p] at h
          have hm : ((FreeGroup.of 1 : F2), FreeGroup.of i)⁻¹ * (FreeGroup.of 1 ^ 2, 1) ∈ H :=
            H.mul_mem (H.inv_mem (ih.2 h)) hgb2
          have hsimp : ((FreeGroup.of 1 : F2), FreeGroup.of i)⁻¹ * (FreeGroup.of 1 ^ 2, 1) =
              (FreeGroup.of 1, (FreeGroup.of i)⁻¹) := by
            ext <;> simp [sq]
          exact hsimp ▸ hm
      · intro x y ihx ihy
        rcases parityF2_eq_or x with hx | hx <;> rcases parityF2_eq_or y with hy | hy
        · have hxy : parityF2 (x * y) = 1 := by rw [map_mul, hx, hy, mul_one]
          refine ⟨fun _ => ?_, fun h => (h hxy).elim⟩
          simpa using H.mul_mem (ihx.1 hx) (ihy.1 hy)
        · have hne : parityF2 y ≠ 1 := hy.symm ▸ hne1
          have hxy : parityF2 (x * y) ≠ 1 := by rw [map_mul, hx, one_mul]; exact hne
          refine ⟨fun h => (hxy h).elim, fun _ => ?_⟩
          simpa using H.mul_mem (ihx.1 hx) (ihy.2 hne)
        · have hne : parityF2 x ≠ 1 := hx.symm ▸ hne1
          have hxy : parityF2 (x * y) ≠ 1 := by rw [map_mul, hy, mul_one]; exact hne
          refine ⟨fun h => (hxy h).elim, fun _ => ?_⟩
          simpa using H.mul_mem (ihx.2 hne) (ihy.1 hy)
        · have hnex : parityF2 x ≠ 1 := hx.symm ▸ hne1
          have hney : parityF2 y ≠ 1 := hy.symm ▸ hne1
          have hxy : parityF2 (x * y) = 1 := by rw [map_mul, hx, hy, zmod2_sq]
          refine ⟨fun _ => ?_, fun h => (h hxy).elim⟩
          have hm : (((FreeGroup.of 1 : F2), x) * ((FreeGroup.of 1 : F2), y)) *
              ((FreeGroup.of 1 : F2) ^ 2, (1 : F2))⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem (ihx.2 hnex) (ihy.2 hney)) (H.inv_mem hgb2)
          have hsimp : (((FreeGroup.of 1 : F2), x) * ((FreeGroup.of 1 : F2), y)) *
              ((FreeGroup.of 1 : F2) ^ 2, (1 : F2))⁻¹ = ((1 : F2), x * y) := by
            ext <;> simp [sq]
          exact hsimp ▸ hm
    rintro ⟨u, v⟩ huv
    rw [mem_G0Sub_iff] at huv
    by_cases hu : parityF2 u = 1
    · have hv : parityF2 v = 1 := huv.symm.trans hu
      have hm := H.mul_mem ((hleft u).1 hu) ((hright v).1 hv)
      simpa using hm
    · have hv : parityF2 v ≠ 1 := by rwa [← huv]
      have hm := H.mul_mem (H.mul_mem ((hleft u).2 hu) (H.inv_mem hgbd)) ((hright v).2 hv)
      have hsimp : (u, (FreeGroup.of 1 : F2)) * ((FreeGroup.of 1 : F2), (FreeGroup.of 1 : F2))⁻¹ *
          ((FreeGroup.of 1 : F2), v) = (u, v) := by
        ext <;> simp
      exact hsimp ▸ hm

private lemma G0_fg : Group.FG G0 := by
  rw [Group.fg_iff_subgroup_fg, ← closure_genSetP2_eq_G0Sub]
  refine ⟨{(FreeGroup.of 0, 1), (FreeGroup.of 1 ^ 2, 1), (1, FreeGroup.of 0),
    (1, FreeGroup.of 1 ^ 2), (FreeGroup.of 1, FreeGroup.of 1)}, ?_⟩
  simp [genSetP2]

/-! #### Truncated noncommutative power series `ℚ⟨⟨X₀, X₁⟩⟩ / (X₀, X₁)^n` and Magnus RTFN -/

abbrev FreeA2 : Type := MonoidAlgebra ℚ (FreeMonoid (Fin 2))

private lemma list_split_eq_iff {α : Type*} {w u v : List α} :
    u ++ v = w ↔ u.length ≤ w.length ∧ u = w.take u.length ∧ v = w.drop u.length := by
  constructor
  · rintro rfl; exact ⟨by simp, by simp, by simp⟩
  · rintro ⟨_, hu, hv⟩; rw [hu, hv, List.take_append_drop]

private lemma freeA2_mul_apply (p q : FreeA2) (w : FreeMonoid (Fin 2)) :
    (p * q).coeff w =
      ∑ i ∈ Finset.range (w.length + 1),
        p.coeff (FreeMonoid.ofList (w.toList.take i)) *
        q.coeff (FreeMonoid.ofList (w.toList.drop i)) := by
  let s : Finset (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) :=
    (Finset.range (w.length + 1)).image fun i =>
      (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))
  have hs : ∀ {x : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)}, x ∈ s ↔ x.1 * x.2 = w := by
    intro ⟨u, v⟩
    simp only [s, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, _, rfl, rfl⟩
      show FreeMonoid.ofList (w.toList.take i ++ w.toList.drop i) = w
      rw [List.take_append_drop]; exact FreeMonoid.ofList_toList w
    · intro huv
      have hl : u.toList ++ v.toList = w.toList := congrArg FreeMonoid.toList huv
      obtain ⟨hle, hu, hv⟩ := list_split_eq_iff.mp hl
      refine ⟨u.length, Nat.lt_succ_of_le hle, ?_, ?_⟩
      · exact FreeMonoid.toList.injective hu.symm
      · exact FreeMonoid.toList.injective hv.symm
  rw [MonoidAlgebra.coeff_mul_antidiag p q w s hs]
  dsimp only [s]
  rw [Finset.sum_image]
  intro i hi j hj hij
  have hli : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlj : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := congrArg (fun x : FreeMonoid (Fin 2) × FreeMonoid (Fin 2) => x.1.toList.length) hij
  simpa [List.length_take_of_le hli, List.length_take_of_le hlj] using h1

private lemma mul_coeff_eq_of_lt {n : ℕ} {f₁ g₁ f₂ g₂ : FreeA2}
    (h1 : ∀ w : FreeMonoid (Fin 2), w.length < n → f₁.coeff w = g₁.coeff w)
    (h2 : ∀ w : FreeMonoid (Fin 2), w.length < n → f₂.coeff w = g₂.coeff w)
    (w : FreeMonoid (Fin 2)) (hw : w.length < n) :
    (f₁ * f₂).coeff w = (g₁ * g₂).coeff w := by
  rw [freeA2_mul_apply, freeA2_mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : (FreeMonoid.ofList (w.toList.take i)).length < n :=
    lt_of_le_of_lt (List.length_take_le' i w.toList) hw
  have hd : (FreeMonoid.ofList (w.toList.drop i)).length < n :=
    lt_of_le_of_lt
      (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _) hw
  rw [h1 _ ht, h2 _ hd]

private lemma add_coeff_eq_of_lt {n : ℕ} {f₁ g₁ f₂ g₂ : FreeA2}
    (h1 : ∀ w : FreeMonoid (Fin 2), w.length < n → f₁.coeff w = g₁.coeff w)
    (h2 : ∀ w : FreeMonoid (Fin 2), w.length < n → f₂.coeff w = g₂.coeff w)
    (w : FreeMonoid (Fin 2)) (hw : w.length < n) :
    (f₁ + f₂).coeff w = (g₁ + g₂).coeff w := by
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, h1 w hw, h2 w hw]

/-- Congruence modulo words of length `≥ n` on `MonoidAlgebra ℚ (FreeMonoid (Fin 2))`. -/
def truncCon (n : ℕ) : RingCon FreeA2 where
  r f g := ∀ w : FreeMonoid (Fin 2), w.length < n → f.coeff w = g.coeff w
  iseqv :=
    ⟨fun _ _ _ => rfl,
     fun h w hw => (h w hw).symm,
     fun h1 h2 w hw => (h1 w hw).trans (h2 w hw)⟩
  add' h1 h2 w hw := add_coeff_eq_of_lt h1 h2 w hw
  mul' h1 h2 w hw := mul_coeff_eq_of_lt h1 h2 w hw

abbrev TruncA2 (n : ℕ) : Type := (truncCon n).Quotient

/-- Well-defined coefficient extraction for words of length `< n` in `TruncA2 n`. -/
def truncCoeff {n : ℕ} (w : FreeMonoid (Fin 2)) (hw : w.length < n) (x : TruncA2 n) : ℚ :=
  Quotient.liftOn' x (fun f => f.coeff w) fun _ _ h => h w hw

private lemma truncCoeff_mk {n : ℕ} (w : FreeMonoid (Fin 2)) (hw : w.length < n) (f : FreeA2) :
    truncCoeff w hw ((truncCon n).mkₐ ℚ f) = f.coeff w := rfl

private lemma truncCoeff_mk' {n : ℕ} (w : FreeMonoid (Fin 2)) (hw : w.length < n) (f : FreeA2) :
    truncCoeff w hw ((truncCon n).mk' f) = f.coeff w := rfl

private lemma trunc_ext {n : ℕ} {x y : TruncA2 n}
    (h : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), truncCoeff w hw x = truncCoeff w hw y) :
    x = y := by
  induction x using Quotient.inductionOn' with
  | h f =>
    induction y using Quotient.inductionOn' with
    | h g => exact Quotient.sound' fun w hw => h w hw

private lemma freeA2_one_apply (w : FreeMonoid (Fin 2)) :
    (1 : FreeA2).coeff w = if w = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : w = 1 <;> simp [h, eq_comm]

private lemma freeA2_pow_zero_of_lt {x : FreeA2} (hx : x.coeff 1 = 0) :
    ∀ (k : ℕ) (w : FreeMonoid (Fin 2)), w.length < k → (x ^ k).coeff w = 0 := by
  intro k
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw
    rw [pow_succ, freeA2_mul_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hiw : i = w.length
    · subst hiw
      have hdrop : FreeMonoid.ofList (w.toList.drop w.length) = 1 := by
        show FreeMonoid.ofList (w.toList.drop w.toList.length) = FreeMonoid.ofList []
        rw [List.drop_length]
      rw [hdrop, hx, mul_zero]
    · have hlt : (FreeMonoid.ofList (w.toList.take i)).length < k := by
        show (w.toList.take i).length < k
        rw [List.length_take_of_le hle]; omega
      rw [ih _ hlt, zero_mul]

private lemma truncCoeff_one {n : ℕ} (hn : 0 < n) : truncCoeff (n := n) 1 hn 1 = 1 := by
  show (1 : FreeA2).coeff 1 = 1
  rw [freeA2_one_apply, if_pos rfl]

private lemma truncCoeff_mul_one {n : ℕ} (hn : 0 < n) (x y : TruncA2 n) :
    truncCoeff 1 hn (x * y) = truncCoeff 1 hn x * truncCoeff 1 hn y := by
  rcases (truncCon n).mk'_surjective x with ⟨f, rfl⟩
  rcases (truncCon n).mk'_surjective y with ⟨g, rfl⟩
  change (f * g).coeff 1 = f.coeff 1 * g.coeff 1
  rw [freeA2_mul_apply]; simp

private lemma unipotent_mul_mem {n : ℕ} (hn : 0 < n) {u v : (TruncA2 n)ˣ}
    (hu : truncCoeff 1 hn u.val = 1) (hv : truncCoeff 1 hn v.val = 1) :
    truncCoeff 1 hn (u * v).val = 1 := by
  change truncCoeff 1 hn (u.val * v.val) = 1
  rw [truncCoeff_mul_one, hu, hv, mul_one]

private lemma unipotent_inv_mem {n : ℕ} (hn : 0 < n) {u : (TruncA2 n)ˣ}
    (hu : truncCoeff 1 hn u.val = 1) : truncCoeff 1 hn u⁻¹.val = 1 := by
  have h : truncCoeff 1 hn (u.val * u⁻¹.val) = 1 := by
    rw [u.mul_inv]; exact truncCoeff_one hn
  rw [truncCoeff_mul_one, hu, one_mul] at h
  exact h

/-- The group `unipotentSubgroup n hn` of units of `TruncA2 n` with constant term `1`. -/
def unipotentSubgroup (n : ℕ) (hn : 0 < n) : Subgroup (TruncA2 n)ˣ where
  carrier := { u | truncCoeff 1 hn u.val = 1 }
  one_mem' := truncCoeff_one hn
  mul_mem' := unipotent_mul_mem hn
  inv_mem' := unipotent_inv_mem hn

/-- Geometric series inverse in `FreeA2` for `f` with `f.coeff 1 = 1`. -/
def geomInv (n : ℕ) (f : FreeA2) : FreeA2 :=
  ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • (f - 1) ^ k

private lemma mul_geomInv_trunc {n : ℕ} {f : FreeA2} (hf : f.coeff 1 = 1) :
    (truncCon n).mkₐ ℚ f * (truncCon n).mkₐ ℚ (geomInv n f) = 1 := by
  rw [← map_mul]
  apply Quotient.sound'
  intro w hw
  set x := f - 1
  have hx1 : x.coeff 1 = 0 := by simp [x, hf]
  have hmul : f * geomInv n f = 1 - (-1 : ℚ) ^ n • x ^ n := by
    have hfeq : f = 1 + x := by simp [x]
    change f * ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • x ^ k = _
    conv_lhs => rw [hfeq]
    simp only [Finset.mul_sum, add_mul, one_mul]
    have hshift : ∀ k, x * ((-1 : ℚ) ^ k • x ^ k) = -((-1 : ℚ) ^ (k + 1) • x ^ (k + 1)) := by
      intro k
      rw [Algebra.mul_smul_comm, ← pow_succ', pow_succ (-1 : ℚ), mul_neg_one, neg_smul, neg_neg]
    simp_rw [hshift, ← sub_eq_add_neg]
    have htel := Finset.sum_range_sub' (fun k => (-1 : ℚ) ^ k • x ^ k) n
    rw [htel, pow_zero, pow_zero, one_smul]
  rw [hmul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, freeA2_pow_zero_of_lt hx1 n w hw, smul_zero, sub_zero]

private lemma geomInv_mul_trunc {n : ℕ} {f : FreeA2} (hf : f.coeff 1 = 1) :
    (truncCon n).mkₐ ℚ (geomInv n f) * (truncCon n).mkₐ ℚ f = 1 := by
  rw [← map_mul]
  apply Quotient.sound'
  intro w hw
  set x := f - 1
  have hx1 : x.coeff 1 = 0 := by simp [x, hf]
  have hmul : geomInv n f * f = 1 - (-1 : ℚ) ^ n • x ^ n := by
    have hfeq : f = 1 + x := by simp [x]
    change (∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • x ^ k) * f = _
    conv_lhs => rw [hfeq]
    rw [Finset.sum_mul]
    simp only [mul_add, mul_one]
    have hshift : ∀ k, ((-1 : ℚ) ^ k • x ^ k) * x = -((-1 : ℚ) ^ (k + 1) • x ^ (k + 1)) := by
      intro k
      rw [Algebra.smul_mul_assoc, ← pow_succ, pow_succ (-1 : ℚ), mul_neg_one, neg_smul, neg_neg]
    simp_rw [hshift, ← sub_eq_add_neg]
    have htel := Finset.sum_range_sub' (fun k => (-1 : ℚ) ^ k • x ^ k) n
    rw [htel, pow_zero, pow_zero, one_smul]
  rw [hmul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, freeA2_pow_zero_of_lt hx1 n w hw, smul_zero, sub_zero]

/-- Lift any `f : FreeA2` with `f.coeff 1 = 1` to `unipotentSubgroup n hn`. -/
def mkUnipotent (n : ℕ) (hn : 0 < n) (f : FreeA2) (hf : f.coeff 1 = 1) :
    unipotentSubgroup n hn :=
  ⟨{ val := (truncCon n).mkₐ ℚ f
     inv := (truncCon n).mkₐ ℚ (geomInv n f)
     val_inv := mul_geomInv_trunc hf
     inv_val := geomInv_mul_trunc hf },
   hf⟩


private lemma sum_range_succ_eq_first_last {m : ℕ} (hm : 0 < m) (F : ℕ → ℚ)
    (hmid : ∀ i, 0 < i → i < m → F i = 0) :
    ∑ i ∈ Finset.range (m + 1), F i = F 0 + F m := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hz : ∑ k ∈ Finset.range m', F (k + 1) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      exact hmid (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ (Finset.mem_range.mp hk))
    rw [hz, zero_add, add_comm]

private lemma unipFilt_one_mem {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw (1 : unipotentSubgroup n hn).1.val = 0 := by
  intro w _ hpos _
  show (1 : FreeA2).coeff w = 0
  rw [freeA2_one_apply, if_neg]
  intro heq; subst heq; simp at hpos

private lemma unipFilt_mul_mem {n : ℕ} (hn : 0 < n) (k : ℕ)
    {u v : unipotentSubgroup n hn}
    (hu : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw u.1.val = 0)
    (hv : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw v.1.val = 0) :
    ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw (u * v).1.val = 0 := by
  intro w hw hpos hlt
  rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
  rcases (truncCon n).mk'_surjective v.1.val with ⟨g, hg⟩
  have hf' : ∀ z : FreeMonoid (Fin 2), 0 < z.length → z.length < k → z.length < n →
      f.coeff z = 0 := fun z h1 h2 h3 => by have := hu z h3 h1 h2; rwa [← hf] at this
  have hg' : ∀ z : FreeMonoid (Fin 2), 0 < z.length → z.length < k → z.length < n →
      g.coeff z = 0 := fun z h1 h2 h3 => by have := hv z h3 h1 h2; rwa [← hg] at this
  change truncCoeff w hw (u.1.val * v.1.val) = 0
  rw [← hf, ← hg, ← map_mul]
  change (f * g).coeff w = 0
  rw [freeA2_mul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · subst hi0
    have hdrop : FreeMonoid.ofList (w.toList.drop 0) = w := rfl
    rw [hdrop, hg' w hpos hlt hw, mul_zero]
  · have ht_pos : 0 < (FreeMonoid.ofList (w.toList.take i)).length := by
      show 0 < (w.toList.take i).length; rw [List.length_take_of_le hle]; omega
    have ht_lt : (FreeMonoid.ofList (w.toList.take i)).length < k :=
      lt_of_le_of_lt (List.length_take_le' i w.toList) hlt
    have ht_n : (FreeMonoid.ofList (w.toList.take i)).length < n :=
      lt_of_le_of_lt (List.length_take_le' i w.toList) hw
    rw [hf' _ ht_pos ht_lt ht_n, zero_mul]

private lemma unipFilt_inv_mem {n : ℕ} (hn : 0 < n) (k : ℕ)
    {u : unipotentSubgroup n hn}
    (hu : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw u.1.val = 0) :
    ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), 0 < w.length → w.length < k →
      truncCoeff w hw u⁻¹.1.val = 0 := by
  rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
  rcases (truncCon n).mk'_surjective u⁻¹.1.val with ⟨g, hg⟩
  have hf1 : f.coeff 1 = 1 := by
    have h : truncCoeff 1 hn u.1.val = 1 := u.2
    rwa [← hf] at h
  have hfg : ∀ (w : FreeMonoid (Fin 2)), w.length < n → (f * g).coeff w = (1 : FreeA2).coeff w := by
    intro w hw
    have hm : truncCoeff w hw (u.1.val * u⁻¹.1.val) = truncCoeff w hw 1 := by
      have hu1 : u.1.val * u⁻¹.1.val = 1 := by change (u * u⁻¹).1.val = 1; rw [mul_inv_cancel]; rfl
      rw [hu1]
    rw [← hf, ← hg, ← map_mul] at hm
    exact hm
  have hstrong : ∀ m : ℕ, ∀ (w : FreeMonoid (Fin 2)),
      w.length = m → w.length < n → 0 < w.length → w.length < k → g.coeff w = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m _ =>
      intro w _ hw hpos hlt
      have h0 : (f * g).coeff w = 0 := by
        rw [hfg w hw, freeA2_one_apply, if_neg]
        intro heq; subst heq; simp at hpos
      rw [freeA2_mul_apply] at h0
      have hsplit : ∑ i ∈ Finset.range (w.length + 1),
          f.coeff (FreeMonoid.ofList (w.toList.take i)) *
          g.coeff (FreeMonoid.ofList (w.toList.drop i)) =
          f.coeff 1 * g.coeff w := by
        rw [Finset.sum_eq_single 0]
        · rfl
        · intro i hi hi0
          have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have htp : 0 < (FreeMonoid.ofList (w.toList.take i)).length := by
            show 0 < (w.toList.take i).length; rw [List.length_take_of_le hle]; omega
          have htl : (FreeMonoid.ofList (w.toList.take i)).length < k :=
            lt_of_le_of_lt (List.length_take_le' i w.toList) hlt
          have htn : (FreeMonoid.ofList (w.toList.take i)).length < n :=
            lt_of_le_of_lt (List.length_take_le' i w.toList) hw
          have hfz : f.coeff (FreeMonoid.ofList (w.toList.take i)) = 0 := by
            have := hu _ htn htp htl; rwa [← hf] at this
          rw [hfz, zero_mul]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
      rw [hsplit, hf1, one_mul] at h0
      exact h0
  intro w hw hpos hlt
  rw [← hg]
  exact hstrong w.length w rfl hw hpos hlt

def unipFilt (n : ℕ) (hn : 0 < n) (k : ℕ) : Subgroup (unipotentSubgroup n hn) where
  carrier := { u | ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
    0 < w.length → w.length < k → truncCoeff w hw u.1.val = 0 }
  one_mem' := unipFilt_one_mem hn k
  mul_mem' := unipFilt_mul_mem hn k
  inv_mem' := unipFilt_inv_mem hn k

private lemma unipotent_isNilpotent (n : ℕ) (hn : 0 < n) :
    Group.IsNilpotent (unipotentSubgroup n hn) := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  refine ⟨n, fun m => unipFilt n hn (m + 1), ?_, ?_⟩
  · constructor
    · ext u; simp only [unipFilt, Subgroup.mem_mk, Subgroup.mem_top, iff_true]
      intro w _ h1 h2; omega
    · intro u k hu v
      change u * v * u⁻¹ * v⁻¹ ∈ unipFilt n hn (k + 2)
      have hcomm : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), w.length < k + 2 →
          truncCoeff w hw (v * u).1.val = truncCoeff w hw (u * v).1.val := by
        intro w hw hlt
        rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
        rcases (truncCon n).mk'_surjective v.1.val with ⟨g, hg⟩
        have hf1 : f.coeff 1 = 1 := by have h : truncCoeff 1 hn u.1.val = 1 := u.2; rwa [← hf] at h
        have hg1 : g.coeff 1 = 1 := by have h : truncCoeff 1 hn v.1.val = 1 := v.2; rwa [← hg] at h
        have hf0 : ∀ z : FreeMonoid (Fin 2), 0 < z.length → z.length < k + 1 →
            z.length < n → f.coeff z = 0 :=
          fun z h1 h2 h3 => by have := hu z h3 h1 h2; rwa [← hf] at this
        change truncCoeff w hw (v.1.val * u.1.val) = truncCoeff w hw (u.1.val * v.1.val)
        rw [← hf, ← hg, ← map_mul, ← map_mul]
        change (g * f).coeff w = (f * g).coeff w
        rw [freeA2_mul_apply, freeA2_mul_apply]
        by_cases hw0 : w.length = 0
        · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hw0)
          subst hw1; simp [mul_comm]
        · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw0
          have hL : ∑ i ∈ Finset.range (w.length + 1),
              g.coeff (FreeMonoid.ofList (w.toList.take i)) *
              f.coeff (FreeMonoid.ofList (w.toList.drop i)) =
              g.coeff 1 * f.coeff w + g.coeff w * f.coeff 1 := by
            rw [sum_range_succ_eq_first_last hpos]
            · have htw : FreeMonoid.ofList (w.toList.take w.length) = w := by
                show FreeMonoid.ofList (w.toList.take w.toList.length) = w; simp
              have hdw : FreeMonoid.ofList (w.toList.drop w.length) = 1 := by
                show FreeMonoid.ofList (w.toList.drop w.toList.length) = FreeMonoid.ofList []; simp
              rw [htw, hdw]; rfl
            · intro i hi0 hiw
              have hwl : w.toList.length = w.length := rfl
              have hdp : 0 < (FreeMonoid.ofList (w.toList.drop i)).length := by
                show 0 < (w.toList.drop i).length; rw [List.length_drop, hwl]; omega
              have hdl : (FreeMonoid.ofList (w.toList.drop i)).length < k + 1 := by
                show (w.toList.drop i).length < k + 1; rw [List.length_drop, hwl]; omega
              have hdn : (FreeMonoid.ofList (w.toList.drop i)).length < n :=
                lt_of_le_of_lt
                  (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _)
                  hw
              rw [hf0 _ hdp hdl hdn, mul_zero]
          have hR : ∑ i ∈ Finset.range (w.length + 1),
              f.coeff (FreeMonoid.ofList (w.toList.take i)) *
              g.coeff (FreeMonoid.ofList (w.toList.drop i)) =
              f.coeff 1 * g.coeff w + f.coeff w * g.coeff 1 := by
            rw [sum_range_succ_eq_first_last hpos]
            · have htw : FreeMonoid.ofList (w.toList.take w.length) = w := by
                show FreeMonoid.ofList (w.toList.take w.toList.length) = w; simp
              have hdw : FreeMonoid.ofList (w.toList.drop w.length) = 1 := by
                show FreeMonoid.ofList (w.toList.drop w.toList.length) = FreeMonoid.ofList []; simp
              rw [htw, hdw]; rfl
            · intro i hi0 hiw
              have hle : i ≤ w.length := le_of_lt hiw
              have htp : 0 < (FreeMonoid.ofList (w.toList.take i)).length := by
                show 0 < (w.toList.take i).length; rw [List.length_take_of_le hle]; omega
              have htl : (FreeMonoid.ofList (w.toList.take i)).length < k + 1 := by
                show (w.toList.take i).length < k + 1; rw [List.length_take_of_le hle]; omega
              have htn : (FreeMonoid.ofList (w.toList.take i)).length < n :=
                lt_of_le_of_lt (List.length_take_le' i w.toList) hw
              rw [hf0 _ htp htl htn, zero_mul]
          rw [hL, hR, hf1, hg1]; ring
      have hcomm_eq : u * v * u⁻¹ * v⁻¹ = (u * v) * (v * u)⁻¹ := by group
      rw [hcomm_eq]
      intro w hw hpos hlt
      rcases (truncCon n).mk'_surjective ((u * v) * (v * u)⁻¹).1.val with ⟨c, hc⟩
      rcases (truncCon n).mk'_surjective (v * u).1.val with ⟨d, hd⟩
      have hd1 : d.coeff 1 = 1 := by
        have h : truncCoeff 1 hn (v * u).1.val = 1 := (v * u).2; rwa [← hd] at h
      have hcd : ∀ z : FreeMonoid (Fin 2), z.length < n → z.length < k + 2 →
          (c * d).coeff z = d.coeff z := by
        intro z hz hzl
        have hm : truncCoeff z hz (((u * v) * (v * u)⁻¹).1.val * (v * u).1.val) =
            truncCoeff z hz (u * v).1.val := by
          have : ((u * v) * (v * u)⁻¹) * (v * u) = u * v := inv_mul_cancel_right _ _
          exact congrArg (fun t : unipotentSubgroup n hn => truncCoeff z hz t.1.val) this
        rw [← hc, ← hd, ← map_mul] at hm
        have h2 := (hcomm z hz hzl).symm
        rw [← hd] at h2
        exact hm.trans h2
      have hstrong : ∀ m : ℕ, ∀ z : FreeMonoid (Fin 2),
          z.length = m → z.length < n → 0 < z.length → z.length < k + 2 → c.coeff z = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro z hzm hz hzpos hzlt
          have hdz := hcd z hz hzlt
          rw [freeA2_mul_apply] at hdz
          have hsum : ∑ i ∈ Finset.range (z.length + 1),
              c.coeff (FreeMonoid.ofList (z.toList.take i)) *
              d.coeff (FreeMonoid.ofList (z.toList.drop i)) =
              c.coeff 1 * d.coeff z + c.coeff z * d.coeff 1 := by
            rw [sum_range_succ_eq_first_last hzpos]
            · have htz : FreeMonoid.ofList (z.toList.take z.length) = z := by
                show FreeMonoid.ofList (z.toList.take z.toList.length) = z; simp
              have hdz : FreeMonoid.ofList (z.toList.drop z.length) = 1 := by
                show FreeMonoid.ofList (z.toList.drop z.toList.length) = FreeMonoid.ofList []; simp
              rw [htz, hdz]; rfl
            · intro i hi0 hiz
              have hle : i ≤ z.length := le_of_lt hiz
              have htp : 0 < (FreeMonoid.ofList (z.toList.take i)).length := by
                show 0 < (z.toList.take i).length; rw [List.length_take_of_le hle]; omega
              have htm : (FreeMonoid.ofList (z.toList.take i)).length < m := by
                show (z.toList.take i).length < m; rw [List.length_take_of_le hle]; omega
              have htn : (FreeMonoid.ofList (z.toList.take i)).length < n :=
                lt_of_le_of_lt (List.length_take_le' i z.toList) hz
              have htl : (FreeMonoid.ofList (z.toList.take i)).length < k + 2 :=
                lt_of_le_of_lt (List.length_take_le' i z.toList) hzlt
              rw [ih _ htm _ rfl htn htp htl, zero_mul]
          have hc1 : c.coeff 1 = 1 := by
            have h : truncCoeff 1 hn ((u * v) * (v * u)⁻¹).1.val = 1 := ((u * v) * (v * u)⁻¹).2
            rwa [← hc] at h
          rw [hsum, hc1, hd1, one_mul, mul_one] at hdz
          linarith
      rw [← hc]
      exact hstrong w.length w rfl hw hpos hlt
  · ext u
    simp only [unipFilt, Subgroup.mem_mk, Subgroup.mem_bot]
    constructor
    · intro hu
      apply Subtype.ext; apply Units.ext; apply trunc_ext
      intro w hw
      by_cases h0 : w.length = 0
      · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero h0)
        subst hw1; rw [u.2]; exact (truncCoeff_one hn).symm
      · rw [hu w hw (Nat.pos_of_ne_zero h0) (Nat.lt_succ_of_lt hw)]
        show 0 = (1 : FreeA2).coeff w
        rw [freeA2_one_apply, if_neg]
        intro heq; subst heq; exact h0 rfl
    · rintro rfl; exact unipFilt_one_mem hn (n + 1)

private lemma unipotent_isTorsionFree (n : ℕ) (hn : 0 < n) :
    IsTorsionFree (unipotentSubgroup n hn) := by
  classical
  intro u m hm hpow
  by_contra hne
  have hex : ∃ k : ℕ, 0 < k ∧ k < n ∧
      ∃ (w : FreeMonoid (Fin 2)) (hw : w.length < n), w.length = k ∧
        truncCoeff w hw u.1.val ≠ 0 := by
    by_contra hall
    apply hne
    apply Subtype.ext; apply Units.ext; apply trunc_ext
    intro w hw
    by_cases h0 : w.length = 0
    · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero h0)
      subst hw1; rw [u.2]; exact (truncCoeff_one hn).symm
    · have hz : truncCoeff w hw u.1.val = 0 := by
        by_contra hnz
        exact hall ⟨w.length, Nat.pos_of_ne_zero h0, hw, w, hw, rfl, hnz⟩
      rw [hz]
      show 0 = (1 : FreeA2).coeff w
      rw [freeA2_one_apply, if_neg]
      intro heq; subst heq; exact h0 rfl
  let k0 := Nat.find hex
  have hk0 : 0 < k0 ∧ k0 < n ∧
      ∃ (w : FreeMonoid (Fin 2)) (hw : w.length < n), w.length = k0 ∧
        truncCoeff w hw u.1.val ≠ 0 := Nat.find_spec hex
  have hmin : ∀ (z : FreeMonoid (Fin 2)) (hz : z.length < n),
      0 < z.length → z.length < k0 → truncCoeff z hz u.1.val = 0 := by
    intro z hz hzp hzl
    by_contra hnz
    exact Nat.find_min hex hzl ⟨hzp, hz, z, hz, rfl, hnz⟩
  rcases hk0.2.2 with ⟨w, hw, hwk, hwnz⟩
  rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
  have hf1 : f.coeff 1 = 1 := by have h : truncCoeff 1 hn u.1.val = 1 := u.2; rwa [← hf] at h
  have hpow_coeff : ∀ r : ℕ,
      (∀ z : FreeMonoid (Fin 2), 0 < z.length → z.length < k0 → z.length < n →
        (f ^ r).coeff z = 0) ∧
      (f ^ r).coeff 1 = 1 ∧
      (f ^ r).coeff w = (r : ℚ) * f.coeff w := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun z hzp _ _ => ?_, ?_, ?_⟩
      · rw [pow_zero, freeA2_one_apply, if_neg]; intro h; subst h; simp at hzp
      · rw [pow_zero, freeA2_one_apply, if_pos rfl]
      · rw [pow_zero, Nat.cast_zero, zero_mul, freeA2_one_apply, if_neg]
        intro h; subst h; have : (1 : FreeMonoid (Fin 2)).length = 0 := rfl; omega
    | succ r ih =>
      have hzero : ∀ z : FreeMonoid (Fin 2), 0 < z.length → z.length < k0 →
          z.length < n → (f ^ (r + 1)).coeff z = 0 := by
        intro z hzp hzl hzn
        rw [pow_succ, freeA2_mul_apply]
        apply Finset.sum_eq_zero; intro i hi
        have hle : i ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi0 : i = 0
        · subst hi0
          have hfz : f.coeff z = 0 := by have := hmin z hzn hzp hzl; rwa [← hf] at this
          rw [show FreeMonoid.ofList (z.toList.drop 0) = z from rfl, hfz, mul_zero]
        · have htp : 0 < (FreeMonoid.ofList (z.toList.take i)).length := by
            show 0 < (z.toList.take i).length; rw [List.length_take_of_le hle]; omega
          have htl : (FreeMonoid.ofList (z.toList.take i)).length < k0 :=
            lt_of_le_of_lt (List.length_take_le' i z.toList) hzl
          have htn : (FreeMonoid.ofList (z.toList.take i)).length < n :=
            lt_of_le_of_lt (List.length_take_le' i z.toList) hzn
          rw [ih.1 _ htp htl htn, zero_mul]
      have hone : (f ^ (r + 1)).coeff 1 = 1 := by
        rw [pow_succ, freeA2_mul_apply]; simp [ih.2.1, hf1]
      have hw' : (f ^ (r + 1)).coeff w = ((r + 1 : ℕ) : ℚ) * f.coeff w := by
        rw [pow_succ, freeA2_mul_apply]
        have hwpos : 0 < w.length := by omega
        rw [sum_range_succ_eq_first_last hwpos]
        · have htw : FreeMonoid.ofList (w.toList.take w.length) = w := by
            show FreeMonoid.ofList (w.toList.take w.toList.length) = w; simp
          have hdw : FreeMonoid.ofList (w.toList.drop w.length) = 1 := by
            show FreeMonoid.ofList (w.toList.drop w.toList.length) = FreeMonoid.ofList []; simp
          rw [htw, hdw]
          change (f ^ r).coeff 1 * f.coeff w + (f ^ r).coeff w * f.coeff 1 =
            ((r + 1 : ℕ) : ℚ) * f.coeff w
          rw [ih.2.1, ih.2.2, hf1]; push_cast; ring
        · intro i hi0 hiw
          have hle : i ≤ w.length := le_of_lt hiw
          have htp : 0 < (FreeMonoid.ofList (w.toList.take i)).length := by
            show 0 < (w.toList.take i).length; rw [List.length_take_of_le hle]; omega
          have htl : (FreeMonoid.ofList (w.toList.take i)).length < k0 := by
            show (w.toList.take i).length < k0; rw [List.length_take_of_le hle]; omega
          have htn : (FreeMonoid.ofList (w.toList.take i)).length < n :=
            lt_of_le_of_lt (List.length_take_le' i w.toList) hw
          rw [ih.1 _ htp htl htn, zero_mul]
      exact ⟨hzero, hone, hw'⟩
  have h1 : truncCoeff w hw (u ^ m).1.val = (1 : FreeA2).coeff w := by rw [hpow]; rfl
  have h2 : truncCoeff w hw (u ^ m).1.val = (f ^ m).coeff w := by
    have : (u ^ m).1.val = ((truncCon n).mk' f) ^ m := by
      change u.1.val ^ m = _; rw [hf]
    rw [this, ← map_pow, truncCoeff_mk']
  rw [h2, (hpow_coeff m).2.2, freeA2_one_apply, if_neg] at h1
  · have hfw : f.coeff w ≠ 0 := by rwa [← hf] at hwnz
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact (mul_ne_zero hm' hfw) h1
  · intro h; subst h; have : (1 : FreeMonoid (Fin 2)).length = 0 := rfl; omega

/-- Magnus generator `1 + X_i` in `FreeA2`. -/
def magnusGen (i : Fin 2) : FreeA2 :=
  1 + MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ)

private lemma magnusGen_const (i : Fin 2) : (magnusGen i).coeff 1 = 1 := by
  simp only [magnusGen, MonoidAlgebra.coeff_add, Finsupp.add_apply, freeA2_one_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : FreeMonoid.of i ≠ (1 : FreeMonoid (Fin 2)) := by
    intro h; have := congrArg FreeMonoid.length h; simp at this
  simp [hne]

/-- Magnus homomorphism `F2 →* unipotentSubgroup n hn` sending `i ↦ 1 + X_i`. -/
def magnusHom (n : ℕ) (hn : 0 < n) : F2 →* unipotentSubgroup n hn :=
  FreeGroup.lift fun i => mkUnipotent n hn (magnusGen i) (magnusGen_const i)

/-- Run-length encoding of a `FreeGroup (Fin 2)` word into `(generator, nonzero exponent)` runs. -/
def groupRuns : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (i, b) :: rest =>
    let d : ℤ := if b then 1 else -1
    match groupRuns rest with
    | [] => [(i, d)]
    | (j, e) :: tl => if i = j then (j, d + e) :: tl else (i, d) :: (j, e) :: tl

private lemma groupRuns_eval (L : List (Fin 2 × Bool)) :
    FreeGroup.mk L = (groupRuns L).foldr (fun p acc => FreeGroup.of p.1 ^ p.2 * acc) 1 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    have hstep : FreeGroup.mk ((i, b) :: tl) =
        FreeGroup.of i ^ (if b then (1 : ℤ) else -1) * FreeGroup.mk tl := by
      cases b
      · change FreeGroup.mk ([(i, false)] ++ tl) = (FreeGroup.of i)⁻¹ * FreeGroup.mk tl
        rw [← FreeGroup.mul_mk]; rfl
      · change FreeGroup.mk ([(i, true)] ++ tl) = FreeGroup.of i * FreeGroup.mk tl
        rw [← FreeGroup.mul_mk]; rfl
    rw [hstep, ih]
    simp only [groupRuns]
    cases hr : groupRuns tl with
    | nil => simp
    | cons p rs =>
      rcases p with ⟨j, e⟩
      by_cases hij : i = j
      · subst hij; simp [zpow_add, mul_assoc]
      · simp [hij]

private lemma groupRuns_props {L : List (Fin 2 × Bool)} (hred : FreeGroup.IsReduced L) :
    (∀ p ∈ groupRuns L, p.2 ≠ 0) ∧
    (groupRuns L).IsChain (fun p q => p.1 ≠ q.1) ∧
    (∀ i b, L.head? = some (i, b) → ∃ e r, groupRuns L = (i, e) :: r ∧
      (if b then 0 < e else e < 0)) := by
  induction L with
  | nil => exact ⟨by simp [groupRuns], by simp [groupRuns], by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    have hred_tl : FreeGroup.IsReduced tl := by
      cases tl with
      | nil => simp [FreeGroup.IsReduced]
      | cons x xs => exact (List.isChain_cons_cons.mp hred).2
    obtain ⟨hnz, hch, hhd⟩ := ih hred_tl
    cases tl with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; simp [groupRuns] at hp; subst hp; cases b <;> norm_num
      · simp [groupRuns]
      · intro i' b' h; simp at h; rcases h with ⟨rfl, rfl⟩
        refine ⟨if b then 1 else -1, [], rfl, ?_⟩
        cases b <;> norm_num
    | cons hd2 tl2 =>
      rcases hd2 with ⟨j, b2⟩
      obtain ⟨e, rs, hrs, hsign⟩ := hhd j b2 rfl
      have hrel : i = j → b = b2 := (List.isChain_cons_cons.mp hred).1
      have hgr_eq : groupRuns ((i, b) :: (j, b2) :: tl2) =
          if i = j then (j, (if b then (1 : ℤ) else -1) + e) :: rs
          else (i, if b then 1 else -1) :: (j, e) :: rs := by
        show (match groupRuns ((j, b2) :: tl2) with
          | [] => [(i, if b then 1 else -1)]
          | (j', e') :: tl' => if i = j' then (j', (if b then 1 else -1) + e') :: tl'
            else (i, if b then 1 else -1) :: (j', e') :: tl') = _
        rw [hrs]
      rw [hgr_eq]
      by_cases hij : i = j
      · subst hij
        have hbb : b = b2 := hrel rfl
        subst hbb
        rw [if_pos rfl]
        have hnew_sign : if b then 0 < (if b then (1 : ℤ) else -1) + e
            else (if b then (1 : ℤ) else -1) + e < 0 := by
          cases b
          · simp at hsign ⊢; omega
          · simp at hsign ⊢; omega
        have hnew_nz : (if b then (1 : ℤ) else -1) + e ≠ 0 := by
          cases b
          · simp at hnew_sign ⊢; omega
          · simp at hnew_sign ⊢; omega
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hnew_nz
          · exact hnz p (by rw [hrs]; exact List.mem_cons_of_mem _ hp)
        · rw [hrs] at hch
          cases rs with
          | nil => simp
          | cons q qs =>
            rw [List.isChain_cons_cons] at hch ⊢
            exact ⟨hch.1, hch.2⟩
        · intro i' b' h; simp at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨_, rs, rfl, hnew_sign⟩
      · rw [if_neg hij]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · cases b <;> norm_num
          · exact hnz p (by rw [hrs]; exact List.mem_cons.mpr hp)
        · rw [List.isChain_cons_cons]
          exact ⟨hij, hrs ▸ hch⟩
        · intro i' b' h; simp at h; rcases h with ⟨rfl, rfl⟩
          refine ⟨if b then 1 else -1, (j, e) :: rs, rfl, ?_⟩
          cases b <;> norm_num

private lemma magnusGen_zpow_support (n : ℕ) (hn : 0 < n) (i : Fin 2) (e : ℤ) :
    (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
      (∃ j ∈ w.toList, j ≠ i) →
      truncCoeff w hw ((magnusHom n hn (FreeGroup.of i) ^ e).1.val) = 0) ∧
    (∀ (hw : (FreeMonoid.of i).length < n),
      truncCoeff (FreeMonoid.of i) hw ((magnusHom n hn (FreeGroup.of i) ^ e).1.val) = (e : ℚ)) := by
  have hbase : ∀ (u : unipotentSubgroup n hn),
      (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) → truncCoeff w hw u.1.val = 0) →
      ∀ (v : unipotentSubgroup n hn),
      (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) → truncCoeff w hw v.1.val = 0) →
      (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) → truncCoeff w hw (u * v).1.val = 0) ∧
      (∀ (hw : (FreeMonoid.of i).length < n),
        truncCoeff (FreeMonoid.of i) hw (u * v).1.val =
          truncCoeff (FreeMonoid.of i) hw u.1.val + truncCoeff (FreeMonoid.of i) hw v.1.val) := by
    intro u hu v hv
    rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
    rcases (truncCon n).mk'_surjective v.1.val with ⟨g, hg⟩
    have hf1 : f.coeff 1 = 1 := by have h : truncCoeff 1 hn u.1.val = 1 := u.2; rwa [← hf] at h
    have hg1 : g.coeff 1 = 1 := by have h : truncCoeff 1 hn v.1.val = 1 := v.2; rwa [← hg] at h
    constructor
    · intro w hw ⟨j, hj, hji⟩
      change truncCoeff w hw (u.1.val * v.1.val) = 0
      rw [← hf, ← hg, ← map_mul]
      change (f * g).coeff w = 0
      rw [freeA2_mul_apply]
      apply Finset.sum_eq_zero; intro k _
      have hmem : j ∈ w.toList.take k ∨ j ∈ w.toList.drop k := by
        rw [← List.mem_append, List.take_append_drop]; exact hj
      rcases hmem with hmem | hmem
      · have hlt : (FreeMonoid.ofList (w.toList.take k)).length < n :=
          lt_of_le_of_lt (List.length_take_le' k w.toList) hw
        have hfz := hu _ hlt ⟨j, hmem, hji⟩
        rw [← hf, truncCoeff_mk'] at hfz; rw [hfz, zero_mul]
      · have hlt : (FreeMonoid.ofList (w.toList.drop k)).length < n :=
          lt_of_le_of_lt
            (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _) hw
        have hgz := hv _ hlt ⟨j, hmem, hji⟩
        rw [← hg, truncCoeff_mk'] at hgz; rw [hgz, mul_zero]
    · intro hw
      change truncCoeff (FreeMonoid.of i) hw (u.1.val * v.1.val) = _
      rw [← hf, ← hg, ← map_mul]
      change (f * g).coeff (FreeMonoid.of i) = f.coeff (FreeMonoid.of i) + g.coeff (FreeMonoid.of i)
      rw [freeA2_mul_apply]
      have hlen : (FreeMonoid.of i).length = 1 := rfl
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : FreeMonoid.ofList ((FreeMonoid.of i).toList.take 0) = 1 := rfl
      have h0' : FreeMonoid.ofList ((FreeMonoid.of i).toList.drop 0) = FreeMonoid.of i := rfl
      have h1 : FreeMonoid.ofList ((FreeMonoid.of i).toList.take 1) = FreeMonoid.of i := rfl
      have h1' : FreeMonoid.ofList ((FreeMonoid.of i).toList.drop 1) = 1 := rfl
      rw [h0, h0', h1, h1', hf1, hg1]; ring
  have hgen : (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
      (∃ j ∈ w.toList, j ≠ i) →
      truncCoeff w hw (magnusHom n hn (FreeGroup.of i)).1.val = 0) ∧
      (∀ (hw : (FreeMonoid.of i).length < n),
      truncCoeff (FreeMonoid.of i) hw (magnusHom n hn (FreeGroup.of i)).1.val = 1) := by
    constructor
    · intro w _ ⟨j, hj, hji⟩
      have hval : (magnusHom n hn (FreeGroup.of i)).1.val =
          (truncCon n).mkₐ ℚ (magnusGen i) := by
        simp [magnusHom, mkUnipotent]
      rw [hval, truncCoeff_mk]
      simp only [magnusGen, MonoidAlgebra.coeff_add, Finsupp.add_apply, freeA2_one_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hw1 : w ≠ 1 := by intro h; subst h; simp at hj
      have hwi : FreeMonoid.of i ≠ w := by
        intro h; subst h; simp at hj; exact hji hj
      simp [hw1, hwi]
    · intro hw
      have hval : (magnusHom n hn (FreeGroup.of i)).1.val =
          (truncCon n).mkₐ ℚ (magnusGen i) := by
        simp [magnusHom, mkUnipotent]
      rw [hval, truncCoeff_mk]
      simp only [magnusGen, MonoidAlgebra.coeff_add, Finsupp.add_apply, freeA2_one_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hne : FreeMonoid.of i ≠ (1 : FreeMonoid (Fin 2)) := by
        intro h; have := congrArg FreeMonoid.length h; simp at this
      simp [hne]
  have hinv : (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
      (∃ j ∈ w.toList, j ≠ i) →
      truncCoeff w hw ((magnusHom n hn (FreeGroup.of i))⁻¹.1.val) = 0) ∧
      (∀ (hw : (FreeMonoid.of i).length < n),
      truncCoeff (FreeMonoid.of i) hw ((magnusHom n hn (FreeGroup.of i))⁻¹.1.val) = -1) := by
    have hpow_supp : ∀ k : ℕ, ∀ w : FreeMonoid (Fin 2),
        (∃ j ∈ w.toList, j ≠ i) → ((magnusGen i - 1) ^ k).coeff w = 0 := by
      intro k
      have hsub : magnusGen i - 1 = MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ) := by
        simp only [magnusGen, add_sub_cancel_left]
      rw [hsub]
      induction k with
      | zero =>
        intro w ⟨j, hj, _⟩
        rw [pow_zero, freeA2_one_apply, if_neg]
        intro h; subst h; simp at hj
      | succ k ih =>
        intro w ⟨j, hj, hji⟩
        rw [pow_succ, freeA2_mul_apply]
        apply Finset.sum_eq_zero; intro r _
        have hmem : j ∈ w.toList.take r ∨ j ∈ w.toList.drop r := by
          rw [← List.mem_append, List.take_append_drop]; exact hj
        rcases hmem with hmem | hmem
        · rw [ih (FreeMonoid.ofList (w.toList.take r)) ⟨j, by simpa using hmem, hji⟩, zero_mul]
        · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg, mul_zero]
          intro h
          have ht : w.toList.drop r = [i] := by
            simpa using (congrArg FreeMonoid.toList h).symm
          rw [ht] at hmem; simp at hmem; exact hji hmem
    have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → FreeA2) (w : FreeMonoid (Fin 2)),
        (∑ k ∈ s, F k).coeff w = ∑ k ∈ s, (F k).coeff w := by
      intro s F w
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    have hinv_supp : ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) →
        truncCoeff w hw ((magnusHom n hn (FreeGroup.of i))⁻¹.1.val) = 0 := by
      intro w hw hex
      have hval : ((magnusHom n hn (FreeGroup.of i))⁻¹).1.val =
          (truncCon n).mkₐ ℚ (geomInv n (magnusGen i)) := by
        have h1 : magnusHom n hn (FreeGroup.of i) =
            mkUnipotent n hn (magnusGen i) (magnusGen_const i) := by
          simp [magnusHom]
        rw [h1]; rfl
      rw [hval, truncCoeff_mk, geomInv, hsum_coeff]
      apply Finset.sum_eq_zero; intro k _
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hpow_supp k w hex, smul_zero]
    refine ⟨hinv_supp, fun hw => ?_⟩
    have hmul := (hbase (magnusHom n hn (FreeGroup.of i)) hgen.1
      (magnusHom n hn (FreeGroup.of i))⁻¹ hinv_supp).2 hw
    rw [mul_inv_cancel] at hmul
    have h10 : truncCoeff (FreeMonoid.of i) hw (1 : unipotentSubgroup n hn).1.val = 0 := by
      show (1 : FreeA2).coeff (FreeMonoid.of i) = 0
      rw [freeA2_one_apply, if_neg]
      intro h; have := congrArg FreeMonoid.length h; simp at this
    rw [h10, hgen.2 hw] at hmul
    linarith
  have hnat : ∀ (u : unipotentSubgroup n hn) (c : ℚ),
      (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) → truncCoeff w hw u.1.val = 0) →
      (∀ (hw : (FreeMonoid.of i).length < n), truncCoeff (FreeMonoid.of i) hw u.1.val = c) →
      ∀ k : ℕ,
      (∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n),
        (∃ j ∈ w.toList, j ≠ i) → truncCoeff w hw (u ^ k).1.val = 0) ∧
      (∀ (hw : (FreeMonoid.of i).length < n),
        truncCoeff (FreeMonoid.of i) hw (u ^ k).1.val = (k : ℚ) * c) := by
    intro u c hu hc k
    induction k with
    | zero =>
      refine ⟨fun w _ ⟨j, hj, _⟩ => ?_, fun _ => ?_⟩
      · rw [pow_zero]; show (1 : FreeA2).coeff w = 0
        rw [freeA2_one_apply, if_neg]; intro h; subst h; simp at hj
      · rw [pow_zero, Nat.cast_zero, zero_mul]
        show (1 : FreeA2).coeff (FreeMonoid.of i) = 0
        rw [freeA2_one_apply, if_neg]
        intro h; have := congrArg FreeMonoid.length h; simp at this
    | succ k ih =>
      rw [pow_succ]
      have hm := hbase (u ^ k) ih.1 u hu
      refine ⟨hm.1, fun hw => ?_⟩
      rw [hm.2 hw, ih.2 hw, hc hw]; push_cast; ring
  cases e with
  | ofNat k =>
    simpa using hnat (magnusHom n hn (FreeGroup.of i)) 1 hgen.1 hgen.2 k
  | negSucc k =>
    have := hnat (magnusHom n hn (FreeGroup.of i))⁻¹ (-1) hinv.1 hinv.2 (k + 1)
    rw [zpow_negSucc, ← inv_pow]
    refine ⟨this.1, fun hw => ?_⟩
    rw [this.2 hw]; push_cast; ring

private lemma isChain_drop {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) {L : List α}, L.IsChain R → (L.drop k).IsChain R
  | 0, _, h => h
  | _ + 1, [], _ => by simp
  | k + 1, [_], _ => by simp
  | k + 1, _ :: b :: tl, h => isChain_drop k (List.isChain_cons_cons.mp h).2

private lemma magnus_runs_zero_of_lt (runs : List (Fin 2 × ℤ)) (n : ℕ) (hn : 0 < n) :
    ∀ (L : List (Fin 2)) (hL : L.length < n),
      L.IsChain (· ≠ ·) → runs.length < L.length →
      truncCoeff (FreeMonoid.ofList L) hL
        ((runs.foldr (fun p acc =>
          magnusHom n hn (FreeGroup.of p.1) ^ p.2 * acc) 1).1.val) = 0 := by
  induction runs with
  | nil =>
    intro L _ _ hlt
    show (1 : FreeA2).coeff (FreeMonoid.ofList L) = 0
    rw [freeA2_one_apply, if_neg]
    intro h
    have : L.length = 0 := congrArg FreeMonoid.length h
    omega
  | cons p rs ih =>
    rcases p with ⟨i, e⟩
    intro L hL hchL hlt
    set u := magnusHom n hn (FreeGroup.of i) ^ e
    set v := rs.foldr (fun q acc => magnusHom n hn (FreeGroup.of q.1) ^ q.2 * acc) 1
    rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
    rcases (truncCon n).mk'_surjective v.1.val with ⟨g, hg⟩
    change truncCoeff (FreeMonoid.ofList L) hL (u.1.val * v.1.val) = 0
    rw [← hf, ← hg, ← map_mul]
    change (f * g).coeff (FreeMonoid.ofList L) = 0
    rw [freeA2_mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkle : k ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk2 : k ≤ 1
    · have hd_lt : (L.drop k).length < n :=
        lt_of_le_of_lt
          (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _) hL
      have hd_gt : rs.length < (L.drop k).length := by
        rw [List.length_drop]; simp at hlt; omega
      have hgz := ih (L.drop k) hd_lt (isChain_drop k hchL) hd_gt
      change truncCoeff (FreeMonoid.ofList (L.drop k)) hd_lt v.1.val = 0 at hgz
      rw [← hg] at hgz
      change g.coeff (FreeMonoid.ofList (L.drop k)) = 0 at hgz
      change f.coeff _ * g.coeff (FreeMonoid.ofList (L.drop k)) = 0
      rw [hgz, mul_zero]
    · have hkge : 2 ≤ k := by omega
      cases L with
      | nil => simp at hkle; omega
      | cons a tl =>
        cases tl with
        | nil => simp at hkle; omega
        | cons b tl2 =>
          have hab : a ≠ b := (List.isChain_cons_cons.mp hchL).1
          have hmem_a : a ∈ ((a :: b :: tl2).take k) := by
            cases k with | zero => omega | succ k' => simp
          have hmem_b : b ∈ ((a :: b :: tl2).take k) := by
            cases k with
            | zero => omega
            | succ k' =>
              cases k' with | zero => omega | succ k'' => simp
          have hex : ∃ j ∈ ((a :: b :: tl2).take k), j ≠ i := by
            by_cases hai : a = i
            · exact ⟨b, hmem_b, fun hbi => hab (hai.trans hbi.symm)⟩
            · exact ⟨a, hmem_a, hai⟩
          have ht_lt : ((a :: b :: tl2).take k).length < n :=
            lt_of_le_of_lt (List.length_take_le' k _) hL
          have hfz := (magnusGen_zpow_support n hn i e).1
            (FreeMonoid.ofList ((a :: b :: tl2).take k)) ht_lt hex
          change truncCoeff _ ht_lt u.1.val = 0 at hfz
          rw [← hf] at hfz
          change f.coeff (FreeMonoid.ofList ((a :: b :: tl2).take k)) = 0 at hfz
          change f.coeff (FreeMonoid.ofList ((a :: b :: tl2).take k)) * g.coeff _ = 0
          rw [hfz, zero_mul]

private lemma magnus_runs_coeff (runs : List (Fin 2 × ℤ))
    (hch : runs.IsChain (fun p q => p.1 ≠ q.1))
    (n : ℕ) (hn0 : 0 < n) (hn : runs.length < n) :
    truncCoeff (FreeMonoid.ofList (runs.map Prod.fst))
      (by show (runs.map Prod.fst).length < n; simpa using hn)
      ((runs.foldr (fun p acc =>
        magnusHom n hn0 (FreeGroup.of p.1) ^ p.2 * acc) 1).1.val) =
      (runs.map fun p => (p.2 : ℚ)).prod := by
  induction runs with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.prod_nil]
    exact truncCoeff_one hn0
  | cons p rs ih =>
    rcases p with ⟨i, e⟩
    have hch_rs : rs.IsChain (fun a b => a.1 ≠ b.1) := by
      cases rs with
      | nil => simp
      | cons q qs => exact (List.isChain_cons_cons.mp hch).2
    have hch_map : (i :: rs.map Prod.fst).IsChain (· ≠ ·) := by
      have hmap : ∀ {l : List (Fin 2 × ℤ)}, l.IsChain (fun a b => a.1 ≠ b.1) →
          (l.map Prod.fst).IsChain (· ≠ ·) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihx =>
          cases xs with
          | nil => simp
          | cons y ys =>
            rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
            exact ⟨(List.isChain_cons_cons.mp hl).1, ihx (List.isChain_cons_cons.mp hl).2⟩
      exact hmap hch
    have hn_rs : rs.length < n := lt_of_le_of_lt (Nat.le_succ _) hn
    set u := magnusHom n hn0 (FreeGroup.of i) ^ e
    set v := rs.foldr (fun q acc => magnusHom n hn0 (FreeGroup.of q.1) ^ q.2 * acc) 1
    set L := i :: rs.map Prod.fst
    have hL : L.length < n := by show (i :: rs.map Prod.fst).length < n; simpa using hn
    rcases (truncCon n).mk'_surjective u.1.val with ⟨f, hf⟩
    rcases (truncCon n).mk'_surjective v.1.val with ⟨g, hg⟩
    change truncCoeff (FreeMonoid.ofList L) hL (u.1.val * v.1.val) =
      (e : ℚ) * (rs.map fun q => (q.2 : ℚ)).prod
    rw [← hf, ← hg, ← map_mul]
    change (f * g).coeff (FreeMonoid.ofList L) = _
    rw [freeA2_mul_apply]
    rw [Finset.sum_eq_single 1]
    · have hf1 : f.coeff (FreeMonoid.ofList (L.take 1)) = (e : ℚ) := by
        have h := (magnusGen_zpow_support n hn0 i e).2 (by show 1 < n; simp at hn; omega)
        change truncCoeff (FreeMonoid.of i) _ u.1.val = (e : ℚ) at h
        rw [← hf] at h; exact h
      have hg1 : g.coeff (FreeMonoid.ofList (L.drop 1)) = (rs.map fun q => (q.2 : ℚ)).prod := by
        have h := ih hch_rs hn_rs
        change truncCoeff _ _ v.1.val = _ at h
        rw [← hg] at h; exact h
      exact congrArg₂ (· * ·) hf1 hg1
    · intro k hk hk1
      have hkle : k ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hk0 : k = 0
      · subst hk0
        have hgz := magnus_runs_zero_of_lt rs n hn0 L hL hch_map (by simp [L])
        change truncCoeff (FreeMonoid.ofList L) hL v.1.val = 0 at hgz
        rw [← hg] at hgz
        change g.coeff (FreeMonoid.ofList L) = 0 at hgz
        change f.coeff _ * g.coeff (FreeMonoid.ofList L) = 0
        rw [hgz, mul_zero]
      · have hkge : 2 ≤ k := by omega
        cases hrs : rs with
        | nil => simp [L, hrs] at hkle; omega
        | cons q qs =>
          have hiq : i ≠ q.1 := by rw [hrs] at hch; exact (List.isChain_cons_cons.mp hch).1
          have hL_eq : L = i :: q.1 :: qs.map Prod.fst := by simp [L, hrs]
          have hmem_q : q.1 ∈ L.take k := by
            rw [hL_eq]
            cases k with
            | zero => omega
            | succ k' => cases k' with | zero => omega | succ k'' => simp
          have ht_lt : (L.take k).length < n := lt_of_le_of_lt (List.length_take_le' k L) hL
          have hfz := (magnusGen_zpow_support n hn0 i e).1
            (FreeMonoid.ofList (L.take k)) ht_lt ⟨q.1, hmem_q, hiq.symm⟩
          change truncCoeff _ ht_lt u.1.val = 0 at hfz
          rw [← hf] at hfz
          change f.coeff (FreeMonoid.ofList (L.take k)) = 0 at hfz
          change f.coeff (FreeMonoid.ofList (L.take k)) * g.coeff _ = 0
          rw [hfz, zero_mul]
    · intro h
      have h1 : 1 < L.length + 1 := by simp [L]
      exact (h (Finset.mem_range.mpr h1)).elim

private lemma F2_isRTFN : IsResiduallyTorsionFreeNilpotent F2 := by
  intro w hw
  have hne : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  set runs := groupRuns w.toWord
  obtain ⟨hnz, hch, hhd⟩ := groupRuns_props (FreeGroup.isReduced_toWord (x := w))
  have hruns_ne : runs ≠ [] := by
    cases h : w.toWord with
    | nil => exact (hne h).elim
    | cons p tl =>
      obtain ⟨e, r, hr, _⟩ := hhd p.1 p.2 (by rw [h]; rfl)
      simp [runs, hr]
  set n := runs.length + 1
  have hn : 0 < n := Nat.succ_pos _
  let φ := magnusHom n hn
  refine ⟨φ.ker, MonoidHom.normal_ker φ, ?_, ?_, ?_⟩
  · have : Group.IsNilpotent (unipotentSubgroup n hn) := unipotent_isNilpotent n hn
    have : Group.IsNilpotent φ.range := inferInstance
    exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm
  · intro x m hm hxm
    have he := QuotientGroup.quotientKerEquivRange φ
    have htf := unipotent_isTorsionFree n hn
    apply he.injective
    rw [map_one]
    apply Subtype.ext
    exact htf (he x).1 m hm (by
      have h1 : (he x) ^ m = 1 := by rw [← map_pow, hxm, map_one]
      exact congrArg Subtype.val h1)
  · intro hmem
    rw [MonoidHom.mem_ker] at hmem
    have heval : w = runs.foldr (fun p acc => FreeGroup.of p.1 ^ p.2 * acc) 1 := by
      rw [← FreeGroup.mk_toWord (x := w)]
      exact groupRuns_eval w.toWord
    have hmap : φ w = runs.foldr (fun p acc => φ (FreeGroup.of p.1) ^ p.2 * acc) 1 := by
      rw [heval]
      clear heval hmem hnz hch hhd hruns_ne hw hne
      induction runs with
      | nil => exact map_one φ
      | cons p rs ih => simp [map_mul, map_zpow, ih]
    have hcoeff := magnus_runs_coeff runs hch n hn (Nat.lt_succ_self _)
    rw [← hmap, hmem] at hcoeff
    have hprod_ne : (runs.map fun p => (p.2 : ℚ)).prod ≠ 0 := by
      have haux : ∀ l : List (Fin 2 × ℤ), (∀ p ∈ l, p.2 ≠ 0) →
          (l.map fun p => (p.2 : ℚ)).prod ≠ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          rw [List.map_cons, List.prod_cons]
          exact mul_ne_zero (Int.cast_ne_zero.mpr (hl a (List.mem_cons_self ..)))
            (iha fun p hp => hl p (List.mem_cons_of_mem a hp))
      exact haux runs hnz
    have h10 : truncCoeff (FreeMonoid.ofList (runs.map Prod.fst))
        (by show (runs.map Prod.fst).length < n; simp [n])
        (1 : unipotentSubgroup n hn).1.val = 0 := by
      show (1 : FreeA2).coeff (FreeMonoid.ofList (runs.map Prod.fst)) = 0
      rw [freeA2_one_apply, if_neg]
      intro h
      have hl : (runs.map Prod.fst).length = 0 := congrArg FreeMonoid.length h
      simp at hl
      exact hruns_ne hl
    exact hprod_ne (hcoeff.symm.trans h10)

private lemma G0_isRTFN : IsResiduallyTorsionFreeNilpotent G0 := by
  intro g hg
  have hpair : g.1.1 ≠ 1 ∨ g.1.2 ≠ 1 := by
    by_contra h
    push Not at h
    exact hg (Subtype.ext (Prod.ext h.1 h.2))
  rcases hpair with h1 | h2
  · obtain ⟨N, hN, hnil, htf, hnot⟩ := F2_isRTFN g.1.1 h1
    let φ : G0 →* F2 ⧸ N := (QuotientGroup.mk' N).comp ((MonoidHom.fst F2 F2).comp G0Sub.subtype)
    refine ⟨φ.ker, MonoidHom.normal_ker φ, ?_, ?_, ?_⟩
    · have : Group.IsNilpotent (F2 ⧸ N) := hnil
      have : Group.IsNilpotent φ.range := inferInstance
      exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm
    · intro x m hm hxm
      have he := QuotientGroup.quotientKerEquivRange φ
      apply he.injective; rw [map_one]; apply Subtype.ext
      exact htf (he x).1 m hm (by
        have h1' : (he x) ^ m = 1 := by rw [← map_pow, hxm, map_one]
        exact congrArg Subtype.val h1')
    · intro hmem
      rw [MonoidHom.mem_ker] at hmem
      exact hnot ((QuotientGroup.eq_one_iff g.1.1).mp hmem)
  · obtain ⟨N, hN, hnil, htf, hnot⟩ := F2_isRTFN g.1.2 h2
    let φ : G0 →* F2 ⧸ N := (QuotientGroup.mk' N).comp ((MonoidHom.snd F2 F2).comp G0Sub.subtype)
    refine ⟨φ.ker, MonoidHom.normal_ker φ, ?_, ?_, ?_⟩
    · have : Group.IsNilpotent (F2 ⧸ N) := hnil
      have : Group.IsNilpotent φ.range := inferInstance
      exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm
    · intro x m hm hxm
      have he := QuotientGroup.quotientKerEquivRange φ
      apply he.injective; rw [map_one]; apply Subtype.ext
      exact htf (he x).1 m hm (by
        have h1' : (he x) ^ m = 1 := by rw [← map_pow, hxm, map_one]
        exact congrArg Subtype.val h1')
    · intro hmem
      rw [MonoidHom.mem_ker] at hmem
      exact hnot ((QuotientGroup.eq_one_iff g.1.2).mp hmem)

/-! ### Part B: `dim_ℚ H²(G0, ℚ) ≥ 5` via 5 explicit 2-cocycles and 5 commuting pairs -/

/-- Exponent-sum homomorphism `F2 →* Multiplicative ℤ` for generator `i : Fin 2`. -/
def expSumHom (i : Fin 2) : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1

/-- Rational exponent sum `α_i : F2 → ℚ`. -/
def alphaQ (i : Fin 2) (w : F2) : ℚ :=
  ((Multiplicative.toAdd (expSumHom i w) : ℤ) : ℚ)

private lemma alphaQ_mul (i : Fin 2) (u v : F2) :
    alphaQ i (u * v) = alphaQ i u + alphaQ i v := by
  simp only [alphaQ, map_mul, toAdd_mul, Int.cast_add]

private lemma alphaQ_one (i : Fin 2) : alphaQ i 1 = 0 := by
  simp [alphaQ]

/-- Affine group `ℚ ⋊ ℤˣ` with `(r, ε) * (s, δ) = (r + ε * s, ε * δ)`. -/
structure AffQ where
  val : ℚ
  sgn : ℤˣ

private lemma int_unit_sq (ε : ℤˣ) : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

private lemma int_unit_mul_self (ε : ℤˣ) : ε * ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

private lemma affQ_mul_assoc (a b c : AffQ) :
    AffQ.mk (a.val + (a.sgn : ℤ) * b.val + ((a.sgn * b.sgn : ℤˣ) : ℤ) * c.val)
      (a.sgn * b.sgn * c.sgn) =
    AffQ.mk (a.val + (a.sgn : ℤ) * (b.val + (b.sgn : ℤ) * c.val))
      (a.sgn * (b.sgn * c.sgn)) := by
  congr 1
  · push_cast; ring
  · exact mul_assoc a.sgn b.sgn c.sgn

private lemma affQ_one_mul (a : AffQ) :
    AffQ.mk (0 + ((1 : ℤˣ) : ℤ) * a.val) (1 * a.sgn) = a := by
  rcases a with ⟨v, s⟩; congr 1 <;> simp

private lemma affQ_mul_one (a : AffQ) :
    AffQ.mk (a.val + (a.sgn : ℤ) * (0 : ℚ)) (a.sgn * 1) = a := by
  rcases a with ⟨v, s⟩; congr 1 <;> simp

private lemma affQ_inv_mul (a : AffQ) :
    AffQ.mk (-((a.sgn : ℤ) : ℚ) * a.val + (a.sgn : ℤ) * a.val) (a.sgn * a.sgn) =
      AffQ.mk 0 1 := by
  congr 1
  · ring
  · exact int_unit_mul_self a.sgn

instance instGroupAffQ : Group AffQ where
  mul a b := ⟨a.val + (a.sgn : ℤ) * b.val, a.sgn * b.sgn⟩
  one := ⟨0, 1⟩
  inv a := ⟨-((a.sgn : ℤ) : ℚ) * a.val, a.sgn⟩
  mul_assoc := affQ_mul_assoc
  one_mul := affQ_one_mul
  mul_one := affQ_mul_one
  inv_mul_cancel := affQ_inv_mul

/-- Crossed homomorphism `F2 →* AffQ` sending `0 ↦ (1, +1)` and `1 ↦ (0, -1)`. -/
def chiHom : F2 →* AffQ :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then ⟨1, 1⟩ else ⟨0, -1⟩

def chiVal (w : F2) : ℚ := (chiHom w).val
def chiSgn (w : F2) : ℚ := ((chiHom w).sgn : ℤ)

private lemma chi_mul (u v : F2) :
    chiVal (u * v) = chiVal u + chiSgn u * chiVal v ∧
    chiSgn (u * v) = chiSgn u * chiSgn v := by
  constructor
  · simp [chiVal, chiSgn, map_mul]; rfl
  · simp only [chiSgn, map_mul]
    have h : (chiHom u * chiHom v).sgn = (chiHom u).sgn * (chiHom v).sgn := rfl
    rw [h, Units.val_mul, Int.cast_mul]

private lemma chiSgn_sq (u : F2) : chiSgn u * chiSgn u = 1 :=
  int_unit_sq (chiHom u).sgn

private lemma chiSgn_eq_of_parity (w : F2) :
    (chiHom w).sgn = if parityF2 w = 1 then 1 else -1 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [chiHom, parityF2]; rfl
  · intro i; fin_cases i
    · simp [chiHom, parityF2_of0]
    · simp [chiHom, parityF2_of1]
  · intro i ih
    have hinv : parityF2 (FreeGroup.of i)⁻¹ = parityF2 (FreeGroup.of i) := by
      rw [map_inv, zmod2_inv]
    rw [hinv, map_inv]
    exact ih
  · intro x y ihx ihy
    rw [map_mul]
    change (chiHom x).sgn * (chiHom y).sgn = _
    rw [ihx, ihy]
    rcases parityF2_eq_or x with hx | hx <;> rcases parityF2_eq_or y with hy | hy
    · simp [hx, hy]
    · have hny : parityF2 y ≠ 1 := by
        rw [hy]; intro h; exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      simp [hx, hny]
    · have hnx : parityF2 x ≠ 1 := by
        rw [hx]; intro h; exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      simp [hnx, hy]
    · have hnx : parityF2 x ≠ 1 := by
        rw [hx]; intro h; exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      have hny : parityF2 y ≠ 1 := by
        rw [hy]; intro h; exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      have hxy : parityF2 (x * y) = 1 := by rw [map_mul, hx, hy, zmod2_sq]
      simp [hnx, hny, hxy]

private lemma chiSgn_eq_on_G0 (g : G0) : chiSgn g.1.1 = chiSgn g.1.2 := by
  have hp : parityF2 g.1.1 = parityF2 g.1.2 := (mem_G0Sub_iff g.1.1 g.1.2).mp g.2
  simp only [chiSgn, chiSgn_eq_of_parity, hp]

/-- The 4 cup-product 2-cochains `ω_{i, j}` on `G0`. -/
def omegaCup (i j : Fin 2) : GroupCochain G0 2 :=
  fun g => alphaQ i (g 0).1.1 * alphaQ j (g 1).1.2

/-- The 5th (`ℤ/2`-anti-invariant) 2-cochain `ω_5` on `G0`. -/
def omegaFive : GroupCochain G0 2 :=
  fun g => chiVal (g 0).1.1 * chiSgn (g 0).1.1 * chiVal (g 1).1.2

private lemma groupCoboundary2_apply (ω : GroupCochain G0 2) (g : Fin 3 → G0) :
    groupCoboundary G0 2 ω g =
      ω ![g 1, g 2] - ω ![g 0 * g 1, g 2] + ω ![g 0, g 1 * g 2] - ω ![g 0, g 1] := by
  simp only [groupCoboundary, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul,
    Fin.sum_univ_two]
  have hf0 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
    funext i; fin_cases i <;> rfl
  have hf1 : groupInnerFace G0 (0 : Fin 2) g = ![g 0 * g 1, g 2] := by
    funext i; fin_cases i <;> rfl
  have hf2 : groupInnerFace G0 (1 : Fin 2) g = ![g 0, g 1 * g 2] := by
    funext i; fin_cases i <;> rfl
  have hf3 : (fun i : Fin 2 => g i.castSucc) = ![g 0, g 1] := by
    funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2, hf3]
  norm_num; ring

private lemma groupCoboundary1_apply (f : GroupCochain G0 1) (g : Fin 2 → G0) :
    groupCoboundary G0 1 f g = f ![g 1] - f ![g 0 * g 1] + f ![g 0] := by
  simp only [groupCoboundary, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul,
    Fin.sum_univ_one]
  have hf0 : (fun i : Fin 1 => g i.succ) = ![g 1] := by funext i; fin_cases i; rfl
  have hf1 : groupInnerFace G0 (0 : Fin 1) g = ![g 0 * g 1] := by funext i; fin_cases i; rfl
  have hf2 : (fun i : Fin 1 => g i.castSucc) = ![g 0] := by funext i; fin_cases i; rfl
  rw [hf0, hf1, hf2]
  norm_num; ring

private lemma omegaCup_mem_GroupZ (i j : Fin 2) : omegaCup i j ∈ GroupZ G0 2 := by
  rw [GroupZ, LinearMap.mem_ker]
  ext g
  rw [groupCoboundary2_apply, Pi.zero_apply]
  simp only [omegaCup, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, alphaQ_mul]
  ring

private lemma omegaFive_mem_GroupZ : omegaFive ∈ GroupZ G0 2 := by
  rw [GroupZ, LinearMap.mem_ker]
  ext g
  rw [groupCoboundary2_apply, Pi.zero_apply]
  simp only [omegaFive, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul]
  have hm1 := chi_mul (g 0).1.1 (g 1).1.1
  have hm2 := chi_mul (g 1).1.2 (g 2).1.2
  have hsq := chiSgn_sq (g 0).1.1
  have hsg := chiSgn_eq_on_G0 (g 1)
  rw [hm1.1, hm1.2, hm2.1, ← hsg]
  linear_combination - chiVal (g 1).1.1 * chiSgn (g 1).1.1 * chiVal (g 2).1.2 * hsq

/-- The 5 explicit cocycles in `GroupZ G0 2` indexed by `Fin 5`. -/
def fiveCocycles : Fin 5 → GroupZ G0 2
  | ⟨0, _⟩ => ⟨omegaCup 0 0, omegaCup_mem_GroupZ 0 0⟩
  | ⟨1, _⟩ => ⟨omegaCup 0 1, omegaCup_mem_GroupZ 0 1⟩
  | ⟨2, _⟩ => ⟨omegaCup 1 0, omegaCup_mem_GroupZ 1 0⟩
  | ⟨3, _⟩ => ⟨omegaCup 1 1, omegaCup_mem_GroupZ 1 1⟩
  | ⟨4, _⟩ => ⟨omegaFive, omegaFive_mem_GroupZ⟩

private lemma ga_mem : ((FreeGroup.of 0 : F2), (1 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]; simp [parityF2_of0]

private lemma gb2_mem : ((FreeGroup.of 1 ^ 2 : F2), (1 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]; simp [sq, zmod2_sq]

private lemma gbab_mem :
    ((FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ : F2), (1 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]; simp [parityF2_of0]

private lemma gc_mem : ((1 : F2), (FreeGroup.of 0 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]; simp [parityF2_of0]

private lemma gd2_mem : ((1 : F2), (FreeGroup.of 1 ^ 2 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]; simp [sq, zmod2_sq]

def g_a : G0 := ⟨(FreeGroup.of 0, 1), ga_mem⟩
def g_b2 : G0 := ⟨(FreeGroup.of 1 ^ 2, 1), gb2_mem⟩
def g_bab : G0 := ⟨(FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹, 1), gbab_mem⟩
def g_c : G0 := ⟨(1, FreeGroup.of 0), gc_mem⟩
def g_d2 : G0 := ⟨(1, FreeGroup.of 1 ^ 2), gd2_mem⟩

/-- The 5 commuting pairs in `G0 × G0`. -/
def fivePairs : Fin 5 → G0 × G0
  | ⟨0, _⟩ => (g_a, g_c)
  | ⟨1, _⟩ => (g_a, g_d2)
  | ⟨2, _⟩ => (g_b2, g_c)
  | ⟨3, _⟩ => (g_b2, g_d2)
  | ⟨4, _⟩ => (g_bab, g_c)

private lemma fivePairs_comm (k : Fin 5) :
    (fivePairs k).1 * (fivePairs k).2 = (fivePairs k).2 * (fivePairs k).1 := by
  fin_cases k <;> (apply Subtype.ext; ext <;> simp [fivePairs, g_a, g_b2, g_bab, g_c, g_d2])

/-- Skew-symmetrized evaluation `ω(x, y) - ω(y, x)` at a commuting pair `(x, y)`. -/
def skewEval (p : G0 × G0) : GroupZ G0 2 →ₗ[ℚ] ℚ where
  toFun ω := ω.1 ![p.1, p.2] - ω.1 ![p.2, p.1]
  map_add' _ _ := (sub_add_sub_comm _ _ _ _).symm
  map_smul' c _ := (mul_sub c _ _).symm

private lemma skewEval_eq_zero_of_coboundary (p : G0 × G0) (hcomm : p.1 * p.2 = p.2 * p.1)
    (ω : GroupZ G0 2) (hω : ω ∈ (GroupB G0 2).comap (GroupZ G0 2).subtype) :
    skewEval p ω = 0 := by
  rcases hω with ⟨f, hf⟩
  have hf' : groupCoboundary G0 1 f = ω.1 := hf
  change ω.1 ![p.1, p.2] - ω.1 ![p.2, p.1] = 0
  rw [← hf', groupCoboundary1_apply, groupCoboundary1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcomm]
  ring

/-- Induced linear map `GroupH G0 2 →ₗ[ℚ] (Fin 5 → ℚ)` evaluating on the 5 commuting pairs. -/
def skewEvalH : GroupH G0 2 →ₗ[ℚ] (Fin 5 → ℚ) :=
  Submodule.liftQ _ (LinearMap.pi fun k => skewEval (fivePairs k))
    (fun ω hω => LinearMap.mem_ker.mpr (funext fun k =>
      skewEval_eq_zero_of_coboundary (fivePairs k) (fivePairs_comm k) ω hω))

private lemma alphaQ_of00 : alphaQ 0 (FreeGroup.of 0) = 1 := by simp [alphaQ, expSumHom]
private lemma alphaQ_of01 : alphaQ 0 (FreeGroup.of 1) = 0 := by simp [alphaQ, expSumHom]
private lemma alphaQ_of10 : alphaQ 1 (FreeGroup.of 0) = 0 := by simp [alphaQ, expSumHom]
private lemma alphaQ_of11 : alphaQ 1 (FreeGroup.of 1) = 1 := by simp [alphaQ, expSumHom]

private lemma chiVal_one : chiVal 1 = 0 := by simp [chiVal]; rfl
private lemma chiVal_of0 : chiVal (FreeGroup.of 0) = 1 := by simp [chiVal, chiHom]
private lemma chiVal_of1 : chiVal (FreeGroup.of 1) = 0 := by simp [chiVal, chiHom]
private lemma chiSgn_one : chiSgn 1 = 1 := by simp [chiSgn]; rfl
private lemma chiSgn_of0 : chiSgn (FreeGroup.of 0) = 1 := by simp [chiSgn, chiHom]
private lemma chiSgn_of1 : chiSgn (FreeGroup.of 1) = -1 := by simp [chiSgn, chiHom]

private lemma chiVal_b2 : chiVal (FreeGroup.of 1 ^ 2) = 0 := by
  rw [sq, (chi_mul _ _).1, chiVal_of1, mul_zero, add_zero]

private lemma chiSgn_b2 : chiSgn (FreeGroup.of 1 ^ 2) = 1 := by
  rw [sq, (chi_mul _ _).2, chiSgn_of1]; norm_num

private lemma alphaQ_b2_0 : alphaQ 0 (FreeGroup.of 1 ^ 2) = 0 := by
  rw [sq, alphaQ_mul, alphaQ_of01]; norm_num

private lemma alphaQ_b2_1 : alphaQ 1 (FreeGroup.of 1 ^ 2) = 2 := by
  rw [sq, alphaQ_mul, alphaQ_of11]; norm_num

private lemma alphaQ_inv (i : Fin 2) (u : F2) : alphaQ i u⁻¹ = -alphaQ i u := by
  have h := alphaQ_mul i u u⁻¹
  rw [mul_inv_cancel, alphaQ_one] at h; linarith

private lemma alphaQ_bab_0 :
    alphaQ 0 (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = 1 := by
  rw [alphaQ_mul, alphaQ_mul, alphaQ_inv, alphaQ_of01, alphaQ_of00]; norm_num

private lemma alphaQ_bab_1 :
    alphaQ 1 (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = 0 := by
  rw [alphaQ_mul, alphaQ_mul, alphaQ_inv, alphaQ_of11, alphaQ_of10]; norm_num

private lemma chiVal_bab : chiVal (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = -1 := by
  have hinv : chiVal (FreeGroup.of 1)⁻¹ = 0 := by
    have h := (chi_mul (FreeGroup.of 1) (FreeGroup.of 1)⁻¹).1
    rw [mul_inv_cancel, chiVal_one, chiVal_of1, chiSgn_of1] at h
    linarith
  rw [(chi_mul _ _).1, (chi_mul _ _).1, (chi_mul _ _).2,
    chiVal_of1, chiVal_of0, chiSgn_of1, chiSgn_of0, hinv]
  norm_num

private lemma chiSgn_bab : chiSgn (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = 1 := by
  have hinv : chiSgn (FreeGroup.of 1)⁻¹ = -1 := by
    have h := (chi_mul (FreeGroup.of 1) (FreeGroup.of 1)⁻¹).2
    rw [mul_inv_cancel, chiSgn_one, chiSgn_of1] at h
    linarith
  rw [(chi_mul _ _).2, (chi_mul _ _).2, chiSgn_of1, chiSgn_of0, hinv]
  norm_num

private lemma fiveCocycles_linearIndependent :
    LinearIndependent ℚ (fun k : Fin 5 => groupHmk G0 2 (fiveCocycles k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : skewEvalH (∑ k : Fin 5, c k • groupHmk G0 2 (fiveCocycles k)) = 0 := by
    rw [hc, map_zero]
  have hev : ∀ j : Fin 5,
      ∑ k : Fin 5, c k * skewEval (fivePairs j) (fiveCocycles k) = 0 := by
    intro j
    have hj := congrFun h0 j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact hj
  have hM : ∀ j k : Fin 5,
      skewEval (fivePairs j) (fiveCocycles k) =
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 4 => 1
      | 1, 1 => 2
      | 2, 2 => 2
      | 3, 3 => 4
      | 4, 0 => 1 | 4, 4 => -1
      | _, _ => 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      (simp [skewEval, fivePairs, fiveCocycles, omegaCup, omegaFive,
        g_a, g_b2, g_bab, g_c, g_d2, alphaQ_one,
        alphaQ_of00, alphaQ_of10,
        alphaQ_b2_0, alphaQ_b2_1, alphaQ_bab_0, alphaQ_bab_1,
        chiVal_one, chiVal_of0, chiVal_b2, chiVal_bab,
        chiSgn_one, chiSgn_of0, chiSgn_b2, chiSgn_bab]; try norm_num)
  have e0 := hev 0; have e1 := hev 1; have e2 := hev 2; have e3 := hev 3; have e4 := hev 4
  norm_num [Fin.sum_univ_five, hM] at e0 e1 e2 e3 e4
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith
  · change c 4 = 0; linarith

/-! ### Part C: `dim_ℚ H²(FL2 × FL2, ℚ) ≤ 4` via central extensions -/

abbrev FL2 : Type := FreeLieAlgebra ℚ (Fin 2)
abbrev L0 : Type := FL2 × FL2

private lemma lieCoboundaryRaw1_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (η : LieCochain L 1) (x y : L) :
    lieCoboundaryRaw L 1 η ![x, y] = - η ![⁅x, y⁆] := by
  have h01 : (0 : Fin 2) < 1 := by decide
  have h00 : ¬ ((0 : Fin 2) < 0) := by decide
  have h10 : ¬ ((1 : Fin 2) < 0) := by decide
  have h11 : ¬ ((1 : Fin 2) < 1) := by decide
  rw [lieCoboundaryRaw]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [dif_pos h01, dif_neg h00, dif_neg h10, dif_neg h11, LinearMap.zero_apply,
    Pi.zero_apply, zero_add, add_zero, LinearMap.smul_apply, Pi.smul_apply, LinearMap.comp_apply,
    LinearMap.funLeft_apply, lieCochainToFun, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  have harg : ceArg L (0 : Fin 2) (1 : Fin 2) h01 ![x, y] = ![⁅x, y⁆] := by
    funext i; fin_cases i; rfl
  rw [harg]
  norm_num

private lemma lieCoboundaryRaw2_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x y z : L) :
    lieCoboundaryRaw L 2 ω ![x, y, z] =
      - ω ![⁅x, y⁆, z] + ω ![⁅x, z⁆, y] - ω ![⁅y, z⁆, x] := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h00 : ¬ ((0 : Fin 3) < 0) := by decide
  have h10 : ¬ ((1 : Fin 3) < 0) := by decide
  have h11 : ¬ ((1 : Fin 3) < 1) := by decide
  have h20 : ¬ ((2 : Fin 3) < 0) := by decide
  have h21 : ¬ ((2 : Fin 3) < 1) := by decide
  have h22 : ¬ ((2 : Fin 3) < 2) := by decide
  rw [lieCoboundaryRaw]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [dif_pos h01, dif_pos h02, dif_pos h12,
    dif_neg h00, dif_neg h10, dif_neg h11, dif_neg h20, dif_neg h21, dif_neg h22,
    LinearMap.zero_apply, Pi.zero_apply, zero_add, add_zero, LinearMap.smul_apply,
    Pi.smul_apply, LinearMap.comp_apply, LinearMap.funLeft_apply, lieCochainToFun,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  have ha01 : ceArg L (0 : Fin 3) (1 : Fin 3) h01 ![x, y, z] = ![⁅x, y⁆, z] := by
    funext i; fin_cases i <;> rfl
  have ha02 : ceArg L (0 : Fin 3) (2 : Fin 3) h02 ![x, y, z] = ![⁅x, z⁆, y] := by
    funext i; fin_cases i <;> rfl
  have ha12 : ceArg L (1 : Fin 3) (2 : Fin 3) h12 ![x, y, z] = ![⁅y, z⁆, x] := by
    funext i; fin_cases i <;> rfl
  rw [ha01, ha02, ha12]
  norm_num; ring

private lemma lieCochain2_alt {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x : L) : ω ![x, x] = 0 :=
  ω.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma lieCochain2_skew {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x y : L) : ω ![y, x] = - ω ![x, y] := by
  have h : ω (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = - ω ![x, y] := by
    simpa [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] using
      ω.map_perm ![x, y] (Equiv.swap (0 : Fin 2) 1)
  have hcomp : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rwa [hcomp] at h

private lemma lieCochain2_add_left {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x₁ x₂ y : L) :
    ω ![x₁ + x₂, y] = ω ![x₁, y] + ω ![x₂, y] := by
  have h := ω.map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

private lemma lieCochain2_add_right {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x y₁ y₂ : L) :
    ω ![x, y₁ + y₂] = ω ![x, y₁] + ω ![x, y₂] := by
  have h := ω.map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

private lemma lieCochain2_smul_left {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (c : ℚ) (x y : L) :
    ω ![c • x, y] = c * ω ![x, y] := by
  have h := ω.map_update_smul ![x, y] 0 c x
  have h0 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1] at h

private lemma lieCochain2_smul_right {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (c : ℚ) (x y : L) :
    ω ![x, c • y] = c * ω ![x, y] := by
  have h := ω.map_update_smul ![x, y] 1 c y
  have h0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1] at h

private lemma lieCochain2_zero_left {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (y : L) : ω ![0, y] = 0 := by
  have := lieCochain2_smul_left ω 0 0 y
  simpa using this

private lemma lieCochain2_zero_right {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (ω : LieCochain L 2) (x : L) : ω ![x, 0] = 0 := by
  have := lieCochain2_smul_right ω 0 x 0
  simpa using this

/-- Central extension `L × ℚ` associated to a Lie 2-cocycle `c : LieZ L 2`. -/
structure CentExt {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) where
  fst : L
  snd : ℚ

private lemma centExt_add_lie {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (a b d : CentExt c) :
    (⟨⁅a.fst + b.fst, d.fst⁆, c.1 ![a.fst + b.fst, d.fst]⟩ : CentExt c) =
    (⟨⁅a.fst, d.fst⁆ + ⁅b.fst, d.fst⁆, c.1 ![a.fst, d.fst] + c.1 ![b.fst, d.fst]⟩ : CentExt c) := by
  congr 1
  · exact add_lie a.fst b.fst d.fst
  · exact lieCochain2_add_left c.1 a.fst b.fst d.fst

private lemma centExt_lie_add {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (a b d : CentExt c) :
    (⟨⁅a.fst, b.fst + d.fst⁆, c.1 ![a.fst, b.fst + d.fst]⟩ : CentExt c) =
    (⟨⁅a.fst, b.fst⁆ + ⁅a.fst, d.fst⁆, c.1 ![a.fst, b.fst] + c.1 ![a.fst, d.fst]⟩ : CentExt c) := by
  congr 1
  · exact lie_add a.fst b.fst d.fst
  · exact lieCochain2_add_right c.1 a.fst b.fst d.fst

private lemma centExt_lie_self {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (a : CentExt c) :
    (⟨⁅a.fst, a.fst⁆, c.1 ![a.fst, a.fst]⟩ : CentExt c) = (⟨0, 0⟩ : CentExt c) := by
  congr 1
  · exact lie_self a.fst
  · exact lieCochain2_alt c.1 a.fst

private lemma centExt_leibniz {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (a b d : CentExt c) :
    (⟨⁅a.fst, ⁅b.fst, d.fst⁆⁆, c.1 ![a.fst, ⁅b.fst, d.fst⁆]⟩ : CentExt c) =
    (⟨⁅⁅a.fst, b.fst⁆, d.fst⁆ + ⁅b.fst, ⁅a.fst, d.fst⁆⁆,
      c.1 ![⁅a.fst, b.fst⁆, d.fst] + c.1 ![b.fst, ⁅a.fst, d.fst⁆]⟩ : CentExt c) := by
  congr 1
  · exact leibniz_lie a.fst b.fst d.fst
  · have hz : lieCoboundaryRaw L 2 c.1 ![a.fst, b.fst, d.fst] = 0 :=
      congrFun (LinearMap.mem_ker.mp c.2) ![a.fst, b.fst, d.fst]
    rw [lieCoboundaryRaw2_apply] at hz
    have h1 := lieCochain2_skew c.1 ⁅b.fst, d.fst⁆ a.fst
    have h2 := lieCochain2_skew c.1 ⁅a.fst, d.fst⁆ b.fst
    linarith

private lemma centExt_lie_smul {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (r : ℚ) (a b : CentExt c) :
    (⟨⁅a.fst, r • b.fst⁆, c.1 ![a.fst, r • b.fst]⟩ : CentExt c) =
    (⟨r • ⁅a.fst, b.fst⁆, r * c.1 ![a.fst, b.fst]⟩ : CentExt c) := by
  congr 1
  · exact lie_smul r a.fst b.fst
  · exact lieCochain2_smul_right c.1 r a.fst b.fst

private lemma centExt_zsmul_succ {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (n : ℕ) (a : CentExt c) :
    (⟨((n.succ : ℕ) : ℤ) • a.fst, ((n.succ : ℕ) : ℤ) • a.snd⟩ : CentExt c) =
    (⟨((n : ℕ) : ℤ) • a.fst + a.fst, ((n : ℕ) : ℤ) • a.snd + a.snd⟩ : CentExt c) := by
  congr 1
  · push_cast; rw [add_zsmul, one_zsmul]
  · push_cast; rw [add_zsmul, one_zsmul]

private lemma centExt_zsmul_neg {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2)
    (n : ℕ) (a : CentExt c) :
    (⟨Int.negSucc n • a.fst, Int.negSucc n • a.snd⟩ : CentExt c) =
    (⟨-(((n.succ : ℕ) : ℤ) • a.fst), -(((n.succ : ℕ) : ℤ) • a.snd)⟩ : CentExt c) := by
  congr 1
  · rw [negSucc_zsmul, ← natCast_zsmul]
  · simp; ring

instance instAddCommGroupCentExt {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) :
    AddCommGroup (CentExt c) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  nsmul_zero a := congrArg₂ CentExt.mk (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := congrArg₂ CentExt.mk (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := congrArg₂ CentExt.mk (zero_zsmul a.fst) (zero_zsmul a.snd)
  zsmul_succ' := centExt_zsmul_succ c
  zsmul_neg' := centExt_zsmul_neg c
  add_assoc a b d :=
    congrArg₂ CentExt.mk (add_assoc a.fst b.fst d.fst) (add_assoc a.snd b.snd d.snd)
  zero_add a := congrArg₂ CentExt.mk (zero_add a.fst) (zero_add a.snd)
  add_zero a := congrArg₂ CentExt.mk (add_zero a.fst) (add_zero a.snd)
  neg_add_cancel a := congrArg₂ CentExt.mk (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := congrArg₂ CentExt.mk (add_comm a.fst b.fst) (add_comm a.snd b.snd)

instance instModuleCentExt {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) :
    Module ℚ (CentExt c) where
  smul r a := ⟨r • a.fst, r * a.snd⟩
  one_smul a := congrArg₂ CentExt.mk (one_smul ℚ a.fst) (one_mul a.snd)
  mul_smul r s a := congrArg₂ CentExt.mk (mul_smul r s a.fst) (mul_assoc r s a.snd)
  smul_zero r := congrArg₂ CentExt.mk (smul_zero r) (mul_zero r)
  smul_add r a b := congrArg₂ CentExt.mk (smul_add r a.fst b.fst) (mul_add r a.snd b.snd)
  add_smul r s a := congrArg₂ CentExt.mk (add_smul r s a.fst) (add_mul r s a.snd)
  zero_smul a := congrArg₂ CentExt.mk (zero_smul ℚ a.fst) (zero_mul a.snd)

instance instLieRingCentExt {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) :
    LieRing (CentExt c) where
  bracket a b := ⟨⁅a.fst, b.fst⁆, c.1 ![a.fst, b.fst]⟩
  add_lie := centExt_add_lie c
  lie_add := centExt_lie_add c
  lie_self := centExt_lie_self c
  leibniz_lie := centExt_leibniz c

instance instLieAlgebraCentExt {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) :
    LieAlgebra ℚ (CentExt c) where
  lie_smul := centExt_lie_smul c

/-- First projection `CentExt c →ₗ⁅ℚ⁆ L`. -/
def centExtFst {L : Type*} [LieRing L] [LieAlgebra ℚ L] (c : LieZ L 2) :
    CentExt c →ₗ⁅ℚ⁆ L where
  toFun a := a.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private lemma freeLie_H2_zero (c : LieZ FL2 2) :
    ∃ f : FL2 →ₗ[ℚ] ℚ, ∀ x y : FL2, c.1 ![x, y] = - f ⁅x, y⁆ := by
  let φ : FL2 →ₗ⁅ℚ⁆ CentExt c :=
    FreeLieAlgebra.lift ℚ (fun i : Fin 2 => (⟨FreeLieAlgebra.of ℚ i, 0⟩ : CentExt c))
  have hfst : (centExtFst c).comp φ = LieHom.id := by
    apply (FreeLieAlgebra.lift ℚ).symm.injective
    ext i
    simp [φ, centExtFst]
  have hfst_apply : ∀ x : FL2, (φ x).fst = x := fun x =>
    congrArg (fun g : FL2 →ₗ⁅ℚ⁆ FL2 => g x) hfst
  let f : FL2 →ₗ[ℚ] ℚ :=
    { toFun := fun x => - (φ x).snd
      map_add' := fun x y => by
        show -(φ (x + y)).snd = -(φ x).snd + -(φ y).snd
        rw [map_add]; change -((φ x).snd + (φ y).snd) = _; ring
      map_smul' := fun r x => by
        show -(φ (r • x)).snd = r * -(φ x).snd
        rw [map_smul]; change -(r * (φ x).snd) = _; ring }
  refine ⟨f, fun x y => ?_⟩
  have hlie := φ.map_lie (x := x) (y := y)
  have hsnd := congrArg CentExt.snd hlie
  change (φ ⁅x, y⁆).snd = c.1 ![(φ x).fst, (φ y).fst] at hsnd
  rw [hfst_apply x, hfst_apply y] at hsnd
  change c.1 ![x, y] = - (-(φ ⁅x, y⁆).snd)
  linarith

private lemma freeLie_lieSpan_of :
    LieSubalgebra.lieSpan ℚ FL2 (Set.range (FreeLieAlgebra.of ℚ : Fin 2 → FL2)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S := LieSubalgebra.lieSpan ℚ FL2 (Set.range (FreeLieAlgebra.of ℚ : Fin 2 → FL2))
  let ψ : FL2 →ₗ⁅ℚ⁆ S :=
    FreeLieAlgebra.lift ℚ fun i => ⟨FreeLieAlgebra.of ℚ i, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩⟩
  have hcomp : S.incl.comp ψ = LieHom.id := by
    apply (FreeLieAlgebra.lift ℚ).symm.injective
    ext i
    simp [ψ]
  have hx : (ψ x).1 = x := congrArg (fun g : FL2 →ₗ⁅ℚ⁆ FL2 => g x) hcomp
  rw [← hx]
  exact (ψ x).2

private lemma freeLie_induction (P : FL2 → Prop)
    (h0 : P 0)
    (hof : ∀ i : Fin 2, P (FreeLieAlgebra.of ℚ i))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : ℚ) x, P x → P (r • x))
    (hlie : ∀ x y, P x → P y → P ⁅x, y⁆) :
    ∀ x : FL2, P x := by
  let S : LieSubalgebra ℚ FL2 :=
    { carrier := { x | P x }
      add_mem' := fun hx hy => hadd _ _ hx hy
      zero_mem' := h0
      smul_mem' := fun r _ hx => hsmul r _ hx
      lie_mem' := fun hx hy => hlie _ _ hx hy }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← freeLie_lieSpan_of, LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, rfl⟩
    exact hof i
  intro x
  have : x ∈ S := by rw [htop]; trivial
  exact this

/-- Evaluation map `LieZ L0 2 →ₗ[ℚ] (Fin 2 × Fin 2 → ℚ)` on cross-pairs `(of i, 0), (0, of j)`. -/
def lieEval4 : LieZ L0 2 →ₗ[ℚ] (Fin 2 × Fin 2 → ℚ) where
  toFun c p := c.1 ![(FreeLieAlgebra.of ℚ p.1, 0), (0, FreeLieAlgebra.of ℚ p.2)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lieEval4_vanishes_on_B2 (c : LieZ L0 2)
    (hc : c ∈ (LieB L0 2).comap (LieZ L0 2).subtype) : lieEval4 c = 0 := by
  rcases hc with ⟨η, hη⟩
  ext ⟨i, j⟩
  change c.1 ![(FreeLieAlgebra.of ℚ i, 0), (0, FreeLieAlgebra.of ℚ j)] = 0
  have h := congrFun hη ![(FreeLieAlgebra.of ℚ i, 0), (0, FreeLieAlgebra.of ℚ j)]
  change lieCoboundaryRaw L0 1 η ![(FreeLieAlgebra.of ℚ i, 0), (0, FreeLieAlgebra.of ℚ j)] =
    c.1 ![(FreeLieAlgebra.of ℚ i, 0), (0, FreeLieAlgebra.of ℚ j)] at h
  rw [← h, lieCoboundaryRaw1_apply]
  have hbr : ⁅((FreeLieAlgebra.of ℚ i, (0 : FL2)) : L0),
      ((0 : FL2), FreeLieAlgebra.of ℚ j)⁆ = 0 := by
    apply Prod.ext
    · exact lie_zero _
    · exact zero_lie _
  rw [hbr]
  have h0 : η ![0] = 0 := by
    have := η.map_update_smul ![0] 0 (0 : ℚ) 0
    have hu : Function.update ![(0 : L0)] 0 ((0 : ℚ) • (0 : L0)) = ![0] := by
      funext k; fin_cases k; simp
    have hu2 : Function.update ![(0 : L0)] 0 (0 : L0) = ![0] := by
      funext k; fin_cases k; rfl
    rw [hu, hu2, zero_smul] at this; exact this
  rw [h0, neg_zero]

/-- Induced linear map `LieH L0 2 →ₗ[ℚ] (Fin 2 × Fin 2 → ℚ)`. -/
def lieEval4H : LieH L0 2 →ₗ[ℚ] (Fin 2 × Fin 2 → ℚ) :=
  Submodule.liftQ _ lieEval4 fun c hc => LinearMap.mem_ker.mpr (lieEval4_vanishes_on_B2 c hc)

/-- Pull back a `LieCochain L0 2` along a Lie hom `FL2 →ₗ⁅ℚ⁆ L0`. -/
def pullLieCochain2 (φ : FL2 →ₗ⁅ℚ⁆ L0) (ω : LieCochain L0 2) : LieCochain FL2 2 :=
  ω.compLinearMap φ.toLinearMap

private lemma pullLieCochain2_mem_Z (φ : FL2 →ₗ⁅ℚ⁆ L0) (c : LieZ L0 2) :
    pullLieCochain2 φ c.1 ∈ LieZ FL2 2 := by
  rw [LieZ, LinearMap.mem_ker]
  ext x
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx, lieCoboundaryRaw2_apply, Pi.zero_apply]
  have hz : lieCoboundaryRaw L0 2 c.1 ![φ (x 0), φ (x 1), φ (x 2)] = 0 :=
    congrFun (LinearMap.mem_ker.mp c.2) ![φ (x 0), φ (x 1), φ (x 2)]
  rw [lieCoboundaryRaw2_apply] at hz
  have hcomp : ∀ u v : FL2, pullLieCochain2 φ c.1 ![u, v] = c.1 ![φ u, φ v] := fun u v => by
    change c.1 (φ.toLinearMap ∘ ![u, v]) = c.1 ![φ u, φ v]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hcomp, hcomp, hcomp, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
  exact hz

private lemma lieEval4H_injective : Function.Injective lieEval4H := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H c =>
    have hzero : lieEval4 c = 0 := LinearMap.mem_ker.mp hq
    -- Step 1: all cross-terms `c.1 ![(x, 0), (0, y)]` vanish
    have hcross : ∀ x y : FL2, c.1 ![(x, 0), (0, y)] = 0 := by
      intro x
      refine freeLie_induction (fun x => ∀ y : FL2, c.1 ![(x, 0), (0, y)] = 0) ?_ ?_ ?_ ?_ ?_ x
      · intro y; exact lieCochain2_zero_left c.1 (0, y)
      · intro i y
        refine freeLie_induction (fun y => c.1 ![(FreeLieAlgebra.of ℚ i, 0), (0, y)] = 0)
          ?_ ?_ ?_ ?_ ?_ y
        · exact lieCochain2_zero_right c.1 (FreeLieAlgebra.of ℚ i, 0)
        · intro j; exact congrFun hzero (i, j)
        · intro y₁ y₂ hy₁ hy₂
          have hpair : ((0 : FL2), y₁ + y₂) = (0, y₁) + (0, y₂) := by ext <;> simp
          rw [hpair, lieCochain2_add_right, hy₁, hy₂, add_zero]
        · intro r y' hy'
          have hpair : ((0 : FL2), r • y') = r • (0, y') := by ext <;> simp
          rw [hpair, lieCochain2_smul_right, hy', mul_zero]
        · intro y₁ y₂ _ _
          have hz : lieCoboundaryRaw L0 2 c.1
              ![(FreeLieAlgebra.of ℚ i, 0), (0, y₁), (0, y₂)] = 0 :=
            congrFun (LinearMap.mem_ker.mp c.2) ![(FreeLieAlgebra.of ℚ i, 0), (0, y₁), (0, y₂)]
          rw [lieCoboundaryRaw2_apply] at hz
          have hb1 : ⁅((FreeLieAlgebra.of ℚ i, (0 : FL2)) : L0), ((0 : FL2), y₁)⁆ = 0 :=
            Prod.ext (lie_zero _) (zero_lie _)
          have hb2 : ⁅((FreeLieAlgebra.of ℚ i, (0 : FL2)) : L0), ((0 : FL2), y₂)⁆ = 0 :=
            Prod.ext (lie_zero _) (zero_lie _)
          have hb3 : ⁅(((0 : FL2), y₁) : L0), ((0 : FL2), y₂)⁆ = (0, ⁅y₁, y₂⁆) :=
            Prod.ext (lie_zero _) rfl
          rw [hb1, hb2, hb3, lieCochain2_zero_left, lieCochain2_zero_left,
            lieCochain2_skew] at hz
          linarith
      · intro x₁ x₂ hx₁ hx₂ y
        have hpair : (x₁ + x₂, (0 : FL2)) = (x₁, 0) + (x₂, 0) := by ext <;> simp
        rw [hpair, lieCochain2_add_left, hx₁ y, hx₂ y, add_zero]
      · intro r x' hx' y
        have hpair : (r • x', (0 : FL2)) = r • (x', 0) := by ext <;> simp
        rw [hpair, lieCochain2_smul_left, hx' y, mul_zero]
      · intro x₁ x₂ _ _ y
        have hz : lieCoboundaryRaw L0 2 c.1 ![(x₁, 0), (x₂, 0), (0, y)] = 0 :=
          congrFun (LinearMap.mem_ker.mp c.2) ![(x₁, 0), (x₂, 0), (0, y)]
        rw [lieCoboundaryRaw2_apply] at hz
        have hb1 : ⁅((x₁, (0 : FL2)) : L0), (x₂, (0 : FL2))⁆ = (⁅x₁, x₂⁆, 0) :=
          Prod.ext rfl (lie_zero _)
        have hb2 : ⁅((x₁, (0 : FL2)) : L0), ((0 : FL2), y)⁆ = 0 :=
          Prod.ext (lie_zero _) (zero_lie _)
        have hb3 : ⁅((x₂, (0 : FL2)) : L0), ((0 : FL2), y)⁆ = 0 :=
          Prod.ext (lie_zero _) (zero_lie _)
        rw [hb1, hb2, hb3, lieCochain2_zero_left, lieCochain2_zero_left] at hz
        linarith
    -- Step 2: trivialize each factor via `freeLie_H2_zero`
    let inlL : FL2 →ₗ⁅ℚ⁆ L0 := LieHom.inl ℚ FL2 FL2
    let inrL : FL2 →ₗ⁅ℚ⁆ L0 := LieHom.inr ℚ FL2 FL2
    obtain ⟨f₁, hf₁⟩ := freeLie_H2_zero ⟨pullLieCochain2 inlL c.1, pullLieCochain2_mem_Z inlL c⟩
    obtain ⟨f₂, hf₂⟩ := freeLie_H2_zero ⟨pullLieCochain2 inrL c.1, pullLieCochain2_mem_Z inrL c⟩
    let η : LieCochain L0 1 :=
      { toFun := fun v => f₁ (v 0).1 + f₂ (v 0).2
        map_update_add' := fun _ i x y => by
          fin_cases i
          simp [map_add]
          ring
        map_update_smul' := fun _ i r x => by
          fin_cases i
          simp [map_smul, smul_eq_mul, mul_add]
        map_eq_zero_of_eq' := fun _ i j _ hij => absurd (Subsingleton.elim i j) hij }
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨η, ?_⟩
    funext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, lieCoboundaryRaw1_apply]
    change - (f₁ (⁅v 0, v 1⁆.1) + f₂ (⁅v 0, v 1⁆.2)) = c.1 ![v 0, v 1]
    have hsplit0 : v 0 = ((v 0).1, 0) + (0, (v 0).2) := by ext <;> simp
    have hsplit1 : v 1 = ((v 1).1, 0) + (0, (v 1).2) := by ext <;> simp
    conv_rhs => rw [hsplit0, hsplit1]
    rw [lieCochain2_add_left, lieCochain2_add_right, lieCochain2_add_right,
      hcross (v 0).1 (v 1).2, lieCochain2_skew c.1 ((v 1).1, 0) (0, (v 0).2),
      hcross (v 1).1 (v 0).2]
    have h1 : c.1 ![((v 0).1, 0), ((v 1).1, 0)] = - f₁ ⁅(v 0).1, (v 1).1⁆ := by
      have := hf₁ (v 0).1 (v 1).1
      have hcomp : pullLieCochain2 inlL c.1 ![(v 0).1, (v 1).1] =
          c.1 ![((v 0).1, 0), ((v 1).1, 0)] := by
        change c.1 (inlL.toLinearMap ∘ ![(v 0).1, (v 1).1]) = _
        congr 1; funext i; fin_cases i <;> rfl
      rwa [hcomp] at this
    have h2 : c.1 ![(0, (v 0).2), (0, (v 1).2)] = - f₂ ⁅(v 0).2, (v 1).2⁆ := by
      have := hf₂ (v 0).2 (v 1).2
      have hcomp : pullLieCochain2 inrL c.1 ![(v 0).2, (v 1).2] =
          c.1 ![(0, (v 0).2), (0, (v 1).2)] := by
        change c.1 (inrL.toLinearMap ∘ ![(v 0).2, (v 1).2]) = _
        congr 1; funext i; fin_cases i <;> rfl
      rwa [hcomp] at this
    rw [h1, h2]
    change -(f₁ ⁅(v 0).1, (v 1).1⁆ + f₂ ⁅(v 0).2, (v 1).2⁆) = _
    ring

private lemma not_gradedCohomologyIso_G0_L0 : ¬ GradedCohomologyIso G0 L0 := by
  rintro ⟨Φ, _, _⟩
  let e : GroupH G0 2 →ₗ[ℚ] (Fin 2 × Fin 2 → ℚ) := lieEval4H.comp (Φ 2).toLinearMap
  have hinj : Function.Injective e := lieEval4H_injective.comp (Φ 2).injective
  have hli : LinearIndependent ℚ (fun k : Fin 5 => e (groupHmk G0 2 (fiveCocycles k))) :=
    fiveCocycles_linearIndependent.map' e (LinearMap.ker_eq_bot.mpr hinj)
  have hle := hli.fintype_card_le_finrank
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hfr : Module.finrank ℚ (Fin 2 × Fin 2 → ℚ) = 4 := by
    rw [Module.finrank_pi_fintype]; simp
  omega

/-! ### Part D (Sections D0–D2): Functoriality, `MalcevLie G0 ≃ MalcevLie P2 ≃ (MalcevLie F2)²` -/

open scoped TensorProduct

/-! #### D0: Polynomial ODE helper, nilpotent inverses, `augIdealPow`, and `mapMalcev` -/

private lemma poly_ode_one_plus_X {n : ℕ} {P : Polynomial ℚ}
    (h0 : P.coeff 0 = 1)
    (hode : ∀ k, k + 1 < n → ((1 + Polynomial.X) * P.derivative - P).coeff k = 0) :
    ∀ k, k < n → P.coeff k = (1 + Polynomial.X : Polynomial ℚ).coeff k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [h0]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | succ k ih =>
    intro hk
    have h := hode k hk
    cases k with
    | zero =>
      rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_derivative, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        zero_mul] at h
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero] at h
      have h1 : P.coeff 1 = 1 := by linarith
      rw [h1]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
    | succ m =>
      rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_derivative, Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
      have hm_lt : m + 1 < n := lt_trans (Nat.lt_succ_self _) hk
      have hm := ih hm_lt
      cases m with
      | zero =>
        simp only [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_add] at hm ⊢
        norm_num at hm h ⊢
        linarith
      | succ m' =>
        have hm0 : P.coeff (m' + 2) = 0 := by
          simpa [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] using hm
        rw [hm0] at h
        have hpos : ((m' + 2 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hcoeff : P.coeff (m' + 2 + 1) = 0 := by
          have : P.coeff (m' + 2 + 1) * ((m' + 2 : ℕ) + 1 : ℚ) = 0 := by
            push_cast at h ⊢; linarith
          exact (mul_eq_zero.mp this).resolve_right (by push_cast at hpos ⊢; exact hpos)
        rw [hcoeff]
        simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma poly_aeval_eq_of_nilp {A : Type*} [Ring A] [Algebra ℚ A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) {P Q : Polynomial ℚ}
    (h : ∀ k, k < n → P.coeff k = Q.coeff k) :
    Polynomial.aeval x P = Polynomial.aeval x Q := by
  have hsub : Polynomial.aeval x (P - Q) = 0 := by
    rw [Polynomial.aeval_eq_sum_range (p := P - Q)]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < n
    · rw [Polynomial.coeff_sub, h k hk, sub_self, zero_smul]
    · have hge : n ≤ k := Nat.le_of_not_lt hk
      have hpow : x ^ k = 0 := by
        rw [← Nat.add_sub_of_le hge, pow_add, hx, zero_mul]
      rw [hpow, smul_zero]
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

private lemma poly_mul_coeff_zero_of_lt {m : ℕ} {P Q : Polynomial ℚ}
    (hQ : ∀ k, k < m → Q.coeff k = 0) :
    ∀ k, k < m → (P * Q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hle : p.2 ≤ k := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  rw [hQ p.2 (lt_of_le_of_lt hle hk), mul_zero]

private lemma poly_mul_coeff_zero_of_lt_left {m : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ k, k < m → P.coeff k = 0) :
    ∀ k, k < m → (P * Q).coeff k = 0 := by
  rw [mul_comm]
  exact poly_mul_coeff_zero_of_lt hP

private lemma poly_pow_coeff_zero_of_lt {Q : Polynomial ℚ} (hQ0 : Q.coeff 0 = 0) :
    ∀ (d k : ℕ), k < d → (Q ^ d).coeff k = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hQ0, mul_zero]
    · have hlt : p.1 < d := by omega
      rw [ih p.1 hlt, zero_mul]

private lemma poly_comp_coeff_zero_of_lt {m : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ k, k < m → P.coeff k = 0) (hQ0 : Q.coeff 0 = 0) :
    ∀ k, k < m → (P.comp Q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d _
  rw [Polynomial.coeff_C_mul]
  by_cases hdm : d < m
  · rw [hP d hdm, zero_mul]
  · rw [poly_pow_coeff_zero_of_lt hQ0 d k (lt_of_lt_of_le hk (Nat.le_of_not_lt hdm)), mul_zero]

/-- Geometric inverse series `∑_{k < n} (-1)^k x^k` in any `ℚ`-algebra. -/
def geomSeries {A : Type*} [Ring A] [Algebra ℚ A] (n : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • x ^ k

private lemma one_add_mul_geomSeries {A : Type*} [Ring A] [Algebra ℚ A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) :
    (1 + x) * geomSeries n x = 1 := by
  unfold geomSeries
  rw [Finset.mul_sum]
  simp only [add_mul, one_mul]
  have hshift : ∀ k, x * ((-1 : ℚ) ^ k • x ^ k) = -((-1 : ℚ) ^ (k + 1) • x ^ (k + 1)) := by
    intro k
    rw [Algebra.mul_smul_comm, ← pow_succ', pow_succ (-1 : ℚ), mul_neg_one, neg_smul, neg_neg]
  simp_rw [hshift, ← sub_eq_add_neg]
  have htel := Finset.sum_range_sub' (fun k => (-1 : ℚ) ^ k • x ^ k) n
  rw [htel, pow_zero, pow_zero, one_smul, hx, smul_zero, sub_zero]

private lemma geomSeries_mul_one_add {A : Type*} [Ring A] [Algebra ℚ A]
    {n : ℕ} {x : A} (hx : x ^ n = 0) :
    geomSeries n x * (1 + x) = 1 := by
  unfold geomSeries
  rw [Finset.sum_mul]
  simp only [mul_add, mul_one]
  have hshift : ∀ k, ((-1 : ℚ) ^ k • x ^ k) * x = -((-1 : ℚ) ^ (k + 1) • x ^ (k + 1)) := by
    intro k
    rw [Algebra.smul_mul_assoc, ← pow_succ, pow_succ (-1 : ℚ), mul_neg_one, neg_smul, neg_neg]
  simp_rw [hshift, ← sub_eq_add_neg]
  have htel := Finset.sum_range_sub' (fun k => (-1 : ℚ) ^ k • x ^ k) n
  rw [htel, pow_zero, pow_zero, one_smul, hx, smul_zero, sub_zero]

/-- Unit `1 + x` when `x ^ n = 0`. -/
def mkNilpUnit {A : Type*} [Ring A] [Algebra ℚ A] {n : ℕ} (x : A) (hx : x ^ n = 0) : Aˣ where
  val := 1 + x
  inv := geomSeries n x
  val_inv := one_add_mul_geomSeries hx
  inv_val := geomSeries_mul_one_add hx

private lemma eq_of_sq_eq_of_nilp {A : Type*} [Ring A] [Algebra ℚ A]
    {n : ℕ} {s y : A} (hcomm : s * y = y * s) (hsq : s * s = y * y)
    (hnilp : ((1 / 2 : ℚ) • ((s - 1) + (y - 1))) ^ n = 0) : s = y := by
  have hfactor : (s - y) * (s + y) = 0 := by
    calc (s - y) * (s + y) = s * s + s * y - y * s - y * y := by noncomm_ring
    _ = 0 := by rw [hcomm, hsq]; abel
  set z : A := (1 / 2 : ℚ) • ((s - 1) + (y - 1))
  have hsy : s + y = (2 : ℚ) • (1 + z) := by
    rw [smul_add, smul_smul]
    norm_num [z]
    rw [two_smul]
    abel
  rw [hsy, Algebra.mul_smul_comm] at hfactor
  have h1 : (s - y) * (1 + z) = 0 := by
    have hinv := congrArg ((1 / 2 : ℚ) • ·) hfactor
    rw [smul_smul, smul_zero] at hinv
    norm_num at hinv
    exact hinv
  have h2 := congrArg (· * geomSeries n z) h1
  rw [mul_assoc, one_add_mul_geomSeries hnilp, mul_one, zero_mul] at h2
  exact sub_eq_zero.mp h2

/-- Binomial coefficient `C(1/2, k)` for `√(1 + X)`. -/
def sqrtCoeff : ℕ → ℚ
  | 0 => 1
  | k + 1 => ((1 / 2 : ℚ) - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) * sqrtCoeff k

/-- Truncated Taylor polynomial of `√(1 + X)` of degree `< n`. -/
def sqrtPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n, sqrtCoeff k • Polynomial.X ^ k

private lemma sqrtPoly_coeff (n k : ℕ) :
    (sqrtPoly n).coeff k = if k < n then sqrtCoeff k else 0 := by
  unfold sqrtPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))
    simp [Polynomial.coeff_X_pow, Ne.symm hjk]

private lemma sqrtPoly_sq_coeff (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, k < n → (sqrtPoly n * sqrtPoly n).coeff k =
      (1 + Polynomial.X : Polynomial ℚ).coeff k := by
  have hS0 : (sqrtPoly n).coeff 0 = 1 := by
    rw [sqrtPoly_coeff, if_pos (by omega)]; rfl
  have hP0 : (sqrtPoly n * sqrtPoly n).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, hS0, one_mul]
  have hSode : ∀ k, k + 1 < n →
      (2 * (1 + Polynomial.X) * (sqrtPoly n).derivative - sqrtPoly n).coeff k = 0 := by
    intro k hk
    have hkn : k < n := lt_trans (Nat.lt_succ_self k) hk
    have hrew : 2 * (1 + Polynomial.X) * (sqrtPoly n).derivative =
        (2 : ℚ) • ((sqrtPoly n).derivative + Polynomial.X * (sqrtPoly n).derivative) := by
      have h2q : (2 : ℚ) = 1 + 1 := by norm_num
      rw [h2q, add_smul, one_smul, mul_assoc, add_mul, one_mul, two_mul]
    rw [Polynomial.coeff_sub, hrew, Polynomial.coeff_smul, Polynomial.coeff_add,
      Polynomial.coeff_derivative, smul_eq_mul]
    rw [sqrtPoly_coeff n (k + 1), if_pos hk, sqrtPoly_coeff n k, if_pos hkn]
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
      simp [sqrtCoeff]
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
        sqrtPoly_coeff n (m + 1), if_pos hkn]
      simp only [sqrtCoeff]
      have hne : ((m + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast at hne ⊢
      field_simp [hne]
      ring
  apply poly_ode_one_plus_X hP0
  intro k hk
  have hderiv : ((1 + Polynomial.X) * (sqrtPoly n * sqrtPoly n).derivative -
      sqrtPoly n * sqrtPoly n) =
      sqrtPoly n * (2 * (1 + Polynomial.X) * (sqrtPoly n).derivative - sqrtPoly n) := by
    rw [Polynomial.derivative_mul]
    ring
  rw [hderiv]
  exact poly_mul_coeff_zero_of_lt (m := n - 1) (fun j hj => hSode j (by omega)) k (by omega)

private lemma aeval_sqrtPoly_sq {A : Type*} [Ring A] [Algebra ℚ A]
    {n : ℕ} (hn : 1 ≤ n) {x : A} (hx : x ^ n = 0) :
    Polynomial.aeval x (sqrtPoly n) * Polynomial.aeval x (sqrtPoly n) = 1 + x := by
  rw [← map_mul]
  have h := poly_aeval_eq_of_nilp hx (sqrtPoly_sq_coeff n hn)
  rw [h, map_add, map_one, Polynomial.aeval_X]

/-! #### RingCon / TwoSidedIdeal algebra-hom lifting and augmentation ideal properties -/

private lemma monoidAlgebra_eq_sum_single {M : Type*} [Monoid M] (r : MonoidAlgebra ℚ M) :
    r = ∑ g ∈ r.coeff.support, r.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
  classical
  apply MonoidAlgebra.ext
  ext x
  have hsum : ∀ (s : Finset M) (F : M → MonoidAlgebra ℚ M),
      (∑ g ∈ s, F g).coeff x = ∑ g ∈ s, (F g).coeff x := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hsum]
  by_cases hx : x ∈ r.coeff.support
  · rw [Finset.sum_eq_single x]
    · simp [MonoidAlgebra.coeff_single]
    · intro g _ hgx
      simp [MonoidAlgebra.coeff_single, hgx]
    · intro h; exact (h hx).elim
  · rw [Finsupp.notMem_support_iff.mp hx]
    symm; apply Finset.sum_eq_zero; intro g hg
    have hgx : g ≠ x := fun h => hx (h ▸ hg)
    simp [MonoidAlgebra.coeff_single, hgx]

private lemma monoidAlgebra_algHom_ext {M A : Type*} [Monoid M] [Ring A] [Algebra ℚ A]
    {f g : MonoidAlgebra ℚ M →ₐ[ℚ] A}
    (h : ∀ m : M, f (MonoidAlgebra.single m (1 : ℚ)) = g (MonoidAlgebra.single m (1 : ℚ))) :
    f = g := by
  apply AlgHom.ext; intro r
  rw [monoidAlgebra_eq_sum_single r, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, h m]

private lemma ringConLiftAlgHom_mul {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℚ A] [Algebra ℚ B] (c : RingCon A) (f : A →ₐ[ℚ] B)
    (hf : ∀ a b, c a b → f a = f b) (x y : c.Quotient) :
    Quotient.liftOn' (x * y) f hf = Quotient.liftOn' x f hf * Quotient.liftOn' y f hf := by
  induction x using Quotient.inductionOn' with
  | h a =>
    induction y using Quotient.inductionOn' with
    | h b => exact map_mul f a b

private lemma ringConLiftAlgHom_add {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℚ A] [Algebra ℚ B] (c : RingCon A) (f : A →ₐ[ℚ] B)
    (hf : ∀ a b, c a b → f a = f b) (x y : c.Quotient) :
    Quotient.liftOn' (x + y) f hf = Quotient.liftOn' x f hf + Quotient.liftOn' y f hf := by
  induction x using Quotient.inductionOn' with
  | h a =>
    induction y using Quotient.inductionOn' with
    | h b => exact map_add f a b

/-- Lift a `ℚ`-algebra homomorphism along a `RingCon` without `Semiring`/`Ring` diamond. -/
def ringConLiftAlgHom {A B : Type*} [Semiring A] [Semiring B] [Algebra ℚ A] [Algebra ℚ B]
    (c : RingCon A) (f : A →ₐ[ℚ] B) (hf : ∀ a b, c a b → f a = f b) :
    c.Quotient →ₐ[ℚ] B where
  toFun x := Quotient.liftOn' x f hf
  map_one' := map_one f
  map_mul' := ringConLiftAlgHom_mul c f hf
  map_zero' := map_zero f
  map_add' := ringConLiftAlgHom_add c f hf
  commutes' := f.commutes

private lemma ringConLiftAlgHom_mk {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℚ A] [Algebra ℚ B] (c : RingCon A) (f : A →ₐ[ℚ] B)
    (hf : ∀ a b, c a b → f a = f b) (a : A) :
    ringConLiftAlgHom c f hf (c.mkₐ ℚ a) = f a := rfl

private lemma twoSidedIdeal_ringCon_eq_of_zero {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] {J : TwoSidedIdeal A} {f : A →ₐ[ℚ] B}
    (hf : ∀ x ∈ J, f x = 0) : ∀ a b, J.ringCon a b → f a = f b := by
  intro a b hab
  have hsub : a - b ∈ J := by
    change J.ringCon (a - b) 0
    simpa using J.ringCon.sub hab (J.ringCon.refl b)
  have hfz := hf (a - b) hsub
  rw [map_sub, sub_eq_zero] at hfz
  exact hfz

private lemma twoSidedIdeal_mk_eq_zero_iff {A : Type*} [Ring A] [Algebra ℚ A]
    (J : TwoSidedIdeal A) (x : A) : J.ringCon.mkₐ ℚ x = 0 ↔ x ∈ J := by
  let _ : Setoid A := J.ringCon.toSetoid
  change (Quotient.mk' x : J.ringCon.Quotient) = Quotient.mk' 0 ↔ J.ringCon x 0
  exact Quotient.eq'

private lemma augIdealPow_succ_le (G : Type*) [Group G] (n : ℕ) :
    augIdealPow G (n + 1) ≤ augIdealPow G n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    simp only [augIdealPow]
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨a, ha, b, ih hb, rfl⟩

private lemma augIdealPow_anti {G : Type*} [Group G] {m n : ℕ} (h : m ≤ n) :
    augIdealPow G n ≤ augIdealPow G m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (augIdealPow_succ_le G _) ih

private lemma augIdealPow_one_eq (G : Type*) [Group G] :
    augIdealPow G 1 = augIdeal G := by
  apply le_antisymm
  · simp only [augIdealPow]
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨a, ha, b, _, rfl⟩
    exact (augIdeal G).mul_mem_right a b ha
  · intro x hx
    have h1 : x * 1 ∈ augIdealPow G 1 :=
      TwoSidedIdeal.subset_span ⟨x, hx, 1, trivial, rfl⟩
    simpa using h1

private lemma augIdealPow_mul_mem {G : Type*} [Group G] {p q : ℕ}
    {a b : MonoidAlgebra ℚ G} (ha : a ∈ augIdealPow G p) (hb : b ∈ augIdealPow G q) :
    a * b ∈ augIdealPow G (p + q) := by
  induction p generalizing a b with
  | zero =>
    rw [zero_add]
    exact (augIdealPow G q).mul_mem_left a b hb
  | succ p ih =>
    let J : TwoSidedIdeal (MonoidAlgebra ℚ G) :=
      TwoSidedIdeal.mk'
        { x | ∀ c ∈ augIdealPow G q, x * c ∈ augIdealPow G (p + 1 + q) }
        (fun c _ => by rw [zero_mul]; exact (augIdealPow G _).zero_mem)
        (fun hx hy c hc => by rw [add_mul]; exact (augIdealPow G _).add_mem (hx c hc) (hy c hc))
        (fun hx c hc => by rw [neg_mul]; exact (augIdealPow G _).neg_mem (hx c hc))
        (fun {r _} hx c hc => by rw [mul_assoc]; exact (augIdealPow G _).mul_mem_left r _ (hx c hc))
        (fun {_ r} hx c hc => by
          rw [mul_assoc]
          exact hx (r * c) ((augIdealPow G q).mul_mem_left r c hc))
    have hle : augIdealPow G (p + 1) ≤ J := by
      simp only [augIdealPow]
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      intro c hc
      dsimp only
      rw [sub_zero, mul_assoc]
      have hyc : y * c ∈ augIdealPow G (p + q) := ih hy hc
      have hstep : x * (y * c) ∈ augIdealPow G (p + q + 1) :=
        TwoSidedIdeal.subset_span ⟨x, hx, y * c, hyc, rfl⟩
      have hidx : p + 1 + q = p + q + 1 := by omega
      rwa [hidx]
    simpa using hle ha b hb

private lemma augIdeal_pow_mem {G : Type*} [Group G] {x : MonoidAlgebra ℚ G}
    (hx : x ∈ augIdeal G) (n : ℕ) : x ^ n ∈ augIdealPow G n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [pow_succ']
    exact TwoSidedIdeal.subset_span ⟨x, hx, x ^ n, ih, rfl⟩

private lemma single_sub_one_mem_augIdeal {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.single g (1 : ℚ) - 1 ∈ augIdeal G := by
  change augHom G (MonoidAlgebra.single g (1 : ℚ) - 1) = 0
  rw [map_sub, map_one]
  simp [augHom]

private lemma augIdeal_eq_sum_sub_one {G : Type*} [Group G] {r : MonoidAlgebra ℚ G}
    (hr : r ∈ augIdeal G) :
    r = ∑ g ∈ r.coeff.support, r.coeff g • (MonoidAlgebra.single g (1 : ℚ) - 1) := by
  have h1 : ∑ g ∈ r.coeff.support, r.coeff g • MonoidAlgebra.single g (1 : ℚ) = r :=
    (monoidAlgebra_eq_sum_single r).symm
  have h2 : ∑ g ∈ r.coeff.support, r.coeff g = 0 := by
    have haug : augHom G r = 0 := hr
    rw [← h1, map_sum] at haug
    simpa [augHom, smul_eq_mul] using haug
  simp only [smul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_smul, h2, zero_smul, sub_zero]

/-- Two-sided ideal `∑_{i + j = k} I_G^i ⊗ I_G^j` in `ℚ[G] ⊗ ℚ[G]`. -/
def coprodFilt (G : Type*) [Group G] (k : ℕ) :
    TwoSidedIdeal (MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G) :=
  TwoSidedIdeal.span
    { t | ∃ i j : ℕ, i + j = k ∧
      ∃ a ∈ augIdealPow G i, ∃ b ∈ augIdealPow G j, t = a ⊗ₜ[ℚ] b }

private lemma coprodFilt_le_tensorFilter (G : Type*) [Group G] (p q : ℕ) :
    coprodFilt G (p + q) ≤ tensorFilter G p q := by
  unfold coprodFilt
  rw [TwoSidedIdeal.span_le]
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  have hsplit : a ⊗ₜ[ℚ] b =
      (a ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G)) * ((1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit]
  by_cases hp : p ≤ i
  · exact (tensorFilter G p q).mul_mem_right _ _
      (TwoSidedIdeal.subset_span (Or.inl ⟨a, augIdealPow_anti hp ha, rfl⟩))
  · have hq : q ≤ j := by omega
    exact (tensorFilter G p q).mul_mem_left _ _
      (TwoSidedIdeal.subset_span (Or.inr ⟨b, augIdealPow_anti hq hb, rfl⟩))

private lemma coprodFilt_mul_mem {G : Type*} [Group G] {k₁ k₂ : ℕ}
    {u v : MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G}
    (hu : u ∈ coprodFilt G k₁) (hv : v ∈ coprodFilt G k₂) :
    u * v ∈ coprodFilt G (k₁ + k₂) := by
  let J1 : TwoSidedIdeal (MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G) :=
    TwoSidedIdeal.mk'
      { x | ∀ w ∈ coprodFilt G k₂, x * w ∈ coprodFilt G (k₁ + k₂) }
      (fun w _ => by rw [zero_mul]; exact (coprodFilt G _).zero_mem)
      (fun hx hy w hw => by rw [add_mul]; exact (coprodFilt G _).add_mem (hx w hw) (hy w hw))
      (fun {x} hx w hw => by
        rw [show -x * w = -(x * w) from neg_mul x w]
        exact (coprodFilt G _).neg_mem (hx w hw))
      (fun {r _} hx w hw => by rw [mul_assoc]; exact (coprodFilt G _).mul_mem_left r _ (hx w hw))
      (fun {_ r} hx w hw => by
        rw [mul_assoc]
        exact hx (r * w) ((coprodFilt G k₂).mul_mem_left r w hw))
  have hle1 : coprodFilt G k₁ ≤ J1 := by
    unfold coprodFilt
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i₁, j₁, hij₁, a, ha, b, hb, rfl⟩
    let J2 : TwoSidedIdeal (MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G) :=
      TwoSidedIdeal.mk'
        { w | ∀ a' ∈ augIdealPow G i₁, ∀ b' ∈ augIdealPow G j₁,
          (a' ⊗ₜ[ℚ] b') * w ∈ coprodFilt G (k₁ + k₂) }
        (fun _ _ _ _ => by rw [mul_zero]; exact (coprodFilt G _).zero_mem)
        (fun hx hy a' ha' b' hb' => by
          rw [mul_add]
          exact (coprodFilt G _).add_mem (hx a' ha' b' hb') (hy a' ha' b' hb'))
        (fun {x} hx a' ha' b' hb' => by
          rw [show (a' ⊗ₜ[ℚ] b') * -x = -((a' ⊗ₜ[ℚ] b') * x) from mul_neg _ x]
          exact (coprodFilt G _).neg_mem (hx a' ha' b' hb'))
        (fun {r _} hx a' ha' b' hb' => by
          rw [← mul_assoc]
          induction r using TensorProduct.induction_on with
          | zero => rw [mul_zero, zero_mul]; exact (coprodFilt G _).zero_mem
          | tmul r₁ r₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            exact hx (a' * r₁) ((augIdealPow G i₁).mul_mem_right a' r₁ ha')
              (b' * r₂) ((augIdealPow G j₁).mul_mem_right b' r₂ hb')
          | add r₁ r₂ ih₁ ih₂ =>
            rw [mul_add, add_mul]
            exact (coprodFilt G _).add_mem ih₁ ih₂)
        (fun {_ r} hx a' ha' b' hb' => by
          rw [← mul_assoc]
          exact (coprodFilt G _).mul_mem_right _ r (hx a' ha' b' hb'))
    have hle2 : coprodFilt G k₂ ≤ J2 := by
      unfold coprodFilt
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨i₂, j₂, hij₂, c, hc, d, hd, rfl⟩
      intro a' ha' b' hb'
      rw [sub_zero, Algebra.TensorProduct.tmul_mul_tmul]
      exact TwoSidedIdeal.subset_span
        ⟨i₁ + i₂, j₁ + j₂, by omega, a' * c, augIdealPow_mul_mem ha' hc,
         b' * d, augIdealPow_mul_mem hb' hd, rfl⟩
    intro w hw
    rw [sub_zero]
    simpa using hle2 hw a ha b hb
  simpa using hle1 hu v hv

private lemma coprodHom_mem_coprodFilt {G : Type*} [Group G] :
    ∀ (k : ℕ) {r : MonoidAlgebra ℚ G}, r ∈ augIdealPow G k →
      coprodHom G r ∈ coprodFilt G k
  | 0, r, _ => by
    have h1 : (1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G) ∈ coprodFilt G 0 :=
      TwoSidedIdeal.subset_span ⟨0, 0, rfl, 1, trivial, 1, trivial, rfl⟩
    have hmul := (coprodFilt G 0).mul_mem_left (coprodHom G r) _ h1
    rw [← Algebra.TensorProduct.one_def, mul_one] at hmul
    exact hmul
  | k + 1, r, hr => by
    have hle : augIdealPow G (k + 1) ≤
        TwoSidedIdeal.ker
          (((coprodFilt G (k + 1)).ringCon.mkₐ ℚ).comp (coprodHom G)).toRingHom := by
      simp only [augIdealPow]
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change ((coprodFilt G (k + 1)).ringCon.mkₐ ℚ) (coprodHom G (x * y)) = 0
      rw [twoSidedIdeal_mk_eq_zero_iff, map_mul]
      have hx1 : coprodHom G x ∈ coprodFilt G 1 := by
        rw [augIdeal_eq_sum_sub_one hx, map_sum]
        have hsum : ∀ (s : Finset G) (F : G → MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G),
            (∀ g ∈ s, F g ∈ coprodFilt G 1) → ∑ g ∈ s, F g ∈ coprodFilt G 1 := by
          intro s F hF
          induction s using Finset.cons_induction with
          | empty => exact (coprodFilt G 1).zero_mem
          | cons g s hg ih =>
            rw [Finset.sum_cons]
            exact (coprodFilt G 1).add_mem (hF g (Finset.mem_cons_self g s))
              (ih fun g' hg' => hF g' (Finset.mem_cons_of_mem hg'))
        apply hsum
        intro g _
        rw [map_smul]
        have hsmul : ∀ (c : ℚ) (t : MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G),
            c • t = (MonoidAlgebra.single (1 : G) c ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G)) * t := by
          intro c t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul']
            congr 1
            rw [show MonoidAlgebra.single (1 : G) c = c • (1 : MonoidAlgebra ℚ G) by
              rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
              smul_mul_assoc, one_mul]
          | add t₁ t₂ ih₁ ih₂ => rw [smul_add, mul_add, ih₁, ih₂]
        rw [hsmul]
        refine (coprodFilt G 1).mul_mem_left _ _ ?_
        have hcg : coprodHom G (MonoidAlgebra.single g (1 : ℚ) - 1) =
            (MonoidAlgebra.single g (1 : ℚ) - 1) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) +
            (1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] (MonoidAlgebra.single g (1 : ℚ) - 1) := by
          have hc1 : coprodHom G (MonoidAlgebra.single g (1 : ℚ)) =
              MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
            simp [coprodHom]
          rw [map_sub, map_one, hc1, Algebra.TensorProduct.one_def,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel
        rw [hcg]
        refine (coprodFilt G 1).add_mem ?_ ?_
        · exact TwoSidedIdeal.subset_span
            ⟨1, 0, rfl, MonoidAlgebra.single g 1 - 1,
             (augIdealPow_one_eq G).symm ▸ single_sub_one_mem_augIdeal g,
             MonoidAlgebra.single g 1, trivial, rfl⟩
        · exact TwoSidedIdeal.subset_span
            ⟨0, 1, rfl, 1, trivial, MonoidAlgebra.single g 1 - 1,
             (augIdealPow_one_eq G).symm ▸ single_sub_one_mem_augIdeal g, rfl⟩
      have hyk := coprodHom_mem_coprodFilt k hy
      have hm := coprodFilt_mul_mem hx1 hyk
      have hidx : 1 + k = k + 1 := by omega
      rwa [hidx] at hm
    exact (twoSidedIdeal_mk_eq_zero_iff (coprodFilt G (k + 1)) (coprodHom G r)).mp (hle hr)

private lemma tensorCoprodHom_eq_of_mk_eq {G : Type*} [Group G] (p q : ℕ)
    {r s : MonoidAlgebra ℚ G}
    (h : (augIdealPow G (p + q)).ringCon.mkₐ ℚ r = (augIdealPow G (p + q)).ringCon.mkₐ ℚ s) :
    tensorCoprodHom G p q r = tensorCoprodHom G p q s ∧
    tensorLeftHom G p q r = tensorLeftHom G p q s ∧
    tensorRightHom G p q r = tensorRightHom G p q s := by
  have hsub : r - s ∈ augIdealPow G (p + q) := by
    rw [← twoSidedIdeal_mk_eq_zero_iff, map_sub, h, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact (twoSidedIdeal_mk_eq_zero_iff (tensorFilter G p q) _).mpr
      (coprodFilt_le_tensorFilter G p q (coprodHom_mem_coprodFilt (p + q) hsub))
  · rw [← sub_eq_zero, ← map_sub]
    exact (twoSidedIdeal_mk_eq_zero_iff (tensorFilter G p q) _).mpr
      (TwoSidedIdeal.subset_span
        (Or.inl ⟨r - s, augIdealPow_anti (Nat.le_add_right p q) hsub, rfl⟩))
  · rw [← sub_eq_zero, ← map_sub]
    exact (twoSidedIdeal_mk_eq_zero_iff (tensorFilter G p q) _).mpr
      (TwoSidedIdeal.subset_span
        (Or.inr ⟨r - s, augIdealPow_anti (Nat.le_add_left q p) hsub, rfl⟩))

/-- Induced `ℚ`-algebra hom `ℚ[G] →ₐ[ℚ] ℚ[H]` from a group hom `φ : G →* H`. -/
def algMap {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    MonoidAlgebra ℚ G →ₐ[ℚ] MonoidAlgebra ℚ H :=
  MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ H) G ((MonoidAlgebra.of ℚ H).comp φ)

private lemma algMap_single {G H : Type*} [Group G] [Group H] (φ : G →* H) (g : G) :
    algMap φ (MonoidAlgebra.single g (1 : ℚ)) = MonoidAlgebra.single (φ g) (1 : ℚ) := by
  simp [algMap, MonoidAlgebra.of_apply]

private lemma algMap_id (G : Type*) [Group G] :
    algMap (MonoidHom.id G) = AlgHom.id ℚ (MonoidAlgebra ℚ G) := by
  apply monoidAlgebra_algHom_ext
  intro g
  simp [algMap_single]

private lemma algMap_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (ψ : H →* K) (φ : G →* H) :
    algMap (ψ.comp φ) = (algMap ψ).comp (algMap φ) := by
  apply monoidAlgebra_algHom_ext
  intro g
  simp [algMap_single]

private lemma augHom_algMap {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (r : MonoidAlgebra ℚ G) : augHom H (algMap φ r) = augHom G r := by
  have h : (augHom H).comp (algMap φ) = augHom G := by
    apply monoidAlgebra_algHom_ext
    intro g
    simp [algMap_single, augHom]
  exact AlgHom.congr_fun h r

private lemma algMap_mem_augIdealPow {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ (n : ℕ) {r : MonoidAlgebra ℚ G}, r ∈ augIdealPow G n → algMap φ r ∈ augIdealPow H n
  | 0, _, _ => trivial
  | n + 1, r, hr => by
    have hle : augIdealPow G (n + 1) ≤
        TwoSidedIdeal.ker (((augIdealPow H (n + 1)).ringCon.mkₐ ℚ).comp (algMap φ)).toRingHom := by
      simp only [augIdealPow]
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change (augIdealPow H (n + 1)).ringCon.mkₐ ℚ (algMap φ (a * b)) = 0
      rw [twoSidedIdeal_mk_eq_zero_iff, map_mul]
      have ha' : algMap φ a ∈ augIdeal H := by
        change augHom H (algMap φ a) = 0
        rw [augHom_algMap]; exact ha
      exact TwoSidedIdeal.subset_span ⟨algMap φ a, ha', algMap φ b,
        algMap_mem_augIdealPow φ n hb, rfl⟩
    exact (twoSidedIdeal_mk_eq_zero_iff _ _).mp (hle hr)

private lemma mapAugQuot_ker {G H : Type*} [Group G] [Group H] (φ : G →* H) (n : ℕ) :
    ∀ a b, (augIdealPow G n).ringCon a b →
      (((augIdealPow H n).ringCon.mkₐ ℚ).comp (algMap φ)) a =
        (((augIdealPow H n).ringCon.mkₐ ℚ).comp (algMap φ)) b :=
  twoSidedIdeal_ringCon_eq_of_zero fun _ hx =>
    (twoSidedIdeal_mk_eq_zero_iff _ _).mpr (algMap_mem_augIdealPow φ n hx)

/-- Functorial algebra hom `AugQuot G n →ₐ[ℚ] AugQuot H n` induced by `φ : G →* H`. -/
def mapAugQuot {G H : Type*} [Group G] [Group H] (φ : G →* H) (n : ℕ) :
    AugQuot G n →ₐ[ℚ] AugQuot H n :=
  ringConLiftAlgHom (augIdealPow G n).ringCon
    (((augIdealPow H n).ringCon.mkₐ ℚ).comp (algMap φ)) (mapAugQuot_ker φ n)

private lemma mapAugQuot_mk {G H : Type*} [Group G] [Group H] (φ : G →* H) (n : ℕ)
    (r : MonoidAlgebra ℚ G) :
    mapAugQuot φ n ((augIdealPow G n).ringCon.mkₐ ℚ r) =
      (augIdealPow H n).ringCon.mkₐ ℚ (algMap φ r) := rfl

private lemma mapAugQuot_id (G : Type*) [Group G] (n : ℕ) :
    mapAugQuot (MonoidHom.id G) n = AlgHom.id ℚ (AugQuot G n) := by
  apply AlgHom.ext; intro x
  rcases (augIdealPow G n).ringCon.mk'_surjective x with ⟨r, rfl⟩
  change mapAugQuot (MonoidHom.id G) n ((augIdealPow G n).ringCon.mkₐ ℚ r) = _
  rw [mapAugQuot_mk, algMap_id]
  rfl

private lemma mapAugQuot_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (ψ : H →* K) (φ : G →* H) (n : ℕ) :
    mapAugQuot (ψ.comp φ) n = (mapAugQuot ψ n).comp (mapAugQuot φ n) := by
  apply AlgHom.ext; intro x
  rcases (augIdealPow G n).ringCon.mk'_surjective x with ⟨r, rfl⟩
  change mapAugQuot (ψ.comp φ) n ((augIdealPow G n).ringCon.mkₐ ℚ r) = _
  rw [mapAugQuot_mk, algMap_comp]
  change _ = mapAugQuot ψ n (mapAugQuot φ n ((augIdealPow G n).ringCon.mkₐ ℚ r))
  rw [mapAugQuot_mk, mapAugQuot_mk]
  rfl

/-- Canonical equivalence `(ℚ[G] ⊗ ℚ[G]) / tensorFilter G p q ≃ₐ[ℚ] AugQuot G p ⊗ AugQuot G q`. -/
private lemma tensorQuotToProd_ker (G : Type*) [Group G] (p q : ℕ) :
    ∀ a b, (tensorFilter G p q).ringCon a b →
      Algebra.TensorProduct.map
        ((augIdealPow G p).ringCon.mkₐ ℚ) ((augIdealPow G q).ringCon.mkₐ ℚ) a =
      Algebra.TensorProduct.map
        ((augIdealPow G p).ringCon.mkₐ ℚ) ((augIdealPow G q).ringCon.mkₐ ℚ) b := by
  intro a b hab
  have hsub : a - b ∈ tensorFilter G p q := by
    change (tensorFilter G p q).ringCon (a - b) 0
    simpa using (tensorFilter G p q).ringCon.sub hab ((tensorFilter G p q).ringCon.refl b)
  have hle : tensorFilter G p q ≤
      TwoSidedIdeal.ker
        (Algebra.TensorProduct.map
          ((augIdealPow G p).ringCon.mkₐ ℚ)
          ((augIdealPow G q).ringCon.mkₐ ℚ)).toRingHom := by
    unfold tensorFilter
    rw [TwoSidedIdeal.span_le]
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · change (augIdealPow G p).ringCon.mkₐ ℚ x ⊗ₜ[ℚ] (1 : AugQuot G q) = 0
      rw [(twoSidedIdeal_mk_eq_zero_iff _ _).mpr hx, TensorProduct.zero_tmul]
    · change (1 : AugQuot G p) ⊗ₜ[ℚ] (augIdealPow G q).ringCon.mkₐ ℚ y = 0
      rw [(twoSidedIdeal_mk_eq_zero_iff _ _).mpr hy, TensorProduct.tmul_zero]
  have hz : Algebra.TensorProduct.map
      ((augIdealPow G p).ringCon.mkₐ ℚ) ((augIdealPow G q).ringCon.mkₐ ℚ) (a - b) = 0 :=
    hle hsub
  rw [map_sub, sub_eq_zero] at hz
  exact hz

def tensorQuotToProd (G : Type*) [Group G] (p q : ℕ) :
    (tensorFilter G p q).ringCon.Quotient →ₐ[ℚ] AugQuot G p ⊗[ℚ] AugQuot G q :=
  ringConLiftAlgHom (tensorFilter G p q).ringCon
    (Algebra.TensorProduct.map
      ((augIdealPow G p).ringCon.mkₐ ℚ)
      ((augIdealPow G q).ringCon.mkₐ ℚ))
    (tensorQuotToProd_ker G p q)

private lemma tensorQuotToProd_mk (G : Type*) [Group G] (p q : ℕ)
    (a b : MonoidAlgebra ℚ G) :
    tensorQuotToProd G p q ((tensorFilter G p q).ringCon.mkₐ ℚ (a ⊗ₜ[ℚ] b)) =
      (augIdealPow G p).ringCon.mkₐ ℚ a ⊗ₜ[ℚ] (augIdealPow G q).ringCon.mkₐ ℚ b := rfl

private lemma tensorLeftDesc_ker (G : Type*) [Group G] (p q : ℕ) :
    ∀ a b, (augIdealPow G p).ringCon a b → tensorLeftHom G p q a = tensorLeftHom G p q b := by
  intro a b hab
  have hsub : a - b ∈ augIdealPow G p := by
    change (augIdealPow G p).ringCon (a - b) 0
    simpa using (augIdealPow G p).ringCon.sub hab ((augIdealPow G p).ringCon.refl b)
  have hz : tensorLeftHom G p q (a - b) = 0 :=
    (twoSidedIdeal_mk_eq_zero_iff (tensorFilter G p q) _).mpr
      (TwoSidedIdeal.subset_span (Or.inl ⟨a - b, hsub, rfl⟩))
  rw [map_sub, sub_eq_zero] at hz
  exact hz

private lemma tensorRightDesc_ker (G : Type*) [Group G] (p q : ℕ) :
    ∀ a b, (augIdealPow G q).ringCon a b → tensorRightHom G p q a = tensorRightHom G p q b := by
  intro a b hab
  have hsub : a - b ∈ augIdealPow G q := by
    change (augIdealPow G q).ringCon (a - b) 0
    simpa using (augIdealPow G q).ringCon.sub hab ((augIdealPow G q).ringCon.refl b)
  have hz : tensorRightHom G p q (a - b) = 0 :=
    (twoSidedIdeal_mk_eq_zero_iff (tensorFilter G p q) _).mpr
      (TwoSidedIdeal.subset_span (Or.inr ⟨a - b, hsub, rfl⟩))
  rw [map_sub, sub_eq_zero] at hz
  exact hz

private lemma tensorLeftRight_comm (G : Type*) [Group G] (p q : ℕ)
    (x : AugQuot G p) (y : AugQuot G q) :
    Commute
      (ringConLiftAlgHom (augIdealPow G p).ringCon (tensorLeftHom G p q)
        (tensorLeftDesc_ker G p q) x)
      (ringConLiftAlgHom (augIdealPow G q).ringCon (tensorRightHom G p q)
        (tensorRightDesc_ker G p q) y) := by
  rcases (augIdealPow G p).ringCon.mk'_surjective x with ⟨a, rfl⟩
  rcases (augIdealPow G q).ringCon.mk'_surjective y with ⟨b, rfl⟩
  change Commute (tensorLeftHom G p q a) (tensorRightHom G p q b)
  change (tensorFilter G p q).ringCon.mkₐ ℚ (a ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G)) *
      (tensorFilter G p q).ringCon.mkₐ ℚ ((1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] b) =
    (tensorFilter G p q).ringCon.mkₐ ℚ ((1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] b) *
      (tensorFilter G p q).ringCon.mkₐ ℚ (a ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G))
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, mul_one]

def tensorProdToQuot (G : Type*) [Group G] (p q : ℕ) :
    AugQuot G p ⊗[ℚ] AugQuot G q →ₐ[ℚ] (tensorFilter G p q).ringCon.Quotient :=
  Algebra.TensorProduct.lift
    (ringConLiftAlgHom (augIdealPow G p).ringCon (tensorLeftHom G p q) (tensorLeftDesc_ker G p q))
    (ringConLiftAlgHom (augIdealPow G q).ringCon (tensorRightHom G p q) (tensorRightDesc_ker G p q))
    (tensorLeftRight_comm G p q)

private lemma tensorProdToQuot_left_inv (G : Type*) [Group G] (p q : ℕ)
    (t : (tensorFilter G p q).ringCon.Quotient) :
    tensorProdToQuot G p q (tensorQuotToProd G p q t) = t := by
  rcases (tensorFilter G p q).ringCon.mk'_surjective t with ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero =>
    change tensorProdToQuot G p q (tensorQuotToProd G p q 0) = 0
    simp
  | tmul a b =>
    change tensorProdToQuot G p q (tensorQuotToProd G p q ((tensorFilter G p q).ringCon.mkₐ ℚ
      (a ⊗ₜ[ℚ] b))) = _
    rw [tensorQuotToProd, ringConLiftAlgHom_mk, Algebra.TensorProduct.map_tmul]
    simp only [tensorProdToQuot, Algebra.TensorProduct.lift_tmul, ringConLiftAlgHom_mk,
      tensorLeftHom, tensorRightHom, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add z₁ z₂ ih₁ ih₂ =>
    change tensorProdToQuot G p q (tensorQuotToProd G p q
      ((tensorFilter G p q).ringCon.mk' z₁ + (tensorFilter G p q).ringCon.mk' z₂)) = _
    rw [map_add, map_add, ih₁, ih₂, ← map_add]

private lemma tensorProdToQuot_right_inv (G : Type*) [Group G] (p q : ℕ)
    (t : AugQuot G p ⊗[ℚ] AugQuot G q) :
    tensorQuotToProd G p q (tensorProdToQuot G p q t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rcases (augIdealPow G p).ringCon.mk'_surjective x with ⟨a, rfl⟩
    rcases (augIdealPow G q).ringCon.mk'_surjective y with ⟨b, rfl⟩
    simp only [tensorProdToQuot, Algebra.TensorProduct.lift_tmul]
    change tensorQuotToProd G p q (tensorLeftHom G p q a * tensorRightHom G p q b) = _
    rw [map_mul]
    simp only [tensorQuotToProd, tensorLeftHom, tensorRightHom, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      ringConLiftAlgHom_mk, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]

/-- Algebra equivalence `(tensorFilter G p q).ringCon.Quotient ≃ₐ[ℚ] AugQuot G p ⊗ AugQuot G q`. -/
def tensorQuotEquiv (G : Type*) [Group G] (p q : ℕ) :
    (tensorFilter G p q).ringCon.Quotient ≃ₐ[ℚ] AugQuot G p ⊗[ℚ] AugQuot G q :=
  AlgEquiv.ofAlgHom (tensorQuotToProd G p q) (tensorProdToQuot G p q)
    (AlgHom.ext (tensorProdToQuot_right_inv G p q))
    (AlgHom.ext (tensorProdToQuot_left_inv G p q))

private lemma mapTensorFilter_ker {G H : Type*} [Group G] [Group H] (φ : G →* H) (p q : ℕ) :
    ∀ a b, (tensorFilter G p q).ringCon a b →
      (((tensorFilter H p q).ringCon.mkₐ ℚ).comp
        (Algebra.TensorProduct.map (algMap φ) (algMap φ))) a =
      (((tensorFilter H p q).ringCon.mkₐ ℚ).comp
        (Algebra.TensorProduct.map (algMap φ) (algMap φ))) b := by
  intro a b hab
  have hsub : a - b ∈ tensorFilter G p q := by
    change (tensorFilter G p q).ringCon (a - b) 0
    simpa using (tensorFilter G p q).ringCon.sub hab ((tensorFilter G p q).ringCon.refl b)
  have hle : tensorFilter G p q ≤
      TwoSidedIdeal.ker
        (((tensorFilter H p q).ringCon.mkₐ ℚ).comp
          (Algebra.TensorProduct.map (algMap φ) (algMap φ))).toRingHom := by
    unfold tensorFilter
    rw [TwoSidedIdeal.span_le]
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · show (tensorFilter H p q).ringCon.mkₐ ℚ
        (Algebra.TensorProduct.map (algMap φ) (algMap φ) (x ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G))) = 0
      rw [Algebra.TensorProduct.map_tmul, map_one, twoSidedIdeal_mk_eq_zero_iff]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨algMap φ x, algMap_mem_augIdealPow φ p hx, rfl⟩)
    · show (tensorFilter H p q).ringCon.mkₐ ℚ
        (Algebra.TensorProduct.map (algMap φ) (algMap φ) ((1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] y)) = 0
      rw [Algebra.TensorProduct.map_tmul, map_one, twoSidedIdeal_mk_eq_zero_iff]
      exact TwoSidedIdeal.subset_span (Or.inr ⟨algMap φ y, algMap_mem_augIdealPow φ q hy, rfl⟩)
  have hz : (((tensorFilter H p q).ringCon.mkₐ ℚ).comp
      (Algebra.TensorProduct.map (algMap φ) (algMap φ))) (a - b) = 0 := hle hsub
  rw [map_sub, sub_eq_zero] at hz
  exact hz

def mapTensorFilter {G H : Type*} [Group G] [Group H] (φ : G →* H) (p q : ℕ) :
    (tensorFilter G p q).ringCon.Quotient →ₐ[ℚ] (tensorFilter H p q).ringCon.Quotient :=
  ringConLiftAlgHom (tensorFilter G p q).ringCon
    (((tensorFilter H p q).ringCon.mkₐ ℚ).comp (Algebra.TensorProduct.map (algMap φ) (algMap φ)))
    (mapTensorFilter_ker φ p q)

private lemma mapTensorFilter_coprod {G H : Type*} [Group G] [Group H] (φ : G →* H) (p q : ℕ)
    (r : MonoidAlgebra ℚ G) :
    mapTensorFilter φ p q (tensorCoprodHom G p q r) = tensorCoprodHom H p q (algMap φ r) := by
  have h : (Algebra.TensorProduct.map (algMap φ) (algMap φ)).comp (coprodHom G) =
      (coprodHom H).comp (algMap φ) := by
    apply monoidAlgebra_algHom_ext
    intro g
    simp [coprodHom, algMap_single]
  change (mapTensorFilter φ p q) ((tensorFilter G p q).ringCon.mkₐ ℚ (coprodHom G r)) = _
  rw [mapTensorFilter, ringConLiftAlgHom_mk]
  change (tensorFilter H p q).ringCon.mkₐ ℚ
    (((Algebra.TensorProduct.map (algMap φ) (algMap φ)).comp (coprodHom G)) r) = _
  rw [h]; rfl

private lemma mapTensorFilter_left {G H : Type*} [Group G] [Group H] (φ : G →* H) (p q : ℕ)
    (r : MonoidAlgebra ℚ G) :
    mapTensorFilter φ p q (tensorLeftHom G p q r) = tensorLeftHom H p q (algMap φ r) := by
  change mapTensorFilter φ p q ((tensorFilter G p q).ringCon.mkₐ ℚ (r ⊗ₜ[ℚ] 1)) = _
  rw [mapTensorFilter, ringConLiftAlgHom_mk]
  simp [tensorLeftHom]

private lemma mapTensorFilter_right {G H : Type*} [Group G] [Group H] (φ : G →* H) (p q : ℕ)
    (r : MonoidAlgebra ℚ G) :
    mapTensorFilter φ p q (tensorRightHom G p q r) = tensorRightHom H p q (algMap φ r) := by
  change mapTensorFilter φ p q ((tensorFilter G p q).ringCon.mkₐ ℚ (1 ⊗ₜ[ℚ] r)) = _
  rw [mapTensorFilter, ringConLiftAlgHom_mk]
  simp [tensorRightHom]

private lemma mapCompleted_mem {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (x : CompletedGroupAlgebra G) :
    (fun n => mapAugQuot φ n (x.1 n)) ∈ CompletedGroupAlgebra H := by
  intro n
  rcases x.2 n with ⟨r, hr1, hr2⟩
  refine ⟨algMap φ r, ?_, ?_⟩
  · rw [← mapAugQuot_mk, hr1]
  · rw [← mapAugQuot_mk, hr2]

/-- Functorial `ℚ`-algebra hom `CompletedGroupAlgebra G →ₐ[ℚ] CompletedGroupAlgebra H`. -/
def mapCompleted {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    CompletedGroupAlgebra G →ₐ[ℚ] CompletedGroupAlgebra H where
  toFun x := ⟨fun n => mapAugQuot φ n (x.1 n), mapCompleted_mem φ x⟩
  map_one' := Subtype.ext (funext fun n => map_one (mapAugQuot φ n))
  map_mul' x y := Subtype.ext (funext fun n => map_mul (mapAugQuot φ n) (x.1 n) (y.1 n))
  map_zero' := Subtype.ext (funext fun n => map_zero (mapAugQuot φ n))
  map_add' x y := Subtype.ext (funext fun n => map_add (mapAugQuot φ n) (x.1 n) (y.1 n))
  commutes' c := Subtype.ext (funext fun n => (mapAugQuot φ n).commutes c)

private lemma mapMalcev_mem {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (x : MalcevLie G) : mapCompleted φ x.1 ∈ MalcevLie H := by
  intro p q
  rcases x.2 p q with ⟨r, hr1, hr2⟩
  refine ⟨algMap φ r, ?_, ?_⟩
  · change (augIdealPow H (p + q)).ringCon.mkₐ ℚ (algMap φ r) = mapAugQuot φ (p + q) (x.1.1 (p + q))
    rw [← mapAugQuot_mk, hr1]
  · rw [← mapTensorFilter_coprod, hr2, map_add, mapTensorFilter_left, mapTensorFilter_right]

private lemma mapMalcev_map_lie {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {x y : MalcevLie G} :
    mapCompleted φ ⁅x.1, y.1⁆ = ⁅mapCompleted φ x.1, mapCompleted φ y.1⁆ := by
  change mapCompleted φ (x.1 * y.1 - y.1 * x.1) =
    mapCompleted φ x.1 * mapCompleted φ y.1 - mapCompleted φ y.1 * mapCompleted φ x.1
  rw [map_sub, map_mul, map_mul]

/-- Functorial Lie algebra hom `MalcevLie G →ₗ⁅ℚ⁆ MalcevLie H` induced by `φ : G →* H`. -/
def mapMalcev {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    MalcevLie G →ₗ⁅ℚ⁆ MalcevLie H where
  toFun x := ⟨mapCompleted φ x.1, mapMalcev_mem φ x⟩
  map_add' x y := Subtype.ext (map_add (mapCompleted φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (mapCompleted φ) c x.1)
  map_lie' := Subtype.ext (mapMalcev_map_lie φ)

private lemma mapMalcev_id (G : Type*) [Group G] (x : MalcevLie G) :
    mapMalcev (MonoidHom.id G) x = x := by
  apply Subtype.ext; apply Subtype.ext; funext n
  change mapAugQuot (MonoidHom.id G) n (x.1.1 n) = x.1.1 n
  rw [mapAugQuot_id]; rfl

private lemma mapMalcev_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (ψ : H →* K) (φ : G →* H) (x : MalcevLie G) :
    mapMalcev (ψ.comp φ) x = mapMalcev ψ (mapMalcev φ x) := by
  apply Subtype.ext; apply Subtype.ext; funext n
  change mapAugQuot (ψ.comp φ) n (x.1.1 n) = mapAugQuot ψ n (mapAugQuot φ n (x.1.1 n))
  rw [mapAugQuot_comp]; rfl

private lemma completed_compat_le {G : Type*} [Group G] (x : CompletedGroupAlgebra G)
    {m n : ℕ} (h : m ≤ n) (r : MonoidAlgebra ℚ G)
    (hr : (augIdealPow G n).ringCon.mkₐ ℚ r = x.1 n) :
    (augIdealPow G m).ringCon.mkₐ ℚ r = x.1 m := by
  induction h with
  | refl => exact hr
  | @step k hk ih =>
    rcases x.2 k with ⟨s, hs1, hs2⟩
    have hdiff : r - s ∈ augIdealPow G (k + 1) := by
      rw [← twoSidedIdeal_mk_eq_zero_iff, map_sub, hr, hs1, sub_self]
    have hdiff_k : r - s ∈ augIdealPow G k := augIdealPow_succ_le G k hdiff
    have hrk : (augIdealPow G k).ringCon.mkₐ ℚ r = x.1 k := by
      rw [← hs2, ← sub_eq_zero, ← map_sub]
      exact (twoSidedIdeal_mk_eq_zero_iff _ _).mpr hdiff_k
    exact ih hrk

/-- Augmentation descent `AugQuot G n →ₐ[ℚ] ℚ` for `n ≥ 1`. -/
private lemma augQuotEps_ker (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) :
    ∀ a b, (augIdealPow G n).ringCon a b → augHom G a = augHom G b :=
  twoSidedIdeal_ringCon_eq_of_zero fun x hx => by
    have h1 : x ∈ augIdealPow G 1 := augIdealPow_anti hn hx
    rw [augIdealPow_one_eq G] at h1
    exact h1

def augQuotEps (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) : AugQuot G n →ₐ[ℚ] ℚ :=
  ringConLiftAlgHom (augIdealPow G n).ringCon (augHom G) (augQuotEps_ker G hn)

private lemma augQuotEps_mk (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) (r : MonoidAlgebra ℚ G) :
    augQuotEps G hn ((augIdealPow G n).ringCon.mkₐ ℚ r) = augHom G r := rfl

private lemma malcev_aug_zero {G : Type*} [Group G] (x : MalcevLie G) : x.1.1 1 = 0 := by
  rcases x.2 1 1 with ⟨r, hr1, hr2⟩
  have h1 : (augIdealPow G 1).ringCon.mkₐ ℚ r = x.1.1 1 :=
    completed_compat_le x.1 (by omega : 1 ≤ 1 + 1) r hr1
  have heps : augHom G r = 0 := by
    let e1 : AugQuot G 1 →ₐ[ℚ] ℚ := augQuotEps G le_rfl
    let eT : AugQuot G 1 ⊗[ℚ] AugQuot G 1 →ₐ[ℚ] ℚ :=
      Algebra.TensorProduct.lift e1 e1 fun _ _ => Commute.all _ _
    have h := congrArg (eT ∘ tensorQuotToProd G 1 1) hr2
    have hC : eT (tensorQuotToProd G 1 1 (tensorCoprodHom G 1 1 r)) = augHom G r := by
      have hmap : (eT.comp (tensorQuotToProd G 1 1)).comp (tensorCoprodHom G 1 1) = augHom G := by
        apply monoidAlgebra_algHom_ext
        intro g
        have hc1 : coprodHom G (MonoidAlgebra.single g (1 : ℚ)) =
            MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
          simp [coprodHom]
        change eT (tensorQuotToProd G 1 1 ((tensorFilter G 1 1).ringCon.mkₐ ℚ
          (coprodHom G (MonoidAlgebra.single g (1 : ℚ))))) = augHom G (MonoidAlgebra.single g 1)
        rw [hc1, tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul]
        dsimp only [e1]
        rw [augQuotEps_mk]
        simp [augHom]
      exact AlgHom.congr_fun hmap r
    have hL : eT (tensorQuotToProd G 1 1 (tensorLeftHom G 1 1 r)) = augHom G r := by
      change eT (tensorQuotToProd G 1 1 ((tensorFilter G 1 1).ringCon.mkₐ ℚ
        (r ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G)))) = augHom G r
      rw [tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul]
      dsimp only [e1]
      rw [augQuotEps_mk, map_one, map_one, mul_one]
    have hR : eT (tensorQuotToProd G 1 1 (tensorRightHom G 1 1 r)) = augHom G r := by
      change eT (tensorQuotToProd G 1 1 ((tensorFilter G 1 1).ringCon.mkₐ ℚ
        ((1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] r))) = augHom G r
      rw [tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul]
      dsimp only [e1]
      rw [map_one, map_one, augQuotEps_mk, one_mul]
    change eT (tensorQuotToProd G 1 1 (tensorCoprodHom G 1 1 r)) =
      eT (tensorQuotToProd G 1 1 (tensorLeftHom G 1 1 r + tensorRightHom G 1 1 r)) at h
    rw [map_add, map_add, hC, hL, hR] at h
    linarith
  rw [← h1, twoSidedIdeal_mk_eq_zero_iff, augIdealPow_one_eq]
  exact heps

private lemma mapMalcev_one_apply {G H : Type*} [Group G] [Group H] (x : MalcevLie G) (n : ℕ) :
    (mapMalcev (1 : G →* H) x).1.1 n = 0 := by
  rcases (augIdealPow G (max n 1)).ringCon.mk'_surjective (x.1.1 (max n 1)) with ⟨r, hr⟩
  have hrn : (augIdealPow G n).ringCon.mkₐ ℚ r = x.1.1 n :=
    completed_compat_le x.1 (le_max_left n 1) r hr
  have hr1 : (augIdealPow G 1).ringCon.mkₐ ℚ r = x.1.1 1 :=
    completed_compat_le x.1 (le_max_right n 1) r hr
  have haug : augHom G r = 0 := by
    rw [malcev_aug_zero x, twoSidedIdeal_mk_eq_zero_iff, augIdealPow_one_eq] at hr1
    exact hr1
  have halg1 : algMap (1 : G →* H) r = algebraMap ℚ (MonoidAlgebra ℚ H) (augHom G r) := by
    have h : algMap (1 : G →* H) = (Algebra.ofId ℚ (MonoidAlgebra ℚ H)).comp (augHom G) := by
      apply monoidAlgebra_algHom_ext
      intro g
      simp [algMap_single, augHom]
    exact AlgHom.congr_fun h r
  change mapAugQuot (1 : G →* H) n (x.1.1 n) = 0
  rw [← hrn, mapAugQuot_mk, halg1, haug, map_zero, map_zero]

/-! #### D1: Filtered Lie isomorphism `MalcevLie G0 ≃ₗ⁅ℚ⁆ MalcevLie P2` -/

private lemma gbd_mem : ((FreeGroup.of 1 : F2), (FreeGroup.of 1 : F2)) ∈ G0Sub := by
  rw [mem_G0Sub_iff]

def g_bd : G0 := ⟨(FreeGroup.of 1, FreeGroup.of 1), gbd_mem⟩

private lemma augQuot_ker_nilp (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n)
    {x : AugQuot G n} (hx : augQuotEps G hn x = 0) : x ^ n = 0 := by
  rcases (augIdealPow G n).ringCon.mk'_surjective x with ⟨r, rfl⟩
  change augQuotEps G hn ((augIdealPow G n).ringCon.mkₐ ℚ r) = 0 at hx
  rw [augQuotEps_mk] at hx
  change ((augIdealPow G n).ringCon.mkₐ ℚ r) ^ n = 0
  rw [← map_pow, twoSidedIdeal_mk_eq_zero_iff]
  exact augIdeal_pow_mem hx n

private lemma augQuot_single_sub_one_pow (G : Type*) [Group G] (n : ℕ) (g : G) :
    ((augIdealPow G n).ringCon.mkₐ ℚ (MonoidAlgebra.single g (1 : ℚ)) - 1) ^ n = 0 := by
  rw [← map_one ((augIdealPow G n).ringCon.mkₐ ℚ), ← map_sub, ← map_pow,
    twoSidedIdeal_mk_eq_zero_iff]
  exact augIdeal_pow_mem (single_sub_one_mem_augIdeal g) n

private lemma sqrt_sub_one_nilp (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n) (g : G) :
    (Polynomial.aeval
      ((augIdealPow G n).ringCon.mkₐ ℚ (MonoidAlgebra.single g (1 : ℚ)) - 1)
      (sqrtPoly n) - 1) ^ n = 0 := by
  apply augQuot_ker_nilp G hn
  rw [map_sub, map_one, ← Polynomial.aeval_algHom_apply]
  have h0 : augQuotEps G hn
      ((augIdealPow G n).ringCon.mkₐ ℚ (MonoidAlgebra.single g (1 : ℚ)) - 1) = 0 := by
    rw [map_sub, map_one, augQuotEps_mk]; simp [augHom]
  rw [h0]
  change Polynomial.eval 0 (sqrtPoly n) - 1 = 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, sqrtPoly_coeff, if_pos (by omega)]
  simp [sqrtCoeff]

/-- Group hom `F2 →* (AugQuot G0 n)ˣ` sending `0 ↦ [g_a]` and `1 ↦ √[g_b2]`. -/
def rhoLeftGroup (n : ℕ) (hn : 1 ≤ n) : F2 →* (AugQuot G0 n)ˣ :=
  FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then
      mkNilpUnit
        ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_a (1 : ℚ)) - 1)
        (augQuot_single_sub_one_pow G0 n g_a)
    else
      mkNilpUnit
        (Polynomial.aeval
          ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 (1 : ℚ)) - 1)
          (sqrtPoly n) - 1)
        (sqrt_sub_one_nilp G0 hn g_b2)

/-- Group hom `F2 →* (AugQuot G0 n)ˣ` sending `0 ↦ [g_c]` and `1 ↦ √[g_d2]`. -/
def rhoRightGroup (n : ℕ) (hn : 1 ≤ n) : F2 →* (AugQuot G0 n)ˣ :=
  FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then
      mkNilpUnit
        ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_c (1 : ℚ)) - 1)
        (augQuot_single_sub_one_pow G0 n g_c)
    else
      mkNilpUnit
        (Polynomial.aeval
          ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 (1 : ℚ)) - 1)
          (sqrtPoly n) - 1)
        (sqrt_sub_one_nilp G0 hn g_d2)

private lemma rhoLeftGroup_of0 (n : ℕ) (hn : 1 ≤ n) :
    (rhoLeftGroup n hn (FreeGroup.of 0)).val =
      (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_a (1 : ℚ)) := by
  simp [rhoLeftGroup, mkNilpUnit]

private lemma rhoLeftGroup_of1 (n : ℕ) (hn : 1 ≤ n) :
    (rhoLeftGroup n hn (FreeGroup.of 1)).val =
      Polynomial.aeval
        ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 (1 : ℚ)) - 1)
        (sqrtPoly n) := by
  simp [rhoLeftGroup, mkNilpUnit]

private lemma rhoRightGroup_of0 (n : ℕ) (hn : 1 ≤ n) :
    (rhoRightGroup n hn (FreeGroup.of 0)).val =
      (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_c (1 : ℚ)) := by
  simp [rhoRightGroup, mkNilpUnit]

private lemma rhoRightGroup_of1 (n : ℕ) (hn : 1 ≤ n) :
    (rhoRightGroup n hn (FreeGroup.of 1)).val =
      Polynomial.aeval
        ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 (1 : ℚ)) - 1)
        (sqrtPoly n) := by
  simp [rhoRightGroup, mkNilpUnit]

private lemma comm_aeval {A : Type*} [Ring A] [Algebra ℚ A] {x y : A}
    (h : Commute x y) (P : Polynomial ℚ) : Commute (Polynomial.aeval x P) y := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact ihp.add_left ihq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_left k).smul_left c

private lemma rhoLeft_comm_rhoRight (n : ℕ) (hn : 1 ≤ n) (u v : F2) :
    Commute (rhoLeftGroup n hn u) (rhoRightGroup n hn v) := by
  have hgen : ∀ i j : Fin 2,
      Commute (rhoLeftGroup n hn (FreeGroup.of i)) (rhoRightGroup n hn (FreeGroup.of j)) := by
    intro i j
    apply Units.ext
    have hcomm_g : ∀ (x y : G0), x * y = y * x →
        Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single x (1 : ℚ)) - 1)
                ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single y (1 : ℚ)) - 1) := by
      intro x y hxy
      have hm : Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single x (1 : ℚ)))
                        ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single y (1 : ℚ))) := by
        change _ * _ = _ * _
        rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          hxy]
      exact (hm.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
    have hac : g_a * g_c = g_c * g_a := by apply Subtype.ext; ext <;> simp [g_a, g_c]
    have had : g_a * g_d2 = g_d2 * g_a := by apply Subtype.ext; ext <;> simp [g_a, g_d2]
    have hbc : g_b2 * g_c = g_c * g_b2 := by apply Subtype.ext; ext <;> simp [g_b2, g_c]
    have hbd : g_b2 * g_d2 = g_d2 * g_b2 := by apply Subtype.ext; ext <;> simp [g_b2, g_d2]
    fin_cases i <;> fin_cases j <;> dsimp only
    · change Commute (rhoLeftGroup n hn (FreeGroup.of 0)).val
        (rhoRightGroup n hn (FreeGroup.of 0)).val
      rw [rhoLeftGroup_of0, rhoRightGroup_of0]
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, hac]
    · change Commute (rhoLeftGroup n hn (FreeGroup.of 0)).val
        (rhoRightGroup n hn (FreeGroup.of 1)).val
      rw [rhoLeftGroup_of0, rhoRightGroup_of1]
      have h1 : Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_a 1))
          ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 1) - 1) := by
        have hm : Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_a 1))
            ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 1)) := by
          change _ * _ = _ * _
          rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, had]
        exact hm.sub_right (Commute.one_right _)
      exact (comm_aeval h1.symm (sqrtPoly n)).symm
    · change Commute (rhoLeftGroup n hn (FreeGroup.of 1)).val
        (rhoRightGroup n hn (FreeGroup.of 0)).val
      rw [rhoLeftGroup_of1, rhoRightGroup_of0]
      have h1 : Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 1) - 1)
          ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_c 1)) := by
        have hm : Commute ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 1))
            ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_c 1)) := by
          change _ * _ = _ * _
          rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, hbc]
        exact hm.sub_left (Commute.one_left _)
      exact comm_aeval h1 (sqrtPoly n)
    · change Commute (rhoLeftGroup n hn (FreeGroup.of 1)).val
        (rhoRightGroup n hn (FreeGroup.of 1)).val
      rw [rhoLeftGroup_of1, rhoRightGroup_of1]
      exact comm_aeval (comm_aeval (hcomm_g g_b2 g_d2 hbd).symm (sqrtPoly n)).symm (sqrtPoly n)
  refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
  · rw [map_one]; exact Commute.one_left _
  · intro i
    refine FreeGroup.induction_on v ?_ ?_ ?_ ?_
    · rw [map_one]; exact Commute.one_right _
    · intro j; exact hgen i j
    · intro j ih; rw [map_inv]; exact ih.inv_right
    · intro y₁ y₂ ih₁ ih₂; rw [map_mul]; exact ih₁.mul_right ih₂
  · intro i ih; rw [map_inv]; exact ih.inv_left
  · intro x₁ x₂ ih₁ ih₂; rw [map_mul]; exact ih₁.mul_left ih₂

/-- Group hom `P2 →* (AugQuot G0 n)ˣ` combining `rhoLeftGroup` and `rhoRightGroup`. -/
def rhoGroup (n : ℕ) (hn : 1 ≤ n) : P2 →* (AugQuot G0 n)ˣ where
  toFun p := rhoLeftGroup n hn p.1 * rhoRightGroup n hn p.2
  map_one' := Eq.trans (congrArg₂ (· * ·) (map_one _) (map_one _)) (mul_one 1)
  map_mul' p q :=
    Eq.trans
      (congrArg₂ (· * ·) (map_mul (rhoLeftGroup n hn) p.1 q.1)
        (map_mul (rhoRightGroup n hn) p.2 q.2))
      (Eq.trans (mul_assoc _ _ _)
        (Eq.trans
          (congrArg (_ * ·)
            (Eq.trans (mul_assoc _ _ _).symm
              (Eq.trans
                (congrArg (· * _) (rhoLeft_comm_rhoRight n hn q.1 p.2).eq)
                (mul_assoc _ _ _))))
          (mul_assoc _ _ _).symm))

/-- Raw algebra hom `ℚ[P2] →ₐ[ℚ] AugQuot G0 n` sending `(b, 1) ↦ √[g_b2]`, `(1, d) ↦ √[g_d2]`. -/
def rhoRaw (n : ℕ) (hn : 1 ≤ n) : MonoidAlgebra ℚ P2 →ₐ[ℚ] AugQuot G0 n :=
  MonoidAlgebra.lift ℚ (AugQuot G0 n) P2 ((Units.coeHom (AugQuot G0 n)).comp (rhoGroup n hn))

private lemma rhoRaw_single (n : ℕ) (hn : 1 ≤ n) (u v : F2) :
    rhoRaw n hn (MonoidAlgebra.single (u, v) (1 : ℚ)) =
      (rhoLeftGroup n hn u).val * (rhoRightGroup n hn v).val := by
  simp [rhoRaw, rhoGroup]

private lemma augQuotEps_rhoRaw (n : ℕ) (hn : 1 ≤ n) (r : MonoidAlgebra ℚ P2) :
    augQuotEps G0 hn (rhoRaw n hn r) = augHom P2 r := by
  have h : (augQuotEps G0 hn).comp (rhoRaw n hn) = augHom P2 := by
    apply monoidAlgebra_algHom_ext
    intro p
    simp only [AlgHom.comp_apply, rhoRaw, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
      Units.coeHom_apply, one_smul, augHom]
    change augQuotEps G0 hn ((rhoGroup n hn p : (AugQuot G0 n)ˣ).val) = 1
    have hL : ∀ u : F2, augQuotEps G0 hn (rhoLeftGroup n hn u).val = 1 := by
      intro u
      refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
      · simp
      · intro i
        fin_cases i <;> dsimp only
        · change augQuotEps G0 hn (rhoLeftGroup n hn (FreeGroup.of 0)).val = 1
          rw [rhoLeftGroup_of0, augQuotEps_mk]; simp [augHom]
        · change augQuotEps G0 hn (rhoLeftGroup n hn (FreeGroup.of 1)).val = 1
          rw [rhoLeftGroup_of1]
          have hsub := sqrt_sub_one_nilp G0 hn g_b2
          have h0 : augQuotEps G0 hn
              (Polynomial.aeval
                ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 (1 : ℚ)) - 1)
                (sqrtPoly n) - 1) = 0 := by
            have := congrArg (augQuotEps G0 hn) hsub
            rw [map_pow, map_zero] at this
            by_contra hne
            exact pow_ne_zero n hne this
          rw [map_sub, map_one, sub_eq_zero] at h0
          exact h0
      · intro i ih
        have hmul := congrArg (augQuotEps G0 hn) (rhoLeftGroup n hn (FreeGroup.of i)).mul_inv
        rw [map_mul, map_one, ih, one_mul] at hmul
        simpa [map_inv] using hmul
      · intro x y ihx ihy
        rw [map_mul]; change augQuotEps G0 hn (_ * _) = 1
        rw [map_mul, ihx, ihy, mul_one]
    have hR : ∀ v : F2, augQuotEps G0 hn (rhoRightGroup n hn v).val = 1 := by
      intro v
      refine FreeGroup.induction_on v ?_ ?_ ?_ ?_
      · simp
      · intro i
        fin_cases i <;> dsimp only
        · change augQuotEps G0 hn (rhoRightGroup n hn (FreeGroup.of 0)).val = 1
          rw [rhoRightGroup_of0, augQuotEps_mk]; simp [augHom]
        · change augQuotEps G0 hn (rhoRightGroup n hn (FreeGroup.of 1)).val = 1
          rw [rhoRightGroup_of1]
          have hsub := sqrt_sub_one_nilp G0 hn g_d2
          have h0 : augQuotEps G0 hn
              (Polynomial.aeval
                ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 (1 : ℚ)) - 1)
                (sqrtPoly n) - 1) = 0 := by
            have := congrArg (augQuotEps G0 hn) hsub
            rw [map_pow, map_zero] at this
            by_contra hne
            exact pow_ne_zero n hne this
          rw [map_sub, map_one, sub_eq_zero] at h0
          exact h0
      · intro i ih
        have hmul := congrArg (augQuotEps G0 hn) (rhoRightGroup n hn (FreeGroup.of i)).mul_inv
        rw [map_mul, map_one, ih, one_mul] at hmul
        simpa [map_inv] using hmul
      · intro x y ihx ihy
        rw [map_mul]; change augQuotEps G0 hn (_ * _) = 1
        rw [map_mul, ihx, ihy, mul_one]
    change augQuotEps G0 hn ((rhoLeftGroup n hn p.1).val * (rhoRightGroup n hn p.2).val) = 1
    rw [map_mul, hL p.1, hR p.2, mul_one]
  exact AlgHom.congr_fun h r

private lemma rhoRaw_vanishes_on_augIdealPow (n : ℕ) (hn : 1 ≤ n) :
    ∀ (k : ℕ) {r : MonoidAlgebra ℚ P2}, r ∈ augIdealPow P2 k →
      ∃ s ∈ augIdealPow G0 k, (augIdealPow G0 n).ringCon.mkₐ ℚ s = rhoRaw n hn r := by
  intro k
  induction k with
  | zero =>
    intro r _
    rcases (augIdealPow G0 n).ringCon.mk'_surjective (rhoRaw n hn r) with ⟨s, hs⟩
    exact ⟨s, trivial, hs⟩
  | succ k ih =>
    intro r hr
    let J : TwoSidedIdeal (MonoidAlgebra ℚ P2) :=
      TwoSidedIdeal.mk'
        { x | ∃ s ∈ augIdealPow G0 (k + 1), (augIdealPow G0 n).ringCon.mkₐ ℚ s = rhoRaw n hn x }
        ⟨0, (augIdealPow G0 _).zero_mem, by simp⟩
        (fun ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ =>
          ⟨s₁ + s₂, (augIdealPow G0 _).add_mem hs₁ hs₂, by rw [map_add, map_add, h₁, h₂]⟩)
        (fun ⟨s, hs, h⟩ =>
          ⟨-s, (augIdealPow G0 _).neg_mem hs, by rw [map_neg, map_neg, h]⟩)
        (fun {a _} ⟨s, hs, h⟩ => by
          rcases (augIdealPow G0 n).ringCon.mk'_surjective (rhoRaw n hn a) with ⟨t, ht⟩
          exact ⟨t * s, (augIdealPow G0 _).mul_mem_left t s hs,
            by rw [map_mul, map_mul, h]; exact congrArg (· * _) ht⟩)
        (fun {_ a} ⟨s, hs, h⟩ => by
          rcases (augIdealPow G0 n).ringCon.mk'_surjective (rhoRaw n hn a) with ⟨t, ht⟩
          exact ⟨s * t, (augIdealPow G0 _).mul_mem_right s t hs,
            by rw [map_mul, map_mul, h]; exact congrArg (_ * ·) ht⟩)
    have hle : augIdealPow P2 (k + 1) ≤ J := by
      simp only [augIdealPow]
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases (augIdealPow G0 n).ringCon.mk'_surjective (rhoRaw n hn a) with ⟨sa, hsa⟩
      have hsa_aug : sa ∈ augIdeal G0 := by
        change augHom G0 sa = 0
        rw [← augQuotEps_mk G0 hn]
        change augQuotEps G0 hn ((augIdealPow G0 n).ringCon.mk' sa) = 0
        rw [hsa, augQuotEps_rhoRaw]
        exact ha
      rcases ih hb with ⟨sb, hsb, hsb_eq⟩
      refine ⟨sa * sb, TwoSidedIdeal.subset_span ⟨sa, hsa_aug, sb, hsb, rfl⟩, ?_⟩
      dsimp only
      rw [sub_zero, map_mul, map_mul, hsb_eq]
      exact congrArg (· * _) hsa
    have h := hle hr
    change ∃ s ∈ augIdealPow G0 (k + 1), (augIdealPow G0 n).ringCon.mkₐ ℚ s = rhoRaw n hn (r - 0)
      at h
    rwa [sub_zero] at h

private lemma rhoQ_ker (n : ℕ) (hn : 1 ≤ n) :
    ∀ a b, (augIdealPow P2 n).ringCon a b → rhoRaw n hn a = rhoRaw n hn b :=
  twoSidedIdeal_ringCon_eq_of_zero fun x hx => by
    rcases rhoRaw_vanishes_on_augIdealPow n hn n hx with ⟨s, hs, hseq⟩
    rw [← hseq, twoSidedIdeal_mk_eq_zero_iff]
    exact hs

/-- Inverse algebra hom `rhoQ n : AugQuot P2 n →ₐ[ℚ] AugQuot G0 n` for `n ≥ 1`. -/
def rhoQ (n : ℕ) (hn : 1 ≤ n) : AugQuot P2 n →ₐ[ℚ] AugQuot G0 n :=
  ringConLiftAlgHom (augIdealPow P2 n).ringCon (rhoRaw n hn) (rhoQ_ker n hn)

private lemma mapAugQuot_G0_bijective (n : ℕ) :
    Function.Bijective (mapAugQuot G0Sub.subtype n) := by
  by_cases hn : n = 0
  · subst hn
    have hsub : ∀ (G : Type) [Group G] (x y : AugQuot G 0), x = y := by
      intro G _ x y
      rcases (augIdealPow G 0).ringCon.mk'_surjective x with ⟨r, rfl⟩
      rcases (augIdealPow G 0).ringCon.mk'_surjective y with ⟨s, rfl⟩
      rw [← sub_eq_zero, ← map_sub]
      exact (twoSidedIdeal_mk_eq_zero_iff (augIdealPow G 0) _).mpr trivial
    exact ⟨fun x y _ => hsub G0 x y, fun y => ⟨0, hsub P2 _ y⟩⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hR : ∀ y : AugQuot P2 n, mapAugQuot G0Sub.subtype n (rhoQ n hn1 y) = y := by
      intro y
      have hhom : (mapAugQuot G0Sub.subtype n).comp (rhoQ n hn1) = AlgHom.id ℚ (AugQuot P2 n) := by
        apply AlgHom.ext; intro y
        rcases (augIdealPow P2 n).ringCon.mk'_surjective y with ⟨r, rfl⟩
        change ((mapAugQuot G0Sub.subtype n).comp (rhoRaw n hn1)) r =
          (augIdealPow P2 n).ringCon.mkₐ ℚ r
        have hraw : (mapAugQuot G0Sub.subtype n).comp (rhoRaw n hn1) =
            (augIdealPow P2 n).ringCon.mkₐ ℚ := by
          apply monoidAlgebra_algHom_ext
          intro p
          suffices hsuff : ∀ (u v : F2),
              mapAugQuot G0Sub.subtype n (rhoRaw n hn1 (MonoidAlgebra.single (u, v) (1 : ℚ))) =
              (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (u, v) (1 : ℚ)) by
            exact hsuff p.1 p.2
          have hpair : ∀ (u v : F2),
              MonoidAlgebra.single (u, v) (1 : ℚ) =
              MonoidAlgebra.single (u, (1 : F2)) (1 : ℚ) *
              MonoidAlgebra.single ((1 : F2), v) (1 : ℚ) := by
            intro u v; rw [MonoidAlgebra.single_mul_single]; simp
          have hleft : ∀ u : F2,
              mapAugQuot G0Sub.subtype n (rhoRaw n hn1 (MonoidAlgebra.single (u, (1 : F2)) 1)) =
              (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (u, (1 : F2)) 1) := by
            let f1 : F2 →* (AugQuot P2 n)ˣ :=
              (Units.map (mapAugQuot G0Sub.subtype n).toMonoidHom).comp (rhoLeftGroup n hn1)
            let f2 : F2 →* (AugQuot P2 n)ˣ :=
              { toFun := fun u =>
                  mkNilpUnit
                    ((augIdealPow P2 n).ringCon.mkₐ ℚ
                      (MonoidAlgebra.single (u, (1 : F2)) (1 : ℚ)) - 1)
                    (augQuot_single_sub_one_pow P2 n (u, 1))
                map_one' := by
                  apply Units.ext
                  simp only [Units.val_one, mkNilpUnit, add_sub_cancel]
                  change (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (1 : P2) 1) = 1
                  rw [← MonoidAlgebra.one_def, map_one]
                map_mul' := fun u₁ u₂ => by
                  apply Units.ext
                  simp only [Units.val_mul, mkNilpUnit, add_sub_cancel, ← map_mul,
                    MonoidAlgebra.single_mul_single]
                  simp }
            have hfeq : f1 = f2 := by
              apply FreeGroup.ext_hom
              intro i
              apply Units.ext
              fin_cases i <;> dsimp only
              · simp only [f1, f2, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_mk,
                  OneHom.coe_mk, mkNilpUnit, add_sub_cancel]
                change mapAugQuot G0Sub.subtype n (rhoLeftGroup n hn1 (FreeGroup.of 0)).val =
                  (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single (FreeGroup.of 0, (1 : F2)) (1 : ℚ))
                rw [rhoLeftGroup_of0, mapAugQuot_mk, algMap_single]; rfl
              · simp only [f1, f2, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_mk,
                  OneHom.coe_mk, mkNilpUnit, add_sub_cancel]
                change mapAugQuot G0Sub.subtype n (rhoLeftGroup n hn1 (FreeGroup.of 1)).val =
                  (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single (FreeGroup.of 1, (1 : F2)) (1 : ℚ))
                rw [rhoLeftGroup_of1, ← Polynomial.aeval_algHom_apply, map_sub, map_one,
                  mapAugQuot_mk, algMap_single]
                set y := (augIdealPow P2 n).ringCon.mkₐ ℚ
                  (MonoidAlgebra.single (FreeGroup.of 1, (1 : F2)) (1 : ℚ))
                have hgb2_eq : (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single (G0Sub.subtype g_b2) (1 : ℚ)) = y * y := by
                  rw [← map_mul, MonoidAlgebra.single_mul_single]
                  simp [g_b2, sq]
                rw [hgb2_eq]
                apply eq_of_sq_eq_of_nilp
                · exact comm_aeval (((Commute.refl y).mul_left (Commute.refl y)).sub_left
                    (Commute.one_left _)) (sqrtPoly n)
                · have hy2 : (y * y - 1) ^ n = 0 := by
                    rw [← hgb2_eq]; exact augQuot_single_sub_one_pow P2 n (G0Sub.subtype g_b2)
                  rw [aeval_sqrtPoly_sq hn1 hy2, add_sub_cancel]
                · apply augQuot_ker_nilp P2 hn1
                  rw [map_smul, map_add, map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply]
                  have hy1 : augQuotEps P2 hn1 y = 1 := by rw [augQuotEps_mk]; simp [augHom]
                  rw [map_sub, map_mul, map_one, hy1, mul_one, sub_self, add_zero]
                  change (1 / 2 : ℚ) • (Polynomial.eval 0 (sqrtPoly n) - 1) = 0
                  rw [← Polynomial.coeff_zero_eq_eval_zero, sqrtPoly_coeff, if_pos (by omega)]
                  simp [sqrtCoeff]
            intro u
            have hu := congrArg (fun g : F2 →* (AugQuot P2 n)ˣ => (g u).val) hfeq
            simpa [f1, f2, rhoRaw, rhoGroup, mkNilpUnit] using hu
          have hright : ∀ v : F2,
              mapAugQuot G0Sub.subtype n (rhoRaw n hn1 (MonoidAlgebra.single ((1 : F2), v) 1)) =
              (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single ((1 : F2), v) 1) := by
            let f1 : F2 →* (AugQuot P2 n)ˣ :=
              (Units.map (mapAugQuot G0Sub.subtype n).toMonoidHom).comp (rhoRightGroup n hn1)
            let f2 : F2 →* (AugQuot P2 n)ˣ :=
              { toFun := fun v =>
                  mkNilpUnit
                    ((augIdealPow P2 n).ringCon.mkₐ ℚ
                      (MonoidAlgebra.single ((1 : F2), v) (1 : ℚ)) - 1)
                    (augQuot_single_sub_one_pow P2 n (1, v))
                map_one' := by
                  apply Units.ext
                  simp only [Units.val_one, mkNilpUnit, add_sub_cancel]
                  change (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (1 : P2) 1) = 1
                  rw [← MonoidAlgebra.one_def, map_one]
                map_mul' := fun v₁ v₂ => by
                  apply Units.ext
                  simp only [Units.val_mul, mkNilpUnit, add_sub_cancel, ← map_mul,
                    MonoidAlgebra.single_mul_single]
                  simp }
            have hfeq : f1 = f2 := by
              apply FreeGroup.ext_hom
              intro i
              apply Units.ext
              fin_cases i <;> dsimp only
              · simp only [f1, f2, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_mk,
                  OneHom.coe_mk, mkNilpUnit, add_sub_cancel]
                change mapAugQuot G0Sub.subtype n (rhoRightGroup n hn1 (FreeGroup.of 0)).val =
                  (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single ((1 : F2), FreeGroup.of 0) (1 : ℚ))
                rw [rhoRightGroup_of0, mapAugQuot_mk, algMap_single]; rfl
              · simp only [f1, f2, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_mk,
                  OneHom.coe_mk, mkNilpUnit, add_sub_cancel]
                change mapAugQuot G0Sub.subtype n (rhoRightGroup n hn1 (FreeGroup.of 1)).val =
                  (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single ((1 : F2), FreeGroup.of 1) (1 : ℚ))
                rw [rhoRightGroup_of1, ← Polynomial.aeval_algHom_apply, map_sub, map_one,
                  mapAugQuot_mk, algMap_single]
                set y := (augIdealPow P2 n).ringCon.mkₐ ℚ
                  (MonoidAlgebra.single ((1 : F2), FreeGroup.of 1) (1 : ℚ))
                have hgd2_eq : (augIdealPow P2 n).ringCon.mkₐ ℚ
                    (MonoidAlgebra.single (G0Sub.subtype g_d2) (1 : ℚ)) = y * y := by
                  rw [← map_mul, MonoidAlgebra.single_mul_single]
                  simp [g_d2, sq]
                rw [hgd2_eq]
                apply eq_of_sq_eq_of_nilp
                · exact comm_aeval (((Commute.refl y).mul_left (Commute.refl y)).sub_left
                    (Commute.one_left _)) (sqrtPoly n)
                · have hy2 : (y * y - 1) ^ n = 0 := by
                    rw [← hgd2_eq]; exact augQuot_single_sub_one_pow P2 n (G0Sub.subtype g_d2)
                  rw [aeval_sqrtPoly_sq hn1 hy2, add_sub_cancel]
                · apply augQuot_ker_nilp P2 hn1
                  rw [map_smul, map_add, map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply]
                  have hy1 : augQuotEps P2 hn1 y = 1 := by rw [augQuotEps_mk]; simp [augHom]
                  rw [map_sub, map_mul, map_one, hy1, mul_one, sub_self, add_zero]
                  change (1 / 2 : ℚ) • (Polynomial.eval 0 (sqrtPoly n) - 1) = 0
                  rw [← Polynomial.coeff_zero_eq_eval_zero, sqrtPoly_coeff, if_pos (by omega)]
                  simp [sqrtCoeff]
            intro v
            have hv := congrArg (fun g : F2 →* (AugQuot P2 n)ˣ => (g v).val) hfeq
            simpa [f1, f2, rhoRaw, rhoGroup, mkNilpUnit] using hv
          intro u v
          rw [hpair u v, map_mul, map_mul, map_mul, hleft u, hright v]
        exact AlgHom.congr_fun hraw r
      exact AlgHom.congr_fun hhom y
    have hL : ∀ x : AugQuot G0 n, rhoQ n hn1 (mapAugQuot G0Sub.subtype n x) = x := by
      intro x
      have hhom : (rhoQ n hn1).comp (mapAugQuot G0Sub.subtype n) = AlgHom.id ℚ (AugQuot G0 n) := by
        apply AlgHom.ext; intro x
        rcases (augIdealPow G0 n).ringCon.mk'_surjective x with ⟨r, rfl⟩
        change ((rhoRaw n hn1).comp (algMap G0Sub.subtype)) r =
          (augIdealPow G0 n).ringCon.mkₐ ℚ r
        have hraw : (rhoRaw n hn1).comp (algMap G0Sub.subtype) =
            (augIdealPow G0 n).ringCon.mkₐ ℚ := by
          apply monoidAlgebra_algHom_ext
          intro g
          have hmem : g.1 ∈ Subgroup.closure genSetP2 := by
            rw [closure_genSetP2_eq_G0Sub]; exact g.2
          let K : Subgroup G0 :=
            { carrier := { h : G0 |
                rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single h (1 : ℚ))) =
                (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single h (1 : ℚ)) }
              one_mem' := by
                change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single 1 1)) =
                  (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single 1 1)
                rw [← MonoidAlgebra.one_def, map_one, map_one, map_one]
              mul_mem' := fun {a b} ha hb => by
                have hsingle : MonoidAlgebra.single (a * b) (1 : ℚ) =
                    MonoidAlgebra.single a (1 : ℚ) * MonoidAlgebra.single b (1 : ℚ) := by
                  rw [MonoidAlgebra.single_mul_single, one_mul]
                change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single (a * b) 1)) = _
                rw [hsingle, map_mul, map_mul, map_mul, ha, hb]
              inv_mem' := fun {a} ha => by
                change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a⁻¹ 1)) = _
                have hmul1 :
                    rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a 1)) *
                    rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a⁻¹ 1)) = 1 := by
                  rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel,
                    one_mul, ← MonoidAlgebra.one_def, map_one, map_one]
                have hmul2 :
                    (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single a⁻¹ 1) *
                    (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single a 1) = 1 := by
                  rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
                    ← MonoidAlgebra.one_def, map_one]
                rw [ha] at hmul1
                calc rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a⁻¹ 1))
                    = 1 * rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a⁻¹ 1)) :=
                      (one_mul _).symm
                  _ = ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single a⁻¹ 1) *
                        (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single a 1)) *
                      rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single a⁻¹ 1)) := by
                      rw [hmul2]
                  _ = (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single a⁻¹ 1) := by
                      rw [mul_assoc, hmul1, mul_one] }
          have hsub : G0Sub ≤ K.map G0Sub.subtype := by
            conv_lhs => rw [← closure_genSetP2_eq_G0Sub]
            rw [Subgroup.closure_le]
            intro p hp
            simp only [genSetP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl
            · refine ⟨g_a, ?_, rfl⟩
              change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single g_a 1)) = _
              rw [algMap_single]
              change rhoRaw n hn1 (MonoidAlgebra.single (FreeGroup.of 0, (1 : F2)) 1) = _
              rw [rhoRaw_single, map_one, Units.val_one, mul_one, rhoLeftGroup_of0]
            · refine ⟨g_b2, ?_, rfl⟩
              change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single g_b2 1)) = _
              rw [algMap_single]
              change rhoRaw n hn1 (MonoidAlgebra.single (FreeGroup.of 1 ^ 2, (1 : F2)) 1) = _
              rw [rhoRaw_single, map_one, Units.val_one, mul_one, sq, map_mul, Units.val_mul,
                rhoLeftGroup_of1, aeval_sqrtPoly_sq hn1 (augQuot_single_sub_one_pow G0 n g_b2),
                add_sub_cancel]
            · refine ⟨g_c, ?_, rfl⟩
              change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single g_c 1)) = _
              rw [algMap_single]
              change rhoRaw n hn1 (MonoidAlgebra.single ((1 : F2), FreeGroup.of 0) 1) = _
              rw [rhoRaw_single, map_one, Units.val_one, one_mul, rhoRightGroup_of0]
            · refine ⟨g_d2, ?_, rfl⟩
              change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single g_d2 1)) = _
              rw [algMap_single]
              change rhoRaw n hn1 (MonoidAlgebra.single ((1 : F2), FreeGroup.of 1 ^ 2) 1) = _
              rw [rhoRaw_single, map_one, Units.val_one, one_mul, sq, map_mul, Units.val_mul,
                rhoRightGroup_of1, aeval_sqrtPoly_sq hn1 (augQuot_single_sub_one_pow G0 n g_d2),
                add_sub_cancel]
            · refine ⟨g_bd, ?_, rfl⟩
              change rhoRaw n hn1 (algMap G0Sub.subtype (MonoidAlgebra.single g_bd 1)) = _
              rw [algMap_single]
              change rhoRaw n hn1 (MonoidAlgebra.single (FreeGroup.of 1, FreeGroup.of 1) 1) = _
              rw [rhoRaw_single]
              set u := (rhoLeftGroup n hn1 (FreeGroup.of 1)).val
              set v := (rhoRightGroup n hn1 (FreeGroup.of 1)).val
              set y := (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_bd (1 : ℚ))
              have huv_comm : u * v = v * u := by
                have := rhoLeft_comm_rhoRight n hn1 (FreeGroup.of 1) (FreeGroup.of 1)
                exact congrArg Units.val this
              have hu2 : u * u = (augIdealPow G0 n).ringCon.mkₐ ℚ
                  (MonoidAlgebra.single g_b2 (1 : ℚ)) := by
                rw [show u = _ from rhoLeftGroup_of1 n hn1]
                rw [aeval_sqrtPoly_sq hn1 (augQuot_single_sub_one_pow G0 n g_b2), add_sub_cancel]
              have hv2 : v * v = (augIdealPow G0 n).ringCon.mkₐ ℚ
                  (MonoidAlgebra.single g_d2 (1 : ℚ)) := by
                rw [show v = _ from rhoRightGroup_of1 n hn1]
                rw [aeval_sqrtPoly_sq hn1 (augQuot_single_sub_one_pow G0 n g_d2), add_sub_cancel]
              have hcomm_uy : Commute u y := by
                have hgb2_bd : g_b2 * g_bd = g_bd * g_b2 := by
                  apply Subtype.ext; ext <;> simp [g_b2, g_bd, sq, mul_assoc]
                have hm : Commute
                    ((augIdealPow G0 n).ringCon.mkₐ ℚ
                      (MonoidAlgebra.single g_b2 (1 : ℚ)) - 1) y := by
                  have h1 : Commute
                      ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_b2 (1 : ℚ))) y := by
                    change _ * _ = _ * _
                    rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
                      MonoidAlgebra.single_mul_single, hgb2_bd]
                  exact h1.sub_left (Commute.one_left _)
                simpa [u, rhoLeftGroup, mkNilpUnit] using comm_aeval hm (sqrtPoly n)
              have hcomm_vy : Commute v y := by
                have hgd2_bd : g_d2 * g_bd = g_bd * g_d2 := by
                  apply Subtype.ext; ext <;> simp [g_d2, g_bd, sq, mul_assoc]
                have hm : Commute
                    ((augIdealPow G0 n).ringCon.mkₐ ℚ
                      (MonoidAlgebra.single g_d2 (1 : ℚ)) - 1) y := by
                  have h1 : Commute
                      ((augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g_d2 (1 : ℚ))) y := by
                    change _ * _ = _ * _
                    rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single,
                      MonoidAlgebra.single_mul_single, hgd2_bd]
                  exact h1.sub_left (Commute.one_left _)
                simpa [v, rhoRightGroup, mkNilpUnit] using comm_aeval hm (sqrtPoly n)
              apply eq_of_sq_eq_of_nilp (hcomm_uy.mul_left hcomm_vy)
              · calc (u * v) * (u * v) = u * (v * u) * v := by noncomm_ring
                  _ = u * (u * v) * v := by rw [huv_comm]
                  _ = (u * u) * (v * v) := by noncomm_ring
                  _ = (augIdealPow G0 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (g_b2 * g_d2) 1) := by
                    rw [hu2, hv2, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]
                  _ = y * y := by
                    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
                    have hgg : g_b2 * g_d2 = g_bd * g_bd := by
                      apply Subtype.ext; ext <;> simp [g_b2, g_d2, g_bd, sq]
                    rw [hgg]
              · apply augQuot_ker_nilp G0 hn1
                have huv_eps : augQuotEps G0 hn1 (u * v) = 1 := by
                  have := augQuotEps_rhoRaw n hn1
                    (MonoidAlgebra.single (FreeGroup.of 1, FreeGroup.of 1) 1)
                  simpa [u, v, rhoRaw, rhoGroup, augHom] using this
                have hy_eps : augQuotEps G0 hn1 y = 1 := by rw [augQuotEps_mk]; simp [augHom]
                simp [huv_eps, hy_eps]
          rcases hsub g.2 with ⟨g', hg', hgg'⟩
          have hgeq : g' = g := Subtype.ext hgg'
          exact hgeq ▸ hg'
        exact AlgHom.congr_fun hraw r
      exact AlgHom.congr_fun hhom x
    exact Function.bijective_iff_has_inverse.mpr ⟨rhoQ n hn1, hL, hR⟩

private lemma mapMalcev_G0_bijective :
    Function.Bijective (mapMalcev G0Sub.subtype) := by
  have hinj : Function.Injective (mapMalcev G0Sub.subtype) := by
    intro x y hxy
    apply Subtype.ext; apply Subtype.ext; funext n
    have hn : mapAugQuot G0Sub.subtype n (x.1.1 n) = mapAugQuot G0Sub.subtype n (y.1.1 n) :=
      congrFun (congrArg (fun z : MalcevLie P2 => z.1.1) hxy) n
    exact (mapAugQuot_G0_bijective n).1 hn
  refine ⟨hinj, fun y => ?_⟩
  let invAug : ∀ n : ℕ, AugQuot P2 n → AugQuot G0 n :=
    fun n => Function.surjInv (mapAugQuot_G0_bijective n).2
  have hinv_r : ∀ n z, mapAugQuot G0Sub.subtype n (invAug n z) = z :=
    fun n => Function.surjInv_eq (mapAugQuot_G0_bijective n).2
  have hcompat : (fun n => invAug n (y.1.1 n)) ∈ CompletedGroupAlgebra G0 := by
    intro n
    rcases y.1.2 n with ⟨r, hr1, hr2⟩
    rcases (augIdealPow G0 (n + 1)).ringCon.mk'_surjective (invAug (n + 1) (y.1.1 (n + 1)))
      with ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    apply (mapAugQuot_G0_bijective n).1
    rw [hinv_r, mapAugQuot_mk, ← hr2]
    have hdiff : algMap G0Sub.subtype s - r ∈ augIdealPow P2 (n + 1) := by
      rw [← twoSidedIdeal_mk_eq_zero_iff, map_sub, ← mapAugQuot_mk, hr1]
      change mapAugQuot G0Sub.subtype (n + 1) ((augIdealPow G0 (n + 1)).ringCon.mk' s) - _ = 0
      rw [hs, hinv_r, sub_self]
    rw [← sub_eq_zero, ← map_sub]
    exact (twoSidedIdeal_mk_eq_zero_iff _ _).mpr (augIdealPow_succ_le P2 n hdiff)
  let xC : CompletedGroupAlgebra G0 := ⟨fun n => invAug n (y.1.1 n), hcompat⟩
  have hmap_xC : mapCompleted G0Sub.subtype xC = y.1 := by
    apply Subtype.ext; funext n; exact hinv_r n (y.1.1 n)
  have hxM : xC ∈ MalcevLie G0 := by
    intro p q
    rcases (augIdealPow G0 (p + q)).ringCon.mk'_surjective (xC.1 (p + q)) with ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    have hTF_inj : Function.Injective (mapTensorFilter G0Sub.subtype p q) := by
      let eP : AugQuot G0 p ≃ₐ[ℚ] AugQuot P2 p :=
        AlgEquiv.ofBijective (mapAugQuot G0Sub.subtype p) (mapAugQuot_G0_bijective p)
      let eQ : AugQuot G0 q ≃ₐ[ℚ] AugQuot P2 q :=
        AlgEquiv.ofBijective (mapAugQuot G0Sub.subtype q) (mapAugQuot_G0_bijective q)
      have hcomm : (tensorQuotEquiv P2 p q).toAlgHom.comp (mapTensorFilter G0Sub.subtype p q) =
          (Algebra.TensorProduct.congr eP eQ).toAlgHom.comp (tensorQuotEquiv G0 p q).toAlgHom := by
        apply AlgHom.ext; intro t
        rcases (tensorFilter G0 p q).ringCon.mk'_surjective t with ⟨z, rfl⟩
        induction z using TensorProduct.induction_on with
        | zero =>
          change tensorQuotToProd P2 p q (mapTensorFilter G0Sub.subtype p q 0) =
            (Algebra.TensorProduct.congr eP eQ) (tensorQuotToProd G0 p q 0)
          simp
        | tmul a b =>
          change (augIdealPow P2 p).ringCon.mkₐ ℚ (algMap G0Sub.subtype a) ⊗ₜ[ℚ]
              (augIdealPow P2 q).ringCon.mkₐ ℚ (algMap G0Sub.subtype b) =
            mapAugQuot G0Sub.subtype p ((augIdealPow G0 p).ringCon.mkₐ ℚ a) ⊗ₜ[ℚ]
              mapAugQuot G0Sub.subtype q ((augIdealPow G0 q).ringCon.mkₐ ℚ b)
          rfl
        | add z₁ z₂ ih₁ ih₂ =>
          change tensorQuotToProd P2 p q (mapTensorFilter G0Sub.subtype p q
            ((tensorFilter G0 p q).ringCon.mk' z₁ + (tensorFilter G0 p q).ringCon.mk' z₂)) =
            (Algebra.TensorProduct.congr eP eQ) (tensorQuotToProd G0 p q
              ((tensorFilter G0 p q).ringCon.mk' z₁ + (tensorFilter G0 p q).ringCon.mk' z₂))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) ih₁ ih₂
      intro t₁ t₂ ht
      apply (tensorQuotEquiv G0 p q).injective
      apply (Algebra.TensorProduct.congr eP eQ).injective
      have h1 : (tensorQuotEquiv P2 p q) (mapTensorFilter G0Sub.subtype p q t₁) =
          (Algebra.TensorProduct.congr eP eQ) ((tensorQuotEquiv G0 p q) t₁) :=
        AlgHom.congr_fun hcomm t₁
      have h2 : (tensorQuotEquiv P2 p q) (mapTensorFilter G0Sub.subtype p q t₂) =
          (Algebra.TensorProduct.congr eP eQ) ((tensorQuotEquiv G0 p q) t₂) :=
        AlgHom.congr_fun hcomm t₂
      rw [← h1, ← h2, ht]
    apply hTF_inj
    rw [map_add, mapTensorFilter_coprod, mapTensorFilter_left, mapTensorFilter_right]
    rcases y.2 p q with ⟨r, hr1, hr2⟩
    have hmk_eq : (augIdealPow P2 (p + q)).ringCon.mkₐ ℚ (algMap G0Sub.subtype s) =
        (augIdealPow P2 (p + q)).ringCon.mkₐ ℚ r := by
      rw [hr1, ← mapAugQuot_mk]
      change mapAugQuot G0Sub.subtype (p + q) ((augIdealPow G0 (p + q)).ringCon.mk' s) = _
      rw [hs, hinv_r]
    obtain ⟨hC, hL, hR⟩ := tensorCoprodHom_eq_of_mk_eq p q hmk_eq
    rw [hC, hL, hR, hr2]
  exact ⟨⟨xC, hxM⟩, Subtype.ext hmap_xC⟩

/-- Filtered Lie isomorphism `MalcevLie G0 ≃ₗ⁅ℚ⁆ MalcevLie P2`. -/
def malcevEquivG0P2 : MalcevLie G0 ≃ₗ⁅ℚ⁆ MalcevLie P2 :=
  LieEquiv.ofBijective (mapMalcev G0Sub.subtype) mapMalcev_G0_bijective

private lemma malcevEquivG0P2_filt (k : ℕ) (x : MalcevLie G0) :
    x.1.1 k = 0 ↔ (malcevEquivG0P2 x).1.1 k = 0 := by
  change x.1.1 k = 0 ↔ mapAugQuot G0Sub.subtype k (x.1.1 k) = 0
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    apply (mapAugQuot_G0_bijective k).1
    rw [h, map_zero]

/-! #### D2: Filtered Lie isomorphism `MalcevLie P2 ≃ₗ⁅ℚ⁆ MalcevLie F2 × MalcevLie F2` -/

private lemma inl_comm_inr_apply (x y : MalcevLie F2) (n : ℕ) :
    (mapMalcev (MonoidHom.inl F2 F2) x).1.1 n * (mapMalcev (MonoidHom.inr F2 F2) y).1.1 n =
      (mapMalcev (MonoidHom.inr F2 F2) y).1.1 n * (mapMalcev (MonoidHom.inl F2 F2) x).1.1 n := by
  rcases (augIdealPow F2 n).ringCon.mk'_surjective (x.1.1 n) with ⟨r, hr⟩
  rcases (augIdealPow F2 n).ringCon.mk'_surjective (y.1.1 n) with ⟨s, hs⟩
  change mapAugQuot (MonoidHom.inl F2 F2) n (x.1.1 n) *
      mapAugQuot (MonoidHom.inr F2 F2) n (y.1.1 n) =
    mapAugQuot (MonoidHom.inr F2 F2) n (y.1.1 n) *
      mapAugQuot (MonoidHom.inl F2 F2) n (x.1.1 n)
  have hr' : (augIdealPow F2 n).ringCon.mkₐ ℚ r = x.1.1 n := hr
  have hs' : (augIdealPow F2 n).ringCon.mkₐ ℚ s = y.1.1 n := hs
  rw [← hr', ← hs', mapAugQuot_mk, mapAugQuot_mk, ← map_mul, ← map_mul]
  congr 1
  have hmul : ∀ u v : F2,
      algMap (MonoidHom.inl F2 F2) (MonoidAlgebra.single u (1 : ℚ)) *
        algMap (MonoidHom.inr F2 F2) (MonoidAlgebra.single v (1 : ℚ)) =
      algMap (MonoidHom.inr F2 F2) (MonoidAlgebra.single v (1 : ℚ)) *
        algMap (MonoidHom.inl F2 F2) (MonoidAlgebra.single u (1 : ℚ)) := by
    intro u v
    simp only [algMap_single, MonoidAlgebra.single_mul_single, MonoidHom.inl_apply,
      MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]
  rw [monoidAlgebra_eq_sum_single r, monoidAlgebra_eq_sum_single s,
    map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hmul u v, smul_comm]

/-- Forward Lie hom `MalcevLie P2 →ₗ⁅ℚ⁆ MalcevLie F2 × MalcevLie F2`. -/
def malcevP2ToProd : MalcevLie P2 →ₗ⁅ℚ⁆ MalcevLie F2 × MalcevLie F2 :=
  (mapMalcev (MonoidHom.fst F2 F2)).prod (mapMalcev (MonoidHom.snd F2 F2))

private lemma malcevP2_decomp (z : MalcevLie P2) (n : ℕ) :
    mapAugQuot (MonoidHom.inl F2 F2) n (mapAugQuot (MonoidHom.fst F2 F2) n (z.1.1 n)) +
      mapAugQuot (MonoidHom.inr F2 F2) n (mapAugQuot (MonoidHom.snd F2 F2) n (z.1.1 n)) =
      z.1.1 n := by
  rcases z.2 n n with ⟨r, hr1, hr2⟩
  have hrn : (augIdealPow P2 n).ringCon.mkₐ ℚ r = z.1.1 n :=
    completed_compat_le z.1 (Nat.le_add_right n n) r hr1
  let pL : P2 →* P2 := (MonoidHom.inl F2 F2).comp (MonoidHom.fst F2 F2)
  let pR : P2 →* P2 := (MonoidHom.inr F2 F2).comp (MonoidHom.snd F2 F2)
  have hcomm_LR : ∀ (x y : AugQuot P2 n), Commute (mapAugQuot pL n x) (mapAugQuot pR n y) := by
    intro x y
    rcases (augIdealPow P2 n).ringCon.mk'_surjective x with ⟨a, rfl⟩
    rcases (augIdealPow P2 n).ringCon.mk'_surjective y with ⟨b, rfl⟩
    change Commute (mapAugQuot pL n ((augIdealPow P2 n).ringCon.mkₐ ℚ a))
      (mapAugQuot pR n ((augIdealPow P2 n).ringCon.mkₐ ℚ b))
    rw [mapAugQuot_mk, mapAugQuot_mk]
    change _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    congr 1
    have hsingle : ∀ u v : P2,
        algMap pL (MonoidAlgebra.single u (1 : ℚ)) * algMap pR (MonoidAlgebra.single v (1 : ℚ)) =
        algMap pR (MonoidAlgebra.single v (1 : ℚ)) *
          algMap pL (MonoidAlgebra.single u (1 : ℚ)) := by
      intro u v
      simp [pL, pR, algMap_single, MonoidAlgebra.single_mul_single]
    rw [monoidAlgebra_eq_sum_single a, monoidAlgebra_eq_sum_single b,
      map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hsingle u v, smul_comm]
  let ψ : (tensorFilter P2 n n).ringCon.Quotient →ₐ[ℚ] AugQuot P2 n :=
    (Algebra.TensorProduct.lift (mapAugQuot pL n) (mapAugQuot pR n) hcomm_LR).comp
      (tensorQuotToProd P2 n n)
  have hψC : ψ (tensorCoprodHom P2 n n r) = (augIdealPow P2 n).ringCon.mkₐ ℚ r := by
    have hhom : ψ.comp (tensorCoprodHom P2 n n) = (augIdealPow P2 n).ringCon.mkₐ ℚ := by
      apply monoidAlgebra_algHom_ext
      intro g
      have hc1 : coprodHom P2 (MonoidAlgebra.single g (1 : ℚ)) =
          MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ) := by
        simp [coprodHom]
      change Algebra.TensorProduct.lift (mapAugQuot pL n) (mapAugQuot pR n) hcomm_LR
        (tensorQuotToProd P2 n n ((tensorFilter P2 n n).ringCon.mkₐ ℚ
          (coprodHom P2 (MonoidAlgebra.single g (1 : ℚ))))) =
        (augIdealPow P2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single g (1 : ℚ))
      rw [hc1, tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul, mapAugQuot_mk, mapAugQuot_mk,
        algMap_single, algMap_single, ← map_mul, MonoidAlgebra.single_mul_single]
      simp [pL, pR]
    exact AlgHom.congr_fun hhom r
  have hψL : ψ (tensorLeftHom P2 n n r) =
      mapAugQuot pL n ((augIdealPow P2 n).ringCon.mkₐ ℚ r) := by
    change Algebra.TensorProduct.lift (mapAugQuot pL n) (mapAugQuot pR n) hcomm_LR
      (tensorQuotToProd P2 n n ((tensorFilter P2 n n).ringCon.mkₐ ℚ
        (r ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ P2)))) = _
    rw [tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one]
  have hψR : ψ (tensorRightHom P2 n n r) =
      mapAugQuot pR n ((augIdealPow P2 n).ringCon.mkₐ ℚ r) := by
    change Algebra.TensorProduct.lift (mapAugQuot pL n) (mapAugQuot pR n) hcomm_LR
      (tensorQuotToProd P2 n n ((tensorFilter P2 n n).ringCon.mkₐ ℚ
        ((1 : MonoidAlgebra ℚ P2) ⊗ₜ[ℚ] r))) = _
    rw [tensorQuotToProd_mk, Algebra.TensorProduct.lift_tmul, map_one, map_one, one_mul]
  have hstep := congrArg ψ hr2
  rw [map_add, hψC, hψL, hψR, hrn] at hstep
  rw [← AlgHom.comp_apply, ← mapAugQuot_comp, ← AlgHom.comp_apply, ← mapAugQuot_comp]
  exact hstep.symm

private lemma malcevP2ToProd_bijective : Function.Bijective malcevP2ToProd := by
  constructor
  · intro z₁ z₂ hz
    apply Subtype.ext; apply Subtype.ext; funext n
    have h1 : mapAugQuot (MonoidHom.fst F2 F2) n (z₁.1.1 n) =
        mapAugQuot (MonoidHom.fst F2 F2) n (z₂.1.1 n) :=
      congrFun (congrArg (fun p : MalcevLie F2 × MalcevLie F2 => p.1.1.1) hz) n
    have h2 : mapAugQuot (MonoidHom.snd F2 F2) n (z₁.1.1 n) =
        mapAugQuot (MonoidHom.snd F2 F2) n (z₂.1.1 n) :=
      congrFun (congrArg (fun p : MalcevLie F2 × MalcevLie F2 => p.2.1.1) hz) n
    rw [← malcevP2_decomp z₁ n, ← malcevP2_decomp z₂ n, h1, h2]
  · intro p
    let zC : CompletedGroupAlgebra P2 :=
      (mapMalcev (MonoidHom.inl F2 F2) p.1).1 + (mapMalcev (MonoidHom.inr F2 F2) p.2).1
    let z : MalcevLie P2 :=
      ⟨zC, (MalcevLie P2).add_mem (mapMalcev (MonoidHom.inl F2 F2) p.1).2
        (mapMalcev (MonoidHom.inr F2 F2) p.2).2⟩
    refine ⟨z, ?_⟩
    apply Prod.ext <;> (apply Subtype.ext; apply Subtype.ext; funext n)
    · have h1 : (MonoidHom.fst F2 F2).comp (MonoidHom.inl F2 F2) = MonoidHom.id F2 := rfl
      have h2 : (MonoidHom.fst F2 F2).comp (MonoidHom.inr F2 F2) = 1 := rfl
      change mapAugQuot (MonoidHom.fst F2 F2) n
        (mapAugQuot (MonoidHom.inl F2 F2) n (p.1.1.1 n) +
          mapAugQuot (MonoidHom.inr F2 F2) n (p.2.1.1 n)) = p.1.1.1 n
      rw [map_add, ← AlgHom.comp_apply, ← mapAugQuot_comp, h1, mapAugQuot_id, AlgHom.id_apply,
        ← AlgHom.comp_apply, ← mapAugQuot_comp, h2]
      change p.1.1.1 n + (mapMalcev (1 : F2 →* F2) p.2).1.1 n = p.1.1.1 n
      rw [mapMalcev_one_apply, add_zero]
    · have h1 : (MonoidHom.snd F2 F2).comp (MonoidHom.inl F2 F2) = 1 := rfl
      have h2 : (MonoidHom.snd F2 F2).comp (MonoidHom.inr F2 F2) = MonoidHom.id F2 := rfl
      change mapAugQuot (MonoidHom.snd F2 F2) n
        (mapAugQuot (MonoidHom.inl F2 F2) n (p.1.1.1 n) +
          mapAugQuot (MonoidHom.inr F2 F2) n (p.2.1.1 n)) = p.2.1.1 n
      rw [map_add, ← AlgHom.comp_apply, ← mapAugQuot_comp, h1,
        ← AlgHom.comp_apply, ← mapAugQuot_comp, h2, mapAugQuot_id, AlgHom.id_apply]
      change (mapMalcev (1 : F2 →* F2) p.1).1.1 n + p.2.1.1 n = p.2.1.1 n
      rw [mapMalcev_one_apply, zero_add]

/-- Filtered Lie isomorphism `MalcevLie P2 ≃ₗ⁅ℚ⁆ MalcevLie F2 × MalcevLie F2`. -/
def malcevEquivP2 : MalcevLie P2 ≃ₗ⁅ℚ⁆ MalcevLie F2 × MalcevLie F2 :=
  LieEquiv.ofBijective malcevP2ToProd malcevP2ToProd_bijective

private lemma malcevEquivP2_filt (k : ℕ) (z : MalcevLie P2) :
    z.1.1 k = 0 ↔ (malcevEquivP2 z).1.1.1 k = 0 ∧ (malcevEquivP2 z).2.1.1 k = 0 := by
  change z.1.1 k = 0 ↔
    mapAugQuot (MonoidHom.fst F2 F2) k (z.1.1 k) = 0 ∧
      mapAugQuot (MonoidHom.snd F2 F2) k (z.1.1 k) = 0
  constructor
  · intro hz; rw [hz, map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have hdec := malcevP2_decomp z k
    rw [h1, h2, map_zero, map_zero, add_zero] at hdec
    exact hdec.symm

/-! ### Part D (Sections D3–D5): `exp`/`log`, Dynkin-Specht-Wever, 1-formality, and `gr(E_{G0})` -/

/-! #### D3: Truncated `exp` and `log` polynomials and `AugQuot F2 n ≃ₐ[ℚ] TruncA2 n` -/

/-- Truncated exponential polynomial `∑_{k < n} (1 / k!) X^k`. -/
def expPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n, ((k.factorial : ℚ)⁻¹) • Polynomial.X ^ k

/-- Truncated logarithm polynomial `∑_{1 ≤ k < n} ((-1)^(k-1) / k) X^k`. -/
def logPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n,
    (if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k - 1) / (k : ℚ)) • Polynomial.X ^ k

private lemma expPoly_coeff (n k : ℕ) :
    (expPoly n).coeff k = if k < n then (k.factorial : ℚ)⁻¹ else 0 := by
  unfold expPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hjk; simp [Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro j hj
    have hjk : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))
    simp [Polynomial.coeff_X_pow, Ne.symm hjk]

private lemma logPoly_coeff (n k : ℕ) :
    (logPoly n).coeff k =
      if k < n then (if k = 0 then 0 else (-1 : ℚ) ^ (k - 1) / (k : ℚ)) else 0 := by
  unfold logPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro j _ hjk; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero; intro j hj
    have hjk : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))
    split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hjk]

private lemma expPoly_deriv_coeff (n k : ℕ) (hk : k + 1 < n) :
    ((expPoly n).derivative - expPoly n).coeff k = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative,
    expPoly_coeff n (k + 1), if_pos hk, expPoly_coeff n k,
    if_pos (lt_trans (Nat.lt_succ_self k) hk), Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h1, h2]
  push_cast
  ring

private lemma logPoly_deriv_coeff (n k : ℕ) (hk : k + 1 < n) :
    ((1 + Polynomial.X) * (logPoly n).derivative - 1).coeff k = 0 := by
  rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_derivative, Polynomial.coeff_one]
  rw [logPoly_coeff n (k + 1), if_pos hk, if_neg (Nat.succ_ne_zero k)]
  cases k with
  | zero =>
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    simp only [Nat.cast_zero, zero_add, mul_one, add_zero, ↓reduceIte]
    norm_num
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, logPoly_coeff n (m + 1),
      if_pos (lt_trans (Nat.lt_succ_self _) hk), if_neg (Nat.succ_ne_zero m),
      if_neg (Nat.succ_ne_zero m)]
    have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    simp only [Nat.add_sub_cancel]
    push_cast at h1 h2 ⊢
    field_simp [h1, h2]
    rw [pow_succ (-1 : ℚ)]
    ring

private lemma exp_comp_log_coeff (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, k < n → ((expPoly n).comp (logPoly n)).coeff k =
      (1 + Polynomial.X : Polynomial ℚ).coeff k := by
  have hL0 : (logPoly n).coeff 0 = 0 := by rw [logPoly_coeff]; simp
  have hP0 : ((expPoly n).comp (logPoly n)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hL0, ← Polynomial.coeff_zero_eq_eval_zero,
      expPoly_coeff, if_pos (by omega)]
    norm_num
  apply poly_ode_one_plus_X hP0
  intro k hk
  have hrew : (1 + Polynomial.X) * ((expPoly n).comp (logPoly n)).derivative -
      (expPoly n).comp (logPoly n) =
      ((1 + Polynomial.X) * (logPoly n).derivative - 1) *
        ((expPoly n).derivative.comp (logPoly n)) +
      ((expPoly n).derivative - expPoly n).comp (logPoly n) := by
    rw [Polynomial.derivative_comp, Polynomial.sub_comp]
    ring
  rw [hrew, Polynomial.coeff_add]
  have h1 := poly_mul_coeff_zero_of_lt_left (m := n - 1)
    (fun j hj => logPoly_deriv_coeff n j (by omega))
    (Q := (expPoly n).derivative.comp (logPoly n)) k (by omega)
  have h2 := poly_comp_coeff_zero_of_lt (m := n - 1)
    (fun j hj => expPoly_deriv_coeff n j (by omega)) hL0 k (by omega)
  rw [h1, h2, add_zero]

private lemma log_comp_exp_sub_one_coeff (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, k < n → ((logPoly n).comp (expPoly n - 1)).coeff k =
      (Polynomial.X : Polynomial ℚ).coeff k := by
  set E := expPoly n
  set L := logPoly n
  set Q := L.comp (E - 1)
  have hE0 : E.coeff 0 = 1 := by rw [expPoly_coeff, if_pos (by omega)]; norm_num
  have hEm1 : (E - 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, hE0, Polynomial.coeff_one_zero, sub_self]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hEm1, ← Polynomial.coeff_zero_eq_eval_zero,
      logPoly_coeff]
    simp
  have hEQ : ∀ k, k + 1 < n → (E * (Q.derivative - 1)).coeff k = 0 := by
    intro k hk
    have hrew : E * (Q.derivative - 1) =
        (((1 + Polynomial.X) * L.derivative - 1).comp (E - 1)) * E.derivative +
        (E.derivative - E) := by
      have hcomp : ((1 + Polynomial.X) * L.derivative - 1).comp (E - 1) =
          E * (L.derivative.comp (E - 1)) - 1 := by
        rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.one_comp, Polynomial.X_comp]
        ring
      rw [hcomp]
      have hQd : Q.derivative = L.derivative.comp (E - 1) * E.derivative := by
        show (L.comp (E - 1)).derivative = _
        rw [Polynomial.derivative_comp, map_sub, Polynomial.derivative_one, sub_zero, mul_comm]
      rw [hQd]
      ring
    rw [hrew, Polynomial.coeff_add]
    have h1 := poly_mul_coeff_zero_of_lt_left (m := n - 1)
      (poly_comp_coeff_zero_of_lt (m := n - 1)
        (fun j hj => logPoly_deriv_coeff n j (by omega)) hEm1)
      (Q := E.derivative) k (by omega)
    have h2 := expPoly_deriv_coeff n k hk
    rw [h1, h2, add_zero]
  have hQd : ∀ k, k + 1 < n → (Q.derivative - 1).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h0 := hEQ k hk
      rw [Polynomial.coeff_mul] at h0
      have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          E.coeff p.1 * (Q.derivative - 1).coeff p.2 =
          E.coeff 0 * (Q.derivative - 1).coeff k := by
        rw [Finset.sum_eq_single (0, k)]
        · intro p hp hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp2 : p.2 < k := by
            by_contra hge
            have h1 : p.1 = 0 := by omega
            have h2 : p.2 = k := by omega
            exact hne (Prod.ext h1 h2)
          rw [ih p.2 hp2 (by omega), mul_zero]
        · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim
      rw [hsingle, hE0, one_mul] at h0
      exact h0
  intro k hk
  cases k with
  | zero => rw [hQ0, Polynomial.coeff_X_zero]
  | succ m =>
    have hm := hQd m hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_one] at hm
    rw [Polynomial.coeff_X]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one, ↓reduceIte] at hm ⊢
      linarith
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hm ⊢
      have hne : ((m' + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have h0 : Q.coeff (m' + 2) = 0 := by
        have : Q.coeff (m' + 2) * ((m' + 1 : ℕ) + 1 : ℚ) = 0 := by exact hm
        exact (mul_eq_zero.mp this).resolve_right (by push_cast at hne ⊢; exact hne)
      rw [h0]
      simp

private lemma aeval_expPoly_add {A : Type*} [Semiring A] [Algebra ℚ A]
    {p q : ℕ} {a b : A} (hcomm : Commute a b) (ha : a ^ p = 0) (hb : b ^ q = 0) :
    Polynomial.aeval (a + b) (expPoly (p + q)) =
      Polynomial.aeval a (expPoly p) * Polynomial.aeval b (expPoly q) := by
  by_cases hp : p = 0
  · subst hp; rw [pow_zero] at ha
    have htriv : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, ha, mul_zero]
    exact (htriv _).trans (htriv _).symm
  · by_cases hq : q = 0
    · subst hq; rw [pow_zero] at hb
      have htriv : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, hb, mul_zero]
      exact (htriv _).trans (htriv _).symm
    · have ha_ge : ∀ i, p ≤ i → a ^ i = 0 := fun i hi => by
        rw [← Nat.add_sub_of_le hi, pow_add, ha, zero_mul]
      have hb_ge : ∀ j, q ≤ j → b ^ j = 0 := fun j hj => by
        rw [← Nat.add_sub_of_le hj, pow_add, hb, zero_mul]
      let F : ℕ → ℕ → A := fun i j =>
        ((i.factorial : ℚ)⁻¹ • a ^ i) * ((j.factorial : ℚ)⁻¹ • b ^ j)
      have hF_zero : ∀ i j, p ≤ i ∨ q ≤ j → F i j = 0 := by
        rintro i j (hi | hj)
        · simp [F, ha_ge i hi]
        · simp [F, hb_ge j hj]
      have hLHS : Polynomial.aeval (a + b) (expPoly (p + q)) =
          ∑ k ∈ Finset.range (p + q), ∑ i ∈ Finset.range (k + 1), F i (k - i) := by
        unfold expPoly
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_pow, Polynomial.aeval_X, hcomm.add_pow k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        dsimp only [F]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        congr 1
        have hch := Nat.choose_mul_factorial_mul_factorial hik
        have hchQ : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
            (k.factorial : ℚ) := by
          exact_mod_cast hch
        have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hfj : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : (k.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
        rw [← hchQ]
        field_simp [hfi, hfj, hch_ne]
      have hRHS : Polynomial.aeval a (expPoly p) * Polynomial.aeval b (expPoly q) =
          ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, F i j := by
        unfold expPoly
        simp only [map_sum, map_smul, map_pow, Polynomial.aeval_X, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hLHS, hRHS]
      have h1 : ∑ k ∈ Finset.range (p + q), ∑ i ∈ Finset.range (k + 1), F i (k - i) =
          ∑ i ∈ Finset.range (p + q), ∑ j ∈ Finset.range (p + q),
            if i + j < p + q then F i j else 0 := by
        have hpair : ∑ k ∈ Finset.range (p + q), ∑ i ∈ Finset.range (k + 1), F i (k - i) =
            ∑ x ∈ (Finset.range (p + q) ×ˢ Finset.range (p + q)).filter
              (fun x => x.1 + x.2 < p + q), F x.1 x.2 := by
          rw [← Finset.sum_sigma (Finset.range (p + q)) (fun k => Finset.range (k + 1))
            (fun x => F x.2 (x.1 - x.2))]
          refine Finset.sum_nbij (fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
          · rintro ⟨k, i⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range] at h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · rintro ⟨k₁, i₁⟩ h₁ ⟨k₂, i₂⟩ h₂ heq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
            simp only [Prod.mk.injEq] at heq
            have hk1 : k₁ < p + q := h₁.1
            have hi1 : i₁ < k₁ + 1 := h₁.2
            have hk2 : k₂ < p + q := h₂.1
            have hi2 : i₂ < k₂ + 1 := h₂.2
            have h1 : i₁ = i₂ := heq.1
            have h2 : k₁ - i₁ = k₂ - i₂ := heq.2
            have hk : k₁ = k₂ := by omega
            exact Sigma.ext hk (heq_of_eq h1)
          · rintro ⟨i, j⟩ h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range] at h
            refine ⟨⟨i + j, i⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
            · exact Prod.ext rfl (Nat.add_sub_cancel_left i j)
          · intro ⟨k, i⟩ _; rfl
        rw [hpair, Finset.sum_filter, Finset.sum_product]
      rw [h1]
      have h2 : ∑ i ∈ Finset.range (p + q), ∑ j ∈ Finset.range (p + q),
          (if i + j < p + q then F i j else 0) =
          ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, F i j := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_right p q))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i < p := Finset.mem_range.mp hi
          rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_left q p))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjq : j < q := Finset.mem_range.mp hj
            rw [if_pos (by omega)]
          · intro j _ hjq
            have hge : q ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hjq)
            split_ifs <;> simp [hF_zero i j (Or.inr hge)]
        · intro i _ hip
          have hge : p ≤ i := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hip)
          apply Finset.sum_eq_zero; intro j _
          split_ifs <;> simp [hF_zero i j (Or.inl hge)]
      exact h2

/-- Generator `X_i = single (of i) 1` in `FreeA2`. -/
def freeGen (i : Fin 2) : FreeA2 :=
  MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ)

/-- Image of `X_i` in `TruncA2 n`. -/
def truncGen (n : ℕ) (i : Fin 2) : TruncA2 n :=
  (truncCon n).mkₐ ℚ (freeGen i)

private lemma trunc_pow_zero_of_coeff_one_zero {n : ℕ} {x : TruncA2 n}
    (hx : ∀ hn : 0 < n, truncCoeff 1 hn x = 0) : x ^ n = 0 := by
  rcases (truncCon n).mk'_surjective x with ⟨f, rfl⟩
  change (truncCon n).mkₐ ℚ (f ^ n) = (truncCon n).mkₐ ℚ 0
  apply Quotient.sound'
  intro w hw
  by_cases hn : n = 0
  · subst hn; omega
  · have hf1 : f.coeff 1 = 0 := hx (Nat.pos_of_ne_zero hn)
    rw [freeA2_pow_zero_of_lt hf1 n w hw]
    simp

private lemma truncGen_pow_zero (n : ℕ) (i : Fin 2) : truncGen n i ^ n = 0 := by
  apply trunc_pow_zero_of_coeff_one_zero
  intro hn
  change (freeGen i).coeff 1 = 0
  simp only [freeGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [if_neg]
  intro h
  have := congrArg FreeMonoid.length h
  simp at this

private lemma expTrunc_sub_one_pow (n : ℕ) (i : Fin 2) :
    (Polynomial.aeval (truncGen n i) (expPoly n) - 1) ^ n = 0 := by
  apply trunc_pow_zero_of_coeff_one_zero
  intro hn
  have hval : Polynomial.aeval (truncGen n i) (expPoly n) - 1 =
      (truncCon n).mkₐ ℚ (Polynomial.aeval (freeGen i) (expPoly n) - 1) := by
    rw [map_sub, map_one, ← Polynomial.aeval_algHom_apply]
    rfl
  rw [hval]
  change (Polynomial.aeval (freeGen i) (expPoly n) - 1).coeff 1 = 0
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, freeA2_one_apply, if_pos rfl]
  unfold expPoly
  rw [map_sum]
  have hsum_c : ∀ (s : Finset ℕ) (F : ℕ → FreeA2),
      (∑ k ∈ s, F k).coeff 1 = ∑ k ∈ s, (F k).coeff 1 := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hsum_c, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [map_smul, map_pow, Polynomial.aeval_X, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    have hfg1 : (freeGen i).coeff 1 = 0 := by
      simp only [freeGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [if_neg]
      intro h; have := congrArg FreeMonoid.length h; simp at this
    rw [freeA2_pow_zero_of_lt hfg1 k 1 (by show 0 < k; omega), smul_zero]
  · intro h; exact (h (Finset.mem_range.mpr hn)).elim

/-- Group hom `F2 →* (TruncA2 n)ˣ` sending `i ↦ exp_n(X_i)`. -/
def expGroupHom (n : ℕ) : F2 →* (TruncA2 n)ˣ :=
  FreeGroup.lift fun i =>
    mkNilpUnit (Polynomial.aeval (truncGen n i) (expPoly n) - 1) (expTrunc_sub_one_pow n i)

/-- Raw algebra hom `ℚ[F2] →ₐ[ℚ] TruncA2 n` sending `i ↦ exp_n(X_i)`. -/
def expRaw (n : ℕ) : MonoidAlgebra ℚ F2 →ₐ[ℚ] TruncA2 n :=
  MonoidAlgebra.lift ℚ (TruncA2 n) F2 ((Units.coeHom (TruncA2 n)).comp (expGroupHom n))

private lemma expRaw_coeff_one {n : ℕ} (hn : 0 < n) (r : MonoidAlgebra ℚ F2) :
    truncCoeff 1 hn (expRaw n r) = augHom F2 r := by
  have h0 : ∀ f : FreeA2,
      (MonoidAlgebra.lift ℚ ℚ (FreeMonoid (Fin 2))
        (FreeMonoid.lift fun _ : Fin 2 => (0 : ℚ))) f = f.coeff 1 := by
    intro f
    conv_lhs => rw [monoidAlgebra_eq_sum_single f]
    rw [map_sum]
    by_cases h1 : (1 : FreeMonoid (Fin 2)) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (1 : FreeMonoid (Fin 2))]
      · rw [map_smul, MonoidAlgebra.lift_single, one_smul, MonoidHom.map_one, smul_eq_mul, mul_one]
      · intro w _ hw1
        rw [map_smul, MonoidAlgebra.lift_single, one_smul]
        have h0w : (FreeMonoid.lift (fun _ : Fin 2 => (0 : ℚ))) w = 0 := by
          cases hw : w.toList with
          | nil => exact (hw1 (FreeMonoid.toList.injective hw)).elim
          | cons a tl =>
            have hweq : w = FreeMonoid.of a * FreeMonoid.ofList tl := by
              apply FreeMonoid.toList.injective; simpa using hw
            rw [hweq, map_mul, FreeMonoid.lift_eval_of, zero_mul]
        rw [h0w, smul_zero]
      · intro h; exact (h h1).elim
    · rw [Finsupp.notMem_support_iff.mp h1]
      apply Finset.sum_eq_zero; intro w hw
      have hw1 : w ≠ 1 := fun h => h1 (h ▸ hw)
      rw [map_smul, MonoidAlgebra.lift_single, one_smul]
      have h0w : (FreeMonoid.lift (fun _ : Fin 2 => (0 : ℚ))) w = 0 := by
        cases hwl : w.toList with
        | nil => exact (hw1 (FreeMonoid.toList.injective hwl)).elim
        | cons a tl =>
          have hweq : w = FreeMonoid.of a * FreeMonoid.ofList tl := by
            apply FreeMonoid.toList.injective; simpa using hwl
          rw [hweq, map_mul, FreeMonoid.lift_eval_of, zero_mul]
      rw [h0w, smul_zero]
  let εT : TruncA2 n →ₐ[ℚ] ℚ :=
    ringConLiftAlgHom (truncCon n)
      (MonoidAlgebra.lift ℚ ℚ (FreeMonoid (Fin 2))
        (FreeMonoid.lift fun _ : Fin 2 => (0 : ℚ)))
      (fun a b hab => by rw [h0 a, h0 b]; exact hab 1 hn)
  have hεT : ∀ x : TruncA2 n, εT x = truncCoeff 1 hn x := by
    intro x
    rcases (truncCon n).mk'_surjective x with ⟨f, rfl⟩
    exact h0 f
  rw [← hεT]
  have hhom : εT.comp (expRaw n) = augHom F2 := by
    apply monoidAlgebra_algHom_ext
    intro g
    simp only [AlgHom.comp_apply, expRaw, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
      Units.coeHom_apply, one_smul, augHom]
    change εT (expGroupHom n g).val = 1
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · simp
    · intro i
      have hpow := congrArg εT (expTrunc_sub_one_pow n i)
      rw [map_pow, map_zero] at hpow
      have hsub : εT (Polynomial.aeval (truncGen n i) (expPoly n) - 1) = 0 := by
        by_contra hne; exact pow_ne_zero n hne hpow
      rw [map_sub, map_one, sub_eq_zero] at hsub
      have hgi : (expGroupHom n (FreeGroup.of i)).val =
          Polynomial.aeval (truncGen n i) (expPoly n) := by
        simp [expGroupHom, mkNilpUnit]
      rw [hgi, hsub]
    · intro i ih
      have hm := congrArg εT (expGroupHom n (FreeGroup.of i)).mul_inv
      rw [map_mul, map_one, ih, one_mul] at hm
      simpa [map_inv] using hm
    · intro u v ihu ihv
      rw [map_mul]; change εT (_ * _) = 1; rw [map_mul, ihu, ihv, mul_one]
  exact AlgHom.congr_fun hhom r

private lemma expQ_ker (n : ℕ) :
    ∀ a b, (augIdealPow F2 n).ringCon a b → expRaw n a = expRaw n b := by
  apply twoSidedIdeal_ringCon_eq_of_zero
  intro r hr
  by_cases hn : n = 0
  · subst hn
    apply trunc_ext; intro w hw; omega
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have haux : ∀ (k : ℕ) {a : MonoidAlgebra ℚ F2}, a ∈ augIdealPow F2 k →
        ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), w.length < k →
          truncCoeff w hw (expRaw n a) = 0 := by
      intro k
      induction k with
      | zero => intro _ _ w _ hlt; omega
      | succ k ih =>
        intro a ha
        let J : TwoSidedIdeal (MonoidAlgebra ℚ F2) :=
          TwoSidedIdeal.mk'
            { x | ∀ (w : FreeMonoid (Fin 2)) (hw : w.length < n), w.length < k + 1 →
              truncCoeff w hw (expRaw n x) = 0 }
            (fun w hw _ => by rw [map_zero]; rfl)
            (fun hx hy w hw hlt => by
              rw [map_add]
              rcases (truncCon n).mk'_surjective (expRaw n _) with ⟨f₁, hf₁⟩
              rcases (truncCon n).mk'_surjective (expRaw n _) with ⟨f₂, hf₂⟩
              rw [← hf₁, ← hf₂, ← map_add]
              change f₁.coeff w + f₂.coeff w = 0
              have h1 := hx w hw hlt; rw [← hf₁] at h1; change f₁.coeff w = 0 at h1
              have h2 := hy w hw hlt; rw [← hf₂] at h2; change f₂.coeff w = 0 at h2
              rw [h1, h2, add_zero])
            (fun hx w hw hlt => by
              rw [map_neg]
              rcases (truncCon n).mk'_surjective (expRaw n _) with ⟨f, hf⟩
              rw [← hf, ← map_neg]
              change -f.coeff w = 0
              have h1 := hx w hw hlt; rw [← hf] at h1; change f.coeff w = 0 at h1
              rw [h1, neg_zero])
            (fun {c _} hx w hw hlt => by
              rw [map_mul]
              rcases (truncCon n).mk'_surjective (expRaw n c) with ⟨f₁, hf₁⟩
              rcases (truncCon n).mk'_surjective (expRaw n _) with ⟨f₂, hf₂⟩
              rw [← hf₁, ← hf₂, ← map_mul]
              change (f₁ * f₂).coeff w = 0
              rw [freeA2_mul_apply]
              apply Finset.sum_eq_zero; intro j _
              have hd_n : (FreeMonoid.ofList (w.toList.drop j)).length < n :=
                lt_of_le_of_lt
                  (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _)
                  hw
              have hd_k : (FreeMonoid.ofList (w.toList.drop j)).length < k + 1 :=
                lt_of_le_of_lt
                  (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _)
                  hlt
              have h2 := hx _ hd_n hd_k; rw [← hf₂] at h2; change f₂.coeff _ = 0 at h2
              change f₁.coeff _ * f₂.coeff _ = 0
              rw [h2, mul_zero])
            (fun {_ c} hx w hw hlt => by
              rw [map_mul]
              rcases (truncCon n).mk'_surjective (expRaw n _) with ⟨f₁, hf₁⟩
              rcases (truncCon n).mk'_surjective (expRaw n c) with ⟨f₂, hf₂⟩
              rw [← hf₁, ← hf₂, ← map_mul]
              change (f₁ * f₂).coeff w = 0
              rw [freeA2_mul_apply]
              apply Finset.sum_eq_zero; intro j _
              have ht_n : (FreeMonoid.ofList (w.toList.take j)).length < n :=
                lt_of_le_of_lt (List.length_take_le' j w.toList) hw
              have ht_k : (FreeMonoid.ofList (w.toList.take j)).length < k + 1 :=
                lt_of_le_of_lt (List.length_take_le' j w.toList) hlt
              have h1 := hx _ ht_n ht_k; rw [← hf₁] at h1; change f₁.coeff _ = 0 at h1
              change f₁.coeff _ * f₂.coeff _ = 0
              rw [h1, zero_mul])
        have hle : augIdealPow F2 (k + 1) ≤ J := by
          simp only [augIdealPow]
          rw [TwoSidedIdeal.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          intro w hw hlt
          dsimp only
          rw [sub_zero, map_mul]
          rcases (truncCon n).mk'_surjective (expRaw n x) with ⟨fx, hfx⟩
          rcases (truncCon n).mk'_surjective (expRaw n y) with ⟨fy, hfy⟩
          rw [← hfx, ← hfy, ← map_mul]
          change (fx * fy).coeff w = 0
          rw [freeA2_mul_apply]
          apply Finset.sum_eq_zero; intro j hj
          have hle_j : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases hj0 : j = 0
          · subst hj0
            have hfx1 : fx.coeff 1 = 0 := by
              have h := expRaw_coeff_one hpos x
              rw [← hfx] at h
              exact h.trans hx
            change fx.coeff 1 * fy.coeff _ = 0
            rw [hfx1, zero_mul]
          · have hwl : w.toList.length = w.length := rfl
            have hd_n : (FreeMonoid.ofList (w.toList.drop j)).length < n :=
              lt_of_le_of_lt
                (by show (List.drop _ _).length ≤ _; rw [List.length_drop]; exact Nat.sub_le _ _)
                hw
            have hd_k : (FreeMonoid.ofList (w.toList.drop j)).length < k := by
              show (w.toList.drop j).length < k; rw [List.length_drop, hwl]; omega
            have hfy0 := ih hy _ hd_n hd_k
            rw [← hfy] at hfy0; change fy.coeff _ = 0 at hfy0
            change fx.coeff _ * fy.coeff _ = 0
            rw [hfy0, mul_zero]
        intro w hw hlt
        have h := hle ha
        change ∀ (w' : FreeMonoid (Fin 2)) (hw' : w'.length < n), w'.length < k + 1 →
          truncCoeff w' hw' (expRaw n (a - 0)) = 0 at h
        simpa using h w hw hlt
    apply trunc_ext
    intro w hw
    rw [haux n hr w hw hw]
    rfl

/-- Algebra hom `expQ n : AugQuot F2 n →ₐ[ℚ] TruncA2 n`. -/
def expQ (n : ℕ) : AugQuot F2 n →ₐ[ℚ] TruncA2 n :=
  ringConLiftAlgHom (augIdealPow F2 n).ringCon (expRaw n) (expQ_ker n)

/-- Raw algebra hom `logRaw n : FreeA2 →ₐ[ℚ] AugQuot F2 n` sending
`X_i ↦ log_n(1 + ([of i] - 1))`. -/
def logRaw (n : ℕ) : FreeA2 →ₐ[ℚ] AugQuot F2 n :=
  MonoidAlgebra.lift ℚ (AugQuot F2 n) (FreeMonoid (Fin 2))
    (FreeMonoid.lift fun i : Fin 2 =>
      Polynomial.aeval
        ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) (1 : ℚ)) - 1)
        (logPoly n))

private lemma logRaw_single_zero_of_ge (n : ℕ) (w : FreeMonoid (Fin 2)) (hw : n ≤ w.length) :
    logRaw n (MonoidAlgebra.single w (1 : ℚ)) = 0 := by
  by_cases hn : n = 0
  · subst hn
    rcases (augIdealPow F2 0).ringCon.mk'_surjective (logRaw 0 (MonoidAlgebra.single w 1))
      with ⟨r, hr⟩
    rw [← hr]
    exact (twoSidedIdeal_mk_eq_zero_iff (augIdealPow F2 0) r).mpr trivial
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hmem : ∀ (l : List (Fin 2)),
        ∃ r ∈ augIdealPow F2 l.length,
          (augIdealPow F2 n).ringCon.mkₐ ℚ r =
            logRaw n (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℚ)) := by
      intro l
      induction l with
      | nil =>
        refine ⟨1, trivial, ?_⟩
        change _ = (logRaw n) (1 : FreeA2)
        rw [map_one, map_one]
      | cons i tl ih =>
        rcases ih with ⟨r, hr, hreq⟩
        have hi_eq : logRaw n (MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ)) =
            Polynomial.aeval
              ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) 1) - 1)
              (logPoly n) := by
          simp [logRaw]
        rcases (augIdealPow F2 n).ringCon.mk'_surjective
            (logRaw n (MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ))) with ⟨si, hsi⟩
        have hsi_aug : si ∈ augIdeal F2 := by
          change augHom F2 si = 0
          rw [← augQuotEps_mk F2 hn1]
          change augQuotEps F2 hn1 ((augIdealPow F2 n).ringCon.mk' si) = 0
          rw [hsi, hi_eq, ← Polynomial.aeval_algHom_apply]
          have h0 : augQuotEps F2 hn1
              ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) 1) - 1) =
              0 := by
            rw [map_sub, map_one, augQuotEps_mk]; simp [augHom]
          rw [h0]
          change Polynomial.eval 0 (logPoly n) = 0
          rw [← Polynomial.coeff_zero_eq_eval_zero, logPoly_coeff]
          simp
        refine ⟨si * r, TwoSidedIdeal.subset_span ⟨si, hsi_aug, r, hr, rfl⟩, ?_⟩
        have hsplit : MonoidAlgebra.single (FreeMonoid.ofList (i :: tl)) (1 : ℚ) =
            MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ) *
            MonoidAlgebra.single (FreeMonoid.ofList tl) (1 : ℚ) := by
          rw [MonoidAlgebra.single_mul_single, one_mul]; rfl
        rw [hsplit, map_mul, map_mul, hreq]
        exact congrArg (· * _) hsi
    rcases hmem w.toList with ⟨r, hr, hreq⟩
    have hweq : FreeMonoid.ofList w.toList = w := FreeMonoid.ofList_toList w
    rw [hweq] at hreq
    rw [← hreq, twoSidedIdeal_mk_eq_zero_iff]
    exact augIdealPow_anti hw hr

private lemma logQ_ker (n : ℕ) :
    ∀ a b, truncCon n a b → logRaw n a = logRaw n b := by
  intro f g hfg
  rw [← sub_eq_zero, ← map_sub]
  set d := f - g
  have hd : ∀ w : FreeMonoid (Fin 2), w.length < n → d.coeff w = 0 := by
    intro w hw
    simp [d, hfg w hw]
  rw [monoidAlgebra_eq_sum_single d, map_sum]
  apply Finset.sum_eq_zero
  intro w hw
  rw [map_smul]
  have hge : n ≤ w.length := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hw) (hd w (Nat.lt_of_not_le hlt))
  rw [logRaw_single_zero_of_ge n w hge, smul_zero]

/-- Inverse algebra hom `logQ n : TruncA2 n →ₐ[ℚ] AugQuot F2 n`. -/
def logQ (n : ℕ) : TruncA2 n →ₐ[ℚ] AugQuot F2 n :=
  ringConLiftAlgHom (truncCon n) (logRaw n) (logQ_ker n)

private lemma expQ_comp_logQ (n : ℕ) :
    (expQ n).comp (logQ n) = AlgHom.id ℚ (TruncA2 n) := by
  apply AlgHom.ext; intro x
  by_cases hn : n = 0
  · subst hn; apply trunc_ext; intro w hw; omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rcases (truncCon n).mk'_surjective x with ⟨f, rfl⟩
    change ((expQ n).comp (logRaw n)) f = (truncCon n).mkₐ ℚ f
    have hraw : (expQ n).comp (logRaw n) = (truncCon n).mkₐ ℚ := by
      apply monoidAlgebra_algHom_ext
      intro w
      induction w using FreeMonoid.recOn with
      | one =>
        change expQ n (logRaw n (1 : FreeA2)) = (truncCon n).mkₐ ℚ (1 : FreeA2)
        rw [map_one, map_one, map_one]
      | of_mul i tl iht =>
        have hsplit : MonoidAlgebra.single (FreeMonoid.of i * tl) (1 : ℚ) =
            freeGen i * MonoidAlgebra.single tl (1 : ℚ) := by
          rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
        rw [hsplit, map_mul, map_mul, iht]
        congr 1
        have hlr : logRaw n (freeGen i) = Polynomial.aeval
            ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) 1) - 1)
            (logPoly n) := by
          simp [logRaw, freeGen]
        change expQ n (logRaw n (freeGen i)) = truncGen n i
        rw [hlr, ← Polynomial.aeval_algHom_apply, map_sub, map_one]
        have he : expQ n ((augIdealPow F2 n).ringCon.mkₐ ℚ
            (MonoidAlgebra.single (FreeGroup.of i) 1)) =
            Polynomial.aeval (truncGen n i) (expPoly n) := by
          change expRaw n (MonoidAlgebra.single (FreeGroup.of i) 1) = _
          simp [expRaw, expGroupHom, mkNilpUnit]
        rw [he, ← map_one (Polynomial.aeval (R := ℚ) (truncGen n i)), ← map_sub,
          ← Polynomial.aeval_comp]
        rw [poly_aeval_eq_of_nilp (truncGen_pow_zero n i) (log_comp_exp_sub_one_coeff n hn1),
          Polynomial.aeval_X]
    exact AlgHom.congr_fun hraw f

private lemma logQ_comp_expQ (n : ℕ) :
    (logQ n).comp (expQ n) = AlgHom.id ℚ (AugQuot F2 n) := by
  apply AlgHom.ext; intro x
  by_cases hn : n = 0
  · subst hn
    rcases (augIdealPow F2 0).ringCon.mk'_surjective x with ⟨r, rfl⟩
    rcases (augIdealPow F2 0).ringCon.mk'_surjective (logQ 0 (expQ 0 _)) with ⟨s, hs⟩
    change logQ 0 (expQ 0 ((augIdealPow F2 0).ringCon.mk' r)) = _
    simp only [AlgHom.id_apply]
    rw [← hs, ← sub_eq_zero, ← map_sub]
    exact (twoSidedIdeal_mk_eq_zero_iff (augIdealPow F2 0) _).mpr trivial
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rcases (augIdealPow F2 n).ringCon.mk'_surjective x with ⟨r, rfl⟩
    change ((logQ n).comp (expRaw n)) r = (augIdealPow F2 n).ringCon.mkₐ ℚ r
    have hraw : (logQ n).comp (expRaw n) = (augIdealPow F2 n).ringCon.mkₐ ℚ := by
      apply monoidAlgebra_algHom_ext
      intro g
      let f1 : F2 →* (AugQuot F2 n)ˣ :=
        (Units.map (logQ n).toMonoidHom).comp (expGroupHom n)
      let f2 : F2 →* (AugQuot F2 n)ˣ :=
        { toFun := fun u =>
            mkNilpUnit
              ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single u (1 : ℚ)) - 1)
              (augQuot_single_sub_one_pow F2 n u)
          map_one' := by
            apply Units.ext
            simp only [Units.val_one, mkNilpUnit, add_sub_cancel]
            rw [← MonoidAlgebra.one_def, map_one]
          map_mul' := fun u₁ u₂ => by
            apply Units.ext
            simp only [Units.val_mul, mkNilpUnit, add_sub_cancel, ← map_mul,
              MonoidAlgebra.single_mul_single, one_mul] }
      have hfeq : f1 = f2 := by
        apply FreeGroup.ext_hom
        intro i
        apply Units.ext
        simp only [f1, f2, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
          mkNilpUnit, add_sub_cancel]
        change logQ n (expGroupHom n (FreeGroup.of i)).val =
          (augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) 1)
        have hgi : (expGroupHom n (FreeGroup.of i)).val =
            Polynomial.aeval (truncGen n i) (expPoly n) := by
          simp [expGroupHom, mkNilpUnit]
        rw [hgi, ← Polynomial.aeval_algHom_apply]
        have hl : logQ n (truncGen n i) = Polynomial.aeval
            ((augIdealPow F2 n).ringCon.mkₐ ℚ (MonoidAlgebra.single (FreeGroup.of i) 1) - 1)
            (logPoly n) := by
          change logRaw n (freeGen i) = _
          simp [logRaw, freeGen]
        rw [hl, ← Polynomial.aeval_comp]
        rw [poly_aeval_eq_of_nilp (augQuot_single_sub_one_pow F2 n (FreeGroup.of i))
          (exp_comp_log_coeff n hn1), map_add, map_one, Polynomial.aeval_X, add_sub_cancel]
      have hg := congrArg (fun h : F2 →* (AugQuot F2 n)ˣ => (h g).val) hfeq
      simpa [f1, f2, expRaw, mkNilpUnit] using hg
    exact AlgHom.congr_fun hraw r

/-- Algebra isomorphism `AugQuot F2 n ≃ₐ[ℚ] TruncA2 n` via `exp_n` and `log_n`. -/
def expEquiv (n : ℕ) : AugQuot F2 n ≃ₐ[ℚ] TruncA2 n :=
  AlgEquiv.ofAlgHom (expQ n) (logQ n) (expQ_comp_logQ n) (logQ_comp_expQ n)

/-- Primitive comultiplication `FreeA2 →ₐ[ℚ] FreeA2 ⊗ FreeA2` sending `X_i ↦ X_i ⊗ 1 + 1 ⊗ X_i`. -/
def freeCoprod : FreeA2 →ₐ[ℚ] FreeA2 ⊗[ℚ] FreeA2 :=
  MonoidAlgebra.lift ℚ (FreeA2 ⊗[ℚ] FreeA2) (FreeMonoid (Fin 2))
    (FreeMonoid.lift fun i : Fin 2 =>
      freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i)

private lemma freeCoprod_single_len_zero (p q : ℕ) (w : FreeMonoid (Fin 2))
    (hw : p + q ≤ w.length) :
    Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ)
      (freeCoprod (MonoidAlgebra.single w (1 : ℚ))) = 0 := by
  have hhomog : ∀ (l : List (Fin 2)),
      freeCoprod (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℚ)) ∈
        Submodule.span ℚ { t : FreeA2 ⊗[ℚ] FreeA2 |
          ∃ u v : FreeMonoid (Fin 2), u.length + v.length = l.length ∧
            t = MonoidAlgebra.single u (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single v (1 : ℚ) } := by
    intro l
    induction l with
    | nil =>
      have h1 : MonoidAlgebra.single (FreeMonoid.ofList ([] : List (Fin 2))) (1 : ℚ) = 1 :=
        (MonoidAlgebra.one_def (R := ℚ) (M := FreeMonoid (Fin 2))).symm
      rw [h1, map_one, Algebra.TensorProduct.one_def]
      exact Submodule.subset_span ⟨1, 1, rfl, by simp [MonoidAlgebra.one_def]⟩
    | cons i tl ih =>
      have hsplit : MonoidAlgebra.single (FreeMonoid.ofList (i :: tl)) (1 : ℚ) =
          freeGen i * MonoidAlgebra.single (FreeMonoid.ofList tl) (1 : ℚ) := by
        rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]; rfl
      rw [hsplit, map_mul]
      have hgi : freeCoprod (freeGen i) =
          freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i := by
        simp [freeCoprod, freeGen]
      rw [hgi]
      let S := Submodule.span ℚ { t : FreeA2 ⊗[ℚ] FreeA2 |
        ∃ u v : FreeMonoid (Fin 2), u.length + v.length = (i :: tl).length ∧
          t = MonoidAlgebra.single u (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single v (1 : ℚ) }
      have hmul : ∀ t ∈ Submodule.span ℚ { t : FreeA2 ⊗[ℚ] FreeA2 |
          ∃ u v : FreeMonoid (Fin 2), u.length + v.length = tl.length ∧
            t = MonoidAlgebra.single u (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single v (1 : ℚ) },
          (freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i) * t ∈ S := by
        intro t ht
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
        · rintro _ ⟨u, v, huv, rfl⟩
          rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, one_mul]
          have h1 : freeGen i * MonoidAlgebra.single u (1 : ℚ) =
              MonoidAlgebra.single (FreeMonoid.of i * u) (1 : ℚ) := by
            rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
          have h2 : freeGen i * MonoidAlgebra.single v (1 : ℚ) =
              MonoidAlgebra.single (FreeMonoid.of i * v) (1 : ℚ) := by
            rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
          rw [h1, h2]
          exact S.add_mem
            (Submodule.subset_span ⟨FreeMonoid.of i * u, v, by simp; omega, rfl⟩)
            (Submodule.subset_span ⟨u, FreeMonoid.of i * v, by simp; omega, rfl⟩)
        · rw [mul_zero]; exact S.zero_mem
        · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact S.smul_mem c hx
      exact hmul _ ih
  have hmem := hhomog w.toList
  rw [FreeMonoid.ofList_toList] at hmem
  let f := Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ)
  have hker : ∀ t ∈ Submodule.span ℚ { t : FreeA2 ⊗[ℚ] FreeA2 |
      ∃ u v : FreeMonoid (Fin 2), u.length + v.length = w.toList.length ∧
        t = MonoidAlgebra.single u (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single v (1 : ℚ) },
      f t = 0 := by
    intro t ht
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨u, v, huv, rfl⟩
      change (truncCon p).mkₐ ℚ (MonoidAlgebra.single u (1 : ℚ)) ⊗ₜ[ℚ]
        (truncCon q).mkₐ ℚ (MonoidAlgebra.single v (1 : ℚ)) = 0
      by_cases hu : p ≤ u.length
      · have h0 : (truncCon p).mkₐ ℚ (MonoidAlgebra.single u (1 : ℚ)) = 0 := by
          apply trunc_ext; intro z hz
          rw [truncCoeff_mk, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          · rfl
          · intro h; subst h; omega
        rw [h0, TensorProduct.zero_tmul]
      · have hv : q ≤ v.length := by have : w.toList.length = w.length := rfl; omega
        have h0 : (truncCon q).mkₐ ℚ (MonoidAlgebra.single v (1 : ℚ)) = 0 := by
          apply trunc_ext; intro z hz
          rw [truncCoeff_mk, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          · rfl
          · intro h; subst h; omega
        rw [h0, TensorProduct.tmul_zero]
    · exact map_zero f
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]
  exact hker _ hmem

private lemma expQ_coprod_eq (p q : ℕ) (r : MonoidAlgebra ℚ F2) (s : FreeA2)
    (hs : (truncCon (p + q)).mkₐ ℚ s =
      expQ (p + q) ((augIdealPow F2 (p + q)).ringCon.mkₐ ℚ r)) :
    Algebra.TensorProduct.map (expQ p) (expQ q)
      (tensorQuotToProd F2 p q (tensorCoprodHom F2 p q r)) =
    Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ) (freeCoprod s) := by
  let fT : FreeA2 →ₐ[ℚ] TruncA2 p ⊗[ℚ] TruncA2 q :=
    (Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ)).comp freeCoprod
  have hfT_ker : ∀ a b, truncCon (p + q) a b → fT a = fT b := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub fT]
    set d := a - b
    rw [monoidAlgebra_eq_sum_single d, map_sum]
    apply Finset.sum_eq_zero; intro w hw
    rw [map_smul]
    have hge : p + q ≤ w.length := by
      by_contra hlt
      have h0 : d.coeff w = 0 := by simp [d, hab w (Nat.lt_of_not_le hlt)]
      exact (Finsupp.mem_support_iff.mp hw) h0
    rw [show fT (MonoidAlgebra.single w 1) = 0 from freeCoprod_single_len_zero p q w hge, smul_zero]
  let fTQ : TruncA2 (p + q) →ₐ[ℚ] TruncA2 p ⊗[ℚ] TruncA2 q :=
    ringConLiftAlgHom (truncCon (p + q)) fT hfT_ker
  have hRHS : fTQ (expQ (p + q) ((augIdealPow F2 (p + q)).ringCon.mkₐ ℚ r)) = fT s := by
    rw [← hs]
    exact ringConLiftAlgHom_mk (truncCon (p + q)) fT hfT_ker s
  change _ = fT s
  rw [← hRHS]
  have hhom : ((Algebra.TensorProduct.map (expQ p) (expQ q)).comp
      (tensorQuotToProd F2 p q)).comp (tensorCoprodHom F2 p q) =
      fTQ.comp (expRaw (p + q)) := by
    apply AlgHom.ext; intro t
    rw [monoidAlgebra_eq_sum_single t, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul]
    congr 1
    let g1 : F2 →* (TruncA2 p ⊗[ℚ] TruncA2 q)ˣ :=
      (Units.map (Algebra.TensorProduct.map (expQ p) (expQ q)).toMonoidHom).comp
        ((Units.map (tensorQuotToProd F2 p q).toMonoidHom).comp
          ((Units.map (tensorCoprodHom F2 p q).toMonoidHom).comp
            { toFun := fun u =>
                { val := MonoidAlgebra.single u (1 : ℚ)
                  inv := MonoidAlgebra.single u⁻¹ (1 : ℚ)
                  val_inv := by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
                    ← MonoidAlgebra.one_def]
                  inv_val := by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
                    ← MonoidAlgebra.one_def] }
              map_one' := by
                apply Units.ext
                change MonoidAlgebra.single (1 : F2) (1 : ℚ) = 1
                rw [← MonoidAlgebra.one_def]
              map_mul' := fun u₁ u₂ => by
                apply Units.ext; simp [MonoidAlgebra.single_mul_single] }))
    let g2 : F2 →* (TruncA2 p ⊗[ℚ] TruncA2 q)ˣ :=
      (Units.map fTQ.toMonoidHom).comp (expGroupHom (p + q))
    have hgeq : g1 = g2 := by
      apply FreeGroup.ext_hom
      intro i
      apply Units.ext
      have hcop : coprodHom F2 (MonoidAlgebra.single (FreeGroup.of i) (1 : ℚ)) =
          MonoidAlgebra.single (FreeGroup.of i) (1 : ℚ) ⊗ₜ[ℚ]
            MonoidAlgebra.single (FreeGroup.of i) (1 : ℚ) := by
        simp [coprodHom]
      change Algebra.TensorProduct.map (expQ p) (expQ q)
          (tensorQuotToProd F2 p q ((tensorFilter F2 p q).ringCon.mkₐ ℚ
            (coprodHom F2 (MonoidAlgebra.single (FreeGroup.of i) (1 : ℚ))))) =
        fTQ (expGroupHom (p + q) (FreeGroup.of i)).val
      rw [hcop, tensorQuotToProd_mk, Algebra.TensorProduct.map_tmul]
      have he : ∀ m : ℕ, expQ m ((augIdealPow F2 m).ringCon.mkₐ ℚ
          (MonoidAlgebra.single (FreeGroup.of i) 1)) =
          Polynomial.aeval (truncGen m i) (expPoly m) := fun m => by
        change expRaw m (MonoidAlgebra.single (FreeGroup.of i) 1) = _
        simp [expRaw, expGroupHom, mkNilpUnit]
      have hgi : (expGroupHom (p + q) (FreeGroup.of i)).val =
          Polynomial.aeval (truncGen (p + q) i) (expPoly (p + q)) := by
        simp [expGroupHom, mkNilpUnit]
      rw [he p, he q, hgi, ← Polynomial.aeval_algHom_apply]
      have hfgen : fTQ (truncGen (p + q) i) =
          truncGen p i ⊗ₜ[ℚ] (1 : TruncA2 q) + (1 : TruncA2 p) ⊗ₜ[ℚ] truncGen q i := by
        change fT (freeGen i) = _
        simp [fT, freeCoprod, freeGen, truncGen]
      rw [hfgen]
      have hcomm : Commute (truncGen p i ⊗ₜ[ℚ] (1 : TruncA2 q))
          ((1 : TruncA2 p) ⊗ₜ[ℚ] truncGen q i) := by
        change _ * _ = _ * _
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, one_mul, mul_one]
      have hp0 : (truncGen p i ⊗ₜ[ℚ] (1 : TruncA2 q)) ^ p = 0 := by
        have hpow : (truncGen p i ⊗ₜ[ℚ] (1 : TruncA2 q)) ^ p =
            (truncGen p i ^ p) ⊗ₜ[ℚ] (1 : TruncA2 q) := by
          change (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := TruncA2 p)
            (B := TruncA2 q) (truncGen p i)) ^ p = _
          rw [← map_pow]; rfl
        rw [hpow, truncGen_pow_zero, TensorProduct.zero_tmul]
      have hq0 : ((1 : TruncA2 p) ⊗ₜ[ℚ] truncGen q i) ^ q = 0 := by
        have hpow : ((1 : TruncA2 p) ⊗ₜ[ℚ] truncGen q i) ^ q =
            (1 : TruncA2 p) ⊗ₜ[ℚ] (truncGen q i ^ q) := by
          change (Algebra.TensorProduct.includeRight (R := ℚ) (A := TruncA2 p)
            (B := TruncA2 q) (truncGen q i)) ^ q = _
          rw [← map_pow]; rfl
        rw [hpow, truncGen_pow_zero, TensorProduct.tmul_zero]
      rw [aeval_expPoly_add hcomm hp0 hq0]
      have hL : Polynomial.aeval (truncGen p i ⊗ₜ[ℚ] (1 : TruncA2 q)) (expPoly p) =
          Polynomial.aeval (truncGen p i) (expPoly p) ⊗ₜ[ℚ] (1 : TruncA2 q) := by
        change Polynomial.aeval (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
          (A := TruncA2 p) (B := TruncA2 q) (truncGen p i)) (expPoly p) = _
        rw [Polynomial.aeval_algHom_apply]; rfl
      have hR : Polynomial.aeval ((1 : TruncA2 p) ⊗ₜ[ℚ] truncGen q i) (expPoly q) =
          (1 : TruncA2 p) ⊗ₜ[ℚ] Polynomial.aeval (truncGen q i) (expPoly q) := by
        change Polynomial.aeval (Algebra.TensorProduct.includeRight (R := ℚ)
          (A := TruncA2 p) (B := TruncA2 q) (truncGen q i)) (expPoly q) = _
        rw [Polynomial.aeval_algHom_apply]; rfl
      rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hg := congrArg (fun h : F2 →* (TruncA2 p ⊗[ℚ] TruncA2 q)ˣ => (h g).val) hgeq
    simpa [g1, g2, expRaw, tensorCoprodHom, coprodHom, tensorQuotToProd, ringConLiftAlgHom_mk]
      using hg
  exact AlgHom.congr_fun hhom r

/-! #### D4: Dynkin-Specht-Wever and `MalcevLie F2 ≃ₗ⁅ℚ⁆ CompletedLie FL2` -/

instance instLieRingFreeA2 : LieRing FreeA2 := LieRing.ofAssociativeRing

/-- Quotient projection `L →ₗ⁅ℚ⁆ L ⧸ I` as a `LieHom`. -/
def lieQuotMkHom {L : Type*} [LieRing L] [LieAlgebra ℚ L] (I : LieIdeal ℚ L) :
    L →ₗ⁅ℚ⁆ (L ⧸ I) where
  toFun := LieSubmodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

private lemma lieQuotLift_map_lie {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (I : LieIdeal ℚ L₁) (f : L₁ →ₗ⁅ℚ⁆ L₂) (hf : I ≤ f.ker)
    {x y : L₁ ⧸ I} :
    Submodule.liftQ I.toSubmodule f.toLinearMap
        (fun _ hz => LinearMap.mem_ker.mpr (hf hz)) ⁅x, y⁆ =
      ⁅Submodule.liftQ I.toSubmodule f.toLinearMap
          (fun _ hz => LinearMap.mem_ker.mpr (hf hz)) x,
       Submodule.liftQ I.toSubmodule f.toLinearMap
          (fun _ hz => LinearMap.mem_ker.mpr (hf hz)) y⁆ := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      exact f.map_lie'

/-- Universal property of Lie algebra quotients `L₁ ⧸ I →ₗ⁅ℚ⁆ L₂`. -/
def lieQuotLift {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁] [LieRing L₂] [LieAlgebra ℚ L₂]
    (I : LieIdeal ℚ L₁) (f : L₁ →ₗ⁅ℚ⁆ L₂) (hf : I ≤ f.ker) : (L₁ ⧸ I) →ₗ⁅ℚ⁆ L₂ :=
  { Submodule.liftQ I.toSubmodule f.toLinearMap
      (fun _ hx => LinearMap.mem_ker.mpr (hf hx)) with
    map_lie' := lieQuotLift_map_lie I f hf }

/-- Canonical Lie embedding `FL2 →ₗ⁅ℚ⁆ FreeA2` sending `of i ↦ X_i`. -/
def lieToFreeA2 : FL2 →ₗ⁅ℚ⁆ FreeA2 :=
  FreeLieAlgebra.lift ℚ freeGen

private lemma lieToFreeA2_of (i : Fin 2) :
    lieToFreeA2 (FreeLieAlgebra.of ℚ i) = freeGen i := by
  simp [lieToFreeA2]

/-- Right-nested Dynkin bracketing of a word in `Fin 2`. -/
def betaList : List (Fin 2) → FL2
  | [] => 0
  | [i] => FreeLieAlgebra.of ℚ i
  | i :: j :: tl => ⁅FreeLieAlgebra.of ℚ i, betaList (j :: tl)⁆

/-- Dynkin bracketing linear map `β : FreeA2 →ₗ[ℚ] FL2`. -/
def betaMap : FreeA2 →ₗ[ℚ] FL2 where
  toFun f := (Finsupp.linearCombination ℚ (fun w : FreeMonoid (Fin 2) => betaList w.toList)) f.coeff
  map_add' f g := map_add _ f.coeff g.coeff
  map_smul' c f := map_smul _ c f.coeff

private lemma betaMap_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    betaMap (MonoidAlgebra.single w c) = c • betaList w.toList := by
  change (Finsupp.linearCombination ℚ _) (Finsupp.single w c) = _
  exact Finsupp.linearCombination_single _ c w

/-- Degree-`d` homogeneous subspace of `FL2`. -/
def FL2Homog (d : ℕ) : Submodule ℚ FL2 :=
  Submodule.span ℚ { x | ∃ L : List (Fin 2), L.length = d ∧ x = betaList L }

private lemma freeA2Homog_add_mem (d : ℕ) {f g : FreeA2}
    (hf : ∀ w : FreeMonoid (Fin 2), w.length ≠ d → f.coeff w = 0)
    (hg : ∀ w : FreeMonoid (Fin 2), w.length ≠ d → g.coeff w = 0)
    (w : FreeMonoid (Fin 2)) (hw : w.length ≠ d) : (f + g).coeff w = 0 := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hf w hw, hg w hw, add_zero]

private lemma freeA2Homog_smul_mem (d : ℕ) (c : ℚ) {f : FreeA2}
    (hf : ∀ w : FreeMonoid (Fin 2), w.length ≠ d → f.coeff w = 0)
    (w : FreeMonoid (Fin 2)) (hw : w.length ≠ d) : (c • f).coeff w = 0 := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf w hw, smul_zero]

/-- Degree-`d` homogeneous subspace of `FreeA2`. -/
def FreeA2Homog (d : ℕ) : Submodule ℚ FreeA2 where
  carrier := { f | ∀ w : FreeMonoid (Fin 2), w.length ≠ d → f.coeff w = 0 }
  add_mem' := freeA2Homog_add_mem d
  zero_mem' _ _ := rfl
  smul_mem' c _ := freeA2Homog_smul_mem d c

private lemma freeA2Proj_map_add (d : ℕ) (f g : FreeA2) :
    (∑ w : Fin d → Fin 2, (f + g).coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)) =
    (∑ w : Fin d → Fin 2, f.coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)) +
    (∑ w : Fin d → Fin 2, g.coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private lemma freeA2Proj_map_smul (d : ℕ) (c : ℚ) (f : FreeA2) :
    (∑ w : Fin d → Fin 2, (c • f).coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)) =
    c • (∑ w : Fin d → Fin 2, f.coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

/-- Homogeneous degree-`d` projection on `FreeA2`. -/
def freeA2Proj (d : ℕ) : FreeA2 →ₗ[ℚ] FreeA2 where
  toFun f := ∑ w : Fin d → Fin 2, f.coeff (FreeMonoid.ofList (List.ofFn w)) •
    MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)
  map_add' := freeA2Proj_map_add d
  map_smul' := freeA2Proj_map_smul d

private lemma freeMonoid_length_ofList_ofFn {d : ℕ} (w : Fin d → Fin 2) :
    (FreeMonoid.ofList (List.ofFn w)).length = d := List.length_ofFn

private lemma freeA2Proj_apply (d : ℕ) (f : FreeA2) :
    freeA2Proj d f = ∑ w : Fin d → Fin 2, f.coeff (FreeMonoid.ofList (List.ofFn w)) •
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ) := rfl

private lemma freeA2Proj_coeff (d : ℕ) (f : FreeA2) (z : FreeMonoid (Fin 2)) :
    (freeA2Proj d f).coeff z = if z.length = d then f.coeff z else 0 := by
  have hsum : ∀ (s : Finset (Fin d → Fin 2)) (F : (Fin d → Fin 2) → FreeA2),
      (∑ w ∈ s, F w).coeff z = ∑ w ∈ s, (F w).coeff z := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [freeA2Proj_apply, hsum]
  by_cases hz : z.length = d
  · rw [if_pos hz]
    let w0 : Fin d → Fin 2 := fun i =>
      z.toList.get ⟨i.val, by have : z.toList.length = z.length := rfl; omega⟩
    have hw0 : FreeMonoid.ofList (List.ofFn w0) = z := by
      apply FreeMonoid.toList.injective
      rw [FreeMonoid.toList_ofList]
      apply List.ext_getElem
      · simp; exact hz.symm
      · intro i h1 h2; simp [w0]
    rw [Finset.sum_eq_single w0]
    · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, hw0, if_pos rfl, smul_eq_mul, mul_one]
    · intro w _ hne
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg, smul_zero]
      intro heq
      apply hne
      have hl : List.ofFn w = List.ofFn w0 := by
        have := congrArg FreeMonoid.toList (heq.trans hw0.symm)
        simpa using this
      exact List.ofFn_injective hl
    · intro h; exact (h (Finset.mem_univ w0)).elim
  · rw [if_neg hz]
    apply Finset.sum_eq_zero; intro w _
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg, smul_zero]
    intro heq
    have := congrArg FreeMonoid.length heq
    rw [freeMonoid_length_ofList_ofFn] at this
    exact hz this.symm

private lemma freeA2Proj_mem_homog (d : ℕ) (f : FreeA2) : freeA2Proj d f ∈ FreeA2Homog d := by
  intro w hw
  rw [freeA2Proj_coeff, if_neg hw]

private lemma freeA2Proj_eq_self_of_homog {d : ℕ} {f : FreeA2} (hf : f ∈ FreeA2Homog d) :
    freeA2Proj d f = f := by
  apply MonoidAlgebra.ext
  ext w
  rw [freeA2Proj_coeff]
  by_cases hw : w.length = d
  · rw [if_pos hw]
  · rw [if_neg hw, (hf w hw).symm]

private lemma betaMap_mem_FL2Homog {d : ℕ} {f : FreeA2} (hf : f ∈ FreeA2Homog d) :
    betaMap f ∈ FL2Homog d := by
  rw [← freeA2Proj_eq_self_of_homog hf]
  change betaMap (∑ w : Fin d → Fin 2, _) ∈ FL2Homog d
  rw [map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [map_smul, betaMap_single, one_smul]
  exact (FL2Homog d).smul_mem _ (Submodule.subset_span ⟨List.ofFn w, List.length_ofFn, rfl⟩)

private lemma lie_FL2Homog {p q : ℕ} {x y : FL2}
    (hx : x ∈ FL2Homog p) (hy : y ∈ FL2Homog q) : ⁅x, y⁆ ∈ FL2Homog (p + q) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨L₁, hL₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨L₂, hL₂, rfl⟩
      subst hL₁ hL₂
      clear hx hy
      induction L₁ generalizing L₂ with
      | nil =>
        simp only [betaList, zero_lie]
        exact (FL2Homog _).zero_mem
      | cons i tl ih =>
        cases tl with
        | nil =>
          cases L₂ with
          | nil =>
            simp only [betaList, lie_zero]
            exact (FL2Homog _).zero_mem
          | cons j tl₂ =>
            change betaList (i :: j :: tl₂) ∈ FL2Homog (1 + (j :: tl₂).length)
            exact Submodule.subset_span ⟨i :: j :: tl₂, by simp; omega, rfl⟩
        | cons j tl₁ =>
          change ⁅⁅FreeLieAlgebra.of ℚ i, betaList (j :: tl₁)⁆, betaList L₂⁆ ∈
            FL2Homog ((i :: j :: tl₁).length + L₂.length)
          have hjac : ⁅⁅FreeLieAlgebra.of ℚ i, betaList (j :: tl₁)⁆, betaList L₂⁆ =
              ⁅FreeLieAlgebra.of ℚ i, ⁅betaList (j :: tl₁), betaList L₂⁆⁆ -
              ⁅betaList (j :: tl₁), ⁅FreeLieAlgebra.of ℚ i, betaList L₂⁆⁆ :=
            eq_sub_of_add_eq
              (leibniz_lie (FreeLieAlgebra.of ℚ i) (betaList (j :: tl₁)) (betaList L₂)).symm
          rw [hjac]
          have h1 : ⁅betaList (j :: tl₁), betaList L₂⁆ ∈
              FL2Homog ((j :: tl₁).length + L₂.length) := ih L₂
          have hstep1 : ⁅FreeLieAlgebra.of ℚ i, ⁅betaList (j :: tl₁), betaList L₂⁆⁆ ∈
              FL2Homog ((i :: j :: tl₁).length + L₂.length) := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
            · rintro _ ⟨M, hM, rfl⟩
              cases M with
              | nil => simp only [betaList, lie_zero]; exact (FL2Homog _).zero_mem
              | cons a as =>
                exact Submodule.subset_span ⟨i :: a :: as, by simp at hM ⊢; omega, rfl⟩
            · rw [lie_zero]; exact (FL2Homog _).zero_mem
            · intro u v _ _ hu hv; rw [lie_add]; exact (FL2Homog _).add_mem hu hv
            · intro c u _ hu; rw [lie_smul]; exact (FL2Homog _).smul_mem c hu
          have hstep2 : ⁅betaList (j :: tl₁), ⁅FreeLieAlgebra.of ℚ i, betaList L₂⁆⁆ ∈
              FL2Homog ((i :: j :: tl₁).length + L₂.length) := by
            cases L₂ with
            | nil => simp only [betaList, lie_zero]; exact (FL2Homog _).zero_mem
            | cons a as =>
              have h := ih (i :: a :: as)
              have hidx : (j :: tl₁).length + (i :: a :: as).length =
                  (i :: j :: tl₁).length + (a :: as).length := by simp; omega
              rw [hidx] at h
              exact h
          exact (FL2Homog _).sub_mem hstep1 hstep2
    · rw [lie_zero]; exact (FL2Homog _).zero_mem
    · intro u v _ _ hu hv; rw [lie_add]; exact (FL2Homog _).add_mem hu hv
    · intro c u _ hu; rw [lie_smul]; exact (FL2Homog _).smul_mem c hu
  · rw [zero_lie]; exact (FL2Homog _).zero_mem
  · intro u v _ _ hu hv; rw [add_lie]; exact (FL2Homog _).add_mem hu hv
  · intro c u _ hu; rw [smul_lie]; exact (FL2Homog _).smul_mem c hu

private lemma freeA2Homog_mul {p q : ℕ} {f g : FreeA2}
    (hf : f ∈ FreeA2Homog p) (hg : g ∈ FreeA2Homog q) :
    f * g ∈ FreeA2Homog (p + q) := by
  intro w hw
  rw [freeA2_mul_apply]
  apply Finset.sum_eq_zero; intro i hi
  have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hip : i = p
  · subst hip
    have hd : (FreeMonoid.ofList (w.toList.drop i)).length ≠ q := by
      show (w.toList.drop i).length ≠ q
      have hwl : w.toList.length = w.length := rfl
      rw [List.length_drop, hwl]; omega
    rw [hg _ hd, mul_zero]
  · have ht : (FreeMonoid.ofList (w.toList.take i)).length ≠ p := by
      show (w.toList.take i).length ≠ p
      rw [List.length_take_of_le hle]; exact hip
    rw [hf _ ht, zero_mul]

private lemma lieToFreeA2_homog {d : ℕ} {u : FL2} (hu : u ∈ FL2Homog d) :
    lieToFreeA2 u ∈ FreeA2Homog d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨L, hL, rfl⟩
    subst hL
    clear hu
    induction L with
    | nil => simp only [betaList, map_zero]; exact (FreeA2Homog 0).zero_mem
    | cons i tl ih =>
      cases tl with
      | nil =>
        simp only [betaList, List.length_singleton, lieToFreeA2_of]
        intro w hw
        simp only [freeGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [if_neg]
        intro h; subst h; exact hw rfl
      | cons j tl' =>
        change lieToFreeA2 ⁅FreeLieAlgebra.of ℚ i, betaList (j :: tl')⁆ ∈
          FreeA2Homog ((i :: j :: tl').length)
        rw [LieHom.map_lie, lieToFreeA2_of]
        change freeGen i * lieToFreeA2 (betaList (j :: tl')) -
          lieToFreeA2 (betaList (j :: tl')) * freeGen i ∈ FreeA2Homog ((i :: j :: tl').length)
        have hfg : freeGen i ∈ FreeA2Homog 1 := by
          intro w hw
          simp only [freeGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [if_neg]
          intro h; subst h; exact hw rfl
        have h1 := freeA2Homog_mul hfg ih
        have h2 := freeA2Homog_mul ih hfg
        have hi1 : 1 + (j :: tl').length = (i :: j :: tl').length := by simp; omega
        have hi2 : (j :: tl').length + 1 = (i :: j :: tl').length := by simp
        rw [hi1] at h1; rw [hi2] at h2
        exact (FreeA2Homog _).sub_mem h1 h2
  · rw [map_zero]; exact (FreeA2Homog d).zero_mem
  · intro x y _ _ hx hy; rw [map_add]; exact (FreeA2Homog d).add_mem hx hy
  · intro c x _ hx; rw [map_smul]; exact (FreeA2Homog d).smul_mem c hx

/-- Adjoint representation `FreeA2 →ₐ[ℚ] Module.End ℚ FL2` sending `X_i ↦ ad(of i)`. -/
def adRep : FreeA2 →ₐ[ℚ] Module.End ℚ FL2 :=
  MonoidAlgebra.lift ℚ (Module.End ℚ FL2) (FreeMonoid (Fin 2))
    (FreeMonoid.lift fun i : Fin 2 => LieAlgebra.ad ℚ FL2 (FreeLieAlgebra.of ℚ i))

private lemma betaMap_mul_eq_adRep (r s : FreeA2) (hs : s.coeff 1 = 0) :
    betaMap (r * s) = adRep r (betaMap s) := by
  have hsingle : ∀ (u v : FreeMonoid (Fin 2)), v ≠ 1 →
      betaMap (MonoidAlgebra.single u (1 : ℚ) * MonoidAlgebra.single v (1 : ℚ)) =
      adRep (MonoidAlgebra.single u (1 : ℚ)) (betaMap (MonoidAlgebra.single v (1 : ℚ))) := by
    intro u v hv
    induction u using FreeMonoid.recOn with
    | one =>
      rw [← MonoidAlgebra.one_def, one_mul, map_one]; rfl
    | of_mul i tl ihu =>
      have hsplit : MonoidAlgebra.single (FreeMonoid.of i * tl) (1 : ℚ) =
          freeGen i * MonoidAlgebra.single tl (1 : ℚ) := by
        rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
      rw [hsplit, mul_assoc, map_mul adRep, Module.End.mul_apply]
      have htl_v : MonoidAlgebra.single tl (1 : ℚ) * MonoidAlgebra.single v (1 : ℚ) =
          MonoidAlgebra.single (tl * v) (1 : ℚ) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [htl_v, ← ihu, ← htl_v, MonoidAlgebra.single_mul_single, one_mul,
        freeGen, MonoidAlgebra.single_mul_single, one_mul, betaMap_single, betaMap_single,
        one_smul, one_smul]
      have hne : (tl * v).toList ≠ [] := by
        intro h
        have hv0 : v.toList = [] := by
          have : tl.toList ++ v.toList = [] := h
          exact (List.append_eq_nil_iff.mp this).2
        exact hv (FreeMonoid.toList.injective hv0)
      cases htv : (tl * v).toList with
      | nil => exact (hne htv).elim
      | cons j rest =>
        have hcons : (FreeMonoid.of i * (tl * v)).toList = i :: j :: rest := by
          change [i] ++ (tl * v).toList = _; rw [htv]; rfl
        rw [hcons]
        change ⁅FreeLieAlgebra.of ℚ i, betaList (j :: rest)⁆ =
          adRep (MonoidAlgebra.single (FreeMonoid.of i) 1) (betaList (j :: rest))
        simp [adRep]
  conv_lhs => rw [monoidAlgebra_eq_sum_single r, monoidAlgebra_eq_sum_single s]
  conv_rhs => rw [monoidAlgebra_eq_sum_single r, monoidAlgebra_eq_sum_single s]
  rw [Finset.sum_mul, map_sum, map_sum adRep, LinearMap.sum_apply]
  simp_rw [Finset.mul_sum, map_sum betaMap, map_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  have hv1 : v ≠ 1 := fun h => (Finsupp.mem_support_iff.mp hv) (h ▸ hs)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
    LinearMap.smul_apply, map_smul, hsingle u v hv1]

private lemma adRep_lieToFreeA2 (v : FL2) :
    adRep (lieToFreeA2 v) = LieAlgebra.ad ℚ FL2 v := by
  let : LieRing (Module.End ℚ FL2) := LieRing.ofAssociativeRing
  let φ₁ : FL2 →ₗ⁅ℚ⁆ Module.End ℚ FL2 :=
    { toFun := fun x => adRep (lieToFreeA2 x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [map_smul, map_smul]; rfl
      map_lie' := fun {x y} => by
        rw [LieHom.map_lie]
        change adRep (lieToFreeA2 x * lieToFreeA2 y - lieToFreeA2 y * lieToFreeA2 x) =
          adRep (lieToFreeA2 x) * adRep (lieToFreeA2 y) -
            adRep (lieToFreeA2 y) * adRep (lieToFreeA2 x)
        rw [map_sub, map_mul, map_mul] }
  have heq : φ₁ = LieAlgebra.ad ℚ FL2 := by
    apply (FreeLieAlgebra.lift ℚ).symm.injective
    funext i
    simp [φ₁, lieToFreeA2, adRep, freeGen]
  exact congrArg (fun g : FL2 →ₗ⁅ℚ⁆ Module.End ℚ FL2 => g v) heq

private lemma betaMap_lieToFreeA2_homog {d : ℕ} {u : FL2} (hu : u ∈ FL2Homog d) :
    betaMap (lieToFreeA2 u) = (d : ℚ) • u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨L, hL, rfl⟩
    subst hL
    clear hu
    induction L with
    | nil => simp [betaList]
    | cons i tl ih =>
      cases tl with
      | nil =>
        simp only [betaList, List.length_singleton, Nat.cast_one, lieToFreeA2_of]
        rw [freeGen, betaMap_single, one_smul, one_smul]; rfl
      | cons j tl' =>
        set v := betaList (j :: tl')
        have hv_hom : v ∈ FL2Homog (j :: tl').length :=
          Submodule.subset_span ⟨j :: tl', rfl, rfl⟩
        have hv_c1 : (lieToFreeA2 v).coeff 1 = 0 :=
          lieToFreeA2_homog hv_hom 1 (by show 0 ≠ (j :: tl').length; simp)
        have hfg_c1 : (freeGen i).coeff 1 = 0 := by
          simp only [freeGen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [if_neg]
          intro h; have := congrArg FreeMonoid.length h; simp at this
        change betaMap (lieToFreeA2 ⁅FreeLieAlgebra.of ℚ i, v⁆) =
          ((i :: j :: tl').length : ℚ) • ⁅FreeLieAlgebra.of ℚ i, v⁆
        rw [LieHom.map_lie, lieToFreeA2_of]
        change betaMap (freeGen i * lieToFreeA2 v - lieToFreeA2 v * freeGen i) = _
        rw [map_sub, betaMap_mul_eq_adRep _ _ hv_c1, betaMap_mul_eq_adRep _ _ hfg_c1,
          ih, adRep_lieToFreeA2]
        have h1 : adRep (freeGen i) (((j :: tl').length : ℚ) • v) =
            ((j :: tl').length : ℚ) • ⁅FreeLieAlgebra.of ℚ i, v⁆ := by
          rw [map_smul]; simp [adRep, freeGen]
        have h2 : LieAlgebra.ad ℚ FL2 v (betaMap (freeGen i)) =
            - ⁅FreeLieAlgebra.of ℚ i, v⁆ := by
          have hb : betaMap (freeGen i) = FreeLieAlgebra.of ℚ i := by
            rw [freeGen, betaMap_single, one_smul]; rfl
          rw [hb, LieAlgebra.ad_apply, ← lie_skew]
        rw [h1, h2, sub_neg_eq_add]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, smul_add]
  · intro c x _ hx; rw [map_smul, map_smul, hx, smul_comm]

/-- Antipode `S(w) = (-1)^|w| w^rev` on `FreeA2`. -/
def freeAntipode : FreeA2 →ₗ[ℚ] FreeA2 where
  toFun f := (Finsupp.linearCombination ℚ fun w : FreeMonoid (Fin 2) =>
    (-1 : ℚ) ^ w.length • MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) (1 : ℚ))
      f.coeff
  map_add' f g := map_add _ f.coeff g.coeff
  map_smul' c f := map_smul _ c f.coeff

/-- Degree derivation `D(w) = |w| • w` on `FreeA2`. -/
def freeDegMap : FreeA2 →ₗ[ℚ] FreeA2 where
  toFun f := (Finsupp.linearCombination ℚ fun w : FreeMonoid (Fin 2) =>
    (w.length : ℚ) • MonoidAlgebra.single w (1 : ℚ)) f.coeff
  map_add' f g := map_add _ f.coeff g.coeff
  map_smul' c f := map_smul _ c f.coeff

private lemma freeAntipode_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    freeAntipode (MonoidAlgebra.single w c) =
      (c * (-1 : ℚ) ^ w.length) •
        MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) (1 : ℚ) := by
  change (Finsupp.linearCombination ℚ _) (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single, mul_smul]

private lemma freeDegMap_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    freeDegMap (MonoidAlgebra.single w c) =
      (c * (w.length : ℚ)) • MonoidAlgebra.single w (1 : ℚ) := by
  change (Finsupp.linearCombination ℚ _) (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single, mul_smul]

private lemma freeAntipode_mul_single (i : Fin 2) (v : FreeA2) :
    freeAntipode (freeGen i * v) = - (freeAntipode v * freeGen i) := by
  rw [monoidAlgebra_eq_sum_single v, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.smul_mul_assoc, ← smul_neg]
  congr 1
  rw [freeGen, MonoidAlgebra.single_mul_single, one_mul, freeAntipode_single, freeAntipode_single,
    one_mul, one_mul, Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
  have hrev : FreeMonoid.ofList (FreeMonoid.of i * w).toList.reverse =
      FreeMonoid.ofList w.toList.reverse * FreeMonoid.of i := by
    apply FreeMonoid.toList.injective
    change ([i] ++ w.toList).reverse = w.toList.reverse ++ [i]
    simp
  have hlen : (FreeMonoid.of i * w).length = w.length + 1 := by simp; omega
  rw [hrev, hlen, pow_succ, mul_neg_one, neg_smul]

private lemma freeDegMap_mul_single (i : Fin 2) (u : FreeA2) :
    freeDegMap (freeGen i * u) = freeGen i * u + freeGen i * freeDegMap u := by
  rw [monoidAlgebra_eq_sum_single u, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm, ← smul_add]
  congr 1
  rw [freeGen, MonoidAlgebra.single_mul_single, one_mul, freeDegMap_single, freeDegMap_single,
    one_mul, one_mul, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
  have hlen : (FreeMonoid.of i * w).length = 1 + w.length := by simp
  rw [hlen, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Convolution `m ∘ (id ⊗ S) : FreeA2 ⊗ FreeA2 →ₗ[ℚ] FreeA2`. -/
def convIdS : FreeA2 ⊗[ℚ] FreeA2 →ₗ[ℚ] FreeA2 :=
  (LinearMap.mul' ℚ FreeA2).comp (TensorProduct.map LinearMap.id freeAntipode)

/-- Convolution `m ∘ (D ⊗ S) : FreeA2 ⊗ FreeA2 →ₗ[ℚ] FreeA2`. -/
def convDS : FreeA2 ⊗[ℚ] FreeA2 →ₗ[ℚ] FreeA2 :=
  (LinearMap.mul' ℚ FreeA2).comp (TensorProduct.map freeDegMap freeAntipode)

private lemma convIdS_freeCoprod_single (w : FreeMonoid (Fin 2)) (hw : 0 < w.length) :
    convIdS (freeCoprod (MonoidAlgebra.single w (1 : ℚ))) = 0 := by
  have hstep : ∀ (i : Fin 2) (t : FreeA2 ⊗[ℚ] FreeA2),
      convIdS ((freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i) * t) =
      freeGen i * convIdS t - convIdS t * freeGen i := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, map_add]
      change (freeGen i * u) * freeAntipode v + u * freeAntipode (freeGen i * v) =
        freeGen i * (u * freeAntipode v) - (u * freeAntipode v) * freeGen i
      rw [freeAntipode_mul_single, mul_neg, mul_assoc, mul_assoc, sub_eq_add_neg]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add, add_mul]; abel
  induction w using FreeMonoid.recOn with
  | one => simp at hw
  | of_mul i tl iht =>
    have hsplit : MonoidAlgebra.single (FreeMonoid.of i * tl) (1 : ℚ) =
        freeGen i * MonoidAlgebra.single tl (1 : ℚ) := by
      rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
    rw [hsplit, map_mul]
    have hgi : freeCoprod (freeGen i) =
        freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i := by
      simp [freeCoprod, freeGen]
    rw [hgi, hstep]
    by_cases htl : tl.length = 0
    · have htl1 : tl = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero htl)
      subst htl1
      rw [← MonoidAlgebra.one_def, map_one, Algebra.TensorProduct.one_def]
      have h1 : convIdS ((1 : FreeA2) ⊗ₜ[ℚ] (1 : FreeA2)) = 1 := by
        change (1 : FreeA2) * freeAntipode 1 = 1
        rw [MonoidAlgebra.one_def, freeAntipode_single]
        simp
      rw [h1, mul_one, one_mul, sub_self]
    · rw [iht (Nat.pos_of_ne_zero htl), mul_zero, zero_mul, sub_self]

private lemma convDS_freeCoprod_eq (f : FreeA2) :
    convDS (freeCoprod f) = lieToFreeA2 (betaMap f) := by
  have hstep : ∀ (i : Fin 2) (t : FreeA2 ⊗[ℚ] FreeA2),
      convDS ((freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i) * t) =
      freeGen i * convIdS t + (freeGen i * convDS t - convDS t * freeGen i) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, map_add]
      change freeDegMap (freeGen i * u) * freeAntipode v +
          freeDegMap u * freeAntipode (freeGen i * v) =
        freeGen i * (u * freeAntipode v) +
          (freeGen i * (freeDegMap u * freeAntipode v) -
            (freeDegMap u * freeAntipode v) * freeGen i)
      rw [freeDegMap_mul_single, freeAntipode_mul_single, add_mul, mul_neg, mul_assoc,
        mul_assoc, mul_assoc]
      abel
    | add t₁ t₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, map_add, map_add, mul_add, mul_add, add_mul]; abel
  have hsingle : ∀ w : FreeMonoid (Fin 2),
      convDS (freeCoprod (MonoidAlgebra.single w (1 : ℚ))) =
      lieToFreeA2 (betaList w.toList) := by
    intro w
    induction w using FreeMonoid.recOn with
    | one =>
      rw [← MonoidAlgebra.one_def, map_one, Algebra.TensorProduct.one_def]
      change freeDegMap 1 * freeAntipode 1 = lieToFreeA2 0
      rw [MonoidAlgebra.one_def, freeDegMap_single]
      simp
    | of_mul i tl iht =>
      have hsplit : MonoidAlgebra.single (FreeMonoid.of i * tl) (1 : ℚ) =
          freeGen i * MonoidAlgebra.single tl (1 : ℚ) := by
        rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
      rw [hsplit, map_mul]
      have hgi : freeCoprod (freeGen i) =
          freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i := by
        simp [freeCoprod, freeGen]
      rw [hgi, hstep]
      cases htl : tl.toList with
      | nil =>
        have htl1 : tl = 1 := FreeMonoid.toList.injective htl
        subst htl1
        rw [← MonoidAlgebra.one_def, map_one, Algebra.TensorProduct.one_def]
        have h1 : convIdS ((1 : FreeA2) ⊗ₜ[ℚ] (1 : FreeA2)) = 1 := by
          change (1 : FreeA2) * freeAntipode 1 = 1
          rw [MonoidAlgebra.one_def, freeAntipode_single]; simp
        have h0 : convDS ((1 : FreeA2) ⊗ₜ[ℚ] (1 : FreeA2)) = 0 := by
          change freeDegMap 1 * freeAntipode 1 = 0
          rw [MonoidAlgebra.one_def, freeDegMap_single]; simp
        rw [h1, h0, mul_one, mul_zero, zero_mul, sub_self, add_zero]
        have hcons : (FreeMonoid.of i * (1 : FreeMonoid (Fin 2))).toList = [i] := by simp
        rw [hcons]; simp only [betaList, lieToFreeA2_of]
      | cons j rest =>
        have hpos : 0 < tl.length := by
          show 0 < tl.toList.length; rw [htl]; simp
        rw [convIdS_freeCoprod_single tl hpos, mul_zero, zero_add, iht]
        have hcons : (FreeMonoid.of i * tl).toList = i :: j :: rest := by
          change [i] ++ tl.toList = _; rw [htl]; rfl
        rw [hcons, htl]
        change freeGen i * lieToFreeA2 (betaList (j :: rest)) -
            lieToFreeA2 (betaList (j :: rest)) * freeGen i =
          lieToFreeA2 ⁅FreeLieAlgebra.of ℚ i, betaList (j :: rest)⁆
        rw [LieHom.map_lie, lieToFreeA2_of]
        rfl
  rw [monoidAlgebra_eq_sum_single f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, hsingle w, betaMap_single, one_smul]

private lemma lieToFreeA2_betaMap_prim {d : ℕ} {r : FreeA2}
    (hr : r ∈ FreeA2Homog d)
    (hprim : freeCoprod r = r ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] r) :
    lieToFreeA2 (betaMap r) = (d : ℚ) • r := by
  rw [← convDS_freeCoprod_eq, hprim, map_add]
  change freeDegMap r * freeAntipode 1 + freeDegMap 1 * freeAntipode r = (d : ℚ) • r
  have hS1 : freeAntipode 1 = 1 := by
    rw [MonoidAlgebra.one_def, freeAntipode_single]; simp
  have hD1 : freeDegMap 1 = 0 := by
    rw [MonoidAlgebra.one_def, freeDegMap_single]; simp
  have hDr : freeDegMap r = (d : ℚ) • r := by
    rw [← freeA2Proj_eq_self_of_homog hr, freeA2Proj_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, freeDegMap_single, one_mul, smul_comm]
    congr 2
    exact freeMonoid_length_ofList_ofFn w
  rw [hS1, hD1, hDr, mul_one, zero_mul, add_zero]

/-- Degree-`d` homogeneous projection `π_d` on `FL2` (for `d ≥ 1`, `(1/d) β ∘ proj_d ∘ ι`). -/
def fl2Proj (d : ℕ) : FL2 →ₗ[ℚ] FL2 :=
  (d : ℚ)⁻¹ • (betaMap.comp ((freeA2Proj d).comp lieToFreeA2.toLinearMap))

private lemma fl2Proj_mem_homog (d : ℕ) (u : FL2) : fl2Proj d u ∈ FL2Homog d :=
  (FL2Homog d).smul_mem _ (betaMap_mem_FL2Homog (freeA2Proj_mem_homog d (lieToFreeA2 u)))

private lemma fl2Proj_of_homog {d : ℕ} (hd : 1 ≤ d) {u : FL2} (hu : u ∈ FL2Homog d) :
    fl2Proj d u = u := by
  change (d : ℚ)⁻¹ • betaMap (freeA2Proj d (lieToFreeA2 u)) = u
  rw [freeA2Proj_eq_self_of_homog (lieToFreeA2_homog hu), betaMap_lieToFreeA2_homog hu, smul_smul]
  have hne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hne, one_smul]

private lemma fl2Proj_of_homog_ne {d d' : ℕ} (hne : d ≠ d') {u : FL2} (hu : u ∈ FL2Homog d') :
    fl2Proj d u = 0 := by
  change (d : ℚ)⁻¹ • betaMap (freeA2Proj d (lieToFreeA2 u)) = 0
  have h0 : freeA2Proj d (lieToFreeA2 u) = 0 := by
    apply MonoidAlgebra.ext; ext w
    rw [freeA2Proj_coeff]
    split_ifs with hw
    · exact lieToFreeA2_homog hu w (hw.symm ▸ hne)
    · rfl
  rw [h0, map_zero, smul_zero]

private lemma finset_sum_lie {ι L : Type*} [LieRing L] (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_lie, ih]

private lemma finset_lie_sum {ι L : Type*} [LieRing L] (x : L) (s : Finset ι) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, lie_add, ih]

private lemma fl2_eq_sum_fl2Proj (u : FL2) :
    ∃ N : ℕ, u = ∑ d ∈ Finset.Icc 1 N, fl2Proj d u := by
  refine freeLie_induction (fun u => ∃ N : ℕ, u = ∑ d ∈ Finset.Icc 1 N, fl2Proj d u)
    ?_ ?_ ?_ ?_ ?_ u
  · exact ⟨0, by simp⟩
  · intro i
    refine ⟨1, ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact (fl2Proj_of_homog le_rfl (Submodule.subset_span ⟨[i], rfl, rfl⟩)).symm
  · intro x y ⟨Nx, hx⟩ ⟨Ny, hy⟩
    refine ⟨max Nx Ny, ?_⟩
    have hx' : x = ∑ d ∈ Finset.Icc 1 (max Nx Ny), fl2Proj d x := by
      conv_lhs => rw [hx]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left Nx Ny)) ?_
      intro d _ hd
      have hgt : ∀ e ∈ Finset.Icc 1 Nx, d ≠ e := fun e he heq => hd (heq ▸ he)
      rw [hx, map_sum]
      exact Finset.sum_eq_zero fun e he => fl2Proj_of_homog_ne (hgt e he) (fl2Proj_mem_homog e x)
    have hy' : y = ∑ d ∈ Finset.Icc 1 (max Nx Ny), fl2Proj d y := by
      conv_lhs => rw [hy]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right Nx Ny)) ?_
      intro d _ hd
      have hgt : ∀ e ∈ Finset.Icc 1 Ny, d ≠ e := fun e he heq => hd (heq ▸ he)
      rw [hy, map_sum]
      exact Finset.sum_eq_zero fun e he => fl2Proj_of_homog_ne (hgt e he) (fl2Proj_mem_homog e y)
    conv_lhs => rw [hx', hy']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => (map_add (fl2Proj d) x y).symm
  · intro c x ⟨N, hx⟩
    refine ⟨N, ?_⟩
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => (map_smul (fl2Proj d) c x).symm
  · intro x y ⟨Nx, hx⟩ ⟨Ny, hy⟩
    refine ⟨Nx + Ny, ?_⟩
    have hxy : ⁅x, y⁆ = ∑ p ∈ Finset.Icc 1 Nx, ∑ q ∈ Finset.Icc 1 Ny,
        ⁅fl2Proj p x, fl2Proj q y⁆ := by
      conv_lhs => rw [hx, hy]
      rw [finset_sum_lie]
      refine Finset.sum_congr rfl fun p _ => finset_lie_sum ..
    have hterm : ∀ p ∈ Finset.Icc 1 Nx, ∀ q ∈ Finset.Icc 1 Ny,
        ⁅fl2Proj p x, fl2Proj q y⁆ =
          ∑ d ∈ Finset.Icc 1 (Nx + Ny), fl2Proj d ⁅fl2Proj p x, fl2Proj q y⁆ := by
      intro p hp q hq
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpN : p ≤ Nx := (Finset.mem_Icc.mp hp).2
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqN : q ≤ Ny := (Finset.mem_Icc.mp hq).2
      have hhom : ⁅fl2Proj p x, fl2Proj q y⁆ ∈ FL2Homog (p + q) :=
        lie_FL2Homog (fl2Proj_mem_homog p x) (fl2Proj_mem_homog q y)
      rw [Finset.sum_eq_single (p + q)]
      · exact (fl2Proj_of_homog (by omega) hhom).symm
      · intro d _ hne; exact fl2Proj_of_homog_ne hne hhom
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
    conv_lhs => rw [hxy]
    have hswap : ∑ d ∈ Finset.Icc 1 (Nx + Ny), fl2Proj d ⁅x, y⁆ =
        ∑ p ∈ Finset.Icc 1 Nx, ∑ q ∈ Finset.Icc 1 Ny,
          ∑ d ∈ Finset.Icc 1 (Nx + Ny), fl2Proj d ⁅fl2Proj p x, fl2Proj q y⁆ := by
      rw [hxy]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm p hp q hq

private lemma fl2Homog_le_lcs : ∀ (k d : ℕ), k + 1 ≤ d →
    FL2Homog d ≤ (LieModule.lowerCentralSeries ℚ FL2 FL2 k : Submodule ℚ FL2) := by
  intro k
  induction k with
  | zero =>
    intro d _
    change FL2Homog d ≤ (⊤ : LieSubmodule ℚ FL2 FL2)
    exact le_top
  | succ k ih =>
    intro d hd
    rw [FL2Homog, Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩
    cases L with
    | nil => simp at hL; omega
    | cons i tl =>
      cases tl with
      | nil => simp at hL; omega
      | cons j tl' =>
        have hjl : (j :: tl').length + 1 = d := by simpa using hL
        have htl : betaList (j :: tl') ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 k :=
          ih (j :: tl').length (by omega) (Submodule.subset_span ⟨j :: tl', rfl, rfl⟩)
        change ⁅FreeLieAlgebra.of ℚ i, betaList (j :: tl')⁆ ∈
          LieModule.lowerCentralSeries ℚ FL2 FL2 (k + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial htl

private lemma lcs_mem_iff_trunc_zero (k : ℕ) (u : FL2) :
    u ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 k ↔
      (truncCon (k + 1)).mkₐ ℚ (lieToFreeA2 u) = 0 := by
  constructor
  · intro hu
    have hcoeff : ∀ (m : ℕ) (v : FL2), v ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 m →
        ∀ w : FreeMonoid (Fin 2), w.length < m + 1 → (lieToFreeA2 v).coeff w = 0 := by
      intro m
      induction m with
      | zero =>
        intro v _ w hw
        have hwl : w.toList.length = w.length := rfl
        have hw1 : w = 1 :=
          FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero (by omega))
        subst hw1
        rcases fl2_eq_sum_fl2Proj v with ⟨N, hv⟩
        rw [hv, map_sum]
        have hsum_c : ∀ (s : Finset ℕ) (F : ℕ → FreeA2),
            (∑ d ∈ s, F d).coeff 1 = ∑ d ∈ s, (F d).coeff 1 := by
          intro s F
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        rw [hsum_c]
        apply Finset.sum_eq_zero; intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        exact lieToFreeA2_homog (fl2Proj_mem_homog d v) 1 (by show 0 ≠ d; omega)
      | succ m ihm =>
        intro v hv
        rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨a, _, b, hb, rfl⟩ w hw
          change (lieToFreeA2 ⁅a, b⁆).coeff w = 0
          rw [LieHom.map_lie]
          change (lieToFreeA2 a * lieToFreeA2 b - lieToFreeA2 b * lieToFreeA2 a).coeff w = 0
          rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, freeA2_mul_apply, freeA2_mul_apply]
          have ha0 : (lieToFreeA2 a).coeff 1 = 0 := by
            rcases fl2_eq_sum_fl2Proj a with ⟨N, ha⟩
            rw [ha, map_sum]
            have hsum_c : ∀ (s : Finset ℕ) (F : ℕ → FreeA2),
                (∑ d ∈ s, F d).coeff 1 = ∑ d ∈ s, (F d).coeff 1 := by
              intro s F
              induction s using Finset.cons_induction with
              | empty => simp
              | cons c s _ ih =>
                rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add,
                  Finsupp.add_apply, ih]
            rw [hsum_c]
            apply Finset.sum_eq_zero; intro d hd
            exact lieToFreeA2_homog (fl2Proj_mem_homog d a) 1
              (by show 0 ≠ d; have := (Finset.mem_Icc.mp hd).1; omega)
          have hS1 : ∑ i ∈ Finset.range (w.length + 1),
              (lieToFreeA2 a).coeff (FreeMonoid.ofList (w.toList.take i)) *
              (lieToFreeA2 b).coeff (FreeMonoid.ofList (w.toList.drop i)) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hi0 : i = 0
            · subst hi0; rw [show FreeMonoid.ofList (w.toList.take 0) = 1 from rfl, ha0, zero_mul]
            · have hwl : w.toList.length = w.length := rfl
              have hlt : (FreeMonoid.ofList (w.toList.drop i)).length < m + 1 := by
                show (w.toList.drop i).length < m + 1; rw [List.length_drop, hwl]; omega
              rw [ihm b hb _ hlt, mul_zero]
          have hS2 : ∑ i ∈ Finset.range (w.length + 1),
              (lieToFreeA2 b).coeff (FreeMonoid.ofList (w.toList.take i)) *
              (lieToFreeA2 a).coeff (FreeMonoid.ofList (w.toList.drop i)) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hle : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hiw : i = w.length
            · subst hiw
              have hdrop : FreeMonoid.ofList (w.toList.drop w.length) = 1 := by
                show FreeMonoid.ofList (w.toList.drop w.toList.length) = FreeMonoid.ofList []
                rw [List.drop_length]
              rw [hdrop, ha0, mul_zero]
            · have hlt : (FreeMonoid.ofList (w.toList.take i)).length < m + 1 := by
                show (w.toList.take i).length < m + 1; rw [List.length_take_of_le hle]; omega
              rw [ihm b hb _ hlt, zero_mul]
          rw [hS1, hS2, sub_self]
        · intro w _; simp
        · intro x y _ _ hx hy w hw
          rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx w hw, hy w hw, add_zero]
        · intro c x _ hx w hw
          rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx w hw, smul_zero]
    apply trunc_ext
    intro w hw
    rw [truncCoeff_mk, hcoeff k u hu w hw]; rfl
  · intro h0
    rcases fl2_eq_sum_fl2Proj u with ⟨N, hu⟩
    rw [hu]
    refine (LieModule.lowerCentralSeries ℚ FL2 FL2 k).sum_mem fun d hd => ?_
    by_cases hdk : d ≤ k
    · have hproj0 : freeA2Proj d (lieToFreeA2 u) = 0 := by
        apply MonoidAlgebra.ext; ext w
        rw [freeA2Proj_coeff]
        split_ifs with hw
        · have hwlt : w.length < k + 1 := by omega
          have := congrArg (truncCoeff w hwlt) h0
          rw [truncCoeff_mk] at this
          exact this
        · rfl
      change (d : ℚ)⁻¹ • betaMap (freeA2Proj d (lieToFreeA2 u)) ∈ _
      rw [hproj0, map_zero, smul_zero]
      exact (LieModule.lowerCentralSeries ℚ FL2 FL2 k).zero_mem
    · exact fl2Homog_le_lcs k d (by omega) (fl2Proj_mem_homog d u)

instance instLieRingTruncA2 (n : ℕ) : LieRing (TruncA2 n) := LieRing.ofAssociativeRing

private lemma expRaw_trunc_compat {m n : ℕ} (hmn : m ≤ n) (r : MonoidAlgebra ℚ F2)
    (w : FreeMonoid (Fin 2)) (hw : w.length < m) :
    truncCoeff w hw (expRaw m r) = truncCoeff w (lt_of_lt_of_le hw hmn) (expRaw n r) := by
  let π : TruncA2 n →ₐ[ℚ] TruncA2 m :=
    ringConLiftAlgHom (truncCon n) ((truncCon m).mkₐ ℚ)
      (fun a b hab => Quotient.sound' fun z hz => hab z (lt_of_lt_of_le hz hmn))
  have hπc : ∀ x : TruncA2 n, truncCoeff w hw (π x) = truncCoeff w (lt_of_lt_of_le hw hmn) x := by
    intro x; rcases (truncCon n).mk'_surjective x with ⟨f, rfl⟩; rfl
  rw [← hπc]
  have hhom : π.comp (expRaw n) = expRaw m := by
    apply monoidAlgebra_algHom_ext; intro g
    let g1 : F2 →* (TruncA2 m)ˣ := (Units.map π.toMonoidHom).comp (expGroupHom n)
    let g2 : F2 →* (TruncA2 m)ˣ := expGroupHom m
    have hgeq : g1 = g2 := by
      apply FreeGroup.ext_hom; intro i; apply Units.ext
      change π (expGroupHom n (FreeGroup.of i)).val = (expGroupHom m (FreeGroup.of i)).val
      have h1 : (expGroupHom n (FreeGroup.of i)).val =
          Polynomial.aeval (truncGen n i) (expPoly n) := by
        simp [expGroupHom, mkNilpUnit]
      have h2 : (expGroupHom m (FreeGroup.of i)).val =
          Polynomial.aeval (truncGen m i) (expPoly m) := by
        simp [expGroupHom, mkNilpUnit]
      rw [h1, h2, ← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval (truncGen m i) (expPoly n) = _
      exact poly_aeval_eq_of_nilp (truncGen_pow_zero m i) fun j hj => by
        rw [expPoly_coeff, expPoly_coeff, if_pos (lt_of_lt_of_le hj hmn), if_pos hj]
    have hg := congrArg (fun h : F2 →* (TruncA2 m)ˣ => (h g).val) hgeq
    simpa [g1, g2, expRaw] using hg
  exact congrArg (truncCoeff w hw) (AlgHom.congr_fun hhom r).symm

private lemma lieToTruncRaw_map_add (n : ℕ) (x y : FL2) :
    (truncCon n).mkₐ ℚ (lieToFreeA2 (x + y)) =
      (truncCon n).mkₐ ℚ (lieToFreeA2 x) + (truncCon n).mkₐ ℚ (lieToFreeA2 y) := by
  rw [map_add, map_add]

private lemma lieToTruncRaw_map_smul (n : ℕ) (c : ℚ) (x : FL2) :
    (truncCon n).mkₐ ℚ (lieToFreeA2 (c • x)) = c • (truncCon n).mkₐ ℚ (lieToFreeA2 x) := by
  rw [map_smul, map_smul]

private lemma lieToTruncRaw_map_lie (n : ℕ) {x y : FL2} :
    (truncCon n).mkₐ ℚ (lieToFreeA2 ⁅x, y⁆) =
      ⁅(truncCon n).mkₐ ℚ (lieToFreeA2 x), (truncCon n).mkₐ ℚ (lieToFreeA2 y)⁆ := by
  rw [LieHom.map_lie]
  change (truncCon n).mkₐ ℚ (lieToFreeA2 x * lieToFreeA2 y - lieToFreeA2 y * lieToFreeA2 x) =
    (truncCon n).mkₐ ℚ (lieToFreeA2 x) * (truncCon n).mkₐ ℚ (lieToFreeA2 y) -
    (truncCon n).mkₐ ℚ (lieToFreeA2 y) * (truncCon n).mkₐ ℚ (lieToFreeA2 x)
  rw [map_sub, map_mul, map_mul]

def lieToTruncRaw (n : ℕ) : FL2 →ₗ⁅ℚ⁆ TruncA2 n where
  toFun u := (truncCon n).mkₐ ℚ (lieToFreeA2 u)
  map_add' := lieToTruncRaw_map_add n
  map_smul' := lieToTruncRaw_map_smul n
  map_lie' := lieToTruncRaw_map_lie n

private lemma lieToTruncQ_ker (k : ℕ) :
    LieModule.lowerCentralSeries ℚ FL2 FL2 k ≤ (lieToTruncRaw (k + 1)).ker :=
  fun u hu => (lcs_mem_iff_trunc_zero k u).mp hu

def lieToTruncQ (k : ℕ) :
    (FL2 ⧸ LieModule.lowerCentralSeries ℚ FL2 FL2 k) →ₗ⁅ℚ⁆ TruncA2 (k + 1) :=
  lieQuotLift (LieModule.lowerCentralSeries ℚ FL2 FL2 k) (lieToTruncRaw (k + 1)) (lieToTruncQ_ker k)

private lemma lieToTruncQ_injective (k : ℕ) : Function.Injective (lieToTruncQ k) := by
  rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H u =>
    rw [LieSubmodule.Quotient.mk_eq_zero']
    exact (lcs_mem_iff_trunc_zero k u).mpr hq

/-- Component map `CompletedLie FL2 → AugQuot F2 n`. -/
def compFL2ToAugQuot (n : ℕ) (y : CompletedLie FL2) : AugQuot F2 n :=
  match n with
  | 0 => 0
  | k + 1 => logQ (k + 1) (lieToTruncQ k (y.1 k))

private lemma compFL2ToAugQuot_compat (y : CompletedLie FL2) :
    (fun n => compFL2ToAugQuot n y) ∈ CompletedGroupAlgebra F2 := by
  intro n
  cases n with
  | zero =>
    rcases (augIdealPow F2 1).ringCon.mk'_surjective (compFL2ToAugQuot 1 y) with ⟨r, hr⟩
    refine ⟨r, hr, ?_⟩
    exact (twoSidedIdeal_mk_eq_zero_iff (augIdealPow F2 0) r).mpr trivial
  | succ k =>
    rcases y.2 k with ⟨q, hq1, hq2⟩
    rcases (augIdealPow F2 (k + 2)).ringCon.mk'_surjective (compFL2ToAugQuot (k + 2) y)
      with ⟨r, hr⟩
    refine ⟨r, hr, ?_⟩
    apply (expEquiv (k + 1)).injective
    change expQ (k + 1) ((augIdealPow F2 (k + 1)).ringCon.mkₐ ℚ r) =
      expQ (k + 1) (logQ (k + 1) (lieToTruncQ k (y.1 k)))
    have hR : expQ (k + 1) (logQ (k + 1) (lieToTruncQ k (y.1 k))) =
        (truncCon (k + 1)).mkₐ ℚ (lieToFreeA2 q) := by
      have := AlgHom.congr_fun (expQ_comp_logQ (k + 1)) (lieToTruncQ k (y.1 k))
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
      rw [this, ← hq2]; rfl
    rw [hR]
    have h2 : expQ (k + 2) ((augIdealPow F2 (k + 2)).ringCon.mkₐ ℚ r) =
        (truncCon (k + 2)).mkₐ ℚ (lieToFreeA2 q) := by
      have hr' : (augIdealPow F2 (k + 2)).ringCon.mkₐ ℚ r = compFL2ToAugQuot (k + 2) y := hr
      rw [hr', compFL2ToAugQuot]
      have := AlgHom.congr_fun (expQ_comp_logQ (k + 2)) (lieToTruncQ (k + 1) (y.1 (k + 1)))
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
      rw [this, ← hq1]; rfl
    apply trunc_ext
    intro w hw
    have hw2 : w.length < k + 2 := Nat.lt_succ_of_lt hw
    change truncCoeff w hw (expRaw (k + 1) r) = truncCoeff w hw ((truncCon (k + 1)).mkₐ ℚ _)
    rw [expRaw_trunc_compat (Nat.le_succ (k + 1)) r w hw]
    exact congrArg (truncCoeff w hw2) h2

private lemma lieToFreeA2_prim (u : FL2) :
    freeCoprod (lieToFreeA2 u) =
      lieToFreeA2 u ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] lieToFreeA2 u := by
  refine freeLie_induction
    (fun u => freeCoprod (lieToFreeA2 u) =
      lieToFreeA2 u ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] lieToFreeA2 u) ?_ ?_ ?_ ?_ ?_ u
  · simp
  · intro i; simp [lieToFreeA2, freeCoprod, freeGen]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · intro c x hx
    rw [map_smul, map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · intro x y hx hy
    rw [LieHom.map_lie]
    change freeCoprod (lieToFreeA2 x * lieToFreeA2 y - lieToFreeA2 y * lieToFreeA2 x) =
      (lieToFreeA2 x * lieToFreeA2 y - lieToFreeA2 y * lieToFreeA2 x) ⊗ₜ[ℚ] (1 : FreeA2) +
      (1 : FreeA2) ⊗ₜ[ℚ] (lieToFreeA2 x * lieToFreeA2 y - lieToFreeA2 y * lieToFreeA2 x)
    rw [map_sub, map_mul, map_mul, hx, hy]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

private lemma compFL2ToAugQuot_mem_malcev (y : CompletedLie FL2) :
    (⟨fun n => compFL2ToAugQuot n y, compFL2ToAugQuot_compat y⟩ : CompletedGroupAlgebra F2) ∈
      MalcevLie F2 := by
  intro p q
  rcases (augIdealPow F2 (p + q)).ringCon.mk'_surjective (compFL2ToAugQuot (p + q) y) with ⟨r, hr⟩
  refine ⟨r, hr, ?_⟩
  by_cases hpq : p + q = 0
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0 hq0
    apply (tensorQuotEquiv F2 0 0).injective
    have h0 : ∀ x : AugQuot F2 0, x = 0 := fun x => by
      rcases (augIdealPow F2 0).ringCon.mk'_surjective x with ⟨a, rfl⟩
      exact (twoSidedIdeal_mk_eq_zero_iff (augIdealPow F2 0) a).mpr trivial
    have hT0 : ∀ t : AugQuot F2 0 ⊗[ℚ] AugQuot F2 0, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [h0 a, TensorProduct.zero_tmul]
      | add a b iha ihb => rw [iha, ihb, add_zero]
    exact (hT0 _).trans (hT0 _).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpq
    rcases Submodule.Quotient.mk_surjective
      (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (y.1 k) with ⟨u, hu⟩
    have hs : (truncCon (p + q)).mkₐ ℚ (lieToFreeA2 u) =
        expQ (p + q) ((augIdealPow F2 (p + q)).ringCon.mkₐ ℚ r) := by
      have hr' : (augIdealPow F2 (p + q)).ringCon.mkₐ ℚ r = compFL2ToAugQuot (p + q) y := hr
      rw [hr', hk, compFL2ToAugQuot]
      have := AlgHom.congr_fun (expQ_comp_logQ (k + 1)) (lieToTruncQ k (y.1 k))
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
      rw [this, ← hu]; rfl
    apply (tensorQuotEquiv F2 p q).injective
    apply (Algebra.TensorProduct.congr (expEquiv p) (expEquiv q)).injective
    change Algebra.TensorProduct.map (expQ p) (expQ q)
        (tensorQuotToProd F2 p q (tensorCoprodHom F2 p q r)) =
      Algebra.TensorProduct.map (expQ p) (expQ q)
        (tensorQuotToProd F2 p q (tensorLeftHom F2 p q r + tensorRightHom F2 p q r))
    rw [expQ_coprod_eq p q r (lieToFreeA2 u) hs, lieToFreeA2_prim u, map_add,
      map_add, map_add]
    have hL : Algebra.TensorProduct.map (expQ p) (expQ q)
        (tensorQuotToProd F2 p q (tensorLeftHom F2 p q r)) =
        (truncCon p).mkₐ ℚ (lieToFreeA2 u) ⊗ₜ[ℚ] (1 : TruncA2 q) := by
      simp only [tensorLeftHom, tensorQuotToProd, ringConLiftAlgHom_mk, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul, map_one]
      congr 1
      apply trunc_ext; intro w hw
      have hw_pq : w.length < p + q := lt_of_lt_of_le hw (Nat.le_add_right p q)
      change truncCoeff w hw (expRaw p r) = _
      rw [expRaw_trunc_compat (Nat.le_add_right p q) r w hw]
      exact (congrArg (truncCoeff w hw_pq) hs).symm
    have hR : Algebra.TensorProduct.map (expQ p) (expQ q)
        (tensorQuotToProd F2 p q (tensorRightHom F2 p q r)) =
        (1 : TruncA2 p) ⊗ₜ[ℚ] (truncCon q).mkₐ ℚ (lieToFreeA2 u) := by
      simp only [tensorRightHom, tensorQuotToProd, ringConLiftAlgHom_mk, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
      congr 1
      apply trunc_ext; intro w hw
      have hw_pq : w.length < p + q := lt_of_lt_of_le hw (Nat.le_add_left q p)
      change truncCoeff w hw (expRaw q r) = _
      rw [expRaw_trunc_compat (Nat.le_add_left q p) r w hw]
      exact (congrArg (truncCoeff w hw_pq) hs).symm
    rw [hL, hR]
    simp [Algebra.TensorProduct.map_tmul]

private lemma compFL2ToMalcev_map_add (x y : CompletedLie FL2) :
    (⟨⟨fun n => compFL2ToAugQuot n (x + y), compFL2ToAugQuot_compat (x + y)⟩,
      compFL2ToAugQuot_mem_malcev (x + y)⟩ : MalcevLie F2) =
    (⟨⟨fun n => compFL2ToAugQuot n x, compFL2ToAugQuot_compat x⟩,
      compFL2ToAugQuot_mem_malcev x⟩ : MalcevLie F2) +
    (⟨⟨fun n => compFL2ToAugQuot n y, compFL2ToAugQuot_compat y⟩,
      compFL2ToAugQuot_mem_malcev y⟩ : MalcevLie F2) := by
  apply Subtype.ext; apply Subtype.ext; funext n
  cases n with
  | zero => simp [compFL2ToAugQuot]
  | succ k => simp [compFL2ToAugQuot, map_add]

private lemma compFL2ToMalcev_map_smul (c : ℚ) (x : CompletedLie FL2) :
    (⟨⟨fun n => compFL2ToAugQuot n (c • x), compFL2ToAugQuot_compat (c • x)⟩,
      compFL2ToAugQuot_mem_malcev (c • x)⟩ : MalcevLie F2) =
    @SMul.smul ℚ (MalcevLie F2)
      (LieSubalgebra.lieAlgebra ℚ (CompletedGroupAlgebra F2) (MalcevLie F2)).toModule.toSMul c
      ⟨⟨fun n => compFL2ToAugQuot n x, compFL2ToAugQuot_compat x⟩,
        compFL2ToAugQuot_mem_malcev x⟩ := by
  apply Subtype.ext; apply Subtype.ext; funext n
  cases n with
  | zero =>
    change (0 : AugQuot F2 0) = c • (0 : AugQuot F2 0)
    rw [smul_zero]
  | succ k =>
    change compFL2ToAugQuot (k + 1) (c • x) = c • compFL2ToAugQuot (k + 1) x
    simp [compFL2ToAugQuot, map_smul]

private lemma compFL2ToMalcev_map_lie (x y : CompletedLie FL2) :
    (⟨⟨fun n => compFL2ToAugQuot n ⁅x, y⁆, compFL2ToAugQuot_compat ⁅x, y⁆⟩,
      compFL2ToAugQuot_mem_malcev ⁅x, y⁆⟩ : MalcevLie F2) =
    ⁅(⟨⟨fun n => compFL2ToAugQuot n x, compFL2ToAugQuot_compat x⟩,
        compFL2ToAugQuot_mem_malcev x⟩ : MalcevLie F2),
      ⟨⟨fun n => compFL2ToAugQuot n y, compFL2ToAugQuot_compat y⟩,
        compFL2ToAugQuot_mem_malcev y⟩⁆ := by
  apply Subtype.ext; apply Subtype.ext; funext n
  cases n with
  | zero =>
    change (0 : AugQuot F2 0) = (0 : AugQuot F2 0) * 0 - 0 * 0; simp
  | succ k =>
    change logQ (k + 1) (lieToTruncQ k ⁅x.1 k, y.1 k⁆) =
      logQ (k + 1) (lieToTruncQ k (x.1 k)) * logQ (k + 1) (lieToTruncQ k (y.1 k)) -
      logQ (k + 1) (lieToTruncQ k (y.1 k)) * logQ (k + 1) (lieToTruncQ k (x.1 k))
    rw [LieHom.map_lie]
    change logQ (k + 1) (lieToTruncQ k (x.1 k) * lieToTruncQ k (y.1 k) -
      lieToTruncQ k (y.1 k) * lieToTruncQ k (x.1 k)) = _
    rw [map_sub, map_mul, map_mul]

/-- Canonical Lie hom `CompletedLie FL2 →ₗ⁅ℚ⁆ MalcevLie F2`. -/
def compFL2ToMalcev : CompletedLie FL2 →ₗ⁅ℚ⁆ MalcevLie F2 where
  toFun y := ⟨⟨fun n => compFL2ToAugQuot n y, compFL2ToAugQuot_compat y⟩,
    compFL2ToAugQuot_mem_malcev y⟩
  map_add' := compFL2ToMalcev_map_add
  map_smul' := compFL2ToMalcev_map_smul
  map_lie' {x y} := compFL2ToMalcev_map_lie x y

private lemma truncTensor_coeff_eq {p q : ℕ} {t₁ t₂ : FreeA2 ⊗[ℚ] FreeA2}
    (ht : Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ) t₁ =
      Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ) t₂)
    (u v : FreeMonoid (Fin 2)) (hu : u.length < p) (hv : v.length < q) :
    (TensorProduct.lift
      (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
        (fun a₁ a₂ b => by simp [add_mul])
        (fun c a b => by simp [mul_assoc])
        (fun a b₁ b₂ => by simp [mul_add])
        (fun c a b => by simp [mul_left_comm]))) t₁ =
    (TensorProduct.lift
      (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
        (fun a₁ a₂ b => by simp [add_mul])
        (fun c a b => by simp [mul_assoc])
        (fun a b₁ b₂ => by simp [mul_add])
        (fun c a b => by simp [mul_left_comm]))) t₂ := by
  let lU : TruncA2 p →ₗ[ℚ] ℚ :=
    { toFun := truncCoeff u hu
      map_add' := fun x y => by
        rcases (truncCon p).mk'_surjective x with ⟨a, rfl⟩
        rcases (truncCon p).mk'_surjective y with ⟨b, rfl⟩
        change (a + b).coeff u = a.coeff u + b.coeff u; simp
      map_smul' := fun c x => by
        rcases (truncCon p).mk'_surjective x with ⟨a, rfl⟩
        change (c • a).coeff u = c * a.coeff u; simp }
  let lV : TruncA2 q →ₗ[ℚ] ℚ :=
    { toFun := truncCoeff v hv
      map_add' := fun x y => by
        rcases (truncCon q).mk'_surjective x with ⟨a, rfl⟩
        rcases (truncCon q).mk'_surjective y with ⟨b, rfl⟩
        change (a + b).coeff v = a.coeff v + b.coeff v; simp
      map_smul' := fun c x => by
        rcases (truncCon q).mk'_surjective x with ⟨a, rfl⟩
        change (c • a).coeff v = c * a.coeff v; simp }
  let lUV : TruncA2 p ⊗[ℚ] TruncA2 q →ₗ[ℚ] ℚ :=
    TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y => lU x * lV y)
      (fun x₁ x₂ y => by rw [map_add, add_mul])
      (fun c x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun x y₁ y₂ => by rw [map_add, mul_add])
      (fun c x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))
  have hcomp : ∀ t : FreeA2 ⊗[ℚ] FreeA2,
      lUV (Algebra.TensorProduct.map ((truncCon p).mkₐ ℚ) ((truncCon q).mkₐ ℚ) t) =
      (TensorProduct.lift
        (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
          (fun a₁ a₂ b => by simp [add_mul])
          (fun c a b => by simp [mul_assoc])
          (fun a b₁ b₂ => by simp [mul_add])
          (fun c a b => by simp [mul_left_comm]))) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  rw [← hcomp t₁, ← hcomp t₂, ht]

private lemma freeA2_tensor_ext {t₁ t₂ : FreeA2 ⊗[ℚ] FreeA2}
    (h : ∀ u v : FreeMonoid (Fin 2),
      (TensorProduct.lift
        (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
          (fun a₁ a₂ b => by simp [add_mul])
          (fun c a b => by simp [mul_assoc])
          (fun a b₁ b₂ => by simp [mul_add])
          (fun c a b => by simp [mul_left_comm]))) t₁ =
      (TensorProduct.lift
        (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
          (fun a₁ a₂ b => by simp [add_mul])
          (fun c a b => by simp [mul_assoc])
          (fun a b₁ b₂ => by simp [mul_add])
          (fun c a b => by simp [mul_left_comm]))) t₂) : t₁ = t₂ := by
  let e0 : FreeA2 ≃ₗ[ℚ] (FreeMonoid (Fin 2) →₀ ℚ) :=
    { toFun := fun f => f.coeff
      invFun := MonoidAlgebra.ofCoeff
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : FreeA2 ⊗[ℚ] FreeA2 ≃ₗ[ℚ] (FreeMonoid (Fin 2) × FreeMonoid (Fin 2) →₀ ℚ) :=
    (TensorProduct.congr e0 e0).trans
      (finsuppTensorFinsupp' ℚ (FreeMonoid (Fin 2)) (FreeMonoid (Fin 2)))
  apply e.injective
  ext ⟨u, v⟩
  have he : ∀ t : FreeA2 ⊗[ℚ] FreeA2,
      (e t) (u, v) = (TensorProduct.lift
        (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
          (fun a₁ a₂ b => by simp [add_mul])
          (fun c a b => by simp [mul_assoc])
          (fun a b₁ b₂ => by simp [mul_add])
          (fun c a b => by simp [mul_left_comm]))) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change finsuppTensorFinsupp' ℚ (FreeMonoid (Fin 2)) (FreeMonoid (Fin 2))
        (a.coeff ⊗ₜ[ℚ] b.coeff) (u, v) = a.coeff u * b.coeff v
      exact finsuppTensorFinsupp'_apply_apply (f := a.coeff) (g := b.coeff) (a := u) (b := v)
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, Finsupp.add_apply, ih₁, ih₂]
  rw [he t₁, he t₂]
  exact h u v

private lemma freeCoprod_homog_coeff (d : ℕ) (f : FreeA2) (hf : f ∈ FreeA2Homog d)
    (u v : FreeMonoid (Fin 2)) (huv : u.length + v.length ≠ d) :
    (TensorProduct.lift
      (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
        (fun a₁ a₂ b => by simp [add_mul])
        (fun c a b => by simp [mul_assoc])
        (fun a b₁ b₂ => by simp [mul_add])
        (fun c a b => by simp [mul_left_comm]))) (freeCoprod f) = 0 := by
  let L := TensorProduct.lift
    (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
      (fun a₁ a₂ b => by simp [add_mul])
      (fun c a b => by simp [mul_assoc])
      (fun a b₁ b₂ => by simp [mul_add])
      (fun c a b => by simp [mul_left_comm]))
  have hsingle : ∀ (l : List (Fin 2)), l.length = d →
      L (freeCoprod (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℚ))) = 0 := by
    intro l hl
    have hmem : freeCoprod (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℚ)) ∈
        Submodule.span ℚ { t : FreeA2 ⊗[ℚ] FreeA2 |
          ∃ a b : FreeMonoid (Fin 2), a.length + b.length = l.length ∧
            t = MonoidAlgebra.single a (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single b (1 : ℚ) } := by
      clear hl
      induction l with
      | nil =>
        have h1 : MonoidAlgebra.single (FreeMonoid.ofList ([] : List (Fin 2))) (1 : ℚ) = 1 :=
          (MonoidAlgebra.one_def (R := ℚ) (M := FreeMonoid (Fin 2))).symm
        rw [h1, map_one, Algebra.TensorProduct.one_def]
        exact Submodule.subset_span ⟨1, 1, rfl, by simp [MonoidAlgebra.one_def]⟩
      | cons i tl ih =>
        have hsplit : MonoidAlgebra.single (FreeMonoid.ofList (i :: tl)) (1 : ℚ) =
            freeGen i * MonoidAlgebra.single (FreeMonoid.ofList tl) (1 : ℚ) := by
          rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]; rfl
        rw [hsplit, map_mul]
        have hgi : freeCoprod (freeGen i) =
            freeGen i ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] freeGen i := by
          simp [freeCoprod, freeGen]
        rw [hgi]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
        · rintro _ ⟨a, b, hab, rfl⟩
          rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, one_mul]
          have h1 : freeGen i * MonoidAlgebra.single a (1 : ℚ) =
              MonoidAlgebra.single (FreeMonoid.of i * a) (1 : ℚ) := by
            rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
          have h2 : freeGen i * MonoidAlgebra.single b (1 : ℚ) =
              MonoidAlgebra.single (FreeMonoid.of i * b) (1 : ℚ) := by
            rw [freeGen, MonoidAlgebra.single_mul_single, one_mul]
          rw [h1, h2]
          exact Submodule.add_mem _
            (Submodule.subset_span ⟨FreeMonoid.of i * a, b, by simp; omega, rfl⟩)
            (Submodule.subset_span ⟨a, FreeMonoid.of i * b, by simp; omega, rfl⟩)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, b, hab, rfl⟩
      change (MonoidAlgebra.single a (1 : ℚ)).coeff u * (MonoidAlgebra.single b (1 : ℚ)).coeff v = 0
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hau : a = u
      · subst hau
        rw [if_pos rfl, one_mul, if_neg]
        intro hbv; subst hbv; exact huv (hab.trans hl)
      · rw [if_neg hau, zero_mul]
    · exact map_zero L
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]
  rw [← freeA2Proj_eq_self_of_homog hf]
  change L (freeCoprod (∑ w : Fin d → Fin 2, _)) = 0
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero; intro w _
  rw [map_smul, map_smul, hsingle (List.ofFn w) List.length_ofFn, smul_zero]

private lemma compFL2ToMalcev_bijective : Function.Bijective compFL2ToMalcev := by
  have hinj : Function.Injective compFL2ToMalcev := by
    intro x y hxy
    apply Subtype.ext; funext k
    have hk : compFL2ToAugQuot (k + 1) x = compFL2ToAugQuot (k + 1) y :=
      congrFun (congrArg (fun z : MalcevLie F2 => z.1.1) hxy) (k + 1)
    apply lieToTruncQ_injective k
    apply (expEquiv (k + 1)).symm.injective
    exact hk
  refine ⟨hinj, fun x => ?_⟩
  have hprim : ∀ d : ℕ, 1 ≤ d →
      let hd : FreeA2 :=
        ∑ w : Fin d → Fin 2,
          truncCoeff (FreeMonoid.ofList (List.ofFn w))
            (by show (List.ofFn w).length < d + 1; simp) (expQ (d + 1) (x.1.1 (d + 1))) •
            MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)
      freeCoprod hd = hd ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] hd := by
    intro d hd1
    dsimp only
    set hd : FreeA2 :=
      ∑ w : Fin d → Fin 2,
        truncCoeff (FreeMonoid.ofList (List.ofFn w))
          (by show (List.ofFn w).length < d + 1; simp) (expQ (d + 1) (x.1.1 (d + 1))) •
          MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)
    rcases x.2 (d + 1) (d + 1) with ⟨r, hr1, hr2⟩
    rcases (truncCon (d + 1 + (d + 1))).mk'_surjective
      (expQ (d + 1 + (d + 1)) (x.1.1 (d + 1 + (d + 1)))) with ⟨s, hs⟩
    have hs' : (truncCon (d + 1 + (d + 1))).mkₐ ℚ s =
        expQ (d + 1 + (d + 1)) ((augIdealPow F2 (d + 1 + (d + 1))).ringCon.mkₐ ℚ r) := by
      rw [hr1]; exact hs
    have hhd_eq : freeA2Proj d s = hd := by
      apply MonoidAlgebra.ext; ext z
      rw [freeA2Proj_coeff]
      have hhd_c : hd.coeff z = if hz : z.length = d then
          truncCoeff z (by omega) (expQ (d + 1) (x.1.1 (d + 1))) else 0 := by
        have hsum : ∀ (t : Finset (Fin d → Fin 2)) (F : (Fin d → Fin 2) → FreeA2),
            (∑ w ∈ t, F w).coeff z = ∑ w ∈ t, (F w).coeff z := by
          intro t F
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a t _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        dsimp only [hd]
        rw [hsum]
        by_cases hz : z.length = d
        · rw [dif_pos hz]
          let w0 : Fin d → Fin 2 := fun i => z.toList.get
            ⟨i.val, by have : z.toList.length = z.length := rfl; omega⟩
          have hw0 : FreeMonoid.ofList (List.ofFn w0) = z := by
            apply FreeMonoid.toList.injective; rw [FreeMonoid.toList_ofList]
            apply List.ext_getElem; · simp; exact hz.symm
            · intro i h1 h2; simp [w0]
          rw [Finset.sum_eq_single w0]
          · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
              Finsupp.single_apply, if_pos hw0, smul_eq_mul, mul_one]
            rcases (truncCon (d + 1)).mk'_surjective (expQ (d + 1) (x.1.1 (d + 1))) with ⟨f, hf⟩
            have hf' : (truncCon (d + 1)).mkₐ ℚ f = expQ (d + 1) (x.1.1 (d + 1)) := hf
            rw [← hf', truncCoeff_mk, truncCoeff_mk, hw0]
          · intro w _ hne
            rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
              Finsupp.single_apply, if_neg, smul_zero]
            intro heq; apply hne
            exact List.ofFn_injective
              (by simpa using congrArg FreeMonoid.toList (heq.trans hw0.symm))
          · intro h; exact (h (Finset.mem_univ w0)).elim
        · rw [dif_neg hz]
          apply Finset.sum_eq_zero; intro w _
          rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, if_neg, smul_zero]
          intro heq; have := congrArg FreeMonoid.length heq
          rw [freeMonoid_length_ofList_ofFn] at this; exact hz this.symm
      rw [hhd_c]
      split_ifs with hz
      · have hz1 : z.length < d + 1 := by omega
        have hz2 : z.length < d + 1 + (d + 1) := by omega
        have hcompat : truncCoeff z hz1 (expQ (d + 1) (x.1.1 (d + 1))) =
            truncCoeff z hz2 (expQ (d + 1 + (d + 1)) (x.1.1 (d + 1 + (d + 1)))) := by
          have hr_d1 : (augIdealPow F2 (d + 1)).ringCon.mkₐ ℚ r = x.1.1 (d + 1) :=
            completed_compat_le x.1 (Nat.le_add_right _ _) r hr1
          rw [← hr_d1, ← hr1]
          exact expRaw_trunc_compat (Nat.le_add_right (d + 1) (d + 1)) r z hz1
        rw [hcompat, ← hs]; rfl
      · rfl
    have hs_eq : Algebra.TensorProduct.map ((truncCon (d + 1)).mkₐ ℚ) ((truncCon (d + 1)).mkₐ ℚ)
        (freeCoprod s) =
        Algebra.TensorProduct.map ((truncCon (d + 1)).mkₐ ℚ) ((truncCon (d + 1)).mkₐ ℚ)
          (s ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] s) := by
      rw [← expQ_coprod_eq (d + 1) (d + 1) r s hs', hr2, map_add, map_add]
      have hLR : expQ (d + 1) ((augIdealPow F2 (d + 1)).ringCon.mkₐ ℚ r) =
          (truncCon (d + 1)).mkₐ ℚ s := by
        apply trunc_ext; intro z hz
        have hz2 : z.length < d + 1 + (d + 1) := lt_of_lt_of_le hz (Nat.le_add_right _ _)
        change truncCoeff z hz (expRaw (d + 1) r) = s.coeff z
        rw [expRaw_trunc_compat (Nat.le_add_right (d + 1) (d + 1)) r z hz]
        exact (congrArg (truncCoeff z hz2) hs').symm
      simp only [tensorLeftHom, tensorRightHom, tensorQuotToProd, ringConLiftAlgHom_mk,
        AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
        map_add, hLR]
    apply freeA2_tensor_ext
    intro u v
    by_cases huv : u.length + v.length = d
    · have hu : u.length < d + 1 := by omega
      have hv : v.length < d + 1 := by omega
      have hsc := truncTensor_coeff_eq hs_eq u v hu hv
      have hs_decomp : ∃ N, d < N ∧ s = ∑ m ∈ Finset.range N, freeA2Proj m s := by
        let N := s.coeff.support.sup (fun w => w.length) + d + 1
        refine ⟨N, by omega, ?_⟩
        apply MonoidAlgebra.ext; ext w
        have hsum_c : ∀ (t : Finset ℕ) (F : ℕ → FreeA2),
            (∑ m ∈ t, F m).coeff w = ∑ m ∈ t, (F m).coeff w := by
          intro t F
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a t _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        rw [hsum_c]
        by_cases hw : w ∈ s.coeff.support
        · have hwN : w.length < N := by
            have := Finset.le_sup (f := fun z : FreeMonoid (Fin 2) => z.length) hw
            omega
          rw [Finset.sum_eq_single w.length]
          · rw [freeA2Proj_coeff, if_pos rfl]
          · intro m _ hm; rw [freeA2Proj_coeff, if_neg (Ne.symm hm)]
          · intro h; exact (h (Finset.mem_range.mpr hwN)).elim
        · have h0 : s.coeff w = 0 := Finsupp.notMem_support_iff.mp hw
          rw [h0]
          symm; apply Finset.sum_eq_zero; intro m _
          rw [freeA2Proj_coeff]; split_ifs <;> simp [h0]
      rcases hs_decomp with ⟨N, hdN, hs_sum⟩
      let Luv : FreeA2 ⊗[ℚ] FreeA2 →ₗ[ℚ] ℚ :=
        TensorProduct.lift (LinearMap.mk₂ ℚ (fun (a b : FreeA2) => a.coeff u * b.coeff v)
          (fun a₁ a₂ b => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul])
          (fun c a b => by
            rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
          (fun a b₁ b₂ => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add])
          (fun c a b => by
            rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
              mul_left_comm]))
      have hL_eq : Luv (freeCoprod s) = Luv (freeCoprod hd) := by
        conv_lhs => rw [hs_sum]
        rw [map_sum, map_sum, Finset.sum_eq_single d]
        · rw [hhd_eq]
        · intro m _ hmd
          exact freeCoprod_homog_coeff m (freeA2Proj m s) (freeA2Proj_mem_homog m s) u v
            (by omega)
        · intro h; exact (h (Finset.mem_range.mpr hdN)).elim
      have hR_eq : Luv (s ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] s) =
          Luv (hd ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] hd) := by
        simp only [Luv, map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply, freeA2_one_apply]
        rw [← hhd_eq, freeA2Proj_coeff, freeA2Proj_coeff]
        have h1 : s.coeff u * (if v = 1 then (1 : ℚ) else 0) =
            (if u.length = d then s.coeff u else 0) * (if v = 1 then (1 : ℚ) else 0) := by
          split_ifs with hv1 hul
          · rfl
          · exfalso; subst hv1; exact hul (by simpa using huv)
          · simp
          · simp
        have h2 : (if u = 1 then (1 : ℚ) else 0) * s.coeff v =
            (if u = 1 then (1 : ℚ) else 0) * (if v.length = d then s.coeff v else 0) := by
          split_ifs with hu1 hvl
          · rfl
          · exfalso; subst hu1; exact hvl (by simpa using huv)
          · simp
          · simp
        rw [h1, h2]
      change Luv (freeCoprod hd) = Luv (hd ⊗ₜ[ℚ] (1 : FreeA2) + (1 : FreeA2) ⊗ₜ[ℚ] hd)
      rw [← hL_eq, ← hR_eq]
      exact hsc
    · have hhd_hom : hd ∈ FreeA2Homog d := by rw [← hhd_eq]; exact freeA2Proj_mem_homog d s
      rw [freeCoprod_homog_coeff d hd hhd_hom u v huv]
      simp only [map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply, freeA2_one_apply]
      have h1 : hd.coeff u * (if v = 1 then (1 : ℚ) else 0) = 0 := by
        split_ifs with hv1
        · subst hv1; rw [mul_one]; exact hhd_hom u (by simpa using huv)
        · rw [mul_zero]
      have h2 : (if u = 1 then (1 : ℚ) else 0) * hd.coeff v = 0 := by
        split_ifs with hu1
        · subst hu1; rw [one_mul]; exact hhd_hom v (by simpa using huv)
        · rw [zero_mul]
      rw [h1, h2, add_zero]
  let hd : ℕ → FreeA2 := fun d =>
    ∑ w : Fin d → Fin 2,
      truncCoeff (FreeMonoid.ofList (List.ofFn w))
        (by show (List.ofFn w).length < d + 1; simp) (expQ (d + 1) (x.1.1 (d + 1))) •
        MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn w)) (1 : ℚ)
  let qk : ℕ → FL2 := fun k =>
    ∑ d ∈ Finset.Icc 1 k, (d : ℚ)⁻¹ • betaMap (hd d)
  have hhd_hom : ∀ d, hd d ∈ FreeA2Homog d := by
    intro d z hz
    have hsum : ∀ (t : Finset (Fin d → Fin 2)) (F : (Fin d → Fin 2) → FreeA2),
        (∑ w ∈ t, F w).coeff z = ∑ w ∈ t, (F w).coeff z := by
      intro t F
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    dsimp only [hd]
    rw [hsum]
    apply Finset.sum_eq_zero; intro w _
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg, smul_zero]
    intro heq; have := congrArg FreeMonoid.length heq
    rw [freeMonoid_length_ofList_ofFn] at this; exact hz this.symm
  have hcompat : (fun k => (LieSubmodule.Quotient.mk (qk k) :
      FL2 ⧸ LieModule.lowerCentralSeries ℚ FL2 FL2 k)) ∈ CompletedLie FL2 := by
    intro k
    refine ⟨qk (k + 1), rfl, ?_⟩
    dsimp only
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, LieSubmodule.Quotient.mk_eq_zero']
    have hdiff : qk (k + 1) - qk k = ((k + 1 : ℕ) : ℚ)⁻¹ • betaMap (hd (k + 1)) := by
      simp only [qk, Finset.sum_Icc_succ_top (Nat.succ_pos k), add_sub_cancel_left]
    rw [hdiff]
    exact fl2Homog_le_lcs k (k + 1) le_rfl
      ((FL2Homog (k + 1)).smul_mem _ (betaMap_mem_FL2Homog (hhd_hom (k + 1))))
  refine ⟨⟨fun k => LieSubmodule.Quotient.mk (qk k), hcompat⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; funext n
  cases n with
  | zero =>
    rcases (augIdealPow F2 0).ringCon.mk'_surjective (x.1.1 0) with ⟨r, hr⟩
    rw [← hr]
    exact ((twoSidedIdeal_mk_eq_zero_iff (augIdealPow F2 0) r).mpr trivial).symm
  | succ k =>
    change logQ (k + 1) ((truncCon (k + 1)).mkₐ ℚ (lieToFreeA2 (qk k))) = x.1.1 (k + 1)
    apply (expEquiv (k + 1)).injective
    change expQ (k + 1) (logQ (k + 1) ((truncCon (k + 1)).mkₐ ℚ (lieToFreeA2 (qk k)))) =
      expQ (k + 1) (x.1.1 (k + 1))
    have hinv := AlgHom.congr_fun (expQ_comp_logQ (k + 1))
      ((truncCon (k + 1)).mkₐ ℚ (lieToFreeA2 (qk k)))
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
    rw [hinv]
    apply trunc_ext
    intro w hw
    rw [truncCoeff_mk]
    have hsum_lie : lieToFreeA2 (qk k) = ∑ d ∈ Finset.Icc 1 k, hd d := by
      simp only [qk, map_sum, map_smul]
      refine Finset.sum_congr rfl fun d hdm => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdm).1
      rw [lieToFreeA2_betaMap_prim (hhd_hom d) (hprim d hd1), smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
    rw [hsum_lie]
    have hsum_c : ∀ (t : Finset ℕ) (F : ℕ → FreeA2),
        (∑ d ∈ t, F d).coeff w = ∑ d ∈ t, (F d).coeff w := by
      intro t F
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    rw [hsum_c]
    by_cases hw0 : w.length = 0
    · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hw0)
      subst hw1
      have hLHS0 : ∑ d ∈ Finset.Icc 1 k, (hd d).coeff 1 = 0 :=
        Finset.sum_eq_zero fun d hdm =>
          hhd_hom d 1 (by show 0 ≠ d; have := (Finset.mem_Icc.mp hdm).1; omega)
      rw [hLHS0]
      rcases (augIdealPow F2 (k + 1)).ringCon.mk'_surjective (x.1.1 (k + 1)) with ⟨r, hr⟩
      have hr1 : (augIdealPow F2 1).ringCon.mkₐ ℚ r = x.1.1 1 :=
        completed_compat_le x.1 (Nat.succ_pos k) r hr
      have haug : augHom F2 r = 0 := by
        rw [malcev_aug_zero x, twoSidedIdeal_mk_eq_zero_iff, augIdealPow_one_eq] at hr1
        exact hr1
      have hr' : (augIdealPow F2 (k + 1)).ringCon.mkₐ ℚ r = x.1.1 (k + 1) := hr
      rw [← hr']
      symm
      exact (expRaw_coeff_one (Nat.succ_pos k) r).trans haug
    · have hw_pos : 1 ≤ w.length := Nat.pos_of_ne_zero hw0
      have hw_le : w.length ≤ k := Nat.lt_succ_iff.mp hw
      rw [Finset.sum_eq_single w.length]
      · have hhd_w : (hd w.length).coeff w =
            truncCoeff w (Nat.lt_succ_self w.length)
              (expQ (w.length + 1) (x.1.1 (w.length + 1))) := by
          have hsum2 : ∀ (t : Finset (Fin w.length → Fin 2)) (F : (Fin w.length → Fin 2) → FreeA2),
              (∑ z ∈ t, F z).coeff w = ∑ z ∈ t, (F z).coeff w := by
            intro t F
            induction t using Finset.cons_induction with
            | empty => simp
            | cons a t _ ih =>
              rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
          dsimp only [hd]
          rw [hsum2]
          let z0 : Fin w.length → Fin 2 := fun i => w.toList.get ⟨i.val, i.isLt⟩
          have hz0 : FreeMonoid.ofList (List.ofFn z0) = w := by
            apply FreeMonoid.toList.injective; rw [FreeMonoid.toList_ofList]
            apply List.ext_getElem; · simp; rfl
            · intro i h1 h2; simp [z0]
          rw [Finset.sum_eq_single z0]
          · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
              Finsupp.single_apply, if_pos hz0, smul_eq_mul, mul_one]
            rcases (truncCon (w.length + 1)).mk'_surjective
              (expQ (w.length + 1) (x.1.1 (w.length + 1))) with ⟨f, hf⟩
            have hf' : (truncCon (w.length + 1)).mkₐ ℚ f =
                expQ (w.length + 1) (x.1.1 (w.length + 1)) := hf
            rw [← hf', truncCoeff_mk, truncCoeff_mk, hz0]
          · intro z _ hne
            rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
              Finsupp.single_apply, if_neg, smul_zero]
            intro heq; apply hne
            exact List.ofFn_injective
              (by simpa using congrArg FreeMonoid.toList (heq.trans hz0.symm))
          · intro h; exact (h (Finset.mem_univ z0)).elim
        rw [hhd_w]
        rcases (augIdealPow F2 (k + 1)).ringCon.mk'_surjective (x.1.1 (k + 1)) with ⟨r, hr⟩
        have hr_w : (augIdealPow F2 (w.length + 1)).ringCon.mkₐ ℚ r = x.1.1 (w.length + 1) :=
          completed_compat_le x.1 (Nat.succ_le_succ hw_le) r hr
        have hr' : (augIdealPow F2 (k + 1)).ringCon.mkₐ ℚ r = x.1.1 (k + 1) := hr
        rw [← hr_w, ← hr']
        exact expRaw_trunc_compat (Nat.succ_le_succ hw_le) r w (Nat.lt_succ_self w.length)
      · intro d _ hne; exact hhd_hom d w (Ne.symm hne)
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨hw_pos, hw_le⟩)).elim

/-- Filtered Lie isomorphism `MalcevLie F2 ≃ₗ⁅ℚ⁆ CompletedLie FL2`. -/
def malcevEquivF2 : MalcevLie F2 ≃ₗ⁅ℚ⁆ CompletedLie FL2 :=
  (LieEquiv.ofBijective compFL2ToMalcev compFL2ToMalcev_bijective).symm

private lemma malcevEquivF2_filt (k : ℕ) (x : MalcevLie F2) :
    x.1.1 (k + 1) = 0 ↔ (malcevEquivF2 x).1 k = 0 := by
  set y := malcevEquivF2 x
  have hxy : compFL2ToMalcev y = x :=
    (LieEquiv.ofBijective compFL2ToMalcev compFL2ToMalcev_bijective).apply_symm_apply x
  rw [← hxy]
  change logQ (k + 1) (lieToTruncQ k (y.1 k)) = 0 ↔ y.1 k = 0
  constructor
  · intro h
    apply lieToTruncQ_injective k
    apply (expEquiv (k + 1)).symm.injective
    simpa [expEquiv] using h
  · intro h
    rw [h, map_zero, map_zero]

/-! #### D5: Quadratic presentation `Q4 ≃ₗ⁅ℚ⁆ L0`, `IsOneFormal G0`,
and `IsMalcevAssociatedGraded G0 L0` -/

/-- Quadratic relations `[of 0, of 2], [of 0, of 3], [of 1, of 2], [of 1, of 3]` in `FL_4`. -/
def relSet4 : Set (FreeLieAlgebra ℚ (Fin 4)) :=
  { ⁅FreeLieAlgebra.of ℚ (0 : Fin 4), FreeLieAlgebra.of ℚ 2⁆,
    ⁅FreeLieAlgebra.of ℚ (0 : Fin 4), FreeLieAlgebra.of ℚ 3⁆,
    ⁅FreeLieAlgebra.of ℚ (1 : Fin 4), FreeLieAlgebra.of ℚ 2⁆,
    ⁅FreeLieAlgebra.of ℚ (1 : Fin 4), FreeLieAlgebra.of ℚ 3⁆ }

abbrev Q4Ideal : LieIdeal ℚ (FreeLieAlgebra ℚ (Fin 4)) :=
  LieSubmodule.lieSpan ℚ (FreeLieAlgebra ℚ (Fin 4)) relSet4

abbrev Q4 : Type := FreeLieAlgebra ℚ (Fin 4) ⧸ Q4Ideal

private lemma relSet4_subset_bracketLen2 :
    relSet4 ⊆ (bracketLen2 4 : Set (FreeLieAlgebra ℚ (Fin 4))) := by
  intro x hx
  simp only [relSet4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Submodule.subset_span ⟨0, 2, rfl⟩
  · exact Submodule.subset_span ⟨0, 3, rfl⟩
  · exact Submodule.subset_span ⟨1, 2, rfl⟩
  · exact Submodule.subset_span ⟨1, 3, rfl⟩

/-- Raw Lie hom `FL_4 →ₗ⁅ℚ⁆ FL2 × FL2`. -/
def q4ToL0Raw : FreeLieAlgebra ℚ (Fin 4) →ₗ⁅ℚ⁆ L0 :=
  FreeLieAlgebra.lift ℚ fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => (FreeLieAlgebra.of ℚ 0, 0)
    | ⟨1, _⟩ => (FreeLieAlgebra.of ℚ 1, 0)
    | ⟨2, _⟩ => (0, FreeLieAlgebra.of ℚ 0)
    | ⟨3, _⟩ => (0, FreeLieAlgebra.of ℚ 1)

private lemma q4ToL0_ker : Q4Ideal ≤ q4ToL0Raw.ker := by
  rw [Q4Ideal, LieSubmodule.lieSpan_le]
  intro x hx
  simp only [relSet4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (change q4ToL0Raw ⁅_, _⁆ = 0; rw [LieHom.map_lie];
     simp only [q4ToL0Raw, FreeLieAlgebra.lift_of_apply];
     exact Prod.ext (lie_zero _) (zero_lie _))

/-- Forward Lie hom `Q4 →ₗ⁅ℚ⁆ L0`. -/
def q4ToL0 : Q4 →ₗ⁅ℚ⁆ L0 :=
  lieQuotLift Q4Ideal q4ToL0Raw q4ToL0_ker

/-- Left and right embeddings `FL2 →ₗ⁅ℚ⁆ Q4`. -/
def fl2ToQ4L : FL2 →ₗ⁅ℚ⁆ Q4 :=
  FreeLieAlgebra.lift ℚ fun i : Fin 2 =>
    LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℚ (if i = 0 then (0 : Fin 4) else 1))

def fl2ToQ4R : FL2 →ₗ⁅ℚ⁆ Q4 :=
  FreeLieAlgebra.lift ℚ fun i : Fin 2 =>
    LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℚ (if i = 0 then (2 : Fin 4) else 3))

private lemma fl2ToQ4L_of (i : Fin 2) :
    fl2ToQ4L (FreeLieAlgebra.of ℚ i) =
      LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℚ (if i = 0 then (0 : Fin 4) else 1)) := by
  simp [fl2ToQ4L]

private lemma fl2ToQ4R_of (i : Fin 2) :
    fl2ToQ4R (FreeLieAlgebra.of ℚ i) =
      LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℚ (if i = 0 then (2 : Fin 4) else 3)) := by
  simp [fl2ToQ4R]

private lemma fl2ToQ4_comm (u v : FL2) : ⁅fl2ToQ4L u, fl2ToQ4R v⁆ = 0 := by
  refine freeLie_induction (fun u => ∀ v : FL2, ⁅fl2ToQ4L u, fl2ToQ4R v⁆ = 0) ?_ ?_ ?_ ?_ ?_ u v
  · intro w; rw [map_zero, zero_lie]
  · intro i w
    refine freeLie_induction (fun w => ⁅fl2ToQ4L (FreeLieAlgebra.of ℚ i), fl2ToQ4R w⁆ = 0)
      ?_ ?_ ?_ ?_ ?_ w
    · rw [map_zero, lie_zero]
    · intro j
      fin_cases i <;> fin_cases j <;>
        (dsimp only; rw [fl2ToQ4L_of, fl2ToQ4R_of];
         rw [← LieSubmodule.Quotient.mk_bracket, LieSubmodule.Quotient.mk_eq_zero'];
         exact LieSubmodule.subset_lieSpan (by simp [relSet4]))
    · intro y₁ y₂ hy₁ hy₂; rw [map_add, lie_add, hy₁, hy₂, add_zero]
    · intro c y hy; rw [map_smul, lie_smul, hy, smul_zero]
    · intro y₁ y₂ hy₁ hy₂
      rw [LieHom.map_lie, leibniz_lie, hy₁, hy₂, zero_lie, lie_zero, add_zero]
  · intro x₁ x₂ hx₁ hx₂ w; rw [map_add, add_lie, hx₁ w, hx₂ w, add_zero]
  · intro c x hx w; rw [map_smul, smul_lie, hx w, smul_zero]
  · intro x₁ x₂ hx₁ hx₂ w
    rw [LieHom.map_lie]
    have hjac : ⁅⁅fl2ToQ4L x₁, fl2ToQ4L x₂⁆, fl2ToQ4R w⁆ =
        ⁅fl2ToQ4L x₁, ⁅fl2ToQ4L x₂, fl2ToQ4R w⁆⁆ - ⁅fl2ToQ4L x₂, ⁅fl2ToQ4L x₁, fl2ToQ4R w⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie (fl2ToQ4L x₁) (fl2ToQ4L x₂) (fl2ToQ4R w)).symm
    rw [hjac, hx₁ w, hx₂ w, lie_zero, lie_zero, sub_self]

private lemma l0ToQ4_map_add (a b : L0) :
    fl2ToQ4L (a.1 + b.1) + fl2ToQ4R (a.2 + b.2) =
      (fl2ToQ4L a.1 + fl2ToQ4R a.2) + (fl2ToQ4L b.1 + fl2ToQ4R b.2) := by
  rw [map_add, map_add, add_add_add_comm]

private lemma l0ToQ4_map_smul (c : ℚ) (a : L0) :
    fl2ToQ4L (c • a.1) + fl2ToQ4R (c • a.2) = c • (fl2ToQ4L a.1 + fl2ToQ4R a.2) := by
  rw [map_smul, map_smul, smul_add]

private lemma l0ToQ4_map_lie (a b : L0) :
    fl2ToQ4L ⁅a.1, b.1⁆ + fl2ToQ4R ⁅a.2, b.2⁆ =
      ⁅fl2ToQ4L a.1 + fl2ToQ4R a.2, fl2ToQ4L b.1 + fl2ToQ4R b.2⁆ := by
  rw [add_lie, lie_add, lie_add, fl2ToQ4_comm a.1 b.2,
    ← lie_skew (fl2ToQ4R a.2) (fl2ToQ4L b.1), fl2ToQ4_comm b.1 a.2,
    neg_zero, add_zero, zero_add, LieHom.map_lie, LieHom.map_lie]

/-- Backward Lie hom `L0 →ₗ⁅ℚ⁆ Q4`. -/
def l0ToQ4 : L0 →ₗ⁅ℚ⁆ Q4 where
  toFun p := fl2ToQ4L p.1 + fl2ToQ4R p.2
  map_add' := l0ToQ4_map_add
  map_smul' := l0ToQ4_map_smul
  map_lie' {a b} := l0ToQ4_map_lie a b

private lemma q4L0_left_inv (x : Q4) : l0ToQ4 (q4ToL0 x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    have hcomp : l0ToQ4.comp q4ToL0Raw = lieQuotMkHom Q4Ideal := by
      apply (FreeLieAlgebra.lift ℚ).symm.injective
      funext i
      fin_cases i <;>
        (simp [l0ToQ4, q4ToL0Raw, fl2ToQ4L, fl2ToQ4R]; rfl)
    exact congrArg (fun g : FreeLieAlgebra ℚ (Fin 4) →ₗ⁅ℚ⁆ Q4 => g u) hcomp

private lemma q4L0_right_inv (p : L0) : q4ToL0 (l0ToQ4 p) = p := by
  have hL : q4ToL0.comp fl2ToQ4L = LieHom.inl ℚ FL2 FL2 := by
    apply (FreeLieAlgebra.lift ℚ).symm.injective
    funext i
    fin_cases i <;>
      (dsimp only; change q4ToL0 (fl2ToQ4L (FreeLieAlgebra.of ℚ _)) = _;
       rw [fl2ToQ4L_of];
       change q4ToL0Raw (FreeLieAlgebra.of ℚ _) = _;
       simp [q4ToL0Raw])
  have hR : q4ToL0.comp fl2ToQ4R = LieHom.inr ℚ FL2 FL2 := by
    apply (FreeLieAlgebra.lift ℚ).symm.injective
    funext i
    fin_cases i <;>
      (dsimp only; change q4ToL0 (fl2ToQ4R (FreeLieAlgebra.of ℚ _)) = _;
       rw [fl2ToQ4R_of];
       change q4ToL0Raw (FreeLieAlgebra.of ℚ _) = _;
       simp [q4ToL0Raw])
  change q4ToL0 (fl2ToQ4L p.1 + fl2ToQ4R p.2) = p
  rw [map_add]
  have h1 := congrArg (fun g : FL2 →ₗ⁅ℚ⁆ L0 => g p.1) hL
  have h2 := congrArg (fun g : FL2 →ₗ⁅ℚ⁆ L0 => g p.2) hR
  change (q4ToL0.comp fl2ToQ4L) p.1 + (q4ToL0.comp fl2ToQ4R) p.2 = p
  rw [h1, h2]
  exact Prod.ext (add_zero p.1) (zero_add p.2)

/-- Lie algebra isomorphism `Q4 ≃ₗ⁅ℚ⁆ L0`. -/
def equivQ4L0 : Q4 ≃ₗ⁅ℚ⁆ L0 where
  toFun := q4ToL0
  invFun := l0ToQ4
  left_inv := q4L0_left_inv
  right_inv := q4L0_right_inv
  map_add' := q4ToL0.map_add'
  map_smul' := q4ToL0.map_smul'
  map_lie' := q4ToL0.map_lie'

/-! #### Functoriality of `CompletedLie` under `LieEquiv` and products -/

private lemma lieHom_maps_lcs {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (f : L₁ →ₗ⁅ℚ⁆ L₂) (k : ℕ) {x : L₁}
    (hx : x ∈ LieModule.lowerCentralSeries ℚ L₁ L₁ k) :
    f x ∈ LieModule.lowerCentralSeries ℚ L₂ L₂ k := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, _, b, hb, rfl⟩
      rw [LieHom.map_lie, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial (ih hb)
    · rw [map_zero]; exact (LieModule.lowerCentralSeries ℚ L₂ L₂ (k + 1)).zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact (LieModule.lowerCentralSeries _ _ _ _).add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact (LieModule.lowerCentralSeries _ _ _ _).smul_mem c hu

private lemma mapLcsQuot_ker {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (f : L₁ →ₗ⁅ℚ⁆ L₂) (k : ℕ) :
    LieModule.lowerCentralSeries ℚ L₁ L₁ k ≤
      ((lieQuotMkHom (LieModule.lowerCentralSeries ℚ L₂ L₂ k)).comp f).ker :=
  fun x hx => by
    change LieSubmodule.Quotient.mk (f x) = 0
    rw [LieSubmodule.Quotient.mk_eq_zero']
    exact lieHom_maps_lcs f k hx

def mapLcsQuot {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (f : L₁ →ₗ⁅ℚ⁆ L₂) (k : ℕ) :
    (L₁ ⧸ LieModule.lowerCentralSeries ℚ L₁ L₁ k) →ₗ⁅ℚ⁆
      (L₂ ⧸ LieModule.lowerCentralSeries ℚ L₂ L₂ k) :=
  lieQuotLift (LieModule.lowerCentralSeries ℚ L₁ L₁ k)
    ((lieQuotMkHom (LieModule.lowerCentralSeries ℚ L₂ L₂ k)).comp f)
    (mapLcsQuot_ker f k)

private lemma mapCompletedLie_mem {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (f : L₁ →ₗ⁅ℚ⁆ L₂) (x : CompletedLie L₁) :
    (fun k => mapLcsQuot f k (x.1 k)) ∈ CompletedLie L₂ := by
  intro k
  rcases x.2 k with ⟨q, h1, h2⟩
  exact ⟨f q, by dsimp only; rw [← h1]; rfl, by dsimp only; rw [← h2]; rfl⟩

def mapCompletedLie {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (f : L₁ →ₗ⁅ℚ⁆ L₂) :
    CompletedLie L₁ →ₗ⁅ℚ⁆ CompletedLie L₂ where
  toFun x := ⟨fun k => mapLcsQuot f k (x.1 k), mapCompletedLie_mem f x⟩
  map_add' x y := Subtype.ext (funext fun k => map_add (mapLcsQuot f k) (x.1 k) (y.1 k))
  map_smul' c x := Subtype.ext (funext fun k => map_smul (mapLcsQuot f k) c (x.1 k))
  map_lie' {x y} := Subtype.ext (funext fun k =>
    (mapLcsQuot f k).map_lie' (x := x.1 k) (y := y.1 k))

private lemma mapCompletedLie_left_inv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (e : L₁ ≃ₗ⁅ℚ⁆ L₂) (x : CompletedLie L₁) :
    mapCompletedLie e.symm.toLieHom (mapCompletedLie e.toLieHom x) = x := by
  apply Subtype.ext; funext k
  rcases Submodule.Quotient.mk_surjective
    (LieModule.lowerCentralSeries ℚ L₁ L₁ k).toSubmodule (x.1 k) with ⟨q, hq⟩
  change mapLcsQuot e.symm.toLieHom k (mapLcsQuot e.toLieHom k (x.1 k)) = x.1 k
  rw [← hq]
  change LieSubmodule.Quotient.mk (N := LieModule.lowerCentralSeries ℚ L₁ L₁ k) (e.symm (e q)) =
    LieSubmodule.Quotient.mk q
  rw [e.symm_apply_apply]

private lemma mapCompletedLie_right_inv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (e : L₁ ≃ₗ⁅ℚ⁆ L₂) (y : CompletedLie L₂) :
    mapCompletedLie e.toLieHom (mapCompletedLie e.symm.toLieHom y) = y := by
  apply Subtype.ext; funext k
  rcases Submodule.Quotient.mk_surjective
    (LieModule.lowerCentralSeries ℚ L₂ L₂ k).toSubmodule (y.1 k) with ⟨q, hq⟩
  change mapLcsQuot e.toLieHom k (mapLcsQuot e.symm.toLieHom k (y.1 k)) = y.1 k
  rw [← hq]
  change LieSubmodule.Quotient.mk (N := LieModule.lowerCentralSeries ℚ L₂ L₂ k) (e (e.symm q)) =
    LieSubmodule.Quotient.mk q
  rw [e.apply_symm_apply]

def completedLieCongr {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (e : L₁ ≃ₗ⁅ℚ⁆ L₂) :
    CompletedLie L₁ ≃ₗ⁅ℚ⁆ CompletedLie L₂ where
  toFun := mapCompletedLie e.toLieHom
  invFun := mapCompletedLie e.symm.toLieHom
  left_inv := mapCompletedLie_left_inv e
  right_inv := mapCompletedLie_right_inv e
  map_add' := (mapCompletedLie e.toLieHom).map_add'
  map_smul' := (mapCompletedLie e.toLieHom).map_smul'
  map_lie' := (mapCompletedLie e.toLieHom).map_lie'

private lemma completedLieCongr_filt {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂] (e : L₁ ≃ₗ⁅ℚ⁆ L₂) (k : ℕ) (x : CompletedLie L₁) :
    x.1 k = 0 ↔ (completedLieCongr e x).1 k = 0 := by
  constructor
  · intro h; change mapLcsQuot e.toLieHom k (x.1 k) = 0; rw [h, map_zero]
  · intro h
    have hback := congrFun (congrArg Subtype.val (mapCompletedLie_left_inv e x)) k
    change mapLcsQuot e.symm.toLieHom k ((completedLieCongr e x).1 k) = x.1 k at hback
    rw [h, map_zero] at hback
    exact hback.symm

/-- `CompletedLie L0 ≃ₗ⁅ℚ⁆ CompletedLie FL2 × CompletedLie FL2`. -/
def completedLieL0ToProd : CompletedLie L0 →ₗ⁅ℚ⁆ CompletedLie FL2 × CompletedLie FL2 :=
  (mapCompletedLie (LieHom.fst ℚ FL2 FL2)).prod (mapCompletedLie (LieHom.snd ℚ FL2 FL2))

private lemma completedLieProd_comm (x y : CompletedLie FL2) :
    ⁅mapCompletedLie (LieHom.inl ℚ FL2 FL2) x, mapCompletedLie (LieHom.inr ℚ FL2 FL2) y⁆ = 0 := by
  apply Subtype.ext; funext k
  rcases Submodule.Quotient.mk_surjective
    (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (x.1 k) with ⟨u, hu⟩
  rcases Submodule.Quotient.mk_surjective
    (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (y.1 k) with ⟨v, hv⟩
  change ⁅mapLcsQuot (LieHom.inl ℚ FL2 FL2) k (x.1 k),
    mapLcsQuot (LieHom.inr ℚ FL2 FL2) k (y.1 k)⁆ = 0
  rw [← hu, ← hv]
  change LieSubmodule.Quotient.mk ⁅((u, (0 : FL2)) : L0), ((0 : FL2), v)⁆ = 0
  have h0 : ⁅((u, (0 : FL2)) : L0), ((0 : FL2), v)⁆ = 0 := Prod.ext (lie_zero u) (zero_lie v)
  rw [h0]; rfl

private lemma completedLieProdToL0_map_add (a b : CompletedLie FL2 × CompletedLie FL2) :
    mapCompletedLie (LieHom.inl ℚ FL2 FL2) (a.1 + b.1) +
      mapCompletedLie (LieHom.inr ℚ FL2 FL2) (a.2 + b.2) =
    (mapCompletedLie (LieHom.inl ℚ FL2 FL2) a.1 + mapCompletedLie (LieHom.inr ℚ FL2 FL2) a.2) +
    (mapCompletedLie (LieHom.inl ℚ FL2 FL2) b.1 + mapCompletedLie (LieHom.inr ℚ FL2 FL2) b.2) := by
  rw [map_add, map_add, add_add_add_comm]

private lemma completedLieProdToL0_map_smul (c : ℚ) (a : CompletedLie FL2 × CompletedLie FL2) :
    mapCompletedLie (LieHom.inl ℚ FL2 FL2) (c • a.1) +
      mapCompletedLie (LieHom.inr ℚ FL2 FL2) (c • a.2) =
    c • (mapCompletedLie (LieHom.inl ℚ FL2 FL2) a.1 +
      mapCompletedLie (LieHom.inr ℚ FL2 FL2) a.2) := by
  rw [map_smul, map_smul, smul_add]

private lemma completedLieProdToL0_map_lie (a b : CompletedLie FL2 × CompletedLie FL2) :
    mapCompletedLie (LieHom.inl ℚ FL2 FL2) ⁅a.1, b.1⁆ +
      mapCompletedLie (LieHom.inr ℚ FL2 FL2) ⁅a.2, b.2⁆ =
    ⁅mapCompletedLie (LieHom.inl ℚ FL2 FL2) a.1 + mapCompletedLie (LieHom.inr ℚ FL2 FL2) a.2,
     mapCompletedLie (LieHom.inl ℚ FL2 FL2) b.1 + mapCompletedLie (LieHom.inr ℚ FL2 FL2) b.2⁆ := by
  rw [add_lie, lie_add, lie_add, completedLieProd_comm a.1 b.2,
    ← lie_skew (mapCompletedLie (LieHom.inr ℚ FL2 FL2) a.2)
      (mapCompletedLie (LieHom.inl ℚ FL2 FL2) b.1),
    completedLieProd_comm b.1 a.2, neg_zero, add_zero, zero_add, LieHom.map_lie, LieHom.map_lie]

def completedLieProdToL0 : CompletedLie FL2 × CompletedLie FL2 →ₗ⁅ℚ⁆ CompletedLie L0 where
  toFun p := mapCompletedLie (LieHom.inl ℚ FL2 FL2) p.1 + mapCompletedLie (LieHom.inr ℚ FL2 FL2) p.2
  map_add' := completedLieProdToL0_map_add
  map_smul' := completedLieProdToL0_map_smul
  map_lie' {a b} := completedLieProdToL0_map_lie a b

private lemma completedLieProd_left_inv (x : CompletedLie L0) :
    completedLieProdToL0 (completedLieL0ToProd x) = x := by
  apply Subtype.ext; funext k
  rcases Submodule.Quotient.mk_surjective
    (LieModule.lowerCentralSeries ℚ L0 L0 k).toSubmodule (x.1 k) with ⟨⟨u, v⟩, h⟩
  change mapLcsQuot (LieHom.inl ℚ FL2 FL2) k (mapLcsQuot (LieHom.fst ℚ FL2 FL2) k (x.1 k)) +
    mapLcsQuot (LieHom.inr ℚ FL2 FL2) k (mapLcsQuot (LieHom.snd ℚ FL2 FL2) k (x.1 k)) = x.1 k
  rw [← h]
  change LieSubmodule.Quotient.mk (((u, (0 : FL2)) : L0) + ((0 : FL2), v)) =
    LieSubmodule.Quotient.mk (u, v)
  congr 1; exact Prod.ext (add_zero u) (zero_add v)

private lemma completedLieProd_right_inv (p : CompletedLie FL2 × CompletedLie FL2) :
    completedLieL0ToProd (completedLieProdToL0 p) = p := by
  apply Prod.ext <;> (apply Subtype.ext; funext k)
  · rcases Submodule.Quotient.mk_surjective
      (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (p.1.1 k) with ⟨u, hu⟩
    rcases Submodule.Quotient.mk_surjective
      (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (p.2.1 k) with ⟨v, hv⟩
    change mapLcsQuot (LieHom.fst ℚ FL2 FL2) k
      (mapLcsQuot (LieHom.inl ℚ FL2 FL2) k (p.1.1 k) +
        mapLcsQuot (LieHom.inr ℚ FL2 FL2) k (p.2.1 k)) = p.1.1 k
    rw [map_add, ← hu, ← hv]
    change LieSubmodule.Quotient.mk u + LieSubmodule.Quotient.mk (0 : FL2) =
      LieSubmodule.Quotient.mk u
    simp
  · rcases Submodule.Quotient.mk_surjective
      (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (p.1.1 k) with ⟨u, hu⟩
    rcases Submodule.Quotient.mk_surjective
      (LieModule.lowerCentralSeries ℚ FL2 FL2 k).toSubmodule (p.2.1 k) with ⟨v, hv⟩
    change mapLcsQuot (LieHom.snd ℚ FL2 FL2) k
      (mapLcsQuot (LieHom.inl ℚ FL2 FL2) k (p.1.1 k) +
        mapLcsQuot (LieHom.inr ℚ FL2 FL2) k (p.2.1 k)) = p.2.1 k
    rw [map_add, ← hu, ← hv]
    change LieSubmodule.Quotient.mk (0 : FL2) + LieSubmodule.Quotient.mk v =
      LieSubmodule.Quotient.mk v
    simp

def completedLieProdEquiv : CompletedLie L0 ≃ₗ⁅ℚ⁆ CompletedLie FL2 × CompletedLie FL2 where
  toFun := completedLieL0ToProd
  invFun := completedLieProdToL0
  left_inv := completedLieProd_left_inv
  right_inv := completedLieProd_right_inv
  map_add' := completedLieL0ToProd.map_add'
  map_smul' := completedLieL0ToProd.map_smul'
  map_lie' := completedLieL0ToProd.map_lie'

private lemma completedLieProdEquiv_filt (k : ℕ) (x : CompletedLie L0) :
    x.1 k = 0 ↔ (completedLieProdEquiv x).1.1 k = 0 ∧ (completedLieProdEquiv x).2.1 k = 0 := by
  constructor
  · intro hx
    exact ⟨by change mapLcsQuot _ k (x.1 k) = 0; rw [hx, map_zero],
           by change mapLcsQuot _ k (x.1 k) = 0; rw [hx, map_zero]⟩
  · rintro ⟨h1, h2⟩
    have hback := congrFun (congrArg Subtype.val (completedLieProd_left_inv x)) k
    change mapLcsQuot _ k ((completedLieProdEquiv x).1.1 k) +
      mapLcsQuot _ k ((completedLieProdEquiv x).2.1 k) = x.1 k at hback
    rw [h1, h2, map_zero, map_zero, add_zero] at hback
    exact hback.symm

/-- Product congruence for Lie algebra equivalences. -/
def lieEquivProdCongr {A B C D : Type*} [LieRing A] [LieAlgebra ℚ A] [LieRing B] [LieAlgebra ℚ B]
    [LieRing C] [LieAlgebra ℚ C] [LieRing D] [LieAlgebra ℚ D]
    (e₁ : A ≃ₗ⁅ℚ⁆ C) (e₂ : B ≃ₗ⁅ℚ⁆ D) : (A × B) ≃ₗ⁅ℚ⁆ (C × D) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (e₁.map_add' p.1 q.1) (e₂.map_add' p.2 q.2)
  map_smul' c p := Prod.ext (e₁.map_smul' c p.1) (e₂.map_smul' c p.2)
  map_lie' {p q} := Prod.ext (e₁.map_lie' (x := p.1) (y := q.1)) (e₂.map_lie' (x := p.2) (y := q.2))

/-- Composite filtered Lie isomorphism `MalcevLie G0 ≃ₗ⁅ℚ⁆ CompletedLie FL2 × CompletedLie FL2`. -/
def malcevG0ToProdFL2 : MalcevLie G0 ≃ₗ⁅ℚ⁆ CompletedLie FL2 × CompletedLie FL2 :=
  (malcevEquivG0P2.trans malcevEquivP2).trans (lieEquivProdCongr malcevEquivF2 malcevEquivF2)

private lemma malcevG0ToProdFL2_filt (k : ℕ) (x : MalcevLie G0) :
    x.1.1 (k + 1) = 0 ↔ (malcevG0ToProdFL2 x).1.1 k = 0 ∧ (malcevG0ToProdFL2 x).2.1 k = 0 := by
  rw [malcevEquivG0P2_filt, malcevEquivP2_filt, malcevEquivF2_filt, malcevEquivF2_filt]
  rfl

private lemma G0_isOneFormal : IsOneFormal G0 := by
  refine ⟨4, relSet4, relSet4_subset_bracketLen2, ?_⟩
  let e : MalcevLie G0 ≃ₗ⁅ℚ⁆ CompletedLie Q4 :=
    (malcevG0ToProdFL2.trans completedLieProdEquiv.symm).trans
      (completedLieCongr equivQ4L0.symm)
  refine ⟨e, fun k x => ?_⟩
  rw [malcevG0ToProdFL2_filt k x]
  change _ ↔ ((completedLieCongr equivQ4L0.symm)
    (completedLieProdEquiv.symm (malcevG0ToProdFL2 x))).1 k = 0
  have h1 := (completedLieCongr_filt equivQ4L0.symm k
    (completedLieProdEquiv.symm (malcevG0ToProdFL2 x))).symm
  rw [h1]
  have h2 := completedLieProdEquiv_filt k (completedLieProdEquiv.symm (malcevG0ToProdFL2 x))
  rw [completedLieProdEquiv.apply_symm_apply] at h2
  exact h2.symm

/-! #### Associated graded Lie algebra `IsMalcevAssociatedGraded G0 L0` -/

private lemma fl2Proj_vanishes_on_lcs (n : ℕ) (u : FL2)
    (hu : u ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 (n + 1)) :
    fl2Proj (n + 1) u = 0 := by
  have h0 := (lcs_mem_iff_trunc_zero (n + 1) u).mp hu
  have hp0 : freeA2Proj (n + 1) (lieToFreeA2 u) = 0 := by
    apply MonoidAlgebra.ext; ext w
    rw [freeA2Proj_coeff]
    split_ifs with hw
    · have hwlt : w.length < n + 2 := by omega
      have := congrArg (truncCoeff w hwlt) h0
      rw [truncCoeff_mk] at this
      exact this
    · rfl
  change ((n + 1 : ℕ) : ℚ)⁻¹ • betaMap (freeA2Proj (n + 1) (lieToFreeA2 u)) = 0
  rw [hp0, map_zero, smul_zero]

/-- Degree-`(n + 1)` component extraction `FL2 ⧸ LCS (n + 1) →ₗ[ℚ] FL2`. -/
def fl2QuotProj (n : ℕ) :
    (FL2 ⧸ LieModule.lowerCentralSeries ℚ FL2 FL2 (n + 1)) →ₗ[ℚ] FL2 :=
  Submodule.liftQ _ (fl2Proj (n + 1)) (fun u hu =>
    LinearMap.mem_ker.mpr (fl2Proj_vanishes_on_lcs n u hu))

private lemma grMapG0_map_add (n : ℕ) (x y : malcevFiltration G0 (n + 1)) :
    (fl2QuotProj n ((malcevG0ToProdFL2 (x + y).1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 (x + y).1).2.1 (n + 1))) =
    (fl2QuotProj n ((malcevG0ToProdFL2 x.1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 x.1).2.1 (n + 1))) +
    (fl2QuotProj n ((malcevG0ToProdFL2 y.1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 y.1).2.1 (n + 1))) := by
  apply Prod.ext
  · change fl2QuotProj n ((malcevG0ToProdFL2 (x.1 + y.1)).1.1 (n + 1)) = _
    rw [map_add]; exact map_add (fl2QuotProj n) _ _
  · change fl2QuotProj n ((malcevG0ToProdFL2 (x.1 + y.1)).2.1 (n + 1)) = _
    rw [map_add]; exact map_add (fl2QuotProj n) _ _

private lemma grMapG0_map_smul (n : ℕ) (c : ℚ) (x : malcevFiltration G0 (n + 1)) :
    (fl2QuotProj n ((malcevG0ToProdFL2 (c • x).1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 (c • x).1).2.1 (n + 1))) =
    c • (fl2QuotProj n ((malcevG0ToProdFL2 x.1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 x.1).2.1 (n + 1))) := by
  apply Prod.ext
  · have h : (malcevG0ToProdFL2 (c • x).1).1.1 (n + 1) =
        c • (malcevG0ToProdFL2 x.1).1.1 (n + 1) :=
      congrFun (congrArg (fun p : CompletedLie FL2 × CompletedLie FL2 => p.1.1)
        (malcevG0ToProdFL2.map_smul' c x.1)) (n + 1)
    rw [h]; exact map_smul (fl2QuotProj n) c _
  · have h : (malcevG0ToProdFL2 (c • x).1).2.1 (n + 1) =
        c • (malcevG0ToProdFL2 x.1).2.1 (n + 1) :=
      congrFun (congrArg (fun p : CompletedLie FL2 × CompletedLie FL2 => p.2.1)
        (malcevG0ToProdFL2.map_smul' c x.1)) (n + 1)
    rw [h]; exact map_smul (fl2QuotProj n) c _

/-- Degree-`(n + 1)` graded piece map `malcevFiltration G0 (n + 1) →ₗ[ℚ] L0`. -/
def grMapG0 (n : ℕ) : malcevFiltration G0 (n + 1) →ₗ[ℚ] L0 where
  toFun x :=
    (fl2QuotProj n ((malcevG0ToProdFL2 x.1).1.1 (n + 1)),
     fl2QuotProj n ((malcevG0ToProdFL2 x.1).2.1 (n + 1)))
  map_add' := grMapG0_map_add n
  map_smul' := grMapG0_map_smul n

private lemma G0_isMalcevAssociatedGraded : IsMalcevAssociatedGraded G0 L0 := by
  refine ⟨grMapG0, ?_, ?_, ?_⟩
  · -- Kernel equals `F_{n+2}` inside `F_{n+1}`
    intro n
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change (fl2QuotProj n ((malcevG0ToProdFL2 x).1.1 (n + 1)),
        fl2QuotProj n ((malcevG0ToProdFL2 x).2.1 (n + 1))) = (0, 0) ↔
      x.1.1 (n + 2) = 0
    rw [Prod.mk.injEq, malcevG0ToProdFL2_filt (n + 1) x]
    have hx_k : (malcevG0ToProdFL2 x).1.1 n = 0 ∧ (malcevG0ToProdFL2 x).2.1 n = 0 :=
      (malcevG0ToProdFL2_filt n x).mp hx
    have hcomp_iff : ∀ (y : CompletedLie FL2), y.1 n = 0 →
        (fl2QuotProj n (y.1 (n + 1)) = 0 ↔ y.1 (n + 1) = 0) := by
      intro y hyn
      rcases y.2 n with ⟨u, hu1, hu2⟩
      rw [← hu1]
      change fl2Proj (n + 1) u = 0 ↔ LieSubmodule.Quotient.mk u = 0
      rw [LieSubmodule.Quotient.mk_eq_zero', lcs_mem_iff_trunc_zero]
      have hu_n : u ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 n := by
        rw [← LieSubmodule.Quotient.mk_eq_zero', hu2, hyn]
      have hu_tr : (truncCon (n + 1)).mkₐ ℚ (lieToFreeA2 u) = 0 :=
        (lcs_mem_iff_trunc_zero n u).mp hu_n
      constructor
      · intro hpn
        apply trunc_ext; intro w hw
        rw [truncCoeff_mk]
        by_cases hwl : w.length < n + 1
        · have := congrArg (truncCoeff w hwl) hu_tr
          rw [truncCoeff_mk] at this
          exact this
        · have hweq : w.length = n + 1 := by omega
          have h1 : lieToFreeA2 (fl2Proj (n + 1) u) = freeA2Proj (n + 1) (lieToFreeA2 u) := by
            change lieToFreeA2
              (((n + 1 : ℕ) : ℚ)⁻¹ • betaMap (freeA2Proj (n + 1) (lieToFreeA2 u))) = _
            have hprim_u : freeCoprod (freeA2Proj (n + 1) (lieToFreeA2 u)) =
                freeA2Proj (n + 1) (lieToFreeA2 u) ⊗ₜ[ℚ] (1 : FreeA2) +
                (1 : FreeA2) ⊗ₜ[ℚ] freeA2Proj (n + 1) (lieToFreeA2 u) := by
              rcases fl2_eq_sum_fl2Proj u with ⟨N, hu_sum⟩
              have hproj_eq : freeA2Proj (n + 1) (lieToFreeA2 u) =
                  lieToFreeA2 (fl2Proj (n + 1) u) := by
                have h2 : ∀ d, freeA2Proj (n + 1) (lieToFreeA2 (fl2Proj d u)) =
                    if d = n + 1 then lieToFreeA2 (fl2Proj (n + 1) u) else 0 := by
                  intro d
                  split_ifs with hd
                  · subst hd
                    exact freeA2Proj_eq_self_of_homog (lieToFreeA2_homog (fl2Proj_mem_homog _ u))
                  · apply MonoidAlgebra.ext; ext z; rw [freeA2Proj_coeff]
                    split_ifs with hz
                    · exact lieToFreeA2_homog (fl2Proj_mem_homog d u) z (by omega)
                    · rfl
                by_cases hN : n + 1 ≤ N
                · conv_lhs => rw [hu_sum]
                  rw [map_sum, map_sum, Finset.sum_eq_single (n + 1)]
                  · rw [h2, if_pos rfl]
                  · intro d _ hne; rw [h2, if_neg hne]
                  · intro h; exact (h (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hN⟩)).elim
                · have h0 : fl2Proj (n + 1) u = 0 := by
                    conv_lhs => rw [hu_sum]
                    rw [map_sum]
                    exact Finset.sum_eq_zero fun d hd =>
                      fl2Proj_of_homog_ne (by have := (Finset.mem_Icc.mp hd).2; omega)
                        (fl2Proj_mem_homog d u)
                  have h0' : freeA2Proj (n + 1) (lieToFreeA2 u) = 0 := by
                    conv_lhs => rw [hu_sum]
                    rw [map_sum, map_sum]
                    exact Finset.sum_eq_zero fun d hd => by
                      rw [h2, if_neg (by have := (Finset.mem_Icc.mp hd).2; omega)]
                  rw [h0, h0', map_zero]
              rw [hproj_eq]
              exact lieToFreeA2_prim _
            rw [map_smul, lieToFreeA2_betaMap_prim (freeA2Proj_mem_homog _ _) hprim_u, smul_smul,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
          rw [hpn, map_zero] at h1
          have hw0 : (freeA2Proj (n + 1) (lieToFreeA2 u)).coeff w = 0 := by rw [← h1]; rfl
          rw [freeA2Proj_coeff, if_pos hweq] at hw0
          exact hw0
      · intro h0
        exact fl2Proj_vanishes_on_lcs n u ((lcs_mem_iff_trunc_zero (n + 1) u).mpr h0)
    rw [hcomp_iff _ hx_k.1, hcomp_iff _ hx_k.2]
  · -- Internal direct sum `L0 = ⨁_n range (grMapG0 n)`
    have hrange : ∀ n : ℕ, LinearMap.range (grMapG0 n) =
        (FL2Homog (n + 1)).prod (FL2Homog (n + 1)) := by
      intro n
      apply le_antisymm
      · rintro _ ⟨⟨x, _⟩, rfl⟩
        rcases Submodule.Quotient.mk_surjective
          (LieModule.lowerCentralSeries ℚ FL2 FL2 (n + 1)).toSubmodule
          ((malcevG0ToProdFL2 x).1.1 (n + 1)) with ⟨u, hu⟩
        rcases Submodule.Quotient.mk_surjective
          (LieModule.lowerCentralSeries ℚ FL2 FL2 (n + 1)).toSubmodule
          ((malcevG0ToProdFL2 x).2.1 (n + 1)) with ⟨v, hv⟩
        change (fl2QuotProj n _, fl2QuotProj n _) ∈ (FL2Homog (n + 1)).prod (FL2Homog (n + 1))
        rw [← hu, ← hv]
        exact ⟨fl2Proj_mem_homog (n + 1) u, fl2Proj_mem_homog (n + 1) v⟩
      · rintro ⟨u, v⟩ ⟨hu, hv⟩
        let yL : CompletedLie FL2 :=
          ⟨fun k => LieSubmodule.Quotient.mk u, fun _ => ⟨u, rfl, rfl⟩⟩
        let yR : CompletedLie FL2 :=
          ⟨fun k => LieSubmodule.Quotient.mk v, fun _ => ⟨v, rfl, rfl⟩⟩
        let x : MalcevLie G0 := malcevG0ToProdFL2.symm (yL, yR)
        have hx : x ∈ malcevFiltration G0 (n + 1) := by
          change x.1.1 (n + 1) = 0
          rw [malcevG0ToProdFL2_filt n x, malcevG0ToProdFL2.apply_symm_apply]
          exact ⟨LieSubmodule.Quotient.mk_eq_zero'.mpr (fl2Homog_le_lcs n (n + 1) le_rfl hu),
                 LieSubmodule.Quotient.mk_eq_zero'.mpr (fl2Homog_le_lcs n (n + 1) le_rfl hv)⟩
        refine ⟨⟨x, hx⟩, ?_⟩
        change (fl2QuotProj n ((malcevG0ToProdFL2 x).1.1 (n + 1)),
            fl2QuotProj n ((malcevG0ToProdFL2 x).2.1 (n + 1))) = (u, v)
        rw [malcevG0ToProdFL2.apply_symm_apply]
        exact Prod.ext (fl2Proj_of_homog (Nat.succ_pos n) hu) (fl2Proj_of_homog (Nat.succ_pos n) hv)
    simp_rw [hrange]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro n
      rw [Submodule.disjoint_def]
      rintro ⟨u, v⟩ h1 h2
      let P : L0 →ₗ[ℚ] L0 := (fl2Proj (n + 1)).prodMap (fl2Proj (n + 1))
      have hle : (⨆ (j : ℕ) (_ : j ≠ n), (FL2Homog (j + 1)).prod (FL2Homog (j + 1))) ≤
          LinearMap.ker P := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact Prod.ext (fl2Proj_of_homog_ne (by omega) ha) (fl2Proj_of_homog_ne (by omega) hb)
      have h0 : P (u, v) = 0 := hle h2
      exact Prod.ext
        ((fl2Proj_of_homog (Nat.succ_pos n) h1.1).symm.trans (congrArg Prod.fst h0))
        ((fl2Proj_of_homog (Nat.succ_pos n) h1.2).symm.trans (congrArg Prod.snd h0))
    · rw [eq_top_iff]
      rintro ⟨u, v⟩ _
      rcases fl2_eq_sum_fl2Proj u with ⟨Nu, hu⟩
      rcases fl2_eq_sum_fl2Proj v with ⟨Nv, hv⟩
      have hsplit : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
      rw [hsplit]
      refine Submodule.add_mem _ ?_ ?_
      · rw [hu]
        have hsumL : ∀ (s : Finset ℕ) (f : ℕ → FL2),
            (∑ d ∈ s, f d, (0 : FL2)) = ∑ d ∈ s, (f d, (0 : FL2)) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a t _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            exact Prod.ext rfl (add_zero (0 : FL2)).symm
        rw [hsumL]
        refine Submodule.sum_mem _ fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        refine Submodule.mem_iSup_of_mem (d - 1) ?_
        have hidx : d - 1 + 1 = d := by omega
        rw [hidx]
        exact ⟨fl2Proj_mem_homog d u, (FL2Homog d).zero_mem⟩
      · rw [hv]
        have hsumR : ∀ (s : Finset ℕ) (f : ℕ → FL2),
            ((0 : FL2), ∑ d ∈ s, f d) = ∑ d ∈ s, ((0 : FL2), f d) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a t _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ← ih]
            exact Prod.ext (add_zero (0 : FL2)).symm rfl
        rw [hsumR]
        refine Submodule.sum_mem _ fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        refine Submodule.mem_iSup_of_mem (d - 1) ?_
        have hidx : d - 1 + 1 = d := by omega
        rw [hidx]
        exact ⟨(FL2Homog d).zero_mem, fl2Proj_mem_homog d v⟩
  · -- Bracket compatibility
    intro m n ⟨x, hx⟩ ⟨y, hy⟩ ⟨xy, hxy⟩ heq
    have hx_k := (malcevG0ToProdFL2_filt m x).mp hx
    have hy_k := (malcevG0ToProdFL2_filt n y).mp hy
    have hcomp_br : ∀ (a b : CompletedLie FL2), a.1 m = 0 → b.1 n = 0 →
        ⁅fl2QuotProj m (a.1 (m + 1)), fl2QuotProj n (b.1 (n + 1))⁆ =
        fl2QuotProj (m + n + 1) (⁅a, b⁆.1 (m + n + 2)) := by
      intro a b ham hbn
      rcases Submodule.Quotient.mk_surjective
        (LieModule.lowerCentralSeries ℚ FL2 FL2 (m + n + 2)).toSubmodule
        (a.1 (m + n + 2)) with ⟨u, hu⟩
      rcases Submodule.Quotient.mk_surjective
        (LieModule.lowerCentralSeries ℚ FL2 FL2 (m + n + 2)).toSubmodule
        (b.1 (m + n + 2)) with ⟨v, hv⟩
      have hcompat_le : ∀ (c : CompletedLie FL2) (p q : ℕ) (w : FL2), p ≤ q →
          LieSubmodule.Quotient.mk w = c.1 q → LieSubmodule.Quotient.mk w = c.1 p := by
        intro c p q w hpq hw
        induction hpq with
        | refl => exact hw
        | @step r hr ih =>
          rcases c.2 r with ⟨s, hs1, hs2⟩
          have hdiff : w - s ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 (r + 1) := by
            rw [← LieSubmodule.Quotient.mk_eq_zero']
            change (Submodule.Quotient.mk (w - s) :
              FL2 ⧸ (LieModule.lowerCentralSeries ℚ FL2 FL2 (r + 1)).toSubmodule) = 0
            rw [Submodule.Quotient.mk_sub]
            change LieSubmodule.Quotient.mk w - LieSubmodule.Quotient.mk s = 0
            rw [hw, hs1, sub_self]
          have hle : LieModule.lowerCentralSeries ℚ FL2 FL2 (r + 1) ≤
              LieModule.lowerCentralSeries ℚ FL2 FL2 r :=
            LieModule.antitone_lowerCentralSeries ℚ FL2 FL2 (Nat.le_succ r)
          have hwr : LieSubmodule.Quotient.mk w = c.1 r := by
            rw [← hs2, ← sub_eq_zero]
            change (Submodule.Quotient.mk w - Submodule.Quotient.mk s :
              FL2 ⧸ (LieModule.lowerCentralSeries ℚ FL2 FL2 r).toSubmodule) = 0
            rw [← Submodule.Quotient.mk_sub]
            exact LieSubmodule.Quotient.mk_eq_zero'.mpr (hle hdiff)
          exact ih hwr
      have hum1 : LieSubmodule.Quotient.mk u = a.1 (m + 1) :=
        hcompat_le a (m + 1) (m + n + 2) u (by omega) hu
      have hvn1 : LieSubmodule.Quotient.mk v = b.1 (n + 1) :=
        hcompat_le b (n + 1) (m + n + 2) v (by omega) hv
      have hum : u ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 m := by
        rw [← LieSubmodule.Quotient.mk_eq_zero', hcompat_le a m (m + n + 2) u (by omega) hu, ham]
      have hvn : v ∈ LieModule.lowerCentralSeries ℚ FL2 FL2 n := by
        rw [← LieSubmodule.Quotient.mk_eq_zero', hcompat_le b n (m + n + 2) v (by omega) hv, hbn]
      have hbr_mk : ⁅a, b⁆.1 (m + n + 2) = LieSubmodule.Quotient.mk ⁅u, v⁆ := by
        change ⁅a.1 (m + n + 2), b.1 (m + n + 2)⁆ = _
        rw [← hu, ← hv]; rfl
      rw [← hum1, ← hvn1, hbr_mk]
      change ⁅fl2Proj (m + 1) u, fl2Proj (n + 1) v⁆ = fl2Proj (m + n + 2) ⁅u, v⁆
      rcases fl2_eq_sum_fl2Proj u with ⟨Nu, hu_sum⟩
      rcases fl2_eq_sum_fl2Proj v with ⟨Nv, hv_sum⟩
      have hu_lo : ∀ d, d ≤ m → fl2Proj d u = 0 := by
        intro d hd
        have h0 := (lcs_mem_iff_trunc_zero m u).mp hum
        have hp0 : freeA2Proj d (lieToFreeA2 u) = 0 := by
          apply MonoidAlgebra.ext; ext w; rw [freeA2Proj_coeff]
          split_ifs with hw
          · have := congrArg (truncCoeff w (by omega)) h0
            rw [truncCoeff_mk] at this
            exact this
          · rfl
        change (d : ℚ)⁻¹ • betaMap (freeA2Proj d (lieToFreeA2 u)) = 0
        rw [hp0, map_zero, smul_zero]
      have hv_lo : ∀ d, d ≤ n → fl2Proj d v = 0 := by
        intro d hd
        have h0 := (lcs_mem_iff_trunc_zero n v).mp hvn
        have hp0 : freeA2Proj d (lieToFreeA2 v) = 0 := by
          apply MonoidAlgebra.ext; ext w; rw [freeA2Proj_coeff]
          split_ifs with hw
          · have := congrArg (truncCoeff w (by omega)) h0
            rw [truncCoeff_mk] at this
            exact this
          · rfl
        change (d : ℚ)⁻¹ • betaMap (freeA2Proj d (lieToFreeA2 v)) = 0
        rw [hp0, map_zero, smul_zero]
      have hbr_sum : ⁅u, v⁆ = ∑ p ∈ Finset.Icc 1 Nu, ∑ q ∈ Finset.Icc 1 Nv,
          ⁅fl2Proj p u, fl2Proj q v⁆ := by
        conv_lhs => rw [hu_sum, hv_sum]
        rw [finset_sum_lie]
        refine Finset.sum_congr rfl fun p _ => finset_lie_sum ..
      rw [hbr_sum, map_sum]
      simp_rw [map_sum]
      by_cases hmN : m + 1 ≤ Nu
      · by_cases hnN : n + 1 ≤ Nv
        · rw [Finset.sum_eq_single (m + 1)]
          · rw [Finset.sum_eq_single (n + 1)]
            · have hmn : m + 1 + (n + 1) = m + n + 2 := by omega
              rw [← hmn]
              exact (fl2Proj_of_homog (by omega)
                (lie_FL2Homog (fl2Proj_mem_homog (m + 1) u) (fl2Proj_mem_homog (n + 1) v))).symm
            · intro q _ hqn
              exact fl2Proj_of_homog_ne (by omega)
                (lie_FL2Homog (fl2Proj_mem_homog (m + 1) u) (fl2Proj_mem_homog q v))
            · intro h; exact (h (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hnN⟩)).elim
          · intro p _ hpm
            apply Finset.sum_eq_zero; intro q _
            by_cases hple : p ≤ m
            · rw [hu_lo p hple, zero_lie, map_zero]
            · by_cases hqle : q ≤ n
              · rw [hv_lo q hqle, lie_zero, map_zero]
              · exact fl2Proj_of_homog_ne (by omega)
                  (lie_FL2Homog (fl2Proj_mem_homog p u) (fl2Proj_mem_homog q v))
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hmN⟩)).elim
        · have hv0 : fl2Proj (n + 1) v = 0 := by
            conv_lhs => rw [hv_sum]
            rw [map_sum]
            exact Finset.sum_eq_zero fun q hq =>
              fl2Proj_of_homog_ne (by have := (Finset.mem_Icc.mp hq).2; omega)
                (fl2Proj_mem_homog q v)
          rw [hv0, lie_zero]
          symm
          apply Finset.sum_eq_zero; intro p _
          apply Finset.sum_eq_zero; intro q hq
          have hqle : q ≤ n := by have := (Finset.mem_Icc.mp hq).2; omega
          rw [hv_lo q hqle, lie_zero, map_zero]
      · have hu0 : fl2Proj (m + 1) u = 0 := by
          conv_lhs => rw [hu_sum]
          rw [map_sum]
          exact Finset.sum_eq_zero fun p hp =>
            fl2Proj_of_homog_ne (by have := (Finset.mem_Icc.mp hp).2; omega)
              (fl2Proj_mem_homog p u)
        rw [hu0, zero_lie]
        symm
        apply Finset.sum_eq_zero; intro p hp
        have hple : p ≤ m := by have := (Finset.mem_Icc.mp hp).2; omega
        apply Finset.sum_eq_zero; intro q _
        rw [hu_lo p hple, zero_lie, map_zero]
    change (⁅fl2QuotProj m ((malcevG0ToProdFL2 x).1.1 (m + 1)),
              fl2QuotProj n ((malcevG0ToProdFL2 y).1.1 (n + 1))⁆,
            ⁅fl2QuotProj m ((malcevG0ToProdFL2 x).2.1 (m + 1)),
              fl2QuotProj n ((malcevG0ToProdFL2 y).2.1 (n + 1))⁆) =
           (fl2QuotProj (m + n + 1) ((malcevG0ToProdFL2 xy).1.1 (m + n + 2)),
            fl2QuotProj (m + n + 1) ((malcevG0ToProdFL2 xy).2.1 (m + n + 2)))
    have hbr : malcevG0ToProdFL2 ⁅x, y⁆ = ⁅malcevG0ToProdFL2 x, malcevG0ToProdFL2 y⁆ :=
      malcevG0ToProdFL2.map_lie'
    rw [show xy = ⁅x, y⁆ from heq, hbr]
    exact Prod.ext
      (hcomp_br _ _ hx_k.1 hy_k.1)
      (hcomp_br _ _ hx_k.2 hy_k.2)

/-! ### Final theorem: simultaneous disproof of Q1 and Q2 -/

private lemma not_Q1_and_not_Q2 : ¬ (Q1 ∨ Q2) := by
  rintro (hq1 | hq2)
  · exact not_gradedCohomologyIso_G0_L0
      (hq1 G0 G0_fg G0_isRTFN L0 G0_isMalcevAssociatedGraded)
  · exact not_gradedCohomologyIso_G0_L0
      (hq2 G0 G0_fg G0_isRTFN G0_isOneFormal L0 G0_isMalcevAssociatedGraded)

end Mo54962Proof

/-- Simultaneous disproof of Question 1 and Question 2 of MO 54962. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54962.main) :=
  Mo54962Proof.not_Q1_and_not_Q2
