/-
SPDX-License-Identifier: Apache-2.0
Lean statement credited to Sudharsan Rajendiran, from MathOverflow question 336752.
Proof by @xor2k (Michael), from lefttosolve2/open-math-agents PR #183108.
Source head: 0d4d9e155a919ceda24bd5626aafed7a67887be1.
-/
import OMAStatements.S_mo_336752

namespace OMA.S_mo_336752

open Matrix Polynomial
open scoped commutatorElement

noncomputable section

private abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
private abbrev GL2 (R : Type) [CommRing R] := (Mat R)ˣ
private abbrev FG (d : ℕ) := FreeGroup (Fin d)

private def diagUnit {K : Type} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    GL2 K where
  val := diagonal ![a, b]
  inv := diagonal ![a⁻¹, b⁻¹]
  val_inv := by
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb]
  inv_val := by
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb]

@[local simp] private lemma matrix_map_entry {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Mat R) (i j : Fin 2) :
    f.mapMatrix A i j = f (A i j) := rfl

private lemma matrix_map_trace {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Mat R) : (f.mapMatrix A).trace = f A.trace :=
  (AddMonoidHom.map_trace f A).symm

private lemma map_diagonal₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    f.mapMatrix (diagonal ![a, b]) = diagonal ![f a, f b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp

private lemma scaled_prod {R : Type} [CommRing R] {α : Type} (L : List α)
    (r : α → R) (M : α → Mat R) :
    (L.map fun x => r x • M x).prod = (L.map r).prod • (L.map M).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (r a)]

private lemma rank_one_product {α : Type} (v r : α → Fin 2 → ℚ) (a : α) (L : List α)
    (h : (a :: L).IsChain fun x y => r x ⬝ᵥ v y ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧
      ((a :: L).map fun x => vecMulVec (v x) (r x)).prod =
        c • vecMulVec (v a) (r ((a :: L).getLast (by simp))) := by
  induction L generalizing a with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons b L ih =>
    obtain ⟨hab, hL⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c, hc, heq⟩ := ih b hL
    refine ⟨c * (r a ⬝ᵥ v b), mul_ne_zero hc hab, ?_⟩
    rw [List.map_cons, List.prod_cons, heq, mul_smul_comm, vecMulVec_mul_vecMulVec]
    ext i j
    simp [vecMulVec_apply]
    ring

private def slope {d : ℕ} (a : Fin d × Bool) : ℚ :=
  ((2 * a.1.val + (if a.2 then 0 else 1) : ℕ) : ℚ)

private lemma slope_injective (d : ℕ) : Function.Injective (@slope d) := by
  rintro ⟨i, si⟩ ⟨j, sj⟩ h
  have hh : 2 * i.val + (if si then 0 else 1) = 2 * j.val + (if sj then 0 else 1) := by
    exact_mod_cast (show (((2 * i.val + (if si then 0 else 1) : ℕ) : ℚ)) =
      ((2 * j.val + (if sj then 0 else 1) : ℕ) : ℚ) from h)
  cases si <;> cases sj <;> simp at hh <;>
    first | exact congrArg (fun k : Fin d => (k, _)) (Fin.ext (by omega)) | omega

private def col {d : ℕ} (a : Fin d × Bool) : Fin 2 → ℚ := ![1, slope a]

private def row {d : ℕ} (a : Fin d × Bool) : Fin 2 → ℚ :=
  if a.2 then ![slope (a.1, false), -1] else ![-slope (a.1, true), 1]

private lemma pairing_ne {d : ℕ} {a b : Fin d × Bool} (h : a.1 = b.1 → a.2 = b.2) :
    row a ⬝ᵥ col b ≠ 0 := by
  rintro hz
  have hh : slope (a.1, !a.2) = slope b := by
    rcases a with ⟨i, s⟩
    cases s <;> simp [row, col, dotProduct, Fin.sum_univ_two] at hz ⊢ <;> linarith
  have he := slope_injective d hh
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change a.1 = b.1 at hf
  change (!a.2) = b.2 at hs
  have ht := h hf
  cases a.2 <;> cases b.2 <;> simp_all

private def changeBasis {d : ℕ} (i : Fin d) : GL2 ℚ where
  val := !![1, 1; slope (i, true), slope (i, false)]
  inv := !![slope (i, false), -1; -slope (i, true), 1]
  val_inv := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [mul_apply, Fin.sum_univ_two, slope, Nat.cast_add, mul_comm]
  inv_val := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [mul_apply, Fin.sum_univ_two, slope, Nat.cast_add, mul_comm]

/- Each signed generator is a conjugate of a diagonal matrix with entries
`X⁻¹` and `X`. After multiplication by `X`, the specialization at zero
is the rank-one matrix given by the corresponding column and dual row. -/
private def polyLetter {d : ℕ} (a : Fin d × Bool) : Mat (Polynomial ℚ) :=
  C.mapMatrix (changeBasis a.1).val *
    (if a.2 then diagonal ![1, X ^ 2] else diagonal ![X ^ 2, 1]) *
      C.mapMatrix (changeBasis a.1).inv

private lemma polyLetter_eval {d : ℕ} (a : Fin d × Bool) :
    (evalRingHom 0).mapMatrix (polyLetter a) = vecMulVec (col a) (row a) := by
  rcases a with ⟨i, s⟩
  cases s <;>
    simp only [polyLetter, Bool.false_eq_true, ↓reduceIte, map_mul, map_diagonal₂,
      map_one, map_pow, coe_evalRingHom, eval_X, zero_pow (by decide : 2 ≠ 0)] <;>
    ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [changeBasis, row, col, mul_apply, Fin.sum_univ_two,
      vecMulVec_apply]

private def freeRep {K : Type} [Field K] (f : Polynomial ℚ →+* K) (hf : Function.Injective f)
    (d : ℕ) : FG d →* GL2 K :=
  FreeGroup.lift fun i =>
    let B := GeneralLinearGroup.map (f.comp C) (changeBasis i)
    B * diagUnit (f X)⁻¹ (f X) (inv_ne_zero (((map_ne_zero_iff f hf).mpr X_ne_zero)))
      (((map_ne_zero_iff f hf).mpr X_ne_zero)) * B⁻¹

private lemma free_letter_scaled {K : Type} [Field K] (f : Polynomial ℚ →+* K)
    (hf : Function.Injective f) {d : ℕ} (a : Fin d × Bool) :
    f.mapMatrix (polyLetter a) =
      f X • (cond a.2 (freeRep f hf d (FreeGroup.of a.1))
        (freeRep f hf d (FreeGroup.of a.1))⁻¹).val := by
  have ht := ((map_ne_zero_iff f hf).mpr X_ne_zero)
  have hD (s : Bool) :
      f.mapMatrix (if s then diagonal ![1, X ^ 2] else diagonal ![X ^ 2, 1]) =
        f X • (cond s (diagUnit (f X)⁻¹ (f X) (inv_ne_zero ht) ht)
          (diagUnit (f X)⁻¹ (f X) (inv_ne_zero ht) ht)⁻¹).val := by
    cases s
    · change f.mapMatrix (diagonal ![X ^ 2, 1]) = f X • diagonal ![(f X)⁻¹⁻¹, (f X)⁻¹]
      rw [map_diagonal₂, map_pow, map_one, ← diagonal_smul]
      congr 1
      funext j
      fin_cases j <;> simp [sq, ht]
    · change f.mapMatrix (diagonal ![1, X ^ 2]) = f X • diagonal ![(f X)⁻¹, f X]
      rw [map_diagonal₂, map_pow, map_one, ← diagonal_smul]
      congr 1
      funext j
      fin_cases j <;> simp [sq, ht]
  rcases a with ⟨i, s⟩
  have hB (M : Mat ℚ) : f.mapMatrix (C.mapMatrix M) = (f.comp C).mapMatrix M := rfl
  simp only [polyLetter, map_mul, hB, hD, freeRep, FreeGroup.lift_apply_of]
  cases s <;> simp only [cond, _root_.mul_inv_rev, inv_inv, Units.val_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc] <;> rfl

private lemma free_word_scaled {K : Type} [Field K] (f : Polynomial ℚ →+* K)
    (hf : Function.Injective f) {d : ℕ} (L : List (Fin d × Bool)) :
    f.mapMatrix (L.map polyLetter).prod =
      (f X) ^ L.length • (freeRep f hf d (FreeGroup.mk L)).val := by
  let A (a : Fin d × Bool) := cond a.2 (freeRep f hf d (FreeGroup.of a.1))
    (freeRep f hf d (FreeGroup.of a.1))⁻¹
  have hA : (freeRep f hf d (FreeGroup.mk L)).val =
      (L.map fun a => (A a).val).prod := by
    have hLift : FreeGroup.lift (fun i => freeRep f hf d (FreeGroup.of i)) = freeRep f hf d := by
      apply FreeGroup.ext_hom
      simp
    rw [← hLift, FreeGroup.lift_mk]
    exact (map_list_prod (Units.coeHom (Mat K)) _).trans (by rw [List.map_map]; rfl)
  rw [hA, map_list_prod, List.map_map]
  have hmap : ((⇑f.mapMatrix) ∘ polyLetter) = fun a => f X • (A a).val := by
    funext a
    exact free_letter_scaled f hf a
  rw [hmap, scaled_prod]
  simp

/- For a nonempty cyclically reduced word, the rank-one factors have nonzero
pairings between successive letters and between the last and first letters.
Their product therefore has nonzero trace at zero. -/
private lemma free_trace_not_constant {K : Type} [Field K] (f : Polynomial ℚ →+* K)
    (hf : Function.Injective f) {d : ℕ} {g : FG d} (hg : g ≠ 1) (c : ℚ) :
    (freeRep f hf d g).val.trace ≠ f (C c) := by
  classical
  let L := FreeGroup.reduceCyclically g.toWord
  let u := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have hL : FreeGroup.IsCyclicallyReduced L :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hgL : u * FreeGroup.mk L * u⁻¹ = g := by
    simpa only [u, L, ← FreeGroup.inv_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
  have hne : L ≠ [] := by
    intro hn
    apply hg
    rw [← hgL, hn]
    simp [← FreeGroup.one_eq_mk]
  have htrace : ((L.map polyLetter).prod).trace ≠ C c * X ^ L.length := by
    intro he
    have he0 := congrArg (evalRingHom 0) he
    have hn0 : 0 < L.length := List.length_pos_iff.mpr hne
    have hr : evalRingHom (0 : ℚ) (C c * X ^ L.length) = 0 := by
      simp [zero_pow hn0.ne']
    have hmap : ((⇑(evalRingHom (0 : ℚ)).mapMatrix) ∘ polyLetter) =
        fun a : Fin d × Bool => vecMulVec (col a) (row a) := funext polyLetter_eval
    rw [hr, ← matrix_map_trace (evalRingHom (0 : ℚ))] at he0
    rw [map_list_prod (evalRingHom (0 : ℚ)).mapMatrix, List.map_map, hmap] at he0
    obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    rw [hcons] at hL he0
    have hchain := List.IsChain.imp (fun _ _ h => pairing_ne h) hL.1
    obtain ⟨q, hq, hp⟩ := rank_one_product col row a tl hchain
    rw [hp, trace_smul, smul_eq_mul] at he0
    apply mul_ne_zero hq _ he0
    rw [show (vecMulVec (col a) (row ((a :: tl).getLast (by simp)))).trace =
        row ((a :: tl).getLast (by simp)) ⬝ᵥ col a by
      simp [dotProduct, Fin.sum_univ_two, mul_comm]]
    apply pairing_ne
    have hb : (a :: tl).getLast (by simp) ∈ (a :: tl).getLast? := by
      simp [List.getLast?_eq_some_getLast]
    exact hL.2 _ hb a (by simp)
  have htrace' : (freeRep f hf d (FreeGroup.mk L)).val.trace ≠ f (C c) := by
    intro he
    apply htrace
    apply hf
    rw [← matrix_map_trace f, free_word_scaled f hf, trace_smul, he,
      map_mul, map_pow, smul_eq_mul, mul_comm]
  rw [← hgL, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  exact htrace'

private lemma nontrivial_word {d : ℕ} {w : FG d} (hw : ¬ IsProperPower w) : w ≠ 1 := by
  rintro rfl
  exact hw ⟨1, 2, le_rfl, by simp⟩

private lemma isCyclic_of_free_commutative (H : Type) [Group H] [IsFreeGroup H]
    [IsMulCommutative H] : IsCyclic H := by
  classical
  let e := IsFreeGroup.toFreeGroup H
  have : Subsingleton (IsFreeGroup.Generators H) := by
    constructor
    intro a b
    have hc : FreeGroup.of a * FreeGroup.of b = FreeGroup.of b * FreeGroup.of a := by
      apply e.symm.injective
      simp only [map_mul, mul_comm']
    have hword (x y : IsFreeGroup.Generators H) :
        (FreeGroup.of x * FreeGroup.of y).toWord = [(x, true), (y, true)] := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.toWord_of]
      exact FreeGroup.IsReduced.reduce_eq
        (FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, FreeGroup.IsReduced.singleton⟩)
    have h := congrArg FreeGroup.toWord hc
    rw [hword, hword] at h
    exact (by simpa only [List.cons.injEq, Prod.mk.injEq, and_true] using h : a = b ∧ b = a).1
  by_cases hn : Nonempty (IsFreeGroup.Generators H)
  · let : Unique (IsFreeGroup.Generators H) := uniqueOfSubsingleton (Classical.choice hn)
    exact e.isCyclic.mpr inferInstance
  · have : IsEmpty (IsFreeGroup.Generators H) := not_nonempty_iff.mp hn
    have : Subsingleton (FreeGroup (IsFreeGroup.Generators H)) := by
      constructor
      intro x y
      apply FreeGroup.toWord_injective
      have hnil (L : List (IsFreeGroup.Generators H × Bool)) : L = [] := by
        cases L with
        | nil => rfl
        | cons a _ => exact isEmptyElim a.1
      rw [hnil x.toWord, hnil y.toWord]
    exact e.isCyclic.mpr inferInstance

private lemma powers_of_commute {d : ℕ} {w g : FG d} (hw : ¬ IsProperPower w)
    (h : Commute w g) : g ∈ Subgroup.zpowers w := by
  let H := Subgroup.closure ({w, g} : Set (FG d))
  have : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact h.eq | exact h.eq.symm
  have := isCyclic_of_free_commutative H
  obtain ⟨v, hv⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).mp inferInstance
  have hwv : w ∈ Subgroup.zpowers v := hv ▸ Subgroup.subset_closure (by simp)
  have hgv : g ∈ Subgroup.zpowers v := hv ▸ Subgroup.subset_closure (by simp)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hwv
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact nontrivial_word hw (by simpa using hk.symm)
  obtain hp | hn := Int.natAbs_eq k
  · rw [hp, zpow_natCast] at hk
    have habs : k.natAbs = 1 := by
      by_contra habs
      have hb : 2 ≤ k.natAbs := by omega
      exact hw ⟨v, _, hb, hk.symm⟩
    rw [habs, pow_one] at hk
    rwa [← hk]
  · rw [hn, _root_.zpow_neg, zpow_natCast, ← inv_pow] at hk
    have habs : k.natAbs = 1 := by
      by_contra habs
      have hb : 2 ≤ k.natAbs := by omega
      exact hw ⟨v⁻¹, _, hb, hk.symm⟩
    rw [habs, pow_one] at hk
    rw [← hk, Subgroup.zpowers_inv]
    exact hgv

private lemma free_det {K : Type} [Field K] (f : Polynomial ℚ →+* K)
    (hf : Function.Injective f) {d : ℕ} (g : FG d) :
    (freeRep f hf d g).val.det = 1 := by
  have hh : GeneralLinearGroup.det.comp (freeRep f hf d) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    have ht := (map_ne_zero_iff f hf).mpr X_ne_zero
    simp only [MonoidHom.comp_apply, GeneralLinearGroup.val_det_apply, MonoidHom.one_apply,
      Units.val_one, freeRep, FreeGroup.lift_apply_of, Units.val_mul]
    rw [det_units_conj]
    simp [diagUnit, det_diagonal, Fin.prod_univ_two, ht]
  exact congrArg Units.val (DFunLike.congr_fun hh g)

private lemma diagonalize₂ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (A : GL2 K)
    (hdet : A.val.det = 1) (hp : A.val.trace ≠ 2) (hn : A.val.trace ≠ -2) :
    ∃ B : GL2 K, ∃ l : Fin 2 → K, (B⁻¹ * A * B).val = diagonal l := by
  let M := A.val
  let t := M.trace
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) zero_lt_two
  have hq0 : q ≠ 0 := by
    have hh : t ^ 2 - 4 = (t - 2) * (t + 2) := by ring
    have hplus : t + 2 ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_left h)
    exact fun h => (mul_ne_zero (sub_ne_zero.mpr hp) hplus)
      (by rw [← hh, ← hq, h, zero_pow (by decide : 2 ≠ 0)])
  let u := (t + q) / 2
  let v := (t - q) / 2
  have huv : u ≠ v := by
    intro he
    apply hq0
    dsimp [u, v] at he
    linear_combination he
  have hs : u + v = M 0 0 + M 1 1 := by
    dsimp [u, v, t]
    rw [trace_fin_two]
    ring
  have hx : u * v = 1 := by
    dsimp [u, v]
    linear_combination -hq / 4
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [det_fin_two, M] using hdet
  have hfinish (N : Mat K) (hN : N.det ≠ 0)
      (hm : M * N = N * diagonal ![u, v]) :
      ∃ B : GL2 K, ∃ l : Fin 2 → K, (B⁻¹ * A * B).val = diagonal l := by
    let B := GeneralLinearGroup.mkOfDetNeZero N hN
    refine ⟨B, ![u, v], ?_⟩
    change B.inv * M * B.val = _
    rw [Matrix.mul_assoc, show B.val = N from rfl, hm, ← Matrix.mul_assoc,
      show B.inv * N = 1 from B.inv_val, Matrix.one_mul]
  by_cases hc : M 1 0 = 0
  · by_cases hb : M 0 1 = 0
    · refine ⟨1, ![M 0 0, M 1 1], ?_⟩
      simp only [inv_one, one_mul, mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, hb, hc]
    · refine hfinish !![M 0 1, M 0 1; u - M 0 0, v - M 0 0] ?_ ?_
      · rw [det_fin_two_of, ← mul_sub]
        convert mul_ne_zero hb (sub_ne_zero.mpr huv.symm) using 1
        ring
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_apply, Fin.sum_univ_two]
        · ring
        · ring
        · linear_combination -hdet' - u * hs + hx
        · linear_combination -hdet' - v * hs + hx
  · refine hfinish !![u - M 1 1, v - M 1 1; M 1 0, M 1 0] ?_ ?_
    · rw [det_fin_two_of, ← sub_mul]
      convert mul_ne_zero (sub_ne_zero.mpr huv) hc using 1
      ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply, Fin.sum_univ_two]
      · linear_combination -hdet' - u * hs + hx
      · linear_combination -hdet' - v * hs + hx
      · ring
      · ring

private lemma inv_det_one {K : Type} [Field K] (A : GL2 K) (hA : A.val.det = 1) :
    (A⁻¹ : GL2 K).val = !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, hA, Ring.inverse_one, one_smul,
    adjugate_fin_two]

private lemma triangular_commutator_trace {K : Type} [Field K] (A B : GL2 K)
    (hA : A.val.det = 1) (hB : B.val.det = 1)
    (h : (A.val 0 1 = 0 ∧ B.val 0 1 = 0) ∨ (A.val 1 0 = 0 ∧ B.val 1 0 = 0)) :
    (⁅A, B⁆ : GL2 K).val.trace = 2 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp [det_fin_two, ha, hb] at hA hB <;>
    simp only [commutatorElement_def, Units.val_mul, inv_det_one A (by
      simp [det_fin_two, ha, hA]), inv_det_one B (by simp [det_fin_two, hb, hB]),
      trace_fin_two, mul_apply, Fin.sum_univ_two] <;>
    simp [ha, hb] <;>
    linear_combination (2 * B.val 0 0 * B.val 1 1) * hA + 2 * hB

private abbrev BaseField := AlgebraicClosure (FractionRing (Polynomial ℚ))

/- A triangular image sharing an eigenline with the image of `w` would have
a commutator of trace two. The trace condition forces it to commute with
`w`, and the centralizer of the non-proper power `w` is cyclic. -/
private lemma free_rep_diagonal {d : ℕ} {w : FG d} (hw : ¬ IsProperPower w) :
    ∃ A : FG d →* GL2 BaseField, Function.Injective A ∧
      (∃ l : Fin 2 → BaseField, (A w).val = diagonal l) ∧
      ∀ g ∉ Subgroup.zpowers w, (A g).val 0 1 ≠ 0 ∧ (A g).val 1 0 ≠ 0 := by
  let f : Polynomial ℚ →+* BaseField :=
    (algebraMap (FractionRing (Polynomial ℚ)) BaseField).comp
      (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing (Polynomial ℚ)) BaseField).injective.comp
      (IsFractionRing.injective _ _)
  let A := freeRep f hf d
  have ht (g : FG d) (hg : g ≠ 1) :
      (A g).val.trace ≠ 2 ∧ (A g).val.trace ≠ -2 := by
    have hplus : f (C (2 : ℚ)) = 2 := by rw [map_ofNat, map_ofNat]
    have hminus : f (C (-2 : ℚ)) = -2 := by rw [map_neg, map_neg, hplus]
    exact ⟨hplus ▸ free_trace_not_constant f hf hg 2,
      hminus ▸ free_trace_not_constant f hf hg (-2)⟩
  obtain ⟨B, l, hl⟩ := diagonalize₂ (A w) (free_det f hf w)
    (ht w (nontrivial_word hw)).1 (ht w (nontrivial_word hw)).2
  let A' := (MulAut.conj B⁻¹).toMonoidHom.comp A
  have hconj (g : FG d) : A' g = B⁻¹ * A g * B := by
    simp [A']
  have hdet' (g : FG d) : (A' g).val.det = 1 := by
    rw [hconj, Units.val_mul, Units.val_mul, det_units_conj']
    exact free_det f hf g
  have hl' : (A' w).val = diagonal l := by rwa [hconj]
  have ht' (g : FG d) (hg : g ≠ 1) : (A' g).val.trace ≠ 2 := by
    rw [hconj, Units.val_mul, Units.val_mul, trace_units_conj']
    exact (ht g hg).1
  refine ⟨A', (injective_iff_map_eq_one A').mpr ?_, ⟨l, hl'⟩, ?_⟩
  · intro g hg
    by_contra h
    apply ht' g h
    rw [hg, Units.val_one, trace_one]
    norm_num
  · intro g hg
    have hcomm : ⁅w, g⁆ ≠ 1 := fun h =>
      hg (powers_of_commute hw (commutatorElement_eq_one_iff_commute.mp h))
    have htri (h : ((A' g).val 0 1 = 0) ∨ ((A' g).val 1 0 = 0)) : False := by
      apply ht' _ hcomm
      rw [map_commutatorElement]
      apply triangular_commutator_trace _ _ (hdet' w) (hdet' g)
      rcases h with h | h
      · exact Or.inl ⟨by simp [hl'], h⟩
      · exact Or.inr ⟨by simp [hl'], h⟩
    exact ⟨fun h => htri (Or.inl h), fun h => htri (Or.inr h)⟩

private abbrev Mat4 (K : Type) := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K

private def blockUnits {K : Type} [CommRing K] (A B : GL2 K) : (Mat4 K)ˣ where
  val := fromBlocks A.val 0 0 B.val
  inv := fromBlocks A.inv 0 0 B.inv
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

private def blockHom {K : Type} [CommRing K] : GL2 K × GL2 K →* (Mat4 K)ˣ where
  toFun p := blockUnits p.1 p.2
  map_one' := Units.ext (by simp [blockUnits])
  map_mul' p q := Units.ext (by simp [blockUnits, fromBlocks_multiply])

private def blockFlip {K : Type} [CommRing K] (W : GL2 K) : (Mat4 K)ˣ where
  val := fromBlocks 0 1 W.val 0
  inv := fromBlocks 0 W.inv 1 0
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

private lemma blockFlip_sq {K : Type} [CommRing K] (W : GL2 K) :
    blockFlip W * blockFlip W = blockUnits W W := by
  apply Units.ext
  simp [blockFlip, blockUnits, fromBlocks_multiply]

private lemma blockFlip_conj {K : Type} [CommRing K] (W A B : GL2 K) :
    blockFlip W * blockUnits A B * (blockFlip W)⁻¹ = blockUnits B (W * A * W⁻¹) := by
  apply Units.ext
  change fromBlocks 0 1 W.val 0 * fromBlocks A.val 0 0 B.val *
      fromBlocks 0 W.inv 1 0 = _
  simp [blockUnits, fromBlocks_multiply, Units.inv_eq_val_inv]

private lemma blockFlip_ne_one {K : Type} [Field K] (W A B : GL2 K) :
    blockUnits A B * blockFlip W ≠ 1 := by
  intro h
  have hh := congrArg (fun U : (Mat4 K)ˣ => U.val (Sum.inl 0) (Sum.inl 0)) h
  simp [blockUnits, blockFlip, fromBlocks_multiply] at hh

private lemma first_block_eq_one {K : Type} [CommRing K] {A B : GL2 K}
    (h : blockUnits A B = 1) : A = 1 := by
  apply Units.ext
  have hh := congrArg (fun U : (Mat4 K)ˣ => U.val.toBlocks₁₁) h
  simpa [blockUnits, ← fromBlocks_one] using hh

private def presentedFree {d : ℕ} (w : FG d) : FG d →* G w :=
  (PresentedGroup.mk (rel w)).comp (FreeGroup.map some)

private def root {d : ℕ} (w : FG d) : G w := PresentedGroup.of none

private lemma root_sq {d : ℕ} (w : FG d) : root w * root w = presentedFree w w := by
  have hh := PresentedGroup.one_of_mem (rels := rel w)
    (show FreeGroup.map some w * (FreeGroup.of none)⁻¹ * (FreeGroup.of none)⁻¹ ∈ rel w by
      exact Set.mem_singleton _)
  apply (eq_of_mul_inv_eq_one ?_).symm
  simpa only [_root_.mul_inv_rev, ← mul_assoc, map_mul, map_inv, presentedFree,
    MonoidHom.comp_apply, root, PresentedGroup.of] using hh

private lemma exists_extension {H : Type} [Group H] {d : ℕ} (w : FG d) (A : FG d →* H)
    (Z : H) (hZ : Z * Z = A w) :
    ∃ R : G w →* H, R.comp (presentedFree w) = A ∧ R (root w) = Z := by
  let f : Option (Fin d) → H := fun x => x.elim Z (A ∘ FreeGroup.of)
  have hl : (FreeGroup.lift f).comp (FreeGroup.map some) = A := by
    apply FreeGroup.ext_hom
    intro i
    simp [f]
  have hr : ∀ r ∈ rel w, FreeGroup.lift f r = 1 := by
    intro r hr
    rw [rel, Set.mem_singleton_iff] at hr
    rw [hr, map_mul, map_mul, map_inv, FreeGroup.lift_apply_of,
      ← MonoidHom.comp_apply, hl]
    change A w * Z⁻¹ * Z⁻¹ = 1
    rw [← hZ]
    group
  let R := PresentedGroup.toGroup hr
  refine ⟨R, FreeGroup.ext_hom _ _ ?_, ?_⟩
  · intro i
    change R (PresentedGroup.of (some i)) = A (FreeGroup.of i)
    simp [R, f]
  · change R (PresentedGroup.of none) = Z
    simp [R, f]

private def copy {F H : Type} [Group F] [Group H] (ι : F →* H) (z : H) (b : Bool) :
    F →* H :=
  if b then (MulAut.conj z).toMonoidHom.comp ι else ι

@[local simp] private lemma copy_false {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) (x : F) : copy ι z false x = ι x := rfl

@[local simp] private lemma copy_true {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) (x : F) : copy ι z true x = z * ι x * z⁻¹ := rfl

private def copyWord {F H : Type} [Group F] [Group H] (ι : F →* H) (z : H)
    (L : List (Bool × F)) : H :=
  (L.map fun x => copy ι z x.1 x.2).prod

@[local simp] private lemma copyWord_nil {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) : copyWord ι z [] = 1 := rfl

@[local simp] private lemma copyWord_cons {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) (a : Bool × F) (L : List (Bool × F)) :
    copyWord ι z (a :: L) = copy ι z a.1 a.2 * copyWord ι z L := rfl

@[local simp] private lemma copyWord_append {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) (L M : List (Bool × F)) :
    copyWord ι z (L ++ M) = copyWord ι z L * copyWord ι z M := by
  simp [copyWord]

private lemma copies_agree {F H : Type} [Group F] [Group H] (ι : F →* H)
    (z : H) (w : F) (hz : z * z = ι w) {g : F} (hg : g ∈ Subgroup.zpowers w) (a b : Bool) :
    copy ι z a g = copy ι z b g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hc : Commute z (ι w) := by rw [← hz]; exact (Commute.refl z).mul_right (Commute.refl z)
  have he : z * ι w ^ k * z⁻¹ = ι w ^ k := by
    rw [(hc.zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
  cases a <;> cases b <;> simp [he]

private lemma copyWord_normal {d : ℕ} (w : FG d) (g : G w) :
    ∃ L : List (Bool × FG d), ∃ b : Bool,
      g = copyWord (presentedFree w) (root w) L * (if b then root w else 1) := by
  let ι := presentedFree w
  let z := root w
  let P (x : G w) := ∃ L : List (Bool × FG d), ∃ b : Bool,
    x = copyWord ι z L * (if b then z else 1)
  have hz : z * z = ι w := root_sq w
  let shift (a : Bool × FG d) : Bool × FG d :=
    if a.1 then (false, w * a.2 * w⁻¹) else (true, a.2)
  have hshift (a : Bool × FG d) :
      z * copy ι z a.1 a.2 = copy ι z (shift a).1 (shift a).2 * z := by
    rcases a with ⟨b, f⟩
    cases b
    · simp [shift, mul_assoc]
    · simp only [shift, copy_true, copy_false, ↓reduceIte,
        map_mul, map_inv, ← hz]
      group
  have hmove (L : List (Bool × FG d)) :
      z * copyWord ι z L = copyWord ι z (L.map shift) * z := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [copyWord_cons, List.map_cons]
      rw [← mul_assoc, hshift, mul_assoc, ih, mul_assoc]
  have hmul {x y : G w} (hx : P x) (hy : P y) : P (x * y) := by
    obtain ⟨L, a, rfl⟩ := hx
    obtain ⟨M, b, rfl⟩ := hy
    cases a
    · refine ⟨L ++ M, b, ?_⟩
      simp [mul_assoc]
    · cases b
      · refine ⟨L ++ M.map shift, true, ?_⟩
        simp [mul_assoc, hmove]
      · refine ⟨L ++ M.map shift ++ [(false, w)], false, ?_⟩
        simp [mul_assoc, ← hz]
        rw [← mul_assoc z, hmove, mul_assoc]
  have hgen (x : Option (Fin d)) : P (PresentedGroup.of x) := by
    cases x with
    | none => exact ⟨[], true, by simp [z, root]⟩
    | some i => exact ⟨[(false, FreeGroup.of i)], false, by simpa using
        (show PresentedGroup.of (some i) = ι (FreeGroup.of i) from rfl)⟩
  have hgen_inv (x : Option (Fin d)) : P (PresentedGroup.of x)⁻¹ := by
    cases x with
    | none =>
      refine ⟨[(false, w⁻¹)], true, ?_⟩
      simp only [copyWord_cons, copyWord_nil, copy_false, mul_one, ↓reduceIte, map_inv]
      change z⁻¹ = (ι w)⁻¹ * z
      rw [← hz]
      group
    | some i =>
      refine ⟨[(false, (FreeGroup.of i)⁻¹)], false, ?_⟩
      simp only [copyWord_cons, copyWord_nil, copy_false, mul_one, Bool.false_eq_true,
        ↓reduceIte, map_inv]
      rfl
  change P g
  refine PresentedGroup.induction_on g fun u => ?_
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨[], false, by simp⟩
  | of x => exact hgen x
  | inv_of x _ =>
    rw [map_inv]
    exact hgen_inv x
  | mul x y hx hy => simpa only [map_mul] using hmul hx hy

/- In a shortest product of factors from the two copies, neighboring factors
lie in different copies. Any factor in the common cyclic subgroup can switch
copies and then merge with a neighbor. -/
private lemma shortest_copyWord {F H : Type} [Group F] [Group H]
    (ι : F →* H) (z : H) (w : F) (hz : z * z = ι w) (L : List (Bool × F)) :
    ∃ M : List (Bool × F), copyWord ι z M = copyWord ι z L ∧
      M.IsChain (fun a b => a.1 ≠ b.1 ∧ a.2 ∉ Subgroup.zpowers w ∧ b.2 ∉ Subgroup.zpowers w) := by
  classical
  let P (n : ℕ) := ∃ M : List (Bool × F), M.length = n ∧ copyWord ι z M = copyWord ι z L
  have hP : ∃ n, P n := ⟨L.length, L, rfl, rfl⟩
  obtain ⟨M, hmin, hM⟩ := Nat.find_spec hP
  refine ⟨M, hM, List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_⟩
  intro a b U V he
  have hmerge (s : Bool) (ha : copy ι z s a.2 = copy ι z a.1 a.2)
      (hb : copy ι z s b.2 = copy ι z b.1 b.2) : False := by
    let N := U ++ (s, a.2 * b.2) :: V
    have hN : copyWord ι z N = copyWord ι z L := by
      rw [← hM, he]
      simp only [N, copyWord_append, copyWord_cons, map_mul, ha, hb, mul_assoc]
    have hn := Nat.find_min' hP (show P N.length from ⟨N, rfl, hN⟩)
    simp only [he, List.length_append, List.length_cons] at hmin
    simp only [N, List.length_append, List.length_cons] at hn
    omega
  refine ⟨fun h => hmerge a.1 rfl (by rw [h]), ?_, ?_⟩
  · exact fun h => hmerge b.1 (copies_agree ι z w hz h _ _) rfl
  · exact fun h => hmerge a.1 rfl (copies_agree ι z w hz h _ _)

private abbrev RationalField (K : Type) [Field K] := FractionRing (Polynomial K)

private def includePolynomial (K : Type) [Field K] : Polynomial K →+* RationalField K :=
  algebraMap _ _

private def includeConstant (K : Type) [Field K] : K →+* RationalField K :=
  (includePolynomial K).comp C

private lemma includePolynomial_injective (K : Type) [Field K] :
    Function.Injective (includePolynomial K) := IsFractionRing.injective _ _

private def bendDiagonal (K : Type) [Field K] : GL2 (RationalField K) :=
  diagUnit 1 (includePolynomial K X) one_ne_zero
    ((map_ne_zero_iff _ (includePolynomial_injective K)).mpr X_ne_zero)

private def bentCopy (K : Type) [Field K] (b : Bool) : GL2 K →* GL2 (RationalField K) :=
  copy (GeneralLinearGroup.map (includeConstant K)) (bendDiagonal K) b

private lemma bentCopy_injective (K : Type) [Field K] (b : Bool) :
    Function.Injective (bentCopy K b) := by
  have hc : Function.Injective (GeneralLinearGroup.map (includeConstant K) :
      GL2 K →* GL2 (RationalField K)) :=
    Units.map_injective (Matrix.map_injective (includeConstant K).injective)
  cases b
  · exact hc
  · exact (MulAut.conj (bendDiagonal K)).injective.comp hc

private lemma bent_agree {K : Type} [Field K] {W : GL2 K} {l : Fin 2 → K}
    (hW : W.val = diagonal l) : bentCopy K true W = bentCopy K false W := by
  have hd : (GeneralLinearGroup.map (includeConstant K) W).val =
      diagonal (fun i => includeConstant K (l i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [GeneralLinearGroup.map_apply, hW]
    · simp [GeneralLinearGroup.map_apply, hW, diagonal_apply_ne _ h]
  have hc : Commute (bendDiagonal K) (GeneralLinearGroup.map (includeConstant K) W) := by
    apply Units.ext
    change diagonal ![1, includePolynomial K X] *
        (GeneralLinearGroup.map (includeConstant K) W).val =
      (GeneralLinearGroup.map (includeConstant K) W).val * diagonal ![1, includePolynomial K X]
    rw [hd, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [bentCopy, copy_true, hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  rfl

private def poleFactor {K : Type} [Field K] (b : Bool) (B : GL2 K) : Mat (Polynomial K) :=
  if b then !![C (B.val 0 0) * X, C (B.val 0 1);
    C (B.val 1 0) * X ^ 2, C (B.val 1 1) * X] else C.mapMatrix B.val

private def poleScale {K : Type} [Field K] (b : Bool) : Polynomial K :=
  if b then X else 1

private def upperUnit {K : Type} [Field K] : Mat K := !![0, 1; 0, 0]

private def specializedFactor {K : Type} [Field K] (b : Bool) (B : GL2 K) : Mat K :=
  if b then B.val 0 1 • upperUnit else B.val

private lemma poleFactor_eval {K : Type} [Field K] (b : Bool) (B : GL2 K) :
    (evalRingHom 0).mapMatrix (poleFactor b B) = specializedFactor b B := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [poleFactor, specializedFactor, upperUnit]

private lemma poleFactor_scaled {K : Type} [Field K] (b : Bool) (B : GL2 K) :
    (includePolynomial K).mapMatrix (poleFactor b B) =
      includePolynomial K (poleScale b) • (bentCopy K b B).val := by
  cases b
  · simp only [poleFactor, poleScale, Bool.false_eq_true, ↓reduceIte, map_one, one_smul]
    rfl
  · let f := includePolynomial K
    have ht : includePolynomial K X ≠ 0 :=
      (map_ne_zero_iff f (includePolynomial_injective K)).mpr X_ne_zero
    change f.mapMatrix (poleFactor true B) =
      f X • (bendDiagonal K * GeneralLinearGroup.map (includeConstant K) B *
        (bendDiagonal K)⁻¹).val
    rw [Units.val_mul, Units.val_mul]
    change f.mapMatrix (poleFactor true B) =
      f X • (diagonal ![1, f X] * (GeneralLinearGroup.map (includeConstant K) B).val *
        diagonal ![(1 : RationalField K)⁻¹, (f X)⁻¹])
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [poleFactor, mul_diagonal, diagonal_mul, includeConstant, f, sq] <;>
      field_simp [ht]

private lemma upperUnit_ne_zero {K : Type} [Field K] : (upperUnit : Mat K) ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Mat K => M 0 1) h
  simp [upperUnit] at hh

private lemma upperUnit_mul_upperUnit {K : Type} [Field K] (B : Mat K) :
    upperUnit * B * upperUnit = B 1 0 • upperUnit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply, Fin.sum_univ_two] <;> simp [upperUnit]

private lemma other_bool {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma specialized_product_ne_zero {K : Type} [Field K] {α : Type}
    (A : α → GL2 K) (L : List (Bool × α))
    (hL : L.IsChain fun a b => a.1 ≠ b.1)
    (hA : ∀ a ∈ L, (A a.2).val 0 1 ≠ 0 ∧ (A a.2).val 1 0 ≠ 0) :
    (L.map fun a => specializedFactor a.1 (A a.2)).prod ≠ 0 := by
  let S (a : Bool × α) := specializedFactor a.1 (A a.2)
  change (L.map S).prod ≠ 0
  have hleft (B : GL2 K) (M : Mat K) (hM : M ≠ 0) : B.val * M ≠ 0 := by
    intro he
    apply hM
    simpa [← Matrix.mul_assoc, B.inv_val] using
      congrArg (fun D : Mat K => B.inv * D) he
  have hright (B : GL2 K) (M : Mat K) (hM : M ≠ 0) : M * B.val ≠ 0 := by
    intro he
    apply hM
    simpa [Matrix.mul_assoc, B.val_inv] using
      congrArg (fun D : Mat K => D * B.inv) he
  have htail (M : List (Bool × α))
      (hM : M.IsChain fun a b => a.1 ≠ b.1)
      (hm : ∀ a ∈ M.head?, a.1 = false)
      (ha : ∀ a ∈ M, (A a.2).val 0 1 ≠ 0 ∧ (A a.2).val 1 0 ≠ 0) :
      upperUnit * (M.map S).prod ≠ 0 := by
    induction M using List.twoStepInduction with
    | nil => simpa using (upperUnit_ne_zero (K := K))
    | singleton a =>
      have h := hm a (by simp)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
      change upperUnit * specializedFactor a.1 (A a.2) ≠ 0
      rw [h]
      exact hright _ _ upperUnit_ne_zero
    | cons_cons a b M ih _ =>
      have h₀ := hm a (by simp)
      have hab := (List.isChain_cons_cons.mp hM).1
      have h₁ : b.1 = true := by simpa [h₀] using other_bool hab
      have hM' := (List.isChain_cons_cons.mp hM).2
      have hM'' : M.IsChain (fun a b : Bool × α => a.1 ≠ b.1) := hM'.tail
      have hh (c : Bool × α) (hc : c ∈ M.head?) : c.1 = false := by
        have hbc := hM'.rel_head? hc
        simpa [h₁] using other_bool hbc
      have hb₀ := (ha b (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))).1
      have ha₁ := (ha a (List.mem_cons.mpr (Or.inl rfl))).2
      have hrec := ih hM'' hh (fun c hc => ha c
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hc)))))
      simp only [List.map_cons, List.prod_cons]
      have hsa : S a = (A a.2).val := by simp [S, specializedFactor, h₀]
      have hsb : S b = (A b.2).val 0 1 • upperUnit := by simp [S, specializedFactor, h₁]
      rw [hsa, hsb, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, upperUnit_mul_upperUnit, smul_mul_assoc]
      exact smul_ne_zero hb₀ (smul_ne_zero ha₁ hrec)
  have htrue (a : Bool × α) (M : List (Bool × α))
      (ha : a.1 = true) (hchain : (a :: M).IsChain fun a b => a.1 ≠ b.1)
      (hentry : ∀ c ∈ a :: M, (A c.2).val 0 1 ≠ 0 ∧ (A c.2).val 1 0 ≠ 0) :
      ((a :: M).map S).prod ≠ 0 := by
    have hh (c : Bool × α) (hc : c ∈ M.head?) : c.1 = false := by
      have hac := hchain.rel_head? hc
      simpa [ha] using other_bool hac
    simp only [List.map_cons, List.prod_cons]
    have hsa : S a = (A a.2).val 0 1 • upperUnit := by simp [S, specializedFactor, ha]
    rw [hsa, smul_mul_assoc]
    exact smul_ne_zero (hentry a (List.mem_cons.mpr (Or.inl rfl))).1 <|
      htail M hchain.tail hh (fun c hc => hentry c (List.mem_cons.mpr (Or.inr hc)))
  cases L with
  | nil => simp
  | cons a M =>
    cases h : a.1
    · simp only [List.map_cons, List.prod_cons]
      have hsa : S a = (A a.2).val := by simp [S, specializedFactor, h]
      rw [hsa]
      apply hleft
      cases M with
      | nil => simp
      | cons b M =>
        have hab := (List.isChain_cons_cons.mp hL).1
        have hb : b.1 = true := by simpa [h] using other_bool hab
        exact htrue b M hb (List.isChain_cons_cons.mp hL).2
          (fun c hc => hA c (List.mem_cons.mpr (Or.inr hc)))
    · exact htrue a M h hL hA

private lemma unit_product_val {R α : Type} [Monoid R] (L : List α) (A : α → Rˣ) :
    (L.map A).prod.val = (L.map fun a => (A a).val).prod := by
  change (Units.coeHom R) (L.map A).prod = (L.map ((Units.coeHom R) ∘ A)).prod
  rw [map_list_prod (Units.coeHom R), List.map_map]

/- Multiplying each conjugated factor by the new indeterminate gives a
polynomial matrix. The specialized product is nonzero, while a scalar
multiple of the identity with this many factors of the indeterminate
specializes to zero. -/
private lemma alternating_image_ne_one {K : Type} [Field K] {α : Type}
    (A : α → GL2 K) (L : List (Bool × α))
    (hL : L.IsChain fun a b => a.1 ≠ b.1)
    (hA : ∀ a ∈ L, (A a.2).val 0 1 ≠ 0 ∧ (A a.2).val 1 0 ≠ 0)
    (ht : ∃ a ∈ L, a.1 = true) :
    (L.map fun a => bentCopy K a.1 (A a.2)).prod ≠ 1 := by
  let p (a : Bool × α) := poleFactor a.1 (A a.2)
  let r (a : Bool × α) : Polynomial K := poleScale a.1
  let B (a : Bool × α) := bentCopy K a.1 (A a.2)
  let f := includePolynomial K
  intro h
  change (L.map B).prod = 1 at h
  have hh : (L.map p).prod = (L.map r).prod • (1 : Mat (Polynomial K)) := by
    apply Matrix.map_injective (includePolynomial_injective K)
    change f.mapMatrix (L.map p).prod = f.mapMatrix ((L.map r).prod • 1)
    rw [map_list_prod f.mapMatrix, List.map_map, show ((⇑f.mapMatrix) ∘ p) =
      (fun a => f (r a) • (B a).val) from funext (fun a => poleFactor_scaled a.1 (A a.2)),
      scaled_prod, ← unit_product_val, h, Units.val_one]
    have hprod : f (L.map r).prod = (L.map (fun a => f (r a))).prod := by
      change f (L.map r).prod = (L.map (f ∘ r)).prod
      rw [map_list_prod f, List.map_map]
    rw [← hprod]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne hij]
  let e := evalRingHom (0 : K)
  have hz : e (L.map r).prod = 0 := by
    rw [map_list_prod e, List.map_map]
    obtain ⟨a, ha, he⟩ := ht
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨a, ha, by simp [e, r, poleScale, he]⟩
  have hh' := congrArg e.mapMatrix hh
  have hright : e.mapMatrix ((L.map r).prod • (1 : Mat (Polynomial K))) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hz]
    · simp [Matrix.one_apply_ne hij]
  rw [hright, map_list_prod e.mapMatrix, List.map_map, show ((⇑e.mapMatrix) ∘ p) =
    (fun a => specializedFactor a.1 (A a.2)) from
    funext (fun a => poleFactor_eval a.1 (A a.2))] at hh'
  exact specialized_product_ne_zero A L hL hA hh'

private lemma chain_entries {F : Type} [Group F] (w : F) (L : List (Bool × F))
    (h : L.IsChain (fun a b => a.1 ≠ b.1 ∧ a.2 ∉ Subgroup.zpowers w ∧
      b.2 ∉ Subgroup.zpowers w)) (hlen : 2 ≤ L.length) :
    (∀ a ∈ L, a.2 ∉ Subgroup.zpowers w) ∧ ∃ a ∈ L, a.1 = true := by
  have hmem {a b : Bool × F} {M : List (Bool × F)}
      (h' : (a :: b :: M).IsChain (fun a b => a.1 ≠ b.1 ∧ a.2 ∉ Subgroup.zpowers w ∧
        b.2 ∉ Subgroup.zpowers w)) :
      ∀ c ∈ a :: b :: M, c.2 ∉ Subgroup.zpowers w := by
    induction M generalizing a b with
    | nil =>
      obtain ⟨hab, _⟩ := List.isChain_cons_cons.mp h'
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hab.2.1
      · exact hab.2.2
    | cons x M ih =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h'
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab.2.1
      · exact ih hrest c hc
  obtain ⟨a, b, M, rfl⟩ : ∃ a b M, L = a :: b :: M := by
    cases L with
    | nil => simp at hlen
    | cons a M =>
      cases M with
      | nil => simp at hlen
      | cons b M => exact ⟨a, b, M, rfl⟩
  refine ⟨hmem h, ?_⟩
  have hab := (List.isChain_cons_cons.mp h).1.1
  cases ha : a.1
  · exact ⟨b, by simp, by simpa [ha] using other_bool hab⟩
  · exact ⟨a, by simp, ha⟩

/- The free group acts by the two copies on the diagonal blocks. The matrix
adjoined for the square root swaps the blocks and squares to the image of
`w`. An even word acts on the first block by the alternating product. -/
private lemma linear_of_diagonal_rep {K : Type} [Field K] {d : ℕ} (w : FG d)
    (A : FG d →* GL2 K) (hA : Function.Injective A)
    (hdiag : ∃ l : Fin 2 → K, (A w).val = diagonal l)
    (hoff : ∀ g ∉ Subgroup.zpowers w, (A g).val 0 1 ≠ 0 ∧ (A g).val 1 0 ≠ 0) :
    IsLinear (G w) := by
  let K' := RationalField K
  let B (b : Bool) : FG d →* GL2 K' := (bentCopy K b).comp A
  let W := B false w
  have hW : B true w = W := bent_agree hdiag.choose_spec
  let H : FG d →* (Mat4 K')ˣ := blockHom.comp ((B false).prod (B true))
  let Z := blockFlip W
  have hZ : Z * Z = H w := by
    change blockFlip W * blockFlip W = blockUnits W (B true w)
    rw [blockFlip_sq, hW]
  obtain ⟨R, hR, hroot⟩ := exists_extension w H Z hZ
  let ι := presentedFree w
  let z := root w
  have hRι (g : FG d) : R (ι g) = blockUnits (B false g) (B true g) :=
    DFunLike.congr_fun hR g
  let C' (a : Bool × FG d) : GL2 K' :=
    if a.1 then W * B false a.2 * W⁻¹ else B true a.2
  have hletter (a : Bool × FG d) :
      R (copy ι z a.1 a.2) = blockUnits (B a.1 a.2) (C' a) := by
    rcases a with ⟨b, g⟩
    cases b
    · exact hRι g
    · simp only [copy_true, map_mul, map_inv, hRι]
      rw [show R z = Z from hroot]
      exact blockFlip_conj W (B false g) (B true g)
  have hword (L : List (Bool × FG d)) :
      R (copyWord ι z L) =
        blockUnits (L.map fun a => B a.1 a.2).prod (L.map C').prod := by
    induction L with
    | nil =>
      simp only [copyWord_nil, map_one, List.map_nil, List.prod_nil]
      exact (map_one blockHom).symm
    | cons a L ih =>
      simp only [copyWord_cons, map_mul, hletter, ih, List.map_cons, List.prod_cons]
      exact (map_mul blockHom (B a.1 a.2, C' a) (_, _)).symm
  have hinj : Function.Injective R := by
    apply (injective_iff_map_eq_one R).mpr
    intro g hg
    obtain ⟨L, b, he⟩ := copyWord_normal w g
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at he
      obtain ⟨M, hM, hchain⟩ := shortest_copyWord ι z w (root_sq w) L
      have he' : g = copyWord ι z M := he.trans hM.symm
      have hfirst : (M.map fun a => B a.1 a.2).prod = 1 := by
        apply first_block_eq_one
        rwa [he', hword] at hg
      cases M with
      | nil => simpa using he'
      | cons a M =>
        cases M with
        | nil =>
          have ha : a.2 = 1 := by
            apply ((bentCopy_injective K a.1).comp hA)
            simpa [B] using hfirst
          simpa [ha] using he'
        | cons b M =>
          have ⟨hentries, ht⟩ := chain_entries w (a :: b :: M) hchain (by simp)
          exact False.elim <| alternating_image_ne_one A (a :: b :: M)
            (hchain.imp (fun _ _ h => h.1)) (fun a ha => hoff _ (hentries _ ha)) ht hfirst
    · simp only [↓reduceIte] at he
      rw [he, map_mul, hword, show R z = Z from hroot] at hg
      exact False.elim (blockFlip_ne_one W _ _ hg)
  let e := Units.mapEquiv (Matrix.reindexRingEquiv K' (@finSumFinEquiv 2 2)).toMulEquiv
  exact ⟨K', inferInstance, 4, e.toMonoidHom.comp R,
    e.injective.comp hinj⟩

end

end OMA.S_mo_336752

theorem OMA.solution : type_of% @OMA.S_mo_336752.main := by
  intro d w hw
  obtain ⟨A, hA, hd, ho⟩ := OMA.S_mo_336752.free_rep_diagonal hw
  exact OMA.S_mo_336752.linear_of_diagonal_rep w A hA hd ho
