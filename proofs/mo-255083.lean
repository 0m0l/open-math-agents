import OMAStatements.S_mo_255083

/-!
# Disproof of MathOverflow 255083

Source: https://mathoverflow.net/questions/255083
Credit: @Andyi955

We disprove `OMA.S_mo_255083.main` by constructing a finite-dimensional, strictly unital
counterexample over `ℚ` for `k = 2`.

Let `A = ℚ · 1 ⊕ ℚ · e₁ ⊕ ℚ · e₂` be the `ℤ`-graded `ℚ`-vector space concentrated in
degrees `0, 1, 2`. Equip `A` with the strictly unital associative product `m₂` where `1`
is the unit and `eᵢ · eⱼ = 0`, and define two minimal `A_∞`-algebra structures `A_m` and
`A_n` having the same binary product `m₂ = n₂`, vanishing `m_r = n_r = 0` for `r ∉ {2, 3}`,
and ternary operations:
  `m₃(e₁, e₁, e₁) = e₂`,   `n₃(e₁, e₁, e₁) = 2 e₂`
(vanishing on all other basis triples).

1. Both `A_m` and `A_n` satisfy all Stasheff identities (the `n = 4` identity telescopes
   because `1` is a strict unit and `eᵢ · eⱼ = 0`, and all `n ≥ 5` terms vanish).
2. `A_m` and `A_n` are strictly isomorphic via `f₁(1) = 1`, `f₁(e₁) = e₁`, `f₁(e₂) = 2 e₂`,
   and they have identical `2`-truncations (`m₂ = n₂`).
3. Any `A_∞`-morphism `g = (id, g₂, g₃, ...) : A_m → A_n` satisfies `deg(g₂(e₁, e₁)) = 1`,
   so the degree-`0` coordinate of `g₂(e₁, e₁)` vanishes, whence
   `m₂(e₁, g₂(e₁, e₁)) = m₂(g₂(e₁, e₁), e₁) = 0`. Evaluating the arity-`3` morphism
   equation on `(e₁, e₁, e₁)` therefore forces `e₂ = 2 e₂`, a contradiction.
-/

namespace OMA.P_mo_255083

open OMA.S_mo_255083

/-- The 3-dimensional `ℤ`-graded `ℚ`-vector space `A⁰ = ℚ`, `A¹ = ℚ`, `A² = ℚ`,
and `Aᵈ = 0` for `d ∉ {0, 1, 2}`. -/
private abbrev A : ℤ → Type
  | Int.ofNat 0 => ℚ
  | Int.ofNat 1 => ℚ
  | Int.ofNat 2 => ℚ
  | Int.ofNat (_ + 3) => PUnit
  | Int.negSucc _ => PUnit

private instance instAddCommGroupA : ∀ d : ℤ, AddCommGroup (A d)
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup ℚ)
  | Int.ofNat 1 => inferInstanceAs (AddCommGroup ℚ)
  | Int.ofNat 2 => inferInstanceAs (AddCommGroup ℚ)
  | Int.ofNat (_ + 3) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

private instance instModuleA : ∀ d : ℤ, Module ℚ (A d)
  | Int.ofNat 0 => inferInstanceAs (Module ℚ ℚ)
  | Int.ofNat 1 => inferInstanceAs (Module ℚ ℚ)
  | Int.ofNat 2 => inferInstanceAs (Module ℚ ℚ)
  | Int.ofNat (_ + 3) => inferInstanceAs (Module ℚ PUnit)
  | Int.negSucc _ => inferInstanceAs (Module ℚ PUnit)

private abbrev V : Type := DirectSum ℤ A

private lemma eq_iff (x y : V) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext d
    match d with
    | Int.ofNat 0 => exact h0
    | Int.ofNat 1 => exact h1
    | Int.ofNat 2 => exact h2
    | Int.ofNat (_ + 3) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _

/-- Construct an element of `V` from its degree `0`, `1`, `2` coordinates. -/
private noncomputable def mkV (a b c : ℚ) : V :=
  DirectSum.of A 0 a + DirectSum.of A 1 b + DirectSum.of A 2 c

private lemma of_apply_zero_of_ne {d : ℤ} (hd : d ≠ 0) (a : A d) :
    (DirectSum.of A d a) 0 = 0 :=
  DirectSum.of_eq_of_ne d 0 a hd.symm

private lemma of_apply_one_of_ne {d : ℤ} (hd : d ≠ 1) (a : A d) :
    (DirectSum.of A d a) 1 = 0 :=
  DirectSum.of_eq_of_ne d 1 a hd.symm

private lemma of_apply_two_of_ne {d : ℤ} (hd : d ≠ 2) (a : A d) :
    (DirectSum.of A d a) 2 = 0 :=
  DirectSum.of_eq_of_ne d 2 a hd.symm

private lemma mkV_apply_zero (a b c : ℚ) : mkV a b c 0 = a := by
  change (DirectSum.of A 0 a) 0 + (DirectSum.of A 1 b) 0 + (DirectSum.of A 2 c) 0 = a
  rw [DirectSum.of_eq_same (β := A) (0 : ℤ) a,
    of_apply_zero_of_ne (by decide : (1 : ℤ) ≠ 0) b,
    of_apply_zero_of_ne (by decide : (2 : ℤ) ≠ 0) c]
  ring

private lemma mkV_apply_one (a b c : ℚ) : mkV a b c 1 = b := by
  change (DirectSum.of A 0 a) 1 + (DirectSum.of A 1 b) 1 + (DirectSum.of A 2 c) 1 = b
  rw [of_apply_one_of_ne (by decide : (0 : ℤ) ≠ 1) a,
    DirectSum.of_eq_same (β := A) (1 : ℤ) b,
    of_apply_one_of_ne (by decide : (2 : ℤ) ≠ 1) c]
  ring

private lemma mkV_apply_two (a b c : ℚ) : mkV a b c 2 = c := by
  change (DirectSum.of A 0 a) 2 + (DirectSum.of A 1 b) 2 + (DirectSum.of A 2 c) 2 = c
  rw [of_apply_two_of_ne (by decide : (0 : ℤ) ≠ 2) a,
    of_apply_two_of_ne (by decide : (1 : ℤ) ≠ 2) b,
    DirectSum.of_eq_same (β := A) (2 : ℤ) c]
  ring

private lemma smul_rat_apply_zero (r : ℚ) (x : V) : (r • x) 0 = r * x 0 := rfl
private lemma smul_rat_apply_one (r : ℚ) (x : V) : (r • x) 1 = r * x 1 := rfl
private lemma smul_rat_apply_two (r : ℚ) (x : V) : (r • x) 2 = r * x 2 := rfl

private lemma smul_int_apply_zero (z : ℤ) (x : V) : (z • x) 0 = (z : ℚ) * x 0 := by
  change z • (x 0 : ℚ) = (z : ℚ) * x 0
  simp [zsmul_eq_mul]

private lemma smul_int_apply_one (z : ℤ) (x : V) : (z • x) 1 = (z : ℚ) * x 1 := by
  change z • (x 1 : ℚ) = (z : ℚ) * x 1
  simp [zsmul_eq_mul]

private lemma smul_int_apply_two (z : ℤ) (x : V) : (z • x) 2 = (z : ℚ) * x 2 := by
  change z • (x 2 : ℚ) = (z : ℚ) * x 2
  simp [zsmul_eq_mul]

private lemma neg_apply_zero (x : V) : (-x) 0 = -(x 0) := rfl
private lemma neg_apply_one (x : V) : (-x) 1 = -(x 1) := rfl
private lemma neg_apply_two (x : V) : (-x) 2 = -(x 2) := rfl

/-- The strictly unital square-zero binary multiplication `m₂` on `V`. -/
private noncomputable def m2 : MultilinearMap ℚ (fun _ : Fin 2 => V) V where
  toFun v :=
    mkV (v 0 0 * v 1 0)
        (v 0 0 * v 1 1 + v 0 1 * v 1 0)
        (v 0 0 * v 1 2 + v 0 2 * v 1 0)
  map_update_add' v i x y := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
    · rw [eq_iff]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp [mkV_apply_zero, mkV_apply_one, mkV_apply_two]
        ring
  map_update_smul' v i r x := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
    · rw [eq_iff]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp [mkV_apply_zero, mkV_apply_one, mkV_apply_two,
          smul_rat_apply_zero, smul_rat_apply_one, smul_rat_apply_two]
        ring

private lemma m2_apply_zero (v : Fin 2 → V) : m2 v 0 = v 0 0 * v 1 0 :=
  mkV_apply_zero _ _ _

private lemma m2_apply_one (v : Fin 2 → V) :
    m2 v 1 = v 0 0 * v 1 1 + v 0 1 * v 1 0 :=
  mkV_apply_one _ _ _

private lemma m2_apply_two (v : Fin 2 → V) :
    m2 v 2 = v 0 0 * v 1 2 + v 0 2 * v 1 0 :=
  mkV_apply_two _ _ _

private lemma m2_eq_zero_of_zero_coords (v : Fin 2 → V) (h0 : v 0 0 = 0) (h1 : v 1 0 = 0) :
    m2 v = 0 := by
  rw [eq_iff]
  simp [m2_apply_zero, m2_apply_one, m2_apply_two, h0, h1]

private lemma m2_homogeneous : IsHomogeneous (2 - ((2 : ℕ) : ℤ)) m2 := by
  intro d a e he
  have hsum : (∑ i : Fin 2, d i) + (2 - ((2 : ℕ) : ℤ)) = d 0 + d 1 := by
    simp [Fin.sum_univ_two]
  rw [hsum] at he
  match e with
  | Int.ofNat 0 =>
    change m2 _ 0 = 0
    change (0 : ℤ) ≠ d 0 + d 1 at he
    rw [m2_apply_zero]
    by_cases h0 : d 0 = 0
    · have h1 : d 1 ≠ 0 := by omega
      simp [of_apply_zero_of_ne h1]
    · simp [of_apply_zero_of_ne h0]
  | Int.ofNat 1 =>
    change m2 _ 1 = 0
    change (1 : ℤ) ≠ d 0 + d 1 at he
    rw [m2_apply_one]
    have ht1 : (DirectSum.of A (d 0) (a 0)) 0 * (DirectSum.of A (d 1) (a 1)) 1 = 0 := by
      by_cases h0 : d 0 = 0
      · have h1 : d 1 ≠ 1 := by omega
        simp [of_apply_one_of_ne h1]
      · simp [of_apply_zero_of_ne h0]
    have ht2 : (DirectSum.of A (d 0) (a 0)) 1 * (DirectSum.of A (d 1) (a 1)) 0 = 0 := by
      by_cases h0 : d 0 = 1
      · have h1 : d 1 ≠ 0 := by omega
        simp [of_apply_zero_of_ne h1]
      · simp [of_apply_one_of_ne h0]
    rw [ht1, ht2, add_zero]
  | Int.ofNat 2 =>
    change m2 _ 2 = 0
    change (2 : ℤ) ≠ d 0 + d 1 at he
    rw [m2_apply_two]
    have ht1 : (DirectSum.of A (d 0) (a 0)) 0 * (DirectSum.of A (d 1) (a 1)) 2 = 0 := by
      by_cases h0 : d 0 = 0
      · have h1 : d 1 ≠ 2 := by omega
        simp [of_apply_two_of_ne h1]
      · simp [of_apply_zero_of_ne h0]
    have ht2 : (DirectSum.of A (d 0) (a 0)) 2 * (DirectSum.of A (d 1) (a 1)) 0 = 0 := by
      by_cases h0 : d 0 = 2
      · have h1 : d 1 ≠ 0 := by omega
        simp [of_apply_zero_of_ne h1]
      · simp [of_apply_two_of_ne h0]
    rw [ht1, ht2, add_zero]
  | Int.ofNat (_ + 3) => exact Subsingleton.elim _ _
  | Int.negSucc _ => exact Subsingleton.elim _ _

/-- The ternary operation `m₃(c)` sending `(e₁, e₁, e₁) ↦ c · e₂` and vanishing on
all other basis triples. -/
private noncomputable def m3 (c : ℚ) : MultilinearMap ℚ (fun _ : Fin 3 => V) V where
  toFun v := mkV 0 0 (c * (v 0 1 * v 1 1 * v 2 1))
  map_update_add' v i x y := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
    · rw [eq_iff]
      refine ⟨by simp [mkV_apply_zero], by simp [mkV_apply_one], ?_⟩
      simp [mkV_apply_two]
      ring
  map_update_smul' v i r x := by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;>
    · rw [eq_iff]
      refine ⟨by simp [mkV_apply_zero, smul_rat_apply_zero],
        by simp [mkV_apply_one, smul_rat_apply_one], ?_⟩
      simp [mkV_apply_two, smul_rat_apply_one, smul_rat_apply_two]
      ring

private lemma m3_apply_zero (c : ℚ) (v : Fin 3 → V) : m3 c v 0 = 0 :=
  mkV_apply_zero _ _ _

private lemma m3_apply_one (c : ℚ) (v : Fin 3 → V) : m3 c v 1 = 0 :=
  mkV_apply_one _ _ _

private lemma m3_apply_two (c : ℚ) (v : Fin 3 → V) :
    m3 c v 2 = c * (v 0 1 * v 1 1 * v 2 1) :=
  mkV_apply_two _ _ _

private lemma m3_homogeneous (c : ℚ) : IsHomogeneous (2 - ((3 : ℕ) : ℤ)) (m3 c) := by
  intro d a e he
  have hsum : (∑ i : Fin 3, d i) + (2 - ((3 : ℕ) : ℤ)) = d 0 + d 1 + d 2 - 1 := by
    simp [Fin.sum_univ_three]
    ring
  rw [hsum] at he
  match e with
  | Int.ofNat 0 => exact m3_apply_zero c _
  | Int.ofNat 1 => exact m3_apply_one c _
  | Int.ofNat 2 =>
    change m3 c _ 2 = 0
    change (2 : ℤ) ≠ d 0 + d 1 + d 2 - 1 at he
    rw [m3_apply_two]
    by_cases h0 : d 0 = 1
    · by_cases h1 : d 1 = 1
      · have h2 : d 2 ≠ 1 := by omega
        simp [of_apply_one_of_ne h2]
      · simp [of_apply_one_of_ne h1]
    · simp [of_apply_one_of_ne h0]
  | Int.ofNat (_ + 3) => exact Subsingleton.elim _ _
  | Int.negSucc _ => exact Subsingleton.elim _ _

/-- The full sequence of operations `(0, m₂, m₃(c), 0, 0, ...)`. -/
private noncomputable def mOps (c : ℚ) : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V
  | 2 => m2
  | 3 => m3 c
  | _ => 0

private lemma mOps_eq_zero_of_ne {c : ℚ} {r : ℕ} (h2 : r ≠ 2) (h3 : r ≠ 3) :
    mOps c r = 0 := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => exact absurd rfl h2
  | 3 => exact absurd rfl h3
  | _ + 4 => rfl

private lemma mOps_homogeneous (c : ℚ) (r : ℕ) (_ : 1 ≤ r) :
    IsHomogeneous (2 - (r : ℤ)) (mOps c r) := by
  match r with
  | 2 => exact m2_homogeneous
  | 3 => exact m3_homogeneous c
  | 0 | 1 | _ + 4 =>
    intro d a e _
    simp [mOps]

private lemma signZ_mul_of_zero (d : ℤ) (a : A d) :
    (signZ (3 + (-1 : ℤ) * d) : ℚ) * (DirectSum.of A d a) 0 =
      -((DirectSum.of A d a) 0) := by
  by_cases hd : d = 0
  · subst hd
    norm_num [signZ]
  · simp [of_apply_zero_of_ne hd]

private lemma mOps_stasheff_n3 (c : ℚ) (d : Fin 3 → ℤ) (a : ∀ i : Fin 3, A (d i)) :
    let v : Fin 3 → V := fun i => DirectSum.of A (d i) (a i)
    (∑ r ∈ Finset.range 3,
      ∑ s ∈ Finset.Icc 1 (3 - r),
        let t := 3 - r - s
        signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
          mOps c (r + 1 + t) (splice v r s t (mOps c s (slice v r s)))) = 0 := by
  intro v
  have hterm :
      (∑ r ∈ Finset.range 3,
        ∑ s ∈ Finset.Icc 1 (3 - r),
          let t := 3 - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            mOps c (r + 1 + t) (splice v r s t (mOps c s (slice v r s))))
      =
      (-1 : ℤ) • m2 (splice v 0 2 1 (m2 (slice v 0 2))) +
      (1 : ℤ) • m2 (splice v 1 2 0 (m2 (slice v 1 2))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    simp only [hIcc1, hIcc2, hIcc3, Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true]
    have h01 : mOps c 1 = 0 := rfl
    have hm2 : mOps c 2 = m2 := rfl
    have hm3 : mOps c 3 = m3 c := rfl
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd, h01, hm2,
      zero_apply, smul_zero, add_zero]
    have h01' : mOps c 3 (splice v 0 1 2 0) = 0 := by
      rw [hm3]
      exact (m3 c).map_coord_zero (0 : Fin 3) (by simp [splice])
    have h11' : mOps c 3 (splice v 1 1 1 0) = 0 := by
      rw [hm3]
      exact (m3 c).map_coord_zero (1 : Fin 3) (by simp [splice])
    have h21' : mOps c 3 (splice v 2 1 0 0) = 0 := by
      rw [hm3]
      exact (m3 c).map_coord_zero (2 : Fin 3) (by simp [splice])
    rw [h01', h11', h21']
    simp only [smul_zero, zero_add, add_zero]
    have h02' : signZ (((0 * 2 + 1 : ℕ) : ℤ) + (2 - ((2 : ℕ) : ℤ)) * ∑ j : Fin 0, extDeg d j.1) = -1 := by
      norm_num [signZ]
    have h12' : signZ (((1 * 2 : ℕ) : ℤ) + (2 - ((2 : ℕ) : ℤ)) * ∑ j : Fin 1, extDeg d j.1) = 1 := by
      norm_num [signZ]
    rw [h02', h12']
  rw [hterm, eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [neg_apply_zero, m2_apply_zero, splice, slice, extVec]
    ring
  · simp [neg_apply_one, m2_apply_one, m2_apply_zero, splice, slice, extVec]
    ring
  · simp [neg_apply_two, m2_apply_two, m2_apply_zero, splice, slice, extVec]
    ring

private lemma mOps_stasheff_n4 (c : ℚ) (d : Fin 4 → ℤ) (a : ∀ i : Fin 4, A (d i)) :
    let v : Fin 4 → V := fun i => DirectSum.of A (d i) (a i)
    (∑ r ∈ Finset.range 4,
      ∑ s ∈ Finset.Icc 1 (4 - r),
        let t := 4 - r - s
        signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
          mOps c (r + 1 + t) (splice v r s t (mOps c s (slice v r s)))) = 0 := by
  intro v
  have hterm :
      (∑ r ∈ Finset.range 4,
        ∑ s ∈ Finset.Icc 1 (4 - r),
          let t := 4 - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            mOps c (r + 1 + t) (splice v r s t (mOps c s (slice v r s))))
      =
      (1 : ℤ) • m3 c (splice v 0 2 2 (m2 (slice v 0 2))) +
      (-1 : ℤ) • m2 (splice v 0 3 1 (m3 c (slice v 0 3))) +
      (-1 : ℤ) • m3 c (splice v 1 2 1 (m2 (slice v 1 2))) +
      signZ (3 + (-1 : ℤ) * d 0) • m2 (splice v 1 3 0 (m3 c (slice v 1 3))) +
      (1 : ℤ) • m3 c (splice v 2 2 0 (m2 (slice v 2 2))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    simp only [hIcc1, hIcc2, hIcc3, hIcc4, Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true]
    have h01 : mOps c 1 = 0 := rfl
    have h04 : mOps c 4 = 0 := rfl
    have hm2 : mOps c 2 = m2 := rfl
    have hm3 : mOps c 3 = m3 c := rfl
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd, h01, h04, hm2, hm3,
      zero_apply, smul_zero, add_zero, zero_add]
    have s02 : signZ (((0 * 2 + 2 : ℕ) : ℤ) + (2 - ((2 : ℕ) : ℤ)) * ∑ j : Fin 0, extDeg d j.1) = 1 := by
      norm_num [signZ]
    have s03 : signZ (((0 * 3 + 1 : ℕ) : ℤ) + (2 - ((3 : ℕ) : ℤ)) * ∑ j : Fin 0, extDeg d j.1) = -1 := by
      norm_num [signZ]
    have s12 : signZ (((1 * 2 + 1 : ℕ) : ℤ) + (2 - ((2 : ℕ) : ℤ)) * ∑ j : Fin 1, extDeg d j.1) = -1 := by
      norm_num [signZ]
    have s13 : signZ (((1 * 3 : ℕ) : ℤ) + (2 - ((3 : ℕ) : ℤ)) * ∑ j : Fin 1, extDeg d j.1) =
        signZ (3 + (-1 : ℤ) * d 0) := by
      simp [extDeg]
    have s22 : signZ (((2 * 2 : ℕ) : ℤ) + (2 - ((2 : ℕ) : ℤ)) * ∑ j : Fin 2, extDeg d j.1) = 1 := by
      norm_num [signZ]
    rw [s02, s03, s12, s13, s22]
    abel
  rw [hterm, eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [neg_apply_zero, smul_int_apply_zero, m2_apply_zero, m3_apply_zero, splice]
  · simp [neg_apply_one, smul_int_apply_one, m2_apply_one, m3_apply_one, m3_apply_zero, splice]
  · simp [neg_apply_two, smul_int_apply_two, m2_apply_two, m3_apply_two,
      m3_apply_zero, m2_apply_one, splice, slice, extVec]
    have hsign : (signZ (3 + -d 0) : ℚ) * v 0 0 = -(v 0 0) := by
      simpa using signZ_mul_of_zero (d 0) (a 0)
    have hmul :
        (signZ (3 + -d 0) : ℚ) * (v 0 0 * (c * (v 1 1 * v 2 1 * v 3 1))) =
        -(v 0 0 * (c * (v 1 1 * v 2 1 * v 3 1))) := by
      calc
        (signZ (3 + -d 0) : ℚ) * (v 0 0 * (c * (v 1 1 * v 2 1 * v 3 1)))
          = ((signZ (3 + -d 0) : ℚ) * v 0 0) * (c * (v 1 1 * v 2 1 * v 3 1)) := by ring
        _ = (-(v 0 0)) * (c * (v 1 1 * v 2 1 * v 3 1)) := by rw [hsign]
        _ = -(v 0 0 * (c * (v 1 1 * v 2 1 * v 3 1))) := by ring
    rw [hmul]
    ring

private lemma mOps_three_eq_zero_of_coord_one_zero {c : ℚ} {k : ℕ} (hk : k = 3)
    (w : Fin k → V) (idx : Fin k) (hcoord : w idx 1 = 0) : mOps c k w = 0 := by
  subst hk
  change m3 c w = 0
  rw [eq_iff]
  refine ⟨m3_apply_zero _ _, m3_apply_one _ _, ?_⟩
  rw [m3_apply_two]
  fin_cases idx <;> simp_all

private lemma mOps_stasheff_term_zero_of_ge5 (c : ℚ) (n : ℕ) (hn : 5 ≤ n)
    (v : Fin n → V) (r s : ℕ) (_hr : r < n) (hs1 : 1 ≤ s) (hs2 : s ≤ n - r) :
    mOps c (r + 1 + (n - r - s)) (splice v r s (n - r - s) (mOps c s (slice v r s))) = 0 := by
  by_cases hs : s = 2 ∨ s = 3
  · by_cases ho : r + 1 + (n - r - s) = 2 ∨ r + 1 + (n - r - s) = 3
    · have hs3 : s = 3 := by omega
      have ho3 : r + 1 + (n - r - s) = 3 := by omega
      subst hs3
      apply mOps_three_eq_zero_of_coord_one_zero ho3 _ ⟨r, by omega⟩
      simp [splice, mOps, m3_apply_one]
    · push Not at ho
      rw [mOps_eq_zero_of_ne ho.1 ho.2, zero_apply]
  · push Not at hs
    rw [mOps_eq_zero_of_ne hs.1 hs.2, zero_apply]
    exact (mOps c (r + 1 + (n - r - s))).map_coord_zero ⟨r, by omega⟩ (by simp [splice])

/-- Construct the minimal `A_∞`-algebra `mkAlg c` with `m₂` and `m₃(c)`. -/
private noncomputable def mkAlg (c : ℚ) : AInfinityAlgebra ℚ A where
  m := mOps c
  homogeneous := mOps_homogeneous c
  stasheff := by
    intro n hn d a
    match n with
    | 0 => omega
    | 1 =>
      simp [mOps]
    | 2 =>
      intro v
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.reduceSub, hIcc1, hIcc2, Finset.sum_insert, Finset.sum_singleton,
        Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Nat.reduceAdd]
      have h1 : mOps c 1 = 0 := rfl
      have h2 : mOps c 2 = m2 := rfl
      have hz0 : m2 (splice v 0 1 1 0) = 0 :=
        m2.map_coord_zero (0 : Fin 2) (by simp [splice])
      have hz1 : m2 (splice v 1 1 0 0) = 0 :=
        m2.map_coord_zero (1 : Fin 2) (by simp [splice])
      simp [h1, h2, hz0, hz1]
    | 3 => exact mOps_stasheff_n3 c d a
    | 4 => exact mOps_stasheff_n4 c d a
    | m + 5 =>
      intro v
      apply Finset.sum_eq_zero
      intro r hr
      apply Finset.sum_eq_zero
      intro s hs
      dsimp only
      have hr' : r < m + 5 := Finset.mem_range.mp hr
      have hs' := Finset.mem_Icc.mp hs
      rw [mOps_stasheff_term_zero_of_ge5 c (m + 5) (by omega) v r s hr' hs'.1 hs'.2, smul_zero]

private noncomputable def Am : AInfinityAlgebra ℚ A := mkAlg 1
private noncomputable def An : AInfinityAlgebra ℚ A := mkAlg 2

/-- The linear automorphism `f₁(1) = 1`, `f₁(e₁) = e₁`, `f₁(e₂) = 2 e₂`. -/
private noncomputable def f1 : MultilinearMap ℚ (fun _ : Fin 1 => V) V where
  toFun v := mkV (v 0 0) (v 0 1) (2 * v 0 2)
  map_update_add' v i x y := by
    fin_cases i
    rw [eq_iff]
    refine ⟨by simp [mkV_apply_zero], by simp [mkV_apply_one], ?_⟩
    simp [mkV_apply_two]
    ring
  map_update_smul' v i r x := by
    fin_cases i
    rw [eq_iff]
    refine ⟨by simp [mkV_apply_zero, smul_rat_apply_zero],
      by simp [mkV_apply_one, smul_rat_apply_one], ?_⟩
    simp [mkV_apply_two, smul_rat_apply_two]
    ring

private lemma f1_apply_zero (v : Fin 1 → V) : f1 v 0 = v 0 0 := mkV_apply_zero _ _ _
private lemma f1_apply_one (v : Fin 1 → V) : f1 v 1 = v 0 1 := mkV_apply_one _ _ _
private lemma f1_apply_two (v : Fin 1 → V) : f1 v 2 = 2 * v 0 2 := mkV_apply_two _ _ _

private noncomputable def fOps : ∀ r : ℕ, MultilinearMap ℚ (fun _ : Fin r => V) V
  | 1 => f1
  | _ => 0

private lemma fOps_eq_zero_of_ne_one {r : ℕ} (hr : r ≠ 1) : fOps r = 0 := by
  match r with
  | 0 => rfl
  | 1 => exact absurd rfl hr
  | _ + 2 => rfl

private lemma fOps_homogeneous (r : ℕ) (_ : 1 ≤ r) :
    IsHomogeneous (1 - (r : ℤ)) (fOps r) := by
  match r with
  | 1 =>
    intro d a e he
    simp at he
    match e with
    | Int.ofNat 0 =>
      change f1 _ 0 = 0
      change (0 : ℤ) ≠ d 0 at he
      rw [f1_apply_zero]
      exact of_apply_zero_of_ne he.symm _
    | Int.ofNat 1 =>
      change f1 _ 1 = 0
      change (1 : ℤ) ≠ d 0 at he
      rw [f1_apply_one]
      exact of_apply_one_of_ne he.symm _
    | Int.ofNat 2 =>
      change f1 _ 2 = 0
      change (2 : ℤ) ≠ d 0 at he
      rw [f1_apply_two, of_apply_two_of_ne he.symm _, mul_zero]
    | Int.ofNat (_ + 3) => exact Subsingleton.elim _ _
    | Int.negSucc _ => exact Subsingleton.elim _ _
  | 0 | _ + 2 =>
    intro d a e _
    simp [fOps]

private lemma sum_compositions_of_all_ones {W : Type} [AddCommMonoid W] :
    ∀ (n : ℕ) (F : List ℕ → W),
      (∀ c, (∃ x ∈ c, x ≠ 1) → F c = 0) →
      ((compositions n).map F).sum = F (List.replicate n 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF
    cases n with
    | zero =>
      simp [compositions]
    | succ m =>
      have hfin :
          List.finRange (m + 1) =
            (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := by
        rw [List.finRange_succ]
      simp only [compositions, List.map_flatMap, List.map_map]
      rw [hfin, List.flatMap_cons, List.sum_append]
      have hrest :
          (((List.finRange m).map Fin.succ).flatMap fun i =>
            (compositions (m - i.1)).map (F ∘ fun rest => (i.1 + 1) :: rest)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_flatMap.mp hz with ⟨i, hi, hz'⟩
        rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
        rcases List.mem_map.mp hz' with ⟨rest, _, rfl⟩
        exact hF ((j.1 + 1 + 1) :: rest) ⟨j.1 + 1 + 1, by simp, by omega⟩
      rw [hrest, add_zero]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add]
      have hih := ih m (Nat.lt_succ_self m) (fun rest => F (1 :: rest)) (by
        intro rest ⟨x, hx, hx1⟩
        exact hF (1 :: rest) ⟨x, List.mem_cons_of_mem 1 hx, hx1⟩)
      simpa [Function.comp_def, List.replicate_succ] using hih

private lemma strict_compat_eq (n : ℕ) (v : Fin n → V) :
    f1 (fun _ => Am.m n v) = An.m n (fun p => f1 (fun _ => v p)) := by
  match n with
  | 0 | 1 | _ + 4 =>
    rw [eq_iff]
    simp [Am, An, mkAlg, mOps, f1_apply_zero, f1_apply_one, f1_apply_two]
  | 2 =>
    rw [eq_iff]
    refine ⟨by simp [Am, An, mkAlg, mOps, f1_apply_zero, m2_apply_zero],
      by simp [Am, An, mkAlg, mOps, f1_apply_zero, f1_apply_one, m2_apply_one], ?_⟩
    simp [Am, An, mkAlg, mOps, f1_apply_zero, f1_apply_two, m2_apply_two]
    ring
  | 3 =>
    rw [eq_iff]
    refine ⟨by simp [Am, An, mkAlg, mOps, f1_apply_zero, m3_apply_zero],
      by simp [Am, An, mkAlg, mOps, f1_apply_one, m3_apply_one], ?_⟩
    simp [Am, An, mkAlg, mOps, f1_apply_one, f1_apply_two, m3_apply_two]

private lemma an_m_cast_eq {n L : ℕ} (hL : L = n) (v : Fin n → V)
    (w : Fin L → V) (hw : ∀ p : Fin L, w p = f1 (fun _ => v ⟨p.1, hL ▸ p.2⟩)) :
    An.m L w = An.m n (fun p => f1 (fun _ => v p)) := by
  subst hL
  congr 1
  funext p
  exact hw p

/-- The strict `A_∞`-isomorphism `iso = (f₁, 0, 0, ...) : Am → An`. -/
private noncomputable def iso : AInfinityMorphism Am An where
  f := fOps
  homogeneous := fOps_homogeneous
  compat := by
    intro n hn d a v
    have hlhs :
        (∑ r ∈ Finset.range n,
          ∑ s ∈ Finset.Icc 1 (n - r),
            let t := n - r - s
            signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
              fOps (r + 1 + t) (splice v r s t (Am.m s (slice v r s))))
        =
        f1 (fun _ => Am.m n v) := by
      have hzero_r : ∀ r ∈ Finset.range n, r ≠ 0 →
          (∑ s ∈ Finset.Icc 1 (n - r),
            let t := n - r - s
            signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
              fOps (r + 1 + t) (splice v r s t (Am.m s (slice v r s)))) = 0 := by
        intro r _ hr
        apply Finset.sum_eq_zero
        intro s _
        dsimp only
        rw [fOps_eq_zero_of_ne_one (by omega), zero_apply, smul_zero]
      rw [Finset.sum_eq_single 0 hzero_r (by intro h; exfalso; exact h (Finset.mem_range.mpr (by omega)))]
      have hzero_s : ∀ s ∈ Finset.Icc 1 (n - 0), s ≠ n →
          (let t := n - 0 - s
           signZ (((0 * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin 0, extDeg d j.1) •
            fOps (0 + 1 + t) (splice v 0 s t (Am.m s (slice v 0 s)))) = 0 := by
        intro s hs hsn
        dsimp only
        have hs2 : s ≤ n := (Finset.mem_Icc.mp hs).2
        rw [fOps_eq_zero_of_ne_one (by omega), zero_apply, smul_zero]
      rw [Finset.sum_eq_single n hzero_s (by intro h; exfalso; exact h (Finset.mem_Icc.mpr ⟨hn, by omega⟩))]
      dsimp only
      have hsign0 : signZ (((0 * n + (n - 0 - n) : ℕ) : ℤ) + (2 - (n : ℤ)) * ∑ j : Fin 0, extDeg d j.1) = 1 := by
        simp [signZ]
      rw [hsign0, one_smul]
      have hsub : n - 0 - n = 0 := by omega
      have hslice : slice v 0 n = v := by
        funext j
        simp [slice, extVec, j.2]
      have hsplice : ∀ y : V, splice v 0 n 0 y = fun _ : Fin 1 => y := by
        intro y
        funext i
        fin_cases i
        simp [splice]
      rw [hslice]
      generalize hw : Am.m n v = w
      rw [hsub]
      simp [fOps, hsplice]
    have hrhs :
        ((compositions n).map fun c =>
          let uExp : ℤ :=
            ∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
              if uIdx.1 < vIdx.1 then
                ((c.get vIdx : ℤ) - 1) *
                  ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
              else 0
          signZ uExp •
            An.m c.length (fun p : Fin c.length =>
              fOps (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum
        =
        An.m n (fun p => f1 (fun _ => v p)) := by
      rw [sum_compositions_of_all_ones n]
      · dsimp only
        set c := List.replicate n (1 : ℕ)
        have huExp :
            (∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
              if uIdx.1 < vIdx.1 then
                ((c.get vIdx : ℤ) - 1) *
                  ((c.get uIdx : ℤ) +
                    ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro vIdx _
          apply Finset.sum_eq_zero
          intro uIdx _
          simp [c]
        have hsign : signZ 0 = 1 := by norm_num [signZ]
        rw [huExp, hsign, one_smul]
        apply an_m_cast_eq (List.length_replicate) v
        intro p
        have hp : p.1 < n := by simpa [c] using p.2
        have htake : (c.take p.1).sum = p.1 := by
          simp only [c, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hp),
            List.sum_replicate, smul_eq_mul, mul_one]
        have hgp : c.get p = 1 := by simp [c]
        revert hgp
        generalize hk : c.get p = k
        intro hk1
        subst hk1
        change f1 (fun j : Fin 1 => extVec v ((c.take p.1).sum + j.1)) =
          f1 (fun _ => v ⟨p.1, hp⟩)
        congr 1
        funext j
        fin_cases j
        simp [htake, extVec, hp]
      · intro c ⟨x, hx, hx1⟩
        dsimp only
        rcases List.get_of_mem hx with ⟨p, rfl⟩
        have hzero :
            fOps (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)) = 0 := by
          rw [fOps_eq_zero_of_ne_one hx1, zero_apply]
        have hm0 :
            An.m c.length (fun q : Fin c.length =>
              fOps (c.get q) (fun j : Fin (c.get q) => extVec v ((c.take q.1).sum + j.1))) = 0 :=
          (An.m c.length).map_coord_zero p hzero
        rw [hm0, smul_zero]
    rw [hlhs, hrhs]
    exact strict_compat_eq n v

private lemma iso_isIso : iso.IsIso := by
  constructor
  · intro x y hxy
    have h0 := congrArg (fun z : V => z 0) hxy
    have h1 := congrArg (fun z : V => z 1) hxy
    have h2 := congrArg (fun z : V => z 2) hxy
    simp only [iso, fOps, f1_apply_zero, f1_apply_one, f1_apply_two] at h0 h1 h2
    rw [eq_iff]
    exact ⟨h0, h1, by linarith⟩
  · intro y
    refine ⟨mkV (y 0) (y 1) (y 2 / 2), ?_⟩
    rw [eq_iff]
    change f1 _ 0 = y 0 ∧ f1 _ 1 = y 1 ∧ f1 _ 2 = y 2
    rw [f1_apply_zero, f1_apply_one, f1_apply_two,
      mkV_apply_zero, mkV_apply_one, mkV_apply_two]
    exact ⟨rfl, rfl, by ring⟩

private lemma compositions_three :
    compositions 3 = [[1, 1, 1], [1, 2], [2, 1], [3]] := by
  simp [compositions, List.finRange_succ]

/-- No `A_∞`-morphism `g : Am → An` can have `g₁ = id`. -/
private lemma no_id_morphism (g : AInfinityMorphism Am An)
    (hg1 : ∀ x : V, g.f 1 (fun _ => x) = x) : False := by
  let e1 : V := DirectSum.of A 1 (1 : ℚ)
  let e2 : V := DirectSum.of A 2 (1 : ℚ)
  have he1_0 : e1 0 = 0 := of_apply_zero_of_ne (by decide) _
  have he1_1 : e1 1 = 1 := DirectSum.of_eq_same (β := A) (1 : ℤ) (1 : ℚ)
  have he2_0 : e2 0 = 0 := of_apply_zero_of_ne (by decide) _
  have he2_1 : e2 1 = 0 := of_apply_one_of_ne (by decide) _
  have he2_2 : e2 2 = 1 := DirectSum.of_eq_same (β := A) (2 : ℤ) (1 : ℚ)
  have hm2_e1 : m2 (fun _ : Fin 2 => e1) = 0 := m2_eq_zero_of_zero_coords _ he1_0 he1_0
  have hg2_0 : (g.f 2 (fun _ : Fin 2 => e1)) 0 = 0 := by
    have h := g.homogeneous 2 (by omega) (fun _ : Fin 2 => (1 : ℤ)) (fun _ => (1 : ℚ)) 0
      (by simp)
    simpa [e1] using h
  have hcompat := g.compat 3 (by omega) (fun _ : Fin 3 => (1 : ℤ)) (fun _ => (1 : ℚ))
  have hlhs :
      (∑ r ∈ Finset.range 3,
        ∑ s ∈ Finset.Icc 1 (3 - r),
          let t := 3 - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg (fun _ : Fin 3 => (1 : ℤ)) j.1) •
            g.f (r + 1 + t) (splice (fun _ : Fin 3 => e1) r s t (Am.m s (slice (fun _ : Fin 3 => e1) r s))))
      = e2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    simp only [hIcc1, hIcc2, hIcc3, Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
    have hAm1 : Am.m 1 = 0 := rfl
    have hAm2 : Am.m 2 = m2 := rfl
    have hAm3 : Am.m 3 = m3 1 := rfl
    have hslice02 : slice (fun _ : Fin 3 => e1) 0 2 = fun _ : Fin 2 => e1 := by
      funext j; fin_cases j <;> simp [slice, extVec]
    have hslice12 : slice (fun _ : Fin 3 => e1) 1 2 = fun _ : Fin 2 => e1 := by
      funext j; fin_cases j <;> simp [slice, extVec]
    have hslice03 : slice (fun _ : Fin 3 => e1) 0 3 = fun _ : Fin 3 => e1 := by
      funext j; fin_cases j <;> simp [slice, extVec]
    have hm3_e1 : m3 1 (fun _ : Fin 3 => e1) = e2 := by
      rw [eq_iff]
      simp [m3_apply_zero, m3_apply_one, m3_apply_two, he1_1, he2_0, he2_1, he2_2]
    have hz01 : g.f 3 (splice (fun _ : Fin 3 => e1) 0 1 2 0) = 0 :=
      (g.f 3).map_coord_zero (0 : Fin 3) (by simp [splice])
    have hz02 : g.f 2 (splice (fun _ : Fin 3 => e1) 0 2 1 0) = 0 :=
      (g.f 2).map_coord_zero (0 : Fin 2) (by simp [splice])
    have hz11 : g.f 3 (splice (fun _ : Fin 3 => e1) 1 1 1 0) = 0 :=
      (g.f 3).map_coord_zero (1 : Fin 3) (by simp [splice])
    have hz12 : g.f 2 (splice (fun _ : Fin 3 => e1) 1 2 0 0) = 0 :=
      (g.f 2).map_coord_zero (1 : Fin 2) (by simp [splice])
    have hz21 : g.f 3 (splice (fun _ : Fin 3 => e1) 2 1 0 0) = 0 :=
      (g.f 3).map_coord_zero (2 : Fin 3) (by simp [splice])
    have hsp03 : splice (fun _ : Fin 3 => e1) 0 3 0 e2 = fun _ : Fin 1 => e2 := by
      funext i; fin_cases i; simp [splice]
    have hsign03 : signZ (((0 * 3 : ℕ) : ℤ) + (2 - ((3 : ℕ) : ℤ)) * ∑ j : Fin 0, extDeg (fun _ : Fin 3 => (1 : ℤ)) j.1) = 1 := by
      norm_num [signZ]
    rw [hAm1, hAm2, hAm3, hslice02, hslice12, hslice03, hm2_e1, hm3_e1]
    simp only [zero_apply, hz01, hz02, hz11, hz12, hz21,
      smul_zero, zero_add, add_zero, hsp03]
    rw [hsign03, one_smul]
    exact hg1 e2
  have hrhs :
      ((compositions 3).map fun c =>
        let uExp : ℤ :=
          ∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
            if uIdx.1 < vIdx.1 then
              ((c.get vIdx : ℤ) - 1) *
                ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg (fun _ : Fin 3 => (1 : ℤ)) ((c.take uIdx.1).sum + j.1))
            else 0
        signZ uExp •
          An.m c.length (fun p : Fin c.length =>
            g.f (c.get p) (fun j : Fin (c.get p) => extVec (fun _ : Fin 3 => e1) ((c.take p.1).sum + j.1)))).sum
      = mkV 0 0 2 := by
    rw [compositions_three]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have ht111 :
        An.m [1, 1, 1].length (fun p : Fin [1, 1, 1].length =>
          g.f ([1, 1, 1].get p) (fun j : Fin ([1, 1, 1].get p) =>
            extVec (fun _ : Fin 3 => e1) (([1, 1, 1].take p.1).sum + j.1))) = mkV 0 0 2 := by
      have harg :
          (fun p : Fin [1, 1, 1].length =>
            g.f ([1, 1, 1].get p) (fun j : Fin ([1, 1, 1].get p) =>
              extVec (fun _ : Fin 3 => e1) (([1, 1, 1].take p.1).sum + j.1))) =
          fun _ : Fin 3 => e1 := by
        funext p
        fin_cases p
        · change g.f 1 (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (0 + j.1)) = e1
          have : (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (0 + j.1)) = fun _ : Fin 1 => e1 := by
            funext j; fin_cases j; simp [extVec]
          rw [this, hg1]
        · change g.f 1 (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (1 + j.1)) = e1
          have : (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (1 + j.1)) = fun _ : Fin 1 => e1 := by
            funext j; fin_cases j; simp [extVec]
          rw [this, hg1]
        · change g.f 1 (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (2 + j.1)) = e1
          have : (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (2 + j.1)) = fun _ : Fin 1 => e1 := by
            funext j; fin_cases j; simp [extVec]
          rw [this, hg1]
      change An.m 3 _ = mkV 0 0 2
      rw [harg]
      rw [eq_iff]
      simp [An, mkAlg, mOps, m3_apply_zero, m3_apply_one, m3_apply_two,
        mkV_apply_zero, mkV_apply_one, mkV_apply_two, he1_1]
    have hs111 :
        signZ (∑ vIdx : Fin [1, 1, 1].length, ∑ uIdx : Fin [1, 1, 1].length,
          if uIdx.1 < vIdx.1 then
            ((([1, 1, 1].get vIdx : ℕ) : ℤ) - 1) *
              ((([1, 1, 1].get uIdx : ℕ) : ℤ) +
                ∑ j : Fin ([1, 1, 1].get uIdx), extDeg (fun _ : Fin 3 => (1 : ℤ)) (([1, 1, 1].take uIdx.1).sum + j.1))
          else 0) = 1 := by
      have hz :
          (∑ vIdx : Fin [1, 1, 1].length, ∑ uIdx : Fin [1, 1, 1].length,
            if uIdx.1 < vIdx.1 then
              ((([1, 1, 1].get vIdx : ℕ) : ℤ) - 1) *
                ((([1, 1, 1].get uIdx : ℕ) : ℤ) +
                  ∑ j : Fin ([1, 1, 1].get uIdx), extDeg (fun _ : Fin 3 => (1 : ℤ)) (([1, 1, 1].take uIdx.1).sum + j.1))
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro vIdx _
        apply Finset.sum_eq_zero
        intro uIdx _
        fin_cases vIdx <;> simp
      rw [hz]
      norm_num [signZ]
    have ht12 :
        An.m [1, 2].length (fun p : Fin [1, 2].length =>
          g.f ([1, 2].get p) (fun j : Fin ([1, 2].get p) =>
            extVec (fun _ : Fin 3 => e1) (([1, 2].take p.1).sum + j.1))) = 0 := by
      change m2 _ = 0
      apply m2_eq_zero_of_zero_coords
      · have h0 :
            g.f ([1, 2].get (0 : Fin 2)) (fun j : Fin ([1, 2].get (0 : Fin 2)) =>
              extVec (fun _ : Fin 3 => e1) (([1, 2].take (0 : Fin 2).1).sum + j.1)) = e1 := by
          change g.f 1 (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (0 + j.1)) = e1
          have : (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (0 + j.1)) = fun _ => e1 := by
            funext j; fin_cases j; simp [extVec]
          rw [this, hg1]
        change (g.f ([1, 2].get (0 : Fin 2)) _) 0 = 0
        rw [h0]
        exact he1_0
      · have h1 :
            g.f ([1, 2].get (1 : Fin 2)) (fun j : Fin ([1, 2].get (1 : Fin 2)) =>
              extVec (fun _ : Fin 3 => e1) (([1, 2].take (1 : Fin 2).1).sum + j.1)) = g.f 2 (fun _ : Fin 2 => e1) := by
          change g.f 2 (fun j : Fin 2 => extVec (fun _ : Fin 3 => e1) (1 + j.1)) = g.f 2 (fun _ => e1)
          congr 1
          funext j; fin_cases j <;> simp [extVec]
        change (g.f ([1, 2].get (1 : Fin 2)) _) 0 = 0
        rw [h1]
        exact hg2_0
    have ht21 :
        An.m [2, 1].length (fun p : Fin [2, 1].length =>
          g.f ([2, 1].get p) (fun j : Fin ([2, 1].get p) =>
            extVec (fun _ : Fin 3 => e1) (([2, 1].take p.1).sum + j.1))) = 0 := by
      change m2 _ = 0
      apply m2_eq_zero_of_zero_coords
      · have h0 :
            g.f ([2, 1].get (0 : Fin 2)) (fun j : Fin ([2, 1].get (0 : Fin 2)) =>
              extVec (fun _ : Fin 3 => e1) (([2, 1].take (0 : Fin 2).1).sum + j.1)) = g.f 2 (fun _ : Fin 2 => e1) := by
          change g.f 2 (fun j : Fin 2 => extVec (fun _ : Fin 3 => e1) (0 + j.1)) = g.f 2 (fun _ => e1)
          congr 1
          funext j; fin_cases j <;> simp [extVec]
        change (g.f ([2, 1].get (0 : Fin 2)) _) 0 = 0
        rw [h0]
        exact hg2_0
      · have h1 :
            g.f ([2, 1].get (1 : Fin 2)) (fun j : Fin ([2, 1].get (1 : Fin 2)) =>
              extVec (fun _ : Fin 3 => e1) (([2, 1].take (1 : Fin 2).1).sum + j.1)) = e1 := by
          change g.f 1 (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (2 + j.1)) = e1
          have : (fun j : Fin 1 => extVec (fun _ : Fin 3 => e1) (2 + j.1)) = fun _ => e1 := by
            funext j; fin_cases j; simp [extVec]
          rw [this, hg1]
        change (g.f ([2, 1].get (1 : Fin 2)) _) 0 = 0
        rw [h1]
        exact he1_0
    have ht3 :
        An.m [3].length (fun p : Fin [3].length =>
          g.f ([3].get p) (fun j : Fin ([3].get p) =>
            extVec (fun _ : Fin 3 => e1) (([3].take p.1).sum + j.1))) = 0 := by
      change An.m 1 _ = 0
      rfl
    rw [ht111, hs111, ht12, ht21, ht3]
    simp
  have heq : e2 = mkV 0 0 2 := by
    calc e2 = _ := hlhs.symm
      _ = _ := hcompat
      _ = mkV 0 0 2 := hrhs
  have h2 := congrArg (fun z : V => z 2) heq
  rw [he2_2, mkV_apply_two] at h2
  norm_num at h2

end OMA.P_mo_255083

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255083.main) := by
  intro hmain
  have hres :=
    hmain ℚ OMA.P_mo_255083.A OMA.P_mo_255083.Am OMA.P_mo_255083.An 2
      (le_refl 2)
      rfl
      rfl
      ⟨OMA.P_mo_255083.iso, OMA.P_mo_255083.iso_isIso⟩
      (by
        intro r hr2 hrle
        have hr : r = 2 := by omega
        subst hr
        rfl)
  rcases hres with ⟨g, _, hg1, _⟩
  exact OMA.P_mo_255083.no_id_morphism g hg1
