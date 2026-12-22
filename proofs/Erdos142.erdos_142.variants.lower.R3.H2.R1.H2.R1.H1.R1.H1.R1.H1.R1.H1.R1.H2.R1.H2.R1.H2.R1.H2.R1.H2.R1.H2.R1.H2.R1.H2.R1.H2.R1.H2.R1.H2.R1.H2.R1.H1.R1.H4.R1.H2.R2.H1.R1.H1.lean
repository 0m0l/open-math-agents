import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H1
-- Credit: @longvvy

/-!
Reduces the quasi-polynomial U^4 inverse theorem on general cyclic groups `ZMod n`
to the prime-modulus case `ZMod q` via periodic lifting onto a block `[0, M * n)`
inside a Bertrand prime `q ∈ (10 M n, 20 M n]`, Euclidean quotient-remainder cube
counting, block pigeonhole averaging, and weighted-degree-preserving polynomial shifts.
-/

namespace Erdos142PrimeToGeneral

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

/- ### Part 1: Weighted-degree-preserving shift of the `Unit` variable -/

private lemma restrictSupport_mono {σ : Type*} {S₁ S₂ : Set (σ →₀ ℕ)}
    (h : S₁ ⊆ S₂) {P : MvPolynomial σ ℝ} (hP : P ∈ restrictSupport ℝ S₁) :
    P ∈ restrictSupport ℝ S₂ := by
  rw [mem_restrictSupport_iff] at hP ⊢
  exact hP.trans h

private lemma hasWeightLe_C {σ : Type*} (W : σ → ℕ) (k : ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k} := by
  rw [mem_restrictSupport_iff]
  intro m hm
  have hm' : MvPolynomial.coeff m (MvPolynomial.C c) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hm0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hm'
    exact hm' rfl
  subst hm0
  simp

private lemma hasWeightLe_X {σ : Type*} (W : σ → ℕ) (v : σ) :
    MvPolynomial.X v ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ W v} := by
  rw [mem_restrictSupport_iff]
  intro m hm
  have hm' : MvPolynomial.coeff m (MvPolynomial.X (R := ℝ) v) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hmv : m = Finsupp.single v 1 := by
    by_contra hne
    rw [MvPolynomial.coeff_X, if_neg (Ne.symm hne)] at hm'
    exact hm' rfl
  subst hmv
  simp [Finsupp.weight_apply]

private lemma hasWeightLe_add {σ : Type*} (W : σ → ℕ) (k : ℕ)
    {P Q : MvPolynomial σ ℝ}
    (hP : P ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k})
    (hQ : Q ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k}) :
    P + Q ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k} :=
  Submodule.add_mem _ hP hQ

private lemma hasWeightLe_mul {σ : Type*} (W : σ → ℕ) {k₁ k₂ : ℕ}
    {P Q : MvPolynomial σ ℝ}
    (hP : P ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k₁})
    (hQ : Q ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k₂}) :
    P * Q ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k₁ + k₂} := by
  rw [mem_restrictSupport_iff] at hP hQ ⊢
  intro m hm
  have hsub := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at hsub
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hsub
  have h1 : Finsupp.weight W m₁ ≤ k₁ := hP hm₁
  have h2 : Finsupp.weight W m₂ ≤ k₂ := hQ hm₂
  change Finsupp.weight W (m₁ + m₂) ≤ k₁ + k₂
  rw [map_add]
  omega

private lemma hasWeightLe_pow {σ : Type*} (W : σ → ℕ) {k : ℕ}
    {P : MvPolynomial σ ℝ}
    (hP : P ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k}) (a : ℕ) :
    P ^ a ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ a * k} := by
  induction a with
  | zero =>
    simpa using hasWeightLe_C W 0 (1 : ℝ)
  | succ a ih =>
    rw [pow_succ]
    have hmul := hasWeightLe_mul W ih hP
    refine restrictSupport_mono ?_ hmul
    intro m hm
    change Finsupp.weight W m ≤ a * k + k at hm
    change Finsupp.weight W m ≤ (a + 1) * k
    linarith

private lemma hasWeightLe_prod {σ ι : Type*} (W : σ → ℕ) (s : Finset ι)
    (k : ι → ℕ) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ x ∈ s, f x ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ k x}) :
    ∏ x ∈ s, f x ∈ restrictSupport ℝ {m : σ →₀ ℕ | Finsupp.weight W m ≤ ∑ x ∈ s, k x} := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasWeightLe_C W 0 (1 : ℝ)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact hasWeightLe_mul W h1 h2

private lemma mvPoly_shift_weight {d : ℕ} (w : Fin d → ℕ) (i : Fin d)
    (C_val : ℝ) (P : MvPolynomial (Unit ⊕ Fin i) ℝ)
    (hP : P ∈ restrictSupport ℝ
      {m | Finsupp.weight (Sum.elim (1 : Unit → ℕ) (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) :
    let φ : Unit ⊕ Fin i → MvPolynomial (Unit ⊕ Fin i) ℝ :=
      Sum.elim (fun _ => MvPolynomial.X (Sum.inl ()) + MvPolynomial.C C_val)
               (fun j => MvPolynomial.X (Sum.inr j))
    let P' := MvPolynomial.bind₁ φ P
    P' ∈ restrictSupport ℝ
      {m | Finsupp.weight (Sum.elim (1 : Unit → ℕ) (fun j => w (j.castLE i.isLt.le))) m ≤ w i} ∧
    ∀ (r : ℝ) (z : Fin i → ℝ),
      aeval (Sum.elim (fun _ => r) z) P' = aeval (Sum.elim (fun _ => r + C_val) z) P := by
  intro φ P'
  let W : Unit ⊕ Fin i → ℕ := Sum.elim (1 : Unit → ℕ) (fun j => w (j.castLE i.isLt.le))
  constructor
  · have hφ : ∀ v : Unit ⊕ Fin i, φ v ∈ restrictSupport ℝ {m | Finsupp.weight W m ≤ W v} := by
      rintro (⟨⟩ | j)
      · change MvPolynomial.X (Sum.inl ()) + MvPolynomial.C C_val ∈ _
        exact hasWeightLe_add W (W (Sum.inl ())) (hasWeightLe_X W (Sum.inl ())) (hasWeightLe_C W _ C_val)
      · exact hasWeightLe_X W (Sum.inr j)
    change MvPolynomial.bind₁ φ P ∈ restrictSupport ℝ {m | Finsupp.weight W m ≤ w i}
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ ?_
    intro m hm
    have hmw : Finsupp.weight W m ≤ w i := by
      rw [mem_restrictSupport_iff] at hP
      exact hP hm
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
    simp_rw [map_pow, MvPolynomial.bind₁_X_right]
    have hprod : (∏ v ∈ m.support, (φ v) ^ (m v)) ∈
        restrictSupport ℝ {m' | Finsupp.weight W m' ≤ ∑ v ∈ m.support, m v * W v} := by
      refine hasWeightLe_prod W m.support (fun v => m v * W v) (fun v => (φ v) ^ (m v)) ?_
      intro v _
      exact hasWeightLe_pow W (hφ v) (m v)
    have hprod' : (∏ v ∈ m.support, (φ v) ^ (m v)) ∈
        restrictSupport ℝ {m' | Finsupp.weight W m' ≤ w i} := by
      refine restrictSupport_mono ?_ hprod
      intro m' hm'
      change Finsupp.weight W m' ≤ ∑ v ∈ m.support, m v * W v at hm'
      change Finsupp.weight W m' ≤ w i
      have hwt : ∑ v ∈ m.support, m v * W v = Finsupp.weight W m := by
        simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      omega
    have hmul := hasWeightLe_mul W (hasWeightLe_C W 0 (P.coeff m)) hprod'
    simpa only [zero_add] using hmul
  · intro r z
    dsimp only [P']
    rw [MvPolynomial.aeval_bind₁]
    have harg : (fun v : Unit ⊕ Fin i => (aeval (Sum.elim (fun _ => r) z)) (φ v)) =
        Sum.elim (fun _ => r + C_val) z := by
      funext v
      cases v with
      | inl u => cases u; simp [φ]
      | inr j => simp [φ]
    rw [harg]

/- ### Part 2: Cube functional and periodic lift -/

private def cubeTerm (N : ℕ) (f : ZMod N → ℂ) (x : ZMod N) (h : Fin 4 → ZMod N) : ℂ :=
  ∏ v : Fin 4 → Bool,
    let z := f (x + ∑ i, if v i then h i else 0)
    if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z

private lemma norm_cubeTerm_le_one {N : ℕ} {f : ZMod N → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    (x : ZMod N) (h : Fin 4 → ZMod N) : ‖cubeTerm N f x h‖ ≤ 1 := by
  unfold cubeTerm
  rw [norm_prod]
  refine Finset.prod_le_one (fun v _ => norm_nonneg _) ?_
  intro v _
  split_ifs
  · exact hf _
  · rw [norm_star]; exact hf _

private lemma cubeTerm_eq_zero_of_exists {N : ℕ} {f : ZMod N → ℂ} {x : ZMod N}
    {h : Fin 4 → ZMod N} (v₀ : Fin 4 → Bool)
    (hv : f (x + ∑ i, if v₀ i then h i else 0) = 0) :
    cubeTerm N f x h = 0 := by
  unfold cubeTerm
  refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
  dsimp only
  rw [hv]
  split_ifs <;> simp

private lemma zmod_intCast_injOn {q : ℕ} [NeZero q] {a b : ℤ}
    (h1 : -(q : ℤ) < a - b) (h2 : a - b < (q : ℤ))
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hdvd : (q : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr heq
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  subst hk0
  omega

private lemma zmod_val_intCast_of_bounds {q : ℕ} [NeZero q] {a : ℤ}
    (h0 : 0 ≤ a) (hq : a < (q : ℤ)) : ((a : ZMod q).val : ℤ) = a := by
  lift a to ℕ using h0
  have hlt : a < q := Int.ofNat_lt.mp hq
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]

private lemma sum_cubeTerm_lift {n M q : ℕ} [NeZero n] [NeZero q]
    (hq : 10 * (M * n) < q) (f : ZMod n → ℂ) :
    let MN : ℤ := (M * n : ℕ)
    let ftilde : ZMod q → ℂ := fun u => if u.val < M * n then f (u.val : ZMod n) else 0
    let Box : Finset (ℤ × (Fin 4 → ℤ)) :=
      Finset.Ico 0 MN ×ˢ Fintype.piFinset (fun _ : Fin 4 => Finset.Ioo (-MN) MN)
    let GoodBox : Finset (ℤ × (Fin 4 → ℤ)) :=
      Box.filter (fun p => ∀ v : Fin 4 → Bool,
        0 ≤ p.1 + (∑ i, if v i then p.2 i else 0) ∧
        p.1 + (∑ i, if v i then p.2 i else 0) < MN)
    (∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h) =
      ∑ p ∈ GoodBox, cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n)) := by
  intro MN ftilde Box GoodBox
  have hqMN : 10 * MN < (q : ℤ) := by
    dsimp only [MN]
    exact_mod_cast hq
  let φ : ℤ × (Fin 4 → ℤ) → ZMod q × (Fin 4 → ZMod q) :=
    fun p => ((p.1 : ZMod q), fun i => (p.2 i : ZMod q))
  have hφ_inj : Set.InjOn φ GoodBox := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hb₁ := (Finset.mem_filter.mp hp₁).1
    have hb₂ := (Finset.mem_filter.mp hp₂).1
    rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset] at hb₁ hb₂
    have heq1 : (p₁.1 : ZMod q) = (p₂.1 : ZMod q) := congrArg Prod.fst heq
    have heq2 : ∀ i, (p₁.2 i : ZMod q) = (p₂.2 i : ZMod q) := fun i => congrFun (congrArg Prod.snd heq) i
    ext
    · exact zmod_intCast_injOn (by omega) (by omega) heq1
    · rename_i i
      have hi1 := Finset.mem_Ioo.mp (hb₁.2 i)
      have hi2 := Finset.mem_Ioo.mp (hb₂.2 i)
      exact zmod_intCast_injOn (by omega) (by omega) (heq2 i)
  have hφ_val : ∀ p ∈ GoodBox,
      cubeTerm q ftilde (φ p).1 (φ p).2 = cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n)) := by
    intro p hp
    have hcond := (Finset.mem_filter.mp hp).2
    unfold cubeTerm
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv := hcond v
    let S : ℤ := p.1 + ∑ i, if v i then p.2 i else 0
    have hScast : ((S : ZMod q)) = (φ p).1 + ∑ i, if v i then (φ p).2 i else 0 := by
      simp only [S, φ, Int.cast_add, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hSval : ((S : ZMod q).val : ℤ) = S :=
      zmod_val_intCast_of_bounds hv.1 (by omega)
    have hSlt : (S : ZMod q).val < M * n := by omega
    have hft : ftilde ((φ p).1 + ∑ i, if v i then (φ p).2 i else 0) =
        f ((p.1 : ZMod n) + ∑ i, if v i then (p.2 i : ZMod n) else 0) := by
      rw [← hScast]
      dsimp only [ftilde]
      rw [if_pos hSlt]
      congr 1
      have hcastn : (((S : ZMod q).val : ℕ) : ZMod n) = (S : ZMod n) := by
        have h1 : (((S : ZMod q).val : ℤ) : ZMod n) = (S : ZMod n) := congrArg Int.cast hSval
        simpa using h1
      rw [hcastn]
      simp only [S, Int.cast_add, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    dsimp only
    rw [hft]
  have hout : ∀ z : ZMod q × (Fin 4 → ZMod q), z ∉ GoodBox.image φ →
      cubeTerm q ftilde z.1 z.2 = 0 := by
    intro z hz
    by_contra hne
    have hall : ∀ v : Fin 4 → Bool, (z.1 + ∑ i, if v i then z.2 i else 0).val < M * n := by
      intro v
      by_contra hge
      have hf0 : ftilde (z.1 + ∑ i, if v i then z.2 i else 0) = 0 := by
        dsimp only [ftilde]; rw [if_neg hge]
      exact hne (cubeTerm_eq_zero_of_exists v hf0)
    have hx_lt : z.1.val < M * n := by
      have h0 := hall (fun _ => false)
      simpa using h0
    let X : ℤ := (z.1.val : ℤ)
    let H : Fin 4 → ℤ := fun i =>
      if (z.2 i).val < M * n then ((z.2 i).val : ℤ) else ((z.2 i).val : ℤ) - (q : ℤ)
    have hH_cast : ∀ i, (H i : ZMod q) = z.2 i := by
      intro i
      dsimp only [H]
      split_ifs <;> simp
    have hX_cast : (X : ZMod q) = z.1 := by
      simp [X]
    have hH_bounds : ∀ i, -MN < H i ∧ H i < MN := by
      intro i
      have h1 := hall (fun j => decide (j = i))
      have hsum_single : (∑ j : Fin 4, if decide (j = i) then z.2 j else 0) = z.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum_single] at h1
      have hval_add : (z.1 + z.2 i).val = (z.1.val + (z.2 i).val) % q := ZMod.val_add z.1 (z.2 i)
      have hz1q : z.1.val < q := ZMod.val_lt z.1
      have hz2q : (z.2 i).val < q := ZMod.val_lt (z.2 i)
      dsimp only [H]
      by_cases hlt : z.1.val + (z.2 i).val < q
      · rw [Nat.mod_eq_of_lt hlt] at hval_add
        have hi_lt : (z.2 i).val < M * n := by omega
        rw [if_pos hi_lt]
        omega
      · have hmod : (z.1.val + (z.2 i).val) % q = z.1.val + (z.2 i).val - q := by
          have hlt2 : z.1.val + (z.2 i).val < 2 * q := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval_add
        have hi_ge : ¬ (z.2 i).val < M * n := by omega
        rw [if_neg hi_ge]
        omega
    have hgood : (X, H) ∈ GoodBox := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
        exact ⟨⟨by omega, by omega⟩, fun i => Finset.mem_Ioo.mpr (hH_bounds i)⟩
      · intro v
        let S : ℤ := X + ∑ i, if v i then H i else 0
        have hScast : (S : ZMod q) = z.1 + ∑ i, if v i then z.2 i else 0 := by
          simp only [S, Int.cast_add, Int.cast_sum, hX_cast]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · exact hH_cast i
          · simp
        let r : ℤ := ((z.1 + ∑ i, if v i then z.2 i else 0).val : ℤ)
        have hr_lt : r < MN := by
          have := hall v
          omega
        have hr_nn : 0 ≤ r := Nat.cast_nonneg _
        have hS_lo : -4 * MN < S := by
          have hsum_lo : -4 * MN < ∑ i : Fin 4, if v i then H i else 0 := by
            have h0 := (hH_bounds 0).1
            have h1 := (hH_bounds 1).1
            have h2 := (hH_bounds 2).1
            have h3 := (hH_bounds 3).1
            rw [Fin.sum_univ_four]
            split_ifs <;> omega
          dsimp only [S]
          omega
        have hS_hi : S < 5 * MN := by
          have hsum_hi : (∑ i : Fin 4, if v i then H i else 0) < 4 * MN := by
            have h0 := (hH_bounds 0).2
            have h1 := (hH_bounds 1).2
            have h2 := (hH_bounds 2).2
            have h3 := (hH_bounds 3).2
            rw [Fin.sum_univ_four]
            split_ifs <;> omega
          dsimp only [S]
          omega
        have hSr_eq : S = r := by
          refine zmod_intCast_injOn (q := q) (by omega) (by omega) ?_
          rw [hScast]
          simp [r]
        dsimp only
        change 0 ≤ S ∧ S < MN
        omega
    have hmem : z ∈ GoodBox.image φ := by
      refine Finset.mem_image.mpr ⟨(X, H), hgood, ?_⟩
      ext
      · exact hX_cast
      · rename_i i; exact hH_cast i
    exact hz hmem
  calc (∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h)
      = ∑ x : ZMod q, ∑ h : Fin 4 → ZMod q, cubeTerm q ftilde x h := Finset.sum_comm
    _ = ∑ z : ZMod q × (Fin 4 → ZMod q), cubeTerm q ftilde z.1 z.2 :=
        (Fintype.sum_prod_type (fun z : ZMod q × (Fin 4 → ZMod q) => cubeTerm q ftilde z.1 z.2)).symm
    _ = ∑ z ∈ GoodBox.image φ, cubeTerm q ftilde z.1 z.2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro z _ hz
        exact hout z hz
    _ = ∑ p ∈ GoodBox, cubeTerm q ftilde (φ p).1 (φ p).2 := by
        rw [Finset.sum_image hφ_inj]
    _ = ∑ p ∈ GoodBox, cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n)) := by
        refine Finset.sum_congr rfl hφ_val

/- ### Part 3: Quotient-remainder decomposition and cube counting estimate -/

private noncomputable def innerQFinset (M : ℕ) : Finset (ℤ × (Fin 4 → ℤ)) :=
  (Finset.Icc (0 : ℤ) ((M : ℤ) - 6) ×ˢ
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
    (fun p => ∀ v : Fin 4 → Bool,
      0 ≤ p.1 + (∑ i, if v i then p.2 i else 0) ∧
      p.1 + (∑ i, if v i then p.2 i else 0) ≤ (M : ℤ) - 6)

private noncomputable def outerQFinset (M : ℕ) : Finset (ℤ × (Fin 4 → ℤ)) :=
  (Finset.Icc (-5 : ℤ) ((M : ℤ) - 1) ×ˢ
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(M : ℤ) - 4) ((M : ℤ) + 4))).filter
    (fun p => ∀ v : Fin 4 → Bool,
      -5 ≤ p.1 + (∑ i, if v i then p.2 i else 0) ∧
      p.1 + (∑ i, if v i then p.2 i else 0) ≤ (M : ℤ) - 1)

private lemma innerQ_subset_outerQ (M : ℕ) : innerQFinset M ⊆ outerQFinset M := by
  intro p hp
  unfold innerQFinset at hp
  unfold outerQFinset
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨hb, hcond⟩ := hp
  rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset] at hb ⊢
  refine ⟨⟨by omega, fun i => ?_⟩, fun v => ?_⟩
  · have hi := Finset.mem_Icc.mp (hb.2 i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hv := hcond v
    omega

private lemma card_innerQ_ge {M : ℕ} (hM : 100 ≤ M) :
    ((M : ℝ) / 6) ^ 5 ≤ ((innerQFinset M).card : ℝ) := by
  let B : ℕ := (M - 6) / 5
  let Small : Finset (ℤ × (Fin 4 → ℤ)) :=
    Finset.Icc (0 : ℤ) (B : ℤ) ×ˢ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (0 : ℤ) (B : ℤ))
  have hSmall_sub : Small ⊆ innerQFinset M := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset] at hp
    unfold innerQFinset
    rw [Finset.mem_filter]
    have h5B : 5 * B ≤ M - 6 := Nat.mul_div_le (M - 6) 5
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      refine ⟨⟨hp.1.1, by omega⟩, fun i => ?_⟩
      have hi := Finset.mem_Icc.mp (hp.2 i)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v
      have h0 := Finset.mem_Icc.mp (hp.2 0)
      have h1 := Finset.mem_Icc.mp (hp.2 1)
      have h2 := Finset.mem_Icc.mp (hp.2 2)
      have h3 := Finset.mem_Icc.mp (hp.2 3)
      rw [Fin.sum_univ_four]
      split_ifs <;> omega
  have hSmall_card : Small.card = (B + 1) ^ 5 := by
    simp only [Small, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htoNat : ((B : ℤ) + 1).toNat = B + 1 := by omega
    rw [htoNat]
    ring
  have hle : (B + 1) ^ 5 ≤ (innerQFinset M).card := hSmall_card ▸ Finset.card_le_card hSmall_sub
  have hB_ge : (M : ℝ) / 6 ≤ ((B + 1 : ℕ) : ℝ) := by
    have hnat : M ≤ 6 * (B + 1) := by omega
    have hreal : (M : ℝ) ≤ 6 * ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc ((M : ℝ) / 6) ^ 5
      ≤ ((B + 1 : ℕ) : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hB_ge 5
    _ = (((B + 1) ^ 5 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((innerQFinset M).card : ℝ) := by exact_mod_cast hle

private lemma card_outerQ_sdiff_innerQ_le {M : ℕ} (hM : 100 ≤ M) :
    (outerQFinset M \ innerQFinset M).card ≤ 160 * (2 * M + 9) ^ 4 := by
  let Bdry : Finset ℤ := Finset.Icc (-5 : ℤ) (-1 : ℤ) ∪ Finset.Icc ((M : ℤ) - 5) ((M : ℤ) - 1)
  let Hdom : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(M : ℤ) - 4) ((M : ℤ) + 4))
  let Dom := ((Finset.univ : Finset (Fin 4 → Bool)) ×ˢ Bdry) ×ˢ Hdom
  let recover : ((Fin 4 → Bool) × ℤ) × (Fin 4 → ℤ) → ℤ × (Fin 4 → ℤ) :=
    fun x => (x.1.2 - ∑ i, if x.1.1 i then x.2 i else 0, x.2)
  have hsub : outerQFinset M \ innerQFinset M ⊆ Dom.image recover := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hout, hnin⟩ := hp
    unfold outerQFinset at hout
    rw [Finset.mem_filter] at hout
    have hp_H : p.2 ∈ Hdom := (Finset.mem_product.mp hout.1).2
    have hfail : ∃ v : Fin 4 → Bool,
        ¬ (0 ≤ p.1 + (∑ i, if v i then p.2 i else 0) ∧
           p.1 + (∑ i, if v i then p.2 i else 0) ≤ (M : ℤ) - 6) := by
      by_contra hall
      push Not at hall
      apply hnin
      unfold innerQFinset
      rw [Finset.mem_filter]
      refine ⟨?_, hall⟩
      rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      have h0 := hall (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero] at h0
      refine ⟨h0, fun i => ?_⟩
      have hi := hall (fun j => decide (j = i))
      have hsum_single : (∑ j : Fin 4, if decide (j = i) then p.2 j else 0) = p.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum_single] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨v, hv⟩ := hfail
    have hvo := hout.2 v
    let t : ℤ := p.1 + ∑ i, if v i then p.2 i else 0
    have ht : t ∈ Bdry := by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hlt : t < 0
      · left; omega
      · right; omega
    refine Finset.mem_image.mpr ⟨((v, t), p.2), ?_, ?_⟩
    · dsimp only [Dom]
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ v, ht⟩, hp_H⟩
    · exact Prod.ext (by dsimp only [recover, t]; ring) rfl
  have hBdry_card : Bdry.card ≤ 10 := by
    have h1 : (Finset.Icc (-5 : ℤ) (-1 : ℤ)).card = 5 := by
      rw [Int.card_Icc]
      omega
    have h2 : (Finset.Icc ((M : ℤ) - 5) ((M : ℤ) - 1)).card = 5 := by
      rw [Int.card_Icc]
      omega
    calc Bdry.card
        ≤ (Finset.Icc (-5 : ℤ) (-1 : ℤ)).card + (Finset.Icc ((M : ℤ) - 5) ((M : ℤ) - 1)).card :=
          Finset.card_union_le _ _
      _ = 10 := by rw [h1, h2]
  have hHdom_card : Hdom.card = (2 * M + 9) ^ 4 := by
    simp only [Hdom, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hto : ((M : ℤ) + 4 + 1 - (-(M : ℤ) - 4)).toNat = 2 * M + 9 := by omega
    rw [hto]
  have hDom_card : Dom.card ≤ 160 * (2 * M + 9) ^ 4 := by
    simp only [Dom, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, hHdom_card]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h16]
    calc 16 * Bdry.card * (2 * M + 9) ^ 4
        ≤ 16 * 10 * (2 * M + 9) ^ 4 := by gcongr
      _ = 160 * (2 * M + 9) ^ 4 := by ring
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hDom_card)

private lemma expect_cubeTerm_eq {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    (𝔼 h : Fin 4 → ZMod N, 𝔼 x : ZMod N, cubeTerm N g x h) =
    ((N : ℂ) ^ 5)⁻¹ * (∑ h : Fin 4 → ZMod N, ∑ x : ZMod N, cubeTerm N g x h) := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, div_eq_inv_mul]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  ring

private lemma cube_sum_approx {n M q : ℕ} [NeZero n] [NeZero q]
    (hM : 100 ≤ M) (hq_lo : 10 * (M * n) < q) (hq_hi : q ≤ 20 * (M * n))
    (f : ZMod n → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1) :
    let ftilde : ZMod q → ℂ := fun u => if u.val < M * n then f (u.val : ZMod n) else 0
    ∃ c : ℝ, (1 : ℝ) / (120 : ℝ) ^ 5 ≤ c ∧
      ‖(𝔼 h : Fin 4 → ZMod q, 𝔼 x : ZMod q, cubeTerm q ftilde x h) -
        (c : ℂ) * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h)‖ ≤ 1 / (M : ℝ) := by
  intro ftilde
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let MN : ℤ := (M * n : ℕ)
  let Box : Finset (ℤ × (Fin 4 → ℤ)) :=
    Finset.Ico 0 MN ×ˢ Fintype.piFinset (fun _ : Fin 4 => Finset.Ioo (-MN) MN)
  let GoodBox : Finset (ℤ × (Fin 4 → ℤ)) :=
    Box.filter (fun p => ∀ v : Fin 4 → Bool,
      0 ≤ p.1 + (∑ i, if v i then p.2 i else 0) ∧
      p.1 + (∑ i, if v i then p.2 i else 0) < MN)
  let InnerQ := innerQFinset M
  let OuterQ := outerQFinset M
  let Rem : Finset (ℤ × (Fin 4 → ℤ)) :=
    Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (0 : ℤ) (n : ℤ))
  let combine : (ℤ × (Fin 4 → ℤ)) × (ℤ × (Fin 4 → ℤ)) → ℤ × (Fin 4 → ℤ) :=
    fun qp => ((n : ℤ) * qp.1.1 + qp.2.1, fun i => (n : ℤ) * qp.1.2 i + qp.2.2 i)
  have hInner_sub_Outer : InnerQ ⊆ OuterQ := innerQ_subset_outerQ M
  have hcomb_inj : Set.InjOn combine (OuterQ ×ˢ Rem : Finset _) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_product] at ha hb
    have har := ha.2
    have hbr := hb.2
    rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset] at har hbr
    have h1 : (n : ℤ) * a.1.1 + a.2.1 = (n : ℤ) * b.1.1 + b.2.1 := congrArg Prod.fst heq
    have h2 : ∀ i, (n : ℤ) * a.1.2 i + a.2.2 i = (n : ℤ) * b.1.2 i + b.2.2 i :=
      fun i => congrFun (congrArg Prod.snd heq) i
    have hed : ∀ q₁ r₁ q₂ r₂ : ℤ, 0 ≤ r₁ → r₁ < (n : ℤ) → 0 ≤ r₂ → r₂ < (n : ℤ) →
        (n : ℤ) * q₁ + r₁ = (n : ℤ) * q₂ + r₂ → q₁ = q₂ ∧ r₁ = r₂ := by
      intro q₁ r₁ q₂ r₂ hr10 hr1n hr20 hr2n h
      have hq : q₁ = q₂ := by nlinarith
      exact ⟨hq, by nlinarith⟩
    have hp1 := hed a.1.1 a.2.1 b.1.1 b.2.1 har.1.1 har.1.2 hbr.1.1 hbr.1.2 h1
    have hp2 : ∀ i, a.1.2 i = b.1.2 i ∧ a.2.2 i = b.2.2 i := fun i => by
      have hi1 := Finset.mem_Ico.mp (har.2 i)
      have hi2 := Finset.mem_Ico.mp (hbr.2 i)
      exact hed _ _ _ _ hi1.1 hi1.2 hi2.1 hi2.2 (h2 i)
    ext
    · exact hp1.1
    · rename_i i; exact (hp2 i).1
    · exact hp1.2
    · rename_i i; exact (hp2 i).2
  have hInner_img_sub : (InnerQ ×ˢ Rem).image combine ⊆ GoodBox := by
    intro p hp
    obtain ⟨⟨q0, r0⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product] at hmem
    dsimp only at hmem
    have hq0 := Finset.mem_filter.mp hmem.1
    have hr0 := hmem.2
    rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset] at hq0
    rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset] at hr0
    have hMN_eq : MN = (M : ℤ) * (n : ℤ) := by simp [MN]
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
      refine ⟨⟨by nlinarith, by nlinarith⟩, fun i => ?_⟩
      have hqi := hq0.2 (fun j => decide (j = i))
      have hq00 := hq0.2 (fun _ => false)
      have hsum_single : (∑ j : Fin 4, if decide (j = i) then q0.2 j else 0) = q0.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum_single] at hqi
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero] at hq00
      have hri := Finset.mem_Ico.mp (hr0.2 i)
      exact Finset.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩
    · intro v
      have hqv := hq0.2 v
      have hsum_r_lo : 0 ≤ r0.1 + (∑ i : Fin 4, if v i then r0.2 i else 0) := by
        have h0 := (Finset.mem_Ico.mp (hr0.2 0)).1
        have h1 := (Finset.mem_Ico.mp (hr0.2 1)).1
        have h2 := (Finset.mem_Ico.mp (hr0.2 2)).1
        have h3 := (Finset.mem_Ico.mp (hr0.2 3)).1
        rw [Fin.sum_univ_four]
        split_ifs <;> omega
      have hsum_r_hi : r0.1 + (∑ i : Fin 4, if v i then r0.2 i else 0) < 5 * (n : ℤ) := by
        have h0 := (Finset.mem_Ico.mp (hr0.2 0)).2
        have h1 := (Finset.mem_Ico.mp (hr0.2 1)).2
        have h2 := (Finset.mem_Ico.mp (hr0.2 2)).2
        have h3 := (Finset.mem_Ico.mp (hr0.2 3)).2
        rw [Fin.sum_univ_four]
        split_ifs <;> omega
      have hlin : (n : ℤ) * q0.1 + r0.1 + (∑ i : Fin 4, if v i then (n : ℤ) * q0.2 i + r0.2 i else 0) =
          (n : ℤ) * (q0.1 + ∑ i : Fin 4, if v i then q0.2 i else 0) +
          (r0.1 + ∑ i : Fin 4, if v i then r0.2 i else 0) := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
        split_ifs <;> ring
      rw [hlin]
      exact ⟨by nlinarith, by nlinarith⟩
  have hGood_sub_Outer : GoodBox ⊆ (OuterQ ×ˢ Rem).image combine := by
    intro p hp
    have hcond := (Finset.mem_filter.mp hp).2
    have hMN_eq : MN = (M : ℤ) * (n : ℤ) := by simp [MN]
    let q0 : ℤ × (Fin 4 → ℤ) := (p.1 / (n : ℤ), fun i => p.2 i / (n : ℤ))
    let r0 : ℤ × (Fin 4 → ℤ) := (p.1 % (n : ℤ), fun i => p.2 i % (n : ℤ))
    have hr0_mem : r0 ∈ Rem := by
      rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
      refine ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, fun i => ?_⟩
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hcomb_eq : combine (q0, r0) = p := by
      ext
      · exact Int.mul_ediv_add_emod p.1 (n : ℤ)
      · rename_i i; exact Int.mul_ediv_add_emod (p.2 i) (n : ℤ)
    have hq0_cond : ∀ v : Fin 4 → Bool,
        -5 ≤ q0.1 + (∑ i, if v i then q0.2 i else 0) ∧
        q0.1 + (∑ i, if v i then q0.2 i else 0) ≤ (M : ℤ) - 1 := by
      intro v
      have hv := hcond v
      have hr0' := hr0_mem
      rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset] at hr0'
      have hsum_r_lo : 0 ≤ r0.1 + (∑ i : Fin 4, if v i then r0.2 i else 0) := by
        have h0 := (Finset.mem_Ico.mp (hr0'.2 0)).1
        have h1 := (Finset.mem_Ico.mp (hr0'.2 1)).1
        have h2 := (Finset.mem_Ico.mp (hr0'.2 2)).1
        have h3 := (Finset.mem_Ico.mp (hr0'.2 3)).1
        rw [Fin.sum_univ_four]; split_ifs <;> omega
      have hsum_r_hi : r0.1 + (∑ i : Fin 4, if v i then r0.2 i else 0) < 5 * (n : ℤ) := by
        have h0 := (Finset.mem_Ico.mp (hr0'.2 0)).2
        have h1 := (Finset.mem_Ico.mp (hr0'.2 1)).2
        have h2 := (Finset.mem_Ico.mp (hr0'.2 2)).2
        have h3 := (Finset.mem_Ico.mp (hr0'.2 3)).2
        rw [Fin.sum_univ_four]; split_ifs <;> omega
      have hlin : p.1 + (∑ i : Fin 4, if v i then p.2 i else 0) =
          (n : ℤ) * (q0.1 + ∑ i : Fin 4, if v i then q0.2 i else 0) +
          (r0.1 + ∑ i : Fin 4, if v i then r0.2 i else 0) := by
        have hp1 : p.1 = (n : ℤ) * q0.1 + r0.1 := (Int.mul_ediv_add_emod p.1 (n : ℤ)).symm
        have hp2 : ∀ i, p.2 i = (n : ℤ) * q0.2 i + r0.2 i :=
          fun i => (Int.mul_ediv_add_emod (p.2 i) (n : ℤ)).symm
        rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, hp1, hp2 0, hp2 1, hp2 2, hp2 3]
        split_ifs <;> ring
      exact ⟨by nlinarith, by nlinarith⟩
    have hq0_mem : q0 ∈ OuterQ := by
      dsimp only [OuterQ, outerQFinset]
      rw [Finset.mem_filter]
      refine ⟨?_, hq0_cond⟩
      rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
      have h0 := hq0_cond (fun _ => false)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero] at h0
      refine ⟨h0, fun i => ?_⟩
      have hi := hq0_cond (fun j => decide (j = i))
      have hsum_single : (∑ j : Fin 4, if decide (j = i) then q0.2 j else 0) = q0.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hsum_single] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨(q0, r0), Finset.mem_product.mpr ⟨hq0_mem, hr0_mem⟩, hcomb_eq⟩
  have hRem_sum : (∑ r ∈ Rem, cubeTerm n f (r.1 : ZMod n) (fun i => (r.2 i : ZMod n))) =
      ∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h := by
    let ψ : ℤ × (Fin 4 → ℤ) → ZMod n × (Fin 4 → ZMod n) :=
      fun r => ((r.1 : ZMod n), fun i => (r.2 i : ZMod n))
    have hψ_inj : Set.InjOn ψ Rem := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset] at ha hb
      ext
      · exact zmod_intCast_injOn (by omega) (by omega) (congrArg Prod.fst heq)
      · rename_i i
        have hi1 := Finset.mem_Ico.mp (ha.2 i)
        have hi2 := Finset.mem_Ico.mp (hb.2 i)
        exact zmod_intCast_injOn (by omega) (by omega) (congrFun (congrArg Prod.snd heq) i)
    have hψ_img : Rem.image ψ = Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      refine ⟨((z.1.val : ℤ), fun i => ((z.2 i).val : ℤ)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Ico, Fintype.mem_piFinset]
        exact ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt z.1)⟩,
          fun i => Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt (z.2 i))⟩⟩
      · ext
        · simp [ψ]
        · rename_i i; simp [ψ]
    calc (∑ r ∈ Rem, cubeTerm n f (r.1 : ZMod n) (fun i => (r.2 i : ZMod n)))
        = ∑ z ∈ Rem.image ψ, cubeTerm n f z.1 z.2 :=
            (Finset.sum_image (f := fun z : ZMod n × (Fin 4 → ZMod n) => cubeTerm n f z.1 z.2) hψ_inj).symm
      _ = ∑ z : ZMod n × (Fin 4 → ZMod n), cubeTerm n f z.1 z.2 := by rw [hψ_img]
      _ = ∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hInner_sum :
      (∑ p ∈ (InnerQ ×ˢ Rem).image combine, cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n))) =
      (InnerQ.card : ℂ) * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h) := by
    have hinj' : Set.InjOn combine (InnerQ ×ˢ Rem : Finset _) :=
      hcomb_inj.mono (Finset.coe_subset.mpr (Finset.product_subset_product_left hInner_sub_Outer))
    rw [Finset.sum_image hinj', Finset.sum_product]
    have hterm : ∀ q0 ∈ InnerQ, ∀ r0 ∈ Rem,
        cubeTerm n f ((combine (q0, r0)).1 : ZMod n) (fun i => ((combine (q0, r0)).2 i : ZMod n)) =
        cubeTerm n f (r0.1 : ZMod n) (fun i => (r0.2 i : ZMod n)) := by
      intro q0 _ r0 _
      dsimp only [combine]
      have hc : ∀ a b : ℤ, (((n : ℤ) * a + b : ℤ) : ZMod n) = (b : ZMod n) := by
        intro a b; push_cast; simp
      rw [hc]
      congr 1
      funext i
      exact hc _ _
    calc ∑ q0 ∈ InnerQ, ∑ r0 ∈ Rem,
            cubeTerm n f ((combine (q0, r0)).1 : ZMod n) (fun i => ((combine (q0, r0)).2 i : ZMod n))
        = ∑ q0 ∈ InnerQ, ∑ r0 ∈ Rem,
            cubeTerm n f (r0.1 : ZMod n) (fun i => (r0.2 i : ZMod n)) := by
          refine Finset.sum_congr rfl fun q0 hq0 => Finset.sum_congr rfl fun r0 hr0 => hterm q0 hq0 r0 hr0
      _ = (InnerQ.card : ℂ) * (∑ r0 ∈ Rem, cubeTerm n f (r0.1 : ZMod n) (fun i => (r0.2 i : ZMod n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (InnerQ.card : ℂ) * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h) := by
          rw [hRem_sum]
  have hRem_card : Rem.card = n ^ 5 := by
    simp only [Rem, Finset.card_product, Fintype.card_piFinset, Int.card_Ico, sub_zero,
      Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hInner_card_ge : ((M : ℝ) / 6) ^ 5 ≤ (InnerQ.card : ℝ) := card_innerQ_ge hM
  have hDiff_card_le : (OuterQ \ InnerQ).card ≤ 160 * (2 * M + 9) ^ 4 := card_outerQ_sdiff_innerQ_le hM
  have hSum_diff :
      ‖(∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h) -
        (InnerQ.card : ℂ) * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h)‖ ≤
      ((160 * (2 * M + 9) ^ 4 * n ^ 5 : ℕ) : ℝ) := by
    rw [sum_cubeTerm_lift hq_lo f, ← hInner_sum]
    have hsplit := Finset.sum_sdiff hInner_img_sub
      (f := fun p => cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n)))
    have hsub_eq : (∑ p ∈ GoodBox, cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n))) -
        (∑ p ∈ (InnerQ ×ˢ Rem).image combine, cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n))) =
        ∑ p ∈ GoodBox \ (InnerQ ×ˢ Rem).image combine,
          cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n)) := by
      rw [← hsplit]; ring
    rw [hsub_eq]
    have hcard_diff : (GoodBox \ (InnerQ ×ˢ Rem).image combine).card ≤ 160 * (2 * M + 9) ^ 4 * n ^ 5 := by
      have hsub1 : GoodBox \ (InnerQ ×ˢ Rem).image combine ⊆ ((OuterQ \ InnerQ) ×ˢ Rem).image combine := by
        intro p hp
        rw [Finset.mem_sdiff] at hp
        obtain ⟨⟨q0, r0⟩, hmem, rfl⟩ := Finset.mem_image.mp (hGood_sub_Outer hp.1)
        rw [Finset.mem_product] at hmem
        refine Finset.mem_image.mpr ⟨(q0, r0), ?_, rfl⟩
        rw [Finset.mem_product, Finset.mem_sdiff]
        refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
        intro hin
        exact hp.2 (Finset.mem_image.mpr ⟨(q0, r0), Finset.mem_product.mpr ⟨hin, hmem.2⟩, rfl⟩)
      calc (GoodBox \ (InnerQ ×ˢ Rem).image combine).card
          ≤ (((OuterQ \ InnerQ) ×ˢ Rem).image combine).card := Finset.card_le_card hsub1
        _ ≤ ((OuterQ \ InnerQ) ×ˢ Rem).card := Finset.card_image_le
        _ = (OuterQ \ InnerQ).card * Rem.card := Finset.card_product _ _
        _ = (OuterQ \ InnerQ).card * n ^ 5 := by rw [hRem_card]
        _ ≤ 160 * (2 * M + 9) ^ 4 * n ^ 5 := Nat.mul_le_mul_right _ hDiff_card_le
    calc ‖∑ p ∈ GoodBox \ (InnerQ ×ˢ Rem).image combine,
            cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n))‖
        ≤ ∑ p ∈ GoodBox \ (InnerQ ×ˢ Rem).image combine,
            ‖cubeTerm n f (p.1 : ZMod n) (fun i => (p.2 i : ZMod n))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ GoodBox \ (InnerQ ×ˢ Rem).image combine, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => norm_cubeTerm_le_one hf _ _
      _ = ((GoodBox \ (InnerQ ×ˢ Rem).image combine).card : ℝ) := by simp
      _ ≤ ((160 * (2 * M + 9) ^ 4 * n ^ 5 : ℕ) : ℝ) := by exact_mod_cast hcard_diff
  let c : ℝ := (InnerQ.card : ℝ) * (n : ℝ) ^ 5 / (q : ℝ) ^ 5
  refine ⟨c, ?_, ?_⟩
  · have hq_le_real : (q : ℝ) ≤ 20 * (M : ℝ) * (n : ℝ) := by
      have : (q : ℝ) ≤ 20 * ((M : ℝ) * (n : ℝ)) := by exact_mod_cast hq_hi
      linarith
    have hq5_pos : 0 < (q : ℝ) ^ 5 := by positivity
    rw [div_le_div_iff₀ (by positivity) hq5_pos]
    calc 1 * (q : ℝ) ^ 5
        ≤ (20 * (M : ℝ) * (n : ℝ)) ^ 5 := by
          rw [one_mul]; exact pow_le_pow_left₀ (by positivity) hq_le_real 5
      _ = (120 : ℝ) ^ 5 * (((M : ℝ) / 6) ^ 5 * (n : ℝ) ^ 5) := by ring
      _ ≤ (120 : ℝ) ^ 5 * ((InnerQ.card : ℝ) * (n : ℝ) ^ 5) := by gcongr
      _ = (InnerQ.card : ℝ) * (n : ℝ) ^ 5 * (120 : ℝ) ^ 5 := by ring
  · rw [expect_cubeTerm_eq ftilde, expect_cubeTerm_eq f]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hrewrite :
        ((q : ℂ) ^ 5)⁻¹ * (∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h) -
        (c : ℂ) * (((n : ℂ) ^ 5)⁻¹ * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h)) =
        ((q : ℂ) ^ 5)⁻¹ *
          ((∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h) -
            (InnerQ.card : ℂ) * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h)) := by
      dsimp only [c]
      push_cast
      field_simp [hn_ne, hq_ne]
    rw [hrewrite, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hq_gt_real : 10 * (M : ℝ) * (n : ℝ) < (q : ℝ) := by
      have : 10 * ((M : ℝ) * (n : ℝ)) < (q : ℝ) := by exact_mod_cast hq_lo
      linarith
    have hM_real : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2M9 : (2 * (M : ℝ) + 9) ≤ 3 * (M : ℝ) := by linarith
    have hnum_le : ((160 * (2 * M + 9) ^ 4 * n ^ 5 : ℕ) : ℝ) ≤
        160 * (3 * (M : ℝ)) ^ 4 * (n : ℝ) ^ 5 := by
      push_cast
      gcongr
    calc ((q : ℝ) ^ 5)⁻¹ * ‖(∑ h : Fin 4 → ZMod q, ∑ x : ZMod q, cubeTerm q ftilde x h) -
            (InnerQ.card : ℂ) * (∑ h : Fin 4 → ZMod n, ∑ x : ZMod n, cubeTerm n f x h)‖
        ≤ ((q : ℝ) ^ 5)⁻¹ * ((160 * (2 * M + 9) ^ 4 * n ^ 5 : ℕ) : ℝ) := by gcongr
      _ ≤ ((10 * (M : ℝ) * (n : ℝ)) ^ 5)⁻¹ * (160 * (3 * (M : ℝ)) ^ 4 * (n : ℝ) ^ 5) := by
          gcongr
      _ = (12960 : ℝ) / (100000 * (M : ℝ)) := by
          have hMne : (M : ℝ) ≠ 0 := by positivity
          have hnne : (n : ℝ) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ 1 / (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

/- ### Part 4: Main theorem -/

private lemma exp_32_gt : (2 : ℝ) * (120 : ℝ) ^ 5 ≤ Real.exp 32 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  calc (2 : ℝ) * (120 : ℝ) ^ 5
      ≤ (2.7 : ℝ) ^ 32 := by norm_num
    _ ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) he 32
    _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num

theorem main_proof :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1.H1
  intro A V hPrime
  obtain ⟨k₀, hk₀, hV⟩ := hPrime
  refine ⟨k₀ + 2, by omega, ?_⟩
  intro n _ p hp f hf
  dsimp only
  intro hExpn hmn
  have hn_pos : 0 < (n : ℕ) := n.pos
  have : NeZero (n : ℕ) := ⟨hn_pos.ne'⟩
  let M : ℕ := Nat.ceil (2 * (120 : ℝ) ^ 5 * Real.exp (16 * p)) + 100
  have hM100 : 100 ≤ M := Nat.le_add_left 100 _
  have hMpos : 0 < M := by omega
  have h10Mn_ne : 10 * (M * (n : ℕ)) ≠ 0 := by positivity
  obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (10 * (M * (n : ℕ))) h10Mn_ne
  have hq_pos : 0 < q := hq_prime.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq_hi' : q ≤ 20 * (M * (n : ℕ)) := by omega
  let q_pnat : ℕ+ := ⟨q, hq_pos⟩
  have hq_pnat_val : (q_pnat : ℕ) = q := rfl
  let ftilde : ZMod (q_pnat : ℕ) → ℂ := fun u => if u.val < M * (n : ℕ) then f (u.val : ZMod n) else 0
  have hft_norm : ∀ u : ZMod (q_pnat : ℕ), ‖ftilde u‖ ≤ 1 := by
    intro u
    dsimp only [ftilde]
    split_ifs
    · exact hf _
    · simp
  -- Step 1: lower bound on U^4 norm of ftilde
  obtain ⟨c, hc_ge, happrox⟩ := cube_sum_approx hM100 hq_lo hq_hi' f hf
  have hm_re_diff :
      (c : ℝ) * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h).re -
        (𝔼 h : Fin 4 → ZMod (q_pnat : ℕ), 𝔼 x : ZMod (q_pnat : ℕ), cubeTerm (q_pnat : ℕ) ftilde x h).re ≤
      1 / (M : ℝ) := by
    have h1 := Complex.abs_re_le_norm
      ((𝔼 h : Fin 4 → ZMod (q_pnat : ℕ), 𝔼 x : ZMod (q_pnat : ℕ), cubeTerm (q_pnat : ℕ) ftilde x h) -
        (c : ℂ) * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h))
    have h2 : |((𝔼 h : Fin 4 → ZMod (q_pnat : ℕ), 𝔼 x : ZMod (q_pnat : ℕ), cubeTerm (q_pnat : ℕ) ftilde x h).re -
        c * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h).re)| ≤ 1 / (M : ℝ) := by
      simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h1.trans happrox
    linarith [(abs_le.mp h2).1]
  have hmn_exp : Real.exp (-16 * p) ≤ (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h).re := by
    have hpow : Real.exp (-p) ^ (2 ^ (3 + 1) : ℕ) = Real.exp (-16 * p) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hpow]
    exact hmn
  have hM_bound : 1 / (M : ℝ) ≤ (1 : ℝ) / (2 * (120 : ℝ) ^ 5) * Real.exp (-16 * p) := by
    have hM_ge : 2 * (120 : ℝ) ^ 5 * Real.exp (16 * p) ≤ (M : ℝ) := by
      have hceil := Nat.le_ceil (2 * (120 : ℝ) ^ 5 * Real.exp (16 * p))
      have hnat : Nat.ceil (2 * (120 : ℝ) ^ 5 * Real.exp (16 * p)) ≤ M := Nat.le_add_right _ 100
      have hcast : (Nat.ceil (2 * (120 : ℝ) ^ 5 * Real.exp (16 * p)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hnat
      exact hceil.trans hcast
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hM_ge (le_of_lt (Real.exp_pos (-16 * p)))
    have hexp_cancel : Real.exp (16 * p) * Real.exp (-16 * p) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc 1 * (2 * (120 : ℝ) ^ 5)
        = 2 * (120 : ℝ) ^ 5 * (Real.exp (16 * p) * Real.exp (-16 * p)) := by rw [hexp_cancel]; ring
      _ = 2 * (120 : ℝ) ^ 5 * Real.exp (16 * p) * Real.exp (-16 * p) := by ring
      _ ≤ (M : ℝ) * Real.exp (-16 * p) := hmul
      _ = Real.exp (-16 * p) * (M : ℝ) := mul_comm _ _
  have hmq_re : Real.exp (-(p + 2)) ^ (2 ^ (3 + 1) : ℕ) ≤
      (𝔼 h : Fin 4 → ZMod (q_pnat : ℕ), 𝔼 x : ZMod (q_pnat : ℕ), cubeTerm (q_pnat : ℕ) ftilde x h).re := by
    have hpow : Real.exp (-(p + 2)) ^ (2 ^ (3 + 1) : ℕ) = Real.exp (-32) * Real.exp (-16 * p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hpow]
    have hcoeff : Real.exp (-32) ≤ 1 / (2 * (120 : ℝ) ^ 5) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) exp_32_gt
    have hc_nn : 0 ≤ c := le_trans (by positivity) hc_ge
    have hc_prod : (1 : ℝ) / (120 : ℝ) ^ 5 * Real.exp (-16 * p) ≤
        c * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h).re := by
      calc (1 : ℝ) / (120 : ℝ) ^ 5 * Real.exp (-16 * p)
          ≤ c * Real.exp (-16 * p) := by gcongr
        _ ≤ c * (𝔼 h : Fin 4 → ZMod n, 𝔼 x : ZMod n, cubeTerm n f x h).re := by gcongr
    have hhalf : (1 : ℝ) / (2 * (120 : ℝ) ^ 5) * Real.exp (-16 * p) =
        (1 : ℝ) / (120 : ℝ) ^ 5 * Real.exp (-16 * p) - (1 : ℝ) / (2 * (120 : ℝ) ^ 5) * Real.exp (-16 * p) := by
      ring
    calc Real.exp (-32) * Real.exp (-16 * p)
        ≤ (1 : ℝ) / (2 * (120 : ℝ) ^ 5) * Real.exp (-16 * p) := by gcongr
      _ ≤ (𝔼 h : Fin 4 → ZMod (q_pnat : ℕ), 𝔼 x : ZMod (q_pnat : ℕ), cubeTerm (q_pnat : ℕ) ftilde x h).re := by
          linarith
  -- Step 2: compare y' and y, apply hV at prime q_pnat
  let y' : ℝ := (p + 2 + (k₀ : ℝ)) ^ k₀
  let y : ℝ := (p + ((k₀ + 2 : ℕ) : ℝ)) ^ (k₀ + 2)
  have hy_le : y' ≤ y := by
    have hbase : 1 ≤ p + 2 + (k₀ : ℝ) := by linarith
    have hbase_eq : p + ((k₀ + 2 : ℕ) : ℝ) = p + 2 + (k₀ : ℝ) := by push_cast; ring
    dsimp only [y', y]
    rw [hbase_eq]
    exact pow_le_pow_right₀ hbase (Nat.le_add_right k₀ 2)
  have hExpq : True → Real.exp y' ≤ ((q_pnat : ℕ) : ℝ) := fun _ => by
    have h1 : Real.exp y' ≤ Real.exp y := Real.exp_le_exp.mpr hy_le
    have h2 : Real.exp y ≤ ((n : ℕ) : ℝ) := hExpn trivial
    have h3 : ((n : ℕ) : ℝ) ≤ ((q_pnat : ℕ) : ℝ) := by
      have hMn_ge : (n : ℕ) ≤ M * (n : ℕ) := Nat.le_mul_of_pos_left _ hMpos
      have : (n : ℕ) ≤ q := by omega
      exact_mod_cast this
    exact (h1.trans h2).trans h3
  obtain ⟨gtilde, hAg, hcorr⟩ := hV q_pnat hq_prime (p + 2) (by linarith) ftilde hft_norm hExpq hmq_re
  -- Step 3: decompose correlation over M blocks of length n and pick best block j
  have hcorr_decomp :
      (𝔼 u : ZMod (q_pnat : ℕ), ftilde u * star (gtilde u)) =
      ((q : ℂ)⁻¹ * ((n : ℕ) : ℂ)) * ∑ j : Fin M,
        (𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))) := by
    have hsum_q : (∑ u : ZMod (q_pnat : ℕ), ftilde u * star (gtilde u)) =
        ∑ j : Fin M, ∑ r : ZMod n,
          f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ))) := by
      let emb : Fin M × ZMod n → ZMod (q_pnat : ℕ) :=
        fun jr => ((jr.1.val * (n : ℕ) + jr.2.val : ℕ) : ZMod (q_pnat : ℕ))
      have hemb_lt : ∀ jr : Fin M × ZMod n, jr.1.val * (n : ℕ) + jr.2.val < M * (n : ℕ) := by
        intro jr
        have hj : jr.1.val + 1 ≤ M := jr.1.isLt
        have hr : jr.2.val < (n : ℕ) := ZMod.val_lt jr.2
        nlinarith
      have hemb_val : ∀ jr : Fin M × ZMod n, (emb jr).val = jr.1.val * (n : ℕ) + jr.2.val := by
        intro jr
        have hlt := hemb_lt jr
        exact ZMod.val_natCast_of_lt (by omega)
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have hv : a.1.val * (n : ℕ) + a.2.val = b.1.val * (n : ℕ) + b.2.val := by
          rw [← hemb_val a, ← hemb_val b, hab]
        have ha2 : a.2.val < (n : ℕ) := ZMod.val_lt a.2
        have hb2 : b.2.val < (n : ℕ) := ZMod.val_lt b.2
        have h1 : a.1.val = b.1.val := by nlinarith
        have h2 : a.2.val = b.2.val := by nlinarith
        ext
        · exact h1
        · exact ZMod.val_injective (n : ℕ) h2
      have hsupp : ∀ u : ZMod (q_pnat : ℕ), u ∉ Finset.univ.image emb → ftilde u * star (gtilde u) = 0 := by
        intro u hu
        by_cases hlt : u.val < M * (n : ℕ)
        · exfalso
          apply hu
          refine Finset.mem_image.mpr
            ⟨(⟨u.val / (n : ℕ), Nat.div_lt_of_lt_mul (by linarith)⟩, (u.val % (n : ℕ) : ZMod n)),
             Finset.mem_univ _, ?_⟩
          have hr_val : ((u.val % (n : ℕ) : ZMod n)).val = u.val % (n : ℕ) :=
            ZMod.val_natCast_of_lt (Nat.mod_lt _ hn_pos)
          dsimp only [emb]
          rw [hr_val, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
        · dsimp only [ftilde]
          rw [if_neg hlt, zero_mul]
      calc (∑ u : ZMod (q_pnat : ℕ), ftilde u * star (gtilde u))
          = ∑ u ∈ Finset.univ.image emb, ftilde u * star (gtilde u) := by
            symm
            exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hsupp u hu)
        _ = ∑ jr : Fin M × ZMod n, ftilde (emb jr) * star (gtilde (emb jr)) :=
            Finset.sum_image (fun a _ b _ h => hemb_inj h)
        _ = ∑ jr : Fin M × ZMod n, f jr.2 * star (gtilde (emb jr)) := by
            refine Finset.sum_congr rfl fun jr _ => ?_
            have hlt : (emb jr).val < M * (n : ℕ) := by
              rw [hemb_val]; exact hemb_lt jr
            dsimp only [ftilde]
            rw [if_pos hlt, hemb_val]
            have hmod : ((jr.1.val * (n : ℕ) + jr.2.val : ℕ) : ZMod n) = jr.2 := by
              push_cast
              simp
            rw [hmod]
        _ = ∑ j : Fin M, ∑ r : ZMod n, f r * star (gtilde (emb (j, r))) :=
            Fintype.sum_prod_type _
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card, hq_pnat_val, div_eq_inv_mul]
    rw [hsum_q, Finset.mul_sum, Finset.mul_sum]
    have hnne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    field_simp
  have hsum_norm : (M : ℝ) * Real.exp (-y') ≤
      ∑ j : Fin M, ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
    have hq_ge : (M : ℝ) * ((n : ℕ) : ℝ) ≤ (q : ℝ) := by
      have : M * (n : ℕ) ≤ q := by omega
      exact_mod_cast this
    have h1 : Real.exp (-y') ≤ (((n : ℕ) : ℝ) / (q : ℝ)) *
        ∑ j : Fin M, ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
      calc Real.exp (-y')
          ≤ ‖𝔼 u : ZMod (q_pnat : ℕ), ftilde u * star (gtilde u)‖ := hcorr
        _ = ‖((q : ℂ)⁻¹ * ((n : ℕ) : ℂ)) * ∑ j : Fin M,
              (𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ))))‖ := by
            rw [hcorr_decomp]
        _ = (((n : ℕ) : ℝ) / (q : ℝ)) * ‖∑ j : Fin M,
              (𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ))))‖ := by
            rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, div_eq_inv_mul]
        _ ≤ (((n : ℕ) : ℝ) / (q : ℝ)) * ∑ j : Fin M,
              ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
            gcongr; exact norm_sum_le _ _
    have h2 : ((n : ℕ) : ℝ) / (q : ℝ) ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : Real.exp (-y') ≤ (1 / (M : ℝ)) *
        ∑ j : Fin M, ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    calc (M : ℝ) * Real.exp (-y')
        ≤ (M : ℝ) * ((1 / (M : ℝ)) *
            ∑ j : Fin M, ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖) := by
          gcongr
      _ = ∑ j : Fin M, ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
          have hMne : (M : ℝ) ≠ 0 := by positivity
          field_simp
  have hex : ∃ j : Fin M, Real.exp (-y') ≤
      ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
    have hsum' : ∑ _j ∈ (Finset.univ : Finset (Fin M)), Real.exp (-y') ≤
        ∑ j ∈ (Finset.univ : Finset (Fin M)),
          ‖𝔼 r : ZMod n, f r * star (gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)))‖ := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum_norm
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hsum'
    exact ⟨j, hj⟩
  obtain ⟨j, hj_corr⟩ := hex
  -- Step 4: shift polynomials by C_val = (j.val * n : ℝ) to show g_j ∈ A n 3 y
  let g : ZMod n → ℂ := fun r => gtilde ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ))
  refine ⟨g, ?_, (Real.exp_le_exp.mpr (neg_le_neg hy_le)).trans hj_corr⟩
  obtain ⟨d, w, P, b, L, hw_mono, hw_icc, hP_supp, hb_icc, hb_supp, hb_lip, hL_bd, hgt_eq⟩ := hAg
  let C_val : ℝ := ((j.val * (n : ℕ) : ℕ) : ℝ)
  let P' : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ := fun i =>
    MvPolynomial.bind₁
      (Sum.elim (fun _ => MvPolynomial.X (Sum.inl ()) + MvPolynomial.C C_val)
                (fun l => MvPolynomial.X (Sum.inr l)))
      (P i)
  refine ⟨d, w, P', b, L, hw_mono, hw_icc, ?_, hb_icc, hb_supp, hb_lip, hL_bd.trans hy_le, ?_⟩
  · intro i
    exact (mvPoly_shift_weight w i C_val (P i) (hP_supp i)).1
  · intro r
    dsimp only [g]
    rw [hgt_eq ((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ))]
    have hval : (((j.val * (n : ℕ) + r.val : ℕ) : ZMod (q_pnat : ℕ)).val : ℝ) = (r.val : ℝ) + C_val := by
      have hlt : j.val * (n : ℕ) + r.val < (q_pnat : ℕ) := by
        have hj' : j.val + 1 ≤ M := j.isLt
        have hr' : r.val < (n : ℕ) := ZMod.val_lt r
        have hMn_lt : M * (n : ℕ) < q := by omega
        nlinarith
      rw [ZMod.val_natCast_of_lt hlt]
      dsimp only [C_val]
      push_cast
      ring
    congr 1
    refine tsum_congr fun z => ?_
    congr 1
    funext i
    rw [hval, (mvPoly_shift_weight w i C_val (P i) (hP_supp i)).2 (r.val : ℝ) (fun l => (z (l.castLE i.isLt.le) : ℝ))]

end Erdos142PrimeToGeneral

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H1_R1.H1 :=
  Erdos142PrimeToGeneral.main_proof
