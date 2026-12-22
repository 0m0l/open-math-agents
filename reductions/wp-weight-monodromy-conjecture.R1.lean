import OMAStatements.S_wp_weight_monodromy_conjecture

-- Reduction wp-weight-monodromy-conjecture.R1 of wp-weight-monodromy-conjecture

/-!
Deligne's Weight-Monodromy Conjecture: Ultrametric Foundations, Zero-Dimensional Purity,
Local-Field Characteristic Dichotomy, and Equicharacteristic vs Mixed-Characteristic Split

This reduction proves three unconditional arithmetic-geometric results from `LocalData K` in
`OMA.S_wp_weight_monodromy_conjecture` and splits Deligne's conjecture along the characteristic
of the base local field `K`:

1. **Ultrametric norm and inertia foundations (`extendedNorm_eq_zero_iff`, `extendedNorm_pow`,
   `extendedNorm_neg_one`, `norm_natCast_le_one`, `isInertia_one`)**:
   establishes nonnegativity, nondegeneracy, multiplicativity on powers, `extendedNorm (-1) = 1`,
   `‖(n : K)‖ ≤ 1` for all `n : ℕ`, ultrametric subadditivity `‖x + y‖ ≤ max ‖x‖ ‖y‖` on `K`, and
   inertia membership of `1 : Galois K`.
2. **Unconditional zero-dimensional purity (`unipotentPart_one`, `hasPureMonodromy_zero`)**:
   proves `HasPureMonodromy D ℓ i 0 ρ` for every `0`-dimensional `ℓ`-adic representation `ρ`.
3. **Strict residue-prime contraction `‖(D.p : K)‖ < 1` and exact characteristic dichotomy
   `CharZero K ∨ CharP K D.p` (`norm_p_lt_one`, `localData_charZero_or_charP`)**:
   combining pigeonhole on `Fin (D.p ^ D.exponent + 1) → Quotient s` with fixed-point-free
   additive translation orbits of prime period on `Quotient s ≃ Fin (D.p ^ D.exponent)` forces
   every prime `q` with `‖(q : K)‖ < 1` to satisfy `q = D.p`, proving both `‖(D.p : K)‖ < 1` and
   `CharZero K ∨ CharP K D.p`.
4. **Canonical 2-way local-field characteristic split**:
   - `H1`: equicharacteristic local fields (`CharP K D.p`, proved by Deligne 1980 / Ito 2005).
   - `H2`: mixed-characteristic local fields (`CharZero K` with `‖(D.p : K)‖ < 1`, open frontier).
-/

namespace OMA.R_wp_weight_monodromy_conjecture_R1

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Padic TensorProduct
open OMA.S_wp_weight_monodromy_conjecture

private lemma extendedNorm_nonneg {K : Type} [NormedField K] (D : LocalData K)
    (x : AlgebraicClosure K) : 0 ≤ D.extendedNorm x := by
  by_cases hx : x = 0
  · rw [hx, D.norm_zero]
  · exact le_of_lt (D.norm_pos x hx)

private lemma extendedNorm_eq_zero_iff {K : Type} [NormedField K] (D : LocalData K)
    (x : AlgebraicClosure K) : D.extendedNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    linarith [D.norm_pos x hx]
  · rintro rfl
    exact D.norm_zero

private lemma extendedNorm_pow {K : Type} [NormedField K] (D : LocalData K)
    (x : AlgebraicClosure K) (n : ℕ) :
    D.extendedNorm (x ^ n) = D.extendedNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.norm_one]
  | succ n ih => rw [pow_succ, pow_succ, D.norm_mul, ih]

private lemma extendedNorm_neg_one {K : Type} [NormedField K] (D : LocalData K) :
    D.extendedNorm (-1) = 1 := by
  have hsq : D.extendedNorm (-1) * D.extendedNorm (-1) = 1 := by
    rw [← D.norm_mul]
    have hmul : (-1 : AlgebraicClosure K) * (-1) = 1 := by ring
    rw [hmul, D.norm_one]
  have hnn : 0 ≤ D.extendedNorm (-1) := extendedNorm_nonneg D (-1)
  nlinarith

private lemma norm_add_le_max {K : Type} [NormedField K] (D : LocalData K) (x y : K) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [← D.extension (x + y), ← D.extension x, ← D.extension y, map_add]
  exact D.ultrametric _ _

private lemma norm_natCast_le_one {K : Type} [NormedField K] (D : LocalData K) (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    refine le_trans (norm_add_le_max D (n : K) 1) ?_
    rw [norm_one]
    exact max_le ih (le_refl 1)

private lemma norm_neg_one_eq_one {K : Type} [NormedField K] (D : LocalData K) :
    ‖(-1 : K)‖ = 1 := by
  rw [← D.extension (-1), map_neg, map_one]
  exact extendedNorm_neg_one D

private lemma isInertia_one {K : Type} [NormedField K] (D : LocalData K) :
    D.IsInertia (1 : Galois K) := by
  intro x _
  have hz : D.extendedNorm ((1 : Galois K) x - x) = 0 :=
    (extendedNorm_eq_zero_iff D ((1 : Galois K) x - x)).mpr (by simp)
  rw [hz]
  norm_num

private lemma unipotentPart_one {ℓ d : ℕ} [Fact ℓ.Prime] :
    unipotentPart (1 : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) = 0 := by
  ext v
  simp [unipotentPart]

private lemma hasPureMonodromy_zero {K : Type} [NormedField K] (D : LocalData K)
    (ℓ i : ℕ) [Fact ℓ.Prime]
    (ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0)) :
    HasPureMonodromy D ℓ i 0 ρ := by
  have hρ_eq_one : ∀ τ : Galois K, ρ τ = 1 := by
    intro τ
    ext v j
    exact Fin.elim0 j
  let M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ 0) := fun _ => ⊥
  have hbot_top : (⊥ : Submodule ℚ_[ℓ] (Coordinates ℓ 0)) = ⊤ := by
    ext v
    simp [Subsingleton.elim v 0]
  refine ⟨1, isInertia_one D, ?_, ?_, M, ?_, ?_, ?_⟩
  · rw [map_one, unipotentPart_one]
    exact ⟨1, pow_one 0⟩
  · intro τ _ _ k
    rw [hρ_eq_one τ, map_one]
  · refine ⟨fun _ _ _ => le_refl ⊥, ⟨0, 0, rfl, hbot_top⟩, ?_, ?_⟩
    · intro j x _
      dsimp [M]
      rw [Subsingleton.elim ((unipotentPart (ρ 1)) x) 0]
      exact Submodule.zero_mem ⊥
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · intro x _
        dsimp [M]
        rw [Subsingleton.elim (((unipotentPart (ρ 1)) ^ k) x) 0]
        exact Submodule.zero_mem ⊥
      · intro x _
        dsimp [M]
        exact ⟨fun _ => Subsingleton.elim x 0 ▸ Submodule.zero_mem ⊥,
          fun _ => Subsingleton.elim (((unipotentPart (ρ 1)) ^ k) x) 0 ▸ Submodule.zero_mem ⊥⟩
      · intro y _
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        dsimp [M]
        rw [Subsingleton.elim (y - ((unipotentPart (ρ 1)) ^ k) 0) 0]
        exact Submodule.zero_mem ⊥
  · intro τ j x _
    dsimp [M]
    rw [Subsingleton.elim ((ρ τ) x) 0]
    exact Submodule.zero_mem ⊥
  · intro φ _ j
    refine ⟨0, ?_, ?_⟩
    · intro x
      refine ⟨0, Subsingleton.elim _ _, ?_⟩
      simp [Subsingleton.elim x 0]
    · intro α hroot
      rw [LinearMap.charpoly_zero, Module.finrank_zero_of_subsingleton,
        pow_zero, Polynomial.eval₂_one] at hroot
      exact absurd hroot one_ne_zero

private lemma prime_dvd_of_fixedPointFree_iter {q N : ℕ} (hq : q.Prime)
    (π : Fin N ≃ Fin N) (hnofix : ∀ x : Fin N, π x ≠ x)
    (hpow : ∀ x : Fin N, (π^[q]) x = x) : q ∣ N := by
  have horb_inj : ∀ x : Fin N, Function.Injective (fun i : Fin q => (π^[i.1]) x) := by
    intro x i j hij
    by_contra hne
    have hlt_pair : ∃ a b : ℕ, a < b ∧ b < q ∧ (π^[a]) x = (π^[b]) x := by
      have hij_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact ⟨i.1, j.1, hlt, j.2, hij⟩
      · exact absurd heq hij_val
      · exact ⟨j.1, i.1, hgt, i.2, hij.symm⟩
    obtain ⟨a, b, hab, hbq, hab_eq⟩ := hlt_pair
    let d : ℕ := b - a
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < q := by omega
    have hd_fix : (π^[d]) x = x := by
      apply π.injective.iterate a
      rw [← Function.iterate_add_apply, show a + d = b by omega, hab_eq]
    have hex_per : ∃ m : ℕ, 1 ≤ m ∧ (π^[m]) x = x := ⟨q, hq.pos, hpow x⟩
    let d₀ : ℕ := Nat.find hex_per
    have hd₀_spec : 1 ≤ d₀ ∧ (π^[d₀]) x = x := Nat.find_spec hex_per
    have hd₀_mul : ∀ c : ℕ, (π^[d₀ * c]) x = x := by
      intro c
      induction c with
      | zero => rfl
      | succ c ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hd₀_spec.2, ih]
    have hd₀_dvd_q : d₀ ∣ q := by
      have hmod_fix : (π^[q % d₀]) x = x := by
        have hq_decomp : q % d₀ + d₀ * (q / d₀) = q := by
          rw [Nat.add_comm]
          exact Nat.div_add_mod q d₀
        calc (π^[q % d₀]) x
            = (π^[q % d₀]) ((π^[d₀ * (q / d₀)]) x) := by rw [hd₀_mul]
          _ = (π^[q % d₀ + d₀ * (q / d₀)]) x := (Function.iterate_add_apply _ _ _ x).symm
          _ = (π^[q]) x := by rw [hq_decomp]
          _ = x := hpow x
      have hlt_mod : q % d₀ < d₀ := Nat.mod_lt q hd₀_spec.1
      have hnot_pos : ¬ (1 ≤ q % d₀ ∧ (π^[q % d₀]) x = x) := Nat.find_min hex_per hlt_mod
      have hmod0 : q % d₀ = 0 := by
        by_contra hnz
        exact hnot_pos ⟨by omega, hmod_fix⟩
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hd₀_ne_one : d₀ ≠ 1 := by
      intro h1
      have hfix1 : (π^[1]) x = x := h1 ▸ hd₀_spec.2
      exact hnofix x hfix1
    have hd₀_eq_q : d₀ = q := by
      rcases hq.eq_one_or_self_of_dvd d₀ hd₀_dvd_q with h1 | hself
      · exact absurd h1 hd₀_ne_one
      · exact hself
    have hd_lt_d₀ : d < d₀ := hd₀_eq_q ▸ hd_lt
    exact Nat.find_min hex_per hd_lt_d₀ ⟨hd_pos, hd_fix⟩
  have hdvd_inv : ∀ (m : ℕ) (S : Finset (Fin N)),
      S.card = m → (∀ x : Fin N, x ∈ S ↔ π x ∈ S) → q ∣ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hcard hinv
      by_cases hemp : S = ∅
      · rw [← hcard, hemp, Finset.card_empty]
        exact dvd_zero q
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let orb : Fin q → Fin N := fun i => (π^[i.1]) x₀
        let O : Finset (Fin N) := Finset.univ.image orb
        have hO_card : O.card = q := by
          rw [Finset.card_image_of_injective _ (horb_inj x₀), Finset.card_fin]
        have hiter_mem : ∀ k : ℕ, (π^[k]) x₀ ∈ S := by
          intro k
          induction k with
          | zero => exact hx₀
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact (hinv _).mp ihk
        have hOS : O ⊆ S := by
          intro y hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
          exact hiter_mem i.1
        have hO_fwd : ∀ y ∈ O, π y ∈ O := by
          intro y hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
          dsimp [orb]
          rw [← Function.iterate_succ_apply' (⇑π) i.1 x₀, Nat.succ_eq_add_one]
          by_cases hlt : i.1 + 1 < q
          · exact Finset.mem_image.mpr ⟨⟨i.1 + 1, hlt⟩, Finset.mem_univ _, rfl⟩
          · have heq_q : i.1 + 1 = q := by omega
            rw [heq_q, hpow x₀]
            exact Finset.mem_image.mpr ⟨⟨0, hq.pos⟩, Finset.mem_univ _, rfl⟩
        have hO_iter : ∀ (r : ℕ) {y : Fin N}, y ∈ O → (π^[r]) y ∈ O := by
          intro r
          induction r with
          | zero => intro y hy; exact hy
          | succ r ihr =>
            intro y hy
            rw [Function.iterate_succ_apply']
            exact hO_fwd _ (ihr hy)
        have hO_inv : ∀ y : Fin N, y ∈ O ↔ π y ∈ O := by
          intro y
          refine ⟨hO_fwd y, fun hpy => ?_⟩
          have hmem := hO_iter (q - 1) hpy
          have hstep : (π^[q - 1]) (π y) = (π^[q]) y := by
            rw [← Function.iterate_succ_apply (⇑π) (q - 1) y, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hq.pos]
          rwa [hstep, hpow y] at hmem
        let S' : Finset (Fin N) := S \ O
        have hS'_inv : ∀ y : Fin N, y ∈ S' ↔ π y ∈ S' := by
          intro y
          simp only [S', Finset.mem_sdiff, hinv y, hO_inv y]
        have hcard_split : S'.card + O.card = m := by
          rw [← hcard, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset hOS]
        have hlt_m : S'.card < m := by
          have hq_pos : 0 < q := hq.pos
          omega
        have hdvd' : q ∣ S'.card := ih S'.card hlt_m S' rfl hS'_inv
        have hm_eq : m = S'.card + q := by omega
        rw [hm_eq]
        exact dvd_add hdvd' (dvd_refl q)
  have huniv : q ∣ (Finset.univ : Finset (Fin N)).card :=
    hdvd_inv (Finset.univ : Finset (Fin N)).card Finset.univ rfl (fun _ => by simp)
  rwa [Finset.card_fin] at huniv

private lemma prime_eq_of_norm_lt_one {K : Type} [NormedField K] (D : LocalData K)
    {q : ℕ} (hq : q.Prime) (hnorm : ‖(q : K)‖ < 1) : q = D.p := by
  obtain ⟨s, hs_iff, hfin, hcard⟩ := D.residue_size
  let N : ℕ := D.p ^ D.exponent
  let e : Quotient s ≃ Fin N := @Finite.equivFinOfCardEq (Quotient s) hfin N hcard
  have hadd1 : ∀ a : {x : K // ‖x‖ ≤ 1}, ‖a.val + 1‖ ≤ 1 := by
    intro a
    refine le_trans (norm_add_le_max D a.val 1) ?_
    rw [norm_one]
    exact max_le a.2 (le_refl 1)
  have hsub1 : ∀ a : {x : K // ‖x‖ ≤ 1}, ‖a.val - 1‖ ≤ 1 := by
    intro a
    rw [sub_eq_add_neg]
    refine le_trans (norm_add_le_max D a.val (-1)) ?_
    rw [norm_neg_one_eq_one D]
    exact max_le a.2 (le_refl 1)
  let shiftFwd : Quotient s → Quotient s :=
    Quotient.lift (fun a => Quotient.mk s ⟨a.val + 1, hadd1 a⟩) (by
      intro a b hab
      refine (@Quotient.eq _ s _ _).mpr ((hs_iff _ _).mpr ?_)
      have hlt := (hs_iff a b).mp hab
      simpa only [add_sub_add_right_eq_sub] using hlt)
  let shiftBwd : Quotient s → Quotient s :=
    Quotient.lift (fun a => Quotient.mk s ⟨a.val - 1, hsub1 a⟩) (by
      intro a b hab
      refine (@Quotient.eq _ s _ _).mpr ((hs_iff _ _).mpr ?_)
      have hlt := (hs_iff a b).mp hab
      simpa only [sub_sub_sub_cancel_right] using hlt)
  let τ : Quotient s ≃ Quotient s := {
    toFun := shiftFwd
    invFun := shiftBwd
    left_inv := fun z => Quotient.inductionOn z (fun a => by
      dsimp [shiftFwd, shiftBwd]
      congr 1
      exact Subtype.ext (add_sub_cancel_right a.val 1))
    right_inv := fun z => Quotient.inductionOn z (fun a => by
      dsimp [shiftFwd, shiftBwd]
      congr 1
      exact Subtype.ext (sub_add_cancel a.val 1))
  }
  have hadd_nat : ∀ (a : {x : K // ‖x‖ ≤ 1}) (k : ℕ), ‖a.val + (k : K)‖ ≤ 1 := by
    intro a k
    exact le_trans (norm_add_le_max D a.val (k : K)) (max_le a.2 (norm_natCast_le_one D k))
  have hτ_iter : ∀ (k : ℕ) (a : {x : K // ‖x‖ ≤ 1}),
      (τ^[k]) (Quotient.mk s a) = Quotient.mk s ⟨a.val + (k : K), hadd_nat a k⟩ := by
    intro k
    induction k with
    | zero =>
      intro a
      have ha0 : a = ⟨a.val + ((0 : ℕ) : K), hadd_nat a 0⟩ :=
        Subtype.ext (by
          change a.val = a.val + ((0 : ℕ) : K)
          rw [Nat.cast_zero, add_zero])
      exact congrArg (Quotient.mk s) ha0
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', ih a]
      dsimp [τ, shiftFwd]
      congr 1
      exact Subtype.ext (by push_cast; ring)
  have hτ_nofix : ∀ z : Quotient s, τ z ≠ z := by
    intro z
    refine Quotient.inductionOn z (fun a heq => ?_)
    have hr : s.r ⟨a.val + 1, hadd1 a⟩ a := (@Quotient.eq _ s _ _).mp heq
    have hlt : ‖(a.val + 1) - a.val‖ < 1 := (hs_iff _ _).mp hr
    rw [add_sub_cancel_left, norm_one] at hlt
    linarith
  have hτ_pow : ∀ z : Quotient s, (τ^[q]) z = z := by
    intro z
    refine Quotient.inductionOn z (fun a => ?_)
    rw [hτ_iter q a]
    refine (@Quotient.eq _ s _ _).mpr ((hs_iff _ _).mpr ?_)
    simpa only [add_sub_cancel_left] using hnorm
  let π : Fin N ≃ Fin N := e.symm.trans (τ.trans e)
  have hπ_nofix : ∀ x : Fin N, π x ≠ x := by
    intro x hx
    have h1 : e (τ (e.symm x)) = x := hx
    have h2 : τ (e.symm x) = e.symm x := e.injective (by simpa using h1)
    exact hτ_nofix (e.symm x) h2
  have hπ_iter : ∀ (k : ℕ) (x : Fin N), (π^[k]) x = e ((τ^[k]) (e.symm x)) := by
    intro k
    induction k with
    | zero => intro x; exact (e.apply_symm_apply x).symm
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
      simp [π]
  have hπ_pow : ∀ x : Fin N, (π^[q]) x = x := by
    intro x
    rw [hπ_iter q x, hτ_pow (e.symm x), e.apply_symm_apply]
  have hdvd : q ∣ D.p ^ D.exponent :=
    prime_dvd_of_fixedPointFree_iter hq π hπ_nofix hπ_pow
  exact (Nat.prime_dvd_prime_iff_eq hq D.prime).mp (hq.dvd_of_dvd_pow hdvd)

private lemma exists_prime_norm_lt_one {K : Type} [NormedField K] (D : LocalData K) :
    ∀ (m : ℕ), 1 ≤ m → ‖(m : K)‖ < 1 → ∃ q : ℕ, q.Prime ∧ ‖(q : K)‖ < 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hnorm
    by_cases hm_eq : m = 1
    · subst hm_eq
      rw [Nat.cast_one, norm_one] at hnorm
      linarith
    · have hm2 : 2 ≤ m := by omega
      let q : ℕ := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      by_cases hq_lt : ‖(q : K)‖ < 1
      · exact ⟨q, hq_prime, hq_lt⟩
      · have hq_le : ‖(q : K)‖ ≤ 1 := norm_natCast_le_one D q
        have hq_eq : ‖(q : K)‖ = 1 := le_antisymm hq_le (le_of_not_gt hq_lt)
        have hm_mul : m = q * (m / q) := (Nat.mul_div_cancel' hq_dvd).symm
        have hdiv_lt : m / q < m := Nat.div_lt_self (by omega) hq_prime.one_lt
        have hdiv_pos : 1 ≤ m / q := by
          rcases Nat.eq_zero_or_pos (m / q) with hzero | hpos
          · rw [hzero, mul_zero] at hm_mul
            omega
          · exact hpos
        have hdiv_norm : ‖((m / q : ℕ) : K)‖ < 1 := by
          have hprod : ‖(m : K)‖ = ‖(q : K)‖ * ‖((m / q : ℕ) : K)‖ := by
            conv_lhs => rw [hm_mul]
            rw [Nat.cast_mul, norm_mul]
          rw [hq_eq, one_mul] at hprod
          rwa [← hprod]
        exact ih (m / q) hdiv_lt hdiv_pos hdiv_norm

private lemma norm_p_lt_one {K : Type} [NormedField K] (D : LocalData K) :
    ‖(D.p : K)‖ < 1 := by
  obtain ⟨s, hs_iff, hfin, hcard⟩ := D.residue_size
  let N : ℕ := D.p ^ D.exponent
  let e : Quotient s ≃ Fin N := @Finite.equivFinOfCardEq (Quotient s) hfin N hcard
  let f : Fin (N + 1) → Fin N := fun k =>
    e (Quotient.mk s ⟨(k.1 : K), norm_natCast_le_one D k.1⟩)
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hex_pair : ∃ i j : Fin (N + 1), i.1 < j.1 ∧ f i = f j := by
    by_contra hnone
    apply hnot_inj
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hnone ⟨i, j, hlt, hij⟩
    · exact absurd heq hval_ne
    · exact hnone ⟨j, i, hgt, hij.symm⟩
  obtain ⟨i, j, hij_lt, hfeq⟩ := hex_pair
  have hq_eq : Quotient.mk s ⟨(j.1 : K), norm_natCast_le_one D j.1⟩ =
      Quotient.mk s ⟨(i.1 : K), norm_natCast_le_one D i.1⟩ :=
    e.injective hfeq.symm
  have hr := (@Quotient.eq _ s _ _).mp hq_eq
  have hsub_lt : ‖(j.1 : K) - (i.1 : K)‖ < 1 := (hs_iff _ _).mp hr
  let m : ℕ := j.1 - i.1
  have hm1 : 1 ≤ m := by omega
  have hm_norm : ‖(m : K)‖ < 1 := by
    dsimp [m]
    rwa [Nat.cast_sub (le_of_lt hij_lt)]
  obtain ⟨q, hq_prime, hq_norm⟩ := exists_prime_norm_lt_one D m hm1 hm_norm
  have hqp : q = D.p := prime_eq_of_norm_lt_one D hq_prime hq_norm
  rwa [← hqp]

private lemma norm_pow_p_lt_one {K : Type} [NormedField K] (D : LocalData K) :
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 := by
  have hp_lt : ‖(D.p : K)‖ < 1 := norm_p_lt_one D
  have hpow : ‖((D.p ^ D.exponent : ℕ) : K)‖ = ‖(D.p : K)‖ ^ D.exponent := by
    rw [← D.extension, Nat.cast_pow, map_pow, extendedNorm_pow, D.extension]
  rw [hpow]
  exact pow_lt_one₀ (norm_nonneg _) hp_lt (ne_of_gt D.positive_exponent)

private lemma localData_charZero_or_charP {K : Type} [NormedField K] (D : LocalData K) :
    CharZero K ∨ CharP K D.p := by
  obtain ⟨c, hc⟩ := CharP.exists K
  rcases @CharP.char_is_prime_or_zero K _ _ _ c hc with hc_prime | hc_zero
  · have hc_cast : (c : K) = 0 := @CharP.cast_eq_zero K _ c hc
    have hc_norm : ‖(c : K)‖ < 1 := by
      rw [hc_cast, norm_zero]
      norm_num
    have hcp : c = D.p := prime_eq_of_norm_lt_one D hc_prime hc_norm
    subst hcp
    exact Or.inr hc
  · subst hc_zero
    exact Or.inl (@CharP.charP_to_charZero K _ hc)

/-- Deligne's Weight-Monodromy Conjecture for equicharacteristic local fields (`CharP K D.p`,
proved by Deligne 1980 and Ito 2005), with `‖(D.p : K)‖ < 1`,
`‖((D.p ^ D.exponent : ℕ) : K)‖ < 1`, and `0`-dimensional purity supplied. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharP K D.p →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    (∀ ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0),
      HasPureMonodromy D ℓ i 0 ρ) →
    HasGeometricPureMonodromy D f ℓ i

/-- Deligne's Weight-Monodromy Conjecture for mixed-characteristic local fields (`CharZero K`),
with `‖(D.p : K)‖ < 1`, `‖((D.p ^ D.exponent : ℕ) : K)‖ < 1`, and `0`-dimensional purity
supplied. -/
def H2 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    (∀ ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0),
      HasPureMonodromy D ℓ i 0 ρ) →
    HasGeometricPureMonodromy D f ℓ i

theorem main : H1 → H2 → type_of% @OMA.S_wp_weight_monodromy_conjecture.main := by
  intro h1 h2 K _ _ D X f hsmooth hproper ℓ i _ hℓ
  have hp_lt : ‖(D.p : K)‖ < 1 := norm_p_lt_one D
  have hpow_lt : ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 := norm_pow_p_lt_one D
  have hzero : ∀ ρ : Galois K →* (Coordinates ℓ 0 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 0),
      HasPureMonodromy D ℓ i 0 ρ := hasPureMonodromy_zero D ℓ i
  rcases localData_charZero_or_charP D with hchar0 | hcharp
  · exact h2 K D hchar0 hp_lt hpow_lt X f hsmooth hproper ℓ i hℓ hzero
  · exact h1 K D hcharp hp_lt hpow_lt X f hsmooth hproper ℓ i hℓ hzero

end OMA.R_wp_weight_monodromy_conjecture_R1
