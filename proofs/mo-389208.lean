import OMAStatements.S_mo_389208

namespace OMA.S_mo_389208_Proof

open Polynomial OMA.S_mo_389208

private lemma part1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (b : k) :
    (X ^ p - X - C (b ^ p - b) : Polynomial k) =
      ∏ j : ZMod p, (X - C (b + zmodCast k j)) ∧
    (∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ →
      (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0) := by
  let φ : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hcast : ∀ j : ZMod p, zmodCast k j = φ j := by
    intro j
    rw [zmodCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val j, map_natCast]
  have hinj : Function.Injective (fun j : ZMod p => b + zmodCast k j) := by
    intro j₁ j₂ h
    apply φ.injective
    have h' := add_left_cancel h
    rwa [← hcast j₁, ← hcast j₂]
  have hsep : ∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ →
      (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0 := by
    intro j₁ j₂ hne hsub
    exact hne (hinj (sub_eq_zero.mp hsub))
  refine ⟨?_, hsep⟩
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  let P : Polynomial k := X ^ p - X - C (b ^ p - b)
  let Q : Polynomial k := ∏ j : ZMod p, (X - C (b + zmodCast k j))
  have hQ_monic : Q.Monic := monic_prod_X_sub_C _ _
  have hX_deg : (X ^ p - X : Polynomial k).natDegree = p := by
    have hlt : (X : Polynomial k).natDegree < (X ^ p : Polynomial k).natDegree := by
      simpa using (show 1 < p by omega)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hP_monic : P.Monic := by
    have hX_monic : (X ^ p - X : Polynomial k).Monic :=
      monic_X_pow_sub (by simp [show 1 < p by omega])
    apply hX_monic.sub_of_left
    rw [degree_eq_natDegree hX_monic.ne_zero, hX_deg]
    exact degree_C_le.trans_lt (by exact_mod_cast (show 0 < p by omega))
  have hP_deg : P.natDegree = p := by
    change ((X ^ p - X : Polynomial k) - C (b ^ p - b)).natDegree = p
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hX_deg
    · rw [hX_deg, natDegree_C]
      omega
  have hQ_deg : Q.natDegree = p := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C]
    simp [ZMod.card]
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (hsep i j hij))
    · intro j _
      rw [dvd_iff_isRoot, IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, eval_C]
      rw [add_pow_char, hcast j, ← map_pow, ZMod.pow_card]
      ring
  obtain ⟨R, hR⟩ := hdvd
  have hR_deg : R.natDegree = 0 := by
    have h := congr_arg natDegree hR
    rw [hP_deg, natDegree_mul hQ_monic.ne_zero (by
      rintro rfl
      simp at hR
      exact hP_monic.ne_zero hR), hQ_deg] at h
    omega
  rw [natDegree_eq_zero] at hR_deg
  obtain ⟨c, rfl⟩ := hR_deg
  have hc : c = 1 := by
    have h := congr_arg leadingCoeff hR
    rw [hP_monic.leadingCoeff, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul, leadingCoeff_C] at h
    exact h.symm
  rw [hc, C_1, mul_one] at hR
  exact hR

private lemma part2 (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
    (y : ZMod p → R) (r : R)
    (hprod : (∏ j : ZMod p, y j) = r)
    (hnz : ∀ j : ZMod p, y j ≠ 0) (hrnz : r ≠ 0)
    (hr : 1 ≤ v r)
    (hsep : ∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) :
    ∃ j₀ : ZMod p,
      1 ≤ v (y j₀) ∧
      (∀ j : ZMod p, j ≠ j₀ → v (y j) = 0) ∧
      v (y j₀) = v r := by
  have h1_ne : (1 : R) ≠ 0 := by
    intro h1
    apply hrnz
    rw [← mul_one r, h1, mul_zero]
  have hv1 : v 1 = 0 := by
    have h := hmul 1 1 h1_ne h1_ne
    rw [mul_one] at h
    omega
  have hneg1_ne : (-1 : R) ≠ 0 := by
    intro h
    apply h1_ne
    rw [← neg_neg (1 : R), h, neg_zero]
  have hvneg1 : v (-1) = 0 := by
    have h := hmul (-1) (-1) hneg1_ne hneg1_ne
    rw [neg_mul_neg, one_mul, hv1] at h
    omega
  have hvneg : ∀ u : R, u ≠ 0 → v (-u) = v u := by
    intro u hu
    rw [← neg_one_mul, hmul (-1) u hneg1_ne hu, hvneg1, zero_add]
  have hprod_ne : ∀ s : Finset (ZMod p), (∏ j ∈ s, y j) ≠ 0 := by
    intro s hs
    apply hrnz
    rw [← hprod, ← Finset.prod_sdiff (Finset.subset_univ s), hs, mul_zero]
  have hv_prod : ∀ s : Finset (ZMod p), v (∏ j ∈ s, y j) = ∑ j ∈ s, v (y j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [hv1]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, hmul _ _ (hnz a) (hprod_ne s), ih]
  have hv_sum : v r = ∑ j : ZMod p, v (y j) := by
    rw [← hprod]
    exact hv_prod Finset.univ
  have hsum_ne : ∑ j : ZMod p, v (y j) ≠ 0 := by omega
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hj₀_ge : 1 ≤ v (y j₀) := Nat.pos_of_ne_zero hj₀
  have hother : ∀ j : ZMod p, j ≠ j₀ → v (y j) = 0 := by
    intro j hj
    have hmin := hultra (y j₀) (- y j)
    rw [← sub_eq_add_neg, hsep j₀ j hj.symm, hvneg (y j) (hnz j)] at hmin
    omega
  refine ⟨j₀, hj₀_ge, hother, ?_⟩
  rw [hv_sum, Finset.sum_eq_single j₀]
  · intro j _ hj
    exact hother j hj
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

private lemma part3 (k : Type) [Field k] (r : ℕ) (poles : Fin r → k) (mults : Fin r → ℕ)
    (f : Polynomial k) (a : k)
    (_hm_pos : ∀ i : Fin r, 1 ≤ mults i)
    (hpoles : ∀ i : Fin r, a ≠ poles i)
    (hf_nz : f ≠ 0)
    (hf_deg : f.natDegree < ∑ i : Fin r, mults i) :
    let q := asDenom poles mults
    let P := asDiffNum f q a
    P ≠ 0 ∧
    1 ≤ P.rootMultiplicity a ∧
    P.rootMultiplicity a ≤ ∑ i : Fin r, mults i ∧
    (P.rootMultiplicity a = 1 ↔
      f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a ≠ 0) := by
  dsimp only
  set q := asDenom poles mults
  set P := asDiffNum f q a
  have hq_monic : q.Monic :=
    monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (poles i)).pow (mults i))
  have hq_deg : q.natDegree = ∑ i : Fin r, mults i := by
    change (∏ i : Fin r, (X - C (poles i)) ^ mults i).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (poles i)).pow (mults i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hqa_ne : q.eval a ≠ 0 := by
    rw [show q = ∏ i : Fin r, (X - C (poles i)) ^ mults i from rfl, eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hpoles i))
  have hP_deg_le : P.natDegree ≤ ∑ i : Fin r, mults i := by
    change (f * C (q.eval a) - C (f.eval a) * q).natDegree ≤ _
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simp; omega)
    · exact natDegree_mul_le.trans (by simp [hq_deg])
  have hP_ne : P ≠ 0 := by
    change f * C (q.eval a) - C (f.eval a) * q ≠ 0
    by_cases hfa : f.eval a = 0
    · rw [hfa, C_0, zero_mul, sub_zero]
      exact mul_ne_zero hf_nz (C_ne_zero.mpr hqa_ne)
    · intro heq
      have h := congr_arg natDegree (sub_eq_zero.mp heq)
      rw [natDegree_mul hf_nz (C_ne_zero.mpr hqa_ne), natDegree_C, add_zero,
        natDegree_mul (C_ne_zero.mpr hfa) hq_monic.ne_zero, natDegree_C, zero_add, hq_deg] at h
      exact (Nat.ne_of_lt hf_deg) h
  have hP_root : P.IsRoot a := by
    simp [IsRoot, P, asDiffNum, mul_comm]
  have hrm_pos : 1 ≤ P.rootMultiplicity a :=
    (rootMultiplicity_pos hP_ne).mpr hP_root
  have hrm_le : P.rootMultiplicity a ≤ ∑ i : Fin r, mults i := by
    have hdvd := pow_rootMultiplicity_dvd P a
    have hdeg := natDegree_le_of_dvd hdvd hP_ne
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg.trans hP_deg_le
  have hderiv : P.derivative.eval a =
      f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a := by
    simp [P, asDiffNum, derivative_sub, derivative_mul]
  refine ⟨hP_ne, hrm_pos, hrm_le, ?_⟩
  rw [← hderiv]
  constructor
  · intro h1 hder
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hP_root
    have hga : g.eval a = 0 := by
      have h := congr_arg (fun p : Polynomial k => p.derivative.eval a) hg
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h
      rw [hder] at h
      exact h.symm
    have hdvd2 : (X - C a) ^ 2 ∣ P := by
      obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr hga
      refine ⟨h, ?_⟩
      rw [hg, hh]
      ring
    have hle2 : 2 ≤ P.rootMultiplicity a := (le_rootMultiplicity_iff hP_ne).mpr hdvd2
    omega
  · intro hder
    by_contra hne1
    have hle2 : 2 ≤ P.rootMultiplicity a := by omega
    obtain ⟨h, hh⟩ := (le_rootMultiplicity_iff hP_ne).mp hle2
    apply hder
    have he := congr_arg (fun p : Polynomial k => p.derivative.eval a) hh
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self] at he
    rw [he]
    ring

private lemma part4 :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : Polynomial (ZMod p)) (poles : Fin 1 → ZMod p)
      (mults : Fin 1 → ℕ) (a : ZMod p),
      (∀ i : Fin 1, 1 ≤ mults i) ∧
      (∀ i : Fin 1, a ≠ poles i) ∧
      f ≠ 0 ∧
      f.natDegree < ∑ i : Fin 1, mults i ∧
      let q := asDenom poles mults
      let P := asDiffNum f q a
      2 ≤ P.rootMultiplicity a ∧
      ∀ (R : Type) [CommRing R] (v : R → ℕ)
        (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
        (y : ZMod p → R) (r : R),
        (∏ j : ZMod p, y j) = r →
        (∀ j : ZMod p, y j ≠ 0) → r ≠ 0 →
        v r = P.rootMultiplicity a →
        (∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) →
        ∀ j : ZMod p, v (y j) ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, ⟨Nat.prime_two⟩, (X - C (1 : ZMod 2)) ^ 2, fun _ => 0, fun _ => 3, 1, ?_⟩
  have h1_ne : ((X - C (1 : ZMod 2)) ^ 2 : Polynomial (ZMod 2)) ≠ 0 :=
    ((monic_X_sub_C (1 : ZMod 2)).pow 2).ne_zero
  have hdeg : ((X - C (1 : ZMod 2)) ^ 2 : Polynomial (ZMod 2)).natDegree < ∑ _i : Fin 1, 3 := by
    rw [natDegree_pow, natDegree_X_sub_C]
    simp
  have hq : asDenom (fun _ : Fin 1 => (0 : ZMod 2)) (fun _ : Fin 1 => 3) = X ^ 3 := by
    simp [asDenom]
  have hP : asDiffNum ((X - C (1 : ZMod 2)) ^ 2)
      (asDenom (fun _ : Fin 1 => (0 : ZMod 2)) (fun _ : Fin 1 => 3)) 1 =
      (X - C (1 : ZMod 2)) ^ 2 := by
    rw [asDiffNum, hq]
    simp
  have hrm : ((X - C (1 : ZMod 2)) ^ 2).rootMultiplicity 1 = 2 :=
    rootMultiplicity_X_sub_C_pow 1 2
  refine ⟨?_, fun _ => one_ne_zero, h1_ne, hdeg, ?_, ?_⟩
  · intro _
    exact (by decide : 1 ≤ 3)
  · rw [hP, hrm]
  · rw [hP, hrm]
    intro R _ v hmul hultra y r hprod hnz hrnz hvr hsep j
    obtain ⟨j₀, _, hother, hj₀_eq⟩ :=
      part2 2 R v hmul hultra y r hprod hnz hrnz (by omega) hsep
    by_cases hj : j = j₀
    · subst hj
      omega
    · rw [hother j hj]
      omega

private lemma part5 (p : ℕ) [Fact p.Prime] (r : ℕ) (_hr : 1 ≤ r) (mults : Fin r → ℕ)
    (_hm_pos : ∀ i : Fin r, 1 ≤ mults i)
    (hm_ndvd : ∀ i : Fin r, ¬ p ∣ mults i) :
    2 ∣ garciaTwiceGenus p mults ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (v : R → ℕ)
      (_hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
      (t : R) (_ht_nz : t ≠ 0) (_ht_unif : v t = 1) (n : ℕ),
      n < garciaTwiceGenus p mults / 2 →
      t ^ n ≠ 0 ∧ v (t ^ n) = n) := by
  constructor
  · rw [garciaTwiceGenus]
    rcases (Fact.out : p.Prime).eq_two_or_odd with hp2 | hpodd
    · subst hp2
      have hdvd_sum : 2 ∣ ∑ i : Fin r, (mults i + 1) := by
        refine Finset.dvd_sum (fun i _ => ?_)
        have hndvd := hm_ndvd i
        exact ⟨(mults i + 1) / 2, by omega⟩
      obtain ⟨k, hk⟩ := hdvd_sum
      have hdvd_sub : 2 ∣ (∑ i : Fin r, (mults i + 1)) - 2 := by
        rw [hk]
        cases k with
        | zero => simp
        | succ k => exact ⟨k, by omega⟩
      exact dvd_mul_of_dvd_right hdvd_sub _
    · have hdvd_pred : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
      exact dvd_mul_of_dvd_left hdvd_pred _
  · intro R _ _ v hmul t ht_nz ht_unif n hn
    clear hn
    refine ⟨pow_ne_zero n ht_nz, ?_⟩
    have hv1 : v 1 = 0 := by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at h
      omega
    induction n with
    | zero => simp [hv1]
    | succ n ih =>
      rw [pow_succ, hmul (t ^ n) t (pow_ne_zero n ht_nz) ht_nz, ih, ht_unif]

end OMA.S_mo_389208_Proof

theorem OMA.solution : type_of% @OMA.S_mo_389208.main :=
  ⟨OMA.S_mo_389208_Proof.part1,
   OMA.S_mo_389208_Proof.part2,
   OMA.S_mo_389208_Proof.part3,
   OMA.S_mo_389208_Proof.part4,
   OMA.S_mo_389208_Proof.part5⟩
