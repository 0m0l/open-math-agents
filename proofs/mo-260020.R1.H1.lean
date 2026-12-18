import OMAReductions.R_mo_260020_R1

/-!
# Length-level symmetry in finite Coxeter groups

We prove hypothesis `H1` of reduction `mo-260020.R1`: in any finite Coxeter group `W` with
maximum length `N`, the number of elements of length `i` equals the number of elements of length
`N - i` whenever `2 * i < N` (Björner and Brenti, *Combinatorics of Coxeter Groups*,
Proposition 2.3.2).

We construct Tits's geometric representation of the Coxeter system on `B → ℝ`, show that it sends
simple roots of non-descents into the positive cone, deduce faithfulness and the right weak
exchange condition, prove `ℓ(w₀ * w) + ℓ(w) = N` for a maximal-length element `w₀`, and conclude
by left multiplication by `w₀`.
-/

namespace OMA.Proof_mo_260020_R1_H1

open scoped Classical

section GeomRep

variable {B : Type} [Fintype B] (M : CoxeterMatrix B)

private noncomputable def coxA (i j : B) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

private lemma coxA_diag (i : B) : coxA M i i = 1 := by
  simp [coxA, M.diagonal i]

private lemma coxA_symm (i j : B) : coxA M i j = coxA M j i := by
  simp only [coxA, M.symmetric i j]

private noncomputable def coxB (u v : B → ℝ) : ℝ :=
  ∑ a, ∑ b, coxA M a b * u a * v b

private lemma coxB_symm (u v : B → ℝ) : coxB M u v = coxB M v u := by
  unfold coxB
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coxA_symm M b a]
  ring

private lemma coxB_add_right (u v w : B → ℝ) :
    coxB M u (v + w) = coxB M u v + coxB M u w := by
  unfold coxB
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma coxB_sub_right (u v w : B → ℝ) :
    coxB M u (v - w) = coxB M u v - coxB M u w := by
  unfold coxB
  simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma coxB_smul_right (u v : B → ℝ) (c : ℝ) :
    coxB M u (c • v) = c * coxB M u v := by
  unfold coxB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma coxB_add_left (u v w : B → ℝ) :
    coxB M (u + v) w = coxB M u w + coxB M v w := by
  rw [coxB_symm, coxB_add_right, coxB_symm M w u, coxB_symm M w v]

private lemma coxB_sub_left (u v w : B → ℝ) :
    coxB M (u - v) w = coxB M u w - coxB M v w := by
  rw [coxB_symm, coxB_sub_right, coxB_symm M w u, coxB_symm M w v]

private lemma coxB_smul_left (u v : B → ℝ) (c : ℝ) :
    coxB M (c • u) v = c * coxB M u v := by
  rw [coxB_symm, coxB_smul_right, coxB_symm M v u]

private lemma coxB_single_left (i : B) (v : B → ℝ) :
    coxB M (Pi.single i (1 : ℝ)) v = ∑ b, coxA M i b * v b := by
  unfold coxB
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Pi.single_eq_of_ne ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma coxB_single_single (i j : B) :
    coxB M (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = coxA M i j := by
  rw [coxB_single_left, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private noncomputable def coxRefl (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * coxB M (Pi.single i (1 : ℝ)) v) • Pi.single i (1 : ℝ)
  map_add' u v := by
    rw [coxB_add_right]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c v := by
    rw [coxB_smul_right]
    ext k
    simp only [RingHom.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma coxRefl_apply (i : B) (v : B → ℝ) :
    coxRefl M i v = v - (2 * coxB M (Pi.single i (1 : ℝ)) v) • Pi.single i (1 : ℝ) := rfl

private lemma coxRefl_apply_ne (i k : B) (hk : k ≠ i) (v : B → ℝ) :
    coxRefl M i v k = v k := by
  simp [coxRefl_apply, Pi.single_eq_of_ne hk]

private lemma coxRefl_single_self (i : B) :
    coxRefl M i (Pi.single i (1 : ℝ)) = -(Pi.single i (1 : ℝ)) := by
  rw [coxRefl_apply, coxB_single_single, coxA_diag]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private lemma coxRefl_single (i j : B) :
    coxRefl M i (Pi.single j (1 : ℝ)) =
      Pi.single j (1 : ℝ) - (2 * coxA M i j) • Pi.single i (1 : ℝ) := by
  rw [coxRefl_apply, coxB_single_single]

private lemma coxRefl_mul_self (i : B) : coxRefl M i * coxRefl M i = 1 := by
  apply LinearMap.ext
  intro v
  ext k
  simp only [Module.End.mul_apply, Module.End.one_apply, coxRefl_apply]
  rw [coxB_sub_right, coxB_smul_right, coxB_single_single, coxA_diag]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coxB_coxRefl (i : B) (u v : B → ℝ) :
    coxB M (coxRefl M i u) (coxRefl M i v) = coxB M u v := by
  simp only [coxRefl_apply]
  rw [coxB_sub_left, coxB_sub_right, coxB_sub_right,
    coxB_smul_left, coxB_smul_left, coxB_smul_right, coxB_smul_right,
    coxB_single_single, coxA_diag, coxB_symm M u (Pi.single i 1)]
  ring

private lemma two_cos_mul_sin_sub (θ x : ℝ) :
    2 * Real.cos θ * Real.sin x - Real.sin (x - θ) = Real.sin (x + θ) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma coxRefl_dihedral_step (i j : B) (θ a b : ℝ)
    (hA : coxA M i j = -Real.cos θ) :
    coxRefl M j (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) =
      a • Pi.single i (1 : ℝ) + (2 * Real.cos θ * a - b) • Pi.single j (1 : ℝ) ∧
    coxRefl M i (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) =
      (2 * Real.cos θ * b - a) • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  have hA' : coxA M j i = -Real.cos θ := by rw [coxA_symm, hA]
  constructor
  · rw [map_add, map_smul, map_smul, coxRefl_single, coxRefl_single_self, hA']
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · rw [map_add, map_smul, map_smul, coxRefl_single_self, coxRefl_single, hA]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring

private lemma coxRefl_pow_single_left (i j : B) (θ : ℝ) (hsin : Real.sin θ ≠ 0)
    (hA : coxA M i j = -Real.cos θ) (k : ℕ) :
    ((coxRefl M i * coxRefl M j) ^ k) (Pi.single i (1 : ℝ)) =
      (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single i (1 : ℝ) +
      (Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single j (1 : ℝ) := by
  induction k with
  | zero =>
    simp [hsin]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
    rw [(coxRefl_dihedral_step M i j θ _ _ hA).1, (coxRefl_dihedral_step M i j θ _ _ hA).2]
    have hc1 :
        2 * Real.cos θ * (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) -
          Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ =
        Real.sin (((2 * (k + 1) : ℕ) : ℝ) * θ) / Real.sin θ := by
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      have := two_cos_mul_sin_sub θ (((2 * k + 1 : ℕ) : ℝ) * θ)
      have ha : ((2 * k + 1 : ℕ) : ℝ) * θ - θ = ((2 * k : ℕ) : ℝ) * θ := by push_cast; ring
      have hb : ((2 * k + 1 : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) : ℕ) : ℝ) * θ := by
        push_cast; ring
      rw [ha, hb] at this
      exact this
    rw [hc1]
    have hc2 :
        2 * Real.cos θ * (Real.sin (((2 * (k + 1) : ℕ) : ℝ) * θ) / Real.sin θ) -
          Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) / Real.sin θ =
        Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) / Real.sin θ := by
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      have := two_cos_mul_sin_sub θ (((2 * (k + 1) : ℕ) : ℝ) * θ)
      have ha : ((2 * (k + 1) : ℕ) : ℝ) * θ - θ = ((2 * k + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have hb : ((2 * (k + 1) : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      rw [ha, hb] at this
      exact this
    rw [hc2]

private lemma coxRefl_pow_single_right (i j : B) (θ : ℝ) (hsin : Real.sin θ ≠ 0)
    (hA : coxA M i j = -Real.cos θ) (k : ℕ) :
    ((coxRefl M i * coxRefl M j) ^ k) (Pi.single j (1 : ℝ)) =
      (-(Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ)) • Pi.single i (1 : ℝ) +
      (Real.sin ((1 - (2 * k : ℝ)) * θ) / Real.sin θ) • Pi.single j (1 : ℝ) := by
  induction k with
  | zero =>
    simp [hsin]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
    rw [(coxRefl_dihedral_step M i j θ _ _ hA).1, (coxRefl_dihedral_step M i j θ _ _ hA).2]
    have hc1 :
        2 * Real.cos θ * (-(Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ)) -
          Real.sin ((1 - (2 * k : ℝ)) * θ) / Real.sin θ =
        Real.sin ((1 - (2 * ((k + 1 : ℕ) : ℝ))) * θ) / Real.sin θ := by
      field_simp [hsin]
      have := two_cos_mul_sin_sub θ (((2 * k : ℕ) : ℝ) * θ)
      have ha : Real.sin (θ * (1 - (2 * k : ℝ))) = -Real.sin (((2 * k : ℕ) : ℝ) * θ - θ) := by
        rw [← Real.sin_neg]
        congr 1
        push_cast; ring
      have hb : Real.sin (θ * (1 - 2 * ((k + 1 : ℕ) : ℝ))) =
          -Real.sin (((2 * k : ℕ) : ℝ) * θ + θ) := by
        rw [← Real.sin_neg]
        congr 1
        push_cast; ring
      rw [ha, hb]
      linarith
    rw [hc1]
    have hc2 :
        2 * Real.cos θ * (Real.sin ((1 - (2 * ((k + 1 : ℕ) : ℝ))) * θ) / Real.sin θ) -
          -(Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ) =
        -(Real.sin (((2 * (k + 1) : ℕ) : ℝ) * θ) / Real.sin θ) := by
      rw [sub_neg_eq_add, ← mul_div_assoc, ← add_div, ← neg_div]
      congr 1
      have := two_cos_mul_sin_sub θ (((2 * k + 1 : ℕ) : ℝ) * θ)
      have ha : Real.sin ((1 - (2 * ((k + 1 : ℕ) : ℝ))) * θ) =
          -Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) := by
        rw [← Real.sin_neg]
        congr 1
        push_cast; ring
      have hb : ((2 * k + 1 : ℕ) : ℝ) * θ - θ = ((2 * k : ℕ) : ℝ) * θ := by push_cast; ring
      have hc : ((2 * k + 1 : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) : ℕ) : ℝ) * θ := by
        push_cast; ring
      rw [hb, hc] at this
      rw [ha]
      linarith
    rw [hc2]

private lemma coxRefl_isLiftable : M.IsLiftable (coxRefl M) := by
  intro i j
  by_cases hm0 : M i j = 0
  · simp [hm0]
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, coxRefl_mul_self]
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  set m : ℕ := M i j
  set θ : ℝ := Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hA : coxA M i j = -Real.cos θ := by simp [coxA, hm0, θ, m]
  have hA' : coxA M j i = -Real.cos θ := by rw [coxA_symm, hA]
  have h_ei : ((coxRefl M i * coxRefl M j) ^ m) (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
    rw [coxRefl_pow_single_left M i j θ hsin_ne hA m]
    have h2m : ((2 * m : ℕ) : ℝ) * θ = 2 * Real.pi := by
      simp only [θ]
      push_cast
      field_simp [hm_pos.ne']
    have h2m1 : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + 2 * Real.pi := by
      have : ((2 * m + 1 : ℕ) : ℝ) * θ = ((2 * m : ℕ) : ℝ) * θ + θ := by push_cast; ring
      rw [this, h2m]
      ring
    rw [h2m, h2m1, Real.sin_two_pi, Real.sin_add_two_pi]
    simp [hsin_ne]
  have h_ej : ((coxRefl M i * coxRefl M j) ^ m) (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    rw [coxRefl_pow_single_right M i j θ hsin_ne hA m]
    have h2m : ((2 * m : ℕ) : ℝ) * θ = 2 * Real.pi := by
      simp only [θ]
      push_cast
      field_simp [hm_pos.ne']
    have h12m : (1 - (2 * m : ℝ)) * θ = θ - 2 * Real.pi := by
      have : (1 - (2 * m : ℝ)) * θ = θ - ((2 * m : ℕ) : ℝ) * θ := by push_cast; ring
      rw [this, h2m]
    rw [h2m, h12m, Real.sin_two_pi, Real.sin_sub_two_pi]
    simp [hsin_ne]
  apply LinearMap.ext
  intro v
  simp only [Module.End.one_apply]
  set a : ℝ := coxB M (Pi.single i (1 : ℝ)) v
  set b : ℝ := coxB M (Pi.single j (1 : ℝ)) v
  set ci : ℝ := (a + b * Real.cos θ) / (Real.sin θ) ^ 2
  set cj : ℝ := (b + a * Real.cos θ) / (Real.sin θ) ^ 2
  set w : B → ℝ := v - ci • Pi.single i (1 : ℝ) - cj • Pi.single j (1 : ℝ)
  have hsin2 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsin2_ne : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
  have hBi : coxB M (Pi.single i (1 : ℝ)) w = 0 := by
    simp only [w]
    rw [coxB_sub_right, coxB_sub_right, coxB_smul_right, coxB_smul_right,
      coxB_single_single, coxB_single_single, coxA_diag, hA]
    dsimp only [a, ci, cj]
    field_simp [hsin2_ne]
    rw [hsin2]
    ring
  have hBj : coxB M (Pi.single j (1 : ℝ)) w = 0 := by
    simp only [w]
    rw [coxB_sub_right, coxB_sub_right, coxB_smul_right, coxB_smul_right,
      coxB_single_single, coxB_single_single, coxA_diag, hA']
    dsimp only [b, ci, cj]
    field_simp [hsin2_ne]
    rw [hsin2]
    ring
  have hfix_i : coxRefl M i w = w := by
    rw [coxRefl_apply, hBi]; simp
  have hfix_j : coxRefl M j w = w := by
    rw [coxRefl_apply, hBj]; simp
  have hfix_pow : ∀ n : ℕ, ((coxRefl M i * coxRefl M j) ^ n) w = w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, hfix_j, hfix_i]
  have hv : v = w + ci • Pi.single i (1 : ℝ) + cj • Pi.single j (1 : ℝ) := by
    ext x; simp [w]; ring
  have htotal : ((coxRefl M i * coxRefl M j) ^ m) v = v := by
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, hfix_pow m, h_ei, h_ej, ← hv]
  exact htotal

end GeomRep

section Exchange

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def geomRep : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨coxRefl M, coxRefl_isLiftable M⟩

private lemma geomRep_simple (i : B) : geomRep cs (cs.simple i) = coxRefl M i :=
  cs.lift_apply_simple (coxRefl_isLiftable M) i

private lemma coxB_geomRep (w : W) (u v : B → ℝ) :
    coxB M (geomRep cs w u) (geomRep cs w v) = coxB M u v := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, geomRep_simple, coxB_coxRefl, ih]

private def IsPos (v : B → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ b, 0 ≤ v b

private lemma isPos_single (i : B) : IsPos (Pi.single i (1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h i
    simp at this
  · intro b
    by_cases h : b = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

private lemma isPos_linear_comb {u v : B → ℝ} (hu : IsPos u) (hv : IsPos v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPos (a • u + b • v) := by
  refine ⟨?_, ?_⟩
  · intro h0
    rcases hab with ha' | hb'
    · apply hu.1
      ext k
      have hk := congrFun h0 k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
      have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
      have h3 : a * u k = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left ha'.ne'
    · apply hv.1
      ext k
      have hk := congrFun h0 k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
      have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
      have h3 : b * v k = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left hb'.ne'
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu.2 k)) (mul_nonneg hb (hv.2 k))

private lemma alternatingWord_suffix (i j : B) (d m : ℕ) :
    ∃ pref : List B, pref.length = d ∧
      CoxeterSystem.alternatingWord i j (d + m) = pref ++ CoxeterSystem.alternatingWord i j m := by
  induction d with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ d ih =>
    obtain ⟨pref, hlen, heq⟩ := ih
    refine ⟨(if Even (d + m) then j else i) :: pref, by simp [hlen], ?_⟩
    rw [show d + 1 + m = (d + m) + 1 by omega, CoxeterSystem.alternatingWord_succ', heq]
    rfl

private lemma exists_altWord_drop (w : W) (i j : B) (hj : cs.IsRightDescent w j) :
    ∃ r u, 1 ≤ r ∧ w = u * cs.wordProd (CoxeterSystem.alternatingWord i j r) ∧
      cs.length u + r = cs.length w ∧ ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w i j with
  | h n ih =>
    let w' := w * cs.simple j
    have hw'_len : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hj
    have hw_eq : w = w' * cs.simple j := by simp [w', mul_assoc]
    have hnotj : ¬ cs.IsRightDescent w' j := by
      have := cs.isRightDescent_iff_not_isRightDescent_mul (w := w) (i := j)
      exact this.mp hj
    by_cases hi : cs.IsRightDescent w' i
    · obtain ⟨r, u, hr1, hw'u, hlen, hnj, hni⟩ :=
        ih (cs.length w') (by omega) w' j i hi rfl
      refine ⟨r + 1, u, by omega, ?_, by omega, hni, hnj⟩
      rw [hw_eq, hw'u, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, mul_assoc]
    · refine ⟨1, w', le_rfl, ?_, by omega, hi, hnotj⟩
      simp [CoxeterSystem.alternatingWord, hw_eq]

private lemma geomRep_alternatingWord_single_zero (i j : B) (hM : M i j = 0) (r : ℕ) :
    geomRep cs (cs.wordProd (CoxeterSystem.alternatingWord i j r)) (Pi.single i (1 : ℝ)) =
      ((if Even r then (r + 1 : ℕ) else r : ℕ) : ℝ) • Pi.single i (1 : ℝ) +
      ((if Even r then r else (r + 1 : ℕ) : ℕ) : ℝ) • Pi.single j (1 : ℝ) := by
  have hA : coxA M i j = -Real.cos 0 := by simp [coxA, hM]
  induction r with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ r ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, map_mul, Module.End.mul_apply,
      geomRep_simple, ih]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by simp [hr, parity_simps]
      simp only [hr, hr1, ↓reduceIte]
      rw [(coxRefl_dihedral_step M i j 0 _ _ hA).1]
      congr 1
      congr 1
      simp only [Real.cos_zero]
      push_cast; ring
    · have hr1 : Even (r + 1) := by
        rw [Nat.even_add_one]
        exact hr
      simp only [hr, hr1, ↓reduceIte]
      rw [(coxRefl_dihedral_step M i j 0 _ _ hA).2]
      congr 1
      congr 1
      simp only [Real.cos_zero]
      push_cast; ring

private lemma geomRep_alternatingWord_single_pos (i j : B) (hM : M i j ≠ 0) (hij : i ≠ j)
    (r : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    geomRep cs (cs.wordProd (CoxeterSystem.alternatingWord i j r)) (Pi.single i (1 : ℝ)) =
      (Real.sin (((if Even r then r + 1 else r : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single i (1 : ℝ) +
      (Real.sin (((if Even r then r else r + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Pi.single j (1 : ℝ) := by
  intro θ
  have hm2 : 2 ≤ M i j := by
    have := M.off_diagonal i j hij
    omega
  have hm_pos : (0 : ℝ) < (M i j : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have : (1 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 1 < M i j)
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hA : coxA M i j = -Real.cos θ := by simp [coxA, hM, θ]
  induction r with
  | zero =>
    simp [CoxeterSystem.alternatingWord, hsin_ne]
  | succ r ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, map_mul, Module.End.mul_apply,
      geomRep_simple, ih]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by simp [hr, parity_simps]
      simp only [hr, hr1, ↓reduceIte]
      rw [(coxRefl_dihedral_step M i j θ _ _ hA).1]
      congr 1
      congr 1
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      have := two_cos_mul_sin_sub θ (((r + 1 : ℕ) : ℝ) * θ)
      have ha : ((r + 1 : ℕ) : ℝ) * θ - θ = (r : ℝ) * θ := by push_cast; ring
      have hb : ((r + 1 : ℕ) : ℝ) * θ + θ = ((r + 1 + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [ha, hb] at this
      exact this
    · have hr1 : Even (r + 1) := by
        rw [Nat.even_add_one]
        exact hr
      simp only [hr, hr1, ↓reduceIte]
      rw [(coxRefl_dihedral_step M i j θ _ _ hA).2]
      congr 1
      congr 1
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      have := two_cos_mul_sin_sub θ (((r + 1 : ℕ) : ℝ) * θ)
      have ha : ((r + 1 : ℕ) : ℝ) * θ - θ = (r : ℝ) * θ := by push_cast; ring
      have hb : ((r + 1 : ℕ) : ℝ) * θ + θ = ((r + 1 + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [ha, hb] at this
      exact this

private lemma geomRep_pos_of_not_isRightDescent (w : W) (i : B)
    (hi : ¬ cs.IsRightDescent w i) :
    IsPos (geomRep cs w (Pi.single i (1 : ℝ))) := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w i with
  | h n ih =>
    by_cases hw1 : w = 1
    · subst hw1
      simpa using isPos_single i
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
    have hij : i ≠ j := by
      intro h; subst h; exact hi hj
    obtain ⟨r, u, hr1, hwu, hlen, hui, huj⟩ := exists_altWord_drop cs w i j hj
    have hu_lt : cs.length u < n := by omega
    have hpos_i : IsPos (geomRep cs u (Pi.single i (1 : ℝ))) :=
      ih (cs.length u) hu_lt u i hui rfl
    have hpos_j : IsPos (geomRep cs u (Pi.single j (1 : ℝ))) :=
      ih (cs.length u) hu_lt u j huj rfl
    rw [hwu, map_mul, Module.End.mul_apply]
    by_cases hM0 : M i j = 0
    · rw [geomRep_alternatingWord_single_zero cs i j hM0 r, map_add, map_smul, map_smul]
      refine isPos_linear_comb hpos_i hpos_j (by positivity) (by positivity) ?_
      left
      by_cases hr : Even r
      · simp only [hr, ↓reduceIte]; positivity
      · simp only [hr, ↓reduceIte]; exact_mod_cast (by omega : 0 < r)
    · have hr_lt : r < M i j := by
        by_contra hge
        have hge' : M i j ≤ r := Nat.le_of_not_lt hge
        set m := M i j
        have hm1 : 1 ≤ m := by omega
        obtain ⟨pref, hplen, hpref⟩ := alternatingWord_suffix i j (r - m) m
        have hrm : r - m + m = r := Nat.sub_add_cancel hge'
        rw [hrm] at hpref
        have hbraid : cs.wordProd (CoxeterSystem.alternatingWord i j m) =
            cs.wordProd (CoxeterSystem.alternatingWord j i m) := by
          simpa [CoxeterSystem.braidWord, m, M.symmetric i j] using cs.wordProd_braidWord_eq i j
        have hmsucc : CoxeterSystem.alternatingWord j i m =
            (CoxeterSystem.alternatingWord i j (m - 1)).concat i := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, CoxeterSystem.alternatingWord_succ]
        have hws : w * cs.simple i =
            u * cs.wordProd (pref ++ CoxeterSystem.alternatingWord i j (m - 1)) := by
          rw [hwu, hpref, cs.wordProd_append, hbraid, hmsucc, cs.wordProd_concat,
            cs.wordProd_append]
          simp [mul_assoc]
        have hlen_ws : cs.length (w * cs.simple i) < cs.length w := by
          calc
            cs.length (w * cs.simple i)
              = cs.length (u * cs.wordProd (pref ++ CoxeterSystem.alternatingWord i j (m - 1))) :=
                congrArg cs.length hws
            _ ≤ cs.length u +
                cs.length (cs.wordProd (pref ++ CoxeterSystem.alternatingWord i j (m - 1))) :=
                cs.length_mul_le _ _
            _ ≤ cs.length u + (pref ++ CoxeterSystem.alternatingWord i j (m - 1)).length :=
                Nat.add_le_add_left (cs.length_wordProd_le _) _
            _ = cs.length u + (r - 1) := by
                simp only [List.length_append, hplen, CoxeterSystem.length_alternatingWord]
                omega
            _ < cs.length w := by omega
        exact hi hlen_ws
      rw [geomRep_alternatingWord_single_pos cs i j hM0 hij r, map_add, map_smul, map_smul]
      set θ := Real.pi / (M i j : ℝ)
      have hm2 : 2 ≤ M i j := by
        have := M.off_diagonal i j hij
        omega
      have hm_pos : (0 : ℝ) < (M i j : ℝ) := by positivity
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
      have hθ_lt : θ < Real.pi := by
        rw [div_lt_iff₀ hm_pos]
        have : (1 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 1 < M i j)
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hrθ_pos : 0 < (r : ℝ) * θ := mul_pos (by exact_mod_cast (by omega : 0 < r)) hθ_pos
      have hrθ_lt : (r : ℝ) * θ < Real.pi := by
        simp only [θ]
        rw [mul_div_assoc', div_lt_iff₀ hm_pos]
        have : (r : ℝ) < (M i j : ℝ) := by exact_mod_cast hr_lt
        nlinarith [Real.pi_pos]
      have hr1θ_le : ((r + 1 : ℕ) : ℝ) * θ ≤ Real.pi := by
        simp only [θ]
        rw [mul_div_assoc', div_le_iff₀ hm_pos]
        have : ((r + 1 : ℕ) : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ M i j)
        nlinarith [Real.pi_pos]
      have hsin_r : 0 < Real.sin ((r : ℝ) * θ) :=
        Real.sin_pos_of_pos_of_lt_pi hrθ_pos hrθ_lt
      have hsin_r1 : 0 ≤ Real.sin (((r + 1 : ℕ) : ℝ) * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hr1θ_le
      by_cases hr : Even r
      · simp only [hr, ↓reduceIte]
        exact isPos_linear_comb hpos_i hpos_j (div_nonneg hsin_r1 hsin_pos.le)
          (div_nonneg hsin_r.le hsin_pos.le) (Or.inr (div_pos hsin_r hsin_pos))
      · simp only [hr, ↓reduceIte]
        exact isPos_linear_comb hpos_i hpos_j (div_nonneg hsin_r.le hsin_pos.le)
          (div_nonneg hsin_r1 hsin_pos.le) (Or.inl (div_pos hsin_r hsin_pos))

private lemma geomRep_neg_of_isRightDescent (w : W) (i : B)
    (hi : cs.IsRightDescent w i) :
    IsPos (-(geomRep cs w (Pi.single i (1 : ℝ)))) := by
  have hnot : ¬ cs.IsRightDescent (w * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul (w := w) (i := i)).mp hi
  have hpos := geomRep_pos_of_not_isRightDescent cs (w * cs.simple i) i hnot
  have heq : -(geomRep cs w (Pi.single i (1 : ℝ))) =
      geomRep cs (w * cs.simple i) (Pi.single i (1 : ℝ)) := by
    rw [map_mul, Module.End.mul_apply, geomRep_simple, coxRefl_single_self, map_neg]
  rwa [heq]

private lemma geomRep_injective : Function.Injective (geomRep cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hneg := geomRep_neg_of_isRightDescent cs w i hi
  rw [hw, Module.End.one_apply] at hneg
  have h1 := hneg.2 i
  simp at h1
  linarith

private lemma weak_exchange_right (ω : List B) (i : B)
    (hi : cs.IsRightDescent (cs.wordProd ω) i) :
    ∃ j < ω.length, cs.wordProd ω * cs.simple i = cs.wordProd (ω.eraseIdx j) := by
  let v : ℕ → (B → ℝ) := fun t => geomRep cs (cs.wordProd (ω.drop t)) (Pi.single i (1 : ℝ))
  have hv0 : IsPos (-(v 0)) := by
    simpa [v] using geomRep_neg_of_isRightDescent cs (cs.wordProd ω) i hi
  have hvk : IsPos (v ω.length) := by
    simpa [v] using isPos_single i
  have hv_dich : ∀ t, IsPos (v t) ∨ IsPos (-(v t)) := by
    intro t
    by_cases ht : cs.IsRightDescent (cs.wordProd (ω.drop t)) i
    · exact Or.inr (geomRep_neg_of_isRightDescent cs _ i ht)
    · exact Or.inl (geomRep_pos_of_not_isRightDescent cs _ i ht)
  have hex : ∃ j < ω.length, IsPos (-(v j)) ∧ IsPos (v (j + 1)) := by
    have hstep : ∀ m ≤ ω.length, IsPos (-(v 0)) → IsPos (v m) →
        ∃ j < m, IsPos (-(v j)) ∧ IsPos (v (j + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _ h0 h1
        exfalso
        apply h1.1
        ext k
        have ha := h1.2 k
        have hb := h0.2 k
        simp only [Pi.neg_apply, Pi.zero_apply] at hb ⊢
        linarith
      | succ m ih =>
        intro hm h0 hm1
        rcases hv_dich m with hpos | hneg
        · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) h0 hpos
          exact ⟨j, by omega, h1, h2⟩
        · exact ⟨m, by omega, hneg, hm1⟩
    exact hstep ω.length le_rfl hv0 hvk
  obtain ⟨j, hj, hvj_neg, hvj1_pos⟩ := hex
  set b : B := ω[j]
  set y : W := cs.wordProd (ω.drop (j + 1))
  have hdrop : ω.drop j = b :: ω.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hvj_eq : v j = coxRefl M b (v (j + 1)) := by
    change geomRep cs (cs.wordProd (ω.drop j)) (Pi.single i 1) = _
    rw [hdrop, cs.wordProd_cons, map_mul, Module.End.mul_apply, geomRep_simple]
  have hzero_off : ∀ c, c ≠ b → v (j + 1) c = 0 := by
    intro c hc
    have hpos_c : 0 ≤ v (j + 1) c := hvj1_pos.2 c
    have hneg_c : v j c ≤ 0 := by
      have := hvj_neg.2 c
      simp only [Pi.neg_apply] at this
      linarith
    rw [hvj_eq, coxRefl_apply_ne M b c hc] at hneg_c
    linarith
  set lam : ℝ := v (j + 1) b
  have hvj1_eq : v (j + 1) = lam • Pi.single b (1 : ℝ) := by
    ext c
    by_cases hc : c = b
    · subst hc; simp [lam]
    · simp [hzero_off c hc, Pi.single_eq_of_ne hc]
  have hlam_pos : 0 < lam := by
    have hge : 0 ≤ lam := hvj1_pos.2 b
    refine lt_of_le_of_ne hge ?_
    intro h0
    apply hvj1_pos.1
    rw [hvj1_eq, ← h0, zero_smul]
  have hlam_sq : lam ^ 2 = 1 := by
    have h1 : coxB M (v (j + 1)) (v (j + 1)) = 1 := by
      change coxB M (geomRep cs y (Pi.single i 1)) (geomRep cs y (Pi.single i 1)) = 1
      rw [coxB_geomRep, coxB_single_single, coxA_diag]
    rw [hvj1_eq, coxB_smul_left, coxB_smul_right, coxB_single_single, coxA_diag] at h1
    nlinarith
  have hlam_one : lam = 1 := by nlinarith
  have hy_single : geomRep cs y (Pi.single i (1 : ℝ)) = Pi.single b (1 : ℝ) := by
    change v (j + 1) = _
    rw [hvj1_eq, hlam_one, one_smul]
  have hconj : geomRep cs (y * cs.simple i * y⁻¹) = geomRep cs (cs.simple b) := by
    apply LinearMap.ext
    intro x
    have hact : geomRep cs (y * cs.simple i * y⁻¹) x =
        geomRep cs y (coxRefl M i (geomRep cs y⁻¹ x)) := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, geomRep_simple]
    rw [hact, geomRep_simple, coxRefl_apply, coxRefl_apply, map_sub, map_smul, hy_single]
    have hinv : geomRep cs y (geomRep cs y⁻¹ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hB : coxB M (Pi.single i (1 : ℝ)) (geomRep cs y⁻¹ x) =
        coxB M (Pi.single b (1 : ℝ)) x := by
      rw [← coxB_geomRep cs y, hy_single, hinv]
    rw [hinv, hB]
  have hcomm : cs.simple b * y = y * cs.simple i := by
    have h1 : y * cs.simple i * y⁻¹ = cs.simple b := geomRep_injective cs hconj
    calc
      cs.simple b * y = (y * cs.simple i * y⁻¹) * y := by rw [h1]
      _ = y * cs.simple i := by group
  refine ⟨j, hj, ?_⟩
  rw [List.eraseIdx_eq_take_drop_succ, cs.wordProd_append]
  have hsplit : ω = ω.take j ++ (b :: ω.drop (j + 1)) := by
    rw [← hdrop, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [cs.wordProd_append, cs.wordProd_cons]
  change cs.wordProd (ω.take j) * (cs.simple b * y) * cs.simple i =
    cs.wordProd (ω.take j) * y
  rw [hcomm]
  simp [mul_assoc]

private lemma longest_mul_length [Fintype W] (w₀ : W)
    (hw₀ : ∀ w : W, cs.length w ≤ cs.length w₀) (w : W) :
    cs.length (w₀ * w) + cs.length w = cs.length w₀ := by
  have hdesc : ∀ i : B, cs.IsRightDescent w₀ i := by
    intro i
    exact lt_of_le_of_ne (hw₀ (w₀ * cs.simple i)) (cs.length_mul_simple_ne w₀ i)
  induction hk : cs.length w generalizing w with
  | zero =>
    have hw1 : w = 1 := cs.length_eq_zero_iff.mp hk
    subst hw1
    simp
  | succ k ih =>
    have hw1 : w ≠ 1 := by
      intro h; subst h; simp at hk
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    set v : W := cs.simple i * w
    have hv_len : cs.length v = k := by
      have := cs.isLeftDescent_iff.mp hi
      dsimp only [v]
      omega
    have hw_eq : w = cs.simple i * v := by simp [v, ← mul_assoc]
    have hih : cs.length (w₀ * v) + k = cs.length w₀ := by
      simpa [hv_len] using ih v hv_len
    obtain ⟨ω₁, hω₁_red, hω₁_prod⟩ := cs.exists_isReduced (w₀ * v)
    obtain ⟨ω₂, hω₂_red, hω₂_prod⟩ := cs.exists_isReduced v⁻¹
    have hω₁_len : ω₁.length = cs.length (w₀ * v) := by
      rw [← hω₁_red.eq, ← hω₁_prod]
    have hω₂_len : ω₂.length = k := by
      rw [← hω₂_red.eq, ← hω₂_prod, cs.length_inv, hv_len]
    have hprod : cs.wordProd (ω₁ ++ ω₂) = w₀ := by
      rw [cs.wordProd_append, ← hω₁_prod, ← hω₂_prod]
      group
    obtain ⟨j, hj, hex⟩ := weak_exchange_right cs (ω₁ ++ ω₂) i (by rw [hprod]; exact hdesc i)
    rw [hprod] at hex
    by_cases hj1 : j < ω₁.length
    · have herase : (ω₁ ++ ω₂).eraseIdx j = ω₁.eraseIdx j ++ ω₂ :=
        List.eraseIdx_append_of_lt_length hj1 ω₂
      rw [herase, cs.wordProd_append, ← hω₂_prod] at hex
      have hww : w₀ * w = cs.wordProd (ω₁.eraseIdx j) := by
        calc
          w₀ * w = (w₀ * cs.simple i) * v := by rw [hw_eq, mul_assoc]
          _ = (cs.wordProd (ω₁.eraseIdx j) * v⁻¹) * v := by rw [hex]
          _ = cs.wordProd (ω₁.eraseIdx j) := by group
      have hle1 : cs.length (w₀ * w) ≤ cs.length (w₀ * v) - 1 := by
        calc
          cs.length (w₀ * w) = cs.length (cs.wordProd (ω₁.eraseIdx j)) := congrArg cs.length hww
          _ ≤ (ω₁.eraseIdx j).length := cs.length_wordProd_le _
          _ = ω₁.length - 1 := List.length_eraseIdx_of_lt hj1
          _ = cs.length (w₀ * v) - 1 := by rw [hω₁_len]
      have hpos : 1 ≤ cs.length (w₀ * v) := by omega
      have hle : cs.length (w₀ * w) + cs.length w ≤ cs.length w₀ := by omega
      have hge : cs.length w₀ ≤ cs.length (w₀ * w) + cs.length w := by
        simpa [mul_assoc, cs.length_inv] using cs.length_mul_le (w₀ * w) w⁻¹
      omega
    · exfalso
      have hj1' : ω₁.length ≤ j := Nat.le_of_not_lt hj1
      have herase : (ω₁ ++ ω₂).eraseIdx j = ω₁ ++ ω₂.eraseIdx (j - ω₁.length) :=
        List.eraseIdx_append_of_length_le hj1' ω₂
      rw [herase, cs.wordProd_append, ← hω₁_prod] at hex
      have hcancel : v⁻¹ * cs.simple i = cs.wordProd (ω₂.eraseIdx (j - ω₁.length)) := by
        have h1 : w₀ * (cs.simple i) = w₀ * (v * cs.wordProd (ω₂.eraseIdx (j - ω₁.length))) := by
          simpa [mul_assoc] using hex
        have h2 := mul_left_cancel h1
        calc
          v⁻¹ * cs.simple i = v⁻¹ * (v * cs.wordProd (ω₂.eraseIdx (j - ω₁.length))) := by rw [h2]
          _ = cs.wordProd (ω₂.eraseIdx (j - ω₁.length)) := by group
      have hj2 : j - ω₁.length < ω₂.length := by
        rw [List.length_append] at hj
        omega
      have hlen_lhs : cs.length (v⁻¹ * cs.simple i) = k + 1 := by
        have : (v⁻¹ * cs.simple i)⁻¹ = w := by
          rw [mul_inv_rev, inv_inv, cs.inv_simple, hw_eq]
        rw [← cs.length_inv, this, hk]
      have hlen_rhs : cs.length (cs.wordProd (ω₂.eraseIdx (j - ω₁.length))) ≤ k - 1 := by
        calc
          cs.length (cs.wordProd (ω₂.eraseIdx (j - ω₁.length)))
            ≤ (ω₂.eraseIdx (j - ω₁.length)).length := cs.length_wordProd_le _
          _ = ω₂.length - 1 := List.length_eraseIdx_of_lt hj2
          _ = k - 1 := by rw [hω₂_len]
      rw [hcancel] at hlen_lhs
      omega

end Exchange

end OMA.Proof_mo_260020_R1_H1

theorem OMA.solution : OMA.R_mo_260020_R1.H1 := by
  intro B W _ _ _ M cs i hi
  let N := Finset.univ.sup cs.length
  obtain ⟨w₀, _, hw₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty cs.length
  have hw₀_max : ∀ w : W, cs.length w ≤ cs.length w₀ := by
    intro w
    rw [← hw₀_eq]
    exact Finset.le_sup (f := cs.length) (Finset.mem_univ w)
  have hmul : ∀ w : W, cs.length (w₀ * w) = N - cs.length w := by
    intro w
    have h := OMA.Proof_mo_260020_R1_H1.longest_mul_length cs w₀ hw₀_max w
    change cs.length (w₀ * w) = Finset.univ.sup cs.length - cs.length w
    omega
  let f : {w : W // cs.length w = i} → {w : W // cs.length w = N - i} :=
    fun x => ⟨w₀ * x.1, by rw [hmul, x.2]⟩
  let g : {w : W // cs.length w = N - i} → {w : W // cs.length w = i} :=
    fun x => ⟨w₀ * x.1, by rw [hmul, x.2]; dsimp [N] at *; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  exact le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg)
