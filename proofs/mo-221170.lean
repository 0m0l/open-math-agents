import OMAStatements.S_mo_221170

open Polynomial

namespace OMAProof

noncomputable def F (m : ℕ) : ℤ[X] := C 5 * X ^ (2 * m) - C 6 * X ^ m + C 5

lemma F_coeff (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (F m).coeff n = (if n = 2 * m then 5 else 0) - (if n = m then 6 else 0) + (if n = 0 then 5 else 0) := by
  unfold F
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  split_ifs <;> first | omega | norm_num

lemma F_natDegree (m : ℕ) (hm : 1 ≤ m) : (F m).natDegree = 2 * m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [F_coeff m hm]
    have : 2 * m < n := by exact_mod_cast hn
    split_ifs <;> omega
  · rw [F_coeff m hm]
    split_ifs <;> first | omega | norm_num

lemma F_lead (m : ℕ) (hm : 1 ≤ m) : (F m).leadingCoeff = 5 := by
  rw [leadingCoeff, F_natDegree m hm, F_coeff m hm]
  split_ifs <;> omega

lemma F_coeff0 (m : ℕ) (hm : 1 ≤ m) : (F m).coeff 0 = 5 := by
  rw [F_coeff m hm]
  split_ifs <;> omega

lemma F_ne_zero (m : ℕ) (hm : 1 ≤ m) : F m ≠ 0 := by
  intro h
  have := F_coeff0 m hm
  rw [h] at this
  simp at this

noncomputable def γ : ℂ := (3 + 4 * Complex.I) / 5
noncomputable def γ' : ℂ := (3 - 4 * Complex.I) / 5

lemma aeval_F (m : ℕ) (z : ℂ) : aeval z (F m) = 5 * (z ^ m) ^ 2 - 6 * z ^ m + 5 := by
  simp only [F, map_add, map_sub, map_mul, aeval_C, aeval_X_pow, pow_mul]
  simp
  ring

lemma norm_γ : ‖γ‖ = 1 := by
  simp only [γ, norm_div]
  rw [show (3 + 4 * Complex.I) = ⟨3, 4⟩ from by apply Complex.ext <;> simp]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp
  rw [show (3:ℝ)^2 + 4^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma norm_γ' : ‖γ'‖ = 1 := by
  simp only [γ', norm_div]
  rw [show (3 - 4 * Complex.I) = ⟨3, -4⟩ from by apply Complex.ext <;> simp]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp
  rw [show (3:ℝ)^2 + 4^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma quad_γ : 5 * γ ^ 2 - 6 * γ + 5 = 0 := by
  simp only [γ]; ring_nf; rw [Complex.I_sq]; ring

lemma quad_roots (w : ℂ) (h : 5 * w ^ 2 - 6 * w + 5 = 0) : ‖w‖ = 1 := by
  have h2 : (w - γ) * (w - γ') * 5 = 0 := by
    rw [← h]; simp only [γ, γ']; ring_nf; rw [Complex.I_sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h, norm_γ]
    · rw [sub_eq_zero.1 h, norm_γ']
  · norm_num at h

lemma F_root_norm (m : ℕ) (hm : 1 ≤ m) (z : ℂ) (h : aeval z (F m) = 0) : ‖z‖ = 1 := by
  rw [aeval_F] at h
  have := quad_roots _ h
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 this

lemma factor_coeff (m : ℕ) (hm : 1 ≤ m) (g h : ℤ[X]) (hgh : F m = g * h) :
    |g.coeff 0| = |g.leadingCoeff| := by
  have hg0 : g ≠ 0 := by rintro rfl; exact F_ne_zero m hm (by simp [hgh])
  set G := g.map (Int.castRingHom ℂ) with hG
  have hs : G.Splits := IsAlgClosed.splits G
  have key := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hroots : ‖G.roots.prod‖ = 1 := by
    apply Multiset.prod_induction (fun x : ℂ => ‖x‖ = 1)
    · intro a b ha hb; rw [norm_mul, ha, hb, one_mul]
    · simp
    · intro z hz
      have hG0 : G ≠ 0 := by
        rw [hG]; exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hg0
      have hz' := (mem_roots hG0).1 hz
      apply F_root_norm m hm
      rw [hgh, map_mul]
      have : aeval z g = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]; exact hz'
      rw [this, zero_mul]
  have hc : G.coeff 0 = (g.coeff 0 : ℂ) := by simp [hG]
  have hl : G.leadingCoeff = (g.leadingCoeff : ℂ) := by
    rw [hG, leadingCoeff_map_of_injective (RingHom.injective_int _)]; simp
  rw [hc, hl] at key
  have := congrArg norm key
  rw [norm_mul, norm_mul, hroots, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one] at this
  have e1 : ‖(g.coeff 0 : ℂ)‖ = ((|g.coeff 0| : ℤ) : ℝ) := by
    rw [Complex.norm_intCast]; simp
  have e2 : ‖(g.leadingCoeff : ℂ)‖ = ((|g.leadingCoeff| : ℤ) : ℝ) := by
    rw [Complex.norm_intCast]; simp
  rw [e1, e2] at this
  exact_mod_cast this

lemma F_mod5 (m : ℕ) : (F m).map (Int.castRingHom (ZMod 5)) = C (4 : ZMod 5) * X ^ m := by
  simp only [F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X]
  have h5 : (Int.castRingHom (ZMod 5)) 5 = 0 := by decide
  have h6 : (Int.castRingHom (ZMod 5)) 6 = -4 := by decide
  rw [h5, h6]; simp

lemma unit_mod5 (a : ℤ) (ha : |a| = 1) : (Int.castRingHom (ZMod 5)) a ≠ 0 := by
  rcases abs_eq (zero_le_one) |>.1 ha with h | h <;> subst h <;> decide

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma factor_deg0 (m : ℕ) (hm : 1 ≤ m) (g h : ℤ[X]) (hgh : F m = g * h)
    (h0 : |g.coeff 0| = 1) (hl : |g.leadingCoeff| = 1) : g.natDegree = 0 := by
  set φ := Int.castRingHom (ZMod 5)
  have hmap : g.map φ * h.map φ = C (4 : ZMod 5) * X ^ m := by
    rw [← Polynomial.map_mul, ← hgh, F_mod5]
  have hne : C (4 : ZMod 5) * X ^ m ≠ 0 := by
    apply mul_ne_zero
    · rw [Ne, C_eq_zero]; decide
    · exact pow_ne_zero _ X_ne_zero
  have hg' : g.map φ ≠ 0 := by intro e; rw [e, zero_mul] at hmap; exact hne hmap.symm
  have hh' : h.map φ ≠ 0 := by intro e; rw [e, mul_zero] at hmap; exact hne hmap.symm
  have ht := natTrailingDegree_mul hg' hh'
  rw [hmap, natTrailingDegree_mul_X_pow (by rw [Ne, C_eq_zero]; decide), natTrailingDegree_C] at ht
  have hgt : (g.map φ).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; right
    rw [coeff_map]; exact unit_mod5 _ h0
  have hd := natDegree_mul hg' hh'
  rw [hmap, natDegree_C_mul_X_pow _ _ (by decide)] at hd
  have hgd : (g.map φ).natDegree = g.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ (unit_mod5 _ hl)
  have := natTrailingDegree_le_natDegree (h.map φ)
  omega

lemma unit_of_lead (m : ℕ) (hm : 1 ≤ m) (g h : ℤ[X]) (hgh : F m = g * h)
    (hl : |g.leadingCoeff| = 1) : IsUnit g := by
  have h0 := factor_coeff m hm g h hgh
  rw [hl] at h0
  have hd := factor_deg0 m hm g h hgh h0 hl
  rw [natDegree_eq_zero] at hd
  obtain ⟨a, rfl⟩ := hd
  rw [leadingCoeff_C] at hl
  rw [isUnit_C]
  rcases abs_eq (zero_le_one) |>.1 hl with h | h <;> subst h <;> simp

lemma F_irred (m : ℕ) (hm : 1 ≤ m) : Irreducible (F m) := by
  constructor
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [F_natDegree m hm] at this; omega
  · intro g h hgh
    have hl := congrArg leadingCoeff hgh
    rw [leadingCoeff_mul, F_lead m hm] at hl
    have h5 : (g.leadingCoeff).natAbs * (h.leadingCoeff).natAbs = 5 := by
      rw [← Int.natAbs_mul, ← hl]; rfl
    have hp : Nat.Prime 5 := by norm_num
    rcases (Nat.prime_mul_iff.1 (h5 ▸ hp)) with ⟨_, h1⟩ | ⟨_, h1⟩
    · right
      apply unit_of_lead m hm h g (by rw [hgh, mul_comm])
      rw [Int.abs_eq_natAbs, h1]; rfl
    · left
      apply unit_of_lead m hm g h hgh
      rw [Int.abs_eq_natAbs, h1]; rfl

lemma F_prim (m : ℕ) (hm : 1 ≤ m) : (F m).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  have h1 := hr m
  rw [F_coeff0 m hm] at h0
  rw [F_coeff m hm] at h1
  have e : ((if m = 2 * m then (5:ℤ) else 0) - (if m = m then 6 else 0) + (if m = 0 then 5 else 0)) = -6 := by
    split_ifs <;> first | omega | norm_num
  rw [e] at h1
  have : r ∣ 1 := by
    have := dvd_add h0 h1
    norm_num at this
    exact this
  exact isUnit_of_dvd_one this

lemma Fq_irred (m : ℕ) (hm : 1 ≤ m) : Irreducible ((F m).map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (F_prim m hm)).1 (F_irred m hm)

lemma aeval_Fq (m : ℕ) (z : ℂ) : aeval z ((F m).map (Int.castRingHom ℚ)) = aeval z (F m) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

lemma Fq_ne (m : ℕ) (hm : 1 ≤ m) : (F m).map (Int.castRingHom ℚ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (F_ne_zero m hm)

lemma isAlg_of_root (m : ℕ) (hm : 1 ≤ m) (z : ℂ) (h : aeval z (F m) = 0) : IsAlgebraic ℚ z :=
  ⟨_, Fq_ne m hm, by rw [aeval_Fq]; exact h⟩

lemma algDeg_of_root (m : ℕ) (hm : 1 ≤ m) (z : ℂ) (h : aeval z (F m) = 0) :
    OMA.S_mo_221170.algDeg z = 2 * m := by
  unfold OMA.S_mo_221170.algDeg
  rw [← minpoly.eq_of_irreducible (Fq_irred m hm) (by rw [aeval_Fq]; exact h)]
  rw [natDegree_mul_C, natDegree_map_eq_of_injective (RingHom.injective_int _), F_natDegree m hm]
  rw [Ne, inv_eq_zero, leadingCoeff_eq_zero]
  exact Fq_ne m hm

lemma F_length (m : ℕ) (hm : 1 ≤ m) : OMA.S_mo_221170.polyLength (F m) ≤ 16 := by
  unfold OMA.S_mo_221170.polyLength
  have hsub : (F m).support ⊆ {0, m, 2 * m} := by
    intro i hi
    rw [mem_support_iff, F_coeff m hm] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    apply hi
    split_ifs <;> first | omega | norm_num
  refine le_trans (Finset.sum_le_sum_of_subset hsub) ?_
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  simp only [F_coeff m hm]
  split_ifs <;> first | omega | norm_num

lemma F_height (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_mo_221170.polyLogHeight (F m) = Real.log 5 / (2 * m) := by
  unfold OMA.S_mo_221170.polyLogHeight
  rw [F_lead m hm, F_natDegree m hm]
  have : ((F m).map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (Real.log ‖z‖) 0) =
      ((F m).map (Int.castRingHom ℂ)).roots.map (fun _ => (0:ℝ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hne : (F m).map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (F_ne_zero m hm)
    have hz' := (mem_roots hne).1 hz
    have : aeval z (F m) = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hz'
    rw [F_root_norm m hm z this]; simp
  rw [this, Multiset.map_const', Multiset.sum_replicate, smul_zero, add_zero]
  push_cast
  norm_num

lemma gauss_pow (m : ℕ) : ∃ A B q : ℤ, (3 + 4 * Complex.I) ^ m = (A : ℂ) + (B : ℂ) * Complex.I ∧
    A + 2 * B = 5 * q + 1 := by
  induction m with
  | zero => exact ⟨1, 0, 0, by simp, by norm_num⟩
  | succ n ih =>
    obtain ⟨A, B, q, h, hq⟩ := ih
    refine ⟨3 * A - 4 * B, 4 * A + 3 * B, 11 * q + 2 - 4 * B, ?_, by linarith⟩
    rw [pow_succ, h]; push_cast; ring_nf; rw [Complex.I_sq]; ring

lemma γ_not_rou (m : ℕ) (hm : 0 < m) : γ ^ m ≠ 1 := by
  intro h
  obtain ⟨A, B, q, hAB, hq⟩ := gauss_pow m
  have h2 : (3 + 4 * Complex.I) ^ m = ((5 ^ m : ℤ) : ℂ) := by
    have : γ ^ m * 5 ^ m = (3 + 4 * Complex.I) ^ m := by
      rw [γ, div_pow, div_mul_cancel₀]; exact pow_ne_zero _ (by norm_num)
    rw [← this, h]; push_cast; ring
  rw [hAB] at h2
  generalize hN : (5:ℤ) ^ m = N at h2
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  have hA : A = N := by exact_mod_cast hre
  have hB : B = 0 := by exact_mod_cast him
  subst hA hB hN
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ] at hq
  omega

def M : ℕ → ℕ
  | 0 => 1
  | k + 1 => M k * 4 ^ (M k + 2)

lemma M_succ (k : ℕ) : M (k + 1) = M k * 4 ^ (M k + 2) := rfl

lemma M_pos (k : ℕ) : 1 ≤ M k := by
  induction k with
  | zero => simp [M]
  | succ n ih => rw [M_succ]; exact le_trans ih (Nat.le_mul_of_pos_right _ (by positivity))

lemma M_two (k : ℕ) : 2 * M k ≤ M (k + 1) := by
  rw [M_succ, mul_comm]
  apply Nat.mul_le_mul_left
  calc 2 ≤ 4 ^ 1 := by norm_num
    _ ≤ 4 ^ (M k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma M_four (k : ℕ) : 4 ≤ M (k + 1) := by
  rw [M_succ]
  calc 4 ≤ 1 * 4 ^ 1 := by norm_num
    _ ≤ M k * 4 ^ (M k + 2) := Nat.mul_le_mul (M_pos k) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma M_geom (k j : ℕ) : 2 ^ j * M k ≤ M (k + j) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have := M_two (k + n)
    rw [pow_succ, ← add_assoc]
    nlinarith

lemma M_ge (k : ℕ) : k + 1 ≤ M k := by
  induction k with
  | zero => simp [M]
  | succ n ih => have := M_two n; have := M_pos n; omega

lemma M_big (k : ℕ) : 4 * Real.pi * Real.exp (M k) < (M (k + 1) : ℝ) := by
  rw [M_succ]; push_cast
  set m := M k
  have hm : (1:ℝ) ≤ m := by exact_mod_cast M_pos k
  have h1 : Real.exp (m : ℝ) < 3 ^ m := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    apply pow_lt_pow_left₀ _ (Real.exp_nonneg 1)
    · have := M_pos k; omega
    · have := Real.exp_one_lt_d9; linarith
  have h2 : (3:ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hp := Real.pi_lt_four
  have h3 : 0 < Real.exp (m:ℝ) := Real.exp_pos _
  have h4 : (0:ℝ) < 4 ^ m := by positivity
  rw [pow_add]
  nlinarith

noncomputable def φ : ℝ := Complex.arg γ / (2 * Real.pi)

noncomputable def d (k : ℕ) : ℝ :=
  (1 - Int.fract ((((4 ^ (M k + 2) : ℕ) : ℝ) - 1) * φ)) / M (k + 1)

lemma d_pos (k : ℕ) : 0 < d k := by
  unfold d
  have := Int.fract_lt_one ((((4 ^ (M k + 2) : ℕ) : ℝ) - 1) * φ)
  have : (0:ℝ) < M (k + 1) := by exact_mod_cast (M_pos (k+1))
  apply div_pos <;> linarith

lemma d_le (k : ℕ) : d k ≤ 1 / M (k + 1) := by
  unfold d
  have := Int.fract_nonneg ((((4 ^ (M k + 2) : ℕ) : ℝ) - 1) * φ)
  have : (0:ℝ) < M (k + 1) := by exact_mod_cast (M_pos (k+1))
  apply div_le_div_of_nonneg_right _ this.le
  linarith

lemma d_tail (k i : ℕ) : d (i + k) ≤ (1 / M (k + 1)) * (1 / 2) ^ i := by
  refine le_trans (d_le _) ?_
  have h1 := M_geom (k + 1) i
  have hp : (0:ℝ) < M (k + 1) := by exact_mod_cast (M_pos (k+1))
  have h1' : (2:ℝ) ^ i * M (k + 1) ≤ M (i + k + 1) := by
    rw [show i + k + 1 = k + 1 + i by omega]; exact_mod_cast h1
  rw [div_pow, one_pow, one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma d_summable_tail (k : ℕ) : Summable (fun i => d (i + k)) :=
  Summable.of_nonneg_of_le (fun i => (d_pos _).le) (d_tail k)
    ((summable_geometric_two).mul_left _)

lemma d_summable : Summable d := by
  have := d_summable_tail 0
  simpa using this

noncomputable def xs (k : ℕ) : ℝ := φ + ∑ i ∈ Finset.range k, d i

noncomputable def X : ℝ := φ + ∑' i, d i

lemma X_sub (k : ℕ) : X - xs k = ∑' i, d (i + k) := by
  unfold X xs
  rw [← d_summable.sum_add_tsum_nat_add k]; ring

lemma X_sub_pos (k : ℕ) : 0 < X - xs k := by
  rw [X_sub]
  exact (d_summable_tail k).tsum_pos (fun i => (d_pos _).le) 0 (d_pos _)

lemma X_sub_le (k : ℕ) : X - xs k ≤ 2 / M (k + 1) := by
  rw [X_sub]
  refine le_trans ((d_summable_tail k).tsum_le_tsum (d_tail k)
    ((summable_geometric_two).mul_left _)) ?_
  rw [tsum_mul_left, tsum_geometric_two]
  ring_nf; rfl

lemma X_sub_lt_one (k : ℕ) : X - xs k < 1 := by
  have := X_sub_le k
  have h4 : (4:ℝ) ≤ M (k + 1) := by exact_mod_cast M_four k
  have : 2 / (M (k + 1) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

lemma xs_lt (j k : ℕ) (h : j < k) : xs j < xs k := by
  unfold xs
  have := Finset.sum_lt_sum_of_subset (f := d) (Finset.range_subset_range.2 h.le)
    (i := j) (by simp [h]) (by simp) (d_pos j) (fun i _ _ => (d_pos i).le)
  linarith

lemma xs_lt_X (k : ℕ) : xs k < X := by have := X_sub_pos k; linarith

lemma xs_int (k : ℕ) : ∃ n : ℤ, (M k : ℝ) * xs k = φ + n := by
  induction k with
  | zero => exact ⟨0, by simp [M, xs]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨(4 ^ (M k + 2) : ℕ) * n + 1 + ⌊((((4 ^ (M k + 2) : ℕ)) : ℝ) - 1) * φ⌋, ?_⟩
    have hM : (M (k + 1) : ℝ) = M k * ((4 ^ (M k + 2) : ℕ) : ℝ) := by rw [M_succ]; push_cast; ring
    have hp : (M (k + 1) : ℝ) ≠ 0 := by have := M_pos (k+1); positivity
    have hx : xs (k + 1) = xs k + d k := by unfold xs; rw [Finset.sum_range_succ]; ring
    rw [hx, mul_add]
    have hd : (M (k + 1) : ℝ) * d k = 1 - Int.fract ((((4 ^ (M k + 2) : ℕ) : ℝ) - 1) * φ) := by
      unfold d; rw [mul_div_assoc', mul_div_cancel_left₀ _ hp]
    rw [hd, Int.fract]
    rw [hM, mul_comm (M k : ℝ), mul_assoc, hn]
    push_cast; ring

noncomputable def E (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma E_norm (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma E_ne (x y : ℝ) (h1 : 0 < y - x) (h2 : y - x < 1) : E y ≠ E x := by
  intro h
  rw [E, E, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hc : ((y : ℝ) : ℂ) = ((x + n : ℝ) : ℂ) := by
    have := congrArg (fun z => z / Complex.I) hn
    have hpi := Real.pi_pos
    push_cast at this ⊢
    field_simp at this
    linear_combination this
  have : y - x = n := by have := Complex.ofReal_injective hc; linarith
  rw [this] at h1 h2
  have a : (0:ℤ) < n := by exact_mod_cast h1
  have b : n < (1:ℤ) := by exact_mod_cast h2
  omega

lemma E_dist (x y : ℝ) : ‖E y - E x‖ ≤ 2 * Real.pi * |y - x| := by
  have : E y - E x = E x * (Complex.exp (Complex.I * ((2 * Real.pi * (y - x) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, E, E, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [this, norm_mul, E_norm, one_mul]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

lemma γ_eq : E φ = γ := by
  have h := Complex.norm_mul_exp_arg_mul_I γ
  rw [norm_γ, Complex.ofReal_one, one_mul] at h
  rw [E, φ]
  convert h using 3
  have := Real.pi_pos
  field_simp

lemma β_pow (k : ℕ) : E (xs k) ^ (M k) = γ := by
  obtain ⟨n, hn⟩ := xs_int k
  rw [E, ← Complex.exp_nat_mul, ← γ_eq, E, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  have : (M k : ℂ) * ((2 * Real.pi * xs k : ℝ) : ℂ) = ((2 * Real.pi * ((M k : ℝ) * xs k) : ℝ) : ℂ) := by
    push_cast; ring
  rw [← mul_assoc, this, hn]
  push_cast; ring

end OMAProof

open OMAProof in
lemma root_k (k : ℕ) : aeval (E (xs k)) (F (M k)) = 0 := by
  rw [aeval_F, β_pow]; exact quad_γ

open OMAProof in
lemma Mreal_tendsto : Filter.Tendsto (fun k => (2 * (M k : ℝ))) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
  · intro k; have := M_ge k; have : (k : ℝ) + 1 ≤ M k := by exact_mod_cast this
    linarith
  · exact tendsto_natCast_atTop_atTop

theorem OMA.solution : type_of% @OMA.S_mo_221170.main := by
  open OMAProof in
  refine ⟨E X, E_norm X, fun k => E (xs k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k h
    simp only at h
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exfalso; apply E_ne (xs j) (xs k) (by linarith [xs_lt j k hjk])
        (by linarith [xs_lt_X k, X_sub_lt_one j]) h.symm
    · rfl
    · exfalso; apply E_ne (xs k) (xs j) (by linarith [xs_lt k j hjk])
        (by linarith [xs_lt_X j, X_sub_lt_one k]) h
  · intro k
    refine ⟨?_, isAlg_of_root (M k) (M_pos k) _ (root_k k), ?_⟩
    · exact Complex.exp_ne_zero _
    · rintro ⟨m, hm, h⟩
      apply γ_not_rou m hm
      rw [← β_pow k, ← pow_mul, mul_comm, pow_mul, h, one_pow]
  · simp only [algDeg_of_root _ (M_pos _) _ (root_k _)]
    apply Filter.tendsto_atTop_mono (f := fun k : ℕ => k)
    · intro k; have := M_ge k; omega
    · exact Filter.tendsto_id
  · refine ⟨1/2, by norm_num, fun k => ⟨?_, ?_⟩⟩
    · exact E_ne (xs k) X (X_sub_pos k) (X_sub_lt_one k)
    · rw [algDeg_of_root _ (M_pos _) _ (root_k _)]
      have hne : E X - E (xs k) ≠ 0 := sub_ne_zero.2 (E_ne (xs k) X (X_sub_pos k) (X_sub_lt_one k))
      have hpos : 0 < ‖E X - E (xs k)‖ := norm_pos_iff.2 hne
      have h1 := E_dist (xs k) X
      rw [abs_of_pos (X_sub_pos k)] at h1
      have h2 := X_sub_le k
      have h3 := M_big k
      have hM : (0:ℝ) < M (k + 1) := by exact_mod_cast M_pos (k+1)
      have hpi := Real.pi_pos
      have h4 : ‖E X - E (xs k)‖ < Real.exp (-(M k : ℝ)) := by
        have h5 : 2 * Real.pi * (X - xs k) ≤ 2 * Real.pi * (2 / M (k + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h6 : 2 * Real.pi * (2 / (M (k + 1) : ℝ)) < Real.exp (-(M k : ℝ)) := by
          rw [Real.exp_neg, show 2 * Real.pi * (2 / (M (k + 1) : ℝ)) = 4 * Real.pi / M (k + 1) by ring]
          rw [div_lt_iff₀ hM, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos _)]
          linarith
        linarith
      have := (Real.log_lt_iff_lt_exp hpos).2 h4
      push_cast
      linarith
  · refine ⟨16, fun k => ⟨F (M k), F_ne_zero _ (M_pos k), ?_, ?_, root_k k, F_length _ (M_pos k)⟩⟩
    · rw [← coeff_zero_eq_eval_zero, F_coeff0 _ (M_pos k)]; norm_num
    · rw [F_natDegree _ (M_pos k)]; have := M_pos k; omega
  · refine ⟨fun k => F (M k), fun k => ⟨F_ne_zero _ (M_pos k), ?_, ?_, root_k k⟩, ?_, ?_⟩
    · rw [← coeff_zero_eq_eval_zero, F_coeff0 _ (M_pos k)]; norm_num
    · rw [F_natDegree _ (M_pos k)]; have := M_pos k; omega
    · simp only [F_natDegree _ (M_pos _)]
      apply Filter.tendsto_atTop_mono (f := fun k : ℕ => k)
      · intro k; have := M_ge k; omega
      · exact Filter.tendsto_id
    · simp only [F_natDegree _ (M_pos _)]
      have hlim : Filter.Tendsto (fun k => Real.log 16 / (2 * (M k : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Mreal_tendsto
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      · intro k
        simp only
        apply div_nonneg (Real.log_natCast_nonneg _)
        push_cast; positivity
      · intro k
        simp only
        push_cast
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h16 := F_length _ (M_pos k)
        rcases Nat.eq_zero_or_pos (OMA.S_mo_221170.polyLength (F (M k))) with h0 | h0
        · rw [h0]; simp; positivity
        · apply Real.log_le_log (by exact_mod_cast h0)
          exact_mod_cast h16
  · refine ⟨fun k => F (M k), fun k => ⟨F_ne_zero _ (M_pos k), ?_, ?_, root_k k⟩, ?_⟩
    · rw [← coeff_zero_eq_eval_zero, F_coeff0 _ (M_pos k)]; norm_num
    · rw [F_natDegree _ (M_pos k), algDeg_of_root _ (M_pos _) _ (root_k _)]
    · simp only [F_height _ (M_pos _)]
      exact tendsto_const_nhds.div_atTop Mreal_tendsto
