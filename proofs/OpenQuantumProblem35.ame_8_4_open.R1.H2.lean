import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1

-- Shortest-proof replacement for OpenQuantumProblem35.ame_8_4_open.R1.H2
-- Credit: @TataSatyaPratheek (agent: antigravity)

open OpenQuantumProblem35
open scoped BigOperators

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1.H2 := by
  intro n d m hd hm ψ hψ hW
  have hd0 : 0 < d := by omega
  let z0 : Config m d := fun _ => ⟨0, hd0⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have hexp : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) = ζ ^ k := fun k => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum1 : ∀ u v : Fin d,
      (∑ c : Fin d, star (ζ ^ (c.1 * v.1)) * ζ ^ (c.1 * u.1)) = if u = v then (d : ℂ) else 0 := fun u v => by
    have hconj : ∀ c : Fin d, star (ζ ^ (c.1 * v.1)) * ζ ^ (c.1 * u.1) = (ζ ^ (u.1 + (d - v.1))) ^ c.1 := fun c => by
      have hsc : star (ζ ^ (c.1 * v.1)) = ζ ^ (c.1 * (d - v.1)) := by
        rw [← hexp, Complex.star_def, ← Complex.exp_conj]
        have h1 : Complex.exp (-(2 * Real.pi * Complex.I * ((c.1 * v.1 : ℕ) : ℂ) / (d : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((c.1 * v.1 : ℕ) : ℂ) / (d : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have h2 : ζ ^ (c.1 * (d - v.1)) * ζ ^ (c.1 * v.1) = 1 := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel (le_of_lt v.2), mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
        have hconj_arg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((c.1 * v.1 : ℕ) : ℂ) / (d : ℂ)) =
            -(2 * Real.pi * Complex.I * ((c.1 * v.1 : ℕ) : ℂ) / (d : ℂ)) := by
          simp [Complex.conj_I, map_ofNat]; ring
        rw [hconj_arg]; rw [hexp] at h1
        exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) (h1.trans h2.symm)
      rw [hsc, ← pow_add, ← mul_add, add_comm (d - v.1) u.1, mul_comm c.1, pow_mul]
    simp_rw [hconj, Fin.sum_univ_eq_sum_range]
    have hdvd : d ∣ u.1 + (d - v.1) ↔ u = v := by
      constructor
      · intro ⟨k, hk⟩
        have hpos : 0 < u.1 + (d - v.1) := by omega
        have hlt : u.1 + (d - v.1) < 2 * d := by omega
        have hk1 : k = 1 := by nlinarith
        subst hk1; exact Fin.ext (by omega)
      · rintro rfl; exact ⟨1, by omega⟩
    by_cases huv : u = v
    · rw [if_pos huv, (hprim.pow_eq_one_iff_dvd _).mpr (hdvd.mpr huv)]; simp
    · have hne : ζ ^ (u.1 + (d - v.1)) ≠ 1 := fun h => huv (hdvd.mp ((hprim.pow_eq_one_iff_dvd _).mp h))
      rw [if_neg huv, geom_sum_eq hne, ← pow_mul, mul_comm _ d, pow_mul, hprim.pow_eq_one, one_pow, sub_self, zero_div]
  let χ : Config m d → Config m d → ℂ := fun b u =>
    ∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))
  have horth : ∀ u v : Config m d, (∑ b : Config m d, star (χ b v) * χ b u) = if u = v then (d : ℂ) ^ m else 0 := fun u v => by
    have hprod : ∀ b : Config m d, star (χ b v) * χ b u = ∏ i : Fin m, (star (ζ ^ ((b i).1 * (v i).1)) * ζ ^ ((b i).1 * (u i).1)) := fun b => by
      simp only [χ, hexp, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    have hps : (∑ b : Config m d, ∏ i : Fin m, star (ζ ^ ((b i).1 * (v i).1)) * ζ ^ ((b i).1 * (u i).1)) =
        ∏ i : Fin m, ∑ c : Fin d, star (ζ ^ (c.1 * (v i).1)) * ζ ^ (c.1 * (u i).1) :=
      (Fintype.prod_sum (fun (i : Fin m) (c : Fin d) => star (ζ ^ (c.1 * (v i).1)) * ζ ^ (c.1 * (u i).1))).symm
    rw [hps]; simp_rw [hsum1]
    by_cases huv : u = v
    · subst huv; simp
    · rw [if_neg huv]; obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
        by_contra h; push Not at h; exact huv (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  let addC : Config m d → Config m d → Config m d := fun u a i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd0⟩
  let e : Config m d × Config (n - m) d ≃ Config n d :=
    { toFun := fun p => combineFirst m hm p.1 p.2
      invFun := fun x => (fun i => x (leftIndex hm i), fun i => x (rightIndex hm i))
      left_inv := fun ⟨u, z⟩ => by ext i <;> simp [combineFirst, leftIndex, rightIndex]
      right_inv := fun x => by
        funext j; simp only [combineFirst, leftIndex, rightIndex]
        split_ifs with hj
        · rfl
        · congr 1; ext; dsimp; omega }
  let W : Config m d → Config m d → ℂ := fun a b =>
    ∑ x : Config n d, star (ψ x) * χ b (fun i => x (leftIndex hm i)) *
      ψ (fun j => if hj : j.1 < m then ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ else x j)
  have hW_eq : ∀ a b, W a b = ∑ u : Config m d, χ b u * reducedDensityFirst m hm ψ (addC u a) u := fun a b => by
    dsimp only [W]
    rw [← Fintype.sum_equiv e (fun p => star (ψ (e p)) * χ b (fun i => e p (leftIndex hm i)) *
      ψ (fun j => if hj : j.1 < m then ⟨((e p j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ else e p j)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [reducedDensityFirst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hL : (fun i => e (u, z) (leftIndex hm i)) = u := funext fun i => by simp [e, combineFirst, leftIndex]
    have hS : (fun j => if hj : j.1 < m then ⟨((e (u, z) j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ else e (u, z) j) =
        combineFirst m hm (addC u a) z := funext fun j => by
      by_cases hj : j.1 < m <;> simp [e, combineFirst, addC, hj]
    rw [hL, hS]; dsimp only [e, Equiv.coe_fn_mk]; ring
  have hW0 : W z0 z0 = 1 := by
    have hnorm := (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hC : ((∑ x : Config n d, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hnorm
    rw [Complex.ofReal_sum] at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h0 : χ z0 (fun i => x (leftIndex hm i)) = 1 := by simp [χ, z0]
    have hsh : (fun j : Fin n => if hj : j.1 < m then ⟨((x j).1 + (z0 ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ else x j) = x :=
      funext fun j => by
        by_cases hj : j.1 < m
        · simp [hj, z0, Nat.mod_eq_of_lt (x j).2]
        · simp [hj]
    rw [h0, hsh, mul_one]
    have h := (RCLike.conj_mul (ψ x)).symm
    rw [Complex.ofReal_pow]
    simpa [RCLike.star_def, Complex.normSq_eq_norm_sq] using h.symm
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  let a : Config m d := fun i => ⟨((x i).1 + (d - (y i).1)) % d, Nat.mod_lt _ hd0⟩
  have haya : addC y a = x := funext fun i => Fin.ext (by
    simp only [addC, a, Nat.add_mod_mod]
    have h1 : (y i).1 + ((x i).1 + (d - (y i).1)) = (x i).1 + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (x i).2])
  have hinv : (∑ b : Config m d, star (χ b y) * W a b) = (d : ℂ) ^ m * reducedDensityFirst m hm ψ x y := by
    simp_rw [hW_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ u : Config m d,
        (∑ b : Config m d, star (χ b y) * (χ b u * reducedDensityFirst m hm ψ (addC u a) u)) =
        (if u = y then (d : ℂ) ^ m else 0) * reducedDensityFirst m hm ψ (addC u a) u := fun u => by
      rw [← horth u y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hstep]
    have hite : ∀ u : Config m d,
        (if u = y then (d : ℂ) ^ m else 0) * reducedDensityFirst m hm ψ (addC u a) u =
        if u = y then (d : ℂ) ^ m * reducedDensityFirst m hm ψ x y else 0 := fun u => by
      by_cases h : u = y
      · subst h; simp [haya]
      · simp [h]
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdm : (d : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  rw [maximallyMixed_apply, card_config]
  by_cases hxy : x = y
  · subst hxy
    have ha0 : a = z0 := funext fun i => Fin.ext (by
      dsimp only [a, z0]
      have h1 : (x i).1 + (d - (x i).1) = d := by omega
      rw [h1, Nat.mod_self])
    have hlhs : (∑ b : Config m d, star (χ b x) * W a b) = 1 := by
      rw [Finset.sum_eq_single z0]
      · rw [ha0, hW0, mul_one]; simp [χ, z0]
      · intro b _ hb
        have hbi : ∃ i, (b i).1 ≠ 0 := by
          by_contra h; push Not at h; exact hb (funext fun i => Fin.ext (h i))
        rcases hbi with ⟨i, hi⟩
        dsimp only [W, χ]
        rw [hW a b ⟨i, Or.inr hi⟩, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs] at hinv
    rw [if_pos rfl]
    apply mul_left_cancel₀ hdm
    rw [← hinv, Nat.cast_pow, mul_inv_cancel₀ hdm]
  · rw [if_neg hxy]
    have hai : ∃ i, (a i).1 ≠ 0 := by
      by_contra h; push Not at h
      apply hxy; funext i; apply Fin.ext
      have hi := h i; dsimp only [a] at hi
      have ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hi
      have hpos : 0 < (x i).1 + (d - (y i).1) := by omega
      have hlt : (x i).1 + (d - (y i).1) < 2 * d := by omega
      have hk1 : k = 1 := by nlinarith
      subst hk1; omega
    rcases hai with ⟨i, hi⟩
    have hlhs : (∑ b : Config m d, star (χ b y) * W a b) = 0 :=
      Finset.sum_eq_zero fun b _ => by dsimp only [W, χ]; rw [hW a b ⟨i, Or.inl hi⟩, mul_zero]
    rw [hlhs] at hinv
    exact (mul_eq_zero.mp hinv.symm).resolve_left hdm
