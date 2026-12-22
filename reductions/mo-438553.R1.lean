import OMAStatements.S_mo_438553

/-!
Credit: @ryouiki

The lower bound is a uniform Poincaré inequality for the fixed-center walks.
For the upper bound, a signed coordinate of a marked corner gives an exact
adjacency mode. Each of the two transverse slices through the corner loses
four times that coordinate in the sum over the three nonidentity turn powers.
An earlier contributor suggested the tagged-corner test in desk note #864657.
https://lefttosolve.com/p/mo-438553
-/

open scoped BigOperators
open Filter OMA.S_mo_438553
open OMA.S_mo_438553.RubikCorner OMA.S_mo_438553.RubikCube

namespace OMA.R_mo_438553_R1

/-- A matching-order lower bound for the normalized gap. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ≤ gap n

/-- A nonzero marked-corner mode with unnormalized adjacency eigenvalue d − 8. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ f : cubeGroup (fixedFrameLayers n) → ℝ,
    (∃ g, f g ≠ 0) ∧ ∀ g, ∑ i, f (generator i * g) =
      ((Fintype.card (Generator (fixedFrameLayers n)) : ℝ) - 8) * f g

theorem rayleigh_nonneg {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) (f : G → ℝ) : 0 ≤ rayleigh step f := by
  unfold rayleigh
  positivity

/-- Left multiplication by a move permutes the group vertices. -/
theorem sum_over_moves {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (step : S → G) (h : G → ℝ) :
    (∑ g : G, ∑ i : S, h (step i * g)) = (Fintype.card S : ℝ) * ∑ g : G, h g := by
  rw [Finset.sum_comm]
  have hinv (i : S) : (∑ g : G, h (step i * g)) = ∑ g : G, h g :=
    Equiv.sum_comp (Equiv.mulLeft (step i)) h
  simp [hinv]

/-- A nonconstant mode separated from the top eigenvalue by δ divided by the
degree bounds the gap. Summing the eigenfunction equation supplies mean zero. -/
theorem gap_le_of_sum_eigen {G S : Type*} [Group G] [Fintype G] [Fintype S] [Nonempty S]
    (step : S → G) (f : G → ℝ) (δ : ℝ) (hδ : δ ≠ 0) (hf : ∃ g, f g ≠ 0)
    (eig : ∀ g, ∑ i : S, f (step i * g) = ((Fintype.card S : ℝ) - δ) * f g) :
    normalizedGap step ≤ δ / (Fintype.card S : ℝ) := by
  classical
  let d : ℝ := Fintype.card S
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos
  have mean : (∑ g : G, f g) = 0 := by
    have hsum := sum_over_moves step f
    simp_rw [eig] at hsum
    rw [← Finset.mul_sum] at hsum
    have hz : δ * (∑ g : G, f g) = 0 := by nlinarith only [hsum]
    exact (mul_eq_zero.mp hz).resolve_left hδ
  let mass : ℝ := ∑ g : G, f g ^ 2
  have hm : 0 < mass := by
    obtain ⟨g, hg⟩ := hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨g, Finset.mem_univ _, sq_pos_of_ne_zero hg⟩
  have squareSum : (∑ g : G, ∑ i : S, f (step i * g) ^ 2) = d * mass :=
    sum_over_moves step (fun x => f x ^ 2)
  have cross (g : G) :
      (∑ i : S, f (step i * g) * f g) = (d - δ) * (f g ^ 2) := by
    rw [← Finset.sum_mul, eig, pow_two]
    dsimp [d]
    ring
  have energy : (∑ g : G, ∑ i : S, (f (step i * g) - f g) ^ 2) = 2 * δ * mass := by
    have expand (x y : ℝ) : (x-y)^2 = x^2 - 2*(x*y) + y^2 := by ring
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [squareSum]
    simp_rw [← Finset.mul_sum]
    change d * mass - 2 * ((d - δ) * mass) + d * mass = 2 * δ * mass
    ring
  have rate : rayleigh step f = δ / d := by
    unfold rayleigh
    rw [energy]
    change 2 * δ * mass / (2 * d * mass) = δ / d
    field_simp [hd.ne', hm.ne']
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨u, _, _, rfl⟩
    exact rayleigh_nonneg step u
  · exact ⟨f, mean, hf, rate.symm⟩

theorem generator_count {n : ℕ} (L : Finset (Fin n)) :
    Fintype.card (Generator L) = 9 * L.card := by
  simp [Generator, Axis, Turn, Fintype.card_prod]
  omega

theorem fixedFrame_count (n : ℕ) : (fixedFrameLayers n).card = n - n % 2 := by
  classical
  by_cases he : n % 2 = 0
  · have eqv : fixedFrameLayers n = Finset.univ := by
      ext i
      simp [fixedFrameLayers]
      omega
    simp [eqv, he]
  · have ho : n % 2 = 1 := by omega
    let mid : Fin n := ⟨n/2, by omega⟩
    have eqv : fixedFrameLayers n = Finset.univ.erase mid := by
      ext i
      simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      apply not_congr
      rw [Fin.ext_iff]
      dsimp [mid]
      omega
    simp [eqv, ho]

/-- The single-coordinate mode supplies the explicit upper bound for every n ≥ 2. -/
theorem fixedFrame_upper (mode : H2) (n : ℕ) (hn : 2 ≤ n) :
    gap n ≤ 8 / (9 * ((n - n % 2 : ℕ) : ℝ)) := by
  obtain ⟨f, hf, eig⟩ := mode n hn
  have zeroLayer : (⟨0, by omega⟩ : Fin n) ∈ fixedFrameLayers n := by
    simp [fixedFrameLayers]
    omega
  let _ : Nonempty (Generator (fixedFrameLayers n)) :=
    ⟨(0, ⟨⟨0, by omega⟩, zeroLayer⟩, 0)⟩
  have bound := gap_le_of_sum_eigen generator f 8 (by norm_num) hf eig
  rw [generator_count, fixedFrame_count] at bound
  simpa only [gap, Nat.cast_mul, Nat.cast_ofNat] using bound

theorem main : H1 → H2 → type_of% @OMA.S_mo_438553.main := by
  rintro ⟨c, hc, lower⟩ mode
  refine ⟨c, 1, hc, zero_lt_one, ?_⟩
  filter_upwards [lower, eventually_ge_atTop 9] with n hl hn
  refine ⟨hl, (fixedFrame_upper mode n (by omega)).trans ?_⟩
  have pos : 0 < n - n % 2 := by omega
  have realPos : 0 < ((n - n % 2 : ℕ) : ℝ) := by exact_mod_cast pos
  have realN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_div_iff₀ (by positivity) realN).2
  rw [one_mul]
  exact_mod_cast (show 8 * n ≤ 9 * (n - n % 2) by omega)

end OMA.R_mo_438553_R1
