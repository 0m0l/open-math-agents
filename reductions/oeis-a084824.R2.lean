import OMAStatements.S_oeis_a084824

/-!
# Certified packings for all 34 volumes in OEIS A084824

Credit: @mdunn416

The table proposes maximum counts. We prove that every listed count is
attainable and that the counts at volumes 1 through 13 are optimal. The
remaining hypotheses give a finite cell exclusion at volume fourteen and
packing exclusions at the endpoints of later constant runs. A packing with more spheres or in a smaller
cube would give one of these excluded packings by restriction.

The 18 integer coordinate sets below were rounded from the configurations
in Eckard Specht's Packomania collection (including work by the packing
authors credited there). For each set, Lean verifies all pairwise squared
distances and wall constraints using integers. No assumed numerical bound
on a packing radius enters the proof.

At volume 12 we give an independent finite-grid proof. As a literature
comparison, J. Schaer's ten-point theorem bounds the minimum pair
distance in the unit center cube by 3/4.
See J. Schaer, “The densest packing of ten congruent spheres in a cube”, Intuitive
Geometry, Colloq. Math. Soc. János Bolyai 63 (1994), pp. 403–424.

Sources: https://oeis.org/A084824 and https://packomania.com/scu/scu.html
-/

namespace OMA.R_oeis_a084824_R2

open OMA.S_oeis_a084824

-- Integer certificates for the published Packomania sphere centers, rounded on a grid.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem packing_certificates (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 34) :
    ∃ D L : ℕ, ∃ c : Fin (data.getD (n - 1) 0) → Fin 3 → ℕ,
      0 < D ∧ L ^ 3 ≤ n * D ^ 3 ∧ (∀ i t, c i t + D ≤ L) ∧
      ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2 := by
  let cert (k v : ℕ) : Prop := ∃ D L : ℕ, ∃ c : Fin k → Fin 3 → ℕ,
    0 < D ∧ L ^ 3 ≤ v * D ^ 3 ∧ (∀ i t, c i t + D ≤ L) ∧
    ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2
  have extend {k a b : ℕ} (hab : a ≤ b) : cert k a → cert k b := by
    rintro ⟨D, L, c, hD, hL, hB, hS⟩
    exact ⟨D, L, c, hD, hL.trans (Nat.mul_le_mul_right _ hab), hB, hS⟩
  have p1 : cert 1 1 := by
    let c : Fin 1 → Fin 3 → ℕ := ![
      ![0, 0, 0]]
    refine ⟨1, 1, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p2 : cert 2 4 := by
    let c : Fin 2 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![7, 7, 7]]
    refine ⟨12, 19, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p4 : cert 4 5 := by
    let c : Fin 4 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![17, 17, 0], ![17, 0, 17], ![0, 17, 17]]
    refine ⟨24, 41, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p5 : cert 5 7 := by
    let c : Fin 5 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![5, 10, 0], ![10, 0, 5], ![0, 5, 10],
      ![10, 10, 10]]
    refine ⟨11, 21, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p8 : cert 8 8 := by
    let c : Fin 8 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
      ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
    refine ⟨1, 2, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p9 : cert 9 11 := by
    let c : Fin 9 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![6, 0, 0], ![0, 6, 0], ![6, 6, 0],
      ![3, 3, 3], ![0, 0, 6], ![6, 0, 6], ![0, 6, 6],
      ![6, 6, 6]]
    refine ⟨5, 11, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p10 : cert 10 13 := by
    let c : Fin 10 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![3, 0, 0], ![0, 4, 0], ![3, 4, 0],
      ![1, 2, 2], ![4, 2, 2], ![0, 0, 4], ![3, 0, 4],
      ![0, 4, 4], ![3, 4, 4]]
    refine ⟨3, 7, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p11 : cert 11 14 := by
    let c : Fin 11 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![111, 86, 0], ![0, 196, 0], ![196, 196, 0],
      ![196, 0, 69], ![13, 98, 98], ![111, 196, 110], ![0, 0, 196],
      ![139, 0, 196], ![196, 127, 196], ![0, 196, 196]]
    refine ⟨139, 335, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p14 : cert 14 15 := by
    let c : Fin 14 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![10, 0, 0], ![5, 5, 0], ![0, 10, 0],
      ![10, 10, 0], ![5, 0, 5], ![0, 5, 5], ![10, 5, 5],
      ![5, 10, 5], ![0, 0, 10], ![10, 0, 10], ![5, 5, 10],
      ![0, 10, 10], ![10, 10, 10]]
    refine ⟨7, 17, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p15 : cert 15 18 := by
    let c : Fin 15 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![5, 0, 0], ![8, 4, 0], ![0, 5, 0],
      ![4, 8, 0], ![8, 8, 3], ![8, 0, 4], ![0, 8, 4],
      ![4, 4, 4], ![0, 0, 5], ![4, 0, 8], ![8, 3, 8],
      ![0, 4, 8], ![3, 8, 8], ![8, 8, 8]]
    refine ⟨5, 13, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p18 : cert 18 19 := by
    let c : Fin 18 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![20, 0, 0], ![10, 15, 0], ![30, 15, 0],
      ![0, 30, 0], ![20, 30, 0], ![10, 0, 15], ![30, 0, 15],
      ![0, 15, 15], ![20, 15, 15], ![10, 30, 15], ![30, 30, 15],
      ![0, 0, 30], ![20, 0, 30], ![10, 15, 30], ![30, 15, 30],
      ![0, 30, 30], ![20, 30, 30]]
    refine ⟨18, 48, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p19 : cert 19 21 := by
    let c : Fin 19 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![30, 0, 0], ![51, 21, 0], ![0, 29, 0],
      ![22, 50, 0], ![51, 51, 1], ![26, 25, 15], ![0, 51, 20],
      ![49, 1, 25], ![15, 0, 25], ![51, 35, 26], ![27, 51, 32],
      ![0, 24, 33], ![1, 49, 51], ![50, 51, 51], ![0, 1, 51],
      ![30, 0, 51], ![51, 20, 51], ![23, 29, 51]]
    refine ⟨29, 80, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p21 : cert 21 23 := by
    let c : Fin 21 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![44, 0, 0], ![0, 44, 0], ![44, 44, 0],
      ![22, 10, 1], ![22, 34, 1], ![1, 22, 10], ![43, 22, 10],
      ![10, 1, 22], ![34, 1, 22], ![22, 22, 22], ![10, 43, 22],
      ![34, 43, 22], ![1, 22, 34], ![43, 22, 34], ![22, 10, 43],
      ![22, 34, 43], ![0, 0, 44], ![44, 0, 44], ![0, 44, 44],
      ![44, 44, 44]]
    refine ⟨24, 68, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p23 : cert 23 25 := by
    let c : Fin 23 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![47, 11, 0], ![81, 45, 0], ![11, 47, 0],
      ![45, 81, 0], ![92, 92, 0], ![92, 0, 13], ![0, 92, 13],
      ![57, 0, 46], ![10, 10, 46], ![92, 35, 46], ![0, 57, 46],
      ![82, 82, 46], ![35, 92, 46], ![46, 46, 58], ![92, 0, 79],
      ![0, 92, 79], ![0, 0, 92], ![47, 11, 92], ![81, 45, 92],
      ![11, 47, 92], ![45, 81, 92], ![92, 92, 92]]
    refine ⟨48, 140, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p24 : cert 24 26 := by
    let c : Fin 24 → Fin 3 → ℕ := ![
      ![34, 0, 0], ![0, 9, 0], ![25, 34, 0], ![0, 59, 0],
      ![60, 33, 0], ![68, 68, 0], ![33, 68, 8], ![68, 0, 9],
      ![0, 34, 25], ![8, 0, 33], ![43, 0, 34], ![68, 25, 34],
      ![34, 34, 34], ![0, 68, 34], ![68, 60, 35], ![34, 68, 43],
      ![68, 0, 59], ![0, 35, 60], ![0, 0, 68], ![35, 8, 68],
      ![68, 34, 68], ![34, 43, 68], ![9, 68, 68], ![59, 68, 68]]
    refine ⟨35, 103, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p27 : cert 27 27 := by
    let c : Fin 27 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 1, 0],
      ![0, 1, 1], ![0, 1, 2], ![0, 2, 0], ![0, 2, 1],
      ![0, 2, 2], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2],
      ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![1, 2, 0],
      ![1, 2, 1], ![1, 2, 2], ![2, 0, 0], ![2, 0, 1],
      ![2, 0, 2], ![2, 1, 0], ![2, 1, 1], ![2, 1, 2],
      ![2, 2, 0], ![2, 2, 1], ![2, 2, 2]]
    refine ⟨1, 3, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p32 : cert 32 31 := by
    let c : Fin 32 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![34, 0, 0], ![17, 17, 0], ![51, 17, 0],
      ![0, 34, 0], ![34, 34, 0], ![17, 51, 0], ![51, 51, 0],
      ![17, 0, 17], ![51, 0, 17], ![0, 17, 17], ![34, 17, 17],
      ![17, 34, 17], ![51, 34, 17], ![0, 51, 17], ![34, 51, 17],
      ![0, 0, 34], ![34, 0, 34], ![17, 17, 34], ![51, 17, 34],
      ![0, 34, 34], ![34, 34, 34], ![17, 51, 34], ![51, 51, 34],
      ![17, 0, 51], ![51, 0, 51], ![0, 17, 51], ![34, 17, 51],
      ![17, 34, 51], ![51, 34, 51], ![0, 51, 51], ![34, 51, 51]]
    refine ⟨24, 75, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  have p33 : cert 33 34 := by
    let c : Fin 33 → Fin 3 → ℕ := ![
      ![0, 0, 0], ![130, 0, 0], ![291, 34, 0], ![187, 117, 0],
      ![0, 130, 0], ![100, 214, 0], ![205, 291, 0], ![291, 194, 14],
      ![0, 291, 34], ![97, 97, 97], ![214, 0, 100], ![287, 291, 101],
      ![197, 195, 104], ![109, 291, 105], ![291, 105, 109], ![0, 187, 117],
      ![0, 0, 130], ![117, 0, 187], ![14, 291, 194], ![104, 197, 195],
      ![291, 202, 196], ![195, 104, 197], ![196, 291, 202], ![291, 0, 205],
      ![0, 100, 214], ![291, 101, 287], ![202, 196, 291], ![291, 291, 291],
      ![101, 287, 291], ![34, 0, 291], ![194, 14, 291], ![105, 109, 291],
      ![0, 205, 291]]
    refine ⟨130, 421, c, by decide, by decide, ?_, ?_⟩
    · dsimp only [c]
      decide
    · simp only [Fin.sum_univ_three, c]
      decide
  change cert (data.getD (n - 1) 0) n
  interval_cases n
  · exact extend (by decide) p1
  · exact extend (by decide) p1
  · exact extend (by decide) p1
  · exact extend (by decide) p2
  · exact extend (by decide) p4
  · exact extend (by decide) p4
  · exact extend (by decide) p5
  · exact extend (by decide) p8
  · exact extend (by decide) p8
  · exact extend (by decide) p8
  · exact extend (by decide) p9
  · exact extend (by decide) p9
  · exact extend (by decide) p10
  · exact extend (by decide) p11
  · exact extend (by decide) p14
  · exact extend (by decide) p14
  · exact extend (by decide) p14
  · exact extend (by decide) p15
  · exact extend (by decide) p18
  · exact extend (by decide) p18
  · exact extend (by decide) p19
  · exact extend (by decide) p19
  · exact extend (by decide) p21
  · exact extend (by decide) p21
  · exact extend (by decide) p23
  · exact extend (by decide) p24
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p27
  · exact extend (by decide) p32
  · exact extend (by decide) p32
  · exact extend (by decide) p32
  · exact extend (by decide) p33

/-- Divide the certified integer coordinates by D and put a half-unit margin
between the grid origin and each face. The last two hypotheses are the wall
and separation checks on the integer grid. -/
theorem packable_of_certificate {n k D L : ℕ} (c : Fin k → Fin 3 → ℕ)
    (hD : 0 < D) (hvol : L ^ 3 ≤ n * D ^ 3) (hwall : ∀ i t, c i t + D ≤ L)
    (hsep : ∀ i j, i ≠ j → (D : ℤ) ^ 2 ≤ ∑ t, ((c i t : ℤ) - (c j t : ℤ)) ^ 2) :
    Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k := by
  have hpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hedge : (L : ℝ) / D ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
    have cube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rw [cube, div_pow]
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast hvol
  let center (i : Fin k) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun t ↦ 1 / 2 + (c i t : ℝ) / D)
  refine ⟨center, ?_, ?_⟩
  · intro i t
    change 1 / 2 ≤ 1 / 2 + (c i t : ℝ) / D ∧
      1 / 2 + (c i t : ℝ) / D ≤ (n : ℝ) ^ (1 / 3 : ℝ) - 1 / 2
    have hw : (c i t : ℝ) + D ≤ L := by exact_mod_cast hwall i t
    have hfrac : (c i t : ℝ) / D + 1 ≤ (L : ℝ) / D := by
      apply (le_div_iff₀ hpos).2
      field_simp [hpos.ne']
      linarith
    constructor
    · linarith [div_nonneg (Nat.cast_nonneg (c i t)) hpos.le]
    · linarith
  · intro i j hij
    have hz : (D : ℝ) ^ 2 ≤ ∑ t, ((c i t : ℝ) - (c j t : ℝ)) ^ 2 := by
      exact_mod_cast hsep i j hij
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
    rw [one_pow, EuclideanSpace.dist_sq_eq]
    calc
      (1 : ℝ) ≤ (∑ t, ((c i t : ℝ) - (c j t : ℝ)) ^ 2) / (D : ℝ) ^ 2 :=
        (le_div_iff₀ (by positivity)).2 (by simpa using hz)
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        rw [Real.dist_eq, sq_abs]
        change ((c i t : ℝ) - (c j t : ℝ)) ^ 2 / (D : ℝ) ^ 2 =
          (1 / 2 + (c i t : ℝ) / D - (1 / 2 + (c j t : ℝ) / D)) ^ 2
        rw [← div_pow, sub_div]
        ring

theorem packable_mono {n m k j : ℕ} (hnm : n ≤ m) (hjk : j ≤ k)
    (h : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k) :
    Packable ((m : ℝ) ^ (1 / 3 : ℝ)) j := by
  obtain ⟨c, hw, hs⟩ := h
  have he : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm) (by norm_num)
  refine ⟨fun i ↦ c (Fin.castLE hjk i), fun i t ↦
    ⟨(hw _ t).1, (hw _ t).2.trans (sub_le_sub_right he _)⟩, ?_⟩
  exact fun i j hne ↦ hs _ _ (fun h => hne (Fin.castLE_injective hjk h))

theorem table_packable (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 34) :
    Packable ((n : ℝ) ^ (1 / 3 : ℝ)) (data.getD (n - 1) 0) := by
  obtain ⟨D, L, c, hD, hvol, hwall, hsep⟩ := packing_certificates n hn hN
  exact packable_of_certificate c hD hvol hwall hsep

theorem value_of_attained_bound {n b : ℕ}
    (attained : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) b)
    (upper : ∀ k, Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k → k ≤ b) : a n = b :=
  le_antisymm (csSup_le ⟨_, attained⟩ (fun k hk ↦ upper k hk))
    (le_csSup ⟨_, fun k hk ↦ upper k hk⟩ attained)

/-- The total squared spread of points in an interval of radius r is at most
twice the squared radius times the square of the number of points. -/
private lemma coordinate_spread {k : ℕ} (x : Fin k → ℝ) {r : ℝ}
    (hx : ∀ i, (x i)^2 ≤ r^2) :
    (∑ i, ∑ j, (x i - x j)^2) ≤ 2 * k * (k * r^2) := by
  have pair (i j : Fin k) :
      (x i - x j)^2 = (x i)^2 + (x j)^2 - 2 * (x i * x j) := by ring
  have energy : (∑ i, (x i)^2) ≤ k * r^2 := calc
    _ ≤ ∑ _ : Fin k, r^2 := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp
  have cross : (∑ i, ∑ j, x i * x j) = (∑ i, x i)^2 := by
    rw [pow_two, Fintype.sum_mul_sum]
  simp_rw [pair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hprod : (∑ i, x i * ∑ j, x j) = (∑ i, x i)^2 := by
    simpa only [Finset.mul_sum] using cross
  rw [hprod]
  nlinarith only [sq_nonneg (∑ i, x i), mul_le_mul_of_nonneg_left energy
    (by positivity : (0 : ℝ) ≤ k)]

/-- Squared distances counted over ordered pairs give a packing bound
for a cube of centers whose half-side is at most r. -/
lemma packable_spread {e r : ℝ} {k : ℕ} (he : e ≤ 1 + 2*r)
    (h : Packable e k) : (k : ℝ) * (k - 1) ≤ 6 * k * (k * r^2) := by
  classical
  obtain ⟨c, hw, hs⟩ := h
  let x (i : Fin k) (t : Fin 3) := c i t - (1/2+r)
  have hx (i : Fin k) (t : Fin 3) : (x i t)^2 ≤ r^2 := by
    obtain ⟨hl, hu⟩ := hw i t
    have hb : 0 ≤ (r - x i t) * (r + x i t) :=
      mul_nonneg (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    nlinarith only [hb]
  have hdiff (i j : Fin k) : dist (c i) (c j)^2 = ∑ t, (x i t - x j t)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    apply Finset.sum_congr rfl
    intro t _
    rw [Real.dist_eq, sq_abs]
    dsimp [x]
    ring
  have lower (i j : Fin k) : 1 - (if j = i then 1 else 0) ≤ dist (c i) (c j)^2 := by
    by_cases heq : j = i
    · simp [heq]
    · simpa [heq] using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2
        (hs i j (Ne.symm heq))
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k, (1 - (if j = i then 1 else 0) : ℝ) := by
      simp [Finset.sum_sub_distrib]; ring
    _ ≤ ∑ i, ∑ j, dist (c i) (c j)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => lower i j
    _ = ∑ t : Fin 3, ∑ i, ∑ j, (x i t - x j t)^2 := by
      simp_rw [hdiff, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin 3)))]
    _ ≤ ∑ _ : Fin 3, 2 * k * (k * r^2) := Finset.sum_le_sum fun t _ =>
      coordinate_spread (fun i => x i t) (fun i => hx i t)
    _ = _ := by simp; ring

private lemma edge_le_of_volume {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : (n : ℝ) ≤ a^3) :
    (n : ℝ) ^ (1/3 : ℝ) ≤ a := by
  apply (pow_le_pow_iff_left₀ (by positivity) ha (by decide : 3 ≠ 0)).1
  have cube : ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 = n := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : 3 ≠ 0)
  rw [cube]
  exact hn

lemma packable_le_one_of_volume_le_three {n k : ℕ} (hn : n ≤ 3)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 1 := by
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have bound := packable_spread (r := 1/4)
    (edge_le_of_volume (by norm_num) (by linarith : (n : ℝ) ≤ (1 + 2*(1/4:ℝ))^3)) h
  by_contra! hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg k), hk']

lemma packable_le_two_of_volume_le_four {n k : ℕ} (hn : n ≤ 4)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 2 := by
  have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have bound := packable_spread (r := 3/10)
    (edge_le_of_volume (by norm_num) (by linarith : (n : ℝ) ≤ (1 + 2*(3/10:ℝ))^3)) h
  by_contra! hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hk') (Nat.cast_nonneg k), hk']

lemma packable_le_eight {e : ℝ} {k : ℕ} (he : e ≤ 4309 / 2000)
    (h : Packable e k) : k ≤ 8 := by
  classical
  obtain ⟨c, hwall, hsep⟩ := h
  let cell (i : Fin k) (t : Fin 3) : Bool := decide (c i t ≤ e / 2)
  have hinj : Function.Injective cell := by
    intro i j hcell
    by_contra hij
    have hcoord (t : Fin 3) : dist (c i t) (c j t) ≤ 2309 / 4000 := by
      have hs := congrFun hcell t
      obtain ⟨hil, hir⟩ := hwall i t
      obtain ⟨hjl, hjr⟩ := hwall j t
      rw [Real.dist_eq, abs_le]
      by_cases hi : c i t ≤ e / 2 <;> by_cases hj : c j t ≤ e / 2
      all_goals simp [cell, hi, hj] at hs
      all_goals constructor <;> linarith
    have hd : dist (c i) (c j) ^ 2 ≤ 3 * (2309 / 4000 : ℝ)^2 := calc
      _ = ∑ t : Fin 3, dist (c i t) (c j t)^2 := EuclideanSpace.dist_sq_eq _ _
      _ ≤ ∑ _t : Fin 3, (2309 / 4000 : ℝ)^2 := Finset.sum_le_sum fun t _ ↦
        (sq_le_sq₀ dist_nonneg (by norm_num)).2 (hcoord t)
      _ = _ := by norm_num
    have hge := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2 (hsep i j hij)
    linarith
  simpa using Fintype.card_le_of_injective cell hinj

lemma packable_le_eight_of_volume_le_ten {n k : ℕ} (hn : n ≤ 10)
    (h : Packable ((n : ℝ) ^ ((1 : ℝ) / 3)) k) : k ≤ 8 := by
  refine packable_le_eight ?_ h
  apply le_of_lt
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have hc : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
  rw [hc]
  have hn' : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  linarith

private lemma choose_cell (g : ℕ) (hg : 0 < g) {W y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ g * W) :
    ∃ q : Fin g, (q.val : ℝ) * W ≤ y ∧ y ≤ (q.val + 1 : ℝ) * W := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases h : (g : ℝ) * W ≤ y
    · exact ⟨Fin.last g, h, by simpa using hy'⟩
    · have hg' : 0 < g := by
        by_contra! hzero
        have : g = 0 := by omega
        subst g
        simp at h
        linarith
      obtain ⟨q, hlo, hhi⟩ := ih hg' (le_of_lt (lt_of_not_ge h))
      exact ⟨q.castSucc, hlo, hhi⟩

/-- Round each center into one of g³ boxes. A pair of boxes bounds each
coordinate difference by one more than the distance between their indices. -/
theorem packing_cells {e W : ℝ} {k g : ℕ} (hg : 0 < g) (hW : 0 < W) (he : e ≤ 1 + W)
    (h : Packable e k) : ∃ b : Fin k → Fin 3 → Fin g, ∀ i j, i ≠ j →
      (g : ℝ)^2 ≤ W^2 * ∑ t, ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2 := by
  classical
  obtain ⟨c, hw, hs⟩ := h
  have intervals (i : Fin k) (t : Fin 3) : ∃ q : Fin g,
      (q.val : ℝ) * W ≤ (g : ℝ) * (c i t - 1/2) ∧
      (g : ℝ) * (c i t - 1/2) ≤ (q.val + 1 : ℝ) * W := by
    obtain ⟨hleft, hright⟩ := hw i t
    exact choose_cell g hg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by
      exact mul_le_mul_of_nonneg_left (show c i t - 1/2 ≤ W by linarith) (Nat.cast_nonneg g))
  choose b hlo hhi using intervals
  refine ⟨b, ?_⟩
  intro i j hij
  have hcoord (t : Fin 3) : (g : ℝ) * dist (c i t) (c j t) ≤
      W * ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ) := by
    let a := (b i t).val
    let d := (b j t).val
    have h₁ : (a : ℝ) ≤ d + (Nat.dist a d : ℝ) := by exact_mod_cast Nat.dist_tri_right' a d
    have h₂ : (d : ℝ) ≤ a + (Nat.dist a d : ℝ) := by exact_mod_cast Nat.dist_tri_right a d
    change (g : ℝ) * dist (c i t) (c j t) ≤ W * ((Nat.dist a d + 1 : ℕ) : ℝ)
    rw [Real.dist_eq, show (g : ℝ) * |c i t - c j t| = |(g : ℝ) * (c i t - c j t)| by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g)], abs_le]
    push_cast
    have li : (a : ℝ) * W ≤ (g : ℝ) * (c i t - 1/2) := hlo i t
    have lj : (d : ℝ) * W ≤ (g : ℝ) * (c j t - 1/2) := hlo j t
    have ui : (g : ℝ) * (c i t - 1/2) ≤ (a + 1 : ℝ) * W := hhi i t
    have uj : (g : ℝ) * (c j t - 1/2) ≤ (d + 1 : ℝ) * W := hhi j t
    constructor
    · nlinarith only [li, uj, mul_le_mul_of_nonneg_right h₂ hW.le]
    · nlinarith only [lj, ui, mul_le_mul_of_nonneg_right h₁ hW.le]
  have hsquare : (1 : ℝ) ≤ dist (c i) (c j)^2 := by
    simpa using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg).2 (hs i j hij)
  calc
    (g : ℝ)^2 ≤ (g : ℝ)^2 * dist (c i) (c j)^2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (sq_nonneg (g : ℝ))
    _ = ∑ t, ((g : ℝ) * dist (c i t) (c j t))^2 := by
      rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ t, (W * ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ))^2 :=
      Finset.sum_le_sum fun t _ => (sq_le_sq₀ (by positivity) (by positivity)).2 (hcoord t)
    _ = _ := by simp only [mul_pow, Finset.mul_sum]

private theorem packing_quarter_cells {e W : ℝ} {k : ℕ} (hW : 0 < W)
    (he : e ≤ 1 + W) (h : Packable e k) : ∃ b : Fin k → Fin 3 → Fin 4, ∀ i j, i ≠ j →
      16 ≤ W^2 * ∑ t, ((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2 := by
  simpa only [Nat.cast_ofNat, show (4 : ℝ)^2 = 16 by norm_num] using
    (packing_cells (g := 4) (by decide) hW he h)

-- Encode a quarter cube with coordinates (x,y,z) as 16x + 4y + z.
-- Reflecting each axis puts the first center in one of eight anchor cubes.
-- For each anchor, a row of bit masks colors its possible neighbors:
-- bit v in mask c means that cube v may be given color c.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
theorem quarter_grid_exclusions :
    (∀ b : Fin 5 → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 24) ∧
    (∀ b : Fin 6 → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 20) := by
  let enc (p : Fin 3 → Fin 4) : Fin 64 :=
    ⟨(p 0).val * 16 + (p 1).val * 4 + (p 2).val, by have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega⟩
  let weight (a b : Fin 64) : ℕ :=
    (Nat.dist (a.val / 16) (b.val / 16) + 1)^2 +
    (Nat.dist (a.val / 4 % 4) (b.val / 4 % 4) + 1)^2 +
    (Nat.dist (a.val % 4) (b.val % 4) + 1)^2
  have digits (p : Fin 3 → Fin 4) :
      (enc p).val / 16 = (p 0).val ∧ (enc p).val / 4 % 4 = (p 1).val ∧
      (enc p).val % 4 = (p 2).val := by
    dsimp [enc]
    have := (p 0).isLt
    have := (p 1).isLt
    have := (p 2).isLt
    omega
  have hweight (p q : Fin 3 → Fin 4) :
      (∑ t, (Nat.dist (p t).val (q t).val + 1)^2) = weight (enc p) (enc q) := by
    obtain ⟨a,b,c⟩ := digits p
    obtain ⟨d,e,f⟩ := digits q
    simp only [weight, Fin.sum_univ_three, a,b,c,d,e,f]
  let flip (a x : Fin 4) : Fin 4 := if a < 2 then x else ⟨3 - x.val, by omega⟩
  have hflip : ∀ a x y, Nat.dist (flip a x).val (flip a y).val = Nat.dist x.val y.val := by
    decide
  let anchor : Fin 8 → Fin 64 := ![0, 1, 4, 5, 16, 17, 20, 21]
  have anchors : ∀ x y z : Fin 4, ∃ r, (flip x x).val * 16 + (flip y y).val * 4 +
      (flip z z).val = (anchor r).val := by decide
  have rule (k T : ℕ) (mask : Fin 8 → Fin k → ℕ)
      (cover : ∀ r v, T ≤ weight (anchor r) v → ∃ c, (mask r c).testBit v.val = true)
      (indep : ∀ r c (u : Fin 64), (mask r c).testBit u.val = true →
        ∀ v : Fin 64, (mask r c).testBit v.val = true → weight u v < T) :
      ∀ b : Fin (k + 2) → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
        (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < T := by
    intro b
    by_contra! bad
    let box (i : Fin (k + 2)) := enc (fun t => flip (b 0 t) (b i t))
    obtain ⟨r, hr⟩ := anchors (b 0 0) (b 0 1) (b 0 2)
    have h0 : box 0 = anchor r := Fin.ext hr
    have far (i j : Fin (k + 2)) (h : i ≠ j) : T ≤ weight (box i) (box j) := by
      dsimp only [box]
      rw [← hweight (fun t => flip (b 0 t) (b i t)) (fun t => flip (b 0 t) (b j t))]
      simpa only [hflip] using bad i j h
    choose col hc using fun i : Fin (k + 1) =>
      cover r (box i.succ) (by rw [← h0]; exact far 0 i.succ (Fin.succ_ne_zero i).symm)
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
    have hj := hc j
    rw [← heq] at hj
    exact (Nat.not_lt_of_ge (far i.succ j.succ (fun h => hne (Fin.succ_injective _ h))))
      (indep r (col i) (box i.succ) (hc i) (box j.succ) hj)
  constructor
  · let mask : Fin 8 → Fin 3 → ℕ := ![
      ![0x8000ec80e880c800, 0xeec000800000000, 0x7100100000000000],
      ![0x4000e000d0008000, 0x8ec8080000000000, 0x3110100000000000],
      ![0x800888088088000, 0xf640400000000000, 0x8e000800000000],
      ![0x48d000000000000, 0xf800800000000000, 0x100000000000000],
      ![0x888888008000080, 0xf400600040000000, 0x8000e800],
      ![0x3000500000001000, 0xc800800080008000, 0x4000],
      ![0x88080800000008, 0xc800800080008000, 0x800],
      ![0x8000000000000000, 0x0, 0x0]]
    apply rule 3 24 mask
    · dsimp only [mask, anchor, weight]
      decide +kernel
    · dsimp only [mask, weight]
      decide +kernel
  · let mask : Fin 8 → Fin 4 → ℕ := ![
      ![0x8400cc00e880, 0x7310320010000000, 0x8ce00c800080000, 0x8420480020800000],
      ![0x60006000d000, 0x66d000000000000, 0xc8808c8088000000, 0x3110110010000000],
      ![0x88008808808, 0x1761000000000000, 0xe800e400c0000000, 0x8e000c00080000],
      ![0xec80c80080000000, 0x4e000800000000, 0x1310100000000000, 0x1000000000000],
      ![0x8088808800008, 0x1000700060001000, 0xeec0840000000000, 0x8000ec80],
      ![0xc000c000e800, 0x1000300010001000, 0xec80080000000000, 0x100000000000000],
      ![0x88008008888, 0x4000c00080004000, 0x88c000800080000, 0xa400000000000000],
      ![0x8808000000000000, 0x800000008000, 0x5000000000000000, 0x0]]
    apply rule 4 20 mask
    · dsimp only [mask, anchor, weight]
      decide +kernel
    · dsimp only [mask, weight]
      decide +kernel

/- Ten occupied boxes force two of them into the same octant. Their local
coordinates must be opposite corners. For each corner pair the common
neighbors admit a seven-coloring, so eight further boxes cannot be mutually far. -/
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
theorem eighth_grid_exclusion (b : Fin 10 → Fin 3 → Fin 8) :
    ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 43 := by
  let enc (p : Fin 3 → Fin 8) : Fin 512 :=
    ⟨(p 0).val*64 + (p 1).val*8 + (p 2).val, by
      have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt; omega⟩
  let weight (a b : Fin 512) : ℕ :=
    (Nat.dist (a.val/64) (b.val/64)+1)^2 +
    (Nat.dist (a.val/8%8) (b.val/8%8)+1)^2 + (Nat.dist (a.val%8) (b.val%8)+1)^2
  have digits (p : Fin 3 → Fin 8) :
      (enc p).val/64 = (p 0).val ∧ (enc p).val/8%8 = (p 1).val ∧ (enc p).val%8 = (p 2).val := by
    dsimp [enc]
    have := (p 0).isLt; have := (p 1).isLt; have := (p 2).isLt
    omega
  have hw (p q : Fin 3 → Fin 8) : weight (enc p) (enc q) =
      (∑ t, (Nat.dist (p t).val (q t).val + 1)^2) := by
    obtain ⟨a,b,c⟩ := digits p
    obtain ⟨d,e,f⟩ := digits q
    simp only [weight, Fin.sum_univ_three, a,b,c,d,e,f]
  let flip (a x : Fin 8) : Fin 8 := if a < 4 then x else ⟨7-x.val, by omega⟩
  have hf : ∀ a x y, Nat.dist (flip a x).val (flip a y).val = Nat.dist x.val y.val := by decide
  have low : ∀ a x : Fin 8, decide (a<4) = decide (x<4) → (flip a x).val < 4 := by decide
  let first : Fin 4 → Fin 512 := ![0,3,24,27]
  let last : Fin 4 → Fin 512 := ![219,216,195,192]
  have corners : ∀ a b c d e f : Fin 4,
      43 ≤ (Nat.dist a.val d.val+1)^2+(Nat.dist b.val e.val+1)^2+(Nat.dist c.val f.val+1)^2 →
      ∃ r, ((first r).val=a.val*64+b.val*8+c.val ∧ (last r).val=d.val*64+e.val*8+f.val) ∨
           ((last r).val=a.val*64+b.val*8+c.val ∧ (first r).val=d.val*64+e.val*8+f.val) := by
    decide +kernel
  let classes : Fin 4 → Fin 7 → List (Fin 512) := ![
    ![[6, 7, 15, 23, 39, 71, 79, 135],
      [48, 56, 57, 58, 60, 120, 121, 184],
      [384, 448, 449, 450, 452, 456, 457, 464],
      [47, 54, 55, 61, 62, 63, 111, 119, 125, 126, 127, 183, 190, 191, 255, 311, 318, 319],
      [263, 327, 335, 390, 391, 399, 407, 423, 453, 454, 455, 461, 462, 463, 470, 471, 479, 487],
      [312, 376, 377, 432, 440, 441, 442, 480, 488, 489, 496, 497, 498, 504, 505, 506, 507, 508],
      [367, 375, 381, 382, 383, 431, 438, 439, 444, 445, 446, 447, 486, 493, 494, 495, 500, 501, 502, 503, 509, 510, 511]],
    ![[51, 52, 53, 57, 58, 59, 60, 61, 62, 108, 109, 116, 117, 122, 123, 124, 125, 126, 180, 181, 187, 188, 189, 252, 253, 315, 316],
      [332, 333, 387, 388, 389, 396, 397, 404, 405, 449, 450, 451, 452, 453, 454, 458, 459, 460, 461, 462, 467, 468, 469, 476, 477, 483, 484],
      [372, 378, 379, 380, 428, 435, 436, 441, 442, 443, 444, 445, 490, 491, 492, 497, 498, 499, 500, 501, 504, 505, 506, 507, 508, 509],
      [39, 45, 46, 47, 54, 55, 63, 95, 102, 103, 110, 111, 118, 119, 127, 159, 165, 166, 167, 173, 174, 175, 182, 183, 190, 191, 223, 230, 231, 237, 238, 239, 245, 246, 247, 254, 255, 295, 302, 303, 310, 311],
      [207, 215, 263, 270, 271, 277, 278, 279, 286, 287, 325, 326, 327, 334, 335, 341, 342, 343, 349, 350, 351, 358, 359, 390, 391, 398, 399, 406, 407, 413, 414, 415, 422, 423, 455, 463, 470, 471, 478, 479],
      [293, 294, 301, 308, 309, 317, 318, 319, 357, 364, 365, 366, 367, 373, 374, 375, 381, 382, 383, 420, 421, 429, 430, 431, 437, 438, 439, 446, 447, 485, 486, 487, 493, 494, 495, 502, 503, 510, 511],
      [151, 222]],
    ![[15, 23, 30, 31, 38, 39, 46, 47, 55, 87, 95, 101, 102, 103, 109, 110, 111, 119, 159, 166, 167, 174, 175, 231, 239, 287, 295],
      [343, 351, 358, 359, 399, 407, 414, 415, 421, 422, 423, 431, 455, 462, 463, 469, 470, 471, 476, 477, 478, 479, 484, 485, 486, 487, 494, 495],
      [353, 360, 361, 408, 416, 417, 418, 424, 425, 426, 432, 456, 464, 465, 472, 473, 474, 480, 481, 482, 483, 488, 489, 490, 491, 496, 497],
      [45, 53, 54, 60, 61, 62, 63, 116, 117, 118, 123, 124, 125, 126, 127, 172, 173, 180, 181, 182, 183, 187, 188, 189, 190, 191, 237, 238, 244, 245, 246, 247, 251, 252, 253, 254, 255, 309, 310, 316, 317, 318],
      [249, 250, 298, 305, 306, 307, 312, 313, 314, 315, 362, 363, 368, 369, 370, 371, 372, 376, 377, 378, 379, 380, 427, 433, 434, 435, 436, 440, 441, 442, 443, 444, 498, 499, 504, 505, 506, 507, 508],
      [294, 300, 301, 302, 303, 308, 311, 319, 357, 364, 365, 366, 367, 373, 374, 375, 381, 382, 383, 420, 428, 429, 430, 437, 438, 439, 445, 446, 447, 492, 493, 500, 501, 502, 503, 509, 510, 511],
      [186, 243]],
    ![[63, 119, 126, 127, 175, 183, 189, 190, 191, 231, 239, 246, 247, 252, 253, 254, 255, 295, 302, 303, 309, 310, 311, 316, 317, 318, 319, 375, 382, 383],
      [71, 135, 143, 198, 199, 207, 215, 262, 263, 269, 270, 271, 278, 279, 287, 325, 326, 327, 333, 334, 335, 342, 343, 351, 390, 391, 399],
      [120, 184, 185, 240, 248, 249, 250, 297, 304, 305, 306, 312, 313, 314, 315, 360, 361, 368, 369, 370, 376, 377, 378, 379, 432, 440, 441],
      [340, 341, 349, 350, 389, 396, 397, 398, 404, 405, 406, 407, 412, 413, 414, 415, 421, 422, 452, 453, 454, 455, 459, 460, 461, 462, 463, 467, 468, 469, 470, 471, 475, 476, 477, 478, 479, 484, 485, 486, 487],
      [354, 362, 363, 371, 417, 418, 419, 424, 425, 426, 427, 428, 433, 434, 435, 436, 442, 443, 473, 474, 480, 481, 482, 483, 488, 489, 490, 491, 492, 496, 497, 498, 499, 500, 504, 505, 506, 507, 508],
      [294, 301, 308, 356, 357, 358, 359, 364, 365, 366, 367, 372, 373, 374, 380, 381, 420, 423, 429, 430, 431, 437, 438, 439, 444, 445, 446, 447, 493, 494, 495, 501, 502, 503, 509, 510, 511],
      [411, 466]]]
  have cover : ∀ r v, 43 ≤ weight (first r) v → 43 ≤ weight (last r) v →
      ∃ c, v ∈ classes r c := by
    dsimp only [first,last,classes,weight]
    decide +kernel
  have indep : ∀ r c, ((classes r c).all fun u =>
      (classes r c).all fun v => decide (weight u v < 43)) = true := by
    dsimp only [classes,weight]
    decide +kernel
  classical
  by_contra! bad
  let oct (i : Fin 10) (t : Fin 3) : Bool := decide (b i t < 4)
  obtain ⟨l,m,hlm,hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt oct (by decide)
  let p (i : Fin 10) (t : Fin 3) := flip (b l t) (b i t)
  let box (i : Fin 10) := enc (p i)
  have far (i j : Fin 10) (h : i ≠ j) : 43 ≤ weight (box i) (box j) := by
    change 43 ≤ weight (enc (p i)) (enc (p j))
    rw [hw]
    simpa only [p,hf] using bad i j h
  let lc (t : Fin 3) : Fin 4 := ⟨(p l t).val, low _ _ rfl⟩
  let mc (t : Fin 3) : Fin 4 := ⟨(p m t).val, low _ _ (congrFun hsame t)⟩
  have hlmw := far l m hlm
  change 43 ≤ weight (enc (p l)) (enc (p m)) at hlmw
  rw [hw,Fin.sum_univ_three] at hlmw
  obtain ⟨r,hanchor⟩ := corners (lc 0) (lc 1) (lc 2) (mc 0) (mc 1) (mc 2) hlmw
  let rest : Finset (Fin 10) := (Finset.univ.erase l).erase m
  have memm : m ∈ (Finset.univ.erase l : Finset (Fin 10)) := by simp [hlm.symm]
  have room : rest.card = 8 := by
    simp only [rest,Finset.card_erase_of_mem memm,Finset.card_erase_of_mem (Finset.mem_univ l)]
    decide
  have assign (u : rest) : ∃ c, box u ∈ classes r c := by
    have hu := u.property
    simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at hu
    have leftDist := far l u hu.2.symm
    have rightDist := far m u hu.1.symm
    rcases hanchor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply cover r
      · rw [show first r = box l from Fin.ext h1]; exact leftDist
      · rw [show last r = box m from Fin.ext h2]; exact rightDist
    · apply cover r
      · rw [show first r = box m from Fin.ext h2]; exact rightDist
      · rw [show last r = box l from Fin.ext h1]; exact leftDist
  choose col hc using assign
  obtain ⟨u,v,huv,hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by
    simp only [Fintype.card_coe,room,Fintype.card_fin]; decide)
  have h := hc v
  rw [← hcol] at h
  exact (Nat.not_lt_of_ge (far u v (fun he => huv (Subtype.ext he)))) (of_decide_eq_true ((List.all_eq_true.mp (List.all_eq_true.mp (indep r (col u)) _ (hc u))) _ h))

private lemma edge_le_one_add {x W : ℝ} (hx : 0 ≤ x) (hW : 0 ≤ W)
    (h : x ≤ (1 + W)^3) : x ^ (1/3 : ℝ) ≤ 1 + W := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  have hc : (x ^ (1/3 : ℝ)) ^ 3 = x := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := x) hx (by decide : (3 : ℕ) ≠ 0)
  rwa [hc]

private lemma excluded_by_grid {k T : ℕ} {W e : ℝ} (hW : 0 < W) (he : e ≤ 1 + W)
    (hlimit : W^2 * (T : ℝ) < 16)
    (hex : ∀ b : Fin k → Fin 3 → Fin 4, ∃ i j, i ≠ j ∧
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < T + 1) : ¬ Packable e k := by
  intro h
  obtain ⟨b, hb⟩ := packing_quarter_cells hW he h
  obtain ⟨i, j, hij, hsmall⟩ := hex b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ (T : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp hsmall
  exact hlimit.not_ge ((hb i j hij).trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg W)))

theorem no_five_at_six : ¬ Packable ((6 : ℝ) ^ (1/3 : ℝ)) 5 :=
  excluded_by_grid (T := 23) (W := 818/1000) (by norm_num)
    (edge_le_one_add (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    quarter_grid_exclusions.1

theorem no_six_at_seven : ¬ Packable ((7 : ℝ) ^ (1/3 : ℝ)) 6 :=
  excluded_by_grid (T := 19) (W := 913/1000) (by norm_num)
    (edge_le_one_add (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    quarter_grid_exclusions.2

theorem packable_count_le_64 {n k : ℕ} (hn : n ≤ 34)
    (h : Packable ((n : ℝ) ^ (1/3 : ℝ)) k) : k ≤ 64 := by
  have hn' : (n : ℝ) ≤ 34 := by exact_mod_cast hn
  have hedge : (n : ℝ) ^ (1/3 : ℝ) ≤ 1 + 9/4 :=
    edge_le_one_add (by positivity) (by norm_num) (by linarith)
  obtain ⟨b, hb⟩ := packing_quarter_cells (W := 9/4) (by norm_num) hedge h
  have hinj : Function.Injective b := by
    intro i j heq
    by_contra hij
    have hbad := hb i j hij
    rw [heq] at hbad
    norm_num at hbad
  simpa using Fintype.card_le_of_injective b hinj

/-- The eight-by-eight-by-eight grid excludes ten centers at volume eleven. -/
theorem no_ten_at_eleven : ¬ Packable ((11 : ℝ) ^ (1/3 : ℝ)) 10 := by
  intro h
  have he : (11 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 153/125 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 8) (W := 153/125) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := eighth_grid_exclusion b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 42 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 42)
  have limit : (153/125 : ℝ)^2 * 42 < 64 := by norm_num
  have lower : 64 ≤ (153/125 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (8 : ℝ)^2 = 64 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- Nine centers attain the maximum at volume eleven. -/
theorem exact_at_eleven : a 11 = data.getD 10 0 := by
  apply value_of_attained_bound (table_packable 11 (by decide) (by decide))
  intro k hk
  change k ≤ 9
  by_contra! hlarge
  exact no_ten_at_eleven (packable_mono (by decide : 11 ≤ 11) (by omega) hk)


/- For volume twelve, use 16 cells per axis. Three centers in one octant
force a close pair. Of the remaining octant occupancies, each contains one
of six forbidden patterns up to an isometry of the cube.

The six certificates below consist solely of integer-interval cuts and
leaf inequalities. A code less than 100 selects a pair of centers by its
two decimal digits. A code 100 + stride*q + m splits the q-th coordinate
after m (stride is 16 or 32, as specified by the grid). Each leaf excludes the indicated pair even at its greatest
possible coordinate separations. The kernel checks both children of
every cut. -/

-- Each row selects a center, each column its grid coordinate.
private lemma score_upper {a b l h m n : ℕ}
    (hal : l ≤ a) (hah : a ≤ h) (hbl : m ≤ b) (hbh : b ≤ n) :
    (Nat.dist a b + 1)^2 ≤ (max (h-m) (n-l) + 1)^2 := by
  apply Nat.pow_le_pow_left
  simp only [Nat.dist]
  omega

-- Given a feasible configuration, some box on the pending stack still contains it.
private theorem interval_certificate (k threshold stride : ℕ) (init : ℕ → ℕ × ℕ) (w : List ℕ) (p : ℕ → ℕ)
    (far : ∀ i j, i < j → j < k →
      threshold ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
        (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
        (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2)
    (inside : ∀ q, q < 3*k → (init q).1 ≤ p q ∧ p q ≤ (init q).2) :
    let part (s : ℕ → ℕ × ℕ) (i j t : ℕ) :=
      (max ((s (3*i+t)).2 - (s (3*j+t)).1) ((s (3*j+t)).2 - (s (3*i+t)).1) + 1)^2
    let step (stack : List (ℕ → ℕ × ℕ)) (code : ℕ) :=
      match stack with
      | [] => []
      | s :: tail =>
        if code < 100 then
          let i := code%10
          let j := code/10
          if i < j ∧ j < k ∧ part s i j 0 + part s i j 1 + part s i j 2 < threshold
          then tail else stack
        else
          let q := (code-100)/stride
          let m := (code-100)%stride
          Function.update s q ((s q).1, min (s q).2 m) ::
            Function.update s q (max (s q).1 (m+1), (s q).2) :: tail
    (w.foldl step [init]).isEmpty = false := by
  intro part step
  let fits (s : ℕ → ℕ × ℕ) := ∀ q, q < 3 * k →
    (s q).1 ≤ p q ∧ p q ≤ (s q).2
  let live (st : List (ℕ → ℕ × ℕ)) := ∃ s ∈ st, fits s
  have advance (st : List (ℕ → ℕ × ℕ)) (tok : ℕ) (h : live st) : live (step st tok) := by
    obtain ⟨u,hu,good⟩ := h
    rcases st with _ | ⟨s,tail⟩
    · simp at hu
    · simp only [List.mem_cons] at hu
      dsimp only [step]
      split_ifs with htok hbad
      · rcases hu with rfl | hu
        · obtain ⟨hij,hj,hscore⟩ := hbad
          have bound (t : ℕ) (ht : t ≤ 2) :
              (Nat.dist (p (3*(tok%10)+t)) (p (3*(tok/10)+t))+1)^2 ≤ part u (tok%10) (tok/10) t := by
            obtain ⟨ha,hb⟩ := good (3*(tok%10)+t) (by omega)
            obtain ⟨hc,hd⟩ := good (3*(tok/10)+t) (by omega)
            exact score_upper ha hb hc hd
          have h0 := bound 0 (by decide)
          simp only [Nat.add_zero] at h0
          have h1 := bound 1 (by decide)
          have h2 := bound 2 (by decide)
          have hf := far _ _ hij hj
          omega
        · exact ⟨u,hu,good⟩
      · exact ⟨u,List.mem_cons.mpr hu,good⟩
      · rcases hu with rfl | hu
        · let k := (tok-100)/stride
          let m := (tok-100)%stride
          by_cases hh : p k ≤ m
          · refine ⟨_,List.mem_cons_self,?_⟩
            intro q hq
            by_cases hqk : q = k
            · subst q
              simpa [k,m] using And.intro (good k hq).1 (le_min (good k hq).2 hh)
            · simpa [Function.update_of_ne hqk,k] using good q hq
          · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
            intro q hq
            by_cases hqk : q = k
            · subst q
              simpa [k,m] using And.intro (max_le (good k hq).1 (Nat.succ_le_of_lt (by omega : m < p k))) (good k hq).2
            · simpa [Function.update_of_ne hqk,k] using good q hq
        · exact ⟨u,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),good⟩
  have all (xs : List ℕ) (st : List (ℕ → ℕ × ℕ)) (h : live st) : live (xs.foldl step st) := by
    induction xs generalizing st with
    | nil => exact h
    | cons k ks ih => exact ih _ (advance st k h)
  obtain ⟨u,hum,_⟩ := all w [init] ⟨init, by simp, inside⟩
  cases he : w.foldl step [init] with
  | nil => simp [he] at hum
  | cons => rfl

private theorem six_obstructions (pat : List ℕ) (w : List ℕ) (p : ℕ → ℕ)
    (far : ∀ i j, i < j → j < pat.length →
      154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
        (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
        (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2)
    (inside : ∀ q, q < 3*pat.length →
      8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
      p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) :
    let init (q : ℕ) := (8 * (pat[q/3]! / 2^(q%3) % 2), 8 * (pat[q/3]! / 2^(q%3) % 2) + 7)
    let part (s : ℕ → ℕ × ℕ) (i j t : ℕ) :=
      (max ((s (3*i+t)).2 - (s (3*j+t)).1) ((s (3*j+t)).2 - (s (3*i+t)).1) + 1)^2
    let step (stack : List (ℕ → ℕ × ℕ)) (code : ℕ) :=
      match stack with
      | [] => []
      | s :: tail =>
        if code < 100 then
          let i := code%10
          let j := code/10
          if i < j ∧ j < pat.length ∧ part s i j 0 + part s i j 1 + part s i j 2 < 154
          then tail else stack
        else
          let q := (code-100)/16
          let m := (code-100)%16
          Function.update s q ((s q).1, min (s q).2 m) ::
            Function.update s q (max (s q).1 (m+1), (s q).2) :: tail
    (w.foldl step [init]).isEmpty = false := by
  exact interval_certificate pat.length 154 16 _ w p far inside

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem interval_patterns : ∀ pat ∈ ([[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
        p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) → False := by
  intro pat hp p far inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have hh := six_obstructions [6,6,7,7] (List.flatten [
        [151,104,10,205,20,253,30,150,271,226,32,268,287,242,32,284,175,128,10,143,192,10,208,20,254,30,32,20,126,143,30,190,208,20,254,30,32,10,10,32,236,290,32,175,128,10,143,20],
        [190,208,20,254,30,32,10,126,143,192,10,208,20,254,30,32,30,10,32,32,220,274,32,287,242,32,284,175,128,10,143,30,190,208,20,254,30,32,10,126,143,192,10,208,20,254,30,32],
        [20,10,32,236,290,32,175,128,10,143,192,10,208,20,254,30,32,30,126,143,20,190,208,20,254,30,32,10,10,32,32,10,102,152,10,205,21,253,31,271,226,32,268,287,242,32,284,175],
        [128,10,191,31,142,208,21,254,31,32,10,126,191,144,10,208,21,254,31,32,21,10,32,236,290,32,175,128,10,191,144,10,208,21,254,31,32,31,126,191,21,142,208,21,254,31,32,10],
        [10,32,32,220,274,32,287,242,32,284,175,128,10,191,144,10,208,21,254,31,32,21,126,191,31,142,208,21,254,31,32,10,10,32,236,290,32,175,128,10,191,21,142,208,21,254,31,32],
        [10,126,191,144,10,208,21,254,31,32,31,10,32,32,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [3,3,5,5,6,6,7] (List.flatten [
        [159,112,10,158,175,128,10,174,183,136,10,429,60,182,255,208,32,254,263,216,32,413,62,431,60,236,20,262,414,62,432,60,287,240,32,399,416,62,286,298,346,367,321,54,295,344,54,381],
        [51,65,64,317,343,296,54,333,41,64,65,54,65,64,32,62,238,217,32,20,32,32,214,284,31,413,63,431,60,264,32,285,31,415,63,399,287,242,32,418,63,252,318,43,366,53,54,32],
        [63,60,32,32,206,256,32,263,216,32,237,21,415,62,399,432,60,239,290,32,260,418,62,204,318,42,366,52,54,32,32,62,60,214,264,32,413,63,431,60,284,30,414,63,432,60,288,241],
        [32,286,265,32,30,32,238,399,416,63,298,346,367,321,54,295,344,54,381,51,65,64,317,343,296,54,333,41,64,65,54,65,64,63,32,32,32,10,134,184,10,429,61,255,208,32,266,284],
        [31,254,263,216,32,239,21,286,415,62,260,173,31,156,334,41,382,51,54,10,31,32,213,289,31,237,414,63,186,157,113,10,173,129,10,133,265,252,210,32,264,32,31,32,31,10,10,10],
        [31,32,32,32,31,206,218,236,21,256,32,263,216,32,242,21,285,415,62,185,156,114,10,172,21,10,10,21,32,214,286,31,238,289,32,414,63,212,173,21,156,334,41,382,51,54,10,21],
        [32,32,21,32,10,10,126,176,10,183,136,10,429,60,182,255,208,32,218,236,20,254,263,216,32,242,20,285,415,62,137,156,114,10,124,20,10,10,20,32,214,286,30,238,289,32,414,63],
        [212,125,20,156,114,10,178,10,180,138,10,20,10,10,20,32,32,32,20,206,266,284,30,256,32,263,216,32,239,20,286,415,62,260,125,30,156,114,10,178,10,180,138,10,30,10,10,30],
        [32,213,289,30,237,414,63,138,157,113,10,125,177,10,181,265,204,258,32,264,32,30,32,30,10,10,10,30,32,32,30,32,10,134,184,10,429,61,255,208,32,254,263,216,32,237,20,415],
        [62,399,61,432,61,239,290,32,260,418,62,252,210,32,218,32,62,32,32,62,214,264,32,413,63,431,61,284,31,414,63,432,61,288,241,32,286,265,32,31,32,238,399,63,416,63,343,296],
        [54,335,41,322,43,64,294,382,51,368,53,318,334,385,51,344,54,65,54,54,54,32,32,32,206,256,32,263,216,32,413,62,431,61,236,21,262,414,62,432,61,287,240,32,399,62,416,62],
        [286,343,296,54,335,41,322,42,64,294,382,51,368,52,318,334,385,51,344,54,65,54,54,54,32,238,217,32,21,32,32,214,284,30,413,63,431,61,264,32,285,30,415,63,399,61,287,242],
        [32,418,63,204,258,32,212,266,32,63,32,32,63,32,32,10,10,10,110,160,10,175,128,10,174,183,136,10,429,60,182,255,208,32,254,263,216,32,237,21,415,62,399,60,432,60,239,290],
        [32,260,418,62,252,210,32,218,32,62,32,32,62,214,264,32,413,63,431,60,284,30,414,63,432,60,288,241,32,286,265,32,30,32,238,399,63,416,63,343,296,54,335,40,322,43,64,294],
        [382,50,368,53,318,334,385,50,344,54,65,54,54,54,32,32,32,206,256,32,263,216,32,413,62,431,60,236,20,262,414,62,432,60,287,240,32,399,62,416,62,286,343,296,54,335,40,322],
        [42,64,294,382,50,368,52,318,334,385,50,344,54,65,54,54,54,32,238,217,32,20,32,32,214,284,31,413,63,431,60,264,32,285,31,415,63,399,60,287,242,32,418,63,204,258,32,212],
        [266,32,63,32,32,63,32,32,10,134,184,10,429,61,255,208,32,218,236,21,254,263,216,32,242,21,285,415,62,185,108,162,10,172,21,10,10,21,32,214,286,31,238,289,32,414,63,212],
        [173,21,108,162,10,130,10,132,186,10,21,10,10,21,32,32,32,21,206,266,284,31,256,32,263,216,32,239,21,286,415,62,260,173,31,108,162,10,130,10,132,186,10,31,10,10,31,32],
        [213,289,31,237,414,63,186,109,161,10,173,129,10,133,265,204,258,32,264,32,31,32,31,10,10,10,31,32,32,31,32,10,10,126,176,10,183,136,10,429,60,182,255,208,32,266,284,30],
        [254,263,216,32,239,20,286,415,62,260,125,30,108,334,40,382,50,54,10,30,32,213,289,30,237,414,63,138,109,161,10,125,177,10,181,265,252,210,32,264,32,30,32,30,10,10,10,30],
        [32,32,32,30,206,218,236,20,256,32,263,216,32,242,20,285,415,62,137,108,162,10,124,20,10,10,20,32,214,286,30,238,289,32,414,63,212,125,20,108,334,40,382,50,54,10,20,32],
        [32,20,32,10,134,184,10,429,61,255,208,32,254,263,216,32,413,62,431,61,236,21,262,414,62,432,61,287,240,32,399,416,62,286,298,346,367,321,54,295,344,54,381,50,65,64,317,343],
        [296,54,333,40,64,65,54,65,64,32,62,238,217,32,21,32,32,214,284,30,413,63,431,61,264,32,285,30,415,63,399,287,242,32,418,63,252,318,43,366,53,54,32,63,61,32,32,206],
        [256,32,263,216,32,237,20,415,62,399,432,61,239,290,32,260,418,62,204,318,42,366,52,54,32,32,62,61,214,264,32,413,63,431,61,284,31,414,63,432,61,288,241,32,286,265,32,31],
        [32,238,399,416,63,298,346,367,321,54,295,344,54,381,50,65,64,317,343,296,54,333,40,64,65,54,65,64,63,32,32,32,10,10,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [1,2,3,3,4,5,5,6,6] (List.flatten [
        [255,208,32,154,254,153,271,224,32,122,270,121,279,232,32,278,399,352,65,298,398,297,407,360,65,380,52,406,431,384,65,136,118,135,111,30,430,134,487,440,87,486,511,464,87,312,294,476],
        [72,311,335,64,510,527,480,87,184,150,183,175,31,310,526,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30,31,30,31,337,292,397,64,132,429,60,64,60,64,117,133],
        [149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178],
        [31,180,405,428,60,293,396,64,354,65,362,65,386,52,429,60,65,64,63,31,30,30,31,31,32,31,269,30,32,485,81,508,525,81,84,81,253,31,269,30,31,396,405,60,429,60,64,60],
        [252,269,30,31,30,81,87,84,81,31,81,84,87,84,64,84,462,477,73,313,295,442,525,182,175,31,81,81,87,75,64,74,87,87,438,488,87,511,464,87,525,83,314,296,510,313,295,490],
        [477,182,175,31,71,71,87,85,64,84,87,64,84,462,311,335,64,294,479,528,87,184,150,183,175,31,310,512,87,478,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30],
        [31,30,31,337,292,397,64,132,429,60,64,60,64,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31],
        [32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,405,428,60,293,396,64,354,65,362,65,386,52,429,60,65,64,63,31,30,30,31,31,32,31,269,30,32,437,71,460,477],
        [71,74,71,253,31,269,30,31,396,405,60,429,60,64,60,252,269,30,31,30,71,87,74,71,31,71,74,64,74,87,87,60,65,60,30,60,382,137,119,361,65,52,30,50,65,65,358,428],
        [63,408,65,429,63,432,386,65,295,396,309,462,76,510,86,87,64,65,64,382,135,111,30,119,50,30,50,65,65,64,65,64,350,297,400,65,407,360,65,381,53,406,431,136,118,384,65,135],
        [111,30,132,430,60,65,60,60,30,60,382,434,65,137,119,276,295,348,309,462,75,510,85,87,54,65,54,53,30,50,65,65,358,408,65,428,62,432,385,65,430,137,119,409,65,62,30,60],
        [65,382,135,111,30,118,134,487,440,87,486,511,464,87,312,294,476,72,311,335,54,510,527,480,87,184,150,183,175,31,310,526,182,113,116,269,30,148,253,31,30,31,30,177,148,253,31,116],
        [269,30,31,30,31,337,292,349,54,132,381,50,54,50,54,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253,269,277,252,31,30,32,31,32,234,253,269,277,252,31,30],
        [32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,357,380,50,293,348,54,402,65,410,65,434,62,381,50,65,54,53,31,30,30,31,31,32,31,269,30,32,485,81],
        [508,525,81,84,81,253,31,269,30,31,348,357,50,381,50,54,50,252,269,30,31,30,81,87,84,81,31,81,84,87,84,54,84,462,477,73,313,295,442,525,182,175,31,81,81,87,76,54],
        [74,87,87,438,488,87,511,464,87,525,83,314,296,510,313,295,490,477,182,175,31,71,71,87,86,54,84,87,54,84,462,311,335,54,294,479,528,87,184,150,183,175,31,310,512,87,478,182],
        [113,116,269,30,148,253,31,30,31,30,177,148,253,31,116,269,30,31,30,31,337,292,349,54,132,381,50,54,50,54,117,133,149,181,210,253,269,225,32,277,252,31,30,32,31,32,226,253],
        [269,277,252,31,30,32,31,32,234,253,269,277,252,31,30,32,31,32,253,269,277,252,31,30,252,148,268,114,30,116,132,178,31,180,357,380,50,293,348,54,402,65,410,65,434,62,381,50],
        [65,54,53,31,30,30,31,31,32,31,269,30,32,437,71,460,477,71,74,71,253,31,269,30,31,348,357,50,381,50,54,50,252,269,30,31,30,71,87,74,71,31,71,74,54,74,87,87],
        [50,30,50,65,65,54,65,32,230,280,32,399,352,65,410,428,63,298,398,297,407,360,65,383,53,430,135,404,269,63,151,252,181,478,73,526,83,87,31,32,31,63,60,65,357,433,63,381],
        [134,111,118,109,353,50,133,282,117,268,30,151,252,176,31,182,149,210,32,226,32,228,116,269,30,32,30,32,31,31,32,31,30,63,50,50,30,50,50,65,65,64,65,64,63,350,297,362],
        [380,53,400,65,407,360,65,386,53,429,134,111,118,281,116,269,30,32,30,53,30,60,60,65,358,430,63,382,135,433,65,356,269,53,151,252,181,478,73,526,83,87,31,32,31,53,50,65],
        [65,53,54,65,32,30,32,30,222,121,272,32,279,232,32,278,399,352,65,362,380,52,298,398,297,407,360,65,386,52,429,134,111,60,118,233,116,221,20,32,20,52,20,60,65,358,430,62],
        [382,135,433,65,356,221,52,252,151,210,32,274,32,177,276,181,31,234,32,52,32,31,31,32,52,50,65,65,64,65,64,52,350,297,410,428,62,400,65,407,360,65,383,52,430,135,404,221],
        [62,252,151,210,32,274,32,177,276,181,31,234,32,62,32,31,31,32,62,60,65,357,433,62,381,134,111,50,118,113,50,349,133,296,234,117,220,20,252,151,210,32,274,32,177,276,181,31],
        [116,221,20,32,20,32,31,31,32,20,62,54,50,50,20,50,65,65,62,54,65,32,230,280,32,399,352,65,298,398,297,407,360,65,381,52,406,431,136,118,384,65,135,111,132,430,60,65],
        [60,20,60,20,60,382,434,65,137,119,228,396,295,337,354,65,404,309,64,362,65,52,65,64,64,65,52,20,50,65,65,358,408,65,428,63,432,385,65,430,137,119,409,65,63,20,60,65],
        [382,135,111,118,134,487,440,87,479,73,466,76,510,526,183,311,482,73,281,151,175,81,148,253,31,32,31,31,73,84,81,87,87,438,526,83,512,86,462,478,183,311,529,83,490,282,152,253],
        [151,175,71,148,180,252,31,210,32,220,108,116,274,32,177,228,133,20,354,50,357,50,381,50,65,32,31,20,20,32,31,31,31,32,31,83,83,74,71,87,87,87,50,20,20,50,65,65],
        [64,65,64,350,297,400,65,407,360,65,380,53,406,431,384,65,136,118,135,111,430,134,487,440,87,479,73,466,75,510,526,183,311,482,73,281,151,175,81,148,253,31,32,31,31,73,84,81],
        [87,87,438,526,83,512,85,462,478,183,311,529,83,490,282,152,253,151,175,71,148,180,252,31,210,32,220,108,116,274,32,177,228,133,20,402,60,405,60,429,60,65,32,31,20,20,32,31],
        [31,31,32,31,83,83,74,71,87,87,87,60,65,20,60,20,60,382,137,119,361,65,53,20,50,65,65,358,428,62,408,65,429,62,432,386,65,348,295,337,402,65,356,309,54,410,65,430],
        [62,65,65,54,54,65,382,135,111,119,50,20,20,50,65,65,54,65,32,20,32,31,32,31,206,153,256,32,271,224,32,122,270,121,279,232,32,278,399,352,65,298,398,297,407,360,65,381],
        [53,406,431,136,118,384,65,135,111,132,430,60,65,60,30,60,30,60,382,434,65,137,119,276,396,295,337,354,65,404,309,64,362,65,53,65,64,64,65,53,30,50,65,65,358,408,65,428],
        [62,432,385,65,430,137,119,409,65,62,30,60,65,382,135,111,118,134,487,440,87,479,72,466,76,510,526,183,311,482,72,233,151,175,81,148,205,21,32,21,21,72,84,81,87,87,438,526],
        [82,512,86,462,478,183,311,529,82,490,234,152,205,151,175,71,148,180,204,21,258,32,268,108,116,226,32,177,276,133,30,354,50,357,50,381,50,65,32,21,30,30,32,21,21,21,32,21],
        [82,82,74,71,87,87,87,50,30,30,50,65,65,64,65,64,350,297,400,65,407,360,65,380,52,406,431,384,65,136,118,135,111,430,134,487,440,87,479,72,466,75,510,526,183,311,482,72],
        [233,151,175,81,148,205,21,32,21,21,72,84,81,87,87,438,526,82,512,85,462,478,183,311,529,82,490,234,152,205,151,175,71,148,180,204,21,258,32,268,108,116,226,32,177,276,133,30],
        [402,60,405,60,429,60,65,32,21,30,30,32,21,21,21,32,21,82,82,74,71,87,87,87,60,65,30,60,30,60,382,137,119,361,65,52,30,50,65,65,358,428,63,408,65,429,63,432],
        [386,65,348,295,337,402,65,356,309,54,410,65,430,63,65,65,54,54,65,382,135,111,119,50,30,30,50,65,65,54,65,32,230,280,32,399,352,65,362,380,53,298,398,297,407,360,65,386],
        [53,429,134,111,60,118,281,116,269,30,32,30,53,30,60,65,358,430,63,382,135,433,65,356,269,53,204,151,258,32,226,32,177,228,181,21,282,32,53,32,21,21,32,53,50,65,65,64],
        [65,64,53,350,297,410,428,63,400,65,407,360,65,383,53,430,135,404,269,63,204,151,258,32,226,32,177,228,181,21,282,32,63,32,21,21,32,63,60,65,357,433,63,381,134,111,50,118],
        [113,50,349,133,296,282,117,268,30,204,151,258,32,226,32,177,228,181,21,116,269,30,32,30,32,21,21,32,30,63,54,50,50,30,50,65,65,63,54,65,32,30,32,30,222,121,272,32],
        [279,232,32,278,399,352,65,410,428,62,298,398,297,407,360,65,383,52,430,135,404,221,62,151,204,181,478,72,526,82,87,21,32,21,62,60,65,357,433,62,381,134,111,118,109,353,50,133],
        [234,117,220,20,151,204,176,21,182,149,258,32,274,32,276,116,221,20,32,20,32,21,21,32,21,20,62,50,50,20,50,50,65,65,64,65,64,62,350,297,362,380,52,400,65,407,360,65],
        [386,52,429,134,111,118,233,116,221,20,32,20,52,20,60,60,65,358,430,62,382,135,433,65,356,221,52,151,204,181,478,72,526,82,87,21,32,21,52,50,65,65,52,54,65,32,230,280],
        [32,399,352,65,298,398,297,407,360,65,380,53,406,431,384,65,136,118,135,111,20,430,134,487,440,87,486,511,464,87,312,294,476,73,311,335,64,510,527,480,87,184,150,183,175,21,310,526],
        [182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,397,64,132,429,60,64,60,64,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282,32,204],
        [148,220,114,20,116,132,178,21,180,405,428,60,293,396,64,354,65,362,65,386,53,429,60,65,64,62,21,20,20,21,21,32,21,221,20,32,485,81,508,525,81,84,81,205,21,221,20,21],
        [396,405,60,429,60,64,60,204,221,20,21,20,81,87,84,81,21,81,84,87,84,64,84,462,477,72,313,295,442,525,182,175,21,81,81,87,75,64,74,87,87,438,488,87,511,464,87,525],
        [82,314,296,510,313,295,490,477,182,175,21,71,71,87,85,64,84,87,64,84,462,311,335,64,294,479,528,87,184,150,183,175,21,310,512,87,478,182,113,116,221,20,148,205,21,20,21,20],
        [177,148,205,21,116,221,20,21,20,21,337,292,397,64,132,429,60,64,60,64,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282,32,204,148,220,114,20,116,132,178,21,180,405,428],
        [60,293,396,64,354,65,362,65,386,53,429,60,65,64,62,21,20,20,21,21,32,21,221,20,32,437,71,460,477,71,74,71,205,21,221,20,21,396,405,60,429,60,64,60,204,221,20,21],
        [20,71,87,74,71,21,71,74,64,74,87,87,60,65,60,20,60,382,137,119,361,65,53,20,50,65,65,358,428,62,408,65,429,62,432,386,65,295,396,309,462,76,510,86,87,64,65,64],
        [382,135,111,20,119,50,20,50,65,65,64,65,64,350,297,400,65,407,360,65,381,52,406,431,136,118,384,65,135,111,20,132,430,60,65,60,60,20,60,382,434,65,137,119,228,295,348,309],
        [462,75,510,85,87,54,65,54,52,20,50,65,65,358,408,65,428,63,432,385,65,430,137,119,409,65,63,20,60,65,382,135,111,20,118,134,487,440,87,486,511,464,87,312,294,476,73,311],
        [335,54,510,527,480,87,184,150,183,175,21,310,526,182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,349,54,132,381,50,54,50,54,117,133,149,181],
        [205,221,229,204,21,20,258,32,274,32,282,32,204,148,220,114,20,116,132,178,21,180,357,380,50,293,348,54,402,65,410,65,434,63,381,50,65,54,52,21,20,20,21,21,32,21,221,20],
        [32,485,81,508,525,81,84,81,205,21,221,20,21,348,357,50,381,50,54,50,204,221,20,21,20,81,87,84,81,21,81,84,87,84,54,84,462,477,72,313,295,442,525,182,175,21,81,81],
        [87,76,54,74,87,87,438,488,87,511,464,87,525,82,314,296,510,313,295,490,477,182,175,21,71,71,87,86,54,84,87,54,84,462,311,335,54,294,479,528,87,184,150,183,175,21,310,512],
        [87,478,182,113,116,221,20,148,205,21,20,21,20,177,148,205,21,116,221,20,21,20,21,337,292,349,54,132,381,50,54,50,54,117,133,149,181,205,221,229,204,21,20,258,32,274,32,282],
        [32,204,148,220,114,20,116,132,178,21,180,357,380,50,293,348,54,402,65,410,65,434,63,381,50,65,54,52,21,20,20,21,21,32,21,221,20,32,437,71,460,477,71,74,71,205,21,221],
        [20,21,348,357,50,381,50,54,50,204,221,20,21,20,71,87,74,71,21,71,74,54,74,87,87,50,20,50,65,65,54,65,32,20,32,21,32]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [1,1,2,2,4,4,7,7] (List.flatten [
        [159,112,10,158,167,120,10,166,183,136,10,182,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,342,359,312,54,332,40,358,383,336,54,382,447,400,76,478,72,464,74,414,434,60],
        [76,76,398,431,62,418,64,462,482,70,76,76,76,54,334,297,54,40,54,54,310,333,41,380,53,361,54,381,53,340,298,54,308,334,41,382,338,54,245,53,202,32,268,53,32,54,54,54],
        [54,54,294,344,54,359,312,54,333,43,381,51,356,292,346,54,314,54,334,43,382,51,54,54,54,310,380,50,360,54,384,337,54,382,345,54,50,54,334,447,400,76,478,72,464,75,414,434],
        [60,76,76,398,431,62,418,65,462,482,70,76,76,76,54,54,54,32,230,280,32,343,296,54,362,380,53,342,359,312,54,335,43,382,356,269,53,244,202,32,226,32,228,282,32,53,32,32],
        [53,54,309,385,53,333,41,54,54,54,53,294,314,332,43,344,54,359,312,54,338,43,381,51,54,310,382,53,334,385,54,308,269,43,244,202,32,226,32,228,282,32,43,32,32,43,54,54],
        [43,54,32,32,222,272,32,279,232,32,201,276,114,20,244,220,20,32,32,32,20,230,164,221,21,282,32,244,202,32,21,32,21,32,32,32,198,248,32,271,224,32,270,279,232,32,164,269],
        [31,276,196,250,32,31,32,32,31,230,249,282,32,312,360,54,53,43,30,32,32,222,272,32,279,232,32,278,343,296,54,362,380,52,342,359,312,54,335,42,382,356,221,52,196,250,32,274],
        [32,276,234,32,52,32,32,52,54,309,385,52,333,41,54,54,54,52,294,314,332,42,344,54,359,312,54,338,42,381,51,54,310,382,52,334,385,54,308,221,42,196,250,32,274,32,276,234],
        [32,42,32,32,42,54,54,42,54,32,230,280,32,343,296,54,342,359,312,54,332,40,358,383,336,54,382,447,400,76,478,73,464,74,414,434,60,76,76,398,431,63,418,64,462,482,70,76],
        [76,76,54,334,297,54,40,54,54,310,333,41,380,52,361,54,381,52,340,298,54,308,334,41,382,338,54,197,52,250,32,220,52,32,54,54,54,54,54,294,344,54,359,312,54,333,42,381],
        [51,356,292,346,54,314,54,334,42,382,51,54,54,54,310,380,50,360,54,384,337,54,382,345,54,50,54,334,447,400,76,478,73,464,75,414,434,60,76,76,398,431,63,418,65,462,482,70],
        [76,76,76,54,54,54,32,32,32,10,134,184,10,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,335,41,382,362,342,336,54,359,312,54,340,157,51,114,10,164,122,10,132,186],
        [10,51,10,10,51,309,185,156,41,10,41,54,51,53,54,294,382,51,334,384,54,314,344,54,359,312,54,276,333,43,54,43,310,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41],
        [54,43,54,54,32,230,280,32,343,296,54,335,41,382,356,312,54,340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,53,54,294,382,51,334,308,360,54,292,157,41,114,10,164,122],
        [10,132,186,10,41,10,10,41,43,54,54,32,32,222,272,32,279,232,32,164,221,21,276,244,202,32,21,32,32,21,230,201,282,32,114,20,244,220,20,32,32,20,32,32,32,198,248,32],
        [271,224,32,270,279,232,32,249,276,114,30,196,268,30,32,32,32,30,230,164,269,31,282,32,398,63,446,73,76,31,32,32,222,272,32,279,232,32,278,343,296,54,335,41,382,356,312,54],
        [340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,52,54,294,382,51,334,308,360,54,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41,42,54,54,32,230,280,32,343,296],
        [54,335,41,382,362,342,336,54,359,312,54,340,157,51,114,10,164,122,10,132,186,10,51,10,10,51,309,185,156,41,10,41,54,51,52,54,294,382,51,334,384,54,314,344,54,359,312,54],
        [228,333,42,54,42,310,292,157,41,114,10,164,122,10,132,186,10,41,10,10,41,54,42,54,54,32,32,32,10,10,118,168,10,183,136,10,182,247,200,32,223,21,270,246,224,32,279,232],
        [32,244,157,31,114,10,116,170,10,31,10,31,230,169,156,21,10,21,32,32,32,198,270,31,222,272,32,248,32,279,232,32,169,156,31,10,31,230,196,157,21,114,10,116,170,10,21,10],
        [21,32,32,32,10,134,184,10,247,200,32,223,21,270,246,224,32,279,232,32,169,156,21,10,21,230,244,157,31,114,10,116,170,10,31,10,31,32,32,32,198,270,31,222,272,32,248,32],
        [279,232,32,196,157,21,114,10,116,170,10,21,10,21,230,169,156,31,10,31,32,32,32,10,10,10,110,160,10,167,120,10,166,183,136,10,182,247,200,32,223,20,270,246,224,32,279,232],
        [32,121,108,20,10,20,230,244,109,30,162,10,164,122,10,30,10,30,32,32,32,198,270,30,222,272,32,248,32,279,232,32,196,109,20,162,10,164,122,10,20,10,20,230,121,108,30,10],
        [30,32,32,32,10,134,184,10,247,200,32,223,20,270,246,224,32,279,232,32,244,109,30,162,10,164,122,10,30,10,30,230,121,108,20,10,20,32,32,32,198,270,30,222,272,32,248,32],
        [279,232,32,121,108,30,10,30,230,196,109,20,162,10,164,122,10,20,10,20,32,32,32,10,10,118,168,10,183,136,10,182,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,335],
        [40,382,362,342,336,54,359,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,309,137,108,40,10,40,54,50,53,54,294,382,50,334,384,54,314,344,54,359,312,54,276,333],
        [43,54,43,310,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,54,43,54,54,32,230,280,32,343,296,54,335,40,382,356,312,54,340,109,50,162,10,116,170,10,180,138,10,50],
        [10,10,50,53,54,294,382,50,334,308,360,54,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,43,54,54,32,32,222,272,32,279,232,32,116,221,20,276,244,202,32,20,32,32],
        [20,230,201,282,32,162,21,244,220,21,32,32,21,32,32,32,198,248,32,271,224,32,270,279,232,32,249,276,162,31,196,268,31,32,32,32,31,230,116,269,30,282,32,398,63,446,73,76],
        [30,32,32,222,272,32,279,232,32,278,343,296,54,335,40,382,356,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,52,54,294,382,50,334,308,360,54,292,109,40,162,10],
        [116,170,10,180,138,10,40,10,10,40,42,54,54,32,230,280,32,343,296,54,335,40,382,362,342,336,54,359,312,54,340,109,50,162,10,116,170,10,180,138,10,50,10,10,50,309,137,108],
        [40,10,40,54,50,52,54,294,382,50,334,384,54,314,344,54,359,312,54,228,333,42,54,42,310,292,109,40,162,10,116,170,10,180,138,10,40,10,10,40,54,42,54,54,32,32,32,10],
        [134,184,10,247,200,32,246,271,224,32,270,279,232,32,278,343,296,54,342,359,312,54,332,41,358,383,336,54,382,447,400,76,478,72,464,74,414,434,61,76,76,398,431,62,418,64,462,482],
        [71,76,76,76,54,334,297,54,41,54,54,310,333,40,380,53,361,54,381,53,340,298,54,308,334,40,382,338,54,245,53,202,32,268,53,32,54,54,54,54,54,294,344,54,359,312,54,333],
        [43,381,50,356,292,346,54,314,54,334,43,382,50,54,54,54,310,380,51,360,54,384,337,54,382,345,54,51,54,334,447,400,76,478,72,464,75,414,434,61,76,76,398,431,62,418,65,462],
        [482,71,76,76,76,54,54,54,32,230,280,32,343,296,54,362,380,53,342,359,312,54,335,43,382,356,269,53,244,202,32,226,32,228,282,32,53,32,32,53,54,309,385,53,333,40,54,54],
        [54,53,294,314,332,43,344,54,359,312,54,338,43,381,50,54,310,382,53,334,385,54,308,269,43,244,202,32,226,32,228,282,32,43,32,32,43,54,54,43,54,32,32,222,272,32,279,232],
        [32,201,276,162,21,244,220,21,32,32,32,21,230,116,221,20,282,32,244,202,32,20,32,20,32,32,32,198,248,32,271,224,32,270,279,232,32,116,269,30,276,196,250,32,30,32,32,30],
        [230,249,282,32,312,360,54,53,43,31,32,32,222,272,32,279,232,32,278,343,296,54,362,380,52,342,359,312,54,335,42,382,356,221,52,196,250,32,274,32,276,234,32,52,32,32,52,54],
        [309,385,52,333,40,54,54,54,52,294,314,332,42,344,54,359,312,54,338,42,381,50,54,310,382,52,334,385,54,308,221,42,196,250,32,274,32,276,234,32,42,32,32,42,54,54,42,54],
        [32,230,280,32,343,296,54,342,359,312,54,332,41,358,383,336,54,382,447,400,76,478,73,464,74,414,434,61,76,76,398,431,63,418,64,462,482,71,76,76,76,54,334,297,54,41,54,54],
        [310,333,40,380,52,361,54,381,52,340,298,54,308,334,40,382,338,54,197,52,250,32,220,52,32,54,54,54,54,54,294,344,54,359,312,54,333,42,381,50,356,292,346,54,314,54,334,42],
        [382,50,54,54,54,310,380,51,360,54,384,337,54,382,345,54,51,54,334,447,400,76,478,73,464,75,414,434,61,76,76,398,431,63,418,65,462,482,71,76,76,76,54,54,54,32,32,32],
        [10,10,10]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [0,1,2,3,4,5,5,6,6,7] (List.flatten [
        [399,352,65,298,398,297,407,360,65,557,95,406,431,384,65,186,430,185,487,440,87,541,97,559,95,486,511,464,87,312,294,544,97,575,479,97,526,233,311,335,64,510,310,480,87,282,560,95],
        [103,122,138,159,167,61,182,269,31,280,271,31,279,199,223,82,230,254,32,277,573,93,361,396,338,64,292,428,170,61,258,31,156,61,31,64,64,65,95,93,82,222,21,256,32,276,574,93],
        [361,396,338,64,292,428,170,61,225,21,156,21,31,64,64,65,95,93,93,93,61,167,182,199,223,82,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,429,61,292,397,64],
        [61,64,61,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,337,292,397,64,180,429,61,64,61,64,573,133,181,252,229,32,485,82,508,525,82,84,82,31],
        [396,405,61,429,61,64,61,181,252,229,32,485,82,508,525,82,84,82,31,396,405,61,429,61,64,61,361,396,292,428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573],
        [133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,441,484,508,84,87,87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83],
        [82,396,405,61,63,61,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,441,484,508,84,87,87,97,95,485,84,509,83,87,397,64,429,61],
        [64,485,82,508,83,82,396,405,61,63,61,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,485,84,509,84,87,61,65,61,64],
        [64,65,95,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,253,269,225,32,277,337,292,397,64,180,429,61],
        [64,61,64,573,133,100,252,30,181,31,396,405,61,429,61,64,61,30,508,80,524,80,484,228,442,87,466,87,482,87,546,97,561,353,396,292,428,60,64,64,65,95,97,82,87,361,396,292],
        [428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,441,484,508],
        [84,87,87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83,82,396,405,61,63,61,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,405,428,61,293,396],
        [64,354,65,362,65,95,64,63,32,32,31,31,30,30,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,485,84,509,84,87,61],
        [65,61,64,64,65,95,93,253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,161,31,277,337,292,397,64,180,429,61],
        [64,61,64,573,133,102,252,30,181,31,396,405,61,429,61,64,61,30,396,60,428,60,354,65,404,180,362,65,386,65,545,562,95,441,484,508,293,84,64,87,87,97,95,61,65,361,396,292],
        [428,60,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,441,484,508,84,87],
        [87,97,95,485,84,509,83,87,397,64,429,61,64,485,82,508,83,82,396,405,61,63,61,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,396,60,428,60,354,65,404],
        [362,65,95,65,32,32,31,31,30,30,361,396,292,428,60,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,102,396,60,61,60,65,61,60,64,64],
        [65,95,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,396,309,64,485,84,509,84,87,61],
        [65,61,60,64,64,65,95,93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,225,253,32,269,31,228],
        [525,82,308,509,84,82,84,82,253,269,277,573,101,117,181,252,229,32,485,82,508,525,80,84,82,31,396,405,60,429,60,64,61,485,80,509,80,87,397,60,429,60,65,361,396,100,429,60],
        [64,60,65,95,573,101,117,181,229,293,309,135,338,40,354,397,428,60,405,64,63,65,362,397,428,60,405,64,63,65,545,562,93,386,95,441,484,508,80,87,87,97,95,40,485,84,509,83],
        [87,397,64,429,61,64,485,82,508,83,82,396,405,60,63,61,485,80,509,80,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,32,269,31,278,572,93,362,397,101,428,60,292,354],
        [65,404,309,64,386,65,485,84,509,84,87,65,64,60,65,95,93,253,32,269,31,32,253,269,31,32,31,80,60,268,63,253,484,280,197,225,32,525,83,308,509,84,83,84,32,83,83,93],
        [40,133,226,20,120,524,80,309,508,84,484,442,87,572,279,466,87,482,87,546,97,561,253,101,269,30,32,30,93,97,93,97,87,84,20,80,279,196,254,32,277,573,93,361,396,338,64,292],
        [428,162,61,136,180,354,65,404,165,61,309,64,386,65,485,84,509,84,87,65,61,60,64,64,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65,404],
        [165,61,272,31,309,64,386,65,485,84,509,84,87,65,61,60,64,64,65,95,93,93,82,253,32,280,268,31,254,32,269,31,278,572,93,362,397,337,64,293,429,161,61,181,353,65,405,385],
        [65,561,95,442,485,309,292,396,64,165,61,271,31,162,61,180,428,61,64,61,64,84,87,97,65,61,64,64,65,95,93,93,61,269,31,280,270,31,184,271,31,279,199,223,82,230,254,32],
        [169,273,31,277,573,93,361,396,338,64,292,428,181,136,161,61,257,354,65,404,309,64,386,65,485,84,509,84,87,65,31,60,61,64,64,65,95,93,31,82,254,32,169,273,31,277,573,93],
        [361,396,338,64,292,428,181,136,161,61,257,223,230,119,133,201,117,221,20,32,20,32,60,20,82,32,31,60,61,64,64,65,95,93,31,93,51,93,40,80,136,158,10,119,133,106,428,60],
        [293,396,64,354,65,404,362,65,572,279,386,65,545,269,166,181,253,30,31,61,31,93,95,93,95,65,64,60,60,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32],
        [277,573,93,361,396,338,64,134,292,428,162,61,121,60,105,20,30,64,64,60,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,134,292,428,162,61,121,60,197,105,20,165,225,20],
        [404,61,60,10,20,64,64,60,65,95,93,93,82,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,361,396,338,64,292,428,60,64,64,65,95,93,93,10,60,20],
        [61,161,10,105,224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,361,396,338,64,292,428,404,121,60,20,60,64,64,65,95,82,32,93,32,20,93,80,10],
        [60,93,84,87,84,82,87,95,64,84,462,313,295,512,87,527,480,87,441,524,231,311,335,64,308,293,461,74,87,74,74,74,82,87,75,478,233,404,461,76,530,87,231,484,442,87,76,87],
        [72,76,72,87,64,74,87,87,438,488,87,541,98,559,95,511,464,87,314,296,510,313,295,527,480,87,404,509,86,232,524,197,229,254,83,436,490,87,86,87,82,82,87,82,86,478,233,489],
        [530,87,311,335,64,308,293,509,84,87,84,84,84,85,72,87,64,84,87,64,84,462,311,335,64,294,479,528,87,575,544,98,234,310,512,87,478,233,282,560,95,103,122,138,159,167,61,182],
        [269,31,280,271,31,279,199,223,72,230,254,32,277,573,93,361,396,338,64,292,428,170,61,258,31,156,61,31,64,64,65,95,93,72,222,21,256,32,276,574,93,361,396,338,64,292,428,170],
        [61,225,21,156,21,31,64,64,65,95,93,93,93,61,167,182,199,223,72,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197],
        [225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,337,292,397,64,180,429,61,64,61,64,573,133,181,252,229,32,437,72,460,477,72,74,72,31,396,405,61,429,61,64,61],
        [181,252,229,32,437,72,460,477,72,74,72,31,396,405,61,429,61,64,61,361,396,292,428,405,61,63,64,64,65,95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397],
        [405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73,87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,181],
        [229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73,87,397,64,429,61,64,437,72,460,73,72,396],
        [405,61,63,61,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,64,64,65,95,93,253,32,269],
        [31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,253,269,225,32,277,337,292,397,64,180,429,61,64,61,64,573,133,100,252],
        [30,181,31,396,405,61,429,61,64,61,30,460,70,476,70,436,228,490,87,514,87,530,87,546,98,561,353,396,292,428,60,64,64,65,95,98,72,87,361,396,292,428,405,61,63,64,64,65],
        [95,337,292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,61,64,63,65,362,397,405,428,61,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74],
        [461,73,87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,405,428,61,293,396,64,354,65,362,65,95,64],
        [63,32,32,31,31,30,30,361,396,292,428,63,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,64,64,65,95,93],
        [253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,161,31,277,337,292,397,64,180,429,61,64,61,64,573,133,102,252],
        [30,181,31,396,405,61,429,61,64,61,30,396,60,428,60,354,65,404,180,362,65,386,65,545,562,95,489,436,460,293,74,64,87,87,98,95,61,65,361,396,292,428,60,64,64,65,95,337],
        [292,397,64,180,429,61,64,61,64,573,133,181,229,293,309,354,397,405,428,60,64,63,65,362,397,405,428,60,64,63,65,545,562,93,386,95,489,436,460,74,87,87,98,95,437,74,461,73],
        [87,397,64,429,61,64,437,72,460,73,72,396,405,61,63,61,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,396,60,428,60,354,65,404,362,65,95,65,32,32,31],
        [31,30,30,361,396,292,428,60,64,64,65,95,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,102,396,60,61,60,65,61,60,64,64,65,95,93,253,32,269,31],
        [32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,362,397,337,64,293,429,133,161,61,181,353,65,405,396,309,64,437,74,461,74,87,61,65,61,60,64,64,65,95],
        [93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,429,61,292,397,64,61,64,61,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74],
        [72,253,269,277,573,101,117,181,252,229,32,437,72,460,477,70,74,72,31,396,405,60,429,60,64,61,437,70,461,70,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,573,101,117],
        [181,229,293,309,135,338,40,354,397,428,60,405,64,63,65,362,397,428,60,405,64,63,65,545,562,93,386,95,489,436,460,70,87,87,98,95,40,437,74,461,73,87,397,64,429,61,64,437],
        [72,460,73,72,396,405,60,63,61,437,70,461,70,87,397,60,429,60,65,361,396,100,429,60,64,60,65,95,32,269,31,278,572,93,362,397,101,428,60,292,354,65,404,309,64,386,65,437],
        [74,461,74,87,65,64,60,65,95,93,253,32,269,31,32,253,269,31,32,31,70,60,268,63,253,436,280,197,225,32,477,73,308,461,74,73,74,32,73,73,93,40,133,226,20,120,476,70],
        [309,460,74,436,490,87,572,279,514,87,530,87,546,98,561,253,101,269,30,32,30,93,98,93,98,87,74,20,70,279,196,254,32,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65],
        [404,165,61,309,64,386,65,437,74,461,74,87,65,61,60,64,64,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,292,428,162,61,136,180,354,65,404,165,61,272,31,309,64,386],
        [65,437,74,461,74,87,65,61,60,64,64,65,95,93,93,72,253,32,280,268,31,254,32,269,31,278,572,93,362,397,337,64,293,429,161,61,181,353,65,405,385,65,561,95,490,437,309,292],
        [396,64,165,61,271,31,162,61,180,428,61,64,61,64,74,87,98,65,61,64,64,65,95,93,93,61,269,31,280,270,31,184,271,31,279,199,223,72,230,254,32,169,273,31,277,573,93,361],
        [396,338,64,292,428,181,136,161,61,257,354,65,404,309,64,386,65,437,74,461,74,87,65,31,60,61,64,64,65,95,93,31,72,254,32,169,273,31,277,573,93,361,396,338,64,292,428,181],
        [136,161,61,257,223,230,119,133,201,117,221,20,32,20,32,60,20,72,32,31,60,61,64,64,65,95,93,31,93,51,93,40,70,136,158,10,119,133,106,428,60,293,396,64,354,65,404,362],
        [65,572,279,386,65,545,269,166,181,253,30,31,61,31,93,95,93,95,65,64,60,60,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32,277,573,93,361,396,338,64],
        [134,292,428,162,61,121,60,105,20,30,64,64,60,65,95,93,32,93,279,270,31,277,573,93,361,396,338,64,134,292,428,162,61,121,60,197,105,20,165,225,20,404,61,60,10,20,64,64],
        [60,65,95,93,93,72,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,361,396,338,64,292,428,60,64,64,65,95,93,93,10,60,20,61,161,10,105,224,20,269],
        [31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,361,396,338,64,292,428,404,121,60,20,60,64,64,65,95,72,32,93,32,20,93,70,10,60,93,72,87,74,72,98],
        [74,64,74,87,87,61,65,61,382,185,432,65,487,440,87,541,97,559,95,486,511,464,87,312,294,544,97,575,95,479,528,87,234,311,335,138,510,310,478,233,560,95,103,135,119,132,334,40],
        [292,397,64,434,64,354,65,404,309,64,84,65,64,40,222,20,230,223,20,199,120,226,20,133,333,40,292,397,64,354,65,404,362,65,578,95,380,161,169,183,157,10,165,181,434,65,308,509],
        [84,484,530,84,442,87,466,87,476,72,87,87,84,51,51,51,51,51,65,65,64,40,20,72,72,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,397,64,354,65,181,404,362],
        [65,578,95,380,51,65,65,51,64,40,10,51,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,476,73,485,441,87,578,97,546,97],
        [276,477,73,97,73,87,73,72,51,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,106,223,20,196,254,32,293,309,121,40,442,70,578,97,466,70,136,160,10,225,20,273,30,73],
        [70,40,40,32,50,32,73,73,268,53,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,396,64,353,65,181,380,51,404,362,65,95,65,51,64,40],
        [20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,353,50,380,50,293,396,64,404,362,65,95,65,64,30,20,132,229,20,277,30,353],
        [362,51,53,51,10,10,20,20,30,20,31,53,280,278,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197],
        [225,20,133,257,273,30,333,577,361,180,381,51,65,51,95,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65],
        [64,333,577,361,180,381,51,65,51,95,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65,64,257,273,30,333],
        [577,361,180,381,51,65,51,95,181,229,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40],
        [106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,353,50,380,50,396,64,404,362,65,95,65,20,10,40,10,40,40,20,20,30,442,72,465,70,72,353,361,51,50],
        [51,292,397,64,354,65,404,362,65,578,95,380,50,65,65,64,333,577,361,180,381,51,65,51,95,181,229,274,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64],
        [362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64,65,65,53,485,84,509,84,87,308,397,64,405,64,65],
        [40,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65],
        [65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,485,84,509,84,87,308,397,64,405,64,65,40,442,72,465,70,72,353,361,51,50,51,292,397,64,354,65,404,362,65,578,95],
        [380,50,65,65,64,20,10,577,93,256,73,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197,225,20,133],
        [333,181,106,229,20,442,72,465,477,72,87,72,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,333,181,229,258,442,476,72,484,508,293,84],
        [308,397,64,405,64,65,40,87,87,73,274,362,380,51,396,292,434,64,354,65,404,309,64,485,84,509,84,87,65,64,65,53,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64],
        [65,65,53,485,84,509,84,87,308,397,64,405,64,65,40,442,72,465,70,72,353,361,51,50,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,20,10,93,72,51,104],
        [40,158,10,120,40,222,20,332,40,106,223,20,293,309,121,40,442,70,578,97,466,70,136,160,10,197,225,20,477,70,97,20,70,40,40,50,53,223,20,72,159,10,51,72,51,72,87,84],
        [87,40,64,84,72,97,64,84,462,313,295,512,87,527,480,87,404,461,76,524,231,484,197,82,442,87,76,87,82,87,76,478,233,441,530,87,231,311,335,308,293,461,74,87,74,74,64,74],
        [72,75,72,87,64,74,87,87,438,488,87,541,98,559,95,511,464,87,314,296,510,313,295,527,480,87,489,232,524,225,82,120,229,311,335,135,308,293,509,84,82,84,84,40,64,84,82,80],
        [87,82,85,478,233,404,509,86,530,87,436,490,87,86,87,86,72,87,64,84,87,64,84,462,311,335,294,479,74,526,575,98,544,98,233,138,310,512,87,480,87,560,95,103,135,119,132,334],
        [40,292,397,64,434,64,354,65,404,309,64,74,65,64,40,222,20,230,223,20,199,120,226,20,133,333,40,292,397,64,354,65,404,362,65,578,95,380,161,169,183,157,10,165,181,434,65,308],
        [461,74,436,482,74,490,87,514,87,524,82,87,87,74,51,51,51,51,51,65,65,64,40,20,82,82,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,397,64,354,65,181,404],
        [362,65,578,95,380,51,65,65,51,64,40,10,51,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,524,83,437,489,87,578,98,546],
        [98,276,525,83,98,83,87,83,82,51,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,106,223,20,196,254,32,293,309,121,40,490,80,578,98,514,80,136,160,10,225,20,273,30],
        [83,80,40,40,32,50,32,83,83,268,53,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,396,64,353,65,181,380,51,404,362,65,95,65,51,64],
        [40,20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,353,50,380,50,293,396,64,404,362,65,95,65,64,30,20,132,229,20,277,30],
        [353,362,51,53,51,10,10,20,20,30,20,31,53,280,278,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10],
        [197,225,20,133,257,273,30,333,577,361,180,381,51,65,51,95,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65],
        [65,64,333,577,361,180,381,51,65,51,95,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,578,95,380,51,65,65,64,257,273,30],
        [333,577,361,180,381,51,65,51,95,181,229,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65],
        [40,106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,353,50,380,50,396,64,404,362,65,95,65,20,10,40,10,40,40,20,20,30,490,82,513,80,82,353,361,51],
        [50,51,292,397,64,354,65,404,362,65,578,95,380,50,65,65,64,333,577,361,180,381,51,65,51,95,181,229,274,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396],
        [64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405,64,65,65,53,437,74,461,74,87,308,397,64,405,64],
        [65,40,277,293,309,354,380,50,396,405,64,65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,293,309,354,380,50,396,405,64],
        [65,65,380,51,397,433,64,405,292,396,64,362,65,95,64,65,65,437,74,461,74,87,308,397,64,405,64,65,40,490,82,513,80,82,353,361,51,50,51,292,397,64,354,65,404,362,65,578],
        [95,380,50,65,65,64,20,10,577,93,256,83,105,121,161,10,225,20,134,332,40,293,396,64,353,65,166,181,380,51,404,362,65,95,65,51,51,64,40,20,161,10,165,121,10,197,225,20],
        [133,333,181,106,229,20,490,82,513,525,82,87,82,10,353,362,51,381,51,65,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,333,181,229,258,490,524,82,436,460,293],
        [74,308,397,64,405,64,65,40,87,87,83,274,362,380,51,396,292,434,64,354,65,404,309,64,437,74,461,74,87,65,64,65,53,293,309,354,380,50,396,405,64,65,65,380,51,362,396,405],
        [64,65,65,53,437,74,461,74,87,308,397,64,405,64,65,40,490,82,513,80,82,353,361,51,50,51,292,397,64,354,65,404,362,65,257,274,53,381,53,65,53,65,64,20,10,93,82,51],
        [104,40,158,10,120,40,222,20,332,40,106,223,20,293,309,121,40,490,80,578,98,514,80,136,160,10,197,225,20,525,80,98,20,80,40,40,50,53,223,20,82,159,10,51,82,51,74,40],
        [82,87,64,64,74,87,87,51,65,65,358,408,65,557,96,431,384,65,186,430,185,487,440,87,463,76,510,311,543,97,486,464,87,527,480,87,484,397,86,183,354,65,356,410,65,86,65,61],
        [86,478,233,409,183,295,335,292,397,64,65,64,84,64,61,76,72,87,87,84,87,438,510,86,462,311,542,98,512,87,488,87,543,98,527,480,87,409,183,295,335,292,397,64,65,64,74,64],
        [61,86,478,233,436,397,76,183,354,65,356,410,65,76,65,61,76,72,87,74,87,87,61,65,61,382,185,432,65,487,440,87,463,76,510,311,543,97,486,464,87,527,480,87,409,295,335,84],
        [292,397,64,65,64,64,76,478,233,484,397,86,354,65,356,410,65,86,65,86,72,87,87,84,87,438,510,86,462,311,542,98,512,87,488,87,543,98,527,480,87,436,397,76,354,65,356,410],
        [65,76,65,76,478,233,409,295,335,74,292,397,64,65,64,64,86,72,87,74,87,87,51,65,65,64,65,64,350,297,400,65,407,360,65,557,95,406,431,384,65,186,430,185,487,440,87,463],
        [75,510,311,543,97,486,464,87,527,480,87,361,295,335,84,292,349,54,65,54,54,75,478,233,484,349,85,402,65,404,362,65,85,65,85,72,87,87,84,87,438,510,85,462,311,542,98,512],
        [87,488,87,543,98,527,480,87,436,349,75,402,65,404,362,65,75,65,75,478,233,361,295,335,74,292,349,54,65,54,54,85,72,87,74,87,87,61,65,61,382,185,432,65,487,440,87,463],
        [75,510,311,543,97,486,464,87,527,480,87,484,349,85,183,402,65,404,362,65,85,65,51,85,478,233,361,183,295,335,292,349,54,65,54,84,54,51,75,72,87,87,84,87,438,510,85,462],
        [311,542,98,512,87,488,87,543,98,527,480,87,361,183,295,335,292,349,54,65,54,74,54,51,85,478,233,436,349,75,183,402,65,404,362,65,75,65,51,75,72,87,74,87,87,51,65,65],
        [358,408,65,557,96,431,384,65,186,430,185,487,440,87,541,97,559,96,486,511,464,87,312,294,544,97,575,96,479,528,87,234,311,335,138,510,310,478,233,560,96,103,135,119,132,334,40,292],
        [349,54,386,54,402,65,356,309,54,84,65,54,40,222,20,230,223,20,199,120,226,20,133,333,40,292,349,54,402,65,356,410,65,578,96,428,161,169,183,157,10,165,181,386,65,308,509,84],
        [484,530,84,442,87,466,87,476,72,87,87,84,61,61,61,61,61,65,65,54,40,20,72,72,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,349,54,402,65,181,356,410,65],
        [578,96,428,61,65,65,61,54,40,10,61,40,221,20,231,167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,476,73,485,441,87,578,97,546,97,276],
        [477,73,97,73,87,73,72,61,32,104,40,158,10,270,30,120,40,222,20,271,30,332,40,293,348,54,106,223,20,196,254,32,309,121,40,442,70,578,97,466,70,136,160,10,225,20,273,30],
        [73,70,40,32,60,54,32,73,73,268,63,282,135,159,10,223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,348,54,401,65,181,428,61,356,410,65,96,65,61,54],
        [40,20,161,10,121,10,258,30,197,225,20,106,196,122,162,10,164,226,20,271,30,181,133,10,229,277,332,40,293,348,54,401,60,428,60,356,410,65,96,65,54,30,20,132,229,20,277,30],
        [401,410,61,63,61,10,10,20,20,30,20,31,63,280,278,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10],
        [197,225,20,133,257,273,30,333,577,409,180,429,61,65,61,96,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65],
        [65,54,333,577,409,180,429,61,65,61,96,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,257,273,30],
        [333,577,409,180,429,61,65,61,96,181,229,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65],
        [65,485,84,509,84,87,308,349,54,357,54,65,40,106,196,122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,348,54,401,60,428,60,356,410,65,96,65,20,10,40,10,40],
        [40,20,20,30,442,72,465,70,72,401,409,61,60,61,292,349,54,402,65,356,410,65,578,96,428,60,65,65,54,333,577,409,180,429,61,65,61,96,181,229,274,277,293,309,349,385,54,357],
        [292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,485,84,509,84,87,308,349,54,357,54,65,40,293,309,349,385,54],
        [357,292,348,54,332,386,54,401,65,428,61,410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,485,84,509,84,87,308,349,54,357,54,65,40,277,293,309,349,385,54,357,292],
        [348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,485,84,509,84,87,308,349,54,357,54,65,40,293,309,349,385,54,357],
        [292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,429,63,65,402,65,356,410,65,429,63,65,65,485,84,509,84,87,308,349,54,357,54,65,40,442,72,465,70,72],
        [401,409,61,60,61,292,349,54,402,65,356,410,65,578,96,428,60,65,65,54,20,10,577,93,256,73,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96],
        [65,61,61,54,40,20,161,10,165,121,10,197,225,20,133,333,181,106,229,20,442,72,465,477,72,87,72,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,257,274,63,429,63],
        [65,63,65,54,333,181,229,258,442,476,72,484,508,293,84,308,349,54,357,54,65,40,87,87,73,274,410,428,61,348,292,386,54,402,65,356,309,54,485,84,509,84,87,65,54,65,63,293],
        [309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,485,84,509,84,87,308,349,54,357,54,65,40,442,72,465,70],
        [72,401,409,61,60,61,292,349,54,402,65,356,410,65,257,274,63,429,63,65,63,65,54,20,10,93,72,61,104,40,158,10,120,40,222,20,332,40,293,348,54,106,223,20,309,121,40,442],
        [70,578,97,466,70,136,160,10,197,225,20,477,70,97,20,70,40,60,54,63,223,20,72,159,10,61,72,61,72,87,84,87,40,54,84,72,97,54,84,462,313,295,512,87,527,480,87,356],
        [461,75,524,231,484,197,82,442,87,75,87,82,87,75,478,233,441,530,87,231,311,335,308,293,461,74,87,74,74,54,74,72,76,72,87,54,74,87,87,438,488,87,541,98,559,96,511,464],
        [87,314,296,510,313,295,527,480,87,489,232,524,225,82,120,229,311,335,135,308,293,509,84,82,84,84,40,54,84,82,80,87,82,86,478,233,356,509,85,530,87,436,490,87,85,87,85,72],
        [87,54,84,87,54,84,462,311,335,294,479,74,526,575,98,544,98,233,138,310,512,87,480,87,560,96,103,135,119,132,334,40,292,349,54,386,54,402,65,356,309,54,74,65,54,40,222,20],
        [230,223,20,199,120,226,20,133,333,40,292,349,54,402,65,356,410,65,578,96,428,161,169,183,157,10,165,181,386,65,308,461,74,436,482,74,490,87,514,87,524,82,87,87,74,61,61,61],
        [61,61,65,65,54,40,20,82,82,40,157,10,183,119,135,159,10,167,104,162,10,133,333,40,292,349,54,402,65,181,356,410,65,578,96,428,61,65,65,61,54,40,10,61,40,221,20,231],
        [167,199,255,280,269,30,278,197,253,32,135,159,10,223,20,271,30,196,254,32,182,230,277,524,83,437,489,87,578,98,546,98,276,525,83,98,83,87,83,82,61,32,104,40,158,10,270,30],
        [120,40,222,20,271,30,332,40,293,348,54,106,223,20,196,254,32,309,121,40,490,80,578,98,514,80,136,160,10,225,20,273,30,83,80,40,32,60,54,32,83,83,268,63,282,135,159,10],
        [223,20,182,230,272,278,165,270,31,105,121,161,10,225,20,134,332,40,293,348,54,401,65,181,428,61,356,410,65,96,65,61,54,40,20,161,10,121,10,258,30,197,225,20,106,196,122,162],
        [10,164,226,20,271,30,181,133,10,229,277,332,40,293,348,54,401,60,428,60,356,410,65,96,65,54,30,20,132,229,20,277,30,401,410,61,63,61,10,10,20,20,30,20,31,63,280,278],
        [105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10,197,225,20,133,257,273,30,333,577,409,180,429,61,65,61],
        [96,181,106,229,20,490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,333,577,409,180,429,61,65,61,96,181,106,229,20],
        [490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,578,96,428,61,65,65,54,257,273,30,333,577,409,180,429,61,65,61,96,181,229,277,293,309,349],
        [385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,106,196],
        [122,292,308,162,10,164,226,20,256,30,274,30,134,180,228,332,40,348,54,401,60,428,60,356,410,65,96,65,20,10,40,10,40,40,20,20,30,490,82,513,80,82,401,409,61,60,61,292],
        [349,54,402,65,356,410,65,578,96,428,60,65,65,54,333,577,409,180,429,61,65,61,96,181,229,274,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54],
        [402,65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,63,54],
        [54,402,65,410,65,63,402,65,356,410,65,63,65,437,74,461,74,87,308,349,54,357,54,65,40,277,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54,402],
        [65,410,65,428,60,65,402,65,356,410,65,428,60,65,65,437,74,461,74,87,308,349,54,357,54,65,40,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61,410,65,96,54,54],
        [402,65,410,65,429,63,65,402,65,356,410,65,429,63,65,65,437,74,461,74,87,308,349,54,357,54,65,40,490,82,513,80,82,401,409,61,60,61,292,349,54,402,65,356,410,65,578,96],
        [428,60,65,65,54,20,10,577,93,256,83,105,121,161,10,225,20,134,332,40,293,348,54,401,65,166,181,428,61,356,410,65,96,65,61,61,54,40,20,161,10,165,121,10,197,225,20,133],
        [333,181,106,229,20,490,82,513,525,82,87,82,10,401,410,61,429,61,65,61,292,349,54,402,65,356,410,65,257,274,63,429,63,65,63,65,54,333,181,229,258,490,524,82,436,460,293,74],
        [308,349,54,357,54,65,40,87,87,83,274,410,428,61,348,292,386,54,402,65,356,309,54,437,74,461,74,87,65,54,65,63,293,309,349,385,54,357,292,348,54,332,386,54,401,65,428,61],
        [410,65,63,54,54,402,65,410,65,63,402,65,356,410,65,63,65,437,74,461,74,87,308,349,54,357,54,65,40,490,82,513,80,82,401,409,61,60,61,292,349,54,402,65,356,410,65,257],
        [274,63,429,63,65,63,65,54,20,10,93,82,61,104,40,158,10,120,40,222,20,332,40,293,348,54,106,223,20,309,121,40,490,80,578,98,514,80,136,160,10,197,225,20,525,80,98,20],
        [80,40,60,54,63,223,20,82,159,10,61,82,61,74,40,82,87,54,54,74,87,87,61,65,61,382,185,432,65,487,440,87,541,97,559,96,486,511,464,87,312,294,544,97,575,479,97,526],
        [233,311,335,54,510,310,480,87,282,560,96,103,122,138,159,167,51,182,269,31,280,271,31,279,199,223,82,230,254,32,277,573,93,409,348,338,54,292,380,170,51,258,31,156,51,31,54,54],
        [65,96,93,82,222,21,256,32,276,574,93,409,348,338,54,292,380,170,51,225,21,156,21,31,54,54,65,96,93,93,93,51,167,182,199,223,82,230,255,271,119,136,279,134,101,117,161,165],
        [269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,337,292,349,54,180,381,51,54,51,54,573,133,181],
        [252,229,32,485,82,508,525,82,84,82,31,348,357,51,381,51,54,51,181,252,229,32,485,82,508,525,82,84,82,31,348,357,51,381,51,54,51,409,348,292,380,357,51,53,54,54,65,96],
        [337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,181,229,293],
        [309,349,357,380,50,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337],
        [54,293,381,181,401,65,357,348,309,54,485,84,509,84,87,51,65,51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,381,51,292,349,54],
        [51,54,51,32,31,165,197,253,269,225,32,277,337,292,349,54,180,381,51,54,51,54,573,133,100,252,30,181,31,348,357,51,381,51,54,51,30,508,80,524,80,484,228,442,87,466,87,482],
        [87,546,97,561,401,348,292,380,50,54,54,65,96,97,82,87,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54],
        [53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51,53,51,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,357,380,51,293,348,54],
        [402,65,410,65,96,54,53,32,32,31,31,30,30,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,485,84,509,84,87,51,65],
        [51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,161,31,277,337,292,349,54,180,381,51,54],
        [51,54,573,133,102,252,30,181,31,348,357,51,381,51,54,51,30,348,50,380,50,402,65,356,180,410,65,434,65,545,562,96,441,484,508,293,84,54,87,87,97,96,51,65,409,348,292,380],
        [50,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,50,54,53,381,51,65,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,51],
        [53,51,102,252,30,116,268,30,546,93,562,93,162,31,164,181,196,226,32,229,348,50,380,50,402,65,356,410,65,96,65,32,32,31,31,30,30,409,348,292,380,50,54,54,65,96,32,269],
        [31,278,572,93,410,349,337,54,293,381,133,161,51,181,401,65,357,102,348,50,51,50,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32],
        [269,31,278,572,93,410,349,337,54,293,381,133,161,51,181,401,65,357,348,309,54,485,84,509,84,87,51,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,30,32,31,337,40,102],
        [118,161,165,269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,525,82,308,509,84,82,84,82,253,269,277,573,101,117,181,252,229,32,485,82,508],
        [525,80,84,82,31,348,357,50,381,50,54,51,485,80,509,80,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,573,101,117,181,229,293,309,135,338,40,349,380,50,357,54,53,381],
        [51,65,40,485,84,509,83,87,349,54,381,51,54,485,82,508,83,82,348,357,50,53,51,485,80,509,80,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,32,269,31,278,572,93],
        [410,349,101,380,50,292,402,65,356,309,54,434,65,485,84,509,84,87,65,54,50,65,96,93,253,32,269,31,32,253,269,31,32,31,80,50,268,53,253,484,280,197,225,32,525,83,308,509],
        [84,83,84,32,83,83,93,40,133,226,20,120,524,80,309,508,84,484,442,87,572,279,466,87,482,87,546,97,561,253,101,269,30,32,30,93,97,93,97,87,84,20,80,279,196,254,32,277],
        [573,93,409,348,338,54,292,380,162,51,136,180,402,65,356,165,51,309,54,434,65,485,84,509,84,87,65,51,50,54,54,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,292,380],
        [162,51,136,180,402,65,356,165,51,272,31,309,54,434,65,485,84,509,84,87,65,51,50,54,54,65,96,93,93,82,253,32,280,268,31,254,32,269,31,278,572,93,410,349,337,54,293,381],
        [161,51,181,401,65,357,433,65,561,96,442,485,309,292,348,54,165,51,271,31,162,51,180,380,51,54,51,54,84,87,97,65,51,54,54,65,96,93,93,51,269,31,280,270,31,184,271,31],
        [279,199,223,82,230,254,32,169,273,31,277,573,93,409,348,338,54,292,380,181,136,161,51,257,402,65,356,309,54,434,65,485,84,509,84,87,65,31,50,51,54,54,65,96,93,31,82,254],
        [32,169,273,31,277,573,93,409,348,338,54,292,380,181,136,161,51,257,223,230,119,133,201,117,221,20,32,20,32,50,20,82,32,31,50,51,54,54,65,96,93,31,93,61,93,40,80,136],
        [158,10,119,133,106,380,50,293,348,54,402,65,356,410,65,572,279,434,65,545,269,166,181,253,30,31,51,31,93,96,93,96,65,54,50,50,222,20,167,182,159,10,199,230,223,20,255,269],
        [30,280,271,30,197,253,32,277,573,93,409,348,338,54,134,292,380,162,51,121,50,105,20,30,54,54,50,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,134,292,380,162,51,121],
        [50,197,105,20,165,225,20,356,51,50,10,20,54,54,50,65,96,93,93,82,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,409,348,338,54,292,380,50,54,54],
        [65,96,93,93,10,50,20,51,161,10,105,224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,409,348,338,54,292,380,356,121,50,20,50,54,54,65,96,82],
        [32,93,32,20,93,80,10,50,93,84,87,84,82,87,96,54,84,462,313,295,512,87,527,480,87,441,524,231,311,335,54,308,293,461,74,87,74,74,74,82,87,76,478,233,356,461,75,530],
        [87,231,484,442,87,75,87,72,75,72,87,54,74,87,87,438,488,87,541,98,559,96,511,464,87,314,296,510,313,295,527,480,87,356,509,85,232,524,197,229,254,83,436,490,87,85,87,82],
        [82,87,82,85,478,233,489,530,87,311,335,54,308,293,509,84,87,84,84,84,86,72,87,54,84,87,54,84,462,311,335,54,294,479,528,87,575,544,98,234,310,512,87,478,233,282,560,96],
        [103,122,138,159,167,51,182,269,31,280,271,31,279,199,223,72,230,254,32,277,573,93,409,348,338,54,292,380,170,51,258,31,156,51,31,54,54,65,96,93,72,222,21,256,32,276,574,93],
        [409,348,338,54,292,380,170,51,225,21,156,21,31,54,54,65,96,93,93,93,51,167,182,199,223,72,230,255,271,119,136,279,134,101,117,161,165,269,31,197,253,32,180,381,51,292,349,54],
        [51,54,51,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,337,292,349,54,180,381,51,54,51,54,573,133,181,252,229,32,437,72,460,477,72,74,72,31],
        [348,357,51,381,51,54,51,181,252,229,32,437,72,460,477,72,74,72,31,348,357,51,381,51,54,51,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573],
        [133,181,229,293,309,349,357,380,51,54,53,381,51,65,437,74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,181,229,293,309,349,357,380,50,54,53,381,51,65,437],
        [74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,437],
        [74,461,74,87,51,65,51,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,161,165,269,31,197,253,32,180,381,51,292,349,54,51,54,51,32,31,165,197,253,269,225,32],
        [277,337,292,349,54,180,381,51,54,51,54,573,133,100,252,30,181,31,348,357,51,381,51,54,51,30,460,70,476,70,436,228,490,87,514,87,530,87,546,98,561,401,348,292,380,50,54,54],
        [65,96,98,72,87,409,348,292,380,357,51,53,54,54,65,96,337,292,349,54,180,381,51,54,51,54,573,133,181,229,293,309,349,357,380,51,54,53,381,51,65,437,74,461,73,87,349,54],
        [381,51,54,437,72,460,73,72,348,357,51,53,51,100,252,30,118,268,30,546,93,562,93,162,31,164,181,196,226,32,229,357,380,51,293,348,54,402,65,410,65,96,54,53,32,32,31,31],
        [30,30,409,348,292,380,53,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,181,401,65,357,348,309,54,437,74,461,74,87,51,65,51,54,54,65,96,93,253,32,269,31,32],
        [253,269,31,32,31,160,10,117,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,161,31,277,337,292,349,54,180,381,51,54,51,54,573,133,102,252,30,181,31,348,357],
        [51,381,51,54,51,30,348,50,380,50,402,65,356,180,410,65,434,65,545,562,96,489,436,460,293,74,54,87,87,98,96,51,65,409,348,292,380,50,54,54,65,96,337,292,349,54,180,381],
        [51,54,51,54,573,133,181,229,293,309,349,357,380,50,54,53,381,51,65,437,74,461,73,87,349,54,381,51,54,437,72,460,73,72,348,357,51,53,51,102,252,30,116,268,30,546,93,562],
        [93,162,31,164,181,196,226,32,229,348,50,380,50,402,65,356,410,65,96,65,32,32,31,31,30,30,409,348,292,380,50,54,54,65,96,32,269,31,278,572,93,410,349,337,54,293,381,133],
        [161,51,181,401,65,357,102,348,50,51,50,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,31,32,31,224,20,165,197,253,269,30,32,269,31,278,572,93,410,349,337,54,293,381],
        [133,161,51,181,401,65,357,348,309,54,437,74,461,74,87,51,65,51,50,54,54,65,96,93,253,32,269,31,32,253,269,30,32,31,337,40,102,118,161,165,269,31,197,253,32,180,381,51],
        [292,349,54,51,54,51,32,31,165,197,225,253,32,269,31,228,477,72,308,461,74,72,74,72,253,269,277,573,101,117,181,252,229,32,437,72,460,477,70,74,72,31,348,357,50,381,50,54],
        [51,437,70,461,70,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,573,101,117,181,229,293,309,135,338,40,349,380,50,357,54,53,381,51,65,40,437,74,461,73,87,349,54,381],
        [51,54,437,72,460,73,72,348,357,50,53,51,437,70,461,70,87,349,50,381,50,65,409,348,100,381,50,54,50,65,96,32,269,31,278,572,93,410,349,101,380,50,292,402,65,356,309,54],
        [434,65,437,74,461,74,87,65,54,50,65,96,93,253,32,269,31,32,253,269,31,32,31,70,50,268,53,253,436,280,197,225,32,477,73,308,461,74,73,74,32,73,73,93,40,133,226,20],
        [120,476,70,309,460,74,436,490,87,572,279,514,87,530,87,546,98,561,253,101,269,30,32,30,93,98,93,98,87,74,20,70,279,196,254,32,277,573,93,409,348,338,54,292,380,162,51,136],
        [180,402,65,356,165,51,309,54,434,65,437,74,461,74,87,65,51,50,54,54,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,292,380,162,51,136,180,402,65,356,165,51,272,31],
        [309,54,434,65,437,74,461,74,87,65,51,50,54,54,65,96,93,93,72,253,32,280,268,31,254,32,269,31,278,572,93,410,349,337,54,293,381,161,51,181,401,65,357,433,65,561,96,490],
        [437,309,292,348,54,165,51,271,31,162,51,180,380,51,54,51,54,74,87,98,65,51,54,54,65,96,93,93,51,269,31,280,270,31,184,271,31,279,199,223,72,230,254,32,169,273,31,277],
        [573,93,409,348,338,54,292,380,181,136,161,51,257,402,65,356,309,54,434,65,437,74,461,74,87,65,31,50,51,54,54,65,96,93,31,72,254,32,169,273,31,277,573,93,409,348,338,54],
        [292,380,181,136,161,51,257,223,230,119,133,201,117,221,20,32,20,32,50,20,72,32,31,50,51,54,54,65,96,93,31,93,61,93,40,70,136,158,10,119,133,106,380,50,293,348,54,402],
        [65,356,410,65,572,279,434,65,545,269,166,181,253,30,31,51,31,93,96,93,96,65,54,50,50,222,20,167,182,159,10,199,230,223,20,255,269,30,280,271,30,197,253,32,277,573,93,409],
        [348,338,54,134,292,380,162,51,121,50,105,20,30,54,54,50,65,96,93,32,93,279,270,31,277,573,93,409,348,338,54,134,292,380,162,51,121,50,197,105,20,165,225,20,356,51,50,10],
        [20,54,54,50,65,96,93,93,72,225,20,121,253,32,134,105,161,10,280,268,31,255,32,278,270,31,573,93,409,348,338,54,292,380,50,54,54,65,96,93,93,10,50,20,51,161,10,105],
        [224,20,269,31,134,280,122,270,31,202,252,32,271,31,278,201,231,254,32,573,93,409,348,338,54,292,380,356,121,50,20,50,54,54,65,96,72,32,93,32,20,93,70,10,50,93,72,87],
        [74,72,98,74,54,74,87,87,51,65,65,54,65]]) p far inside
    revert hh
    decide +kernel
  · have hh := six_obstructions [0,1,2,3,3,4,4,5,6,7] (List.flatten [
        [303,256,43,202,302,201,319,272,43,170,318,169,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,509,85,380,54,406,431,384,65,138,430,137,103,119,60,222,20,134,101,300,40,122],
        [168,257,43,317,100,301,40,183,41,166,274,43,324,282,43,545,558,95,578,93,541,486,562,95,93,98,93,93,43,41,40,43,41,40,40,60,118,158,10,134,106,117,316,40,200,301,105,132],
        [429,60,388,346,65,558,95,576,93,542,95,404,362,65,545,95,559,95,93,65,65,60,40,43,42,40,40,60,40,60,65,60,382,137,433,65,325,389,345,65,447,75,405,361,65,457,489,511],
        [85,324,381,54,455,487,541,95,575,93,557,95,577,93,388,346,65,317,54,199,300,54,43,42,65,85,75,54,85,75,65,65,54,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103],
        [119,134,159,183,41,166,186,102,156,10,477,71,447,75,165,316,41,200,301,199,257,43,273,43,325,229,42,223,62,281,43,234,198,524,82,574,93,455,479,71,75,558,97,542,486,527,82,512],
        [86,577,93,559,478,450,71,458,71,73,97,98,98,93,42,62,43,42,43,42,41,10,51,41,183,166,223,230,42,62,231,198,455,479,448,75,180,478,71,345,388,356,410,65,428,116,101,60],
        [132,225,62,229,386,65,450,75,453,75,485,86,511,86,525,86,557,97,542,98,577,93,559,97,543,98,93,62,60,60,65,65,65,75,71,75,556,97,574,93,479,446,76,487,527,86,512,86],
        [543,560,449,577,97,457,477,162,71,180,447,75,71,71,75,97,458,182,476,71,557,97,575,93,485,541,98,578,97,456,559,97,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324],
        [181,41,71,43,41,40,40,42,42,43,93,97,98,71,73,576,93,484,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,477,71,561,450,97,458,71,73],
        [93,43,41,40,40,42,42,43,93,98,559,97,93,541,98,576,93,558,97,282,301,225,42,197,317,161,41,165,257,43,545,527,512,86,489,229,525,82,559,450,97,542,98,97,98,82,98,98],
        [93,41,42,42,43,93,448,75,559,97,543,488,512,86,525,82,485,527,86,576,93,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,561,97,93,43,41],
        [40,40,42,42,43,93,98,98,93,42,526,82,200,224,62,455,479,448,75,180,478,71,345,388,356,410,65,199,62,232,42,62,65,65,75,71,75,556,97,574,93,479,446,76,487,512,86,529],
        [82,233,199,410,118,133,428,60,388,346,65,356,386,65,225,62,409,65,197,62,485,86,513,86,82,65,65,60,60,62,42,82,543,98,559,97,93,448,75,559,97,543,486,512,86,529,82,233],
        [576,93,542,98,258,93,281,300,197,316,162,41,101,117,164,274,43,324,181,41,561,97,93,43,41,40,40,43,42,43,93,82,98,93,32,41,478,71,448,75,168,479,71,455,75,558,97,576],
        [93,559,97,543,488,512,86,487,527,86,484,542,98,258,93,281,300,199,316,101,117,221,42,274,43,324,229,42,223,62,232,196,225,42,561,97,93,42,82,43,40,40,43,42,43,93,98,98],
        [98,93,31,60,60,118,158,10,136,183,166,161,10,105,135,104,162,10,117,316,40,200,301,116,317,40,231,42,224,62,526,82,198,258,43,274,43,324,282,43,545,561,575,93,489,528,82,511],
        [86,233,196,300,42,43,42,82,98,93,93,43,42,40,43,42,40,10,60,10,41,478,71,448,75,479,71,455,75,558,97,576,93,559,97,543,488,512,86,487,527,86,484,542,98,258,93,281],
        [300,116,317,40,43,40,43,93,98,98,98,93,50,40,60,65,60,382,137,432,65,103,119,134,159,182,41,51,183,166,223,231,42,198,234,118,220,20,525,82,511,86,197,300,42,160,41,165],
        [316,41,258,43,274,43,324,282,43,545,561,575,93,301,222,42,233,42,488,82,529,82,544,98,556,452,476,71,97,97,93,43,93,93,43,41,42,20,62,42,231,198,455,479,75,448,75,487],
        [527,512,86,228,526,82,409,388,346,65,482,75,356,380,100,117,50,132,161,51,181,434,65,450,75,453,75,485,86,514,86,541,98,558,97,577,93,543,98,559,97,93,51,50,50,65,65,65],
        [86,82,86,540,98,574,93,527,510,85,559,544,513,577,98,489,525,226,82,228,196,511,86,82,82,82,86,98,490,230,524,82,541,98,575,93,453,557,97,578,98,488,543,98,281,300,226,42],
        [196,316,162,41,101,117,164,258,43,274,43,324,181,41,229,42,82,43,41,40,40,42,42,43,93,98,97,82,83,576,93,452,558,97,274,93,281,300,226,42,196,316,162,41,101,117,164,258],
        [43,324,181,41,229,42,525,82,545,514,98,490,82,83,93,43,41,40,40,42,42,43,93,97,543,98,93,512,86,543,98,559,576,93,452,558,97,274,93,281,300,226,42,196,316,162,41,101],
        [117,164,258,43,324,181,41,229,42,545,98,93,43,41,40,40,42,42,43,93,97,93,556,97,574,93,479,448,75,458,182,476,71,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86],
        [529,345,65,450,75,457,75,559,97,543,487,524,82,86,98,93,86,65,65,50,50,75,71,73,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,356,380,100,117,50,132,161,51,181],
        [434,65,447,75,514,86,576,93,541,98,281,300,226,42,196,82,42,43,93,51,50,50,65,65,65,86,82,86,98,98,93,42,526,82,512,86,200,527,82,487,86,542,98,576,93,543,98,559],
        [456,448,75,477,71,453,479,75,558,97,274,93,281,300,258,43,316,162,41,101,117,164,324,181,41,545,98,93,43,41,40,40,43,43,93,97,97,93,32,41,478,71,168,160,51,223,231,42],
        [198,234,118,220,20,525,82,511,86,197,300,42,257,43,317,167,273,43,325,281,43,346,102,133,380,50,388,356,410,65,489,86,544,98,557,452,450,75,97,97,93,65,65,50,50,51,43,41],
        [43,42,20,62,42,231,198,455,448,75,481,71,185,167,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86,529,161,51,345,65,165,51,450,75,453,75,71,86,65,65,50,50,51,41],
        [71,558,97,576,93,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,167,51,184,41,51,65,86,82,86,98,98,93,42,526,82,512,86,200,527,82,487,86,542,98,576,93,458,479],
        [71,557,97,545,98,559,453,448,75,185,481,71,281,300,258,43,316,165,101,117,274,43,324,578,93,449,162,71,345,132,381,50,65,50,75,97,43,40,40,41,43,43,93,71,97,93,97,32],
        [31,50,222,20,102,136,159,182,41,51,183,166,231,198,225,20,121,135,120,226,20,101,300,40,160,41,165,316,41,258,43,274,43,324,282,43,545,561,575,93,197,301,133,40,229,42,20,43],
        [42,93,93,43,41,40,20,50,20,42,526,82,512,86,527,82,487,86,542,98,576,93,543,98,559,456,448,75,477,71,453,479,75,558,97,274,93,281,300,135,40,225,20,120,50,40,43,93],
        [97,97,93,41,478,71,168,160,51,231,198,225,20,121,135,120,226,20,101,300,40,257,43,317,100,301,40,166,274,43,324,282,43,545,561,575,93,457,480,71,447,75,185,164,161,41,316,41],
        [43,41,71,97,93,93,43,41,40,43,40,20,50,20,42,526,82,512,86,527,82,487,86,542,98,576,93,458,479,71,557,97,545,98,559,453,448,75,185,481,71,281,300,135,40,225,20,120],
        [50,40,43,93,71,97,93,97,31,60,40,118,50,40,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,41,61,183,166,223,231,42,198],
        [234,118,220,20,525,82,511,85,197,300,42,160,41,165,316,41,258,43,274,43,324,282,43,545,561,575,93,301,222,42,233,42,488,82,529,82,544,98,556,452,476,71,97,97,93,43,93,93],
        [43,41,42,20,52,42,231,198,455,479,76,448,76,487,527,512,85,228,526,82,361,340,394,65,482,76,404,428,100,117,60,132,161,61,181,386,65,450,76,453,76,485,85,514,85,541,98,558],
        [97,577,93,543,98,559,97,93,61,60,60,65,65,65,85,82,85,540,98,574,93,527,510,86,559,544,513,577,98,489,525,226,82,228,196,511,85,82,82,82,85,98,490,230,524,82,541,98],
        [575,93,453,557,97,578,98,488,543,98,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324,181,41,229,42,82,43,41,40,40,42,42,43,93,98,97,82,83,576,93,452,558,97],
        [274,93,281,300,226,42,196,316,162,41,101,117,164,258,43,324,181,41,229,42,525,82,545,514,98,490,82,83,93,43,41,40,40,42,42,43,93,97,543,98,93,512,85,543,98,559,576,93],
        [452,558,97,274,93,281,300,226,42,196,316,162,41,101,117,164,258,43,324,181,41,229,42,545,98,93,43,41,40,40,42,42,43,93,97,93,556,97,574,93,479,448,76,458,182,476,71,394],
        [102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,393,65,450,76,457,76,559,97,543,487,524,82,85,98,93,85,65,65,60,60,76,71,73,559,97,543,488,512,85,525,82,485,527],
        [228,361,340,394,65,404,428,100,117,60,132,161,61,181,386,65,447,76,514,85,576,93,541,98,281,300,226,42,196,82,42,43,93,61,60,60,65,65,65,85,82,85,98,98,93,42,526,82],
        [512,85,200,527,82,487,85,542,98,576,93,543,98,559,456,448,76,477,71,453,479,76,558,97,274,93,281,300,258,43,316,162,41,101,117,164,324,181,41,545,98,93,43,41,40,40,43,43],
        [93,97,97,93,32,41,478,71,168,160,61,223,231,42,198,234,118,220,20,525,82,511,85,197,300,42,257,43,317,167,273,43,325,281,43,394,102,133,428,60,340,404,362,65,489,85,544,98],
        [557,452,450,76,97,97,93,65,65,60,60,61,43,41,43,42,20,52,42,231,198,455,448,76,481,71,185,167,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,161,61,393,65],
        [165,61,450,76,453,76,71,85,65,65,60,60,61,41,71,558,97,576,93,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,167,61,184,41,61,65,85,82,85,98,98,93,42,526],
        [82,512,85,200,527,82,487,85,542,98,576,93,458,479,71,557,97,545,98,559,453,448,76,185,481,71,281,300,258,43,316,165,101,117,274,43,324,578,93,449,162,71,393,132,429,60,65,60],
        [76,97,43,40,40,41,43,43,93,71,97,93,97,32,31,60,222,20,102,136,159,182,41,61,183,166,231,198,225,20,121,135,120,226,20,101,300,40,160,41,165,316,41,258,43,274,43,324],
        [282,43,545,561,575,93,197,301,133,40,229,42,20,43,42,93,93,43,41,40,20,60,20,42,526,82,512,85,527,82,487,85,542,98,576,93,543,98,559,456,448,76,477,71,453,479,76,558],
        [97,274,93,281,300,135,40,225,20,120,60,40,43,93,97,97,93,41,478,71,168,160,61,231,198,225,20,121,135,120,226,20,101,300,40,257,43,317,100,301,40,166,274,43,324,282,43,545],
        [561,575,93,457,480,71,447,76,185,164,161,41,316,41,43,41,71,97,93,93,43,41,40,43,40,20,60,20,42,526,82,512,85,527,82,487,85,542,98,576,93,458,479,71,557,97,545,98],
        [559,453,448,76,185,481,71,281,300,135,40,225,20,120,60,40,43,93,71,97,93,97,31,50,40,118,60,40,60,65,60,382,137,432,65,103,119,134,159,183,41,166,186,102,156,10,477,71],
        [447,76,165,316,41,200,301,199,257,43,273,43,325,229,42,223,52,281,43,234,198,524,82,574,93,455,479,71,76,558,97,542,486,527,82,512,85,577,93,559,478,450,71,458,71,73,97,98],
        [98,93,42,52,43,42,43,42,41,10,61,41,183,166,223,230,42,52,231,198,455,479,448,76,180,478,71,393,340,404,362,65,380,116,101,50,132,225,52,229,434,65,450,76,453,76,485,85],
        [511,85,525,85,557,97,542,98,577,93,559,97,543,98,93,52,50,50,65,65,65,76,71,76,556,97,574,93,479,446,75,487,527,85,512,85,543,560,449,577,97,457,477,162,71,180,447,76],
        [71,71,76,97,458,182,476,71,557,97,575,93,485,541,98,578,97,456,559,97,281,300,226,42,196,316,162,41,101,117,164,258,43,274,43,324,181,41,71,43,41,40,40,42,42,43,93,97],
        [98,71,73,576,93,484,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,477,71,561,450,97,458,71,73,93,43,41,40,40,42,42,43,93,98,559,97],
        [93,541,98,576,93,558,97,282,301,225,42,197,317,161,41,165,257,43,545,527,512,85,489,229,525,82,559,450,97,542,98,97,98,82,98,98,93,41,42,42,43,93,448,76,559,97,543,488],
        [512,85,525,82,485,527,85,576,93,542,98,258,93,281,300,226,42,196,316,162,41,101,117,164,274,43,324,181,41,229,42,561,97,93,43,41,40,40,42,42,43,93,98,98,93,42,526,82],
        [200,224,52,455,479,448,76,180,478,71,393,340,404,362,65,199,52,232,42,52,65,65,76,71,76,556,97,574,93,479,446,75,487,512,85,529,82,233,199,362,118,133,380,50,340,394,65,404],
        [434,65,225,52,361,65,197,52,485,85,513,85,82,65,65,50,50,52,42,82,543,98,559,97,93,448,76,559,97,543,486,512,85,529,82,233,576,93,542,98,258,93,281,300,197,316,162,41],
        [101,117,164,274,43,324,181,41,561,97,93,43,41,40,40,43,42,43,93,82,98,93,32,41,478,71,448,76,168,479,71,455,76,558,97,576,93,559,97,543,488,512,85,487,527,85,484,542],
        [98,258,93,281,300,199,316,101,117,221,42,274,43,324,229,42,223,52,232,196,225,42,561,97,93,42,82,43,40,40,43,42,43,93,98,98,98,93,31,50,50,118,158,10,136,183,166,161],
        [10,105,135,104,162,10,117,316,40,200,301,116,317,40,231,42,224,52,526,82,198,258,43,274,43,324,282,43,545,561,575,93,489,528,82,511,85,233,196,300,42,43,42,82,98,93,93,43],
        [42,40,43,42,40,10,50,10,41,478,71,448,76,479,71,455,76,558,97,576,93,559,97,543,488,512,85,487,527,85,484,542,98,258,93,281,300,116,317,40,43,40,43,93,98,98,98,93],
        [60,40,50,65,65,358,408,65,509,86,428,64,432,385,65,430,137,325,341,393,65,447,76,357,409,65,457,489,511,86,324,429,64,455,487,541,96,575,93,557,96,577,93,340,394,65,317,64],
        [199,300,64,43,42,65,86,76,64,86,76,65,65,64,60,65,382,137,103,119,50,222,20,134,101,300,40,122,168,257,43,317,100,301,40,183,41,166,274,43,324,282,43,545,558,96,578,93],
        [541,486,562,96,93,98,93,93,43,41,40,43,41,40,40,50,118,158,10,134,106,117,316,40,200,301,105,132,381,50,340,394,65,558,96,576,93,542,96,356,410,65,545,96,559,96,93,65],
        [65,50,40,43,42,40,40,50,40,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407,360,65,385,54,430,137,509,85,330,168,200,301,199,257,43,317,157,41,221,42,167,273],
        [43,277,329,105,121,133,159,41,223,42,166,198,300,119,103,60,116,225,42,361,404,388,429,60,65,60,65,54,40,40,43,42,41,60,40,40,54,43,41,43,42,43,42,41,54,60,65,358],
        [408,65,509,86,431,384,65,138,430,137,389,300,64,168,257,43,317,167,273,43,277,329,43,185,557,94,575,94,388,301,64,183,457,477,74,449,75,559,94,166,258,43,316,181,429,64,346,65],
        [75,41,43,41,74,41,64,41,43,41,43,41,64,60,65,60,382,137,357,316,54,200,301,199,257,43,273,43,277,329,43,233,541,94,575,94,356,317,54,231,489,525,84,513,86,543,94,198],
        [300,229,381,54,434,65,388,346,65,54,65,42,43,42,84,42,54,42,43,42,43,42,54,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,405,316,64,200],
        [301,199,257,43,273,43,277,329,43,233,541,94,575,94,404,317,64,231,489,525,84,513,85,543,94,198,300,229,429,64,340,394,65,64,65,42,43,42,84,42,64,42,43,42,43,42,64,60],
        [65,60,382,137,341,300,54,168,257,43,317,167,273,43,277,329,43,185,557,94,575,94,340,301,54,183,457,477,74,449,76,559,94,166,258,43,316,181,381,54,434,65,394,65,76,41,43,41],
        [74,41,54,41,43,41,43,41,54,50,65,65,432,64,358,382,137,408,65,509,86,330,168,200,301,199,257,43,317,157,41,221,42,434,64,167,273,43,277,329,105,121,133,159,41,223,42,166],
        [198,300,119,103,50,116,225,42,381,50,409,65,64,40,40,43,42,41,50,40,40,64,43,41,43,42,43,42,41,64,50,65,65,65,43,41,43,41,270,169,320,43,327,280,43,573,93,326],
        [391,344,65,445,75,390,407,360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,42,526,82,512,85,527,82,487,232,530,82,121,225,20,196,301,42,321,43,42],
        [42,20,82,85,60,42,156,10,168,119,159,10,183,134,105,161,10,166,132,429,60,388,346,65,558,95,404,362,65,544,95,576,93,561,95,386,65,447,75,457,477,71,453,449,75,481,489,511],
        [85,529,104,117,60,221,20,232,197,223,20,231,42,82,42,82,10,85,85,75,75,75,65,65,60,31,10,60,31,220,20,200,136,183,159,10,166,231,223,20,42,525,82,511,85,455,477,71],
        [447,75,478,71,448,75,487,527,82,512,85,543,560,95,485,541,98,575,93,362,389,345,65,453,562,95,405,429,385,65,481,182,449,75,361,479,180,388,346,65,75,65,71,75,95,71,75,65],
        [65,75,65,95,98,559,93,576,93,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,42,10,40,197,120,60,20,20,198,232,530,82,196,301,42,324,258],
        [43,268,180,161,105,164,282,31,481,73,562,93,322,43,225,132,122,10,20,20,42,31,10,31,31,43,42,42,82,42,527,222,197,133,514,85,542,98,576,93,105,20,161,10,121,10,20,20],
        [20,82,85,480,73,75,31,159,165,134,477,71,447,75,106,120,10,222,20,198,184,10,268,31,122,105,157,10,479,71,455,482,71,449,71,185,10,71,75,10,40,42,10,10,31,31,50,42],
        [31,60,65,60,382,137,346,433,65,136,257,53,389,405,361,65,511,85,381,121,525,85,135,345,119,221,52,199,233,197,527,85,300,42,269,281,43,53,43,42,52,42,50,53,50,50,65,65],
        [65,50,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,301,42,322,42,258,43,268,478,73,448,75],
        [456,164,181,133,10,228,325,42,43,20,31,31,73,43,42,20,42,62,231,42,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447,75,453,75,479,73,458,75,73,65,65,60],
        [60,62,42,31,10,31,10,166,186,102,156,10,477,71,447,75,165,268,31,301,200,257,43,321,43,325,281,43,456,479,71,455,75,482,73,450,75,73,73,43,42,43,31,10,51,31,183,166],
        [223,230,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,448,75,456,161,164,282,31,453,479,73,75,73,31,31,73,31,43,42,20,42,62,231,42,198,526,82,225,62,410,118,133],
        [428,60,388,346,65,356,386,65,447,75,453,75,479,73,458,75,73,65,65,60,60,62,42,31,31,60,60,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221],
        [20,196,301,42,258,43,268,31,43,42,20,42,62,231,42,198,526,82,225,62,410,234,197,300,42,257,43,165,268,31,322,43,324,282,43,543,456,448,75,478,73,576,93,487,529,82,512,86],
        [345,65,75,98,73,93,43,31,42,62,62,42,60,10,60,10,31,31,134,220,20,122,157,10,167,200,183,160,10,106,221,20,166,199,133,428,60,234,222,20,198,389,345,65,357,409,65,232],
        [196,301,42,258,43,268,180,478,73,456,75,447,75,73,31,43,42,62,65,65,42,62,60,42,31,10,159,164,478,71,448,75,105,185,10,455,71,481,73,558,97,222,20,269,31,198,300,233],
        [42,528,82,226,62,487,82,544,98,578,93,562,97,456,196,321,40,42,42,97,43,42,10,31,31,42,31,40,60,31,60,65,60,382,137,432,65,103,119,134,159,182,101,157,10,167,100,158],
        [10,166,181,380,51,389,345,65,447,75,180,381,51,455,75,481,73,558,97,356,410,65,434,65,485,86,511,86,529,541,98,575,93,561,97,457,450,75,388,346,65,75,65,97,86,65,51,65],
        [51,31,10,31,10,51,183,166,223,231,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,161,164,282,31,454,448,75,481,73,324,229,42,525,82,511,86,545,557,93,488,527,82,487],
        [86,544,98,562,93,98,98,93,43,73,31,31,31,43,42,20,42,200,524,82,510,86,455,479,75,448,75,487,527,82,86,541,98,575,93,557,97,543,98,559,93,576,93,528,198,234,118,220],
        [20,525,82,511,86,489,514,82,221,116,132,233,20,62,20,20,82,98,20,62,513,82,232,42,82,512,86,488,546,98,388,409,346,65,482,75,356,380,100,117,50,221,20,132,161,51,181,434],
        [65,450,75,453,75,514,86,529,196,234,20,62,82,86,51,50,50,65,65,86,86,98,480,73,558,97,446,76,487,527,82,86,543,98,576,93,561,97,457,447,75,282,165,268,31,300,258,43],
        [322,43,324,182,199,269,161,180,482,73,102,164,281,31,73,31,10,31,31,43,42,31,43,43,31,73,97,32,231,42,198,526,82,512,86,527,82,487,86,542,98,576,93,543,98,559,93,488],
        [546,98,233,196,301,42,258,43,268,180,478,73,161,164,282,31,93,31,31,31,43,42,82,98,42,31,31,50,222,20,198,223,20,231,42,526,82,512,86,136,527,82,487,86,542,98,576,93],
        [543,98,559,93,488,546,98,233,121,225,20,196,301,42,258,43,268,478,73,161,184,167,322,43,324,282,43,93,42,31,51,31,43,42,20,82,98,60,42,119,50,134,156,10,220,20,168,122],
        [157,10,167,200,133,380,50,186,158,10,166,185,159,10,183,106,160,10,221,20,199,389,345,65,447,75,357,453,75,479,73,409,65,433,65,458,448,75,510,86,556,97,231,223,20,42,526,82],
        [488,86,544,98,513,86,559,93,576,93,527,222,196,234,20,62,20,82,98,73,65,65,42,10,31,31,31,51,50,42,31,40,31,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85],
        [406,431,384,65,138,430,137,103,119,134,159,182,101,157,10,167,100,158,10,166,181,428,61,341,393,65,447,76,180,429,61,455,76,481,73,558,97,404,362,65,386,65,485,85,511,85,529,541],
        [98,575,93,561,97,457,450,76,340,394,65,76,65,97,85,65,61,65,61,31,10,31,10,61,183,166,223,231,198,116,222,20,196,301,42,322,42,258,43,268,180,478,73,161,164,282,31,454],
        [448,76,481,73,324,229,42,525,82,511,85,545,557,93,488,527,82,487,85,544,98,562,93,98,98,93,43,73,31,31,31,43,42,20,42,200,524,82,510,85,455,479,76,448,76,487,527,82],
        [85,541,98,575,93,557,97,543,98,559,93,576,93,528,198,234,118,220,20,525,82,511,85,489,514,82,221,116,132,233,20,52,20,20,82,98,20,52,513,82,232,42,82,512,85,488,546,98],
        [340,361,394,65,482,76,404,428,100,117,60,221,20,132,161,61,181,386,65,450,76,453,76,514,85,529,196,234,20,52,82,85,61,60,60,65,65,85,85,98,480,73,558,97,446,75,487,527],
        [82,85,543,98,576,93,561,97,457,447,76,282,165,268,31,300,258,43,322,43,324,182,199,269,161,180,482,73,102,164,281,31,73,31,10,31,31,43,42,31,43,43,31,73,97,32,231,42],
        [198,526,82,512,85,527,82,487,85,542,98,576,93,543,98,559,93,488,546,98,233,196,301,42,258,43,268,180,478,73,161,164,282,31,93,31,31,31,43,42,82,98,42,31,31,60,222,20],
        [198,223,20,231,42,526,82,512,85,136,527,82,487,85,542,98,576,93,543,98,559,93,488,546,98,233,121,225,20,196,301,42,258,43,268,478,73,161,184,167,322,43,324,282,43,93,42,31],
        [61,31,43,42,20,82,98,50,42,119,60,134,156,10,220,20,168,122,157,10,167,200,133,428,60,186,158,10,166,185,159,10,183,106,160,10,221,20,199,341,393,65,447,76,405,453,76,479],
        [73,361,65,385,65,458,448,76,510,85,556,97,231,223,20,42,526,82,488,85,544,98,513,85,559,93,576,93,527,222,196,234,20,52,20,82,98,73,65,65,42,10,31,31,31,61,60,42],
        [31,40,31,60,60,65,60,382,137,432,65,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,301,42,322,42,258,43,268,478,73,448,76,456,164,181,133,10,228],
        [325,42,43,20,31,31,73,43,42,20,42,52,231,42,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,73,458,76,73,65,65,50,50,52,42,31,10,31],
        [10,166,186,102,156,10,477,71,447,76,165,268,31,301,200,257,43,321,43,325,281,43,456,479,71,455,76,482,73,450,76,73,73,43,42,43,31,10,61,31,183,166,223,230,198,116,222,20],
        [196,301,42,322,42,258,43,268,180,478,73,448,76,456,161,164,282,31,453,479,73,76,73,31,31,73,31,43,42,20,42,52,231,42,198,526,82,225,52,362,118,133,380,50,340,394,65,404],
        [434,65,447,76,453,76,479,73,458,76,73,65,65,50,50,52,42,31,31,50,50,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,301,42,258,43],
        [268,31,43,42,20,42,52,231,42,198,526,82,225,52,362,234,197,300,42,257,43,165,268,31,322,43,324,282,43,543,456,448,76,478,73,576,93,487,529,82,512,85,393,65,76,98,73,93],
        [43,31,42,52,52,42,50,10,50,10,31,31,134,220,20,122,157,10,167,200,183,160,10,106,221,20,166,199,133,380,50,234,222,20,198,341,393,65,405,361,65,232,196,301,42,258,43,268],
        [180,478,73,456,76,447,76,73,31,43,42,52,65,65,42,52,50,42,31,10,159,164,478,71,448,76,105,185,10,455,71,481,73,558,97,222,20,269,31,198,300,233,42,528,82,226,52,487],
        [82,544,98,578,93,562,97,456,196,321,40,42,42,97,43,42,10,31,31,42,31,40,50,31,50,65,65,358,408,65,509,86,431,384,65,138,430,137,394,136,257,63,341,357,409,65,511,86],
        [429,121,525,86,135,393,119,221,62,199,233,197,386,65,527,86,300,42,269,281,43,63,43,42,62,42,60,63,60,60,65,65,65,60,63,60,65,60,382,137,432,65,103,119,50,222,20,198],
        [134,223,20,231,42,526,82,512,86,527,82,487,232,530,82,121,225,20,196,301,42,321,43,42,42,20,82,86,50,42,156,10,168,119,159,10,183,134,105,161,10,166,132,381,50,340,394,65],
        [558,96,356,410,65,544,96,576,93,561,96,434,65,447,76,457,477,71,453,449,76,481,489,511,86,529,104,117,50,221,20,232,197,223,20,231,42,82,42,82,10,86,86,76,76,76,65,65],
        [50,31,10,50,31,220,20,200,136,183,159,10,166,231,223,20,42,525,82,511,86,455,477,71,447,76,478,71,448,76,487,527,82,512,86,543,560,96,485,541,98,575,93,410,341,393,65,453],
        [562,96,357,381,433,65,481,182,449,76,409,479,180,340,394,65,76,65,71,76,96,71,76,65,65,76,65,96,98,559,93,576,93,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10],
        [164,121,10,20,10,20,82,42,10,40,197,120,50,20,20,198,232,530,82,196,301,42,324,258,43,268,180,161,105,164,282,31,481,73,562,93,322,43,225,132,122,10,20,20,42,31,10,31],
        [31,43,42,42,82,42,527,222,197,133,514,86,542,98,576,93,105,20,161,10,121,10,20,20,20,82,86,480,73,76,31,159,165,134,477,71,447,76,106,120,10,222,20,198,184,10,268,31],
        [122,105,157,10,479,71,455,482,71,449,71,185,10,71,76,10,40,42,10,10,31,31,60,42,31,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407,360,65,509,85,406,431],
        [384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,120,226,20,404,132,429,60,388,101,60,157,10,167,346,65,558,95,576,94,542,95,362,65,545,95,561,95,386,65,447,75,457,481],
        [184,159,10,183,31,71,71,75,75,31,65,60,60,20,42,60,42,156,10,168,119,159,10,183,31,134,478,71,448,75,166,479,71,455,184,482,71,105,161,10,257,164,269,31,43,31,31,10],
        [71,75,31,60,220,20,200,136,183,159,10,31,477,71,447,75,231,223,20,198,455,479,71,448,75,487,525,82,511,85,526,82,512,85,543,560,95,94,557,97,575,94,558,97,576,94,160,134],
        [106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,31,20,30,104,60,10,166,184,482,71,164,269,31,276,300,228,196,330,42,529,84,258,43,161,105,322,43,225],
        [135,20,60,42,10,31,42,42,43,31,31,71,31,528,84,85,479,158,165,133,450,75,558,97,576,94,105,121,10,20,10,10,10,71,75,42,223,197,134,525,82,511,85,104,20,157,10,122],
        [158,10,166,479,71,455,185,160,10,482,71,164,269,31,300,42,43,31,71,75,31,20,20,42,42,50,42,31,60,65,60,382,137,362,433,65,136,321,54,389,345,65,447,75,405,381,105,477],
        [75,135,361,103,157,51,167,185,165,479,75,268,31,301,329,43,54,43,31,51,31,50,54,50,50,65,65,65,50,54,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159],
        [183,166,100,158,10,258,31,164,269,31,300,526,84,199,322,43,225,231,222,20,196,229,276,181,31,330,43,486,512,86,529,84,477,71,447,75,541,94,561,456,479,71,455,75,560,97,546,94],
        [97,97,94,84,43,42,42,62,42,42,43,31,10,31,168,476,71,446,75,223,230,117,221,20,199,116,222,20,198,229,428,62,389,345,65,186,357,453,75,409,65,485,86,526,84,511,86,228],
        [429,62,386,65,487,86,529,84,542,98,557,97,575,94,545,98,489,514,86,388,346,65,448,75,455,75,560,97,481,185,102,156,10,166,101,157,10,478,71,450,75,456,75,97,10,31,10,51],
        [75,65,98,62,65,51,65,62,42,20,42,20,62,231,198,455,479,71,75,557,97,575,94,487,527,86,512,86,541,98,559,97,543,94,576,94,480,166,186,102,156,10,477,71,447,75,457,450],
        [71,157,100,132,185,10,51,10,10,71,97,10,51,449,71,184,31,71,448,75,456,562,97,345,388,356,410,65,530,86,428,116,101,60,157,10,132,225,62,229,386,65,450,75,481,164,186,10],
        [51,71,75,62,60,60,65,65,65,75,97,528,84,545,98,559,97,489,511,86,330,197,300,42,258,43,268,322,43,276,577,94,167,230,301,225,228,530,84,118,196,329,42,84,42,20,42,42],
        [43,42,31,43,43,42,84,98,42,42,41,183,31,166,478,71,448,75,479,71,455,75,558,97,576,94,559,97,543,94,456,562,97,185,164,269,31,300,526,84,199,258,43,322,43,225,231,222],
        [20,196,229,276,330,43,94,43,42,42,62,42,42,43,31,71,97,31,60,60,156,10,168,119,159,10,183,31,478,71,448,75,166,136,479,71,455,75,558,97,576,94,559,97,543,94,456,562],
        [97,185,105,161,10,164,269,31,300,526,84,199,258,43,276,322,43,225,231,330,43,94,62,42,31,42,43,31,10,71,97,50,31,134,220,20,106,221,20,199,133,428,60,234,222,20,198,233],
        [223,20,231,122,157,10,224,20,167,389,345,65,357,409,65,485,86,526,84,511,86,385,65,446,75,490,527,84,512,86,540,98,183,159,10,31,478,71,456,75,560,97,449,75,543,94,576,94],
        [479,158,164,186,10,51,10,71,97,84,65,65,31,20,42,42,42,62,60,42,30,60,31,60,65,60,382,137,432,65,103,119,134,159,182,166,100,158,10,258,31,164,269,31,300,526,84,512],
        [86,488,199,322,43,225,276,181,31,51,43,42,42,84,43,31,10,31,51,183,31,166,478,71,161,51,346,102,133,380,50,388,356,410,65,434,65,485,86,526,84,514,86,489,86,544,98,530],
        [84,86,65,65,50,50,51,31,50,222,20,198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,269,31,300,228,526,84,512,86,488,196,133,20,321,43,42,42,84,42],
        [43,31,10,31,51,183,31,166,478,71,161,51,346,186,165,268,31,301,229,197,329,42,489,525,84,513,86,487,527,84,86,84,84,42,42,43,31,51,51,31,50,20,50,20,42,42,119,50],
        [134,156,10,220,20,106,221,20,199,168,183,159,10,31,160,51,478,71,166,346,161,51,186,165,268,31,301,231,224,20,197,229,122,329,42,489,525,84,513,86,487,527,84,86,84,84,20,42],
        [42,42,43,31,51,51,31,31,42,30,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,166,100,158,10,258,31,164,269,31,300,526],
        [84,512,85,488,199,322,43,225,276,181,31,61,43,42,42,84,43,31,10,31,61,183,31,166,478,71,161,61,394,102,133,428,60,340,404,362,65,386,65,485,85,526,84,514,85,489,85,544],
        [98,530,84,85,65,65,60,60,61,31,60,222,20,198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,269,31,300,228,526,84,512,85,488,196,133,20,321,43,42,42],
        [84,42,43,31,10,31,61,183,31,166,478,71,161,61,394,186,165,268,31,301,229,197,329,42,489,525,84,513,85,487,527,84,85,84,84,42,42,43,31,61,61,31,60,20,60,20,42,42],
        [119,60,134,156,10,220,20,106,221,20,199,168,183,159,10,31,160,61,478,71,166,394,161,61,186,165,268,31,301,231,224,20,197,229,122,329,42,489,525,84,513,85,487,527,84,85,84,84],
        [20,42,42,42,43,31,61,61,31,31,42,30,60,60,65,60,382,137,432,65,103,119,134,159,183,166,100,158,10,258,31,164,269,31,300,526,84,199,322,43,225,231,222,20,196,229,276,181],
        [31,330,43,486,512,85,529,84,477,71,447,76,541,94,561,456,479,71,455,76,560,97,546,94,97,97,94,84,43,42,42,52,42,42,43,31,10,31,168,476,71,446,76,223,230,117,221,20],
        [199,116,222,20,198,229,380,52,341,393,65,186,405,453,76,361,65,485,85,526,84,511,85,228,381,52,434,65,487,85,529,84,542,98,557,97,575,94,545,98,489,514,85,340,394,65,448,76],
        [455,76,560,97,481,185,102,156,10,166,101,157,10,478,71,450,76,456,76,97,10,31,10,61,76,65,98,52,65,61,65,52,42,20,42,20,52,231,198,455,479,71,76,557,97,575,94,487],
        [527,85,512,85,541,98,559,97,543,94,576,94,480,166,186,102,156,10,477,71,447,76,457,450,71,157,100,132,185,10,61,10,10,71,97,10,61,449,71,184,31,71,448,76,456,562,97,393],
        [340,404,362,65,530,85,380,116,101,50,157,10,132,225,52,229,434,65,450,76,481,164,186,10,61,71,76,52,50,50,65,65,65,76,97,528,84,545,98,559,97,489,511,85,330,197,300,42],
        [258,43,268,322,43,276,577,94,167,230,301,225,228,530,84,118,196,329,42,84,42,20,42,42,43,42,31,43,43,42,84,98,42,42,41,183,31,166,478,71,448,76,479,71,455,76,558,97],
        [576,94,559,97,543,94,456,562,97,185,164,269,31,300,526,84,199,258,43,322,43,225,231,222,20,196,229,276,330,43,94,43,42,42,52,42,42,43,31,71,97,31,50,50,156,10,168,119],
        [159,10,183,31,478,71,448,76,166,136,479,71,455,76,558,97,576,94,559,97,543,94,456,562,97,185,105,161,10,164,269,31,300,526,84,199,258,43,276,322,43,225,231,330,43,94,52,42],
        [31,42,43,31,10,71,97,60,31,134,220,20,106,221,20,199,133,380,50,234,222,20,198,233,223,20,231,122,157,10,224,20,167,341,393,65,405,361,65,485,85,526,84,511,85,433,65,446],
        [76,490,527,84,512,85,540,98,183,159,10,31,478,71,456,76,560,97,449,76,543,94,576,94,479,158,164,186,10,61,10,71,97,84,65,65,31,20,42,42,42,52,50,42,30,50,31,50],
        [65,65,358,408,65,509,86,431,384,65,138,430,137,410,136,321,64,341,393,65,447,76,357,429,105,477,76,135,409,103,157,61,167,185,165,386,65,479,76,268,31,301,329,43,64,43,31,61],
        [31,60,64,60,60,65,65,65,60,64,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,120,226,20,356,132,381,50,340,101,50,157,10,167,394,65,558,96,576,94,542,96],
        [410,65,545,96,561,96,434,65,447,76,457,481,184,159,10,183,31,71,71,76,76,31,65,50,50,20,42,50,42,156,10,168,119,159,10,183,31,134,478,71,448,76,166,479,71,455,184,482],
        [71,105,161,10,257,164,269,31,43,31,31,10,71,76,31,50,220,20,200,136,183,159,10,31,477,71,447,76,231,223,20,198,455,479,71,448,76,487,525,82,511,86,526,82,512,86,543,560],
        [96,94,557,97,575,94,558,97,576,94,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,31,20,30,104,50,10,166,184,482,71,164,269,31,276,300,228],
        [196,330,42,529,84,258,43,161,105,322,43,225,135,20,50,42,10,31,42,42,43,31,31,71,31,528,84,86,479,158,165,133,450,76,558,97,576,94,105,121,10,20,10,10,10,71,76,42],
        [223,197,134,525,82,511,86,104,20,157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,269,31,300,42,43,31,71,76,31,20,20,42,42,60,42,31,50,65,65,65,43,31,43,42],
        [43,42,254,201,304,43,319,272,43,170,318,169,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,120,226],
        [20,404,132,429,60,388,101,60,157,10,167,346,65,558,95,576,93,542,95,362,65,545,95,561,95,386,65,447,75,457,481,184,159,10,183,41,71,71,75,75,41,65,60,60,20,32,60,32],
        [156,10,168,119,159,10,183,41,134,478,71,448,75,166,479,71,455,184,482,71,105,161,10,305,164,317,41,43,41,41,10,71,75,41,60,220,20,200,136,183,159,10,41,477,71,447,75,231],
        [223,20,198,455,479,71,448,75,487,525,82,511,85,526,82,512,85,543,560,95,93,557,97,575,93,558,97,576,93,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20],
        [10,10,71,41,20,40,104,60,10,166,184,482,71,164,317,41,324,252,228,196,282,32,529,83,306,43,161,105,274,43,225,135,20,60,32,10,41,32,32,43,41,41,71,41,528,83,85,479],
        [158,165,133,450,75,558,97,576,93,105,121,10,20,10,10,10,71,75,32,223,197,134,525,82,511,85,104,20,157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,317,41,252,32,43],
        [41,71,75,41,20,20,32,32,50,32,41,60,65,60,382,137,362,433,65,136,273,53,389,345,65,447,75,405,381,105,477,75,135,361,103,157,51,167,185,165,479,75,316,41,253,281,43,53],
        [43,41,51,41,50,53,50,50,65,65,65,50,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,166,100,158,10,306,41,164,317,41,252,526,83,199,274,43,225],
        [231,222,20,196,229,324,181,41,282,43,486,512,86,529,83,477,71,447,75,541,93,561,456,479,71,455,75,560,97,546,93,97,97,93,83,43,32,32,62,32,32,43,41,10,41,168,476,71],
        [446,75,223,230,117,221,20,199,116,222,20,198,229,428,62,389,345,65,186,357,453,75,409,65,485,86,526,83,511,86,228,429,62,386,65,487,86,529,83,542,98,557,97,575,93,545,98,489],
        [514,86,388,346,65,448,75,455,75,560,97,481,185,102,156,10,166,101,157,10,478,71,450,75,456,75,97,10,41,10,51,75,65,98,62,65,51,65,62,32,20,32,20,62,231,198,455,479],
        [71,75,557,97,575,93,487,527,86,512,86,541,98,559,97,543,93,576,93,480,166,186,102,156,10,477,71,447,75,457,450,71,157,100,132,185,10,51,10,10,71,97,10,51,449,71,184,41],
        [71,448,75,456,562,97,345,388,356,410,65,530,86,428,116,101,60,157,10,132,225,62,229,386,65,450,75,481,164,186,10,51,71,75,62,60,60,65,65,65,75,97,528,83,545,98,559,97],
        [489,511,86,282,197,252,32,306,43,316,274,43,324,577,93,230,167,253,225,228,530,83,118,196,281,32,83,32,20,32,32,43,41,32,43,43,32,83,98,32,32,31,183,41,166,478,71,448],
        [75,479,71,455,75,558,97,576,93,559,97,543,93,456,562,97,185,164,317,41,252,526,83,199,306,43,274,43,225,231,222,20,196,229,324,282,43,93,43,32,32,62,32,32,43,41,71,97],
        [41,60,60,156,10,168,119,159,10,183,41,478,71,448,75,166,136,479,71,455,75,558,97,576,93,559,97,543,93,456,562,97,185,105,161,10,164,317,41,252,526,83,199,306,43,324,274,43],
        [225,231,282,43,93,62,32,41,32,43,41,10,71,97,50,41,134,220,20,200,106,221,20,199,133,428,60,234,222,20,198,233,223,20,231,122,157,10,224,20,167,389,345,65,357,409,65,485],
        [86,526,83,511,86,385,65,446,75,490,527,83,512,86,540,98,183,159,10,41,478,71,456,75,560,97,449,75,543,93,576,93,479,158,164,186,10,51,10,71,97,83,65,65,41,20,32,32],
        [32,62,60,32,40,32,60,41,60,65,60,382,137,432,65,103,119,134,159,182,166,100,158,10,306,41,164,317,41,252,526,83,512,86,488,199,274,43,225,324,181,41,51,43,32,32,83,43],
        [41,10,41,51,183,41,166,478,71,161,51,346,102,133,380,50,388,356,410,65,434,65,485,86,526,83,514,86,489,86,544,98,530,83,86,65,65,50,50,51,41,50,222,20,198,223,20,231],
        [121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,317,41,252,228,526,83,512,86,488,196,133,20,273,43,32,32,83,32,43,41,10,41,51,183,41,166,478,71,161,51,346,186,165],
        [316,41,253,229,197,281,32,489,525,83,513,86,487,527,83,86,83,83,32,32,43,41,51,51,41,50,20,50,20,32,32,119,50,134,156,10,220,20,200,106,221,20,199,168,183,159,10,41],
        [160,51,478,71,166,346,161,51,186,165,316,41,253,231,224,20,197,229,122,281,32,489,525,83,513,86,487,527,83,86,83,83,20,32,32,32,43,41,51,51,41,41,32,40,32,50,50,65],
        [65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,166,100,158,10,306,41,164,317,41,252,526,83,512,85,488,199,274,43,225,324,181,41,61,43],
        [32,32,83,43,41,10,41,61,183,41,166,478,71,161,61,394,102,133,428,60,340,404,362,65,386,65,485,85,526,83,514,85,489,85,544,98,530,83,85,65,65,60,60,61,41,60,222,20],
        [198,223,20,231,121,225,20,135,120,226,20,134,159,182,166,101,157,10,164,317,41,252,228,526,83,512,85,488,196,133,20,273,43,32,32,83,32,43,41,10,41,61,183,41,166,478,71,161],
        [61,394,186,165,316,41,253,229,197,281,32,489,525,83,513,85,487,527,83,85,83,83,32,32,43,41,61,61,41,60,20,60,20,32,32,119,60,134,156,10,220,20,200,106,221,20,199,168],
        [183,159,10,41,160,61,478,71,166,394,161,61,186,165,316,41,253,231,224,20,197,229,122,281,32,489,525,83,513,85,487,527,83,85,83,83,20,32,32,32,43,41,61,61,41,41,32,40],
        [32,60,60,65,60,382,137,432,65,103,119,134,159,183,166,100,158,10,306,41,164,317,41,252,526,83,199,274,43,225,231,222,20,196,229,324,181,41,282,43,486,512,85,529,83,477,71,447],
        [76,541,93,561,456,479,71,455,76,560,97,546,93,97,97,93,83,43,32,32,52,32,32,43,41,10,41,168,476,71,446,76,223,230,117,221,20,199,116,222,20,198,229,380,52,341,393,65],
        [186,405,453,76,361,65,485,85,526,83,511,85,228,381,52,434,65,487,85,529,83,542,98,557,97,575,93,545,98,489,514,85,340,394,65,448,76,455,76,560,97,481,185,102,156,10,166,101],
        [157,10,478,71,450,76,456,76,97,10,41,10,61,76,65,98,52,65,61,65,52,32,20,32,20,52,231,198,455,479,71,76,557,97,575,93,487,527,85,512,85,541,98,559,97,543,93,576],
        [93,480,166,186,102,156,10,477,71,447,76,457,450,71,157,100,132,185,10,61,10,10,71,97,10,61,449,71,184,41,71,448,76,456,562,97,393,340,404,362,65,530,85,380,116,101,50,157],
        [10,132,225,52,229,434,65,450,76,481,164,186,10,61,71,76,52,50,50,65,65,65,76,97,528,83,545,98,559,97,489,511,85,282,197,252,32,306,43,316,274,43,324,577,93,230,167,253],
        [225,228,530,83,118,196,281,32,83,32,20,32,32,43,41,32,43,43,32,83,98,32,32,31,183,41,166,478,71,448,76,479,71,455,76,558,97,576,93,559,97,543,93,456,562,97,185,164],
        [317,41,252,526,83,199,306,43,274,43,225,231,222,20,196,229,324,282,43,93,43,32,32,52,32,32,43,41,71,97,41,50,50,156,10,168,119,159,10,183,41,478,71,448,76,166,136,479],
        [71,455,76,558,97,576,93,559,97,543,93,456,562,97,185,105,161,10,164,317,41,252,526,83,199,306,43,324,274,43,225,231,282,43,93,52,32,41,32,43,41,10,71,97,60,41,134,220],
        [20,200,106,221,20,199,133,380,50,234,222,20,198,233,223,20,231,122,157,10,224,20,167,341,393,65,405,361,65,485,85,526,83,511,85,433,65,446,76,490,527,83,512,85,540,98,183,159],
        [10,41,478,71,456,76,560,97,449,76,543,93,576,93,479,158,164,186,10,61,10,71,97,83,65,65,41,20,32,32,32,52,50,32,40,32,50,41,50,65,65,358,408,65,509,86,431,384],
        [65,138,430,137,410,136,273,63,341,393,65,447,76,357,429,105,477,76,135,409,103,157,61,167,185,165,386,65,479,76,316,41,253,281,43,63,43,41,61,41,60,63,60,60,65,65,65,60],
        [63,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,120,226,20,356,132,381,50,340,101,50,157,10,167,394,65,558,96,576,93,542,96,410,65,545,96,561,96,434,65,447],
        [76,457,481,184,159,10,183,41,71,71,76,76,41,65,50,50,20,32,50,32,156,10,168,119,159,10,183,41,134,478,71,448,76,166,479,71,455,184,482,71,105,161,10,305,164,317,41,43],
        [41,41,10,71,76,41,50,220,20,200,136,183,159,10,41,477,71,447,76,231,223,20,198,455,479,71,448,76,487,525,82,511,86,526,82,512,86,543,560,96,93,557,97,575,93,558,97,576],
        [93,160,134,106,122,157,10,224,20,167,185,164,104,159,10,482,71,121,10,20,10,10,71,41,20,40,104,50,10,166,184,482,71,164,317,41,324,252,228,196,282,32,529,83,306,43,161,105],
        [274,43,225,135,20,50,32,10,41,32,32,43,41,41,71,41,528,83,86,479,158,165,133,450,76,558,97,576,93,105,121,10,20,10,10,10,71,76,32,223,197,134,525,82,511,86,104,20],
        [157,10,122,158,10,166,479,71,455,185,160,10,482,71,164,317,41,252,32,43,41,71,76,41,20,20,32,32,60,32,41,50,65,65,65,43,278,328,43,573,94,391,344,65,445,75,390,407],
        [360,65,509,85,406,431,384,65,138,430,137,103,119,60,222,20,198,134,223,20,231,32,526,82,512,85,527,82,487,232,530,82,121,225,20,196,253,32,273,43,32,32,20,82,85,60,32,156],
        [10,168,119,159,10,183,134,105,161,10,166,132,429,60,388,346,65,558,95,404,362,65,544,95,576,94,561,95,386,65,447,75,457,477,71,453,449,75,481,489,511,85,529,104,117,60,221,20],
        [232,197,223,20,231,32,82,32,82,10,85,85,75,75,75,65,65,60,41,10,60,41,220,20,200,136,183,159,10,166,231,223,20,32,525,82,511,85,455,477,71,447,75,478,71,448,75,487],
        [527,82,512,85,543,560,95,485,541,98,575,94,362,389,345,65,453,562,95,405,429,385,65,481,182,449,75,361,479,180,388,346,65,75,65,71,75,95,71,75,65,65,75,65,95,98,559,94],
        [576,94,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,32,10,30,197,120,60,20,20,198,232,530,82,196,253,32,276,306,43,316,180,161,105,164,330],
        [41,481,74,562,94,274,43,225,132,122,10,20,20,32,41,10,41,41,43,32,32,82,32,527,222,197,133,514,85,542,98,576,94,105,20,161,10,121,10,20,20,20,82,85,480,74,75,41],
        [159,165,134,477,71,447,75,106,120,10,222,20,198,184,10,122,105,157,10,317,41,252,233,32,528,82,487,82,85,43,10,30,32,10,10,41,41,50,32,41,60,65,60,382,137,346,433,65],
        [136,305,54,389,405,361,65,511,85,381,121,525,85,135,345,119,221,52,199,233,197,527,85,252,32,317,329,43,54,43,32,52,32,50,54,50,50,65,65,65,50,54,50,65,65,358,408,65],
        [509,86,431,384,65,138,430,137,103,119,134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,478,74,448,75,456,164,181,133,10,228,277,32,43],
        [20,41,41,74,43,32,20,32,62,231,32,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447,75,453,75,479,74,458,75,74,65,65,60,60,62,32,41,10,41,10,166,186],
        [102,156,10,477,71,447,75,165,316,41,253,200,305,43,273,43,277,329,43,456,479,71,455,75,482,74,450,75,74,74,43,32,43,41,10,51,41,183,166,223,230,198,116,222,20,196,253,32],
        [274,32,306,43,316,180,478,74,448,75,456,161,164,330,41,453,479,74,75,74,41,41,74,41,43,32,20,32,62,231,32,198,526,82,225,62,410,118,133,428,60,388,346,65,356,386,65,447],
        [75,453,75,479,74,458,75,74,65,65,60,60,62,32,41,41,60,60,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,253,32,306,43,316,41,43],
        [32,20,32,62,231,32,198,526,82,225,62,410,234,197,252,32,305,43,165,316,41,274,43,276,330,43,543,456,448,75,478,74,576,94,487,529,82,512,86,345,65,75,98,74,94,43,41,32],
        [62,62,32,60,10,60,10,41,41,134,220,20,122,157,10,200,167,183,160,10,106,221,20,199,166,133,428,60,234,222,20,198,389,345,65,357,409,65,232,196,253,32,306,43,316,180,478,74],
        [456,75,447,75,74,41,43,32,62,65,65,32,62,60,41,32,10,159,164,478,71,448,75,105,185,10,455,71,481,74,558,97,222,20,198,317,41,252,233,32,528,82,226,62,487,82,544,98],
        [578,94,562,97,456,196,273,30,32,32,97,43,32,10,41,41,41,32,30,60,41,60,65,60,382,137,432,65,103,119,134,159,182,101,157,10,167,100,158,10,166,181,380,51,389,345,65,447],
        [75,180,381,51,455,75,481,74,558,97,356,410,65,434,65,485,86,511,86,529,541,98,575,94,561,97,457,450,75,388,346,65,75,65,97,86,65,51,65,51,41,10,41,10,51,183,166,223],
        [231,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,161,164,330,41,454,448,75,481,74,276,229,32,525,82,511,86,545,557,94,488,527,82,487,86,544,98,562,94,98,98,94,43],
        [74,41,41,41,43,32,20,32,200,524,82,510,86,455,479,75,448,75,487,527,82,86,541,98,575,94,557,97,543,98,559,94,576,94,528,198,234,118,220,20,525,82,511,86,489,514,82,221],
        [116,132,233,20,62,20,20,82,98,20,62,513,82,232,32,82,512,86,488,546,98,388,409,346,65,482,75,356,380,100,117,50,221,20,132,161,51,181,434,65,450,75,453,75,514,86,529,196],
        [234,20,62,82,86,51,50,50,65,65,86,86,98,480,74,558,97,446,76,487,527,82,86,543,98,576,94,561,97,457,447,75,330,165,316,41,252,306,43,274,43,276,199,182,317,161,180,482],
        [74,102,164,329,41,74,41,10,41,41,43,41,32,43,43,41,74,97,42,231,32,198,526,82,512,86,527,82,487,86,542,98,576,94,543,98,559,94,488,546,98,233,196,253,32,306,43,316],
        [180,478,74,161,164,330,41,94,41,41,41,43,32,82,98,32,41,41,50,222,20,198,223,20,231,32,526,82,512,86,136,527,82,487,86,542,98,576,94,543,98,559,94,488,546,98,233,121],
        [225,20,196,253,32,306,43,316,478,74,161,184,167,274,43,276,330,43,94,32,41,51,41,43,32,20,82,98,60,32,119,50,134,156,10,220,20,122,157,10,167,200,133,380,50,186,158,10],
        [166,185,159,10,183,106,160,10,221,20,199,389,345,65,447,75,357,453,75,479,74,409,65,433,65,458,448,75,510,86,556,97,231,223,20,32,526,82,488,86,544,98,513,86,559,94,576,94],
        [527,222,196,234,20,62,20,82,98,74,65,65,32,10,41,41,41,51,50,32,41,30,50,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159],
        [182,101,157,10,167,100,158,10,166,181,428,61,341,393,65,447,76,180,429,61,455,76,481,74,558,97,404,362,65,386,65,485,85,511,85,529,541,98,575,94,561,97,457,450,76,340,394,65],
        [76,65,97,85,65,61,65,61,41,10,41,10,61,183,166,223,231,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,161,164,330,41,454,448,76,481,74,276,229,32,525,82,511,85],
        [545,557,94,488,527,82,487,85,544,98,562,94,98,98,94,43,74,41,41,41,43,32,20,32,200,524,82,510,85,455,479,76,448,76,487,527,82,85,541,98,575,94,557,97,543,98,559,94],
        [576,94,528,198,234,118,220,20,525,82,511,85,489,514,82,221,116,132,233,20,52,20,20,82,98,20,52,513,82,232,32,82,512,85,488,546,98,340,361,394,65,482,76,404,428,100,117,60],
        [221,20,132,161,61,181,386,65,450,76,453,76,514,85,529,196,234,20,52,82,85,61,60,60,65,65,85,85,98,480,74,558,97,446,75,487,527,82,85,543,98,576,94,561,97,457,447,76],
        [330,165,316,41,252,306,43,274,43,276,199,182,317,161,180,482,74,102,164,329,41,74,41,10,41,41,43,41,32,43,43,41,74,97,42,231,32,198,526,82,512,85,527,82,487,85,542,98],
        [576,94,543,98,559,94,488,546,98,233,196,253,32,306,43,316,180,478,74,161,164,330,41,94,41,41,41,43,32,82,98,32,41,41,60,222,20,198,223,20,231,32,526,82,512,85,136,527],
        [82,487,85,542,98,576,94,543,98,559,94,488,546,98,233,121,225,20,196,253,32,306,43,316,478,74,161,184,167,274,43,276,330,43,94,32,41,61,41,43,32,20,82,98,50,32,119,60],
        [134,156,10,220,20,122,157,10,167,200,133,428,60,186,158,10,166,185,159,10,183,106,160,10,221,20,199,341,393,65,447,76,405,453,76,479,74,361,65,385,65,458,448,76,510,85,556,97],
        [231,223,20,32,526,82,488,85,544,98,513,85,559,94,576,94,527,222,196,234,20,52,20,82,98,74,65,65,32,10,41,41,41,61,60,32,41,30,60,60,65,60,382,137,432,65,103,119],
        [134,159,183,101,157,10,167,100,158,10,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,478,74,448,76,456,164,181,133,10,228,277,32,43,20,41,41,74,43,32,20,32,52,231],
        [32,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,74,458,76,74,65,65,50,50,52,32,41,10,41,10,166,186,102,156,10,477,71,447,76,165,316,41],
        [253,200,305,43,273,43,277,329,43,456,479,71,455,76,482,74,450,76,74,74,43,32,43,41,10,61,41,183,166,223,230,198,116,222,20,196,253,32,274,32,306,43,316,180,478,74,448,76],
        [456,161,164,330,41,453,479,74,76,74,41,41,74,41,43,32,20,32,52,231,32,198,526,82,225,52,362,118,133,380,50,340,394,65,404,434,65,447,76,453,76,479,74,458,76,74,65,65],
        [50,50,52,32,41,41,50,50,156,10,168,119,159,10,183,166,105,161,10,135,104,162,10,134,223,230,198,117,221,20,196,253,32,306,43,316,41,43,32,20,32,52,231,32,198,526,82,225],
        [52,362,234,197,252,32,305,43,165,316,41,274,43,276,330,43,543,456,448,76,478,74,576,94,487,529,82,512,85,393,65,76,98,74,94,43,41,32,52,52,32,50,10,50,10,41,41,134],
        [220,20,122,157,10,200,167,183,160,10,106,221,20,199,166,133,380,50,234,222,20,198,341,393,65,405,361,65,232,196,253,32,306,43,316,180,478,74,456,76,447,76,74,41,43,32,52,65],
        [65,32,52,50,41,32,10,159,164,478,71,448,76,105,185,10,455,71,481,74,558,97,222,20,198,317,41,252,233,32,528,82,226,52,487,82,544,98,578,94,562,97,456,196,273,30,32,32],
        [97,43,32,10,41,41,41,32,30,50,41,50,65,65,358,408,65,509,86,431,384,65,138,430,137,394,136,305,64,341,357,409,65,511,86,429,121,525,86,135,393,119,221,62,199,233,197,386],
        [65,527,86,252,32,317,329,43,64,43,32,62,32,60,64,60,60,65,65,65,60,64,60,65,60,382,137,432,65,103,119,50,222,20,198,134,223,20,231,32,526,82,512,86,527,82,487,232],
        [530,82,121,225,20,196,253,32,273,43,32,32,20,82,86,50,32,156,10,168,119,159,10,183,134,105,161,10,166,132,381,50,340,394,65,558,96,356,410,65,544,96,576,94,561,96,434,65],
        [447,76,457,477,71,453,449,76,481,489,511,86,529,104,117,50,221,20,232,197,223,20,231,32,82,32,82,10,86,86,76,76,76,65,65,50,41,10,50,41,220,20,200,136,183,159,10,166],
        [231,223,20,32,525,82,511,86,455,477,71,447,76,478,71,448,76,487,527,82,512,86,543,560,96,485,541,98,575,94,410,341,393,65,453,562,96,357,381,433,65,481,182,449,76,409,479,180],
        [340,394,65,76,65,71,76,96,71,76,65,65,76,65,96,98,559,94,576,94,224,134,122,106,160,10,221,20,199,233,196,105,20,162,10,164,121,10,20,10,20,82,32,10,30,197,120,50],
        [20,20,198,232,530,82,196,253,32,276,306,43,316,180,161,105,164,330,41,481,74,562,94,274,43,225,132,122,10,20,20,32,41,10,41,41,43,32,32,82,32,527,222,197,133,514,86,542],
        [98,576,94,105,20,161,10,121,10,20,20,20,82,86,480,74,76,41,159,165,134,477,71,447,76,106,120,10,222,20,198,184,10,122,105,157,10,317,41,252,233,32,528,82,487,82,86,43],
        [10,30,32,10,10,41,41,60,32,41,50,65,65,65,43,41,43,41,270,169,320,43,327,280,43,573,93,326,391,344,65,445,75,390,407,360,65,385,53,430,137,509,85,282,168,200,253,199],
        [305,43,269,157,31,221,32,167,321,43,325,281,105,121,133,159,31,223,32,166,198,252,119,103,60,116,225,32,361,404,388,429,60,65,60,65,53,30,30,43,32,31,60,30,30,53,43,31],
        [43,32,43,32,31,53,60,65,358,408,65,509,86,431,384,65,138,430,137,389,252,63,168,305,43,269,167,321,43,325,281,43,185,557,93,575,93,388,253,63,183,457,477,73,449,75,559,93],
        [166,306,43,268,181,429,63,346,65,75,31,43,31,73,31,63,31,43,31,43,31,63,60,65,60,382,137,357,268,53,200,253,199,305,43,321,43,325,281,43,233,541,93,575,93,356,269,53],
        [231,489,525,83,513,86,543,93,198,252,229,381,53,434,65,388,346,65,53,65,32,43,32,83,32,53,32,43,32,43,32,53,50,65,65,65,342,392,65,445,76,407,360,65,509,85,406,431],
        [384,65,138,430,137,405,268,63,200,253,199,305,43,321,43,325,281,43,233,541,93,575,93,404,269,63,231,489,525,83,513,85,543,93,198,252,229,429,63,340,394,65,63,65,32,43,32,83],
        [32,63,32,43,32,43,32,63,60,65,60,382,137,341,252,53,168,305,43,269,167,321,43,325,281,43,185,557,93,575,93,340,253,53,183,457,477,73,449,76,559,93,166,306,43,268,181,381],
        [53,434,65,394,65,76,31,43,31,73,31,53,31,43,31,43,31,53,50,65,65,432,63,358,382,137,408,65,509,86,282,168,200,253,199,305,43,269,157,31,221,32,434,63,167,321,43,325],
        [281,105,121,133,159,31,223,32,166,198,252,119,103,50,116,225,32,381,50,409,65,63,30,30,43,32,31,50,30,30,63,43,31,43,32,43,32,31,63,50,65,65,65,43,278,328,43,573],
        [94,391,344,65,445,75,390,407,360,65,509,85,380,53,406,431,384,65,138,430,137,103,119,60,222,20,134,101,252,30,122,168,305,43,269,100,253,30,183,31,166,322,43,276,330,43,545,558],
        [95,578,94,541,486,562,95,94,98,94,94,43,31,30,43,31,30,30,60,118,158,10,134,106,117,268,30,200,253,105,132,429,60,388,346,65,558,95,576,94,542,95,404,362,65,545,95,559],
        [95,94,65,65,60,30,43,32,30,30,60,30,60,65,60,382,137,433,65,277,389,345,65,447,75,405,361,65,457,489,511,85,276,381,53,455,487,541,95,575,94,557,95,577,94,388,346,65],
        [269,53,199,252,53,43,32,65,85,75,53,85,75,65,65,53,50,65,65,358,408,65,509,86,431,384,65,138,430,137,103,119,134,159,183,31,166,186,102,156,10,477,71,447,75,165,268,31],
        [200,253,199,305,43,321,43,277,229,32,223,62,329,43,234,198,524,82,574,94,455,479,71,75,558,97,542,486,527,82,512,86,577,94,559,478,450,71,458,71,74,97,98,98,94,32,62,43],
        [32,43,32,31,10,51,31,183,166,223,230,32,62,231,198,455,479,448,75,180,478,71,345,388,356,410,65,428,116,101,60,132,225,62,229,386,65,450,75,453,75,485,86,511,86,525,86,557],
        [97,542,98,577,94,559,97,543,98,94,62,60,60,65,65,65,75,71,75,556,97,574,94,479,446,76,487,527,86,512,86,543,560,449,577,97,457,477,162,71,180,447,75,71,71,75,97,458],
        [182,476,71,557,97,575,94,485,541,98,578,97,456,559,97,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,71,43,31,30,30,32,32,43,94,97,98,71,74,576,94],
        [484,542,98,306,94,329,252,226,32,196,268,162,31,101,117,164,322,43,276,181,31,229,32,477,71,561,450,97,458,71,74,94,43,31,30,30,32,32,43,94,98,559,97,94,541,98,576,94],
        [558,97,330,253,225,32,197,269,161,31,165,305,43,545,527,512,86,489,229,525,82,559,450,97,542,98,97,98,82,98,98,94,31,32,32,43,94,448,75,559,97,543,488,512,86,525,82,485],
        [527,86,576,94,542,98,306,94,329,252,226,32,196,268,162,31,101,117,164,322,43,276,181,31,229,32,561,97,94,43,31,30,30,32,32,43,94,98,98,94,32,526,82,200,224,62,455,479],
        [448,75,180,478,71,345,388,356,410,65,199,62,232,32,62,65,65,75,71,75,556,97,574,94,479,446,76,487,512,86,529,82,233,199,410,118,133,428,60,388,346,65,356,386,65,225,62,409],
        [65,197,62,485,86,513,86,82,65,65,60,60,62,32,82,543,98,559,97,94,448,75,559,97,543,486,512,86,529,82,233,576,94,542,98,306,94,329,252,197,268,162,31,101,117,164,322,43],
        [276,181,31,561,97,94,43,31,30,30,43,32,43,94,82,98,94,42,31,478,71,448,75,168,479,71,455,75,558,97,576,94,559,97,543,488,512,86,487,527,86,484,542,98,306,94,329,252],
        [199,268,101,117,221,32,322,43,276,229,32,223,62,232,196,225,32,561,97,94,32,82,43,30,30,43,32,43,94,98,98,98,94,41,60,60,118,158,10,136,183,166,161,10,105,135,104,162],
        [10,117,268,30,200,253,116,269,30,231,32,224,62,526,82,198,306,43,322,43,276,330,43,545,561,575,94,489,528,82,511,86,233,196,252,32,43,32,82,98,94,94,43,32,30,43,32,30],
        [10,60,10,31,478,71,448,75,479,71,455,75,558,97,576,94,559,97,543,488,512,86,487,527,86,484,542,98,306,94,329,252,116,269,30,43,30,43,94,98,98,98,94,50,30,60,65,60],
        [382,137,432,65,103,119,134,159,182,31,51,183,166,223,231,32,198,234,118,220,20,525,82,511,86,197,252,32,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,253,222,32,233],
        [32,488,82,529,82,544,98,556,452,476,71,97,97,94,43,94,94,43,31,32,20,62,32,231,198,455,479,75,448,75,487,527,512,86,228,526,82,409,388,346,65,482,75,356,380,100,117,50],
        [132,161,51,181,434,65,450,75,453,75,485,86,514,86,541,98,558,97,577,94,543,98,559,97,94,51,50,50,65,65,65,86,82,86,540,98,574,94,527,510,85,559,544,513,577,98,489,525],
        [226,82,228,196,511,86,82,82,82,86,98,490,230,524,82,541,98,575,94,453,557,97,578,98,488,543,98,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,229,32,82],
        [43,31,30,30,32,32,43,94,98,97,82,84,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181,31,229,32,525,82,545,514,98,490,82,84,94,43,31],
        [30,30,32,32,43,94,97,543,98,94,512,86,543,98,559,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181,31,229,32,545,98,94,43,31,30,30,32],
        [32,43,94,97,94,556,97,574,94,479,448,75,458,182,476,71,346,102,133,380,50,388,356,410,65,434,65,485,86,511,86,529,345,65,450,75,457,75,559,97,543,487,524,82,86,98,94,86],
        [65,65,50,50,75,71,74,559,97,543,488,512,86,525,82,485,527,228,409,388,346,65,356,380,100,117,50,132,161,51,181,434,65,447,75,514,86,576,94,541,98,329,252,226,32,196,82,32],
        [43,94,51,50,50,65,65,65,86,82,86,98,98,94,32,526,82,512,86,200,527,82,487,86,542,98,576,94,543,98,559,456,448,75,477,71,453,479,75,558,97,322,94,329,252,306,43,268],
        [162,31,101,117,164,276,181,31,545,98,94,43,31,30,30,43,43,94,97,97,94,42,31,478,71,168,160,51,223,231,32,198,234,118,220,20,525,82,511,86,197,252,32,305,43,269,167,321],
        [43,277,329,43,346,102,133,380,50,388,356,410,65,489,86,544,98,557,452,450,75,97,97,94,65,65,50,50,51,43,31,43,32,20,62,32,231,198,455,448,75,481,71,185,167,346,102,133],
        [380,50,388,356,410,65,434,65,485,86,511,86,529,161,51,345,65,165,51,450,75,453,75,71,86,65,65,50,50,51,31,71,558,97,576,94,559,97,543,488,512,86,525,82,485,527,228,409],
        [388,346,65,167,51,184,31,51,65,86,82,86,98,98,94,32,526,82,512,86,200,527,82,487,86,542,98,576,94,458,479,71,557,97,545,98,559,453,448,75,185,481,71,329,252,306,43,268],
        [165,101,117,322,43,276,578,94,449,162,71,345,132,381,50,65,50,75,97,43,30,30,31,43,43,94,71,97,94,97,42,41,50,222,20,102,136,159,182,31,51,183,166,231,198,225,20,121],
        [135,120,226,20,101,252,30,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,197,253,133,30,229,32,20,43,32,94,94,43,31,30,20,50,20,32,526,82,512,86,527,82,487],
        [86,542,98,576,94,543,98,559,456,448,75,477,71,453,479,75,558,97,322,94,329,252,135,30,225,20,120,50,30,43,94,97,97,94,31,478,71,168,160,51,231,198,225,20,121,135,120,226],
        [20,101,252,30,305,43,269,100,253,30,166,322,43,276,330,43,545,561,575,94,457,480,71,447,75,185,164,161,31,268,31,43,31,71,97,94,94,43,31,30,43,30,20,50,20,32,526,82],
        [512,86,527,82,487,86,542,98,576,94,458,479,71,557,97,545,98,559,453,448,75,185,481,71,329,252,135,30,225,20,120,50,30,43,94,71,97,94,97,41,60,30,118,50,30,50,65,65],
        [65,342,392,65,445,76,407,360,65,509,85,406,431,384,65,138,430,137,103,119,134,159,182,31,61,183,166,223,231,32,198,234,118,220,20,525,82,511,85,197,252,32,160,31,165,268,31,306],
        [43,322,43,276,330,43,545,561,575,94,253,222,32,233,32,488,82,529,82,544,98,556,452,476,71,97,97,94,43,94,94,43,31,32,20,52,32,231,198,455,479,76,448,76,487,527,512,85],
        [228,526,82,361,340,394,65,482,76,404,428,100,117,60,132,161,61,181,386,65,450,76,453,76,485,85,514,85,541,98,558,97,577,94,543,98,559,97,94,61,60,60,65,65,65,85,82,85],
        [540,98,574,94,527,510,86,559,544,513,577,98,489,525,226,82,228,196,511,85,82,82,82,85,98,490,230,524,82,541,98,575,94,453,557,97,578,98,488,543,98,329,252,226,32,196,268,162],
        [31,101,117,164,306,43,322,43,276,181,31,229,32,82,43,31,30,30,32,32,43,94,98,97,82,84,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306,43,276,181],
        [31,229,32,525,82,545,514,98,490,82,84,94,43,31,30,30,32,32,43,94,97,543,98,94,512,85,543,98,559,576,94,452,558,97,322,94,329,252,226,32,196,268,162,31,101,117,164,306],
        [43,276,181,31,229,32,545,98,94,43,31,30,30,32,32,43,94,97,94,556,97,574,94,479,448,76,458,182,476,71,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,393,65],
        [450,76,457,76,559,97,543,487,524,82,85,98,94,85,65,65,60,60,76,71,74,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,404,428,100,117,60,132,161,61,181,386,65,447],
        [76,514,85,576,94,541,98,329,252,226,32,196,82,32,43,94,61,60,60,65,65,65,85,82,85,98,98,94,32,526,82,512,85,200,527,82,487,85,542,98,576,94,543,98,559,456,448,76],
        [477,71,453,479,76,558,97,322,94,329,252,306,43,268,162,31,101,117,164,276,181,31,545,98,94,43,31,30,30,43,43,94,97,97,94,42,31,478,71,168,160,61,223,231,32,198,234,118],
        [220,20,525,82,511,85,197,252,32,305,43,269,167,321,43,277,329,43,394,102,133,428,60,340,404,362,65,489,85,544,98,557,452,450,76,97,97,94,65,65,60,60,61,43,31,43,32,20],
        [52,32,231,198,455,448,76,481,71,185,167,394,102,133,428,60,340,404,362,65,386,65,485,85,511,85,529,161,61,393,65,165,61,450,76,453,76,71,85,65,65,60,60,61,31,71,558,97],
        [576,94,559,97,543,488,512,85,525,82,485,527,228,361,340,394,65,167,61,184,31,61,65,85,82,85,98,98,94,32,526,82,512,85,200,527,82,487,85,542,98,576,94,458,479,71,557,97],
        [545,98,559,453,448,76,185,481,71,329,252,306,43,268,165,101,117,322,43,276,578,94,449,162,71,393,132,429,60,65,60,76,97,43,30,30,31,43,43,94,71,97,94,97,42,41,60,222],
        [20,102,136,159,182,31,61,183,166,231,198,225,20,121,135,120,226,20,101,252,30,160,31,165,268,31,306,43,322,43,276,330,43,545,561,575,94,197,253,133,30,229,32,20,43,32,94,94],
        [43,31,30,20,60,20,32,526,82,512,85,527,82,487,85,542,98,576,94,543,98,559,456,448,76,477,71,453,479,76,558,97,322,94,329,252,135,30,225,20,120,60,30,43,94,97,97,94],
        [31,478,71,168,160,61,231,198,225,20,121,135,120,226,20,101,252,30,305,43,269,100,253,30,166,322,43,276,330,43,545,561,575,94,457,480,71,447,76,185,164,161,31,268,31,43,31,71],
        [97,94,94,43,31,30,43,30,20,60,20,32,526,82,512,85,527,82,487,85,542,98,576,94,458,479,71,557,97,545,98,559,453,448,76,185,481,71,329,252,135,30,225,20,120,60,30,43],
        [94,71,97,94,97,41,50,30,118,60,30,60,65,60,382,137,432,65,103,119,134,159,183,31,166,186,102,156,10,477,71,447,76,165,268,31,200,253,199,305,43,321,43,277,229,32,223,52],
        [329,43,234,198,524,82,574,94,455,479,71,76,558,97,542,486,527,82,512,85,577,94,559,478,450,71,458,71,74,97,98,98,94,32,52,43,32,43,32,31,10,61,31,183,166,223,230,32],
        [52,231,198,455,479,448,76,180,478,71,393,340,404,362,65,380,116,101,50,132,225,52,229,434,65,450,76,453,76,485,85,511,85,525,85,557,97,542,98,577,94,559,97,543,98,94,52,50],
        [50,65,65,65,76,71,76,556,97,574,94,479,446,75,487,527,85,512,85,543,560,449,577,97,457,477,162,71,180,447,76,71,71,76,97,458,182,476,71,557,97,575,94,485,541,98,578,97],
        [456,559,97,329,252,226,32,196,268,162,31,101,117,164,306,43,322,43,276,181,31,71,43,31,30,30,32,32,43,94,97,98,71,74,576,94,484,542,98,306,94,329,252,226,32,196,268,162],
        [31,101,117,164,322,43,276,181,31,229,32,477,71,561,450,97,458,71,74,94,43,31,30,30,32,32,43,94,98,559,97,94,541,98,576,94,558,97,330,253,225,32,197,269,161,31,165,305],
        [43,545,527,512,85,489,229,525,82,559,450,97,542,98,97,98,82,98,98,94,31,32,32,43,94,448,76,559,97,543,488,512,85,525,82,485,527,85,576,94,542,98,306,94,329,252,226,32],
        [196,268,162,31,101,117,164,322,43,276,181,31,229,32,561,97,94,43,31,30,30,32,32,43,94,98,98,94,32,526,82,200,224,52,455,479,448,76,180,478,71,393,340,404,362,65,199,52],
        [232,32,52,65,65,76,71,76,556,97,574,94,479,446,75,487,512,85,529,82,233,199,362,118,133,380,50,340,394,65,404,434,65,225,52,361,65,197,52,485,85,513,85,82,65,65,50,50],
        [52,32,82,543,98,559,97,94,448,76,559,97,543,486,512,85,529,82,233,576,94,542,98,306,94,329,252,197,268,162,31,101,117,164,322,43,276,181,31,561,97,94,43,31,30,30,43,32],
        [43,94,82,98,94,42,31,478,71,448,76,168,479,71,455,76,558,97,576,94,559,97,543,488,512,85,487,527,85,484,542,98,306,94,329,252,199,268,101,117,221,32,322,43,276,229,32,223],
        [52,232,196,225,32,561,97,94,32,82,43,30,30,43,32,43,94,98,98,98,94,41,50,50,118,158,10,136,183,166,161,10,105,135,104,162,10,117,268,30,200,253,116,269,30,231,32,224],
        [52,526,82,198,306,43,322,43,276,330,43,545,561,575,94,489,528,82,511,85,233,196,252,32,43,32,82,98,94,94,43,32,30,43,32,30,10,50,10,31,478,71,448,76,479,71,455,76],
        [558,97,576,94,559,97,543,488,512,85,487,527,85,484,542,98,306,94,329,252,116,269,30,43,30,43,94,98,98,98,94,60,30,50,65,65,358,408,65,509,86,428,63,432,385,65,430,137],
        [277,341,393,65,447,76,357,409,65,457,489,511,86,276,429,63,455,487,541,96,575,94,557,96,577,94,340,394,65,269,63,199,252,63,43,32,65,86,76,63,86,76,65,65,63,60,65,382],
        [137,103,119,50,222,20,134,101,252,30,122,168,305,43,269,100,253,30,183,31,166,322,43,276,330,43,545,558,96,578,94,541,486,562,96,94,98,94,94,43,31,30,43,31,30,30,50,118],
        [158,10,134,106,117,268,30,200,253,105,132,381,50,340,394,65,558,96,576,94,542,96,356,410,65,545,96,559,96,94,65,65,50,30,43,32,30,30,50,30,50,65,65,65,43,31,43,32],
        [43]]) p far inside
    revert hh
    decide +kernel


private theorem select_centers {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (a : α → γ) (b : β → γ) (shift : γ ↪ γ)
    (h : ∀ o, Fintype.card {i // a i = o} ≤ Fintype.card {i // b i = shift o}) :
    ∃ f : α ↪ β, ∀ i, b (f i) = shift (a i) := by
  classical
  let em (o : γ) : {i // a i = o} ↪ {i // b i = shift o} :=
    (Function.Embedding.nonempty_of_card_le (h o)).some
  let mid : (Σ o, {i // a i = o}) ↪ (Σ o, {i // b i = o}) :=
    Function.Embedding.sigmaMap shift em
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.toEmbedding.trans (mid.trans (Equiv.sigmaFiberEquiv b).toEmbedding), ?_⟩
  intro i
  exact (em (a i) ⟨i,rfl⟩).property

private theorem at_most_two {box : Fin 10 → Fin 3 → Fin 16}
    (far : ∀ i j, i ≠ j → 154 ≤ ∑ t, (Nat.dist (box i t).val (box j t).val + 1)^2) :
    let oct (i : Fin 10) : Fin 8 :=
      ⟨(box i 0).val/8 + 2*((box i 1).val/8) + 4*((box i 2).val/8), by
        have := (box i 0).isLt; have := (box i 1).isLt; have := (box i 2).isLt; omega⟩
    ∀ o, Fintype.card {i // oct i = o} ≤ 2 := by
  intro oct o
  let half (i : {j // oct j = o}) : Fin 2 :=
    ⟨(box i 0).val%8/4, by omega⟩
  have inj : Function.Injective half := by
    intro i j hh
    by_contra hne
    have hi := i.property
    have hj := j.property
    have ho := congrArg Fin.val (hi.trans hj.symm)
    have hx := congrArg Fin.val hh
    have closeX : ∀ a d : Fin 16, a.val/8 = d.val/8 → a.val%8/4 = d.val%8/4 →
        (Nat.dist a.val d.val+1)^2 ≤ 16 := by decide
    have closeYZ : ∀ a d : Fin 16, a.val/8 = d.val/8 → (Nat.dist a.val d.val+1)^2 ≤ 64 := by decide
    dsimp [oct] at ho
    dsimp [half] at hx
    have bounds (b : Fin 10) (t : Fin 3) := (box b t).isLt
    have e0 : (box i 0).val/8 = (box j 0).val/8 := by
      have := bounds i 0; have := bounds j 0; omega
    have e1 : (box i 1).val/8 = (box j 1).val/8 := by
      have := bounds i 1; have := bounds j 1; omega
    have e2 : (box i 2).val/8 = (box j 2).val/8 := by omega
    have hg := far i j (fun e => hne (Subtype.ext e))
    rw [Fin.sum_univ_three] at hg
    have c0 := closeX _ _ e0 hx
    have c1 := closeYZ _ _ e1
    have c2 := closeYZ _ _ e2
    omega
  simpa using Fintype.card_le_of_injective half inj

private theorem count_sum {α : Type*} [Fintype α] (oct : α → Fin 8) :
    ∑ o, Fintype.card {i // oct i = o} = Fintype.card α := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv oct)



set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private theorem sixteenth_grid_of_patterns
    (deny : ∀ pat ∈ ([[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        154 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 8 * (pat[q/3]! / 2^(q%3) % 2) ≤ p q ∧
        p q ≤ 8 * (pat[q/3]! / 2^(q%3) % 2) + 7) → False)
    (b : Fin 10 → Fin 3 → Fin 16) :
    ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 154 := by
  by_contra! far
  let oct (a : Fin 3 → Fin 16) : Fin 8 :=
    ⟨(a 0).val/8 + 2*((a 1).val/8) + 4*((a 2).val/8), by
      have := (a 0).isLt; have := (a 1).isLt; have := (a 2).isLt; omega⟩
  let cnt (o : Fin 8) : Fin 3 :=
    ⟨Fintype.card {i // oct (b i) = o}, Nat.lt_succ_of_le (at_most_two far o)⟩
  have total : ∑ o, (cnt o).val = 10 := by
    simpa [cnt] using count_sum (fun i => oct (b i))
  let num := (cnt 0).val+3*((cnt 1).val+3*((cnt 2).val+3*((cnt 3).val+
    3*((cnt 4).val+3*((cnt 5).val+3*((cnt 6).val+3*(cnt 7).val))))))
  have bounds := fun i => (cnt i).isLt
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ : (cnt 0).val<3 ∧ (cnt 1).val<3 ∧ (cnt 2).val<3 ∧ (cnt 3).val<3 ∧
      (cnt 4).val<3 ∧ (cnt 5).val<3 ∧ (cnt 6).val<3 ∧ (cnt 7).val<3 :=
    ⟨bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _⟩
  let idx : Fin 6561 := ⟨num, by dsimp [num]; omega⟩
  have digit (o : Fin 8) : idx.val/3^o.val%3 = (cnt o).val := by
    fin_cases o
    · change num / 1 % 3 = (cnt 0).val
      dsimp only [num]; omega
    · change num / 3 % 3 = (cnt 1).val
      dsimp only [num]; omega
    · change num / 9 % 3 = (cnt 2).val
      dsimp only [num]; omega
    · change num / 27 % 3 = (cnt 3).val
      dsimp only [num]; omega
    · change num / 81 % 3 = (cnt 4).val
      dsimp only [num]; omega
    · change num / 243 % 3 = (cnt 5).val
      dsimp only [num]; omega
    · change num / 729 % 3 = (cnt 6).val
      dsimp only [num]; omega
    · change num / 2187 % 3 = (cnt 7).val
      dsimp only [num]; omega
  let src (r : Fin 48) (o : Fin 8) : Fin 8 :=
    ⟨([16434824,14570689,11788826,9924691,6852524,4988389,2206526,342391,16362248,14498113,7070252,5206117,11571098,9706963,2279102,414967,16205392,12477122,13882393,10154123,6623092,2894822,4300093,571823,16096528,12368258,6804532,3076262,13700953,9972683,4408957,680687,15673952,8217412,13350953,5894413,10882802,3426262,8559803,1103263,15637664,8181124,10991666,3535126,13242089,5785549,8596091,1139551] : List ℕ)[r.val]! / 8^o.val % 8, Nat.mod_lt _ (by decide)⟩
  let pats : List (List ℕ) := [[6,6,7,7],[3,3,5,5,6,6,7],[1,2,3,3,4,5,5,6,6],[1,1,2,2,4,4,7,7],[0,1,2,3,4,5,5,6,6,7],[0,1,2,3,3,4,4,5,6,7]]
  let tag (u : Fin 46) := ([0,2,4,6,16,18,20,22,32,34,36,38,48,49,50,51,52,53,54,55,96,97,98,99,100,101,102,103,144,145,192,193,196,197,200,201,204,205,216,217,220,221,240,241,242,243] : List ℕ)[u.val]!
  let rot (u : Fin 46) : Fin 48 := ⟨tag u % 48, Nat.mod_lt _ (by decide)⟩
  let req (u : Fin 46) := ([5832,4185,2091,4560,4252,3388] : List ℕ)[tag u/48]!
  let pat (u : Fin 46) := pats[tag u/48]!
  have shape : ∀ u, pat u ∈ pats := by decide +kernel
  have demand : ∀ (u : Fin 46) (o : Fin 8),
      Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} = req u/3^o.val%3 := by
    decide +kernel
  have cover : ∀ x : Fin 6561, (∑ o : Fin 8, x.val/3^o.val%3) = 10 →
      ∃ u : Fin 46, ∀ o : Fin 8, req u/3^o.val%3 ≤ x.val/3^(src (rot u) o).val%3 := by
    decide +kernel
  obtain ⟨u,hu⟩ := cover idx (by simpa only [digit] using total)
  let r := rot u
  let desired (i : Fin (pat u).length) : Fin 8 := ⟨(pat u)[i.val]! % 8, Nat.mod_lt _ (by decide)⟩
  have inj : ∀ v : Fin 48, Function.Injective (src v) := by
    change ∀ v a d, src v a = src v d → a = d
    decide +kernel
  have need (o : Fin 8) : Fintype.card {i // desired i = o} ≤ Fintype.card {j // oct (b j) = src r o} := by
    have eqcard : Fintype.card {i // desired i = o} =
        Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)
    rw [eqcard,demand]
    exact (hu o).trans_eq (digit (src r o))
  obtain ⟨sel,hsel⟩ := select_centers desired (fun i => oct (b i)) ⟨src r,inj r⟩ need
  let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  let ax (v : Fin 48) := perm ⟨v.val/8, (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2 v.isLt⟩
  let bit (v : Fin 48) (t : Fin 3) := decide (v.val/2^t.val%2 = 1)
  let flip (rev : Bool) (a : Fin 16) : Fin 16 := if rev then ⟨15-a.val, lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 15 < 16)⟩ else a
  have flipdist : ∀ f a d, Nat.dist (flip f a).val (flip f d).val = Nat.dist a.val d.val := by decide
  have octbit (x : Fin 3 → Fin 16) (t : Fin 3) :
      (oct x).val/2^t.val%2 = (x t).val/8 := by
    have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
    fin_cases t
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 1 % 2 = (x 0).val/8
      omega
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 2 % 2 = (x 1).val/8
      omega
    · change ((x 0).val/8 + 2*((x 1).val/8) + 4*((x 2).val/8)) / 4 % 2 = (x 2).val/8
      omega
  have srcbit : ∀ v o t, (src v o).val/2^(ax v t).val%2 =
      if bit v t then 1-(o.val/2^t.val%2) else o.val/2^t.val%2 := by decide +kernel
  have fliprange : ∀ (f : Bool) (a : Fin 16) (n : Fin 2),
      a.val/8 = (if f then 1-n.val else n.val) →
      8*n.val ≤ (flip f a).val ∧ (flip f a).val ≤ 8*n.val+7 := by decide
  let cell (i : Fin (pat u).length) (t : Fin 3) := flip (bit r t) (b (sel i) (ax r t))
  have raw : ∀ (v : Fin 46) (i : Fin (pat v).length), (pat v)[i.val]! < 8 := by decide +kernel
  have cellrange (i : Fin (pat u).length) (t : Fin 3) :
      8*((pat u)[i.val]! / 2^t.val%2) ≤ (cell i t).val ∧
      (cell i t).val ≤ 8*((pat u)[i.val]! / 2^t.val%2)+7 := by
    have ho := congrArg Fin.val (hsel i)
    change (oct (b (sel i))).val = (src r (desired i)).val at ho
    have hh := srcbit r (desired i) t
    rw [← ho,octbit] at hh
    have hd : (desired i).val = (pat u)[i.val]! := Nat.mod_eq_of_lt (raw u i)
    rw [hd] at hh
    exact fliprange _ _ ⟨(pat u)[i.val]! / 2^t.val % 2,Nat.mod_lt _ (by decide)⟩ hh
  have reorder (v : Fin 6) (f : Fin 3 → ℕ) : ∑ t, f (perm v t) = ∑ t, f t := by
    fin_cases v <;> simp [perm,Fin.sum_univ_three] <;> omega
  have cellfar (i j : Fin (pat u).length) (hij : i ≠ j) :
      154 ≤ ∑ t, (Nat.dist (cell i t).val (cell j t).val + 1)^2 := by
    simp only [cell,flipdist]
    exact (far _ _ (sel.injective.ne hij)).trans_eq (reorder _ (fun t =>
      (Nat.dist (b (sel i) t).val (b (sel j) t).val + 1)^2)).symm
  let p (q : ℕ) := if h : q/3 < (pat u).length then (cell ⟨q/3,h⟩ ⟨q%3,Nat.mod_lt _ (by decide)⟩).val else 0
  have atcell (i : Fin (pat u).length) (t : Fin 3) : p (3*i.val+t.val) = (cell i t).val := by
    have d : (3*i.val+t.val)/3 = i.val := by omega
    have m : (3*i.val+t.val)%3 = t.val := by omega
    simp [p,d,m]
  apply deny (pat u) (shape u) p
  · intro i j hij hj
    let a : Fin (pat u).length := ⟨i, by omega⟩
    let d : Fin (pat u).length := ⟨j,hj⟩
    have hf := cellfar a d (Fin.ne_of_val_ne (Nat.ne_of_lt hij))
    rw [Fin.sum_univ_three] at hf
    have eq0 (k : Fin (pat u).length) : p (3*k.val) = (cell k 0).val := by simpa using atcell k 0
    simpa only [← eq0,← atcell,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by decide,a,d] using hf
  · intro q hq
    let i : Fin (pat u).length := ⟨q/3,by omega⟩
    let t : Fin 3 := ⟨q%3,Nat.mod_lt _ (by decide)⟩
    simpa [p,i,t,show q / 3 < (pat u).length by omega] using cellrange i t

/-- The sixteen-by-sixteen-by-sixteen grid excludes ten centers at volume twelve. -/
theorem no_ten_at_twelve : ¬ Packable ((12 : ℝ) ^ (1/3 : ℝ)) 10 := by
  intro h
  have he : (12 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 128943/100000 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 16) (W := 128943/100000) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := sixteenth_grid_of_patterns interval_patterns b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 153 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 153)
  have limit : (128943/100000 : ℝ)^2 * 153 < 256 := by norm_num
  have lower : 256 ≤ (128943/100000 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (16 : ℝ)^2 = 256 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- Nine centers attain the maximum at volume twelve. -/
theorem exact_at_twelve : a 12 = data.getD 11 0 := by
  apply value_of_attained_bound (table_packable 12 (by decide) (by decide))
  intro k hk
  change k ≤ 9
  by_contra! hlarge
  exact no_ten_at_twelve (packable_mono (by decide : 12 ≤ 12) (by omega) hk)

/- The 24-grid at volume thirteen forces pair score at least 316.
For any three cells in one octant, the total of their three pair scores
in a single coordinate is at most 289. Thus some pair is too close.
For a doubled octant, order its two centers by the first coordinate.
That coordinate gap is at least five. Bounding the smaller coordinate
by six and the larger from below by five in the local octant coordinates
reduces the size of the interval certificates. -/

private theorem at_most_two_twentyfour {box : Fin 11 → Fin 3 → Fin 24}
    (far : ∀ i j, i ≠ j → 316 ≤ ∑ t, (Nat.dist (box i t).val (box j t).val + 1)^2) :
    let oct (i : Fin 11) : Fin 8 :=
      ⟨(box i 0).val/12 + 2*((box i 1).val/12) + 4*((box i 2).val/12), by
        have := (box i 0).isLt; have := (box i 1).isLt; have := (box i 2).isLt; omega⟩
    ∀ o, Fintype.card {i // oct i = o} ≤ 2 := by
  intro oct o
  by_contra! h
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ {i // oct i = o}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have sep (a b : Fin 3) (hab : a ≠ b) :=
    far (e a).val (e b).val (fun hh => hab (e.injective (Subtype.ext hh)))
  have octdigit (i : Fin 11) (t : Fin 3) : (oct i).val / 2^t.val % 2 = (box i t).val/12 := by
    have := (box i 0).isLt; have := (box i 1).isLt; have := (box i 2).isLt
    fin_cases t
    · change ((box i 0).val/12+2*((box i 1).val/12)+4*((box i 2).val/12)) / 1 % 2 = (box i 0).val/12; omega
    · change ((box i 0).val/12+2*((box i 1).val/12)+4*((box i 2).val/12)) / 2 % 2 = (box i 1).val/12; omega
    · change ((box i 0).val/12+2*((box i 1).val/12)+4*((box i 2).val/12)) / 4 % 2 = (box i 2).val/12; omega
  have half (i j : Fin 3) (t : Fin 3) : (box (e i) t).val/12 = (box (e j) t).val/12 := by
    rw [← octdigit,← octdigit,(e i).property,(e j).property]
  have bound : ∀ a b c : Fin 24, a.val/12 = b.val/12 → b.val/12 = c.val/12 →
      (Nat.dist a.val b.val + 1)^2 + (Nat.dist b.val c.val + 1)^2 + (Nat.dist a.val c.val + 1)^2 ≤ 289 := by
    decide +kernel
  have axis (t : Fin 3) := bound _ _ _ (half 0 1 t) (half 1 2 t)
  have h01 := sep 0 1 (by decide)
  have h12 := sep 1 2 (by decide)
  have h02 := sep 0 2 (by decide)
  rw [Fin.sum_univ_three] at h01 h12 h02
  have a0 := axis 0; have a1 := axis 1; have a2 := axis 2
  omega

-- Relabel the two members of each pair so that the member of smaller
-- index has the smaller first coordinate. Fixed points keep their labels.
private theorem order_pairs {n : ℕ} (m : Fin n → Fin n) (hm : Function.Involutive m)
    (x : Fin n → ℕ) : ∃ e : Fin n → Fin n, Function.Injective e ∧
    (∀ i, e i = i ∨ e i = m i) ∧ (∀ i, i < m i → x (e i) ≤ x (e (m i))) := by
  let unsorted (i : Fin n) := (i < m i ∧ x (m i) < x i) ∨ (m i < i ∧ x i < x (m i))
  have symm (i : Fin n) : unsorted (m i) ↔ unsorted i := by simp only [unsorted,hm i,or_comm]
  let e (i : Fin n) := if unsorted i then m i else i
  have inv : Function.Involutive e := by
    intro i
    by_cases h : unsorted i
    · simp [e,h,(symm i).2 h,hm i]
    · simp [e,h]
  refine ⟨e,inv.injective,?_,?_⟩
  · intro i
    by_cases h : unsorted i <;> simp [e,h]
  · intro i h
    by_cases h' : x (m i) < x i
    · have s : unsorted i := Or.inl ⟨h,h'⟩
      simpa [e,s,(symm i).2 s,hm i] using h'.le
    · have s : ¬ unsorted i := by simp [unsorted,h',not_lt_of_ge h.le]
      simpa [e,s,show ¬ unsorted (m i) from fun a => s ((symm i).1 a)] using Nat.le_of_not_gt h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private theorem interval_patterns_thirteen : ∀ pat ∈ ([[5,5,6,6,7,7],[3,3,4,4,5,6,7,7],[3,3,4,4,5,6,6,7],[2,3,3,4,5,5,6,6,7],[2,2,3,3,4,4,5,5,7],[1,1,2,2,4,4,6,7,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        316 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ 0 < q/3 ∧ pat[q/3-1]! = pat[q/3]! then 5 else 0) ≤ p q ∧
      p q ≤ 12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ q/3+1 < pat.length ∧ pat[q/3+1]! = pat[q/3]! then 6 else 11)) → False := by
  intro pat hp p far inside
  let init (q : ℕ) := (12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ 0 < q/3 ∧ pat[q/3-1]! = pat[q/3]! then 5 else 0), 12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ q/3+1 < pat.length ∧ pat[q/3+1]! = pat[q/3]! then 6 else 11))
  have replay (w : List ℕ) := interval_certificate pat.length 316 32 init w p far inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have hh := replay (List.flatten [
        [233,230,136,10,531,40,277,274,180,10,437,434,340,32,398,342,32,112,30,138,10,468,374,32,182,10,396,295,114,30,627,50,497,568,43,42,54,32,30,30,30,294,396,32,538,43,501,43],
        [624,657,51,50,54,32,396,338,295,440,32,498,43,626,659,51,50,54,32,32,43,114,216,10,140,10,436,30,535,40,630,395,337,441,32,500,43,624,50,54,32,43,54,10,280,114,216,10],
        [140,10,436,30,535,40,630,395,337,441,32,500,43,624,50,54,32,43,54,10,182,437,434,340,32,398,342,32,112,30,138,10,470,30,372,180,396,295,114,30,627,50,497,562,42,43,54,32],
        [30,10,32,30,294,396,32,538,43,501,43,624,665,50,51,54,32,396,338,295,440,32,498,43,626,663,50,51,54,32,32,43,10,114,216,10,625,51,277,184,10,274,232,139,10,534,40,630],
        [660,567,54,501,40,54,50,54,112,218,10,272,186,10,627,51,137,132,437,434,470,340,32,467,372,32,397,343,32,375,32,296,631,661,51,561,537,43,500,43,54,54,534,567,43,662,499,43],
        [529,40,54,54,54,32,31,534,43,293,397,32,30,32,30,294,396,32,538,43,501,43,54,32,440,294,396,32,528,569,41,40,43,32,342,469,466,372,32,631,661,51,561,529,41,43,54,534],
        [661,395,337,377,32,294,600,53,441,32,465,632,51,658,564,54,529,40,499,568,43,42,54,498,567,43,42,54,32,20,32,53,664,498,567,43,292,373,398,32,43,42,42,54,566,531,41,43],
        [54,54,533,294,396,32,570,43,501,43,656,628,51,53,54,32,43,472,533,294,396,32,560,41,43,32,43,374,631,661,51,561,532,41,497,43,54,54,534,661,658,564,54,395,337,369,294,499],
        [43,529,40,54,32,32,32,43,498,563,292,373,42,398,32,43,42,43,54,395,337,369,294,600,53,441,32,473,32,664,498,563,42,43,54,566,531,41,497,42,54,54,32,32,32,53,54,32],
        [32,10,532,40,497,434,30,43,54,10,10,10,178,280,10,232,139,10,534,40,630,662,50,563,501,40,54,54,54,112,218,10,176,282,10,627,51,137,132,437,434,468,30,340,32,472,533,43],
        [497,43,54,374,397,343,32,371,296,631,661,569,54,537,43,500,43,54,51,534,563,660,54,499,43,529,40,54,43,54,32,32,31,32,294,396,32,538,43,501,43,54,32,440,294,396,32,528],
        [561,40,41,43,32,342,469,466,372,32,631,661,569,54,532,41,497,43,54,51,534,661,395,337,377,32,294,600,53,441,32,465,658,564,54,531,41,497,42,54,498,567,43,42,54,32,32,32],
        [53,664,498,567,43,292,373,398,32,43,42,42,54,566,395,337,377,32,294,499,43,529,40,54,32,32,43,54,54,533,294,396,32,570,43,41,32,43,472,533,294,396,32,560,501,43,666,54],
        [628,51,53,43,32,43,374,631,661,569,54,529,41,43,51,534,661,658,564,54,531,41,43,498,563,292,373,42,398,32,43,42,43,54,395,337,369,294,600,53,441,32,473,32,632,51,664,498],
        [563,42,43,54,566,529,40,499,562,42,43,54,54,20,32,32,53,54,32,32,10,532,40,497,434,30,43,54,10,10,10,10,628,51,236,114,216,10,277,184,10,274,235,113,217,10,273,185],
        [10,234,112,218,10,272,186,10,137,133,437,434,470,340,32,398,374,32,342,32,468,397,296,343,32,467,375,32,632,661,51,562,537,43,496,43,54,54,534,567,43,662,499,43,529,40,54,54],
        [54,32,32,31,32,31,30,294,396,32,538,43,501,43,54,32,440,294,396,32,528,570,41,40,43,32,342,469,466,372,32,632,661,51,562,529,41,43,54,534,560,41,661,395,337,377,32,294],
        [600,53,564,54,529,40,499,568,43,42,54,20,32,53,500,564,43,602,54,528,40,54,54,54,533,564,41,294,396,32,664,53,501,43,54,32,43,472,533,564,41,294,396,32,43,32,43,374],
        [632,661,51,562,533,41,496,43,54,54,534,560,41,661,564,54,395,337,369,294,499,43,529,40,54,32,32,32,43,395,337,369,294,600,53,500,566,532,41,43,43,54,32,32,32,53,54,32],
        [32,10,142,10,537,40,440,30,466,569,43,40,30,10,10,134,629,51,437,434,340,32,472,398,342,32,297,468,374,32,396,295,344,32,466,376,32,632,663,51,562,537,43,496,43,54,54,534],
        [567,43,662,499,43,532,41,54,54,54,32,32,31,369,533,43,496,43,54,32,32,31,30,294,396,32,538,43,501,43,54,32,440,294,396,32,528,570,41,40,43,32,342,469,466,372,32,632],
        [663,51,562,529,41,43,54,534,564,41,529,40,659,394,336,378,32,293,601,53,51,32,32,53,54,54,533,566,41,662,294,396,32,53,32,54,43,472,533,566,41,662,294,396,32,43,32,54],
        [43,374,632,663,51,562,534,41,496,43,54,54,534,564,41,395,337,369,294,499,43,657,532,41,43,54,32,32,32,43,54,32,32,10,10,10,135,658,51,630,51,534,566,41,662,498,439,43],
        [467,342,373,292,398,32,43,32,42,32,43,54,54,54,10,10,178,280,10,235,113,217,10,177,281,10,234,112,218,10,176,282,10,137,133,437,434,468,30,340,32,398,372,342,32,470,32,397],
        [296,343,32,371,471,32,632,661,568,54,537,43,496,43,54,51,534,563,660,54,499,43,529,40,54,43,54,32,32,31,32,31,294,396,32,538,43,501,43,54,32,440,294,396,32,528,560,40],
        [41,43,32,342,469,466,372,32,632,661,568,54,533,41,496,43,54,51,534,570,661,395,337,377,32,294,600,53,500,564,43,532,41,43,54,32,32,53,566,395,337,377,32,294,499,43,529,40],
        [54,32,32,43,54,41,54,533,566,294,396,32,43,32,41,43,472,533,566,294,396,32,658,501,43,54,53,32,41,43,374,632,661,568,54,529,41,43,51,534,570,661,500,566,602,54,528,40],
        [54,43,54,395,337,369,294,600,53,566,529,40,499,562,42,43,54,54,20,32,32,53,41,54,32,32,10,142,10,537,40,440,30,472,30,561,40,43,10,10,134,629,51,437,434,340,32,466],
        [30,398,342,32,297,471,533,43,496,43,54,372,396,295,344,32,370,472,32,632,659,568,54,537,43,496,43,54,51,534,563,660,54,499,43,532,41,54,43,54,32,32,31,32,32,31,294,396],
        [32,538,43,501,43,54,32,440,294,396,32,528,560,40,41,43,32,342,469,466,372,32,632,659,568,54,534,41,496,43,54,51,534,566,395,337,377,32,294,499,43,665,54,532,41,43,32,32],
        [43,41,54,533,564,660,54,294,396,32,43,32,41,43,472,533,564,660,54,294,396,32,53,32,41,43,374,632,659,568,54,529,41,43,51,534,566,529,40,663,54,394,336,368,293,601,53,51],
        [32,32,32,53,41,54,32,32,10,10,10,135,664,630,51,534,564,660,54,498,439,43,471,43,342,373,42,292,398,32,43,32,32,54,41,54,51,10,10,10,138,631,51,534,499,438,43,342],
        [215,41,529,41,395,337,294,441,32,599,54,532,497,217,41,393,292,530,135,237,115,336,442,32,134,496,43,41,40,32,10,41,40,43,32,43,41,43,32,32,43,32,41,54,10]])
    revert hh
    decide +kernel
  · have hh := replay (List.flatten [
        [245,242,148,10,265,262,168,10,755,60,425,422,328,32,469,466,372,32,821,850,71,728,76,690,792,76,758,60,854,524,818,504,521,499,43,563,43,517,567,74,396,332,32,376,32,295,625,52],
        [586,631,52,659,582,173,115,215,10,151,10,171,113,658,50,762,65,294,52,395,32,503,43,570,43,634,52,65,10,60,10,60,65,65,65,32,43,74,74,74,76,74,76,76,851,70,721,689],
        [292,330,398,32,378,32,757,63,62,62,62,76,76,294,396,32,501,43,332,32,518,43,625,52,817,74,848,70,692,790,76,720,63,589,628,52,756,60,852,115,172,216,10,152,10,822,728,76],
        [522,568,43,505,43,760,60,585,631,52,664,850,71,688,656,374,52,580,794,76,821,74,76,50,65,76,65,65,74,70,70,70,76,65,76,32,472,294,396,32,501,43,332,32,518,43,625,52],
        [817,74,720,63,692,589,628,52,790,76,756,60,852,115,172,216,10,152,10,822,523,505,43,564,74,570,43,522,43,74,74,70,70,70,76,65,76,32,374,821,850,71,728,76,690,792,76,758],
        [60,854,524,818,504,521,499,43,567,561,516,396,332,32,370,295,501,393,292,420,43,32,32,43,74,32,32,43,74,74,43,74,74,76,74,76,76,851,70,721,689,757,62,63,76,76,32,294],
        [396,32,501,43,469,376,32,466,562,43,424,331,32,624,52,821,522,567,43,504,43,850,71,728,76,690,587,629,52,583,661,792,76,518,758,60,854,818,74,76,76,74,52,65,65,76,74,851],
        [70,721,520,567,43,760,63,689,62,64,64,76,565,43,292,398,32,505,43,568,43,722,63,464,378,32,757,60,149,30,174,116,214,10,150,10,329,324,821,522,850,71,728,76,690,792,76,518],
        [171,113,217,10,153,10,761,60,854,818,74,76,76,10,60,74,76,74,850,70,76,32,333,32,626,52,589,663,629,52,821,522,850,71,728,76,690,583,657,633,52,792,76,518,171,113,50,10],
        [60,74,52,65,76,74,850,70,76,52,65,10,60,32,32,32,370,472,32,568,722,63,757,60,174,116,214,10,150,10,723,63,173,115,215,10,151,10,758,60,854,526,566,817,74,691,791,76],
        [851,820,71,70,76,76,43,74,76,10,60,10,60,43,32,32,428,294,396,32,501,43,721,63,756,60,469,376,32,466,562,43,427,564,43,293,397,32,503,43,566,43,465,149,30,377,32,722],
        [63,174,116,214,10,150,10,757,60,426,292,398,32,505,43,568,43,151,30,464,378,32,723,63,173,115,215,10,152,30,758,60,854,818,73,690,792,76,850,819,71,70,76,76,76,10,60,32],
        [32,326,151,30,723,63,173,115,215,10,152,30,758,60,854,818,73,690,792,76,850,819,71,70,76,76,76,10,60,32,10,60,32,32,327,723,63,173,115,215,10,151,10,758,60,854,817,73],
        [691,726,63,822,792,73,523,850,71,818,516,569,74,730,76,762,76,853,73,74,74,76,74,76,76,76,10,60,32,32,370,725,63,472,32,568,173,115,215,10,151,10,759,60,854,727,63,822],
        [521,849,71,691,791,76,818,74,850,71,76,76,74,76,76,10,60,43,32,32,330,625,53,469,466,372,32,821,850,71,728,76,690,586,792,76,758,60,854,524,818,396,326,376,32,629,53,660],
        [580,634,53,295,395,53,658,53,65,32,53,65,32,73,76,74,76,65,76,851,70,721,394,324,378,32,631,53,661,53,293,692,63,76,32,32,63,76,294,396,32,727,63,501,43,822,326,629],
        [53,587,523,758,60,854,793,73,819,73,689,658,582,849,70,76,65,65,76,76,74,65,32,76,32,723,63,758,60,854,173,115,215,10,151,10,725,63,172,114,216,10,152,10,759,60,590,472],
        [294,396,32,501,43,326,629,53,691,63,817,518,567,74,794,73,848,71,73,74,76,32,32,374,398,328,372,627,53,588,297,688,63,820,850,71,793,76,523,690,730,63,662,394,293,324,368,631],
        [53,582,659,817,501,520,430,32,63,74,74,76,65,65,32,32,32,63,65,76,74,76,32,65,32,32,63,32,65,10,60,10,60,76,32,114,216,10,152,10,849,71,264,171,10,758,60,854],
        [820,727,76,693,60,76,70,76,112,218,10,240,154,10,851,71,169,164,425,422,328,32,469,466,372,32,821,855,71,758,818,724,76,753,60,691,587,626,52,584,791,76,727,76,755,60,582,857],
        [71,525,689,628,656,329,292,52,32,52,52,65,76,74,65,65,65,76,690,792,76,754,722,61,60,76,76,76,824,754,727,61,60,76,726,755,61,689,793,76,721,292,330,398,32,378,32,757],
        [63,62,62,62,76,76,76,294,396,32,501,43,332,32,562,41,518,43,819,74,565,41,625,52,525,503,43,566,41,820,74,468,375,32,824,754,727,61,60,76,726,755,61,689,793,76,721,62],
        [76,76,76,521,43,823,74,726,755,61,689,793,76,721,63,76,76,76,74,32,472,294,396,32,501,43,332,32,562,41,522,43,823,74,567,41,726,758,755,61,689,583,632,52,724,64,65,65],
        [64,64,76,32,374,821,855,71,758,818,724,76,753,60,691,587,626,52,584,791,76,727,76,755,60,582,857,71,525,689,628,666,52,329,292,52,32,52,65,76,74,65,65,65,76,690,792,76],
        [754,722,61,60,76,76,76,824,754,727,61,60,76,726,755,61,689,793,76,721,757,62,63,76,76,76,32,294,396,32,501,43,562,41,526,502,43,563,41,817,74,525,503,43,469,376,32,466],
        [565,43,424,331,32,624,52,822,755,726,61,692,60,61,76,726,755,61,689,793,76,721,62,76,76,76,292,398,32,569,43,722,63,755,727,63,693,60,61,76,32,32,370,565,517,474,43,506],
        [43,397,334,32,627,52,292,423,43,32,32,43,41,43,32,74,74,32,428,294,396,32,501,43,562,41,721,63,526,816,74,692,723,63,754,60,818,517,729,76,856,71,756,565,793,76,691,60],
        [76,74,76,74,76,76,74,32,330,625,53,469,466,372,32,397,327,375,32,628,53,296,821,855,71,758,724,63,587,753,60,691,728,63,583,756,60,794,76,816,523,632,663,53,688,65,76,65],
        [74,76,65,76,65,76,824,754,727,61,60,76,726,755,61,689,762,63,725,63,76,76,76,32,32,31,294,396,32,727,63,501,43,822,326,629,53,587,523,562,41,754,60,690,761,63,660,793],
        [76,856,71,76,65,76,74,65,32,76,32,472,294,396,32,727,63,501,43,822,793,73,856,71,758,326,629,53,587,819,73,689,664,65,752,60,63,76,65,32,76,76,32,374,821,855,71,758],
        [397,327,371,628,53,296,790,73,818,724,76,587,753,60,691,583,727,76,755,60,793,76,581,689,65,76,65,65,76,65,690,724,63,583,755,60,76,65,76,32,32,32,73,76,824,754,727,61],
        [60,76,726,755,61,394,324,368,631,53,661,293,692,63,76,32,53,32,32,63,76,32,32,10,756,60,689,793,76,173,10,721,825,76,424,857,70,328,32,761,60,76,63,60,76,10,10,10],
        [852,71,268,114,216,10,152,10,267,113,217,10,241,153,10,266,112,218,10,240,154,10,169,165,425,422,328,32,469,466,372,32,821,856,71,758,720,61,724,76,753,60,691,587,626,52,584,791],
        [76,727,76,755,60,817,524,497,43,567,501,43,518,562,41,74,74,74,74,76,65,65,76,76,824,754,728,61,60,76,726,756,61,688,794,76,720,62,76,76,76,294,396,32,501,43,332,32],
        [563,41,518,43,820,74,566,41,625,52,525,503,43,567,41,468,375,32,824,754,728,61,60,76,726,756,61,688,725,62,76,76,76,521,43,823,74,726,756,61,688,794,76,720,63,76,76,76],
        [74,32,472,294,396,32,501,43,332,32,563,41,522,43,824,74,568,41,726,756,61,688,725,64,76,64,76,32,374,821,856,71,758,720,61,724,76,753,60,691,587,626,52,584,791,76,727,76],
        [755,60,817,524,497,43,567,521,499,43,562,41,501,43,74,74,74,74,76,65,65,76,76,824,754,728,61,60,76,726,756,61,688,794,76,720,63,76,76,76,32,294,396,32,501,43,563,41],
        [525,503,43,817,74,564,41,469,376,32,466,565,43,424,331,32,624,52,822,755,727,61,693,60,61,76,726,756,61,688,794,76,720,62,76,76,76,292,398,32,31,32,32,370,524,43,826,74],
        [565,41,43,32,74,32,428,294,396,32,501,43,563,41,721,63,525,817,74,755,727,61,693,60,61,76,74,32,330,625,53,469,466,372,32,397,327,375,32,628,53,296,821,856,71,758,724,63],
        [587,753,60,691,728,63,583,756,60,794,76,816,523,632,663,53,688,65,76,65,74,76,65,76,65,76,824,754,728,61,60,76,726,756,61,688,63,76,76,32,32,31,294,396,32,727,63,501],
        [43,822,326,563,41,520,629,53,587,754,60,690,761,63,660,794,76,816,74,76,65,76,65,74,32,76,32,472,294,396,32,727,63,501,43,822,793,73,857,71,758,326,563,41,520,629,53,587],
        [819,73,689,664,65,752,60,63,76,65,43,32,76,76,32,374,821,856,71,758,396,326,370,629,53,295,664,791,73,589,720,61,724,76,585,753,60,691,581,727,76,690,65,816,523,754,60,76],
        [74,76,65,76,65,65,53,32,32,32,73,76,824,754,728,61,60,76,726,756,61,688,63,76,76,32,32,10,174,10,761,60,722,826,76,70,60,10,10,166,853,71,425,422,328,32,469,466],
        [372,32,821,857,71,758,724,61,753,60,691,587,626,52,584,791,76,818,71,730,76,754,60,76,65,65,76,76,824,754,729,61,60,76,726,757,61,688,794,76,720,62,76,76,76,294,396,32],
        [501,43,332,32,563,41,518,43,820,74,566,41,524,504,43,625,52,567,41,821,74,468,375,32,824,754,729,61,60,76,726,757,61,688,62,76,76,521,43,824,74,726,757,61,688,373,794,76],
        [720,63,76,62,76,76,74,32,472,294,396,32,501,43,332,32,563,41,522,43,824,74,569,41,726,757,61,688,373,725,64,76,62,64,76,32,374,821,857,71,758,724,61,753,60,691,587,626],
        [52,584,791,76,818,71,730,76,754,60,76,65,65,76,76,824,754,729,61,60,76,726,757,61,688,794,76,720,63,76,76,76,32,294,396,32,501,43,563,41,525,503,43,817,74,564,41,469],
        [376,32,466,565,43,524,566,43,818,74,424,331,32,624,52,823,754,729,61,60,76,726,757,61,688,725,62,76,76,76,292,398,32,31,32,74,32,370,524,43,826,74,570,41,43,32,74,32],
        [428,294,396,32,501,43,563,41,721,63,525,817,74,755,728,61,60,76,74,32,330,625,53,469,398,374,32,328,627,53,297,468,821,857,71,758,724,61,588,753,60,691,583,728,63,756,60,794],
        [76,816,71,76,65,76,65,76,824,754,729,61,60,76,726,757,61,688,63,76,76,32,32,32,31,472,294,396,32,727,63,501,43,822,793,73,858,71,758,326,563,41,520,629,53,587,819,71],
        [689,664,65,752,60,63,76,65,43,32,76,76,32,374,821,857,71,758,724,61,396,326,370,629,53,587,295,664,791,73,818,71,690,581,755,60,76,65,76,53,32,65,32,32,73,76,824,754],
        [729,61,60,76,726,757,61,393,292,324,368,631,53,661,693,63,76,53,32,32,32,63,76,32,32,10,10,10,167,818,71,854,71,758,726,61,822,690,755,60,76,76,76,76,10,10,821,71],
        [170,855,71,758,727,61,688,794,76,752,60,76,76,76,10,114,216,10,270,848,71,265,172,10,759,60,854,262,791,70,692,760,60,849,70,691,590,725,151,60,819,76,70,147,823,70,76,60],
        [65,76,76,10,76,153,10,165,854,71,758,268,10,730,61,824,71,76,76,10,71,10,248,114,216,10,270,848,71,265,172,10,759,60,854,262,791,70,692,760,60,849,70,691,590,725,151,60],
        [819,76,70,147,823,70,76,60,65,76,76,10,76,145,165,854,71,758,268,10,720,818,76,71,61,76,10,10,71,10,150,265,262,168,10,755,60,425,422,328,32,469,466,372,32,821,851,70],
        [729,76,689,793,76,817,588,524,497,43,521,499,43,625,52,585,627,52,583,519,500,43,563,395,333,32,659,377,32,632,52,761,65,854,74,76,52,43,74,74,65,65,74,74,65,76,76,850],
        [71,722,690,294,792,76,758,60,854,332,396,32,376,32,824,76,497,43,173,115,215,10,147,171,113,761,60,329,217,10,145,397,32,30,10,62,10,60,10,10,60,62,76,62,76,76,294,396],
        [32,501,43,332,32,518,43,625,52,817,74,468,375,32,822,851,70,76,726,758,60,854,850,71,690,724,62,76,76,76,76,521,43,820,74,292,398,32,505,43,524,43,823,74,726,563,853,74],
        [689,793,76,721,63,76,76,64,76,32,32,472,294,396,32,501,43,332,32,518,43,625,52,817,74,720,63,692,589,628,52,790,76,721,63,851,822,70,214,144,174,10,70,10,71,76,65,76],
        [32,374,821,851,70,729,76,689,793,76,817,588,524,497,43,521,499,43,625,52,585,627,52,583,519,500,43,563,855,74,758,666,65,628,329,292,52,32,52,65,76,74,74,65,65,74,74,65],
        [76,76,850,71,722,690,792,76,758,60,394,334,32,368,293,854,627,52,824,76,420,474,32,173,115,215,10,147,114,20,172,10,20,10,10,60,32,76,32,32,63,76,76,32,294,396,32,501],
        [43,469,376,32,466,562,43,144,30,116,214,10,170,10,147,30,760,60,852,70,688,794,76,854,587,113,217,10,173,10,30,10,65,76,76,10,32,370,472,32,568,722,63,424,331,32,624,52],
        [821,522,563,851,70,729,76,689,586,630,52,658,52,65,65,76,43,74,850,71,76,565,292,398,32,505,43,562,725,63,368,474,32,526,561,525,329,324,821,851,70,689,793,76,521,817,73,76],
        [74,76,848,71,76,32,333,32,626,52,589,659,52,585,632,52,664,52,689,65,819,851,70,76,76,65,65,40,43,40,32,43,32,43,43,32,32,428,294,396,32,501,43,721,63,469,376,32],
        [466,147,30,113,30,10,32,370,725,63,472,32,568,427,566,293,397,32,503,43,564,369,473,32,726,63,822,851,70,689,793,76,522,817,852,74,73,76,74,76,76,32,43,32,43,327,727,63],
        [822,851,70,689,758,583,628,658,52,53,65,65,63,76,76,32,43,32,32,330,625,53,469,466,372,32,396,326,376,32,629,53,114,30,146,169,10,30,10,32,30,294,396,32,727,63,501,43],
        [822,171,113,30,10,30,76,32,723,63,590,472,294,396,32,501,43,729,63,822,326,629,53,691,63,849,70,76,32,76,32,374,821,851,70,729,76,689,585,793,76,817,396,326,370,629,53,658],
        [760,65,63,65,32,32,63,76,65,76,849,71,76,32,65,32,114,216,10,146,849,71,264,171,10,758,60,854,822,70,723,693,60,76,76,76,112,218,10,144,250,10,851,71,169,164,425,422],
        [328,32,469,466,372,32,821,818,724,76,755,61,689,793,76,729,76,588,625,52,585,627,52,583,525,496,43,523,498,43,521,499,43,756,61,660,758,65,854,502,568,43,395,333,32,377,32,632],
        [52,294,517,657,761,65,581,421,465,394,293,420,334,32,634,52,464,378,32,500,43,817,74,71,32,32,32,43,32,32,65,52,74,32,43,74,76,65,74,74,74,65,65,65,76,754,723,60],
        [61,76,855,71,758,824,690,792,76,754,728,60,61,76,76,726,753,60,691,587,626,52,791,76,723,523,498,43,755,60,296,521,585,857,71,689,630,65,332,396,32,566,43,503,43,376,32,722],
        [63,76,62,76,65,64,62,64,76,65,76,76,76,294,396,32,501,43,332,32,518,43,625,52,817,74,852,71,468,375,32,822,755,724,688,60,76,61,76,726,855,71,758,753,60,691,587,630],
        [52,662,722,63,794,76,582,658,826,76,754,60,76,52,65,52,65,76,76,76,521,43,820,74,292,398,32,505,43,524,43,823,74,726,691,754,60,792,76,562,759,64,720,63,76,74,64,76],
        [32,32,472,294,396,32,501,43,332,32,518,43,625,52,817,74,852,71,471,520,43,819,74,854,71,758,293,397,32,503,43,522,43,821,74,421,333,32,626,52,720,63,692,589,629,52,790,76],
        [756,726,564,64,825,74,754,60,722,63,76,61,76,65,76,32,32,76,371,822,755,724,688,60,76,61,76,726,855,71,758,753,60,691,587,630,52,660,52,791,76,723,523,563,505,43,520,560],
        [397,368,292,420,334,32,664,52,690,62,64,32,32,32,43,43,64,43,64,76,65,76,76,76,32,32,374,821,818,724,76,755,61,689,793,76,729,76,588,625,52,585,627,52,583,525,496,43],
        [523,498,43,521,499,43,756,61,660,630,52,760,65,854,502,562,516,394,334,32,52,43,74,43,74,76,65,74,74,74,65,65,65,76,754,723,60,61,76,855,71,758,824,690,792,76,754,728],
        [60,61,76,76,726,753,60,691,587,626,52,791,76,723,523,498,43,295,755,60,521,585,857,71,689,331,397,32,562,504,43,369,630,65,722,63,76,32,43,62,76,65,64,62,64,76,65,76],
        [76,76,32,294,396,32,501,43,465,30,470,334,32,378,32,466,564,43,627,52,292,398,32,524,43,826,74,569,43,853,71,74,32,32,370,472,32,568,424,331,32,624,52,821,522,563,504,43],
        [818,724,76,755,61,689,586,630,52,659,585,52,65,65,65,76,754,723,60,61,76,43,74,855,71,758,824,690,792,76,754,728,60,61,76,76,726,753,60,523,563,504,43,691,587,629,52,722],
        [63,794,76,754,60,76,65,76,43,64,76,76,565,292,398,32,505,43,562,722,63,368,474,32,525,753,61,691,725,63,819,793,73,519,854,74,73,74,76,76,41,32,43,32,43,43,32,32],
        [465,30,428,294,396,32,501,43,721,63,466,30,370,472,32,568,752,61,692,724,63,820,521,755,61,793,76,729,76,689,588,817,562,854,74,73,74,76,65,76,74,76,76,43,32,32,330,625],
        [53,466,30,471,294,396,32,727,63,501,43,756,61,817,518,563,858,73,794,73,688,584,762,63,76,65,76,74,74,76,32,374,821,398,328,372,627,53,297,789,73,818,724,76,755,61,689,583],
        [729,63,793,76,396,295,326,370,629,53,658,760,65,854,520,502,393,292,474,32,63,32,63,74,74,76,65,32,32,32,63,65,76,754,723,60,61,76,32,32,32,73,855,71,758,824,690,724],
        [63,794,76,730,76,757,61,76,76,726,753,60,396,326,370,629,53,295,690,63,794,76,720,63,76,32,32,32,63,76,76,32,32,10,756,60,689,793,76,173,10,729,60,817,470,30,425,857],
        [70,374,328,292,398,32,368,424,32,30,32,32,20,32,30,76,76,10,10,10,10,852,71,268,114,216,10,146,267,113,217,10,145,249,10,266,112,218,10,144,250,10,169,165,425,422,328,32],
        [469,466,372,32,821,818,724,76,756,61,688,794,76,730,76,587,626,52,659,583,759,65,854,71,76,65,65,65,76,754,722,60,61,76,856,71,758,730,726,753,60,691,587,626,52,791,76,723],
        [523,498,43,755,60,825,76,296,521,585,858,71,689,630,65,332,396,32,566,43,503,43,376,32,722,63,76,62,76,65,64,62,64,76,65,76,76,61,76,294,396,32,501,43,332,32,518,43],
        [625,52,817,74,853,71,468,375,32,822,755,723,693,60,61,61,76,726,856,71,758,753,60,691,587,630,52,662,722,63,794,76,582,658,826,76,754,60,76,52,65,52,65,76,76,76,521,43],
        [820,74,292,398,32,505,43,524,43,565,562,41,725,64,752,61,76,74,32,32,472,294,396,32,501,43,332,32,518,43,625,52,817,74,853,71,471,520,43,819,74,855,71,758,293,397,32,503],
        [43,522,43,821,74,421,333,32,626,52,730,726,753,60,691,587,631,52,722,63,794,76,826,76,754,60,76,65,64,76,61,32,32,76,371,822,755,723,693,60,61,61,76,726,856,71,758,753],
        [60,691,587,630,52,660,52,791,76,723,523,563,505,43,520,560,397,368,292,420,334,32,664,52,690,62,64,32,32,32,43,43,64,43,64,76,65,76,76,76,32,32,374,821,818,724,76,756],
        [61,688,794,76,730,76,587,626,52,659,630,52,580,762,65,854,71,76,65,65,65,76,754,722,60,61,76,856,71,758,730,726,753,60,691,587,626,52,791,76,723,523,498,43,295,755,60,825],
        [76,521,585,858,71,689,331,397,32,562,504,43,369,630,65,722,63,76,32,43,62,76,65,64,62,64,76,65,76,76,61,76,32,294,396,32,501,43,465,30,470,334,32,378,32,466,564,43],
        [627,52,292,398,32,524,43,826,74,789,720,63,76,74,32,32,370,472,32,568,424,331,32,624,52,821,522,563,504,43,818,724,76,756,61,688,585,630,52,658,52,65,65,76,754,722,60,61],
        [76,43,74,856,71,758,730,726,753,60,523,563,504,43,691,587,629,52,722,63,794,76,826,76,754,60,76,65,76,43,64,76,61,76,565,292,398,32,505,43,562,524,722,63,754,61,818,794],
        [73,853,71,73,76,41,43,32,43,43,32,32,465,30,428,294,396,32,501,43,721,63,753,61,691,725,63,819,520,756,61,794,76,730,76,688,587,816,561,857,74,469,324,378,32,506,43,74],
        [32,73,74,76,65,76,74,76,76,32,330,625,53,466,30,471,294,396,32,727,63,501,43,757,61,816,517,562,794,73,858,73,688,584,661,630,53,762,63,76,65,65,76,74,74,76,32,374],
        [821,398,328,372,627,53,297,789,73,818,724,76,756,61,688,582,658,730,63,758,61,63,65,65,76,754,722,60,61,76,32,32,32,73,856,71,758,730,726,753,60,396,326,370,629,53,295,690],
        [63,794,76,720,63,76,32,32,32,63,76,61,76,32,32,10,174,10,761,60,728,60,816,70,76,10,10,166,853,71,425,422,328,32,469,466,372,32,821,818,724,76,757,61,688,794,76,730],
        [76,587,626,52,659,583,759,65,854,71,76,65,65,65,76,754,721,60,61,76,857,71,758,726,753,60,691,587,626,52,791,76,824,720,520,501,64,394,334,32,658,378,32,632,52,293,754,60],
        [76,32,52,63,64,76,71,65,76,61,76,294,396,32,501,43,332,32,518,43,625,52,817,74,854,71,758,726,820,76,753,60,691,587,630,52,722,63,794,76,826,76,71,65,76,61,76,32],
        [472,294,396,32,501,43,332,32,518,43,625,52,817,74,854,71,758,726,820,76,753,60,691,587,630,52,791,76,824,720,63,76,71,65,76,61,76,32,374,821,818,724,76,757,61,688,794,76],
        [730,76,587,626,52,659,630,52,580,762,65,854,71,76,65,65,65,76,754,721,60,61,76,857,71,758,726,753,60,691,587,626,52,791,76,824,720,520,501,64,293,754,60,76,62,64,76,71],
        [65,76,61,76,32,294,396,32,501,43,464,30,470,333,32,377,32,466,563,43,626,52,525,504,43,566,43,818,74,855,71,758,726,723,63,824,76,689,583,657,65,52,65,61,61,76,74,32],
        [370,472,32,568,424,331,32,624,52,821,522,563,504,43,818,724,76,757,61,688,585,630,52,658,52,65,65,76,754,721,60,61,76,43,74,857,71,758,726,753,60,523,563,504,43,691,587,629],
        [52,722,63,794,76,826,76,71,65,76,43,64,61,76,565,292,398,32,505,43,562,524,722,63,755,61,817,73,76,41,43,32,43,43,32,32,464,30,428,294,396,32,501,43,466,30,370,472],
        [32,568,721,63,754,61,690,727,63,818,519,794,73,758,61,854,71,76,74,76,76,43,32,32,330,625,53,465,30,470,295,395,32,725,63,757,61,816,688,584,661,631,53,794,76,730,76,656],
        [762,65,854,71,76,65,65,65,76,76,32,374,821,397,327,371,628,53,296,790,73,471,32,854,71,758,726,688,63,76,61,76,32,32,32,73,857,71,758,726,753,60,396,326,370,629,53,295],
        [690,63,794,76,720,63,76,32,32,32,63,61,76,32,32,10,10,10,167,824,854,71,758,724,820,76,690,755,60,76,76,61,76,71,10,10,10,821,170,855,71,758,723,688,425,794,76,752],
        [60,76,63,76,61,76,10,71,10]])
    revert hh
    decide +kernel
  · have hh := replay (List.flatten [
        [245,242,148,10,265,262,168,10,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,789,76,116,60,154,10,174,10,60,65,330,292,398,32,378,32,685,62,499],
        [43,723,62,657,791,76,852,581,632,65,761,65,464,421,560,43,112,50,820,522,568,43,505,43,850,71,76,74,70,32,32,65,76,65,32,62,581,685,65,757,60,657,761,65,786,76,112,50],
        [150,10,170,10,173,216,10,115,152,10,632,728,65,333,295,395,32,375,32,171,113,50,10,60,32,52,50,10,60,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,721,62,787],
        [76,583,753,60,632,52,816,74,661,375,52,755,65,62,371,755,62,65,52,65,65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,683,62,721,62,787,76,583,753,60,632,52,722,63],
        [754,60,658,375,52,755,65,62,65,65,65,32,374,725,628,65,757,330,292,398,32,368,685,62,499,43,723,62,60,32,32,62,722,63,658,582,684,65,789,76,631,65,760,65,856,333,295,395],
        [32,371,331,293,397,32,498,43,369,633,52,420,724,63,853,580,686,65,793,76,850,819,71,70,76,65,76,63,32,32,52,32,32,52,76,65,65,581,685,65,757,60,657,761,65,630,52,726],
        [792,76,851,820,214,154,10,174,10,60,71,70,76,65,65,65,32,294,396,32,501,43,721,63,469,376,32,466,562,43,424,331,32,630,52,726,756,663,65,585,52,65,62,65,565,43,292,398],
        [32,505,43,568,43,464,378,32,723,63,149,30,329,324,727,757,63,657,628,53,581,685,65,791,76,852,632,65,761,65,819,73,113,50,70,76,65,65,630,753,60,758,583,683,65,116,60,174],
        [10,60,65,662,627,53,581,685,65,657,761,65,786,76,173,115,215,10,151,10,171,113,217,10,153,10,241,580,112,50,260,170,10,50,10,50,10,10,60,10,60,65,65,65,65,32,628,52],
        [581,685,65,757,60,657,333,32,633,52,728,62,65,65,65,32,32,32,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292,398,32,505,43,562,524,368,474,32,723],
        [63,561,522,329,324,727,757,665,65,628,53,581,685,65,60,65,63,630,752,60,758,584,682,65,171,113,60,10,60,65,662,625,52,583,683,65,659,627,52,761,65,729,63,581,685,65,786,76],
        [657,112,50,150,10,170,10,173,216,10,115,152,10,520,171,113,50,10,60,41,10,60,65,65,65,65,65,65,32,628,52,581,685,65,757,60,657,634,52,330,32,52,65,65,41,43,32,41],
        [43,32,43,43,32,32,724,63,752,60,428,294,396,32,501,43,469,376,32,466,562,43,427,564,43,293,397,32,503,43,566,43,465,149,30,377,32,426,292,398,32,505,43,568,43,150,30,464],
        [214,31,378,32,329,325,728,757,63,658,629,53,580,686,65,791,76,851,820,71,70,76,65,65,630,656,53,584,682,65,756,60,628,662,53,758,789,76,170,112,60,10,60,65,65,65,65,32],
        [334,32,633,52,656,762,65,62,65,32,32,326,150,30,725,63,753,60,728,759,63,658,630,53,580,686,65,791,76,851,820,73,70,76,65,65,630,660,53,583,626,52,754,681,65,60,65,65],
        [65,32,32,32,327,726,63,630,662,53,758,626,52,581,685,65,63,65,65,65,32,32,370,472,32,568,725,63,427,566,293,397,32,503,43,564,369,473,32,426,292,398,32,505,43,562,524,368],
        [474,32,329,325,728,757,625,657,52,53,65,63,630,666,758,583,683,65,170,112,60,10,60,65,662,625,52,583,683,65,659,627,52,761,65,730,63,581,685,65,786,76,657,112,50,150,10,170],
        [10,173,216,10,115,521,152,10,171,113,50,10,60,41,10,60,65,65,65,65,65,53,65,32,334,32,633,52,656,52,65,32,41,43,32,326,726,63,630,662,625,52,759,65,684,580,656,626],
        [52,65,65,65,63,53,65,32,32,43,32,43,327,760,628,658,583,52,53,53,65,63,32,43,32,32,330,727,63,630,583,395,53,625,53,683,65,756,60,467,663,53,65,63,53,65,32,114],
        [216,10,152,10,264,171,10,755,60,848,70,425,422,328,32,627,52,656,50,584,682,65,757,60,785,76,725,630,65,659,50,721,370,467,32,63,62,65,657,628,52,50,65,65,294,396,32,501],
        [43,721,63,757,60,469,376,32,466,562,43,424,331,32,630,52,659,50,65,565,43,292,398,32,505,43,568,43,464,378,32,723,63,759,60,662,627,53,581,685,65,726,792,76,852,825,71,70],
        [76,60,65,65,32,32,32,370,725,63,472,32,568,760,60,662,333,292,398,32,563,520,505,43,368,474,32,561,517,625,52,583,683,65,728,656,627,52,50,65,60,65,41,43,32,41,43,32],
        [52,65,43,32,32,724,63,759,60,662,428,294,396,32,501,43,469,376,32,628,53,580,686,65,725,63,60,65,370,728,63,630,328,683,625,52,65,60,52,65,32,32,469,631,53,580,686,65],
        [725,63,60,65,63,65,112,218,10,240,154,10,169,164,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,789,76,851,71,631,65,754,333,295,395,32,375,32],
        [331,293,397,32,498,43,377,32,633,52,685,723,63,60,60,32,52,32,52,65,65,330,292,398,32,378,32,685,62,499,43,723,62,657,791,76,852,71,76,65,32,62,581,685,65,755,60,657],
        [761,65,786,76,849,71,789,76,851,71,820,855,71,793,76,729,76,630,331,293,397,32,377,32,498,43,523,566,43,503,43,516,819,74,76,74,74,32,52,65,76,65,65,294,396,32,501,43],
        [332,32,631,52,726,562,41,518,43,565,41,683,62,721,62,787,76,583,850,71,819,74,632,52,752,60,526,502,43,788,76,851,71,525,503,43,566,41,820,74,661,375,52,755,65,62,371,755],
        [62,65,52,74,74,65,65,32,472,294,396,32,501,43,332,32,631,52,726,562,41,522,43,567,41,683,62,503,43,721,62,787,76,820,74,583,850,71,823,74,568,41,632,52,752,60,722,63],
        [789,76,525,505,43,398,369,663,52,754,62,65,32,43,74,65,65,32,374,725,628,65,757,330,292,398,32,368,685,62,499,43,723,62,665,65,791,76,854,76,581,632,65,753,60,65,65,32],
        [32,62,722,63,658,582,684,65,789,76,851,71,793,76,631,65,760,65,856,822,71,333,295,395,32,371,331,293,397,32,498,43,369,633,52,420,724,63,825,76,853,580,686,65,76,65,76,63],
        [32,32,52,32,32,52,76,65,65,581,685,65,755,60,657,761,65,630,52,726,792,76,851,71,76,65,65,65,32,294,396,32,501,43,562,41,721,63,469,376,32,466,424,331,32,630,52,726],
        [756,663,65,585,52,65,62,65,565,43,292,398,32,505,43,568,43,465,31,32,32,32,370,472,32,504,43,568,521,564,516,397,334,32,633,52,664,52,755,730,62,65,65,43,41,43,41,43],
        [32,32,724,63,753,60,428,294,396,32,501,43,562,41,469,376,32,466,427,564,43,293,397,32,503,43,566,43,464,31,324,378,32,292,398,32,569,43,505,43,426,32,31,32,32,32,327,726],
        [63,630,662,53,758,626,52,580,686,65,63,65,65,65,32,32,370,472,32,504,43,568,521,563,41,519,398,325,726,63,630,662,756,65,625,52,583,683,65,729,63,659,759,65,627,52,426,32],
        [63,65,65,53,65,32,43,43,41,43,32,32,330,727,63,630,583,395,53,625,53,683,65,755,60,467,663,53,65,63,53,65,32,10,173,10,759,60,724,425,628,65,662,50,65,63,60,10],
        [10,10,268,114,216,10,152,10,267,113,217,10,241,153,10,266,112,218,10,240,154,10,169,165,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,789,76,852],
        [71,631,65,754,333,295,395,32,375,32,331,293,397,32,498,43,377,32,561,41,633,52,685,723,63,60,60,32,52,32,52,65,65,330,292,398,32,378,32,685,62,499,43,723,62,657,791,76],
        [852,71,76,65,32,62,581,685,65,755,60,657,761,65,786,76,850,71,821,855,71,793,76,817,729,76,630,331,293,397,32,377,32,498,43,520,568,43,74,74,32,52,65,76,76,65,65,294],
        [396,32,501,43,332,32,563,41,631,52,726,518,43,566,41,683,62,721,62,787,76,851,71,819,74,583,632,52,752,60,526,502,43,788,76,852,71,525,503,43,567,41,820,74,661,375,52,755],
        [65,62,371,755,62,65,52,74,74,65,65,32,472,294,396,32,501,43,332,32,563,41,522,43,568,41,631,52,726,683,62,503,43,721,62,787,76,820,74,851,71,583,823,74,569,41,632,52],
        [752,60,722,63,789,76,525,505,43,398,369,663,52,754,62,65,32,43,74,65,65,32,374,725,628,65,757,330,292,398,32,368,685,62,499,43,723,62,665,65,791,76,854,76,581,632,65,753],
        [60,65,65,32,32,62,722,63,658,582,684,65,789,76,852,71,824,76,793,76,631,65,760,65,856,333,295,395,32,371,331,293,397,32,498,43,369,561,41,519,43,565,41,504,43,524,43,74],
        [32,32,52,32,32,52,76,65,65,581,685,65,755,60,657,761,65,630,52,726,792,76,851,71,76,65,65,65,32,294,396,32,501,43,563,41,721,63,469,376,32,466,424,331,32,630,52,726],
        [756,663,65,585,52,65,62,65,292,398,32,31,32,32,370,505,43,472,32,568,519,564,41,43,41,43,32,32,724,63,753,60,428,294,396,32,501,43,563,41,469,376,32,466,398,325,293,426],
        [32,625,53,583,683,65,726,63,630,662,53,755,60,65,65,65,32,32,31,32,370,505,43,472,32,568,519,564,41,398,325,726,63,630,662,756,65,625,52,583,683,65,729,63,659,759,65,627],
        [52,426,32,63,65,65,53,65,32,43,41,43,32,32,330,727,63,630,583,395,53,625,53,683,65,755,60,467,663,53,65,63,53,65,32,10,174,10,722,760,60,423,469,328,32,371,292,398],
        [32,334,32,62,32,62,63,63,60,10,10,166,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,789,76,853,71,631,65,754,333,295,395,32,375,32,331,293],
        [397,32,498,43,377,32,633,52,723,61,60,32,52,32,52,65,65,330,292,398,32,378,32,685,62,499,43,723,62,657,791,76,854,71,76,65,32,62,581,685,65,755,60,657,761,65,786,76],
        [851,71,820,856,71,793,76,819,71,76,76,65,65,294,396,32,501,43,332,32,563,41,631,52,726,518,43,566,41,683,62,721,62,787,76,852,71,820,74,583,525,503,43,567,41,632,52,752],
        [60,788,76,853,71,524,504,43,821,74,661,375,52,755,65,62,371,755,62,65,52,74,74,65,65,32,472,294,396,32,501,43,332,32,563,41,522,43,569,41,631,52,726,683,62,503,43,721],
        [62,787,76,852,71,824,74,583,525,505,43,570,41,398,369,663,52,759,62,65,32,43,74,65,65,32,374,725,628,65,757,330,292,398,32,368,685,62,499,43,755,61,791,76,854,71,822,76],
        [581,633,65,723,62,65,65,32,32,62,722,63,658,582,684,65,789,76,853,71,825,76,794,76,631,65,760,65,856,333,295,395,32,371,331,293,397,32,498,43,369,633,52,420,724,63,76,63],
        [32,32,52,32,32,52,76,65,65,581,685,65,755,60,657,761,65,630,52,726,792,76,851,71,76,65,65,65,32,294,396,32,501,43,563,41,721,63,469,376,32,466,424,331,32,630,52,726],
        [756,663,65,585,52,65,62,65,292,398,32,31,32,32,370,505,43,472,32,568,519,564,41,43,41,43,32,32,724,63,752,60,428,294,396,32,501,43,563,41,469,376,32,466,398,325,293,426],
        [32,625,53,583,683,65,755,63,659,631,53,762,65,726,63,65,65,65,32,32,31,32,370,505,43,472,32,568,519,564,41,398,325,293,426,32,625,53,583,683,65,759,664,65,628,53,65,63],
        [65,32,32,43,41,43,32,32,330,727,63,630,583,395,53,625,53,683,65,755,60,467,663,53,65,63,53,65,32,10,10,10,167,848,71,425,422,328,32,627,52,469,466,372,32,725,628,65],
        [757,722,63,664,65,582,684,65,789,76,854,71,819,71,754,61,65,65,330,292,398,32,378,32,685,62,788,76,854,71,824,76,499,43,723,62,76,32,62,581,685,65,754,60,657,761,65,788],
        [76,854,71,818,71,76,65,65,294,396,32,501,43,332,32,631,52,726,562,41,518,43,566,41,683,62,721,62,787,76,853,71,820,74,583,525,503,43,524,567,41,504,43,523,398,377,32,659],
        [755,65,62,52,43,41,41,74,65,65,32,472,294,396,32,501,43,332,32,631,52,726,562,41,522,43,569,41,683,62,503,43,524,506,43,241,41,164,851,71,820,74,112,218,10,154,10,397],
        [368,759,62,661,52,580,720,62,65,65,32,43,10,10,41,65,32,374,725,628,65,757,330,292,398,32,368,685,62,756,61,792,76,823,76,855,71,580,634,65,720,61,65,65,32,32,62,722],
        [63,658,582,684,65,790,76,855,71,825,76,794,76,631,65,760,65,856,333,295,395,32,371,331,293,397,32,498,43,369,633,52,420,724,63,76,63,32,32,52,32,32,52,76,65,65,581,685],
        [65,754,60,657,761,65,788,76,854,71,818,71,76,65,65,32,294,396,32,501,43,562,41,721,63,526,502,43,525,563,41,503,43,524,469,376,32,466,566,43,424,331,32,630,52,726,756,663],
        [65,585,52,65,62,65,292,398,32,569,43,218,31,241,31,164,851,71,112,154,10,465,31,32,10,10,32,32,370,564,516,474,43,504,43,41,41,43,32,41,41,41,32,724,63,428,294,396],
        [32,501,43,562,41,526,469,376,32,466,398,325,217,31,293,426,32,625,53,583,683,65,755,63,659,631,53,762,65,726,63,65,65,65,32,32,31,32,370,472,32,504,43,523,568,519,564,41],
        [398,325,293,426,32,625,53,583,683,65,759,663,65,631,53,752,60,65,63,65,32,32,43,41,43,41,32,41,32,330,727,63,630,583,395,53,625,53,683,65,754,60,786,76,852,71,788,76],
        [818,71,791,76,821,71,855,71,759,474,63,666,65,53,76,53,65,32,10,10,170,849,71,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,218,61,789,76],
        [822,71,855,71,755,61,65,65,330,292,398,32,378,32,685,62,789,76,821,71,855,71,499,43,723,62,76,32,62,581,685,65,786,76,853,71,818,71,757,665,65,753,117,60,218,10,154,10],
        [60,65,76,65,294,396,32,501,43,332,32,631,52,726,524,562,41,504,43,518,43,567,41,683,62,721,62,787,76,820,71,854,71,583,632,52,821,74,661,375,52,755,65,62,371,759,62,65],
        [52,65,41,65,32,472,294,396,32,501,43,332,32,631,52,726,524,562,41,522,43,570,41,506,43,214,154,10,164,821,71,855,71,113,756,61,371,661,52,580,686,65,793,76,74,65,62,10],
        [10,41,41,65,32,374,725,628,65,757,330,292,398,32,368,685,62,61,32,32,62,722,63,658,582,684,65,791,76,821,71,855,71,825,76,631,65,760,65,794,76,856,214,154,10,164,113,524],
        [562,41,500,43,240,565,41,270,10,61,10,41,10,10,71,76,65,65,581,685,65,786,76,853,71,818,71,757,665,65,753,117,60,218,10,154,10,60,65,76,65,32,294,396,32,501,43,524],
        [562,41,503,43,721,63,469,376,32,566,43,466,215,31,522,424,331,32,630,52,726,756,663,65,585,52,65,62,65,217,31,292,398,32,31,32,41,32,370,564,516,214,154,10,164,821,71,855],
        [71,113,473,43,506,43,240,41,10,10,10,41,41,43,32,41,32,724,63,428,294,396,32,501,43,524,562,41,469,376,32,216,31,466,397,324,218,31,292,427,32,31,32,32,31,32,370,472],
        [32,504,43,521,568,519,427,566,293,397,32,506,43,517,564,214,154,10,164,821,71,855,71,113,787,76,240,41,10,10,10,41,43,43,32,43,327,760,726,63,630,660,756,65,582,627,52,65],
        [65,53,65,63,32,41,43,43,32,41,32,330,727,63,630,583,395,53,625,53,683,65,464,31,496,43,728,63,784,76,851,71,661,759,65,467,53,63,467,760,63,65,53,53,65,32,10,114],
        [216,10,265,172,10,756,60,262,849,70,784,76,244,151,10,425,422,328,32,627,52,657,50,723,372,468,32,631,65,660,50,580,686,65,790,76,821,76,855,70,760,60,662,826,76,794,76,396],
        [332,32,297,52,32,63,65,65,62,65,294,396,32,501,43,721,63,758,60,662,469,376,32,466,562,43,625,53,583,683,65,725,329,324,630,65,660,50,65,32,62,60,65,32,370,725,63,683],
        [625,52,65,60,32,65,32,724,63,760,60,662,684,626,472,53,327,374,729,63,582,297,52,398,32,368,661,52,53,32,53,32,52,65,60,65,112,218,10,260,174,10,760,60,662,582,851,70],
        [786,76,629,152,50,722,423,469,686,65,824,76,794,70,858,70,656,328,32,376,52,62,65,63,63,60,146,728,60,425,686,65,818,794,70,858,70,656,634,50,65,65,76,30,50,50,65,10],
        [10,10,166,268,10,853,71,792,244,151,10,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,61,65,330,292,398,32,378,32,685,62,76,32,62,581,685,65],
        [820,756,665,65,787,730,76,630,52,65,71,76,76,65,294,396,32,501,43,332,32,631,52,726,518,43,565,41,683,62,525,503,43,753,61,787,76,823,71,857,71,721,62,757,377,62,665,65],
        [52,76,41,65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,565,41,522,43,821,74,569,41,683,62,525,505,43,523,269,154,10,112,218,10,164,397,368,759,62,790,76,661,52,580],
        [720,62,65,65,32,43,10,10,41,41,41,65,32,374,725,628,65,757,330,292,398,32,368,685,62,61,32,32,62,787,76,823,71,857,71,722,63,658,682,65,76,65,581,685,65,820,756,665],
        [65,787,730,76,630,858,76,75,65,71,76,76,65,32,294,396,32,501,43,525,503,43,721,63,524,469,376,32,566,43,466,424,331,32,630,52,726,756,663,65,585,52,65,62,65,292,398,32],
        [569,43,464,218,31,378,32,505,43,723,63,243,31,790,818,73,757,727,63,630,331,324,753,60,683,65,76,32,52,65,76,71,32,32,32,370,564,517,472,32,817,73,784,76,854,71,818,73],
        [424,331,32,630,52,726,758,62,659,585,52,65,65,65,292,398,32,561,821,73,368,474,32,505,43,269,154,10,112,218,10,164,723,63,786,76,856,71,243,41,10,10,10,41,32,43,32,41],
        [43,32,41,41,32,724,63,428,294,396,32,501,43,525,469,376,32,466,562,43,427,564,43,293,397,32,503,43,566,43,217,31,465,398,324,378,32,218,31,292,426,32,269,154,10,112,164,625],
        [53,583,683,65,755,63,818,659,791,73,71,65,76,65,10,10,31,32,32,31,32,32,327,754,63,397,627,53,657,761,65,633,53,580,686,65,76,65,65,31,32,32,370,820,73,787,76,857],
        [71,472,32,568,521,823,71,760,685,627,659,324,759,65,585,52,53,52,53,65,76,76,41,43,32,41,32,330,727,63,630,583,395,53,625,53,683,65,754,60,819,466,663,53,755,63,65,73],
        [76,53,65,32,789,112,218,10,164,270,10,857,71,786,755,660,65,684,664,65,582,754,725,632,65,818,76,75,626,824,75,76,65,65,75,61,76,71,10,10,71,71,10,10,248,114,216,10],
        [265,172,10,756,60,262,849,70,784,76,247,113,217,10,261,173,10,758,60,662,584,850,70,785,76,629,149,50,725,686,65,823,76,792,70,656,856,70,154,10,330,426,292,398,32,720,63,76],
        [32,63,52,65,60,149,725,60,686,65,819,792,70,656,856,70,730,76,630,50,65,65,76,50,50,65,10,10,147,425,422,328,32,627,52,469,466,372,32,723,62,657,581,685,65,761,65,789],
        [76,631,50,726,60,65,65,65,294,396,32,501,43,332,32,631,52,726,371,661,52,580,686,65,60,65,62,65,32,721,63,659,583,683,65,725,60,761,65,787,76,629,50,580,686,65,821,855],
        [70,794,76,816,730,76,630,375,52,292,398,32,334,32,52,32,65,76,76,65,50,65,294,396,32,470,30,370,501,43,724,63,332,474,32,568,292,398,32,563,520,505,43,368,561,331,324,424],
        [32,726,63,630,658,50,582,684,65,626,659,50,53,65,65,65,32,20,43,32,40,43,32,43,20,32,32,470,30,727,63,374,630,331,658,50,582,684,65,626,53,65,65,52,65,32,10,10],
        [166,268,10,853,71,792,247,790,113,217,10,165,269,10,788,855,71,758,686,662,65,756,584,685,755,663,65,725,631,65,426,333,295,395,32,723,820,76,581,786,75,71,75,65,32,62,63,627],
        [328,424,32,468,372,32,325,428,294,374,32,52,32,63,52,53,52,65,65,61,75,65,61,76,71,10,10,71,147,425,422,328,32,627,52,469,466,372,32,725,752,60,334,296,394,32,374,32],
        [628,65,758,721,63,664,65,582,632,52,684,65,824,76,789,76,71,65,686,62,76,32,62,581,685,65,758,61,76,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,753,60,787,76],
        [819,562,754,377,62,662,65,52,76,74,71,65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,683,62,753,60,787,76,819,562,754,377,62,662,65,52,76,74,71,65,32,374,725,752],
        [60,628,65,758,330,292,398,32,368,499,43,684,62,822,76,787,76,71,32,32,62,662,787,76,819,681,580,634,65,656,330,292,398,32,368,720,62,65,32,32,62,65,65,76,71,65,581,685],
        [65,758,61,76,65,32,294,396,32,501,43,721,63,469,376,32,466,562,43,424,331,32,630,52,726,756,663,65,585,52,65,62,65,565,43,292,398,32,505,43,568,43,464,30,32,32,32,370],
        [472,32,568,525,565,522,503,43,817,73,789,757,820,73,856,71,787,724,663,65,630,65,329,580,821,73,75,75,62,76,71,76,71,41,43,41,43,32,32,724,63,428,294,396,32,501,43,464],
        [30,816,73,790,818,73,757,685,627,663,65,467,325,377,32,585,52,53,32,53,65,61,76,71,32,330,727,63,630,583,395,53,465,30,818,73,788,754,660,65,467,63,53,76,71,53,65,32],
        [10,71,10,10,150,265,262,168,10,425,422,328,32,627,52,469,466,372,32,725,752,60,334,296,394,32,374,32,628,65,758,721,63,664,65,582,632,52,684,65,117,60,218,10,144,174,10,60],
        [10,65,686,62,329,724,62,656,793,76,850,823,70,71,76,65,62,32,62,581,685,65,786,76,753,60,657,761,65,728,634,65,853,790,76,333,295,395,32,375,32,726,330,292,398,32,499,43],
        [378,32,464,792,76,851,822,70,214,144,30,10,71,76,32,32,62,65,32,62,76,630,331,293,397,32,377,32,498,43,465,112,50,148,170,10,849,70,823,853,70,792,76,818,521,568,43,500],
        [43,74,74,76,76,10,32,32,52,65,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,756,60,371,661,52,580,720,62,65,65,62,65,32,472,294,396,32,501,43,332,32,631],
        [52,726,518,43,683,62,756,60,371,661,52,580,720,62,65,65,62,65,32,374,725,752,60,628,65,758,330,292,398,32,368,499,43,684,62,116,60,144,174,10,60,10,32,32,62,662,722,63],
        [582,684,65,789,76,658,631,65,333,295,395,32,371,331,293,397,32,498,43,369,633,52,760,65,856,420,724,63,853,580,686,65,793,76,850,823,70,71,76,65,76,63,76,32,32,52,32,32],
        [52,65,65,65,581,685,65,786,76,753,60,657,761,65,630,52,726,851,822,70,792,76,214,144,174,10,60,10,71,76,65,65,65,32,294,396,32,501,43,721,63,469,376,32,466,562,43,144],
        [30,116,214,10,170,10,147,30,756,60,852,70,787,76,113,217,10,173,10,30,10,10,32,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292,398,32,505,43,562],
        [368,474,32,723,63,526,561,525,329,324,727,757,665,65,628,53,581,685,65,60,65,63,630,757,754,660,65,627,53,581,685,65,117,60,218,10,144,40,10,65,582,684,65,789,76,626,664,52],
        [53,65,65,760,582,684,65,789,76,626,664,52,53,65,65,662,625,52,583,683,65,659,627,52,729,63,581,685,65,786,76,657,112,50,148,522,170,10,520,849,70,823,853,70,792,76,818,73],
        [76,76,40,40,10,65,65,65,65,65,65,32,628,52,581,685,65,333,32,665,52,753,60,65,65,40,43,40,32,43,32,43,43,32,32,724,63,428,294,396,32,501,43,469,376,32,466,147],
        [30,113,30,10,32,370,472,32,568,427,566,293,397,32,503,43,564,369,473,32,426,292,398,32,505,43,562,368,474,32,526,329,325,728,757,664,65,629,53,580,686,65,60,65,63,630,666,757],
        [584,682,65,628,660,756,65,789,76,627,52,65,53,65,65,662,625,52,583,683,65,659,627,52,761,65,730,63,581,685,65,786,76,657,112,50,148,523,170,10,521,849,70,823,853,70,792,76],
        [818,73,76,76,40,40,10,65,65,65,65,65,53,65,32,334,32,633,52,664,52,752,62,65,40,32,43,32,326,725,63,728,755,664,65,630,53,580,686,65,60,65,63,630,662,625,52,759],
        [65,684,580,656,626,52,65,65,65,63,53,65,32,32,43,32,43,327,760,726,63,630,660,756,65,582,627,52,65,65,53,65,63,32,43,32,32,330,727,63,630,583,395,53,465,30,625,53],
        [683,65,496,43,728,63,784,76,661,759,65,467,53,63,467,761,63,65,53,53,65,32,114,216,10,146,264,171,10,755,60,848,70,425,422,328,32,627,52,469,466,372,32,396,332,32,726,62],
        [657,761,65,581,685,65,630,50,65,65,65,30,294,396,32,501,43,332,32,631,52,726,371,661,52,581,685,65,762,60,720,60,65,65,62,65,32,721,63,659,759,65,583,683,65,786,76,628],
        [50,722,60,582,684,65,723,60,657,630,50,726,791,76,854,822,70,71,76,65,65,65,65,65,467,30,370,472,32,724,63,294,396,32,501,43,332,568,292,398,32,563,520,505,43,368,330,324],
        [424,32,173,112,218,10,144,250,10,474,30,518,561,757,60,727,63,630,660,50,580,686,65,624,52,65,65,65,43,40,10,10,30,32,20,32,40,43,32,43,20,32,32,470,30,727,63,374],
        [630,331,657,50,583,683,65,758,60,662,328,428,294,396,32,501,43,370,473,30,568,626,52,658,762,65,580,629,50,65,50,65,43,32,32,63,52,65,65,52,65,32,112,218,10,144,250,10],
        [169,164,425,422,328,32,627,52,469,466,372,32,725,753,60,333,295,395,32,375,32,496,43,681,62,754,60,683,62,721,62,787,76,583,630,65,850,71,790,76,852,71,332,294,396,32,376,32],
        [497,43,759,666,65,634,65,755,684,65,60,65,659,686,62,826,76,853,71,76,65,32,62,65,32,62,581,685,65,786,76,753,61,657,761,65,849,71,789,76,851,71,820,791,76,852,71,727],
        [76,630,331,293,397,32,377,32,498,43,523,566,43,503,43,517,569,43,818,74,853,71,76,74,74,32,52,65,76,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,721],
        [62,787,76,583,850,71,790,76,852,71,817,74,632,52,853,71,661,375,52,755,65,62,371,755,62,65,52,65,65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,723],
        [63,657,761,65,371,52,62,65,65,32,374,725,753,60,628,65,758,330,292,398,32,368,499,43,684,62,788,76,723,62,65,32,32,62,662,722,63,582,684,65,789,76,658,851,71,793,76,631],
        [65,333,295,395,32,371,331,293,397,32,498,43,369,633,52,760,65,856,820,520,562,505,43,816,74,76,43,74,71,76,32,32,52,32,32,52,65,65,65,581,685,65,786,76,753,61,657,761],
        [65,630,52,726,851,817,788,70,71,71,76,65,65,65,32,294,396,32,501,43,465,30,721,63,470,334,32,378,32,633,52,658,759,65,730,62,65,52,370,472,32,568,424,331,32,630,52,726],
        [758,62,659,585,52,65,65,65,565,292,398,32,505,43,562,368,474,32,525,723,63,561,524,329,324,727,757,665,65,628,53,581,685,65,791,76,854,76,632,65,753,60,65,65,63,630,757,754],
        [660,65,627,53,581,685,65,61,65,582,684,65,789,76,626,664,52,53,65,65,760,582,684,65,789,76,626,664,52,53,65,65,662,625,52,583,683,65,659,627,52,729,63,581,685,65,786,76],
        [657,849,71,823,789,76,851,71,820,792,73,520,817,73,855,854,71,517,818,73,71,74,76,74,76,76,65,65,65,65,65,65,32,628,52,581,685,65,333,32,665,52,753,729,60,61,65,65],
        [41,43,41,32,43,32,43,43,32,32,724,63,465,30,428,294,396,32,501,43,466,30,370,472,32,568,427,566,293,397,32,503,43,564,369,473,32,426,292,398,32,505,43,562,525,368,474,32],
        [329,325,728,757,664,65,629,53,580,686,65,791,76,855,76,752,60,65,65,63,630,666,757,584,682,65,628,660,756,65,789,76,627,52,65,53,65,65,662,625,52,583,683,65,659,627,52,761],
        [65,730,63,581,685,65,786,76,657,849,71,823,789,76,851,71,818,73,853,71,76,76,65,65,65,65,65,53,65,32,334,32,633,52,664,52,752,62,65,32,41,43,32,326,725,63,728,755],
        [664,65,630,53,580,686,65,791,76,855,76,820,73,634,65,754,60,63,65,63,630,662,625,52,759,65,684,580,656,626,52,65,65,65,63,53,65,32,32,43,32,43,327,760,726,63,630,660],
        [756,65,582,627,52,65,65,53,65,63,32,43,32,32,330,727,63,630,583,395,53,467,30,659,756,65,682,624,53,65,63,53,53,65,32,10,173,10,759,60,470,30,726,60,425,374,328,292],
        [398,32,368,424,32,30,32,32,20,32,30,10,10,10,10,268,114,216,10,146,267,113,217,10,145,249,10,266,112,218,10,144,250,10,169,165,425,422,328,32,627,52,469,466,372,32,725,753],
        [60,333,295,395,32,375,32,496,43,681,62,754,60,683,62,721,62,787,76,851,71,583,630,65,790,76,853,71,332,294,396,32,376,32,497,43,759,666,65,634,65,755,684,65,60,65,659,686],
        [62,76,65,32,62,65,32,62,581,685,65,754,61,657,761,65,786,76,850,71,821,790,76,853,71,818,728,76,630,331,293,397,32,377,32,498,43,521,568,43,500,43,74,74,32,52,65,76],
        [76,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,721,62,787,76,851,71,583,790,76,853,71,817,74,632,52,854,71,661,375,52,755,65,62,371,755,62,65,52,65],
        [65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,723,63,657,761,65,371,52,62,65,65,32,374,725,753,60,628,65,758,330,292,398,32,368,499,43,684,62,788,76],
        [852,71,723,62,65,32,32,62,662,722,63,582,684,65,789,76,852,71,824,76,857,71,794,76,658,631,65,760,65,76,65,65,65,581,685,65,754,61,657,761,65,630,52,726,792,76,851,71],
        [76,65,65,65,32,294,396,32,501,43,465,30,721,63,470,334,32,378,32,633,52,658,759,65,730,62,65,52,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292],
        [398,32,505,43,562,524,368,474,32,723,63,561,329,324,727,757,665,65,628,53,581,685,65,791,76,854,76,632,65,753,60,65,65,63,630,757,754,660,65,627,53,581,685,65,61,65,582,684],
        [65,789,76,852,71,626,664,52,53,65,65,760,582,684,65,789,76,852,71,820,626,664,52,53,65,76,65,662,625,52,583,683,65,659,627,52,729,63,581,685,65,786,76,850,71,821,790,73],
        [853,71,818,73,76,76,65,65,65,65,65,32,628,52,581,685,65,333,32,665,52,753,724,60,61,65,65,43,32,41,43,32,43,43,32,32,724,63,465,30,428,294,396,32,501,43,466,30],
        [370,472,32,568,427,566,293,397,32,503,43,564,369,473,32,526,426,292,398,32,505,43,562,524,368,474,32,329,325,728,757,664,65,629,53,580,686,65,791,76,855,76,752,60,65,65,63,630],
        [666,757,584,682,65,628,660,756,65,789,76,852,71,627,52,65,53,65,65,662,625,52,583,683,65,659,627,52,761,65,730,63,581,685,65,786,76,850,71,821,791,73,853,71,819,73,76,76],
        [65,65,65,65,53,65,32,334,32,633,52,664,52,752,62,65,32,41,43,32,326,725,63,728,755,664,65,630,53,580,686,65,61,65,63,630,662,625,52,759,65,684,580,656,626,52,65,65],
        [65,63,53,65,32,41,32,43,32,43,327,760,726,63,630,660,756,65,582,627,52,65,65,53,65,63,32,43,32,32,330,727,63,630,583,395,53,467,30,659,756,65,682,624,53,65,63,53],
        [53,65,32,10,174,10,728,60,760,60,423,471,30,328,32,375,20,32,30,10,10,166,425,422,328,32,627,52,469,466,372,32,725,753,60,333,295,395,32,375,32,496,43,681,62,720,62,584],
        [629,65,682,65,785,76,850,71,787,76,852,71,754,60,683,62,789,76,332,294,396,32,376,32,497,43,721,62,583,630,65,853,71,790,76,854,71,759,666,65,634,65,755,580,686,65,60,65],
        [65,659,686,62,76,65,65,32,62,65,32,62,581,685,65,755,61,657,761,65,786,76,851,71,820,791,76,854,71,728,76,630,331,293,397,32,377,32,498,43,523,566,43,503,43,516,819,74],
        [76,74,74,32,52,65,76,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,721,62,787,76,852,71,583,790,76,854,71,817,74,632,52,855,71,661,375,52,755,65,62],
        [371,755,62,65,52,65,65,32,472,294,396,32,501,43,332,32,631,52,726,518,43,683,62,754,60,723,63,657,761,65,371,52,62,65,65,32,374,725,753,60,628,65,758,330,292,398,32,368],
        [499,43,684,62,788,76,853,71,723,62,65,32,32,62,662,722,63,582,684,65,789,76,853,71,825,76,858,71,794,76,71,65,65,581,685,65,755,61,657,761,65,630,52,726,792,76,851,71],
        [76,65,65,65,32,294,396,32,501,43,721,63,464,30,470,333,32,377,32,632,52,659,759,65,729,62,65,52,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292],
        [398,32,505,43,562,524,368,474,32,723,63,561,523,329,324,727,757,665,65,628,53,581,685,65,791,76,854,71,632,65,753,60,65,65,63,630,757,686,662,65,628,53,65,61,760,582,684,65],
        [789,76,853,71,820,626,664,52,53,65,76,65,662,625,52,583,683,65,659,627,52,729,63,581,685,65,786,76,851,71,820,792,73,854,71,819,73,76,76,65,65,65,65,65,32,628,52,581],
        [685,65,333,32,665,52,753,61,65,65,41,43,32,41,43,32,43,43,32,32,724,63,464,30,428,294,396,32,501,43,466,30,370,472,32,568,427,566,293,397,32,503,43,564,525,369,473,32],
        [426,292,398,32,505,43,562,368,474,32,524,329,325,728,757,664,65,629,53,580,686,65,791,76,855,76,752,60,65,65,63,630,666,757,584,682,65,628,660,756,65,789,76,853,71,627,52,65],
        [53,65,65,662,625,52,583,683,65,659,627,52,761,65,730,63,581,685,65,786,76,851,71,820,793,73,854,71,73,76,65,65,65,65,53,65,32,334,32,633,52,664,52,752,62,65,41,32],
        [43,32,326,725,63,728,755,664,65,630,53,580,686,65,61,65,63,630,662,625,52,759,65,684,580,656,626,52,65,65,65,63,53,65,32,32,41,43,32,43,327,760,726,63,630,660,756,65],
        [582,627,52,65,65,53,65,63,32,43,32,32,330,727,63,630,583,395,53,466,30,625,53,683,65,496,43,752,61,729,63,753,61,429,295,499,43,328,730,63,784,76,849,71,787,76,852,71],
        [471,378,32,666,53,762,63,65,371,659,755,65,63,53,32,32,32,63,53,65,32,10,10,10,167,848,71,425,422,328,32,627,52,469,466,372,32,725,752,60,334,296,394,32,374,32,628,65],
        [758,721,63,664,65,582,632,52,684,65,789,76,854,71,823,331,293,397,32,377,32,498,43,755,164,724,63,65,60,65,32,52,71,65,686,62,789,76,854,71,826,76,71,32,62,581,685,65],
        [756,61,657,761,65,788,76,854,71,818,793,76,728,76,630,331,293,397,32,377,32,498,43,521,568,43,499,43,74,74,32,52,65,76,65,65,294,396,32,501,43,332,32,631,52,726,518,43],
        [683,62,753,60,786,76,852,71,721,62,583,789,76,823,524,504,43,854,71,817,74,792,76,820,561,758,377,62,665,65,52,76,74,71,74,71,65,65,32,472,294,396,32,501,43,332,32,631],
        [52,726,518,43,683,62,753,60,722,63,789,76,854,71,582,823,524,504,43,817,74,758,666,65,377,62,52,76,74,71,65,65,32,374,725,752,60,628,65,758,330,292,398,32,368,499,43,684],
        [62,723,62,666,65,791,76,855,71,580,634,65,821,753,60,65,71,65,32,32,62,662,722,63,582,684,65,790,76,855,71,826,76,71,65,65,581,685,65,756,61,657,761,65,788,76,854,71],
        [818,793,76,630,52,726,76,65,76,65,65,32,294,396,32,501,43,721,63,469,376,32,466,562,43,424,331,32,630,52,726,756,663,65,585,52,65,62,65,565,43,165,292,398,32,505,43,568],
        [43,465,30,32,32,30,32,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292,398,32,505,43,562,523,368,474,32,723,63,561,329,324,727,757,665,65,628,53,581],
        [685,65,791,76,855,71,821,632,65,753,60,65,71,65,63,630,757,685,663,65,581,628,53,65,53,61,760,582,684,65,790,76,855,71,820,626,664,52,53,65,76,65,662,625,52,583,683,65],
        [659,786,76,852,71,790,76,822,855,71,819,73,794,76,858,71,684,626,52,65,76,71,65,65,65,65,32,628,52,581,685,65,333,32,665,52,753,61,65,65,43,32,41,43,32,43,43,32],
        [32,724,63,428,294,396,32,501,43,465,30,470,324,378,32,466,564,43,164,292,398,32,518,569,43,505,43,113,30,218,10,144,30,10,43,32,30,32,32,370,472,32,568,427,566,293,397,32],
        [503,43,564,525,369,473,32,426,292,398,32,505,43,562,523,368,474,32,329,325,728,757,664,65,629,53,580,686,65,791,76,855,71,821,756,61,63,71,65,63,630,666,757,685,663,65,580,629],
        [53,65,53,61,662,625,52,583,683,65,659,786,76,852,71,790,76,822,855,71,820,73,794,76,71,71,65,65,65,53,65,32,334,32,633,52,664,52,752,62,65,32,41,43,32,326,725,63],
        [728,755,664,65,630,53,580,686,65,61,65,63,630,662,625,52,759,65,684,580,656,626,52,65,65,65,63,53,65,32,32,41,43,32,43,327,760,726,63,630,660,756,65,582,627,52,65,65],
        [53,65,63,32,43,32,32,330,727,63,630,583,395,53,466,30,625,53,683,65,753,61,730,63,786,76,852,71,429,499,43,295,328,754,61,788,76,824,854,71,526,471,378,32,666,53,762,63],
        [65,371,659,755,65,63,53,32,74,71,32,32,63,53,65,32,10,10,10,170,849,71,425,422,328,32,627,52,469,466,372,32,725,628,65,757,722,63,664,65,582,684,65,789,76,821,855,71],
        [216,61,631,65,754,165,115,60,145,333,295,395,32,375,32,331,293,397,32,498,43,524,565,43,519,505,43,569,43,819,74,790,76,71,74,74,32,52,32,52,10,60,65,71,65,330,292,398],
        [32,378,32,685,62,789,76,821,850,71,76,71,32,62,581,685,65,757,61,657,789,76,821,855,71,761,65,793,76,817,729,76,630,331,293,397,32,377,32,498,43,520,568,43,74,74,32,52],
        [65,76,71,65,65,294,396,32,501,43,332,32,631,52,726,518,43,683,62,721,62,787,76,822,854,71,583,524,504,43,790,76,566,522,43,74,74,74,65,71,65,32,472,294,396,32,501,43],
        [332,32,631,52,726,518,43,683,62,721,62,787,76,822,854,71,583,524,504,43,790,76,566,818,74,758,375,62,659,65,52,76,74,74,65,71,65,32,374,725,628,65,757,330,292,398,32,368],
        [685,62,499,43,723,62,665,65,791,76,218,61,819,856,71,521,561,505,43,581,755,61,65,65,43,74,71,32,32,62,722,63,658,582,684,65,791,76,821,852,71,76,71,65,65,581,685,65],
        [757,61,657,789,76,821,855,71,761,65,793,76,817,729,76,630,52,65,76,71,65,65,32,294,396,32,501,43,721,63,469,376,32,466,562,43,424,331,32,630,52,726,756,663,65,585,52,65],
        [62,65,565,43,292,398,32,505,43,568,43,464,145,30,115,215,10,167,147,30,113,217,10,165,378,32,723,63,269,10,752,60,850,71,329,324,727,757,63,657,789,76,818,516,852,71,74,74],
        [71,65,630,758,685,664,65,627,52,65,61,662,627,53,581,685,65,790,76,818,516,851,71,74,74,71,65,65,65,32,628,52,581,685,65,788,76,819,518,856,71,74,74,71,65,10,10,10],
        [10,32,32,32,370,472,32,568,424,331,32,630,52,726,758,62,659,585,52,65,65,65,565,292,398,32,505,43,562,524,368,474,32,723,63,561,329,324,727,757,665,65,628,53,581,685,65,791],
        [76,218,61,819,856,71,73,71,65,63,630,757,685,663,65,581,628,53,65,53,61,784,76,851,71,817,73,788,76,821,856,71,793,73,521,819,73,214,144,164,113,250,10,270,10,71,10,10],
        [10,71,74,71,65,32,628,52,581,685,65,333,32,665,52,753,61,65,65,43,32,41,43,32,43,43,32,32,724,63,428,294,396,32,501,43,469,376,32,466,562,43,427,564,43,293,397,32],
        [503,43,566,43,465,169,377,32,426,292,398,32,505,43,568,43,144,30,116,214,10,146,30,166,114,216,10,147,30,113,217,10,165,269,10,464,148,30,112,753,60,218,10,249,10,164,270,10],
        [851,71,378,32,794,784,76,822,523,853,71,522,521,329,325,728,757,63,658,629,53,580,686,65,76,65,65,630,656,53,584,682,65,628,662,53,758,627,52,65,65,65,65,65,32,334,32,633],
        [52,656,762,65,62,65,43,74,74,71,71,10,10,32,10,10,10,10,10,32,326,144,30,116,166,214,10,146,30,114,216,10,147,30,113,217,10,165,269,10,148,30,112,753,60,218,10,249],
        [10,164,270,10,851,71,725,63,794,784,76,822,523,853,71,786,73,819,517,790,73,858,71,74,74,71,74,71,71,10,10,10,10,10,30,10,32,30,32,32,327,754,63,726,63,630,662,53],
        [758,582,627,52,65,65,65,65,32,32,370,472,32,568,427,566,293,397,32,503,43,564,525,369,473,32,426,292,398,32,505,43,562,368,474,32,524,329,325,728,757,664,65,629,53,580,686,65],
        [61,65,63,630,666,757,684,664,65,580,629,53,65,53,61,662,625,52,583,683,65,787,76,822,854,71,793,73,820,73,213,112,144,164,762,61,858,71,76,10,10,10,71,71,65,65,53,65],
        [32,334,32,633,52,664,52,752,62,65,41,32,43,32,326,725,63,728,755,664,65,630,53,580,686,65,61,65,63,630,662,625,52,759,65,684,580,656,626,52,65,65,65,63,53,65,32,32],
        [41,43,32,43,327,760,726,63,630,660,756,65,582,627,52,65,65,53,65,63,32,43,32,32,330,727,63,630,583,395,53,625,53,683,65,754,61,787,76,822,854,71,496,43,728,63,755,61],
        [467,663,53,65,63,71,53,65,32,10,10]])
    revert hh
    decide +kernel
  · have hh := replay (List.flatten [
        [341,338,244,21,361,358,264,21,617,614,520,54,661,658,564,54,821,818,724,76,429,782,427,726,76,496,74,522,54,852,758,76,566,54,173,780,679,171,425,498,74,915,84,599,54,946,81,918],
        [84,524,54,568,54,952,850,146,70,466,73,109,397,169,728,76,760,76,269,211,104,248,71,884,81,311,21,267,102,209,148,164,779,70,71,70,10,21,10,71,10,21,81,70,43,10,74,84],
        [73,70,76,74,70,74,73,74,73,678,780,76,885,87,851,71,754,501,74,602,54,526,54,74,76,76,848,71,824,678,780,76,885,87,853,71,754,524,498,393,600,54,568,54,855,76,74,43],
        [54,74,76,76,726,854,680,778,76,267,209,71,21,71,76,758,105,171,149,168,753,60,679,779,76,723,427,167,754,60,426,678,780,76,881,87,722,390,63,425,855,76,469,396,421,393,63,601],
        [53,467,394,464,757,63,858,76,676,721,63,76,63,63,53,63,63,53,395,421,497,43,523,54,915,84,886,87,950,567,54,268,210,312,21,248,21,946,81,918,84,890,87,920,499,392,474,63],
        [526,43,74,43,84,87,21,81,87,63,43,63,76,76,63,60,63,76,76,60,393,427,469,424,721,63,679,779,76,755,166,752,60,724,421,856,76,722,63,677,781,76,882,87,150,60,165,753],
        [60,390,63,598,53,826,76,858,76,420,723,63,76,63,60,76,63,76,60,76,76,63,885,947,81,914,84,87,917,946,82,499,524,600,54,568,54,389,424,497,43,949,889,84,915,84,210,267],
        [165,100,313,21,249,21,150,523,54,84,10,10,10,81,81,84,43,43,84,84,947,81,781,723,424,755,168,680,855,76,886,87,951,268,210,101,312,21,248,21,152,165,209,10,267,21,81,10],
        [10,10,21,81,779,678,721,472,63,422,753,152,60,166,857,76,888,87,825,76,211,104,165,248,312,21,268,21,209,61,247,21,954,81,314,21,336,356,270,21,71,21,21,266,10,103,153,60],
        [270,310,21,102,208,10,311,21,499,392,421,524,600,54,568,54,388,498,43,54,43,919,84,568,600,54,497,64,567,54,922,84,602,54,612,526,54,74,54,497,74,922,84,598,54,525,389,601],
        [54,613,657,569,54,473,63,778,677,720,420,752,154,60,164,474,63,826,76,858,76,889,84,676,100,60,268,10,953,81,209,10,312,21,388,63,498,43,84,388,777,76,269,101,209,10,313,21],
        [337,249,21,357,267,21,953,81,100,498,74,84,60,21,21,10,71,63,60,63,63,76,76,74,54,54,43,84,63,43,525,54,84,10,71,10,60,10,249,21,269,21,81,60,76,63,76,76],
        [87,76,60,76,63,76,87,63,524,467,498,43,54,43,913,84,944,81,915,84,883,87,946,81,917,84,886,87,781,723,755,168,680,430,855,76,947,81,918,84,780,679,722,429,754,150,60,167],
        [856,76,887,87,568,423,498,43,54,43,497,74,598,54,920,84,570,426,500,467,422,394,63,53,63,43,54,43,474,427,469,423,395,468,63,500,43,949,266,208,10,21,81,84,53,63,421,395],
        [500,43,949,266,208,10,21,81,84,43,43,63,43,60,76,63,76,76,87,63,76,60,76,76,87,60,248,167,210,10,21,10,250,212,147,167,313,20,107,267,10,946,81,753,60,679,779,76],
        [884,87,858,71,210,71,268,21,71,76,20,10,10,21,154,268,147,210,10,21,10,781,723,755,172,209,71,948,81,915,84,886,87,952,81,310,21,680,430,855,76,780,679,722,429,754,171,856],
        [76,887,87,393,470,63,423,149,167,107,148,60,212,10,917,522,496,43,54,84,81,20,60,165,107,212,10,917,522,496,43,54,84,81,10,10,63,524,467,422,602,53,394,63,53,63,43,919],
        [84,211,147,166,106,60,20,60,10,81,60,76,63,76,76,87,63,76,60,76,76,71,10,76,76,498,600,54,524,54,820,74,397,913,84,848,71,944,81,881,87,660,567,54,915,84,946,81],
        [917,84,884,87,821,74,947,81,918,84,824,851,721,761,76,64,76,74,726,430,782,724,758,854,76,778,752,677,171,720,424,469,63,391,474,63,420,858,76,887,87,525,388,570,54,497,43,54],
        [43,74,63,43,63,76,60,76,76,74,64,76,87,63,76,496,395,602,54,612,526,54,824,74,726,678,428,561,41,569,54,754,850,76,74,64,63,64,76,54,43,54,43,54,664,498,600,54],
        [524,54,820,74,397,913,84,848,71,944,81,881,87,663,497,396,601,54,613,525,54,822,74,726,429,680,560,41,916,84,947,81,884,87,496,824,74,395,602,54,612,526,54,779,721,752,570,64],
        [850,76,74,64,76,74,54,43,54,64,63,76,54,43,54,563,248,41,269,211,107,852,71,311,21,267,105,209,148,103,313,21,561,41,394,916,84,947,81,886,87,496,425,170,824,74,726,759],
        [64,676,782,76,87,76,76,40,43,54,43,10,10,21,10,41,10,21,41,54,43,54,566,821,818,724,76,429,782,427,726,76,496,74,522,54,854,74,756,564,780,679,425,498,74,915,84,599],
        [54,946,81,524,54,247,41,561,42,858,74,919,84,499,74,54,73,76,74,54,76,73,74,73,678,780,76,885,87,851,71,754,856,76,952,173,525,499,395,562,599,54,522,392,466,43,496,472],
        [43,425,723,64,727,76,389,602,54,560,246,41,666,54,820,74,949,915,84,210,266,103,147,166,314,21,250,21,888,81,946,81,919,87,208,61,21,60,60,10,61,81,87,54,43,73,54,43],
        [74,74,43,54,74,60,87,76,76,848,71,824,678,780,76,885,87,853,71,754,856,76,952,173,913,84,949,269,211,107,168,311,21,247,21,915,84,888,81,946,81,267,105,209,148,726,60,727],
        [76,61,10,21,10,81,60,10,21,81,87,60,87,76,76,726,854,680,778,76,267,209,71,21,71,76,758,105,171,149,168,753,60,679,779,76,723,427,167,754,60,426,678,780,76,881,87,722],
        [390,63,425,855,76,469,395,420,465,393,63,500,43,526,54,921,84,952,84,87,63,63,43,396,422,598,53,395,471,63,394,599,53,421,720,63,756,165,857,76,472,63,496,64,522,54,564,498],
        [64,915,84,886,87,950,919,84,267,209,313,21,249,21,948,81,87,21,81,87,54,60,76,63,53,53,63,53,63,76,76,63,60,63,76,76,60,393,427,469,424,721,63,679,779,76,755,166],
        [752,60,724,421,856,76,722,63,677,781,76,882,87,150,60,165,753,60,390,63,497,43,523,54,915,84,948,889,81,209,266,10,81,81,87,60,76,63,76,60,76,76,63,885,947,81,914,84],
        [87,917,946,82,912,85,951,498,523,601,54,561,888,84,914,84,245,41,392,497,391,470,43,665,54,681,720,64,778,76,756,168,680,426,721,64,167,752,60,678,780,76,724,423,856,76,677,270],
        [212,310,21,104,246,21,268,102,209,10,314,21,250,21,267,21,950,81,210,71,21,10,71,10,21,71,64,63,76,76,60,63,64,60,76,64,43,54,43,54,84,84,914,85,781,723,424,755],
        [168,680,855,76,886,87,211,104,167,248,312,21,268,21,524,498,600,54,562,41,54,54,41,270,310,21,103,499,679,524,600,54,562,498,677,496,64,522,54,722,64,780,76,890,87,152,60,754],
        [64,76,64,54,54,562,266,314,21,100,210,10,21,10,41,84,64,525,54,84,10,71,60,10,249,21,269,21,312,21,889,81,954,81,337,357,526,500,598,54,564,525,499,678,599,54,612,916],
        [85,81,85,64,54,41,54,54,41,21,21,76,60,76,63,76,87,947,81,781,723,424,755,168,680,855,76,886,87,951,268,210,101,312,21,248,21,152,165,209,10,267,21,81,10,10,10,21],
        [81,779,678,721,472,63,422,753,152,60,166,857,76,888,87,496,64,522,54,564,498,64,599,54,524,54,247,41,561,42,499,64,54,54,60,76,63,76,76,87,76,60,76,63,76,87,63,524],
        [471,43,498,43,54,913,84,944,81,881,87,526,500,423,471,43,601,53,395,563,248,41,269,211,102,311,21,169,267,209,10,21,41,10,10,21,41,43,53,43,54,246,41,269,211,102,311,21],
        [169,561,41,425,918,84,948,81,887,87,499,473,43,601,53,677,395,421,563,41,43,43,43,64,54,43,10,10,21,41,60,248,167,210,10,21,10,250,212,147,167,313,20,107,267,10,946,81],
        [753,60,679,779,76,884,87,858,71,210,71,268,21,71,76,20,10,10,21,154,268,147,210,10,21,10,781,723,755,172,209,71,948,81,883,87,310,21,680,913,85,950,81,885,87,430,855,76],
        [914,85,951,81,886,87,393,424,467,63,149,168,108,165,313,20,753,60,677,779,76,917,212,71,889,87,336,356,270,21,71,21,21,87,76,60,20,60,165,107,212,10,917,313,21,336,356,270],
        [21,81,21,21,81,10,10,63,524,471,43,498,43,54,562,41,423,498,43,54,43,63,76,60,76,76,71,10,76,76,54,498,600,54,397,661,568,54,658,616,523,54,819,74,912,84,823,851],
        [761,76,169,724,64,677,781,76,71,76,70,74,726,430,848,71,854,680,778,76,267,209,71,21,71,76,758,781,723,427,755,680,174,526,395,425,497,825,74,394,601,54,657,569,54,424,679,780],
        [856,76,778,720,472,63,388,420,752,171,525,43,74,60,63,43,43,76,74,74,64,63,54,43,54,63,43,74,60,64,76,63,76,74,76,63,76,496,395,602,54,656,309,208,250,21,270,21],
        [818,856,71,74,71,21,52,54,43,54,54,562,664,54,616,523,54,819,74,247,41,309,42,912,84,823,855,74,753,724,64,677,781,76,74,76,76,726,850,71,430,855,678,780,76,886,87,265],
        [208,71,21,71,76,758,678,721,64,779,76,755,171,882,87,723,64,169,781,76,269,211,107,166,311,21,525,394,427,249,41,496,64,54,63,43,41,60,10,21,71,60,60,76,64,76,63,76],
        [496,395,602,54,560,525,516,666,54,420,43,464,43,821,818,852,74,724,76,427,472,43,390,423,779,73,855,74,758,388,474,43,781,73,75,43,76,73,43,73,678,780,76,885,87,851,71,754],
        [856,76,915,85,946,81,918,85,888,87,952,173,269,211,107,168,311,21,247,21,948,81,920,85,430,468,43,426,389,472,43,720,63,727,76,150,209,61,267,21,81,60,43,73,73,60,10,21],
        [81,60,87,76,76,848,71,824,678,780,76,885,87,853,71,754,915,85,948,209,266,102,166,147,728,60,314,21,250,21,61,10,60,10,81,81,87,76,76,726,428,471,43,391,427,390,472,43],
        [854,680,778,76,267,209,71,21,71,76,758,105,171,149,168,753,60,679,424,722,63,782,76,754,60,76,63,76,60,885,947,81,914,85,87,915,85,946,81,918,85,781,723,424,755,168,388,474],
        [43,680,423,720,63,678,778,76,888,87,856,76,167,754,151,60,166,947,81,919,85,952,269,211,311,21,247,21,101,209,10,267,21,81,10,21,81,87,60,63,60,76,63,76,43,60,76,63],
        [76,87,60,248,167,210,10,21,10,250,212,147,167,313,20,107,267,10,946,81,753,60,679,424,722,63,782,76,71,63,76,20,10,10,21,154,268,147,210,10,21,10,781,723,424,755,172,388],
        [474,43,209,71,948,81,915,85,886,87,952,81,920,85,210,146,166,314,20,106,676,777,858,71,890,81,722,60,76,71,60,20,10,10,81,43,60,76,63,76,71,10,76,43,63,43,63,76],
        [54,41,54,43,54,54,43,54,656,52,620,498,600,54,397,662,517,569,54,658,312,248,21,268,21,211,851,71,945,81,110,357,497,396,601,54,618,54,310,209,824,108,336,52,21,10,71,21],
        [52,43,54,52,10,21,52,54,54,562,664,54,619,497,396,601,54,561,526,518,665,54,821,818,724,76,850,74,429,467,43,425,390,472,43,855,678,780,76,74,76,758,779,73,422,781,727,76],
        [755,420,817,73,677,883,87,915,85,946,81,918,85,886,87,729,76,753,172,857,76,388,473,43,208,61,246,21,949,81,266,21,210,61,311,21,952,81,921,85,889,87,248,21,268,21,81,73],
        [60,76,76,73,76,75,73,76,43,73,73,678,780,76,885,87,916,85,851,71,754,856,76,947,81,889,87,920,85,952,173,269,211,107,168,311,21,247,21,268,106,210,105,312,21,248,21,152],
        [167,948,81,921,85,782,729,76,148,265,103,208,61,21,10,61,60,87,60,10,10,21,10,81,60,10,21,81,60,87,76,76,848,71,824,678,780,76,885,87,853,71,754,916,85,948,208,265],
        [101,146,728,60,166,314,21,250,21,61,60,10,10,81,81,87,76,76,726,429,467,43,393,427,470,43,391,854,680,778,76,267,209,71,21,71,76,758,105,171,149,168,753,60,679,424,779,76],
        [723,421,473,43,389,721,63,755,60,76,43,63,76,63,76,60,885,947,81,914,85,87,916,85,947,81,919,85,780,722,423,754,167,473,43,679,389,856,76,887,87,150,60,422,920,85,951,268],
        [210,101,312,21,248,21,152,164,267,10,81,10,10,10,21,81,778,677,720,420,752,153,60,165,826,76,858,76,889,87,922,85,474,63,618,496,388,516,43,560,64,43,43,54,85,60,63,63],
        [76,76,87,63,43,76,60,76,63,76,87,60,248,167,210,10,21,10,250,212,147,167,313,20,107,267,10,946,81,914,85,884,87,918,85,951,81,779,721,422,753,60,76,63,76,87,20,10],
        [10,21,154,268,147,210,10,21,10,781,723,424,755,172,389,472,43,209,71,948,81,916,85,886,87,952,81,921,85,210,146,166,314,20,106,676,777,858,71,890,81,722,60,76,71,60,20,10],
        [10,81,43,60,76,63,76,71,10,76,43,63,43,63,76,54,41,54,43,54,519,912,85,821,818,724,76,429,394,853,779,761,76,424,471,43,729,76,390,171,678,849,150,70,107,167,516,209],
        [71,247,21,267,21,948,81,918,85,952,81,884,883,86,81,85,74,70,10,76,76,70,43,73,74,780,754,425,470,43,389,420,728,76,679,856,76,779,73,75,76,73,73,73,76,75,43,73],
        [678,780,76,885,87,918,85,851,71,754,856,76,947,81,951,889,87,922,85,268,210,105,167,312,21,248,21,152,948,81,85,10,60,10,21,81,85,76,76,848,71,824,678,780,76,886,87,919],
        [85,853,71,754,948,208,265,101,146,728,60,166,314,21,250,21,61,60,10,10,81,81,87,76,76,726,430,395,428,466,43,393,427,468,43,392,854,680,778,76,267,209,71,21,71,76,758,105],
        [171,149,168,753,60,679,779,76,723,422,471,43,882,87,916,85,947,81,889,87,948,208,265,314,21,250,21,922,85,81,81,81,85,63,76,76,60,885,948,81,914,85,87,918,85,947,81,951],
        [268,210,166,101,312,21,248,21,152,921,85,888,81,948,81,85,10,10,10,21,81,85,60,248,167,210,10,21,10,250,212,147,167,313,20,107,267,10,947,81,917,85,886,87,922,85,950,81],
        [85,20,10,10,21,154,268,147,210,10,21,10,947,81,917,85,886,81,922,85,953,81,85,10,76,43,63,43,63,43,63,76,54,54,43,54,522,658,52,913,85,944,81,915,85,946,81,917],
        [85,947,81,663,498,600,54,518,888,397,949,81,270,212,109,310,21,246,21,269,108,211,107,311,21,247,21,659,52,886,951,81,497,396,601,54,517,621,54,884,854,919,85,822,267,105,209,148],
        [171,103,313,21,249,21,849,71,727,76,754,61,758,76,676,883,86,779,76,816,74,87,86,10,70,10,21,10,81,87,87,85,54,43,54,85,10,21,10,81,10,21,81,43,85,54,54,566],
        [918,85,821,818,724,76,429,398,853,850,756,76,173,881,86,920,85,782,171,427,396,726,76,758,76,208,71,246,21,266,21,951,81,883,86,85,43,73,70,71,70,425,678,780,76,602,75,885],
        [87,948,208,250,71,81,81,85,76,73,780,754,425,728,76,395,599,75,886,679,856,76,472,950,81,884,87,85,73,76,85,43,73,76,75,43,73,678,780,76,885,87,949,266,208,101,146,854],
        [71,754,728,60,166,314,21,250,21,61,60,76,10,10,21,81,85,76,883,87,950,887,81,598,516,560,497,267,209,103,148,853,71,313,21,249,21,922,85,396,666,54,622,54,85,43,10,10],
        [21,81,54,54,54,85,85,54,54,210,312,21,248,21,109,360,267,21,851,71,944,81,617,614,520,54,661,658,564,54,821,781,727,76,755,61,76,74,856,71,758,174,782,724,756,172,681,270],
        [107,170,209,106,313,21,337,249,21,169,680,781,823,76,779,721,428,753,151,60,100,164,269,10,71,10,10,76,63,76,71,71,61,60,21,10,21,60,10,71,61,60,76,76,71,60,76,498],
        [600,54,524,54,564,41,824,74,857,71,726,758,779,721,753,169,147,60,104,151,60,678,165,915,84,949,81,886,87,919,84,567,54,428,102,397,467,63,392,421,472,63,390,153,60,269,100,209],
        [10,21,10,71,43,63,43,43,10,63,60,64,10,60,76,76,71,76,76,54,664,498,600,54,524,54,564,41,824,74,570,54,857,71,777,720,752,168,149,60,103,676,154,60,164,427,915,84],
        [949,81,886,84,919,84,397,469,63,391,420,474,63,389,496,43,54,43,63,43,43,63,60,76,10,60,76,76,74,54,566,821,818,724,76,753,61,679,779,76,856,74,758,499,74,525,54,74],
        [76,76,754,725,858,76,676,782,76,888,87,947,922,82,81,87,76,61,76,856,71,758,174,782,724,756,172,681,270,107,170,209,106,313,21,337,249,21,169,680,781,823,76,779,721,428,753,151],
        [60,100,164,269,10,71,10,10,76,63,76,71,71,61,60,21,10,21,60,10,71,61,60,76,76,71,60,76,54,498,600,54,658,52,562,664,54,523,516,397,496,395,602,54,616,54,560,666],
        [54,420,43,464,43,821,430,468,43,427,390,472,43,818,724,76,424,388,474,43,753,61,679,779,76,855,74,758,727,76,882,87,914,85,948,81,886,87,919,85,951,81,677,755,61,781,73,75],
        [61,76,76,43,73,754,725,858,76,676,782,76,888,87,947,922,82,81,87,76,61,76,43,73,73,856,71,758,174,782,724,426,472,43,389,756,172,681,425,473,43,270,107,170,209,106,313,21],
        [337,249,21,169,680,424,388,474,43,720,63,778,76,824,884,87,916,85,950,81,889,87,676,752,153,60,100,60,10,76,76,71,43,63,61,60,21,10,21,60,10,71,63,61,60,76,43,63],
        [76,71,60,76,54,43,54,43,54,41,54,54,659,52,912,85,946,81,914,85,948,81,882,87,918,85,951,81,884,81,621,563,663,54,499,524,520,599,54,920,85,886,81,619,497,396,601,54],
        [518,561,665,54,921,85,821,818,724,76,753,61,679,779,76,854,71,758,727,76,677,755,61,429,467,43,424,389,472,43,422,781,76,75,73,43,73,73,61,76,76,754,725,858,76,676,782,76],
        [87,76,61,76,856,71,758,779,721,424,472,43,389,753,169,147,60,104,151,60,678,165,825,76,421,889,87,102,153,60,269,100,209,10,21,10,71,10,63,60,76,10,60,76,43,63,76,87],
        [76,54,54,43,54,85,54,41,54,54,85,208,107,314,21,336,250,21,657,52,154,265,260,164,10,617,614,520,54,562,42,499,599,54,523,54,818,74,564,42,659,52,497,396,601,54,525,54],
        [822,74,726,850,71,779,753,152,60,174,10,60,76,74,76,43,54,54,498,600,54,662,52,562,520,516,666,54,397,496,395,602,54,616,54,560,420,43,464,43,821,818,852,74,724,76,427,472],
        [43,390,423,779,73,855,74,758,172,147,103,388,474,43,781,73,75,43,10,10,60,76,73,43,73,678,780,76,885,87,947,82,918,85,849,71,887,87,430,468,43,393,429,392,469,43,720,63],
        [727,76,948,82,919,85,854,762,76,850,168,144,100,730,76,781,76,71,10,10,70,76,754,168,144,100,426,389,472,43,729,60,166,856,76,952,889,87,752,60,425,473,43,677,781,76,922,87],
        [949,819,423,858,87,388,474,43,422,782,676,165,753,60,76,60,76,75,73,43,73,87,87,76,73,87,60,43,73,10,10,60,76,43,73,43,73,76,849,71,824,678,780,76,885,87,947,82],
        [918,85,889,87,851,71,754,168,144,100,729,60,858,76,948,82,87,10,10,60,76,76,726,428,471,43,391,427,390,472,43,850,71,855,678,780,76,885,87,722,753,152,60,174,10,60,63,76],
        [76,758,171,146,102,168,754,60,678,423,723,63,76,63,76,60,10,10,60,76,43,63,43,63,76,54,43,54,43,54,42,54,54,662,52,566,620,498,600,54,562,520,397,664,52,519,821,818],
        [724,76,429,394,853,779,761,76,170,146,101,424,471,43,729,76,390,166,851,70,76,70,43,73,10,10,70,74,781,755,169,145,101,426,469,43,421,390,727,76,471,43,778,73,680,167,855,76],
        [817,73,677,882,87,914,85,729,76,753,165,857,76,945,82,916,85,884,87,947,82,919,85,886,87,100,144,676,60,780,76,75,10,10,60,76,76,60,76,43,73,73,10,10,60,76,75,43],
        [73,678,780,76,885,87,916,85,947,82,919,85,849,71,887,87,948,82,920,85,854,730,76,762,76,850,168,144,100,781,76,71,10,10,70,76,754,168,144,100,729,60,166,856,76,952,889,87],
        [752,60,677,781,76,949,922,82,819,75,87,87,76,87,60,10,10,60,76,76,849,71,824,678,780,76,885,87,916,85,947,82,889,87,920,85,851,71,754,168,144,100,729,60,858,76,948,82],
        [87,10,10,60,76,76,726,430,395,428,466,43,393,427,468,43,392,850,71,855,678,780,76,885,87,916,85,722,755,168,144,60,10,60,63,76,76,758,171,146,102,168,754,60,678,780,76,722],
        [420,474,63,165,757,60,63,60,63,76,76,60,10,10,60,76,43,63,43,63,43,63,76,54,43,42,54,54,522,913,85,663,52,821,818,724,76,429,398,853,174,150,170,101,146,169,145,848],
        [70,427,396,680,778,76,519,497,74,563,598,54,726,76,881,87,916,85,664,52,752,60,757,76,944,82,917,85,469,392,423,390,499,43,517,561,42,54,42,43,73,43,950,885,87,920,82,947],
        [82,886,602,85,779,762,76,423,676,730,76,849,70,76,76,73,87,85,883,921,85,758,676,782,76,87,76,86,85,54,74,76,43,73,10,70,10,10,70,10,70,780,754,168,144,100,425,728],
        [76,395,679,599,75,856,76,472,393,166,496,43,520,564,392,497,43,664,52,519,563,729,60,752,60,677,778,76,602,75,665,52,779,470,816,75,76,73,75,76,54,54,43,54,54,60,43,73],
        [61,43,73,10,10,60,76,75,43,73,678,780,76,885,87,919,85,949,947,82,889,87,598,848,71,75,85,85,76,849,71,880,87,915,85,882,87,945,82,919,85,885,87,949,921,82,947,82],
        [621,499,599,54,886,87,85,54,85,85,54,54,21,269,21,855,71,820,724,76,758,61,76,71,10,21,10,21,10,21,364,210,312,21,248,21,109,363,209,108,313,21,337,657,52,249,21,362],
        [208,107,314,21,336,250,21,154,658,52,265,261,617,614,520,54,563,42,498,600,54,524,54,820,74,565,42,397,660,52,496,395,602,54,612,526,54,850,778,720,752,76,64,76,71,74,54,43],
        [54,43,54,562,519,666,54,496,602,54,395,516,616,54,560,420,43,464,43,821,818,852,74,724,76,427,472,43,390,423,779,73,855,74,758,172,147,103,388,474,43,781,73,75,43,10,10,60],
        [76,73,43,73,678,780,76,885,87,948,82,919,85,849,71,887,87,430,468,43,393,429,392,469,43,720,63,727,76,949,82,920,85,854,762,76,850,168,144,100,730,76,781,76,71,10,10,70],
        [76,754,168,144,100,426,389,472,43,890,87,166,856,76,952,781,423,730,76,474,43,676,819,421,752,60,76,73,76,76,73,87,87,60,43,73,10,10,60,76,43,73,43,73,76,849,71,824],
        [678,780,76,885,87,948,82,919,85,852,720,762,76,421,474,43,63,63,76,87,76,726,428,471,43,391,427,390,472,43,850,71,855,678,780,76,885,87,948,82,919,85,954,87,890,87,722,753],
        [166,144,60,10,60,63,76,76,758,171,146,102,168,100,144,753,60,679,424,722,63,782,76,754,60,76,63,76,10,10,60,10,10,60,76,43,63,43,63,76,54,54,43,54,42,54,663,52],
        [566,620,498,600,54,562,519,397,665,52,821,818,724,76,429,394,853,779,761,76,170,146,101,424,471,43,729,76,390,166,678,849,70,76,76,70,43,73,10,10,70,74,781,755,169,145,101,426],
        [469,43,421,390,727,76,471,43,778,73,680,167,855,76,817,73,677,882,87,946,82,917,85,885,87,729,76,753,165,857,76,948,82,920,85,100,144,389,779,73,602,75,887,87,420,780,472,518],
        [43,496,43,42,73,75,73,73,10,10,60,76,76,60,76,43,73,73,10,10,60,76,75,43,73,678,780,76,885,87,948,82,920,85,849,71,887,87,949,82,619,497,396,601,54,518,561,921],
        [85,854,730,76,762,76,850,168,144,100,781,76,71,10,10,70,76,754,168,144,100,728,60,890,87,166,856,76,952,781,429,467,43,425,390,472,43,423,676,819,421,730,76,752,60,76,73,76],
        [76,73,43,73,73,87,87,60,10,10,60,76,54,54,43,54,85,76,849,71,824,678,780,76,885,87,948,82,920,85,852,720,762,76,424,471,43,63,63,76,87,76,726,430,395,428,466,43],
        [393,427,468,43,392,850,71,855,678,780,76,885,87,948,82,920,85,87,76,758,171,146,102,168,100,144,753,60,679,779,76,723,422,471,43,390,166,755,60,722,63,76,60,43,63,76,76,10],
        [10,60,10,10,60,76,43,63,43,63,43,63,76,43,42,54,54,522,913,85,664,52,821,818,724,76,429,398,853,174,150,170,101,146,169,145,850,756,76,780,70,72,425,678,780,76,602,75],
        [885,87,948,82,85,76,73,10,70,10,10,70,10,70,780,754,168,144,100,425,728,76,395,679,599,75,856,76,472,393,166,496,43,520,564,392,497,43,519,665,52,563,501,518,391,779,470,390],
        [498,43,561,42,602,54,499,469,43,424,43,73,54,43,73,75,43,42,42,54,42,43,54,54,60,43,73,61,43,73,10,10,60,76,75,43,73,678,780,76,885,87,919,85,949,886,858,87],
        [75,82,85,76,849,71,880,87,915,85,882,87,946,82,920,85,952,886,87,949,82,85,85,54,54,21,270,21,818,856,71,724,76,759,61,76,71,10,21,10,21,262,658,52,617,614,520,54],
        [563,42,498,600,54,524,54,820,74,566,42,662,397,660,52,569,54,496,854,395,602,54,612,526,54,824,74,726,754,169,146,102,681,60,64,10,10,60,64,76,54,43,74,54,43,54,54,562],
        [519,666,54,496,602,54,395,516,616,54,560,420,43,464,43,821,818,852,74,724,76,427,472,43,390,423,779,73,855,74,758,388,474,43,173,151,105,171,148,103,781,73,75,10,10,60,10,10],
        [60,43,76,73,43,73,678,780,76,885,87,949,82,919,85,849,71,887,87,430,468,43,393,429,392,469,43,720,63,727,76,950,82,920,85,854,762,76,850,169,146,102,730,76,167,819,72,71],
        [70,10,10,70,76,754,169,146,102,166,426,389,472,43,890,87,856,76,952,781,423,730,76,474,43,676,819,421,752,144,164,858,76,922,87,101,388,100,60,208,10,260,10,21,43,10,60,60],
        [76,73,76,76,73,87,87,43,73,60,10,10,60,76,43,73,43,73,76,849,71,824,678,780,76,885,87,949,82,919,85,852,720,762,76,421,474,43,63,63,76,87,76,726,428,471,43,391],
        [427,390,472,43,850,71,855,678,780,76,885,87,949,82,919,85,890,87,954,87,722,753,168,146,60,10,60,63,76,76,758,173,151,169,102,146,753,60,679,424,722,63,782,76,754,60,76,63],
        [76,10,10,60,10,60,76,43,63,43,63,76,54,54,43,54,42,54,664,52,566,524,522,821,818,724,76,429,398,853,782,758,76,427,396,726,76,174,106,681,852,173,151,169,146,102,167,101],
        [145,848,70,679,778,76,519,497,74,563,598,54,619,54,881,87,915,85,946,82,918,85,501,517,395,665,52,781,425,728,76,760,76,394,166,849,70,677,424,393,498,74,560,42,601,54,621,54],
        [52,43,73,76,70,43,73,72,43,74,42,54,74,76,10,10,70,10,10,70,10,70,76,76,10,70,43,73,72,781,755,170,147,102,426,395,727,76,168,598,75,680,855,76,101,146,665,52],
        [167,145,469,392,497,43,519,563,619,54,501,390,518,498,43,517,560,42,601,54,621,54,52,42,42,43,42,54,54,43,390,421,778,73,600,75,621,499,563,520,816,73,678,881,87,946,82,916],
        [85,884,87,949,82,920,85,886,87,728,76,754,166,856,76,780,472,497,43,517,388,561,619,54,950,82,85,43,43,54,73,75,60,76,76,42,54,54,52,73,73,10,60,10,10,76,60,43],
        [73,10,10,60,76,75,43,73,678,780,76,885,87,949,82,920,85,620,498,600,54,562,519,397,849,71,887,87,665,52,950,82,619,497,396,601,54,518,561,921,85,854,730,76,762,76,850,169],
        [146,102,167,819,72,71,70,10,10,70,76,754,169,146,102,728,60,166,890,87,856,76,952,781,429,467,43,425,390,472,43,423,676,819,421,730,76,752,144,164,858,76,101,389,473,43,100,60],
        [208,10,260,10,21,43,10,60,60,76,73,76,76,73,43,73,73,87,87,60,10,10,60,76,54,54,43,54,85,43,42,54,54,85,76,849,71,824,678,780,76,885,87,949,82,920,85,852],
        [720,762,76,427,171,148,103,889,87,396,467,392,420,464,620,498,521,43,54,54,85,63,63,43,63,43,10,10,70,63,76,87,76,726,850,71,855,678,780,76,885,87,949,82,920,85,87,76],
        [758,173,151,169,102,146,753,60,679,779,76,723,427,396,166,424,755,60,422,677,781,76,882,87,947,82,918,85,87,76,63,63,60,43,63,76,76,10,10,60,10,60,76,76,54,42,54,21],
        [21,10,21,263,657,52,944,82,617,614,520,54,563,42,499,599,54,523,54,566,42,662,818,74,914,84,659,52,497,396,601,54,525,54,853,822,74,726,757,676,782,76,887,87,951,82,921,84],
        [720,423,471,63,389,752,168,147,60,10,60,63,43,63,76,76,64,76,74,43,54,54,54,662,52,562,519,496,602,54,395,666,54,516,616,54,560,420,43,464,43,821,818,852,74,724,76,427],
        [472,43,390,423,779,73,855,74,758,882,87,948,82,917,85,886,87,951,82,920,85,388,474,43,781,73,75,43,76,73,43,73,678,780,76,885,87,950,82,919,85,850,72,754,856,76,170,103],
        [149,727,60,890,87,166,922,87,952,147,336,314,42,82,82,10,87,60,10,10,60,76,76,848,71,824,678,780,76,886,87,951,82,920,85,852,721,761,76,422,474,43,63,63,76,87,76,726],
        [428,471,43,391,427,390,472,43,849,71,854,679,779,76,883,87,949,82,918,85,888,87,723,755,171,104,150,164,148,60,10,60,10,10,60,63,76,76,758,174,107,172,152,169,103,148,753,60],
        [679,424,722,63,782,76,885,87,950,82,912,82,87,63,76,10,10,60,10,60,10,60,76,43,63,43,63,76,54,54,43,54,42,54,664,52,566,523,522,912,85,821,818,724,76,429,398,853],
        [781,759,76,426,395,727,76,173,106,680,851,171,150,167,102,147,165,849,70,677,779,76,517,499,74,561,600,54,619,54,52,54,74,76,70,10,10,70,10,70,76,76,10,70,43,73,72,781],
        [755,171,104,150,168,147,426,395,727,76,102,598,75,621,499,392,563,520,680,855,76,665,52,599,54,620,498,469,43,421,390,471,43,779,73,882,87,948,82,918,85,886,87,951,82,921,85,817],
        [73,677,889,87,601,75,729,76,753,165,145,857,76,618,517,560,496,474,43,388,336,52,261,209,101,249,10,313,21,666,52,602,54,780,73,75,10,21,21,43,54,54,54,85,60,60,76,76],
        [43,73,54,52,76,42,54,43,54,52,10,43,73,10,60,10,10,60,76,75,43,73,678,780,76,885,87,950,82,920,85,850,72,754,856,76,170,103,149,727,60,890,87,166,600,75,619,497],
        [561,518,396,952,147,666,52,336,52,82,10,87,43,54,54,54,52,60,10,10,60,76,76,848,71,880,87,946,82,915,85,883,87,949,82,919,85,621,499,599,54,563,520,398,620,665,52,498],
        [397,600,54,619,518,561,336,52,261,209,108,313,21,249,21,666,52,497,396,601,54,849,71,885,87,951,82,921,85,782,724,427,470,43,391,425,472,43,390,681,822,76,854,760,76,420,679,63],
        [76,63,756,171,148,103,165,145,754,60,677,421,780,76,87,63,76,10,60,10,10,60,76,76,43,63,43,63,76,87,43,54,10,21,21,54,54,52,43,54,52,43,42,54,54,85,54,42],
        [54,21,10,21,266,620,658,52,945,82,616,520,54,564,42,498,600,54,524,54,820,74,916,84,883,87,950,82,567,42,662,887,84,920,84,310,42,613,397,660,52,496,854,395,602,54,526,54],
        [824,74,726,754,676,782,76,848,71,74,76,64,76,43,74,54,43,52,54,54,562,519,664,52,498,600,54,310,42,397,618,496,395,602,54,517,560,666,54,311,42,365,211,247,21,264,110,464],
        [43,336,52,262,947,82,914,85,210,109,312,21,248,21,617,337,52,209,108,313,21,249,21,261,516,420,43,948,82,915,85,821,818,852,74,724,76,427,472,43,390,423,883,87,952,82,919,85],
        [779,73,855,74,758,887,87,388,474,43,173,151,105,171,148,103,781,73,75,10,10,60,10,10,60,43,76,73,43,73,678,780,76,885,87,852,72,754,169,146,102,728,60,920,82,953,82,856],
        [76,87,10,10,60,76,76,882,87,951,82,918,85,849,71,885,87,920,82,953,82,782,724,426,472,43,389,760,854,76,756,171,148,103,165,145,754,60,677,421,723,63,76,63,76,10,60,10],
        [10,60,76,63,43,63,76,87,54,21,10,21,52,10,21,21,10,21,21,52,54,54,43,54,52,43,54,42,54,52,21,210,312,21,109,361,268,21,852,71,358,945,81,880,87,340,247,21],
        [617,614,520,54,661,658,564,54,816,74,853,71,912,84,947,81,883,87,914,84,949,81,915,84,884,81,950,81,822,756,726,676,782,76,74,76,61,76,778,720,752,168,149,60,103,677,154,60],
        [858,76,164,427,826,76,887,87,269,100,250,21,209,10,21,10,71,63,60,76,10,60,76,76,71,498,600,54,524,54,565,41,824,74,858,71,778,720,752,168,149,60,103,677,154,60,916,84],
        [951,81,887,87,164,427,919,84,397,469,63,391,420,474,63,567,54,269,100,250,21,209,10,21,10,71,63,43,43,63,60,76,10,60,76,76,71,54,664,498,600,54,524,54,565,41,824,74],
        [858,71,570,54,777,720,752,168,149,60,103,676,154,60,916,84,951,81,887,84,164,427,920,84,397,469,63,391,420,474,63,389,496,43,54,43,63,43,43,63,60,76,10,60,76,76,74,54],
        [566,821,818,724,76,754,61,678,780,76,500,74,526,54,74,76,754,724,676,782,76,889,87,920,87,947,81,87,76,61,76,857,71,758,779,721,753,169,147,60,104,151,60,678,165,825,76,428],
        [102,153,60,269,250,21,100,209,10,21,10,71,10,63,60,61,10,60,76,76,71,76,54,498,600,54,397,661,568,54,658,616,523,54,823,74,858,71,778,720,752,168,424,149,60,103,469,63],
        [391,677,154,60,474,63,164,420,915,84,950,81,887,87,919,84,826,76,269,100,250,21,209,10,21,10,71,63,60,76,43,10,63,60,76,76,71,496,395,602,54,656,356,570,54,525,516,817],
        [74,854,71,758,420,43,474,314,249,21,209,727,428,467,391,425,722,63,171,678,780,76,819,74,71,61,60,63,43,43,63,61,21,52,43,76,54,74,52,54,43,54,54,562,523,516,666,54],
        [496,395,602,54,616,54,560,913,85,948,81,916,85,885,81,951,81,920,85,887,81,420,43,464,43,952,81,921,85,821,430,468,43,426,389,472,43,818,724,76,754,61,678,780,76,728,76,855],
        [71,758,422,474,43,676,209,61,250,21,757,61,858,76,890,81,314,21,356,270,21,61,21,61,73,76,76,754,724,676,782,76,87,76,61,76,43,73,73,857,71,758,779,721,423,474,43,388],
        [753,169,147,60,104,151,60,678,165,825,76,102,153,60,421,269,250,21,100,209,10,21,10,71,63,10,60,61,10,60,76,43,63,76,71,76,54,43,54,54,41,54,43,54,912,85,947,81],
        [882,87,914,85,949,81,883,87,915,85,884,81,950,81,916,85,885,81,951,81,620,498,600,54,397,656,52,917,85,886,81,918,85,887,81,952,81,662,517,569,54,658,619,496,395,602,54,817],
        [74,854,71,758,357,516,420,43,618,54,339,52,209,727,429,469,425,389,465,722,63,171,678,780,76,819,74,71,61,60,43,43,63,43,63,61,21,54,52,76,43,54,52,54,54,562,523,519],
        [921,85,664,54,618,496,395,602,54,517,560,666,54,464,43,922,85,821,430,468,43,426,389,472,43,818,724,76,754,61,678,780,76,728,76,855,71,758,422,856,250,71,757,61,76,75,73,76],
        [76,754,724,676,782,76,87,76,61,76,43,73,73,857,71,758,779,721,423,474,43,388,753,169,147,60,104,151,60,678,165,825,76,102,153,60,421,269,250,21,100,209,10,21,10,71,63,10],
        [60,61,10,60,76,43,63,76,71,76,54,54,43,54,85,54,41,54,43,54,661,522,919,85,657,52,499,599,54,519,887,81,922,85,621,569,54,497,396,601,54,517,659,356,953,85,339,52],
        [209,108,313,21,248,21,824,269,21,821,854,71,758,725,676,782,76,752,151,60,165,101,720,423,465,63,43,63,60,10,10,76,76,61,76,71,71,10,21,52,54,54,43,54,85,54,54,54],
        [85,208,107,314,21,356,270,21,856,71,758,678,172,947,81,882,87,725,248,61,818,782,76,920,87,890,81,520,954,81,752,152,60,164,100,616,54,661,720,76,60,75,10,10,76,74,71,242],
        [824,71,521,782,76,914,890,81,615,954,81,496,567,41,656,602,54,752,146,164,100,520,54,41,10,10,60,76,54,54,85,87,41,61,60,61,76,21,10,21,21,262,364,21,949,82,888,340],
        [247,21,622,617,614,520,54,561,42,915,84,661,564,54,917,84,526,500,397,598,54,566,54,660,613,525,396,499,395,599,54,659,567,54,918,84,821,854,782,726,76,758,76,882,86,952,82,852],
        [173,106,780,428,679,818,425,171,150,167,102,147,849,70,521,471,389,420,730,76,762,76,496,74,54,73,73,43,74,10,10,70,10,70,73,76,76,73,72,10,70,76,72,74,883,87,953,82],
        [855,781,723,759,76,425,678,851,171,104,150,823,76,849,71,779,76,87,10,10,70,76,64,63,76,87,87,54,43,54,43,84,52,54,43,54,84,499,599,54,523,54,565,42,921,84,883,84],
        [953,82,496,821,74,395,855,602,54,526,54,84,87,43,54,54,660,52,562,521,496,602,54,666,54,516,395,616,54,915,85,560,420,43,464,43,821,818,852,74,724,76,427,472,43,390,423,883],
        [87,919,82,953,82,779,73,855,74,758,887,87,922,82,780,73,87,76,73,43,73,678,780,76,850,72,87,76,882,87,952,82,919,85,855,781,723,759,76,424,474,43,63,63,76,87,87,54],
        [43,54,54,42,54,664,52,564,522,916,85,500,598,54,620,519,498,397,600,54,562,619,366,249,21,209,108,313,21,261,665,52,497,396,601,54,518,561,821,818,724,76,850,74,429,467,43,425],
        [390,472,43,881,87,951,82,919,85,855,678,780,76,74,76,758,779,73,887,87,422,922,82,954,82,780,728,76,754,169,146,102,856,76,73,10,10,60,76,87,73,76,43,73,73,678,780,76],
        [850,72,87,76,883,87,953,82,920,85,855,849,71,723,426,471,43,390,779,76,87,43,63,76,87,54,54,43,54,21,10,21,52,52,54,43,54,54,52,54,42,54,52,885,208,107,314,21],
        [260,366,21,953,82,620,882,851,756,76,780,170,101,760,76,678,164,10,850,169,245,153,10,821,728,76,914,87,86,70,145,821,70,722,920,86,87,76,10,70,76,86,10,70,72,87,82,52],
        [21,10,21,82,82,21,10,21,344,210,312,21,109,361,268,21,852,71,358,945,81,880,87,343,209,108,313,21,357,269,21,854,71,758,173,680,946,81,881,87,725,245,61,821,782,76,919,87],
        [888,81,752,151,60,166,102,952,81,250,21,720,820,76,71,60,10,10,76,71,245,821,71,782,76,915,888,81,616,752,147,166,102,952,81,520,54,566,41,84,10,10,60,76,85,87,61,61],
        [60,76,21,10,21,243,525,617,499,562,41,599,54,523,657,569,54,615,520,54,393,820,74,497,468,241,41,106,948,81,915,84,886,87,208,169,426,856,71,758,727,61,676,782,76,87,76,76],
        [31,10,21,10,43,54,43,51,54,41,54,660,51,522,914,85,664,498,563,41,602,54,516,569,54,622,54,51,54,54,566,519,821,857,71,758,779,729,76,753,169,151,104,147,678,165,427,817],
        [468,392,423,498,43,562,516,242,41,949,81,599,54,620,54,884,922,81,954,81,87,85,41,54,73,43,73,76,73,60,61,60,10,60,60,76,71,76,883,87,917,85,885,87,947,82,621,499],
        [562,41,602,54,394,496,427,43,726,63,752,168,149,103,676,782,76,87,76,10,60,60,76,54,43,54,85,41,54,54,41,21,21,262,364,21,949,82,888,343,886,209,108,313,21,261,365,21],
        [884,951,82,854,782,758,76,852,173,105,680,781,172,104,851,171,103,759,76,821,727,76,429,819,916,87,677,882,86,82,86,76,73,723,823,76,918,523,677,882,86,913,562,616,665,54,85,85],
        [84,82,86,84,87,76,10,70,76,10,70,72,86,10,70,76,72,87,82,21,10,21,82,243,617,614,520,54,913,84,885,951,82,915,84,883,852,756,76,680,782,173,106,758,76,952,82,679],
        [821,726,76,918,87,86,724,916,86,87,76,86,10,70,72,86,87,82,82,498,600,54,397,661,568,54,658,525,496,395,602,54,656,615,523,54,921,84,469,821,74,883,84,82,43,52,54,43],
        [54,84,54,562,522,516,666,54,496,395,602,54,616,54,915,85,883,852,756,76,818,74,778,720,422,474,43,63,63,76,87,87,82,43,54,54,41,54,43,54,658,52,914,85,884,951,82,854],
        [620,562,664,54,498,522,600,54,519,917,85,397,883,820,724,76,680,852,756,76,677,881,86,954,82,760,780,76,922,87,728,76,86,86,86,87,86,87,82,43,54,41,54,54,663,52,920,85],
        [522,566,822,599,85,664,52,883,820,724,76,680,852,756,76,677,728,780,76,760,76,816,501,74,516,560,74,54,54,87,86,86,87,86,87,82,87,54,54,87,82,21,82,21,10,21,246,361],
        [358,264,21,617,614,520,54,560,41,661,564,54,821,848,71,818,724,76,429,781,426,727,76,497,74,523,54,851,760,76,212,71,240,270,21,41,21,74,73,74,73,678,780,76,885,87,853,71],
        [754,501,74,602,54,526,54,74,76,76,824,678,780,76,885,87,851,71,754,856,76,524,498,393,600,54,568,54,74,43,54,74,76,76,726,853,850,756,76,173,782,171,724,758,76,208,71,244],
        [266,21,780,152,679,109,169,210,71,947,81,311,21,914,84,242,268,21,568,41,524,498,393,425,600,54,472,658,212,777,148,104,720,64,76,10,70,71,51,54,43,63,43,54,41,21,70,10],
        [76,70,71,21,76,70,71,70,678,780,76,885,87,722,920,429,269,211,107,242,311,21,266,104,146,10,208,152,10,169,755,61,759,76,101,314,21,240,346,21,566,41,826,71,852,71,917,947],
        [81,498,522,391,467,422,602,54,656,570,54,888,84,914,84,951,87,496,64,54,54,63,63,43,64,84,87,21,10,70,21,10,71,71,10,21,71,63,87,76,76,856,678,780,76,885,87,722],
        [920,429,945,81,917,947,81,498,523,392,422,601,54,569,54,470,759,63,657,467,762,76,888,84,914,84,676,497,64,54,64,63,54,43,63,43,84,84,87,63,87,76,76,758,105,171,149,168],
        [753,60,679,779,76,723,427,167,754,60,426,678,780,76,881,87,722,390,63,425,469,396,421,393,63,601,53,467,395,721,63,755,60,76,53,63,63,53,395,421,497,43,523,54,915,84,886,87],
        [950,567,54,598,54,659,471,63,525,392,500,43,54,43,74,54,87,63,43,63,76,76,63,60,63,76,76,60,393,427,469,424,721,63,679,779,76,755,166,752,60,724,421,208,61,244,266,21],
        [945,81,883,87,309,21,565,41,209,61,310,21,243,267,21,567,41,947,81,914,84,888,87,210,61,311,21,242,268,21,524,498,600,54,658,212,522,570,54,391,612,241,51,951,81,917,314,21],
        [676,954,81,84,61,87,51,43,41,51,54,54,41,21,21,21,63,76,60,76,76,63,885,947,81,914,84,87,917,947,81,498,523,421,388,601,54,569,54,470,657,888,84,914,84,497,43,54],
        [54,43,43,43,84,84,946,82,781,723,424,755,168,680,886,87,951,211,679,243,269,311,21,678,208,61,266,21,566,41,312,21,242,567,41,677,209,61,313,21,241,345,21,357,267,21,524,498],
        [388,600,54,421,658,569,41,472,722,63,780,76,890,87,165,752,60,76,60,43,54,43,43,54,41,21,21,61,21,61,61,313,21,269,21,81,61,241,269,21,81,21,779,678,721,472,63,422],
        [753,152,60,166,888,87,208,61,244,266,21,210,61,311,21,242,268,21,568,41,524,498,43,54,41,21,21,60,76,63,76,76,87,76,60,76,63,76,87,63,524,467,498,43,54,43,913,84],
        [880,87,526,500,423,467,601,53,395,567,43,780,722,677,756,63,76,63,76,74,53,43,43,54,269,211,311,21,243,567,41,779,721,753,166,677,499,74,946,887,81,915,81,82,84,61,60,76],
        [76,74,21,21,41,60,243,241,270,148,10,212,167,312,20,151,10,107,266,10,567,41,208,10,945,81,313,20,269,209,10,152,10,166,106,314,20,211,680,153,10,165,267,10,524,498,393,600],
        [54,427,658,569,41,472,424,721,63,779,76,883,87,755,677,947,81,914,84,888,87,345,21,357,523,470,392,601,51,613,497,468,422,723,63,753,60,76,63,43,54,51,43,43,41,21,61,76],
        [63,43,54,63,43,54,41,10,61,21,20,10,41,20,10,21,41,211,153,10,165,314,20,269,10,949,81,106,569,41,677,523,497,391,468,423,601,54,657,883,81,915,84,754,61,780,76,890],
        [87,916,950,81,84,87,54,63,43,43,54,41,61,20,10,21,166,209,10,21,10,76,76,500,598,54,522,54,563,41,497,819,74,396,601,54,525,54,822,74,726,914,84,565,41,757,853,676],
        [782,76,887,87,951,87,720,423,471,63,390,920,84,752,852,76,74,63,43,63,76,76,74,64,76,43,54,54,498,600,54,397,661,568,54,658,616,523,54,819,74,912,84,823,851,761,76,169],
        [724,64,677,781,76,71,76,70,74,726,430,853,850,756,76,678,721,64,779,76,211,71,241,51,21,64,678,780,76,886,87,722,757,752,171,426,826,76,920,209,61,947,81,917,84,953,87,890],
        [84,243,267,21,210,61,51,21,87,63,60,76,64,76,76,782,756,724,428,681,526,395,426,497,825,74,394,601,54,657,569,54,425,680,781,855,76,779,721,471,63,388,420,753,172,525,43,74],
        [60,76,43,43,76,74,74,64,63,54,43,54,63,43,74,64,63,76,76,74,63,76,496,395,602,54,656,242,51,210,105,312,21,268,21,855,71,949,81,758,171,883,87,679,524,516,818,74],
        [914,85,886,87,244,51,754,61,722,421,464,388,63,43,43,63,76,54,74,61,60,76,10,21,54,43,54,54,562,522,516,666,54,496,395,602,54,616,54,560,241,41,211,107,311,21,267,21],
        [852,71,947,81,914,85,882,87,917,85,243,41,105,209,168,856,71,758,678,754,61,780,76,886,87,268,21,71,61,76,10,21,10,10,21,54,43,54,54,41,54,43,54,620,498,600,54,397],
        [661,568,54,658,241,51,211,107,311,21,267,21,852,71,947,81,244,51,104,208,166,756,61,676,782,76,71,76,10,21,10,10,21,54,562,522,519,664,54,821,848,71,818,724,76,429,394,854],
        [780,761,76,424,471,43,677,729,76,390,850,169,212,71,240,71,21,70,76,43,76,73,74,758,781,426,469,43,421,390,727,76,755,471,43,779,73,680,174,389,816,73,882,87,914,85,678,856],
        [76,602,75,420,817,73,729,76,753,172,270,212,109,151,105,166,146,310,21,244,103,268,209,10,314,21,240,41,21,71,10,21,60,60,10,60,10,21,71,60,76,73,76,73,60,76,76,43],
        [73,73,75,76,43,73,678,780,76,885,87,853,71,754,916,85,856,76,952,173,945,82,918,85,887,87,270,212,109,170,310,21,244,947,82,920,85,889,87,240,41,266,21,517,242,41,106,209],
        [729,61,149,100,165,313,21,146,267,10,71,60,10,10,60,21,10,41,21,60,10,21,71,60,87,76,76,824,678,780,76,885,87,916,85,851,71,754,856,76,948,173,945,82,889,87,919,85],
        [312,242,268,21,41,21,82,60,87,76,76,726,430,395,428,466,43,393,427,468,43,392,853,850,756,76,424,471,43,390,721,63,679,779,76,211,71,241,269,21,41,21,76,43,63,678,780,76],
        [885,87,916,85,952,87,921,85,87,76,856,678,780,76,885,87,916,85,946,309,208,240,41,21,21,82,87,76,758,105,171,149,168,753,60,679,779,76,723,422,471,43,390,721,63,755,60,76],
        [43,63,76,76,60,885,947,81,914,85,87,916,85,945,82,918,85,946,82,781,723,424,471,43,755,168,390,680,423,919,85,886,87,951,211,241,41,311,21,267,21,677,209,61,243,516,268,21],
        [41,41,21,61,241,269,21,41,21,921,85,778,677,720,420,752,153,60,165,474,63,889,87,209,61,243,267,21,310,21,517,241,41,211,61,21,41,21,60,63,63,76,76,87,63,76,43,60],
        [76,63,76,87,60,243,241,266,152,10,208,10,21,41,211,153,10,165,314,20,269,10,41,10,21,166,209,10,21,10,76,43,63,43,63,43,63,76,54,41,54,43,54,522,913,85,656,51],
        [662,500,598,54,520,915,85,270,212,109,310,21,244,268,107,210,105,312,21,242,146,10,659,51,886,947,81,497,396,601,54,517,918,85,561,41,568,54,267,148,10,104,209,150,10,849,71,103],
        [313,21,241,345,21,266,102,151,10,208,101,152,10,314,21,240,346,21,357,660,51,622,54,882,817,851,71,87,87,85,21,21,10,21,10,51,21,10,21,10,51,54,43,54,85,21,10,21],
        [10,51,21,10,21,51,54,54,566,821,848,71,818,724,76,429,398,854,427,396,680,778,76,267,209,71,21,71,76,43,73,758,780,425,728,76,754,395,599,75,679,173,856,76,472,393,496,43],
        [520,564,392,497,43,519,563,663,54,779,470,391,498,43,518,562,664,54,424,600,75,678,817,468,390,499,43,517,621,54,561,240,41,212,109,170,310,21,266,21,945,81,887,949,81,920,85,882],
        [87,85,85,60,10,21,54,54,43,73,76,76,73,54,54,43,73,75,54,54,43,54,54,43,73,60,76,43,76,73,75,76,43,73,678,780,76,885,87,919,85,949,853,71,754,602,75,856],
        [76,664,498,518,945,82,85,54,54,75,76,85,76,880,87,915,85,882,87,917,85,945,82,919,85,883,87,950,885,87,946,82,921,85,664,85,781,723,680,823,76,430,947,82,621,499,396,426],
        [392,599,54,886,87,85,43,63,43,54,85,63,76,76,87,85,54,54,210,312,21,242,109,360,267,21,851,71,561,41,944,81,617,614,520,54,567,41,662,821,856,71,758,779,729,76,753,169],
        [151,104,147,427,499,74,525,54,74,73,60,10,60,60,76,74,76,824,754,725,61,858,76,676,782,76,888,87,947,912,81,82,87,76,76,726,753,61,679,779,76,854,71,758,723,427,882,87],
        [677,755,61,425,781,76,525,499,395,599,54,659,422,269,106,171,208,61,21,60,10,41,63,54,43,54,74,63,61,63,76,76,76,76,54,498,523,656,51,54,41,54,660,51,519,499,599,54],
        [563,41,621,54,916,85,663,51,566,393,517,497,426,43,725,63,269,106,208,149,10,468,31,820,73,752,60,76,21,10,41,54,41,43,54,54,54,208,107,314,21,240,346,21,144,10,265,260],
        [164,10,617,614,520,54,561,41,661,564,54,821,849,71,818,724,76,780,425,728,76,498,74,524,54,850,71,74,73,74,678,780,76,885,87,523,497,74,54,74,76,824,678,780,76,885,87,947],
        [82,914,84,950,82,852,760,76,170,152,10,101,849,71,720,427,889,87,497,64,523,54,919,84,567,54,953,82,598,54,659,499,64,524,54,84,54,63,76,10,70,87,76,726,853,174,148,10],
        [170,101,152,10,169,153,10,848,70,680,778,76,724,881,87,752,60,757,76,944,82,393,425,469,917,884,84,947,82,498,888,84,523,601,54,569,54,657,914,84,951,82,496,390,466,677,722,64],
        [761,76,781,76,850,72,76,64,43,43,84,54,84,84,949,82,886,87,951,82,499,524,600,54,568,54,658,498,679,390,424,466,760,781,76,721,63,76,721,64,780,76,851,167,888,87,100,154],
        [10,678,523,497,601,54,657,569,54,677,522,496,723,64,782,76,72,54,64,64,54,54,64,64,10,70,76,422,721,63,760,76,780,76,851,167,888,87,100,154,10,678,421,722,63,523,389,496],
        [43,602,54,612,522,54,656,570,54,676,919,84,953,82,497,64,54,64,54,54,43,64,63,64,10,70,76,63,63,466,423,760,781,76,721,63,76,721,64,780,76,851,167,888,87,100,154,10],
        [678,523,392,496,43,602,54,612,522,54,656,570,54,676,723,64,782,76,72,64,54,54,43,64,64,10,70,76,43,43,64,54,54,677,497,64,567,54,922,84,889,84,598,54,659,953,82,525],
        [601,54,657,569,54,613,720,64,759,76,722,64,781,76,849,72,87,54,54,84,54,64,525,54,84,421,722,63,761,76,677,781,76,850,72,76,76,63,63,524,467,498,43,54,43,915,84,948],
        [82,885,84,919,84,952,82,497,64,567,54,889,84,499,423,467,601,53,395,677,922,84,659,525,421,465,569,43,657,394,602,53,613,720,64,759,76,722,64,781,76,849,72,87,54,53,54,43],
        [43,84,54,64,53,43,43,84,76,76,70,10,70,70,856,678,780,76,885,87,722,947,82,916,497,522,390,422,467,760,63,602,54,570,54,64,43,63,43,84,84,87,76,76,758,172,151,10],
        [103,171,102,152,10,393,427,469,424,721,63,679,168,754,60,782,76,722,63,76,60,76,63,885,915,84,946,82,87,947,82,914,84,950,82,781,723,424,755,168,100,154,10,680,167,752,60,678],
        [778,76,888,87,722,422,471,63,951,82,920,525,499,599,54,567,54,389,497,43,657,918,84,523,54,84,54,43,54,84,87,63,60,76,60,76,10,60,76,63,76,87,63,524,467,498,43,54],
        [43,913,84,944,82,915,84,883,87,949,82,919,84,888,87,953,82,778,720,752,165,676,60,61,60,76,76,87,10,60,10,60,76,76,499,599,54,523,54,818,74,563,41,497,396,601,54,525],
        [54,822,74,726,914,84,429,680,945,82,883,84,949,82,919,84,886,84,952,82,564,41,612,496,755,852,76,74,64,54,54,64,63,76,43,54,54,498,600,54,397,661,568,54,658,616,523,54],
        [819,74,912,84,823,851,761,76,169,153,10,101,724,64,677,781,76,74,76,10,70,74,726,430,853,174,148,10,170,101,152,10,169,153,10,848,70,680,778,76,882,87,946,82,916,84,886,87],
        [951,82,919,84,724,760,677,781,76,890,87,849,72,87,76,64,76,76,70,10,70,70,782,756,170,152,10,101,724,428,169,153,10,681,526,395,426,497,825,74,394,601,54,657,569,54,425,680],
        [168,100,154,10,752,60,778,76,856,884,87,948,82,918,84,889,87,676,720,473,63,388,63,43,76,76,74,10,60,64,63,54,43,54,63,43,74,64,60,63,76,10,60,76,74,63,76,496],
        [395,602,54,656,570,54,474,521,516,420,43,821,849,71,818,854,727,76,425,465,389,779,73,883,87,851,71,74,43,43,73,74,678,780,76,885,87,947,82,915,85,950,82,851,71,754,168,154],
        [10,100,721,422,464,63,43,63,60,10,60,76,76,824,678,780,76,885,87,947,82,915,85,950,82,852,760,76,170,152,10,101,849,71,720,422,464,388,63,43,43,63,76,10,70,87,76,726],
        [428,467,391,427,390,466,853,174,148,10,170,101,152,10,169,153,10,848,70,680,778,76,724,756,63,424,388,464,881,87,720,63,759,76,679,779,76,852,168,100,154,10,944,82,912,85,883,87],
        [947,82,914,85,949,82,885,87,950,82,915,85,886,87,951,82,916,85,887,87,920,166,422,677,722,761,63,781,850,70,76,850,72,890,87,917,85,87,781,76,850,72,76,781,76,850,72,76],
        [722,63,761,63,677,781,76,850,72,76,76,781,70,850,70,890,87,917,85,87,953,82,782,167,849,70,677,722,422,761,63,889,87,780,76,850,165,781,70,72,70,87,63,76,76,70,87,10],
        [70,76,76,43,43,63,76,76,70,10,70,70,856,678,780,76,885,87,722,761,63,422,947,82,916,954,85,886,87,85,87,63,76,76,758,172,151,10,103,424,722,63,678,168,780,76,754,60],
        [76,60,76,63,10,60,76,43,43,63,43,43,63,76,54,525,54,823,74,852,726,755,76,64,76,74,43,54,43,54,54,562,519,666,54,516,496,395,602,54,616,54,560,420,43,464,43,821],
        [849,71,430,468,43,393,429,392,469,43,818,724,76,426,389,472,43,852,74,779,73,423,855,74,758,171,152,10,102,168,754,60,678,728,76,165,757,60,782,76,75,60,76,60,10,60,76,73],
        [43,73,678,780,76,885,87,947,82,918,85,951,82,851,71,754,168,154,10,100,721,421,858,76,474,43,890,87,388,922,87,952,82,87,43,63,60,10,60,76,76,43,73,43,73,824,678,780],
        [76,885,87,947,82,918,85,951,82,852,760,76,170,152,10,101,849,71,720,421,474,43,63,63,76,10,70,87,76,726,428,471,43,391,427,390,472,43,853,174,148,10,170,101,152,10,169,153],
        [10,848,70,680,778,76,724,758,676,782,76,885,87,918,946,82,85,87,76,63,76,76,70,10,70,70,856,678,780,76,885,87,722,753,152,60,167,100,422,947,82,918,85,87,63,10,60,63],
        [76,76,758,172,151,10,103,171,102,152,10,885,917,946,81,780,722,423,754,167,679,100,154,10,388,474,43,883,948,916,86,87,87,85,43,10,61,60,76,63,76,87,945,82,87,947,82,918],
        [85,951,82,779,721,422,753,166,678,888,87,921,85,100,154,10,388,474,43,953,82,676,60,826,76,858,76,720,63,60,43,10,61,60,76,63,76,87,10,60,10,60,76,43,63,43,63,76],
        [54,43,54,54,41,54,43,54,620,498,600,54,397,661,568,54,658,619,497,396,601,54,657,569,54,618,496,395,602,54,656,570,54,474,521,517,821,849,71,818,854,727,76,425,465,389,679,779],
        [76,883,87,915,85,949,82,851,71,74,76,43,43,73,74,678,780,76,885,87,916,85,951,82,851,71,754,168,154,10,100,721,422,464,63,43,63,60,10,60,76,76,824,678,780,76,885,87],
        [916,85,951,82,852,760,76,170,152,10,101,849,71,720,422,464,388,889,87,420,762,63,676,63,64,63,43,43,63,76,10,70,87,76,726,428,467,391,427,390,466,853,174,148,10,170,101,152],
        [10,169,153,10,848,70,680,778,76,724,424,388,464,881,87,913,85,946,82,883,87,948,82,915,85,885,87,950,82,752,60,757,76,916,85,951,82,886,87,917,85,516,420,43,720,63,759,76],
        [679,779,76,852,168,100,154,10,887,87,952,82,920,166,422,677,722,761,63,781,850,70,76,850,72,87,781,76,850,72,76,781,76,850,72,76,722,63,761,63,677,781,76,850,72,76,76,781],
        [70,850,70,87,953,82,782,167,849,70,677,722,422,761,63,889,87,780,76,850,165,781,70,72,70,87,63,76,76,70,87,10,70,76,76,422,421,420,760,677,722,63,76,76,920,167,100,154],
        [10,678,722,781,850,70,676,780,76,890,87,720,63,76,76,889,87,850,72,87,781,76,850,72,76,722,64,76,10,781,70,851,70,87,952,82,782,168,100,154,10,849,70,678,722,888,87,779],
        [76,852,167,953,82,781,166,850,70,676,720,63,76,76,70,87,70,76,76,76,10,70,87,43,721,63,760,76,678,780,76,851,167,888,87,100,154,10,782,166,849,70,676,722,63,76,76,70],
        [72,10,70,76,76,722,63,761,76,677,781,76,850,72,76,76,43,43,63,76,76,70,10,70,70,856,678,780,76,885,87,916,85,946,82,87,76,758,172,151,10,103,424,388,464,721,63,679],
        [168,100,154,10,754,60,782,76,722,63,76,10,60,76,43,43,63,10,60,76,43,43,63,43,43,63,76,54,526,54,824,74,850,726,754,76,64,76,74,43,54,43,54,518,821,849,71,818],
        [724,76,856,426,467,390,679,779,76,852,758,76,422,883,87,916,85,950,82,780,730,76,171,152,10,102,762,76,676,465,851,71,76,43,76,10,70,71,73,74,76,43,43,73,74,678,780,76],
        [885,87,917,85,951,82,851,71,754,168,154,10,100,721,424,466,63,43,63,60,10,60,76,76,824,678,780,76,885,87,917,85,951,82,852,760,76,170,152,10,101,849,71,720,423,465,389,889],
        [87,420,762,63,676,782,76,87,76,63,43,43,63,76,10,70,87,76,726,429,471,393,427,468,391,853,174,148,10,170,101,152,10,169,153,10,848,70,680,778,76,724,424,389,466,881,87,914],
        [85,947,82,884,87,917,85,951,82,886,87,752,60,757,76,918,85,952,82,782,759,76,168,100,154,10,849,70,678,722,422,465,760,63,779,76,888,87,852,167,921,166,421,517,677,721,761,63],
        [781,850,70,826,76,676,780,76,890,87,954,87,720,388,63,496,43,464,570,43,602,54,516,420,43,63,54,43,76,76,890,87,919,954,85,826,87,850,72,87,87,781,76,826,76,850,72,76],
        [781,76,720,762,63,826,76,850,72,76,76,496,388,464,570,43,602,54,656,677,720,64,780,76,825,76,851,761,76,889,87,953,87,920,165,420,676,721,762,781,76,850,72,76,64,781,76,850],
        [72,76,721,64,76,676,721,63,781,76,850,72,76,721,64,76,781,70,850,70,87,781,165,850,70,76,70,87,76,64,54,43,43,54,721,63,762,63,676,781,76,826,76,850,72,76,76,781],
        [70,851,70,87,953,82,781,166,850,70,676,720,420,762,63,826,76,890,87,388,63,496,43,516,43,54,63,76,76,70,87,70,76,43,63,76,76,10,70,87,43,43,63,76,76,70,10,70],
        [70,856,678,780,76,885,87,917,85,945,82,87,76,758,172,151,10,103,424,389,466,721,63,679,168,100,154,10,754,60,782,76,722,63,76,10,60,76,43,43,63,10,60,76,43,43,63,43],
        [43,63,76,54,54,43,54,519,912,85,821,849,71,818,724,76,429,394,850,71,855,425,468,678,780,76,885,87,918,85,951,82,728,76,391,516,852,71,74,74,43,76,43,73,778,752,145,174],
        [10,60,60,76,74,43,73,678,780,76,885,87,918,85,951,82,851,71,754,168,154,10,100,721,858,76,425,468,396,63,43,43,63,60,10,60,76,76,824,678,780,76,886,87,919,85,952,82],
        [852,760,76,170,152,10,101,849,71,720,424,467,390,420,464,889,87,762,63,676,782,76,87,76,63,63,43,43,63,76,10,70,87,76,726,430,395,428,472,393,427,470,392,853,174,148,10,170],
        [101,152,10,169,153,10,848,70,680,778,76,882,87,916,85,949,82,886,87,919,85,952,82,724,424,467,390,752,60,757,76,782,759,76,168,100,154,10,849,70,678,722,422,888,87,466,760,63],
        [779,76,852,167,953,82,781,166,850,70,676,720,420,464,762,63,826,76,388,63,496,43,517,569,43,601,54,657,780,76,920,890,87,851,165,602,656,51,54,85,70,76,87,54,54,63,63,76],
        [76,70,87,70,76,63,63,76,76,10,70,87,43,43,63,76,76,70,10,70,70,856,678,780,76,886,87,919,85,944,82,87,76,758,172,151,10,103,424,467,390,721,63,679,168,100,154,10],
        [754,60,782,76,885,87,918,85,944,82,87,10,60,76,43,43,63,10,60,76,43,43,63,43,43,63,43,63,76,54,54,562,519,664,54,821,849,71,818,724,76,429,394,850,71,855,425,470],
        [43,678,780,76,885,87,916,85,951,82,921,85,854,74,754,167,154,10,60,60,76,76,73,758,171,152,10,102,168,754,60,678,780,76,728,76,165,757,60,856,76,75,60,76,60,10,60,76],
        [43,73,678,780,76,885,87,916,85,951,82,921,85,851,71,754,168,154,10,100,721,858,76,425,470,43,391,890,87,421,473,63,952,82,87,63,43,63,60,10,60,76,76,824,678,780,76,885],
        [87,916,85,951,82,852,760,76,170,152,10,101,921,85,849,71,720,424,471,43,63,63,76,10,70,87,76,726,430,395,428,466,43,393,427,468,43,392,853,174,148,10,170,101,152,10,169,153],
        [10,848,70,680,778,76,724,424,471,43,390,881,87,913,85,946,82,916,85,886,87,951,82,921,85,752,60,757,76,421,722,63,761,76,678,63,76,63,43,63,76,76,70,10,70,70,856,678],
        [780,76,885,87,916,85,946,82,87,76,758,172,151,10,103,171,102,152,10,885,917,950,946,81,914,84,777,676,720,420,752,60,63,63,76,76,87,85,945,82,87,916,85,951,82,921,85,778],
        [720,421,752,165,676,60,61,60,76,63,76,87,10,60,10,60,76,43,63,43,63,43,63,76,41,54,43,54,522,913,85,944,82,661,658,564,54,599,51,621,499,567,54,520,398,656,52,518],
        [915,85,946,82,498,397,600,54,657,52,569,54,497,396,601,54,517,916,85,947,82,821,849,71,880,87,948,82,917,85,818,724,76,856,426,467,390,780,762,76,676,730,76,850,71,76,76,75],
        [43,43,73,74,678,780,76,887,87,922,85,953,82,852,75,754,168,154,10,100,721,424,466,63,43,63,60,10,60,76,76,883,87,920,85,951,82,824,678,780,76,852,760,76,170,152,10,101],
        [887,87,849,71,720,423,465,389,420,762,63,676,782,76,87,76,63,43,43,63,76,10,70,87,76,726,429,471,393,427,468,391,884,87,952,82,853,174,148,10,170,101,152,10,169,153,10,848],
        [70,680,778,76,887,87,724,424,389,466,922,85,752,60,757,76,953,82,782,759,76,168,100,154,10,849,70,678,722,422,465,760,63,779,76,889,87,852,167,954,85,781,166,850,70,676,720,420],
        [762,63,826,76,388,63,496,43,516,43,54,63,76,76,70,87,70,76,43,63,76,76,10,70,87,43,43,63,76,76,70,10,70,70,779,753,152,60,167,100,721,63,76,10,60,76,87,43],
        [43,63,43,43,63,76,54,43,54,43,54,54,43,54,54,52,498,600,54,518,917,85,947,82,888,397,660,567,54,821,849,71,880,87,948,82,918,85,949,82,818,724,76,429,394,781,426,469],
        [391,727,76,680,850,71,881,87,919,85,950,82,855,762,76,422,676,780,76,75,76,73,755,168,154,10,60,60,76,76,43,43,73,75,43,73,678,780,76,850,71,87,76,883,87,921,85,951],
        [82,855,781,723,759,76,427,392,470,851,170,152,10,101,166,424,467,154,10,390,778,70,849,70,677,825,76,87,76,43,43,63,70,10,70,76,43,43,63,76,87,87,885,496,395,602,54,516],
        [622,54,921,85,882,819,851,778,730,76,762,76,86,71,87,87,85,54,43,54,85,43,85,54,54,915,85,946,82,917,85,947,82,918,85,948,82,919,85,885,597,85,664,498,518,600,54,397],
        [884,822,849,71,780,728,76,818,425,391,679,850,71,754,167,154,10,60,60,76,76,43,73,76,87,87,85,43,54,54,566,821,849,71,781,727,76,429,680,819,427,396,850,71,881,87,950,82],
        [601,85,883,852,762,76,86,87,85,43,73,76,76,73,87,849,170,152,10,101,781,70,72,10,70,87,54,597,560,496,516,949,82,85,41,54,54,85,54,21,269,21,855,71,520,566,41,822],
        [71,616,54,663,51,54,41,21,10,21,10,21,21,364,210,312,21,242,109,363,209,108,313,21,241,345,21,362,208,107,314,21,240,144,10,346,21,265,261,617,614,520,54,561,41,661,564,54],
        [821,849,71,818,724,76,780,425,728,76,498,74,524,54,850,71,74,73,74,678,780,76,885,87,948,82,523,497,74,54,74,76,824,678,780,76,885,87,948,82,915,84,852,760,76,170,152,10],
        [101,951,82,849,71,720,427,889,87,497,64,523,54,919,84,567,54,954,82,598,54,659,499,64,524,54,84,54,63,76,10,70,87,76,726,853,174,148,10,170,101,152,10,169,153,10,850,756],
        [76,780,70,72,678,780,76,885,87,948,82,722,915,84,889,87,952,82,920,429,525,499,395,424,599,54,567,54,659,524,394,498,393,600,54,658,568,54,472,423,916,84,953,82,782,761,76,468],
        [521,391,496,64,54,43,64,63,87,63,43,54,43,54,43,84,54,63,43,54,84,63,87,76,76,70,10,70,70,856,678,780,76,885,87,948,82,916,496,521,389,466,602,54,570,54,656,426],
        [890,84,950,82,84,63,54,43,43,84,84,87,76,758,172,151,10,103,171,102,152,10,260,164,10,393,427,469,424,721,63,679,168,754,60,782,76,722,63,76,60,76,63,885,915,84,946,82],
        [87,948,82,915,84,951,82,780,722,423,754,167,679,100,154,10,887,87,721,472,63,166,752,60,421,677,778,76,920,525,499,599,54,567,54,389,497,43,657,523,54,84,54,43,54,84,87,76],
        [63,60,60,10,61,60,76,63,76,87,63,524,467,498,43,54,43,913,84,945,82,916,84,884,87,951,82,919,84,779,721,753,166,678,888,87,428,954,82,100,154,10,676,60,426,826,76,858],
        [76,720,468,63,500,43,570,54,84,60,63,10,63,61,60,76,76,87,101,167,154,10,100,165,164,393,427,469,424,721,63,679,779,76,755,753,60,723,63,76,76,76,63,885,915,84,946,82],
        [87,948,82,915,84,951,82,780,722,423,754,678,887,87,470,63,952,82,919,524,498,389,600,54,568,54,420,523,43,84,43,43,54,84,778,720,473,63,421,826,76,752,61,76,63,76,87,61],
        [76,63,76,87,63,524,467,426,600,53,498,43,54,31,43,913,84,945,82,916,84,884,87,951,82,919,84,779,721,753,677,888,87,428,954,82,825,76,857,76,501,426,778,720,676,752,60,76],
        [61,76,87,43,84,63,61,76,76,87,10,752,60,680,778,76,724,429,753,60,428,679,779,76,723,427,880,87,944,82,882,87,946,82,913,84,886,87,950,82,918,523,497,391,468,420,601,54],
        [569,54,657,464,757,63,722,63,76,63,54,63,43,43,54,84,87,63,76,76,63,63,76,76,10,754,60,678,722,425,780,76,390,63,881,87,945,82,884,87,948,82,917,522,496,43,54,84],
        [87,63,60,76,10,10,60,10,60,76,76,499,599,54,523,54,818,74,563,41,497,396,601,54,525,54,822,74,726,914,84,946,82,885,84,951,82,919,84,429,680,953,82,564,41,612,887,84],
        [496,755,852,76,74,64,54,54,64,63,76,43,54,54,498,600,54,397,661,568,54,658,616,523,54,819,74,912,84,944,82,914,84,946,82,916,84,882,87,950,82,919,84,884,84,952,82,886],
        [84,953,82,823,851,761,76,169,153,10,101,724,64,677,781,76,74,76,10,70,74,726,430,853,174,148,10,170,101,152,10,169,153,10,850,756,76,678,779,70,166,721,64,759,76,723,64,781],
        [76,72,70,64,678,780,76,722,757,752,164,426,890,87,826,76,920,524,393,470,63,420,388,472,63,43,43,43,43,84,87,63,60,76,64,76,76,70,10,70,70,779,753,167,154,10,100,721],
        [425,678,467,63,392,472,63,421,857,76,889,87,390,165,525,388,497,43,54,43,74,60,43,63,43,61,63,76,10,60,76,87,63,76,496,395,602,54,656,570,54,474,521,516,420,43,821,849],
        [71,818,854,727,76,425,465,389,779,73,883,87,947,82,851,71,74,43,43,73,74,678,780,76,885,87,948,82,915,85,951,82,851,71,754,168,154,10,100,722,423,464,63,43,63,60,10,60],
        [76,76,824,678,780,76,885,87,948,82,915,85,852,760,76,170,152,10,101,951,82,849,71,720,422,464,388,63,43,43,63,76,10,70,87,76,726,428,467,391,427,390,466,853,174,148,10,170],
        [101,152,10,169,153,10,850,756,76,780,70,72,678,780,76,885,87,948,82,722,761,63,422,915,85,889,87,952,82,920,388,464,720,63,677,781,76,917,954,85,851,72,826,76,782,76,72,87],
        [76,43,43,87,63,76,76,70,10,70,70,856,678,780,76,885,87,948,82,916,954,85,886,87,85,87,76,758,172,151,10,103,424,722,63,678,168,780,76,754,164,100,60,10,60,76,60,76],
        [63,10,60,76,43,43,63,43,43,63,76,54,525,54,823,74,852,726,755,76,64,76,74,43,54,43,54,54,562,519,666,54,516,496,395,602,54,616,54,560,260,164,10,420,43,464,43,821],
        [849,71,430,468,43,393,429,392,469,43,818,724,76,426,389,472,43,852,74,779,73,423,855,74,758,171,152,10,102,168,754,60,678,728,76,165,757,60,782,76,75,60,76,60,10,60,76,73],
        [43,73,678,780,76,885,87,948,82,919,85,953,82,856,730,76,762,76,850,71,76,87,76,43,73,43,73,824,678,780,76,885,87,948,82,919,85,852,760,76,170,152,10,101,953,82,849,71],
        [720,421,474,43,63,63,76,10,70,87,76,726,428,471,43,391,427,390,472,43,853,174,148,10,170,101,152,10,169,153,10,848,70,680,778,76,724,758,676,782,76,885,87,948,82,919,85,87],
        [76,63,76,76,70,10,70,70,856,678,780,76,885,87,948,82,919,85,87,76,758,172,151,10,103,171,102,152,10,885,917,946,81,780,722,423,754,167,679,100,154,10,388,474,43,883,948,916],
        [86,82,87,85,43,10,61,60,76,63,76,87,945,82,87,948,82,919,85,953,82,778,720,421,752,165,676,60,61,60,63,63,76,87,10,60,10,60,76,43,63,43,63,76,41,54,43,54],
        [54,41,54,43,54,620,498,600,54,397,661,568,54,658,619,497,396,601,54,657,569,54,618,496,395,602,54,656,570,54,474,521,517,821,849,71,818,854,727,76,425,465,389,679,779,76,883,87],
        [947,82,915,85,851,71,74,76,43,43,73,74,678,780,76,885,87,948,82,916,85,952,82,856,730,76,762,76,850,71,76,87,76,824,678,780,76,885,87,948,82,916,85,852,760,76,170,152],
        [10,101,952,82,849,71,720,422,464,388,889,87,420,762,63,676,63,64,63,43,43,63,76,10,70,87,76,726,428,467,391,427,390,466,853,174,148,10,170,101,152,10,169,153,10,850,756,76],
        [780,70,72,678,780,76,885,87,948,82,916,85,722,760,63,422,952,82,889,87,920,388,464,953,82,917,85,781,167,676,720,63,76,76,70,87,43,43,87,63,76,76,70,10,70,70,856,678],
        [780,76,885,87,948,82,916,85,87,76,758,172,151,10,103,424,388,464,721,63,679,168,100,154,10,779,76,755,165,753,60,723,63,76,60,76,10,60,76,43,43,63,10,60,76,43,43,63],
        [43,43,63,76,54,526,54,824,74,850,726,754,76,64,76,74,43,54,43,54,518,821,849,71,818,724,76,856,426,467,390,679,779,76,852,758,76,422,883,87,916,85,951,82,780,730,76,171],
        [152,10,102,762,76,676,465,851,71,76,43,76,10,70,71,73,74,76,43,43,73,74,678,780,76,885,87,917,85,952,82,856,730,76,762,76,850,71,76,87,76,824,678,780,76,885,87,917],
        [85,952,82,852,760,76,170,152,10,101,849,71,720,423,465,389,889,87,420,762,63,676,782,76,87,76,63,43,43,63,76,10,70,87,76,726,429,471,393,427,468,391,853,174,148,10,170,101],
        [152,10,169,153,10,850,756,76,780,70,72,678,780,76,885,87,917,85,953,87,890,87,722,759,63,422,465,920,389,781,762,76,167,676,720,420,826,76,851,165,100,154,10,388,63,496,43,516],
        [43,54,10,70,76,63,76,76,70,87,43,87,43,63,76,76,70,10,70,70,856,678,780,76,885,87,917,85,945,82,87,76,758,172,151,10,103,424,389,466,721,63,679,168,100,154,10,779],
        [76,755,165,753,60,723,63,76,60,76,10,60,76,43,43,63,10,60,76,43,43,63,43,43,63,76,54,54,43,54,519,656,52,914,85,946,82,517,497,396,601,54,569,54,821,849,71,880],
        [87,947,82,915,85,948,82,818,724,76,856,426,467,390,679,779,76,852,758,76,422,780,730,76,171,152,10,102,762,76,676,883,87,918,85,952,82,465,851,71,76,43,76,10,70,71,73,74],
        [76,43,43,73,74,678,780,76,887,87,920,85,954,82,856,730,76,762,76,850,71,76,87,76,881,87,948,82,916,85,883,87,951,82,918,85,952,82,824,678,780,76,852,760,76,170,152,10],
        [101,887,87,849,71,720,423,465,389,420,762,63,676,782,76,87,76,63,43,43,63,76,10,70,87,76,726,429,471,393,427,468,391,884,87,919,85,853,174,148,10,170,101,152,10,169,153,10],
        [850,756,76,780,70,72,678,780,76,890,87,722,759,63,422,465,920,85,87,43,63,76,76,70,10,70,70,779,753,167,154,10,100,721,63,76,10,60,76,87,43,43,63,43,43,63,76,43],
        [54,54,54,54,562,519,664,54,821,849,71,818,724,76,429,394,850,71,855,425,470,43,678,780,76,885,87,948,82,920,85,953,82,854,74,754,167,154,10,100,60,10,60,76,76,73,758,171],
        [152,10,102,168,100,154,10,753,60,679,779,76,727,76,166,755,60,781,76,75,60,76,10,60,10,60,76,43,73,678,780,76,885,87,948,82,920,85,953,82,856,730,76,762,76,850,71,76],
        [87,76,824,678,780,76,885,87,948,82,920,85,852,760,76,170,152,10,101,953,82,849,71,720,424,471,43,63,63,76,10,70,87,76,726,430,395,428,466,43,393,427,468,43,392,853,174,148],
        [10,170,101,152,10,169,153,10,850,756,76,780,70,72,678,780,76,885,87,948,82,920,85,87,76,70,10,70,70,856,678,780,76,885,87,948,82,920,85,87,76,758,172,151,10,103,171,102],
        [152,10,260,164,10,885,917,950,946,81,914,84,777,676,720,420,752,60,63,63,76,76,87,85,945,82,87,948,82,920,85,953,82,778,720,421,752,165,676,60,61,60,76,63,76,87,101,518],
        [167,154,10,100,165,164,885,917,950,947,81,881,86,85,85,945,82,87,948,82,920,85,953,82,778,720,421,752,61,76,63,76,87,10,752,60,680,425,470,43,778,76,724,423,390,471,43,753],
        [60,720,63,678,780,76,756,722,420,474,63,754,60,63,63,60,76,76,43,63,76,63,76,10,754,60,678,722,420,474,63,780,76,390,63,43,63,60,76,41,10,10,60,10,60,76,43,63],
        [43,63,43,63,76,41,54,43,54,522,913,85,945,82,661,658,564,54,599,51,600,518,568,54,917,85,499,948,82,621,496,395,657,51,54,43,54,51,54,54,52,498,600,54,518,917,85,948],
        [82,888,397,660,567,54,622,569,54,497,396,601,54,517,821,849,71,880,87,949,82,918,85,950,82,818,724,76,856,426,467,390,780,762,76,676,730,76,850,71,76,76,75,43,43,73,74,678],
        [780,76,850,71,87,76,883,87,921,85,952,82,855,781,723,759,76,426,467,390,851,170,152,10,101,166,154,10,424,680,823,76,849,70,677,779,76,87,76,76,63,70,10,70,76,43,43,63],
        [76,87,87,54,43,54,52,885,496,395,602,54,516,622,54,52,54,43,54,85,43,85,54,54,916,85,948,82,919,85,949,82,884,822,849,71,780,728,76,818,425,395,679,598,85,850,71,754],
        [167,154,10,60,60,76,76,43,73,76,87,87,85,54,21,270,21,824,71,856,71,519,567,41,616,54,664,51,54,41,21,10,21,262,617,614,520,54,560,41,661,564,54,821,849,71,818,724],
        [76,780,425,728,76,498,74,524,54,850,71,74,73,74,678,780,76,885,87,949,82,523,497,74,54,74,76,824,678,780,76,885,87,949,82,915,84,852,760,76,171,150,10,103,952,82,169,152],
        [10,849,71,720,427,889,87,919,524,498,393,465,421,566,54,64,63,63,43,54,84,82,63,76,70,10,70,87,76,726,853,782,758,76,724,174,106,681,852,173,147,10,169,152,10,102,167,101],
        [153,10,848,70,679,778,76,881,87,946,82,913,84,948,82,915,84,885,87,952,82,781,722,429,760,76,166,849,70,677,779,76,887,87,920,525,499,395,424,470,599,54,567,54,659,497,64,523],
        [54,84,54,63,63,43,54,84,82,76,70,63,76,72,76,10,70,10,70,70,76,76,10,70,76,72,856,678,780,76,885,87,949,82,916,496,521,389,466,602,54,570,54,656,426,890,84,950],
        [82,84,63,54,43,43,84,84,87,76,758,173,147,10,105,171,150,10,103,393,427,469,424,721,63,679,168,779,76,755,165,153,10,101,753,60,723,63,76,10,60,76,60,76,63,885,915,84],
        [946,82,87,949,82,915,84,952,82,780,722,423,754,167,153,10,679,101,887,87,920,525,499,599,54,567,54,390,659,471,63,497,43,523,54,84,54,43,54,84,82,10,76,60,76,63,76,87],
        [63,524,467,498,43,54,43,913,84,946,82,917,84,886,87,953,82,779,721,753,166,678,153,10,428,101,919,84,888,87,82,10,63,76,60,76,76,87,10,60,10,60,76,76,500,598,54,522],
        [54,562,41,498,818,74,397,600,54,524,54,820,74,913,84,946,82,917,84,883,87,952,82,563,41,497,396,601,54,613,525,54,886,84,822,74,726,429,680,919,84,888,565,761,64,857,74,76],
        [84,82,64,63,76,54,43,54,43,54,54,498,600,54,397,661,568,54,658,616,523,54,819,74,912,84,945,82,915,84,948,82,882,84,951,82,919,84,888,885,84,954,82,524,393,472,922,84],
        [496,467,391,602,54,656,570,54,821,74,855,781,723,754,76,64,76,87,87,54,43,43,54,43,43,84,82,496,395,602,54,656,570,54,474,521,516,420,43,821,849,71,818,854,727,76,425,465],
        [389,779,73,883,87,948,82,851,71,74,43,43,73,74,678,780,76,885,87,949,82,915,85,952,82,856,730,76,762,76,850,71,76,87,76,824,678,780,76,885,87,949,82,915,85,852,760,76],
        [171,150,10,103,952,82,169,152,10,849,71,720,422,464,388,63,43,43,63,76,70,10,70,87,76,726,428,467,391,427,390,466,853,782,758,76,724,425,389,465,174,106,681,852,173,147,10,169],
        [152,10,102,167,101,153,10,848,70,679,778,76,881,87,946,82,424,388,464,720,63,760,76,781,677,722,422,850,164,780,70,72,70,76,63,76,76,72,43,43,63,76,10,70,10,70,70,76],
        [76,10,70,43,43,63,76,72,856,678,780,76,885,87,949,82,916,886,87,85,87,76,758,424,722,63,170,151,10,102,678,780,76,754,60,76,76,10,60,63,76,43,43,63,43,43,63,76],
        [54,525,54,823,74,852,726,755,76,64,76,74,43,54,43,54,54,562,520,666,54,516,496,395,602,54,616,54,560,420,43,464,43,821,849,71,430,468,43,393,429,392,469,43,818,724,76,426],
        [389,472,43,852,74,779,73,423,855,74,758,474,43,173,147,10,169,102,152,10,753,60,679,727,76,166,755,60,781,73,75,60,76,10,60,60,76,73,43,73,678,780,76,885,87,949,82,919],
        [85,954,82,888,850,71,87,82,76,43,73,43,73,824,678,780,76,885,87,949,82,919,85,852,760,76,954,82,171,150,10,103,888,848,71,87,82,10,70,87,76,726,428,471,43,391,427,390],
        [472,43,853,782,758,76,423,723,63,676,781,76,852,72,76,76,63,72,856,678,780,76,885,87,949,82,919,85,87,76,758,173,147,10,105,171,150,10,103,885,917,946,81,780,722,423,754,167],
        [153,10,679,101,388,474,43,883,948,916,86,82,87,85,43,10,64,60,76,63,76,87,945,82,87,949,82,919,85,954,82,778,720,421,752,165,676,63,64,60,63,63,76,87,10,60,10,60],
        [76,43,63,43,63,76,54,43,54,54,41,54,43,54,620,498,600,54,397,661,568,54,658,619,497,396,601,54,657,569,54,618,496,395,602,54,656,570,54,474,521,517,821,849,71,818,854,727],
        [76,425,465,389,679,779,76,883,87,948,82,915,85,851,71,74,76,43,43,73,74,678,780,76,885,87,949,82,916,85,953,82,856,730,76,762,76,850,71,76,87,76,824,678,780,76,885,87],
        [949,82,916,85,852,760,76,171,150,10,103,953,82,169,152,10,849,71,720,422,464,388,889,87,919,420,762,63,676,63,64,63,82,43,43,63,76,70,10,70,87,76,726,428,467,391,427,390],
        [466,853,782,758,76,724,425,389,465,174,106,681,852,173,147,10,169,152,10,102,167,101,153,10,848,70,679,778,76,881,87,946,82,913,85,948,82,883,87,950,82,915,85,885,87,952,82,424],
        [388,464,781,722,422,760,76,166,849,70,677,779,76,887,87,920,917,85,954,82,721,421,761,63,825,76,851,165,780,164,850,70,76,70,72,70,76,63,76,82,76,70,63,76,72,43,43,63],
        [76,10,70,10,70,70,76,76,10,70,43,43,63,76,72,856,678,780,76,885,87,949,82,916,85,87,76,758,424,388,464,173,147,10,105,171,150,10,103,721,63,679,168,779,76,755,165,153],
        [10,101,753,60,723,63,76,10,60,76,60,76,10,60,10,60,43,43,63,76,43,43,63,43,43,63,76,54,526,54,824,74,850,726,754,76,64,76,74,43,54,43,54,518,346,52,821,849],
        [71,818,724,76,856,426,467,390,679,779,76,852,758,76,422,883,87,948,82,916,85,952,82,780,730,76,171,150,10,103,762,76,676,465,260,851,71,76,71,43,76,10,70,75,73,74,76,43],
        [43,73,74,678,780,76,885,87,949,82,917,85,953,82,856,730,76,762,76,850,71,76,87,76,824,678,780,76,885,87,949,82,917,85,852,760,76,171,150,10,103,953,82,169,152,10,849,71],
        [720,423,465,389,889,87,919,420,762,63,676,782,76,72,76,63,82,43,43,63,76,70,10,70,87,76,726,429,471,393,427,468,391,853,782,758,76,724,425,466,390,174,106,681,852,173,147,10],
        [169,152,10,102,167,101,153,10,848,70,679,778,76,881,87,946,82,914,85,949,82,884,87,917,85,953,82,886,87,424,389,781,722,422,760,76,465,166,849,70,677,779,76,888,87,919,721,421],
        [761,63,825,76,851,165,780,164,850,70,76,70,72,70,76,63,76,82,76,70,43,63,76,72,43,63,76,10,70,10,70,70,76,76,10,70,43,43,63,76,72,856,678,780,76,885,87,949],
        [82,916,85,87,76,758,424,389,466,173,147,10,105,171,150,10,103,721,63,679,168,779,76,755,165,153,10,101,753,60,723,63,76,10,60,76,60,76,10,60,10,60,43,43,63,76,43,43],
        [63,43,43,63,76,54,54,43,54,519,657,52,915,85,948,82,516,496,395,602,54,570,54,420,43,474,346,52,821,849,71,880,87,949,82,916,85,950,82,818,854,727,76,425,465,389,779,73],
        [851,71,74,43,43,73,74,678,780,76,887,87,921,85,82,76,882,87,951,82,918,85,952,82,883,87,953,82,919,85,888,855,781,723,759,76,425,465,389,851,171,150,10,103,166,153,10,101],
        [680,423,823,76,849,70,677,779,76,87,76,63,76,10,70,10,70,76,43,43,63,76,87,87,82,43,43,54,54,54,54,562,520,664,54,519,821,849,71,818,724,76,429,394,850,71,855,425],
        [470,43,678,780,76,885,87,949,82,920,85,954,82,854,74,754,169,152,10,102,60,10,60,76,76,73,758,173,147,10,169,102,152,10,753,60,679,779,76,727,76,166,755,60,781,76,75,60],
        [76,10,60,60,76,43,73,678,780,76,885,87,949,82,920,85,954,82,887,87,82,76,824,678,780,76,885,87,949,82,920,85,852,760,76,954,82,171,150,10,103,887,87,82,10,70,87,76],
        [726,430,395,428,466,43,393,427,468,43,392,853,782,758,76,424,471,43,722,63,677,780,76,851,72,76,76,63,72,856,678,780,76,885,87,949,82,920,85,87,76,758,173,147,10,105,171,150],
        [10,103,885,917,950,946,81,914,84,777,676,720,420,752,164,474,63,884,87,82,60,63,63,76,76,87,85,945,82,87,949,82,920,85,954,82,778,720,421,752,165,677,474,63,154,60,887,87],
        [82,76,60,76,63,76,87,10,60,10,60,76,43,63,43,63,43,63,76,54,41,54,43,54,522,913,85,946,82,656,52,915,85,948,82,662,500,598,54,658,52,518,498,397,600,54,888,917],
        [85,659,52,886,497,396,601,54,517,621,54,884,919,85,822,950,82,854,660,52,496,395,602,54,516,420,43,622,54,781,727,76,759,76,676,883,86,85,86,75,54,43,54,87,87,85,54,43],
        [54,85,85,43,54,54,54,566,919,85,888,885,950,82,599,85,883,820,852,724,76,756,76,677,849,71,779,76,87,86,87,87,85,85,82,54,54,21,21,10,21,263,944,82,617,614,520,54],
        [661,658,564,54,821,848,71,818,724,76,429,781,426,727,76,497,74,523,54,851,760,76,916,84,950,82,171,104,148,10,568,74,678,920,84,884,883,86,84,82,76,10,70,74,73,74,73,678],
        [780,76,886,87,951,82,918,852,729,76,761,76,171,104,148,10,523,497,74,54,84,10,70,87,82,76,824,678,780,76,885,87,950,82,919,915,84,851,760,76,170,103,149,10,850,72,76,10],
        [70,87,82,76,726,853,781,759,76,723,173,106,680,851,171,148,10,167,102,151,10,165,849,70,677,779,76,883,87,949,82,915,84,887,87,917,954,82,522,496,389,466,423,602,54,570,54,64],
        [63,43,43,54,84,82,76,70,10,70,70,76,76,10,70,76,72,856,678,780,76,886,87,951,82,916,496,521,389,466,602,54,570,54,84,43,43,84,84,87,76,758,174,107,172,146,10,105],
        [171,148,10,104,393,427,469,424,721,63,679,779,76,755,166,151,10,882,87,948,82,915,84,889,87,916,954,82,496,521,602,54,570,54,84,84,84,82,60,76,76,63,885,916,84,946,82,87],
        [950,82,919,915,84,953,82,524,498,422,389,600,54,568,54,472,888,84,916,84,82,43,43,43,54,84,82,63,524,467,498,43,54,43,915,84,949,82,886,87,918,84,82,10,60,10,60,10],
        [60,76,76,498,600,54,524,54,820,74,563,41,567,54,915,84,949,82,886,84,918,84,82,54,664,498,600,54,524,54,820,74,563,41,570,54,915,84,949,82,886,84,918,84,82,54,566,821],
        [848,71,818,724,76,429,849,71,782,427,726,76,496,74,522,54,854,74,756,172,105,146,10,167,151,10,102,754,60,677,727,76,60,76,10,60,10,60,76,73,74,73,678,780,76,886,87,951],
        [82,853,74,921,87,82,76,824,678,780,76,885,87,950,82,919,850,72,754,856,76,912,85,87,76,82,76,726,853,781,759,76,723,173,106,680,851,171,148,10,167,102,151,10,165,849,70,677],
        [779,76,883,87,949,82,314,72,721,428,761,76,913,85,951,82,885,87,919,780,826,76,850,72,76,72,82,63,76,76,70,10,70,70,76,76,10,70,76,72,856,678,780,76,886,87,951,82],
        [916,722,914,85,890,87,954,82,599,525,54,496,74,84,85,76,87,76,758,174,107,172,146,10,105,171,148,10,104,393,427,469,424,721,63,679,779,76,755,166,151,10,882,87,948,82,886,87],
        [918,951,82,914,85,889,87,954,82,780,722,63,76,87,82,60,76,76,63,885,918,951,84,777,676,720,421,752,164,154,60,912,84,87,60,76,63,76,76,87,87,950,82,919,914,85,953,82],
        [780,722,423,754,167,151,10,679,102,887,87,917,166,470,63,613,915,85,345,82,954,82,499,561,41,599,54,523,54,563,498,41,84,84,525,54,84,85,60,82,10,76,60,76,63,76,87,82],
        [63,524,471,43,498,43,54,562,41,423,917,84,950,82,887,87,82,43,10,60,10,60,10,60,76,76,54,498,600,54,397,661,568,54,658,616,523,54,819,74,914,84,948,82,918,84,886,852],
        [756,76,951,82,885,84,919,84,82,87,82,496,395,602,54,656,570,54,474,521,516,420,43,821,848,71,818,854,726,76,426,466,389,779,73,851,71,74,43,43,73,74,678,780,76,886,87,951],
        [82,918,852,729,76,761,76,916,85,171,104,148,10,888,87,82,10,70,87,82,76,824,678,780,76,885,87,950,82,919,915,85,851,760,76,170,103,149,10,850,72,76,10,70,87,82,76,726],
        [428,467,391,427,390,466,853,781,759,76,723,424,388,464,173,106,680,851,171,148,10,167,102,151,10,165,849,70,677,779,76,883,87,949,82,914,85,952,82,886,87,918,314,72,721,421,762,63],
        [916,85,888,954,82,826,87,345,52,676,63,720,63,76,82,63,76,82,76,70,10,70,70,76,76,10,70,43,43,63,76,72,856,678,780,76,886,87,951,82,916,85,87,76,758,424,722,63],
        [171,104,148,10,678,780,76,754,164,154,60,883,87,949,82,916,886,87,85,87,60,76,76,10,60,63,76,43,43,63,43,43,63,76,54,525,54,823,74,852,726,755,76,64,76,74,43,54],
        [43,54,54,562,521,516,666,54,496,395,602,54,616,54,560,420,43,464,43,821,848,71,430,468,43,393,818,724,76,852,74,423,474,43,388,779,73,855,74,758,882,87,948,82,917,85,953,82],
        [887,87,82,76,43,73,678,780,76,886,87,951,82,920,85,82,76,43,73,824,678,780,76,885,87,950,82,919,85,82,76,726,428,471,43,391,427,390,472,43,853,781,759,76,423,723,63,76],
        [63,72,856,678,780,76,886,87,951,82,920,85,82,76,758,174,107,172,146,10,105,171,148,10,104,885,918,946,81,780,722,423,754,167,151,10,679,915,948,884,84,82,85,87,64,60,76,63],
        [76,87,87,950,82,919,85,82,10,60,10,60,10,60,76,43,63,43,63,76,54,43,54,54,41,54,43,54,620,498,600,54,397,661,568,54,658,619,345,52,497,396,601,54,657,569,54,618],
        [496,395,602,54,656,570,54,474,521,517,821,848,71,818,854,726,76,426,466,389,423,464,680,778,76,850,71,883,87,949,82,915,85,952,82,781,762,76,676,730,76,851,171,104,148,10,260,420],
        [779,73,71,73,71,10,70,76,76,74,76,43,73,43,43,73,74,678,780,76,886,87,951,82,917,85,918,851,729,76,761,76,170,103,149,10,887,87,82,10,70,87,82,76,824,678,780,76],
        [885,87,950,82,916,85,852,760,76,171,104,148,10,919,954,82,850,72,76,82,10,70,87,76,726,428,467,391,427,390,466,853,781,759,76,723,424,388,464,173,106,680,851,171,148,10,167,102],
        [151,10,165,849,70,677,779,76,883,87,949,82,915,85,887,87,917,85,82,76,70,10,70,70,76,76,10,70,43,43,63,76,72,856,678,780,76,886,87,951,82,916,85,87,76,758,424,388],
        [464,721,63,172,105,146,10,679,169,150,10,779,76,755,166,102,882,87,948,82,886,87,917,85,954,82,87,10,60,76,60,76,10,60,43,43,63,76,43,43,63,43,43,63,76,54,526,54],
        [824,74,850,917,84,950,82,890,84,82,74,43,54,43,54,518,346,52,821,848,71,818,724,76,856,427,468,391,425,466,680,778,76,853,850,71,728,76,883,87,949,82,916,85,953,82,888,423],
        [389,781,762,76,676,173,106,421,780,76,920,87,884,86,82,73,10,70,76,75,43,73,82,74,76,43,73,43,43,73,74,678,780,76,886,87,951,82,918,85,82,76,824,678,780,76,885,87],
        [950,82,917,85,852,760,76,171,104,148,10,887,87,82,10,70,87,76,726,429,471,393,427,468,391,853,781,759,76,723,424,389,466,173,106,680,851,171,148,10,167,102,151,10,165,849,70,677],
        [779,76,883,87,949,82,916,85,953,82,887,87,917,85,82,76,70,10,70,70,76,76,10,70,43,43,63,76,72,856,678,780,76,886,87,951,82,918,85,82,76,758,424,389,466,721,63,172],
        [105,146,10,679,169,150,10,779,76,755,166,102,882,87,948,82,915,85,889,87,916,85,82,10,60,76,60,76,10,60,43,43,63,76,43,43,63,43,43,63,76,54,54,43,54,52,54,562],
        [521,664,54,519,912,85,946,82,914,85,948,82,916,85,888,950,82,917,85,887,821,848,71,818,724,76,429,394,849,71,880,87,951,82,918,85,886,952,82,782,427,468,43,392,425,470,43,726],
        [76,391,681,854,760,76,678,779,76,853,74,76,76,756,421,778,73,87,73,76,76,43,73,43,73,87,82,43,73,678,780,76,849,71,87,76,852,756,76,883,87,953,82,920,85,884,777,720],
        [424,471,43,396,63,43,63,76,87,82,87,82,82,54,41,54,43,54,522,657,52,915,85,949,82,916,85,888,950,82,662,499,599,54,519,659,52,497,396,601,54,517,886,918,85,622,570,54],
        [660,52,54,52,85,54,43,54,54,54,566,883,820,852,724,76,756,76,677,920,85,599,85,728,780,76,760,76,816,501,74,516,560,74,54,54,87,86,86,87,87,85,54,82,54,21,10,21],
        [21,266,945,82,617,614,520,54,661,658,564,54,912,84,947,82,914,84,949,82,915,84,950,82,821,818,724,76,429,782,427,726,76,496,74,522,54,852,758,76,918,84,883,86,82,74,73,74],
        [73,678,780,76,885,87,917,850,760,76,169,314,72,261,886,84,82,71,70,87,82,76,882,87,920,953,82,525,499,395,599,54,567,54,885,84,917,890,84,310,240,260,853,72,209,521,108,392],
        [496,466,389,602,54,570,54,346,21,366,21,82,43,43,54,43,10,84,21,21,21,82,82,43,54,84,82,498,600,54,524,54,820,74,397,913,84,948,82,880,87,949,82,660,567,54,886,84],
        [917,84,82,496,395,602,54,612,526,54,824,74,726,678,428,561,41,569,54,754,850,76,74,64,63,64,76,54,43,54,43,54,664,498,600,54,524,54,820,74,397,913,84,948,82,880,87,949],
        [82,663,497,396,601,54,613,525,54,822,74,726,429,680,560,41,916,84,952,82,883,87,918,562,758,64,854,74,76,84,82,64,63,76,54,43,54,563,263,309,42,824,855,74,754,887,87,916],
        [724,64,676,782,76,74,76,82,76,726,430,853,779,761,76,721,425,471,392,467,678,421,171,849,148,104,167,210,10,242,260,562,41,917,84,884,922,84,87,82,41,21,70,10,70,76,70,63],
        [64,63,43,63,63,76,74,885,87,916,953,82,889,84,85,82,63,76,41,54,43,54,566,821,818,724,76,429,782,427,726,76,496,74,522,54,854,74,756,564,780,679,425,498,74,915,84,950],
        [82,884,87,917,889,84,310,240,260,209,954,82,108,171,150,10,103,164,755,60,76,60,10,60,10,21,21,21,82,82,73,76,74,54,76,73,74,73,678,780,76,885,87,917,951,82,852,760],
        [76,501,74,602,54,526,54,42,87,82,76,824,678,780,76,885,87,917,951,82,851,72,754,856,76,890,87,912,85,87,76,82,76,726,853,780,760,76,722,172,311,72,679,850,152,106,169,429],
        [105,208,10,244,264,104,209,10,243,263,779,150,103,210,10,242,262,168,312,72,678,721,428,825,76,849,148,102,211,10,241,345,21,261,365,21,560,41,500,397,471,393,422,466,598,54,522,54],
        [913,84,887,949,82,917,84,882,87,82,82,63,63,43,63,43,54,21,21,10,70,76,63,76,76,70,21,21,10,70,72,21,21,10,21,21,10,63,70,10,70,76,76,70,76,72,880,87],
        [947,82,882,87,920,949,82,913,85,885,87,917,952,82,915,85,365,211,311,21,886,87,82,21,82,82,82,76,54,498,600,54,397,661,568,54,658,616,523,54,819,74,915,84,950,82,884,84],
        [917,84,82,496,395,602,54,656,570,54,474,521,516,420,43,821,818,854,724,76,427,466,390,423,779,73,851,756,76,263,388,464,310,72,781,73,75,43,43,71,74,73,43,43,73,74,678,780],
        [76,885,87,917,953,85,852,760,76,313,72,171,915,85,886,87,82,70,87,82,76,824,678,780,76,885,87,917,953,85,851,72,754,856,76,87,76,82,76,726,428,467,391,427,390,466,853,780],
        [760,76,722,423,679,172,311,72,850,152,106,169,388,464,105,208,10,244,264,104,209,10,243,263,422,720,63,677,778,76,314,72,345,52,761,63,779,150,826,76,848,72,76,70,72,76,63,21],
        [21,10,21,21,10,43,43,70,10,70,76,70,64,63,76,72,880,87,947,82,882,87,920,949,82,913,85,885,87,917,953,85,915,85,365,211,311,21,886,87,82,21,82,82,82,43,43,63],
        [43,43,63,76,54,525,54,823,74,852,917,84,884,946,82,84,82,74,43,54,43,54,54,562,664,54,616,523,54,262,819,74,241,41,211,107,311,21,243,41,105,209,170,10,757,60,103,313],
        [21,525,394,496,469,43,148,40,852,70,720,63,76,54,43,41,10,21,10,10,21,41,496,395,602,54,560,525,516,666,54,420,43,464,43,912,85,947,82,914,85,949,82,915,85,950,82,916],
        [85,951,82,885,309,82,821,818,852,74,724,76,778,752,422,474,43,73,73,76,87,851,760,76,170,107,678,780,76,87,76,10,70,87,850,756,76,778,720,421,474,43,63,63,76,87,87,309],
        [208,240,260,917,85,82,21,21,21,82,54,41,54,43,54,54,43,54,620,498,600,54,397,661,568,54,658,619,497,396,601,54,657,569,54,618,496,395,602,54,656,570,54,474,521,517,821,818],
        [854,724,76,427,466,390,423,388,464,777,73,853,781,759,76,727,76,173,421,680,851,171,108,779,73,263,310,72,817,73,883,87,918,952,85,915,85,886,87,82,82,71,10,70,76,76,73,70],
        [75,74,43,43,73,43,43,73,74,678,780,76,885,87,917,954,85,852,760,76,313,72,886,87,85,87,82,76,824,678,780,76,885,87,917,954,85,886,848,72,87,85,82,76,726,428,467,391],
        [427,390,466,853,780,760,76,722,423,679,172,311,72,850,152,106,169,388,464,105,208,10,244,264,104,209,10,243,262,213,103,345,52,422,779,150,102,210,10,241,51,314,21,211,149,10,168,10],
        [70,21,10,70,72,63,10,51,51,21,10,21,21,10,43,43,70,10,70,76,70,64,63,76,72,880,87,947,82,882,87,920,914,85,952,82,886,87,917,85,82,82,43,43,63,43,43,63],
        [76,54,526,54,824,74,850,918,84,883,84,82,74,43,54,43,54,518,345,52,821,818,724,76,856,429,471,425,390,466,782,726,76,424,389,681,852,758,76,779,73,421,173,264,780,850,73,76],
        [75,71,70,73,753,677,780,76,74,76,76,76,43,73,75,43,43,73,43,73,74,678,780,76,885,87,917,85,82,76,824,678,780,76,885,87,917,85,82,76,726,429,471,393,427,468,391,853],
        [780,760,76,722,423,465,172,311,72,679,850,152,106,169,389,105,208,10,244,264,104,209,10,243,262,213,103,346,52,366,212,102,312,21,242,261,365,211,147,10,165,150,10,779,70,72,70,21],
        [52,51,21,10,21,52,10,51,51,21,10,21,21,10,43,70,10,70,76,76,70,43,63,76,72,880,87,947,82,913,85,884,87,917,85,82,43,43,63,43,43,63,76,54,54,43,54,519],
        [311,241,261,918,884,950,82,854,210,915,84,778,762,76,848,165,102,152,10,818,71,70,10,70,76,87,21,87,85,82,21,21,52,54,54,562,664,54,913,85,948,82,916,85,951,82,917,85],
        [884,854,310,82,619,497,396,601,54,561,526,518,665,54,816,74,781,759,76,851,171,108,680,817,74,780,170,107,679,850,169,818,74,722,425,472,43,395,63,43,63,76,70,76,76,10,70,87],
        [76,10,70,76,87,54,41,54,43,54,519,919,85,822,883,820,724,76,680,852,756,76,677,881,86,313,82,954,82,760,780,76,728,76,816,74,87,86,86,87,86,87,82,87,54,87,82,54],
        [43,54,522,658,52,916,85,951,82,917,85,884,854,310,82,663,498,600,54,518,397,660,52,919,85,822,622,560,496,395,602,54,516,662,54,817,74,759,76,679,779,76,848,168,105,260,212,71],
        [240,883,87,82,21,71,70,70,87,76,54,43,54,54,52,87,43,54,54,566,599,85,920,85,822,882,819,724,76,757,676,782,76,87,76,86,87,82,87,54,87,82,54,21,21]])
    revert hh
    decide +kernel
  · have hh := replay (List.flatten [
        [245,242,148,10,265,262,168,10,437,434,340,32,457,203,153,10,173,10,102,408,31,241,261,454,360,32,305,20,343,32,363,32,947,82,307,20,345,32,365,32,916,951,82,101,308,20,432,452],
        [202,240,154,10,260,174,10,409,31,346,32,366,32,914,953,82,717,813,691,791,76,590,489,853,759,76,887,86,660,566,54,710,618,65,520,64,54,86,65,755,662,65,564,884,614,522,54,714],
        [65,64,85,87,54,76,54,65,76,87,86,82,10,10,31,32,32,20,82,306,363,21,20,32,10,10,10,31,460,306,363,21,100,169,206,10,21,20,20,32,362,203,153,10,173,10,102,307],
        [21,345,32,357,408,32,812,850,73,945,83,241,261,202,101,240,154,10,260,174,10,308,21,432,853,73,462,32,807,712,76,760,63,688,613,657,794,76,718,76,918,86,885,86,953,83,520,54],
        [562,54,64,65,65,76,73,32,10,10,10,21,10,10,73,32,10,21,32,306,343,21,363,21,454,100,149,206,10,21,20,20,32,32,440,306,343,21,363,21,452,100,149,206,10,21,20,20],
        [32,32,342,363,21,458,203,153,10,173,10,102,307,21,949,82,337,453,408,32,755,62,850,72,690,659,618,715,65,806,762,62,918,86,564,54,521,484,590,54,65,54,64,76,52,65,76,32],
        [32,10,21,32,32,341,21,102,204,10,366,21,309,21,432,31,32,10,268,341,21,102,204,10,356,309,21,432,31,32,21,10,170,620,658,51,437,434,340,32,457,454,360,32,203,153,10,165],
        [102,307,21,345,32,365,32,951,82,916,408,32,525,487,587,54,561,41,485,589,54,716,65,889,86,753,61,86,54,54,41,82,10,10,21,306,359,100,169,20,206,10,21,20,21,32,203,153],
        [10,165,102,408,31,525,487,587,54,561,41,485,589,54,716,65,754,61,65,54,54,41,10,10,31,306,343,21,359,460,32,100,149,206,10,21,20,20,21,32,440,306,343,21,359,462,32,883],
        [951,83,100,149,206,10,21,20,20,83,21,32,342,359,456,32,203,153,10,165,102,307,21,337,461,32,408,32,946,83,357,525,487,587,54,561,41,485,589,54,716,65,754,61,65,54,54,41],
        [21,32,10,10,21,21,32,51,10,102,204,10,346,21,309,21,432,410,32,205,154,10,100,243,265,174,10,366,21,452,31,32,164,356,462,32,31,21,10,10,10,21,32,10,248,102,204,10],
        [336,309,21,442,32,410,32,205,144,100,247,10,265,174,10,366,21,452,31,32,164,356,462,32,31,21,10,10,10,21,21,10,150,265,262,168,10,437,434,340,32,363,21,458,203,145,173,10],
        [521,565,40,102,307,21,949,82,345,32,453,408,32,365,21,916,951,82,249,10,261,202,101,144,250,10,260,174,10,519,616,54,664,50,484,590,54,890,85,709,753,622,54,85,65,65,54,40],
        [10,10,10,21,10,82,32,10,40,10,21,32,306,339,363,21,452,100,149,20,206,10,21,20,32,21,32,440,306,339,363,21,454,100,149,20,206,10,21,20,32,21,32,342,457,203,145,173],
        [10,521,565,40,102,408,31,249,10,261,454,360,32,305,20,339,363,32,947,82,307,20,337,755,62,850,72,690,659,614,715,65,806,762,62,484,590,54,65,54,76,50,65,76,32,32,306,363],
        [21,20,32,10,10,40,10,31,460,306,363,21,100,169,206,10,21,20,20,32,362,203,145,173,10,521,565,40,102,307,21,337,357,408,32,945,83,249,10,261,202,101,144,250,10,260,174,10],
        [519,616,54,664,50,484,590,54,709,753,622,54,566,40,54,65,65,54,40,10,10,10,21,10,32,32,10,40,10,21,32,32,341,102,204,10,366,21,309,21,442,32,31,10,21,268,341,102],
        [204,10,356,309,21,442,32,31,21,10,21,170,437,434,340,32,359,456,32,203,145,165,102,307,21,345,32,461,32,810,408,32,851,73,946,83,357,249,10,269,10,202,101,144,250,10,164,270],
        [10,308,21,432,854,73,758,711,688,621,65,665,65,794,76,752,522,568,64,54,54,76,76,63,76,32,10,10,10,21,21,73,10,10,10,21,21,306,339,359,462,32,883,951,83,100,149,20],
        [206,10,21,20,83,21,21,32,440,306,339,359,460,32,100,149,20,206,10,21,20,21,21,32,342,457,454,360,32,203,145,165,102,307,21,337,365,32,951,82,918,82,713,757,62,810,848,72],
        [76,72,62,32,10,10,10,21,306,359,100,169,20,206,10,21,20,21,32,203,145,165,102,408,31,249,10,269,10,460,306,359,20,21,32,362,305,20,339,359,307,20,337,357,945,83,101,308],
        [20,442,32,462,32,947,83,202,144,250,10,164,270,10,409,31,336,356,922,617,614,520,54,561,40,661,564,54,809,806,712,76,753,62,912,86,886,916,86,953,83,882,917,754,854,76,693,86],
        [62,86,81,83,83,690,715,65,759,65,850,484,521,590,54,65,64,64,76,76,849,72,913,87,885,950,83,812,690,715,65,752,62,76,76,714,759,65,854,790,76,73,76,76,83,487,587,54],
        [714,65,756,810,852,76,793,75,523,54,754,62,692,65,76,76,65,54,486,588,54,718,65,693,65,804,752,62,86,76,54,620,486,588,54,708,693,65,814,76,855,73,752,666,65,75,76,65],
        [54,660,51,522,664,713,486,588,54,752,693,65,814,76,75,65,54,65,566,809,806,712,76,755,852,76,587,517,561,486,691,65,713,76,62,54,54,54,65,65,690,711,755,858,76,484,521,64],
        [590,54,65,64,65,65,76,849,72,913,87,885,917,85,953,83,881,81,83,83,54,54,83,32,32,10,10,31,20,32,32,32,32,32,10,10,10,31,32,10,10]])
    revert hh
    decide +kernel
  · have hh := replay (List.flatten [
        [233,230,136,10,265,262,168,10,437,434,340,32,398,342,32,112,30,138,10,456,362,32,170,10,396,295,114,30,215,10,140,10,172,10,818,70,850,70,454,344,32,364,32,753,62,395,115,30],
        [913,80,787,683,726,758,62,524,887,87,945,80,785,680,723,520,616,54,660,50,65,64,62,76,87,64,62,76,87,30,30,32,30,30,30,294,396,32,141,115,454,364,32,172,30,661,50,215],
        [10,138,112,565,40,484,590,54,50,54,10,30,30,10,30,32,440,294,396,32,457,364,32,454,753,62,439,293,397,32,142,116,214,10,170,10,140,659,50,114,216,10,172,10,663,50,566,487],
        [337,20,452,366,32,524,755,62,139,561,40,587,54,666,50,589,621,54,729,65,678,62,65,50,30,42,32,40,54,10,30,10,30,32,339,525,617,487,562,42,587,54,523,657,569,54,116,50],
        [142,10,174,10,50,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,170,112,50,10,50,54,54,566,519,917,914,820,87,849,73,684,757,62,724,65,682,759,62,725],
        [62,944,80,788,680,727,62,886,87,822,87,760,62,850,73,678,785,76,888,87,824,87,856,954,87,851,588,562,487,42,54,54,85,87,76,76,76,87,76,76,786,888,87,849,73,682,759,62],
        [725,62,819,75,854,954,87,826,87,677,850,73,87,76,76,76,87,920,786,888,87,849,73,682,759,62,725,62,819,75,944,858,87,76,87,76,87,822,848,70,949,852,87,589,563,486,42,622],
        [54,75,54,75,788,685,756,62,724,65,886,87,820,852,137,112,70,10,70,75,87,76,87,87,42,54,54,42,32,32,358,852,73,140,114,216,10,172,10,663,50,566,459,32,30,54,10,30],
        [32,32,342,457,454,360,32,617,614,520,54,560,42,661,564,54,917,914,820,87,944,80,950,788,886,87,822,87,174,116,214,10,138,10,172,114,295,216,10,140,10,338,20,396,32,364,32,757],
        [62,723,64,682,728,62,761,62,850,73,678,294,62,20,76,76,20,10,80,10,80,87,854,681,755,62,726,64,525,487,587,54,567,54,659,114,50,140,10,172,10,50,54,54,64,824,759,76],
        [723,64,788,76,87,826,788,723,759,76,64,76,87,730,851,849,396,338,364,32,568,42,755,62,295,524,486,588,54,658,116,50,142,10,70,54,54,42,32,32,73,725,755,62,486,523,589,54],
        [569,54,657,50,54,64,64,76,722,755,62,64,76,76,87,786,888,87,685,752,62,721,64,949,856,87,946,683,754,62,725,64,681,141,115,215,10,171,10,585,484,526,54,64,54,50,10,80],
        [76,76,87,850,820,70,396,338,364,32,568,42,756,62,295,524,486,588,54,658,116,50,142,10,174,10,50,54,54,42,32,32,73,87,76,87,920,786,888,87,685,752,62,721,64,949,856,87],
        [946,683,754,62,725,64,681,755,62,525,487,587,54,567,54,659,114,50,140,10,169,10,80,54,54,64,76,76,87,850,820,70,826,87,393,292,336,366,32,42,32,32,73,87,76,87,822,848],
        [70,949,852,87,681,755,62,726,64,525,487,587,54,567,54,659,114,50,140,10,172,10,50,54,54,64,819,817,174,116,214,10,138,10,854,70,297,173,115,215,10,139,10,295,172,114,337,20],
        [395,32,363,32,755,62,728,76,787,76,888,87,945,684,758,62,857,87,682,525,487,587,54,659,50,54,54,64,76,76,87,10,70,20,10,70,20,10,70,787,729,76,753,63,76,87,754,727],
        [62,63,76,788,886,87,820,851,70,785,487,684,889,87,817,522,590,54,570,54,853,70,74,74,87,76,74,87,87,87,87,488,586,54,522,54,563,42,485,589,54,525,54,722,64,565,42,612],
        [366,296,394,32,340,364,294,568,42,662,396,32,338,173,115,140,50,172,20,50,10,50,32,54,32,42,32,32,42,54,54,54,486,588,54,659,50,562,522,666,54,516,484,590,54,616,54,818],
        [75,173,115,215,10,139,10,295,337,42,395,32,363,32,755,62,722,65,560,339,42,293,397,32,365,32,682,62,850,727,65,823,70,76,76,32,54,20,10,50,54,54,42,54,54,656,50,620],
        [486,588,54,661,50,562,522,519,664,54,817,75,174,116,214,10,138,10,297,336,42,394,32,362,32,753,62,721,65,296,338,42,294,396,32,364,32,757,62,678,62,727,65,518,339,42,680,62],
        [293,397,32,453,365,32,682,62,851,822,70,76,76,32,32,42,32,32,20,10,50,54,42,54,54,522,721,65,662,488,586,54,171,113,50,10,50,54,566,917,914,820,87,686,944,80,950,788],
        [684,753,62,724,65,681,755,62,726,65,886,87,822,87,680,174,116,214,10,138,10,172,114,295,216,10,140,10,338,20,396,32,364,32,762,62,730,62,339,292,169,30,20,20,62,20,10,80],
        [10,80,76,76,76,87,854,588,518,562,725,65,487,683,754,62,728,65,887,85,664,54,760,681,365,295,395,32,339,337,42,363,32,62,32,32,62,65,65,76,54,54,54,85,87,76,786,820],
        [75,682,755,62,726,65,888,87,679,823,87,851,952,87,759,76,587,65,396,338,364,32,518,295,562,42,486,516,337,42,292,395,32,565,42,666,54,590,54,85,32,42,54,32,42,32,73,76],
        [76,76,87,920,786,820,75,890,87,826,87,682,755,62,726,65,851,954,87,395,337,365,32,516,565,42,484,297,42,20,54,42,32,73,76,76,87,822,848,70,589,519,563,724,65,488,785,75],
        [819,851,70,75,87,54,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,614,520,54,567,42,662,917,914,820,87,850,73,944,80,788,852,73,685,755,62,724,64,678,759],
        [62,524,486,729,64,588,54,658,116,50,142,10,951,80,174,10,50,54,54,64,76,76,87,786,888,87,849,73,683,757,62,726,64,525,487,587,54,659,114,50,140,10,948,80,826,87,850,73],
        [87,54,54,64,76,87,920,786,888,87,849,73,683,757,62,726,64,525,487,587,54,659,114,50,140,10,172,10,50,54,54,64,76,87,822,848,70,949,852,87,885,83,681,758,62,727,64,524],
        [486,588,54,658,116,50,142,10,174,10,50,54,54,64,753,63,785,76,819,725,76,757,63,683,788,76,858,87,944,890,83,729,76,816,487,524,588,54,658,116,50,142,10,80,54,42,74,87],
        [87,76,87,788,685,755,62,724,64,886,87,820,851,70,682,758,62,524,486,588,54,658,116,50,142,10,174,10,50,54,54,64,76,87,76,87,87,54,486,523,656,52,54,42,54,660,52,519],
        [487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,823,75,918,517,485,365,292,398,32,853,73,788,75,944,912,80,87,87,32,42,54,42,87,54,65,76],
        [54,54,292,398,32,850,73,141,115,215,10,171,10,660,50,336,442,32,140,114,362,356,662,50,566,488,216,10,172,10,487,663,50,617,614,520,54,562,40,588,54,524,54,725,64,755,63,666],
        [50,138,50,485,678,64,758,63,564,40,681,64,819,857,70,789,76,922,87,944,83,87,76,40,587,54,50,588,518,562,484,620,54,725,65,755,63,729,65,818,75,682,679,853,73,821,75,113],
        [40,139,10,666,50,760,218,10,228,260,174,10,50,10,10,65,65,76,40,54,54,50,40,40,54,32,20,10,30,32,10,30,32,32,32,460,294,396,32,338,849,73,142,116,214,10,170,10],
        [657,50,141,115,659,50,215,10,171,10,140,661,50,114,216,10,172,10,663,50,566,487,366,359,617,614,520,54,562,40,588,54,524,54,725,64,756,63,666,50,138,50,485,678,64,759,63,564],
        [40,681,64,821,856,70,789,76,922,87,944,83,87,76,40,587,54,50,588,518,562,484,620,54,725,65,756,63,729,65,113,40,139,10,819,70,682,678,853,73,666,50,760,218,10,228,260,174],
        [10,50,10,10,65,65,76,40,54,54,50,32,42,40,54,10,30,10,30,10,30,32,32,362,753,63,617,614,520,54,661,658,564,54,590,522,54,722,64,757,63,725,64,680,728,64,396,63],
        [852,73,760,63,566,54,524,485,588,54,116,50,142,10,174,10,30,54,64,63,50,486,588,54,524,54,173,115,140,50,215,10,170,112,292,341,20,356,398,32,30,20,20,10,50,10,50,54],
        [664,486,588,54,524,54,721,64,756,63,663,485,589,54,174,116,214,10,138,10,172,114,216,10,140,10,295,396,338,357,563,42,570,54,681,64,725,64,63,20,32,30,20,10,50,10,50,54],
        [563,359,393,43,917,914,820,87,853,73,682,727,64,760,63,679,786,76,946,113,889,80,138,218,10,174,10,40,80,80,87,63,76,786,853,73,946,679,728,64,821,890,87,816,75,87,76,76],
        [87,87,920,786,853,73,946,679,728,64,821,760,63,819,75,87,76,76,87,87,822,848,70,949,888,83,852,87,683,726,64,679,760,63,396,338,295,42,32,32,83,63,76,788,851,73,682,727],
        [64,889,87,817,75,87,76,87,87,42,54,54,566,917,914,820,87,852,73,686,944,80,788,855,73,950,684,721,64,756,63,680,723,64,758,63,677,786,76,889,87,825,87,395,337,357,726,294],
        [523,485,589,54,561,42,54,54,64,32,63,32,32,73,76,76,76,87,87,76,786,852,73,946,682,723,64,758,63,888,87,856,87,819,587,525,54,561,341,42,292,398,32,83,32,54,75,76],
        [76,87,87,920,786,852,73,946,682,723,64,758,63,888,87,856,87,819,587,525,54,561,341,42,292,398,32,83,32,54,75,76,76,87,87,822,848,70,949,852,87,396,338,358,757,63,683,295],
        [728,722,64,760,63,887,83,681,525,487,587,54,563,561,42,523,54,64,54,54,64,63,63,32,76,32,32,83,788,685,886,87,820,851,70,785,681,723,64,758,63,726,76,395,63,855,73,950],
        [677,890,87,816,75,87,76,87,76,87,87,76,87,87,54,486,588,54,659,50,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,854,73,950,339,42,293,397,32,919,824,683,725],
        [64,759,63,786,676,819,75,73,76,87,76,73,83,32,87,32,42,484,590,54,818,75,850,73,821,75,853,73,173,115,215,10,139,10,560,525,516,666,54,172,114,296,216,10,140,10,396,338],
        [357,292,757,63,723,65,680,761,63,728,113,20,171,10,218,10,228,142,10,30,10,63,76,20,20,32,30,20,10,50,54,42,54,10,50,54,54,54,656,50,720,65,755,63,620,486,588,54],
        [661,50,562,664,54,723,65,758,63,725,65,680,394,63,849,73,819,75,854,73,950,822,75,918,786,73,914,946,113,889,80,138,218,10,174,10,40,80,80,87,87,87,87,63,54,54,522,723],
        [65,758,63,658,53,725,65,680,394,63,849,73,759,63,816,75,851,73,818,75,853,73,785,76,947,886,87,855,87,917,823,87,678,787,76,913,113,138,218,10,174,10,50,80,80,87,76,819],
        [659,567,54,585,54,53,75,87,87,63,54,32,32,114,216,10,140,10,436,30,264,171,10,659,50,849,70,440,455,364,32,340,20,292,398,32,30,32,30,342,457,454,360,32,294,338,20,396],
        [32,364,32,757,62,678,62,292,113,20,174,10,823,70,617,854,70,918,952,80,87,87,50,20,20,294,396,32,338,360,356,141,174,10,615,821,70,664,50,520,54,566,40,54,50,30,32,20],
        [32,32,395,357,337,294,461,32,759,63,724,618,141,174,10,681,521,560,666,54,484,590,54,50,40,54,64,60,30,65,63,20,32,32,30,32,112,218,10,228,142,10,440,30,342,294,361,172],
        [20,454,662,50,398,32,336,853,70,356,32,20,32,30,166,460,30,398,32,854,73,336,366,20,32,32,20,20,32,10,10,10,268,114,216,10,140,10,436,30,267,113,217,10,229,141,10,438],
        [30,342,296,361,169,20,457,398,32,336,174,10,615,663,50,822,70,854,70,520,54,566,40,54,50,32,30,169,457,30,398,32,336,165,365,20,520,566,42,458,30,32,42,20,32,20,20,32],
        [10,10,167,440,459,30,358,340,20,292,398,32,30,32,32,342,457,395,365,32,337,521,565,42,294,453,754,62,141,164,112,30,10,10,30,32,20,42,32,30,460,294,396,32,338,362,20,366],
        [32,521,564,42,755,62,141,164,112,218,10,228,397,32,30,10,10,10,30,42,32,32,362,294,338,20,396,32,852,73,358,292,113,20,164,341,20,218,10,228,142,10,20,10,10,20,32,20],
        [32,32,10,10,170,437,434,340,32,398,342,32,112,30,138,10,458,30,360,168,396,755,63,295,114,30,215,10,140,10,166,460,30,620,658,53,722,63,344,32,358,757,63,395,525,487,587,54],
        [561,43,485,589,54,724,63,115,30,216,10,229,141,10,165,269,10,394,293,432,565,43,524,54,43,32,32,30,10,10,54,54,43,30,32,53,10,32,30,10,32,30,294,396,32,141,115,460],
        [30,358,855,73,757,63,950,166,683,215,10,138,112,339,20,343,32,218,10,887,83,164,270,10,914,81,436,30,786,73,818,920,87,946,83,87,87,10,10,30,76,30,87,32,10,30,32,440],
        [294,396,32,457,364,32,140,114,216,10,166,455,30,32,10,10,30,358,852,73,460,32,757,63,683,855,73,950,887,83,439,785,73,947,913,81,83,87,339,617,614,520,54,722,64,680,759,63],
        [723,64,679,760,63,661,588,568,54,728,64,524,54,64,51,664,486,588,54,216,51,524,54,563,42,64,54,566,917,914,820,87,788,73,826,87,944,81,87,947,83,87,948,83,816,784,75,87],
        [87,54,63,63,486,588,54,659,51,562,522,666,54,516,820,75,788,73,912,213,112,142,10,20,10,81,87,54,42,54,54,658,53,722,65,680,759,63,620,562,664,54,486,522,588,54,823,75],
        [788,73,912,213,112,142,10,20,10,81,87,42,54,54,663,53,822,75,728,65,522,566,788,73,912,213,112,142,10,20,10,81,87,54,54,63,32,87,76,32,32,342,457,454,360,32,617,614],
        [520,54,560,42,661,564,54,588,524,54,568,54,215,51,487,658,721,64,587,216,51,486,613,525,54,366,296,394,32,340,364,294,396,32,338,363,293,397,32,142,116,168,140,114,166,139,113,217],
        [10,165,269,10,138,112,337,20,32,10,30,10,10,30,10,10,30,10,10,30,32,42,32,32,42,32,32,42,54,54,51,54,54,51,488,586,54,522,54,563,42,485,589,54,525,54,722,64],
        [565,42,214,51,612,366,296,394,32,340,364,294,568,42,662,51,54,32,42,32,32,42,54,54,54,486,588,54,659,51,562,522,666,54,516,484,590,54,616,54,818,75,560,337,42,295,395,32],
        [363,32,755,62,722,65,339,42,293,397,32,365,32,682,62,850,727,65,822,952,87,760,76,787,72,87,76,76,32,32,54,54,54,42,54,54,620,486,588,54,817,75,656,50,662,517,569,54],
        [658,218,51,165,115,50,141,10,396,338,292,361,32,52,52,32,30,50,54,54,562,522,519,664,54,917,820,87,949,912,81,854,87,822,75,788,824,75,886,87,948,913,81,787,686,887,87,947],
        [855,87,725,756,62,676,724,65,758,62,65,65,680,755,62,759,364,294,396,32,338,516,361,677,728,62,786,76,756,62,76,76,42,42,32,32,62,76,76,87,76,87,87,87,887,85,912,85],
        [852,788,821,87,950,87,888,85,913,85,787,686,822,87,848,73,684,753,62,721,65,682,755,62,723,65,680,824,87,952,87,914,85,785,759,76,725,65,677,397,339,363,32,294,42,395,32,336],
        [42,32,32,73,76,87,76,76,76,76,87,87,87,787,820,75,890,87,784,683,754,62,722,65,679,849,73,944,858,87,723,755,62,65,76,87,76,76,87,87,54,42,54,54,522,721,65,656],
        [52,662,488,586,54,819,75,520,723,65,684,753,62,366,296,394,32,340,364,294,396,32,338,659,52,485,589,54,825,75,918,889,85,915,85,785,75,87,87,54,32,32,52,32,32,52,76,54],
        [54,566,917,914,820,87,946,81,589,519,563,724,65,683,754,62,727,65,488,886,85,663,54,682,755,62,680,728,65,951,786,824,87,850,393,292,336,42,32,32,73,76,87,854,587,758,363,293],
        [397,32,337,516,561,42,54,42,32,32,62,65,85,87,65,65,54,76,54,54,85,786,820,75,682,755,62,726,65,888,87,679,823,87,851,952,87,759,76,587,65,396,338,364,32,518,295,562],
        [42,486,516,337,42,292,395,32,565,42,666,54,590,54,85,32,42,54,32,42,32,73,76,76,76,87,920,786,820,75,890,87,826,87,682,755,62,726,65,851,954,87,395,337,365,32,516,565],
        [42,484,297,42,32,54,42,32,73,76,76,87,822,590,520,564,723,65,489,784,75,820,852,950,87,588,487,518,562,664,54,760,725,65,786,75,887,87,685,818,215,71,168,850,140,114,166,788],
        [585,756,680,336,297,42,20,62,76,65,75,71,10,10,70,75,70,87,76,65,54,54,54,75,75,87,54,54,54,75,87,54,54,294,396,32,338,142,116,214,10,168,141,115,215,10,167,140],
        [114,216,10,166,456,363,32,561,42,752,62,617,614,520,54,567,42,662,589,523,54,486,42,656,725,64,586,52,50,54,51,54,486,523,656,50,54,42,54,660,52,519,487,587,54,563,42,621],
        [54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,823,75,918,517,485,365,292,398,32,853,73,788,75,944,912,81,87,87,32,42,54,42,87,54,65,76,54,54,292,398,32,850],
        [73,336,360,20,365,32,520,566,42,616,54,663,52,54,42,32,32,10,10,30,10,10,30,10,10,30,32,32,460,294,396,32,338,849,73,459,293,397,32,142,116,214,10,168,141,115,215,10],
        [167,337,441,32,850,73,458,140,114,216,10,166,358,20,366,32,520,566,42,616,54,663,52,54,42,10,10,30,358,113,20,139,10,20,32,32,10,10,30,10,10,30,32,359,851,73,752,63],
        [617,614,520,54,661,588,568,54,524,54,723,64,757,63,682,64,817,729,76,63,76,51,664,486,588,54,216,51,524,54,563,42,570,54,723,64,757,63,682,64,817,789,75,922,87,944,83,87],
        [76,54,566,917,914,820,87,855,73,950,946,81,786,823,87,73,87,87,946,889,83,856,87,786,823,816,75,87,73,87,87,946,83,818,786,683,888,87,722,64,756,63,854,73,586,526,54,560],
        [42,54,75,76,87,87,54,486,588,54,659,51,562,521,666,54,516,818,75,854,73,950,484,590,54,821,75,616,54,560,856,73,823,75,918,786,73,914,946,81,87,87,87,54,54,87,54,42],
        [54,54,620,486,588,54,817,75,853,73,656,50,720,65,754,63,684,818,75,854,73,950,662,517,569,54,658,218,51,165,115,50,141,10,589,54,51,50,54,54,562,521,822,75,918,519,664,54],
        [722,65,756,63,681,724,65,758,63,786,76,914,946,81,87,87,76,54,87,42,54,87,76,54,522,657,53,723,65,757,63,684,724,65,758,63,816,75,852,73,682,662,487,587,54,821,75,856],
        [73,950,519,679,786,76,914,890,85,946,81,87,87,76,54,87,54,566,728,65,820,75,679,587,65,824,75,857,73,918,950,787,73,913,948,81,87,87,87,87,65,54,76,76,54,32,32,32],
        [362,753,63,617,614,520,54,661,588,568,54,524,54,724,64,759,63,683,64,820,852,393,292,336,356,725,64,63,32,32,32,63,76,76,51,664,486,588,54,216,51,524,54,721,64,756,63,663],
        [590,560,297,42,398,32,854,73,336,20,32,54,51,563,359,393,43,917,914,820,87,853,73,682,727,64,760,63,679,786,76,946,81,87,63,76,786,853,73,946,679,728,64,821,890,87,816,75],
        [87,76,76,87,87,920,786,853,73,946,679,728,64,821,760,63,819,75,87,76,76,87,87,822,949,888,83,396,338,295,42,32,32,83,952,786,853,73,679,728,64,890,87,816,75,87,76,87],
        [854,785,73,819,851,395,337,296,42,32,32,73,87,87,87,87,42,54,54,566,917,914,820,87,852,73,946,81,786,682,723,64,758,63,676,854,73,76,76,76,87,786,852,73,946,682,723,64],
        [758,63,888,87,856,87,819,587,525,54,561,341,42,292,398,32,83,32,54,75,76,76,87,87,920,786,852,73,946,682,723,64,758,63,888,87,856,87,819,587,525,54,561,341,42,292,398,32],
        [83,32,54,75,76,76,87,87,822,949,396,338,358,757,63,295,728,887,83,685,720,64,758,63,946,852,87,681,723,64,761,63,679,525,487,587,54,563,561,42,523,54,64,54,54,64,63,76],
        [786,852,73,677,725,76,762,63,818,588,524,54,560,42,64,75,76,76,87,76,63,32,32,32,83,952,786,852,73,890,87,816,585,484,526,54,560,42,54,54,75,87,87,854,398,340,360,755],
        [63,297,784,73,820,852,396,728,295,338,358,757,63,786,73,887,87,685,818,215,71,168,850,140,114,166,292,137,218,10,112,20,10,20,20,10,10,70,87,70,87,76,32,32,32,63,73,87],
        [87,32,32,32,73,87,87,54,486,588,54,659,51,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,854,73,950,339,42,293,397,32,919,824,683,725,64,759,63,786,676,819,75],
        [73,76,87,76,73,83,32,87,32,42,484,590,54,818,75,850,73,821,75,853,73,560,525,516,666,54,213,51,720,65,755,63,683,722,65,757,63,680,785,76,915,947,913,81,889,87,825,87],
        [857,87,216,140,10,166,115,295,787,394,336,361,20,32,32,73,87,20,10,10,81,87,87,76,76,54,42,54,54,54,54,620,486,588,54,817,75,656,50,720,65,755,63,848,73,818,75,850],
        [73,684,662,517,569,54,658,218,51,165,115,50,141,10,589,54,51,50,54,54,562,723,65,758,63,664,54,682,725,65,680,394,63,853,73,822,75,918,786,73,946,914,81,87,87,87,63,63],
        [54,76,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851,73,818,75,853,73,785,76,947,913,81,889,87,857,87,787,821,75,76,87,87,63,54,32,32,10,114,216,10],
        [265,172,10,660,50,262,232,139,10,435,30,817,70,439,455,365,32,340,20,293,397,32,30,32,30,342,457,454,360,32,294,337,20,395,32,363,32,755,62,339,20,397,32,365,32,682,62,759],
        [62,854,823,70,726,616,520,54,565,42,484,590,54,526,54,42,54,65,76,76,20,294,396,32,338,361,356,442,32,141,112,616,520,54,567,40,484,590,54,666,50,54,54,50,10,30,32,20],
        [32,32,398,360,340,297,142,113,441,30,662,50,566,522,488,217,10,261,173,10,616,590,54,560,516,54,40,54,50,10,40,40,54,10,30,20,32,32,30,32,112,218,10,260,174,10,664,50],
        [566,486,521,140,40,614,438,30,590,54,560,821,70,458,342,361,292,398,32,336,356,456,32,30,20,32,32,20,32,30,54,50,134,620,50,590,54,822,75,560,526,40,54,54,40,40,54,10],
        [10,10,166,268,10,232,139,10,435,30,439,459,30,357,757,63,340,20,293,397,32,30,32,32,342,457,398,362,32,340,297,142,113,441,30,217,10,165,269,10,296,397,455,395,337,365,32,521],
        [565,42,754,62,294,453,140,112,393,292,218,10,231,164,270,10,442,30,336,366,20,519,616,54,664,52,484,590,54,622,54,824,75,850,679,730,62,762,62,570,42,54,65,75,54,42,32,10],
        [10,32,30,10,30,32,20,42,32,30,32,30,20,10,10,30,20,32,30,460,294,396,32,338,361,20,366,32,521,564,42,755,62,442,32,141,112,218,10,164,270,10,292,398,32,851,73,684],
        [727,62,759,62,336,567,42,662,614,484,590,54,51,54,52,54,32,76,32,10,10,30,42,32,32,362,294,337,20,395,32,851,73,359,339,20,397,32,357,141,112,20,10,20,32,32,20,32],
        [32,112,218,10,164,270,10,913,81,137,132,437,434,456,30,340,32,460,294,396,32,344,32,459,30,359,851,73,397,659,53,755,63,356,684,433,30,32,76,32,30,32,32,362,620,658,53,397],
        [756,63,343,32,359,296,616,520,54,566,43,662,486,588,54,612,524,54,727,64,681,64,569,43,661,51,759,63,394,43,589,54,51,51,54,54,562,517,664,53,486,588,54,723,65,394,43,618],
        [484,590,54,818,75,787,853,73,678,947,919,81,823,75,87,87,76,87,54,53,43,43,54,32,32,31,53,32,294,396,32,457,364,32,454,436,30,292,398,32,452,366,32,755,62,849,73,676],
        [62,686,757,62,341,336,519,567,42,616,54,664,52,54,42,32,345,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485,589,54,561],
        [665,54,522,484,590,54,613,560,666,54,918,950,81,825,87,851,785,72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,663,51,562,522,516,666,54],
        [683,722,65,62,65,54,42,54,54,720,65,680,62,658,564,54,522,619,586,54,51,65,64,65,62,76,32,32,32,358,852,73,460,32,757,63,683,855,73,950,918,81,822,787,73,817,71,87],
        [87,87,76,32,32,440,294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,438,292,398,32,452,366,32,676,62,755,62,849,73,686,757,62,341,337,520,566,42,616],
        [54,663,52,54,42,32,346,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485,589,54,561,665,54,522,484,590,54,613,560,666,54],
        [918,950,81,825,87,851,785,72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,663,51,562,522,516,666,54,683,722,65,62,65,54,42,54,54,720],
        [65,680,62,658,564,54,522,619,586,54,51,65,64,65,62,76,32,32,338,522,563,42,617,656,50,54,662,52,485,589,54,517,566,42,54,54,54,42,32,32,32,339,525,617,487,562,42,587],
        [54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,622,51,52,54,54,566,519,918,950,81,851,820,71,786,73,890,87,826,87,914,81,87,87,822,949],
        [946,852,87,589,563,486,42,622,54,75,54,75,786,853,890,87,816,71,87,75,87,952,786,853,819,71,87,75,87,854,818,71,786,681,759,62,726,62,888,87,850,72,87,76,87,87,87,42],
        [54,54,42,32,32,358,852,73,460,32,757,63,683,855,73,950,918,81,889,83,822,947,83,785,728,76,816,615,659,586,526,54,570,54,64,50,75,75,73,87,87,87,76,32,32,342,457,454],
        [360,32,617,657,50,614,520,54,560,42,488,586,54,659,50,522,54,563,42,485,589,54,663,51,566,724,64,363,293,397,32,337,42,32,32,42,54,54,54,486,588,54,663,51,562,522,516,666],
        [54,484,590,54,616,54,818,75,787,887,87,560,337,42,295,395,32,363,32,755,62,722,65,682,759,62,339,42,293,397,32,365,32,62,32,76,32,54,87,54,54,42,54,54,620,486,588,54],
        [662,51,562,522,519,664,54,817,75,787,820,75,887,87,915,81,785,684,753,62,721,65,681,755,62,723,65,679,889,87,848,73,822,75,918,952,81,849,73,87,87,76,76,76,87,87,54,42],
        [54,54,522,721,65,656,52,662,589,568,54,486,518,725,65,364,294,396,32,338,661,52,54,32,32,52,54,54,51,566,918,950,81,851,820,71,787,683,754,62,725,65,680,887,87,915,81,824],
        [87,396,338,364,32,759,62,518,295,562,42,486,588,54,728,65,953,87,516,337,42,292,395,32,565,42,666,54,786,73,87,32,42,54,32,42,32,73,76,76,87,87,822,590,520,564,723,65],
        [489,784,75,820,852,71,75,87,54,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,657,50,523,54,569,42,662,486,42,590,54,51,54,660,52,519,487,587,54,563,42],
        [621,54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,823,75,918,950,81,851,73,87,87,54,65,76,54,54,292,398,32,850,73,336,442,32,361,356,617,657,50,614,520,54,561],
        [42,487,587,54,523,54,563,42,659,50,485,589,54,663,51,566,725,64,755,63,525,54,682,64,818,759,63,854,71,76,76,54,54,54,486,588,54,663,51,562,519,516,666,54,484,590,54,819],
        [75,853,73,947,919,81,83,87,54,54,42,54,54,620,486,588,54,662,51,562,519,820,75,854,73,947,919,81,83,87,42,54,54,522,721,65,752,63,661,589,567,54,519,724,65,755,63,657],
        [52,485,587,54,821,75,681,854,73,947,919,81,83,87,76,54,54,51,818,75,853,73,947,919,81,83,87,54,32,365,32,520,566,42,616,54,663,52,54,42,32,32,32,32,460,294,396,32],
        [338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,336,442,32,851,73,361,357,617,657,50,614,520,54,561,42,487,587,54,523,54,563,42,659,50,485,589,54,663,51,566,725,64],
        [756,63,684,728,64,525,54,682,64,817,853,71,75,76,76,54,54,54,486,588,54,663,51,562,519,516,666,54,818,75,947,919,81,83,87,54,42,54,54,620,486,588,54,662,51,562,519,821],
        [75,947,919,81,83,87,42,54,54,522,721,65,753,63,686,661,589,567,54,519,724,65,756,63,657,52,485,587,54,821,75,947,680,919,81,83,76,87,54,54,51,819,75,947,919,81,83,87],
        [76,54,32,366,32,519,567,42,616,54,664,52,54,42,32,32,358,851,73,617,657,50,614,520,54,560,42,488,586,54,659,50,522,54,562,42,486,588,54,661,51,524,54,721,64,754,63,725],
        [64,757,63,678,64,760,63,684,728,64,568,566,663,54,563,42,680,64,820,786,76,946,916,81,83,87,76,54,64,76,54,54,486,588,54,663,51,562,520,516,666,54,818,75,947,919,81,83],
        [87,54,42,54,54,620,486,588,54,662,51,562,520,821,75,947,919,81,83,87,42,54,54,522,721,65,754,63,685,656,53,723,65,756,63,684,662,589,568,54,486,518,659,586,54,819,75,947],
        [919,81,83,87,54,54,54,51,566,727,65,819,75,947,919,81,83,87,54,76,76,54,32,32,32,359,851,73,752,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,563,42,567,54],
        [723,64,757,63,682,64,817,729,76,63,76,54,566,918,947,81,87,822,947,83,785,682,889,87,817,853,71,75,87,76,87,87,54,486,588,54,663,51,562,521,516,666,54,818,75,947,919,81],
        [83,87,54,42,54,54,620,486,588,54,662,51,562,521,821,75,947,919,81,83,87,42,54,54,522,657,53,723,65,757,63,684,724,65,758,63,816,75,788,820,75,947,857,73,677,919,81,83],
        [76,87,87,76,54,32,32,32,362,753,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,661,51,589,54,51,54,566,918,950,81,851,819,71,73,87,822,949,397,339,359,756,63,296],
        [886,83,919,81,946,852,87,683,722,64,759,63,395,726,680,523,485,589,54,561,356,294,338,42,32,32,42,54,54,64,63,63,83,76,786,852,73,679,723,64,760,63,818,588,524,54,562,489],
        [42,43,54,75,87,76,87,32,32,32,83,952,786,852,73,890,87,816,585,484,526,54,560,42,54,54,75,87,87,854,818,71,395,337,357,726,758,63,294,787,73,87,20,63,32,32,73,87],
        [87,54,486,588,54,663,51,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,947,919,81,890,83,822,856,87,787,75,87,87,87,32,42,484,590,54,818,75,850,73,821,75,853],
        [73,947,919,81,784,680,393,724,520,292,336,356,759,63,65,32,32,32,64,63,73,76,87,87,54,54,54,620,486,588,54,662,51,562,664,54,721,65,756,63,724,65,759,63,817,75,787,853],
        [73,678,947,824,75,919,81,87,87,76,87,54,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851,73,818,75,947,919,81,889,83,822,856,87,587,561,665,54,65,54,75],
        [87,87,63,54,32,32,10,141,10,439,30,458,30,342,363,20,32,32,10,10,10,10,236,114,216,10,265,172,10,660,50,262,235,113,217,10,261,173,10,662,50,566,488,521,137,40,617,590],
        [54,560,142,10,439,30,455,822,70,854,70,342,360,32,20,32,30,54,50,137,617,50,590,54,560,133,525,40,342,42,360,438,455,32,43,32,42,40,54,40,40,54,10,10,135,437,434,340],
        [32,457,396,364,32,344,32,295,454,753,62,395,294,433,345,32,453,365,32,754,62,617,665,50,566,587,525,54,489,42,54,50,54,722,65,681,62,758,62,727,65,685,62,818,850,70,76,76],
        [32,32,32,31,32,32,31,395,357,345,32,294,461,32,759,63,726,63,618,523,561,40,54,43,53,32,32,30,294,396,32,457,364,32,454,397,346,32,218,31,436,31,32,31,32,358,852,73],
        [460,32,757,63,683,855,73,950,887,83,133,435,30,785,73,947,921,83,819,619,664,50,566,890,83,525,487,587,54,617,50,75,54,43,54,75,87,87,30,87,76,32,32,440,294,396,32,457],
        [364,32,454,753,62,439,293,397,32,217,31,453,365,32,754,62,848,73,438,398,32,31,338,522,563,42,621,54,726,65,665,52,485,589,54,823,75,681,760,62,853,916,947,784,76,87,85,87],
        [75,65,54,42,32,32,32,339,525,617,563,517,40,42,54,522,562,40,486,588,54,518,663,50,566,620,54,724,65,820,75,683,758,62,679,728,65,484,113,40,132,565,40,666,54,218,10,260],
        [174,10,40,10,10,40,65,76,54,54,54,54,42,32,32,358,852,73,460,32,757,63,683,855,73,950,887,83,439,785,73,947,913,81,83,87,339,617,665,50,566,587,525,54,727,64,561,42],
        [54,50,54,724,65,679,760,63,817,75,786,73,946,913,81,83,87,63,32,87,76,32,32,342,457,454,360,32,617,665,50,566,587,525,54,341,42,292,398,32,366,32,42,32,50,54,620,562],
        [522,40,42,54,522,562,40,486,588,54,820,75,518,663,50,566,484,113,40,132,565,40,666,54,218,10,260,174,10,40,10,10,40,54,54,54,54,294,396,32,338,456,363,32,561,42,487,524],
        [587,54,617,50,519,564,40,622,54,821,75,723,65,851,73,788,75,912,944,81,87,87,54,42,54,292,398,32,850,73,336,442,32,361,356,617,665,50,566,587,525,54,561,42,54,50,54,620],
        [562,522,40,42,54,522,562,40,486,588,54,823,75,855,73,918,950,518,663,50,566,788,75,912,944,81,87,87,54,54,87,87,54,54,32,365,32,520,566,42,622,54,484,590,54,75,54,42],
        [32,32,32,32,460,294,396,32,338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,336,442,32,851,73,361,357,617,665,50,566,587,525,54,561,42,54,50,54,816,75,852,73,817],
        [75,853,73,620,562,522,40,42,54,522,562,40,486,588,54,824,75,918,518,663,50,566,787,75,945,913,81,87,87,54,54,87,54,54,32,366,32,519,567,42,622,54,590,52,75,42,32,32],
        [358,851,73,617,665,50,566,587,525,54,561,42,54,50,54,816,75,852,73,817,75,853,73,620,562,522,40,489,42,40,54,522,562,40,486,588,54,824,75,918,518,857,73,950,663,50,566,788],
        [75,912,944,81,87,87,54,87,54,87,54,54,32,32,32,359,851,73,752,63,617,665,50,566,587,525,54,561,42,54,50,54,720,65,754,63,722,65,756,63,684,724,65,758,63,816,75,852],
        [73,682,817,75,853,73,681,784,76,948,920,822,87,916,856,73,679,786,76,887,87,945,81,912,826,87,787,73,87,87,76,87,83,87,76,76,76,32,32,32,362,753,63,617,665,50,566,587],
        [525,54,561,341,42,292,398,32,854,73,356,489,42,40,32,32,54,50,54,721,65,756,63,724,65,759,63,681,393,63,620,562,522,40,484,590,54,666,50,526,54,356,296,42,336,42,32,42],
        [54,54,522,562,40,486,588,54,820,75,853,73,518,824,75,918,663,50,566,728,65,787,75,945,913,81,87,87,54,87,54,54,54,393,292,336,356,725,65,63,32,32,32,63,32,32,10,10],
        [166,268,10,235,113,217,10,165,269,10,913,81,234,112,218,10,164,270,10,914,81,137,133,437,434,456,30,340,32,398,360,342,32,458,32,753,63,397,296,343,32,359,459,32,657,53,755,63],
        [617,614,520,54,565,43,487,587,54,523,54,725,64,567,43,662,659,50,589,54,51,54,54,662,53,562,518,484,590,54,666,54,516,616,54,722,65,818,75,786,681,851,73,946,920,81,823,75],
        [87,87,76,87,54,54,43,54,664,53,566,521,723,65,462,294,394,32,621,487,587,54,563,518,344,32,358,461,432,30,850,73,819,75,946,681,920,81,857,87,785,756,63,76,87,76,87,53],
        [32,43,54,54,53,32,53,43,54,32,32,31,32,31,294,396,32,457,364,32,454,436,30,292,398,32,452,366,32,755,62,849,73,132,676,62,686,757,62,341,336,519,567,42,616,54,664,52],
        [54,42,32,345,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485,589,54,561,665,54,522,484,590,54,613,560,666,54,919,950,81],
        [826,87,850,784,72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,662,51,562,522,516,666,54,683,722,65,62,65,54,42,54,54,720,65,680,62],
        [658,564,54,522,587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,30,32,32,32,358,852,73,460,32,757,63,683,855,73,950,919,81,822,787,73,817,71,87,87,87,76,32,32,440],
        [294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,438,292,398,32,452,366,32,676,62,755,62,849,73,686,757,62,341,337,520,566,42,616,54,663,52,54,42,32],
        [346,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485,589,54,561,665,54,522,484,590,54,613,560,666,54,919,950,81,826,87,850],
        [789,73,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,662,51,562,522,516,666,54,683,722,65,62,65,54,42,54,54,720,65,680,62,658,564,54],
        [522,587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,32,32,338,522,563,42,617,656,50,54,662,52,485,589,54,517,566,42,54,54,54,42,32,32,32,339,525,617,487,562,42,587],
        [54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,51,54,566,519,919,950,81,850,821,71,788,73,87,87,822,949,946,852,87,589,563,486,42,622,54,75,54,75,786,853],
        [890,87,816,71,87,75,87,952,786,853,820,71,87,75,87,854,786,819,71,680,760,62,727,62,889,87,849,72,87,76,71,87,87,42,54,54,42,32,32,358,852,73,460,32,757,63,683,947],
        [83,817,921,87,785,727,76,616,858,73,661,520,54,565,484,590,54,51,54,74,75,75,87,87,76,32,32,342,457,454,360,32,617,657,50,614,520,54,560,42,488,586,54,659,50,522,54,563],
        [42,485,589,54,662,51,566,724,64,363,293,397,32,337,42,32,32,42,54,54,54,486,588,54,662,51,562,522,516,666,54,484,590,54,616,54,818,75,786,888,87,560,337,42,295,395,32,363],
        [32,755,62,722,65,681,760,62,725,62,856,952,87,850,821,71,73,87,76,76,32,54,87,54,54,42,54,54,620,486,588,54,663,51,562,522,519,817,75,787,820,75,888,87,916,81,784,683],
        [754,62,722,65,679,849,73,944,858,87,723,755,62,65,76,87,76,76,87,87,54,42,54,54,522,721,65,656,52,662,589,568,54,486,518,725,65,364,294,396,32,338,661,52,54,32,32,52],
        [54,54,51,566,919,950,81,850,821,71,786,682,755,62,726,65,395,337,365,32,516,565,42,484,297,42,32,54,42,32,73,76,87,87,822,590,520,564,723,65,489,784,75,851,71,586,757,485],
        [516,560,666,54,727,65,788,75,944,858,87,75,87,54,54,54,65,75,54,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,657,50,523,54,569,42,662,486,42,590,54],
        [51,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,786,851,73,75,87,65,76,54,54,292,398,32,850,73,336,442,32,944,83,788,886,87,916,81,820,853],
        [71,918,87,947,83,785,619,684,889,87,817,661,856,71,950,616,520,54,565,359,484,590,54,51,54,42,74,75,87,75,87,76,75,87,87,87,32,32,32,32,460,294,396,32,338,849,73,459],
        [293,397,32,337,441,32,850,73,458,292,398,32,945,83,787,853,73,887,87,916,81,819,620,919,87,948,83,784,683,617,890,87,816,658,585,526,54,570,54,74,50,75,87,75,76,87,75,87],
        [87,32,358,851,73,944,83,788,853,73,886,87,916,81,820,946,83,920,87,948,83,784,618,683,890,87,816,658,586,526,54,570,54,74,50,75,87,76,75,87,87,87,32,32,32,359,851,73],
        [752,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,563,42,567,54,723,64,757,63,682,64,817,729,76,63,76,54,566,919,946,81,87,822,947,83,785,682,889,87,817,853,71,75],
        [87,76,87,87,54,486,588,54,662,51,562,521,516,666,54,818,75,946,920,81,83,87,54,42,54,54,620,486,588,54,663,51,562,521,821,75,946,920,81,83,87,42,54,54,522,657,53,723],
        [65,757,63,684,724,65,758,63,816,75,788,820,75,946,857,73,677,920,81,83,76,87,87,76,54,32,32,32,362,753,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,660,50,721],
        [64,756,63,590,560,297,42,398,32,854,73,336,20,32,54,51,54,566,919,950,81,850,818,71,73,87,822,949,397,339,359,756,63,296,886,83,920,81,396,728,685,295,338,358,757,63,720,64],
        [758,63,887,83,946,852,87,681,723,64,761,63,679,525,487,587,54,563,561,42,523,54,64,54,54,64,63,76,786,852,73,677,725,76,762,63,818,855,71,586,526,54,64,75,76,76,87,32],
        [32,32,76,63,83,32,32,32,83,952,786,852,73,890,87,816,585,484,526,54,560,42,54,54,75,87,87,854,786,394,336,356,292,725,679,760,64,522,484,590,54,560,42,54,54,64,76,63],
        [20,32,32,73,71,87,87,54,486,588,54,662,51,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,946,920,81,83,87,32,42,484,590,54,818,75,786,855,73,946,824,75,393],
        [292,336,519,356,725,759,63,676,920,81,87,65,63,32,42,32,32,73,87,87,54,54,54,620,486,588,54,663,51,562,721,65,756,63,724,65,759,63,817,75,787,853,73,678,947,824,75,920],
        [81,87,87,76,87,54,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851,73,818,75,946,920,81,890,83,822,856,87,587,561,665,54,65,54,75,87,87,63,54,32,32],
        [10,142,10,440,30,460,30,342,364,20,32,32,10,10,134,914,81,437,434,340,32,454,30,398,342,32,297,459,293,396,32,30,32,360,754,63,396,295,344,32,358,657,53,756,63,460,32,620],
        [722,63,658,53,757,63,616,520,54,567,43,662,486,588,54,524,54,682,64,727,64,822,852,73,789,76,944,922,81,816,71,76,87,76,54,54,562,516,664,53,485,588,54,394,43,433,43,852],
        [73,820,75,946,921,81,681,784,76,87,76,87,43,43,54,53,32,32,31,32,32,31,294,396,32,457,364,32,454,753,62,133,435,30,293,397,32,132,436,30,452,366,32,755,62,292,398,32],
        [849,73,676,62,686,757,62,341,336,519,567,42,616,54,664,52,54,42,32,345,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485],
        [589,54,561,665,54,522,484,590,54,613,560,666,54,919,950,81,826,87,850,784,72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,661,51,562,522],
        [516,666,54,683,722,65,62,65,54,42,54,54,720,65,680,62,658,564,54,522,587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,32,32,30,32,30,32,358,852,73,460,32,757,63],
        [683,855,73,950,919,81,822,787,73,817,71,87,87,87,76,32,32,440,294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,438,133,292,398,32,452,366,32,676,62],
        [755,62,849,73,686,757,62,341,337,520,566,42,616,54,663,52,54,42,32,346,32,726,617,657,50,614,520,54,658,50,663,486,588,54,524,54,562,42,64,54,566,525,487,587,54,563,523,485],
        [589,54,561,665,54,522,484,590,54,613,560,666,54,919,950,81,826,87,850,789,73,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,661,51,562,522],
        [516,666,54,683,722,65,62,65,54,42,54,54,720,65,680,62,658,564,54,522,587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,32,32,30,338,522,563,42,617,656,50,54,662,52],
        [485,589,54,517,566,42,54,54,54,42,32,32,32,339,525,617,487,562,42,587,54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,51,54,566,519,919,950,81,850,822,71],
        [788,73,87,87,822,850,71,590,564,517,337,42,756,62,725,65,292,398,32,452,366,32,681,62,487,42,622,54,52,32,32,42,54,75,87,42,54,54,42,32,32,358,852,73,460,32,757,63],
        [683,947,83,817,921,87,785,727,76,616,858,73,661,520,54,565,484,590,54,51,54,74,75,75,87,87,76,32,32,342,457,454,360,32,617,657,50,614,520,54,560,42,488,586,54,659,50,522],
        [54,563,42,485,589,54,525,54,722,64,565,42,366,296,394,32,340,364,294,568,42,662,396,32,338,363,293,397,32,337,441,32,362,292,398,32,336,442,32,453,569,42,660,50,612,590,54,51],
        [54,32,32,32,42,32,32,42,32,54,32,42,32,32,42,54,54,486,588,54,661,51,562,522,516,666,54,484,590,54,616,54,818,75,786,888,87,560,337,42,295,395,32,363,32,755,62,722],
        [65,681,760,62,725,62,856,952,87,850,821,71,73,87,76,76,32,54,87,54,54,42,54,54,620,486,588,54,662,51,562,522,519,664,54,817,75,787,820,75,888,87,916,81,784,683,754,62],
        [722,65,679,849,73,944,81,87,76,76,87,87,54,42,54,54,522,721,65,656,52,662,589,568,54,486,518,725,65,364,294,396,32,338,661,52,54,32,32,52,54,54,51,566,919,950,81,850],
        [822,71,786,394,336,366,32,42,32,73,87,87,822,850,71,587,517,561,726,65,758,486,787,75,945,857,87,821,75,87,87,54,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42],
        [752,62,617,657,50,523,54,569,42,662,486,42,590,54,51,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,786,851,73,75,87,65,76,54,54,292,398,32],
        [850,73,336,442,32,944,83,788,886,87,851,73,915,81,945,83,819,919,87,854,71,950,888,83,921,81,947,83,785,618,684,817,661,856,71,616,520,54,565,359,484,590,54,51,54,42,74,75],
        [75,87,76,75,87,87,87,87,32,32,32,32,460,294,396,32,338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,945,83,787,853,73,887,87,916,81,819,620,919,87,948,83,784],
        [683,617,890,87,816,658,586,526,54,570,54,74,50,75,87,75,76,87,75,87,87,32,358,851,73,944,83,788,853,73,886,87,915,81,945,83,819,919,87,948,83,784,617,683,890,87,816,658],
        [586,526,54,570,54,74,50,75,87,76,75,87,87,87,32,32,32,359,851,73,752,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,563,42,567,54,723,64,757,63,682,64,817,729],
        [76,63,76,54,566,919,946,81,87,822,947,83,785,682,889,87,817,853,71,75,87,76,87,87,54,486,588,54,661,51,562,521,516,666,54,818,75,946,921,81,83,87,54,42,54,54,620,486],
        [588,54,662,51,562,521,821,75,946,921,81,83,87,42,54,54,522,657,53,723,65,757,63,684,724,65,758,63,816,75,788,820,75,946,921,81,83,87,87,76,54,32,32,32,362,753,63,617],
        [657,50,614,520,54,658,50,663,486,588,54,524,54,721,64,756,63,659,50,485,589,54,660,50,613,525,54,560,42,724,64,759,63,484,590,54,662,51,562,357,339,42,293,42,32,42,54,54],
        [54,54,54,566,919,950,81,850,818,71,73,87,822,850,71,686,949,397,339,359,756,63,296,886,83,921,81,852,87,683,722,64,759,63,682,723,64,680,760,63,396,728,525,487,587,54,563,295],
        [338,357,561,42,523,54,64,42,32,32,54,54,64,63,83,63,63,76,32,32,32,83,786,682,723,64,758,63,888,87,818,855,71,586,526,54,560,42,54,75,87,76,87,76,87,54,486,588],
        [54,661,51,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,946,921,81,83,87,32,42,484,590,54,818,75,786,855,73,946,921,81,824,75,87,87,87,54,54,54,620,486,588],
        [54,662,51,562,664,54,721,65,756,63,724,65,759,63,817,75,787,853,73,678,947,824,75,921,81,87,87,76,87,54,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851],
        [73,818,75,946,921,81,890,83,822,856,87,587,561,665,54,65,54,75,87,87,63,54,32,32,10,10,10,135,913,81,437,434,340,32,457,395,365,32,345,32,294,453,132,754,62,393,113,30],
        [218,10,164,270,10,916,81,433,30,32,10,30,30,32,32,30,396,358,344,32,295,460,32,757,63,620,658,53,722,63,395,525,487,587,54,561,43,485,589,54,724,63,294,433,563,43,524,54],
        [43,32,32,54,54,43,31,53,32,32,31,294,396,32,457,364,32,454,133,753,62,435,30,293,397,32,453,365,32,754,62,848,73,436,344,32,113,30,218,10,164,270,10,916,81,945,81,820],
        [855,71,950,921,81,787,682,723,520,760,62,76,64,62,76,71,87,87,10,292,398,32,132,452,366,32,676,62,755,62,849,73,686,757,62,341,336,519,567,42,616,54,664,52,54,42,32,345],
        [32,726,617,656,50,614,520,54,657,50,662,487,587,54,523,54,563,42,64,54,566,525,487,587,54,563,523,665,54,485,589,54,561,522,484,590,54,613,560,666,54,918,952,81,825,87,851,785],
        [72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,659,51,562,522,666,54,516,683,722,65,62,65,54,42,54,54,720,65,680,62,658,564,54,522],
        [587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,32,30,32,32,32,30,32,358,852,73,460,32,757,63,683,855,73,950,919,81,822,787,73,817,945,890,83,81,87,87,87,87,76],
        [32,32,440,294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,438,134,292,398,32,133,452,366,32,676,62,755,62,849,73,686,757,62,341,337,520,566,42,616,54],
        [663,52,54,42,32,346,32,726,617,656,50,614,520,54,657,50,662,487,587,54,523,54,563,42,64,54,566,525,487,587,54,563,523,665,54,485,589,54,561,522,484,590,54,613,560,666,54,918],
        [952,81,825,87,851,785,72,87,87,822,682,722,64,62,76,87,54,54,54,42,54,54,42,54,54,42,54,486,588,54,659,51,562,522,666,54,516,683,722,65,62,65,54,42,54,54,720,65],
        [680,62,658,564,54,522,587,517,569,54,486,621,54,52,54,54,51,64,65,62,76,32,30,32,30,338,522,563,42,617,656,50,54,662,52,485,589,54,517,566,42,54,54,54,42,32,32,32],
        [339,525,617,487,562,42,587,54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,622,54,52,54,54,566,519,918,952,81,851,822,71,786,73,890,87,914],
        [81,87,87,822,851,71,589,563,486,42,622,54,728,65,852,952,87,757,684,62,76,65,75,54,75,87,42,54,54,42,32,32,358,852,73,460,32,757,63,683,855,73,950,919,81,889,83,822],
        [947,81,785,728,76,816,615,659,520,54,564,54,74,75,75,73,87,87,87,76,32,32,342,457,454,360,32,617,656,50,614,520,54,560,42,488,586,54,658,50,522,54,563,42,486,588,54,524],
        [54,721,64,564,42,659,50,485,589,54,613,525,54,366,296,394,32,340,567,42,662,364,294,396,32,338,363,293,397,32,337,569,42,441,32,362,292,398,32,336,442,32,453,722,64,816,75,788],
        [685,759,725,64,886,87,915,81,945,81,752,62,726,64,817,75,683,756,680,62,856,76,819,947,922,81,787,74,87,87,87,64,76,64,76,87,32,32,32,42,32,32,42,32,32,42,54,32],
        [32,42,54,54,54,54,486,588,54,659,51,562,522,666,54,516,484,590,54,616,54,818,75,787,887,87,946,81,560,337,42,295,395,32,363,32,755,62,722,65,682,759,62,339,42,293,397,32],
        [365,32,62,32,76,32,54,87,54,54,42,54,54,620,486,588,54,661,51,562,522,519,664,54,817,75,787,820,75,887,87,946,81,915,81,849,953,87,395,337,365,32,42,32,73,87,87,54],
        [42,54,54,522,721,65,656,52,662,589,568,54,486,518,725,65,364,294,396,32,338,661,52,54,32,32,52,54,54,51,566,918,952,81,851,822,71,787,683,754,62,725,65,680,887,87,915,81],
        [785,760,76,587,65,728,65,396,338,364,32,518,294,562,42,486,565,42,666,54,590,54,85,54,72,42,32,73,87,76,76,87,87,822,851,71,586,516,560,727,65,757,485,788,75,944,858,87],
        [821,75,87,87,54,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,656,50,522,54,569,42,662,365,292,398,32,336,487,42,590,54,725,64,612,657,50,54,54,32],
        [32,42,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,823,75,918,952,81,851,73,87,87,54,65,76,54,54,292,398,32,850,73,336],
        [442,32,361,356,617,656,50,614,520,54,561,42,488,586,54,658,50,523,54,563,42,486,588,54,659,50,525,54,722,64,753,63,679,64,757,63,727,64,682,64,818,855,71,789,76,71,76,54],
        [54,486,588,54,659,51,562,519,666,54,516,484,590,54,819,75,853,73,947,921,81,83,87,54,54,42,54,54,620,486,588,54,661,51,562,519,820,75,854,73,947,921,81,83,87,42,54,54],
        [522,721,65,752,63,661,589,567,54,519,724,65,755,63,657,52,485,587,54,821,75,681,854,73,947,921,81,83,87,76,54,54,51,818,75,853,73,947,921,81,83,87,54,32,365,32,520,566],
        [42,616,54,663,52,54,42,32,32,32,32,460,294,396,32,338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,336,442,32,851,73,361,357,617,656,50,614,520,54,561,42,488,586],
        [54,658,50,523,54,563,42,486,588,54,659,50,525,54,722,64,754,63,681,64,759,63,818,728,76,855,71,789,76,71,76,54,54,486,588,54,659,51,562,519,666,54,516,818,75,947,921,81],
        [83,87,54,42,54,54,620,486,588,54,661,51,562,519,821,75,947,921,81,83,87,42,54,54,522,721,65,753,63,686,661,589,567,54,519,724,65,756,63,657,52,485,587,54,821,75,947,921],
        [81,83,87,54,54,51,819,75,947,921,81,83,87,76,54,32,366,32,519,567,42,616,54,664,52,54,42,32,32,358,851,73,617,656,50,614,520,54,560,42,488,586,54,658,50,522,54,562],
        [42,486,588,54,524,54,721,64,754,63,725,64,757,63,678,64,760,63,684,728,64,568,563,42,680,64,820,786,76,946,922,81,83,87,76,64,76,54,54,486,588,54,659,51,562,520,666,54],
        [516,818,75,947,921,81,83,87,54,42,54,54,620,486,588,54,661,51,562,520,821,75,947,921,81,83,87,42,54,54,522,721,65,754,63,685,656,53,723,65,756,63,684,662,589,568,54,486],
        [518,659,586,54,819,75,947,921,81,83,87,54,54,54,51,566,727,65,819,75,947,921,81,83,87,54,76,76,54,32,32,32,359,851,73,752,63,617,656,50,614,520,54,657,50,662,487,587],
        [54,523,54,562,42,566,54,722,64,756,63,726,64,682,759,63,680,64,820,730,64,63,76,63,54,566,918,952,81,87,822,947,83,785,682,889,87,817,853,71,75,87,76,87,87,54,486,588],
        [54,659,51,562,521,666,54,516,818,75,947,921,81,83,87,54,42,54,54,620,486,588,54,661,51,562,521,821,75,947,921,81,83,87,42,54,54,522,657,53,723,65,757,63,684,724,65,758],
        [63,816,75,788,820,75,947,921,81,83,87,87,76,54,32,32,32,362,753,63,617,656,50,614,520,54,657,50,662,487,587,54,523,54,658,50,486,588,54,659,50,525,54,722,64,757,63,560],
        [42,724,64,759,63,485,589,54,613,816,75,788,851,73,681,562,357,729,64,339,42,293,42,32,42,64,76,87,54,54,54,54,566,918,952,81,851,819,71,73,87,822,851,71,686,949,920,81],
        [396,338,358,757,63,295,728,681,723,64,761,63,887,83,946,81,786,677,818,855,71,586,526,54,64,75,87,76,87,76,63,32,32,32,83,785,681,889,87,817,853,71,75,87,76,87,76,87],
        [54,486,588,54,659,51,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,947,921,81,83,87,32,42,484,590,54,818,75,850,73,821,75,853,73,947,921,81,784,680,393,724,520],
        [292,336,356,759,63,65,32,32,32,64,63,73,76,87,87,54,54,54,620,486,588,54,661,51,562,664,54,721,65,756,63,724,65,759,63,817,75,787,853,73,678,947,921,81,824,75,87,87],
        [76,87,54,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851,73,818,75,947,921,81,890,83,81,87,63,54,32,32,10,10,10,138,265,262,168,10,437,434,340,32,457],
        [396,364,32,344,32,215,31,295,454,753,62,395,216,31,294,433,345,32,453,365,32,754,62,617,656,50,614,520,54,560,43,488,586,54,659,50,522,54,721,64,679,62,757,62,561,43,487,587],
        [54,660,50,523,54,563,42,725,64,684,62,819,851,916,87,949,784,76,87,86,76,76,54,54,486,588,54,661,50,562,523,516,666,54,484,590,54,173,115,135,113,40,171,10,134,40,10,10],
        [10,50,54,54,42,54,54,657,53,721,65,679,62,725,65,760,62,684,62,819,851,916,87,949,784,75,87,86,76,76,32,32,32,31,32,32,31,460,294,396,32,218,31,133,115,30,173,10],
        [344,32,397,356,292,432,30,32,32,32,31,30,32,362,620,658,53,753,63,616,520,54,564,43,486,588,54,524,54,724,64,567,43,662,116,50,132,174,10,50,10,54,54,562,519,664,53,486],
        [588,54,394,43,135,113,40,171,10,214,10,618,484,590,54,818,75,173,115,395,345,32,357,724,63,758,63,294,217,10,132,518,40,43,30,32,32,30,10,50,54,53,30,54,43,54,53,32],
        [294,396,32,454,31,358,460,32,855,73,757,63,950,683,887,83,137,213,31,436,343,32,136,214,31,622,617,657,50,614,520,54,722,64,561,43,487,587,54,661,50,523,54,727,64,565,43,679],
        [64,820,788,73,922,87,944,761,63,816,662,169,112,50,10,50,75,87,87,76,54,486,588,54,662,53,562,521,516,666,54,820,75,484,590,54,173,115,134,113,40,217,10,171,10,40,30,10],
        [50,54,54,43,54,54,664,53,564,522,724,65,819,75,680,488,586,54,620,519,486,588,54,823,75,918,948,83,784,76,87,87,54,54,53,54,76,43,54,53,30,786,73,946,83,87,30,76],
        [87,32,32,440,294,396,32,457,364,32,215,31,454,753,62,216,31,439,398,336,565,42,522,292,452,366,32,519,616,54,664,52,484,590,54,622,54,824,75,850,726,65,681,761,62,570,42,54],
        [65,75,54,42,32,32,42,32,31,339,525,617,487,562,42,587,54,660,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,622,54,52,54,54,566,519,917,944],
        [81,914,820,87,849,73,684,757,62,724,65,682,759,62,946,81,787,679,727,62,887,87,823,87,853,950,87,677,785,76,953,87,588,562,487,42,54,54,85,76,76,76,87,76,76,786,888,87],
        [849,73,825,87,680,760,62,727,62,851,73,76,76,87,920,786,888,87,849,73,682,759,62,725,62,819,75,944,858,87,76,87,76,87,822,949,946,852,87,589,563,486,42,622,54,75,54,75],
        [786,853,890,87,816,75,87,75,87,952,786,853,888,87,818,585,484,560,42,54,54,75,87,75,87,854,681,759,62,726,62,115,135,489,518,336,42,293,397,32,217,31,238,170,10,487,562,42],
        [588,54,620,54,788,75,816,75,87,40,31,32,42,40,173,10,820,70,784,853,70,75,87,133,173,10,488,561,42,587,54,619,54,786,75,818,75,87,40,10,725,65,755,63,887,86,621,487],
        [562,42,590,54,819,75,760,76,785,76,87,54,65,87,87,42,54,54,42,32,32,358,852,73,460,32,757,63,683,855,73,950,887,83,439,785,73,947,913,823,87,214,132,174,10,113,619,50],
        [663,50,726,65,522,566,40,54,54,10,10,81,83,87,339,617,656,50,614,520,54,722,64,680,759,63,723,64,679,760,63,662,488,586,54,171,113,50,10,50,54,566,917,944,81,822,87,788],
        [73,87,948,83,816,784,75,87,87,54,63,63,486,588,54,661,50,562,522,516,666,54,820,75,788,73,912,826,87,944,81,87,87,54,42,54,54,658,53,722,65,680,759,63,620,562,664,54],
        [486,522,588,54,823,75,788,73,912,944,81,87,87,42,54,54,663,53,822,75,728,65,522,566,788,73,912,944,81,87,87,54,54,63,32,87,76,32,32,342,457,454,360,32,617,656,50,614],
        [520,54,560,42,488,586,54,659,50,522,54,563,42,485,589,54,525,54,722,64,565,42,661,50,612,366,296,394,32,340,364,294,568,42,662,117,50,218,10,132,50,10,54,32,42,32,32,42],
        [54,54,54,486,588,54,661,50,562,522,516,666,54,484,590,54,173,115,215,10,135,113,40,171,10,134,40,10,10,10,50,54,54,42,54,54,620,486,588,54,659,50,562,522,664,54,519,817],
        [75,917,820,87,944,81,950,788,886,87,822,87,916,945,81,787,848,73,686,887,87,915,823,87,948,854,87,824,75,725,756,62,676,724,65,758,62,65,65,680,755,62,677,785,76,857,87,759],
        [364,294,396,32,338,516,361,728,62,756,62,76,42,42,32,32,62,76,76,76,784,683,754,62,726,758,62,676,725,65,849,73,76,65,76,76,87,87,76,87,87,87,854,888,85,913,85,787],
        [851,822,87,398,340,362,32,337,42,294,395,32,754,62,722,65,682,758,62,725,65,850,73,677,826,87,954,87,786,73,87,76,76,32,32,73,87,87,87,787,820,75,890,87,784,683,754,62],
        [722,65,679,849,73,944,858,87,723,755,62,65,76,87,76,76,87,87,54,42,54,54,522,721,65,656,52,662,488,586,54,819,75,520,723,65,684,753,62,366,296,394,32,340,364,294,396,32],
        [338,659,52,485,589,54,825,75,918,889,85,915,85,785,75,87,87,54,32,32,52,32,32,52,76,54,54,566,917,944,81,914,820,87,946,81,589,519,563,724,65,683,754,62,727,65,488,886],
        [85,663,54,682,755,62,680,728,65,951,786,824,87,850,393,292,336,42,32,32,73,76,87,854,587,758,363,293,397,32,337,516,214,31,561,42,54,42,32,32,62,65,85,87,65,65,54,76],
        [54,54,85,786,820,75,682,755,62,726,65,888,87,679,823,87,851,952,87,759,76,587,65,396,338,364,32,518,295,562,42,486,516,337,42,292,395,32,565,42,666,54,590,54,85,32,42,54],
        [32,42,32,73,76,76,76,87,920,786,820,75,890,87,826,87,682,755,62,726,65,851,954,87,395,337,365,32,516,565,42,484,297,42,32,54,42,32,73,76,76,87,822,590,520,564,723,65],
        [489,784,75,820,852,950,87,588,487,518,562,664,54,760,725,65,786,75,887,87,685,818,135,113,40,171,10,851,70,75,70,87,76,65,54,54,54,75,75,87,54,54,54,75,87,54,54,294],
        [396,32,338,456,363,32,561,42,752,62,617,656,50,522,54,569,42,662,365,292,398,32,214,31,336,487,42,590,54,50,32,32,42,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75],
        [683,757,62,679,728,65,663,52,566,850,73,823,75,918,517,485,365,292,398,32,853,73,788,75,944,917,81,83,87,32,42,54,42,87,54,65,76,54,54,292,398,32,850,73,336,442,32,213],
        [31,361,356,617,656,50,614,520,54,561,42,488,586,54,659,50,523,54,563,42,485,589,54,661,50,525,54,722,64,753,63,679,64,757,63,727,64,682,64,818,916,87,787,76,945,83,87,76],
        [54,54,486,588,54,661,50,562,519,666,54,516,484,590,54,819,75,853,73,173,115,135,215,10,113,40,171,10,134,40,10,10,10,50,54,54,42,54,54,620,486,588,54,659,50,562,519,664],
        [54,820,75,854,73,950,822,75,918,855,73,823,75,681,725,758,754,62,722,64,678,517,755,62,723,64,677,589,65,619,174,116,136,214,10,112,40,170,10,114,40,217,10,133,172,10,484,666],
        [50,237,10,261,115,40,218,10,132,238,10,945,81,787,887,87,915,825,75,947,81,889,85,785,858,76,756,913,948,81,85,87,76,87,87,87,10,10,40,10,10,10,50,65,65,64,65,65],
        [755,63,785,76,915,947,945,81,889,87,216,134,172,10,115,40,10,10,81,87,87,724,65,754,63,76,87,87,42,54,54,522,721,65,752,63,661,658,564,54,587,52,115,50,133,173,10,50],
        [10,486,588,54,823,75,855,73,918,950,889,85,518,725,65,682,915,85,785,754,63,76,87,76,54,87,87,54,818,75,853,73,821,75,723,65,683,754,63,725,65,680,785,76,915,947,945,81],
        [889,87,825,87,857,87,216,134,172,10,115,787,759,588,562,484,519,40,42,40,54,75,76,87,10,10,81,87,87,76,76,54,32,365,32,520,566,42,616,54,663,52,54,42,32,32,32,32],
        [460,294,396,32,338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,336,442,32,851,73,361,357,617,656,50,614,520,54,561,42,488,586,54,659,50,523,54,563,42,485,589,54,661],
        [50,525,54,722,64,754,63,681,64,759,63,818,728,76,916,87,787,76,945,83,87,76,54,54,486,588,54,661,50,562,519,666,54,516,818,75,854,73,950,484,590,54,821,75,173,115,215,10],
        [135,113,40,171,10,134,40,10,10,10,50,54,87,54,42,54,54,620,486,588,54,659,50,562,519,821,75,664,54,855,73,950,823,75,918,856,73,681,725,758,754,62,722,64,678,517,755,62],
        [723,64,677,589,65,619,174,116,214,10,136,112,40,170,10,114,40,217,10,133,172,10,484,666,50,237,10,261,115,40,218,10,132,238,10,945,81,787,887,87,915,825,75,947,81,889,85,785],
        [858,73,756,913,948,81,85,87,76,87,87,87,10,10,40,10,10,10,50,65,65,64,65,65,756,63,786,76,914,946,81,87,87,756,63,728,65,76,87,87,42,54,54,522,721,65,753,63],
        [686,661,658,564,54,587,52,115,50,133,173,10,50,10,486,588,54,823,75,856,73,918,950,889,85,518,725,65,681,915,85,785,754,63,76,87,76,54,87,87,54,819,75,724,65,682,756,63],
        [727,65,854,73,950,821,75,679,786,76,914,946,81,87,87,76,87,76,76,54,32,366,32,519,567,42,616,54,664,52,54,42,32,32,358,851,73,617,656,50,614,520,54,560,42,488,586,54],
        [659,50,522,54,562,42,486,588,54,524,54,721,64,754,63,725,64,757,63,678,64,760,63,684,728,64,568,663,54,566,563,42,680,64,820,916,87,786,76,946,83,87,76,54,64,76,54,54],
        [486,588,54,661,50,562,520,666,54,516,818,75,854,73,950,484,590,54,821,75,173,115,215,10,135,113,40,171,10,134,40,10,10,10,50,54,87,54,42,54,54,620,486,588,54,659,50,562],
        [520,821,75,664,54,856,73,950,823,75,918,519,784,73,916,945,81,888,87,787,858,73,825,75,914,948,785,73,619,485,589,54,174,116,214,10,136,112,40,170,10,114,40,217,10,133,172,10],
        [666,50,260,947,81,87,81,10,10,10,50,54,75,87,87,87,87,54,87,87,42,54,54,522,721,65,754,63,685,656,53,723,65,756,63,684,662,488,586,54,819,75,855,73,950,680,658,53],
        [518,486,588,54,823,75,918,888,85,914,85,786,725,65,76,87,87,54,54,76,87,54,566,727,65,819,75,855,73,950,680,758,63,587,65,825,75,918,787,75,913,945,81,87,87,87,76,87],
        [54,76,76,54,32,32,32,359,851,73,752,63,617,656,50,614,520,54,662,488,586,54,171,113,50,10,50,54,566,917,944,81,822,87,856,73,950,785,73,888,87,914,947,215,133,173,10,114],
        [50,10,10,81,87,87,87,946,83,818,786,683,888,87,722,64,756,63,854,73,586,526,54,560,42,54,75,76,87,87,54,486,588,54,661,50,562,521,516,666,54,818,75,854,73,950,484,590],
        [54,821,75,173,115,215,10,135,113,40,171,10,134,40,10,10,10,50,54,87,54,42,54,54,620,486,588,54,659,50,562,521,821,75,664,54,856,73,950,519,823,75,918,786,73,914,946,81],
        [87,87,87,54,87,42,54,54,522,657,53,723,65,757,63,684,724,65,758,63,816,75,852,73,682,662,487,587,54,821,75,856,73,950,519,679,786,76,914,890,85,946,81,87,87,76,54,87],
        [54,566,728,65,820,75,679,587,65,824,75,857,73,918,950,787,73,913,945,81,87,87,87,87,65,54,76,76,54,32,32,32,362,753,63,617,656,50,614,520,54,662,488,586,54,171,113,50],
        [10,50,54,566,917,944,81,914,820,87,852,73,946,81,786,682,723,64,758,63,676,854,73,76,76,76,87,786,852,73,825,87,946,393,292,336,356,725,759,63,679,858,73,522,484,590,54,560],
        [42,54,54,64,76,63,32,32,32,73,87,87,920,786,852,73,946,682,723,64,758,63,888,87,856,87,819,678,727,76,395,63,396,338,358,762,63,295,728,76,63,32,32,32,83,76,76,76],
        [87,87,822,949,396,338,358,757,63,295,728,887,83,685,720,64,758,63,946,852,87,681,723,64,761,63,679,525,487,587,54,563,561,42,523,54,64,54,54,64,63,76,786,852,73,677,725,76],
        [762,63,818,588,524,54,560,42,64,75,76,76,87,76,63,32,32,32,83,952,786,852,73,890,87,816,585,484,526,54,560,42,54,54,75,87,87,854,398,340,360,755,63,297,784,73,820,852],
        [396,728,295,338,358,757,63,786,73,887,87,685,818,135,849,71,787,680,723,64,761,63,486,524,588,54,562,172,114,216,10,393,676,724,64,63,63,73,10,70,54,64,74,76,87,70,87,76],
        [32,32,32,63,73,87,87,32,32,32,73,87,87,54,486,588,54,661,50,562,664,54,174,116,214,10,136,173,115,215,10,135,172,114,216,10,134,616,523,54,358,337,42,295,395,32,851,73],
        [818,75,854,73,950,339,42,293,397,32,919,824,683,725,64,759,63,786,676,819,75,73,76,87,76,73,83,32,87,32,42,484,590,54,818,75,850,73,821,75,853,73,560,520,40,525,54,42],
        [54,54,10,10,50,10,10,50,10,10,50,54,54,620,486,588,54,659,50,562,664,54,721,65,756,63,724,65,759,63,817,75,725,65,680,394,63,852,73,821,75,855,73,950,787,76,913,945],
        [81,87,87,87,63,54,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,816,75,851,73,818,75,853,73,785,76,947,886,87,855,87,917,823,87,678,787,76,913,214,132,174,10,113],
        [566,40,663,50,54,10,10,81,87,76,819,659,567,54,585,54,53,75,87,87,63,54,32,32,114,216,10,134,264,171,10,659,50,437,434,340,32,397,343,32,296,457,363,32,455,396,295,344],
        [32,454,364,32,753,62,617,664,50,566,590,522,54,564,525,486,587,54,614,50,54,54,42,54,50,54,721,65,756,62,723,65,680,62,727,65,760,62,683,62,820,852,916,87,948,87,889,86],
        [952,786,664,75,566,619,485,589,54,75,54,65,54,87,86,76,76,32,32,31,32,359,395,461,32,759,63,726,63,618,523,561,43,54,43,53,30,32,32,31,294,396,32,457,364,32,453,397],
        [346,32,218,31,237,174,10,617,50,662,50,566,520,40,484,590,54,560,522,40,42,54,54,54,31,31,31,358,852,73,460,32,757,63,683,855,73,950,887,83,914,81,133,435,30,785,73,947],
        [921,83,819,620,662,50,566,890,83,525,487,587,54,614,50,75,54,43,54,75,87,87,30,87,76,32,32,440,294,396,32,457,364,32,454,753,62,439,398,336,565,42,522,621,54,725,65,664],
        [52,484,590,54,823,75,852,516,566,42,54,54,75,54,42,32,31,339,525,617,563,517,40,42,54,522,561,40,487,587,54,662,50,566,517,564,40,622,54,726,65,681,759,62,821,75,676,854],
        [730,65,484,590,54,850,788,73,912,944,81,85,87,75,54,75,65,65,42,54,54,54,42,32,32,358,852,73,460,32,757,63,683,855,73,950,887,83,914,81,947,83,817,921,87,618,785,728],
        [76,612,665,50,75,75,87,75,87,87,76,32,32,342,457,454,360,32,617,664,50,566,526,488,586,54,173,112,520,40,615,50,560,40,54,10,50,54,42,54,620,562,521,40,666,54,341,42],
        [292,398,32,366,32,42,32,54,522,561,40,487,587,54,819,75,662,50,566,519,485,563,40,589,54,517,173,112,40,10,40,54,40,54,54,54,54,294,396,32,338,456,363,32,561,42,487,524],
        [587,54,614,50,519,619,54,662,50,566,818,75,485,564,42,590,54,516,622,54,850,819,75,73,75,54,40,54,54,42,54,292,398,32,850,73,336,442,32,361,356,617,664,50,566,590,522,54],
        [562,42,485,588,54,615,50,54,54,50,54,620,562,521,40,666,54,489,42,40,54,522,818,75,853,73,561,40,487,587,54,823,75,918,662,50,566,519,786,75,946,81,87,54,54,87,54,54],
        [32,365,32,520,566,42,621,54,665,52,54,42,32,32,32,32,460,294,396,32,338,849,73,459,293,397,32,337,441,32,850,73,458,292,398,32,336,442,32,851,73,361,357,617,664,50,566,590],
        [522,54,562,42,485,588,54,615,50,54,54,50,54,816,75,852,73,620,562,521,40,666,54,489,42,40,54,522,819,75,561,40,487,587,54,823,75,918,856,73,950,662,50,566,787,75,913,949],
        [81,87,87,54,87,87,54,54,32,366,32,519,567,42,621,54,666,52,54,42,32,32,358,851,73,617,664,50,566,590,522,54,561,42,486,587,54,614,50,54,54,50,54,816,75,852,73,620],
        [562,521,40,666,54,484,42,54,54,522,819,75,855,73,950,561,40,487,587,54,823,75,918,662,50,566,787,75,913,949,81,87,87,54,87,54,87,54,32,32,32,359,851,73,752,63,617,664],
        [50,566,590,522,54,561,42,486,587,54,614,50,54,54,50,54,720,65,754,63,722,65,756,63,684,723,65,757,63,816,75,852,73,682,620,562,521,40,666,54,484,42,54,54,522,726,65,819],
        [75,855,73,950,561,40,487,587,54,823,75,918,662,50,566,787,75,913,949,81,87,87,54,87,54,87,54,76,76,32,32,32,362,753,63,617,664,50,566,590,522,54,564,489,361,174,113,217],
        [10,133,237,10,488,589,615,587,525,54,561,297,42,398,32,854,73,336,42,32,54,50,54,50,40,10,10,50,42,40,54,50,54,721,65,756,63,723,65,758,63,620,562,521,40,666,54,484],
        [590,54,526,54,356,296,42,336,42,32,42,54,54,522,726,65,679,395,63,851,73,819,75,855,73,950,786,76,914,949,81,87,87,87,63,54,32,32,112,218,10,132,238,10,945,81,169,164],
        [437,397,343,32,296,435,396,295,434,456,30,358,460,32,757,63,620,658,53,722,63,344,32,616,520,54,567,43,662,486,588,54,524,54,682,64,727,64,822,852,73,919,87,789,76,87,76,54],
        [54,562,516,664,53,485,588,54,394,43,433,43,852,73,820,75,915,681,951,81,784,76,87,76,87,43,43,54,53,32,32,32,31,32,32,31,440,294,396,32,457,364,32,454,753,62,398,337],
        [564,42,523,293,438,32,453,365,32,521,565,42,754,62,617,656,50,54,663,52,484,590,54,516,622,54,824,75,850,679,729,62,761,62,566,42,54,65,75,54,54,42,32,32,42,32,31,32],
        [358,852,73,460,32,757,63,683,855,73,950,918,81,819,889,83,787,723,76,680,620,759,63,857,73,725,76,920,81,947,81,785,729,76,816,659,564,54,520,616,54,75,74,75,73,87,75,63],
        [87,87,87,76,32,32,342,457,454,360,32,617,657,50,614,520,54,560,42,488,586,54,659,50,522,54,563,42,485,589,54,525,54,722,64,565,42,366,296,394,32,340,364,294,568,42,662,396],
        [32,338,363,293,397,32,337,441,32,362,292,398,32,336,442,32,453,569,42,660,50,612,484,590,54,817,75,526,54,676,64,723,64,686,758,725,64,917,950,81,854,682,755,62,64,76,87,787],
        [683,754,62,64,76,87,64,76,54,54,32,32,32,42,32,32,42,32,54,32,42,32,32,42,54,54,486,588,54,659,50,562,522,666,54,516,484,590,54,616,54,818,75,560,337,42,295,395],
        [32,363,32,755,62,722,65,339,42,293,397,32,365,32,682,62,850,727,65,822,71,76,76,32,32,54,54,54,42,54,54,620,486,588,54,657,50,817,75,662,516,570,54,658,589,54,50,54],
        [54,562,522,519,664,54,917,950,81,854,888,85,820,87,952,81,914,85,786,850,396,338,364,32,42,32,73,87,87,87,787,820,75,848,954,87,890,87,394,336,366,32,42,32,73,87,87,54],
        [42,54,54,522,721,65,656,52,662,488,586,54,819,75,520,723,65,684,753,62,366,296,394,32,340,364,294,396,32,338,659,52,485,589,54,825,75,918,950,81,889,85,854,787,75,913,85,87],
        [87,87,54,32,32,52,32,32,52,76,54,54,566,917,950,81,854,589,519,563,724,65,488,886,85,663,54,951,81,914,820,87,683,754,62,727,65,587,758,364,294,396,32,338,680,517,486,362],
        [292,398,32,336,42,32,32,42,54,42,65,32,32,62,65,85,76,786,820,75,679,755,62,728,65,850,396,338,364,32,297,42,32,32,73,87,76,87,54,54,54,85,87,920,786,820,75,848],
        [954,87,393,292,336,366,32,42,32,32,73,87,87,822,850,71,587,517,561,726,65,758,486,787,75,87,40,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,657,50],
        [523,54,569,42,662,486,42,590,54,725,64,612,658,50,54,54,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,915,951,81,85,87,54],
        [65,76,54,54,292,398,32,850,73,787,887,87,442,31,336,852,73,947,81,785,684,889,87,917,825,87,857,73,952,81,87,817,616,520,54,921,87,658,50,587,561,42,54,75,75,87,76,87],
        [32,87,32,32,32,460,294,396,32,338,849,73,787,852,73,887,87,947,81,785,684,889,87,853,73,917,825,87,952,81,912,854,73,87,87,817,616,661,520,54,565,361,484,590,54,526,54,727],
        [64,759,64,678,356,564,42,64,42,76,54,42,74,75,75,87,76,87,87,32,32,362,753,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,660,50,721,64,756,63,485,589,54,613],
        [525,54,560,42,724,64,759,63,484,590,54,612,526,54,680,64,725,64,63,54,54,54,54,54,566,917,950,81,854,823,785,816,74,73,87,73,87,920,786,852,73,816,946,81,87,87,87,822],
        [850,71,787,683,722,64,757,63,887,87,819,852,71,680,947,81,785,727,76,395,63,760,63,855,73,950,587,525,54,561,341,42,292,356,489,42,43,32,32,54,75,87,87,76,87,76,87,87],
        [54,486,588,54,659,50,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,854,73,950,918,81,819,75,87,87,32,42,484,590,54,818,75,850,73,821,75,915,951,81,85,87,54],
        [54,54,620,486,588,54,657,50,721,65,756,63,817,75,848,73,685,788,852,73,680,821,75,915,951,81,890,87,826,87,854,73,87,87,76,87,76,54,522,658,53,724,65,759,63,725,65,680],
        [394,63,849,73,787,821,75,858,73,76,87,63,54,32,32,10,173,10,663,50,618,50,522,566,40,54,54,10,10,10,10,268,114,216,10,134,267,113,217,10,133,237,10,945,81,266,112,218],
        [10,132,238,10,946,81,169,165,437,397,343,32,296,435,396,295,434,456,30,358,460,32,757,63,620,658,53,722,63,395,345,32,525,487,587,54,561,43,485,589,54,724,63,294,433,563,43,524],
        [54,43,32,32,54,54,43,31,53,32,32,32,31,32,32,31,440,294,396,32,457,364,32,454,753,62,439,398,336,565,42,522,292,452,366,32,519,616,54,664,52,484,590,54,622,54,824,75],
        [850,726,65,918,85,87,75,54,42,32,32,42,32,31,339,525,617,487,562,42,587,54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,622,54,52,54],
        [54,566,519,917,951,81,854,914,820,87,849,73,684,757,62,724,65,787,679,727,62,760,62,887,87,823,87,677,785,76,851,826,73,397,336,489,42,565,42,54,32,73,87,76,76,87,76,786],
        [888,87,850,817,71,73,87,87,87,920,850,823,71,954,87,784,73,87,87,822,851,71,786,585,484,560,42,54,54,75,87,87,42,54,54,42,32,32,358,852,73,786,888,87,460,32,817,920],
        [87,757,63,679,858,73,726,76,617,950,663,657,50,523,54,564,485,589,54,612,658,50,75,75,54,74,75,87,75,76,73,87,32,32,342,457,454,360,32,617,657,50,614,520,54,560,42,488],
        [586,54,659,50,522,54,563,42,485,589,54,525,54,722,64,565,42,366,296,394,32,340,364,294,568,42,662,396,32,338,363,293,397,32,337,441,32,362,292,398,32,336,442,32,453,569,42,660],
        [50,612,484,590,54,817,75,526,54,676,64,723,64,686,758,725,64,917,951,81,854,682,755,62,64,76,87,787,683,754,62,64,76,87,64,76,54,54,32,32,32,42,32,32,42,32,54,32],
        [42,32,32,42,54,54,486,588,54,659,50,562,522,666,54,516,484,590,54,616,54,818,75,560,337,42,295,395,32,363,32,755,62,722,65,339,42,293,397,32,365,32,682,62,850,727,65,823],
        [71,76,76,32,32,54,54,54,42,54,54,620,486,588,54,657,50,817,75,662,516,570,54,658,589,54,50,54,54,562,522,519,664,54,917,951,81,854,888,85,820,87,953,81,914,85,786,850],
        [823,71,394,336,366,32,42,32,73,87,87,87,787,820,75,848,954,87,890,87,825,71,73,87,87,54,42,54,54,522,721,65,656,52,662,488,586,54,819,75,520,723,65,684,753,62,366,296],
        [394,32,340,364,294,396,32,338,659,52,485,589,54,825,75,918,951,81,889,85,854,787,75,913,85,87,87,87,54,32,32,52,32,32,52,76,54,54,566,917,951,81,854,589,519,563,724,65],
        [488,886,85,663,54,952,81,914,820,87,683,754,62,727,65,587,758,364,294,396,32,338,680,517,486,362,292,398,32,336,42,32,32,42,54,42,65,32,32,62,65,85,76,786,820,75,679,755],
        [62,728,65,850,823,71,394,336,366,32,42,32,73,87,76,87,54,54,54,85,87,920,850,823,71,954,87,784,73,87,87,822,851,71,586,516,560,484,727,65,757,788,75,87,65,40,54,54],
        [75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,657,50,523,54,569,42,662,486,42,590,54,725,64,612,658,50,54,54,54,660,52,519,487,587,54,563,42,621,54,724,65,820],
        [75,683,757,62,679,728,65,663,52,566,850,73,914,952,81,85,87,54,65,76,54,54,292,398,32,850,73,786,888,87,336,442,32,852,73,685,948,81,784,683,890,87,949,81,917,826,87,857],
        [73,912,954,81,87,87,816,614,658,50,75,75,87,76,87,76,32,87,32,32,32,460,294,396,32,338,849,73,787,852,73,888,87,948,81,784,683,890,87,853,73,949,81,917,826,87,858,73],
        [912,954,81,87,87,816,614,658,50,75,75,87,76,87,87,32,32,362,753,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,660,50,721,64,756,63,485,589,54,613,525,54,560,42],
        [724,64,759,63,484,590,54,612,526,54,680,64,725,64,63,54,54,54,54,54,566,917,951,81,854,823,785,816,74,73,87,73,87,920,850,818,71,73,87,822,851,71,786,682,723,64,758,63],
        [888,87,818,853,71,587,525,54,561,341,42,292,398,32,356,489,42,43,32,32,54,75,87,76,87,87,54,486,588,54,659,50,562,664,54,616,523,54,358,337,42,295,395,32,851,73,786,821],
        [920,87,852,71,75,73,87,32,42,484,590,54,818,75,850,73,914,952,81,85,87,54,54,54,620,486,588,54,657,50,721,65,756,63,817,75,848,73,685,788,852,73,680,821,75,914,952,81],
        [890,87,826,87,854,73,87,87,76,87,76,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,787,821,75,858,73,76,87,63,54,32,32,10,174,10,620,50,664,50,522,567,40,54],
        [54,10,10,166,946,81,437,398,342,32,297,436,397,296,435,343,32,457,363,32,433,30,453,394,32,30,32,359,459,32,755,63,396,295,434,657,53,395,345,32,357,461,32,726,63,618,523,561],
        [43,54,43,53,32,31,32,32,31,32,32,32,31,32,32,31,440,294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,788,685,757,62,886,87,849,73,684,758,62],
        [947,81,787,683,759,62,887,87,912,81,948,81,918,824,87,852,952,81,344,338,726,62,522,678,563,42,729,62,915,761,62,785,76,890,87,954,81,913,81,87,87,76,42,32,72,87,819,853],
        [71,723,76,922,87,620,680,338,522,728,62,563,42,658,614,50,52,54,42,62,76,75,87,76,87,76,76,87,32,32,339,525,617,487,562,42,587,54,658,50,524,54,42,54,660,52,522,721],
        [65,664,486,563,42,590,54,822,75,516,569,54,622,54,52,54,54,566,519,917,952,81,854,818,71,820,87,849,73,684,757,62,724,65,787,679,727,62,760,62,887,87,823,87,677,785,76,913],
        [888,87,81,87,76,76,87,76,87,920,850,823,71,954,87,784,73,87,87,822,851,71,786,585,484,560,42,54,54,75,87,87,42,54,54,42,32,32,358,852,73,786,888,87,460,32,817,920],
        [87,757,63,679,858,73,726,76,617,950,663,657,50,523,54,564,485,589,54,612,658,50,75,75,54,74,75,87,75,76,73,87,32,32,342,457,454,360,32,617,657,50,614,520,54,560,42,488],
        [586,54,659,50,522,54,563,42,485,589,54,525,54,722,64,565,42,366,296,394,32,340,364,294,568,42,662,396,32,338,363,293,397,32,337,441,32,362,292,398,32,336,442,32,453,569,42,165],
        [660,50,612,484,590,54,817,75,526,54,676,64,723,64,686,758,725,64,917,952,81,854,682,755,62,64,76,87,787,683,754,62,64,76,87,64,76,54,54,50,32,32,32,42,32,32,42,32],
        [54,32,42,32,32,42,54,54,486,588,54,658,50,562,664,54,522,516,484,590,54,616,54,818,75,560,337,42,295,395,32,363,32,755,62,722,65,339,42,293,397,32,365,32,682,62,850,727],
        [65,823,71,76,76,32,32,54,54,54,42,54,54,620,486,588,54,657,50,817,75,662,516,570,54,658,619,50,51,54,54,562,522,519,664,54,917,952,81,854,888,85,914,85,823,87,786,850],
        [394,336,366,32,42,32,73,87,87,87,787,820,75,848,954,87,890,87,394,336,366,32,42,32,73,87,87,54,42,54,54,522,721,65,656,52,662,488,586,54,819,75,520,723,65,684,753,62],
        [366,296,394,32,340,364,294,396,32,338,659,52,485,589,54,825,75,918,951,81,889,85,854,787,75,913,81,87,87,87,54,32,32,52,32,32,52,76,54,54,566,917,952,81,854,818,71,589],
        [519,563,724,65,488,685,886,85,820,87,683,754,62,727,65,663,54,682,755,62,680,728,65,953,81,759,364,294,396,32,338,517,785,76,823,87,851,849,73,913,888,85,81,87,87,42,32,32],
        [62,677,587,65,889,85,914,85,786,850,823,71,394,336,366,32,42,32,73,87,87,65,65,65,76,76,54,54,54,85,87,920,850,823,71,954,87,784,73,87,87,822,851,71,586,516,560,727],
        [65,757,485,788,75,87,54,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,657,50,523,54,569,42,662,486,42,590,54,725,64,612,658,50,54,54,54,660,52,519],
        [487,587,54,563,42,621,54,724,65,820,75,683,757,62,679,728,65,663,52,566,850,73,914,953,81,85,87,54,65,76,54,54,292,398,32,850,73,786,888,87,336,442,32,852,73,685,913,81],
        [948,81,816,922,87,616,520,54,365,356,561,42,486,657,50,587,54,658,50,75,74,32,42,75,87,76,32,87,32,32,32,460,294,396,32,338,849,73,787,852,73,888,87,913,81,948,81,816],
        [922,87,617,784,658,586,526,54,570,54,74,50,75,87,75,87,87,32,32,362,753,63,617,657,50,614,520,54,658,50,663,486,588,54,524,54,721,64,756,63,659,50,485,589,54,660,50,613],
        [525,54,560,42,724,64,759,63,484,590,54,612,526,54,680,64,725,64,63,54,54,54,54,54,566,917,952,81,854,823,785,816,71,73,87,73,87,920,850,818,71,73,87,822,851,71,786,682],
        [723,64,758,63,888,87,818,854,71,586,526,54,560,42,54,75,87,76,87,87,54,486,588,54,658,50,562,664,54,616,523,54,358,337,42,295,395,32,851,73,786,821,920,87,852,71,75,73],
        [87,32,42,484,590,54,818,75,850,73,914,953,81,85,87,54,54,54,620,486,588,54,657,50,721,65,756,63,817,75,848,73,685,788,852,73,680,821,75,914,953,81,890,87,826,87,854,73],
        [87,87,76,87,76,54,522,658,53,724,65,759,63,725,65,680,394,63,849,73,787,821,75,858,73,76,87,63,54,32,32,10,10,10,167,945,81,437,434,340,32,397,343,32,296,457,363,32],
        [395,453,132,433,30,32,30,32,30,359,395,461,32,759,63,726,63,618,523,485,589,54,659,53,561,43,54,54,43,53,31,32,32,31,294,396,32,457,364,32,454,753,62,133,435,30,293,397],
        [32,217,31,453,365,32,754,62,848,73,788,685,757,62,886,87,913,81,947,81,849,73,684,758,62,787,683,759,62,887,87,914,81,919,826,87,850,954,87,342,726,62,336,520,566,42,616,54],
        [663,52,54,42,32,72,87,819,854,71,724,76,340,950,336,520,566,42,616,54,663,52,54,42,32,87,62,87,76,87,76,76,87,32,32,30,32,358,462,31,857,73,824,73,679,759,63,915],
        [953,81,87,87,63,32,32,440,294,396,32,457,364,32,454,753,62,439,293,397,32,453,365,32,754,62,848,73,788,685,757,62,886,87,913,81,947,81,849,73,684,758,62,787,683,759,62,887],
        [87,914,81,919,826,87,850,73,87,819,854,71,724,76,340,950,679,729,62,524,337,565,42,521,620,658,613,585,52,50,52,54,75,42,62,42,76,87,62,87,76,87,76,76,87,32,32,339],
        [525,617,487,562,42,587,54,658,50,524,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,516,569,54,622,54,52,54,54,566,519,917,952,81,854,819,71,848,73,822,87,685,756],
        [62,724,65,682,759,62,788,850,73,888,87,915,81,87,87,76,76,87,920,950,81,850,823,71,784,73,87,87,822,851,71,787,586,560,489,42,40,54,75,87,87,42,54,54,42,32,32,358],
        [852,73,460,32,757,63,683,855,73,950,920,81,819,889,83,948,81,784,729,76,617,677,816,658,564,54,519,484,590,54,50,54,74,75,73,76,75,87,87,87,76,32,32,342,457,454,360,32],
        [617,656,50,614,520,54,560,42,488,586,54,658,50,522,54,563,42,486,588,54,524,54,721,64,564,42,659,50,485,589,54,613,525,54,366,296,394,32,340,567,42,662,364,294,396,32,338,363],
        [293,397,32,337,569,42,441,32,362,292,398,32,336,442,32,453,166,722,64,816,75,917,952,81,854,820,87,849,73,683,756,729,62,680,62,76,64,76,87,788,685,759,725,64,886,87,947,81],
        [752,62,726,64,817,75,851,822,71,677,954,87,753,62,64,76,87,64,76,87,50,32,32,32,42,32,32,42,32,32,42,54,32,32,42,54,54,54,54,486,588,54,658,50,562,664,54,522],
        [516,484,590,54,616,54,818,75,560,337,42,295,395,32,363,32,755,62,722,65,339,42,293,397,32,365,32,682,62,850,727,65,823,71,76,76,32,32,54,54,54,42,54,54,620,486,588,54],
        [658,51,562,664,54,522,519,817,75,917,952,81,854,888,85,915,81,824,87,785,849,73,87,87,87,787,820,75,848,954,87,890,87,394,336,366,32,42,32,73,87,87,54,42,54,54,522,721],
        [65,656,52,662,488,586,54,819,75,520,723,65,684,753,62,590,567,54,365,295,395,32,339,660,52,54,32,32,52,51,76,54,54,566,917,952,81,854,819,71,589,519,563,724,65,684,488,753],
        [62,726,65,886,85,913,81,787,681,822,87,756,76,851,679,728,65,663,54,585,65,398,340,362,32,297,337,42,294,760,62,395,32,850,73,890,87,826,87,786,73,87,32,32,32,73,65,87],
        [76,87,54,76,54,54,85,87,920,950,81,850,823,71,784,73,87,87,822,851,71,586,516,560,727,65,757,485,788,75,87,54,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42],
        [752,62,617,656,50,522,54,569,42,662,365,292,398,32,336,487,42,590,54,725,64,612,657,50,54,54,32,32,42,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,683,757,62,679],
        [728,65,663,52,566,850,73,915,953,81,85,87,54,65,76,54,54,292,398,32,850,73,787,887,87,914,81,336,442,32,852,73,947,81,817,921,87,618,855,71,950,785,661,684,616,520,54,565],
        [359,484,590,54,526,54,727,64,759,64,677,564,42,64,76,54,42,74,75,76,75,87,87,75,87,32,87,32,32,32,460,294,396,32,338,849,73,787,852,73,887,87,914,81,947,81,817,921],
        [87,618,855,71,950,785,661,684,616,520,54,565,361,484,590,54,526,54,727,64,759,64,677,356,564,42,64,42,76,54,42,74,75,76,75,87,87,75,87,87,32,32,362,753,63,617,656,50],
        [614,520,54,657,50,662,487,587,54,523,54,659,50,485,589,54,525,54,722,64,757,63,560,42,724,64,759,63,166,613,816,75,681,562,357,729,64,339,42,293,42,32,42,64,393,292,336,356],
        [725,561,42,64,63,32,32,32,63,54,50,54,54,566,917,952,81,854,819,71,394,336,356,725,759,63,293,788,73,826,87,73,32,63,32,32,73,87,920,950,81,850,818,71,73,87,822,851],
        [71,787,683,722,64,757,63,887,87,819,854,71,950,680,947,81,397,339,359,296,759,63,724,76,785,728,76,676,396,63,762,63,588,524,54,562,489,42,43,54,75,63,87,32,32,32,83,76],
        [87,87,76,87,87,54,486,588,54,658,50,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,854,73,950,920,81,819,75,87,87,32,42,484,590,54,818,75,850,73,821,75,915],
        [953,81,85,87,54,54,54,620,486,588,54,658,51,562,664,54,721,65,756,63,724,65,759,63,817,75,725,65,680,394,63,852,73,821,75,915,953,81,890,85,81,87,63,54,54,522,658,53],
        [724,65,759,63,725,65,680,394,63,849,73,787,821,75,858,73,76,87,63,54,32,32,10,10,10,170,914,81,946,81,437,434,340,32,457,454,360,32,617,614,520,54,661,658,564,54,919,850],
        [823,71,952,81,786,294,888,87,364,396,32,134,344,32,114,30,166,215,10,117,30,218,10,917,81,826,87,361,132,238,10,81,10,72,10,30,72,72,87,87,822,852,71,786,888,87,818,486],
        [855,71,950,524,588,54,166,568,54,114,50,134,215,10,117,50,218,10,922,81,949,81,858,87,521,132,238,10,81,10,74,10,50,74,87,74,87,87,87,486,588,54,524,54,721,64,169,137],
        [168,398,342,32,362,32,754,62,112,30,213,10,136,297,561,42,567,54,725,64,757,62,682,64,727,64,822,852,71,789,76,87,76,32,10,30,50,30,50,54,664,486,588,54,524,54,721,64],
        [752,62,663,485,589,54,613,525,54,560,42,724,64,755,62,484,590,54,169,137,213,51,612,526,54,680,64,561,42,726,64,681,64,816,75,788,851,823,71,76,76,87,54,30,50,54,54,54],
        [563,344,42,365,295,395,32,134,113,30,167,214,10,115,30,216,10,165,397,363,32,42,30,10,10,30,32,42,54,54,566,919,850,823,71,952,81,786,294,888,87,364,396,32,134,344,32,114],
        [30,166,215,10,117,30,218,10,917,81,826,87,361,132,238,10,81,10,72,10,30,72,72,87,87,822,852,71,786,888,87,818,855,71,586,526,54,560,42,54,75,87,87,87,54,486,588,54],
        [656,50,662,525,54,569,54,658,218,51,165,115,50,133,722,64,397,343,32,363,32,756,62,683,64,852,822,71,724,64,76,76,30,10,50,54,562,664,54,616,523,54,343,42,393,43,137,720],
        [64,919,850,823,71,952,81,786,292,362,398,32,116,30,164,30,10,72,72,87,87,822,852,71,786,821,75,87,87,87,30,484,590,54,818,75,850,952,87,823,71,918,888,85,786,294,364,396],
        [32,134,344,32,114,30,166,215,10,117,30,218,10,917,81,826,87,361,132,238,10,81,10,72,10,30,72,72,87,87,87,54,54,54,656,53,620,486,588,54,659,51,562,664,54,817,75,787],
        [820,75,850,952,87,888,87,823,71,918,295,525,519,214,71,916,81,784,341,398,32,132,366,32,72,30,72,87,54,42,72,87,87,87,54,54,522,658,53,721,65,752,62,723,65,754,62,725],
        [65,755,62,663,486,588,54,823,75,850,952,87,217,51,918,518,683,786,294,662,75,562,889,85,679,759,62,364,396,32,134,344,32,114,30,166,117,30,728,65,826,75,361,917,81,132,238,10],
        [81,10,72,10,30,62,65,54,72,87,76,54,87,87,54,566,726,65,681,758,62,587,65,819,75,850,952,87,823,71,918,889,85,786,294,364,396,32,134,344,32,114,30,166,215,10,117,30],
        [218,10,678,917,81,826,87,361,132,238,10,81,10,72,76,10,30,62,72,87,87,87,757,818,850,71,75,76,65,54,54,294,396,32,218,31,133,115,30,165,344,32,397,366,32,755,62,292],
        [432,30,32,32,31,10,30,32,396,358,344,32,215,31,295,460,32,757,63,620,658,53,722,63,395,525,487,587,54,561,43,485,589,54,724,63,216,31,294,433,563,43,524,54,43,32,32,54],
        [54,43,31,53,32,32,31,294,396,32,460,364,32,454,753,62,137,213,31,436,343,32,136,214,31,617,614,520,54,661,658,564,54,590,522,54,722,64,757,62,678,62,725,64,682,62,566,54],
        [759,62,854,820,71,789,76,87,76,50,486,588,54,524,54,565,42,724,64,681,62,759,62,727,64,168,567,54,683,62,820,854,71,76,76,50,54,664,486,588,54,524,54,565,42,570,54,724],
        [64,681,62,759,62,728,64,484,590,54,612,526,54,686,64,817,849,71,75,76,54,54,54,566,919,850,823,71,952,81,787,72,87,87,822,852,71,786,682,725,760,64,676,821,76,87,76,62],
        [76,87,87,54,486,588,54,656,50,662,525,54,569,54,725,64,682,62,759,62,854,820,71,789,76,87,76,562,523,516,666,54,484,590,54,616,54,818,75,850,952,87,823,71,918,787,72,87],
        [87,87,54,54,42,54,54,620,486,588,54,659,51,562,664,54,523,519,721,65,756,62,724,65,681,62,728,65,760,62,683,62,820,850,71,75,76,54,42,54,54,522,657,53,724,65,681,62],
        [759,62,661,728,65,588,570,54,484,516,587,54,821,75,849,952,87,788,76,71,76,54,54,51,65,54,30,292,398,32,135,215,31,452,366,32,755,62,849,73,787,683,760,62,887,87,916,81],
        [819,855,71,725,76,338,521,564,42,950,922,81,679,730,62,620,658,614,484,590,54,50,54,52,54,75,76,87,42,62,87,76,87,32,30,32,30,32,31,32,440,294,396,32,457,364,32,454],
        [753,62,439,293,397,32,453,365,32,754,62,848,73,788,685,757,62,886,87,849,73,684,758,62,787,683,759,62,887,87,919,826,87,850,73,87,819,855,71,725,76,340,950,679,729,62,524,337],
        [565,42,521,620,658,613,484,590,54,164,116,50,132,50,10,50,54,52,54,75,42,62,42,76,87,62,87,76,87,76,76,87,32,32,339,525,617,487,562,42,587,54,523,657,569,54,165,115],
        [50,133,216,10,589,54,50,10,50,54,42,54,660,52,522,721,65,664,486,563,42,590,54,822,75,850,516,569,54,952,87,217,51,622,54,52,54,87,54,566,519,919,850,823,71,952,81,788],
        [73,71,87,822,852,71,786,585,484,560,42,54,54,75,87,87,42,54,54,42,32,32,358,852,73,818,920,87,786,618,888,87,215,31,460,32,757,63,679,858,73,726,76,950,759,63,461,336],
        [292,398,32,83,32,32,73,87,76,75,87,87,32,32,342,457,454,360,32,617,614,520,54,560,42,661,564,54,919,850,823,71,952,81,786,394,336,366,32,42,32,73,87,87,822,852,71,786],
        [888,87,818,486,855,71,950,524,588,54,568,54,658,166,114,50,134,215,10,117,50,218,10,922,81,949,81,858,87,521,132,238,10,81,10,74,10,50,54,74,87,74,87,87,87,488,586,54],
        [522,54,563,42,485,589,54,525,54,722,64,565,42,612,366,296,394,32,340,364,294,568,42,662,396,32,338,570,54,363,293,397,32,337,441,32,362,292,398,32,336,442,32,453,169,213,51,484],
        [590,54,817,75,787,683,756,729,62,680,62,856,76,818,74,87,64,76,87,54,50,32,32,32,42,32,32,42,32,54,32,42,32,32,42,54,54,54,486,588,54,656,50,662,525,54,569,54],
        [658,218,51,165,115,50,133,722,64,589,54,51,10,50,54,562,522,516,666,54,484,590,54,616,54,818,75,850,952,87,823,71,918,888,85,786,394,336,366,32,42,32,73,87,87,87,54,54],
        [42,54,54,620,486,588,54,659,51,562,522,664,54,519,817,75,787,820,75,850,952,87,888,87,823,71,918,395,337,365,32,42,32,73,87,87,87,54,42,54,54,522,721,65,656,52,662,589],
        [568,54,486,518,725,65,364,294,396,32,338,661,52,54,32,32,52,54,54,51,566,919,850,823,71,952,81,786,394,336,366,32,42,32,73,87,87,822,852,71,586,516,560,727,65,757,485,788],
        [75,87,54,65,54,54,75,87,54,54,294,396,32,338,456,363,32,561,42,752,62,617,614,520,54,567,42,662,919,850,823,71,73,87,822,852,71,786,683,757,62,726,64,679,888,87,818,486],
        [523,589,54,657,117,50,218,10,132,50,10,54,42,74,87,76,76,87,87,54,486,523,656,52,54,42,54,660,52,519,487,587,54,563,42,621,54,724,65,820,75,850,73,87,54,54,292,398],
        [32,850,73,818,920,87,855,71,950,888,83,786,618,336,442,32,214,71,685,948,81,784,662,616,520,54,565,359,484,590,54,526,54,726,64,757,64,677,564,42,64,76,54,42,74,75,75,87],
        [76,32,75,87,87,87,32,32,32,460,294,396,32,338,849,73,787,852,73,818,920,87,619,888,87,855,71,950,214,71,948,81,784,662,683,616,520,54,565,361,484,590,54,526,54,728,64,760],
        [64,676,64,76,54,42,74,75,76,75,87,87,75,87,87,32,32,362,753,63,617,614,520,54,661,658,564,54,720,64,755,63,722,64,757,63,723,64,758,63,681,726,64,395,63,851,73,818],
        [920,87,855,71,950,889,83,786,486,524,588,54,166,568,54,114,50,134,215,10,117,50,218,10,678,949,81,858,87,521,132,238,10,81,10,74,76,10,50,64,74,87,87,87,725,850,818,71],
        [73,76,63,486,588,54,524,54,721,64,756,63,169,213,51,660,567,54,681,64,725,64,63,484,590,54,167,215,51,612,526,54,561,42,569,54,684,64,729,64,63,54,50,54,50,54,664,486],
        [588,54,524,54,721,64,756,63,663,485,589,54,613,525,54,560,42,724,64,759,63,484,590,54,169,213,51,612,526,54,680,64,725,64,63,54,50,54,54,54,563,359,393,43,919,850,817,71],
        [73,87,822,852,71,683,726,64,679,760,63,786,819,75,87,87,63,76,87,42,54,54,566,919,850,818,71,73,87,822,852,71,786,682,723,64,758,63,888,87,818,855,71,586,526,54,560,42],
        [54,75,87,76,87,87,54,486,588,54,656,50,662,525,54,569,54,725,64,680,754,63,64,63,562,664,54,616,523,54,358,337,42,295,395,32,851,73,818,75,87,32,42,484,590,54,818,75],
        [850,73,87,54,54,54,620,486,588,54,659,51,562,664,54,721,65,756,63,724,65,759,63,817,75,787,853,73,678,818,75,87,76,87,54,54,522,658,53,724,65,759,63,725,65,680,394,63],
        [849,73,787,821,75,858,73,76,87,63,54,32,32,10,10]])
    revert hh
    decide +kernel


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 24000 in
private theorem twentyfourth_grid_of_patterns
    (deny : ∀ pat ∈ ([[5,5,6,6,7,7],[3,3,4,4,5,6,7,7],[3,3,4,4,5,6,6,7],[2,3,3,4,5,5,6,6,7],[2,2,3,3,4,4,5,5,7],[1,1,2,2,4,4,6,7,7]] : List (List ℕ)), ∀ p : ℕ → ℕ,
      (∀ i j, i < j → j < pat.length →
        316 ≤ (Nat.dist (p (3*i)) (p (3*j))+1)^2 +
          (Nat.dist (p (3*i+1)) (p (3*j+1))+1)^2 +
          (Nat.dist (p (3*i+2)) (p (3*j+2))+1)^2) →
      (∀ q, q < 3*pat.length → 12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ 0 < q/3 ∧ pat[q/3-1]! = pat[q/3]! then 5 else 0) ≤ p q ∧
      p q ≤ 12 * (pat[q/3]! / 2^(q%3) % 2) + (if q%3 = 0 ∧ q/3+1 < pat.length ∧ pat[q/3+1]! = pat[q/3]! then 6 else 11)) → False)
    (b : Fin 11 → Fin 3 → Fin 24) :
    ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 316 := by
  by_contra! far
  let oct (a : Fin 3 → Fin 24) : Fin 8 :=
    ⟨(a 0).val/12 + 2*((a 1).val/12) + 4*((a 2).val/12), by
      have := (a 0).isLt; have := (a 1).isLt; have := (a 2).isLt; omega⟩
  let cnt (o : Fin 8) : Fin 3 :=
    ⟨Fintype.card {i // oct (b i) = o}, Nat.lt_succ_of_le (at_most_two_twentyfour far o)⟩
  have total : ∑ o, (cnt o).val = 11 := by
    simpa [cnt] using count_sum (fun i => oct (b i))
  let num := (cnt 0).val+3*((cnt 1).val+3*((cnt 2).val+3*((cnt 3).val+
    3*((cnt 4).val+3*((cnt 5).val+3*((cnt 6).val+3*(cnt 7).val))))))
  have bounds := fun i => (cnt i).isLt
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ : (cnt 0).val<3 ∧ (cnt 1).val<3 ∧ (cnt 2).val<3 ∧ (cnt 3).val<3 ∧
      (cnt 4).val<3 ∧ (cnt 5).val<3 ∧ (cnt 6).val<3 ∧ (cnt 7).val<3 :=
    ⟨bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _⟩
  let idx : Fin 6561 := ⟨num, by dsimp [num]; omega⟩
  have digit (o : Fin 8) : idx.val/3^o.val%3 = (cnt o).val := by
    fin_cases o
    · change num / 1 % 3 = (cnt 0).val
      dsimp only [num]; omega
    · change num / 3 % 3 = (cnt 1).val
      dsimp only [num]; omega
    · change num / 9 % 3 = (cnt 2).val
      dsimp only [num]; omega
    · change num / 27 % 3 = (cnt 3).val
      dsimp only [num]; omega
    · change num / 81 % 3 = (cnt 4).val
      dsimp only [num]; omega
    · change num / 243 % 3 = (cnt 5).val
      dsimp only [num]; omega
    · change num / 729 % 3 = (cnt 6).val
      dsimp only [num]; omega
    · change num / 2187 % 3 = (cnt 7).val
      dsimp only [num]; omega
  let src (r : Fin 48) (o : Fin 8) : Fin 8 :=
    ⟨([16434824,14570689,11788826,9924691,6852524,4988389,2206526,342391,16362248,14498113,7070252,5206117,11571098,9706963,2279102,414967,16205392,12477122,13882393,10154123,6623092,2894822,4300093,571823,16096528,12368258,6804532,3076262,13700953,9972683,4408957,680687,15673952,8217412,13350953,5894413,10882802,3426262,8559803,1103263,15637664,8181124,10991666,3535126,13242089,5785549,8596091,1139551] : List ℕ)[r.val]! / 8^o.val % 8, Nat.mod_lt _ (by decide)⟩
  let pats : List (List ℕ) := [[5,5,6,6,7,7],[3,3,4,4,5,6,7,7],[3,3,4,4,5,6,6,7],[2,3,3,4,5,5,6,6,7],[2,2,3,3,4,4,5,5,7],[1,1,2,2,4,4,6,7,7]]
  let tag (u : Fin 152) := ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,72,73,74,75,76,77,78,79,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,160,161,162,163,164,165,166,167,176,177,178,179,180,181,182,183,192,193,194,195,196,197,198,199,208,209,210,211,212,213,214,215,224,225,226,227,228,229,230,231,240,241,242,243,244,245,246,247] : List ℕ)[u.val]!
  let rot (u : Fin 152) : Fin 48 := ⟨tag u % 48, Nat.mod_lt _ (by decide)⟩
  let req (u : Fin 152) := ([6318,5562,4104,4275,2907,5289] : List ℕ)[tag u/48]!
  let pat (u : Fin 152) := pats[tag u/48]!
  have shape : ∀ u, pat u ∈ pats := by decide +kernel
  have demand : ∀ (u : Fin 152) (o : Fin 8),
      Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} = req u/3^o.val%3 := by
    decide +kernel
  let coverIndex (x : Fin 6561) : Fin 152 :=
    ⟨(([
    0x0,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x40000000000,0x0,0x0,0x0,
    0x0,0x0,0x40000000000000000000000000000000000000000000000,0x0,0x0,0x60000000000000000000000000000000000070000000000,
    0x400050000000000,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x0,0x0,0x40000000000000000000000,0x0,
    0x0,0x0,0x0,0x0,0x0,0x40000000000,
    0x0,0x70000000000000000000000,0x400050000000000060000000000,0x0,0x0,0x40000000000000000000000000000000000000000000000,
    0x0,0x0,0x60000000000000000000000000000000000070000000000,0x400050000000000,0x70000000000000000000000,0x60000000000000000000c000d00000000000c0000000000,
    0x4002d00050000000c000d0000000000,0x0,0x0,0x0,0x0,0x0,
    0x0,0x40000000000000000000000,0x0,0x70000000000000000000000000000000000,0x400050000000000060000000000000000000000,0x0,
    0x0,0x0,0x40000000000,0x0,0x70000000000000000000000,0x400050000000000060000000000,
    0x70000000000000000000000000000000000,0x14001400000000000f0000000000000000000000,0x4000b00050000002500150000000000060000000000,0x0,0x0,0x60000000000000000000000000000000000070000000000,
    0x400050000000000,0x70000000000000000000000,0x60000000000000000001d001600000000000e0000000000,0x4000b00050000001300660000000000,0x300030000000000030000000000000000000000,0x3000300030000000300030000000000030000000000,
    0x3000300000003000300030000000300030000000000,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x0,0x0,0x0,0x40000000000,
    0x0,0x0,0x0,0x0,0x0,0x40000000000000000000000000000000000000000000000,
    0x0,0x0,0x60000000000000000000000000000000000070000000000,0x400050000000000,0x0,0x0,
    0x40000000000000000000000000000000000,0x0,0x70000000000000000000000000000000000000000000000,0x50000000000060000000000000000000000000000000000,0x400,0xc0000000000000000000000000000000000070000000000,
    0xd0000000000060000000000000000000c000d0000000000,0x4002900050000000c00,0x0,0x0,0x0,0x0,
    0x0,0x0,0x40000000000,0x0,0x70000000000000000000000,0x400050000000000060000000000,
    0x0,0x0,0x40000000000000000000000000000000000000000000000,0x0,0x0,0x60000000000000000000000000000000000070000000000,
    0x400050000000000,0x70000000000000000000000,0x600000000000000000067001700000000000f0000000000,0x4002e000500000026001f0000000000,0x0,0x70000000000000000000000000000000000000000000000,
    0x50000000000060000000000000000000000000000000000,0x400,0xe0000000000000000000000000000000000070000000000,0x660000000000060000000000000000001e00270000000000,0x4002a00050000001300,0xc0000000000000000000c000d00000000000c0000000000,
    0xd000000000000000c002d000d0000000c000d0000000000,0x29002d0000000c0029000d0000000c00,0x0,0x0,0x0,0x40000000000,
    0x0,0x70000000000000000000000,0x400050000000000060000000000,0x70000000000000000000000000000000000,0x14001400000000000f0000000000000000000000,0x4000b00050000002100150000000000060000000000,
    0x0,0x0,0x60000000000000000000000000000000000070000000000,0x400050000000000,0x70000000000000000000000,0x60000000000000000001d001600000000002f0000000000,
    0x4000b00050000002200650000000000,0x14001400000000000f0000000000000000000000,0x140014001400000025001500000000000f0000000000,0xb000b00000021002100150000002500150000000000,0x0,0xe0000000000000000000000000000000000070000000000,
    0x650000000000060000000000000000001d00160000000000,0x4000b00050000001300,0xe00000000000000000019001600000000000e0000000000,0x630000000000000019001900160000001a00630000000000,0xb000b00000013006000600000001300,0x3000300030000000300030000000000030000000000,
    0x3000300000003000300030000000300030000000000,0x3000000000003000300000003000300030000000000,0x0,0x0,0x0,0x0,
    0x0,0x0,0x40000000000000000000000000000000000000000000000,0x0,0x0,0x60000000000000000000000000000000000070000000000,
    0x400050000000000,0x0,0x0,0x40000000000000000000000000000000000,0x0,0x70000000000000000000000000000000000000000000000,
    0x50000000000060000000000000000000000000000000000,0x400,0xf0000000000000000000000000000000000070000000000,0x1c0000000000060000000000000000006700170000000000,0x4000a00050000001200,0x0,
    0x70000000000000000000000000000000000,0x400050000000000060000000000000000000000,0x70000000000000000000000000000000000000000000000,0x2400000000000e0000000000000000000000000000000000,0x50000001000100000000000060000000000000000001100,0x20000000000000000000000000000000000000004000a00,
    0x20000000000020000000000000000000200020000000000,0x20000000200020000000000000002000200020000000200,0x2000200000002000200,0x0,0x0,0x40000000000000000000000000000000000000000000000,
    0x0,0x0,0x60000000000000000000000000000000000070000000000,0x400050000000000,0x70000000000000000000000,0x600000000000000000064001700000000000f0000000000,
    0x4000a000500000012001c0000000000,0x0,0x70000000000000000000000000000000000000000000000,0x50000000000060000000000000000000000000000000000,0x400,0x2b0000000000000000000000000000000000070000000000,
    0x1c0000000000060000000000000000006400230000000000,0x4000a00050000001200,0xf00000000000000000062001700000000000f0000000000,0x1800000000000000610061001700000062001b0000000000,0xa000a00000012001800180000001200,0x70000000000000000000000000000000000000000000000,
    0x2000000000000e0000000000000000000000000000000000,0x50000001000100000000000060000000000000000001100,0xe0000000000000000000000000000000000000004000a00,0x2400000000000e0000000000000000001100240000000000,0x100000001000100000000000000011002000200000001100,0x2000000000000000000000000000a000a00000010001000,
    0x20000000000000002000200020000000200020000000000,0x20000000000000002000200000002000200020000000200,0x2000000000002000200000002000200,0x0,0x0,0x60000000000000000000000000000000000070000000000,
    0x400050000000000,0x70000000000000000000000,0x600000000000000000009000900000000002c0000000000,0x4000800050000000800080000000000,0x100010000000000010000000000000000000000,0x1000100010000000100010000000000010000000000,
    0x1000100000001000100010000000100010000000000,0x0,0x280000000000000000000000000000000000070000000000,0x80000000000060000000000000000000900090000000000,0x4000800050000000800,0x2800000000000000000009000900000000002c0000000000,
    0x800000000000000090009000900000028002c0000000000,0x8000800000008000800080000000800,0x1000100010000000100010000000000010000000000,0x1000100000001000100010000000100010000000000,0x1000000000001000100000001000100010000000000,0x0,
    0x0,0x0,0x0,0x0,0x0,0x0,
    0x0,0x0,0x0,0x0] : List ℕ)[x.val/24]! / 256^(x.val%24) % 256) % 152,Nat.mod_lt _ (by decide)⟩
  have cover : ∀ x : Fin 6561, (∑ o : Fin 8, x.val/3^o.val%3) = 11 →
      ∀ o : Fin 8, req (coverIndex x)/3^o.val%3 ≤ x.val/3^(src (rot (coverIndex x)) o).val%3 := by
    decide +kernel
  let u := coverIndex idx
  have hu := cover idx (by simpa only [digit] using total)
  let r := rot u
  let desired (i : Fin (pat u).length) : Fin 8 := ⟨(pat u)[i.val]! % 8, Nat.mod_lt _ (by decide)⟩
  have inj : ∀ v : Fin 48, Function.Injective (src v) := by
    change ∀ v a d, src v a = src v d → a = d
    decide +kernel
  have need (o : Fin 8) : Fintype.card {i // desired i = o} ≤ Fintype.card {j // oct (b j) = src r o} := by
    have eqcard : Fintype.card {i // desired i = o} =
        Fintype.card {i : Fin (pat u).length // (pat u)[i.val]! % 8 = o.val} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)
    rw [eqcard,demand]
    exact (hu o).trans_eq (digit (src r o))
  obtain ⟨sel,hsel⟩ := select_centers desired (fun i => oct (b i)) ⟨src r,inj r⟩ need
  let perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  let ax (v : Fin 48) := perm ⟨v.val/8, (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2 v.isLt⟩
  let bit (v : Fin 48) (t : Fin 3) := decide (v.val/2^t.val%2 = 1)
  let flip (rev : Bool) (a : Fin 24) : Fin 24 := if rev then ⟨23-a.val, lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 23 < 24)⟩ else a
  have flipdist : ∀ f a d, Nat.dist (flip f a).val (flip f d).val = Nat.dist a.val d.val := by decide
  have octbit (x : Fin 3 → Fin 24) (t : Fin 3) :
      (oct x).val/2^t.val%2 = (x t).val/12 := by
    have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
    fin_cases t
    · change ((x 0).val/12 + 2*((x 1).val/12) + 4*((x 2).val/12)) / 1 % 2 = (x 0).val/12
      omega
    · change ((x 0).val/12 + 2*((x 1).val/12) + 4*((x 2).val/12)) / 2 % 2 = (x 1).val/12
      omega
    · change ((x 0).val/12 + 2*((x 1).val/12) + 4*((x 2).val/12)) / 4 % 2 = (x 2).val/12
      omega
  have srcbit : ∀ v o t, (src v o).val/2^(ax v t).val%2 =
      if bit v t then 1-(o.val/2^t.val%2) else o.val/2^t.val%2 := by decide +kernel
  have fliprange : ∀ (f : Bool) (a : Fin 24) (n : Fin 2),
      a.val/12 = (if f then 1-n.val else n.val) →
      12*n.val ≤ (flip f a).val ∧ (flip f a).val ≤ 12*n.val+11 := by decide
  let cell (i : Fin (pat u).length) (t : Fin 3) := flip (bit r t) (b (sel i) (ax r t))
  have raw : ∀ (v : Fin 152) (i : Fin (pat v).length), (pat v)[i.val]! < 8 := by decide +kernel
  have cellrange (i : Fin (pat u).length) (t : Fin 3) :
      12*((pat u)[i.val]! / 2^t.val%2) ≤ (cell i t).val ∧
      (cell i t).val ≤ 12*((pat u)[i.val]! / 2^t.val%2)+11 := by
    have ho := congrArg Fin.val (hsel i)
    change (oct (b (sel i))).val = (src r (desired i)).val at ho
    have hh := srcbit r (desired i) t
    rw [← ho,octbit] at hh
    have hd : (desired i).val = (pat u)[i.val]! := Nat.mod_eq_of_lt (raw u i)
    rw [hd] at hh
    exact fliprange _ _ ⟨(pat u)[i.val]! / 2^t.val % 2,Nat.mod_lt _ (by decide)⟩ hh
  have reorder (v : Fin 6) (f : Fin 3 → ℕ) : ∑ t, f (perm v t) = ∑ t, f t := by
    fin_cases v <;> simp [perm,Fin.sum_univ_three] <;> omega
  have cellfar (i j : Fin (pat u).length) (hij : i ≠ j) :
      316 ≤ ∑ t, (Nat.dist (cell i t).val (cell j t).val + 1)^2 := by
    simp only [cell,flipdist]
    exact (far _ _ (sel.injective.ne hij)).trans_eq (reorder _ (fun t =>
      (Nat.dist (b (sel i) t).val (b (sel j) t).val + 1)^2)).symm
  let mate (v) (i : Fin (pat v).length) : Fin (pat v).length :=
    if hn : i.val+1 < (pat v).length ∧ (pat v)[i.val+1]! = (pat v)[i.val]! then ⟨i.val+1,hn.1⟩
    else if 0 < i.val ∧ (pat v)[i.val-1]! = (pat v)[i.val]! then
      ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else i
  have labels : ∀ v (i : Fin (pat v).length), mate v (mate v i) = i ∧
      (pat v)[(mate v i).val]! = (pat v)[i.val]! ∧
      ((i.val+1 < (pat v).length ∧ (pat v)[i.val+1]! = (pat v)[i.val]!) ↔ i < mate v i) ∧
      ((0 < i.val ∧ (pat v)[i.val-1]! = (pat v)[i.val]!) ↔ mate v i < i) := by decide +kernel
  obtain ⟨ord,oinj,hpair,osorted⟩ := order_pairs (mate u) (fun i => (labels u i).1) (fun i => (cell i 0).val)
  let ordered (i : Fin (pat u).length) := cell (ord i)
  have tagEq (i : Fin (pat u).length) : (pat u)[(ord i).val]! = (pat u)[i.val]! := by
    rcases hpair i with e|e <;> rw [e]
    exact (labels u i).2.1
  have range (i : Fin (pat u).length) (t : Fin 3) :
      12*((pat u)[i.val]!/2^t.val%2) ≤ (ordered i t).val ∧
      (ordered i t).val ≤ 12*((pat u)[i.val]!/2^t.val%2)+11 := by
    simpa only [ordered,tagEq] using cellrange (ord i) t
  have orderedFar (i j : Fin (pat u).length) (hn : i ≠ j) :
      316 ≤ ∑ t, (Nat.dist (ordered i t).val (ordered j t).val + 1)^2 :=
    cellfar (ord i) (ord j) (oinj.ne hn)
  have gap (i : Fin (pat u).length) (hs : i < mate u i) :
      (ordered i 0).val+5 ≤ (ordered (mate u i) 0).val := by
    have same := (labels u i).2.1
    have close (t : Fin 3) : (Nat.dist (ordered i t).val (ordered (mate u i) t).val+1)^2 ≤ 144 := by
      have h1 := range i t
      have h2 := range (mate u i) t
      rw [same] at h2
      have d : Nat.dist (ordered i t).val (ordered (mate u i) t).val+1 ≤ 12 := by
        simp only [Nat.dist]; omega
      exact Nat.pow_le_pow_left d 2
    have one := close 1; have two := close 2
    have hf := orderedFar i (mate u i) hs.ne
    rw [Fin.sum_univ_three] at hf
    have sorted : (ordered i 0).val ≤ (ordered (mate u i) 0).val := osorted i hs
    by_contra! h
    have d : Nat.dist (ordered i 0).val (ordered (mate u i) 0).val + 1 ≤ 5 := by
      simp only [Nat.dist]; omega
    have hh : (Nat.dist (ordered i 0).val (ordered (mate u i) 0).val+1)^2 ≤ 25 := Nat.pow_le_pow_left d 2
    omega
  have orderedRange (i : Fin (pat u).length) (t : Fin 3) :
      12*((pat u)[i.val]! / 2^t.val%2) +
        (if t.val = 0 ∧ 0 < i.val ∧ (pat u)[i.val-1]! = (pat u)[i.val]! then 5 else 0) ≤ (ordered i t).val ∧
      (ordered i t).val ≤ 12*((pat u)[i.val]! / 2^t.val%2) +
        (if t.val = 0 ∧ i.val+1 < (pat u).length ∧ (pat u)[i.val+1]! = (pat u)[i.val]! then 6 else 11) := by
    have hr := range i t
    simp only [(labels u i).2.2.1,(labels u i).2.2.2]
    by_cases ht : t = 0
    · subst t
      have hm := range (mate u i) 0
      rw [(labels u i).2.1] at hm
      constructor
      · by_cases h : mate u i < i
        · have hh := gap (mate u i) (by simpa only [(labels u i).1] using h)
          rw [(labels u i).1] at hh
          simpa [h] using
            (show 12*((pat u)[i.val]! / 2^(0 : Fin 3).val%2)+5 ≤ (ordered i 0).val by omega)
        · simpa [h] using hr.1
      · by_cases h : i < mate u i
        · have hh := gap i h
          simpa [h] using (show (ordered i 0).val ≤ 12*((pat u)[i.val]! / 2^(0 : Fin 3).val%2)+6 by omega)
        · simpa [h] using hr.2
    · have hn : t.val ≠ 0 := fun e => ht (Fin.ext e)
      simpa [hn] using hr
  let p (q : ℕ) := if h : q/3 < (pat u).length then (ordered ⟨q/3,h⟩ ⟨q%3,Nat.mod_lt _ (by decide)⟩).val else 0
  have atcell (i : Fin (pat u).length) (t : Fin 3) : p (3*i.val+t.val) = (ordered i t).val := by
    have d : (3*i.val+t.val)/3 = i.val := by omega
    have m : (3*i.val+t.val)%3 = t.val := by omega
    simp [p,d,m]
  apply deny (pat u) (shape u) p
  · intro i j hij hj
    let a : Fin (pat u).length := ⟨i, by omega⟩
    let d : Fin (pat u).length := ⟨j,hj⟩
    have hf := orderedFar a d (Fin.ne_of_val_ne (Nat.ne_of_lt hij))
    rw [Fin.sum_univ_three] at hf
    have eq0 (k : Fin (pat u).length) : p (3*k.val) = (ordered k 0).val := by simpa using atcell k 0
    simpa only [← eq0,← atcell,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by decide,a,d] using hf
  · intro q hq
    let i : Fin (pat u).length := ⟨q/3,by omega⟩
    let t : Fin 3 := ⟨q%3,Nat.mod_lt _ (by decide)⟩
    have hh := orderedRange i t
    simpa only [p,i,t,dif_pos (show q/3 < (pat u).length by omega), Nat.mod_mod] using hh

/-- The twenty-four-by-twenty-four-by-twenty-four grid excludes eleven centers at volume thirteen. -/
theorem no_eleven_at_thirteen : ¬ Packable ((13 : ℝ) ^ (1/3 : ℝ)) 11 := by
  intro h
  have he : (13 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 135134/100000 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 24) (W := 135134/100000) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := twentyfourth_grid_of_patterns interval_patterns_thirteen b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 315 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 315)
  have limit : (135134/100000 : ℝ)^2 * 315 < 576 := by norm_num
  have lower : 576 ≤ (135134/100000 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (24 : ℝ)^2 = 576 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- Ten centers attain the maximum at volume thirteen. -/
theorem exact_at_thirteen : a 13 = data.getD 12 0 := by
  apply value_of_attained_bound (table_packable 13 (by decide) (by decide))
  intro k hk
  change k ≤ 10
  by_contra! hlarge
  exact no_eleven_at_thirteen (packable_mono (by decide : 13 ≤ 13) (by omega) hk)

/-- A finite box bound makes the supremum an upper bound on every
achievable count. In particular it bounds all 34 explicit constructions. -/
theorem table_lower_bound {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 34) :
    data.getD (n - 1) 0 ≤ a n := by
  exact le_csSup (s := {k : ℕ | Packable ((n : ℝ) ^ (1/3 : ℝ)) k})
    ⟨64, fun _ hk ↦ packable_count_le_64 hN hk⟩ (table_packable n hn hN)

/-- Exact maxima at each integer volume from 1 through 10. -/
theorem exact_small_volumes {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 10) :
    a n = data.getD (n - 1) 0 := by
  apply value_of_attained_bound (table_packable n hn (by omega))
  intro k hp
  have le4 (h : n ≤ 6) : k ≤ 4 := by
    by_contra! hk
    exact no_five_at_six (packable_mono h (by omega) hp)
  have le5 (h : n ≤ 7) : k ≤ 5 := by
    by_contra! hk
    exact no_six_at_seven (packable_mono h (by omega) hp)
  interval_cases n <;> first
    | exact packable_le_one_of_volume_le_three (by decide) hp
    | exact packable_le_two_of_volume_le_four (by decide) hp
    | exact le4 (by decide)
    | exact le5 (by decide)
    | exact packable_le_eight_of_volume_le_ten (by decide) hp

/-- At the end of each remaining constant run through volume 18, rule out
the first count above the OEIS entry. -/
def H1 : Prop := ∀ v ∈ ([17, 18] : List ℕ),
  ¬ Packable ((v : ℝ) ^ (1 / 3 : ℝ)) (data.getD (v - 1) 0 + 1)

/-- The corresponding exclusions for the eight remaining larger volumes. -/
def H2 : Prop := ∀ v ∈ ([20, 22, 24, 25, 26, 30, 33, 34] : List ℕ),
  ¬ Packable ((v : ℝ) ^ (1 / 3 : ℝ)) (data.getD (v - 1) 0 + 1)

/-- The remaining volume-fourteen obstruction is finite. The six real
wall inequalities have already been incorporated into the grid bounds. -/
def H3 : Prop := ∀ b : Fin 12 → Fin 3 → Fin 512,
  ∃ i j, i ≠ j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) < 131829

/-- A 512-grid exclusion suffices to rule out twelve centers at volume fourteen. -/
theorem no_twelve_at_fourteen_of_grid (grid : H3) : ¬ Packable ((14 : ℝ) ^ (1/3 : ℝ)) 12 := by
  intro h
  have he : (14 : ℝ) ^ (1/3 : ℝ) ≤ 1 + 141015/100000 :=
    edge_le_one_add (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := packing_cells (g := 512) (W := 141015/100000) (by decide) (by norm_num) he h
  obtain ⟨i,j,hij,hclose⟩ := grid b
  have hcast : (∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2)) ≤ 131828 := by
    exact_mod_cast (by omega :
      (∑ t, (Nat.dist (b i t).val (b j t).val + 1)^2) ≤ 131828)
  have limit : (141015/100000 : ℝ)^2 * 131828 < 262144 := by norm_num
  have lower : 262144 ≤ (141015/100000 : ℝ)^2 *
      ∑ t, (((Nat.dist (b i t).val (b j t).val + 1 : ℕ) : ℝ)^2) := by
    simpa only [Nat.cast_ofNat, show (512 : ℝ)^2 = 262144 by norm_num] using hb i j hij
  exact limit.not_ge (lower.trans (mul_le_mul_of_nonneg_left hcast (sq_nonneg _)))

/-- The finite cell exclusion implies the listed maximum of eleven spheres at volume fourteen. -/
theorem exact_at_fourteen_of_grid (grid : H3) : a 14 = data.getD 13 0 := by
  apply value_of_attained_bound (table_packable 14 (by decide) (by decide))
  intro k hk
  change k ≤ 11
  by_contra! hlarge
  exact no_twelve_at_fourteen_of_grid grid (packable_mono (by decide : 14 ≤ 14) (by omega) hk)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084824.main := by
  intro small large grid n hn hN
  by_cases hsmall : n ≤ 10
  · exact exact_small_volumes hn hsmall
  by_cases h11 : n = 11
  · subst n; exact exact_at_eleven
  by_cases h12 : n = 12
  · subst n; exact exact_at_twelve
  by_cases h13 : n = 13
  · subst n; exact exact_at_thirteen
  by_cases h14 : n = 14
  · subst n; exact exact_at_fourteen_of_grid grid
  have intervals : ∀ i : Fin 20, ∃ j : Fin 35, i.val + 15 ≤ j.val ∧
      data.getD (i.val + 14) 0 = data.getD (j.val - 1) 0 ∧
      (j.val ∈ ([17, 18] : List ℕ) ∨
       j.val ∈ ([20, 22, 24, 25, 26, 30, 33, 34] : List ℕ)) := by decide
  obtain ⟨j, hnj, hcount, hcase⟩ := intervals ⟨n - 15, by omega⟩
  change n - 15 + 15 ≤ j.val at hnj
  change data.getD (n - 15 + 14) 0 = data.getD (j.val - 1) 0 at hcount
  rw [show n - 15 + 14 = n - 1 by omega] at hcount
  have excluded : ¬ Packable ((j.val : ℝ) ^ (1 / 3 : ℝ)) (data.getD (j.val - 1) 0 + 1) :=
    hcase.elim (small _) (large _)
  apply value_of_attained_bound (table_packable n hn hN)
  intro k hk
  by_contra h
  exact excluded (packable_mono (by omega : n ≤ j.val) (by omega) hk)

end OMA.R_oeis_a084824_R2
