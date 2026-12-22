import OMAReductions.R_arxiv_2303_09513_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Rational distance obstructions via finite forcing configurations

The finite rational constructions at squared distances 94, 110, 166, 174, 254, 278,
286 and 334 were found by exact arithmetic using the symmetric-cycle search of
Jonathan Joe and Matt Noble (https://arxiv.org/abs/2303.09513). The squared distance
30 example uses their published points and a direct two-step certificate.
Credit: @pRizz.
-/

namespace OMA.R_arxiv_2303_09513_R1_H2_R2

/-- The triangle-admitting number-theoretic class, treated in Noble's published work. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Squarefree (2 * k) → k % 4 = 3 →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ k) →
    (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt ((2 * k : ℕ) : ℝ))).chromaticNumber ≠ 3

/-- Remaining triangle-free parameters have a finite rational forcing certificate. -/
def H2 : Prop :=
  let V := Fin 3 → ℚ
  let sq (v : V) := v 0 * v 0 + v 1 * v 1 + v 2 * v 2
  let d (u v : V) := sq (u - v)
  ∀ k : ℕ, 3 ≤ k → Squarefree (2 * k) → k % 4 = 3 →
    (∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ k) →
    ¬ (k = 15 ∨ k = 47 ∨ k = 55 ∨ k = 83 ∨ k = 87 ∨ k = 127 ∨ k = 139 ∨ k = 143 ∨ k = 167) →
    ∃ (x y : Fin 5 → V) (z : V) (steps : List V),
      (∀ i, d (x i) (x (i + 1)) = (2 * k : ℕ)) ∧
      (∀ i, i ≠ 2 → d (y i) (x (i - 1)) = (2 * k : ℕ)) ∧
      (∀ i, i ≠ 2 → d (y i) (x (i + 1)) = (2 * k : ℕ)) ∧
      (∀ i, i ≠ 2 → d (y i) z = (2 * k : ℕ)) ∧
      (∀ v ∈ steps, sq v = d (x 2) (x 1 + x 3 - x 2)) ∧ sq steps.sum = (2 * k : ℕ)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_arxiv_2303_09513_R1.H2 := by
  /- Exact rational distance and uniform transport of forced equal colors. -/



  let vec (a b c : ℚ) : (Fin 3 → ℚ) := ![a, b, c]

  let dot (x y : (Fin 3 → ℚ)) : ℚ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

  let sq (x : (Fin 3 → ℚ)) : ℚ := dot x x

  let sqDist (x y : (Fin 3 → ℚ)) : ℚ := sq (x - y)

  have sqDist_symm (x y : (Fin 3 → ℚ)) : sqDist x y = sqDist y x := by
    simp only [sqDist, sq, dot, Pi.sub_apply]
    ring

  let reflect (a x : (Fin 3 → ℚ)) : (Fin 3 → ℚ) := x - (2 * dot a x / sq a) • a

  have reflect_linear_sub (a x y : (Fin 3 → ℚ)) :
      reflect a (x - y) = reflect a x - reflect a y := by
    ext i
    simp only [reflect, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
    ring

  have sq_reflect (a x : (Fin 3 → ℚ)) : sq (reflect a x) = sq x := by
    have hExpand (t : ℚ) : sq (x - t • a) = sq x - 2 * t * dot a x + t^2 * sq a := by
      simp only [sq, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    dsimp only [reflect]
    rw [hExpand]
    by_cases ha : sq a = 0
    · simp [ha]
    · field_simp
      ring

  have reflect_sends (x y : (Fin 3 → ℚ)) (h : sq x = sq y) :
      reflect (x - y) x = y := by
    by_cases hxy : x = y
    · subst y
      simp [reflect, sq, dot]
    · have h2 : 2 * dot (x - y) x = sq (x - y) := by
        simp only [sq, dot, Pi.sub_apply] at h ⊢
        linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
      have hn : sq (x - y) ≠ 0 := by
        intro hz
        apply hxy
        have hz' : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 0 := by
          simpa only [sq, dot, Pi.sub_apply, pow_two] using hz
        have h0n := sq_nonneg (x 0 - y 0)
        have h1n := sq_nonneg (x 1 - y 1)
        have h2n := sq_nonneg (x 2 - y 2)
        have hcoords : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
          have h0 : (x 0 - y 0)^2 = 0 := by nlinarith only [hz', h0n, h1n, h2n]
          have h1 : (x 1 - y 1)^2 = 0 := by nlinarith only [hz', h0n, h1n, h2n]
          have h2' : (x 2 - y 2)^2 = 0 := by nlinarith only [hz', h0n, h1n, h2n]
          exact ⟨sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h0)),
            sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h1)),
            sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using h2'))⟩
        ext i
        fin_cases i
        · exact hcoords.1
        · exact hcoords.2.1
        · exact hcoords.2.2
      dsimp only [reflect]
      rw [h2, div_self hn, one_smul]
      abel

  let proper (s : ℚ) (c : (Fin 3 → ℚ) → (Fin 3)) : Prop :=
    ∀ x y, sqDist x y = s → c x ≠ c y

  let forced (s : ℚ) (u v : (Fin 3 → ℚ)) : Prop :=
    ∀ c, proper s c → c u = c v

  let period (s : ℚ) (v : (Fin 3 → ℚ)) : Prop :=
    ∀ x, forced s (x + v) x

  have sqDist_affine_reflect (a t x y : (Fin 3 → ℚ)) :
      sqDist (t + reflect a x) (t + reflect a y) = sqDist x y := by
    unfold sqDist
    have h : t + reflect a x - (t + reflect a y) = reflect a x - reflect a y := by abel
    rw [h, ← reflect_linear_sub, sq_reflect]

  have period_of_forced {s : ℚ} {a b v : (Fin 3 → ℚ)} (hf : forced s a b)
      (hv : sq v = sqDist a b) : period s v := by
    intro x c hc
    let n := (a - b) - v
    let t := x - reflect n b
    have hProper : proper s (fun y => c (t + reflect n y)) := by
      intro u w hw
      exact hc _ _ ((sqDist_affine_reflect n t u w).trans hw)
    have hB : t + reflect n b = x := by dsimp [t]; abel
    have hReflect : reflect n (a - b) = v := reflect_sends _ _ hv.symm
    have hA : t + reflect n a = x + v := by
      rw [reflect_linear_sub] at hReflect
      rw [← hReflect]
      dsimp [t]
      abel
    have h := hf _ hProper
    change c (t + reflect n a) = c (t + reflect n b) at h
    rwa [hA, hB] at h

  have period_add {s : ℚ} {v w : (Fin 3 → ℚ)} (hv : period s v) (hw : period s w) :
      period s (v + w) := by
    intro x c hc
    rw [← add_assoc, hw (x + v) c hc, hv x c hc]

  have not_proper_of_period_edge {s : ℚ} {v : (Fin 3 → ℚ)} (hv : period s v) (h : sq v = s)
      (c : (Fin 3 → ℚ) → (Fin 3)) : ¬ proper s c := by
    intro hc
    have heq := hv 0 c hc
    rw [zero_add] at heq
    exact hc v 0 (by simpa [sqDist] using h) heq

  have not_chromatic_three (s : ℚ) (hs : 0 < s) (h : ∀ c, ¬ proper s c) :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (s : ℝ))).chromaticNumber ≠ 3 := by
    intro hχ
    have hle : (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (s : ℝ))).chromaticNumber ≤ (3 : ℕ) := by
      exact_mod_cast hχ.le
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    apply h (fun x => c x)
    intro x y hxy
    apply c.valid
    have hne : x ≠ y := by
      intro heq
      subst y
      exact hs.ne' (by simpa [sqDist, sq, dot] using hxy.symm)
    unfold OMA.S_arxiv_2303_09513.distGraph
    rw [SimpleGraph.fromRel_adj, Real.sq_sqrt (by exact_mod_cast hs.le)]
    refine ⟨hne, Or.inl ?_⟩
    simp only [Fin.sum_univ_three]
    simp only [sqDist, sq, dot, Pi.sub_apply, ← Rat.cast_sub, pow_two] at hxy ⊢
    exact_mod_cast hxy

  have third_unique (a b x y : (Fin 3)) (hab : a ≠ b)
      (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    have hx := x.isLt
    have hy := y.isLt
    simp only [ne_eq, Fin.ext_iff] at hab hxa hxb hya hyb
    omega

  have odd_cycle_uses_three (c : Fin 5 → (Fin 3)) (z : (Fin 3)) (avoid : ∀ i, c i ≠ z)
      (cycle : ∀ i, c i ≠ c (i + 1)) : False := by
    have h20 : c 2 = c 0 :=
      third_unique z (c 1) (c 2) (c 0) (avoid 1).symm (avoid 2) (cycle 1).symm (avoid 0) (cycle 0)
    have h42 : c 4 = c 2 :=
      third_unique z (c 3) (c 4) (c 2) (avoid 3).symm (avoid 4) (cycle 3).symm (avoid 2) (cycle 2)
    exact cycle 4 (h42.trans h20)

  have mycielski_cycle (x y : Fin 5 → (Fin 3)) (z : (Fin 3))
      (cycle : ∀ i, x i ≠ x (i + 1))
      (left : ∀ i, y i ≠ x (i - 1))
      (right : ∀ i, y i ≠ x (i + 1))
      (hub : ∀ i, y i ≠ z) : False := by
    let c i := if x i = z then y i else x i
    apply odd_cycle_uses_three c z
    · intro i
      by_cases hi : x i = z <;> simp [c, hi, hub]
    · intro i
      have h : i + 1 - 1 = i := by fin_cases i <;> decide
      by_cases hi : x i = z <;> by_cases hj : x (i + 1) = z
      · exact (cycle i (hi.trans hj.symm)).elim
      · simpa [c, hi, hj] using right i
      · have hl := (left (i + 1)).symm
        rw [h] at hl
        simpa [c, hi, hj] using hl
      · simpa [c, hi, hj] using cycle i

  have unused_color (a b : (Fin 3)) : ∃ c : (Fin 3), c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> decide

  have missing_vertex_forces (x y : Fin 5 → (Fin 3)) (z : (Fin 3))
      (cycle : ∀ i, x i ≠ x (i + 1))
      (left : ∀ i, i ≠ 2 → y i ≠ x (i - 1))
      (right : ∀ i, i ≠ 2 → y i ≠ x (i + 1))
      (hub : ∀ i, i ≠ 2 → y i ≠ z) : x 1 ≠ x 3 := by
    intro h
    obtain ⟨c, hc, hcz⟩ := unused_color (x 1) z
    let y' i := if i = 2 then c else y i
    apply mycielski_cycle x y' z cycle
    · intro i
      by_cases hi : i = 2
      · subst i
        simpa [y'] using hc
      · simpa [y', hi] using left i hi
    · intro i
      by_cases hi : i = 2
      · subst i
        simpa [y', ← h] using hc
      · simpa [y', hi] using right i hi
    · intro i
      by_cases hi : i = 2
      · simpa [y', hi] using hcz
      · simpa [y', hi] using hub i hi

  have forced_from_cycle {s : ℚ} (x y : Fin 5 → (Fin 3 → ℚ)) (z w : (Fin 3 → ℚ))
      (cycle : ∀ i, sqDist (x i) (x (i + 1)) = s)
      (left : ∀ i, i ≠ 2 → sqDist (y i) (x (i - 1)) = s)
      (right : ∀ i, i ≠ 2 → sqDist (y i) (x (i + 1)) = s)
      (hub : ∀ i, i ≠ 2 → sqDist (y i) z = s)
      (hLeft : sqDist w (x 1) = s) (hRight : sqDist w (x 3) = s) :
      forced s (x 2) w := by
    intro c hc
    have hCycle i := hc _ _ (cycle i)
    have h13 := missing_vertex_forces (fun i => c (x i)) (fun i => c (y i)) (c z)
      hCycle (fun i hi => hc _ _ (left i hi)) (fun i hi => hc _ _ (right i hi))
      (fun i hi => hc _ _ (hub i hi))
    exact third_unique _ _ _ _ h13 (hCycle 1).symm (hCycle 2)
      (hc _ _ hLeft) (hc _ _ hRight)



  /- Finite rational coloring obstructions at squared distances 94 and 110. -/


  let x30 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-1) (-2) (5), vec (1) (3) (4), vec (16 / 3) (8 / 15) (94 / 15), vec (5) (2) (1)]
  let y30 : Fin 5 → (Fin 3 → ℚ) := ![vec (-8 / 21) (52 / 21) (40 / 21), vec (146 / 63) (-145 / 63) (277 / 63), vec (0) (0) (0), vec (74 / 21) (-191 / 105) (487 / 105), vec (187 / 63) (1202 / 315) (811 / 315)]
  let z30 : (Fin 3 → ℚ) := vec (37 / 11) (-31 / 55) (-38 / 55)

  have squared_30_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 30)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (30 : ℚ) (by norm_num)
    let w := x30 1 + x30 3 - x30 2
    have hf : forced 30 (x30 2) w := by
      refine forced_from_cycle (x30) (y30) (z30) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-1 / 3) (73 / 15) (104 / 15)
    have ha : period 30 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (16 / 3) (-43 / 15) (-89 / 15)
    have hb : period 30 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x94 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (7) (6) (3), vec (10) (-3) (5), vec (236 / 47) (96 / 47) (-76 / 47), vec (3) (6) (7)]
  let y94 : Fin 5 → (Fin 3 → ℚ) := ![vec (32 / 3) (4 / 3) (32 / 3), vec (3) (-9) (2), vec (0) (0) (0), vec (375 / 47) (45 / 47) (640 / 47), vec (895 / 141) (-1030 / 141) (83 / 141)]
  let z94 : (Fin 3 → ℚ) := vec (158 / 19) (-153 / 19) (191 / 19)

  have squared_94_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 94)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (94 : ℚ) (by norm_num)
    let w := x94 1 + x94 3 - x94 2
    have hf : forced 94 (x94 2) w := by
      refine forced_from_cycle (x94) (y94) (z94) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-704 / 47) (425 / 47) (253 / 47)
    have ha : period 94 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (845 / 47) (-143 / 47) (76 / 47)
    have hb : period 94 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x110 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-9) (-5) (2), vec (-10) (5) (5), vec (-436 / 55) (-98 / 55) (140 / 11), vec (1) (3) (10)]
  let y110 : Fin 5 → (Fin 3 → ℚ) := ![vec (-144 / 61) (176 / 61) (4 / 61), vec (-89 / 11) (-58 / 11) (45 / 11), vec (0) (0) (0), vec (-37 / 5) (-16 / 5) (11), vec (-4989 / 3355) (18473 / 3355) (5906 / 671)]
  let z110 : (Fin 3 → ℚ) := vec (1702 / 833) (-3419 / 833) (5437 / 833)

  have squared_110_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 110)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (110 : ℚ) (by norm_num)
    let w := x110 1 + x110 3 - x110 2
    have hf : forced 110 (x110 2) w := by
      refine forced_from_cycle (x110) (y110) (z110) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-829 / 55) (-232 / 55) (91 / 11)
    have ha : period 110 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (884 / 55) (397 / 55) (19 / 11)
    have hb : period 110 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)



  /- Finite rational coloring obstructions at squared distances 94 and 110. -/


  let x166 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-2) (9) (9), vec (7) (2) (3), vec (-460 / 83) (404 / 83) (306 / 83), vec (6) (7) (9)]
  let y166 : Fin 5 → (Fin 3 → ℚ) := ![vec (256 / 3333) (1024 / 3333) (-934 / 3333), vec (-523 / 249) (1949 / 249) (2494 / 249), vec (0) (0) (0), vec (-17 / 3) (11 / 3) (14 / 3), vec (1679294 / 276639) (2019379 / 276639) (2409547 / 276639)]
  let z166 : (Fin 3 → ℚ) := vec (2600676829 / 1655747727) (-2438991034 / 551915909) (6408956003 / 551915909)

  have squared_166_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 166)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (166 : ℚ) (by norm_num)
    let w := x166 1 + x166 3 - x166 2
    have hf : forced 166 (x166 2) w := by
      refine forced_from_cycle (x166) (y166) (z166) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-1811 / 83) (-605 / 83) (-728 / 83)
    have ha : period 166 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (329 / 83) (1615 / 83) (1208 / 83)
    have hb : period 166 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    let d := vec (1980 / 83) (-429 / 83) (267 / 83)
    have hd : period 166 d :=
      period_of_forced hf (by dsimp only [d, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add (period_add ha hb) hd) (by dsimp only [a, b, d]; decide +kernel)


  let x174 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-13) (-2) (1), vec (-23) (3) (8), vec (-1040 / 87) (8 / 87) (1270 / 87), vec (1) (2) (13)]
  let y174 : Fin 5 → (Fin 3 → ℚ) := ![vec (-20 / 381) (-1700 / 381) (590 / 381), vec (-10) (5) (7), vec (0) (0) (0), vec (-874 / 87) (427 / 87) (557 / 87), vec (27157 / 33147) (-90106 / 33147) (426991 / 33147)]
  let z174 : (Fin 3 → ℚ) := vec (-1175102393 / 111849955) (-902144451 / 111849955) (195543652 / 22369991)

  have squared_174_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 174)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (174 : ℚ) (by norm_num)
    let w := x174 1 + x174 3 - x174 2
    have hf : forced 174 (x174 2) w := by
      refine forced_from_cycle (x174) (y174) (z174) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-1765 / 87) (559 / 87) (632 / 87)
    have ha : period 174 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (1852 / 87) (-385 / 87) (499 / 87)
    have hb : period 174 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x254 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-14) (3) (7), vec (-19) (18) (5), vec (-1708 / 127) (556 / 127) (1414 / 127), vec (2) (5) (15)]
  let y254 : Fin 5 → (Fin 3 → ℚ) := ![vec (-16 / 111) (472 / 111) (-86 / 111), vec (-5) (15) (-2), vec (0) (0) (0), vec (-451 / 127) (2365 / 127) (1126 / 127), vec (24086 / 14097) (125239 / 14097) (4999 / 381)]
  let z254 : (Fin 3 → ℚ) := vec (-822883 / 62457) (1853018 / 312285) (2574929 / 312285)

  have squared_254_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 254)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (254 : ℚ) (by norm_num)
    let w := x254 1 + x254 3 - x254 2
    have hf : forced 254 (x254 2) w := by
      refine forced_from_cycle (x254) (y254) (z254) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-2483 / 127) (3127 / 127) (364 / 127)
    have ha : period 254 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (2737 / 127) (-2492 / 127) (1541 / 127)
    have hb : period 254 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x278 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-13) (-3) (10), vec (-11) (12) (3), vec (-1768 / 139) (-66 / 139) (1936 / 139), vec (1) (9) (14)]
  let y278 : Fin 5 → (Fin 3 → ℚ) := ![vec (12 / 17) (-18 / 17) (12 / 17), vec (-2035 / 139) (-523 / 139) (978 / 139), vec (0) (0) (0), vec (-14) (2) (16), vec (4013 / 2363) (18603 / 2363) (34498 / 2363)]
  let z278 : (Fin 3 → ℚ) := vec (-597 / 547) (-4672 / 547) (8477 / 547)

  have squared_278_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 278)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (278 : ℚ) (by norm_num)
    let w := x278 1 + x278 3 - x278 2
    have hf : forced 278 (x278 2) w := by
      refine forced_from_cycle (x278) (y278) (z278) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-4209 / 139) (-212 / 139) (1817 / 139)
    have ha : period 278 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (4348 / 139) (1463 / 139) (129 / 139)
    have hb : period 278 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x286 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (-14) (3) (9), vec (-17) (-6) (23), vec (-1504 / 143) (1176 / 143) (182 / 11), vec (6) (9) (13)]
  let y286 : Fin 5 → (Fin 3 → ℚ) := ![vec (4 / 9) (-424 / 117) (376 / 117), vec (-3) (-9) (14), vec (0) (0) (0), vec (-69 / 143) (-747 / 143) (214 / 11), vec (99518 / 16731) (77491 / 16731) (19483 / 1287)]
  let z286 : (Fin 3 → ℚ) := vec (4373 / 319) (-15894 / 1595) (18457 / 1595)

  have squared_286_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 286)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (286 : ℚ) (by norm_num)
    let w := x286 1 + x286 3 - x286 2
    have hf : forced 286 (x286 2) w := by
      refine forced_from_cycle (x286) (y286) (z286) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-3649 / 143) (2320 / 143) (127 / 11)
    have ha : period 286 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (4507 / 143) (-1033 / 143) (16 / 11)
    have hb : period 286 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add ha hb) (by dsimp only [a, b]; decide +kernel)


  let x334 : Fin 5 → (Fin 3 → ℚ) := ![vec (0) (0) (0), vec (15) (-10) (-3), vec (30) (-7) (7), vec (3204 / 167) (-272 / 167) (3460 / 167), vec (3) (6) (17)]
  let y334 : Fin 5 → (Fin 3 → ℚ) := ![vec (-214 / 165) (-548 / 165) (62 / 33), vec (7333 / 501) (-5374 / 501) (-1087 / 501), vec (0) (0) (0), vec (56 / 3) (-8 / 3) (62 / 3), vec (42907 / 27555) (65774 / 27555) (99485 / 5511)]
  let z334 : (Fin 3 → ℚ) := vec (183 / 13) (233 / 39) (68 / 13)

  have squared_334_not_three :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt 334)).chromaticNumber ≠ 3 := by
    apply not_chromatic_three (334 : ℚ) (by norm_num)
    let w := x334 1 + x334 3 - x334 2
    have hf : forced 334 (x334 2) w := by
      refine forced_from_cycle (x334) (y334) (z334) w ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · intro i hi
        fin_cases i <;> first | exact (hi rfl).elim | decide +kernel
      · dsimp only [w]
        decide +kernel
      · dsimp only [w]
        decide +kernel
    let a := vec (-3589 / 167) (2201 / 167) (1184 / 167)
    have ha : period 334 a :=
      period_of_forced hf (by dsimp only [a, w]; decide +kernel)
    let b := vec (1473 / 167) (-4107 / 167) (-300 / 167)
    have hb : period 334 b :=
      period_of_forced hf (by dsimp only [b, w]; decide +kernel)
    let d := vec (2617 / 167) (2908 / 167) (1955 / 167)
    have hd : period 334 d :=
      period_of_forced hf (by dsimp only [d, w]; decide +kernel)
    exact not_proper_of_period_edge (period_add (period_add ha hb) hd) (by dsimp only [a, b, d]; decide +kernel)

  /- The squarefree parameters covered by the explicit finite witnesses in this file. -/
  let covered (k : ℕ) : Prop :=
    k = 15 ∨ k = 47 ∨ k = 55 ∨ k = 83 ∨ k = 87 ∨ k = 127 ∨ k = 139 ∨ k = 143 ∨ k = 167

  /- A rational copy of the ten-vertex forcing graph whose antipodal displacement
  length generates a forbidden edge through finitely many steps. -/
  let CycleCertificate (s : ℚ) : Prop :=
    ∃ (x y : Fin 5 → (Fin 3 → ℚ)) (z : (Fin 3 → ℚ)) (steps : List (Fin 3 → ℚ)),
      (∀ i, sqDist (x i) (x (i + 1)) = s) ∧
      (∀ i, i ≠ 2 → sqDist (y i) (x (i - 1)) = s) ∧
      (∀ i, i ≠ 2 → sqDist (y i) (x (i + 1)) = s) ∧
      (∀ i, i ≠ 2 → sqDist (y i) z = s) ∧
      (∀ v ∈ steps, sq v = sqDist (x 2) (x 1 + x 3 - x 2)) ∧
      sq steps.sum = s

  have cycleCertificate_sound {s : ℚ} (hs : 0 < s) (cert : CycleCertificate s) :
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (s : ℝ))).chromaticNumber ≠ 3 := by
    obtain ⟨x, y, z, steps, hCycle, hLeft, hRight, hHub, hSteps, hSum⟩ := cert
    let w := x 1 + x 3 - x 2
    have hwLeft : sqDist w (x 1) = s := by
      change sq (x 1 + x 3 - x 2 - x 1) = s
      rw [show x 1 + x 3 - x 2 - x 1 = x 3 - x 2 by abel]
      change sqDist (x 3) (x 2) = s
      rw [sqDist_symm]
      exact hCycle 2
    have hwRight : sqDist w (x 3) = s := by
      change sq (x 1 + x 3 - x 2 - x 3) = s
      rw [show x 1 + x 3 - x 2 - x 3 = x 1 - x 2 by abel]
      exact hCycle 1
    have hf := forced_from_cycle x y z w hCycle hLeft hRight hHub hwLeft hwRight
    have hPeriods : ∀ v ∈ steps, period s v := fun v hv => period_of_forced hf (hSteps v hv)
    have hSumPeriod (l : List (Fin 3 → ℚ)) (hEach : ∀ v ∈ l, period s v) : period s l.sum := by
      induction l with
      | nil =>
          intro a c _
          simp
      | cons v rest ih =>
          exact period_add (hEach v (List.mem_cons_self ..))
            (ih (fun r hr => hEach r (List.mem_cons_of_mem _ hr)))
    exact not_chromatic_three s hs (not_proper_of_period_edge (hSumPeriod steps hPeriods) hSum)
  intro h1 h2 k hk hs hmod
  by_cases hCovered : covered k
  · change k = 15 ∨ k = 47 ∨ k = 55 ∨ k = 83 ∨ k = 87 ∨
      k = 127 ∨ k = 139 ∨ k = 143 ∨ k = 167 at hCovered
    rcases hCovered with h | h | h | h | h | h | h | h | h <;> subst k
    · exact squared_30_not_three
    · exact squared_94_not_three
    · exact squared_110_not_three
    · exact squared_166_not_three
    · exact squared_174_not_three
    · exact squared_254_not_three
    · exact squared_278_not_three
    · exact squared_286_not_three
    · exact squared_334_not_three
  by_cases hInert : ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ k
  · simpa only [Rat.cast_natCast] using
      cycleCertificate_sound (s := ((2 * k : ℕ) : ℚ)) (by positivity)
        (h2 k hk hs hmod hInert hCovered)
  · exact h1 k hk hs hmod hInert


end OMA.R_arxiv_2303_09513_R1_H2_R2
