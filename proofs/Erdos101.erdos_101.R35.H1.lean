import OMAReductions.R_Erdos101_erdos_101_R35

namespace OMA.Erdos101R35

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem coords {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private theorem generic_center (S : Finset Plane) :
    ∃ o : Plane, Set.InjOn (fun p : Plane => (p 0 - o 0)^2 + (p 1 - o 1)^2) (S : Set Plane) := by
  let P := (S : Set Plane) ×ˢ (S : Set Plane)
  have hP : P.Finite := S.finite_toSet.prod S.finite_toSet
  let slope (z : Plane × Plane) : ℝ := -(z.1 0 - z.2 0) / (z.1 1 - z.2 1)
  obtain ⟨u, hu⟩ := (hP.image slope).exists_notMem
  let D (z : Plane × Plane) : ℝ := (z.1 0 - z.2 0) + u * (z.1 1 - z.2 1)
  let V (p : Plane) : ℝ := (p 0)^2 + (p 1)^2
  let bad (z : Plane × Plane) : ℝ := (V z.1 - V z.2) / (2 * D z)
  obtain ⟨t, ht⟩ := (hP.image bad).exists_notMem
  refine ⟨WithLp.toLp 2 ![t, t*u], ?_⟩
  intro p hp q hq he
  by_contra hn
  have hz : (p, q) ∈ P := ⟨hp, hq⟩
  have hD : D (p, q) ≠ 0 := by
    intro hd
    change (p 0 - q 0) + u * (p 1 - q 1) = 0 at hd
    by_cases h : p 1 = q 1
    · exact hn (coords (by rw [h] at hd; linarith) h)
    · apply hu
      refine ⟨(p, q), hz, ?_⟩
      change -(p 0 - q 0) / (p 1 - q 1) = u
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      linarith
  apply ht
  refine ⟨(p, q), hz, ?_⟩
  change (V p - V q) / (2 * D (p, q)) = t
  apply (div_eq_iff (mul_ne_zero (by norm_num) hD)).2
  change (p 0 - t)^2 + (p 1 - t*u)^2 = (q 0 - t)^2 + (q 1 - t*u)^2 at he
  dsimp only [V, D, Prod.fst, Prod.snd]
  linear_combination he

private theorem line_coord (a b : Plane) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap a b t i = a i + t * (b i - a i) := by
  rw [AffineMap.lineMap_apply_module]
  change (1-t) * a i + t * b i = a i + t * (b i - a i)
  ring

private theorem parameters (o a b : Plane) (hab : a ≠ b) :
    ∃ A B C : ℝ,
      0 < A^2 + B^2 ∧
      (∀ p : Plane, p ∈ line[ℝ, a, b] ↔ A*(p 0-o 0)+B*(p 1-o 1)=C) ∧
      Set.InjOn (fun p : Plane => B*(p 0-o 0)-A*(p 1-o 1)) (line[ℝ, a, b] : Set Plane) ∧
      (∀ p : Plane, p ∈ line[ℝ, a, b] →
        (A^2 + B^2)*((p 0-o 0)^2+(p 1-o 1)^2) = C^2+(B*(p 0-o 0)-A*(p 1-o 1))^2) := by
  let x := b 0 - a 0
  let y := b 1 - a 1
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact hab (coords (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  refine ⟨y, -x, y*(a 0-o 0)-x*(a 1-o 1), ?_, ?_, ?_, ?_⟩
  · rcases hxy with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  · intro p
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      rw [line_coord, line_coord]
      change y*(a 0+t*x-o 0)+ -x*(a 1+t*y-o 1) = y*(a 0-o 0)-x*(a 1-o 1)
      ring
    · intro he
      have hp : y*(p 0-a 0) = x*(p 1-a 1) := by linear_combination he
      by_cases hx : x = 0
      · have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr hx)
        have hz : p 0 = a 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [hx] using hp)).resolve_left hy)
        let t := (p 1-a 1)/y
        have ht : t*y = p 1-a 1 := (div_mul_cancel₀ _ hy)
        refine ⟨t, coords ?_ ?_⟩
        · rw [line_coord]; change a 0 + t*x = p 0; simp [hx, hz]
        · rw [line_coord]; change a 1 + t*y = p 1; linarith
      · let t := (p 0-a 0)/x
        have ht : t*x = p 0-a 0 := (div_mul_cancel₀ _ hx)
        have hmul : x*(t*y-(p 1-a 1)) = 0 := by linear_combination y*ht + hp
        have ht' := (mul_eq_zero.mp hmul).resolve_left hx
        refine ⟨t, coords ?_ ?_⟩
        · rw [line_coord]; change a 0 + t*x = p 0; linarith
        · rw [line_coord]; change a 1 + t*y = p 1; linarith
  · intro p hp q hq he
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    simp only [line_coord] at he
    change -x*(a 0+s*x-o 0)-y*(a 1+s*y-o 1) = -x*(a 0+t*x-o 0)-y*(a 1+t*y-o 1) at he
    have hst : (s-t)*(x^2+y^2) = 0 := by linear_combination -he
    have hpos : 0 < x^2+y^2 := by
      rcases hxy with hx | hy
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hst).resolve_right (ne_of_gt hpos))]
  · intro p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    simp only [line_coord]
    change (y^2+(-x)^2)*((a 0+t*x-o 0)^2+(a 1+t*y-o 1)^2) =
      (y*(a 0-o 0)-x*(a 1-o 1))^2 + (-x*(a 0+t*x-o 0)-y*(a 1+t*y-o 1))^2
    ring

end OMA.Erdos101R35

open EuclideanGeometry

/-- Fix a generic center, then choose normal and tangent data on each line. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35.H1 := by
  classical
  intro S B hB
  obtain ⟨o, ho⟩ := OMA.Erdos101R35.generic_center S
  have hparams : ∀ L : AffineSubspace ℝ ℝ², ∃ A Bc C : ℝ,
      L ∈ B → 0 < A^2+Bc^2 ∧
      (∀ p : ℝ², p ∈ L ↔ A*(p 0-o 0)+Bc*(p 1-o 1)=C) ∧
      Set.InjOn (fun p : ℝ² => Bc*(p 0-o 0)-A*(p 1-o 1)) (L : Set ℝ²) ∧
      (∀ p ∈ L, (A^2+Bc^2)*((p 0-o 0)^2+(p 1-o 1)^2) =
        C^2+(Bc*(p 0-o 0)-A*(p 1-o 1))^2) := by
    intro L
    by_cases hL : L ∈ B
    · obtain ⟨a, _, b, _, hab, rfl⟩ := (hB L hL).1
      obtain ⟨A, Bc, C, h⟩ := OMA.Erdos101R35.parameters o a b hab
      exact ⟨A, Bc, C, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hL h).elim⟩
  choose A Bc C h using hparams
  exact ⟨o, A, Bc, C, ho, h⟩
