import FormalConjectures.ErdosProblems.«1070»

/-!
# Short proof of Erdős Problem 1070 (Moser spindle bound)
-/

open SimpleGraph Finset
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1070.erdos_1070.variants.moser_spindle := by
  intro m
  classical
  let R (p : ℝ × ℝ) : ℝ × ℝ := ((5 * p.1 - √11 * p.2) / 6, (√11 * p.1 + 5 * p.2) / 6)
  let v : Fin 7 → ℝ × ℝ
    | 0 => (0, 0) | 1 => (√3 / 2, 1 / 2) | 2 => (√3 / 2, -1 / 2) | 3 => (√3, 0)
    | 4 => R (√3 / 2, 1 / 2) | 5 => R (√3 / 2, -1 / 2) | 6 => R (√3, 0)
  let pt (p : Fin m × Fin 7) : ℝ² := !₂[(v p.2).1 + 5 * p.1, (v p.2).2]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have b : 1 < √3 ∧ √3 < 2 ∧ 3 < √11 ∧ √11 < 4 ∧ (11 : ℝ) / 2 < √3 * √11 ∧ √3 * √11 < 6 := by
    have : (√3 * √11) ^ 2 = 33 := by rw [mul_pow, h3, h11]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 11, mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 11)]
  have hφ : Function.Injective pt := by
    rintro ⟨i, a⟩ ⟨i', b'⟩ h
    have hx : (v a).1 + 5 * (i : ℝ) = (v b').1 + 5 * (i' : ℝ) := by simpa [pt] using congrArg (· 0) h
    have hy : (v a).2 = (v b').2 := by simpa [pt] using congrArg (· 1) h
    have vx (j : Fin 7) : 0 ≤ (v j).1 ∧ (v j).1 ≤ 2 := by
      fin_cases j <;> dsimp [v, R] <;> constructor <;> linarith
    have hi : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
        (have : _ := (Nat.cast_le (α := ℝ)).2 hlt; push_cast at this; linarith [vx a, vx b'])
    subst hi
    refine Prod.ext rfl ?_
    fin_cases a <;> fin_cases b' <;> dsimp [v, R] at hx hy ⊢ <;> first | rfl | linarith
  set X : Finset ℝ² := univ.image pt
  refine (show X.card = 7 * m by rw [card_image_of_injective _ hφ]; simp [mul_comm]) ▸
    (Erdos1070.f_le X).trans ?_
  obtain ⟨s, hs⟩ := (UnitDistancePlaneGraph (X : Set ℝ²)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  let g (i : Fin m) (j : Fin 7) : X := ⟨pt (i, j), mem_coe.2 (mem_image_of_mem _ (mem_univ _))⟩
  let F (i : Fin m) : Finset (Fin 7) := univ.filter (g i · ∈ s)
  have hfib (i : Fin m) : (F i).card ≤ 2 := by
    let c (j : Fin 7) := if j ∈ F i then 1 else 0
    have d (a b' : Fin 7)
        (hp : (a, b') ∈ ([(0,1),(0,2),(1,2),(3,1),(3,2),(0,4),(0,5),(4,5),(6,4),(6,5),(3,6)] :
          List (Fin 7 × Fin 7)) := by decide) : c a + c b' ≤ 1 := by
      by_cases ha : a ∈ F i <;> by_cases hb : b' ∈ F i <;> simp only [c, ha, hb, ↓reduceIte]
      · exfalso
        have hd : ((v a).1 - (v b').1) ^ 2 + ((v a).2 - (v b').2) ^ 2 = 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            (dsimp [v, R]; ring_nf; try simp only [h3, h11]; try norm_num)
        have h1 : dist (pt (i, a)) (pt (i, b')) = 1 := by
          simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt, Real.dist_eq, sq_abs, hd]
        exact hs.isIndepSet (mem_filter.1 ha).2 (mem_filter.1 hb).2
          (fun h => by simp [show pt (i, a) = pt (i, b') from congrArg Subtype.val h] at h1) h1
      all_goals omega
    have hF : (F i).card = ∑ j : Fin 7, c j := by simp [c]
    rw [hF, Fin.sum_univ_seven]
    have := d 0 1; have := d 0 2; have := d 1 2; have := d 3 1; have := d 3 2
    have := d 0 4; have := d 0 5; have := d 4 5; have := d 6 4; have := d 6 5; have := d 3 6
    omega
  calc s.card
    _ ≤ (univ.biUnion fun i => (F i).image (g i)).card := card_le_card fun x hx => by
        obtain ⟨⟨i, j⟩, -, hij⟩ := mem_image.1 (mem_coe.1 x.2)
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, by
          rwa [show g i j = x from Subtype.ext hij]⟩, Subtype.ext hij⟩⟩
    _ ≤ ∑ i : Fin m, (F i).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    _ ≤ 2 * m := by simpa [mul_comm] using sum_le_sum fun i (_ : i ∈ univ) => hfib i
