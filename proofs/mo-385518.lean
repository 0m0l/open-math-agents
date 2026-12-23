import OMAStatements.S_mo_385518

/-! A multilinear expansion gives all word weights at once. The two-step example uses the identity and a cyclic shift. -/

namespace OMA.S_mo_385518

open Matrix Finset

private lemma hull_weights {n m : ℕ} (P : Fin m → Mat n) (Q : Mat n) :
    Q ∈ convexHull ℝ (Set.range P) ↔
      ∃ w : Row m, Distribution w ∧ Q = ∑ a, w a • P a := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, hw, hsum, hQ⟩
    refine ⟨fun a => if a ∈ s then w a else 0, ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hw i hi
      · exact le_refl _
    · simpa [← Finset.sum_filter] using hsum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hQ
      rw [← hQ]
      simp only [ite_smul, zero_smul, ← Finset.sum_filter]
      simp
  · rintro ⟨w, hw, rfl⟩
    exact mem_convexHull_of_exists_fintype w P hw.1 hw.2 (fun a => ⟨a,rfl⟩) rfl

private lemma expand {n m z : ℕ} (x : Row n) (P : Fin m → Mat n) (p : Fin z → Row m) :
    endpoint x (fun t => ∑ a, p t a • P a) =
      ∑ w : Fin z → Fin m, (∏ t, p t (w t)) • wordEnd x P w := by
  let f := (Matrix.vecMulBilin ℝ ℝ x).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℝ z (Mat n))
  change f (fun t => ∑ a, p t a • P a) = _
  rw [f.map_sum]
  apply sum_congr rfl
  intro w _
  exact f.map_smul_univ (fun t => p t (w t)) (P ∘ w)

private lemma reach_iff {n m z : ℕ} (x : Row n) (P : Fin m → Mat n) (y : Row n) :
    y ∈ reachable z x P ↔ ∃ p : Fin z → Row m, (∀ t, Distribution (p t)) ∧
      y = ∑ w : Fin z → Fin m, (∏ t, p t (w t)) • wordEnd x P w := by
  constructor
  · rintro ⟨Q, hQ,rfl⟩
    choose p hp h using fun t => (hull_weights P _).mp (hQ t)
    exact ⟨p,hp, (congrArg (endpoint x) (funext h)).trans (expand x P p)⟩
  · rintro ⟨p,hp,hy⟩
    exact ⟨_, fun t => (hull_weights P _).mpr ⟨_,hp t,rfl⟩, hy.trans (expand x P p).symm⟩

private lemma reachable_hull {n m z : ℕ} (x : Row n) (P : Fin m → Mat n) :
    convexHull ℝ (reachable z x P) = convexHull ℝ (Set.range (wordEnd (z := z) x P)) := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ..)
    intro y hy
    obtain ⟨p,hp,rfl⟩ := (reach_iff x P y).mp hy
    apply mem_convexHull_of_exists_fintype (fun w : Fin z → Fin m => ∏ t, p t (w t))
      (wordEnd x P)
    · intro w
      exact prod_nonneg fun t _ => (hp t).1 _
    · rw [← Fintype.prod_sum]
      simp [fun t => (hp t).2]
    · exact fun _ => Set.mem_range_self _
    · rfl
  · apply convexHull_mono
    rintro _ ⟨w,rfl⟩
    exact ⟨P ∘ w, fun t => subset_convexHull ℝ _ ⟨w t,rfl⟩, rfl⟩

private def trans3 (a b : ℝ) : Mat 3 := !![a,b,0; 0,a,b; b,0,a]

private def pair3 : Fin 2 → Mat 3 := ![trans3 1 0, trans3 0 1]

private lemma mix3 (a : Row 2) :
    (∑ i, a i • pair3 i) = trans3 (a 0) (a 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, pair3, trans3]

private lemma two3 (a b c e : ℝ) :
    endpoint ![1,0,0] ![trans3 a b, trans3 c e] = ![a*c, a*e+b*c, b*e] := by
  ext i
  fin_cases i <;> simp [endpoint, List.ofFn_succ, Matrix.vecMul, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_three, trans3]

private lemma nonconvex_example : ∃ (x : Row 3) (P : Fin 2 → Mat 3),
    Distribution x ∧ (∀ a, Stochastic (P a)) ∧ ¬ Convex ℝ (reachable 2 x P) := by
  let x : Row 3 := ![1,0,0]
  refine ⟨x,pair3,?_,?_,?_⟩
  · constructor
    · intro j
      fin_cases j <;> norm_num [x]
    · norm_num [x, Fin.sum_univ_three]
      rfl
  · intro k i
    constructor
    · intro j
      fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [pair3,trans3]
    · fin_cases k <;> fin_cases i <;> norm_num [pair3,trans3,Fin.sum_univ_three] <;> rfl
  intro hcv
  have pure (k : Fin 2) : endpoint x ![pair3 k,pair3 k] ∈ reachable 2 x pair3 := by
    refine ⟨_,fun t => ?_,rfl⟩
    fin_cases t <;> exact subset_convexHull ℝ _ ⟨k,rfl⟩
  have hm := hcv (pure 0) (pure 1) (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  obtain ⟨Q,hQ,h⟩ := hm
  obtain ⟨a,_,ha⟩ := (hull_weights pair3 _).mp (hQ 0)
  obtain ⟨b,_,hb⟩ := (hull_weights pair3 _).mp (hQ 1)
  rw [mix3] at ha hb
  have hQ' : Q = ![trans3 (a 0) (a 1),trans3 (b 0) (b 1)] := by
    funext t
    fin_cases t
    · exact ha
    · exact hb
  change (1/2:ℝ) • endpoint ![1,0,0] ![trans3 1 0,trans3 1 0] +
    (1/2:ℝ) • endpoint ![1,0,0] ![trans3 0 1,trans3 0 1] = endpoint ![1,0,0] Q at h
  simp only [hQ', two3] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  norm_num at h₀ h₁ h₂
  change (0:ℝ) + 1/2 = a 1*b 1 at h₂
  rw [zero_add] at h₂
  nlinarith only [sq_nonneg (a 0*b 1-a 1*b 0),
    congrArg (fun t : ℝ => t^2) h₁,
    congrArg₂ (fun s t : ℝ => s*t) h₀ h₂]

end OMA.S_mo_385518

theorem OMA.solution : type_of% @OMA.S_mo_385518.main := by
  refine ⟨?_, OMA.S_mo_385518.nonconvex_example⟩
  intro n m z _ x P _ _
  exact ⟨OMA.S_mo_385518.reach_iff x P, OMA.S_mo_385518.reachable_hull x P⟩
