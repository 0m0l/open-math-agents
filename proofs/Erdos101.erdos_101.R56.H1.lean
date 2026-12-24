import OMAReductions.R_Erdos101_erdos_101_R56
/- References:
Mathlib contributors, mem_affineSpan_pair_iff_exists_lineMap_eq and AffineMap.lineMap_apply_module',
https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/AffineSpace/AffineSubspace/Basic.html
-/

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R56

namespace R56Geometry

lemma coord (A C : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A C t i = t * (C i - A i) + A i := by
  rw [AffineMap.lineMap_apply_module'] <;> rfl

lemma chord {A C U V : ℝ²} (hu : U ∈ line[ℝ, A, C]) (hv : V ∈ line[ℝ, A, C]) :
    ∃ t : ℝ, ∀ i : Fin 2, V i - U i = t * (C i - A i) := by
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
  obtain ⟨v, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv
  exact ⟨v-u, fun i => by rw [coord, coord]; ring⟩

lemma length_pos {A C : ℝ²} (h : A ≠ C) :
    0 < (C 0 - A 0)^2 + (C 1 - A 1)^2 := by
  by_contra! hn
  have zero₀ : (C 0 - A 0)^2 = 0 := by linarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  have zero₁ : (C 1 - A 1)^2 = 0 := by linarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  have h₀ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero₀)
  have h₁ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero₁)
  apply h
  ext i
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm

end R56Geometry

open R56Geometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  classical
  intro S B hB L hL M hM A b C D hA hC hAC hb hD hbD
  have eL := line_through (hB L hL) hA hC hAC
  have eM := line_through (hB M hM) hb hD hbD
  let x := C 0 - A 0
  let y := C 1 - A 1
  let u := D 0 - b 0
  let v := D 1 - b 1
  let E := ((A 0 - b 0)^2 + (A 1 - b 1)^2) + ((C 0 - D 0)^2 + (C 1 - D 1)^2)
  let F := ((b 0 - C 0)^2 + (b 1 - C 1)^2) + ((D 0 - A 0)^2 + (D 1 - A 1)^2)
  have law : 2*(x*u+y*v) = F-E := by dsimp [x,y,u,v,E,F]; ring
  have gram : (x*v-y*u)^2 + (x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2) := by ring
  have orth (e : E = F) : x*u+y*v = 0 := by linarith only [law,e]
  have allOrth (e : E = F) (U V : ℝ²) (hU : U ∈ L) (hV : V ∈ L)
      (W Z : ℝ²) (hW : W ∈ M) (hZ : Z ∈ M) :
      (V 0-U 0)*(Z 0-W 0)+(V 1-U 1)*(Z 1-W 1) = 0 := by
    rw [← eL] at hU hV
    rw [← eM] at hW hZ
    obtain ⟨s,hs⟩ := chord hU hV
    obtain ⟨t,ht⟩ := chord hW hZ
    rw [hs 0,hs 1,ht 0,ht 1]
    change s*x*(t*u)+s*y*(t*v) = 0
    linear_combination s*t*(orth e)
  refine ⟨law, ?_, ⟨?_, ?_⟩, ?_⟩
  · change 4*(x*v-y*u)^2 = 4*(x^2+y^2)*(u^2+v^2)-(F-E)^2
    rw [← law]
    linear_combination 4*gram
  · intro e U hU V hV W hW Z hZ
    exact allOrth e U V hU hV W Z hW hZ
  · intro H
    have h : x*u+y*v = 0 := H A hA C hC b hb D hD
    change E = F
    linarith only [law,h]
  · intro e
    have area : (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2) := by
      simpa [orth e] using gram
    refine ⟨area, ?_⟩
    have pos : 0 < (x^2+y^2)*(u^2+v^2) := mul_pos (length_pos hAC) (length_pos hbD)
    have det : x*v-y*u ≠ 0 := by
      intro hz
      rw [hz] at area
      linarith
    let s := ((b 0-A 0)*v-(b 1-A 1)*u)/(x*v-y*u)
    let t := ((b 0-A 0)*y-(b 1-A 1)*x)/(x*v-y*u)
    let P := AffineMap.lineMap A C s
    have meet : AffineMap.lineMap b D t = P := by
      ext i
      change AffineMap.lineMap b D t i = AffineMap.lineMap A C s i
      rw [coord, coord]
      fin_cases i
      · change t*u+b 0 = s*x+A 0
        dsimp only [s,t]
        field_simp [det] <;> ring
      · change t*v+b 1 = s*y+A 1
        dsimp only [s,t]
        field_simp [det] <;> ring
    have pl : P ∈ L := by
      rw [← eL]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨s,rfl⟩
    have pm : P ∈ M := by
      rw [← eM]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,meet⟩
    refine ⟨P,pl,pm,?_⟩
    intro Q ql qm
    by_contra h
    have hp := length_pos h
    have hz := allOrth e Q P ql pl Q P qm pm
    nlinarith only [hp,hz]
