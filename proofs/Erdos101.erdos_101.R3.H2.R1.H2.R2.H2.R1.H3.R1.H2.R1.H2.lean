import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012.
  The proper collinear triple bound used here is a self-contained proof of the qualitative real-sample form of that theorem. -/

/- Polynomial zero tests for a crossing, with the column pair fixed. -/

namespace OMA.Erdos101A8.Projective

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
  (mem_line_iff_det_eq r2_ext)

private def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

private def join {A : Type*} [Ring A] (p q : A × A) : A × A × A :=
  (p.2-q.2, q.1-p.1, p.1*q.2-p.2*q.1)

private def cross {A : Type*} [Ring A] (p q : A × A × A) : A × A × A :=
  (p.2.1*q.2.2-p.2.2*q.2.1, p.2.2*q.1-p.1*q.2.2, p.1*q.2.1-p.2.1*q.1)

private lemma mem_line_iff_join {a c r : ℝ²} (hac : a ≠ c) :
    let L := join (coords a) (coords c)
    r ∈ line[ℝ, a, c] ↔ L.1*r 0+L.2.1*r 1+L.2.2 = 0 := by
  rw [mem_line_iff_det_eq hac]
  dsimp [join, coords]
  constructor <;> intro h <;> linear_combination h

private lemma point_ne_iff (p q : ℝ²) : p ≠ q ↔ p 0-q 0 ≠ 0 ∨ p 1-q 1 ≠ 0 := by
  rw [← not_and_or, sub_eq_zero, sub_eq_zero]
  exact not_congr ⟨fun h => ⟨congrArg (fun r : ℝ² => r 0) h, congrArg (fun r : ℝ² => r 1) h⟩,
    fun h => r2_ext h.1 h.2⟩

private lemma line_meet (a b c e : ℝ²) (hac : a ≠ c) (hbe : b ≠ e) :
    let L := join (coords a) (coords c)
    let K := join (coords b) (coords e)
    let m := cross L K
    let p : ℝ² := WithLp.toLp 2 ![m.1/m.2.2, m.2.1/m.2.2]
    ((line[ℝ, a, c] ≠ line[ℝ, b, e] ∧ ∃ r : ℝ², r ∈ line[ℝ, a, c] ∧
      r ∈ line[ℝ, b, e]) → m.2.2 ≠ 0) ∧
      (m.2.2 ≠ 0 → line[ℝ, a, c] ≠ line[ℝ, b, e] ∧
        p ∈ line[ℝ, a, c] ∧ p ∈ line[ℝ, b, e] ∧
        ∀ r : ℝ², r ∈ line[ℝ, a, c] → r ∈ line[ℝ, b, e] → r = p) := by
  intro L K m p
  have hx : ∀ r : ℝ², r ∈ line[ℝ, a, c] → r ∈ line[ℝ, b, e] →
      m.2.2*r 0 = m.1 := by
    intro r hr hs
    have hr := (mem_line_iff_join hac).mp hr
    have hs := (mem_line_iff_join hbe).mp hs
    change L.1*r 0+L.2.1*r 1+L.2.2 = 0 at hr
    change K.1*r 0+K.2.1*r 1+K.2.2 = 0 at hs
    change (L.1*K.2.1-L.2.1*K.1)*r 0 = L.2.1*K.2.2-L.2.2*K.2.1
    linear_combination K.2.1*hr-L.2.1*hs
  have hy : ∀ r : ℝ², r ∈ line[ℝ, a, c] → r ∈ line[ℝ, b, e] →
      m.2.2*r 1 = m.2.1 := by
    intro r hr hs
    have hr := (mem_line_iff_join hac).mp hr
    have hs := (mem_line_iff_join hbe).mp hs
    change L.1*r 0+L.2.1*r 1+L.2.2 = 0 at hr
    change K.1*r 0+K.2.1*r 1+K.2.2 = 0 at hs
    change (L.1*K.2.1-L.2.1*K.1)*r 1 = L.2.2*K.1-L.1*K.2.2
    linear_combination L.1*hs-K.1*hr
  have hl (hw : m.2.2 ≠ 0) : p ∈ line[ℝ, a, c] := by
    apply (mem_line_iff_join hac).mpr
    change L.1*(m.1/m.2.2)+L.2.1*(m.2.1/m.2.2)+L.2.2 = 0
    field_simp [hw]
    dsimp only [m, cross]
    ring
  have hk (hw : m.2.2 ≠ 0) : p ∈ line[ℝ, b, e] := by
    apply (mem_line_iff_join hbe).mpr
    change K.1*(m.1/m.2.2)+K.2.1*(m.2.1/m.2.2)+K.2.2 = 0
    field_simp [hw]
    dsimp only [m, cross]
    ring
  have hunique (hw : m.2.2 ≠ 0) (r : ℝ²) (hr : r ∈ line[ℝ, a, c])
      (hs : r ∈ line[ℝ, b, e]) : r = p := by
    apply r2_ext
    · change r 0 = m.1/m.2.2
      exact (eq_div_iff hw).mpr (by simpa [mul_comm] using hx r hr hs)
    · change r 1 = m.2.1/m.2.2
      exact (eq_div_iff hw).mpr (by simpa [mul_comm] using hy r hr hs)
  constructor
  · rintro ⟨hne, r, hr, hs⟩
    have hw : m.2.2 ≠ 0 := by
      intro hw
      apply hne
      have hx0 : m.1 = 0 := by simpa [hw] using (hx r hr hs).symm
      have hy0 : m.2.1 = 0 := by simpa [hw] using (hy r hr hs).symm
      have hsub (s : ℝ²) (hs' : s ∈ line[ℝ, b, e]) : s ∈ line[ℝ, a, c] := by
        apply (mem_line_iff_join hac).mpr
        have heq := (mem_line_iff_join hbe).mp hs'
        change K.1*s 0+K.2.1*s 1+K.2.2 = 0 at heq
        change L.1*s 0+L.2.1*s 1+L.2.2 = 0
        change L.1*K.2.1-L.2.1*K.1 = 0 at hw
        change L.2.1*K.2.2-L.2.2*K.2.1 = 0 at hx0
        change L.2.2*K.1-L.1*K.2.2 = 0 at hy0
        rcases (point_ne_iff b e).mp hbe with h | h
        · have hK : K.2.1 ≠ 0 := by
            change e 0-b 0 ≠ 0
            exact sub_ne_zero.mpr ((sub_ne_zero.mp h).symm)
          refine (mul_eq_zero.mp ?_).resolve_left hK
          linear_combination L.2.1*heq+s 0*hw-hx0
        · have hK : K.1 ≠ 0 := h
          refine (mul_eq_zero.mp ?_).resolve_left hK
          linear_combination L.1*heq-s 1*hw+hy0
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (hsub b (left_mem_affineSpan_pair ℝ b e))
        (hsub e (right_mem_affineSpan_pair ℝ b e)) hbe).symm
    exact hw
  · intro hw
    refine ⟨?_, hl hw, hk hw, hunique hw⟩
    intro heq
    have ha := left_mem_affineSpan_pair ℝ a c
    have hc := right_mem_affineSpan_pair ℝ a c
    exact hac ((hunique hw a ha (heq ▸ ha)).trans (hunique hw c hc (heq ▸ hc)).symm)

private noncomputable def homWitness {σ : Type*} (G : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (x y w : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ m ∈ G.support, C (G.coeff m)*x^(m 0)*y^(m 1)*w^(d-(m 0+m 1))

private lemma exponents_le {G : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : G.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0+m 1 ≤ d := by
  have hh := (le_totalDegree hm).trans hd
  change m.sum (fun _ k => k) ≤ d at hh
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hh

private lemma eval_homWitness {σ : Type*} {G : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : G.totalDegree ≤ d) (η : σ → ℝ) (x y w : MvPolynomial σ ℝ)
    (hw : eval η w ≠ 0) :
    eval η (homWitness G d x y w) = (eval η w)^d *
      eval ![eval η x/eval η w, eval η y/eval η w] G := by
  rw [homWitness, map_sum, eval_eq' _ G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [map_mul, map_pow, eval_C, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_pow]
  have hpow : (eval η w)^d =
      (eval η w)^(m 0)*(eval η w)^(m 1)*(eval η w)^(d-(m 0+m 1)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (exponents_le hd hm)]
  rw [hpow]
  field_simp [hw]

private lemma degree_mul_le {σ : Type*} {f g : MvPolynomial σ ℝ} {a b : ℕ}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) : (f*g).totalDegree ≤ a+b :=
  (totalDegree_mul f g).trans (Nat.add_le_add hf hg)

private lemma degree_sub_le {σ : Type*} {f g : MvPolynomial σ ℝ} {a : ℕ}
    (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ a) : (f-g).totalDegree ≤ a :=
  (totalDegree_sub f g).trans (max_le hf hg)

private lemma homWitness_degree {σ : Type*} {G : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : G.totalDegree ≤ d) {x y w : MvPolynomial σ ℝ}
    (hx : x.totalDegree ≤ 2) (hy : y.totalDegree ≤ 2) (hw : w.totalDegree ≤ 2) :
    (homWitness G d x y w).totalDegree ≤ 2*d := by
  have hp (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) (j : ℕ) :
      (p^j).totalDegree ≤ j*2 :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)
  apply totalDegree_finsetSum_le
  intro m hm
  have h := degree_mul_le (degree_mul_le (degree_mul_le
    (show (C (G.coeff m) : MvPolynomial σ ℝ).totalDegree ≤ 0 by simp) (hp x hx (m 0)))
    (hp y hy (m 1))) (hp w hw (d-(m 0+m 1)))
  have he := exponents_le hd hm
  omega

private lemma literal_iff (G : MvPolynomial (Fin 2) ℝ) (a b c e : ℝ²) :
    let m := cross (join (coords a) (coords c)) (join (coords b) (coords e))
    let p : ℝ² := WithLp.toLp 2 ![m.1/m.2.2, m.2.1/m.2.2]
    (a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ b ≠ e ∧ line[ℝ, a, c] ≠ line[ℝ, b, e] ∧
      ∃ r : ℝ², eval (fun i => r i) G = 0 ∧ r ≠ a ∧ r ≠ c ∧ r ≠ b ∧ r ≠ e ∧
        r ∈ line[ℝ, a, c] ∧ r ∈ line[ℝ, b, e]) ↔
    (a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ b ≠ e ∧ m.2.2 ≠ 0 ∧
      eval (fun i => p i) G = 0 ∧ p ≠ a ∧ p ≠ c ∧ p ≠ b ∧ p ≠ e) := by
  intro m p
  constructor
  · rintro ⟨hab, hce, hac, hbe, hne, r, hz, ha, hc, hb, he, hl, hk⟩
    have hm := line_meet a b c e hac hbe
    have hw := hm.1 ⟨hne, r, hl, hk⟩
    obtain ⟨_, _, _, hu⟩ := hm.2 hw
    have hr : r = p := hu r hl hk
    subst r
    exact ⟨hab, hce, hac, hbe, hw, hz, ha, hc, hb, he⟩
  · rintro ⟨hab, hce, hac, hbe, hw, hz, ha, hc, hb, he⟩
    obtain ⟨hne, hp1, hp2, _⟩ := (line_meet a b c e hac hbe).2 hw
    exact ⟨hab, hce, hac, hbe, hne, p, hz, ha, hc, hb, he, hp1, hp2⟩

private abbrev RowPoly := MvPolynomial (Fin 2 ⊕ Fin 2) ℝ

private noncomputable def leftVar (i : Fin 2) : RowPoly := X (Sum.inl i)
private noncomputable def rightVar (i : Fin 2) : RowPoly := X (Sum.inr i)

private noncomputable def rowMeet (u : ℝ² × ℝ²) : RowPoly × RowPoly × RowPoly :=
  cross (join (C (u.1 0), C (u.1 1)) (leftVar 0, leftVar 1))
    (join (C (u.2 0), C (u.2 1)) (rightVar 0, rightVar 1))

private lemma rowMeet_degree (u : ℝ² × ℝ²) :
    (rowMeet u).1.totalDegree ≤ 2 ∧ (rowMeet u).2.1.totalDegree ≤ 2 ∧
    (rowMeet u).2.2.totalDegree ≤ 2 := by
  have hjoin (a b : ℝ) {x y : RowPoly} (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) :
      let L := join (C a, C b) (x, y)
      L.1.totalDegree ≤ 1 ∧ L.2.1.totalDegree ≤ 1 ∧ L.2.2.totalDegree ≤ 1 := by
    dsimp only [join]
    exact ⟨degree_sub_le (by simp) hy, degree_sub_le hx (by simp),
      degree_sub_le (degree_mul_le (a := 0) (by simp) hy)
        (degree_mul_le (a := 0) (by simp) hx)⟩
  obtain ⟨ha, hb, hc⟩ := hjoin (u.1 0) (u.1 1) (x := leftVar 0) (y := leftVar 1)
    (by simp [leftVar]) (by simp [leftVar])
  obtain ⟨hd, he, hf⟩ := hjoin (u.2 0) (u.2 1) (x := rightVar 0) (y := rightVar 1)
    (by simp [rightVar]) (by simp [rightVar])
  exact ⟨degree_sub_le (degree_mul_le hb hf) (degree_mul_le hc he),
    degree_sub_le (degree_mul_le hc hd) (degree_mul_le ha hf),
    degree_sub_le (degree_mul_le ha he) (degree_mul_le hb hd)⟩

private lemma endpoint_test (X Y W : ℝ) (hW : W ≠ 0) (q : ℝ²) :
    (WithLp.toLp 2 ![X/W, Y/W] : ℝ²) ≠ q ↔
      X-W*q 0 ≠ 0 ∨ Y-W*q 1 ≠ 0 := by
  rw [← not_and_or, sub_eq_zero, sub_eq_zero]
  apply not_congr
  constructor
  · intro h
    have h₀ := congrArg (fun r : ℝ² => r 0) h
    have h₁ := congrArg (fun r : ℝ² => r 1) h
    change X/W = q 0 at h₀
    change Y/W = q 1 at h₁
    exact ⟨by simpa only [mul_comm] using (div_eq_iff hW).mp h₀,
      by simpa only [mul_comm] using (div_eq_iff hW).mp h₁⟩
  · intro h
    apply r2_ext
    · change X/W = q 0
      exact (div_eq_iff hW).mpr (by simpa only [mul_comm] using h.1)
    · change Y/W = q 1
      exact (div_eq_iff hW).mpr (by simpa only [mul_comm] using h.2)

theorem H1_proved :
  ∀ d : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ, G.totalDegree ≤ d →
    let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
    ∀ u : ℝ² × ℝ², ∃ F : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ),
      F.length ≤ 16 ∧ (∀ f ∈ F, f.totalDegree ≤ max 3 (2*d)) ∧
      ∀ v w : ℝ² × ℝ²,
        (∀ f ∈ F,
          eval (Sum.elim (fun i => v.1 i) (fun i => v.2 i)) f = 0 ↔
          eval (Sum.elim (fun i => w.1 i) (fun i => w.2 i)) f = 0) →
        (R u v ↔ R u w) := by
  intro d G hd R u
  let a (i : Fin 2) : RowPoly := C (u.1 i)
  let b (i : Fin 2) : RowPoly := C (u.2 i)
  let x := (rowMeet u).1
  let y := (rowMeet u).2.1
  let z := (rowMeet u).2.2
  let g := homWitness G d x y z
  let F := [leftVar 0-rightVar 0, leftVar 1-rightVar 1,
    a 0-leftVar 0, a 1-leftVar 1, b 0-rightVar 0, b 1-rightVar 1, z, g,
    x-z*a 0, y-z*a 1, x-z*leftVar 0, y-z*leftVar 1,
    x-z*b 0, y-z*b 1, x-z*rightVar 0, y-z*rightVar 1]
  refine ⟨F, le_rfl, ?_, ?_⟩
  · obtain ⟨hx, hy, hz⟩ := rowMeet_degree u
    have hlin (i : Fin 2) : (leftVar i).totalDegree ≤ 1 ∧ (rightVar i).totalDegree ≤ 1 ∧
        (a i).totalDegree ≤ 1 ∧ (b i).totalDegree ≤ 1 := by
      simp [leftVar, rightVar, a, b]
    have h2 : 2 ≤ max 3 (2*d) := (by omega : 2 ≤ 3).trans (le_max_left 3 _)
    have h1 : 1 ≤ max 3 (2*d) := (by omega : 1 ≤ 3).trans (le_max_left 3 _)
    have ht {p q : RowPoly} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 1) :
        (p-z*q).totalDegree ≤ max 3 (2*d) :=
      (degree_sub_le (hp.trans (by omega : 2 ≤ 3)) (degree_mul_le hz hq)).trans (le_max_left 3 _)
    simp only [F, List.forall_mem_cons]
    exact ⟨(degree_sub_le (hlin 0).1 (hlin 0).2.1).trans h1,
      (degree_sub_le (hlin 1).1 (hlin 1).2.1).trans h1,
      (degree_sub_le (hlin 0).2.2.1 (hlin 0).1).trans h1,
      (degree_sub_le (hlin 1).2.2.1 (hlin 1).1).trans h1,
      (degree_sub_le (hlin 0).2.2.2 (hlin 0).2.1).trans h1,
      (degree_sub_le (hlin 1).2.2.2 (hlin 1).2.1).trans h1,
      hz.trans h2, (homWitness_degree hd hx hy hz).trans (le_max_right 3 _),
      ht hx (hlin 0).2.2.1, ht hy (hlin 1).2.2.1, ht hx (hlin 0).1, ht hy (hlin 1).1,
      ht hx (hlin 0).2.2.2, ht hy (hlin 1).2.2.2, ht hx (hlin 0).2.1, ht hy (hlin 1).2.1,
      by simp⟩
  · let E (v : ℝ² × ℝ²) := eval (Sum.elim (fun i => v.1 i) (fun i => v.2 i))
    have flags (v : ℝ² × ℝ²) :
        R u v ↔ u.1 ≠ u.2 ∧
          (E v (leftVar 0-rightVar 0) ≠ 0 ∨ E v (leftVar 1-rightVar 1) ≠ 0) ∧
          (E v (a 0-leftVar 0) ≠ 0 ∨ E v (a 1-leftVar 1) ≠ 0) ∧
          (E v (b 0-rightVar 0) ≠ 0 ∨ E v (b 1-rightVar 1) ≠ 0) ∧
          E v z ≠ 0 ∧ E v g = 0 ∧
          (E v (x-z*a 0) ≠ 0 ∨ E v (y-z*a 1) ≠ 0) ∧
          (E v (x-z*leftVar 0) ≠ 0 ∨ E v (y-z*leftVar 1) ≠ 0) ∧
          (E v (x-z*b 0) ≠ 0 ∨ E v (y-z*b 1) ≠ 0) ∧
          (E v (x-z*rightVar 0) ≠ 0 ∨ E v (y-z*rightVar 1) ≠ 0) := by
      let m := cross (join (coords u.1) (coords v.1)) (join (coords u.2) (coords v.2))
      have hx : E v x = m.1 := by simp [E, x, rowMeet, m, cross, join, coords, leftVar, rightVar]
      have hy : E v y = m.2.1 := by simp [E, y, rowMeet, m, cross, join, coords, leftVar, rightVar]
      have hz : E v z = m.2.2 := by simp [E, z, rowMeet, m, cross, join, coords, leftVar, rightVar]
      have ha (i : Fin 2) : E v (a i) = u.1 i := eval_C _
      have hb (i : Fin 2) : E v (b i) = u.2 i := eval_C _
      have hc (i : Fin 2) : E v (leftVar i) = v.1 i := eval_X _
      have he (i : Fin 2) : E v (rightVar i) = v.2 i := eval_X _
      have hraw := literal_iff G u.1 u.2 v.1 v.2
      change R u v ↔ _ at hraw
      rw [hraw]
      simp only [map_sub, map_mul, ha, hb, hc, he, hx, hy, hz]
      rw [← point_ne_iff v.1 v.2, ← point_ne_iff u.1 v.1, ← point_ne_iff u.2 v.2]
      by_cases hm : m.2.2 = 0
      · simp [m, hm]
      · have hEz : E v z ≠ 0 := by rwa [hz]
        have hg := eval_homWitness hd (Sum.elim (fun i => v.1 i) (fun i => v.2 i)) x y z hEz
        change E v g = (E v z)^d * eval ![E v x/E v z, E v y/E v z] G at hg
        rw [hx, hy, hz] at hg
        have hg0 : E v g = 0 ↔ eval ![m.1/m.2.2, m.2.1/m.2.2] G = 0 := by
          simp [hg, mul_eq_zero, hm]
        change (_ ∧ _ ∧ _ ∧ _ ∧ m.2.2 ≠ 0 ∧ _ ∧ _) ↔ _
        rw [hg0, ← endpoint_test _ _ _ hm u.1, ← endpoint_test _ _ _ hm v.1,
          ← endpoint_test _ _ _ hm u.2, ← endpoint_test _ _ _ hm v.2]
    intro v w h
    change ∀ f ∈ F, E v f = 0 ↔ E w f = 0 at h
    simp only [F, List.forall_mem_cons] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := h
    rw [flags v, flags w]
    exact and_congr Iff.rfl <|
      and_congr (or_congr (not_congr h0) (not_congr h1)) <|
      and_congr (or_congr (not_congr h2) (not_congr h3)) <|
      and_congr (or_congr (not_congr h4) (not_congr h5)) <|
      and_congr (not_congr h6) <| and_congr h7 <|
      and_congr (or_congr (not_congr h8) (not_congr h9)) <|
      and_congr (or_congr (not_congr h10) (not_congr h11)) <|
      and_congr (or_congr (not_congr h12) (not_congr h13))
        (or_congr (not_congr h14) (not_congr h15))

end OMA.Erdos101A8.Projective

/- A product-grid reduction for bounded-overlap crossing incidences. -/

namespace OMA.Erdos101A8

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

/-- The affine crossing predicate is determined by at most sixteen polynomial zero tests in
the row coordinates. The column diagonal test is constant once the column has been fixed. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ, G.totalDegree ≤ d →
    let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
    ∀ u : ℝ² × ℝ², ∃ F : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ),
      F.length ≤ 16 ∧ (∀ f ∈ F, f.totalDegree ≤ max 3 (2*d)) ∧
      ∀ v w : ℝ² × ℝ²,
        (∀ f ∈ F,
          eval (Sum.elim (fun i => v.1 i) (fun i => v.2 i)) f = 0 ↔
          eval (Sum.elim (fun i => w.1 i) (fun i => w.2 i)) f = 0) →
        (R u v ↔ R u w)

/-- One scalar chart for all rows. Monic norms of the homogeneous witness equation give
forward support on each row. If the real source polynomial splits into two conjugate factors,
plane Bézout instead bounds its real sample by the square of the degree. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ G0 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible G0 → 2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    G2 ≠ 0 → G2.totalDegree ≤ d →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) G0 = 0) →
    let R : ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun u v =>
      u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        ∃ r : ℝ², eval (fun i => r i) G2 = 0 ∧
          r ≠ u.1 ∧ r ≠ v.1 ∧ r ≠ u.2 ∧ r ≠ v.2 ∧
          r ∈ line[ℝ, u.1, v.1] ∧ r ∈ line[ℝ, u.2, v.2]
    S.card ≤ d^2 ∨ ∃ x : ℝ² → ℝ, Set.InjOn x (S : Set ℝ²) ∧
      ∀ v : ℝ² × ℝ², ∃ H : MvPolynomial (Fin 2) ℝ,
        H ≠ 0 ∧ H.totalDegree ≤ 20*d^4 ∧
        ∀ u ∈ S ×ˢ S, R u v → eval ![x u.1, x u.2] H = 0

/-- Finite, sampled plane-curve consequence of Milnor, On the Betti numbers of real varieties,
Theorem 2. Realize successive occupied bins by cuts in the gaps, strip cut-line factors,
and charge each occupied open cell to a boundary intersection or a connected component. -/
def H3 : Prop :=
  ∀ D b : ℕ, 1 ≤ D → 1 ≤ b →
    ∀ (S : Finset ℝ) (κ : ℝ → Fin b), MonotoneOn κ (S : Set ℝ) →
    ∀ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 → H.totalDegree ≤ D →
      (((S ×ˢ S).filter (fun p => eval ![p.1, p.2] H = 0)).image
        (fun p => (κ p.1, κ p.2))).card ≤ 30*D^2*b

/-- Local packing on the square of a real plane curve. This is the dimension-two case of
the sign-cell count of Barone–Basu (arXiv:1104.0636, Theorem 1.1) followed by the shatter-function
incidence bound of Fox–Pach–Sheffer–Suk–Zahl (arXiv:1407.5705, Theorem 2.1).
Zero tests are sufficient here. Rows of degree at most M contribute at most M times the
row count, and each larger neighborhood has multiplicity at most M by biclique exclusion. -/
def H4 : Prop :=
  ∀ d K L M : ℕ, ∃ A : ℕ,
    ∀ {α : Type} (P : Finset α) (Q : Finset (ℝ² × ℝ²))
      (G : MvPolynomial (Fin 2) ℝ) (R : α → ℝ² × ℝ² → Prop),
      G ≠ 0 → G.totalDegree ≤ d →
      (∀ v ∈ Q, eval (fun i => v.1 i) G = 0 ∧ eval (fun i => v.2 i) G = 0) →
      (∀ u ∈ P, ∃ F : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ),
        F.length ≤ K ∧ (∀ f ∈ F, f.totalDegree ≤ L) ∧
        ∀ v ∈ Q, ∀ w ∈ Q,
          (∀ f ∈ F,
            eval (Sum.elim (fun i => v.1 i) (fun i => v.2 i)) f = 0 ↔
            eval (Sum.elim (fun i => w.1 i) (fun i => w.2 i)) f = 0) →
          (R u v ↔ R u w)) →
      (∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card = M+1 → Q'.card = M+1 →
        (∀ u ∈ P', ∀ v ∈ Q', R u v) → False) →
      (↑(∑ v ∈ Q, (P.filter (fun u => R u v)).card) : ℝ) ≤
        (A : ℝ) * (P.card * Real.sqrt Q.card + Q.card)

theorem forbids_biclique {α β : Type} (R : α → β → Prop)
    {U : Finset α} {V : Finset β} {M : ℕ}
    (hcap : ∀ v ∈ V,
      (V.filter fun w => M < (U.filter fun u => R u v ∧ R u w).card).card ≤ M)
    {P P' : Finset α} {Q Q' : Finset β}
    (hP : P ⊆ U) (hQ : Q ⊆ V) (hP' : P' ⊆ P) (hQ' : Q' ⊆ Q)
    (hp : P'.card = M+1) (hq : Q'.card = M+1)
    (hR : ∀ u ∈ P', ∀ v ∈ Q', R u v) : False := by
  have hne : Q'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hsub : Q' ⊆ V.filter (fun w => M < (U.filter fun u => R u v ∧ R u w).card) := by
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨hQ (hQ' hw), ?_⟩
    have hcols : P' ⊆ U.filter (fun u => R u v ∧ R u w) := fun u hu =>
      Finset.mem_filter.mpr ⟨hP (hP' hu), hR u hu v hv, hR u hu w hw⟩
    have := Finset.card_le_card hcols
    omega
  have := (Finset.card_le_card hsub).trans (hcap v (hQ (hQ' hv)))
  omega

theorem least_cube (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ n^2 ≤ b^3 ∧ b^3 ≤ 8*n^2 := by
  have hex : ∃ b : ℕ, n^2 ≤ b^3 := ⟨n, Nat.pow_le_pow_right hn (by omega)⟩
  let b := Nat.find hex
  have hb : n^2 ≤ b^3 := Nat.find_spec hex
  have hb1 : 1 ≤ b := by
    by_contra! h
    have hzero : b = 0 := by omega
    have hpos : 0 < n^2 := pow_pos (by omega) _
    simp [hzero] at hb
    omega
  refine ⟨b, hb1, Nat.find_min' hex (Nat.pow_le_pow_right hn (by omega)), hb, ?_⟩
  by_cases hb' : b = 1
  · rw [hb']
    have hpos : 0 < n^2 := pow_pos (by omega) _
    omega
  · have hp : (b-1)^3 < n^2 :=
      Nat.lt_of_not_ge (Nat.find_min hex (by omega : b-1 < Nat.find hex))
    calc
      b^3 ≤ (2*(b-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(b-1)^3 := by ring
      _ ≤ 8*n^2 := by gcongr

theorem ordered_buckets (S : Finset ℝ) {n b : ℕ} (hs : S.card ≤ n)
    (hb : 1 ≤ b) (hbn : b ≤ n) :
    ∃ κ : ℝ → Fin b, MonotoneOn κ (S : Set ℝ) ∧
      ∀ i : Fin b, (S.filter (fun s => κ s = i)).card * b ≤ 2*n := by
  let w := n / b + 1
  have hw : 0 < w := Nat.succ_pos _
  have hwcap : n < b*w := by
    have hrem := Nat.mod_lt n (by omega : 0 < b)
    have hdiv := Nat.mod_add_div n b
    dsimp [w]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwbound : w*b ≤ 2*n := by
    dsimp [w]
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self n b
    omega
  let e := S.orderIsoOfFin rfl
  let k (s : S) : Fin b :=
    ⟨(e.symm s).val / w, (Nat.div_lt_iff_lt_mul hw).mpr
      (lt_of_lt_of_le (e.symm s).isLt (hs.trans hwcap.le))⟩
  let κ (s : ℝ) : Fin b := if h : s ∈ S then k ⟨s, h⟩ else ⟨0, by omega⟩
  refine ⟨κ, ?_, ?_⟩
  · intro s hs' t ht' hst
    change s ∈ S at hs'
    change t ∈ S at ht'
    simp only [κ, dif_pos hs', dif_pos ht']
    exact Nat.div_le_div_right (e.symm.monotone (show (⟨s, hs'⟩ : S) ≤ ⟨t, ht'⟩ from hst))
  · intro i
    have hcard : (S.filter (fun s => κ s = i)).card ≤ w := by
      rw [← Finset.card_range w]
      let rank (s : ℝ) := if h : s ∈ S then (e.symm ⟨s, h⟩).val else 0
      refine Finset.card_le_card_of_injOn (fun s => rank s % w) ?_ ?_
      · intro s _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hw)
      · intro s hs' t ht' he
        obtain ⟨hs', hsi⟩ := Finset.mem_filter.mp hs'
        obtain ⟨ht', hti⟩ := Finset.mem_filter.mp ht'
        have hsi' : rank s / w = i.val := by
          simpa only [κ, rank, k, dif_pos hs'] using congrArg Fin.val hsi
        have hti' : rank t / w = i.val := by
          simpa only [κ, rank, k, dif_pos ht'] using congrArg Fin.val hti
        change rank s % w = rank t % w at he
        have hst : rank s = rank t := by
          rw [← Nat.mod_add_div (rank s) w, ← Nat.mod_add_div (rank t) w, he, hsi', hti']
        have hst' : e.symm ⟨s, hs'⟩ = e.symm ⟨t, ht'⟩ :=
          Fin.ext (by simpa only [rank, dif_pos hs', dif_pos ht'] using hst)
        exact congrArg Subtype.val (e.symm.injective hst')
    exact (Nat.mul_le_mul_right b hcard).trans hwbound

theorem grid_arithmetic {ι : Type} (I : Finset ι) (p q e : ι → ℕ) {A B n b : ℕ}
    (hb : 1 ≤ b) (hbal : n^2 ≤ b^3) (hbup : b^3 ≤ 8*n^2)
    (hp : ∑ i ∈ I, p i ≤ n^2) (hq : ∑ i ∈ I, q i ≤ B*n^2*b)
    (hpmax : ∀ i ∈ I, p i * b^2 ≤ 4*n^2)
    (he : ∀ i ∈ I, (e i : ℝ) ≤ A * (p i * Real.sqrt (q i) + q i)) :
    (∑ i ∈ I, e i)^3 ≤ (8*(A*(3*B+2))^3)*n^8 := by
  let T := ∑ i ∈ I, (p i : ℝ) * Real.sqrt (q i)
  have hcs : T^2 ≤ (∑ i ∈ I, (p i : ℝ)) * ∑ i ∈ I, (p i : ℝ) * q i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * Real.sqrt (q i))
    simpa only [T, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  have hpR : ∑ i ∈ I, (p i : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hp
  have hqR : ∑ i ∈ I, (q i : ℝ) ≤ (B : ℝ)*n^2*b := by exact_mod_cast hq
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbalR : (n : ℝ)^2 ≤ (b : ℝ)^3 := by exact_mod_cast hbal
  have hweighted : (∑ i ∈ I, (p i : ℝ)*q i) * (b : ℝ)^2 ≤
      4*(n : ℝ)^2 * ∑ i ∈ I, (q i : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hh : (p i : ℝ)*(b : ℝ)^2 ≤ 4*(n : ℝ)^2 := by exact_mod_cast hpmax i hi
    calc
      (p i : ℝ)*q i*(b : ℝ)^2 = ((p i : ℝ)*(b : ℝ)^2)*q i := by ring
      _ ≤ (4*(n : ℝ)^2)*q i := by gcongr
  have hTbound : T ≤ 2*((B : ℝ)+1)*n^2*b := by
    have hscaled : T^2*(b : ℝ)^2 ≤ (2*((B : ℝ)+1)*n^2*b)^2*(b : ℝ)^2 := by
      calc
        T^2*(b : ℝ)^2 ≤ (∑ i ∈ I, (p i : ℝ))*((∑ i ∈ I, (p i : ℝ)*q i)*(b : ℝ)^2) := by
          rw [← mul_assoc]
          gcongr
        _ ≤ (n : ℝ)^2 * (4*(n : ℝ)^2 * ((B : ℝ)*n^2*b)) := by
          exact mul_le_mul hpR (hweighted.trans (mul_le_mul_of_nonneg_left hqR (by positivity)))
            (by positivity) (by positivity)
        _ = 4*(B : ℝ)*(n : ℝ)^4*b*(n : ℝ)^2 := by ring
        _ ≤ 4*(B : ℝ)*(n : ℝ)^4*b*(b : ℝ)^3 := by gcongr
        _ ≤ (2*((B : ℝ)+1)*n^2*b)^2*(b : ℝ)^2 := by
          have hB : (B : ℝ) ≤ ((B : ℝ)+1)^2 := by nlinarith [sq_nonneg (B : ℝ)]
          calc
            4*(B : ℝ)*(n : ℝ)^4*b*(b : ℝ)^3
                ≤ 4*((B : ℝ)+1)^2*(n : ℝ)^4*b*(b : ℝ)^3 := by gcongr
            _ = _ := by ring
    have hsq := le_of_mul_le_mul_right hscaled (sq_pos_of_pos hbR)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have htot : (↑(∑ i ∈ I, e i) : ℝ) ≤ (A : ℝ)*(3*B+2)*n^2*b := by
    push_cast
    calc
      ∑ i ∈ I, (e i : ℝ) ≤ ∑ i ∈ I, (A : ℝ)*(p i * Real.sqrt (q i) + q i) :=
        Finset.sum_le_sum he
      _ = (A : ℝ)*(T + ∑ i ∈ I, (q i : ℝ)) := by
        rw [show T + ∑ i ∈ I, (q i : ℝ) =
          ∑ i ∈ I, ((p i : ℝ)*Real.sqrt (q i) + q i) by exact (Finset.sum_add_distrib).symm,
          Finset.mul_sum]
      _ ≤ (A : ℝ)*(2*((B : ℝ)+1)*n^2*b + (B : ℝ)*n^2*b) := by gcongr
      _ = _ := by ring
  have htotN : ∑ i ∈ I, e i ≤ A*(3*B+2)*n^2*b := by exact_mod_cast htot
  calc
    (∑ i ∈ I, e i)^3 ≤ (A*(3*B+2)*n^2*b)^3 := Nat.pow_le_pow_left htotN _
    _ = (A*(3*B+2))^3*n^6*b^3 := by ring
    _ ≤ (A*(3*B+2))^3*n^6*(8*n^2) := by gcongr
    _ = _ := by ring

theorem grid_reindex {α β ι : Type} [DecidableEq ι]
    (I : Finset ι) (U : Finset α) (V : Finset β)
    (R : α → β → Prop) (cell : α → ι) (hI : ∀ u ∈ U, cell u ∈ I) :
    let P := fun i => U.filter (fun u => cell u = i)
    let Q := fun i => V.filter (fun v => ((P i).filter (fun u => R u v)).Nonempty)
    (∑ i ∈ I, (P i).card) = U.card ∧
    (∑ i ∈ I, ∑ v ∈ Q i, ((P i).filter (fun u => R u v)).card) =
      ∑ v ∈ V, (U.filter (fun u => R u v)).card ∧
    (∑ i ∈ I, (Q i).card) = ∑ v ∈ V, ((U.filter (fun u => R u v)).image cell).card := by
  intro P Q
  refine ⟨(Finset.card_eq_sum_card_fiberwise hI).symm, ?_, ?_⟩
  · have hlocal (i : ι) : (∑ v ∈ Q i, ((P i).filter (fun u => R u v)).card) =
        ∑ v ∈ V, ((P i).filter (fun u => R u v)).card := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hnot
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
        (fun hn => hnot (Finset.mem_filter.mpr ⟨hv, hn⟩)))
    simp_rw [hlocal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise
      (show Set.MapsTo cell ↑(U.filter (fun u => R u v)) ↑I from
        fun u hu => hI u (Finset.mem_filter.mp hu).1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext u
    simp [P, and_right_comm]
  · have hs (i : ι) : (Q i).card =
        ∑ v ∈ V, if i ∈ (U.filter (fun u => R u v)).image cell then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      ext v
      simp [Q, P, Finset.Nonempty, and_assoc]
      intro _
      exact exists_congr fun u => and_congr_right fun _ => and_comm
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    have hsub : (U.filter (fun u => R u v)).image cell ⊆ I := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      exact hI u (Finset.mem_filter.mp hu).1
    have hf : I.filter (fun i => i ∈ (U.filter (fun u => R u v)).image cell) =
        (U.filter (fun u => R u v)).image cell := by
      ext i
      exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hf]
    simp

theorem support_grid_bound (hgrid : H3) {n D A : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (S : Finset ℝ²) (V : Finset (ℝ² × ℝ²)) (R : (ℝ² × ℝ²) → (ℝ² × ℝ²) → Prop)
    (hs : S.card ≤ n) (hv : V.card ≤ n^2)
    (x : ℝ² → ℝ) (hx : Set.InjOn x (S : Set ℝ²))
    (hpoly : ∀ v ∈ V, ∃ H : MvPolynomial (Fin 2) ℝ,
      H ≠ 0 ∧ H.totalDegree ≤ D ∧
      ∀ u ∈ S ×ˢ S, R u v → eval ![x u.1, x u.2] H = 0)
    (hlocal : ∀ P ⊆ S ×ˢ S, ∀ Q ⊆ V,
      (↑(∑ v ∈ Q, (P.filter (fun u => R u v)).card) : ℝ) ≤
        (A : ℝ) * (P.card * Real.sqrt Q.card + Q.card)) :
    (∑ v ∈ V, ((S ×ˢ S).filter (fun u => R u v)).card)^3 ≤
      (8*(A*(3*(30*D^2)+2))^3)*n^8 := by
  obtain ⟨b, hb, hbn, hbal, hbup⟩ := least_cube n hn
  let X := S.image x
  have hX : X.card ≤ n := Finset.card_image_le.trans hs
  obtain ⟨κ, hκ, hbucket⟩ := ordered_buckets X hX hb hbn
  let U := S ×ˢ S
  let I : Finset (Fin b × Fin b) := Finset.univ
  let cell (u : ℝ² × ℝ²) := (κ (x u.1), κ (x u.2))
  let P i := U.filter (fun u => cell u = i)
  let Q i := V.filter (fun v => ((P i).filter (fun u => R u v)).Nonempty)
  let edge i := ∑ v ∈ Q i, ((P i).filter (fun u => R u v)).card
  have ⟨hpsum, hesum, hqsum⟩ := grid_reindex I U V R cell (fun _ _ => Finset.mem_univ _)
  change (∑ i ∈ I, (P i).card) = U.card at hpsum
  change (∑ i ∈ I, edge i) = _ at hesum
  change (∑ i ∈ I, (Q i).card) = _ at hqsum
  have hproj : Set.InjOn (fun u : ℝ² × ℝ² => (x u.1, x u.2)) (U : Set (ℝ² × ℝ²)) := by
    intro a ha c hc hh
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (show a ∈ U from ha)
    obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp (show c ∈ U from hc)
    exact Prod.ext (hx ha₁ hc₁ (congrArg Prod.fst hh)) (hx ha₂ hc₂ (congrArg Prod.snd hh))
  have hpmax (i : Fin b × Fin b) : (P i).card*b^2 ≤ 4*n^2 := by
    let X₁ := X.filter (fun s => κ s = i.1)
    let X₂ := X.filter (fun s => κ s = i.2)
    have hPc : (P i).card ≤ X₁.card * X₂.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun u => (x u.1, x u.2)) ?_ ?_
      · intro u hu
        obtain ⟨hu, hi⟩ := Finset.mem_filter.mp (show u ∈ P i from hu)
        obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hu₁, congrArg Prod.fst hi⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hu₂, congrArg Prod.snd hi⟩⟩
      · exact hproj.mono (Finset.filter_subset _ _)
    calc
      (P i).card*b^2 ≤ (X₁.card * X₂.card)*b^2 := by gcongr
      _ = (X₁.card*b)*(X₂.card*b) := by ring
      _ ≤ (2*n)*(2*n) := Nat.mul_le_mul (hbucket i.1) (hbucket i.2)
      _ = 4*n^2 := by ring
  have hrow (v : ℝ² × ℝ²) (hvv : v ∈ V) :
      ((U.filter (fun u => R u v)).image cell).card ≤ 30*D^2*b := by
    obtain ⟨F, hne, hdeg, hzero⟩ := hpoly v hvv
    have hg := hgrid D b hD hb X κ hκ F hne hdeg
    refine le_trans ?_ hg
    apply Finset.card_le_card
    intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    exact Finset.mem_image.mpr ⟨(x u.1, x u.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem x hu₁, Finset.mem_image_of_mem x hu₂⟩,
        hzero u hu hr⟩, rfl⟩
  rw [← hesum]
  apply grid_arithmetic I (fun i => (P i).card) (fun i => (Q i).card) edge hb hbal hbup
  · rw [hpsum, Finset.card_product]
    simpa [pow_two] using Nat.mul_le_mul hs hs
  · rw [hqsum]
    calc
      _ ≤ ∑ _v ∈ V, 30*D^2*b := Finset.sum_le_sum hrow
      _ = V.card*(30*D^2*b) := by simp
      _ ≤ n^2*(30*D^2*b) := Nat.mul_le_mul_right _ hv
      _ = _ := by ring
  · exact fun i _ => hpmax i
  · exact fun i _ => hlocal (P i) (Finset.filter_subset _ _) (Q i) (Finset.filter_subset _ _)

private theorem card_filter_decision {α : Type} {s : Finset α} {p : α → Prop}
    {d₁ d₂ : DecidablePred p} :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  rw [Subsingleton.elim d₁ d₂]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro hsign hproj hgrid hpack d M
  let D := max 1 (20*d^4)
  let B := 30*D^2
  obtain ⟨A, hA⟩ := hpack d 16 (max 3 (2*d)) M
  refine ⟨d^12 + 8*(A*(3*B+2))^3, ?_⟩
  intro n G0 G1 G2 hG0 hG1 hG2 hlo0 hhi0 _ hhi1 _ hhi2
    S0 S1 hs0 hs1 _ hz0 hz1 R Good hGood hcap
  have hV : Good.card ≤ n^2 := by
    calc
      Good.card ≤ (S1 ×ˢ S1).card := Finset.card_le_card hGood
      _ = S1.card * S1.card := Finset.card_product ..
      _ ≤ n*n := Nat.mul_le_mul hs1 hs1
      _ = n^2 := (sq n).symm
  by_cases hn : n = 0
  · subst n
    have hnil : Good = ∅ := Finset.card_eq_zero.mp (by simpa using hV)
    simp [hnil]
  have hn1 : 1 ≤ n := by omega
  obtain hsmall | ⟨x, hx, hF⟩ := hproj d G0 G2 hG0 hlo0 hhi0 hG2.ne_zero hhi2 S0 hz0
  · have hsum : (∑ v ∈ Good, ((S0 ×ˢ S0).filter (fun u => R u v)).card) ≤ d^4*n^2 := by
      calc
        _ ≤ ∑ _v ∈ Good, (S0 ×ˢ S0).card := Finset.sum_le_sum fun _ _ =>
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = Good.card * (S0.card*S0.card) := by simp
        _ ≤ n^2 * (d^2*d^2) := Nat.mul_le_mul hV (Nat.mul_le_mul hsmall hsmall)
        _ = _ := by ring
    calc
      _ ≤ (d^4*n^2)^3 := Nat.pow_le_pow_left hsum _
      _ = d^12*n^6 := by ring
      _ ≤ d^12*n^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))
      _ ≤ _ := by gcongr; exact Nat.le_add_right _ _
  · have hlocal : ∀ P ⊆ S0 ×ˢ S0, ∀ Q ⊆ Good,
        (↑(∑ v ∈ Q, (P.filter (fun u => R u v)).card) : ℝ) ≤
          (A : ℝ) * (P.card * Real.sqrt Q.card + Q.card) := by
      intro P hp Q hq
      have hrows : ∀ v ∈ Q, eval (fun i => v.1 i) G1 = 0 ∧ eval (fun i => v.2 i) G1 = 0 := by
        intro v hv
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_product.mp (hGood (hq hv))
        exact ⟨hz1 _ hv₁, hz1 _ hv₂⟩
      have htest : ∀ u ∈ P, ∃ F : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ),
          F.length ≤ 16 ∧ (∀ f ∈ F, f.totalDegree ≤ max 3 (2*d)) ∧
          ∀ v ∈ Q, ∀ w ∈ Q,
            (∀ f ∈ F,
              eval (Sum.elim (fun i => v.1 i) (fun i => v.2 i)) f = 0 ↔
              eval (Sum.elim (fun i => w.1 i) (fun i => w.2 i)) f = 0) →
            (R u v ↔ R u w) := by
        intro u _
        obtain ⟨F, hlen, hdeg, htest⟩ := hsign d G2 hhi2 u
        exact ⟨F, hlen, hdeg, fun v _ w _ => htest v w⟩
      have hbic : ∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card = M+1 → Q'.card = M+1 →
          (∀ u ∈ P', ∀ v ∈ Q', R u v) → False := by
        intro P' hp' Q' hq'
        apply forbids_biclique R ?_ hp hq hp' hq'
        intro v hv
        convert hcap v hv using 1
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro w _
        apply iff_of_eq
        congr 1
        exact card_filter_decision
      have hest := hA P Q G1 R hG1.ne_zero hhi1 hrows htest hbic
      convert hest using 3
      exact card_filter_decision
    have hest := support_grid_bound (A := A) hgrid hn1 (le_max_left 1 (20*d^4))
      S0 Good R hs0 hV x hx (fun v _ => by
        obtain ⟨F, hne, hdeg, hzero⟩ := hF v
        exact ⟨F, hne, hdeg.trans (le_max_right 1 (20*d^4)), hzero⟩) (by
          intro P hp Q hq
          convert hlocal P hp Q hq using 3
          exact card_filter_decision)
    refine le_trans ?_ (Nat.mul_le_mul_right (n^8) (Nat.le_add_left (8*(A*(3*B+2))^3) (d^12)))
    convert hest using 3 <;> first | rfl | exact card_filter_decision

end OMA.Erdos101A8

/- The real-sample restriction of the A4 hypothesis. -/

namespace H3ElekesSzabo

open AffineSubspace MvPolynomial
open scoped Affine Classical

end H3ElekesSzabo

/- A crude affine Bézout bound, using only Sylvester determinants and univariate roots. -/

namespace H3ElekesSzabo

open Polynomial Finset
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

theorem natDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K[X]) (D : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i, M (σ i) i).natDegree ≤ Fintype.card ι * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg] using hprod

theorem natDegree_resultant_le (f g : K[X][Y]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (natDegree_det_le _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j => simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
              split_ifs <;> simp [hg]
  | right j => simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
               split_ifs <;> simp [hf]

theorem resultant_padded_right_eq_zero_iff [IsAlgClosed K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≠ 0) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ∃ x : K, f.eval x = 0 ∧ g.eval x = 0 := by
  have hf₀ : f ≠ 0 := fun h => hf (by simp [h])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    Polynomial.coeff_natDegree, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf₀)),
    Polynomial.resultant_eq_zero_iff, and_iff_right (Or.inl hf₀),
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K f g]
  push Not
  simp [Polynomial.aeval_def]

/-- Specialization of an elimination polynomial is exact wherever the left degree is retained. -/
theorem map_resultant_eq_zero_iff [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) {f g : R[X]} {m n : ℕ}
    (hm : (f.map φ).natDegree = m) (hm₀ : m ≠ 0) (hn : g.natDegree ≤ n) :
    φ (f.resultant g m n) = 0 ↔
      ∃ x : K, (f.map φ).eval x = 0 ∧ (g.map φ).eval x = 0 := by
  rw [← Polynomial.resultant_map_map, ← hm]
  exact resultant_padded_right_eq_zero_iff (hm.trans_ne hm₀) (Polynomial.natDegree_map_le.trans hn)

theorem totalDegree_det_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ K)) (D : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  have hprod : (∏ i, M (π i) i).totalDegree ≤ Fintype.card ι * D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (π i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg] using hprod

theorem totalDegree_resultant_le {σ : Type*} (f g : Polynomial (MvPolynomial σ K)) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D) (hg : ∀ i, (g.coeff i).totalDegree ≤ D) :
    (f.resultant g m n).totalDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (totalDegree_det_le _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> simp [hg]
  | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp [hf]

theorem totalDegree_finSuccEquiv_coeff_le {k : ℕ} (p : MvPolynomial (Fin (k + 1)) K) (i : ℕ) :
    ((MvPolynomial.finSuccEquiv K k p).coeff i).totalDegree ≤ p.totalDegree := by
  by_cases h : (MvPolynomial.finSuccEquiv K k p).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)

noncomputable def bivariate (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃+* K[X][Y] :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

theorem eval_bivariate (f : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate K f).evalEval x y = MvPolynomial.eval ![y, x] f := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he : (Polynomial.evalRingHom x).comp e.toRingEquiv.toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x) := by
    apply RingHom.ext
    intro p
    change (e p).eval x = MvPolynomial.eval (fun _ : Fin 1 => x) p
    simpa only [e, Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id K)
        (a := fun _ : Fin 1 => x) (f := p))
  change (Polynomial.map e.toRingEquiv.toRingHom (MvPolynomial.finSuccEquiv K 1 f)).evalEval x y =
    MvPolynomial.eval ![y, x] f
  rw [← Polynomial.map_evalRingHom_eval, Polynomial.map_map, he, ← MvPolynomial.eval_eq_eval_mv_eval']
  have h : Fin.cons y (fun _ : Fin 1 => x) = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

theorem natDegree_coeff_bivariate_le (f : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate K f).coeff i).natDegree ≤ f.totalDegree := by
  let p := (MvPolynomial.finSuccEquiv K 1 f).coeff i
  have hp : p.totalDegree ≤ f.totalDegree := by
    by_cases e : p = 0
    · simp [e]
    · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f i e)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 f)).coeff i).natDegree ≤ f.totalDegree
  rw [Polynomial.coeff_map]
  refine le_trans ?_ hp
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro j hj
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)) p).coeff j = 0
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra h
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_single_index (h := fun _ n => n) rfl] at hle
  exact (not_lt_of_ge hle) (by exact_mod_cast hj)

end H3ElekesSzabo

/- The leading coefficient of the restriction to parallel affine lines. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate

private def exponentDegree (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1

private theorem exponentDegree_eq_sum (m : Fin 2 →₀ ℕ) :
    exponentDegree m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl

noncomputable def affineCoordinate {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X

private theorem affineCoordinate_degree {R : Type*} [CommRing R] (a v : R) :
    (affineCoordinate a v).natDegree ≤ 1 := by
  unfold affineCoordinate
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)

private theorem affineCoordinate_coeff {R : Type*} [CommRing R] (a v : R) :
    (affineCoordinate a v).coeff 1 = v := by
  simp [affineCoordinate]

noncomputable def restrictAffineLine {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i)) f

theorem eval₂_restrictAffineLine {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) (t : S) :
    (restrictAffineLine f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, affineCoordinate]
  exact RingHom.congr_fun he f

private theorem monoLine_degree {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((affineCoordinate (a 0) (v 0)) ^ m 0 *
      (affineCoordinate (a 1) (v 1)) ^ m 1).natDegree ≤ exponentDegree m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (affineCoordinate_degree (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (affineCoordinate_degree (a 1) (v 1))

private theorem monoLine_coeff {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((affineCoordinate (a 0) (v 0)) ^ m 0 *
      (affineCoordinate (a 1) (v 1)) ^ m 1).coeff (exponentDegree m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((affineCoordinate (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (affineCoordinate_degree (a 0) (v 0))
  have h₁ : ((affineCoordinate (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (affineCoordinate_degree (a 1) (v 1))
  rw [exponentDegree, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((affineCoordinate (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [affineCoordinate_coeff] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (affineCoordinate_degree (a i) (v i)))
  rw [h 0, h 1]

theorem natDegree_restrictAffineLine_le {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (restrictAffineLine f a v).natDegree ≤ f.totalDegree := by
  unfold restrictAffineLine
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((monoLine_degree a v m).trans
    (by rw [exponentDegree_eq_sum]; exact MvPolynomial.le_totalDegree hm))

/-- The top coefficient depends on the shared direction of the lines and their common ambient curve. -/
theorem coeff_restrictAffineLine_top {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (restrictAffineLine f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => exponentDegree m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : restrictAffineLine f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold restrictAffineLine
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : exponentDegree m = f.totalDegree
  · rw [if_pos h, ← h, monoLine_coeff]
  · rw [if_neg h]
    have hle : exponentDegree m ≤ f.totalDegree := by
      rw [exponentDegree_eq_sum]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((monoLine_degree a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]

/-- The leading coefficient of (f(x-sy,y)) in the ordinate (y), as a polynomial in (s). -/
noncomputable def shearLeadingPolynomial {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ f.support.filter (fun m => exponentDegree m = f.totalDegree),
    Polynomial.monomial (m 0) (f.coeff m * (-1) ^ m 0)

theorem eval_shearLeadingPolynomial {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    (a : Fin 2 → K) (s : K) :
    (shearLeadingPolynomial f).eval s = (restrictAffineLine f a ![-s, 1]).coeff f.totalDegree := by
  rw [shearLeadingPolynomial, Polynomial.eval_finsetSum, coeff_restrictAffineLine_top]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [← neg_one_mul s, mul_pow, mul_assoc]

theorem shearLeadingPolynomial_ne_zero {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hn : f ≠ 0) :
    shearLeadingPolynomial f ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hn) (fun d => d.sum (fun _ e => e))
  have hmax' : exponentDegree m = f.totalDegree := by
    rw [exponentDegree_eq_sum, MvPolynomial.totalDegree]
    exact hmax.symm
  have hmem : m ∈ f.support.filter (fun j => exponentDegree j = f.totalDegree) :=
    Finset.mem_filter.mpr ⟨hm, hmax'⟩
  have hcoeff : (shearLeadingPolynomial f).coeff (m 0) = f.coeff m * (-1) ^ m 0 := by
    rw [shearLeadingPolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro j hj hne
      have hj0 : j 0 ≠ m 0 := by
        intro he
        have hjMax := (Finset.mem_filter.mp hj).2
        apply hne
        ext i
        fin_cases i
        · exact he
        · change j 1 = m 1
          dsimp only [exponentDegree] at hjMax hmax'
          omega
      simp [Polynomial.coeff_monomial, hj0]
    · exact fun h => False.elim (h hmem)
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (pow_ne_zero _ (by simp))) hcoeff.symm

/-- View the sheared graph equation as a univariate polynomial in the ordinate. -/
noncomputable def shearOrdinate {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) : K[X][Y] :=
  restrictAffineLine (MvPolynomial.map Polynomial.C f) ![Polynomial.X, 0] ![Polynomial.C (-s), 1]

theorem evalEval_shearOrdinate {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s x y : K) :
    (shearOrdinate f s).evalEval x y = MvPolynomial.eval ![x - s * y, y] f := by
  rw [← Polynomial.eval₂_evalRingHom, shearOrdinate, eval₂_restrictAffineLine,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.map_map]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    apply RingHom.ext
    intro c
    simp
  rw [hC, MvPolynomial.map_id]
  have hargs : (fun i : Fin 2 => (Polynomial.evalRingHom x) (![Polynomial.X, 0] i) +
      (Polynomial.evalRingHom x) (![Polynomial.C (-s), 1] i) * y) = ![x - s * y, y] := by
    funext i
    fin_cases i
    · simp [sub_eq_add_neg]
    · simp
  rw [hargs]

private theorem totalDegree_map_C {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    (MvPolynomial.map Polynomial.C f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ Polynomial.C_injective]

theorem coeff_shearOrdinate {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) (s : K) :
    (shearOrdinate f s).coeff f.totalDegree = Polynomial.C ((shearLeadingPolynomial f).eval s) := by
  unfold shearOrdinate
  nth_rw 1 [← totalDegree_map_C f]
  rw [coeff_restrictAffineLine_top, totalDegree_map_C,
    MvPolynomial.support_map_of_injective _ Polynomial.C_injective, shearLeadingPolynomial,
    Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [MvPolynomial.coeff_map, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.eval_monomial, ← map_pow, ← map_mul]
  rw [← neg_one_mul s, mul_pow, mul_assoc]

private theorem coeff_degree_mul {K : Type*} [Field K] {p q : K[X][Y]} {a b : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ i, (q.coeff i).natDegree ≤ b)
    (j : ℕ) : ((p * q).coeff j).natDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    Polynomial.natDegree_mul_le_of_le (hp i.1) (hq i.2)

private theorem coeff_degree_pow {K : Type*} [Field K] {p : K[X][Y]} {a : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (k : ℕ) (j : ℕ) :
    ((p ^ k).coeff j).natDegree ≤ k * a := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Nat.zero_mul, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeff_degree_mul ih hp j

theorem natDegree_coeff_shearOrdinate_le {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) (j : ℕ) :
    ((shearOrdinate f s).coeff j).natDegree ≤ f.totalDegree := by
  let v₀ : K[X][Y] := affineCoordinate (Polynomial.X : K[X]) (Polynomial.C (-s))
  let v₁ : K[X][Y] := affineCoordinate 0 1
  have h₀ (i : ℕ) : (v₀.coeff i).natDegree ≤ 1 := by
    simp only [v₀, affineCoordinate, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    split_ifs <;> simp_all
  have h₁ (i : ℕ) : (v₁.coeff i).natDegree ≤ 0 := by
    simp only [v₁, affineCoordinate, map_zero, map_one, zero_add, one_mul, Polynomial.coeff_X]
    split_ifs <;> simp
  let F := MvPolynomial.map Polynomial.C f
  change ((restrictAffineLine F ![Polynomial.X, 0] ![Polynomial.C (-s), 1]).coeff j).natDegree ≤ _
  unfold restrictAffineLine
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  change ((F.coeff m) * (v₀ ^ m 0 * v₁ ^ m 1).coeff j).natDegree ≤ _
  rw [show F.coeff m = Polynomial.C (f.coeff m) from MvPolynomial.coeff_map ..]
  have hm' : m 0 + m 1 ≤ f.totalDegree := by
    have ht := MvPolynomial.le_totalDegree hm
    rw [show F.totalDegree = f.totalDegree from totalDegree_map_C f, ← exponentDegree_eq_sum] at ht
    exact ht
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod := coeff_degree_mul (coeff_degree_pow h₀ (m 0)) (coeff_degree_pow h₁ (m 1)) j
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hprod
  omega

/-- Scaling the sheared equation produces a monic polynomial of the original total degree. -/
theorem exists_monic_shear_ordinate {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    (s : K) (hs : (shearLeadingPolynomial f).eval s ≠ 0) :
    ∃ P : K[X][Y], P.Monic ∧ P.natDegree = f.totalDegree ∧
      (∀ j, (P.coeff j).natDegree ≤ f.totalDegree) ∧
      ∀ x y, P.evalEval x y = 0 ↔ MvPolynomial.eval ![x - s * y, y] f = 0 := by
  let a := (shearLeadingPolynomial f).eval s
  let P := Polynomial.C (Polynomial.C a⁻¹) * shearOrdinate f s
  have hle : P.natDegree ≤ f.totalDegree := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    unfold shearOrdinate
    rw [← totalDegree_map_C f]
    exact natDegree_restrictAffineLine_le _ _ _
  have hcoeff : P.coeff f.totalDegree = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_C_mul, coeff_shearOrdinate]
    change Polynomial.C a⁻¹ * Polynomial.C a = 1
    rw [← map_mul, inv_mul_cancel₀ hs, map_one]
  refine ⟨P, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero), ?_, ?_⟩
  · intro j
    dsimp only [P]
    rw [Polynomial.coeff_C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_coeff_shearOrdinate_le f s j)
  · intro x y
    change (Polynomial.evalEvalRingHom x y) P = 0 ↔ _
    simp [P, evalEval_shearOrdinate, a, hs, mul_eq_zero]

end H3ElekesSzabo

/- The affine determinant and a separating projection for finite samples. -/

namespace H3ElekesSzabo

open AffineSubspace
open scoped Affine

variable {K : Type*} [Field K]

def area (p q r : Fin 2 → K) : K :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem mem_line_iff_area_zero {p q r : Fin 2 → K} (hne : p ≠ q) :
    r ∈ line[K, p, q] ↔ area p q r = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp [area, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · intro hz
    have hz' := sub_eq_zero.mp hz
    have hcoord (s : K) (h0 : s * (q 0 - p 0) = r 0 - p 0)
        (h1 : s * (q 1 - p 1) = r 1 - p 1) :
        AffineMap.lineMap p q s = r := by
      funext i
      have hi : s * (q i - p i) = r i - p i := by
        fin_cases i
        · exact h0
        · exact h1
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, sub_add_cancel]
    by_cases h : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hne
        funext i
        fin_cases i
        · exact (sub_eq_zero.mp h).symm
        · exact (sub_eq_zero.mp h1).symm
      have hr0 : r 0 - p 0 = 0 := by
        have := hz'.symm
        rw [h, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left h1
      exact ⟨(r 1 - p 1) / (q 1 - p 1), hcoord _ (by rw [h, hr0, mul_zero])
        ((div_mul_cancel₀ _ h1))⟩
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), hcoord _ (div_mul_cancel₀ _ h) ?_⟩
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff h).2
      linear_combination -hz'

/-- View the finite-section bound of H2 as finiteness of a determinant zero set. -/
theorem finite_section_of_card_bound {p q : Fin 2 → K} (hne : p ≠ q) {D : ℕ}
    (f : MvPolynomial (Fin 2) K)
    (h : ∀ B : Finset (Fin 2 → K),
      (∀ r ∈ B, r ∈ line[K, p, q] ∧ MvPolynomial.eval r f = 0) → B.card ≤ D) :
    {r : Fin 2 → K | MvPolynomial.eval r f = 0 ∧ area p q r = 0}.Finite := by
  classical
  let S : Set (Fin 2 → K) := {r | MvPolynomial.eval r f = 0 ∧ area p q r = 0}
  change S.Finite
  by_contra hn
  have : Infinite S := Set.infinite_coe_iff.mpr hn
  obtain ⟨B, hB⟩ := Finset.exists_card_eq (α := S) (D + 1)
  have hbound := h (B.image Subtype.val) (by
    intro r hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(mem_line_iff_area_zero hne).mpr s.property.2, s.property.1⟩)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hB] at hbound
  omega

/-- A single shear separates all sample points and avoids any extra finite set of slopes. -/
theorem exists_separating_shear_avoiding [Infinite K] (S : Finset (Fin 2 → K)) (B : Finset K) :
    ∃ s : K, s ∉ B ∧ Set.InjOn (fun p : Fin 2 → K => p 0 + s * p 1) (S : Set (Fin 2 → K)) := by
  classical
  let bad := (S ×ˢ S).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad ∪ B)
  refine ⟨s, fun hsB => hs (Finset.mem_union_right _ hsB), ?_⟩
  intro p hp q hq e
  change p 0 + s * p 1 = q 0 + s * q 1 at e
  by_contra hn
  have hy : p 1 - q 1 ≠ 0 := by
    intro hy
    have h₁ := sub_eq_zero.mp hy
    rw [h₁, add_left_inj] at e
    apply hn
    funext i
    fin_cases i
    · exact e
    · exact h₁
  apply hs
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  apply (div_eq_iff hy).2
  linear_combination -e

end H3ElekesSzabo

/- Exact projection of the collinearity polynomial through three monic ordinate fibers. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate

variable {K : Type*} [Field K]

private noncomputable def putInCoordinate {k : ℕ} (i : Fin k) :
    K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (X i)

private theorem eval_comp_putInCoordinate {k : ℕ} (i : Fin k) (a : Fin k → K) :
    (MvPolynomial.eval a).comp (putInCoordinate i) = Polynomial.evalRingHom (a i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [putInCoordinate]
  · simp [putInCoordinate]

noncomputable def eliminateMonic {k : ℕ}
    (F : K[X][Y]) (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) : MvPolynomial (Fin k) K :=
  (F.map (putInCoordinate i)).resultant (MvPolynomial.finSuccEquiv K k g) F.natDegree g.totalDegree

theorem eval_eliminateMonic_eq_zero_iff [IsAlgClosed K] {k : ℕ} {F : K[X][Y]}
    (hF : F.Monic) (hF₀ : F.natDegree ≠ 0)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) (a : Fin k → K) :
    MvPolynomial.eval a (eliminateMonic F g i) = 0 ↔
      ∃ t : K, F.evalEval (a i) t = 0 ∧ MvPolynomial.eval (Fin.cons t a) g = 0 := by
  have hm : ((F.map (putInCoordinate i)).map (MvPolynomial.eval a)).natDegree = F.natDegree := by
    rw [Polynomial.map_map]
    exact hF.natDegree_map _
  have hn : (MvPolynomial.finSuccEquiv K k g).natDegree ≤ g.totalDegree := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have h := map_resultant_eq_zero_iff (MvPolynomial.eval a) hm hF₀ hn
  simpa only [eliminateMonic, Polynomial.map_map, eval_comp_putInCoordinate,
    Polynomial.map_evalRingHom_eval, ← MvPolynomial.eval_eq_eval_mv_eval'] using h

def projectionDegreeStep (d m : ℕ) : ℕ := (d + m) * max d m

end H3ElekesSzabo

/- Interpolation and the integer shifts in the cubic rigidity argument. -/

namespace H3ElekesSzabo

open Finset MvPolynomial

structure AdditiveNinePointGrid where
  label : Fin 3 → Fin 3 → Fin 3 × ℤ
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 => label ij.1 ij.2)
  rowColors : ∀ i, Function.Injective (fun j => (label i j).1)
  columnColors : ∀ j, Function.Injective (fun i => (label i j).1)
  rowSum : ∀ i, (∑ j, (label i j).2) = 0
  columnSum : ∀ j, (∑ i, (label i j).2) = 0

end H3ElekesSzabo

/- Algebra of degree-three restrictions used in the nine-point theorem. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped Polynomial

variable {K : Type*} [Field K]

def graphHeight (l : K × K) (x : K) : K := l.1 * x + l.2

structure AffineNinePointGrid (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, graphHeight (row i) (abscissa i j) = graphHeight (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, graphHeight (row ij.1) (abscissa ij.1 ij.2)))

def AffineNinePointGrid.point (G : AffineNinePointGrid K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, graphHeight (G.row i) (G.abscissa i j)]

namespace AffineNinePointGrid

variable (G : AffineNinePointGrid K)

end AffineNinePointGrid

end H3ElekesSzabo

/- Restricting collinearity to addition forces a cubic in finitely many steps. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K]

end H3ElekesSzabo

/- Triangle removal for a family of triangles with bounded edge multiplicity. -/

namespace Erdos101.Hypergraph

open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

end Erdos101.Hypergraph

/- The pair graph of a finite collection of ordered triples. -/

namespace Erdos101.Hypergraph

open Finset SimpleGraph
open scoped Classical

variable {A B C P : Type*}

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq P]

variable [Fintype A] [Fintype B] [Fintype C]

def BoundedPairFibres (T : Finset (A × B × C)) (D : ℕ) : Prop :=
  (∀ a b, (T.filter fun t => t.1 = a ∧ t.2.1 = b).card ≤ D) ∧
  (∀ a c, (T.filter fun t => t.1 = a ∧ t.2.2 = c).card ≤ D) ∧
  (∀ b c, (T.filter fun t => t.2.1 = b ∧ t.2.2 = c).card ≤ D)

end Erdos101.Hypergraph

/- A pair of distinct plane points fixes the line used in every proper completion. -/

namespace Erdos101.Hypergraph

open Finset
open scoped Classical

end Erdos101.Hypergraph

/- Finite energy and the qualitative counting step for Cartesian grid incidences. -/

namespace Erdos101Incidence

open scoped BigOperators Classical
open Finset

variable {α β κ : Type*}

end Erdos101Incidence

/- Restrict an irreducible complex polynomial to an affine line and count roots. -/

namespace H3LineSection

open EuclideanGeometry Finset MvPolynomial
open scoped Classical

-- Complex-coordinate adaptation of the line-restriction argument in
-- R_Erdos101_erdos_101_R3_H2_R1_H2_R2.
private lemma exponent_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma degree_aeval_le {f : Fin 2 → MvPolynomial (Fin 2) ℂ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (coeff d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) (coeff d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  simpa only [exponent_sum] using le_totalDegree hd

private lemma graph_restriction {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℂ} {T : Finset (Fin 2 → ℂ)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) ℂ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (degree_aeval_le hf_deg G)
    have h1 := degree_aeval_le hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [exponent_sum] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℂ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → ℂ)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → ℂ)) 1 = (q : (Fin 2 → ℂ)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → ℂ)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → ℂ)) 0, α * (p : (Fin 2 → ℂ)) 0 + β] = (fun i => (p : (Fin 2 → ℂ)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → ℂ)) 0 + β = (p : (Fin 2 → ℂ)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]) (monomial d (coeff d H))).coeff (d 0) =
          coeff d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega

theorem prove_H2 :
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv ℂ σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv ℂ σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply graph_restriction hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2

end H3LineSection

/- Interfaces for the real-grid Elekes–Szabó proof of the shared A4 hypothesis. -/

namespace H3Campaign

noncomputable section

open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators

abbrev PlanePoly := MvPolynomial (Fin 2) ℂ
abbrev Tripoly := MvPolynomial (Fin 3) ℂ
abbrev FourPoly := MvPolynomial (Fin 4) ℂ
abbrev Triple := ℝ × ℝ × ℝ
abbrev Pair := ℝ × ℝ

def projectionDegree (d : ℕ) : ℕ :=
  projectionDegreeStep d (projectionDegreeStep d (projectionDegreeStep d 2))

def eval3 (F : Tripoly) (x y z : ℂ) : ℂ :=
  eval ![x, y, z] F

def eval2 (F : PlanePoly) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] F

def eval4 (F : FourPoly) (p q : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2, q.1, q.2] F

def complexPair (p : Pair) : ℂ × ℂ :=
  (p.1, p.2)

def vanishesOnTriple (F : Tripoly) (t : Triple) : Prop :=
  eval3 F t.1 t.2.1 t.2.2 = 0

structure ProjectedInput (d n : ℕ) where
  curves : Fin 3 → PlanePoly
  irreducible : ∀ i, Irreducible (curves i)
  minDegree : ∀ i, 2 ≤ (curves i).totalDegree
  maxDegree : ∀ i, (curves i).totalDegree ≤ d
  eligible : ¬ Associated (curves 0) (curves 1) ∨ 4 ≤ (curves 0).totalDegree
  A : Finset ℝ
  B : Finset ℝ
  C : Finset ℝ
  cardA : A.card ≤ n
  cardB : B.card ≤ n
  cardC : C.card ≤ n
  triples : Finset Triple
  inProduct : triples ⊆ A ×ˢ (B ×ˢ C)
  pairFibres : BoundedPairFibres triples d
  projection : Tripoly
  projection_ne : projection ≠ 0
  degree_projection : projection.totalDegree ≤ projectionDegree d
  onProjection : ∀ t ∈ triples, vanishesOnTriple projection t
  exactProjection : ∀ x y z : ℂ, eval3 projection x y z = 0 ↔
    ∃ a b c : ℂ, eval ![x, a] (curves 0) = 0 ∧ eval ![y, b] (curves 1) = 0 ∧
      eval ![z, c] (curves 2) = 0 ∧ (y - x) * (c - a) - (b - a) * (z - x) = 0

def RegularRoot (F : Tripoly) (x y z : ℂ) : Prop :=
  eval3 F x y z = 0 ∧ ∀ i : Fin 3, eval3 (pderiv i F) x y z ≠ 0

/-- Corner order is `(x,y), (x,y'), (x',y), (x',y')`. -/
def SingularRectangle (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  let u i x y j := eval3 (pderiv i F) x y (w j)
  u 1 a.1 b.1 0 * u 0 a.1 b.2 1 * u 0 a.2 b.1 2 * u 1 a.2 b.2 3 =
    u 0 a.1 b.1 0 * u 1 a.1 b.2 1 * u 1 a.2 b.1 2 * u 0 a.2 b.2 3

def FourRoots (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  RegularRoot F a.1 b.1 (w 0) ∧ RegularRoot F a.1 b.2 (w 1) ∧
    RegularRoot F a.2 b.1 (w 2) ∧ RegularRoot F a.2 b.2 (w 3)

def RectangleForward (F : Tripoly) (J : FourPoly) : Prop :=
  ∀ a b w, FourRoots F a b w → SingularRectangle F a b w → eval4 J a b = 0

def Slice (J : FourPoly) (a : ℂ × ℂ) (E : PlanePoly) : Prop :=
  ∀ b, eval2 E b = eval4 J a b

/-- The guard in the input plane certifies full z-degree and regularity of every root. -/
structure RectangleData (F : Tripoly) (J : FourPoly) (K : ℕ) where
  guard : PlanePoly
  guard_ne : guard ≠ 0
  forward : RectangleForward F J
  regular : ∀ x y z, eval2 guard (x, y) ≠ 0 → eval3 F x y z = 0 → RegularRoot F x y z
  reverse : ∀ a b : ℂ × ℂ,
    eval2 guard (a.1, b.1) ≠ 0 → eval2 guard (a.1, b.2) ≠ 0 →
    eval2 guard (a.2, b.1) ≠ 0 → eval2 guard (a.2, b.2) ≠ 0 →
    eval4 J a b = 0 → ∃ w, FourRoots F a b w ∧ SingularRectangle F a b w
  slice : J ≠ 0 → ∃ a E, E ≠ 0 ∧ E.totalDegree ≤ K ∧ Slice J a E

structure AdditiveChart (F : Tripoly) where
  radius : ℝ
  positive : 0 < radius
  coord : Fin 3 → ℂ → ℂ
  continuous : ∀ i, ContinuousOn (coord i) (Metric.ball 0 radius)
  injective : ∀ i, Set.InjOn (coord i) (Metric.ball 0 radius)
  equation : ∀ u ∈ Metric.ball (0 : ℂ) radius, ∀ v ∈ Metric.ball (0 : ℂ) radius,
    ∀ w ∈ Metric.ball (0 : ℂ) radius,
    eval3 F (coord 0 u) (coord 1 v) (coord 2 w) = 0 ↔ u + v + w = 0

structure CollisionData (F : Tripoly) (K : ℕ) where
  equation : FourPoly
  degree : equation.totalDegree ≤ K
  guard : PlanePoly
  guard_ne : guard ≠ 0
  badY : Finset ℂ
  badZ : Finset ℂ
  regular : ∀ x y z, eval2 guard (y, z) ≠ 0 → eval3 F x y z = 0 → RegularRoot F x y z
  exact : ∀ b c : ℂ × ℂ, eval2 guard (b.1, c.1) ≠ 0 → eval2 guard (b.2, c.2) ≠ 0 →
    (eval4 equation b c = 0 ↔
      ∃ x, RegularRoot F x b.1 c.1 ∧ RegularRoot F x b.2 c.2)
  goodY : ∀ y ∉ badY, (∃ z, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ z, eval3 F x y z ≠ 0
  goodZ : ∀ z ∉ badZ, (∃ y, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ y, eval3 F x y z ≠ 0
  primal : ℂ × ℂ → PlanePoly
  primal_eval : ∀ b c, eval2 (primal b) c = eval4 equation b c
  primal_degree : ∀ b, (primal b).totalDegree ≤ K
  primal_ne : ∀ b : ℂ × ℂ, b.1 ∉ badY → b.2 ∉ badY → primal b ≠ 0
  dual : ℂ × ℂ → PlanePoly
  dual_eval : ∀ b c, eval2 (dual c) b = eval4 equation b c
  dual_degree : ∀ c, (dual c).totalDegree ≤ K
  dual_ne : ∀ c : ℂ × ℂ, c.1 ∉ badZ → c.2 ∉ badZ → dual c ≠ 0

end

end H3Campaign

/- Real samples of complex algebraic curves and their Cartesian coordinates. -/

namespace Erdos101Incidence

open Finset MvPolynomial
open scoped Classical

section Coordinates

variable {K : Type*} [Field K]

theorem exists_injOn_shear [Infinite K] (S : Finset (Fin 2 → K)) :
    ∃ a : K, Set.InjOn (fun p : Fin 2 → K => p 0 + a * p 1) ↑S := by
  classical
  let bad := ((S ×ˢ S).filter (fun t => t.1 1 ≠ t.2 1)).image
    (fun t => (t.2 0 - t.1 0) / (t.1 1 - t.2 1))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a, fun p hp q hq he => ?_⟩
  change p 0 + a * p 1 = q 0 + a * q 1 at he
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at he; exact add_right_cancel he
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ha
    refine Finset.mem_image.mpr ⟨(p, q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩
    · exact (div_eq_iff (sub_ne_zero.mpr h1)).mpr (by linear_combination -he)

end Coordinates

end Erdos101Incidence

/- A resultant bound for common roots of bivariate polynomials in separating coordinates. -/

namespace Erdos101Incidence

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- Bound the degree of a bivariate resultant by the degrees of its Sylvester columns. -/
theorem natDegree_resultant_le (f g : Polynomial (Polynomial K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) :
    (f.resultant g m n).natDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]

/-- The Sylvester column bound also holds for the total degree of multivariate
coefficient polynomials. -/
theorem totalDegree_resultant_le {σ : Type*}
    (f g : Polynomial (MvPolynomial σ K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ a) (hg : ∀ i, (g.coeff i).totalDegree ≤ b) :
    (f.resultant g m n).totalDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  refine Finset.sup_le_iff.mpr (fun τ _ => (MvPolynomial.totalDegree_smul_le _ _).trans ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]

/-- A common zero after any coefficient specialization kills the padded resultant,
including when a degree drops under specialization. -/
theorem map_resultant_eq_zero_of_common_root {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f g : Polynomial A) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {y : B} (hF : f.eval₂ φ y = 0) (hG : g.eval₂ φ y = 0) :
    φ (f.resultant g m n) = 0 := by
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hdeg
  have he := congrArg (Polynomial.eval₂RingHom φ y) h
  simpa only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    hF, hG, zero_mul, add_zero, eq_comm] using he

/-- A common affine zero projects to a zero of the resultant. -/
theorem eval_resultant_eq_zero_of_common_zero (f g : Polynomial (Polynomial K))
    {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {x y : K} (hF : f.evalEval x y = 0) (hG : g.evalEval x y = 0) :
    (f.resultant g m n).eval x = 0 := by
  exact map_resultant_eq_zero_of_common_root (Polynomial.evalRingHom x) f g hf hg hdeg
    (Polynomial.eval₂_evalRingHom x ▸ hF) (Polynomial.eval₂_evalRingHom x ▸ hG)

theorem primitive_of_irreducible_of_natDegree_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {f : Polynomial A} (hf : Irreducible f) (hd : f.natDegree ≠ 0) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, heq⟩ := hr
  obtain h | h := hf.isUnit_or_isUnit heq
  · exact Polynomial.isUnit_C.mp h
  · exfalso
    apply hd
    rw [heq]
    have hle := Polynomial.natDegree_mul_le (p := Polynomial.C r) (q := q)
    simpa [Polynomial.natDegree_eq_zero_of_isUnit h] using hle

/-- An irreducible primitive polynomial has nonzero resultant against a polynomial it
does not divide. Pass to the fraction field of the coefficient ring. -/
theorem resultant_ne_zero_of_irreducible {A : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    (f g : Polynomial A)
    (hf : Irreducible f) (hp : f.IsPrimitive) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hfi : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := L) hp).mp hf
  have hc : IsCoprime (f.map ι) (g.map ι) := by
    refine isCoprime_of_irreducible_dvd (fun h => hfi.ne_zero h.1) ?_
    intro p hp' hpf hpg
    have hd : f.map ι ∣ g.map ι := (hp'.associated_of_dvd hfi hpf).dvd'.trans hpg
    exact hfg (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := L) hp hd)
  intro hz
  have hr := Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hc
  rw [Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.natDegree_map_eq_of_injective hi, Polynomial.resultant_map_map, hz, map_zero] at hr
  exact hr rfl

/-- Count common zeros by the univariate resultant, when the first coordinate separates them. -/
theorem card_common_zeros_le_of_injOn_fst (f g : Polynomial (Polynomial K))
    (hf : Irreducible f) (hp : f.IsPrimitive)
    (hfg : ¬ f ∣ g) (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (a b : ℕ) (ha : ∀ i, (f.coeff i).natDegree ≤ a) (hb : ∀ i, (g.coeff i).natDegree ≤ b)
    (S : Finset (K × K)) (hs : Set.InjOn Prod.fst (S : Set (K × K)))
    (hz : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    S.card ≤ f.natDegree * b + g.natDegree * a := by
  classical
  have hres := resultant_ne_zero_of_irreducible f g hf hp hfg
  have hsub : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hF, hG⟩ := hz p hpS
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hres).mpr
      (eval_resultant_eq_zero_of_common_zero f g le_rfl le_rfl hdeg hF hG))
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hs).symm
    _ ≤ (f.resultant g).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (f.resultant g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f.resultant g).natDegree := Polynomial.card_roots' _
    _ ≤ _ := natDegree_resultant_le f g _ _ a b ha hb

end Erdos101Incidence

/- Weak affine Bézout for a finite set of common zeros over an infinite field. -/

namespace Erdos101Incidence

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [Field K]

private abbrev Biv (K : Type*) [CommRing K] := Polynomial (Polynomial K)

/-- Present a polynomial in two variables as a polynomial in the second variable
with coefficients in the polynomial ring of the first variable. -/
noncomputable abbrev bivariateEquiv :
    MvPolynomial (Fin 2) K ≃ₐ[K] Biv K :=
  (Polynomial.Bivariate.equivMvPolynomial K).symm

noncomputable abbrev bivariate (F : MvPolynomial (Fin 2) K) : Biv K :=
  bivariateEquiv F

private lemma bivariate_monomial (m : Fin 2 →₀ ℕ) (r : K) :
    bivariate (monomial m r) =
      Polynomial.monomial (m 1) (Polynomial.monomial (m 0) r) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero (X i)),
    Fin.prod_univ_two]
  simp [bivariate, bivariateEquiv, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]

theorem eval_bivariate (F : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate F).evalEval x y = eval ![x, y] F := by
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Biv K := bivariateEquiv
  have h : (Polynomial.aevalAeval x y).comp e.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [e, bivariateEquiv]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    MvPolynomial.aeval_eq_eval, e, bivariate] using DFunLike.congr_fun h F

theorem coordinate_powers_le {F : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hm

theorem natDegree_bivariate_le (F : MvPolynomial (Fin 2) K) :
    (bivariate F).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum bivariateEquiv _ _)
  rw [heq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [bivariate_monomial]
  exact Polynomial.natDegree_monomial_le _ |>.trans (by have := coordinate_powers_le hm; omega)

theorem natDegree_coeff_bivariate_le (F : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate F).coeff i).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum bivariateEquiv _ _)
  rw [heq, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [bivariate_monomial, Polynomial.coeff_monomial]
  split
  · exact Polynomial.natDegree_monomial_le _ |>.trans (by have := coordinate_powers_le hm; omega)
  · simp

private lemma totalDegree_aeval_le (F : MvPolynomial (Fin 2) K)
    (v : Fin 2 → MvPolynomial (Fin 2) K) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v F).totalDegree ≤ F.totalDegree := by
  nth_rewrite 1 [F.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le_iff.mpr
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (v i)), Fin.prod_univ_two]
  refine (totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  calc
    _ ≤ m 0 * (v 0).totalDegree + m 1 * (v 1).totalDegree :=
      Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)
    _ ≤ m 0 * 1 + m 1 * 1 := by gcongr <;> exact hv _
    _ ≤ _ := by simpa using coordinate_powers_le hm

private noncomputable def shearPolynomial (a : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (aeval ![X 0 - C a * X 1, X 1]) (aeval ![X 0 + C a * X 1, X 1])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

private lemma eval_shearPolynomial (a : K) (F : MvPolynomial (Fin 2) K) (p : Fin 2 → K) :
    eval ![p 0 + a * p 1, p 1] (shearPolynomial a F) = eval p F := by
  change aeval ![p 0 + a * p 1, p 1] (aeval ![X 0 - C a * X 1, X 1] F) = aeval p F
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => aeval ![p 0 + a * p 1, p 1] (![X 0 - C a * X 1, X 1] i)) = p := by
    funext i
    fin_cases i <;> simp
  rw [he]

private lemma totalDegree_shearPolynomial_le (a : K) (F : MvPolynomial (Fin 2) K) :
    (shearPolynomial a F).totalDegree ≤ F.totalDegree := by
  apply totalDegree_aeval_le
  intro i
  fin_cases i
  · have h := totalDegree_mul (C a : MvPolynomial (Fin 2) K) (X 1)
    exact (totalDegree_sub _ _).trans (max_le (by simp) (by simpa using h))
  · simp

/-- If an irreducible polynomial does not divide the second polynomial, their affine
intersection has at most twice the product of the degrees. -/
theorem card_plane_common_zeros_le [Infinite K] {F G : MvPolynomial (Fin 2) K}
    (hf : Irreducible F) (hfg : ¬ F ∣ G) (hg : 0 < G.totalDegree)
    (S : Finset (Fin 2 → K)) (hz : ∀ p ∈ S, eval p F = 0 ∧ eval p G = 0) :
    S.card ≤ 2 * F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨a, ha⟩ := exists_injOn_shear S
  let coords (p : Fin 2 → K) : K × K := (p 0 + a * p 1, p 1)
  let T := S.image coords
  let F' := shearPolynomial a F
  let G' := shearPolynomial a G
  let f := bivariate F'
  let g := bivariate G'
  have hi : Set.InjOn coords (S : Set (Fin 2 → K)) :=
    fun p hp q hq h => ha hp hq (congrArg Prod.fst h)
  have ht : Set.InjOn Prod.fst (T : Set (K × K)) := by
    intro p hp q hq hpq
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg coords (ha hp₀ hq₀ hpq)
  have hz' : ∀ p ∈ T, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [f, g, F', G', coords, eval_bivariate, eval_shearPolynomial]
    exact hz p hp
  rw [← Finset.card_image_of_injOn hi]
  change T.card ≤ _
  have hfi : Irreducible f :=
    (MulEquiv.irreducible_iff bivariateEquiv).mpr
      ((MulEquiv.irreducible_iff (shearPolynomial a)).mpr hf)
  have hfd := totalDegree_shearPolynomial_le a F
  have hgd := totalDegree_shearPolynomial_le a G
  by_cases hfdeg : f.natDegree = 0
  · have heq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
    have hf0 : f.coeff 0 ≠ 0 := by
      intro h
      exact hfi.ne_zero (by simpa [h] using heq)
    have hsub : T.image Prod.fst ⊆ (f.coeff 0).roots.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have he := (hz' p hp).1
      nth_rewrite 1 [heq] at he
      rw [Polynomial.evalEval_C] at he
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr he)
    calc
      T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn ht).symm
      _ ≤ (f.coeff 0).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ ((f.coeff 0).roots).card := Multiset.toFinset_card_le _
      _ ≤ (f.coeff 0).natDegree := Polynomial.card_roots' _
      _ ≤ F.totalDegree := (natDegree_coeff_bivariate_le F' 0).trans hfd
      _ ≤ F.totalDegree * G.totalDegree := by
        simpa using Nat.mul_le_mul_left F.totalDegree hg
      _ ≤ _ := by rw [Nat.mul_assoc]; omega
  · have hndvd : ¬ f ∣ g := by
      simpa only [f, g, F', G', bivariate, map_dvd_iff] using hfg
    have hbound := card_common_zeros_le_of_injOn_fst f g hfi
      (primitive_of_irreducible_of_natDegree_ne_zero hfi hfdeg) hndvd (Or.inl hfdeg)
      F.totalDegree G.totalDegree
      (fun i => (natDegree_coeff_bivariate_le F' i).trans hfd)
      (fun i => (natDegree_coeff_bivariate_le G' i).trans hgd) T ht hz'
    calc
      T.card ≤ f.natDegree * G.totalDegree + g.natDegree * F.totalDegree := hbound
      _ ≤ F.totalDegree * G.totalDegree + G.totalDegree * F.totalDegree :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ ((natDegree_bivariate_le F').trans hfd))
          (Nat.mul_le_mul_right _ ((natDegree_bivariate_le G').trans hgd))
      _ = _ := by ring

end Erdos101Incidence

/- Eliminate a shared variable in two polynomials with independent parameters. -/

namespace Erdos101Incidence

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

theorem coeff_coeff_swap (P : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [Polynomial.coeff_monomial, hi, hj]

end Erdos101Incidence

/- A real algebraic curve hits a bounded rectangle at its boundary or at a critical point. -/

namespace Erdos101Incidence

open Filter Set
open scoped Topology Classical

private lemma exists_left_within {a x : ℝ} (ha : a < x) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ Ioo a x, P t := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hP
  let η := min δ (x - a) / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hl := min_le_right δ (x - a)
  have hr := min_le_left δ (x - a)
  refine ⟨x - η, ⟨?_, by linarith⟩, h ?_⟩
  · change a < x - min δ (x - a) / 2
    linarith
  · rw [Real.dist_eq, abs_lt]
    dsimp [η] at hη ⊢
    constructor <;> linarith

private lemma exists_left_root_of_bracket {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a x y₀ y₁ : ℝ} (ha : a < x) (hy : y₀ ≤ y₁)
    (h₀ : f (x, y₀) < 0) (h₁ : 0 < f (x, y₁)) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Icc y₀ y₁, f (u, v) = 0 := by
  have hc (y : ℝ) : Continuous (fun t : ℝ => f (t, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h₀' := (hc y₀).continuousAt.eventually (eventually_lt_nhds h₀)
  have h₁' := (hc y₁).continuousAt.eventually (eventually_gt_nhds h₁)
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_left_within ha (h₀'.and h₁')
  have hh : Continuous (fun t : ℝ => f (u, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hy hh.continuousOn
    (show (0 : ℝ) ∈ Icc (f (u, y₀)) (f (u, y₁)) from ⟨hu₀.le, hu₁.le⟩)
  exact ⟨u, hu, v, hv, hv0⟩

private lemma exists_left_root_of_factor {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {a x c y d : ℝ}
    (ha : a < x) (hyc : c < y) (hyd : y < d)
    (hfac : ∀ t, f (x, t) = (t - y) * g t) (hgn : g y ≠ 0) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Ioo c d, f (u, v) = 0 := by
  have hpos : 0 < g y * g y := mul_self_pos.mpr hgn
  have hcont : Continuous (fun t : ℝ => g y * g t) := continuous_const.mul hg
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (eventually_gt_nhds hpos))
  let η := min δ (min (y - c) (d - y)) / 2
  have he : 0 < η := by
    dsimp [η]
    positivity
  have hc := (min_le_right δ (min (y - c) (d - y))).trans (min_le_left _ _)
  have hd := (min_le_right δ (min (y - c) (d - y))).trans (min_le_right _ _)
  have hδ' := min_le_left δ (min (y - c) (d - y))
  have hminus : g y * g (y - η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have hplus : g y * g (y + η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have h₀ : g y * f (x, y - η) < 0 := by
    rw [hfac, mul_left_comm]
    exact mul_neg_of_neg_of_pos (by linarith) hminus
  have h₁ : 0 < g y * f (x, y + η) := by
    rw [hfac, mul_left_comm]
    exact mul_pos (by linarith) hplus
  obtain ⟨u, hu, v, hv, hz⟩ := exists_left_root_of_bracket (continuous_const.mul hf)
    ha (show y - η ≤ y + η by linarith) h₀ h₁
  refine ⟨u, hu, v, ⟨?_, ?_⟩, (mul_eq_zero.mp hz).resolve_left hgn⟩
  · dsimp [η] at he hv
    linarith [hv.1]
  · dsimp [η] at he hv
    linarith [hv.2]

private abbrev RealBiv := Polynomial (Polynomial ℝ)

private lemma continuous_evalEval (F : RealBiv) :
    Continuous (fun p : ℝ × ℝ => F.evalEval p.1 p.2) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous (fun r : ℝ × ℝ => p.evalEval r.1 r.2 + q.evalEval r.1 r.2) :=
      hp.add hq
    simpa only [Polynomial.evalEval_add] using h
  | monomial n p =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul,
      Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    exact (p.continuous.comp continuous_fst).mul (continuous_snd.pow _)

/-- A hit in a compact rectangle yields a boundary zero or a zero at which
the derivative in the second coordinate vanishes. -/
theorem rectangle_has_boundary_or_critical_zero (F : RealBiv) {a b c d : ℝ}
    (h : ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0 ∧
      (p ∉ Ioo a b ×ˢ Ioo c d ∨ F.derivative.evalEval p.1 p.2 = 0) := by
  let Z := (Icc a b ×ˢ Icc c d) ∩ {p : ℝ × ℝ | F.evalEval p.1 p.2 = 0}
  have hcompact : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (continuous_evalEval F) continuous_const)
  have hnonempty : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := h
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_fst.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  by_cases hinside : p ∈ Ioo a b ×ˢ Ioo c d
  · right
    by_contra! hderiv
    let q := F.map (Polynomial.evalRingHom p.1)
    have hq : q.eval p.2 = 0 := by
      simpa only [q, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, Set.mem_ofPred_eq] using hp.2
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq
    have hrne : r.eval p.2 ≠ 0 := by
      have he : q.derivative.eval p.2 = r.eval p.2 := by
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
        simp
      rw [← he]
      simpa only [q, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_evalRingHom] using hderiv
    have hfactor (t : ℝ) : F.evalEval p.1 t = (t - p.2) * r.eval t := by
      calc
        _ = q.eval t := by rw [Polynomial.eval_map, Polynomial.eval₂_evalRingHom]
        _ = _ := by rw [hr]; simp
    obtain ⟨u, hu, v, hv, hz⟩ := exists_left_root_of_factor
      (continuous_evalEval F) r.continuous hinside.1.1 hinside.2.1 hinside.2.2 hfactor hrne
    have hmem : (u, v) ∈ Z :=
      ⟨⟨⟨hu.1.le, (hu.2.trans hinside.1.2).le⟩, ⟨hv.1.le, hv.2.le⟩⟩, hz⟩
    exact (not_lt_of_ge (hmin hmem)) hu.2
  · exact Or.inl hinside

/-- A closed axis-parallel rectangle, specified by its lower and upper corners. -/
def closedRectangle (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc lower.1 upper.1 ×ˢ Icc lower.2 upper.2

/-- The open rectangle with the same corners. -/
def openRectangle (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo lower.1 upper.1 ×ˢ Ioo lower.2 upper.2

private lemma boundary_of_rectangle {l u p : ℝ × ℝ}
    (h₁ : p ∈ closedRectangle l u) (h₂ : p ∉ openRectangle l u) :
    p.1 = l.1 ∨ p.1 = u.1 ∨ p.2 = l.2 ∨ p.2 = u.2 := by
  by_contra! h
  exact h₂ ⟨⟨lt_of_le_of_ne h₁.1.1 h.1.symm, lt_of_le_of_ne h₁.1.2 h.2.1⟩,
    ⟨lt_of_le_of_ne h₁.2.1 h.2.2.1.symm, lt_of_le_of_ne h₁.2.2 h.2.2.2⟩⟩

private lemma cut_card_le (f : Polynomial ℝ) (d : ℕ) (h : f.natDegree ≤ d)
    {α : Type*} [DecidableEq α] (p : ℝ → α) : (f.roots.toFinset.image p).card ≤ d :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans h))

/-- A nonzero bivariate polynomial has only finitely many identically zero vertical
specializations. Apply to its swap for horizontal cuts. -/
theorem exists_finite_bad_cuts (F : RealBiv) (hF : F ≠ 0) :
    ∃ B : Finset ℝ, ∀ x ∉ B, F.map (Polynomial.evalRingHom x) ≠ 0 := by
  classical
  refine ⟨F.leadingCoeff.roots.toFinset, fun x hx hzero => ?_⟩
  apply hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hF)).mpr
  have h := congrArg (fun q : Polynomial ℝ => q.coeff F.natDegree) hzero
  simpa [Polynomial.coeff_map, Polynomial.coeff_natDegree] using h

/-- Charge the occupied rectangles to cut roots with multiplicity at most four
or to interior critical zeros with multiplicity one. -/
theorem card_rectangles_le_of_grid_cut_roots {ι : Type*} [Fintype ι]
    (F : RealBiv) (d k : ℕ)
    (hFx : F.natDegree ≤ d) (hFy : (Polynomial.Bivariate.swap F).natDegree ≤ d)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, F.map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ closedRectangle (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ openRectangle (lower i) (upper i) →
      p ∈ openRectangle (lower j) (upper j) → i = j)
    (hcrit : ∀ A : Finset (ℝ × ℝ), (∀ p ∈ A, F.evalEval p.1 p.2 = 0 ∧
      F.derivative.evalEval p.1 p.2 = 0) → A.card ≤ k)
    (hhit : ∀ i, ∃ p ∈ closedRectangle (lower i) (upper i), F.evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * d * (cutsX.card + cutsY.card) + k := by
  classical
  let V (x : ℝ) := ((F.map (Polynomial.evalRingHom x)).roots.toFinset).image (fun y => (x, y))
  let H (y : ℝ) := (((Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y)).roots.toFinset).image
    (fun x => (x, y))
  let B := (cutsX.biUnion V) ∪ (cutsY.biUnion H)
  have hv (x : ℝ) : (V x).card ≤ d :=
    cut_card_le _ _ (Polynomial.natDegree_map_le.trans hFx) _
  have hh (y : ℝ) : (H y).card ≤ d :=
    cut_card_le _ _ (Polynomial.natDegree_map_le.trans hFy) _
  have hbnd : B.card ≤ d * (cutsX.card + cutsY.card) := by
    calc
      _ ≤ (cutsX.biUnion V).card + (cutsY.biUnion H).card := Finset.card_union_le _ _
      _ ≤ (∑ x ∈ cutsX, (V x).card) + ∑ y ∈ cutsY, (H y).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ _x ∈ cutsX, d) + ∑ _y ∈ cutsY, d :=
        Nat.add_le_add (Finset.sum_le_sum (fun x _ => hv x)) (Finset.sum_le_sum (fun y _ => hh y))
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have memV (p : ℝ × ℝ) (hp : p.1 ∈ cutsX) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.2, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hX _ hp)).mpr ?_), rfl⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom] using hz
  have memH (p : ℝ × ℝ) (hp : p.2 ∈ cutsY) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hY _ hp)).mpr ?_), rfl⟩
    have he := Polynomial.Bivariate.aevalAeval_swap (R := ℝ) p.2 p.1 F
    rw [Polynomial.coe_aevalAeval_eq_evalEval, Polynomial.coe_aevalAeval_eq_evalEval] at he
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, he] using hz
  have hw (i : ι) : ∃ p ∈ closedRectangle (lower i) (upper i), F.evalEval p.1 p.2 = 0 ∧
      (p ∉ openRectangle (lower i) (upper i) ∨ F.derivative.evalEval p.1 p.2 = 0) :=
    rectangle_has_boundary_or_critical_zero F (hhit i)
  choose z hzclosed hzF hzclass using hw
  let inside (i : ι) := z i ∈ openRectangle (lower i) (upper i)
  let A := (Finset.univ : Finset ι).filter inside
  let D := (Finset.univ : Finset ι).filter (fun i => ¬ inside i)
  have hzB (i) (hi : i ∈ D) : z i ∈ B := by
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨lx, ux, ly, uy⟩ := hcuts i
    rcases boundary_of_rectangle (hzclosed i) h with h | h | h | h
    · exact memV _ (h.symm ▸ lx) (hzF i)
    · exact memV _ (h.symm ▸ ux) (hzF i)
    · exact memH _ (h.symm ▸ ly) (hzF i)
    · exact memH _ (h.symm ▸ uy) (hzF i)
  have hD : D.card ≤ 4 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hzB]
    refine (Finset.sum_le_sum (g := fun _ => 4) (fun p _ => ?_)).trans (by simp [Nat.mul_comm])
    refine (Finset.card_le_card (t := Finset.univ.filter
      (fun i => p ∈ closedRectangle (lower i) (upper i))) ?_).trans (hclosed p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ hzclosed i⟩
  have hinj : Set.InjOn z (A : Set ι) := by
    intro i hi j hj he
    exact hopen (Finset.mem_filter.mp hi).2
      (he.symm ▸ (Finset.mem_filter.mp hj).2)
  have hA : A.card ≤ k := by
    rw [← Finset.card_image_of_injOn hinj]
    refine hcrit _ (fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hzF i, (hzclass i).resolve_left (not_not.mpr (Finset.mem_filter.mp hi).2)⟩
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (p := inside)]
  calc
    A.card + D.card ≤ k + 4 * B.card := Nat.add_le_add hA hD
    _ ≤ _ := by
      calc
        _ ≤ k + 4 * (d * (cutsX.card + cutsY.card)) := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hbnd) k
        _ = _ := by ring

private lemma totalDegree_pderiv_lt_of_ne_zero {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega

/-- For a nonlinear factor with a nonzero vertical partial, at most (2d^2)
distinct real critical points can occur. -/
theorem card_real_vertical_critical_points_le (F : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (A : Finset (ℝ × ℝ))
    (hA : ∀ p ∈ A, (bivariate F).evalEval p.1 p.2 = 0 ∧
      (bivariate F).derivative.evalEval p.1 p.2 = 0) :
    A.card ≤ 2 * F.totalDegree ^ 2 := by
  let D := MvPolynomial.pderiv 1 F
  have hd := totalDegree_pderiv_lt_of_ne_zero 1 hD
  have hndvd : ¬ F ∣ D := fun h =>
    (not_le_of_gt hd) (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hD)
  have he : D = bivariateEquiv.symm (bivariate F).derivative := by
    simpa [D, bivariate, bivariateEquiv] using
      Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
  have hbiv : bivariate D = (bivariate F).derivative := by
    rw [he]
    exact AlgEquiv.apply_symm_apply _ _
  let φ (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]
  have hi : Function.Injective φ := by
    intro p q hpq
    exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  have hz (p) (hp : p ∈ A) : MvPolynomial.eval (φ p) F = 0 ∧ MvPolynomial.eval (φ p) D = 0 := by
    change MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] D = 0
    simp only [← eval_bivariate, hbiv]
    exact hA p hp
  by_cases hpos : 0 < D.totalDegree
  · have h := card_plane_common_zeros_le hF hndvd hpos (A.image φ) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hz q hq)
    rw [Finset.card_image_of_injective _ hi] at h
    exact h.trans (by simpa only [pow_two, Nat.mul_assoc] using
      Nat.mul_le_mul_left (2 * F.totalDegree) hd.le)
  · have hconst : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hpos)
    have hzero : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (hz p hp).2
      nth_rewrite 1 [hconst] at h
      rw [MvPolynomial.eval_C] at h
      exact hD (hconst.trans (by simp [h]))
    simp [hzero]

/-- An irreducible real curve with a nonzero vertical partial hits (O_d(s)) cells
of a Cartesian grid with (s) cuts in each coordinate, provided the cuts avoid its line factors. -/
theorem card_rectangles_meeting_irreducible_le {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) ℝ) (hf : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ closedRectangle (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ openRectangle (lower i) (upper i) →
      p ∈ openRectangle (lower j) (upper j) → i = j)
    (hhit : ∀ i, ∃ p ∈ closedRectangle (lower i) (upper i), (bivariate F).evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * F.totalDegree * (cutsX.card + cutsY.card) + 2 * F.totalDegree ^ 2 := by
  have hy : (Polynomial.Bivariate.swap (bivariate F)).natDegree ≤ F.totalDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [coeff_coeff_swap, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_coeff_bivariate_le F i).trans_lt hj)
  exact card_rectangles_le_of_grid_cut_roots _ _ _ (natDegree_bivariate_le F) hy
    cutsX cutsY lower upper hX hY hcuts hclosed hopen
    (card_real_vertical_critical_points_le F hf hD) hhit

end Erdos101Incidence

namespace H3Campaign.T08

noncomputable section

open Finset MvPolynomial Erdos101Incidence
open scoped Classical BigOperators

abbrev RealPoly := MvPolynomial (Fin 2) ℝ

def realEval (F : RealPoly) (p : Pair) : ℝ := eval ![p.1, p.2] F

def coeffPart (f : ℂ →+ ℝ) (P : PlanePoly) : RealPoly :=
  AddMonoidAlgebra.map f P

lemma coeffPart_degree (f : ℂ →+ ℝ) (P : PlanePoly) :
    (coeffPart f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro hz
  exact hm (by simp [coeffPart, hz])

lemma coeffPart_decomposition (P : PlanePoly) :
    P = MvPolynomial.map Complex.ofRealHom (coeffPart Complex.reAddGroupHom P) +
      C Complex.I * MvPolynomial.map Complex.ofRealHom (coeffPart Complex.imAddGroupHom P) := by
  ext m
  apply Complex.ext <;>
    simp [coeffPart, coeff_map, Complex.mul_re, Complex.mul_im]

lemma eval_real_cast (F : RealPoly) (p : Pair) :
    eval2 (MvPolynomial.map Complex.ofRealHom F) (complexPair p) =
      (realEval F p : ℂ) := by
  unfold eval2 realEval
  change _ = Complex.ofRealHom (eval ![p.1, p.2] F)
  rw [map_eval]
  have hv : ![(complexPair p).1, (complexPair p).2] =
      Complex.ofRealHom ∘ ![p.1, p.2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

lemma exists_real_cover (P : PlanePoly) (hP : P ≠ 0) :
    ∃ F : RealPoly, F ≠ 0 ∧ F.totalDegree ≤ P.totalDegree ∧
      ∀ p : Pair, eval2 P (complexPair p) = 0 → realEval F p = 0 := by
  let R := coeffPart Complex.reAddGroupHom P
  let J := coeffPart Complex.imAddGroupHom P
  have he : P = MvPolynomial.map Complex.ofRealHom R +
      C Complex.I * MvPolynomial.map Complex.ofRealHom J := coeffPart_decomposition P
  have hz (p : Pair) (hp : eval2 P (complexPair p) = 0) :
      realEval R p = 0 ∧ realEval J p = 0 := by
    rw [he] at hp
    simp only [eval2, map_add, map_mul, eval_C] at hp
    change eval2 (MvPolynomial.map Complex.ofRealHom R) (complexPair p) +
      Complex.I * eval2 (MvPolynomial.map Complex.ofRealHom J) (complexPair p) = 0 at hp
    rw [eval_real_cast, eval_real_cast] at hp
    exact ⟨by simpa using congrArg Complex.re hp, by simpa using congrArg Complex.im hp⟩
  by_cases hR : R = 0
  · have hJ : J ≠ 0 := by
      intro hJ
      exact hP (by rw [he, hR, hJ]; simp)
    exact ⟨J, hJ, coeffPart_degree _ _, fun p hp => (hz p hp).2⟩
  · exact ⟨R, hR, coeffPart_degree _ _, fun p hp => (hz p hp).1⟩

/-- Distinct irreducible factors suffice to cover all zeros, with total degree as budget. -/
lemma exists_factor_cover (F : RealPoly) (hF : F ≠ 0) :
    ∃ factors : Finset RealPoly, (∀ G ∈ factors, Irreducible G) ∧
      (∑ G ∈ factors, G.totalDegree) ≤ F.totalDegree ∧
      ∀ p : Pair, realEval F p = 0 → ∃ G ∈ factors, realEval G p = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hF rfl).elim
  | unit F hu =>
    refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact ((hu.map (eval ![p.1, p.2])).ne_zero hp).elim
  | mul F G hF' hG ih =>
    obtain ⟨factors, hirr, hdeg, hcover⟩ := ih hF'
    refine ⟨insert G factors, ?_, ?_, ?_⟩
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hG
      · exact hirr _ hP
    · rw [totalDegree_mul_of_isDomain hG.ne_zero hF']
      by_cases hmem : G ∈ factors
      · rw [insert_eq_of_mem hmem]
        omega
      · rw [sum_insert hmem]
        omega
    · intro p hp
      change eval ![p.1, p.2] (G * F) = 0 at hp
      rw [map_mul, mul_eq_zero] at hp
      rcases hp with h | h
      · exact ⟨G, mem_insert_self _ _, h⟩
      · obtain ⟨P, hP, hp⟩ := hcover p h
        exact ⟨P, mem_insert_of_mem hP, hp⟩

lemma bucket_interval_open_unique {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) {x : ℝ} {i j : Fin r}
    (hi : x ∈ Set.Ioo (cut i.castSucc) (cut i.succ))
    (hj : x ∈ Set.Ioo (cut j.castSucc) (cut j.succ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hj.1.trans hi.2) |>.elim
  · exact h
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hi.1.trans hj.2) |>.elim

abbrev Cell (r : ℕ) := Fin r × Fin r

def gridLower {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.castSucc, cut i.2.castSucc)

def gridUpper {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.succ, cut i.2.succ)

def gridCuts {r : ℕ} (cut : Fin (r + 1) → ℝ) : Finset ℝ := univ.image cut

lemma grid_open_unique {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut)
    {p : Pair} {i j : Cell r}
    (hi : p ∈ openRectangle (gridLower cut i) (gridUpper cut i))
    (hj : p ∈ openRectangle (gridLower cut j) (gridUpper cut j)) : i = j :=
  Prod.ext (bucket_interval_open_unique hcut hi.1 hj.1)
    (bucket_interval_open_unique hcut hi.2 hj.2)

lemma closed_intervals_card_le {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (x : ℝ) :
    (univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)).card ≤ 2 := by
  let S := univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with he | hS
  · simp [he]
  let first := S.min' hS
  have hfirst := (mem_filter.mp (S.min'_mem hS)).2
  have hj (j : Fin r) (h : j ∈ S) : first.val ≤ j.val ∧ j.val ≤ first.val + 1 := by
    refine ⟨S.min'_le j h, ?_⟩
    by_contra! hn
    have hs : first.succ < j.castSucc := hn
    exact (not_lt_of_ge ((mem_filter.mp h).2.1.trans hfirst.2)) (hcut hs)
  calc
    S.card ≤ (range 2).card := by
      apply card_le_card_of_injOn (fun j => j.val - first.val)
      · intro j h
        have hle := (hj j h).2
        apply mem_range.mpr
        change j.val - first.val < 2
        omega
      · intro i hi j hmem e
        have h₁ := (hj i hi).1
        have h₂ := (hj j hmem).1
        change i.val - first.val = j.val - first.val at e
        apply Fin.ext
        omega
    _ = 2 := card_range _

lemma grid_closed_le {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut) (p : Pair) :
    (univ.filter fun i : Cell r => p ∈ closedRectangle (gridLower cut i) (gridUpper cut i)).card ≤ 4 := by
  have he :
      (univ.filter fun i : Cell r => p ∈ closedRectangle (gridLower cut i) (gridUpper cut i)) =
      (univ.filter fun i : Fin r => p.1 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) ×ˢ
      (univ.filter fun i : Fin r => p.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) := by
    ext i
    simp only [mem_filter, mem_product, mem_univ, true_and, closedRectangle,
      Set.mem_prod, Set.mem_Icc, gridLower, gridUpper]
  rw [he, card_product]
  exact Nat.mul_le_mul (closed_intervals_card_le hcut p.1) (closed_intervals_card_le hcut p.2)

lemma grid_closed_subtype_le {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (S : Finset (Cell r)) (p : Pair) :
    (univ.filter fun i : S => p ∈
      closedRectangle (gridLower cut i.val) (gridUpper cut i.val)).card ≤ 4 := by
  refine (card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)).trans
    (grid_closed_le hcut p)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

def gridHits {r : ℕ} (cut : Fin (r + 1) → ℝ) (F : RealPoly) : Finset (Cell r) :=
  univ.filter fun i => ∃ p ∈ openRectangle (gridLower cut i) (gridUpper cut i), realEval F p = 0

lemma exists_bad_grid_cuts (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F) :
    ∃ bad : Finset ℝ, ∀ F ∈ factors, ∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
  have h (F : RealPoly) : ∃ bad : Finset ℝ, F ∉ factors ∨ (∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) := by
    by_cases hm : F ∈ factors
    · have hb : bivariate F ≠ 0 := fun hzero =>
        (hirr F hm).ne_zero (bivariateEquiv.injective (hzero.trans (map_zero _).symm))
      have hswap : Polynomial.Bivariate.swap (bivariate F) ≠ 0 := fun hzero =>
        hb (Polynomial.Bivariate.swap.injective (hzero.trans (map_zero _).symm))
      obtain ⟨V, hV⟩ := exists_finite_bad_cuts _ hb
      obtain ⟨H, hH⟩ := exists_finite_bad_cuts _ hswap
      exact ⟨V ∪ H, Or.inr (fun x hx => ⟨hV x (fun hv => hx (mem_union_left _ hv)),
        hH x (fun hh => hx (mem_union_right _ hh))⟩)⟩
    · exact ⟨∅, Or.inl hm⟩
  choose B hB using h
  exact ⟨factors.biUnion B, fun F hF x hx => (hB F).resolve_left (fun hn => hn hF) x
    (fun h => hx (mem_biUnion.mpr ⟨F, hF, h⟩))⟩

lemma grid_hits_vertical_le {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : F ≠ 0) (hD : pderiv 1 F = 0) :
    (gridHits cut F).card ≤ F.totalDegree * r := by
  have hderiv : (bivariate F).derivative = 0 := by
    have he := Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
    change pderiv 1 (bivariateEquiv.symm (bivariate F)) =
      bivariateEquiv.symm (bivariate F).derivative at he
    rw [bivariateEquiv.symm_apply_apply, hD] at he
    exact bivariateEquiv.symm.injective (he.symm.trans (map_zero _).symm)
  let f := (bivariate F).coeff 0
  have he : bivariate F = Polynomial.C f := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have hf : f ≠ 0 := by
    intro h
    have hz : bivariate F = 0 := by simpa [h] using he
    exact hF (bivariateEquiv.injective (hz.trans (map_zero _).symm))
  have hhit (i : Cell r) (hi : i ∈ gridHits cut F) :
      ∃ p ∈ openRectangle (gridLower cut i) (gridUpper cut i), f.IsRoot p.1 := by
    obtain ⟨p, hp, hz⟩ := (mem_filter.mp hi).2
    refine ⟨p, hp, ?_⟩
    change f.eval p.1 = 0
    rw [← Polynomial.evalEval_C _ p.2, ← he, eval_bivariate]
    exact hz
  choose p hp hz using hhit
  let witness (i : gridHits cut F) : ℝ × Fin r := ((p i.val i.property).1, i.val.2)
  have hw : (gridHits cut F).card ≤ (f.roots.toFinset ×ˢ (univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe, ← card_univ]
    apply card_le_card_of_injOn witness
    · intro i _
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
        (hz i.val i.property)), mem_univ _⟩
    · intro i _ j _ hij
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      apply Subtype.ext
      exact Prod.ext (bucket_interval_open_unique hcut (hp i.val i.property).1
        (hx.symm ▸ (hp j.val j.property).1)) hy
  rw [card_product, card_fin] at hw
  exact hw.trans (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_coeff_bivariate_le F 0))))

lemma grid_hits_nonvertical_le {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : Irreducible F) (hD : pderiv 1 F ≠ 0)
    (hX : ∀ x ∈ gridCuts cut, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ x ∈ gridCuts cut,
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (gridHits cut F).card ≤ 4 * F.totalDegree * (2 * (r + 1)) + 2 * F.totalDegree ^ 2 := by
  have h := card_rectangles_meeting_irreducible_le (ι := gridHits cut F)
    F hF hD (gridCuts cut) (gridCuts cut)
    (fun i => gridLower cut i.val) (fun i => gridUpper cut i.val) hX hY
    (fun i => ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩)
    (grid_closed_subtype_le hcut _)
    (fun hi hj => Subtype.ext (grid_open_unique hcut hi hj))
    (fun i => by
      obtain ⟨p, hp, hz⟩ := (mem_filter.mp i.property).2
      refine ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, ?_⟩
      exact (eval_bivariate F _ _).trans hz)
  rw [Fintype.card_coe] at h
  have hc : (gridCuts cut).card ≤ r + 1 := card_image_le.trans (by simp)
  exact h.trans (by gcongr; omega)

/-- The degree budget bounds the total number of cells meeting any factor. -/
lemma grid_hits_factor_cover_le {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F)
    (hdeg : ∑ F ∈ factors, F.totalDegree ≤ K)
    (hgood : ∀ F ∈ factors, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (factors.biUnion (gridHits cut)).card ≤ (16 + 2 * K) * K * s := by
  have hfactor (F : RealPoly) (hF : F ∈ factors) :
      (gridHits cut F).card ≤ (16 + 2 * K) * F.totalDegree * s := by
    let d := F.totalDegree
    have hd : d ≤ K := (single_le_sum (f := totalDegree) (fun _ _ => Nat.zero_le _) hF).trans hdeg
    by_cases hD : pderiv 1 F = 0
    · calc
        _ ≤ d * r := grid_hits_vertical_le hcut F (hirr F hF).ne_zero hD
        _ ≤ d * s := Nat.mul_le_mul_left _ hrs
        _ ≤ _ := by
          have h := Nat.mul_le_mul_right (d * s) (show 1 ≤ 16 + 2 * K by omega)
          simpa only [one_mul, Nat.mul_assoc] using h
    · have hhit := grid_hits_nonvertical_le hcut F (hirr F hF) hD
        (fun x hx => (hgood F hF x hx).1) (fun x hx => (hgood F hF x hx).2)
      have hcuts : 2 * (r + 1) ≤ 4 * s := by omega
      have hsq : d ^ 2 ≤ K * d := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hd
      calc
        _ ≤ 4 * d * (2 * (r + 1)) + 2 * d ^ 2 := hhit
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) := by gcongr
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) * s := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hs) _
        _ = _ := by ring
  calc
    _ ≤ ∑ F ∈ factors, (gridHits cut F).card := card_biUnion_le
    _ ≤ ∑ F ∈ factors, (16 + 2 * K) * F.totalDegree * s := sum_le_sum hfactor
    _ = (16 + 2 * K) * (∑ F ∈ factors, F.totalDegree) * s := by rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr

end

end H3Campaign.T08

/- The sampled grid bound using the campaign's real critical-point count. -/

namespace OMA.Erdos101A8

open Finset MvPolynomial Erdos101Incidence H3Campaign.T08
open scoped Classical

private theorem exists_avoiding_cut (S bad : Finset ℝ) (P : ℝ → Prop)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, P x → ¬ P y → x < y) :
    ∃ c ∉ bad, (∀ x ∈ S, P x → x < c) ∧ (∀ y ∈ S, ¬ P y → c < y) := by
  let left := S.filter P
  let right := S.filter (fun x => ¬ P x)
  by_cases hl : left.Nonempty <;> by_cases hr : right.Nonempty
  · let l := left.max' hl
    let r := right.min' hr
    obtain ⟨hlS, hlP⟩ := mem_filter.mp (left.max'_mem hl)
    obtain ⟨hrS, hrP⟩ := mem_filter.mp (right.min'_mem hr)
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (hsep l hlS r hrS hlP hrP)).exists_notMem_finset bad
    exact ⟨c, hbad,
      fun x hx hp => (left.le_max' x (mem_filter.mpr ⟨hx, hp⟩)).trans_lt hc.1,
      fun x hx hp => hc.2.trans_le (right.min'_le x (mem_filter.mpr ⟨hx, hp⟩))⟩
  · let l := left.max' hl
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (lt_add_one l)).exists_notMem_finset bad
    exact ⟨c, hbad,
      fun x hx hp => (left.le_max' x (mem_filter.mpr ⟨hx, hp⟩)).trans_lt hc.1,
      fun x hx hp => (hr ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim⟩
  · let r := right.min' hr
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (sub_lt_self r zero_lt_one)).exists_notMem_finset bad
    exact ⟨c, hbad, fun x hx hp => (hl ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim,
      fun x hx hp => hc.2.trans_le (right.min'_le x (mem_filter.mpr ⟨hx, hp⟩))⟩
  · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    exact ⟨c, hc, fun x hx hp => (hl ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim,
      fun x hx hp => (hr ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim⟩

/-- Compress unused labels and put each cut in a gap, avoiding a finite set. -/
private theorem exists_cuts_for_monotone_buckets {b : ℕ} (S bad : Finset ℝ)
    (κ : ℝ → Fin b) (hκ : MonotoneOn κ (S : Set ℝ)) :
    ∃ (r : ℕ) (label : Fin r ↪o Fin b) (cut : Fin (r + 1) → ℝ),
      r ≤ b ∧ StrictMono cut ∧ (∀ i, cut i ∉ bad) ∧
      ∀ x ∈ S, ∃ j, label j = κ x ∧ x ∈ Set.Ioo (cut j.castSucc) (cut j.succ) := by
  let labels := S.image κ
  let r := labels.card
  let label := labels.orderEmbOfFin rfl
  have hlabel (x : ℝ) (hx : x ∈ S) : ∃ j, label j = κ x := by
    let y : labels := ⟨κ x, mem_image_of_mem κ hx⟩
    exact ⟨(labels.orderIsoOfFin rfl).symm y,
      congrArg Subtype.val ((labels.orderIsoOfFin rfl).apply_symm_apply y)⟩
  let before (i : Fin (r + 1)) (x : ℝ) :=
    ∃ j : Fin r, label j = κ x ∧ j.castSucc < i
  have hbefore (i : Fin (r + 1)) {x : ℝ} {j : Fin r} (hj : label j = κ x) :
      before i x ↔ j.castSucc < i := by
    constructor
    · rintro ⟨k, hk, hki⟩
      rwa [label.injective (hk.trans hj.symm)] at hki
    · exact fun h => ⟨j, hj, h⟩
  have hsep (i : Fin (r + 1)) :
      ∀ x ∈ S, ∀ y ∈ S, before i x → ¬ before i y → x < y := by
    intro x hx y hy hxi hyi
    obtain ⟨j, hj, hji⟩ := hxi
    obtain ⟨k, hk⟩ := hlabel y hy
    have hi : i ≤ k.castSucc := le_of_not_gt (fun h => hyi ⟨k, hk, h⟩)
    have hjk : j < k := hji.trans_le hi
    have hxy : κ x < κ y := hj ▸ hk ▸ label.strictMono hjk
    exact lt_of_not_ge (fun h => (not_lt_of_ge (hκ hy hx h)) hxy)
  choose cut hbad hleft hright using
    fun i : Fin (r + 1) => exists_avoiding_cut S bad (before i) (hsep i)
  have hr : r ≤ b := (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)
  refine ⟨r, label, cut, hr, ?_, hbad, ?_⟩
  · intro i k hik
    let j : Fin r := ⟨i.val, by have := k.isLt; change i.val < k.val at hik; omega⟩
    obtain ⟨x, hx, he⟩ := mem_image.mp (labels.orderEmbOfFin_mem rfl j)
    have hj : label j = κ x := he.symm
    have hni : ¬ before i x := fun h => (lt_irrefl i.val) ((hbefore i hj).mp h)
    have hnk : before k x := ⟨j, hj, hik⟩
    exact (hright i x hx hni).trans (hleft k x hx hnk)
  · intro x hx
    obtain ⟨j, hj⟩ := hlabel x hx
    refine ⟨j, hj, hright _ x hx ?_, hleft _ x hx ⟨j, hj, Nat.lt_succ_self _⟩⟩
    exact fun h => (lt_irrefl _) ((hbefore _ hj).mp h)

/-- Every occupied sampled cell has a zero of an irreducible factor in its open
rectangle. The campaign counts those rectangles via boundary roots and vertical
critical points, including isolated zeros. -/
theorem H3_proved : H3 := by
  intro D b hD hb S κ hκ H hH hdeg
  obtain ⟨factors, hirr, hsum, hcover⟩ := exists_factor_cover H hH
  obtain ⟨bad, hbad⟩ := exists_bad_grid_cuts factors hirr
  obtain ⟨r, label, cut, hr, hcut, havoid, hloc⟩ :=
    exists_cuts_for_monotone_buckets S bad κ hκ
  let C := factors.biUnion (gridHits cut)
  have hC : C.card ≤ (16 + 2 * D) * D * b := by
    apply grid_hits_factor_cover_le hb hr hcut factors hirr (hsum.trans hdeg)
    intro F hF x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hbad F hF _ (havoid i)
  let f : Cell r → Fin b × Fin b := fun i => (label i.1, label i.2)
  have hsub :
      ((S ×ˢ S).filter (fun p => eval ![p.1, p.2] H = 0)).image
          (fun p => (κ p.1, κ p.2)) ⊆ C.image f := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp
    obtain ⟨j, hj, hjp⟩ := hloc p.1 hpx
    obtain ⟨k, hk, hkp⟩ := hloc p.2 hpy
    obtain ⟨F, hF, hpF⟩ := hcover p hz
    exact mem_image.mpr ⟨(j, k), mem_biUnion.mpr
      ⟨F, hF, mem_filter.mpr ⟨mem_univ _, p, ⟨hjp, hkp⟩, hpF⟩⟩, Prod.ext hj hk⟩
  have hconst : 16 + 2 * D ≤ 30 * D := by omega
  calc
    _ ≤ (C.image f).card := card_le_card hsub
    _ ≤ C.card := card_image_le
    _ ≤ (16 + 2 * D) * D * b := hC
    _ ≤ 30 * D ^ 2 * b := by
      rw [pow_two, ← mul_assoc 30 D D]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right D hconst)

end OMA.Erdos101A8

/- The homogeneous witness polynomial for the intersection of two affine pencils. -/

namespace OMA.Erdos101A8

open H3ElekesSzabo MvPolynomial
open scoped Classical

abbrev Coord (K : Type*) := Fin 2 → K

section Coordinates

variable {R : Type*} [CommRing R]

def join (p q : Coord R) : R × R × R :=
  (p 1 - q 1, q 0 - p 0, p 0 * q 1 - p 1 * q 0)

def meet (c a e b : Coord R) : R × R × R :=
  let L := join c a
  let M := join e b
  (L.2.1 * M.2.2 - L.2.2 * M.2.1,
    L.2.2 * M.1 - L.1 * M.2.2,
    L.1 * M.2.1 - L.2.1 * M.1)

end Coordinates

section Field

variable {K : Type*} [Field K]

theorem meet_last (c a e b : Coord K) :
    (meet c a e b).2.2 = area e (fun i => e i + (a i - c i)) b := by
  simp [meet, join, area]
  ring

theorem meet_xy_of_area_zero {c a e b r : Coord K}
    (h₁ : area c a r = 0) (h₂ : area e b r = 0) :
    (meet c a e b).1 = (meet c a e b).2.2 * r 0 ∧
      (meet c a e b).2.1 = (meet c a e b).2.2 * r 1 := by
  unfold area at h₁ h₂
  constructor <;> simp only [meet, join]
  · linear_combination (a 0 - c 0) * h₂ - (b 0 - e 0) * h₁
  · linear_combination (e 1 - b 1) * h₁ - (c 1 - a 1) * h₂

def affineMeet (c a e b : Coord K) : Coord K :=
  let m := meet c a e b
  ![m.1 / m.2.2, m.2.1 / m.2.2]

theorem area_affineMeet {c a e b : Coord K} (h : (meet c a e b).2.2 ≠ 0) :
    area c a (affineMeet c a e b) = 0 ∧ area e b (affineMeet c a e b) = 0 := by
  simp only [area, affineMeet, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> field_simp [h] <;> simp only [meet, join] <;> ring

theorem area_reverse (p q r : Coord K) : area p q r = -area q p r := by
  unfold area
  ring

private theorem exponent_bound (G : MvPolynomial (Fin 2) K)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 ≤ G.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

noncomputable def homValue (G : MvPolynomial (Fin 2) K) (z : K × K × K) : K :=
  ∑ m ∈ G.support,
    G.coeff m * z.1 ^ (m 0) * z.2.1 ^ (m 1) * z.2.2 ^ (G.totalDegree - (m 0 + m 1))

theorem homValue_eq (G : MvPolynomial (Fin 2) K) (z : K × K × K) (r : Coord K)
    (hx : z.1 = z.2.2 * r 0) (hy : z.2.1 = z.2.2 * r 1) :
    homValue G z = z.2.2 ^ G.totalDegree * eval r G := by
  rw [homValue, MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Fin.prod_univ_two, hx, hy, mul_pow]
  have hp : z.2.2 ^ G.totalDegree =
      z.2.2 ^ (m 0) * z.2.2 ^ (m 1) * z.2.2 ^ (G.totalDegree - (m 0 + m 1)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (exponent_bound G hm)]
  rw [hp]
  ring

private abbrev WitnessPoly (K : Type*) [Field K] := MvPolynomial (Fin 4) K

noncomputable def witnessPolynomial (G : MvPolynomial (Fin 2) K) (k : K) (c e : Coord K) :
    WitnessPoly K :=
  let z := meet (fun i => C (c i)) ![X 2 - C k * X 0, X 0]
    (fun i => C (e i)) ![X 3 - C k * X 1, X 1]
  ∑ m ∈ G.support,
    C (G.coeff m) * z.1 ^ (m 0) * z.2.1 ^ (m 1) * z.2.2 ^ (G.totalDegree - (m 0 + m 1))

theorem eval_witnessPolynomial (G : MvPolynomial (Fin 2) K) (k : K) (c e : Coord K)
    (a b s t : K) :
    eval ![a, b, s, t] (witnessPolynomial G k c e) =
      homValue G (meet c ![s - k * a, a] e ![t - k * b, b]) := by
  simp [witnessPolynomial, homValue, meet, join]

private theorem degree_mul_le {f g : WitnessPoly K} {u v : ℕ}
    (hf : f.totalDegree ≤ u) (hg : g.totalDegree ≤ v) :
    (f * g).totalDegree ≤ u + v :=
  (totalDegree_mul f g).trans (Nat.add_le_add hf hg)

private theorem degree_sub_le {f g : WitnessPoly K} {u : ℕ}
    (hf : f.totalDegree ≤ u) (hg : g.totalDegree ≤ u) :
    (f - g).totalDegree ≤ u :=
  (totalDegree_sub f g).trans (max_le hf hg)

private theorem join_degree_le (c : Coord K) (a : Coord (WitnessPoly K))
    (ha₀ : (a 0).totalDegree ≤ 1) (ha₁ : (a 1).totalDegree ≤ 1) :
    let L := join (fun i => C (c i)) a
    L.1.totalDegree ≤ 1 ∧ L.2.1.totalDegree ≤ 1 ∧ L.2.2.totalDegree ≤ 1 := by
  refine ⟨degree_sub_le (by simp) ha₁, degree_sub_le ha₀ (by simp), degree_sub_le ?_ ?_⟩
  · simpa using degree_mul_le (show (C (c 0) : WitnessPoly K).totalDegree ≤ 0 by simp) ha₁
  · simpa using degree_mul_le (show (C (c 1) : WitnessPoly K).totalDegree ≤ 0 by simp) ha₀

theorem totalDegree_witnessPolynomial_le (G : MvPolynomial (Fin 2) K) (k : K) (c e : Coord K) :
    (witnessPolynomial G k c e).totalDegree ≤ 2 * G.totalDegree := by
  let a : Coord (WitnessPoly K) := ![X 2 - C k * X 0, X 0]
  let b : Coord (WitnessPoly K) := ![X 3 - C k * X 1, X 1]
  have hlin (i j : Fin 4) : (X i - C k * X j : WitnessPoly K).totalDegree ≤ 1 := by
    apply degree_sub_le (by simp)
    have h := degree_mul_le (show (C k : WitnessPoly K).totalDegree ≤ 0 by simp)
      (show (X j : WitnessPoly K).totalDegree ≤ 1 by simp)
    simpa using h
  obtain ⟨hl₀, hl₁, hl₂⟩ := join_degree_le c a (hlin 2 0) (by simp [a])
  obtain ⟨hm₀, hm₁, hm₂⟩ := join_degree_le e b (hlin 3 1) (by simp [b])
  let z := meet (fun i => C (c i)) a (fun i => C (e i)) b
  have hz₀ : z.1.totalDegree ≤ 2 :=
    degree_sub_le (degree_mul_le hl₁ hm₂) (degree_mul_le hl₂ hm₁)
  have hz₁ : z.2.1.totalDegree ≤ 2 :=
    degree_sub_le (degree_mul_le hl₂ hm₀) (degree_mul_le hl₀ hm₂)
  have hz₂ : z.2.2.totalDegree ≤ 2 :=
    degree_sub_le (degree_mul_le hl₀ hm₁) (degree_mul_le hl₁ hm₀)
  have hpow {p : WitnessPoly K} (hp : p.totalDegree ≤ 2) (j : ℕ) :
      (p ^ j).totalDegree ≤ j * 2 :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)
  unfold witnessPolynomial
  apply totalDegree_finsetSum_le
  intro m hm
  have h := degree_mul_le (degree_mul_le (degree_mul_le
    (show (C (G.coeff m) : WitnessPoly K).totalDegree ≤ 0 by simp) (hpow hz₀ (m 0)))
    (hpow hz₁ (m 1))) (hpow hz₂ (G.totalDegree - (m 0 + m 1)))
  have he := exponent_bound G hm
  exact h.trans (by omega)

end Field

end OMA.Erdos101A8

/- Two successive monic eliminations with separate Sylvester column bounds. -/

namespace OMA.Erdos101A8

open H3ElekesSzabo MvPolynomial
open scoped Polynomial Polynomial.Bivariate

variable {K : Type*} [Field K]

private noncomputable def coordinatePolynomial {k : ℕ} (i : Fin k) :
    K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (X i)

private theorem totalDegree_coordinatePolynomial_le {k : ℕ} (i : Fin k) (p : K[X]) :
    (coordinatePolynomial i p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have h := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  rw [show coordinatePolynomial i (Polynomial.monomial j (p.coeff j)) =
    C (p.coeff j) * X i ^ j by simp [coordinatePolynomial, Polynomial.eval₂_monomial]]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa using (MvPolynomial.totalDegree_pow (X i : MvPolynomial (Fin k) K) j).trans
      (by simpa using h))

theorem totalDegree_eliminateMonic_le_linear {k d : ℕ} {F : K[X][Y]}
    (hdeg : F.natDegree ≤ d) (hcoeff : ∀ j, (F.coeff j).natDegree ≤ d)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) :
    (eliminateMonic F g i).totalDegree ≤ (2 * d) * g.totalDegree := by
  let f := F.map (coordinatePolynomial i)
  change (f.resultant (MvPolynomial.finSuccEquiv K k g)
    F.natDegree g.totalDegree).totalDegree ≤ _
  have hf (j : ℕ) : (f.coeff j).totalDegree ≤ d := by
    rw [show f.coeff j = coordinatePolynomial i (F.coeff j) from Polynomial.coeff_map ..]
    exact (totalDegree_coordinatePolynomial_le _ _).trans (hcoeff j)
  have h := Erdos101Incidence.totalDegree_resultant_le f (MvPolynomial.finSuccEquiv K k g)
    F.natDegree g.totalDegree d g.totalDegree hf (totalDegree_finSuccEquiv_coeff_le g)
  calc
    _ ≤ F.natDegree * g.totalDegree + g.totalDegree * d := h
    _ ≤ d * g.totalDegree + g.totalDegree * d := by gcongr
    _ = _ := by ring

noncomputable def eliminateTwo (F : K[X][Y]) (g : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 2) K :=
  eliminateMonic F (eliminateMonic F g (1 : Fin 3)) (1 : Fin 2)

theorem eval_eliminateTwo_eq_zero_iff [IsAlgClosed K] {F : K[X][Y]}
    (hm : F.Monic) (hn : F.natDegree ≠ 0) (g : MvPolynomial (Fin 4) K) (s t : K) :
    eval ![s, t] (eliminateTwo F g) = 0 ↔
      ∃ a b : K, F.evalEval s a = 0 ∧ F.evalEval t b = 0 ∧ eval ![a, b, s, t] g = 0 := by
  unfold eliminateTwo
  rw [eval_eliminateMonic_eq_zero_iff hm hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨b, hb, hg⟩
    obtain ⟨a, ha, he⟩ := (eval_eliminateMonic_eq_zero_iff hm hn g (1 : Fin 3)
      ![b, s, t]).mp hg
    exact ⟨a, b, ha, hb, he⟩
  · rintro ⟨a, b, ha, hb, hg⟩
    exact ⟨b, hb, (eval_eliminateMonic_eq_zero_iff hm hn g (1 : Fin 3)
      ![b, s, t]).mpr ⟨a, ha, hg⟩⟩

theorem totalDegree_eliminateTwo_le {F : K[X][Y]} {d : ℕ}
    (hdeg : F.natDegree ≤ d) (hcoeff : ∀ j, (F.coeff j).natDegree ≤ d)
    (g : MvPolynomial (Fin 4) K) :
    (eliminateTwo F g).totalDegree ≤ (2 * d) ^ 2 * g.totalDegree := by
  unfold eliminateTwo
  calc
    _ ≤ (2 * d) * (eliminateMonic F g (1 : Fin 3)).totalDegree :=
      totalDegree_eliminateMonic_le_linear hdeg hcoeff _ _
    _ ≤ (2 * d) * ((2 * d) * g.totalDegree) := by
      exact Nat.mul_le_mul_left _ (totalDegree_eliminateMonic_le_linear hdeg hcoeff _ _)
    _ = _ := by ring

end OMA.Erdos101A8

/- A coarse intersection bound for monic plane equations in projection coordinates. -/

namespace Erdos101.Hypergraph

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- Specializing at a common point gives a root of the resultant in the first coordinate.
The coefficient specialization may lower the degrees of the two equations. -/
theorem eval_resultant_eq_zero_of_common_root {f g : Polynomial (K[X])}
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) {x y : K}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
  have h' := congrArg (evalEval x y) h
  simpa only [evalEval_add, evalEval_mul, hf, hg, zero_mul, add_zero, evalEval_C] using h'.symm

theorem natDegree_resultant_le {f g : Polynomial (K[X])} {D m n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  have hb (i j : Fin (m + n)) : (f.sylvester g m n i j).natDegree ≤ D := by
    induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> first | exact hf _ | exact hg _ | simp
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hterm := natDegree_prod_le (univ : Finset (Fin (m + n)))
    (fun i => f.sylvester g m n (σ i) i)
  have hsum : (∑ i : Fin (m + n), (f.sylvester g m n (σ i) i).natDegree) ≤ (m + n) * D := by
    calc
      _ ≤ ∑ _i : Fin (m + n), D := sum_le_sum fun i _ => hb (σ i) i
      _ = _ := by simp
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul] using hterm.trans hsum
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg] using hterm.trans hsum

/-- Total degree constraints on the two equations give the degree product for the resultant. -/
theorem natDegree_resultant_le_mul {f g : Polynomial (K[X])} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if (j : ℕ) < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      have hj : (j : ℕ) < m := j.isLt
      simp only [w, Fin.val_castAdd, if_pos hj]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hg ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + (j : ℕ) < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hf ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + (j : ℕ) < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let a (j : Fin (m + n)) : K[X] := f.sylvester g m n (σ j) j
  have hprod : (∏ j, a j).natDegree ≤ m * n := by
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, h⟩ := hz
      rw [Finset.prod_eq_zero (mem_univ j) h, natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      apply (natDegree_prod_le _ a).trans
      have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
        (fun j _ => hentry (σ j) j (hz j))
      simp only [sum_add_distrib, hweight, Equiv.sum_comp σ (fun j : Fin (m + n) => (j : ℕ))] at hsum
      exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul, a] using hprod
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg, a] using hprod

theorem resultant_ne_zero_of_distinct_monic_irreducible {f g : Polynomial (K[X])}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g) :
    f.resultant g ≠ 0 := by
  let a := algebraMap K[X] (FractionRing K[X])
  have hA : Function.Injective a := IsFractionRing.injective _ _
  have hfi' : Irreducible (f.map a) := (hf.irreducible_iff_irreducible_map_fraction_map).mp hfi
  have hgi' : Irreducible (g.map a) := (hg.irreducible_iff_irreducible_map_fraction_map).mp hgi
  have hc : IsCoprime (f.map a) (g.map a) := hfi'.coprime_iff_not_dvd.mpr fun hd => by
    have he := eq_of_monic_of_associated (hf.map a) (hg.map a) (hfi'.associated_of_dvd hgi' hd)
    exact hne (Polynomial.map_injective _ hA he)
  have hn := resultant_ne_zero _ _ hc
  rw [hf.natDegree_map, hg.natDegree_map] at hn
  intro hz
  apply hn
  simp [hz]

theorem card_common_points_le_mul {f g : Polynomial (K[X])} {S : Finset (K × K)}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g)
    (hfc : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ f.natDegree)
    (hgc : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ g.natDegree)
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) :
    S.card ≤ f.natDegree * g.natDegree := by
  have hn : f.natDegree ≠ 0 := fun h => hfi.not_isUnit (by simp [eq_one_of_monic_natDegree_zero hf h])
  have hR := resultant_ne_zero_of_distinct_monic_irreducible hf hg hfi hgi hne
  have hi : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hfz, hgz⟩ := hS p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr
      (eval_resultant_eq_zero_of_common_root (Or.inl hn) hfz hgz))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (f.resultant g).roots.toFinset.card := card_le_card hi
    _ ≤ (f.resultant g).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ ≤ _ := natDegree_resultant_le_mul hfc hgc

end Erdos101.Hypergraph

/- Changes of projection coordinates for applying a plane resultant. -/

namespace Erdos101.Hypergraph

open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

private abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K

private noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]

/-- Coordinate 0 is vertical. Substitute the horizontal coordinate plus
`t` times the vertical coordinate for variable 1. -/
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])

private theorem planeShear_apply (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl

theorem eval_planeShear (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p

private theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem totalDegree_planeShear_le (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  let a : Plane K := X 1 + C t * X 0
  have ha : a.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  rw [planeShear_apply]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval ![X 0, a] (monomial m (p.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change (C (p.coeff m) * (X 0 ^ m 0 * a ^ m 1)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h₁ : ((X (R := K) (0 : Fin 2)) ^ m 0).totalDegree ≤ m 0 := by simp
  have h₂ : (a ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) ha)
  exact (add_le_add h₁ h₂).trans (by
    rw [← degree_two, Finsupp.degree_apply]
    exact le_totalDegree hm)

/-- View variable 0 as the outer indeterminate, using polynomial coefficients in variable 1. -/
noncomputable def verticalBivariate (K : Type*) [Field K] :
    Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))

@[simp] private theorem verticalBivariate_X_zero :
    verticalBivariate K (X 0) = Polynomial.X := by
  simp [verticalBivariate, finSuccEquiv_X_zero]

@[simp] private theorem verticalBivariate_X_one :
    verticalBivariate K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (finSuccEquiv K 1 (X ((0 : Fin 1).succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]

@[simp] private theorem verticalBivariate_C (c : K) :
    verticalBivariate K (C c) = Polynomial.C (Polynomial.C c) := by
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.coe_algebraMap_eq_CC] using
    (verticalBivariate K).commutes c

private theorem eval_verticalBivariate (u v : K) (p : Plane K) :
    (verticalBivariate K p).evalEval u v = eval ![v, u] p := by
  have h : (Polynomial.aevalAeval u v).comp (verticalBivariate K).toAlgHom =
      (aeval ![v, u] : Plane K →ₐ[K] K) := by
    ext i
    fin_cases i
    · change Polynomial.aevalAeval u v (verticalBivariate K (X 0)) = aeval ![v, u] (X 0)
      simp
    · change Polynomial.aevalAeval u v (verticalBivariate K (X 1)) = aeval ![v, u] (X 1)
      simp
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    aeval_eq_eval] using DFunLike.congr_fun h p

private theorem natDegree_uniqueAlgEquiv_le (p : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  simpa using hi.not_ge (by simpa using h)

theorem natDegree_coeff_verticalBivariate_add_le (p : Plane K) (i : ℕ)
    (hi : (verticalBivariate K p).coeff i ≠ 0) :
    ((verticalBivariate K p).coeff i).natDegree + i ≤ p.totalDegree := by
  have hc : (verticalBivariate K p).coeff i =
      uniqueAlgEquiv K (Fin 1) ((finSuccEquiv K 1 p).coeff i) := by
    simp [verticalBivariate, Polynomial.coeff_map]
  have hn : (finSuccEquiv K 1 p).coeff i ≠ 0 := by
    intro hz
    apply hi
    simp [hc, hz]
  rw [hc]
  exact (Nat.add_le_add_right (natDegree_uniqueAlgEquiv_le _) _).trans
    (totalDegree_coeff_finSuccEquiv_add_le p i hn)

/-- In shear coordinates, evaluation at the transformed point agrees with the original equation. -/
theorem eval_verticalBivariate_planeShear (t u v : K) (p : Plane K) :
    (verticalBivariate K (planeShear t p)).evalEval (u - t * v) v = eval ![v, u] p := by
  rw [eval_verticalBivariate, eval_planeShear]
  simp

private noncomputable def topSlope (p : Plane K) : Polynomial K :=
  ∑ m ∈ p.support with m.degree = p.totalDegree, Polynomial.monomial (m 1) (p.coeff m)

private theorem topSlope_ne_zero {p : Plane K} (hp : p ≠ 0) : topSlope p ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = m.degree at hdeg
  have hm' : m ∈ p.support.filter (fun m => m.degree = p.totalDegree) := mem_filter.mpr ⟨hm, hdeg.symm⟩
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, Polynomial.finsetSum_coeff, sum_eq_single m]
    · simp
    · intro q hq hne
      have hdiff : q 1 ≠ m 1 := by
        intro he
        have h := (mem_filter.mp hq).2.trans hdeg
        rw [degree_two, degree_two] at h
        apply hne
        ext i
        fin_cases i
        · change q 0 = m 0
          omega
        · exact he
      simp [Polynomial.coeff_monomial, hdiff]
    · exact fun h => (h hm').elim
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm

private theorem vertical_eval_zero (t : K) (p : Plane K) :
    (verticalBivariate K (planeShear t p)).map (Polynomial.evalRingHom 0) =
      aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] p := by
  let φ := (Polynomial.mapAlgHom (Polynomial.aeval (0 : K))).comp (verticalBivariate K).toAlgHom
  have h : φ.comp (shearHom t) = (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] :
      Plane K →ₐ[K] Polynomial K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (shearHom t (X 0)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (0 : Fin 2))
      simp [φ, shearHom]
    · change φ (shearHom t (X 1)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (1 : Fin 2))
      simp [φ, shearHom]
  simpa [φ, planeShear_apply, Polynomial.aeval_def] using DFunLike.congr_fun h p

private theorem vertical_term (t : K) (m : Fin 2 →₀ ℕ) (a : K) :
    aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (monomial m a) =
      Polynomial.monomial m.degree (a * t ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C t * Polynomial.X) ^ m 1) = _
  rw [mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, degree_two, pow_add, Polynomial.C_mul,
    Polynomial.C_pow, mul_left_comm (Polynomial.X ^ m 0), mul_assoc]

private theorem topCoeff_eq (t : K) (p : Plane K) :
    ((verticalBivariate K (planeShear t p)).coeff p.totalDegree).coeff 0 = (topSlope p).eval t := by
  have hc : ((verticalBivariate K (planeShear t p)).map (Polynomial.evalRingHom 0)).coeff p.totalDegree =
      ((verticalBivariate K (planeShear t p)).coeff p.totalDegree).coeff 0 := by
    rw [Polynomial.coeff_map]
    change Polynomial.eval (0 : K) _ = _
    exact (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [← hc, vertical_eval_zero]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  simp only [vertical_term, Polynomial.finsetSum_coeff, topSlope, Polynomial.eval_finsetSum,
    Finset.sum_filter, Polynomial.coeff_monomial]
  apply sum_congr rfl
  intro m _
  rw [p.support_sum_monomial_coeff]
  by_cases h : m.degree = p.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
  · simp only [h, if_false, Polynomial.eval_zero]

private theorem shear_leadingCoeff {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    (verticalBivariate K (planeShear t p)).natDegree = p.totalDegree ∧
    (verticalBivariate K (planeShear t p)).leadingCoeff = Polynomial.C ((topSlope p).eval t) := by
  let q := verticalBivariate K (planeShear t p)
  have hc : q.coeff p.totalDegree ≠ 0 := fun hz => h (by simpa [q, hz] using (topCoeff_eq t p).symm)
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  have hd₁ := (natDegree_coeff_verticalBivariate_add_le (planeShear t p) q.natDegree
    (by simpa [q] using Polynomial.leadingCoeff_ne_zero.mpr hq)).trans (totalDegree_planeShear_le t p)
  have hd₂ := Polynomial.le_natDegree_of_ne_zero hc
  have hd : q.natDegree = p.totalDegree := by omega
  refine ⟨hd, ?_⟩
  have hconst : (q.coeff p.totalDegree).natDegree + p.totalDegree ≤ p.totalDegree :=
    (natDegree_coeff_verticalBivariate_add_le (planeShear t p) p.totalDegree hc).trans
      (totalDegree_planeShear_le t p)
  have hz : (q.coeff p.totalDegree).natDegree = 0 := by omega
  change q.leadingCoeff = _
  rw [Polynomial.leadingCoeff, hd, Polynomial.eq_C_of_natDegree_eq_zero hz, topCoeff_eq]

private theorem exists_good_shear [Infinite K] {f g : Plane K} (hf : f ≠ 0) (hg : g ≠ 0)
    (S : Finset (Fin 2 → K)) :
    ∃ t : K, (topSlope f).eval t ≠ 0 ∧ (topSlope g).eval t ≠ 0 ∧
      Set.InjOn (fun p => p 1 - t * p 0) (S : Set (Fin 2 → K)) := by
  let ratio (pair : (Fin 2 → K) × (Fin 2 → K)) : K :=
    (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0)
  let bad := S.offDiag.image ratio
  let rootsF := (topSlope f).roots.toFinset
  let rootsG := (topSlope g).roots.toFinset
  obtain ⟨t, ht⟩ := (bad ∪ rootsF ∪ rootsG).exists_notMem
  rw [mem_union, mem_union, not_or, not_or] at ht
  refine ⟨t, ?_, ?_, ?_⟩
  · exact fun h => ht.1.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topSlope_ne_zero hf)).mpr h))
  · exact fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topSlope_ne_zero hg)).mpr h))
  intro p hp q hq he
  have he' : p 1 - q 1 = t * (p 0 - q 0) := by linear_combination he
  by_cases hpq : p 0 = q 0
  · have h : p 1 = q 1 := sub_eq_zero.mp (by simpa only [hpq, sub_self, mul_zero] using he')
    funext i
    fin_cases i
    · exact hpq
    · exact h
  · exfalso
    have hneq : p ≠ q := fun h => hpq (congrFun h 0)
    have hv : ratio (p, q) = t := (div_eq_iff (sub_ne_zero.mpr hpq)).mpr he'
    exact ht.1.1 (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hneq⟩, hv⟩)

private theorem normalized_shear {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    ∃ q : Polynomial (Polynomial K),
      Associated (verticalBivariate K (planeShear t p)) q ∧ q.Monic ∧ q.natDegree = p.totalDegree ∧
      (∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ q.natDegree) ∧
      ∀ u v, eval ![v, u] p = 0 → q.evalEval (u - t * v) v = 0 := by
  let r := verticalBivariate K (planeShear t p)
  let a := (topSlope p).eval t
  let q := Polynomial.C (Polynomial.C a⁻¹) * r
  obtain ⟨hdeg, hlead⟩ := shear_leadingCoeff t h
  have ha : a⁻¹ ≠ 0 := inv_ne_zero h
  have hC : Polynomial.C a⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hdegq : q.natDegree = p.totalDegree := (Polynomial.natDegree_C_mul hC).trans hdeg
  have hm : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    change Polynomial.C a⁻¹ * r.leadingCoeff = 1
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1])
  have hassoc : Associated r q :=
    (associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C)).symm
  refine ⟨q, hassoc, hm, hdegq, ?_, ?_⟩
  · intro i hi
    have hr : r.coeff i ≠ 0 := fun hz => hi (by simp [q, Polynomial.coeff_C_mul, hz])
    have hc : (q.coeff i).natDegree ≤ (r.coeff i).natDegree := by
      dsimp [q]
      rw [Polynomial.coeff_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    rw [hdegq]
    exact (Nat.add_le_add_right hc i).trans
      ((natDegree_coeff_verticalBivariate_add_le (planeShear t p) i hr).trans
        (totalDegree_planeShear_le t p))
  · intro u v hz
    have hr : r.evalEval (u - t * v) v = 0 := (eval_verticalBivariate_planeShear t u v p).trans hz
    rw [show q = Polynomial.C (Polynomial.C a⁻¹) * r from rfl, Polynomial.evalEval_mul, hr, mul_zero]

/-- Finite affine plane Bézout bound over any infinite field, in total degrees. -/
theorem card_common_zeros_le_totalDegree_mul [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  obtain ⟨t, ht, ht', hinj⟩ := exists_good_shear hf.ne_zero hg.ne_zero S
  obtain ⟨F, hF, hFm, hFd, hFc, hFe⟩ := normalized_shear t ht
  obtain ⟨G, hG, hGm, hGd, hGc, hGe⟩ := normalized_shear t ht'
  let e := (planeShear t).trans (verticalBivariate K)
  have hFi : Irreducible F := hF.irreducible_iff.mp (hf.map e.toMulEquiv)
  have hGi : Irreducible G := hG.irreducible_iff.mp (hg.map e.toMulEquiv)
  have hFG : F ≠ G := by
    intro he
    have h : Associated (e f) (e g) := hF.trans (he ▸ hG.symm)
    exact hne (by simpa using h.map e.symm.toRingEquiv.toMonoidHom)
  let point (z : Fin 2 → K) : K × K := (z 1 - t * z 0, z 0)
  have hp : Set.InjOn point (S : Set (Fin 2 → K)) :=
    fun _ ha _ hb h => hinj ha hb (congrArg Prod.fst h)
  have hpi : Set.InjOn Prod.fst (S.image point : Set (K × K)) := by
    intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show a ∈ S.image point from ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show b ∈ S.image point from hb)
    exact congrArg point (hinj hx hy h)
  have hz : ∀ z ∈ S.image point, F.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 z.2 = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have he : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    exact ⟨hFe _ _ (he ▸ (hS w hw).1), hGe _ _ (he ▸ (hS w hw).2)⟩
  simpa only [card_image_of_injOn hp, hFd, hGd] using
    card_common_points_le_mul hFm hGm hFi hGi hFG hFc hGc hz hpi

end Erdos101.Hypergraph

/- A finite real trace for a real irreducible curve whose complexification factors. -/

namespace Erdos101.Hypergraph

open MvPolynomial Finset
open scoped Classical ComplexConjugate

private abbrev TracePlane (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

noncomputable abbrev complexifyPlane : TracePlane ℝ →+* TracePlane ℂ := map Complex.ofRealHom

/-- Apply complex conjugation to the coefficients of a plane polynomial. -/
noncomputable def conjugatePlane : TracePlane ℂ ≃+* TracePlane ℂ :=
  mapEquiv (Fin 2) (starRingAut : ℂ ≃+* ℂ)

private theorem conjugatePlane_apply (F : TracePlane ℂ) :
    conjugatePlane F = map (starRingEnd ℂ) F := by
  rw [conjugatePlane, mapEquiv_apply]
  exact congrArg (fun h : ℂ →+* ℂ => map h F) (RingHom.ext fun _ => rfl)

@[simp] private theorem coeff_conjugatePlane (F : TracePlane ℂ) (m : Fin 2 →₀ ℕ) :
    (conjugatePlane F).coeff m = conj (F.coeff m) := by rw [conjugatePlane_apply, coeff_map]

@[simp] private theorem conjugate_complexifyPlane (F : TracePlane ℝ) :
    conjugatePlane (complexifyPlane F) = complexifyPlane F := by
  ext m
  simp [complexifyPlane, coeff_map]

private theorem complexifyPlane_injective : Function.Injective complexifyPlane :=
  MvPolynomial.map_injective _ Complex.ofReal_injective

private theorem complexifyPlane_degree (F : TracePlane ℝ) :
    (complexifyPlane F).totalDegree = F.totalDegree := by
  simp only [complexifyPlane, totalDegree, support_map_of_injective _ (f := Complex.ofRealHom)
    Complex.ofReal_injective]

private theorem descends_of_conjugate_fixed {F : TracePlane ℂ} (h : conjugatePlane F = F) :
    ∃ R : TracePlane ℝ, complexifyPlane R = F := by
  refine ⟨∑ m ∈ F.support, monomial m (F.coeff m).re, ?_⟩
  calc
    _ = ∑ m ∈ F.support, monomial m (F.coeff m) := by
      rw [map_sum]
      apply sum_congr rfl
      intro m _
      have hm : conj (F.coeff m) = F.coeff m := by
        simpa using congrArg (coeff m) h
      rw [complexifyPlane, map_monomial]
      exact congrArg (monomial m) (Complex.conj_eq_iff_re.mp hm)
    _ = F := support_sum_monomial_coeff F

/-- A nonzero polynomial associated to its conjugate can be rescaled to a real equation. -/
theorem associated_real_of_associated_conjugate {F : TracePlane ℂ} (hF : F ≠ 0)
    (h : Associated F (conjugatePlane F)) : ∃ R : TracePlane ℝ, Associated F (complexifyPlane R) := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hF
  have ha := mem_support_iff.mp hm
  let N := C (F.coeff m)⁻¹ * F
  have hN : Associated N F :=
    associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map C)
  have hN₁ : N.coeff m = 1 := by simp [N, coeff_C_mul, inv_mul_cancel₀ ha]
  have hnc : Associated N (conjugatePlane N) :=
    hN.trans (h.trans (hN.map conjugatePlane.toMonoidHom).symm)
  obtain ⟨u, hu⟩ := hnc
  obtain ⟨z, _, hz⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hz, mul_comm] at hu
  have hzu : z = 1 := by
    have hcoeff := congrArg (coeff m) hu
    simpa only [coeff_C_mul, hN₁, mul_one, coeff_conjugatePlane, map_one] using hcoeff
  have hfix : conjugatePlane N = N := by
    simpa only [hzu, C_1, one_mul] using hu.symm
  obtain ⟨R, hR⟩ := descends_of_conjugate_fixed hfix
  exact ⟨R, hR.symm ▸ hN.symm⟩

private theorem not_associated_conjugate_of_factor {F : TracePlane ℝ} (hF : Irreducible F)
    (hFsplit : ¬ Irreducible (complexifyPlane F)) {Q : TracePlane ℂ} (hQ : Irreducible Q)
    (hdvd : Q ∣ complexifyPlane F) : ¬ Associated Q (conjugatePlane Q) := by
  intro ha
  obtain ⟨R, hR⟩ := associated_real_of_associated_conjugate hQ.ne_zero ha
  obtain ⟨U, hU⟩ := hR.symm.dvd.trans hdvd
  have hRi : Irreducible (complexifyPlane R) := hR.irreducible_iff.mp hQ
  have hUc : conjugatePlane U = U := by
    apply mul_left_cancel₀ hRi.ne_zero
    have hc := congrArg conjugatePlane hU
    rw [map_mul, conjugate_complexifyPlane, conjugate_complexifyPlane] at hc
    exact hc.symm.trans hU
  obtain ⟨V, hV⟩ := descends_of_conjugate_fixed hUc
  have hRV : F = R * V := complexifyPlane_injective (by rw [map_mul, hV, ← hU])
  rcases hF.isUnit_or_isUnit hRV with hu | hu
  · exact hRi.not_isUnit (hu.map complexifyPlane)
  · apply hFsplit
    rw [hU, ← hV]
    exact (associated_mul_unit_right _ _ (hu.map complexifyPlane)).irreducible_iff.mp hRi

private abbrev realPoint (x : Fin 2 → ℝ) : Fin 2 → ℂ := fun i => (x i : ℂ)

private theorem realPoint_injective : Function.Injective realPoint := by
  intro p q h
  funext i
  exact Complex.ofReal_injective (congrFun h i)

private theorem conjugate_zero_of_real_zero {F : TracePlane ℂ} {p : Fin 2 → ℝ}
    (h : eval (realPoint p) F = 0) : eval (realPoint p) (conjugatePlane F) = 0 := by
  have hr : (starRingEnd ℂ) ∘ realPoint p = realPoint p := funext fun i => Complex.conj_ofReal _
  simpa only [conjugatePlane_apply, hr, h, map_zero] using
    (MvPolynomial.map_eval (starRingEnd ℂ) (realPoint p) F).symm

/-- A complex irreducible curve distinct from its conjugate has at most its
squared degree many real sample points. -/
theorem card_real_zeros_le_of_conjugate_pair {Q : TracePlane ℂ}
    (hQ : Irreducible Q) (hpair : ¬ Associated Q (conjugatePlane Q))
    (S : Finset (Fin 2 → ℝ)) (hz : ∀ p ∈ S, eval (realPoint p) Q = 0) :
    S.card ≤ Q.totalDegree ^ 2 := by
  have hdegree : (conjugatePlane Q).totalDegree = Q.totalDegree := by
    have hi : Function.Injective (starRingEnd ℂ) := star_injective
    simp only [conjugatePlane_apply, totalDegree, support_map_of_injective _ hi]
  have hconj : Irreducible (conjugatePlane Q) := hQ.map conjugatePlane.toMulEquiv
  have h := card_common_zeros_le_totalDegree_mul hQ hconj hpair (S.image realPoint) (by
    intro z hz'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz'
    exact ⟨hz p hp, conjugate_zero_of_real_zero (hz p hp)⟩)
  simpa only [card_image_of_injective _ realPoint_injective, hdegree, pow_two] using h

private theorem card_real_zeros_le_of_factors (F : TracePlane ℂ) (hF : F ≠ 0)
    (hsep : ∀ Q : TracePlane ℂ, Irreducible Q → Q ∣ F → ¬ Associated Q (conjugatePlane Q))
    (S : Finset (Fin 2 → ℝ)) (hz : ∀ p ∈ S, eval (realPoint p) F = 0) :
    S.card ≤ F.totalDegree ^ 2 := by
  by_cases hu : IsUnit F
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hu.map (eval (realPoint p))).ne_zero (hz p hp)
    simp [he]
  obtain ⟨Q, hQ, R, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hR : R ≠ 0 := by rintro rfl; simp [he] at hF
  have hd : F.totalDegree = Q.totalDegree + R.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hQ.ne_zero hR]
  have hQd : 0 < Q.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    have hn : Q.coeff 0 ≠ 0 := fun h => hQ.ne_zero (by simpa [h] using hc)
    exact hQ.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  let SQ := S.filter (fun p => eval (realPoint p) Q = 0)
  let SR := S.filter (fun p => eval (realPoint p) Q ≠ 0)
  have hSQ := card_real_zeros_le_of_conjugate_pair hQ (hsep Q hQ ⟨R, he⟩) SQ
    (fun _ h => (mem_filter.mp h).2)
  have hSR := card_real_zeros_le_of_factors R hR
    (fun P hi hdvd => hsep P hi (hdvd.trans ⟨Q, by simpa [mul_comm] using he⟩)) SR (by
      intro p hp
      obtain ⟨hpS, hpQ⟩ := mem_filter.mp hp
      have h := hz p hpS
      rw [he, map_mul, mul_eq_zero] at h
      exact h.resolve_left hpQ)
  have hsum : SQ.card + SR.card = S.card := card_filter_add_card_filter_not _
  rw [← hsum, hd]
  have hsq : Q.totalDegree ^ 2 + R.totalDegree ^ 2 ≤ (Q.totalDegree + R.totalDegree) ^ 2 := by
    nlinarith
  exact (Nat.add_le_add hSQ hSR).trans hsq
termination_by F.totalDegree
decreasing_by omega

/-- The squared degree bounds a finite real sample on a real irreducible equation
that is reducible over the complex numbers. -/
theorem card_real_trace_le_sq (F : TracePlane ℝ) (hF : Irreducible F)
    (hsplit : ¬ Irreducible (complexifyPlane F)) (S : Finset (Fin 2 → ℝ))
    (hz : ∀ p ∈ S, eval p F = 0) : S.card ≤ F.totalDegree ^ 2 := by
  have hFn : complexifyPlane F ≠ 0 := fun he => hF.ne_zero (complexifyPlane_injective (by simpa using he))
  rw [← complexifyPlane_degree F]
  apply card_real_zeros_le_of_factors _ hFn (fun Q hi hdvd => not_associated_conjugate_of_factor hF hsplit hi hdvd)
  intro p hp
  simpa only [complexifyPlane, realPoint, Function.comp_def, Complex.ofRealHom_eq_coe,
    hz p hp, map_zero] using
    (MvPolynomial.map_eval Complex.ofRealHom p F).symm

theorem card_real_euclidean_trace_le_sq (F : TracePlane ℝ) (hF : Irreducible F)
    (hsplit : ¬ Irreducible (complexifyPlane F)) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hz : ∀ p ∈ S, eval (fun i => p i) F = 0) : S.card ≤ F.totalDegree ^ 2 := by
  let point (p : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := fun i => p i
  have hp : Function.Injective point := by
    intro p q h
    ext i
    exact congrFun h i
  rw [← card_image_of_injective S hp]
  apply card_real_trace_le_sq F hF hsplit
  intro p h
  obtain ⟨q, hq, rfl⟩ := mem_image.mp h
  exact hz q hq

end Erdos101.Hypergraph

/- The projected row support. Every chosen witness polynomial is proper. -/

namespace OMA.Erdos101A8

open H3ElekesSzabo MvPolynomial Finset
open EuclideanGeometry
open scoped Classical Polynomial Polynomial.Bivariate

private abbrev CP := Coord ℂ
private abbrev Curve := MvPolynomial (Fin 2) ℂ

private def sourceLine (F : Curve) (p q : CP) : Set CP :=
  {r | eval r F = 0 ∧ area p q r = 0}

private theorem finite_sourceLine {F : Curve} (hF : Irreducible F)
    (hdeg : 2 ≤ F.totalDegree) {p q : CP} (hpq : p ≠ q) :
    (sourceLine F p q).Finite := by
  apply finite_section_of_card_bound hpq F
  intro B hB
  exact H3LineSection.prove_H2 F p q B hF hdeg hpq hB

private def shift (p v : CP) : CP := fun i => p i + v i

private theorem shift_ne (p v : CP) {i : Fin 2} (h : v i ≠ 0) : p ≠ shift p v := by
  intro he
  apply h
  have hi := congrFun he i
  change p i = p i + v i at hi
  linear_combination -hi

private theorem area_swap_last (p q r : CP) : area p q r = -area p r q := by
  unfold area
  ring

private theorem finite_bad_first_points {F G : Curve} (hF : Irreducible F)
    (hd : 2 ≤ F.totalDegree) (hG : G ≠ 0) {c e : CP} (hce : c ≠ e) :
    {a : CP | eval a F = 0 ∧ (area c a e = 0 ∨ a 1 = c 1 ∨
      (shearLeadingPolynomial G).eval ((c 0 - a 0) / (a 1 - c 1)) = 0)}.Finite := by
  let bad := (shearLeadingPolynomial G).roots.toFinset
  let horizontal : CP := ![1, 0]
  let direction (s : ℂ) : CP := ![-s, 1]
  let B := sourceLine F c e ∪ sourceLine F c (shift c horizontal) ∪
    ⋃ s ∈ (bad : Set ℂ), sourceLine F c (shift c (direction s))
  have hB : B.Finite := by
    refine ((finite_sourceLine hF hd hce).union
      (finite_sourceLine hF hd (shift_ne c horizontal (i := 0) (by simp [horizontal])))).union ?_
    apply bad.finite_toSet.biUnion
    intro s _
    exact finite_sourceLine hF hd (shift_ne c (direction s) (i := 1) (by simp [direction]))
  apply hB.subset
  intro a ha
  obtain ⟨haF, hbad⟩ := ha
  rcases hbad with h | h | h
  · exact Or.inl (Or.inl ⟨haF, by rw [area_swap_last, h, neg_zero]⟩)
  · apply Or.inl ∘ Or.inr
    exact ⟨haF, by simp [area, shift, horizontal, h]⟩
  · by_cases hy : a 1 = c 1
    · apply Or.inl ∘ Or.inr
      exact ⟨haF, by simp [area, shift, horizontal, hy]⟩
    · apply Or.inr
      simp only [Set.mem_iUnion]
      let s := (c 0 - a 0) / (a 1 - c 1)
      refine ⟨s, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (shearLeadingPolynomial_ne_zero hG)).mpr h), haF, ?_⟩
      simp only [area, shift, direction, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
      dsimp [s]
      field_simp [sub_ne_zero.mpr hy]
      ring

private theorem finite_witnesses_on_line {G : Curve} {c a : CP} (hy : a 1 ≠ c 1)
    (h : (shearLeadingPolynomial G).eval ((c 0 - a 0) / (a 1 - c 1)) ≠ 0) :
    (sourceLine G c a).Finite := by
  let s := (c 0 - a 0) / (a 1 - c 1)
  let v : CP := ![-s, 1]
  let f := restrictAffineLine G c v
  have hf : f ≠ 0 := by
    intro he
    apply h
    change (shearLeadingPolynomial G).eval s = 0
    rw [eval_shearLeadingPolynomial G c s]
    change f.coeff G.totalDegree = 0
    simp [he]
  let p (t : ℂ) : CP := fun i => c i + v i * t
  refine ((Polynomial.finite_setOfPred_isRoot hf).image p).subset ?_
  intro r hr
  obtain ⟨hrG, hrA⟩ := hr
  have he : p (r 1 - c 1) = r := by
    funext i
    fin_cases i
    · simp only [p, v]
      dsimp [s]
      field_simp [sub_ne_zero.mpr hy]
      unfold area at hrA
      linear_combination hrA
    · simp [p, v]
  refine ⟨r 1 - c 1, ?_, he⟩
  change f.eval (r 1 - c 1) = 0
  rw [← Polynomial.eval₂_id, show f = restrictAffineLine G c v from rfl,
    eval₂_restrictAffineLine]
  change eval (p (r 1 - c 1)) G = 0
  rwa [he]

private theorem finite_bad_second_points {F G : Curve} (hF : Irreducible F)
    (hd : 2 ≤ F.totalDegree) {c e a : CP}
    (hbase : area c a e ≠ 0) (hy : a 1 ≠ c 1)
    (hsl : (shearLeadingPolynomial G).eval ((c 0 - a 0) / (a 1 - c 1)) ≠ 0) :
    {b : CP | eval b F = 0 ∧ homValue G (meet c a e b) = 0}.Finite := by
  let v : CP := fun i => a i - c i
  let B := sourceLine F e (shift e v) ∪ ⋃ r ∈ sourceLine G c a, sourceLine F e r
  have hB : B.Finite := by
    refine (finite_sourceLine hF hd (shift_ne e v (i := 1) (sub_ne_zero.mpr hy))).union ?_
    apply (finite_witnesses_on_line hy hsl).biUnion
    intro r hr
    exact finite_sourceLine hF hd (fun he => hbase (he.symm ▸ hr.2))
  apply hB.subset
  intro b hb
  obtain ⟨hbF, hbG⟩ := hb
  let m := meet c a e b
  have hw_eq : m.2.2 = area e (shift e v) b := meet_last c a e b
  by_cases hw : m.2.2 = 0
  · exact Or.inl ⟨hbF, hw_eq.symm.trans hw⟩
  · let r := affineMeet c a e b
    have ⟨hrc, hre⟩ : area c a r = 0 ∧ area e b r = 0 := area_affineMeet hw
    have hrG : eval r G = 0 := by
      rw [homValue_eq G m r (by simp [r, affineMeet, m, mul_div_cancel₀, hw])
        (by simp [r, affineMeet, m, mul_div_cancel₀, hw])] at hbG
      exact (mul_eq_zero.mp hbG).resolve_left (pow_ne_zero _ hw)
    apply Or.inr
    simp only [Set.mem_iUnion]
    refine ⟨r, ⟨hrG, hrc⟩, hbF, ?_⟩
    rw [area_swap_last, hre, neg_zero]

private theorem exists_clear_parameters {F G : Curve} (hF : Irreducible F)
    (hd : 2 ≤ F.totalDegree) (hG : G ≠ 0) (k : ℂ) {c e : CP} (hce : c ≠ e)
    {P : ℂ[X][Y]} (hm : P.Monic)
    (hval : ∀ x y, P.evalEval x y = 0 ↔ eval ![x - k * y, y] F = 0) :
    ∃ s t : ℂ, ∀ a b : ℂ, P.evalEval s a = 0 → P.evalEval t b = 0 →
      homValue G (meet c ![s - k * a, a] e ![t - k * b, b]) ≠ 0 := by
  let proj (a : CP) := a 0 + k * a 1
  let aPoint (s a : ℂ) : CP := ![s - k * a, a]
  have hproj (s a : ℂ) : proj (aPoint s a) = s := by simp [proj, aPoint]
  obtain ⟨s, hs⟩ := ((finite_bad_first_points hF hd hG hce).image proj).exists_notMem
  have hgood (a : ℂ) (ha : P.evalEval s a = 0) :
      area c (aPoint s a) e ≠ 0 ∧ a ≠ c 1 ∧
        (shearLeadingPolynomial G).eval ((c 0 - (s - k * a)) / (a - c 1)) ≠ 0 := by
    by_contra h
    simp only [not_and_or, not_not] at h
    exact hs ⟨aPoint s a, ⟨(hval s a).mp ha, h⟩, hproj s a⟩
  let A := {a : ℂ | P.evalEval s a = 0}
  have hA : A.Finite := by
    have h := Polynomial.finite_setOfPred_isRoot
      (hm.map (Polynomial.evalRingHom s)).ne_zero
    simpa only [Polynomial.IsRoot.def, Polynomial.map_evalRingHom_eval] using h
  let B (a : ℂ) := {b : CP | eval b F = 0 ∧ homValue G (meet c (aPoint s a) e b) = 0}
  have hB : (⋃ a ∈ A, B a).Finite := by
    apply hA.biUnion
    intro a ha
    obtain ⟨h₁, h₂, h₃⟩ := hgood a ha
    exact finite_bad_second_points hF hd h₁ h₂ h₃
  obtain ⟨t, ht⟩ := (hB.image proj).exists_notMem
  refine ⟨s, t, fun a b ha hb hz => ht ⟨aPoint t b, ?_, hproj t b⟩⟩
  simp only [Set.mem_iUnion]
  exact ⟨a, ha, (hval t b).mp hb, hz⟩

private def complexPoint (p : ℝ²) : CP := fun i => (p i : ℂ)

private theorem complexPoint_injective : Function.Injective complexPoint := by
  intro p q h
  exact OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.r2_ext
    (Complex.ofReal_injective (congrFun h 0)) (Complex.ofReal_injective (congrFun h 1))

private theorem degree_complexify (F : MvPolynomial (Fin 2) ℝ) :
    (Erdos101.Hypergraph.complexifyPlane F).totalDegree = F.totalDegree := by
  change (MvPolynomial.map Complex.ofRealHom F).totalDegree = F.totalDegree
  simp only [totalDegree, support_map_of_injective _ (f := Complex.ofRealHom)
    Complex.ofReal_injective]

private theorem complexify_eval {F : MvPolynomial (Fin 2) ℝ} {p : ℝ²}
    (hz : eval (fun i => p i) F = 0) : eval (complexPoint p) (Erdos101.Hypergraph.complexifyPlane F) = 0 := by
  change eval (Complex.ofRealHom ∘ fun i => p i) (MvPolynomial.map Complex.ofRealHom F) = 0
  rw [← MvPolynomial.map_eval, hz, map_zero]

private theorem area_complex_eq_zero {p q r : ℝ²} (hpq : p ≠ q)
    (hr : r ∈ line[ℝ, p, q]) : area (complexPoint p) (complexPoint q) (complexPoint r) = 0 := by
  have h := (OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.mem_line_iff_det_eq hpq).mp hr
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  exact sub_eq_zero.mpr hc

private theorem recover_point (k : ℝ) (p : ℝ²) :
    ![((p 0 + k * p 1 : ℝ) : ℂ) - (k : ℂ) * (p 1 : ℂ), (p 1 : ℂ)] = complexPoint p := by
  funext i
  fin_cases i <;> simp [complexPoint]

/-- Project to one real chart. Each column pair admits a nonzero support
equation of degree at most the original budget in H2. -/
theorem H2_proved : H2 := by
  intro d G0 G2 hi0 hlo0 hhi0 hn2 hhi2 S hz0
  let F := Erdos101.Hypergraph.complexifyPlane G0
  let G := Erdos101.Hypergraph.complexifyPlane G2
  by_cases hFi : Irreducible F
  · right
    have hd : 2 ≤ F.totalDegree := (degree_complexify G0).symm ▸ hlo0
    have hFd : F.totalDegree ≤ d := (degree_complexify G0).symm ▸ hhi0
    have hGd : G.totalDegree ≤ d := (degree_complexify G2).symm ▸ hhi2
    have hGn : G ≠ 0 := fun he => hn2 (MvPolynomial.map_injective _ Complex.ofReal_injective
      (he.trans (map_zero _).symm))
    let B := (shearLeadingPolynomial F).roots.toFinset
    have hb := B.finite_toSet.preimage Complex.ofReal_injective.injOn
    let points (p : ℝ²) : Coord ℝ := fun i => p i
    have hp : Function.Injective points := fun _ _ h =>
      OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.r2_ext (congrFun h 0) (congrFun h 1)
    obtain ⟨k, hkbad, hkinj⟩ := exists_separating_shear_avoiding (S.image points) hb.toFinset
    let x (p : ℝ²) := p 0 + k * p 1
    refine ⟨x, ?_, ?_⟩
    · exact fun p hpS q hqS he => hp (hkinj (mem_image_of_mem points hpS) (mem_image_of_mem points hqS) he)
    have hk : (shearLeadingPolynomial F).eval (k : ℂ) ≠ 0 := fun he =>
      hkbad (hb.mem_toFinset.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (shearLeadingPolynomial_ne_zero hFi.ne_zero)).mpr he)))
    obtain ⟨P, hm, hn, hc, hval⟩ := exists_monic_shear_ordinate F (k : ℂ) hk
    have hn₀ : P.natDegree ≠ 0 := by omega
    intro v
    by_cases hv : v.1 = v.2
    · exact ⟨1, one_ne_zero, by simp, fun u _ h => (h.2.1 hv).elim⟩
    let c := complexPoint v.1
    let e := complexPoint v.2
    let g := witnessPolynomial G (k : ℂ) c e
    let N := eliminateTwo P g
    have hNe : N ≠ 0 := by
      obtain ⟨s, t, hst⟩ := exists_clear_parameters hFi hd hGn (k : ℂ)
        (fun he => hv (complexPoint_injective he)) hm hval
      intro hz
      have he : eval ![s, t] N = 0 := by simp [hz]
      obtain ⟨a, b, ha, hb, hg⟩ := (eval_eliminateTwo_eq_zero_iff hm hn₀ g s t).mp he
      exact hst a b ha hb ((eval_witnessPolynomial G (k : ℂ) c e a b s t).symm ▸ hg)
    have hNd : N.totalDegree ≤ 20 * d ^ 4 := by
      have hi : (2 * d) ^ 2 * (2 * d) ≤ 20 * d ^ 4 := by
        have hd1 : 1 ≤ d := by omega
        calc
          _ = 8 * d ^ 3 := by ring
          _ ≤ 8 * d ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd1 (by omega))
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc
        _ ≤ (2 * d) ^ 2 * g.totalDegree := totalDegree_eliminateTwo_le (hn.le.trans hFd)
          (fun j => (hc j).trans hFd) _
        _ ≤ (2 * d) ^ 2 * (2 * d) := Nat.mul_le_mul_left _
          ((totalDegree_witnessPolynomial_le G (k : ℂ) c e).trans (Nat.mul_le_mul_left _ hGd))
        _ ≤ _ := hi
    obtain ⟨H, hH, hHd, hcover⟩ := H3Campaign.T08.exists_real_cover N hNe
    refine ⟨H, hH, hHd.trans hNd, ?_⟩
    intro u hu huR
    obtain ⟨hu₁, hu₂⟩ := mem_product.mp hu
    obtain ⟨_, _, hc', he', _, r, hrG, _, _, _, _, hr₁, hr₂⟩ := huR
    have hca : area c (complexPoint u.1) (complexPoint r) = 0 := by
      rw [area_reverse]
      exact neg_eq_zero.mpr (area_complex_eq_zero hc' hr₁)
    have heb : area e (complexPoint u.2) (complexPoint r) = 0 := by
      rw [area_reverse]
      exact neg_eq_zero.mpr (area_complex_eq_zero he' hr₂)
    apply hcover (x u.1, x u.2)
    change eval ![(x u.1 : ℂ), (x u.2 : ℂ)] N = 0
    apply (eval_eliminateTwo_eq_zero_iff hm hn₀ g (x u.1 : ℂ) (x u.2 : ℂ)).mpr
    refine ⟨(u.1 1 : ℂ), (u.2 1 : ℂ), (hval _ _).mpr ?_, (hval _ _).mpr ?_, ?_⟩
    · rw [recover_point]
      exact complexify_eval (hz0 _ hu₁)
    · rw [recover_point]
      exact complexify_eval (hz0 _ hu₂)
    · rw [show g = witnessPolynomial G (k : ℂ) c e from rfl, eval_witnessPolynomial,
        recover_point, recover_point]
      obtain ⟨hmx, hmy⟩ := meet_xy_of_area_zero hca heb
      rw [homValue_eq G _ _ hmx hmy, complexify_eval hrG, mul_zero]
  · exact Or.inl ((Erdos101.Hypergraph.card_real_euclidean_trace_le_sq G0 hi0 hFi S hz0).trans
      (Nat.pow_le_pow_left hhi0 _))

end OMA.Erdos101A8

/- Quadratic growth of zero patterns on the square of a real plane curve. -/

namespace OMA.Erdos101A8

noncomputable section

open Finset Finsupp MonomialOrder MvPolynomial
open scoped Classical MonomialOrder

private abbrev Vars := Fin 2 ⊕ Fin 2
private abbrev Poly := MvPolynomial Vars ℝ
private abbrev Plane := MvPolynomial (Fin 2) ℝ

private abbrev varsOrder : LinearOrder Vars :=
  LinearOrder.lift' (finSumFinEquiv (m := 2) (n := 2)) finSumFinEquiv.injective

private def varsDegLex : MonomialOrder Vars :=
  @degLex Vars varsOrder (@Finite.to_wellFoundedGT Vars inferInstance
    varsOrder.toPartialOrder.toPreorder)

private theorem varsDegLex_degree (f : Poly) : (varsDegLex.degree f).degree = f.totalDegree :=
  @degree_degLexDegree Vars ℝ _ f varsOrder
    (@Finite.to_wellFoundedGT Vars inferInstance varsOrder.toPartialOrder.toPreorder)

private theorem varsDegLex_mono {f g : Poly}
    (h : varsDegLex.degree f ≼[varsDegLex] varsDegLex.degree g) :
    f.totalDegree ≤ g.totalDegree :=
  @degLex_totalDegree_monotone Vars ℝ _ f g varsOrder
    (@Finite.to_wellFoundedGT Vars inferInstance varsOrder.toPartialOrder.toPreorder) h

private def block (side : Bool) : Fin 2 → Vars :=
  if side then Sum.inr else Sum.inl

private theorem block_injective (side : Bool) : Function.Injective (block side) := by
  cases side
  · exact Sum.inl_injective
  · exact Sum.inr_injective

private theorem notMem_block_range (side : Bool) (j : Fin 2) :
    block (!side) j ∉ Set.range (block side) := by
  cases side <;> simp [block]

private theorem leading_outside (side : Bool) {G : Plane} (hG : G ≠ 0) (j : Fin 2) :
    varsDegLex.degree (rename (block side) G) (block (!side) j) = 0 := by
  have hne : rename (block side) G ≠ 0 := fun hz =>
    hG (rename_injective _ (block_injective side) (hz.trans (map_zero _).symm))
  have hm := varsDegLex.degree_mem_support hne
  rw [support_rename_of_injective (block_injective side)] at hm
  obtain ⟨m, _, he⟩ := mem_image.mp hm
  rw [← he]
  exact Finsupp.mapDomain_of_notMem_range m _ (notMem_block_range side j)

private theorem div_remainder_on_square {β : Type*} (point : β → Vars → ℝ)
    (G : Plane) (hG : G ≠ 0)
    (hGx : ∀ q : β, eval (point q ∘ Sum.inl) G = 0)
    (hGy : ∀ q : β, eval (point q ∘ Sum.inr) G = 0) (f : Poly) :
    ∃ r : Poly, r.totalDegree ≤ f.totalDegree ∧ (∀ q, eval (point q) f = eval (point q) r) ∧
      ∀ m ∈ r.support, (∃ i : Fin 2, m (Sum.inl i) < G.totalDegree) ∧
        (∃ j : Fin 2, m (Sum.inr j) < G.totalDegree) := by
  let D (side : Bool) := rename (block side) G
  have hne (side : Bool) : D side ≠ 0 := fun hz =>
    hG (rename_injective _ (block_injective side) (hz.trans (map_zero _).symm))
  obtain ⟨g, r, hre, hdeg, hs⟩ := varsDegLex.div (b := D)
    (fun side => isUnit_iff_ne_zero.mpr (varsDegLex.leadingCoeff_ne_zero_iff.mpr (hne side))) f
  have hDr : (Finsupp.linearCombination Poly D g).totalDegree ≤ f.totalDegree := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply totalDegree_finsetSum_le
    intro side _
    rw [smul_eq_mul, mul_comm]
    exact varsDegLex_mono (hdeg side)
  have hr : r.totalDegree ≤ f.totalDegree := by
    have hr' : r = f - Finsupp.linearCombination Poly D g := by
      rw [hre]
      ring
    exact hr' ▸ (totalDegree_sub ..).trans (max_le le_rfl hDr)
  refine ⟨r, hr, fun q => ?_, fun m hm => ?_⟩
  · have hzero (side : Bool) : eval (point q) (D side) = 0 := by
      rw [show D side = rename (block side) G from rfl, eval_rename]
      cases side
      · exact hGx q
      · exact hGy q
    rw [hre, map_add, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp [smul_eq_mul, hzero]
  · have hsmall (side : Bool) : ∃ i, m (block side i) < G.totalDegree := by
      have hn := hs m hm side
      rw [Finsupp.le_def] at hn
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hi_bound : varsDegLex.degree (D side) i ≤ G.totalDegree := by
        calc
          _ ≤ (varsDegLex.degree (D side)).degree := Finsupp.le_degree _ _
          _ = (D side).totalDegree := varsDegLex_degree _
          _ ≤ G.totalDegree := totalDegree_rename_le _ _
      have hother (j : Fin 2) : i ≠ block (!side) j := by
        rintro rfl
        rw [show D side = rename (block side) G from rfl, leading_outside side hG] at hi
        omega
      cases side <;> cases i with
      | inl i =>
        first | exact ⟨i, hi.trans_le hi_bound⟩ | exact (hother i rfl).elim
      | inr i =>
        first | exact ⟨i, hi.trans_le hi_bound⟩ | exact (hother i rfl).elim
    exact ⟨hsmall false, hsmall true⟩

private abbrev Bin (d n : ℕ) := Fin 2 × Fin d × Fin (n + 1)

private def exponents {d n : ℕ} (v : Bin d n) (i : Fin 2) : ℕ :=
  if i = v.1 then v.2.1.val else v.2.2.val

private noncomputable def monomials (d n : ℕ) : Finset (Vars →₀ ℕ) :=
  univ.image fun v : Bin d n × Bin d n =>
    Finsupp.equivFunOnFinite.symm (Sum.elim (exponents v.1) (exponents v.2))

private theorem card_monomials (d n : ℕ) : (monomials d n).card ≤ 4 * d ^ 2 * (n + 1) ^ 2 := by
  refine card_image_le.trans ?_
  rw [card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  rfl

private theorem mem_monomials {d n : ℕ} {m : Vars →₀ ℕ} (h : m.degree ≤ n)
    (hl : ∃ i : Fin 2, m (Sum.inl i) < d) (hr : ∃ j : Fin 2, m (Sum.inr j) < d) :
    m ∈ monomials d n := by
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  have hb (v : Vars) : m v < n + 1 := Nat.lt_succ_of_le ((Finsupp.le_degree v m).trans h)
  let L : Bin d n := (i, ⟨m (Sum.inl i), hi⟩,
    ⟨m (Sum.inl (1 - i)), hb (Sum.inl (1 - i))⟩)
  let R : Bin d n := (j, ⟨m (Sum.inr j), hj⟩,
    ⟨m (Sum.inr (1 - j)), hb (Sum.inr (1 - j))⟩)
  refine mem_image.mpr ⟨(L, R), mem_univ _, ?_⟩
  ext v
  cases v with
  | inl k =>
    change exponents L k = m (Sum.inl k)
    fin_cases i <;> fin_cases k <;> rfl
  | inr k =>
    change exponents R k = m (Sum.inr k)
    fin_cases j <;> fin_cases k <;> rfl

private theorem exists_eval_span {β : Type*} [Finite β] (p : β → Vars → ℝ)
    (G : Plane) (hG : G ≠ 0)
    (hGx : ∀ q : β, eval (p q ∘ Sum.inl) G = 0)
    (hGy : ∀ q : β, eval (p q ∘ Sum.inr) G = 0) (n : ℕ) :
    ∃ W : Submodule ℝ (β → ℝ), Module.finrank ℝ W ≤ 4 * G.totalDegree ^ 2 * (n + 1) ^ 2 ∧
      ∀ f : Poly, f.totalDegree ≤ n → (fun q => eval (p q) f) ∈ W := by
  let mon (m : Vars →₀ ℕ) : β → ℝ := fun q => eval (p q) (monomial m 1)
  let S := (monomials G.totalDegree n).image mon
  let W := Submodule.span ℝ (S : Set (β → ℝ))
  refine ⟨W, (finrank_span_finset_le_card S).trans (card_image_le.trans (card_monomials _ _)), ?_⟩
  intro f hf
  obtain ⟨r, hr, he, hmem⟩ := div_remainder_on_square p G hG hGx hGy f
  have heq : (fun q => eval (p q) f) = ∑ m ∈ r.support, r.coeff m • mon m := by
    funext q
    rw [he]
    conv_lhs => rw [r.as_sum, map_sum]
    simp [mon, eval_monomial]
  rw [heq]
  apply Submodule.sum_mem W
  intro m hm
  apply Submodule.smul_mem W _ (Submodule.subset_span ?_)
  have hdeg : m.degree ≤ n := (le_totalDegree hm).trans (hr.trans hf)
  exact mem_image_of_mem _ (mem_monomials hdeg (hmem _ hm).1 (hmem _ hm).2)

/-- A polynomial zero pattern is determined by the set of tests that are nonzero.
The product of the corresponding tests vanishes at every pattern that omits one. -/
def nonzeroPattern {β : Type*} (p : β → Vars → ℝ) (T : Finset Poly) (q : β) : Finset Poly :=
  T.filter fun f => eval (p q) f ≠ 0

theorem card_nonzero_patterns_le {β : Type*} [Fintype β] (p : β → Vars → ℝ)
    (G : Plane) (hG : G ≠ 0)
    (hGx : ∀ q : β, eval (p q ∘ Sum.inl) G = 0)
    (hGy : ∀ q : β, eval (p q ∘ Sum.inr) G = 0)
    (T : Finset Poly) (L : ℕ) (hT : ∀ f ∈ T, f.totalDegree ≤ L) :
    (univ.image (nonzeroPattern p T)).card ≤ 4 * G.totalDegree ^ 2 * (L * T.card + 1) ^ 2 := by
  let U := univ.image (nonzeroPattern p T)
  have hrep (j : U) : ∃ q : β, nonzeroPattern p T q = j.val := by
    obtain ⟨q, _, hq⟩ := mem_image.mp j.property
    exact ⟨q, hq⟩
  choose rep hrep using hrep
  let f (j : U) : Poly := ∏ t ∈ j.val, t
  let v (j : U) : β → ℝ := fun q => eval (p q) (f j)
  have hsub (j : U) : j.val ⊆ T := by
    rw [← hrep j]
    exact filter_subset ..
  have htri (i j : U) : v i (rep j) ≠ 0 ↔ i.val ⊆ j.val := by
    change eval (p (rep j)) (∏ t ∈ i.val, t) ≠ 0 ↔ _
    rw [map_prod, Finset.prod_ne_zero_iff, ← hrep j]
    simp only [nonzeroPattern, subset_iff, mem_filter]
    exact ⟨fun h t ht => ⟨hsub i ht, h t ht⟩, fun h t ht => (h ht).2⟩
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_iff.mpr
    intro a ha
    by_contra ha'
    obtain ⟨j, hj, hmin⟩ := a.support.exists_min_image (fun j => j.val.card)
      (Finsupp.support_nonempty_iff.mpr ha')
    have h := congrFun ha (rep j)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h
    rw [sum_eq_single_of_mem j hj] at h
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hj) ((htri j j).mpr Subset.rfl)) h
    · intro i hi hij
      have hz : v i (rep j) = 0 := by
        by_contra he
        have hc := (htri i j).mp he
        exact hij (Subtype.ext (eq_of_subset_of_card_le hc (hmin i hi)))
      rw [hz, mul_zero]
  obtain ⟨W, hW, hw⟩ := exists_eval_span p G hG hGx hGy (L * T.card)
  have hdeg (j : U) : (f j).totalDegree ≤ L * T.card := by
    calc
      _ ≤ ∑ t ∈ j.val, t.totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _t ∈ j.val, L := sum_le_sum (fun _ ht => hT _ (hsub j ht))
      _ ≤ L * T.card := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left L (card_le_card (hsub j))
  have hlin : LinearIndependent ℝ (fun j : U => (⟨v j, hw (f j) (hdeg j)⟩ : W)) :=
    hv.of_comp W.subtype
  exact (Fintype.card_coe U ▸ hlin.fintype_card_le_finrank).trans hW

end

end OMA.Erdos101A8

/- The weighted one-inclusion bound for traces on a finite set. -/

namespace OMA.Erdos101A8.Packing

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def shatters (ground : Finset α) (w : Finset α → ℕ) (S : Finset α) : Prop :=
  ∀ T ⊆ S, ∃ C ⊆ ground, 0 < w C ∧ S ∩ C = T

def mass (ground : Finset α) (w : Finset α → ℕ) : ℕ :=
  ∑ A ∈ ground.powerset, w A

def weight (ground : Finset α) (w : Finset α → ℕ) : ℕ :=
  ∑ x ∈ ground, ∑ A ∈ (ground.erase x).powerset, min (w A) (w (insert x A))

private theorem min_add_min_le (a b c d : ℕ) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  omega

private theorem split_weight {x : α} {S : Finset α} (hx : x ∉ S) (w : Finset α → ℕ) :
    weight (insert x S) w =
      mass S (fun T => min (w T) (w (insert x T))) +
        (weight S w + weight S (fun T => w (insert x T))) := by
  unfold weight
  rw [sum_insert hx, erase_insert hx]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  have hxs : x ∉ S.erase y := fun h => hx (mem_of_mem_erase h)
  rw [erase_insert_of_ne hyx.symm, sum_powerset_insert hxs]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  rw [insert_comm y x]

private theorem weight_sort_le (S : Finset α) (a b : Finset α → ℕ) :
    weight S a + weight S b ≤ weight S (fun C => max (a C) (b C)) +
      weight S (fun C => min (a C) (b C)) := by
  unfold weight
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun T _ => min_add_min_le (a T) (b T) (a (insert x T)) (b (insert x T)))

private theorem inter_insert_of_not_mem {x : α} {S T : Finset α} (hx : x ∉ S) :
    S ∩ insert x T = S ∩ T := by
  ext y
  by_cases hy : y ∈ S
  · have hyx : y ≠ x := fun he => hx (he ▸ hy)
    simp [hy, hyx]
  · simp [hy]

private theorem shatters_max {S U : Finset α} {x : α} (hx : x ∉ S) (hU : U ⊆ S)
    {w : Finset α → ℕ} (h : shatters S (fun C => max (w C) (w (insert x C))) U) :
    shatters (insert x S) w U := by
  intro T hT
  obtain ⟨C, hC, hc, he⟩ := h T hT
  change 0 < max (w C) (w (insert x C)) at hc
  by_cases h₁ : 0 < w C
  · exact ⟨C, hC.trans (subset_insert _ _), h₁, he⟩
  · have h₂ : 0 < w (insert x C) := by omega
    exact ⟨insert x C, insert_subset_insert _ hC, h₂,
      (inter_insert_of_not_mem (fun ht => hx (hU ht))).trans he⟩

private theorem shatters_min {S U : Finset α} {x : α} (hx : x ∉ S) (hU : U ⊆ S)
    {w : Finset α → ℕ} (h : shatters S (fun C => min (w C) (w (insert x C))) U) :
    shatters (insert x S) w (insert x U) := by
  intro T hT
  have hxU : x ∉ U := fun he => hx (hU he)
  have hTu : T.erase x ⊆ U := by
    intro y hy
    exact (mem_insert.mp (hT (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
  obtain ⟨C, hC, hw, he⟩ := h (T.erase x) hTu
  change 0 < min (w C) (w (insert x C)) at hw
  have hxC : x ∉ C := fun he => hx (hC he)
  by_cases hxT : x ∈ T
  · have h₁ : 0 < w (insert x C) := by omega
    refine ⟨insert x C, insert_subset_insert _ hC, h₁, ?_⟩
    rw [← insert_inter_distrib, he, insert_erase hxT]
  · have h₀ : 0 < w C := by omega
    refine ⟨C, hC.trans (subset_insert _ _), h₀, ?_⟩
    rw [inter_comm, inter_insert_of_not_mem hxC, inter_comm, he, erase_eq_of_notMem hxT]

/-- A VC dimension bound controls the weighted edges by dimension times total mass. -/
theorem weight_le_of_shatter_bound (S : Finset α) (w : Finset α → ℕ) (d : ℕ)
    (h : ∀ T ⊆ S, shatters S w T → T.card ≤ d) : weight S w ≤ d * mass S w := by
  induction S using Finset.induction_on generalizing w d with
  | empty => simp [weight]
  | insert x S hx ih =>
    let lo (C : Finset α) := min (w C) (w (insert x C))
    let hi (C : Finset α) := max (w C) (w (insert x C))
    have hhi (T : Finset α) (hT : T ⊆ S) (hs : shatters S hi T) : T.card ≤ d :=
      h T (hT.trans (subset_insert _ _)) (shatters_max hx hT hs)
    have hlo (T : Finset α) (hT : T ⊆ S) (hs : shatters S lo T) : T.card + 1 ≤ d := by
      rw [← card_insert_of_notMem (fun hmem => hx (hT hmem))]
      exact h _ (insert_subset_insert _ hT) (shatters_min hx hT hs)
    have hm : mass (insert x S) w = mass S hi + mass S lo := by
      unfold mass
      rw [sum_powerset_insert hx, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun C _ => by dsimp [lo, hi]; omega)
    have hsum :
        mass S lo + (d * mass S hi + (d - 1) * mass S lo) = d * mass (insert x S) w := by
      rw [hm]
      by_cases hd : d = 0
      · have hz : mass S lo = 0 := by
          apply sum_eq_zero
          intro C hC
          by_contra hne
          have he : shatters S lo ∅ := by
            intro T hT
            refine ⟨C, mem_powerset.mp hC, Nat.pos_of_ne_zero hne, ?_⟩
            have hnil : T = ∅ := subset_empty.mp hT
            simp [hnil]
          have hh := hlo ∅ (empty_subset _) he
          simp [hd] at hh
        simp [hd, hz]
      · have he : (d - 1) + 1 = d := by omega
        calc
          _ = d * mass S hi + ((d - 1) + 1) * mass S lo := by ring
          _ = _ := by rw [he, mul_add]
    rw [split_weight hx]
    calc
      _ ≤ mass S lo + (weight S hi + weight S lo) := by
        exact Nat.add_le_add_left (weight_sort_le S w (fun T => w (insert x T))) _
      _ ≤ mass S lo + (d * mass S hi + (d - 1) * mass S lo) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add (ih _ _ hhi) (ih _ _ fun T hT hs => by
            have ht := hlo T hT hs
            omega)) _
      _ = _ := hsum

end OMA.Erdos101A8.Packing

/- Sampling a separated family without replacement. -/

namespace OMA.Erdos101A8.Packing

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def trace (R : α → β → Prop) (P : Finset α) (v : β) : Finset α :=
  P.filter fun a => R a v

noncomputable def distance (R : α → β → Prop) (P : Finset α) (v w : β) : ℕ :=
  (P.filter fun a => ¬ (R a v ↔ R a w)).card

noncomputable def frequency (R : α → β → Prop) (Q : Finset β) (S T : Finset α) : ℕ :=
  (Q.filter fun v => trace R S v = T).card

noncomputable def split (R : α → β → Prop) (Q : Finset β) (S : Finset α) (x : α) : ℕ :=
  ∑ T ∈ S.powerset,
    min (frequency R Q (insert x S) T) (frequency R Q (insert x S) (insert x T))

omit [DecidableEq β] in
private theorem mass_frequency (R : α → β → Prop) (Q : Finset β) (S : Finset α) :
    mass S (frequency R Q S) = Q.card := by
  exact (card_eq_sum_card_fiberwise (f := trace R S)
    (s := Q) (t := S.powerset) (fun _ _ => mem_powerset.mpr (filter_subset ..))).symm

omit [DecidableEq β] in
private theorem trace_inter (R : α → β → Prop) {S T : Finset α} (h : T ⊆ S) (v : β) :
    T ∩ trace R S v = trace R T v := by
  ext x
  simp only [trace, mem_inter, mem_filter]
  exact ⟨fun hh => ⟨hh.1, hh.2.2⟩, fun hh => ⟨hh.1, h hh.1, hh.2⟩⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem trace_agree {R : α → β → Prop} {S : Finset α} {x : α} (hx : x ∈ S)
    {v w : β} (he : trace R S v = trace R S w) : R x v ↔ R x w := by
  have h (z : β) : R x z ↔ x ∈ trace R S z :=
    ⟨fun hz => mem_filter.mpr ⟨hx, hz⟩, fun hz => (mem_filter.mp hz).2⟩
  rw [h v, h w, he]

private theorem cube_le_two_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    have h₁ : 10 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
    have h₂ : 10 * n ≤ n * n := Nat.mul_le_mul_right _ hn
    nlinarith

omit [DecidableEq β] in
private theorem frequency_shatter_bound {R : α → β → Prop} {P S : Finset α} {Q : Finset β}
    {C : ℕ} (hS : S ⊆ P)
    (htrace : ∀ T ⊆ P, (Q.image (trace R T)).card ≤ C * (T.card + 1) ^ 2) :
    ∀ T ⊆ S, shatters S (frequency R Q S) T → T.card ≤ max 10 (4 * C) := by
  intro T hT hs
  have hcard : 2 ^ T.card ≤ (Q.image (trace R T)).card := by
    rw [← card_powerset]
    apply card_le_card
    intro U hU
    obtain ⟨V, hV, hfreq, he⟩ := hs U (mem_powerset.mp hU)
    obtain ⟨v, hv⟩ := card_pos.mp hfreq
    obtain ⟨hvQ, hr⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨v, hvQ, (trace_inter R hT v).symm.trans (hr ▸ he)⟩
  by_contra! hn
  have hbound := hcard.trans (htrace T (hT.trans hS))
  have hc := cube_le_two_pow T.card ((le_max_left _ _).trans hn.le)
  have hnC : 4 * C < T.card := (le_max_right _ _).trans_lt hn
  have hn₁ : 1 ≤ T.card := by omega
  have hsq : (T.card + 1) ^ 2 ≤ (2 * T.card) ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  have hcontr : C * (T.card + 1) ^ 2 < T.card ^ 3 := by
    calc
      _ ≤ C * (2 * T.card) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = (4 * C) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right hnC (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge (hc.trans hbound)) hcontr

private theorem insert_samples_sum (P : Finset α) (k : ℕ) (f : Finset α → α → ℕ) :
    (∑ S ∈ P.powersetCard k, ∑ x ∈ P \ S, f S x) =
      ∑ T ∈ P.powersetCard (k + 1), ∑ x ∈ T, f (T.erase x) x := by
  rw [sum_sigma', sum_sigma']
  let add (a : (S : Finset α) × α) : (S : Finset α) × α := ⟨insert a.2 a.1, a.2⟩
  refine sum_bij (fun a _ => add a) (fun a ha => ?_) (fun a ha b hb he => ?_)
    (fun b hb => ?_) (fun a ha => ?_)
  · obtain ⟨hS, hx⟩ := mem_sigma.mp ha
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    obtain ⟨hP, hnot⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hP hs, by rw [card_insert_of_notMem hnot, hc]⟩, mem_insert_self _ _⟩
  · obtain ⟨_, ha⟩ := mem_sigma.mp ha
    obtain ⟨_, hb⟩ := mem_sigma.mp hb
    have hx : a.2 = b.2 :=
      show (add a).2 = (add b).2 from congrArg (fun C : (S : Finset α) × α => C.2) he
    have hS := congrArg Sigma.fst he
    change insert a.2 a.1 = insert b.2 b.1 at hS
    have hEq := congrArg (fun S : Finset α => S.erase a.2) hS
    rw [← hx, erase_insert (mem_sdiff.mp ha).2, erase_insert (hx.symm ▸ (mem_sdiff.mp hb).2)] at hEq
    cases a
    cases b
    cases hx
    cases hEq
    rfl
  · obtain ⟨hT, hx⟩ := mem_sigma.mp hb
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    refine ⟨⟨b.1.erase b.2, b.2⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hs, by simp [card_erase_of_mem hx, hc]⟩,
      mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩, ?_⟩
    change Sigma.mk (insert b.2 (b.1.erase b.2)) b.2 = b
    rw [insert_erase hx]
  · simp only [add]
    rw [erase_insert (mem_sdiff.mp (mem_sigma.mp ha).2).2]

omit [DecidableEq β] in
private theorem split_sum_eq_weight (P : Finset α) (R : α → β → Prop) (Q : Finset β) (k : ℕ) :
    (∑ S ∈ P.powersetCard k, ∑ x ∈ P \ S, split R Q S x) =
      ∑ T ∈ P.powersetCard (k + 1), weight T (frequency R Q T) := by
  rw [insert_samples_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun x hx => ?_
  simp only [split, insert_erase hx]

omit [DecidableEq β] in
private theorem frequency_split {R : α → β → Prop} {Q : Finset β} {S T : Finset α}
    {x : α} (hx : x ∉ S) (hT : T ⊆ S) :
    let C := Q.filter (fun v => trace R S v = T)
    frequency R Q (insert x S) T = (C.filter fun v => ¬ R x v).card ∧
      frequency R Q (insert x S) (insert x T) = (C.filter fun v => R x v).card := by
  have htr (v : β) : x ∉ trace R S v := fun h => hx (mem_filter.mp h).1
  have hxT : x ∉ T := fun h => hx (hT h)
  have expand (v : β) : trace R (insert x S) v =
      if R x v then insert x (trace R S v) else trace R S v := by
    simp [trace, filter_insert]
  constructor <;> unfold frequency <;> congr 1 <;> ext v <;> simp only [mem_filter, expand]
  · by_cases hv : R x v
    · have hne : insert x (trace R S v) ≠ T := fun h => hxT (h ▸ mem_insert_self _ _)
      simp [hv, hne]
    · simp [hv]
  · by_cases hv : R x v
    · have hinj : insert x (trace R S v) = insert x T ↔ trace R S v = T := by
        refine ⟨fun h => ?_, fun h => congrArg (insert x) h⟩
        simpa only [erase_insert (htr v), erase_insert hxT] using
          congrArg (fun U : Finset α => U.erase x) h
      simp [hv, hinj]
    · have hne : trace R S v ≠ insert x T := fun h => htr v (h.symm ▸ mem_insert_self _ _)
      simp [hv, hne]

omit [DecidableEq α] [DecidableEq β] in
private theorem sum_distance (R : α → β → Prop) (X : Finset α) (C : Finset β) :
    (∑ v ∈ C, ∑ w ∈ C, distance R X v w) =
      2 * ∑ x ∈ X, (C.filter fun v => R x v).card * (C.filter fun v => ¬ R x v).card := by
  have he (v w : β) : distance R X v w = ∑ x ∈ X, if ¬ (R x v ↔ R x w) then 1 else 0 := by
    rw [← sum_filter]
    simp [distance]
  simp_rw [he]
  simp_rw [show ∀ v : β,
    (∑ w ∈ C, ∑ x ∈ X, if ¬ (R x v ↔ R x w) then 1 else 0) =
      ∑ x ∈ X, ∑ w ∈ C, if ¬ (R x v ↔ R x w) then 1 else 0 from fun _ => sum_comm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hv (v : β) :
      (∑ w ∈ C, if ¬ (R x v ↔ R x w) then 1 else 0) =
        if R x v then (C.filter fun w => ¬ R x w).card else (C.filter fun w => R x w).card := by
    by_cases hv : R x v
    · simp only [hv, true_iff, if_true, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    · simp only [hv, false_iff, not_not, if_false, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  simp_rw [hv]
  rw [sum_ite]
  simp [two_mul, Nat.mul_comm]

omit [DecidableEq α] in
private theorem class_loss {R : α → β → Prop} {C : Finset β} {X : Finset α} {δ : ℕ}
    (h : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → δ ≤ distance R X v w) :
    δ * C.card ≤ (if 0 < C.card then δ else 0) +
      2 * ∑ x ∈ X, min (C.filter fun v => ¬ R x v).card (C.filter fun v => R x v).card := by
  by_cases hc : 0 < C.card
  · let A := ∑ x ∈ X, min (C.filter fun v => ¬ R x v).card (C.filter fun v => R x v).card
    have hlower : C.card * (δ * (C.card - 1)) ≤ ∑ v ∈ C, ∑ w ∈ C, distance R X v w := by
      calc
        _ = ∑ _v ∈ C, δ * (C.card - 1) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro v hv
          calc
            _ = ∑ _w ∈ C.erase v, δ := by simp [card_erase_of_mem hv, Nat.mul_comm]
            _ ≤ ∑ w ∈ C.erase v, distance R X v w := sum_le_sum fun w hw =>
              h v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
            _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
    have hupper : (∑ v ∈ C, ∑ w ∈ C, distance R X v w) ≤ C.card * (2 * A) := by
      rw [sum_distance, mul_left_comm]
      apply Nat.mul_le_mul_left
      rw [show A = _ from rfl, mul_sum]
      apply sum_le_sum
      intro x _
      have hp := card_filter_le (s := C) (p := fun v => R x v)
      have hm := card_filter_le (s := C) (p := fun v => ¬ R x v)
      rcases le_total (C.filter fun v => ¬ R x v).card (C.filter fun v => R x v).card with hh | hh
      · rw [min_eq_left hh]
        exact Nat.mul_le_mul_right _ hp
      · rw [min_eq_right hh, mul_comm]
        exact Nat.mul_le_mul_right _ hm
    have hh : δ * (C.card - 1) ≤ 2 * A := Nat.le_of_mul_le_mul_left
      (hlower.trans hupper) hc
    rw [if_pos hc]
    change δ * C.card ≤ δ + 2 * A
    calc
      _ = δ + δ * (C.card - 1) := by
        have hcard : 1 + (C.card - 1) = C.card := by omega
        calc
          _ = δ * (1 + (C.card - 1)) := congrArg (δ * ·) hcard.symm
          _ = _ := by ring
      _ ≤ _ := Nat.add_le_add_left hh _
  · simp [Nat.eq_zero_of_not_pos hc]

private theorem sample_loss {R : α → β → Prop} {P S : Finset α} {Q : Finset β} {δ : ℕ}
    (hsep : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → δ ≤ distance R P v w) :
    δ * Q.card ≤ δ * (Q.image (trace R S)).card +
      2 * ∑ x ∈ P \ S, split R Q S x := by
  have heq : S.powerset.filter (fun T => 0 < frequency R Q S T) = Q.image (trace R S) := by
    ext T
    constructor
    · intro h
      obtain ⟨v, hv⟩ := card_pos.mp (mem_filter.mp h).2
      exact mem_image.mpr ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩⟩
  have hsum : (∑ T ∈ S.powerset, if 0 < frequency R Q S T then δ else 0) =
      δ * (Q.image (trace R S)).card := by
    rw [← sum_filter, heq]
    simp [Nat.mul_comm]
  have hlocal (T : Finset α) (hT : T ∈ S.powerset) :
      δ * frequency R Q S T ≤ (if 0 < frequency R Q S T then δ else 0) +
        2 * ∑ x ∈ P \ S,
          min (frequency R Q (insert x S) T) (frequency R Q (insert x S) (insert x T)) := by
    let C := Q.filter fun v => trace R S v = T
    have hdist (v : β) (hv : v ∈ C) (w : β) (hw : w ∈ C) (hne : v ≠ w) :
        δ ≤ distance R (P \ S) v w := by
      obtain ⟨hvQ, hvT⟩ := mem_filter.mp hv
      obtain ⟨hwQ, hwT⟩ := mem_filter.mp hw
      have hEq : distance R (P \ S) v w = distance R P v w := by
        unfold distance
        congr 1
        ext x
        simp only [mem_filter, mem_sdiff]
        refine ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, ?_⟩, hh.2⟩⟩
        intro hx
        apply hh.2
        exact trace_agree hx (hvT.trans hwT.symm)
      rw [hEq]
      exact hsep v hvQ w hwQ hne
    refine (class_loss hdist).trans (le_of_eq ?_)
    congr 2
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ha, hb⟩ := frequency_split (R := R) (Q := Q) (mem_sdiff.mp hx).2
      (mem_powerset.mp hT)
    rw [ha, hb]
  have h := sum_le_sum hlocal
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, sum_comm] at h
  change δ * mass S (frequency R Q S) ≤ _ at h
  rw [mass_frequency] at h
  exact h

/-- A packing bound for indexed traces with quadratic growth. Separation forces the
full traces to be distinct, so the same estimate also covers a sample of the entire ground. -/
theorem separated_card_mul_sq_le (P : Finset α) (Q : Finset β) (R : α → β → Prop)
    (C δ : ℕ) (hδ : 0 < δ) (hδP : δ ≤ P.card)
    (htrace : ∀ S ⊆ P, (Q.image (trace R S)).card ≤ C * (S.card + 1) ^ 2)
    (hsep : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → δ ≤ distance R P v w) :
    Q.card * δ ^ 2 ≤ 2 * C * (4 * max 10 (4 * C) + 2) ^ 2 * P.card ^ 2 := by
  let d := max 10 (4 * C)
  let k := 4 * d * P.card / δ
  have hk : 4 * d * P.card ≤ (k + 1) * δ := by
    exact (Nat.div_lt_iff_lt_mul hδ).mp (Nat.lt_succ_self k) |>.le
  have hk' : (k + 2) * δ ≤ (4 * d + 2) * P.card := by
    calc
      _ = k * δ + 2 * δ := by ring
      _ ≤ 4 * d * P.card + 2 * P.card :=
        Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ hδP)
      _ = _ := by ring
  have hQ : Q.card ≤ 2 * C * (k + 2) ^ 2 := by
    by_cases hs : k + 1 ≤ P.card
    · let N := (P.powersetCard k).card
      let J := (P.powersetCard (k + 1)).card
      let L := C * (k + 1) ^ 2
      have hN : 0 < N := by rw [show N = P.card.choose k from card_powersetCard _ _]; exact Nat.choose_pos (by omega)
      have hchoose : (k + 1) * J = (P.card - k) * N := by
        simp only [N, J, card_powersetCard]
        simpa only [mul_comm] using Nat.choose_succ_right_eq P.card k
      have hloss :
          N * (δ * Q.card) ≤ N * (δ * L) +
            2 * ∑ S ∈ P.powersetCard k, ∑ x ∈ P \ S, split R Q S x := by
        calc
          _ = ∑ _S ∈ P.powersetCard k, δ * Q.card := by simp [N]
          _ ≤ ∑ S ∈ P.powersetCard k,
              (δ * L + 2 * ∑ x ∈ P \ S, split R Q S x) := by
            apply sum_le_sum
            intro S hS
            obtain ⟨hSP, hSk⟩ := mem_powersetCard.mp hS
            have hh : (Q.image (trace R S)).card ≤ L := by simpa only [L, hSk] using htrace S hSP
            exact (sample_loss hsep).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _)
          _ = _ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.mul_sum]
            rfl
      rw [split_sum_eq_weight] at hloss
      have hw : (∑ T ∈ P.powersetCard (k + 1), weight T (frequency R Q T)) ≤
          J * (d * Q.card) := by
        calc
          _ ≤ ∑ _T ∈ P.powersetCard (k + 1), d * Q.card := by
            apply sum_le_sum
            intro T hT
            rw [← mass_frequency R Q T]
            exact weight_le_of_shatter_bound T _ d
              (frequency_shatter_bound (mem_powersetCard.mp hT).1 htrace)
          _ = _ := by simp [J]
      have hcomb := hloss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hw) _)
      have hscaled :
          N * ((k + 1) * δ * Q.card) ≤
            N * ((k + 1) * δ * L + (2 * d * P.card) * Q.card) := by
        calc
          _ = (k + 1) * (N * (δ * Q.card)) := by ring
          _ ≤ (k + 1) * (N * (δ * L) + 2 * (J * (d * Q.card))) :=
            Nat.mul_le_mul_left _ hcomb
          _ = N * ((k + 1) * δ * L) + 2 * ((k + 1) * J) * (d * Q.card) := by ring
          _ = N * ((k + 1) * δ * L) + 2 * ((P.card - k) * N) * (d * Q.card) := by rw [hchoose]
          _ ≤ N * ((k + 1) * δ * L) + 2 * (P.card * N) * (d * Q.card) := by
            gcongr
            exact Nat.sub_le _ _
          _ = _ := by ring
      have hbase := Nat.le_of_mul_le_mul_left hscaled hN
      have hh : ((k + 1) * δ) * Q.card ≤ ((k + 1) * δ) * (2 * L) := by
        have he : 2 * ((2 * d * P.card) * Q.card) ≤ ((k + 1) * δ) * Q.card := by
          calc
            _ = (4 * d * P.card) * Q.card := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hk
        nlinarith
      have hq := Nat.le_of_mul_le_mul_left hh (show 0 < (k + 1) * δ by positivity)
      exact hq.trans (by
        simpa only [L, mul_assoc] using Nat.mul_le_mul_left (2 * C)
          (Nat.pow_le_pow_left (show k + 1 ≤ k + 2 by omega) 2))
    · have hi : Set.InjOn (trace R P) (Q : Set β) := by
        intro v hv w hw he
        by_contra hne
        have hr := hsep v hv w hw hne
        have hz : distance R P v w = 0 := by
          unfold distance
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxP, hn⟩ := mem_filter.mp hx
          apply hn
          exact trace_agree hxP he
        omega
      have he := htrace P Subset.rfl
      rw [card_image_of_injOn hi] at he
      exact he.trans (by gcongr <;> omega)
  calc
    _ ≤ (2 * C * (k + 2) ^ 2) * δ ^ 2 := Nat.mul_le_mul_right _ hQ
    _ = 2 * C * ((k + 2) * δ) ^ 2 := by ring
    _ ≤ 2 * C * ((4 * d + 2) * P.card) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' _)
    _ = _ := by dsimp [d]; ring

end OMA.Erdos101A8.Packing

/- Convert quadratic trace growth and biclique exclusion into a local incidence bound. -/

namespace OMA.Erdos101A8.Packing

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def BicliqueFree (R : α → β → Prop) (P : Finset α) (Q : Finset β) (M : ℕ) : Prop :=
  ∀ P' ⊆ P, ∀ Q' ⊆ Q, P'.card = M + 1 → Q'.card = M + 1 →
    (∀ u ∈ P', ∀ v ∈ Q', R u v) → False

omit [DecidableEq α] [DecidableEq β] in
private theorem distance_comm (R : α → β → Prop) (P : Finset α) (v w : β) :
    distance R P v w = distance R P w v := by
  unfold distance
  congr 1
  ext a
  simp only [mem_filter]
  exact and_congr_right fun _ => not_congr (Iff.comm)

omit [DecidableEq α] [DecidableEq β] in
private theorem distance_self (R : α → β → Prop) (P : Finset α) (v : β) :
    distance R P v v = 0 := by simp [distance]

omit [DecidableEq α] in
private theorem exists_separated_cover (R : α → β → Prop) (P : Finset α) (Q : Finset β)
    {δ : ℕ} (hδ : 0 < δ) :
    ∃ T ⊆ Q,
      (∀ v ∈ T, ∀ w ∈ T, v ≠ w → δ ≤ distance R P v w) ∧
      (∀ q ∈ Q, ∃ v ∈ T, distance R P v q < δ) := by
  let Sep (T : Finset β) := ∀ v ∈ T, ∀ w ∈ T, v ≠ w → δ ≤ distance R P v w
  let valid := Q.powerset.filter Sep
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image valid Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Sep]⟩⟩
  obtain ⟨hTQ, hsep⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hTQ
  refine ⟨T, hsub, hsep, fun q hq => ?_⟩
  by_contra! h
  have hnot : q ∉ T := fun hm => (not_lt_of_ge (h q hm)) (by rwa [distance_self])
  have hi : insert q T ∈ valid := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hsub), ?_⟩
    intro v hv w hw hne
    rcases mem_insert.mp hv with hvq | hvT
    · rcases mem_insert.mp hw with hwq | hwT
      · exact (hne (hvq.trans hwq.symm)).elim
      · rw [hvq, distance_comm R P q w]
        exact h w hwT
    · rcases mem_insert.mp hw with hwq | hwT
      · rw [hwq]
        exact h v hvT
      · exact hsep v hvT w hwT hne
  have hc := hmax (insert q T) hi
  rw [card_insert_of_notMem hnot] at hc
  omega

omit [DecidableEq β] in
private theorem trace_sdiff_le_distance (R : α → β → Prop) (P : Finset α) (v w : β) :
    (trace R P v \ trace R P w).card ≤ distance R P v w := by
  apply card_le_card
  intro x hx
  simp only [trace, mem_sdiff, mem_filter] at hx
  apply mem_filter.mpr
  refine ⟨hx.1.1, fun he => hx.2 ⟨hx.1.1, he.mp hx.1.2⟩⟩

omit [DecidableEq β] in
private theorem close_ball_card_le {R : α → β → Prop} {P : Finset α} {Q : Finset β}
    {M δ : ℕ} (hbic : BicliqueFree R P Q M) {v : β}
    (hdeg : (M + 1) * δ + (M + 1) ≤ (trace R P v).card) :
    (Q.filter (fun w => distance R P v w < δ)).card ≤ M := by
  by_contra! h
  obtain ⟨T, hsub, hc⟩ := exists_subset_card_eq (show M + 1 ≤
    (Q.filter (fun w => distance R P v w < δ)).card by omega)
  let B := T.biUnion (fun w => trace R P v \ trace R P w)
  have hB : B.card ≤ (M + 1) * δ := by
    calc
      _ ≤ ∑ w ∈ T, (trace R P v \ trace R P w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ T, δ := sum_le_sum fun w hw =>
        (trace_sdiff_le_distance R P v w).trans (mem_filter.mp (hsub hw)).2.le
      _ = _ := by simp [hc]
  have hBsub : B ⊆ trace R P v := fun _ h =>
    let ⟨_, _, hs⟩ := mem_biUnion.mp h
    (mem_sdiff.mp hs).1
  let C := trace R P v \ B
  have hC : M + 1 ≤ C.card := by
    rw [show C.card = (trace R P v).card - B.card from card_sdiff_of_subset hBsub]
    omega
  obtain ⟨S, hs, hsC⟩ := exists_subset_card_eq hC
  apply hbic S (hs.trans (sdiff_subset.trans (filter_subset ..))) T
    (hsub.trans (filter_subset ..)) hsC hc
  intro a ha w hw
  obtain ⟨haV, haB⟩ := mem_sdiff.mp (hs ha)
  by_contra hne
  exact haB (mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr
    ⟨haV, fun hm => hne (mem_filter.mp hm).2⟩⟩)

private def packingConstant (C M : ℕ) : ℕ :=
  2 * (M + 1) * (M * (2 * C * (4 * max 10 (4 * C) + 2) ^ 2) + 1)

private theorem exists_small_degree {R : α → β → Prop} {P : Finset α} {Q : Finset β}
    (hQ : Q.Nonempty) {C M : ℕ} (hbic : BicliqueFree R P Q M)
    (htrace : ∀ S ⊆ P, (Q.image (trace R S)).card ≤ C * (S.card + 1) ^ 2) :
    ∃ v ∈ Q, ((trace R P v).card : ℝ) ≤
      (packingConstant C M : ℝ) * ((P.card : ℝ) / Real.sqrt Q.card + 1) := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image Q (fun v => (trace R P v).card) hQ
  let t := (trace R P v).card
  let B := 2 * C * (4 * max 10 (4 * C) + 2)^2
  let A := M * B + 1
  let k := M + 1
  let δ := t / (2 * k)
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hk : 0 < 2 * k := by dsimp [k]; positivity
  have ht : t < 2 * k * (δ + 1) := by
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self δ) |>.trans_eq (Nat.mul_comm _ _)
  have hq : 0 < Real.sqrt (Q.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr hQ)
  have hK : (packingConstant C M : ℝ) = (2 * k : ℕ) * (A : ℕ) := by
    dsimp [packingConstant, A, B, k]
    push_cast
    ring
  have hδbound : (δ : ℝ) ≤ (A : ℝ) * (P.card : ℝ) / Real.sqrt Q.card := by
    by_cases hδ : 0 < δ
    · have hδP : δ ≤ P.card := (Nat.div_le_self _ _).trans (filter_subset _ _ |> card_le_card)
      obtain ⟨T, hTQ, hsep, hcover⟩ := exists_separated_cover R P Q hδ
      have hTC (S : Finset α) (hS : S ⊆ P) :
          (T.image (trace R S)).card ≤ C * (S.card + 1) ^ 2 :=
        (card_le_card (image_mono (trace R S) hTQ)).trans (htrace S hS)
      have hpack := separated_card_mul_sq_le P T R C δ hδ hδP hTC hsep
      let ball (w : β) := Q.filter (fun z => distance R P w z < δ)
      have hballs (w : β) (hw : w ∈ T) : (ball w).card ≤ M := by
        apply close_ball_card_le hbic
        have hm := hmin w (hTQ hw)
        have hmul : δ * (2 * k) ≤ t := Nat.div_mul_le_self _ _
        have h₁ : k ≤ k * δ := Nat.le_mul_of_pos_right _ hδ
        have h₂ : k * δ + k * δ ≤ t := by
          calc
            _ = δ * (2 * k) := by ring
            _ ≤ _ := hmul
        change k * δ + k ≤ (trace R P w).card
        omega
      have hQsub : Q ⊆ T.biUnion ball := fun q hq' => by
        obtain ⟨w, hw, hnear⟩ := hcover q hq'
        exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hq', hnear⟩⟩
      have hsize : Q.card ≤ M * T.card := by
        calc
          _ ≤ (T.biUnion ball).card := card_le_card hQsub
          _ ≤ ∑ w ∈ T, (ball w).card := card_biUnion_le
          _ ≤ ∑ _w ∈ T, M := sum_le_sum hballs
          _ = _ := by simp [Nat.mul_comm]
      have hsqN : Q.card * δ ^ 2 ≤ A ^ 2 * P.card ^ 2 := by
        have hAB : M * B ≤ A ^ 2 := by
          have he : M * B ≤ A := by dsimp [A]; omega
          exact he.trans (by simpa using Nat.pow_le_pow_right hA (show 1 ≤ 2 by omega))
        calc
          _ ≤ (M * T.card) * δ ^ 2 := Nat.mul_le_mul_right _ hsize
          _ = M * (T.card * δ ^ 2) := by ring
          _ ≤ M * (B * P.card ^ 2) := Nat.mul_le_mul_left _ hpack
          _ = (M * B) * P.card ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hAB
      have hsq : (Q.card : ℝ) * (δ : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        exact_mod_cast hsqN
      apply (le_div_iff₀ hq).mpr
      have hs : ((δ : ℝ) * Real.sqrt Q.card) ^ 2 ≤ ((A : ℝ) * P.card) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_comm ((δ : ℝ) ^ 2)]
        exact hsq
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hs
    · simp only [Nat.eq_zero_of_not_pos hδ, Nat.cast_zero]
      positivity
  refine ⟨v, hv, ?_⟩
  change (t : ℝ) ≤ _
  have htR : (t : ℝ) ≤ (2 * k : ℕ) * ((δ : ℝ) + 1) := by exact_mod_cast ht.le
  have h₁ : (2 * k : ℕ) * ((δ : ℝ) + 1) ≤
      ((2 * k : ℕ) : ℝ) * ((A : ℝ) * ((P.card : ℝ) / Real.sqrt Q.card + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    rw [mul_add, mul_one, ← mul_div_assoc]
    exact add_le_add hδbound hA'
  rw [hK]
  push_cast at *
  exact htR.trans (h₁.trans_eq (by ring))

/-- A square-root bound for any indexed bipartite relation with quadratic trace
growth on its left ground set and an excluded biclique. -/
theorem card_incidence_le (C M : ℕ) (R : α → β → Prop) (P : Finset α) (Q : Finset β)
    (hbic : BicliqueFree R P Q M)
    (htrace : ∀ S ⊆ P, (Q.image (trace R S)).card ≤ C * (S.card + 1) ^ 2) :
    (↑(∑ v ∈ Q, (trace R P v).card) : ℝ) ≤
      (2 * packingConstant C M : ℕ) * (P.card * Real.sqrt Q.card + Q.card) := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases he : Q = ∅
    · simp [he]
    have hQ := nonempty_iff_ne_empty.mpr he
    obtain ⟨v, hv, hsmall⟩ := exists_small_degree hQ hbic htrace
    let S := Q.erase v
    have hSQ : S ⊆ Q := erase_subset _ _
    have hS : BicliqueFree R P S M := fun A hA B hB hca hcb hR =>
      hbic A hA B (hB.trans hSQ) hca hcb hR
    have hs := ih S (erase_ssubset hv) hS (fun T hT =>
      (card_le_card (image_mono (trace R T) hSQ)).trans (htrace T hT))
    let a := Real.sqrt (Q.card : ℝ)
    let b := Real.sqrt (S.card : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr hQ)
    have hcN : S.card + 1 = Q.card := by
      change (Q.erase v).card + 1 = Q.card
      rw [card_erase_of_mem hv]
      exact Nat.sub_add_cancel (card_pos.mpr hQ)
    have hc : (S.card : ℝ) + 1 = (Q.card : ℝ) := by exact_mod_cast hcN
    have hab : a ^ 2 = b ^ 2 + 1 := by
      rw [show a = Real.sqrt (Q.card : ℝ) from rfl, show b = Real.sqrt (S.card : ℝ) from rfl]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hc]
    have hdelta : 1 / a ≤ 2 * (a - b) := by
      apply (div_le_iff₀ ha).mpr
      nlinarith [sq_nonneg (a - b)]
    have hterm : (P.card : ℝ) / a ≤ 2 * (P.card : ℝ) * (a - b) := by
      calc
        _ = (P.card : ℝ) * (1 / a) := by ring
        _ ≤ (P.card : ℝ) * (2 * (a - b)) := mul_le_mul_of_nonneg_left hdelta (by positivity)
        _ = _ := by ring
    have hdeg : ((trace R P v).card : ℝ) ≤ (packingConstant C M : ℝ) *
        (2 * (P.card : ℝ) * (a - b) + 1) :=
      hsmall.trans (mul_le_mul_of_nonneg_left (add_le_add hterm le_rfl) (by positivity))
    have hsum := Finset.sum_erase_add Q (fun v => (trace R P v).card) hv
    have hs' : (↑(∑ w ∈ S, (trace R P w).card) : ℝ) ≤
        2 * (packingConstant C M : ℝ) * (P.card * b + S.card) := by
      exact_mod_cast hs
    rw [← hsum, Nat.cast_add]
    change (↑(∑ w ∈ S, (trace R P w).card) : ℝ) + (trace R P v).card ≤
      (↑(2 * packingConstant C M) : ℝ) * (P.card * a + Q.card)
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [← hc]
    calc
      _ ≤ 2 * (packingConstant C M : ℝ) * (P.card * b + S.card) +
          (packingConstant C M : ℝ) * (2 * (P.card : ℝ) * (a - b) + 1) :=
        add_le_add hs' hdeg
      _ ≤ _ := by
        have hnonneg : 0 ≤ (packingConstant C M : ℝ) := by positivity
        nlinarith only [hnonneg]

theorem exists_incidence_constant (C M : ℕ) :
    ∃ A : ℕ, ∀ {α β : Type*} [DecidableEq α] [DecidableEq β]
      (R : α → β → Prop) (P : Finset α) (Q : Finset β),
      BicliqueFree R P Q M →
      (∀ S ⊆ P, (Q.image (trace R S)).card ≤ C * (S.card + 1) ^ 2) →
      (↑(∑ v ∈ Q, (trace R P v).card) : ℝ) ≤
        (A : ℝ) * (P.card * Real.sqrt Q.card + Q.card) := by
  exact ⟨2 * packingConstant C M, fun R P Q => card_incidence_le C M R P Q⟩

end OMA.Erdos101A8.Packing

/- The original local packing statement, including indexed repeated neighborhoods. -/

namespace OMA.Erdos101A8

open EuclideanGeometry Finset MvPolynomial
open scoped Classical

private abbrev Row := ℝ² × ℝ²
private abbrev Test := MvPolynomial (Fin 2 ⊕ Fin 2) ℝ

private def coordinates (v : Row) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun i => v.1 i) (fun i => v.2 i)

private theorem cardinal_trace_le {α : Type} (P : Finset α) (Q : Finset Row)
    (G : MvPolynomial (Fin 2) ℝ) (R : α → Row → Prop) (d K L : ℕ)
    (hG : G ≠ 0) (hgd : G.totalDegree ≤ d)
    (hQ : ∀ v ∈ Q, eval (fun i => v.1 i) G = 0 ∧ eval (fun i => v.2 i) G = 0)
    (htests : ∀ u ∈ P, ∃ F : List Test,
      F.length ≤ K ∧ (∀ f ∈ F, f.totalDegree ≤ L) ∧
      ∀ v ∈ Q, ∀ w ∈ Q,
        (∀ f ∈ F, eval (coordinates v) f = 0 ↔ eval (coordinates w) f = 0) →
          (R u v ↔ R u w)) :
    ∀ S ⊆ P, (Q.image (Packing.trace R S)).card ≤
      (4 * d ^ 2 * (L * K + 1) ^ 2) * (S.card + 1) ^ 2 := by
  intro S hS
  choose F hFlen hFdeg hFrel using fun u : S => htests u (hS u.property)
  let T : Finset Test := S.attach.biUnion (fun u => (F u).toFinset)
  have hT : T.card ≤ K * S.card := by
    calc
      _ ≤ ∑ u ∈ S.attach, (F u).toFinset.card := card_biUnion_le
      _ ≤ ∑ _u ∈ S.attach, K := sum_le_sum fun u _ =>
        (List.toFinset_card_le _).trans (hFlen u)
      _ = _ := by simp [Nat.mul_comm]
  have hdeg (f : Test) (hf : f ∈ T) : f.totalDegree ≤ L := by
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hf
    exact hFdeg u f (List.mem_toFinset.mp hu)
  let p (v : Q) := coordinates v.val
  let pat (v : Q) := nonzeroPattern p T v
  have hpattern : (univ.image pat).card ≤ 4 * G.totalDegree ^ 2 * (L * T.card + 1) ^ 2 :=
    card_nonzero_patterns_le p G hG (fun v => (hQ _ v.property).1)
      (fun v => (hQ _ v.property).2) T L hdeg
  have hsame {v w : Q} (he : pat v = pat w) :
      Packing.trace R S v.val = Packing.trace R S w.val := by
    apply filter_congr
    intro u hu
    let s : S := ⟨u, hu⟩
    apply hFrel s v.val v.property w.val w.property
    intro f hf
    have hfT : f ∈ T := mem_biUnion.mpr ⟨s, mem_attach _ _, List.mem_toFinset.mpr hf⟩
    have hv : eval (coordinates v.val) f ≠ 0 ↔ f ∈ pat v :=
      ⟨fun hz => mem_filter.mpr ⟨hfT, hz⟩, fun hz => (mem_filter.mp hz).2⟩
    have hw : eval (coordinates w.val) f ≠ 0 ↔ f ∈ pat w :=
      ⟨fun hz => mem_filter.mpr ⟨hfT, hz⟩, fun hz => (mem_filter.mp hz).2⟩
    have hh : f ∈ pat v ↔ f ∈ pat w := by rw [he]
    exact not_iff_not.mp (hv.trans (hh.trans hw.symm))
  let traceFor (z : Finset Test) : Finset α :=
    if h : ∃ v : Q, pat v = z then Packing.trace R S h.choose.val else ∅
  have hsub : Q.image (Packing.trace R S) ⊆ (univ.image pat).image traceFor := by
    intro A hA
    obtain ⟨v, hvQ, rfl⟩ := mem_image.mp hA
    let w : Q := ⟨v, hvQ⟩
    have hw : ∃ w' : Q, pat w' = pat w := ⟨w, rfl⟩
    refine mem_image.mpr ⟨pat w, mem_image_of_mem _ (mem_univ _), ?_⟩
    rw [show traceFor (pat w) = Packing.trace R S hw.choose.val from dif_pos hw]
    exact hsame hw.choose_spec
  have hlin : L * T.card + 1 ≤ (L * K + 1) * (S.card + 1) := by
    calc
      _ ≤ L * (K * S.card) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hT) _
      _ ≤ L * K * S.card + (L * K + S.card + 1) := by rw [mul_assoc]; omega
      _ = _ := by ring
  calc
    _ ≤ ((univ.image pat).image traceFor).card := card_le_card hsub
    _ ≤ (univ.image pat).card := card_image_le
    _ ≤ 4 * G.totalDegree ^ 2 * (L * T.card + 1) ^ 2 := hpattern
    _ ≤ 4 * d ^ 2 * ((L * K + 1) * (S.card + 1)) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hgd 2))
        (Nat.pow_le_pow_left hlin 2)
    _ = _ := by ring

/-- The quadratic number of traces gives the original H4 incidence exponent. -/
theorem H4_proved : H4 := by
  intro d K L M
  obtain ⟨A, hA⟩ := Packing.exists_incidence_constant (4 * d ^ 2 * (L * K + 1) ^ 2) M
  refine ⟨A, ?_⟩
  intro α P Q G R hG hgd hQ htests hbic
  have he := hA R P Q hbic (cardinal_trace_le P Q G R d K L hG hgd hQ htests)
  simpa only [Packing.trace] using he

end OMA.Erdos101A8

/- Discharge all four hypotheses of the original A8 reduction. -/

namespace OMA.Erdos101A8

theorem main_proved :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 :=
  main Projective.H1_proved H2_proved H3_proved H4_proved

end OMA.Erdos101A8

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := OMA.Erdos101A8.main_proved
