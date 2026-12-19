import OMAStatements.S_mo_514424

open OMA.S_mo_514424 MO514424 MO514424Hex Set
open scoped BigOperators

namespace OMA.P_mo_514424

lemma affine_bary (t : Fin 3 → P) (p : P) (i : Fin 3) :
    bary t p i = intercept t i + gradientX t i * p.1 + gradientY t i * p.2 := by
  fin_cases i <;> simp [intercept, gradientX, gradientY, bary, orient, div_eq_mul_inv] <;> ring

lemma bary_sum (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    ∑ i, bary t p i = 1 := by
  simp [Fin.sum_univ_three, bary]
  field_simp
  simp [orient]
  ring

lemma bary_reconstruct (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    ∑ i, bary t p i • t i = p := by
  apply Prod.ext <;> simp [Fin.sum_univ_three, bary, smul_eq_mul] <;>
    field_simp <;> simp [orient] <;> ring

lemma bary_center (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (i : Fin 3) :
    bary t (centroid t) i = 1/3 := by
  fin_cases i <;> simp [bary, centroid] <;> field_simp <;> simp [orient] <;> ring

lemma bary_vertex (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (i j : Fin 3) :
    bary t (t j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  all_goals simp [bary,Fin.ext_iff,h]
  all_goals (try field_simp [h])
  all_goals (unfold orient; ring)

noncomputable def qa (t : Fin 3 → P) := (3/2 : ℝ) * ∑ i, gradientX t i ^ 2
noncomputable def qb (t : Fin 3 → P) := 3 * ∑ i, gradientX t i * gradientY t i
noncomputable def qc (t : Fin 3 → P) := (3/2 : ℝ) * ∑ i, gradientY t i ^ 2

lemma quad_sum (t : Fin 3 → P) (v : P) :
    quad (qa t) (qb t) (qc t) v =
    (3/2 : ℝ) * ∑ i, (gradientX t i * v.1 + gradientY t i * v.2)^2 := by
  simp [qa, qb, qc, quad, Fin.sum_univ_three]
  ring

lemma steiner_center (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    steiner t p = quad (qa t) (qb t) (qc t) (p.1 - (centroid t).1, p.2 - (centroid t).2) - 1 := by
  have e (i : Fin 3) : gradientX t i * (p.1 - (centroid t).1) + gradientY t i * (p.2 - (centroid t).2) = bary t p i - 1/3 := by
    rw [affine_bary t p i, ← bary_center t h i, affine_bary t (centroid t) i]
    ring
  rw [quad_sum]
  simp only [e, Prod.fst, Prod.snd, Fin.sum_univ_three]
  have hs := bary_sum t h p
  simp only [Fin.sum_univ_three] at hs
  unfold steiner
  ring_nf
  linarith

lemma quad_pos (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (v : P) (hv : v ≠ (0,0)) :
    0 < quad (qa t) (qb t) (qc t) v := by
  rw [quad_sum]
  by_contra! hn
  have he (i : Fin 3) : gradientX t i * v.1 + gradientY t i * v.2 = 0 := by
    have hh : (gradientX t i * v.1 + gradientY t i * v.2)^2 ≤
        ∑ j : Fin 3, (gradientX t j * v.1 + gradientY t j * v.2)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (gradientX t j * v.1 + gradientY t j * v.2)) (Finset.mem_univ i)
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith) (sq_nonneg _)
  have heq (i : Fin 3) : bary t v i = bary t (0,0) i := by
    rw [affine_bary t v i, affine_bary t (0,0) i]
    simp only [mul_zero, add_zero]
    linarith [he i]
  apply hv
  rw [← bary_reconstruct t h v, ← bary_reconstruct t h (0,0)]
  simp_rw [heq]

lemma quad_unique (a b c : ℝ) (u v x : P)
    (hd : u.1*v.2-u.2*v.1 ≠ 0)
    (hu : quad a b c u = 0) (hv : quad a b c v = 0)
    (hw : quad a b c (u.1+v.1,u.2+v.2) = 0) : quad a b c x = 0 := by
  let d := u.1*v.2-u.2*v.1
  let r := (x.1*v.2-x.2*v.1)/d
  let s := (u.1*x.2-u.2*x.1)/d
  have h₁ : x.1 = r*u.1+s*v.1 := by
    dsimp [r,s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff (show d ≠ 0 from hd)).mpr
    dsimp [d]
    ring
  have h₂ : x.2 = r*u.2+s*v.2 := by
    dsimp [r,s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff (show d ≠ 0 from hd)).mpr
    dsimp [d]
    ring
  simp only [quad] at *
  rw [h₁,h₂]
  linear_combination (r^2-r*s)*hu + (s^2-r*s)*hv + r*s*hw

lemma first_part (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) :
    CenteredEllipseEquation (centroid t) (steiner t) ∧
      (∀ i, steiner t (t i) = 0) ∧
      (∀ f, CenteredEllipseEquation (centroid t) f → (∀ i, f (t i) = 0) → f = steiner t) := by
  have hv (i : Fin 3) : steiner t (t i) = 0 := by
    unfold steiner
    simp_rw [bary_vertex t h]
    fin_cases i <;> norm_num [Fin.ext_iff]
  refine ⟨⟨qa t, qb t, qc t, quad_pos t h, steiner_center t h⟩, hv, ?_⟩
  rintro f ⟨a,b,c,_,hf⟩ hz
  let u : P := ((t 0).1-(centroid t).1,(t 0).2-(centroid t).2)
  let v : P := ((t 1).1-(centroid t).1,(t 1).2-(centroid t).2)
  have hdet : u.1*v.2-u.2*v.1 ≠ 0 := by
    intro he
    apply h
    dsimp [u,v,centroid] at he
    unfold orient
    linear_combination 3*he
  have he (i : Fin 3) : quad (a-qa t) (b-qb t) (c-qc t)
      ((t i).1-(centroid t).1,(t i).2-(centroid t).2) = 0 := by
    have h₁ := hz i
    have h₂ := hv i
    rw [hf] at h₁
    rw [steiner_center t h] at h₂
    simp only [quad] at *
    linear_combination h₁-h₂
  have hw : quad (a-qa t) (b-qb t) (c-qc t) (u.1+v.1,u.2+v.2) = 0 := by
    have hh := he 2
    have e₁ : u.1+v.1 = -((t 2).1-(centroid t).1) := by simp [u,v,centroid]; ring
    have e₂ : u.2+v.2 = -((t 2).2-(centroid t).2) := by simp [u,v,centroid]; ring
    simp only [quad] at *
    rw [e₁,e₂]
    linear_combination hh
  funext p
  have hh := quad_unique _ _ _ u v (p.1-(centroid t).1,p.2-(centroid t).2) hdet (he 0) (he 1) hw
  rw [hf, steiner_center t h]
  simp only [quad] at *
  linear_combination hh

lemma sum_eq_eval {ι : Type*} (F : Finset ι) (T : ι → Fin 3 → P) (p : P) :
    sumSteiner F T p = (3/2 : ℝ) * (moments F T).eval p := by
  simp only [sumSteiner, moments, Moments.eval]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [steiner, affine_bary, Fin.sum_univ_three]
  ring

lemma moment_unique (A B : Moments) (h : ∀ p, A.eval p = B.eval p) : A = B := by
  have h0 := h (0,0)
  have h1 := h (1,0)
  have h2 := h (-1,0)
  have h3 := h (0,1)
  have h4 := h (0,-1)
  have h5 := h (1,1)
  simp [Moments.eval] at h0 h1 h2 h3 h4 h5
  cases A; cases B
  congr <;> linarith

lemma hull_affine (S : Set P) (a b c : ℝ) (h : ∀ p ∈ S, 0 ≤ a*p.1+b*p.2+c) :
    ∀ p ∈ convexHull ℝ S, 0 ≤ a*p.1+b*p.2+c := by
  apply convexHull_min h
  intro x hx y hy u v hu hv huv
  change 0 ≤ a*x.1+b*x.2+c at hx
  change 0 ≤ a*y.1+b*y.2+c at hy
  change 0 ≤ a*(u*x.1+v*y.1)+b*(u*x.2+v*y.2)+c
  nlinarith [mul_nonneg hu hx, mul_nonneg hv hy, congrArg (fun t : ℝ => t*c) huv]

lemma hull_bary (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P) :
    p ∈ convexHull ℝ (range t) ↔ ∀ i, 0 ≤ bary t p i := by
  constructor
  · intro hp i
    rw [affine_bary]
    have hh := hull_affine (range t) (gradientX t i) (gradientY t i) (intercept t i) (by
      rintro q ⟨j,rfl⟩
      have e := bary_vertex t h i j
      rw [affine_bary] at e
      split at e <;> linarith) p hp
    linarith
  · intro hp
    exact mem_convexHull_of_exists_fintype (bary t p) t hp (bary_sum t h p)
      (fun i => mem_range_self i) (bary_reconstruct t h p)

lemma hull_support (t : Fin 3 → P) (h : orient (t 0) (t 1) (t 2) ≠ 0) (p : P)
    (S : Set P) (hp : ∀ i, 0 ≤ bary t p i) (a : P) (ha : a ∈ S)
    (hs : ∀ i, bary t p i = 0 ∨ t i ∈ S) : p ∈ convexHull ℝ S := by
  classical
  let z : Fin 3 → P := fun i => if t i ∈ S then t i else a
  apply mem_convexHull_of_exists_fintype (bary t p) z hp (bary_sum t h p)
  · intro i
    dsimp [z]
    split <;> assumption
  · calc
      ∑ i, bary t p i • z i = ∑ i, bary t p i • t i := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        split
        · rfl
        · rcases hs i with e | e
          · simp [e]
          · contradiction
      _ = p := bary_reconstruct t h p

noncomputable def hex (e k : ℝ) : Fin 6 → P :=
  ![(e,0),(e/2,k),(-e/2,k),(-e,0),(-e/2,-k),(e/2,-k)]
noncomputable def tri (e k : ℝ) : Fin 4 → Fin 3 → P :=
  ![![hex e k 1,hex e k 3,hex e k 5],
    ![hex e k 5,hex e k 0,hex e k 1],
    ![hex e k 1,hex e k 2,hex e k 3],
    ![hex e k 3,hex e k 4,hex e k 5]]

lemma tri_noncol (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (i : Fin 4) :
    orient (tri e k i 0) (tri e k i 1) (tri e k i 2) ≠ 0 := by
  fin_cases i <;> intro h <;> simp [orient, tri, hex] at h
  · rcases h with h | h
    · apply he; linarith
    · apply hk; linarith
  · rcases h with h | h
    · apply he; linarith
    · exact hk h
  · rcases h with h | h
    · apply he; linarith
    · exact hk h
  · exact mul_ne_zero he hk (by nlinarith)

noncomputable def weights (x y : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![(x+1)/3+y/2,(1-2*x)/3,(x+1)/3-y/2],
    ![1-x-y/2,2*x-1,1-x+y/2],
    ![x+1-y/2,3*y/2-x-1,1-y],
    ![1+y,-3*y/2-x-1,x+1+y/2]]

lemma tri_weights (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (p : P) (i : Fin 4) (j : Fin 3) :
    bary (tri e k i) p j = weights (p.1/e) (p.2/k) i j := by
  fin_cases i <;> fin_cases j <;> simp [bary, orient, tri, hex, weights] <;>
    field_simp [he,hk] <;> ring

lemma tri_hull (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (p : P) (i : Fin 4) :
    p ∈ convexHull ℝ (range (tri e k i)) ↔ ∀ j, 0 ≤ weights (p.1/e) (p.2/k) i j := by
  rw [hull_bary _ (tri_noncol e k he hk i)]
  simp_rw [tri_weights e k he hk]

lemma tri_vertices (e k : ℝ) : (⋃ i, range (tri e k i)) = range (hex e k) := by
  ext p
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨i,j,rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,1,rfl⟩
    · exact ⟨0,0,rfl⟩
    · exact ⟨2,1,rfl⟩
    · exact ⟨0,1,rfl⟩
    · exact ⟨3,1,rfl⟩
    · exact ⟨0,2,rfl⟩

lemma tri_cover (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) :
    (⋃ i, convexHull ℝ (range (tri e k i))) = convexHull ℝ (range (hex e k)) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    apply convexHull_mono
    rw [← tri_vertices e k]
    exact subset_iUnion (fun i => range (tri e k i)) i
  · intro p hp
    have hh (a b c : ℝ) (h : ∀ j : Fin 6, 0 ≤ a*(hex e k j).1/e+b*(hex e k j).2/k+c) :
        0 ≤ a*(p.1/e)+b*(p.2/k)+c := by
      have h' := hull_affine (range (hex e k)) (a/e) (b/k) c (by
        rintro q ⟨j,rfl⟩
        convert h j using 1; ring) p hp
      convert h' using 1; ring
    have hx (j : Fin 6) : (hex e k j).1/e = (![1,1/2,-1/2,-1,-1/2,1/2] : Fin 6 → ℝ) j := by
      fin_cases j <;> simp [hex,he] <;> field_simp [he]
    have hy (j : Fin 6) : (hex e k j).2/k = (![0,1,1,0,-1,-1] : Fin 6 → ℝ) j := by
      fin_cases j <;> simp [hex,hk]
    have hh' (a b c : ℝ) (h : ∀ j : Fin 6, 0 ≤ a*((![1,1/2,-1/2,-1,-1/2,1/2] : Fin 6 → ℝ) j)+b*((![0,1,1,0,-1,-1] : Fin 6 → ℝ) j)+c) :
        0 ≤ a*(p.1/e)+b*(p.2/k)+c := by
      apply hh
      intro j
      convert h j using 1 <;> rw [← hx j, ← hy j] <;> ring
    have h1 := hh' 0 1 1 (by intro j; fin_cases j <;> norm_num)
    have h2 := hh' 0 (-1) 1 (by intro j; fin_cases j <;> norm_num)
    have h3 := hh' 2 1 2 (by intro j; fin_cases j <;> norm_num)
    have h4 := hh' 2 (-1) 2 (by intro j; fin_cases j <;> norm_num)
    have h5 := hh' (-2) 1 2 (by intro j; fin_cases j <;> norm_num)
    have h6 := hh' (-2) (-1) 2 (by intro j; fin_cases j <;> norm_num)
    rw [mem_iUnion]
    by_cases hR : p.1/e ≥ 1/2
    · refine ⟨1,(tri_hull e k he hk p 1).2 ?_⟩
      intro j; fin_cases j <;> simp [weights] <;> linarith
    by_cases hT : 3*(p.2/k) ≥ 2*(p.1/e)+2
    · refine ⟨2,(tri_hull e k he hk p 2).2 ?_⟩
      intro j; fin_cases j <;> simp [weights] <;> linarith
    by_cases hB : -3*(p.2/k) ≥ 2*(p.1/e)+2
    · refine ⟨3,(tri_hull e k he hk p 3).2 ?_⟩
      intro j; fin_cases j <;> simp [weights] <;> linarith
    refine ⟨0,(tri_hull e k he hk p 0).2 ?_⟩
    intro j; fin_cases j <;> simp [weights] <;> linarith

lemma tri_face (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (i j : Fin 4) (hij : i ≠ j) :
    convexHull ℝ (range (tri e k i)) ∩ convexHull ℝ (range (tri e k j)) =
    convexHull ℝ (range (tri e k i) ∩ range (tri e k j)) := by
  apply Subset.antisymm
  · intro p hp
    have hi := (tri_hull e k he hk p i).1 hp.1
    have hj := (tri_hull e k he hk p j).1 hp.2
    have hi0 := hi 0
    have hi1 := hi 1
    have hi2 := hi 2
    have hj0 := hj 0
    have hj1 := hj 1
    have hj2 := hj 2
    fin_cases i <;> fin_cases j <;> try contradiction
    · apply hull_support (tri e k 0) (tri_noncol e k he hk 0) p _ ((hull_bary _ (tri_noncol e k he hk 0) p).1 hp.1) (tri e k 0 0) (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩
    · apply hull_support (tri e k 0) (tri_noncol e k he hk 0) p _ ((hull_bary _ (tri_noncol e k he hk 0) p).1 hp.1) (tri e k 0 0) (by exact ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
      · exact Or.inr ⟨⟨1,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
    · apply hull_support (tri e k 0) (tri_noncol e k he hk 0) p _ ((hull_bary _ (tri_noncol e k he hk 0) p).1 hp.1) (tri e k 0 1) (by exact ⟨⟨1,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨1,rfl⟩,⟨0,rfl⟩⟩
      · exact Or.inr ⟨⟨2,rfl⟩,⟨2,rfl⟩⟩
    · apply hull_support (tri e k 1) (tri_noncol e k he hk 1) p _ ((hull_bary _ (tri_noncol e k he hk 1) p).1 hp.1) (tri e k 1 0) (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩
    · apply hull_support (tri e k 1) (tri_noncol e k he hk 1) p _ ((hull_bary _ (tri_noncol e k he hk 1) p).1 hp.1) (tri e k 1 2) (by exact ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩
    · apply hull_support (tri e k 1) (tri_noncol e k he hk 1) p _ ((hull_bary _ (tri_noncol e k he hk 1) p).1 hp.1) (tri e k 1 0) (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
    · apply hull_support (tri e k 2) (tri_noncol e k he hk 2) p _ ((hull_bary _ (tri_noncol e k he hk 2) p).1 hp.1) (tri e k 2 0) (by exact ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨1,rfl⟩⟩
    · apply hull_support (tri e k 2) (tri_noncol e k he hk 2) p _ ((hull_bary _ (tri_noncol e k he hk 2) p).1 hp.1) (tri e k 2 0) (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
    · apply hull_support (tri e k 2) (tri_noncol e k he hk 2) p _ ((hull_bary _ (tri_noncol e k he hk 2) p).1 hp.1) (tri e k 2 2) (by exact ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩
    · apply hull_support (tri e k 3) (tri_noncol e k he hk 3) p _ ((hull_bary _ (tri_noncol e k he hk 3) p).1 hp.1) (tri e k 3 0) (by exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨2,rfl⟩⟩
    · apply hull_support (tri e k 3) (tri_noncol e k he hk 3) p _ ((hull_bary _ (tri_noncol e k he hk 3) p).1 hp.1) (tri e k 3 2) (by exact ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩)
      intro z
      fin_cases z
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · exact Or.inr ⟨⟨2,rfl⟩,⟨0,rfl⟩⟩
    · apply hull_support (tri e k 3) (tri_noncol e k he hk 3) p _ ((hull_bary _ (tri_noncol e k he hk 3) p).1 hp.1) (tri e k 3 0) (by exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩)
      intro z
      fin_cases z
      · exact Or.inr ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith
      · left
        rw [tri_weights e k he hk]
        simp [weights] at hi0 hi1 hi2 hj0 hj1 hj2 ⊢
        linarith

  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

lemma tri_delaunay (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (he2 : e^2=1) (hk2 : k^2=3/4) :
    IsDelaunay (range (hex e k)) (tri e k) := by
  refine ⟨tri_vertices e k, tri_cover e k he hk, tri_face e k he hk, tri_noncol e k he hk, ?_⟩
  intro i
  have hv (j : Fin 6) : (hex e k j).1^2+(hex e k j).2^2=1 := by
    fin_cases j <;> simp [hex, he2] <;> nlinarith
  refine ⟨(0,0),1,by norm_num,?_,?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> simp [tri] <;> first | exact hv 0 | exact hv 1 | exact hv 2 | exact hv 3 | exact hv 4 | exact hv 5
  · rintro p ⟨j,rfl⟩
    simp only [sub_zero,one_pow]
    exact le_of_eq (hv j).symm


lemma hex_norm (e k : ℝ) (he2 : e^2=1) (hk2 : k^2=3/4) (j : Fin 6) :
    (hex e k j).1^2+(hex e k j).2^2=1 := by
  fin_cases j <;> simp [hex, he2] <;> nlinarith

lemma tri_sum (e k : ℝ) (he : e ≠ 0) (hk : k ≠ 0) (he2 : e^2=1) (hk2 : k^2=3/4) (p : P) :
    sumSteiner Finset.univ (tri e k) p = 16*(p.1^2+p.2^2)+8 := by
  have h : sumSteiner Finset.univ (tri e k) p = 16*(p.1/e)^2+12*(p.2/k)^2+8 := by
    simp [sumSteiner, Fin.sum_univ_four, steiner, tri_weights e k he hk, weights]
    ring
  rw [h, div_pow, div_pow, he2, hk2]
  ring

lemma same_hex (k : ℝ) : range (hex (-1) k) = range (hex 1 k) := by
  ext p
  simp only [mem_range]
  constructor <;> rintro ⟨i,rfl⟩ <;> fin_cases i
  · exact ⟨3,by simp [hex]⟩
  · exact ⟨2,by simp [hex]⟩
  · exact ⟨1,by simp [hex]⟩
  · exact ⟨0,by simp [hex]⟩
  · exact ⟨5,by simp [hex]⟩
  · exact ⟨4,by simp [hex]⟩
  · exact ⟨3,by simp [hex]⟩
  · exact ⟨2,by simp [hex]⟩
  · exact ⟨1,by simp [hex]⟩
  · exact ⟨0,by simp [hex]⟩
  · exact ⟨5,by simp [hex]⟩
  · exact ⟨4,by simp [hex]⟩

lemma hex_inj (k : ℝ) (hk : k ≠ 0) : Function.Injective (hex 1 k) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals exfalso
  all_goals norm_num [hex,Prod.mk.injEq] at h
  all_goals (apply hk; linarith)

lemma distinct_tri (k : ℝ) (_hk : k ≠ 0) :
    range (fun i => range (tri 1 k i)) ≠ range (fun i => range (tri (-1) k i)) := by
  intro hh
  have hm : range (tri 1 k 0) ∈ range (fun i => range (tri 1 k i)) := ⟨0,rfl⟩
  rw [hh] at hm
  obtain ⟨i,hi⟩ := hm
  change range (tri (-1) k i) = range (tri 1 k 0) at hi
  have h1 : hex 1 k 1 ∈ range (tri (-1) k i) := by
    rw [hi]
    exact ⟨0,rfl⟩
  have h2 : hex 1 k 3 ∈ range (tri (-1) k i) := by
    rw [hi]
    exact ⟨1,rfl⟩
  have h3 : hex 1 k 5 ∈ range (tri (-1) k i) := by
    rw [hi]
    exact ⟨2,rfl⟩
  fin_cases i
  · simp [tri, hex, Prod.mk.injEq] at h2; norm_num at h2
  · simp [tri, hex, Prod.mk.injEq] at h1; norm_num at h1
  · simp [tri, hex, Prod.mk.injEq] at h2; norm_num at h2
  · simp [tri, hex, Prod.mk.injEq] at h2; norm_num at h2
end OMA.P_mo_514424

open OMA.P_mo_514424
theorem OMA.solution : type_of% @OMA.S_mo_514424.main := by
  refine ⟨first_part, ?_, ?_⟩
  · intro m n T U
    constructor
    · intro h
      apply moment_unique
      intro p
      specialize h p
      rw [sum_eq_eval, sum_eq_eval] at h
      linarith
    · intro h p
      rw [sum_eq_eval, sum_eq_eval,h]
  · let k := Real.sqrt 3 / 2
    have hk2 : k^2=3/4 := by
      have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      dsimp [k]
      nlinarith
    have hk : k ≠ 0 := by
      intro h
      rw [h] at hk2
      norm_num at hk2
    have hD := tri_delaunay 1 k one_ne_zero hk (by norm_num) hk2
    have hU := tri_delaunay (-1) k (by norm_num) hk (by norm_num) hk2
    rw [same_hex] at hU
    refine ⟨hex 1 k, tri 1 k, tri (-1) k, hex_inj k hk, hD, hU, distinct_tri k hk, ?_, ?_⟩
    · intro p
      rw [tri_sum 1 k one_ne_zero hk (by norm_num) hk2, tri_sum (-1) k (by norm_num) hk (by norm_num) hk2]
      exact ⟨rfl,rfl⟩
    · intro r
      have h (i : Fin 6) : sumSteiner Finset.univ (tri 1 k) (hex 1 k i) = 24 := by
        rw [tri_sum 1 k one_ne_zero hk (by norm_num) hk2, hex_norm 1 k (by norm_num) hk2]
        norm_num
      simp_rw [h]
      exact ⟨fun H => H 0, fun H _ => H⟩
