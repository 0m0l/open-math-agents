import OMAStatements.S_mo_405873

open OMA.S_mo_405873
open Matrix

noncomputable section

private abbrev V := Space 2
private def e (i : Fin 11) : V := EuclideanSpace.single i 1
private def f : Fin 3 → Fin 11 := ![0,1,2]
private def k : Fin 3 → Fin 11 := ![0,4,3]

private theorem cal (a : Fin 3 → Fin 11) (ha : Function.Injective a)
    (hp : phiK 2 (e (a 0)) (e (a 1)) (e (a 2)) = 1) :
    isCalibratedPlane 2 (Submodule.span ℝ (Set.range (e ∘ a))) := by
  have ho : Orthonormal ℝ (e ∘ a) := EuclideanSpace.orthonormal_single.comp a ha
  exact ⟨by simpa using finrank_span_eq_card ho.linearIndependent,
    e ∘ a, ho, rfl, hp⟩

private theorem vert {u : V} (hu : u ∈ Submodule.span ℝ (Set.range (e ∘ f))) :
    ∀ i : Fin 11, 3 ≤ i.val → u i = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro i hi
    have hn : i ≠ f j := by
      intro he
      subst i
      fin_cases j <;> norm_num [f] at hi
    simp [e, hn]
  | zero => simp
  | add x y hx hy ihx ihy => intro i hi; simp [PiLp.add_apply, ihx i hi, ihy i hi]
  | smul a x hx ih => intro i hi; simp [PiLp.smul_apply, ih i hi]

private theorem act_smul (g : Matrix (Fin 11) (Fin 11) ℝ) (a : ℝ) (v : V) :
    matAct 2 g (a • v) = a • matAct 2 g v := by
  apply PiLp.ext
  intro i
  change (g *ᵥ (a • v.ofLp)) i = a * (g *ᵥ v.ofLp) i
  rw [Matrix.mulVec_smul]
  rfl

private theorem ix00 : blkIdx 2 0 0 = 3 := rfl
private theorem ix01 : blkIdx 2 0 1 = 4 := rfl
private theorem ix02 : blkIdx 2 0 2 = 5 := rfl
private theorem ix03 : blkIdx 2 0 3 = 6 := rfl
private theorem ix10 : blkIdx 2 1 0 = 7 := rfl
private theorem ix11 : blkIdx 2 1 1 = 8 := rfl
private theorem ix12 : blkIdx 2 1 2 = 9 := rfl
private theorem ix13 : blkIdx 2 1 3 = 10 := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405873.main) := by
  intro h
  have c1 : isCalibratedPlane 2 (Submodule.span ℝ (Set.range (e ∘ f))) :=
    cal f (by decide) (by change phiK 2 (e 0) (e 1) (e 2) = 1; norm_num [e,phiK,wedge3,wedge12,coord,omegaI,omegaJ,omegaK,Fin.sum_univ_succ,ix00,ix01,ix02,ix03,ix10,ix11,ix12,ix13] <;> simp)
  have c2 : isCalibratedPlane 2 (Submodule.span ℝ (Set.range (e ∘ k))) :=
    cal k (by decide) (by change phiK 2 (e 0) (e 4) (e 3) = 1; norm_num [e,phiK,wedge3,wedge12,coord,omegaI,omegaJ,omegaK,Fin.sum_univ_succ,ix00,ix01,ix02,ix03,ix10,ix11,ix12,ix13] <;> simp)
  obtain ⟨g, ⟨hg, hp⟩, him⟩ := h 2 (by decide) _ _ c1 c2
  have ho := (Matrix.mem_specialOrthogonalGroup_iff.mp hg).1
  have hgg := (Matrix.mem_orthogonalGroup_iff _ _).mp ho
  have hsurj : Function.Surjective (matAct 2 g) := by
    intro w
    refine ⟨matAct 2 gᵀ w, ?_⟩
    apply PiLp.ext
    intro i
    change (g *ᵥ (gᵀ *ᵥ w.ofLp)) i = w i
    rw [Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec]
  have he3 : e 3 ∈ Submodule.span ℝ (Set.range (e ∘ k)) :=
    Submodule.subset_span ⟨2, rfl⟩
  change e 3 ∈ (Submodule.span ℝ (Set.range (e ∘ k)) : Set V) at he3
  rw [← him] at he3
  obtain ⟨u, hu, hug⟩ := he3
  obtain ⟨v, hvg⟩ := hsurj (e 7)
  have huz := vert hu
  have huv : ∀ w : V, phiK 2 u v w = 0 := by
    intro w
    rw [← hp u v w, hug, hvg]
    norm_num [e,phiK,wedge3,wedge12,coord,omegaI,omegaJ,omegaK,Fin.sum_univ_succ,ix00,ix01,ix02,ix03,ix10,ix11,ix12,ix13] <;> simp
  have h3 := huz 3 (by decide)
  have h4 := huz 4 (by decide)
  have h5 := huz 5 (by decide)
  have h6 := huz 6 (by decide)
  have h7 := huz 7 (by decide)
  have h8 := huz 8 (by decide)
  have h9 := huz 9 (by decide)
  have h10 := huz 10 (by decide)
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra! hn
    have hz : u = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp_all
    rw [hz] at hug
    have hz' := congrArg (fun w : V => w 3) hug
    simpa [matAct,e] using hz'
  let s := (u 0)^2 + (u 1)^2 + (u 2)^2
  have hs : s ≠ 0 := by
    intro hz
    rcases hne with hh|hh|hh <;> apply hh <;> dsimp [s] at hz <;> nlinarith
  have hblk (i : Fin 2) (j : Fin 4) : u (blkIdx 2 i j) = 0 := by
    apply huz
    simp [blkIdx]
    omega
  have q0 := huv (e 0)
  have q1 := huv (e 1)
  have q2 := huv (e 2)
  have q3 := huv (e 3)
  have q4 := huv (e 4)
  have q5 := huv (e 5)
  have q6 := huv (e 6)
  have q7 := huv (e 7)
  have q8 := huv (e 8)
  have q9 := huv (e 9)
  have q10 := huv (e 10)
  norm_num [e,phiK,wedge3,wedge12,coord,omegaI,omegaJ,omegaK,Fin.sum_univ_succ,ix00,ix01,ix02,ix03,ix10,ix11,ix12,ix13,
    h3,h4,h5,h6,h7,h8,h9,h10] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  simp [hblk] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  simp only [ix00,ix01,ix02,ix03,ix10,ix11,ix12,ix13] at q3 q4 q5 q6 q7 q8 q9 q10
  have z3 : v 3 = 0 := by
    apply (mul_eq_zero.mp (show s * v 3 = 0 by
      dsimp [s]; linear_combination -u 0*q4-u 1*q5+u 2*q6)).resolve_left hs
  have z4 : v 4 = 0 := by
    apply (mul_eq_zero.mp (show s * v 4 = 0 by
      dsimp [s]; linear_combination u 0*q3-u 2*q5-u 1*q6)).resolve_left hs
  have z5 : v 5 = 0 := by
    apply (mul_eq_zero.mp (show s * v 5 = 0 by
      dsimp [s]; linear_combination u 1*q3+u 2*q4+u 0*q6)).resolve_left hs
  have z6 : v 6 = 0 := by
    apply (mul_eq_zero.mp (show s * v 6 = 0 by
      dsimp [s]; linear_combination -u 2*q3+u 1*q4-u 0*q5)).resolve_left hs
  have z7 : v 7 = 0 := by
    apply (mul_eq_zero.mp (show s * v 7 = 0 by
      dsimp [s]; linear_combination -u 0*q8-u 1*q9+u 2*q10)).resolve_left hs
  have z8 : v 8 = 0 := by
    apply (mul_eq_zero.mp (show s * v 8 = 0 by
      dsimp [s]; linear_combination u 0*q7-u 2*q9-u 1*q10)).resolve_left hs
  have z9 : v 9 = 0 := by
    apply (mul_eq_zero.mp (show s * v 9 = 0 by
      dsimp [s]; linear_combination u 1*q7+u 2*q8+u 0*q10)).resolve_left hs
  have z10 : v 10 = 0 := by
    apply (mul_eq_zero.mp (show s * v 10 = 0 by
      dsimp [s]; linear_combination -u 2*q7+u 1*q8-u 0*q9)).resolve_left hs
  have rel0 : u 0 • v = v 0 • u := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change u 0 * v 0 = v 0 * u 0
      ring
    · change u 0 * v 1 = v 0 * u 1
      nlinarith only [q0,q1,q2]
    · change u 0 * v 2 = v 0 * u 2
      nlinarith only [q0,q1,q2]
    · change u 0 * v 3 = v 0 * u 3
      rw [z3,h3,mul_zero,mul_zero]
    · change u 0 * v 4 = v 0 * u 4
      rw [z4,h4,mul_zero,mul_zero]
    · change u 0 * v 5 = v 0 * u 5
      rw [z5,h5,mul_zero,mul_zero]
    · change u 0 * v 6 = v 0 * u 6
      rw [z6,h6,mul_zero,mul_zero]
    · change u 0 * v 7 = v 0 * u 7
      rw [z7,h7,mul_zero,mul_zero]
    · change u 0 * v 8 = v 0 * u 8
      rw [z8,h8,mul_zero,mul_zero]
    · change u 0 * v 9 = v 0 * u 9
      rw [z9,h9,mul_zero,mul_zero]
    · change u 0 * v 10 = v 0 * u 10
      rw [z10,h10,mul_zero,mul_zero]
  have rel1 : u 1 • v = v 1 • u := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change u 1 * v 0 = v 1 * u 0
      nlinarith only [q0,q1,q2]
    · change u 1 * v 1 = v 1 * u 1
      ring
    · change u 1 * v 2 = v 1 * u 2
      nlinarith only [q0,q1,q2]
    · change u 1 * v 3 = v 1 * u 3
      rw [z3,h3,mul_zero,mul_zero]
    · change u 1 * v 4 = v 1 * u 4
      rw [z4,h4,mul_zero,mul_zero]
    · change u 1 * v 5 = v 1 * u 5
      rw [z5,h5,mul_zero,mul_zero]
    · change u 1 * v 6 = v 1 * u 6
      rw [z6,h6,mul_zero,mul_zero]
    · change u 1 * v 7 = v 1 * u 7
      rw [z7,h7,mul_zero,mul_zero]
    · change u 1 * v 8 = v 1 * u 8
      rw [z8,h8,mul_zero,mul_zero]
    · change u 1 * v 9 = v 1 * u 9
      rw [z9,h9,mul_zero,mul_zero]
    · change u 1 * v 10 = v 1 * u 10
      rw [z10,h10,mul_zero,mul_zero]
  have rel2 : u 2 • v = v 2 • u := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change u 2 * v 0 = v 2 * u 0
      nlinarith only [q0,q1,q2]
    · change u 2 * v 1 = v 2 * u 1
      nlinarith only [q0,q1,q2]
    · change u 2 * v 2 = v 2 * u 2
      ring
    · change u 2 * v 3 = v 2 * u 3
      rw [z3,h3,mul_zero,mul_zero]
    · change u 2 * v 4 = v 2 * u 4
      rw [z4,h4,mul_zero,mul_zero]
    · change u 2 * v 5 = v 2 * u 5
      rw [z5,h5,mul_zero,mul_zero]
    · change u 2 * v 6 = v 2 * u 6
      rw [z6,h6,mul_zero,mul_zero]
    · change u 2 * v 7 = v 2 * u 7
      rw [z7,h7,mul_zero,mul_zero]
    · change u 2 * v 8 = v 2 * u 8
      rw [z8,h8,mul_zero,mul_zero]
    · change u 2 * v 9 = v 2 * u 9
      rw [z9,h9,mul_zero,mul_zero]
    · change u 2 * v 10 = v 2 * u 10
      rw [z10,h10,mul_zero,mul_zero]
  have nz (j : Fin 11) (hj : u j • v = v j • u) : u j = 0 := by
    have hh := congrArg (matAct 2 g) hj
    rw [act_smul, act_smul, hug, hvg] at hh
    have hh' := congrArg (fun w : V => w 7) hh
    simpa [e,PiLp.smul_apply] using hh'
  rcases hne with hn|hn|hn
  · exact hn (nz 0 rel0)
  · exact hn (nz 1 rel1)
  · exact hn (nz 2 rel2)
