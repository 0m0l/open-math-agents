import FormalConjectures.Wikipedia.DeterminantalConjecture

-- Credit: @yuka30240
/-!
# A simultaneous first-order test for the determinantal conjecture

Use a pair of homogeneous coordinates for each spectral value. The
permutation products then become multilinear forms in twice as many
slots as there are rows. A strict separator gives a finite family of
multilinear gaps with strictly positive real parts at the same point.

H1 is a compact optimization lemma for arbitrary multilinear forms.
At a maximum of the minimum on the product of unit spheres, one real
convex combination of active forms has the prescribed contractions at
every slot simultaneously. The two entries are the values on replacing
that slot by the two standard basis vectors. H2 is a finite polynomial
obstruction for the determinant. It only concerns contact sets with
this simultaneous certificate. The weights may depend on the spectra.
-/

open Matrix Finset
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R3

/-- Common contact weights for a family of complex multilinear forms. -/
def H1 : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (F : α → ContinuousMultilinearMap ℂ (fun _ : ι => ℂ × ℂ) ℂ),
    (∃ y, ∀ j, 0 < (F j y).re) →
    ∃ (x : ι → ℂ × ℂ) (d : ℝ), 0 < d ∧
      (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) ∧
      (∀ j, d ≤ (F j x).re) ∧
      (fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)) ∈
        convexHull ℝ {v | ∃ j, (F j x).re = d ∧
          v = fun i => (F j (Function.update x i (1,0)), F j (Function.update x i (0,1)))}

/-- No positive contact certificate for the unitary determinant forms. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ))
    (c : ℂ) (x : n ⊕ n → ℂ × ℂ) (d : ℝ),
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    0 < d → (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) →
    (∀ σ, d ≤ (G σ x).re) →
    (fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)) ∉
      convexHull ℝ {v | ∃ σ, (G σ x).re = d ∧
        v = fun i => (G σ (Function.update x i (1,0)), G σ (Function.update x i (0,1)))}

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem factors (σ : Equiv.Perm n) :
    ∃ P : ContinuousMultilinearMap ℂ (fun _ : n ⊕ n => ℂ × ℂ) ℂ,
      ∀ x, P x = ∏ i, ((x (.inl i)).1 * (x (.inr (σ i))).1 +
        (x (.inl i)).2 * (x (.inr (σ i))).2) := by
  let Z := fun (x : n ⊕ n → ℂ × ℂ) (i : n) =>
    (x (.inl i)).1 * (x (.inr (σ i))).1 + (x (.inl i)).2 * (x (.inr (σ i))).2
  have cut : ∀ [DecidableEq (n ⊕ n)] (x : n ⊕ n → ℂ × ℂ) (k : n ⊕ n) (z : ℂ × ℂ),
      let j := Sum.elim id σ.symm k
      (∏ i, Z (Function.update x k z) i) =
        Z (Function.update x k z) j * ∏ i ∈ univ.erase j, Z x i := by
    intro _ x k z j
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    apply prod_congr rfl
    intro i hi
    have ne := (mem_erase.mp hi).1
    cases k with
    | inl a =>
      change i ≠ a at ne
      simp [Z,ne]
    | inr b =>
      change i ≠ σ.symm b at ne
      have off : σ i ≠ b := fun h => ne (σ.eq_symm_apply.mpr h)
      simp [Z,off]
  refine ⟨{ toFun := fun x => ∏ i, Z x i
            map_update_add' := ?_
            map_update_smul' := ?_
            cont := by unfold Z; fun_prop },fun _ => rfl⟩
  · intro _ x k u v
    rw [cut,cut,cut]
    cases k with
    | inl a =>
      simp [Z]
      ring
    | inr b =>
      simp [Z]
      ring
  · intro _ x k c u
    rw [cut,cut]
    cases k with
    | inl a =>
      simp [Z]
      ring
    | inr b =>
      simp [Z]
      ring

private theorem make_forms (U : unitary (Matrix n n ℂ)) (c : ℂ) :
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    ∃ F : Equiv.Perm n → ContinuousMultilinearMap ℂ (fun _ : n ⊕ n => ℂ × ℂ) ℂ,
      ∀ σ y, F σ y =
        c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
          ∏ i, T y i (σ i)) := by
  classical
  intro T
  choose P hP using (fun σ : Equiv.Perm n => factors σ)
  let A : Equiv.Perm n → ℂ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i)
  let L := ∑ σ, A σ • P σ
  have key (y : n ⊕ n → ℂ × ℂ) :
      L y = (Matrix.of fun i j => U.val i j * T y i j).det := by
    rw [← det_transpose, det_apply']
    unfold L
    rw [_root_.sum_apply]
    apply sum_congr rfl
    intro π _
    simp only [_root_.smul_apply,smul_eq_mul,A,hP,transpose_apply,
      of_apply,prod_mul_distrib,mul_assoc,T]
  refine ⟨fun σ => c • ((star U.val).det • L - P σ),?_⟩
  intro σ y
  simp only [_root_.smul_apply,_root_.sub_apply,
    smul_eq_mul,key,hP,T]
  ring

private theorem change_basis (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let W := star U * V
    (U.val * diagonal a * star U.val + V.val * diagonal b * star V.val).det =
    (Matrix.of fun i j => W.val i j * (a i + b j)).det * (star W.val).det := by
  intro W
  let M := U.val * diagonal a * star U.val + V.val * diagonal b * star V.val
  have hU : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hV : star V.val * V.val = 1 := Unitary.coe_star_mul_self V
  have hW : W.val = star U.val * V.val := rfl
  have mid : star U.val * M * V.val = Matrix.of fun i j => W.val i j * (a i + b j) := by
    calc
      _ = diagonal a * W.val + W.val * diagonal b := by
        simp only [M,mul_add,add_mul,hW,mul_assoc,hV,mul_one]
        rw [← mul_assoc (star U.val) U.val, hU,one_mul]
      _ = _ := by
        ext i j
        simp [diagonal_mul,mul_diagonal,add_mul,mul_comm]
  have cancel : (star W.val).det * (star U.val).det * V.val.det = 1 := by
    rw [mul_assoc,← det_mul,← hW,← det_mul,show star W.val * W.val = 1 from
      Unitary.coe_star_mul_self W,det_one]
  rw [← mid,det_mul,det_mul]
  change M.det = _
  linear_combination -M.det * cancel

private theorem real_part (f : ℂ →L[ℝ] ℝ) (z : ℂ) :
    ((⟨f 1,-f Complex.I⟩ : ℂ) * z).re = f z := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  have e := congrArg f h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  rw [← e]
  simp only [Complex.mul_re]
  ring

theorem main : H1 → H2 → type_of% @DeterminantalConjecture.determinantal_conjecture := by
  classical
  intro contact obstruct n _ _ a b U V
  let W := star U * V
  let p := fun σ : Equiv.Perm n => ∏ i, (a i + b (σ i))
  let Z := (U.val * diagonal a * star U.val + V.val * diagonal b * star V.val).det
  simp only [Unitary.coe_star]
  change Z ∈ convexHull ℝ (Set.range p)
  by_contra outside
  obtain ⟨f,r,below,above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range p)) ((Set.finite_range p).isCompact_convexHull ℝ).isClosed outside
  let c : ℂ := ⟨f 1,-f Complex.I⟩
  obtain ⟨F,hF⟩ := make_forms W c
  let y : n ⊕ n → ℂ × ℂ := Sum.elim (fun i => (a i,1)) (fun j => (1,b j))
  have gap : ∀ σ, 0 < (F σ y).re := by
    intro σ
    have e : F σ y = c * (Z - p σ) := by
      rw [hF]
      simp only [y,Z,p,Sum.elim_inl,Sum.elim_inr,mul_one,one_mul,change_basis U V,W]
    rw [e,real_part,map_sub]
    exact sub_pos.mpr ((below (p σ) (subset_convexHull ℝ _ ⟨σ,rfl⟩)).trans above)
  obtain ⟨x,d,pos,sph,act,hull⟩ := contact _ _ F ⟨y,gap⟩
  simp only [hF] at act hull
  exact obstruct n W c x d pos sph act hull

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R3
