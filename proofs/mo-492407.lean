import OMAStatements.S_mo_492407

namespace OMA.S_mo_492407
open Matrix Finset Set
private abbrev E (m n d : ℕ) := EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin n × Fin d))
private def stack {m n d : ℕ} (U : Mat m d) (V : Mat n d) : E m n d :=
  WithLp.toLp 2 (Sum.elim (fun ij => U ij.1 ij.2) (fun ij => V ij.1 ij.2))
private def leftBlock {m n d : ℕ} (w : E m n d) : Mat m d := fun i j => w (Sum.inl (i,j))
private def rightBlock {m n d : ℕ} (w : E m n d) : Mat n d := fun i j => w (Sum.inr (i,j))

private lemma stack_dist {m n d : ℕ} (X U : Mat m d) (Y V : Mat n d) :
    dist (stack X Y) (stack U V)^2 = froSq (X-U) + froSq (Y-V) := by
  simp [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Real.dist_eq, sq_abs, stack, froSq, Matrix.sub_apply]

private lemma exists_opt {m n d : ℕ} (X₁ X₂ : Mat m d) (Y₁ Y₂ : Mat n d)
    (L : Mat d m) (H : Mat d n) (hL : L*X₂=1) (hH : H*Y₂=1) :
    ∃ A B, optimal X₁ X₂ Y₁ Y₂ A B := by
  let A (w : E m n d) := L * leftBlock w
  let B (w : E m n d) := H * rightBlock w
  let S : Set (E m n d) := {w | X₂ * A w = leftBlock w ∧ Y₂ * B w = rightBlock w ∧
    inversePair (A w) (B w)}
  have hleft : Continuous (@leftBlock m n d) := continuous_matrix fun i j => by
    exact PiLp.continuous_apply 2 _ (Sum.inl (i,j))
  have hright : Continuous (@rightBlock m n d) := continuous_matrix fun i j => by
    exact PiLp.continuous_apply 2 _ (Sum.inr (i,j))
  have hA : Continuous A := continuous_const.matrix_mul hleft
  have hB : Continuous B := continuous_const.matrix_mul hright
  have hS : IsClosed S :=
    (isClosed_eq (continuous_const.matrix_mul hA) hleft).inter <|
      (isClosed_eq (continuous_const.matrix_mul hB) hright).inter <|
        (isClosed_eq (hA.matrix_mul hB) continuous_const).inter
          (isClosed_eq (hB.matrix_mul hA) continuous_const)
  have hmem (U V : Mat d d) (h : inversePair U V) : stack (X₂*U) (Y₂*V) ∈ S := by
    change X₂*(L*(X₂*U))=X₂*U ∧ Y₂*(H*(Y₂*V))=Y₂*V ∧ inversePair (L*(X₂*U)) (H*(Y₂*V))
    simpa [← Matrix.mul_assoc, hL, hH]
  have hne : S.Nonempty := ⟨_, hmem 1 1 (by simp [inversePair])⟩
  obtain ⟨w, hw, heq⟩ := hS.exists_infDist_eq_dist hne (stack X₁ Y₁)
  obtain ⟨h1,h2,h3⟩ := hw
  refine ⟨A w,B w,h3,?_⟩
  intro U V hUV
  have hmin := Metric.infDist_le_dist_of_mem (x := stack X₁ Y₁) (hmem U V hUV)
  rw [heq] at hmin
  have kw : stack (X₂*A w) (Y₂*B w) = w := by
    rw [h1,h2]
    apply WithLp.ofLp_injective
    funext i
    cases i <;> rfl
  rw [← kw] at hmin
  have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hmin
  simp only [stack_dist] at hs
  exact div_le_div_of_nonneg_right hs (by norm_num)

end OMA.S_mo_492407

namespace OMA.S_mo_492407
open Matrix Finset

private def e : Mat 1 2 := !![1,0]
private def f : Mat 1 2 := !![0,1]

private lemma row_rank (X : Mat 1 2) (i : Fin 2) (hi : X 0 i ≠ 0) : X.rank = 1 := by
  have hind : LinearIndependent ℝ X.row := linearIndependent_unique_iff.mpr (fun h =>
    hi (congrFun h i))
  simpa using hind.rank_matrix

private lemma badloss (A B : Mat 2 2) : loss e e f e A B =
    ((1-A 0 0)^2+(A 0 1)^2+(B 0 0)^2+(1-B 0 1)^2)/2 := by
  simp [loss,froSq,e,f,Matrix.sub_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

private lemma bad_pos (A B : Mat 2 2) (h : inversePair A B) : 0 < loss e e f e A B := by
  rw [badloss]
  have h00 := congrArg (fun M : Mat 2 2 => M 0 0) h.1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at h00
  by_contra! hbad
  have hb : A 0 1=0 := by nlinarith [sq_nonneg (1-A 0 0), sq_nonneg (B 0 0), sq_nonneg (1-B 0 1)]
  have hc : B 0 0=0 := by nlinarith [sq_nonneg (1-A 0 0), sq_nonneg (A 0 1), sq_nonneg (1-B 0 1)]
  simp [hb,hc] at h00

private lemma bad_small (ε : ℝ) (hε : 0 < ε) :
    ∃ A B, inversePair A B ∧ loss e e f e A B < ε := by
  let t := Real.sqrt ε
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  let A : Mat 2 2 := !![1,t; 1,0]
  let B : Mat 2 2 := !![0,1; t⁻¹,-t⁻¹]
  refine ⟨A,B,?_,?_⟩
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,ht]
  · rw [badloss]
    simp [A,B,t,Real.sq_sqrt hε.le]
    linarith

private lemma counter :
    ∃ X₁ X₂ Y₁ Y₂ : Mat 1 2, X₁.rank=1 ∧ X₂.rank=1 ∧ Y₁.rank=1 ∧ Y₂.rank=1 ∧
      (∀ A B, inversePair A B → 0 < loss X₁ X₂ Y₁ Y₂ A B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A B, inversePair A B ∧ loss X₁ X₂ Y₁ Y₂ A B < ε :=
  ⟨e,e,f,e,row_rank e 0 (by norm_num [e]), row_rank e 0 (by norm_num [e]),
    row_rank f 1 (by norm_num [f]), row_rank e 0 (by norm_num [e]),bad_pos,bad_small⟩

end OMA.S_mo_492407

namespace OMA.S_mo_492407
open Matrix Finset Set Filter
open scoped Topology

private lemma sq_step {m d : ℕ} (U V : Mat m d) (t : ℝ) :
    froSq (U + t • V) = froSq U + 2*t*froInner U V + t^2*froSq V := by
  simp only [froSq, froInner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private lemma elem_inverse {d : ℕ} (E : Mat d d) (k t : ℝ) (hE : E*E=k • E) (ht : 1+t*k ≠ 0) :
    inversePair (1+t • E) (1-(t/(1+t*k)) • E) := by
  let q := t/(1+t*k)
  have he : t - q - t*q*k = 0 := by dsimp [q]; field_simp; ring
  change (1+t • E)*(1-q • E)=1 ∧ (1-q • E)*(1+t • E)=1
  constructor <;> calc
    _ = 1+(t-q-t*q*k) • E := by simp only [mul_sub, add_mul, mul_add, sub_mul, one_mul, mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul]; module
    _ = 1 := by rw [he]; simp

private lemma necessary {m n d : ℕ} (X₁ X₂ : Mat m d) (Y₁ Y₂ : Mat n d) (A B : Mat d d)
    (ho : optimal X₁ X₂ Y₁ Y₂ A B) : critical X₁ X₂ Y₁ Y₂ A B := by
  refine ⟨ho.1,?_⟩
  intro i j
  let E : Mat d d := Matrix.single i j 1
  let k : ℝ := if i=j then 1 else 0
  have hE : E*E=k • E := by
    by_cases h : i=j
    · subst j
      simp [E,k]
    · simp [E,k,h,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)]
  let U := X₁-X₂*A
  let V := (X₂*A)*E
  let W := Y₁-Y₂*B
  let Z := (Y₂*E)*B
  let q (t : ℝ) := t/(1+t*k)
  let f (t : ℝ) := (froSq (U + (-t) • V) + froSq (W + q t • Z))/2
  have hd : ∀ᶠ t : ℝ in 𝓝 0, 1+t*k ≠ 0 :=
    (show Continuous (fun t : ℝ => 1+t*k) by fun_prop).continuousAt.eventually_ne (by simp)
  have hm : IsLocalMin f 0 := by
    filter_upwards [hd] with t ht
    obtain ⟨h1,h2⟩ := elem_inverse E k t hE ht
    let R := 1+t • E
    let S := 1-q t • E
    have hI : inversePair (A*R) (S*B) := by
      constructor
      · calc A*R*(S*B) = A*(R*S)*B := by simp [Matrix.mul_assoc]
             _ = 1 := by rw [show R*S=1 from h1, Matrix.mul_one, ho.1.1]
      · calc S*B*(A*R) = S*(B*A)*R := by simp [Matrix.mul_assoc]
             _ = 1 := by rw [ho.1.2, Matrix.mul_one, show S*R=1 from h2]
    have h := ho.2 _ _ hI
    have hr : X₁-X₂*(A*R) = U + (-t) • V := by
      simp [R,U,V,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,sub_eq_add_neg,add_assoc]
      abel
    have hs : Y₁-Y₂*(S*B) = W + q t • Z := by
      dsimp only [S,W,Z]
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,
        ← Matrix.mul_assoc Y₂ E B]
      abel
    simpa [f,loss,hr,hs,q,U,W] using h
  have hq : HasDerivAt q 1 0 := by
    simpa [q, Pi.div_def,Pi.add_def,id_def] using (hasDerivAt_id (0:ℝ)).div
      ((hasDerivAt_const (0:ℝ) 1).add ((hasDerivAt_id (0:ℝ)).mul_const k)) (by simp)
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have step {m' : ℕ} (T J : Mat m' d) (g : ℝ → ℝ) (b : ℝ) (hg : HasDerivAt g b 0)
      (hh : g 0=0) : HasDerivAt (fun t => froSq (T + g t • J)) (2*b*froInner T J) 0 := by
    simp only [sq_step]
    simpa [hh,Pi.add_def] using ((hasDerivAt_const (0:ℝ) (froSq T)).add
      (((hg.const_mul 2).mul_const (froInner T J)))).add ((hg.pow 2).mul_const (froSq J))
  have der := ((step U V _ _ hneg (by norm_num)).add (step W Z _ _ hq (by simp [q]))).div_const 2
  have zero := hm.hasDerivAt_eq_zero der
  change froInner U V = froInner W Z
  linarith

end OMA.S_mo_492407

theorem OMA.solution : type_of% @OMA.S_mo_492407.main := by
  refine ⟨OMA.S_mo_492407.counter, ?_, ?_⟩
  · intro m n d X₁ X₂ Y₁ Y₂ ⟨L,hL⟩ ⟨H,hH⟩
    obtain ⟨A₀,B₀,h₀⟩ := OMA.S_mo_492407.exists_opt X₁ X₂ Y₁ Y₂ L H hL hH
    refine ⟨⟨A₀,B₀,h₀⟩,?_⟩
    intro A B
    constructor
    · intro h
      exact ⟨OMA.S_mo_492407.necessary _ _ _ _ _ _ h,fun U V hc => h.2 U V hc.1⟩
    · rintro ⟨hc,hmin⟩
      exact ⟨hc.1,fun U V hUV =>
        (hmin _ _ (OMA.S_mo_492407.necessary _ _ _ _ _ _ h₀)).trans (h₀.2 _ _ hUV)⟩
  · refine ⟨1,by norm_num,?_,by norm_num⟩
    intro b hb
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;> norm_num [OMA.S_mo_492407.scalarOrthogonalLoss]
