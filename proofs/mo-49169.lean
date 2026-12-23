import OMAStatements.S_mo_49169

/-!
Source: https://mathoverflow.net/questions/49169
Credit: @Cameron-Lyons (Codex)

Along an edge of a triangle, the power sums of order j of the moving
roots are polynomials of degree at most j by Newton's identities. This
also holds for their pair sums with complex conjugates. The determinant
of the resulting moment matrix is a squared Vandermonde determinant.
Every crossing kills it because two diagonal pair sums then agree.
This bounds the number of letters directly in terms of the branch degree.

Each Hurwitz move costs at most three in the coefficient bound. Complete
as many relation rows as possible to a bounded nonsingular matrix. Its
unused positions give small kernel vectors via the adjugate. Applying
this twice to the area pairing detects a nonzero integral multiple of
the area of a basis pair. No bound on the basis itself is required.
-/

namespace OMA.S_mo_49169
noncomputable section
open Polynomial Finset Matrix Filter Topology
open scoped BigOperators ComplexConjugate

/-- Roots of the branch polynomial along an affine segment. Its coefficient
of degree b-j in the fiber variable has degree at most j in the parameter. -/
def segment {b : ℕ} (z : ℝ → Fin b → ℂ) : Prop :=
  ∀ j : ℕ, ∃ p : ℂ[X], p.natDegree ≤ j ∧
    ∀ t : ℝ, p.eval (t:ℂ) = MvPolynomial.aeval (z t) (MvPolynomial.esymm (Fin b) ℂ j)

def Braid.regular {b : ℕ} (D : Braid b) : Prop :=
  (∀ s, segment (D.roots s) ∧ Function.Injective (pairSums (D.roots s 0))) ∧
  (D.letters.map (fun a => (a.side,a.time))).Nodup ∧
  ∀ a ∈ D.letters, a.time ∈ Set.Ioo (0:ℝ) 1 ∧ a.first ≠ a.second ∧
    a.left.val + 1 = a.right.val ∧
    (D.roots a.side a.time a.first).re = (D.roots a.side a.time a.second).re


namespace Diagram
variable {b d : ℕ} (D : Diagram b d)
def regular : Prop :=
  D.spanning ∧
  (∀ i, (D.edge i).1 ≠ (D.edge i).2) ∧ (∀ s, D.sheet s b = s) ∧
  ∀ T ∈ D.loops, T.regular ∧ ∀ i, (D.monodromy T i).perm = (D.base i).perm

end Diagram

/- The projected crossings of a plane curve along a real segment. -/
variable {b d : ℕ}

def degAtMost (f : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval (t:ℂ) = f t

lemma deg_const (c : ℂ) (n : ℕ) : degAtMost (fun _ => c) n :=
  ⟨C c, by simp, fun _ => by simp⟩

lemma deg_mul {f g : ℝ → ℂ} {p q n : ℕ} (hf : degAtMost f p)
    (hg : degAtMost g q) (h : p+q ≤ n) : degAtMost (fun t => f t*g t) n := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P*Q,(natDegree_mul_le).trans ((Nat.add_le_add hP hQ).trans h),fun t => by
    rw [eval_mul,eP,eQ]⟩

lemma deg_sub {f g : ℝ → ℂ} {n : ℕ} (hf : degAtMost f n)
    (hg : degAtMost g n) : degAtMost (fun t => f t-g t) n := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P-Q,(natDegree_sub_le _ _).trans (max_le hP hQ),fun t => by
    rw [eval_sub,eP,eQ]⟩

lemma deg_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) {n : ℕ}
    (hf : ∀ i ∈ s, degAtMost (f i) n) :
    degAtMost (fun t => ∑ i ∈ s, f i t) n := by
  classical
  have h : ∀ i : s, ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval (t:ℂ) = f i t :=
    fun i => hf i i.property
  choose P hP eP using h
  refine ⟨∑ i : s, P i, natDegree_sum_le_of_forall_le _ _ (fun i _ => hP i), fun t => ?_⟩
  rw [eval_finsetSum]
  simp only [eP]
  exact Finset.sum_attach s (fun i => f i t)

lemma deg_conjugate {f : ℝ → ℂ} {n : ℕ} (hf : degAtMost f n) :
    degAtMost (fun t => conj (f t)) n := by
  obtain ⟨P,hP,eP⟩ := hf
  refine ⟨P.map (starRingEnd ℂ),natDegree_map_le.trans hP,fun t => ?_⟩
  simpa only [Complex.conj_ofReal,eP] using eval_map_apply (p := P) (starRingEnd ℂ) (t:ℂ)

/-- Newton identities in the moving fiber, without choosing continuous labels. -/
lemma degree_psum {z : ℝ → Fin b → ℂ} (hz : segment z) (n : ℕ) :
    degAtMost (fun t => MvPolynomial.aeval (z t) (MvPolynomial.psum (Fin b) ℂ n)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 0
    · subst n
      simpa [MvPolynomial.psum] using (deg_const (b:ℂ) 0)
    simp only [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin b) ℂ n (Nat.pos_of_ne_zero he),
      map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast]
    refine deg_sub (deg_mul (deg_const _ 0) (show degAtMost _ n from hz n) (by omega)) ?_
    refine deg_sum _ _ (fun a ha => ?_)
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
    have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    obtain ⟨h1,h2⟩ := Set.mem_Ioo.mp hb
    exact deg_mul (deg_mul (deg_const _ 0) (show degAtMost _ a.1 from hz a.1) (n := a.1) (by omega))
      (ih a.2 (by omega)) (by omega)

lemma degree_power {z : ℝ → Fin b → ℂ} (hz : segment z) (n : ℕ) :
    degAtMost (fun t => ∑ i, z t i ^ n) n := by
  simpa only [MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X] using degree_psum hz n

def nodes {b : ℕ} (z : Fin b → ℂ) : Fin (b*b) → ℂ :=
  pairSums z ∘ finProdFinEquiv.symm

lemma moment_expansion (z : Fin b → ℂ) (n : ℕ) :
    (∑ i, nodes z i ^ n) =
    ∑ r ∈ Finset.range (n+1),
      ((∑ i, z i ^ r) * conj (∑ i, z i ^ (n-r))) * (n.choose r : ℂ) := by
  rw [show (∑ i, nodes z i ^ n) = ∑ ij : Fin b × Fin b, (z ij.1 + conj (z ij.2))^n from
    Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin b × Fin b => (z ij.1 + conj (z ij.2))^n)]
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum,Finset.sum_mul_sum,Fintype.sum_prod_type]
  simp only [map_pow,Finset.sum_mul]

lemma degree_moment {z : ℝ → Fin b → ℂ} (hz : segment z) (n : ℕ) :
    degAtMost (fun t => ∑ i, nodes (z t) i ^ n) n := by
  simp_rw [moment_expansion]
  refine deg_sum _ _ (fun r hr => ?_)
  have hr' := mem_range.mp hr
  exact deg_mul (deg_mul (degree_power hz r) (deg_conjugate (degree_power hz (n-r)))
    (n := n) (by omega)) (deg_const _ 0) (by omega)

lemma deg_det {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ[X])
    (h : ∀ i j, (P i j).natDegree ≤ i.val+j.val) :
    P.det.natDegree ≤ n*(n-1) := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h (σ i) i).trans ?_)
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i : Fin n => i.val)]
  rw [← mul_two, ← Finset.sum_range (fun i => i)]
  exact (Finset.sum_range_id_mul_two n).le

lemma moving_discriminant {z : ℝ → Fin b → ℂ} (hz : segment z) :
    ∃ p : ℂ[X], p.natDegree ≤ b*b*(b*b-1) ∧
      ∀ t : ℝ, p.eval (t:ℂ) = (vandermonde (nodes (z t))).det ^ 2 := by
  have h : ∀ n, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ t : ℝ, p.eval (t:ℂ) = ∑ i, nodes (z t) i ^ n := degree_moment hz
  choose P hP eP using h
  let M : Matrix (Fin (b*b)) (Fin (b*b)) ℂ[X] := Matrix.of (fun i j => P (i.val+j.val))
  refine ⟨M.det,deg_det M (fun i j => hP (i.val+j.val)),fun t => ?_⟩
  let V := vandermonde (nodes (z t))
  have ha : (evalRingHom (t:ℂ)).mapMatrix M = Vᵀ * V := by
    ext i j
    simp only [M,V,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,coe_evalRingHom,
      Matrix.mul_apply,Matrix.transpose_apply,vandermonde_apply, eP,pow_add]
  change evalRingHom (t:ℂ) M.det = V.det ^ 2
  rw [RingHom.map_det,ha,det_mul,det_transpose,pow_two]

lemma finite_crossings {z : ℝ → Fin b → ℂ} (hz : segment z)
    (hg : Function.Injective (pairSums (z 0))) :
    ∃ s : Finset ℝ, s.card ≤ b*b*(b*b-1) ∧ ∀ (t : ℝ) i j,
      i ≠ j → (z t i).re = (z t j).re → t ∈ s := by
  classical
  obtain ⟨p,hp,e⟩ := moving_discriminant hz
  have hn : p ≠ 0 := by
    have inj : Function.Injective (nodes (z 0)) := hg.comp (finProdFinEquiv.symm.injective)
    have hn := pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
    rw [← e] at hn
    rintro h
    simp [h] at hn
  refine ⟨p.roots.toFinset.image Complex.re,
    card_image_le.trans ((Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hp)),
    fun t i j hij he => ?_⟩
  refine Finset.mem_image.mpr ⟨(t:ℂ),Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_),
    Complex.ofReal_re t⟩
  have he' : pairSums (z t) (i,i) = pairSums (z t) (j,j) := by
    simp [pairSums,Complex.add_conj,he]
  have hn' : ¬Function.Injective (nodes (z t)) := by
    intro hi
    have hf : (i,i) = (j,j) := finProdFinEquiv.injective
      (hi (by simp only [nodes,Function.comp_apply,Equiv.symm_apply_apply,he']))
    exact hij (congrArg Prod.fst hf)
  have hd := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hn')
  rw [Polynomial.IsRoot.def,e,hd]
  simp

lemma letter_bound (D : Braid b) (h : D.regular) :
    D.letters.length ≤ 3*(b*b*(b*b-1)) := by
  classical
  choose S hS eS using fun s => finite_crossings (h.1 s).1 (h.1 s).2
  let F := fun s : Fin 3 => (S s).image (fun t => (s,t))
  let P := D.letters.map (fun a => (a.side,a.time))
  have hp : P.toFinset ⊆ Finset.univ.biUnion F := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨_,hne,_,he⟩ := h.2.2 a ha
    exact mem_biUnion.mpr ⟨a.side,mem_univ _,mem_image.mpr
      ⟨a.time,eS a.side a.time _ _ hne he,rfl⟩⟩
  calc
    D.letters.length = P.length := by simp [P]
    _ = P.toFinset.card := (List.toFinset_card_of_nodup h.2.1).symm
    _ ≤ ∑ s, (F s).card := (card_le_card hp).trans card_biUnion_le
    _ ≤ ∑ _s : Fin 3, b*b*(b*b-1) := sum_le_sum fun s _ => card_image_le.trans (hS s)
    _ = _ := by simp

/- The linear system on lifted meridians. -/
lemma sign_le_one (D : Diagram b d) (i : Fin b) (s : Fin d) :
    |D.sign i s| ≤ 1 := by
  unfold Diagram.sign
  split_ifs <;> simp

lemma base_bound (D : Diagram b d) (i : Fin b) (s : Fin d) (j : Fin b) :
    |(D.base i).row s j| ≤ 1 := by
  simp only [Diagram.base]
  split
  · exact sign_le_one D i s
  · simp

def Lift.bound (V : Lift b d) (m : ℤ) : Prop := ∀ s j, |V.row s j| ≤ m

lemma Lift.bound_rev {V : Lift b d} {m : ℤ} (h : V.bound m) : V.rev.bound m := by
  intro s j
  simpa only [Lift.rev,Pi.neg_apply,abs_neg] using h (V.perm.symm s) j

lemma Lift.bound_add {V W : Lift b d} {m n : ℤ} (hV : V.bound m) (hW : W.bound n) :
    (V.thenWord W).bound (m+n) := by
  intro s j
  exact (abs_add_le _ _).trans (add_le_add (hV s j) (hW (V.perm s) j))

lemma step_bound (V : Fin b → Lift b d) (a : Crossing b) {m : ℤ} (hm : 0 ≤ m)
    (hV : ∀ i, (V i).bound m) (i : Fin b) : (step V a i).bound (3*m) := by
  have h1 (j : Fin b) : (V j).bound (3*m) := fun s k => (hV j s k).trans (by omega)
  have h2 := Lift.bound_add (Lift.bound_add (hV a.left) (hV a.right))
    (Lift.bound_rev (hV a.left))
  have h3 := Lift.bound_add (Lift.bound_add (Lift.bound_rev (hV a.right)) (hV a.left))
    (hV a.right)
  rw [show m+m+m = 3*m by ring] at h2 h3
  unfold step
  dsimp only
  split_ifs <;> first | exact h2 | exact h3 | apply h1

lemma word_bound (V : Fin b → Lift b d) (w : List (Crossing b))
    {m : ℤ} (hm : 0 ≤ m) (hV : ∀ i, (V i).bound m) (i : Fin b) :
    (w.foldl step V i).bound (3^w.length*m) := by
  induction w generalizing m V with
  | nil => simpa using hV i
  | cons a w ih =>
    rw [List.foldl_cons,List.length_cons,pow_succ,mul_assoc]
    exact ih _ (by positivity) (step_bound V a hm hV)

lemma single_estimate (i j : Fin b) : |(Pi.single i (1:ℤ) : Chain b) j| ≤ 1 := by
  simp only [Pi.single_apply]
  split <;> simp

lemma stretch_ge (b : ℕ) : (1:ℤ) ≤ stretch b := by
  unfold stretch
  push_cast
  have h : 0 ≤ (3:ℤ) ^ (3*(b*b*(b*b-1))) := by positivity
  omega

lemma equation_bound (D : Diagram b d) (h : D.regular) (r : Chain b)
    (hr : r ∈ D.relations) (j : Fin b) : |r j| ≤ stretch b := by
  rcases hr with ⟨i,_,rfl⟩|⟨s,rfl⟩|⟨T,hT,i,s,rfl⟩
  · exact (single_estimate i j).trans (stretch_ge b)
  · exact (sign_le_one D j (D.sheet s j.val)).trans (stretch_ge b)
  · have hw := word_bound D.base T.letters (m := 1) zero_le_one (base_bound D) i s j
    rw [mul_one] at hw
    have hd : (3:ℤ) ^ T.letters.length ≤ 3 ^ (3*(b*b*(b*b-1))) :=
      pow_le_pow_right₀ (by decide) (letter_bound T (h.2.2.2 T hT).1)
    rw [Pi.sub_apply]
    unfold stretch
    push_cast
    exact (abs_sub _ _).trans (add_le_add (hw.trans hd) (base_bound D i s j))

/- Bounded integral witnesses for a homogeneous system. -/
abbrev Square (b : ℕ) := Matrix (Fin b) (Fin b) ℤ

lemma estimate_det (A : Square b) (H : ℤ) (h : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ b.factorial * H^b := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin b), H^b := by
      apply sum_le_sum
      intro σ _
      have hn : |∏ i, A (σ i) i| ≤ H^b := by
        rw [Finset.abs_prod]
        simpa using (Finset.prod_le_prod (s := univ) (f := fun i => |A (σ i) i|)
          (g := fun _ => H) (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simpa [he] using hn
    _ = _ := by simp [Fintype.card_perm]

lemma estimate_cofactor (A : Square b) (h : ∀ i j, |A i j| ≤ stretch b) (i j : Fin b) :
    |A.adjugate i j| ≤ minorSize b := by
  rw [Matrix.adjugate_apply]
  unfold minorSize
  push_cast
  apply estimate_det
  intro p q
  rw [Matrix.updateRow_apply]
  split
  · exact (single_estimate i q).trans (stretch_ge b)
  · exact h p q

lemma row_expansion (A : Square b) (j : Fin b) (r : Chain b) :
    (A.updateRow j r).det = r ⬝ᵥ (A.adjugateᵀ j) := by
  rw [← det_transpose,← Matrix.updateCol_transpose,← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec,← Matrix.adjugate_transpose]
  exact dotProduct_comm _ _

/-- Complete as many equations as possible to a nonsingular bounded matrix.
Every unused slot then supplies a column of the adjugate in the kernel. -/
lemma complete_equations (D : Diagram b d) (h : D.regular) :
    ∃ A : Square b, A.det ≠ 0 ∧ (∀ i j, |A i j| ≤ stretch b) ∧
      ∀ j, A j ∈ D.relations ∨ D.admissible (A.adjugateᵀ j) := by
  classical
  let ok (s : Finset (Fin b)) := ∃ A : Square b, A.det ≠ 0 ∧
    (∀ i j, |A i j| ≤ stretch b) ∧ ∀ i ∈ s, A i ∈ D.relations
  have base : ok ∅ := by
    refine ⟨1, by simp, fun i j => ?_, by simp⟩
    rw [Matrix.one_apply]
    split
    · simpa using stretch_ge b
    · have := stretch_ge b
      simp
  let good := Finset.univ.filter ok
  have hn : good.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, base⟩⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image good Finset.card hn
  obtain ⟨A,hA,hsize,hr⟩ := (mem_filter.mp hs).2
  refine ⟨A,hA,hsize,fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact Or.inl (hr j hj)
  right
  intro r hrel
  rw [← row_expansion]
  by_contra he
  have hnew : ok (insert j s) := by
    refine ⟨A.updateRow j r,he,fun i k => ?_,fun i hi => ?_⟩
    · rw [Matrix.updateRow_apply]
      split
      · exact equation_bound D h r hrel k
      · exact hsize i k
    · rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [updateRow_self]
        exact hrel
      · rw [updateRow_ne (show i ≠ j from fun h' => hj (h' ▸ hi))]
        exact hr i hi
  have hbad := hmax _ (mem_filter.mpr ⟨mem_univ _,hnew⟩)
  rw [card_insert_of_notMem hj] at hbad
  omega

lemma decompose (A : Square b) (x : Chain b) :
    (∑ j, (A *ᵥ x) j • (A.adjugateᵀ j)) = A.det • x := by
  calc
    _ = A.adjugate *ᵥ (A *ᵥ x) := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply]
      change (∑ j, (A *ᵥ x) j * A.adjugate i j) = ∑ j, A.adjugate i j * (A *ᵥ x) j
      apply Finset.sum_congr rfl
      intros
      exact mul_comm _ _
    _ = _ := by rw [mulVec_mulVec,Matrix.adjugate_mul,smul_mulVec,one_mulVec]

/-- No basis choice and no assumed bound on the coefficients of a basis. -/
lemma bounded_detect (D : Diagram b d) (h : D.regular)
    (f : Chain b →+ ℤ) (x : Chain b) (hx : D.admissible x) (hf : f x ≠ 0) :
    ∃ z, D.admissible z ∧ f z ≠ 0 ∧ ∀ i, |z i| ≤ minorSize b := by
  obtain ⟨A,hA,hsize,hr⟩ := complete_equations D h
  by_contra! bad
  have hn : f (A.det • x) ≠ 0 := by
    rw [map_zsmul,smul_eq_mul]
    exact mul_ne_zero hA hf
  apply hn
  rw [← decompose,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_zsmul,smul_eq_mul]
  rcases hr j with hj|hj
  · exact mul_eq_zero_of_left (hx (A j) hj) _
  · exact mul_eq_zero_of_right _ (by
      by_contra ne
      obtain ⟨i,hi⟩ := bad (A.adjugateᵀ j) hj ne
      exact (estimate_cofactor A hsize i j).not_gt hi)

/- The area formula on the d faces. -/
lemma area_flip (D : Diagram b d) (x y : Chain b) :
    D.area x y = - D.area y x := by
  unfold Diagram.area
  simp only [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> ring

lemma area_add (D : Diagram b d) (x y z : Chain b) :
    D.area (x+y) z = D.area x z + D.area y z := by
  unfold Diagram.area
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split <;> ring

def testArea (D : Diagram b d) (y : Chain b) : Chain b →+ ℤ where
  toFun x := D.area x y
  map_zero' := by simp [Diagram.area]
  map_add' x z := area_add D x z y

lemma area_change (D : Diagram b d) (x y : Chain b) (a c e f : ℤ) :
    D.area (a • x + c • y) (e • x + f • y) = (a*f-c*e)*D.area x y := by
  unfold Diagram.area
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> ring

lemma area_abs (D : Diagram b d) (x y : Chain b) (H : ℤ)
    (hx : ∀ i, |x i| ≤ H) (hy : ∀ i, |y i| ≤ H) :
    |D.area x y| ≤ d * (b:ℤ)^2 * (2*H^2) := by
  have hsign (s : Fin d) (i : Fin b) : |D.incident s i| ≤ 1 :=
    sign_le_one D i (D.sheet s i.val)
  have hterm (s : Fin d) (i j : Fin b) :
      |if i < j then D.incident s i * D.incident s j * (x i*y j-y i*x j) else 0| ≤ 2*H^2 := by
    split
    · rw [abs_mul,abs_mul]
      have hh : 0 ≤ H := (abs_nonneg _).trans (hx i)
      have ha : |x i*y j-y i*x j| ≤ H*H + H*H := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · exact mul_le_mul (hx i) (hy j) (abs_nonneg _) hh
        · exact mul_le_mul (hy i) (hx j) (abs_nonneg _) hh
      have hs : |D.incident s i| * |D.incident s j| ≤ 1*1 :=
        mul_le_mul (hsign s i) (hsign s j) (abs_nonneg _) zero_le_one
      exact (mul_le_mul hs ha (abs_nonneg _) (by decide)).trans (by ring_nf; exact le_rfl)
    · simp
      positivity
  unfold Diagram.area
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s : Fin d, ∑ _i : Fin b, ∑ _j : Fin b, 2*H^2 := by
      refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun j _ => hterm s i j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

lemma basis_bound (D : Diagram b d) (h : D.regular) (x y : Chain b)
    (hxy : D.basisPair x y) :
    |D.area x y| ≤ d * (b:ℤ)^2 * (2 * (minorSize b : ℤ)^2) := by
  by_cases he : D.area x y = 0
  · rw [he,abs_zero]
    positivity
  obtain ⟨u,hu,h1,hus⟩ := bounded_detect D h (testArea D y) x hxy.1 he
  change D.area u y ≠ 0 at h1
  have h2 : D.area y u ≠ 0 := by
    rw [area_flip]
    exact neg_ne_zero.mpr h1
  obtain ⟨v,hv,h3,hvs⟩ := bounded_detect D h (testArea D u) y hxy.2.1 h2
  change D.area v u ≠ 0 at h3
  refine le_trans ?_ (area_abs D v u (minorSize b) hvs hus)
  obtain ⟨a,c,hv'⟩ := hxy.2.2.1 _ hv
  obtain ⟨e,f,hu'⟩ := hxy.2.2.1 _ hu
  rw [hv',hu',area_change] at h3 ⊢
  have h4 : a*f-c*e ≠ 0 := left_ne_zero_of_mul h3
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by have h := abs_pos.mpr h4; omega)

lemma diagram_estimate (k g : ℕ) (hg : 2 ≤ g) (D : Diagram (80*k) (25*k))
    (x y : Chain (80*k)) (hD : D.regular) (hB : D.basisPair x y)
    (hg' : |D.area x y| = 20*((g:ℤ)-1)) : g ≤ bound k := by
  have ha := basis_bound D hD x y hB
  rw [hg'] at ha
  have h : 10 * (g-1) ≤ 25*k * (80*k)^2 * minorSize (80*k) ^ 2 := by
    have ha' : 10 * ((g:ℤ)-1) ≤ ((25*k:ℕ):ℤ) * ((80*k:ℕ):ℤ)^2 * (minorSize (80*k) : ℤ)^2 := by
      linarith
    exact_mod_cast (show 10 * ((g-1:ℕ):ℤ) ≤
      ((25*k:ℕ):ℤ) * ((80*k:ℕ):ℤ)^2 * (minorSize (80*k) : ℤ)^2 by
        rw [Int.natCast_sub (by omega : 1 ≤ g), Nat.cast_one]
        exact ha')
  unfold bound
  dsimp
  omega

/- Specialize the geometric presentation. -/
lemma coefficient_restrict {P : Pencil b} (hP : P.generic) {T : Braid b}
    (hT : T.tracks P) (s : Fin 3) : segment (T.roots s) := by
  intro j
  let v := T.vertex s
  let w := T.vertex (s+1) - T.vertex s
  let q : ℂ[X] := C v + C w * X
  have hd : q.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    simp
  refine ⟨(P.c j).comp q,?_,fun t => ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul (hP.2.1 j) hd).trans (by simp)
  · rw [eval_comp]
    have hv : q.eval (t:ℂ) = T.path s t := by simp [q,v,w,Braid.path]
    rw [hv]
    exact (hT.2.1 s).1 t j

lemma tracks_regular (P : Pencil b) (hP : P.generic) (T : Braid b)
    (hT : T.tracks P) : T.regular := by
  refine ⟨fun s => ⟨coefficient_restrict hP hT s, (hT.2.1 s).2.2.2⟩, hT.2.2.1, fun a ha => ?_⟩
  obtain ⟨h1,h2,h3,h4,_⟩ := hT.2.2.2.2.1 a ha
  exact ⟨h1,h2,h3,h4⟩

lemma presents_regular (P : Pencil b) (D : Diagram b d) (hp : D.presents P) : D.regular := by
  obtain ⟨hP,hS,hE,hC,hT,_⟩ := hp
  exact ⟨hS,hE,hC,fun T ht => ⟨tracks_regular P hP T (hT T ht).1,(hT T ht).2.1⟩⟩

lemma explicit_bound (k g : ℕ) (h : albaneseGenus k g) : g ≤ bound k := by
  obtain ⟨_,hg,n,Y,P,D,x,y,_,_,_,hp,hb,ha⟩ := h
  exact diagram_estimate k g hg D x y (presents_regular P D hp) hb ha

end
end OMA.S_mo_49169

open OMA.S_mo_49169

theorem OMA.solution : type_of% @OMA.S_mo_49169.main := by
  exact explicit_bound
