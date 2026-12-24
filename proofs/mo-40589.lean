import OMAStatements.S_mo_40589
open OMA.S_mo_40589 Matrix Set
namespace Counter
abbrev M := RealMatrix 3
abbrev U := RealGL 3

def S : Subgroup U where
  carrier := {g | (g.val).det = 1}
  one_mem' := det_one
  mul_mem' {x y} hx hy := by
    change x.val.det = 1 at hx
    change y.val.det = 1 at hy
    change (x.val * y.val).det = 1
    rw [det_mul, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change x.val.det = 1 at hx
    change x.inv.det = 1
    simpa [det_mul, hx] using congrArg Matrix.det x.val_inv

def K : Subgroup U where
  carrier := {g | g ∈ S ∧ star g = g⁻¹}
  one_mem' := ⟨S.one_mem, by simp⟩
  mul_mem' {x y} hx hy := ⟨S.mul_mem hx.1 hy.1, by rw [star_mul, hx.2, hy.2, _root_.mul_inv_rev]⟩
  inv_mem' {x} hx := ⟨S.inv_mem hx.1, by rw [star_inv, hx.2]⟩

def C (A : Subgroup U) := (Subgroup.connectedComponentOfOne A).map A.subtype

lemma ce (A : Subgroup U) : (C A : Set U) = connectedComponentIn (A : Set U) 1 :=
  (connectedComponentIn_eq_image (show (1 : U) ∈ (A : Set U) from A.one_mem)).symm

lemma sub (A : Subgroup U) : C A ≤ A := by
  intro x hx
  exact connectedComponentIn_subset _ _ (ce A ▸ (show x ∈ (C A : Set U) from hx) : x ∈ connectedComponentIn (A : Set U) 1)

lemma into {A : Subgroup U} {T : Set U} (ht : IsPreconnected T) (h : 1 ∈ T)
    (hs : T ⊆ A) : T ⊆ C A := by
  rw [ce]
  exact ht.subset_connectedComponentIn h hs

lemma closedC {A : Subgroup U} (ha : IsClosed (A : Set U)) : IsClosed (C A : Set U) := by
  rw [ce, connectedComponentIn_eq_image (show (1 : U) ∈ (A : Set U) from A.one_mem)]
  exact ha.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

lemma conn (A : Subgroup U) : IsConnected (C A : Set U) :=
  ⟨⟨1, (C A).one_mem⟩, by rw [ce]; exact isPreconnected_connectedComponentIn⟩

lemma sc : IsClosed (S : Set U) :=
  isClosed_eq (show Continuous (fun x : U => x.val.det) by fun_prop) continuous_const

lemma kc : IsClosed (K : Set U) :=
  sc.inter (isClosed_eq (show Continuous (star : U → U) by fun_prop) continuous_inv)

lemma stable (A : Subgroup U) (ha : ∀ g ∈ A, star g ∈ A) : IsCartanStable (C A) := by
  intro g hg
  exact into (A := A) ((conn A).2.image star (by fun_prop))
    ⟨1, (C A).one_mem, star_one _⟩ (image_subset_iff.mpr fun x hx => ha x (sub A hx))
    ⟨_, (C A).inv_mem hg, rfl⟩

lemma alg : IsRealAlgebraicSubgroup S := by
  open MvPolynomial in
    refine ⟨{(of fun i j : Fin 3 => X (Sum.inl (i,j))).det - 1}, ?_⟩
    intro g
    change g.val.det = 1 ↔ _
    simp [det_fin_three, sub_eq_zero]

lemma tr (x : U) : (star x).val = x.valᵀ := by simp [Matrix.star_eq_conjTranspose]

lemma stS (x : U) (hx : x ∈ S) : star x ∈ S := by
  change (star x).val.det = 1
  rw [tr, det_transpose]
  exact hx

lemma stK (x : U) (hx : x ∈ K) : star x ∈ K := by
  rw [show star x = x⁻¹ from hx.2]
  exact K.inv_mem hx

lemma compactK : IsCompact (K : Set U) := by
  have he : Topology.IsClosedEmbedding (Units.embedProduct M) :=
    Units.isClosedEmbedding_embedProduct
  apply he.isCompact_iff.mpr
  have box : IsCompact (Icc (fun _ _ : Fin 3 => (-1 : ℝ)) (fun _ _ => 1)) := isCompact_Icc
  apply (box.image (show Continuous (fun x : M => (x, MulOpposite.op xᵀ)) by fun_prop)).of_isClosed_subset
    (he.isClosedMap _ kc)
  rintro _ ⟨x,hx,rfl⟩
  have e : x.valᵀ = x.inv := (tr x).symm.trans (congrArg Units.val (show star x = x⁻¹ from hx.2))
  refine ⟨x.val, ?_, by dsimp only; rw [e]; rfl⟩
  have bd (i j : Fin 3) : x.val i j ^ 2 ≤ 1 := by
    have h := congrArg (fun m : M => m i i) (show x.val * x.valᵀ = 1 by rw [e]; exact x.val_inv)
    simp [mul_apply, ← sq] at h
    exact (Finset.single_le_sum (f := fun k => x.val i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq h
  constructor <;> intro i j
  · change -1 ≤ x.val i j
    nlinarith [bd i j]
  · change x.val i j ≤ 1
    nlinarith [bd i j]

lemma path {A : Subgroup U} (f : ℝ → U) (hf : Continuous f) (h0 : f 0 = 1)
    (ha : ∀ t, f t ∈ A) (t : ℝ) : f t ∈ C A :=
  into (isPreconnected_range hf) ⟨0,h0⟩ (range_subset_iff.mpr ha) (mem_range_self t)

def shear (t : ℝ) : U :=
  ⟨!![1,t,0;0,1,0;0,0,1], !![1,-t,0;0,1,0;0,0,1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ, one_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ, one_apply]⟩

lemma sh (t : ℝ) : shear t ∈ C S := by
  apply path shear _ _ _ t
  · apply Units.continuous_iff.mpr
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [Function.comp_def, shear] <;> fun_prop
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, one_apply]
  · intro u
    change (shear u).val.det = 1
    simp [shear, det_fin_three]

noncomputable section

def c (t : ℝ) := (1-t^2)/(1+t^2)
def s (t : ℝ) := 2*t/(1+t^2)
lemma cs (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
  unfold c s
  field_simp
  ring

def R0 (t : ℝ) : M := !![c t,-s t,0;s t,c t,0;0,0,1]

lemma ort0 (t : ℝ) : R0 t * (R0 t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R0, mul_apply, Fin.sum_univ_succ, one_apply] <;> nlinarith [cs t]

def r0 (t : ℝ) : U :=
  ⟨R0 t, (R0 t)ᵀ, ort0 t, mul_eq_one_comm.mp (ort0 t)⟩

lemma mem0 (t : ℝ) : r0 t ∈ C K := by
  apply path r0 _ _ _ t
  · have hr : Continuous R0 := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [R0, c, s] <;> fun_prop (disch := intro x; positivity)
    exact Units.continuous_iff.mpr ⟨hr, hr.matrix_transpose⟩
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r0, R0, c, s, one_apply]
  · intro u
    refine ⟨?_, Units.ext (tr _)⟩
    change (R0 u).det = 1
    simp [R0, det_fin_three]
    nlinarith [cs u]

def R1 (t : ℝ) : M := !![1,0,0;0,c t,-s t;0,s t,c t]

lemma ort1 (t : ℝ) : R1 t * (R1 t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R1, mul_apply, Fin.sum_univ_succ, one_apply] <;> nlinarith [cs t]

def r1 (t : ℝ) : U :=
  ⟨R1 t, (R1 t)ᵀ, ort1 t, mul_eq_one_comm.mp (ort1 t)⟩

lemma mem1 (t : ℝ) : r1 t ∈ C K := by
  apply path r1 _ _ _ t
  · have hr : Continuous R1 := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [R1, c, s] <;> fun_prop (disch := intro x; positivity)
    exact Units.continuous_iff.mpr ⟨hr, hr.matrix_transpose⟩
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [r1, R1, c, s, one_apply]
  · intro u
    refine ⟨?_, Units.ext (tr _)⟩
    change (R1 u).det = 1
    simp [R1, det_fin_three]
    nlinarith [cs u]

lemma v2 {α : Type} (x : α) (f : Fin 2 → α) : vecCons x f (2 : Fin 3) = f 1 := rfl

structure Good (T : Set M) : Prop where
  comm : ∀ X ∈ T, ∀ Y ∈ T, X * Y = Y * X
  inv : ∀ g ∈ C K, ∀ X ∈ T, g.val * X * g.inv ∈ T

def diffSet (T : Set M) := {Z | ∃ X ∈ T, ∃ Y ∈ T, Z = X - Y}

variable {T : Set M}

lemma Good.diff (h : Good T) : Good (diffSet T) := by
  constructor
  · rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨a,ha,b,hb,rfl⟩
    simp only [sub_mul, mul_sub, h.comm x hx a ha, h.comm x hx b hb, h.comm y hy a ha, h.comm y hy b hb]
    abel
  · rintro g hg _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨_, h.inv g hg x hx, _, h.inv g hg y hy, by rw [mul_sub, sub_mul]⟩

def P (X : M) : M := !![X 2 2,X 2 0,X 2 1; X 0 2,X 0 0,X 0 1; X 1 2,X 1 0,X 1 1]

lemma Good.cyc (h : Good T) (X : M) (hx : X ∈ T) : P X ∈ T := by
  have e : P X = (r0 1 * r1 1).val * X * (r0 1 * r1 1).inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Units.inv_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num [v2, P, r0, r1, R0, R1, c, s, mul_apply, Fin.sum_univ_succ]
  rw [e]
  exact h.inv _ ((C K).mul_mem (mem0 _) (mem1 _)) _ hx

def D (X : M) : M := !![0,0,2*X 0 2;0,0,2*X 1 2;2*X 2 0,2*X 2 1,0]

lemma Good.first (h : Good T) (X : M) (hx : X ∈ T) : D X ∈ diffSet T := by
  refine ⟨X,hx,_,h.inv _ ((C K).mul_mem (mem0 1) (mem0 1)) _ hx, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul, Units.inv_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num [v2, D, r0, R0, c, s, mul_apply, Fin.sum_univ_succ] <;> ring!

def E (X : M) : M := !![0,0,4*X 0 2;0,0,0;4*X 2 0,0,0]

lemma Good.second (h : Good T) (X : M) (hx : X ∈ T) : E X ∈ diffSet (diffSet T) := by
  have hd := h.first X hx
  refine ⟨_,hd,_,h.diff.inv _ ((C K).mul_mem (mem1 1) (mem1 1)) _ hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul, Units.inv_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num [v2, D, E, r1, R1, c, s, mul_apply, Fin.sum_univ_succ] <;> ring!

lemma Good.zero (h : Good T) (X : M) (hx : X ∈ T) : X 0 2 = 0 ∧ X 2 0 = 0 := by
  have he := h.second X hx
  have eq := h.diff.diff.comm _ he _ (h.diff.diff.cyc _ he)
  have a := congrArg (fun m : M => m 1 2) eq
  have b := congrArg (fun m : M => m 2 1) eq
  simp only [Units.val_mul, Units.inv_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ] at a b
  norm_num [v2, P,E] at a b
  exact ⟨a,b⟩

lemma Good.off (h : Good T) (X : M) (hx : X ∈ T) : X 0 1 = 0 ∧ X 1 0 = 0 :=
  (h.zero _ (h.cyc _ (h.cyc X hx))).symm

lemma Good.diag (h : Good T) (X : M) (hx : X ∈ T) : X 0 0 = X 1 1 := by
  obtain ⟨a,b⟩ := h.off X hx
  have e := (h.off _ (h.inv _ (mem0 2) X hx)).1
  simp only [Matrix.mul_apply, Fin.sum_univ_succ] at e
  norm_num [r0,R0,c,s,v2,a,b] at e
  linarith

lemma Good.one (h : Good T) (X : M) (hx : X ∈ T) (hd : X.det = 1) : X = 1 := by
  obtain ⟨a,b⟩ := h.zero X hx
  obtain ⟨d,e⟩ := h.off X hx
  have f : X 2 1 = 0 := (h.zero _ (h.cyc X hx)).1
  have g : X 1 2 = 0 := (h.zero _ (h.cyc X hx)).2
  have i := h.diag X hx
  have j : X 2 2 = X 0 0 := h.diag _ (h.cyc X hx)
  rw [det_fin_three, a,b,d,e,f,g,j,i] at hd
  have k : X 1 1 = 1 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    linarith
  have l := j.trans (i.trans k)
  ext u v
  fin_cases u <;> fin_cases v <;> norm_num [one_apply, a,b,d,e,f,g,j,i,k] <;> assumption

lemma sem {A : Subgroup U} (hc : IsClosed (A : Set U)) (ha : A ≤ S) (hk : C K ≤ C A) :
    IsConnectedSemisimple (C A) := by
  refine ⟨closedC hc, conn A, ?_⟩
  intro N hn _ _ hs
  have step (B : Subgroup (C A)) (hb : B.Normal) (he : ⁅B,B⁆ = ⊥) : B = ⊥ := by
    let T : Set M := {X | ∃ x ∈ B, (x : U).val = X}
    have ht : Good T := by
      constructor
      · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        have eq : x * y = y * x := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp he) hy x hx
        exact congrArg (fun z : C A => (z : U).val) eq
      · rintro g hg _ ⟨x,hx,rfl⟩
        exact ⟨_, hb.conj_mem x hx ⟨g,hk hg⟩, rfl⟩
    apply eq_bot_iff.mpr
    intro x hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (Units.ext (ht.one _ ⟨x,hx,rfl⟩ (ha (sub A x.property)))))
  obtain ⟨n,h⟩ := hs.solvable
  have base : (⊤ : Subgroup N).map N.subtype = N := by
    ext x
    exact ⟨by rintro ⟨y,_,rfl⟩; exact y.property, fun hx => ⟨⟨x,hx⟩, trivial, rfl⟩⟩
  have normal (m : ℕ) : ((derivedSeries N m).map N.subtype).Normal := by
    induction m with
    | zero => simpa [derivedSeries_zero, base] using hn
    | succ m ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_normal _ _
  have z : (derivedSeries N n).map N.subtype = ⊥ := by rw [h, Subgroup.map_bot]
  clear h
  induction n with
  | zero => simpa [derivedSeries_zero, base] using z
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator] at z
    apply ih
    exact step _ (normal n) z

lemma central : HasCompactCentralizer (C K) (C S) := by
  have e : Subgroup.centralizer (C K : Set U) ⊓ C S = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have ht : Good {x.val} := by
      constructor
      · rintro _ rfl _ rfl
        rfl
      · rintro g hg _ rfl
        have h : g * x = x * g := hx.1 g hg
        have eq : g * x * g⁻¹ = x := by rw [h, mul_inv_cancel_right]
        exact congrArg Units.val eq
    exact Subgroup.mem_bot.mpr (Units.ext (ht.one _ rfl (sub S hx.2)))
  unfold HasCompactCentralizer
  rw [e]
  exact isCompact_singleton

lemma trivialC (A : Subgroup U) : HasCompactCentralizer ⊥ A ↔ IsCompact (A : Set U) := by
  have e : Subgroup.centralizer ((⊥ : Subgroup U) : Set U) = ⊤ := by
    apply top_unique
    intro x _ y hy
    rw [Subgroup.mem_bot.mp hy, one_mul, mul_one]
  unfold HasCompactCentralizer
  rw [e, top_inf_eq]

lemma noncompact : ¬ HasCompactCentralizer ⊥ (C S) := by
  intro h
  obtain ⟨b,hb⟩ := (((trivialC _).mp h).image
    (show Continuous (fun x : U => x.val 0 1) by fun_prop)).bddAbove
  have hle : b + 1 ≤ b := hb ⟨_, sh (b+1), rfl⟩
  linarith

lemma botSem : IsConnectedSemisimple (⊥ : Subgroup U) := by
  refine ⟨isClosed_singleton, isConnected_singleton, ?_⟩
  intro N _ _ _ _
  exact Subsingleton.elim _ _

end
end Counter
open Counter OMA.S_mo_40589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40589.main) := by
  intro h
  have ks : K ≤ S := fun _ hx => hx.1
  have inc : C K ≤ C S :=
    into (conn K).2 (C K).one_mem (show (C K : Set U) ⊆ S from (sub K).trans ks)
  have hc : HasCompactCentralizer ⊥ (C K) :=
    (trivialC _).mpr (compactK.of_isClosed_subset (closedC kc) (sub K))
  apply noncompact
  exact h 3 ⊥ (C K) (C S) bot_le inc ⟨S, alg, ce S⟩ botSem
    (sem kc ks le_rfl) (sem sc le_rfl inc)
    (by intro x hx; simp [Subgroup.mem_bot.mp hx]) (stable K stK) (stable S stS) hc central
