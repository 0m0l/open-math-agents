import OMAReductions.R_arxiv_2107_05744_R4

-- Step arxiv-2107.05744.R4.H3: hypothesis H3 of reduction arxiv-2107.05744.R4
-- Credit: @mjkang-estrella

-- Split
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

lemma split_charpoly (f : End K (U × W)) (r : End K U)
    (e : ∀ u, f (u,0) = (r u,0)) :
    f.charpoly = r.charpoly * ((snd K U W).comp (f.comp (inr K U W))).charpoly := by
  classical
  let q := (snd K U W).comp (f.comp (inr K U W))
  let s := (fst K U W).comp (f.comp (inr K U W))
  let a := Free.chooseBasis K U
  let b := Free.chooseBasis K W
  change _ = _ * q.charpoly
  rw [← charpoly_toMatrix r a, ← charpoly_toMatrix q b,
    ← charpoly_toMatrix f (a.prod b)]
  have h : LinearMap.toMatrix (a.prod b) (a.prod b) f =
      Matrix.fromBlocks (LinearMap.toMatrix a a r) (LinearMap.toMatrix b a s)
        0 (LinearMap.toMatrix b b q) := by
    ext i j
    cases i <;> cases j <;> simp [toMatrix_apply,Basis.prod_apply,e,s,q]
  rw [h,Matrix.charpoly_fromBlocks_zero₂₁]

lemma isRoot_of_dual (f : End K W) (l : W →ₗ[K] K) (a : K)
    (nonzero : ∃ w, l w ≠ 0) (e : ∀ w, l (f w) = a * l w) : f.charpoly.IsRoot a := by
  rw [←Module.End.hasEigenvalue_iff_isRoot_charpoly,Module.End.hasEigenvalue_iff]
  intro h
  have inj : Function.Injective (f - a • LinearMap.id : End K W) := by
    apply LinearMap.ker_eq_bot.mp
    convert h using 1
    ext w
    simp [LinearMap.mem_ker,sub_eq_zero]
  obtain ⟨w,hw⟩ := nonzero
  obtain ⟨z,rfl⟩ := LinearMap.injective_iff_surjective.mp inj w
  apply hw
  simp [e]

lemma eval_quotient (f : End K V) (r : End K U) (i : U →ₗ[K] V)
    (hi : Function.Injective i) (e : ∀ u, f (i u) = i (r u)) (l : V →ₗ[K] K) (a : K)
    (zero : ∀ u, l (i u) = 0) (nonzero : ∃ v, l v ≠ 0)
    (el : ∀ v, l (f v) = a * l v) :
    ∃ q : Polynomial K, q.Monic ∧ q.natDegree + finrank K U = finrank K V ∧
      f.charpoly = r.charpoly * q ∧ q.IsRoot a := by
  classical
  obtain ⟨W,hW⟩ := (LinearMap.range i).exists_isCompl
  let w := ((LinearEquiv.ofInjective i hi).prodCongr (LinearEquiv.refl K W)).trans
    (Submodule.prodEquivOfIsCompl _ W hW)
  have wh (u : U) (v : W) : w (u,v) = i u + (v : V) := rfl
  have wh0 (u : U) : w (u,0) = i u := by simp [wh]
  let g := w.symm.conj f
  have gh (u : U) : g (u,0) = (r u,0) := by
    apply w.injective
    simp [g,LinearEquiv.conj_apply,wh0,e]
  let q := (snd K U W).comp (g.comp (inr K U W))
  refine ⟨q.charpoly,q.charpoly_monic,?_,?_,?_⟩
  · have h := w.finrank_eq
    rw [Module.finrank_prod] at h
    rw [charpoly_natDegree,add_comm,h]
  · rw [←w.symm.charpoly_conj f]
    exact split_charpoly g r gh
  · let L := l.comp W.subtype
    apply isRoot_of_dual q L
    · obtain ⟨v,hv⟩ := nonzero
      obtain ⟨⟨u,z⟩,rfl⟩ := w.surjective v
      rw [wh,map_add,zero,zero_add] at hv
      exact ⟨z,hv⟩
    · intro z
      have hc (b : U × W) : l (w b) = L b.2 := by
        obtain ⟨u,v⟩ := b
        rw [wh,map_add,zero,zero_add]
        rfl
      have t := el (w (0,z))
      have hg : w (g (0,z)) = f (w (0,z)) := by simp [g,LinearEquiv.conj_apply]
      rw [←hg,hc,hc] at t
      exact t

end SidonPencil
end

-- PencilCoef
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K U V W Ω : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def PolyFunc (x : Ω → K) (r : ℕ) (g : Ω → K) : Prop :=
  ∃ f : Polynomial K, f.natDegree ≤ r ∧ ∀ i, f.eval (x i) = g i

variable {x : Ω → K} {r s : ℕ} {g h : Ω → K}

lemma PolyFunc.mono (hg : PolyFunc x r g) (e : r ≤ s) : PolyFunc x s g := by
  obtain ⟨f,hf,h⟩ := hg
  exact ⟨f,hf.trans e,h⟩

lemma PolyFunc.const (a : K) : PolyFunc x r (fun _ => a) :=
  ⟨C a, by simp, fun i => eval_C⟩

lemma PolyFunc.sub (hg : PolyFunc x r g) (hh : PolyFunc x r h) :
    PolyFunc x r (fun i => g i - h i) := by
  obtain ⟨f,hf,ef⟩ := hg
  obtain ⟨l,hl,el⟩ := hh
  exact ⟨f-l,(natDegree_sub_le ..).trans (max_le hf hl),by simp [ef,el]⟩

lemma PolyFunc.mul (hg : PolyFunc x r g) (hh : PolyFunc x s h) :
    PolyFunc x (r+s) (fun i => g i * h i) := by
  obtain ⟨f,hf,ef⟩ := hg
  obtain ⟨l,hl,el⟩ := hh
  exact ⟨f*l,natDegree_mul_le.trans (Nat.add_le_add hf hl),by simp [ef,el]⟩

lemma PolyFunc.smul (a : K) (hg : PolyFunc x r g) : PolyFunc x r (fun i => a * g i) := by
  simpa using (PolyFunc.const (x:=x) (r:=0) a).mul hg

lemma polySum {ι : Type*} (s : Finset ι) (f : ι → Ω → K)
    (hp : ∀ j ∈ s, PolyFunc x r (f j)) : PolyFunc x r (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyFunc.const (x:=x) (r:=r) 0
  | @insert j s hj ih =>
    obtain ⟨a,ha,ea⟩ := hp j (mem_insert_self ..)
    obtain ⟨b,hb,eb⟩ := ih (fun k hk => hp k (mem_insert_of_mem hk))
    exact ⟨a+b,(natDegree_add_le ..).trans (max_le ha hb),by simp [ea,eb,hj]⟩

lemma polyProd {ι : Type*} (s : Finset ι) (f : ι → Ω → K)
    (hp : ∀ j ∈ s, PolyFunc x 1 (f j)) : PolyFunc x s.card (fun i => ∏ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyFunc.const (x:=x) (r:=0) 1
  | @insert j s hj ih =>
    have a := hp j (mem_insert_self ..)
    have b := ih (fun k hk => hp k (mem_insert_of_mem hk))
    simpa [hj,add_comm] using a.mul b

lemma polyDet {ι : Type*} [DecidableEq ι] [Fintype ι] (M : Ω → Matrix ι ι K)
    (hM : ∀ j k, PolyFunc x 1 (fun i => M i j k)) :
    PolyFunc x (Fintype.card ι) (fun i => (M i).det) := by
  simp only [Matrix.det_apply']
  apply polySum
  intro σ _
  apply PolyFunc.smul
  rw [←card_univ]
  exact polyProd _ (fun j i => M i (σ j) j) (fun j _ => hM _ _)

lemma polyChar (x : Ω → K) (A B : End K V) (r : ℕ) (hr : r ≤ finrank K V) :
    PolyFunc x r (fun i => (A + x i • B).charpoly.coeff (finrank K V - r)) := by
  classical
  let b := Free.chooseBasis K V
  have hs := finrank_eq_card_basis b
  simp only [←charpoly_toMatrix _ b, hs]
  have hc : r ≤ Fintype.card (Free.ChooseBasisIndex K V) := hs ▸ hr
  simp only [Matrix.charpoly_coeff_eq_sum_minors _ _ hc]
  apply PolyFunc.smul
  apply polySum
  intro t ht
  have eq : Fintype.card ↥t = r := by
    rw [Fintype.card_coe,(mem_powersetCard.mp ht).2]
  apply PolyFunc.mono _ eq.le
  apply polyDet
  intro j k
  refine ⟨C ((toMatrix b b A) j k) + X*C ((toMatrix b b B) j k), ?_,?_⟩
  · apply (natDegree_add_le ..).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  · intro i
    simp [Matrix.submatrix_apply]; ring

lemma peel (F G : Polynomial K) (hm : F.Monic)
    {m e r : ℕ} (eF : F.natDegree = m) (eG : G.natDegree = e) (hr : r ≤ e) :
    G.coeff (e-r) = (F*G).coeff (m+e-r) -
      ∑ j ∈ (Finset.range (m+e-r+1)).filter (fun j => e-r < j ∧ j ≤ e),
        F.coeff (m+e-r-j) * G.coeff j := by
  have hc : F.coeff m = 1 := by rw [←eF,coeff_natDegree,hm]
  rw [mul_comm F G,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => G.coeff i * F.coeff j)]
  have h := mem_range.mpr (show e-r < m+e-r+1 by omega)
  rw [← add_sum_erase _ _ h, show m+e-r-(e-r)=m by omega,hc,mul_one]
  have aux :
      (∑ j ∈ (Finset.range (m+e-r+1)).erase (e-r), G.coeff j * F.coeff (m+e-r-j)) =
      ∑ j ∈ (Finset.range (m+e-r+1)).filter (fun j => e-r < j ∧ j ≤ e),
        F.coeff (m+e-r-j) * G.coeff j := by
    symm
    rw [show (fun j => F.coeff (m+e-r-j) * G.coeff j) =
      (fun j => G.coeff j * F.coeff (m+e-r-j)) from funext (fun _ => mul_comm _ _)]
    apply sum_subset
    · intro j hj
      simp only [mem_filter,mem_range,mem_erase] at *
      omega
    · intro j hj hnot
      simp only [mem_filter,mem_range,mem_erase] at hj hnot
      rcases (show j < e-r ∨ e < j by omega) with h|h
      · rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < m+e-r-j by omega),mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < j by omega),zero_mul]
  rw [aux,add_sub_cancel_right]

lemma polyQuot (x : Ω → K) (A B : End K V) (R : End K U) (q : Ω → Polynomial K)
    (e : ℕ) (d : e + finrank K U = finrank K V) (deg : ∀ i, (q i).natDegree = e)
    (mul : ∀ i, (A + x i • B).charpoly = R.charpoly * q i)
    {r : ℕ} (hr : r ≤ e) :
    PolyFunc x r (fun i => (q i).coeff (e-r)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let m := finrank K U
    have eq (i : Ω) := peel R.charpoly (q i) R.charpoly_monic
      R.charpoly_natDegree (deg i) hr
    simp_rw [eq,←mul,show finrank K U+e = finrank K V by omega]
    apply PolyFunc.sub (polyChar x A B r (by omega))
    apply polySum
    intro j hj
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    apply PolyFunc.smul
    have hi := ih (e-j) (by omega) (by omega)
    rw [show e-(e-j)=j by omega] at hi
    exact hi.mono (by omega)

lemma curvePencil (x y : Ω → K) (A B : End K V) (R : End K U) (e : ℕ)
    (d : e+finrank K U=finrank K V) (I : Ω → U →ₗ[K] V)
    (hi : ∀ i, Function.Injective (I i))
    (rel : ∀ i u, (A+x i • B) (I i u) = I i (R u))
    (L : Ω → V →ₗ[K] K) (hl : ∀ i u, L i (I i u) = 0)
    (nz : ∀ i, ∃ v, L i v ≠ 0) (ev : ∀ i v, L i ((A+x i • B) v) = y i * L i v) :
    ∃ q : Ω → Polynomial K, (∀ i, (q i).Monic ∧ (q i).natDegree=e ∧ (q i).IsRoot (y i)) ∧
      ∀ r ≤ e, PolyFunc x r (fun i => (q i).coeff (e-r)) := by
  choose q hm hd hmul hroot using fun i => eval_quotient (A+x i • B) R
    (I i) (hi i) (rel i) (L i) (y i) (hl i) (nz i) (ev i)
  have hde (i : Ω) : (q i).natDegree=e := Nat.add_right_cancel ((hd i).trans d.symm)
  exact ⟨q,fun i => ⟨hm i,hde i,hroot i⟩,fun _ hr => polyQuot x A B R q e d hde hmul hr⟩

end SidonPencil
end

-- Pencil
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K Ω : Type*} [Field K] [Fintype Ω]

def outMul (x : Ω → K) (V : Submodule K (Ω → K)) : V →ₗ[K] ((Ω → K) ⧸ V) :=
  V.mkQ.comp ((LinearMap.mulLeft K x).comp V.subtype)

omit [Fintype Ω] in
lemma outEq (x : Ω → K) (V : Submodule K (Ω → K)) (f : V) :
    outMul x V f = 0 ↔ x * (f : Ω → K) ∈ V := Submodule.Quotient.mk_eq_zero _

lemma pencilLift (x y : Ω → K) (V : Submodule K (Ω → K))
    (cover : LinearMap.range (outMul y V) ≤ LinearMap.range (outMul x V)) :
    ∃ A B : End K V, (∀ v : V, y * v.val = (A v).val + x * (B v).val) ∧
      (∀ v : V, y * v.val ∈ V → B v = 0) := by
  let u := outMul x V
  let l := (outMul y V).codRestrict u.range (fun v => cover ⟨v,rfl⟩)
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective u.rangeRestrict
    u.range_rangeRestrict
  let B := s.comp l
  have ib (v : V) : y*v.val - x*(B v).val ∈ V := by
    apply (Submodule.Quotient.eq V).mp
    have he : u.rangeRestrict (s (l v)) = l v :=
      LinearMap.congr_fun hs (l v)
    exact congrArg Subtype.val he.symm
  let A := (((LinearMap.mulLeft K y).comp V.subtype) -
    (LinearMap.mulLeft K x).comp (V.subtype.comp B)).codRestrict V ib
  refine ⟨A,B,fun v => ?_,fun v h => ?_⟩
  · exact (sub_add_cancel (y*v.val) (x*(B v).val)).symm
  · have hl : l v = 0 := Subtype.ext ((outEq y V v).mpr h)
    change s (l v) = 0
    rw [hl,map_zero]

lemma pencilNoKernel [Fintype K] (x y : Ω → K) (U V : Submodule K (Ω → K))
    (inj : ∀ i j, x i = x j → y i = y j → i = j)
    (hx : ∀ f, f ∈ U ↔ f ∈ V ∧ x*f ∈ V)
    (hy : ∀ f ∈ U, y*f ∈ V) (van : ∀ f ∈ U, ∑ i, f i = 0)
    (t : K) (v : Ω → K) (hv : v ∈ U) (ev : x*v = t • v) : v = 0 := by
  classical
  have pow (c : K) (n : ℕ) :
      (fun i => (y i - c)^n * v i) ∈ U := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      let z := fun i => (y i-c)^n * v i
      have zy : y*z ∈ V := hy z ih
      have xz : x*(y*z) = t • (y*z) := by
        ext i
        have he := congrFun ev i
        simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,z] at he ⊢
        linear_combination y i * (y i-c)^n * he
      have yup : y*z ∈ U := (hx _).mpr ⟨zy,xz.symm ▸ V.smul_mem t zy⟩
      convert U.sub_mem yup (U.smul_mem c ih) using 1
      ext i
      simp [z,pow_succ]
      ring
  ext i
  let w := fun j => (y j-y i)^(Fintype.card K-1) * v j
  have hw := van (v-w) (U.sub_mem hv (pow (y i) _))
  have c : 0 < Fintype.card K-1 := by have := Fintype.one_lt_card (α:=K); omega
  by_cases hi : x i = t
  · rw [sum_eq_single i] at hw
    · simpa [w,zero_pow c.ne'] using hw
    · intro j _ hji
      by_cases he : y j = y i
      · have ne : x j ≠ t := fun e => hji (inj j i (e.trans hi.symm) he)
        have eq : (x j-t)*v j = 0 := by
          rw [sub_mul,sub_eq_zero]
          exact congrFun ev j
        simp [w,(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)]
      · simp [w,FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr he)]
    · simp
  · have he : (x i-t)*v i = 0 := by
      rw [sub_mul,sub_eq_zero]
      exact congrFun ev i
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi)

def Curve (x y : Ω → K) (e : ℕ) : Prop :=
    ∃ q : Ω → Polynomial K, (∀ i, (q i).Monic ∧ (q i).natDegree=e ∧ (q i).IsRoot (y i)) ∧
      ∀ r ≤ e, PolyFunc x r (fun i => (q i).coeff (e-r))

theorem curveOfPlateau [Fintype K] (x y : Ω → K) (U V : Submodule K (Ω → K))
    (e : ℕ) (dim : e + finrank K U = finrank K V)
    (inj : ∀ i j, x i = x j → y i = y j → i = j)
    (hx : ∀ f, f ∈ U ↔ f ∈ V ∧ x*f ∈ V)
    (hy : ∀ f ∈ U, y*f ∈ V) (van : ∀ f ∈ U, ∑ i, f i = 0)
    (one : 1 ∈ V)
    (cover : LinearMap.range (outMul y V) ≤ LinearMap.range (outMul x V)) :
    Curve x y e := by
  obtain ⟨A,B,hA,hB⟩ := pencilLift x y V cover
  let J : U →ₗ[K] V := U.subtype.codRestrict V (fun u => ((hx u.val).mp u.property).1)
  let M : U →ₗ[K] V := ((LinearMap.mulLeft K x).comp U.subtype).codRestrict V
    (fun u => ((hx u.val).mp u.property).2)
  let P : U →ₗ[K] V := A.comp J - B.comp M
  have bz (u : U) : B (J u) = 0 := hB _ (hy u.val u.property)
  have aj (u : U) : (A (J u)).val = y*u.val := by
    have h := hA (J u)
    rw [bz] at h
    change y*u.val = (A (J u)).val + x*(0 : V).val at h
    simpa using h.symm
  have xp (u : U) : x * (P u).val = (A (M u)).val := by
    change x * ((A (J u)).val - (B (M u)).val) = _
    rw [aj, mul_sub,←mul_assoc,mul_comm x y,mul_assoc]
    exact sub_eq_of_eq_add (hA (M u))
  let R : End K U := (V.subtype.comp P).codRestrict U (fun u =>
    (hx (P u).val).mpr ⟨(P u).property,by rw [xp];exact (A (M u)).property⟩)
  have mr (u : U) : M (R u) = A (M u) := Subtype.ext (xp u)
  have jr (u : U) : J (R u) = A (J u) - B (M u) := rfl
  let I : Ω → U →ₗ[K] V := fun i => M - x i • J
  let L : Ω → V →ₗ[K] K := fun i => (LinearMap.proj i).comp V.subtype
  apply curvePencil x y A B R e dim I _ _ L
  · intro i u
    change (I i u).val i = 0
    change x i * u.val i - x i * u.val i = 0
    exact sub_self _
  · intro i
    exact ⟨⟨1,one⟩,one_ne_zero⟩
  · intro i v
    have z := congrFun (hA v) i
    exact z.symm
  · intro i
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hh : M u = x i • J u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
    apply Subtype.ext
    apply pencilNoKernel x y U V inj hx hy van (x i) u.val u.property
    exact congrArg Subtype.val hh
  · intro i u
    simp only [I,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
      bz,smul_zero,mr,jr,smul_sub]
    abel_nf

end SidonPencil
end

-- Spaces
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K Ω : Type*} [Field K]

def grow (x y : (Ω → K)) (U : (Submodule K (Ω → K))) : (Submodule K (Ω → K)) :=
  U ⊔ U.map (mulLeft K x) ⊔ U.map (mulLeft K y)

def space (x y : (Ω → K)) : ℕ → (Submodule K (Ω → K))
  | 0 => Submodule.span K {1}
  | n+1 => grow x y (space x y n)

lemma memGrow {x y f : (Ω → K)} {U : (Submodule K (Ω → K))} : f ∈ grow x y U ↔
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, f=a+x*b+y*c := by
  rw [grow,Submodule.mem_sup]
  constructor
  · rintro ⟨d,hd,_,⟨c,hc,rfl⟩,rfl⟩
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hd
    exact ⟨a,ha,b,hb,c,hc,rfl⟩
  · rintro ⟨a,ha,b,hb,c,hc,rfl⟩
    exact ⟨_,Submodule.mem_sup.mpr ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩

lemma inc (x y : (Ω → K)) (n : ℕ) : space x y n ≤ space x y (n+1) := by
  rw [space,grow]
  exact le_sup_left.trans le_sup_left

lemma oneSpace (x y : (Ω → K)) (n : ℕ) : 1 ∈ space x y n := by
  induction n with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ n ih => exact inc _ _ _ ih

lemma xSpace {x y f : (Ω → K)} {n : ℕ} (h : f ∈ space x y n) :
    x*f ∈ space x y (n+1) := by
  rw [space,memGrow]
  exact ⟨0,Submodule.zero_mem _,f,h,0,Submodule.zero_mem _,by simp⟩

lemma ySpace {x y f : (Ω → K)} {n : ℕ} (h : f ∈ space x y n) :
    y*f ∈ space x y (n+1) := by
  rw [space,memGrow]
  exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,f,h,by simp⟩

lemma monSpace (x y : (Ω → K)) (a b : ℕ) : x^a*y^b ∈ space x y (a+b) := by
  induction a with
  | zero =>
    simp only [pow_zero,one_mul,zero_add]
    induction b with
    | zero => simpa using oneSpace x y 0
    | succ b ih => rw [pow_succ']; exact ySpace ih
  | succ a ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add]
    exact xSpace ih

lemma spaceShift (x y : (Ω → K)) (t : K) (n : ℕ) : space (x-t • y) y n = space x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [space,ih]
    ext f
    rw [memGrow,memGrow]
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,rfl⟩
      refine ⟨a,ha,b,hb,c-t • b,Submodule.sub_mem _ hc (Submodule.smul_mem _ t hb),?_⟩
      rw [sub_mul,smul_mul_assoc,mul_sub,mul_smul_comm]
      abel
    · rintro ⟨a,ha,b,hb,c,hc,rfl⟩
      refine ⟨a,ha,b,hb,c+t • b,Submodule.add_mem _ hc (Submodule.smul_mem _ t hb),?_⟩
      rw [sub_mul,smul_mul_assoc,mul_add,mul_smul_comm]
      abel

def Covers (x y : (Ω → K)) (n : ℕ) :=
    ∀ f ∈ space x y (n+1), ∃ a ∈ space x y n, ∃ b ∈ space x y n, f = a + x*b

lemma covers_iff (x y : (Ω → K)) (n : ℕ) : Covers x y n ↔
    ∀ f ∈ space x y n, ∃ a ∈ space x y n, ∃ b ∈ space x y n, y*f = a + x*b := by
  constructor
  · exact fun h f hf => h _ (ySpace hf)
  · intro h f hf
    rw [space,memGrow] at hf
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hf
    obtain ⟨l,hl,r,hr,h⟩ := h c hc
    exact ⟨_,Submodule.add_mem _ ha hl,_,Submodule.add_mem _ hb hr,by rw [h]; ring⟩

lemma covers_next {x y : (Ω → K)} {n : ℕ} (h : Covers x y n) : Covers x y (n+1) := by
  rw [covers_iff]
  intro f hf
  obtain ⟨a,ha,b,hb,rfl⟩ := h _ hf
  exact ⟨_,ySpace ha,_,ySpace hb,by ring⟩

lemma decomposeY (x y : (Ω → K)) (n : ℕ) (f : (Ω → K)) (hf : f ∈ space x y (n+1)) :
    ∃ a ∈ space x y n, ∃ b ∈ space x y n, ∃ c : K, f = a + x*b + c • y^(n+1) := by
  rw [space,memGrow] at hf
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hf
  induction n generalizing a b c with
  | zero =>
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hc
    exact ⟨a,ha,b,hb,t,by simp⟩
  | succ n ih =>
    rw [space,memGrow] at hc
    obtain ⟨d,hd,e,he,g,hg,rfl⟩ := hc
    obtain ⟨u,hu,v,hv,t,h⟩ := ih d hd e he g hg
    refine ⟨_,Submodule.add_mem _ ha (ySpace hu),_,Submodule.add_mem _ hb (ySpace hv),t,?_⟩
    rw [h,mul_add,mul_smul_comm,←pow_succ']
    ring

lemma monoSpace (x y : (Ω → K)) {m n : ℕ} (h : m ≤ n) : space x y m ≤ space x y n :=
  monotone_nat_of_le_succ (inc x y) h

def firstSpace (x : (Ω → K)) (V : (Submodule K (Ω → K))) := V ⊔ V.map (mulLeft K x)

lemma first_iff (x : (Ω → K)) (V : (Submodule K (Ω → K))) (f : (Ω → K)) :
    f ∈ firstSpace x V ↔ ∃ a ∈ V, ∃ b ∈ V, f=a+x*b := by
  rw [firstSpace,Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩

lemma coverOfPower (x y : (Ω → K)) (n : ℕ)
    (hp : y^(n+1) ∈ firstSpace x (space x y n)) : Covers x y n := by
  intro f hf
  obtain ⟨a,ha,b,hb,t,rfl⟩ := decomposeY x y n f hf
  rw [←first_iff]
  exact Submodule.add_mem _ ((first_iff ..).mpr ⟨a,ha,b,hb,rfl⟩)
    (Submodule.smul_mem _ t hp)

lemma monoShift (x y : (Ω → K)) (t : K) (a b n : ℕ) (he : a+b=n+1) :
    x^a*y^b - t^a • y^(n+1) ∈ firstSpace (x-t • y) (space x y n) := by
  induction a generalizing b with
  | zero =>
    rw [zero_add] at he
    simp [he]
  | succ a ih =>
    have eq : a+(b+1)=n+1 := by omega
    have h := Submodule.smul_mem _ t (ih (b+1) eq)
    have g : (x-t • y)*(x^a*y^b) ∈ firstSpace (x-t • y) (space x y n) := by
      rw [first_iff]
      exact ⟨0,Submodule.zero_mem _,_,monoSpace _ _ (by omega : a+b ≤ n) (monSpace x y a b),
        by simp⟩
    convert Submodule.add_mem _ g h using 1
    ext i
    simp [pow_succ]
    ring

lemma coverOfRelation (x y : (Ω → K)) (n : ℕ) (c : Fin (n+2) → K)
    (h : ∑ j, c j • (x^j.val * y^(n+1-j.val)) ∈ space x y n)
    (t : K) (ht : ∑ j, c j*t^j.val ≠ 0) : Covers (x-t • y) y n := by
  apply coverOfPower
  rw [spaceShift]
  let V := firstSpace (x-t • y) (space x y n)
  have h1 : (∑ j, c j • (x^j.val * y^(n+1-j.val))) ∈ V :=
    (show space x y n ≤ V from le_sup_left) h
  have h2 : ∑ j, c j • (x^j.val * y^(n+1-j.val) - t^j.val • y^(n+1)) ∈ V :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (monoShift x y t _ _ n (by omega)))
  simp only [smul_sub,smul_smul, Finset.sum_sub_distrib, ←Finset.sum_smul] at h2
  have h3 := V.sub_mem h1 h2
  rw [sub_sub_cancel] at h3
  simpa [ht] using V.smul_mem (∑ j, c j*t^j.val)⁻¹ h3

end SidonPencil
end

-- Step
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K Ω : Type*} [Field K]

lemma polyPoint [Fintype K] {n : ℕ} (hn : n+1 < Fintype.card K) (c : Fin (n+2) → K)
    (nz : ∃ i, c i ≠ 0) : ∃ t : K, ∑ j, c j * t^j.val ≠ 0 := by
  classical
  by_contra! h
  let f := ∑ j : Fin (n+2), C (c j) * X^j.val
  have bd : f.natDegree ≤ n+1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    simp only [natDegree_C,natDegree_X_pow,zero_add]
    omega
  have hz : f = 0 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq f 0 (Function.injective_id (α:=K))
    · intro t
      simpa [f,eval_finsetSum] using h t
    · simp only [natDegree_zero,max_eq_left (Nat.zero_le _)]
      exact bd.trans_lt hn
  obtain ⟨i,hi⟩ := nz
  apply hi
  have he := congrArg (fun q : Polynomial K => q.coeff i.val) hz
  simpa [f,finsetSum_coeff, coeff_C_mul_X_pow,Fin.val_inj] using he

def diffMap (U V : (Submodule K (Ω → K))) : V →ₗ[K] ((Ω → K) ⧸ U) := U.mkQ.comp V.subtype
noncomputable def delta (x y : (Ω → K)) (n : ℕ) :=
  finrank K (LinearMap.range (diffMap (space x y n) (space x y (n+1))))

variable [Fintype Ω]

lemma rankDiff {U V : (Submodule K (Ω → K))} (h : U ≤ V) :
    finrank K (LinearMap.range (diffMap U V)) + finrank K U = finrank K V := by
  have he : (diffMap U V).ker = U.comap V.subtype := by rw [diffMap,ker_comp,Submodule.ker_mkQ]
  have q := LinearMap.finrank_range_add_finrank_ker (diffMap U V)
  rw [he,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_eq_right.mpr h] at q
  exact q

lemma deltaStep (x y : (Ω → K)) (n : ℕ) :
    delta x y n + finrank K (space x y n) = finrank K (space x y (n+1)) := rankDiff (inc ..)

lemma cover_exists [Fintype K] (x y : (Ω → K)) (n : ℕ) (hn : n+1 < Fintype.card K)
    (small : delta x y n < n+2) : ∃ t : K, Covers (x-t • y) y n := by
  let U := space x y n
  let V := space x y (n+1)
  let f : Fin (n+2) → V := fun j =>
    ⟨x^j.val * y^(n+1-j.val),monoSpace _ _ (by omega : j.val+(n+1-j.val) ≤ n+1)
      (monSpace x y _ _)⟩
  let g := fun j => (diffMap U V).rangeRestrict (f j)
  have nli : ¬LinearIndependent K g := by
    intro h
    have hi := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hi
    exact (not_le.mpr small) hi
  obtain ⟨c,hc,hz⟩ := Fintype.not_linearIndependent_iff.mp nli
  obtain ⟨t,ht⟩ := polyPoint hn c hz
  refine ⟨t, coverOfRelation x y n c ?_ t ht⟩
  have h : (diffMap U V) (∑ j, c j • f j) = 0 := by
    have e : (diffMap U V).rangeRestrict (∑ j, c j • f j) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hc
    exact congrArg Subtype.val e
  change U.mkQ (V.subtype (∑ j, c j • f j)) = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  simp only [map_sum,map_smul] at h
  exact h

omit [Fintype Ω] in
lemma cover_range {x y : (Ω → K)} {n : ℕ} (h : Covers x y n) :
    (outMul x (space x y n)).range =
      (diffMap (space x y n) (space x y (n+1))).range := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨⟨_,xSpace f.property⟩,rfl⟩
  · rintro _ ⟨f,rfl⟩
    obtain ⟨a,ha,b,hb,hf⟩ := h f.val f.property
    refine ⟨⟨b,hb⟩,?_⟩
    symm
    apply (Submodule.Quotient.eq (space x y n)).mpr
    change f.val - x*b ∈ _
    rwa [hf,add_sub_cancel_right]

omit [Fintype Ω] in
lemma cover_out {x y : (Ω → K)} {n : ℕ} (h : Covers x y n) :
    (outMul y (space x y n)).range ≤ (outMul x (space x y n)).range := by
  rw [cover_range h]
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,ySpace f.property⟩,rfl⟩

lemma rank_step {x y : (Ω → K)} {n : ℕ} (h : Covers x y (n+1)) :
    let U := space x y n
    let V := space x y (n+1)
    let W := (outMul x V).ker.map V.subtype
    U ≤ W ∧ (∀ f, f ∈ W ↔ f ∈ V ∧ x*f ∈ V) ∧
      delta x y (n+1) + finrank K W = finrank K V := by
  intro U V W
  have hx (f : (Ω → K)) : f ∈ W ↔ f ∈ V ∧ x*f ∈ V := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,(outEq x V v).mp hv⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨f,h1⟩,(outEq x V ⟨f,h1⟩).mpr h2,rfl⟩
  refine ⟨fun f hf => (hx f).mpr ⟨inc _ _ _ hf,xSpace hf⟩,hx,?_⟩
  have q := LinearMap.finrank_range_add_finrank_ker (outMul x V)
  unfold W V
  rw [Submodule.finrank_map_subtype_eq]
  unfold V at q
  rw [cover_range h] at q
  exact q

lemma delta_le {x y : (Ω → K)} {n : ℕ} (h : Covers x y n) :
    delta x y (n+1) ≤ delta x y n := by
  obtain ⟨h1,_,h2⟩ := rank_step (covers_next h)
  have hi := Submodule.finrank_mono h1
  have he := deltaStep x y n
  omega

lemma plateau {x y : (Ω → K)} {n : ℕ} (h : Covers x y n) :
    ∃ j ≥ n, j ≤ n + delta x y n ∧ Covers x y j ∧
      delta x y j = delta x y (j+1) ∧ delta x y j ≤ delta x y n := by
  suffices aux : ∀ (r m : ℕ), Covers x y m → delta x y m ≤ r →
      ∃ j ≥ m, j ≤ m + delta x y m ∧ Covers x y j ∧
        delta x y j = delta x y (j+1) ∧ delta x y j ≤ delta x y m from aux _ n h le_rfl
  intro r
  induction r with
  | zero =>
    intro m hm h0
    have he := delta_le hm
    exact ⟨m,le_rfl,by omega,hm,by omega,le_rfl⟩
  | succ r ih =>
    intro m hm hr
    rcases (delta_le hm).eq_or_lt with he|he
    · exact ⟨m,le_rfl,by omega,hm,he.symm,le_rfl⟩
    obtain ⟨j,jm,jh,hj,e,q⟩ := ih (m+1) (covers_next hm) (by omega)
    exact ⟨j,by omega,by omega,hj,e,by omega⟩

theorem curveOfDrop [Fintype K] (x y : (Ω → K)) {n : ℕ} (hn : n+1 < Fintype.card K)
    (inj : ∀ i j, x i = x j → y i = y j → i = j)
    (small : delta x y n < n+2)
    (van : ∀ f ∈ space x y (n+delta x y n), ∑ i, f i = 0) :
    ∃ t : K, ∃ e ≤ delta x y n, Curve (x-t • y) y e := by
  obtain ⟨t,ht⟩ := cover_exists x y n hn small
  obtain ⟨j,_,hi,hj,eq,lo⟩ := plateau ht
  have hh : delta (x-t • y) y n = delta x y n := by
    have d := deltaStep (x-t • y) y n
    rw [spaceShift,spaceShift] at d
    exact Nat.add_right_cancel (d.trans (deltaStep x y n).symm)
  refine ⟨t,_,lo.trans hh.le,?_⟩
  obtain ⟨huw,hw,he⟩ := rank_step (covers_next hj)
  have hd := deltaStep (x-t • y) y j
  have e := Submodule.eq_of_le_of_finrank_eq huw
    (Nat.add_left_cancel (hd.trans (by rw [←eq] at he;exact he.symm)))
  rw [←e] at hw
  apply curveOfPlateau _ _ _ _ _ hd _ hw _ _ (oneSpace ..) (cover_out (covers_next hj))
  · intro a b he1 he2
    apply inj a b _ he2
    simp [he2] at he1
    exact he1
  · exact fun _ h => ySpace h
  · intro f hf
    apply van
    rw [spaceShift] at hf
    exact monoSpace _ _ (by omega) hf

end SidonPencil
end

-- Contain
section
open Polynomial Finset Module LinearMap
namespace SidonPencil
variable {K Ω : Type*} [Field K] [Fintype Ω]

lemma rank_isotropic (V : (Submodule K (Ω → K))) (iso : ∀ f ∈ V, ∀ g ∈ V, ∑ i, f i*g i = 0) :
    2 * finrank K V ≤ Fintype.card Ω := by
  classical
  let b : V →ₗ[K] Dual K (Ω → K) := (dotProductBilin K K).comp V.subtype
  have hb (f : V) : b f ∈ V.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr (iso f.val f.property)
  let L := b.codRestrict V.dualAnnihilator hb
  have inj : Function.Injective L := by
    intro f g h
    have e : b f = b g := congrArg Subtype.val h
    apply Subtype.ext
    ext i
    have m : f.val ⬝ᵥ Pi.single i 1 = g.val ⬝ᵥ Pi.single i 1 :=
      LinearMap.congr_fun e (Pi.single i 1)
    simpa using m
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_pi] at dim
  omega

omit [Fintype Ω] in
lemma prodSpace {x y f g : (Ω → K)} {n m : ℕ} (hf : f ∈ space x y n) (hg : g ∈ space x y m) :
    f*g ∈ space x y (n+m) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    simpa [smul_mul_assoc] using (space x y m).smul_mem a hg
  | succ n ih =>
    rw [space,memGrow] at hf
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hf
    rw [Nat.succ_add,add_mul,add_mul,mul_assoc x,mul_assoc y]
    exact Submodule.add_mem _ (Submodule.add_mem _ (inc x y _ (ih ha))
      (xSpace (ih hb))) (ySpace (ih hc))

lemma sum_zeros (x y : (Ω → K)) (k : ℕ)
    (van : ∀ a b : ℕ, a+b ≤ k → (∑ i, x i^a*y i^b) = 0)
    (n : ℕ) (hn : n ≤ k) (f : (Ω → K)) (hf : f ∈ space x y n) : ∑ i, f i = 0 := by
  suffices aux : ∀ f ∈ space x y n, ∀ a b : ℕ, n+a+b ≤ k →
      ∑ i, f i*(x i^a*y i^b) = 0 by simpa using aux _ hf 0 0 (by omega)
  clear hf f
  induction n with
  | zero =>
    intro f hf a b hab
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hf
    simpa [←Finset.mul_sum] using congrArg (fun z => t*z) (van a b (by omega))
  | succ n ih =>
    intro f hf a b hab
    rw [space,memGrow] at hf
    obtain ⟨l,hl,r,hr,s,hs,rfl⟩ := hf
    have h := ih (by omega)
    have eq (i : Ω) :
        (l + x*r + y*s) i * (x i^a*y i^b) =
        l i*(x i^a*y i^b) + r i*(x i^(a+1)*y i^b) + s i*(x i^a*y i^(b+1)) := by
      simp [pow_succ]
      ring
    simp only [eq,sum_add_distrib]
    rw [h _ hl a b (by omega),h _ hr (a+1) b (by omega),h _ hs a (b+1) (by omega)]
    simp

lemma dropOfSmall [Nonempty Ω] (x y : (Ω → K)) (t : ℕ) (ht : 3 ≤ t)
    (dim : 2 * finrank K (space x y t) ≤ Fintype.card Ω) (big : Fintype.card Ω + 4 < 8*t) :
    ∃ n < t, delta x y n ≤ 3 ∧ delta x y n < n+2 := by
  by_contra! h
  have d0 := h 0 (by omega)
  have d1 := h 1 (by omega)
  have d2 := h 2 (by omega)
  have he0 := deltaStep x y 0
  have he1 := deltaStep x y 1
  have he2 := deltaStep x y 2
  change delta x y 0 + finrank K (space x y 0) = finrank K (space x y 1) at he0
  change delta x y 1 + finrank K (space x y 1) = finrank K (space x y 2) at he1
  change delta x y 2 + finrank K (space x y 2) = finrank K (space x y 3) at he2
  have hf : finrank K (space x y 0) = 1 := finrank_span_singleton (one_ne_zero : (1 : (Ω → K)) ≠ 0)
  have hd (r : ℕ) (hr : 3 ≤ r) (le : r ≤ t) :
      4*r ≤ finrank K (space x y r) + 2 := by
    induction r,hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      have hi := ih (by omega)
      have hc := h r (by omega)
      have he := deltaStep x y r
      omega
  have hi := hd t ht le_rfl
  omega

theorem contain [Fintype K] [Nonempty Ω] (x y : (Ω → K)) (k : ℕ)
    (inj : ∀ i j, x i = x j → y i = y j → i = j)
    (van : ∀ a b : ℕ, a+b ≤ k → (∑ i, x i^a*y i^b) = 0)
    (big : Fintype.card Ω + 4 < 8*(k/2)) (sm : k < Fintype.card K) (hk : 6 ≤ k) :
    ∃ t : K, ∃ e ≤ 3, Curve (x-t • y) y e := by
  have dim : 2 * finrank K (space x y (k/2)) ≤ Fintype.card Ω := by
    apply rank_isotropic
    intro f hf g hg
    exact sum_zeros x y k van _ (by omega : k/2+k/2 ≤ k) _ (prodSpace hf hg)
  obtain ⟨n,hn,h3,hsmall⟩ := dropOfSmall x y _ (by omega : 3 ≤ k/2) dim big
  obtain ⟨t,e,he,q⟩ := curveOfDrop x y (by omega : n+1 < Fintype.card K) inj hsmall
    (sum_zeros x y k van _ (by omega))
  exact ⟨t,e,he.trans h3,q⟩

omit [Fintype Ω] in
lemma curveThree {x y : (Ω → K)} {e : ℕ} (he : e ≤ 3) (curve : Curve x y e) :
    ∃ a b c d f g h j l : K, ∀ i : Ω,
      y i^3 + (a*x i + b)*y i^2 + (c*x i^2 + d*x i + f)*y i +
        (g*x i^3+h*x i^2+j*x i+l) = 0 := by
  obtain ⟨q,hq,hcoeff⟩ := curve
  have cf (r : ℕ) : ∃ P : Polynomial K, P.natDegree ≤ r ∧
      ∀ i, P.eval (x i) = if r ≤ e then (q i).coeff (e-r) else 0 := by
    by_cases h : r ≤ e
    · simp only [if_pos h]
      exact hcoeff r h
    · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨P,hp,ep⟩ := cf 1
  obtain ⟨Q,hq',eq⟩ := cf 2
  obtain ⟨R,hr,er⟩ := cf 3
  refine ⟨P.coeff 1,P.coeff 0,Q.coeff 2,Q.coeff 1,Q.coeff 0,
    R.coeff 3,R.coeff 2,R.coeff 1,R.coeff 0,?_⟩
  intro i
  have c0 : (q i).coeff e = 1 := by
    rw [←(hq i).2.1,coeff_natDegree,(hq i).1]
  have pp : P.coeff 1*x i + P.coeff 0 = P.eval (x i) := by
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 2 by omega),eval_finsetSum]
    simp [sum_range_succ];ring
  have qq : Q.coeff 2*x i^2 + Q.coeff 1*x i + Q.coeff 0 = Q.eval (x i) := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 3 by omega),eval_finsetSum]
    simp [sum_range_succ];ring
  have rr : R.coeff 3*x i^3 + R.coeff 2*x i^2+R.coeff 1*x i+R.coeff 0 = R.eval (x i) := by
    conv_rhs => rw [R.as_sum_range_C_mul_X_pow' (show R.natDegree < 4 by omega),eval_finsetSum]
    simp [sum_range_succ];ring
  rw [pp,qq,rr,ep,eq,er]
  have root : (q i).eval (y i) = 0 := (hq i).2.2
  have hx := (hq i).2.1
  conv_lhs at root =>
    rw [(q i).as_sum_range_C_mul_X_pow' (show (q i).natDegree < e+1 by omega),eval_finsetSum]
  have z := congrArg (fun t => t * y i^(3-e)) root
  interval_cases e <;> norm_num [sum_range_succ,c0,-mul_eq_zero] at z ⊢ <;> linear_combination z

end SidonPencil
end

-- Moment
section
namespace OMA.S_arxiv_2107_05744

open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def mom (S : Finset (GroupPoints p)) (b : (GroupPoints p) → (ZMod p)) (i : ℕ) : (ZMod p) := ∑ t ∈ S, b t * t.1 ^ i

def conv (S : Finset (GroupPoints p)) (a b : (GroupPoints p) → (ZMod p)) (k : ℕ) : (ZMod p) :=
    ∑ s ∈ S, ∑ t ∈ S, a s * b t * (s.1 - t.1)^k

def coef (p n i : ℕ) : ZMod p := (-1)^(i+n) * (n.choose i : ZMod p)

lemma expandConv (S : Finset (GroupPoints p)) (a b : (GroupPoints p) → (ZMod p)) (k : ℕ) :
    conv S a b k = ∑ i ∈ range (k+1), coef p k i * (mom S a i * mom S b (k-i)) := by
  unfold conv mom coef
  simp only [sub_pow, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s := S) (t := S), sum_comm (s := range (k+1)) (t := S)]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm (s := S) (t := range (k+1))]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro t ht
  ring

lemma isolate (S : Finset (GroupPoints p)) (b : (GroupPoints p) → (ZMod p)) (k : ℕ) (h : ∀ i < k, mom S b i = 0) :
    conv S b b (2*k) = coef p (2*k) k * mom S b k ^ 2 := by
  rw [expandConv, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [show 2*k-k=k by omega, sq]
  · intro i hi hne
    have := mem_range.mp hi
    rcases lt_or_gt_of_ne hne with hi'|hi'
    · simp [h i hi']
    · simp [h (2*k-i) (by omega)]

lemma coef_ne {i : ℕ} (hi : 2*i < p) : coef p (2*i) i ≠ 0 := by
  unfold coef
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro e
  have h : p ∣ (2*i).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*i by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp e) _) _
  exact hi.not_ge (hp.out.dvd_factorial.mp h)

def balanced (S D : Finset (GroupPoints p)) : Prop :=
  ∀ f : (GroupPoints p) → (ZMod p), (∑ t ∈ D, f t) + (∑ s ∈ S, ∑ t ∈ S, f (s-t)) = ∑ t, f t

lemma pow_top (hp5 : 5 ≤ p) : (∑ x : (ZMod p), x^(p-1)) = -1 := by
  have q : ∀ x : (ZMod p), x^(p-1) = 1 - (if x = 0 then 1 else 0) := by
    intro x
    split
    · next e => simp [e, zero_pow (show p-1 ≠ 0 by omega)]
    · next e => rw [ZMod.pow_card_sub_one_eq_one e, sub_zero]
  simp [q, sum_sub_distrib, ZMod.card]

lemma balanced_of_sidon (S : Finset (GroupPoints p)) (size : S.card = p) (sid : IsSidon S) :
    ∃ D : Finset (GroupPoints p), (D : Set (GroupPoints p)) = missingDifferences S ∧ D.card = p ∧ balanced S D := by
  classical
  let diff : (GroupPoints p) × (GroupPoints p) → (GroupPoints p) := fun q => q.1-q.2
  have mono : Set.InjOn diff (S.offDiag : Set ((GroupPoints p) × (GroupPoints p))) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
    obtain ⟨hx,hy,nxy⟩ := mem_offDiag.mp hxy
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp huv
    change x-y = u-v at he
    have hs : x+v = y+u := by
      rw [show x = u-v+y by rw [← he]; abel]
      abel
    rcases sid x hx v hv y hy u hu hs with h|h
    · exact (nxy h.1).elim
    · exact Prod.ext h.1 h.2.symm
  let E := S.offDiag.image diff
  refine ⟨Eᶜ, ?_, ?_, ?_⟩
  · ext x
    rw [mem_coe, mem_compl]
    constructor
    · intro hn
      by_cases h : x = 0
      · exact Or.inl h
      right
      rintro ⟨s,hs,t,ht,e⟩
      have ne : s ≠ t := sub_ne_zero.mp (e ▸ h)
      exact hn (mem_image.mpr ⟨(s,t), mem_offDiag.mpr ⟨hs,ht,ne⟩,e.symm⟩)
    · intro hm he
      obtain ⟨⟨s,t⟩,hst,e⟩ := mem_image.mp he
      obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hst
      change s-t=x at e
      rcases hm with h|h
      · exact ne (sub_eq_zero.mp (e.trans h))
      · exact h ⟨s,hs,t,ht,e.symm⟩
  · have hh : E.card = p*p-p := by
      unfold E
      rw [card_image_of_injOn mono, offDiag_card, size]
    have hpc : Eᶜ.card + E.card = p*p := by
      rw [card_compl_add_card]
      simp [GroupPoints, ZMod.card]
    have := Nat.le_mul_of_pos_right p hp.out.pos
    omega
  · intro g
    have zero : (∑ w ∈ S.diag, g (diff w)) = 0 := by
      have hd : ∀ w ∈ S.diag, g (diff w) = g 0 := by
        intro w hw
        simp [diff, (mem_diag.mp hw).2]
      rw [sum_congr rfl hd]
      simp [size, nsmul_eq_mul]
    have ha : (∑ s ∈ S, ∑ t ∈ S, g (s - t)) = ∑ x ∈ E, g x := by
      rw [← sum_product S S (fun z => g (diff z)), ← diag_union_offDiag,
        sum_union (disjoint_diag_offDiag S), zero, zero_add]
      exact (sum_image mono).symm
    rw [ha, add_comm, sum_add_sum_compl]

end OMA.S_arxiv_2107_05744

end

-- Weighted
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

def raw (S : Finset (GroupPoints p)) (n j : ℕ) : (ZMod p) :=
  ∑ s ∈ S, s.1 ^ n * s.2 ^ j

def wt (S : Finset (GroupPoints p)) (n j : ℕ) : (ZMod p) :=
  raw S n j / ((n.factorial : (ZMod p)) * (j.factorial : (ZMod p)))

noncomputable def sectionPoly (S : Finset (GroupPoints p)) (w : ℕ) : (Polynomial (ZMod p)) :=
  ∑ j ∈ range (w/3 + 1), monomial j (wt S (w-3*j) j)

lemma sectCoe (S : Finset (GroupPoints p)) (w j : ℕ) :
    (sectionPoly S w).coeff j = if 3*j ≤ w then wt S (w-3*j) j else 0 := by
  rw [sectionPoly, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with a b c <;> first | rfl | omega

lemma facNz {i : ℕ} (h : i < p) : (i.factorial : (ZMod p)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
  omega

lemma binDiv {n i : ℕ} (h : n < p) (l : i ≤ n) :
    (n.choose i : (ZMod p)) / n.factorial =
      1 / ((i.factorial : (ZMod p)) * ((n-i).factorial : (ZMod p))) := by
  apply (div_eq_div_iff (facNz h) (mul_ne_zero (facNz (by omega : i < p))
    (facNz (by omega : n-i < p)))).mpr
  rw [one_mul, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial l]

lemma convRaw (S : Finset (GroupPoints p)) (n j : ℕ) :
    (∑ s ∈ S, ∑ t ∈ S, (s.1 - t.1)^n * (s.2 - t.2)^j) =
    ∑ b ∈ range (j+1), ∑ a ∈ range (n+1),
      coef p n a * coef p j b * (raw S a b * raw S (n-a) (j-b)) := by
  unfold raw coef
  simp only [sub_pow, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s:=S) (t:=S)]
  simp_rw [sum_comm (s:=S) (t:=range (j+1))]
  apply sum_congr rfl
  intro i hi
  simp_rw [sum_comm (s:=S) (t:=range (n+1))]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  ring

lemma pairwt {S D : Finset (GroupPoints p)} (bal : balanced S D)
    (n j : ℕ) (hn : n < p) (hj : j < p)
    (tot : raw (univ : Finset (GroupPoints p)) n j = 0) :
    -wt D n j = ∑ b ∈ range (j+1), ∑ a ∈ range (n+1),
      (-1 : (ZMod p))^(a+n+b+j) * (wt S a b * wt S (n-a) (j-b)) := by
  have eq := bal (fun t => t.1^n * t.2^j)
  simp only [Prod.fst_sub,Prod.snd_sub] at eq
  rw [convRaw] at eq
  change raw D n j + _ = raw (univ : Finset (GroupPoints p)) n j at eq
  rw [tot] at eq
  have e := eq_neg_of_add_eq_zero_right eq
  unfold wt
  rw [← neg_div, ← e, Finset.sum_div]
  apply sum_congr rfl
  intro b hb
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro a ha
  have la : a ≤ n := Nat.le_of_lt_succ (mem_range.mp ha)
  have lb : b ≤ j := Nat.le_of_lt_succ (mem_range.mp hb)
  unfold coef
  rw [show a+n+b+j = (a+n)+(b+j) by omega, pow_add (-1:(ZMod p)) (a+n)]
  calc
    _ = (-1 : (ZMod p))^(a+n)*(-1:(ZMod p))^(b+j) * (raw S a b * raw S (n-a) (j-b)) *
        ((n.choose a:(ZMod p))/n.factorial) * ((j.choose b:(ZMod p))/j.factorial) := by ring
    _ = _ := by rw [binDiv hn la, binDiv hj lb];ring

lemma oneRow (S : Finset (GroupPoints p)) (w n j b : ℕ) (hj : b ≤ j)
    (e : n+3*j=2*w) (lo : ∀ x y, x+3*y < w → wt S x y = 0) :
    (∑ a ∈ range (n+1),
      (-1 : (ZMod p))^(a+n+b+j) * (wt S a b * wt S (n-a) (j-b))) =
    (-1:(ZMod p))^w * ((sectionPoly S w).coeff b * (sectionPoly S w).coeff (j-b)) := by
  have aux (a : ℕ) (ha : a ≤ n) (h : a+3*b ≠ w) :
      wt S a b * wt S (n-a) (j-b) = 0 := by
    rcases lt_or_gt_of_ne h with h|h
    · rw [lo _ _ h, zero_mul]
    · rw [lo (n-a) (j-b) (by omega), mul_zero]
  rw [sectCoe,sectCoe]
  by_cases ok : 3*b ≤ w ∧ 3*(j-b) ≤ w
  · rw [if_pos ok.1,if_pos ok.2,sum_eq_single_of_mem (w-3*b) (mem_range.mpr (by omega))]
    · rw [show n-(w-3*b) = w-3*(j-b) by omega,
        show w-3*b+n+b+j=w+2*(w-b-j) by omega, pow_add, pow_mul]
      simp
    · intro a ha ne
      have := mem_range.mp ha
      rw [aux a (by omega) (by omega),mul_zero]
  · rw [sum_eq_zero]
    · split_ifs <;> first | omega | simp
    · intro a ha
      have := mem_range.mp ha
      rw [aux a (by omega) (by omega),mul_zero]

lemma coeffSq (S : Finset (GroupPoints p)) (w j : ℕ) :
    ((sectionPoly S w)^2).coeff j =
    ∑ b ∈ range (j+1), (sectionPoly S w).coeff b * (sectionPoly S w).coeff (j-b) := by
  rw [sq,Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (sectionPoly S w).coeff a * (sectionPoly S w).coeff b) _

lemma highSq (S : Finset (GroupPoints p)) (w j : ℕ) (hj : 2*w < 3*j) :
    ((sectionPoly S w)^2).coeff j = 0 := by
  rw [coeffSq]
  apply sum_eq_zero
  intro b hb
  have := mem_range.mp hb
  rw [sectCoe,sectCoe]
  split_ifs <;> first | omega | simp

lemma allzero (p : ℕ) [Fact p.Prime] (n j : ℕ) (hi : n+3*j < p) :
    raw (univ : Finset (GroupPoints p)) n j = 0 := by
  have h : j < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  unfold raw
  rw [Fintype.sum_prod_type]
  have hz := FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rwa [ZMod.card])
  simp [← mul_sum,hz]

lemma sqMoment {S D : Finset (GroupPoints p)} (bal : balanced S D) (w n j : ℕ)
    (e : n+3*j=2*w) (hw : 2*w < p)
    (lo : ∀ x y, x+3*y < w → wt S x y = 0) :
    -wt D n j = (-1:(ZMod p))^w * ((sectionPoly S w)^2).coeff j := by
  rw [pairwt bal n j (by omega) (by omega) (allzero p _ _ (by omega)),
    coeffSq, Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  exact oneRow S w n j b (by simpa using hb) e lo

lemma lowerZero {S D : Finset (GroupPoints p)} (bal : balanced S D)
    (low : ∀ n j, n+3*j < p-1 → raw D n j = 0) (i j : ℕ)
    (hij : 2*(i+3*j) < p-1) : wt S i j = 0 := by
  suffices aux : ∀ w, 2*w < p-1 → sectionPoly S w = 0 by
    have h := congrArg (fun z : (Polynomial (ZMod p)) => z.coeff j) (aux (i+3*j) hij)
    simpa [sectCoe] using h
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    have lo : ∀ x y, x+3*y < w → wt S x y = 0 := by
      intro x y hy
      have h := congrArg (fun z : (Polynomial (ZMod p)) => z.coeff y) (ih (x+3*y) hy (by omega))
      simpa [sectCoe] using h
    apply sq_eq_zero_iff.mp
    ext k
    rw [coeff_zero]
    by_cases hk : 3*k ≤ 2*w
    · have h := sqMoment bal w (2*w-3*k) k (by omega) (by omega) lo
      rw [wt, low _ _ (by omega), zero_div, neg_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by simp))
    · exact highSq _ _ _ (by omega)

def cubeSet (p : ℕ) [Fact p.Prime] : Finset (GroupPoints p) :=
  (univ : Finset (ZMod p)).image (fun x => (x,x^3))

lemma rawCube (n j : ℕ) : raw (cubeSet p) n j = ∑ x : (ZMod p), x^(n+3*j) := by
  have hh : Set.InjOn (fun x : (ZMod p) => (x,x^3)) (↑(univ : Finset (ZMod p))) :=
    fun _ _ _ _ e => congrArg Prod.fst e
  rw [raw,cubeSet,Finset.sum_image hh]
  simp [pow_add,pow_mul]

lemma sqCube {S : Finset (GroupPoints p)} (bal : balanced S (cubeSet p)) (hp5 : 5≤p) {h : ℕ}
    (he : 2*h=p-1) (j : ℕ) (hj : 3*j ≤ p-1) :
    ((sectionPoly S h)^2).coeff j =
      (-1:(ZMod p))^h / (((p-1-3*j).factorial : (ZMod p)) * (j.factorial : (ZMod p))) := by
  have low : ∀ i k, i+3*k < p-1 → raw (cubeSet p) i k = 0 := by
    intro i k hk
    rw [rawCube,FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rwa [ZMod.card])]
  have e := sqMoment bal h (p-1-3*j) j (by omega) (by omega)
    (fun x y hxy => lowerZero bal low x y (by omega))
  rw [wt,rawCube,show p-1-3*j+3*j = p-1 by omega,pow_top hp5] at e
  calc
    _ = (-1:(ZMod p))^h * ((-1:(ZMod p))^h * ((sectionPoly S h)^2).coeff j) := by
      rw [←mul_assoc, ←mul_pow]; simp
    _ = _ := by rw [←e];ring

end OMA.S_arxiv_2107_05744
end

-- ODE
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma topAdjust {j : ℕ} (hj : 3*(j+1) ≤ p-1) (c : (ZMod p)) :
    c / (((p-1-3*(j+1)).factorial : (ZMod p)) * ((j+1).factorial : (ZMod p))) =
    -3*(3*(j:(ZMod p))+1)*(3*(j:(ZMod p))+2) *
      (c / (((p-1-3*j).factorial : (ZMod p)) * (j.factorial : (ZMod p)))) := by
  let n := p-1-3*(j+1)
  have eq : n+3=p-1-3*j := by unfold n;omega
  have e : (n:(ZMod p)) + 3*(j:(ZMod p)) + 4 = 0 := by
    have h : n+3*j+4=p := by unfold n; omega
    have q := congrArg (fun i : ℕ => (i : (ZMod p))) h
    simpa using q
  have h1 := facNz (p:=p) (show n < p by omega)
  have h2 := facNz (p:=p) (show j+1 < p by omega)
  have h3 := facNz (p:=p) (show n+3 < p by omega)
  have h4 := facNz (p:=p) (show j < p by omega)
  rw [←eq, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)]
  change c * (((n+3).factorial:(ZMod p)) * _) = _ * ((n.factorial:(ZMod p)) * _)
  rw [Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n,
    Nat.factorial_succ j]
  push_cast
  rw [show (n:(ZMod p)) = -(3*(j:(ZMod p))+4) by linear_combination e]
  ring

lemma recCube {S : Finset (GroupPoints p)} (bal : balanced S (cubeSet p)) (hp5 : 5≤p) {h : ℕ}
    (he : 2*h=p-1) (j : ℕ) :
    ((sectionPoly S h)^2).coeff (j+1) =
     -3*(3*(j:(ZMod p))+1)*(3*(j:(ZMod p))+2) * ((sectionPoly S h)^2).coeff j := by
  by_cases hj : 3*(j+1) ≤ p-1
  · rw [sqCube bal hp5 he _ hj, sqCube bal hp5 he j (by omega)]
    exact topAdjust hj _
  rw [highSq S h _ (by omega)]
  by_cases hk : 3*j ≤ p-1
  · have hn : 3*j+3 ≠ p := by
      intro h
      have h3 : 3 ∣ p := ⟨j+1,by omega⟩
      rcases (Nat.dvd_prime hp.out).mp h3 with e|e <;> omega
    have w : (3:(ZMod p))*j+1=0 ∨ (3:(ZMod p))*j+2=0 := by
      rcases (show 3*j+1=p ∨ 3*j+2=p by omega) with hj|hj
      · left
        simpa using congrArg (fun m : ℕ => (m:(ZMod p))) hj
      · right
        simpa using congrArg (fun m : ℕ => (m:(ZMod p))) hj
    rcases w with w|w <;> simp [w]
  · rw [highSq S h j (by omega),mul_zero]

noncomputable def euler (f : (Polynomial (ZMod p))) := X * derivative f
lemma coeff_euler (f : (Polynomial (ZMod p))) (i : ℕ) :
    (euler f).coeff i = i * f.coeff i := by
  unfold euler
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

lemma odePoly {f : (Polynomial (ZMod p))} (rec : ∀ j : ℕ, f.coeff (j+1) =
     -3*(3*(j:(ZMod p))+1)*(3*(j:(ZMod p))+2) * f.coeff j) :
    27*X^3*derivative (derivative f) + 54*X^2*derivative f+(1+6*X)*f = C (f.coeff 0) := by
  have eq : f + X * (27 * euler (euler f) + 27 * euler f + 6 * f) = C (f.coeff 0) := by
    ext i
    cases i with
    | zero => simp
    | succ j =>
      rw [coeff_add, coeff_X_mul, coeff_C, if_neg (by omega : j+1 ≠ 0),
        coeff_add,coeff_add,show (27:(Polynomial (ZMod p))) = C (27:(ZMod p)) by rw [map_ofNat],
        show (6:(Polynomial (ZMod p)))=C (6:(ZMod p)) by rw [map_ofNat],coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_euler,
        coeff_euler,rec j]
      ring
  rw [←eq]
  simp only [euler, derivative_mul, derivative_X]
  ring

lemma odeDiv {q : (Polynomial (ZMod p))} {a : (ZMod p)} (ha : a ≠ 0)
    (e : 27*X^3*derivative (derivative (q^2)) + 54*X^2*derivative (q^2)+
     (1+6*X)*q^2 = C a) :
    q ∣ 3 * X * derivative (derivative q) + 5 * derivative q := by
  let u := 54 * X^3 * derivative (derivative q) + 108 * X^2 * derivative q + (1+6*X)*q
  let v := 54 * X^2 * derivative q
  have ee : u*q + X * derivative q * v = C a := by
    rw [← e]
    simp only [u,v,sq,derivative_mul,map_add]
    ring
  have cp : IsCoprime q v := by
    refine ⟨C a⁻¹ * u,C a⁻¹ * (X * derivative q),?_⟩
    rw [mul_assoc,mul_assoc,←mul_add,ee,←map_mul,inv_mul_cancel₀ ha,map_one]
  have de := congrArg (derivative : (Polynomial (ZMod p)) →ₗ[(ZMod p)] (Polynomial (ZMod p))) ee
  rw [derivative_C] at de
  apply cp.dvd_of_dvd_mul_left
  refine ⟨-(derivative u + (54*X^3*derivative (derivative (derivative q)) +
    270*X^2*derivative (derivative q) + 2*(1+114*X)*derivative q + 6*q - derivative u)), ?_⟩
  unfold u v at *
  simp only [map_add,derivative_mul,derivative_X,derivative_one,derivative_ofNat,
    derivative_pow,map_natCast] at de ⊢
  linear_combination de

lemma odeImpossible {q : (Polynomial (ZMod p))} {a : (ZMod p)} (ha : a ≠ 0)
    (e : 27*X^3*derivative (derivative (q^2)) + 54*X^2*derivative (q^2)+
     (1+6*X)*q^2 = C a) (hq : 0 < q.natDegree) (sm : 3*q.natDegree + 2 < p) : False := by
  let z := 3*X*derivative (derivative q) + 5*derivative q
  have hd : q ∣ z := odeDiv ha e
  have cf (j : ℕ) : z.coeff j = (3*(j:(ZMod p))+5)*((j+1:ℕ):(ZMod p))*q.coeff (j+1) := by
    unfold z
    rw [mul_assoc (3:(Polynomial (ZMod p))),←show euler (derivative q) = X * derivative (derivative q) from rfl,
      show (3:(Polynomial (ZMod p)))=C (3:(ZMod p)) by rw [map_ofNat],show (5:(Polynomial (ZMod p)))=C (5:(ZMod p)) by rw [map_ofNat],
      coeff_add,coeff_C_mul,coeff_C_mul,coeff_euler,coeff_derivative,Nat.cast_succ]
    ring
  have bd : z.natDegree ≤ q.natDegree-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [cf,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i+1),mul_zero]
  have zz : z = 0 := by
    by_contra h
    have := natDegree_le_of_dvd hd h
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have h0 : q ≠ 0 := fun h => by simp [h] at hq
  have hl : q.coeff (j+1) ≠ 0 := by
    rw [←Nat.succ_eq_add_one,←hj,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h0
  have hn (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i:(ZMod p)) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi hi'
  have h3 : 3*(j:(ZMod p))+5 ≠ 0 := by
    simpa using hn (3*j+5) (by omega) (by omega)
  have hh := cf j
  rw [zz,coeff_zero] at hh
  exact mul_ne_zero (mul_ne_zero h3 (hn _ (by omega) (by omega))) hl hh.symm

theorem missing_not_cubic (hp7 : 7 ≤ p) (S : Finset (GroupPoints p)) (size : S.card = p)
    (sid : IsSidon S) : missingDifferences S ≠ (cubeSet p : Set (GroupPoints p)) := by
  intro bad
  obtain ⟨D,hD,_,bal⟩ := balanced_of_sidon S size sid
  have hd : D = cubeSet p := Finset.coe_injective (hD.trans bad)
  subst D
  obtain ⟨h,he⟩ : ∃ h, 2*h=p-1 := by
    obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
    exact ⟨k,by omega⟩
  let q := sectionPoly S h
  have nz (j : ℕ) (hj : 3*j ≤ p-1) : (q^2).coeff j ≠ 0 := by
    unfold q
    rw [sqCube bal (by omega) he j hj]
    exact div_ne_zero (pow_ne_zero _ (by simp))
      (mul_ne_zero (facNz (by omega : p-1-3*j < p)) (facNz (by omega : j < p)))
  have le : q.natDegree ≤ h/3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intros i hi
    rw [show q=sectionPoly S h by rfl, sectCoe, if_neg (by omega : ¬ 3*i ≤ h)]
  have pos : 0 < q.natDegree := by
    by_contra! h0
    apply nz 1 (by omega)
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow]
    omega
  exact odeImpossible (nz 0 (by omega)) (odePoly (recCube bal (by omega) he)) pos (by omega)

end OMA.S_arxiv_2107_05744
end

-- Affine
section
open Finset Polynomial
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma sidon_image {S : Finset (GroupPoints p)} (sid : IsSidon S) (f : (GroupPoints p) ≃+ (GroupPoints p)) :
    IsSidon (S.image f) := by
  intro x hx y hy z hz w hw eq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
  rw [←map_add,←map_add] at eq
  simpa using sid a ha b hb c hc d hd (f.injective eq)

lemma missing_image (S : Finset (GroupPoints p)) (f : (GroupPoints p) ≃+ (GroupPoints p)) :
    missingDifferences (S.image f) = f '' missingDifferences S := by
  ext x
  obtain ⟨y,rfl⟩ := f.surjective x
  simp only [missingDifferences,Set.mem_ofPred_eq, Finset.mem_image, Set.mem_image,
    f.injective.eq_iff, map_eq_zero_iff f f.injective]
  simp [← map_sub]

theorem missing_not_cubic_image (hp7 : 7 ≤ p) (S : Finset (GroupPoints p))
    (size : S.card = p) (sid : IsSidon S) (f : (GroupPoints p) ≃+ (GroupPoints p)) :
    f '' missingDifferences S ≠ (cubeSet p : Set (GroupPoints p)) := by
  rw [← missing_image]
  exact missing_not_cubic hp7 _ ((card_image_of_injective S f.injective).trans size)
    (sidon_image sid f)

def straighten (a b : (ZMod p)) (ha : a ≠ 0) : (GroupPoints p) ≃+ (GroupPoints p) where
  toFun z := (z.1,(z.2-b*z.1)/a)
  invFun z := (z.1,a*z.2+b*z.1)
  left_inv z := by ext <;> simp; field_simp; ring
  right_inv z := by ext <;> simp [ha]
  map_add' z w := by ext <;> simp; ring

theorem no_cubic_graph (hp7 : 7 ≤ p) (S : Finset (GroupPoints p)) (size : S.card = p)
    (sid : IsSidon S) (a b : (ZMod p))
    (hg : ∀ z ∈ missingDifferences S, z.2 = a*z.1^3+b*z.1) : a = 0 := by
  by_contra ha
  let f := straighten a b ha
  apply missing_not_cubic_image hp7 S size sid f
  obtain ⟨D,hd,ds,_⟩ := balanced_of_sidon S size sid
  rw [←hd, ←Finset.coe_image]
  apply congrArg (fun T : Finset (GroupPoints p) => (T : Set (GroupPoints p)))
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    apply mem_image.mpr
    refine ⟨w.1,mem_univ _,?_⟩
    have he := hg w (by rwa [←hd])
    ext <;> simp [f,straighten,he,ha]
  · rw [card_image_of_injective _ f.injective,ds]
    exact card_image_le.trans (by simp [ZMod.card])

def graphLine (b : (ZMod p)) : AddSubgroup (GroupPoints p) where
  carrier := {z | z.2 = b*z.1}
  add_mem' := by
    intro x y hx hy
    change x.2 = b*x.1 at hx
    change y.2 = b*y.1 at hy
    change x.2+y.2 = b*(x.1+y.1)
    rw [hx,hy,mul_add]
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    change x.2 = b*x.1 at hx
    change -x.2 = b * -x.1
    rw [hx,mul_neg]

lemma neg_missing {S : Finset (GroupPoints p)} {x : (GroupPoints p)}
    (hx : x ∈ missingDifferences S) : -x ∈ missingDifferences S := by
  rcases hx with hx|hx
  · exact Or.inl (by rw [hx,neg_zero])
  right
  rintro ⟨a,ha,b,hb,h⟩
  exact hx ⟨b,hb,a,ha,by rw [←neg_sub,←h,neg_neg]⟩

lemma subgroup_of_line (S : Finset (GroupPoints p)) (size : S.card = p) (sid : IsSidon S)
    (f : (GroupPoints p) ≃+ (GroupPoints p)) (b : (ZMod p))
    (h : ∀ z ∈ missingDifferences S, (f z).2 = b*(f z).1) :
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p := by
  obtain ⟨D,hD,ds,_⟩ := balanced_of_sidon S size sid
  let H := (graphLine b).comap f.toAddMonoidHom
  have hin : (D : Set (GroupPoints p)) ⊆ (H : Set (GroupPoints p)) := by
    intro x hx
    exact h x (by rwa [←hD])
  have ih : Set.InjOn (fun x => (f x).1) (H : Set (GroupPoints p)) := by
    intro x hx y hy eq
    apply f.injective
    change (f x).2 = b*(f x).1 at hx
    change (f y).2 = b*(f y).1 at hy
    change (f x).1 = (f y).1 at eq
    exact Prod.ext eq (by rw [hx,hy,eq])
  have h1 : (D.image (fun x => (f x).1)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (ih.mono hin),ds,card_univ,ZMod.card]
  have hh : (H : Set (GroupPoints p)) = missingDifferences S := by
    rw [←hD]
    refine Set.Subset.antisymm ?_ hin
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_image.mp (show (f x).1 ∈ D.image (fun x => (f x).1) by
      rw [h1];exact mem_univ _)
    rwa [←ih (hin hy) hx ey]
  refine ⟨H,hh,?_⟩
  change Nat.card ↥(H : Set (GroupPoints p)) = p
  rw [hh,← hD]
  change Nat.card ↥D = p
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,ds]

end OMA.S_arxiv_2107_05744
end

-- CubicContain
section
open SidonPencil Finset Polynomial
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

theorem cubic_containment (large : 18 < p) (S D : Finset (GroupPoints p))
    (miss : (D : Set (GroupPoints p)) = missingDifferences S)
    (card : D.card=p)
    (low : ∀ i j : ℕ, i+j ≤ p/4+4 → ∑ z ∈ D, z.1^i*z.2^j = 0) :
    ∃ t a b c d e : (ZMod p), ∀ z ∈ D,
      let X := z.1-t*z.2
      let Y := z.2
      Y^3 + a*X*Y^2 + b*X^2*Y + c*X^3 + d*Y + e*X = 0 := by
  let x : ↥D → (ZMod p) := fun z => z.val.1
  let y : ↥D → (ZMod p) := fun z => z.val.2
  have inj : ∀ i j, x i = x j → y i = y j → i = j :=
    fun _ _ h g => Subtype.ext (Prod.ext h g)
  have van (i j : ℕ) (h : i+j ≤ p/4+4) : (∑ z, x z^i*y z^j) = 0 := by
    simpa [x,y,Finset.sum_attach] using (show ∑ z ∈ D.attach, z.val.1^i*z.val.2^j=0 by
      rw [Finset.sum_attach D (fun z => z.1^i*z.2^j)];exact low i j h)
  have cd : Fintype.card ↥D = p := by rw [Fintype.card_coe,card]
  let : Nonempty ↥D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t,deg,he,q⟩ := contain x y _ inj van (by omega)
    (by rw [ZMod.card];omega) (by omega)
  obtain ⟨a,b,c,d,e,f,g,h,j,eq⟩ := curveThree he q
  refine ⟨t,a,c,f,e,h,?_⟩
  intro z hz
  have hn : -z ∈ D := by
    change -z ∈ (D : Set (GroupPoints p))
    rw [miss]
    apply neg_missing
    rwa [←miss]
  have h1 := eq ⟨z,hz⟩
  have h2 := eq ⟨-z,hn⟩
  simp only [x,y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Prod.fst_neg,Prod.snd_neg] at h1 h2
  have nz : (2:(ZMod p)) ≠ 0 := by
    have h : ((2:ℕ):(ZMod p)) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simpa using h
  apply mul_left_cancel₀ nz
  linear_combination h1 - h2

end OMA.S_arxiv_2107_05744
end

-- Lac
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma euler_mul (u v : (Polynomial (ZMod p))) : euler (u*v) = euler u * v + u * euler v := by
  simp only [euler,derivative_mul]
  ring

lemma euler_add (u v : (Polynomial (ZMod p))) : euler (u+v) = euler u + euler v := by
  simp only [euler,map_add,mul_add]

lemma euler_X (n : ℕ) : euler ((X:(Polynomial (ZMod p)))^n) = C (n:(ZMod p)) * X^n := by
  ext j
  rw [coeff_euler,coeff_C_mul,coeff_X_pow]
  split_ifs with e
  · rw [e]
  · simp

lemma euler_degree (u : (Polynomial (ZMod p))) : (euler u).natDegree ≤ u.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_euler,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

lemma euler_zero (u : (Polynomial (ZMod p))) : (euler u).eval 0 = 0 := by simp [euler]

lemma diffCancel (f W : (Polynomial (ZMod p))) (r b : ℕ) :
    let A := X^r*f^2 + X^b*W
    f * euler A - (C (r:(ZMod p))*f + 2*euler f)*A =
      X^b * (f*(C (b:(ZMod p))*W + euler W) - (C (r:(ZMod p))*f + 2*euler f)*W) := by
  simp only [sq,euler_add,euler_mul,euler_X]
  ring

lemma diffDegree (A f : (Polynomial (ZMod p))) (r : ℕ) :
    (f * euler A - (C (r:(ZMod p))*f + 2*euler f)*A).natDegree ≤ f.natDegree + A.natDegree := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (euler_degree A) _)
  apply natDegree_mul_le.trans
  apply Nat.add_le_add_right
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact natDegree_C_mul_le ..
  · rw [show (2:(Polynomial (ZMod p)))=C (2:(ZMod p)) by rw [map_ofNat]]
    exact (natDegree_C_mul_le ..).trans (euler_degree f)

lemma lacSizeAux (A f W : (Polynomial (ZMod p))) (r b : ℕ)
    (d : f.natDegree + A.natDegree < b)
    (hr : 0 < r) (hrp : r < p) (hbp : b < p)
    (e : A=X^r*f^2+X^b*W) (eq : A=1-f*W) : r=b ∧ f.natDegree=0 := by
  have hb : 0 < b := by omega
  let B := f*(C (b:(ZMod p))*W + euler W) - (C (r:(ZMod p))*f + 2*euler f)*W
  have hB : B = 0 := by
    have h : f * euler A - (C (r:(ZMod p))*f + 2*euler f)*A = X^b*B := by
      rw [e]
      exact diffCancel f W r b
    have hv : (X:(Polynomial (ZMod p)))^b ∣ f * euler A - (C (r:(ZMod p))*f + 2*euler f)*A := ⟨_,h⟩
    have z := eq_zero_of_dvd_of_natDegree_lt hv
      (by rw [natDegree_X_pow]; exact (diffDegree A f r).trans_lt d)
    exact (mul_eq_zero.mp (h.symm.trans z)).resolve_left (pow_ne_zero _ X_ne_zero)
  have ez : A.eval 0 = 0 := by rw [e];simp [zero_pow hr.ne',zero_pow hb.ne']
  have ew : f.eval 0 * W.eval 0 = 1 := by
    rw [eq,eval_sub,eval_mul,eval_one] at ez
    exact (sub_eq_zero.mp ez).symm
  have hc := congrArg (fun g : (Polynomial (ZMod p)) => g.eval 0) hB
  simp only [B,eval_sub,eval_add,eval_mul,eval_C,euler_zero,eval_zero,mul_zero,
    add_zero] at hc
  have ee : (r:(ZMod p)) = (b:(ZMod p)) := by
    rw [←mul_one (r:(ZMod p)),←mul_one (b:(ZMod p)),←ew]
    linear_combination -hc
  have er : r=b := by
    have h := congrArg ZMod.val ee
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hrp,Nat.mod_eq_of_lt hbp] using h
  have dvd : (X:(Polynomial (ZMod p)))^b ∣ A := by rw [e,er];exact dvd_add (dvd_mul_right ..) (dvd_mul_right ..)
  have z := eq_zero_of_dvd_of_natDegree_lt dvd (by rw [natDegree_X_pow];omega)
  rw [z] at eq
  have hu := (sub_eq_zero.mp eq.symm).symm
  have hn : f*W ≠ 0 := by rw [hu]; exact one_ne_zero
  have df := natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [hu,natDegree_one] at df
  exact ⟨er, by omega⟩

theorem lacSize {b c L : ℕ} (f g : (Polynomial (ZMod p)))
    (hb : 0 < b) (ord : b ≤ c) (sum : b+c = p-1) (hl : p-1 < 4*L)
    (df : f.natDegree + L ≤ b) (dg : g.natDegree + L ≤ c)
    (fac : (X^b + f) * (X^c + g) = X^(p-1) - 1) :
    (b=c ∨ 2*b=c) ∧ f.natDegree = 0 := by
  let r := c-b
  let W := -(g+X^r*f)
  have ei : (X:(Polynomial (ZMod p)))^b*W = 1+f*g := by
    have eb : b+r=c := by unfold r;omega
    rw [←sum,pow_add] at fac
    unfold W
    rw [mul_neg,mul_add,←mul_assoc (X^b),←pow_add,eb]
    linear_combination -fac
  have eq : (1:(Polynomial (ZMod p)))-f*W = X^r*f^2+X^b*W := by
    rw [ei]
    unfold W
    ring
  by_cases w : W=0
  · rw [w,mul_zero,sub_zero,mul_zero,add_zero] at eq
    have hne : X^r*f^2 ≠ 0 := by rw [←eq];exact one_ne_zero
    have d := natDegree_X_pow_mul r (right_ne_zero_of_mul hne)
    rw [←eq,natDegree_one,natDegree_pow] at d
    unfold r at d
    exact ⟨Or.inl (by omega),by omega⟩
  have dw : W.natDegree+2*L ≤ c := by
    have e := natDegree_X_pow_mul b w
    rw [ei] at e
    have h := natDegree_add_le (1:(Polynomial (ZMod p))) (f*g)
    rw [natDegree_one,max_eq_right (Nat.zero_le _)] at h
    have d := h.trans natDegree_mul_le
    omega
  have h : f.natDegree + (1-f*W).natDegree < b := by
    have h := natDegree_sub_le (1:(Polynomial (ZMod p))) (f*W)
    rw [natDegree_one,max_eq_right (Nat.zero_le _)] at h
    have d := h.trans natDegree_mul_le
    omega
  have h1 : 0 < r := by unfold r; omega
  have h2 : r < p := by unfold r; omega
  have t := lacSizeAux _ _ _ _ _ h h1 h2 (by omega : b < p) eq rfl
  unfold r at t
  exact ⟨Or.inr (by omega), t.2⟩

end OMA.S_arxiv_2107_05744
end

-- Roots
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def rootP (T : Finset (ZMod p)) := ∏ t ∈ T, (X - C t)
noncomputable def resP (T : Finset (ZMod p)) (j : ℕ) := ∑ t ∈ T, C (t^j) * rootP (T.erase t)

lemma rootDegree (T : Finset (ZMod p)) : (rootP T).natDegree = T.card :=
  natDegree_finsetProd_X_sub_C_eq_card T id

lemma rootMonic (T : Finset (ZMod p)) : (rootP T).Monic := monic_prod_X_sub_C id T

lemma root_nonzero (T : Finset (ZMod p)) (no : (0:(ZMod p)) ∉ T) : (rootP T).eval 0 ≠ 0 := by
  rw [rootP,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hn : i ≠ 0 := by rintro rfl;exact no hi
  simp [hn]

lemma root_vanish (T : Finset (ZMod p)) {t : (ZMod p)} (h : t ∈ T) : (rootP T).eval t = 0 := by
  rw [rootP,eval_prod]
  exact prod_eq_zero h (by simp)

lemma resDegree (T : Finset (ZMod p)) (j : ℕ) : (resP T j).natDegree ≤ T.card-1 := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  apply (natDegree_C_mul_le ..).trans
  rw [rootDegree,card_erase_of_mem ht]

lemma resNext (T : Finset (ZMod p)) (j : ℕ) :
    X * resP T j = C (∑ t ∈ T, t^j) * rootP T + resP T (j+1) := by
  rw [resP,resP,Finset.mul_sum,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have e : rootP (T.erase t) * (X - C t) = rootP T :=
    Finset.prod_erase_mul T (fun k => X - C k) ht
  rw [←e,pow_succ,map_mul]
  ring

lemma resStart (T : Finset (ZMod p)) : euler (rootP T) - C (T.card:(ZMod p))*rootP T = resP T 1 := by
  have e : derivative (rootP T) = resP T 0 := by
    simp [rootP,resP,derivative_prod_finset]
  rw [euler,e,resNext]
  simp

lemma resIter (T : Finset (ZMod p)) (k : ℕ)
    (van : ∀ j, 1 ≤ j → j ≤ k → ∑ t ∈ T, t^j = 0) :
    X^k * (euler (rootP T) - C (T.card:(ZMod p))*rootP T) = resP T (k+1) := by
  induction k with
  | zero => rw [pow_zero,one_mul,resStart]
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih (fun j hj hk => van j hj (by omega)),
      resNext,van _ (by omega) (by omega),map_zero,zero_mul,zero_add]

lemma rootGap (T : Finset (ZMod p)) (np : 0 < T.card) (no : 0 ∉ T) (k : ℕ)
    (van : ∀ j, 1 ≤ j → j ≤ k → ∑ t ∈ T, t^j = 0) :
    (rootP T - X^T.card).natDegree + (k+1) ≤ T.card := by
  let f := rootP T - X^T.card
  have hf : f ≠ 0 := by
    intro bad
    have h := sub_eq_zero.mp bad
    apply root_nonzero T no
    rw [h,eval_pow,eval_X,zero_pow np.ne']
  let m := f.natDegree
  have hm : m < T.card := by
    have h : m ≤ T.card := (natDegree_sub_le ..).trans (by rw [rootDegree,natDegree_X_pow];simp)
    apply h.lt_of_ne
    intro he
    have hn : f.coeff m ≠ 0 := by rw [show m=f.natDegree from rfl,coeff_natDegree]
                                  exact leadingCoeff_ne_zero.mpr hf
    apply hn
    rw [he]
    have mc : (rootP T).coeff T.card = 1 := by
      conv_rhs => rw [←(rootMonic T).leadingCoeff]
      rw [←coeff_natDegree,rootDegree]
    rw [show f=rootP T-X^T.card from rfl,coeff_sub,mc,coeff_X_pow]
    simp
  have hj : T.card < p := by
    have e : T ⊂ (univ : Finset (ZMod p)) := ssubset_iff_of_subset (subset_univ _) |>.mpr
      ⟨0,mem_univ _,no⟩
    simpa [ZMod.card] using card_lt_card e
  let P := euler (rootP T) - C (T.card:(ZMod p))*rootP T
  have nz : P.coeff m ≠ 0 := by
    have ne : (m:(ZMod p)) ≠ (T.card:(ZMod p)) := by
      intro he
      have h := congrArg ZMod.val he
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hm.trans hj),
        Nat.mod_eq_of_lt hj] at h
      omega
    have hf' : f.coeff m ≠ 0 := by
      unfold m
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    unfold f at hf'
    rw [coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at hf'
    unfold P
    rw [coeff_sub,coeff_euler,coeff_C_mul,←sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr ne) hf'
  have nzP : P ≠ 0 := fun h => nz (by rw [h,coeff_zero])
  have h := resDegree T (k+1)
  rw [←resIter T k van,natDegree_X_pow_mul k nzP] at h
  have hh := le_natDegree_of_ne_zero nz
  change P.natDegree+k ≤ T.card-1 at h
  change m + (k+1) ≤ T.card
  omega

def nzField (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0
lemma nzSize (p : ℕ) [Fact p.Prime] : (nzField p).card = p-1 := by
  rw [nzField,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

lemma fieldRoots (p : ℕ) [hp : Fact p.Prime] :
    rootP (nzField p) = X^(p-1) - 1 := by
  let T := nzField p
  let h := rootP T - (X^(p-1) - 1)
  have hh : h.natDegree ≤ p-1 := by
    have e := rootDegree T
    rw [show T=nzField p from rfl,nzSize] at e
    apply (natDegree_sub_le ..).trans
    apply max_le e.le
    apply (natDegree_sub_le ..).trans
    simp
  have pos : 0 < p-1 := by have := hp.out.two_le;omega
  have high : h.coeff (p-1) = 0 := by
    have he : (rootP T).coeff (p-1) = 1 := by
      have e := rootDegree T
      rw [show T=nzField p from rfl,nzSize] at e
      change (rootP (nzField p)).coeff (p-1) = 1
      rw [←e,coeff_natDegree,(rootMonic _).leadingCoeff]
    unfold h
    rw [coeff_sub,coeff_sub,he,coeff_X_pow,coeff_one]
    simp [pos.ne']
  apply sub_eq_zero.mp
  change h=0
  by_cases hz : h=0
  · exact hz
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq h 0 (f:=fun i : ↥T => i.val)
    Subtype.val_injective
  · intro t
    have nt := (mem_erase.mp t.property).1
    have e := FiniteField.pow_card_sub_one_eq_one t.val nt
    rw [ZMod.card] at e
    simp [h,root_vanish T t.property,e]
  · rw [Fintype.card_coe,show T=nzField p from rfl,nzSize,natDegree_zero,max_eq_left
        (Nat.zero_le _)]
    apply hh.lt_of_ne
    intro eq
    rw [←eq,coeff_natDegree] at high
    exact (leadingCoeff_ne_zero.mpr hz) high

theorem lacSubset {T : Finset (ZMod p)} (no : 0 ∉ T)
    (np : 0 < T.card) (small : 2*T.card ≤ p-1)
    {k : ℕ} (big : p-1 < 4*(k+1))
    (van : ∀ j, 1 ≤ j → j ≤ k → ∑ t ∈ T, t^j = 0) :
    (2*T.card=p-1 ∨ 3*T.card=p-1) ∧
       ∃ c : (ZMod p), c ≠ 0 ∧ ∀ t ∈ T, t^T.card = c := by
  let U := nzField p \ T
  have htu : T ⊆ nzField p := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  have nu : 0 ∉ U := by simp [U,nzField]
  have cu : U.card = p-1-T.card := by rw [show U = _ from rfl,card_sdiff_of_subset htu,nzSize]
  have hb := rootGap T np no k van
  have lk : k < p-1 := by omega
  have vu (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ k) : ∑ t ∈ U, t^j = 0 := by
    have e := Finset.sum_sdiff htu (f:=fun t : (ZMod p) => t^j)
    rw [van j hj hj',add_zero] at e
    change (∑ t ∈ nzField p \ T, t^j) = 0
    have e0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rw [ZMod.card];omega)
    rw [←Finset.add_sum_erase _ _ (mem_univ (0:(ZMod p))),zero_pow (by omega : j ≠ 0),zero_add] at e0
    exact e.trans e0
  have hc := rootGap U (by omega) nu k vu
  let f := rootP T-X^T.card
  let g := rootP U-X^U.card
  have fac : (X^T.card+f)*(X^U.card+g) = X^(p-1)-1 := by
    rw [show X^T.card+f = rootP T by unfold f;ring,
      show X^U.card+g = rootP U by unfold g;ring,mul_comm,←fieldRoots]
    exact Finset.prod_sdiff htu
  have res := lacSize f g np (by omega) (by omega) big hb hc fac
  have e : rootP T = X^T.card + C (f.coeff 0) := by
    rw [←eq_C_of_natDegree_eq_zero res.2]
    unfold f
    ring
  refine ⟨by rcases res.1 with h|h <;> omega,-(f.coeff 0),?_,?_⟩
  · have h := root_nonzero T no
    rw [e,eval_add,eval_pow,eval_X,zero_pow np.ne',zero_add,eval_C] at h
    exact neg_ne_zero.mpr h
  · intro t ht
    have h := root_vanish T ht
    rw [e,eval_add,eval_pow,eval_X,eval_C] at h
    exact eq_neg_of_add_eq_zero_left h

end OMA.S_arxiv_2107_05744
end

-- Rays
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma frobDvd (q U : (Polynomial (ZMod p))) (a b : (ZMod p)) (r : ℕ)
    (hp : p=3*r+4) (dv : q ∣ C a*U^r-C b) :
    q ∣ C (a^3)*U^p - C (b^3)*U^4 := by
  have h := dvd_mul_of_dvd_left dv
    (((C a*U^r)^2 + (C a*U^r)*C b + (C b)^2)*U^4)
  rw [map_pow,map_pow,show U^p=(U^r)^3*U^4 by
    exact (congrArg (fun n : ℕ => U^n) hp).trans (by rw [pow_add,mul_comm 3 r,pow_mul])]
  convert h using 1
  ring

lemma noSmallFrob (q : (Polynomial (ZMod p))) {a b c : (ZMod p)} (ha : a ≠ 0) (hb : b ≠ 0)
    (r : ℕ) (hp4 : p=3*r+4) (hq : 4 < q.natDegree)
    (u : q ∣ C a*X^r-C b) (v : q ∣ C c*(X+1)^r-C (-b)) : False := by
  have h1 := frobDvd q X a b r hp4 u
  have h2 := frobDvd q (X+1) c (-b) r hp4 v
  let F := C (a^3)*C (c^3) - C (a^3)*C ((-b)^3)*(X+1)^4 + C (c^3)*C (b^3)*X^4
  have dvd : q ∣ F := by
    have w := dvd_sub (dvd_mul_of_dvd_right h2 (C (a^3)))
      (dvd_mul_of_dvd_right h1 (C (c^3)))
    rw [add_pow_char X 1 p,one_pow] at w
    unfold F
    convert w using 1
    ring
  have hi : F.natDegree ≤ 4 := by
    unfold F
    apply (natDegree_add_le ..).trans
    apply max_le
    · apply (natDegree_sub_le ..).trans
      apply max_le
      · rw [←map_mul,natDegree_C];omega
      · rw [←map_mul]
        apply (natDegree_C_mul_le ..).trans
        rw [natDegree_pow,show ((X:(Polynomial (ZMod p)))+1).natDegree = 1 by simpa using natDegree_X_add_C (1:(ZMod p))]
    · rw [←map_mul]
      apply (natDegree_C_mul_le ..).trans
      rw [natDegree_X_pow]
  have z := eq_zero_of_dvd_of_natDegree_lt dvd (hi.trans_lt hq)
  have hc := congrArg (fun f : (Polynomial (ZMod p)) => f.coeff 3) z
  simp only [F,coeff_add,coeff_sub,←map_mul,coeff_C_mul,coeff_C,coeff_X_add_one_pow,
    coeff_X_pow,coeff_zero] at hc
  have four : ((4:ℕ):(ZMod p)) ≠ 0 := by
    by_cases h : r=0
    · subst r
      have := hp.out
      rw [hp4] at this
      norm_num at this
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  norm_num at four hc
  simp [ha,hb,four] at hc

lemma noSquareRays (q : (Polynomial (ZMod p))) (a b c m : (ZMod p)) (ha : a ≠ 0) (hb : b ≠ 0)
    {d : ℕ} (hd : 10 ≤ d) (hdp : d < p) (hp4 : c ≠ 0 → p = 3*d+1)
    (eq : C a*X^d + C b + C c*(X+1)^d = C m*q^2) : False := by
  have nz : (d:(ZMod p)) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hdp
  have hq : 4 < q.natDegree := by
    have high : (C m*q^2).natDegree ≤ 2*q.natDegree :=
      (natDegree_C_mul_le ..).trans (natDegree_pow q 2).le
    rw [←eq] at high
    by_cases hc : c = 0
    · rw [hc,map_zero,zero_mul,add_zero,natDegree_add_eq_left_of_natDegree_lt,
        natDegree_C_mul ha,natDegree_X_pow] at high
      · omega
      · rw [natDegree_C,natDegree_C_mul ha,natDegree_X_pow];omega
    have dne : (C a*X^d+C b+C c*(X+1)^d).coeff (d-1) ≠ 0 := by
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X_add_one_pow,
        if_neg (by omega),if_neg (by omega)]
      rw [Nat.choose_symm (show 1≤d by omega)]
      simpa using mul_ne_zero hc nz
    have := le_natDegree_of_ne_zero dne
    omega
  have he : q ∣ C a*X^d + C b + C c*(X+1)^d := by
    rw [eq,sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have de := congrArg (derivative : (Polynomial (ZMod p)) →ₗ[(ZMod p)] (Polynomial (ZMod p))) eq
  simp only [derivative_mul,derivative_C,map_add,derivative_pow,derivative_X,
    derivative_one,zero_mul,zero_add,add_zero,mul_one] at de
  have dv : q ∣ C a*X^(d-1)+C c*(X+1)^(d-1) := by
    apply (dvd_C_mul nz).mp
    refine ⟨C m*C ((2:ℕ):(ZMod p))*derivative q,?_⟩
    norm_num at de ⊢
    linear_combination de
  rw [show X^d=(X:(Polynomial (ZMod p)))^(d-1)*X by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)],
    show (X+1)^d=(X+(1:(Polynomial (ZMod p))))^(d-1)*(X+1) by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]] at he
  have h1 : q ∣ C a*X^(d-1) - C b := by
    convert dvd_sub (dvd_mul_of_dvd_right dv (X+1)) he using 1
    ring
  have h2 : q ∣ C c*(X+1)^(d-1) - C (-b) := by
    rw [map_neg]
    convert dvd_sub he (dvd_mul_of_dvd_right dv X) using 1
    ring
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,map_neg,sub_neg_eq_add,zero_add] at h2
    have := natDegree_le_of_dvd h2 (C_ne_zero.mpr hb)
    rw [natDegree_C] at this
    omega
  have h := hp4 hc
  exact noSmallFrob q ha hb (d-1) (by omega) hq h1 h2

end OMA.S_arxiv_2107_05744
end

-- Leading
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

def shiftProj (t : (ZMod p)) : (GroupPoints p) ≃+ (GroupPoints p) where
  toFun z := (z.1+t*z.2,z.2)
  invFun z := (z.1-t*z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp;ring

lemma balImage {S D : Finset (GroupPoints p)} (bal : balanced S D) (f : (GroupPoints p) ≃+ (GroupPoints p)) :
    balanced (S.image f) (D.image f) := by
  intro g
  simp only [sum_image f.injective.injOn,←map_sub]
  exact (bal (fun t => g (f t))).trans (Equiv.sum_comp f.toEquiv g)

lemma scalarSq {S D : Finset (GroupPoints p)} (bal : balanced S D) (k : ℕ) (hk : 2*k < p)
    (lo : ∀ j < k, ∑ z ∈ D, z.1^(2*j) = 0) :
    (∑ z ∈ D, z.1^(2*k)) = -coef p (2*k) k * (∑ z ∈ S, z.1^k)^2 := by
  have h (m : ℕ) (h0 : ∀ i < m, mom S 1 i = 0) :
      (∑ z ∈ D, z.1^(2*m)) + coef p (2*m) m * (mom S 1 m)^2 = 0 := by
    rw [←isolate S _ _ h0]
    have he := bal (fun t => t.1^(2*m))
    simp [conv,Fintype.sum_prod_type,ZMod.card] at he ⊢
    exact he
  have lo' : ∀ m < k, mom S 1 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have e := h m (fun i hi => ih i hi (by omega))
      rw [lo m hm,zero_add] at e
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (coef_ne (by omega)))
  have e := eq_neg_of_add_eq_zero_left (h k lo')
  simpa [mom] using e

noncomputable def projP (S : Finset (GroupPoints p)) (n : ℕ) : (Polynomial (ZMod p)) :=
  ∑ z ∈ S, (C z.1 + X*C z.2)^n

lemma projEval (S : Finset (GroupPoints p)) (n : ℕ) (t : (ZMod p)) :
    (projP S n).eval t = ∑ z ∈ S, (z.1+t*z.2)^n := by
  simp only [projP,eval_finsetSum,eval_add,eval_mul,eval_pow,eval_X,eval_C]

lemma projDegree (S : Finset (GroupPoints p)) (n : ℕ) : (projP S n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro z _
  rw [natDegree_pow]
  have h : (C z.1+X*C z.2).natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  simpa using Nat.mul_le_mul_left n h

lemma projSq {S D : Finset (GroupPoints p)} (bal : balanced S D) (k : ℕ) (hk : 2*k < p)
    (lo : ∀ j < k, projP D (2*j) = 0) :
    projP D (2*k) = C (-coef p (2*k) k) * (projP S k)^2 := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α:=(ZMod p)))
  · intro t
    have l (j : ℕ) (hj : j < k) : ∑ z ∈ D.image (shiftProj t), z.1^(2*j)=0 := by
      rw [sum_image (shiftProj t).injective.injOn]
      change ∑ z ∈ D, (z.1+t*z.2)^(2*j)=0
      rw [←projEval,lo j hj,eval_zero]
    have he := scalarSq (balImage bal (shiftProj t)) k hk l
    rw [sum_image (shiftProj t).injective.injOn,sum_image (shiftProj t).injective.injOn] at he
    rw [projEval,eval_mul,eval_C,eval_pow,projEval]
    exact he
  · rw [ZMod.card]
    apply max_lt
    · exact (projDegree D _).trans_lt hk
    · apply (natDegree_C_mul_le ..).trans_lt
      rw [natDegree_pow]
      exact (Nat.mul_le_mul_left _ (projDegree S k)).trans_lt hk

theorem projNoRays {S D : Finset (GroupPoints p)} (bal : balanced S D)
    {d : ℕ} (hd : 10 ≤ d) (ev : Even d) (hdp : d < p)
    (lo : ∀ j < d, projP D j = 0)
    (a b c : (ZMod p)) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0 → p=3*d+1)
    (eq : projP D d = C a*X^d+C b+C c*(X+1)^d) : False := by
  obtain ⟨k,hk⟩ := ev
  have e : d=2*k := by omega
  have h := projSq bal k (by omega) (fun j hj => lo _ (by omega))
  rw [←e] at h
  exact noSquareRays _ _ _ _ _ ha hb hd hdp hc (eq.symm.trans h)

end OMA.S_arxiv_2107_05744
end

-- Axis
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma lacSmall {T : Finset (ZMod p)} (no : 0 ∉ T)
    (np : 0 < T.card) (small : 2*T.card ≤ p-1)
    {k : ℕ} (big : p-1 < 4*(k+1))
    (van : ∀ j, 1 ≤ j → j ≤ k → ∑ t ∈ T, t^j = 0) :
    (2*T.card=p-1 ∨ 3*T.card=p-1) ∧
     (∀ j, 0 < j → j < T.card → ∑ t ∈ T, t^j = 0) ∧
      ∑ t ∈ T, t^T.card ≠ 0 := by
  obtain ⟨size,c,hc,eq⟩ := lacSubset no np small big van
  have poly : rootP T = X^T.card - C c := by
    have he : rootP T - X^T.card = - C c := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun t : ↥T => t.val)
        Subtype.val_injective
      · intro t
        simp [root_vanish T t.property,eq t.val t.property]
      · have h := rootGap T np no k van
        rw [Fintype.card_coe,natDegree_neg,natDegree_C]
        omega
    linear_combination he
  refine ⟨size,?_,?_⟩
  · have aux : ∀ j, 0 < j → j < T.card → (resP T j).natDegree ≤ j-1 ∧
        ∑ t ∈ T, t^j = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj hjt
        have low : (resP T j).natDegree ≤ j-1 := by
          obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
          cases l with
          | zero =>
            rw [←resStart,poly]
            have e : euler ((X:(Polynomial (ZMod p)))^T.card - C c) = C (T.card:(ZMod p))*X^T.card := by
              rw [←euler_X]
              simp [euler]
            rw [e,show C (T.card:(ZMod p))*X^T.card-C (T.card:(ZMod p))*(X^T.card-C c)=
              C ((T.card:(ZMod p))*c) by rw [map_mul];ring,natDegree_C]
          | succ i =>
            obtain ⟨lo,v⟩ := ih (i+1) (by omega) (by omega) (by omega)
            have h := resNext T (i+1)
            rw [v,map_zero,zero_mul,zero_add] at h
            rw [←h]
            exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
        refine ⟨low,?_⟩
        by_contra hn
        have e := resNext T j
        have h1 : (X*resP T j).natDegree ≤ j :=
          natDegree_mul_le.trans (by rw [natDegree_X];omega)
        have h2 := resDegree T (j+1)
        have h3 := (natDegree_sub_le (X*resP T j) (resP T (j+1)))
        rw [e,add_sub_cancel_right,natDegree_C_mul hn,rootDegree] at h3
        rw [e] at h1
        omega
    exact fun j h h' => (aux j h h').2
  · rw [sum_congr (g:=fun _ => c) rfl eq,sum_const,nsmul_eq_mul]
    have h : (T.card:(ZMod p)) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt np (by omega)
    exact mul_ne_zero h hc

def rayOrder (T : Finset (ZMod p)) := min T.card (p-1-T.card)
def RayLeading (T : Finset (ZMod p)) (d : ℕ) :=
    (∀ j, 0 < j → j < d → ∑ t ∈ T, t^j = 0) ∧ (∑ t ∈ T, t^d) ≠ 0

lemma rayLeading {T : Finset (ZMod p)} (no : 0 ∉ T)
    (np : 0 < T.card) (proper : T.card < p-1)
    {k : ℕ} (big : p-1 < 4*(k+1)) (small : k < p-1)
    (van : ∀ j, 1 ≤ j → j ≤ k → ∑ t ∈ T, t^j = 0) :
    (2*rayOrder T=p-1 ∨ 3*rayOrder T=p-1) ∧ RayLeading T (rayOrder T) := by
  unfold rayOrder
  by_cases sm : 2*T.card ≤ p-1
  · rw [min_eq_left (by omega : T.card ≤ p-1-T.card)]
    exact lacSmall no np sm big van
  let U := nzField p \ T
  have sub : T ⊆ nzField p := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  have nu : 0 ∉ U := by simp [U,nzField]
  have cu : U.card = p-1-T.card := by unfold U;rw [card_sdiff_of_subset sub,nzSize]
  have e (j : ℕ) (hj : 0 < j) (hj' : j < p-1) :
      (∑ t ∈ U, t^j) + ∑ t ∈ T, t^j = 0 := by
    have e0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rwa [ZMod.card])
    rw [←Finset.add_sum_erase _ _ (mem_univ (0:(ZMod p))),zero_pow hj.ne',zero_add] at e0
    exact (Finset.sum_sdiff sub).trans e0
  have vu (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k) : ∑ t ∈ U, t^j = 0 := by
    have h := e j hj (by omega)
    rwa [van j hj hk,add_zero] at h
  obtain ⟨size,l,h⟩ := lacSmall nu (by omega) (by omega) big vu
  rw [min_eq_right (by omega : p-1-T.card ≤ T.card),←cu]
  refine ⟨size,?_,?_⟩
  · intro j hj jl
    have he := e j hj (by omega)
    rwa [l j hj jl,zero_add] at he
  · intro z
    have he := e U.card (by omega) (by omega)
    rw [z,add_zero] at he
    exact h he

end OMA.S_arxiv_2107_05744
end

-- Three
section
open Polynomial Finset
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

def xt (t : (ZMod p)) : (GroupPoints p) := (t,0)
def yt (t : (ZMod p)) : (GroupPoints p) := (0,t)
def zt (t : (ZMod p)) : (GroupPoints p) := (t,t)

def rayPts (D : Finset (GroupPoints p)) (r : (ZMod p) → (GroupPoints p)) := univ.filter (fun t => t ≠ 0 ∧ r t ∈ D)

lemma rm_zero (D : Finset (GroupPoints p)) (r : (ZMod p) → (GroupPoints p)) : 0 ∉ rayPts D r := by simp [rayPts]

def raysCover (D : Finset (GroupPoints p)) :=
  (0:(GroupPoints p)) ∈ D ∧ ∀ z ∈ D, z.2=0 ∨ z.1=0 ∨ z.1=z.2

lemma raysSum {D : Finset (GroupPoints p)} (cover : raysCover D) {M : Type*} [AddCommMonoid M]
    (g : (GroupPoints p) → M) : (∑ z ∈ D, g z) =
      g 0 + (((∑ t ∈ rayPts D xt, g (xt t)) + ∑ t ∈ rayPts D yt, g (yt t)) +
        ∑ t ∈ rayPts D zt, g (zt t)) := by
  let A := (rayPts D xt).image xt
  let B := (rayPts D yt).image yt
  let E := (rayPts D zt).image zt
  have ax (z : (GroupPoints p)) : z ∈ A ↔ z.1 ≠ 0 ∧ z.2 = 0 ∧ z ∈ D := by
    obtain ⟨x,y⟩ := z
    simp only [A,mem_image,rayPts,xt,Prod.mk.injEq]
    grind
  have byy (z : (GroupPoints p)) : z ∈ B ↔ z.2 ≠ 0 ∧ z.1 = 0 ∧ z ∈ D := by
    obtain ⟨x,y⟩ := z
    simp only [B,mem_image,rayPts,yt,Prod.mk.injEq]
    grind
  have ez (z : (GroupPoints p)) : z ∈ E ↔ z.1 ≠ 0 ∧ z.1 = z.2 ∧ z ∈ D := by
    obtain ⟨x,y⟩ := z
    simp only [E,mem_image,rayPts,zt,Prod.mk.injEq]
    grind
  have h : D = insert 0 (A ∪ B ∪ E) := by
    ext z
    rw [mem_insert,mem_union,mem_union,ax,byy,ez]
    have e : z = 0 ↔ z.1 = 0 ∧ z.2 = 0 := Prod.ext_iff
    have h1 := cover.1
    have h2 := cover.2 z
    by_cases hz : z=0
    · simp [hz,h1]
    · rw [e] at hz ⊢
      grind
  have h0 : (0:(GroupPoints p)) ∉ A ∪ B ∪ E := by simp [ax,byy,ez]
  have h1 : Disjoint A B := disjoint_left.mpr (fun z a b => (ax z|>.mp a).1 (byy z|>.mp b).2.1)
  have h2 : Disjoint (A∪B) E := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨u,v,w⟩ := (ez z).mp he
    rcases mem_union.mp hz with ha|hb
    · exact u (v.trans ((ax z).mp ha).2.1)
    · exact u ((byy z).mp hb).2.1
  have i1 : Function.Injective (xt (p:=p)) := fun a b h => congrArg Prod.fst h
  have i2 : Function.Injective (yt (p:=p)) := fun a b h => congrArg Prod.snd h
  have i3 : Function.Injective (zt (p:=p)) := fun a b h => congrArg Prod.fst h
  conv_lhs => rw [h,sum_insert h0,sum_union h2,sum_union h1]
  unfold A B E
  rw [sum_image i1.injOn,sum_image i2.injOn,sum_image i3.injOn]

lemma rayOdd {D : Finset (GroupPoints p)} (neg : ∀ z ∈ D, -z ∈ D)
    (hp3 : 3 ≤ p) (r : (ZMod p) → (GroupPoints p)) (er : ∀ t, r (-t) = -r t) (n : ℕ) (odd : Odd n) :
    ∑ t ∈ rayPts D r, t^n = 0 := by
  let T := rayPts D r
  have ne (t : (ZMod p)) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨_,hn,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr hn,by rw [er];exact neg _ h⟩
  have e : T.image Neg.neg = T := by
    apply eq_of_subset_of_card_le
    · rintro _ hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact ne t ht
    · rw [card_image_of_injective _ neg_injective]
  have es : (∑ t ∈ T, t^n) = -(∑ t ∈ T, t^n) := by
    conv_lhs => rw [←e,sum_image neg_injective.injOn]
    simp only [odd.neg_pow,Finset.sum_neg_distrib]
  have two : ((2:ℕ):(ZMod p)) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply mul_left_cancel₀ two
  rw [Nat.cast_ofNat,two_mul,mul_zero,←eq_neg_iff_add_eq_zero]
  exact es

lemma raysLow {D : Finset (GroupPoints p)} (cover : raysCover D) (neg : ∀ z ∈ D, -z ∈ D)
    (hp3 : 3 ≤ p) {k : ℕ} (lo : ∀ i j, i+j ≤ k → raw D i j = 0)
    (n : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    (∑ t ∈ rayPts D xt, t^n) = 0 ∧ (∑ t ∈ rayPts D yt, t^n) = 0 ∧
      (∑ t ∈ rayPts D zt, t^n) = 0 := by
  by_cases h : n = 1
  · subst n
    exact ⟨rayOdd neg hp3 xt (by simp [xt]) 1 odd_one,rayOdd neg hp3 yt (by simp [yt]) 1 odd_one,
      rayOdd neg hp3 zt (by simp [zt]) 1 odd_one⟩
  have h1 := lo 1 (n-1) (by omega)
  have h2 := lo n 0 (by omega)
  have h3 := lo 0 n (by omega)
  rw [raw,raysSum cover] at h1 h2 h3
  have e (t : (ZMod p)) : t * t^(n-1) = t^n := by rw [←pow_succ',Nat.sub_add_cancel hn]
  simp [xt,yt,zt,zero_pow (by omega : n-1≠0),e] at h1
  simp [xt,yt,zt,zero_pow (by omega : n≠0),h1] at h2 h3
  exact ⟨h2,h3,h1⟩

lemma raysProj {D : Finset (GroupPoints p)} (cover : raysCover D) {j : ℕ} (hj : 0 < j) :
    projP D j = C (∑ t ∈ rayPts D yt, t^j) * X^j + C (∑ t ∈ rayPts D xt, t^j) +
      C (∑ t ∈ rayPts D zt, t^j) * (X+1)^j := by
  rw [projP,raysSum cover]
  have hz (t : (ZMod p)) : (C t + X*C t)^j = C (t^j) * (X+1)^j := by
    rw [map_pow,←mul_pow]
    congr 1
    ring
  have hx (t : (ZMod p)) : (X*C t)^j = C (t^j) * X^j := by
    rw [map_pow,mul_pow,mul_comm]
  simp only [xt,yt,zt,Prod.fst_zero,Prod.snd_zero,map_zero,mul_zero,add_zero,zero_add,
    zero_pow hj.ne',hz,hx,map_sum,sum_mul,map_pow]
  ring

lemma orderCases {n a b c : ℕ} (np : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (sum : a+b+c=n)
    (e1 : 2*min a (n-a)=n ∨ 3*min a (n-a)=n)
    (e2 : 2*min b (n-b)=n ∨ 3*min b (n-b)=n)
    (e3 : c=0 ∨ 2*min c (n-c)=n ∨ 3*min c (n-c)=n) :
    min a (n-a) = min b (n-b) ∧
      (c=0 ∨ (min a (n-a)=min c (n-c) ∧ 3*min a (n-a)=n)) := by omega

theorem notThree {S D : Finset (GroupPoints p)} (bal : balanced S D) (card : D.card=p)
    (cover : raysCover D) (neg : ∀ z ∈ D, -z ∈ D)
    (hp19 : 19 ≤ p) {k : ℕ} (hk8 : 8 ≤ k) (big : p-1 < 4*(k+1)) (small : k < p-1)
    (lo : ∀ i j, i+j ≤ k → raw D i j = 0)
    (hx : 0 < (rayPts D xt).card) (hy : 0 < (rayPts D yt).card) : False := by
  let A := rayPts D xt
  let B := rayPts D yt
  let E := rayPts D zt
  have sum : A.card + B.card + E.card = p-1 := by
    have h := raysSum cover (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,card] at h
    unfold A B E
    omega
  change 0 < A.card at hx
  change 0 < B.card at hy
  have v := raysLow cover neg (by omega) lo
  obtain ⟨sa,la⟩ := rayLeading (rm_zero D xt) hx (by change A.card < _;omega) big small
    (fun n hn hk => (v n hn hk).1)
  obtain ⟨sb,lb⟩ := rayLeading (rm_zero D yt) hy (by change B.card < _;omega) big small
    (fun n hn hk => (v n hn hk).2.1)
  have cz : E.card=0 ∨ ((2*rayOrder E=p-1 ∨ 3*rayOrder E=p-1) ∧ RayLeading E (rayOrder E)) := by
    by_cases hz : E.card=0
    · exact Or.inl hz
    · exact Or.inr (rayLeading (rm_zero D zt) (by omega)
        (by omega) big small (fun n hn hk => (v n hn hk).2.2))
  have oc := orderCases (by omega : 0 < p-1) hx hy sum sa sb (cz.imp_right And.left)
  change rayOrder A = rayOrder B ∧
    (E.card=0 ∨ rayOrder A=rayOrder E ∧ 3*rayOrder A=p-1) at oc
  let d := rayOrder A
  change 2*d=p-1 ∨ 3*d=p-1 at sa
  change RayLeading A d at la
  change RayLeading B (rayOrder B) at lb
  rw [←oc.1] at lb
  change RayLeading B d at lb
  have ed : Even d := by
    by_contra hn
    exact la.2 (rayOdd neg (by omega) xt (by simp [xt]) d (Nat.not_even_iff_odd.mp hn))
  have pd : 10 ≤ d := by
    have large : k < d := by
      by_contra! h
      exact la.2 (v d (by omega) h).1
    obtain ⟨u,eq⟩ := ed
    omega
  have htz (j : ℕ) (hj : 0 < j) (hjd : j < d) : ∑ t ∈ E, t^j = 0 := by
    rcases oc.2 with he|⟨he,h3⟩
    · rw [card_eq_zero.mp he,sum_empty]
    · have hz := (cz.resolve_left (by intro eq;unfold rayOrder at he;unfold d rayOrder at pd;omega)).2
      rw [←he] at hz
      exact hz.1 j hj hjd
  have l (j : ℕ) (hj : j < d) : projP D j = 0 := by
    by_cases h : j=0
    · simp [projP,h,card]
    have hj0 : 0 < j := Nat.pos_of_ne_zero h
    rw [raysProj cover hj0]
    change C (∑ t ∈ B, t^j) * X^j + C (∑ t ∈ A, t^j) +
      C (∑ t ∈ E, t^j)*(X+1)^j = 0
    simp [htz j hj0 hj,la.1 j hj0 hj,lb.1 j hj0 hj]
  apply projNoRays bal pd ed (by omega) l _ _ _ lb.2 la.2 _ (raysProj cover (by omega))
  intro hn
  rcases oc.2 with he|⟨_,h3⟩
  · change (∑ t ∈ E, t^d) ≠ 0 at hn
    rw [card_eq_zero.mp he,sum_empty] at hn
    contradiction
  · change 3*d=p-1 at h3
    omega

end OMA.S_arxiv_2107_05744
end

-- Transport
section
open SidonPencil Finset Polynomial
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma fieldScale (f : (GroupPoints p) ≃+ (GroupPoints p)) (x : (ZMod p)) (z : (GroupPoints p)) : f (x • z) = x • f z := by
  simpa only [←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using map_nsmul f x.val z

lemma coordMap (f : (GroupPoints p) ≃+ (GroupPoints p)) (z : (GroupPoints p)) :
    f z = z.1 • f (1,0) + z.2 • f (0,1) := by
  rw [←fieldScale,←fieldScale,←map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk]

lemma powerSpace {Ω : Type*} {x y f : Ω → (ZMod p)} (hf : f ∈ space x y 1) (n : ℕ) :
    f^n ∈ space x y n := by
  induction n with
  | zero => rw [pow_zero];exact oneSpace x y 0
  | succ n ih => rw [pow_succ];exact prodSpace ih hf

lemma rawMap (D : Finset (GroupPoints p)) (f : (GroupPoints p) ≃+ (GroupPoints p)) (k : ℕ)
    (lo : ∀ i j, i+j ≤ k → raw D i j = 0) :
    ∀ i j, i+j ≤ k → raw (D.image f) i j = 0 := by
  let x : ↥D → (ZMod p) := fun z => z.val.1
  let y : ↥D → (ZMod p) := fun z => z.val.2
  have van (i j : ℕ) (h : i+j ≤ k) : ∑ z, x z^i*y z^j = 0 := by
    change ∑ z ∈ D.attach, z.val.1^i*z.val.2^j=0
    rw [Finset.sum_attach D (fun z => z.1^i*z.2^j)]
    exact lo i j h
  have comb (a b : (ZMod p)) : a • x + b • y ∈ space x y 1 := by
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (by simpa using xSpace (oneSpace x y 0))
    · exact Submodule.smul_mem _ _ (by simpa using ySpace (oneSpace x y 0))
  have hx : (fun z : ↥D => (f z.val).1) ∈ space x y 1 := by
    convert comb (f (1,0)).1 (f (0,1)).1 using 1
    ext z
    rw [coordMap f z.val]
    simp [x,y,mul_comm]
  have hy : (fun z : ↥D => (f z.val).2) ∈ space x y 1 := by
    convert comb (f (1,0)).2 (f (0,1)).2 using 1
    ext z
    rw [coordMap f z.val]
    simp [x,y,mul_comm]
  intro i j h
  rw [raw,sum_image f.injective.injOn,←Finset.sum_attach]
  exact sum_zeros x y k van _ h _ (prodSpace (powerSpace hx i) (powerSpace hy j))

lemma negMap (D : Finset (GroupPoints p)) (f : (GroupPoints p) ≃+ (GroupPoints p)) (neg : ∀ z ∈ D, -z ∈ D) :
    ∀ z ∈ D.image f, -z ∈ D.image f := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨-w, neg _ hw, map_neg f _⟩

def linearAxes (u v a b : (ZMod p)) (huv : u ≠ v) (ha : a ≠ 0) (hb : b ≠ 0) : (GroupPoints p) ≃+ (GroupPoints p) where
  toFun z := (a*(z.2-v*z.1),b*(z.2-u*z.1))
  invFun z := ((z.1/a-z.2/b)/(u-v),(u*z.1/a-v*z.2/b)/(u-v))
  left_inv z := by
    have h := sub_ne_zero.mpr huv
    ext <;> simp only <;> field_simp <;> ring
  right_inv z := by
    have h := sub_ne_zero.mpr huv
    ext <;> simp only <;> field_simp <;> ring
  map_add' z w := by ext <;> simp <;> ring

lemma cubicSplit (a b c u v : (ZMod p)) (huv : u ≠ v)
    (hu : u^3+a*u^2+b*u+c=0) (hv : v^3+a*v^2+b*v+c=0)
    (x y : (ZMod p)) (e : y^3+a*x*y^2+b*x^2*y+c*x^3=0) :
    y=u*x ∨ y=v*x ∨ y=(-a-u-v)*x := by
  have t : u^2+u*v+v^2+a*(u+v)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination hu - hv
  have z : (y-u*x)*(y-v*x)*(y-(-a-u-v)*x) = 0 := by
    linear_combination e - x^3*hu - x^2*(y-u*x)*t
  simp only [mul_eq_zero,sub_eq_zero] at z
  tauto

theorem noThreeSlopes (S D : Finset (GroupPoints p)) (bal : balanced S D) (card : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (neg : ∀ z ∈ D, -z ∈ D)
    (large : 18 < p) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (u v w : (ZMod p)) (huv : u ≠ v)
    (ls : ∀ z ∈ D, z.2=u*z.1 ∨ z.2=v*z.1 ∨ z.2=w*z.1)
    (r s : (ZMod p)) (hr : r ≠ 0) (hs : s ≠ 0) (hu : (r,u*r) ∈ D) (hv : (s,v*s) ∈ D) :
    False := by
  obtain ⟨a,b,ha,hb,hw⟩ :
      ∃ a b : (ZMod p), a ≠ 0 ∧ b ≠ 0 ∧ (w=u ∨ w=v ∨ a*(w-v)=b*(w-u)) := by
    by_cases h : w = u
    · exact ⟨1,1,one_ne_zero,one_ne_zero,Or.inl h⟩
    by_cases j : w = v
    · exact ⟨1,1,one_ne_zero,one_ne_zero,Or.inr (Or.inl j)⟩
    exact ⟨w-u,w-v,sub_ne_zero.mpr h,sub_ne_zero.mpr j,Or.inr (Or.inr (mul_comm _ _))⟩
  let f := linearAxes u v a b huv ha hb
  have cover : raysCover (D.image f) := by
    refine ⟨mem_image.mpr ⟨0,zero,map_zero f⟩,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simp only [f,linearAxes,AddEquiv.coe_mk,Equiv.coe_fn_mk]
    rcases ls x hx with h|h|h
    · left;rw [h,sub_self,mul_zero]
    · right;left;rw [h,sub_self,mul_zero]
    rcases hw with h'|h'|h'
    · left;rw [h,h',sub_self,mul_zero]
    · right;left;rw [h,h',sub_self,mul_zero]
    · right;right;rw [h];linear_combination x.1*h'
  apply notThree (balImage bal f) (by rw [card_image_of_injective D f.injective,card])
    cover (negMap D f neg) (by omega) (by omega) (by omega) (by omega) (rawMap D f _ lo)
  · apply card_pos.mpr
    refine ⟨a*((u-v)*r),mem_filter.mpr ⟨mem_univ _,mul_ne_zero ha
      (mul_ne_zero (sub_ne_zero.mpr huv) hr),mem_image.mpr ⟨_,hu,?_⟩⟩⟩
    change (a*(u*r-v*r),b*(u*r-u*r)) = (a*((u-v)*r),0)
    rw [sub_mul,sub_self,mul_zero]
  · apply card_pos.mpr
    refine ⟨b*((v-u)*s),mem_filter.mpr ⟨mem_univ _,mul_ne_zero hb
      (mul_ne_zero (sub_ne_zero.mpr huv.symm) hs),mem_image.mpr ⟨_,hv,?_⟩⟩⟩
    change (a*(v*s-v*s),b*(v*s-u*s)) = (0,b*((v-u)*s))
    rw [sub_mul,sub_self,mul_zero]

lemma uniqueSlope (S D : Finset (GroupPoints p)) (bal : balanced S D) (card : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (neg : ∀ z ∈ D, -z ∈ D)
    (large : 18 < p) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (a b c : (ZMod p))
    (eq : ∀ z ∈ D, z.2^3+a*z.1*z.2^2+b*z.1^2*z.2+c*z.1^3=0) :
    ∃ u : (ZMod p), ∀ z ∈ D, z.2=u*z.1 := by
  have sl (z : (GroupPoints p)) (hz : z ∈ D) (hne : z ≠ 0) :
      ∃ u : (ZMod p), z.1 ≠ 0 ∧ z.2=u*z.1 ∧ u^3+a*u^2+b*u+c=0 := by
    have e := eq z hz
    have nx : z.1 ≠ 0 := by
      intro h
      simp [h] at e
      exact hne (Prod.ext h e)
    refine ⟨z.2/z.1,nx,(div_mul_cancel₀ _ nx).symm,?_⟩
    field_simp
    linear_combination e
  by_cases h : ∃ z ∈ D, z ≠ (0:(GroupPoints p))
  · obtain ⟨z,hz,nz⟩ := h
    obtain ⟨u,hr,hu,eu⟩ := sl z hz nz
    refine ⟨u,?_⟩
    intro t ht
    by_contra h
    have nt : t ≠ 0 := by rintro rfl;simp at h
    obtain ⟨v,hs,hv,ev⟩ := sl t ht nt
    have huv : u ≠ v := fun he => h (he.symm ▸ hv)
    exact noThreeSlopes S D bal card zero neg large lo u v (-a-u-v) huv
      (fun w hw => cubicSplit a b c u v huv eu ev w.1 w.2 (eq w hw))
      z.1 t.1 hr hs (by rw [←hu];exact hz) (by rw [←hv];exact ht)
  · push Not at h
    exact ⟨0,fun z hz => by rw [h z hz];simp⟩

theorem homogeneousMain (S D : Finset (GroupPoints p)) (size : S.card = p) (sid : IsSidon S)
    (miss : (D : Set (GroupPoints p)) = missingDifferences S) (card : D.card=p)
    (large : 18 < p) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (t a b c : (ZMod p))
    (eq : ∀ z ∈ D, let x := z.1-t*z.2
                   z.2^3+a*x*z.2^2+b*x^2*z.2+c*x^3=0) :
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p := by
  obtain ⟨E,em,_,bal⟩ := balanced_of_sidon S size sid
  have de : D=E := coe_injective (miss.trans em.symm)
  subst E
  have zero : (0:(GroupPoints p)) ∈ D := by
    change (0:(GroupPoints p)) ∈ (D : Set (GroupPoints p))
    rw [miss]
    exact Or.inl rfl
  have neg : ∀ z ∈ D, -z ∈ D := by
    intro z hz
    change -z ∈ (D : Set (GroupPoints p))
    rw [miss]
    apply neg_missing
    rwa [←miss]
  let f := (shiftProj t).symm
  obtain ⟨u,hu⟩ := uniqueSlope _ _ (balImage bal f)
    (by rw [card_image_of_injective D f.injective,card])
    (mem_image.mpr ⟨0,zero,map_zero f⟩)
    (negMap D f neg) large (rawMap D f _ lo) a b c
    (by intro z hz;obtain ⟨w,hw,rfl⟩ := mem_image.mp hz;exact eq w hw)
  apply subgroup_of_line S size sid f u
  intro z hz
  rw [←miss] at hz
  exact hu _ (mem_image_of_mem _ hz)

end OMA.S_arxiv_2107_05744
end

-- Jets
section
open scoped Classical
open Polynomial Finset
namespace SidonJets
variable {K : Type*} [Field K]
noncomputable section

def P (T : Finset K) := ∏ t ∈ T, (X-C t)
def A (T : Finset K) (f : K → K) := ∑ t ∈ T, C (f t)*P (T.erase t)

lemma degP (T : Finset K) : (P T).natDegree = T.card :=
  natDegree_finsetProd_X_sub_C_eq_card T id

lemma monP (T : Finset K) : (P T).Monic := monic_prod_X_sub_C id T

lemma evP (T : Finset K) {t : K} (h : t ∈ T) : (P T).eval t = 0 := by
  rw [P,eval_prod]
  exact prod_eq_zero h (by simp)

lemma nevP (T : Finset K) {t : K} (h : t ∉ T) : (P T).eval t ≠ 0 := by
  rw [P,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro a ha
  simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
  exact fun e => h (e.symm ▸ ha)

lemma divP {T : Finset K} {q : (Polynomial K)} (h : ∀ t ∈ T, q.eval t = 0) : P T ∣ q := by
  induction T using Finset.induction_on generalizing q with
  | empty => simp [P]
  | @insert a s ha ih =>
    obtain ⟨f,hf⟩ := (dvd_iff_isRoot.mpr (h a (mem_insert_self _ _)) :
      X - C a ∣ q)
    rw [P,prod_insert ha,hf]
    apply mul_dvd_mul_left
    apply ih
    intro t ht
    have e := h t (mem_insert_of_mem ht)
    rw [hf,eval_mul,eval_sub,eval_X,eval_C] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun h => ha (h ▸ ht)))

lemma degA (T : Finset K) (f : K → K) : (A T f).natDegree ≤ T.card-1 := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  apply (natDegree_C_mul_le ..).trans
  rw [degP,card_erase_of_mem ht]

lemma evA {T : Finset K} (f : K → K) {t : K} (h : t ∈ T) :
    (A T f).eval t = f t * (P (T.erase t)).eval t := by
  rw [A,eval_finsetSum,sum_eq_single_of_mem t h]
  · simp
  · intro j hj ne
    rw [eval_mul,evP _ (mem_erase.mpr ⟨ne.symm,h⟩),mul_zero]

lemma iterA (T : Finset K) (f : K → K) :
    X * A T f = C (∑ t ∈ T, f t)*P T + A T (fun t => t*f t) := by
  rw [A,A,Finset.mul_sum,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have e : P (T.erase t)*(X-C t) = P T := prod_erase_mul T (fun k => X-C k) ht
  rw [←e,map_mul]
  ring

lemma jetHigh (T : Finset K) (f : K → K) (n : ℕ)
    (van : ∀ i < n, ∑ t ∈ T, t^i*f t=0) :
    X^n * A T f = A T (fun t => t^n*f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih (fun j hj => van j (by omega)),iterA,
      van _ (by omega),map_zero,zero_mul,zero_add]
    simp only [pow_succ',mul_assoc]

lemma jetLow (T : Finset K) (f : K → K) (n : ℕ) (no : 0 ∉ T)
    (van : ∀ i, 1 ≤ i → i ≤ n → ∑ t ∈ T, t⁻¹^i*f t=0) :
    X^n ∣ A T f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g : K → K := fun t => t⁻¹*f t
    have h : X*A T g = A T f := by
      have vh := van 1 (by omega) (by omega)
      simp only [pow_one] at vh
      rw [iterA,show ∑ t ∈ T, g t = 0 from vh,map_zero,zero_mul,zero_add]
      apply sum_congr rfl
      intro t ht
      have hn : t ≠ 0 := by rintro rfl;exact no ht
      simp only [g,mul_inv_cancel_left₀ hn]
    rw [←h,pow_succ']
    apply mul_dvd_mul_left
    apply ih
    intro i hi hn
    simpa only [g,pow_succ,mul_assoc] using van (i+1) (by omega) (by omega)

def errorP (T : Finset K) := (X-1)*derivative (P T) - C (T.card:K)*P T

lemma errorA (T : Finset K) : errorP T = A T (fun t => t-1) := by
  have e : derivative (P T) = A T (fun _ => 1) := by
    simp [P,A,derivative_prod_finset]
  rw [errorP,e,sub_mul,iterA]
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul]
  simp only [A]
  simp only [map_sub,map_one,sub_mul,one_mul,sum_sub_distrib]
  ring

lemma errorJets (T : Finset K) (no : 0 ∉ T) (none : 1 ∉ T) (nt : 0 < T.card)
    (L : ℕ) (pos : ∀ i, i ≤ L → ∑ t ∈ T, t^i = (T.card:K))
    (neg : ∀ i, i ≤ L → ∑ t ∈ T, t⁻¹^i = (T.card:K)) :
    errorP T ≠ 0 ∧ X^L ∣ errorP T ∧ (errorP T).natDegree + L ≤ T.card-1 := by
  have nz : errorP T ≠ 0 := by
    obtain ⟨t,ht⟩ := card_pos.mp nt
    have h1 : t ≠ 1 := by rintro rfl;exact none ht
    intro h
    have e := congrArg (eval t) h
    rw [errorA,evA _ ht,eval_zero] at e
    exact mul_ne_zero (sub_ne_zero.mpr h1) (nevP _ (notMem_erase t T)) e
  refine ⟨nz,?_,?_⟩
  · rw [errorA]
    apply jetLow _ _ _ no
    intro i hi hil
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have e (t : K) (ht : t ∈ T) : t⁻¹^(j+1)*(t-1) = t⁻¹^j - t⁻¹^(j+1) := by
      have hn : t ≠ 0 := by rintro rfl;exact no ht
      rw [mul_sub,mul_one,pow_succ,mul_assoc,inv_mul_cancel₀ hn,mul_one]
    rw [sum_congr (s₂:=T) (g:=fun t => t⁻¹^j - t⁻¹^(j+1)) rfl e,
      sum_sub_distrib,neg j (by omega),neg (j+1) hil,sub_self]
  · have h (i : ℕ) (hi : i < L) : ∑ t ∈ T, t^i*(t-1) = 0 := by
      simp only [mul_sub,mul_one,←pow_succ,sum_sub_distrib,pos (i+1) hi,pos i hi.le,sub_self]
    have e := jetHigh T _ L h
    rw [←errorA] at e
    have d := degA T (fun t => t^L*(t-1))
    rw [←e,natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow,add_comm] at d
    exact d

end
end SidonJets
end

-- Coset
section
open Polynomial Finset
open scoped Classical
namespace SidonJets
variable {K : Type*} [Field K]
noncomputable section

lemma odeLow (H B : (Polynomial K)) (b m : K) (e : H = (X-1)*derivative B+C b*B)
    (L : ℕ) (dv : X^L ∣ H) :
    let Y := X*H-C m*(X-1)*B
    X^L ∣ (X-1)*derivative Y+(C b-1)*Y := by
  have d : X^L ∣ X*derivative H := by
    obtain ⟨f,hf⟩ := dv
    refine ⟨C (L:K)*f+X*derivative f,?_⟩
    rw [hf,derivative_mul,derivative_X_pow]
    cases L with
    | zero => simp
    | succ i => rw [Nat.succ_sub_one,pow_succ];ring
  have e1 : (X-1)*derivative (X*H-C m*(X-1)*B)+(C b-1)*(X*H-C m*(X-1)*B) =
      (X-1)*(X*derivative H)+((C b-C m)*X+C m-1)*H := by
    simp only [map_sub,derivative_mul,derivative_X,derivative_C,derivative_one]
    linear_combination C m*(X-1)*e
  dsimp only
  rw [e1]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right dv _)

lemma odeHigh (Y : (Polynomial K)) (nz : Y ≠ 0) {b L p : ℕ} [CharP K p]
    (hb : 1 < b) (hp : Y.natDegree+b ≤ p) (hl : Y.natDegree < L)
    (dv : X^L ∣ (X-1)*derivative Y+(C (b:K)-1)*Y) : False := by
  have h := (Polynomial.X_pow_dvd_iff.mp dv) Y.natDegree hl
  have h1 : (X*derivative Y).coeff Y.natDegree = (Y.natDegree:K)*Y.leadingCoeff := by
    rw [←coeff_natDegree]
    generalize Y.natDegree = i
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ];ring
  have e := coeff_eq_zero_of_natDegree_lt (show Y.natDegree < Y.natDegree+1 by omega)
  rw [sub_mul,one_mul,sub_mul,one_mul,coeff_add,coeff_sub,coeff_sub,h1,coeff_C_mul,
    coeff_derivative,e,coeff_natDegree] at h
  have hz : ((Y.natDegree+b-1:ℕ):K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  refine mul_ne_zero hz (leadingCoeff_ne_zero.mpr nz) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ Y.natDegree+b),Nat.cast_add,Nat.cast_one]
  linear_combination h

lemma lowDiv {P B E H : (Polynomial K)} {M L : ℕ} {a : K} (ha : a ≠ 0)
    (factor : P*B=X^M-C a)
    (idn : P*H+E*B=C (M:K)*(X-1)*X^(M-1))
    (hl : L < M) (dv : X^L ∣ E) : X^L ∣ H := by
  have ph : X^L ∣ P*H := by
    rw [eq_sub_of_add_eq idn]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) (dvd_mul_of_dvd_left dv _)
  have d : X^L ∣ C a*H := by
    have e : C a*H = X^M*H-B*(P*H) := by linear_combination H*factor
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ hl.le) _) (dvd_mul_of_dvd_right ph _)
  simpa [←mul_assoc,←map_mul,ha] using dvd_mul_of_dvd_right d (C a⁻¹)

lemma highDeg {P B E Y : (Polynomial K)} {M L : ℕ} {a : K}
    (idn : P*Y= -X*E*B+C (M:K)*C a*(X-1)) (pn : P ≠ 0) (yn : Y ≠ 0)
    (dp : 2 ≤ P.natDegree) (de : E.natDegree + L ≤ P.natDegree-1)
    (sm : B.natDegree < 2*L) : Y.natDegree < L ∧ Y.natDegree ≤ B.natDegree := by
  have h := natDegree_add_le (-X*E*B) (C (M:K)*C a*(X-1))
  rw [←idn,natDegree_mul pn yn] at h
  have mulLe (f g : (Polynomial K)) : (f*g).natDegree ≤ f.natDegree+g.natDegree := natDegree_mul_le
  have dl := mulLe (-X*E) B
  have dl' := mulLe (-X) E
  rw [natDegree_neg,natDegree_X] at dl'
  have dr := mulLe (C (M:K)*C a) (X-1)
  have dr' := mulLe (C (M:K)) (C a)
  rw [natDegree_C,natDegree_C] at dr'
  have dr'' := natDegree_sub_le (X:(Polynomial K)) 1
  rw [natDegree_X,natDegree_one] at dr''
  omega

theorem noCoset {T : Finset K} (no : 0 ∉ T) (none : 1 ∉ T) (nt : 0 < T.card)
    {L M p : ℕ} [CharP K p] (hl : L < M) (lm : M < 4*L) (mp : M < p)
    {a : K} (ha : a ≠ 0) (cs : ∀ t ∈ T, t^M=a)
    (pos : ∀ i, i ≤ L → ∑ t ∈ T, t^i = (T.card:K))
    (neg : ∀ i, i ≤ L → ∑ t ∈ T, t⁻¹^i = (T.card:K)) : False := by
  obtain ⟨nz,dv,de⟩ := errorJets T no none nt L pos neg
  have ge := natDegree_le_of_dvd dv nz
  rw [natDegree_X_pow] at ge
  obtain ⟨B,hb⟩ := divP (T:=T) (q:=X^M-C a) (by
    intro t ht;rw [eval_sub,eval_pow,eval_X,eval_C,cs t ht,sub_self])
  have p0 := nevP _ no
  have b0 : B.eval 0 ≠ 0 := by
    intro z
    have e := congrArg (eval 0) hb
    simp [zero_pow (by omega : M ≠ 0),z,ha] at e
  have bn : B ≠ 0 := fun e => b0 (by rw [e,eval_zero])
  have pn := (monP T).ne_zero
  have dp : (P T).natDegree+B.natDegree=M := by
    rw [←natDegree_mul pn bn,←hb,natDegree_X_pow_sub_C]
  rw [degP] at dp
  let H := (X-1)*derivative B+C (T.card:K)*B
  have idn : P T*H+errorP T*B=C (M:K)*(X-1)*X^(M-1) := by
    have h := congrArg derivative hb
    rw [map_sub,derivative_mul,derivative_X_pow,derivative_C] at h
    unfold H errorP
    linear_combination -(X-1)*h
  let Y := X*H-C (M:K)*(X-1)*B
  have yn : Y ≠ 0 := by
    have cm : (M:K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) mp
    intro e
    have z := congrArg (eval 0) e
    simp [Y,cm,b0] at z
  have iy : P T*Y= -X*errorP T*B+C (M:K)*C a*(X-1) := by
    have m : X*X^(M-1) = (X:(Polynomial K))^M := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤M)]
    unfold Y
    linear_combination X*idn + C (M:K)*(X-1)*hb + C (M:K)*(X-1)*m
  obtain ⟨d1,d2⟩ := highDeg iy pn yn (by rw [degP];omega) (by rw [degP];exact de) (by omega)
  have xd := lowDiv ha hb.symm idn hl dv
  exact odeHigh Y yn (p:=p) (b:=T.card) (by omega) (by omega) d1
    (odeLow H B _ _ rfl L xd)

end
end SidonJets
end

-- Fiber
section
open Polynomial Finset
open scoped Classical
namespace SidonJets
variable {K Ω : Type*} [Field K]

lemma momentFibers (B : Finset Ω) (g : Ω → K) (h : K → K)
    (fib : ∀ t ∈ B.image g, (B.filter (fun z => g z=t)).card=2) :
    ∑ z ∈ B, h (g z) = 2 * ∑ t ∈ B.image g, h t := by
  rw [←sum_fiberwise_of_maps_to (t:=B.image g) (g:=g) (f:=fun z => h (g z)) (fun z hz => mem_image_of_mem _ hz),
      Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr (s₂:=B.filter (fun z => g z=i)) (g:=fun _ => h i) rfl
      (fun z hz => congrArg h (mem_filter.mp hz).2),sum_const,fib i hi]
  simp

lemma twoFibers [Neg Ω] (B : Finset Ω) (z : Ω → K)
    (neg : ∀ i ∈ B, -i ∈ B ∧ z (-i) = -z i ∧ -i ≠ i)
    (inj : Set.InjOn z (B : Set Ω)) :
    ∀ t ∈ B.image (fun i => z i ^ 2), (B.filter (fun i => z i ^ 2=t)).card=2 := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨hn,en,pair⟩ := neg i hi
  have e : B.filter (fun j => z j^2=z i^2) = {-i,i} := by
    ext j
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hj,h⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
      · exact Or.inr (inj hj hi h)
      · exact Or.inl (inj hj hn (h.trans en.symm))
    · rintro (rfl|rfl)
      · exact ⟨hn,by rw [en,neg_sq]⟩
      · exact ⟨hi,rfl⟩
  rw [e,card_pair pair]

lemma pairSums (D : Finset Ω) (z w : Ω → K) (i : ℕ)
    (hz : ∑ u ∈ D, z u ^ i * z u ^ i = 0)
    (hzw : ∑ u ∈ D, z u ^ i * w u ^ i = 0)
    (cs : ∀ u ∈ D, z u ≠ w u → z u * w u = 1) :
    let B := D.filter (fun u => z u ≠ w u)
    ∑ u ∈ B, (z u ^ 2)^i = (B.card:K) := by
  dsimp only
  have e : ∑ u ∈ D, (z u ^ i * z u ^ i - z u ^ i * w u ^ i) = 0 := by
    rw [sum_sub_distrib,hz,hzw,sub_self]
  rw [←sum_filter_add_sum_filter_not D (fun u => z u ≠ w u)] at e
  rw [sum_eq_zero (s:=D.filter (fun u => ¬z u ≠ w u)) (by
    intro u hu;rw [not_not.mp (mem_filter.mp hu).2,sub_self]),add_zero] at e
  rw [sum_sub_distrib] at e
  rw [sum_congr (f:=fun u => z u ^ i * w u ^ i) (s₂:=D.filter (fun u => z u ≠ w u)) (g:=fun _ => (1:K)) rfl
    (fun u hu => by rw [←mul_pow,cs u (mem_filter.mp hu).1 (mem_filter.mp hu).2,one_pow])] at e
  simpa only [sq,mul_pow,sum_const,nsmul_eq_mul,mul_one] using sub_eq_zero.mp e

theorem noPair [Neg Ω] (D : Finset Ω) (z w : Ω → K)
    (neg : ∀ u ∈ D, -u ∈ D ∧ z (-u) = -z u ∧ w (-u) = -w u)
    (inj : ∀ u v, z u=z v → w u=w v → u=v)
    (cs : ∀ u ∈ D, z u ≠ w u → z u * w u = 1)
    {L M p : ℕ} [CharP K p] (two : (2:K) ≠ 0)
    (hl : L < M) (lm : M < 4*L) (mp : M < p)
    {a : K} (ha : a ≠ 0)
    (orbit : ∀ u ∈ D, z u ≠ w u → (z u^2)^M=a)
    (hz : ∀ i ≤ L, ∑ u ∈ D, z u ^ i * z u ^ i = 0)
    (hw : ∀ i ≤ L, ∑ u ∈ D, w u ^ i * w u ^ i = 0)
    (hzw : ∀ i ≤ L, ∑ u ∈ D, z u ^ i * w u ^ i = 0) :
    ∀ u ∈ D, z u = w u := by
  let B := D.filter (fun u => z u ≠ w u)
  let g := fun u => z u ^ 2
  let T := B.image g
  have nz (u : Ω) (hu : u ∈ B) : z u ≠ 0 := by
    have h := cs u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  have wi (u : Ω) (hu : u ∈ B) : (z u)⁻¹ = w u :=
    inv_eq_of_mul_eq_one_right (cs u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
  have injz : Set.InjOn z (B : Set Ω) := by
    intro u hu v hv e
    exact inj _ _ e (by rw [←wi u hu,←wi v hv,e])
  have nb (u : Ω) (hu : u ∈ B) : -u ∈ B ∧ z (-u) = -z u ∧ -u ≠ u := by
    obtain ⟨hn,zn,wn⟩ := neg u (mem_filter.mp hu).1
    refine ⟨mem_filter.mpr ⟨hn,by rw [zn,wn];exact fun e => (mem_filter.mp hu).2 (neg_injective e)⟩,zn,?_⟩
    intro e
    rw [e] at zn
    exact mul_ne_zero two (nz u hu) (by rw [two_mul,←sub_neg_eq_add,←zn,sub_self])
  have sum (f : K → K) : ∑ u ∈ B, f (g u) = 2 * ∑ t ∈ T, f t :=
    momentFibers B g f (twoFibers B z nb injz)
  have sz : (B.card:K) = 2 * (T.card:K) := by simpa using sum (fun _ => 1)
  intro u hu
  by_contra ne
  have mem : u ∈ B := mem_filter.mpr ⟨hu,ne⟩
  have no : (0:K) ∉ T := by
    intro h
    obtain ⟨v,hv,hz⟩ := mem_image.mp h
    exact pow_ne_zero 2 (nz v hv) hz
  have none : (1:K) ∉ T := by
    intro h
    obtain ⟨v,hv,hz⟩ := mem_image.mp h
    have he := cs v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    change z v ^ 2 = 1 at hz
    rw [sq] at hz
    exact (mem_filter.mp hv).2 (mul_left_cancel₀ (nz v hv) (hz.trans he.symm))
  apply noCoset no none (card_pos.mpr ⟨_,mem_image_of_mem g mem⟩) hl lm mp ha
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact orbit v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  · intro i hi
    apply mul_left_cancel₀ two
    rw [←sum (fun t => t^i),←sz]
    exact pairSums D z w i (hz i hi) (hzw i hi) cs
  · intro i hi
    apply mul_left_cancel₀ two
    rw [←sum (fun t => t⁻¹^i),←sz]
    have s := pairSums D w z i (hw i hi) (by simpa only [mul_comm] using hzw i hi)
      (by intro v hv h;rw [mul_comm];exact cs v hv h.symm)
    have eq : D.filter (fun v => w v ≠ z v) = B := by ext v;simp [B,ne_comm]
    dsimp only at s
    rw [eq] at s
    rw [←s]
    apply sum_congr rfl
    intro v hv
    rw [show g v = z v^2 from rfl,←inv_pow,wi v hv]

end SidonJets
end

-- Frob
section
open Polynomial Finset
open scoped Classical
namespace SidonJets
variable {K Ω : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [CharP K p] in
lemma orbitCoset {a : K} (_ha : a ≠ 0)
    (z w : Ω → K) (large : 18 < p)
    (fro : (∀ u, z u ^ p = a * z u) ∨ (∀ u, z u ^ p = a * w u)) :
    ∃ M : ℕ, (p/4+4)/2 < M ∧ M < 4*((p/4+4)/2) ∧ M < p ∧
      ∀ u, z u * w u = 1 → (z u^2)^M=a := by
  obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
  rcases fro with h|h
  · refine ⟨k,by omega,by omega,by omega,?_⟩
    intro u hu
    have nz : z u ≠ 0 := left_ne_zero_of_mul (hu ▸ one_ne_zero)
    apply mul_right_cancel₀ nz
    rw [←pow_mul,←pow_succ,show 2*k+1=p by omega,h]
  · refine ⟨k+1,by omega,by omega,by omega,?_⟩
    intro u hu
    rw [←pow_mul,show 2*(k+1)=p+1 by omega,pow_succ,h,mul_assoc,mul_comm (w u),
      hu,mul_one]

omit [CharP K p] in
lemma frobSign (φ : ZMod p →+* K) (a : K) {c : ZMod p} (e : a^2=φ c) :
    ∃ s : K, s ≠ 0 ∧ a^p=s*a := by
  have q : (a^p)^2=a^2 := by
    rw [←pow_mul,mul_comm,pow_mul,e,←map_pow,ZMod.pow_card]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h|h
  · exact ⟨1,one_ne_zero,by rw [one_mul,h]⟩
  · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [neg_one_mul,h]⟩

lemma frobCross (φ : ZMod p →+* K) (r s : K) {c d : ZMod p}
    (nr : r ≠ 0) (er : r^2=φ c) (es : s^2=φ d) (large : 18 < p) :
    ∃ (a : K) (M : ℕ), a ≠ 0 ∧ (p/4+4)/2 < M ∧ M < 4*((p/4+4)/2) ∧ M < p ∧
      ∀ u : ZMod p × ZMod p,
        (r*φ u.2+s*φ u.1)*(r*φ u.2-s*φ u.1)=1 → ((r*φ u.2+s*φ u.1)^2)^M=a := by
  obtain ⟨a,ha,fa⟩ := frobSign φ r er
  have h : (s^p)^2=(a*s)^2 := by
    have hr : (r^p)^2=r^2 := by
      rw [←pow_mul,mul_comm,pow_mul,er,←map_pow,ZMod.pow_card]
    rw [fa,mul_pow] at hr
    have aa : a^2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 nr) (by rw [one_mul,hr])
    rw [←pow_mul,mul_comm,pow_mul,es,←map_pow,ZMod.pow_card,mul_pow,aa,one_mul,es]
  refine ⟨a,?_⟩
  have q := orbitCoset ha (fun u : ZMod p × ZMod p => r*φ u.2+s*φ u.1)
      (fun u => r*φ u.2-s*φ u.1) large (by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
        · left;intro u;rw [add_pow_char,mul_pow,mul_pow,fa,h,←map_pow,←map_pow,
            ZMod.pow_card,ZMod.pow_card];ring
        · right;intro u;rw [add_pow_char,mul_pow,mul_pow,fa,h,←map_pow,←map_pow,
            ZMod.pow_card,ZMod.pow_card];ring)
  obtain ⟨m,hm⟩ := q
  exact ⟨m,ha,hm⟩

end SidonJets
end

-- Conic
section
open Polynomial Finset SidonJets SidonPencil
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E]

lemma extensionMom (D : Finset (GroupPoints p)) (φ : (ZMod p) →+* E) (a b c d : E) (k : ℕ)
    (lo : ∀ i j, i+j ≤ k → raw D i j = 0) :
    ∀ i j, i+j ≤ k →
      ∑ z ∈ D, (a*φ z.2+b*φ z.1)^i*(c*φ z.2+d*φ z.1)^j = 0 := by
  let x : ↥D → E := fun z => φ z.val.1
  let y : ↥D → E := fun z => φ z.val.2
  have van (i j : ℕ) (h : i+j ≤ k) : ∑ z, x z^i*y z^j = 0 := by
    change ∑ z ∈ D.attach, φ z.val.1^i*φ z.val.2^j=0
    rw [Finset.sum_attach D (fun z => φ z.1^i*φ z.2^j)]
    simpa only [raw,map_sum,map_mul,map_pow,map_zero] using congrArg φ (lo i j h)
  have comb (r s : E) : (fun z : ↥D => r*φ z.val.2 + s*φ z.val.1) ∈ space x y 1 := by
    change r • y + s • x ∈ space x y 1
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (by simpa using ySpace (oneSpace x y 0))
    · exact Submodule.smul_mem _ _ (by simpa using xSpace (oneSpace x y 0))
  intro i j h
  rw [←Finset.sum_attach]
  have aux {f : ↥D → E} (hf : f ∈ space x y 1) (n : ℕ) : f^n ∈ space x y n := by
    induction n with
    | zero => rw [pow_zero];exact oneSpace x y 0
    | succ n ih => rw [pow_succ];exact prodSpace ih hf
  exact sum_zeros x y k van _ h _ (prodSpace (aux (comb a b) i) (aux (comb c d) j))

omit hp in
lemma charTwo [CharP E p] (large : 18 < p) : (2:E) ≠ 0 := by
  have h : ((2:ℕ):E) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff E p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simpa using h

lemma coneLineAux [CharP E p] [IsAlgClosed E]
    (φ : (ZMod p) →+* E) (D : Finset (GroupPoints p)) (large : 18 < p)
    (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D) {c d : (ZMod p)} (hc : c ≠ 0) (hd : d ≠ 0)
    (cs : ∀ z ∈ D, z.1 ≠ 0 → c*z.2^2-d*z.1^2=1) :
    ∀ z ∈ D, z.1 = 0 := by
  obtain ⟨r,er⟩ := IsAlgClosed.exists_pow_nat_eq (φ c) zero_lt_two
  obtain ⟨s,es⟩ := IsAlgClosed.exists_pow_nat_eq (φ d) zero_lt_two
  have nr : r ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at er
    exact hc (φ.injective (by rw [map_zero,er]))
  have ns : s ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at es
    exact hd (φ.injective (by rw [map_zero,es]))
  let z : (GroupPoints p) → E := fun u => r*φ u.2+s*φ u.1
  let w : (GroupPoints p) → E := fun u => r*φ u.2-s*φ u.1
  have two : (2:E) ≠ 0 := charTwo (p:=p) large
  have inj (u v : (GroupPoints p)) (e1 : z u=z v) (e2 : w u=w v) : u=v := by
    dsimp only [z,w] at e1 e2
    ext
    · apply φ.injective
      apply mul_left_cancel₀ (mul_ne_zero two ns)
      linear_combination e1 - e2
    · apply φ.injective
      apply mul_left_cancel₀ (mul_ne_zero two nr)
      linear_combination e1 + e2
  have cut (u : (GroupPoints p)) (hu : u ∈ D) (ne : z u ≠ w u) : z u*w u=1 := by
    have nx : u.1 ≠ 0 := by intro h;apply ne;simp [z,w,h]
    have he := congrArg φ (cs u hu nx)
    simp only [map_sub,map_mul,map_pow,map_one] at he
    rw [←er,←es] at he
    unfold z w
    linear_combination he
  obtain ⟨a,m,ha,hl,lm,mp,orb⟩ := frobCross φ r s nr er es large
  have all := noPair D z w (fun u hu => ⟨neg u hu,by simp [z,add_comm],by simp [w];ring⟩)
    inj cut two hl lm mp ha (fun u hu ne => orb u (cut u hu ne))
    (fun i hi => extensionMom D φ r s r s _ lo i i (by omega))
    (fun i hi => by simpa [w,sub_eq_add_neg] using extensionMom D φ r (-s) r (-s) _ lo i i (by omega))
    (fun i hi => by simpa [w,z,sub_eq_add_neg] using extensionMom D φ r s r (-s) _ lo i i (by omega))
  intro u hu
  have e := all u hu
  unfold z w at e
  apply φ.injective
  rw [map_zero]
  apply mul_left_cancel₀ (mul_ne_zero two ns)
  linear_combination e

theorem coneLine (D : Finset (GroupPoints p)) (large : 18 < p)
    (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D) {c d : (ZMod p)} (hc : c ≠ 0) (hd : d ≠ 0)
    (cs : ∀ z ∈ D, z.1 ≠ 0 → c*z.2^2-d*z.1^2=1) :
    ∀ z ∈ D, z.1 = 0 :=
  coneLineAux (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) D large lo neg hc hd cs

end OMA.S_arxiv_2107_05744
end

-- Multiplicity
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma multExpansion (P : (Polynomial (ZMod p))) (h : P ≠ 0) :
    ∃ (n : ℕ) (A B : (Polynomial (ZMod p))), n ≤ P.natDegree ∧ P=(X-1)^n*A ∧ A.eval 1 ≠ 0 ∧
      (X-1)*derivative P=(X-1)^n*B ∧ B.eval 1=n*A.eval 1 := by
  obtain ⟨A,eq,nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 1
  have na : A.eval 1 ≠ 0 := fun e => nd (dvd_iff_isRoot.mpr e)
  let n := P.rootMultiplicity 1
  have en : n ≤ P.natDegree := by
    have d := natDegree_le_of_dvd (show (X-C (1:(ZMod p)))^n ∣ P from ⟨A,eq⟩) h
    rw [natDegree_pow,natDegree_X_sub_C,mul_one] at d
    exact d
  rw [map_one] at eq
  refine ⟨n,A,C (n:(ZMod p))*A+(X-1)*derivative A,en,eq,na,?_,by simp⟩
  change P=(X-1)^n*A at eq
  rw [eq,derivative_mul,derivative_pow,map_sub,derivative_X,derivative_one]
  cases n with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ];ring

lemma logOrder (P Q : (Polynomial (ZMod p))) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : 3*(X^2-1)*(derivative P*Q-P*derivative Q)=2*X*P*Q) :
    ∃ i j : ℕ, i ≤ P.natDegree ∧ j ≤ Q.natDegree ∧
      (2:(ZMod p))*(3*(i:(ZMod p))-(3*(j:(ZMod p))+1))=0 := by
  obtain ⟨i,A,B,di,ep,na,db,eb⟩ := multExpansion P hp
  obtain ⟨j,C',D,dj,eq,nc,dd,ed⟩ := multExpansion Q hq
  refine ⟨i,j,di,dj,?_⟩
  have e : 3*(X+1)*(B*C'-A*D)=2*X*A*C' := by
    have nx : (X:(Polynomial (ZMod p)))-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1:(ZMod p))
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i nx) (pow_ne_zero j nx))
    rw [ep,eq] at h
    rw [ep] at db
    rw [eq] at dd
    linear_combination h - 3*(X+1)*(X-1)^j*C'*db + 3*(X+1)*(X-1)^i*A*dd
  have ev := congrArg (eval 1) e
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_ofNat,eval_sub,eb,ed] at ev
  apply mul_right_cancel₀ (mul_ne_zero na nc)
  linear_combination ev

lemma logImpossible (large : 18 < p) (res : p%3=1) (P Q : (Polynomial (ZMod p))) (np : P ≠ 0) (nq : Q ≠ 0)
    (dp : 3*P.natDegree < 2*p) (dq : 3*Q.natDegree+1 < p)
    (h : 3*(X^2-1)*(derivative P*Q-P*derivative Q)=2*X*P*Q) :
    False := by
  obtain ⟨i,j,di,dj,e⟩ := logOrder P Q np nq h
  have nz : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  have v := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)
  have vv : ((3*i:ℕ):(ZMod p))=((3*j+1:ℕ):(ZMod p)) := by push_cast;exact v
  rw [ZMod.natCast_eq_natCast_iff] at vv
  change 3*i%p=(3*j+1)%p at vv
  rw [Nat.mod_eq_of_lt (by omega : 3*j+1<p)] at vv
  by_cases lo : 3*i<p
  · rw [Nat.mod_eq_of_lt lo] at vv;omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : 3*i-p<p)] at vv
    omega

end OMA.S_arxiv_2107_05744
end

-- ParallelAlg
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma splitRelations (P Q E : (Polynomial (ZMod p))) (n : (ZMod p))
    (factor : P*Q=X^p-X) (e : E=(((X:(Polynomial (ZMod p)))^2-1))*derivative P-C n*X*P) :
    ∃ T : (Polynomial (ZMod p)), E*(P^2-(((X:(Polynomial (ZMod p)))^2-1))*Q)-(((X:(Polynomial (ZMod p)))^2-1))^2=P*T := by
  have h := congrArg derivative factor
  rw [map_sub,derivative_X_pow,derivative_X,derivative_mul,CharP.cast_eq_zero (ZMod p) p,
    map_zero,zero_mul] at h
  refine ⟨E*P+(((X:(Polynomial (ZMod p)))^2-1))*((((X:(Polynomial (ZMod p)))^2-1))*derivative Q+C n*X*Q),?_⟩
  linear_combination -(((X:(Polynomial (ZMod p)))^2-1))*Q*e - (((X:(Polynomial (ZMod p)))^2-1))^2*h

lemma firstDiff (P E F Z T : (Polynomial (ZMod p))) (nz : P ≠ 0) (id1 : P*F=P^3-(((X:(Polynomial (ZMod p)))^2-1))*Z)
    (id2 : E*F-(((X:(Polynomial (ZMod p)))^2-1))^2=P*T) (zp : derivative Z = -1)
    (ep : 3*(((X:(Polynomial (ZMod p)))^2-1))*derivative P=2*X*P+3*E) :
    3*(((X:(Polynomial (ZMod p)))^2-1))*derivative F=4*X*F+9*P*E-3*T := by
  have h := congrArg derivative id1
  rw [derivative_mul,map_sub,derivative_pow,derivative_mul,map_sub,
    derivative_pow,derivative_X,derivative_one,zp] at h
  simp only [Nat.cast_ofNat,map_ofNat] at h
  apply mul_left_cancel₀ nz
  linear_combination 3*(((X:(Polynomial (ZMod p)))^2-1))*h - (F-3*P^2)*ep - 6*X*id1 - 3*id2

lemma secondDiff (P E F T : (Polynomial (ZMod p))) (id2 : E*F-(((X:(Polynomial (ZMod p)))^2-1))^2=P*T)
    (ep : 3*(((X:(Polynomial (ZMod p)))^2-1))*derivative P=2*X*P+3*E)
    (fp : 3*(((X:(Polynomial (ZMod p)))^2-1))*derivative F=4*X*F+9*P*E-3*T) :
    P*(3*(((X:(Polynomial (ZMod p)))^2-1))*(derivative (3*P*E-T)*E-(3*P*E-T)*derivative E)-2*X*(3*P*E-T)*E) =
      6*T*E^2 - (3*(((X:(Polynomial (ZMod p)))^2-1))*derivative E-8*X*E)*(((X:(Polynomial (ZMod p)))^2-1))^2 := by
  have h := congrArg derivative id2
  rw [map_sub,derivative_mul,derivative_pow,map_sub,derivative_pow,
    derivative_X,derivative_one,derivative_mul] at h
  simp only [Nat.cast_ofNat,map_ofNat] at h
  rw [map_sub,derivative_mul,derivative_mul,derivative_ofNat]
  linear_combination 3*(((X:(Polynomial (ZMod p)))^2-1))*E*h + (3*P*E^2+E*T)*ep - E^2*fp -
    (3*(((X:(Polynomial (ZMod p)))^2-1))*derivative E+4*X*E)*id2

lemma mulDeg (F G : (Polynomial (ZMod p))) : (F*G).natDegree ≤ F.natDegree+G.natDegree :=
  natDegree_mul_le

lemma constDeg (b : ℕ) : (b:(Polynomial (ZMod p))).natDegree = 0 := by
  rw [←map_natCast (C : (ZMod p) →+* (Polynomial (ZMod p))),natDegree_C]

lemma rhsDeg (E T : (Polynomial (ZMod p))) (a : ℕ) (ha : 1 ≤ a)
    (de : E.natDegree ≤ a) (dt : T.natDegree ≤ 2*a-1) :
    (6*T*E^2 - (3*(((X:(Polynomial (ZMod p)))^2-1))*derivative E-8*X*E)*(((X:(Polynomial (ZMod p)))^2-1))^2).natDegree ≤ max (4*a-1) (a+5) := by
  have du : ((((X:(Polynomial (ZMod p)))^2-1))).natDegree ≤ 2 := by
    apply (natDegree_sub_le ..).trans
    simp
  have d (k : ℕ) (f : (Polynomial (ZMod p))) : ((k:(Polynomial (ZMod p)))*f).natDegree ≤ f.natDegree := by
    apply (mulDeg _ _).trans
    rw [constDeg,zero_add]
  have d1 := mulDeg (6*T) (E^2)
  rw [natDegree_pow] at d1
  have d6 : (6*T).natDegree ≤ T.natDegree := d 6 T
  have d3 : (3*(((X:(Polynomial (ZMod p)))^2-1))).natDegree ≤ ((((X:(Polynomial (ZMod p)))^2-1))).natDegree := d 3 (((X:(Polynomial (ZMod p)))^2-1))
  have d8 : (8*X:(Polynomial (ZMod p))).natDegree ≤ 1 := (d 8 X).trans (by simp)
  have d2 := mulDeg (3*(((X:(Polynomial (ZMod p)))^2-1))) (derivative E)
  have d4 := mulDeg (8*X) E
  have d5 := natDegree_derivative_le E
  have d7 := natDegree_sub_le (3*(((X:(Polynomial (ZMod p)))^2-1))*derivative E) (8*X*E)
  have d9 := mulDeg (3*(((X:(Polynomial (ZMod p)))^2-1))*derivative E-8*X*E) ((((X:(Polynomial (ZMod p)))^2-1))^2)
  rw [natDegree_pow] at d9
  apply (natDegree_sub_le ..).trans
  omega

end OMA.S_arxiv_2107_05744
end

-- ParallelDeg
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma degBoundODE (W : (Polynomial (ZMod p))) (dk : W.natDegree < p+2) (n : ℕ) (hn : 2 ≤ n)
    (d : ((((X:(Polynomial (ZMod p)))^2-1))*derivative W-2*X*W).natDegree ≤ n+1) :
    W.natDegree ≤ n := by
  by_contra! h
  have nw : W ≠ 0 := by rintro rfl;rw [natDegree_zero] at h;omega
  have e := coeff_eq_zero_of_natDegree_lt (show ((((X:(Polynomial (ZMod p)))^2-1))*derivative W-2*X*W).natDegree <
    W.natDegree+1 by omega)
  have k := natDegree_derivative_le W
  have v : (X*derivative W).coeff W.natDegree = (W.natDegree:(ZMod p))*W.leadingCoeff := by
    rw [←coeff_natDegree]
    generalize W.natDegree = i
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ];ring
  rw [sub_mul,one_mul,sq,mul_assoc,mul_assoc,show (2:(Polynomial (ZMod p)))=C (2:(ZMod p)) by rw [map_ofNat],
      coeff_sub,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul,v,coeff_natDegree,
      coeff_eq_zero_of_natDegree_lt (show (derivative W).natDegree < W.natDegree+1 by omega)] at e
  have nz : ((W.natDegree-2:ℕ):(ZMod p)) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply mul_ne_zero nz (leadingCoeff_ne_zero.mpr nw)
  rw [Nat.cast_sub (by omega : 2 ≤ W.natDegree),Nat.cast_ofNat]
  linear_combination e

lemma cubicBound (P E : (Polynomial (ZMod p))) (large : 18 < p) (m : P.Monic)
    (deg : 3*P.natDegree=p+2) {a : ℕ} (ha : 1 ≤ a) (de : E.natDegree ≤ a)
    (ep : 3*(((X:(Polynomial (ZMod p)))^2-1))*derivative P=2*X*P+3*E) :
    (P^3-(((X:(Polynomial (ZMod p)))^2-1))*(X^p-X)).natDegree ≤ 2*P.natDegree+a-1 := by
  let W := P^3-(((X:(Polynomial (ZMod p)))^2-1))*(X^p-X)
  have du : ((((X:(Polynomial (ZMod p)))^2-1))).IsMonicOfDegree 2 :=
    (isMonicOfDegree_X_pow (ZMod p) 2).sub (by simp)
  have dz : ((X:(Polynomial (ZMod p)))^p-X).IsMonicOfDegree p :=
    (isMonicOfDegree_X_pow (ZMod p) p).sub (by rw [natDegree_X];omega)
  have dm : P.IsMonicOfDegree P.natDegree := ⟨rfl,m⟩
  have dw : W.natDegree < p+2 := by
    apply IsMonicOfDegree.natDegree_sub_lt (by omega)
    · exact ⟨by rw [natDegree_pow];omega,m.pow _⟩
    · rw [add_comm];exact du.mul dz
  have e : (((X:(Polynomial (ZMod p)))^2-1))*derivative W-2*X*W = 3*P^2*E+(((X:(Polynomial (ZMod p)))^2-1))^2 := by
    unfold W
    rw [map_sub,derivative_pow,derivative_mul,map_sub,derivative_pow,
      derivative_one,map_sub,derivative_X_pow,derivative_X,CharP.cast_eq_zero (ZMod p) p]
    simp only [Nat.cast_ofNat,map_ofNat,map_zero]
    linear_combination P^2*ep
  apply degBoundODE _ dw _ (by omega)
  rw [e]
  have h := mulDeg (3*P^2) E
  have h' := mulDeg (3:(Polynomial (ZMod p))) (P^2)
  have d3 : (3:(Polynomial (ZMod p))).natDegree=0 := constDeg 3
  rw [d3,natDegree_pow] at h'
  have u : ((((X:(Polynomial (ZMod p)))^2-1))^2).natDegree = 4 := by rw [natDegree_pow,du.natDegree_eq]
  apply (natDegree_add_le ..).trans
  omega

end OMA.S_arxiv_2107_05744
end

-- ParallelEnd
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma cancelSmall {P F : (Polynomial (ZMod p))} (np : P ≠ 0)
    (h : (P*F).natDegree < P.natDegree) : F = 0 := by
  by_contra nf
  rw [natDegree_mul np nf] at h
  omega

lemma transBound {P T E F : (Polynomial (ZMod p))} {a : ℕ}
    (ha : 1 ≤ a) (big : 4 < P.natDegree)
    (np : P ≠ 0) (e : E*F-(((X:(Polynomial (ZMod p)))^2-1))^2=P*T)
    (de : E.natDegree ≤ a) (df : F.natDegree ≤ P.natDegree+a-1) :
    T.natDegree ≤ 2*a-1 := by
  by_cases ht : T=0
  · rw [ht,natDegree_zero];omega
  have d := natDegree_sub_le (E*F) ((((X:(Polynomial (ZMod p)))^2-1))^2)
  rw [e,natDegree_mul np ht,natDegree_pow] at d
  have h := mulDeg E F
  have u : ((((X:(Polynomial (ZMod p)))^2-1))).natDegree ≤ 2 := (natDegree_sub_le ..).trans (by simp)
  omega

lemma parallelAlg (large : 18 < p) (P Q E : (Polynomial (ZMod p)))
    (m : P.Monic) (factor : P*Q=X^p-X)
    (deg : 3*P.natDegree=p+2)
    (e : E=(((X:(Polynomial (ZMod p)))^2-1))*derivative P-C (P.natDegree:(ZMod p))*X*P)
    (ne : E ≠ 0) {a : ℕ} (ha : 1 ≤ a) (de : E.natDegree ≤ a)
    (small : 4*a < P.natDegree) : False := by
  have np := m.ne_zero
  have ep : 3*(((X:(Polynomial (ZMod p)))^2-1))*derivative P=2*X*P+3*E := by
    have h : 3*C (P.natDegree:(ZMod p)) = (2:(Polynomial (ZMod p))) := by
      have hn := congrArg (Nat.cast : ℕ → (ZMod p)) deg
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,CharP.cast_eq_zero (ZMod p) p,zero_add] at hn
      simpa only [map_mul,map_ofNat] using congrArg C hn
    linear_combination -3*e + X*P*h
  let F := P^2-(((X:(Polynomial (ZMod p)))^2-1))*Q
  have id1 : P*F=P^3-(((X:(Polynomial (ZMod p)))^2-1))*(X^p-X) := by unfold F;rw [←factor];ring
  have df : F.natDegree ≤ P.natDegree+a-1 := by
    by_cases nf : F=0
    · rw [nf,natDegree_zero];omega
    have h := cubicBound P E large m deg ha de ep
    rw [←id1,natDegree_mul np nf] at h
    omega
  obtain ⟨T,id2⟩ := splitRelations P Q E _ factor e
  change E*F-(((X:(Polynomial (ZMod p)))^2-1))^2=P*T at id2
  have dt := transBound ha (by omega) np id2 de df
  have zp : derivative ((X:(Polynomial (ZMod p)))^p-X) = -1 := by
    rw [map_sub,derivative_X_pow,derivative_X,CharP.cast_eq_zero (ZMod p) p,map_zero,zero_mul,zero_sub]
  have fp := firstDiff P E F _ T np id1 id2 zp ep
  have eq := secondDiff P E F T id2 ep fp
  let Y := 3*P*E-T
  have d3 : (3:(Polynomial (ZMod p))).natDegree = 0 := constDeg 3
  have n3 : (3:(Polynomial (ZMod p))) ≠ 0 := by
    have h : ((3:ℕ):(ZMod p)) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hn := C_ne_zero.mpr h
    push_cast at hn
    simpa only [map_ofNat] using hn
  have dh : (3*P*E).natDegree=P.natDegree+E.natDegree := by
    rw [natDegree_mul (mul_ne_zero n3 np) ne,natDegree_mul n3 np,d3,zero_add]
  have ny : Y ≠ 0 := by
    intro g
    rw [sub_eq_zero.mp g] at dh
    omega
  have dy : Y.natDegree ≤ P.natDegree+a := by
    exact (natDegree_sub_le ..).trans (by omega)
  apply logImpossible large (by omega) Y E ny ne (by omega) (by omega)
  apply sub_eq_zero.mp
  apply cancelSmall np
  rw [eq]
  apply (rhsDeg E T a ha de dt).trans_lt
  omega

end OMA.S_arxiv_2107_05744
end

-- Transverse
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

open scoped Classical in
lemma axisError {F : Type*} [Field F] (T : Finset F) (sum : ∑ t ∈ T, t = 0) :
    A T (fun t => t^2-1) = (X^2-1)*derivative (P T)-C ((P T).natDegree:F)*X*P T := by
  have e : derivative (P T) = A T (fun _ => 1) := by
    simp [P,A,derivative_prod_finset]
  rw [e,sub_mul,one_mul,sq,mul_assoc,iterA,mul_add]
  simp only [sum_const,nsmul_eq_mul,mul_one,degP]
  rw [iterA,sum,map_zero,zero_mul,zero_add]
  simp only [A,sq,map_sub,map_one,sub_mul,one_mul,sum_sub_distrib]
  ring

open scoped Classical in
lemma nonzeroA {F : Type*} [Field F] {T : Finset F} (zero : 0 ∈ T) :
    A T (fun t => t^2-1) ≠ 0 := by
  intro h
  have he := congrArg (eval 0) h
  rw [evA _ zero,eval_zero] at he
  have ne := nevP (T.erase 0) (notMem_erase 0 T)
  simp [ne] at he

theorem noAxis (large : 18 < p) (T : Finset (ZMod p))
    (zero : 0 ∈ T) (sum : ∑ t ∈ T, t=0)
    (size : 3*T.card=p+2)
    (van : ∀ i < p/4+3, ∑ t ∈ T, t^i*(t^2-1)=0) : False := by
  obtain ⟨Q,hq⟩ := divP (T:=T) (q:=X^p-X)
    (by intro t ht;rw [eval_sub,eval_pow,eval_X,ZMod.pow_card,sub_self])
  let E := A T (fun t => t^2-1)
  have nz : E ≠ 0 := nonzeroA zero
  have h := jetHigh _ _ _ van
  have hd := degA T (fun t => t^(p/4+3)*(t^2-1))
  rw [←h,natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow] at hd
  change p/4+3 + E.natDegree ≤ T.card-1 at hd
  exact parallelAlg large (P T) Q E (monP _) hq.symm (by rw [degP];omega)
    (axisError T sum) nz (a:=T.card-(p/4+3)) (by omega) (by omega) (by rw [degP];omega)

def axisT (D : Finset (GroupPoints p)) := univ.filter (fun t => (0,t) ∈ D)
def railT (D : Finset (GroupPoints p)) := univ.filter (fun t => t ≠ 0 ∧ (t,1) ∈ D)

lemma railSum {D : Finset (GroupPoints p)} (neg : ∀ z ∈ D, -z ∈ D)
    (two : (2:(ZMod p)) ≠ 0)
    (cs : ∀ z ∈ D, z.1 ≠ 0 → z.2^2=1)
    {M : Type*} [AddCommMonoid M] (g : (GroupPoints p) → M) :
    ∑ z ∈ D, g z = (∑ t ∈ axisT D, g (0,t)) + (∑ t ∈ railT D, g (t,1)) +
       ∑ t ∈ railT D, g (-t,-1) := by
  let A : Finset (GroupPoints p) := (axisT D).image (fun t => (0,t))
  let B : Finset (GroupPoints p) := (railT D).image (fun t => (t,1))
  let C : Finset (GroupPoints p) := (railT D).image (fun t => (-t,-1))
  have a (z : (GroupPoints p)) : z ∈ A ↔ z.1 = 0 ∧ z ∈ D := by
    obtain ⟨x,y⟩ := z
    simp only [A,axisT,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    grind
  have b (z : (GroupPoints p)) : z ∈ B ↔ z.1 ≠ 0 ∧ z.2 = 1 ∧ z ∈ D := by
    obtain ⟨x,y⟩ := z
    simp only [B,railT,mem_image,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    grind
  have c (z : (GroupPoints p)) : z ∈ C ↔ z.1 ≠ 0 ∧ z.2 = -1 ∧ z ∈ D := by
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have e := (mem_filter.mp ht).2
      exact ⟨neg_ne_zero.mpr e.1,rfl,neg _ e.2⟩
    · obtain ⟨x,y⟩ := z
      rintro ⟨nx,rfl,h⟩
      refine mem_image.mpr ⟨-x,mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr nx,?_⟩,?_⟩
      · simpa using neg _ h
      · simp
  have e : D=A∪B∪C := by
    ext z
    rw [mem_union,mem_union,a,b,c]
    have h (hz : z ∈ D) (nx : z.1 ≠ 0) : z.2=1 ∨ z.2= -1 :=
      sq_eq_one_iff.mp (cs z hz nx)
    grind
  have ab : Disjoint A B := disjoint_left.mpr (fun z ha hb =>
    ((b z).mp hb).1 (((a z).mp ha).1))
  have ac : Disjoint (A∪B) C := by
    apply disjoint_left.mpr
    intro z h hc
    obtain ⟨hx,hy,_⟩ := (c z).mp hc
    rcases mem_union.mp h with ha|hb
    · exact hx (((a z).mp ha).1)
    · have q := (((b z).mp hb).2.1).symm.trans hy
      exact two (by linear_combination q)
  have ia : Function.Injective (fun t : (ZMod p) => ((0,t):(GroupPoints p))) := fun _ _ h => congrArg Prod.snd h
  have ib : Function.Injective (fun t : (ZMod p) => ((t,1):(GroupPoints p))) := fun _ _ h => congrArg Prod.fst h
  have ic : Function.Injective (fun t : (ZMod p) => ((-t,-1):(GroupPoints p))) :=
    fun _ _ h => neg_injective (congrArg Prod.fst h)
  conv_lhs => rw [e,sum_union ac,sum_union ab]
  unfold A B C
  rw [sum_image ia.injOn,sum_image ib.injOn,sum_image ic.injOn]

theorem parallelLine (D : Finset (GroupPoints p)) (large : 18 < p) (size : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D) (cs : ∀ z ∈ D, z.1 ≠ 0 → z.2^2=1) :
    ∀ z ∈ D, z.1 = 0 := by
  have two : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  have size' := railSum neg two cs (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,size] at size'
  have z0 : 0 ∈ axisT D := mem_filter.mpr ⟨mem_univ _,zero⟩
  have na := card_pos.mpr (show (axisT D).Nonempty from ⟨_,z0⟩)
  have van (i : ℕ) (hi : i < p/4+3) : ∑ t ∈ axisT D, t^i*(t^2-1)=0 := by
    have v : ∑ z ∈ D, z.2^i*(z.2^2-1)=0 := by
      simp only [mul_sub,mul_one,←pow_add,sum_sub_distrib]
      have s := lo 0 (i+2) (by omega)
      have q := lo 0 i (by omega)
      simp only [raw,pow_zero,one_mul] at s q
      rw [s,q,sub_self]
    rw [railSum neg two cs] at v
    simpa using v
  have sum : ∑ t ∈ axisT D, t=0 := by
    have s := lo 0 1 (by omega)
    rw [raw,railSum neg two cs] at s
    simpa [add_assoc] using s
  have tv (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ p/4+3) : ∑ t ∈ railT D, t^i = 0 := by
    have s := lo i 1 (by omega)
    have q := lo i 0 (by omega)
    have e : ∑ z ∈ D, z.1^i*(z.2+1) = 0 := by
      rw [←show raw D i 1 + raw D i 0 = ∑ z ∈ D, z.1^i*(z.2+1) by
        simp only [raw,pow_one,pow_zero,←sum_add_distrib,mul_add],s,q,zero_add]
    rw [railSum neg two cs] at e
    apply mul_right_cancel₀ two
    simpa [zero_pow (by omega : i ≠ 0),←sum_mul,one_add_one_eq_two] using e
  intro z hz
  by_contra nx
  have nt : 0 < (railT D).card := by
    apply card_pos.mpr
    rcases sq_eq_one_iff.mp (cs z hz nx) with h|h
    · exact ⟨z.1,mem_filter.mpr ⟨mem_univ _,nx,by rw [←h];exact hz⟩⟩
    · refine ⟨-z.1,mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr nx,?_⟩⟩
      have hn := neg z hz
      change (-z.1,-z.2) ∈ D at hn
      simpa [h] using hn
  have n0 : 0 ∉ railT D := by simp [railT]
  have e := (lacSubset n0 nt (by omega) (k:=p/4+3) (by omega) tv).1
  rcases e with h|h
  · have single : axisT D = {0} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr z0) (by rw [card_singleton];omega) |>.symm
    have v := van 0 (by omega)
    simp [single] at v
  · exact noAxis large _ z0 sum (by omega) van

end OMA.S_arxiv_2107_05744
end

-- Quadratic
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma noQuadratic (D : Finset (GroupPoints p)) (large : 18 < p) (size : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (a b : (ZMod p)) (cs : ∀ z ∈ D, z.1 ≠ 0 → a*z.1^2+b*z.1*z.2=1) :
    ∀ z ∈ D, z.1 = 0 := by
  let q : (GroupPoints p) → (ZMod p) := fun z => a*z.1^2+b*z.1*z.2
  have h : ∑ z ∈ D, q z = 0 := by
    have e := lo 2 0 (by omega)
    have f := lo 1 1 (by omega)
    simp only [raw,pow_one,pow_zero,mul_one] at e f
    simp only [q,mul_assoc,sum_add_distrib,←Finset.mul_sum,e,f,mul_zero,add_zero]
  let B := D.filter (fun z => z.1 ≠ 0)
  have ss : B ⊂ D := by
    refine ⟨filter_subset _ _,fun hd => ?_⟩
    exact (mem_filter.mp (hd zero)).2 rfl
  have hd := card_lt_card ss
  have hz : ∑ z ∈ B, (1:(ZMod p)) = 0 := by
    have he : ∑ z ∈ B, (1:(ZMod p)) = ∑ z ∈ B, q z := by
      exact sum_congr rfl (fun z hz => (cs z (mem_filter.mp hz).1 (mem_filter.mp hz).2).symm)
    rw [he,←h]
    exact sum_subset ss.1 (fun z hz hn => by
      have x : z.1 = 0 := by by_contra hx; exact hn (mem_filter.mpr ⟨hz,hx⟩)
      simp [q,x])
  rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hz
  intro z h
  by_contra ne
  have hb : z ∈ B := mem_filter.mpr ⟨h,ne⟩
  exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨_,hb⟩) (hd.trans_eq size) hz

theorem quadraticLine (D : Finset (GroupPoints p)) (large : 18 < p) (size : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D) (a b c : (ZMod p))
    (cs : ∀ z ∈ D, z.1 ≠ 0 → a*z.1^2+b*z.1*z.2+c*z.2^2=1) :
    ∀ z ∈ D, z.1 = 0 := by
  by_cases hc : c=0
  · subst c
    exact noQuadratic D large size zero lo a b (by simpa using cs)
  let t := b/(2*c)
  let d := c*t^2-a
  have two : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  have bt : b=2*c*t := (mul_div_cancel₀ _ (mul_ne_zero two hc)).symm
  have eq (z : (GroupPoints p)) (hz : z ∈ D) (ne : z.1 ≠ 0) :
      c*(z.2-(-t)*z.1)^2-d*z.1^2=1 := by
    unfold d
    linear_combination cs z hz ne - z.1*z.2*bt
  intro z hz
  by_contra ne
  by_cases hd : d=0
  · let s := z.2-(-t)*z.1
    have es : c*s^2=1 := by simpa only [hd,zero_mul,sub_zero] using eq z hz ne
    have ns : s ≠ 0 := by intro h;rw [h] at es;simp at es
    let f := straighten s (-t) ns
    have e := parallelLine (D.image f) large
      (by rw [card_image_of_injective D f.injective,size])
      (mem_image.mpr ⟨0,zero,map_zero f⟩) (rawMap D f _ lo) (negMap D f neg) (by
        intro u hu h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        change ((v.2-(-t)*v.1)/s)^2=1
        rw [div_pow,div_eq_one_iff_eq (pow_ne_zero 2 ns)]
        apply mul_left_cancel₀ hc
        rw [es]
        simpa only [hd,zero_mul,sub_zero] using eq v hv h)
    exact ne (e (f z) (mem_image_of_mem f hz))
  · let f := straighten 1 (-t) one_ne_zero
    have e := coneLine (D.image f) large (rawMap D f _ lo) (negMap D f neg) hc hd (by
      intro u hu h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      change c*((v.2-(-t)*v.1)/1)^2-d*v.1^2=1
      rw [div_one]
      exact eq _ hv h)
    exact ne (e (f z) (mem_image_of_mem f hz))

end OMA.S_arxiv_2107_05744
end

-- Wronskian
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
def wr (A B : (Polynomial (ZMod p))) := A*euler B-euler A*B
def jac (A B C : (Polynomial (ZMod p))) :=
  A*(euler B*euler (euler C)-euler (euler B)*euler C) -
  euler A*(B*euler (euler C)-euler (euler B)*C) +
  euler (euler A)*(B*euler C-euler B*C)

lemma wrDeg (A B : (Polynomial (ZMod p))) : (wr A B).natDegree ≤ A.natDegree+B.natDegree := by
  apply (natDegree_sub_le ..).trans
  exact max_le ((mulDeg ..).trans (Nat.add_le_add_left (euler_degree B) _))
    ((mulDeg ..).trans (Nat.add_le_add_right (euler_degree A) _))

lemma wrZeroDeg {A B : (Polynomial (ZMod p))} (na : A ≠ 0) (nb : B ≠ 0)
    (da : A.natDegree < p) (db : B.natDegree < p)
    (w : wr A B = 0) : A.natDegree=B.natDegree := by
  have ew := congrArg (fun f : (Polynomial (ZMod p)) => f.coeff (A.natDegree+B.natDegree)) (sub_eq_zero.mp w)
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree B),
    coeff_mul_add_eq_of_natDegree_le (euler_degree A) le_rfl,
    coeff_euler,coeff_euler,coeff_natDegree,coeff_natDegree] at ew
  have h : (A.natDegree:(ZMod p)) = (B.natDegree:(ZMod p)) := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr na) (leadingCoeff_ne_zero.mpr nb))
    linear_combination -ew
  rw [ZMod.natCast_eq_natCast_iff] at h
  change A.natDegree%p=B.natDegree%p at h
  rwa [Nat.mod_eq_of_lt da,Nat.mod_eq_of_lt db] at h

lemma wrZero {A B : (Polynomial (ZMod p))} (na : A ≠ 0)
    (da : A.natDegree < p) (db : B.natDegree < p)
    (w : wr A B = 0) : ∃ c : (ZMod p), B=C c*A := by
  by_cases nb : B=0
  · exact ⟨0,by rw [nb,map_zero,zero_mul]⟩
  have d := wrZeroDeg na nb da db w
  let c := B.leadingCoeff/A.leadingCoeff
  let Y := B-C c*A
  refine ⟨c,sub_eq_zero.mp ?_⟩
  change Y=0
  by_contra ny
  have dc : Y.natDegree ≤ A.natDegree := by
    apply (natDegree_sub_le ..).trans
    exact max_le d.ge (natDegree_C_mul_le ..)
  have wy : wr A Y = 0 := by
    simp only [Y,wr,euler,map_sub,derivative_mul,derivative_C] at w ⊢
    linear_combination w
  have hd := wrZeroDeg na ny da (dc.trans_lt da) wy
  apply leadingCoeff_ne_zero.mpr ny
  rw [←coeff_natDegree,←hd]
  unfold Y
  rw [coeff_sub,coeff_C_mul,coeff_natDegree,d,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr na)).symm

lemma ewSub (A B : (Polynomial (ZMod p))) : euler (A-B) = euler A-euler B := by
  simp only [euler,map_sub,mul_sub]

lemma jacId (A B C : (Polynomial (ZMod p))) : wr (wr A B) (wr A C) = A*jac A B C := by
  simp only [wr,jac,ewSub,euler_mul]
  ring

lemma wrDepend {A B Y : (Polynomial (ZMod p))} {n : ℕ} (da : A.natDegree+1=n) (db : B.natDegree=n)
    (dy : Y.natDegree ≤ n) (dn : 2*n < p) (na : A ≠ 0) (nb : B ≠ 0)
    (e : jac A B Y = 0) : ∃ c d : (ZMod p), Y=C c*A+C d*B := by
  have nw : wr A B ≠ 0 := by
    intro w
    have := wrZeroDeg na nb (by omega) (by omega) w
    omega
  obtain ⟨d,ed⟩ := wrZero nw ((wrDeg ..).trans_lt (by omega))
    ((wrDeg A Y).trans_lt (by omega)) (by rw [jacId,e,mul_zero])
  have h : wr A (Y-C d*B) = 0 := by
    simp only [wr,euler,map_sub,derivative_mul,derivative_C] at ed ⊢
    linear_combination ed
  have d' : (Y-C d*B).natDegree ≤ n := by
    apply (natDegree_sub_le ..).trans
    exact max_le dy ((natDegree_C_mul_le ..).trans db.le)
  obtain ⟨c,ec⟩ := wrZero na (by omega) (d'.trans_lt (by omega)) h
  exact ⟨c,d,sub_eq_iff_eq_add.mp ec⟩

lemma jacDegree (A B Y : (Polynomial (ZMod p))) :
    (jac A B Y).natDegree ≤ A.natDegree+(B.natDegree+Y.natDegree) := by
  have h (U V W T : (Polynomial (ZMod p))) (e : U.natDegree ≤ B.natDegree) (f : W.natDegree ≤ B.natDegree)
      (g : V.natDegree ≤ Y.natDegree) (k : T.natDegree ≤ Y.natDegree) :
      (U*V-W*T).natDegree ≤ B.natDegree+Y.natDegree := by
    apply (natDegree_sub_le ..).trans
    exact max_le ((mulDeg ..).trans (Nat.add_le_add e g)) ((mulDeg ..).trans (Nat.add_le_add f k))
  have d1 := euler_degree A
  have d2 := (euler_degree _).trans d1
  have b1 := euler_degree B
  have b2 := (euler_degree _).trans b1
  have y1 := euler_degree Y
  have y2 := (euler_degree _).trans y1
  apply (natDegree_add_le ..).trans
  apply max_le
  · apply (natDegree_sub_le ..).trans
    exact max_le ((mulDeg ..).trans (Nat.add_le_add le_rfl (h _ _ _ _ b1 b2 y2 y1)))
      ((mulDeg ..).trans (Nat.add_le_add d1 (h _ _ _ _ le_rfl b2 y2 le_rfl)))
  · exact (mulDeg ..).trans (Nat.add_le_add d2 (h _ _ _ _ le_rfl b1 y1 le_rfl))

lemma jacDiv (A B Y U V W M : (Polynomial (ZMod p)))
    (h0 : A*U+B*V+Y*W=0)
    (h1 : M ∣ euler A*U+euler B*V+euler Y*W)
    (h2 : M ∣ euler (euler A)*U+euler (euler B)*V+euler (euler Y)*W) :
    M ∣ jac A B Y * V := by
  obtain ⟨u,e1⟩ := h1
  obtain ⟨v,e2⟩ := h2
  refine ⟨(A*euler (euler Y)-euler (euler A)*Y)*u-(A*euler Y-euler A*Y)*v,?_⟩
  unfold jac
  linear_combination -(euler A*euler (euler Y)-euler (euler A)*euler Y)*h0 +
    (A*euler (euler Y)-euler (euler A)*Y)*e1 - (A*euler Y-euler A*Y)*e2

end
end OMA.S_arxiv_2107_05744
end

-- Annihilate
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma dvdDeriv (Q F : (Polynomial (ZMod p))) (m : ℕ) (dv : Q^(m+1) ∣ F) :
    Q^m ∣ derivative F := by
  obtain ⟨U,rfl⟩ := dv
  rw [derivative_mul,derivative_pow,Nat.succ_sub_one]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_left _ _) _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

lemma jacAnnihilate (A B Y U V W Q : (Polynomial (ZMod p))) (m : ℕ)
    (h0 : A*U+B*V+Y*W=0)
    (du : Q^(m+1) ∣ derivative U) (dv : Q^(m+1) ∣ derivative V)
    (dw : Q^(m+1) ∣ derivative W)
    (cop : IsCoprime (Q^m) V) : Q^m ∣ jac A B Y := by
  have aux (a b c : (Polynomial (ZMod p))) :
      Q^(m+1) ∣ euler (a*U+b*V+c*W)-(euler a*U+euler b*V+euler c*W) := by
    have e : euler (a*U+b*V+c*W)-(euler a*U+euler b*V+euler c*W) =
      X*(a*derivative U+b*derivative V+c*derivative W) := by
      simp only [euler,map_add,derivative_mul]
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_mul_of_dvd_right du _)
      (dvd_mul_of_dvd_right dv _)) (dvd_mul_of_dvd_right dw _)) _
  have h1 := aux A B Y
  rw [h0,show euler (0:(Polynomial (ZMod p)))=0 by simp [euler],zero_sub,dvd_neg] at h1
  have d : Q^m ∣ Q^(m+1) := pow_dvd_pow _ (by omega)
  apply cop.dvd_of_dvd_mul_right
  apply jacDiv A B Y U V W _ h0 (d.trans h1)
  have e := dvd_sub (dvd_mul_of_dvd_right (dvdDeriv Q _ m h1) X)
    (d.trans (aux (euler A) (euler B) (euler Y)))
  change Q^m ∣ euler _ - (euler _ - _) at e
  rwa [sub_sub_cancel] at e

lemma fldPair (U V : (Polynomial (ZMod p))) (e : U*V=X^p-X) :
    derivative U*V+U*derivative V= -1 ∧
    derivative (derivative U)*V + 2*derivative U*derivative V +
      U*derivative (derivative V)=0 := by
  have h := congrArg derivative e
  rw [derivative_mul,map_sub,derivative_X_pow,derivative_X,CharP.cast_eq_zero (ZMod p) p,
      map_zero,zero_mul,zero_sub] at h
  have j := congrArg derivative h
  rw [map_add,derivative_mul,derivative_mul,map_neg,derivative_one] at j
  exact ⟨h,by linear_combination j⟩

lemma copFactor {U V M : (Polynomial (ZMod p))} (e : U*V=X^p-X) (d : M ∣ derivative U) :
    IsCoprime M U := by
  obtain ⟨r,hr⟩ := d
  have h := (fldPair U V e).1
  rw [hr] at h
  exact ⟨-r*V,-derivative V,by linear_combination -h⟩

lemma thirdRow (U V Q : (Polynomial (ZMod p))) (e : U*V=X^p-X)
    (nq : Q ≠ 0) (m : ℕ) (dv : Q^(m+2) ∣ derivative U) :
    ∃ A B Y : (Polynomial (ZMod p)),
      derivative (derivative U)=Q^(m+1)*A ∧
      derivative (derivative V)=Q^(m+1)*B ∧
      X*derivative (derivative U)+2*derivative U=Q^(m+1)*Y ∧
      Q^m ∣ jac A B Y := by
  have d1 : Q^(m+1) ∣ derivative U := dvd_trans (pow_dvd_pow _ (by omega)) dv
  have d2 := dvdDeriv Q _ (m+1) dv
  have h := (fldPair U V e).2
  have d3 : Q^(m+1) ∣ derivative (derivative V) := by
    apply (copFactor e d1).dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_right h]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left d2 _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right d1 _) _))
  obtain ⟨A,ea⟩ := d2
  obtain ⟨B,eb⟩ := d3
  obtain ⟨Y,ey⟩ := dvd_add (dvd_mul_of_dvd_right (show Q^(m+1) ∣ derivative (derivative U)
    from ⟨A,ea⟩) X) (dvd_mul_of_dvd_right d1 2)
  refine ⟨A,B,Y,ea,eb,ey,?_⟩
  apply jacAnnihilate A B Y (V-X*derivative V) U (derivative V) Q m _ _ d1 ⟨_,eb⟩
    (copFactor e (dvd_trans (pow_dvd_pow _ (by omega)) dv))
  · apply mul_left_cancel₀ (pow_ne_zero (m+1) nq)
    linear_combination h - (V-X*derivative V)*ea - U*eb - derivative V*ey
  · rw [map_sub,derivative_mul,derivative_X,one_mul,sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ⟨_,eb⟩ _)

end OMA.S_arxiv_2107_05744
end

-- RadialRel
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma derivativeDegree (P : (Polynomial (ZMod p))) (h : P.natDegree < p) :
    (derivative P).natDegree=P.natDegree-1 := by
  apply (natDegree_derivative_le _).antisymm
  by_cases hz : P.natDegree=0
  · omega
  by_contra! bad
  have e := coeff_eq_zero_of_natDegree_lt bad
  rw [coeff_derivative,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree),
    coeff_natDegree] at e
  have np : P ≠ 0 := by rintro rfl;simp at hz
  have nc : (P.natDegree:(ZMod p)) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) h
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr np) nc e

lemma nonZDeg (P : (Polynomial (ZMod p))) (h : 0 < P.natDegree) : P ≠ 0 := by
  rintro rfl
  rw [natDegree_zero] at h
  omega

lemma derivativeTwice (P : (Polynomial (ZMod p))) (h : P.natDegree < p) :
    (derivative (derivative P)).natDegree=P.natDegree-2 := by
  rw [derivativeDegree _ (by rw [derivativeDegree _ h];omega),derivativeDegree _ h]
  omega

lemma cubicRelations (large : 18 < p) {h m : ℕ} (ph : p=2*h+1)
    (sm : h < 4*m+4) (U V Q : (Polynomial (ZMod p)))
    (e : U*V=X^p-X) (du : U.natDegree=h) (dv : V.natDegree=h+1) (dq : Q.natDegree=3)
    (d : Q^(m+2) ∣ derivative U) :
    ∃ c d : (ZMod p), X*derivative (derivative U)+2*derivative U =
      C c*derivative (derivative U) + C d*derivative (derivative V) := by
  have nq := nonZDeg Q (by omega)
  obtain ⟨A,B,Y,ea,eb,ey,dj⟩ := thirdRow U V Q e nq m d
  have au := derivativeTwice U (by omega)
  have bv := derivativeTwice V (by omega)
  have da : A.natDegree+3*(m+1)=h-2 := by
    have na : A ≠ 0 := by intro z;rw [ea,z,mul_zero,natDegree_zero] at au;omega
    rw [ea,natDegree_mul (pow_ne_zero _ nq) na,natDegree_pow,dq] at au
    omega
  have db : B.natDegree+3*(m+1)=h-1 := by
    have nb : B ≠ 0 := by intro z;rw [eb,z,mul_zero,natDegree_zero] at bv;omega
    rw [eb,natDegree_mul (pow_ne_zero _ nq) nb,natDegree_pow,dq] at bv
    omega
  have na : A ≠ 0 := by intro z;rw [ea,z,mul_zero,natDegree_zero] at au;omega
  have nb := nonZDeg B (by omega)
  have dy : Y.natDegree ≤ B.natDegree := by
    by_cases ny : Y=0
    · rw [ny,natDegree_zero];omega
    have hu := derivativeDegree U (by omega)
    have h1 := mulDeg X (derivative (derivative U))
    rw [natDegree_X] at h1
    have h2 := mulDeg 2 (derivative U)
    rw [show (2:(Polynomial (ZMod p))).natDegree=0 from constDeg 2] at h2
    have h3 := natDegree_add_le (X*derivative (derivative U)) (2*derivative U)
    rw [ey,natDegree_mul (pow_ne_zero _ nq) ny,natDegree_pow,dq] at h3
    omega
  have z : jac A B Y = 0 := by
    by_contra nz
    have g := natDegree_le_of_dvd dj nz
    rw [natDegree_pow,dq] at g
    have := jacDegree A B Y
    omega
  obtain ⟨c,d,w⟩ := wrDepend (n:=B.natDegree) (by omega) rfl dy (by omega) na nb z
  refine ⟨c,d,?_⟩
  rw [ey,w,ea,eb]
  ring

lemma affineRemainder (large : 18 < p) {h : ℕ} (ph : p=2*h+1)
    (U V : (Polynomial (ZMod p))) (du : U.natDegree=h) (dv : V.natDegree=h+1) (c d : (ZMod p))
    (w : X*derivative (derivative U)+2*derivative U =
      C c*derivative (derivative U) + C d*derivative (derivative V)) :
    ((X-C c)*U-C d*V).natDegree ≤ 1 := by
  let L := (X-C c)*U-C d*V
  have dl : L.natDegree < p := by
    have h1 := mulDeg (X-C c) U
    rw [natDegree_X_sub_C] at h1
    have h2 := natDegree_C_mul_le d V
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by omega)
  have e : derivative (derivative L) = 0 := by
    simp only [L,map_sub,derivative_mul,derivative_X,derivative_C,derivative_one,
      map_add,sub_zero,derivative_zero]
    linear_combination w
  have t := derivativeDegree (derivative L) ((natDegree_derivative_le L).trans_lt (by omega))
  rw [e,natDegree_zero,derivativeDegree _ dl] at t
  have hsmall : L.natDegree ≤ 2 := by omega
  by_contra! bad
  change 1 < L.natDegree at bad
  have hc := congrArg (fun f : (Polynomial (ZMod p)) => f.coeff 0) e
  rw [coeff_derivative,coeff_derivative,coeff_zero] at hc
  have nz := leadingCoeff_ne_zero.mpr (nonZDeg L (by omega))
  rw [←coeff_natDegree,show L.natDegree=2 by omega] at nz
  have two : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  norm_num at hc
  exact hc.elim nz two

end OMA.S_arxiv_2107_05744
end

-- RadialSquare
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma affineSquare (F H L : (Polynomial (ZMod p))) (d : (ZMod p)) (df : F.natDegree=1)
    (fp : derivative F=1) (dl : L.natDegree ≤ 1) (dh : 2 < H.natDegree)
    (e : H^2-L^2=4*C d*F*(X^p-X)) :
    2*F*derivative H=H := by
  have h := congrArg derivative e
  rw [map_sub,derivative_pow,derivative_pow,derivative_mul,derivative_mul,derivative_mul,
    derivative_ofNat,derivative_C,fp,map_sub,derivative_X_pow,CharP.cast_eq_zero (ZMod p) p,
    map_zero,derivative_X] at h
  simp only [Nat.cast_ofNat,map_ofNat] at h
  have id : H*(2*F*derivative H-H) = 2*F*L*derivative L-L^2-4*C d*F^2 := by
    linear_combination F*h - e
  have d' : (2*F*L*derivative L-L^2-4*C d*F^2).natDegree ≤ 2 := by
    have h1 := mulDeg 2 F
    rw [show (2:(Polynomial (ZMod p))).natDegree=0 from constDeg 2] at h1
    have h2 := mulDeg (2*F) L
    have h3 := mulDeg (2*F*L) (derivative L)
    have h4 := mulDeg 4 (C d)
    rw [show (4:(Polynomial (ZMod p))).natDegree=0 from constDeg 4,natDegree_C] at h4
    have h5 := mulDeg (4*C d) (F^2)
    rw [natDegree_pow] at h5
    have h6 := natDegree_derivative_le L
    have h7 := natDegree_sub_le (2*F*L*derivative L) (L^2)
    rw [natDegree_pow] at h7
    apply (natDegree_sub_le ..).trans
    omega
  apply sub_eq_zero.mp
  apply cancelSmall (nonZDeg _ (by omega : 0 < H.natDegree))
  rw [id]
  exact d'.trans_lt dh

lemma radialPower (large : 18 < p) {h : ℕ} (ph : p=2*h+1)
    (F H : (Polynomial (ZMod p))) (df : F.natDegree=1) (fp : derivative F=1) (dh : H.natDegree=h+1)
    (e : 2*F*derivative H=H) :
    ∃ k : (ZMod p), H=C k*F^(h+1) := by
  have nf := nonZDeg F (by omega)
  have ev : (2:(Polynomial (ZMod p)))*C ((h+1:ℕ):(ZMod p))=1 := by
    have eq : 2*((h+1:ℕ):(ZMod p))=1 := by
      have z : ((2*h+1:ℕ):(ZMod p)) = 0 := by rw [←ph,CharP.cast_eq_zero (ZMod p) p]
      push_cast at z ⊢
      linear_combination z
    simpa only [map_mul,map_ofNat,map_one] using congrArg C eq
  apply wrZero (pow_ne_zero _ nf) (by rw [natDegree_pow,df,mul_one];omega) (by omega)
  unfold wr euler
  rw [derivative_pow,fp,Nat.succ_sub_one,pow_succ]
  have n2 : (2:(Polynomial (ZMod p))) ≠ 0 := by
    simpa only [map_ofNat] using C_ne_zero.mpr (show (2:(ZMod p)) ≠ 0 from charTwo (p:=p) large)
  apply mul_left_cancel₀ n2
  linear_combination X*F^h*e - X*F^h*H*ev

lemma radialScalar (large : 18 < p) {h : ℕ} (ph : p=2*h+1)
    (U V : (Polynomial (ZMod p))) (du : U.natDegree=h) (dv : V.natDegree=h+1)
    (e : U*V=X^p-X) (c d : (ZMod p))
    (w : X*derivative (derivative U)+2*derivative U =
      C c*derivative (derivative U) + C d*derivative (derivative V)) :
    ∃ k : (ZMod p), 2*derivative U=C k*(X-C c)^(h-1) := by
  let F := X-C c
  let L := F*U-C d*V
  let H := 2*(F*U)-L
  have df : F.natDegree=1 := natDegree_X_sub_C c
  have nf := nonZDeg F (by omega)
  have fp : derivative F=1 := by simp [F]
  have dl : L.natDegree ≤ 1 := affineRemainder large ph U V du dv c d w
  have two : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  have d2 : (2*(F*U)).natDegree=h+1 := by
    rw [show (2:(Polynomial (ZMod p)))=C (2:(ZMod p)) by rw [map_ofNat],natDegree_C_mul two,
      natDegree_mul nf (nonZDeg U (by omega)),df,du,add_comm]
  have dh : H.natDegree=h+1 := by
    rw [show H=2*(F*U)-L from rfl,natDegree_sub_eq_left_of_natDegree_lt (by omega),d2]
  have ee : H^2-L^2=4*C d*F*(X^p-X) := by
    unfold H L
    rw [←e];ring
  obtain ⟨k,hk⟩ := radialPower large ph F H df fp dh
    (affineSquare F H L d df fp dl (by omega) ee)
  let N := 2*U-C k*F^h
  have fn : F*N = L := by
    unfold N
    unfold H at hk
    rw [pow_succ] at hk
    linear_combination hk
  have nd : derivative N=0 := by
    by_cases nn : N=0
    · rw [nn,derivative_zero]
    have h0 : N.natDegree=0 := by rw [←fn,natDegree_mul nf nn] at dl;omega
    rw [eq_C_of_natDegree_eq_zero h0,derivative_C]
  unfold N at nd
  rw [map_sub,derivative_mul,derivative_ofNat,derivative_mul,derivative_C,derivative_pow,fp] at nd
  refine ⟨k*(h:(ZMod p)),?_⟩
  rw [map_mul]
  change 2*derivative U=C k*C (h:(ZMod p))*F^(h-1)
  linear_combination nd

lemma factorCube (Q : (Polynomial (ZMod p))) (dq : Q.natDegree=3) (c : (ZMod p)) (n : ℕ) (d : Q ∣ (X-C c)^n) :
    ∃ a : (ZMod p), a ≠ 0 ∧ Q = C a*(X-C c)^3 := by
  obtain ⟨i,_,u,eu⟩ := (dvd_prime_pow (prime_X_sub_C c) n).mp d
  obtain ⟨b,hb,eb⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [←eb,mul_comm] at eu
  have ni : i=3 := by
    have e := congrArg natDegree eu
    rw [natDegree_C_mul hb.ne_zero,dq,natDegree_pow,natDegree_X_sub_C,mul_one] at e
    exact e.symm
  refine ⟨b⁻¹,inv_ne_zero hb.ne_zero,?_⟩
  rw [←ni,←eu,←mul_assoc,←map_mul,inv_mul_cancel₀ hb.ne_zero,map_one,one_mul]

theorem radialCubic (large : 18 < p) {h m : ℕ} (ph : p=2*h+1)
    (sm : h < 4*m+4) (U V Q : (Polynomial (ZMod p)))
    (e : U*V=X^p-X) (du : U.natDegree=h) (dv : V.natDegree=h+1) (dq : Q.natDegree=3)
    (d : Q^(m+2) ∣ derivative U) :
    ∃ c a : (ZMod p), a ≠ 0 ∧ Q = C a*(X-C c)^3 := by
  obtain ⟨c,b,w⟩ := cubicRelations large ph sm U V Q e du dv dq d
  obtain ⟨a,ea⟩ := radialScalar large ph U V du dv e c b w
  have n2 : (2:(Polynomial (ZMod p))) ≠ 0 := by
    simpa only [map_ofNat] using C_ne_zero.mpr (show (2:(ZMod p)) ≠ 0 from charTwo (p:=p) large)
  have ha : a ≠ 0 := by
    intro z
    have hd := derivativeDegree U (by omega)
    rw [z,map_zero,zero_mul] at ea
    exact mul_ne_zero n2 (nonZDeg _ (by omega)) ea
  have dd : Q ∣ derivative U := dvd_trans (dvd_pow_self _ (by omega : m+2 ≠ 0)) d
  have q : Q ∣ C a*(X-C c)^(h-1) := by rw [←ea];exact dvd_mul_of_dvd_right dd _
  refine ⟨c,factorCube Q dq c (h-1) ?_⟩
  simpa only [←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    using dvd_mul_of_dvd_right q (C a⁻¹)

end OMA.S_arxiv_2107_05744
end

-- Residue
section
open Polynomial Finset
open scoped Classical
namespace SidonJets
variable {K : Type*} [Field K]
noncomputable section

def rF (Q : (Polynomial K)) (n : ℕ) (t : K) := (Q.eval t)⁻¹^n

lemma adjResidue (T : Finset K) (Q : (Polynomial K)) (dq : Q.natDegree=3)
    (nv : ∀ t ∈ T, Q.eval t ≠ 0)
    (j : ℕ) (big : 4 ≤ T.card)
    (van : ∀ i < 2*(j+1)+1, ∑ t ∈ T, t^i*rF Q (j+1) t=0) :
    Q*A T (rF Q (j+1)) = A T (rF Q j) := by
  let f := rF Q (j+1)
  have e (t : K) (ht : t ∈ T) :
      (Q*A T f).eval t = (A T (rF Q j)).eval t := by
    rw [eval_mul,evA _ ht,evA _ ht,←mul_assoc]
    simp only [f,rF,pow_succ',←mul_assoc,mul_inv_cancel₀ (nv t ht),one_mul]
  have d : (A T f).natDegree+3 < T.card := by
    by_cases nz : A T f=0
    · rw [nz,natDegree_zero];omega
    have h := jetHigh T f (2*(j+1)+1) van
    have hd := degA T (fun t => t^(2*(j+1)+1)*f t)
    rw [←h,natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow] at hd
    omega
  have dvd := divP (T:=T) (q:=Q*A T f-A T (rF Q j))
    (by intro t ht;rw [eval_sub,e t ht,sub_self])
  apply sub_eq_zero.mp
  by_contra nz
  have h := natDegree_le_of_dvd dvd nz
  rw [degP] at h
  have h1 := natDegree_sub_le (Q*A T f) (A T (rF Q j))
  have h2 : (Q*A T f).natDegree ≤ Q.natDegree + (A T f).natDegree := natDegree_mul_le
  have h3 := degA T (rF Q j)
  omega

lemma derivMultiple (T : Finset K) (Q : (Polynomial K)) (dq : Q.natDegree=3)
    (nv : ∀ t ∈ T, Q.eval t ≠ 0)
    (L : ℕ) (big : 4 ≤ T.card)
    (van : ∀ j, 1 ≤ j → j ≤ L → ∀ i < 2*j+1, ∑ t ∈ T, t^i*rF Q j t=0) :
    Q^L ∣ derivative (P T) := by
  refine ⟨A T (rF Q L),?_⟩
  induction L with
  | zero => simp [rF,P,A,derivative_prod_finset]
  | succ l ih =>
    rw [pow_succ,mul_assoc,adjResidue T Q dq nv l big (van _ (by omega) (by omega))]
    exact ih (fun j hj hk => van j hj (by omega))

end
end SidonJets

namespace OMA.S_arxiv_2107_05744
open SidonJets
variable {p : ℕ} [hp : Fact p.Prime]

lemma slopeCube (large : 18 < p) (T : Finset (ZMod p)) (Q : (Polynomial (ZMod p))) (dq : Q.natDegree=3)
    (nv : ∀ t ∈ T, Q.eval t ≠ 0) (size : p=2*T.card+1)
    (van : ∀ j, 1 ≤ j → 2*j ≤ p/4+4 → ∀ i < 2*j+1, ∑ t ∈ T, t^i*rF Q j t=0) :
    ∃ c a : (ZMod p), a ≠ 0 ∧ Q = C a*(X-C c)^3 := by
  let m := (p/4+4)/2-2
  have h := derivMultiple T Q dq nv (m+2) (by omega) (fun j hj hk => van j hj (by unfold m at hk;omega))
  obtain ⟨V,eq⟩ := divP (T:=T) (q:=X^p-X)
    (by intro t ht;rw [eval_sub,eval_pow,eval_X,ZMod.pow_card,sub_self])
  have dv : V.natDegree=T.card+1 := by
    have d : (X^p-X:(Polynomial (ZMod p))).natDegree=p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow];omega),natDegree_X_pow]
    have nz : V ≠ 0 := by intro v;rw [eq,v,mul_zero,natDegree_zero] at d;omega
    rw [eq,natDegree_mul (monP T).ne_zero nz,degP] at d
    omega
  exact radialCubic large size (by unfold m;omega) (P T) V Q eq.symm (degP T) dv dq h

end OMA.S_arxiv_2107_05744
end

-- Slopes
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

def slopeZ (z : (GroupPoints p)) := z.2/z.1

lemma slopePairs (B : Finset (GroupPoints p)) (Q : (Polynomial (ZMod p))) (neg : ∀ z ∈ B, -z ∈ B)
    (nx : ∀ z ∈ B, z.1 ≠ 0) (two : (2:(ZMod p)) ≠ 0)
    (eq : ∀ z ∈ B, z.1^2=(Q.eval (slopeZ z))⁻¹) :
    ∀ t ∈ B.image slopeZ, (B.filter (fun z => slopeZ z=t)).card=2 := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  have hn : -z ≠ z := by
    intro e
    have k : -z.1 = z.1 := congrArg Prod.fst e
    apply mul_ne_zero two (nx z hz)
    linear_combination -k
  have e : B.filter (fun u => slopeZ u=slopeZ z) = {-z,z} := by
    ext u
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hu,h⟩
      have sq : u.1^2=z.1^2 := by rw [eq _ hu,eq _ hz,h]
      have uy : u.2=slopeZ z*u.1 := by rw [←h,slopeZ,div_mul_cancel₀ _ (nx _ hu)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with a|a
      · right
        exact Prod.ext a (by rw [uy,a,slopeZ,div_mul_cancel₀ _ (nx _ hz)])
      · left
        exact Prod.ext a (by rw [uy,a,mul_neg,slopeZ,div_mul_cancel₀ _ (nx _ hz)];rfl)
    · rintro (rfl|rfl)
      · exact ⟨neg z hz,by simp [slopeZ]⟩
      · exact ⟨hz,rfl⟩
  rw [e,card_pair hn]

lemma twinSum (B : Finset (GroupPoints p))
    (fib : ∀ t ∈ B.image slopeZ, (B.filter (fun z => slopeZ z=t)).card=2)
    {M : Type*} [AddCommMonoid M] (f : (ZMod p) → M) :
    ∑ z ∈ B, f (slopeZ z) = 2 • ∑ t ∈ B.image slopeZ, f t := by
  rw [←sum_fiberwise_of_maps_to (t:=B.image slopeZ) (g:=slopeZ)
    (f:=fun z => f (slopeZ z)) (fun z hz => mem_image_of_mem _ hz),Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr (s₂:=B.filter (fun z => slopeZ z=i)) (g:=fun _ => f i) rfl
      (fun z hz => congrArg f (mem_filter.mp hz).2),sum_const,fib i hi]

theorem cubeFromSlopes (D : Finset (GroupPoints p)) (large : 18 < p) (size : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D)
    (Q : (Polynomial (ZMod p))) (dq : Q.natDegree=3)
    (nx : ∀ z ∈ D, z ≠ 0 → z.1 ≠ 0)
    (eq : ∀ z ∈ D, z ≠ 0 → z.1^2*Q.eval (slopeZ z)=1) :
    ∃ c a : (ZMod p), a ≠ 0 ∧ ∀ z ∈ D, z.1 = a*(z.2-c*z.1)^3 := by
  let B := D.erase 0
  let T := B.image slopeZ
  have nxb (z : (GroupPoints p)) (hz : z ∈ B) : z.1 ≠ 0 := nx z (mem_erase.mp hz).2 (mem_erase.mp hz).1
  have qb (z : (GroupPoints p)) (hz : z ∈ B) : z.1^2*Q.eval (slopeZ z)=1 :=
    eq z (mem_erase.mp hz).2 (mem_erase.mp hz).1
  have eb (z : (GroupPoints p)) (hz : z ∈ B) : z.1^2=(Q.eval (slopeZ z))⁻¹ :=
    (inv_eq_of_mul_eq_one_left (qb z hz)).symm
  have two : (2:(ZMod p)) ≠ 0 := charTwo (p:=p) large
  have fib := slopePairs B Q (fun z hz => mem_erase.mpr
    ⟨neg_ne_zero.mpr (mem_erase.mp hz).1,neg _ (mem_erase.mp hz).2⟩) nxb two eb
  have nt : p=2*T.card+1 := by
    have h := twinSum B fib (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,B,card_erase_of_mem zero,size] at h
    unfold T B
    omega
  have nv (t : (ZMod p)) (ht : t ∈ T) : Q.eval t ≠ 0 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact right_ne_zero_of_mul ((qb _ hz) ▸ one_ne_zero)
  have van (j : ℕ) (hj : 1 ≤ j) (hk : 2*j ≤ p/4+4) (i : ℕ) (hi : i < 2*j+1) :
      ∑ t ∈ T, t^i*rF Q j t=0 := by
    let f : (ZMod p) → (ZMod p) := fun t => t^i*rF Q j t
    have ev (z : (GroupPoints p)) (hz : z ∈ B) : f (slopeZ z)=z.1^(2*j-i)*z.2^i := by
      unfold f rF
      rw [←eb _ hz,←pow_mul,←Nat.sub_add_cancel (by omega : i ≤ 2*j),pow_add,
        slopeZ,div_pow]
      rw [Nat.add_sub_cancel]
      have nz := pow_ne_zero i (nxb z hz)
      field_simp
    have v := lo (2*j-i) i (by omega)
    rw [raw,←Finset.add_sum_erase _ _ zero] at v
    have e : (0:(ZMod p))^(2*j-i)*(0:(ZMod p))^i=0 := by
      rw [←pow_add,zero_pow (by omega : 2*j-i+i ≠ 0)]
    rw [Prod.fst_zero,Prod.snd_zero,e,zero_add] at v
    have sm := twinSum B fib f
    rw [sum_congr (s₂:=B) (g:=fun z => z.1^(2*j-i)*z.2^i) rfl ev,nsmul_eq_mul,
      Nat.cast_ofNat] at sm
    exact (mul_eq_zero.mp (sm.symm.trans v)).resolve_left two
  obtain ⟨c,a,ha,w⟩ := slopeCube large T Q dq nv nt van
  refine ⟨c,a,ha,?_⟩
  intro z hz
  by_cases zz : z=0
  · simp [zz]
  have ex := eq z hz zz
  rw [w,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C] at ex
  have hn := nx z hz zz
  unfold slopeZ at ex
  field_simp at ex
  linear_combination -ex

end OMA.S_arxiv_2107_05744
end

-- Radial
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

def swapZ : (GroupPoints p) ≃+ (GroupPoints p) where
  toFun z := (z.2,z.1)
  invFun z := (z.2,z.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma noCubicImage (S D : Finset (GroupPoints p)) (large : 18 < p)
    (size : S.card=p) (sid : IsSidon S)
    (miss : (D : Set (GroupPoints p)) = missingDifferences S)
    (c a : (ZMod p)) (ha : a ≠ 0) (eq : ∀ z ∈ D, z.1=a*(z.2-c*z.1)^3) : False := by
  let f : (GroupPoints p) ≃+ (GroupPoints p) := (straighten 1 c one_ne_zero).trans swapZ
  apply ha
  apply no_cubic_graph (by omega) (S.image f)
    (by rw [card_image_of_injective S f.injective,size]) (sidon_image sid f) a 0
  rw [missing_image,←miss]
  rintro _ ⟨z,hz,rfl⟩
  rw [zero_mul,add_zero]
  change z.1=a*((z.2-c*z.1)/1)^3
  rw [div_one,←eq z hz]

lemma radialGeometry (D : Finset (GroupPoints p)) (large : 18 < p) (size : D.card=p)
    (zero : (0:(GroupPoints p)) ∈ D) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (neg : ∀ z ∈ D, -z ∈ D) (a b c d : (ZMod p)) (nd : d ≠ 0)
    (eq : ∀ z ∈ D, z.1=a*z.1^3+b*z.1^2*z.2+c*z.1*z.2^2+d*z.2^3) :
    ∃ r k : (ZMod p), k ≠ 0 ∧ ∀ z ∈ D, z.1 = k*(z.2-r*z.1)^3 := by
  let Q : (Polynomial (ZMod p)) := C a+C b*X+C c*X^2+C d*X^3
  have dq : Q.natDegree=3 := by
    have q3 : (C d*X^3).natDegree=3 := by rw [natDegree_C_mul nd,natDegree_X_pow]
    have l : (C a+C b*X+C c*X^2).natDegree < 3 := by
      have e1 := natDegree_C_mul_le b (X:(Polynomial (ZMod p)))
      have e2 := natDegree_C_mul_le c ((X:(Polynomial (ZMod p)))^2)
      rw [natDegree_X] at e1
      rw [natDegree_X_pow] at e2
      have e := natDegree_add_le (C a) (C b*X)
      rw [natDegree_C] at e
      exact (natDegree_add_le ..).trans_lt (by omega)
    unfold Q
    rw [natDegree_add_eq_right_of_natDegree_lt (l.trans_eq q3.symm),q3]
  have nx (z : (GroupPoints p)) (hz : z ∈ D) (nz : z ≠ 0) : z.1 ≠ 0 := by
    intro bad
    have e := eq z hz
    simp [bad,nd] at e
    exact nz (Prod.ext bad e)
  apply cubeFromSlopes D large size zero lo neg Q dq nx
  intro z hz nz
  have n := nx z hz nz
  simp only [Q,slopeZ,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  field_simp
  linear_combination -(eq z hz)

theorem linearCubicLine (S D : Finset (GroupPoints p)) (large : 18 < p)
    (ss : S.card=p) (sid : IsSidon S)
    (miss : (D : Set (GroupPoints p)) = missingDifferences S)
    (size : D.card=p) (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0)
    (a b c d : (ZMod p))
    (eq : ∀ z ∈ D, z.1=a*z.1^3+b*z.1^2*z.2+c*z.1*z.2^2+d*z.2^3) :
    ∀ z ∈ D, z.1=0 := by
  have zero : (0:(GroupPoints p)) ∈ D := by
    change (0:(GroupPoints p)) ∈ (D : Set (GroupPoints p))
    rw [miss]
    exact Or.inl rfl
  have neg : ∀ z ∈ D, -z ∈ D := by
    intro z hz
    change -z ∈ (D : Set (GroupPoints p))
    rw [miss]
    apply neg_missing
    rwa [←miss]
  by_cases nd : d=0
  · subst d
    apply quadraticLine D large size zero lo neg a b c
    intro z hz ne
    apply mul_left_cancel₀ ne
    linear_combination -(eq z hz)
  · obtain ⟨r,k,hk,w⟩ := radialGeometry D large size zero lo neg a b c d nd eq
    exact (noCubicImage S D large ss sid miss r k hk w).elim

end OMA.S_arxiv_2107_05744
end

-- High
section
open Polynomial Finset SidonJets
namespace OMA.S_arxiv_2107_05744
variable {p : ℕ} [hp : Fact p.Prime]

lemma normalizeLinear (D : Finset (GroupPoints p)) (t a b c d e : (ZMod p)) (h : ¬(d=0 ∧ e=0))
    (eq : ∀ z ∈ D, let x := z.1-t*z.2
                   z.2^3+a*x*z.2^2+b*x^2*z.2+c*x^3+d*z.2+e*x=0) :
    ∃ (f : (GroupPoints p) ≃+ (GroupPoints p)) (u v w r : (ZMod p)), ∀ z ∈ D.image f,
      z.1=u*z.1^3+v*z.1^2*z.2+w*z.1*z.2^2+r*z.2^3 := by
  by_cases nd : d=0
  · have ne : e ≠ 0 := fun q => h ⟨nd,q⟩
    refine ⟨(shiftProj t).symm,-c/e,-b/e,-a/e,-1/e,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    let x := y.1-t*y.2
    change x=(-c/e)*x^3+(-b/e)*x^2*y.2+(-a/e)*x*y.2^2+(-1/e)*y.2^3
    have g := eq y hy
    rw [nd] at g
    change y.2^3+a*x*y.2^2+b*x^2*y.2+c*x^3+0*y.2+e*x=0 at g
    field_simp
    linear_combination g
  · let k := e/d
    let f := ((shiftProj t).symm.trans swapZ).trans (shiftProj k)
    refine ⟨f,-1/d,(3*k-a)/d,(-3*k^2+2*a*k-b)/d,(k^3-a*k^2+b*k-c)/d,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    let x := y.1-t*y.2
    let l := y.2+k*x
    change l=(-1/d)*l^3+((3*k-a)/d)*l^2*x+((-3*k^2+2*a*k-b)/d)*l*x^2+
      ((k^3-a*k^2+b*k-c)/d)*x^3
    have g := eq y hy
    change y.2^3+a*x*y.2^2+b*x^2*y.2+c*x^3+d*y.2+e*x=0 at g
    have ke : k*d=e := div_mul_cancel₀ _ nd
    field_simp
    unfold l
    linear_combination g + x*ke

theorem highMain (large : 18 < p) (S D : Finset (GroupPoints p)) (size : S.card=p)
    (sid : IsSidon S) (miss : (D : Set (GroupPoints p)) = missingDifferences S) (card : D.card=p)
    (lo : ∀ i j, i+j ≤ p/4+4 → raw D i j = 0) :
    ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p := by
  obtain ⟨t,a,b,c,d,e,eq⟩ := cubic_containment large S D miss card lo
  by_cases h : d=0 ∧ e=0
  · obtain ⟨rfl,rfl⟩ := h
    exact homogeneousMain S D size sid miss card large lo t a b c
      (by simpa only [zero_mul,add_zero] using eq)
  obtain ⟨f,u,v,w,r,g⟩ := normalizeLinear D t a b c d e h eq
  have ax := linearCubicLine (S.image f) (D.image f) large
    (by rw [card_image_of_injective _ f.injective,size]) (sidon_image sid f)
    (by rw [missing_image,←miss,Finset.coe_image])
    (by rw [card_image_of_injective _ f.injective,card]) (rawMap D f _ lo) u v w r g
  apply subgroup_of_line S size sid (f.trans swapZ) 0
  intro z hz
  rw [zero_mul]
  rw [←miss] at hz
  exact ax (f z) (mem_image_of_mem f hz)

theorem highH3 :
    ∀ (p : ℕ) [Fact p.Prime], 18 < p →
      ∀ S D : Finset (GroupPoints p), S.card = p → IsSidon S →
        (D : Set (GroupPoints p)) = missingDifferences S → D.card = p →
        (∀ i j : ℕ, i+j ≤ p/4+4 → ∑ z ∈ D, z.1^i * z.2^j = 0) →
        ∃ H : AddSubgroup (GroupPoints p), (H : Set (GroupPoints p)) = D := by
  intro p hp large S D size sid miss card lo
  obtain ⟨H,h,_⟩ := highMain large S D size sid miss card lo
  exact ⟨H,h.trans miss.symm⟩

end OMA.S_arxiv_2107_05744
end

theorem OMA.solution : OMA.R_arxiv_2107_05744_R4.H3 := by
  intro p hp large S D size sid miss card lo
  exact OMA.S_arxiv_2107_05744.highH3 p (by omega) S D size sid miss card
    (fun i j h => lo i j (by omega))
