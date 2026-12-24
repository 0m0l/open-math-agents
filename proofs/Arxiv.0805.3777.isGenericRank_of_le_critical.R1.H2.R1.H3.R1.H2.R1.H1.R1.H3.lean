import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- Credit: @mattdorman
/- Paired normal matrices on odd rectangles

For a ≥ 4, b ≥ a + 3 and a + b odd, two batches of
⌊(a + b)/2⌋ marks can share a single extra mark. No upper bound
on b or shortage of ordinary relations is needed.

We lift an ordinary marking from (a−1) × b. For 4 × 7, a five-label
construction supplies the smaller 3 × 7 rectangle. Otherwise, when
b + 2 = 3(a−1), the rectangular construction misses that core.
Transpose instead and lift from a × (b−1). This avoids a separate
construction of the extreme rectangle.

The single-row extension and two-pole lemmas are extracted from
Matt Dorman's two-normal proof, https://github.com/lefttosolve2/open-math-agents/pull/22605
(blob 37250556f254f7b2cfe1e87e3203990bfee4546f). The registered
reduction in PR 17105 supplies the ordinary rectangular marking.
The rank question is Friedland, Conjecture 5.1, arXiv 0805.3777.
-/

namespace CriticalLastSlice.TwoPlanes

/-- Restriction to a basis of a hyperplane, together with one transverse
value, determines a linear form on the enlarged row. -/
theorem tilted_row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h ell g : V →ₗ[K] K) (B : Module.Basis J K h.ker) (y : V) (hy : h y ≠ 0) (c : K) :
    (g y = 0 ∧ ∀ j, g (B j : V) = -c*ell (B j : V)) ↔
      g = (-c) • ell + (c*ell y / h y) • h := by
  constructor
  · rintro ⟨gy,gb⟩
    let L : h.ker →ₗ[K] K := (g + c • ell).comp h.ker.subtype
    have hz : L = 0 := B.ext fun j => by
      change g (B j : V) + c*ell (B j : V) = 0
      rw [gb]
      ring
    ext p
    let q := p - (h p / h y) • y
    have hq : q ∈ h.ker := by
      change h (p - (h p/h y) • y) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
    have eq : g q + c*ell q = 0 := LinearMap.congr_fun hz ⟨q,hq⟩
    simp only [q,map_sub,map_smul,smul_eq_mul,gy,mul_zero,sub_zero,div_eq_mul_inv] at eq
    change g p = -c*ell p + (c*ell y / h y)*h p
    rw [div_eq_mul_inv]
    linear_combination eq
  · rintro rfl
    constructor
    · change -c*ell y + (c*ell y / h y)*h y = 0
      rw [div_mul_cancel₀ _ hy]
      ring
    · intro j
      have hb := (B j).property
      change h (B j : V) = 0 at hb
      change -c*ell (B j : V) + (c*ell y / h y)*h (B j : V) = _
      rw [hb,mul_zero,add_zero]

/-- Every bilinear form on the extended first factor has this unique
decomposition into its old rows and its last row. -/
theorem tilted_form_decompose {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (x : U) (a : K) :
    H (x,a) = H (x,0) + a • H (0,1) := by
  have split : (x,a) = (x,0) + a • ((0,1) : U × K) := by ext <;> simp
  rw [split,map_add,map_smul]

/-- A prescribed z in the hyperplane and a linear form taking value one
there extend to a basis of the hyperplane with exactly the required
Kronecker evaluations. The number of new samples is dim(V) minus one. -/
theorem tilted_adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (z : V) (hz : h z = 0) (unit : ell z = 1) :
    ∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker) (j₀ : Fin (Module.finrank K V - 1)),
      (B j₀ : V) = z ∧ (∀ j, ell (B j : V) = if j=j₀ then 1 else 0) := by
  classical
  let z₀ : h.ker := ⟨z,hz⟩
  let l := ell.comp h.ker.subtype
  have lz : l z₀=1 := unit
  have nonzero : l≠0 := by
    intro eq
    rw [eq,LinearMap.zero_apply] at lz
    exact zero_ne_one lz
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight z₀ +
      l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p = p.1 • z₀ + (p.2 : h.ker) := rfl
  have left (p : K × l.ker) : l (lift p) = p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,lz,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have inj : Function.Injective lift := by
    intro p q eq
    have h1 := (left p).symm.trans ((congrArg l eq).trans (left q))
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [act,act,h1] at eq
    exact add_left_cancel eq
  have sur : Function.Surjective lift := by
    intro w
    have hk : w - l w • z₀ ∈ l.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,lz,mul_one,sub_self]
    exact ⟨(l w, ⟨_,hk⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inj,sur⟩
  let bp := Module.Basis.singleton Unit K
  let bq := Module.finBasis K l.ker
  let b₀ := (bp.prod bq).map E
  let j₁ : Unit ⊕ Fin (Module.finrank K l.ker) := .inl ()
  have zval : b₀ j₁ = z₀ := by
    rw [show b₀ j₁ = lift ((bp.prod bq) (.inl ())) from rfl,act]
    simp [bp]
  have dval (j : Unit ⊕ Fin (Module.finrank K l.ker)) :
      l (b₀ j) = if j=j₁ then 1 else 0 := by
    change l (lift ((bp.prod bq) j)) = _
    rw [left]
    rcases j with a|b <;> simp [bp,j₁]
  have dim1 := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  have dim2 := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let ids : (Unit ⊕ Fin (Module.finrank K l.ker)) ≃ Fin (Module.finrank K V - 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  refine ⟨b₀.reindex ids,ids j₁,?_ ,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,zval]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (b₀ i) = _
    simpa only [Equiv.apply_eq_iff_eq] using dval i

/-- Vanishing on both summands is equivalent to vanishing of a weighted
sum of the enlarged bilinear forms themselves. -/
theorem tilted_sum_forms {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (F : T → U →ₗ[K] (V →ₗ[K] K))
    (g : T → V →ₗ[K] K) (w : T → K) (split : ∀ t p, H t p = F t p.1 + p.2 • g t) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0 := by
  have parts (p : U × K) : (∑ t, w t • H t) p = (∑ t, w t • F t) p.1 + p.2 • ∑ t, w t • g t := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,split,smul_add,Finset.sum_add_distrib,
      Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  constructor
  · intro zero
    refine ⟨LinearMap.ext fun u => ?_,?_⟩
    · simpa only [zero,LinearMap.zero_apply,zero_smul,add_zero] using (parts (u,0)).symm
    · simpa only [zero,LinearMap.zero_apply,map_zero,one_smul,zero_add] using (parts (0,1)).symm
  · rintro ⟨old,last⟩
    exact LinearMap.ext fun p => by simp [parts,old,last]

end CriticalLastSlice.TwoPlanes

namespace CriticalDoubleTilt

/-- The sampled-product and two marked contraction equations for a normal matrix. -/
def Normal {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (H : Fin a × Fin b → ℂ) : Prop :=
  (∀ t, ∑ ij : Fin a × Fin b,(x t ij.1*y t ij.2)*H ij=0) ∧
    (∀ i, ∑ j,y s j*H (i,j)=0) ∧ (∀ j, ∑ i,x s i*H (i,j)=0)

/-- The normal matrices at the specified ordered marking sum directly. -/
def Direct {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (e : Fin k → Fin r) : Prop :=
  ∀ F : Fin k → Fin a × Fin b → ℂ, (∀ i, Normal x y (e i) (F i)) → (∑ i,F i)=0 → F=0

/-- The shared normal is determined by its two prescribed coordinate entries. -/
def Detect {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (uv : Fin 2 → Fin a × Fin b) : Prop :=
  ∀ H, Normal x y s H → (∀ i,H (uv i)=0) → H=0

/-- For paired relations a vanishing shared normal kills both direct batches.
This bounds the entire relation space by two and makes each exclusive
batch separately determine the relation. -/
theorem paired_relation_bounds {a b r k : ℕ} {D : Type*} [AddCommGroup D] [Module ℂ D]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) (uv : Fin 2 → Fin a × Fin b)
    (da : Direct x y (fun i => mark (.inl i))) (db : Direct x y (fun i => mark (.inr (.inl i))))
    (shared : Detect x y (mark (.inr (.inr ()))) uv)
    (F : D →ₗ[ℂ] ((Fin k ⊕ (Fin k ⊕ Unit)) → Fin a × Fin b → ℂ)) (inj : Function.Injective F)
    (normal : ∀ d t, Normal x y (mark t) (F d t))
    (left : ∀ d,(∑ i : Fin k,F d (.inl i))+F d (.inr (.inr ()))=0)
    (right : ∀ d,(∑ i : Fin k,F d (.inr (.inl i)))+F d (.inr (.inr ()))=0) :
    Module.finrank ℂ D≤2 ∧ (∀ d,(∀ i : Fin k,F d (.inl i)=0) → d=0) ∧
      (∀ d,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) := by
  classical
  have vanish (d : D) (zero : F d (.inr (.inr ()))=0) : d=0 := by
    have l := da (fun i => F d (.inl i)) (fun i => normal _ _) (by simpa only [zero,add_zero] using left d)
    have r := db (fun i => F d (.inr (.inl i))) (fun i => normal _ _) (by simpa only [zero,add_zero] using right d)
    apply inj
    rw [map_zero]
    funext t
    rcases t with i|i|u
    · exact congrFun l i
    · exact congrFun r i
    · cases u
      exact zero
  let readout : D →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi fun i =>
      (LinearMap.proj (uv i)).comp ((LinearMap.proj (.inr (.inr ()))).comp F)
  have hi : Function.Injective readout := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro d eq
    exact vanish d (shared _ (normal _ _) (fun i => congrFun eq i))
  refine ⟨by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi,?_,?_⟩
  · intro d l
    exact vanish d (by simpa only [l,Finset.sum_const_zero,zero_add] using left d)
  · intro d r
    exact vanish d (by simpa only [r,Finset.sum_const_zero,zero_add] using right d)

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- At one selected point, two fixed coordinate readings complete the
normal equations. Mark the top-left coordinate product and sample every
remaining interior cell except the two readout cells. -/
theorem grid_shared_specimen {a b r : ℕ} (s : Fin r) (level : r+1=a*b) :
    ∃ uv : Fin 2 → Fin (a+1) × Fin (b+1),
    ∃ x : Fin r → Fin (a+1) → ℂ, ∃ y : Fin r → Fin (b+1) → ℂ, Detect x y s uv := by
  classical
  let P := {t : Fin r // t≠s}
  have cP : Fintype.card P=r-1 := by
    change Fintype.card {t : Fin r // ¬ t=s}=r-1
    rw [Fintype.card_subtype_compl]
    simp
  have c : Fintype.card (P ⊕ Fin 2)=Fintype.card (Fin a × Fin b) := by
    rw [Fintype.card_sum,Fintype.card_prod,cP,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have := s.isLt
    omega
  let E : (P ⊕ Fin 2) ≃ (Fin a × Fin b) := Fintype.equivOfCardEq c
  let cell (u : P ⊕ Fin 2) := ((E u).1.succ,(E u).2.succ)
  let ij (t : Fin r) : Fin (a+1) × Fin (b+1) := if h : t=s then (0,0) else cell (.inl ⟨t,h⟩)
  let x (t : Fin r) : Fin (a+1) → ℂ := Pi.single (ij t).1 1
  let y (t : Fin r) : Fin (b+1) → ℂ := Pi.single (ij t).2 1
  refine ⟨fun q => cell (.inr q),x,y,?_⟩
  intro H normal missing
  have sampled (t : Fin r) : H (ij t)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite] using normal.1 t
  have top (j : Fin (b+1)) : H (0,j)=0 := by
    simpa [x,ij,Pi.single_apply,ite_mul] using normal.2.2 j
  have side (i : Fin (a+1)) : H (i,0)=0 := by
    simpa [y,ij,Pi.single_apply,ite_mul] using normal.2.1 i
  funext z
  obtain ⟨i,j⟩ := z
  change H (i,j)=0
  refine Fin.cases (top j) (fun i => ?_) i
  refine Fin.cases (side i.succ) (fun j => ?_) j
  obtain ⟨u,hu⟩ := E.surjective (i,j)
  cases u with
  | inl t =>
    have ht : ij t.val=cell (.inl t) := dif_neg t.property
    simpa only [ht,cell,hu] using sampled t.val
  | inr q => simpa only [cell,hu] using missing q

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open MvPolynomial

private abbrev Vars (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
private abbrev XY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (i : Fin a) : ℂ := p (s,.inl i)
private abbrev YY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (j : Fin b) : ℂ := p (s,.inr j)
private abbrev DR (a b r k : ℕ) := (Fin k × (Fin r ⊕ (Fin a ⊕ Fin b))) ⊕ (Fin a × Fin b)
private abbrev DC (a b k : ℕ) := Fin k × (Fin a × Fin b)
private abbrev SR (a b r : ℕ) := Fin r ⊕ (Fin a ⊕ (Fin b ⊕ Fin 2))

private noncomputable def dm {a b r k : ℕ} (e : Fin k ↪ Fin r) :
    Matrix (DR a b r k) (DC a b k) (MvPolynomial (Vars a b r) ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)

private theorem dm_action {a b r k : ℕ} (e : Fin k ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((dm e).map (eval p)).mulVec) ↔ Direct (XY p) (YY p) e := by
  classical
  have h := LastSliceBatch.stack_injective_iff e (XY p) (YY p) ((dm e).map (eval p)) (by
    intro row col
    change eval p (dm e row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [dm,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [dm,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [dm,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [dm,he])
  rw [h]
  constructor
  · intro good F normals
    exact good F (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  · intro good F pr rows cols
    exact good F fun t => ⟨pr t,rows t,cols t⟩

private noncomputable def sm {a b r : ℕ} (s : Fin r) (uv : Fin 2 → Fin a × Fin b) :
    Matrix (SR a b r) (Fin a × Fin b) (MvPolynomial (Vars a b r) ℂ) := fun row ij =>
    row.elim (fun t => X (t,.inl ij.1)*X (t,.inr ij.2))
      (Sum.elim (fun i => if ij.1=i then X (s,.inr ij.2) else 0)
        (Sum.elim (fun j => if ij.2=j then X (s,.inl ij.1) else 0)
          (fun c => if ij=uv c then 1 else 0)))

private theorem sm_action {a b r : ℕ} (s : Fin r) (uv : Fin 2 → Fin a × Fin b) (p : Vars a b r → ℂ) :
    Function.Injective (((sm s uv).map (eval p)).mulVec) ↔ Detect (XY p) (YY p) s uv := by
  classical
  let M := (sm s uv).map (eval p)
  have pr (H : Fin a × Fin b → ℂ) (t : Fin r) :
      M.mulVec H (.inl t)=∑ ij : Fin a × Fin b,(XY p t ij.1*YY p t ij.2)*H ij := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply]
  have rows (H : Fin a × Fin b → ℂ) (i : Fin a) :
      M.mulVec H (.inr (.inl i))=∑ j,YY p s j*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have cols (H : Fin a × Fin b → ℂ) (j : Fin b) :
      M.mulVec H (.inr (.inr (.inl j)))=∑ i,XY p s i*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have pin (H : Fin a × Fin b → ℂ) (c : Fin 2) :
      M.mulVec H (.inr (.inr (.inr c)))=H (uv c) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,apply_ite,ite_mul,Finset.sum_ite_eq']
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro detect H normal readout
    apply detect
    funext row
    rcases row with t|i|j|c
    · exact (pr H t).trans (normal.1 t)
    · exact (rows H i).trans (normal.2.1 i)
    · exact (cols H j).trans (normal.2.2 j)
    · exact (pin H c).trans (readout c)
  · intro detect H eq
    exact detect H ⟨fun t => (pr H t).symm.trans (congrFun eq _),
      fun i => (rows H i).symm.trans (congrFun eq _),
      fun j => (cols H j).symm.trans (congrFun eq _)⟩ (fun c => (pin H c).symm.trans (congrFun eq _))

private noncomputable def tm {a b r : ℕ} (e : Fin 3 ↪ Fin r) :
    Matrix (Fin b) (Fin 3) (MvPolynomial (Vars a b r) ℂ) := fun j i => X (e i,.inr j)

private theorem tm_action {a b r : ℕ} (e : Fin 3 ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((tm e).map (eval p)).mulVec) ↔ LinearIndependent ℂ (fun i => YY p (e i)) := by
  classical
  let M := (tm e).map (eval p)
  have action (u : Fin 3 → ℂ) : M.mulVec u=∑ i,u i • YY p (e i) := by
    funext j
    simp [M,tm,Matrix.map_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot',Fintype.linearIndependent_iff]
  constructor
  · intro ker u h i
    exact congrFun (ker u ((action u).trans h)) i
  · intro independent u zero
    exact funext fun i => independent u ((action u).symm.trans zero) i

private theorem tm_realized {a b r : ℕ} (hb : 3≤b) (e : Fin 3 ↪ Fin r) :
    ∃ p : Vars a b r → ℂ, Function.Injective (((tm e).map (eval p)).mulVec) := by
  classical
  let axis : Fin 3 ↪ Fin b := Fin.castLEEmb hb
  let w (s : Fin r) (j : Fin b) : ℂ := if ∃ i, e i=s ∧ axis i=j then 1 else 0
  let p (z : Vars a b r) : ℂ := z.2.elim (fun _ => 0) (w z.1)
  have atMark (j i : Fin 3) : YY p (e i) (axis j)=if i=j then 1 else 0 := by
    change w (e i) (axis j) = _
    simp [w]
  refine ⟨p,(tm_action e p).mpr ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro u zero j
  have eq := congrFun zero (axis j)
  simpa [Finset.sum_apply,atMark,mul_ite,Finset.sum_ite_eq'] using eq

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open MvPolynomial

/-- A single complex specialization enforces all ordered direct batches,
the two coordinates detecting the shared normal, and independence of
every ordered triple of second-factor vectors. -/
theorem common_at_coordinates {a b r k : ℕ} (hb : 3≤b) (s : Fin r) (uv : Fin 2 → Fin a × Fin b)
    (first : Fin k ↪ Fin r) (one : ∃ x y, Direct (a:=a) (b:=b) x y first)
    (pin : ∃ x y, Detect x y s uv) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r,Direct x y e) ∧ Detect x y s uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) := by
  classical
  let G := (Fin k ↪ Fin r) ⊕ (Unit ⊕ (Fin 3 ↪ Fin r))
  let U : G → Type := Sum.elim (fun _ => DR a b r k) (Sum.elim (fun _ => SR a b r) (fun _ => Fin b))
  let W : G → Type := Sum.elim (fun _ => DC a b k) (Sum.elim (fun _ => Fin a × Fin b) (fun _ => Fin 3))
  let _ (g : G) : Fintype (U g) := by rcases g with e|u|e <;> dsimp only [U,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let _ (g : G) : Fintype (W g) := by rcases g with e|u|e <;> dsimp only [W,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let M (g : G) : Matrix (U g) (W g) (MvPolynomial (Vars a b r) ℂ) := by
    rcases g with e|u|e
    · exact dm e
    · exact sm s uv
    · exact tm e
  have all (g : G) : ∃ p : Vars a b r → ℂ, Function.Injective (((M g).map (eval p)).mulVec) := by
    rcases g with e|u|e
    · obtain ⟨x₀,y₀,direct⟩ := one
      obtain ⟨σ,hσ⟩ := LastSliceBatch.permutation_of_markings e first
      let p (z : Vars a b r) : ℂ := z.2.elim (x₀ (σ z.1)) (y₀ (σ z.1))
      refine ⟨p,(dm_action e p).mpr ?_⟩
      intro F normals
      apply direct F
      intro i
      refine ⟨fun t => ?_,?_,?_⟩
      · obtain ⟨v,rfl⟩ := σ.surjective t
        exact (normals i).1 v
      · simpa only [YY,p,Sum.elim_inr,hσ] using (normals i).2.1
      · simpa only [XY,p,Sum.elim_inl,hσ] using (normals i).2.2
    · obtain ⟨x,y,detect⟩ := pin
      let p (z : Vars a b r) : ℂ := z.2.elim (x z.1) (y z.1)
      exact ⟨p,(sm_action s uv p).mpr detect⟩
    · exact tm_realized hb e
  obtain ⟨p,allgood⟩ := LastSliceBatch.common_injective (U:=U) (W:=W) M all
  exact ⟨XY p,YY p,fun e => (dm_action e p).mp (allgood (.inl e)),
    (sm_action s uv p).mp (allgood (.inr (.inl ()))),
    fun e => (tm_action e p).mp (allgood (.inr (.inr e)))⟩

/-- On the two-normal level every single ordinary specimen gives common
old sampling data for the paired row construction, at any shared point. -/
theorem common_preparation {a b r k : ℕ} (ha : 0<a) (hb : 3≤b) (level : r+1=(a-1)*(b-1))
    (s : Fin r) (first : Fin k ↪ Fin r) (one : ∃ x y, Direct (a:=a) (b:=b) x y first) :
    ∃ uv : Fin 2 → Fin a × Fin b, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r, Direct x y e) ∧ Detect x y s uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ,a=u+1 := ⟨a-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℕ,b=v+1 := ⟨b-1,by omega⟩
  obtain ⟨uv,x,y,detect⟩ := grid_shared_specimen s (by simpa only [Nat.add_sub_cancel] using level)
  exact ⟨uv,common_at_coordinates hb s uv first one ⟨x,y,detect⟩⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

private theorem normal_zero {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) :
    Normal x y s 0 := by simp [Normal]

private theorem normal_add {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F G : Fin a × Fin b → ℂ} (f : Normal x y s F) (g : Normal x y s G) : Normal x y s (F+G) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.1,g.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.1,g.2.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.2,g.2.2,zero_add]

private theorem normal_smul {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F : Fin a × Fin b → ℂ} (z : ℂ) (f : Normal x y s F) : Normal x y s (z • F) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.2,mul_zero]

/-- The old paired relations as an actual finite-dimensional linear subspace.
A member assigns one normal matrix to each marked point. Both exclusive
batch sums equal the negative of its assigned shared matrix. -/
def pairedSpace {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (m : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) :
    Submodule ℂ ((Fin k ⊕ (Fin k ⊕ Unit)) → Fin a × Fin b → ℂ) where
  carrier := {F | (∀ t, Normal x y (m t) (F t)) ∧
    (∑ i : Fin k,F (.inl i))+F (.inr (.inr ()))=0 ∧
    (∑ i : Fin k,F (.inr (.inl i)))+F (.inr (.inr ()))=0}
  zero_mem' := ⟨fun t => normal_zero x y (m t),by simp,by simp⟩
  add_mem' := by
    intro F G f g
    refine ⟨fun t => normal_add (f.1 t) (g.1 t),?_,?_⟩
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      rw [add_add_add_comm,f.2.1,g.2.1,zero_add]
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      rw [add_add_add_comm,f.2.2,g.2.2,zero_add]
  smul_mem' := by
    intro z F f
    refine ⟨fun t => normal_smul z (f.1 t),?_,?_⟩
    · simp only [Pi.smul_apply,← Finset.smul_sum,← smul_add,f.2.1,smul_zero]
    · simp only [Pi.smul_apply,← Finset.smul_sum,← smul_add,f.2.2,smul_zero]

/-- The simultaneously prepared old data, with disjoint exclusive mark sets,
one additional shared mark, and an explicit relation submodule of rank ≤2. -/
theorem exists_prepared_marking {a b r k : ℕ} (ha : 0<a) (hb : 3≤b) (level : r+1=(a-1)*(b-1))
    (room : 2*k+1≤r)
    (one : ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin k → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ m : (Fin k ⊕ (Fin k ⊕ Unit)) ↪ Fin r, ∃ uv : Fin 2 → Fin a × Fin b,
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r, Direct x y e) ∧ Detect x y (m (.inr (.inr ()))) uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) ∧
      Module.finrank ℂ (pairedSpace x y m)≤2 ∧
      (∀ d : pairedSpace x y m, (∀ i : Fin k,d.val (.inl i)=0) → d=0) ∧
      (∀ d : pairedSpace x y m, (∀ i : Fin k,d.val (.inr (.inl i))=0) → d=0) := by
  classical
  obtain ⟨first,x₀,y₀,specimen⟩ := one
  have direct : Direct x₀ y₀ first := fun H normals =>
    specimen H (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  have size : Fintype.card (Fin k ⊕ (Fin k ⊕ Unit)) ≤ Fintype.card (Fin r) := by simp; omega
  obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨uv,x,y,all,shared,triples⟩ := common_preparation ha hb level (m (.inr (.inr ()))) first ⟨x₀,y₀,direct⟩
  let eA : Fin k ↪ Fin r := Function.Embedding.inl.trans m
  let eB : Fin k ↪ Fin r := (Function.Embedding.inl.trans Function.Embedding.inr).trans m
  exact ⟨m,uv,x,y,all,shared,triples,paired_relation_bounds x y m uv (all eA) (all eB) shared
    (pairedSpace x y m).subtype (Submodule.subtype_injective _) (fun d => d.property.1)
    (fun d => d.property.2.1) (fun d => d.property.2.2)⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- Adapt a basis of `ker h` to two prescribed dual coordinates. Only
the two distinguished basis vectors survive their respective evaluations. -/
theorem adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h A B : V →ₗ[K] K) (hh : h≠0) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : A zA=1) (ab : A zB=0) (ba : B zA=0) (bb : B zB=1) :
    ∃ β : Module.Basis (Fin (Module.finrank K V-1)) K h.ker,
    ∃ jA jB : Fin (Module.finrank K V-1), jA≠jB ∧ (β jA : V)=zA ∧ (β jB : V)=zB ∧
      (∀ j,A (β j : V)=if j=jA then 1 else 0) ∧ (∀ j,B (β j : V)=if j=jB then 1 else 0) := by
  classical
  let za : h.ker := ⟨zA,hzA⟩
  let zb : h.ker := ⟨zB,hzB⟩
  let l := A.comp h.ker.subtype
  let b := B.comp h.ker.subtype
  have la : l za=1 := aa
  have bz : b za=0 := ba
  have ln : l≠0 := fun e => zero_ne_one (by simpa only [e,LinearMap.zero_apply] using la)
  obtain ⟨γ,j₀,jpoint,jdual⟩ := CriticalLastSlice.TwoPlanes.tilted_adapted_basis l b ln zb ab bb
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight za +
    l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p=p.1 • za+(p.2 : h.ker) := rfl
  have first (p : K × l.ker) : l (lift p)=p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,la,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have second (p : K × l.ker) : b (lift p)=b (p.2 : h.ker) := by
    rw [act,map_add,map_smul,smul_eq_mul,bz,mul_zero,zero_add]
  have inject : Function.Injective lift := by
    intro p q eq
    have e := (first p).symm.trans ((congrArg l eq).trans (first q))
    refine Prod.ext e (Subtype.ext ?_)
    rw [act,act,e] at eq
    exact add_left_cancel eq
  have onto : Function.Surjective lift := by
    intro v
    have rem : v-l v • za∈l.ker := by rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,la,mul_one,sub_self]
    exact ⟨(l v,⟨_,rem⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inject,onto⟩
  let line := Module.Basis.singleton Unit K
  let base := (line.prod γ).map E
  let iA : Unit ⊕ Fin (Module.finrank K h.ker-1) := .inl ()
  let iB : Unit ⊕ Fin (Module.finrank K h.ker-1) := .inr j₀
  have atA : base iA=za := by
    rw [show base iA=lift ((line.prod γ) (.inl ())) from rfl,act]
    simp [line]
  have atB : base iB=zb := by
    rw [show base iB=lift ((line.prod γ) (.inr j₀)) from rfl,act]
    simpa only [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,zero_smul,zero_add] using jpoint
  have eA (j : Unit ⊕ Fin (Module.finrank K h.ker-1)) : l (base j)=if j=iA then 1 else 0 := by
    change l (lift ((line.prod γ) j))=_
    rw [first]
    rcases j with a | t <;> simp [line,iA]
  have eB (j : Unit ⊕ Fin (Module.finrank K h.ker-1)) : b (base j)=if j=iB then 1 else 0 := by
    change b (lift ((line.prod γ) j))=_
    rw [second]
    rcases j with a | t
    · simp [iB]
    · simpa [iB] using jdual t
  have dh := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  have dl := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  let ids : (Unit ⊕ Fin (Module.finrank K h.ker-1)) ≃ Fin (Module.finrank K V-1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]; omega)
  refine ⟨base.reindex ids,ids iA,ids iB,ids.injective.ne (by simp [iA,iB]),?_,?_,?_,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,atA]
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,atB]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (base i)=_
    simpa only [Equiv.apply_eq_iff_eq] using eA i
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change b (base i)=_
    simpa only [Equiv.apply_eq_iff_eq] using eB i

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

private theorem row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h lA lB g : V →ₗ[K] K) (β : Module.Basis J K h.ker) (y : V) (hy : h y≠0) (a b : K) :
    (g y=0 ∧ ∀ j,g (β j : V)= -(a*lA (β j : V)+b*lB (β j : V))) ↔
    g=(-a) • lA+(-b) • lB+((a*lA y+b*lB y)/h y) • h := by
  let e := a • lA+b • lB
  have neg : (-1 : K) • e=(-a) • lA+(-b) • lB := by
    ext v
    change -1*(a*lA v+b*lB v)= -a*lA v+ -b*lB v
    ring
  have ev (v : V) : e v=a*lA v+b*lB v := rfl
  simpa only [neg,ev,one_mul,neg_one_mul] using tilted_row_iff h e g β y hy 1

/-- The two marked additions prescribe the restriction of the last row
to `ker h`; normality at the old tag then fixes that row uniquely. -/
theorem normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h lA lB : V →ₗ[K] K)
    (β : Module.Basis J K h.ker) (jA jB : J) (ne : jA≠jB)
    (dualA : ∀ j,lA (β j : V)=if j=jA then 1 else 0) (dualB : ∀ j,lB (β j : V)=if j=jB then 1 else 0)
    (hy : h (y t)≠0) (uA uB : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
    (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ p,H p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0))
      (fun j => ((if j=jA then uA else if j=jB then uB else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (β j : V))
    let a := F uA (β jA : V)
    let b := F uB (β jB : V)
    ((∀ i,H (X i) (Y i)=0) ∧ (∀ p,H p (y t)=0) ∧ ∀ v,H (x t,0) v=0) ↔
      (∀ i,F (x i) (y i)=0) ∧ (∀ p,F p (y t)=0) ∧ (∀ v,F (x t) v=0) ∧
        g=(-a) • lA+(-b) • lB+((a*lA (y t)+b*lB (y t))/h (y t)) • h := by
  intro X Y a b
  have evaluated (j : J) : H (X (.inr j)) (Y (.inr j)) =
      (a*lA (β j : V)+b*lB (β j : V))+g (β j : V) := by
    by_cases ha : j=jA
    · subst j
      simp [X,Y,split,dualA,dualB,ne,a]
    · by_cases hb : j=jB
      · subst j
        simp [X,Y,split,dualA,dualB,ha,b]
      · simp [X,Y,split,dualA,dualB,ha,hb]
  have points (j : J) : H (X (.inr j)) (Y (.inr j))=0 ↔
      g (β j : V)= -(a*lA (β j : V)+b*lB (β j : V)) := by
    rw [evaluated]
    constructor <;> intro eq <;> linear_combination eq
  constructor
  · rintro ⟨all,left,right⟩
    refine ⟨fun i => by simpa [X,Y,split] using all (.inl i),
      fun p => by simpa [split] using left (p,0), fun v => by simpa [split] using right v,?_⟩
    apply (row_iff h lA lB g β (y t) hy a b).mp
    exact ⟨by simpa [split] using left (0,1),fun j => (points j).mp (all (.inr j))⟩
  · rintro ⟨old,left,right,row⟩
    obtain ⟨atY,atB⟩ := (row_iff h lA lB g β (y t) hy a b).mpr row
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa [X,Y,split] using old i
      · exact (points j).mpr (atB j)
    · intro p
      simp [split,left,atY]
    · intro v
      simp [split,right]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

/-- On each old linear relation, the only contribution from the last row
is its divided-evaluation scalar times `h`. -/
theorem weighted_row_sum {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (h lA lB : V →ₗ[K] K) (uA uB : U) (zA zB : V) (y : T → V)
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (rows : ∀ t,g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
      ((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)) • h)
    (old : (∑ t,w t • F t)=0) :
    (∑ t,w t • g t) = (∑ t,w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t))) • h := by
  have cancels (u : U) (z : V) : (∑ t,w t*F t u z)=0 := by
    have eq := LinearMap.congr_fun (LinearMap.congr_fun old u) z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using eq
  calc
    _ = ∑ t, ((-(w t*F t uA zA)) • lA+(-(w t*F t uB zB)) • lB+
          (w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t))) • h) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [rows t,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_neg,mul_neg]
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.sum_smul,Finset.sum_neg_distrib,cancels,neg_zero,zero_smul,zero_add]

/-- A relation on the enlarged forms is equivalent to the old relation
and one scalar cut with the same weights. -/
theorem relation_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (uA uB : U) (zA zB : V) (y : T → V)
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ t p,H t p=F t p.1+p.2 • g t)
    (rows : ∀ t,g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
      ((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)) • h) :
    (∑ t,w t • H t)=0 ↔ (∑ t,w t • F t)=0 ∧
      (∑ t,w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)))=0 := by
  apply (tilted_sum_forms H F g w split).trans
  constructor
  · rintro ⟨old,last⟩
    rw [weighted_row_sum h lA lB uA uB zA zB y F g w rows old] at last
    exact ⟨old,(smul_eq_zero.mp last).resolve_right hh⟩
  · rintro ⟨old,cut⟩
    exact ⟨old,(weighted_row_sum h lA lB uA uB zA zB y F g w rows old).trans (by rw [cut,zero_smul])⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

/-- Add exactly `dim V−1` samples. The old labels and both weighted
relations are preserved, and the two prescribed scalar cuts detect the
entire enlarged compatible normal family. -/
theorem paired_lift {K U V I T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (x : I → U) (y : I → V) (mark : T → I) (w : Fin 2 → T → K)
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (hy : ∀ t,h (y (mark t))≠0)
    (uA uB : U) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : lA zA=1) (ab : lA zB=0) (ba : lB zA=0) (bb : lB zB=1)
    (detect : ∀ F : T → U →ₗ[K] (V →ₗ[K] K), (∀ t i,F t (x i) (y i)=0) →
      (∀ t p,F t p (y (mark t))=0) → (∀ t v,F t (x (mark t)) v=0) →
      (∀ c,(∑ t,w c t • F t)=0) → (∀ c,(∑ t,w c t*((F t uA zA*lA (y (mark t))+
        F t uB zB*lB (y (mark t)))/h (y (mark t))))=0) → F=0) :
    ∃ X : I ⊕ Fin (Module.finrank K V-1) → U × K, ∃ Y : I ⊕ Fin (Module.finrank K V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ H : T → (U × K) →ₗ[K] (V →ₗ[K] K), (∀ t i,H t (X i) (Y i)=0) →
        (∀ t p,H t p (Y (.inl (mark t)))=0) → (∀ t v,H t (X (.inl (mark t))) v=0) →
        (∀ c,(∑ t,w c t • H t)=0) → H=0 := by
  classical
  obtain ⟨β,jA,jB,ne,atA,atB,dualA,dualB⟩ := adapted_basis h lA lB hh zA zB hzA hzB aa ab ba bb
  let J := Fin (Module.finrank K V-1)
  let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0))
    (fun j => ((if j=jA then uA else if j=jB then uB else 0),1))
  let Y : I ⊕ J → V := Sum.elim y (fun j => (β j : V))
  refine ⟨X,Y,fun i => rfl,fun i => rfl,?_⟩
  intro H samples left right relations
  let F (t : T) := (H t).comp (LinearMap.inl K U K)
  let g (t : T) := H t (0,1)
  have split (t : T) (p : U × K) : H t p=F t p.1+p.2 • g t := tilted_form_decompose (H t) p.1 p.2
  have facts (t : T) : (∀ i,F t (x i) (y i)=0) ∧ (∀ p,F t p (y (mark t))=0) ∧
      (∀ v,F t (x (mark t)) v=0) ∧ g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
        ((F t uA zA*lA (y (mark t))+F t uB zB*lB (y (mark t)))/h (y (mark t))) • h := by
    have normal := (normal_iff x y (mark t) h lA lB β jA jB ne dualA dualB (hy t) uA uB
      (F t) (g t) (H t) (split t)).mp ⟨samples t,left t,right t⟩
    simpa only [atA,atB] using normal
  have conditions (c : Fin 2) := (relation_iff h lA lB hh uA uB zA zB (fun t => y (mark t)) F g (w c) H
    split (fun t => (facts t).2.2.2)).mp (relations c)
  have old := detect F (fun t => (facts t).1) (fun t => (facts t).2.1) (fun t => (facts t).2.2.1)
    (fun c => (conditions c).1) (fun c => (conditions c).2)
  have bottom (t : T) : g t=0 := by
    rw [(facts t).2.2.2,old]
    simp
  funext t
  apply LinearMap.ext
  intro p
  rw [split,old,bottom]
  simp

/-- A parametrization of the old compatible relations is sufficient. The
two scalar cuts need only detect its parameters. -/
theorem paired_lift_of_family {K U V I T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T] [AddCommGroup D] [Module K D]
    (x : I → U) (y : I → V) (mark : T → I) (w : Fin 2 → T → K)
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K)))
    (complete : ∀ G : T → U →ₗ[K] (V →ₗ[K] K), (∀ t i,G t (x i) (y i)=0) →
      (∀ t p,G t p (y (mark t))=0) → (∀ t v,G t (x (mark t)) v=0) →
      (∀ c,(∑ t,w c t • G t)=0) → ∃ d,F d=G)
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (hy : ∀ t,h (y (mark t))≠0)
    (uA uB : U) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : lA zA=1) (ab : lA zB=0) (ba : lB zA=0) (bb : lB zB=1)
    (detect : ∀ d : D, (∀ c,(∑ t,w c t*((F d t uA zA*lA (y (mark t))+
      F d t uB zB*lB (y (mark t)))/h (y (mark t))))=0) → d=0) :
    ∃ X : I ⊕ Fin (Module.finrank K V-1) → U × K, ∃ Y : I ⊕ Fin (Module.finrank K V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ H : T → (U × K) →ₗ[K] (V →ₗ[K] K), (∀ t i,H t (X i) (Y i)=0) →
        (∀ t p,H t p (Y (.inl (mark t)))=0) → (∀ t v,H t (X (.inl (mark t))) v=0) →
        (∀ c,(∑ t,w c t • H t)=0) → H=0 := by
  apply paired_lift x y mark w h lA lB hh hy uA uB zA zB hzA hzB aa ab ba bb
  intro G samples left right relations cuts
  obtain ⟨d,rfl⟩ := complete G samples left right relations
  rw [detect d cuts,map_zero]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

private theorem onto_of_dual_hit {D : Type*} [AddCommGroup D] [Module ℂ D]
    (f : D →ₗ[ℂ] ℂ) {x : D} (hx : f x≠0) : Function.Surjective f := by
  intro y
  refine ⟨(y/f x) • x,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

/-- Two separately detecting families on a space of dimension at most two
have a jointly detecting pair with one member from each family. -/
theorem choose_two_functionals {D A B : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [Nonempty A] [Nonempty B] (dimension : Module.finrank ℂ D≤2)
    (left : A → D →ₗ[ℂ] ℂ) (right : B → D →ₗ[ℂ] ℂ)
    (hl : ∀ d : D,(∀ a,left a d=0) → d=0) (hr : ∀ d : D,(∀ b,right b d=0) → d=0) :
    ∃ a b,∀ d : D,left a d=0 → right b d=0 → d=0 := by
  classical
  by_cases trivial : ∀ d : D,d=0
  · exact ⟨Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty B›,fun d _ _ => trivial d⟩
  push Not at trivial
  obtain ⟨v,hv⟩ := trivial
  obtain ⟨a,ha⟩ : ∃ a,left a v≠0 := by by_contra! bad; exact hv (hl _ bad)
  let N := (left a).ker
  have dimN : Module.finrank ℂ N≤1 := by
    have e := (left a).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto_of_dual_hit _ ha),finrank_top,Module.finrank_self] at e
    change Module.finrank ℂ (left a).ker≤1
    omega
  by_cases all : ∀ x : N,x=0
  · refine ⟨a,Classical.choice ‹Nonempty B›,?_⟩
    intro d ed _
    exact congrArg Subtype.val (all ⟨d,ed⟩)
  push Not at all
  obtain ⟨w,hw⟩ := all
  have nonzero : (w:D)≠0 := fun eq => hw (Subtype.ext eq)
  obtain ⟨b,hb⟩ : ∃ b,right b (w:D)≠0 := by by_contra! bad; exact nonzero (hr _ bad)
  let g := (right b).domRestrict N
  have inj : Function.Injective g := by
    have hit : g w≠0 := hb
    have e := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto_of_dual_hit g hit),finrank_top,Module.finrank_self] at e
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨a,b,?_⟩
  intro d da db
  have eq : (⟨d,da⟩:N)=0 := inj (by rw [map_zero]; exact db)
  exact congrArg Subtype.val eq

/-- Move one test vector off finitely many proper subspaces while preserving
separation together with a fixed scalar functional. -/
theorem avoid_preserving_pair {D V I : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Finite I] (avoid : I→Submodule ℂ V)
    (proper : ∀ i,avoid i≠⊤) (E : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (l : D →ₗ[ℂ] ℂ) (x₀ : V)
    (separates : ∀ d,E x₀ d=0 → l d=0 → d=0) :
    ∃ x : V,(∀ i,x∉avoid i) ∧ ∀ d,E x d=0 → l d=0 → d=0 := by
  classical
  by_cases alone : ∀ d,l d=0 → d=0
  · obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid proper
    exact ⟨x,hx,fun d _ h => alone d h⟩
  push Not at alone
  obtain ⟨v,lv,hv⟩ := alone
  let m := E.flip v
  have nz : m x₀≠0 := fun eq => hv (separates v eq lv)
  have pk : m.ker≠⊤ := by
    intro h
    have mem : x₀∈m.ker := h ▸ Submodule.mem_top
    exact nz (LinearMap.mem_ker.mp mem)
  let family : Option I → Submodule ℂ V := Option.elim' m.ker avoid
  have pf (i : Option I) : family i≠⊤ := by cases i with
    | none => exact pk
    | some i => exact proper i
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top family pf
  have good : E x v≠0 := hx none
  refine ⟨x,fun i => hx (some i),?_⟩
  intro d ed ld
  let z := (E x₀ v) • d - (E x₀ d) • v
  have e₀ : E x₀ z=0 := by simp only [z,map_sub,map_smul,smul_eq_mul]; ring
  have l₀ : l z=0 := by simp [z,ld,lv]
  have relation := congrArg (E x) (separates z e₀ l₀)
  have van : E x₀ d*E x v=0 := by
    simpa only [z,map_sub,map_smul,smul_eq_mul,ed,mul_zero,zero_sub,map_zero,neg_eq_zero] using relation
  exact separates d ((mul_eq_zero.mp van).resolve_right good) ld

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- The two scalar tests may be made jointly separating while enlarging
each of the finitely many independent triples to an independent five-tuple. -/
theorem choose_transverse_vectors {D V I : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Finite I] (dimension : 5≤Module.finrank ℂ V)
    (triples : I → Fin 3 → V) (ind : ∀ i,LinearIndependent ℂ (triples i))
    (E F : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (u₀ v₀ : V)
    (separates : ∀ d,E u₀ d=0 → F v₀ d=0 → d=0) :
    ∃ u v : V,(∀ d,E u d=0 → F v d=0 → d=0) ∧
      ∀ i,LinearIndependent ℂ (Fin.cons v (Fin.cons u (triples i))) := by
  classical
  let P (i : I) := Submodule.span ℂ (Set.range (triples i))
  have proper (i : I) : P i≠⊤ := by
    intro eq
    have h := finrank_le_of_span_eq_top eq
    change Module.finrank ℂ V≤Fintype.card (Fin 3) at h
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨u,avoid,first⟩ := avoid_preserving_pair P proper E (F v₀) u₀ separates
  let Q (i : I) := Submodule.span ℂ (Set.range (Fin.cons u (triples i)))
  have ok (i : I) : Q i≠⊤ := by
    intro eq
    have h := finrank_le_of_span_eq_top eq
    change Module.finrank ℂ V≤Fintype.card (Fin 4) at h
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨v,skip,second⟩ := avoid_preserving_pair Q ok F (E u) v₀ (fun d b a => first d a b)
  exact ⟨u,v,fun d a b => second d b a,fun i => ((ind i).finCons (avoid i)).finCons (skip i)⟩

/-- Interpolate any scalar values on an independent finite family by a
linear functional on the entire ambient space. -/
theorem dual_interpolates {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I→V) (ind : LinearIndependent ℂ v) (value : I→ℂ) :
    ∃ phi : V →ₗ[ℂ] ℂ,∀ i,phi (v i)=value i := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let basis := Module.Basis.span ind
  let psi := basis.constr ℂ value
  obtain ⟨phi,extend⟩ := psi.exists_extend
  refine ⟨phi,?_⟩
  intro i
  have point : ((basis i:W):V)=v i := congrArg Subtype.val (Module.Basis.span_apply ind i)
  calc
    _ = (phi.comp W.subtype) (basis i) := by rw [LinearMap.comp_apply]; exact congrArg phi point.symm
    _ = psi (basis i) := congrArg (fun f : W →ₗ[ℂ] ℂ => f (basis i)) extend
    _ = _ := basis.constr_basis ℂ value i

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- Prescribed values on the four selected vectors, with a simultaneous
nonzero value on every other mark for the first deformation covector. -/
theorem conditioning_forms {V I : Type*} [AddCommGroup V] [Module ℂ V] [Finite I]
    (p q zA zB : V) (other : I→V) (first : I)
    (ind : ∀ i,LinearIndependent ℂ (Fin.cons zB (Fin.cons zA ![p,q,other i]))) :
    ∃ h₀ h₁ ellA ellB : V →ₗ[ℂ] ℂ,
      (h₀ zA=0 ∧ h₀ zB=0 ∧ h₀ p=0 ∧ h₀ q=0 ∧ ∀ i,h₀ (other i)≠0) ∧
      (h₁ zA=0 ∧ h₁ zB=0 ∧ h₁ p=1 ∧ h₁ q=1) ∧
      (ellA zA=1 ∧ ellA zB=0 ∧ ellA p=1 ∧ ellA q=0) ∧
      (ellB zA=0 ∧ ellB zB=1 ∧ ellB p=0 ∧ ellB q=1) := by
  classical
  let dual := Module.Dual.eval ℂ V
  let Z := ((dual zA).ker ⊓ (dual zB).ker) ⊓ ((dual p).ker ⊓ (dual q).ker)
  have avoid (i : I) : ∃ f∈Z,dual (other i) f≠0 := by
    obtain ⟨f,vals⟩ := dual_interpolates _ (ind i) (![0,0,0,0,1] : Fin 5→ℂ)
    refine ⟨f,⟨⟨vals 1,vals 0⟩,⟨vals 2,vals 3⟩⟩,?_⟩
    change f (other i)≠0
    rw [show f (other i)=1 from vals 4]
    exact one_ne_zero
  obtain ⟨h₀,van,nonzero⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists Z
    (fun i => dual (other i)) avoid
  obtain ⟨h₁,hval⟩ := dual_interpolates _ (ind first) (![0,0,1,1,0] : Fin 5→ℂ)
  obtain ⟨ellA,aval⟩ := dual_interpolates _ (ind first) (![0,1,1,0,0] : Fin 5→ℂ)
  obtain ⟨ellB,bval⟩ := dual_interpolates _ (ind first) (![1,0,0,1,0] : Fin 5→ℂ)
  exact ⟨h₀,h₁,ellA,ellB,⟨van.1.1,van.1.2,van.2.1,van.2.2,nonzero⟩,
    ⟨hval 1,hval 0,hval 2,hval 3⟩,⟨aval 1,aval 0,aval 2,aval 3⟩,
    ⟨bval 1,bval 0,bval 2,bval 3⟩⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open Filter Topology

/-- The two simple poles control the leading linear map. If their combined
residue is injective, some common nonzero complex displacement preserves
injectivity while avoiding every denominator. -/
theorem exists_two_pole_injective {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (β : Fin 2 → T → ℂ) (N : T → D →ₗ[ℂ] ℂ)
    (p q : T) (pq : p ≠ q) (a b : T → ℂ)
    (ap : a p = 0) (aq : a q = 0) (bp : b p = 1) (bq : b q = 1)
    (away : ∀ t, t≠p → t≠q → a t≠0)
    (indep : Function.Injective (fun w : D => fun i : Fin 2 =>
      β i p*N p w + β i q*N q w)) :
    ∃ ε : ℂ, ε≠0 ∧ (∀ t, a t+ε*b t≠0) ∧
      ∀ w : D, (∀ i : Fin 2, (∑ t, β i t*(N t w/(a t+ε*b t)))=0) → w=0 := by
  classical
  let E := Fin (Module.finrank ℂ D) → ℂ
  let e : D ≃ₗ[ℂ] E := (Module.finBasis ℂ D).equivFun
  let L (t : T) : E →L[ℂ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi (fun i : Fin 2 => β i t • ((N t).comp e.symm.toLinearMap)))
  let c (t : T) (z : ℂ) : ℂ := if t=p ∨ t=q then 1 else z/(a t+z*b t)
  let G (z : ℂ) : E →L[ℂ] (Fin 2 → ℂ) := ∑ t, c t z • L t
  have read (z : ℂ) (u : E) (i : Fin 2) :
      G z u i = ∑ t, c t z * (β i t * N t (e.symm u)) := by
    simp only [G,sum_apply,Finset.sum_apply,smul_apply,
      Pi.smul_apply,smul_eq_mul]
    rfl
  have at_zero (t : T) : c t 0 = (if t=p then 1 else 0)+(if t=q then 1 else 0) := by
    by_cases h : t=p
    · subst t
      simp [c,pq]
    · by_cases h' : t=q
      · subst t
        simp [c,pq.symm]
      · simp [c,h,h']
  have read_zero (u : E) (i : Fin 2) :
      G 0 u i = β i p*N p (e.symm u) + β i q*N q (e.symm u) := by
    rw [read]
    simp_rw [at_zero,add_mul,ite_mul,zero_mul,one_mul,Finset.sum_add_distrib]
    simp
  have inject_zero : Function.Injective (G 0) := by
    intro x y eq
    apply e.symm.injective
    apply indep
    funext i
    exact (read_zero x i).symm.trans ((congrFun eq i).trans (read_zero y i))
  have continuous_weight (t : T) : ContinuousAt (c t) 0 := by
    by_cases h : t=p ∨ t=q
    · simpa only [c,if_pos h] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (1:ℂ)) 0)
    · have h₀ := away t (fun x => h (.inl x)) (fun x => h (.inr x))
      simp only [c,if_neg h]
      apply ContinuousAt.div continuousAt_id
      · fun_prop
      · simpa using h₀
  have cont : ContinuousAt G 0 := by
    have partial_sum (U : Finset T) : ContinuousAt (fun z => ∑ t ∈ U, c t z • L t) 0 := by
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : E →L[ℂ] (Fin 2 → ℂ))) 0)
      | insert t U ht ih =>
        simp only [Finset.sum_insert ht]
        exact ((continuous_weight t).smul continuousAt_const).add ih
    exact partial_sum Finset.univ
  have opened : ∀ᶠ z : ℂ in 𝓝 0, Function.Injective (G z) :=
    cont.tendsto.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem inject_zero)
  have near_ne : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have near_den (t : T) : ∀ᶠ z : ℂ in 𝓝[≠] 0, a t+z*b t ≠ 0 := by
    by_cases pin : t=p
    · subst t
      simpa only [ap,bp,mul_one,zero_add] using near_ne
    by_cases qin : t=q
    · subst t
      simpa only [aq,bq,mul_one,zero_add] using near_ne
    have hc : ContinuousAt (fun z : ℂ => a t+z*b t) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using away t pin qin)).filter_mono nhdsWithin_le_nhds
  have all_den : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ t, a t+z*b t ≠ 0 := eventually_all.mpr near_den
  obtain ⟨ε,nonzero,den,good⟩ :=
    (near_ne.and (all_den.and (opened.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ε,nonzero,den,?_⟩
  have ratio (t : T) : c t ε = ε/(a t+ε*b t) := by
    by_cases pin : t=p
    · subst t
      simp [c,ap,bp,nonzero]
    by_cases qin : t=q
    · subst t
      simp [c,aq,bq,nonzero]
    simp [c,pin,qin]
  intro w zero
  have kill : G ε (e w)=0 := by
    funext i
    rw [read]
    simp only [e.symm_apply_apply,ratio]
    calc
      _ = ε * ∑ t, β i t*(N t w/(a t+ε*b t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [zero,mul_zero]
  apply e.injective
  rw [map_zero]
  apply good
  simpa only [map_zero] using kill

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- A residue matrix normalized to the two coordinate tests is injective
exactly when the two original pole forms have no common nonzero vector. -/
theorem exists_normalized_two_poles {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (β : Fin 2 → T → ℂ) (N : T → D →ₗ[ℂ] ℂ)
    (p q : T) (pq : p ≠ q) (a b : T → ℂ)
    (ap : a p = 0) (aq : a q = 0) (bp : b p = 1) (bq : b q = 1)
    (away : ∀ t, t≠p → t≠q → a t≠0)
    (pp : β 0 p=1) (pq₀ : β 0 q=0) (qp : β 1 p=0) (qq : β 1 q=1)
    (separate : ∀ w : D, N p w=0 → N q w=0 → w=0) :
    ∃ ε : ℂ, ε≠0 ∧ (∀ t, a t+ε*b t≠0) ∧
      ∀ w : D, (∀ i : Fin 2, (∑ t, β i t*(N t w/(a t+ε*b t)))=0) → w=0 := by
  apply exists_two_pole_injective β N p q pq a b ap aq bp bq away
  intro x y equal
  apply sub_eq_zero.mp
  apply separate
  · have atP := congrFun equal 0
    simp only [pp,pq₀,one_mul,zero_mul,add_zero] at atP
    rw [map_sub,atP,sub_self]
  · have atQ := congrFun equal 1
    simp only [qp,qq,zero_mul,one_mul,zero_add] at atQ
    rw [map_sub,atQ,sub_self]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- For two individually detecting exclusive batches, two tilted scalar
rows still detect their joint defect. Their additional shared-row weights
are unrestricted. The two tilt vectors lie in the common kernel of h. -/
theorem two_pole_cut_weighted {D U V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0<k) (hd : Module.finrank ℂ D≤2) (hv : 5≤Module.finrank ℂ V) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    ∀ (y : T→V) (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))) (β : Fin 2→T→ℂ),
      (∀ e : Fin 3 ↪ T,LinearIndependent ℂ (fun i => y (e i))) →
      (∀ d : D,(∀ i : Fin k,F d (.inl i)=0) → d=0) →
      (∀ d : D,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) →
      (∀ i : Fin k,β 0 (.inl i)=1 ∧ β 1 (.inl i)=0) →
      (∀ i : Fin k,β 0 (.inr (.inl i))=0 ∧ β 1 (.inr (.inl i))=1) →
      ∃ uA uB : U,∃ zA zB : V,∃ h ellA ellB : V →ₗ[ℂ] ℂ,
        h zA=0 ∧ h zB=0 ∧ (∀ t,h (y t)≠0) ∧
        ellA zA=1 ∧ ellA zB=0 ∧ ellB zA=0 ∧ ellB zB=1 ∧
        ∀ d : D,(∀ i : Fin 2,(∑ t,β i t*((F d t uA zA*ellA (y t)+F d t uB zB*ellB (y t))/h (y t)))=0) → d=0 := by
  classical
  intro T y F β triples left right wl wr
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let probe (t : T) (x : U) : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ) := (((LinearMap.proj t).comp F).flip x).flip
  let A (x : Fin k × U × V) := probe (.inl x.1) x.2.1 x.2.2
  let B (x : Fin k × U × V) := probe (.inr (.inl x.1)) x.2.1 x.2.2
  have sa (d : D) (zero : ∀ x,A x d=0) : d=0 := by
    apply left d
    intro i
    exact LinearMap.ext (fun u => LinearMap.ext (fun v => zero (i,u,v)))
  have sb (d : D) (zero : ∀ x,B x d=0) : d=0 := by
    apply right d
    intro i
    exact LinearMap.ext (fun u => LinearMap.ext (fun v => zero (i,u,v)))
  obtain ⟨xa,xb,measured⟩ := choose_two_functionals hd A B sa sb
  let p : T := .inl xa.1
  let q : T := .inr (.inl xb.1)
  have pq : p≠q := by simp [p,q]
  let R := {s : T // s≠p ∧ s≠q}
  let other : R := ⟨.inr (.inr ()),by
    let tag : T→ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
    constructor
    · intro e; have invalid : (2:ℕ)=0 := congrArg tag e; omega
    · intro e; have invalid : (2:ℕ)=1 := congrArg tag e; omega⟩
  let tr (s : R) : Fin 3→V := ![y p,y q,y s.val]
  have independent (s : R) : LinearIndependent ℂ (tr s) := by
    let tag : Fin 3→T := ![p,q,s.val]
    have inj : Function.Injective tag := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [tag] at eq ⊢
      all_goals first | exact pq eq | exact pq eq.symm | exact s.property.1 eq |
        exact s.property.1 eq.symm | exact s.property.2 eq | exact s.property.2 eq.symm
    have lin := triples ⟨tag,inj⟩
    have agree : (fun i => y (tag i))=tr s := by funext i; fin_cases i <;> rfl
    exact agree ▸ lin
  obtain ⟨zA,zB,tests,flags⟩ := choose_transverse_vectors hv tr independent
    (probe p xa.2.1) (probe q xb.2.1) xa.2.2 xb.2.2 measured
  obtain ⟨h₀,h₁,ellA,ellB,⟨hA₀,hB₀,hp₀,hq₀,away⟩,⟨hA₁,hB₁,hp₁,hq₁⟩,
    ⟨azA,azB,ap,aq⟩,⟨bzA,bzB,bp,bq⟩⟩ :=
    conditioning_forms (y p) (y q) zA zB (fun s : R => y s.val) other flags
  let N (t : T) : D →ₗ[ℂ] ℂ := ellA (y t) • probe t xa.2.1 zA + ellB (y t) • probe t xb.2.1 zB
  have normP (d : D) : N p d=probe p xa.2.1 zA d := by simp [N,ap,bp]
  have normQ (d : D) : N q d=probe q xb.2.1 zB d := by simp [N,aq,bq]
  obtain ⟨ε,_,denom,cut⟩ := exists_normalized_two_poles β N p q pq
    (fun s => h₀ (y s)) (fun s => h₁ (y s)) hp₀ hq₀ hp₁ hq₁
    (fun t a b => away ⟨t,a,b⟩) (wl xa.1).1 (wr xb.1).1 (wl xa.1).2 (wr xb.1).2
    (fun d x z => tests d ((normP d).symm.trans x) ((normQ d).symm.trans z))
  let h := h₀+ε • h₁
  refine ⟨xa.2.1,xb.2.1,zA,zB,h,ellA,ellB,?_,?_,denom,azA,azB,bzA,bzB,?_⟩
  · simp [h,hA₀,hA₁]
  · simp [h,hB₀,hB₁]
  · intro d zero
    apply cut d
    intro i
    convert zero i using 1
    apply Finset.sum_congr rfl
    intro t _
    change β i t*((ellA (y t)*F d t xa.2.1 zA+ellB (y t)*F d t xb.2.1 zB)/h (y t))=_
    ring

/-- The ordinary paired sector has one row on each exclusive batch and
unit weight on the shared point in both rows. -/
theorem two_pole_cut {D U V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0<k) (hd : Module.finrank ℂ D≤2) (hv : 5≤Module.finrank ℂ V) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    ∀ (y : T→V) (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))),
      (∀ e : Fin 3 ↪ T,LinearIndependent ℂ (fun i => y (e i))) →
      (∀ d : D,(∀ i : Fin k,F d (.inl i)=0) → d=0) →
      (∀ d : D,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) →
      let β (i : Fin 2) (s : T) : ℂ := s.elim (fun _ => if i=0 then 1 else 0)
        (Sum.elim (fun _ => if i=1 then 1 else 0) (fun _ => 1))
      ∃ uA uB : U,∃ zA zB : V,∃ h ellA ellB : V →ₗ[ℂ] ℂ,
        h zA=0 ∧ h zB=0 ∧ (∀ t,h (y t)≠0) ∧
        ellA zA=1 ∧ ellA zB=0 ∧ ellB zA=0 ∧ ellB zB=1 ∧
        ∀ d : D,(∀ i : Fin 2,(∑ t,β i t*((F d t uA zA*ellA (y t)+F d t uB zB*ellB (y t))/h (y t)))=0) → d=0 := by
  intro T y F triples left right β
  apply two_pole_cut_weighted k hk hd hv y F β triples left right
  · intro i
    simp [β]
  · intro i
    simp [β]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- The canonical finite-coordinate matrix-to-bilinear equivalence, with
the unconjugated pairing used in the registered normal equations. -/
theorem bilinear_coordinates (a b : ℕ) :
    ∃ E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)),
      ∀ M u v, E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij := by
  let E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)) :=
    (LinearEquiv.curry ℂ ℂ (Fin a) (Fin b)).trans (Matrix.toLinearMap₂' ℂ)
  refine ⟨E,?_⟩
  intro M u v
  change Matrix.toLinearMap₂' ℂ (Matrix.of (fun i j => M (i,j))) u v=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [Matrix.of_apply,smul_eq_mul,mul_assoc]

theorem normal_iff_bilinear {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r)
    (E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)))
    (action : ∀ M u v,E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij) (M : Fin a × Fin b → ℂ) :
    Normal x y s M ↔ (∀ t,E M (x t) (y t)=0) ∧ (∀ u,E M u (y s)=0) ∧ ∀ v,E M (x s) v=0 := by
  have first (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ i,u i*(∑ j,v j*M (i,j)) := by
    rw [action,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have second (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ j,v j*(∑ i,u i*M (i,j)) := by
    rw [first]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  constructor
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).trans (outer t),?_,?_⟩
    · intro u
      simp only [first,left,mul_zero,Finset.sum_const_zero]
    · intro v
      simp only [second,right,mul_zero,Finset.sum_const_zero]
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).symm.trans (outer t),?_,?_⟩
    · intro i
      have eq := left (Pi.single i 1)
      rw [first] at eq
      simpa [Pi.single_apply,ite_mul] using eq
    · intro j
      have eq := right (Pi.single j 1)
      rw [second] at eq
      simpa [Pi.single_apply,ite_mul] using eq

/-- The two weight rows are the two exclusive sums, each together with
the distinguished shared mark. -/
theorem paired_sum_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (k : ℕ) (G : (Fin k ⊕ (Fin k ⊕ Unit)) → E) :
    let w (c : Fin 2) (t : Fin k ⊕ (Fin k ⊕ Unit)) : K := t.elim (fun _ => if c=0 then 1 else 0)
      (Sum.elim (fun _ => if c=1 then 1 else 0) (fun _ => 1))
    (∀ c,(∑ t,w c t • G t)=0) ↔
      (∑ i : Fin k,G (.inl i))+G (.inr (.inr ()))=0 ∧ (∑ i : Fin k,G (.inr (.inl i)))+G (.inr (.inr ()))=0 := by
  intro w
  have left : (∑ t,w 0 t • G t)=(∑ i : Fin k,G (.inl i))+G (.inr (.inr ())) := by simp [w,Fintype.sum_sum_type]
  have right : (∑ t,w 1 t • G t)=(∑ i : Fin k,G (.inr (.inl i)))+G (.inr (.inr ())) := by simp [w,Fintype.sum_sum_type]
  constructor
  · intro all
    exact ⟨left.symm.trans (all 0),right.symm.trans (all 1)⟩
  · rintro ⟨a,b⟩ c
    fin_cases c
    · exact left.trans a
    · exact right.trans b

/-- The concrete paired subspace is precisely the space of the curried
old compatible tuples. Zero at any tag is preserved in both directions. -/
theorem prepared_bilinear_family {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    let D := pairedSpace x y mark
    let w (c : Fin 2) (t : T) : ℂ := t.elim (fun _ => if c=0 then 1 else 0)
      (Sum.elim (fun _ => if c=1 then 1 else 0) (fun _ => 1))
    ∃ F : D →ₗ[ℂ] (T → (Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)), Function.Injective F ∧
      (∀ (d : D) t,F d t=0 ↔ d.val t=0) ∧
      ∀ G : T → (Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ), (∃ d,F d=G) ↔
        (∀ t i,G t (x i) (y i)=0) ∧ (∀ t u,G t u (y (mark t))=0) ∧ (∀ t v,G t (x (mark t)) v=0) ∧
        (∀ c,(∑ t,w c t • G t)=0) := by
  intro T D w
  obtain ⟨E,action⟩ := bilinear_coordinates a b
  let all := LinearEquiv.piCongrRight (fun _ : T => E)
  let F := all.toLinearMap.comp D.subtype
  have value (d : D) (t : T) : F d t=E (d.val t) := rfl
  have compatible (M : T → Fin a × Fin b → ℂ) : M∈D ↔
      (∀ t i,E (M t) (x i) (y i)=0) ∧ (∀ t u,E (M t) u (y (mark t))=0) ∧
      (∀ t v,E (M t) (x (mark t)) v=0) ∧ (∀ c,(∑ t,w c t • E (M t))=0) := by
    constructor
    · intro member
      have normals (t : T) := (normal_iff_bilinear x y (mark t) E action (M t)).mp (member.1 t)
      have raw := (paired_sum_iff (K:=ℂ) k M).mpr ⟨member.2.1,member.2.2⟩
      refine ⟨fun t => (normals t).1,fun t => (normals t).2.1,fun t => (normals t).2.2,?_⟩
      intro c
      have eq := congrArg E (raw c)
      simpa only [map_sum,map_smul,map_zero] using eq
    · rintro ⟨sample,left,right,relation⟩
      have weights (c : Fin 2) : (∑ t,w c t • M t)=0 := by
        apply E.injective
        simpa only [map_sum,map_smul,map_zero] using relation c
      have both := (paired_sum_iff (K:=ℂ) k M).mp weights
      exact ⟨fun t => (normal_iff_bilinear x y (mark t) E action (M t)).mpr ⟨sample t,left t,right t⟩,both⟩
  refine ⟨F,all.injective.comp (Submodule.subtype_injective _),?_,?_⟩
  · intro d t
    rw [value]
    exact ⟨fun eq => E.injective (eq.trans E.map_zero.symm),fun eq => by rw [eq,map_zero]⟩
  · intro G
    constructor
    · rintro ⟨d,rfl⟩
      exact (compatible d.val).mp d.property
    · intro conditions
      let M (t : T) := E.symm (G t)
      have read (t : T) : E (M t)=G t := E.apply_symm_apply _
      have belongs : M∈D := (compatible M).mpr (by simpa only [read] using conditions)
      exact ⟨⟨M,belongs⟩,funext read⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- A direct old `k`-mark specimen yields two direct relations sharing one
point after increasing the first dimension by one. Exactly `b-1` unmarked
samples are added. -/
theorem fin_paired_lift {a b r k : ℕ} (ha : 0<a) (hb : 5≤b) (hk : 0<k)
    (level : r+1=(a-1)*(b-1)) (room : 2*k+1≤r)
    (one : ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin k → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ mark : (Fin k ⊕ (Fin k ⊕ Unit)) ↪ Fin (r+(b-1)),
    ∃ x : Fin (r+(b-1)) → Fin (a+1) → ℂ, ∃ y : Fin (r+(b-1)) → Fin b → ℂ,
      ∀ M : (Fin k ⊕ (Fin k ⊕ Unit)) → Fin (a+1) × Fin b → ℂ, (∀ t,Normal x y (mark t) (M t)) →
        (∑ i : Fin k,M (.inl i))+M (.inr (.inr ()))=0 →
        (∑ i : Fin k,M (.inr (.inl i)))+M (.inr (.inr ()))=0 → M=0 := by
  classical
  let T := Fin k ⊕ (Fin k ⊕ Unit)
  let U := Fin a → ℂ
  let V := Fin b → ℂ
  obtain ⟨m,_,x,y,_,_,triples,dimension,oldA,oldB⟩ :=
    exists_prepared_marking ha (by omega : 3≤b) level room one
  let D := pairedSpace x y m
  let β (i : Fin 2) (s : T) : ℂ := s.elim (fun _ => if i=0 then 1 else 0)
    (Sum.elim (fun _ => if i=1 then 1 else 0) (fun _ => 1))
  obtain ⟨F,_,tag,complete⟩ := prepared_bilinear_family x y m
  have tested (e : Fin 3 ↪ T) : LinearIndependent ℂ (fun i => y (m (e i))) := triples (e.trans m)
  have testA (d : D) (h : ∀ i : Fin k,F d (.inl i)=0) : d=0 :=
    oldA d (fun i => (tag d (.inl i)).mp (h i))
  have testB (d : D) (h : ∀ i : Fin k,F d (.inr (.inl i))=0) : d=0 :=
    oldB d (fun i => (tag d (.inr (.inl i))).mp (h i))
  have rankV : Module.finrank ℂ V=b := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨uA,uB,zA,zB,h,lA,lB,hzA,hzB,hy,aa,ab,ba,bb,detect⟩ :=
    two_pole_cut (D:=D) (U:=U) (V:=V) k hk dimension (by rw [rankV]; exact hb)
      (fun t : T => y (m t)) F tested testA testB
  have hh : h≠0 := fun eq => hy (.inr (.inr ())) (by rw [eq]; rfl)
  obtain ⟨X,Y,_,_,kills⟩ := paired_lift_of_family x y (fun t : T => m t) β F
    (fun G sample left right weights => (complete G).mpr ⟨sample,left,right,weights⟩)
    h lA lB hh hy uA uB zA zB hzA hzB aa ab ba bb detect
  let S := Fin r ⊕ Fin (Module.finrank ℂ V-1)
  let ids : S ≃ Fin (r+(b-1)) := finSumFinEquiv.trans (finCongr (by rw [rankV]))
  have rankU : Module.finrank ℂ (U × ℂ)=a+1 := by
    simp only [U,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
  let coord := ((Module.finBasis ℂ (U × ℂ)).reindex (finCongr rankU)).equivFun
  let mark : T ↪ Fin (r+(b-1)) := (m.trans Function.Embedding.inl).trans ids.toEmbedding
  let xx (i : Fin (r+(b-1))) := coord (X (ids.symm i))
  let yy (i : Fin (r+(b-1))) := Y (ids.symm i)
  have back (t : T) : ids.symm (mark t)=Sum.inl (m t) := ids.symm_apply_apply _
  refine ⟨mark,xx,yy,?_⟩
  intro M normal left right
  obtain ⟨E,action⟩ := bilinear_coordinates (a+1) b
  let G (t : T) := (E (M t)).comp coord.toLinearMap
  have all (t : T) := (normal_iff_bilinear xx yy (mark t) E action (M t)).mp (normal t)
  have point (t : T) (i : S) : G t (X i) (Y i)=0 := by
    simpa only [G,xx,yy,LinearMap.comp_apply,LinearEquiv.coe_coe,ids.symm_apply_apply] using (all t).1 (ids i)
  have atY (t : T) (u : U × ℂ) : G t u (Y (.inl (m t)))=0 := by
    simpa only [G,yy,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using (all t).2.1 (coord u)
  have atX (t : T) (v : V) : G t (X (.inl (m t))) v=0 := by
    simpa only [G,xx,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using (all t).2.2 v
  have weights := (paired_sum_iff (K:=ℂ) k M).mpr ⟨left,right⟩
  have lifted (c : Fin 2) : (∑ t,β c t • G t)=0 := by
    have raw := congrArg E (weights c)
    have forms : (∑ t : T,β c t • E (M t))=0 := by simpa only [map_sum,map_smul,map_zero] using raw
    apply LinearMap.ext
    intro p
    have eq := LinearMap.congr_fun forms (coord p)
    simpa only [G,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.zero_apply] using eq
  have zero := kills G point atY atX lifted
  funext t
  change M t=0
  apply E.injective
  rw [map_zero]
  apply LinearMap.ext
  intro p
  have eq := congrArg (fun B : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => B t (coord.symm p)) zero
  simpa only [G,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,Pi.zero_apply,
    LinearMap.zero_apply] using eq

end CriticalDoubleTilt

namespace OddRectangle

open CriticalDoubleTilt

/-- Impose the same scalar relations at each matrix entry. This lets us
transpose the matrices without changing either group of marked samples. -/
def Marked (a b : ℕ) (T : Type) (P : (T → ℂ) → Prop) : Prop :=
  let r := (a-1)*(b-1)-1
  ∃ mark : T ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∀ F : T → Fin a × Fin b → ℂ,
      (∀ t, Normal x y (mark t) (F t)) →
      (∀ ij, P (fun t => F t ij)) → F = 0

theorem transpose {a b : ℕ} {T : Type} {P : (T → ℂ) → Prop}
    (w : Marked a b T P) : Marked b a T P := by
  unfold Marked
  rw [Nat.mul_comm (b-1) (a-1)]
  obtain ⟨m, x, y, detects⟩ := w
  refine ⟨m, y, x, ?_⟩
  intro F eqs rel
  let G (t : T) (p : Fin a × Fin b) := F t p.swap
  have normal (t : T) : Normal x y (m t) (G t) := by
    refine ⟨?_, (eqs t).2.2, (eqs t).2.1⟩
    intro s
    rw [← (eqs t).1 s]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ij => by
      change (x s ij.1 * y s ij.2) * F t ij.swap = (y s ij.2 * x s ij.1) * F t ij.swap
      rw [mul_comm (x s ij.1)]
  have zero := detects G normal (fun ij => rel ij.swap)
  funext t ij
  exact congrFun (congrFun zero t) ij.swap

abbrev Ordinary (a b : ℕ) :=
  Marked a b (Fin ((a+b)/2)) (fun f => (∑ i, f i) = 0)

abbrev Paired (a b : ℕ) :=
  let k := (a+b)/2
  Marked a b (Fin k ⊕ Fin k ⊕ Unit) (fun f =>
    (∑ i : Fin k, f (.inl i)) + f (.inr (.inr ())) = 0 ∧
    (∑ i : Fin k, f (.inr (.inl i))) + f (.inr (.inr ())) = 0)

theorem ordinary_swap {a b : ℕ} (w : Ordinary a b) : Ordinary b a := by
  unfold Ordinary
  rw [Nat.add_comm b a]
  exact transpose w

theorem paired_swap {a b : ℕ} (w : Paired a b) : Paired b a := by
  unfold Paired
  rw [Nat.add_comm b a]
  exact transpose w

theorem rectangle {a b : ℕ} (ha : 3 ≤ a) (gap : a+3 ≤ b)
    (size : 4 ≤ a ∨ 8 ≤ b) (off : b+2 ≠ 3*a) : Ordinary a b := by
  obtain ⟨m,x,y,test⟩ := CriticalLastSlice.TwoPlanes.Cross.half_batch ha gap size off
  refine ⟨m,x,y,?_⟩
  intro F h rel
  apply test F (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2)
  funext ij
  simpa only [Finset.sum_apply,Pi.zero_apply] using rel ij

/-- The two batches and their common sample fit on the smaller rectangle.
Adding b−1 measurements gives the required number of samples on a × b. -/
theorem lift {a b : ℕ} (ha : 3 ≤ a) (hb : 5 ≤ b) (odd : Odd (a+b))
    (room : a+b ≤ (a-2)*(b-1)-1) (w : Ordinary (a-1) b) : Paired a b := by
  let r := (a-2)*(b-1)-1
  let k := (a+b)/2
  have parity : 2*k+1 = a+b := by
    obtain ⟨n,hn⟩ := odd
    dsimp [k]
    omega
  have level : r+1 = (a-1-1)*(b-1) := by
    rw [show a-1-1 = a-2 by omega]
    dsimp [r]
    omega
  have total : r + (b-1) = (a-1)*(b-1)-1 := by
    rw [show a-1 = (a-2)+1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp [r]
    omega
  unfold Ordinary Marked at w
  rw [show (a-1+b)/2 = k by omega,show a-1-1 = a-2 by omega] at w
  obtain ⟨m,x,y,test⟩ := w
  have p := fin_paired_lift (a:=a-1) (b:=b) (r:=r) (k:=k)
    (by omega) hb (by omega) level (by rw [parity]; exact room)
    ⟨m,x,y,fun F outer rows cols sum => test F
      (fun t => ⟨outer t,rows t,cols t⟩) (fun ij => by
        simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun sum ij)⟩
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega),total] at p
  obtain ⟨n,u,v,detect⟩ := p
  refine ⟨n,u,v,?_⟩
  intro F normal h
  apply detect F normal
  · funext ij
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] using (h ij).1
  · funext ij
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] using (h ij).2

namespace SevenColumns

/-- Use all three entries in column zero. In the remaining columns
omit rows 0, 1, 1, 1, 1, 2 respectively. Each of the five labels
appears three times, with independent restrictions on the two free weights. -/
def edge (p : Fin 3 × Fin 7) : Prop :=
  p.1.val ≠ (![3,0,1,1,1,1,2] : Fin 7 → ℕ) p.2

def x : Fin 3 → ZMod 5 := ![0,1,2]
def y : Fin 7 → ZMod 5 := ![0,1,1,2,3,4,4]

set_option maxHeartbeats 1600000 in
theorem fibers (s : ZMod 5) (w : Fin 3 × Fin 7 → ℂ)
    (outside : ∀ ij, ¬edge ij → w ij = 0)
    (rows : ∀ i, ∑ j, w (i,j) = 0) (cols : ∀ j, ∑ i, w (i,j) = 0)
    (labels : ∀ c : ZMod 5, (∑ ij, if x ij.1 + y ij.2 = c then w ij else 0) = 0)
    (zero : ∀ ij, x ij.1 + y ij.2 = s → w ij = 0) : w = 0 := by
  have o01 : w (0,1) = 0 := outside _ (by unfold edge; decide)
  have o12 : w (1,2) = 0 := outside _ (by unfold edge; decide)
  have o13 : w (1,3) = 0 := outside _ (by unfold edge; decide)
  have o14 : w (1,4) = 0 := outside _ (by unfold edge; decide)
  have o15 : w (1,5) = 0 := outside _ (by unfold edge; decide)
  have o26 : w (2,6) = 0 := outside _ (by unfold edge; decide)
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at rows cols
  have r0 : w (0,0) + w (0,2) + w (0,3) + w (0,4) + w (0,5) + w (0,6) = 0 := by
    have t := rows 0
    change w (0,0) + (w (0,1) + (w (0,2) + (w (0,3) + (w (0,4) + (w (0,5) + (w (0,6) + (0))))))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o01] using t
  have r1 : w (1,0) + w (1,1) + w (1,6) = 0 := by
    have t := rows 1
    change w (1,0) + (w (1,1) + (w (1,2) + (w (1,3) + (w (1,4) + (w (1,5) + (w (1,6) + (0))))))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o12, o13, o14, o15] using t
  have c0 : w (0,0) + w (1,0) + w (2,0) = 0 := by
    have t := cols 0
    change w (0,0) + (w (1,0) + (w (2,0) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc] using t
  have c1 : w (1,1) + w (2,1) = 0 := by
    have t := cols 1
    change w (0,1) + (w (1,1) + (w (2,1) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o01] using t
  have c2 : w (0,2) + w (2,2) = 0 := by
    have t := cols 2
    change w (0,2) + (w (1,2) + (w (2,2) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o12] using t
  have c3 : w (0,3) + w (2,3) = 0 := by
    have t := cols 3
    change w (0,3) + (w (1,3) + (w (2,3) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o13] using t
  have c4 : w (0,4) + w (2,4) = 0 := by
    have t := cols 4
    change w (0,4) + (w (1,4) + (w (2,4) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o14] using t
  have c5 : w (0,5) + w (2,5) = 0 := by
    have t := cols 5
    change w (0,5) + (w (1,5) + (w (2,5) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o15] using t
  have c6 : w (0,6) + w (1,6) = 0 := by
    have t := cols 6
    change w (0,6) + (w (1,6) + (w (2,6) + (0))) = 0 at t
    simpa only [add_zero, zero_add, add_assoc, o26] using t
  have d0 : w (0,0) + w (1,6) + w (2,4) = 0 := by
    have t := labels 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at t
    change (w (0,0) + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))) + ((0 + (0 + (0 + (0 + (0 + (w (1,5) + (w (1,6) + (0)))))))) + ((0 + (0 + (0 + (0 + (w (2,4) + (0 + (0 + (0)))))))) + (0))) = 0 at t
    simpa only [add_zero, zero_add,add_assoc, o15] using t
  have d1 : w (0,2) + w (1,0) + w (2,5) = 0 := by
    have t := labels 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at t
    change (0 + (w (0,1) + (w (0,2) + (0 + (0 + (0 + (0 + (0)))))))) + ((w (1,0) + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))) + ((0 + (0 + (0 + (0 + (0 + (w (2,5) + (w (2,6) + (0)))))))) + (0))) = 0 at t
    simpa only [add_zero, zero_add,add_assoc, o01, o26] using t
  have d2 : w (0,3) + w (1,1) + w (2,0) = 0 := by
    have t := labels 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at t
    change (0 + (0 + (0 + (w (0,3) + (0 + (0 + (0 + (0)))))))) + ((0 + (w (1,1) + (w (1,2) + (0 + (0 + (0 + (0 + (0)))))))) + ((w (2,0) + (0 + (0 + (0 + (0 + (0 + (0 + (0)))))))) + (0))) = 0 at t
    simpa only [add_zero, zero_add,add_assoc, o12] using t
  have d4 : w (0,5) + w (0,6) + w (2,3) = 0 := by
    have t := labels 4
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty] at t
    change (0 + (0 + (0 + (0 + (0 + (w (0,5) + (w (0,6) + (0)))))))) + ((0 + (0 + (0 + (0 + (w (1,4) + (0 + (0 + (0)))))))) + ((0 + (0 + (0 + (w (2,3) + (0 + (0 + (0 + (0)))))))) + (0))) = 0 at t
    simpa only [add_zero, zero_add,add_assoc, o14] using t
  -- Row, column and label sums leave two free entries. The final relation gives 5(A−Y)=0.
  let X := w (2,4)
  let Y := w (2,5)
  have a : w (0,0) = Y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (5:ℂ) * (w (0,0) - Y) = 0 from ?_)).resolve_left (by norm_num)
    dsimp [Y]
    linear_combination 2*r0 + r1 + c0 - c3 - 2*c4 - 3*c5 - 3*c6 + 2*d0 - 2*d1 - d2 + d4
  have d : w (0,4) = -X := by linear_combination c4
  have e : w (0,5) = -Y := by linear_combination c5
  have i : w (1,6) = -X-Y := by linear_combination d0 - a
  have f : w (0,6) = X+Y := by linear_combination c6 - i
  have m : w (2,3) = -X := by linear_combination d4 - e - f
  have c : w (0,3) = X := by linear_combination c3 - m
  have b : w (0,2) = -X-Y := by linear_combination r0 - a - c - d - e - f
  have g : w (1,0) = X := by linear_combination d1 - b
  have j : w (2,0) = -X-Y := by linear_combination c0 - a - g
  have h : w (1,1) = Y := by linear_combination d2 - c - j
  have k : w (2,1) = -Y := by linear_combination c1 - h
  have l : w (2,2) = X+Y := by linear_combination c2 - b
  have both : X = 0 ∧ Y = 0 := by
    have cases5 : ∀ t : ZMod 5, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by decide
    rcases cases5 s with rfl | rfl | rfl | rfl | rfl
    · exact ⟨zero (2,4) rfl, a.symm.trans (zero (0,0) rfl)⟩
    · exact ⟨g.symm.trans (zero (1,0) rfl), zero (2,5) rfl⟩
    · exact ⟨c.symm.trans (zero (0,3) rfl), h.symm.trans (zero (1,1) rfl)⟩
    · exact ⟨neg_eq_zero.mp (d.symm.trans (zero (0,4) rfl)),
        neg_eq_zero.mp (k.symm.trans (zero (2,1) rfl))⟩
    · exact ⟨neg_eq_zero.mp (m.symm.trans (zero (2,3) rfl)),
        neg_eq_zero.mp (e.symm.trans (zero (0,5) rfl))⟩
  funext ⟨p,q⟩
  fin_cases p <;> fin_cases q
  · exact (show w (0,0) = 0 by rw [a]; simp [both.2])
  · exact o01
  · exact (show w (0,2) = 0 by rw [b]; simp [both.1,both.2])
  · exact (show w (0,3) = 0 by rw [c]; simp [both.1])
  · exact (show w (0,4) = 0 by rw [d]; simp [both.1])
  · exact (show w (0,5) = 0 by rw [e]; simp [both.2])
  · exact (show w (0,6) = 0 by rw [f]; simp [both.1,both.2])
  · exact (show w (1,0) = 0 by rw [g]; simp [both.1])
  · exact (show w (1,1) = 0 by rw [h]; simp [both.2])
  · exact o12
  · exact o13
  · exact o14
  · exact o15
  · exact (show w (1,6) = 0 by rw [i]; simp [both.1,both.2])
  · exact (show w (2,0) = 0 by rw [j]; simp [both.1,both.2])
  · exact (show w (2,1) = 0 by rw [k]; simp [both.2])
  · exact (show w (2,2) = 0 by rw [l]; simp [both.1,both.2])
  · exact (show w (2,3) = 0 by rw [m]; simp [both.1])
  · exact both.1
  · exact both.2
  · exact o26


theorem ordinary : Ordinary 3 7 := by
  let P := {ij : Fin 3 × Fin 7 // ¬edge ij} ⊕ ZMod 5
  let _ : DecidablePred edge := fun _ => by unfold edge; infer_instance
  have cardP : Fintype.card P = 11 := by decide +kernel
  let ep : P ≃ Fin 11 := (Fintype.equivFin P).trans (finCongr cardP)
  let et : ZMod 5 ≃ Fin 5 := (Fintype.equivFin _).trans (finCongr (ZMod.card 5))
  let m : Fin 5 ↪ Fin 11 := (et.symm.toEmbedding.trans Function.Embedding.inr).trans ep.toEmbedding
  obtain ⟨X,Y,test⟩ := CriticalLastSlice.TwoPlanes.batch_of_character_fibers edge x y fibers
  refine ⟨m, X ∘ ep.symm, Y ∘ ep.symm, ?_⟩
  intro F normal sum
  have tag (t) : ep.symm (m (et t)) = .inr t := by
    change ep.symm (ep (.inr (et.symm (et t)))) = _
    rw [ep.symm_apply_apply,et.symm_apply_apply]
  have all : (fun t => F (et t)) = 0 := by
    apply test
    · intro t p
      simpa only [Function.comp_apply,ep.symm_apply_apply] using (normal (et t)).1 (ep p)
    · intro t i
      simpa only [Function.comp_apply,tag] using (normal (et t)).2.1 i
    · intro t j
      simpa only [Function.comp_apply,tag] using (normal (et t)).2.2 j
    · funext ij
      simp only [Finset.sum_apply,Pi.zero_apply]
      exact (Equiv.sum_comp et (fun i => F i ij)).trans (sum ij)
  funext t
  obtain ⟨s,rfl⟩ := et.surjective t
  exact congrFun all s

end SevenColumns

/-- All odd rectangles from width a+3 onward. When deleting
a row would hit the excluded ratio, delete a column and transpose. -/
theorem paired_of_gap {a b : ℕ} (ha : 4 ≤ a) (gap : a+3 ≤ b)
    (odd : Odd (a+b)) : Paired a b := by
  have room : a+b ≤ (a-2)*(b-1)-1 := by
    have p := Nat.mul_le_mul_right (b-1) (show 2 ≤ a-2 by omega)
    omega
  by_cases hb : 8 ≤ b
  case neg =>
    obtain ⟨rfl,rfl⟩ : a=4 ∧ b=7 := by omega
    exact lift (by decide) (by decide) odd room SevenColumns.ordinary
  by_cases hit : b+2 = 3*(a-1)
  · have room' : b+a ≤ (b-2)*(a-1)-1 := by
      have eq : (b-2)*(a-1)+a = (a-2)*(b-1)+b := by
        obtain ⟨s,hs⟩ : ∃ s, a=s+2 := ⟨a-2, by omega⟩
        obtain ⟨t,ht⟩ : ∃ t, b=t+2 := ⟨b-2, by omega⟩
        rw [hs,ht, Nat.add_sub_cancel, Nat.add_sub_cancel,
          show s+2-1=s+1 by omega,show t+2-1=t+1 by omega]
        ring
      omega
    apply paired_swap
    apply lift (by omega) (by omega) (by rwa [Nat.add_comm]) room'
    exact ordinary_swap (rectangle (by omega) (by omega) (Or.inl ha) (by omega))
  exact lift (by omega) (by omega) odd room
    (rectangle (by omega) (by omega) (Or.inr hb) hit)

/-- The consecutive case has enough ordinary slots. -/
theorem no_deficit (a : ℕ) (ha : 4 ≤ a) :
    let r := (a-1)*(a+1-1)-1
    r ≤ (2*r ⌈/⌉ (a+(a+1))) * ((a+(a+1))/2) := by
  intro r
  let q := 2*r ⌈/⌉ (a+(a+1))
  have bound : 2*r ≤ (a+(a+1))*q :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < a+(a+1))).mp le_rfl
  have eq : r+1 = (a-1)*a := by
    dsimp [r]
    have := Nat.mul_pos (show 0 < a-1 by omega) (by omega : 0 < a)
    omega
  have enough : a-1 ≤ q := by
    by_contra! small
    have h := bound.trans (Nat.mul_le_mul_left _ (show q ≤ a-2 by omega))
    obtain ⟨d,hd⟩ : ∃ d, a=d+2 := ⟨a-2,by omega⟩
    rw [hd, Nat.add_sub_cancel] at h
    rw [hd,show d+2-1=d+1 by omega] at eq
    nlinarith
  rw [show (a+(a+1))/2=a by omega]
  exact (show r ≤ (a-1)*a by omega).trans (Nat.mul_le_mul_right _ enough)

end OddRectangle

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro a b ha hab _ odd r h deficit
  have gap : a+3 ≤ b := by
    by_contra! small
    obtain ⟨j,hj⟩ := odd
    have near : b=a+1 := by omega
    subst b
    exact (not_lt_of_ge (OddRectangle.no_deficit a ha)) deficit
  obtain ⟨m,x,y,detect⟩ := OddRectangle.paired_of_gap ha gap odd
  refine ⟨m,x,y,?_⟩
  intro F outer row col left right
  apply detect F (fun t => ⟨outer t,row t,col t⟩)
  intro ij
  simpa only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] using
    And.intro (congrFun left ij) (congrFun right ij)
