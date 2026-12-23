import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R3

/- # The fixed deficit criterion at gap a − 3

Rectangular growth reduces the spanning problem to integral panels,
turns across the diagonal and strict rank drops. The last are indexed
by two shifted dimensions and the surplus. The augmented induction
uses the three-factor splitting method of Abo, Ottaviani and Peterson,
Theorem 3.5 of https://arxiv.org/abs/math/0607191. -/

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor


namespace CriticalTensor.Growth

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/-- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end CriticalTensor.Growth

namespace CriticalTensor

/-- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
lemma cross_add {a b h n m : ℕ} (hl : Cross a h n) (hr : Cross b h m) : Cross (a+b) h (n+m) := by
  classical
  obtain ⟨xl,ul,yl,zl,hl⟩ := hl
  obtain ⟨xr,ur,yr,zr,hr⟩ := hr
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let p : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let first (f : Fin n → Fin a → ℂ) (g : Fin m → Fin b → ℂ) (t : Fin (n+m)) (i : Fin (a+b)) : ℂ :=
    (p.symm t).elim (fun s => (e.symm i).elim (f s) 0) (fun s => (e.symm i).elim 0 (g s))
  let second (f : Fin n → Fin h → ℂ) (g : Fin m → Fin h → ℂ) (t : Fin (n+m)) := (p.symm t).elim f g
  refine ⟨first xl xr,first ul ur,second yl yr,second zl zr,?_⟩
  intro T
  obtain ⟨v₁,w₁,h₁⟩ := hl (fun i => T (e (.inl i)))
  obtain ⟨v₂,w₂,h₂⟩ := hr (fun i => T (e (.inr i)))
  refine ⟨second v₁ v₂,second w₁ w₂,?_⟩
  intro i j k
  obtain ⟨s,rfl⟩ := e.surjective i
  let term (t : Fin (n+m)) := first ul ur t (e s)*(second v₁ v₂ t j*second zl zr t k) +
    first xl xr t (e s)*(second yl yr t j*second w₁ w₂ t k)
  change T (e s) j k = ∑ t,term t
  rw [← p.sum_comp term,Fintype.sum_sum_type]
  cases s with
  | inl i => simpa [term,first,second] using h₁ i j k
  | inr i => simpa [term,first,second] using h₂ i j k

private lemma cross_small_two : Cross 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/-- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve matrix. -/
private lemma cross_small_three : Cross 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := ![![1,0,0],![0,1,0],![0,0,1]]
  let x₂ : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![0,1,1],![1,1,1]]
  let b : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨x₁,x₂,b,b,?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 0 - T 1 0 0 + T 2 0 0 - T 2 1 0, T 0 1 0 - T 0 1 1],
    ![-T 1 0 0 + T 1 0 1, -T 0 1 1 + T 1 0 1 - T 2 0 1 + T 2 1 1],
    ![T 1 0 0, T 0 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 0 1 0 - T 2 0 0 + T 2 1 0, T 0 0 1 - T 1 0 0],
    ![-T 0 1 1 + T 1 1 0, -T 1 0 1 + T 1 1 1 + T 2 0 1 - T 2 1 1],
    ![-T 0 1 0 + T 2 1 0, -T 1 0 1 + T 2 0 1]]
  refine ⟨v,w,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,Matrix.cons_val_two,x₁,x₂,b,v,w] <;> ring_nf <;> rfl

/-- At width two, two groups with one point per first coordinate span all crossed rows. -/
lemma cross_width_two (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using cross_small_two
    by_cases h₃ : a=3
    · simpa [h₃] using cross_small_three
    have hsmall : Cross (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using cross_add hsmall cross_small_two

end CriticalTensor

/- # Growth on rectangular bases

The two interior axes may have distinct lengths. The common polynomial
specialization and the graded matrix argument are the same as in the
square construction. The row and column assignments below keep the
two extensions separate.
-/

namespace CriticalTensor

/-- A tangent witness on the two width-h borders of a rectangular b-by-c base. -/
def RectBorder (a b c h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ,
    ∃ Y : Fin extra → (Fin h ⊕ Fin b) → ℂ, ∃ Z : Fin extra → (Fin h ⊕ Fin c) → ℂ,
    ∃ x : Fin base → Fin a → ℂ, ∃ y : Fin base → Fin b → ℂ, ∃ z : Fin base → Fin c → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin b) → (Fin h ⊕ Fin c) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V : Fin extra → (Fin h ⊕ Fin b) → ℂ,
    ∃ W : Fin extra → (Fin h ⊕ Fin c) → ℂ, ∃ v w : Fin base → Fin h → ℂ,
      ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

end CriticalTensor

namespace CriticalTensor.RectGrowth

open MvPolynomial

structure Dimensions where
  a : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (n : ℕ) (G : Type) := Fin n ⊕ (G × Fin p.h)
abbrev LocalAxis (n : ℕ) := Fin p.h ⊕ Fin n
abbrev Dir (I J : Type) := Fin p.a ⊕ (I ⊕ J)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d) (Fin p.e)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e))
abbrev RR (G : Type) := Fin p.a × Axis p p.d G × Axis p p.e G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p p.d G) (Axis p p.e G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.e) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p p.d × LocalAxis p p.e
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} {n : ℕ} (g : G) : LocalAxis p n → Axis p n G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.e
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d) (Fin p.e)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : Sector G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail {n : ℕ} (b : Fin p.base → Fin n → K) (B : G → Fin p.extra → LocalAxis p n → K) : Pt p G → Axis p n G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (n:=p.d) (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (n:=p.e) (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

lemma tail_loc {n : ℕ} (b : Fin p.base → Fin n → K) (H : G → Fin p.extra → LocalAxis p n → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p n) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
lemma loc_eq {n : ℕ} (g : G) (j k : LocalAxis p n) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] {n : ℕ} (φ : K →+* L) (b : Fin p.base → Fin n → K)
    (H : G → Fin p.extra → LocalAxis p n → K) (t : Pt p G) (j : Axis p n G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row p s => row p z.1 z.2) := by
  rintro ⟨i,j|⟨g,j⟩,k|⟨l,k⟩⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl l),i,.inr (.inl (j,k))⟩,rfl⟩
  · exact ⟨⟨.inr (.inl g),i,.inl (j,k)⟩,rfl⟩
  · by_cases h : g=l
    · subst l
      exact ⟨⟨.inr (.inl g),i,.inr (.inr (j,k))⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(g,l),h⟩),i,j,k⟩,rfl⟩

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b : Fin p.base → Fin p.d → ℂ) (c : Fin p.base → Fin p.e → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B : G → Fin p.extra → LocalAxis p p.d → ℂ)
    (C : G → Fin p.extra → LocalAxis p p.e → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma base_rank (hb : Spans p.a p.d p.e p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) (Fin p.e) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d) (Fin p.e), tangent p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p p.d → LocalAxis p p.e → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

lemma border_rank (g : G) (hr : RectBorder p.a p.d p.e p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms p y i r,hu i _ _ (arms_hit p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G] (x : V p G → ℂ)

private lemma arm_base (g : G) (r : Row p (.inr (.inl g))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

private lemma pair_base (q : Pair G) (r : Row p (.inr (.inr q))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

private lemma pair_arm (q : Pair G) (h : G) (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases q with ⟨⟨g,l⟩,hg⟩
  change g≠l at hg
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    by_cases he : g=h <;> by_cases hf : l=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

private lemma pair_other (q q' : Pair G) (hpq : q≠q') (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z)=0 := by
  rcases q with ⟨⟨a,b⟩,hab⟩
  rcases q' with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,v|v⟩ <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

lemma off (s t : Sector G) (h : s≠t) (hl : lev s≤lev t) (r : Row p s) (z : Col p t) :
    tangent p x (row p s r) (col p t z)=0 := by
  rcases s with ⟨⟩|g|q <;> rcases t with ⟨⟩|h'|q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact arm_base p x g r z
  · exact arm_other p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact pair_base p x q r z
  · exact pair_arm p x q h' r z
  · exact pair_other p x q q' (fun e => h (e ▸ rfl)) r z

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

variable (p : Dimensions) {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

lemma common (hb : Spans p.a p.d p.e p.base) (hr : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) : ∃ x : V p G → ℂ, Function.Surjective (actual p x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective (block p x s).mulVec := by
    rcases s with ⟨⟩|g|q
    · exact base_rank p hb
    · exact border_rank p g hr
    · exact cross_rank p q hc
  let M (s : Sector G) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := Growth.simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply Growth.graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply Growth.cover_matrix _ (block p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,Growth.cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (row_surj p) (fun _ _ => rfl) hfull⟩

lemma action (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j : Axis p p.d G) (k : Axis p p.e G) :
    (actual p x).mulVec z (i,j,k) = ∑ t : Pt p G,
      (z (t,.inl i)*(B p x t j*Cc p x t k) + A p x t i*(z (t,.inr (.inl j))*Cc p x t k) +
      A p x t i*(B p x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, tangent p x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor

open RectGrowth

/-- A base block, its border with one regular block, and an ordered pair of regular
blocks suffice to extend both axes by the same number of regular blocks. -/
theorem rect_grow (a b c h base extra t : ℕ) (hb : Spans a b c base)
    (hr : RectBorder a b c h base extra) (hc : Cross a h extra) :
    Spans a (b+h*t) (c+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,b,c,h,base,extra⟩
  let G := Fin t
  let left : Fin (b+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (c+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := common p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (left j),fun t k => Cc p x (f t) (right k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (left.symm r.2.1) (right.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (left j))),
    fun t k => z (f t,.inr (.inr (right k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,left j,right k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [action] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (left j)*Cc p x t (right k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (left j)))*Cc p x t (right k)) +
    A p x t i*(B p x t (left j)*z (t,Sum.inr (Sum.inr (right k)))))).symm

end CriticalTensor

namespace CriticalTensor.RectTail

def rank (a b gap : ℕ) : ℕ := a*b*(b+gap) ⌈/⌉ (a+b+(b+gap)-2)

def Starts (a gap b : ℕ) : Prop := b<a+2 ∨ rank a b gap ≠ rank a (b-2) gap + a

instance (a gap b : ℕ) : Decidable (Starts a gap b) := by unfold Starts; infer_instance

end CriticalTensor.RectTail

namespace CriticalTensor.BorderConstruction

noncomputable section

def weight {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ)

theorem weight_injective {a : ℕ} : Function.Injective (weight (a := a)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℂ) = j.val from h)

/-- Keep all but two prescribed coordinates, with zeroth moment zero
and the given first moment. -/
theorem adjust {a : ℕ} (u v : Fin a) (huv : u ≠ v) (T : Fin a → ℂ) (E : ℂ) :
    ∃ W : Fin a → ℂ, (∀ t, t ≠ u → t ≠ v → W t = T t) ∧
    (∑ t, W t) = 0 ∧ (∑ t, W t * weight t) = E := by
  let s := ∑ t, T t
  let r := ∑ t, T t * weight t
  let p := (E - r + s * weight v) / (weight u - weight v)
  let q := -s-p
  have hp : p * (weight u - weight v) = E - r + s * weight v :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (weight_injective.ne huv))
  let W (t : Fin a) := T t + (if t=u then p else 0) + (if t=v then q else 0)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t e f
    simp [W,e,f]
  · simp only [W,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change s+p+q = 0
    dsimp [q]
    ring
  · simp only [W,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change r + p * weight u + q * weight v = E
    dsimp [q]
    linear_combination hp

theorem differences {a : ℕ} (i : Fin a) (W : Fin a → ℂ) (h : (∑ t, W t) = 0) :
    ∃ U : Fin a → ℂ, ∀ g : Fin a → ℂ,
      (∑ t, U t * (weight t - weight i) * (g t - g i)) = ∑ t, W t*g t := by
  refine ⟨fun t => W t / (weight t - weight i), ?_⟩
  intro g
  calc
    _ = ∑ t, W t * (g t - g i) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases e : t=i
      · simp [e]
      · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (weight_injective.ne e))]
    _ = _ := by rw [Finset.sum_congr rfl (fun t _ => mul_sub (W t) (g t) (g i)),
                    Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

abbrev Side (d : ℕ) := Fin 2 ⊕ Fin d

end
end CriticalTensor.BorderConstruction

namespace CriticalTensor.Odd

noncomputable def slope {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ) + 1

noncomputable def denom (u : ℂ) : ℂ := (u+1)*(u+2)

theorem slope_inj {a : ℕ} : Function.Injective (slope (a:=a)) := by
  intro i j h
  apply Fin.ext
  simp [slope] at h
  exact h

theorem slope_add_ne {a : ℕ} (u v : Fin a) : slope u + slope v ≠ 0 := by
  have hp : (u.val+1)+(v.val+1) ≠ 0 := by omega
  unfold slope
  exact_mod_cast hp

theorem denom_ne {a : ℕ} (i : Fin a) : denom (slope i) ≠ 0 := by
  have hn : ((i.val+1)+1)*((i.val+1)+2) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  unfold denom slope
  exact_mod_cast hn

end CriticalTensor.Odd

namespace CriticalTensor.Rectangular

open BorderConstruction

noncomputable section

/-- Remove the row and column determined by the first exterior coordinate. -/
def rectResidual {b c : ℕ} (Y : Side b → ℂ) (Z : Side c → ℂ) (A : Side b → Side c → ℂ) (u : Side b) (v : Side c) : ℂ :=
  A u v - (A u (.inl 0)*Z v + Y u*(A (.inl 0) v - A (.inl 0) (.inl 0)*Z v))

theorem rectResidual_sub {b c : ℕ} (Y : Side b → ℂ) (Z : Side c → ℂ) (A B : Side b → Side c → ℂ) (u : Side b) (v : Side c) :
    rectResidual Y Z (A-B) u v = rectResidual Y Z A u v - rectResidual Y Z B u v := by
  simp only [rectResidual,Pi.sub_apply]
  ring

theorem recover {b c : ℕ} {Y : Side b → ℂ} {Z : Side c → ℂ} (A : Side b → Side c → ℂ)
    (hy : Y (.inl 0) = 1) (hz : Z (.inl 0) = 1)
    (h : rectResidual Y Z A (.inl 1) (.inl 1) = 0)
    (l : ∀ j, rectResidual Y Z A (.inl 1) (.inr j) = 0)
    (r : ∀ j, rectResidual Y Z A (.inr j) (.inl 1) = 0) :
    ∃ V : Side b → ℂ, ∃ W : Side c → ℂ, ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A u v = V u * Z v + Y u * W v := by
  refine ⟨fun u => A u (.inl 0), fun v => A (.inl 0) v - A (.inl 0) (.inl 0)*Z v, ?_⟩
  intro u v border
  apply sub_eq_zero.mp
  change rectResidual Y Z A u v = 0
  rcases u with i|i <;> rcases v with j|j
  · fin_cases i <;> fin_cases j
    · simp [rectResidual,hy,hz]
    · simp [rectResidual,hy]
    · simp [rectResidual,hz]
    · exact h
  · fin_cases i
    · simp [rectResidual,hy]
    · exact l _
  · fin_cases j
    · simp [rectResidual,hz]
    · exact r _
  · simp at border

end
end CriticalTensor.Rectangular

namespace CriticalTensor

namespace RectGrowth

variable (p : Dimensions)

private theorem border_common (hb : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) :
    ∃ x : V p Bool → ℂ,
      Function.Surjective (block p x (.inr (.inl false))).mulVec ∧
      ∀ q : Pair Bool, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  let s : Option (Pair Bool) → Sector Bool
    | none => .inr (.inl false)
    | some q => .inr (.inr q)
  let M (k) := block p (MvPolynomial.X : V p Bool → MvPolynomial (V p Bool) ℂ) (s k)
  have each (k) : ∃ x : V p Bool → ℂ,
      Function.Surjective ((M k).map (MvPolynomial.eval x)).mulVec := by
    simp only [M,block_eval]
    cases k with
    | none => exact border_rank p false hb
    | some q => exact cross_rank p q hc
  obtain ⟨x,_,hx⟩ := Growth.simultaneous_surjectivity M each 1 one_ne_zero
  have hit (k) : Function.Surjective (block p x (s k)).mulVec := by
    simpa only [M,block_eval] using hx k
  exact ⟨x,hit none,fun q => hit (some q)⟩

private theorem recover_parameters (u : V p Bool → ℂ) :
    ∃ x : Fin p.base → Fin p.a → ℂ, ∃ y : Fin p.base → Fin p.d → ℂ,
    ∃ z : Fin p.base → Fin p.e → ℂ,
    ∃ X : Bool → Fin p.extra → Fin p.a → ℂ,
    ∃ Y : Bool → Fin p.extra → LocalAxis p p.d → ℂ,
    ∃ Z : Bool → Fin p.extra → LocalAxis p p.e → ℂ, u = param p x y z X Y Z := by
  refine ⟨fun t i => u (.inl (t,.inl i)),fun t j => u (.inl (t,.inr (.inl j))),
    fun t k => u (.inl (t,.inr (.inr k))),fun g t i => u (.inr (g,t,.inl i)),
    fun g t j => u (.inr (g,t,.inr (.inl j))),fun g t k => u (.inr (g,t,.inr (.inr k))),?_⟩
  funext s
  rcases s with ⟨t,i|j|k⟩ | ⟨g,t,i|j|k⟩ <;> rfl

variable (x : Fin p.base → Fin p.a → ℂ) (y : Fin p.base → Fin p.d → ℂ)
  (z : Fin p.base → Fin p.e → ℂ)
  (X : Bool → Fin p.extra → Fin p.a → ℂ)
  (Y : Bool → Fin p.extra → LocalAxis p p.d → ℂ)
  (Z : Bool → Fin p.extra → LocalAxis p p.e → ℂ)

private theorem solve_cross (q : Pair Bool)
    (h : Function.Surjective (block p (param p x y z X Y Z) (.inr (.inr q))).mulVec)
    (T : Fin p.a → Fin p.h → Fin p.h → ℂ) :
    ∃ v w : Fin p.extra → Fin p.h → ℂ, ∀ i j k,
      T i j k = ∑ t, (X q.val.2 t i*(v t j*Z q.val.2 t (.inl k)) +
        X q.val.1 t i*(Y q.val.1 t (.inl j)*w t k)) := by
  classical
  obtain ⟨u,hu⟩ := h (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨fun t j => u (t,.inl j),fun t k => u (t,.inr k),?_⟩
  intro i j k
  have hit := congrFun hu (i,j,k)
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p (param p x y z X Y Z) (i,.inr (q.val.1,j),.inr (q.val.2,k))
      (col p (.inr (.inr q)) s)*u s) = T i j k at hit
  rw [← hit,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,param,A,B,Cc,tail,ite_mul,Finset.sum_ite_eq']
  ring

private theorem solve_border
    (h : Function.Surjective (block p (param p x y z X Y Z) (.inr (.inl false))).mulVec)
    (T : Fin p.a → LocalAxis p p.d → LocalAxis p p.e → ℂ) :
    ∃ U : Fin p.extra → Fin p.a → ℂ, ∃ V : Fin p.extra → LocalAxis p p.d → ℂ,
    ∃ W : Fin p.extra → LocalAxis p p.e → ℂ,
    ∃ v w : Fin p.base → Fin p.h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y false t j*Z false t k) + X false t i*(V t j*Z false t k) +
          X false t i*(Y false t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0))) := by
  classical
  obtain ⟨u,hu⟩ := h (fun ir => T ir.1 (arms p ir.2).1 (arms p ir.2).2)
  refine ⟨fun t i => u (.inl (t,.inl i)),fun t j => u (.inl (t,.inr (.inl j))),
    fun t k => u (.inl (t,.inr (.inr k))),fun t j => u (.inr (t,.inl j)),
    fun t k => u (.inr (t,.inr k)),?_⟩
  intro i j k side
  obtain ⟨r,rfl,rfl⟩ : ∃ r : Arm p, j=(arms p r).1 ∧ k=(arms p r).2 := by
    rcases j with j|j <;> rcases k with k|k
    · exact ⟨.inr (.inr (j,k)),rfl,rfl⟩
    · exact ⟨.inl (j,k),rfl,rfl⟩
    · exact ⟨.inr (.inl (j,k)),rfl,rfl⟩
    · simp at side
  have hit := congrFun hu (i,r)
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p (param p x y z X Y Z) (i,loc p false (arms p r).1,loc p false (arms p r).2)
      (col p (.inr (.inl false)) s)*u s) = T i (arms p r).1 (arms p r).2 at hit
  rw [← hit,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,param,A,B,Cc,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,param,A,B,Cc,tail,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

/-- Absorb one new group into the base. The old border uses the old
variations. The two new strips use the two opposite cross solutions. -/
theorem extend_border (hb : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) :
    RectBorder p.a (p.d+p.h) (p.e+p.h) p.h (p.base+p.extra) p.extra := by
  obtain ⟨u,old,cross⟩ := border_common p hb hc
  obtain ⟨x,y,z,X,Y,Z,rfl⟩ := recover_parameters p u
  let extend {n : ℕ} (f : LocalAxis p n → ℂ) (g : Fin p.h → ℂ) :
      (Fin p.h ⊕ Fin (n+p.h)) → ℂ :=
    Sum.elim (fun j => f (.inl j)) (Fin.append (fun j => f (.inr j)) g)
  let base {n : ℕ} (f : Fin p.base → Fin n → ℂ) (g : Fin p.extra → LocalAxis p n → ℂ) :
      Fin (p.base+p.extra) → Fin (n+p.h) → ℂ :=
    Fin.append (fun t => Fin.append (f t) (0 : Fin p.h → ℂ))
      (fun t => Fin.append (0 : Fin n → ℂ) (fun j => g t (.inl j)))
  refine ⟨X false,fun t => extend (Y false t) 0,fun t => extend (Z false t) 0,
    Fin.append x (X true),base y (Y true),base z (Z true),?_⟩
  intro T
  let e {n : ℕ} : LocalAxis p n → Fin p.h ⊕ Fin (n+p.h) := Sum.map id (Fin.castAdd p.h)
  obtain ⟨U,V,W,v,w,h₀⟩ := solve_border p x y z X Y Z old (fun i j k => T i (e j) (e k))
  let f : Pair Bool := ⟨(false,true),by decide⟩
  let g : Pair Bool := ⟨(true,false),by decide⟩
  obtain ⟨v₁,W₁,h₁⟩ := solve_cross p x y z X Y Z f (cross f)
    (fun i j k => T i (.inl j) (.inr (Fin.natAdd p.e k)))
  obtain ⟨V₂,w₂,h₂⟩ := solve_cross p x y z X Y Z g (cross g)
    (fun i j k => T i (.inr (Fin.natAdd p.d j)) (.inl k))
  refine ⟨U,fun t => extend (V t) (V₂ t),fun t => extend (W t) (W₁ t),
    Fin.append v v₁,Fin.append w w₂,?_⟩
  rintro i (j|j) (k|k) hit
  · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inl j) (.inl k) (by simp)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inl j) (.inr l) (by simp)
    · simpa [f,extend,base,Fin.sum_univ_add,Finset.sum_add_distrib,add_comm] using h₁ i j l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inr l) (.inl k) (by simp)
    · simpa [g,extend,base,Fin.sum_univ_add,Finset.sum_add_distrib] using h₂ i l k
  · simp at hit

end RectGrowth

/-- Each pair of additional base coordinates costs a further a samples. -/
theorem rect_border_step {a b c n : ℕ} (ha : 2 ≤ a) (hb : RectBorder a b c 2 n a) :
    RectBorder a (b+2) (c+2) 2 (n+a) a :=
  RectGrowth.extend_border ⟨a,b,c,2,n,a⟩ hb (cross_width_two a ha)

end CriticalTensor

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne)

noncomputable section

variable {short long : ℕ}

def low (long : ℕ) (j : Fin short) : Fin (short+long+1) := ⟨j.val,by omega⟩
def high (short : ℕ) (j : Fin long) : Fin (short+long+1) := ⟨short-1+j.val,by omega⟩
def top (short long : ℕ) : Fin (short+long+1) := ⟨short+long,by omega⟩
def pen (short long : ℕ) : Fin (short+long+1) := ⟨short+long-1,by omega⟩

/-- The quadratic vanishing at the last two point parameters. -/
def coeff (t : Fin (short+long+1)) : ℂ :=
  (slope t - slope (pen short long)) * (slope t - slope (top short long))

theorem coeff_ne (t : Fin (short+long+1)) (ht : t.val < short+long-1) : coeff t ≠ 0 := by
  apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> apply slope_inj.ne
  · intro h
    rw [h] at ht
    exact (lt_irrefl _ ht)
  · intro h
    rw [h] at ht
    dsimp [top] at ht
    omega

/-- Two spare indices prescribe both moments without changing the
sum against the quadratic. -/
theorem moments (hk : 2 ≤ short) (T : Fin (short+long+1) → ℂ) (M : ℂ) :
    ∃ W : Fin (short+long+1) → ℂ,
      (∀ t, t.val < short+long-1 → W t=T t) ∧
      (∑ t, W t)=0 ∧ (∑ t, W t * slope t)=M ∧
      (∑ t, W t * slope t ^ 2) =
        (∑ t, T t * coeff t) + (slope (pen short long)+slope (top short long))*M := by
  have ne : pen short long ≠ top short long := by simp [Fin.ext_iff,pen,top];omega
  obtain ⟨W,h,zero,first⟩ := adjust (pen short long) (top short long) ne T M
  have early (t : Fin (short+long+1)) (ht : t.val < short+long-1) : W t = T t := by
    apply h t
    · intro e
      rw [e] at ht
      exact (lt_irrefl _ ht)
    · intro e
      rw [e] at ht
      dsimp [top] at ht
      omega
  have moment : (∑ t, W t * slope t)=M := by
    change (∑ t, W t * (weight t + 1))=M
    simp only [mul_add,mul_one,Finset.sum_add_distrib,zero,first,add_zero]
  refine ⟨W,early,zero,moment,?_⟩
  have replace : (∑ t, T t * coeff t) = ∑ t, W t * coeff t := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h₁ : t=pen short long
    · simp [h₁,coeff]
    by_cases h₂ : t=top short long
    · simp [h₂,coeff]
    rw [h t h₁ h₂]
  rw [replace,← moment]
  calc
    _ = ∑ t, (W t * coeff t + (slope (pen short long)+slope (top short long)) * (W t * slope t)
      - slope (pen short long)*slope (top short long)*W t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold coeff
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        zero,mul_zero,sub_zero]

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne)

noncomputable section

variable {short long : ℕ}

def z (t : Fin (short+long+1)) (j : Fin long) : ℂ :=
  if j.val=0 then slope t else if t=high short j then 1 else 0

def y (t : Fin (short+long+1)) (j : Fin short) : ℂ :=
  if t=low long j then 1 else 0

/-- Translate weights of zeroth moment zero to first-factor variations.
The two exterior slopes are x and x squared. -/
theorem variations (i : Fin (short+long+1)) (W : Fin (short+long+1) → ℂ)
    (h : (∑ t, W t) = 0) :
    ∃ U : Fin (short+long+1) → ℂ,
    (∀ g : Fin (short+long+1) → ℂ, (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t) ∧
    (∀ g : Fin (short+long+1) → ℂ,
      (∑ t, U t * (g t - g i) * (slope t ^ 2 - slope i ^ 2)) =
      (∑ t, W t * ((slope t + slope i) * g t)) - (∑ t, W t*slope t) * g i) := by
  obtain ⟨U,good⟩ := differences i W h
  have eq (g : Fin (short+long+1) → ℂ) :
      (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t := by
    simpa only [Odd.slope,weight,add_sub_add_right_eq_sub] using good g
  refine ⟨U,eq,?_⟩
  intro g
  rw [← eq (fun t => (slope t+slope i)*g t), ← eq slope, Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Assign the low and high point indices independently. They leave the
last two slots untouched, so both moments can be fixed afterwards. -/
theorem assign (hs : 2 ≤ short) (i : Fin (short+long+1)) (B : Fin long → ℂ) (C : Fin short → ℂ) (M : ℂ) :
    ∃ T : Fin (short+long+1) → ℂ,
    (∀ j, T (low long j)*(slope (low long j) + slope i) = C j + M*y i j) ∧
    ∀ j, j.val ≠ 0 → T (high short j)=B j := by
  let T (t : Fin (short+long+1)) : ℂ :=
    if h : t.val<short then
      (C ⟨t.val,h⟩ + M*y i ⟨t.val,h⟩)/(slope t + slope i)
    else if g : t.val<short+long-1 then B ⟨t.val-(short-1),by omega⟩ else 0
  refine ⟨T,?_,?_⟩
  · intro j
    have h : (low long j).val < short := j.isLt
    dsimp only [T]
    rw [dif_pos h, div_mul_cancel₀ _ (slope_add_ne _ _)]
    rfl
  · intro j hj
    have h : ¬ (high short j).val < short := by dsimp [high];omega
    have g : (high short j).val < short+long-1 := by dsimp [high];omega
    dsimp only [T]
    rw [dif_neg h,dif_pos g]
    congr 1
    apply Fin.ext
    dsimp [high]
    omega

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift
open _root_.CriticalTensor.Odd (slope denom denom_ne)

noncomputable section

variable {short long m b : ℕ}

def rows (t : Fin (short+long+1)) : Fin (short+m) → ℂ :=
  Fin.append (y t) (fun _ => 0)

def cols (t : Fin (short+long+1)) : Fin (long+m) → ℂ :=
  Fin.append (z t) (fun _ => 0)

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne)

noncomputable section

variable {short long m b : ℕ}

def first (i : Fin (short+long+1)) (u : Side (short+m)) : ℂ :=
  u.elim ![1,slope i] (rows i)

def last (i : Fin (short+long+1)) (u : Side (long+m)) : ℂ :=
  u.elim ![1,slope i ^ 2] (cols i)

def patch (U : Fin (short+long+1) → ℂ) (u : Side (short+m)) (v : Side (long+m)) : ℂ :=
  ∑ t, U t * (first t u * last t v)

theorem patch_formula (i : Fin (short+long+1)) (U : Fin (short+long+1) → ℂ) (u : Side (short+m)) (v : Side (long+m)) :
    Rectangular.rectResidual (first i) (last i) (patch U) u v =
      ∑ t, U t * (first t u - first i u) * (last t v - last i v) := by
  simp only [Rectangular.rectResidual,patch,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hy : first (m:=m) t (.inl 0) = 1 := rfl
  have hz : last (m:=m) t (.inl 0) = 1 := rfl
  rw [hy,hz]
  ring

variable (x : Fin b → Fin (short+long+1) → ℂ) (l : Fin b → Fin (short+m) → ℂ) (r : Fin b → Fin (long+m) → ℂ)
    (f g : Fin b → Fin 2 → ℂ) (i : Fin (short+long+1))

def strip (u : Side (short+m)) (v : Side (long+m)) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (r t) +
    u.elim (fun _ => 0) (l t) * v.elim (g t) (fun _ => 0))

theorem strip_corner :
    Rectangular.rectResidual (first i) (last i) (strip x l r f g i) (.inl 1) (.inl 1) = 0 := by
  simp [Rectangular.rectResidual,strip]

theorem strip_left (j : Fin (long+m)) :
    Rectangular.rectResidual (first i) (last i) (strip x l r f g i) (.inl 1) (.inr j) =
      ∑ t, x t i * ((f t 1 - slope i * f t 0)*r t j) := by
  simp [Rectangular.rectResidual,strip,first,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem strip_right (j : Fin (short+m)) :
    Rectangular.rectResidual (first i) (last i) (strip x l r f g i) (.inr j) (.inl 1) =
      ∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0)*l t j) := by
  simp [Rectangular.rectResidual,strip,last,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end CriticalTensor.CubicLift

namespace CriticalAugmented

/-- Coordinates for ordinary rank-one tensors and the pairs that define full coordinate fibers. -/
structure Factors (A B C R U V W K : Type) where
  x : R → A → K
  y : R → B → K
  z : R → C → K
  ay : U → B → K
  az : U → C → K
  bx : V → A → K
  bz : V → C → K
  cx : W → A → K
  cy : W → B → K

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ, Detect F

end CriticalAugmented

namespace CriticalAugmented

variable {A B C R U V W K L : Type}

def Factors.map (F : Factors A B C R U V W K) (p : K → L) : Factors A B C R U V W L :=
  ⟨fun t i => p (F.x t i), fun t j => p (F.y t j), fun t k => p (F.z t k),
   fun t j => p (F.ay t j), fun t k => p (F.az t k), fun t i => p (F.bx t i),
   fun t k => p (F.bz t k), fun t i => p (F.cx t i), fun t j => p (F.cy t j)⟩

abbrev Row (A B C R U V W : Type) := ((R ⊕ U) × A) ⊕ (((R ⊕ V) × B) ⊕ ((R ⊕ W) × C))

/-- Each row tests a single coordinate direction in an ordinary tangent or extra fiber. -/
def rows [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Matrix (Row A B C R U V W) (A × B × C) K :=
  fun row d => row.elim
    (fun q => if d.1=q.2 then q.1.elim F.y F.ay d.2.1 * q.1.elim F.z F.az d.2.2 else 0)
    (Sum.elim (fun q => if d.2.1=q.2 then q.1.elim F.x F.bx d.1 * q.1.elim F.z F.bz d.2.2 else 0)
      (fun q => if d.2.2=q.2 then q.1.elim F.x F.cx d.1 * q.1.elim F.y F.cy d.2.1 else 0))

theorem rows_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (F : Factors A B C R U V W K) (p : K →+* L) : (rows F).map p = rows (F.map p) := by
  ext q d
  rcases q with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩ <;> simp [Matrix.map_apply,rows,Factors.map,apply_ite] <;> split <;> simp_all

theorem injective_rows_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (F : Factors A B C R U V W K) : Function.Injective (rows F).mulVec ↔ Detect F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (rows F).mulVec (pack H) (.inl (t,i)) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inl (t,i)) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (rows F).mulVec (pack H) (.inr (.inl (t,j))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inl (t,j))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (rows F).mulVec (pack H) (.inr (.inr (t,k))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inr (t,k))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c'
    have zero : (rows F).mulVec (pack H)=0 := by
      funext row
      rcases row with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
    have vanish := inject (zero.trans (Matrix.mulVec_zero (rows F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (rows F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (rows F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_rows_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((rows (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect (names.map p) := by
  rw [rows_map, injective_rows_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

end CriticalAugmented

namespace CriticalAugmented

/-- Coordinates belonging to just one side of a first-axis splitting. -/
inductive SideCoord (a b c r β γ : ℕ) where
  | x (t : Fin r) (i : Fin a)
  | y (t : Fin r) (j : Fin b)
  | z (t : Fin r) (k : Fin c)
  | bx (t : Fin β) (i : Fin a)
  | bz (t : Fin β) (k : Fin c)
  | cx (t : Fin γ) (i : Fin a)
  | cy (t : Fin γ) (j : Fin b)

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

abbrev Scalars (a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ) :=
  SideCoord a₁ b c r₁ β₁ γ₁ ⊕ (SideCoord a₂ b c r₂ β₂ γ₂ ⊕ (Fin α × (Fin b ⊕ Fin c)))

/-- The additional A-fibers on the first side share their second and third
factors with exactly the ordinary points on the second side, including their labels. -/
def leftNames : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inl (.x t i), fun t j => .inl (.y t j), fun t k => .inl (.z t k),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inr (.inl (.y t j))),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inr (.inl (.z t k))),
   fun t i => .inl (.bx t i), fun t k => .inl (.bz t k),
   fun t i => .inl (.cx t i), fun t j => .inl (.cy t j)⟩

def rightNames : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inr (.inl (.x t i)), fun t j => .inr (.inl (.y t j)), fun t k => .inr (.inl (.z t k)),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inl (.y t j)),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inl (.z t k)),
   fun t i => .inr (.inl (.bx t i)), fun t k => .inr (.inl (.bz t k)),
   fun t i => .inr (.inl (.cx t i)), fun t j => .inr (.inl (.cy t j))⟩

def SideCoord.read {a b c r α β γ : ℕ} {K : Type}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) K) :
    SideCoord a b c r β γ → K
  | .x t i => F.x t i
  | .y t j => F.y t j
  | .z t k => F.z t k
  | .bx t i => F.bx t i
  | .bz t k => F.bz t k
  | .cx t i => F.cx t i
  | .cy t j => F.cy t j

def extendLeft (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inl q => SideCoord.read F q
  | .inr (.inl (.y t j)) => F.ay (Fin.natAdd α t) j
  | .inr (.inl (.z t k)) => F.az (Fin.natAdd α t) k
  | .inr (.inl _) => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₂ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₂ t) k

def extendRight (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inr (.inl q) => SideCoord.read F q
  | .inl (.y t j) => F.ay (Fin.natAdd α t) j
  | .inl (.z t k) => F.az (Fin.natAdd α t) k
  | .inl _ => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₁ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₁ t) k

theorem left_realizes
    (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    leftNames.map (extendLeft (a₂:=a₂) (β₂:=β₂) (γ₂:=γ₂) (α:=α) F) = F := by
  cases F
  unfold Factors.map leftNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendLeft]

theorem right_realizes
    (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    rightNames.map (extendRight (a₁:=a₁) (β₁:=β₁) (γ₁:=γ₁) (α:=α) F) = F := by
  cases F
  unfold Factors.map rightNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendRight]

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (leftNames.map p) ∧ Detect (rightNames.map p) := by
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_rows_iff L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_rows_iff R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (rows (L.map X)) (rows (R.map X)) hL hR
  exact ⟨p,(eval_rows_iff L p).mp l,(eval_rows_iff R p).mp r⟩

end CriticalAugmented

namespace CriticalAugmented

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

/-- Place each ordinary mark and each B- or C-fiber on its own summand of the first axis.
The A-fibers retain both first-axis summands. -/
def parentFactors (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) :
    Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂)) (Fin α) (Fin (β₁+β₂)) (Fin (γ₁+γ₂)) ℂ :=
  ⟨Fin.append (fun t => Fin.append (fun i => p (.inl (.x t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.x t i))))),
   Fin.append (fun t j => p (.inl (.y t j))) (fun t j => p (.inr (.inl (.y t j)))),
   Fin.append (fun t k => p (.inl (.z t k))) (fun t k => p (.inr (.inl (.z t k)))),
   (fun t j => p (.inr (.inr (t,.inl j)))), (fun t k => p (.inr (.inr (t,.inr k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.bx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.bx t i))))),
   Fin.append (fun t k => p (.inl (.bz t k))) (fun t k => p (.inr (.inl (.bz t k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.cx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.cx t i))))),
   Fin.append (fun t j => p (.inl (.cy t j))) (fun t j => p (.inr (.inl (.cy t j))))⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) (left : Detect (leftNames.map p)) (right : Detect (rightNames.map p)) :
    Detect (parentFactors p) := by
  intro H ha hb hc hα hβ hγ
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented



namespace CriticalAugmented

/-- The primal augmented tangent expression with unrestricted coefficients in every tangent direction. -/
def Full {A B C R U V W K : Type} [Fintype R] [Fintype U] [Fintype V] [Fintype W] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ T : A → B → C → K,
    ∃ u : R → A → K, ∃ v : R → B → K, ∃ w : R → C → K,
    ∃ a : U → A → K, ∃ b : V → B → K, ∃ c : W → C → K, ∀ i j k,
      T i j k = (∑ t, (u t i*(F.y t j*F.z t k) + F.x t i*(v t j*F.z t k) +
        F.x t i*(F.y t j*w t k))) + (∑ t,a t i*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(b t j*F.bz t k)) + (∑ t,F.cx t i*(F.cy t j*c t k))

/-- Finite-dimensional duality identifies the six annihilation tests with
the actual primal spans of ordinary tangents and of all three kinds of extra fibers. -/
theorem detect_iff_full {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype U] [Fintype V] [Fintype W] [Field K]
    (F : Factors A B C R U V W K) : Detect F ↔ Full F := by
  classical
  rw [← injective_rows_iff,← transpose_onto_iff]
  let E := Row A B C R U V W
  let pack (u : R → A → K) (v : R → B → K) (w : R → C → K)
      (a : U → A → K) (b : V → B → K) (c : W → C → K) (q : E) :=
    q.elim (fun p => p.1.elim u a p.2) (Sum.elim (fun p => p.1.elim v b p.2) (fun p => p.1.elim w c p.2))
  have action (f : E → K) (i : A) (j : B) (k : C) :
      (rows F).transpose.mulVec f (i,j,k) =
      (∑ t, (f (.inl (.inl t,i))*(F.y t j*F.z t k) + F.x t i*(f (.inr (.inl (.inl t,j)))*F.z t k) +
        F.x t i*(F.y t j*f (.inr (.inr (.inl t,k)))))) +
        (∑ t,f (.inl (.inr t,i))*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(f (.inr (.inl (.inr t,j)))*F.bz t k)) +
        (∑ t,F.cx t i*(F.cy t j*f (.inr (.inr (.inr t,k))))) := by
    change (∑ q : Row A B C R U V W,rows F q (i,j,k)*f q)=_
    simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,rows,Sum.elim_inl,Sum.elim_inr,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib]
    simp only [mul_left_comm,mul_comm]
    abel
  constructor
  · intro onto T
    obtain ⟨f,hf⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
    exact ⟨fun t i => f (.inl (.inl t,i)),fun t j => f (.inr (.inl (.inl t,j))),
      fun t k => f (.inr (.inr (.inl t,k))),fun t i => f (.inl (.inr t,i)),
      fun t j => f (.inr (.inl (.inr t,j))),fun t k => f (.inr (.inr (.inr t,k))),
      fun i j k => (congrFun hf (i,j,k)).symm.trans (action f i j k)⟩
  · intro full T
    obtain ⟨u,v,w,a,b,c,eq⟩ := full fun i j k => T (i,j,k)
    refine ⟨pack u v w a b c,?_⟩
    funext ⟨i,j,k⟩
    exact (action _ i j k).trans (eq i j k).symm

theorem zero_iff_spans {a b c r : ℕ} :
    Aug a b c r 0 0 0 ↔ CriticalTensor.Spans a b c r := by
  constructor
  · rintro ⟨F,detect⟩
    refine ⟨F.x,F.y,F.z,fun T => ?_⟩
    obtain ⟨u,v,w,_,_,_,eq⟩ := (detect_iff_full F).mp detect T
    exact ⟨u,v,w,fun i j k => by simpa using eq i j k⟩
  · rintro ⟨x,y,z,onto⟩
    let F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) ℂ :=
      ⟨x,y,z,0,0,0,0,0,0⟩
    refine ⟨F,(detect_iff_full F).mpr (fun T => ?_)⟩
    obtain ⟨u,v,w,eq⟩ := onto T
    exact ⟨u,v,w,0,0,0,fun i j k => by simpa [F] using eq i j k⟩

end CriticalAugmented

namespace CriticalAugmented

/-- Interchange the first and second axes, together with their partial tangent counts. -/
theorem swap_first_second {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug b a c r β α γ := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T j i k)
  refine ⟨v,u,w,m,l,n,fun j i k => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  abel

/-- Interchange the last two axes, together with their partial tangent counts. -/
theorem swap_last_two {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug a c b r α γ β := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T i k j)
  refine ⟨u,w,v,l,n,m,fun i k j => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm]
  abel

theorem split_second {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug a b₁ c r₁ α₁ (β+r₂) γ₁) (two : Aug a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug a b c₁ r₁ α₁ β₁ (γ+r₂)) (two : Aug a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented

namespace CriticalAugmented

/-- On a one-dimensional first factor, the ordinary points and the extra
row and column fibers cover the matrix outside one rectangle. One first-axis
fiber for each position of the remaining rectangle suffices. -/
theorem matrix_leaf {b c r α β γ : ℕ} (room : (b-r-γ)*(c-r-β)≤α) :
    Aug 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord t.val
      z := fun t => coord t.val
      ay := fun t => coord (r+γ+t.val/cols)
      az := fun t => coord (r+β+t.val%cols)
      bx := fun _ _ => 1
      bz := fun t => coord (r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0
  by_cases jr : j.val<r
  · exact (row j k).symm.trans (ordinaryRow ⟨j.val,jr⟩ k)
  by_cases jg : j.val<r+γ
  · let t : Fin γ := ⟨j.val-r,by omega⟩
    have index : r+t.val=j.val := by dsimp [t]; omega
    have h := extraRow t k
    change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (r+t.val) x*H i x k)=0 at h
    rwa [index,row] at h
  by_cases kr : k.val<r
  · exact (col j k).symm.trans (ordinaryCol ⟨k.val,kr⟩ j)
  by_cases kb : k.val<r+β
  · let t : Fin β := ⟨k.val-r,by omega⟩
    have index : r+t.val=k.val := by dsimp [t]; omega
    have h := extraCol t j
    change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (r+t.val) x*H i j x)=0 at h
    rwa [index,col] at h
  let y : Fin rows := ⟨j.val-(r+γ),by have := j.isLt; dsimp [rows]; omega⟩
  let z : Fin cols := ⟨k.val-(r+β),by have := k.isLt; dsimp [cols]; omega⟩
  let t : Fin α := ⟨(finProdFinEquiv (y,z)).val,(finProdFinEquiv (y,z)).isLt.trans_le room⟩
  have positive : 0<cols := Nat.zero_lt_of_lt z.isLt
  have ri : r+γ+t.val/cols=j.val := by
    change r+γ+(z.val+cols*y.val)/cols=j.val
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt z.isLt,Nat.zero_add]
    dsimp [y]
    omega
  have ci : r+β+t.val%cols=k.val := by
    change r+β+(z.val+cols*y.val)%cols=k.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
    dsimp [z]
    omega
  have h := remaining t 0
  change (∑ x : Fin b,∑ q : Fin c,coord (r+γ+t.val/cols) x*coord (r+β+t.val%cols) q*H 0 x q)=0 at h
  rwa [ri,ci,cell] at h

end CriticalAugmented

namespace CriticalAugmented

/-- A small configuration whose six partials detect all twelve coordinates. -/
private def tiny : Factors (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0) ℂ where
  x i := i.elim0
  y i := i.elim0
  z i := i.elim0
  ay := ![![1,0], ![0,1], ![1,1]]
  az := ![![1,0,0], ![0,1,0], ![0,0,1]]
  bx := ![![1,0], ![0,1], ![1,1]]
  bz := ![![1,1,0], ![1,0,1], ![0,1,1]]
  cx i := i.elim0
  cy i := i.elim0

theorem two_two_three : Aug 2 2 3 0 3 3 0 := by
  refine ⟨tiny, ?_⟩
  intro H _ _ _ A B _
  have a00 := A 0 0
  have a01 := A 0 1
  have a10 := A 1 0
  have a11 := A 1 1
  have a20 := A 2 0
  have a21 := A 2 1
  have b00 := B 0 0
  have b01 := B 0 1
  have b10 := B 1 0
  have b11 := B 1 1
  have b20 := B 2 0
  have b21 := B 2 1
  simp [tiny, Fin.sum_univ_succ] at a00 a01 a10 a11 a20 a21 b00 b01 b10 b11 b20 b21
  simp only [a00, a01, a10, add_zero, zero_add] at b00 b01 b10
  simp only [b10, zero_add] at a21
  simp only [a21, a10, a11, add_zero, zero_add] at b11 b21
  simp only [b21, add_zero] at a20
  simp only [b00, a20, b10, add_zero, zero_add] at b20
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [a00, a01, a10, a11, a20, a21, b00, b01, b10, b11, b20, b21]

end CriticalAugmented

/- Integer slopes for three-factor tangent spans.

Let m be the number of ordinary samples per unit of the third dimension.
It suffices to construct panels of width two and three. For each width,
first construct the transverse dimensions 2m and 2m+1 from a 2 by 3 base
and repeated 2 by 2 panels. Width three uses the explicit 2 by 2 by 3
partial configuration from the augmented induction. Extra rows and columns
are supplied by unit slices. Finally, add the panels and convert any
remaining first-axis fibers to ordinary samples. -/

namespace CriticalAugmented.Bands

/-- Repeat one block on the first axis. Ordinary points in any other block
contribute full first-axis fibers here. -/
theorem repeat_first {a b c r α β γ n : ℕ} (hn : 0 < n)
    (h : Aug a b c r (α+r*(n-1)) β γ) :
    Aug (a*n) b c (r*n) α (β*n) (γ*n) := by
  induction n generalizing α with
  | zero => omega
  | succ n ih =>
    by_cases nz : n=0
    · subst n
      simpa using h
    have pos : 0 < n := by omega
    have branch : Aug a b c r (α+r*n) β γ := by simpa using h
    have eq : α+r+r*(n-1)=α+r*n := by
      rw [Nat.add_assoc,Nat.add_comm r (r*(n-1)),← Nat.mul_succ, show (n-1).succ=n by omega]
    have old := ih pos (α:=α+r) (by rw [eq]; exact branch)
    simpa only [Nat.mul_succ] using split_first (α:=α) old branch

theorem repeat_third {a b c r α β γ n : ℕ} (hn : 0 < n)
    (h : Aug a b c r α β (γ+r*(n-1))) :
    Aug a b (c*n) (r*n) (α*n) (β*n) γ :=
  swap_last_two (swap_first_second
    (repeat_first (α:=γ) hn (swap_first_second (swap_last_two h))))

private theorem panelTwo : Aug 2 2 3 2 1 0 0 := by
  have one : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  exact split_first (α:=1) (r₁:=1) (r₂:=1) one one

private theorem crossTwo : Aug 2 2 2 0 0 2 2 := by
  have l : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  have r : Aug 1 2 2 0 0 2 0 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=0) (r₂:=0) l r

private theorem panelThree : Aug 3 2 3 3 0 0 0 := by
  have one : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=1) (r₂:=2) one panelTwo

private theorem crossThree : Aug 3 2 2 0 0 3 3 :=
  swap_first_second (swap_last_two two_two_three)

/-- Start with a 2 by 3 panel. Append m−1 two-column panels carrying only
partial fibers, then repeat on the second axis to obtain the whole seed. -/
theorem seed {w p m : ℕ} (hm : 0 < m) (base : Aug w 2 3 w p 0 0)
    (cross : Aug w 2 2 0 0 w w) :
    Aug w (2*m) (2*m+1) (w*m) (p*m) 0 0 := by
  have strip : Aug w 2 (2*m+1) w p (w*(m-1)) 0 := by
    by_cases eq : m=1
    · subst m
      simpa using base
    have pos : 0 < m-1 := by omega
    have rest : Aug w 2 (2*(m-1)) 0 0 (w*(m-1)) w := by
      simpa using repeat_third (γ:=w) pos (r:=0) (α:=0) (β:=w) (a:=w) (b:=2) (c:=2)
        (by simpa using cross)
    have result := split_third (γ:=0) (r₁:=w) (r₂:=0) base (by simpa using rest :
      Aug w 2 (2*(m-1)) 0 0 (w*(m-1)) (0+w))
    simpa [show 3+2*(m-1)=2*m+1 by omega] using result
  have repeated := repeat_first (α:=0) hm (a:=2) (b:=w) (c:=2*m+1) (r:=w) (β:=p) (γ:=0)
    (by simpa using swap_first_second strip)
  simpa using swap_first_second repeated

/-- A basic panel has precisely as many tangent and fiber conditions
as ambient entries. -/
def Window (w a b m : ℕ) : Prop :=
  ∃ α : ℕ, α + m*(a+b+w-2) = a*b ∧ Aug w a b (w*m) α 0 0

theorem base_two {m : ℕ} (hm : 0 < m) : Window 2 (2*m) (2*m+1) m := by
  refine ⟨m,?_,by simpa using seed hm panelTwo crossTwo⟩
  rw [show 2*m+(2*m+1)+2-2=4*m+1 by omega]
  ring

theorem base_three {m : ℕ} (hm : 0 < m) : Window 3 (2*m) (2*m+1) m := by
  refine ⟨0,?_,by simpa using seed hm panelThree crossThree⟩
  rw [show 2*m+(2*m+1)+3-2=4*m+2 by omega]
  ring

end CriticalAugmented.Bands

namespace CriticalAugmented.Bands

/-- Extend the long side by d. The new panel uses only partial fibers.
Each of its w single slices has m covered rows and one independent
first-axis fiber at every remaining cell. -/
theorem Window.pad {w a b m : ℕ} (h : Window w a b m) (hw : 2 ≤ w)
    (ha : m ≤ a) (d : ℕ) : Window w a (b+d) m := by
  obtain ⟨α,e,main⟩ := h
  have unit : Aug 1 a d 0 ((a-m)*d) 0 m := matrix_leaf (by simp)
  have strip : Aug w a d 0 ((a-m)*d) 0 (w*m) := by
    have p := repeat_first (n:=w) (α:=(a-m)*d) (a:=1) (b:=a) (c:=d)
      (r:=0) (β:=0) (γ:=m) (by omega) (by simpa using unit)
    simpa [Nat.mul_comm m w] using p
  refine ⟨α+(a-m)*d,?_,?_⟩
  · calc
      _ = (α+m*(a+b+w-2)) + (a-m+m)*d := by
        rw [show a+(b+d)+w-2 = a+b+w-2+d by omega]
        ring
      _ = _ := by rw [e,Nat.sub_add_cancel ha,mul_add]
  · exact split_third (γ:=0) (r₁:=w*m) (r₂:=0) main (by simpa only [Nat.zero_add] using strip :
      Aug w a d 0 ((a-m)*d) 0 (0+w*m))

theorem Window.flip {w a b m : ℕ} (h : Window w a b m) : Window w b a m := by
  obtain ⟨α,e,g⟩ := h
  exact ⟨α,by simpa only [Nat.add_comm a b,Nat.mul_comm a b] using e,swap_last_two g⟩

theorem Window.extend {w a b m : ℕ} (h : Window w (2*m) (2*m+1) m)
    (hw : 2 ≤ w) (ha : 2*m ≤ a) (hb : 2*m+1 ≤ b) : Window w a b m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  exact ((h.pad hw (by omega) j).flip.pad hw (by omega) i).flip

/-- Extra fibers do not diminish the span. -/
theorem increase {w a b r α β : ℕ} (h : Aug w a b r α 0 0) (le : α ≤ β) :
    Aug w a b r β 0 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin w) (Fin a) (Fin b) (Fin r) (Fin (α+d)) (Fin 0) (Fin 0) ℂ :=
    ⟨F.x,F.y,F.z,Fin.append F.ay 0,Fin.append F.az 0,F.bx,F.bz,F.cx,F.cy⟩
  refine ⟨G,?_⟩
  intro H x y z e u v
  apply detect H x y z _ u v
  intro t i
  simpa [G] using e (Fin.castAdd d t) i

/-- A first-axis fiber is the tangent at the same other two factors
with zero first factor. -/
theorem complete {w a b r α : ℕ} (h : Aug w a b r α 0 0) :
    Aug w a b (r+α) 0 0 0 := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin w) (Fin a) (Fin b) (Fin (r+α)) (Fin 0) (Fin 0) (Fin 0) ℂ :=
    ⟨Fin.append F.x 0,Fin.append F.y F.ay,Fin.append F.z F.az,
     fun t => t.elim0,fun t => t.elim0,F.bx,F.bz,F.cx,F.cy⟩
  refine ⟨G,?_⟩
  intro H x y z _ u v
  apply detect H _ _ _ _ u v
  · intro t i
    simpa [G] using x (Fin.castAdd α t) i
  · intro t j
    simpa [G] using y (Fin.castAdd α t) j
  · intro t k
    simpa [G] using z (Fin.castAdd α t) k
  · intro t i
    simpa [G] using x (Fin.natAdd r t) i

/-- All width-two and width-three panels have the required first-axis
fibers when the global count R meets the integer slope condition. -/
theorem panel {a b w m R : ℕ} (hm : 0 < m) (ha : 2*m ≤ a) (hb : 2*m+1 ≤ b)
    (hd : a*b-R ≤ m*(a+b-2)) (hw : w=2 ∨ w=3) :
    Aug w a b (w*m) (R-w*m) 0 0 := by
  have seed : Window w (2*m) (2*m+1) m := by
    rcases hw with rfl | rfl
    · exact base_two hm
    · exact base_three hm
  obtain ⟨α,e,f⟩ := seed.extend (by omega) ha hb
  apply increase f
  rw [show a+b+w-2=a+b-2+w by omega, Nat.mul_add,Nat.mul_comm m w] at e
  omega

end CriticalAugmented.Bands

namespace CriticalAugmented.Bands

/-- Join widths two and three to obtain any common width c. -/
theorem stack {a b c m R : ℕ} (hm : 0 < m) (ha : 2*m ≤ a) (hb : 2*m+1 ≤ b)
    (hd : a*b-R ≤ m*(a+b-2)) (hc : 2 ≤ c) (hr : c*m ≤ R) :
    Aug c a b (c*m) (R-c*m) 0 0 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases small : c ≤ 3
    · exact panel hm ha hb hd (by omega)
    let w := c-2
    have eq : w+2=c := by dsimp [w];omega
    have split : w*m+2*m=c*m := by rw [← add_mul,eq]
    have one := ih w (by dsimp [w];omega) (by dsimp [w];omega) (by omega)
    have two : Aug 2 a b (2*m) (R-2*m) 0 0 := panel hm ha hb hd (Or.inl rfl)
    have one' : Aug w a b (w*m) (R-c*m+2*m) 0 0 := by
      rw [show R-c*m+2*m=R-w*m by omega]
      exact one
    have two' : Aug 2 a b (2*m) (R-c*m+w*m) 0 0 := by
      rw [show R-c*m+w*m=R-2*m by omega]
      exact two
    have p := split_first (α:=R-c*m) (r₁:=w*m) (r₂:=2*m) one' two'
    rwa [eq,split] at p

end CriticalAugmented.Bands

namespace CriticalTensor

open CriticalAugmented

/-- Integer slope criterion, allowing unused points to supply extra fibers. -/
def Band (a b c r : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ 2*m ≤ a ∧ 2*m+1 ≤ b ∧ 2 ≤ c ∧ m*c ≤ r ∧ a*b-r ≤ m*(a+b-2)

theorem Band.aug {a b c r : ℕ} (h : Band a b c r) : Aug a b c r 0 0 0 := by
  obtain ⟨m,hm,ha,hb,hc,hr,hd⟩ := h
  rw [Nat.mul_comm] at hr
  have result := Bands.complete (Bands.stack hm ha hb hd hc hr)
  rw [Nat.add_sub_of_le hr] at result
  exact swap_last_two (swap_first_second result)

theorem spans_of_band {a b c r : ℕ}
    (ok : Band a b c r ∨ Band a c b r ∨ Band b c a r) : Spans a b c r := by
  apply zero_iff_spans.mp
  rcases ok with h|h|h
  · exact h.aug
  · exact swap_last_two h.aug
  · exact swap_first_second (swap_last_two h.aug)

/-- For ordered sides the eligible integer slope is automatically strictly
below half the first dimension. -/
theorem slope_bound {a b c r m : ℕ} (ha : 4 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (count : a*b*c ⌈/⌉ (a+b+c-2) = r) (hr : m*c ≤ r) : 2*m+1 ≤ a := by
  let N := a+b+c-2
  have np : 0 < N := by dsimp [N];omega
  by_contra! h
  have le : a ≤ 2*m := by omega
  have rp : 0 < r := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hr
  have strict : (r-1)*N < a*b*c := by
    by_contra! other
    have q : a*b*c ⌈/⌉ N ≤ r-1 := (ceilDiv_le_iff_le_mul np).mpr
      (by rwa [Nat.mul_comm (r-1) N] at other)
    change a*b*c ⌈/⌉ N = r at count
    omega
  have low : a*b*c*2 + 2*N ≤ 2*r*N := by
    calc
      _ ≤ a*b*c*2 + 2*(a*c) := by
        have ac : 3*c ≤ a*c := Nat.mul_le_mul_right _ (by omega)
        dsimp [N]
        omega
      _ = a*c*(2*b+2) := by ring
      _ ≤ 2*m*c*N := Nat.mul_le_mul (Nat.mul_le_mul_right _ le) (by dsimp [N]; omega)
      _ = 2*(m*c)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
  have eq : 2*r*N = (r-1)*N*2 + 2*N := by
    calc
      _ = 2*(r-1+1)*N := by rw [Nat.sub_add_cancel rp]
      _ = _ := by ring
  omega

/-- At the expected rank, divisibility by the largest dimension suffices. -/
theorem band_of_multiple {a b c r m : ℕ} (ha : 4 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (count : a*b*c ⌈/⌉ (a+b+c-2) = r) (hm : 0 < m) (eq : r=m*c) : Band a b c r := by
  have bound := slope_bound ha ab bc count (le_of_eq eq.symm)
  refine ⟨m,hm,by omega,by omega,by omega,le_of_eq eq.symm,?_⟩
  have pos : 0 < a+b+c-2 := by omega
  have le : a*b*c ≤ (a+b+c-2)*r := (ceilDiv_le_iff_le_mul pos).mp (le_of_eq count)
  have le' : a*b ≤ m*(a+b-2)+r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
    apply le.trans
    rw [eq,show a+b+c-2=(a+b-2)+c by omega]
    exact le_of_eq (by ring)
  omega

end CriticalTensor

/- Scalar interpolation with at most four vertices per base point. -/

namespace CriticalTensor.Gap

open _root_.CriticalTensor.Odd (slope denom)
open scoped Classical

def SparseControls (a m b : ℕ) : Prop :=
  ∃ x : Fin b → Fin a → ℂ, ∃ q : Fin b → ℂ, ∃ p : Fin b → Fin m → ℂ,
  (∀ t, Fintype.card {i // x t i ≠ 0} ≤ 4) ∧
  ∀ E : Fin a → ℂ, ∀ B C : Fin a → Fin m → ℂ,
  ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, x t i * q t * (denom (slope i) * (f t 1 - slope i * f t 0) +
      (g t 1 - slope i ^ 2 * g t 0))) = E i) ∧
    (∀ i j, (∑ t, x t i * ((f t 1 - slope i * f t 0) * p t j)) = B i j) ∧
    (∀ i j, (∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0) * p t j)) = C i j)

end CriticalTensor.Gap

/- Scalar interpolation with at most a−2 vertices per base point. -/

namespace CriticalTensor.Gap

open _root_.CriticalTensor.Odd (slope denom)
open scoped Classical

def CompactControls (a m b : ℕ) : Prop :=
  ∃ x : Fin b → Fin a → ℂ, ∃ q : Fin b → ℂ, ∃ p : Fin b → Fin m → ℂ,
  (∀ t, Fintype.card {i // x t i ≠ 0} ≤ a-2) ∧
  ∀ E : Fin a → ℂ, ∀ B C : Fin a → Fin m → ℂ,
  ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, x t i * q t * (denom (slope i) * (f t 1 - slope i * f t 0) +
      (g t 1 - slope i ^ 2 * g t 0))) = E i) ∧
    (∀ i j, (∑ t, x t i * ((f t 1 - slope i * f t 0) * p t j)) = B i j) ∧
    (∀ i j, (∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0) * p t j)) = C i j)

end CriticalTensor.Gap

/- # Sparse controls for the rectangular border

Cubic interpolation spends one point per four vertices. Each pair of
strip coordinates takes a point incident to just two vertices. In odd
dimension one extra point, incident to the first two vertices and the
last, coordinates the strip and corner conditions.
-/

namespace CriticalTensor.Gap

open scoped Classical

noncomputable section

private theorem support_le {a : ℕ} (x : Fin a → ℂ) (tag : Fin a → ℕ)
    (small : ∀ i, tag i < 4)
    (unique : ∀ i j, x i ≠ 0 → x j ≠ 0 → tag i = tag j → i = j) :
    Fintype.card {i // x i ≠ 0} ≤ 4 := by
  let f : {i // x i ≠ 0} → Fin 4 := fun i => ⟨tag i.val,small i.val⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (unique _ _ i.property j.property (congrArg Fin.val e))
  exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le

private def side (f : Fin 2 → ℂ) (x : ℂ) : ℂ := f 1 - x * f 0

private def corner (f g : Fin 2 → ℂ) (x : ℂ) : ℂ :=
  Odd.denom x * side f x + side g (x^2)

/-- The four scalar parameters give every polynomial of degree at most three. -/
private theorem cubic (z : Fin 4 → ℂ) (hz : Function.Injective z) (E : Fin 4 → ℂ) :
    ∃ f g : Fin 2 → ℂ, ∀ i, corner f g (z i) = E i := by
  have onto : Function.Surjective (Matrix.vandermonde z).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)))
  obtain ⟨c,hc⟩ := onto E
  let r := (c 1 - 2 * c 3)/3
  refine ⟨![-c 3,r],![r+3*c 3-c 2,c 0-2*r],?_⟩
  intro i
  rw [←congrFun hc i,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  simp only [Matrix.vandermonde_apply,corner,side,Odd.denom,Matrix.cons_val_zero,
    Matrix.cons_val_one,r]
  norm_num
  ring

private def group {a b : ℕ} (o : ℕ) (t : Fin b) (i : Fin a) : ℂ :=
  if o ≤ i.val ∧ (i.val-o)/4 = t.val then 1 else 0

private theorem group_small {a b : ℕ} (o : ℕ) (t : Fin b) :
    Fintype.card {i : Fin a // group o t i ≠ 0} ≤ 4 := by
  apply support_le _ (fun i => (i.val-o)%4) (fun _ => by omega)
  intro i j hi hj e
  simp [group] at hi hj
  apply Fin.ext
  omega

/-- Arbitrary corner values starting at vertex o, zero before it. -/
private theorem groups {a b : ℕ} (o : ℕ) (capacity : a ≤ o+4*b) (E : Fin a → ℂ) :
    ∃ f g : Fin b → Fin 2 → ℂ, ∀ i : Fin a,
      (∑ t, group o t i * corner (f t) (g t) (Odd.slope i)) = if i.val < o then 0 else E i := by
  let pos (t : Fin b) (j : Fin 4) := o + 4*t.val + j.val
  let z (t : Fin b) (j : Fin 4) : ℂ := (pos t j : ℂ)+1
  let val (t : Fin b) (j : Fin 4) : ℂ := if h : pos t j < a then E ⟨pos t j,h⟩ else 0
  have hz (t : Fin b) : Function.Injective (z t) := by
    intro i j he
    have h : pos t i = pos t j := by
      exact_mod_cast add_right_cancel (show (pos t i : ℂ)+1 = (pos t j : ℂ)+1 from he)
    exact Fin.ext (Nat.add_left_cancel h)
  choose f g hit using fun t => cubic (z t) (hz t) (val t)
  refine ⟨f,g,?_⟩
  intro i
  by_cases small : i.val < o
  · simp [group,small,Nat.not_le.mpr small]
  let t : Fin b := ⟨(i.val-o)/4,by omega⟩
  let j : Fin 4 := ⟨(i.val-o)%4,by omega⟩
  have good : pos t j = i.val := by dsimp [pos,t,j]; omega
  have weight : z t j = Odd.slope i := by simp [z,good,Odd.slope]
  have found : val t j = E i := by simp [val,good]
  rw [if_neg small,Finset.sum_eq_single t]
  · rw [←weight,hit,found]
    simp [group,t,le_of_not_gt small]
  · intro u _ ne
    have diff : (i.val-o)/4 ≠ u.val := fun h => ne (Fin.ext h.symm)
    simp [group,diff]
  · simp

private theorem affine {x y : ℂ} (ne : x ≠ y) (u v : ℂ) :
    ∃ f : Fin 2 → ℂ, side f x = u ∧ side f y = v := by
  let t := (v-u)/(x-y)
  refine ⟨![t,u+x*t],?_,?_⟩
  · change u+x*t-x*t=u
    ring
  · change u+x*t-y*t=v
    have ht : (x-y)*t = v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
    linear_combination ht

private def pair {a k : ℕ} (t : Fin k) (i : Fin a) : ℂ :=
  if i.val/2 = t.val then 1 else 0

private theorem pair_small {a k : ℕ} (t : Fin k) :
    Fintype.card {i : Fin a // pair t i ≠ 0} ≤ 4 := by
  apply support_le _ (fun i => i.val%2) (fun _ => by omega)
  intro i j hi hj e
  simp [pair] at hi hj
  apply Fin.ext
  omega

private theorem pairs {a k : ℕ} (enough : 2*k ≤ a) (z : Fin a → ℂ) (hz : Function.Injective z)
    (B : Fin a → ℂ) : ∃ f : Fin k → Fin 2 → ℂ, ∀ i,
      (∑ t, pair t i * side (f t) (z i)) = if i.val < 2*k then B i else 0 := by
  let lo (t : Fin k) : Fin a := ⟨2*t.val,by omega⟩
  let hi (t : Fin k) : Fin a := ⟨2*t.val+1,by omega⟩
  have diff (t : Fin k) : z (lo t) ≠ z (hi t) := hz.ne (by simp [lo,hi,Fin.ext_iff])
  choose f fst snd using fun t => affine (diff t) (B (lo t)) (B (hi t))
  refine ⟨f,?_⟩
  intro i
  by_cases small : i.val < 2*k
  · let t : Fin k := ⟨i.val/2,by omega⟩
    rw [if_pos small,Finset.sum_eq_single t]
    · have one : pair t i = 1 := if_pos rfl
      rw [one,one_mul]
      have e : i = lo t ∨ i = hi t := by simp only [Fin.ext_iff,lo,hi,t]; omega
      rcases e with e|e
      · exact e.symm ▸ fst t
      · exact e.symm ▸ snd t
    · intro u _ ne
      have h : i.val/2 ≠ u.val := fun h => ne (Fin.ext h.symm)
      simp [pair,h]
    · simp
  rw [if_neg small]
  apply Finset.sum_eq_zero
  intro t _
  have h : i.val/2 ≠ t.val := by omega
  simp [pair,h]

/-- Prescribe the two strip values at L, and the corner at slopes 1 and 2.
After eliminating the intercepts the determinant is -6L. -/
private theorem shared (L : ℂ) (nz : L ≠ 0) (ne1 : L ≠ 1) (ne2 : L ≠ 2)
    (R S B C : ℂ) :
    ∃ f g : Fin 2 → ℂ, corner f g 1 = R ∧ corner f g 2 = S ∧
      side f L = B ∧ side g (L^2) = C := by
  let u := (R-6*B-C)/(L-1)
  let v := (S-12*B-C)/(L-2)
  let t := (2*u-v)/L
  let s := (u-(L+1)*t)/6
  have hu : (L-1)*u = R-6*B-C := mul_div_cancel₀ _ (sub_ne_zero.mpr ne1)
  have hv : (L-2)*v = S-12*B-C := mul_div_cancel₀ _ (sub_ne_zero.mpr ne2)
  have ht : L*t = 2*u-v := mul_div_cancel₀ _ nz
  have hs : 6*s+(L+1)*t = u := by dsimp only [s]; ring
  have hs' : 12*s+(L+2)*t = v := by linear_combination 2 * hs - ht
  refine ⟨![s,B+L*s],![t,C+L^2*t],?_,?_,?_,?_⟩
  · change (1+1)*(1+2)*(B+L*s-1*s) + (C+L^2*t-1^2*t) = R
    linear_combination (L-1)*hs + hu
  · change (2+1)*(2+2)*(B+L*s-2*s) + (C+L^2*t-2^2*t) = S
    linear_combination (L-2)*hs' + hv
  · change B+L*s-L*s=B
    ring
  · change C+L^2*t-L^2*t=C
    ring

private theorem corner_only {a b : ℕ} (hb : a ≤ 4*b) : SparseControls a 0 b := by
  refine ⟨group 0,fun _ => 1,fun _ _ => 0,group_small 0,?_⟩
  intro E B C
  obtain ⟨f,g,hit⟩ := groups (b:=b) 0 (by omega) E
  refine ⟨f,g,?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  intro i
  simpa only [mul_one,corner,side,Nat.not_lt_zero,if_false] using hit i

/-- Index the base slots by any finite disjoint union of cardinality b. -/
private theorem one_reindex {a b : ℕ} {I : Type} [Fintype I]
    (count : Fintype.card I = b) (x : I → Fin a → ℂ) (q p : I → ℂ)
    (few : ∀ t, Fintype.card {i // x t i ≠ 0} ≤ 4)
    (work : ∀ E B C : Fin a → ℂ, ∃ f g : I → Fin 2 → ℂ,
      (∀ i, ∑ t, x t i * q t * corner (f t) (g t) (Odd.slope i) = E i) ∧
      (∀ i, ∑ t, x t i * (side (f t) (Odd.slope i) * p t) = B i) ∧
      (∀ i, ∑ t, x t i * (side (g t) (Odd.slope i ^ 2) * p t) = C i)) :
    SparseControls a 1 b := by
  let e : Fin b ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans count.symm)
  refine ⟨fun t => x (e t),fun t => q (e t),fun t _ => p (e t),fun t => few (e t),?_⟩
  intro E B C
  obtain ⟨f,g,hE,hB,hC⟩ := work E (fun i => B i 0) (fun i => C i 0)
  refine ⟨fun t => f (e t),fun t => g (e t),?_,?_,?_⟩
  · intro i
    exact (e.sum_comp (fun t => x t i * q t * corner (f t) (g t) (Odd.slope i))).trans (hE i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (f t) (Odd.slope i) * p t))).trans (hB i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (g t) (Odd.slope i ^ 2) * p t))).trans (hC i)

private theorem sep {a : ℕ} : Function.Injective (Odd.slope (a:=a)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast add_right_cancel (show (i.val : ℂ)+1 = j.val+1 from h)

private theorem sep2 {a : ℕ} : Function.Injective (fun i : Fin a => Odd.slope i ^ 2) := by
  intro i j h
  simp only [Odd.slope] at h
  have hnat : (i.val+1)^2 = (j.val+1)^2 := by exact_mod_cast h
  exact Fin.ext (Nat.add_right_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hnat))

private theorem even_strips {k b : ℕ} (hb : 2*k*3 ≤ 4*b) :
    SparseControls (2*k) 1 b := by
  let n := b-k
  have capacity : 2*k ≤ 0+4*n := by dsimp [n]; omega
  let I := Fin k ⊕ Fin n
  let x : I → Fin (2*k) → ℂ := Sum.elim pair (group 0)
  let q : I → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  let p : I → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  have count : Fintype.card I = b := by
    simp only [I,Fintype.card_sum,Fintype.card_fin,n]
    omega
  apply one_reindex count x q p
  · rintro (t|t)
    · exact pair_small t
    exact group_small 0 t
  intro E B C
  obtain ⟨f,g,hit⟩ := groups 0 capacity E
  obtain ⟨u,hu⟩ := pairs (k:=k) le_rfl Odd.slope sep B
  obtain ⟨v,hv⟩ := pairs (k:=k) le_rfl _ sep2 C
  refine ⟨Sum.elim u f,Sum.elim v g,?_,?_,?_⟩
  · intro i
    simp only [I,x,q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,
      zero_mul,mul_one,Finset.sum_const_zero,zero_add,hit,Nat.not_lt_zero,if_false]
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_one,
      mul_zero,Finset.sum_const_zero,add_zero,hu,if_pos i.isLt]
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_one,
      mul_zero,Finset.sum_const_zero,add_zero,hv,if_pos i.isLt]

private theorem odd_strips {k b : ℕ} (hk : 2 ≤ k)
    (hb : (2*k+1)*3 ≤ 4*b) : SparseControls (2*k+1) 1 b := by
  let n := b-k-1
  have capacity : 2*k+1 ≤ 2+4*n := by dsimp [n]; omega
  let I := Fin k ⊕ Unit ⊕ Fin n
  let w (i : Fin (2*k+1)) : ℂ := if i.val < 2 ∨ i.val = 2*k then 1 else 0
  let x : I → Fin (2*k+1) → ℂ := Sum.elim pair (Sum.elim (fun _ => w) (group 2))
  let q : I → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  let p : I → ℂ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))
  have count : Fintype.card I = b := by
    simp only [I,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,n]
    omega
  apply one_reindex count x q p
  · rintro (t|_|t)
    · exact pair_small t
    · apply support_le w (fun i => min i.val 2) (fun _ => by omega)
      intro i j hi hj e
      simp [w] at hi hj
      apply Fin.ext
      omega
    exact group_small 2 t
  intro E B C
  let i₀ : Fin (2*k+1) := ⟨0,by omega⟩
  let i₁ : Fin (2*k+1) := ⟨1,by omega⟩
  let last : Fin (2*k+1) := ⟨2*k,by omega⟩
  have h₀ : Odd.slope i₀ = 1 := by simp [Odd.slope,i₀]
  have h₁ : Odd.slope i₁ = 2 := by norm_num [Odd.slope,i₁]
  have nz : Odd.slope last ≠ 0 := by
    unfold Odd.slope
    exact_mod_cast (by omega : last.val + 1 ≠ 0)
  have ne1 : Odd.slope last ≠ 1 := h₀ ▸ sep.ne (show last ≠ i₀ by simp [last,i₀,Fin.ext_iff]; omega)
  have ne2 : Odd.slope last ≠ 2 := h₁ ▸ sep.ne (show last ≠ i₁ by simp [last,i₁,Fin.ext_iff])
  obtain ⟨f,g,at₀,at₁,atB,atC⟩ :=
    shared (Odd.slope last) nz ne1 ne2 (E i₀) (E i₁) (B last) (C last)
  obtain ⟨F,G,hit⟩ := groups 2 capacity (fun i => E i - w i * corner f g (Odd.slope i))
  obtain ⟨u,hu⟩ := pairs (k:=k) (by omega) Odd.slope sep (fun i => B i - w i * side f (Odd.slope i))
  obtain ⟨v,hv⟩ := pairs (k:=k) (by omega) _ sep2 (fun i => C i - w i * side g (Odd.slope i ^ 2))
  refine ⟨Sum.elim u (Sum.elim (fun _ => f) F),
    Sum.elim v (Sum.elim (fun _ => g) G),?_,?_,?_⟩
  · intro i
    simp only [I,x,q,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,mul_one,Finset.sum_const_zero,zero_add,hit]
    split
    next hi =>
      have e : i=i₀ ∨ i=i₁ := by simp only [i₀,i₁,Fin.ext_iff]; omega
      have wi : w i = 1 := if_pos (Or.inl hi)
      rw [wi,one_mul,add_zero]
      rcases e with rfl|rfl
      · rw [h₀,at₀]
      · rw [h₁,at₁]
    ring
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,mul_one,Finset.sum_const_zero,add_zero,hu]
    split
    · ring
    next hi =>
      have e : i=last := Fin.ext (by dsimp [last]; omega)
      rw [e,atB]
      simp [w,last]
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,mul_one,Finset.sum_const_zero,add_zero,hv]
    split
    · ring
    next hi =>
      have e : i=last := Fin.ext (by dsimp [last]; omega)
      rw [e,atC]
      simp [w,last]

/-- Interpolate all values with at most four active vertices per point. -/
theorem sparse {a m b : ℕ} (ha : 6 ≤ a) (hm : m ≤ 1) (hb : a*(2*m+1) ≤ 4*b) :
    SparseControls a m b := by
  obtain rfl|rfl : m=0 ∨ m=1 := by omega
  · exact corner_only (by simpa using hb)
  let k := a/2
  obtain h|h : a=2*k ∨ a=2*k+1 := by dsimp [k]; omega
  · rw [h] at hb ⊢
    exact even_strips hb
  · rw [h] at hb ⊢
    exact odd_strips (by omega) hb

end
end CriticalTensor.Gap

/- # Interpolation on a selected set of rows of a Cauchy matrix

Multiplying by the first denominator and subtracting the value at a
selected node removes the first column. After rescaling, the remaining
system is another Cauchy interpolation problem on one fewer node.
-/

namespace CriticalTensor.Gap

private lemma remove_node (a b x y w : ℂ)
    (hab : b-a ≠ 0) (hx : b+x ≠ 0) (hy : b+y ≠ 0) :
    w*(b+y)/(b-a)/(b+x)*(a+x) - w*(b+y)/(b-a)/(b+y)*(a+y) =
      w/(b+x)*(x-y) := by
  field_simp
  ring

/-- Any collection of at most n rows can be prescribed independently. -/
theorem cauchy {n a : ℕ} (u : Fin n → ℂ) (x : Fin a → ℂ)
    (hu : Function.Injective u) (hx : Function.Injective x) (hn : ∀ i j, u j+x i ≠ 0)
    (s : Fin a → Prop) [DecidablePred s] (hs : Fintype.card {i // s i} ≤ n)
    (T : Fin a → ℂ) : ∃ v : Fin n → ℂ, ∀ i, s i → (∑ j, v j/(u j+x i)) = T i := by
  induction n generalizing s T with
  | zero =>
    refine ⟨0,fun i hi => ?_⟩
    have pos : 0 < Fintype.card {i // s i} := Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    omega
  | succ n ih =>
    by_cases empty : ¬ ∃ k, s k
    · exact ⟨0,fun i hi => False.elim (empty ⟨i,hi⟩)⟩
    obtain ⟨k,hk⟩ := not_not.mp empty
    have smaller : Fintype.card {i // s i ∧ i ≠ k} < Fintype.card {i // s i} := by
      apply Fintype.card_lt_of_injective_not_surjective (fun i => ⟨i.val,i.property.1⟩)
      · exact fun i j he => Subtype.ext (congrArg (fun t : {i // s i} => t.val) he)
      · intro onto
        obtain ⟨i,hi⟩ := onto ⟨k,hk⟩
        exact i.property.2 (congrArg Subtype.val hi)
    let B (i : Fin a) := T i*(u 0+x i)
    obtain ⟨w,hw⟩ := ih (fun j => u j.succ) (hu.comp (Fin.succ_injective n))
      (fun i j => hn i j.succ) (fun i => s i ∧ i ≠ k) (by omega)
      (fun i => (B i-B k)/(x i-x k))
    let v (j : Fin n) := w j*(u j.succ+x k)/(u j.succ-u 0)
    let A (i : Fin a) := (∑ j, v j/(u j.succ+x i))*(u 0+x i)
    refine ⟨Fin.cons (B k-A k) v,?_⟩
    intro i hi
    have diff : A i-A k = B i-B k := by
      by_cases same : i = k
      · simp [same]
      have h := congrArg (fun t => t*(x i-x k)) (hw i ⟨hi,same⟩)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.ne same))] at h
      refine Eq.trans ?_ h
      dsimp only [A]
      rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        remove_node _ _ _ _ _ (sub_ne_zero.mpr (hu.ne (Fin.succ_ne_zero j)))
          (hn i j.succ) (hn k j.succ)
    apply mul_right_cancel₀ (hn i 0)
    rw [Fin.sum_univ_succ,add_mul,div_mul_cancel₀ _ (hn i 0)]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change B k-A k+A i = B i
    linear_combination diff

end CriticalTensor.Gap

/- # Width-two borders at the terminal rectangular gap

At c=b+a−3, the two regular interior lengths are 1 and a−2. Reverse
their order, placing the slope x on the single coordinate and the
point indicators on the longer strip. After imposing the two moment
equations, the short strip has corner coefficient
(x+A)(x+B)/(2x), where A and B are the two terminal slopes.
The coefficients on the long strip form a weighted Cauchy matrix.
For a ≥ 6 the four active vertices fit in the long strip.
Transposing the solution gives the rectangular border at the
dimension bound a(2b−1)/4.
-/

namespace CriticalTensor.Gap

open _root_.CriticalTensor.Odd (slope slope_add_ne denom denom_ne)
open CubicLift

noncomputable section

variable {n : ℕ}

/-- The last two parameters are the roots of the quadratic used in
the moment calculation. Only the other n evaluations contribute. -/
theorem truncate (T : Fin (n+1+1) → ℂ) :
    (∑ t, T t * coeff (short:=n) (long:=1) t) =
      ∑ j : Fin n, T (low 1 j) * coeff (low 1 j) := by
  have ht : Fin.last (n+1) = top n 1 := by ext; simp [top]
  have hp : (Fin.last n).castSucc = pen n 1 := by ext; simp [pen]
  have eq (j : Fin n) : j.castSucc.castSucc = low 1 j := rfl
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [ht,hp,eq,coeff,sub_self,mul_zero,zero_mul,add_zero]

/-- Response of the corner to an entry of the long strip. -/
def response (i : Fin (n+1+1)) (j : Fin n) : ℂ :=
  coeff (low 1 j) / (slope (low 1 j) + slope i)

/-- Response of the corner to the sole entry of the short strip. -/
def factor (i : Fin (n+1+1)) : ℂ :=
  slope (pen n 1) + slope (top n 1) +
    coeff (short:=n) (long:=1) i / (slope i + slope i)

theorem factor_ne (i : Fin (n+1+1)) : factor i ≠ 0 := by
  have h : factor i * (slope i + slope i) =
      (slope i + slope (pen n 1)) * (slope i + slope (top n 1)) := by
    rw [factor,add_mul,div_mul_cancel₀ _ (slope_add_ne i i)]
    unfold coeff
    ring
  exact left_ne_zero_of_mul (h ▸ mul_ne_zero (slope_add_ne i (pen n 1)) (slope_add_ne i (top n 1)))

theorem response_sum (i : Fin (n+1+1)) :
    (∑ j : Fin n, response i j * y i j) =
      coeff (short:=n) (long:=1) i / (slope i + slope i) := by
  let T (t : Fin (n+1+1)) : ℂ :=
    if i=t then 1 / (slope t + slope i) else 0
  calc
    _ = ∑ j : Fin n, T (low 1 j) * coeff (low 1 j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [T,y,response]
      split <;> ring
    _ = _ := by rw [← truncate]; simp [T,ite_mul,Finset.sum_ite_eq]; ring

/-- After fixing both strips, the resulting corner is a linear
combination of the short entry and the Cauchy evaluations. -/
theorem corner_value (i : Fin (n+1+1)) (B : Fin 1 → ℂ) (C : Fin n → ℂ)
    (T : Fin (n+1+1) → ℂ)
    (h : ∀ j, T (low 1 j)*(slope (low 1 j) + slope i) = C j + B 0*y i j) :
    (∑ t, T t*coeff (short:=n) (long:=1) t) + (slope (pen n 1)+slope (top n 1))*B 0 =
      factor i * B 0 + ∑ j, response i j * C j := by
  have each (j : Fin n) :
      T (low 1 j) * coeff (low 1 j) = response i j * C j + response i j * y i j * B 0 := by
    have et := (eq_div_iff (slope_add_ne (low 1 j) i)).mpr (h j)
    rw [et,response]
    ring
  rw [truncate,Finset.sum_congr rfl (fun j _ => each j),Finset.sum_add_distrib,
    ← Finset.sum_mul,response_sum,factor]
  ring

theorem regular_weights (hn : 2 ≤ n) (i : Fin (n+1+1)) (B : Fin 1 → ℂ) (C : Fin n → ℂ) :
    ∃ U : Fin (n+1+1) → ℂ,
    (∑ t, U t*(slope t-slope i)*(slope t^2-slope i^2)) =
      factor i * B 0 + ∑ j, response i j * C j ∧
    (∀ j : Fin 1, (∑ t, U t*(slope t-slope i)*(z t j-z i j)) = B j) ∧
    ∀ j : Fin n, (∑ t, U t*(y t j-y i j)*(slope t^2-slope i^2)) = C j := by
  obtain ⟨T,lo,_⟩ := assign hn i B C (B 0)
  obtain ⟨W,early,zero,first,second⟩ := moments (long:=1) hn T (B 0)
  obtain ⟨U,w₁,w₂⟩ := variations (short:=n) (long:=1) i W zero
  refine ⟨U,?_,?_,?_⟩
  · rw [w₁ (fun t => slope t ^ 2),second]
    exact corner_value i B C T lo
  · intro j
    have eq : j=0 := Subsingleton.elim _ _
    subst j
    simpa [z] using (w₁ slope).trans first
  · intro j
    rw [w₂ (fun t => y t j),first]
    have sum : (∑ t, W t * ((slope t + slope i) * y t j)) =
        W (low 1 j) * (slope (low 1 j)+slope i) := by simp [y,mul_ite]
    rw [sum,early (low 1 j) (by dsimp [low];omega),lo]
    ring

end
end CriticalTensor.Gap

namespace CriticalTensor.Gap

open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne)
open CubicLift
open scoped Classical

variable {n m b : ℕ}

/-- A base point uses only its own support. Interpolating the response
there lets the two strips recover the four scalar degrees of freedom
even though the short strip has only one regular coordinate. -/
theorem lift_response (x : Fin b → Fin (n+1+1) → ℂ) (q : Fin b → ℂ)
    (small : ∀ t, Fintype.card {i // x t i ≠ 0} ≤ n) :
    ∃ l : Fin b → Fin n → ℂ, ∀ t i, x t i ≠ 0 →
      (∑ j, response i j*l t j) = factor i / denom (slope i) * q t := by
  have inj : Function.Injective (fun j : Fin n => slope (low 1 j)) := by
    intro i j h
    exact Fin.ext (congrArg Fin.val (slope_inj h))
  choose V hv using fun t => cauchy (fun j : Fin n => slope (low 1 j))
    (slope (a:=n+1+1)) inj slope_inj (fun _ _ => slope_add_ne _ _)
    (fun i => x t i ≠ 0) (small t) (fun i => factor i / denom (slope i) * q t)
  refine ⟨fun t j => V t j / coeff (low 1 j),?_⟩
  intro t i hit
  rw [← hv t i hit]
  apply Finset.sum_congr rfl
  intro j _
  have h := coeff_ne (low 1 j) (by dsimp [low];omega)
  unfold response
  field_simp

theorem effect (x : Fin b → ℂ) (q : Fin b → ℂ) (l : Fin b → Fin n → ℂ)
    (i : Fin (n+1+1))
    (fit : ∀ t, x t ≠ 0 → (∑ j, response i j*l t j) = factor i / denom (slope i) * q t)
    (f g : Fin b → ℂ) :
    factor i * (∑ t, x t * (f t * q t)) +
      (∑ j, response i j * (∑ t, x t * (g t * l t j))) =
      factor i / denom (slope i) * (∑ t, x t*q t*(denom (slope i)*f t + g t)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : x t=0
  · simp [h]
  have e : (∑ j, response i j * (x t * (g t * l t j))) =
      x t * g t * (factor i / denom (slope i) * q t) := by
    rw [← fit t h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  have dn := denom_ne i
  field_simp

theorem correct (i : Fin (n+1+1)) (B E F : ℂ) (C G : Fin n → ℂ)
    (h : factor i * F + (∑ j, response i j * G j) =
      factor i / denom (slope i) *
        (denom (slope i) / factor i * (factor i*B + (∑ j, response i j*C j) - E))) :
    factor i*(B-F) + (∑ j, response i j*(C j - G j)) = E := by
  rw [← mul_assoc,div_mul_div_cancel₀ (denom_ne i), div_self (factor_ne i), one_mul] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination -h

end CriticalTensor.Gap

namespace CriticalTensor.Gap

open _root_.CriticalTensor.Odd (slope denom)
open CubicLift
open scoped Classical

/-- The short interior is placed on the last axis. On each base point
the long coordinates interpolate only at the active vertices. -/
theorem solve {n m b : ℕ} (hn : 2 ≤ n) (ctrl : CompactControls (n+1+1) m b) :
    ∃ x : Fin b → Fin (n+1+1) → ℂ, ∃ l : Fin b → Fin (n+m) → ℂ, ∃ r : Fin b → Fin (1+m) → ℂ,
    ∀ E : Fin (n+1+1) → ℂ, ∀ B : Fin (n+1+1) → Fin (1+m) → ℂ, ∀ C : Fin (n+1+1) → Fin (n+m) → ℂ,
    ∃ U : Fin (n+1+1) → Fin (n+1+1) → ℂ, ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, U i t*(slope t-slope i)*(slope t ^ 2-slope i ^ 2)) = E i) ∧
    (∀ i j, (∑ t, U i t*(slope t-slope i)*(cols t j-cols i j)) +
      (∑ t, x t i*((f t 1-slope i*f t 0)*r t j)) = B i j) ∧
    ∀ i j, (∑ t, U i t*(rows t j-rows i j)*(slope t ^ 2-slope i ^ 2)) +
      (∑ t, x t i*((g t 1-slope i ^ 2*g t 0)*l t j)) = C i j := by
  obtain ⟨x,q,p,small,control⟩ := ctrl
  obtain ⟨l,fit⟩ := lift_response x q small
  refine ⟨x,fun t => Fin.append (l t) (p t),
    fun t => Fin.append (fun _ : Fin 1 => q t) (p t),?_⟩
  intro E B C
  let B₀ (i : Fin (n+1+1)) := B i (Fin.castAdd m (0 : Fin 1))
  let C₀ (i : Fin (n+1+1)) (j : Fin n) := C i (Fin.castAdd m j)
  let K (i : Fin (n+1+1)) :=
    denom (slope i) / factor i * (factor i*B₀ i + (∑ j, response i j*C₀ i j) - E i)
  obtain ⟨f,g,h₀,h₁,h₂⟩ := control K
    (fun i j => B i (Fin.natAdd 1 j)) (fun i j => C i (Fin.natAdd n j))
  let F (i : Fin (n+1+1)) := ∑ t, x t i * ((f t 1 - slope i*f t 0)*q t)
  let G (i : Fin (n+1+1)) (j : Fin n) :=
    ∑ t, x t i * ((g t 1 - slope i ^ 2*g t 0)*l t j)
  choose U corner left right using fun i =>
    regular_weights hn i (fun _ => B₀ i - F i) (fun j => C₀ i j - G i j)
  refine ⟨U,f,g,?_,?_,?_⟩
  · intro i
    rw [corner]
    apply correct i (B₀ i) (E i) (F i) (C₀ i) (G i)
    have eq := effect (fun t => x t i) q l i (fun t => fit t i)
      (fun t => f t 1 - slope i*f t 0) (fun t => g t 1 - slope i ^ 2*g t 0)
    rw [h₀] at eq
    exact eq
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · have ht : t=0 := Subsingleton.elim _ _
      subst t
      simp only [cols,Fin.append_left]
      rw [left]
      exact sub_add_cancel _ _
    · simpa only [cols,Fin.append_right,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using h₁ i t
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simp only [rows,Fin.append_left]
      rw [right]
      exact sub_add_cancel _ _
    · simpa only [rows,Fin.append_right,sub_self,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
        using h₂ i t

end CriticalTensor.Gap

namespace CriticalTensor.Gap

open BorderConstruction CubicLift
open _root_.CriticalTensor.Odd (slope)

/-- Transpose the two rectangular axes, including their base vectors. -/
theorem flip {a b c h r s : ℕ} (witness : RectBorder a b c h r s) :
    RectBorder a c b h r s := by
  obtain ⟨X,Y,Z,x,y,z,h⟩ := witness
  refine ⟨X,Z,Y,x,z,y,?_⟩
  intro T
  obtain ⟨U,V,W,v,w,e⟩ := h (fun i j k => T i k j)
  refine ⟨U,W,V,w,v,?_⟩
  intro i j k hit
  rw [e i k j hit.symm]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- Reverse the orientation inside the construction so that the slope
coordinate lies on the side of length one. -/
theorem from_controls {n m r : ℕ} (hn : 2 ≤ n) (ctrl : CompactControls (n+1+1) m r) :
    RectBorder (n+1+1) (1+m) (n+m) 2 r (n+1+1) := by
  apply flip
  obtain ⟨x,l,r,prepare⟩ := Gap.solve hn ctrl
  refine ⟨fun t i => if t=i then 1 else 0, first, last, x,l,r,?_⟩
  intro T
  let D (i : Fin (n+1+1)) := Rectangular.rectResidual (first i) (last i) (T i)
  let E (i : Fin (n+1+1)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (n+1+1)) (j : Fin (1+m)) := D i (.inl 1) (.inr j)
  let C (i : Fin (n+1+1)) (j : Fin (n+m)) := D i (.inr j) (.inl 1)
  obtain ⟨U,f,g,he,hl,hr⟩ := prepare E B C
  let A (i : Fin (n+1+1)) := T i - patch (U i) - strip x l r f g i
  have fill (i : Fin (n+1+1)) : ∃ V : Side (n+m) → ℂ, ∃ W : Side (1+m) → ℂ,
      ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A i u v = V u * last i v + first i u * W v := by
    refine Rectangular.recover (A i) rfl rfl ?_ ?_ ?_
    · dsimp only [A]
      rw [Rectangular.rectResidual_sub,Rectangular.rectResidual_sub,strip_corner,patch_formula]
      change E i - (∑ t, U i t * (slope t-slope i) * (slope t ^ 2-slope i ^ 2)) - 0 = 0
      rw [he,sub_self,sub_zero]
    · intro j
      dsimp only [A]
      rw [Rectangular.rectResidual_sub,Rectangular.rectResidual_sub,strip_left,patch_formula,sub_sub]
      exact sub_eq_zero.mpr (hl i j).symm
    · intro j
      dsimp only [A]
      rw [Rectangular.rectResidual_sub,Rectangular.rectResidual_sub,strip_right,patch_formula,sub_sub]
      exact sub_eq_zero.mpr (hr i j).symm
  choose V W good using fill
  refine ⟨fun t i => U i t,V,W,f,g,?_⟩
  intro i j p h
  have eq := good i j p h
  change T i j p - patch (U i) j p - strip x l r f g i j p =
    V i j * last i p + first i j * W i p at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [← mul_add]
  change T i j p = patch (U i) j p + V i j * last i p + first i j * W i p +
    strip x l r f g i j p
  linear_combination eq

/-- With a≥6 every support of size at most four fits in the long strip. -/
theorem border {a m r : ℕ} (ha : 6 ≤ a) (hm : m ≤ 1) (hr : a*(2*m+1) ≤ 4*r) :
    RectBorder a (1+m) (a-2+m) 2 r a := by
  have compact : CompactControls a m r := by
    obtain ⟨x,q,p,small,controls⟩ := sparse ha hm hr
    exact ⟨x,q,p,fun t => (small t).trans (by omega),controls⟩
  have eq : a-2+1+1 = a := by omega
  have h := from_controls (n:=a-2) (m:=m) (r:=r) (by omega) (by rwa [eq])
  rwa [eq] at h

end CriticalTensor.Gap

namespace CriticalTensor.Gap

/-- For t additional pairs of adjacent interior coordinates, the cost
is exactly t additional full groups of a samples. -/
theorem extend {a b c r : ℕ} (ha : 2 ≤ a) (w : RectBorder a b c 2 r a) (t : ℕ) :
    RectBorder a (b+2*t) (c+2*t) 2 (r+a*t) a := by
  induction t with
  | zero => simpa using w
  | succ t ih =>
    simpa only [Nat.mul_succ,← Nat.add_assoc] using rect_border_step ha ih

/-- The excess in the dimension formula for the terminal gap is a(2a−5). -/
theorem capacity {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) :
    a*(2*b-1) ≤ 4*RectTail.rank a b (a-3) := by
  let N := a+b+(b+(a-3))-2
  have pos : 0 < N := by dsimp [N];omega
  have cap : a*b*(b+(a-3)) ≤ N*RectTail.rank a b (a-3) :=
    (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have id : N*(a*(2*b-1)) + a*(2*a-5) = 4*(a*b*(b+(a-3))) := by
    obtain ⟨x,hx⟩ : ∃ x, a=x+4 := ⟨a-4,by omega⟩
    obtain ⟨y,hy⟩ : ∃ y, b=y+1 := ⟨b-1,by omega⟩
    rw [show N=2*x+2*y+5 by dsimp [N];omega,
      show 2*b-1=2*y+1 by omega,show 2*a-5=2*x+3 by omega,
      show a-3=x+1 by omega,hx,hy]
    ring
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ N*(a*(2*b-1))+a*(2*a-5) := Nat.le_add_right _ _
    _ = _ := id
    _ ≤ 4*(N*RectTail.rank a b (a-3)) := Nat.mul_le_mul_left _ cap
    _ = _ := by ring

/-- A width-two border at the dimension bound for the gap c=b+a−3.
No divisibility assumptions on either side or on the budget are needed. -/
theorem sharp {a b r : ℕ} (ha : 6 ≤ a) (hb : 1 ≤ b) (hr : a*(2*b-1) ≤ 4*r) :
    RectBorder a b (b+(a-3)) 2 r a := by
  let m := (b-1)%2
  let t := (b-1)/2
  have split : b=1+m+2*t := by dsimp [m,t];omega
  have tail : a*(2*m+1)+4*(a*t) ≤ 4*r := by
    rw [show 2*b-1=2*m+1+4*t by omega] at hr
    refine le_trans (le_of_eq ?_) hr
    ring
  have enough : a*t ≤ r := by omega
  have room : a*(2*m+1) ≤ 4*(r-a*t) := by omega
  have seed := border (m:=m) ha (by dsimp [m];omega) room
  have result := extend (by omega) seed t
  rw [← split, show a-2+m+2*t=b+(a-3) by omega, Nat.sub_add_cancel enough] at result
  exact result

/-- A seed tangent span propagates by adding two to each long dimension. -/
theorem grow {a b : ℕ} (ha : 6 ≤ a) (hb : a ≤ b)
    (base : Spans a b (b+(a-3)) (RectTail.rank a b (a-3))) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+(a-3)) (RectTail.rank a b (a-3) + a*t) := by
  rw [show b+2*t+(a-3)=b+(a-3)+2*t by omega]
  exact rect_grow a b (b+(a-3)) 2 _ a t base (sharp ha (by omega) (capacity (by omega) (by omega))) (cross_width_two a (by omega))

end CriticalTensor.Gap

/- # Geometry of the deficit levels

Write c=b+a−3. The rank denominator is 2c+1. At fixed positive
deficit d, the interval for rounding the rank becomes an interval
for the product ab. Translating the two endpoints separately gives
the exact criterion and sharp bounds below.
-/

namespace DeficitCensus

open CriticalTensor.RectTail

private theorem price (d q c : ℕ) :
    (2*q+d)*c ⌈/⌉ (2*c+1) = q ↔ d*c ≤ q ∧ q ≤ (d+2)*c := by
  have pos : 0 < 2*c+1 := by omega
  constructor
  · intro eq
    have fit := (ceilDiv_le_iff_le_mul pos).mp eq.le
    refine ⟨by nlinarith only [fit],?_⟩
    by_contra! bad
    have prev : (2*q+d)*c ≤ (2*c+1)*(q-1) := by
      have inc : q=q-1+1 := by omega
      rw [inc] at bad ⊢
      rw [Nat.add_sub_cancel]
      nlinarith only [bad]
    have := (ceilDiv_le_iff_le_mul pos).mpr prev
    omega
  · rintro ⟨lo,hi⟩
    apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by nlinarith only [lo]))
    by_contra! bad
    let r := (2*q+d)*c ⌈/⌉ (2*c+1)
    have fit : (2*q+d)*c ≤ (2*c+1)*r := (ceilDiv_le_iff_le_mul pos).mp le_rfl
    have less := Nat.mul_le_mul_left (2*c+1) (show r+1≤q by omega)
    nlinarith only [less,fit,hi]

theorem deficit_iff {d : ℕ} (hd : 0<d) (m c : ℕ) :
    m-2*(m*c ⌈/⌉ (2*c+1))=d ↔
      m%2=d%2 ∧ d*(2*c+1) ≤ m ∧ m < (d+2)*(2*c+1) := by
  rw [show d*(2*c+1)=2*(d*c)+d by ring,
    show (d+2)*(2*c+1)=2*((d+2)*c)+d+2 by ring]
  let q := (m-d)/2
  constructor
  · intro h
    have eq : m=2*q+d := by dsimp [q];omega
    have count : (2*q+d)*c ⌈/⌉ (2*c+1)=q := by rw [← eq];omega
    have := (price d q c).mp count
    omega
  · rintro ⟨par,lo,hi⟩
    have eq : m=2*q+d := by dsimp [q];omega
    rw [eq,(price d q c).mpr ⟨by omega,by omega⟩]
    omega

private theorem shift {a b k : ℕ} (ha : k≤a) (hb : k≤b) :
    (a-k)*(b-k)+k*a+k*b=a*b+k*k := by
  have x := Nat.sub_add_cancel ha
  have y := Nat.sub_add_cancel hb
  nlinarith only [congrArg₂ (fun u v : ℕ => u*v) x y,congrArg (k*·) x,congrArg (k*·) y]

/-- The lower comparison remains equivalent with truncated subtraction.
If a ≤ 2t then neither side can hold. -/
private theorem comparison {t a b : ℕ} (ht : 3≤t) (ha : 4≤a) (ab : a≤b) :
    t*(2*(b+(a-3))+1) ≤ a*b ↔ t*(4*t-5) ≤ (a-2*t)*(b-2*t) := by
  by_cases low : a≤2*t
  · have bound := Nat.mul_le_mul_left t (show 2*b+1 ≤ 2*(b+(a-3))+1 by omega)
    have less : a*b < t*(2*(b+(a-3))+1) := by
      nlinarith only [ht,bound,Nat.mul_le_mul_right b low]
    have pos := Nat.mul_pos (show 0<t by omega) (show 0<4*t-5 by omega)
    rw [Nat.sub_eq_zero_of_le low,zero_mul]
    omega
  have shifted := shift (show 2*t≤a by omega) (show 2*t≤b by omega)
  have ax := congrArg (t*·) (Nat.sub_add_cancel (show 3≤a by omega))
  have tx := congrArg (t*·) (Nat.sub_add_cancel (show 5≤4*t by omega))
  have id : t*(2*(b+(a-3))+1)+(a-2*t)*(b-2*t) = a*b+t*(4*t-5) := by
    nlinarith only [shifted,ax,tx]
  omega

/-- The exact arithmetic criterion for all ordered rectangles at deficit d. -/
theorem criterion {d a b : ℕ} (hd : 3≤d) (ha : 4≤a) (ab : a≤b) :
    a*b-2*rank a b (a-3)=d ↔
      (a*b)%2=d%2 ∧ d*(4*d-5) ≤ (a-2*d)*(b-2*d) ∧
      (a-(2*d+4))*(b-(2*d+4)) < (d+2)*(4*d+3) := by
  have high := comparison (show 3≤d+2 by omega) ha ab
  rw [show 4*(d+2)-5=4*d+3 by omega,show 2*(d+2)=2*d+4 by ring] at high
  unfold rank
  rw [show a+b+(b+(a-3))-2=2*(b+(a-3))+1 by omega,
    deficit_iff (by omega : 0<d),comparison hd ha ab]
  omega

theorem lower {d a b : ℕ} (hd : 3≤d) (ha : 4≤a) (ab : a≤b)
    (hit : a*b-2*rank a b (a-3)=d) : 2*d<a := by
  have pos := Nat.mul_pos (show 0<d by omega) (show 0<4*d-5 by omega)
  have bound := ((criterion hd ha ab).mp hit).2.1
  by_contra! small
  rw [Nat.sub_eq_zero_of_le small,zero_mul] at bound
  omega

end DeficitCensus

/- # The exact stopping rule for a shifted rectangle

Allow an arbitrary initial surplus e. Increasing the width by two
increases the surplus by the shifted short side x and the denominator
by four. This gives a single stopping rule even when x is below four.
-/

namespace CriticalTensor.Gap

open CriticalTensor.RectTail (rank)

theorem shift_price {d x y e : ℕ} (hd : 3≤d) (area : x*y+5*d=4*d*d+2*e) (j : ℕ) :
    let a := 2*d+x
    let b := 2*d+y+2*j
    let c := b+(a-3)
    let r := rank a b (a-3)
    (a*b-2*r=d ↔ e+x*j≤2*c) ∧
      (e+x*j≤2*c → r=c*d+e+x*j ∧ r*(2*c+1)=a*b*c+(e+x*j)) := by
  intro a b c r
  have den : a+b+c-2=2*c+1 := by dsimp only [c,a];omega
  have balance : a*b=d*(2*c+1)+2*(e+x*j) := by
    dsimp only [c,b,a]
    have sub:=congrArg (·*d) (show 2*d+x-3+3=2*d+x by omega)
    nlinarith only [area,sub]
  have law : a*b-2*r=d ↔ e+x*j≤2*c := by
    change a*b-2*(a*b*c ⌈/⌉ (a+b+c-2))=d ↔ _
    rw [den,DeficitCensus.deficit_iff (by omega : 0<d),balance,
      show d*(2*c+1)=2*(d*c)+d by ring,
      show (d+2)*(2*c+1)=2*(d*c)+d+4*c+2 by ring]
    omega
  refine ⟨law,?_⟩
  intro ok
  have eq := law.mpr ok
  have price : r=c*d+e+x*j := by
    rw [show d*(2*c+1)=2*(c*d)+d by ring] at balance
    omega
  refine ⟨price,?_⟩
  rw [price,balance]
  ring

theorem shift_span {d x y e : ℕ} (hd : 3≤d) (order : x≤y)
    (area : x*y+5*d=4*d*d+2*e)
    (seed : let a:=2*d+x
            let b:=2*d+y
            let c:=b+(a-3)
            Spans a b c (c*d+e))
    (j : ℕ) (fit : e+x*j≤2*(2*d+y+2*j+(2*d+x-3))) :
    let a:=2*d+x
    let b:=2*d+y+2*j
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  intro a b
  let u:=2*d+y
  have enough : e≤2*(u+(a-3)) := by
    by_cases lo : x≤3
    · have h := Nat.mul_le_mul_right y lo
      have hh : 5*d≤4*d*d := Nat.mul_le_mul_right _ (by omega)
      dsimp only [u,a]
      omega
    have h:=Nat.mul_le_mul_right j (show 4≤x by omega)
    dsimp only [u,a]
    omega
  have base : rank a u (a-3)=(u+(a-3))*d+e := by
    simpa only [a,u,Nat.mul_zero,Nat.add_zero] using
      ((shift_price hd area 0).2 (by simpa only [Nat.mul_zero,Nat.add_zero] using enough)).1
  have initial : Spans a u (u+(a-3)) (rank a u (a-3)) := by
    rw [base]
    exact seed
  have cost : rank a b (a-3) = rank a u (a-3)+a*j := by
    have h : rank a b (a-3)=(b+(a-3))*d+e+x*j := ((shift_price hd area j).2 fit).1
    rw [h,base,show b+(a-3)=u+(a-3)+2*j by dsimp [b,u];omega]
    dsimp only [a]
    ring
  rw [cost]
  exact grow (by omega) (by dsimp [a,u];omega) initial j

end CriticalTensor.Gap

/- # Three middle coordinates with no ordinary samples

Take one fiber for each row and each column, then compare consecutive
columns. Their first coordinates obey a geometric progression with ratio
i+2 on row i. A final fiber tests the sum of these coordinates in every
column, giving an invertible Vandermonde system.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem vandermonde_strip {n : ℕ} (hn : 1 ≤ n) : Aug n 3 n 0 (2*n-1) 0 (n+1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [show 2*(m+1)-1=(m+1)+m by omega]
    let e (i j : Fin (m+1)) : ℂ := if j=i then 1 else 0
    let col (j : Fin (m+1)) : Fin 3 → ℂ := ![1,(j.val:ℂ),1]
    let step (j : Fin m) : Fin 3 → ℂ := ![0,(j.val:ℂ)+1,1]
    let adj (j : Fin m) (k : Fin (m+1)) := e j.castSucc k - e j.succ k
    let row (i : Fin (m+1)) : Fin 3 → ℂ := ![(i.val:ℂ)+1,1,0]
    let last : Fin 1 → Fin 3 → ℂ := fun _ => ![1,0,0]
    let F : Factors (Fin (m+1)) (Fin 3) (Fin (m+1)) (Fin 0)
        (Fin ((m+1)+m)) (Fin 0) (Fin ((m+1)+1)) ℂ :=
      ⟨0,0,0,Fin.append col step,Fin.append e adj,0,0,
       Fin.append e (fun _ => 1),Fin.append row last⟩
    refine ⟨F,?_⟩
    intro H _ _ _ ha _ hc
    have r (i j : Fin (m+1)) : ((i.val:ℂ)+1)*H i 0 j + H i 1 j = 0 := by
      simpa [F,row,Fin.append_left,Fin.sum_univ_three,e,ite_mul,Finset.sum_ite_eq'] using
        hc (Fin.castAdd 1 i) j
    have c (i j : Fin (m+1)) : H i 0 j + (j.val:ℂ)*H i 1 j + H i 2 j = 0 := by
      simpa [F,col,Fin.append_left,Fin.sum_univ_three,e,mul_ite,ite_mul,Finset.sum_ite_eq'] using
        ha (Fin.castAdd m j) i
    have link (i : Fin (m+1)) (j : Fin m) :
        H i 0 j.succ = H i 0 j.castSucc * ((i.val:ℂ)+2) := by
      have h := ha (Fin.natAdd (m+1) j) i
      simp [F,step,Fin.append_right,adj,e,Fin.sum_univ_three,mul_sub,sub_mul,
        Finset.sum_sub_distrib,mul_ite,ite_mul,Finset.sum_ite_eq'] at h
      have cs := c i j.succ
      have cp := c i j.castSucc
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at cs
      simp only [Fin.val_castSucc] at cp
      linear_combination h - cp + cs - r i j.castSucc
    let u (i : Fin (m+1)) := H i 0 0
    let t (i : Fin (m+1)) := (i.val:ℂ)+2
    have series (i j : Fin (m+1)) : H i 0 j = u i * t i ^ j.val := by
      induction j using Fin.induction with
      | zero => simp [u]
      | succ j ih => rw [link i j,ih,Fin.val_succ,pow_succ,Fin.val_castSucc,mul_assoc]
    have hu : u = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f:=t)
      · intro i j h
        exact Fin.ext (Nat.cast_injective (add_right_cancel h))
      · intro j
        simpa [F,last,Fin.append_right,Fin.sum_univ_three,series] using
          hc (Fin.natAdd (m+1) 0) j
    funext i l j
    have first : H i 0 j = 0 := by rw [series,hu]; simp
    have second : H i 1 j = 0 := by simpa [first] using r i j
    have third : H i 2 j = 0 := by simpa [first,second] using c i j
    fin_cases l
    · exact first
    · exact second
    · exact third

end CriticalTensor.GapTransfers

/- # Empty square panels for ordinary augmented interpolation

Each three-position Vandermonde strip transfers one fiber between the
outside axes. Fill the unused middle positions with singletons. A square
with the correct fiber count can be appended any number of times to a
rectangle, keeping all ordinary samples on the original rectangle.
-/

namespace CriticalTensor.GapTransfers.Square30

open CriticalAugmented

/-- Exchange the outside axes, including their fiber counts. -/
theorem transpose {H B W r a b g : ℕ} (core : Aug H B W r a b g) :
    Aug W B H r g b a :=
  swap_first_second (swap_last_two (swap_first_second core))

private theorem repeat_middle {H B W a g : ℕ} (unit : Aug H B W 0 a 0 g) (k : ℕ) :
    Aug H (k*B) W 0 (k*a) 0 (k*g) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    refine ⟨⟨0,0,0,0,0,0,0,0,0⟩,?_⟩
    intro f _ _ _ _ _ _
    funext i j l
    exact Fin.elim0 j
  | succ k ih =>
    rw [Nat.succ_mul k B,Nat.succ_mul k a,Nat.succ_mul k g]
    exact split_second (β:=0) (r₁:=0) (r₂:=0) ih unit

/-- Split the middle width into budgets a and b. Each transferred fiber
uses two positions from a and one from b. Zero budgets are allowed. -/
theorem transfer {n a b M : ℕ} (hn : 1 ≤ n) (ha : 2*M ≤ a) (hb : M ≤ b) :
    Aug n (a+b) n 0 (a*n-M) 0 (b*n+M) := by
  have first : Aug n 1 n 0 n 0 0 := swap_first_second (matrix_leaf (by simp))
  have basic := repeat_middle (vandermonde_strip hn) M
  have firsts := repeat_middle first (a-2*M)
  have lasts := repeat_middle (transpose first) (b-M)
  simp only [Nat.mul_one,Nat.mul_zero] at firsts lasts
  have part := split_second (β:=0) (r₁:=0) (r₂:=0) basic firsts
  have whole := split_second (β:=0) (r₁:=0) (r₂:=0) part lasts
  have left : M*(2*n-1)+(a-2*M)*n=a*n-M := by
    have cost := congrArg (M*·) (Nat.sub_add_cancel (show 1 ≤ 2*n by omega))
    have padded := congrArg (·*n) (Nat.sub_add_cancel ha)
    apply Nat.eq_sub_of_add_eq
    nlinarith only [cost,padded]
  have right : M*(n+1)+(b-M)*n=b*n+M := by
    nlinarith only [congrArg (·*n) (Nat.sub_add_cancel hb)]
  have width : M*3+(a-2*M)+(b-M)=a+b := by omega
  simpa only [Nat.add_zero,width,left,right] using whole

/-- Move M first-axis fibers to the last axis. -/
theorem minus {n d x M : ℕ} (hn : 1 ≤ n) (hd : M ≤ d) (hx : 2*M ≤ d+x) :
    Aug n (2*d+x) n 0 ((d+x)*n-M) 0 (d*n+M) := by
  have result := transfer hn hx hd
  rwa [show d+x+d=2*d+x by omega] at result

/-- Reverse the transfer. This direction uses two positions per copy
from the d side of the middle budget. -/
theorem plus {n d x M : ℕ} (hn : 1 ≤ n) (hd : 2*M ≤ d) (hx : M ≤ d+x) :
    Aug n (2*d+x) n 0 ((d+x)*n+M) 0 (d*n-M) := by
  have result := transpose (transfer hn hd hx)
  rwa [show d+(d+x)=2*d+x by omega] at result

/-- Increase the first dimension by k copies of the last dimension.
The first-fiber count on each panel includes every original sample. -/
theorem rows {H B W r α γ A G : ℕ} (core : Aug H B W r α 0 γ)
    (panel : Aug W B W 0 A 0 G) (cost : α+r=A) (k : ℕ) :
    Aug (H+k*W) B W r α 0 (γ+k*G) := by
  subst A
  induction k with
  | zero => simpa using core
  | succ k ih =>
    rw [Nat.succ_mul k W,Nat.succ_mul k G,←Nat.add_assoc H,←Nat.add_assoc γ]
    exact split_first (α:=α) (r₁:=r) (r₂:=0) ih panel

/-- Increase the last dimension by k copies of the first dimension. -/
theorem columns {H B W r α γ A G : ℕ} (core : Aug H B W r α 0 γ)
    (panel : Aug H B H 0 A 0 G) (cost : γ+r=G) (k : ℕ) :
    Aug H B (W+k*H) r (α+k*A) 0 γ :=
  transpose (rows (transpose core) (transpose panel) cost k)

end CriticalTensor.GapTransfers.Square30

/- # A strip with two ordinary samples

First solve width three. The rows outside a small active rectangle
come in triples, each supplied by the order-three Vandermonde strip.
On the active rectangle, increasing the deficit by three adds six middle
positions. Increasing both the shift and the deficit by one adds three.
Three initial rectangles therefore suffice. Each later column needs
only ordinary partial fibers.
-/

namespace CriticalTensor.GapTransfers
open CriticalAugmented

namespace TwoRows

private theorem seed2 : Aug 2 7 3 2 11 0 0 := by
  have h1 : Aug 1 3 7 1 12 0 0 := matrix_leaf (by decide)
  have h2 : Aug 2 3 7 2 11 0 0 := split_first (α:=11) (r₁:=1) (r₂:=1) h1 h1
  exact (swap_last_two h2)

private theorem seed3 : Aug 4 9 3 2 14 0 8 := by
  have h1 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  have h2 : Aug 2 2 3 0 3 3 0 := two_two_three
  have h3 : Aug 2 3 3 1 3 0 2 :=
    split_third (γ:=2) (r₁:=1) (r₂:=0) (swap_last_two (swap_first_second h1)) (swap_last_two h2)
  have h4 : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
  have h5 : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
  have h6 : Aug 2 3 6 0 12 2 1 := split_first (α:=12) (r₁:=0) (r₂:=0) h4 h5
  have h7 : Aug 2 3 9 1 15 4 0 := split_third (γ:=0) (r₁:=1) (r₂:=0) (swap_last_two h3) h6
  have h8 : Aug 3 4 9 2 8 14 0 :=
    split_second (β:=14) (r₁:=1) (r₂:=1) (swap_first_second h7) (swap_first_second h7)
  exact (swap_last_two (swap_first_second h8))

private theorem seed4 : Aug 3 11 3 2 17 0 6 := by
  have h1 : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
  have h2 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
  have h3 : Aug 2 3 5 2 7 0 0 := split_first (α:=7) (r₁:=1) (r₂:=1) h2 h2
  have h4 : Aug 3 3 5 2 2 7 0 :=
    split_second (β:=7) (r₁:=0) (r₂:=2) (swap_first_second h1) (swap_first_second h3)
  have h5 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
  have h6 : Aug 2 3 3 0 6 0 2 := split_first (α:=6) (r₁:=0) (r₂:=0) h5 h5
  have h7 : Aug 3 3 3 0 1 2 6 :=
    split_third (γ:=6) (r₁:=0) (r₂:=0)
      (swap_first_second (swap_last_two (swap_first_second h5))) (swap_last_two (swap_first_second h6))
  have h8 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
  have h9 : Aug 2 3 3 0 3 0 4 := split_first (α:=3) (r₁:=0) (r₂:=0) h8 h8
  have h10 : Aug 3 3 3 0 2 3 4 :=
    split_second (β:=3) (r₁:=0) (r₂:=0)
      (swap_first_second (swap_last_two h8)) (swap_first_second h9)
  have h11 : Aug 3 3 6 0 4 10 2 :=
    split_third (γ:=2) (r₁:=0) (r₂:=0) (swap_last_two h7) (swap_last_two (swap_first_second h10))
  have h12 : Aug 3 3 11 2 6 17 0 := split_third (γ:=0) (r₁:=2) (r₂:=0) h4 h11
  exact (swap_last_two (swap_first_second h12))

private theorem stepSeed : Aug 2 6 3 0 9 2 2 := by
  have h1 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
  have h2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have h3 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  have h4 : Aug 2 2 2 0 0 2 2 := split_first (α:=0) (r₁:=0) (r₂:=0) h3 (swap_last_two h3)
  have h5 : Aug 2 2 3 0 1 2 2 :=
    split_third (γ:=2) (r₁:=0) (r₂:=0)
      (swap_first_second (swap_last_two (swap_first_second h2))) h4
  have h6 : Aug 2 2 6 0 2 4 2 := split_third (γ:=2) (r₁:=0) (r₂:=0) h5 h5
  have h7 : Aug 2 3 6 0 9 2 2 :=
    split_second (β:=2) (r₁:=0) (r₂:=0) (swap_first_second h1) (swap_first_second h6)
  exact (swap_last_two h7)

private theorem bothSeed : Aug 2 3 3 0 6 2 0 := by
  have h1 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
  have h2 : Aug 2 3 3 0 6 0 2 := split_first (α:=6) (r₁:=0) (r₂:=0) h1 h1
  exact (swap_last_two h2)

private theorem stepTile {h : ℕ} (hh : 2 ≤ h) :
    Aug h 6 3 0 9 2 (3*h-4) := by
  induction h,hh using Nat.le_induction with
  | base => exact stepSeed
  | succ k hk ih =>
    have row : Aug 1 6 3 0 9 0 3 := matrix_leaf (by decide)
    rw [show 3*(k+1)-4=3*k-4+3 by omega]
    exact split_first (α:=9) (r₁:=0) (r₂:=0) ih row

private theorem bothTile {h : ℕ} (hh : 2 ≤ h) :
    Aug h 3 3 0 6 2 (h-2) := by
  induction h,hh using Nat.le_induction with
  | base => exact bothSeed
  | succ k hk ih =>
    have row : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
    rw [show k+1-2=k-2+1 by omega]
    exact split_first (α:=6) (r₁:=0) (r₂:=0) ih row

private def Active (d x : ℕ) : Prop :=
  ∃ h n g : ℕ, 2 ≤ h ∧ h+3*n=2*d+x-2 ∧ g+2*n+2=d*h ∧
    Aug h (2*d+x) 3 2 (3*(d+x)-4) 0 g

private theorem step {d : ℕ} (old : Active d 3) : Active (d+3) 3 := by
  obtain ⟨h,n,g,hh,axes,fibers,block⟩ := old
  refine ⟨h,n+2,g+(3*h-4),hh,by omega,?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · have cut := split_second (β:=0) (r₁:=2) (r₂:=0) block (stepTile hh)
    rw [show 2*(d+3)+3=2*d+3+6 by omega,
      show 3*(d+3+3)-4=3*(d+3)-4+9 by omega]
    exact cut

private theorem initial {d : ℕ} (hd : 2 ≤ d) : Active d 3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases a : d=2
    · subst d; exact ⟨2,1,0,by decide,rfl,rfl,seed2⟩
    by_cases b : d=3
    · subst d; exact ⟨4,1,8,by decide,rfl,rfl,seed3⟩
    by_cases c : d=4
    · subst d; exact ⟨3,2,6,by decide,rfl,rfl,seed4⟩
    have h := step (ih (d-3) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ d)] at h

private theorem both {d x : ℕ} (hx : 3 ≤ x) (old : Active d x) :
    Active (d+1) (x+1) := by
  obtain ⟨h,n,g,hh,axes,fibers,block⟩ := old
  refine ⟨h,n+1,g+(h-2),hh,by omega,?_,?_⟩
  · rw [Nat.succ_mul d h]
    omega
  · have cut := split_second (β:=0) (r₁:=2) (r₂:=0) block (bothTile hh)
    rw [show 2*(d+1)+(x+1)=2*d+x+3 by omega,
      show 3*(d+1+(x+1))-4=3*(d+x)-4+6 by omega]
    exact cut

private theorem active {d x : ℕ} (hx : 3 ≤ x) (fit : x ≤ d+1) : Active d x := by
  induction x,hx using Nat.le_induction generalizing d with
  | base => exact initial (by omega)
  | succ x hx ih =>
    have h := both hx (ih (d:=d-1) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h

/-- Pad the three by three Vandermonde seed with partial fibers. -/
private theorem padded (a b : ℕ) :
    Aug 3 (3+a+b) 3 0 (4+3*a) 0 (5+3*b) := by
  have front (k : ℕ) : Aug 3 (3+k) 3 0 (4+3*k) 0 5 := by
    induction k with
    | zero =>
      exact swap_first_second (swap_last_two (swap_first_second
        (vandermonde_strip (by decide : 1 ≤ 3))))
    | succ k ih =>
      have col : Aug 3 1 3 0 3 0 0 := swap_first_second (matrix_leaf (by decide))
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact split_second (β:=0) (r₁:=0) (r₂:=0) ih col
  induction b with
  | zero => exact front a
  | succ k ih =>
    have col : Aug 3 1 3 0 0 0 3 := swap_first_second (matrix_leaf (by decide))
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact split_second (β:=0) (r₁:=0) (r₂:=0) (α₁:=4+3*a) (α₂:=0) ih col

private theorem fill {d x h g : ℕ} (hd : 2 ≤ d) (hx : 3 ≤ x)
    (block : Aug h (2*d+x) 3 2 (3*(d+x)-4) 0 g) (n : ℕ) :
    Aug (h+3*n) (2*d+x) 3 2 (3*(d+x)-4) 0 (g+n*(3*d+2)) := by
  induction n with
  | zero => simpa using block
  | succ n ih =>
    have tail := padded (d+x-2) (d-1)
    rw [show 3+(d+x-2)+(d-1)=2*d+x by omega,
      show 4+3*(d+x-2)=3*(d+x)-4+2 by omega,show 5+3*(d-1)=3*d+2 by omega] at tail
    rw [Nat.mul_succ 3 n,Nat.succ_mul n,← Nat.add_assoc,← Nat.add_assoc]
    exact split_first (α:=3*(d+x)-4) (r₁:=2) (r₂:=0) ih tail

end TwoRows

theorem two_rows_general {d x D : ℕ} (hx : 3 ≤ x) (fit : x ≤ d+1) (hw : 3 ≤ D) :
    Aug (2*d+x-2) (2*d+x) D 2 ((d+x)*D-4) 0 (d*(2*d+x-2)-2) := by
  induction D,hw using Nat.le_induction with
  | base =>
    obtain ⟨h,n,g,hh,axes,fibers,block⟩ := TwoRows.active hx fit
    have res := TwoRows.fill (by omega) hx block n
    have total : g+n*(3*d+2)+2=d*(2*d+x-2) := by
      nlinarith only [fibers,congrArg (d*·) axes]
    rwa [axes,show g+n*(3*d+2)=d*(2*d+x-2)-2 by omega,Nat.mul_comm 3 (d+x)] at res
  | succ D hD ih =>
    have large : 4 ≤ (d+x)*D := by
      exact (show 4 ≤ 5*3 by decide).trans (Nat.mul_le_mul (by omega) hD)
    have room : 2 ≤ d*(2*d+x-2) := by
      exact (show 2 ≤ 2*1 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
    have last : Aug (2*d+x-2) (2*d+x) 1 0 (d+x) 0 (d*(2*d+x-2)-2+2) := by
      rw [Nat.sub_add_cancel room]
      apply swap_last_two
      apply swap_first_second
      apply matrix_leaf
      rw [show 2*d+x-0-(d+x)=d by omega,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm]
    rw [Nat.mul_succ,show (d+x)*D+(d+x)-4=(d+x)*D-4+(d+x) by omega]
    exact split_third (γ:=d*(2*d+x-2)-2) (r₁:=2) (r₂:=0) ih last

theorem two_rows {d D : ℕ} (hd : 6 ≤ d) (hw : 3 ≤ D) :
    Aug (2*d+5-2) (2*d+5) D 2 ((d+5)*D-4) 0 (d*(2*d+5-2)-2) :=
  two_rows_general (by decide) (by omega) hw

end CriticalTensor.GapTransfers

/- # Reassembly at surplus two

Cut the longest dimension into two groups. Each receives one extra
ordinary point. Within a group of height h, every piece has the same
sum dh+1 of ordinary points and last-axis fibers. Repeating two kinds
of equal-width panels next to the core exhausts these fibers.
-/

namespace CriticalTensor.GapTransfers.SurplusTransfer

open CriticalAugmented

def total (d x y : ℕ) := (2*d+y)+(2*d+x)-3

def Panel (d x h t : ℕ) : Prop :=
  Aug h (2*d+x) (2*d+x-2) (t*h-1)
    ((d+x-t)*(2*d+x-2)-(t*h-1)) 0 ((d-t)*h+2)

def Core (d x h j D : ℕ) : Prop :=
  Aug h (2*d+x) D (j+1) ((d+x)*D-j-3) 0 (d*h-j)

def Half (d x y h : ℕ) : Prop :=
  Aug h (2*d+x) (2*d+y) (d*h+1) (d*(total d x y-h)+1) 0 0

theorem panel_room {d x h t : ℕ}
    (room : (t+1)*h-1 ≤ (d+x-(t+1))*(2*d+x-2)) :
    t*h-1 ≤ (d+x-t)*(2*d+x-2) := by
  have le := Nat.mul_le_mul_right (2*d+x-2) (show d+x-(t+1) ≤ d+x-t by omega)
  exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right h (Nat.le_succ t)) 1).trans (room.trans le)

/-- Append n copies without imposing positivity on either multiplicity. -/
private theorem repeat_panel {h a D L r s α β γ S : ℕ}
    (core : Aug h a D r α 0 (S-r))
    (part : Aug h a L s β 0 γ) (balance : γ+s=S)
    (n : ℕ) (fit : r+n*s ≤ S) :
    Aug h a (D+n*L) (r+n*s) (α+n*β) 0 (S-(r+n*s)) := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n s] at fit
    let g := S-(r+n*s+s)
    have left := ih (by omega)
    rw [show S-(r+n*s)=g+s by dsimp only [g];omega] at left
    rw [show γ=g+(r+n*s) by dsimp only [g];omega] at part
    have joined := split_third (γ:=g) (r₁:=r+n*s) (r₂:=s) left part
    rw [Nat.succ_mul n L,Nat.succ_mul n s,Nat.succ_mul n β,
      ← Nat.add_assoc D,← Nat.add_assoc r,← Nat.add_assoc α]
    exact joined

private theorem rates {d x h t L : ℕ}
    (ht : 1 ≤ t) (td : t ≤ d) (hh : 1 ≤ h)
    (room : t*h-1 ≤ (d+x-t)*L) :
    (d-t)*h+2+(t*h-1)=d*h+1 ∧
      (d+x-t)*L-(t*h-1)+(t*h-1)+t*L=(d+x)*L := by
  have full := Nat.mul_le_mul ht hh
  constructor
  · rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right h td
    omega
  · rw [Nat.sub_add_cancel room,←Nat.add_mul,Nat.sub_add_cancel (by omega : t≤d+x)]

private theorem price_identity {d x y : ℕ} (hx : 3 ≤ x)
    (area : x*y+5*d=4*d*d+4) :
    (d+x)*(2*d+y)=d*total d x y+d*(2*d+x-2)+4 := by
  have len : total d x y+3=(2*d+y)+(2*d+x) := by unfold total;omega
  have panel := Nat.sub_add_cancel (by omega : 2≤2*d+x)
  nlinarith only [area,congrArg (d*·) len,congrArg (d*·) panel]

/-- The i panels of slope t and k panels of slope t+1 restore the full
middle dimension. The only numerical restrictions on the choice of j
are the total width, the total slope and a positive core width. -/
theorem assemble_half {d x y h j D t i k : ℕ}
    (hx : 3 ≤ x) (ht : 1 ≤ t) (hd : t+1 ≤ d) (hh : 1 ≤ h)
    (cap : h ≤ total d x y) (area : x*y+5*d=4*d*d+4)
    (width : D+j*(2*d+x-2)=2*d+y) (pos : 1 ≤ D)
    (groups : i+k=j) (charge : i*t+k*(t+1)=d)
    (room : (t+1)*h-1 ≤ (d+x-(t+1))*(2*d+x-2))
    (core : Core d x h j D) (low : Panel d x h t) (high : Panel d x h (t+1)) :
    Half d x y h := by
  let L := 2*d+x-2
  let r := t*h-1
  let s := (t+1)*h-1
  let α := (d+x)*D-j-3
  let β := (d+x-t)*L-r
  let γ := (d+x-(t+1))*L-s
  have enough := Nat.mul_le_mul ht hh
  have more := Nat.mul_le_mul (show 1 ≤ t+1 by omega) hh
  have points : j+1+i*r+k*s=d*h+1 := by
    have a := congrArg (i*·) (Nat.sub_add_cancel (show 1≤t*h by omega))
    have b := congrArg (k*·) (Nat.sub_add_cancel (show 1≤(t+1)*h by omega))
    dsimp only [r,s]
    nlinarith only [a,b,groups,congrArg (·*h) charge]
  obtain ⟨left,first⟩ := rates ht (by omega : t ≤ d) hh (panel_room room)
  obtain ⟨right,second⟩ := rates (by omega : 1 ≤ t+1) hd hh room
  change β+r+t*L=(d+x)*L at first
  change γ+s+(t+1)*L=(d+x)*L at second
  have core_price : α+j+3=(d+x)*D := by
    have a := Nat.mul_le_mul_left i ht
    have b := Nat.mul_le_mul_left k (show 1≤t+1 by omega)
    have c := Nat.mul_le_mul_left (d+x) pos
    dsimp only [α]
    omega
  have all_price : α+i*β+k*γ+(d*h+1)+d*L+2=(d+x)*(2*d+y) := by
    change D+j*L=2*d+y at width
    nlinarith only [core_price,points,congrArg (i*·) first,congrArg (k*·) second,
      congrArg (·*L) charge,congrArg (·*((d+x)*L)) groups,congrArg ((d+x)*·) width]
  have price : α+i*β+k*γ=d*(total d x y-h)+1 := by
    have total_price := price_identity hx area
    change (d+x)*(2*d+y)=d*total d x y+d*L+4 at total_price
    rw [Nat.mul_sub d (total d x y) h]
    have := Nat.mul_le_mul_left d cap
    omega
  have base : Aug h (2*d+x) D (j+1) α 0 (d*h+1-(j+1)) := by
    rw [show d*h+1-(j+1)=d*h-j by omega]
    exact core
  have first_part : Aug h (2*d+x) L r β 0 ((d-t)*h+2) := low
  have last_part : Aug h (2*d+x) L s γ 0 ((d-(t+1))*h+2) := high
  have p := repeat_panel base first_part left i (by omega)
  have full := repeat_panel p last_part right k points.le
  have dim : D+i*L+k*L=2*d+y := by rw [Nat.add_assoc,← Nat.add_mul,groups];exact width
  rw [dim,points,price,Nat.sub_self] at full
  exact full

/-- Join complementary groups on the first axis and rotate the tensor. -/
theorem join {d x y h k : ℕ} (split : h+k=total d x y)
    (left : Half d x y h) (right : Half d x y k) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) := by
  unfold Half at left right
  rw [show total d x y-h=k by omega] at left
  rw [show total d x y-k=h by omega] at right
  have sum := split_first (α:=0) (r₁:=d*h+1) (r₂:=d*k+1)
    (by rw [Nat.zero_add];exact left : Aug h (2*d+x) (2*d+y) (d*h+1) (0+(d*k+1)) 0 0)
    (by rw [Nat.zero_add];exact right : Aug k (2*d+x) (2*d+y) (d*k+1) (0+(d*h+1)) 0 0)
  rw [split,show d*h+1+(d*k+1)=total d x y*d+2 by rw [←split];ring] at sum
  exact zero_iff_spans.mp (swap_last_two (swap_first_second sum))

theorem assemble {d x y : ℕ}
    (left : Half d x y (total d x y/2))
    (right : Half d x y (total d x y-total d x y/2)) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) :=
  join (by omega) left right

end CriticalTensor.GapTransfers.SurplusTransfer

/- # Broad ordinary panels at surplus two

After splitting the longest dimension into halves, a panel of width
2d+x−2 can carry t points per row except for one missing point.
The two-row groups have respectively 2t or 2t+2 points. A singleton
and a three-row group account for the parity of the height and rate.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace SurplusWide

/-- A group has two invariant sums. The first is unchanged at each
first-axis split, and the second adds across the groups. -/
private def Block (d x t h r : ℕ) : Prop :=
  ∃ a z, a+r=(d+x-t)*(2*d+x-2) ∧ z+2*r=(d+t)*h ∧
    Aug h (2*d+x) (2*d+x-2) r a 0 z

private theorem join {d x t h k r s : ℕ} (first : Block d x t h r)
    (second : Block d x t k s) (room : r+s ≤ (d+x-t)*(2*d+x-2)) :
    Block d x t (h+k) (r+s) := by
  obtain ⟨a,b,aa,ab,left⟩ := first
  obtain ⟨c,f,bc,bf,right⟩ := second
  let m := (d+x-t)*(2*d+x-2)-(r+s)
  rw [show a=m+s by dsimp [m];omega] at left
  rw [show c=m+r by dsimp [m];omega] at right
  refine ⟨m,b+f,Nat.sub_add_cancel room,?_,?_⟩
  · rw [Nat.mul_add (d+t)]
    omega
  exact split_first (α:=m) (r₁:=r) (r₂:=s) left right

private theorem singleton {d x t : ℕ} (hd : t ≤ d) : Block d x t 1 0 := by
  refine ⟨_,d+t,rfl,by omega,matrix_leaf ?_⟩
  rw [show 2*d+x-0-(d+t)=d+x-t by omega,Nat.sub_zero,Nat.sub_zero]
  exact le_rfl

/-- Extend a small block by middle positions of either orientation. -/
private theorem pad {n b c r a z p q : ℕ}
    (core : Aug n b c r a 0 z) (hp : n*(c-p) ≤ r) (hq : (n-q)*c ≤ r)
    (u v : ℕ) : Aug n (b+u+v) c r (a+p*u) 0 (z+q*v) := by
  have left (j : ℕ) : Aug n (b+j) c r (a+p*j) 0 z := by
    induction j with
    | zero => simpa using core
    | succ j ih =>
      have line : Aug n 1 c 0 p r 0 :=
        swap_first_second (matrix_leaf (by simpa using hp))
      rw [Nat.mul_succ,←Nat.add_assoc b,←Nat.add_assoc a]
      exact split_second (β:=0) (r₁:=r) (r₂:=0) (γ₁:=z) (γ₂:=0)
        ih (by rwa [Nat.zero_add])
  induction v with
  | zero => simpa using left u
  | succ v ih =>
    have line : Aug n 1 c 0 0 r q :=
      swap_first_second (matrix_leaf (by simpa using hq))
    rw [Nat.mul_succ q v,←Nat.add_assoc (b+u),←Nat.add_assoc z]
    exact split_second (β:=0) (r₁:=r) (r₂:=0) (α₁:=a+p*u) (α₂:=0)
      ih (by rwa [Nat.zero_add])

private theorem columns {n b c r a z f : ℕ} (core : Aug n b c r a 0 z)
    (room : n*(b-f) ≤ z+r) (j : ℕ) : Aug n b (c+j) r (a+f*j) 0 z := by
  induction j with
  | zero => simpa using core
  | succ j ih =>
    have column : Aug n b 1 0 f 0 (z+r) :=
      swap_last_two (swap_first_second (matrix_leaf (by simpa using room)))
    rw [Nat.mul_succ f j,←Nat.add_assoc c,←Nat.add_assoc a]
    exact split_third (γ:=z) (r₁:=r) (r₂:=0) (β₁:=0) (β₂:=0)
      ih column

private theorem pencil {n : ℕ} (hn : 1 ≤ n) : Aug 2 n n n 0 0 0 := by
  have run (k : ℕ) (hk : 1 ≤ k) (fit : k ≤ n) : Aug 2 k n k 0 (n-k) 0 := by
    have one : Aug 2 1 n 1 0 (n-1) 0 := swap_first_second (matrix_leaf (by simp))
    induction k,hk using Nat.le_induction with
    | base => exact one
    | succ k _ ih =>
      exact split_second (β:=n-(k+1)) (r₁:=k) (r₂:=1) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
        (by rw [show n-(k+1)+1=n-k by omega];exact ih (by omega))
        (by rwa [show n-(k+1)+k=n-1 by omega])
  simpa using run n hn le_rfl

private theorem pair {d x t s : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) (hd : t+2 ≤ d)
    (lo : t ≤ s) (hi : s ≤ t+1) : Block d x t 2 (2*s) := by
  let L := 2*d+x-2
  let M := d+x-t
  let u := 2*s+x-2*t
  let v := 2*(d+t)-4*s
  have width : 2*s+u+v=2*d+x := by dsimp [u,v];omega
  have base : Aug 2 (2*d+x) (2*s) (2*s) (s*u) 0 v := by
    have hit := pad (p:=s) (q:=1) (pencil (by omega : 1 ≤ 2*s)) (by omega) (by omega) u v
    simpa only [width,Nat.one_mul,Nat.zero_add] using hit
  have done := columns base (f:=M+s) (by dsimp [M,v];omega) (L-2*s)
  have len : 2*s+(L-2*s)=L := by dsimp [L];omega
  rw [len] at done
  refine ⟨_,v,?_,by dsimp [v];omega,done⟩
  change s*u+(M+s)*(L-2*s)+2*s=M*L
  have row : u+L+2=2*s+2*M := by dsimp [u,L,M];omega
  nlinarith only [congrArg (s*·) row,congrArg ((M+s)*·) len]

private theorem seed {b a z : ℕ} (sum : a+z+4=2*b) (low : 3 ≤ z) :
    Aug 3 b 3 3 a 0 z := by
  have point : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  have two : Aug 2 2 3 2 1 0 0 := split_first (α:=1) (r₁:=1) (r₂:=1) point point
  have base : Aug 3 2 3 3 0 0 0 := split_first (α:=0) (r₁:=1) (r₂:=2) point two
  by_cases even : a%2=0
  · have hit := pad (p:=2) (q:=2) base (by decide) (by decide) (a/2) (z/2)
    rwa [show 2+a/2+z/2=b by omega,show 0+2*(a/2)=a by omega,
      show 0+2*(z/2)=z by omega] at hit
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have left : Aug 3 2 3 0 3 3 1 :=
    split_first (α:=3) (r₁:=0) (r₂:=0) line two_two_three
  have right := swap_first_second (swap_last_two (swap_first_second left))
  have four : Aug 3 4 3 3 1 0 3 := split_second (β:=0) (r₁:=0) (r₂:=3) right base
  have hit := pad (p:=2) (q:=2) four (by decide) (by decide) (a/2) ((z-3)/2)
  rwa [show 4+a/2+(z-3)/2=b by omega,show 1+2*(a/2)=a by omega,
    show 3+2*((z-3)/2)=z by omega] at hit

private theorem triple {d x t : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t)
    (hd : t+2 ≤ d) (fit : 3*t ≤ d+2*x+2) : Block d x t 3 3 := by
  let L := 2*d+x-2
  let M := d+x-t
  let a := d+2*x+2-3*t
  let z := 3*(d+t)-6
  have core := seed (b:=2*d+x) (a:=a) (z:=z) (by dsimp [a,z];omega) (by dsimp [z];omega)
  have done := columns core (f:=M+1) (by dsimp [M,z];omega) (L-3)
  have len : 3+(L-3)=L := by dsimp [L];omega
  rw [len] at done
  refine ⟨_,z,?_,by dsimp [z];omega,done⟩
  change a+(M+1)*(L-3)+3=M*L
  have row : a+L=3*M := by dsimp [a,L,M];omega
  nlinarith only [row,congrArg ((M+1)*·) len]

private theorem chain {d x t w r : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) (hd : t+2 ≤ d)
    (start : Block d x t w r) (n e : ℕ) (within : e ≤ n)
    (room : r+n*(2*t)+2*e ≤ (d+x-t)*(2*d+x-2)) :
    Block d x t (w+n*2) (r+n*(2*t)+2*e) := by
  induction n generalizing e with
  | zero =>
    rw [show e=0 by omega]
    simpa using start
  | succ n ih =>
    rw [Nat.succ_mul n (2*t)] at room
    rw [Nat.succ_mul n 2,Nat.succ_mul n (2*t),← Nat.add_assoc w]
    cases e with
    | zero =>
      have before := ih 0 (by omega) (by omega)
      rw [show r+(n*(2*t)+2*t)+2*0=r+n*(2*t)+2*0+2*t by omega]
      exact join before (pair hx ht hd le_rfl (by omega)) (by omega)
    | succ e =>
      have before := ih e (by omega) (by omega)
      rw [show r+(n*(2*t)+2*t)+2*(e+1)=r+n*(2*t)+2*e+2*(t+1) by omega]
      exact join before (pair hx ht hd (by omega) le_rfl) (by omega)

private theorem build {d x t h : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) (hd : t+2 ≤ d)
    (fit : 3*t ≤ d+2*x+2) (hh : 4*t ≤ h)
    (room : t*h-1 ≤ (d+x-t)*(2*d+x-2)) : Block d x t h (t*h-1) := by
  have single := singleton (x:=x) (by omega : t ≤ d)
  have three := triple hx ht hd fit
  have full : 3 ≤ (d+x-t)*(2*d+x-2) := by
    have m := Nat.mul_le_mul (by omega : 1 ≤ d+x-t) (by omega : 3 ≤ 2*d+x-2)
    omega
  have restore {w r n e : ℕ} (start : Block d x t w r) (width : w+n*2=h)
      (price : r+2*e+1=w*t) (le : e ≤ n) : Block d x t h (t*h-1) := by
    have count : r+n*(2*t)+2*e=t*h-1 := by
      apply Nat.eq_sub_of_add_eq
      nlinarith only [price,congrArg (·*t) width]
    have result := chain hx ht hd start n e le (by rw [count];exact room)
    rwa [width,count] at result
  by_cases a : h%2=0
  · exact restore (n:=(h-4)/2) (e:=2*t-2) (join single three (by omega))
      (by omega) (by omega) (by omega)
  by_cases b : t%2=0
  · exact restore (n:=(h-3)/2) (e:=(3*t-4)/2) three (by omega) (by omega) (by omega)
  exact restore (n:=(h-1)/2) (e:=(t-1)/2) single (by omega) (by omega) (by omega)

end SurplusWide

/-- The same width works for every admissible rate, without any
parity hypothesis on the shift or on either of the two dimensions. -/
theorem surplus_wide {d x t h m : ℕ} (hx : 2 ≤ x) (ht : 1 ≤ t) (hd : t+2 ≤ d)
    (fit : 3*t ≤ d+2*x+2) (hh : 4*t ≤ h)
    (count : m+(t*h-1)=(d+x-t)*(2*d+x-2)) :
    Aug h (2*d+x) (2*d+x-2) (t*h-1) m 0 ((d-t)*h+2) := by
  obtain ⟨a,z,first,last,done⟩ := SurplusWide.build hx ht hd fit hh (by omega)
  have ample : 1 ≤ t*h := Nat.mul_pos ht (by omega)
  have monotone := Nat.mul_le_mul_right h (show t ≤ d by omega)
  rw [Nat.add_mul] at last
  rw [show a=m by omega,show z=(d-t)*h+2 by rw [Nat.sub_mul];omega] at done
  exact done

end CriticalTensor.GapTransfers

/- # A rectangle with one ordinary sample per active row

The first q rows use one tangent point each. All other rows use partial
fibers only. A point in one row contributes a first-axis fiber in every
other row, so the same count works on both sides of the row partition.
-/

namespace CriticalTensor.GapTransfers
open CriticalAugmented

theorem active30 {u l w q : ℕ} (hq : 1 ≤ q) (hu : q ≤ u) (hw : 2 ≤ w) (hl : 1 ≤ l) :
    Aug u (l*w+2) w q ((l*w+1-l)*w-q) 0 ((l+1)*(u-q)) := by
  let F := (l*w+1-l)*w
  have room : l+1 ≤ l*w := by
    have := Nat.mul_le_mul_left l hw
    omega
  have cost : (l*w+1)*(w-1)+1=F := by
    dsimp only [F]
    have a := congrArg ((l*w+1)*·) (show w-1+1=w by omega)
    have b := congrArg (·*w) (show l*w+1-l+l=l*w+1 by omega)
    nlinarith only [a,b]
  have single (p : ℕ) (hp : F ≤ p+1) : Aug 1 (l*w+2) w 1 p 0 0 := by
    apply matrix_leaf
    rw [Nat.sub_zero,Nat.sub_zero,show l*w+2-1=l*w+1 by omega]
    omega
  have active (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : F ≤ p+n) :
      Aug n (l*w+2) w n p 0 0 := by
    induction n,hn using Nat.le_induction generalizing p with
    | base => exact single p hp
    | succ n _ ih =>
      exact split_first (α:=p) (r₁:=n) (r₂:=1)
        (ih (p+1) (by omega)) (single (p+n) (by omega))
  have first := active q hq (F-q) (by omega)
  have empty : Aug 1 (l*w+2) w 0 (F-q+q) 0 (l+1) := by
    apply matrix_leaf
    rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show l*w+2-(l+1)=l*w+1-l by omega]
    change F ≤ F-q+q
    omega
  induction u,hu using Nat.le_induction with
  | base => simpa only [Nat.sub_self,Nat.mul_zero] using first
  | succ u hu ih =>
    rw [show u+1-q=u-q+1 by omega,Nat.mul_succ (l+1) (u-q)]
    exact split_first (α:=F-q) (r₁:=q) (r₂:=0) ih empty

/-- Attach the remaining middle positions. The q ordinary samples
supply their second-axis partial fibers on the remaining rectangle. -/
theorem active30_join {u l w q B α γ : ℕ}
    (hq : 1 ≤ q) (hu : q ≤ u) (hw : 2 ≤ w) (hl : 1 ≤ l)
    (hb : l*w+2 ≤ B) (ha : (l*w+1-l)*w-q ≤ α) (hg : (l+1)*(u-q) ≤ γ)
    (rest : Aug u (B-(l*w+2)) w 0 (α-((l*w+1-l)*w-q)) q (γ-(l+1)*(u-q))) :
    Aug u B w q α 0 γ := by
  have full := split_second (β:=0) (r₁:=q) (r₂:=0) (active30 hq hu hw hl)
    (by rw [Nat.zero_add];exact rest :
      Aug u (B-(l*w+2)) w 0 (α-((l*w+1-l)*w-q)) (0+q) (γ-(l+1)*(u-q)))
  rwa [Nat.add_sub_of_le hb,Nat.add_sub_of_le ha,Nat.add_sub_of_le hg] at full

end CriticalTensor.GapTransfers

/- # A square panel with one middle-axis fiber

For k greater than one use a width-two start. The middle-axis fiber
belongs to two active rows when the side is even and three when it is
odd. All other rows come in pairs with the same first-axis cost.
Every additional column is a matrix leaf.
-/

namespace CriticalTensor.GapTransfers
open CriticalAugmented

namespace BalancedTile30

private theorem middle {a b c p q y g h : ℕ}
    (start : Aug a b 2 0 p y g) (next : Aug a c 2 0 q y h) (n : ℕ) :
    Aug a (b+c*n) 2 0 (p+q*n) y (g+h*n) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    simp only [Nat.mul_succ,← Nat.add_assoc]
    exact split_second (β:=y) (r₁:=0) (r₂:=0) ih next

private theorem cube : Aug 2 2 2 0 2 1 1 := by
  have line : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  exact split_first (α:=2) (r₁:=0) (r₂:=0) (swap_last_two line) line

private theorem even {n p : ℕ} (hn : 1 ≤ n) (lo : n ≤ p) (hi : p ≤ 2*n) :
    Aug 2 (2*n) 2 0 p 1 (3*n-p) := by
  have less : Aug 2 2 2 0 1 1 2 :=
    swap_first_second (swap_last_two (swap_first_second cube))
  induction n,hn using Nat.le_induction generalizing p with
  | base =>
    obtain rfl | rfl : p=1 ∨ p=2 := by omega
    · exact less
    exact cube
  | succ n hn ih =>
    rw [Nat.mul_succ 2 n]
    by_cases top : p=2*(n+1)
    · have cut := split_second (β:=1) (r₁:=0) (r₂:=0)
        (ih (p:=p-2) (by omega) (by omega)) cube
      rwa [show p-2+2=p by omega,show 3*n-(p-2)+1=3*(n+1)-p by omega] at cut
    have cut := split_second (β:=1) (r₁:=0) (r₂:=0)
      (ih (p:=p-1) (by omega) (by omega)) less
    rwa [show p-1+1=p by omega,show 3*n-(p-1)+2=3*(n+1)-p by omega] at cut

private theorem threeOne : Aug 3 3 2 0 1 1 6 := by
  have u : Aug 3 3 1 0 1 0 6 := swap_last_two (swap_first_second (matrix_leaf (by decide)))
  exact split_third (γ:=6) (r₁:=0) (r₂:=0) u (swap_first_second u)

private theorem threeThree : Aug 3 3 2 0 3 1 3 := by
  have u : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have block := split_third (γ:=3) (r₁:=0) (r₂:=0)
    (swap_last_two (swap_first_second u)) (swap_last_two two_two_three)
  exact swap_first_second (swap_last_two (swap_first_second block))

private theorem fourTwo : Aug 3 4 2 0 2 1 7 := by
  have a : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
  have b : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
  have c : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
  have core := split_first (α:=4) (r₁:=0) (r₂:=0) b c
  have block := split_second (β:=2) (r₁:=0) (r₂:=0) (swap_first_second a) core
  exact swap_last_two (swap_first_second block)

private theorem twoTwo : Aug 3 2 2 0 2 1 2 := by
  have line : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  exact split_first (α:=2) (r₁:=0) (r₂:=0) cube line

private theorem odd {u p : ℕ} (hu : 3 ≤ u) (uo : u%2=1) (po : p%2=1)
    (lo : u ≤ 2*p) (hi : p ≤ u) :
    ∃ g, 2*g+3*p=5*u ∧ Aug 3 u 2 0 p 1 g := by
  by_cases equal : p=u
  · let j := (u-3)/2
    have size : 3+2*j=u := by dsimp [j];omega
    have h := middle threeThree twoTwo j
    rw [size] at h
    exact ⟨u,by omega,by rwa [equal]⟩
  let i := (u-p-2)/2
  let j := (p-1-2*i)/2
  have size : 3+4*i+2*j=u := by dsimp [j,i];omega
  have count : 1+2*i+2*j=p := by dsimp [j,i];omega
  have h := middle (middle threeOne fourTwo i) twoTwo j
  rw [size,count] at h
  exact ⟨6+7*i+2*j,by omega,h⟩

private theorem empty {u k : ℕ} (hk : 2 ≤ k) (fit : 2*k ≤ u+1) :
    Aug 2 u 2 0 (2*k-1) 0 (2*u-(2*k-1)) := by
  have first : Aug 2 1 2 0 2 0 0 := swap_first_second (matrix_leaf (by decide))
  have last : Aug 2 1 2 0 0 0 2 := swap_first_second (matrix_leaf (by decide))
  have h := middle (middle (swap_last_two two_two_three) first (k-2)) last (u-k-1)
  simpa only [Nat.one_mul,Nat.zero_mul,Nat.add_zero,show 3+(k-2)+(u-k-1)=u by omega,
    show 3+2*(k-2)=2*k-1 by omega,show 3+2*(u-k-1)=2*u-(2*k-1) by omega] using h

private theorem rows {a b p g h : ℕ}
    (start : Aug a b 2 0 p 1 g) (next : Aug 2 b 2 0 p 0 h) (n : ℕ) :
    Aug (a+2*n) b 2 0 p 1 (g+h*n) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    simp only [Nat.mul_succ,← Nat.add_assoc]
    exact split_first (α:=p) (r₁:=0) (r₂:=0) ih next

private theorem core {u k : ℕ} (hu : 2 ≤ u) (hk : 2 ≤ k)
    (room : u ≤ 2*(2*k-1)) (fit : 2*k ≤ u+1) :
    Aug u u 2 0 (2*k-1) 1 ((u-k)*u) := by
  let p := 2*k-1
  have hp : p+1=2*k := by dsimp [p];omega
  have front : ∃ a n g : ℕ, a+2*n=u ∧ 2*g+a*p+u=2*a*u ∧ Aug a u 2 0 p 1 g := by
    rcases Nat.mod_two_eq_zero_or_one u with e|e
    · have hn : 1 ≤ u/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hu
      have h := even (p:=p) hn (by omega) (by omega)
      rw [show 2*(u/2)=u by omega] at h
      exact ⟨2,(u-2)/2,3*(u/2)-p,by omega,by omega,h⟩
    · obtain ⟨g,cost,h⟩ := odd (u:=u) (p:=p) (by omega) e (by omega) room (by omega)
      exact ⟨3,(u-3)/2,g,by omega,by omega,h⟩
  obtain ⟨a,n,g,height,cost,start⟩ := front
  have balance : g+(2*u-p)*n=(u-k)*u := by
    have a₁ := congrArg (u*·) height
    have a₂ := congrArg (p*·) height
    have a₃ := congrArg (n*·) (show 2*u-p+p=2*u by omega)
    have a₄ := congrArg (u*·) (show u-k+k=u by omega)
    have a₅ := congrArg (u*·) hp
    nlinarith only [cost,a₁,a₂,a₃,a₄,a₅]
  have h := rows start (empty hk fit) n
  change Aug (a+2*n) u 2 0 p 1 (g+(2*u-p)*n) at h
  rwa [height,balance] at h

private theorem extend {u k b w : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (le : b ≤ w)
    (base : Aug u u b 0 (k*b-1) 1 ((u-k)*u)) :
    Aug u u w 0 (k*w-1) 1 ((u-k)*u) := by
  have col : Aug u u 1 0 k 0 ((u-k)*u) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    simp only [Nat.sub_zero,Nat.mul_comm u (u-k)]
    exact le_rfl
  induction w,le using Nat.le_induction with
  | base => exact base
  | succ w hw ih =>
    have pos : 1 ≤ k*w := by simpa using Nat.mul_le_mul hk (hb.trans hw)
    rw [Nat.mul_succ k w,show k*w+k-1=k*w-1+k by omega]
    exact split_third (γ:=(u-k)*u) (r₁:=0) (r₂:=0) ih col

end BalancedTile30

theorem balanced_tile30 {u w k : ℕ} (hw : 2 ≤ w) (hk : 1 ≤ k)
    (room : k=1 ∨ u ≤ 2*(2*k-1)) (fit : 2*k ≤ u+1) (hu : 2 ≤ u) :
    Aug u u w 0 (k*w-1) 1 ((u-k)*u) := by
  by_cases one : k=1
  · subst k
    have col : Aug u u 1 0 (1*1-1) 1 ((u-1)*u) :=
      swap_last_two (swap_first_second (matrix_leaf (by simp)))
    exact BalancedTile30.extend (by decide) (by decide) (by omega) col
  have base := BalancedTile30.core hu (by omega : 2 ≤ k) (by omega) fit
  rw [Nat.mul_comm 2 k] at base
  exact BalancedTile30.extend hk (by decide) hw base

end CriticalTensor.GapTransfers

/- # Repetition of the two-point row group

Each group of L rows contributes two tangent points and dL−2 last-axis
fibers. The sum of ordinary points and first-axis fibers is fixed.
Consequently the starting block can have any feasible number of points.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

private theorem repeat_two_rows {d A D H L q F : ℕ}
    (start : Aug H A D q (F-q) 0 (d*H+1-q))
    (group : Aug L A D 2 (F-2) 0 (d*L-2))
    (positive : 2 ≤ d*L) (enough : q ≤ d*H+1) (i : ℕ) (room : q+2*i ≤ F) :
    Aug (H+L*i) A D (q+2*i) (F-(q+2*i)) 0 (d*(H+L*i)+1-(q+2*i)) := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    rw [Nat.mul_succ 2 i] at room
    have head := ih (by omega)
    let a := F-(q+2*i+2)
    rw [show F-(q+2*i)=a+2 by dsimp only [a]; omega] at head
    rw [show F-2=a+(q+2*i) by dsimp only [a]; omega] at group
    have both := split_first (α:=a) (r₁:=q+2*i) (r₂:=2) head group
    have bound : q+2*i ≤ d*(H+L*i)+1 := by
      rw [Nat.mul_add,← Nat.mul_assoc]
      have step := Nat.mul_le_mul_right i positive
      omega
    have price : d*(H+L*i)+1-(q+2*i)+(d*L-2) = d*((H+L*i)+L)+1-(q+2*i+2) := by
      rw [Nat.mul_add d (H+L*i) L]
      omega
    rw [Nat.mul_succ L i, Nat.mul_succ 2 i,← Nat.add_assoc H,← Nat.add_assoc q]
    rw [price] at both
    exact both

/-- Restore the requested height and sample count of a half-width core. -/
theorem two_peel {d x h j D H i q : ℕ} (hx : 3 ≤ x) (fit : x ≤ d+1) (hw : 3 ≤ D)
    (room : j+3 ≤ (d+x)*D) (enough : q ≤ d*H+1)
    (width : H+(2*d+x-2)*i=h) (samples : q+2*i=j+1)
    (start : Aug H (2*d+x) D q ((d+x)*D-2-q) 0 (d*H+1-q)) :
    SurplusTransfer.Core d x h j D := by
  have double := two_rows_general hx fit hw
  rw [show (d+x)*D-4=(d+x)*D-2-2 by omega] at double
  have positive : 2 ≤ d*(2*d+x-2) :=
    le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul (by omega) (by omega))
  have done := repeat_two_rows start double positive enough i (by omega)
  rw [width,samples,show (d+x)*D-2-(j+1)=(d+x)*D-j-3 by omega,
    show d*h+1-(j+1)=d*h-j by omega] at done
  exact done

end CriticalTensor.GapTransfers

/- # Ordinary reduction at surplus two for both parities of the shift

Use j = floor((2d−1)/x) panels. The strict numerator leaves a positive
remainder even when x divides 2d, so the residual width is at least four.
Each half then loses floor(j/2) two-point row groups. The only remaining
inputs have one or two ordinary samples and linearly bounded dimensions.
-/

namespace CriticalTensor.GapTransfers.SurplusRoute

open CriticalAugmented SurplusTransfer

def panels (d x : ℕ) := (2*d-1)/x

def width (d x y : ℕ) := 2*d+y-panels d x*(2*d+x-2)

def points (d x : ℕ) := panels d x%2+1

def Initial (d x D H q : ℕ) :=
  Aug H (2*d+x) D q ((d+x)*D-2-q) 0 (d*H+1-q)

/-- At most two consecutive heights satisfy these inequalities. -/
def Starts (d x y : ℕ) : Prop :=
  let D := width d x y
  let q := points d x
  let w := q*(2*d+x-2)+D
  ∀ H : ℕ, w ≤ 2*H+2 → 2*H ≤ w → Initial d x D H q

/-- The strict numerator leaves a remainder between one and x. -/
theorem parameters {d x y : ℕ} (hx : 3 ≤ x) (hd : x < d) (reg : 3*x ≤ d ∨ 13 ≤ d)
    (area : x*y+5*d=4*d*d+4) :
    let L := 2*d+x-2
    let j := panels d x
    let D := width d x y
    let u := 2*d-j*x
    2 ≤ j ∧ j ≤ d ∧ 1 ≤ u ∧ u ≤ x ∧
    D+j*L=2*d+y ∧ x*D+d=u*L+4 ∧ 3 ≤ D ∧ D < L := by
  intro L j D u
  have large : 2 ≤ j := (Nat.le_div_iff_mul_le (by omega : 0 < x)).mpr (by omega)
  have small := Nat.mod_lt (2*d-1) (by omega : 0 < x)
  have div := Nat.mod_add_div (2*d-1) x
  rw [Nat.mul_comm x] at div
  change (2*d-1)%x+j*x=2*d-1 at div
  have up : u+j*x=2*d ∧ 1 ≤ u ∧ u ≤ x := by dsimp only [u];omega
  have bound : j ≤ d := by
    have h := Nat.mul_le_mul_left j hx
    omega
  have l : L+2=2*d+x := by dsimp only [L];omega
  have price : x*(2*d+y)+d=x*(j*L)+u*L+4 := by
    nlinarith only [area,congrArg (·*L) up.1,congrArg (d*·) l]
  have lower : d+2*x < u*L+4 := by
    have h := Nat.mul_le_mul_right L up.2.1
    omega
  have space : j*L+2 < 2*d+y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    nlinarith only [price,lower]
  have full : D+j*L=2*d+y := Nat.sub_add_cancel (by omega : j*L ≤ 2*d+y)
  have cost : x*D+d=u*L+4 := by nlinarith only [price,congrArg (x*·) full]
  have endpt : D < L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    nlinarith only [cost,Nat.mul_le_mul_right L up.2.2,show 5 ≤ d by omega]
  exact ⟨large,bound,up.2.1,up.2.2,full,cost,by omega,endpt⟩

/-- The initial height is positive and strictly less than 3L/2. -/
theorem initial_bounds {d x y H : ℕ} (hx : 3 ≤ x) (hd : x < d) (reg : 3*x ≤ d ∨ 13 ≤ d)
    (area : x*y+5*d=4*d*d+4)
    (low : points d x*(2*d+x-2)+width d x y ≤ 2*H+2)
    (high : 2*H ≤ points d x*(2*d+x-2)+width d x y) :
    1 ≤ H ∧ 2*H < 3*(2*d+x-2) ∧ 1 ≤ points d x ∧ points d x ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := parameters hx hd reg area
  have one : 1 ≤ points d x := by unfold points;omega
  have two : points d x ≤ 2 := by unfold points;omega
  have upper := Nat.mul_le_mul_right (2*d+x-2) two
  omega

private theorem rates {d x y : ℕ} (hx : 3 ≤ x) (hd : x < d) (reg : 3*x ≤ d ∨ 13 ≤ d)
    (area : x*y+5*d=4*d*d+4) :
    let j := panels d x
    let t := d/j
    1 ≤ t ∧ t+1 ≤ x ∧ t+3 ≤ d ∧ (t+1)*(j+2) ≤ 2*(d+x-(t+1)) := by
  intro j t
  obtain ⟨lo,hi,_,r,_,_,_,_⟩ := parameters hx hd reg area
  change 2 ≤ j at lo
  change 2*d-j*x ≤ x at r
  have top : t*j ≤ d := Nat.div_mul_le_self d j
  have old : j*x ≤ 2*d-1 := Nat.div_mul_le_self (2*d-1) x
  have size : 2*t ≤ d := by
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_left t lo) top
  have lit : 2*d ≤ j*x+x := by omega
  have lim : 4*t ≤ 3*x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j)
    nlinarith only [Nat.mul_le_mul_right x lo,top,lit]
  have room : 4*(t+1)+j ≤ d+2*x := by
    by_cases two : j=2
    · rw [two] at lit top
      have low : 13 ≤ d := by omega
      rcases (show d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ 18 ≤ d by omega) with
        e|e|e|e|e|e <;> omega
    by_cases three : j=3
    · rw [three] at lit top
      omega
    have bound : 8*t ≤ 5*x := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j)
      nlinarith only [Nat.mul_le_mul_right x (by omega : 4 ≤ j),top,lit]
    by_cases short : x ≤ 4
    · rcases (show x=3 ∨ x=4 by omega) with e|e
      · rw [e] at old bound
        have tiny : t ≤ 1 := by omega
        omega
      · rw [e] at old bound
        have tiny : t ≤ 2 := by omega
        omega
    have adj := Nat.mul_le_mul_left j (by omega : 5 ≤ x)
    have h := Nat.mul_le_mul_right x (show 4 ≤ j by omega)
    omega
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by simpa using hi),
    by omega,by omega,?_⟩
  rw [Nat.mul_add, Nat.add_mul t 1 j, Nat.one_mul]
  omega

private theorem room {d x j t h D L : ℕ}
    (bound : (t+1)*(j+2) ≤ 2*(d+x-(t+1)))
    (high : 2*h ≤ (j+1)*L+D) (small : D < L) :
    (t+1)*h-1 ≤ (d+x-(t+1))*L := by
  have fit : 2*h ≤ (j+2)*L := by
    rw [Nat.add_mul] at high ⊢
    omega
  have endpt : 2*((t+1)*h) ≤ 2*((d+x-(t+1))*L) := by
    nlinarith only [Nat.mul_le_mul_left (t+1) fit,Nat.mul_le_mul_right L bound]
  omega

private theorem half {d x y h : ℕ} (hx : 3 ≤ x) (hd : x < d) (reg : 3*x ≤ d ∨ 13 ≤ d)
    (area : x*y+5*d=4*d*d+4)
    (low : total d x y+1 ≤ 2*h+2) (high : 2*h ≤ total d x y+1)
    (starts : Starts d x y) : Half d x y h := by
  let j := panels d x
  let L := 2*d+x-2
  let D := width d x y
  let t := d/j
  let n := j/2
  let q := points d x
  let i := j-d%j
  let k := d%j
  obtain ⟨large,short,_,_,full,_,lo,hi⟩ := parameters hx hd reg area
  change 2 ≤ j at large
  change j ≤ d at short
  change D+j*L=2*d+y at full
  change 3 ≤ D at lo
  change D < L at hi
  obtain ⟨pos,cap,more,rate⟩ := rates hx hd reg area
  change 1 ≤ t at pos
  change t+1 ≤ x at cap
  change (t+1)*(j+2) ≤ 2*(d+x-(t+1)) at rate
  have span : total d x y+1=(j+1)*L+D := by
    rw [Nat.add_mul j 1 L,Nat.one_mul]
    have eq : total d x y+1=2*d+y+L := by dsimp only [total,L];omega
    omega
  have enough : 4*(t+1) ≤ h := by
    have extra := Nat.mul_le_mul_right L (show 3 ≤ j+1 by omega)
    have wide : L+2=2*d+x := by dsimp only [L];omega
    omega
  have upper := room rate (show 2*h ≤ (j+1)*L+D by omega) hi
  have one : Panel d x h t :=
    surplus_wide (d:=d) (x:=x) (h:=h) (t:=t) (by omega) pos (by omega)
      (by omega) (by omega) (Nat.sub_add_cancel (panel_room upper))
  have two : Panel d x h (t+1) :=
    surplus_wide (d:=d) (x:=x) (h:=h) (t:=t+1) (by omega) (by omega) (by omega)
      (by omega) enough (Nat.sub_add_cancel upper)
  have groups : i+k=j := Nat.sub_add_cancel (Nat.mod_lt d (by omega : 0 < j)).le
  have charge : i*t+k*(t+1)=d := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,← Nat.add_mul,groups,Nat.add_comm]
    exact Nat.mod_add_div d j
  have samples : q+2*n=j+1 := by
    change j%2+1+2*(j/2)=j+1
    omega
  have shape : total d x y+1=2*(L*n)+(q*L+D) := by
    nlinarith only [span,congrArg (·*L) samples]
  let H := h-L*n
  have pitch : H+L*n=h := by dsimp only [H];omega
  have lower : q*L+D ≤ 2*H+2 := by omega
  have finish : 2*H ≤ q*L+D := by omega
  have start := starts H lower finish
  obtain ⟨hp,_,_,few⟩ := initial_bounds hx hd reg area lower finish
  have available := Nat.le_mul_of_pos_right d hp
  have credit := Nat.le_mul_of_pos_right (d+x) (show 0 < D by omega)
  have inner : Core d x h j D :=
    two_peel hx (by omega) (by omega) (by omega) (by omega) pitch samples start
  exact assemble_half hx pos (by omega) (by omega) (by omega) area full
    (by omega) groups charge upper inner one two

/-- The two possible initial heights suffice throughout the original
panel range, for odd and even shifts alike. -/
theorem of_starts {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+4) (starts : Starts d x y) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) :=
  assemble (half hx (by omega) (.inl hd) area (by omega) (by omega) starts)
    (half hx (by omega) (.inl hd) area (by omega) (by omega) starts)

/-- For d at least thirteen it suffices to have x no larger than d. -/
theorem of_starts_large {d x y : ℕ} (hx : 3 ≤ x) (hd : x ≤ d) (low : 13 ≤ d)
    (area : x*y+5*d=4*d*d+4) (starts : Starts d x y) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) := by
  have strict : x < d := by
    by_contra! no
    have eq : x=d := by omega
    rw [eq] at area
    have price : d*(y+5)=d*(4*d)+4 := by nlinarith only [area]
    have less : 4*d < y+5 := by
      by_contra! bad
      have := Nat.mul_le_mul_left d bad
      omega
    have bound := Nat.mul_le_mul_left d less
    rw [Nat.mul_succ] at bound
    omega
  exact assemble (half hx strict (.inr low) area (by omega) (by omega) starts)
    (half hx strict (.inr low) area (by omega) (by omega) starts)

end CriticalTensor.GapTransfers.SurplusRoute

/- # Closing every two-point start at surplus two

Separate the full two-point row group first. The remaining zero-point
block has width at least twice its height. Two square transfers supply
the exact fiber adjustment, and unused columns are ordinary matrix leaves.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented SurplusTransfer

private theorem empty_end {d x u D : ℕ} (hd : 1 ≤ d) (hx : 3 ≤ x)
    (hu : 1 ≤ u) (span : 2*u ≤ D) :
    Aug u (2*d+x) D 0 ((d+x)*D-2) 0 (d*u+1) := by
  have positive : 1 ≤ (d+x)*u := Nat.mul_pos (by omega) hu
  induction D,span using Nat.le_induction with
  | base =>
    have step := Square30.minus (M:=1) (x:=x) hu hd (by omega)
    have joined := split_third (γ:=d*u+1) (r₁:=0) (r₂:=0) step step
    rw [show (d+x)*(2*u)-2=(d+x)*u-1+((d+x)*u-1) by
          rw [show 2*u=u+u by omega,Nat.mul_add];omega,show 2*u=u+u by omega]
    exact joined
  | succ D span ih =>
    have last : Aug u (2*d+x) 1 0 (d+x) 0 (d*u+1) := by
      apply swap_last_two
      apply swap_first_second
      apply matrix_leaf
      rw [show 2*d+x-0-(d+x)=d by omega,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm]
      omega
    have room : 2 ≤ (d+x)*D :=
      (by decide : 2 ≤ 1*2).trans (Nat.mul_le_mul (by omega) (by omega))
    rw [Nat.mul_succ,show (d+x)*D+(d+x)-2=(d+x)*D-2+(d+x) by omega]
    exact split_third (γ:=d*u+1) (r₁:=0) (r₂:=0) ih last

/-- Every feasible height of a two-point start is covered. -/
theorem surplus_even_start {d x D H : ℕ} (hx : 3 ≤ x) (fit : x ≤ d+1) (hw : 3 ≤ D)
    (lo : 2*(2*d+x-2)+D ≤ 2*H+2) (hi : 2*H ≤ 2*(2*d+x-2)+D) :
    SurplusRoute.Initial d x D H 2 := by
  let L := 2*d+x-2
  let u := H-L
  have group := two_rows_general hx fit hw
  have rows := empty_end (d:=d) (x:=x) (u:=u) (D:=D) (by omega) hx
    (by dsimp [u,L];omega) (by dsimp [u,L];omega)
  have credit : 4 ≤ (d+x)*D :=
    (by decide : 4 ≤ 2*3).trans (Nat.mul_le_mul (by omega) hw)
  rw [show (d+x)*D-2=(d+x)*D-4+2 by omega] at rows
  have result := split_first (α:=(d+x)*D-4) (r₁:=2) (r₂:=0) group rows
  have dim : 2*d+x-2+u=H := by dsimp [L,u];omega
  have pos : 2 ≤ d*(2*d+x-2) :=
    (by decide : 2 ≤ 2*1).trans (Nat.mul_le_mul (by omega) (by omega))
  have cost : d*(2*d+x-2)-2+(d*u+1)=d*H+1-2 := by
    rw [← dim,Nat.mul_add]
    omega
  rw [cost,dim,show (d+x)*D-4=(d+x)*D-2-2 by omega] at result
  exact result

/-- If the number of points left by the ordinary reduction is two,
the required tangent span follows without any additional input. -/
theorem surplus_even_points {d x y : ℕ} (hx : 3 ≤ x) (hd : x ≤ d) (low : 13 ≤ d)
    (area : x*y+5*d=4*d*d+4) (even : SurplusRoute.points d x=2) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) := by
  have strict : x < d := by
    by_contra! bad
    have eq : x=d := by omega
    rw [eq] at area
    have price : d*(y+5)=d*(4*d)+4 := by nlinarith only [area]
    have step : 4*d < y+5 := by
      by_contra! miss
      have := Nat.mul_le_mul_left d miss
      omega
    have bound := Nat.mul_le_mul_left d step
    rw [Nat.mul_succ] at bound
    omega
  obtain ⟨_,_,_,_,_,_,size,_⟩ := SurplusRoute.parameters hx strict (.inr low) area
  apply SurplusRoute.of_starts_large hx hd low area
  unfold SurplusRoute.Starts
  rw [even]
  exact fun _ lo hi => surplus_even_start hx (by omega) size lo hi

end CriticalTensor.GapTransfers

/- # A shorter panel count for the index 36 and shift eight

Seven panels of width 78 leave 152 columns. Six rates of five and one
of six supply the required total. The residual point count is even, so
the square construction closes both rounded heights.
-/

namespace CriticalTensor.GapTransfers

open SurplusTransfer

private theorem half_36_8 {h : ℕ} (low : 387 ≤ h) (high : h ≤ 388) :
    Half 36 8 626 h := by
  let H := h-3*78
  have start : SurplusRoute.Initial 36 8 152 H 2 :=
    surplus_even_start (by decide) (by decide) (by decide)
      (by dsimp [H];omega) (by dsimp [H];omega)
  have inner : Core 36 8 h 7 152 :=
    two_peel (H:=H) (q:=2) (i:=3) (by decide) (by decide) (by decide)
      (by decide) (by dsimp [H];omega) (by dsimp [H];omega) (by decide) start
  have room : 6*h-1 ≤ (36+8-6)*(2*36+8-2) := by omega
  have first : Panel 36 8 h 5 :=
    surplus_wide (d:=36) (x:=8) (t:=5) (h:=h)
      (by decide) (by decide) (by decide) (by decide) (by omega)
      (Nat.sub_add_cancel (by omega))
  have second : Panel 36 8 h 6 :=
    surplus_wide (d:=36) (x:=8) (t:=6) (h:=h)
      (by decide) (by decide) (by decide) (by decide) (by omega)
      (Nat.sub_add_cancel room)
  exact assemble_half (t:=5) (i:=6) (k:=1) (j:=7) (D:=152)
    (by decide) (by decide) (by decide) (by omega) (by unfold total;omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) room inner first second

theorem surplus_36_8 : Spans 80 698 775 27902 :=
  SurplusTransfer.join (d:=36) (x:=8) (y:=626) (h:=387) (k:=388)
    (by decide) (half_36_8 (by decide) (by decide)) (half_36_8 (by decide) (by decide))

end CriticalTensor.GapTransfers

/- # One ordinary sample and two families of balanced strips

Use a width-(w+2) active rectangle. A list of M choices supplies
the next blocks of width u. A second list supplies K−1 blocks of
width w with the outer axes exchanged. Singleton middle positions
absorb the prescribed surplus.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Allowed transfer counts for one balanced block. -/
def Good (u k : ℕ) : Prop :=
  1 ≤ k ∧ 2*k ≤ u+1 ∧ (k=1 ∨ u ≤ 2*(2*k-1))

instance (u k : ℕ) : Decidable (Good u k) := by unfold Good; infer_instance

/-- A list of m allowed counts with sum S. -/
def Mix (u m S : ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length=m ∧ ks.sum=S ∧ ∀ k ∈ ks, Good u k

namespace Mix

variable {u m n S T k : ℕ}

theorem zero (u : ℕ) : Mix u 0 0 := ⟨[],rfl,rfl,by simp⟩

theorem cons (h : Good u k) (xs : Mix u m S) : Mix u (m+1) (k+S) := by
  obtain ⟨l,rfl,rfl,all⟩ := xs
  exact ⟨k::l,rfl,by simp,by simpa using And.intro h all⟩

theorem one (h : Good u k) : Mix u 1 k := by simpa using cons h (zero u)

theorem add (a : Mix u m S) (b : Mix u n T) : Mix u (m+n) (S+T) := by
  obtain ⟨l,rfl,rfl,left⟩ := a
  obtain ⟨r,rfl,rfl,right⟩ := b
  refine ⟨l++r,List.length_append,List.sum_append,?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (left i) (right i)

theorem repeat_good (h : Good u k) (n : ℕ) : Mix u n (n*k) := by
  induction n with
  | zero => simpa using zero u
  | succ n ih => rw [Nat.succ_mul]; exact add ih (one h)


theorem bounds {u m S : ℕ} (h : Mix u m S) : m ≤ S ∧ S ≤ m*u := by
  obtain ⟨l,rfl,rfl,valid⟩ := h
  induction l with
  | nil => simp
  | cons k l ih =>
    have g := valid k (by simp)
    obtain ⟨small,big⟩ := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]
    have low := g.1
    have high := g.2.1
    omega

end Mix

namespace OnePoint30

private theorem empty (u w : ℕ) : Aug u 0 w 0 0 1 0 := by
  refine ⟨⟨0,0,0,0,0,0,0,0,0⟩,?_⟩
  intro f _ _ _ _ _ _
  funext i j k
  exact Fin.elim0 j

private theorem join {u w b c a g a' g' : ℕ}
    (one : Aug u b w 0 a 1 g) (two : Aug u c w 0 a' 1 g') :
    Aug u (b+c) w 0 (a+a') 1 (g+g') :=
  split_second (β:=1) (r₁:=0) (r₂:=0) one two

/-- A total of S choices determines both outside fiber counts. The
equations are stated without truncated subtraction, including m=0. -/
private theorem strips {u w m S : ℕ} (hu : 2 ≤ u) (hw : 2 ≤ w) (mix : Mix u m S) :
    ∃ a g, a+m=S*w ∧ g+S*u=m*u*u ∧ Aug u (m*u) w 0 a 1 g := by
  obtain ⟨l,rfl,rfl,valid⟩ := mix
  induction l with
  | nil => exact ⟨0,0,by simp,by simp,by simpa using empty u w⟩
  | cons k l ih =>
    have h := valid k (by simp)
    obtain ⟨a,g,fa,fg,done⟩ := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))
    have part := balanced_tile30 hw h.1 h.2.2 h.2.1 hu
    have cost : 1 ≤ k*w := le_trans (by omega : 1 ≤ w) (Nat.le_mul_of_pos_left w h.1)
    have fit : k ≤ u := by have := h.2.1; omega
    refine ⟨a+(k*w-1),g+(u-k)*u,?_,?_,?_⟩
    · rw [List.length_cons,List.sum_cons,Nat.add_mul]
      omega
    · rw [List.length_cons,List.sum_cons]
      nlinarith only [fg,congrArg (·*u) (Nat.sub_add_cancel fit)]
    · rw [List.length_cons,Nat.succ_mul]
      exact join done part

private theorem singles {u w a g : ℕ} (one : Aug u 1 w 0 a 1 g) (n : ℕ) :
    Aug u n w 0 (n*a) 1 (n*g) := by
  induction n with
  | zero => simpa using empty u w
  | succ n ih =>
    rw [Nat.succ_mul n a,Nat.succ_mul n g]
    exact join ih one

private theorem pad (u w : ℕ) {s δ : ℕ} (slots : s ≤ δ) :
    Aug u δ w 0 (s*w) 1 ((δ-s)*u) := by
  have first : Aug u 1 w 0 w 1 0 := swap_first_second (matrix_leaf (by simp))
  have last : Aug u 1 w 0 0 1 u := swap_first_second (matrix_leaf (by simp))
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_sub_of_le slots] using
    join (singles first s) (singles last (δ-s))

end OnePoint30

/-- The two mixes determine the empty part of the middle axis.
One ordinary sample supplies its middle fiber to every such piece. -/
theorem one_point30 {u w d x M K δ A B s : ℕ}
    (hu : 2 ≤ u) (hw : 2 ≤ w) (hm : 1 ≤ M) (hk : 1 ≤ K)
    (width : 2*d+x-2=M*u+K*w+δ) (left : Mix u M A) (right : Mix w (K-1) B)
    (slots : s ≤ δ) (price : d+x=w+A+(K-1)*w-B+s) :
    Aug u (2*d+x) w 1 ((d+x)*w-M-1) 0 (d*u-K-1) := by
  obtain ⟨a,g,fa,fg,one⟩ := OnePoint30.strips hu hw left
  obtain ⟨b,f,fb,ff,two⟩ := OnePoint30.strips hw hu right
  have back : Aug u ((K-1)*w) w 0 f 1 b :=
    swap_first_second (swap_last_two (swap_first_second two))
  have rest := OnePoint30.join (OnePoint30.join one back) (OnePoint30.pad u w slots)
  have start : Aug u (w+2) w 1 (w*w-1) 0 (2*(u-1)) := by
    simpa only [Nat.one_mul,Nat.add_sub_cancel] using
      (active30 (l:=1) (u:=u) (w:=w) (q:=1) (by decide) (by omega) hw (by decide))
  have full := split_second (β:=0) (r₁:=1) (r₂:=0) start
    (by rw [Nat.zero_add]; exact rest :
      Aug u (M*u+(K-1)*w+δ) w 0 (a+f+s*w) (0+1) (g+b+(δ-s)*u))
  have kw : (K-1)*w+w=K*w := by rw [←Nat.succ_mul,show (K-1).succ=K by omega]
  have room := Nat.le_mul_of_pos_right M (show 0<u by omega)
  have wide : w+2+(M*u+(K-1)*w+δ)=2*d+x := by omega
  have Bbound := right.bounds.2
  have forward : d+x+B=w+A+(K-1)*w+s := by omega
  have reverse : d+A=2+M*u+B+(δ-s) := by omega
  have first : w*w-1+(a+f+s*w)=(d+x)*w-M-1 := by
    have pos := Nat.mul_pos (by omega : 0<w) (by omega : 0<w)
    have eq : (d+x)*w=w*w+a+M+f+s*w := by
      nlinarith only [fa,ff,congrArg (·*w) forward]
    omega
  have last : 2*(u-1)+(g+b+(δ-s)*u)=d*u-K-1 := by
    have eq : d*u=2*u+g+b+(K-1)+(δ-s)*u := by
      nlinarith only [fg,fb,congrArg (·*u) reverse]
    omega
  rwa [wide,first,last] at full

end CriticalTensor.GapTransfers

/- # Exact sums of admissible tile widths

Subtract one from each width. The available excess is zero or an integer
from a = floor((u+1)/4) to K−1, where K = floor((u+1)/2). Since 2a ≤ K,
the intervals for successive positive numbers of nontrivial tiles meet
or touch. This gives the entire upper interval with no internal gaps.
-/

namespace CriticalTensor.GapTransfers.Mix

/-- Every tile can be assigned width one. -/
theorem ones {u : ℕ} (hu : 1 ≤ u) (M : ℕ) : Mix u M M := by
  simpa only [Nat.mul_one] using
    repeat_good (u:=u) (k:=1) (by unfold Good; omega) M

/-- All sums from the first nontrivial width through the maximum occur.
The number of tiles may be zero or one. -/
theorem range {u M S : ℕ} (hu : 1 ≤ u)
    (low : M+(u+1)/4 ≤ S) (high : S ≤ M*((u+1)/2)) : Mix u M S := by
  let a := (u+1)/4
  let K := (u+1)/2
  have gap : 2*a ≤ K := by dsimp only [a,K]; omega
  have room : a+1 ≤ K := by dsimp only [a,K]; omega
  have good (k : ℕ) (lo : a+1 ≤ k) (hi : k ≤ K) : Good u k := by
    dsimp only [a,K] at lo hi
    unfold Good
    omega
  change M+a ≤ S at low
  change S ≤ M*K at high
  induction M generalizing S with
  | zero =>
    rw [Nat.zero_mul] at high
    rw [show S=0 by omega]
    exact zero u
  | succ n ih =>
    rw [Nat.succ_mul] at high
    by_cases small : S ≤ n+K
    · have step := cons (good (S-n) (by omega) (by omega)) (ones hu n)
      rwa [Nat.sub_add_cancel (by omega : n ≤ S)] at step
    have pos : 1 ≤ n := by
      by_contra! no
      rw [show n=0 by omega,Nat.zero_mul] at high
      omega
    have avail : n+a ≤ n*K := by
      have bound := Nat.mul_le_mul_left n room
      rw [Nat.mul_add,Nat.mul_one] at bound
      have extra := Nat.le_mul_of_pos_left a pos
      omega
    let k := max (a+1) (S-n*K)
    have lo : a+1 ≤ k := le_max_left _ _
    have hi : k ≤ K := max_le room (by omega)
    have left : n+a ≤ S-k := by dsimp only [k]; omega
    have right : S-k ≤ n*K := by dsimp only [k]; omega
    have step := cons (good k lo hi) (ih left right)
    rwa [Nat.add_sub_of_le (by omega : k ≤ S)] at step

private theorem sums {u : ℕ} (ks : List ℕ) (ok : ∀ k ∈ ks, Good u k) :
    (ks.sum=ks.length ∨ ks.length+(u+1)/4 ≤ ks.sum) ∧
    ks.sum ≤ ks.length*((u+1)/2) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have first := ok k (by simp)
    have tail := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    unfold Good at first
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Below the upper interval, the only possible sum is the length. -/
theorem range_iff {u M S : ℕ} (hu : 1 ≤ u) :
    Mix u M S ↔ (S=M ∨ M+(u+1)/4 ≤ S) ∧ S ≤ M*((u+1)/2) := by
  constructor
  · rintro ⟨ks,rfl,rfl,ok⟩
    exact sums ks ok
  rintro ⟨rfl|low,high⟩
  · exact ones hu _
  exact range hu low high

end CriticalTensor.GapTransfers.Mix

/- # Choosing the square transfers in the large-width case

Set z = d−2. The target sum after k transfers is (k+2)u−z. Choose
M = k+2 as the first integer with M(u−1) at least z+floor((u+1)/4).
Its minimality ensures the upper bound for the sum and keeps at least
two columns for the active rectangle.
-/

namespace CriticalTensor.GapTransfers

private theorem large_count {z u : ℕ} (hu : 2 ≤ u) (hz : u ≤ z) :
    ∃ M : ℕ, 2 ≤ M ∧ M+(u+1)/4+z ≤ M*u ∧ M*u ≤ 2*z+1 := by
  let g := (u+1)/4
  have ex : ∃ i : ℕ, z+g ≤ i*(u-1) :=
    ⟨z+g,Nat.le_mul_of_pos_right _ (by omega)⟩
  let M := Nat.find ex
  have hit : z+g ≤ M*(u-1) := Nat.find_spec ex
  have two : 2 ≤ M := by
    by_contra! bad
    have le := Nat.mul_le_mul_right (u-1) (show M ≤ 1 by omega)
    omega
  refine ⟨M,two,?_,?_⟩
  · have width := congrArg (M*·) (show u-1+1=u by omega)
    rw [Nat.mul_add,Nat.mul_one] at width
    change M+g+z ≤ M*u
    omega
  by_cases first : M=2
  · rw [first]
    omega
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (show 3 ≤ M by omega)
  have step : (2+n)*(u-1) < z+g :=
    lt_of_not_ge (Nat.find_min ex (show 2+n < M by omega))
  have next := Nat.mul_le_mul_left n (show u ≤ 2*(u-1) by omega)
  have bound : 2*g ≤ u-1 := by dsimp [g];omega
  rw [eq]
  nlinarith only [step,next,bound,show u-1+1=u by omega]

theorem large_d {d x D u δ : ℕ} (hx : 3 ≤ x) (hu : 2 ≤ u) (he : δ ≤ 2)
    (shape : 2*u+D+δ=2*d+x-2) (low : x+2 ≤ D+δ) :
    ∃ k w : ℕ, D=w+k*u ∧ 2 ≤ w ∧ w+δ ≤ d+x ∧
      Mix u (k+2) (d+x-w-δ) := by
  obtain ⟨M,two,lower,upper⟩ := large_count hu (show u ≤ d-2 by omega)
  let k := M-2
  let w := D-k*u
  have count : k+2=M := Nat.sub_add_cancel two
  have split := congrArg (·*u) count
  rw [Nat.add_mul] at split
  have cost : w+k*u=D := by
    dsimp only [w]
    omega
  have budget : w+δ ≤ d+x := by omega
  refine ⟨k,w,cost.symm,by omega,budget,?_⟩
  rw [count]
  apply Mix.range (by omega) (by omega)
  have half := Nat.mul_le_mul_left M (show u ≤ 2*((u+1)/2) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm M 2,Nat.mul_assoc] at half
  omega

end CriticalTensor.GapTransfers

/- # Short remainders in the one-point construction

Choose the least k for which the odd multiple (2k+1)(D−2) reaches x−δ.
The overshoot is 2h by the parity of the width. Its half is at most
D−3. It can be added to the second mix or subtracted from the first.
All δ spare singleton positions go to the first-axis budget.
-/

namespace CriticalTensor.GapTransfers

namespace SmallD

/-- Divide by twice the step to select the first admissible odd multiple.
The equation is written with all subtractions cleared. -/
theorem align {d x D δ H : ℕ} (gap : x+3 ≤ d) (hw : 6 ≤ D)
    (shape : 2*H+δ=2*d+x-2+D) (small : D+δ ≤ x) :
    ∃ k h : ℕ, 1 ≤ k ∧ h ≤ D-3 ∧
      2*(k*D)+D+δ=x+2*h+4*k+2 := by
  let v := x-δ+(D-2)-1
  let m := 2*(D-2)
  let k := v/m
  have pos : 0 < m := by dsimp [m]; omega
  have bound := Nat.mod_lt v pos
  have count : v%m+m*k=v := Nat.mod_add_div v m
  have width : m+4=2*D := by dsimp [m]; omega
  have value : v+δ+3=x+D := by dsimp [v]; omega
  have active : 1 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have equiv : m*k+4*k=2*(k*D) := by
    rw [← Nat.add_mul,show m+4=2*D by dsimp [m];omega,Nat.mul_assoc,Nat.mul_comm D]
  have lower : x+2 ≤ m*k+D+δ := by
    omega
  let h := (m*k+D+δ-x-2)/2
  have clear : m*k+D+δ=x+2*h+2 := by
    dsimp only [h]
    omega
  refine ⟨k,h,active,?_,by omega⟩
  omega

/-- Either the total transfer fits on the right or the entire correction
fits on the left. A zero correction keeps the right list at all ones. -/
theorem allocation {u D k h : ℕ}
    (hw : 6 ≤ D) (hk : 1 ≤ k) (hu : 2 ≤ u)
    (short : h ≤ D-3) (reserve : 3*(D-3)+2 ≤ u+3*h) :
    ∃ A B : ℕ, Mix u 2 A ∧ Mix D (2*k) B ∧ A+2*k+h=u+B := by
  by_cases large : (D+1)/4 ≤ h
  · have top : 2*k+h ≤ 2*k*((D+1)/2) := by
      have enough := Nat.le_mul_of_pos_left (D-2) hk
      have more := Nat.mul_le_mul_left k (show D ≤ 2*((D+1)/2) by omega)
      rw [← Nat.mul_assoc,Nat.mul_comm k 2] at more
      have restore := congrArg (k*·) (show D-2+2=D by omega)
      rw [Nat.mul_add,Nat.mul_comm k 2] at restore
      omega
    have first : Mix u 2 u := Mix.range (by omega) (by omega) (by omega)
    exact ⟨u,2*k+h,first,Mix.range (by omega) (by omega) top,by omega⟩
  have first : Mix u 2 (u-h) := Mix.range (by omega) (by omega) (by omega)
  exact ⟨u-h,2*k,first,Mix.ones (by omega) _,by omega⟩

end SmallD

/-- The short-remainder split needs only x+3 ≤ d and D ≥ 6. -/
theorem small_d_sharp {d x D δ H : ℕ}
    (gap : x+3 ≤ d) (hw : 6 ≤ D) (shape : 2*H+δ=2*d+x-2+D)
    (small : D+δ ≤ x) :
    ∃ k u A B : ℕ, 2 ≤ u ∧ H=u+(k+1)*D ∧ Mix u 2 A ∧
      Mix D (2*k) B ∧ d+x=D+A+2*k*D-B+δ := by
  obtain ⟨k,h,hk,short,eq⟩ := SmallD.align gap hw shape small
  have terms := Nat.mul_le_mul_right (D-3) (show 2 ≤ 2*k by omega)
  have restore := congrArg ((2*k)*·) (show D-3+3=D by omega)
  rw [Nat.mul_add,Nat.mul_assoc 2 k D] at restore
  change 2*k*(D-3)+2*k*3=2*(k*D) at restore
  let u := d-2-2*k-h
  have cost : u+2+2*k+h=d ∧ 2 ≤ u ∧ 3*(D-3)+2 ≤ u+3*h := by
    dsimp only [u]
    omega
  obtain ⟨A,B,left,right,matchSum⟩ := SmallD.allocation hw hk cost.2.1 short cost.2.2
  refine ⟨k,u,A,B,cost.2.1,?_,left,right,?_⟩
  · rw [Nat.succ_mul]; omega
  · rw [Nat.mul_assoc 2 k D]; omega

/-- Uniform interface for the deficit-thirty construction. -/
theorem small_d {d x D δ H : ℕ} (_hd : 30 ≤ d) (gap : x+3 ≤ d) (hw : 6 ≤ D)
    (_he : δ ≤ 2) (shape : 2*H+δ=2*d+x-2+D) (small : D+δ ≤ x) :
    ∃ k u A B : ℕ, 2 ≤ u ∧ H=u+(k+1)*D ∧ Mix u 2 A ∧
      Mix D (2*k) B ∧ d+x=D+A+2*k*D-B+δ :=
  small_d_sharp gap hw shape small

end CriticalTensor.GapTransfers

/- # Restoring one-point rectangles by square panels

There are two Euclidean shapes. When the height exceeds the width by
u, first restore the width by adding u-squares. A final square restores
the height. In the other shape all squares extend the first axis.
-/

namespace CriticalTensor.GapTransfers.OneRestore30

open CriticalAugmented

/-- Each u-square adds one extra first-axis fiber. The last D-square
returns two last-axis fibers and restores the required rectangle. -/
theorem columns {d x H D u w k δ A s : ℕ}
    (hd : 30 ≤ d) (hx : 3 ≤ x) (xd : x ≤ d) (hu : 2 ≤ u) (hw : 2 ≤ w)
    (balance : 2*H+δ=2*d+x-2+D) (rows : H=u+D) (cols : D=w+k*u)
    (left : Mix u (k+2) A) (slots : s ≤ δ) (price : d+x=w+A+s) :
    Aug H (2*d+x) D 1 ((d+x)*D-3) 0 (d*H) := by
  have width : 2*d+x-2=(k+2)*u+1*w+δ := by rw [Nat.add_mul];omega
  have base := one_point30 (d:=d) (x:=x) (K:=1) hu hw (by omega) (by decide)
    width left (Mix.zero w) slots (by simpa using price)
  have cap : k+3 ≤ (d+x)*w := by
    have := Nat.mul_le_mul_left (k+2) hu
    have room := Nat.mul_le_mul_left (d+x) hw
    omega
  have enough : 2 ≤ d*u := le_trans (by omega : 2 ≤ d) (Nat.le_mul_of_pos_right d (by omega : 0<u))
  have tile := Square30.plus (n:=u) (d:=d) (x:=x) (M:=1)
    (by omega) (by omega) (by omega)
  have wide := Square30.columns base tile (by omega) k
  have charge : (d+x)*w-(k+2)-1+k*((d+x)*u+1)=(d+x)*D-3 := by
    have added : (d+x)*D=(d+x)*w+k*((d+x)*u) := by rw [cols];ring
    rw [Nat.mul_add k,Nat.mul_one]
    omega
  rw [←cols,charge] at wide
  have last := Square30.minus (n:=D) (d:=d) (x:=x) (M:=2)
    (by omega) (by omega) (by omega)
  have size := Nat.le_mul_of_pos_right (d+x) (show 1 ≤ D by omega)
  have full := Square30.rows wide last (by omega) 1
  have cost : d*u-1-1+(d*D+2)=d*H := by rw [rows,Nat.mul_add];omega
  rwa [one_mul,one_mul,←rows,cost] at full

/-- With the target width already in place, the k+1 equal squares
each move two first-axis fibers to the last axis. -/
theorem rows {d x H D u k δ A B s : ℕ}
    (hd : 30 ≤ d) (hx : 3 ≤ x) (xd : x ≤ d) (hu : 2 ≤ u) (hw : 2 ≤ D)
    (balance : 2*H+δ=2*d+x-2+D) (split : H=u+(k+1)*D)
    (left : Mix u 2 A) (right : Mix D (2*k) B)
    (slots : s ≤ δ) (price : d+x=D+A+2*k*D-B+s) :
    Aug H (2*d+x) D 1 ((d+x)*D-3) 0 (d*H) := by
  have width : 2*d+x-2=2*u+(2*k+1)*D+δ := by
    rw [split,Nat.succ_mul k D] at balance
    rw [Nat.succ_mul (2*k) D,Nat.mul_assoc 2 k D]
    omega
  have base := one_point30 (d:=d) (x:=x) (K:=2*k+1) hu hw (by decide) (by omega)
    width left (by rwa [Nat.add_sub_cancel]) slots (by rwa [Nat.add_sub_cancel])
  rw [show (d+x)*D-2-1=(d+x)*D-3 by omega] at base
  have enough : 2*k+2 ≤ d*u := by
    have room := Nat.mul_le_mul_left (2*k+1) hw
    have := Nat.mul_le_mul_left d hu
    omega
  have tile := Square30.minus (n:=D) (d:=d) (x:=x) (M:=2)
    (by omega) (by omega) (by omega)
  have size := Nat.le_mul_of_pos_right (d+x) (by omega : 0<D)
  have full := Square30.rows base tile (by omega) (k+1)
  have cost : d*u-(2*k+1)-1+(k+1)*(d*D+2)=d*H := by
    have hit : d*H=d*u+(k+1)*(d*D) := by rw [split];ring
    rw [Nat.mul_add (k+1)]
    omega
  rwa [←split,cost] at full

end CriticalTensor.GapTransfers.OneRestore30

/- # Separation of the dimensions in a one-point start

Reducing the shifted product modulo x excludes the nearest three
deficits. If the residual width lies within four of the panel width,
a second short remainder forces one exceptional input.
-/

namespace CriticalTensor.GapTransfers.SurplusRoute

private theorem price_gap {x a b r : ℕ} (hp : 0<r)
    (h : x*a=x*b+r) : x ∣ r := by
  have lt : b<a := by
    by_contra! bad
    have := Nat.mul_le_mul_left x bad
    omega
  exact ⟨a-b,by rw [Nat.mul_sub];omega⟩

theorem gap_three {d x y : ℕ} (hd : 30≤d) (xd : x≤d)
    (area : x*y+5*d=4*d*d+4) : x+3≤d := by
  by_contra! bad
  rcases (show d=x ∨ d=x+1 ∨ d=x+2 by omega) with e|e|e
  · have dv := price_gap (x:=x) (a:=y+5) (b:=4*x) (by decide : 0<4)
      (by subst d;nlinarith only [area])
    have := Nat.le_of_dvd (by decide : 0<4) dv
    omega
  · have dv := price_gap (x:=x) (a:=y) (b:=4*x+3) (by decide : 0<3)
      (by subst d;nlinarith only [area])
    have := Nat.le_of_dvd (by decide : 0<3) dv
    omega
  · have dv := price_gap (x:=x) (a:=y) (b:=4*x+11) (by decide : 0<10)
      (by subst d;nlinarith only [area])
    have := Nat.le_of_dvd (by decide : 0<10) dv
    omega

private theorem width_gap {d x y j D L v : ℕ} (hd : 30≤d) (hx : 3≤x) (xd : x≤d)
    (area : x*y+5*d=4*d*d+4) (rest : v+j*x=2*d) (limit : v≤x)
    (price : x*D+d=v*L+4) (ell : L=2*d+x-2) (off : d≠36 ∨ x≠8) : D+5≤L := by
  have pos : 0<x := by omega
  have whole : L+2=2*d+x := by omega
  rcases lt_or_eq_of_le limit with low|high
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add x D]
    by_cases close : x=v+1
    · have step : (j+1)*x=2*d+1 := by rw [Nat.succ_mul];omega
      have dv := price_gap (x:=x) (a:=2*y) (b:=(j+1)*(4*d-7)) (by decide : 0<15)
        (by rw [←Nat.mul_assoc x (j+1),Nat.mul_comm x (j+1),step]
            nlinarith only [area,congrArg ((2*d+1)*·) (show 4*d-7+7=4*d by omega)])
      have := Nat.le_of_dvd (by decide : 0<15) dv
      have := congrArg (·*L) close
      nlinarith
    have := Nat.mul_le_mul_right L (show v+2≤x by omega)
    nlinarith
  · subst v
    have step : (j+1)*x=2*d := by rw [Nat.succ_mul];omega
    have dv := price_gap (x:=x) (a:=2*y) (b:=(j+1)*(4*d-5)) (by decide : 0<8)
      (by rw [←Nat.mul_assoc x (j+1),Nat.mul_comm x (j+1),step]
          nlinarith only [area,congrArg ((2*d)*·) (show 4*d-5+5=4*d by omega)])
    have := Nat.le_of_dvd (by decide : 0<8) dv
    by_cases short : x≤5
    · apply Nat.le_of_mul_le_mul_left _ pos
      rw [Nat.mul_add x D]
      omega
    obtain ⟨s,eq⟩ := dv
    have enough : x=8 := by
      have lo : 1 ≤ s := by by_contra! bad; rw [show s=0 by omega] at eq;omega
      have := Nat.mul_le_mul_right s (show 6≤x by omega)
      rw [show s=1 by omega] at eq
      omega
    subst x
    omega

theorem one_bounds {d x y : ℕ} (hd : 30≤d) (hx : 3≤x) (xd : x≤d)
    (area : x*y+5*d=4*d*d+4) (off : d≠36 ∨ x≠8) (one : points d x=1) :
    6≤width d x y ∧ width d x y+5≤2*d+x-2 := by
  have gap := gap_three hd xd area
  obtain ⟨_,_,vp,limit,_,price,_⟩ := parameters hx (by omega) (.inr (by omega)) area
  let j:=panels d x
  let v:=2*d-j*x
  let D:=width d x y
  let L:=2*d+x-2
  change 1≤v at vp
  change v≤x at limit
  change x*D+d=v*L+4 at price
  have rest : v+j*x=2*d := by dsimp only [v] at *;omega
  have twice : 2≤v := by
    have even : j%2=0 := by unfold points at one;exact Nat.eq_zero_of_le_zero (by omega)
    have h := congrArg (·*x) (show 2*(j/2)=j by omega)
    rw [Nat.mul_assoc] at h
    omega
  refine ⟨?_,width_gap hd hx xd area rest limit price rfl off⟩
  have a := Nat.mul_le_mul_right L twice
  have e : L+2=2*d+x := by dsimp only [L];omega
  change 6≤D
  by_contra! small
  have := Nat.mul_le_mul_left x (show D≤5 by omega)
  omega

end CriticalTensor.GapTransfers.SurplusRoute

/- # Uniform interpolation at surplus two

The ordinary split has two possible residual sample counts. A square
construction disposes of the two-point case. In the one-point case
the price equation determines how many empty squares to remove. A
single middle block carries the point. Every other middle position
is filled by a balanced block or a singleton.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented SurplusTransfer SurplusRoute

theorem surplus_one_start {d x D H : ℕ} (hd : 30≤d) (hx : 3≤x) (gap : x+3≤d)
    (hw : 6≤D) (room : D+5≤2*d+x-2)
    (lo : 2*d+x-2+D ≤ 2*H+2) (hi : 2*H ≤ 2*d+x-2+D) :
    Initial d x D H 1 := by
  let δ := 2*d+x-2+D-2*H
  have he : δ≤2 := by dsimp only [δ];omega
  have shape : 2*H+δ=2*d+x-2+D := by dsimp only [δ];omega
  have exactGoal : Aug H (2*d+x) D 1 ((d+x)*D-3) 0 (d*H) := by
    by_cases small : D+δ≤x
    · obtain ⟨k,u,A,B,hu,split,left,right,price⟩ := small_d hd gap hw he shape small
      exact OneRestore30.rows hd hx (by omega) hu (by omega) shape split left right
        (le_refl δ) price
    let u := H-D
    have hu : 2≤u := by dsimp only [u];omega
    have sum : H=u+D := by dsimp only [u];omega
    obtain ⟨k,w,cols,large,fit,left⟩ := large_d (d:=d) hx hu he (by omega) (by omega : x+2≤D+δ)
    exact OneRestore30.columns hd hx (by omega) hu large shape sum cols left
      (le_refl δ) (by omega)
  simpa only [Initial,Nat.sub_sub,Nat.add_sub_cancel] using exactGoal

/-- Both choices of height in the one-point branch. -/
theorem surplus_one_points {d x y : ℕ} (hd : 30≤d) (hx : 3≤x) (xd : x≤d)
    (area : x*y+5*d=4*d*d+4) (one : points d x=1) :
    Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) := by
  by_cases off : d≠36 ∨ x≠8
  · obtain ⟨hw,room⟩ := one_bounds hd hx xd area off one
    apply of_starts_large hx xd (by omega) area
    unfold Starts
    rw [one]
    dsimp only
    intro H low high
    rw [Nat.one_mul] at low high
    exact surplus_one_start hd hx (gap_three hd xd area) hw room low high
  have e : d=36 := by omega
  have f : x=8 := by omega
  subst d x
  have g : y=626 := by omega
  subst y
  exact surplus_36_8

/-- There is no upper bound on either the deficit or the shift. -/
theorem surplus_two {d x y : ℕ} (hd : 30≤d) (hx : 3≤x) (xd : x≤d)
    (area : x*y+5*d=4*d*d+4) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+2) := by
  have cost : Spans (2*d+x) (2*d+y) (total d x y) (total d x y*d+2) := by
    rcases (show points d x=1 ∨ points d x=2 by unfold points;omega) with h|h
    · exact surplus_one_points hd hx xd area h
    exact surplus_even_points hx xd (by omega) area h
  intro a b c
  rw [show total d x y=c by unfold total;dsimp only [a,b,c];omega] at cost
  exact cost

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R3.H1 := by
  intro d x y e j hd hx xy small area kind a b c r fit
  refine CriticalTensor.Gap.shift_span (e:=e) (by omega : 3≤d) xy area ?_ j fit
  obtain ⟨rfl,xd⟩ := kind
  exact surplus_two (by omega) (by omega) xd area
