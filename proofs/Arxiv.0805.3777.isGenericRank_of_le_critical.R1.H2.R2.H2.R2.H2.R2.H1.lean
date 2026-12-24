import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R2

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

namespace CriticalAugmented.Masked

/-- Further prescribed zero entries of the normal, indexed from zero. -/
abbrev Mask := ℕ → ℕ → ℕ → Bool

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) →
    (∀ i j k, S i j k = true → H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (s : Mask) (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ,
    Detect (fun i j k => s i.val j.val k.val) F


theorem ordinary {s : Mask} {a b c r x y z : ℕ} (h : CriticalAugmented.Aug a b c r x y z) :
    Aug s a b c r x y z := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F, fun H u v w l m n _ => hF H u v w l m n⟩

variable {A B C R U V W K L : Type}

def entries [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) :
    Matrix (Row A B C R U V W ⊕ (A × B × C)) (A × B × C) K :=
  fun row d => row.elim (fun r => rows F r d)
    (fun t => if S t.1 t.2.1 t.2.2 then if d=t then 1 else 0 else 0)

theorem entries_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) (p : K →+* L) :
    (entries S F).map p = entries S (F.map p) := by
  ext (q|d) e
  · exact congrFun (congrFun (rows_map F p) q) e
  · by_cases hi : S d.1 d.2.1 d.2.2 = true <;> by_cases he : e=d <;> simp [Matrix.map_apply,entries,hi,he]

theorem injective_entries_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Function.Injective (entries S F).mulVec ↔ Detect S F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (entries S F).mulVec (pack H) (.inl (.inl (t,i))) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inl (t,i))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inl (t,j)))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inl (t,j)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inr (t,k)))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inr (t,k)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  have testD (H : A → B → C → K) (i : A) (j : B) (k : C) :
      (entries S F).mulVec (pack H) (.inr (i,j,k)) =
        if S i j k then H i j k else 0 := by
    change (∑ d : A × B × C, entries S F (.inr (i,j,k)) d * pack H d) = _
    simp [entries,pack,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c' m
    have zero : (entries S F).mulVec (pack H)=0 := by
      funext row
      rcases row with (⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩)|⟨i,j,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
      · rw [testD]
        split
        · exact m i j k (by assumption)
        · rfl
    have vanish := inject (zero.trans (Matrix.mulVec_zero (entries S F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (entries S F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (entries S F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
      (fun i j k e => by simpa only [e, if_true, Pi.zero_apply] using (testD H i j k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_entries_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (S : A → B → C → Bool) (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((entries S (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect S (names.map p) := by
  rw [entries_map, injective_entries_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect S (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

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
theorem common_children {s t : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug t a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (fun i j k => s i.val j.val k.val) (leftNames.map p) ∧ Detect (fun i j k => t i.val j.val k.val) (rightNames.map p) := by
  let S (i : Fin a₁) (j : Fin b) (k : Fin c) := s i.val j.val k.val
  let T (i : Fin a₂) (j : Fin b) (k : Fin c) := t i.val j.val k.val
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries S (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_entries_iff S L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries T (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_entries_iff T R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (entries S (L.map X)) (entries T (R.map X)) hL hR
  exact ⟨p,(eval_entries_iff S L p).mp l,(eval_entries_iff T R p).mp r⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent {s : Mask} (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ)
    (left : Detect (fun i j k => s i.val j.val k.val) (leftNames.map p))
    (right : Detect (fun i j k => s (a₁+i.val) j.val k.val) (rightNames.map p)) :
    Detect (fun i j k => s i.val j.val k.val) (parentFactors p) := by
  intro H ha hb hc hα hβ hγ mask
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
    · exact fun i j k => mask (Fin.castAdd a₂ i) j k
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
    · exact fun i j k => mask (Fin.natAdd a₁ i) j k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first {s : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug (fun i j k => s (a₁+i) j k) a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug s (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

theorem swap_first_second {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s j i k) b a c r β α γ := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H j i k) = 0 := by
    refine detect _ hb ha ?_ hβ hα ?_ (fun i j k => mask j i k)
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hc t k
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hγ t k
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq j) i) k

theorem swap_last_two {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s i k j) a c b r α γ β := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H i k j) = 0 := by
    refine detect _ ?_ hc hb ?_ hγ hβ (fun i j k => mask i k j)
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using ha t i
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hα t i
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq i) k) j

theorem split_second {s : Mask} {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug s a b₁ c r₁ α₁ (β+r₂) γ₁)
    (two : Aug (fun i j k => s i (b₁+j) k) a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug s a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {s : Mask} {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug s a b c₁ r₁ α₁ β₁ (γ+r₂))
    (two : Aug (fun i j k => s i j (c₁+k)) a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug s a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- The row and column directions use the last basis vectors. Among the
remaining cells, only those outside the prescribed mask need first-axis fibers. -/
theorem matrix_leaf {s : Mask} {b c r α β γ : ℕ}
    (room : Fintype.card {p : Fin (b-r-γ) × Fin (c-r-β) // s 0 p.1.val p.2.val = false} ≤ α) :
    Aug s 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let U := {p : Fin rows × Fin cols // s 0 p.1.val p.2.val = false}
  let index (u : U) : Fin α := Fin.castLE room (Fintype.equivFin U u)
  have inject : Function.Injective index := by
    intro u v h
    exact (Fintype.equivFin U).injective (Fin.ext (congrArg (Fin.val (n := α)) h))
  let cellAt := Function.extend index (fun u : U => (u.val.1.val,u.val.2.val)) (fun _ => (0,0))
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord (rows+t.val)
      z := fun t => coord (cols+t.val)
      ay := fun t => coord (cellAt t).1
      az := fun t => coord (cellAt t).2
      bx := fun _ _ => 1
      bz := fun t => coord (cols+r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (rows+r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow prescribed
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

  by_cases jr : rows ≤ j.val
  · by_cases jt : j.val < rows+r
    · let t : Fin r := ⟨j.val-rows, by omega⟩
      have index' : rows+t.val = j.val := by dsimp [t]; omega
      have h := ordinaryRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
    · let t : Fin γ := ⟨j.val-(rows+r), by dsimp [rows] at *; omega⟩
      have index' : rows+r+t.val=j.val := by dsimp [t]; omega
      have h := extraRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+r+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
  by_cases kr : cols ≤ k.val
  · by_cases kt : k.val < cols+r
    · let t : Fin r := ⟨k.val-cols, by omega⟩
      have index' : cols+t.val = k.val := by dsimp [t]; omega
      have h := ordinaryCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
    · let t : Fin β := ⟨k.val-(cols+r), by dsimp [cols] at *; omega⟩
      have index' : cols+r+t.val=k.val := by dsimp [t]; omega
      have h := extraCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+r+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
  cases hmask : s 0 j.val k.val with
  | true => exact prescribed 0 j k hmask
  | false =>
    let u : U := ⟨(⟨j.val,by omega⟩,⟨k.val,by omega⟩),hmask⟩
    have here : cellAt (index u)=(j.val,k.val) := inject.extend_apply _ _ _
    have h := remaining (index u) 0
    change (∑ x : Fin b,∑ y : Fin c,coord (cellAt (index u)).1 x *
      coord (cellAt (index u)).2 y*H 0 x y)=0 at h
    rw [here] at h
    exact (cell j k).symm.trans h

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- Left block at a fixed first-axis position. The diagonal fibers run
through the whole block. At position zero the first two rows and columns vanish. -/
def firstMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 || k < 2))

/-- On the right, the diagonal fibers and two additional cross entries vanish. -/
def secondMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 && k < 2))

private def unitVec {n : ℕ} (u i : Fin n) : ℂ := if i = u then 1 else 0

private theorem pick {m n : ℕ} (u : Fin m) (v : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, unitVec u i * unitVec v j * H i j) = H u v := by
  simp [unitVec,ite_mul,Finset.sum_ite_eq']

private theorem pick_add {m n : ℕ} (u v : Fin m) (w : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, (unitVec u + unitVec v) i * unitVec w j * H i j) = H u w + H v w := by
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,pick]

/-- Use two additional points (u, y₀, z₀) and (u+v, y₁, z₁), with u
and v in different summands. Their cross equations give two entries
on the right before the left normal has been determined. -/
theorem coupled {a₁ a₂ b c r₁ r₂ : ℕ} (size : 0 < a₁ ∧ 0 < a₂ ∧ 2 ≤ b ∧ 2 ≤ c)
    (one : Aug firstMask a₁ b c r₁ r₂ 0 0)
    (two : Aug secondMask a₂ b c r₂ r₁ 0 0) :
    CriticalAugmented.Aug (a₁+a₂) b c (r₁+r₂+2) 0 0 0 := by
  obtain ⟨ha₁,ha₂,hb,hc⟩ := size
  obtain ⟨p,left,right⟩ := common_children (s := firstMask) (t := secondMask)
    (a₁ := a₁) (a₂ := a₂) (b := b) (c := c) (r₁ := r₁) (r₂ := r₂)
    (α := 0) (β₁ := 0) (β₂ := 0) (γ₁ := 0) (γ₂ := 0)
    (by simpa using one) (by simpa using two)
  let G := parentFactors p
  let u : Fin (a₁+a₂) := Fin.castAdd a₂ ⟨0,ha₁⟩
  let v : Fin (a₁+a₂) := Fin.natAdd a₁ ⟨0,ha₂⟩
  let y₀ : Fin b := ⟨0,by omega⟩
  let y₁ : Fin b := ⟨1,by omega⟩
  let z₀ : Fin c := ⟨0,by omega⟩
  let z₁ : Fin c := ⟨1,by omega⟩
  let F : Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂+2)) (Fin 0) (Fin 0) (Fin 0) ℂ :=
    ⟨Fin.append G.x ![unitVec u, unitVec u + unitVec v],
     Fin.append G.y ![unitVec y₀, unitVec y₁],
     Fin.append G.z ![unitVec z₀, unitVec z₁], G.ay,G.az,G.bx,G.bz,G.cx,G.cy⟩
  refine ⟨F,?_⟩
  intro H a b' c' _ _ _
  have ha (t : Fin (r₁+r₂)) (i : Fin (a₁+a₂)) :
      ∑ j, ∑ k, G.y t j * G.z t k * H i j k = 0 := by
    simpa [F] using a (Fin.castAdd 2 t) i
  have hy (t : Fin (r₁+r₂)) (j : Fin b) :
      ∑ i, ∑ k, G.x t i * G.z t k * H i j k = 0 := by
    simpa [F] using b' (Fin.castAdd 2 t) j
  have hz (t : Fin (r₁+r₂)) (k : Fin c) :
      ∑ i, ∑ j, G.x t i * G.y t j * H i j k = 0 := by
    simpa [F] using c' (Fin.castAdd 2 t) k
  have d₀ (i) : H i y₀ z₀ = 0 := by
    rw [← pick y₀ z₀ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 0) i
  have d₁ (i) : H i y₁ z₁ = 0 := by
    rw [← pick y₁ z₁ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 1) i
  have col₀ (j) : H u j z₀ = 0 := by
    exact (pick u z₀ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 0) j)
  have row₀ (k) : H u y₀ k = 0 := by
    exact (pick u y₀ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 0) k)
  have col₁ (j) : H u j z₁ + H v j z₁ = 0 := by
    exact (pick_add u v z₁ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 1) j)
  have row₁ (k) : H u y₁ k + H v y₁ k = 0 := by
    exact (pick_add u v y₁ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 1) k)
  have e₀₁ : H v y₀ z₁ = 0 := by simpa only [row₀,zero_add] using col₁ y₀
  have e₁₀ : H v y₁ z₀ = 0 := by simpa only [col₀,zero_add] using row₁ z₀
  have diag (i : Fin (a₁+a₂)) (j : Fin b) (k : Fin c) (h : j.val < 2 ∧ j.val = k.val) :
      H i j k = 0 := by
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0|h1
    · have ej : j = y₀ := Fin.ext h0
      have ek : k = z₀ := Fin.ext (h.2.symm.trans h0)
      rw [ej,ek,d₀]
    · have ej : j = y₁ := Fin.ext h1
      have ek : k = z₁ := Fin.ext (h.2.symm.trans h1)
      rw [ej,ek,d₁]
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [G,parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hy (Fin.natAdd r₁ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hz (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,rightNames,Fin.append_left,Fin.append_right] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [secondMask] at h
      rcases h with h|⟨hi,hj,hk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₂⟩ := Fin.ext hi
      subst i
      have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
      have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
      rcases ys with rfl|rfl <;> rcases zs with rfl|rfl
      · exact d₀ _
      · exact e₀₁
      · exact e₁₀
      · exact d₁ _
  have hv (j k) : H v j k=0 := congrFun (congrFun (congrFun hr ⟨0,ha₂⟩) j) k
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [G,parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hy (Fin.castAdd r₂ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hz (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,leftNames,Fin.append_left,Fin.append_right] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [firstMask] at h
      rcases h with h|⟨hi,hjk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₁⟩ := Fin.ext hi
      subst i
      rcases hjk with hj|hk
      · have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
        rcases ys with rfl|rfl
        · exact row₀ k
        · simpa only [hv,add_zero] using row₁ k
      · have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
        rcases zs with rfl|rfl
        · exact col₀ j
        · simpa only [hv,add_zero] using col₁ j
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

end CriticalAugmented.Masked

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

end DeficitCensus

/- # Three remaining starts through first dimension 59 -/

namespace Window59.Trees
open CriticalAugmented

private theorem ml (b c r x y z : ℕ) (room : (b-r-z)*(c-r-y) ≤ x := by decide) :
    Aug 1 b c r x y z := matrix_leaf room


/-- The child proof fixes the arguments before the parent is matched. -/
private abbrev Via {P : Prop} (_ : P) (Q : Prop) := Q

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug b a c r y x z) :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug a c b r x z y) :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} {e x y z : ℕ} (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    Via g (M (a+d) b c (r+s) k (m+u) (n+v) e x y z) := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    Via g (M a (b+d) c (r+s) (m+u) k (n+v) e x y z) := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    Via g (M a b (c+d) (r+s) (m+u) (n+v) k e x y z) := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) = true) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf (of_decide_eq_true h)

private theorem Q {a c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) = true) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) (of_decide_eq_true h))

private theorem R {a b r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) = true) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) (of_decide_eq_true h)))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

private theorem A (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@D 0
abbrev e:=@E 0
abbrev f:=@A 1
abbrev g:=@F 0
abbrev h:=@A 3
abbrev i:=@K 0
abbrev j:=@A 2
abbrev k:=@I 0
abbrev l:=@C 3
abbrev m:=@G 0
abbrev n:=@H 0
abbrev o:=@B 3
abbrev p:=@E 3
abbrev q:=@C 2
abbrev r:=@C 1
abbrev s:=@F 3
abbrev t:=@A 5
abbrev u:=@D 1
abbrev v:=@C 6
abbrev w:=@O 0
abbrev x:=@L 0
abbrev y:=@D 3
abbrev z:=@C 5
abbrev W:=@B 5

abbrev o2:=ml 29 30 0 450 0 14
abbrev FC:=ml 2 14 0 10 9 0
abbrev b2:=ml 2 6 1 5 0 0
abbrev bQ:=ml 2 6 0 6 3 0
abbrev Xh:=d b2 bQ
abbrev vY:=ml 2 8 0 8 0 1
abbrev c6:=ml 2 8 0 8 4 0
abbrev k9:=d vY c6
abbrev FD:=u FC (S 0 Xh k9)
abbrev aM:=ml 2 3 0 3 0 1
lemma aF:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aI:=w aM aF
abbrev cJ:=g aI aI
abbrev lA:=ml 3 9 0 18 0 1
abbrev eS:=ml 3 9 0 18 3 0
abbrev f7:=b lA eS
abbrev lB:=a cJ f7
abbrev Xi:=a FD lB
abbrev dR:=b (ml 3 5 0 0 0 3) (ml 3 5 0 0 5 0)
abbrev c7:=m aF dR
abbrev f8:=a aI aI
abbrev b3:=n aM f8
abbrev bR:=ml 2 3 1 2 0 0
abbrev vZ:=u bR bR
abbrev f9:=E 2 bR vZ
abbrev dS:=H 3 aM f9
abbrev aZ:=n aM aI
abbrev gA:=a dS aZ
abbrev iD:=h b3 gA
abbrev gB:=ml 2 4 0 4 2 0
abbrev v0:=d gB gB
abbrev b4:=a aF v0
abbrev Xj:=ml 2 7 0 14 0 0
abbrev dT:=a b4 (d Xj Xj)
abbrev FE:=d dT dT
abbrev Xk:=e dT FE
abbrev Xl:=ml 6 15 0 54 6 0
abbrev Xm:=b Xl Xl
abbrev v1:=a Xk Xm
abbrev FF:=l (r Xi Xi) (c (h (a c7 c7) iD) v1)
abbrev FG:=b o2 o2
abbrev Xn:=b FG FG
abbrev v2:=b Xn Xn
abbrev cK:=ml 2 15 0 12 9 0
abbrev o3:=b (ml 6 7 0 0 7 0) (ml 6 7 0 0 0 6)
abbrev Xo:=u b2 b2
abbrev dU:=E 2 b2 Xo
abbrev gC:=p bQ dU
abbrev bE:=g aZ aZ
abbrev Xp:=g gC bE
abbrev v3:=h o3 Xp
abbrev FH:=p cK v3
abbrev lC:=ml 7 7 0 28 0 3
abbrev gD:=b lC lC
abbrev bF:=ml 2 4 1 3 0 0
abbrev gE:=ml 2 4 0 4 0 1
abbrev eT:=d gE gB
abbrev dV:=e bF eT
abbrev lD:=b (ml 4 8 0 0 8 0) (ml 4 8 0 0 0 4)
abbrev FI:=ml 2 10 0 10 0 1
abbrev o4:=ml 2 10 0 10 5 0
abbrev o5:=d FI o4
abbrev FJ:=ml 2 16 0 16 0 1
abbrev o6:=ml 2 16 0 16 8 0
abbrev FK:=d FJ o6
abbrev Xq:=S 0 (S 0 eT o5) FK
abbrev Xr:=ml 5 30 0 100 10 0
abbrev Xs:=b Xr Xr
abbrev eU:=ml 2 15 0 10 10 0
abbrev o7:=ml 3 15 0 15 10 0
abbrev iE:=ml 3 15 0 15 0 2
abbrev v4:=e eU (b o7 iE)
abbrev FL:=e eU v4
abbrev Xt:=ml 10 15 0 100 5 0
abbrev Xu:=g FL (b Xt Xt)
abbrev Xv:=c (c (j FH (j gD (c (f dV dV) lD))) (e Xq Xs)) (g Xu Xu)
abbrev v5:=b o2 FG
abbrev v6:=b v5 v5
abbrev Xw:=W (b (B 10 o2 (F 5 FF FF)) v2) (b (b Xv v5) v6)
abbrev Xx:=F 15 Xw Xw
abbrev Xy:=F 30 Xx Xx
abbrev a0:=ml 2 7 0 7 0 1
abbrev aE:=d a0 a0
abbrev dW:=ml 2 2 1 1 0 0
abbrev bA:=ml 2 2 0 2 0 1
abbrev cL:=ml 2 2 0 0 0 2
abbrev bG:=X 0 0 0 cL (V cL)
abbrev a1:=Z 2 0 0 (U (V (U bA))) bG
abbrev bS:=n dW a1
abbrev bH:=d gE gE
abbrev v7:=S 0 bS bH
abbrev b5:=T 1 aE v7
abbrev v8:=c b5 FL
abbrev gF:=ml 2 15 0 6 12 0
abbrev dX:=ml 5 15 0 45 6 0
abbrev iF:=ml 5 15 0 45 0 2
abbrev iG:=ml 2 6 0 6 0 1
abbrev aD:=d iG iG
abbrev o8:=Z 2 0 0 (U (V (U bA))) aD
abbrev c8:=d vY vY
abbrev lE:=S 0 o8 c8
abbrev c9:=ml 6 7 0 21 0 3
abbrev cM:=b c9 c9
abbrev lF:=p iG dU
abbrev Xz:=g lF bE
abbrev iH:=h cM Xz
abbrev XA:=G 3 (r v8 v8) (l (e gF (e gF (b dX iF))) (p lE iH))
abbrev a2:=S 0 aE aE
abbrev v9:=a bS bH
abbrev lG:=T 1 aE v9
abbrev FM:=f a2 lG
abbrev XB:=ml 4 29 0 88 7 0
abbrev XC:=e FM (b XB XB)
abbrev XD:=ml 3 58 0 132 14 0
abbrev XE:=b XD XD
abbrev gG:=d bR aM
abbrev bB:=g aF aF
abbrev b6:=n aM bB
abbrev gH:=m gG b6
abbrev wA:=a gH b3
abbrev aS:=b (ml 3 7 0 0 0 3) (ml 3 7 0 0 7 0)
abbrev aG:=m aF bB
abbrev XF:=m gG aG
abbrev eV:=f aS XF
abbrev XG:=f wA eV
abbrev dY:=a aG aG
abbrev aA:=m aF dY
abbrev a3:=n aM aZ
abbrev o9:=m gG a3
abbrev bI:=b (ml 3 8 0 0 0 3) (ml 3 8 0 0 8 0)
abbrev lH:=a o9 bI
abbrev XH:=z (t XA XA) (l (f XC XC) (l XE (c (f XG (f aA lH)) XE)))
abbrev XI:=b (B 15 (ml 30 58 0 900 28 0) XH) (g v2 v2)
abbrev XJ:=F 15 XI XI
abbrev XK:=ml 58 120 0 3600 0 28
abbrev pA:=ml 3 58 0 63 37 0
abbrev a4:=n aM aG
abbrev wB:=e bF bH
abbrev XL:=f wB wB
abbrev wC:=j a4 XL
abbrev wD:=f (j aA wC) (f aA eV)
abbrev XM:=y wD wD
abbrev FN:=ml 15 58 0 555 21 0
abbrev FO:=c (C 12 (p pA (p pA (p pA (p pA (y pA wD))))) (v XM XM)) (b FN (b FN FN))
abbrev FP:=ml 30 58 0 1110 21 0
abbrev FQ:=ml 29 120 0 1800 0 14
abbrev XN:=b FQ (b FQ FQ)
abbrev XO:=b XN XN
abbrev gI:=ml 15 29 0 225 14 0
abbrev FR:=b gI gI
abbrev FS:=b gI FR
abbrev XP:=b FS FS
abbrev FT:=b XP XP
abbrev XQ:=b gI FT
abbrev XR:=g XQ XQ
abbrev XS:=W gI (W gI FF)
abbrev XT:=W (b (F 5 XS XS) v2) (b (b (W o2 Xv) v5) v6)
abbrev XU:=D 30 (b (b XH (g v6 v6)) (g XR XR)) (F 15 XT XT)
abbrev XV:=L 45 XU XU
abbrev FU:=A 90 XV XV
abbrev wE:=ml 7 58 0 161 35 0
abbrev b7:=n bR aI
abbrev XW:=f b7 b7
abbrev XX:=j b3 XW
abbrev gJ:=ml 2 7 1 6 0 0
abbrev aH:=a bB bB
abbrev iI:=a (e gJ aE) aH
abbrev XY:=f aA iI
abbrev FV:=ml 2 14 0 14 0 1
abbrev a5:=d FV FV
abbrev FW:=f a5 lG
abbrev FX:=u FW FW
abbrev XZ:=b wE wE
abbrev lI:=c b4 b4
abbrev b8:=c b4 lI
abbrev lJ:=w a0 b8
abbrev iJ:=n a0 lJ
abbrev X0:=ml 6 8 0 42 1 0
abbrev X1:=f (g iJ iJ) (c lG (a b8 (b X0 X0)))
abbrev FY:=ml 5 29 0 75 14 0
abbrev FZ:=b FY FY
abbrev X2:=b FZ FZ
abbrev X3:=d X2 X2
abbrev wF:=ml 7 58 0 203 29 0
abbrev F0:=b wF wF
abbrev wG:=b wF F0
abbrev pB:=n bR aG
abbrev wH:=a pB aS
abbrev F1:=ml 3 14 0 0 0 3
abbrev aT:=b F1 (ml 3 14 0 0 14 0)
abbrev X4:=a gH aH
abbrev X5:=f (f wH eV) (f aT X4)
abbrev X6:=ml 4 58 0 164 17 0
abbrev X7:=c X5 (b X6 X6)
abbrev X8:=v (d wF (b wG wG)) (D 6 (b F0 F0) (o X7 X7))
abbrev X9:=D 12 (D 2 (d (B 7 wE (B 7 wE (C 4 (f (j aA XX) XY) (j FX FX)))) (b XZ XZ)) (b (B 2 (ml 8 58 0 224 30 0) (f X1 X1)) (a X3 X3))) (B 6 X8 X8)
abbrev a6:=ml 2 11 0 11 0 1
abbrev bT:=n bG aF
abbrev wI:=d bQ bQ
abbrev gK:=a bT wI
abbrev wJ:=c gK gK
abbrev iK:=c gK wJ
abbrev F2:=e a6 iK
abbrev F3:=ml 5 7 0 0 0 5
abbrev F4:=ml 5 7 0 0 7 0
abbrev gL:=b F3 F4
abbrev wK:=f bS bS
abbrev F5:=l wK gA
abbrev wL:=h aS gA
abbrev Ya:=c wJ wJ
abbrev wM:=e a6 Ya
abbrev Yb:=a (w a6 (c gK Ya)) (g wM wM)
abbrev wN:=B 11 (ml 11 58 0 231 37 0) (a (A 11 (g F2 F2) (v (t gL F5) (l wL wL))) Yb)
abbrev wO:=a a4 bI
abbrev pC:=a aA wO
abbrev Yc:=c (h aA iD) pC
abbrev Yd:=l Yc Yc
abbrev Ye:=C 23 (C 11 wN wN) (C 12 wN (B 12 (ml 12 58 0 252 37 0) (A 6 Yd Yd)))
abbrev pD:=ml 45 58 0 945 37 0
abbrev Yf:=B 45 pD Ye
abbrev cN:=ml 2 14 0 14 7 0
abbrev F6:=d cN cN
abbrev wP:=ml 2 14 1 13 0 0
abbrev pE:=u wP wP
abbrev wQ:=ml 7 7 0 21 0 4
abbrev lK:=b wQ (b wQ wQ)
abbrev Yg:=c (B 2 (ml 4 14 0 16 10 0) (q F6 pE)) (g lK lK)
abbrev Yh:=ml 3 14 0 24 6 0
abbrev pF:=h aI dS
abbrev F7:=a pF aS
abbrev pG:=ml 3 7 0 12 3 0
abbrev F8:=b pG pG
abbrev wR:=d pG F8
abbrev wS:=c wR wR
abbrev Yi:=g wS wS
abbrev Yj:=ml 4 45 0 48 33 0
abbrev aU:=ml 2 5 0 5 0 1
abbrev aV:=d aU aU
abbrev lL:=S 0 aV aD
abbrev lM:=S 0 lL lL
abbrev Yk:=d b2 iG
abbrev Yl:=S 0 Yk aD
abbrev Ym:=f lM (f lL Yl)
abbrev aC:=m aF aH
abbrev wT:=b (ml 3 11 0 0 0 3) (ml 3 11 0 0 11 0)
abbrev lN:=a dR aG
abbrev wU:=m gG aZ
abbrev F9:=n aM aC
abbrev pH:=b (ml 3 12 0 0 0 3) (ml 3 12 0 0 12 0)
abbrev Yn:=y (B 2 Yj (u Ym Ym)) (o Yj (d (j (a (n bR aC) wT) (j lN (f wU wU))) (a (a lN lN) (a F9 pH))))
abbrev wV:=ml 5 7 0 20 3 0
abbrev wW:=b wV wV
abbrev Ga:=b wV wW
abbrev wX:=L 3 aI f9
abbrev pI:=O 3 bB wX
abbrev Gb:=O 3 b6 pI
abbrev Gc:=O 3 aG Gb
abbrev Gd:=ml 7 11 0 44 0 3
abbrev Ge:=d dR dR
abbrev wY:=o (ml 3 8 0 6 6 0) gA
abbrev wZ:=x aI aI
abbrev Yo:=c wY (a wZ wZ)
abbrev w0:=a aI bI
abbrev Yp:=d w0 w0
abbrev aN:=d aM aM
abbrev gM:=S 0 aN aN
abbrev dA:=a aN gM
abbrev cO:=a aD dA
abbrev lO:=e cK cO
abbrev Yq:=ml 8 15 0 72 6 0
abbrev Yr:=c lO (b Yq Yq)
abbrev dZ:=b (ml 4 7 0 0 7 0) (ml 4 7 0 0 0 4)
abbrev w1:=T 0 bG bG
abbrev bJ:=c w1 w1
abbrev Ys:=p cK (p cK (h dZ (a (O 3 gB dS) bJ)))
abbrev Gf:=ml 2 45 0 18 36 0
abbrev gN:=a a1 c8
abbrev Yt:=T 0 aD aD
abbrev w2:=a lM (a gN Yt)
abbrev iL:=b (ml 3 4 0 0 0 3) (ml 3 4 0 0 4 0)
abbrev lP:=w gB iL
abbrev Gg:=n bF lP
abbrev w3:=g a1 a1
abbrev Gh:=g w3 w3
abbrev Yu:=ml 4 11 0 22 0 2
abbrev pJ:=b Yu Yu
abbrev gO:=Z 2 0 0 (U (V (U bA))) bH
abbrev Gi:=S 0 gO aD
abbrev Yv:=f Gi Yl
abbrev Yw:=c (l (d Gf w2) (j (a (a Gg Gh) pJ) (u Yv Yv))) (e Gf (e Gf (e w2 (d w2 w2))))
abbrev Yx:=C 18 (B 10 (h (F 2 Yg Yg) (g (c (p Yh (p Yh (o (ml 3 14 0 6 12 0) F7))) (a wS wS)) (g Yi Yi))) (z Yn Yn)) (B 6 (A 6 (l (a (s Ga Gc) (b Gd (b Gd Gd))) (a (s (g Ge Ge) Yo) (c Yp Yp))) (B 6 (ml 15 23 0 138 0 9) (F 6 Yr (l Ys Ys)))) (o Yw Yw))
abbrev w4:=ml 3 29 0 24 21 0
abbrev lQ:=ml 3 7 0 7 0 2
abbrev bC:=e a0 b4
abbrev Yy:=d lQ bC
abbrev Yz:=a Yy Yy
abbrev cP:=ml 3 3 0 3 0 2
abbrev Gj:=X 3 0 0 cP (V cP)
abbrev Gk:=ml 3 5 0 10 0 1
abbrev Gl:=b Gk Gk
abbrev dB:=n Gj (d Gk Gl)
abbrev w5:=Z 3 0 0 (V (U aI)) (U (V (U aI)))
abbrev Gm:=a dB (a w5 w5)
abbrev w6:=ml 2 14 0 8 10 0
abbrev iM:=ml 3 15 0 30 0 1
abbrev gP:=ml 3 15 0 30 5 0
abbrev Gn:=b iM gP
abbrev YA:=a (u w6 (d wP cN)) Gn
abbrev YB:=q (e w4 (d w4 (a Yz Gm))) (B 2 (ml 6 29 0 108 11 0) (r YA YA))
abbrev Go:=ml 5 29 0 105 8 0
abbrev lR:=a b3 b3
abbrev YC:=h lR iD
abbrev eW:=b (ml 3 10 0 0 0 3) (ml 3 10 0 0 10 0)
abbrev w7:=a a3 eW
abbrev Gp:=a aA w7
abbrev bK:=d FV cN
abbrev w8:=d bK dT
abbrev w9:=e bK w8
abbrev YD:=ml 3 7 0 6 5 0
abbrev eX:=ml 3 5 0 9 2 0
abbrev eY:=ml 3 3 0 0 0 3
abbrev Gq:=X 0 0 0 (V eY) eY
abbrev b9:=b eY Gq
abbrev bU:=w aI b9
abbrev YE:=g bU bU
abbrev YF:=x b9 b9
abbrev YG:=n eY YF
abbrev xA:=ml 6 8 0 18 5 0
abbrev dC:=d iG bQ
abbrev dD:=Y 3 0 0 gM (U dC)
abbrev YH:=g dD dD
abbrev Gr:=a aV gM
abbrev Gs:=a Gr Gr
abbrev Gt:=d dW bA
abbrev xB:=Z 1 0 1 (V (U bA)) (U Gt)
abbrev pK:=a xB aN
abbrev YI:=S 0 pK aD
abbrev YJ:=ml 2 6 0 10 1 0
abbrev Gu:=d YJ YJ
abbrev YK:=ml 2 11 0 22 0 0
abbrev YL:=ml 2 23 0 38 4 0
abbrev Gv:=a (a (a bT Gu) (d YK YK)) (d YL YL)
abbrev YM:=e (f Gs (f Gi YI)) (e Gv (b (ml 3 45 0 90 0 1) (ml 3 45 0 90 15 0)))
abbrev eZ:=a aC aC
abbrev iN:=m aF eZ
abbrev xC:=a f8 f8
abbrev xD:=d bF gE
abbrev dE:=x a1 a1
abbrev YN:=g xD dE
abbrev YO:=a YN Gh
abbrev YP:=a YO pJ
abbrev pL:=d a6 a6
abbrev YQ:=T 1 pL YI
abbrev YR:=a Gs (a Gr Yt)
abbrev YS:=l (r YM YM) (l (e Gv (e Gv (a iN (a wT xC)))) (c (j YP (u YQ YQ)) (d YR YR)))
abbrev YT:=B 10 (F 6 (q YB YB) (l (l (b Go (b Go Go)) (p (b w4 w4) (d YC Gp))) (h (b (ml 12 14 0 98 0 5) (c w9 w9)) (s (g (e YD (n eX YE)) (d YG YG)) (g (o (ml 6 8 0 12 6 0) Xp) (b xA YH)))))) (W YS YS)
abbrev gQ:=ml 3 5 1 8 0 0
abbrev lS:=b gQ eX
abbrev Gw:=H 1 a1 lS
abbrev YU:=d wR wR
abbrev gR:=ml 3 3 0 6 0 1
abbrev cQ:=Z 6 0 0 (U (V (U gR))) b9
abbrev gS:=ml 4 4 0 12 0 1
abbrev iO:=b gS gS
abbrev iP:=X 12 0 0 (V gS) iO
abbrev YV:=w cQ iP
abbrev YW:=d YV YV
abbrev YX:=x YW YW
abbrev YY:=ml 6 7 0 18 4 0
abbrev Gx:=b YY YY
abbrev xE:=a Gx b8
abbrev xF:=c xE xE
abbrev YZ:=b xF xF
abbrev Y0:=g xF xF
abbrev Y1:=b Y0 Y0
abbrev Y2:=a (g (d (e (a Gw bC) (a YU YU)) (g YX YX)) (b YZ YZ)) (b Y1 Y1)
abbrev Y3:=d c6 c6
abbrev bL:=a b4 Y3
abbrev lT:=c bL bL
abbrev xG:=c lT lT
abbrev d0:=c bL xG
abbrev Y4:=m bL (g d0 d0)
abbrev Y5:=a Y4 Y4
abbrev Y6:=b Y5 Y5
abbrev Gy:=ml 4 7 0 21 0 1
abbrev d1:=b Gy Gy
abbrev iQ:=b Gy d1
abbrev Gz:=ml 3 8 0 12 4 0
abbrev xH:=d aZ aZ
abbrev cA:=c bL lT
abbrev GA:=b cA cA
abbrev GB:=d GA GA
abbrev Y7:=c cA cA
abbrev GC:=c bL Y7
abbrev Y8:=b GC GC
abbrev aO:=ml 2 15 0 15 0 1
abbrev cR:=e aO lT
abbrev GD:=g xG xG
abbrev Y9:=m cR (m bL GD)
abbrev Za:=b Y9 Y9
abbrev Zb:=l (f Y2 Y2) (h (b Y6 Y6) (a (g (d (s (g iQ iQ) (g (p Gz wY) (g xH xH))) GB) (b Y8 Y8)) (b Za Za)))
abbrev Zc:=A 120 (F 135 (C 21 X9 X9) (B 45 (B 45 Ye Yf) (B 45 (b pD (b pD pD)) (B 45 pD Yf)))) (B 10 (C 40 (A 35 Yx Yx) (A 20 YT YT)) (z Zb Zb))
abbrev Zd:=B 297 Zc Zc
abbrev d2:=a xB bH
abbrev GF:=ml 4 7 0 16 3 0
abbrev pM:=a dE dE
abbrev Ze:=f w9 (a (c d2 (b GF GF)) (c pM pM))
abbrev Zf:=B 1 Ze Ze
abbrev xI:=a d2 c8
abbrev GG:=f a2 xI
abbrev Zg:=ml 5 58 0 185 21 0
abbrev Zh:=c (f GG GG) (b Zg Zg)
abbrev lU:=a bC bC
abbrev pN:=e cN lU
abbrev Zi:=ml 2 3 0 6 0 0
abbrev cS:=a aF (d Zi Zi)
abbrev dF:=d dC cS
abbrev Zj:=e c6 pM
abbrev Zk:=ml 5 58 0 155 27 0
abbrev Zl:=b Zk Zk
abbrev xJ:=ml 9 58 0 261 29 0
abbrev Zm:=b xJ (b xJ xJ)
abbrev Zn:=B 1 (C 4 (j Zf Zf) (B 2 Zh Zh)) (e (e (f (a pN w8) (f pN (a (n xD dF) Zj))) (b Zl Zl)) (b xJ (b Zm Zm)))
abbrev Zo:=D 9 Zn Zn
abbrev Zp:=ml 11 29 0 154 15 0
abbrev Zq:=b Zp Zp
abbrev Zr:=b Zq Zq
abbrev xK:=b Zr Zr
abbrev Zs:=ml 5 29 0 70 15 0
abbrev Zt:=b Zs Zs
abbrev Zu:=b Zt Zt
abbrev Zv:=d Zu Zu
abbrev pO:=a aG bI
abbrev Zw:=d pO pO
abbrev Zx:=d c7 c7
abbrev xL:=G 3 wZ pI
abbrev Zy:=h Zx xL
abbrev Zz:=ml 3 29 0 21 22 0
abbrev ZA:=b Zz Zz
abbrev GH:=ml 8 29 0 120 14 0
abbrev xM:=b GH (b GH GH)
abbrev ZB:=b (c (h Zw Zy) (d ZA ZA)) xM
abbrev xN:=D 6 (d xK xK) (B 6 (c Zv Zv) (l ZB ZB))
abbrev ZC:=F 6 xN xN
abbrev xO:=ml 21 58 0 441 37 0
abbrev GI:=b xO xO
abbrev bV:=c bT bT
abbrev aW:=g bT bV
abbrev bW:=n aU aW
abbrev pP:=g bW bW
abbrev a7:=e aU bT
abbrev e0:=e aU a7
abbrev d3:=w aU e0
abbrev xP:=n aU d3
abbrev xQ:=n aU xP
abbrev pQ:=n aU xQ
abbrev ZD:=g F5 pQ
abbrev ZE:=F 5 pP ZD
abbrev ZF:=t (g pP pP) ZE
abbrev ZG:=B 21 xO (C 11 (B 10 (ml 10 58 0 210 37 0) (t ZF ZF)) wN)
abbrev GJ:=B 21 (b xO GI) ZG
abbrev ZH:=B 21 GJ (b ZG (b GI GI))
abbrev ZI:=ml 24 58 0 672 30 0
abbrev e1:=d bF gB
abbrev xR:=S 0 e1 eT
abbrev ZJ:=S 0 xR k9
abbrev xS:=f (S 0 bK bK) (f bK ZJ)
abbrev GK:=E 2 xS (u xS xS)
abbrev ZK:=ml 6 29 0 114 10 0
abbrev ZL:=b ZK ZK
abbrev GM:=ml 24 29 0 336 15 0
abbrev GN:=b GM GM
abbrev ZM:=b GN GN
abbrev GO:=ml 7 29 0 105 14 0
abbrev ZN:=b GO (b GO GO)
abbrev ZO:=b ZN ZN
abbrev ZP:=d ZO ZO
abbrev ZQ:=c ZP ZP
abbrev ZR:=d FT FT
abbrev cB:=e a0 bC
abbrev GP:=a cB cB
abbrev bD:=ml 2 4 0 2 3 0
abbrev ZS:=E 1 bD b7
abbrev GQ:=f d1 (g ZS bJ)
abbrev ZT:=ml 7 29 0 98 15 0
abbrev ZU:=b ZT ZT
abbrev GR:=b ZU ZU
abbrev ZV:=c (j (b GP GP) (u GQ GQ)) GR
abbrev ZW:=B 2 ZV ZV
abbrev xT:=ml 6 15 0 48 7 0
abbrev ZX:=a Xk (b xT xT)
abbrev GS:=d GR GR
abbrev ZY:=ml 13 29 0 182 15 0
abbrev ZZ:=b ZY ZY
abbrev GU:=b ZZ ZZ
abbrev GV:=b GU GU
abbrev Z0:=F 1 (C 4 ZW ZW) (c (d (c GG ZX) GS) GV)
abbrev Z1:=B 9 Z0 Z0
abbrev Z2:=D 18 Z1 Z1
abbrev GW:=ml 4 14 0 28 7 0
abbrev GX:=ml 4 14 0 28 0 2
abbrev xU:=f (b GW GX) GQ
abbrev Z3:=b (r xU xU) xM
abbrev GY:=ml 6 58 0 222 21 0
abbrev gT:=ml 3 7 0 9 4 0
abbrev Z4:=b gT gT
abbrev d4:=e a0 lI
abbrev GZ:=b d4 d4
abbrev xV:=b cR cR
abbrev Z5:=a (a (d (m b7 iO) (d Z4 Z4)) GZ) xV
abbrev Z6:=r Z5 Z5
abbrev Z7:=c Z6 GU
abbrev Z8:=B 2 Z7 Z7
abbrev Z9:=A 4 Z8 Z8
abbrev paA:=C 8 (c (y (j Z3 Z3) (b (e wD (b GY (b GY GY))) (a xM xM))) (a xK xK)) Z9
abbrev paB:=B 15 paA paA
abbrev xW:=ml 6 29 0 84 15 0
abbrev paC:=b xW xW
abbrev paD:=b paC paC
abbrev paE:=a paD paD
abbrev paF:=ml 12 29 0 168 15 0
abbrev paG:=b paF paF
abbrev G0:=b paG paG
abbrev paH:=a G0 G0
abbrev paI:=ml 6 58 0 126 37 0
abbrev G1:=f aT eV
abbrev paJ:=ml 3 58 0 105 23 0
abbrev paK:=c Z6 G0
abbrev paL:=ml 23 29 0 322 15 0
abbrev paM:=b paL paL
abbrev paN:=b paM paM
abbrev paO:=ml 6 14 0 54 5 0
abbrev G2:=b paO paO
abbrev paP:=ml 6 29 0 102 12 0
abbrev G3:=b paP paP
abbrev xX:=C 8 (c (d (c xS (a (a G2 cA) G3)) (a GS GS)) (a GV GV)) Z9
abbrev G4:=F 9 xX xX
abbrev pR:=m (b cL cL) aF
abbrev paQ:=w pR d3
abbrev paR:=g paQ paQ
abbrev cC:=d aO aO
abbrev G5:=a f9 iL
abbrev pS:=a G5 bI
abbrev xY:=c (l cC pS) cR
abbrev paS:=h (g paR paR) xY
abbrev paT:=ml 11 58 0 363 25 0
abbrev G6:=ml 2 28 0 28 0 1
abbrev paU:=ml 2 28 0 28 14 0
abbrev paV:=d G6 paU
abbrev G7:=f paV (T 1 bK ZJ)
abbrev pT:=a F6 bL
abbrev iR:=c pT (c pT pT)
abbrev paW:=ml 12 29 0 204 12 0
abbrev paX:=c (c (q G7 (r G7 G7)) (a iR G3)) (a (c iR iR) (b paW paW))
abbrev G8:=l (B 6 (ml 21 58 0 525 33 0) (c (h paS paS) (b paT paT))) (o ZI paX)
abbrev G9:=B 9 G8 xX
abbrev paY:=B 18 (B 9 G8 G8) G9
abbrev paZ:=B 18 G4 G4
abbrev qtI:=C 456 (D 594 Zd Zd) (A 171 (D 132 (F 93 (B 24 (C 18 Zo Zo) (F 12 ZC ZC)) (D 9 (D 42 (B 21 GJ GJ) ZH) (d (b (b (B 9 ZI (l (l GK GK) (c GK (a ZL v1)))) (a ZM ZM)) (a ZQ ZQ)) (a ZR ZR)))) (F 60 (L 36 Z2 Z2) (B 30 paB paB))) (D 72 (B 72 (B 18 (F 4 (l (c (e (B 2 (ml 4 58 0 120 28 0) (f xU xU)) paE) paH) (c (c (o paI (o paI (c (f (j aT wC) G1) (b paJ paJ)))) paE) paH)) (c (j paK paK) (a paN paN))) G4) (F 36 paY paY)) (B 36 paZ paZ)))
abbrev Ha:=ml 5 58 0 125 33 0
abbrev pU:=S 0 xD bH
abbrev e2:=T 1 aE pU
abbrev Hb:=f a5 e2
abbrev iS:=a a3 aC
abbrev iT:=a o9 aH
abbrev pa0:=f aA iT
abbrev pa1:=f (a (f pB pB) iS) pa0
abbrev xZ:=ml 9 58 0 297 25 0
abbrev Hc:=b xZ xZ
abbrev Hd:=ml 3 58 0 75 33 0
abbrev pa2:=o (c (D 5 Ha (W Ha (W Ha (p (f Hb Hb) pa1)))) (b xZ (b Hc Hc))) (b (c (p Hd (p Hd (y Hd pa1))) (b xZ Hc)) (c wG wG))
abbrev pa3:=D 12 (D 8 pa2 pa2) (A 6 xN xN)
abbrev pa4:=b GM GN
abbrev pa5:=b FY FZ
abbrev pa6:=d pa5 pa5
abbrev pa7:=c pa6 pa6
abbrev pa8:=c pa7 pa7
abbrev pa9:=b pa8 pa8
abbrev pbA:=l ZH (b (b paX (a pa4 pa4)) (a pa9 pa9))
abbrev pbB:=B 27 G9 (B 18 xX G9)
abbrev pbC:=A 90 (F 90 (D 28 pa3 pa3) (B 45 pbA pbA)) (F 45 pbB pbB)
abbrev He:=D 236 pbC pbC
abbrev pbD:=ml 30 58 0 810 31 0
abbrev pbE:=ml 5 15 0 50 5 0
abbrev pbF:=c b5 (b pbE pbE)
abbrev pbG:=e cK lO
abbrev pbH:=s (e cK (e cK (e cK pbG))) (l cO v3)
abbrev pbI:=ml 7 15 0 70 5 0
abbrev pbJ:=b pbI pbI
abbrev d5:=S 0 bG aV
abbrev pbK:=j d5 (S 1 bS bS)
abbrev aX:=S 0 d5 c8
abbrev pbL:=c aX aX
abbrev x0:=e eU pbL
abbrev pbM:=ml 4 15 0 40 5 0
abbrev pbN:=f w9 (c b5 (b pbM pbM))
abbrev pbO:=ml 3 58 0 123 17 0
abbrev pbP:=b pbO pbO
abbrev gU:=ml 15 58 0 405 31 0
abbrev Hf:=ml 3 58 0 81 31 0
abbrev Hg:=a pF aH
abbrev iU:=n aM aH
abbrev lV:=a iU eZ
abbrev e3:=S 0 gG bH
abbrev pbQ:=a e3 aE
abbrev pbR:=ml 4 15 0 30 0 2
abbrev Hh:=b pbR pbR
abbrev pbS:=a (u pbQ pbQ) Hh
abbrev Hi:=B 4 (ml 4 58 0 108 31 0) (j pbS pbS)
abbrev Hj:=B 15 gU (B 15 gU (B 15 gU (B 15 gU (C 8 (E 4 (y Hf (a (h aA Hg) lV)) Hi) (C 4 Hi Hi)))))
abbrev pbT:=C 15 Hj Hj
abbrev pbU:=B 15 (b gU gU) (B 15 gU (B 15 gU Hj))
abbrev pbV:=ml 7 30 0 90 0 4
abbrev pbW:=b pbV pbV
abbrev pV:=a aA aA
abbrev aK:=m aF pV
abbrev pbX:=ml 4 30 0 60 0 2
abbrev Hk:=c aK (b pbX pbX)
abbrev pbY:=ml 15 30 0 210 0 8
abbrev Hl:=c (c pbW Hk) (b pbY pbY)
abbrev aP:=e aO bL
abbrev pbZ:=a FD aP
abbrev iV:=n a0 iJ
abbrev pb0:=ml 2 6 0 12 0 0
abbrev pW:=d pb0 pb0
abbrev iW:=a aF pW
abbrev x1:=ml 3 6 0 12 2 0
abbrev Hm:=b x1 x1
abbrev iX:=ml 3 4 0 6 2 0
abbrev d6:=b iX iX
abbrev pX:=g dS d6
abbrev pb1:=p cS pX
abbrev pb2:=G 3 Hm pb1
abbrev pY:=g (W (ml 15 29 0 180 17 0) (l (r pbZ pbZ) (h (g iV iV) (s iV (p iW pb2))))) FS
abbrev Hn:=ml 7 30 0 105 15 0
abbrev Ho:=b Hn Hk
abbrev pZ:=S 0 aX aX
abbrev Hp:=ml 2 30 0 30 0 1
abbrev e4:=ml 2 30 0 30 15 0
abbrev Hq:=d Hp e4
abbrev pb3:=Y 15 0 0 pZ (U Hq)
abbrev pb4:=b pY (c (c Ho Ho) (c Ho (b (ml 8 30 0 90 0 5) (c pb3 pb3))))
abbrev pb5:=b Hl Hl
abbrev pb6:=W (W (W Hl pY) pb4) (b pY (b pb5 pb5))
abbrev pb7:=F 15 pb6 pb6
abbrev pb8:=ml 15 29 0 270 11 0
abbrev x2:=c b3 b3
abbrev iY:=b (ml 4 6 0 0 6 0) (ml 4 6 0 0 0 4)
abbrev Hr:=g gC iY
abbrev Hs:=ml 6 15 0 30 0 4
abbrev pb9:=b (ml 6 15 0 30 10 0) Hs
abbrev pcA:=e bR aN
abbrev p0:=e bQ cJ
abbrev pcB:=g (f pcA pcA) p0
abbrev Ht:=h pcB Xz
abbrev pcC:=e eU FL
abbrev pcD:=e eU pcC
abbrev pcE:=ml 7 30 0 140 10 0
abbrev x3:=e bF v0
abbrev x4:=d gO gO
abbrev pcF:=W (F 10 (b pb8 pb8) (F 5 (q (p eU (h x2 Hr)) (c (E 2 eU pbK) v4)) (z (e eU pb9) (z aX Ht)))) (l (q (a pcD pcD) (f v8 v8)) (l (b pcE pcE) (c (f (r e2 e2) (f dZ (m x3 x4))) (a v4 v4))))
abbrev pcG:=W (W pY pY) pb4
abbrev pcH:=ml 2 29 0 50 4 0
abbrev pcI:=ml 2 15 0 30 0 0
abbrev x5:=d pcI pcI
abbrev pcJ:=a dT x5
abbrev pcK:=d gJ a0
abbrev gV:=S 0 pcK aE
abbrev Hu:=ml 2 14 0 0 14 0
abbrev gW:=e Hu aA
abbrev aQ:=a c7 aH
abbrev gX:=w bR aF
abbrev pcL:=f gX gX
abbrev e5:=ml 2 8 1 7 0 0
abbrev Hv:=d e5 vY
abbrev x6:=T 1 aE Hv
abbrev pcM:=f (f a5 x6) FW
abbrev pcN:=D 2 pcM pcM
abbrev gY:=ml 15 58 0 450 28 0
abbrev pcO:=b gY gY
abbrev pcP:=b gP gP
abbrev d7:=d gP pcP
abbrev x7:=d aP d7
abbrev pcQ:=e aP x7
abbrev pcR:=d d7 d7
abbrev e6:=ml 6 15 0 45 0 3
abbrev pcS:=g pcR (e d7 (b e6 cA))
abbrev p1:=ml 2 7 0 4 5 0
abbrev gZ:=T 1 aN xD
abbrev x8:=E 1 p1 gZ
abbrev pcT:=u x8 x8
abbrev pcU:=F 2 pcT pcT
abbrev pcV:=B 15 gY (B 15 gY (B 15 gY (B 15 gY (A 15 (m (c pcQ pcQ) pcS) (m (F 8 (B 7 (ml 7 14 0 28 10 0) (A 7 lJ (E 6 gJ (l G5 G5)))) (F 4 pcU pcU)) pcS)))))
abbrev pcW:=b gI (b FR FR)
abbrev pcX:=b gI (b pcW pcW)
abbrev pcY:=d pcX pcX
abbrev p2:=ml 29 45 0 630 0 15
abbrev pcZ:=b p2 (b p2 p2)
abbrev pc0:=b p2 (b pcZ pcZ)
abbrev pc1:=b p2 (b pc0 pc0)
abbrev Hw:=b bW bW
abbrev pc2:=O 3 iX wX
abbrev pc3:=L 3 (u bS bS) pc2
abbrev pc4:=O 5 bV pc3
abbrev pc5:=t Hw (H 5 bV pc4)
abbrev pc6:=ml 5 29 0 60 17 0
abbrev pc7:=b pc6 pc6
abbrev Hx:=b pc7 pc7
abbrev pc8:=f a5 b5
abbrev pc9:=c pc8 G3
abbrev pdA:=ml 14 16 0 96 0 8
abbrev pdB:=g (b pdA pdA) GD
abbrev pdC:=B 2 (c (d (t (a Hw Hw) pc5) Hx) (d Hx Hx)) (b (r pc9 pc9) (b pdB pdB))
abbrev pdD:=D 7 pdC pdC
abbrev pdE:=F 14 pdD pdD
abbrev x9:=a Gq aH
abbrev pdF:=c x9 x9
abbrev pdG:=e (ml 2 22 0 6 19 0) (a pdF pdF)
abbrev pdH:=l bL pS
abbrev pdI:=c aP aP
abbrev yA:=e aO d0
abbrev pdJ:=s (c pdG pdG) (g (c pdH pdI) yA)
abbrev yB:=a d4 d4
abbrev dG:=u bD bS
abbrev Hy:=E 1 bD dG
abbrev p3:=G 1 aZ Hy
abbrev yC:=w pW aW
abbrev yD:=g x4 x4
abbrev pdK:=f (c yB yB) (g (g p3 yC) (g yD yD))
abbrev pdL:=ml 13 58 0 403 27 0
abbrev pdM:=q (h pdJ pdJ) (c (f pdK pdK) (b pdL pdL))
abbrev pdN:=B 8 pdM pdM
abbrev pdO:=B 16 pdN pdN
abbrev qtT:=D 161 (F 120 (D 30 (B 30 (B 30 (B 15 pbD (B 15 pbD (z (t (s (r pbF pbF) pbH) (s (q pbJ (c pbK x0)) pbH)) (l (f pbN pbN) (l pbP (c X5 pbP)))))) pbT) (C 15 pbU pbU)) pb7) (D 90 pb7 (B 30 (B 30 (F 15 pcF pcF) pbT) (F 15 pcG pcG)))) (B 120 (g (c (D 15 (B 15 (b (C 8 (p (ml 2 58 0 15 51 0) (p (a (d pcH pcH) pcJ) (j (a (d gV bK) gW) (E 2 (ml 2 30 0 8 26 0) (j aQ (a pcL iU)))))) (C 4 pcN pcN)) pcO) pcV) (B 15 pcO (B 15 gY (B 15 gY pcV)))) (a pcY pcY)) (g pc1 pc1)) (F 64 (F 28 pdE pdE) (B 32 pdO pdO)))
abbrev yE:=ml 7 29 0 126 11 0
abbrev Hz:=b yE yE
abbrev pdP:=t bW F5
abbrev pdQ:=ml 2 14 0 0 0 2
abbrev iZ:=e pdQ aA
abbrev e7:=e Hu iZ
abbrev yF:=g bV bV
abbrev pdR:=ml 5 29 0 55 18 0
abbrev pdS:=b pdR pdR
abbrev yG:=d (b (t (a bW bW) pdP) (a e7 (a gL yF))) (b pdS pdS)
abbrev HA:=z (b yE (b Hz Hz)) yG
abbrev dH:=d aA aA
abbrev pdT:=ml 3 29 0 33 18 0
abbrev pdU:=b pdT pdT
abbrev pdV:=l (b yE Hz) (c (h dH Zy) (d pdU pdU))
abbrev yH:=D 11 (W HA HA) (B 6 HA (o pdV pdV))
abbrev pdW:=L 21 yH yH
abbrev pdX:=ml 6 29 0 66 18 0
abbrev lW:=c a4 a4
abbrev pdY:=o pdX (o pdX (h (a lW lW) iH))
abbrev pdZ:=C 11 (D 5 yG yG) (D 6 yG (y pdY pdY))
abbrev d8:=w aU bV
abbrev pd0:=ml 9 10 0 45 5 0
abbrev pd1:=t (g (g d8 d8) (b pd0 pd0)) ZE
abbrev HB:=ml 3 6 0 0 0 3
abbrev bX:=b HB (ml 3 6 0 0 6 0)
abbrev yI:=s bX gC
abbrev yJ:=g iK iK
abbrev HC:=m gK yJ
abbrev pd2:=ml 21 29 0 231 18 0
abbrev pd3:=b pd2 pd2
abbrev pd4:=b pd3 pd3
abbrev pd5:=d iR (b iR iR)
abbrev pd6:=e iR (c pd5 pd5)
abbrev pd7:=a pd6 pd6
abbrev pd8:=b pd7 pd7
abbrev HD:=ml 2 16 1 15 0 0
abbrev HF:=f paV (T 1 bK (d HD o6))
abbrev HG:=E 2 HF (u HF HF)
abbrev pd9:=ml 6 29 0 120 9 0
abbrev peA:=ml 24 58 0 696 29 0
abbrev peB:=ml 6 58 0 174 29 0
abbrev peC:=b peB peB
abbrev yK:=b peC peC
abbrev HH:=c yK yK
abbrev peD:=d yK yK
abbrev p4:=d peD peD
abbrev yL:=G 3 aF f9
abbrev cT:=a aH aH
abbrev i0:=ml 3 14 0 21 7 0
abbrev HI:=d i0 aA
abbrev peE:=ml 3 15 0 6 13 0
abbrev g0:=b (ml 3 9 0 0 0 3) (ml 3 9 0 0 9 0)
abbrev yM:=a f8 g0
abbrev peF:=b peE yM
abbrev peG:=a (y (ml 3 29 0 42 15 0) (a (a yL aH) cT)) (a HI peF)
abbrev peH:=y peG peG
abbrev peI:=c (d (b (v peH peH) HH) p4) (d p4 p4)
abbrev peJ:=B 33 (F 105 (F 42 pdW pdW) (D 63 (A 21 yH yH) (B 21 (A 21 pdZ pdZ) (b (B 21 (ml 21 58 0 462 36 0) (C 11 (B 10 (ml 10 58 0 220 36 0) (t pd1 pd1)) (B 11 (ml 11 58 0 242 36 0) (A 11 Yb (a (v (l (f d2 d2) F7) (h yI yI)) (n a6 HC)))))) (a pd4 pd4))))) (F 24 (D 9 (d pd8 pd8) (b (b (b (l (l HG HG) (c HG (a v1 (b pd9 pd9)))) (b peA peA)) (c HH HH)) (c p4 p4))) (B 12 peI peI))
abbrev HJ:=A 2246 (F 1644 (F 360 (D 180 (B 105 (A 60 Xy Xy) (B 45 (A 30 XJ XJ) (b (B 45 (b XK XK) (A 15 (F 15 FO FO) (g FO (b FP (b FP FP))))) (c XO XO)))) FU) (D 180 FU FU)) qtI) (F 1302 (C 472 He He) (C 830 He (A 444 qtT (L 222 peJ peJ))))
lemma q1Z:Aug 58 482 537 13965 0 0 0:=F 9310 HJ (C 4655 HJ HJ)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qt1:M 1 4 26 0 48 0 0 1 0 0 0:=P rfl
lemma qt2:M 3 4 1 0 1 0 6 1 1 0 0:=R rfl
lemma qt3:M 1 2 2 0 1 1 0 1 1 0 1:=P rfl
lemma qt4:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
abbrev peK:=ml 2 3 0 4 1 0
abbrev p5:=d peK peK
abbrev i1:=d aS aS
abbrev peL:=d aT aT
lemma qt5:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma qt6:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
lemma qt7:M 2 2 1 0 0 0 2 1 6 0 0:=R rfl
lemma qt8:M 2 2 1 0 0 0 2 1 6 0 1:=R rfl
lemma qt9:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma quA:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
lemma quB:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma quC:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
lemma quD:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma quE:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
abbrev bY:=d FI FI
abbrev peM:=b (ml 4 10 0 0 10 0) (ml 4 10 0 0 0 4)
abbrev peN:=ml 6 10 0 0 10 0
abbrev yN:=ml 6 10 0 0 0 6
abbrev peO:=b peN yN
abbrev peP:=c o5 peO
abbrev lX:=b (ml 5 14 0 0 0 5) (ml 5 14 0 0 14 0)
abbrev peQ:=b lX lX
lemma quJ:M 1 3 3 0 4 1 0 1 14 0 0:=P rfl
lemma quK:M 1 3 3 0 4 0 1 1 15 0 0:=P rfl
lemma quL:M 1 3 3 0 4 1 0 1 16 0 0:=P rfl
lemma quM:M 1 3 3 0 4 0 1 1 17 0 0:=P rfl
lemma quN:M 1 3 3 0 4 1 0 1 18 0 0:=P rfl
lemma quO:M 1 3 3 0 4 0 1 1 19 0 0:=P rfl
abbrev g1:=ml 3 6 0 3 5 0
lemma quP:M 2 2 1 0 0 0 2 1 20 0 0:=R rfl
lemma quQ:M 2 2 1 0 0 0 2 1 20 0 1:=R rfl
lemma quR:M 1 4 3 0 4 0 2 1 22 0 0:=P rfl
lemma quS:M 1 4 3 0 4 0 2 1 23 0 0:=P rfl
lemma quT:M 1 4 3 0 4 0 2 1 24 0 0:=P rfl
lemma quU:M 1 4 3 0 4 0 2 1 25 0 0:=P rfl
lemma quV:M 1 4 3 0 4 0 2 1 26 0 0:=P rfl
lemma quW:M 2 1 2 0 0 2 0 1 27 0 0:=Q rfl
lemma quX:M 2 1 2 0 0 2 0 1 27 1 0:=Q rfl
abbrev HK:=d cO cO
abbrev peR:=d HK HK
abbrev peS:=g a3 a3
abbrev lY:=g dC peS
abbrev p6:=b (ml 6 8 0 0 8 0) (ml 6 8 0 0 0 6)
abbrev HL:=a lY p6
abbrev peT:=e cK (c HL HL)
abbrev qu0:=i (i (i (I 1 (J 0 (k (k quJ quK) (k quL (k quM (k quN quO)))) (N (U (V g1)))) (I 1 (J 0 (i (i quP quQ) (N (U (V (U bA))))) (N (U aN))) (I 1 quR (I 1 quS (I 1 quT (I 1 quU (I 1 quV (i (J 0 (J 1 (J 0 quW quX) (N (U dW))) (N (U bA))) (N (V (U bD))))))))))) (N (U (V (U HK))))) (N (U (V (c peR peR))))) (N (U (V (b peT peT))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qu1:M 1 4 26 0 52 0 0 1 0 0 26:=P rfl
abbrev i2:=ml 4 6 0 18 0 1
abbrev i3:=b i2 i2
abbrev p7:=f i3 (e gJ bC)
abbrev peU:=f p7 p7
abbrev HN:=ml 3 26 0 0 0 3
abbrev aJ:=b HN (ml 3 26 0 0 26 0)
abbrev peV:=d aJ aJ
abbrev HO:=ml 4 26 0 52 0 2
abbrev e8:=b HO HO
abbrev p8:=d e8 e8
abbrev HQ:=c p8 p8
abbrev a8:=ml 2 13 0 13 0 1
abbrev cU:=a wI b4
abbrev i4:=e a8 cU
abbrev HR:=d i4 i4
abbrev peW:=ml 2 13 1 12 0 0
abbrev peX:=e peW cU
lemma qu3:M 1 3 3 0 4 0 1 1 29 0 0:=P rfl
lemma qu4:M 1 3 3 0 4 0 1 1 30 0 0:=P rfl
lemma qu5:M 1 3 3 0 4 0 1 1 31 0 0:=P rfl
lemma qu6:M 1 3 3 0 4 1 0 1 32 0 0:=P rfl
lemma qu7:M 1 3 3 0 4 0 1 1 33 0 0:=P rfl
lemma qu8:M 1 3 3 0 4 0 1 1 34 0 0:=P rfl
lemma qu9:M 1 3 3 0 4 1 0 1 35 0 0:=P rfl
lemma qvA:M 1 3 3 0 4 0 1 1 36 0 0:=P rfl
lemma qvB:M 1 3 3 0 4 0 1 1 37 0 0:=P rfl
lemma qvC:M 1 3 3 0 4 0 1 1 38 0 0:=P rfl
lemma qvD:M 1 3 3 0 4 0 1 1 39 0 0:=P rfl
lemma qvE:M 1 3 3 0 4 1 0 1 40 0 0:=P rfl
lemma qvF:M 1 3 3 0 4 0 1 1 41 0 0:=P rfl
abbrev HS:=ml 3 13 0 3 12 0
lemma qvG:M 2 2 1 0 0 0 2 1 42 0 0:=R rfl
lemma qvH:M 2 2 1 0 0 0 2 1 42 0 1:=R rfl
lemma qvI:M 2 2 1 0 0 0 2 1 44 0 0:=R rfl
lemma qvJ:M 2 2 1 0 0 0 2 1 44 0 1:=R rfl
lemma qvK:M 2 2 1 0 0 0 2 1 46 0 0:=R rfl
lemma qvL:M 2 2 1 0 0 0 2 1 46 0 1:=R rfl
lemma qvM:M 3 2 1 0 0 0 3 1 48 0 0:=R rfl
lemma qvN:M 3 2 1 0 0 0 3 1 48 0 1:=R rfl
lemma qvO:M 1 4 3 0 4 0 2 1 51 0 0:=P rfl
lemma qvP:M 1 4 3 0 4 0 2 1 52 0 0:=P rfl
lemma qvQ:M 1 4 3 0 4 0 2 1 53 0 0:=P rfl
lemma qvR:M 1 4 3 0 4 0 2 1 54 0 0:=P rfl
lemma qvS:M 1 4 3 0 4 0 2 1 55 0 0:=P rfl
lemma qvT:M 2 1 2 0 0 2 0 1 56 0 0:=Q rfl
lemma qvU:M 2 1 2 0 0 2 0 1 56 1 0:=Q rfl
abbrev p9:=a a5 cO
abbrev peY:=b GX GX
abbrev HT:=d peY peY
abbrev HU:=a lP lP
abbrev peZ:=m (c (e e5 k9) lD) (c HU HU)
abbrev qvV:=K 2 (i (I 1 (J 0 (k (k qu3 (k qu4 (k qu5 (k qu6 qu7)))) (k (k qu8 (k qu9 qvA)) (k qvB (k qvC (k qvD (k qvE qvF)))))) (N (U (V HS)))) (I 1 (J 0 (i (k (i qvG qvH) (k (i qvI qvJ) (i qvK qvL))) (N (U (V (U iG))))) (N (U (V bX)))) (I 1 (J 0 (i (i qvM qvN) (N (U (V (U aM))))) (N (U Gq))) (I 1 qvO (I 1 qvP (I 1 qvQ (I 1 qvR (I 1 qvS (i (J 0 (J 1 (J 0 qvT qvU) (N (U dW))) (N (U bA))) (N (V (U bD)))))))))))) (N (U (V (U (d p9 p9)))))) (N (U (V (j (c HT HT) (B 1 peZ peZ)))))
abbrev pe0:=a lY o3
abbrev i5:=b (ml 6 15 0 0 15 0) (ml 6 15 0 0 0 6)
abbrev pe1:=a pe0 i5
abbrev HV:=c pe1 pe1
abbrev g2:=e a8 i4
abbrev yO:=g g2 (b (ml 10 13 0 0 13 0) (ml 10 13 0 0 0 10))
abbrev HW:=g yO yO
abbrev d9:=ml 2 26 0 26 13 0
abbrev HX:=ml 2 26 1 25 0 0
abbrev HY:=u HX HX
abbrev yP:=E 2 d9 HY
abbrev bM:=b (ml 4 26 0 0 26 0) (ml 4 26 0 0 0 4)
abbrev HZ:=b (ml 8 26 0 0 26 0) (ml 8 26 0 0 0 8)
abbrev pe2:=F 2 HW (c (c yP bM) HZ)
lemma qv5:M 1 4 10 0 20 0 0 1 0 0 52:=P rfl
abbrev H0:=ml 4 10 0 20 0 2
abbrev H1:=b H0 H0
lemma qv6:M 1 4 5 0 10 0 0 1 0 0 62:=P rfl
abbrev yQ:=ml 4 5 0 10 0 2
abbrev g3:=b yQ yQ
lemma qv7:M 1 4 3 0 6 0 0 1 0 0 67:=P rfl
lemma qv8:M 3 4 1 0 2 0 4 1 0 0 70:=R rfl
lemma qv9:M 3 4 1 0 2 0 4 1 0 0 71:=R rfl
lemma qwA:M 3 4 1 0 2 0 4 1 0 0 72:=R rfl
lemma qwB:M 3 4 1 0 2 0 4 1 0 0 73:=R rfl
lemma qwC:M 3 4 1 0 2 0 4 1 0 0 74:=R rfl
lemma qwD:M 1 2 2 0 0 0 0 1 0 0 75:=P rfl
lemma qwE:M 1 4 11 0 22 0 0 1 0 0 77:=P rfl
lemma qwF:M 1 4 6 0 12 0 0 1 0 0 88:=P rfl
abbrev H2:=ml 4 6 0 12 0 2
abbrev dI:=b H2 H2
lemma qwG:M 1 4 3 0 6 0 0 1 0 0 94:=P rfl
lemma qwH:M 3 4 1 0 2 0 4 1 0 0 97:=R rfl
lemma qwI:M 3 4 1 0 2 0 4 1 0 0 98:=R rfl
lemma qwJ:M 3 4 1 0 2 0 4 1 0 0 99:=R rfl
lemma qwK:M 3 4 1 0 2 0 4 1 0 0 100:=R rfl
lemma qwL:M 3 4 1 0 2 0 4 1 0 0 101:=R rfl
lemma qwM:M 1 2 2 0 0 0 0 1 0 0 102:=P rfl
abbrev pe3:=b (ml 3 28 0 0 0 3) (ml 3 28 0 0 28 0)
abbrev pe4:=a (a (a aI aS) aT) pe3
abbrev qwP:=k (K 1 (K 1 (k qv5 (N H1)) (K 1 (k qv6 (N g3)) (K 1 (k qv7 (N (V d6))) (K 1 qv8 (K 1 qv9 (K 1 qwA (K 1 qwB (K 1 qwC (k (J 1 (J 0 (k qwD (N (V cL))) (N (U (V bA)))) (N (U dW))) (N (V bD))))))))))) (K 1 (k qwE (N pJ)) (K 1 (k qwF (N dI)) (K 1 (k qwG (N (V d6))) (K 1 qwH (K 1 qwI (K 1 qwJ (K 1 qwK (K 1 qwL (k (J 1 (J 0 (k qwM (N (V cL))) (N (U (V bA)))) (N (U dW))) (N (V bD)))))))))))) (N (d pe4 pe4))
abbrev pe5:=c gN gN
abbrev qA:=a (c pe5 pe5) (b (ml 8 15 0 0 15 0) (ml 8 15 0 0 0 8))
abbrev pe6:=a qA qA
abbrev pe7:=e a8 g2
abbrev pe8:=e a8 pe7
abbrev qB:=e a8 pe8
abbrev yR:=e a8 qB
abbrev qC:=e a8 yR
abbrev pe9:=c (e d9 (b (ml 5 26 0 0 0 5) (ml 5 26 0 0 26 0))) (a qC qC)
abbrev i6:=S 0 Gt aN
abbrev H3:=ml 2 5 0 2 4 0
abbrev i7:=S 0 bG aN
abbrev H4:=e c6 lD
abbrev pfA:=a (m i6 (e H3 (d i7 i7))) H4
abbrev H5:=c cO cO
abbrev pfB:=c H5 H5
abbrev H6:=c pfA pfB
abbrev pfC:=j pe9 (F 1 H6 H6)
abbrev H7:=ml 3 4 0 9 1 0
abbrev yS:=b H7 H7
abbrev yT:=d H7 yS
abbrev pfD:=g yT yT
abbrev pfE:=d pfD pfD
abbrev H8:=b c9 b8
abbrev H9:=b c9 H8
abbrev pfF:=m pfE H9
abbrev Ia:=ml 3 15 0 9 12 0
abbrev cD:=b cP cP
abbrev pfG:=Y 3 0 0 (U (V cP)) (U cD)
abbrev yU:=L 1 gX gX
abbrev Ib:=ml 3 6 0 6 4 0
abbrev yV:=ml 3 6 0 6 0 2
abbrev qD:=b yV yV
abbrev pfH:=d Hh Hh
abbrev Ic:=ml 15 15 0 0 0 15
abbrev Ie:=X 0 0 0 (V Ic) Ic
abbrev pfI:=s (c (a pfF pfF) (b qA qA)) (m (e (y Ia (f (j pfG yU) (n gX (d Ib qD)))) (c pfH pfH)) (b Ie Ie))
abbrev qwU:=K 12 (I 7 (K 4 (I 1 (k (I 1 qt1 (i (i (i (K 1 qt2 (J 0 (I 1 qt3 (K 1 qt4 (N (V (U dW))))) (N (U (V p5))))) (N (V (U d6)))) (N i1)) (N peL))) (i (i (J 0 (i (k (i qt5 qt6) (k (i qt7 qt8) (k (i qt9 quA) (k (i quB quC) (i quD quE))))) (N (U (V bY)))) (N (U (V peM)))) (N (U (V (b peP peP))))) (N (U (c peQ peQ))))) qu0) (I 2 (k (k (I 2 qu1 (N peU)) (N peV)) (N (U HQ))) (N (U (c (e (j HR (u peX peX)) p8) HQ))))) (K 4 (i qvV (N (U (V (e (ml 4 29 0 52 16 0) (b HV HV)))))) (N (U (V (B 2 pe2 pe2)))))) (I 6 (I 4 (k qwP (N (U (b pe6 pe6)))) (N (U (B 2 pfC pfC)))) (N (U (s pfI pfI))))
lemma qwV:M 2 2 1 0 0 0 2 1 58 0 0:=R rfl
lemma qwW:M 2 2 1 0 0 0 2 1 58 0 1:=R rfl
lemma qwX:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma qwY:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma qwZ:M 2 2 1 0 0 0 2 1 62 0 0:=R rfl
lemma qw0:M 2 2 1 0 0 0 2 1 62 0 1:=R rfl
lemma qw1:M 1 2 4 0 2 2 0 1 64 0 0:=P rfl
lemma qw2:M 2 2 1 0 0 0 2 1 65 0 0:=R rfl
lemma qw3:M 2 2 1 0 0 0 2 1 65 0 1:=R rfl
lemma qw4:M 2 2 1 0 0 0 2 1 67 0 0:=R rfl
lemma qw5:M 2 2 1 0 0 0 2 1 67 0 1:=R rfl
lemma qw6:M 2 2 1 0 0 0 2 1 69 0 0:=R rfl
lemma qw7:M 2 2 1 0 0 0 2 1 69 0 1:=R rfl
lemma qw8:M 2 2 1 0 0 0 2 1 71 0 0:=R rfl
lemma qw9:M 2 2 1 0 0 0 2 1 71 0 1:=R rfl
lemma qxA:M 2 2 1 0 0 0 2 1 73 0 0:=R rfl
lemma qxB:M 2 2 1 0 0 0 2 1 73 0 1:=R rfl
lemma qxC:M 2 2 1 0 0 0 2 1 75 0 0:=R rfl
lemma qxD:M 2 2 1 0 0 0 2 1 75 0 1:=R rfl
lemma qxE:M 3 2 1 0 0 0 3 1 77 0 0:=R rfl
lemma qxF:M 3 2 1 0 0 0 3 1 77 0 1:=R rfl
lemma qxG:M 1 2 4 0 2 2 0 1 80 0 0:=P rfl
lemma qxH:M 2 2 1 0 0 0 2 1 81 0 0:=R rfl
lemma qxI:M 2 2 1 0 0 0 2 1 81 0 1:=R rfl
lemma qxJ:M 2 2 1 0 0 0 2 1 83 0 0:=R rfl
lemma qxK:M 2 2 1 0 0 0 2 1 83 0 1:=R rfl
lemma qxL:M 2 2 1 0 0 0 2 1 85 0 0:=R rfl
lemma qxM:M 2 2 1 0 0 0 2 1 85 0 1:=R rfl
lemma qxN:M 2 2 1 0 0 0 2 1 87 0 0:=R rfl
lemma qxO:M 2 2 1 0 0 0 2 1 87 0 1:=R rfl
lemma qxP:M 3 2 1 0 0 0 3 1 89 0 0:=R rfl
lemma qxQ:M 3 2 1 0 0 0 3 1 89 0 1:=R rfl
lemma qxR:M 3 2 1 0 0 0 3 1 92 0 0:=R rfl
lemma qxS:M 3 2 1 0 0 0 3 1 92 0 1:=R rfl
lemma qxT:M 2 1 2 0 0 2 0 1 95 0 0:=Q rfl
lemma qxU:M 2 1 2 0 0 2 0 1 95 1 0:=Q rfl
lemma qxV:M 3 2 1 0 0 0 3 1 97 0 0:=R rfl
lemma qxW:M 3 2 1 0 0 0 3 1 97 0 1:=R rfl
lemma qxX:M 2 2 1 0 0 0 2 1 100 0 0:=R rfl
lemma qxY:M 2 2 1 0 0 0 2 1 100 0 1:=R rfl
lemma qxZ:M 3 2 1 0 0 0 3 1 102 0 0:=R rfl
lemma qx0:M 3 2 1 0 0 0 3 1 102 0 1:=R rfl
lemma qx1:M 2 2 1 0 0 0 2 1 105 0 0:=R rfl
lemma qx2:M 2 2 1 0 0 0 2 1 105 0 1:=R rfl
lemma qx3:M 2 2 1 0 0 0 2 1 107 0 0:=R rfl
lemma qx4:M 2 2 1 0 0 0 2 1 107 0 1:=R rfl
lemma qx5:M 2 2 1 0 0 0 2 1 109 0 0:=R rfl
lemma qx6:M 2 2 1 0 0 0 2 1 109 0 1:=R rfl
lemma qx7:M 2 2 1 0 0 0 2 1 111 0 0:=R rfl
lemma qx8:M 2 2 1 0 0 0 2 1 111 0 1:=R rfl
lemma qx9:M 3 2 1 0 0 0 3 1 113 0 0:=R rfl
lemma qyA:M 3 2 1 0 0 0 3 1 113 0 1:=R rfl
abbrev yW:=b (ml 4 14 0 0 14 0) (ml 4 14 0 0 0 4)
abbrev If:=a e3 c8
abbrev g4:=b (ml 7 8 0 0 0 7) (ml 7 8 0 0 8 0)
abbrev qE:=m cB g4
abbrev pfJ:=b (ml 7 17 0 0 0 7) (ml 7 17 0 0 17 0)
abbrev pfK:=a qE pfJ
abbrev aL:=b (ml 3 13 0 0 0 3) (ml 3 13 0 0 13 0)
abbrev Ig:=m (c aL qC) (b (ml 13 17 0 0 0 13) (ml 13 17 0 0 17 0))
abbrev aR:=b (ml 3 15 0 0 0 3) (ml 3 15 0 0 15 0)
abbrev pfL:=a (a gH aS) aR
abbrev g5:=b (ml 3 29 0 0 0 3) (ml 3 29 0 0 29 0)
abbrev i8:=a i7 c8
abbrev Ih:=d FJ FJ
abbrev pfM:=a i8 Ih
abbrev pfN:=c pfM pfM
abbrev pfO:=c pfN pfN
abbrev i9:=e aO aP
abbrev yX:=e aO i9
abbrev jA:=e aO yX
abbrev jB:=e aO jA
abbrev yY:=e aO jB
abbrev Ii:=e aO yY
abbrev pfP:=m (c aR Ii) (b (ml 15 17 0 0 0 15) (ml 15 17 0 0 17 0))
abbrev lZ:=ml 2 5 0 4 3 0
abbrev jC:=ml 2 12 0 12 6 0
abbrev Ij:=b (ml 4 12 0 0 12 0) (ml 4 12 0 0 0 4)
abbrev pfQ:=n lZ (e jC Ij)
abbrev pfR:=a pfQ pfQ
abbrev cE:=ml 2 9 0 9 0 1
abbrev e9:=d cE cE
abbrev fA:=a v0 bT
abbrev fB:=e cE fA
abbrev jD:=e cE fB
abbrev pfS:=e cE (e cE (e cE jD))
abbrev pfT:=e cE pfS
abbrev pfU:=w cE pfT
abbrev pfV:=m e9 pfU
abbrev Ik:=ml 9 15 0 0 0 9
abbrev Il:=ml 9 15 0 0 15 0
abbrev Im:=b Ik Il
abbrev pfW:=a pfV Im
abbrev pfX:=a pfW pfW
abbrev yZ:=c pS aR
abbrev Io:=ml 13 15 0 0 0 13
abbrev l0:=b Io (ml 13 15 0 0 15 0)
abbrev pfY:=g (c yZ jB) l0
abbrev pfZ:=b (ml 10 15 0 0 15 0) (ml 10 15 0 0 0 10)
abbrev Ip:=b (ml 11 15 0 0 0 11) (ml 11 15 0 0 15 0)
abbrev y0:=m pfZ (g yX Ip)
abbrev pf0:=e d9 aJ
abbrev jE:=b (ml 9 26 0 0 0 9) (ml 9 26 0 0 26 0)
abbrev Iq:=ml 5 13 0 0 13 0
abbrev y1:=b (ml 5 13 0 0 0 5) Iq
abbrev cF:=d a8 a8
abbrev pf1:=c cF qC
abbrev pf2:=g y1 pf1
abbrev l1:=g (c pf0 jE) (g pf2 pf2)
abbrev Ir:=ml 2 26 0 22 15 0
abbrev g6:=a aZ g0
abbrev pf3:=c g6 g6
abbrev pf4:=e Ir (a pf3 pf3)
abbrev qF:=S 0 gG aN
abbrev pf5:=a qF aE
abbrev y2:=c i8 i8
abbrev y3:=a y2 y2
abbrev Is:=c y2 y2
abbrev pf6:=F 2 (l (c (a pfR pfR) pfX) (a pfY y0)) (F 2 l1 (F 2 (c pf4 pf4) (c (c (E 2 Ir (f pf5 pf5)) y3) (a Is Is))))
abbrev qy1:=K 5 (K 1 (i (i (I 2 (K 2 (k (k (i (k (i qwV qwW) (i qwX qwY)) (N (U (V bH)))) (k (i (i qwZ qw0) (N (U bG))) (k qw1 (i (k (i qw2 qw3) (k (i qw4 qw5) (i qw6 qw7))) (N (U (V aD))))))) (k (i (k (i qw8 qw9) (k (i qxA qxB) (i qxC qxD))) (N (U (V aD)))) (k (i (i qxE qxF) (N (U (V aN)))) (k qxG (i (k (i qxH qxI) (k (i qxJ qxK) (i qxL qxM))) (N (U (V aD)))))))) (N (U (V (j a5 (j aE wK)))))) (K 2 (k (k (k (i qxN qxO) (i qxP qxQ)) (k (i qxR qxS) (k (J 0 qxT qxU) (i qxV qxW)))) (k (k (i qxX qxY) (i qxZ qx0)) (k (i qx1 qx2) (k (i qx3 qx4) (k (i qx5 qx6) (k (i qx7 qx8) (i qx9 qyA))))))) (N (U (V (j yW (r If If))))))) (N (U (V (a pfK pfK))))) (N (U (V (a Ig Ig))))) (N (U (V (c (c (a pfL g5) (a pfO pfO)) (a pfP pfP)))))) (N (U (V pf6)))
abbrev It:=e d9 bM
abbrev Iu:=b (ml 5 12 0 0 0 5) (ml 5 12 0 0 12 0)
abbrev l2:=Z 2 0 0 (U (V (U bA))) (V (U bA))
abbrev g7:=Z 1 0 0 (U (V l2)) eT
abbrev qG:=b (ml 5 8 0 0 0 5) (ml 5 8 0 0 8 0)
abbrev pf7:=j (c It jE) (c (j (e jC Iu) (a (q g7 (r pK pK)) (e c6 qG))) qA)
abbrev qH:=e cN aT
abbrev Iv:=ml 8 14 0 0 0 8
abbrev Iw:=b (ml 8 14 0 0 14 0) Iv
abbrev Ix:=c qH Iw
abbrev y4:=d e5 c6
abbrev y5:=T 0 aN i7
abbrev cV:=e bQ aD
abbrev pf8:=a lP lD
abbrev pf9:=c pf8 pf8
abbrev pgA:=e cN lX
abbrev qI:=e a0 cB
abbrev y6:=e a0 qI
abbrev y7:=w a0 y6
abbrev y8:=n a0 y7
abbrev Iy:=n a0 y8
abbrev Iz:=g pgA (g Iy Iy)
abbrev IA:=b (ml 14 15 0 0 15 0) (ml 14 15 0 0 0 14)
abbrev IB:=a Iz IA
abbrev jF:=a cO cC
abbrev IC:=c jF jF
abbrev pgB:=r xI xI
abbrev ID:=m wB bJ
abbrev pgC:=a ID lD
abbrev IE:=l jF (f pgB pgC)
abbrev pgD:=F 4 (q pf7 pf7) (s (c (f Ix (g (g (e y4 (c y5 y5)) (g cV peS)) pf9)) IB) (c (l IC (l jF IE)) IB))
lemma qy9:M 2 2 1 0 0 0 2 1 116 0 0:=R rfl
lemma qzA:M 2 2 1 0 0 0 2 1 116 0 1:=R rfl
lemma qzB:M 2 2 1 0 0 0 2 1 118 0 0:=R rfl
lemma qzC:M 2 2 1 0 0 0 2 1 118 0 1:=R rfl
lemma qzD:M 2 2 1 0 0 0 2 1 120 0 0:=R rfl
lemma qzE:M 2 2 1 0 0 0 2 1 120 0 1:=R rfl
lemma qzF:M 3 2 1 0 0 0 3 1 122 0 0:=R rfl
lemma qzG:M 3 2 1 0 0 0 3 1 122 0 1:=R rfl
lemma qzH:M 2 2 1 0 0 0 2 1 125 0 0:=R rfl
lemma qzI:M 2 2 1 0 0 0 2 1 125 0 1:=R rfl
lemma qzJ:M 2 2 1 0 0 0 2 1 127 0 0:=R rfl
lemma qzK:M 2 2 1 0 0 0 2 1 127 0 1:=R rfl
lemma qzL:M 2 2 1 0 0 0 2 1 129 0 0:=R rfl
lemma qzM:M 2 2 1 0 0 0 2 1 129 0 1:=R rfl
lemma qzN:M 2 2 1 0 0 0 2 1 131 0 0:=R rfl
lemma qzO:M 2 2 1 0 0 0 2 1 131 0 1:=R rfl
lemma qzP:M 2 2 1 0 0 0 2 1 133 0 0:=R rfl
lemma qzQ:M 2 2 1 0 0 0 2 1 133 0 1:=R rfl
lemma qzR:M 2 2 1 0 0 0 2 1 135 0 0:=R rfl
lemma qzS:M 2 2 1 0 0 0 2 1 135 0 1:=R rfl
lemma qzT:M 3 2 1 0 0 0 3 1 137 0 0:=R rfl
lemma qzU:M 3 2 1 0 0 0 3 1 137 0 1:=R rfl
lemma qzV:M 3 2 1 0 0 0 3 1 140 0 0:=R rfl
lemma qzW:M 3 2 1 0 0 0 3 1 140 0 1:=R rfl
lemma qzX:M 2 2 1 0 0 0 2 1 143 0 0:=R rfl
lemma qzY:M 2 2 1 0 0 0 2 1 143 0 1:=R rfl
lemma qzZ:M 2 2 1 0 0 0 2 1 145 0 0:=R rfl
lemma qz0:M 2 2 1 0 0 0 2 1 145 0 1:=R rfl
lemma qz1:M 2 2 1 0 0 0 2 1 147 0 0:=R rfl
lemma qz2:M 2 2 1 0 0 0 2 1 147 0 1:=R rfl
lemma qz3:M 3 2 1 0 0 0 3 1 149 0 0:=R rfl
lemma qz4:M 3 2 1 0 0 0 3 1 149 0 1:=R rfl
lemma qz5:M 2 2 1 0 0 0 2 1 152 0 0:=R rfl
lemma qz6:M 2 2 1 0 0 0 2 1 152 0 1:=R rfl
lemma qz7:M 2 2 1 0 0 0 2 1 154 0 0:=R rfl
lemma qz8:M 2 2 1 0 0 0 2 1 154 0 1:=R rfl
lemma qz9:M 2 2 1 0 0 0 2 1 156 0 0:=R rfl
lemma qAA:M 2 2 1 0 0 0 2 1 156 0 1:=R rfl
lemma qAB:M 3 2 1 0 0 0 3 1 158 0 0:=R rfl
lemma qAC:M 3 2 1 0 0 0 3 1 158 0 1:=R rfl
lemma qAD:M 2 2 1 0 0 0 2 1 161 0 0:=R rfl
lemma qAE:M 2 2 1 0 0 0 2 1 161 0 1:=R rfl
lemma qAF:M 2 2 1 0 0 0 2 1 163 0 0:=R rfl
lemma qAG:M 2 2 1 0 0 0 2 1 163 0 1:=R rfl
lemma qAH:M 2 2 1 0 0 0 2 1 165 0 0:=R rfl
lemma qAI:M 2 2 1 0 0 0 2 1 165 0 1:=R rfl
lemma qAJ:M 2 2 1 0 0 0 2 1 167 0 0:=R rfl
lemma qAK:M 2 2 1 0 0 0 2 1 167 0 1:=R rfl
lemma qAL:M 2 2 1 0 0 0 2 1 169 0 0:=R rfl
lemma qAM:M 2 2 1 0 0 0 2 1 169 0 1:=R rfl
lemma qAN:M 2 2 1 0 0 0 2 1 171 0 0:=R rfl
lemma qAO:M 2 2 1 0 0 0 2 1 171 0 1:=R rfl
lemma qAP:M 2 2 1 0 0 0 2 1 173 0 0:=R rfl
lemma qAQ:M 2 2 1 0 0 0 2 1 173 0 1:=R rfl
lemma qAR:M 2 2 1 0 0 0 2 1 175 0 0:=R rfl
lemma qAS:M 2 2 1 0 0 0 2 1 175 0 1:=R rfl
lemma qAT:M 2 2 1 0 0 0 2 1 177 0 0:=R rfl
lemma qAU:M 2 2 1 0 0 0 2 1 177 0 1:=R rfl
lemma qAV:M 2 2 1 0 0 0 2 1 179 0 0:=R rfl
lemma qAW:M 2 2 1 0 0 0 2 1 179 0 1:=R rfl
lemma qAX:M 2 2 1 0 0 0 2 1 181 0 0:=R rfl
lemma qAY:M 2 2 1 0 0 0 2 1 181 0 1:=R rfl
lemma qAZ:M 3 2 1 0 0 0 3 1 183 0 0:=R rfl
lemma qA0:M 3 2 1 0 0 0 3 1 183 0 1:=R rfl
lemma qA1:M 3 2 1 0 0 0 3 1 186 0 0:=R rfl
lemma qA2:M 3 2 1 0 0 0 3 1 186 0 1:=R rfl
lemma qA3:M 2 2 1 0 0 0 2 1 189 0 0:=R rfl
lemma qA4:M 2 2 1 0 0 0 2 1 189 0 1:=R rfl
lemma qA5:M 2 2 1 0 0 0 2 1 191 0 0:=R rfl
lemma qA6:M 2 2 1 0 0 0 2 1 191 0 1:=R rfl
lemma qA7:M 2 2 1 0 0 0 2 1 193 0 0:=R rfl
lemma qA8:M 2 2 1 0 0 0 2 1 193 0 1:=R rfl
lemma qA9:M 3 2 1 0 0 0 3 1 195 0 0:=R rfl
lemma qBA:M 3 2 1 0 0 0 3 1 195 0 1:=R rfl
lemma qBB:M 2 2 1 0 0 0 2 1 198 0 0:=R rfl
lemma qBC:M 2 2 1 0 0 0 2 1 198 0 1:=R rfl
lemma qBD:M 2 2 1 0 0 0 2 1 200 0 0:=R rfl
lemma qBE:M 2 2 1 0 0 0 2 1 200 0 1:=R rfl
lemma qBF:M 2 2 1 0 0 0 2 1 202 0 0:=R rfl
lemma qBG:M 2 2 1 0 0 0 2 1 202 0 1:=R rfl
lemma qBH:M 2 2 1 0 0 0 2 1 204 0 0:=R rfl
lemma qBI:M 2 2 1 0 0 0 2 1 204 0 1:=R rfl
lemma qBJ:M 2 2 1 0 0 0 2 1 206 0 0:=R rfl
lemma qBK:M 2 2 1 0 0 0 2 1 206 0 1:=R rfl
lemma qBL:M 2 2 1 0 0 0 2 1 208 0 0:=R rfl
lemma qBM:M 2 2 1 0 0 0 2 1 208 0 1:=R rfl
lemma qBN:M 2 2 1 0 0 0 2 1 210 0 0:=R rfl
lemma qBO:M 2 2 1 0 0 0 2 1 210 0 1:=R rfl
lemma qBP:M 2 2 1 0 0 0 2 1 212 0 0:=R rfl
lemma qBQ:M 2 2 1 0 0 0 2 1 212 0 1:=R rfl
lemma qBR:M 2 2 1 0 0 0 2 1 214 0 0:=R rfl
lemma qBS:M 2 2 1 0 0 0 2 1 214 0 1:=R rfl
lemma qBT:M 3 2 1 0 0 0 3 1 216 0 0:=R rfl
lemma qBU:M 3 2 1 0 0 0 3 1 216 0 1:=R rfl
lemma qBV:M 3 2 1 0 0 0 3 1 219 0 0:=R rfl
lemma qBW:M 3 2 1 0 0 0 3 1 219 0 1:=R rfl
lemma qBX:M 2 2 1 0 0 0 2 1 222 0 0:=R rfl
lemma qBY:M 2 2 1 0 0 0 2 1 222 0 1:=R rfl
lemma qBZ:M 2 2 1 0 0 0 2 1 224 0 0:=R rfl
lemma qB0:M 2 2 1 0 0 0 2 1 224 0 1:=R rfl
lemma qB1:M 2 2 1 0 0 0 2 1 226 0 0:=R rfl
lemma qB2:M 2 2 1 0 0 0 2 1 226 0 1:=R rfl
lemma qB3:M 2 2 1 0 0 0 2 1 228 0 0:=R rfl
lemma qB4:M 2 2 1 0 0 0 2 1 228 0 1:=R rfl
lemma qB5:M 2 2 1 0 0 0 2 1 230 0 0:=R rfl
lemma qB6:M 2 2 1 0 0 0 2 1 230 0 1:=R rfl
abbrev pgE:=ml 2 116 1 115 0 0
abbrev IF:=ml 6 14 0 0 14 0
abbrev pgF:=ml 6 14 0 0 0 6
abbrev qJ:=b IF pgF
abbrev IG:=a qJ (c aX pbL)
abbrev pgG:=a IG IG
abbrev l3:=ml 4 5 0 5 0 3
abbrev IH:=b l3 e0
abbrev II:=ml 4 4 0 8 0 2
abbrev y9:=Z 1 0 0 (U (V l2)) (V l2)
abbrev pgH:=n cL aF
abbrev pgI:=Z 3 0 0 (V y9) (V (U pgH))
abbrev pgJ:=b II pgI
abbrev zA:=a pgJ pgJ
abbrev pgK:=a (a IH zA) (a zA zA)
abbrev pgL:=a pgK pgK
abbrev pgM:=a (w bF d6) bJ
abbrev zB:=b (ml 4 29 0 0 29 0) (ml 4 29 0 0 0 4)
abbrev pgN:=a (f yW (f dZ pgM)) zB
abbrev pgO:=B 1 pgN pgN
abbrev IJ:=a (a o9 aS) aR
abbrev pgP:=f (f IJ IJ) (a G1 g5)
abbrev IK:=ml 7 15 0 0 0 7
abbrev fC:=b IK (ml 7 15 0 0 15 0)
abbrev IL:=ml 7 29 0 0 0 7
abbrev IM:=b IL (ml 7 29 0 0 29 0)
abbrev IN:=ml 7 58 0 0 0 7
abbrev pgQ:=c (c pgP (a (a (a aT aQ) g5) (b (ml 3 58 0 0 0 3) (ml 3 58 0 0 58 0)))) (a (a (a (m d4 iV) fC) IM) (b IN (ml 7 58 0 0 58 0)))
abbrev qCG:=K 6 (K 4 (J 0 (K 2 (k (k (k (k (i qy9 qzA) (k (i qzB qzC) (k (i qzD qzE) (i qzF qzG)))) (k (k (i qzH qzI) (i qzJ qzK)) (k (i qzL qzM) (k (i qzN qzO) (k (i qzP qzQ) (k (i qzR qzS) (i qzT qzU))))))) (k (k (i qzV qzW) (k (i qzX qzY) (k (i qzZ qz0) (k (i qz1 qz2) (i qz3 qz4))))) (k (k (i qz5 qz6) (k (i qz7 qz8) (i qz9 qAA))) (k (i qAB qAC) (k (i qAD qAE) (k (i qAF qAG) (k (i qAH qAI) (k (i qAJ qAK) (i qAL qAM))))))))) (k (k (k (i qAN qAO) (k (i qAP qAQ) (k (i qAR qAS) (k (i qAT qAU) (i qAV qAW))))) (k (k (i qAX qAY) (i qAZ qA0)) (k (i qA1 qA2) (k (i qA3 qA4) (k (i qA5 qA6) (k (i qA7 qA8) (i qA9 qBA))))))) (k (k (k (i qBB qBC) (i qBD qBE)) (k (i qBF qBG) (k (i qBH qBI) (k (i qBJ qBK) (k (i qBL qBM) (i qBN qBO)))))) (k (k (i qBP qBQ) (k (i qBR qBS) (i qBT qBU))) (k (i qBV qBW) (k (i qBX qBY) (k (i qBZ qB0) (k (i qB1 qB2) (k (i qB3 qB4) (i qB5 qB6)))))))))) (N (U (V (q (d (ml 2 116 0 116 0 1) (ml 2 116 0 116 58 0)) (u pgE pgE)))))) (N (U (V (a pgG pgG))))) (N (U (V (E 4 (a pgL pgL) (j pgO pgO)))))) (N (U (V (o pgQ pgQ))))
abbrev pgR:=b (ml 6 29 0 0 29 0) (ml 6 29 0 0 0 6)
abbrev pgS:=a IG pgR
abbrev g8:=ml 2 29 0 29 0 1
abbrev qK:=d g8 g8
abbrev pgT:=a pc8 qK
abbrev pgU:=r pgT pgT
abbrev fD:=c cU cU
abbrev jG:=e a8 fD
abbrev eA:=c cU fD
abbrev IP:=e a8 eA
abbrev zC:=e a8 IP
abbrev IQ:=e a8 zC
abbrev pgV:=b (ml 13 29 0 0 0 13) (ml 13 29 0 0 29 0)
abbrev pgW:=c (C 7 (a pgS pgS) (C 4 pgP (j pgU pgU))) (a (a (a (g jG IQ) l0) pgV) (b (ml 13 58 0 0 0 13) (ml 13 58 0 0 58 0)))
abbrev bN:=b (ml 4 13 0 0 13 0) (ml 4 13 0 0 0 4)
abbrev IR:=g bN pf1
abbrev pgX:=g (c (c HY bM) HZ) (g IR IR)
abbrev pgY:=c qH (b (ml 9 14 0 0 0 9) (ml 9 14 0 0 14 0))
abbrev l4:=g pgY pgY
abbrev pgZ:=e o4 eW
abbrev pg0:=g (a (E 1 lZ Gg) H4) (g pgZ (b (ml 9 10 0 0 0 9) (ml 9 10 0 0 10 0)))
abbrev pg1:=F 1 pg0 pg0
abbrev l5:=ml 2 6 0 4 4 0
abbrev IT:=u l5 Xh
abbrev zD:=b (ml 4 5 0 0 5 0) (ml 4 5 0 0 0 4)
abbrev zE:=n gB zD
abbrev pg2:=c o5 (a e0 e0)
abbrev pg3:=g (n dC pg2) pf9
abbrev pg4:=g y8 y8
abbrev zF:=g pgA pg4
abbrev IU:=b (ml 15 26 0 0 0 15) (ml 15 26 0 0 26 0)
abbrev pg5:=l (a (g pg3 pg3) (g zF zF)) (a pfY IU)
abbrev pg6:=A 6 (l (j pgX pgX) (f (F 2 l4 pg1) (F 1 l4 (g (F 1 qE (c (E 1 (ml 2 12 0 10 7 0) (a IT cJ)) (a zE zE))) Iz)))) (s pg5 pg5)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qCY:M 1 4 24 0 48 0 0 1 0 0 104:=P rfl
abbrev pg7:=ml 4 24 0 48 0 2
lemma qCZ:M 1 4 12 0 24 0 0 1 0 0 128:=P rfl
abbrev pg8:=ml 4 12 0 24 0 2
abbrev pg9:=b pg8 pg8
lemma qC0:M 1 4 6 0 12 0 0 1 0 0 140:=P rfl
lemma qC1:M 1 4 3 0 6 0 0 1 0 0 146:=P rfl
lemma qC2:M 3 4 1 0 2 0 4 1 0 0 149:=R rfl
lemma qC3:M 3 4 1 0 2 0 4 1 0 0 150:=R rfl
lemma qC4:M 3 4 1 0 2 0 4 1 0 0 151:=R rfl
lemma qC5:M 3 4 1 0 2 0 4 1 0 0 152:=R rfl
lemma qC6:M 3 4 1 0 2 0 4 1 0 0 153:=R rfl
lemma qC7:M 1 2 2 0 0 0 0 1 0 0 154:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qC8:M 1 4 25 0 50 0 0 1 0 0 156:=P rfl
abbrev phA:=ml 4 25 0 50 0 2
lemma qC9:M 1 4 12 0 24 0 0 1 0 0 181:=P rfl
lemma qDA:M 1 4 6 0 12 0 0 1 0 0 193:=P rfl
lemma qDB:M 1 4 3 0 6 0 0 1 0 0 199:=P rfl
lemma qDC:M 1 4 2 0 4 0 0 1 0 0 202:=P rfl
lemma qDD:M 3 4 1 0 2 0 4 1 0 0 204:=R rfl
lemma qDE:M 3 4 1 0 2 0 4 1 0 0 205:=R rfl
lemma qDF:M 3 4 1 0 2 0 4 1 0 0 206:=R rfl
lemma qDG:M 3 4 1 0 2 0 4 1 0 0 207:=R rfl
lemma qDH:M 1 2 2 0 0 0 0 1 0 0 208:=P rfl
abbrev qDI:=K 1 (K 1 (k qCY (N (b pg7 pg7))) (K 1 (k qCZ (N pg9)) (K 1 (k qC0 (N dI)) (K 1 (k qC1 (N (V d6))) (K 1 qC2 (K 1 qC3 (K 1 qC4 (K 1 qC5 (K 1 qC6 (k (J 1 (J 0 (k qC7 (N (V cL))) (N (U (V bA)))) (N (U dW))) (N (V bD)))))))))))) (K 1 (k qC8 (N (b phA phA))) (K 1 (k qC9 (N pg9)) (K 1 (k qDA (N dI)) (K 1 (k qDB (N (V d6))) (K 1 (k qDC (N (V v0))) (K 1 qDD (K 1 qDE (K 1 qDF (K 1 qDG (k (J 1 (J 0 (k qDH (N (V cL))) (N (U (V bA)))) (N (U dW))) (N (V bD))))))))))))
abbrev IV:=ml 4 13 0 26 0 2
abbrev fE:=b IV IV
abbrev qL:=d fE fE
abbrev phB:=r d2 d2
abbrev phC:=ml 4 4 0 0 0 4
abbrev phD:=m dV (X 0 0 0 phC (V phC))
abbrev phE:=f phB phD
abbrev phF:=ml 4 53 0 106 0 2
abbrev phG:=b phF phF
abbrev zG:=b (ml 7 14 0 0 0 7) (ml 7 14 0 0 14 0)
abbrev IW:=a (a (a Iy zG) (b (ml 7 28 0 0 0 7) (ml 7 28 0 0 28 0))) (b (ml 7 55 0 0 0 7) (ml 7 55 0 0 55 0))
abbrev phH:=b IW IW
abbrev phI:=h aL F7
abbrev l6:=b (ml 3 53 0 0 0 3) (ml 3 53 0 0 53 0)
abbrev IX:=a w1 aE
abbrev phJ:=a IX a5
abbrev zH:=b (ml 4 27 0 0 27 0) (ml 4 27 0 0 0 4)
abbrev phK:=l IW (c (p (ml 2 106 0 104 54 0) (a (h aJ phI) l6)) (a (a (c phJ phJ) zH) (b (ml 4 54 0 0 54 0) (ml 4 54 0 0 0 4))))
abbrev phL:=ml 2 106 0 108 52 0
abbrev phM:=b (ml 5 28 0 0 0 5) (ml 5 28 0 0 28 0)
abbrev IY:=ml 6 26 0 0 26 0
abbrev phN:=ml 6 26 0 0 0 6
abbrev g9:=b IY phN
abbrev IZ:=e d9 g9
abbrev cW:=ml 5 5 0 5 0 4
abbrev phO:=e c6 p6
abbrev I0:=a (m (m i6 (X 5 0 0 cW (V cW))) phO) (e cN qJ)
abbrev phP:=f IZ I0
abbrev fF:=b (ml 6 13 0 0 13 0) (ml 6 13 0 0 0 6)
abbrev qM:=e b2 dC
abbrev phQ:=g qM iY
abbrev phR:=ml 9 13 0 0 13 0
abbrev qN:=b (ml 9 13 0 0 0 9) phR
abbrev I1:=a dS dR
abbrev I2:=ml 7 9 0 0 0 7
abbrev I3:=ml 7 9 0 0 9 0
abbrev qO:=b I2 I3
abbrev phS:=g (c I1 jD) qO
abbrev phT:=z (q (e (d phL phL) (a (a (a (m bT gL) lX) phM) (b (ml 5 55 0 0 0 5) (ml 5 55 0 0 55 0)))) (f phP phP)) (l (j (b (ml 6 53 0 0 53 0) (ml 6 53 0 0 0 6)) (j g9 (j fF (f phQ phQ)))) (a (h jE (h qN phS)) (b (ml 9 53 0 0 0 9) (ml 9 53 0 0 53 0))))
abbrev phU:=B 7 phT phT
abbrev phV:=j (b IZ IZ) (B 1 I0 I0)
abbrev I4:=ml 2 6 0 0 6 0
abbrev cX:=e I4 aG
abbrev jH:=a cX cX
abbrev qP:=Y 7 0 0 a2 (U bK)
abbrev l7:=f bX pB
abbrev phW:=a l7 aA
abbrev eB:=a xC aQ
abbrev phX:=a (a (n lZ H4) (e o6 (b (ml 4 16 0 0 16 0) (ml 4 16 0 0 0 4)))) (e paU (b (ml 4 28 0 0 28 0) (ml 4 28 0 0 0 4)))
abbrev phY:=b phX phX
abbrev qQ:=a (g dV iL) dZ
abbrev phZ:=a (B 1 qQ qQ) HT
abbrev ph0:=A 4 HQ (q phZ phZ)
abbrev I5:=C 13 phU (C 8 (r (j phV phV) (e (f (a (a jH qP) (a (a dD dD) gW)) (E 1 (ml 2 54 0 16 46 0) (a phW eB))) (a phY phY))) (C 8 phH (A 4 ph0 ph0)))
lemma qEC:M 1 3 10 0 10 0 0 1 0 0 210:=P rfl
abbrev ph1:=ml 3 10 0 10 0 2
abbrev qR:=b ph1 ph1
lemma qED:M 1 3 5 0 5 0 0 1 0 0 220:=P rfl
abbrev zI:=ml 3 5 0 5 0 2
abbrev eC:=b zI zI
lemma qEE:M 1 3 3 0 3 0 0 1 0 0 225:=P rfl
lemma qEF:M 3 3 1 0 1 0 4 1 0 0 228:=R rfl
lemma qEG:M 3 3 1 0 1 0 4 1 0 0 229:=R rfl
lemma qEH:M 3 3 1 0 1 0 4 1 0 0 230:=R rfl
lemma qEI:M 3 3 1 0 1 0 4 1 0 0 231:=R rfl
lemma qEJ:M 3 3 1 0 1 0 4 1 0 0 232:=R rfl
lemma qEK:M 3 3 1 0 1 0 4 1 0 0 233:=R rfl
lemma qEL:M 3 3 1 0 0 1 4 1 0 0 234:=R rfl
lemma qEM:M 1 3 4 0 4 0 0 1 0 0 235:=P rfl
abbrev I6:=ml 3 4 0 4 0 2
abbrev l8:=b I6 I6
lemma qEN:M 1 3 2 0 2 0 0 1 0 0 239:=P rfl
lemma qEO:M 3 3 1 0 1 0 4 1 0 0 241:=R rfl
lemma qEP:M 3 3 1 0 1 0 4 1 0 0 242:=R rfl
lemma qEQ:M 3 3 1 0 1 0 4 1 0 0 243:=R rfl
lemma qER:M 3 3 1 0 1 0 4 1 0 0 244:=R rfl
lemma qES:M 3 3 1 0 1 0 4 1 0 0 245:=R rfl
lemma qET:M 3 3 1 0 0 1 4 1 0 0 246:=R rfl
lemma qEU:M 1 3 5 0 5 0 0 1 0 0 247:=P rfl
lemma qEV:M 1 3 3 0 3 0 0 1 0 0 252:=P rfl
lemma qEW:M 3 3 1 0 1 0 4 1 0 0 255:=R rfl
lemma qEX:M 3 3 1 0 1 0 4 1 0 0 256:=R rfl
lemma qEY:M 3 3 1 0 1 0 4 1 0 0 257:=R rfl
lemma qEZ:M 3 3 1 0 1 0 4 1 0 0 258:=R rfl
lemma qE0:M 3 3 1 0 1 0 4 1 0 0 259:=R rfl
lemma qE1:M 3 3 1 0 1 0 4 1 0 0 260:=R rfl
lemma qE2:M 3 3 1 0 0 1 4 1 0 0 261:=R rfl
lemma qE3:M 1 3 10 0 10 0 0 1 0 0 262:=P rfl
lemma qE4:M 1 3 5 0 5 0 0 1 0 0 272:=P rfl
lemma qE5:M 1 3 3 0 3 0 0 1 0 0 277:=P rfl
lemma qE6:M 3 3 1 0 1 0 4 1 0 0 280:=R rfl
lemma qE7:M 3 3 1 0 1 0 4 1 0 0 281:=R rfl
lemma qE8:M 3 3 1 0 1 0 4 1 0 0 282:=R rfl
lemma qE9:M 3 3 1 0 1 0 4 1 0 0 283:=R rfl
lemma qFA:M 3 3 1 0 1 0 4 1 0 0 284:=R rfl
lemma qFB:M 3 3 1 0 1 0 4 1 0 0 285:=R rfl
lemma qFC:M 3 3 1 0 0 1 4 1 0 0 286:=R rfl
lemma qFD:M 1 3 4 0 4 0 0 1 0 0 287:=P rfl
lemma qFE:M 1 3 2 0 2 0 0 1 0 0 291:=P rfl
lemma qFF:M 3 3 1 0 1 0 4 1 0 0 293:=R rfl
lemma qFG:M 3 3 1 0 1 0 4 1 0 0 294:=R rfl
lemma qFH:M 3 3 1 0 1 0 4 1 0 0 295:=R rfl
lemma qFI:M 3 3 1 0 1 0 4 1 0 0 296:=R rfl
lemma qFJ:M 3 3 1 0 1 0 4 1 0 0 297:=R rfl
lemma qFK:M 3 3 1 0 1 0 4 1 0 0 298:=R rfl
lemma qFL:M 3 3 1 0 0 1 4 1 0 0 299:=R rfl
lemma qFM:M 1 3 5 0 5 0 0 1 0 0 300:=P rfl
lemma qFN:M 1 3 3 0 3 0 0 1 0 0 305:=P rfl
lemma qFO:M 3 3 1 0 1 0 4 1 0 0 308:=R rfl
lemma qFP:M 3 3 1 0 1 0 4 1 0 0 309:=R rfl
lemma qFQ:M 3 3 1 0 1 0 4 1 0 0 310:=R rfl
lemma qFR:M 3 3 1 0 1 0 4 1 0 0 311:=R rfl
lemma qFS:M 3 3 1 0 1 0 4 1 0 0 312:=R rfl
lemma qFT:M 3 3 1 0 1 0 4 1 0 0 313:=R rfl
lemma qFU:M 3 3 1 0 0 1 4 1 0 0 314:=R rfl
lemma qFV:M 1 3 10 0 10 0 0 1 0 0 315:=P rfl
lemma qFW:M 1 3 5 0 5 0 0 1 0 0 325:=P rfl
lemma qFX:M 1 3 3 0 3 0 0 1 0 0 330:=P rfl
lemma qFY:M 3 3 1 0 1 0 4 1 0 0 333:=R rfl
lemma qFZ:M 3 3 1 0 1 0 4 1 0 0 334:=R rfl
lemma qF0:M 3 3 1 0 1 0 4 1 0 0 335:=R rfl
lemma qF1:M 3 3 1 0 1 0 4 1 0 0 336:=R rfl
lemma qF2:M 3 3 1 0 1 0 4 1 0 0 337:=R rfl
lemma qF3:M 3 3 1 0 1 0 4 1 0 0 338:=R rfl
lemma qF4:M 3 3 1 0 0 1 4 1 0 0 339:=R rfl
lemma qF5:M 1 3 4 0 4 0 0 1 0 0 340:=P rfl
lemma qF6:M 1 3 2 0 2 0 0 1 0 0 344:=P rfl
lemma qF7:M 3 3 1 0 1 0 4 1 0 0 346:=R rfl
lemma qF8:M 3 3 1 0 1 0 4 1 0 0 347:=R rfl
lemma qF9:M 3 3 1 0 1 0 4 1 0 0 348:=R rfl
lemma qGA:M 3 3 1 0 1 0 4 1 0 0 349:=R rfl
lemma qGB:M 3 3 1 0 1 0 4 1 0 0 350:=R rfl
lemma qGC:M 3 3 1 0 0 1 4 1 0 0 351:=R rfl
lemma qGD:M 1 3 5 0 5 0 0 1 0 0 352:=P rfl
lemma qGE:M 1 3 3 0 3 0 0 1 0 0 357:=P rfl
lemma qGF:M 3 3 1 0 1 0 4 1 0 0 360:=R rfl
lemma qGG:M 3 3 1 0 1 0 4 1 0 0 361:=R rfl
lemma qGH:M 3 3 1 0 1 0 4 1 0 0 362:=R rfl
lemma qGI:M 3 3 1 0 1 0 4 1 0 0 363:=R rfl
lemma qGJ:M 3 3 1 0 1 0 4 1 0 0 364:=R rfl
lemma qGK:M 3 3 1 0 1 0 4 1 0 0 365:=R rfl
lemma qGL:M 3 3 1 0 0 1 4 1 0 0 366:=R rfl
lemma qGM:M 1 3 10 0 10 0 0 1 0 0 367:=P rfl
lemma qGN:M 1 3 5 0 5 0 0 1 0 0 377:=P rfl
lemma qGO:M 1 3 3 0 3 0 0 1 0 0 382:=P rfl
lemma qGP:M 3 3 1 0 1 0 4 1 0 0 385:=R rfl
lemma qGQ:M 3 3 1 0 1 0 4 1 0 0 386:=R rfl
lemma qGR:M 3 3 1 0 1 0 4 1 0 0 387:=R rfl
lemma qGS:M 3 3 1 0 1 0 4 1 0 0 388:=R rfl
lemma qGT:M 3 3 1 0 1 0 4 1 0 0 389:=R rfl
lemma qGU:M 3 3 1 0 1 0 4 1 0 0 390:=R rfl
lemma qGV:M 3 3 1 0 0 1 4 1 0 0 391:=R rfl
lemma qGW:M 1 3 4 0 4 0 0 1 0 0 392:=P rfl
lemma qGX:M 1 3 2 0 2 0 0 1 0 0 396:=P rfl
lemma qGY:M 3 3 1 0 1 0 4 1 0 0 398:=R rfl
lemma qGZ:M 3 3 1 0 1 0 4 1 0 0 399:=R rfl
lemma qG0:M 3 3 1 0 1 0 4 1 0 0 400:=R rfl
lemma qG1:M 3 3 1 0 1 0 4 1 0 0 401:=R rfl
lemma qG2:M 3 3 1 0 1 0 4 1 0 0 402:=R rfl
lemma qG3:M 3 3 1 0 1 0 4 1 0 0 403:=R rfl
lemma qG4:M 3 3 1 0 0 1 4 1 0 0 404:=R rfl
lemma qG5:M 1 3 5 0 5 0 0 1 0 0 405:=P rfl
lemma qG6:M 1 3 3 0 3 0 0 1 0 0 410:=P rfl
lemma qG7:M 3 3 1 0 1 0 4 1 0 0 413:=R rfl
lemma qG8:M 3 3 1 0 1 0 4 1 0 0 414:=R rfl
lemma qG9:M 3 3 1 0 1 0 4 1 0 0 415:=R rfl
lemma qHA:M 3 3 1 0 1 0 4 1 0 0 416:=R rfl
lemma qHB:M 3 3 1 0 1 0 4 1 0 0 417:=R rfl
lemma qHC:M 3 3 1 0 1 0 4 1 0 0 418:=R rfl
lemma qHD:M 3 3 1 0 0 1 4 1 0 0 419:=R rfl
abbrev ph2:=ml 4 52 0 104 0 2
abbrev zJ:=b ph2 ph2
abbrev jI:=S 0 e3 aE
abbrev ph3:=j zJ (j e8 (j fE (u jI jI)))
abbrev ph4:=j ph3 ph3
abbrev qHF:=I 8 (J 0 (i (i (i (i (k qEC (N qR)) (i (k qED (N eC)) (i (k qEE (N cD)) (i qEF (i qEG (i qEH (i qEI (i qEJ (i qEK qEL))))))))) (i (i (k qEM (N l8)) (i (k qEN (N (V p5))) (i qEO (i qEP (i qEQ (i qER (i qES qET))))))) (i (k qEU (N eC)) (i (k qEV (N cD)) (i qEW (i qEX (i qEY (i qEZ (i qE0 (i qE1 qE2)))))))))) (i (i (k qE3 (N qR)) (i (k qE4 (N eC)) (i (k qE5 (N cD)) (i qE6 (i qE7 (i qE8 (i qE9 (i qFA (i qFB qFC))))))))) (i (i (k qFD (N l8)) (i (k qFE (N (V p5))) (i qFF (i qFG (i qFH (i qFI (i qFJ (i qFK qFL)))))))) (i (k qFM (N eC)) (i (k qFN (N cD)) (i qFO (i qFP (i qFQ (i qFR (i qFS (i qFT qFU))))))))))) (i (i (i (k qFV (N qR)) (i (k qFW (N eC)) (i (k qFX (N cD)) (i qFY (i qFZ (i qF0 (i qF1 (i qF2 (i qF3 qF4))))))))) (i (i (k qF5 (N l8)) (i (k qF6 (N (V p5))) (i qF7 (i qF8 (i qF9 (i qGA (i qGB qGC))))))) (i (k qGD (N eC)) (i (k qGE (N cD)) (i qGF (i qGG (i qGH (i qGI (i qGJ (i qGK qGL)))))))))) (i (i (k qGM (N qR)) (i (k qGN (N eC)) (i (k qGO (N cD)) (i qGP (i qGQ (i qGR (i qGS (i qGT (i qGU qGV))))))))) (i (i (k qGW (N l8)) (i (k qGX (N (V p5))) (i qGY (i qGZ (i qG0 (i qG1 (i qG2 (i qG3 qG4)))))))) (i (k qG5 (N eC)) (i (k qG6 (N cD)) (i qG7 (i qG8 (i qG9 (i qHA (i qHB (i qHC qHD)))))))))))) (N (U (ml 3 210 0 12 206 0)))) (N (U (D 4 ph4 ph4)))
abbrev I7:=ml 2 52 0 52 0 1
abbrev qS:=d I7 I7
abbrev zK:=ml 2 26 0 26 0 1
abbrev cY:=d zK zK
abbrev I8:=f cF jI
abbrev ph5:=f cY I8
abbrev ph6:=f qS ph5
abbrev jJ:=a gO c8
abbrev zL:=c jJ jJ
abbrev I9:=a zL zL
abbrev ph7:=a I9 I9
abbrev Ja:=b (ml 4 53 0 0 53 0) (ml 4 53 0 0 0 4)
abbrev ph8:=a ph7 Ja
abbrev ph9:=c (E 2 (ml 2 210 0 202 109 0) (f ph6 ph6)) (a ph8 ph8)
abbrev piA:=ml 3 210 0 171 153 0
abbrev hA:=a dR aH
abbrev qT:=a (a aG bX) lR
abbrev zM:=a l7 lR
abbrev l9:=a aG aS
abbrev piB:=a l9 l9
abbrev zN:=a qT piB
abbrev qU:=a hA hA
abbrev piC:=a cF a2
abbrev Jb:=a cY piC
abbrev qV:=a qS Jb
abbrev piD:=a (a (a (a qQ bN) bM) Ja) (c qV qV)
abbrev piE:=m x3 bJ
abbrev Jc:=a piE dZ
abbrev piF:=j (d zJ zJ) (j p8 (j qL (B 1 Jc Jc)))
abbrev piG:=j piF piF
abbrev zO:=b (ml 7 27 0 0 0 7) (ml 7 27 0 0 27 0)
abbrev Jd:=a qB qB
abbrev qW:=c d5 d5
abbrev piH:=c Gw qW
abbrev mA:=n bR b6
abbrev piI:=a mA aS
abbrev piJ:=a piI aL
abbrev piK:=a (a piJ aJ) l6
abbrev zP:=b (ml 4 9 0 0 9 0) (ml 4 9 0 0 0 4)
abbrev Je:=c fB fB
abbrev zQ:=e cE Je
abbrev Jf:=h jE (h qN (g (c I1 zP) zQ))
abbrev piL:=z (q (a (a (a qE qE) zO) (b (ml 7 54 0 0 0 7) (ml 7 54 0 0 54 0))) (j (a Jd Jd) (j Jd (j qB (f piH piH))))) (l (r piK piK) (h (b (ml 9 52 0 0 0 9) (ml 9 52 0 0 52 0)) Jf))
abbrev piM:=B 7 piL piL
abbrev piN:=a (c (c pE aT) Iw) IR
abbrev piO:=b (ml 12 27 0 0 27 0) (ml 12 27 0 0 0 12)
abbrev fG:=ml 2 27 0 27 0 1
abbrev piP:=a cU F6
abbrev piQ:=e fG piP
abbrev piR:=e fG piQ
abbrev Jg:=e fG piR
abbrev piS:=g piO (c Jg piO)
abbrev piT:=g (q piN piN) piS
abbrev piU:=F 8 pf6 (F 4 piT piT)
abbrev piV:=B 13 piU piU
abbrev mB:=S 0 aN bH
abbrev piW:=a mB aE
abbrev piX:=g (c (c (T 1 dC y4) (c piW piW)) pe0) zF
abbrev mC:=T 1 aD e3
abbrev Jh:=a a1 a1
abbrev eD:=S 0 Jh aE
abbrev Ji:=a mC eD
abbrev Jj:=ml 3 26 0 26 0 2
abbrev Jk:=b Jj Jj
abbrev piY:=d Jk Jk
abbrev eE:=n aM a3
abbrev jK:=a eE aH
abbrev mD:=a xC jK
abbrev piZ:=b (ml 4 26 0 16 22 0) (d mD mD)
abbrev pi0:=ml 3 53 0 42 39 0
abbrev bO:=a a3 aH
abbrev pi1:=a bO aL
abbrev zR:=g x3 dE
abbrev pi2:=ml 4 7 0 14 0 2
abbrev jL:=b pi2 pi2
abbrev pi3:=a zR jL
abbrev pi4:=ml 4 27 0 54 0 2
abbrev Jl:=b pi4 pi4
abbrev pi5:=E 2 (d pi0 (b pi0 (a pi1 eB))) (a (j qL (u pi3 pi3)) (d Jl Jl))
abbrev mE:=c i9 Ii
abbrev hB:=b (ml 4 15 0 0 15 0) (ml 4 15 0 0 0 4)
abbrev qX:=h IU (s mE (c (c pS hB) fC))
abbrev pi6:=h (b (ml 15 52 0 0 0 15) (ml 15 52 0 0 52 0)) qX
abbrev pi7:=v (A 4 (f (B 1 piX piX) (c (B 1 (ml 6 26 0 18 23 0) (e (E 1 (ml 2 26 0 18 17 0) Ji) piY)) (c piZ piZ))) (q pi5 pi5)) (o pi6 pi6)
abbrev pi8:=C 13 pi7 pi7
abbrev pi9:=F 26 pi8 pi8
lemma qH0:M 1 6 4 0 12 0 0 1 0 4 0:=P rfl
abbrev jM:=ml 4 6 0 12 3 0
abbrev eF:=e bQ bX
abbrev Jm:=x yS yS
abbrev jN:=x xH Jm
abbrev fH:=d cP aI
abbrev Jn:=b gR gR
abbrev pjA:=Z 6 0 0 (U (V (U gR))) (V (U Jn))
abbrev zS:=x fH pjA
abbrev pjB:=g zS zS
abbrev zT:=ml 3 12 0 24 4 0
abbrev jO:=d zI eC
abbrev zU:=g jO jO
abbrev Jo:=e zT (a zU zU)
abbrev pjC:=ml 3 27 0 51 10 0
abbrev pjD:=m a7 qG
abbrev pjE:=e pjC (b (ml 5 27 0 5 26 0) (a pjD (b (ml 5 16 0 0 0 5) (ml 5 16 0 0 16 0))))
abbrev pjF:=ml 2 13 0 24 1 0
abbrev pjG:=d pjF pjF
abbrev jP:=a pjG dT
abbrev pjH:=ml 6 27 0 0 27 0
abbrev Jp:=ml 2 54 0 54 27 0
abbrev pjI:=e Jp (b (ml 5 54 0 0 0 5) (ml 5 54 0 0 54 0))
abbrev jQ:=f cY (f cF gV)
abbrev pjJ:=f qS jQ
abbrev Jq:=a cS pW
abbrev pjK:=ml 2 14 0 24 2 0
abbrev pjL:=a Jq (d pjK pjK)
abbrev pjM:=ml 2 26 0 52 0 0
abbrev pjN:=d pjM pjM
abbrev pjO:=ml 2 53 0 106 0 0
abbrev pjP:=d (a (a pjL pjN) (d pjO pjO)) qV
abbrev pjQ:=d (r pjJ pjJ) (d pjP pjP)
abbrev Jr:=ml 3 13 0 26 0 1
abbrev qY:=b Jr Jr
abbrev Js:=d Jr qY
abbrev hC:=g b9 b9
abbrev jR:=a hC dB
abbrev pjR:=a Js jR
abbrev pjS:=b HS g6
abbrev pjT:=a pjS pjS
abbrev zV:=ml 3 27 0 54 0 1
abbrev qZ:=b zV zV
abbrev Jt:=d zV qZ
abbrev pjU:=a pjT Jt
abbrev pjV:=a (a pjR pjR) pjU
abbrev mF:=b (ml 4 52 0 0 52 0) (ml 4 52 0 0 0 4)
abbrev pjW:=e gJ aS
abbrev Ju:=a pjW jL
abbrev pjX:=ml 4 26 0 78 0 1
abbrev q0:=b pjX pjX
abbrev Jv:=d q0 q0
abbrev Jw:=d d1 d1
abbrev mG:=a jN Jw
abbrev pjY:=ml 4 9 0 27 0 1
abbrev pjZ:=b pjY pjY
abbrev Jx:=a Hy pjZ
abbrev pj0:=j mG (u Jx Jx)
abbrev Jy:=ml 4 13 0 39 0 1
abbrev fI:=b Jy Jy
abbrev Jz:=d fI fI
abbrev q1:=E 1 p1 x8
abbrev pj1:=a q1 d1
abbrev pj2:=D 5 (d pjV pjV) (D 4 (f mF (f bM (f bN Ju))) (j (j Jv pj0) (j Jv (j Jz (u pj1 pj1)))))
abbrev zW:=n bR aZ
abbrev JA:=a zW aH
abbrev pj3:=a (a JA aL) aJ
abbrev JB:=a l7 aL
abbrev pj4:=f aL wH
abbrev pj5:=ml 4 52 0 156 0 1
abbrev zX:=b pj5 pj5
abbrev pj6:=ml 4 12 0 36 3 0
abbrev pj7:=ml 4 12 0 36 0 1
abbrev pj8:=ml 4 28 0 84 7 0
abbrev pj9:=ml 4 28 0 84 0 1
abbrev JC:=ml 3 7 0 14 0 1
abbrev mH:=b JC JC
abbrev pkA:=d JC mH
abbrev pkB:=a (n cD w5) pkA
abbrev pkC:=a pkB pkB
abbrev zY:=d gT a4
abbrev JD:=a hC zY
abbrev pkD:=ml 3 27 0 9 24 0
abbrev pkE:=b pkD (a l9 aT)
abbrev pkF:=a (a pkC pkC) (a (a JD JD) pkE)
abbrev zZ:=ml 3 105 0 210 35 0
abbrev q2:=ml 3 105 0 210 0 1
abbrev pkG:=b q2 q2
abbrev pkH:=d zZ pkG
abbrev z0:=a jJ jJ
abbrev dJ:=a z0 z0
abbrev JE:=T 1 cF gV
abbrev jS:=f cY JE
abbrev z1:=f dJ jS
abbrev pkI:=ml 2 105 0 12 99 0
abbrev hD:=S 0 aD aE
abbrev mI:=a hD a5
abbrev pkJ:=a z0 mI
abbrev mJ:=a dJ pkJ
abbrev pkK:=e z1 (e pkI (d pkI mJ))
abbrev pkL:=B 1 pkK pkK
abbrev pkM:=ml 14 105 0 84 99 0
abbrev q3:=r z1 z1
abbrev z2:=q z1 q3
abbrev q4:=c bC bC
abbrev q5:=w a0 q4
abbrev JF:=m qI q5
abbrev pkN:=a JF zG
abbrev JG:=b (ml 7 53 0 0 0 7) (ml 7 53 0 0 53 0)
abbrev pkO:=a (a pkN pkN) JG
abbrev pkP:=a cY mI
abbrev eG:=a dJ pkP
abbrev mK:=T 1 aD d2
abbrev z3:=a (a mK cF) cY
abbrev z4:=S 0 d2 aE
abbrev q6:=f cF z4
abbrev mL:=f cY q6
abbrev JH:=a w0 aR
abbrev JI:=a JH JH
abbrev q7:=a pF b3
abbrev pkQ:=h aJ (h aL q7)
abbrev pkR:=l (f z3 mL) (h JI pkQ)
abbrev pkS:=z eG pkR
abbrev pkT:=c eG eG
abbrev z5:=c pkS (c pkT pkT)
abbrev fJ:=b (ml 3 52 0 0 0 3) (ml 3 52 0 0 52 0)
abbrev JJ:=f aL wA
abbrev JK:=f aJ JJ
abbrev z6:=f fJ JK
abbrev q8:=f dJ mL
abbrev eH:=T 0 aD d5
abbrev pkU:=a cY (a eH a5)
abbrev jT:=a dJ pkU
abbrev JL:=a jT jT
abbrev pkV:=c JL JL
abbrev pkW:=f o9 o9
abbrev JM:=j aJ (j g6 pkW)
abbrev pkX:=j JI JM
abbrev pkY:=z (t z5 (l (r z6 z6) (h pfX Jf))) (l (c (f q8 q8) pkV) (l pkV (l JL (f pkX z6))))
abbrev pkZ:=ml 30 105 0 150 100 0
abbrev mM:=e (ml 2 30 0 0 0 2) aK
abbrev JN:=ml 8 30 0 0 0 8
abbrev JO:=ml 14 30 0 0 0 14
abbrev pk0:=ml 26 30 0 30 0 25
abbrev pk1:=ml 30 53 0 60 51 0
abbrev q9:=e cN yW
abbrev pk2:=c q9 pg4
abbrev pk3:=ml 3 7 0 15 2 0
abbrev pk4:=b pk3 pk3
abbrev pk5:=r gZ gZ
abbrev mN:=a gM aE
abbrev rA:=c mN mN
abbrev pk6:=a zF IA
abbrev pk7:=m qI qO
abbrev JP:=b (ml 14 26 0 0 26 0) (ml 14 26 0 0 0 14)
abbrev z7:=ml 6 6 0 0 0 6
abbrev rB:=X 0 0 0 z7 (V z7)
abbrev pk8:=ml 2 51 0 51 0 1
abbrev JQ:=ml 2 12 0 12 0 1
abbrev z8:=d JQ JQ
abbrev hE:=a z8 cO
abbrev z9:=d fG fG
abbrev pk9:=a (d pk8 pk8) (a hE z9)
abbrev plA:=c pk9 pk9
abbrev plB:=m wW phO
abbrev plC:=g plB plB
abbrev JR:=g b6 b6
abbrev JS:=w bQ JR
abbrev plD:=a JS o3
abbrev rC:=a (a plD fF) g9
abbrev Aa:=m cB qO
abbrev plE:=g (F 2 eE (F 1 dG dG)) y7
abbrev plF:=c cC yY
abbrev eI:=c aR plF
abbrev plG:=g (q Ig (a (F 2 Aa plE) eI)) piS
abbrev JT:=m bC (g d4 d4)
abbrev JU:=ml 7 13 0 0 13 0
abbrev Ab:=b (ml 7 13 0 0 0 7) JU
abbrev plH:=a JT Ab
abbrev plI:=z (c pkS (a (a plH (b (ml 7 26 0 0 0 7) (ml 7 26 0 0 26 0))) JG)) z5
abbrev rD:=f dJ jQ
abbrev rE:=n aM a4
abbrev plJ:=a mA rE
abbrev plK:=f aL plJ
abbrev plL:=f aJ plK
abbrev JV:=f fJ plL
abbrev JW:=a dJ Jb
abbrev plM:=ml 58 105 0 348 99 0
abbrev Ac:=a pV aK
abbrev plN:=ml 15 58 0 0 0 15
abbrev plO:=ml 27 58 0 116 0 25
abbrev plP:=ml 53 58 0 174 0 50
abbrev plQ:=a (a JF (a q5 q5)) zO
abbrev rF:=a (b (ml 7 52 0 0 0 7) (ml 7 52 0 0 52 0)) plQ
abbrev JX:=c rF rF
abbrev jU:=a i8 i8
abbrev mO:=a jU jU
abbrev mP:=f mO jQ
abbrev JY:=a JB aJ
abbrev Ad:=a g6 g6
abbrev JZ:=j aL pkW
abbrev J0:=j JY (j Ad JZ)
abbrev plR:=v mP (l J0 J0)
abbrev J1:=C 7 JX (C 7 rF plR)
abbrev plS:=a rF rF
abbrev Ae:=f jU q6
abbrev rG:=f dJ Ae
abbrev plT:=r rG rG
abbrev rH:=m dV bJ
abbrev plU:=f iY rH
abbrev mQ:=f jU I8
abbrev bZ:=a mO Jb
abbrev J2:=S 0 mK cF
abbrev mR:=a J2 cY
abbrev eJ:=a mO pkP
abbrev J3:=c eJ eJ
abbrev plV:=c (f mR jS) J3
abbrev plW:=c J3 J3
abbrev plX:=c plV plW
abbrev J4:=f (f JY JK) (f fJ (f aJ zM))
abbrev plY:=a aL aA
abbrev plZ:=a aJ plY
abbrev rI:=a fJ plZ
abbrev rJ:=a rI rI
abbrev pl0:=c mP eJ
abbrev pl1:=r pl0 pl0
abbrev pl2:=r mP mP
abbrev pl3:=ml 3 51 0 102 0 1
abbrev Af:=b pl3 pl3
abbrev J5:=ml 3 12 0 6 10 0
abbrev pl4:=e jC z8
abbrev J6:=m a1 mH
abbrev hF:=ml 3 27 0 54 9 0
abbrev J7:=d hF qZ
abbrev pl5:=a (d (ml 3 51 0 102 17 0) Af) (a (a (b J5 pl4) (a (Z 2 0 0 (V pjA) (V (U pfG))) (d (ml 3 9 0 15 4 0) J6))) J7)
abbrev mS:=n eT iO
abbrev rK:=ml 4 14 0 42 0 1
abbrev pl6:=a (a mS mS) (b rK rK)
abbrev pl7:=a pl6 pl6
abbrev pl8:=ml 2 13 0 6 10 0
abbrev pl9:=T 2 aN (u bF bF)
abbrev J8:=j Jh pl9
abbrev pmA:=j (b (ml 4 52 0 148 15 0) pl7) (a (B 2 (ml 4 26 0 68 9 0) (j fI (E 2 pl8 (D 2 pl8 J8)))) (d pkD J7))
abbrev pmB:=d i3 i3
abbrev J9:=b cB cB
abbrev rL:=d H3 i7
abbrev Ka:=ml 4 8 0 24 0 1
abbrev pmC:=b Ka Ka
abbrev Ag:=a (e H3 rL) pmC
abbrev pmD:=a Ag Ag
abbrev Kb:=ml 4 27 0 81 0 1
abbrev pmE:=b Kb Kb
abbrev pmF:=a pmD pmE
abbrev pmG:=a (a (a (a pmB J9) Jz) (a mG mG)) (d pmF pmF)
abbrev pmH:=c pmG pmG
abbrev Kc:=d mS mS
abbrev pmI:=a Kc Jw
abbrev pmJ:=g dG bJ
abbrev pmK:=f q0 (f fI (a pmJ d1))
abbrev pmL:=f dD (e e5 (e c6 c8))
abbrev jV:=ml 4 14 0 14 0 3
abbrev Ah:=b jV jV
abbrev Kd:=b I3 qO
abbrev pmM:=b I3 Kd
abbrev pmN:=g pmM pmM
abbrev pmO:=ml 4 13 0 36 4 0
abbrev Ke:=e pmO mG
abbrev pmP:=c Ke Ke
abbrev pmQ:=a (c (d pmL Ah) pmN) (g mG (e pmO pmP))
abbrev pmR:=r pmQ pmQ
abbrev pmS:=g mG pmP
abbrev pmT:=e Jx Ke
abbrev pmU:=b I2 (b I2 qO)
abbrev rM:=ml 4 6 0 6 0 3
abbrev hG:=b rM (c gM gM)
abbrev Ai:=d rM hG
abbrev pmV:=d hG hG
abbrev pmW:=d b3 b3
abbrev Kf:=x yT yT
abbrev pmX:=a Kf Kf
abbrev pmY:=a iQ iQ
abbrev pmZ:=a pmY pmY
abbrev pm0:=f q0 (f fI (a p3 d1))
abbrev pm1:=u pm0 pm0
abbrev rN:=ml 4 7 0 7 0 3
abbrev Kg:=b rN rN
abbrev Aj:=b rN Kg
abbrev pm2:=a Aj Aj
abbrev Kh:=d pm2 pm2
abbrev Ak:=d Ah Ah
abbrev Ki:=ml 15 26 0 15 25 0
abbrev pm3:=g (F 2 (c Kh Kh) (q Kh (Y 12 0 2 Ak (U (u Ju Ju))))) (b Ki (b Ki y0))
abbrev pm4:=F 2 pm3 pm3
abbrev Al:=ml 2 15 1 14 0 0
abbrev Kj:=f aA (e Al cC)
abbrev pm5:=a aA aR
abbrev Am:=ml 4 29 0 29 0 3
abbrev pm6:=b Am (b Am Am)
abbrev pm7:=b IL (b IL IM)
abbrev pm8:=ml 13 29 0 29 0 12
abbrev pm9:=e g8 (e g8 pT)
abbrev Kk:=b pm8 (b pm8 (c g5 (c qK (e g8 (e g8 (e g8 (e g8 pm9)))))))
abbrev Kl:=c a2 a2
abbrev Km:=d jV (b jV Kl)
abbrev pnA:=c Km (c Ak Ak)
abbrev Kn:=ml 7 15 0 7 14 0
abbrev Ko:=ml 7 10 0 0 0 7
abbrev pnB:=b Ko (ml 7 10 0 0 10 0)
abbrev Kp:=m qI pnB
abbrev pnC:=b Kn (b Kn Kp)
abbrev Kq:=ml 4 15 0 15 0 3
abbrev hH:=b Ik Im
abbrev pnD:=ml 14 15 0 15 0 13
abbrev An:=c i9 pfZ
abbrev pnE:=s (m pnA (c pnC pnC)) (g (c (d (j rH (r pU pU)) (b Kq Kq)) (b Ik hH)) (b pnD (b pnD An)))
abbrev rO:=ml 3 5 0 6 3 0
abbrev jW:=ml 2 5 1 4 0 0
abbrev pnF:=e jW bT
abbrev Ao:=ml 3 5 0 3 4 0
abbrev Ap:=d Ao (b Ao a3)
abbrev mT:=x iP iP
abbrev pnG:=d Ag Ag
abbrev rP:=ml 13 15 0 15 0 12
abbrev Aq:=b rP eI
abbrev Kr:=a (g (m (x (u rO (B 1 rO pnF)) Ap) (g mT mT)) (c pnG pnG)) (b rP Aq)
abbrev Ks:=r Kr Kr
abbrev cZ:=d cS cS
abbrev Kt:=b l3 l3
abbrev Ar:=b l3 Kt
abbrev Ku:=w cZ (x Ar Ar)
abbrev Kv:=n gS mT
abbrev Kw:=b F4 gL
abbrev pnH:=b F4 Kw
abbrev Kx:=e FE (a pnH pnH)
abbrev pnI:=ml 7 27 0 7 26 0
abbrev pnJ:=m bC g4
abbrev pnK:=b (ml 7 16 0 0 0 7) (ml 7 16 0 0 16 0)
abbrev pnL:=ml 15 27 0 15 26 0
abbrev pnM:=t (F 2 Ks Ks) (s Ks (g (c (a (s Ku (e (D 2 pB (D 2 p1 pl9)) Kv)) Kx) (b pnI (b pnI (a pnJ pnK)))) (b pnL (b pnL (m (c cC Ii) (b (ml 15 16 0 0 0 15) (ml 15 16 0 0 16 0)))))))
abbrev Ky:=b F3 gL
abbrev pnN:=b F3 Ky
abbrev pnO:=e Kl (a pnN pnN)
abbrev pnP:=ml 15 26 0 30 24 0
abbrev pnQ:=F 2 (g pnA (c pnO pnO)) (B 2 (b pnP pnP) pg1)
abbrev pnR:=F 2 pnQ pnQ
abbrev cG:=ml 4 4 1 9 0 0
abbrev pnS:=ml 2 4 0 6 1 0
abbrev pnT:=d pnS pnS
abbrev jX:=x eT pnT
abbrev jY:=x jX jX
abbrev pnU:=a jY jY
abbrev As:=ml 4 4 0 4 0 3
abbrev pnV:=b As As
abbrev pnW:=d pnV pnV
abbrev mU:=Z 12 0 0 (U (V (U gS))) pnW
abbrev pnX:=ml 4 8 0 8 0 3
abbrev pnY:=b pnX pnX
abbrev pnZ:=ml 4 16 0 16 0 3
abbrev pn0:=b pnZ pnZ
abbrev pn1:=a (a mU (d pnY pnY)) (d pn0 pn0)
abbrev pn2:=c (f Km (a (Z 9 1 0 (U (V (U (b cG jX)))) jY) pnU)) (e (ml 4 29 0 28 22 0) (c pn1 pn1))
abbrev pn3:=r pn2 pn2
abbrev pn4:=ml 4 14 1 39 0 0
abbrev pn5:=a mS pmC
abbrev Kz:=d pn5 pn5
abbrev pn6:=j (c (e jV Km) pmN) (g (e (B 1 pn4 pn4) (e (ml 4 14 0 40 4 0) Kz)) (c Kz Kz))
abbrev qI4:=K 112 (I 55 (I 30 (K 14 (I 10 (I 4 (i (i (i (i (k (i (k qH0 (N (V jM))) (N (V (U cS)))) (N (d eF jN))) (N (U (V (d pjB pjB))))) (N (U (b Jo Jo)))) (N (U (b pjE pjE)))) (N (U (b (a (c jP (c jP jP)) (b pjH pjH)) (b pjI pjI))))) (N (U (D 2 pjQ pjQ)))) (N (U (z pj2 pj2)))) (N (U (C 7 (C 4 (d (e (j pj3 (f JB pj4)) (a (b (ml 4 52 0 156 13 0) zX) (a (a (b pj6 (b pj7 pj7)) HR) (b pj8 (b pj9 pj9))))) (d pkF pkH)) (D 2 pkL pkL)) (b (B 7 pkM (C 4 z2 (q q3 q3))) (b pkM (c pkO pkO))))))) (N (U (B 15 pkY (b pkY (a (b pkZ pkZ) (a (g (c (c mM (b JN JN)) (b JO JO)) (b pk0 pk0)) (b pk1 pk1)))))))) (N (U (B 40 (A 7 (v (j (g l1 l1) (F 2 l1 (c (j pk2 (g (G 2 lY (q pk4 pk5)) (c rA rA))) pk6))) (v (a (a (m Ix (c pk7 pk7)) JP) (b (ml 14 53 0 0 53 0) (ml 14 53 0 0 0 14))) (c (E 6 (ml 2 105 0 102 54 0) (h (a (a (h rB yI) fF) g9) (h g9 (h fF (a yI (n bQ rB)))))) (c plA plA)))) (F 4 (s (g (g HW HW) (c (a yO yO) (a plC plC))) (l (c rC rC) (l rC (c (q z3 (r z3 z3)) rC)))) (F 2 plG plG))) (b (C 20 (A 10 plI plI) (C 10 (z (z (a eG eG) (l (f rD rD) (f pkX JV))) (j (p (ml 2 105 0 96 57 0) (l jT (j (a (a (f iY piE) bN) bM) (r mL mL)))) (E 2 (ml 2 105 0 94 58 0) (q JW q3)))) (t z5 z5))) (a (b plM plM) (g (c (c (c Ac (b IN IN)) (b plN plN)) (b plO plO)) (b plP plP)))))))) (N (U (B 70 (C 21 (C 7 (A 7 J1 J1) (C 7 (a JX JX) (C 7 plS (h (q plT plT) (c (j (a (a plU bN) y3) (r mQ mQ)) (c bZ bZ)))))) (C 10 (C 7 (j plX plX) (C 4 (c J4 (e (ml 2 210 0 182 119 0) rJ)) (j pl1 pl1))) (l (c (C 4 J4 (j pl2 pl2)) plS) (l (c rJ rJ) (l rJ (c J4 rJ)))))) (F 35 (F 17 (C 10 (v (c (D 2 (d (ml 3 105 0 42 91 0) pl5) pmA) pmH) (c (E 4 pmA (j (j (a pmI pmI) pj0) (u pmK pmK))) pmH)) (A 6 (F 2 pmR pmR) (C 4 (j (g pmS pmS) (g (F 1 pmT pmT) (g (e rK (d rK (b rK FE))) (g pmU pmU)))) (C 4 (a (a (e (ml 4 10 0 24 4 0) (g Ai pmV)) (n pmW (e pj6 (d pmX pmX)))) (e pj8 (d pmZ pmZ))) (q pm1 pm1))))) (F 9 (F 4 pm4 pm4) (v (c (c (d (d (f XG Kj) (a Gp pm5)) (a pm6 pm6)) (a pm7 pm7)) (a Kk Kk)) (h pnE pnE)))) (F 17 (C 9 pnM pnM) (F 9 (F 4 pnR pnR) (z (j pn3 pn3) (C 4 (a Kr Kk) (j pn6 pn6)))))))))
abbrev At:=e cN a5
abbrev pn7:=ml 2 7 0 6 4 0
abbrev pn8:=ml 3 8 0 16 0 1
abbrev rQ:=b pn8 pn8
abbrev KA:=ml 3 29 0 29 0 2
abbrev KB:=b KA KA
abbrev pn9:=d KA KB
abbrev poA:=d KB KB
abbrev poB:=c (e (f At (a (E 1 pn7 d2) rQ)) pn9) (c poA poA)
abbrev poC:=r poB poB
abbrev poD:=F 2 poC poC
abbrev poE:=e d9 cY
abbrev poF:=ml 7 13 0 7 12 0
abbrev KC:=b poF Aa
abbrev poG:=b poF KC
abbrev poH:=a poG poG
abbrev mV:=f aD gZ
abbrev poI:=ml 4 13 0 32 5 0
abbrev KD:=c mV (b poI poI)
abbrev rR:=ml 3 13 0 18 7 0
abbrev fK:=n aM dY
abbrev jZ:=d fK fK
abbrev poJ:=e rR jZ
abbrev rS:=b JU Ab
abbrev poK:=b rS rS
abbrev poL:=a rS rS
abbrev poM:=m (n gQ YE) (b (ml 7 8 0 7 7 0) y8)
abbrev poN:=ml 3 6 0 18 0 0
abbrev Au:=c aG (b poN poN)
abbrev KE:=ml 6 14 0 42 0 3
abbrev KF:=ml 6 14 0 42 7 0
abbrev poO:=b KE KF
abbrev poP:=a (a Au Au) poO
abbrev Av:=d jR jR
abbrev poQ:=d Av Av
abbrev poR:=c (j poK (B 1 poM poM)) (e poP (a poQ poQ))
abbrev rT:=ml 3 9 0 9 6 0
abbrev hI:=ml 3 9 0 9 0 2
abbrev rU:=b hI hI
abbrev KG:=d rU rU
abbrev poS:=g (e rT KG) (c KG KG)
abbrev poT:=b poS poS
abbrev KH:=g (e (b iH (b Hs Hs)) (b hH hH)) (b Aq Aq)
abbrev poU:=s (e (b poP (a Av Av)) (a poT poT)) KH
abbrev hJ:=d hI rU
abbrev mW:=a cQ hJ
abbrev mX:=b iE iE
abbrev c0:=d iE mX
abbrev KI:=a mW c0
abbrev dK:=a c0 c0
abbrev KJ:=a (d KI KI) (d dK dK)
abbrev rV:=f aE pU
abbrev poV:=f a2 rV
abbrev KK:=a poV (a a2 cO)
abbrev poW:=c a2 Kl
abbrev rW:=c iS iS
abbrev poX:=a poW rW
abbrev poY:=l (d KJ KJ) (y KJ (b (E 2 KK (u KK KK)) (a poX poX)))
abbrev poZ:=c a2 qP
abbrev po0:=a Ky Ky
abbrev rX:=ml 3 3 1 4 0 0
abbrev Aw:=d yV f8
abbrev po1:=n rX Aw
abbrev po2:=b eY (b eY eY)
abbrev po3:=ml 5 6 0 20 2 0
abbrev po4:=b po3 po3
abbrev po5:=w g7 po4
abbrev KL:=b po5 po5
abbrev po6:=f (d poZ (d po0 po0)) (a (x (d po1 (Z 0 0 0 (U (V (U eY))) (g po2 po2))) KL) (x KL KL))
abbrev mY:=d bD eT
abbrev rY:=x aI cD
abbrev rZ:=w mY rY
abbrev fL:=n aM rE
abbrev mZ:=d fL rU
abbrev fM:=d aQ mX
abbrev KM:=ml 3 14 0 14 0 2
abbrev Ax:=b KM KM
abbrev KN:=f gH gH
abbrev po7:=j (a (a rZ mZ) fM) (a (D 2 Ax KN) fM)
abbrev po8:=q (a KI dK) po7
abbrev hK:=ml 3 8 0 15 3 0
abbrev KO:=n aI hC
abbrev r0:=c KO KO
abbrev po9:=e aQ (c c0 c0)
abbrev cH:=a aQ aQ
abbrev ppA:=c dK dK
abbrev KP:=e cH ppA
abbrev ppB:=c (E 2 (ml 3 58 0 57 39 0) po7) (a (a (n hK (g r0 r0)) po9) KP)
abbrev j0:=a hC hC
abbrev ppC:=e zT (c j0 j0)
abbrev ppD:=a ppC (e i0 (c HI HI))
abbrev ppE:=b ppD ppD
abbrev ppF:=ml 3 26 0 51 9 0
abbrev r1:=G 3 aF dS
abbrev dL:=a b9 b9
abbrev ppG:=c dL dL
abbrev j1:=b iM iM
abbrev fN:=d iM j1
abbrev ppH:=c fN fN
abbrev c1:=ml 3 26 0 39 13 0
abbrev aB:=m aF (a dY dY)
abbrev eK:=d aB aB
abbrev dM:=e aB eK
abbrev r2:=e c1 dM
abbrev ppI:=ml 4 6 0 16 2 0
abbrev r3:=b ppI ppI
abbrev KQ:=w g7 r3
abbrev hL:=e I4 aW
abbrev hM:=b KQ hL
abbrev KR:=n p0 hM
abbrev ppJ:=e iW (d dA dA)
abbrev ppK:=ml 6 9 0 36 0 2
abbrev eL:=m aF cT
abbrev ppL:=ml 3 18 0 36 0 1
abbrev ppM:=a KR (b (a ppJ (b ppK ppK)) (c eL (b ppL ppL)))
abbrev ppN:=s (c ppE ppE) (c (b (p ppF (a (g (e r1 dL) ppG) ppH)) r2) (d ppM ppM))
abbrev m0:=b lA lA
abbrev r4:=d m0 m0
abbrev KS:=ml 9 9 0 0 0 9
abbrev ppO:=b Il Im
abbrev ppP:=ml 14 26 0 14 25 0
abbrev ppQ:=c fM hH
abbrev ppR:=b ppQ ppQ
abbrev KT:=ml 6 14 0 28 0 4
abbrev ppS:=b KT poZ
abbrev ppT:=d Ax Ax
abbrev ppU:=d ppT ppT
abbrev KU:=b lQ lQ
abbrev ppV:=d KU KU
abbrev ppW:=g ppV ppV
abbrev ppX:=a ppW ppW
abbrev ppY:=b ppX ppX
abbrev j2:=d l5 g7
abbrev ppZ:=ml 6 8 0 32 0 2
abbrev pp0:=b ppZ ppZ
abbrev pp1:=ml 6 16 0 64 0 2
abbrev pp2:=L 1 e1 e1
abbrev pp3:=H 2 e1 pp2
abbrev pp4:=p cS pp3
abbrev pp5:=H 3 cS pp4
abbrev pp6:=w cS dF
abbrev pp7:=d hC hC
abbrev Ay:=ml 5 9 0 5 8 0
abbrev pp8:=d rQ rQ
abbrev pp9:=n (d j2 j2) (d pp8 pp8)
abbrev pqA:=ml 3 16 0 32 0 1
abbrev KV:=b pqA pqA
abbrev Az:=d KV KV
abbrev pqB:=d Az Az
abbrev pqC:=F 6 (g (b (m (e wA (m (e eS r4) (b KS (X 0 0 0 (V KS) KS)))) (c (e gP (d j1 j1)) ppO)) (b ppP l4)) (g ppR ppR)) (F 6 (m (e ppS (d ppU ppU)) (c ppY ppY)) (c (D 6 (a (m j2 pp0) (b pp1 pp1)) (h (b (G 3 cZ pp5) (d j0 j0)) (h (b pp6 pp7) (d (e (h aI r1) hJ) (b Ay (b Ay Ay)))))) (a (d pp9 pp9) (d pqB pqB))))
abbrev pqD:=F 27 (F 15 (F 7 (B 4 poD poD) (C 4 (r (b (c (j poE yP) mF) (a poH poH)) (a (a (d KD (d poJ poJ)) poK) (b poL poL))) (j poR poR))) (C 9 (h poU poU) (v poY (C 4 (f po6 po6) (B 2 po8 po8))))) (F 14 (v (l (B 2 ppB ppB) poY) (h ppN ppN)) (F 7 pqC pqC))
abbrev pqE:=F 57 pqD pqD
abbrev qI7:=J 453 (K 209 (K 109 (I 52 (I 26 qwU (J 16 qy1 (N (U (F 8 pgD pgD))))) (K 26 (K 14 qCG (N (U (V (B 7 pgW pgW))))) (N (U (V (B 13 pg6 pg6)))))) (I 54 (I 27 (I 14 (I 6 (k (I 6 qDI (N (U (a (A 6 p8 (A 6 qL (o phE phE))) (d phG phG))))) (N (U phH))) (N (U (o phK phK)))) (N (U phU))) (N (U I5))) (N (U (V (F 27 I5 I5)))))) (I 104 (I 52 (I 28 (I 13 (I 4 qHF (N (U (B 2 ph9 ph9)))) (N (U (C 8 (E 2 (y piA (o piA (f (f (a (a l7 hA) qT) (f qT zM)) (f zN (f qU zM))))) (B 1 piD piD)) (C 4 piG piG))))) (N (U (A 14 piM piM)))) (N (U (A 26 piV piV)))) (N (U (F 52 pi9 pi9))))) (I 228 qI4 (N (U (A 114 pqE pqE))))
lemma qI8:M 1 12 6 0 36 1 0 1 0 10 0:=P rfl
abbrev pqF:=ml 6 12 0 36 6 0
abbrev pqG:=b pqF pqF
abbrev KW:=b pqG pqG
abbrev bP:=ml 3 6 0 9 3 0
abbrev KX:=b bP bP
abbrev KY:=d KX KX
abbrev r5:=g KY KY
abbrev pqH:=a r5 r5
abbrev pqI:=d pqH pqH
abbrev fO:=ml 6 6 0 18 0 3
abbrev KZ:=X 15 0 3 fO (V pb1)
abbrev m1:=b fO fO
abbrev pqJ:=b m1 m1
abbrev c2:=b c9 cM
abbrev j3:=b e6 e6
abbrev hN:=b e6 j3
abbrev m2:=d hN hN
abbrev pqK:=p xW (a (a (x KZ pqJ) (d c2 c2)) m2)
abbrev fP:=e aA dH
abbrev pqL:=c fP fP
abbrev r6:=e i0 pqL
abbrev K0:=ml 3 13 0 13 0 2
abbrev fQ:=d K0 (b K0 K0)
abbrev m3:=ml 3 13 0 15 8 0
abbrev K1:=a f9 b6
abbrev pqM:=h b6 K1
abbrev pqN:=s (c fQ fQ) (l fQ (e (y m3 pqM) fQ))
abbrev pqO:=h (b r6 r6) (b pqN Aq)
abbrev K2:=o pqO pqO
abbrev K3:=a qP gW
abbrev pqP:=ml 6 28 0 84 0 3
abbrev pqQ:=b pqP pqP
abbrev AA:=b pqQ pqQ
abbrev hO:=n aM aA
abbrev AB:=c hO hO
abbrev pqR:=c AB AB
abbrev pqS:=a pqR pqR
abbrev pqT:=g cJ cJ
abbrev AC:=n bQ pqT
abbrev pqU:=e b2 KX
abbrev AD:=w dC dF
abbrev K4:=n dC AD
abbrev pqV:=g (g pqU bE) K4
abbrev K5:=b jM jM
abbrev K6:=ml 6 29 0 87 0 3
abbrev pqW:=b K6 K6
abbrev r7:=c lV lV
abbrev pqX:=b r7 r7
abbrev K7:=d (o (ml 6 58 0 168 30 0) (a (a (a (g dU K5) cM) j3) pqW)) (a pqX pqX)
abbrev K8:=D 6 (h (b (c K3 (c K3 K3)) (c AA AA)) (o pqS (b (j (c (a (w qF cZ) (g dF dF)) (a AC AC)) (F 1 pqV pqV)) pqS))) (y K7 K7)
abbrev r8:=H 2 gX yU
abbrev K9:=p bP r8
abbrev pqY:=H 3 bP (O 3 bP (p bP K9))
abbrev pqZ:=a pqY c2
abbrev pq0:=b K6 pqW
abbrev pq1:=b xW r7
abbrev pq2:=l (d (a (a pqZ hN) pq0) (a pq1 pq1)) K7
abbrev pq3:=ml 6 7 0 28 0 2
abbrev La:=b pq3 pq3
abbrev pq4:=f (e bK qP) (f La (g (g wB dE) r3))
abbrev pq5:=c r7 r7
abbrev pq6:=b (r pq4 pq4) (b pq5 pq5)
abbrev pq7:=ml 7 12 0 42 6 0
abbrev Lb:=a r1 f8
abbrev Lc:=x bU bU
abbrev j4:=ml 6 9 0 27 0 3
abbrev pq8:=b j4 (b j4 j4)
abbrev Ld:=e j4 (d pq8 pq8)
abbrev pq9:=w (o pq7 (o pq7 (e Lb (a Lc Lc)))) (x Ld Ld)
abbrev Le:=e e6 m2
abbrev Lf:=a Le Le
abbrev Lg:=b c9 H9
abbrev Lh:=n Lg Ld
abbrev Li:=b lW lW
abbrev prA:=G 3 (c Lh Lh) (s Lh (d (o (ml 6 14 0 36 8 0) pqZ) (a Li Li)))
abbrev prB:=o prA prA
abbrev AE:=e b2 cV
abbrev prC:=B 1 (ml 4 6 0 4 5 0) AE
abbrev m4:=S 0 cQ jO
abbrev prD:=d hI fL
abbrev prE:=m prC (d m4 prD)
abbrev Lj:=f prE prE
abbrev r9:=ml 6 6 0 6 0 5
abbrev prF:=c eE eE
abbrev Lk:=b g1 cV
abbrev Ll:=g Lk zS
abbrev fR:=d lQ KU
abbrev fS:=x Jn Jn
abbrev prG:=S 0 cQ fS
abbrev sA:=T 0 fR prG
abbrev m5:=d iE aQ
abbrev j5:=d cZ cZ
abbrev sB:=g j5 j5
abbrev prH:=n Kf sB
abbrev prI:=m j5 prH
abbrev AF:=c (b F1 F1) aA
abbrev prJ:=a AF AF
abbrev Lm:=ml 3 54 0 0 0 3
abbrev j6:=a aB pV
abbrev prK:=c (b Lm Lm) j6
abbrev prL:=b prK prK
abbrev c3:=S 0 hD hD
abbrev Ln:=c c3 c3
abbrev Lo:=c c3 Ln
abbrev Lp:=a fK aT
abbrev sC:=c (b HN HN) aB
abbrev Lq:=a sC sC
abbrev hP:=S 0 b9 fS
abbrev j7:=T 0 dL hP
abbrev Lr:=a (a j7 j7) (a j7 mW)
abbrev c4:=e I4 cX
abbrev AG:=c cS cS
abbrev AH:=x cQ cQ
abbrev m6:=d AG AH
abbrev AI:=x m6 m6
abbrev AJ:=c aG (b HB HB)
abbrev Ls:=a AJ AJ
abbrev m7:=S 0 b9 b9
abbrev prM:=a m7 dL
abbrev prN:=b Ls (d prM prM)
abbrev prO:=h (b Lq (d Lr Lr)) (h (a (n c4 AI) (a AI AI)) (h prN (a (x (p g1 (y g1 (o g1 dU))) m6) AI)))
abbrev AK:=a (n bR dY) aL
abbrev prP:=a mA aH
abbrev Lt:=f aL prP
abbrev Lu:=a l9 aL
abbrev prQ:=a Lu eB
abbrev prR:=b Lq Lq
abbrev Lv:=b sC sC
abbrev prS:=d Lv Lv
abbrev sD:=b Ls Ls
abbrev AL:=n i2 sD
abbrev Lw:=ml 3 5 0 15 0 0
abbrev m8:=Z 0 0 0 (U (V (U eY))) (d Lw (b Lw Lw))
abbrev Lx:=n dU (x m8 m8)
abbrev prT:=x j5 j5
abbrev prU:=d Lx prT
abbrev Ly:=a gZ aE
abbrev prV:=r Ly Ly
abbrev AM:=h fF (q Ly prV)
abbrev prW:=j bN prV
abbrev Lz:=j mF (j bM prW)
abbrev LA:=ml 3 6 0 12 0 1
abbrev sE:=b LA LA
abbrev prX:=d x1 sE
abbrev prY:=a Lk prX
abbrev LB:=d pjC (a (a Gj rQ) KV)
abbrev prZ:=a (a prY prY) LB
abbrev pr0:=ml 3 54 0 108 18 0
abbrev LC:=ml 3 54 0 108 0 1
abbrev LD:=b LC LC
abbrev LF:=d eS f7
abbrev pr1:=n fH LF
abbrev pr2:=ml 3 12 0 21 5 0
abbrev pr3:=ml 2 12 0 6 9 0
abbrev pr4:=d JQ jC
abbrev LG:=d pr3 pr4
abbrev pr5:=d gP Gn
abbrev pr6:=a (d pr2 LG) pr5
abbrev LH:=b zV hF
abbrev pr7:=d hF LH
abbrev pr8:=a (a (a pr1 pr1) pr6) (a pr7 pr7)
abbrev sF:=a Js Js
abbrev pr9:=a sF sF
abbrev psA:=l (B 7 (ml 14 105 0 28 103 0) (C 4 (h (b (ml 6 52 0 0 52 0) (ml 6 52 0 0 0 6)) (h g9 AM)) (q Lz Lz))) (l (c (a prZ (d pr0 LD)) pr8) (l pr8 (h (c pr9 pr9) (h (c sF sF) (o (ml 6 27 0 12 25 0) AM)))))
abbrev psB:=B 20 (C 12 (l (d (j (j Lj Lj) (a Lj (a (a (b r9 prF) Ll) (d sA m5)))) (a (a (a sB prI) (b prJ prJ)) prL)) (y (a (a Lo Lo) (a Lo (c Lp Lp))) prO)) (v (y (c (j (a AK qT) (f AK Lt)) (a zN prQ)) prO) (A 6 (d prR prR) (A 6 prS (A 6 (d AL AL) (s prU prU)))))) (B 10 psA psA)
abbrev psC:=ml 2 105 0 36 87 0
abbrev psD:=f dI rH
abbrev LI:=d eH eH
abbrev psE:=a psD LI
abbrev psF:=d eD eD
abbrev AN:=a eD eD
abbrev LJ:=f AN (f eH z4)
abbrev AO:=p psC (p psC (j (a psE (a psF psF)) (u LJ LJ)))
abbrev sG:=ml 6 105 0 315 0 3
abbrev LK:=o AO AO
abbrev AP:=b sG sG
abbrev LL:=b sG AP
abbrev psG:=e sG (d LL LL)
abbrev psH:=c (D 6 AO (B 6 sG LK)) psG
abbrev LM:=b AO AP
abbrev psI:=C 12 psH (v (D 6 LL LK) (y LM LM))
abbrev dN:=ml 6 13 0 39 0 3
abbrev eM:=b dN dN
abbrev hQ:=b dN eM
abbrev LN:=e dN (d hQ hQ)
abbrev LO:=a LN LN
abbrev psJ:=F 1 gG gG
abbrev psK:=a (G 2 aF psJ) b3
abbrev LP:=f psK l7
abbrev psL:=ml 3 26 0 57 7 0
abbrev LQ:=c LP (b psL psL)
abbrev sH:=ml 6 26 0 78 0 3
abbrev sI:=ml 6 26 0 78 13 0
abbrev psM:=b LQ (b sH sI)
abbrev fT:=b sH sH
abbrev hR:=b fT fT
abbrev sJ:=l LO (d psM hR)
abbrev AQ:=ml 6 53 0 159 0 3
abbrev LR:=b AQ AQ
abbrev AR:=ml 6 27 0 81 0 3
abbrev psN:=b dN eA
abbrev AS:=b jM H2
abbrev LS:=b LR LR
abbrev psO:=d LS LS
abbrev LU:=ml 6 52 0 156 0 3
abbrev psP:=n bD e0
abbrev psQ:=a psP d1
abbrev j8:=e bD w1
abbrev psR:=a (g j8 j8) d1
abbrev psS:=e Ji (a psQ psR)
abbrev psT:=B 2 LU (f psS psS)
abbrev psU:=ml 2 26 0 42 5 0
abbrev psV:=a (d psU psU) jP
abbrev LV:=f eD z4
abbrev psW:=f Ji LV
abbrev psX:=d (A 4 psT (B 4 AQ (E 4 psV (D 2 psW psW)))) (b AP AP)
abbrev AT:=a fQ fQ
abbrev eN:=a mA b3
abbrev LW:=f eN eN
abbrev psY:=D 2 Jj LW
abbrev sK:=ml 3 27 0 27 0 2
abbrev AU:=b sK sK
abbrev LX:=j (C 4 (a AT AT) (j psY psY)) (a (e LW piY) (e eB (d AU AU)))
abbrev AV:=ml 3 105 0 105 0 2
abbrev AW:=b AV AV
abbrev psZ:=d AW AW
abbrev fU:=ml 2 105 0 105 0 1
abbrev AX:=ml 2 52 0 52 26 0
abbrev ps0:=a (d d9 d9) piP
abbrev LY:=a (d AX AX) ps0
abbrev ps1:=e fU (e fU LY)
abbrev LZ:=e fU (e fU (e fU ps1))
abbrev ps2:=b (ml 7 105 0 105 0 6) LZ
abbrev ps3:=v ps2 (E 6 AW LX)
abbrev ps4:=v (c LX (c psZ psZ)) ps3
abbrev AY:=a eN hA
abbrev ps5:=a AY mD
abbrev ps6:=a eN bO
abbrev L0:=a eN lR
abbrev ps7:=a aB Lp
abbrev ps8:=a (a qU qU) ps7
abbrev ps9:=c (e (j ps5 (f ps6 L0)) (e ps8 (d AV AW))) ps2
abbrev ptA:=ml 9 105 0 0 0 9
abbrev L1:=a (d gH bC) (d mH mH)
abbrev fV:=c dH dH
abbrev AZ:=e i0 fP
abbrev ptB:=m (c L1 fV) (g AZ AZ)
abbrev L2:=a fK fK
abbrev L3:=d dY dY
abbrev j9:=d aG aG
abbrev ptC:=h j9 xL
abbrev m9:=c jZ jZ
abbrev A0:=e bP j9
abbrev sL:=d aC aC
abbrev fW:=e aC sL
abbrev nA:=m A0 fW
abbrev ptD:=c nA (b (ml 7 15 0 21 12 0) (a lJ g4))
abbrev ptE:=a (c (p L2 (p (ml 3 26 0 36 14 0) (h L3 ptC))) (a m9 m9)) (g ptD ptD)
abbrev ptF:=l (f ptB ptB) ptE
abbrev A1:=a a4 a4
abbrev L4:=a (a A1 A1) aK
abbrev A2:=d aH aH
abbrev ptG:=c wY A2
abbrev ptH:=d rE rE
abbrev ptI:=m ptG (c ptH ptH)
abbrev sM:=d lV lV
abbrev ptJ:=T 0 bH bH
abbrev ptK:=a (f a2 b5) (a a2 (a aE ptJ))
abbrev kA:=e aG j9
abbrev kB:=n bP kA
abbrev A3:=a nA nA
abbrev ptL:=q (l (e Hf (d L4 L4)) (a (h fV ptI) (c sM sM))) (c (E 2 L4 (B 2 (ml 4 58 0 48 46 0) (r ptK ptK))) (e Hf (a (a fP (a kB kB)) A3)))
abbrev L5:=a bO cT
abbrev L6:=a Ac (a L5 L5)
abbrev L7:=H 3 d6 pI
abbrev ptM:=a L7 A2
abbrev ptN:=a (a (h dH ptM) sM) (a sM sM)
abbrev ptO:=p L6 ptN
abbrev ptP:=ml 3 116 0 165 61 0
abbrev ptQ:=d L6 L6
abbrev ptR:=e (ml 2 13 0 10 8 0) mN
abbrev ptS:=ml 3 14 0 28 0 1
abbrev L8:=b ptS ptS
abbrev ptT:=a ptR L8
abbrev ptU:=a a4 eZ
abbrev L9:=d ptU ptU
abbrev Ma:=c L9 L9
abbrev fX:=g j9 j9
abbrev Mb:=m Gb fX
abbrev ptV:=g (p rR Mb) m9
abbrev kC:=n i0 (e aA pqL)
abbrev nB:=g ptV kC
abbrev Mc:=s (c (e ptT L9) Ma) nB
abbrev A4:=e aA fV
abbrev qJM:=K 167 (I 82 (K 43 (K 21 (K 9 (I 6 (K 6 (k (k (k qI8 (N (V KW))) (N (V (U (d KW KW))))) (N (U (V (U (d pqI pqI)))))) (N (U (V (U (y pqK pqK)))))) (N (U (V K2)))) (N (U (V K8)))) (N (U (V (C 9 (B 6 pq2 pq2) K8))))) (N (U (V (C 22 (C 9 (A 6 K2 K2) K8) (C 12 (D 6 (j pq6 pq6) (a (h pq9 pq9) (d Lf Lf))) (A 6 prB prB))))))) (N (U (C 41 psB psB)))) (N (U (V (B 83 (F 42 (C 21 psI psI) (C 21 (C 12 psH (A 6 (h sJ sJ) (c (D 6 (b AQ LR) (h psM (o AR (h psN (o KF (h AD (g pX AS))))))) psO))) (C 9 (v psX psX) (C 9 psG (y LK LM))))) (B 41 (F 21 (C 9 ps4 (v ps9 (c LX (b ptA (b ptA (ml 9 105 0 0 105 0)))))) (C 9 ps4 (v ps9 ps3))) (C 21 (A 10 (F 5 ptF ptF) (z ptL ptL)) (C 12 (l (l ptO (p ptP ptO)) (c (p ptP ptN) (c ptQ ptQ))) (A 6 (h Mc Mc) (h Mc (c (h r6 ptV) (m (e i0 fV) (g A4 A4))))))))))))
abbrev nC:=m A0 fX
abbrev A5:=a nC nC
abbrev Md:=a A5 A5
abbrev Me:=h nC (a Gc (b (ml 6 7 0 7 0 5) y6))
abbrev a9:=a aB aB
abbrev ptW:=f a9 (f aB L0)
abbrev ptX:=u ptW ptW
abbrev ptY:=C 4 (h Md (h A5 Me)) (q ptX ptX)
abbrev Mf:=f a9 (f aB phW)
abbrev A6:=a a9 ps7
abbrev Mg:=a Mf A6
abbrev Mh:=u Mg Mg
abbrev Mi:=a eJ qV
abbrev ptZ:=a bM (a rA rA)
abbrev pt0:=m e1 x4
abbrev pt1:=f bN (a pt0 dZ)
abbrev Mj:=f (r rD rD) (f ptZ (f bM pt1))
abbrev Mk:=f mR mQ
abbrev Ml:=f mO jS
abbrev pt2:=a bZ bZ
abbrev pt3:=a (n bF dI) dZ
abbrev Mm:=f (u q8 q8) (f zJ (f e8 (f fE pt3)))
abbrev Mn:=e (ml 2 52 0 16 44 0) (a mD mD)
abbrev Mo:=d zK d9
abbrev A7:=C 12 (D 9 (e Mi (d Mi Mi)) (D 6 Mj (o Mj Mj))) (B 9 (c (f (q bZ Mk) (c Ml bZ)) (c pt2 pt2)) (l (y Mm Mm) (d Mm (a (a Mn Mn) (a Mn (a (Y 13 0 0 c3 (U Mo)) (e (ml 2 28 0 8 24 0) (a jK jK))))))))
abbrev pt4:=p mJ (j (a (a (f dI ID) fE) e8) (u jQ jQ))
abbrev hS:=a L2 L2
abbrev A8:=a pF a4
abbrev Mp:=a a9 (a aB (a g6 aA))
abbrev pt5:=c (h hS (h aB (h fK A8))) Mp
abbrev pt6:=ml 2 52 0 78 13 0
abbrev pt7:=ml 2 13 0 20 3 0
abbrev pt8:=d pt7 pt7
abbrev A9:=a (a pW b4) pt8
abbrev pt9:=ml 2 27 0 44 5 0
abbrev Ba:=a (d pt6 pt6) (a A9 (d pt9 pt9))
abbrev puA:=a c3 c3
abbrev puB:=a puA (a c3 (a mN a2))
abbrev Mq:=a eH eH
abbrev sN:=a Mq Mq
abbrev Bb:=a i8 a2
abbrev puC:=d (ml 2 105 0 42 84 0) (a sN (a c3 Bb))
abbrev puD:=b (h pt4 pt5) (a (e Ba (d puB puB)) (c puC puC))
abbrev puE:=j m1 pcB
abbrev puF:=c A8 lR
abbrev puG:=h fT (h eM puF)
abbrev kD:=d bP aG
abbrev Mr:=g kD kD
abbrev sO:=ml 2 6 0 2 5 0
abbrev nD:=d sO Jh
abbrev nE:=w nD j9
abbrev puH:=a (a kA Mr) (a nE fX)
abbrev Bc:=n bP fX
abbrev nF:=a nE Bc
abbrev puI:=a (a nE nE) nF
abbrev puJ:=a (a puH puH) (a dM puI)
abbrev puK:=b puJ puJ
abbrev sP:=f dJ mQ
abbrev hT:=a mN mN
abbrev puL:=a dJ (a hT hE)
abbrev puM:=e sP (d puL puL)
abbrev Ms:=B 1 puM puM
abbrev puN:=C 21 A7 (C 9 (D 6 puD puD) (A 4 (e (h (j fT (j eM puE)) puG) puK) (D 2 Ms Ms)))
abbrev puO:=C 84 (C 42 (C 21 (B 7 (A 7 ptY ptY) (C 4 (E 2 Mg Mh) (q Mh Mh))) A7) puN) (C 42 (C 21 A7 A7) puN)
abbrev puP:=ml 5 6 1 20 0 0
abbrev puQ:=ml 3 10 0 30 0 0
abbrev puR:=c aC (b puQ puQ)
abbrev puS:=b puR puR
abbrev puT:=n AH puS
abbrev Mt:=b AJ AJ
abbrev puU:=x Mt (d zE mT)
abbrev puV:=ml 7 16 0 7 15 0
abbrev Mu:=ml 2 4 0 0 4 0
abbrev kE:=e Mu bB
abbrev hU:=b cG kE
abbrev puW:=f hU hU
abbrev puX:=a hU (x dE dE)
abbrev sQ:=w gB dE
abbrev nG:=d cX cX
abbrev puY:=n sQ nG
abbrev puZ:=G 3 (w (H 1 (d puP m6) (b (ml 6 8 1 35 0 0) prT)) (d puT puT)) (l (a puU puU) (o (b puV puV) (e (f puW puX) (a puY puY))))
abbrev pu0:=z puZ puZ
abbrev pu1:=ml 4 6 1 15 0 0
abbrev pu2:=b pu1 r3
abbrev pu3:=O 1 zS pu2
abbrev nH:=ml 7 7 0 7 0 6
abbrev pu4:=b nH nH
abbrev pu5:=m (u pu3 pu3) (b (e gT kB) (b nH pu4))
abbrev sR:=x AH j5
abbrev Bd:=x sR sR
abbrev pu6:=ml 5 6 0 25 1 0
abbrev pu7:=r (j pu5 pu5) (f (n sR Bd) (m (d (w pK (b pu6 pu6)) sR) Bd))
abbrev Mv:=ml 3 12 0 12 0 2
abbrev Mw:=b LA x1
abbrev pu8:=x (w sO (e Gu Mw)) (b Au Au)
abbrev pu9:=ml 4 5 0 16 1 0
abbrev pvA:=m (b (w i6 (b pu9 pu9)) po4) puS
abbrev pvB:=F 2 (g (d (e (y Mv Lb) (T 0 dL dL)) sD) (d sD sD)) (q (m pu8 (w Ll pu8)) (u pvA pvA))
abbrev pvC:=F 20 (F 10 pu0 pu0) (C 10 (t pu7 pu7) (t pvB pvB))
abbrev sS:=T 1 aD pcK
abbrev Mx:=a sS eH
abbrev Be:=a eH a2
abbrev My:=f dI pjW
abbrev pvD:=f rH rH
abbrev pvE:=j My pvD
abbrev pvF:=g AG AG
abbrev pvG:=a pvF pvF
abbrev Mz:=b pvG pvG
abbrev Bf:=a mT (Z 12 0 0 (U (V (U iO))) mU)
abbrev Bg:=S 0 Bf Bf
abbrev MA:=d j7 j7
abbrev pvH:=b AF AF
abbrev pvI:=g cZ cZ
abbrev pvJ:=d sB sB
abbrev pvK:=n (o pvI Lx) pvJ
abbrev pvL:=a (n Lx pvJ) (d Mz Mz)
abbrev MB:=A 6 (A 6 prS (h pvK pvK)) (h pvL pvL)
abbrev Bh:=f c3 (f hD gV)
abbrev pvM:=r Bh Bh
abbrev pvN:=a AL AL
abbrev pvO:=C 12 (d (h (c (j AK (f l7 wH)) prQ) (q Bh pvM)) (a (a pvN pvN) prL)) MB
abbrev MC:=a mC cF
abbrev pvP:=f MC I8
abbrev MD:=ml 4 13 0 13 0 3
abbrev pvQ:=b MD MD
abbrev ME:=d Kg Kg
abbrev MF:=S 0 ME ME
abbrev pvR:=f MC q6
abbrev MG:=S 0 vZ bH
abbrev fY:=ml 2 53 0 53 0 1
abbrev pvS:=d I7 AX
abbrev pvT:=S 0 mT ME
abbrev pvU:=a Bg (a pvT MF)
abbrev pvV:=a (m b8 g4) fC
abbrev pvW:=a (g pe7 (c g2 g2)) (b (ml 13 16 0 0 0 13) (ml 13 16 0 0 16 0))
abbrev pvX:=e fY (e fY ps0)
abbrev pvY:=c pvX (b (ml 10 53 0 0 53 0) (ml 10 53 0 0 0 10))
abbrev pvZ:=g (c (c (c (j (h qJ v3) (j qJ (c (j o8 wK) H5))) (a pvV IM)) (a pvW pgV)) (a l1 l1)) (g (c pvY pvY) (c (c l6 (e fY (e fY (e fY (e fY (e fY pvX)))))) (b (ml 18 53 0 0 53 0) (ml 18 53 0 0 0 18))))
abbrev pv0:=E 1 w6 gV
abbrev pv1:=f fI (E 1 w6 pv0)
abbrev pv2:=ml 4 105 0 315 0 1
abbrev pv3:=a (a (X 12 0 0 (V gS) gS) (e sO Mw)) (b (ml 4 16 0 48 0 1) (ml 4 16 0 48 4 0))
abbrev MH:=a pv3 pv3
abbrev MI:=a (a MH MH) (a MH (e (ml 2 54 0 18 45 0) (b LC pr0)))
abbrev pv4:=ml 4 53 0 159 0 1
abbrev pv5:=a pl7 (b pv4 pv4)
abbrev Bi:=a (d pv5 pv5) (a (d zX zX) (a Jv (a Jz (a J9 Jw))))
abbrev pv6:=c (d (a (f zX (f q0 pv1)) (b pv2 pv2)) MI) (e MI (c Bi Bi))
abbrev MJ:=d q2 pkG
abbrev pv7:=c (c MJ MJ) (c MJ (e q2 (e q2 (d zZ (b zZ zZ)))))
abbrev pv8:=ml 6 210 0 24 206 0
abbrev pv9:=f bN Jc
abbrev MK:=f bM pv9
abbrev Bj:=Z 2 0 0 (U (V (U bA))) aN
abbrev pwA:=O 1 Bj (x e1 pgH)
abbrev ML:=Z 1 0 0 (V (U fH)) (U (V (U fH)))
abbrev nI:=n Mu bV
abbrev nJ:=b fO (g g7 nI)
abbrev sT:=e eX bU
abbrev MM:=ml 5 9 0 18 0 3
abbrev MN:=e HS (m sT (b MM (b MM MM)))
abbrev pwB:=c (m (B 1 jM pwA) (m ML nJ)) MN
abbrev pwC:=f pwB pwB
abbrev Bk:=m aF aS
abbrev pwD:=b (ml 3 9 0 3 8 0) Bk
abbrev Bl:=d eS m0
abbrev pwE:=c (m pu2 (d pwD Bl)) MA
abbrev pwF:=a fR fR
abbrev pwG:=a (S 0 dL fR) pwF
abbrev pwH:=ml 3 27 0 6 25 0
abbrev nK:=ml 5 5 0 15 0 2
abbrev pwI:=X 6 0 0 (V gR) gR
abbrev Bm:=n a1 pwI
abbrev aY:=b nK (w pR Bm)
abbrev pwJ:=a c4 (m a3 c4)
abbrev pwK:=b iF pwJ
abbrev pwL:=a (n a7 (a aY aY)) pwK
abbrev pwM:=j (j pwC pwC) (a (f pwE pwE) (c (d pwG pwG) (e pwH pwL)))
abbrev Bn:=b LU LU
abbrev Bo:=b Bn Bn
abbrev nL:=b eM eM
abbrev sU:=b cM cM
abbrev pwN:=O 3 (d cJ cJ) (y jM (o jM pp3))
abbrev pwO:=c Jk aB
abbrev pwP:=a pwO pwO
abbrev Bp:=b pwP pwP
abbrev pwQ:=ml 2 4 0 0 0 2
abbrev MO:=n pwQ bV
abbrev Bq:=g MO MO
abbrev Br:=b Bq Bq
abbrev pwR:=a Bq Bq
abbrev pwS:=ml 2 6 0 0 0 2
abbrev pwT:=e pwS aW
abbrev pwU:=a pwT pwT
abbrev MP:=x rZ rZ
abbrev pwV:=c qR aC
abbrev pwW:=q (h Bo (h hR (h nL (h sU pwN)))) (j Bp (a (a (n (O 2 pnT pp2) Br) (b pwR pwR)) (a (b pwU pwU) (m MP (b pwV pwV)))))
abbrev pwX:=t pwW pwW
abbrev pwY:=B 10 (A 6 pwM pwM) pwX
abbrev pwZ:=f aJ Lt
abbrev MQ:=f fJ pwZ
abbrev MR:=a jR jR
abbrev pw0:=a MR MR
abbrev pw1:=ml 3 105 0 15 100 0
abbrev MS:=a (a pi1 aJ) l6
abbrev nM:=b pw1 MS
abbrev Bs:=a m7 fR
abbrev Bt:=a Bs fQ
abbrev nN:=Z 6 0 0 (U (V (U gR))) dL
abbrev pw2:=a j7 (S 0 hP nN)
abbrev Bu:=a eN aL
abbrev pw3:=a Bu aJ
abbrev sV:=d aL aL
abbrev pw4:=a (H 3 bB pI) Zx
abbrev pw5:=h peV (h sV pw4)
abbrev MT:=a mW mW
abbrev pw6:=a MT MT
abbrev pw7:=d sK AU
abbrev pw8:=a (a Bs Bs) pw7
abbrev Bv:=b (ml 3 27 0 0 0 3) (ml 3 27 0 0 27 0)
abbrev MU:=d Bv Bv
abbrev pw9:=e rD (d JW JW)
abbrev pxA:=j (b pt4 (c Mp Mp)) (B 1 pw9 pw9)
abbrev pxB:=D 5 pxA pxA
abbrev Bw:=a x9 cT
abbrev pxC:=h j9 L7
abbrev pxD:=a pxC dH
abbrev pxE:=d a9 a9
abbrev pxF:=h pxE (h eK pxD)
abbrev MV:=a sN (a hT Be)
abbrev pxG:=l (h (a dM dM) (h dM (p Bw pxD))) (c pxF (b (ml 4 105 0 76 86 0) (c MV MV)))
abbrev pxH:=s wI gC
abbrev MW:=c fK fK
abbrev Bx:=b MW MW
abbrev pxI:=d Bx Bx
abbrev MX:=e aB (e c1 (c dM dM))
abbrev pxJ:=h MX nB
abbrev pxK:=C 9 (B 6 pxG pxG) (A 6 (a (c (d (o (ml 6 26 0 72 14 0) (a (a pxH cM) eM)) (a Bx Bx)) (a pxI pxI)) (b MX MX)) (o pxJ pxJ))
abbrev pxL:=j MW puE
abbrev nO:=b kA ppG
abbrev By:=n JS (g nO nO)
abbrev MY:=b KQ KQ
abbrev sW:=b yN fW
abbrev MZ:=ml 3 14 0 9 11 0
abbrev M0:=a pF c7
abbrev M1:=o MZ M0
abbrev M2:=g fV fV
abbrev pxM:=ml 9 27 0 0 0 9
abbrev pxN:=ml 9 27 0 0 27 0
abbrev pxO:=b pxM pxN
abbrev pxP:=p gF (h jL (a (p gE dS) bJ))
abbrev M3:=p gF pxP
abbrev pxQ:=b j3 j3
abbrev M4:=e iM d7
abbrev pxR:=e j1 (e iM M4)
abbrev pxS:=b (ml 7 15 0 15 0 6) (b jB pxR)
abbrev pxT:=b eI (b eI eI)
abbrev M5:=g (c (d M3 pxQ) pxS) pxT
abbrev pxU:=b e6 pxQ
abbrev pxV:=C 12 (A 6 (c (d (j pxL pxL) Bp) (d Bp Bp)) (h (G 3 (c By By) (l (n MY (b yN (b peN sW))) (p (a x2 cM) (n pp4 (a nO nO))))) (b (m (c M1 fV) M2) (c (e eB pw7) (b pxM pxO))))) (A 6 (h M5 M5) (h M5 (s pxT (c (d M3 pxU) pxS))))
abbrev pxW:=C 175 (B 15 (A 80 (F 40 pvC pvC) (C 41 (C 18 (C 12 (h (d (h (q Mx (r Mx Mx)) (l Be pvE)) (a Lv (a prH Mz))) (h (d sC (e pf0 Bg)) (h (d MA MA) (d (c q7 pO) pvH)))) MB) pvO) (C 23 pvO (C 11 MB (y (A 4 (d (q pvP pvP) (a Bg (a (d pvQ pvQ) MF))) (d (q pvR pvR) (a Bg (a Bf (a Kv Kv))))) (e (r (a (j cY (a (j aD MG) a5)) (d fY fY)) (f pvS (f Mo (a (a (Z 0 0 1 (V l2) (U e1)) k9) bK)))) (a pvU pvU))))))) (W (t pvZ pvZ) (l (r pv6 pv6) (l (b (ml 14 210 0 210 195 0) (a pv7 pv7)) (l (e MI Bi) (l Bi (o pv8 (o pv8 (l (a qV (d fU fU)) (f Lz (f mF MK))))))))))) (C 86 (C 45 (D 22 pwY pwY) (D 20 (B 10 (C 10 (y (f MQ JV) (a (h pw0 (o (ml 3 53 0 12 49 0) pkQ)) nM)) (t (E 5 (a Lr (a Bt pw2)) (h (u pw3 pw3) pw5)) (E 5 (a pw6 pw8) (h (a (a (a (u b7 b7) i1) peL) MU) (a (a (a (o rM gC) i1) sV) MU))))) pwX) (D 10 pxB pxB))) (B 44 (A 21 pxK pxK) (A 22 pxV pxV)))
lemma qJ9:M 2 2 1 0 0 0 2 1 232 0 0:=R rfl
lemma qKA:M 2 2 1 0 0 0 2 1 232 0 1:=R rfl
lemma qKB:M 2 2 1 0 0 0 2 1 234 0 0:=R rfl
lemma qKC:M 2 2 1 0 0 0 2 1 234 0 1:=R rfl
lemma qKD:M 2 2 1 0 0 0 2 1 236 0 0:=R rfl
lemma qKE:M 2 2 1 0 0 0 2 1 236 0 1:=R rfl
lemma qKF:M 2 2 1 0 0 0 2 1 238 0 0:=R rfl
lemma qKG:M 2 2 1 0 0 0 2 1 238 0 1:=R rfl
lemma qKH:M 2 2 1 0 0 0 2 1 240 0 0:=R rfl
lemma qKI:M 2 2 1 0 0 0 2 1 240 0 1:=R rfl
lemma qKJ:M 2 2 1 0 0 0 2 1 242 0 0:=R rfl
lemma qKK:M 2 2 1 0 0 0 2 1 242 0 1:=R rfl
lemma qKL:M 3 2 1 0 0 0 3 1 244 0 0:=R rfl
lemma qKM:M 3 2 1 0 0 0 3 1 244 0 1:=R rfl
lemma qKN:M 3 2 1 0 0 0 3 1 247 0 0:=R rfl
lemma qKO:M 3 2 1 0 0 0 3 1 247 0 1:=R rfl
lemma qKP:M 2 2 1 0 0 0 2 1 250 0 0:=R rfl
lemma qKQ:M 2 2 1 0 0 0 2 1 250 0 1:=R rfl
lemma qKR:M 2 2 1 0 0 0 2 1 252 0 0:=R rfl
lemma qKS:M 2 2 1 0 0 0 2 1 252 0 1:=R rfl
lemma qKT:M 2 2 1 0 0 0 2 1 254 0 0:=R rfl
lemma qKU:M 2 2 1 0 0 0 2 1 254 0 1:=R rfl
lemma qKV:M 3 2 1 0 0 0 3 1 256 0 0:=R rfl
lemma qKW:M 3 2 1 0 0 0 3 1 256 0 1:=R rfl
lemma qKX:M 2 2 1 0 0 0 2 1 259 0 0:=R rfl
lemma qKY:M 2 2 1 0 0 0 2 1 259 0 1:=R rfl
lemma qKZ:M 2 2 1 0 0 0 2 1 261 0 0:=R rfl
lemma qK0:M 2 2 1 0 0 0 2 1 261 0 1:=R rfl
lemma qK1:M 2 2 1 0 0 0 2 1 263 0 0:=R rfl
lemma qK2:M 2 2 1 0 0 0 2 1 263 0 1:=R rfl
lemma qK3:M 2 2 1 0 0 0 2 1 265 0 0:=R rfl
lemma qK4:M 2 2 1 0 0 0 2 1 265 0 1:=R rfl
lemma qK5:M 2 2 1 0 0 0 2 1 267 0 0:=R rfl
lemma qK6:M 2 2 1 0 0 0 2 1 267 0 1:=R rfl
lemma qK7:M 2 2 1 0 0 0 2 1 269 0 0:=R rfl
lemma qK8:M 2 2 1 0 0 0 2 1 269 0 1:=R rfl
lemma qK9:M 2 2 1 0 0 0 2 1 271 0 0:=R rfl
lemma qLA:M 2 2 1 0 0 0 2 1 271 0 1:=R rfl
lemma qLB:M 2 2 1 0 0 0 2 1 273 0 0:=R rfl
lemma qLC:M 2 2 1 0 0 0 2 1 273 0 1:=R rfl
lemma qLD:M 2 2 1 0 0 0 2 1 275 0 0:=R rfl
lemma qLE:M 2 2 1 0 0 0 2 1 275 0 1:=R rfl
lemma qLF:M 3 2 1 0 0 0 3 1 277 0 0:=R rfl
lemma qLG:M 3 2 1 0 0 0 3 1 277 0 1:=R rfl
lemma qLH:M 3 2 1 0 0 0 3 1 280 0 0:=R rfl
lemma qLI:M 3 2 1 0 0 0 3 1 280 0 1:=R rfl
lemma qLJ:M 2 2 1 0 0 0 2 1 283 0 0:=R rfl
lemma qLK:M 2 2 1 0 0 0 2 1 283 0 1:=R rfl
lemma qLL:M 1 2 4 0 2 2 0 1 285 0 0:=P rfl
lemma qLM:M 2 2 1 0 0 0 2 1 286 0 0:=R rfl
lemma qLN:M 2 2 1 0 0 0 2 1 286 0 1:=R rfl
lemma qLO:M 3 2 1 0 0 0 3 1 288 0 0:=R rfl
lemma qLP:M 3 2 1 0 0 0 3 1 288 0 1:=R rfl
abbrev pxX:=ml 2 32 0 32 0 1
abbrev Bz:=a (a gN Ih) (d pxX pxX)
lemma qLQ:M 3 2 1 0 0 0 3 1 291 0 0:=R rfl
lemma qLR:M 3 2 1 0 0 0 3 1 291 0 1:=R rfl
lemma qLS:M 2 2 1 0 0 0 2 1 294 0 0:=R rfl
lemma qLT:M 2 2 1 0 0 0 2 1 294 0 1:=R rfl
lemma qLU:M 2 2 1 0 0 0 2 1 296 0 0:=R rfl
lemma qLV:M 2 2 1 0 0 0 2 1 296 0 1:=R rfl
lemma qLW:M 2 2 1 0 0 0 2 1 298 0 0:=R rfl
lemma qLX:M 2 2 1 0 0 0 2 1 298 0 1:=R rfl
lemma qLY:M 3 2 1 0 0 0 3 1 300 0 0:=R rfl
lemma qLZ:M 3 2 1 0 0 0 3 1 300 0 1:=R rfl
lemma qL0:M 2 2 1 0 0 0 2 1 303 0 0:=R rfl
lemma qL1:M 2 2 1 0 0 0 2 1 303 0 1:=R rfl
lemma qL2:M 2 2 1 0 0 0 2 1 305 0 0:=R rfl
lemma qL3:M 2 2 1 0 0 0 2 1 305 0 1:=R rfl
lemma qL4:M 2 2 1 0 0 0 2 1 307 0 0:=R rfl
lemma qL5:M 2 2 1 0 0 0 2 1 307 0 1:=R rfl
lemma qL6:M 3 2 1 0 0 0 3 1 309 0 0:=R rfl
lemma qL7:M 3 2 1 0 0 0 3 1 309 0 1:=R rfl
lemma qL8:M 2 2 1 0 0 0 2 1 312 0 0:=R rfl
lemma qL9:M 2 2 1 0 0 0 2 1 312 0 1:=R rfl
lemma qMA:M 2 2 1 0 0 0 2 1 314 0 0:=R rfl
lemma qMB:M 2 2 1 0 0 0 2 1 314 0 1:=R rfl
lemma qMC:M 2 2 1 0 0 0 2 1 316 0 0:=R rfl
lemma qMD:M 2 2 1 0 0 0 2 1 316 0 1:=R rfl
lemma qME:M 3 2 1 0 0 0 3 1 318 0 0:=R rfl
lemma qMF:M 3 2 1 0 0 0 3 1 318 0 1:=R rfl
abbrev M6:=b (ml 4 30 0 0 30 0) (ml 4 30 0 0 0 4)
lemma qMI:M 2 2 1 0 0 0 2 1 321 0 0:=R rfl
lemma qMJ:M 2 2 1 0 0 0 2 1 321 0 1:=R rfl
lemma qMK:M 2 2 1 0 0 0 2 1 323 0 0:=R rfl
lemma qML:M 2 2 1 0 0 0 2 1 323 0 1:=R rfl
lemma qMM:M 2 2 1 0 0 0 2 1 325 0 0:=R rfl
lemma qMN:M 2 2 1 0 0 0 2 1 325 0 1:=R rfl
lemma qMO:M 2 2 1 0 0 0 2 1 327 0 0:=R rfl
lemma qMP:M 2 2 1 0 0 0 2 1 327 0 1:=R rfl
lemma qMQ:M 2 2 1 0 0 0 2 1 329 0 0:=R rfl
lemma qMR:M 2 2 1 0 0 0 2 1 329 0 1:=R rfl
lemma qMS:M 2 2 1 0 0 0 2 1 331 0 0:=R rfl
lemma qMT:M 2 2 1 0 0 0 2 1 331 0 1:=R rfl
lemma qMU:M 3 2 1 0 0 0 3 1 333 0 0:=R rfl
lemma qMV:M 3 2 1 0 0 0 3 1 333 0 1:=R rfl
lemma qMW:M 2 2 1 0 0 0 2 1 336 0 0:=R rfl
lemma qMX:M 2 2 1 0 0 0 2 1 336 0 1:=R rfl
lemma qMY:M 2 2 1 0 0 0 2 1 338 0 0:=R rfl
lemma qMZ:M 2 2 1 0 0 0 2 1 338 0 1:=R rfl
lemma qM0:M 2 2 1 0 0 0 2 1 340 0 0:=R rfl
lemma qM1:M 2 2 1 0 0 0 2 1 340 0 1:=R rfl
lemma qM2:M 3 2 1 0 0 0 3 1 342 0 0:=R rfl
lemma qM3:M 3 2 1 0 0 0 3 1 342 0 1:=R rfl
lemma qM4:M 2 2 1 0 0 0 2 1 345 0 0:=R rfl
lemma qM5:M 2 2 1 0 0 0 2 1 345 0 1:=R rfl
lemma qM6:M 1 2 4 0 2 2 0 1 347 0 0:=P rfl
lemma qM7:M 2 2 1 0 0 0 2 1 348 0 0:=R rfl
lemma qM8:M 2 2 1 0 0 0 2 1 348 0 1:=R rfl
lemma qM9:M 3 2 1 0 0 0 3 1 350 0 0:=R rfl
lemma qNA:M 3 2 1 0 0 0 3 1 350 0 1:=R rfl
abbrev hV:=ml 2 31 0 31 0 1
abbrev M7:=d hV hV
abbrev M8:=a (a i8 cC) M7
abbrev pxY:=ml 2 62 0 62 0 1
abbrev pxZ:=b (ml 5 30 0 0 0 5) (ml 5 30 0 0 30 0)
abbrev M9:=ml 5 15 0 0 15 0
abbrev nP:=b (ml 5 15 0 0 0 5) M9
abbrev Na:=a jA jA
abbrev kF:=a pS aR
abbrev dO:=b (ml 3 30 0 0 0 3) (ml 3 30 0 0 30 0)
abbrev BA:=b (ml 3 31 0 0 0 3) (ml 3 31 0 0 31 0)
abbrev px0:=d o6 o6
abbrev px1:=a bL px0
abbrev Nb:=j (l (a Na Na) (c (a kF dO) (b (ml 4 60 0 0 60 0) (ml 4 60 0 0 0 4)))) (a (j eI (g plE Is)) (c BA (c M7 (e hV (e hV (e hV (e hV (e hV (e hV px1)))))))))
abbrev BB:=b (ml 13 30 0 0 0 13) (ml 13 30 0 0 30 0)
abbrev px2:=a dS iL
abbrev px3:=t (b (ml 13 60 0 0 0 13) (ml 13 60 0 0 60 0)) (t BB (t l0 (c (j (c px2 bI) (F 1 AE AE)) (m y6 pnB))))
abbrev qNQ:=K 10 (K 5 (K 5 (I 1 (i (k (i (k (k (i qJ9 qKA) (k (i qKB qKC) (k (i qKD qKE) (k (i qKF qKG) (i qKH qKI))))) (k (k (i qKJ qKK) (i qKL qKM)) (k (i qKN qKO) (k (i qKP qKQ) (k (i qKR qKS) (k (i qKT qKU) (i qKV qKW))))))) (N (U (V z9)))) (k (i (k (k (i qKX qKY) (i qKZ qK0)) (k (i qK1 qK2) (k (i qK3 qK4) (k (i qK5 qK6) (k (i qK7 qK8) (i qK9 qLA)))))) (N (U (V a5)))) (k (i (k (i qLB qLC) (k (i qLD qLE) (i qLF qLG))) (N (U (V aE)))) (k (i (i qLH qLI) (N (U (V aN)))) (k (i (i qLJ qLK) (N (U bG))) (k qLL (i (k (i qLM qLN) (i qLO qLP)) (N (U (V aV)))))))))) (N (U (V Bz)))) (I 1 (i (k (k (i qLQ qLR) (k (i qLS qLT) (k (i qLU qLV) (k (i qLW qLX) (i qLY qLZ))))) (k (k (i qL0 qL1) (k (i qL2 qL3) (i qL4 qL5))) (k (i qL6 qL7) (k (i qL8 qL9) (k (i qMA qMB) (k (i qMC qMD) (i qME qMF))))))) (N (U (V M6)))) (I 1 (i (k (k (i qMI qMJ) (i qMK qML)) (k (i qMM qMN) (k (i qMO qMP) (k (i qMQ qMR) (k (i qMS qMT) (i qMU qMV)))))) (N (U (V hB)))) (K 1 (k (i (k (i qMW qMX) (k (i qMY qMZ) (i qM0 qM1))) (N (U (V aD)))) (k (i (i qM2 qM3) (N (U (V aN)))) (k (i (i qM4 qM5) (N (U bG))) (k qM6 (i (k (i qM7 qM8) (i qM9 qNA)) (N (U (V aV)))))))) (N (U (V (a v9 e9)))))))) (N (U (V (z (a M8 (d pxY pxY)) (t (b (ml 5 60 0 0 0 5) (ml 5 60 0 0 60 0)) (t pxZ (t nP (l (f v9 v9) (a gA bI)))))))))) (N (U (V Nb)))) (N (U (V (z px3 px3))))
lemma qNR:M 3 2 1 0 0 0 3 1 353 0 0:=R rfl
lemma qNS:M 3 2 1 0 0 0 3 1 353 0 1:=R rfl
lemma qNT:M 2 2 1 0 0 0 2 1 356 0 0:=R rfl
lemma qNU:M 2 2 1 0 0 0 2 1 356 0 1:=R rfl
lemma qNV:M 2 2 1 0 0 0 2 1 358 0 0:=R rfl
lemma qNW:M 2 2 1 0 0 0 2 1 358 0 1:=R rfl
lemma qNX:M 2 2 1 0 0 0 2 1 360 0 0:=R rfl
lemma qNY:M 2 2 1 0 0 0 2 1 360 0 1:=R rfl
lemma qNZ:M 3 2 1 0 0 0 3 1 362 0 0:=R rfl
lemma qN0:M 3 2 1 0 0 0 3 1 362 0 1:=R rfl
lemma qN1:M 2 2 1 0 0 0 2 1 365 0 0:=R rfl
lemma qN2:M 2 2 1 0 0 0 2 1 365 0 1:=R rfl
lemma qN3:M 2 2 1 0 0 0 2 1 367 0 0:=R rfl
lemma qN4:M 2 2 1 0 0 0 2 1 367 0 1:=R rfl
lemma qN5:M 2 2 1 0 0 0 2 1 369 0 0:=R rfl
lemma qN6:M 2 2 1 0 0 0 2 1 369 0 1:=R rfl
lemma qN7:M 3 2 1 0 0 0 3 1 371 0 0:=R rfl
lemma qN8:M 3 2 1 0 0 0 3 1 371 0 1:=R rfl
lemma qN9:M 2 2 1 0 0 0 2 1 374 0 0:=R rfl
lemma qOA:M 2 2 1 0 0 0 2 1 374 0 1:=R rfl
lemma qOB:M 1 2 4 0 2 2 0 1 376 0 0:=P rfl
lemma qOC:M 2 2 1 0 0 0 2 1 377 0 0:=R rfl
lemma qOD:M 2 2 1 0 0 0 2 1 377 0 1:=R rfl
lemma qOE:M 3 2 1 0 0 0 3 1 379 0 0:=R rfl
lemma qOF:M 3 2 1 0 0 0 3 1 379 0 1:=R rfl
lemma qOG:M 3 2 1 0 0 0 3 1 382 0 0:=R rfl
lemma qOH:M 3 2 1 0 0 0 3 1 382 0 1:=R rfl
lemma qOI:M 2 2 1 0 0 0 2 1 385 0 0:=R rfl
lemma qOJ:M 2 2 1 0 0 0 2 1 385 0 1:=R rfl
lemma qOK:M 2 2 1 0 0 0 2 1 387 0 0:=R rfl
lemma qOL:M 2 2 1 0 0 0 2 1 387 0 1:=R rfl
lemma qOM:M 2 2 1 0 0 0 2 1 389 0 0:=R rfl
lemma qON:M 2 2 1 0 0 0 2 1 389 0 1:=R rfl
lemma qOO:M 2 2 1 0 0 0 2 1 391 0 0:=R rfl
lemma qOP:M 2 2 1 0 0 0 2 1 391 0 1:=R rfl
lemma qOQ:M 2 2 1 0 0 0 2 1 393 0 0:=R rfl
lemma qOR:M 2 2 1 0 0 0 2 1 393 0 1:=R rfl
lemma qOS:M 2 2 1 0 0 0 2 1 395 0 0:=R rfl
lemma qOT:M 2 2 1 0 0 0 2 1 395 0 1:=R rfl
lemma qOU:M 2 2 1 0 0 0 2 1 397 0 0:=R rfl
lemma qOV:M 2 2 1 0 0 0 2 1 397 0 1:=R rfl
lemma qOW:M 3 2 1 0 0 0 3 1 399 0 0:=R rfl
lemma qOX:M 3 2 1 0 0 0 3 1 399 0 1:=R rfl
lemma qOY:M 3 2 1 0 0 0 3 1 402 0 0:=R rfl
lemma qOZ:M 3 2 1 0 0 0 3 1 402 0 1:=R rfl
lemma qO0:M 2 2 1 0 0 0 2 1 405 0 0:=R rfl
lemma qO1:M 2 2 1 0 0 0 2 1 405 0 1:=R rfl
lemma qO2:M 1 2 4 0 2 2 0 1 407 0 0:=P rfl
lemma qO3:M 2 2 1 0 0 0 2 1 408 0 0:=R rfl
lemma qO4:M 2 2 1 0 0 0 2 1 408 0 1:=R rfl
lemma qO5:M 3 2 1 0 0 0 3 1 410 0 0:=R rfl
lemma qO6:M 3 2 1 0 0 0 3 1 410 0 1:=R rfl
abbrev px4:=a Gj pl4
abbrev hW:=d Hp Hp
abbrev px5:=e e4 hW
lemma qO7:M 2 2 1 0 0 0 2 1 413 0 0:=R rfl
lemma qO8:M 2 2 1 0 0 0 2 1 413 0 1:=R rfl
lemma qO9:M 2 2 1 0 0 0 2 1 415 0 0:=R rfl
lemma qPA:M 2 2 1 0 0 0 2 1 415 0 1:=R rfl
lemma qPB:M 2 2 1 0 0 0 2 1 417 0 0:=R rfl
lemma qPC:M 2 2 1 0 0 0 2 1 417 0 1:=R rfl
lemma qPD:M 2 2 1 0 0 0 2 1 419 0 0:=R rfl
lemma qPE:M 2 2 1 0 0 0 2 1 419 0 1:=R rfl
lemma qPF:M 3 2 1 0 0 0 3 1 421 0 0:=R rfl
lemma qPG:M 3 2 1 0 0 0 3 1 421 0 1:=R rfl
lemma qPH:M 2 2 1 0 0 0 2 1 424 0 0:=R rfl
lemma qPI:M 2 2 1 0 0 0 2 1 424 0 1:=R rfl
lemma qPJ:M 3 2 1 0 0 0 3 1 426 0 0:=R rfl
lemma qPK:M 3 2 1 0 0 0 3 1 426 0 1:=R rfl
lemma qPL:M 3 2 1 0 0 0 3 1 429 0 0:=R rfl
lemma qPM:M 3 2 1 0 0 0 3 1 429 0 1:=R rfl
lemma qPN:M 2 2 1 0 0 0 2 1 432 0 0:=R rfl
lemma qPO:M 2 2 1 0 0 0 2 1 432 0 1:=R rfl
lemma qPP:M 2 2 1 0 0 0 2 1 434 0 0:=R rfl
lemma qPQ:M 2 2 1 0 0 0 2 1 434 0 1:=R rfl
lemma qPR:M 2 2 1 0 0 0 2 1 436 0 0:=R rfl
lemma qPS:M 2 2 1 0 0 0 2 1 436 0 1:=R rfl
lemma qPT:M 3 2 1 0 0 0 3 1 438 0 0:=R rfl
lemma qPU:M 3 2 1 0 0 0 3 1 438 0 1:=R rfl
lemma qPV:M 2 2 1 0 0 0 2 1 441 0 0:=R rfl
lemma qPW:M 2 2 1 0 0 0 2 1 441 0 1:=R rfl
lemma qPX:M 2 2 1 0 0 0 2 1 443 0 0:=R rfl
lemma qPY:M 2 2 1 0 0 0 2 1 443 0 1:=R rfl
lemma qPZ:M 2 2 1 0 0 0 2 1 445 0 0:=R rfl
lemma qP0:M 2 2 1 0 0 0 2 1 445 0 1:=R rfl
lemma qP1:M 2 2 1 0 0 0 2 1 447 0 0:=R rfl
lemma qP2:M 2 2 1 0 0 0 2 1 447 0 1:=R rfl
lemma qP3:M 2 2 1 0 0 0 2 1 449 0 0:=R rfl
lemma qP4:M 2 2 1 0 0 0 2 1 449 0 1:=R rfl
lemma qP5:M 2 2 1 0 0 0 2 1 451 0 0:=R rfl
lemma qP6:M 2 2 1 0 0 0 2 1 451 0 1:=R rfl
lemma qP7:M 2 2 1 0 0 0 2 1 453 0 0:=R rfl
lemma qP8:M 2 2 1 0 0 0 2 1 453 0 1:=R rfl
lemma qP9:M 2 2 1 0 0 0 2 1 455 0 0:=R rfl
lemma qQA:M 2 2 1 0 0 0 2 1 455 0 1:=R rfl
lemma qQB:M 2 2 1 0 0 0 2 1 457 0 0:=R rfl
lemma qQC:M 2 2 1 0 0 0 2 1 457 0 1:=R rfl
lemma qQD:M 3 2 1 0 0 0 3 1 459 0 0:=R rfl
lemma qQE:M 3 2 1 0 0 0 3 1 459 0 1:=R rfl
lemma qQF:M 2 2 1 0 0 0 2 1 462 0 0:=R rfl
lemma qQG:M 2 2 1 0 0 0 2 1 462 0 1:=R rfl
lemma qQH:M 2 2 1 0 0 0 2 1 464 0 0:=R rfl
lemma qQI:M 2 2 1 0 0 0 2 1 464 0 1:=R rfl
lemma qQJ:M 2 2 1 0 0 0 2 1 466 0 0:=R rfl
lemma qQK:M 2 2 1 0 0 0 2 1 466 0 1:=R rfl
lemma qQL:M 1 2 4 0 2 2 0 1 468 0 0:=P rfl
lemma qQM:M 2 2 1 0 0 0 2 1 469 0 0:=R rfl
lemma qQN:M 2 2 1 0 0 0 2 1 469 0 1:=R rfl
lemma qQO:M 3 2 1 0 0 0 3 1 471 0 0:=R rfl
lemma qQP:M 3 2 1 0 0 0 3 1 471 0 1:=R rfl
abbrev px6:=ml 6 30 0 0 30 0
abbrev px7:=ml 6 30 0 0 0 6
abbrev sX:=b px6 px7
abbrev px8:=a (h o3 Hr) i5
abbrev qQW:=K 6 (K 1 (I 1 (i (k (k (i (k (i qNR qNS) (k (i qNT qNU) (k (i qNV qNW) (k (i qNX qNY) (i qNZ qN0))))) (N (U (V z8)))) (k (i (k (i qN1 qN2) (k (i qN3 qN4) (i qN5 qN6))) (N (U (V aD)))) (k (i (i qN7 qN8) (N (U (V aN)))) (k (i (i qN9 qOA) (N (U bG))) (k qOB (i (k (i qOC qOD) (i qOE qOF)) (N (U (V aV))))))))) (k (i (k (i qOG qOH) (k (i qOI qOJ) (k (i qOK qOL) (k (i qOM qON) (k (i qOO qOP) (i qOQ qOR)))))) (N (U (V cF)))) (k (i (k (i qOS qOT) (k (i qOU qOV) (i qOW qOX))) (N (U (V aE)))) (k (i (i qOY qOZ) (N (U (V aN)))) (k (i (i qO0 qO1) (N (U bG))) (k qO2 (i (k (i qO3 qO4) (i qO5 qO6)) (N (U (V aV)))))))))) (N (U (V (a (a px4 px4) px5))))) (i (K 1 (k (i (k (k (i qO7 qO8) (k (i qO9 qPA) (k (i qPB qPC) (k (i qPD qPE) (i qPF qPG))))) (k (k (i qPH qPI) (i qPJ qPK)) (k (i qPL qPM) (k (i qPN qPO) (k (i qPP qPQ) (k (i qPR qPS) (i qPT qPU))))))) (N (U (V (d G6 G6))))) (k (i (k (k (i qPV qPW) (i qPX qPY)) (k (i qPZ qP0) (k (i qP1 qP2) (k (i qP3 qP4) (k (i qP5 qP6) (i qP7 qP8)))))) (N (U (V a5)))) (k (i (k (i qP9 qQA) (k (i qQB qQC) (i qQD qQE))) (N (U (V aE)))) (k (i (k (i qQF qQG) (i qQH qQI)) (N (U (V bH)))) (k (i (i qQJ qQK) (N (U bG))) (k qQL (i (k (i qQM qQN) (i qQO qQP)) (N (U (V aV)))))))))) (N (U (V (a (a xI cC) M7))))) (N (U (V (U (ml 2 61 0 60 31 0))))))) (N (U (V (f (b (ml 6 60 0 0 60 0) (ml 6 60 0 0 0 6)) (f sX (f i5 (a (g AE bE) p6)))))))) (N (U (V (c (h (a px8 sX) (h sX (h i5 (a Hr (m dC rB))))) (e (ml 2 121 0 118 62 0) (a (a (a HL i5) sX) (b (ml 6 61 0 0 61 0) (ml 6 61 0 0 0 6))))))))
abbrev sY:=a jF hW
abbrev Nc:=j hB pgB
abbrev BC:=l sY (f Nc (a pgC hB))
abbrev BD:=b (ml 14 30 0 0 30 0) JO
abbrev BE:=b (ml 7 30 0 0 0 7) (ml 7 30 0 0 30 0)
abbrev px9:=e e4 M6
abbrev BF:=a gM aD
abbrev pyA:=c BF BF
abbrev Nd:=c pyA pyA
abbrev pyB:=e jC pH
abbrev pyC:=l sY BC
abbrev pyD:=b (ml 3 61 0 0 0 3) (ml 3 61 0 0 61 0)
abbrev sZ:=ml 2 61 0 61 0 1
abbrev BG:=d e4 e4
abbrev pyE:=c (c (a kF BA) pyD) (e sZ (e sZ (e sZ (e sZ (e sZ (a BG px1))))))
abbrev pyF:=A 9 (z Nb Nb) (A 6 (l (a (c px9 (a jB jB)) (a (g (m dD YH) Nd) (g Nd Nd))) (l (a (c jF (a pyB (a eF (b (ml 4 12 0 12 0 3) (ml 4 12 0 12 9 0))))) (e e4 pxZ)) pyC)) (l pyE pyE))
abbrev BH:=ml 2 30 1 29 0 0
abbrev Nf:=u BH BH
abbrev Ng:=b (ml 8 30 0 0 30 0) JN
abbrev BI:=q (a mE mE) (c (c Nf dO) Ng)
abbrev Nh:=e e4 dO
abbrev pyG:=c (c kF Nh) BE
abbrev BJ:=s BI (l BB pyG)
abbrev pyH:=F 5 BJ BJ
abbrev pyI:=F 10 pyH pyH
abbrev pyJ:=r rV rV
abbrev BK:=c zL zL
abbrev pyK:=j (c Nh (b (ml 9 30 0 0 0 9) (ml 9 30 0 0 30 0))) (a (c (E 2 cK pyJ) pfB) (g BK BK))
abbrev BL:=ml 2 27 0 24 15 0
abbrev Ni:=g dC bE
abbrev pyL:=a Ni o3
abbrev pyM:=e BL (a pyL qJ)
abbrev Nj:=l hE AM
abbrev pyN:=c hE hE
abbrev BM:=c pyN pyN
abbrev pyO:=p BL AM
abbrev pyP:=v (q pyK pyK) (h (s (c pyM pyM) (c Nj BM)) (g (c pyO BM) (c BM BM)))
abbrev pyQ:=h (a BK BK) Nj
abbrev pyR:=a bN (c eH eH)
abbrev pyS:=b (ml 8 27 0 0 27 0) (ml 8 27 0 0 0 8)
abbrev pyT:=c (q (f poE (a (E 1 (ml 2 13 0 8 9 0) mK) At)) (j It (E 2 (ml 2 27 0 22 16 0) (r q6 q6)))) (a (c pyR pyR) pyS)
abbrev kG:=ml 3 4 1 6 0 0
abbrev pyU:=d qD f8
abbrev pyV:=n kG pyU
abbrev kH:=b As bJ
abbrev pyW:=a kH kH
abbrev Nk:=a (a pyV pyW) fM
abbrev nQ:=a fM fM
abbrev BN:=m rY kH
abbrev pyX:=f Nk (f fM (f BN (m (d kG mY) pyU)))
abbrev pyY:=a (a (B 1 Kq (f jL (e e5 bI))) fM) nQ
abbrev pyZ:=h (j (a Nk nQ) pyX) (j pyY pyX)
abbrev fZ:=d lA m0
abbrev py0:=d eS (b eS eS)
abbrev BO:=e lA py0
abbrev py1:=g fZ (e m0 BO)
abbrev py2:=a (m (c Bl Bl) py1) hH
abbrev py3:=c fZ fZ
abbrev Nl:=a (m py3 py1) hH
abbrev py4:=e lA BO
abbrev py5:=e m0 py4
abbrev py6:=c r4 r4
abbrev BP:=a sA c0
abbrev py7:=a BP dK
abbrev BQ:=a hP (a fS fS)
abbrev BR:=a BQ BQ
abbrev Nm:=ml 3 31 0 31 0 2
abbrev py8:=a BR (d Nm (b Nm Nm))
abbrev Nn:=a py7 py8
abbrev BS:=a (a (a py2 (a hH hH)) (a Nl (a (g py5 (c fZ py4)) (g py6 py6)))) (c Nn (c Nn Nn))
abbrev py9:=c pyZ BS
abbrev pzA:=v py9 py9
abbrev pzB:=ml 3 8 1 14 0 0
abbrev No:=ml 4 8 0 4 7 0
abbrev nR:=e c6 bI
abbrev pzC:=m (e pzB (e hK (b No nR))) (e fL (c hJ hJ))
abbrev pzD:=j KP (f pzC pzC)
abbrev BT:=m aF bX
abbrev Np:=a (T 0 fS fS) prG
abbrev kI:=a eV aQ
abbrev pzE:=a cQ cQ
abbrev pzF:=a BR (a c0 (a pzE pzE))
abbrev Nq:=d b7 l8
abbrev pzG:=a (a Nq kH) pyW
abbrev pzH:=ml 4 10 0 10 0 3
abbrev hX:=S 0 aV aV
abbrev pzI:=b pzH (c hX hX)
abbrev Nr:=a dK BR
abbrev pzJ:=v (a (a Nr (a dK (a c0 Np))) (a Nr py8)) pyZ
abbrev pzK:=C 25 (C 12 pzA pzA) (C 15 (c (t (h pzD (h KP (h po9 (e (a gA BT) (c Np Np))))) (h pzD (e (j kI (f iI (a (e e5 c8) aH))) (c pzF pzF)))) (c BS BS)) (C 12 (c (f (f pyY (f nQ (f fM pzG))) (f (a nQ nQ) (f nQ (f (a rZ pzI) pzG)))) BS) (v pzJ pzJ)))
abbrev pzL:=o sH LQ
abbrev s0:=c (d pzL hR) (d hR hR)
abbrev pzM:=s s0 s0
abbrev Ns:=e e6 (c m2 m2)
abbrev pzN:=g Ns Ns
abbrev Nt:=h pzM (g s0 pzN)
abbrev pzO:=d kD kD
abbrev Nu:=w r8 (d cV cV)
abbrev pzP:=d (G 3 pzO Nu) nL
abbrev BU:=d nL nL
abbrev pzQ:=a (g pzP BU) (g BU BU)
abbrev pzR:=l pzQ pzQ
abbrev pzS:=b nA nA
abbrev Nv:=d r5 r5
abbrev pzT:=l (h (a pzS pzS) (h m2 (a (Z 15 3 0 (U (V (U (X 15 0 3 fO (V KZ))))) (V (U pqJ))) Nv))) (h Lf (h Le (a (x (o c9 Nu) H9) (x sU sU))))
abbrev BV:=a A3 A3
abbrev pzU:=d (ml 3 15 0 21 8 0) hO
abbrev Nw:=a pzU pzU
abbrev kJ:=d aK aK
abbrev pzV:=a kC kC
abbrev f0:=ml 3 30 0 45 15 0
abbrev pzW:=c kJ kJ
abbrev pzX:=e f0 pzW
abbrev pzY:=c kJ pzX
abbrev pzZ:=a bO eL
abbrev pz0:=d cT cT
abbrev kK:=e aK kJ
abbrev pz1:=g (c M1 dH) (e i0 AZ)
abbrev pz2:=A 6 (c (l BV (l (a Nw Nw) (a (a ptM (d hO hO)) kJ))) (a pzV pzV)) (l (h pzY (l (e (ml 3 31 0 42 17 0) (d pzZ pzZ)) (a ptI (c pz0 pz0)))) (h (e aK (c kK kK)) (a pz1 M2)))
abbrev pz3:=a hN hN
abbrev pz4:=h (b BV BV) (h (d pz3 pz3) (h m2 (a (x (o fO KZ) (X 18 0 0 m1 (V m1))) Nv)))
abbrev pz5:=ml 6 30 0 90 0 3
abbrev pz6:=b pz5 pz5
abbrev f1:=a aX aX
abbrev pz7:=f (a f1 f1) (f pZ (f aX (S 0 Hv c8)))
abbrev pz8:=B 2 (ml 4 121 0 96 97 0) (r pz7 pz7)
abbrev Nx:=p aG r8
abbrev pz9:=s kD Nx
abbrev pAA:=p (ml 3 121 0 171 64 0) (h BV (h kK (h nF (a pz9 fX))))
abbrev Ny:=o pAA pAA
abbrev BW:=v pz4 Ny
abbrev pAB:=C 9 (C 7 pz4 (D 4 (o (ml 6 121 0 342 64 0) (h (a pz6 (a AB AB)) (h pz6 (h j3 (c (a gA aH) (a aH BT)))))) (D 2 pz8 pz8))) BW
abbrev pAC:=F 77 (C 39 (A 21 (C 9 Nt Nt) (F 12 (s pzM (g sJ pzN)) (F 6 pzR pzR))) (C 18 (A 12 Nt (v pzT pzT)) (B 9 pz2 pz2))) (C 39 (C 19 pAB pAB) (C 21 (C 9 BW BW) (C 12 BW (v Ny Ny))))
abbrev BX:=b px7 kK
abbrev Nz:=b px6 BX
abbrev NA:=a eV aR
abbrev pAD:=x cD cD
abbrev pAE:=a pAD pAD
abbrev s1:=a zY pAE
abbrev BY:=b (ml 3 15 0 3 14 0) w7
abbrev pAF:=a BY BY
abbrev BZ:=e (ml 2 30 0 0 30 0) mM
abbrev pAG:=a BZ BZ
abbrev NB:=d (y (f NA NA) (a (a (o Ia (h aS K1)) s1) pAF)) (b pAG pAG)
abbrev NC:=z (a Nz Nz) NB
abbrev pAH:=z NC NC
abbrev kL:=ml 5 30 0 75 15 0
abbrev pAI:=b kL BZ
abbrev pAJ:=a pAI pAI
abbrev pAK:=e f0 kJ
abbrev pAL:=c (d f0 aK) pAK
abbrev pAM:=b (c px9 (a yY yY)) (c pAK pAL)
abbrev pAN:=e kL Nz
abbrev B0:=a eI eI
abbrev pAO:=c B0 B0
abbrev pAP:=g (c (c Nh Ng) (a An An)) pAO
abbrev B1:=c jA jA
abbrev ND:=g B1 An
abbrev pAQ:=b (ml 15 27 0 0 0 15) (ml 15 27 0 0 27 0)
abbrev pAR:=a ND pAQ
abbrev NE:=a (o (ml 3 15 0 12 11 0) iD) s1
abbrev NF:=l kK (c NE kJ)
abbrev pAS:=ml 7 30 0 35 25 0
abbrev B2:=m d4 (m bC q5)
abbrev pAT:=c NF pzY
abbrev NG:=d (ml 2 30 0 10 25 0) f1
abbrev pAU:=c (d aK NG) pzX
abbrev nS:=g a7 a7
abbrev B3:=n aU nS
abbrev pAV:=n dG L3
abbrev pAW:=r pAV pAV
abbrev pAX:=B 15 (a pAP (c pAR pAR)) (A 9 (s (c NF (c kK (b pAS (a B2 fC)))) pAT) (F 6 (c NF pAU) (v (c (b (ml 5 30 0 25 25 0) (a (a d8 (m a7 B3)) nP)) pAL) (G 4 (g (e (D 2 (ml 2 14 0 6 11 0) (f e3 e3)) dH) fV) (F 2 pAW pAW)))))
abbrev NH:=e aO pdI
abbrev pAY:=b (ml 15 53 0 0 0 15) (ml 15 53 0 0 53 0)
abbrev NI:=a (a (g (c yX NH) (c NH NH)) IU) pAY
abbrev pAZ:=y gT (G 3 aF yL)
abbrev pA0:=e pAZ fR
abbrev s2:=ml 5 15 0 15 12 0
abbrev pA1:=a bW qG
abbrev pA2:=b s2 pA1
abbrev NJ:=e p1 mB
abbrev pA3:=ml 5 6 0 5 5 0
abbrev pA4:=w NJ (w aG (b pA3 xP))
abbrev pA5:=h pAU (c (a (a pA0 fX) (a fX fX)) (a (e hO pA2) (a pA4 pA4)))
abbrev pA6:=l pA5 pA5
abbrev pA7:=d rR fK
abbrev pA8:=e (a qM mH) nC
abbrev pA9:=j (g pA7 (c nC nC)) (F 1 pA8 pA8)
abbrev pBA:=a prP cT
abbrev pBB:=n nD kA
abbrev pBC:=B 25 (C 7 (c NI NI) (C 7 NI (c plR plW))) (F 13 (v pA6 pA6) (v (A 4 pAT (q pA9 pA9)) (h (r (c (u pBA pBA) (c (a (d (ml 3 15 0 18 9 0) iS) s1) (a fP (a pBB pBB)))) (a (g (e FD dH) fV) M2)) (g nB (c Ma Ma)))))
abbrev pBD:=j bX (m vZ b6)
abbrev s3:=o (ml 3 26 0 15 21 0) (f pBD piI)
abbrev s4:=c eK eK
abbrev pBE:=c (c s3 eK) s4
abbrev pBF:=g pBE (c eK (e aB (e c1 (e c1 r2))))
abbrev NK:=h pBF pBF
abbrev NL:=a hE hE
abbrev pBG:=ml 3 105 0 201 38 0
abbrev pBH:=a w0 (b (ml 3 16 0 0 0 3) (ml 3 16 0 0 16 0))
abbrev pBI:=b (ml 3 27 0 3 26 0) pBH
abbrev pBJ:=a bN rA
abbrev pBK:=c pBJ pBJ
abbrev NM:=ml 3 53 0 106 0 1
abbrev NN:=b NM NM
abbrev pBL:=d NN NN
abbrev pBM:=c (p (a Af (d (ml 2 54 0 6 51 0) NL)) (p pBG (p pBG (h (a (a j0 jR) pBI) (h sF (o pwH phI)))))) (a (b (ml 8 52 0 24 49 0) (a pBK pBK)) (c pBL pBL))
abbrev pBN:=l pBM pBM
abbrev pBO:=X 3 0 0 cP (V aI)
abbrev NO:=a (a pBO pBO) pkA
abbrev pBP:=a NO NO
abbrev pBQ:=a hA aT
abbrev pBR:=ml 2 54 0 54 0 1
abbrev pBS:=a prZ (b (ml 3 54 0 27 45 0) (e Jp (d pBR pBR)))
abbrev NP:=h bN (f phB ID)
abbrev NQ:=ml 2 26 0 0 26 0
abbrev nT:=e NQ aB
abbrev pBT:=a nT nT
abbrev B4:=d pBT pBT
abbrev NR:=d nT nT
abbrev pBU:=O 1 bD ZS
abbrev nU:=a kE kE
abbrev s5:=d nU nU
abbrev s6:=e pwQ bB
abbrev nV:=d s6 s6
abbrev NS:=w (d dV aZ) nV
abbrev pBV:=h NR (j (a (d pBU g3) s5) (f NS NS))
abbrev NT:=y (h mF (h bM NP)) (h B4 pBV)
abbrev pBW:=D 6 (d (a (a pBP pBP) (a (d c1 aB) (b (ml 3 27 0 12 23 0) pBQ))) pBS) NT
abbrev pBX:=a j8 rQ
abbrev pBY:=d pBX pBX
abbrev B5:=d qZ qZ
abbrev pBZ:=ml 2 26 0 46 3 0
abbrev pB0:=ml 2 53 0 98 4 0
abbrev s7:=a (S 0 hD cF) hT
abbrev NU:=a s7 pkJ
abbrev pB1:=e (a (a pjL (d pBZ pBZ)) (d pB0 pB0)) (d NU NU)
abbrev pB2:=l pBW (d (d pxF (a (a (a pBY pBY) B5) (d LD LD))) (b pB1 pB1))
abbrev B6:=a hL hL
abbrev pB3:=a B6 B6
abbrev pB4:=b B6 B6
abbrev NV:=b hL hL
abbrev NW:=ml 2 10 0 0 10 0
abbrev s8:=e (ml 2 10 0 0 0 2) aC
abbrev NX:=e NW s8
abbrev NY:=a NX NX
abbrev pB5:=a bW NY
abbrev pB6:=b pB5 pB5
abbrev pB7:=a (a (b pB3 pB3) (a pB4 (a NV (b j4 (b j4 ppJ))))) (e (ml 4 54 0 4 53 0) (a pB6 pB6))
abbrev pB8:=ml 3 26 0 52 0 1
abbrev B7:=b pB8 pB8
abbrev B8:=c aB B7
abbrev pB9:=a B8 B8
abbrev pCA:=b pB9 pB9
abbrev pCB:=b B8 B8
abbrev pCC:=b pQ pQ
abbrev s9:=b KE KE
abbrev pCD:=b s9 s9
abbrev pCE:=ml 2 4 0 8 0 0
abbrev tA:=c e3 (n (d pCE pCE) bV)
abbrev pCF:=F 39 (B 12 (F 15 (v NK NK) (C 9 NK (h (s nB nB) (g nB (b (ml 15 27 0 75 22 0) (m B1 (g jA (c bL jB)))))))) (v pBN pBN)) (C 21 (C 9 pB2 pB2) (C 15 (c pBW (d pB7 pB7)) (l (D 6 NT NT) (h (d pCA pCA) (h (d pCB pCB) (j (w (d (e e5 nR) pCC) (d Br Br)) (D 2 pCD (B 2 s9 (f tA tA)))))))))
abbrev tB:=c c7 c7
abbrev pCG:=a (a (g qM bX) tB) fF
abbrev NZ:=a Lu aJ
abbrev tC:=a wU aS
abbrev pCH:=f tC tC
abbrev N0:=f aJ pj4
abbrev N1:=a aW gL
abbrev N2:=a N1 y1
abbrev pCI:=b (ml 5 53 0 0 0 5) (ml 5 53 0 0 53 0)
abbrev N3:=a (a N2 N2) pCI
abbrev tD:=l (r MQ MQ) (c (j (a (a My bN) bM) (r jQ jQ)) N3)
abbrev pCJ:=z tD tD
abbrev B9:=d mX mX
abbrev pCK:=e o7 B9
abbrev Ca:=c B9 B9
abbrev pCL:=c pCK Ca
abbrev pCM:=g pCL pCL
abbrev pCN:=g i9 Ip
abbrev nW:=a (m plF pCN) (b (ml 15 28 0 0 0 15) (ml 15 28 0 0 28 0))
abbrev pCO:=a (a pCM pCM) (b (ml 15 53 0 30 51 0) nW)
abbrev pCP:=ml 15 105 0 105 98 0
abbrev Cb:=a pw0 pjU
abbrev pCQ:=c Cb pBS
abbrev N4:=s sJ sJ
abbrev pCR:=ml 8 13 0 13 0 7
abbrev nX:=ml 5 13 0 39 0 2
abbrev pCS:=b nX nX
abbrev nY:=w bU aY
abbrev pCT:=b pCR (e pCS (e nX (d nX (b nX (m aY nY)))))
abbrev tE:=d nD nD
abbrev nZ:=b rN cB
abbrev pCU:=m g7 hL
abbrev pCV:=a (d nZ nZ) (b pCU pCU)
abbrev N5:=X 5 0 0 cW (V d3)
abbrev Cc:=b cW cW
abbrev Cd:=b Cc Cc
abbrev Ce:=Z 5 0 0 (U (V (U N5))) (V (U Cd))
abbrev hY:=ml 5 7 0 21 0 2
abbrev Cf:=b hY hY
abbrev pCW:=d hY (b Cf Cf)
abbrev pCX:=b Kn (m Ce (g pCW pCW))
abbrev N6:=d (ml 2 52 1 51 0 0) AX
abbrev pCY:=Z 0 0 0 (U (V (U b9))) (V (U b9))
abbrev pCZ:=g pCY pCY
abbrev pC0:=x pCZ (d tE tE)
abbrev pC1:=ml 3 14 0 30 4 0
abbrev pC2:=b pC1 pC1
abbrev pC3:=b m1 nJ
abbrev N7:=ml 2 27 0 18 18 0
abbrev pC4:=b AR AR
abbrev Cg:=x dG bB
abbrev pC5:=a (m (L 1 Cg Cg) sU) pCD
abbrev pC6:=C 4 (a (f (g pC0 pC0) (d (c wH pC2) (n (g rL rL) (a pC3 pC3)))) (d (e N7 (e N7 (e N7 (b (ml 3 27 0 27 18 0) sK)))) (b AR (b pC4 pC4)))) (a (D 2 pC5 pC5) (d AA AA))
abbrev N8:=a (a ND ND) pAY
abbrev pC7:=a (m cV p6) i5
abbrev pC8:=d NM NN
abbrev N9:=b phR qN
abbrev Oa:=a N9 N9
abbrev pC9:=B 1 gQ gQ
abbrev pDA:=D 2 pC9 pC9
abbrev Ob:=E 9 hI (E 9 hI (H 8 gQ (F 4 pDA pDA)))
abbrev pDB:=b rT hI
abbrev pDC:=ml 5 9 0 0 0 5
abbrev pDD:=ml 5 9 0 0 9 0
abbrev Ch:=b pDC pDD
abbrev pDE:=b pDC Ch
abbrev Oc:=e pDB pDE
abbrev Ci:=ml 3 105 0 207 36 0
abbrev Od:=ml 3 12 0 24 0 1
abbrev Oe:=b Od Od
abbrev pDF:=h (d sE sE) (G 3 fS K9)
abbrev Of:=h (d Oe Oe) pDF
abbrev Cj:=a bU hC
abbrev pDG:=a Cj fN
abbrev Og:=d L8 L8
abbrev pDH:=ml 3 55 0 110 0 1
abbrev pDI:=b pDH pDH
abbrev tF:=d jW aU
abbrev Oh:=r tF tF
abbrev Oi:=a Oh lD
abbrev pDJ:=ml 2 25 0 25 0 1
abbrev pDK:=ml 2 25 1 24 0 0
abbrev pDL:=a dU aS
abbrev pDM:=a pDL aT
abbrev pDN:=b (ml 7 105 0 105 90 0) LZ
abbrev pDO:=ml 2 105 0 10 100 0
abbrev pDP:=d pDO eG
abbrev pDQ:=d pDP pDP
abbrev Oj:=d (ml 2 52 0 26 39 0) pvS
abbrev pDR:=a mY f7
abbrev pDS:=a Oj (a (a pDR pDR) LH)
abbrev Ok:=a lN aA
abbrev Ol:=a Ok pV
abbrev n0:=d a4 a4
abbrev Ck:=a L7 n0
abbrev pDT:=h jZ Ck
abbrev Om:=h eK pDT
abbrev pDU:=d Ol Ol
abbrev pDV:=h ptE (c (p Ol (p (ml 3 53 0 72 29 0) Om)) (c pDU pDU))
abbrev pDW:=v pDV pDV
abbrev On:=w c9 (d c9 Lg)
abbrev pDX:=ml 7 26 0 7 25 0
abbrev Cl:=b fC fC
abbrev pDY:=b IK Cl
abbrev pDZ:=a (a (m (d Nu c2) On) LN) (b pDX (a (n Cf (n hY (n hY (w hY (e hY Ce))))) pDY))
abbrev Cm:=a (a sS cF) cY
abbrev Cn:=a (c bO bO) eM
abbrev Oo:=a Cn Cn
abbrev Cp:=b Oo Oo
abbrev pD0:=c qF Hm
abbrev kM:=ml 5 6 0 15 3 0
abbrev Op:=b kM kM
abbrev pD1:=g nI nI
abbrev pD2:=b pD1 pD1
abbrev pD3:=b MD g2
abbrev pD4:=d (a (m (b pD0 Op) pD2) (d pD3 pD3)) (b Cn Cn)
abbrev pD5:=b Aa Aa
abbrev tG:=d sK eB
abbrev pD6:=d pkE tG
abbrev pD7:=c Bw Bw
abbrev pD8:=f eK (a (a (n dG xH) pmW) dH)
abbrev pD9:=u pD8 pD8
abbrev pEA:=C 4 (a (b (c (d HX zK) It) (a pD5 pD5)) (d pD6 (b pD7 pD7))) (D 2 pD9 pD9)
abbrev pEB:=e sO (g dE dE)
abbrev Cq:=ml 7 7 0 0 0 7
abbrev Oq:=X 0 0 0 (V Cq) Cq
abbrev pEC:=a pnJ fC
abbrev Os:=ml 5 8 0 24 0 2
abbrev pED:=m (e lZ gO) (b Os Os)
abbrev Ot:=b iF iF
abbrev pEE:=a (b pED pED) (b Ot Ot)
abbrev pEF:=d pEE pEE
abbrev hZ:=ml 5 15 0 30 0 3
abbrev pEG:=u jW jW
abbrev pEH:=q pEG pEG
abbrev pEI:=G 5 bT (E 4 jW pEH)
abbrev Cr:=t aW (G 5 bT pEI)
abbrev kN:=b hZ cR
abbrev Cs:=b nX pCS
abbrev tH:=a Cs Cs
abbrev pEJ:=ml 3 14 0 15 9 0
abbrev pEK:=f (a tH tH) (f tH (f Cs (d wA (d pEJ jK))))
abbrev pEL:=ml 4 26 0 4 25 0
abbrev Ou:=b pEL I9
abbrev Ct:=b aW aW
abbrev n1:=ml 5 5 0 0 0 5
abbrev Ov:=X 0 0 0 (V n1) n1
abbrev pEM:=b Ov Ov
abbrev Cu:=b n1 pEM
abbrev Cv:=w d8 Cu
abbrev pEN:=a (d kM Ct) Cv
abbrev pEO:=a pEN pEN
abbrev pEP:=a (a (m bV gL) lX) phM
abbrev Ow:=T 0 fH fH
abbrev pEQ:=n rX Ow
abbrev pER:=f Aw pEQ
abbrev pES:=ml 2 24 0 24 0 1
abbrev pET:=a Cp LS
abbrev pEU:=o (ml 6 8 0 24 0 3) (g pX dF)
abbrev Cw:=a (c F9 F9) j3
abbrev pEV:=b Cw Cw
abbrev pEW:=h hR (h nL (a pwN Li))
abbrev f2:=a hQ hQ
abbrev pEX:=a f2 f2
abbrev h0:=e NQ nT
abbrev pEY:=w c4 (x d3 Cd)
abbrev Ox:=e Hu gW
abbrev Oy:=ml 5 7 0 28 0 1
abbrev Oz:=b Oy Oy
abbrev pEZ:=d Oy (b Oz Oz)
abbrev pE0:=e h0 (e h0 (e h0 (e h0 (a (g pEY pEY) (e Ox (a Ce pEZ))))))
abbrev tI:=O 1 pR lS
abbrev OA:=d pR pR
abbrev tJ:=b cW Cc
abbrev pE1:=X 5 0 0 (V cW) tJ
abbrev pE2:=m (n tI (Y 5 0 0 (U (V cW)) (U Cd))) (e (g OA OA) (x Cd pE1))
abbrev pE3:=a c4 c4
abbrev pE4:=m yL c4
abbrev tK:=e NW aC
abbrev pE5:=b (e NW tK) (m rL Oz)
abbrev Cx:=x jX kE
abbrev Cy:=g Cx Cx
abbrev pE6:=b h0 h0
abbrev pE7:=a pE3 pwJ
abbrev pE8:=a pE6 (b pE7 pE7)
abbrev pE9:=a h0 h0
abbrev pFA:=p g1 (H 3 iX (H 3 iX pc2))
abbrev pFB:=g lS OA
abbrev OB:=ml 2 105 0 24 93 0
abbrev pFC:=ml 2 52 0 84 10 0
abbrev pFD:=d pFC pFC
abbrev pFE:=ml 2 27 0 42 6 0
abbrev pFF:=d (t (b pE9 pE9) (t pE6 (a (j (o kM pFA) (B 1 pFB pFB)) (b Ox Ox)))) (b (e OB (e OB (d OB (a s7 (a z0 Bb))))) (e (a pFD (a A9 (d pFE pFE))) pDS))
abbrev OC:=ml 7 9 0 36 0 3
abbrev pFG:=b OC OC
abbrev pFH:=b OC pFG
abbrev OD:=d bO bO
abbrev pFI:=h eK (h OD Ck)
abbrev pFJ:=h (d hS hS) pFI
abbrev OE:=a bO bO
abbrev Cz:=a aB OE
abbrev OF:=d Cz Cz
abbrev OG:=g n0 n0
abbrev pFK:=h (c OF OF) (h s4 (h (c OD OD) (g ptG OG)))
abbrev n2:=a pw6 (a MT pw2)
abbrev OH:=c n2 n2
abbrev pFL:=a (w gQ sT) (g sT sT)
abbrev pFM:=f pFL pFL
abbrev pFN:=h hA q7
abbrev pFO:=C 36 (B 21 (z (t (c (a (t (b JU (b Ab Ab)) (g (x (O 3 (E 2 lZ (T 2 bG vZ)) (p rO (y rO yL))) (b pEB pEB)) (b Cq (b Oq Oq)))) (b pDX (b pEC pEC))) (a pEF pEF)) (t (b Ki (b y0 y0)) (F 5 (b Io (b l0 l0)) (c (d (W hZ Cr) (b hZ kN)) pDY)))) (l (u pEK pEK) (e (y (c jT jT) (h (a Ou Ou) (h Ou Of))) (a (a pEO (a (m Cu Cv) (a Cv Cv))) (b (ml 5 53 0 10 51 0) (b pEP pEP)))))) (C 9 (C 9 (d (d (j (a (f (a Aw Aw) (f Ow pEQ)) tG) (a (f pER pER) tG)) (a (a (b (ml 3 24 0 12 20 0) (e (ml 2 24 0 24 12 0) (d pES pES))) J7) (a LB LB))) pET) (A 6 (a (a (s Nv (y r5 (o (ml 6 8 0 24 4 0) pEU))) BU) (d pEV pEV)) (y pEW pEW))) (c (d (A 9 pEX (A 9 f2 (A 9 hQ (h (H 6 bP (s r8 r8)) pqY)))) pET) (a (d Cp Cp) psO)))) (B 21 (C 10 (t (a pE0 pE0) (c (h (f pE2 pE2) (e (h pE3 (h c4 pE4)) (d (ml 5 27 0 90 9 0) (a (n l3 pE5) (d (ml 4 16 0 4 15 0) (a Cy Cy)))))) (d pE8 pE8))) (z pFF pFF)) (B 9 (v (v (a (a r2 r2) (a r2 (a (m (e gT zY) pFH) AZ))) (l pFJ pFJ)) (l pFK pFK)) (C 9 (c n2 (c OH OH)) (c (C 9 n2 (t (j pFM pFM) (h (e LW AT) (e pFN (a Bs pwF))))) (e (a zN (a qU eB)) OH)))))
abbrev qSU:=C 144 (A 70 (B 45 (b (C 10 (z (t (l (f pCG pCG) (l NZ (c (f pCH (a tC aL)) NZ))) (l (r N0 N0) (h jE (h (m jD pfU) phS)))) tD) pCJ) (c (c pCO pCO) (c (b (ml 15 105 0 105 0 14) (b pCP pCP)) (c Cb (c pCQ pCQ))))) (C 21 (A 12 (F 6 N4 N4) (F 6 N4 (l (a (g pzP pCT) Ns) (c (d (a (h c2 (g (p bP (H 3 aI wX)) tE)) hN) (a pCV pCV)) (a pCX pCX))))) (A 10 (z (h s0 s0) (l (d psT Bo) (d (b (E 2 N6 (u N6 N6)) Bn) Bo))) (z pC6 pC6)))) (B 45 (C 10 (B 15 (c N8 N8) (v (C 9 (a (b (ml 6 52 0 6 51 0) (a pC7 pC7)) (c pC8 pC8)) (A 9 (a Oa Oa) (A 9 Oa (A 9 N9 (g Ob Oc))))) (l (p Ci (p Ci (p Ci (h (d Af Af) (a Of B5))))) (c (p Ci (a (h pDG (a (m (o cP f9) pAE) fN)) (a pDG Jt))) (a (a (a (d J6 J6) Og) B5) (d pDI pDI)))))) (b (z (C 4 (c (d (ml 2 105 1 104 0 0) fU) (e fU (c LY LY))) (C 4 (b (ml 4 105 0 0 105 0) (ml 4 105 0 0 0 4)) (a (A 4 bM (j Oi Oi)) Ja))) (z LZ (a (h (q (b (ml 4 25 0 0 25 0) (ml 4 25 0 0 0 4)) (q (d pDJ pDJ) (u pDK pDK))) (c (p fG pDM) zH)) (b (ml 8 53 0 0 53 0) (ml 8 53 0 0 0 8))))) (c (c pDN (c pDQ pDQ)) (c pDN (e pDS (c nM nM)))))) (C 21 (B 12 pDW pDW) (A 10 (z (l pDZ (d (b (E 2 Cm (u Cm Cm)) Oo) Cp)) (q pDZ (f pD4 pD4))) (z pEA pEA))))) (A 72 pFO pFO)
abbrev pFP:=H 3 aM dS
abbrev pFQ:=ml 6 54 0 162 0 3
abbrev pFR:=a (B 1 (ml 5 6 0 12 0 3) (g lS a3)) (b hY Cf)
abbrev OI:=O 3 aG Nx
abbrev pFS:=h hQ (a OI c2)
abbrev CA:=ml 7 11 0 42 5 0
abbrev OJ:=b CA CA
abbrev OK:=b CA OJ
abbrev CB:=ml 11 13 0 78 0 5
abbrev OL:=b CB CB
abbrev CC:=b CB OL
abbrev CD:=a (g (m kD fX) OK) CC
abbrev pFT:=b CD CD
abbrev OM:=ml 11 53 0 318 0 5
abbrev ON:=b OM OM
abbrev OO:=b OM ON
abbrev pFU:=d (B 11 (a (h (a yJ yJ) (h yJ (s iK (c (a pFP bX) iK)))) (c (e (ml 2 54 0 0 54 0) (e (ml 2 54 0 0 0 2) j6)) (b pFQ pFQ))) (v (h (j tH (f pFR pFR)) (h tH (h Cs (p (ml 3 14 0 12 10 0) pw4)))) (h (a (a (h pCZ OI) hQ) f2) (h f2 pFS)))) (a (a pFT pFT) (b OO OO))
abbrev CE:=ml 5 26 0 65 13 0
abbrev kO:=e NQ (e (ml 2 26 0 0 0 2) aB)
abbrev pFV:=d CE (b kO kO)
abbrev OP:=a yF yF
abbrev pFW:=a (a d8 OP) (a OP OP)
abbrev CF:=b pgF fP
abbrev pFX:=b IY (b phN dM)
abbrev pFY:=a sN (a Mq Bb)
abbrev pFZ:=d jJ jJ
abbrev n3:=a (d rN nZ) (d jL jL)
abbrev CG:=a (d pFZ pFZ) n3
abbrev pF0:=d NP CG
abbrev pF1:=B 9 (z (a (a pFV pFV) (d (ml 5 53 0 130 27 0) (b pFW pFW))) (a (a (a (H 5 Ct (O 5 aW (W pA3 (H 5 yQ (O 5 yQ pc3))))) (b IF CF)) pFX) (b (ml 6 54 0 0 54 0) (b (ml 6 54 0 0 0 6) (e j6 (d j6 j6)))))) (p (o (h Bn (h fT (h eM (a (s cJ gC) lW)))) (h pEX (h f2 (h hQ (a pA0 c2))))) (y (e (a pFD psV) (d pFY pFY)) (h Bo (h hR pF0))))
abbrev CH:=A 28 (A 14 pFU pFU) (A 14 pF1 pF1)
abbrev pF2:=C 56 CH CH
abbrev pF3:=f bM (f bN pt3)
abbrev pF4:=f mF pF3
abbrev pF5:=f pF4 pF4
abbrev pF6:=a NZ l6
abbrev pF7:=l (a pF6 pF6) (p (ml 2 210 0 198 111 0) (f (j fJ JM) (f fJ N0)))
abbrev tL:=a (f mO mQ) bZ
abbrev OQ:=a Ad Ad
abbrev OR:=f OQ JK
abbrev pF8:=q tL (r tL tL)
abbrev pF9:=j bO KN
abbrev OS:=j aB pF9
abbrev pGA:=j hS OS
abbrev pGB:=u jS jS
abbrev pGC:=g fH fH
abbrev pGD:=a JD jR
abbrev pGE:=a (m ML (m ML (e cV (d eE eE)))) (d s1 m5)
abbrev pGF:=h (b (q pGA pGA) (d pkF (d AV ps8))) (b (p eJ (j (a (a (f dI phD) fE) e8) pGB)) (a (d (a (a (a pGC pGC) NO) pGD) (d (ml 3 51 0 51 0 2) (a Ok qT))) (a pGE pGE)))
abbrev pGG:=f a9 (f aB zM)
abbrev pGH:=r pGG pGG
abbrev OT:=h aB (h bO A8)
abbrev OU:=a aB (a l9 aA)
abbrev pGI:=D 5 (j pGH pGH) (j (b (c (h hS OT) (a a9 (a aB plY))) (a (a (a (c hA hA) eM) fT) (c OU OU))) Ms)
abbrev pGJ:=f (a (a mK eD) AN) LJ
abbrev pGK:=ml 7 105 0 490 35 0
abbrev pGL:=b (c (q pGJ pGJ) (b pGK pGK)) (a (a CD CD) OO)
abbrev OV:=d pFX (d f2 f2)
abbrev CI:=ml 11 27 0 135 0 6
abbrev pGM:=u gJ gJ
abbrev pGN:=E 4 gJ (q pGM pGM)
abbrev pGO:=A 9 (a OV OV) (A 9 OV (b (B 9 CI (E 9 jP (a (z (q J8 J8) (t nS pGN)) (c aA s9)))) (b CI (b CI CI))))
abbrev CJ:=ml 5 7 0 14 0 3
abbrev OW:=b CJ CJ
abbrev OX:=d CJ (b OW OW)
abbrev pGP:=a (Z 15 0 0 (V (U aY)) (U (V (U aY)))) OX
abbrev OY:=n aY Cu
abbrev OZ:=a Cu OY
abbrev CK:=ml 5 13 0 26 0 3
abbrev O0:=b CK CK
abbrev pGQ:=d CK (b O0 O0)
abbrev pGR:=f eD jI
abbrev pGS:=a s7 (a AN mI)
abbrev pGT:=c pGS pGS
abbrev pGU:=a Mr kB
abbrev pGV:=a pGU pGU
abbrev O1:=b (ml 6 13 0 13 0 5) pe8
abbrev O2:=ml 5 13 0 5 12 0
abbrev O3:=m e0 Ch
abbrev CL:=b O2 O3
abbrev pGW:=a CL CL
abbrev CM:=b Iq y1
abbrev pGX:=E 1 FC jI
abbrev O4:=f (a pGW pGW) (f (a CM CM) (f CM (e pGX Yz)))
abbrev O5:=f mO Ae
abbrev pGY:=l O4 (o (ml 6 105 0 54 96 0) (q O5 (r O5 O5)))
abbrev pGZ:=B 8 (z (a (a (a pGP OZ) (a OZ OZ)) (a (a pGQ pGQ) (a pGP (a OX OX)))) (o (c (f (a J2 hT) (f hT pGR)) pGT) (h (a pGV pGV) (h (a O1 O1) (h O1 (p A1 ptC)))))) (B 4 pGY pGY)
abbrev pG0:=C 105 CH (C 52 (B 32 (B 11 (v (j pF5 pF5) (h pF7 pF7)) (B 11 (ml 11 420 0 352 388 0) (v (l (f tL tL) (f (f OR OR) (a OR rI))) (h pF8 pF8)))) (E 18 (A 7 pGF pGF) (A 9 pGI pGI))) (A 26 (D 18 (A 4 pGL pGL) (A 9 pGO pGO)) (A 13 pGZ pGZ)))
abbrev pG1:=C 329 (C 161 pF2 pG0) (C 161 (C 112 CH pF2) pG0)
abbrev qS8:=I 2342 (J 1370 qI7 (I 700 (K 336 qJM (N (U (B 168 puO puO)))) (N (U (A 350 pxW pxW))))) (J 1204 (K 569 (J 310 (J 98 (K 82 (K 38 (I 20 qNQ (K 12 qQW (N (U (V (A 6 (c (l BC BC) (a IB BD)) (a (v BB (c (h yZ yZ) BE)) (b (ml 26 31 0 0 31 0) (ml 26 31 0 0 0 26))))))))) (N (U (V (C 19 pyF pyF))))) (N (U (V (A 42 (F 20 pyI (F 10 pyP pyP)) (F 22 pyI (C 12 (t BJ BJ) (v (v (a (a plH zO) JG) (h pyQ pyQ)) (h pyT pyT))))))))) (N (U (V (C 49 pzK pzK))))) (N (U (V (F 155 pAC pAC))))) (N (U (V (F 284 (B 156 (C 64 (A 30 (F 20 (z pAH (c (z (d pAJ pAJ) NB) (a pAM pAM))) (C 10 pAH (z NC (c NB (a pAN pAN))))) (C 15 pAX pAX)) (A 32 pBC pBC)) (F 78 pCF pCF)) qSU))))) (N (U (C 602 pG1 pG1))))
lemma qS9:M 1 11 4 0 22 0 0 1 0 22 0:=P rfl
lemma qTA:M 1 5 4 0 10 0 0 1 0 33 0:=P rfl
lemma qTB:M 1 3 4 0 6 0 0 1 0 38 0:=P rfl
lemma qTC:M 3 1 4 0 2 4 0 1 0 41 0:=Q rfl
lemma qTD:M 3 1 4 0 2 4 0 1 0 42 0:=Q rfl
lemma qTE:M 3 1 4 0 2 4 0 1 0 43 0:=Q rfl
lemma qTF:M 3 1 4 0 2 4 0 1 0 44 0:=Q rfl
lemma qTG:M 3 1 4 0 2 4 0 1 0 45 0:=Q rfl
lemma qTH:M 1 2 2 0 0 0 0 1 0 46 0:=P rfl
abbrev pG2:=b bE bE
abbrev O6:=g yS bJ
abbrev pG3:=a pG2 (d O6 O6)
abbrev CN:=ml 7 7 0 35 0 2
abbrev n4:=b (g (a pwI mY) (n Mu cZ)) (b CN CN)
abbrev pG4:=g (w cZ (e i2 j5)) n4
abbrev qTI:=k (k (J 1 (k qS9 (N (V pJ))) (J 1 (k qTA (N (V g3))) (J 1 (k qTB (N d6)) (J 1 qTC (J 1 qTD (J 1 qTE (J 1 qTF (J 1 qTG (k (K 1 (i (k qTH (N cL)) (N (U (V (U bA))))) (N (V (U dW)))) (N bD)))))))))) (N (V (U (a pG3 pG3))))) (N (V (U (a pG4 pG4))))
abbrev pG5:=d Aj Aj
abbrev pG6:=x kH kH
abbrev pG7:=r (a pG5 sB) (m (x prC pG6) (n cB n4))
abbrev O7:=c eA eA
abbrev O8:=g cU O7
abbrev pG8:=ml 13 14 0 98 0 6
abbrev pG9:=g O8 (b pG8 pG8)
abbrev pHA:=ml 13 16 0 96 0 7
abbrev O9:=E 1 l5 qF
abbrev pHB:=E 1 l5 O9
abbrev pHC:=g (g pHB r3) iJ
abbrev pHD:=B 2 (b pHA pHA) (F 1 pHC pHC)
abbrev pHE:=c jG jG
abbrev pHF:=ml 3 30 0 60 0 1
abbrev pHG:=a (a (g i4 pHE) (g zC zC)) (c (c aK (b pHF pHF)) pbW)
abbrev pHH:=a a5 aX
abbrev pHI:=a lG cC
abbrev Pa:=f pHH pHI
abbrev Pb:=ml 7 29 0 116 0 3
abbrev Pc:=b Pb Pb
abbrev CO:=g eF eF
abbrev pHJ:=e gF (a cM CO)
abbrev pHK:=c (E 2 Pa (u Pa Pa)) (a Pc (a pHJ pHJ))
abbrev pHL:=B 6 (c pHG pHG) (l pHK pHK)
abbrev CP:=a pC aK
abbrev pHM:=c CP CP
abbrev pHN:=a (a d5 d5) cC
abbrev tM:=a e2 cC
abbrev pHO:=f pHN tM
abbrev h1:=a cO cO
abbrev tN:=a p9 h1
abbrev pHP:=d tN tN
abbrev Pd:=c fD fD
abbrev pHQ:=c cU Pd
abbrev kP:=e a8 Pd
abbrev pHR:=g (e peW jG) kP
abbrev pHS:=j (m (e a8 pHQ) (g kP kP)) (f pHR pHR)
abbrev pHT:=C 4 (q (a pHM pHM) (c (D 2 (ml 2 118 0 18 109 0) (f pHO pHO)) (a pHP pHP))) (j pHS pHS)
abbrev pHU:=ml 6 13 0 54 4 0
abbrev Pe:=a pHB cB
abbrev pHV:=ml 2 8 0 4 6 0
abbrev pHW:=b (ml 4 8 0 16 4 0) (ml 4 8 0 16 0 2)
abbrev pHX:=c (u pHV pU) pHW
abbrev pHY:=ml 14 26 0 168 14 0
abbrev pHZ:=ml 4 12 0 28 5 0
abbrev pH0:=ml 7 12 0 35 7 0
abbrev pH1:=b pH0 pH0
abbrev pH2:=a hM hM
abbrev kQ:=w sQ nV
abbrev Pf:=x kQ kQ
abbrev pH3:=a (g Ni Ni) poO
abbrev pH4:=d y5 y5
abbrev CQ:=ml 14 26 0 154 15 0
abbrev pH5:=b CQ CQ
abbrev pH6:=c cU pHE
abbrev pH7:=g fD pH6
abbrev pH8:=ml 6 13 0 48 5 0
abbrev Pg:=c mV (b pH8 pH8)
abbrev pH9:=a Pg zC
abbrev Ph:=F 2 (b (r pH3 (f (g K4 K4) (g (g pwA psP) (c pH4 pH4)))) pH5) (B 2 (g pH7 pH7) (r pH9 pH9))
abbrev pIA:=A 6 (h (g (b (l (a eA (b pHU pHU)) (f (r Pe Pe) (F 1 (g bE bE) pHX))) (b pHY pHY)) (g (g (e (b pHZ pHZ) (a MP MP)) (b pH1 pH1)) (w pN (g pH2 (g Pf Pf))))) Ph) (h Ph Ph)
abbrev pIB:=a (h c2 pz9) hN
abbrev Pj:=ml 6 59 0 177 0 3
abbrev Pk:=ml 7 15 0 45 0 4
abbrev Pl:=b Pk (b Pk Pk)
abbrev pIC:=a (a (a (w (m xB Gl) (e pG (e pG dB))) lK) Pl) (a Pl Pl)
abbrev tO:=b nK nK
abbrev CR:=X 15 0 0 (V nK) aY
abbrev pID:=x aY CR
abbrev pIE:=ml 5 7 0 5 6 0
abbrev tP:=ml 5 8 0 15 5 0
abbrev CS:=ml 7 15 0 60 0 3
abbrev pIF:=b CS CS
abbrev Pm:=b CS (b pIF pIF)
abbrev pIG:=r (h (a (e (ml 5 14 0 15 11 0) (S 0 (Z 15 0 0 (V (U (b nK tO))) (U (V (U CR)))) pID)) pxU) (o (a rW rW) pIB)) (f (b Pb (b Pc Pc)) (a (m (w (n jW aW) (b pIE (b xQ xQ))) (e tP (e tP OY))) Pm))
abbrev pIH:=g x2 x2
abbrev pII:=ml 12 15 0 90 0 6
abbrev pIJ:=e (ml 2 29 0 6 26 0) (a (g pIH pIH) (b pII pII))
abbrev pIK:=ml 6 7 0 24 3 0
abbrev pIL:=b pIK pIK
abbrev pIM:=ml 7 9 0 27 0 4
abbrev tQ:=ml 2 9 0 6 6 0
abbrev pIN:=h bJ (H 2 bF (r bS bS))
abbrev pIO:=ml 13 15 0 105 0 6
abbrev CT:=b pIO pIO
abbrev pIP:=h (b pIJ pIJ) (a (l (b rW rW) (G 3 (b pIL pIL) (o pIM (o pIM (p tQ (p tQ (p tQ pIN))))))) (b CT CT))
abbrev pIQ:=o pIP pIP
abbrev pIR:=c pDL eA
abbrev pIS:=s eA pIR
abbrev Pn:=g fD (c cU IQ)
abbrev pIT:=c (e (f e2 e2) (d f1 f1)) (a B2 B2)
abbrev pIU:=a X4 aQ
abbrev pIV:=f (f pIU pIU) (a kI aK)
abbrev pIW:=a aX cC
abbrev Po:=a f1 pIW
abbrev pIX:=ml 2 30 0 50 5 0
abbrev tR:=a Gu iW
abbrev pIY:=a tR x5
abbrev pIZ:=a (d pIX pIX) pIY
abbrev pI0:=d pIZ Po
abbrev pI1:=c (e d9 (a jG jG)) (a kP kP)
abbrev pI2:=g pI1 pI1
abbrev pI3:=g (c i4 i4) (c cU qB)
abbrev CU:=ml 15 26 0 195 13 0
abbrev tS:=b CU CU
abbrev Pp:=ml 26 30 0 390 0 13
abbrev pI4:=b Pp Pp
abbrev n5:=a b5 cC
abbrev Pq:=a h1 h1
abbrev Pr:=m b4 iV
abbrev Ps:=m lI Pr
abbrev pI5:=a Ps Ps
abbrev pI6:=ml 13 30 0 210 0 6
abbrev pI7:=b pI6 pI6
abbrev pI8:=a (w a8 O7) (g jG pH6)
abbrev CV:=ml 7 13 0 49 6 0
abbrev pI9:=b CV CV
abbrev pJA:=j (r (c (e (f n5 n5) (d Pq Pq)) (a pI5 pI5)) (a (a H6 CT) pI7)) (q (a pI8 pI8) (j pI7 (j CT (F 2 pI9 (r qQ qQ)))))
abbrev tT:=a gH bI
abbrev pJB:=f aA tT
abbrev pJC:=f pJB kI
abbrev pJD:=a (a hP hP) c0
abbrev Pt:=e pJC (a (c pJD pJD) ppA)
abbrev pJE:=a BP BP
abbrev pJF:=j Pt (e (f kI kI) (c pJE pJE))
abbrev Pu:=a aA yM
abbrev pJG:=f Pu kI
abbrev pJH:=a nN nN
abbrev pJI:=a pJH c0
abbrev pJJ:=a pJI BR
abbrev Pv:=a pn9 BP
abbrev pJK:=a pJJ Pv
abbrev pJL:=a pHN h1
abbrev pJM:=a n5 h1
abbrev tU:=f (a tN tN) (f pJL pJM)
abbrev pJN:=r tU tU
abbrev pJO:=q pJN pJN
abbrev CW:=a iS iS
abbrev pJP:=a pa0 CW
abbrev CX:=a iI aQ
abbrev pJQ:=f pHH n5
abbrev pJR:=f (a pJQ tN) (f pJL (a tM h1))
abbrev pJS:=a (a (m cB iV) (a q5 iV)) Hk
abbrev pJT:=a (a qK pIW) Pq
abbrev CY:=a aA aQ
abbrev pJU:=a CY aK
abbrev pJV:=a CW CW
abbrev pJW:=b (C 4 (j (a pJP CP) (f (a (a JA cT) CW) (a CX aK))) (D 2 pJR pJR)) (a (a pJS pJS) (e pJT (e pJT (a pJU pJV))))
abbrev pJX:=D 7 pJW pJW
abbrev Pw:=u tU tU
abbrev pJY:=E 2 tU Pw
abbrev pJZ:=l pJY (p (ml 2 237 0 40 217 0) pJY)
abbrev pJ0:=B 6 pJZ pJZ
abbrev pJ1:=B 12 pJ0 pJ0
abbrev pJ2:=C 48 (D 28 (B 8 (A 7 (A 4 (j Pt Pt) pJF) (A 4 (e (f pJC pJG) (c pJK pJK)) pJF)) (B 8 (ml 8 474 0 320 434 0) (A 4 pJO pJO))) (A 14 pJX pJX)) (A 24 pJ1 pJ1)
abbrev pJ3:=ml 2 118 0 170 33 0
abbrev pJ4:=ml 2 59 0 90 14 0
abbrev pJ5:=ml 2 30 0 40 10 0
abbrev pJ6:=ml 2 15 0 20 5 0
abbrev pJ7:=d pJ6 pJ6
abbrev n6:=a pJ7 tR
abbrev pJ8:=ml 2 237 0 346 64 0
abbrev CZ:=a (a a2 aX) pZ
abbrev pJ9:=a CZ CZ
abbrev pKA:=S 0 lG aX
abbrev pKB:=f (f pJ9 (f CZ (a pKA pZ))) (f pJ9 (f CZ (a (a x6 aX) pZ)))
abbrev pKC:=E 4 (a (a (d pJ3 pJ3) (a (d pJ4 pJ4) (a (d pJ5 pJ5) n6))) (d pJ8 pJ8)) (q pKB pKB)
abbrev C0:=a pBH (b (ml 3 32 0 0 0 3) (ml 3 32 0 0 32 0))
abbrev pKD:=a C0 C0
abbrev f3:=b (ml 3 59 0 0 0 3) (ml 3 59 0 0 59 0)
abbrev Px:=f lH lH
abbrev pKE:=h f3 (f Px (a lH aR))
abbrev pKF:=a aQ aR
abbrev pKG:=a hW h1
abbrev tV:=a Bz pKG
abbrev pKH:=a (w bF dE) bJ
abbrev pKI:=b (ml 4 59 0 0 59 0) (ml 4 59 0 0 0 4)
abbrev n7:=ml 2 59 0 59 0 1
abbrev n8:=d n7 n7
abbrev Py:=f n8 (a n5 hW)
abbrev pKJ:=h (c (h pKD pKE) (a (a (a g5 pKF) f3) (b (ml 3 119 0 0 0 3) (ml 3 119 0 0 119 0)))) (l (a (a Bz Bz) tV) (j (a (f zB (a (f dZ pKH) hB)) pKI) (r Py Py)))
abbrev n9:=d jH jH
abbrev Pz:=w cX jN
abbrev PA:=n cX Pz
abbrev C1:=g nG nG
abbrev pKK:=a sW sW
abbrev pKL:=a (n dF C1) pKK
abbrev PB:=a (h (c CF CF) (g (e (j hU puW) n9) (g PA PA))) (c pKL pKL)
abbrev pKM:=b gC AG
abbrev pKN:=a (h CF (a (g pKM jN) C1)) BX
abbrev pKO:=A 9 (h PB PB) (A 6 PB (l pKN pKN))
abbrev pKP:=E 42 pKC (B 30 (v pKJ pKJ) (A 15 pKO pKO))
abbrev pKQ:=ml 4 18 0 36 0 2
abbrev PC:=c eL (b pKQ pKQ)
abbrev pKR:=m d4 PC
abbrev pKS:=a pKR (a PC PC)
abbrev PD:=c pKS pKS
abbrev PE:=ml 7 14 0 49 7 0
abbrev pKT:=ml 14 15 0 105 0 7
abbrev pKU:=ml 14 30 0 210 0 7
abbrev pKV:=A 7 PD (a (a (F 7 (b PE PE) (g (E 6 e5 (s lF lF)) g4)) (b pKT pKT)) (b pKU pKU))
abbrev pKW:=ml 4 34 0 68 0 2
abbrev pKX:=a pKR (c (a bB aK) (b pKW pKW))
abbrev pKY:=ml 14 61 0 427 0 7
abbrev h2:=A 7 (A 7 (a PD PD) pKV) (A 7 (a (c pKX pKX) (b pKY pKY)) pKV)
abbrev pKZ:=ml 2 118 0 202 17 0
abbrev pK0:=ml 2 59 0 98 10 0
abbrev pK1:=a (d pKZ pKZ) (a (d pK0 pK0) pIZ)
abbrev pK2:=d C0 C0
abbrev pK3:=h i1 xL
abbrev pK4:=a (a dB dB) fN
abbrev pK5:=a pK4 pAF
abbrev PF:=d pK5 pK5
abbrev pK6:=d dB dB
abbrev PG:=d fN fN
abbrev pK7:=a (h pK6 (o xA (g gC K5))) PG
abbrev pK8:=d BY BY
abbrev C2:=a (a a5 (a mB ptJ)) f1
abbrev pK9:=a C2 C2
abbrev pLA:=a x6 cC
abbrev C3:=f (f pK9 (f C2 (a (a rV aX) f1))) (f pK9 (f C2 (a pLA f1)))
abbrev pLB:=D 2 C3 C3
abbrev PH:=a Gp cH
abbrev pLC:=a pm5 cH
abbrev pLD:=f pLC (a (a tT aQ) cH)
abbrev pLE:=y (j Pw Pw) (p (ml 2 474 0 198 375 0) (f (f (a pJG PH) pLD) (f (a PH pLC) pLD)))
abbrev PI:=C 15 (h (y (c pK1 pK1) (y (ml 4 237 0 456 123 0) (h (a pK2 pK2) (h (d f3 f3) (a (a pK3 (d aR aR)) (d dO dO)))))) (o (ml 6 237 0 858 94 0) (h (a PF PF) (h PF (a pK7 (a pK8 pK8)))))) (D 7 (D 4 pLB pLB) pLE)
abbrev pLF:=D 91 (B 46 pKP pKP) (D 77 h2 (B 63 h2 (B 49 h2 (B 35 h2 (B 21 h2 PI)))))
abbrev pLG:=a M8 M8
abbrev pLH:=f (f pLG (f n8 (a pHI hW))) (f pLG Py)
abbrev pLI:=d iZ iZ
abbrev C4:=e pwS aG
abbrev h3:=d C4 C4
abbrev tW:=n cG h3
abbrev C5:=d mM mM
abbrev PJ:=a (f pLI (a tW pnU)) C5
abbrev PK:=n cG (n kE jY)
abbrev oA:=a s6 s6
abbrev h4:=d oA oA
abbrev pLJ:=a PK h4
abbrev pLK:=h (f PJ PJ) (j PJ (j C5 (f pLJ pLJ)))
abbrev PL:=D 10 (q pLH pLH) (t pLK pLK)
abbrev pLL:=D 14 PL PL
abbrev pLM:=C 56 (E 15 PL (D 11 pKC (D 7 (q C3 C3) pLE))) (C 28 pLL pLL)
abbrev pLN:=B 14 h2 h2
abbrev pLO:=B 28 pLN pLN
abbrev pLP:=B 168 (B 85 pLM pLM) (E 112 (B 42 h2 (B 21 PI PI)) (D 56 pLO pLO))
abbrev pLQ:=ml 14 14 0 28 0 12
abbrev pLR:=ml 7 12 0 21 9 0
abbrev PM:=b (ml 7 12 0 0 0 7) (ml 7 12 0 0 12 0)
abbrev PN:=ml 3 7 0 21 0 0
abbrev pLS:=a YF (d PN (b PN PN))
abbrev pLT:=e l5 j2
abbrev pLU:=n (d pLT pLT) (d r4 r4)
abbrev pLV:=b pqN (b rP (b rP rP))
abbrev pLW:=b Cq Oq
abbrev pLX:=g pLW pLW
abbrev pLY:=O 1 prX (b pu1 mS)
abbrev PO:=ml 6 14 0 56 0 2
abbrev pLZ:=a Kw Kw
abbrev pL0:=d pLZ pLZ
abbrev pL1:=w (b PO (b PO (b PO (e dT w8)))) (d pL0 pL0)
abbrev pL2:=ml 6 26 0 104 0 2
abbrev pL3:=ml 6 13 0 52 0 2
abbrev PP:=a (c gZ O6) La
abbrev PQ:=ml 5 25 0 10 23 0
abbrev pL4:=e fL hJ
abbrev PR:=n eX pL4
abbrev pL5:=a bU fZ
abbrev pL6:=b (a (X 18 0 0 (V fO) fO) pvI) (d pL5 pL5)
abbrev PS:=d B7 B7
abbrev tX:=d qY qY
abbrev pL7:=j (d PS PS) (j (d tX tX) (B 1 PP PP))
abbrev pL8:=C 4 (d (f (b pL2 pL2) (f (b pL3 pL3) PP)) (a (d PQ (b (b PQ PQ) (a PR (e aQ c0)))) (a pL6 pL6))) (D 2 pL7 pL7)
abbrev pL9:=F 10 (F 6 (s (b (g (c iZ (b Iv Iv)) (b pLQ pLQ)) (g (g (b pLR (b pLR JF)) (b PM PM)) (c n3 (e qP (c n3 n3))))) KH) (q (h (g (b (m (O 1 j8 Cg) (g (b yV (b Ib Ib)) nE)) (c pLS pLS)) (d pLU pLU)) pLV) (a (F 2 (b pLX pLX) (d (f pLY pLY) (d Og Og))) pL1))) (z pL8 pL8)
abbrev pMA:=g Kd Kd
abbrev pMB:=g KC KC
abbrev pMC:=n YD ppC
abbrev pMD:=b pMC pMC
abbrev pME:=c mW mW
abbrev pMF:=ml 3 13 0 36 1 0
abbrev pMG:=b pMF pMF
abbrev pMH:=d pMG pMG
abbrev pMI:=c pMH pMH
abbrev pMJ:=ml 4 13 0 40 3 0
abbrev oB:=Z 6 0 0 (U (V (U gR))) cQ
abbrev pMK:=g oB oB
abbrev pML:=n Ao (a pMK pMK)
abbrev kR:=ml 3 4 0 3 3 0
abbrev tY:=n kR (e zT j0)
abbrev pMM:=d tY tY
abbrev pMN:=g (d (e mK (b pMJ pMJ)) (d pML pML)) (d pMM pMM)
abbrev pMO:=n kG rZ
abbrev pMP:=a pMO mZ
abbrev pMQ:=c (f (f pMP pMP) Nk) (a Nl Nl)
abbrev pMR:=ml 5 15 0 15 0 4
abbrev pMS:=e Ia (b pMR pA1)
abbrev pMT:=a pMS pMS
abbrev pMU:=a pMT pMT
abbrev tZ:=b IK fC
abbrev PT:=a tZ tZ
abbrev C6:=ml 5 5 0 10 0 3
abbrev pMV:=b C6 (b C6 C6)
abbrev t0:=d nN nN
abbrev pMW:=d t0 t0
abbrev PU:=ml 6 15 0 60 5 0
abbrev pMX:=e PU (d PG PG)
abbrev PV:=g pLV pL1
abbrev PW:=s PV PV
abbrev oC:=ml 3 237 0 237 0 2
abbrev pMY:=ml 5 59 0 0 0 5
abbrev pMZ:=b pMY (b pMY (ml 5 59 0 0 59 0))
abbrev pM0:=a (D 2 KM KN) m5
abbrev PX:=ml 3 30 0 30 0 2
abbrev t1:=f XX iT
abbrev PY:=ml 3 59 0 59 0 2
abbrev PZ:=c (h pM0 (y PX t1)) (d PY (b PY PY))
abbrev pM1:=ml 5 119 0 0 0 5
abbrev pM2:=ml 5 119 0 0 119 0
abbrev pM3:=b pM1 pM2
abbrev pM4:=b PX PX
abbrev P0:=d pM4 pM4
abbrev P1:=e t1 P0
abbrev pM5:=E 21 (b oC oC) (A 11 (C 10 (a pMZ pMZ) (t PZ PZ)) (C 11 (b pM1 pM3) (A 6 PZ (h P1 P1))))
abbrev C7:=j (a (f pC CX) (a pC cH)) (f (f pC (a iT aQ)) (a CX cH))
abbrev pM6:=y oC C7
abbrev pM7:=ml 3 118 0 118 0 2
abbrev P2:=a pM0 (a m5 m5)
abbrev pM8:=ml 3 119 0 119 0 2
abbrev pM9:=f iT iT
abbrev pNA:=t (E 4 (b pM7 pM7) (j P2 P2)) (E 5 (b pM8 pM8) (h P2 (y (ml 3 60 0 60 0 2) (f pM9 CX))))
abbrev pNB:=a Pu cH
abbrev pNC:=ml 3 237 0 15 232 0
abbrev pND:=y pNC (o pNC (h pKD (h f3 (a (a wL aR) (a g6 (b (ml 3 17 0 0 0 3) (ml 3 17 0 0 17 0)))))))
abbrev pNE:=n BN (g Ku Ku)
abbrev C8:=d n6 n6
abbrev P3:=b M9 nP
abbrev pNF:=b M9 P3
abbrev pNG:=e C8 (a pNF pNF)
abbrev pNH:=ml 2 59 0 116 1 0
abbrev pNI:=ml 2 30 0 60 0 0
abbrev pNJ:=d (a (d pNH pNH) (a pIY (d pNI pNI))) tV
abbrev pNK:=w rY iP
abbrev pNL:=b o7 o7
abbrev pNM:=ml 4 30 0 90 0 1
abbrev C9:=b pNM C8
abbrev pNN:=a (a (a (a pNK pNK) (d aP pNL)) C9) (a C9 C9)
abbrev pNO:=ml 2 9 0 18 0 0
abbrev pNP:=d pNO pNO
abbrev pNQ:=a fA pNP
abbrev pNR:=a (a (n rY (g iP iP)) (b (ml 4 18 0 54 0 1) (d pNQ pNQ))) C9
abbrev pNS:=a (a pNR pNR) pNN
abbrev pNT:=ml 2 237 0 10 232 0
abbrev pNU:=ml 2 59 0 88 15 0
abbrev pNV:=ml 2 29 0 44 7 0
abbrev pNW:=a (d pNU pNU) (a (d pNV pNV) n6)
abbrev pNX:=d pNW pNW
abbrev pNY:=b nK aY
abbrev P4:=x mU mU
abbrev pNZ:=e pNM (d C8 C8)
abbrev pN0:=b pzB hK
abbrev P5:=ml 3 30 0 30 20 0
abbrev P6:=ml 4 59 0 177 0 1
abbrev P7:=b P6 (b P6 P6)
abbrev Da:=g cQ cQ
abbrev P8:=ml 4 15 0 45 0 1
abbrev P9:=b P8 (b P8 P8)
abbrev pN1:=f (a P7 P7) (f P7 (a (a (f iQ (n dV Da)) P9) (a P9 P9)))
abbrev Qa:=u pN1 pN1
abbrev pN2:=ml 9 27 0 9 26 0
abbrev oD:=ml 4 9 0 9 0 3
abbrev pN3:=b oD oD
abbrev pN4:=d pN3 pN3
abbrev pN5:=c pN4 pN4
abbrev pN6:=g pN5 pN5
abbrev pN7:=a (b pN2 (b pN2 (a pfV (b (ml 9 16 0 0 0 9) (ml 9 16 0 0 16 0))))) (a pN6 pN6)
abbrev Qb:=ml 9 59 0 0 59 0
abbrev pN8:=ml 7 9 0 9 0 6
abbrev pN9:=b oD jD
abbrev Qc:=b Il ppO
abbrev pOA:=B 93 (A 39 (A 19 pL9 pL9) (C 21 (A 9 (t (s (g (e (b (a (g (e b2 aD) bE) cM) (b KT KT)) (b pMA pMA)) (b pMB pMB)) (l (a pMD pMD) (b (e (f psK eN) (a pME pME)) (a pMI pMI)))) (F 2 KH (F 1 pMN pMN))) (l (o pMQ pMQ) (l (d pMU pMU) (a (a (d (e iD (a hG mZ)) prI) (b tZ tZ)) (b PT PT))))) (A 12 (A 6 (s (m (c (d (e MZ (a pMV pL4)) (a t0 t0)) (a pMW pMW)) (c pMX pMX)) PV) PW) (A 6 PW PW)))) (B 18 (C 39 (C 15 pM5 (C 9 (l pM6 pM6) (E 9 oC (E 6 C7 (y C7 C7))))) (C 18 pM5 (C 9 (E 9 oC pNA) (C 9 (d oC (a (a pNB PH) (a (a CY cH) (a cH cH)))) pNA)))) (C 9 (l (c (y pND pND) (a (a (a (a Kx Kx) (a pNE pNE)) (a pNG pNG)) (e pNJ (d pNJ pNN)))) (l (d pNS pNS) (E 1 (E 2 pNT (D 2 pNT (f (a (f qK tM) n8) (f n8 (a tM hW))))) (f (e (ml 4 118 0 354 0 1) (d pNX pNX)) (f (a (a (m pNY P4) (a P4 P4)) pNZ) (a (d (f w8 (a (E 1 pHV pN0) (b Ka (ml 4 8 0 24 2 0)))) (d P5 (a d7 d7))) pNZ)))))) (z (q Qa Qa) (l Qa (h (a pN7 pN7) (h (b Qb (b Qb (b (ml 9 59 0 0 0 9) Qb))) (a (a (s (b pN8 (b pN8 pfS)) (c (y oD (o oD pIN)) (d oD pN9))) Qc) (a Qc Qc))))))))
abbrev pOB:=B 170 pOA pOA
abbrev Qd:=a O9 mH
abbrev Qe:=ml 5 13 0 30 7 0
abbrev Db:=b Qe (b Qe Qe)
abbrev pOC:=d (r Qd Qd) (d Db Db)
abbrev eO:=ml 13 15 0 90 0 7
abbrev Dc:=b eO eO
abbrev kS:=b eO Dc
abbrev pOD:=b kS kS
abbrev Dd:=a kS kS
abbrev pOE:=a (a (F 2 pOC pOC) pOD) (b Dd Dd)
abbrev Qf:=f aT iT
abbrev pOF:=a jJ Ih
abbrev pOG:=d (d o7 mX) Gm
abbrev Qg:=a (a A1 aR) (a wO wO)
abbrev Qh:=f eV eV
abbrev pOH:=j Qf Qh
abbrev Qi:=ml 6 59 0 282 12 0
abbrev pOI:=a hP fR
abbrev pOJ:=B 13 (C 4 pOE pOE) (B 6 (l (l (a (e Qf (b (ml 4 29 0 56 15 0) (d pOF pOF))) (a pOG pOG)) (p Qg (p (ml 3 59 0 36 47 0) (d pOH Qg)))) (l (b Qi (b Qi Qi)) (p Qg (e pOH (a (a pOI sA) (S 0 sA sA)))))) pHL)
abbrev pOK:=a iJ iJ
abbrev pOL:=c (E 2 pcJ FX) (a JT pOK)
abbrev pOM:=ml 13 29 0 174 0 7
abbrev pON:=b pOM pOM
abbrev pOO:=b pON pON
abbrev De:=b sI sI
abbrev oE:=b De De
abbrev pOP:=e dN (d eA (b eA eA))
abbrev pOQ:=a pOP pOP
abbrev pOR:=A 9 (b (q pOL pOL) (c pOO pOO)) (s (c (d (y s3 s3) oE) (e sI pOQ)) (l pOQ (d (b LQ De) oE)))
abbrev pOS:=D 2 (ml 2 26 0 10 21 0) (f mC mC)
abbrev pOT:=e pOS (b CE (b CE CE))
abbrev Qj:=b c1 c1
abbrev Qk:=d Qj Qj
abbrev pOU:=c s3 Qk
abbrev Df:=ml 4 26 0 26 0 3
abbrev Ql:=b Df (c A9 A9)
abbrev pOV:=e c1 (e c1 Ql)
abbrev pOW:=e c1 (e c1 pOV)
abbrev pOX:=c pOU pOW
abbrev t2:=b CU tS
abbrev pOY:=g pOX t2
abbrev Qm:=ml 26 29 0 377 0 13
abbrev Qn:=b Qm Qm
abbrev pOZ:=h (b Qm Qn) pOY
abbrev pO0:=a dF dF
abbrev Qo:=E 1 l5 IT
abbrev pO1:=a Qo Zj
abbrev Qp:=a pG6 J9
abbrev pO2:=ml 7 13 0 42 7 0
abbrev pO3:=b pO2 pO2
abbrev Dg:=b pO3 pO3
abbrev t3:=b Dc Dc
abbrev pO4:=ml 13 30 0 180 0 7
abbrev pO5:=b pO4 pO4
abbrev pO6:=b pO5 pO5
abbrev Qq:=c pO6 pO6
abbrev pO7:=a (g (c (e (B 1 (ml 4 26 0 56 12 0) (f pO0 pO1)) (a Qp Qp)) (a Dg Dg)) (g t3 t3)) Qq
abbrev pO8:=g (n cP bU) Lk
abbrev Qr:=ml 13 15 0 30 0 11
abbrev Qs:=b Qr mE
abbrev pO9:=h (g (q (a (g pO8 pO8) (b (ml 6 15 0 15 0 5) (c tR (c tR tR)))) (j (c tX tX) (r L1 L1))) (g (b Io l0) (c tZ (b (ml 7 15 0 35 10 0) B2)))) (l (a Qs Qs) (c P1 (c P0 P0)))
abbrev pPA:=b (ml 7 27 0 35 22 0) (a JT zG)
abbrev Qt:=ml 3 10 0 15 5 0
abbrev Qu:=e Qt fW
abbrev pPB:=g cB cB
abbrev t4:=a (m qI pPB) zG
abbrev pPC:=c t4 t4
abbrev pPD:=c mI mI
abbrev t5:=d bP j2
abbrev pPE:=ml 7 27 0 81 0 4
abbrev pPF:=b pPE pPE
abbrev Qv:=b pPF pPF
abbrev pPG:=c (d (p (a (a t5 t5) pr5) (d pFN (e (ml 2 27 0 20 17 0) piC))) Qv) (d Qv Qv)
abbrev pPH:=s pPG pPG
abbrev pPI:=b Oc Oc
abbrev pPJ:=n hM (n hL (x MY MY))
abbrev pPK:=b AC AC
abbrev pPL:=x pPK pPK
abbrev pPM:=e (ml 3 27 0 36 15 0) puI
abbrev Dh:=d BT BT
abbrev oF:=e Dh h4
abbrev Di:=x j8 j8
abbrev pPN:=b rM rM
abbrev pPO:=d pPN pPN
abbrev pPP:=m (w (w b7 Di) pPO) oF
abbrev pPQ:=c BQ BQ
abbrev pPR:=n gE g3
abbrev pPS:=d pPR (d eE cV)
abbrev Qw:=b cW d3
abbrev pPT:=b (ml 5 15 0 10 13 0) (a Qw PR)
abbrev pPU:=x hM hM
abbrev pPV:=m (g m7 hG) (e fL pDE)
abbrev pPW:=X 7 0 0 (V nH) pu4
abbrev pPX:=b pPW pPW
abbrev pPY:=n pqU pB4
abbrev Qx:=a pvT Ak
abbrev pPZ:=o (g (c nF nF) (c nF (c Gm nF))) (c (e (j (f hG pyV) (B 2 jV pvD)) Qx) (c Qx Qx))
abbrev pP0:=B 21 (B 12 (W pO9 pO9) (A 6 (o (s (c pPA (a (n gT Qu) (a OG OG))) (l pPA (p ptT (a Mb fP)))) (s (b pPC pPC) (l (b t4 t4) (c (b pvE piR) (b pPD pPD))))) pPH)) (A 12 (B 6 (l (a (e (n p0 pH2) (g pPI pPI)) (b Qr (b mE (c (e j1 M4) pxR)))) (G 3 (c pPJ (g pPL pPL)) (s (a On On) (G 3 (w JS nO) (x (x pKM pG2) KR))))) (s (o (c pPM pPM) (F 2 (g (e (f i3 pmJ) Qp) (g (b CO CO) oF)) (r pPP pPP))) (o (g (c pPQ pPQ) (b (ml 15 15 0 30 0 13) (e cK Iz))) (c (e (h fE (f pk5 pt0)) (a (a pPS pPS) pPT)) (c CG CG))))) (B 6 (l (l (a pPJ (a pPU pPU)) (b (l Nw (h dH (a xL A2))) (a pPV pPV))) (f (F 2 (g pPX pPX) (u pPY pPY)) (F 1 By (e (B 1 (ml 6 14 0 48 6 0) (a (g wU r3) La)) By)))) (s pPZ pPZ)))
abbrev pP1:=a poW (c yM yM)
abbrev pP2:=ml 7 29 0 140 9 0
abbrev pP3:=ml 5 29 0 100 9 0
abbrev Qy:=ml 3 7 0 3 6 0
abbrev pP4:=b Qy c7
abbrev pP5:=a (a g7 g7) bK
abbrev pP6:=d pP5 pP5
abbrev pP7:=c (a (g (d po1 pP4) (X 28 0 0 (V lC) gD)) (e m3 (e m3 (e m3 (e m3 (d m3 bO)))))) (b (ml 8 26 0 96 14 0) (c pP6 pP6))
abbrev oG:=c mB mB
abbrev pP8:=c gZ (e p1 oG)
abbrev pP9:=f pP8 pP8
abbrev pQA:=q (c pv0 pC2) pP9
abbrev Qz:=ml 7 26 0 77 15 0
abbrev pQB:=b Qz Qz
abbrev pQC:=b Qz (b pQB pQB)
abbrev pQD:=b CU (b t2 t2)
abbrev QA:=b CV pI9
abbrev Dj:=d CV (b QA QA)
abbrev t6:=ml 7 26 0 91 13 0
abbrev pQE:=c aB e8
abbrev QB:=ml 5 7 0 25 2 0
abbrev pQF:=b QB QB
abbrev t7:=b lC (g mB pQF)
abbrev QC:=ml 8 26 0 120 11 0
abbrev Dk:=ml 7 26 0 105 11 0
abbrev QD:=b Dk (b Dk Dk)
abbrev t8:=ml 3 26 0 33 15 0
abbrev pQG:=b t8 t8
abbrev pQH:=s (c (a (m (e gH (d bC bC)) t7) rS) (b QC (b QC QC))) (l QD (c (a pxC jZ) (d pQG pQG)))
abbrev pQI:=ml 3 13 0 21 6 0
abbrev pQJ:=b pQI pQI
abbrev pQK:=e Qd (d pQJ pQJ)
abbrev pQL:=f pBD tC
abbrev pQM:=c Dd Dd
abbrev Dl:=ml 5 13 0 35 6 0
abbrev kT:=n a7 aY
abbrev pQN:=e Dl (e Dl (d Dl (b Dl (m (d a7 a7) (n a7 kT)))))
abbrev pQO:=d Dg Dg
abbrev pQP:=c (b (l piB (p (ml 2 26 0 14 19 0) LP)) (a pQN pQN)) (a pQO pQO)
abbrev pQQ:=s pQP pQP
abbrev pQR:=A 25 (B 13 (B 4 (a (g (c pOV (c Ql Ql)) t2) (b Pp pI4)) (j (B 2 (ml 26 29 0 319 0 15) (q (c pP1 (b pP2 pP2)) (q pP1 (c (f z4 lG) (b pP3 pP3))))) (F 1 pP7 pP7))) (A 7 (g (b (s pQA pQA) (c pQC pQC)) pQD) (g (C 7 (S 0 Dj Dj) (d (B 7 t6 (E 4 s3 (D 2 yP yP))) (b t6 (b t6 pQE)))) pQD))) (B 12 (W (A 4 pQH pQH) (a (g (l (f pQK pQK) (c (p (ml 3 26 0 42 12 0) (o (ml 3 26 0 12 22 0) pQL)) (a Db Db))) (g kS kS)) pQM)) (A 6 pQQ pQQ))
abbrev pQS:=a LI LI
abbrev pQT:=d Dk (b QD QD)
abbrev QE:=ml 3 14 0 27 5 0
abbrev QF:=d QE (b QE QE)
abbrev pQU:=d QF QF
abbrev pQV:=ml 7 14 0 42 0 4
abbrev QG:=b pQV pQV
abbrev QH:=c (c Ax aA) QG
abbrev pQW:=e pdQ iZ
abbrev pQX:=d pQW (e At (S 0 fR fR))
abbrev pQY:=b q9 q9
abbrev pQZ:=d (b (l pQU (p jK (p pEJ Ck))) (b QH QH)) (b QH (e pQX (d pQY pQY)))
abbrev pQ0:=ml 7 27 0 27 0 6
abbrev Dm:=ml 5 27 0 81 0 2
abbrev pQ1:=b pQ0 (e Dm (e Dm (d Dm (b Dm (d piQ (d hF (b hF hF)))))))
abbrev QI:=e fG (e fG Jg)
abbrev pQ2:=b QI QI
abbrev pQ3:=ml 6 27 0 126 6 0
abbrev QJ:=g m8 m8
abbrev pQ4:=ml 6 7 0 30 2 0
abbrev t9:=b i2 cZ
abbrev pQ5:=w m8 t9
abbrev pQ6:=d pQ5 pQ5
abbrev QK:=d AU eB
abbrev pQ7:=a (n cG jY) h4
abbrev Dn:=S 0 bH aV
abbrev pQ8:=c Dn Dn
abbrev pQ9:=c (d tG tG) (a (m H8 t7) (a t7 t7))
abbrev pRA:=d qD qD
abbrev uA:=ml 6 9 0 9 0 5
abbrev pRB:=m cV prF
abbrev uB:=d cV m8
abbrev QL:=ml 6 14 0 60 4 0
abbrev pRC:=s (e (a (d pRA pRA) (b uA (b uA pRB))) (d (n i2 pvH) (n uB prN))) (g (p QL (m (Z 21 3 0 (U (V (U (e dU t9)))) (V (U pp7))) (x Mt Mt))) (g Bd Bd))
abbrev pRD:=b lK lK
abbrev pRE:=ml 7 12 0 36 0 4
abbrev pRF:=b pRE pRE
abbrev pRG:=ml 7 9 0 18 0 5
abbrev pRH:=l (a (n (b (b lC gD) t7) (d wQ pRD)) (d (c aA Ah) (d q9 pQX))) (d (h (b pRF pRF) (G 3 (b Gx Gx) (o pRG (o pRG (p tQ (s bE (p bQ lF))))))) (d QK CG))
abbrev pRI:=n Qt A4
abbrev pRJ:=e (a nJ (d pwD prD)) (b pRI pRI)
abbrev pRK:=e f0 kK
abbrev pRL:=ml 3 26 0 48 10 0
abbrev pRM:=b pRL pRL
abbrev pRN:=l (f KD KD) (l pRM (c pQL pRM))
abbrev QM:=ml 26 30 0 360 0 14
abbrev pRO:=ml 7 26 0 119 9 0
abbrev QN:=ml 2 8 0 6 5 0
abbrev pRP:=a Bj Bj
abbrev pRQ:=e QN pRP
abbrev pRR:=E 1 QN v7
abbrev QO:=ml 4 8 0 20 3 0
abbrev pRS:=l (b pRO pRO) (f (F 2 (c pRQ pRQ) (c (E 2 QN wK) HU)) (F 1 CO (c pRR (b QO QO))))
abbrev pRT:=e iW f7
abbrev pRU:=a JR pRT
abbrev pRV:=c lE lE
abbrev pRW:=c iD pRV
abbrev pRX:=a lB lB
abbrev pRY:=m lW (e iW pRT)
abbrev Do:=b eO pOD
abbrev pRZ:=a Do Do
abbrev pR0:=c pRZ pRZ
abbrev pR1:=d fD fD
abbrev pR2:=b kP kP
abbrev pR3:=D 2 (c (b pcC hN) (d pCK pPT)) (w (b (r p7 p7) (c pR1 pR1)) (b pR2 pR2))
abbrev QP:=n sQ s5
abbrev pR4:=o (b kC kC) (o kC (q (n cG pLI) (g (H 2 (d d5 d5) (F 1 tW tW)) (c QP QP))))
abbrev pR5:=F 5 (d kS (b Dc (b eO (b eO (b eO (b eO (b eO (b eO (e aO Y7))))))))) (d (b (c Ht pbJ) t3) (b t3 t3))
abbrev qUY:=A 171 (C 86 (D 41 (A 21 pOJ pOJ) (B 15 (A 13 pOR pOR) (B 2 (h (h (s (q pOT pOT) pOX) pOY) pOZ) (f pO7 pO7)))) (A 43 pP0 pP0)) (C 87 (D 42 pQR pQR) (A 45 (A 21 (L 12 (L 6 (b (b (o CQ (r (c pOS pQS) (c (b (ml 3 26 1 50 0 0) ppF) pQS))) (b CQ pH5)) (c pQT pQT)) (L 3 pQZ pQZ)) (B 6 (l (y pQ1 (b (o pQ0 pyO) pQ2)) (y pQ1 (b (l pr6 Of) pQ2))) (l (y (e (b pQ3 pQ3) (a (m (d QJ QJ) (d pQ4 (b pQ4 sR))) (a pQ6 pQ6))) (d (y QK (j pQ7 (f PK PK))) (a (e (ml 4 13 0 12 10 0) (m Kc (e pQ8 (a pnW mU)))) (b QG QG)))) (o pQ9 (b (G 3 O7 pIS) pQ9))))) (B 9 (B 6 (s pRC pRC) (s pRH pRH)) (B 6 (l (a pRJ pRJ) (b (a pz1 kC) (c pRK pRK))) pPH))) (A 20 (D 9 (B 6 (b (F 5 pRN pRN) Qq) (b (B 6 QM (s pRS pRS)) Qq)) (b (B 9 pQM (b (l (v (e (ml 2 30 0 18 21 0) (a pRU pRU)) (h pRW pRW)) (c (l pRX (f wC eV)) (a pRY pRY))) (b QM QM))) pR0)) (B 10 (v (j pR3 pR3) (h pR4 pR4)) (F 5 pR5 pR5)))))
abbrev pR6:=a Pu aK
abbrev pR7:=a CP pJV
abbrev pR8:=ml 2 117 0 117 0 1
abbrev QQ:=ml 2 60 0 60 0 1
abbrev pR9:=a (d pR8 pR8) (a sY (d QQ QQ))
abbrev QR:=a aK aK
abbrev pSA:=e (ml 2 118 0 0 0 2) (a Ac QR)
abbrev QS:=a C4 C4
abbrev QT:=d QS QS
abbrev Dp:=o kR dS
abbrev pSB:=n (y kR Dp) h3
abbrev uC:=a oA oA
abbrev pSC:=a uC uC
abbrev QU:=a QT (a h3 (a Ai h3))
abbrev pSD:=y (a (a (c pR6 pR6) (a (c CY CY) (a (c aQ aQ) j3))) (c pR7 pR7)) (y (c pR9 pR9) (h (d pSA pSA) (a (a (h QT (h h3 pSB)) (d pSC pSC)) (a QU C5))))
abbrev QV:=a (a (a JH BA) pyD) (a f3 (a (a hO aR) dO))
abbrev pSE:=a a3 g0
abbrev pSF:=j (a (f g5 NA) f3) (j (a (a pSE pSE) BA) (j dO Px))
abbrev pSG:=p (b (ml 3 237 0 24 229 0) QV) (d pSF QV)
abbrev pSH:=p QV (d pSF (a (a Pv Pv) (a pJJ Nr)))
abbrev uD:=a xC aA
abbrev pSI:=f (d dF dF) (d q1 lI)
abbrev pSJ:=b t6 t6
abbrev pSK:=b pSJ pSJ
abbrev Dq:=ml 17 26 0 221 13 0
abbrev pSL:=b Dq (b Dq Dq)
abbrev pSM:=r sS sS
abbrev pSN:=b kR kR
abbrev QW:=x pSN pSN
abbrev pSO:=Z 12 0 0 (U (V (U iO))) (V (U QW))
abbrev pSP:=m CR (g pSO pSO)
abbrev pSQ:=ml 10 13 0 50 8 0
abbrev pSR:=a (b pSQ pSQ) pHQ
abbrev pSS:=b (q (B 7 (ml 7 26 0 49 19 0) (C 4 LP (j pSM pSM))) (B 2 (ml 8 26 0 104 13 0) (f Pg Pg))) (c (a pSP pSP) (b pSR pSR))
abbrev pST:=A 18 (g (e (D 2 (e t8 (d t8 uD)) (f pSI pSI)) (d pSK pSK)) (b Dq (b pSL pSL))) (F 9 pSS pSS)
abbrev pSU:=a pIR IQ
abbrev pSV:=ml 4 26 0 52 13 0
abbrev QX:=b pSV pSV
abbrev pSW:=g (l (c HY QX) pSU) tS
abbrev QY:=g Pn Pn
abbrev pSX:=g QY tS
abbrev pSY:=r mC mC
abbrev pSZ:=c pOU (c Qk Qk)
abbrev QZ:=B 66 (C 9 (E 6 pSD (o pSG pSG)) (E 6 pSD (o pSH pSH))) (A 26 (A 20 pST pST) (B 13 (A 10 (h Qn (g (l De pSU) tS)) (t pSW pSW)) (B 13 (a (a Qn (g QY QY)) (a pSX pSX)) (A 10 pOZ (A 6 (g (c (C 4 (d c1 Qj) (B 4 (ml 4 26 0 20 21 0) (j pSY pSY))) pOW) t2) (s pSZ pSZ))))))
abbrev pS0:=ml 7 10 0 40 0 3
abbrev Q0:=O 1 gO tI
abbrev pS1:=D 5 QA (H 2 (p gT pAZ) (B 2 (b pS0 pS0) (F 1 Q0 Q0)))
abbrev Q1:=ml 13 29 0 203 0 6
abbrev pS2:=b rR rR
abbrev pS3:=d pS2 pS2
abbrev pS4:=g (m zY Qu) (c pS3 pS3)
abbrev pS5:=a aA (a aS aH)
abbrev pS6:=a pS5 cH
abbrev Q2:=ml 4 5 0 15 0 1
abbrev kU:=b Q2 Q2
abbrev pS7:=m (e bD aZ) kU
abbrev pS8:=l (c pS6 pS6) (c (j XY pM9) (a (e (ml 2 29 0 8 25 0) (a (a NJ NJ) j1)) (a (e gF (d gF lE)) (a i3 pS7))))
abbrev pS9:=B 6 (a (b Q1 (b Q1 Q1)) (a pS4 pS4)) (o pS8 pS8)
abbrev Q3:=ml 3 13 0 24 5 0
abbrev pTA:=ml 9 13 0 72 5 0
abbrev pTB:=g lI lI
abbrev pTC:=c Pe (g pp0 pTB)
abbrev pTD:=d oE oE
abbrev h5:=ml 13 15 0 75 0 8
abbrev pTE:=b h5 h5
abbrev Dr:=c cR cR
abbrev pTF:=c aP Dr
abbrev pTG:=d (b (l Xm FH) (b h5 (b pTE pTE))) (b h5 (b h5 (b h5 (b h5 (b h5 pTF)))))
abbrev pTH:=a j2 j2
abbrev Q4:=b kM Op
abbrev pTI:=n eT kU
abbrev pTJ:=u iX dG
abbrev pTK:=a (E 1 Q3 (a pTJ Bl)) HR
abbrev pTL:=ml 8 26 0 112 12 0
abbrev pTM:=n a8 O8
abbrev pTN:=g pTM pTM
abbrev Q5:=d QX QX
abbrev pTO:=B 2 (F 2 (q (a (e pTH (a Q4 Q4)) (b PE (m pTI pP))) (r pTK pTK)) (r (B 1 t8 (a (f a7 pN0) i4)) (B 1 (ml 12 26 0 156 13 0) (c (f (e jC (a cJ cJ)) pO1) (b pTL pTL))))) (F 2 (b pTN pTN) (c (e (B 2 HO peU) Q5) (c Q5 Q5)))
abbrev pTP:=a pJU QR
abbrev pTQ:=a cT cT
abbrev pTR:=a Bw pTQ
abbrev pTS:=d pTR pTR
abbrev pTT:=l (e (f (a (a lU lB) pRX) (u (ml 2 60 0 44 38 0) (S 0 (T 1 bK (a xR k9)) Xq))) (d pTP pTP)) (h (c pTS pTS) (a (e (h aA (a K1 aH)) A3) pzW))
abbrev pTU:=a (n bR aA) aQ
abbrev pTV:=f pJQ pJM
abbrev pTW:=ml 5 12 0 5 11 0
abbrev oH:=ml 5 5 0 20 0 1
abbrev Q6:=b n1 (b n1 (b n1 Ov))
abbrev Ds:=b oH oH
abbrev uE:=b oH Ds
abbrev Q7:=ml 7 17 0 51 0 4
abbrev pTX:=b Q7 Q7
abbrev pTY:=a (e pTW (d pTW (S 0 (Z 20 0 0 (U (V (U oH))) Q6) (x uE uE)))) (b Q7 (b pTX pTX))
abbrev Q8:=ml 7 61 0 183 0 4
abbrev pTZ:=b Q8 Q8
abbrev Q9:=a (a pS5 aK) QR
abbrev pT0:=a nZ zA
abbrev pT1:=d pKF px5
abbrev pT2:=a mM mM
abbrev pT3:=d pT2 pT2
abbrev pT4:=B 14 (B 4 pTT pTT) (C 7 (d (C 4 (j pJP (f pTU pTU)) (D 2 pTV pTV)) (a (a pTY pTY) (b Q8 (b pTZ pTZ)))) (B 7 (e (ml 3 119 0 168 63 0) (e Q9 (d Q9 Q9))) (E 7 (a (a (b Am pm9) (a pT0 pT0)) (a pT1 pT1)) (a (a (t (f tW tW) (h (L 1 hU hU) pSB)) C5) pT3))))
abbrev qU8:=K 1359 (K 676 (K 366 (K 198 (I 50 (K 24 (I 12 (I 6 (I 4 (I 2 qTI (N (V (U (F 1 pG7 pG7))))) (N (U (V (U (F 4 (b pG9 pG9) (F 2 pHD pHD))))))) (N (U (V (U pHL))))) (N (U (V (U (B 6 pHT pHT)))))) (N (U (V (U (A 12 pIA pIA)))))) (N (U (V (U (A 25 (C 12 (B 8 (q (a (h pq0 pIB) (b Pj (b Pj Pj))) (f pIC pIC)) (A 4 pIG pIG)) (A 6 pIQ pIQ)) (B 10 (b (v (A 4 (j (a pIS Pn) (j O8 (F 2 Pd (q fD Oi)))) (j pIT pIT)) (l (c pIV (d (ml 2 120 0 30 105 0) (a Po Po))) (c pIV (a pI0 pI0)))) (a (a pI2 pI2) (a (g (g pI3 pI3) tS) pI4))) (W pJA pJA)))))))) (N (U (V (U (B 99 pJ2 pJ2)))))) (N (U (V (D 183 pLF pLF))))) (N (U (V (C 338 pLP pLP))))) (N (U (V (A 679 (C 340 pOB pOB) (C 339 qUY (C 171 (D 84 QZ QZ) (D 87 QZ (A 44 (A 21 (B 12 (a (g (c (t pS1 pS1) (a Dj Dj)) (g Do Do)) pR0) (v pS9 pS9)) (A 12 (O 6 (B 2 (g (g (c mV (b Q3 Q3)) (b pTA pTA)) (g IP IP)) (d (b (f pTC pTC) (c oE oE)) (d pTD pTD))) (L 3 pTG pTG)) (B 6 pTO pTO))) (D 22 pT4 pT4)))))))))
abbrev pT5:=e (ml 2 29 0 26 16 0) HV
abbrev pT6:=c (c kF dO) BE
abbrev pT7:=c pT6 B0
abbrev Dt:=h (c pT5 pT5) pT7
abbrev pT8:=l Dt Dt
abbrev Ra:=A 6 pT8 pT8
abbrev pT9:=h Dt Dt
abbrev Rb:=a IJ dO
abbrev Rc:=a pO aR
abbrev pUA:=b (ml 6 59 0 0 59 0) (ml 6 59 0 0 0 6)
abbrev pUB:=c (c (f (j g5 Px) Rb) (a (a Rc dO) f3)) (e (ml 2 118 0 112 62 0) (a pUA (a (c Rc Rc) sX)))
abbrev Rd:=a iI aR
abbrev pUC:=f zB (a (f dZ (a (w bF w3) bJ)) hB)
abbrev pUD:=f pUC pUC
abbrev pUE:=a pvV BE
abbrev Re:=a pUE (b (ml 7 59 0 0 0 7) (ml 7 59 0 0 59 0))
abbrev pUF:=a At lO
abbrev pUG:=c pUF pUF
abbrev pUH:=g (g (c yZ fC) mE) (g eI eI)
abbrev pUI:=h (c (c pUG pUG) pk6) pUH
abbrev pUJ:=h (b (ml 14 29 0 0 29 0) (ml 14 29 0 0 0 14)) (c IE (c IC IC))
abbrev pUK:=C 12 Ra (v (h pUI pUI) (v (a (a pvW BB) (b (ml 13 59 0 0 0 13) (ml 13 59 0 0 59 0))) (h pUJ pUJ)))
abbrev pUL:=a (a pfL dO) (b (ml 3 60 0 0 0 3) (ml 3 60 0 0 60 0))
abbrev pUM:=r pUL pUL
abbrev pUN:=b (ml 12 59 0 0 59 0) (ml 12 59 0 0 0 12)
abbrev pUO:=ml 2 119 0 119 0 1
abbrev Rf:=e bQ iY
abbrev pUP:=b (ml 6 9 0 0 9 0) (ml 6 9 0 0 0 6)
abbrev pUQ:=m Rf pUP
abbrev pUR:=b (ml 6 17 0 0 17 0) (ml 6 17 0 0 0 6)
abbrev pUS:=C 7 (h (q pUM pUM) (h pUN (l (c sY sY) pyC))) (C 7 (a (c tV (c tV tV)) (b (ml 6 119 0 0 119 0) (ml 6 119 0 0 0 6))) (v (a (f n8 (a pLA hW)) (d pUO pUO)) (h (h (a (a pUQ pUQ) (b (ml 6 31 0 0 31 0) (ml 6 31 0 0 0 6))) (a px8 (a (m eF pUP) pUR))) (h pUA BC))))
abbrev pUT:=a (c Mo (a g2 g2)) pH3
abbrev Rg:=a bN (d hD hD)
abbrev Rh:=m d4 g4
abbrev Ri:=a HZ (c Rg Rg)
abbrev Du:=c (c (q mR (r mR mR)) Ri) (c Ri Ri)
abbrev Rj:=c mR (a (a fF (a rB cM)) g9)
abbrev Dv:=a pyL fF
abbrev pUU:=a qW qW
abbrev pUV:=f g9 (f fF (c jI pUU))
abbrev pUW:=f pUV pUV
abbrev Rk:=a y3 zH
abbrev pUX:=c Rk Rk
abbrev pUY:=ml 3 106 0 171 49 0
abbrev pUZ:=a bB aS
abbrev Dw:=a (a pUZ aT) pe3
abbrev Rl:=c Dw Dw
abbrev pU0:=c ph5 Rl
abbrev pU1:=s pAO (c pT6 BD)
abbrev pU2:=a Dw Dw
abbrev Rm:=a piJ Bv
abbrev pU3:=l pU2 (c (f (j aJ JZ) Rm) pU2)
abbrev pU4:=ml 2 12 0 16 4 0
abbrev pU5:=e (d pU4 pU4) (a xP xP)
abbrev pU6:=a Rh pnK
abbrev pU7:=l (h (c (a (g pU5 pU5) B1) (c pU6 pU6)) pUH) (h (b (ml 27 29 0 0 0 27) (ml 27 29 0 0 29 0)) (g (c (c pDM zH) pyS) (c Jg (c z9 (e fG QI)))))
abbrev pU8:=F 6 (c nW nW) (l qX qX)
abbrev Dx:=A 98 (C 48 (C 25 (A 12 Ra Ra) (C 13 (A 6 pT9 pT9) (C 7 (h pUB pUB) (c (C 4 (f (f Rb Rb) (a (f g5 Rd) f3)) (j pUD pUD)) (a Re Re))))) (A 24 pUK pUK)) (C 49 (C 21 (C 14 pUS pUS) (A 11 (A 6 (s (c (r pUT (c (a (f pyB pmL) (e Ir Ad)) (a bM Rg))) (a JP (g pk2 (g Rh Rh)))) Du) (s Du Du)) (t (s Du (q (r pUT Rj) (r Rj Rj))) (g (F 2 (s (c Dv Dv) (l Dv (c (q (a mV cF) (j bN (r mV mV))) Dv))) BI) pAP)))) (A 24 (F 14 (v (l (c pUW (a pUX pUX)) (q (r (b pUY pUY) (a MK Rk)) (f pU0 pU0))) (h pU1 pU1)) (C 9 (c (l pUW pU3) (a nW nW)) (l (h qX qX) (l (a Rl Rl) pU3)))) (F 12 (F 6 pU7 pU7) (F 6 pU8 pU8))))
abbrev pU9:=a pTH lU
abbrev uF:=b eF eF
abbrev pVA:=a uF nG
abbrev Dy:=d gW gW
abbrev uG:=a pVA Dy
abbrev Rn:=a uG uG
abbrev uH:=h (h Rn (o (ml 4 53 0 12 50 0) Om)) (h Rn pBV)
abbrev pVB:=E 6 (e (ml 2 210 0 120 150 0) (a (a Oj (a pU9 LH)) (a Oj (a pU9 (a LG lB))))) uH
abbrev uI:=c h4 h4
abbrev pVC:=g pCC uI
abbrev pVD:=a pVC pVC
abbrev Ro:=c n9 n9
abbrev Dz:=b pEL (a jZ jZ)
abbrev Rp:=O 1 iX pTJ
abbrev Rq:=w Rp nV
abbrev pVE:=f Dz (a (f uF Rq) Dy)
abbrev oI:=L 1 s6 Rp
abbrev DA:=a oI s5
abbrev pVF:=h Rn (h (a n9 (a kQ (b nR nR))) (j DA (f Rq Rq)))
abbrev pVG:=A 6 (j (j pVD (j Ro (g (e (u v7 v7) h4) uI))) (r pVE pVE)) (l pVF pVF)
abbrev pVH:=h Md (h dM Me)
abbrev pVI:=f aB (a eN jK)
abbrev uJ:=f a9 pVI
abbrev pVJ:=E 2 (ml 2 210 0 16 202 0) (f Mf uJ)
abbrev pVK:=D 2 pVJ pVJ
abbrev pVL:=C 4 pVK pVK
abbrev Rr:=C 8 (B 6 (ml 6 210 0 48 202 0) (h (h Md (h dM (a (h Mr OI) fP))) pVH)) pVL
abbrev pVM:=d (ml 2 105 0 38 86 0) MV
abbrev pVN:=o (ml 4 210 0 84 189 0) (d (a (h a9 (h aB (a pqM aA))) (a (a (a fL aA) pV) j6)) (a pVM pVM))
abbrev pVO:=C 8 pVG pVL
abbrev DB:=C 18 (v pVB (l pVN pVN)) pVO
abbrev DC:=a dD cX
abbrev pVP:=a (e (ml 2 104 0 8 100 0) (a hS hS)) (a (e (ml 2 52 0 4 50 0) hS) (a (a jH jH) (a jH (a cX DC))))
abbrev pVQ:=ml 3 52 0 21 45 0
abbrev DD:=g h3 h3
abbrev DE:=n QO uI
abbrev pVR:=m DD DE
abbrev Rs:=c (b pMR pA2) pVR
abbrev pVS:=ml 2 27 0 12 21 0
abbrev Rt:=b kR aZ
abbrev pVT:=n cG nV
abbrev pVU:=b (ml 4 14 0 4 13 0) (a n0 n0)
abbrev DF:=ml 3 105 0 54 87 0
abbrev pVV:=a b6 bI
abbrev uK:=a pVV pVV
abbrev Ru:=E 1 lZ i6
abbrev pVW:=a (d Ru eC) A2
abbrev pVX:=f uF NS
abbrev pVY:=f (a Dz Dz) (f Dz (a pVX Dy))
abbrev pVZ:=E 1 (a (e rO (n cP w5)) (a QW QW)) DA
abbrev pV0:=c (f pVZ pVZ) (c uG uG)
abbrev oJ:=e eL (d eL eL)
abbrev pV1:=e eL (c oJ oJ)
abbrev pV2:=a (f bE (n bS kU)) fI
abbrev pV3:=a AS i3
abbrev Rv:=d pV3 jH
abbrev Rw:=n bS iO
abbrev pV4:=d Rw cX
abbrev pV5:=b No (n j8 (d aG nD))
abbrev pV6:=m y9 nU
abbrev Rx:=a nU nU
abbrev pV7:=d Rx Rx
abbrev pV8:=a (d pV6 pV6) pV7
abbrev pV9:=w (d g1 kD) kQ
abbrev pWA:=c (f (g pV9 pV9) (e (a (E 1 sO mA) nU) (e (ml 4 14 0 32 6 0) (a uF s5)))) pVD
abbrev Ry:=c (j (O 1 Ap oI) (F 1 oI oI)) pVR
abbrev pWB:=d Qy pP4
abbrev pWC:=d BF BF
abbrev oK:=b z7 kA
abbrev pWD:=a oK oK
abbrev Rz:=h pWA (g Ry (w (a pWB pWB) (w pWC (c pWD pWD))))
abbrev pWE:=C 4 Rz Rz
abbrev pWF:=C 32 (A 15 (C 10 (h (c (e (y pVQ (o pVQ (f pCH Bu))) B4) (c B4 B4)) (h (g Rs Rs) (c (p (e pVS (d pVS Be)) (j (G 1 (X 5 0 0 cW (V N5)) (u (m y9 cX) puX)) (j (d pPR (x Rt Rt)) (F 1 pVT pVT)))) (a (b yR yR) (c pVU pVU))))) (q (E 5 (y DF (o DF (j (a Bu uK) (f Bu plK)))) (W (ml 4 105 0 20 100 0) (h (j eK (f pVW pVW)) Om))) (r pVY pVY))) (A 8 (s (F 2 pV0 pV0) (s (m (e iZ (e iZ n3)) (b (ml 14 18 0 0 18 0) pV1)) (c (r (u pV2 pV2) (f Rv (a pV4 pV5))) (c pV8 pV8)))) pWE)) (C 18 Rr pVO)
abbrev pWG:=C 63 (C 30 (C 14 (C 12 uH (E 12 pVP (v uH uH))) Rr) DB) pWF
abbrev RA:=n e1 kE
abbrev pWH:=f (m (X 4 0 0 As (V Di)) Cy) (a (d RA (g mY mY)) Cy)
abbrev pWI:=A 8 (s (s pWA (g Ry Rs)) (s (b ppP (g r6 r6)) (r (r pWH pWH) (e (a (f i3 p3) psR) (b (ml 6 26 0 6 25 0) A5))))) pWE
abbrev pWJ:=q uG (f DA DA)
abbrev pWK:=A 4 (C 4 (e (ml 4 52 0 124 21 0) (a (a (d (b (ml 4 12 0 24 6 0) DC) (d pH pH)) (b IF fP)) (b IY dM))) (j pWJ pWJ)) Rz
abbrev pWL:=C 8 pWK pWK
abbrev pWM:=u uJ uJ
abbrev DG:=x (d kR Rt) (d iL iL)
abbrev DH:=e o4 peM
abbrev pWN:=c prW (a (g DH (g pQ pQ)) (b (ml 10 14 0 0 14 0) (ml 10 14 0 0 0 10)))
abbrev pWO:=j l4 pWN
abbrev pWP:=A 4 (a (c (a (a (X 3 0 3 r9 (V (O 3 bP Nx))) (d i1 i1)) (d sV sV)) (a (c qL qL) (g (g DG DG) (b g4 g4)))) (b l4 l4)) (B 2 pWO pWO)
abbrev pWQ:=b (ml 3 12 0 3 11 0) (a aZ bI)
abbrev pWR:=g (b (ml 7 12 0 7 11 0) qE) (e pr2 (c pWQ pWQ))
abbrev RB:=c (e hF B5) (b pxN pxO)
abbrev oL:=ml 14 105 0 735 0 7
abbrev pWS:=r G2 (G 1 lY pHX)
abbrev pWT:=ml 13 14 0 117 5 0
abbrev pWU:=ml 2 26 0 44 4 0
abbrev pWV:=q (a mD eB) (D 2 (a (d pWU pWU) jP) (f J2 pGR))
abbrev DI:=b oL oL
abbrev pWW:=b DI DI
abbrev pWX:=ml 13 14 0 104 6 0
abbrev pWY:=b pWX pWX
abbrev pWZ:=g O9 Gh
abbrev pW0:=m pWZ gD
abbrev pW1:=ml 7 14 0 56 6 0
abbrev pW2:=ml 2 53 0 10 48 0
abbrev pW3:=E 2 pW2 (E 2 (a jU mI) (u Ae Ae))
abbrev RC:=A 4 (f (F 2 pWY (F 1 pW0 pW0)) (g (c (a tA q4) (b pW1 pW1)) pWY)) (q pW3 pW3)
abbrev pW4:=b RC DI
abbrev pW5:=B 7 pW4 pW4
abbrev RD:=b oL DI
abbrev oM:=m b4 pTB
abbrev pW6:=E 2 pn7 MG
abbrev pW7:=m (n bD bE) pFG
abbrev pW8:=d (H 2 (O 1 cQ hU) (B 2 oM (m pW6 gD))) (b pW7 pW7)
abbrev RE:=ml 13 14 0 91 7 0
abbrev pW9:=b RE RE
abbrev pXA:=ml 14 26 0 182 0 7
abbrev RF:=b pXA pXA
abbrev pXB:=l (b QL QL) (l pO (p w6 q7))
abbrev pXC:=ml 4 26 0 96 2 0
abbrev pXD:=ml 7 26 0 130 0 2
abbrev RG:=x Da Kc
abbrev pXE:=ml 7 10 0 50 0 2
abbrev pXF:=b (ml 5 7 1 24 0 0) QB
abbrev pXG:=e (m w3 dZ) (b (ml 5 10 0 40 2 0) (a uE uE))
abbrev pXH:=c aB (b Df Df)
abbrev pXI:=h (b pXH pXH) (d pDT (a Bf MF))
abbrev RH:=D 28 (b oL (b RD RD)) (A 13 (A 6 (s (L 3 pW8 pW8) (b (o RE (l pQU (p QF Ck))) (b pW9 pW9))) (B 6 (b RF RF) (B 6 RF (s pXB pXB)))) (D 6 (d (A 6 (b (c (f dY plJ) (b pXC pXC)) (b pXD pXD)) (A 6 (m RG n4) (H 2 (D 4 GF (H 1 wX hU)) (B 2 (b pXE pXE) (F 1 pXF pXF))))) (a (a pXG (a n4 n4)) (a (g RG RG) (a n4 pXG)))) (y pXI pXI)))
abbrev pXJ:=ml 2 26 0 32 10 0
abbrev pXK:=ml 2 53 0 70 18 0
abbrev DJ:=a (a (d pXJ pXJ) (a cU pt8)) (d pXK pXK)
abbrev pXL:=a Mw bC
abbrev RI:=a pXL pXL
abbrev pXM:=a uK uK
abbrev DK:=B 7 RD (b RC (c (e DJ (a (a RI RI) (a RI (a LG aP)))) (e DJ (e DJ (e DJ (a pXM plZ))))))
abbrev RJ:=ml 7 52 0 208 0 3
abbrev pXN:=a gX a3
abbrev pXO:=f (g yC yC) (G 1 yC (c pXN pHW))
abbrev RK:=a aW aW
abbrev RL:=n aU RK
abbrev pXP:=t RL (t bW pEI)
abbrev pXQ:=ml 2 105 0 30 90 0
abbrev pXR:=d pXQ (a s7 (a AN Bb))
abbrev pXS:=e pXQ (c pXR pXR)
abbrev RM:=ml 7 105 0 315 0 4
abbrev pXT:=b RM RM
abbrev pXU:=C 49 (C 21 (B 7 (B 7 (C 4 pVH (q pWM pWM)) pWP) (B 7 (a (a (g pWR pWR) RB) (a RB RB)) pWP)) (D 14 (b (B 7 oL (A 4 (f (F 1 pWS pWS) (g (r G2 (c pGX pUU)) (b pWT pWT))) (q pWV pWV))) pWW) pW5)) (C 21 RH (D 14 DK (D 7 (d (B 7 (ml 7 105 0 420 0 3) (t (B 2 RJ (f pXO pXO)) (W (ml 7 53 0 212 0 3) (E 5 (a pjN jP) (t (a RL RL) pXP))))) (b pXS pXS)) (d (B 7 RM (B 7 (ml 7 105 0 315 60 0) (C 4 (j (a ps6 aB) OS) (D 2 Mk Mk)))) (b pXT pXT)))))
abbrev pXV:=A 91 pXU pXU
abbrev uL:=ml 14 210 0 1470 0 7
abbrev pXW:=ml 6 105 0 504 21 0
abbrev pXX:=f sN Bh
abbrev pXY:=u pXX pXX
abbrev pXZ:=f c3 LV
abbrev pX0:=a sN (a c3 Be)
abbrev uM:=E 5 (f (f pXM plL) (f OQ (f uK JJ))) (j (d (j (a AK aJ) (f JB JJ)) pl5) (d (f pj3 pwZ) pkH))
abbrev pX1:=a (a a9 a9) (a a9 j6)
abbrev pX2:=ml 4 210 0 420 0 2
abbrev RN:=c pX1 (b pX2 pX2)
abbrev pX3:=C 14 (d uM (b RN RN)) (D 7 uM (B 7 RN uM))
abbrev pX4:=B 21 pX3 pX3
abbrev pX5:=ml 2 52 0 96 4 0
abbrev pX6:=ml 2 26 0 48 2 0
abbrev pX7:=a (d pX5 pX5) (a (d pX6 pX6) (a Jq x5))
abbrev RO:=d pX7 bZ
abbrev RP:=e bZ A6
abbrev RQ:=c RO (c RP RP)
abbrev DL:=f qS jS
abbrev RR:=f (r DL DL) (f ph7 MK)
abbrev pX8:=o RR RR
abbrev RS:=C 12 (D 6 RR uH) (D 6 pX8 pX8)
abbrev pX9:=ml 7 26 0 104 0 3
abbrev pYA:=ml 7 13 0 52 0 3
abbrev pYB:=j (b RJ RJ) (j (b pX9 pX9) (j (b pYA pYA) pP9))
abbrev RT:=a dJ (a jU z9)
abbrev pYC:=d RT RT
abbrev pYD:=b uL uL
abbrev uN:=a eG (a qS pkU)
abbrev pYE:=e uN (e uN (e uN (e uN (e uN pVP))))
abbrev RU:=b oL pWW
abbrev pYF:=F 1 tA tA
abbrev pYG:=F 2 pYF pYF
abbrev RV:=ml 14 27 0 189 0 7
abbrev pYH:=ml 8 14 0 72 5 0
abbrev pYI:=r e3 e3
abbrev pYJ:=ml 7 14 0 63 5 0
abbrev pYK:=G 7 (c (E 2 FC (f p3 p3)) (b pYH pYH)) (g (C 4 M0 (j pYI pYI)) (b pYJ pYJ))
abbrev RW:=ml 14 51 0 357 0 7
abbrev pYL:=b RV RV
abbrev pYM:=b pYK (b pYL pYL)
abbrev pYN:=D 42 (b RQ RU) (B 35 RC (A 18 (b (A 9 (B 8 (ml 14 24 0 168 0 7) (F 4 pYG pYG)) (B 9 RV pYK)) (b RW (b RW RW))) (A 9 pYM pYM)))
abbrev pYO:=D 14 DK pW5
abbrev pYP:=a qK jF
abbrev RX:=d (ml 2 237 0 12 231 0) (a (a pYP pYP) (a n8 pKG))
abbrev pYQ:=ml 3 237 0 456 85 0
abbrev DM:=a fN fN
abbrev DN:=a pK4 DM
abbrev DO:=h (a DN DN) (o (ml 3 119 0 12 115 0) pKE)
abbrev pYR:=p RX (p pYQ DO)
abbrev RY:=c DN DN
abbrev RZ:=l pYR (p pYQ (h (a RY RY) (h RY (a (a (h (c dB dB) Yo) ppH) (c DM DM)))))
abbrev pYS:=v RZ RZ
abbrev pYT:=C 12 pYS pYS
abbrev pYU:=v DO (l DO DO)
abbrev R0:=C 9 (d RX RX) pYU
abbrev pYV:=b (ml 7 59 0 21 56 0) pUE
abbrev pYW:=ml 7 119 0 0 119 0
abbrev pYX:=c pYR (a (a pYV pYV) (b pYW (b (ml 7 119 0 0 0 7) pYW)))
abbrev pYY:=a (b (ml 5 29 0 15 26 0) (a (a aW qG) nP)) (a P3 P3)
abbrev pYZ:=C 9 (a (a pYY pYY) (b pM2 pM3)) pYU
abbrev pY0:=a d2 aE
abbrev pY1:=j pKI (a (a (r pY0 pY0) hB) M6)
abbrev pY2:=a pT BG
abbrev pY3:=ml 14 14 0 0 0 14
abbrev pY4:=c pE lX
abbrev pY5:=v (r (q (a (a (a (Z 1 0 0 (U (V l2)) o5) FK) Hq) (d QQ (ml 2 60 0 60 30 0))) pY1) (a (a (a (a pWZ y6) jA) Na) (e n7 (e n7 (e n7 (e n7 pY2)))))) (A 4 (a (j (X 0 0 0 pY3 (V pY3)) (g (c (E 2 cN pE) yW) Iw)) BD) (a (a (q pY4 pY4) IA) BD))
abbrev pY6:=C 9 pY5 pY5
abbrev pY7:=ml 2 59 0 60 29 0
abbrev pY8:=v (a (h (b (ml 12 29 0 0 29 0) (ml 12 29 0 0 0 12)) (a (s PM (c (p jC (a dU bX)) Ij)) (b (ml 12 15 0 0 15 0) (ml 12 15 0 0 0 12)))) pUN) (C 4 (E 2 (a pY2 (d pY7 pY7)) pY1) (A 4 (b (ml 8 59 0 0 59 0) (ml 8 59 0 0 0 8)) (A 4 (b (ml 8 29 0 0 29 0) (ml 8 29 0 0 0 8)) (q Nc Nc))))
abbrev pY9:=f JZ (a tC aT)
abbrev pZA:=c NL NL
abbrev pZB:=a t4 zO
abbrev pZC:=l B0 pyG
abbrev pZD:=s pZC pZC
abbrev pZE:=m Ix (c Kp Kp)
abbrev pZF:=c (j JY JM) (c mJ mJ)
abbrev R1:=c (l pZF pZF) N8
abbrev pZG:=C 10 R1 pCJ
abbrev pZH:=a mJ mJ
abbrev pZI:=l plV (l rI (c J0 rI))
abbrev pZJ:=C 10 J1 (z pZI pZI)
abbrev pZK:=h JI (h aJ (h aL M0))
abbrev pZL:=d jT jT
abbrev pZM:=e (d pZK MS) (d pZL pZL)
abbrev pZN:=e Al i9
abbrev pZO:=g (c (B 1 pZN pZN) Cl) (c Cl Cl)
abbrev pZP:=n dG (d bB bB)
abbrev pZQ:=a (a (a pZP i1) sV) MU
abbrev pZR:=ml 4 9 0 18 0 2
abbrev uO:=b pZR pZR
abbrev R2:=t (j pZO pZO) (l (u pZQ pZQ) (h (b jE jE) (h (b qN qN) (g (e (y (ml 3 9 0 6 7 0) (f yU (u zI Ru))) (d uO uO)) (b zQ zQ)))))
abbrev R3:=a q8 eJ
abbrev R4:=r R3 R3
abbrev R5:=q R4 R4
abbrev pZS:=F 2 BI BI
abbrev pZT:=m g0 (g e9 pfT)
abbrev pZU:=l (j (b (ml 12 26 0 0 26 0) (ml 12 26 0 0 0 12)) (j (b (ml 12 13 0 0 13 0) (ml 12 13 0 0 0 12)) (F 2 (g tB tB) (c (f qM qM) Ij)))) (h (b (ml 18 26 0 0 26 0) (ml 18 26 0 0 0 18)) (s (g pZT pZT) (c (l (b (ml 3 18 0 0 0 3) (ml 3 18 0 0 18 0)) (p (ml 2 18 0 18 9 0) (a I1 g0))) (b (ml 7 18 0 0 0 7) (ml 7 18 0 0 18 0)))))
abbrev pZV:=C 18 (C 8 (C 4 (q R3 R4) R5) (C 4 R5 R5)) (A 9 (t pZS pZU) (t pZS (c (l (r Rm Rm) Jf) nW)))
abbrev pZW:=c p9 p9
abbrev pZX:=c pZW pZW
abbrev pZY:=c (f q9 pfA) pZX
abbrev pZZ:=h (r pZY pZY) pT7
abbrev pZ0:=c (E 2 (ml 2 59 0 56 31 0) (j zB (j hB pyJ))) (a pZX Ng)
abbrev pZ1:=e BL hE
abbrev pZ2:=F 5 (l (j JP pWN) (h pe9 (l (e BL (c pZ1 pZ1)) Nj))) pZU
abbrev R6:=a (a pJI dK) py7
abbrev R7:=c R6 R6
abbrev R8:=a (n x3 IH) (a Di Di)
abbrev pZ3:=m a1 Gl
abbrev pZ4:=d pZ3 pZ3
abbrev pZ5:=a (w Gw (b pIE xQ)) (g pZ4 pZ4)
abbrev pZ6:=f pZ5 pZ5
abbrev pZ7:=f pNB (a kI cH)
abbrev pZ8:=c R6 R7
abbrev pZ9:=q (C 7 R7 (A 4 (l (a (a pOI c0) dK) (j (f (a nZ nZ) R8) (f R8 R8))) (j pZ6 pZ6))) (c (u pZ7 pZ7) pZ8)
abbrev p0A:=f iI iI
abbrev p0B:=ml 9 29 0 0 0 9
abbrev p0C:=c m5 Ca
abbrev R9:=u I6 b7
abbrev DP:=ml 3 8 0 8 0 2
abbrev p0D:=b DP DP
abbrev p0E:=d p0D p0D
abbrev p0F:=g (f R9 R9) (c p0E p0E)
abbrev p0G:=j p0C (F 2 (e (ml 3 11 0 21 4 0) (c Cj Cj)) p0F)
abbrev Sa:=g dU cV
abbrev Sb:=b pDD Ch
abbrev p0H:=a p0F (c Az Az)
abbrev p0I:=m p0C (g Ca Ca)
abbrev p0J:=b Ic Ie
abbrev p0K:=c hP hP
abbrev p0L:=g (q (f (g p0K p0K) (m (n (ml 3 6 1 10 0 0) Ll) py5)) p0H) p0I
abbrev p0M:=ml 13 13 0 26 0 11
abbrev Sc:=a C1 C1
abbrev p0N:=h (a (b p0M (X 26 0 0 p0M (V (g g2 qC)))) (c Sc (a oF oF))) (a Ry (b Qr Qs))
abbrev p0O:=d oA Dh
abbrev p0P:=d uC (a Dh Dh)
abbrev DQ:=d uC uC
abbrev p0Q:=a pQ7 DQ
abbrev p0R:=A 7 (h p0N p0N) (t (a (q (a (a (b cW N5) p0O) p0P) (r p0Q p0Q)) (c QU (c QU (a (a (x Ap Ap) p0O) p0P)))) (z (a BX BX) (e (j (a pK3 (d w7 w7)) (u Rd Rd)) pT3)))
abbrev p0S:=C 13 p0R p0R
abbrev oN:=b Jy fI
abbrev Sd:=a oN oN
abbrev p0T:=c dT dT
abbrev p0U:=n Rp s5
abbrev Se:=a p0U Dy
abbrev p0V:=a gW gW
abbrev Sf:=d p0V p0V
abbrev Sg:=E 1 (a Sd (a oN (b jV p0T))) (a Se Sf)
abbrev p0W:=ml 7 53 0 49 46 0
abbrev DR:=c NR NR
abbrev p0X:=j aZ psJ
abbrev p0Y:=C 4 (b p0W (b p0W plQ)) (A 4 DR (A 4 Ro (g (e (D 2 p0X p0X) h4) uI)))
abbrev Sh:=F 8 (l (r Sg Sg) (q Sg (a (r Se Se) (c Sf Sf)))) (C 4 p0Y p0Y)
abbrev p0Z:=g (c (p nT (h Rv (G 3 Cx (G 1 (L 2 kE (B 1 cG cG)) pV4)))) DR) (c DR DR)
abbrev p00:=a pXN bI
abbrev p01:=F 2 (c (E 1 pv1 (a p0U pV7)) (a Ro (g oF uI))) (F 2 (c Sc Sc) (c (e (u p00 p00) DQ) (c DQ DQ)))
abbrev p02:=B 105 (A 39 (B 39 (ml 105 118 0 708 0 99) (C 20 (C 9 (t pZZ pZZ) (C 4 (c (j (h pgR IE) (j (a (m eF p6) pUR) (j i5 (r lH lH)))) Re) (j pZ0 pZ0))) (A 10 pZ2 pZ2))) (C 21 (C 9 pZ9 pZ9) (C 14 (C 7 pZ8 (C 7 R7 (A 4 (e (j pJB p0A) (a (b p0B (b p0B (ml 9 29 0 0 29 0))) py2)) (j p0G p0G)))) (A 6 (h (g (q (h Jo (m (o r9 Sa) (e eS Sb))) p0H) p0I) (c (c (e t1 dK) PT) (a p0J p0J))) (h p0L p0L))))) (C 53 (C 26 p0S p0S) (A 27 (A 13 Sh Sh) (A 14 Sh (C 8 (h p0Z p0Z) (A 4 p01 p01)))))
abbrev qXI:=B 1470 (B 885 (B 195 Dx Dx) (B 690 Dx (B 495 Dx (A 250 (F 125 (C 60 (C 30 (C 14 (C 10 pVB pVG) Rr) DB) (C 30 DB DB)) pWG) (F 125 pWG (C 63 (A 32 (C 15 pWI pWI) (C 16 pWL pWL)) pWF)))))) (A 735 (F 371 (C 182 pXV (C 105 (C 42 (D 14 (B 14 (B 7 uL (C 7 (a (e Ba (d Ba Ba)) (b pXW pXW)) (h (q pXY pXY) (c (j (a psE Ln) (u pXZ pXZ)) (d pX0 pX0))))) (B 14 uL (C 7 uM uM))) (A 7 DK DK)) pX4) (C 49 (A 28 RH RH) (D 28 (B 21 (b uL (a RQ RQ)) RS) (B 7 RS (b (l (j pYB pYB) (c (f (j a9 OS) Mf) (a pYC pYC))) pYD)))))) (C 189 pXV (C 84 (C 84 (D 21 (b pYE (a RU RU)) (b RS (b pYE pYD))) (A 42 pYN pYN)) (C 42 pX4 (A 21 pYO pYO))))) (B 366 (B 264 (C 54 (C 27 pYT (C 12 (C 9 RZ R0) (C 9 pYX pYZ))) (C 30 pYT (C 18 (C 9 pYX R0) (C 9 R0 pYZ)))) (F 133 (B 59 (F 36 (C 18 pY6 pY6) (C 18 (C 9 pY8 pY8) (A 9 (F 6 (c (c (c pY9 pZA) pZB) (a (m B1 pCN) pAQ)) pZD) (F 6 (l (a pZE pZE) (l pZB (c (p (ml 2 54 0 48 30 0) pY9) pZA))) pZD)))) (C 27 (A 16 pZG pZG) (C 15 (A 6 R1 R1) (z (t tD tD) (l (c (f sP sP) (c pZH pZH)) (c (f (r sP sP) (f ptZ pF3)) (a N3 N3))))))) (C 66 (A 33 (B 17 pZJ pZJ) (C 18 (C 9 (l pZM pZM) R2) (C 9 R2 R2))) (B 33 pZV pZV)))) (C 183 p02 p02)))
lemma qXJ:M 1 2 4 0 4 0 0 1 0 48 0:=P rfl
lemma qXK:M 1 3 3 0 3 0 0 1 0 50 0:=P rfl
lemma qXM:M 1 2 2 0 0 0 0 1 0 53 0:=P rfl
lemma qXN:M 1 2 2 0 0 0 0 1 0 55 0:=P rfl
lemma qXO:M 1 2 4 0 4 0 0 1 0 57 0:=P rfl
abbrev p03:=ml 9 11 0 63 4 0
abbrev p04:=ml 6 11 0 42 4 0
abbrev p05:=ml 3 13 0 27 4 0
abbrev p06:=ml 11 13 0 91 0 4
abbrev DS:=f hT JE
abbrev p07:=f qY (e wP bK)
abbrev p08:=f B7 p07
abbrev Si:=l (d MS nM) (d (o pw1 pZK) n2)
abbrev DT:=e a6 gK
abbrev p09:=e a6 (e a6 DT)
abbrev p1A:=a (g pL (e a6 (e a6 (e a6 (e a6 p09))))) Ip
abbrev p1B:=ml 7 11 0 33 0 4
abbrev p1C:=ml 9 11 0 11 0 8
abbrev oO:=ml 5 11 0 33 0 2
abbrev p1D:=b (b p1A p1A) (m (e (b p1B p1B) (b p1C (b p1C (e oO (e (b oO oO) (e oO (d oO (b oO (m aY Lc))))))))) (e CS (d Pm Pm)))
abbrev Sj:=ml 5 11 0 25 6 0
abbrev Sk:=b Sj Sj
abbrev p1E:=b Sk Sk
abbrev Sl:=ml 11 15 0 90 0 5
abbrev p1F:=b Sl Sl
abbrev Sm:=b OL OL
abbrev p1G:=b OJ OJ
abbrev p1H:=a CC CC
abbrev p1I:=a Gc c2
abbrev Sn:=h p1H (h CC (l (e MZ Zw) p1I))
abbrev p1J:=l q3 z2
abbrev p1K:=e a6 (c DT DT)
abbrev p1L:=a (g p09 p1K) (b (ml 11 14 0 0 0 11) (ml 11 14 0 0 14 0))
abbrev p1M:=a (a p1L p1L) (b (ml 11 53 0 0 0 11) (ml 11 53 0 0 53 0))
abbrev p1N:=d (e eN fQ) CL
abbrev p1O:=f p1N p1N
abbrev p1P:=a eN aA
abbrev p1Q:=x R9 wZ
abbrev p1R:=e (A 4 (j p1O p1O) (B 2 (j fT (r p1P p1P)) (a (j (a nJ nJ) (j nJ (F 1 p1Q p1Q))) pD6))) puK
abbrev DU:=d d8 pMV
abbrev So:=a DU (b (m a7 gL) PR)
abbrev Sp:=ml 5 25 0 50 0 3
abbrev Sq:=b CJ OW
abbrev p1S:=m bU Sq
abbrev Sr:=b CK O0
abbrev DV:=a Sr Sr
abbrev p1T:=h DV (h Sr (e q7 pJH))
abbrev p1U:=h (a DV DV) p1T
abbrev p1V:=v (a (a (a (a DU (b cW (b d3 d3))) So) (d (a (m a7 (g e0 e0)) e7) (b Sp (b Sp Sp)))) (a (d (a RK N1) (a p1S (b hZ (b hZ hZ)))) (a So So))) (y p1U p1U)
abbrev p1W:=a Lu Bv
abbrev p1X:=a rC (c p1W p1W)
abbrev p1Y:=ml 5 105 0 30 99 0
abbrev Ss:=e dC dD
abbrev p1Z:=ml 3 13 0 9 10 0
abbrev p10:=a (a (d p1Z (b p1Z l9)) oN) (b Kb pmE)
abbrev p11:=c (W p1Y (W p1Y pkR)) (a (a (a (m (b Ss Ss) (d iQ iQ)) (d oN oN)) (d Sd Sd)) (d p10 p10))
abbrev p12:=B 15 (v p1V p1V) (B 10 (c p1J (c p1X p1X)) (z p11 p11))
abbrev qXX:=K 54 (K 27 (I 11 (I 6 (I 3 (K 4 (K 1 (K 2 (i (J 0 (J 0 (k qXJ (N gE)) (i (k qXK (N cP)) (N (V (U (ml 2 3 0 2 2 0)))))) (J 0 (i (k qXM (N cL)) (N (U bG))) (J 0 (i (k qXN (N cL)) (N (U bG))) (k qXO (N gE))))) (N (V (b p03 p03)))) (N (F 2 (b p04 p04) (E 2 (ml 2 11 0 8 7 0) (G 2 (e bQ bE) (c Xo iY)))))) (N (a (c (c mK (b p05 p05)) plD) (b p06 p06)))) (N (q (E 2 (ml 2 53 0 14 46 0) (u DS DS)) (r p08 p08)))) (N Si)) (N (o Si Si))) (N (U (A 11 (a p1D p1D) (D 6 (t (a (w (b Sj (n aU NX)) (d p1E p1E)) (b Sl (b p1F p1F))) (t (b CB Sm) (g (E 5 Sk (W (ml 5 11 0 10 9 0) (t pEM pc4))) (b CA p1G)))) (o Sn Sn)))))) (N (U (B 16 (B 11 (ml 22 105 0 132 99 0) (b (v p1J (l z2 z2)) (c p1M p1M))) (C 8 p1R p1R))))) (N (U (A 27 p12 p12)))
abbrev St:=a (a pNY (d zE Da)) (b iF pwK)
abbrev p13:=e hF Jt
abbrev p14:=e (a Jq pjG) Ok
abbrev Su:=ml 5 25 0 75 0 2
abbrev p15:=f (u Ml Ml) (d rG eJ)
abbrev p16:=p (f mP mP) p15
abbrev DW:=C 10 (j (h (a St St) (h St (d NP p13))) (f (f (b p14 (b Su Su)) (d pv9 p13)) (d (f y3 pt1) (a (e (ml 3 23 0 45 8 0) (a Cj j0)) (e (ml 3 30 0 60 10 0) DM))))) (W p16 p16)
abbrev Sv:=e pDO (d eG eG)
abbrev Sw:=z (a Sv Sv) (j pt5 (r uJ uJ))
abbrev DX:=W Sw Sw
abbrev p17:=B 10 DX DX
abbrev p18:=ml 6 210 0 630 0 3
abbrev Sx:=c (e (ml 2 210 0 0 210 0) (e (ml 2 210 0 0 0 2) pX1)) (b p18 p18)
abbrev DY:=w oA oF
abbrev p19:=w (e (f kU (e b2 cJ)) (b iK iK)) (x DE (b (e f7 py3) DY))
abbrev p2A:=f p19 p19
abbrev p2B:=d (b (g (c Hv nR) (g qW qW)) (b pCR yR)) pCT
abbrev p2C:=ml 6 6 0 24 0 2
abbrev p2D:=b p2C p2C
abbrev p2E:=g aW p2D
abbrev p2F:=g p2E p2E
abbrev p2G:=n aU bW
abbrev p2H:=m bT (n aU p2G)
abbrev p2I:=h p2F (l (m bV p2H) (h p2D pb2))
abbrev DZ:=ml 11 27 0 162 0 5
abbrev p2J:=b DZ (b DZ DZ)
abbrev p2K:=b p2J p2J
abbrev p2L:=t (j p2A p2A) (h (f p2B p2B) (b p2I p2K))
abbrev p2M:=D 9 p2L p2L
abbrev p2N:=l Sv (p eG (j (a (a psD fE) e8) (u mL mL)))
abbrev p2O:=o p2N p2N
abbrev p2P:=a (a (a psQ fI) pmD) (e pW2 (a (a qY ptR) qZ))
abbrev p2Q:=a (n a0 oM) Ps
abbrev p2R:=g q4 q4
abbrev p2S:=a (a p2Q p2Q) (a pQE (a p2R (m q4 (m b4 y7))))
abbrev p2T:=D 7 (B 6 p2O p2O) (B 7 (e (d p2P p2P) (b p2S p2S)) (E 2 (d (p (f (a MC hT) (f jU JE)) (j (a AY aB) (j uD pF9))) (b (ml 5 105 0 210 0 3) (e NU (a (a OE OE) (a aB eB))))) (u O4 O4)))
abbrev uP:=A 74 (C 40 (D 20 (B 10 DW DX) p17) (D 20 p17 (B 15 (b Sw Sx) (B 15 (ml 11 210 0 1155 105 0) DW)))) (C 38 (A 18 p2M p2M) (A 19 p2T p2T))
abbrev Sy:=a fQ j7
abbrev p2U:=B 15 (c (d (f JV z6) (a n2 (a (a Sy Sy) pw8))) (a (d nM nM) (d Cb Cb))) DW
abbrev p2V:=D 17 p2U p2U
abbrev p2W:=C 34 p2V p2V
abbrev p2X:=c ps1 (b (ml 10 105 0 0 105 0) (ml 10 105 0 0 0 10))
abbrev uQ:=f a9 (f aB Lt)
abbrev p2Y:=u uQ uQ
abbrev p2Z:=C 4 (h (e Cz OF) (h (e uD (d uD uD)) Me)) (q p2Y p2Y)
abbrev p20:=n sQ n9
abbrev p21:=a p20 p20
abbrev p22:=q (e (ml 4 28 0 68 11 0) p21) (e (a (f RA RA) Rx) (a (n dD DD) (b (ml 6 18 0 0 18 0) oJ)))
abbrev p23:=q p22 p22
abbrev Sz:=g oK oK
abbrev p24:=b nH (X 7 0 0 nH (V y7))
abbrev p25:=c (n zR Sz) (g p24 p24)
abbrev p26:=F 1 p25 p25
abbrev p27:=e zR h3
abbrev p28:=n pgM (e pV3 Sz)
abbrev oP:=a (a tB cM) s9
abbrev p29:=ml 3 18 0 18 0 2
abbrev p3A:=c (b p29 p29) eL
abbrev D0:=u oP (a (n Qo Br) (b p3A p3A))
abbrev p3B:=a hJ hJ
abbrev SA:=a (n hM nO) (b (c p3B p3B) oJ)
abbrev p3C:=c (a A8 aA) (a aA lR)
abbrev p3D:=l (r D0 D0) (l SA (d (b p3C oP) (b oP oP)))
abbrev p3E:=c dU bX
abbrev p3F:=x NV NV
abbrev SB:=a p3F p3F
abbrev SC:=a c2 c2
abbrev p3G:=a ppS SC
abbrev p3H:=a oP oP
abbrev p3I:=d (a (a p1I SC) p3G) (b p3H p3H)
abbrev p3J:=e Qy (n eX (n eX Qw))
abbrev SD:=b kB kB
abbrev p3K:=a (a (d p3J p3J) SD) (a SD SD)
abbrev p3L:=b sI f2
abbrev p3M:=ml 4 6 0 20 1 0
abbrev p3N:=G 1 pqT (g mA (b p3M p3M))
abbrev p3O:=d (B 2 sH (f p3N p3N)) hR
abbrev p3P:=e dN (d dN (b dN (b dN psN)))
abbrev p3Q:=q (a p3P p3P) p3O
abbrev p3R:=d qH n3
abbrev p3S:=w nD Q4
abbrev p3T:=a p3S p3S
abbrev p3U:=w Bj pgI
abbrev p3V:=d p3U p3U
abbrev p3W:=a (d pMO tE) (g p3V p3V)
abbrev p3X:=l SA (e p3C SA)
abbrev SE:=c a4 pTI
abbrev p3Y:=w (Z 12 0 0 (U (V (U gS))) pPO) (b SE gD)
abbrev D1:=a lS cJ
abbrev uR:=ml 9 11 0 54 5 0
abbrev SF:=b uR uR
abbrev p3Z:=b uR (b SF SF)
abbrev p30:=G 2 (d p3Y p3Y) (b (m (r D1 D1) p2F) (g p3Z p3Z))
abbrev p31:=j p30 p30
abbrev D2:=b b8 b8
abbrev p32:=d b8 D2
abbrev p33:=d (e DC (b Iu Iu)) (x (w c9 p32) pRD)
abbrev p34:=d F8 F8
abbrev SG:=ml 7 11 0 28 7 0
abbrev SH:=ml 7 11 0 49 4 0
abbrev p35:=b SH (b SH SH)
abbrev p36:=b HC HC
abbrev p37:=x Ct Ct
abbrev p38:=ml 4 16 0 32 0 2
abbrev p39:=y (e (ml 5 27 0 60 15 0) (a (e (ml 5 11 0 20 7 0) (n aY OY)) (a p37 p37))) (y (e (a bO aT) (b (ml 4 27 0 52 14 0) (a (d gN gN) (b p38 p38)))) pF0)
abbrev p4A:=A 9 (D 4 p31 p31) (A 6 (s (x p33 p33) (x (g (b (m (n f9 bU) (g p34 p34)) (b SG (b SG SG))) (b p35 p35)) (b p36 p36))) (y p39 p39))
abbrev p4B:=C 17 p4A p4A
abbrev qYE:=A 136 (C 68 p2W p2W) (A 68 (B 38 (C 16 (B 14 (c p2X p2X) (C 7 p2Z p2Z)) (B 16 (ml 28 105 0 169 99 0) (A 8 (F 4 p23 p23) (F 4 (F 2 p26 p26) (C 4 (c p21 (a (b (ml 9 12 0 9 11 0) (g (e (d (ml 2 9 0 4 7 0) Dn) (d iU iU)) Bc)) (g DE DE))) (q (a (F 1 p27 p27) (a DD DD)) (f p28 p28))))))) (F 19 (C 9 (t p3D p3D) (l (l (a (a (H 3 hL (b p3E Pz)) SB) (a SB SB)) p3I) (l (a p3K p3K) p3I))) (C 10 (A 4 (F 2 (c (d pzL p3L) LO) (q LO p3O)) (F 2 p3Q p3Q)) (v (q (f D0 D0) (j (d p3G (a p3R p3R)) (D 2 (a p3T p3T) (f p3W p3W)))) (h p3X p3X))))) (C 34 p4B p4B))
abbrev p4C:=ml 5 26 0 25 21 0
abbrev uS:=a d8 d8
abbrev p4D:=b Iq CM
abbrev SI:=b O2 (b O2 CL)
abbrev p4E:=w d3 Q6
abbrev p4F:=a (a SI (a (x Cc pE1) pEZ)) (a (a (x tJ tJ) Ce) (a p4E p4E))
abbrev p4G:=a SI SI
abbrev p4H:=f AY L0
abbrev SJ:=ml 3 53 0 53 0 2
abbrev p4I:=d SJ (b SJ SJ)
abbrev p4J:=e (j (a AY qU) p4H) (a (a Bt Bt) p4I)
abbrev p4K:=e (j ps5 p4H) (a (a Bt AT) p4I)
abbrev p4L:=a (n gQ Qw) Sq
abbrev p4M:=a (a pGD pjT) (a MR pBI)
abbrev D3:=ml 3 11 0 15 6 0
abbrev p4N:=b D3 D3
abbrev p4O:=e D1 (d p4N p4N)
abbrev p4P:=t (c (h (j DV (f p4L p4L)) p1T) (d p4M p4M)) (h (j p1H (a (F 1 p4O p4O) (g OK OK))) Sn)
abbrev p4Q:=a O3 O3
abbrev p4R:=a (a p4Q p4Q) pCI
abbrev p4S:=a pjD nP
abbrev p4T:=a N2 (b (ml 5 27 0 0 0 5) (ml 5 27 0 0 27 0))
abbrev p4U:=b kM (b kM aW)
abbrev D4:=ml 5 7 0 10 5 0
abbrev D5:=b dN nL
abbrev p4V:=a D5 D5
abbrev p4W:=b Su p14
abbrev p4X:=a kT kT
abbrev p4Y:=a (g t5 t5) c2
abbrev p4Z:=a p4Y p4Y
abbrev p40:=l (a (a p4W pwL) (a p4W (a p4X p4X))) (h (a p4Z p4Z) (h (a MN MN) pFS))
abbrev p41:=h p40 p40
abbrev p42:=A 21 (D 20 (E 12 (a (a (b (ml 5 52 0 25 47 0) (a (b p4C (b p4C (a (m a7 uS) y1))) (a p4D p4D))) p4F) (a (a p4G p4G) p4F)) (A 6 (y p4J p4J) (y p4K p4K))) (B 10 p4P p4P)) (D 12 (A 4 (E 5 (b (ml 5 105 0 20 101 0) (b p4R p4R)) (o (E 2 RT (u DL DL)) (p (a OQ l6) (h (d fJ fJ) pw5)))) (E 4 (a (a pEO (b (ml 5 26 0 5 25 0) (b p4S p4S))) (b (ml 5 53 0 15 50 0) (b p4T p4T))) (h (a (a (a (x pD0 p4U) (e D4 pID)) D5) p4V) (h p4V (h D5 (a (x pFA p4U) (b c9 sU))))))) (B 6 p41 p41))
abbrev p43:=C 159 (C 53 p42 p42) uP
abbrev p44:=f s7 mQ
abbrev p45:=E 2 (ml 2 105 0 22 94 0) (u p44 p44)
abbrev p46:=b KF SC
abbrev p47:=a (a (d pZP Da) (b fO pzO)) p46
abbrev p48:=f p47 p47
abbrev SK:=c eD eD
abbrev p49:=f hT LV
abbrev p5A:=a kH mZ
abbrev p5B:=a p5A p5A
abbrev SM:=a tY tY
abbrev p5C:=n dV sT
abbrev p5D:=j (a SM SM) (j SM (j tY (f p5C p5C)))
abbrev SN:=c kO fT
abbrev SO:=e a6 wJ
abbrev SP:=a (a SN SN) (a SN (a (g gK (c SO SO)) (g SO (c DT p1K))))
abbrev p5E:=h pxE pFI
abbrev p5F:=ml 11 26 0 156 0 5
abbrev p5G:=b p5F p5F
abbrev p5H:=b p5G p5G
abbrev p5I:=d Ru a7
abbrev uT:=ml 6 6 0 12 0 4
abbrev p5J:=g (s (L 1 p5I p5I) (o uT (X 9 0 3 uT (V pxH)))) p1G
abbrev p5K:=b ON ON
abbrev p5L:=b uR SF
abbrev p5M:=b p5L p5L
abbrev p5N:=L 1 (b wM wM) (d (g (m lS c4) (c iU iU)) (b uR p5M))
abbrev p5O:=f p5N p5N
abbrev p5P:=n cS pp6
abbrev SQ:=b (ml 8 8 0 40 0 3) (e (a a1 aV) p5P)
abbrev p5Q:=E 1 D3 (u D3 D1)
abbrev p5R:=w (u p5Q p5Q) p5M
abbrev D6:=ml 5 33 0 66 0 3
abbrev p5S:=ml 2 16 0 24 4 0
abbrev p5T:=ml 2 8 0 12 2 0
abbrev D7:=b D6 D6
abbrev p5U:=ml 7 33 0 0 0 7
abbrev p5V:=b p5U (ml 7 33 0 0 33 0)
abbrev SR:=c (d (o D6 (p (a (d p5S p5S) (a (d p5T p5T) fA)) (j (a XF bI) (j bI (j aI pcL))))) (b D6 D7)) (b p5U (b p5V p5V))
abbrev h6:=ml 2 33 0 33 0 1
abbrev p5W:=c (b (ml 3 33 0 0 0 3) (ml 3 33 0 0 33 0)) (c (d h6 h6) (e h6 (e h6 (e h6 (e h6 (e h6 (e h6 (a px0 (a Y3 fA)))))))))
abbrev p5X:=b (ml 13 33 0 33 0 12) (b p5W p5W)
abbrev p5Y:=c SR p5X
abbrev p5Z:=ml 5 16 0 32 0 3
abbrev p50:=m tF aW
abbrev SS:=n aU yF
abbrev p51:=ml 5 17 0 34 0 3
abbrev p52:=b D7 D7
abbrev p53:=A 9 (s (l SR SR) p5Y) (F 6 p5Y (v p5X (c (D 6 D7 (A 4 (B 2 (b p5Z p5Z) (f p50 p50)) (b (a (F 4 bV pEH) SS) (b p51 p51)))) (d p52 p52))))
abbrev p54:=c (a nA oJ) (b (ml 7 33 0 42 27 0) (a pOK pfJ))
abbrev p55:=c (h (g m9 m9) (s m9 (l pA7 Mb))) p54
abbrev p56:=A 6 (s p55 p55) (s (g pBE (e aB (c s4 s4))) (l p54 (a (g (p aA M1) A4) pV1)))
abbrev SU:=h a9 OT
abbrev SV:=a a9 OU
abbrev p57:=d SV SV
abbrev p58:=e SV p57
abbrev p59:=b p58 p58
abbrev p6A:=e (l SU SU) p59
abbrev p6B:=l (b (ml 3 105 0 63 84 0) (a zN (a uK pBQ))) (e SU p57)
abbrev qY0:=C 159 (A 81 (C 42 (D 15 (B 14 DX (C 7 (h (B 2 p45 p45) (y pGT (j (a (a (B 1 IV p7) tX) PS) (B 2 (ml 4 53 0 28 46 0) (r DS DS))))) (A 4 (f p48 (a (a (n (d Qo nI) KR) p46) p3L)) (j p48 (D 2 (e Jp (b Lm (ml 3 54 0 0 54 0))) (f (d (E 1 (ml 2 27 0 14 20 0) p07) Jl) (a pVX (b qH qH)))))))) (b DW (b Sx Sx))) (A 21 (D 14 (b (C 4 (d (j (a (a plU SK) (a SK SK)) (r p49 p49)) (a (a p5B p5B) (a (b Df Ln) QK))) (D 2 p5D p5D)) (b SP SP)) (o (v (b (t (a (a uS e7) (a e7 e7)) (t kO pXP)) (a (a kO kO) (a kO (a N1 e7)))) (y p5E p5E)) (o SP (l (b (ml 5 105 0 260 53 0) (a (a (m a7 e7) BZ) (e (ml 2 58 0 0 58 0) (e (ml 2 58 0 0 0 2) Ac)))) (p (b DF DF) (o (ml 4 105 0 105 0 3) (j (e (a (a sS hD) c3) puA) pvM))))))) (D 11 (a (A 10 (b p5H p5H) (A 10 (b Sm Sm) (W p5J p5J))) (b p5K p5K)) (A 7 (j p5O p5O) (h (B 4 (e Sy (a (g nY nY) (a SQ SQ))) (j p5R p5R)) (b p2I (b DZ p2K))))))) (B 45 (A 18 p53 p53) (A 21 (B 12 p56 p56) (C 9 (v p6A p6A) (v (e (h (a Cw Cw) puG) p59) (o p6B p6B)))))) uP
abbrev p6C:=C 321 p43 qY0
lemma qY1:M 2 2 1 0 0 0 1 0 0 0 0:=R rfl
lemma qY2:M 2 2 1 0 0 0 1 0 0 0 1:=R rfl
abbrev p6D:=ml 2 5 0 6 2 0
abbrev p6E:=ml 3 29 0 54 11 0
abbrev uU:=b kL kL
abbrev p6F:=f (f a5 rV) tM
abbrev p6G:=q p6F p6F
abbrev p6H:=ml 13 59 0 429 26 0
abbrev p6I:=ml 26 59 0 858 26 0
abbrev p6J:=ml 53 59 0 1749 26 0
abbrev p6K:=n a0 (g b8 b8)
abbrev SW:=g p6K p6K
abbrev p6L:=ml 8 26 0 104 0 4
abbrev p6M:=ml 8 13 0 52 0 4
abbrev p6N:=ml 15 15 0 135 0 6
abbrev p6O:=m Yr (b p6N p6N)
abbrev p6P:=ml 15 26 0 234 0 6
abbrev p6Q:=ml 13 15 0 117 6 0
abbrev p6R:=h (a p6O p6O) (h (b p6P p6P) (s (b p6Q p6Q) (c FH (e cK (c lO lO)))))
abbrev p6S:=u rG rG
abbrev p6T:=d bZ bZ
abbrev SX:=c (h Cz OT) p6T
abbrev p6U:=c SX (e bZ (e pX7 p6T))
abbrev p6V:=a RO RO
abbrev p6W:=z (e bZ RP) (l (D 2 bZ (f Cm jS)) (j (a (a My fE) e8) pGB))
lemma q10:Aug 59 420 476 12377 0 0 0:=(V (U (combine (by decide) (J 2294 (J 5443 qS8 (K 2745 qU8 (N (U (V qXI))))) (I 1172 (I 583 (I 272 (I 159 qXX (N (U uP))) (N (U qYE))) (N (U (C 318 p43 (C 159 uP uP))))) (N (U (C 586 p6C p6C))))) (K 30 (K 14 (i (i (i (K 8 (J 0 (i (J 0 (J 0 (J 0 (i qY1 qY2) (N (V (U (d p6D p6D))))) (N (V b4))) (N (V (U pJ7)))) (N (V (b p6E p6E)))) (N (V uU))) (N (V (C 4 p6G p6G)))) (N (V (b p6H p6H)))) (N (V (b p6I p6I)))) (N (V (b p6J p6J)))) (N (C 7 (l (j (j (g SW SW) (F 2 SW (c (c pE (b GW GW)) (g lJ lJ)))) (r (f fT (f eM (c gV (a oG oG)))) (f (b p6L p6L) (f (b p6M p6M) (c gV (a lY lY)))))) p6R) (l (C 4 (e (ml 2 105 0 14 98 0) (e eJ (d eJ eJ))) (q p6S p6S)) p6R)))) (N (C 15 (v (l (h SX SX) (c (f (f (a (a JA bO) aB) pVI) uQ) (e (ml 2 210 0 30 195 0) (a A6 A6)))) (h p6U p6U)) (C 10 (l (c (f uQ uQ) p6V) (c p15 p6V)) (t p6W p6W))))))))
abbrev D8:=f (a (n a1 (b Od zT)) aP) (a (a (e b2 wI) f7) aP)
abbrev SY:=ml 6 59 0 192 27 0
abbrev p6X:=c (u D8 D8) (b SY (b SY SY))
abbrev p6Y:=q p6X p6X
abbrev p6Z:=C 4 p6Y p6Y
abbrev SZ:=ml 3 59 0 81 32 0
abbrev p60:=a Hg hO
abbrev S0:=h lV p60
abbrev S1:=ml 5 59 0 160 27 0
abbrev S2:=c (p SZ (p SZ (y SZ S0))) (b S1 (b S1 S1))
abbrev p61:=o S2 S2
abbrev S3:=ml 11 59 0 352 27 0
abbrev p62:=c S2 (b S3 (b S3 S3))
abbrev p63:=ml 14 39 0 364 13 0
abbrev S4:=a (n bF sQ) zD
abbrev f4:=S 0 i6 aV
abbrev p64:=h bB r1
abbrev p65:=S 0 Gt a1
abbrev D9:=S 0 (a p65 aV) bY
abbrev p66:=r D9 D9
abbrev p67:=C 10 (p (ml 2 39 0 26 26 0) (j (f pQ8 S4) (f S4 S4))) (t (c (l (f (T 1 bH i6) f4) (h g0 p64)) (a p2G (b (ml 5 11 0 0 0 5) (ml 5 11 0 0 11 0)))) (l p66 (q D9 p66)))
abbrev p68:=ml 15 39 0 390 13 0
abbrev uV:=T 1 bY (T 1 aV qF)
abbrev p69:=ml 5 21 0 70 7 0
abbrev S5:=c uV (b p69 p69)
abbrev p7A:=r uV uV
abbrev S6:=ml 2 21 0 14 14 0
abbrev p7B:=T 1 aV pK
abbrev S7:=ml 3 21 0 21 0 2
abbrev p7C:=e S6 (b (ml 3 21 0 21 14 0) S7)
abbrev p7D:=ml 2 21 0 28 7 0
abbrev p7E:=Y 13 1 0 uV (U (d p7D p7D))
abbrev S8:=ml 10 15 0 90 6 0
abbrev p7F:=A 7 (F 5 (r S5 S5) (C 4 S5 (q p7A p7A))) (s (q (c (E 2 S6 (f f4 p7B)) p7C) (r p7E p7E)) (s (b S8 (ml 10 15 0 90 0 4)) (l (d lE lE) (p gF iH))))
abbrev p7G:=ml 59 81 0 2106 0 33
abbrev p7H:=b p7G p7G
abbrev Ea:=ml 3 59 0 90 29 0
abbrev p7I:=f tT tT
abbrev uW:=j Qf p7I
abbrev p7J:=p Ea (o (ml 3 59 0 30 49 0) uW)
abbrev Eb:=p Ea p7J
abbrev h7:=ml 5 59 0 145 30 0
abbrev p7K:=b h7 (b h7 h7)
abbrev p7L:=c Eb p7K
abbrev S9:=ml 10 59 0 290 30 0
abbrev p7M:=b S9 (b S9 S9)
abbrev Ta:=c p7L p7M
abbrev h8:=ml 21 59 0 609 30 0
abbrev Ec:=b h8 h8
abbrev Tb:=b h8 Ec
abbrev Tc:=s (l Ta Ta) (c Ta Tb)
abbrev Td:=ml 10 15 0 60 9 0
abbrev p7N:=ml 10 30 0 100 20 0
abbrev p7O:=a (a (g (b Ko Ko) oM) (b Td Td)) (b p7N p7N)
abbrev Ed:=a b5 aX
abbrev p7P:=u Ed Ed
abbrev p7Q:=E 2 Ed p7P
abbrev Ee:=f a2 If
abbrev Te:=l (f Ee (a e2 aX)) uW
abbrev p7R:=c (W (ml 5 59 0 50 49 0) Te) p7K
abbrev uX:=ml 9 59 0 270 29 0
abbrev Ef:=b uX uX
abbrev Eg:=b Ef Ef
abbrev Tf:=b uX Eg
abbrev Tg:=d Tf Tf
abbrev p7S:=c (B 15 p7O (B 15 p7O (W (t (c (p (f jI b5) (h jK (h a4 gA))) (a e7 (a nS Ch))) (l p7P p7Q)) p7R))) Tg
abbrev p7T:=c Tg Tg
abbrev Th:=d uX (b Eg Eg)
abbrev p7U:=B 9 Ef (E 6 Eb (y Eb Eb))
abbrev Ti:=D 9 Eg p7U
abbrev Eh:=b Ec Ec
abbrev uY:=b h8 (b Eh Eh)
abbrev dP:=ml 21 59 0 630 29 0
abbrev Ei:=b dP dP
abbrev Ej:=b Ei Ei
abbrev Tj:=b Ej Ej
abbrev p7V:=b dP Tj
abbrev Tk:=ml 2 21 0 21 0 1
abbrev Ek:=d o4 o4
abbrev p7W:=e Tk (a Ek gK)
abbrev El:=ml 3 21 0 42 7 0
abbrev Em:=d El (b El El)
abbrev Tl:=e p7W (d Em Em)
abbrev p7X:=ml 5 30 0 60 18 0
abbrev En:=n aU e7
abbrev Tm:=W p7X (a pdP En)
abbrev Tn:=h cM (g lF K5)
abbrev p7Y:=B 21 Ei (B 21 dP (B 21 dP (A 21 (g (c (d p7W Em) Tl) (c Tl Tl)) (C 11 (z Tm Tm) (v Tm (B 6 (ml 6 30 0 72 18 0) (h Tn Tn)))))))
abbrev p7Z:=B 21 p7V (B 21 Ej p7Y)
abbrev To:=b dP Ej
abbrev p70:=b To To
abbrev p71:=B 21 To p7Y
abbrev p72:=E 21 (b (b dP Ei) (b Tj Tj)) (D 21 p70 p71)
abbrev p73:=j (f aT iI) Qh
abbrev p74:=ml 6 30 0 120 10 0
abbrev p75:=b p74 p74
abbrev Eo:=c p73 (a v1 p75)
abbrev p76:=a lU Gn
abbrev Tp:=f p76 (u (ml 2 30 0 20 20 0) (T 1 bK (S 0 y4 k9)))
abbrev p77:=r Tp Tp
abbrev p78:=B 7 dP (B 7 dP (C 4 Eo (q p77 p77)))
abbrev eP:=ml 39 59 0 1170 29 0
abbrev Ep:=b eP eP
abbrev Er:=b Ep Ep
abbrev uZ:=ml 5 59 0 150 29 0
abbrev p79:=b uZ uZ
abbrev p8A:=ml 5 8 0 32 0 1
abbrev p8B:=f (e cN GP) (a (c gZ pk4) (b p8A p8A))
abbrev p8C:=n (x tO aY) (Z 1 0 0 (V (U DU)) (U (V (U DU))))
abbrev p8D:=h (D 2 (a (n bU (m (X 20 0 0 (V oH) Ds) (e g1 t9))) (e gP M4)) (B 1 p8B p8B)) (e (a pxP Ot) (a p8C p8C))
abbrev p8E:=E 5 uZ p8D
abbrev p8F:=E 5 p79 (E 5 uZ p8E)
abbrev Tq:=W p8F p8F
abbrev Tr:=C 20 (D 10 Ti Tq) (D 10 Tq Tq)
abbrev p8G:=B 39 (b eP (b Er Er)) Tr
abbrev p8H:=b eP Er
abbrev Es:=b p8H p8H
abbrev u0:=B 39 Es Tr
abbrev p8I:=D 39 (b Es Es) u0
abbrev Ts:=l (f poV Ed) p73
abbrev p8J:=z Ts Ts
abbrev p8K:=ml 7 10 0 70 0 0
abbrev p8L:=b S8 S8
abbrev p8M:=a (g oM (b p8K p8K)) p8L
abbrev p8N:=ml 10 30 0 200 10 0
abbrev p8O:=b p8N p8N
abbrev Tt:=a p8M p8O
abbrev Et:=c (C 10 Eo p8J) (c Tt Tt)
abbrev p8P:=B 13 eP (B 13 eP Et)
abbrev Tu:=a cA (b PU PU)
abbrev p8Q:=r D8 D8
abbrev Tv:=C 4 (c (j G1 p7I) (a ZL Tu)) (q p8Q p8Q)
abbrev p8R:=C 7 Tv Tv
abbrev Eu:=ml 21 59 0 567 32 0
abbrev p8S:=b Eu (b Eu Eu)
abbrev p8T:=b Eu (b p8S p8S)
abbrev p8U:=c p8T p8T
abbrev p8V:=ml 4 22 0 66 0 1
abbrev p8W:=ml 7 22 0 110 0 2
abbrev p8X:=ml 15 22 0 198 0 6
abbrev p8Y:=ml 22 30 0 396 12 0
abbrev p8Z:=g Q0 tB
abbrev p80:=ml 4 6 0 24 0 0
abbrev p81:=m bC pPB
abbrev Tw:=g (g (m tF d8) (g aG (b p80 p80))) p81
abbrev p82:=ml 7 11 0 55 0 2
abbrev p83:=e p7B (c lN lN)
abbrev p84:=ml 3 22 0 48 6 0
abbrev p85:=T 1 aV Yk
abbrev p86:=c p85 (m Op rB)
abbrev p87:=ml 2 44 0 22 33 0
abbrev u1:=a p85 lL
abbrev p88:=a lM lM
abbrev Tx:=ml 2 22 0 22 0 1
abbrev p89:=d Tx (ml 2 22 0 22 11 0)
abbrev p9A:=Y 11 0 0 lM (U p89)
abbrev p9B:=u u1 u1
abbrev p9C:=C 4 (a p9A p9A) (j p9B p9B)
abbrev p9D:=ml 2 11 0 16 3 0
abbrev p9E:=d p89 (a (d p9D p9D) (a bT pW))
abbrev Ev:=ml 59 87 0 2349 0 32
abbrev p9F:=b Ev (b Ev Ev)
abbrev Ew:=ml 59 171 0 4617 0 32
abbrev Ty:=b Ew Ew
abbrev Ex:=ml 2 171 0 36 153 0
abbrev Ey:=T 0 bY Gi
abbrev oQ:=a Ey (d Tk Tk)
abbrev p9G:=f Ey (a (a p65 aD) pL)
abbrev Tz:=S 0 (a i7 i7) pL
abbrev p9H:=a gN gN
abbrev p9I:=a p9G (a Ey p9H)
abbrev Ez:=j (d (f oQ p9G) (a oQ (a Tz (a IX IX)))) (u p9I p9I)
abbrev p9J:=p Ex (p Ex Ez)
abbrev TA:=l Ez Ez
abbrev TB:=a Tz p9H
abbrev p9K:=v (p Ex (p (a (a oQ (a Ey Gs)) (a TB TB)) Ez)) TA
abbrev EA:=B 36 Ty (B 36 Ew (C 18 (C 9 (v p9J TA) p9K) (C 9 (v (p Ex p9J) TA) p9K)))
abbrev p9L:=a aC pUZ
abbrev TC:=n bR bB
abbrev p9M:=a (f aC (a TC bX)) iN
abbrev p9N:=j (f (a eZ iN) (f p9L (a (a b7 a4) x9))) (f p9M p9M)
abbrev p9O:=ml 2 12 0 20 2 0
abbrev p9P:=ml 2 21 0 42 0 0
abbrev p9Q:=d p9P p9P
abbrev p9R:=ml 2 43 0 78 4 0
abbrev p9S:=ml 2 86 0 160 6 0
abbrev p9T:=a Tz (d Tx Tx)
abbrev TD:=a (a oQ TB) (a p9T p9T)
abbrev p9U:=c p9N (d (a (a (a (a iW (d p9O p9O)) p9Q) (d p9R p9R)) (d p9S p9S)) TD)
abbrev p9V:=d TD TD
abbrev p9W:=ml 4 21 0 42 0 2
abbrev p9X:=b p9W p9W
abbrev p9Y:=f p9X YP
abbrev p9Z:=m lT (m bL (w aO GC))
abbrev p90:=g p9Z p9Z
abbrev p91:=ml 6 30 0 90 15 0
abbrev p92:=b p91 p91
abbrev u2:=a yA yA
abbrev oR:=e aO cA
abbrev TE:=c (e Al aP) oR
abbrev p93:=e aO oR
abbrev TF:=a pGN qG
abbrev p94:=a TF nP
abbrev p95:=g (c (c p94 uU) u2) (c u2 u2)
abbrev p96:=C 15 (v (l p9U (c p9N p9V)) (l p9U (c (j (f (d oQ oQ) (f p9X (a (f g3 (e b2 bX)) pJ))) (f p9Y p9Y)) p9V))) (A 10 (h (F 2 p90 (c (c (q BG Nf) p92) u2)) (s p90 (F 1 (F 1 TE TE) (g TE (c bL (e aO p93)))))) (t p95 p95))
abbrev TG:=B 63 (B 36 (b p96 Ty) EA) (B 27 EA (b p96 (b Ew Ty)))
abbrev p97:=A 507 (D 221 (B 119 (B 51 (A 54 (B 34 (ml 59 81 0 2269 0 31) (F 18 (B 8 p6Z p6Z) (v (v p61 p61) (o p62 p62)))) (b (F 28 (B 26 (ml 39 59 0 1014 33 0) (F 13 (C 13 (b p63 p63) p67) (c p67 (b p68 p68)))) (B 28 (ml 42 59 0 1092 33 0) (C 14 p7F p7F))) (b p7H p7H))) (A 24 (B 18 Tc (B 9 Tc Tc)) (F 9 (c p7S p7T) (c (C 9 Th Ti) uY)))) (A 56 (F 21 (D 21 p7Z p7Z) p72) (F 21 (E 21 (b (B 7 p78 p78) (b dP p70)) (D 21 p7V p71)) p72))) (A 104 (F 39 (D 39 p8G p8G) p8I) (F 39 (D 39 (b (B 13 p8P p8P) (b eP Es)) u0) p8I))) (D 252 (B 126 (B 72 (A 29 (b (F 14 p8R p8R) (g p8U p8U)) (b (F 22 (c Tv (a (g (c (c iN (b p8V p8V)) (b p8W p8W)) (b p8X p8X)) (b p8Y p8Y))) (F 11 (v (j (F 1 (F 1 p8Z p8Z) Tw) (F 1 Tw Tw)) (h (q (a (m x8 (g oG oG)) (b p82 p82)) (f p83 p83)) (q (r (b p84 p84) (a YO (d lL lL))) (f p86 p86)))) (z (C 4 (c (D 2 p87 (f u1 u1)) (c p88 p88)) p9C) (C 4 (c (u p87 (a u1 lM)) (a p9E p9E)) p9C)))) (b Ev (b p9F p9F)))) (B 36 EA EA)) TG) (B 126 TG TG))
abbrev kV:=ml 59 75 0 2250 0 29
abbrev EB:=b kV kV
abbrev p98:=b EB EB
abbrev TH:=b kV p98
abbrev TI:=b TH TH
abbrev p99:=a dA dA
abbrev f5:=a e9 hX
abbrev u3:=a (S 0 a1 aD) hX
abbrev qaA:=a (a p99 f5) (a u3 u3)
abbrev EC:=S 0 tF aV
abbrev qaB:=T 1 e9 EC
abbrev qaC:=T 1 e9 f4
abbrev u4:=S 0 dA bY
abbrev qaD:=a qaC u4
abbrev TJ:=f (f p99 qaB) qaD
abbrev TK:=f g0 (a gX a4)
abbrev qaE:=a b7 dR
abbrev TL:=a qaE aC
abbrev qaF:=p TJ (j (f eL TK) (f TL TL))
abbrev qaG:=E 5 qaA qaF
abbrev TM:=a iW pNP
abbrev qaH:=ml 2 19 0 30 4 0
abbrev qaI:=d qaH qaH
abbrev qaJ:=ml 2 38 0 62 7 0
abbrev ED:=a (a TM qaI) (d qaJ qaJ)
abbrev qaK:=c qaG (e ED (b (ml 6 75 0 300 25 0) (ml 6 75 0 300 0 2)))
abbrev oS:=a dA bY
abbrev EE:=C 15 (z (c qaG (e ED (e ED (b (ml 3 75 0 150 0 1) (ml 3 75 0 150 25 0))))) qaK) (C 10 qaK (z (E 5 ED qaF) (C 4 (d (f (a (S 0 dA dA) oS) qaD) qaA) (D 2 TJ TJ))))
abbrev u5:=B 75 TI (B 75 TH (B 50 EE (B 25 EE EE)))
abbrev qaL:=B 75 u5 u5
abbrev qaM:=L 150 (B 75 (b TI TI) u5) qaL
abbrev qaN:=B 25 kV EE
abbrev qaO:=b kV EB
abbrev TN:=b kV (b qaO qaO)
abbrev qaP:=b qaN TN
abbrev qaQ:=b u5 (b p98 (b EB (b kV (b TN TN))))
abbrev qaR:=ml 2 29 0 40 9 0
abbrev qaS:=ml 2 15 0 18 6 0
abbrev qaT:=ml 2 8 0 14 1 0
abbrev TO:=a b4 (d qaT qaT)
abbrev qaU:=E 1 (a (d qaR qaR) (a (d qaS qaS) TO)) Tp
abbrev qaV:=C 10 Tt p8J
abbrev TP:=C 10 (q Eo (r qaU qaU)) qaV
abbrev qaW:=ml 3 59 0 87 30 0
abbrev EF:=y qaW (a (a (a f9 aH) cT) pTQ)
abbrev EG:=b uZ p79
abbrev TQ:=ml 10 59 0 300 29 0
abbrev qaX:=b TQ (b TQ TQ)
abbrev TR:=ml 20 59 0 600 29 0
abbrev qaY:=c (c (c (p qaW EF) EG) qaX) (b TR (b TR TR))
abbrev u6:=o qaY qaY
abbrev TS:=B 6 (B 15 TP TP) u6
abbrev qaZ:=b uY uY
abbrev TT:=E 2 (ml 2 59 0 58 30 0) (a (j a5 (a MG c8)) hW)
abbrev u7:=y TT EF
abbrev qa0:=v u7 (y EF EF)
abbrev qa1:=B 21 Ec (B 21 h8 (B 21 h8 (C 11 (z u7 u7) qa0)))
abbrev qa2:=E 21 qaZ (D 21 uY (B 21 (b h8 Eh) qa1))
abbrev dQ:=ml 11 59 0 319 30 0
abbrev TU:=b dQ dQ
abbrev TV:=b TU TU
abbrev qa3:=b dQ TU
abbrev u8:=ml 11 59 0 330 29 0
abbrev qa4:=b u8 u8
abbrev TW:=b qa4 qa4
abbrev qa5:=b u8 TW
abbrev qa6:=d u8 (b qa5 qa5)
abbrev qa7:=B 11 TS (c (E 11 (b dQ TV) (D 11 qa3 (B 11 dQ (B 11 dQ (B 11 dQ (B 11 dQ (B 11 dQ (B 11 dQ qa0)))))))) (d qa6 qa6))
abbrev qa8:=F 94 (D 21 (B 36 TS TS) qa2) (D 47 qa7 qa7)
abbrev u9:=ml 9 59 0 261 30 0
abbrev EH:=b u9 u9
abbrev TX:=b u9 EH
abbrev qa9:=B 9 EH (B 9 u9 (z (D 2 TT TT) u7))
abbrev qbA:=b EH EH
abbrev qbB:=b u9 qbA
abbrev TY:=d qbB qbB
abbrev vA:=ml 6 15 0 36 9 0
abbrev EI:=ml 6 30 0 60 20 0
abbrev TZ:=a (a (c dT p0T) (b vA vA)) (b EI EI)
abbrev qbC:=ml 6 7 0 6 6 0
abbrev T0:=c d7 d7
abbrev qbD:=b iH T0
abbrev qbE:=e pNL (d iE aP)
abbrev T1:=d qbD (d qbE qbE)
abbrev T2:=ml 5 29 0 85 12 0
abbrev qbF:=c (W (ml 5 29 0 40 21 0) (p (f gV x6) YC)) (b T2 (b T2 T2))
abbrev qbG:=g kT kT
abbrev T3:=a b7 f8
abbrev qbH:=f T3 T3
abbrev qbI:=g aY aY
abbrev oT:=a aP aP
abbrev qbJ:=d oT oT
abbrev qbK:=d qbD (d kN kN)
abbrev T4:=B 51 (c (c (D 9 TX qa9) TY) (c TY TY)) (B 6 (C 30 (C 12 (p TZ (y TZ (o TZ (p (b Ea Ea) p7J)))) (A 6 (h (y (m (d eF DG) (x Ai Ai)) (o (m AS pg2) (b puF (a (b qbC qbC) b8)))) T1) (h T1 T1))) (A 15 (W (z qbF qbF) (s (q (a qbG qbG) (e qbH (a qbI qbI))) (g (c (p mX (f (D 2 lQ pW6) (u DP pRR))) kN) (c kN kN)))) (v (D 9 (b EI (d qbJ qbJ)) (B 6 p7Q (B 6 EI (h iH iH)))) (h qbK qbK)))) u6)
abbrev EJ:=D 60 T4 T4
abbrev qbL:=A 414 (A 187 qa8 qa8) (A 240 (F 120 (D 21 (B 12 (B 6 TP u6) (B 6 u6 u6)) qa2) EJ) (F 120 EJ EJ))
abbrev kW:=ml 59 153 0 4590 0 29
abbrev qbM:=A 26 qaN (B 26 (ml 59 78 0 2340 0 29) (F 13 Et Et))
abbrev qbN:=B 51 kW (B 51 kW qbM)
abbrev T5:=B 51 qbN qbN
abbrev T6:=b kW kW
abbrev qbO:=b kW T6
abbrev T7:=b qbO qbO
abbrev qbP:=B 51 (B 102 T5 T5) (b (b qbM T7) (b T7 T7))
abbrev qbQ:=D 9 Tf p7U
abbrev T8:=D 18 (d Th Th) (D 9 qbQ qbQ)
abbrev T9:=ml 13 59 0 377 30 0
abbrev qbR:=b T9 T9
abbrev qbS:=c p8E (b T9 (b qbR qbR))
abbrev qbT:=W qbS qbS
abbrev qbU:=B 10 qbT qbT
abbrev Ua:=B 40 (C 18 T8 T8) (C 20 qbU qbU)
abbrev qbV:=d EG EG
abbrev Ub:=ml 23 59 0 667 30 0
abbrev qbW:=b Ub Ub
abbrev qbX:=c (c p8D (c qbV qbV)) (b Ub (b qbW qbW))
abbrev qbY:=B 10 (C 9 p7T (c Ti (b dQ (b TV TV)))) (W qbX qbX)
abbrev Uc:=B 19 qbY qbY
abbrev Ud:=b eP Ep
abbrev qbZ:=b Ud Ud
abbrev qb0:=b eP qbZ
abbrev Ue:=b Er (b Ep (b eP (b qb0 qb0)))
abbrev qb1:=D 153 qbP (A 77 (L 38 Uc Uc) (L 39 Uc (d u0 Ue)))
abbrev qb2:=ml 10 14 0 40 10 0
abbrev Uf:=ml 10 30 0 120 18 0
abbrev Ug:=ml 2 10 1 9 0 0
abbrev Uh:=z Ek (E 4 Ug (j Oh Oh))
abbrev qb3:=c En En
abbrev Ui:=ml 7 10 0 35 5 0
abbrev Uj:=b Ui Ui
abbrev qb4:=F 5 Uj ZD
abbrev Uk:=ml 5 59 0 165 26 0
abbrev qb5:=b D4 (b D4 D4)
abbrev qb6:=g qb5 qb5
abbrev qb7:=b qb6 qb6
abbrev Ul:=e cA GB
abbrev EK:=b dX dX
abbrev b0:=d dX (b EK EK)
abbrev qb8:=a b0 b0
abbrev qb9:=a (a (g qb7 qb7) Ul) (b Uf (c qb8 qb8))
abbrev h9:=ml 5 59 0 125 34 0
abbrev qcA:=b h9 (b h9 h9)
abbrev qcB:=d qcA qcA
abbrev qcC:=c (E 5 h9 (E 5 h9 (D 5 h9 (W h9 (W h9 (p (f Hb n5) (h L5 (a Hg iS)))))))) (c qcB qcB)
abbrev qcD:=D 10 (e (B 15 (a (a (b qb2 qb2) d0) (b Uf Uf)) (W (t (a (F 5 pP Uh) qb3) (a qb4 qb3)) (c (W (ml 5 59 0 70 45 0) (l (f FM pKA) (j Kj Qh))) (b Uk (b Uk Uk))))) (d qb9 qb9)) (W qcC qcC)
abbrev Um:=b yB yB
abbrev iA:=ml 5 15 0 30 9 0
abbrev qcE:=b iA iA
abbrev qcF:=ml 7 15 0 63 6 0
abbrev qcG:=s (F 2 (c Um Um) (q Um (d (f q1 q1) (d lU lU)))) (g (c (d (h dI (G 3 d6 pX)) (a AH (d fB (b rT rT)))) (b hZ (b iA qcE))) (b d0 (c lO (b qcF qcF))))
abbrev Un:=ml 10 15 0 75 0 5
abbrev Uo:=b Un Un
abbrev qcH:=ml 10 15 0 50 10 0
abbrev Up:=a (b qcH qcH) d0
abbrev qcI:=b (b (a qb4 Uo) Up) (b Up Up)
abbrev qcJ:=A 10 (W qcG qcG) (z qcI qcI)
abbrev qcK:=ml 10 30 0 190 11 0
abbrev Uq:=C 10 (a p8M (b qcK qcK)) (z Te Te)
abbrev Ur:=B 25 qcJ (B 15 Uq p7S)
abbrev qcL:=B 10 Uq Uq
abbrev qcM:=ml 3 59 0 147 10 0
abbrev qcN:=v (b qcM qcM) (h (E 2 Ee (u Ee Ee)) (c (f (j a4 XW) iT) cH))
abbrev qcO:=ml 14 21 0 196 7 0
abbrev qcP:=c b5 pcP
abbrev qcQ:=ml 10 21 0 140 7 0
abbrev qcR:=ml 7 21 0 98 7 0
abbrev qcS:=B 21 uY (B 21 Eh qa1)
abbrev Us:=D 21 qaZ qcS
abbrev qcT:=A 21 (F 21 Us Us) (g Us Ue)
abbrev qcU:=B 63 (A 175 (F 90 (D 25 qcD qcD) (D 45 Ur Ur)) (F 65 (D 65 Ur (B 45 qcJ (B 40 (c p7R p7M) (B 20 qcL qcL)))) (B 39 (b (C 14 (B 12 (ml 18 59 0 540 29 0) (v qcN qcN)) (B 14 dP (A 7 (F 7 (b qcO qcO) (F 5 (r qcP qcP) (z x0 Ht))) (F 7 (c (e S6 p7C) (b qcQ qcQ)) (C 7 (b qcR qcR) (v uV (h (q f4 (r f4 f4)) (G 3 JR p3E)))))))) qbZ) Tr))) qcT
abbrev qcV:=a ZX p75
abbrev Ut:=c uW qcV
abbrev Uu:=b TX TX
abbrev qcW:=ml 5 10 0 25 5 0
abbrev Uv:=g DC (g (b qcW qcW) (g B3 B3))
abbrev qcX:=ml 6 14 0 30 9 0
abbrev qcY:=o (b Uv Uv) (o Uv (c (o qcX (o qcX (G 3 Ss (c px2 (b Gz Gz))))) (b xE xE)))
abbrev qcZ:=b xA xA
abbrev qc0:=c fA fA
abbrev Uw:=c fA qc0
abbrev vB:=ml 5 8 0 25 3 0
abbrev qc1:=b vB (b vB vB)
abbrev qc2:=g qc1 qc1
abbrev qc3:=g (d (h Lg (o qcZ (g K9 KY))) (m (b uT (b uT (b uT (c gM dD)))) (b j4 (b Uw Uw)))) (g (n b8 (x D2 D2)) (b qc2 qc2))
abbrev Ux:=b hZ qcE
abbrev Uy:=b dX EK
abbrev Uz:=c Uy Uy
abbrev qc4:=b Uz Uz
abbrev qc5:=g (d (o vA (o vA (o vA Tn))) (d Ux Ux)) qc4
abbrev qc6:=o qc5 qc5
abbrev qc7:=D 27 T8 (D 24 (e (b Ut Uu) (d Uu Uu)) (A 12 (F 6 (L 3 qcY qcY) (o qc3 qc3)) (F 6 qc6 qc6)))
abbrev qc8:=D 45 qc7 qc7
abbrev qc9:=v Ut (v qcV (l uW uW))
abbrev UA:=c p7L qa3
abbrev qdA:=o UA UA
abbrev qdB:=B 6 qc9 qdA
abbrev qdC:=B 6 (o qc9 UA) qdA
abbrev qdD:=B 36 (C 15 qdB qdB) (C 18 qdC qdC)
abbrev qdE:=A 252 (L 90 qc8 qc8) (L 120 (B 66 qdD qdD) EJ)
abbrev qdF:=ml 10 14 0 50 9 0
abbrev UB:=ml 10 30 0 130 17 0
abbrev qdG:=b UB UB
abbrev qdH:=ml 8 10 0 40 5 0
abbrev UC:=ml 5 59 0 175 24 0
abbrev UD:=ml 5 14 0 25 9 0
abbrev qdI:=b UD (b UD UD)
abbrev qdJ:=c qdI qdI
abbrev UE:=b UB qdG
abbrev UF:=b UE UE
abbrev qdK:=a (a (b qdJ qdJ) Ul) UF
abbrev kX:=ml 11 59 0 297 32 0
abbrev iB:=ml 5 59 0 135 32 0
abbrev qdL:=W iB (t (a SS NY) (t En Cr))
abbrev qdM:=b kX (b kX kX)
abbrev qdN:=b qdM qdM
abbrev qdO:=D 11 (e (B 15 (a (a (b qdF qdF) d0) qdG) (W (t (a (g Uh Uj) Uo) (a (g Uh (b qdH qdH)) Uo)) (c (W (ml 5 59 0 80 43 0) (p (f FM (S 0 b5 aX)) (j Kj p0A))) (b UC (b UC UC))))) (d qdK qdK)) (e (B 11 kX (B 11 kX (B 11 kX (B 11 kX (v qdL (B 6 (ml 6 59 0 162 32 0) (l S0 S0))))))) (d qdN qdN))
abbrev UG:=D 26 qdO qdO
abbrev UH:=B 63 (A 112 (F 52 UG UG) (F 60 UG T4)) qcT
abbrev qdP:=b iB (b iB iB)
abbrev qdQ:=d qdP qdP
abbrev qdR:=c (E 5 iB (E 5 iB (D 5 iB (W iB qdL)))) (c qdQ qdQ)
abbrev qdS:=W qdR qdR
abbrev qdT:=D 10 qdS qdS
abbrev qdU:=D 20 qdT qdT
abbrev UI:=ml 13 59 0 390 29 0
abbrev qdV:=b UI UI
abbrev qdW:=c (E 5 h7 (E 5 h7 (E 5 h7 (D 5 h7 (W h7 u7))))) (b UI (b qdV qdV))
abbrev qdX:=B 10 (c (D 9 qbA qa9) (b u8 (b TW TW))) (W qdW qdW)
abbrev qdY:=D 19 qdX qdX
abbrev qdZ:=b Eo (b uX Ef)
abbrev qd0:=l qdZ qdZ
abbrev qd1:=W qaV (c (c (W (ml 5 59 0 55 48 0) Ts) EG) qaX)
abbrev qd2:=b Et Ud
abbrev qd3:=F 26 (C 30 (B 6 qd0 qd0) (B 15 qd1 qd1)) (B 13 qd2 qd2)
abbrev qd4:=f p76 (a (a IT f7) aP)
abbrev qd5:=r qd4 qd4
abbrev qd6:=b (C 4 Ut (q qd5 qd5)) (b h8 (b Tb Tb))
abbrev qd7:=b kW (b T6 T6)
abbrev qd8:=b T5 (b kW (b qd7 qd7))
abbrev qd9:=B 102 qd8 qd8
abbrev qeA:=a o8 z8
abbrev EL:=a qeA qeA
abbrev oU:=a EL EL
abbrev qeB:=ml 2 76 0 76 0 1
abbrev vC:=d qeB qeB
abbrev qeC:=ml 2 38 0 38 0 1
abbrev kY:=d qeC qeC
abbrev qeD:=ml 2 19 0 19 0 1
abbrev eQ:=d qeD qeD
abbrev qeE:=S 0 EC bY
abbrev qeF:=f eQ qeE
abbrev qeG:=f vC (f kY qeF)
abbrev EM:=f (a oU oU) qeG
abbrev qeH:=r EM EM
abbrev qeI:=q EM qeH
abbrev qeJ:=f kY (f eQ D9)
abbrev qeK:=f vC qeJ
abbrev qeL:=a (a eE wT) (b (ml 3 21 0 0 0 3) (ml 3 21 0 0 21 0))
abbrev qeM:=a qeL qeL
abbrev cI:=b (ml 3 38 0 0 0 3) (ml 3 38 0 0 38 0)
abbrev c5:=b (ml 3 19 0 0 0 3) (ml 3 19 0 0 19 0)
abbrev UJ:=f zW zW
abbrev qeN:=j eW UJ
abbrev qeO:=j c5 qeN
abbrev vD:=b (ml 3 76 0 0 0 3) (ml 3 76 0 0 76 0)
abbrev qeP:=f (j qeM (j cI qeO)) (f vD (f cI (f c5 (a T3 eW))))
abbrev qeQ:=b (ml 5 76 0 0 0 5) (ml 5 76 0 0 76 0)
abbrev qeR:=b (ml 5 38 0 0 0 5) (ml 5 38 0 0 38 0)
abbrev UK:=a bW (a nS nS)
abbrev qeS:=b (ml 5 153 0 0 0 5) (ml 5 153 0 0 153 0)
abbrev qeT:=ml 10 305 0 60 299 0
abbrev qeU:=ml 2 76 0 150 1 0
abbrev qeV:=ml 2 38 0 72 2 0
abbrev EN:=a (d qeV qeV) (a TM p9Q)
abbrev qeW:=ml 2 153 0 298 4 0
abbrev vE:=a (a (d qeU qeU) EN) (d qeW qeW)
abbrev UM:=c vE vE
abbrev b1:=a eL eZ
abbrev oV:=a b1 b1
abbrev qeX:=a zW dR
abbrev qeY:=a qeX aC
abbrev UN:=f oV (f b1 (a TL eZ))
abbrev EO:=j (f (a oV oV) (f oV (f b1 (f (a Bk aC) qeY)))) (f UN UN)
abbrev qeZ:=y EO EO
abbrev EP:=B 15 (t (l qeH qeI) (c (l (f qeK qeK) qeP) (a (a qeQ (a qeR (a UK (b (ml 5 20 0 0 0 5) (ml 5 20 0 0 20 0))))) qeS))) (B 15 (a (b qeT qeT) (c vE (c UM UM))) (E 12 EO (v qeZ qeZ)))
abbrev qe0:=a u3 eQ
abbrev qe1:=a qe0 qe0
abbrev kZ:=a oS oS
abbrev qe2:=a kZ kZ
abbrev k0:=a Dn bY
abbrev oW:=a k0 k0
abbrev qe3:=f k0 qeE
abbrev UO:=a oW oW
abbrev qe4:=a EC bY
abbrev qe5:=f kZ (f k0 qe4)
abbrev EQ:=a hX bY
abbrev UP:=a k0 EQ
abbrev UQ:=a EL UP
abbrev UR:=f (f (a qe1 qe1) (f qe2 (f oW qe3))) (a (f UO qe5) (a UO UQ))
abbrev US:=ml 2 611 0 116 553 0
abbrev UT:=D 2 US UR
abbrev qe6:=E 2 US (E 2 US UT)
abbrev qe7:=E 4 (q UR UR) (B 2 qe6 qe6)
abbrev UU:=a aC (a a3 a3)
abbrev ER:=a cI (a c5 UU)
abbrev qe8:=ml 6 305 0 36 299 0
abbrev qe9:=a kA kA
abbrev UV:=a kB qe9
abbrev qfA:=a UV UV
abbrev vF:=a qfA qfA
abbrev ES:=d b1 b1
abbrev ET:=e b1 ES
abbrev vG:=a jO jO
abbrev qfB:=h UV (a (e (y (ml 3 10 0 12 6 0) p64) vG) fW)
abbrev qfC:=h ET qfB
abbrev qfD:=D 9 (h qeI (c qeP (a (a vD ER) (b (ml 3 153 0 0 0 3) (ml 3 153 0 0 153 0))))) (B 9 (a (b qe8 qe8) (c vE UM)) (A 6 (h (a vF vF) (h (a ET ET) qfC)) (h (h vF (h ET (a (a (s tE Gb) fW) (a fW fW)))) (h vF qfC))))
abbrev EU:=C 23 EP (D 15 (B 8 (ml 7 611 0 2653 232 0) qe7) qfD)
abbrev qfE:=ml 2 305 0 598 6 0
abbrev qfF:=ml 2 20 0 20 0 1
abbrev UW:=d qfF qfF
abbrev qfG:=ml 2 39 0 39 0 1
abbrev vH:=a pRP pL
abbrev EV:=a kY (a vH EQ)
abbrev qfH:=a (a (a (a d5 bY) UW) (d qfG qfG)) EV
abbrev qfI:=E 5 (a (d qfE qfE) vE) (p (f EM (a qeG qfH)) EO)
abbrev qfJ:=W qfI qfI
abbrev EW:=ml 3 611 0 174 553 0
abbrev qfK:=a (a aZ aZ) wT
abbrev qfL:=a qfK qfK
abbrev vI:=a qfL qfL
abbrev qfM:=f c5 (a (e Ug bY) aC)
abbrev qfN:=f c5 qeY
abbrev qfO:=f cI qfN
abbrev qfP:=f vI qfO
abbrev EX:=j (f (a vI vI) (f vI (f cI qfM))) (f qfP qfP)
abbrev UX:=o EW EX
abbrev EY:=C 26 EP (E 16 qfJ (D 10 (E 6 EW (y UX UX)) qfJ))
abbrev qfQ:=C 48 EY EU
abbrev qfR:=C 198 (C 96 (C 48 (C 25 EP EP) EU) (C 48 EU EU)) (C 99 qfQ qfQ)
abbrev qfS:=D 15 qe7 qfD
abbrev qfT:=C 102 (C 51 (C 23 qfS qfS) EY) (C 51 EY EY)
abbrev UY:=ml 2 305 0 305 0 1
abbrev qfU:=ml 2 152 0 152 76 0
abbrev qfV:=ml 2 76 0 76 38 0
abbrev qfW:=ml 2 38 0 38 19 0
abbrev UZ:=ml 2 20 0 20 10 0
abbrev U0:=ml 2 9 1 8 0 0
abbrev qfX:=u U0 U0
abbrev U1:=b (ml 5 10 0 0 0 5) (ml 5 10 0 0 10 0)
abbrev qfY:=a (a (a (a (a (E 4 U0 (q qfX qfX)) U1) (b (ml 5 19 0 0 0 5) (ml 5 19 0 0 19 0))) qeR) qeQ) qeS
abbrev qfZ:=B 10 (ml 21 305 0 315 290 0) (z (z (e UY (e UY (e UY (a (d qfU qfU) (a (d qfV qfV) (a (d qfW qfW) (a (a fA Ek) (d UZ UZ)))))))) qfY) (c qfY (b (ml 6 305 0 0 305 0) (ml 6 305 0 0 0 6))))
abbrev qf0:=a fZ fZ
abbrev qf1:=g BN (w Hm zU)
abbrev U2:=ml 3 11 0 22 0 1
abbrev EZ:=d U2 (b U2 U2)
abbrev U3:=c EZ EZ
abbrev qf2:=a r0 U3
abbrev qf3:=c qf2 qf2
abbrev qf4:=c (f (c (a LF LF) (c qf0 qf0)) (e (a (m xB sE) Oe) (a qf1 qf1))) (a qf3 qf3)
abbrev qf5:=F 1 qf4 qf4
abbrev qf6:=ml 3 38 0 75 13 0
abbrev E0:=ml 3 21 0 42 0 1
abbrev U4:=b E0 E0
abbrev qf7:=a (a KO fZ) (d E0 U4)
abbrev U5:=c qf7 qf7
abbrev qf8:=c (e (b (ml 3 38 1 74 0 0) qf6) (e qf6 U5)) (c U5 U5)
abbrev qf9:=b Mv Mv
abbrev qgA:=a EZ EZ
abbrev qgB:=c qgA qgA
abbrev qgC:=b S7 S7
abbrev qgD:=ml 11 21 0 0 0 11
abbrev U6:=b qgD (b qgD (ml 11 21 0 0 21 0))
abbrev qgE:=t (F 2 qf5 qf5) (s (F 1 qf8 qf8) (g (l (a (g (e (a fH Ow) (g (x fS fS) zU)) (g (e eS py0) Sb)) (c (d El U4) (e U4 (e E0 Em)))) (a (g (e Lb (d qf9 qf9)) (g U3 U3)) (c qgB qgB))) (m (c (e p9L (d qgC qgC)) U6) (g U6 U6))))
abbrev qgF:=A 18 (C 10 qfZ qfZ) (A 9 qgE qgE)
abbrev qgG:=ml 5 611 0 435 524 0
abbrev E1:=a f5 f5
abbrev qgH:=a E1 E1
abbrev qgI:=a u4 u4
abbrev qgJ:=a qgI qgI
abbrev qgK:=S 0 f4 bY
abbrev qgL:=f E1 (f u4 qgK)
abbrev qgM:=a E1 (a f5 k0)
abbrev qgN:=a hX hX
abbrev oX:=a oS qgN
abbrev vJ:=a fL eW
abbrev U7:=a vJ vJ
abbrev E2:=a (a g0 aC) c5
abbrev qgO:=a U7 U7
abbrev qgP:=f qgO (f E2 qfM)
abbrev qgQ:=a tK tK
abbrev U8:=d qgQ qgQ
abbrev qgR:=a (a nG pVA) U8
abbrev qgS:=a qgR qgR
abbrev qgT:=ml 2 38 0 0 38 0
abbrev E3:=e qgT b1
abbrev qgU:=a E3 E3
abbrev U9:=d E3 E3
abbrev qgV:=h (a qgS qgS) (h (d qgU qgU) (h U9 (j (a (B 1 (ml 4 9 0 4 8 0) (n dG n0)) (d tK tK)) (j QP (f oI oI)))))
abbrev qgW:=l qgV qgV
abbrev qgX:=a (a DY DY) (c U8 U8)
abbrev qgY:=a kQ n9
abbrev qgZ:=g kQ kQ
abbrev Va:=d oV oV
abbrev Vb:=a aI cT
abbrev qg0:=h Va (h ES (h (d Vb Vb) (a (a pI (d a3 a3)) sL)))
abbrev qg1:=o (ml 4 153 0 12 150 0) qg0
abbrev qg2:=v (a (a qgX qgX) (a (c U9 U9) (a (c qgY qgY) (a DY (g qgZ qgZ))))) (l qg1 qg1)
abbrev qg3:=C 24 (W qgG (W qgG (l (f (f (a qgH qgH) (f qgJ qgL)) (a (f qgM qgL) (a qgJ (a oW oX)))) (j (f (a (a U7 E2) vI) (f qgO (f E2 qfN))) (f qgP qgP))))) (A 12 (v qgW qgW) (A 6 qg2 qg2))
abbrev qg4:=C 29 qg3 qg3
abbrev qg5:=C 58 qg4 qg4
abbrev oY:=a vH vH
abbrev Vc:=a oY oY
abbrev E4:=f oU qeJ
abbrev qg6:=a kY kZ
abbrev vK:=a qg6 UQ
abbrev E5:=a c7 pH
abbrev E6:=a E5 E5
abbrev qg7:=a E6 E6
abbrev qg8:=f vD (f cI (f c5 (a (a TC dR) aC)))
abbrev Vd:=j (f (a qg7 qg7) (f vD qfO)) (f qg8 qg8)
abbrev Ve:=l (f (f (a Vc Vc) (f oU (f oY (f eQ qe4)))) (a E4 vK)) Vd
abbrev qg9:=C 11 (z Ve Ve) (v Ve (l Vd Vd))
abbrev qhA:=C 21 qg9 qg9
abbrev qhB:=ml 15 19 0 190 0 5
abbrev qhC:=ml 15 38 0 380 0 5
abbrev qhD:=a (a (g (c (E 1 eU b5) pb9) (c x0 x0)) (b qhB qhB)) (b qhC qhC)
abbrev qhE:=ml 7 12 0 72 0 1
abbrev qhF:=a (X 35 0 0 CN (V CN)) (b qhE qhE)
abbrev qhG:=a qhF qhF
abbrev qhH:=ml 4 19 0 38 0 2
abbrev Vf:=b qhH qhH
abbrev E7:=d oS oS
abbrev Vg:=f kZ qe3
abbrev qhI:=a u4 UW
abbrev Vh:=a oW qhI
abbrev qhJ:=a UO Vh
abbrev qhK:=l (a (a qhG qhG) (b (ml 7 77 0 385 22 0) (ml 7 77 0 385 0 2))) (c (j (a (a (f uO (a YN zD)) Vf) (a E7 E7)) (u Vg Vg)) (d qhJ qhJ))
abbrev qhL:=ml 7 38 0 190 0 2
abbrev qhM:=ml 7 19 0 95 0 2
abbrev qhN:=ml 2 77 0 14 70 0
abbrev qhO:=d qhN Vh
abbrev qhP:=b (ml 4 10 0 20 5 0) H0
abbrev qhQ:=ml 4 10 0 30 0 1
abbrev Vi:=a (m bJ kU) (b qhQ qhQ)
abbrev qhR:=ml 2 38 0 74 1 0
abbrev qhS:=ml 2 19 0 34 2 0
abbrev qhT:=ml 2 5 0 10 0 0
abbrev qhU:=ml 2 10 0 20 0 0
abbrev qhV:=a (a bT (d qhT qhT)) (d qhU qhU)
abbrev qhW:=f qe2 Vg
abbrev vL:=t (h (f qhD qhD) qhK) (j qhK (q (a (a (b qhL qhL) (a (b qhM qhM) (a (g oG pQF) (c o5 (g d3 d3))))) (e qhN (c qhO qhO))) (q (a (a (a (a pjZ qhP) Vi) (a Vi Vi)) (d (a (d qhR qhR) (a (d qhS qhS) qhV)) UQ)) (u qhW qhW))))
abbrev Vj:=d cR b0
abbrev E8:=e b0 Vj
abbrev k1:=g Vj E8
abbrev E9:=d b0 b0
abbrev Vk:=g (d (W cR Cr) b0) E9
abbrev k2:=a k1 k1
abbrev Vl:=a (t k1 Vk) k2
abbrev Vm:=a k2 k2
abbrev Vn:=ml 15 19 0 171 0 6
abbrev qhX:=b Vn Vn
abbrev Vo:=b Vn (b qhX qhX)
abbrev qhY:=t (a Vo Vo) (t Vo (g (Y 25 5 0 (D 5 iA pc5) (U b0)) E9))
abbrev Vp:=A 10 (a Vl Vm) (t Vl qhY)
abbrev qhZ:=b iA xV
abbrev qh0:=A 15 Vp (t (t Vl (t k2 (t k1 (g (d (W iA (W iA (W iA Cr))) b0) (d qhZ qhZ))))) (t Vm qhY))
abbrev qh1:=B 10 vL vL
abbrev qh2:=y EW UX
abbrev k3:=v (E 9 EW (E 6 EX (y EX EX))) (l qh2 qh2)
abbrev qh3:=B 30 k3 qh0
abbrev qh4:=a (n dG (d b6 b6)) L3
abbrev qh5:=ml 2 77 0 77 0 1
abbrev qh6:=d (ml 2 305 0 10 300 0) (a (a vC oU) (a qg6 (d qh5 qh5)))
abbrev qh7:=ml 3 38 0 76 0 1
abbrev qh8:=c b1 (b qh7 qh7)
abbrev qh9:=a qh8 qh8
abbrev qiA:=d TC rL
abbrev qiB:=ml 3 10 0 20 0 1
abbrev qiC:=c aC (b qiB qiB)
abbrev Fa:=a qiC qiC
abbrev qiD:=a Fa Fa
abbrev qiE:=ml 2 18 0 36 0 0
abbrev qiF:=ml 2 39 0 78 0 0
abbrev qiG:=ml 2 78 0 156 0 0
abbrev qiH:=a (a (a TM (d qiE qiE)) (d qiF qiF)) (d qiG qiG)
abbrev vM:=e (ml 2 38 0 0 0 2) b1
abbrev qiI:=a vM vM
abbrev Vq:=n jX nV
abbrev qiJ:=n cG Cx
abbrev Vr:=ml 4 19 0 57 0 1
abbrev qiK:=b Vr (b Vr Vr)
abbrev qiL:=a qiK qiK
abbrev qiM:=b Q2 kU
abbrev qiN:=a qiM qiM
abbrev qiO:=a (w hG pmV) (d qiN qiN)
abbrev Vs:=ml 6 76 0 18 73 0
abbrev qiP:=b (ml 6 18 0 0 0 6) oJ
abbrev qiQ:=n Rw PA
abbrev qiR:=f qiQ qiQ
abbrev qiS:=ml 6 8 0 8 0 5
abbrev qiT:=a fW (g A0 A0)
abbrev qiU:=a (a nE qe9) qiT
abbrev qiV:=a fZ (a bU bU)
abbrev qiW:=d qiV qiV
abbrev qiX:=d qiW qiW
abbrev qiY:=a qiX qiX
abbrev qiZ:=a Gg g3
abbrev Vt:=b (ml 4 19 0 0 19 0) (ml 4 19 0 0 0 4)
abbrev Vu:=f kY (f eQ qgK)
abbrev qi0:=a pRB peO
abbrev qi1:=a qi0 qi0
abbrev Vv:=a (f Vc Vu) qfH
abbrev qi2:=q E4 (r E4 E4)
abbrev qi3:=ml 6 306 0 72 294 0
abbrev Vw:=a b3 dY
abbrev qi4:=a iU eW
abbrev Fb:=a (a b1 (a Vw Vw)) (a b1 (a qi4 eZ))
abbrev qi5:=f Va (f ES (a (a (a Cg Ge) sL) (d UU UU)))
abbrev Fc:=d xV b0
abbrev Vx:=g Fc (e xV Vj)
abbrev qi6:=a k2 (a k1 Vx)
abbrev qi7:=g E9 E9
abbrev Vy:=a k1 qi7
abbrev Vz:=t Vk Vk
abbrev oZ:=A 30 (B 15 Vp Vp) (B 30 (a (a (a (a (g Fc (b Un (b d0 d0))) k1) k2) qi6) (a Vm qi6)) (A 30 (a (a (a (w b0 E8) qi7) Vy) (a k2 Vy)) (A 10 (A 10 Vz Vz) (a Vz Vy))))
abbrev q02:=D 75 (B 35 k3 (E 21 (D 10 (q UT UT) (t (d (h (j Va (j ES (f qh4 qh4))) qg0) (d qh6 qh6)) (h (j (b qh9 qh9) (a (a (j pD2 (O 2 (d nI nI) (L 1 qiA qiA))) (b Fa Fa)) (b qiD qiD))) (y (c qiH qiH) (h (d qiI qiI) (h (d vM vM) (j (a (n cG Vq) QT) (j (d s8 s8) (f qiJ qiJ))))))))) (A 12 (A 6 (a (y (a (d qiL qiL) (a qiO qiO)) (o Vs (f (j qiP qiR) (a (a (b (c xR (m eT iY)) (b qiS qiS)) sW) pKK)))) (d (a qiU qiU) (a qiY qiY))) (y (b (l (a oU (a EL qhI)) (j (a (a (f zP qiZ) Vt) (b (ml 4 38 0 0 38 0) (ml 4 38 0 0 0 4))) (r Vu Vu))) (a (a (b (ml 6 38 0 0 38 0) (ml 6 38 0 0 0 6)) qi1) (c EV (c EV EV)))) (o (a (b Vs Vs) (c EN (c EN EN))) (h vF (h (a (a Bc Bc) qiT) qfB))))) (y (B 6 (q Vv (r Vv Vv)) (h qi2 qi2)) (o qi3 (o qi3 (E 2 (a UN Fb) (f qi5 qi5)))))))) (B 60 k3 oZ)
abbrev VA:=B 60 vL oZ
abbrev qi8:=D 70 oZ VA
abbrev VB:=C 130 (D 70 qh3 VA) qi8
abbrev qi9:=C 245 VB VB
abbrev qjA:=a d0 p8L
abbrev vN:=c qjA qjA
abbrev qjB:=g Vx Vx
abbrev iC:=ml 5 15 0 40 7 0
abbrev VC:=b iC iC
abbrev Fd:=d iC (b VC VC)
abbrev qjC:=d Fd Fd
abbrev qjD:=d wV (b wW wW)
abbrev qjE:=g qjD qjD
abbrev qjF:=b U1 U1
abbrev VD:=x (d qjE qjE) (b (c qjF qjF) (b (ml 10 10 0 0 0 10) (e aC (c sL sL))))
abbrev qjG:=a (d qjC qjC) VD
abbrev VE:=d qjG qjG
abbrev Fe:=ml 9 15 0 45 10 0
abbrev qjH:=d fB fB
abbrev VF:=b Fe (b Fe Fe)
abbrev vO:=e x7 b0
abbrev qjI:=ml 10 10 0 40 0 6
abbrev vP:=d Qt aC
abbrev qjJ:=g vP (b Ui Uj)
abbrev VG:=ml 5 7 0 15 4 0
abbrev qjK:=b VG bW
abbrev qjL:=g (b (l pRV (p TO iD)) VF) (g (n qjK (b lC (b gD gD))) (n Os (w nY (d nY nY))))
abbrev qjM:=L 6 (w (d (B 9 Fe (g Ob (c qjH qjH))) (b VF VF)) (b (e EK vO) (w (n (b tO tO) (x tO CR)) (b (b qjI qjI) qjJ)))) (o qjL qjL)
abbrev qjN:=L 15 qjM qjM
abbrev k4:=a cR cR
abbrev qjO:=B 1 kG kG
abbrev VH:=f Nq Nq
abbrev qjP:=j (G 4 rY (L 2 qjO qjO)) VH
abbrev qjQ:=v kN (E 6 iE qjP)
abbrev Ff:=ml 15 19 0 114 0 9
abbrev VI:=b Ff Ff
abbrev qjR:=b VI VI
abbrev k5:=b Ff qjR
abbrev qjS:=b k5 k5
abbrev k6:=ml 9 15 0 54 9 0
abbrev Fg:=b k6 k6
abbrev qjT:=b Fg Fg
abbrev qjU:=e cE Uw
abbrev qjV:=e cE qjU
abbrev VJ:=b k6 qjT
abbrev qjW:=g (d qjT (b Fg (b k6 (b k6 (m qc0 (m fA (w cE qjV))))))) (d VJ VJ)
abbrev qjX:=b (g qjW qjW) VE
abbrev VK:=x (d (b (C 15 (a Fc Fc) (B 12 (c (l Hq kF) k4) (A 6 qjQ qjQ))) (g k5 k5)) (g qjS qjS)) qjX
abbrev qjY:=f b5 b5
abbrev qjZ:=f wC tT
abbrev qj0:=b (c (c (l qjY qjZ) Xs) p8O) vN
abbrev VL:=b qj0 qjB
abbrev vQ:=ml 3 15 0 24 7 0
abbrev Fh:=d vQ (b vQ vQ)
abbrev VM:=ml 12 30 0 204 13 0
abbrev VN:=b vN (c (a (e lB (c Fh Fh)) (e aP pcR)) (b VM (b VM VM)))
abbrev qj1:=b VL (b VN VN)
abbrev qj2:=L 5 qj1 qj1
abbrev qj3:=ml 4 30 0 60 15 0
abbrev VO:=b qj3 qj3
abbrev qj4:=d VO VO
abbrev qj5:=ml 3 4 0 8 0 1
abbrev qj6:=c xR (m (b qj5 qj5) bV)
abbrev qj7:=g sE aW
abbrev o0:=b f0 f0
abbrev Fi:=d o0 o0
abbrev qj8:=c Fi Fi
abbrev qj9:=c Tu Tu
abbrev qkA:=e (D 5 (c qj4 qj4) (b (h (F 1 qj6 qj6) (G 3 qj7 (g (g pX dD) qj7))) qj8)) (b (b qj9 qj9) (a E8 E8))
abbrev qkB:=m l8 bV
abbrev qkC:=d o8 o8
abbrev qkD:=w c6 (g qkC qkC)
abbrev qkE:=d hK (b hK hK)
abbrev qkF:=d qkE qkE
abbrev qkG:=a p32 (d qkF qkF)
abbrev qkH:=g (g (d r0 (g Vq Vq)) (b (g qkB qkB) (b qkD qkD))) (d qkG qkG)
abbrev qkI:=b qj0 (g qkH qkH)
abbrev qkJ:=B 1 tI tI
abbrev qkK:=L 2 qkJ qkJ
abbrev VP:=ml 5 30 0 105 9 0
abbrev qkL:=b VP VP
abbrev VQ:=d VP (b qkL qkL)
abbrev qkM:=c (Y 30 15 0 (A 8 (D 7 pQW (a (E 7 lQ (H 6 kG (s Dp Dp))) Sq)) (A 4 qkK qkK)) (U VQ)) (d VQ VQ)
abbrev qkN:=g (c Ux Uy) Uz
abbrev qkO:=m nV uF
abbrev qkP:=d qkO qkO
abbrev qkQ:=a (e pN (e pN (m hM Pf))) (g qkP qkP)
abbrev qkR:=a Ul qc4
abbrev qkS:=A 35 (x (b VL VE) qjX) (O 15 (B 15 qkA (b qkM (b vN (g qkN qkN)))) (d (b qkM VN) (b (c qkQ qkQ) (c qkR qkR))))
abbrev qkT:=A 40 (A 15 (L 30 (W qkA qkI) qjN) VK) qkS
abbrev qkU:=W VL qkI
abbrev Fj:=A 170 (A 95 (A 20 (A 15 (L 30 (b (b (b vN vN) qjB) VE) qjN) VK) (A 10 qj2 qj2)) qkT) (A 75 qkT (A 40 (A 15 (L 10 qkU qkU) VK) qkS))
abbrev qkV:=ml 4 38 0 76 0 2
abbrev vR:=c b1 (b qkV qkV)
abbrev qkW:=a iJ p81
abbrev qkX:=f uO qiZ
abbrev qkY:=a (n bF (b II II)) zD
abbrev Fk:=d u3 u3
abbrev qkZ:=a Fk Vf
abbrev qk0:=l (a vR (a qkW qkW)) (c (f (f qkX qkX) (a (f uO qkY) Vf)) (a qkZ qkZ))
abbrev qk1:=f e9 EC
abbrev f6:=g cA pTF
abbrev qk2:=a (c (e qk1 (d f5 f5)) (m qjU (g Je Je))) f6
abbrev qk3:=f qk2 qk2
abbrev qk4:=a f6 f6
abbrev qk5:=h qk4 (h f6 (g (l cR pdH) Dr))
abbrev qk6:=e qaC Fk
abbrev qk7:=m qjV (g fB (c jD jD))
abbrev qk8:=ml 8 38 0 152 0 4
abbrev qk9:=a (a (c qk6 qk7) (g p93 (c aP (c i9 i9)))) (c vR (b qk8 qk8))
abbrev VR:=a b7 a3
abbrev qlA:=a VR aC
abbrev VS:=a qlA Vw
abbrev qlB:=a b6 b6
abbrev qlC:=a qgM Vh
abbrev VT:=d qlC qlC
abbrev VU:=d f0 o0
abbrev VV:=c VU VU
abbrev vS:=b kL uU
abbrev Fl:=l vS (p NG NE)
abbrev qlD:=b (ml 4 30 0 30 0 3) (c n6 n6)
abbrev qlE:=e o0 qlD
abbrev Fm:=c Fi qlE
abbrev VW:=c VU qlE
abbrev Fn:=l VW Fl
abbrev VX:=ml 19 30 0 285 15 0
abbrev VY:=g Fn (b VX (b VX VX))
abbrev Fo:=c qj8 (c Fi (e o0 (e f0 qlD)))
abbrev k7:=g Fn Fo
abbrev Fp:=h k7 k7
abbrev qlF:=c Fl Fm
abbrev VZ:=ml 12 30 0 156 17 0
abbrev qlG:=b VZ (b VZ VZ)
abbrev V0:=c (o (ml 7 30 0 63 21 0) (c kF VO)) qlG
abbrev V1:=s V0 V0
abbrev qlH:=A 6 V1 V1
abbrev Fq:=ml 3 30 0 51 13 0
abbrev qlI:=Z 2 1 0 (c bS y9) (V lP)
abbrev V2:=ml 20 30 0 260 17 0
abbrev V3:=b V2 (b V2 V2)
abbrev V4:=ml 30 40 0 520 0 17
abbrev V5:=b V4 (b V4 V4)
abbrev V6:=ml 18 30 0 234 17 0
abbrev qlJ:=b V6 (b V6 V6)
abbrev V7:=ml 9 30 0 117 17 0
abbrev V8:=b V7 (b V7 V7)
abbrev V9:=ml 6 30 0 78 17 0
abbrev Wa:=l V8 (c (p (d (ml 2 30 0 16 22 0) (a (Z 1 0 0 (U (V l2)) pr4) FK)) (a (o peE wL) s1)) (b V9 (b V9 V9)))
abbrev vT:=s qlJ Wa
abbrev Fr:=ml 30 39 0 507 0 17
abbrev Wb:=b Fr Fr
abbrev Wc:=b Fr Wb
abbrev qlK:=a vT Wc
abbrev qlL:=A 6 (A 12 qlH qlH) (h (a (g (c (p Fq (p Fq (o (ml 4 30 0 24 24 0) (j (a (w e1 lP) nR) (f qlI qlI))))) UE) V3) V5) qlK)
abbrev qlM:=a qk1 eQ
abbrev qlN:=a Vt (c f5 f5)
abbrev qlO:=c (a qlM kZ) (a qlN qlN)
abbrev qlP:=a (a VR (a iL aG)) c5
abbrev Wd:=h (f qlO qlO) (c (j (a qlP cI) (j E6 (j E5 qeN))) (a (a (a vJ c5) cI) ER))
abbrev qlQ:=E 5 (ml 3 305 0 600 105 0) (W (ml 5 305 0 20 301 0) (l (f (a (a (a (f e9 f4) eQ) kY) vC) (f vC (f kY (f eQ (a f4 bY))))) (h (b (ml 3 152 0 0 0 3) (ml 3 152 0 0 152 0)) (h vD (h cI (h c5 (f UJ qeX)))))))
abbrev We:=b yN sW
abbrev qlR:=b z7 oK
abbrev qlS:=a (n puP (n c4 (x uB uB))) We
abbrev qlT:=f qlS qlS
abbrev Wf:=j (a (a (b (s bE (p iG lF)) (b uA (b uA uA))) We) (a (x uB m6) (a qlR qlR))) qlT
abbrev qlU:=b c4 c4
abbrev qlV:=x qlU qlU
abbrev qlW:=A 10 (t Wf Wf) (t Wf (h qlT (h (n uB (a qlV qlV)) (a (H 3 m6 (b Sa QJ)) We))))
abbrev qlX:=D 20 qlQ qlW
abbrev Wg:=b k6 Fg
abbrev Wh:=b Ff VI
abbrev Wi:=e bP t5
abbrev Wj:=ml 11 15 0 66 9 0
abbrev qlY:=g (m (g Wi Wi) (c BO BO)) (b Wj (b Wj Wj))
abbrev qlZ:=a qlY qlY
abbrev Wk:=ml 7 19 0 76 0 3
abbrev Wl:=b Wk (b Wk Wk)
abbrev Wm:=a Wl Wl
abbrev Wn:=ml 3 19 0 19 0 2
abbrev ql0:=a oB oB
abbrev Fs:=a hJ ql0
abbrev ql1:=a (d Wn (b Wn Wn)) Fs
abbrev Wo:=a nN (a dL dL)
abbrev ql2:=a Fs Wo
abbrev ql3:=a (a ql1 ql1) (a ql2 (a Wo Wo))
abbrev ql4:=a qaE eW
abbrev ql5:=f ql4 ql4
abbrev ql6:=a VR eW
abbrev ql7:=a ql6 c5
abbrev ql8:=e iM T0
abbrev Wp:=ml 5 9 0 30 3 0
abbrev ql9:=m t0 (e fB (b Wp (b Wp Wp)))
abbrev Wq:=c (a ql8 ql9) qlG
abbrev qmA:=A 9 (l (a (a (a (s Wg (c (p (ml 3 15 0 27 6 0) pDF) (b s2 yX))) Wh) (a Wh Wh)) (a qlZ qlZ)) (l (a (a (a (a pFH Qu) Wl) Wm) (a Wm Wm)) (p ql3 (d (f (j cI ql5) (a ql7 cI)) ql3)))) (h (h vT vT) (h (g Wq Wq) (s Wq Wa)))
abbrev qmB:=ml 15 38 0 228 0 9
abbrev Wr:=b qmB qmB
abbrev qmC:=ml 8 38 0 114 0 5
abbrev qmD:=c Wr (c vR (b qmC qmC))
abbrev qmE:=a (c (d rT rU) pN9) (g Ga Ga)
abbrev qmF:=b (ml 3 19 0 9 16 0) vJ
abbrev qmG:=T 0 m4 ql0
abbrev Ws:=ml 9 15 0 72 7 0
abbrev qmH:=b Ws (b Ws Ws)
abbrev qmI:=ml 8 10 0 10 0 7
abbrev qmJ:=g qmH (b (ml 10 15 0 45 0 7) (g oM (b qmI qmI)))
abbrev qmK:=e cV m7
abbrev qmL:=a (n Bm (b C6 d8)) (a qmK qmK)
abbrev qmM:=n DP SQ
abbrev qmN:=e UZ UW
abbrev qmO:=d qmN qmN
abbrev qmP:=c (e qlP (a qmL qmL)) (a (a qmM qmM) (c qmO qmO))
abbrev qmQ:=W (a qmD qmD) (q (a (l (a qmE qmE) (p (a qmF qmF) (d (f (j Bk UJ) ql6) (a qmG qmG)))) (a qmJ qmJ)) (f qmP qmP))
abbrev qmR:=ml 4 30 0 20 25 0
abbrev qmS:=z (d kL (b uU uU)) (D 5 kL (D 5 qmR (W qmR (j (j (n kG hG) VH) (j BN VH)))))
abbrev qmT:=b (c (e e4 (a oR oR)) u2) Fo
abbrev qmU:=g (z (b (c o0 (c oT oT)) VW) qmS) qmT
abbrev Wt:=e aO xG
abbrev qmV:=a Wt Wt
abbrev qmW:=g cA (c oR oR)
abbrev Ft:=a m4 vG
abbrev qmX:=S 0 jO jO
abbrev qmY:=d (a Ft (a qmX qmX)) (a (b (ml 3 19 0 3 18 0) E5) (a vP vP))
abbrev qmZ:=a vJ eZ
abbrev Wu:=ml 21 30 0 273 17 0
abbrev qm0:=a (g (g (g T0 (c d7 ql8)) (g ql9 qmH)) (b Wu (b Wu Wu))) Wc
abbrev Wv:=A 9 qm0 (A 6 vT (s V0 Wa))
abbrev qm1:=h k7 VY
abbrev qm2:=s Fn (l (c vS vS) Fl)
abbrev qm3:=B 9 Wv Wv
abbrev Ww:=c k4 k4
abbrev Wx:=ml 30 75 0 975 0 17
abbrev Wy:=A 9 (b Wx (b Wx Wx)) (a (F 9 qlJ (B 9 (ml 21 30 0 189 21 0) (l (h xY xY) (c (l BG kF) p92)))) Wc)
abbrev qm4:=B 9 Wy Wy
abbrev q1K:=A 150 (B 120 (B 60 (B 30 (z (t (j qk0 qk3) (h qk3 qk5)) (h (f qk9 qk9) (c (c (j (a VS (a (a fL fL) (a rE dY))) (f VS (a qlA (a qlB qlB)))) VT) (c VT VT)))) (A 15 (A 6 (h (s (l (c (d f0 NG) VV) Fl) (c (c NE VV) Fm)) VY) Fp) (A 9 Fp (A 6 k7 (s Fn qlF))))) (B 30 qlL qlL)) (B 30 (C 50 (C 25 (D 10 Wd (W Wd qlQ)) qlX) (C 25 (D 20 Wd qlW) qlX)) (B 15 qmA qmA))) (A 75 (B 36 (B 24 (A 10 qmQ (t qmU (b (g (z qmV (z k4 p94)) (g qmW qmW)) (c (c qmY (e (d (ml 3 39 0 39 0 2) qmZ) qmY)) (b (ml 15 39 0 234 0 9) (c (d (a qaI qhV) oX) (e oX (e oX (e oX (e oX qmZ)))))))))) (B 15 Wv (A 9 qm1 (A 6 k7 qm2)))) (B 18 qm3 qm3)) (B 36 (B 24 (A 10 qmQ (t qmU (F 5 qmT (c qmS (b Ww Fm))))) (B 15 Wy (A 9 qm1 (A 6 VY qm2)))) (B 18 qm4 qm4)))
abbrev qm5:=C 705 (D 330 Fj Fj) (D 375 Fj q1K)
abbrev qm6:=a lJ p2R
abbrev Wz:=a qlM oY
abbrev WA:=a (a bB dR) aC
abbrev qm7:=ml 6 19 0 57 0 3
abbrev qm8:=a (c WA WA) (b qm7 qm7)
abbrev qm9:=ml 6 11 0 33 0 3
abbrev qnA:=a (g p0 p0) (b qm9 qm9)
abbrev qnB:=e Wz (a qm8 (a qnA qnA))
abbrev qnC:=q (a (a (a (w q1 D2) (b Pr Pr)) (b qm6 qm6)) (b vR vR)) (B 1 qnB qnB)
abbrev qnD:=a (a bW p2H) NY
abbrev qnE:=e (f Wz Wz) (a (a qnD qnD) (a (e qgT vM) (a UK UK)))
abbrev WB:=b tP tP
abbrev qnF:=b WB WB
abbrev qnG:=ml 8 10 0 30 0 5
abbrev qnH:=b qnG qnG
abbrev WC:=a (g (g jY jY) qnF) (b qnH qnH)
abbrev qnI:=a (n cG h4) (d pzH pzI)
abbrev qnJ:=j (a WC WC) (j WC (u qnI qnI))
abbrev qnK:=a (a f5 eQ) oY
abbrev qnL:=ml 5 38 0 76 0 3
abbrev WD:=b qnL qnL
abbrev qnM:=a dA e9
abbrev qnN:=ml 5 20 0 40 0 3
abbrev qnO:=ml 5 8 0 20 4 0
abbrev qnP:=a (m (b (e e5 (b qnO qnO)) (g qD aW)) (d (d pWC QS) (a DG (d dI dI)))) (d (d (d EQ EQ) (a s8 s8)) (a (a (d l3 IH) (d g3 g3)) (d H1 H1)))
abbrev WE:=f oY qeF
abbrev qnQ:=r WE WE
abbrev qnR:=ml 5 19 0 38 0 3
abbrev qnS:=b qnR qnR
abbrev qnT:=ml 4 20 0 20 0 3
abbrev qnU:=b qnT qnT
abbrev qnV:=a WA eZ
abbrev qnW:=e WE (a qm8 (c qnV qnV))
abbrev qnX:=A 4 (q (E 1 (c qnK qnK) (a (b (a (a (m pnF nS) uS) (a B3 RK)) WD) (a (d (c qnM qnM) (a mZ mZ)) (b (b qnN qnN) (a uS uS))))) (f qnP qnP)) (q (e qnQ (a (b WD WD) (a (b qnS qnS) (e (ml 4 20 0 20 15 0) (d qnU qnU))))) (B 1 qnW qnW))
abbrev qnY:=q qmV (q k4 (c Nf oT))
abbrev qnZ:=ml 14 19 0 133 0 7
abbrev qn0:=c E7 E7
abbrev qn1:=a a1 aD
abbrev qn2:=d qn1 qn1
abbrev qn3:=c qn2 qn2
abbrev qn4:=ml 3 16 0 24 8 0
abbrev vU:=q (a (c qk6 (c Fk Fk)) (b qnZ qnZ)) (j (c qn0 qn0) (F 2 (g qn3 qn3) (q (a yD yD) (c (u HD HD) (b qn4 qn4)))))
abbrev qn5:=h qk0 qk5
abbrev qn6:=A 6 vT V1
abbrev qn7:=m aP GD
abbrev qn8:=g qn7 qn7
abbrev qn9:=a oW UP
abbrev WF:=d qn9 qn9
abbrev WG:=c (c (j VS (j Vb qbH)) WF) (c WF WF)
abbrev qoA:=g (c (d Al aO) cA) yA
abbrev qoB:=h (j qk4 (f qoA qoA)) WG
abbrev WH:=g f6 f6
abbrev qoC:=a kZ UP
abbrev qoD:=ml 6 38 0 114 0 3
abbrev qoE:=g fB zQ
abbrev qoF:=c (e qe5 (d qoC qoC)) (a (c b1 (b qoD qoD)) (a qk7 (a qoE qoE)))
abbrev qoG:=j (a (g (c (c (e BH oT) k4) Ww) WH) (g WH WH)) (r qoF qoF)
abbrev eR:=ml 5 30 0 85 13 0
abbrev WI:=j (h kT (n (Z 0 0 3 (U (V (U cP))) Dp) aY)) (d (j c7 XL) (d gP j1))
abbrev qoH:=D 5 eR (W eR WI)
abbrev qoI:=E 5 eR (E 5 eR (E 5 eR qoH))
abbrev qoJ:=E 5 eR qoI
abbrev WJ:=b eR eR
abbrev qoK:=b eR WJ
abbrev qoL:=d qoK qoK
abbrev qoM:=F 5 (z qoJ qoJ) (c qoI (c qoL qoL))
abbrev qoN:=a (z bL TF) jB
abbrev qoO:=d eR (b WJ WJ)
abbrev Fu:=c qoO qoO
abbrev Fv:=c Fu Fu
abbrev WK:=ml 30 79 0 1027 0 17
abbrev qoP:=b WK WK
abbrev WL:=A 6 Fp (h k7 (s Fo qlF))
abbrev qoQ:=d gQ (b eX eX)
abbrev qoR:=D 5 dX (W dX (h (L 1 qoQ qoQ) (o (ml 5 9 0 27 0 2) pE4)))
abbrev qoS:=a (F 5 VJ (c qoR (d iF (b iF x7)))) k5
abbrev vV:=c b0 b0
abbrev WM:=ml 15 21 0 126 0 9
abbrev qoT:=b WM WM
abbrev qoU:=g vO (e dX vV)
abbrev qoV:=g vV vV
abbrev qoW:=g vO (e x7 vO)
abbrev WN:=ml 15 19 0 95 0 10
abbrev qoX:=B 1 rX rX
abbrev qoY:=W iC (t kT (m (H 4 rX (L 2 qoX qoX)) aY))
abbrev qoZ:=D 5 iC qoY
abbrev qo0:=b iC VC
abbrev qo1:=d qo0 qo0
abbrev k8:=ml 5 9 0 20 5 0
abbrev WO:=c Fd Fd
abbrev qo2:=g (g (e Ay (Z 20 0 0 (U (V (U (b Ds Ds)))) Q6)) (w k8 (e k8 (e k8 (e k8 (d k8 (b k8 (b k8 SS)))))))) WO
abbrev Fw:=ml 15 19 0 133 0 8
abbrev WP:=b Fw Fw
abbrev vW:=b Fw (b WP WP)
abbrev qo3:=a vW vW
abbrev qo4:=a (a (g (E 5 iC (E 5 iC qoZ)) (c qo1 qo1)) qo2) qo3
abbrev qo5:=w mU (X 20 0 0 (V oH) uE)
abbrev qo6:=d VG (b VG qjK)
abbrev qo7:=ml 3 5 0 12 1 0
abbrev qo8:=C 20 (A 10 (t (a qoS (a k5 k5)) (a (a (g (E 5 dX (E 5 dX qoR)) vV) (b WM (b qoT qoT))) (a qoU qoU))) (t (a qoS (a (g vO vV) qoV)) (t (a qoW qoW) (a (b (g (z lT TF) Dr) (b WN (b WN WN))) qoV)))) (A 10 (t qo4 qo4) (t (a (a (g (E 5 (a (d MO Wi) qo5) qoZ) WO) vW) (a qo2 vW)) (t qo3 (t vW (g (F 5 (g qo6 qo6) (g (D 5 vB (H 2 (p eX (o Ao pFP)) (B 1 (e i6 (b qo7 qo7)) tI))) (d vB (d No pV5)))) WO)))))
abbrev qo9:=z WI WI
abbrev qpA:=ml 5 30 0 120 6 0
abbrev qpB:=ml 8 10 0 50 0 3
abbrev qpC:=b DH DH
abbrev qpD:=d (W (g oM (b qpB qpB)) (l (a (n yU iP) (d pM pM)) (h H8 (o (ml 6 8 0 30 3 0) pp5)))) (g (d DH (d (ml 5 10 0 35 3 0) pE5)) (d qpC qpC))
abbrev Fx:=ml 19 30 0 247 17 0
abbrev WQ:=b Fx Fx
abbrev qpE:=b WQ WQ
abbrev Fy:=b Fx qpE
abbrev qpF:=g Fy Fy
abbrev qpG:=m pS7 (e a6 (e a6 F2))
abbrev qpH:=b k6 (b Wg Wg)
abbrev Fz:=ml 9 15 0 63 8 0
abbrev WR:=b Fz Fz
abbrev WS:=ml 13 15 0 78 9 0
abbrev qpI:=b WS WS
abbrev qpJ:=ml 10 26 0 0 26 0
abbrev qpK:=ml 10 26 0 0 0 10
abbrev WT:=ml 8 13 0 39 0 5
abbrev qpL:=b WT WT
abbrev qpM:=b WT (b qpL qpL)
abbrev qpN:=a qpM qpM
abbrev qpO:=t (a (b (b (ml 15 18 0 108 0 9) (g qpG qpG)) (g qpH qpH)) (g VD VD)) (m (b (e qoY (b Fz (b WR WR))) (b WS (b qpI qpI))) (d (b qpJ (b qpK (b qpJ (b qpK (e aB s4))))) (d qpN qpN)))
abbrev qpP:=A 10 (a (g (E 10 (B 25 (ml 10 30 0 170 13 0) (B 15 qo9 (B 10 (c (p qjY t1) (b qpA qpA)) qo9))) (t qpD qpD)) (b Fy Fy)) (b qpF qpF)) (z qpO qpO)
abbrev WU:=A 90 (B 40 qo8 qo8) (A 45 qpP qpP)
abbrev qpQ:=D 360 Fj (B 215 (A 72 (B 45 (A 14 (C 8 (h qnC qnC) (C 4 (B 2 qnE qnE) (j qnJ qnJ))) (C 7 qnX qnX)) (B 21 (A 12 (A 6 (h (F 1 qnY (c (c (d BH e4) (b Hn Hn)) Ww)) vU) (h vU vU)) (v qn5 qn5)) (A 12 (a qn6 qm0) (h qn6 qlK)))) (B 45 (B 6 (A 10 (A 6 (j vU (F 2 qn8 qnY)) (l WG WG)) (z qoB qoB)) (h qoG qoG)) (t (A 10 (A 15 qoM qoM) (a (g (c (B 10 pAS (W qoN qoN)) Fu) Fv) (g Fv Fv))) (a (a (g (c qoH Fu) Fv) (b Fr (b Wb Wb))) (b WK (b qoP qoP)))))) (B 170 (A 24 (A 12 (h Fp (a k7 (g (c VW Fm) Fo))) WL) (A 12 WL WL)) WU))
abbrev WV:=B 170 WU WU
abbrev qpR:=ml 3 30 0 39 17 0
abbrev qpS:=b qpR qpR
abbrev qpT:=d qpS qpS
abbrev qpU:=ml 3 30 0 18 24 0
abbrev qpV:=n cG (Z 10 0 0 (U (V (U jX))) (V (U jX)))
abbrev qpW:=F 2 (g GZ GZ) (F 2 qnF (F 1 qpV qpV))
abbrev qpX:=a b8 qcZ
abbrev qpY:=e (f d1 (Z 1 1 0 Hy (V bJ))) (b qpX qpX)
abbrev qpZ:=ml 11 30 0 143 17 0
abbrev qp0:=b qpZ qpZ
abbrev qp1:=c (f qpY qpY) (b qp0 qp0)
abbrev WW:=F 2 qp1 qp1
abbrev WX:=A 8 (A 4 (g (C 4 (p qpT (d (y qpU (o qpU qjZ)) qpT)) (j qpW qpW)) qpE) WW) (A 4 WW WW)
abbrev o1:=ml 6 30 0 102 13 0
abbrev WY:=ml 2 30 0 12 24 0
abbrev qp2:=o o1 (o o1 (o o1 (p WY (p WY (p WY t1)))))
abbrev WZ:=ml 30 38 0 494 0 17
abbrev qp3:=b WZ (b WZ WZ)
abbrev qp4:=b qp3 qp3
abbrev qp5:=b Fx WQ
abbrev W0:=b qp5 qp5
abbrev qp6:=b s2 (b s2 s2)
abbrev qp7:=c qp6 qp6
abbrev qp8:=m dB lK
abbrev qp9:=g Rf Rf
abbrev qqA:=s (b qp8 qp8) (d (G 3 nG (o r9 (X 3 0 3 r9 (V Sa)))) (b qp9 qp9))
abbrev qqB:=A 21 (a (g (c (y o1 qp2) UF) (b V3 V3)) (b V5 V5)) (A 21 qp4 (F 21 W0 (v (b (E 15 P5 (E 15 P5 (A 9 (c qjP B9) (G 9 r0 (E 9 hI Ob))))) (a qp7 qp7)) (h qqA qqA))))
abbrev qqC:=e e6 GB
abbrev qqD:=a qqC qqC
abbrev qqE:=b (c p60 (d (ml 2 30 0 6 27 0) h1)) VV
abbrev vX:=b e6 GA
abbrev qqF:=l qqD (d qqE (a vX vX))
abbrev W1:=s qqF qqF
abbrev W2:=b f6 (b f6 f6)
abbrev qqG:=a (g (d (b M3 cA) vX) (d vX vX)) W2
abbrev FA:=ml 15 77 0 462 0 9
abbrev qqH:=ml 4 38 0 108 11 0
abbrev qqI:=a dA hX
abbrev qqJ:=c (f (e tQ pDB) (a (e jW a7) kU)) (c qqI qqI)
abbrev qqK:=a Bm Bm
abbrev qqL:=a k0 qgN
abbrev qqM:=f (a jD (a iO AS)) (a (a pBU e0) qhP)
abbrev qqN:=A 6 (h qqG qqG) (B 6 (b FA (b FA FA)) (B 6 FA (h (q (c (a TK qi4) (b qqH qqH)) (f qqJ qqJ)) (q (c (a (f f7 (e Ug Ek)) (a qqK qqK)) (c qqL qqL)) (r qqM qqM)))))
abbrev W3:=a E2 cI
abbrev qqO:=S 0 m4 vG
abbrev qqP:=d W3 W3
abbrev W4:=c (p W3 (d (f ql5 ql7) (a (a qqO Ft) (a Ft Ft)))) (c qqP qqP)
abbrev qqQ:=o W4 W4
abbrev W5:=b Fz WR
abbrev W6:=b W5 W5
abbrev qqR:=d Fh Fh
abbrev qqS:=b p7X k4
abbrev qqT:=l (a W6 W6) (d (b (p (a TO x5) (f (u e2 e2) (f jL pKH))) (a qqR qqR)) (d qqS qqS))
abbrev qqU:=n i2 (x t9 t9)
abbrev qqV:=ml 7 14 0 56 0 3
abbrev qqW:=c (a qqU sD) (m qo5 (e (a (c gO gO) zP) (b (b qqV qqV) (a SE SE))))
abbrev qqX:=g qqW qqW
abbrev qqY:=b Td Dr
abbrev FB:=g W5 qqY
abbrev W7:=ml 7 15 0 49 8 0
abbrev W8:=b W7 (b W7 W7)
abbrev qqZ:=c (h dB wY) W8
abbrev W9:=ml 5 9 0 15 6 0
abbrev qq0:=h W4 (h (a FB FB) (h FB (g qqZ (g (d vP vP) (g Sb (b W9 (b W9 W9)))))))
abbrev qq1:=v qq0 qq0
abbrev qq2:=j (a (a TK c5) cI) (j E6 qeO)
abbrev Xa:=c qq2 (a (a (a (a eE eW) (b (ml 3 20 0 0 0 3) (ml 3 20 0 0 20 0))) (b (ml 3 40 0 0 0 3) (ml 3 40 0 0 40 0))) ER)
abbrev Xb:=D 6 (e Fb (d Fb Fb)) (o Xa Xa)
abbrev qq3:=D 6 Xb Xb
abbrev qq4:=n cX (g jN jN)
abbrev qq5:=d Kt Kt
abbrev qq6:=a Jm Jm
abbrev qq7:=b (w hK (e hK (w eE (c m7 m7)))) (c qq6 qq6)
abbrev Xc:=ml 5 11 0 11 0 4
abbrev qq8:=b Xc (b Xc Xc)
abbrev qq9:=a qq8 qq8
abbrev qrA:=d (d (j (a (n Rw Pz) qq4) qiR) (a qiP (a (e pgZ (S 0 qq5 qq5)) qq4))) (a (a qq7 qq7) (d (e iN (d iN iN)) (d qq9 qq9)))
abbrev qrB:=l qrA qrA
abbrev Xd:=a qaB eQ
abbrev qrC:=a Ar Ar
abbrev qrD:=a (n cZ qqU) (d qrC qrC)
abbrev qrE:=x oK pfE
abbrev Xe:=g qrE qrE
abbrev qrF:=d (d (b (q Xd (r Xd Xd)) qi1) (a qrD qrD)) (a (n p5P Xe) (a Xe Xe))
abbrev qrG:=n cZ pG5
abbrev qrH:=a tJ tJ
abbrev qrI:=d fW (d qrH qrH)
abbrev qrJ:=e Bk (d m4 m4)
abbrev qrK:=b qrJ qrJ
abbrev qrL:=b tP WB
abbrev qrM:=d qrL qrL
abbrev qrN:=x oB oB
abbrev qrO:=w (e b2 eF) (x qrN qrN)
abbrev qrP:=ml 5 10 0 40 0 1
abbrev qrQ:=d Rv (a jN pmB)
abbrev qrR:=e (n y4 (c aC (b qrP qrP))) (d qrQ qrQ)
abbrev qrS:=F 1 qrR qrR
abbrev qrT:=b Xa (c vK (c vK vK))
abbrev qrU:=v Xb (y qrT qrT)
abbrev qrV:=B 12 qrU qrU
abbrev Xf:=ml 5 30 0 65 17 0
abbrev qrW:=b Xf (b Xf Xf)
abbrev qrX:=s Wt xY
abbrev qrY:=b Wr Wr
abbrev qrZ:=e Fq (e Fq (b (ml 3 30 0 9 27 0) (a wO aR)))
abbrev qr0:=c vH vH
abbrev qr1:=a qeM ER
abbrev qr2:=d qr1 qr1
abbrev qr3:=a Fs Fs
abbrev qr4:=a (a qr3 qr3) (a ql2 (a qqO (a vG vG)))
abbrev qr5:=p qr4 (d qq2 qr4)
abbrev qr6:=v (d (o (ml 6 153 0 54 144 0) (l vK (j (a (a (f zP qkY) Vt) (a qr0 qr0)) qnQ))) (d qr2 qr2)) (o qr5 qr5)
abbrev qr7:=ml 9 15 0 81 6 0
abbrev qr8:=b (s (b qr7 qr7) (l pbG v3)) qjR
abbrev qr9:=b W8 W8
abbrev qsA:=g p1S qjJ
abbrev qsB:=b qsA qsA
abbrev qsC:=e vQ (e vQ peF)
abbrev qsD:=b Fw WP
abbrev Xg:=a (s W6 (d (o xT (o xT (h pK6 pEU))) (d qsC qsC))) (b qsD qsD)
abbrev qsE:=h FB (g qqZ qqY)
abbrev qsF:=A 6 Xg (o qsE qsE)
abbrev qsG:=A 18 (A 6 (h (o qr8 qr8) (x (b (s (e pr3 (g AD AD)) (c (f (F 1 dV dV) zR) pO0)) (d qr9 qr9)) (d qsB qsB))) (o Xg Xg)) (B 9 qsF qsF)
abbrev q1Y:=A 195 (B 90 (A 48 (B 38 WX (B 19 WX WX)) (B 24 qqB qqB)) (B 45 (A 24 (A 9 (A 6 W1 W1) (h W1 (g (l qqD (y (d vS vS) qqE)) (g W2 W2)))) (C 12 qqN qqN)) (A 24 (A 9 (v qqQ qqQ) (h (s qqT qqT) (b vU (g qqX qqX)))) (B 12 qq1 qq1)))) (A 96 (D 48 (B 27 (C 12 qq3 qq3) (A 15 (A 6 qrB qrB) (A 9 (l qrF qrF) (F 4 (F 2 (g (b (e (y J5 (o J5 (a r1 bX))) Sz) (g qrG qrG)) (x qrI qrI)) (F 2 (x qrK qrK) (D 2 (g qrM qrM) (F 1 qrO qrO)))) (F 2 qrS qrS))))) (D 24 qrV qrV)) (B 66 (B 18 (h (A 6 (g (l (b V8 V8) (d (o o1 (o o1 pK7)) (d qrW qrW))) W0) (b (F 6 qn8 (s qrX qrX)) (c qrY qrY))) (h qp4 (s W0 (c (d qp2 (d qrZ qrZ)) UF)))) (C 9 qr6 qr6)) (C 33 qsG qsG)))
lemma q11:Aug 59 611 667 18011 0 0 0:=F 9019 (F 4569 (C 2451 (C 986 p97 p97) (C 1576 (A 450 (A 200 qaM (L 75 (B 75 (B 25 qaP qaP) u5) qaQ)) (A 225 qaM (L 75 qaL qaQ))) (D 788 qbL qbL))) (F 2133 (F 1467 (F 408 (D 306 qbP (A 154 (L 76 Ua Ua) (L 78 Ua (D 39 u0 u0)))) qb1) (F 657 (D 432 qcU qdE) (D 279 qcU UH))) (F 816 (F 711 (D 279 (A 171 (B 76 (F 40 qdU qdU) (F 38 qdY qdY)) (B 35 (B 68 qd3 qd3) (g (D 21 (B 7 qd6 qd6) qcS) Ue))) UH) (D 279 qdE UH)) (F 408 qb1 (D 204 qd9 qd9))))) (B 5520 (B 1925 (C 790 (B 392 qfR qfR) (C 392 (B 199 qfT qfT) (B 200 (B 116 (C 38 qgF qgF) qg5) (B 116 (B 84 (ml 84 611 0 2436 582 0) (C 42 qhA qhA)) qg5)))) (C 960 (C 490 (C 245 (C 125 (D 65 (B 30 vL qh0) (B 45 qh1 qh3)) q02) VB) qi9) (C 490 (C 250 (C 115 (D 45 oZ (B 25 qh1 (B 25 (ml 15 611 0 5250 261 0) (B 15 vL k3)))) (D 70 (B 30 k3 (B 15 k3 k3)) VA)) (C 130 (D 60 oZ oZ) qi8)) qi9))) (C 2775 (C 1380 qm5 (C 690 qpQ qpQ)) (C 1410 qm5 (C 730 (D 340 WV WV) (D 390 WV q1Y)))))

end Window59.Trees

namespace Window59

theorem span_58_482 : CriticalTensor.Spans 58 482 537 13965 := CriticalAugmented.zero_iff_spans.mp Trees.q1Z
theorem span_59_420 : CriticalTensor.Spans 59 420 476 12377 := CriticalAugmented.zero_iff_spans.mp Trees.q10
theorem span_59_611 : CriticalTensor.Spans 59 611 667 18011 := CriticalAugmented.zero_iff_spans.mp Trees.q11

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (58,482,537,13965),
  (59,420,476,12377),
  (59,611,667,18011)]

theorem count : cases.length = 3 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_58_482,
      span_59_420,
      span_59_611,by simp⟩
  exact all _ mem

end Window59

/- # Three constant-deficit intervals through first side 59

The intervals end at the next change of deficit. Further widths
are supplied separately by lower-dimensional growth theorems
and an integral panel on the odd tail of row 59.
-/

namespace Window59Rows

open CriticalTensor
open CriticalTensor.RectTail (rank)

private theorem extend {a u b d : ℕ} (ha : 6≤a) (hu : a≤u)
    (low : u≤b) (parity : u%2=b%2) (hd : 3≤d)
    (start : a*u-2*rank a u (a-3)=d) (target : a*b-2*rank a b (a-3)=d)
    (seed : Spans a u (u+(a-3)) (rank a u (a-3))) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  let t:=(b-u)/2
  have eq : u+2*t=b := by dsimp [t];omega
  have area : a*u+2*(a*t)=a*b := by rw [←eq];ring
  have price : rank a u (a-3)+a*t=rank a b (a-3) := by omega
  have res := Gap.grow (a:=a) (b:=u) (by omega) hu seed t
  rwa [eq,price] at res

theorem row58_482 {b : ℕ} (low : 482≤b) (hi : b<1554) (par : b%2=0) :
    Spans 58 b (b+(58-3)) (rank 58 b (58-3)) := by
  have level : 58*b-2*rank 58 b (58-3)=26 := by
    apply (DeficitCensus.criterion (by decide : 3≤26) (by decide) (by omega : 58≤b)).mpr
    omega
  exact extend (u:=482) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window59.span_58_482

theorem row59_420 {b : ℕ} (low : 420≤b) (hi : b<1056) (par : b%2=0) :
    Spans 59 b (b+(59-3)) (rank 59 b (59-3)) := by
  have level : 59*b-2*rank 59 b (59-3)=26 := by
    apply (DeficitCensus.criterion (by decide : 3≤26) (by decide) (by omega : 59≤b)).mpr
    omega
  exact extend (u:=420) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window59.span_59_420

theorem row59_611 {b : ℕ} (low : 611≤b) (hi : b<3277) (par : b%2=1) :
    Spans 59 b (b+(59-3)) (rank 59 b (59-3)) := by
  have level : 59*b-2*rank 59 b (59-3)=27 := by
    apply (DeficitCensus.criterion (by decide : 3≤27) (by decide) (by omega : 59≤b)).mpr
    omega
  exact extend (u:=611) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window59.span_59_611

theorem intervals (a b : ℕ)
    (hit : (a=58 ∧ 482≤b ∧ b<1554 ∧ b%2=0) ∨ (a=59 ∧ 420≤b ∧ b<1056 ∧ b%2=0) ∨
      (a=59 ∧ 611≤b ∧ b<3277 ∧ b%2=1)) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases hit with ⟨rfl,l,h,p⟩|⟨rfl,l,h,p⟩|⟨rfl,l,h,p⟩
  · exact row58_482 l h p
  · exact row59_420 l h p
  exact row59_611 l h p

end Window59Rows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R2.H1 := by
  exact Window59Rows.intervals
