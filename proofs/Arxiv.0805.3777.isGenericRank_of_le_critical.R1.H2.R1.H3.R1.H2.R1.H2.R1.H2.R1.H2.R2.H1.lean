import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R2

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

/- # Base of the two-slice transfer
The split wrappers are the masked augmented-tangent rules from ExtendedSeeds.
Every leaf is a matrix calculation or the 2 × 2 × 3 partial witness.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b a c r y x z :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug a c b r x z y :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} (e x y z : ℕ) (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    M a b (c+d) (r+s) (m+u) (n+v) k e x y z := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf h

private theorem Q {a c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) h)

private theorem R {a b r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) h))

private theorem step0 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private theorem step1 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private theorem step2 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U step0) (U step1)
private theorem step3 : Aug 2 2 4 2 0 2 0 := Z 0 1 1 step2 step2
theorem pairFour : Aug 2 2 4 2 2 0 0 := (U step3)
private theorem step4 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private theorem step5 : Aug 2 2 2 0 0 2 2 := X 0 0 0 step4 (V step4)
theorem pairEmpty : Aug 2 2 2 0 0 2 2 := step5
private theorem step6 : M 2 1 3 0 0 3 0 0 0 0 0 := Q (by decide)
private theorem step7 : M 2 2 1 0 0 1 1 0 0 1 0 := R (by decide)
private theorem step8 : M 1 2 2 1 0 0 0 0 0 1 1 := P (by decide)
private theorem step9 : M 1 2 2 0 1 1 0 0 1 1 1 := P (by decide)
private theorem step10 : M 2 2 2 1 0 1 0 0 0 1 1 := I 0 1 0 step8 step9
private theorem step11 : M 2 2 3 1 0 2 0 0 0 1 0 := K 0 0 1 step7 step10
private theorem step12 : M 2 3 3 1 0 2 0 0 0 0 0 := J 2 0 1 step6 step11
private theorem step13 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
private theorem step14 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V step13) step13
private theorem step15 : M 2 3 6 1 6 3 0 0 0 0 0 := K 0 1 0 step12 (N 0 0 0 3 step14)
private theorem step16 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private theorem step17 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U step1)) step2
private theorem step18 : Aug 2 3 3 2 0 1 1 := Y 1 1 1 (U step16) step17
private theorem step19 : Aug 2 2 3 0 3 3 0 := two_two_three
private theorem step20 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U step16)) (V step19)
private theorem step21 : Aug 2 3 6 3 3 1 0 := Z 0 2 1 step18 step20
private theorem step22 : M 2 6 6 4 9 0 0 0 0 0 0 := J 0 1 3 step15 (N 0 0 3 0 step21)
theorem base : Masked.Aug Masked.secondMask 2 6 6 4 9 0 0 := by
  have same : region 0 0 0 0=Masked.secondMask := by funext i j k; simp [region]
  rw [←same]
  exact step22

end CriticalTensor.GapTransfers

/- # A uniform half of the coupled split at surplus one

A two-slice panel is two equations short of its dimension count.
The two crossing equations of the coupled split give exactly this
panel's missing tests. The construction below proves the resulting
restricted interpolation for every d, x and y in the divisor branch.
It leaves only a complementary masked interpolation problem. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

private theorem bars {d : ℕ} (h : 1≤d) : Aug 2 2 (2*d) 0 0 (2*d) 2 := by
  induction d,h using Nat.le_induction with
  | base => exact pairEmpty
  | succ d _ old =>
    have add := split_third (γ:=2) (r₁:=0) (r₂:=0) old pairEmpty
    simpa only [Nat.mul_succ] using add

private theorem side {d : ℕ} (h : 1≤d) : Aug 2 (2*d+2) 2 0 2 2 (2*d) := by
  have endcap : Aug 2 2 2 0 2 2 0 := swap_last_two (swap_first_second pairEmpty)
  have out := split_second (β:=2) (r₁:=0) (r₂:=0) (swap_last_two (bars h)) endcap
  simpa only [Nat.zero_add,Nat.add_zero] using out

private theorem endcap {d : ℕ} (h : 1≤d) : Aug 2 2 (2*d+4) 2 2 (2*d) 0 := by
  have out := split_third (γ:=0) (r₁:=0) (r₂:=2) (bars h) pairFour
  simpa only [Nat.zero_add,Nat.add_zero] using out

/-- Both transverse dimensions increase by two per step. Only four
additional exterior samples are needed. -/
theorem core {d : ℕ} (hd : 2≤d) :
    Masked.Aug Masked.secondMask 2 (2*d+2) (2*d+2) (2*d) (4*d+1) 0 0 := by
  induction d,hd using Nat.le_induction with
  | base => exact base
  | succ d hd old =>
    have more : Masked.Aug Masked.secondMask 2 (2*d+2) (2*d+2+2) (2*d)
        (4*d+1+2) 2 0 := by
      refine Masked.split_third (γ:=0) (r₁:=2*d) (r₂:=0) (β₁:=0) (β₂:=2) old ?_
      rw [Nat.zero_add]
      exact Masked.ordinary (side (by omega))
    have hit := Masked.split_second (β:=0) (r₁:=2*d) (r₂:=2) (γ₁:=0) (γ₂:=0)
      (α₁:=4*d+1+2) (α₂:=2) (b₂:=2) more (by
        rw [Nat.zero_add,show 2*d+2+2=2*d+4 by omega]
        exact Masked.ordinary (endcap (by omega)))
    rw [Nat.mul_succ 2,Nat.mul_succ 4,show 4*d+4+1=4*d+1+2+2 by omega]
    exact hit

private theorem unit_row (d y : ℕ) : Aug 2 1 (2*d+y) 0 (y+d) (2*d) 0 :=
  swap_first_second (matrix_leaf (by omega))

private theorem unit_column (d x : ℕ) : Aug 2 (2*d+x) 1 0 (x+d) 0 (2*d) :=
  swap_last_two (unit_row d x)

def charge (d x y : ℕ) := x*y-3+d*(x+y)

/-- No size bound is imposed on the short or long residual dimensions. -/
theorem right {d x y : ℕ} (hd : 2≤d) (hx : 2≤x) (hy : 2≤y) :
    Masked.Aug Masked.secondMask 2 (2*d+x) (2*d+y) (2*d) (charge d x y) 0 0 := by
  have first : Masked.Aug Masked.secondMask 2 (2*d+x) (2*d+2) (2*d) (charge d x 2) 0 0 := by
    induction x,hx using Nat.le_induction with
    | base =>
      rw [show charge d 2 2=4*d+1 by unfold charge;omega]
      exact core hd
    | succ x hx old =>
      have hit := Masked.split_second (β:=0) (r₁:=2*d) (r₂:=0) (γ₁:=0) (γ₂:=0)
        (α₂:=2+d) (b₂:=1) old (by rw [Nat.zero_add];exact Masked.ordinary (unit_row d 2))
      rw [show charge d (x+1) 2=charge d x 2+(2+d) by
            unfold charge
            rw [show x+1+2=x+2+1 by omega,Nat.mul_add d,Nat.mul_one]
            omega,← Nat.add_assoc]
      exact hit
  induction y,hy using Nat.le_induction with
  | base => exact first
  | succ y hy old =>
    have hit := Masked.split_third (γ:=0) (r₁:=2*d) (r₂:=0) (β₁:=0) (β₂:=0)
      (α₂:=x+d) (c₂:=1) old (by rw [Nat.zero_add];exact Masked.ordinary (unit_column d x))
    have enough : 3≤x*y := by nlinarith only [hx,hy]
    rw [show charge d x (y+1)=charge d x y+(x+d) by
          unfold charge
          rw [Nat.mul_add x,Nat.mul_one,← Nat.add_assoc x y,Nat.mul_add d (x+y),Nat.mul_one]
          omega,← Nat.add_assoc (2*d) y]
    exact hit

/-- At unit surplus, only the larger masked side remains to be constructed. -/
def Left (d x y : ℕ) : Prop :=
  let a:=2*d+x
  let b:=2*d+y
  let c:=b+(a-3)
  Masked.Aug Masked.firstMask (c-2) a b (charge d x y) (2*d) 0 0

theorem of_left {d x y : ℕ} (hd : 2≤d) (hx : 2≤x) (hy : 2≤y)
    (area : x*y+5*d=4*d*d+2) (left : Left d x y) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  intro a b c
  have sideEq : c+3=4*d+x+y := by dsimp only [a,b,c];omega
  have ample : 3≤x*y := by nlinarith only [hx,hy]
  have exactCost : charge d x y + 2*d + 2 = c*d+1 := by
    unfold charge
    nlinarith only [area,congrArg (d*·) sideEq,Nat.sub_add_cancel ample]
  have size : 0<c-2 ∧ 0<2 ∧ 2≤a ∧ 2≤b := by dsimp only [a,b,c];omega
  have full := Masked.coupled size left (right hd hx hy)
  rw [Nat.sub_add_cancel (by omega : 2≤c),exactCost] at full
  exact zero_iff_spans.mp (swap_last_two (swap_first_second full))

end CriticalTensor.GapTransfers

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

/- # Constant first-axis cores for shifted short side four

The parity of the first dimension determines the number of rows left
after removing pairs. Odd dimensions give five rows and even dimensions
give four. The third-axis lengths in the two cases are 2k−1 and 2k.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def FiveCore (k : ℕ) : Prop :=
  Masked.Aug Masked.firstMask 5 (2*k) (2*k-1) (2*k) (k*(2*k-3)-1) 0 (k-3)

def EvenFourCore (k : ℕ) : Prop :=
  Masked.Aug Masked.firstMask 4 (2*k) (2*k) (k+3) (2*k*k-k-2) 0 (2*k-9)

def ThinTwo (x k : ℕ) : Prop :=
  Masked.Aug Masked.firstMask x (2*k) (x+2) (2*x-2) (k*(x-2)+7) 0 ((k-4)*x+1)

end CriticalTensor.GapTransfers

/- # Initial blocks for the two parity choices

The two diagonal entries in the last two axes are prescribed on every
row outside the initial core. A 2 by 4 by 4 block uses this mask once.
The remaining pieces come from matrix leaves.
-/

namespace CriticalTensor.GapTransfers.FourFive

open CriticalAugmented

def diag (_ j k : ℕ) : Bool := j < 2 && j == k

theorem balancedTwo : Aug 2 2 2 0 0 2 2 := by
  have s : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=0) (r₂:=0) s (swap_last_two s)

theorem balanced {n : ℕ} (hn : 2 ≤ n) : Aug n 2 2 0 0 n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : n=2
    · subst n; exact balancedTwo
    by_cases three : n=3
    · subst n; exact swap_first_second (swap_last_two two_two_three)
    have prev := ih (n-2) (by omega) (by omega)
    have res := split_first (α:=0) (r₁:=0) (r₂:=0) prev balancedTwo
    rwa [Nat.sub_add_cancel hn] at res

private theorem diagonal : Masked.Aug diag 2 2 2 0 0 2 0 := by
  have one (i : ℕ) (hi : i < 2) :
      Masked.Aug (fun a j k => diag a (i+j) k) 2 1 2 0 0 2 0 := by
    apply Masked.swap_first_second (s:=fun j a k => diag a (i+j) k)
    apply Masked.matrix_leaf
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · decide
    · decide
  exact Masked.split_second (β:=2) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using one 0 (by decide)) (one 1 (by decide))

theorem twoStart : Masked.Aug diag 2 4 2 2 0 0 0 := by
  have cube : Aug 2 2 2 2 0 0 0 :=
    split_first (r₁:=1) (r₂:=1) (β₁:=0) (β₂:=0) (γ₁:=0) (γ₂:=0)
      (matrix_leaf (by decide)) (matrix_leaf (by decide))
  exact Masked.split_second (β:=0) (r₁:=0) (r₂:=2) diagonal (Masked.ordinary cube)

private theorem oneStart : Masked.Aug diag 2 4 4 1 4 2 1 := by
  have l : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have r : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have a : Masked.Aug diag 2 3 2 1 0 1 0 :=
    Masked.split_second (β:=1) (r₁:=0) (r₂:=1) diagonal
      (Masked.ordinary (swap_first_second l))
  have b : Masked.Aug diag 2 4 2 1 0 1 1 :=
    Masked.split_second (β:=1) (r₁:=1) (r₂:=0) a
      (Masked.ordinary (swap_first_second r))
  have u : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
  have v : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
  have c : Aug 2 2 4 0 2 4 1 :=
    split_second (β:=4) (r₁:=0) (r₂:=0) (swap_first_second u) (swap_first_second v)
  exact Masked.split_third (γ:=1) (r₁:=1) (r₂:=0) b
    (Masked.ordinary (swap_last_two (swap_first_second c)))

private theorem partialBlock : Aug 2 2 4 1 1 2 1 := by
  have l : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have r : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have three : Aug 2 2 3 0 1 2 2 :=
    split_third (γ:=2) (r₁:=0) (r₂:=0)
      (swap_first_second (swap_last_two (swap_first_second r))) balancedTwo
  exact split_third (γ:=1) (r₁:=1) (r₂:=0) (swap_last_two (swap_first_second l)) three

theorem frontFour : Masked.Aug diag 2 8 4 3 8 0 2 := by
  have u : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
  have v : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
  have r : Aug 2 2 4 1 2 3 0 :=
    split_second (β:=3) (r₁:=1) (r₂:=0) (swap_first_second u) (swap_first_second v)
  have s : Aug 2 4 4 2 4 1 1 :=
    split_second (β:=1) (r₁:=1) (r₂:=1) partialBlock (swap_first_second r)
  exact Masked.split_second (β:=0) (r₁:=1) (r₂:=2) oneStart (Masked.ordinary s)

theorem frontFive : Masked.Aug diag 2 10 4 3 9 0 4 := by
  have t : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have a : Aug 2 2 2 0 1 1 2 :=
    split_third (γ:=2) (r₁:=0) (r₂:=0)
      (swap_first_second (swap_last_two (swap_first_second t))) (swap_last_two (swap_first_second t))
  have b : Aug 2 2 4 0 3 3 1 :=
    split_third (γ:=1) (r₁:=0) (r₂:=0) (swap_first_second (swap_last_two a)) (swap_last_two a)
  have c : Aug 2 4 4 2 2 1 2 :=
    split_second (β:=1) (r₁:=1) (r₂:=1) partialBlock partialBlock
  have e : Aug 2 4 6 2 5 3 1 :=
    split_third (γ:=1) (r₁:=0) (r₂:=2) (swap_last_two b) (swap_last_two c)
  exact Masked.split_second (β:=0) (r₁:=1) (r₂:=2) oneStart
    (Masked.ordinary (swap_last_two e))

theorem frontStep : Aug 2 4 4 0 2 3 4 := by
  have u : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
  have v : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
  have w : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
  have t : Aug 2 3 4 0 0 4 3 := split_first (α:=0) (r₁:=0) (r₂:=0) v w
  exact split_third (γ:=4) (r₁:=0) (r₂:=0) (swap_last_two (swap_first_second u)) (swap_last_two t)

end CriticalTensor.GapTransfers.FourFive

/- # Linear-size panel problem for an odd shift -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- For a fixed odd shift x and fixed p, the number of ordinary
points grows linearly with X. -/
def OddLinear (d x p X : ℕ) : Prop :=
  Masked.Aug Masked.firstMask X (2*d+x) (X+3) (p*X-2)
    (((2*d+x-2*p)*X+3*x+5*d)/2) 0 ((d-p)*X+1)

end CriticalTensor.GapTransfers

/- # Two-row panels for odd shifted sides

Use the first r columns for the masked block. The first two middle
positions carry the diagonal mask, another r positions carry the full
pencil, and the rest use pure fibers or balanced pairs. Every further
pair of columns can then be filled independently.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace OddPairs

private theorem pencil {r : ℕ} (hr : 1 ≤ r) : Aug 2 r r r 0 0 0 := by
  have one : Aug 1 r 2 1 (r-1) 0 0 := matrix_leaf (by simp)
  have rows (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ r) : Aug k r 2 k (r-k) 0 0 := by
    induction k,lo using Nat.le_induction with
    | base => exact one
    | succ k _ ih =>
      exact split_first (α:=r-(k+1)) (r₁:=k) (r₂:=1) (β₁:=0) (β₂:=0) (γ₁:=0) (γ₂:=0)
        (by rw [show r-(k+1)+1=r-k by omega]; exact ih (by omega))
        (by rw [show r-(k+1)+k=r-1 by omega]; exact one)
  have full := rows r hr le_rfl
  rw [Nat.sub_self] at full
  exact swap_first_second (swap_last_two full)

private theorem diagonal : Masked.Aug FourFive.diag 2 2 2 0 0 2 0 := by
  have row (i : ℕ) (hi : i < 2) :
      Masked.Aug (fun a j k => FourFive.diag a (i+j) k) 2 1 2 0 0 2 0 := by
    apply Masked.swap_first_second (s:=fun j a k => FourFive.diag a (i+j) k)
    apply Masked.matrix_leaf
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · decide
    · decide
  exact Masked.split_second (β:=2) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using row 0 (by decide)) (row 1 (by decide))

private theorem square {r : ℕ} (hr : 2 ≤ r) : Aug 2 2 r 0 r r 0 :=
  swap_last_two (swap_first_second (FourFive.balanced hr))

private theorem front {r : ℕ} (hr : 4 ≤ r) :
    Masked.Aug FourFive.diag 2 (2+r) r r (r-2) 0 0 := by
  have left := Masked.split_third (γ:=0) (r₁:=0) (r₂:=0)
    diagonal (Masked.ordinary (square (by omega : 2 ≤ r-2)))
  rw [show 2+(r-2)=r by omega,Nat.zero_add (r-2)] at left
  have cut := Masked.split_second (s:=FourFive.diag) (β:=0) (r₁:=0) (r₂:=r)
    (a:=2) (b₁:=2) (c:=r) (α₁:=r-2) (γ₁:=0)
    (by rw [Nat.zero_add];exact left) (Masked.ordinary (pencil (by omega : 1 ≤ r)))
  simpa only [Nat.zero_add,Nat.add_zero] using cut

private theorem evenMiddle {r : ℕ} (hr : 2 ≤ r) (j : ℕ) (hj : 1 ≤ j) :
    Aug 2 (2*j) r 0 (j*r) r 0 := by
  induction j,hj using Nat.le_induction with
  | base => simpa using square hr
  | succ j _ ih =>
    rw [Nat.mul_succ 2 j,Nat.succ_mul j r]
    exact split_second (β:=r) (r₁:=0) (r₂:=0) ih (square hr)

private theorem evenColumns (b j : ℕ) (hj : 1 ≤ j) :
    Aug 2 b (2*j) 0 (j*b) (2*j) 0 := by
  have one : Aug 2 b 1 0 b 0 0 := swap_last_two (swap_first_second (matrix_leaf (by simp)))
  have two : Aug 2 b 1 0 0 2 0 := swap_last_two (swap_first_second (matrix_leaf (by simp)))
  have both : Aug 2 b 2 0 b 2 0 := split_third (γ:=0) (r₁:=0) (r₂:=0) one two
  induction j,hj using Nat.le_induction with
  | base => simpa using both
  | succ j _ ih =>
    rw [Nat.mul_succ 2 j,Nat.succ_mul j b]
    exact split_third (γ:=0) (r₁:=0) (r₂:=0) ih both

private theorem middle {t r : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r)
    (even : t%2=0 ∨ r%2=0) :
    ∃ a, 2*a=(t-2)*r ∧ Aug 2 (t-2) r 0 a r 0 := by
  rcases even with h|h
  · let j := (t-2)/2
    have eq : 2*j=t-2 := by omega
    refine ⟨j*r,by rw [← Nat.mul_assoc,eq],?_⟩
    rw [← eq]
    exact evenMiddle (by omega) _ (by omega)
  · let j := r/2
    have eq : 2*j=r := by omega
    refine ⟨j*(t-2),by rw [← Nat.mul_assoc,eq,Nat.mul_comm],?_⟩
    rw [← eq]
    exact evenColumns _ _ (by omega)

private theorem extendMiddle {b r a : ℕ} (core : Masked.Aug FourFive.diag 2 b r r a 0 0)
    (n : ℕ) : Masked.Aug FourFive.diag 2 (b+n) r r a 0 n := by
  induction n with
  | zero => exact core
  | succ n ih =>
    have one : Aug 2 1 r 0 0 r 1 := swap_first_second (matrix_leaf (by simp))
    rw [← Nat.add_assoc]
    exact Masked.split_second (β:=0) (r₁:=r) (r₂:=0) ih
      (Masked.ordinary (by rw [Nat.zero_add];exact one))

private theorem lastPair {B t : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ B-t) :
    Aug 2 B 2 0 (B+t) 0 (B-t) := by
  have fill (j : ℕ) (hj : 1 ≤ j) : Aug 2 j 2 0 (2*j) 0 0 := by
    have one : Aug 2 1 2 0 2 0 0 := swap_first_second (matrix_leaf (by decide))
    induction j,hj using Nat.le_induction with
    | base => exact one
    | succ j _ ih =>
      rw [Nat.mul_succ 2 j]
      exact split_second (β:=0) (r₁:=0) (r₂:=0) ih one
  have cut := split_second (β:=0) (r₁:=0) (r₂:=0)
    (fill t ht) (swap_first_second (FourFive.balanced hb))
  rw [show t+(B-t)=B by omega,show 2*t+(B-t)=B+t by omega,Nat.zero_add (B-t)] at cut
  exact cut

private theorem extendColumns {B r a v t : ℕ} (ht : 1 ≤ t) (hr : 2 ≤ r) (hv : v+r=B-t)
    (core : Masked.Aug FourFive.diag 2 B r r a 0 v)
    (n : ℕ) : Masked.Aug FourFive.diag 2 B (r+2*n) r (a+n*(B+t)) 0 v := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    have add := lastPair (B:=B) ht (by omega)
    rw [← hv] at add
    rw [Nat.mul_succ 2 n,Nat.succ_mul n,←Nat.add_assoc r,←Nat.add_assoc a]
    exact Masked.split_third (γ:=v) (r₁:=r) (r₂:=0) ih (Masked.ordinary add)

/-- The first fiber count is determined by the other dimensions. -/
theorem panel {B C t r : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r) (room : t+r ≤ B)
    (size : r ≤ C) (parity : (C-r)%2=0) (even : t%2=0 ∨ r%2=0) :
    ∃ a, 2*a+B*r+4=(B+t)*C ∧ Masked.Aug FourFive.diag 2 B C r a 0 (B-t-r) := by
  obtain ⟨z,hz,mid⟩ := middle ht hr even
  have cut := Masked.split_second (β:=0) (r₁:=r) (r₂:=0) (b₂:=t-2) (α₂:=z) (γ₂:=0)
    (front hr) (Masked.ordinary (by rw [Nat.zero_add];exact mid))
  have rest := extendMiddle cut (B-t-r)
  rw [show 2+r+(t-2)+(B-t-r)=B by omega] at rest
  let n := (C-r)/2
  have fill : r+2*n=C := by omega
  have all := extendColumns (t:=t) (by omega) (by omega) (by omega) rest n
  rw [fill] at all
  refine ⟨r-2+z+n*(B+t),?_,all⟩
  have h₁ := congrArg (·*r) (show t-2+2=t by omega)
  have h₂ := congrArg ((B+t)*·) fill
  nlinarith only [hz,h₁,h₂,show r-2+2=r by omega]

end OddPairs

/-- A diagonal two-row panel for either offset and any odd shifted side
meeting the displayed room conditions. -/
theorem odd_pair {B X x p u : ℕ} (hu : u=1 ∨ u=2) (hb : B=X+2+u)
    (bo : B%2=1) (xo : x%2=1) (hx : 4 ≤ x-u) (hr : 4 ≤ 2*p-u) (room : x+2*p ≤ B) :
    let W := ((B+x)*(X+3)+4*p-2*p*B-6)/2
    Masked.Aug (fun _ j k => j < 2 && j == k) 2 B (X+3) (2*p-u)
      (W-(2*p-u)) 0 (B-x-2*p+2*u) := by
  obtain ⟨a,cost,hit⟩ := OddPairs.panel (B:=B) (C:=X+3) hx hr
    (by omega) (by omega) (by omega) (by omega)
  have price : (B+x)*(X+3)+4*p=2*(a+(2*p-u))+2*p*B+6 := by
    have h₁ := congrArg (·*(X+3)) (show x-u+u=x by omega)
    have h₂ := congrArg (B*·) (show 2*p-u+u=2*p by omega)
    have h₃ : 2*p-u+u=2*p := by omega
    rcases hu with rfl|rfl <;> nlinarith only [cost,h₁,h₂,h₃,hb]
  dsimp only
  rw [show ((B+x)*(X+3)+4*p-2*p*B-6)/2-(2*p-u)=a by omega,
      show B-x-2*p+2*u=B-(x-u)-(2*p-u) by omega]
  exact hit

end CriticalTensor.GapTransfers

/- # Two-position middle strips for a variable number of column pairs

Four masked columns require 2X−2 middle fibers. Each additional
two-column block uses X more. One first-axis fiber per remaining
column then completes the strip. The same construction works
at every middle offset, so it can be repeated.
-/

namespace CriticalTensor.GapTransfers.Middle27

open CriticalAugmented

private theorem pair : Aug 2 2 2 0 0 2 2 := by
  have one : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=0) (r₂:=0) one (swap_last_two one)

private theorem balanced {n : ℕ} (hn : 2≤n) : Aug n 2 2 0 0 n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : n=2
    · subst n
      exact pair
    by_cases three : n=3
    · subst n
      exact swap_first_second (swap_last_two two_two_three)
    have step := split_first (α:=0) (r₁:=0) (r₂:=0) (ih (n-2) (by omega) (by omega)) pair
    rwa [Nat.sub_add_cancel hn] at step

private theorem first (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 2 2 4 0 0 2 2 := by
  have a : Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 1 2 4 0 0 2 0 := by
    apply Masked.matrix_leaf
    rw [Nat.le_zero,Fintype.card_subtype,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have low : p.2.val<2 := p.2.isLt
    simp [Masked.firstMask] at hp
    omega
  have b : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
  exact Masked.split_first (α:=0) (r₁:=0) (r₂:=0) a (Masked.ordinary b)

private theorem last {x : ℕ} (n : ℕ) (hn : 1≤n) : Aug x 2 n 0 n 0 x := by
  have leaf : Aug x 2 1 0 1 0 x :=
    swap_last_two (swap_first_second (matrix_leaf (by simp)))
  induction n,hn using Nat.le_induction with
  | base => exact leaf
  | succ n hn ih => exact split_third (γ:=x) (r₁:=0) (r₂:=0) ih leaf

private theorem paired {p X : ℕ} (hp : 2 ≤ p) (hx : 4 ≤ X) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) X 2 (2*p) 0 0 (p*X-2) X := by
  induction p,hp using Nat.le_induction with
  | base =>
    have base := balanced (by omega : 2≤X-2)
    have rest := split_third (γ:=X-2) (r₁:=0) (r₂:=0) base base
    have head := Masked.split_first (α:=0) (r₁:=0) (r₂:=0) (first u) (Masked.ordinary rest)
    rw [show 2+(X-2)=X by omega,show 2+(X-2+(X-2))=2*X-2 by omega] at head
    exact head
  | succ p hp ih =>
    have block := balanced (by omega : 2 ≤ X)
    have step := Masked.split_third (γ:=X) (r₁:=0) (r₂:=0) ih (Masked.ordinary block)
    have enough := Nat.mul_le_mul_right X hp
    rw [Nat.mul_succ 2 p,Nat.succ_mul p X,show p*X+X-2=p*X-2+X by omega]
    exact step

/-- The middle strip at offset u, with p paired column groups. -/
theorem strip {p X : ℕ} (hp : 2 ≤ p) (hx : 2*p ≤ X) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      X 2 (X+3) 0 (X+3-2*p) (p*X-2) X := by
  have head := paired hp (by omega : 4 ≤ X) u
  have step := Masked.split_third (γ:=X) (r₁:=0) (r₂:=0) head
    (Masked.ordinary (last (X+3-2*p) (by omega)))
  simpa only [Nat.zero_add,Nat.add_zero,show 2*p+(X+3-2*p)=X+3 by omega] using step

/-- Add j strips, preserving the complete samples and the first mask. -/
theorem extend {p X B α γ : ℕ} (hp : 2 ≤ p) (hx : 2*p ≤ X)
    (core : Masked.Aug Masked.firstMask X B (X+3) (p*X-2) α 0 γ) (j : ℕ) :
    Masked.Aug Masked.firstMask X (B+2*j) (X+3) (p*X-2)
      (α+j*(X+3-2*p)) 0 (γ+j*X) := by
  induction j with
  | zero => simpa using core
  | succ j ih =>
    have more := strip hp hx (B+2*j)
    have step := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
      (b₂:=2) (α₂:=X+3-2*p) (γ₂:=X) ih (by rw [Nat.zero_add];exact more)
    rw [Nat.mul_succ 2 j,Nat.succ_mul j (X+3-2*p),Nat.succ_mul j X]
    simpa only [Nat.add_assoc,Nat.add_zero] using step

end CriticalTensor.GapTransfers.Middle27

/- # A one-position middle extension for the linear cores

A new middle layer receives one middle-axis fiber per original point.
The first-axis fibers remove the last X+3−p columns. The remaining
rectangle has Xp entries, two of which are already in the mask.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem single_middle_strip {X b p : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (_hb : 2 ≤ b) :
    Masked.Aug (fun i j k => Masked.firstMask i (b+j) k)
      X 1 (X+3) 0 (X+3-p) (p*X-2) 0 := by
  apply Masked.swap_first_second (s:=fun i j k => Masked.firstMask j (b+i) k)
  apply Masked.matrix_leaf
  rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show X+3-(X+3-p)=p by omega]
  let free (q : Fin X × Fin p) := Masked.firstMask q.1.val (b+0) q.2.val = false
  let pair : Fin 2 → {q // ¬ free q} := fun j =>
    ⟨(⟨0,by omega⟩,⟨j.val,by omega⟩),by simp [free,Masked.firstMask];omega⟩
  have inj : Function.Injective pair := by
    intro i j h
    exact Fin.ext (congrArg (fun q : {q // ¬ free q} => q.val.2.val) h)
  have count := Fintype.card_le_of_injective pair inj
  rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Nat.mul_comm X p] at count
  change Fintype.card {q // free q} ≤ _
  omega

/-- Increase the middle dimension by one while keeping the last-axis
fiber count fixed. -/
theorem single_middle {X b p a g : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (hb : 2 ≤ b)
    (core : Masked.Aug Masked.firstMask X b (X+3) (p*X-2) a 0 g) :
    Masked.Aug Masked.firstMask X (b+1) (X+3) (p*X-2) (a+(X+3-p)) 0 g := by
  have strip := single_middle_strip hx hp hb
  exact Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
    (b₂:=1) (α₂:=X+3-p) (γ₂:=0) core (by rw [Nat.zero_add];exact strip)

/-- Repeat the one-position extension a prescribed number of times. -/
theorem single_middle_many {X b p a g : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (hb : 2 ≤ b)
    (core : Masked.Aug Masked.firstMask X b (X+3) (p*X-2) a 0 g) (n : ℕ) :
    Masked.Aug Masked.firstMask X (b+n) (X+3) (p*X-2) (a+n*(X+3-p)) 0 g := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n,← Nat.add_assoc b,← Nat.add_assoc a]
    exact single_middle hx hp (by omega) ih

end CriticalTensor.GapTransfers

/- # Initial rows and repeated pairs for an odd shift

The intermediate middle dimension B has the same parity as the
effective shift t. The repeating blocks retain two diagonal fibers,
and the first h rows carry all other prescribed coordinates. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def PairBlock (B X t p u m : ℕ) : Prop :=
  let C := X+3
  let W := ((B+t)*C+4*p-2*p*B-6)/2
  let s := 2*p-u
  Masked.Aug (fun _ j k => j < 2 && j == k)
    2 B C s (W-s) 0 (2*((B-t-2*p)/2)+u+m)

def PairHead (B X t p u m h : ℕ) : Prop :=
  let C := X+3
  let W := ((B+t)*C+4*p-2*p*B-6)/2
  let n := (X-h)/2
  let R := p*h-2+u*n
  Masked.Aug Masked.firstMask h B C R (W-R) 0 (h*((B-t-2*p)/2)+1-(u+m)*n)

end CriticalTensor.GapTransfers

/- # A paired reduction with a variable effective shift

The first h rows carry the full mask. Every following pair sees only
the two diagonal fibers. The intermediate width B is raised to 2d+t
by two-position strips, then to 2d+x by individual positions.
No special relation between x and the parity of B is needed. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace PairPeel

private theorem attach {m b c a r t u v w s : ℕ} (hm : 1 ≤ m)
    (pair : Masked.Aug (fun _ j k => j < 2 && j == k) s b c t w 0 v) (n : ℕ)
    (core : Masked.Aug Masked.firstMask m b c r (a+n*t) 0 u)
    (cost : w+t=a+n*t+r) :
    Masked.Aug Masked.firstMask (m+n*s) b c (r+n*t) a 0 (u+n*v) := by
  induction n generalizing a with
  | zero => simpa using core
  | succ n ih =>
    have shift : a+t+n*t = a+(n+1)*t := by rw [Nat.succ_mul]; omega
    have first := ih (a:=a+t) (by rwa [shift]) (by rwa [shift])
    have mask : (fun i j k => Masked.firstMask (m+n*s+i) j k) =
        (fun _ j k => j < 2 && j == k) := by
      funext i j k
      simp [Masked.firstMask,show m ≠ 0 by omega]
    have price : w=a+(r+n*t) := by rw [Nat.succ_mul] at cost; omega
    rw [← mask,price] at pair
    have result := Masked.split_first (α:=a) (r₁:=r+n*t) (r₂:=t) first pair
    simpa only [Nat.succ_mul,Nat.add_assoc] using result

/-- The balance identity converts the first-fiber count after both
types of extension into the count of the odd linear core. -/
private theorem cost {B t p X d j x : ℕ}
    (hp : 2 ≤ p) (wide : 4*p ≤ B) (tall : 4*p ≤ X) (small : t ≤ x)
    (middle : B+2*j=2*d+t) (balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2) :
    let W := ((B+t)*(X+3)+4*p-2*p*B-6)/2
    p*X ≤ W ∧
    W-(p*X-2)+j*(X+3-2*p)+(x-t)*(X+3-p)=
      ((2*d+x-2*p)*X+3*x+5*d)/2 := by
  let T := (B+t)*(X+3)+4*p-2*p*B-6
  have space : 2*p*B+6+2*(p*X) ≤ (B+t)*(X+3)+4*p := by
    nlinarith only [Nat.mul_le_mul_right B tall,Nat.mul_le_mul_right X wide,
      Nat.zero_le (t*(X+3)),Nat.zero_le B,hp]
  have raw : T+2*p*B+6=(B+t)*(X+3)+4*p := by dsimp only [T];omega
  have joined : T+2*(j*(X+3-2*p))+2*((x-t)*(X+3-p)) =
      (2*d+x-2*p)*X+3*x+5*d+2*(p*X-2) := by
    have a := congrArg (·*X) (show 2*d+x-2*p+2*p=2*d+x by omega)
    have b := congrArg (j*·) (show X+3-2*p+2*p=X+3 by omega)
    have c := congrArg ((x-t)*·) (show X+3-p+p=X+3 by omega)
    have e := Nat.sub_add_cancel small
    have high : 2 ≤ p*X := le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
    have slots := Nat.sub_add_cancel high
    nlinarith only [a,b,c,e,raw,middle,balance,slots,
      congrArg (·*X) e,congrArg (·*X) middle,congrArg (p*·) e,congrArg (p*·) middle]
  change p*X ≤ T/2 ∧ T/2-(p*X-2)+j*(X+3-2*p)+(x-t)*(X+3-p)=_
  omega

private theorem last {B d t p u m X h n j : ℕ}
    (fit : t+2*p ≤ B) (parity : B%2=t%2)
    (middle : B+2*j=2*d+t) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-t-2*p)/2)+1) :
    h*((B-t-2*p)/2)+1-(u+m)*n + n*(2*((B-t-2*p)/2)+u+m) + j*X = (d-p)*X+1 := by
  let q := (B-t-2*p)/2
  have amount : q+j=d-p := by dsimp only [q];omega
  have total : h*q+n*(2*q)+j*X=(d-p)*X := by
    nlinarith only [congrArg (·*X) amount,congrArg (·*q) split]
  change (u+m)*n ≤ h*q+1 at room
  change h*q+1-(u+m)*n + n*(2*q+u+m) + j*X = _
  rw [show n*(2*q+u+m)=n*(2*q)+(u+m)*n by ring]
  omega

end PairPeel

/-- Restore all repeated pairs and middle positions. The point and
fiber counts apply to any odd-shift parameters satisfying the displayed
balance equation. -/
theorem pair_reassemble_free {d x X B t p u m h n : ℕ}
    (hp : 2 ≤ p) (wide : 4*p ≤ B) (tall : 4*p ≤ X)
    (parity : B%2=t%2) (cap : B ≤ 2*d+t) (small : t ≤ x) (fit : t+2*p ≤ B)
    (hu : u ≤ 2*p) (hh : 1 ≤ h) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-t-2*p)/2)+1)
    (balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2)
    (block : PairBlock B X t p u m) (head : PairHead B X t p u m h) :
    OddLinear d x p X := by
  let j := (2*d+t-B)/2
  let s := 2*p-u
  let R := p*h-2+u*n
  let W := ((B+t)*(X+3)+4*p-2*p*B-6)/2
  have middle : B+2*j=2*d+t := by dsimp only [j];omega
  obtain ⟨ok,price⟩ := PairPeel.cost hp wide tall small middle balance
  change p*X ≤ W at ok
  have paid : R+n*s=p*X-2 := by
    have fixed : 2 ≤ p*h := le_trans hp (Nat.le_mul_of_pos_right _ hh)
    have units : s+u=2*p := Nat.sub_add_cancel hu
    dsimp only [R]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel fixed,congrArg (p*·) split,congrArg (n*·) units]
  have limit : s ≤ p*X := le_trans (by dsimp [s];omega : s ≤ p*2)
    (Nat.mul_le_mul_left p (by omega))
  have part : Masked.Aug (fun _ j k => j < 2 && j == k) 2 B (X+3) s (W-s)
      0 (2*((B-t-2*p)/2)+u+m) := block
  have core : Masked.Aug Masked.firstMask h B (X+3) R (W-R) 0
      (h*((B-t-2*p)/2)+1-(u+m)*n) := by
    unfold PairHead at head
    dsimp only at head
    rw [show (X-h)/2=n by omega] at head
    exact head
  let a := W-(p*X-2)
  rw [show W-R=a+n*s by dsimp only [a];omega] at core
  have rows := PairPeel.attach (a:=a) hh part n core (by dsimp only [a];omega)
  rw [show h+n*2=X by omega,paid] at rows
  have strips := Middle27.extend hp (by omega) rows j
  have full := single_middle_many (by omega : 2*p ≤ X) hp (by omega) strips (x-t)
  have rear := PairPeel.last fit parity middle split room
  change a+j*(X+3-2*p)+(x-t)*(X+3-p)=_ at price
  rw [show B+2*j+(x-t)=2*d+x by omega,price,rear] at full
  exact full

/-- Version for the standard odd-axis cut, with its original size hypothesis. -/
theorem pair_reassemble {d x X B t p u m h n : ℕ}
    (_hd : 3*x ≤ d) (hp : 2 ≤ p) (wide : 4*p ≤ B) (tall : 4*p ≤ X)
    (parity : B%2=t%2) (cap : B ≤ 2*d+t) (small : t ≤ x) (fit : t+2*p ≤ B)
    (hu : u ≤ 2*p) (hh : 1 ≤ h) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-t-2*p)/2)+1)
    (balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2)
    (block : PairBlock B X t p u m) (head : PairHead B X t p u m h) :
    OddLinear d x p X :=
  pair_reassemble_free hp wide tall parity cap small fit hu hh split room balance block head

end CriticalTensor.GapTransfers

/- # Two-row panels with variable shift and offsets

The diagonal panel uses all but possibly one column. If a column
remains, equal parity of the two widths makes its cost integral and
a single matrix leaf completes the panel. The offset identity then
determines the original first-axis fiber budget.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem OddPairs.general_panel {B C k r : ℕ} (hk : 4 ≤ k) (hr : 4 ≤ r)
    (room : k+r ≤ B) (size : r ≤ C) (even : k%2=0 ∨ r%2=0)
    (fit : (C-r)%2=0 ∨ B%2=k%2) :
    ∃ a, 2*a+B*r+4=(B+k)*C ∧ Masked.Aug FourFive.diag 2 B C r a 0 (B-k-r) := by
  by_cases parity : (C-r)%2=0
  · exact OddPairs.panel hk hr room size parity even
  obtain ⟨a,cost,initial⟩ := OddPairs.panel (C:=C-1) hk hr room
    (by omega) (by omega) even
  let b := (B+k)/2
  have half : 2*b=B+k := by omega
  have last : Aug 2 B 1 0 b 0 (B-k-r+r) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    simp
    omega
  have cut := Masked.split_third (γ:=B-k-r) (r₁:=r) (r₂:=0) initial (Masked.ordinary last)
  rw [show C-1+1=C by omega] at cut
  refine ⟨a+b,?_,cut⟩
  have h := congrArg ((B+k)*·) (show C-1+1=C by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- The effective shift is t−m and the point count is 2p−u.
The parameters need not belong to any particular residue class. -/
theorem general_pair {B X t p u m : ℕ} (hp : 2 ≤ p) (hu : u ≤ 2*p) (hm : m ≤ t)
    (hr : 4 ≤ 2*p-u) (hk : 4 ≤ t-m) (hb : t+2*p ≤ B)
    (room : t-m+(2*p-u) ≤ B) (size : 2*p-u ≤ X+3)
    (even : (t-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+3-(2*p-u))%2=0 ∨ B%2=(t-m)%2)
    (relation : u*(B-2)+2=m*(X+3)) :
    let W := ((B+t)*(X+3)+4*p-2*p*B-6)/2
    Masked.Aug (fun _ j k => j < 2 && j == k) 2 B (X+3) (2*p-u)
      (W-(2*p-u)) 0 (B-t-2*p+u+m) := by
  obtain ⟨a,cost,hit⟩ := OddPairs.general_panel hk hr room size even fit
  have price : (B+t)*(X+3)+4*p=2*(a+(2*p-u))+2*p*B+6 := by
    have h₁ := congrArg (·*(X+3)) (Nat.sub_add_cancel hm)
    have h₂ := congrArg (B*·) (Nat.sub_add_cancel hu)
    have h₃ := congrArg (u*·) (Nat.sub_add_cancel (hp.trans (by omega : p ≤ B)))
    nlinarith only [cost,h₁,h₂,h₃,relation,Nat.sub_add_cancel hu]
  dsimp only
  rw [show ((B+t)*(X+3)+4*p-2*p*B-6)/2-(2*p-u)=a by omega,
      show B-t-2*p+u+m=B-(t-m)-(2*p-u) by omega]
  exact hit

end CriticalTensor.GapTransfers

/- # The diagonal panel in the repeated-pair convention -/

namespace CriticalTensor.GapTransfers

/-- With matching parities the rounded fiber budget of PairBlock
agrees with the count in the two-row interpolation theorem. -/
theorem general_block {B X t p u m : ℕ} (hp : 2 ≤ p) (hu : u ≤ 2*p) (hm : m ≤ t)
    (hr : 4 ≤ 2*p-u) (hk : 4 ≤ t-m) (hb : t+2*p ≤ B)
    (room : t-m+(2*p-u) ≤ B) (size : 2*p-u ≤ X+3)
    (even : (t-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+3-(2*p-u))%2=0 ∨ B%2=(t-m)%2)
    (relation : u*(B-2)+2=m*(X+3)) (parity : B%2=t%2) :
    PairBlock B X t p u m := by
  unfold PairBlock
  dsimp only
  rw [show 2*((B-t-2*p)/2)=B-t-2*p by omega]
  exact general_pair hp hu hm hr hk hb room size even fit relation

end CriticalTensor.GapTransfers

/- # Mixed middle and last strips in a masked block

Add the ordinary strips before the special ones on each axis. The
interior tiles change the cost of a special strip by exactly the
increase in the opposite dimension. Both types of last strip have
the same total of last-axis fibers and full points.
-/

namespace CriticalTensor.GapTransfers.VariableGrowth

open CriticalAugmented

abbrev M := Masked.Aug Masked.firstMask
abbrev J := Masked.Aug (fun i j k => Masked.firstMask i (2+j) k)
abbrev L := Masked.Aug (fun i j k => Masked.firstMask i j (2+k))
abbrev I := Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k))

private theorem middle {s : Masked.Mask} {h b c r A g K f z : ℕ} (hb : 2 ≤ b)
    (head : Masked.Aug s h b c r A 0 g)
    (tile : ∀ u : ℕ, 2 ≤ u →
      Masked.Aug (fun i j k => s i (u+j) k) h K c 0 f r z)
    (n : ℕ) : Masked.Aug s h (b+n*K) c r (A+n*f) 0 (g+n*z) := by
  induction n with
  | zero => simpa using head
  | succ n ih =>
    have step := Masked.split_second (β:=0) (r₁:=r) (r₂:=0) (b₂:=K) (α₂:=f) (γ₂:=z)
      ih (by rw [Nat.zero_add];exact tile (b+n*K) (by omega))
    rw [Nat.succ_mul n K,Nat.succ_mul n f,Nat.succ_mul n z]
    simpa only [Nat.add_zero,Nat.add_assoc] using step

private theorem shift_middle {u : ℕ} (hu : 2 ≤ u) (i j k : ℕ) :
    Masked.firstMask i (u+j) k = Masked.firstMask i (2+j) k := by
  simp [Masked.firstMask,show ¬u+j<2 by omega,show ¬2+j<2 by omega]

private theorem shift_last {u : ℕ} (hu : 2 ≤ u) :
    (fun i j k => Masked.firstMask i j (u+k)) =
      (fun i j k => Masked.firstMask i j (2+k)) := by
  funext i j k
  by_cases low : j<2
  · have l : (j == u+k) = false :=
      Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
    have s : (j == 2+k) = false :=
      Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
    simp [Masked.firstMask,low,l,s]
  · simp [Masked.firstMask,low,show ¬u+k<2 by omega,show ¬2+k<2 by omega]

private theorem columns {h b c r A g w R a G : ℕ} (hc : 2 ≤ c)
    (head : Masked.Aug Masked.firstMask h b c r A 0 g)
    (strip : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) h b w R a 0 G)
    (balance : g+r=G+R) (m : ℕ) (fit : m*R ≤ g) :
    Masked.Aug Masked.firstMask h b (c+m*w) (r+m*R) (A+m*a) 0 (g-m*R) := by
  induction m with
  | zero => simpa using head
  | succ m ih =>
    have step : (m+1)*R=m*R+R := Nat.succ_mul m R
    let q := g-(m+1)*R
    have left := ih (by omega)
    rw [show g-m*R=q+R by dsimp only [q];omega] at left
    have right : Masked.Aug (fun i j k => Masked.firstMask i j (c+m*w+k))
        h b w R a 0 (q+(r+m*R)) := by
      rw [shift_last (by omega : 2 ≤ c+m*w),show q+(r+m*R)=G by dsimp only [q];omega]
      exact strip
    have link := Masked.split_third (γ:=q) (r₁:=r+m*R) (r₂:=R) left right
    rw [Nat.succ_mul m w,Nat.succ_mul m R,Nat.succ_mul m a]
    simpa only [q,step,Nat.add_assoc,Nat.add_zero] using link

private theorem parts {n q : ℕ} (hq : q ≤ n) (x : ℕ) :
    (n-q)*x+q*x=n*x := by
  rw [←Nat.add_mul,Nat.sub_add_cancel hq]

private theorem mixed_middle {v : ℕ → ℕ} {h b c r A g K f z : ℕ}
    (hb : 2 ≤ b) (hz : h ≤ z)
    (head : Masked.Aug (fun i j k => Masked.firstMask i j (v k)) h b c r A 0 g)
    (side : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (v k)) h K c 0 f r z)
    (special : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (v k))
      h K c 0 (f+c) r (z-h))
    (n q : ℕ) (hq : q ≤ n) :
    Masked.Aug (fun i j k => Masked.firstMask i j (v k))
      h (b+n*K) c r (A+n*f+q*c) 0 (g+n*z-q*h) := by
  have shift (u : ℕ) (hu : 2 ≤ u) :
      (fun i j k => Masked.firstMask i (u+j) (v k)) =
      (fun i j k => Masked.firstMask i (2+j) (v k)) := by
    funext i j k
    exact shift_middle hu i j (v k)
  have one := middle (K:=K) (f:=f) (z:=z) hb head (fun u hu => by
    rw [shift u hu];exact side) (n-q)
  have two := middle (K:=K) (f:=f+c) (z:=z-h) (by omega) one (fun u hu => by
    rw [shift u hu];exact special) q
  have remain : g+(n-q)*z+q*(z-h)=g+n*z-q*h := by
    have := parts hq z
    have extra : q*(z-h)+q*h=q*z := by rw [←Nat.mul_add,Nat.sub_add_cancel hz]
    omega
  rw [Nat.add_assoc b,parts hq K,remain,Nat.mul_add q f] at two
  have share := parts hq f
  rwa [show A+(n-q)*f+(q*f+q*c)=A+n*f+q*c by omega] at two

private theorem mixed_columns {h b c r A g w R a F G H : ℕ}
    (hc : 2 ≤ c) (paid : F ≤ a) (head : M h b c r A 0 g)
    (strip : L h b w R a 0 G) (special : L h b w (R+h) (a-F) 0 H)
    (bal : g+r=G+R) (bal' : g+r=H+(R+h)) (m l : ℕ)
    (hl : l ≤ m) (fit : m*R+l*h ≤ g) :
    M h b (c+m*w) (r+m*R+l*h) (A+m*a-l*F) 0 (g-m*R-l*h) := by
  have spent : (m-l)*R+l*(R+h)=m*R+l*h := by
    rw [Nat.mul_add,←Nat.add_assoc,parts hl R]
  have one := columns hc head strip bal (m-l) (by omega)
  have two := columns (by omega) one special (by omega) l (by omega)
  have charge : A+(m-l)*a+l*(a-F)=A+m*a-l*F := by
    have := parts hl a
    have extra : l*(a-F)+l*F=l*a := by rw [←Nat.mul_add,Nat.sub_add_cancel paid]
    omega
  rw [Nat.add_assoc c,parts hl w,Nat.add_assoc r,spent,←Nat.add_assoc r,charge,
    show g-(m-l)*R-l*(R+h)=g-m*R-l*h by omega] at two
  exact two

/-- Among n added middle strips choose q special ones, and among m
added column strips choose l special ones. The net cost includes the
interaction of the two choices in the common rectangle. -/
theorem grow {h b c r A g K f z w R a f' : ℕ}
    (hb : 2 ≤ b) (hc : 2 ≤ c) (room : R+h ≤ g+r) (hz : h ≤ z)
    (fee : h+b-2 ≤ a) (tileFee : K ≤ f')
    (head : M h b c r A 0 g)
    (side : J h K c 0 f r z) (specialSide : J h K c 0 (f+c) r (z-h))
    (strip : L h b w R a 0 (g+r-R))
    (specialStrip : L h b w (R+h) (a-(h+b-2)) 0 (g+r-(R+h)))
    (tile : I h K w 0 f' R z) (tileSide : I h K w 0 (f'+w) R (z-h))
    (tileStrip : I h K w 0 (f'-K) (R+h) z)
    (tileBoth : I h K w 0 (f'-K+w) (R+h) (z-h))
    (n q m l : ℕ) (hq : q ≤ n) (hl : l ≤ m) (fit : q*h+m*R+l*h ≤ g+n*z) :
    M h (b+n*K) (c+m*w) (r+m*R+l*h)
      (A+n*f+m*(a+n*f')+q*(c+m*w)-l*(h+(b+n*K)-2)) 0 (g+n*z-q*h-m*R-l*h) := by
  have full := mixed_middle (v:=id) hb hz head side specialSide n q hq
  have normal := mixed_middle (v:=fun k => 2+k) hb hz strip tile tileSide n q hq
  have extra := mixed_middle (v:=fun k => 2+k) hb hz specialStrip tileStrip tileBoth n q hq
  let F := h+(b+n*K)-2
  have credit := Nat.mul_le_mul_left n tileFee
  have paid : F ≤ a+n*f'+q*w := by dsimp only [F];omega
  have changed : a-(h+b-2)+n*(f'-K)+q*w=a+n*f'+q*w-F := by
    rw [Nat.mul_sub]
    dsimp only [F]
    omega
  rw [changed] at extra
  have funds := Nat.mul_le_mul hq hz
  have result := mixed_columns hc paid full normal extra (by omega) (by omega)
    m l hl (by omega)
  have total : A+n*f+q*c+m*(a+n*f'+q*w)=A+n*f+m*(a+n*f')+q*(c+m*w) := by ring
  rw [total] at result
  exact result

end CriticalTensor.GapTransfers.VariableGrowth

/- # Wide panels for even shifted short sides

Let n=d+t. Every ordinary pair of rows supports any even number
2s of points up to n. One triple supplies three points when the total
is odd. A masked first row and, if needed, an extra ordinary row use
no points. The same panel works at both heights of the reduction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace EvenShift

/-- Add empty middle slices, assigning the extra fibers to one outside
direction at a time. -/
private theorem pad {a b c r x z p q : ℕ}
    (core : Aug a b c r x 0 z) (hp : a*(c-p) ≤ r) (hq : (a-q)*c ≤ r)
    (u v : ℕ) : Aug a (b+u+v) c r (x+p*u) 0 (z+q*v) := by
  have head (t : ℕ) : Aug a (b+t) c r (x+p*t) 0 z := by
    induction t with
    | zero => simpa using core
    | succ t ih =>
      have one : Aug a 1 c 0 p r 0 :=
        swap_first_second (matrix_leaf (by simpa using hp))
      rw [Nat.mul_succ p t,←Nat.add_assoc b t 1,←Nat.add_assoc x (p*t) p]
      exact split_second (β:=0) (r₁:=r) (r₂:=0) (γ₁:=z) (γ₂:=0)
        ih (by rwa [Nat.zero_add])
  induction v with
  | zero => simpa using head u
  | succ v ih =>
    have one : Aug a 1 c 0 0 r q :=
      swap_first_second (matrix_leaf (by simpa using hq))
    rw [Nat.mul_succ q v,←Nat.add_assoc (b+u) v 1,←Nat.add_assoc z (q*v) q]
    exact split_second (β:=0) (r₁:=r) (r₂:=0) (α₁:=x+p*u) (α₂:=0)
      ih (by rwa [Nat.zero_add])

private theorem columns {a b c r x z p : ℕ} (core : Aug a b c r x 0 z)
    (room : a*(b-p) ≤ z+r) (n : ℕ) : Aug a b (c+n) r (x+p*n) 0 z := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    have col : Aug a b 1 0 p 0 (z+r) :=
      swap_last_two (swap_first_second (matrix_leaf (by simpa using room)))
    rw [Nat.mul_succ p n,←Nat.add_assoc c n 1,←Nat.add_assoc x (p*n) p]
    exact split_third (γ:=z) (r₁:=r) (r₂:=0) (β₁:=0) (β₂:=0) ih col

private theorem pencil {n k : ℕ} (hk : 1 ≤ k) (fit : k ≤ n) :
    Aug 2 k n k 0 (n-k) 0 := by
  have one : Aug 2 1 n 1 0 (n-1) 0 := swap_first_second (matrix_leaf (by simp))
  induction k,hk using Nat.le_induction with
  | base => exact one
  | succ k _ ih =>
    exact split_second (β:=n-(k+1)) (r₁:=k) (r₂:=1) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
      (by rw [show n-(k+1)+1=n-k by omega];exact ih (by omega))
      (by rwa [show n-(k+1)+k=n-1 by omega])

private theorem triple : Aug 3 2 3 3 0 0 0 := by
  have point : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  have pair : Aug 2 2 3 2 1 0 0 :=
    split_first (r₁:=1) (r₂:=1) (α:=1) point point
  exact split_first (r₁:=1) (r₂:=2) (α:=0) point pair

private theorem threeSeed : Aug 3 3 3 3 0 0 2 := by
  have z : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
  exact split_first (r₁:=0) (r₂:=3) (α:=0) z (swap_first_second triple)

private theorem fourSeed : Aug 3 4 3 3 1 0 3 := by
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have left : Aug 3 2 3 0 3 3 1 :=
    split_first (r₁:=0) (r₂:=0) (α:=3) line two_two_three
  have rev : Aug 3 2 3 0 1 3 3 :=
    swap_first_second (swap_last_two (swap_first_second left))
  exact split_second (β:=0) (r₁:=0) (r₂:=3) rev triple

def mass (n : ℕ) := n*(2*n-2)

def Block (n a r : ℕ) : Prop :=
  2*r ≤ n*a ∧ Aug a (2*n) (2*n-2) r (mass n-r) 0 (n*a-2*r)

def Frame (n u a r : ℕ) : Prop :=
  2*r+2 ≤ n*a ∧
  Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
    a (2*n) (2*n-2) r (mass n-r) 0 (n*a-(2*r+2))

theorem empty (n : ℕ) : Block n 1 0 := by
  refine ⟨by omega, matrix_leaf ?_⟩
  rw [show 2*n-0-(n*1-2*0)=n by omega]
  exact le_rfl

/-- For a pair with 2s points retain a 2 by 2s by 2s pencil.
All other middle and last coordinates split into matrix leaves. -/
theorem pair {n s : ℕ} (hs : 1 ≤ s) (room : 2*s ≤ n) : Block n 2 (2*s) := by
  let v := 2*n-4*s
  have width : 2*s+2*s+v = 2*n := by dsimp [v];omega
  have base : Aug 2 (2*s) (2*s) (2*s) 0 0 0 := by
    simpa using pencil (n:=2*s) (k:=2*s) (by omega) le_rfl
  have seed : Aug 2 (2*n) (2*s) (2*s) (s*(2*s)) 0 v := by
    have step := pad base (p:=s) (q:=1) (by omega) (by omega) (2*s) v
    simpa only [width,Nat.one_mul,Nat.zero_add] using step
  have ext := columns seed (p:=n+s) (by dsimp [v];omega) (2*n-2-2*s)
  have cost : s*(2*s)+(n+s)*(2*n-2-2*s)=mass n-2*s := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    have hc : 2*n-2-2*s+2*s=2*n-2 := by omega
    nlinarith only [congrArg ((n+s)*·) hc,congrArg (s*·) (show 2*n-2+2=2*n by omega)]
  rw [cost,show 2*s+(2*n-2-2*s)=2*n-2 by omega,
    show v=n*2-2*(2*s) by dsimp [v];omega] at ext
  exact ⟨by omega,ext⟩

/-- A triple works for either parity of n. -/
theorem tripleBlock {n : ℕ} (hn : 4 ≤ n) : Block n 3 3 := by
  let x := n+2
  let z := 3*n-6
  have sum : x+z=4*n-4 := by dsimp [x,z];omega
  have low : 2 ≤ z := by dsimp [z];omega
  have seed : Aug 3 (2*n) 3 3 x 0 z := by
    by_cases e : x%2=0
    · have p := pad threeSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
      rwa [show 3+x/2+(z-2)/2=2*n by omega,
        show 0+2*(x/2)=x by omega,show 2+2*((z-2)/2)=z by omega] at p
    · have p := pad fourSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
      rwa [show 4+x/2+(z-2)/2=2*n by omega,
        show 1+2*(x/2)=x by omega,show 3+2*((z-2)/2)=z by omega] at p
  have ext := columns seed (p:=n+1) (by dsimp [z];omega) (2*n-5)
  have cost : x+(n+1)*(2*n-5)=mass n-3 := by
    apply Nat.eq_sub_of_add_eq
    unfold mass x
    nlinarith only [congrArg (n*·) (show 2*n-5+3=2*n-2 by omega),
      show 2*n-5+5=2*n by omega]
  rw [cost,show 3+(2*n-5)=2*n-2 by omega,show z=n*3-2*3 by dsimp [z];omega] at ext
  exact ⟨by omega,ext⟩

private theorem firstRow {n : ℕ} (hn : 2 ≤ n) (u : ℕ) : Frame n u 1 0 := by
  refine ⟨by omega,?_⟩
  apply Masked.matrix_leaf
  let T := {p : Fin (2*n-0-(n*1-(2*0+2))) × Fin (2*n-2-0-0) //
    Masked.firstMask 0 p.1.val (u+p.2.val) = false}
  have left (p : T) : 2 ≤ p.val.1.val := by
    have hp := p.property
    by_contra! h
    simp [Masked.firstMask,h] at hp
  let f : T → Fin n × Fin (2*n-2) :=
    fun p => (⟨p.val.1.val-2,by have := left p; omega⟩,p.val.2)
  have inj : Function.Injective f := by
    intro p q he
    have same : p.val.1.val-2=q.val.1.val-2 := congrArg (fun z => z.1.val) he
    have hp := left p
    have hq := left q
    exact Subtype.ext (Prod.ext (Fin.ext (by omega))
      (congrArg (fun z : Fin n × Fin (2*n-2) => z.2) he))
  change Fintype.card T ≤ mass n-0
  simpa only [Fintype.card_prod,Fintype.card_fin,mass,Nat.sub_zero] using
    Fintype.card_le_of_injective f inj

private theorem join {n u h r a s : ℕ} (start : Frame n u h r) (next : Block n a s)
    (cost : r+s ≤ mass n) : Frame n u (h+a) (r+s) := by
  obtain ⟨budget,first⟩ := start
  obtain ⟨room,next⟩ := next
  rw [show mass n-r=mass n-(r+s)+s by omega] at first
  rw [show mass n-s=mass n-(r+s)+r by omega] at next
  have res := Masked.split_first (α:=mass n-(r+s)) (r₁:=r) (r₂:=s) first (Masked.ordinary next)
  unfold Frame
  rw [Nat.mul_add n h a,show n*h+n*a-(2*(r+s)+2)=
    (n*h-(2*r+2))+(n*a-2*s) by omega]
  exact ⟨by omega,res⟩

/-- Distribute e extra pairs of samples among k row pairs. Each pair
accepts at most x extras beyond its baseline of t. -/
private theorem fill {n u b r t x : ℕ} (base : Frame n u b r) (ht : 1 ≤ t)
    (fit : 2*(t+x) ≤ n) (k e : ℕ) (cap : e ≤ x*k)
    (cost : r+2*t*k+2*e ≤ mass n) :
    Frame n u (b+2*k) (r+2*t*k+2*e) := by
  induction k generalizing e with
  | zero =>
    have eq : e = 0 := by simpa using cap
    simpa [eq] using base
  | succ k ih =>
    let j := min e x
    have hj : j ≤ e ∧ j ≤ x := ⟨min_le_left _ _, min_le_right _ _⟩
    rw [Nat.mul_succ x k] at cap
    rw [Nat.mul_succ (2*t) k] at cost
    have left := ih (e-j) (by dsimp [j];omega) (by omega)
    have right := pair (n:=n) (s:=t+j) (by omega) (by omega)
    have joined := join left right (by omega)
    rwa [show b+2*k+2=b+2*(k+1) by omega,
      show r+2*t*k+2*(e-j)+2*(t+j)=r+2*t*(k+1)+2*e by rw [Nat.mul_succ];omega] at joined

private theorem finish {n u b r t x h : ℕ}
    (start : Frame n u b r) (ht : 1 ≤ t) (fit : 2*(t+x) ≤ n)
    (hb : b ≤ 5) (hh : 5 ≤ h) (same : (h-b)%2=0)
    (lower : r+1 ≤ t*b) (upper : t*b ≤ 5*t+r-3) (parity : (t*b-1-r)%2=0)
    (capacity : 5*t-4 ≤ (h-5)*x) (cost : t*h-1 ≤ mass n) :
    Frame n u h (t*h-1) := by
  let k := (h-b)/2
  let e := (t*b-1-r)/2
  have width : b+2*k=h := by dsimp [k];omega
  have exactE : 2*e+r+1=t*b := by dsimp [e];omega
  have enough := Nat.mul_le_mul_right x (show h-5 ≤ 2*k by omega)
  rw [Nat.mul_assoc,Nat.mul_comm k x] at enough
  have cap : e ≤ x*k := by omega
  have marks : r+2*t*k+2*e=t*h-1 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [exactE,congrArg (t*·) width]
  have res := fill start ht fit k e cap (by rwa [marks])
  rwa [width,marks] at res

theorem build {n u t h x : ℕ} (hn : 4 ≤ n) (ht : 1 ≤ t) (fit : 2*(t+x) ≤ n)
    (hh : 5 ≤ h) (capacity : 5*t-4 ≤ (h-5)*x) (cost : t*h-1 ≤ mass n) :
    Frame n u h (t*h-1) := by
  have row := firstRow (by omega : 2 ≤ n) u
  by_cases he : h%2=0
  · have first := join row (tripleBlock hn) (by have := Nat.mul_le_mul_right h ht; omega)
    exact finish first ht fit (by decide) hh (by omega) (by omega) (by omega) (by omega)
      capacity cost
  by_cases te : t%2=0
  · have first := join row (tripleBlock hn) (by have := Nat.mul_le_mul_right h ht; omega)
    have second := join first (empty n) (by have := Nat.mul_le_mul_right h ht;omega)
    exact finish second ht fit (by decide) hh (by omega) (by omega) (by omega) (by omega)
      capacity cost
  exact finish row ht fit (by decide) hh (by omega) (by omega) (by omega) (by omega)
    capacity cost

end EvenShift

/-- The actual capacity bound allows short heights when d-t is large. -/
theorem wide_even_shift_of_room {d t h m : ℕ}
    (ht : 1 ≤ t) (hd : t+2 ≤ d) (hh : 5 ≤ h)
    (capacity : 5*t-4 ≤ (h-5)*((d-t)/2)) (u : ℕ)
    (count : m+(t*h-1)=(d+t)*(2*d+2*t-2)) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+2*t) (2*d+2*t-2) (t*h-1) m 0 ((d-t)*h) := by
  have budget : EvenShift.mass (d+t)=m+(t*h-1) := by
    rw [count,EvenShift.mass,Nat.mul_add 2 d t]
  have res := (EvenShift.build (n:=d+t) (u:=u) (by omega) ht (by omega)
    hh capacity (by omega)).2
  have pos := Nat.mul_pos ht (by omega : 0<h)
  have le := Nat.mul_le_mul_right h (by omega : t≤d)
  have eq : (d+t)*h-(2*(t*h-1)+2)=(d-t)*h := by
    rw [Nat.add_mul,Nat.sub_mul]
    omega
  rwa [eq,show EvenShift.mass (d+t)-(t*h-1)=m by omega,Nat.mul_add 2 d t] at res

/-- The uniform width 2d+2t−2 panel. -/
theorem wide_even_shift {d t h m : ℕ}
    (ht : 1 ≤ t) (hd : t+2 ≤ d) (hh : 5*t+1 ≤ h) (u : ℕ)
    (count : m+(t*h-1)=(d+t)*(2*d+2*t-2)) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+2*t) (2*d+2*t-2) (t*h-1) m 0 ((d-t)*h) := by
  have enough := Nat.le_mul_of_pos_right (h-5) (by omega : 0<(d-t)/2)
  exact wide_even_shift_of_room ht hd (by omega) (by omega) u count

end CriticalTensor.GapTransfers

/- # Removing the wide panel at unit surplus

At an even shifted short side 2t, the first-axis fiber cost is exactly
d/2 + 3t. This cost fits the original budget of 2d precisely when
2t ≤ d. The interpolation of the panel itself holds without this
additional budget restriction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem even_shift_count {d t y : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t) (small : t < d)
    (area : 2*t*y+5*d=4*d*d+2) :
    let h := 4*d+2*t+y-5
    d%2=0 ∧ t+2 ≤ d ∧ 5*t+1 ≤ h ∧
    d/2+3*t+(t*h-1)=(d+t)*(2*d+2*t-2) ∧
    (d/2+3*t ≤ 2*d ↔ 2*t ≤ d) := by
  intro h
  have even : d%2=0 := by
    rw [Nat.mul_assoc 2 t y,Nat.mul_assoc 4 d d] at area
    omega
  have gap : t+2 ≤ d := by
    by_contra! short
    have eq : d=t+1 := by omega
    rw [eq] at area
    have gt : 4*t+3 < 2*y := by
      apply Nat.lt_of_mul_lt_mul_left (a:=t)
      nlinarith only [area]
    have le := Nat.mul_le_mul_left t (show 4*t+4 ≤ 2*y by omega)
    nlinarith only [area,le,show 2 ≤ t by omega]
  have hh : 5*t+1 ≤ h := by dsimp [h];omega
  have height : h+5=4*d+2*t+y := by dsimp [h];omega
  refine ⟨even,gap,hh,?_,by omega⟩
  have pos := Nat.mul_pos ht (by omega : 0<h)
  have hw := congrArg ((d+t)*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
  nlinarith only [area,hw,congrArg (t*·) height,show 2*(d/2)=d by omega,
    Nat.sub_add_cancel pos]

/-- The full-height panel for every admissible even shifted short side. -/
theorem even_shift_panel {d t y : ℕ} (hd : 3 ≤ d) (ht : 1 ≤ t) (small : t < d)
    (area : 2*t*y+5*d=4*d*d+2) (u : ℕ) :
    let h := 4*d+2*t+y-5
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+2*t) (2*d+2*t-2) (t*h-1) (d/2+3*t) 0 ((d-t)*h) := by
  obtain ⟨_,gap,hh,count,_⟩ := even_shift_count hd ht small area
  exact wide_even_shift ht gap hh u count

def EvenRest (d t y : ℕ) : Prop :=
  let h := 4*d+2*t+y-5
  Masked.Aug Masked.firstMask h (2*d+2*t) (y+2-2*t)
    ((d-t)*h) (2*d-(d/2+3*t)) 0 (t*h-1)

theorem even_rest_implies_left {d t y : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d)
    (area : 2*t*y+5*d=4*d*d+2) (core : EvenRest d t y) :
    let h := 4*d+2*t+y-5
    Masked.Aug Masked.firstMask h (2*d+2*t) (2*d+y)
      (2*t*y-3+d*(2*t+y)) (2*d) 0 0 := by
  intro h
  have small : t < d := by omega
  obtain ⟨_,_,hh,_,budget⟩ := even_shift_count (by omega : 3 ≤ d) ht small area
  have ample : 2*t ≤ y := by
    by_contra! short
    have upper := Nat.mul_le_mul fit (short.le.trans fit)
    nlinarith only [upper,area,Nat.mul_le_mul_right d hd]
  have height : h+5=4*d+2*t+y := by dsimp [h];omega
  have cost : (d-t)*h+(t*h-1)=2*t*y-3+d*(2*t+y) := by
    have paid : 3 ≤ 2*t*y := by nlinarith only [ht,ample]
    have pos := Nat.mul_pos ht (by omega : 0<h)
    have eq := congrArg (·*h) (Nat.sub_add_cancel small.le)
    nlinarith only [eq,area,Nat.sub_add_cancel pos,Nat.sub_add_cancel paid,
      congrArg (d*·) height]
  have res := Masked.split_third (s:=Masked.firstMask) (γ:=0) (a:=h) (b:=2*d+2*t)
    (c₁:=y+2-2*t) (c₂:=2*d+2*t-2) (r₁:=(d-t)*h) (r₂:=t*h-1)
    (α₁:=2*d-(d/2+3*t)) (α₂:=d/2+3*t) (β₁:=0) (β₂:=0)
    (by rw [Nat.zero_add];exact core)
    (by rw [Nat.zero_add];exact even_shift_panel (by omega) ht small area _)
  rw [cost,Nat.sub_add_cancel (budget.mpr fit),show y+2-2*t+(2*d+2*t-2)=2*d+y by omega] at res
  exact res

end CriticalTensor.GapTransfers

/- # Recovering full tangent span after the uniform panel step -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem of_even_rest {d t y : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d)
    (area : 2*t*y+5*d=4*d*d+2) (core : EvenRest d t y) :
    let a := 2*d+2*t
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have positive : 2 ≤ y := by
    by_contra! low
    have bound := Nat.mul_le_mul fit (show y≤1 by omega)
    nlinarith only [area,bound,Nat.mul_le_mul_right d hd]
  apply of_left (by omega) (by omega : 2 ≤ 2*t) positive area
  unfold Left
  dsimp only
  rw [show 2*d+y+(2*d+2*t-3)-2=4*d+2*t+y-5 by omega]
  exact even_rest_implies_left hd ht fit area core

/-- The shifted side eight occurs precisely in one residue class. -/
theorem shifted_eight_iff {d y : ℕ} :
    8*y+5*d=4*d*d+2 ↔ ∃ k : ℕ, d=8*k+2 ∧ y=32*k*k+11*k+1 := by
  constructor
  · intro h
    have even : d%2=0 := by rw [Nat.mul_assoc 4 d d] at h; omega
    have multiple := congrArg (fun v : ℕ => 4*v*d) (show 2*(d/2)=d by omega)
    have eq : 4*d*d=8*((d/2)*d) := by nlinarith only [multiple]
    rw [eq] at h
    obtain ⟨k,hk⟩ : ∃ k, d=8*k+2 := ⟨d/8,by omega⟩
    refine ⟨k,hk,?_⟩
    rw [←eq,hk] at h
    nlinarith only [h]
  rintro ⟨k,rfl,rfl⟩
  ring

theorem of_even_rest26
    (core : Masked.Aug Masked.firstMask 429 60 316 9438 27 0 1715) :
    Spans 60 374 431 11207 :=
  of_even_rest (d:=26) (t:=4) (y:=322) (by decide) (by decide) (by decide) (by decide) core

end CriticalTensor.GapTransfers

/- # Linear core for the shifted short side eight -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- The remaining three dimensions and ordinary point count grow
linearly with the index of the ray. -/
def EightLinear (l : ℕ) : Prop :=
  let X := 7*l+2
  let d := 8*l+2
  Masked.Aug Masked.firstMask X (2*d+8) (X+3) (2*X-2)
    ((d+2)*X+12+5*(d/2)) 0 ((d-2)*X+1)

end CriticalTensor.GapTransfers

/- # Repeated first-axis panels for every even shift

Put L=2d+2t−2. A panel has dimensions L, L+2 and y+2−2t. Two
diagonal fibers are fixed by the mask. The ordinary count is
(d−t)L+1, equal to t times the third dimension plus d/2.
After the first two columns, which carry the diagonal fibers,
the remaining columns split into strips of width two or three.
A single width-three strip and a single additional point on a
width-two strip can correct both parities. The elementary strips
are supplied by augmented induction and the integral-slope seed. -/

namespace CriticalTensor.GapTransfers.EvenPanels

open CriticalAugmented

private theorem cube : Aug 2 2 2 2 0 0 0 := by
  have u : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=1) (r₂:=1) u u

/-- A rank-two block may be extended in either transverse direction. -/
theorem pair (p q : ℕ) : Aug 2 (2+p+q) 2 2 p 0 q := by
  have left (p : ℕ) : Aug 2 (2+p) 2 2 p 0 0 := by
    induction p with
    | zero => exact cube
    | succ p ih =>
      have u : Aug 2 1 2 0 1 2 0 := swap_first_second (matrix_leaf (by decide))
      rw [show 2+(p+1)=2+p+1 by omega]
      exact split_second (β:=0) (r₁:=2) (r₂:=0) ih u
  induction q with
  | zero => exact left p
  | succ q ih =>
    have u : Aug 2 1 2 0 0 2 1 := swap_first_second (matrix_leaf (by decide))
    rw [show 2+p+(q+1)=2+p+q+1 by omega]
    exact split_second (β:=0) (r₁:=2) (r₂:=0) ih u

/-- A strip joining two independently marked diagonal blocks. -/
private theorem cross {m : ℕ} (hm : 1 ≤ m) : Aug 2 m 2 0 (m-1) 2 1 := by
  induction m,hm using Nat.le_induction with
  | base => exact swap_first_second (matrix_leaf (by decide))
  | succ m hm ih =>
    have u : Aug 2 1 2 0 1 2 0 := swap_first_second (matrix_leaf (by decide))
    rw [show m+1-1=m-1+1 by omega]
    exact split_second (β:=2) (r₁:=0) (r₂:=0) ih u

private theorem first_odd : Aug 4 4 2 3 0 0 4 := by
  have u : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have v : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have h := swap_last_two (swap_first_second u)
  have two := split_third (γ:=2) (r₁:=0) (r₂:=0) (swap_first_second h) h
  have one := split_second (β:=1) (r₁:=1) (r₂:=0)
    (swap_first_second v) (swap_first_second u)
  have left := split_third (γ:=0) (r₁:=0) (r₂:=2) two cube
  have right := split_third (γ:=0) (r₁:=1) (r₂:=0)
    (swap_first_second (swap_last_two (swap_first_second one))) (swap_last_two two)
  have result := split_second (β:=0) (r₁:=2) (r₂:=1) left (swap_first_second right)
  exact swap_last_two (swap_first_second result)

/-- Each additional diagonal cube increases the ordinary count by two.
There is one last-axis fiber in each of the two off-diagonal pieces. -/
private theorem odd_step {m : ℕ} (hm : 4 ≤ m)
    (old : Aug m m 2 (m-1) 0 0 m) : Aug (m+2) (m+2) 2 (m+1) 0 0 (m+2) := by
  have edge := cross (by omega : 1 ≤ m)
  have first := split_second (β:=0) (r₁:=m-1) (r₂:=0)
    (γ₁:=m) (γ₂:=1) (α₁:=0) (α₂:=2) old
    (by rw [Nat.zero_add]; exact swap_first_second edge)
  have next := split_second (β:=0) (r₁:=0) (r₂:=2) edge cube
  have both := split_first (α:=0) (r₁:=m-1) (r₂:=2) first
    (by simpa using next : Aug 2 (m+2) 2 2 (0+(m-1)) 0 1)
  simpa [show m-1+2=m+1 by omega] using both

private theorem odd_square {t : ℕ} (ht : 1 ≤ t) :
    Aug (2*t+2) (2*t+2) 2 (2*t+1) 0 0 (2*t+2) := by
  induction t,ht using Nat.le_induction with
  | base => exact first_odd
  | succ t ht ih =>
    rw [Nat.mul_succ]
    exact odd_step (m:=2*t+2) (by omega) ih

theorem odd_rectangle {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    Aug (2*t+2) (2*d+2*t) 2 (2*t+1) (2*d-2) 0 (d+2*t+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [show 2*1+2*t=2*t+2 by omega,show 1+2*t+1=2*t+2 by omega]
    exact odd_square ht
  | succ d hd ih =>
    have tile := swap_first_second (cross (by omega : 1 ≤ 2*t+2))
    have result := split_second (β:=0) (r₁:=2*t+1) (r₂:=0) ih
      (by simpa using tile : Aug (2*t+2) 2 2 0 2 (0+(2*t+1)) 1)
    rw [Nat.mul_succ,show 2*d+2+2*t=2*d+2*t+2 by omega,
      show 2*d+2-2=2*d-2+2 by omega,show d+1+2*t+1=d+2*t+1+1 by omega]
    exact result


theorem empty_pair {n : ℕ} (hn : 2 ≤ n) :
    Aug 2 (2*n) 2 0 (2*n-1) 0 (2*n+1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have u : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
    have res := split_third (γ:=0) (r₁:=0) (r₂:=0)
      (swap_last_two (swap_first_second u)) two_two_three
    exact swap_last_two res
  | succ n hn ih =>
    have u : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
    have tile := swap_first_second (split_first (α:=0) (r₁:=0) (r₂:=0) u (swap_last_two u))
    rw [Nat.mul_succ,show 2*n+2-1=2*n-1+2 by omega,show 2*n+2+1=2*n+1+2 by omega]
    exact split_second (β:=0) (r₁:=0) (r₂:=0) ih tile


/-- A three-column panel starts with the integral-slope rectangle of
transverse widths 2m and 2m+1. -/
private theorem third_seed {m : ℕ} (hm : 1 ≤ m) :
    Aug (2*m) (2*m+2) 3 (3*m) 0 0 m := by
  obtain ⟨α,h,ready⟩ := Bands.base_three hm
  have zero : α=0 := by
    rw [show 2*m+(2*m+1)+3-2=4*m+2 by omega] at h
    nlinarith only [h]
  subst α
  have part := swap_last_two (swap_first_second ready)
  have row : Aug (2*m) 1 3 0 0 (3*m) m := by
    apply swap_first_second
    apply matrix_leaf
    rw [show 2*m-0-m=m by omega, Nat.mul_comm]
  simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using split_second (β:=0) (r₁:=3*m) (r₂:=0) part
    (by simpa using row : Aug (2*m) 1 3 0 0 (0+3*m) m)

theorem third_rectangle {d t : ℕ} (hd : 2 ≤ d) :
    Aug (2*t+2) (2*d+2*t) 3 (3*t+3) (3*d-6) 0 (t+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    have point := third_seed (m:=t+1) (by omega)
    rwa [Nat.mul_succ 2 t, Nat.mul_succ 3 t,show 2*t+2+2=2*2+2*t by omega] at point
  | succ d hd ih =>
    have tile : Aug (2*t+2) 2 3 0 3 (3*t+3) 0 := by
      have step := Bands.repeat_first (n:=t+1) (a:=2) (b:=2) (c:=3) (r:=0)
        (α:=3) (β:=3) (γ:=0) (by omega) (by simpa using two_two_three)
      simpa only [Nat.mul_succ,zero_mul,zero_add] using step
    have more := split_second (β:=0) (r₁:=3*t+3) (r₂:=0) ih
      (by rw [Nat.zero_add];exact tile : Aug (2*t+2) 2 3 0 3 (0+(3*t+3)) 0)
    rw [Nat.mul_succ 2 d,Nat.mul_succ 3 d,show 2*d+2+2*t=2*d+2*t+2 by omega,
      show 3*d+3-6=3*d-6+3 by omega]
    exact more

end CriticalTensor.GapTransfers.EvenPanels

namespace CriticalTensor.GapTransfers.EvenPanels

open CriticalAugmented

/-- A regular strip of width w in a panel of first width 2d+2t−2.
Both displayed counts add when adjoining strips. -/
def Strip (d t w r : ℕ) : Prop :=
  ∃ p g, p+2*r=(d+2*t)*w ∧ g+r=d*(2*d+2*t-2) ∧
    Aug (2*d+2*t-2) (2*d+2*t) w r p 0 g

private theorem lines {b w n α γ : ℕ} (hn : 0<n)
    (u : Aug 1 b w 0 α 0 γ) : Aug n b w 0 α 0 (n*γ) := by
  have lifted := Bands.repeat_first (a:=1) (b:=b) (c:=w) (r:=0) (α:=α)
    (β:=0) (γ:=γ) hn (by simpa using u)
  simpa [Nat.mul_comm γ n] using lifted

/-- The ordinary count 2t uses t cubes with the same transverse padding. -/
theorem plain {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t) := by
  have one : Aug 2 (2*d+2*t) 2 2 (2*d+2*(t-1)) 0 0 := by
    have base := pair (2*d+2*(t-1)) 0
    rwa [show 2+(2*d+2*(t-1))+0=2*d+2*t by omega] at base
  have head := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=2) (α:=2*d)
    (β:=0) (γ:=0) (n:=t) ht one
  rw [Nat.zero_mul] at head
  have single : Aug 1 (2*d+2*t) 2 0 (2*d+2*t) 0 (d+t) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-2) (by omega) single
  have full := split_first (α:=2*d) (r₁:=2*t) (r₂:=0) head tail
  refine ⟨2*d,0+(2*d-2)*(d+t),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t)) (show 2*d-2+2=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+(2*d-2)=2*d+2*t-2 by omega] at full

/-- The next even ordinary count uses t+1 cubes. -/
theorem paired {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t+2) := by
  have one : Aug 2 (2*d+2*t) 2 2 (2*d-4+2*(t+1-1)) 0 2 := by
    have base := pair (2*d-4+2*(t+1-1)) 2
    rwa [show 2+(2*d-4+2*(t+1-1))+2=2*d+2*t by omega] at base
  have head := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=2) (α:=2*d-4)
    (β:=0) (γ:=2) (n:=t+1) (by omega) one
  rw [Nat.zero_mul,Nat.mul_succ 2 t] at head
  have single : Aug 1 (2*d+2*t) 2 0 (2*d-4+(2*t+2)) 0 (d+t+1) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-4) (by omega) single
  have full := split_first (α:=2*d-4) (r₁:=2*t+2) (r₂:=0) head tail
  refine ⟨2*d-4,2*t+2+(2*d-4)*(d+t+1),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t+1)) (show 2*d-4+4=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+(2*d-4)=2*d+2*t-2 by omega] at full

/-- An extra point on a width-two strip corrects the parity. -/
theorem odd {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t+1) := by
  have one : Aug 2 (2*d+2*t) 2 0 (2*d-2+(2*t+1)) 0 (2*d+2*t+1) := by
    have base := empty_pair (n:=d+t) (by omega)
    rwa [Nat.mul_add,show 2*d+2*t-1=2*d-2+(2*t+1) by omega] at base
  have tail := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=0)
    (α:=2*d-2+(2*t+1)) (β:=0) (γ:=2*d+2*t+1) (n:=d-2) (by omega) (by simpa using one)
  rw [Nat.zero_mul] at tail
  have full := split_first (α:=2*d-2) (r₁:=2*t+1) (r₂:=0)
    (odd_rectangle (by omega : 1≤d) ht) tail
  refine ⟨2*d-2,d+2*t+1+(2*d+2*t+1)*(d-2),by omega,?_,?_⟩
  · have p := congrArg ((2*d+2*t+1)*·) (show d-2+2=d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+2*(d-2)=2*d+2*t-2 by omega] at full

/-- A single width-three strip suffices when the whole width is odd. -/
theorem triple {d t : ℕ} (hd : 6 ≤ d) : Strip d t 3 (3*t+3) := by
  have single : Aug 1 (2*d+2*t) 3 0 (3*d-6+(3*t+3)) 0 (d+t+1) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-4) (by omega) single
  have full := split_first (α:=3*d-6) (r₁:=3*t+3) (r₂:=0)
    (third_rectangle (by omega : 2≤d)) tail
  refine ⟨3*d-6,t+1+(2*d-4)*(d+t+1),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t+1)) (show 2*d-4+4=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+(2*d-4)=2*d+2*t-2 by omega] at full

end CriticalTensor.GapTransfers.EvenPanels

namespace CriticalTensor.GapTransfers.EvenPanels

open CriticalAugmented

/-- The two surviving diagonal fibers off the first block. -/
def diag : Masked.Mask := fun _ j k => j < 2 && j == k

private theorem single (d t : ℕ) (ht : 1 ≤ t) :
    Masked.Aug diag 1 (2*d+2*t) 2 0 (2*(d+2*t)-2) 0 d := by
  apply Masked.matrix_leaf
  let T := Fin (2*d+2*t-0-d) × Fin (2-0-0)
  let free (p : T) := diag 0 p.1.val p.2.val = false
  let f : Fin 2 → {p : T // ¬ free p} :=
    fun j => ⟨(⟨j.val,by omega⟩,j),by simp [free,diag]; omega⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun t => t.val.2) h
  have paired := Fintype.card_le_of_injective f inj
  have total := Fintype.card_subtype_compl free
  change Fintype.card {p : T // free p} ≤ 2*(d+2*t)-2
  simp only [T,Fintype.card_prod,Fintype.card_fin] at paired total ⊢
  omega

private theorem many {d t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    Masked.Aug diag n (2*d+2*t) 2 0 (2*(d+2*t)-2) 0 (n*d) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using single d t ht
  | succ n _ ih =>
    rw [Nat.succ_mul n d]
    exact Masked.split_first (s:=diag) (α:=2*(d+2*t)-2) (r₁:=0) (r₂:=0)
      (β₁:=0) (β₂:=0) (γ₁:=n*d) (γ₂:=d) ih (single d t ht)

/-- The constant two in the first equality accounts for the two
diagonal fibers, each counted only in the first strip. -/
def Panel (d t w r : ℕ) : Prop :=
  ∃ p g, p+2*r+2=(d+2*t)*w ∧ g+r=d*(2*d+2*t-2) ∧
    Masked.Aug diag (2*d+2*t-2) (2*d+2*t) w r p 0 g

private theorem start {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Panel d t 2 0 :=
  ⟨2*(d+2*t)-2,(2*d+2*t-2)*d,by omega,by ring,many ht (by omega)⟩

private theorem append {d t w r n s : ℕ} (left : Panel d t w r)
    (right : Strip d t n s) (cap : r+s ≤ d*(2*d+2*t-2)) : Panel d t (w+n) (r+s) := by
  obtain ⟨α,γ,x,y,h⟩ := left
  obtain ⟨p,g,u,v,part⟩ := right
  let k := d*(2*d+2*t-2)-(r+s)
  refine ⟨α+p,k,?_,by dsimp [k];omega,?_⟩
  · rw [mul_add (d+2*t) w n]
    omega
  · rw [show γ=k+s by dsimp [k];omega] at h
    rw [show g=k+r by dsimp [k];omega] at part
    exact Masked.split_third (s:=diag) (γ:=k) (r₁:=r) (r₂:=s)
      (β₁:=0) (β₂:=0) h (Masked.ordinary part)

private theorem chain {d t w r n s : ℕ} (left : Panel d t w r)
    (right : Strip d t n s) (k : ℕ) (cap : r+s*k ≤ d*(2*d+2*t-2)) :
    Panel d t (w+n*k) (r+s*k) := by
  induction k with
  | zero => simpa using left
  | succ k ih =>
    rw [Nat.mul_succ s k] at cap
    rw [Nat.mul_succ n k,Nat.mul_succ s k,← Nat.add_assoc,← Nat.add_assoc]
    exact append (ih (by omega)) right (by omega)

private theorem assemble {d t w r : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t)
    (width : d/2+2*t+3 ≤ w) (price : r=t*w+d/2) (cap : r ≤ d*(2*d+2*t-2)) :
    Panel d t w r := by
  let a := w%2
  let b := (d/2+2*t-3*a)%2
  let j := (d/2+2*t-3*a-b)/2
  let i := (w-2-3*a-2*b-2*j)/2
  have fit : 2+3*a+2*b+2*i+2*j=w := by dsimp [i,j,b,a];omega
  have extra : 3*a+b+2*j=d/2+2*t := by dsimp [j,b,a];omega
  have count : 0+(3*t+3)*a+(2*t+1)*b+2*t*i+(2*t+2)*j=r := by
    nlinarith only [congrArg (t*·) fit, extra, price]
  have p := chain (start hd ht) (triple hd) a (by omega)
  have q := chain p (odd hd ht) b (by omega)
  have z := chain q (plain hd ht) i (by omega)
  have result := chain z (paired hd ht) j (by omega)
  rwa [fit,count] at result

/-- All ordinary strips used in the panel have width at most three.
Both parity bits are supplied by the two exceptional strip types. -/
theorem panel {d t y : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d)
    (de : d%2=0) (area : 2*t*y+5*d=4*d*d+2) :
    Panel d t (y+2-2*t) ((d-t)*(2*d+2*t-2)+1) := by
  let L := 2*d+2*t-2
  have hL : L+2=2*d+2*t := by dsimp [L];omega
  have size : 4*t+d/2+1 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    have bound := Nat.mul_le_mul fit (show 4*t+d/2+1 ≤ 2*d+d/2+1 by omega)
    have aux := congrArg (d*·) (show 2*(d/2)=d by omega)
    nlinarith only [bound,aux,area,hd,Nat.mul_le_mul_right d hd]
  apply assemble hd ht (by omega)
  · have uw := congrArg (t*·) (show y+2-2*t+2*t=y+2 by omega)
    have pay := congrArg (·*L) (show d-t+t=d by omega)
    change (d-t)*L+1=_
    nlinarith only [area,uw,pay,congrArg (d*·) hL,congrArg (t*·) hL,show 2*(d/2)=d by omega]
  · change (d-t)*L+1 ≤ d*L
    have count := congrArg (·*L) (show d-t+t=d by omega)
    have pos := Nat.mul_pos ht (show 0<L by omega)
    rw [Nat.add_mul] at count
    omega

end CriticalTensor.GapTransfers.EvenPanels

/- # A two-axis panel reduction for every even shift

Write A=2d+2t, L=A−2 and H=4d+2t+y−5. Choose q and X so that
H=X+qL and write d+t=qt+p. Remove q identical panels on the first
axis and q−2 wide panels on the last axis. What remains has dimensions
X, A and X+3, with pX−2 ordinary points. At t=4 and d=8l+2,
the choice q=2l+1 gives p=2 and X=7l+2. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace EvenPanels

private theorem attach {w A L X r α γ R U V q : ℕ} (hx : 0 < X)
    (core : Masked.Aug Masked.firstMask X A w r (α+q*R) 0 γ)
    (block : Masked.Aug diag L A w R U 0 V)
    (sum : U+R=α+q*R+r) :
    Masked.Aug Masked.firstMask (X+q*L) A w (r+q*R) α 0 (γ+q*V) := by
  induction q generalizing α with
  | zero => simpa using core
  | succ q ih =>
    rw [Nat.succ_mul q R] at core sum
    have eq : α+R+q*R=α+(q*R+R) := by omega
    have left := ih (α:=α+R) (by rwa [eq]) (by omega)
    have mask : (fun i j k => Masked.firstMask (X+q*L+i) j k) = diag := by
      funext i j k
      simp [Masked.firstMask,diag,show X ≠ 0 by omega]
    have e : U=α+(r+q*R) := by omega
    have result := Masked.split_first (s:=Masked.firstMask)
      (a₁:=X+q*L) (a₂:=L) (b:=A) (c:=w) (α:=α)
      (r₁:=r+q*R) (r₂:=R) (β₁:=0) (β₂:=0) (γ₁:=γ+q*V) (γ₂:=V)
      left (by rw [mask,← e];exact block)
    simpa only [Nat.succ_mul q,← Nat.add_assoc] using result

/-- State after the repeated first-axis panels have been removed. -/
def Middle (d t y q X : ℕ) : Prop :=
  let L := 2*d+2*t-2
  let R := (d-t)*L+1
  Masked.Aug Masked.firstMask X (2*d+2*t) (y+2-2*t) ((d-t)*X-q)
    (2*d-(d/2+3*t)+q*R) 0 (t*X+q-1)

theorem of_middle {d t y q X : ℕ}
    (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (hx : 0 < X) (cut : X+q*(2*d+2*t-2)=4*d+2*t+y-5)
    (room : q ≤ (d-t)*X) (core : Middle d t y q X) : EvenRest d t y := by
  let h := 4*d+2*t+y-5
  let w := y+2-2*t
  let L := 2*d+2*t-2
  let R := (d-t)*L+1
  let α := 2*d-(d/2+3*t)
  let γ := t*X+q-1
  obtain ⟨de,_,hh,cost,ok⟩ := even_shift_count (by omega : 3 ≤ d) ht (by omega) area
  obtain ⟨u,v,head,tail,block⟩ := panel hd ht fit de area
  change X+q*L=h at cut
  change u+2*R+2=(d+2*t)*w at head
  change v+R=d*L at tail
  change d/2+3*t+(t*h-1)=(d+t)*L at cost
  have ample : 2*t ≤ y := by
    by_contra! short
    have upper := Nat.mul_le_mul fit (short.le.trans fit)
    nlinarith only [upper,area,Nat.mul_le_mul_right d hd]
  have width : w+2*L=h+3 := by dsimp [w,h,L];omega
  have dt : d-t+t=d := by omega
  have slots : (d-t)*X-q+q*R=(d-t)*h := by
    rw [← cut]
    dsimp only [R]
    nlinarith only [Nat.sub_add_cancel room]
  have count : γ+q*v=t*h-1 := by
    have lv : v+1=t*L := by
      dsimp only [R] at tail
      nlinarith only [tail, congrArg (·*L) dt]
    have g : γ+1=t*X+q := by dsimp only [γ];have := Nat.mul_pos ht hx;omega
    have all : γ+q*v+1=t*h := by
      rw [← cut]
      nlinarith only [g,congrArg (q*·) lv]
    omega
  have price : u+R=α+q*R+((d-t)*X-q) := by
    rw [Nat.add_assoc, Nat.add_comm (q*R),slots]
    have va : α+(d/2+3*t)=2*d := Nat.sub_add_cancel (ok.mpr fit)
    have eqR : R=(d-t)*L+1 := rfl
    have size : L+2=2*d+2*t := by dsimp [L];omega
    have th : 1 ≤ t*h := Nat.mul_pos ht (by omega)
    nlinarith only [cost, Nat.sub_add_cancel th, head, va, eqR, size, de,
      show 2*(d/2)=d by omega,congrArg ((d+2*t)*·) width,
      congrArg (·*h) dt,congrArg (·*L) dt]
  have result := attach (q:=q) (r:=(d-t)*X-q) (α:=α) (γ:=γ)
    (w:=w) (A:=2*d+2*t) (L:=L) (R:=R) hx core block price
  rw [cut,slots,count] at result
  exact result

end EvenPanels
end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- A core after both repetitions. The remaining point count has
slope p and the two nonzero fiber counts are complementary. -/
def ShiftCore (d t p X : ℕ) : Prop :=
  Masked.Aug Masked.firstMask X (2*d+2*t) (X+3) (p*X-2)
    ((d+t-p)*X+3*t+5*(d/2)) 0 ((d-p)*X+1)

namespace EvenPanels

private theorem repeat_last {d t X w r α γ m n : ℕ}
    (ht : 1 ≤ t) (hd : t+2 ≤ d) (hx : 5 ≤ X)
    (space : 5*t-4 ≤ (X-5)*((d-t)/2))
    (count : m+(t*X-1)=(d+t)*(2*d+2*t-2))
    (core : Masked.Aug Masked.firstMask X (2*d+2*t) w r α 0 (γ+n*(t*X-1)))
    (room : γ+(r+n*(t*X-1))=(d-t)*X+(t*X-1)) :
    Masked.Aug Masked.firstMask X (2*d+2*t) (w+n*(2*d+2*t-2)) (r+n*(t*X-1)) (α+n*m) 0 γ := by
  induction n generalizing γ with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n (t*X-1)] at core room
    have eq : γ+(t*X-1)+n*(t*X-1)=γ+(n*(t*X-1)+(t*X-1)) := by omega
    have left := ih (γ:=γ+(t*X-1)) (by rwa [eq]) (by omega)
    have right := wide_even_shift_of_room ht hd hx space (w+n*(2*d+2*t-2)) count
    rw [show (d-t)*X=γ+(r+n*(t*X-1)) by omega] at right
    have joined := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
      (r₁:=r+n*(t*X-1)) (r₂:=t*X-1) (β₁:=0) (β₂:=0) left right
    simpa only [Nat.succ_mul n,← Nat.add_assoc] using joined

end EvenPanels

/-- Remove q first-axis panels followed by q−2 last-axis panels.
The capacity hypothesis is the sharper form of the wide-panel test. -/
theorem shift_core_of_room {d t y q X p : ℕ}
    (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (reps : 2 ≤ q) (hp : 1 ≤ p) (divide : d+t=q*t+p)
    (cut : X+q*(2*d+2*t-2)=4*d+2*t+y-5) (hx : 5 ≤ X)
    (space : 5*t-4 ≤ (X-5)*((d-t)/2)) (core : ShiftCore d t p X) : EvenRest d t y := by
  let h := 4*d+2*t+y-5
  let L := 2*d+2*t-2
  let R := (d-t)*L+1
  let α := 2*d-(d/2+3*t)
  let n := q-2
  let γ := t*X+q-1
  let m := d/2+3*t+t*(q*L)
  obtain ⟨de,dt,hh,cost,ok⟩ := even_shift_count (by omega : 3 ≤ d) ht (by omega) area
  change X+q*L=h at cut
  change d/2+3*t+(t*h-1)=(d+t)*L at cost
  have hpos : 1 ≤ t*h := Nat.mul_pos ht (by omega)
  have xpos : 1 ≤ t*X := Nat.mul_pos ht (by omega)
  have count : m+(t*X-1)=(d+t)*L := by
    dsimp only [m]
    nlinarith only [cost,congrArg (t*·) cut,Nat.sub_add_cancel hpos,Nat.sub_add_cancel xpos]
  have nq : n+2=q := by dsimp [n];omega
  have width : X+3+n*L=y+2-2*t := by
    have hsize : h+5=4*d+2*t+y := by dsimp [h];omega
    have lsize : L+2=2*d+2*t := by dsimp [L];omega
    have eq := congrArg (·*L) nq
    rw [Nat.add_mul] at eq
    omega
  have psize : p+n*t=d-t := by
    have eq := congrArg (·*t) nq
    rw [Nat.add_mul] at eq
    omega
  have ps : 2 ≤ p*X := le_trans (show 2 ≤ X by omega) (Nat.le_mul_of_pos_left X hp)
  have pay : p*X-2+n*(t*X-1)+q=(d-t)*X := by
    nlinarith only [congrArg (·*X) psize,congrArg (n*·) (Nat.sub_add_cancel xpos),
      Nat.sub_add_cancel ps,nq]
  have bound : q ≤ (d-t)*X := by omega
  have rank : p*X-2+n*(t*X-1)=(d-t)*X-q := by omega
  have gt : γ+1=t*X+q := by dsimp [γ];omega
  have extra : γ+n*(t*X-1)=(d-p)*X+1 := by
    have high : t ≤ d := by omega
    have pt : p ≤ d := by omega
    nlinarith only [gt,pay,Nat.sub_add_cancel ps,
      congrArg (·*X) (Nat.sub_add_cancel high),congrArg (·*X) (Nat.sub_add_cancel pt)]
  have fibers : (d+t-p)*X+3*t+5*(d/2)+n*m=α+q*R := by
    have va : α+(d/2+3*t)=2*d := Nat.sub_add_cancel (ok.mpr fit)
    have dR : R=(d-t)*L+1 := rfl
    have total : m+t*X=R+2*t*L := by
      nlinarith only [count,Nat.sub_add_cancel xpos,dR,congrArg (·*L) (show d-t+t=d by omega)]
    have dq : d+t-p=q*t := by omega
    have dm : m=d/2+3*t+t*(q*L) := rfl
    nlinarith only [congrArg (·*X) dq,congrArg (·*m) nq,congrArg (q*·) total,
      va,dm,show 2*(d/2)=d by omega]
  have result := EvenPanels.repeat_last (n:=n) (w:=X+3) (r:=p*X-2) (γ:=γ)
    (α:=(d+t-p)*X+3*t+5*(d/2)) ht dt hx space count
    (by rw [extra];exact core) (by omega)
  change Masked.Aug Masked.firstMask X (2*d+2*t) (X+3+n*L) _ _ _ _ at result
  rw [width,rank,fibers] at result
  exact EvenPanels.of_middle hd ht fit area (by omega) cut bound result

/-- The height bound alone suffices when X is at least 5t+1. -/
theorem shift_core_implies_rest {d t y q X p : ℕ}
    (hd : 6 ≤ d) (ht : 1 ≤ t) (fit : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (reps : 2 ≤ q) (hp : 1 ≤ p) (divide : d+t=q*t+p)
    (cut : X+q*(2*d+2*t-2)=4*d+2*t+y-5) (big : 5*t+1 ≤ X)
    (core : ShiftCore d t p X) : EvenRest d t y := by
  apply shift_core_of_room hd ht fit area reps hp divide cut (by omega) _ core
  exact le_trans (by omega : 5*t-4 ≤ X-5)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < (d-t)/2))

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers

/-- At shifted side eight, choose 2l+1 copies, obtaining p=2 and
X=7l+2. The sharper capacity test also covers the case l=2. -/
theorem eight_linear_of_two {l y : ℕ} (hl : 2 ≤ l)
    (area : 2*4*y+5*(8*l+2)=4*(8*l+2)*(8*l+2)+2) (core : EightLinear l) :
    EvenRest (8*l+2) 4 y := by
  have cut : 7*l+2+(2*l+1)*(2*(8*l+2)+2*4-2)=4*(8*l+2)+2*4+y-5 := by
    rw [show 2*(8*l+2)+2*4-2=16*l+10 by omega]
    have eq : 7*l+2+(2*l+1)*(16*l+10)+5=4*(8*l+2)+2*4+y := by
      nlinarith only [area]
    omega
  have space : 5*4-4 ≤ (7*l+2-5)*((8*l+2-4)/2) :=
    le_trans (by decide : 5*4-4 ≤ 11*7) (Nat.mul_le_mul (by omega) (by omega))
  refine shift_core_of_room (d:=8*l+2) (t:=4) (q:=2*l+1) (X:=7*l+2) (p:=2)
    (by omega) (by decide) (by omega) area (by omega) (by decide) (by omega) cut
    (by omega) space ?_
  unfold ShiftCore
  rw [show 2*(8*l+2)+2*4=2*(8*l+2)+8 by omega,
    show 8*l+2+4-2=8*l+2+2 by omega]
  exact core

theorem eight_linear_implies_rest {l y : ℕ} (hl : 3 ≤ l)
    (area : 2*4*y+5*(8*l+2)=4*(8*l+2)*(8*l+2)+2) (core : EightLinear l) :
    EvenRest (8*l+2) 4 y :=
  eight_linear_of_two (by omega) area core

theorem eight_linear26 (core : CriticalAugmented.Masked.Aug CriticalAugmented.Masked.firstMask
    23 60 26 44 721 0 553) : EvenRest 26 4 322 :=
  eight_linear_implies_rest (l:=3) (y:=322) (by decide) (by decide) core

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers

theorem double_wide_cost {d x y : ℕ} (hx : 3 ≤ x) (hd : 3 ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let h := 4*d+x+y-5
    d+3*x+(x*h-2)=(2*d+x)*(2*d+x-2) ∧ (d+3*x ≤ 2*d ↔ 3*x ≤ d) := by
  intro h
  have height : h+5=4*d+x+y := by dsimp [h];omega
  have pos : 2 ≤ x*h := by nlinarith only [hx,show 1 ≤ h by omega]
  have width := congrArg ((2*d+x)*·) (show 2*d+x-2+2=2*d+x by omega)
  refine ⟨?_,by omega⟩
  nlinarith only [area,width,congrArg (x*·) height,Nat.sub_add_cancel pos]

end CriticalTensor.GapTransfers

/- # A single reduced core for either parity of the shift

For an even shifted side x = 2t the tall-panel construction takes
2⌊d/x⌋+1 panels. The resulting height and remainder agree with the
canonical odd-shift parameters. The area equation forces d even, so
the two formulas for the first-axis fiber count also agree.
-/

namespace CriticalTensor.GapTransfers

/-- The same reduced tensor is described by either fiber formula. -/
theorem shift_core_iff_odd_linear {d t p X : ℕ} (even : d%2=0) :
    ShiftCore d t p X ↔ OddLinear d (2*t) p X := by
  have cost : ((2*d+2*t-2*p)*X+3*(2*t)+5*d)/2=(d+t-p)*X+3*t+5*(d/2) := by
    rw [show 2*d+2*t-2*p=2*(d+t-p) by omega,Nat.mul_assoc 2]
    omega
  rw [ShiftCore,OddLinear,cost]

end CriticalTensor.GapTransfers

/- # Full middle width for an even shift

For x = 2t we divide by t and take one more panel than the quotient.
The remaining height X is at least 6p−3, where p is the residue.
The middle width X+3 or X+4 is raised to the original width 2d+2t.
The initial rows have height six or nine according to the parity of X.
-/

namespace CriticalTensor.GapTransfers

def fullHeight (d t y : ℕ) : ℕ :=
  4*d+2*t+y-5-(d/t+1)*(2*d+2*t-2)

def FullHead (d p X m h B t₀ : ℕ) : Prop :=
  PairHead B X (t₀+2*((B-2*d-t₀)/2)) p m m h

theorem full_bounds {d t y p X : ℕ} (ht : 1 ≤ t) (hd : 2*t ≤ d)
    (area : 2*t*y+5*d=4*d*d+2) (residue : p=d%t) (height : X=fullHeight d t y)
    (hp : 3 ≤ p) :
    let z := d/t+1
    let L := 2*d+2*t-2
    p < t ∧ 2*t+p ≤ d ∧ 3 ≤ z ∧ d+t=z*t+p ∧
    X+z*L=4*d+2*t+y-5 ∧ 6*p ≤ X+3 ∧ X+10 ≤ 2*d+2*t ∧
    2*t*X+3*(2*t)+4*p+d=2*p*(2*d+2*t)+2 := by
  intro z L
  let H := 4*d+2*t+y-5
  have small : p < t := residue ▸ Nat.mod_lt d ht
  have reps : 2 ≤ d/t := (Nat.le_div_iff_mul_le ht).mpr hd
  have div : d=d/t*t+p := by rw [Nat.mul_comm, residue];exact (Nat.div_add_mod d t).symm
  have initial : 2*t+p ≤ d := by
    have := Nat.mul_le_mul_right t reps
    omega
  have count : d+t=z*t+p := by dsimp only [z];rw [Nat.add_mul,one_mul];omega
  have budget : 2*t*H+d+6*t=(2*d+2*t)*L+2 := by
    have price := (double_wide_cost (by omega : 3 ≤ 2*t) (by omega) area).1
    change d+3*(2*t)+(2*t*H-2)=(2*d+2*t)*L at price
    have pos := Nat.mul_le_mul (by omega : 2 ≤ 2*t) (by dsimp [H];omega : 1 ≤ H)
    omega
  have size : L+2=2*d+2*t := by dsimp [L];omega
  have raw : 2*t*(6*p+z*L) < 2*t*(H+4) := by
    obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le initial
    nlinarith only [budget,eq,congrArg (p*·) eq,congrArg (·*L) count,
      congrArg (p*·) size,hp,Nat.mul_le_mul_right p hp,
      Nat.mul_le_mul_right r (show 1 ≤ 4*p by omega)]
  have high := Nat.lt_of_mul_lt_mul_left raw
  have cut : X+z*L=H := by
    change X=H-z*L at height
    omega
  have balance : 2*t*X+3*(2*t)+4*p+d=2*p*(2*d+2*t)+2 := by
    nlinarith only [budget,congrArg (·*L) count,congrArg (p*·) size,congrArg (t*·) cut]
  have upper : X+10 ≤ 2*d+2*t := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*t)
    nlinarith only [balance,initial,hp,
      Nat.mul_le_mul_right (2*d+2*t) (by omega : 2*p+2 ≤ 2*t)]
  exact ⟨small,initial,by dsimp [z];omega,count,cut,by omega,upper,balance⟩

/-- The linear core at the full-height parameters supplies the span. -/
theorem of_full_linear {d t y p X : ℕ} (ht : 1 ≤ t) (hd : 2*t ≤ d)
    (area : 2*t*y+5*d=4*d*d+2) (residue : p=d%t) (height : X=fullHeight d t y)
    (hp : 3 ≤ p) (core : OddLinear d (2*t) p X) :
    let a := 2*d+2*t
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  obtain ⟨_,initial,reps,count,cut,low,_,_⟩ := full_bounds ht hd area residue height hp
  have de := (even_shift_count (by omega : 3 ≤ d) ht (by omega) area).1
  have space : 5*t-4 ≤ (X-5)*((d-t)/2) := by
    have pay := Nat.mul_le_mul_right ((d-t)/2) (by omega : 10 ≤ X-5)
    omega
  apply of_even_rest (by omega) ht hd area
  exact shift_core_of_room (by omega) ht hd area (by omega) (by omega)
    count cut (by omega) space ((shift_core_iff_odd_linear de).mpr core)


private theorem full_shift {d t B X p m h t₀ q : ℕ}
    (ht : 5 ≤ t) (hd : 2*t+p ≤ d) (hp : 3 ≤ p)
    (low : 6*p ≤ X+3) (high : X+10 ≤ 2*d+2*t)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1)
    (index : q=(B-2*d-t₀)/2) :
    let T := t₀+2*q
    B%2=T%2 ∧ B ≤ 2*d+T ∧ T ≤ 2*t ∧ T+2*p ≤ B ∧ q ≤ (X-27)/6 ∧
      (m+m)*((X-h)/2) ≤ h*((B-T-2*p)/2)+1 := by
  have choices : (q=0 ∧ B ≤ 2*d+t₀) ∨ B=2*d+t₀+2*q := by omega
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  rcases mode with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> rcases choices with e|e <;> omega

private theorem full_data {T X p m h B : ℕ}
    (low : 6*p ≤ X+3) (hp : 3 ≤ p) (large : 7 ≤ T) (odd : T%2=1)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) :
    4*p ≤ X ∧ 4*p ≤ B ∧ m ≤ 2*p ∧ 4 ≤ 2*p-m ∧ 4 ≤ T-m ∧
    ((T-m)%2=0 ∨ (2*p-m)%2=0) ∧ (X+3-(2*p-m))%2=0 ∧
    m*(B-2)+2=m*(X+3) ∧ 1 ≤ h ∧ X=h+2*((X-h)/2) := by
  rcases mode with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem full_pair_small_limits {d t y p X m h B t₀ : ℕ}
    (ht : 5 ≤ t) (hd : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (residue : p=d%t) (height : X=fullHeight d t y) (hp : 3 ≤ p)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1) :
    let q := (B-2*d-t₀)/2
    15 ≤ X ∧ q ≤ (X-27)/6 ∧ t₀+2*q+2*p ≤ B ∧
      (m+m)*((X-h)/2) ≤ h*((B-(t₀+2*q)-2*p)/2)+1 ∧ 6*p ≤ X+3 := by
  intro q
  obtain ⟨less,first,_,_,_,low,high,_⟩ :=
    full_bounds (by omega) hd area residue height (by omega)
  obtain ⟨_,_,_,cost,budget,room⟩ :=
    full_shift (q:=q) (by omega) first (by omega) low high mode width lo hi odd rfl
  exact ⟨by omega,budget,cost,room,low⟩

/-- The full-width initial rows supply the linear interpolation. -/
theorem full_linear {d t y p X m h B t₀ : ℕ}
    (ht : 5 ≤ t) (hd : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (residue : p=d%t) (height : X=fullHeight d t y) (hp : 3 ≤ p)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1)
    (head : FullHead d p X m h B t₀) : OddLinear d (2*t) p X := by
  let q := (B-2*d-t₀)/2
  let T := t₀+2*q
  obtain ⟨_,first,_,_,_,low,high,balance⟩ :=
    full_bounds (by omega) hd area residue height hp
  obtain ⟨par,cap,limit,cost,_,room⟩ :=
    full_shift (q:=q) ht first hp low high mode width lo hi odd rfl
  obtain ⟨tall,wide,hu,hr,hk,even,pad,eq,hh,split⟩ :=
    full_data (T:=T) low hp (by dsimp [T];omega) (by dsimp [T];omega) mode width
  have block := general_block (by omega) hu (by omega) hr hk cost (by omega)
    (by omega) even (.inl pad) eq par
  exact pair_reassemble_free (by omega) wide tall par cap limit cost hu hh split room
    balance block head

theorem full_pair_small {d t y p X m h B t₀ : ℕ}
    (ht : 5 ≤ t) (hd : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (residue : p=d%t) (height : X=fullHeight d t y) (hp : 3 ≤ p)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1)
    (head : FullHead d p X m h B t₀) :
    let a := 2*d+2*t
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  exact of_full_linear (by omega) hd area residue height hp
    (full_linear ht hd area residue height hp mode width lo hi odd head)

theorem full_pair_limits {d t y p X m h B t₀ : ℕ}
    (ht : 1 ≤ t) (hd : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (residue : p=d%t) (height : X=fullHeight d t y) (hp : 5 ≤ p)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1) :
    let q := (B-2*d-t₀)/2
    27 ≤ X ∧ q ≤ (X-27)/6 ∧ t₀+2*q+2*p ≤ B ∧
      (m+m)*((X-h)/2) ≤ h*((B-(t₀+2*q)-2*p)/2)+1 ∧ 6*p ≤ X+3 := by
  intro q
  obtain ⟨less,first,_,_,_,low,high,_⟩ :=
    full_bounds (by omega) hd area residue height (by omega)
  obtain ⟨_,_,_,cost,budget,room⟩ :=
    full_shift (q:=q) (by omega) first (by omega) low high mode width lo hi odd rfl
  exact ⟨by omega,budget,cost,room,low⟩

theorem full_pair {d t y p X m h B t₀ : ℕ}
    (ht : 1 ≤ t) (hd : 2*t ≤ d) (area : 2*t*y+5*d=4*d*d+2)
    (residue : p=d%t) (height : X=fullHeight d t y) (hp : 5 ≤ p)
    (mode : m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1)
    (width : B=X+2+m) (lo : 7 ≤ t₀) (hi : t₀ ≤ 9) (odd : t₀%2=1)
    (head : FullHead d p X m h B t₀) :
    let a := 2*d+2*t
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have less : p < t := residue ▸ Nat.mod_lt d ht
  exact full_pair_small (by omega) hd area residue height (by omega) mode width lo hi odd head

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsEven28
open CriticalAugmented

private theorem my (b c y : ℕ) :
    Aug 1 b c 0 (b*(c-y)) y 0 := matrix_leaf (by simp)

private theorem mz (b c z : ℕ) :
    Aug 1 b c 0 ((b-z)*c) 0 z := matrix_leaf (by simp)

private theorem mr (b c : ℕ) :
    Aug 1 b c 1 ((b-1)*(c-1)) 0 0 := matrix_leaf (by simp)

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
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g
abbrev a:=@A 0
abbrev b:=@J 0
abbrev c:=@B 0
abbrev d:=@K 0
abbrev e:=@I 0
abbrev f:=@C 0
abbrev g:=@D 0
abbrev h:=@F 0

lemma gW:M 1 19 4 0 34 0 0 1 0 0 0:=P rfl
lemma gX:M 2 1 2 0 0 2 0 1 1 0 0:=Q rfl
lemma gY:M 2 1 2 0 0 2 0 1 1 1 0:=Q rfl
lemma gZ:M 3 2 1 0 0 0 3 1 3 0 0:=R rfl
lemma g0:M 3 2 1 0 0 0 3 1 3 0 1:=R rfl
abbrev aV:=mr 2 2
abbrev aK:=mz 2 2 2
abbrev aN:=X 0 0 0 aK (V aK)
abbrev cI:=Z 2 0 0 aN (U aN)
abbrev bO:=f aV cI
abbrev a7:=mz 4 5 3
abbrev cJ:=a a7 (a a7 a7)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aH:=f aN aD
abbrev cK:=mr 2 5
abbrev cL:=B 1 cK cK
abbrev aL:=mz 3 3 2
abbrev aA:=mz 2 3 1
abbrev aC:=G 0 aA aD
abbrev cM:=E 0 (L 2 aH cL) (g (my 3 5 3) (f aL (Z 3 0 0 (V (U aC)) (U (V (U aC))))))
lemma g3:M 1 19 4 0 34 0 10 1 6 0 0:=P rfl
lemma g4:M 1 2 8 0 0 0 0 1 0 0 4:=P rfl
abbrev cN:=mz 6 8 2
abbrev aE:=my 2 6 3
abbrev a8:=c aE aE
abbrev aW:=h aH a8
abbrev cO:=L 0 aW aW
abbrev aF:=my 2 4 2
abbrev cP:=c aF aF
abbrev aX:=h cP aH
abbrev bP:=my 2 10 5
abbrev aM:=mr 2 3
abbrev cQ:=B 1 aM aM
abbrev a9:=D 2 aM cQ
abbrev cR:=C 3 aA a9
abbrev cS:=C 3 aA cR
abbrev cT:=C 3 aA cS
abbrev cU:=L 3 (h aX (c bP bP)) (h cT (a (mz 3 13 3) (my 3 13 13)))
abbrev cV:=A 3 cU cU
lemma g8:M 2 1 3 0 1 2 0 1 7 0 0:=Q rfl
lemma g9:M 2 2 1 0 0 0 2 1 7 1 1:=R rfl
abbrev bQ:=mz 2 6 1
abbrev cW:=c bQ bQ
abbrev cX:=g aE cW
abbrev cY:=mz 3 10 1
abbrev cZ:=a (mz 3 4 3) (my 3 4 4)
abbrev aO:=my 3 4 2
abbrev bA:=H 0 cR (a aO aO)
abbrev c0:=Z 1 0 3 (V cZ) bA
abbrev c1:=mz 9 10 3
lemma kD:M 9 19 12 25 85 0 22 1 0 0 0:=I 8 (K 12 (e (I 5 gW (J 4 (b (b (K 1 (e (b gX gY) (d gZ g0)) (N (U (V bO)))) (N (U (V (ml 4 5 0 5 4 0))))) (N (V (U (E 0 cJ cJ))))) (N (V (U (H 2 cM cM)))))) g3) (I 12 (b (b (e g4 (N (mz 2 8 2))) (N (a cN cN))) (N (V (L 0 cO cO)))) (N (V (B 6 cV cV))))) (K 6 (b (b (J 2 g8 (K 1 (N (V (U aV))) (K 1 g9 (N (V (U aV)))))) (N (V cX))) (N (V (a cY cY)))) (N (V (Z 0 6 0 (V (D 6 (my 2 9 6) (L 3 c0 c0))) (a c1 c1)))))
lemma hD:M 3 1 3 0 0 1 2 1 0 2 0:=Q rfl
lemma hE:M 3 1 3 0 0 1 2 1 0 3 0:=Q rfl
lemma hF:M 3 1 3 0 0 1 2 1 0 4 0:=Q rfl
lemma hG:M 1 3 3 0 3 0 0 1 0 5 0:=P rfl
abbrev bR:=my 2 6 5
abbrev aB:=mz 2 2 1
abbrev aP:=Z 2 0 0 (U (V (U aB))) aN
abbrev bB:=mz 5 5 4
abbrev aQ:=mz 2 5 1
abbrev aY:=g aQ (g aQ aH)
abbrev c2:=G 0 aQ aY
abbrev c3:=c (my 5 6 5) (f (mz 5 5 2) (a bB (a bB (X 5 0 0 bB (V c2)))))
abbrev aG:=mz 6 7 3
abbrev aZ:=h aD cP
abbrev bS:=L 0 aZ (L 0 aZ aZ)
abbrev c4:=a aG (a aG bS)
lemma kE:M 9 6 12 0 26 25 21 1 0 2 0:=d (e (d (b hD (b hE (b hF (e hG (N aC))))) (N (V (U (c bR (h aP aP)))))) (N (V (U c3)))) (N (U (V (f aG (f aG (G 0 aG (c aG (a aG c4))))))))
lemma hJ:M 1 6 2 0 0 0 0 1 0 2 0:=P rfl
abbrev bT:=my 3 6 4
abbrev c5:=H 0 aC aC
abbrev c6:=my 5 6 3
abbrev a0:=L 0 aH aH
abbrev bU:=a c6 (H 0 aH a0)
abbrev bV:=mz 6 7 2
abbrev c7:=a bV bV
abbrev bC:=mz 3 3 1
abbrev bD:=mz 3 3 3
abbrev aJ:=a bD (X 0 0 0 (V bD) bD)
abbrev bE:=Z 6 0 0 (U (V (U bC))) aJ
abbrev a1:=mz 2 4 1
abbrev a2:=c a1 aF
abbrev bF:=mz 4 4 1
abbrev c8:=a bF bF
abbrev c9:=f a2 c8
lemma kF:M 9 6 12 0 38 25 12 1 0 2 0:=d (e (d (e hJ (N (V cW))) (N (V (U (a bT c5))))) (N (V (U (E 0 bU bU))))) (N (U (V (f bV (G 0 c7 (c c7 (E 0 (H 0 bE bE) (c c9 c9))))))))
lemma hK:M 1 9 6 0 36 0 1 1 0 0 2:=P rfl
abbrev aR:=H 0 aD aD
abbrev bW:=D 1 bR (f aM (f aA aR))
abbrev dA:=D 1 bR bW
abbrev bX:=mz 5 5 3
abbrev dB:=G 0 aQ a0
abbrev dC:=my 3 12 4
abbrev dD:=Z 6 0 0 (U (V (U bC))) bE
abbrev dE:=E 0 dD dD
abbrev dF:=Z 0 2 0 (V (g (Z 1 2 0 (V cQ) (a (mz 3 5 3) (my 3 5 5))) (f (f aP (X 6 0 0 (V bC) bC)) (a bX dB)))) (g (a dC dC) (h dE dE))
lemma kG:M 9 19 6 6 64 0 41 1 0 0 2:=I 4 (J 2 (e hK (N (V (mz 6 9 2)))) (N (V (H 1 dA dA)))) (N (V (U (A 2 dF dF))))
lemma dG:M 3 3 1 0 1 0 4 1 0 0 2:=R rfl
lemma hO:M 3 3 1 0 0 1 4 1 0 0 3:=R rfl
lemma bY:M 3 3 1 0 1 0 4 1 0 0 4:=R rfl
lemma bZ:M 3 3 1 0 0 1 4 1 0 0 5:=R rfl
lemma dH:M 3 3 1 0 1 0 4 1 0 0 6:=R rfl
lemma dI:M 3 3 1 0 0 1 4 1 0 0 7:=R rfl
abbrev dJ:=my 3 6 5
abbrev b0:=c bQ aE
abbrev dK:=my 2 3 0
abbrev aS:=h aD (c dK dK)
abbrev dL:=c b0 aS
abbrev a3:=mz 6 6 4
abbrev bG:=c aA aA
abbrev bH:=Z 2 0 0 (U bG) bG
abbrev dM:=Z 0 0 3 (V aD) a9
abbrev dN:=C 3 aA dM
abbrev dO:=X 3 0 0 aL (V aC)
abbrev dP:=g dN (h dO dO)
abbrev dQ:=D 3 aE (D 3 aE cT)
abbrev b1:=A 3 a3 (A 3 a3 (X 9 0 3 a3 (V (G 3 aE dQ))))
lemma kH:M 9 19 6 15 38 0 32 1 0 0 2:=I 12 (J 3 (b (b (d dG (d hO (d bY (d bZ (d dH dI))))) (N (U dJ))) (N bU)) (N (V (A 3 (my 6 10 5) (H 3 dL (D 3 b0 bA)))))) (N (V (U (F 6 (Z 6 0 6 (V (U (a a3 (a a3 (L 0 bH (Y 3 0 0 bH (U b0))))))) (U (V (U (B 3 dP dP))))) (E 3 b1 b1)))))
abbrev aT:=Z 3 0 0 (V aD) aR
abbrev dR:=f aT (a aG (a aG aG))
lemma kI:M 9 6 6 0 18 6 21 1 0 2 2:=(N (U (V (c dR dR))))
abbrev dS:=Z 6 0 0 (U aJ) (h aJ aJ)
abbrev dT:=c dS dS
lemma kJ:M 9 6 6 0 24 6 12 1 0 2 2:=(N (U (V (c dT dT))))
abbrev b2:=f aA aC
abbrev dU:=a (my 3 4 3) b2
abbrev dV:=H 0 dU dU
lemma kK:M 9 6 6 0 12 15 21 1 0 2 2:=(N (U (V (Z 12 0 0 (U (V (U (c dV dV)))) (V (U c3))))))
abbrev dW:=c (my 3 6 3) aT
abbrev dX:=Z 9 0 0 (V (Z 0 0 0 (U (V (U aJ))) (V (U aJ)))) (H 0 dW dW)
lemma kL:M 9 6 6 0 18 15 12 1 0 2 2:=(N (U (V (U (c dX dX)))))
lemma hS:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma dY:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma hT:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma hU:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev dZ:=d hT (e hU (N aB))
lemma hV:M 1 6 4 0 12 0 0 1 0 3 0:=P rfl
abbrev d0:=my 4 6 3
lemma hW:M 1 12 4 0 24 0 0 1 0 9 0:=P rfl
lemma hY:M 1 2 2 0 0 0 0 1 0 0 4:=P rfl
abbrev b3:=c a1 a1
abbrev d1:=mr 2 6
abbrev d2:=B 1 d1 d1
lemma hZ:M 1 21 2 0 20 0 9 1 0 0 6:=P rfl
lemma h1:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma h2:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev d3:=b h1 h2
lemma h3:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma h4:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
abbrev d4:=b h3 h4
lemma h5:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma h6:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev aU:=mz 2 7 1
abbrev b4:=mz 4 4 3
abbrev d5:=my 2 5 3
abbrev a4:=mr 2 4
abbrev d6:=B 1 a4 a4
abbrev d7:=D 2 d5 (Z 0 0 2 (U (V (U aB))) d6)
abbrev d8:=D 2 d5 d7
abbrev d9:=Z 0 0 4 (V (U (a b4 b4))) (U (B 2 d8 d8))
abbrev eA:=X 12 0 0 (V bF) c8
abbrev eB:=E 0 eA eA
abbrev eC:=g (my 4 7 6) (Z 12 0 0 (U (V (U bF))) eB)
abbrev eD:=a aL aL
abbrev eE:=G 0 aM aD
abbrev eF:=my 3 7 4
abbrev eG:=f aA aT
abbrev eH:=g eF (c eF eG)
abbrev eI:=H 0 (A 5 (mz 5 7 4) (D 2 (Z 0 0 3 (V aD) dM) (F 2 (Y 3 0 0 (U (V aL)) (U eD)) (E 1 eE eE)))) (c eH eH)
lemma kM:M 9 21 8 21 47 0 33 1 0 0 0:=I 18 (K 1 (K 2 (b (b (d hS (b dY dZ)) (e hV (N (V d0)))) (e hW (N (V (my 4 12 6))))) (J 2 (b (e hY (N (V aK))) (N (V (Z 2 0 0 b3 (U b3))))) (N (V (Z 0 0 2 (c aQ aQ) (U d2)))))) (I 1 hZ (N (V (ml 2 21 1 19 1 0))))) (J 10 (d (J 8 (d (e d3 (e d4 (b h5 h6))) (N (U (V (U (c aU aU)))))) (N (V (U (H 4 d9 d9))))) (N (V (U (H 0 eC eC))))) (N (V (B 5 eI eI))))
lemma h9:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
lemma iA:M 1 2 2 0 0 0 0 1 0 4 0:=P rfl
lemma iB:M 1 2 4 0 4 0 0 1 0 6 0:=P rfl
abbrev eJ:=b (d (e h9 (N aK)) (N (U aN))) (b (d (e iA (N aK)) (N (U aN))) (e iB (N a1)))
abbrev eK:=mz 4 6 3
abbrev eL:=f aA eG
abbrev eM:=c (my 3 8 5) eL
abbrev eN:=c eM eM
lemma kN:M 9 6 8 0 14 21 21 1 0 2 0:=e (d (e eJ (N (V (my 4 6 4)))) (N (V (a eK (L 0 aS aS))))) (N (c eN eN))
abbrev bI:=my 2 4 4
abbrev b5:=f bI a0
abbrev bJ:=my 7 8 5
lemma kO:M 9 6 8 0 22 21 12 1 0 2 0:=e (d eJ (N (V b5))) (N (U (a bJ (a bJ (a bJ (a bJ (f aU (G 0 aU bS))))))))
lemma iE:M 2 4 1 0 0 1 2 1 0 0 2:=R rfl
lemma iF:M 1 4 5 0 10 0 0 1 0 0 3:=P rfl
abbrev b6:=mz 4 5 2
abbrev b7:=Z 2 0 0 (U (V (U aB))) (V (U aB))
abbrev b8:=my 3 6 2
abbrev eO:=a bX bX
abbrev eP:=G 0 (g (Z 1 0 0 (U (V b7)) a2) (a b8 b8)) (E 0 dB (a eO eO))
abbrev a5:=mz 3 9 1
abbrev eQ:=a a5 a5
abbrev b9:=my 3 5 0
abbrev eR:=c b9 (a b9 b9)
abbrev eS:=Z 0 0 0 eR (U (E 0 aJ aJ))
abbrev eT:=L 0 (f a9 (c a5 eQ)) (L 0 eS eS)
lemma kP:M 9 21 6 6 70 0 48 1 0 0 2:=J 6 (e (b (d iE (e iF (N b6))) (N (G 0 aS dL))) (N (V (U (E 0 eP eP))))) (N (V (U (A 3 eT eT))))
lemma iG:M 1 2 6 0 0 0 0 1 0 0 2:=P rfl
abbrev eU:=my 6 12 6
abbrev eV:=C 3 c6 b1
abbrev eW:=my 3 5 4
abbrev eX:=E 3 aC a9
abbrev eY:=D 3 eW (C 3 aO (G 3 aO eX))
abbrev aI:=my 3 5 2
abbrev eZ:=g (my 3 7 6) (f aI (f aI (a bB c2)))
lemma kQ:M 9 21 6 15 42 0 39 1 0 0 2:=I 15 (b (b (e iG (N (mz 2 6 2))) (N (V bS))) (N (V (a eU eU)))) (N (V (U (F 9 (E 3 eV eV) (G 0 (G 6 dQ (Z 6 3 3 (U (V (U eY))) (V (U eY)))) (c eZ eZ))))))
lemma iJ:M 1 17 3 0 15 0 0 1 0 0 0:=P rfl
lemma iK:M 2 1 2 0 0 1 1 1 1 0 0:=Q rfl
lemma iL:M 2 2 1 0 0 0 2 1 1 1 1:=R rfl
abbrev cA:=mz 3 9 2
lemma e0:M 3 3 1 0 1 0 4 1 0 0 3:=R rfl
lemma iN:M 3 3 1 0 1 0 4 1 0 0 8:=R rfl
lemma iO:M 3 3 1 0 0 1 4 1 0 0 9:=R rfl
abbrev cB:=mz 7 9 1
lemma iP:M 1 8 12 0 48 0 2 1 0 0 10:=P rfl
abbrev e1:=H 1 bW bW
abbrev e2:=mz 3 6 1
abbrev e3:=G 0 (c b8 (a e2 e2)) (G 0 dJ (c cX (Z 0 0 0 (U (V (U bD))) eR)))
lemma iQ:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma iR:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
lemma iS:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma iT:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
lemma iU:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma iV:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev e4:=my 2 6 6
abbrev e5:=my 6 10 10
abbrev e6:=my 6 8 8
abbrev cC:=my 3 17 7
abbrev e7:=D 3 cC (D 3 cC (D 3 cC (A 3 (my 3 17 15) (h (C 3 aA dN) (a (mz 3 10 3) (my 3 10 10))))))
abbrev e8:=g aM bG
abbrev e9:=g bI aR
abbrev fA:=my 2 4 1
abbrev fB:=E 0 a2 (c fA fA)
abbrev fC:=g (D 2 aE (F 1 e8 e8)) (Z 10 0 0 (V (U e9)) (U (E 0 fB fB)))
abbrev fD:=E 2 fC fC
abbrev cD:=mz 3 5 2
abbrev cE:=c a4 aF
abbrev fE:=Z 2 0 3 (V (c cD (a cD cD))) (D 3 (mz 3 6 2) (A 3 d0 (C 2 cE (E 1 cE cE))))
abbrev fF:=B 6 (my 6 9 5) (B 3 fE fE)
lemma kR:M 9 17 22 35 173 0 5 1 0 0 0:=I 26 (K 4 (K 3 (I 2 iJ (b (J 2 (d (b iK (d (N (V (U aB))) iL)) (N (V (U aA)))) (N (V d7))) (N (V (a (my 3 9 6) cA))))) (b (J 3 (d e0 (d bY (d bZ (d dH (d dI (d iN iO)))))) (N (C 3 aI (C 3 aI (G 3 aI (D 3 aI (A 3 eW cS))))))) (N (V (a cB (a cB cB)))))) (b (I 4 iP (N (H 2 e1 e1))) (N (H 0 e3 e3)))) (K 20 (K 6 (b (b (e (d iQ iR) (e (d iS iT) (d iU iV))) (N (U (V (U (g e4 (g e4 aT))))))) (N (V (U (a e5 e5))))) (N (V (B 6 (h (a e6 e6) (L 0 aX (L 0 aX aX))) (A 3 e7 e7))))) (N (V (H 12 (E 4 fD fD) (E 6 fF fF)))))
lemma fG:M 2 1 4 0 0 2 1 1 0 2 0:=Q rfl
lemma i1:M 2 1 4 0 0 2 1 1 0 3 0:=Q rfl
lemma fH:M 2 1 4 0 0 2 1 1 0 4 0:=Q rfl
lemma i2:M 2 1 4 0 0 2 1 1 0 5 0:=Q rfl
lemma i3:M 2 1 4 0 0 2 1 1 0 6 0:=Q rfl
lemma i4:M 2 1 4 0 2 2 0 1 0 7 0:=Q rfl
abbrev fI:=mz 3 14 1
abbrev fJ:=g aU aZ
abbrev fK:=X 14 0 0 (mz 7 7 5) (V (G 0 aU (L 0 fJ fJ)))
abbrev fL:=f (G 0 (c c5 (a bT bT)) (c b5 b5)) (a fK fK)
lemma kS:M 9 6 22 0 56 35 21 1 0 2 0:=e (d (d (b fG (b i1 (b fH (b i2 (b i3 i4))))) (N (V (H 0 (Z 1 0 0 (U (V b7)) (V b7)) (G 0 aF cZ))))) (N (L 0 (Z 3 0 0 (V aD) (h aT aT)) (a fI fI)))) (N (U (h fL fL)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma i6:M 1 6 22 0 78 7 0 1 0 2 0:=P rfl
abbrev fM:=c aS aS
abbrev fN:=f (c fM fM) c4
abbrev fO:=h fN fN
lemma kT:M 9 6 22 0 78 35 12 1 0 2 0:=e i6 (N (U (c fO fO)))
lemma i7:M 1 5 6 0 18 0 0 1 0 0 2:=P rfl
abbrev fP:=a (mr 3 5) aI
abbrev cF:=mz 3 5 1
abbrev bK:=E 0 aP aP
abbrev fQ:=C 1 bK (a (mr 4 4) e9)
abbrev fR:=E 1 fQ fQ
abbrev bL:=my 3 9 3
abbrev fS:=g a5 (c bL (a bL bL))
abbrev fT:=G 0 a5 (L 0 fS fS)
lemma kU:M 9 17 6 6 58 0 34 1 0 0 2:=b (I 4 (b (I 2 i7 (N (H 1 fP fP))) (N (U (Z 3 0 0 (U (V (U aL))) (c cF (a cF cF)))))) (N (V (U (E 2 fR fR))))) (N (U (V (U (a fT fT)))))
lemma jA:M 3 4 1 1 0 0 4 1 0 0 2:=R rfl
lemma jB:M 1 4 2 0 2 0 1 1 0 0 3:=P rfl
lemma jC:M 1 2 3 0 0 0 0 1 0 0 5:=P rfl
abbrev fU:=D 2 aE d2
abbrev fV:=B 2 fU fU
abbrev cG:=mz 3 7 1
abbrev fW:=c (Z 3 0 0 (U (V (U aC))) (c cG (a cG cG))) (c bL eQ)
abbrev bM:=my 2 4 3
abbrev fX:=h (H 1 fV (f (mr 3 4) (G 0 (c bM a2) (E 0 aC eD)))) fW
lemma kV:M 9 17 6 15 34 0 25 1 0 0 2:=I 10 (b (J 4 (d jA (d (e jB (N (V a2))) (b (e jC (N bG)) (N (U aC))))) (N fV)) (N (V fW))) (N (V (U (B 5 fX fX))))
lemma jE:M 2 19 1 0 1 0 17 1 0 0 0:=R rfl
lemma jF:M 2 1 4 0 0 0 1 1 0 0 1:=Q rfl
lemma jG:M 2 6 1 0 0 0 5 1 0 1 1:=R rfl
lemma jH:M 2 1 3 0 0 0 1 1 0 1 2:=Q rfl
lemma jI:M 2 4 1 0 0 0 4 1 0 7 1:=R rfl
lemma jJ:M 2 2 1 0 0 0 2 1 0 11 1:=R rfl
lemma jK:M 2 2 1 0 0 0 2 1 0 13 1:=R rfl
lemma jL:M 1 2 2 0 2 0 0 1 0 15 1:=P rfl
lemma jM:M 2 2 1 0 0 0 2 1 0 17 1:=R rfl
abbrev fY:=my 2 5 2
abbrev fZ:=e d3 d4
abbrev f0:=f aV aP
abbrev f1:=L 1 f0 f0
lemma jP:M 1 19 2 0 16 0 9 1 0 0 5:=P rfl
abbrev f2:=my 2 19 11
abbrev f3:=mz 2 10 1
abbrev a6:=h (Z 0 0 2 b3 (U cL)) (c f3 f3)
lemma kW:M 6 19 7 15 31 0 15 1 0 0 0:=K 4 (I 11 (d jE (b (b jF (d jG (b jH (N (V (a aI aI)))))) (d (b (d jI (N (V (U aF)))) (b (d jJ (N (U (V (U aB))))) (b (d jK (N (U (V (U aB))))) (b (e jL (N aB)) (d jM (N (U (V (U aB))))))))) (N (V (U (h (c fY fY) aZ))))))) (J 10 (d (b (b (J 1 fZ (N (U (V a4)))) (N (U (V aF)))) (N (V (U (a (my 4 5 5) (mz 4 5 4)))))) (N (V (U (c (f aA eL) (a cA cA)))))) (N (V (Z 1 4 6 (V (E 4 b4 (A 2 f1 f1))) (B 6 eK (B 3 bA bA))))))) (I 4 (e jP (N (V f2))) (N (V (U (L 2 a6 a6)))))
lemma f4:M 1 4 2 0 0 0 0 1 0 2 0:=P rfl
abbrev f5:=a a7 aY
lemma kX:M 6 4 7 0 5 15 10 1 0 2 0:=d (e f4 (N (U (V (U a0))))) (N (U (V (E 0 f5 f5))))
lemma jQ:M 1 4 7 0 12 2 0 1 0 2 0:=P rfl
abbrev f6:=f (my 2 5 4) (g aE (H 0 b2 b2))
lemma kY:M 6 4 7 0 12 15 4 1 0 2 0:=e jQ (N (U (a f6 f6)))
abbrev f7:=my 4 6 2
abbrev f8:=a (mr 4 6) (a f7 f7)
abbrev f9:=my 2 5 0
abbrev gA:=h aH (c f9 f9)
abbrev gB:=a (mz 4 10 1) (c gA gA)
lemma kZ:M 6 19 4 2 47 0 28 1 0 0 2:=b (J 2 (e (d dG (d e0 (d bY bZ))) (N (U bE))) (N (U (V (U (E 1 f8 f8)))))) (N (V (U (c gB gB))))
lemma jU:M 1 19 4 0 32 0 9 1 0 0 2:=P rfl
abbrev gC:=D 2 f2 a6
lemma k0:M 6 19 4 8 24 0 22 1 0 0 2:=I 8 jU (N (V (U (B 4 (B 2 a6 a6) (B 2 gC gC)))))
abbrev gD:=f a1 (a b6 b6)
lemma k1:M 6 4 4 0 8 2 10 1 0 2 2:=(N (U (V (c gD gD))))
lemma k2:M 6 4 4 0 12 2 4 1 0 2 2:=(N (U (V eB)))
abbrev gE:=g bM cI
abbrev gF:=E 0 gE gE
lemma k3:M 6 4 4 0 4 8 10 1 0 2 2:=(N (U (V (E 0 gF gF))))
abbrev gG:=E 0 bK bK
lemma k4:M 6 4 4 0 8 8 4 1 0 2 2:=(N (U (V (U (E 0 gG gG)))))
lemma jV:M 2 9 1 0 0 0 8 1 0 0 0:=R rfl
lemma jW:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
lemma jX:M 1 5 2 0 0 0 0 1 0 9 0:=P rfl
lemma jZ:M 1 2 2 0 0 0 0 1 0 14 0:=P rfl
lemma j0:M 1 2 2 0 0 0 0 1 0 16 0:=P rfl
lemma j1:M 1 3 3 0 3 0 0 1 0 18 0:=P rfl
lemma j3:M 1 4 2 0 4 0 0 1 0 0 4:=P rfl
abbrev gH:=f a4 (G 0 aF bK)
abbrev gI:=B 1 gH gH
abbrev gJ:=C 3 aR (C 3 aO (C 3 aO (C 3 aR (G 3 aR eX))))
lemma j4:M 6 21 1 0 15 0 35 1 0 0 6:=R rfl
lemma j5:M 1 4 2 0 0 0 2 1 0 0 7:=P rfl
abbrev bN:=mz 2 11 1
abbrev gK:=h (F 1 bO bO) (c bN bN)
lemma k5:M 6 21 9 16 59 0 19 1 0 0 0:=K 4 (d (I 12 (d (b (d jV (b dY (b dZ (d jW (N (V a8)))))) (b (d (e jX (N (V (my 2 5 5)))) (N (V aH))) (d (b (d (e jZ (N aK)) (N (U (V (U aB))))) (b (d (e j0 (N aK)) (N (U (V (U aB))))) (e j1 (N aL)))) (N (V (U (my 2 7 4))))))) (b (b (e j3 (N (V aF))) (N (V a8))) (N (V aW)))) (J 6 (K 4 (b (J 2 fZ (N (U (V (U d6))))) (N (V (U (L 0 bH bH))))) (N (V (U (F 2 gI gI))))) (N (V (B 3 gJ gJ))))) j4) (I 4 (b (b (e j5 (N (V bI))) (N (V a8))) (N (V aW))) (N (V (U (L 2 gK gK)))))
lemma j6:M 2 1 4 0 2 2 0 1 0 3 0:=Q rfl
lemma j7:M 2 1 4 0 2 2 0 1 0 5 0:=Q rfl
abbrev gL:=mz 4 9 3
abbrev gM:=mz 2 9 1
abbrev cH:=g gM (g gM aX)
lemma k6:M 6 4 9 0 9 16 10 1 0 2 0:=e (d (b fG (b j6 (b fH j7))) (N aY)) (N (c gL (a gL cH)))
abbrev gN:=my 2 4 0
lemma k7:M 6 4 9 0 18 16 4 1 0 2 0:=e (d (e f4 (N (V (mz 2 4 2)))) (N (f (c gN gN) a0))) (N (U (a cH cH)))
lemma j9:M 1 10 4 0 24 0 2 1 0 0 2:=P rfl
abbrev gO:=my 5 10 7
abbrev gP:=my 3 11 4
abbrev gQ:=B 1 (my 3 11 8) (c (mr 3 11) (a gP gP))
lemma k8:M 6 21 4 2 51 0 33 1 0 0 2:=J 2 (e j9 (N (V (U (a (a gO gO) (g bP (h aY aY))))))) (N (V (U (B 1 gQ gQ))))
lemma kC:M 1 2 4 0 0 0 0 1 0 0 2:=P rfl
abbrev gR:=Z 1 0 1 (V (U aB)) (U (c aV aB))
abbrev gS:=H 1 gR gR
abbrev gT:=mz 4 12 2
abbrev gU:=G 1 bM (D 1 bM (f aM aC))
abbrev gV:=h (F 1 gU gU) (g bN (g bN aW))
lemma k9:M 6 21 4 8 26 0 27 1 0 0 2:=I 4 (b (J 4 (b (e kC (N bI)) (N (U aF))) (N (V (H 2 gS gS)))) (N (V (a gT gT)))) (N (V (U (A 2 gV gV))))


theorem initial0 : Masked.Aug Masked.firstMask 9 19 12 25 85 0 22 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kD

theorem side0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 26 25 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kE

theorem specialSide0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 38 25 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kF

theorem strip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 19 6 6 64 0 41 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kG

theorem specialStrip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 19 6 15 38 0 32 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kH

theorem tile0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kI

theorem tileSide0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kJ

theorem tileStrip0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kK

theorem tileBoth0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kL

theorem initial1 : Masked.Aug Masked.firstMask 9 21 8 21 47 0 33 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kM

theorem side1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 8 0 14 21 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kN

theorem specialSide1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 8 0 22 21 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kO

theorem strip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 21 6 6 70 0 48 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kP

theorem specialStrip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 21 6 15 42 0 39 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kQ

theorem tile1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kI

theorem tileSide1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kJ

theorem tileStrip1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kK

theorem tileBoth1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kL

theorem initial2 : Masked.Aug Masked.firstMask 9 17 22 35 173 0 5 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kR

theorem side2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 22 0 56 35 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kS

theorem specialSide2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 22 0 78 35 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kT

theorem strip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 17 6 6 58 0 34 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kU

theorem specialStrip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 17 6 15 34 0 25 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kV

theorem tile2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kI

theorem tileSide2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kJ

theorem tileStrip2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kK

theorem tileBoth2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kL

theorem initial3 : Masked.Aug Masked.firstMask 6 19 7 15 31 0 15 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kW

theorem side3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 7 0 5 15 10 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kX

theorem specialSide3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 7 0 12 15 4 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kY

theorem strip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 19 4 2 47 0 28 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kZ

theorem specialStrip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 19 4 8 24 0 22 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k0

theorem tile3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 2 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k1

theorem tileSide3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 12 2 4 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k2

theorem tileStrip3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 4 8 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k3

theorem tileBoth3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 8 4 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k4

theorem initial4 : Masked.Aug Masked.firstMask 6 21 9 16 59 0 19 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k5

theorem side4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 9 0 9 16 10 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k6

theorem specialSide4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 9 0 18 16 4 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k7

theorem strip4 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 21 4 2 51 0 33 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k8

theorem specialStrip4 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 21 4 8 26 0 27 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k9

theorem tile4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 2 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k1

theorem tileSide4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 12 2 4 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k2

theorem tileStrip4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 4 8 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k3

theorem tileBoth4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 8 4 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact k4

end CriticalTensor.GapTransfers.SeedsEven28

/- # Full-width initial rows for even shifts

Three progressions of step six use nine rows. Two progressions of
step four use six rows. A special column strip absorbs one additional
unit of the point rate and a special middle strip adjusts the shift.
-/

namespace CriticalTensor.GapTransfers.EvenFlexible

open SeedsEven28

def EvenTest (X m h B : ℕ) : Prop :=
  ∀ p q : ℕ, 3≤p → 6*p≤X+3 → q≤(X-27)/6 →
    (m+m)*((X-h)/2) ≤ h*((B-(7+2*q)-2*p)/2)+1 →
    PairHead B X (7+2*q) p m m h

private theorem price_change {B C t p q h a r : ℕ} (hp : 3≤p) (hb : 2≤B)
    (cost : (B+t)*C+4*3=2*(a+r)+2*3*B+6) :
    ((B+(t+2*q))*C+4*p-2*p*B-6)/2-(r+(p-3)*h)=
      a+q*C-(p-3)*(h+B-2) := by
  have diff : (B+(t+2*q))*C+4*p+2*((p-3)*(h+B-2)) =
      2*(a+q*C+(r+(p-3)*h))+2*p*B+6 := by
    have expr := congrArg ((p-3)*·) (show h+B-2+2=h+B by omega)
    have add := congrArg (·*B) (show p-3+3=p by omega)
    nlinarith only [cost,expr,add,Nat.sub_add_cancel hp]
  omega

private theorem branch0 (k : ℕ) : EvenTest (15+6*k) 2 9 (19+6*k) := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial0 side0 specialSide0
    strip0 specialStrip0 tile0 tileSide0 tileStrip0 tileBoth0
    (0+1*k) q (1+1*k) (p-3) (by omega) (by omega) (by omega)
  have cost : ((19+6*k)+7)*(18+6*k)+4*3 =
      2*((85+(0+1*k)*26+(1+1*k)*(64+(0+1*k)*18))+(25+(1+1*k)*6))+2*3*(19+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 19+(0+1*k)*6=(19+6*k) by omega,show 12+(1+1*k)*6=(18+6*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (15+6*k)+3=(18+6*k) by omega,
    show p*(9)-2+2*(((15+6*k)-9)/2)=(25+(1+1*k)*6)+(p-3)*9 by omega,
    show 9*(((19+6*k)-(7+2*q)-2*p)/2)+1-(2+2)*(((15+6*k)-9)/2)=(22+(0+1*k)*21-q*9-(1+1*k)*6-(p-3)*9) by omega]
  exact grown

private theorem branch1 (k : ℕ) : EvenTest (17+6*k) 2 9 (21+6*k) := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial1 side1 specialSide1
    strip1 specialStrip1 tile1 tileSide1 tileStrip1 tileBoth1
    (0+1*k) q (2+1*k) (p-3) (by omega) (by omega) (by omega)
  have cost : ((21+6*k)+7)*(20+6*k)+4*3 =
      2*((47+(0+1*k)*14+(2+1*k)*(70+(0+1*k)*18))+(21+(2+1*k)*6))+2*3*(21+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 21+(0+1*k)*6=(21+6*k) by omega,show 8+(2+1*k)*6=(20+6*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (17+6*k)+3=(20+6*k) by omega,
    show p*(9)-2+2*(((17+6*k)-9)/2)=(21+(2+1*k)*6)+(p-3)*9 by omega,
    show 9*(((21+6*k)-(7+2*q)-2*p)/2)+1-(2+2)*(((17+6*k)-9)/2)=(33+(0+1*k)*21-q*9-(2+1*k)*6-(p-3)*9) by omega]
  exact grown

private theorem branch2 (k : ℕ) : EvenTest (19+6*k) 2 9 (23+6*k) := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial2 side2 specialSide2
    strip2 specialStrip2 tile2 tileSide2 tileStrip2 tileBoth2
    (1+1*k) q (0+1*k) (p-3) (by omega) (by omega) (by omega)
  have cost : ((23+6*k)+7)*(22+6*k)+4*3 =
      2*((173+(1+1*k)*56+(0+1*k)*(58+(1+1*k)*18))+(35+(0+1*k)*6))+2*3*(23+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 17+(1+1*k)*6=(23+6*k) by omega,show 22+(0+1*k)*6=(22+6*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (19+6*k)+3=(22+6*k) by omega,
    show p*(9)-2+2*(((19+6*k)-9)/2)=(35+(0+1*k)*6)+(p-3)*9 by omega,
    show 9*(((23+6*k)-(7+2*q)-2*p)/2)+1-(2+2)*(((19+6*k)-9)/2)=(5+(1+1*k)*21-q*9-(0+1*k)*6-(p-3)*9) by omega]
  exact grown

private theorem branch3 (k : ℕ) : EvenTest (16+4*k) 1 6 (19+4*k) := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial3 side3 specialSide3
    strip3 specialStrip3 tile3 tileSide3 tileStrip3 tileBoth3
    (0+1*k) q (3+1*k) (p-3) (by omega) (by omega) (by omega)
  have cost : ((19+4*k)+7)*(19+4*k)+4*3 =
      2*((31+(0+1*k)*5+(3+1*k)*(47+(0+1*k)*8))+(15+(3+1*k)*2))+2*3*(19+4*k)+6 := by ring
  have price := price_change (q:=q) (h:=6) hp (by omega) cost
  rw [show 19+(0+1*k)*4=(19+4*k) by omega,show 7+(3+1*k)*4=(19+4*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (16+4*k)+3=(19+4*k) by omega,
    show p*(6)-2+1*(((16+4*k)-6)/2)=(15+(3+1*k)*2)+(p-3)*6 by omega,
    show 6*(((19+4*k)-(7+2*q)-2*p)/2)+1-(1+1)*(((16+4*k)-6)/2)=(15+(0+1*k)*10-q*6-(3+1*k)*2-(p-3)*6) by omega]
  exact grown

private theorem branch4 (k : ℕ) : EvenTest (18+4*k) 1 6 (21+4*k) := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial4 side4 specialSide4
    strip4 specialStrip4 tile4 tileSide4 tileStrip4 tileBoth4
    (0+1*k) q (3+1*k) (p-3) (by omega) (by omega) (by omega)
  have cost : ((21+4*k)+7)*(21+4*k)+4*3 =
      2*((59+(0+1*k)*9+(3+1*k)*(51+(0+1*k)*8))+(16+(3+1*k)*2))+2*3*(21+4*k)+6 := by ring
  have price := price_change (q:=q) (h:=6) hp (by omega) cost
  rw [show 21+(0+1*k)*4=(21+4*k) by omega,show 9+(3+1*k)*4=(21+4*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (18+4*k)+3=(21+4*k) by omega,
    show p*(6)-2+1*(((18+4*k)-6)/2)=(16+(3+1*k)*2)+(p-3)*6 by omega,
    show 6*(((21+4*k)-(7+2*q)-2*p)/2)+1-(1+1)*(((18+4*k)-6)/2)=(19+(0+1*k)*10-q*6-(3+1*k)*2-(p-3)*6) by omega]
  exact grown

theorem cover {X : ℕ} (hx : 15≤X) :
    ∃ m h B, (m=1 ∧ h=6 ∧ X%2=0 ∨ m=2 ∧ h=9 ∧ X%2=1) ∧ B=X+2+m ∧ EvenTest X m h B := by
  by_cases h0 : X%6=3
  · let k := (X-15)/6
    have eq : X=15+6*k := by dsimp only [k];omega
    rw [eq]
    exact ⟨2,9,(19+6*k),by omega,by omega,branch0 k⟩
  by_cases h1 : X%6=5
  · let k := (X-17)/6
    have eq : X=17+6*k := by dsimp only [k];omega
    rw [eq]
    exact ⟨2,9,(21+6*k),by omega,by omega,branch1 k⟩
  by_cases h2 : X%6=1
  · let k := (X-19)/6
    have eq : X=19+6*k := by dsimp only [k];omega
    rw [eq]
    exact ⟨2,9,(23+6*k),by omega,by omega,branch2 k⟩
  by_cases h3 : X%4=0
  · let k := (X-16)/4
    have eq : X=16+4*k := by dsimp only [k];omega
    rw [eq]
    exact ⟨1,6,(19+4*k),by omega,by omega,branch3 k⟩
  by_cases h4 : X%4=2
  · let k := (X-18)/4
    have eq : X=18+4*k := by dsimp only [k];omega
    rw [eq]
    exact ⟨1,6,(21+4*k),by omega,by omega,branch4 k⟩
  omega

end CriticalTensor.GapTransfers.EvenFlexible

/- # The full even-shift range

For x=2t, use the residue modulo t. The five initial configurations
work for every residue at least three. Both the required height and
the number of special strips are supplied by the division bounds.
-/

namespace CriticalTensor.GapTransfers

theorem full_even_unit {d t y : ℕ} (ht : 5≤t) (hd : 2*t≤d)
    (area : 2*t*y+5*d=4*d*d+2) (hp : 3≤d%t) :
    let a:=2*d+2*t
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  let X:=fullHeight d t y
  have lo : 15≤X := by
    have size := (full_bounds (by omega : 1≤t) hd area rfl rfl hp).2.2.2.2.2.1
    dsimp only [X]
    omega
  obtain ⟨m,h,B,mode,width,head⟩ := EvenFlexible.cover lo
  obtain ⟨_,budget,_,room,bound⟩ :=
    full_pair_small_limits ht hd area rfl rfl hp mode width (le_refl 7) (by decide) (by decide)
  exact full_pair_small ht hd area rfl rfl hp mode width (le_refl 7) (by decide) (by decide)
    (head _ _ hp bound budget room)

theorem even_unit {d x y : ℕ} (hx : 10≤x) (even : x%2=0) (hd : x≤d)
    (hp : 3≤d%(x/2)) (area : x*y+5*d=4*d*d+2) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  let t:=x/2
  have half : 2*t=x := by dsimp only [t];omega
  have hit := full_even_unit (by omega : 5≤t) (by omega : 2*t≤d)
    (by rw [half];exact area : 2*t*y+5*d=4*d*d+2) hp
  rwa [half] at hit

theorem even_unit_width {d x y : ℕ} (hx : 10≤x) (even : x%2=0) (hd : x≤d)
    (hp : 3≤d%(x/2)) (area : x*y+5*d=4*d*d+2)
    (j : ℕ) (fit : 1+x*j≤2*(2*d+y+2*j+(2*d+x-3))) :
    let a:=2*d+x
    let b:=2*d+y+2*j
    Spans a b (b+(a-3)) (RectTail.rank a b (a-3)) := by
  have order : x≤y := by
    by_contra! low
    have cut := Nat.mul_le_mul hd (by omega : y≤d)
    nlinarith
  exact Gap.shift_span (e:=1) (by omega : 3≤d) order area
    (even_unit hx even hd hp area) j fit

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro d x y j hx even hd hp area a b c r fit
  exact even_unit_width hx even hd hp area j fit
