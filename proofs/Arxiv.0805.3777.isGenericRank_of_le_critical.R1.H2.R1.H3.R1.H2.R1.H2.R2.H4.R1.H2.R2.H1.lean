import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R2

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

/- # A double-width panel for odd shifted sides

At middle length a, the panel has width 2(a−2). A group of b rows
and r points uses (ab−3r)/2 third-axis fibers, with two fewer in the
first group because of the prescribed mask. Row pairs and triples
interpolate every odd sample rate compatible with the fiber count.
The elementary padding steps follow the even-shift construction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace DoubleWide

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

def mass (a : ℕ) := a*(a-2)

def Block (a b r : ℕ) : Prop :=
  ∃ z : ℕ, 2*z+3*r=a*b ∧ Aug b a (2*(a-2)) r (mass a-r) 0 z

def Frame (u a b r : ℕ) : Prop :=
  ∃ z : ℕ, 2*z+3*r+4=a*b ∧
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      b a (2*(a-2)) r (mass a-r) 0 z

private theorem pairCore {a s z : ℕ} (hs : 1 ≤ s) (width : 3*s+z=a) :
    Aug 2 a (2*s) (2*s) (s*s) 0 z := by
  have seed : Aug 2 (2*s) (2*s) (2*s) 0 0 0 := by
    simpa using pencil (n:=2*s) (k:=2*s) (by omega) le_rfl
  have hit := pad seed (p:=s) (q:=1) (by omega) (by omega) s z
  simpa only [show 2*s+s+z=a by omega,Nat.zero_add,Nat.one_mul] using hit

private theorem pairCost {a s g : ℕ} (width : 2*g+3*s=a) (hs : 1 ≤ s) (hg : 1 ≤ g) :
    s*s+(g+2*s)*(2*(a-2)-2*s)=mass a-2*s := by
  subst a
  apply Nat.eq_sub_of_add_eq
  unfold mass
  have he : 2*g+3*s-2+2=2*g+3*s := by omega
  have hw : 2*(2*g+3*s-2)-2*s+2*s=2*(2*g+3*s-2) := by omega
  nlinarith only [congrArg (s*·) he,congrArg ((g+2*s)*·) hw]

theorem pair {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a) (parity : s%2=a%2) :
    Block a 2 (2*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have seed := pairCore (a:=a) (z:=2*g) hs (by omega)
  have hit := columns seed (p:=g+2*s) (by omega) (2*(a-2)-2*s)
  rw [pairCost width hs hg,Nat.add_sub_of_le (by omega : 2*s ≤ 2*(a-2))] at hit
  exact ⟨2*g,by omega,hit⟩

/-- Split each rank-three group down to one of two small seeds. -/
private theorem tripleCore {a x z : ℕ} (sum : x+z+4=2*a) (low : 2 ≤ z) :
    Aug 3 a 3 3 x 0 z := by
  by_cases even : x%2=0
  · have hit := pad threeSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
    rwa [show 3+x/2+(z-2)/2=a by omega,
      show 0+2*(x/2)=x by omega,show 2+2*((z-2)/2)=z by omega] at hit
  · have hit := pad fourSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
    rwa [show 4+x/2+(z-2)/2=a by omega,
      show 1+2*(x/2)=x by omega,show 3+2*((z-2)/2)=z by omega] at hit

private theorem triples {a x z s : ℕ} (hs : 1 ≤ s)
    (total : x+z+3*s+1=2*a) (low : 2 ≤ z) :
    Aug 3 a (3*s) (3*s) (x*s) 0 z := by
  induction s,hs using Nat.le_induction generalizing z with
  | base => simpa using tripleCore (a:=a) (x:=x) (z:=z) (by omega) low
  | succ s hs ih =>
    have prev := ih (z:=z+3) (by omega) (by omega)
    have next := tripleCore (a:=a) (x:=x) (z:=z+3*s) (by omega) (by omega)
    rw [Nat.mul_succ 3 s,Nat.mul_succ x s]
    exact split_third (γ:=z) (r₁:=3*s) (r₂:=3) prev next

theorem trio {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a) (parity : s%2=a%2) :
    Block a 3 (3*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have seed := triples hs (a:=a) (x:=g+3*s-1) (z:=3*g) (by omega) (by omega)
  have hit := columns seed (p:=g+2*s) (by omega) (2*(a-2)-3*s)
  have cost : (g+3*s-1)*s+(g+2*s)*(2*(a-2)-3*s)=mass a-3*s := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    have ha : a-2+2=a := by omega
    have hw : 2*(a-2)-3*s+3*s=2*(a-2) := by omega
    have hz : g+3*s-1+1=g+3*s := by omega
    nlinarith only [congrArg (s*·) ha,congrArg ((g+2*s)*·) hw,
      congrArg (·*s) hz,congrArg (·*s) width,congrArg (·*(a-2)) width]
  rw [cost,Nat.add_sub_of_le (by omega : 3*s ≤ 2*(a-2))] at hit
  exact ⟨3*g,by omega,hit⟩

private def mark (u i j k : ℕ) := Masked.firstMask i j (u+k)

/-- The first two middle slices require no additional first or last
fibers. In either slice the mask supplies an entire row. -/
private theorem firstTwo (u s : ℕ) :
    Masked.Aug (mark u) 2 2 (2*s) 0 0 (2*s) 0 := by
  have row (j : ℕ) (hj : j < 2) :
      Masked.Aug (fun i t k => mark u i (j+t) k) 2 1 (2*s) 0 0 (2*s) 0 := by
    apply Masked.swap_first_second (s:=fun t i k => mark u i (j+t) k)
    apply Masked.matrix_leaf
    let T := {p : Fin (2-0-0) × Fin (2*s-0-0) // mark u p.1.val (j+0) p.2.val = false}
    let f : T → Fin (2*s) := fun z => z.val.2
    have nz (z : T) : z.val.1.val ≠ 0 := by
      intro e
      have he := z.property
      simp [mark,Masked.firstMask,e,hj] at he
    have inj : Function.Injective f := by
      intro p q e
      exact Subtype.ext (Prod.ext (Fin.ext (by have := nz p;have := nz q;omega)) e)
    change Fintype.card T ≤ 2*s
    exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le
  exact Masked.split_second (β:=2*s) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by have left := row 0 (by decide); simp only [Nat.zero_add] at left; exact left) (row 1 (by decide))

private theorem extra {a p : ℕ} (u t : ℕ) (room : p+2 ≤ a) :
    Masked.Aug (fun i j k => mark u i j (t+k)) 2 a 1 0 p 0 (2*(a-p)-2) := by
  apply Masked.swap_last_two (s:=fun i k j => mark u i j (t+k))
  apply Masked.swap_first_second (s:=fun k i j => mark u i j (t+k))
  apply Masked.matrix_leaf
  let T := {z : Fin (2-0-0) × Fin (a-0-p) // mark u z.1.val z.2.val (t+0) = false}
  have good (z : T) (h : z.val.1.val=0) : 2 ≤ z.val.2.val := by
    have he := z.property
    by_contra! low
    simp [mark,Masked.firstMask,h,low] at he
  let f : T → Fin (2*(a-p)-2) := fun z =>
    ⟨if z.val.1.val=0 then z.val.2.val-2 else a-p-2+z.val.2.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq := congrArg Fin.val he
    have hi := good i
    have hj := good j
    dsimp [f] at eq
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> split_ifs at eq <;> omega
  change Fintype.card T ≤ 2*(a-p)-2
  exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le

private theorem addMasked {u a r x z p : ℕ} (core : Masked.Aug (mark u) 2 a r r x 0 z)
    (room : p+2 ≤ a) (eq : z+r=2*(a-p)-2) (n : ℕ) :
    Masked.Aug (mark u) 2 a (r+n) r (x+p*n) 0 z := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.mul_succ p n,←Nat.add_assoc r n 1,←Nat.add_assoc x (p*n) p]
    exact Masked.split_third (γ:=z) (r₁:=r) (r₂:=0) (β₁:=0) (β₂:=0) ih
      (by rw [eq];exact extra u _ room)

theorem markedPair {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a)
    (parity : s%2=a%2) (u : ℕ) : Frame u a 2 (2*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have base : Masked.Aug (mark u) 2 a (2*s) (2*s) (s*s) 0 (2*g-2) := by
    have rest := pairCore (a:=a-2) (z:=2*g-2) hs (by omega)
    have hit := Masked.split_second (β:=0) (r₁:=0) (r₂:=2*s) (s:=mark u)
      (a:=2) (b₁:=2) (b₂:=a-2) (c:=2*s) (α₁:=0) (γ₁:=0) (α₂:=s*s) (γ₂:=2*g-2)
      (by rw [Nat.zero_add];exact firstTwo u s) (Masked.ordinary rest)
    simpa only [Nat.zero_add,show 2+(a-2)=a by omega] using hit
  have hit := addMasked base (p:=g+2*s) (by omega) (by omega) (2*(a-2)-2*s)
  rw [pairCost width hs hg,Nat.add_sub_of_le (by omega : 2*s ≤ 2*(a-2))] at hit
  exact ⟨2*g-2,by omega,hit⟩

private theorem join {u a h r b s : ℕ} (start : Frame u a h r) (next : Block a b s)
    (cost : r+s ≤ mass a) : Frame u a (h+b) (r+s) := by
  obtain ⟨x,eq,first⟩ := start
  obtain ⟨y,ey,last⟩ := next
  rw [show mass a-r=mass a-(r+s)+s by omega] at first
  rw [show mass a-s=mass a-(r+s)+r by omega] at last
  exact ⟨x+y,by rw [Nat.mul_add a h b];omega,
    Masked.split_first (α:=mass a-(r+s)) (r₁:=r) (r₂:=s) first (Masked.ordinary last)⟩

/-- The first seven rows have rates x, x+2, x−2 on two, two and three
rows respectively. This gives exactly two fewer points than rate x. -/
private theorem seven {a x : ℕ} (hx : 3 ≤ x) (fit : 3*x+8 ≤ a) (parity : x%2=a%2)
    (u : ℕ) (budget : x*7-2 ≤ mass a) : Frame u a 7 (x*7-2) := by
  have first := markedPair (a:=a) (s:=x) (by omega) (by omega) parity u
  have next := pair (a:=a) (s:=x+2) (by omega) (by omega) (by omega)
  have last := trio (a:=a) (s:=x-2) (by omega) (by omega) (by omega)
  have result := join (join first next (by omega)) last (by omega)
  rwa [show 2*x+2*(x+2)+3*(x-2)=x*7-2 by omega] at result

theorem build {a x h : ℕ} (hx : 3 ≤ x) (fit : 3*x+8 ≤ a) (parity : x%2=a%2)
    (hh : h=7 ∨ 9 ≤ h) (u : ℕ) (cost : x*h-2 ≤ mass a) :
    Frame u a h (x*h-2) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have avail := Nat.mul_le_mul_left x (by omega : 7 ≤ h)
    have start := seven hx fit parity u (by omega)
    by_cases eq : h=7
    · subst h
      exact start
    by_cases ten : h=10
    · subst h
      have extra := trio (a:=a) (s:=x) (by omega) (by omega) parity
      have result := join start extra (by omega)
      rwa [show x*7-2+3*x=x*10-2 by omega] at result
    have sum : x*(h-2)-2+2*x=x*h-2 := by
      have eqh := congrArg (x*·) (show h-2+2=h by omega)
      rw [Nat.mul_add] at eqh
      have ample := Nat.mul_le_mul_right (h-2) hx
      omega
    have prev := ih (h-2) (by omega) (by omega) (by omega)
    have more := join prev (pair (a:=a) (s:=x) (by omega) (by omega) parity) (by omega)
    rwa [sum,show h-2+2=h by omega] at more

end DoubleWide

/-- A double-width panel at any affordable height from nine upwards. -/
theorem double_wide {d x h m : ℕ} (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x≤d)
    (hh : 9 ≤ h) (u : ℕ) (count : m+(x*h-2)=(2*d+x)*(2*d+x-2)) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+x) (2*(2*d+x-2)) (x*h-2) m 0 ((d-x)*h+1) := by
  obtain ⟨z,balance,result⟩ := DoubleWide.build (a:=2*d+x) hx (by omega) (by omega)
    (Or.inr hh) u (by unfold DoubleWide.mass;omega)
  have enough := Nat.mul_le_mul_right h hx
  have room := Nat.mul_le_mul_right h (by omega : x≤d)
  rw [Nat.add_mul,Nat.mul_assoc] at balance
  have eq : z=(d-x)*h+1 := by rw [Nat.sub_mul];omega
  rwa [eq,show DoubleWide.mass (2*d+x)-(x*h-2)=m by unfold DoubleWide.mass;omega] at result

end CriticalTensor.GapTransfers

/- # Wide cut for odd shifts at unit surplus

The cut costs d+3x first-axis fibers, so it fits the 2d budget if and
only if 3x ≤ d. The remaining third-axis width is h−3L+3.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def OddRest (d x y : ℕ) : Prop :=
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  Masked.Aug Masked.firstMask h (2*d+x) (h-3*L+3)
    ((d-x)*h+1) (d-3*x) 0 (x*h-2)

/-- The point count fixes both the price and the affordability criterion. -/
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

theorem odd_rest_implies_left {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddRest d x y) :
    let h := 4*d+x+y-5
    Masked.Aug Masked.firstMask h (2*d+x) (2*d+y) (x*y-3+d*(x+y)) (2*d) 0 0 := by
  intro h
  let w := h-3*(2*d+x-2)+3
  have height : h+5=4*d+x+y := by dsimp [h];omega
  have length : 3*d ≤ y := by
    by_contra! low
    nlinarith only [area,Nat.mul_le_mul_right d hd,Nat.mul_le_mul_left x low.le,
      Nat.mul_le_mul_right d (by omega : 9≤d)]
  have width : w+2*(2*d+x-2)=2*d+y := by dsimp [w];omega
  have cost : (d-x)*h+1+(x*h-2)=x*y-3+d*(x+y) := by
    have largest : 3 ≤ x*y := by nlinarith only [hx,show 1≤y by omega]
    have least : 2 ≤ x*h := by nlinarith only [hx,show 1≤h by omega]
    have eq := congrArg (·*h) (Nat.sub_add_cancel (by omega : x≤d))
    nlinarith only [eq,area,congrArg (d*·) height,Nat.sub_add_cancel largest,Nat.sub_add_cancel least]
  have count := (double_wide_cost hx (by omega) area).1
  have panel := double_wide hx odd hd (by omega : 9≤h) w count
  have hit := Masked.split_third (s:=Masked.firstMask) (a:=h) (b:=2*d+x)
    (γ:=0) (c₁:=w) (c₂:=2*(2*d+x-2)) (r₁:=(d-x)*h+1) (r₂:=x*h-2)
    (α₁:=d-3*x) (α₂:=d+3*x) (β₁:=0) (β₂:=0)
    (by rw [Nat.zero_add];exact core) (by rw [Nat.zero_add];exact panel)
  rwa [width,cost,show d-3*x+(d+3*x)=2*d by omega] at hit

end CriticalTensor.GapTransfers

/- # Recover tangent span from the double-width remainder -/

namespace CriticalTensor.GapTransfers

theorem of_odd_rest {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddRest d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have positive : 2 ≤ y := by
    by_contra! low
    have bound := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
    nlinarith only [area,bound,hd,Nat.mul_le_mul_right d (by omega : 9≤d)]
  apply of_left (by omega) (by omega : 2 ≤ x) positive area
  unfold Left
  dsimp only
  rw [show 2*d+y+(2*d+x-3)-2=4*d+x+y-5 by omega]
  exact odd_rest_implies_left hx odd hd area core

end CriticalTensor.GapTransfers

/- # Repeated first-axis panels for an odd shift

For an odd shift x, put A=2d+x and L=A−2. The first-axis panels have
width L and need (d−x)L+1 ordinary samples. After the two initial
masked columns, partition the rest into pairs, leaving at most one
singleton. A pair uses either x or x+1 ordinary points. These adjacent
counts permit the whole range between the two endpoint allocations.
The singleton needs no ordinary points. -/

namespace CriticalTensor.GapTransfers.OddPanels

open CriticalAugmented

private theorem rows {a b c p g : ℕ} (ha : 1 ≤ a)
    (single : Aug 1 b c 0 p 0 g) : Aug a b c 0 p 0 (a*g) := by
  induction a,ha using Nat.le_induction with
  | base => simpa using single
  | succ n _ ih =>
    rw [Nat.succ_mul n g]
    exact split_first (α:=p) (r₁:=0) (r₂:=0) ih single

private theorem pairs {n b p g : ℕ} (hn : 1 ≤ n)
    (pair : Aug 2 b 2 0 p 0 g) : Aug (2*n) b 2 0 p 0 (n*g) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using pair
  | succ n _ ih =>
    rw [Nat.mul_succ 2 n, Nat.succ_mul n g]
    exact split_first (α:=p) (r₁:=0) (r₂:=0) ih pair

/-- Pair the empty rows. The initial odd middle width is supplied by
the explicit two by two by three partial configuration. -/
private theorem empty_pair {b : ℕ} (hb : 3 ≤ b) (odd : b%2=1) :
    Aug 2 b 2 0 b 0 b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases eq : b=3
    · subst b
      exact swap_last_two two_two_three
    have prev := ih (b-2) (by omega) (by omega) (by omega)
    have p : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
    have tile := swap_first_second (split_first (α:=0) (r₁:=0) (r₂:=0) p (swap_last_two p))
    have joined := split_second (β:=0) (r₁:=0) (r₂:=0) prev tile
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ b)] at joined

/-- One ordinary point on each first-axis coordinate. -/
private theorem pencil {n b : ℕ} (hn : 1 ≤ n) (fit : n ≤ b) :
    Aug n b 2 n (b-n) 0 0 := by
  have single : Aug 1 b 2 1 (b-1) 0 0 := matrix_leaf (by omega)
  induction n,hn using Nat.le_induction with
  | base => exact single
  | succ n _ ih =>
    exact split_first (α:=b-(n+1)) (r₁:=n) (r₂:=1) (β₁:=0) (β₂:=0) (γ₁:=0) (γ₂:=0)
      (by rw [show b-(n+1)+1=b-n by omega]; exact ih (by omega))
      (by rwa [show b-(n+1)+n=b-1 by omega])

/-- Two ordinary points and one third-axis fiber define the other
type of row pair. -/
private theorem active_pair {b : ℕ} (hb : 3 ≤ b) : Aug 2 b 2 2 (b-3) 0 1 := by
  have one : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have cube := split_first (α:=0) (r₁:=1) (r₂:=1) one one
  induction b,hb using Nat.le_induction with
  | base =>
    have line : Aug 2 1 2 0 0 2 1 := swap_first_second (matrix_leaf (by decide))
    exact split_second (β:=0) (r₁:=2) (r₂:=0) cube line
  | succ b hb ih =>
    have line : Aug 2 1 2 0 1 2 0 := swap_first_second (matrix_leaf (by decide))
    rw [show b+1-3=b-3+1 by omega]
    exact split_second (β:=0) (r₁:=2) (r₂:=0) ih line

private theorem active {n b : ℕ} (hn : 1 ≤ n) (hb : 2*n+1 ≤ b) :
    Aug (2*n) b 2 (2*n) (b-(2*n+1)) 0 n := by
  induction n,hn using Nat.le_induction with
  | base => exact active_pair (by omega)
  | succ n _ ih =>
    rw [Nat.mul_succ 2 n] at hb ⊢
    exact split_first (α:=b-(2*n+2+1)) (r₁:=2*n) (r₂:=2)
      (β₁:=0) (β₂:=0) (γ₁:=n) (γ₂:=1)
      (by rw [show b-(2*n+2+1)+2=b-(2*n+1) by omega]; exact ih (by omega))
      (by rw [show b-(2*n+2+1)+2*n=b-3 by omega]; exact active_pair (by omega))

/-- Each completed strip accounts for its own ordinary points and
first-axis fibers. The point count plus the third-axis fiber count
is independent of the strip. -/
def Strip (d x w r : ℕ) : Prop :=
  ∃ p g, p+2*r=(d+x)*w ∧ g+r=d*(2*d+x-2) ∧ Aug (2*d+x-2) (2*d+x) w r p 0 g

theorem plain {d x : ℕ} (hd : 3 ≤ d) (hx : 3 ≤ x) (odd : x%2=1) : Strip d x 2 x := by
  have head := pencil (n:=x) (b:=2*d+x) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at head
  have tail := pairs (n:=d-1) (by omega)
    (empty_pair (b:=2*d+x) (by omega) (by omega))
  have joined := split_first (α:=2*d) (r₁:=x) (r₂:=0) head tail
  refine ⟨2*d,0+(d-1)*(2*d+x),by omega,?_,?_⟩
  · have a := congrArg (·*(2*d+x)) (show d-1+1=d by omega)
    have b := congrArg (d*·) (show 2*d+x-2+2=2*d+x by omega)
    nlinarith only [a,b]
  · rwa [show x+2*(d-1)=2*d+x-2 by omega] at joined

theorem extra {d x : ℕ} (hd : 3 ≤ d) (hx : 3 ≤ x) (odd : x%2=1) : Strip d x 2 (x+1) := by
  let n := (x+1)/2
  have nx : 2*n=x+1 := by dsimp [n];omega
  have head := active (n:=n) (b:=2*d+x) (by omega) (by omega)
  rw [nx,show 2*d+x-(x+1+1)=2*d-2 by omega] at head
  have unit : Aug 1 (2*d+x) 2 0 (2*d-2+(x+1)) 0 (d+n) := matrix_leaf (by omega)
  have tail := rows (a:=2*d-3) (by omega) unit
  have joined := split_first (α:=2*d-2) (r₁:=x+1) (r₂:=0) head tail
  refine ⟨2*d-2,n+(2*d-3)*(d+n),by omega,?_,?_⟩
  · have a := congrArg (·*(d+n)) (show 2*d-3+3=2*d by omega)
    have b := congrArg (d*·) (show 2*d+x-2+2=2*d+x by omega)
    nlinarith only [a,b,nx,congrArg (d*·) nx]
  · rwa [show x+1+(2*d-3)=2*d+x-2 by omega] at joined

theorem unit_strip {d x : ℕ} : Strip d x 1 0 := by
  refine ⟨d+x,d*(2*d+x-2),by omega,by omega,?_⟩
  apply swap_last_two
  apply swap_first_second
  apply matrix_leaf
  rw [show 2*d+x-0-(d+x)=d by omega,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm]

end CriticalTensor.GapTransfers.OddPanels

namespace CriticalTensor.GapTransfers.OddPanels

open CriticalAugmented

def diagonal : Masked.Mask := fun _ j k => j < 2 && j == k

private theorem single (d x : ℕ) (hx : 3 ≤ x) :
    Masked.Aug diagonal 1 (2*d+x) 2 0 (2*(d+x)-2) 0 d := by
  apply Masked.matrix_leaf
  let T := Fin (2*d+x-0-d) × Fin (2-0-0)
  let free (p : T) := diagonal 0 p.1.val p.2.val = false
  let f : Fin 2 → {p : T // ¬ free p} :=
    fun j => ⟨(⟨j.val,by omega⟩,j),by simp [free,diagonal];omega⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun t => t.val.2) h
  have paired := Fintype.card_le_of_injective f inj
  have total := Fintype.card_subtype_compl free
  change Fintype.card {p : T // free p} ≤ 2*(d+x)-2
  simp only [T,Fintype.card_prod,Fintype.card_fin] at paired total ⊢
  omega

private theorem repeat_diag {d x n : ℕ} (hx : 3 ≤ x) (hn : 1 ≤ n) :
    Masked.Aug diagonal n (2*d+x) 2 0 (2*(d+x)-2) 0 (n*d) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using single d x hx
  | succ n _ ih =>
    rw [Nat.succ_mul n d]
    exact Masked.split_first (s:=diagonal) (α:=2*(d+x)-2) (r₁:=0) (r₂:=0)
      (β₁:=0) (β₂:=0) (γ₁:=n*d) (γ₂:=d) ih (single d x hx)

/-- The first two columns carry the prescribed diagonal fibers. -/
def Panel (d x w r : ℕ) : Prop :=
  ∃ p g, p+2*r+2=(d+x)*w ∧ g+r=d*(2*d+x-2) ∧
    Masked.Aug diagonal (2*d+x-2) (2*d+x) w r p 0 g

private theorem start {d x : ℕ} (hx : 3 ≤ x) : Panel d x 2 0 :=
  ⟨2*(d+x)-2,(2*d+x-2)*d,by omega,by ring,repeat_diag hx (by omega)⟩

private theorem append {d x w r n s : ℕ} (left : Panel d x w r)
    (right : Strip d x n s) (cap : r+s ≤ d*(2*d+x-2)) : Panel d x (w+n) (r+s) := by
  obtain ⟨α,γ,a,b,h⟩ := left
  obtain ⟨p,g,u,v,part⟩ := right
  let k := d*(2*d+x-2)-(r+s)
  refine ⟨α+p,k,?_,by dsimp [k];omega,?_⟩
  · rw [mul_add (d+x) w n]
    omega
  · rw [show γ=k+s by dsimp [k];omega] at h
    rw [show g=k+r by dsimp [k];omega] at part
    exact Masked.split_third (s:=diagonal) (γ:=k) (r₁:=r) (r₂:=s)
      (β₁:=0) (β₂:=0) h (Masked.ordinary part)

private theorem chain {d x w r n s : ℕ} (left : Panel d x w r)
    (right : Strip d x n s) (k : ℕ) (cap : r+s*k ≤ d*(2*d+x-2)) :
    Panel d x (w+n*k) (r+s*k) := by
  induction k with
  | zero => simpa using left
  | succ k ih =>
    rw [Nat.mul_succ s k] at cap
    rw [Nat.mul_succ n k,Nat.mul_succ s k,← Nat.add_assoc,← Nat.add_assoc]
    exact append (ih (by omega)) right (by omega)

/-- All columns after the first pair split into pairs, with one extra
singleton exactly when the width is odd. The two ordinary pair types
differ by one point, supplying every intermediate count. -/
private theorem assemble {d x w r : ℕ} (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d)
    (width : d+3*x+3 ≤ w) (price : 2*r=x*w+d) (cap : r ≤ d*(2*d+x-2)) :
    Panel d x w r := by
  let a := w%2
  let j := (w-2-a)/2
  have shape : w=2+1*a+2*j := by dsimp [j,a];omega
  have bound : x*a ≤ x := by
    have lo : a ≤ 1 := by dsimp [a];omega
    simpa using Nat.mul_le_mul_left x lo
  have room : d+2*x+x*a ≤ 2*j := by dsimp [a] at *;omega
  have fee : 2*r=2*(x*j)+d+2*x+x*a := by
    rw [price,shape]
    ring
  let k := r-x*j
  let i := j-k
  have sum : i+k=j := by dsimp [i,k];omega
  have fit : 2+1*a+2*i+2*k=w := by omega
  have count : 0+0*a+x*i+(x+1)*k=r := by
    have paid : k+x*j=r := by dsimp [k];omega
    nlinarith only [congrArg (x*·) sum,paid]
  have p := chain (start (d:=d) hx) unit_strip a (by omega)
  have q := chain p (plain (by omega) hx odd) i (by omega)
  have result := chain q (extra (by omega) hx odd) k (by omega)
  rwa [fit,count] at result

theorem panel {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let h := 4*d+x+y-5
    let L := 2*d+x-2
    Panel d x (h-3*L+3) ((d-x)*L+1) := by
  intro h L
  have size : 3*d+5*x ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x by omega)
    have prod := Nat.mul_le_mul (show 2*x ≤ d by omega) (show 3*d+5*x ≤ 5*d by omega)
    nlinarith only [prod,area,show 9 ≤ d by omega,Nat.mul_le_mul_right d (show 9 ≤ d by omega)]
  have H : h+5=4*d+x+y := by dsimp [h];omega
  have K : L+2=2*d+x := by dsimp [L];omega
  have span : h-3*L+3+(2*d+2*x)=y+4 := by omega
  have ld : L > 0 := by omega
  refine assemble hx odd hd (by omega) ?_ ?_
  · have prod := congrArg (·*L) (show d-x+x=d by omega)
    nlinarith only [prod,area,congrArg (d*·) K,congrArg (x*·) K,congrArg (x*·) span]
  · have prod := congrArg (·*L) (show d-x+x=d by omega)
    change (d-x)*L+1 ≤ d*L
    have pos := Nat.mul_pos (show 0<x by omega) ld
    rw [Nat.add_mul] at prod
    omega

end CriticalTensor.GapTransfers.OddPanels

/- # Two-axis reduction for odd shifts

Let A=2d+x, L=A−2 and H=4d+x+y−5. Write d=zx+p and q=2z+1.
After the initial width-2L cut, remove q identical first-axis panels
of width L, and then z−1 more last-axis panels of width 2L.
The remaining dimensions are X, A and X+3 where X=H−qL. The ordinary
point count is pX−2. The construction works at both parities of d. -/

namespace CriticalTensor.GapTransfers.OddPanels

open CriticalAugmented

/-- Each repeated panel sees the same first-axis fiber count, including
the ordinary samples in all other summands. -/
private theorem attach {w A L X r α γ R U V q : ℕ} (hx : 0 < X)
    (core : Masked.Aug Masked.firstMask X A w r (α+q*R) 0 γ)
    (block : Masked.Aug diagonal L A w R U 0 V)
    (sum : U+R=α+q*R+r) :
    Masked.Aug Masked.firstMask (X+q*L) A w (r+q*R) α 0 (γ+q*V) := by
  induction q generalizing α with
  | zero => simpa using core
  | succ q ih =>
    rw [Nat.succ_mul q R] at core sum
    have eq : α+R+q*R=α+(q*R+R) := by omega
    have left := ih (α:=α+R) (by rwa [eq]) (by omega)
    have mask : (fun i j k => Masked.firstMask (X+q*L+i) j k) = diagonal := by
      funext i j k
      simp [Masked.firstMask,diagonal,show X ≠ 0 by omega]
    have e : U=α+(r+q*R) := by omega
    have result := Masked.split_first (s:=Masked.firstMask)
      (a₁:=X+q*L) (a₂:=L) (b:=A) (c:=w) (α:=α)
      (r₁:=r+q*R) (r₂:=R) (β₁:=0) (β₂:=0) (γ₁:=γ+q*V) (γ₂:=V)
      left (by rw [mask,← e];exact block)
    simpa only [Nat.succ_mul q,← Nat.add_assoc] using result

def Middle (d x y q X : ℕ) : Prop :=
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  let R := (d-x)*L+1
  Masked.Aug Masked.firstMask X (2*d+x) (h-3*L+3) ((d-x)*X+1-q)
    (d-3*x+q*R) 0 (x*X+q-2)

/-- Restore all q identical first-axis panels. -/
theorem of_middle {d x y q X : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (hq : 3 ≤ q)
    (cut : X+q*(2*d+x-2)=4*d+x+y-5) (big : 9 ≤ X)
    (fit : q ≤ (d-x)*X+1) (core : Middle d x y q X) : OddRest d x y := by
  let h := 4*d+x+y-5
  let w := h-3*(2*d+x-2)+3
  let L := 2*d+x-2
  let R := (d-x)*L+1
  let α := d-3*x
  let γ := x*X+q-2
  obtain ⟨u,v,head,tail,block⟩ := panel hx odd hd area
  change X+q*L=h at cut
  change u+2*R+2=(d+x)*w at head
  change v+R=d*L at tail
  have ample : 3*L ≤ h := by
    have h₁ := Nat.mul_le_mul_right L hq
    omega
  have width : w+3*L=h+3 := by dsimp only [w,L] at *; omega
  have dt : d-x+x=d := by omega
  have slots : (d-x)*X+1-q+q*R=(d-x)*h+1 := by
    rw [← cut]
    dsimp only [R]
    nlinarith only [Nat.sub_add_cancel fit]
  have count : γ+q*v=x*h-2 := by
    have lv : v+1=x*L := by
      dsimp only [R] at tail
      nlinarith only [tail, congrArg (·*L) dt]
    have g : γ+2=x*X+q := by dsimp only [γ];omega
    have whole : γ+q*v+2=x*h := by
      rw [← cut]
      nlinarith only [g,congrArg (q*·) lv]
    omega
  have price : u+R=α+q*R+((d-x)*X+1-q) := by
    rw [Nat.add_assoc,Nat.add_comm (q*R),slots]
    have c := (double_wide_cost hx (by omega) area).1
    change d+3*x+(x*h-2)=(2*d+x)*L at c
    have high : 2 ≤ x*h := by
      have := Nat.mul_le_mul hx (show 9 ≤ h by omega)
      omega
    have va : α+3*x=d := Nat.sub_add_cancel hd
    have eqR : R=(d-x)*L+1 := rfl
    nlinarith only [c,Nat.sub_add_cancel high,head,va,eqR,
      congrArg ((d+x)*·) width,congrArg (·*h) dt,congrArg (·*L) dt]
  have result := attach (q:=q) (r:=(d-x)*X+1-q) (α:=α) (γ:=γ)
    (w:=w) (A:=2*d+x) (L:=L) (R:=R) (by omega) core block price
  rw [cut,slots,count] at result
  exact result

end CriticalTensor.GapTransfers.OddPanels

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace OddPanels

private theorem repeat_last {d x X w r α γ m n : ℕ}
    (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d) (big : 9 ≤ X)
    (count : m+(x*X-2)=(2*d+x)*(2*d+x-2))
    (core : Masked.Aug Masked.firstMask X (2*d+x) w r α 0 (γ+n*(x*X-2)))
    (room : γ+(r+n*(x*X-2))=(d-x)*X+1+(x*X-2)) :
    Masked.Aug Masked.firstMask X (2*d+x) (w+n*(2*(2*d+x-2))) (r+n*(x*X-2))
      (α+n*m) 0 γ := by
  induction n generalizing γ with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n (x*X-2)] at core room
    have eq : γ+(x*X-2)+n*(x*X-2)=γ+(n*(x*X-2)+(x*X-2)) := by omega
    have left := ih (γ:=γ+(x*X-2)) (by rwa [eq]) (by omega)
    have right := double_wide hx odd hd big (w+n*(2*(2*d+x-2))) count
    rw [show (d-x)*X+1=γ+(r+n*(x*X-2)) by omega] at right
    have result := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
      (r₁:=r+n*(x*X-2)) (r₂:=x*X-2) (β₁:=0) (β₂:=0) left right
    simpa only [Nat.succ_mul n,← Nat.add_assoc] using result

end OddPanels

/-- Write d=zx+p and q=2z+1. Remove q first-axis panels of width L
and z−1 last-axis panels of width 2L, where L=2d+x−2.
The remaining two outside widths differ by three. -/
theorem odd_linear_implies_rest {d x y z p X : ℕ}
    (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2)
    (hz : 1 ≤ z) (hp : 1 ≤ p) (divide : d=z*x+p)
    (cut : X+(2*z+1)*(2*d+x-2)=4*d+x+y-5) (big : 9 ≤ X)
    (core : OddLinear d x p X) : OddRest d x y := by
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  let R := (d-x)*L+1
  let q := 2*z+1
  let n := z-1
  let γ := x*X+q-2
  let m := d+3*x+x*(q*L)
  let num := (2*d+x-2*p)*X+3*x+5*d
  change X+q*L=h at cut
  have hpos : 2 ≤ x*h := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx (by omega))
  have xpos : 2 ≤ x*X := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx big)
  have qn : q=2*n+3 := by dsimp [q,n];omega
  have hq : 3 ≤ q := by omega
  have px : p+n*x=d-x := by
    have eq := congrArg (·*x) (show n+1=z by dsimp [n];omega)
    rw [Nat.add_mul,one_mul] at eq
    omega
  have count : m+(x*X-2)=(2*d+x)*L := by
    have e := (double_wide_cost hx (by omega) area).1
    change d+3*x+(x*h-2)=(2*d+x)*L at e
    dsimp only [m]
    nlinarith only [e,congrArg (x*·) cut,Nat.sub_add_cancel hpos,Nat.sub_add_cancel xpos]
  have width : X+3+n*(2*L)=h-3*L+3 := by
    have e := congrArg (·*L) qn
    have eq : X+3+n*(2*L)+3*L=h+3 := by nlinarith only [cut,e]
    omega
  have ps : 2 ≤ p*X := le_trans (by omega : 2 ≤ X) (Nat.le_mul_of_pos_left X hp)
  have pay : p*X-2+n*(x*X-2)+q=(d-x)*X+1 := by
    nlinarith only [congrArg (·*X) px,congrArg (n*·) (Nat.sub_add_cancel xpos),
      Nat.sub_add_cancel ps,qn]
  have fit : q ≤ (d-x)*X+1 := by omega
  have samples : p*X-2+n*(x*X-2)=(d-x)*X+1-q := by omega
  have gt : γ+2=x*X+q := by dsimp [γ];omega
  have extra : γ+n*(x*X-2)=(d-p)*X+1 := by
    have high : x ≤ d := by omega
    have pt : p ≤ d := by omega
    nlinarith only [gt,pay,Nat.sub_add_cancel ps,
      congrArg (·*X) (Nat.sub_add_cancel high),congrArg (·*X) (Nat.sub_add_cancel pt)]
  have price : num/2+n*m=d-3*x+q*R := by
    have qx : 2*d+x-2*p=q*x := by
      have eq : q*x=2*(z*x)+x := by dsimp [q];ring
      omega
    have block : m+x*X=2*R+3*x*L := by
      dsimp only [R]
      nlinarith only [count,Nat.sub_add_cancel xpos,
        congrArg (·*L) (show d-x+x=d by omega)]
    have eq : num+2*(n*m)=2*(d-3*x+q*R) := by
      have gm : m=d+3*x+x*(q*L) := rfl
      dsimp only [num]
      rw [qx]
      nlinarith only [gm,congrArg (q*·) block,congrArg (·*m) qn,Nat.sub_add_cancel hd]
    omega
  have result := OddPanels.repeat_last (n:=n) (w:=X+3) (r:=p*X-2)
    (γ:=γ) (m:=m) (α:=num/2) hx odd hd big count (by rw [extra];exact core) (by omega)
  change Masked.Aug Masked.firstMask X (2*d+x) (X+3+n*(2*L)) _ _ _ _ at result
  rw [width,samples,price] at result
  exact OddPanels.of_middle hx odd hd area hq cut big fit result

end CriticalTensor.GapTransfers

/- # Automatic choice of a linear-size core for odd shifts

For odd x≥3 satisfying the area equation, d modulo x is at least two.
Thus the canonical division d=zx+p with z=floor(d/x) always leaves
a positive height X, sufficient for the double-width construction.
The remaining three dimensions are less than 5d. -/

namespace CriticalTensor.GapTransfers

def oddHeight (d x y : ℕ) :=
  4*d+x+y-5-(2*(d/x)+1)*(2*d+x-2)

def OddCore (d x y : ℕ) := OddLinear d x (d%x) (oddHeight d x y)

private theorem no_small_remainder {x a b c : ℕ} (lo : 1 ≤ c) (hi : c < x)
    (eq : x*a=x*b+c) : False := by
  have less : b < a := by
    by_contra! rev
    have h := Nat.mul_le_mul_left x rev
    omega
  have next := Nat.mul_le_mul_left x less
  rw [Nat.mul_succ] at next
  omega

theorem odd_bounds {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let h := 4*d+x+y-5
    let L := 2*d+x-2
    let z := d/x
    let p := d%x
    let X := oddHeight d x y
    3 ≤ z ∧ 2 ≤ p ∧ p < x ∧ d=z*x+p ∧ X+(2*z+1)*L=h ∧
      9 ≤ X ∧ X < 2*L ∧ X+3 < 5*d ∧
      x*X+d+3*x=2*p*L+2 := by
  intro h L z p X
  have pos : 0<x := by omega
  have reps : 3 ≤ z := (Nat.le_div_iff_mul_le pos).mpr hd
  have bound : p < x := Nat.mod_lt _ pos
  have divide : d=z*x+p := by rw [Nat.mul_comm z x]; exact (Nat.div_add_mod d x).symm
  have hp : 2 ≤ p := by
    by_contra! small
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · have eq : d=z*x := by omega
      apply no_small_remainder (x:=x) (a:=y+5*z) (b:=4*z*d) (c:=2) (by decide) (by omega)
      nlinarith only [area,eq,congrArg (·*d) eq]
    · have eq : d=z*x+1 := by omega
      apply no_small_remainder (x:=x) (a:=y+5*z) (b:=4*z*(d+1)) (c:=1) (by decide) (by omega)
      nlinarith only [area,eq,congrArg (·*d) eq]
  have high : 9 ≤ h := by dsimp [h];omega
  have size : L+2=2*d+x := by dsimp [L];omega
  have cost := (double_wide_cost hx (by omega) area).1
  change d+3*x+(x*h-2)=(2*d+x)*L at cost
  have hpos : 2 ≤ x*h := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx high)
  have eq : 2*d+x=(2*z+1)*x+2*p := by nlinarith only [divide]
  have exactCost : x*h+d+3*x=x*((2*z+1)*L)+2*p*L+2 := by
    nlinarith only [cost,congrArg (·*L) eq,Nat.sub_add_cancel hpos]
  have room : 9+(2*z+1)*L ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have lower := Nat.mul_le_mul_right L hp
    nlinarith only [exactCost, lower, size, hd, hx]
  have cut : X+(2*z+1)*L=h := by
    change h-(2*z+1)*L+(2*z+1)*L=h
    omega
  have id : x*X+d+3*x=2*p*L+2 := by nlinarith only [exactCost,congrArg (x*·) cut]
  have upper : X < 2*L := by
    by_contra! large
    have lhs := Nat.mul_le_mul_left x large
    have rhs := Nat.mul_le_mul_right L bound.le
    nlinarith only [id,lhs,rhs,hx,Nat.zero_le d]
  exact ⟨reps,hp,bound,divide,cut,by omega,upper,by omega,id⟩

theorem odd_core_implies_rest {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddCore d x y) : OddRest d x y := by
  obtain ⟨reps,pos,_,divide,cut,big,_⟩ := odd_bounds hx hd area
  exact odd_linear_implies_rest hx odd hd area (by omega) (by omega) divide cut big core

theorem of_odd_core {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddCore d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) :=
  of_odd_rest hx odd hd area (odd_core_implies_rest hx odd hd area core)

end CriticalTensor.GapTransfers

/- # Reduction to initial rows for arbitrary shifts

In the canonical division d = zx + p, the first possible quotient
z = 3 gives a lower bound for the height. This supplies the size
conditions of both extension steps and the repeated two-row block.
Only the initial masked rows require a separate construction.
-/

namespace CriticalTensor.GapTransfers

theorem odd_pair_bounds {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let p := d%x
    let X := oddHeight d x y
    2 ≤ p ∧ 14*p ≤ X+5 ∧ x*X+3*x+4*p+d=2*p*(2*d+x)+2 := by
  intro p X
  obtain ⟨reps,hp,_,division,_,_,_,_,price⟩ := odd_bounds hx hd area
  change 2 ≤ p at hp
  change d=d/x*x+p at division
  change x*X+d+3*x=2*p*(2*d+x-2)+2 at price
  have balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2 := by
    have charge := congrArg (2*p*·) (show 2*d+x-2+2=2*d+x by omega)
    nlinarith only [price,charge]
  refine ⟨hp,?_,balance⟩
  have base : 3*x+p ≤ d := by
    have := Nat.mul_le_mul_right x reps
    omega
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le base
  have high : 14*p*x < (X+6)*x := by
    nlinarith only [balance,eq,congrArg (p*·) eq,hp,Nat.mul_le_mul_right p hp,
      Nat.mul_le_mul_right r (show 1 ≤ 4*p by omega)]
  have := Nat.lt_of_mul_lt_mul_right high
  omega

/-- The sharper bound by four times the original index has an exact
criterion involving only the side, the index and its residue. -/
theorem odd_height_four_iff {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let p := d%x
    oddHeight d x y ≤ 4*d ↔ 2*p*x+2 ≤ (4*(x-p)+1)*d+3*x+4*p := by
  intro p
  have hp : p < x := Nat.mod_lt _ (by omega)
  have price := (odd_pair_bounds hx hd area).2.2
  change x*oddHeight d x y+3*x+4*p+d=2*p*(2*d+x)+2 at price
  have step := congrArg (·*d) (Nat.sub_add_cancel hp.le)
  constructor
  · intro low
    nlinarith only [price,step,Nat.mul_le_mul_left x low]
  intro small
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
  nlinarith only [price,step,small]

theorem odd_height_four_of_residue {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (low : 7*(d%x) ≤ 6*x+3) :
    oddHeight d x y ≤ 4*d := by
  apply (odd_height_four_iff hx hd area).mpr
  have hp := (odd_pair_bounds hx hd area).1
  have bound : 2*(d%x) ≤ 3*(4*(x-d%x)+1)+3 := by omega
  nlinarith only [Nat.mul_le_mul_right x bound,Nat.mul_le_mul_left (4*(x-d%x)+1) hd,hp]

/-- This example has d ≥ 3x and odd x, but a height greater than 4d. -/
theorem odd_height_above_four :
    53*3277+5*209=4*209*209+2 ∧ oddHeight 209 53 3277=878 ∧ 4*209<878 := by
  decide +kernel

/-- The repeated panel is automatic under its parity and room conditions.
Only a masked problem of height h is supplied by the caller. -/
theorem automatic_linear {d x y X B t p u m h n : ℕ}
    (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (residue : p=d%x) (height : X=oddHeight d x y)
    (wide : 4*p ≤ B) (parity : B%2=t%2) (cap : B ≤ 2*d+t)
    (small : t ≤ x) (fit : t+2*p ≤ B) (hr : 4 ≤ 2*p-u) (hk : 4 ≤ t-m)
    (even : (t-m)%2=0 ∨ (2*p-u)%2=0)
    (pad : (X+3-(2*p-u))%2=0 ∨ B%2=(t-m)%2)
    (relation : u*(B-2)+2=m*(X+3)) (hh : 1 ≤ h) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-t-2*p)/2)+1)
    (head : PairHead B X t p u m h) :
    OddLinear d x p X := by
  subst p X
  obtain ⟨hp,high,balance⟩ := odd_pair_bounds hx hd area
  have block := general_block hp (by omega) (by omega) hr hk fit (by omega)
    (by omega) even pad relation parity
  exact pair_reassemble_free hp wide (by omega) parity cap
    small fit (by omega) hh split room balance block head
/-- For an odd shift, the linear interpolation result supplies the span. -/
theorem automatic_pair {d x y X B t p u m h n : ℕ}
    (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (residue : p=d%x) (height : X=oddHeight d x y)
    (wide : 4*p ≤ B) (parity : B%2=t%2) (cap : B ≤ 2*d+t)
    (small : t ≤ x) (fit : t+2*p ≤ B) (hr : 4 ≤ 2*p-u) (hk : 4 ≤ t-m)
    (even : (t-m)%2=0 ∨ (2*p-u)%2=0)
    (pad : (X+3-(2*p-u))%2=0 ∨ B%2=(t-m)%2)
    (relation : u*(B-2)+2=m*(X+3)) (hh : 1 ≤ h) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-t-2*p)/2)+1)
    (head : PairHead B X t p u m h) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have result := automatic_linear hx hd area residue height wide parity cap small fit hr hk
    even pad relation hh split room head
  subst p X
  exact of_odd_core hx odd hd area result

end CriticalTensor.GapTransfers

/- # Nine or eighteen initial rows for every residue at least five

The middle width is approximately half the height. If the resulting
effective shift would be too small, its value is increased by pairs to
absorb the excess of the middle width above twice the original index.
The number of such corrections is bounded by the number of complete
steps of length twelve above height sixty-five.
-/

namespace CriticalTensor.GapTransfers

/-- The only interpolation problem left after automatic row pairing. -/
def BoundedHead (d p X m B t₀ : ℕ) : Prop :=
  let q := (B-2*d-t₀)/2
  PairHead B X (t₀+2*q) p (2*m) m (9*m)

private theorem bounded_sizes {d x y p X : ℕ}
    (hx : 7 ≤ x) (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2)
    (residue : p=d%x) (height : X=oddHeight d x y) :
    14*p ≤ X+5 ∧ X+5 ≤ 4*d+2*x ∧ X ≤ 6*(d-p) := by
  have enough : 3 ≤ x := by omega
  have low := (odd_pair_bounds enough hd area).2.1
  obtain ⟨reps,_,less,divide,_,_,upper,_⟩ := odd_bounds enough hd area
  subst p X
  have hh := Nat.mul_le_mul_right x reps
  omega

private theorem shift_choice {B t₀ d q : ℕ} (parity : B%2=t₀%2)
    (index : q=(B-2*d-t₀)/2) :
    (q=0 ∧ B ≤ 2*d+t₀) ∨ (B=2*d+t₀+2*q ∧ t₀ ≤ B-2*d) := by
  omega

/-- Explicit size and room guarantees for the initial rows, including
the number of corrections that can be charged to length-twelve steps. -/
theorem bounded_pair_limits {d x y p X m B t₀ : ℕ}
    (hx : 7 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (residue : p=d%x) (height : X=oddHeight d x y)
    (hp : 5 ≤ p) (mode : m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0)
    (width : B=(X+4+m)/2) (lo : 4+m ≤ t₀) (hi : t₀ ≤ 7)
    (parity : B%2=t₀%2) (initial : X=65 → t₀=5) :
    let q := (B-2*d-t₀)/2
    65 ≤ X ∧ q ≤ (X-65)/12 ∧ t₀+2*q+2*p ≤ B ∧
    3*m*((X-9*m)/2) ≤ (9*m)*((B-(t₀+2*q)-2*p)/2)+1 ∧ 14*p ≤ X+5 := by
  intro q
  obtain ⟨low,_,high⟩ := bounded_sizes hx hd area residue height
  have choices := shift_choice (d:=d) (q:=q) parity rfl
  have cheap : (X-9*m)/2 ≤ 3*((B-(t₀+2*q)-2*p)/2) := by
    clear area residue height
    rcases mode with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases choices with h|h <;> omega
  refine ⟨by omega,by omega,by omega,?_,low⟩
  have h := Nat.mul_le_mul_left (3*m) cheap
  rw [← Nat.mul_assoc,show 3*m*3=9*m by omega] at h
  omega

private theorem mode_data {m p X B t : ℕ}
    (mode : m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0) (width : B=(X+4+m)/2)
    (hp : 5 ≤ p) (low : 14*p ≤ X+5) (parity : B%2=t%2) (hk : 4 ≤ t-m) :
    4*p ≤ B ∧ 4 ≤ 2*p-2*m ∧ (2*p-2*m)%2=0 ∧
      ((X+3-(2*p-2*m))%2=0 ∨ B%2=(t-m)%2) ∧
      2*m*(B-2)+2=m*(X+3) ∧ 1 ≤ 9*m ∧ X=9*m+2*((X-9*m)/2) := by
  rcases mode with ⟨rfl,_⟩|⟨rfl,_⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem shift_data {d x m X B t₀ q : ℕ} (hx : 7 ≤ x)
    (mode : m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0) (width : B=(X+4+m)/2)
    (upper : X+5 ≤ 4*d+2*x) (lo : 4+m ≤ t₀) (hi : t₀ ≤ 7)
    (parity : B%2=t₀%2) (index : q=(B-2*d-t₀)/2) :
    let t := t₀+2*q
    B%2=t%2 ∧ B ≤ 2*d+t ∧ t ≤ x ∧ 4 ≤ t-m := by
  have choices := shift_choice parity index
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The linear conclusion holds for both parities of the shift. -/
theorem bounded_linear {d x y p X m B t₀ : ℕ}
    (hx : 7 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (residue : p=d%x) (height : X=oddHeight d x y)
    (hp : 5 ≤ p) (mode : m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0)
    (width : B=(X+4+m)/2) (lo : 4+m ≤ t₀) (hi : t₀ ≤ 7)
    (parity : B%2=t₀%2) (initial : X=65 → t₀=5)
    (head : BoundedHead d p X m B t₀) :
    OddLinear d x p X := by
  let q := (B-2*d-t₀)/2
  obtain ⟨_,_,fit,room,low⟩ :=
    bounded_pair_limits hx hd area residue height hp mode width lo hi parity initial
  have upper := (bounded_sizes hx hd area residue height).2.1
  obtain ⟨par,cap,small,hk⟩ :=
    shift_data (q:=q) hx mode width upper lo hi parity rfl
  obtain ⟨wide,hr,even,pad,eq,hh,split⟩ := mode_data mode width hp low par hk
  rw [show 3*m=2*m+m by omega] at room
  exact automatic_linear (by omega) hd area residue height wide par cap small fit
    hr hk (.inr even) pad eq hh split room head

/-- Either nine or eighteen initial rows suffice for the whole span. -/
theorem bounded_pair {d x y p X m B t₀ : ℕ}
    (hx : 7 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) (residue : p=d%x) (height : X=oddHeight d x y)
    (hp : 5 ≤ p) (mode : m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0)
    (width : B=(X+4+m)/2) (lo : 4+m ≤ t₀) (hi : t₀ ≤ 7)
    (parity : B%2=t₀%2) (initial : X=65 → t₀=5)
    (head : BoundedHead d p X m B t₀) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have result := bounded_linear hx hd area residue height hp mode width lo hi parity initial head
  subst p X
  exact of_odd_core (by omega) odd hd area result

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsFlex28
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
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@J 0
abbrev d:=@I 0
abbrev e:=@K 0
abbrev f:=@C 0
abbrev g:=@D 0
abbrev h:=@E 0
abbrev i:=@G 0
abbrev j:=@F 0
abbrev k:=@D 3
abbrev l:=@H 0
abbrev m:=@A 3
abbrev n:=@L 0
abbrev o:=@B 3
abbrev p:=@C 3
abbrev q:=@E 3
abbrev r:=@J 2

lemma hL:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma hM:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma hN:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma uJ:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev aA:=mz 2 2 1
abbrev hO:=d uJ (N aA)
lemma uK:M 1 2 4 0 4 0 0 1 0 3 0:=P rfl
abbrev bK:=mz 2 4 1
lemma uL:M 1 8 2 0 0 0 0 1 0 5 0:=P rfl
abbrev bX:=my 2 8 4
abbrev cW:=b bX bX
lemma uN:M 1 7 2 0 0 0 0 1 0 13 0:=P rfl
lemma aG:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev bL:=my 2 4 2
abbrev cX:=b bL bL
abbrev aS:=f aG cX
lemma uP:M 1 2 2 0 0 0 0 1 0 20 0:=P rfl
abbrev aC:=mz 2 2 2
lemma uQ:M 1 2 2 0 0 0 0 1 0 22 0:=P rfl
lemma uR:M 1 2 2 0 0 0 0 1 0 24 0:=P rfl
lemma uS:M 1 3 3 0 3 0 0 1 0 26 0:=P rfl
abbrev aD:=mz 3 3 2
lemma uU:M 2 29 1 0 15 0 26 1 0 0 4:=R rfl
lemma hP:M 1 2 2 0 0 0 0 1 0 0 5:=P rfl
abbrev hQ:=d hP (N (V aC))
abbrev bC:=mr 2 3
abbrev bY:=B 1 bC bC
abbrev eK:=mz 2 8 1
abbrev bZ:=b eK eK
abbrev hR:=mz 2 16 1
lemma uV:M 2 29 1 0 15 0 26 1 0 0 7:=R rfl
lemma uW:M 2 29 1 0 15 0 26 1 0 0 8:=R rfl
lemma uX:M 2 29 1 0 15 0 26 1 0 0 9:=R rfl
lemma uY:M 2 4 1 0 0 1 2 1 0 0 10:=R rfl
lemma hS:M 2 4 1 0 2 0 2 1 0 0 11:=R rfl
lemma uZ:M 2 4 1 0 0 1 2 1 0 0 12:=R rfl
lemma u0:M 2 4 1 0 2 0 2 1 0 0 13:=R rfl
abbrev bM:=X 0 0 0 aC (V aC)
abbrev cY:=Z 2 0 0 bM (U bM)
abbrev cZ:=j cY cY
abbrev c0:=my 2 5 3
abbrev aT:=mr 2 4
abbrev hT:=B 1 aT aT
abbrev hU:=Z 0 0 2 (U (V (U aA))) hT
abbrev aE:=mz 2 5 1
abbrev aY:=h bM aG
abbrev aU:=g aE aY
abbrev bN:=g aE aU
abbrev hV:=f bN bN
abbrev u1:=K 2 (e (e (e (K 2 (e (c (c (c (e hL (c hM (e hN hO))) (d uK (N bK))) (e (d uL (N (V (my 2 8 8)))) (N (V cW)))) (c (e (d uN (N (V (my 2 7 7)))) (N (V aS))) (e (c (e (d uP (N aC)) (N (U (V (U aA))))) (c (e (d uQ (N aC)) (N (U (V (U aA))))) (c (e (d uR (N aC)) (N (U (V (U aA))))) (d uS (N aD))))) (N (V (U (my 2 9 5))))))) uU) (c (c (r hQ (N (V (U bY)))) (N (V bZ))) (N (V (b hR hR))))) uV) uW) uX) (r (c (c (e uY (e hS (e uZ u0))) (N cY)) (N (V (i cZ cZ)))) (N (V (f (D 2 c0 (D 2 c0 hU)) hV))))
lemma u2:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma u3:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev b0:=c u2 u3
lemma u4:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma u5:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
abbrev eL:=c u4 u5
lemma u6:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma u7:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
abbrev hW:=d b0 (d eL (e u6 u7))
abbrev aZ:=mz 3 3 1
abbrev a0:=mz 3 3 3
abbrev hX:=X 0 0 0 (V a0) a0
abbrev aL:=a a0 hX
abbrev b1:=Z 6 0 0 (U (V (U aZ))) aL
abbrev eM:=my 2 4 4
abbrev a1:=i aG aG
abbrev eN:=my 3 4 3
abbrev hY:=my 2 3 2
abbrev bD:=mr 2 2
abbrev eO:=b bD aA
abbrev b2:=Z 1 0 1 (V (U aA)) (U eO)
abbrev c1:=D 1 hY b2
abbrev b3:=l bC aG
abbrev hZ:=E 2 eN (Z 1 0 2 (V b1) (V (U (O 1 c1 b3))))
abbrev aB:=mz 2 3 1
abbrev aJ:=l aB aG
abbrev b4:=f aJ aJ
abbrev h0:=h bC b4
abbrev h1:=C 1 h0 h0
abbrev aF:=mz 2 7 1
abbrev b5:=j aS aS
abbrev h2:=g aF b5
abbrev h3:=a (mz 5 7 3) h2
abbrev c2:=mr 2 5
abbrev h4:=B 1 c2 c2
abbrev h5:=D 4 c2 (F 2 h4 h4)
abbrev eP:=E 5 aE h5
abbrev eQ:=mz 6 10 3
abbrev c3:=b aE aE
abbrev eR:=mz 2 10 1
abbrev eS:=b eR eR
abbrev h6:=Z 2 0 0 (U c3) eS
abbrev eT:=mz 4 5 1
abbrev h7:=a eT eT
abbrev c4:=my 2 4 3
abbrev c5:=g c4 cY
abbrev h8:=g aT cX
abbrev eU:=O 1 h8 h8
abbrev b6:=h aB aJ
abbrev eV:=a eN b6
abbrev eW:=mz 4 6 2
abbrev c6:=b aT bL
abbrev h9:=O 1 c6 c6
abbrev c7:=E 2 c6 h9
abbrev iA:=m eW c7
abbrev bE:=mz 2 6 1
abbrev aI:=my 2 6 3
abbrev a2:=D 2 bC bY
abbrev eX:=q aB a2
abbrev b7:=q aB eX
abbrev aO:=q aB b7
abbrev b8:=k bE aO
abbrev b9:=H 3 aI (k bE b8)
abbrev iB:=q bE b9
abbrev eY:=h aB b4
abbrev c8:=j eY eY
abbrev c9:=h aB b6
abbrev eZ:=i c9 c9
abbrev iC:=p (f iB c8) (p c8 (i aO eZ))
abbrev iD:=D 12 (my 4 29 20) (A 6 iC iC)
lemma Cv:M 9 29 14 45 83 0 40 1 0 0 0:=I 41 u1 (K 24 (J 10 (K 2 (J 4 (J 1 (e hW (N (U (V (U (ml 2 7 0 3 6 0)))))) (N (U (V (U (H 1 b1 (a (mr 4 4) (g eM a1)))))))) (N (V (U (G 2 hZ hZ))))) (N (V (U (g h1 (f h3 h3)))))) (N (V (U (B 5 (n eP (a eQ eQ)) (B 5 (g (my 2 15 10) (j h6 h6)) (B 5 (f h7 hV) (p (E 2 c5 eU) (L 3 eV iA))))))))) (N (V (B 12 iD iD))))
lemma iE:M 1 6 2 0 0 0 0 1 0 2 0:=P rfl
abbrev dA:=mz 2 6 2
abbrev iF:=d iE (N (V dA))
abbrev aV:=j aS b5
abbrev dB:=i aJ aJ
abbrev e0:=g aI dB
abbrev iG:=h aI (i e0 e0)
abbrev aW:=Z 2 0 0 (U (V (U aA))) bM
abbrev e1:=O 0 aW aW
abbrev iH:=f e1 e1
abbrev dC:=b iH iH
abbrev iI:=h (my 4 6 5) (b dC dC)
lemma Cw:M 9 6 14 0 20 45 21 1 0 2 0:=e (e (d iF (N (U (V (U aV))))) (N (U (V (U (a iG iG)))))) (N (U (V (b iI iI))))
lemma vE:M 1 6 6 0 6 3 0 1 0 2 0:=P rfl
abbrev aQ:=mz 6 6 5
abbrev bF:=j aY aY
abbrev iJ:=h eM bF
abbrev e2:=i iJ iJ
abbrev dD:=mz 7 7 4
abbrev iK:=l aF aV
abbrev iL:=a dD (a dD (X 21 0 0 dD (V (X 21 0 0 (V dD) iK))))
lemma Cx:M 9 6 14 0 34 45 12 1 0 2 0:=d (e (d vE (N aQ)) (N e2)) (N (U (i iL iL)))
lemma vF:M 1 14 6 0 48 0 4 1 0 0 2:=P rfl
abbrev a3:=b aB aB
abbrev bO:=Z 2 0 0 (U a3) a3
abbrev iM:=h bD bO
abbrev iN:=my 4 7 2
abbrev iO:=j iM (a iN iN)
abbrev cA:=g (mz 2 15 1) (f aS cW)
abbrev e3:=a (my 3 15 10) cA
abbrev iP:=my 2 14 7
abbrev iQ:=b (mr 2 14) iP
abbrev iR:=f (B 1 (my 3 14 6) (B 1 (my 2 14 10) iQ)) e3
abbrev iS:=B 1 iR iR
lemma Cy:M 9 29 6 6 92 0 79 1 0 0 2:=I 4 (c (I 2 vF (N (V (C 1 iO iO)))) (N (V (b e3 e3)))) (N (V (U (B 2 iS iS))))
lemma vL:M 1 6 6 0 12 0 2 1 0 0 2:=P rfl
abbrev a4:=b bE aI
abbrev e4:=Y 3 0 0 bO (U a4)
abbrev e5:=j bO e4
abbrev a5:=h bC aJ
abbrev a6:=f a1 a1
abbrev cB:=n aG a6
abbrev iT:=my 3 15 8
abbrev bG:=b bE bE
abbrev cC:=g aI bG
abbrev aR:=mz 3 9 1
abbrev e6:=a aR aR
abbrev a7:=g aF aS
abbrev iU:=f a7 a7
abbrev e7:=q aB aO
abbrev iV:=p (g h1 (b iU iU)) (g (f e7 a6) (b cA cA))
lemma Cz:M 9 29 6 15 56 0 70 1 0 0 2:=I 10 (J 3 (r (d vL (N (V e5))) (N (V (g (C 1 a5 a5) dC)))) (N (V (b (o (my 3 15 9) (f b7 cB)) (b iT (f cC e6)))))) (N (V (U (B 5 iV iV))))
abbrev aH:=n aG a1
abbrev e8:=mz 6 7 3
abbrev e9:=a e8 e8
abbrev iW:=h aH (a e8 e9)
abbrev fA:=b iW iW
lemma CA:M 9 6 6 0 18 6 21 1 0 2 2:=(N (U (V fA)))
abbrev iX:=f aL aL
abbrev iY:=Z 6 0 0 (U aL) iX
abbrev iZ:=b iY iY
abbrev fB:=b iZ iZ
lemma CB:M 9 6 6 0 24 6 12 1 0 2 2:=(N (U (V fB)))
abbrev i0:=i eV eV
abbrev i1:=my 5 6 5
abbrev i2:=mz 5 5 2
abbrev dE:=mz 5 5 4
abbrev cD:=l aE bN
abbrev i3:=h i2 (a dE (a dE (X 5 0 0 dE (V cD))))
lemma CC:M 9 6 6 0 12 15 21 1 0 2 2:=(N (U (V (Z 12 0 0 (U (V (U (b i0 i0)))) (V (U (b i1 i3)))))))
abbrev aM:=my 3 6 3
abbrev dF:=b aM aH
abbrev i4:=i dF dF
abbrev i5:=n (Z 0 0 0 (U (V (U aL))) (V (U aL))) i4
abbrev fC:=b i5 i5
lemma CD:M 9 6 6 0 18 15 12 1 0 2 2:=(N (U (V (U fC))))
lemma vN:M 2 6 1 0 0 0 5 1 0 0 0:=R rfl
lemma vO:M 2 5 1 0 0 0 4 1 0 1 1:=R rfl
lemma vP:M 1 2 4 0 4 0 0 1 0 6 0:=P rfl
lemma vQ:M 2 8 1 0 4 0 6 1 0 0 4:=R rfl
lemma vR:M 2 8 1 0 4 0 6 1 0 0 5:=R rfl
lemma vS:M 2 8 1 0 4 0 6 1 0 0 6:=R rfl
lemma vT:M 2 8 1 0 4 0 6 1 0 0 7:=R rfl
lemma vU:M 2 8 1 0 4 0 6 1 0 0 8:=R rfl
lemma vV:M 2 8 1 0 4 0 6 1 0 0 9:=R rfl
lemma vW:M 2 8 1 0 4 0 6 1 0 0 10:=R rfl
lemma vX:M 2 8 1 0 4 0 6 1 0 0 11:=R rfl
lemma vY:M 2 8 1 0 4 0 6 1 0 0 12:=R rfl
abbrev vZ:=e (e (e (e (e (e (e (e (e (c (e vN (c hM (e vO (c hO (N (V aG)))))) (d vP (N bK))) vQ) vR) vS) vT) vU) vV) vW) vX) vY
lemma v0:M 1 10 2 0 0 0 0 1 0 8 0:=P rfl
abbrev i6:=my 2 10 10
abbrev i7:=mz 10 11 5
lemma v1:M 1 2 2 0 0 0 0 1 0 0 13:=P rfl
abbrev i8:=my 2 6 2
abbrev a8:=my 2 10 5
lemma v2:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma v3:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
lemma v4:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma v5:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
abbrev i9:=e v4 v5
lemma v6:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma v7:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev fD:=c v6 v7
lemma v8:M 3 2 1 0 0 0 3 1 8 0 0:=R rfl
lemma v9:M 3 2 1 0 0 0 3 1 8 0 1:=R rfl
abbrev jA:=e v8 v9
lemma wA:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma wB:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
abbrev jB:=e wA wB
lemma wC:M 2 2 1 0 0 0 2 1 13 0 0:=R rfl
lemma wD:M 2 2 1 0 0 0 2 1 13 0 1:=R rfl
lemma wE:M 3 1 2 0 0 3 0 1 15 0 0:=Q rfl
lemma wF:M 3 1 2 0 0 3 0 1 15 1 0:=Q rfl
abbrev jC:=D 1 (my 2 8 5) (Z 1 1 0 (U (b bC aB)) c3)
abbrev jD:=L 3 aG a2
abbrev fE:=q aB jD
abbrev dG:=q aB fE
abbrev fF:=q aB dG
abbrev jE:=k (my 2 16 11) (p eY (q aB fF))
abbrev fG:=o jE jE
abbrev jF:=my 5 7 4
abbrev jG:=mz 5 5 3
abbrev aX:=mz 4 5 2
abbrev dH:=h bD aW
abbrev bH:=my 3 4 2
abbrev cE:=O 3 aJ a2
abbrev fH:=H 3 bH cE
abbrev jH:=O 3 (B 1 dH dH) fH
abbrev fI:=E 5 aX (H 5 aX jH)
abbrev jI:=A 5 i1 fI
abbrev jJ:=my 5 8 4
abbrev cF:=l aE bF
abbrev jK:=D 10 (my 5 15 8) (L 5 (H 5 jF (D 5 jF (Z 5 0 5 (U (V (U jG))) jI))) (D 5 jJ (D 5 jJ (E 5 cF jI))))
abbrev cG:=my 3 9 3
abbrev bP:=b cG (a cG cG)
abbrev a9:=mz 3 9 2
abbrev dI:=mr 3 5
abbrev jL:=A 1 dI dI
abbrev jM:=B 2 jL jL
abbrev jN:=E 8 dI (G 4 jM jM)
abbrev jO:=A 9 (my 9 15 8) (G 9 (b bP bP) (D 9 a9 (D 9 bP jN)))
abbrev jP:=A 9 jO jO
lemma CE:M 18 18 15 76 42 0 19 1 0 0 0:=I 76 (e (c vZ (e (d v0 (N (V i6))) (N (a i7 i7)))) (c (c (d v1 (N aC)) (N (V (U (b i8 i8))))) (N (V (b a8 a8))))) (J 36 (J 20 (K 12 (K 6 (r (e (d (d (e v2 v3) (d i9 fD)) (d jA (d jB (d (e wC wD) (c wE wF))))) (N (U (V (U (ml 2 16 0 11 11 0)))))) (N (U (V (C 1 jC jC))))) (N (U (V fG)))) (N (U (V (F 6 fG fG))))) (N (U (V (G 10 jK jK))))) (N (U (V (O 18 jP jP)))))
lemma wL:M 3 1 3 0 0 1 2 1 0 2 0:=Q rfl
lemma wM:M 1 5 3 0 5 0 0 1 0 3 0:=P rfl
abbrev jQ:=c wL (d wM (N (V aU)))
abbrev jR:=my 2 6 4
abbrev fJ:=b bK bL
abbrev fK:=b aM (b jR (Z 1 0 0 (U (V (Z 2 0 0 (U (V (U aA))) (V (U aA))))) fJ))
abbrev dJ:=Y 3 0 0 (U (V aD)) (U (a aD aD))
abbrev jS:=Z 2 0 0 (U (V (U dJ))) (V (U dJ))
abbrev jT:=i jS jS
abbrev aN:=mz 2 9 1
abbrev bA:=f cX aY
abbrev dK:=g aN bA
abbrev jU:=g aN dK
abbrev fL:=a (mz 5 9 4) (g aN jU)
abbrev bB:=my 3 9 6
abbrev jV:=f jT (g bB fL)
abbrev jW:=b jV jV
lemma CF:M 18 6 15 0 29 76 42 1 0 2 0:=d (e (d (e jQ (N (V (U fK)))) (N jT)) (N (b (my 6 9 6) (b fL fL)))) (N (U (j jW jW)))
lemma wP:M 3 1 3 0 1 4 0 1 0 2 0:=Q rfl
lemma wQ:M 3 1 3 0 1 4 0 1 0 3 0:=Q rfl
lemma wR:M 3 1 3 0 1 4 0 1 0 4 0:=Q rfl
lemma wS:M 3 1 3 0 1 4 0 1 0 5 0:=Q rfl
lemma wT:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma wU:M 3 1 3 0 0 4 1 1 0 7 0:=Q rfl
abbrev bI:=mz 3 5 2
abbrev cH:=b bI aU
abbrev dL:=my 3 6 2
abbrev jX:=Z 6 0 0 (U (V (U aZ))) b1
abbrev fM:=O 0 jX jX
abbrev jY:=mz 6 9 3
abbrev fN:=my 5 9 6
abbrev jZ:=g bB (a (mz 4 9 3) jU)
abbrev fO:=a aZ aZ
abbrev j0:=Z 6 0 0 (U (V (U aZ))) (V (U fO))
abbrev j1:=a bB a9
abbrev j2:=f (Z 2 0 0 (V j0) (V (U dJ))) (a bB j1)
abbrev j3:=j j2 j2
abbrev j4:=j j3 j3
lemma CG:M 18 6 15 0 44 76 24 1 0 2 0:=d (e (e (d (c wP (c wQ (c wR (c wS (c wT wU))))) (N (V (h aD cH)))) (N (U (V (U (l dL fM)))))) (N (U (b jY (b fN (a fN (a fN jZ))))))) (N (U (a j4 j4)))
lemma wW:M 1 4 6 0 12 0 0 1 0 0 2:=P rfl
abbrev dM:=my 4 6 3
abbrev j5:=my 2 4 1
abbrev j6:=my 3 4 1
abbrev j7:=a j6 j6
abbrev j8:=i a5 j7
abbrev j9:=B 1 j8 j8
abbrev dN:=mz 3 6 3
abbrev kA:=my 2 3 0
abbrev aP:=f aG (b kA kA)
abbrev dO:=b a4 aP
abbrev kB:=b dO dO
abbrev kC:=my 6 9 7
abbrev dP:=j bA bA
abbrev bQ:=j bA dP
abbrev kD:=f (a kC kC) bQ
abbrev kE:=my 2 6 6
abbrev fP:=g kE aH
abbrev kF:=mz 9 10 6
abbrev kG:=i (a kF kF) (i bA (j dP dP))
lemma CH:M 18 18 6 12 53 0 83 1 0 0 2:=I 3 (J 3 (I 4 (r (d wW (N dM)) (N (H 2 (b j5 j5) h9))) (N (V (O 2 j9 j9)))) (N (V (U (q (j aH (a dN dN)) (b (q aP (k aP c7)) (O 0 kB kB))))))) (N (V (U (m (j kD kD) (g (f c7 (f fP fP)) (a kG kG))))))
lemma wX:M 1 9 6 0 24 0 3 1 0 0 2:=P rfl
abbrev kH:=my 6 9 5
abbrev kI:=E 2 c1 (O 1 c1 c1)
abbrev kJ:=b dF dF
abbrev bR:=mz 4 6 3
abbrev bS:=j bO bO
abbrev kK:=a bR bS
abbrev kL:=my 2 9 0
abbrev fQ:=f bA (b kL kL)
abbrev cI:=h aB (h aB (h aB aH))
abbrev kM:=j cI cI
abbrev kN:=C 6 kM (E 6 aI (G 3 b8 b8))
abbrev kO:=A 12 (j fQ (j fQ fQ)) (A 6 kN kN)
lemma CI:M 18 18 6 30 19 0 65 1 0 0 2:=I 24 (J 3 (I 3 wX (N (V (m kH (m kH (n kI kJ)))))) (N (V (U (Z 3 0 3 (V (U (b kK kK))) (U (V (U (X 3 0 3 (V aQ) (m aQ (X 3 0 3 aQ (V b9)))))))))))) (N (V (U (F 12 kO kO))))
lemma CJ:M 18 6 6 0 18 12 42 1 0 2 2:=(N (U (V (f fA fA))))
lemma CK:M 18 6 6 0 24 12 24 1 0 2 2:=(N (U (V (f fB fB))))
abbrev kP:=my 3 18 11
abbrev dQ:=a (mz 3 4 3) (my 3 4 4)
abbrev kQ:=f aH aH
abbrev fR:=f dQ (n aG kQ)
abbrev kR:=b kP fR
abbrev kS:=b kR kR
lemma CL:M 18 6 6 0 12 30 42 1 0 2 2:=(N (U (V (b kS kS))))
lemma CM:M 18 6 6 0 18 30 24 1 0 2 2:=(N (U (V (U (f fC fC)))))
lemma w0:M 2 7 1 0 0 0 6 1 0 0 0:=R rfl
lemma kT:M 2 1 4 0 0 0 1 1 0 0 1:=Q rfl
lemma w1:M 2 6 1 0 0 0 5 1 0 1 1:=R rfl
lemma kU:M 2 1 3 0 0 0 1 1 0 1 2:=Q rfl
abbrev aK:=my 3 5 2
lemma w2:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma w3:M 1 2 2 0 0 0 0 1 0 9 0:=P rfl
lemma w4:M 1 2 2 0 0 0 0 1 0 11 0:=P rfl
abbrev kV:=e (d w4 (N aC)) (N (U (V (U aA))))
lemma w5:M 1 2 2 0 0 0 0 1 0 13 0:=P rfl
lemma w6:M 1 3 3 0 3 0 0 1 0 15 0:=P rfl
abbrev kW:=my 2 11 5
lemma w7:M 2 18 1 1 0 0 15 1 0 0 5:=R rfl
lemma w8:M 1 4 2 0 2 0 2 1 2 0 0:=P rfl
lemma w9:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma xA:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
lemma xB:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma xC:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
abbrev kX:=c xB xC
lemma xD:M 2 1 2 0 0 2 0 1 7 0 0:=Q rfl
lemma xE:M 2 1 2 0 0 2 0 1 7 1 0:=Q rfl
abbrev kY:=c xD xE
abbrev dR:=mr 2 6
abbrev kZ:=B 1 dR dR
abbrev fS:=b bK bK
abbrev fT:=Z 0 2 0 (U bY) fS
abbrev k0:=h aB a1
abbrev k1:=n bY k0
abbrev dS:=mz 4 4 1
abbrev k2:=a bR bR
abbrev k3:=my 3 7 3
abbrev k4:=l aJ aL
abbrev k5:=k k3 (h a2 k4)
abbrev fU:=q aK (g fE iX)
lemma xG:M 1 18 2 0 12 0 10 1 0 0 6:=P rfl
abbrev k6:=Z 1 1 0 (U (b aT bK)) c3
abbrev k7:=F 1 k6 k6
abbrev k8:=F 2 k7 k7
abbrev k9:=C 4 k8 k8
lemma xH:M 1 18 2 0 12 0 10 1 0 0 8:=P rfl
lemma CN:M 9 18 10 41 12 0 1 1 0 0 0:=K 8 (K 8 (I 24 (K 1 (c (e w0 (c kT (e w1 (c kU (N (V (a aK aK))))))) (e (c (e (d w2 (N aC)) (N (U (V (U aA))))) (c (e (d w3 (N aC)) (N (U (V (U aA))))) (c kV (c (e (d w5 (N aC)) (N (U (V (U aA))))) (d w6 (N aD)))))) (N (V (U (b kW kW)))))) w7) (J 15 (K 4 (J 1 (r (I 2 w8 (r (d (c w9 xA) (d kX kY)) (N (U (V (U kZ)))))) (N (U (V (U fT))))) (N (U (V (ml 2 7 1 5 1 0))))) (N (V (U (g (B 2 k1 k1) (Z 12 0 0 (U (V (U dS))) (b k2 k2))))))) (N (V (U (E 9 (o k5 k5) (B 6 (q aI (G 3 dB aO)) (o fU fU)))))))) (I 8 xG (N (V (U k9))))) (I 8 xH (N (V (U k9))))
abbrev cJ:=my 3 6 4
abbrev lA:=a eT h7
abbrev cK:=my 5 6 3
abbrev cL:=i aY bF
lemma CO:M 9 6 10 0 8 41 21 1 0 2 0:=e (d jQ (N (V (U (l cJ (i cH cH)))))) (N (U (V (O 0 (l bS (O 0 lA lA)) (h cK (b cL (a cL cL)))))))
lemma xI:M 1 6 3 0 0 1 0 1 0 2 0:=P rfl
abbrev lB:=my 6 7 4
abbrev dT:=my 3 10 7
abbrev lC:=a dT (h aB cI)
abbrev lD:=g dT (b lC lC)
lemma CP:M 9 6 10 0 18 41 12 1 0 2 0:=d (e (d xI (N (V dN))) (N (a lB lB))) (N (U (a lD lD)))
lemma xJ:M 2 4 1 0 0 1 2 1 0 0 2:=R rfl
lemma xK:M 2 4 1 0 2 0 2 1 0 0 3:=R rfl
lemma lE:M 2 4 1 0 2 0 2 1 0 0 4:=R rfl
lemma xL:M 2 4 1 0 2 0 2 1 0 0 5:=R rfl
lemma lF:M 2 4 1 0 0 1 2 1 0 0 6:=R rfl
lemma lG:M 2 4 1 0 2 0 2 1 0 0 7:=R rfl
abbrev lH:=e xJ (e xK (e lE (e xL (e lF lG))))
abbrev fV:=my 4 5 2
abbrev fW:=mz 6 9 1
abbrev lI:=a dL dL
abbrev cM:=b bI (a bI bI)
abbrev lJ:=b aD aJ
abbrev dU:=O 0 lJ j0
abbrev lK:=mz 3 4 2
abbrev lL:=a lK lK
abbrev lM:=l a5 (b lL lL)
abbrev lN:=O 2 (l lI (i cM cM)) (O 2 (O 0 dU dU) (B 1 lM lM))
lemma CQ:M 9 18 6 6 62 0 36 1 0 0 2:=I 4 (c (r lH (N (i hU (a fV fV)))) (N (V (a fW fW)))) (N (V (U (C 2 lN lN))))
lemma xM:M 2 4 1 1 0 0 1 1 0 0 2:=R rfl
lemma xN:M 1 4 5 0 10 0 0 1 0 0 3:=P rfl
abbrev fX:=a dS dS
abbrev fY:=g a8 (i cF cF)
abbrev lO:=my 7 9 7
abbrev lP:=q bH fH
abbrev fZ:=Z 1 1 0 (U eO) a3
abbrev lQ:=B 1 fZ fZ
abbrev lR:=A 7 lO (A 7 lO (H 7 (b a7 a7) (D 7 (mz 4 7 2) (H 4 lP (B 2 lQ lQ)))))
lemma CR:M 9 18 6 15 37 0 27 1 0 0 2:=I 14 (c (c (e xM (d xN (N aX))) (N (h fJ fX))) (N (V fY))) (N (V (U (C 7 lR lR))))
lemma xP:M 2 25 1 0 1 0 23 1 0 0 0:=R rfl
lemma xQ:M 2 11 1 0 0 0 10 1 0 0 1:=R rfl
lemma xR:M 1 3 3 0 3 0 0 1 0 0 2:=P rfl
abbrev lS:=my 3 8 4
lemma xS:M 2 4 1 0 0 0 4 1 0 11 1:=R rfl
lemma xT:M 2 2 1 0 0 0 2 1 0 15 1:=R rfl
lemma xU:M 2 2 1 0 0 0 2 1 0 17 1:=R rfl
lemma xV:M 2 2 1 0 0 0 2 1 0 19 1:=R rfl
lemma xW:M 1 2 2 0 2 0 0 1 0 21 1:=P rfl
lemma xX:M 2 2 1 0 0 0 2 1 0 23 1:=R rfl
abbrev lT:=e xX (N (U (V (U aA))))
abbrev lU:=my 2 8 2
lemma xY:M 1 2 12 0 0 0 0 1 0 0 5:=P rfl
abbrev lV:=mz 2 12 2
abbrev lW:=mz 3 12 1
abbrev lX:=mz 7 12 3
abbrev lY:=b aI aI
abbrev cN:=f lY aS
abbrev lZ:=j cN cN
abbrev f0:=j cN lZ
lemma xZ:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma x0:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
lemma x1:M 1 2 2 0 2 0 0 1 4 0 0:=P rfl
lemma x2:M 1 2 2 0 2 0 0 1 5 0 0:=P rfl
abbrev l0:=d x1 x2
abbrev l1:=mz 2 4 2
abbrev l2:=my 2 7 0
abbrev l3:=f aS (b l2 l2)
abbrev l4:=my 5 25 7
abbrev l5:=a l4 l4
abbrev l6:=b c2 aE
abbrev l7:=F 1 l6 l6
abbrev dV:=D 4 (mr 2 10) (C 2 l7 l7)
abbrev l8:=C 10 (i fY fY) (G 5 dV (F 5 eS (D 5 a8 dV)))
lemma x4:M 1 2 2 0 2 0 0 1 6 0 0:=P rfl
lemma x5:M 1 2 2 0 2 0 0 1 7 0 0:=P rfl
lemma x6:M 1 2 2 0 2 0 0 1 8 0 0:=P rfl
lemma x7:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
lemma x8:M 1 2 2 0 2 0 0 1 10 0 0:=P rfl
lemma x9:M 1 2 2 0 2 0 0 1 11 0 0:=P rfl
lemma yA:M 1 2 2 0 2 0 0 1 12 0 0:=P rfl
lemma yB:M 1 2 2 0 2 0 0 1 13 0 0:=P rfl
lemma yC:M 1 2 2 0 2 0 0 1 14 0 0:=P rfl
lemma yD:M 1 2 2 0 2 0 0 1 15 0 0:=P rfl
lemma yE:M 1 2 2 0 2 0 0 1 16 0 0:=P rfl
lemma yF:M 1 2 2 0 2 0 0 1 17 0 0:=P rfl
abbrev l9:=mz 8 12 5
abbrev mA:=my 12 14 10
abbrev yG:=c (c (c (d x4 (d x5 (d x6 (d x7 (d x8 (d x9 (d yA (d yB (d yC (d yD (d yE yF))))))))))) (N (U (V lV)))) (N (U (V (U (a l9 l9)))))) (N (V (U (a mA mA))))
abbrev mB:=a (mz 3 10 3) (my 3 10 10)
abbrev mC:=p kQ (f a2 mB)
abbrev dW:=F 3 mC mC
abbrev mD:=F 6 dW dW
abbrev f1:=a a0 a0
abbrev dX:=a a0 f1
abbrev mE:=Z 0 0 0 (U (V (U a0))) (i dX dX)
abbrev mF:=b mE mE
abbrev dY:=my 3 13 6
abbrev f2:=i aL aL
abbrev bT:=my 3 7 4
abbrev bU:=L 3 aG jD
abbrev f3:=o bT bU
abbrev mG:=p (i mF mF) (k dY (k dY (k dY (k dY (p f2 f3)))))
abbrev mH:=D 6 (A 6 dW dW) (m mG mG)
lemma CS:M 18 25 17 80 109 0 55 1 0 0 0:=I 60 (I 20 (e xP (e (c (e xQ (c (d xR (N aD)) (N (V (a lS lS))))) (e (c (e xS (N (V (U bL)))) (c (e xT (N (U (V (U aA))))) (c (e xU (N (U (V (U aA))))) (c (e xV (N (U (V (U aA))))) (c (d xW (N aA)) lT))))) (N (V (U (Z 0 0 0 (U aP) (b lU lU))))))) (c (c (c (d xY (N lV)) (N (a lW lW))) (N (a lX lX))) (N (V (j f0 f0)))))) (K 20 (e (c (c (c (d xZ (d x0 l0)) (N (U (V (b l1 l1))))) (N (V (U b5)))) (N (V (U (j l3 l3))))) (N (V (a l5 l5)))) (N (V (A 10 l8 l8))))) (K 36 (K 24 yG (N (V (U (A 12 mD mD))))) (N (V (U (B 18 mH mH)))))
lemma yJ:M 1 3 3 0 3 0 0 1 0 2 0:=P rfl
lemma yK:M 1 3 2 0 0 0 0 1 0 5 0:=P rfl
abbrev mI:=my 2 6 5
abbrev mJ:=f aW aW
abbrev mK:=f b4 b4
abbrev mL:=f dB dB
abbrev mM:=d (d (c (d yJ (N (X 3 0 0 aD (V aD)))) (e (d yK (N (V a3))) (N (U (V (U aD)))))) (N (V (b aM (b mI mJ))))) (N (U (V (U (g mK (b mL mL))))))
abbrev mN:=g kP (b fR fR)
abbrev mO:=g aN dP
abbrev mP:=a (my 9 18 13) (n mO (h aN (h aN (h aN (h aN (l aN (g aN (g aN bQ))))))))
lemma CT:M 18 6 17 0 35 80 42 1 0 2 0:=e (e mM (N (U (V (U (b mN mN)))))) (N (U (V (a mP mP))))
lemma mQ:M 1 6 3 0 6 0 0 1 0 2 0:=P rfl
abbrev mR:=Z 3 0 0 (U (V (U aD))) f2
abbrev mS:=f cH cH
abbrev mT:=j mS mS
abbrev f4:=h aE (i bF bF)
abbrev mU:=a (my 5 9 5) f4
abbrev mV:=b mU mU
abbrev mW:=g aR (g aR (g aR bP))
abbrev f5:=l aR (g aR (g aR mW))
abbrev mX:=a f5 f5
lemma CU:M 18 6 17 0 52 80 24 1 0 2 0:=e (e (d (d mQ (N (U (V (U (j mR mR)))))) (N (U (V (U mT))))) (N (U (V (U (f mV mV)))))) (N (U (V (f mX mX))))
lemma mY:M 1 2 6 0 0 0 0 1 0 0 2:=P rfl
abbrev mZ:=mz 5 6 4
abbrev m0:=d mY (N (U (a mZ mZ)))
abbrev m1:=O 1 b3 b3
abbrev dZ:=E 2 b3 m1
abbrev m2:=H 3 aM (k aH dZ)
abbrev f6:=my 3 5 0
abbrev d0:=Z 0 0 0 (U (V (U a0))) (b f6 (a f6 f6))
abbrev f7:=i d0 d0
abbrev bV:=my 3 6 5
abbrev m3:=Z 6 0 0 (U aL) aL
abbrev f8:=j m3 m3
abbrev m4:=l bV f8
abbrev m5:=p a1 fF
abbrev m6:=mz 3 12 2
abbrev m7:=a m6 m6
abbrev cO:=b a9 (a a9 a9)
abbrev m8:=Z 6 0 0 (U aL) cO
abbrev d1:=mz 3 6 2
abbrev f9:=a d1 d1
abbrev m9:=b f9 f9
abbrev nA:=b e5 (b m9 m9)
abbrev nB:=my 2 12 9
abbrev nC:=n (a aQ aQ) aV
abbrev nD:=j nC nC
lemma CV:M 18 25 6 12 77 0 123 1 0 0 2:=I 6 (J 3 (c (J 3 (c m0 (N (U (V aQ)))) (N (U (V m2)))) (N (U (V (U (b f7 f7)))))) (N (V (U (h (X 3 0 3 (V aQ) (a b9 f7)) (a m4 m4)))))) (N (V (U (L 3 (b (a (g m5 (b m7 m7)) (j m8 m8)) (f nA nA)) (a (i (k nB (k nB (f b8 (a eW eW)))) (h aF (h aF (h aF (h aF (h aF iK)))))) (a nD nD))))))
lemma yN:M 1 25 6 0 66 0 12 1 0 0 2:=P rfl
abbrev nE:=k (my 3 12 7) (f fH (b a6 a6))
abbrev nF:=k (my 3 13 7) (n cE (b cB cB))
abbrev nG:=b aH aH
abbrev d2:=g aH nG
abbrev gA:=my 6 25 11
abbrev nH:=j (C 9 (f d2 d2) (C 9 i4 (D 6 bU (o bU bU)))) (a gA (a gA gA))
lemma CW:M 18 25 6 30 36 0 105 1 0 0 2:=I 18 (I 12 yN (N (V (C 6 (o nE nE) (o nF nF))))) (N (V (U (A 9 nH nH))))
lemma yQ:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma yR:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma yS:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
abbrev nI:=e hL (c yQ (d yR yS))
lemma yT:M 1 3 3 0 3 0 0 1 0 3 0:=P rfl
lemma yU:M 1 2 2 0 0 0 0 1 0 6 0:=P rfl
abbrev nJ:=c (c nI (d yT (N aD))) (e (d yU (N aC)) (N (U (V (U aA)))))
lemma yV:M 1 3 3 0 3 0 0 1 0 8 0:=P rfl
lemma yW:M 2 11 1 0 6 0 8 1 0 0 3:=R rfl
lemma yX:M 1 3 3 0 3 0 0 1 0 13 0:=P rfl
lemma yY:M 1 9 3 0 9 0 0 1 0 16 0:=P rfl
lemma y0:M 3 1 2 0 0 3 0 1 2 0 0:=Q rfl
lemma y1:M 3 1 2 0 0 3 0 1 2 1 0:=Q rfl
abbrev nK:=H 3 a1 cE
abbrev nL:=q a1 nK
abbrev gB:=a (mz 3 13 3) (my 3 13 13)
lemma y4:M 2 1 2 0 1 1 0 1 5 0 0:=Q rfl
lemma y5:M 2 2 1 0 0 0 2 1 5 1 1:=R rfl
abbrev gC:=b eK bX
abbrev cP:=mr 2 7
lemma y6:M 1 4 8 0 8 0 1 1 0 0 4:=P rfl
abbrev nM:=g c4 b6
abbrev cQ:=f nM nM
abbrev nN:=A 1 aX (H 1 c4 (D 1 c4 a5))
abbrev nO:=O 1 nN nN
abbrev nP:=O 2 nO nO
abbrev gD:=my 3 7 5
abbrev nQ:=X 3 0 0 aD (V aJ)
abbrev gE:=b gD (h aD (f nQ nQ))
abbrev d3:=i eX (a bH bH)
abbrev nR:=L 9 (b gE gE) (D 6 (o (mz 3 7 2) f3) (Z 2 0 6 (U (V (U (mz 4 4 2)))) (o d3 d3)))
abbrev d4:=mz 2 13 1
abbrev nS:=my 3 25 9
abbrev cR:=h aB c9
abbrev d5:=a dN (my 3 6 6)
abbrev gF:=j aO d5
lemma CX:M 9 25 12 43 55 0 19 1 0 0 0:=I 8 (K 26 (I 3 (I 6 (c (e (c nJ (d yV (N aD))) yW) (e (c (c kV (d yX (N aD))) (d yY (N (V bB)))) (N (V (U (my 2 14 9)))))) (c (J 3 (J 3 (e (c y0 y1) (N (U (V (U a3))))) (N cE)) (N (V nL))) (N (V (b gB gB))))) (K 2 (J 1 (c (c y4 (e (N (V (U aA))) y5)) (N (V (U gC)))) (N (V (U iQ)))) (N (V (C 2 (Z 2 0 0 bG (U bG)) (Z 0 0 2 bG (U (B 1 cP cP)))))))) (J 18 (I 8 (c (d y6 (N (my 4 8 6))) (N (V (j cQ cQ)))) (N (V (G 4 nP nP)))) (N (V (B 9 nR nR))))) (K 6 (e (c (c (r kY (N (V (U hT)))) (N (V bO))) (N (V (b d4 d4)))) (N (V (U (my 2 25 16))))) (N (V (F 6 (a nS nS) (p (f b9 (j cR cR)) (f gF c8))))))
abbrev gG:=e (d iE (N (V kE))) (N (V (U aI)))
abbrev gH:=my 4 6 2
abbrev nT:=a gH gH
abbrev cS:=my 7 9 5
abbrev nU:=i b5 b5
abbrev gI:=a cS (h aF nU)
lemma CY:M 9 6 12 0 14 43 21 1 0 2 0:=e (d (e (d gG (N (V (a bV bV)))) (N (V (U nT)))) (N (V (U i3)))) (N (U (V (a cS (a cS (a cS gI))))))
lemma nV:M 1 6 5 0 12 1 0 1 0 2 0:=P rfl
abbrev gJ:=Z 3 0 0 (V (U aJ)) (U (V (U aJ)))
abbrev gK:=h aD gJ
abbrev nW:=g (my 3 5 3) gK
abbrev nX:=O 0 nW nW
lemma CZ:M 9 6 12 0 26 43 12 1 0 2 0:=e (d nV (N (U (V (U (O 0 nX nX)))))) (N (U (V (a gI gI))))
lemma nY:M 1 3 6 0 6 0 0 1 0 0 2:=P rfl
abbrev gL:=mz 3 6 1
abbrev nZ:=l bV (b cC d0)
abbrev n0:=i dU dU
abbrev n1:=b n0 n0
abbrev gM:=my 3 13 5
abbrev n2:=b gM (a gM gM)
abbrev n3:=j (f cE (b aR e6)) (j n2 n2)
lemma C0:M 9 25 6 6 86 0 56 1 0 0 2:=J 6 (d (c (d nY (N b4)) (N (V (l (b dL (a gL gL)) nZ)))) (N (V (U (O 0 n1 n1))))) (N (V (U (m n3 n3))))
lemma zD:M 1 12 6 0 30 0 5 1 0 0 2:=P rfl
abbrev n4:=g aM nG
abbrev n5:=Z 15 3 0 (U (V (U (k aP d3)))) (V (U (b n4 n4)))
abbrev n6:=my 3 7 6
abbrev n7:=g n6 (h aK (h aK (a dE cD)))
abbrev cT:=k aI aO
abbrev n8:=k aI cT
abbrev gN:=k aM dZ
abbrev n9:=k aM gN
lemma C1:M 9 25 6 15 54 0 47 1 0 0 2:=I 15 (c (d zD (N (V (my 6 12 7)))) (N (V f0))) (N (V (U (C 9 (G 3 n5 n5) (L 9 (b n7 n7) (B 6 (i aO (a dM dM)) (H 3 n8 (o (g dA (g dA aH)) n9))))))))
lemma zF:M 1 26 3 0 24 0 0 1 0 0 0:=P rfl
lemma zG:M 1 4 2 0 2 0 2 1 1 0 0:=P rfl
abbrev oA:=g bX bZ
abbrev oB:=mz 3 13 1
lemma zI:M 2 4 1 1 0 0 1 1 0 0 3:=R rfl
abbrev oC:=l aT (i aW aW)
lemma zJ:M 1 13 2 0 20 0 1 1 0 0 5:=P rfl
abbrev oD:=my 3 13 10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma zK:M 1 26 12 0 144 0 12 1 0 0 7:=P rfl
abbrev oE:=my 3 26 5
abbrev gO:=mr 2 9
abbrev gP:=B 1 gO gO
abbrev oF:=F 2 gP gP
abbrev oG:=D 8 gO (F 4 oF oF)
abbrev gQ:=my 3 8 8
abbrev oH:=my 3 13 0
abbrev oI:=my 6 12 6
abbrev oJ:=i bS bS
abbrev oK:=p (a (mz 6 12 3) oI) (n (k a4 d3) oJ)
abbrev oL:=mz 4 7 1
lemma zO:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma zP:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
abbrev oM:=c zO zP
lemma zQ:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma zR:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
lemma zS:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma zT:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
abbrev oN:=c zS zT
lemma zU:M 2 2 1 0 0 0 2 1 14 0 0:=R rfl
lemma zV:M 2 2 1 0 0 0 2 1 14 0 1:=R rfl
lemma zW:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma zX:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
abbrev oO:=c zW zX
abbrev d6:=i c5 c5
abbrev oP:=my 2 7 4
abbrev gR:=D 1 oP (Z 1 1 0 (U eO) c3)
abbrev oQ:=F 1 gR gR
abbrev gS:=n b2 fO
abbrev oR:=f gS oA
abbrev gT:=F 1 oR oR
abbrev oS:=my 12 26 18
abbrev oT:=my 12 13 9
abbrev gU:=my 3 12 6
abbrev oU:=F 3 aO aO
abbrev oV:=A 9 (a oT oT) (E 9 gU (H 9 gU (D 9 gU (A 9 (my 10 12 9) (F 6 (f cT e4) (C 6 (l aI eZ) oU))))))
abbrev oW:=mz 6 6 4
abbrev d7:=my 3 5 4
abbrev gV:=a d7 c9
abbrev oX:=i gV gV
abbrev oY:=k dT (m (my 6 10 6) (n aO e9))
abbrev oZ:=H 6 (Z 9 3 0 (U (V (U (X 9 0 3 oW (V (X 9 0 3 (V oW) (H 3 aM n9))))))) (V (U (b oX oX)))) (m oY oY)
abbrev o0:=B 9 oZ oZ
lemma C2:M 18 26 19 84 132 0 67 1 0 0 0:=I 62 (I 8 (K 9 (e (K 3 (I 2 zF (e (c (c (c (I 2 zG (r b0 (N (A 1 bD bD)))) (N (U (V hY)))) (N (V (U oA)))) (N (V (U (a oB oB))))) (N (V (U (my 3 26 14)))))) (r (c (d (e zI lE) (N (V (U (Z 2 0 0 (U (V (U aA))) a3))))) (N (V (U cQ)))) (N (V (U (C 2 fP (G 1 oC oC))))))) (c (d zJ (N (V (U (a oD oD))))) (N (V (U lZ))))) (I 9 zK (N (V (A 9 (my 12 26 14) (F 9 (a oE oE) (C 9 (i bQ bQ) (L 9 mO oG)))))))) (K 5 (K 3 (c (c (e (c l0 (N (V aG))) (N (V (U (ml 2 5 0 3 4 0))))) (N (V (a gQ gQ)))) (N (V (a oH oH)))) (N (V oK))) (N (V (F 3 (C 2 (g d4 (g d4 cN)) (f (G 1 a5 a5) (a oL oL))) oK))))) (K 36 (K 18 (e (J 4 (J 4 (c (d (d fD oM) (d (e zQ zR) (d oN (d (e zU zV) oO)))) (N (U (V (U (f d6 d6)))))) (N (U (V (U (G 2 oQ oQ)))))) (N (V (U (F 2 gT gT))))) (N (V (U (a oS oS))))) (N (V (U (C 9 oV oV))))) (N (V (U (C 18 o0 o0)))))
abbrev o1:=mz 2 18 1
abbrev o2:=g (g (my 2 18 9) (b o1 o1)) (Z 6 0 0 (U cO) cO)
abbrev o3:=a (mz 5 8 5) (my 5 8 8)
abbrev o4:=g i6 (g (mz 2 10 2) cB)
abbrev o5:=a (my 5 18 13) (f o3 o4)
abbrev o6:=j o5 o5
lemma C3:M 18 6 19 0 41 84 42 1 0 2 0:=e (e mM (N (U (V (a (my 6 18 15) (b o2 o2)))))) (N (U (V (a o6 o6))))
lemma z6:M 1 6 19 0 60 7 0 1 0 2 0:=P rfl
abbrev o7:=my 3 19 9
abbrev gW:=f gJ gJ
abbrev gX:=mz 3 11 1
abbrev o8:=g o7 (g o7 (f gW (b gX (a gX gX))))
abbrev o9:=f (a (mz 3 5 3) (my 3 5 5)) aH
abbrev gY:=b o9 o9
abbrev pA:=j gY gY
abbrev pB:=n (Z 6 0 0 (U (V (U fO))) cO) (i pA pA)
lemma C4:M 18 6 19 0 60 84 24 1 0 2 0:=d (d z6 (N (U (b (my 6 19 9) (b o8 o8))))) (N (U (a pB pB)))
abbrev pC:=c (d mY (N dA)) (N aH)
abbrev pD:=my 6 8 2
abbrev pE:=a pD pD
abbrev gZ:=m bR cT
abbrev g0:=mz 3 7 1
abbrev pF:=a g0 g0
abbrev g1:=b g0 pF
abbrev pG:=b g1 g1
abbrev pH:=f cM cM
abbrev pI:=b pH pH
abbrev pJ:=a aV aV
abbrev pK:=b a9 cI
abbrev pL:=f pK pK
abbrev g2:=mz 7 11 4
abbrev pM:=F 3 (b pL pL) (f (H 3 k3 (m (my 6 7 6) iB)) (a g2 (a g2 g2)))
lemma C5:M 18 26 6 12 77 0 139 1 0 0 2:=J 6 (d (I 6 (c pC (N (V pE))) (N (V (U (n (B 6 e5 (o gZ gZ)) (b pG pG)))))) (N (V (U (l (b pI pI) (h aV (O 0 pJ pJ))))))) (N (U (V (U (m pM pM)))))
abbrev pN:=my 6 8 4
abbrev g3:=j a7 a7
abbrev pO:=n (i (h bD (Z 2 0 0 (U bM) a3)) nT) g3
abbrev g4:=my 2 7 5
abbrev pP:=a bT bT
abbrev pQ:=L 1 (O 0 fK fK) (g (D 1 g4 iM) (b pP pP))
abbrev pR:=my 2 13 0
abbrev g5:=f cN (b pR pR)
abbrev g6:=mr 3 3
abbrev pS:=A 1 g6 g6
abbrev pT:=E 4 g6 (O 2 pS pS)
abbrev d8:=mz 4 4 3
abbrev pU:=a d8 cZ
abbrev pV:=B 5 (mz 4 13 3) (f (D 5 bI pT) (f pU pU))
abbrev pW:=A 13 (j g5 (j g5 g5)) (D 10 (p (a (mz 4 12 3) (my 4 12 9)) (k (my 2 14 8) (f fE (a (mz 3 8 3) gQ)))) (C 5 pV pV))
lemma C6:M 18 26 6 30 35 0 121 1 0 0 2:=I 26 (r (I 2 (c pC (N (V (a pN pN)))) (N (V (A 1 pO pO)))) (N (V (B 1 pQ pQ)))) (N (V (U (F 13 pW pW))))
lemma Ag:M 1 9 3 0 9 0 0 1 0 3 0:=P rfl
lemma Ah:M 2 12 1 0 7 0 8 1 0 0 3:=R rfl
lemma Ai:M 1 14 4 0 28 0 0 1 0 12 0:=P rfl
lemma Ak:M 1 2 2 0 0 0 0 1 0 0 4:=P rfl
abbrev pX:=b aF aF
lemma Al:M 1 6 2 0 6 0 1 1 0 0 6:=P rfl
lemma An:M 1 6 12 0 36 0 1 1 0 0 8:=P rfl
abbrev pY:=l a4 dO
abbrev pZ:=i pY pY
lemma As:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma At:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev p0:=c As At
abbrev p1:=E 2 aA (C 1 b2 b2)
abbrev p2:=B 2 g4 p1
abbrev p3:=h aE cD
abbrev p4:=l bL dQ
abbrev p5:=b dR bE
abbrev p6:=Z 1 1 0 (U p5) pX
abbrev p7:=D 2 (my 2 13 9) (F 1 p6 p6)
abbrev p8:=L 5 aY h5
abbrev p9:=E 5 aE p8
abbrev qA:=D 5 (f (p k0 fF) (f hX cB)) (A 5 (my 5 26 17) (f (C 5 cF p9) (h aE (h aE (h aE o4)))))
abbrev qB:=Z 1 0 1 bG (U (b cP aF))
abbrev qC:=my 5 26 7
abbrev qD:=my 2 26 13
abbrev qE:=mr 2 26
abbrev qF:=B 5 (my 5 26 13) (o (F 2 (b qD qD) (B 1 qE qE)) (k (my 3 26 13) (m (my 3 26 21) (f (f b7 a6) gB))))
lemma C7:M 9 26 20 51 166 0 19 1 0 0 0:=I 42 (K 6 (K 1 (K 2 (c (e (c nI (d Ag (N (V bB)))) Ah) (d Ai (N (V (my 4 14 7))))) (r (c (c (d Ak (N (V aC))) (N (V (U bM)))) (N (V (Z 2 0 0 (U a3) bG)))) (N (V (Z 0 2 0 (U kZ) pX))))) (c (c (I 1 Al (N (V dR))) (N (V a4))) (N (V (U (b (mz 2 14 1) iP)))))) (J 3 (J 3 (d An (N oI)) (N (i (j e7 (a (mz 3 7 3) (my 3 7 7))) aV))) (N (V (G 3 pZ (j m5 (a (my 4 12 6) (mz 4 12 2)))))))) (K 15 (K 16 (J 5 (K 2 (J 3 (J 1 (c (d b0 (d eL p0)) (N (U (V aF)))) (N (U (V cP)))) (N (V (U (i e7 aV))))) (N (V (U (n p2 (g a8 (i p3 p3))))))) (N (V (U (D 4 (f (l (ml 2 4 1 2 1 0) p4) cQ) (A 2 p7 p7)))))) (N (V (U (A 8 qA qA))))) (N (V (A 10 (j (F 3 (C 1 qB qB) (f (p d5 bU) (h aB mK))) (a qC qC)) (B 5 qF qF)))))
lemma AA:M 1 2 4 0 4 0 0 1 0 2 0:=P rfl
lemma AB:M 1 4 2 0 0 0 0 1 0 4 0:=P rfl
abbrev qG:=a cK cK
abbrev qH:=a cK qG
abbrev qI:=h aI kM
abbrev qJ:=a (my 6 20 13) (f qI qI)
lemma C8:M 9 6 20 0 38 51 21 1 0 2 0:=d (e (e (c (d AA (N (U fS))) (d (e (d AB (N (V eM))) (N (V cX))) (N d8))) (N d2)) (N (i qH qH))) (N (b qJ qJ))
lemma AD:M 2 1 4 0 0 2 1 1 0 2 0:=Q rfl
lemma AE:M 2 1 4 0 0 2 1 1 0 3 0:=Q rfl
lemma AF:M 2 1 4 0 0 2 1 1 0 4 0:=Q rfl
lemma AG:M 2 1 4 0 0 2 1 1 0 5 0:=Q rfl
lemma AH:M 2 1 4 0 0 2 1 1 0 6 0:=Q rfl
lemma AI:M 2 1 4 0 2 2 0 1 0 7 0:=Q rfl
abbrev d9:=my 7 20 13
lemma C9:M 9 6 20 0 58 51 12 1 0 2 0:=d (e (c AD (c AE (c AF (c AG (c AH AI))))) (N (f e2 e2))) (N (U (a d9 (a d9 (a d9 (a d9 (n h2 (h aF (h aF (h aF (h aF (h aF (n aS nU)))))))))))))
lemma AJ:M 1 12 6 0 42 0 3 1 0 0 2:=P rfl
abbrev eA:=my 3 8 5
abbrev qK:=mr 2 8
abbrev qL:=C 1 (b gL lI) (A 1 eA (g qK cW))
abbrev qM:=my 6 13 9
abbrev qN:=a qM qM
abbrev qO:=a gT (a qN qN)
lemma Da:M 9 26 6 6 86 0 64 1 0 0 2:=I 4 (r (d AJ (N (V pZ))) (N (V (B 1 qL qL)))) (N (V (U (C 2 qO qO))))
lemma AK:M 3 3 1 0 0 1 4 1 0 0 2:=R rfl
lemma qP:M 3 3 1 0 0 1 4 1 0 0 3:=R rfl
lemma AL:M 3 3 1 0 0 1 4 1 0 0 4:=R rfl
lemma AM:M 3 3 1 0 0 1 4 1 0 0 5:=R rfl
lemma AN:M 3 3 1 0 1 0 4 1 0 0 6:=R rfl
lemma AO:M 3 3 1 0 0 1 4 1 0 0 7:=R rfl
abbrev qQ:=e AM (e AN AO)
abbrev qR:=m d7 b7
abbrev g7:=Z 2 0 0 (U (V (U aA))) fS
abbrev qS:=my 4 6 1
abbrev qT:=f gF e9
abbrev qU:=f (A 1 fV (l dH j7)) dC
abbrev qV:=B 1 qU qU
lemma Db:M 9 26 6 15 53 0 55 1 0 0 2:=I 10 (J 1 (J 1 (J 3 (e AK (e qP (e AL qQ))) (N (U (Z 0 0 3 (U (V (U aD))) qR)))) (N (V (g gR gE)))) (N (V (A 1 (mz 6 13 3) (f (g (h bD g7) (a qS qS)) g3))))) (N (V (U (A 4 (p qT qT) (C 2 qV qV)))))
lemma AQ:M 2 33 1 0 1 0 31 1 0 0 0:=R rfl
lemma AR:M 2 15 1 0 0 0 14 1 0 0 1:=R rfl
lemma AS:M 1 15 3 0 21 0 6 1 0 0 2:=P rfl
lemma AT:M 2 8 1 0 0 0 8 1 0 15 1:=R rfl
lemma AU:M 2 2 1 0 0 0 2 1 0 25 1:=R rfl
lemma AV:M 2 2 1 0 0 0 2 1 0 27 1:=R rfl
lemma AW:M 1 2 2 0 2 0 0 1 0 29 1:=P rfl
lemma AX:M 2 2 1 0 0 0 2 1 0 31 1:=R rfl
abbrev qW:=my 2 9 4
abbrev qX:=mz 6 8 3
abbrev g8:=a qX qX
abbrev qY:=f a6 a6
abbrev qZ:=p qY (f dG mB)
lemma AZ:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma A0:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma A1:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma A2:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
abbrev q0:=i f4 f4
abbrev g9:=h aE (h aE cL)
abbrev q1:=E 5 aE eP
abbrev q2:=C 5 (f g9 g9) (C 5 g9 (E 5 aE (E 5 aE q1)))
abbrev q3:=my 2 14 0
abbrev q4:=b q3 q3
abbrev q5:=f cW bA
abbrev eB:=C 2 (Z 2 0 0 bZ (U bZ)) (Z 0 0 2 bZ (U gP))
abbrev q6:=B 2 eB eB
abbrev hA:=p qY (f b7 (a (mz 3 12 3) (my 3 12 12)))
abbrev q7:=F 3 hA hA
abbrev q8:=F 6 q7 q7
lemma A6:M 1 2 2 0 0 0 0 1 0 0 7:=P rfl
lemma Dc:M 18 33 9 64 21 0 127 1 0 0 0:=K 16 (K 16 (I 20 (I 12 (e AQ (c (e AR (d AS (N (V iT)))) (e (c (e AT (N (V (U bX)))) (c lT (c (e AU (N (U (V (U aA))))) (c (e AV (N (U (V (U aA))))) (c (d AW (N aA)) (e AX (N (U (V (U aA)))))))))) (N (V (U (f bA (b qW qW)))))))) (K 6 (J 3 (c (J 3 (d b0 (d eL fD)) (N (V (U gF)))) (N (V (U g8)))) (N (V (U (p g8 (i b8 eZ)))))) (N (V (U (A 6 (my 6 33 23) (F 3 qZ qZ))))))) (K 10 (J 5 (c (J 5 (d oM (d (c AZ A0) (d oN (d (c A1 A2) oO)))) (N (U (V (U dV))))) (N (U (V (U q0))))) (N (V (U (i (D 5 a8 (D 5 a8 (D 5 eR dV))) q0))))) (N (V (U (A 10 (my 10 33 23) (F 5 q2 q2))))))) (I 12 (I 4 (c (c (d hP (N aC)) (N (V q4))) (N (V q5))) (N (V (U q6)))) (N (V (U q8))))) (I 12 (I 4 (c (c (d A6 (N aC)) (N (V q4))) (N (V q5))) (N (V (U q6)))) (N (V (U q8))))
abbrev hB:=b cR cR
abbrev q9:=b (h bV (i hB hB)) (g bB jZ)
abbrev rA:=f q9 q9
lemma Dd:M 18 6 9 0 11 64 42 1 0 2 0:=e (d (d gG (N (U (V (U (l d0 (b cC cC))))))) (N (U (V (U mW))))) (N (U (V rA)))
abbrev rB:=b cJ f9
abbrev rC:=j rB rB
abbrev rD:=Z 2 0 0 (U (V (U dJ))) (a d1 (a cJ cJ))
abbrev rE:=b rD rD
abbrev rF:=i rE rE
lemma De:M 18 6 9 0 20 64 24 1 0 2 0:=d (e (d mQ (N (V (U (i gK gK))))) (N (V (U (X 8 0 0 rC (V rC)))))) (N (U (V (a rF rF))))
lemma A7:M 7 7 1 0 1 0 40 1 0 0 2:=R rfl
lemma A8:M 7 7 1 0 1 0 40 1 0 0 3:=R rfl
lemma A9:M 7 7 1 0 1 0 40 1 0 0 4:=R rfl
lemma Ba:M 7 7 1 0 1 0 40 1 0 0 5:=R rfl
lemma Bb:M 7 7 1 0 1 0 40 1 0 0 6:=R rfl
lemma Bc:M 7 7 1 0 0 1 40 1 0 0 7:=R rfl
abbrev rG:=f dX dX
abbrev rH:=j rG rG
abbrev hC:=my 6 8 3
abbrev hD:=b dK bP
abbrev rI:=f pE bQ
abbrev eC:=my 11 33 24
abbrev rJ:=i cT (a (my 4 6 6) (mz 4 6 4))
abbrev bJ:=mz 2 11 1
abbrev cU:=f aY lY
abbrev eD:=j cU (j cU cU)
lemma Df:M 18 33 6 12 101 0 179 1 0 0 2:=I 11 (J 1 (c (e A7 (e A8 (e A9 (e Ba (e Bb Bc))))) (N (V (U (g fW (l d2 (a rH rH))))))) (N (V (U (b (f (A 1 hC (l p5 (l aP dO))) (g bB hD)) (a rI rI)))))) (N (V (U (A 11 eC (A 11 eC (A 11 eC (A 11 eC (f (F 6 (f p9 o3) (p rJ rJ)) (h bJ (h bJ (h bJ (n cU (i eD eD)))))))))))))
abbrev rK:=d nY (N cJ)
abbrev rL:=D 1 c0 fZ
abbrev rM:=f (g qK gC) e6
abbrev rN:=D 2 (my 2 33 24) eB
abbrev rO:=X 12 0 0 (V dS) fX
abbrev rP:=i rO rO
abbrev rQ:=O 0 f1 f1
abbrev rR:=C 1 (f rP rP) (g (mr 3 17) (Z 0 0 0 (f rQ rQ) (U bP)))
abbrev rS:=k eB hA
abbrev rT:=A 10 (my 10 33 24) (F 5 rS rS)
lemma Dg:M 18 33 6 30 52 0 161 1 0 0 2:=I 20 (I 6 (r (c (r rK (N (G 1 rL rL))) (N (V (i d6 d6)))) (N (V (F 1 rM rM)))) (N (V (A 2 (F 2 rN rN) (B 1 rR rR))))) (N (V (U (A 10 rT rT))))
lemma Bi:M 2 9 1 0 0 0 8 1 0 0 0:=R rfl
lemma Bk:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
lemma Bl:M 1 3 3 0 3 0 0 1 0 9 0:=P rfl
lemma Bm:M 1 2 2 0 0 0 0 1 0 12 0:=P rfl
lemma Bn:M 1 2 2 0 0 0 0 1 0 14 0:=P rfl
lemma Bo:M 1 2 2 0 0 0 0 1 0 16 0:=P rfl
lemma Bp:M 1 3 3 0 3 0 0 1 0 18 0:=P rfl
abbrev rU:=my 2 12 5
abbrev hE:=mz 2 12 1
lemma Bq:M 2 21 1 1 1 0 17 1 0 0 7:=R rfl
abbrev rV:=my 2 4 0
abbrev rW:=g aT fJ
abbrev rX:=b d7 gV
abbrev rY:=O 0 rX rX
abbrev rZ:=my 5 7 5
abbrev eE:=A 5 rZ (A 5 rZ p8)
abbrev r0:=o gD (m gD dG)
lemma Br:M 1 21 2 0 12 0 13 1 0 0 8:=P rfl
abbrev r1:=mr 2 11
abbrev r2:=Z 0 0 2 eS (U (B 1 r1 r1))
abbrev r3:=F 2 r2 r2
lemma Dh:M 9 21 10 41 11 0 16 1 0 0 0:=K 8 (I 30 (K 1 (K 2 (c (e Bi (c kT (c (e hN (c kU (N (U (my 2 3 3))))) (e Bk (N (V (a aM aM))))))) (e (c (d Bl (N aD)) (c (e (d Bm (N aC)) (N (U (V (U aA))))) (c (e (d Bn (N aC)) (N (U (V (U aA))))) (c (e (d Bo (N aC)) (N (U (V (U aA))))) (d Bp (N aD)))))) (N (V (U (b rU rU)))))) (c (r hQ (N (V fT))) (N (V (b hE hE))))) Bq) (K 15 (J 11 (r (r (e hW (N (U (V (U (f aG (b rV rV))))))) (N (U (V (D 2 g4 p2))))) (N (U (V (U (l (G 1 rW rW) rY)))))) (N (V (U (G 6 eE (o r0 r0)))))) (N (V (U (C 5 (G 5 eE eE) (i eE (l bS rY)))))))) (I 8 Br (N (V (U (F 4 r3 r3)))))
abbrev hF:=mz 6 6 1
abbrev r4:=a hF hF
abbrev r5:=n b3 (b (my 2 8 6) gC)
abbrev r6:=my 5 9 4
abbrev r7:=my 3 12 4
abbrev r8:=f (A 2 cS (j (Z 0 2 0 (U bY) bG) (a r6 r6))) (g (a r7 r7) (f fM fM))
lemma Di:M 9 21 6 6 68 0 51 1 0 0 2:=I 4 (r (c lH (N (V r4))) (N (V (F 1 r5 r5)))) (N (V (U (A 2 r8 r8))))
lemma Bt:M 3 3 1 0 1 0 4 1 0 0 2:=R rfl
lemma Bu:M 3 3 1 0 1 0 4 1 0 0 4:=R rfl
abbrev eF:=a cK cL
abbrev eG:=my 3 11 7
abbrev r9:=q aB bU
abbrev sA:=g a8 (i cD cD)
abbrev bW:=my 3 11 8
abbrev sB:=p (b dQ dQ) nL
abbrev sC:=k bW (k bW sB)
lemma Dj:M 9 21 6 15 40 0 42 1 0 0 2:=I 12 (J 3 (c (c (e Bt (e qP (e Bu qQ))) (N (U cR))) (N eF)) (N (V (k eG (k eG (k eG (o eG (L 3 aG (q aB r9))))))))) (N (V (U (C 6 (a (L 6 e0 oU) (a sA sA)) (o sC sC)))))
lemma Bv:M 1 22 3 0 20 0 0 1 0 0 0:=P rfl
lemma Bw:M 2 1 2 0 0 2 0 1 1 0 0:=Q rfl
lemma Bx:M 2 1 2 0 0 2 0 1 1 1 0:=Q rfl
abbrev sD:=c Bw Bx
lemma By:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma Bz:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
abbrev sE:=e By Bz
lemma BA:M 1 22 3 0 20 0 15 1 7 0 0:=P rfl
lemma BB:M 3 1 2 0 0 3 0 1 8 0 0:=Q rfl
lemma BC:M 3 1 2 0 0 3 0 1 8 1 0:=Q rfl
lemma BD:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma BE:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
lemma BF:M 3 2 1 0 0 0 3 1 15 0 0:=R rfl
lemma BG:M 3 2 1 0 0 0 3 1 15 0 1:=R rfl
abbrev sF:=d (c BD BE) (e BF BG)
abbrev sG:=my 2 5 0
abbrev cV:=mz 3 10 2
abbrev sH:=b aU aU
abbrev sI:=D 5 cV (L 5 sH (H 5 bI (D 5 aU pT)))
lemma BI:M 1 5 8 0 16 0 1 1 0 0 3:=P rfl
abbrev sJ:=b g7 g7
abbrev sK:=D 1 c0 (h aT p4)
abbrev sL:=A 1 sK sK
abbrev sM:=b a5 e1
abbrev sN:=O 1 sM sM
abbrev sO:=G 2 sN sN
abbrev sP:=m (my 4 11 8) sB
abbrev sQ:=o sP sP
abbrev sR:=mr 4 5
abbrev sS:=C 2 (g bJ (g bJ cU)) (f (A 1 sR sR) (i b6 b6))
abbrev eH:=my 2 12 6
abbrev sT:=f aU aU
abbrev sU:=my 5 11 7
abbrev sV:=D 5 sU (B 5 sU (E 5 sH (E 5 bF (H 5 bF jH))))
lemma Dk:M 18 22 11 68 18 0 55 1 0 0 0:=K 49 (I 10 (d (I 9 Bv (J 3 (J 6 (c (e (d sD (d sE kX)) (N (U (V (U mI))))) (N (U (V aH)))) (N (V (U (E 6 aM (G 3 dZ dZ)))))) (N (V (U (k bW (L 3 k4 (q aK fU)))))))) BA) (J 5 (J 5 (e (c (d (c BB BC) (d jB sF)) (N (U (V (f aY (b sG sG)))))) (N (U (V (U (my 4 10 5)))))) (N (U (V (U (D 5 cV sI)))))) (N (V (U (i (D 5 cV (L 3 m1 (q bH gZ))) (i eF eF))))))) (I 25 (J 12 (J 8 (I 4 (d BI (N (i sJ sJ))) (N (O 2 sL sL))) (N (U (B 4 sO sO)))) (N (V (U (B 6 sQ sQ))))) (N (V (U (A 20 (F 3 sS (F 2 (Z 0 1 0 (U (Z 0 1 0 (U c6) a4)) (b hE eH)) sS)) (C 10 (H 5 (A 5 (mz 6 10 4) (A 5 (j sT sT) (i eP qG))) (b sI mT)) (B 5 sV sV)))))))
abbrev sW:=X 10 0 0 (V jG) cF
abbrev hG:=mz 6 11 3
lemma Dl:M 18 6 11 0 17 68 42 1 0 2 0:=e (d (d (e iF (N (V aH))) (N (V (Z 10 0 0 (U (V (U sW))) (V (U sW)))))) (N (U (V (U (a hG (a hG (a hG eD)))))))) (N (U (V rA)))
abbrev sX:=g bV hB
abbrev sY:=g bW gY
abbrev sZ:=mz 6 18 4
abbrev s0:=a (my 6 18 12) (a sZ sZ)
lemma Dm:M 18 6 11 0 28 68 24 1 0 2 0:=e (d (d nV (N (V (U (O 0 sX sX))))) (N (U (V (U (b sY sY)))))) (N (U (V (U (b s0 s0)))))
lemma BM:M 1 11 6 0 36 0 3 1 0 0 2:=P rfl
abbrev s1:=my 6 11 5
abbrev s2:=h aJ f2
abbrev s3:=my 6 11 9
abbrev eI:=my 3 11 6
abbrev hH:=mz 4 11 1
abbrev s4:=a eI eI
abbrev s5:=b s4 s4
abbrev s6:=m (f (a s3 s3) eD) (b (f (k eI (o eI (f a2 a6))) (a hH (a hH hH))) (f s5 s5))
lemma Dn:M 18 22 6 12 65 0 111 1 0 0 2:=I 6 (J 3 (I 3 BM (N (V (m s1 (m s1 (n kI (b s2 s2))))))) (N (V (U (l (m aQ (X 3 0 3 aQ (V m2))) (a f8 f8)))))) (N (V (U (F 3 s6 s6))))
lemma s7:M 1 4 6 0 6 0 1 1 0 0 2:=P rfl
abbrev s8:=n aO g8
abbrev s9:=n (k d1 (m dM c7)) kJ
abbrev tA:=H 3 aI n8
abbrev hI:=p (a eQ (my 6 10 5)) (i tA (g a4 e4))
abbrev tB:=B 6 hI (m hI hI)
lemma Do:M 18 22 6 30 27 0 93 1 0 0 2:=I 18 (J 6 (I 6 (c (d s7 (N bR)) (N (V aV))) (N (V (m s8 s8)))) (N (V (U (o s9 s9))))) (N (V (U (F 9 tB tB))))
lemma BO:M 1 2 2 0 0 0 0 1 0 8 0:=P rfl
lemma BP:M 1 12 3 0 12 0 0 1 0 10 0:=P rfl
lemma BR:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
lemma BS:M 2 4 1 1 0 0 1 1 0 0 5:=R rfl
lemma BT:M 2 4 1 0 2 0 2 1 0 0 8:=R rfl
lemma BU:M 2 4 1 0 2 0 2 1 0 0 9:=R rfl
lemma BV:M 2 4 1 1 0 0 1 1 0 0 10:=R rfl
abbrev tC:=my 4 7 4
abbrev tD:=q bH (q bH lP)
abbrev tE:=f nK (b d5 d5)
abbrev tF:=h aT cZ
abbrev tG:=O 2 (a (mz 4 5 3) bN) (A 1 tF tF)
abbrev tH:=k eA (k eA (o eA r9))
abbrev tI:=O 9 (O 2 tG tG) (B 6 (H 3 a4 tA) (o tH tH))
lemma Dp:M 9 22 12 43 42 0 13 1 0 0 0:=I 38 (K 3 (K 2 (c (c nJ (e (d BO (N aC)) (N (U (V (U aA)))))) (d BP (N (V (my 3 12 8))))) (c (r (c (c (d BR (N (V aC))) (N (U (V aA)))) (N (U aA))) (N (V (U p1)))) (N (V (b bJ bJ))))) (J 1 (c (K 1 BS (K 1 lF (K 1 lG (K 1 BT (K 1 BU (e BV hS)))))) (N (l aF g3))) (N (V (i (a (mr 5 7) (my 5 7 2)) c8))))) (K 26 (J 6 (J 6 (c (e (c (d b0 (d i9 p0)) (N (U (V (ml 2 7 0 5 5 0))))) (N (U (V (U a7))))) (N (U (V (a tC tC))))) (N (U (V (U (o tD tD)))))) (N (V (U (D 6 (my 4 11 7) (o tE tE)))))) (N (V (C 13 tI tI))))
abbrev hJ:=mz 6 11 1
abbrev eJ:=my 6 22 15
lemma Dq:M 9 22 6 6 74 0 50 1 0 0 2:=I 3 (c (J 3 (d s7 (N bS)) (N (V (k bT (k bT (k bT f3)))))) (N (V (a hJ (a hJ hJ))))) (N (V (U (m eJ (m eJ (m eJ (m eJ (p (h aP oJ) (F 3 (b eH eH) (k eH (f a2 (a (mz 3 9 3) (my 3 9 9)))))))))))))
lemma B3:M 1 22 6 0 60 0 10 1 0 0 2:=P rfl
abbrev tJ:=my 6 22 12
abbrev tK:=D 5 (my 4 11 6) (E 5 aX (E 5 aX (E 5 aX (E 5 aX (E 5 aX fI)))))
lemma Dr:M 9 22 6 15 45 0 41 1 0 0 2:=I 15 B3 (N (V (U (D 15 tJ (D 15 tJ (A 10 (D 5 (my 2 22 12) (f (L 5 bN q1) (a (mz 5 11 5) (my 5 11 11)))) (C 5 tK tK)))))))
lemma B8:M 1 3 2 0 0 0 0 1 0 0 0:=P rfl
lemma B9:M 1 3 5 0 5 0 0 1 0 0 2:=P rfl
lemma Ca:M 3 1 7 0 4 7 0 1 0 3 0:=Q rfl
lemma Cb:M 1 2 3 0 2 0 0 1 0 4 0:=P rfl
lemma Cc:M 3 1 7 0 4 7 0 1 0 6 0:=Q rfl
lemma Cd:M 1 10 4 0 10 1 0 1 0 7 0:=P rfl
lemma Ce:M 1 5 3 0 9 0 0 1 0 0 7:=P rfl
lemma Cf:M 1 17 3 0 27 0 6 1 0 0 10:=P rfl
abbrev tL:=mz 3 10 1
lemma Cg:M 3 2 1 0 0 0 3 1 5 0 0:=R rfl
lemma Ch:M 3 2 1 0 0 0 3 1 5 0 1:=R rfl
lemma Ci:M 2 1 2 0 0 2 0 1 11 0 0:=Q rfl
lemma Cj:M 2 1 2 0 0 2 0 1 11 1 0:=Q rfl
abbrev tM:=k n6 (q aK (q aK (H 3 aK (k aK qR))))
abbrev tN:=o gN gN
abbrev tO:=mz 6 7 4
abbrev tP:=m eN eX
abbrev tQ:=B 1 gS gS
abbrev tR:=O 2 tQ tQ
abbrev tS:=b (my 3 9 4) (n aW pF)
abbrev tT:=g aN (j dK dK)
abbrev tU:=mz 4 9 2
abbrev tV:=O 2 eU eU
lemma Ds:M 18 17 13 72 27 0 7 1 0 0 0:=I 62 (K 2 (K 1 (J 6 (c (J 1 (c (e (d B8 (c sD (N (U aA)))) (d B9 (N aU))) Ca) (e (I 1 Cb (N b2)) (N (U c5)))) Cc) (K 3 (I 3 Cd (N (V (p (X 4 0 0 (V d8) d8) cT)))) (N (V (U (m dT (p aJ dG))))))) (c (c (d (I 1 Ce (N (V dI))) (N (V aK))) (N (U (V lJ)))) (N (V (U (b cG (a aR cG))))))) (I 2 Cf (N (V (f (D 2 oP fT) (a tL tL)))))) (J 27 (K 15 (J 18 (K 2 (d (d sE (e Cg Ch)) (d jA (d (c Ci Cj) sF))) (N (U (V (f (D 1 cP (h (ml 2 3 1 1 1 0) cC)) cQ))))) (N (U (V (Z 0 6 12 (o tM tM) (U (O 6 tN tN))))))) (N (U (V (U (A 15 (my 8 15 10) (D 15 (my 6 15 10) (B 15 (j cA cA) (C 8 (A 7 tO (A 7 tO (D 7 a7 (E 6 (mr 3 4) (G 3 tP tP))))) (O 4 tR tR)))))))))) (N (U (V (B 18 (A 9 (my 9 15 12) (L 9 (b hD hD) (a oG f5))) (A 9 (L 9 (j tS tS) (D 9 j1 (D 9 a9 (D 9 a9 jN)))) (G 9 (a tT tT) (D 9 tU (D 9 tU (G 5 tV fI))))))))))
abbrev tW:=a cV cV
abbrev tX:=b tW tW
abbrev tY:=b tX tX
abbrev tZ:=my 5 13 6
abbrev t0:=a i2 (l (n (a aC aC) aG) (h aW (X 6 0 0 (V aZ) aZ)))
abbrev t1:=g tZ (b tZ (h bN (a (my 5 11 5) (h bI (f t0 t0)))))
lemma Dt:M 18 6 13 0 23 72 42 1 0 2 0:=d (e (d gG (N (U (V (U nZ))))) (N (U (b tY tY)))) (N (U (b t1 t1)))
lemma Cs:M 1 6 13 0 36 5 0 1 0 2 0:=P rfl
abbrev t2:=j aP aP
abbrev t3:=g aM (a bR t2)
abbrev t4:=h d7 (f t3 t3)
abbrev t5:=g bW (h aK (h aK (g cI cO)))
abbrev t6:=h bW (i t5 t5)
lemma Du:M 18 6 13 0 36 72 24 1 0 2 0:=d (d Cs (N (U (b (my 6 13 7) (b t4 t4))))) (N (U (a t6 t6)))
abbrev t7:=mr 4 6
abbrev t8:=A 2 gH (A 1 t7 t7)
abbrev t9:=mz 6 7 1
abbrev hK:=b aP aP
abbrev uA:=h dH fX
abbrev uB:=a hC hC
abbrev uC:=b (G 1 uA uA) (a uB uB)
abbrev uD:=l (Z 6 0 0 (U (V (U aZ))) cM) (X 30 0 0 (V hF) r4)
abbrev uE:=b uD uD
lemma Dv:M 18 17 6 12 53 0 67 1 0 0 2:=I 4 (c (J 4 (I 4 (c rK (N (U jR))) (N (U tV))) (N (U (V (O 2 t8 t8))))) (N (V (U (b (h mJ (a t9 t9)) (h t2 (O 0 (O 0 b1 b1) (b hK hK)))))))) (N (V (U (i (G 2 uC uC) (i uE uE)))))
abbrev uF:=a (mz 4 6 1) hK
abbrev uG:=h a2 g1
abbrev uH:=C 6 (j gW gW) (F 3 uG uG)
abbrev uI:=F 6 uH uH
lemma Dw:M 18 17 6 30 20 0 49 1 0 0 2:=I 24 (J 3 (c (J 3 m0 (N (U b9))) (N (U (V (O 0 uF uF))))) (N (V (U (b (i iA eF) (a jY bQ)))))) (N (V (U (A 12 uI uI))))


theorem initial0 : Masked.Aug Masked.firstMask 9 29 14 45 83 0 40 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Cv

theorem side0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 14 0 20 45 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Cw

theorem specialSide0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 14 0 34 45 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Cx

theorem strip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 29 6 6 92 0 79 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Cy

theorem specialStrip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 29 6 15 56 0 70 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Cz

theorem tile0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial1 : Masked.Aug Masked.firstMask 18 18 15 76 42 0 19 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CE

theorem side1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 15 0 29 76 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CF

theorem specialSide1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 15 0 44 76 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CG

theorem strip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 18 6 12 53 0 83 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CH

theorem specialStrip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 18 6 30 19 0 65 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CI

theorem tile1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

theorem initial2 : Masked.Aug Masked.firstMask 9 18 10 41 12 0 1 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CN

theorem side2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 10 0 8 41 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CO

theorem specialSide2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 10 0 18 41 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CP

theorem strip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 18 6 6 62 0 36 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CQ

theorem specialStrip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 18 6 15 37 0 27 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CR

theorem tile2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial3 : Masked.Aug Masked.firstMask 18 25 17 80 109 0 55 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CS

theorem side3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 17 0 35 80 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CT

theorem specialSide3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 17 0 52 80 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CU

theorem strip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 25 6 12 77 0 123 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CV

theorem specialStrip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 25 6 30 36 0 105 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CW

theorem tile3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

theorem initial4 : Masked.Aug Masked.firstMask 9 25 12 43 55 0 19 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CX

theorem side4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 14 43 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CY

theorem specialSide4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 26 43 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CZ

theorem strip4 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 25 6 6 86 0 56 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C0

theorem specialStrip4 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 25 6 15 54 0 47 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C1

theorem tile4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial5 : Masked.Aug Masked.firstMask 18 26 19 84 132 0 67 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C2

theorem side5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 19 0 41 84 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C3

theorem specialSide5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 19 0 60 84 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C4

theorem strip5 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 26 6 12 77 0 139 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C5

theorem specialStrip5 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 26 6 30 35 0 121 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C6

theorem tile5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

theorem initial6 : Masked.Aug Masked.firstMask 9 26 20 51 166 0 19 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C7

theorem side6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 20 0 38 51 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C8

theorem specialSide6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 20 0 58 51 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact C9

theorem strip6 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 26 6 6 86 0 64 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Da

theorem specialStrip6 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 26 6 15 53 0 55 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Db

theorem tile6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial7 : Masked.Aug Masked.firstMask 18 33 9 64 21 0 127 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dc

theorem side7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 9 0 11 64 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dd

theorem specialSide7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 9 0 20 64 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact De

theorem strip7 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 33 6 12 101 0 179 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Df

theorem specialStrip7 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 33 6 30 52 0 161 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dg

theorem tile7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

theorem initial8 : Masked.Aug Masked.firstMask 9 21 10 41 11 0 16 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dh

theorem side8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 10 0 8 41 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CO

theorem specialSide8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 10 0 18 41 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CP

theorem strip8 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 21 6 6 68 0 51 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Di

theorem specialStrip8 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 21 6 15 40 0 42 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dj

theorem tile8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial9 : Masked.Aug Masked.firstMask 18 22 11 68 18 0 55 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dk

theorem side9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 11 0 17 68 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dl

theorem specialSide9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 11 0 28 68 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dm

theorem strip9 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 22 6 12 65 0 111 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dn

theorem specialStrip9 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 22 6 30 27 0 93 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Do

theorem tile9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

theorem initial10 : Masked.Aug Masked.firstMask 9 22 12 43 42 0 13 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dp

theorem side10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 14 43 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CY

theorem specialSide10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 26 43 12 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CZ

theorem strip10 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 22 6 6 74 0 50 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dq

theorem specialStrip10 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 22 6 15 45 0 41 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dr

theorem tile10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CA

theorem tileSide10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 24 6 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CB

theorem tileStrip10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 12 15 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CC

theorem tileBoth10 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 15 12 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CD

theorem initial11 : Masked.Aug Masked.firstMask 18 17 13 72 27 0 7 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ds

theorem side11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 13 0 23 72 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dt

theorem specialSide11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 13 0 36 72 24 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Du

theorem strip11 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 17 6 12 53 0 67 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dv

theorem specialStrip11 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 17 6 30 20 0 49 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dw

theorem tile11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CJ

theorem tileSide11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 24 12 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CK

theorem tileStrip11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 12 30 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CL

theorem tileBoth11 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 30 24 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CM

end CriticalTensor.GapTransfers.SeedsFlex28

/- # Twelve starting configurations for a variable shift and residue

Write the excess height over 65 as 12k+i. For each i a fixed
configuration grows in both directions. The number of special
last-axis strips is p−5. The number of special middle strips q
adjusts the effective shift by 2q. All four kinds of intersections
are accounted for in the mixed growth lemma.
-/

namespace CriticalTensor.GapTransfers.Flexible

open SeedsFlex28

def HeadTest (X m B t : ℕ) : Prop :=
  ∀ p q : ℕ, 5≤p → 14*p≤X+5 → q≤(X-65)/12 →
    3*m*((X-9*m)/2) ≤ 9*m*((B-(t+2*q)-2*p)/2)+1 →
    PairHead B X (t+2*q) p (2*m) m (9*m)

private theorem price_change {B C t p q h a r : ℕ} (hp : 5≤p) (hb : 2≤B)
    (cost : (B+t)*C+4*5=2*(a+r)+2*5*B+6) :
    ((B+(t+2*q))*C+4*p-2*p*B-6)/2-(r+(p-5)*h)=
      a+q*C-(p-5)*(h+B-2) := by
  have diff : (B+(t+2*q))*C+4*p+2*((p-5)*(h+B-2)) =
      2*(a+q*C+(r+(p-5)*h))+2*p*B+6 := by
    have expr := congrArg ((p-5)*·) (show h+B-2+2=h+B by omega)
    have add := congrArg (·*B) (show p-5+5=p by omega)
    nlinarith only [cost,expr,add,Nat.sub_add_cancel hp]
  omega

private theorem branch0 (k : ℕ) : HeadTest (65+12*k) 1 (35+6*k) 5 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial0 side0 specialSide0
    strip0 specialStrip0 tile0 tileSide0 tileStrip0 tileBoth0
    (1+1*k) q (9+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((35+6*k)+5)*(68+12*k)+4*5 =
      2*((83+(1+1*k)*20+(9+2*k)*(92+(1+1*k)*18))+(45+(9+2*k)*6))+2*5*(35+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 29+(1+1*k)*6=(35+6*k) by omega,show 14+(9+2*k)*6=(68+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (65+12*k)+3=(68+12*k) by omega,
    show p*(9*1)-2+2*1*(((65+12*k)-9*1)/2)=(45+(9+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((35+6*k)-(5+2*q)-2*p)/2)+1-(2*1+1)*(((65+12*k)-9*1)/2)=(40+(1+1*k)*21-q*9-(9+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch1 (k : ℕ) : HeadTest (66+12*k) 2 (36+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial1 side1 specialSide1
    strip1 specialStrip1 tile1 tileSide1 tileStrip1 tileBoth1
    (3+1*k) q (9+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((36+6*k)+6)*(69+12*k)+4*5 =
      2*((42+(3+1*k)*29+(9+2*k)*(53+(3+1*k)*18))+(76+(9+2*k)*12))+2*5*(36+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 18+(3+1*k)*6=(36+6*k) by omega,show 15+(9+2*k)*6=(69+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (66+12*k)+3=(69+12*k) by omega,
    show p*(9*2)-2+2*2*(((66+12*k)-9*2)/2)=(76+(9+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((36+6*k)-(6+2*q)-2*p)/2)+1-(2*2+2)*(((66+12*k)-9*2)/2)=(19+(3+1*k)*42-q*18-(9+2*k)*12-(p-5)*18) by omega]
  exact grown

private theorem branch2 (k : ℕ) : HeadTest (67+12*k) 1 (36+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial2 side2 specialSide2
    strip2 specialStrip2 tile2 tileSide2 tileStrip2 tileBoth2
    (3+1*k) q (10+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((36+6*k)+6)*(70+12*k)+4*5 =
      2*((12+(3+1*k)*8+(10+2*k)*(62+(3+1*k)*18))+(41+(10+2*k)*6))+2*5*(36+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 18+(3+1*k)*6=(36+6*k) by omega,show 10+(10+2*k)*6=(70+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (67+12*k)+3=(70+12*k) by omega,
    show p*(9*1)-2+2*1*(((67+12*k)-9*1)/2)=(41+(10+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((36+6*k)-(6+2*q)-2*p)/2)+1-(2*1+1)*(((67+12*k)-9*1)/2)=(1+(3+1*k)*21-q*9-(10+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch3 (k : ℕ) : HeadTest (68+12*k) 2 (37+6*k) 7 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial3 side3 specialSide3
    strip3 specialStrip3 tile3 tileSide3 tileStrip3 tileBoth3
    (2+1*k) q (9+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((37+6*k)+7)*(71+12*k)+4*5 =
      2*((109+(2+1*k)*35+(9+2*k)*(77+(2+1*k)*18))+(80+(9+2*k)*12))+2*5*(37+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 25+(2+1*k)*6=(37+6*k) by omega,show 17+(9+2*k)*6=(71+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (68+12*k)+3=(71+12*k) by omega,
    show p*(9*2)-2+2*2*(((68+12*k)-9*2)/2)=(80+(9+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((37+6*k)-(7+2*q)-2*p)/2)+1-(2*2+2)*(((68+12*k)-9*2)/2)=(55+(2+1*k)*42-q*18-(9+2*k)*12-(p-5)*18) by omega]
  exact grown

private theorem branch4 (k : ℕ) : HeadTest (69+12*k) 1 (37+6*k) 7 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial4 side4 specialSide4
    strip4 specialStrip4 tile4 tileSide4 tileStrip4 tileBoth4
    (2+1*k) q (10+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((37+6*k)+7)*(72+12*k)+4*5 =
      2*((55+(2+1*k)*14+(10+2*k)*(86+(2+1*k)*18))+(43+(10+2*k)*6))+2*5*(37+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 25+(2+1*k)*6=(37+6*k) by omega,show 12+(10+2*k)*6=(72+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (69+12*k)+3=(72+12*k) by omega,
    show p*(9*1)-2+2*1*(((69+12*k)-9*1)/2)=(43+(10+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((37+6*k)-(7+2*q)-2*p)/2)+1-(2*1+1)*(((69+12*k)-9*1)/2)=(19+(2+1*k)*21-q*9-(10+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch5 (k : ℕ) : HeadTest (70+12*k) 2 (38+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial5 side5 specialSide5
    strip5 specialStrip5 tile5 tileSide5 tileStrip5 tileBoth5
    (2+1*k) q (9+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((38+6*k)+6)*(73+12*k)+4*5 =
      2*((132+(2+1*k)*41+(9+2*k)*(77+(2+1*k)*18))+(84+(9+2*k)*12))+2*5*(38+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 26+(2+1*k)*6=(38+6*k) by omega,show 19+(9+2*k)*6=(73+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (70+12*k)+3=(73+12*k) by omega,
    show p*(9*2)-2+2*2*(((70+12*k)-9*2)/2)=(84+(9+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((38+6*k)-(6+2*q)-2*p)/2)+1-(2*2+2)*(((70+12*k)-9*2)/2)=(67+(2+1*k)*42-q*18-(9+2*k)*12-(p-5)*18) by omega]
  exact grown

private theorem branch6 (k : ℕ) : HeadTest (71+12*k) 1 (38+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial6 side6 specialSide6
    strip6 specialStrip6 tile6 tileSide6 tileStrip6 tileBoth6
    (2+1*k) q (9+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((38+6*k)+6)*(74+12*k)+4*5 =
      2*((166+(2+1*k)*38+(9+2*k)*(86+(2+1*k)*18))+(51+(9+2*k)*6))+2*5*(38+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 26+(2+1*k)*6=(38+6*k) by omega,show 20+(9+2*k)*6=(74+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (71+12*k)+3=(74+12*k) by omega,
    show p*(9*1)-2+2*1*(((71+12*k)-9*1)/2)=(51+(9+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((38+6*k)-(6+2*q)-2*p)/2)+1-(2*1+1)*(((71+12*k)-9*1)/2)=(19+(2+1*k)*21-q*9-(9+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch7 (k : ℕ) : HeadTest (72+12*k) 2 (39+6*k) 7 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial7 side7 specialSide7
    strip7 specialStrip7 tile7 tileSide7 tileStrip7 tileBoth7
    (1+1*k) q (11+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((39+6*k)+7)*(75+12*k)+4*5 =
      2*((21+(1+1*k)*11+(11+2*k)*(101+(1+1*k)*18))+(64+(11+2*k)*12))+2*5*(39+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 33+(1+1*k)*6=(39+6*k) by omega,show 9+(11+2*k)*6=(75+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (72+12*k)+3=(75+12*k) by omega,
    show p*(9*2)-2+2*2*(((72+12*k)-9*2)/2)=(64+(11+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((39+6*k)-(7+2*q)-2*p)/2)+1-(2*2+2)*(((72+12*k)-9*2)/2)=(127+(1+1*k)*42-q*18-(11+2*k)*12-(p-5)*18) by omega]
  exact grown

private theorem branch8 (k : ℕ) : HeadTest (73+12*k) 1 (39+6*k) 5 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial8 side8 specialSide8
    strip8 specialStrip8 tile8 tileSide8 tileStrip8 tileBoth8
    (3+1*k) q (11+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((39+6*k)+5)*(76+12*k)+4*5 =
      2*((11+(3+1*k)*8+(11+2*k)*(68+(3+1*k)*18))+(41+(11+2*k)*6))+2*5*(39+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 21+(3+1*k)*6=(39+6*k) by omega,show 10+(11+2*k)*6=(76+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (73+12*k)+3=(76+12*k) by omega,
    show p*(9*1)-2+2*1*(((73+12*k)-9*1)/2)=(41+(11+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((39+6*k)-(5+2*q)-2*p)/2)+1-(2*1+1)*(((73+12*k)-9*1)/2)=(16+(3+1*k)*21-q*9-(11+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch9 (k : ℕ) : HeadTest (74+12*k) 2 (40+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial9 side9 specialSide9
    strip9 specialStrip9 tile9 tileSide9 tileStrip9 tileBoth9
    (3+1*k) q (11+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((40+6*k)+6)*(77+12*k)+4*5 =
      2*((18+(3+1*k)*17+(11+2*k)*(65+(3+1*k)*18))+(68+(11+2*k)*12))+2*5*(40+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 22+(3+1*k)*6=(40+6*k) by omega,show 11+(11+2*k)*6=(77+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (74+12*k)+3=(77+12*k) by omega,
    show p*(9*2)-2+2*2*(((74+12*k)-9*2)/2)=(68+(11+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((40+6*k)-(6+2*q)-2*p)/2)+1-(2*2+2)*(((74+12*k)-9*2)/2)=(55+(3+1*k)*42-q*18-(11+2*k)*12-(p-5)*18) by omega]
  exact grown

private theorem branch10 (k : ℕ) : HeadTest (75+12*k) 1 (40+6*k) 6 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial10 side10 specialSide10
    strip10 specialStrip10 tile10 tileSide10 tileStrip10 tileBoth10
    (3+1*k) q (11+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((40+6*k)+6)*(78+12*k)+4*5 =
      2*((42+(3+1*k)*14+(11+2*k)*(74+(3+1*k)*18))+(43+(11+2*k)*6))+2*5*(40+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=9) hp (by omega) cost
  rw [show 22+(3+1*k)*6=(40+6*k) by omega,show 12+(11+2*k)*6=(78+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (75+12*k)+3=(78+12*k) by omega,
    show p*(9*1)-2+2*1*(((75+12*k)-9*1)/2)=(43+(11+2*k)*6)+(p-5)*9 by omega,
    show 9*1*(((40+6*k)-(6+2*q)-2*p)/2)+1-(2*1+1)*(((75+12*k)-9*1)/2)=(13+(3+1*k)*21-q*9-(11+2*k)*6-(p-5)*9) by omega]
  exact grown

private theorem branch11 (k : ℕ) : HeadTest (76+12*k) 2 (41+6*k) 7 := by
  intro p q hp low steps room
  have grown := VariableGrowth.grow (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) initial11 side11 specialSide11
    strip11 specialStrip11 tile11 tileSide11 tileStrip11 tileBoth11
    (4+1*k) q (11+2*k) (p-5) (by omega) (by omega) (by omega)
  have cost : ((41+6*k)+7)*(79+12*k)+4*5 =
      2*((27+(4+1*k)*23+(11+2*k)*(53+(4+1*k)*18))+(72+(11+2*k)*12))+2*5*(41+6*k)+6 := by ring
  have price := price_change (q:=q) (h:=18) hp (by omega) cost
  rw [show 17+(4+1*k)*6=(41+6*k) by omega,show 13+(11+2*k)*6=(79+12*k) by omega,
    ←price] at grown
  unfold PairHead
  dsimp only
  rw [show (76+12*k)+3=(79+12*k) by omega,
    show p*(9*2)-2+2*2*(((76+12*k)-9*2)/2)=(72+(11+2*k)*12)+(p-5)*18 by omega,
    show 9*2*(((41+6*k)-(7+2*q)-2*p)/2)+1-(2*2+2)*(((76+12*k)-9*2)/2)=(7+(4+1*k)*42-q*18-(11+2*k)*12-(p-5)*18) by omega]
  exact grown

/-- One of the twelve rows of the table works for every X from 65. -/
theorem cover {X : ℕ} (hx : 65≤X) :
    ∃ m B t, (m=1 ∧ X%2=1 ∨ m=2 ∧ X%2=0) ∧ B=(X+4+m)/2 ∧
      4+m≤t ∧ t≤7 ∧ B%2=t%2 ∧ (X=65 → t=5) ∧ HeadTest X m B t := by
  let k := (X-65)/12
  have choices : X=65+12*k ∨
      X=66+12*k ∨
      X=67+12*k ∨
      X=68+12*k ∨
      X=69+12*k ∨
      X=70+12*k ∨
      X=71+12*k ∨
      X=72+12*k ∨
      X=73+12*k ∨
      X=74+12*k ∨
      X=75+12*k ∨
      X=76+12*k := by
    dsimp only [k]
    omega
  rcases choices with e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]
    exact ⟨1,(35+6*k),5,by omega,by omega,by decide,by decide,
      by omega,by omega,branch0 k⟩
  · rw [e]
    exact ⟨2,(36+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch1 k⟩
  · rw [e]
    exact ⟨1,(36+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch2 k⟩
  · rw [e]
    exact ⟨2,(37+6*k),7,by omega,by omega,by decide,by decide,
      by omega,by omega,branch3 k⟩
  · rw [e]
    exact ⟨1,(37+6*k),7,by omega,by omega,by decide,by decide,
      by omega,by omega,branch4 k⟩
  · rw [e]
    exact ⟨2,(38+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch5 k⟩
  · rw [e]
    exact ⟨1,(38+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch6 k⟩
  · rw [e]
    exact ⟨2,(39+6*k),7,by omega,by omega,by decide,by decide,
      by omega,by omega,branch7 k⟩
  · rw [e]
    exact ⟨1,(39+6*k),5,by omega,by omega,by decide,by decide,
      by omega,by omega,branch8 k⟩
  · rw [e]
    exact ⟨2,(40+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch9 k⟩
  · rw [e]
    exact ⟨1,(40+6*k),6,by omega,by omega,by decide,by decide,
      by omega,by omega,branch10 k⟩
  · rw [e]
    exact ⟨2,(41+6*k),7,by omega,by omega,by decide,by decide,
      by omega,by omega,branch11 k⟩

end CriticalTensor.GapTransfers.Flexible

/- # One construction for arbitrary residues from five onward

The twelve height classes choose tiles without referring to the
shift x. The counts of the two special strips depend on the
remainder and on the available middle width. -/

namespace CriticalTensor.GapTransfers

theorem variable_core {d x y : ℕ} (hx : 7≤x) (hd : 3*x≤d)
    (area : x*y+5*d=4*d*d+2) (hp : 5≤d%x) : OddCore d x y := by
  have low := (odd_pair_bounds (by omega) hd area).2.1
  obtain ⟨m,B,t,mode,width,lo,hi,parity,initial,head⟩ :=
    Flexible.cover (X:=oddHeight d x y) (by omega)
  obtain ⟨_,budget,_,room,bound⟩ :=
    bounded_pair_limits hx hd area rfl rfl hp mode width lo hi parity initial
  exact bounded_linear hx hd area rfl rfl hp mode width lo hi parity initial
    (head _ _ hp bound budget room)

end CriticalTensor.GapTransfers

/- # Unit-surplus equations at shifted sides seven and seventy-seven

At side seven the two roots coincide. At side seventy-seven the
compatible residues are five and fifty-four. In each case the
second shifted width is determined exactly by the quotient.
-/

namespace CriticalTensor.GapTransfers

private theorem residue28 {d x y : ℕ} (area : x*y+5*d=4*d*d+2) :
    (5*(d%x))%x=(4*(d%x)*(d%x)+2)%x := by
  have e := congrArg (fun a => a%x) area
  change (x*y+5*d)%x=(4*d*d+2)%x at e
  rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at e
  have r : d%x ≡ d [MOD x] := Nat.mod_mod d x
  have step : 5*d ≡ 4*d*d+2 [MOD x] := e
  exact (r.mul_left 5).trans (step.trans (((r.mul_left 4).mul r).add_right 2).symm)

theorem shifted_seven_iff {d y : ℕ} :
    7*y+5*d=4*d*d+2 ↔ ∃ l : ℕ, d=7*l+5 ∧ y=28*l*l+35*l+11 := by
  constructor
  · intro area
    have check : ∀ r : Fin 7, (5*r.val)%7=(4*r.val*r.val+2)%7 → r.val=5 :=
      by decide +kernel
    have rem : d%7=5 := check ⟨d%7,Nat.mod_lt _ (by decide)⟩ (residue28 area)
    have eq : d=7*(d/7)+5 := by omega
    exact ⟨d/7,eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
  rintro ⟨l,rfl,rfl⟩
  ring

theorem shifted_seventy_seven_iff {d y : ℕ} :
    77*y+5*d=4*d*d+2 ↔ ∃ l : ℕ,
      (d=77*l+5 ∧ y=308*l*l+35*l+1) ∨
      (d=77*l+54 ∧ y=308*l*l+427*l+148) := by
  constructor
  · intro area
    have check : ∀ r : Fin 77, (5*r.val)%77=(4*r.val*r.val+2)%77 → r.val=5 ∨ r.val=54 :=
      by decide +kernel
    have rem : d%77=5 ∨ d%77=54 :=
      check ⟨d%77,Nat.mod_lt _ (by decide)⟩ (residue28 area)
    refine ⟨d/77,?_⟩
    rcases rem with h|h
    · have eq : d=77*(d/77)+5 := by omega
      exact .inl ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
    · have eq : d=77*(d/77)+54 := by omega
      exact .inr ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
  rintro ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> ring

theorem seven_exists (d : ℕ) : (∃ y : ℕ, 7*y+5*d=4*d*d+2) ↔ d%7=5 := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨l,eq,_⟩ := shifted_seven_iff.mp h
    omega
  intro h
  exact ⟨_,shifted_seven_iff.mpr ⟨d/7,by omega,rfl⟩⟩

theorem seventy_seven_exists (d : ℕ) :
    (∃ y : ℕ, 77*y+5*d=4*d*d+2) ↔ d%77=5 ∨ d%77=54 := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨l,h|h⟩ := shifted_seventy_seven_iff.mp h <;> omega
  rintro (h|h)
  · exact ⟨_,shifted_seventy_seven_iff.mpr ⟨d/77,.inl ⟨by omega,rfl⟩⟩⟩
  · exact ⟨_,shifted_seventy_seven_iff.mpr ⟨d/77,.inr ⟨by omega,rfl⟩⟩⟩

theorem seven_parities (d : ℕ) :
    ((d%2=0 ∧ ∃ y : ℕ, 7*y+5*d=4*d*d+2) ↔ d%14=12) ∧
    ((d%2=1 ∧ ∃ y : ℕ, 7*y+5*d=4*d*d+2) ↔ d%14=5) := by
  rw [seven_exists]
  omega

theorem seventy_seven_parities (d : ℕ) :
    ((d%2=0 ∧ ∃ y : ℕ, 77*y+5*d=4*d*d+2) ↔ d%154=54 ∨ d%154=82) ∧
    ((d%2=1 ∧ ∃ y : ℕ, 77*y+5*d=4*d*d+2) ↔ d%154=5 ∨ d%154=131) := by
  rw [seventy_seven_exists]
  omega

/-- At remainder five the odd shifted side must divide 77. -/
theorem remainder_five_sides {d x y : ℕ} (rem : d%x=5)
    (area : x*y+5*d=4*d*d+2) : x=7 ∨ x=11 ∨ x=77 := by
  have xp : 0<x := by
    by_contra! bad
    have hx : x=0 := by omega
    subst x
    simp only [Nat.mod_zero] at rem
    subst d
    simp at area
  have xl := Nat.mod_lt d xp
  have eq := residue28 area
  rw [rem] at eq
  have h : 25 ≡ 102 [MOD x] := eq
  have dv : x ∣ 77 := (Nat.modEq_iff_dvd' (by decide : (25:ℕ)≤102)).mp h
  have bound := Nat.le_of_dvd (by decide : 0<77) dv
  have cases : ∀ r : Fin 78, 5<r.val → r.val ∣ 77 →
      r.val=7 ∨ r.val=11 ∨ r.val=77 := by decide +kernel
  exact cases ⟨x,by omega⟩ (by change 5<x; omega) dv

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R2.H1 := by
  intro small d x y j same hd area a b c r fit
  subst x
  have order : 77≤y := by
    obtain ⟨l,h|h⟩ := shifted_seventy_seven_iff.mp area
    · obtain ⟨d₀,rfl⟩ := h
      have hl : 1≤l := by omega
      nlinarith
    · obtain ⟨_,rfl⟩ := h
      omega
  refine CriticalTensor.Gap.shift_span (e:=1) (by omega : 3≤d) order area ?_ j fit
  by_cases high : 3*77≤d
  · have hp : 5≤d%77 := by have := (seventy_seven_exists d).mp ⟨y,area⟩;omega
    exact of_odd_core (by decide) (by decide) high area
      (variable_core (by decide) high area hp)
  exact small d y hd (by omega) area
