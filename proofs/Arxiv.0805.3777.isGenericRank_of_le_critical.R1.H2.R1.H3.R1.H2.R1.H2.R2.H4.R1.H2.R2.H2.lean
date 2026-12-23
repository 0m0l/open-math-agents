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

/- # Narrow panels for the first mask

For each panel, use one initial block and repeated blocks of two other
heights. Within this stack the ordinary points and first-axis fibers of
each block have constant sum W. Along the last axis the repeated panels
instead share the sum of ordinary points and last-axis fibers. These
facts make all intermediate counts automatic.
-/

namespace CriticalTensor.GapTransfers.BelowPanels

open CriticalAugmented

/-- Offsets x and z are the initial positions on the first and last axes.
Offset two on the first axis removes its special row. Any last-axis
offset at least two removes the diagonal and the two special columns. -/
def Block (x z h a b r W g : ℕ) : Prop :=
  Masked.Aug (fun i j k => Masked.firstMask (x+i) j (z+k)) h a b r (W-r) 0 g

private theorem append {h a b r W g u s p z : ℕ} (head : Block 0 z h a b r W g)
    (next : Block 2 z u a b s W p) (hh : 0<h) (cap : r+s ≤ W) :
    Block 0 z (h+u) a b (r+s) W (g+p) := by
  unfold Block at *
  have eq : (fun i j k => Masked.firstMask (0+(h+i)) j (z+k)) =
      (fun i j k => Masked.firstMask (2+i) j (z+k)) := by
    funext i j k
    have e : (h+i == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have f : (2+i == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [Masked.firstMask,e,f]
  refine Masked.split_first (s:=fun i j k => Masked.firstMask (0+i) j (z+k))
    (a₁:=h) (r₁:=r) (r₂:=s) (β₁:=0) (β₂:=0) ?_ ?_
  · rwa [show W-(r+s)+s=W-r by omega]
  · rwa [eq,show W-(r+s)+r=W-s by omega]

private theorem repeat_rows {h a b r W g u s p z : ℕ} (n : ℕ)
    (head : Block 0 z h a b r W g) (next : Block 2 z u a b s W p)
    (hh : 0<h) (cap : r+n*s ≤ W) : Block 0 z (h+n*u) a b (r+n*s) W (g+n*p) := by
  induction n with
  | zero => simpa using head
  | succ n ih =>
    rw [Nat.succ_mul n s,← Nat.add_assoc] at cap
    rw [Nat.succ_mul n u,Nat.succ_mul n s,Nat.succ_mul n p,
      ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    exact append (ih (by omega)) next (by omega) cap

/-- Two repeated groups complete the height of either kind of panel. -/
theorem rows {h a b r W g u s p v t q z : ℕ} (n m : ℕ)
    (head : Block 0 z h a b r W g) (low : Block 2 z u a b s W p)
    (high : Block 2 z v a b t W q) (hh : 0<h) (cap : r+n*s+m*t ≤ W) :
    Block 0 z (h+n*u+m*v) a b (r+n*s+m*t) W (g+n*p+m*q) :=
  repeat_rows m (repeat_rows n head low hh (by omega)) high (by omega) cap

private theorem far_mask {b : ℕ} (hb : 2≤b) :
    (fun i j k => Masked.firstMask i j (b+k)) =
    (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
  funext i j k
  by_cases h : j < 2
  · have e : (j == b+k) = false := beq_eq_false_iff_ne.mpr (by omega)
    have f : (j == 3+k) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [Masked.firstMask,h,e,f]
  · simp [Masked.firstMask,h,show ¬ b+k<2 by omega,show ¬ 3+k<2 by omega]

private theorem build {h a b r α w s p γ g : ℕ} (n : ℕ) (hb : 2≤b)
    (core : Masked.Aug Masked.firstMask h a b r α 0 (γ+n*s))
    (part : Masked.Aug (fun i j k => Masked.firstMask (0+i) j (3+k)) h a w s p 0 g)
    (bal : g+s=γ+(r+n*s)) :
    Masked.Aug Masked.firstMask h a (b+n*w) (r+n*s) (α+n*p) 0 γ := by
  induction n generalizing γ with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n s] at core bal
    have prior := ih (γ:=γ+s) (by rw [show γ+s+n*s=γ+(n*s+s) by omega];exact core) (by omega)
    rw [Nat.succ_mul n w,Nat.succ_mul n s,Nat.succ_mul n p,
      ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    refine Masked.split_third (s:=Masked.firstMask) (β₁:=0) (β₂:=0) prior ?_
    rw [far_mask (by omega : 2≤b+n*w),show γ+(r+n*s)=g by omega]
    exact part

/-- Recover the full first-mask block from a core and n identical panels.
This statement requires only that the first two columns lie in the core. -/
theorem recover {h a b r α n w s p : ℕ}
    (core : Block 0 0 h a b r (α+r) (n*s))
    (part : Block 0 3 h a w s (p+s) (r+n*s-s))
    (hb : 2≤b) (hn : 1≤n) :
    Masked.Aug Masked.firstMask h a (b+n*w) (r+n*s) (α+n*p) 0 0 := by
  unfold Block at core part
  have eq : (fun i j k => Masked.firstMask (0+i) j (0+k)) = Masked.firstMask := by
    funext i j k
    simp
  rw [eq,Nat.add_sub_cancel] at core
  rw [Nat.add_sub_cancel] at part
  have enough := Nat.le_mul_of_pos_left s hn
  exact build n hb (by rw [Nat.zero_add];exact core) part (by omega)

end CriticalTensor.GapTransfers.BelowPanels

/- # The five initial witnesses at shift 77

The first masked panel and each repeated strip use only three row types.
The opposite side of the coupling has height two. -/


namespace Shift77Small.Trees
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
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@J 0
abbrev e:=@A 1
abbrev f:=@K 0
abbrev g:=@D 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@I 0
abbrev k:=@B 2
abbrev l:=@B 1
abbrev m:=@B 3
abbrev n:=@A 2
abbrev o:=@G 0
abbrev p:=@F 1
abbrev q:=@H 0
abbrev r:=@L 0
abbrev s:=@J 1
abbrev t:=@D 1
abbrev u:=@K 1
abbrev v:=@E 1
abbrev w:=@B 4
abbrev x:=@D 3
abbrev y:=@A 3
abbrev z:=@D 2
abbrev T:=@S 0
abbrev W:=@O 1

lemma G4:M 2 1 3 0 0 2 0 1 0 0 0:=Q rfl
lemma G5:M 2 1 3 0 0 2 0 1 0 1 0:=Q rfl
lemma pCR:M 1 2 3 0 2 0 0 1 0 2 0:=P rfl
abbrev dD:=my 2 3 2
lemma pCS:M 1 4 2 0 4 0 0 1 0 0 3:=P rfl
abbrev bH:=mz 2 4 1
lemma pCT:M 2 1 5 0 0 3 1 1 0 4 0:=Q rfl
lemma pCU:M 2 1 5 0 0 3 1 1 0 5 0:=Q rfl
lemma G6:M 2 4 1 0 2 0 2 1 0 0 5:=R rfl
lemma G7:M 2 4 1 0 0 1 2 1 0 0 6:=R rfl
lemma G8:M 2 4 1 0 2 0 2 1 0 0 7:=R rfl
lemma G9:M 2 4 1 0 0 1 2 1 0 0 8:=R rfl
lemma Ha:M 2 4 1 0 2 0 2 1 0 0 9:=R rfl
abbrev Hb:=my 2 5 1
lemma Hc:M 2 1 4 0 0 2 1 1 0 6 0:=Q rfl
lemma pCV:M 2 1 4 0 2 2 0 1 0 7 0:=Q rfl
lemma pCW:M 2 1 4 0 0 2 1 1 0 8 0:=Q rfl
lemma pCX:M 2 1 4 0 2 2 0 1 0 9 0:=Q rfl
abbrev gS:=my 4 6 3
abbrev d8:=mz 4 6 2
abbrev gT:=c gS d8
lemma Hd:M 2 1 4 0 0 2 1 1 0 10 0:=Q rfl
lemma pCY:M 2 1 4 0 0 2 1 1 0 11 0:=Q rfl
lemma He:M 2 1 4 0 0 2 1 1 0 12 0:=Q rfl
lemma pCZ:M 2 1 4 0 0 2 1 1 0 13 0:=Q rfl
lemma Hf:M 2 1 4 0 0 2 1 1 0 14 0:=Q rfl
lemma Hg:M 2 1 4 0 2 2 0 1 0 15 0:=Q rfl
lemma pC0:M 2 1 4 0 2 2 0 1 0 16 0:=Q rfl
lemma Hh:M 2 1 4 0 2 2 0 1 0 17 0:=Q rfl
lemma pC1:M 2 1 4 0 2 2 0 1 0 18 0:=Q rfl
lemma pC2:M 2 1 4 0 2 2 0 1 0 19 0:=Q rfl
lemma pC3:M 2 1 4 0 0 2 1 1 0 20 0:=Q rfl
lemma pC4:M 2 1 4 0 2 2 0 1 0 21 0:=Q rfl
abbrev u5:=c (mz 6 12 3) (my 6 12 6)
lemma pC7:M 1 6 2 0 0 0 0 1 0 22 0:=P rfl
abbrev aX:=my 2 6 6
abbrev cM:=mr 2 6
abbrev jA:=mz 2 6 1
lemma pC8:M 2 1 4 0 2 2 0 1 0 28 0:=Q rfl
lemma Hi:M 2 1 4 0 2 2 0 1 0 29 0:=Q rfl
lemma Hj:M 2 1 4 0 2 2 0 1 0 30 0:=Q rfl
lemma u6:M 2 1 4 0 2 2 0 1 0 31 0:=Q rfl
lemma Hk:M 2 1 4 0 0 2 1 1 0 32 0:=Q rfl
lemma u7:M 2 1 4 0 2 2 0 1 0 33 0:=Q rfl
lemma Hl:M 2 1 4 0 2 2 0 1 0 34 0:=Q rfl
lemma Hm:M 2 1 4 0 0 2 1 1 0 35 0:=Q rfl
lemma Hn:M 2 1 4 0 2 2 0 1 0 36 0:=Q rfl
lemma pC9:M 2 1 4 0 0 2 1 1 0 37 0:=Q rfl
lemma pDA:M 2 1 4 0 2 2 0 1 0 38 0:=Q rfl
abbrev Ho:=d pC9 pDA
lemma Hp:M 2 1 4 0 0 2 1 1 0 39 0:=Q rfl
lemma pDB:M 2 1 4 0 2 2 0 1 0 40 0:=Q rfl
lemma u8:M 2 1 4 0 2 2 0 1 0 41 0:=Q rfl
lemma Hq:M 2 1 4 0 0 2 1 1 0 42 0:=Q rfl
lemma Hr:M 2 1 4 0 2 2 0 1 0 43 0:=Q rfl
lemma pDC:M 2 1 4 0 0 2 1 1 0 44 0:=Q rfl
lemma pDD:M 2 1 4 0 2 2 0 1 0 45 0:=Q rfl
abbrev gU:=my 2 24 18
abbrev aY:=mz 2 3 1
abbrev a9:=h aY aY
abbrev b6:=q a9 a9
abbrev aJ:=my 2 6 3
abbrev aH:=h jA aJ
abbrev cN:=Y 3 0 0 b6 (U aH)
abbrev d9:=a cN cN
abbrev gV:=a d9 d9
lemma pDE:M 2 1 4 0 0 2 1 1 0 46 0:=Q rfl
lemma pDF:M 2 1 4 0 2 2 0 1 0 47 0:=Q rfl
lemma pDG:M 2 1 4 0 0 2 1 1 0 48 0:=Q rfl
lemma pDH:M 2 1 4 0 2 2 0 1 0 49 0:=Q rfl
lemma pDI:M 1 2 4 0 4 0 0 1 0 50 0:=P rfl
abbrev aS:=my 2 4 2
lemma pDJ:M 2 1 4 0 0 2 1 1 0 52 0:=Q rfl
lemma pDK:M 2 1 4 0 0 2 1 1 0 53 0:=Q rfl
lemma pDL:M 2 1 4 0 2 2 0 1 0 54 0:=Q rfl
lemma pDM:M 2 1 4 0 0 2 1 1 0 55 0:=Q rfl
lemma pDN:M 2 1 4 0 2 2 0 1 0 56 0:=Q rfl
lemma pDO:M 2 1 4 0 0 2 1 1 0 57 0:=Q rfl
lemma pDP:M 2 1 4 0 2 2 0 1 0 58 0:=Q rfl
lemma pDQ:M 2 1 4 0 0 2 1 1 0 59 0:=Q rfl
lemma pDR:M 2 1 4 0 2 2 0 1 0 60 0:=Q rfl
lemma pDS:M 1 2 2 0 0 0 0 1 0 61 0:=P rfl
abbrev aB:=mz 2 2 2
abbrev eA:=mr 2 2
abbrev aA:=mz 2 2 1
lemma Hs:M 2 1 4 0 0 2 1 1 0 63 0:=Q rfl
lemma pDT:M 2 1 4 0 2 2 0 1 0 64 0:=Q rfl
lemma Ht:M 2 1 4 0 2 2 0 1 0 65 0:=Q rfl
lemma pDU:M 2 1 4 0 2 2 0 1 0 66 0:=Q rfl
lemma pDV:M 2 1 4 0 0 2 1 1 0 67 0:=Q rfl
lemma pDW:M 2 1 4 0 2 2 0 1 0 68 0:=Q rfl
lemma Hu:M 2 1 4 0 0 2 1 1 0 69 0:=Q rfl
lemma pDX:M 2 1 4 0 2 2 0 1 0 70 0:=Q rfl
lemma Hv:M 2 1 4 0 0 2 1 1 0 71 0:=Q rfl
lemma pDY:M 2 1 4 0 2 2 0 1 0 72 0:=Q rfl
lemma pDZ:M 2 1 4 0 0 2 1 1 0 73 0:=Q rfl
lemma pD0:M 2 1 4 0 2 2 0 1 0 74 0:=Q rfl
lemma Hw:M 2 1 4 0 0 2 1 1 0 75 0:=Q rfl
lemma pD1:M 2 1 4 0 2 2 0 1 0 76 0:=Q rfl
lemma pD2:M 2 1 4 0 2 2 0 1 0 77 0:=Q rfl
lemma Hx:M 2 1 4 0 0 2 1 1 0 78 0:=Q rfl
lemma pD3:M 2 1 4 0 2 2 0 1 0 79 0:=Q rfl
lemma Hy:M 2 1 4 0 2 2 0 1 0 80 0:=Q rfl
lemma Hz:M 2 1 4 0 0 2 1 1 0 81 0:=Q rfl
lemma pD4:M 2 1 4 0 2 2 0 1 0 82 0:=Q rfl
lemma pD5:M 2 1 4 0 0 2 1 1 0 83 0:=Q rfl
lemma pD6:M 2 1 4 0 2 2 0 1 0 84 0:=Q rfl
abbrev HA:=d pD5 pD6
lemma HB:M 2 1 4 0 0 2 1 1 0 85 0:=Q rfl
lemma pD7:M 2 1 4 0 2 2 0 1 0 86 0:=Q rfl
lemma pD8:M 2 1 4 0 2 2 0 1 0 87 0:=Q rfl
lemma HC:M 2 1 4 0 0 2 1 1 0 88 0:=Q rfl
lemma pD9:M 2 1 4 0 2 2 0 1 0 89 0:=Q rfl
lemma pEA:M 2 1 4 0 0 2 1 1 0 90 0:=Q rfl
lemma pEB:M 2 1 4 0 2 2 0 1 0 91 0:=Q rfl
lemma aI:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev HD:=my 2 3 0
abbrev bA:=a aI (h HD HD)
abbrev cO:=h aH bA
abbrev HF:=i cO cO
abbrev HG:=a (a (r aH HF) u5) (c (mz 6 24 3) (my 6 24 12))
lemma HH:M 2 4 1 0 2 0 2 1 0 0 10:=R rfl
lemma pEE:M 2 4 1 0 0 1 2 1 0 0 11:=R rfl
lemma pEF:M 2 4 1 0 2 0 2 1 0 0 12:=R rfl
lemma pEG:M 2 4 1 0 0 1 2 1 0 0 13:=R rfl
lemma u9:M 2 4 1 0 2 0 2 1 0 0 14:=R rfl
abbrev HI:=f pEE (f pEF (f pEG u9))
lemma HJ:M 2 4 1 0 0 1 2 1 0 0 15:=R rfl
lemma vA:M 2 4 1 0 2 0 2 1 0 0 16:=R rfl
abbrev HK:=f HJ vA
lemma vB:M 2 4 1 0 2 0 2 1 0 0 17:=R rfl
lemma HL:M 2 4 1 0 2 0 2 1 0 0 18:=R rfl
lemma HN:M 2 4 1 0 2 0 2 1 0 0 19:=R rfl
lemma pEH:M 2 4 1 0 0 1 2 1 0 0 20:=R rfl
lemma pEI:M 2 4 1 0 2 0 2 1 0 0 21:=R rfl
abbrev vC:=f pEH pEI
abbrev vD:=f vB (f HL (f HN vC))
abbrev jB:=my 2 6 5
abbrev jC:=T aH cO
abbrev HO:=T jB jC
abbrev bB:=mr 2 3
abbrev gW:=h bB aY
abbrev jD:=q gW a9
abbrev aK:=h jA jA
abbrev m9:=q jD aK
abbrev cP:=X 0 0 0 aB (V aB)
abbrev aQ:=Z 2 0 0 (U (V (U aA))) cP
abbrev bV:=Z 1 0 0 (V (U aQ)) (V (U aQ))
abbrev jE:=i bV bV
abbrev HQ:=my 6 12 2
abbrev aR:=mz 2 5 1
abbrev bC:=r cP aI
abbrev bI:=g aR bC
abbrev jF:=mz 3 6 1
abbrev vE:=my 3 6 2
abbrev eB:=c jF vE
abbrev bJ:=c (mz 3 12 1) (my 3 12 4)
abbrev nA:=a (a bI eB) bJ
abbrev HR:=b nA nA
abbrev HS:=b HR HR
abbrev HT:=mz 5 11 2
abbrev nB:=h cM aJ
abbrev vF:=q nB aH
abbrev aZ:=T aY aI
abbrev a0:=r aY aZ
abbrev bK:=c (mz 3 8 3) (my 3 8 8)
abbrev HU:=my 6 23 5
lemma pEO:M 2 1 4 0 0 2 1 1 0 92 0:=Q rfl
lemma pEP:M 2 1 4 0 2 2 0 1 0 93 0:=Q rfl
lemma pEQ:M 2 1 4 0 0 2 1 1 0 94 0:=Q rfl
lemma pER:M 2 1 4 0 2 2 0 1 0 95 0:=Q rfl
lemma pES:M 2 1 4 0 0 2 1 1 0 96 0:=Q rfl
lemma pET:M 2 1 4 0 2 2 0 1 0 97 0:=Q rfl
lemma pEU:M 2 1 4 0 0 2 1 1 0 98 0:=Q rfl
lemma pEV:M 2 1 4 0 0 2 1 1 0 99 0:=Q rfl
lemma pEW:M 2 1 4 0 2 2 0 1 0 100 0:=Q rfl
lemma pEX:M 2 1 4 0 0 2 1 1 0 101 0:=Q rfl
lemma pEY:M 2 1 4 0 2 2 0 1 0 102 0:=Q rfl
lemma pEZ:M 2 1 4 0 2 2 0 1 0 103 0:=Q rfl
lemma pE0:M 2 1 4 0 0 2 1 1 0 104 0:=Q rfl
lemma pE1:M 2 1 4 0 2 2 0 1 0 105 0:=Q rfl
lemma pE2:M 2 1 4 0 0 2 1 1 0 106 0:=Q rfl
lemma pE3:M 2 1 4 0 2 2 0 1 0 107 0:=Q rfl
lemma pE4:M 2 1 4 0 0 2 1 1 0 108 0:=Q rfl
lemma pE5:M 2 1 4 0 2 2 0 1 0 109 0:=Q rfl
lemma pE6:M 2 1 4 0 2 2 0 1 0 110 0:=Q rfl
lemma pE7:M 2 1 4 0 0 2 1 1 0 111 0:=Q rfl
lemma pE8:M 2 1 4 0 2 2 0 1 0 112 0:=Q rfl
lemma pE9:M 2 1 4 0 0 2 1 1 0 113 0:=Q rfl
lemma pFA:M 2 1 4 0 2 2 0 1 0 114 0:=Q rfl
lemma pFB:M 2 1 4 0 0 2 1 1 0 115 0:=Q rfl
lemma pFC:M 2 1 4 0 0 2 1 1 0 116 0:=Q rfl
lemma pFD:M 2 1 4 0 0 2 1 1 0 117 0:=Q rfl
lemma pFE:M 2 1 4 0 2 2 0 1 0 118 0:=Q rfl
lemma pFF:M 1 2 4 0 0 2 0 1 0 119 0:=P rfl
abbrev cQ:=mz 2 4 2
lemma HV:M 2 1 4 0 0 2 1 1 0 121 0:=Q rfl
lemma HW:M 2 1 4 0 0 2 1 1 0 122 0:=Q rfl
lemma pFG:M 2 1 4 0 2 2 0 1 0 123 0:=Q rfl
lemma HX:M 2 1 4 0 0 2 1 1 0 124 0:=Q rfl
lemma pFH:M 2 1 4 0 2 2 0 1 0 125 0:=Q rfl
lemma pFI:M 2 1 4 0 0 2 1 1 0 126 0:=Q rfl
lemma HY:M 2 1 4 0 2 2 0 1 0 127 0:=Q rfl
lemma HZ:M 2 1 4 0 0 2 1 1 0 128 0:=Q rfl
lemma H0:M 2 1 4 0 2 2 0 1 0 129 0:=Q rfl
lemma pFJ:M 2 1 4 0 0 2 1 1 0 130 0:=Q rfl
lemma H1:M 2 1 4 0 2 2 0 1 0 131 0:=Q rfl
lemma pFK:M 2 1 4 0 0 2 1 1 0 132 0:=Q rfl
lemma pFL:M 2 1 4 0 2 2 0 1 0 133 0:=Q rfl
lemma pFM:M 2 1 4 0 2 2 0 1 0 134 0:=Q rfl
lemma pFN:M 2 1 4 0 2 2 0 1 0 135 0:=Q rfl
lemma H2:M 2 1 4 0 0 2 1 1 0 136 0:=Q rfl
lemma pFO:M 2 1 4 0 2 2 0 1 0 137 0:=Q rfl
lemma H3:M 2 1 4 0 0 2 1 1 0 138 0:=Q rfl
lemma pFP:M 2 1 4 0 2 2 0 1 0 139 0:=Q rfl
lemma H4:M 2 1 4 0 0 2 1 1 0 140 0:=Q rfl
lemma pFQ:M 2 1 4 0 2 2 0 1 0 141 0:=Q rfl
abbrev H5:=d H3 (d pFP (d H4 pFQ))
lemma pFR:M 2 1 4 0 0 2 1 1 0 142 0:=Q rfl
lemma pFS:M 2 1 4 0 2 2 0 1 0 143 0:=Q rfl
lemma H6:M 2 1 4 0 0 2 1 1 0 144 0:=Q rfl
lemma H7:M 2 1 4 0 0 2 1 1 0 145 0:=Q rfl
lemma H8:M 2 1 4 0 2 2 0 1 0 146 0:=Q rfl
lemma H9:M 2 1 4 0 0 2 1 1 0 147 0:=Q rfl
lemma pFT:M 2 1 4 0 2 2 0 1 0 148 0:=Q rfl
lemma Ia:M 2 1 4 0 0 2 1 1 0 149 0:=Q rfl
lemma pFU:M 2 1 4 0 2 2 0 1 0 150 0:=Q rfl
lemma Ib:M 2 1 4 0 0 2 1 1 0 151 0:=Q rfl
lemma Ic:M 2 1 4 0 2 2 0 1 0 152 0:=Q rfl
lemma Ie:M 2 1 4 0 0 2 1 1 0 153 0:=Q rfl
lemma If:M 2 1 4 0 2 2 0 1 0 154 0:=Q rfl
lemma pFV:M 2 1 4 0 0 2 1 1 0 155 0:=Q rfl
lemma pFW:M 2 1 4 0 2 2 0 1 0 156 0:=Q rfl
abbrev Ig:=d pFV pFW
lemma Ih:M 2 1 4 0 0 2 1 1 0 157 0:=Q rfl
lemma pFX:M 2 1 4 0 2 2 0 1 0 158 0:=Q rfl
lemma pFY:M 2 1 4 0 0 2 1 1 0 159 0:=Q rfl
lemma Ii:M 2 1 4 0 2 2 0 1 0 160 0:=Q rfl
lemma Ij:M 2 1 4 0 0 2 1 1 0 161 0:=Q rfl
lemma Ik:M 2 1 4 0 2 2 0 1 0 162 0:=Q rfl
lemma Il:M 2 1 4 0 0 2 1 1 0 163 0:=Q rfl
lemma Im:M 2 1 4 0 2 2 0 1 0 164 0:=Q rfl
lemma pFZ:M 2 1 4 0 0 2 1 1 0 165 0:=Q rfl
lemma pF0:M 2 1 4 0 2 2 0 1 0 166 0:=Q rfl
abbrev Io:=d pFZ pF0
lemma Ip:M 2 1 4 0 0 2 1 1 0 167 0:=Q rfl
lemma pF1:M 2 1 4 0 2 2 0 1 0 168 0:=Q rfl
lemma pF2:M 2 1 4 0 0 2 1 1 0 169 0:=Q rfl
lemma pF3:M 2 1 4 0 2 2 0 1 0 170 0:=Q rfl
lemma pF4:M 2 1 4 0 0 2 1 1 0 171 0:=Q rfl
lemma pF5:M 2 1 4 0 2 2 0 1 0 172 0:=Q rfl
lemma pF6:M 2 1 4 0 0 2 1 1 0 173 0:=Q rfl
lemma pF7:M 2 1 4 0 2 2 0 1 0 174 0:=Q rfl
lemma pF8:M 2 1 4 0 0 2 1 1 0 175 0:=Q rfl
lemma pF9:M 2 1 4 0 2 2 0 1 0 176 0:=Q rfl
lemma pGA:M 2 1 4 0 0 2 1 1 0 177 0:=Q rfl
lemma pGB:M 2 1 4 0 2 2 0 1 0 178 0:=Q rfl
lemma pGC:M 2 1 4 0 0 2 1 1 0 179 0:=Q rfl
lemma pGD:M 2 1 4 0 2 2 0 1 0 180 0:=Q rfl
lemma Iq:M 2 1 4 0 2 2 0 1 0 181 0:=Q rfl
lemma Ir:M 2 1 4 0 2 2 0 1 0 182 0:=Q rfl
lemma pGE:M 2 1 4 0 0 2 1 1 0 183 0:=Q rfl
lemma Is:M 2 1 4 0 2 2 0 1 0 184 0:=Q rfl
abbrev It:=my 3 5 2
abbrev jG:=c (mr 3 5) It
abbrev cR:=i aZ aZ
abbrev vG:=mz 2 24 1
abbrev gX:=my 2 24 12
abbrev Iu:=h vG gX
abbrev vH:=h gU Iu
abbrev Iv:=e (a nA nA) (a (a (a jG cR) bJ) vH)
abbrev aT:=h aR aR
abbrev eC:=q aT aK
abbrev aF:=O 0 aK aK
abbrev vI:=a eC aF
abbrev b7:=a aF aF
abbrev cS:=i aI aI
abbrev jH:=r bB cS
abbrev vJ:=my 3 6 6
abbrev fA:=c (mz 3 6 3) vJ
abbrev vK:=a jH fA
abbrev cT:=a aZ aZ
abbrev fB:=a cT cT
abbrev Iw:=a vK fB
abbrev bW:=c (mz 3 11 3) (my 3 11 11)
abbrev bL:=o aI cS
abbrev aN:=a bL bL
abbrev Ix:=a bW aN
abbrev bM:=r bB aZ
abbrev aO:=a cS cS
abbrev Iy:=a bM aO
abbrev vL:=my 3 12 12
abbrev fC:=c (mz 3 12 3) vL
abbrev vM:=a Iy fC
abbrev Iz:=my 2 23 6
abbrev IA:=my 2 11 1
abbrev nC:=h aJ aJ
abbrev jI:=a nC bA
abbrev gY:=a (h Iz Iz) (a (h IA IA) jI)
abbrev IB:=my 6 47 12
lemma qcR:M 2 185 22 9 2042 0 81 1 0 0 0:=J 5 (K 2 (s (s (d (d (f (d (d (f (d G4 (d G5 (j pCR (N dD)))) (j pCS (N (V bH)))) pCT) pCU) (d (f G6 (f G7 (f G8 (f G9 Ha)))) (N (U (h Hb Hb))))) (f (d Hc (d pCV (d pCW pCX))) (N gT))) (f (d (d Hd (d pCY (d He (d pCZ (d Hf Hg))))) (d pC0 (d Hh (d pC1 (d pC2 (d pC3 pC4)))))) (N (V u5)))) (f (f (d (d (f (u (j pC7 (N (V aX))) (N (V (U cM)))) (N (V (U jA)))) (d pC8 (d Hi (d Hj (d u6 (d Hk u7)))))) (d (d Hl (d Hm (d Hn Ho))) (d (d Hp pDB) (d u8 (d Hq (d Hr (d pDC pDD))))))) (N (V (U gU)))) (N (V (g gU gV))))) (f (d (s (d (d pDE (d pDF (d pDG pDH))) (d (j pDI (N aS)) (d pDJ (d pDK (d pDL (d pDM pDN)))))) (d (s (d pDO pDP) (s pDQ (s pDR (f (u (j pDS (N aB)) (N (V (U eA)))) (N (V (U aA))))))) (d (d Hs pDT) (d Ht (d pDU (d pDV pDW)))))) (d (d (d Hu (d pDX (d Hv pDY))) (d (d pDZ pD0) (d Hw (d pD1 (d pD2 (d Hx pD3)))))) (d (d Hy (d Hz (d pD4 HA))) (d (d HB pD7) (d pD8 (d HC (d pD9 (d pEA pEB)))))))) (N (V HG)))) (s (d (s (d (f (f HH HI) (f HK vD)) (N (i HO HO))) (N (b (g m9 (a jE jE)) (c HQ HQ)))) (N (V HS))) (N (V (a (b (t (my 2 23 18) (e (c HT HT) (b vF (a a0 bK)))) (c HU HU)) HS))))) (K 3 (K 2 (f (d (d (d (d (d pEO (d pEP (d pEQ pER))) (d (d pES pET) (d pEU (d pEV (d pEW (d pEX pEY)))))) (d (d pEZ (d pE0 (d pE1 (d pE2 pE3)))) (d (d pE4 pE5) (d pE6 (d pE7 (d pE8 (d pE9 pFA))))))) (d (d (d pFB (d pFC (d pFD pFE))) (d (j pFF (N cQ)) (d HV (d HW (d pFG (d HX pFH)))))) (d (d (d pFI HY) (d HZ (d H0 (d pFJ H1)))) (d (d pFK pFL) (d pFM (d pFN (d H2 pFO))))))) (d (d (d H5 (d (d pFR pFS) (d H6 (d H7 (d H8 (d H9 pFT)))))) (d (d (d Ia pFU) (d Ib (d Ic (d Ie If)))) (d Ig (d Ih (d pFX (d pFY Ii)))))) (d (d (d (d Ij Ik) (d Il (d Im Io))) (d (d Ip pF1) (d pF2 (d pF3 (d pF4 pF5))))) (d (d (d pF6 pF7) (d pF8 (d pF9 (d pGA pGB)))) (d (d pGC pGD) (d Iq (d Ir (d pGE Is)))))))) (N (V (U (ml 2 93 0 47 70 0))))) (N (V (l Iv Iv)))) (N (V (b (m (a (q vI vI) (a vI b7)) (n (a Iw Ix) (e Iw vM))) (a (g gY (h gY gY)) (c IB IB))))))
lemma vN:M 1 4 2 0 2 0 2 1 2 0 0:=P rfl
lemma pGL:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma pGM:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev IC:=d pGL pGM
abbrev ID:=I 1 vN (s (d IC (N (U (V aA)))) (N (U eA)))
abbrev b8:=my 3 6 4
abbrev jJ:=mz 3 6 2
abbrev b9:=my 2 12 6
abbrev vO:=mz 2 12 1
abbrev bX:=h vO vO
abbrev jK:=g b9 bX
abbrev vP:=a eC bX
abbrev IE:=my 2 46 23
abbrev vQ:=mz 2 46 1
abbrev IF:=g IE (h vQ vQ)
abbrev vR:=mz 2 23 1
abbrev IG:=h vR vR
abbrev vS:=h eA aA
abbrev nD:=Z 1 0 1 (V (U aA)) (U vS)
abbrev nE:=a nD a9
abbrev vT:=q nE aK
abbrev vU:=q vT bX
abbrev vV:=my 3 185 39
abbrev nF:=r bB a0
abbrev gZ:=a nF cT
abbrev IH:=a gZ aN
abbrev cA:=r aY bL
abbrev jL:=r aY cA
abbrev dE:=r aY jL
abbrev bN:=o aI aN
abbrev vW:=a dE bN
abbrev aE:=o aI aO
abbrev cU:=a aE aE
abbrev jM:=o aI cU
abbrev eD:=a aN aN
abbrev II:=a jM eD
abbrev cB:=r aY cS
abbrev bO:=a aO aO
abbrev aL:=o aI bO
abbrev IJ:=a cB aL
abbrev dF:=r aY cT
abbrev nG:=a jH dF
abbrev IK:=n (a (a IH vW) II) (n II (n IJ (e nG nG)))
abbrev IL:=my 11 185 100
abbrev bD:=mz 2 11 1
abbrev cC:=a bC nC
abbrev nH:=b cC cC
abbrev eE:=g bD nH
abbrev IM:=my 2 18 18
abbrev IN:=g IM (g (mz 2 18 2) aL)
abbrev vX:=mz 6 18 3
abbrev vY:=o eE (b IN (c vX vX))
abbrev nI:=mr 2 11
abbrev IP:=v nI nI
abbrev IQ:=D 4 nI (k IP IP)
abbrev vZ:=b cC nH
abbrev v0:=i vZ vZ
abbrev g0:=g bD vZ
abbrev v1:=a v0 v0
abbrev IR:=C 11 IL (a (A 11 (a vY vY) (A 11 vY (a (D 10 nI (B 5 IQ IQ)) v0))) (a (a (o g0 (i g0 g0)) v1) (a v1 v1)))
lemma qcS:M 3 185 22 19 2032 0 98 1 2 0 0:=K 11 (K 6 (f (s (d (d (d (d (d ID (N (U (V dD)))) (N (V (U (c b8 jJ))))) (N (V (U jK)))) (N (V (U (g (my 2 23 14) vP))))) (N (V (U IF)))) (N (V (U (e IF (t (my 2 47 27) (e IG vU))))))) (N (V (U (h vV (c vV vV)))))) (N (V (C 6 (my 6 185 100) (m IK IK))))) (N (V IR))
lemma pGR:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma pGS:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
abbrev eF:=my 2 6 4
abbrev IT:=o gW a0
abbrev IU:=t eF IT
abbrev IV:=my 3 23 12
abbrev cD:=mr 2 4
abbrev bY:=h bH aS
abbrev nJ:=g cD bY
abbrev v2:=my 3 4 3
abbrev nK:=c v2 a0
abbrev v3:=mz 4 6 3
abbrev IW:=c v3 (b bA bA)
abbrev a3:=h bH bH
abbrev nL:=Z 2 0 0 (U (V (U aA))) a3
abbrev dG:=q nL aK
abbrev aU:=b bC bC
abbrev cE:=i bC aU
abbrev IX:=mz 6 6 1
abbrev nM:=c IX IX
abbrev IY:=i cE nM
abbrev v4:=my 6 12 4
abbrev IZ:=a IY (c v4 v4)
abbrev nN:=mz 2 8 1
abbrev a4:=h nN nN
abbrev I0:=a aQ a4
abbrev nO:=a I0 aF
abbrev I1:=my 6 23 8
abbrev I2:=h (h vQ IE) gY
abbrev I3:=a (a (b (e dG vT) IZ) (b nO (c I1 I1))) (b I2 I2)
abbrev v5:=my 4 10 3
abbrev I4:=my 2 4 1
abbrev jN:=Z 2 0 0 (V (U bY)) (V (U (h I4 I4)))
abbrev v6:=mz 4 6 1
abbrev fD:=c v6 v6
abbrev cV:=mz 2 13 1
abbrev v7:=h aS aS
abbrev bZ:=a aI v7
abbrev eG:=a nC bZ
abbrev dH:=g cV eG
abbrev I5:=h dH dH
abbrev I6:=a (c v5 (a jN fD)) I5
abbrev fE:=my 2 4 3
abbrev I7:=t fE bM
abbrev nP:=S 1 fE I7
abbrev I8:=h cO cO
abbrev eH:=a cO cO
abbrev g1:=g aJ cR
abbrev I9:=a (c g1 g1) I8
abbrev Ja:=e (h (my 4 46 19) (a I6 I6)) (a (a (a (h nP aU) I8) (h eH eH)) (a I9 I9))
lemma qcT:M 4 185 22 18 2033 0 199 1 2 0 0:=K 11 (K 4 (J 2 (d (f (s (d (d (j vN (d (d pGR pGS) (N (U (V (U a9)))))) (N (V (U cN)))) (N (V (U d9)))) (N (V (U (a (a IU cN) d9))))) (N (V (U (my 4 46 30))))) (N (V (U (c (mz 4 46 3) (b gY gY)))))) (N (V (U (e (C 1 (my 4 46 33) (t (my 2 46 30) (a (a gZ fB) (c (mz 3 23 3) (my 3 23 23))))) (e (g IV (h IV IJ)) (a (a (T nJ (h a0 a0)) (Z 3 0 0 (V (U nK)) (V (U nK)))) (a IW IW)))))))) (N (V (n (C 1 I3 I3) (v Ja Ja))))) (N (V (C 11 IL IR)))
lemma pG0:M 1 6 9 0 36 0 0 1 0 0 3:=P rfl
abbrev v8:=my 6 9 3
abbrev nQ:=g fE a0
abbrev v9:=mz 4 5 1
abbrev jO:=c v9 v9
abbrev eI:=o nQ jO
lemma pG1:M 1 10 10 0 60 0 2 1 0 0 12:=P rfl
abbrev fF:=g aR bI
abbrev fG:=T aR fF
abbrev Jb:=i nP fG
abbrev jP:=my 2 10 10
abbrev nR:=g jP aE
abbrev nS:=g jP nR
abbrev Jc:=my 4 9 1
abbrev Jd:=my 2 5 0
abbrev g2:=a bC (h Jd Jd)
abbrev Je:=h g2 g2
abbrev Jf:=a (c Jc Jc) Je
abbrev nT:=c (mr 5 7) (my 5 7 2)
abbrev Jg:=my 2 6 1
abbrev Jh:=h Jg Jg
abbrev wA:=g Jh eB
abbrev nU:=a wA wA
abbrev eJ:=c (mz 3 7 3) (my 3 7 7)
abbrev nV:=o aI eJ
abbrev wB:=a nV aE
abbrev wC:=b wB wB
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pG7:M 1 5 20 0 60 0 0 1 0 0 22:=P rfl
abbrev b0:=i a0 a0
abbrev wD:=g aJ b0
abbrev jQ:=i wD wD
abbrev wE:=a jQ jQ
abbrev Ji:=my 3 20 4
abbrev wF:=c aB aB
abbrev wG:=o wF aI
abbrev Jj:=S 1 wG jG
abbrev bP:=r aY a0
abbrev fH:=i bP bP
abbrev cW:=mz 3 3 1
abbrev wH:=X 6 0 0 (V cW) cW
abbrev nW:=r aQ wH
abbrev Jk:=i nW nW
abbrev Jl:=a Jk Jk
abbrev Jm:=c (mz 5 11 5) (my 5 11 11)
abbrev dI:=a cE cE
abbrev Jn:=mz 7 10 1
abbrev Jo:=c Jn Jn
abbrev Jp:=my 10 12 3
abbrev Jq:=my 9 46 15
abbrev wI:=mz 2 22 1
abbrev eK:=my 2 22 11
abbrev eL:=h wI eK
abbrev fI:=q eC eC
abbrev wJ:=Y 11 0 0 fI (U eL)
abbrev Jr:=mz 4 5 2
abbrev g3:=c Jr Jr
abbrev Js:=my 4 6 6
abbrev g4:=c Js (mz 4 6 4)
abbrev eM:=T aH (g aH cN)
abbrev jR:=g aJ fA
abbrev g5:=r aY bP
abbrev g6:=b g5 g5
abbrev Jt:=o jR g6
abbrev cX:=g bD cC
abbrev wK:=g bD cX
abbrev jS:=g bD wK
abbrev g7:=r aR cE
abbrev wL:=r aR g7
abbrev fJ:=r aR wL
abbrev jT:=o bC fJ
abbrev Ju:=c (mz 5 12 5) (my 5 12 12)
abbrev Jv:=a jT Ju
abbrev Jw:=mz 7 10 2
abbrev Jx:=my 10 12 4
abbrev Jy:=a (i nR (c Jw Jw)) (c Jx Jx)
abbrev Jz:=b (b (e jS (g m9 bJ)) Jv) Jy
abbrev JA:=e bW nG
abbrev jU:=a bW fB
abbrev JB:=my 6 23 7
abbrev JC:=my 6 47 15
abbrev JD:=a eE nU
abbrev nX:=my 2 12 9
abbrev JE:=a (a JD JD) (a (a eE (g nX eH)) (g gU (a eH eH)))
abbrev dJ:=h vO b9
abbrev jV:=O 0 dJ dJ
abbrev JF:=a eL jV
abbrev JG:=my 2 47 32
abbrev nY:=O 0 cP cP
abbrev aV:=mz 2 7 1
abbrev b1:=h aV aV
abbrev jW:=a nY b1
abbrev g8:=a jW aF
abbrev JH:=a cX bJ
abbrev g9:=a bV bV
abbrev JI:=e (a (a wH g9) bJ) (v (my 2 24 16) (q vF dJ))
abbrev JJ:=e (a JH JH) JI
abbrev JK:=a jS Jl
abbrev cY:=h bD bD
abbrev jX:=a cY aF
abbrev JL:=e (a JK JK) (l (a jX b7) JI)
lemma qcU:M 2 185 39 15 3585 0 98 1 0 0 3:=J 8 (J 3 (K 2 (s (s (f (d (j pG0 (N v8)) (N eI)) (j pG1 (N (V (mz 10 10 4))))) (N (b (a Jb nS) (b Jf Jf)))) (N (V (i (b (a nT nU) wC) (b wC wC))))) (s (s (d (j pG7 (N (my 5 20 8))) (N wE)) (N (b (b (c (mr 3 20) (my 3 20 7)) (c Ji Ji)) wE))) (N (V (b (b (a (a Jj fH) Jl) (a Jm dI)) (a (i nR Jo) (c Jp Jp))))))) (N (V (k (l (c Jq Jq) (e (g eL (b wJ wJ)) (a (b (a (r cD g3) g4) (o gT eM)) (i Jt Jt)))) (e Jz Jz))))) (N (V (B 5 (b (b (n (a JA jU) (e JA vM)) (a (a IZ (c JB JB)) (c JC JC))) (b JE JE)) (k (k (e (h JF JF) (t JG (t JG (e g8 (a m9 aF))))) (l JJ JJ)) (l JL JL)))))
abbrev JM:=my 2 92 29
abbrev JN:=my 2 23 7
abbrev JO:=my 2 11 2
abbrev wM:=a (h JO JO) jI
abbrev JP:=my 2 47 15
abbrev wN:=a (h JM JM) (a (a (h JN JN) wM) (h JP JP))
abbrev wO:=h wN wN
abbrev JQ:=h cM jA
abbrev nZ:=q JQ aK
abbrev wP:=e dG nZ
abbrev n0:=a aT b6
abbrev dK:=a n0 aF
abbrev wQ:=a dK dK
abbrev wR:=e dK (a vT aF)
abbrev wS:=e bW Iy
abbrev wT:=a wS jU
abbrev wU:=m (e (a (a wP g8) wQ) (e (a g8 g8) wR)) (n (a wT (a jU jU)) (e wT (e jU vM)))
abbrev JR:=my 10 23 7
abbrev JS:=my 10 46 14
abbrev JT:=my 10 93 29
lemma qcV:Aug 2 185 39 15 3585 0 100:=(V (B 10 (B 5 (b wO wO) (B 5 wO (D 5 wN wU))) (B 10 (a (a (a Jy (c JR JR)) (c JS JS)) (c JT JT)) (B 5 wU wU))))
abbrev JU:=my 9 185 27
abbrev JV:=W cY nZ
abbrev JW:=a JV jX
abbrev n1:=a JW (a nO nO)
abbrev JX:=e n1 (e (a jX jX) (e nO vU))
abbrev JY:=D 4 (my 2 185 158) (E 2 JX JX)
abbrev JZ:=v n1 n1
abbrev J0:=a vK aN
abbrev hA:=c (mz 3 5 3) (my 3 5 5)
abbrev n2:=a hA bL
abbrev J1:=a n2 aN
abbrev n3:=r bB cB
abbrev J2:=a n3 fA
abbrev jY:=c (mz 5 7 5) (my 5 7 7)
abbrev n4:=i bI bI
abbrev J3:=a n4 n4
abbrev J4:=A 5 (m JZ (z n1 JZ)) (b (x (e JW (e jX vU)) (n (a J0 J1) (e J0 (a J2 aN)))) (a (a (a jT jT) (a dI (a cE (c (mz 5 6 5) (my 5 6 6))))) (a (a (o aU jY) dI) (a J3 J3))))
lemma qcW:Aug 2 185 39 28 3572 0 26:=(V (B 20 (B 8 (c JU JU) (w JY JY)) (B 10 J4 J4)))
lemma pHO:M 2 2 1 0 0 0 1 0 0 0 0:=R rfl
lemma pHP:M 2 2 1 0 0 0 1 0 0 0 1:=R rfl
abbrev J5:=f pHO pHP
abbrev J6:=my 2 3 1
abbrev J7:=d J5 (N (V (h J6 J6)))
abbrev J8:=my 2 12 3
abbrev wV:=h J8 J8
abbrev J9:=my 5 6 3
abbrev Ka:=c J9 J9
abbrev Kb:=mz 6 6 6
abbrev Kc:=my 8 23 7
abbrev Kd:=c Kc Kc
abbrev wW:=h eC eC
abbrev wX:=my 4 23 7
abbrev Ke:=b (e wW (a (i nJ bV) g4)) (c wX wX)
abbrev Kf:=l Ke Ke
abbrev Kg:=my 7 23 7
abbrev hB:=my 3 9 6
abbrev n5:=mz 3 9 2
abbrev Kh:=c hB n5
abbrev Ki:=my 8 9 3
abbrev Kj:=i Kh (c Ki Ki)
abbrev hC:=g aJ aK
abbrev wY:=o hC g6
abbrev Kk:=i wY wY
abbrev Kl:=F 2 (b (c Kg Kg) (a Kj Kk)) Kf
abbrev wZ:=a jO b0
abbrev w0:=my 3 4 1
abbrev Km:=c w0 w0
abbrev Kn:=i bM Km
abbrev Ko:=my 2 11 3
abbrev Kp:=a (h Ko Ko) jI
abbrev Kq:=h Kp Kp
abbrev Kr:=b (b (e wZ (a Kn b0)) (b g8 g8)) (b Kq Kq)
abbrev n6:=r aY aE
abbrev Ks:=a n6 fC
abbrev hD:=i cB cB
abbrev jZ:=a dG aF
abbrev w1:=b jZ jZ
abbrev Kt:=h wM wM
abbrev Ku:=b Kt Kt
abbrev w2:=mz 2 10 1
abbrev fK:=my 2 10 5
abbrev a1:=h w2 fK
abbrev a5:=q aT aT
abbrev dL:=Y 5 0 0 a5 (U a1)
abbrev eN:=g a1 (g a1 dL)
abbrev Kv:=v eF nB
abbrev w3:=i aQ aQ
abbrev n7:=i w3 w3
abbrev Kw:=my 8 22 6
abbrev Kx:=b wZ wZ
abbrev Ky:=i Kx Kx
abbrev w4:=mr 2 12
abbrev j0:=g aX bL
abbrev hE:=g aX j0
abbrev Kz:=my 6 7 2
abbrev KA:=c Kz Kz
abbrev dM:=Z 2 0 0 (U (V (U aA))) (V (U aA))
abbrev KB:=Z 1 0 0 (U (V dM)) a1
abbrev w5:=h KB KB
abbrev w6:=b w5 w5
abbrev n8:=i w6 w6
abbrev KC:=a (i (g (h w4 b9) (o hE KA)) w6) n8
abbrev KD:=F 2 (i (b (e eN (i (i (t eF Kv) n7) eM)) (c Kw Kw)) (i Ky Ky)) (l KC KC)
abbrev KE:=F 3 KD KD
abbrev w7:=my 2 23 16
abbrev n9:=my 2 5 3
abbrev KF:=mz 5 8 2
abbrev KG:=c KF KF
abbrev oA:=c (my 4 12 12) (mz 4 12 4)
abbrev KH:=b (t w7 wP) (a (o (g n9 nL) KG) (g b9 oA))
abbrev KI:=b KH Kd
abbrev KJ:=p KI KI
abbrev KK:=b dK dK
abbrev KL:=my 16 23 7
abbrev dN:=r eA aQ
abbrev KM:=v fE dN
abbrev fL:=my 4 12 6
abbrev w8:=mz 4 12 2
abbrev oB:=c fL w8
abbrev KN:=e (c (my 4 46 23) (mz 4 46 2)) (e (g w7 (g w7 dK)) (a (a (i KM a0) b0) oB))
abbrev KO:=l KN KN
abbrev w9:=g cD v7
abbrev KP:=n (a (e wW (a (i w9 bV) g4)) w1) (l wR wR)
abbrev KQ:=my 2 93 66
abbrev KR:=a wQ (a dK b7)
abbrev KS:=my 8 93 27
abbrev xA:=b (b KP (g KQ (g KQ KR))) (c KS KS)
abbrev KT:=B 6 (m (k KO KO) xA) (m xA xA)
abbrev KU:=my 16 185 54
abbrev xB:=e wQ (e jZ (a nZ aF))
abbrev KV:=z (my 2 185 131) (e (a (a wP dK) (a jZ jZ)) xB)
abbrev KW:=a (e eC nZ) dK
abbrev KX:=mz 2 10 2
abbrev xC:=g jP (g KX aE)
abbrev xD:=a (r aR xC) Ju
abbrev KY:=B 14 (c KU KU) (B 10 (k KV KV) (A 5 (b (m (e KW KW) (e (e wS wS) wT)) (a (a xD xD) (a xD Jv))) (m (l xB xB) (m KR KP))))
abbrev KZ:=B 14 KY KY
lemma qcX:M 2 185 256 108 23543 0 0 0 0 0 0:=K 56 (J 26 (K 13 (J 6 (K 3 (J 2 (K 2 (f (f (d (d J7 (N (V (U bA)))) (N (V (U wV)))) (N (V (a (o Ka (X 0 0 0 Kb (V Kb))) (a g6 g6))))) (N (V Kd))) (N (V Kf))) (N Kl)) (N (V (p (p Kr Kr) (i (b (l Ks (a (o Jj hD) nU)) (b w1 w1)) (b Ku Ku)))))) (N KE)) (N (V (F 6 (F 3 (F 2 KJ KJ) (p Kl (i (b KH (b KK KK)) (c KL KL)))) KE)))) (N (F 13 KT KT))) (N (V (B 28 KZ KZ)))
lemma pHV:M 1 4 3 0 4 0 0 1 0 2 0:=P rfl
abbrev K0:=mz 3 4 2
lemma pHW:M 1 6 3 0 12 0 0 1 0 0 3:=P rfl
abbrev K1:=f (d G4 (d G5 (j pHV (N (V K0))))) (j pHW (N (V jF)))
lemma pHX:M 1 4 6 0 12 0 0 1 0 0 6:=P rfl
lemma pHY:M 1 4 12 0 24 0 0 1 0 0 12:=P rfl
lemma pHZ:M 1 4 12 0 24 0 0 1 0 0 24:=P rfl
lemma pH0:M 1 4 6 0 12 0 0 1 0 0 36:=P rfl
lemma pH1:M 1 6 6 0 24 0 0 1 0 0 42:=P rfl
abbrev K2:=mz 6 6 2
lemma pH2:M 2 1 4 0 0 2 1 1 0 7 0:=Q rfl
lemma pH3:M 2 1 4 0 2 2 0 1 0 8 0:=Q rfl
lemma pH4:M 2 1 4 0 0 2 1 1 0 9 0:=Q rfl
lemma pH5:M 2 1 4 0 2 2 0 1 0 11 0:=Q rfl
lemma pH6:M 1 2 2 0 0 0 0 1 0 12 0:=P rfl
abbrev K3:=my 2 8 3
abbrev xE:=i cN cN
abbrev oC:=b d9 d9
abbrev xF:=b gV gV
lemma pH7:M 1 3 3 0 3 0 0 1 0 14 0:=P rfl
abbrev aC:=mz 3 3 2
lemma pH8:M 1 2 4 0 4 0 0 1 0 17 0:=P rfl
lemma pH9:M 1 3 3 0 3 0 0 1 0 19 0:=P rfl
abbrev K4:=j pH9 (N aC)
lemma pIA:M 1 8 4 0 16 0 0 1 0 22 0:=P rfl
abbrev xG:=my 4 8 4
abbrev cZ:=mr 2 8
abbrev xH:=h cZ nN
abbrev hF:=q xH a4
abbrev K5:=c (my 6 8 8) (mz 6 8 6)
abbrev xI:=b cA cA
abbrev K6:=a K5 (r aJ xI)
abbrev K7:=b g9 g9
abbrev K8:=my 5 6 1
abbrev K9:=a K7 (i eB (c K8 K8))
abbrev oD:=h cD bH
abbrev hG:=q oD a3
abbrev La:=my 3 4 0
abbrev Lb:=c La La
abbrev xJ:=o Lb aU
abbrev oE:=r fE fF
abbrev Lc:=a oE fD
abbrev xK:=b Lc Lc
abbrev j1:=c (mz 6 8 3) (my 6 8 4)
abbrev Ld:=a eM j1
abbrev Le:=b Ld Ld
lemma pIF:M 2 1 4 0 2 2 0 1 0 32 0:=Q rfl
lemma Lf:M 2 1 4 0 0 2 1 1 0 40 0:=Q rfl
abbrev Lg:=d Hq Hr
abbrev fM:=q cP aT
abbrev oF:=T bA cO
lemma pIG:M 1 3 3 0 3 0 0 1 0 44 0:=P rfl
lemma pIH:M 1 2 4 0 4 0 0 1 0 47 0:=P rfl
lemma pII:M 1 3 3 0 3 0 0 1 0 49 0:=P rfl
abbrev Lh:=j pII (N aC)
lemma pIJ:M 1 8 4 0 16 0 0 1 0 52 0:=P rfl
abbrev c0:=my 2 16 8
abbrev Li:=h (mr 2 16) c0
abbrev Lj:=q b1 b1
abbrev xL:=mz 2 14 1
abbrev oG:=h xL (my 2 14 7)
abbrev Lk:=Y 7 0 0 Lj (U oG)
abbrev oH:=Z 2 0 0 (U (V (U aA))) a9
abbrev oI:=h cD aS
abbrev xM:=r aB aI
abbrev Ll:=Z 2 1 0 (V (U oI)) (V (U xM))
abbrev Lm:=S 1 oH Ll
abbrev oJ:=i oE oE
abbrev Ln:=my 6 30 7
abbrev Lo:=b (e (b Lj Lk) (a (i Lm oE) oJ)) (c Ln Ln)
abbrev Lp:=my 7 12 3
abbrev xN:=c Lp Lp
abbrev xO:=i b6 (b b6 cN)
abbrev Lq:=i xO xO
abbrev Lr:=i xN Lq
abbrev pIM:=J 3 (J 2 (s (f (f (f K1 (d (j pHX (N gS)) (N (U bA)))) (d (j pHY (N fL)) (N (U wV)))) (f (d (j pHZ (N fL)) (N (U wV))) (f (d (j pH0 (N gS)) (N (U bA))) (j pH1 (N (V K2)))))) (f (f (f (f (s (d Hc (d pH2 pH3)) (s pH4 (s Hd (s pH5 (f (u (j pH6 (N aB)) (N (V (U eA)))) (N (V (U aA)))))))) (N (V (U (h K3 K3))))) (N (V xE))) (N oC)) (N xF))) (u (f (f (u (d (d (f (j pH7 (N aC)) (N (V (U dD)))) (d (j pH8 (N bH)) (f K4 (N (V (U dD)))))) (j pIA (N (V xG)))) (N (V hF))) (N (V K6))) (N (V (b K9 K9)))) (N (i (i (i (b hG xJ) eM) xK) Le)))) (u (u (s (f (f (d (d Hj (d u6 (d pIF (d u7 (d Hl (d Hm Hn)))))) (d Ho (d Hp (d Lf (d u8 Lg))))) (N (V (U (q fM b1))))) (N (V (a oF j1)))) (f (u (d (d (f (j pIG (N aC)) (N (V (U dD)))) (d (j pIH (N bH)) (f Lh (N (V (U dD)))))) (j pIJ (N (V xG)))) (N (V (U Li)))) (N (V K6)))) (N (V Lo))) (N (V (b Lo (a Lr Lr)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pIN:M 1 30 4 0 60 0 0 1 0 60 0:=P rfl
abbrev Ls:=my 4 30 15
abbrev Lt:=my 2 15 5
abbrev oK:=h Lt Lt
abbrev Lu:=my 2 6 0
abbrev xP:=h Lu Lu
abbrev cF:=a aI xP
abbrev c1:=a Jh cF
abbrev dO:=a oK c1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pIO:M 1 30 5 0 90 0 0 1 0 90 0:=P rfl
abbrev Lv:=my 2 30 6
abbrev Lw:=a dN a3
abbrev Lx:=W b1 Lw
abbrev aG:=q fM a4
abbrev bE:=q aG aG
abbrev Ly:=a (a Lx aG) bE
abbrev oL:=mr 2 7
abbrev Lz:=a (g oL b1) aO
abbrev dP:=o aI hA
abbrev a2:=a dP aO
abbrev LA:=a Lz a2
abbrev xQ:=my 2 15 12
abbrev j2:=Z 2 0 0 (U (V (U aA))) aK
abbrev hH:=q j2 a4
abbrev j3:=h xQ hH
abbrev oM:=a j3 j3
abbrev j4:=my 2 30 15
abbrev fN:=h (mz 2 30 1) j4
abbrev oN:=Y 15 0 0 bE (U fN)
abbrev oO:=T bB aI
abbrev oP:=mz 3 9 1
abbrev j5:=my 3 9 3
abbrev b2:=c oP j5
abbrev LB:=c (mz 3 18 1) (my 3 18 6)
abbrev j6:=my 5 15 6
abbrev LC:=g xQ (c j6 (mz 5 15 2))
abbrev LD:=c Ls (mz 4 30 2)
abbrev LF:=h fN dO
abbrev eO:=g fN LF
abbrev oQ:=b LD (g fN eO)
abbrev LG:=a (b (b (a (o oO b2) LB) oM) (a LC LC)) oQ
lemma pIW:M 2 1 4 0 0 2 1 1 0 120 0:=Q rfl
lemma pIX:M 2 1 4 0 0 2 1 1 0 123 0:=Q rfl
lemma pIY:M 2 1 4 0 0 2 1 1 0 125 0:=Q rfl
lemma pIZ:M 2 1 4 0 2 2 0 1 0 126 0:=Q rfl
lemma pI0:M 2 1 4 0 2 2 0 1 0 130 0:=Q rfl
lemma pI1:M 2 1 4 0 2 2 0 1 0 132 0:=Q rfl
lemma pI2:M 1 2 2 0 0 0 0 1 0 133 0:=P rfl
lemma pI3:M 1 2 4 0 0 2 0 1 0 135 0:=P rfl
lemma LH:M 2 1 4 0 0 2 1 1 0 137 0:=Q rfl
lemma LI:M 2 1 4 0 2 2 0 1 0 142 0:=Q rfl
lemma LJ:M 2 1 4 0 0 2 1 1 0 143 0:=Q rfl
lemma pI4:M 2 1 4 0 2 2 0 1 0 144 0:=Q rfl
lemma pI5:M 2 1 4 0 2 2 0 1 0 145 0:=Q rfl
lemma pI6:M 2 1 4 0 0 2 1 1 0 146 0:=Q rfl
lemma pI7:M 2 1 4 0 2 2 0 1 0 147 0:=Q rfl
lemma LK:M 2 1 4 0 0 2 1 1 0 148 0:=Q rfl
lemma pI8:M 2 1 4 0 2 2 0 1 0 149 0:=Q rfl
abbrev bQ:=a a9 b6
abbrev eP:=a aK bQ
lemma pI9:M 1 2 4 0 4 0 0 1 0 150 0:=P rfl
lemma pJA:M 2 1 4 0 0 2 1 1 0 152 0:=Q rfl
lemma pJB:M 2 1 4 0 0 2 1 1 0 158 0:=Q rfl
lemma pJC:M 2 1 4 0 2 2 0 1 0 159 0:=Q rfl
abbrev hI:=q a9 a3
abbrev j7:=O 0 a3 a3
abbrev LL:=a hI j7
lemma pJD:M 2 1 4 0 0 2 1 1 0 168 0:=Q rfl
lemma pJE:M 2 1 4 0 2 2 0 1 0 169 0:=Q rfl
lemma pJF:M 2 1 4 0 0 2 1 1 0 170 0:=Q rfl
lemma pJG:M 2 1 4 0 2 2 0 1 0 171 0:=Q rfl
lemma pJH:M 1 8 4 0 16 0 0 1 0 172 0:=P rfl
abbrev j8:=mz 4 8 2
abbrev xR:=a b1 j7
lemma pJI:M 2 1 4 0 0 2 1 1 0 180 0:=Q rfl
lemma pJJ:M 2 1 4 0 2 2 0 1 0 183 0:=Q rfl
lemma pJK:M 2 1 4 0 0 2 1 1 0 185 0:=Q rfl
lemma pJL:M 2 1 4 0 2 2 0 1 0 186 0:=Q rfl
lemma pJM:M 2 1 4 0 2 2 0 1 0 187 0:=Q rfl
lemma pJN:M 2 1 4 0 0 2 1 1 0 188 0:=Q rfl
lemma pJO:M 2 1 4 0 2 2 0 1 0 189 0:=Q rfl
lemma pJP:M 2 1 4 0 2 2 0 1 0 190 0:=Q rfl
lemma pJQ:M 2 1 4 0 0 2 1 1 0 191 0:=Q rfl
lemma pJR:M 2 1 4 0 2 2 0 1 0 192 0:=Q rfl
lemma pJS:M 2 1 4 0 0 2 1 1 0 193 0:=Q rfl
lemma pJT:M 2 1 4 0 2 2 0 1 0 194 0:=Q rfl
lemma pJU:M 2 1 4 0 0 2 1 1 0 195 0:=Q rfl
lemma pJV:M 2 1 4 0 2 2 0 1 0 196 0:=Q rfl
lemma pJW:M 2 1 4 0 2 2 0 1 0 197 0:=Q rfl
lemma pJX:M 2 1 4 0 2 2 0 1 0 198 0:=Q rfl
lemma pJY:M 2 1 4 0 2 2 0 1 0 199 0:=Q rfl
lemma pJZ:M 2 1 4 0 0 2 1 1 0 200 0:=Q rfl
lemma pJ0:M 2 1 4 0 2 2 0 1 0 201 0:=Q rfl
lemma pJ1:M 1 8 4 0 0 2 0 1 0 202 0:=P rfl
abbrev LM:=my 4 8 8
lemma pJ2:M 2 1 4 0 0 2 1 1 0 210 0:=Q rfl
lemma pJ3:M 2 1 4 0 2 2 0 1 0 211 0:=Q rfl
lemma pJ4:M 2 1 4 0 2 2 0 1 0 212 0:=Q rfl
lemma pJ5:M 2 1 4 0 2 2 0 1 0 213 0:=Q rfl
lemma pJ6:M 2 1 4 0 2 2 0 1 0 214 0:=Q rfl
lemma pJ7:M 2 1 4 0 0 2 1 1 0 215 0:=Q rfl
lemma pJ8:M 2 1 4 0 2 2 0 1 0 216 0:=Q rfl
lemma pJ9:M 2 1 4 0 0 2 1 1 0 217 0:=Q rfl
lemma pKA:M 2 1 4 0 0 2 1 1 0 218 0:=Q rfl
lemma pKB:M 2 1 4 0 2 2 0 1 0 219 0:=Q rfl
lemma pKC:M 2 1 4 0 0 2 1 1 0 220 0:=Q rfl
lemma pKD:M 2 1 4 0 0 2 1 1 0 221 0:=Q rfl
lemma pKE:M 2 1 4 0 2 2 0 1 0 222 0:=Q rfl
lemma pKF:M 2 1 4 0 0 2 1 1 0 223 0:=Q rfl
lemma pKG:M 2 1 4 0 2 2 0 1 0 224 0:=Q rfl
lemma pKH:M 2 1 4 0 0 2 1 1 0 225 0:=Q rfl
lemma pKI:M 2 1 4 0 0 2 1 1 0 226 0:=Q rfl
lemma pKJ:M 2 1 4 0 2 2 0 1 0 227 0:=Q rfl
lemma pKK:M 2 1 4 0 2 2 0 1 0 228 0:=Q rfl
lemma pKL:M 2 1 4 0 0 2 1 1 0 229 0:=Q rfl
lemma pKM:M 2 1 4 0 2 2 0 1 0 230 0:=Q rfl
lemma pKN:M 2 1 4 0 0 2 1 1 0 231 0:=Q rfl
lemma pKO:M 2 1 4 0 2 2 0 1 0 232 0:=Q rfl
lemma pKP:M 2 1 4 0 0 2 1 1 0 233 0:=Q rfl
lemma pKQ:M 2 1 4 0 0 2 1 1 0 234 0:=Q rfl
lemma pKR:M 2 1 4 0 2 2 0 1 0 235 0:=Q rfl
lemma pKS:M 2 1 4 0 2 2 0 1 0 236 0:=Q rfl
lemma pKT:M 2 1 4 0 0 2 1 1 0 237 0:=Q rfl
lemma pKU:M 2 1 4 0 2 2 0 1 0 238 0:=Q rfl
lemma pKV:M 2 1 4 0 0 2 1 1 0 239 0:=Q rfl
lemma pKW:M 2 1 4 0 2 2 0 1 0 240 0:=Q rfl
abbrev hJ:=q dN a3
abbrev j9:=W b1 hJ
abbrev oR:=q Lw a4
abbrev oS:=W aG oR
abbrev LN:=a bE bE
abbrev LO:=e bE (e aG hF)
abbrev LP:=e (g (my 2 60 45) LN) (v (my 2 61 47) LO)
abbrev LQ:=a eO eO
abbrev oT:=c (my 6 15 5) (mz 6 15 2)
abbrev oU:=h fE bY
abbrev oV:=i oU oU
abbrev oW:=i oV oV
abbrev LR:=a oW oW
abbrev kA:=a eJ aO
abbrev cG:=a a2 a2
abbrev hK:=c (mz 3 15 3) (my 3 15 15)
abbrev oX:=a oO bP
abbrev LS:=a oX aO
abbrev LU:=my 3 121 29
abbrev pK4:=K 2 (K 2 (J 2 (d (f (d (s (d pIW (d HV (d HW (d pIX (d HX (d pIY pIZ)))))) (s (d HY (d HZ H0)) (s pI0 (s H1 (s pI1 (f (u (j pI2 (N aB)) (N (V (U eA)))) (N (V (U aA))))))))) (d (d (j pI3 (N cQ)) (d LH H5)) (d (d LI (d LJ pI4)) (d pI5 (d pI6 (d pI7 (d LK pI8))))))) (N (V (q aG eP)))) (d (f (d (d (j pI9 (N aS)) (d pJA (d Ie (d If Ig)))) (d (d Ih (d pJB pJC)) (d Ii (d Ij (d Ik (d Il Im)))))) (N (V (U LL)))) (f (d (d Io (d Ip (d pJD (d pJE (d pJF pJG))))) (j pJH (N (V j8)))) (N (V (U xR)))))) (K 2 (d (d (d (d (d pJI Iq) (d Ir (d pJJ (d Is (d pJK pJL))))) (d (d pJM (d pJN pJO)) (d pJP (d pJQ (d pJR (d pJS pJT)))))) (d (d (d pJU pJV) (d pJW (d pJX (d pJY (d pJZ pJ0))))) (j pJ1 (N (V LM))))) (d (d (d (d pJ2 pJ3) (d pJ4 (d pJ5 (d pJ6 (d pJ7 pJ8))))) (d (d pJ9 (d pKA pKB)) (d pKC (d pKD (d pKE (d pKF pKG)))))) (d (d (d pKH (d pKI pKJ)) (d pKK (d pKL (d pKM (d pKN pKO))))) (d (d pKP (d pKQ pKR)) (d pKS (d pKT (d pKU (d pKV pKW)))))))) (N (V (U (e (q j9 aG) oS)))))) (N (V (l LP LP)))) (N (V (k (a LQ (a eO (a oT LR))) (b (e (a (a (e eJ (a (i (h bB (ml 2 3 0 3 2 0)) aI) a0)) a2) (a kA kA)) (e cG (e hK LS))) (c LU LU)))))
abbrev xS:=e LN LO
abbrev LV:=my 6 121 29
abbrev xT:=my 4 16 4
abbrev LW:=e LQ (e eO (e oT (g hF (c xT xT))))
lemma qcY:M 2 241 48 23 5773 0 91 1 0 0 0:=J 12 (J 5 pIM (K 2 (u (K 2 (d (f (j pIN (N (V Ls))) (N (V (U dO)))) (f (j pIO (N (V (my 5 30 12)))) (N (V (U (my 2 30 24)))))) (N (V (z (a dO (h Lv Lv)) (v Ly Ly))))) (N (V (a (b (b LA oM) (b oM oM)) (b oN (b oN oN)))))) (N (V (l LG LG))))) (K 5 pK4 (N (V (k (b (z xS (v xS xS)) (c LV LV)) (l LW LW)))))
lemma pK5:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma pK6:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
abbrev LX:=my 2 8 0
abbrev LY:=h LX LX
abbrev LZ:=my 2 60 12
abbrev L0:=my 2 121 26
abbrev L1:=h nX dJ
abbrev L2:=a L1 LB
abbrev L3:=a L2 L2
abbrev bF:=mz 2 15 1
abbrev dQ:=my 2 8 4
abbrev L4:=h dQ dQ
abbrev bR:=a bZ L4
abbrev bS:=g bF bR
abbrev xU:=e (a L3 L3) (e (c (mz 3 60 1) (my 3 60 20)) (e (c (mz 3 30 1) (my 3 30 10)) (e bS (a (L 1 aQ jG) b2))))
abbrev L5:=o gW bP
abbrev xV:=a L5 aO
abbrev kB:=o gW bL
abbrev L6:=e eJ kB
abbrev oY:=a L6 a2
abbrev xW:=e a2 (a oX bK)
abbrev L7:=e cG xW
abbrev xX:=n (a (a (a xV hK) cG) (a cG cG)) (e (a oY cG) L7)
abbrev L8:=a hH hH
abbrev oZ:=a L8 L8
abbrev L9:=e aG oR
abbrev Ma:=e (a (a (a j9 aG) bE) oZ) (e oZ (e bE L9))
abbrev Mb:=m xX xX
abbrev Mc:=l xU xU
abbrev Md:=k Mc Mc
lemma qcZ:M 2 241 48 28 5768 0 73 1 2 0 0:=K 8 (K 12 (K 7 (u (d (d (d (d (d (d (j pK5 pK6) (N (V bC))) (N (V (U LY)))) (N (V (U c1)))) (N (V (U dO)))) (N (V (U (h LZ LZ))))) (N (V (U (h L0 L0))))) (N (V xU))) (N (V (w xX (E 2 Ma Ma))))) (N (V (B 6 Mb Mb)))) (N (V (w Md Md)))
abbrev kC:=c cW cW
abbrev o0:=g dQ a4
abbrev Me:=my 3 30 20
abbrev o1:=mz 3 30 2
abbrev fO:=a aG aG
abbrev Mf:=a (a (W b1 xH) aG) fO
abbrev hL:=a cR b2
abbrev o2:=a hL hL
abbrev Mg:=a o2 o2
abbrev xY:=b Mg Mg
abbrev kD:=mz 3 7 2
abbrev c2:=g aV bZ
abbrev Mh:=h kD c2
abbrev kE:=mz 3 15 2
abbrev kF:=h kE bS
abbrev xZ:=b kF kF
abbrev x0:=mz 6 7 3
abbrev x1:=c x0 x0
abbrev Mi:=i jR jR
abbrev Mj:=a x1 Mi
abbrev x2:=my 6 60 23
abbrev o3:=g aV c2
abbrev o4:=g aV o3
abbrev o5:=b c2 c2
abbrev Mk:=T aV o5
abbrev Ml:=o o4 Mk
abbrev o6:=b eH eH
abbrev Mm:=i Ml o6
abbrev Mn:=a Mm Mm
abbrev o7:=q hJ a4
abbrev x3:=e oZ (e bE (e aG o7))
abbrev Mo:=my 6 121 36
abbrev Mp:=b (k x3 (l x3 x3)) (c Mo Mo)
abbrev eQ:=mz 3 3 3
abbrev Mq:=X 0 0 0 (V eQ) eQ
abbrev fP:=c eQ Mq
abbrev kG:=Z 6 0 0 (U (V (U cW))) fP
abbrev bT:=mz 2 9 1
abbrev eR:=a v7 bC
abbrev dR:=g bT eR
abbrev Mr:=h dR (c hB hB)
abbrev x4:=h bA bA
abbrev Ms:=a (a (Z 1 0 0 (V (U kG)) (V (U kG))) Mr) (a (c v6 x4) Mr)
abbrev Mt:=a Ms Ms
abbrev c3:=my 3 15 10
abbrev Mu:=h bS (c c3 c3)
abbrev x5:=a Mu Mu
abbrev kH:=mz 3 15 1
abbrev hM:=my 3 15 5
abbrev Mv:=c hM hM
abbrev hN:=h hM Mv
abbrev Mw:=mr 3 8
abbrev o8:=my 3 8 3
abbrev kI:=c o8 o8
abbrev o9:=mz 4 4 1
abbrev fQ:=c o9 o9
abbrev pA:=X 12 0 0 (V o9) fQ
abbrev x6:=e (a Mt Mt) (e (a x5 x5) (e x5 (e (g kH hN) (a (g Mw (h o8 kI)) (i pA pA)))))
abbrev Mx:=k x6 (l x6 x6)
lemma qc0:M 3 241 48 18 5778 0 253 1 2 0 0:=K 6 (J 6 (J 3 (f (f (K 2 (d (d (d (d ID (N (V (U kC)))) (N (V (U o0)))) (N (V (U j3)))) (N (V (U (c Me o1))))) (N (V (C 2 (my 4 60 41) (v Mf Mf))))) (N (V (c (my 6 60 28) xY)))) (N (V (c (my 12 60 28) (b xY xY))))) (N (V (b (b (a (a (y (b Mh Mh) (C 3 (my 6 8 7) (i (x aJ (z cM (v cM cM))) g4))) xZ) (c (my 6 30 21) (a Mj Mj))) (c x2 (c x2 x2))) (c (my 12 60 33) (a Mn Mn)))))) (N (V (C 6 (my 24 121 66) (m Mp Mp))))) (N (V (m Mx Mx)))
lemma pLI:M 3 3 1 0 0 1 4 1 0 0 3:=R rfl
lemma pLJ:M 3 3 1 0 0 1 4 1 0 0 4:=R rfl
lemma pLK:M 3 3 1 0 1 0 4 1 0 0 5:=R rfl
lemma pLL:M 3 3 1 0 0 1 4 1 0 0 6:=R rfl
lemma pLM:M 3 3 1 0 1 0 4 1 0 0 7:=R rfl
lemma pLN:M 3 3 1 0 0 1 4 1 0 0 8:=R rfl
lemma pLO:M 3 3 1 0 0 1 4 1 0 0 9:=R rfl
lemma pLP:M 3 3 1 0 0 1 4 1 0 0 10:=R rfl
lemma pLQ:M 3 3 1 0 0 1 4 1 0 0 11:=R rfl
lemma pLR:M 3 3 1 0 1 0 4 1 0 0 12:=R rfl
lemma pLS:M 3 3 1 0 0 1 4 1 0 0 13:=R rfl
lemma pLT:M 3 3 1 0 0 1 4 1 0 0 14:=R rfl
lemma pLU:M 3 3 1 0 1 0 4 1 0 0 15:=R rfl
lemma pLV:M 3 3 1 0 0 1 4 1 0 0 16:=R rfl
lemma pLW:M 3 3 1 0 1 0 4 1 0 0 17:=R rfl
lemma pLX:M 3 3 1 0 0 1 4 1 0 0 18:=R rfl
lemma pLY:M 3 3 1 0 1 0 4 1 0 0 19:=R rfl
lemma pLZ:M 3 3 1 0 0 1 4 1 0 0 20:=R rfl
lemma pL0:M 3 3 1 0 0 1 4 1 0 0 21:=R rfl
lemma pL1:M 3 3 1 0 0 1 4 1 0 0 22:=R rfl
lemma pL2:M 3 3 1 0 0 1 4 1 0 0 23:=R rfl
lemma pL3:M 3 3 1 0 1 0 4 1 0 0 24:=R rfl
lemma pL4:M 3 3 1 0 0 1 4 1 0 0 25:=R rfl
lemma pL5:M 3 3 1 0 0 1 4 1 0 0 26:=R rfl
lemma pL6:M 3 3 1 0 0 1 4 1 0 0 27:=R rfl
lemma pL7:M 3 3 1 0 1 0 4 1 0 0 28:=R rfl
lemma pL8:M 3 3 1 0 0 1 4 1 0 0 29:=R rfl
lemma pL9:M 3 3 1 0 1 0 4 1 0 0 30:=R rfl
lemma pMA:M 3 3 1 0 0 1 4 1 0 0 31:=R rfl
lemma pMB:M 3 3 1 0 0 1 4 1 0 0 32:=R rfl
lemma pMC:M 3 3 1 0 0 1 4 1 0 0 33:=R rfl
lemma pMD:M 3 3 1 0 0 1 4 1 0 0 34:=R rfl
lemma pME:M 3 3 1 0 1 0 4 1 0 0 35:=R rfl
lemma pMF:M 3 3 1 0 0 1 4 1 0 0 36:=R rfl
lemma pMG:M 3 3 1 0 0 1 4 1 0 0 37:=R rfl
lemma pMH:M 3 3 1 0 1 0 4 1 0 0 38:=R rfl
lemma pMI:M 3 3 1 0 0 1 4 1 0 0 39:=R rfl
lemma pMJ:M 3 3 1 0 1 0 4 1 0 0 40:=R rfl
lemma pMK:M 3 3 1 0 0 1 4 1 0 0 41:=R rfl
lemma pML:M 3 3 1 0 1 0 4 1 0 0 42:=R rfl
lemma pMM:M 3 3 1 0 0 1 4 1 0 0 43:=R rfl
lemma pMN:M 3 3 1 0 0 1 4 1 0 0 44:=R rfl
lemma pMO:M 3 3 1 0 0 1 4 1 0 0 45:=R rfl
lemma pMP:M 3 3 1 0 0 1 4 1 0 0 46:=R rfl
lemma pMQ:M 3 3 1 0 1 0 4 1 0 0 47:=R rfl
lemma pMR:M 3 3 1 0 0 1 4 1 0 0 48:=R rfl
lemma pMS:M 3 3 1 0 0 1 4 1 0 0 49:=R rfl
lemma pMT:M 3 3 1 0 0 1 4 1 0 0 50:=R rfl
lemma pMU:M 3 3 1 0 1 0 4 1 0 0 51:=R rfl
lemma pMV:M 3 3 1 0 0 1 4 1 0 0 52:=R rfl
lemma pMW:M 3 3 1 0 1 0 4 1 0 0 53:=R rfl
lemma pMX:M 3 3 1 0 0 1 4 1 0 0 54:=R rfl
lemma pMY:M 3 3 1 0 0 1 4 1 0 0 55:=R rfl
lemma pMZ:M 3 3 1 0 0 1 4 1 0 0 56:=R rfl
lemma pM0:M 3 3 1 0 0 1 4 1 0 0 57:=R rfl
lemma pM1:M 3 3 1 0 1 0 4 1 0 0 58:=R rfl
lemma pM2:M 3 3 1 0 0 1 4 1 0 0 59:=R rfl
lemma pM3:M 3 3 1 0 0 1 4 1 0 0 60:=R rfl
lemma pM4:M 3 3 1 0 1 0 4 1 0 0 61:=R rfl
lemma pM5:M 3 3 1 0 0 1 4 1 0 0 62:=R rfl
lemma pM6:M 3 3 1 0 1 0 4 1 0 0 63:=R rfl
lemma pM7:M 3 3 1 0 0 1 4 1 0 0 64:=R rfl
lemma pM8:M 3 3 1 0 1 0 4 1 0 0 65:=R rfl
lemma pM9:M 3 3 1 0 0 1 4 1 0 0 66:=R rfl
lemma pNA:M 3 3 1 0 0 1 4 1 0 0 67:=R rfl
lemma pNB:M 3 3 1 0 0 1 4 1 0 0 68:=R rfl
lemma pNC:M 3 3 1 0 0 1 4 1 0 0 69:=R rfl
lemma pND:M 3 3 1 0 1 0 4 1 0 0 70:=R rfl
lemma pNE:M 3 3 1 0 0 1 4 1 0 0 71:=R rfl
lemma pNF:M 3 3 1 0 0 1 4 1 0 0 72:=R rfl
lemma pNG:M 3 3 1 0 0 1 4 1 0 0 73:=R rfl
lemma pNH:M 3 3 1 0 1 0 4 1 0 0 74:=R rfl
lemma pNI:M 3 3 1 0 0 1 4 1 0 0 75:=R rfl
lemma pNJ:M 3 3 1 0 1 0 4 1 0 0 76:=R rfl
lemma pNK:M 3 3 1 0 0 1 4 1 0 0 77:=R rfl
lemma pNL:M 3 3 1 0 0 1 4 1 0 0 78:=R rfl
lemma pNM:M 3 3 1 0 0 1 4 1 0 0 79:=R rfl
lemma pNN:M 3 3 1 0 0 1 4 1 0 0 80:=R rfl
lemma pNO:M 3 3 1 0 1 0 4 1 0 0 81:=R rfl
lemma pNP:M 3 3 1 0 0 1 4 1 0 0 82:=R rfl
lemma pNQ:M 3 3 1 0 0 1 4 1 0 0 83:=R rfl
lemma pNR:M 3 3 1 0 0 1 4 1 0 0 84:=R rfl
lemma pNS:M 3 3 1 0 0 1 4 1 0 0 85:=R rfl
lemma pNT:M 3 3 1 0 1 0 4 1 0 0 86:=R rfl
lemma pNU:M 3 3 1 0 0 1 4 1 0 0 87:=R rfl
lemma pNV:M 3 3 1 0 1 0 4 1 0 0 88:=R rfl
lemma pNW:M 3 3 1 0 0 1 4 1 0 0 89:=R rfl
lemma pNX:M 3 3 1 0 0 1 4 1 0 0 90:=R rfl
lemma pNY:M 3 3 1 0 0 1 4 1 0 0 91:=R rfl
lemma pNZ:M 3 3 1 0 0 1 4 1 0 0 92:=R rfl
lemma pN0:M 3 3 1 0 1 0 4 1 0 0 93:=R rfl
lemma pN1:M 3 3 1 0 0 1 4 1 0 0 94:=R rfl
abbrev hO:=a b6 aK
abbrev pB:=a cY hO
abbrev My:=a (a JV IG) (a pB pB)
abbrev Mz:=C 2 (my 4 92 52) (v My My)
abbrev kJ:=my 3 46 35
abbrev MA:=c kJ (a Ix Ks)
abbrev MB:=h kJ MA
abbrev MC:=a (C 1 (my 4 46 22) (t (my 2 46 41) (a IH J1))) MB
abbrev MD:=l MC MC
abbrev ME:=h (my 3 23 13) vW
abbrev x7:=k (z (a MA (a ME ME)) Mz) MD
abbrev x8:=mz 4 12 1
abbrev MF:=h b9 b9
abbrev MG:=g vR (a cC MF)
abbrev MH:=h MG MG
abbrev MI:=a (C 1 wX (a (a nP fD) (c x8 x8))) MH
abbrev MJ:=r (mr 3 3) (h jJ cT)
abbrev MK:=c eQ (c eQ eQ)
abbrev ML:=Z 0 0 0 (U (V (U eQ))) (i MK MK)
abbrev MM:=a pA (h c2 c2)
abbrev MN:=c aC aC
abbrev MO:=Z 2 0 0 (V (Z 6 0 0 (U (V (U cW))) (V (U kC)))) (V (U (Y 3 0 0 (U (V aC)) (U MN))))
abbrev MP:=a MO (h j5 (c oP oP))
abbrev MQ:=h MP MP
abbrev MR:=i (i (i (v dP MJ) (h ML ML)) (b MM MM)) (b MQ MQ)
abbrev MS:=n (k (g kJ (g kJ (g kJ MB))) (l MI MI)) (e MR MR)
abbrev MT:=w x7 x7
abbrev pN7:=J 16 (J 8 (J 4 (J 2 (J 2 (f (f (f (f (f pLI (f pLJ (f pLK pLL))) (f (f pLM pLN) (f pLO (f pLP (f pLQ (f pLR pLS)))))) (f (f pLT (f pLU (f pLV (f pLW pLX)))) (f (f pLY pLZ) (f pL0 (f pL1 (f pL2 (f pL3 pL4))))))) (f (f (f pL5 (f pL6 (f pL7 pL8))) (f (f pL9 pMA) (f pMB (f pMC (f pMD (f pME pMF)))))) (f (f pMG (f pMH (f pMI (f pMJ pMK)))) (f (f pML pMM) (f pMN (f pMO (f pMP (f pMQ pMR)))))))) (f (f (f (f pMS (f pMT (f pMU pMV))) (f (f pMW pMX) (f pMY (f pMZ (f pM0 (f pM1 pM2)))))) (f (f pM3 (f pM4 (f pM5 (f pM6 pM7)))) (f (f pM8 pM9) (f pNA (f pNB (f pNC (f pND pNE))))))) (f (f (f pNF (f pNG (f pNH pNI))) (f (f pNJ pNK) (f pNL (f pNM (f pNN (f pNO pNP)))))) (f (f pNQ (f pNR (f pNS (f pNT pNU)))) (f (f pNV pNW) (f pNX (f pNY (f pNZ (f pN0 pN1))))))))) (N Mz)) (N MD)) (N x7)) (N (w MS MS))) (N (B 8 MT MT))
abbrev MU:=g bD g0
abbrev kK:=g bD MU
abbrev MV:=c (my 11 15 9) (o nH (i cC kK))
abbrev x9:=my 3 15 4
abbrev pC:=h x9 (c x9 x9)
abbrev MW:=v K0 bM
abbrev yA:=my 3 5 0
abbrev pD:=h hC hC
abbrev MX:=a (T (Z 0 0 0 (U (V (U eQ))) (h yA (c yA yA))) pD) (i pD pD)
abbrev yB:=a MX MX
abbrev MY:=m (a MV MV) (b (x (a pC pC) (q (n MJ (W MW MW)) (h kE a2))) yB)
abbrev pE:=my 5 15 9
abbrev pF:=o aU jT
abbrev MZ:=b (c pE pF) (h pC pC)
abbrev M0:=a MZ MZ
abbrev yC:=my 2 7 4
abbrev M1:=v bB bB
abbrev M2:=q M1 a3
abbrev dS:=my 2 8 5
abbrev yD:=t dS hJ
abbrev pG:=my 3 15 9
abbrev kL:=a bP aE
abbrev pH:=h pG kL
abbrev M3:=a pH pH
abbrev M4:=m (y MY MY) (m (a M0 M0) (b (h (q (q (H 1 (E 2 kD (z yC M2)) (v (mz 3 8 2) yD)) (h c3 (c kE kE))) (h Me (c o1 o1))) (a M3 M3)) (a yB yB)))
abbrev M5:=my 7 46 17
abbrev pI:=b wK wK
abbrev b3:=b nY nY
abbrev M6:=my 6 8 2
abbrev hP:=c M6 M6
abbrev M7:=e pI (i (g hG (a b3 b3)) hP)
abbrev M8:=k (c M5 M5) (e M7 M7)
abbrev M9:=c (mz 3 10 3) (my 3 10 10)
abbrev kM:=a (a bP M9) bO
abbrev yE:=my 7 31 9
abbrev Na:=b (h kM kM) (c yE (c yE yE))
abbrev yF:=z bB M1
abbrev yG:=mz 3 12 2
abbrev dT:=a cR cR
abbrev Nb:=c (my 3 8 7) (o aI fA)
abbrev Nc:=h Nb Nb
abbrev eS:=h bF bF
abbrev Nd:=e eS hF
abbrev Nf:=a nK nK
abbrev Ng:=h (my 3 31 22) (a kF (a Nf Nf))
abbrev Nh:=g (t (my 2 31 19) Nd) Ng
abbrev Ni:=F 2 (m Na (y (b xZ xZ) (i (b (h (a (G 3 aI (L 3 aY yF)) cT) (c yG yG)) (h dT dT)) (i Nc Nc)))) (k Na (l Nh Nh))
abbrev Nj:=a (q vS aQ) aK
abbrev Nk:=a Nj bX
abbrev Nl:=mz 5 10 1
abbrev yH:=my 5 10 2
abbrev yI:=T aZ fP
abbrev Nm:=Z 1 0 0 (V (U yI)) (V (U yI))
abbrev yJ:=c (mz 3 24 1) (my 3 24 8)
abbrev yK:=mz 4 11 1
abbrev yL:=c yK yK
abbrev Nn:=a yL w5
abbrev No:=a Nn (a yL oB)
abbrev yM:=b (g (z (my 2 46 25) (e Nk Nk)) (a (a (c Nl (c yH yH)) (a Nm Nm)) (g (my 3 24 19) (c (my 4 24 7) (g (my 2 24 20) yJ))))) (c (my 8 46 18) (b No No))
abbrev pJ:=b bR bR
abbrev kN:=b pJ pJ
abbrev kO:=b bR kN
abbrev Np:=c (mz 11 15 6) (g bF kO)
abbrev yN:=b bR pJ
abbrev yO:=c (mz 6 15 3) yN
abbrev c4:=g bF pJ
abbrev kP:=o bR (i kN kN)
abbrev Nq:=o c4 kP
abbrev Nr:=Z 6 0 0 (U (V (U cW))) kG
abbrev kQ:=a fP fP
abbrev hQ:=O 0 kQ kQ
abbrev yP:=mz 3 11 2
abbrev Ns:=mz 4 16 1
abbrev pK:=Z 3 0 0 (V (U aZ)) (U (V (U aZ)))
abbrev Nt:=h jK jK
abbrev Nu:=a (a (a (T bM pK) pD) Nt) (c (my 4 23 13) (h pB pB))
abbrev yQ:=k (b (a (a (q Nr kQ) hQ) (a (h yP (c yP yP)) hQ)) (a MH (a (r (Z 3 0 0 (V (U aZ)) (V (U aZ))) pA) (c xT (c Ns Ns))))) (l Nu Nu)
abbrev Nv:=k yQ yQ
abbrev hR:=i jN jN
abbrev yR:=my 4 12 3
abbrev yS:=c x8 yR
abbrev yT:=mz 4 24 1
abbrev pL:=my 4 24 6
abbrev Nw:=mz 3 11 1
abbrev Nx:=c Nw Nw
abbrev Ny:=my 3 12 8
abbrev Nz:=b (a (a (r oD hR) yS) (c yT pL)) (a (g (my 2 23 19) (a Nx (c Ny yG))) Nn)
lemma qc1:M 3 241 92 65 11010 0 126 1 0 0 3:=J 33 pN7 (N (V (B 15 (A 9 M4 (F 5 (C 4 (mz 30 46 15) (k M8 M8)) Ni)) (A 8 (F 3 (k yM yM) (i (m (a Np Np) (b (b (E 3 o1 (e (n dF (e bM bM)) xV)) (a kF kF)) (a yO yO))) (c (mz 23 30 12) (i Nq Nq)))) (F 4 Nv (k yQ (C 2 (my 16 46 16) (l Nz Nz))))))))
abbrev hS:=my 2 15 9
abbrev kR:=g hS eP
abbrev NA:=g hS (g hS kR)
abbrev NB:=my 13 15 6
abbrev NC:=my 11 15 6
abbrev ND:=my 6 15 6
abbrev eT:=mr 2 5
abbrev yU:=h eT aR
abbrev kS:=T aR aU
abbrev NE:=my 4 6 0
abbrev yV:=c NE NE
abbrev yW:=i bL yV
abbrev NF:=i yW yW
abbrev NG:=h vP vP
abbrev NH:=b (a (i (o yU kS) yW) NF) (b NG NG)
abbrev NI:=k (n (i (b NA NA) (c NB NB)) (F 2 (c NC NC) (k (c ND ND) (b (n j2 (e dN dN)) (b eP eP))))) (e NH NH)
abbrev NJ:=C 8 (my 30 92 45) (A 4 NI NI)
abbrev NK:=B 8 NJ NJ
abbrev NL:=b cX cX
abbrev NM:=g bD NL
abbrev NN:=b cX NM
abbrev NO:=g cM aH
abbrev yX:=c jF jF
abbrev yY:=a NO yX
abbrev NP:=p (i eE NN) (i (b yY eH) o6)
abbrev NQ:=C 2 (my 23 30 16) (p NP NP)
abbrev NR:=a j9 eS
abbrev NS:=a L5 bK
abbrev NT:=my 6 60 25
abbrev NU:=my 12 60 25
abbrev NV:=my 3 30 15
abbrev NW:=h NV (h (my 2 30 25) fO)
abbrev pM:=my 3 9 4
abbrev NX:=mz 3 7 1
abbrev NY:=c NX NX
abbrev hT:=c kH hM
abbrev NZ:=a yO (h (a MO (h pM (o aQ NY))) (h hM hT))
abbrev yZ:=a NZ NZ
abbrev N0:=c yK yL
abbrev N1:=c jJ (c b8 b8)
abbrev N2:=a N1 N1
abbrev N3:=my 3 11 6
abbrev N4:=h w0 Km
abbrev N5:=Z 3 0 0 (V (U N4)) (V (U N4))
abbrev N6:=a (g N3 (h N3 n6)) (a N5 N5)
abbrev N7:=a (e (b N0 N0) (g yY (b N2 N2))) (b N6 N6)
lemma qc2:Aug 3 241 92 65 11010 0 128:=(V (A 33 (F 16 NK NK) (B 15 (A 9 M4 (F 5 (F 2 NQ NQ) Ni)) (A 8 (k (C 5 (mz 23 60 12) (b (b (m (e NR NR) (e (e NS NS) (a L6 hK))) (c NT NT)) (c NU NU))) (b (b (h (e oY oY) (a NW NW)) yZ) (b yZ yZ))) (F 4 Nv (k yM (l N7 N7)))))))
abbrev N8:=a oV oV
abbrev dU:=i eM eM
abbrev y0:=e (g eL (g eL wJ)) (a (b (t (my 2 12 10) nG) N8) dU)
abbrev N9:=mz 15 22 6
abbrev y1:=mz 6 6 3
abbrev y2:=b b6 b6
abbrev pN:=i y2 y2
abbrev Oa:=a pN pN
abbrev y3:=a (a (X 18 0 0 (V y1) y1) pN) Oa
abbrev cH:=h nN dQ
abbrev y4:=mz 2 16 1
abbrev eU:=h y4 c0
abbrev pO:=a (q aH cH) eU
abbrev Ob:=my 10 15 6
abbrev Oc:=c Ob Ob
abbrev Od:=c (k (l HG y0) (l y0 y0)) (i (i (o bR (i kO kO)) (c N9 N9)) (b (b y3 y3) (b pO (a kO Oc))))
abbrev y5:=c (my 6 15 10) (mz 6 15 4)
abbrev Oe:=c (my 12 15 10) (mz 12 15 8)
abbrev Of:=mz 15 23 5
abbrev Og:=a (i (b (b j9 Mv) y5) Oe) (c Of Of)
abbrev Oh:=C 1 Og Og
abbrev Oi:=n Oh Oh
abbrev Oj:=my 2 8 1
abbrev kT:=a bZ (h Oj Oj)
abbrev Ok:=g cM nC
abbrev hU:=a cA bK
abbrev kU:=b bZ bZ
abbrev kV:=b bZ kU
abbrev Ol:=my 6 8 1
abbrev Om:=c Ol Ol
abbrev On:=a kV Om
abbrev Oo:=b On On
abbrev kW:=b c4 c4
abbrev hV:=g bF bS
abbrev kX:=g bF yN
abbrev Op:=g bF kX
abbrev fR:=g bF Op
abbrev Oq:=i kW (b hV fR)
abbrev Os:=i (i (b (t kT (a Ok b2)) (b hU hU)) Oo) Oq
abbrev Ot:=p Os Os
abbrev y6:=b dF dF
abbrev Ou:=my 4 6 1
abbrev Ov:=a aU (c Ou Ou)
abbrev Ow:=my 6 10 0
abbrev Ox:=c Ow Ow
abbrev Oy:=o hE Ox
abbrev y7:=i (i (i (i nT y6) (b Ov Ov)) (b Oy Oy)) Oq
abbrev fS:=T aV kV
abbrev Oz:=i (b (h kT kT) (a fS (c (mz 7 8 7) (my 7 8 8)))) Oo
abbrev OA:=m (n Ot Ot) (e (p y7 y7) (i y7 (i Oz Oz)))
abbrev OB:=e (a fO fO) (e fO Nd)
abbrev OC:=my 6 121 42
abbrev OD:=b (z (my 2 121 79) (l OB OB)) (c OC OC)
abbrev OE:=my 12 121 57
abbrev y8:=e oZ (e bE oS)
abbrev OF:=my 6 121 27
abbrev OG:=m (C 2 OD OD) (C 3 OE (C 3 OE (b (z y8 (v y8 y8)) (c OF OF))))
abbrev OH:=B 7 OG OG
lemma qc3:Aug 4 241 92 56 11019 0 281:=(V (A 28 (F 14 (B 8 (y Od Od) (w Oi Oi)) (C 7 OA OA)) (B 14 OH OH)))
lemma pO5:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma pO6:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
abbrev OI:=d pO5 pO6
abbrev OJ:=my 2 16 4
abbrev y9:=h OJ OJ
abbrev OK:=my 2 32 4
abbrev OL:=h OK OK
abbrev OM:=my 2 64 10
abbrev ON:=my 2 127 21
abbrev OO:=my 2 254 41
abbrev a6:=a j7 j7
abbrev hW:=a aG a6
abbrev zA:=a oH oH
abbrev hX:=a zA zA
abbrev eV:=a hX hX
abbrev fT:=a hW eV
abbrev OP:=T cD bV
abbrev OQ:=a OP b3
abbrev zB:=c j8 j8
abbrev OR:=b a6 a6
abbrev pP:=e (h fT fT) (a (a (a OQ zB) OR) (h eV eV))
abbrev OS:=z (my 2 254 213) (e pP pP)
abbrev OT:=l pP pP
abbrev OU:=n OT OT
abbrev zC:=my 2 63 54
abbrev zD:=h zC (a (a hH hX) eV)
abbrev OV:=mz 3 8 1
abbrev OW:=c OV OV
abbrev OX:=a (g cZ cH) OW
abbrev OY:=mz 3 16 1
abbrev zE:=my 2 32 24
abbrev OZ:=g zE (a a6 a6)
abbrev O0:=o nQ fQ
abbrev O1:=a O0 O0
abbrev O2:=a O1 O1
abbrev O3:=a O2 O2
abbrev zF:=q hG a4
abbrev O4:=e fT (a (a zF a6) eV)
abbrev O5:=my 2 63 51
abbrev zG:=a xR a6
abbrev eW:=q cP a9
abbrev kY:=O 0 a9 eW
abbrev O6:=a kY kY
abbrev O7:=h O5 (a zG (a O6 O6))
abbrev O8:=o aQ yX
abbrev pQ:=b O8 O8
abbrev O9:=a pQ pQ
abbrev Pa:=a O9 O9
abbrev Pb:=a (a c1 y9) OL
abbrev Pc:=h Pb fT
abbrev zH:=c (my 4 16 8) (mz 4 16 2)
abbrev Pd:=mz 4 7 1
abbrev Pe:=c Pd Pd
abbrev zI:=a jN jN
abbrev zJ:=a zI zI
abbrev Pf:=a zJ zJ
abbrev Pg:=e fT (a (a (a hJ a4) a6) eV)
abbrev zK:=n (k (e (g zC (b zD zD)) (b (a (a OX (c OY OY)) OZ) O3)) (k (a (g zC zD) O3) (v O4 O4))) (k (a (g O5 (b O7 O7)) (g (my 2 64 56) (a Pa Pa))) (k (a Pc (a (a zH (a Pe eI)) Pf)) (v Pg Pg)))
abbrev zL:=a a2 bO
abbrev pR:=a a0 a0
abbrev zM:=a pR pR
abbrev Ph:=g fT (a zL (a zM zM))
abbrev Pj:=my 2 4 0
abbrev Pk:=r (h Pj Pj) aU
abbrev Pl:=i Pk Pk
abbrev Pm:=a oJ oJ
abbrev zN:=mz 4 8 1
abbrev Pn:=c zN zN
abbrev Po:=e Pc (a (a (a (o OP fQ) Pn) zH) Pf)
abbrev Pp:=l Po Po
abbrev kZ:=i kU kU
abbrev Pq:=a (a kZ kZ) (a fS (c (mz 7 9 7) (my 7 9 9)))
abbrev pS:=k (k (e (g Pb Ph) (a (a (b LS zJ) (a Pl Pl)) (g zE (a Pm Pm)))) Pp) (k (a (g fT Ph) (a Pq Pq)) Pp)
abbrev zO:=A 5 pS pS
abbrev Pr:=B 5 pS pS
abbrev Ps:=A 10 Pr Pr
abbrev Pt:=A 20 Ps Ps
abbrev k0:=a aG hX
abbrev Pu:=my 3 4 2
abbrev Pv:=c Pu Pu
abbrev Pw:=my 4 63 10
abbrev Px:=a zG eV
abbrev Py:=h Px Px
abbrev zP:=q oI bY
abbrev pT:=mz 3 4 3
abbrev k1:=c pT (my 3 4 4)
abbrev pU:=T aS k1
abbrev Pz:=i (t dS (v dS zP)) (a pU pU)
abbrev zQ:=mz 8 8 3
abbrev pV:=a nQ nQ
abbrev PA:=a pV pV
abbrev hY:=my 2 8 7
abbrev pW:=g hY jL
abbrev PB:=a pW pW
abbrev PC:=a PB PB
abbrev PD:=a (a (a Pz (c zQ zQ)) (b PA PA)) (b PC PC)
abbrev PE:=n (b (b (e (h k0 k0) (a (a (a (T cD Pv) b3) zB) OR)) (c Pw Pw)) (b Py Py)) (l PD PD)
abbrev PF:=B 11 zO (B 6 zK (y PE PE))
lemma qc4:M 2 241 508 164 61007 0 0 0 0 0 0:=J 82 (J 40 (J 20 (J 10 (J 8 (J 4 (f (f (f (f (f (f (f (f OI (N (U (V wF)))) (N aI)) (N (U LY))) (N (U y9))) (N (U OL))) (N (U (h OM OM)))) (N (U (h ON ON)))) (N (U (h OO OO)))) (N (n OS OS))) (N (A 4 OU OU))) (N (A 5 zK zK))) (N (A 10 zO zO))) (N Pt)) (N (B 42 Pt (A 21 PF PF)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pPE:M 2 42 1 0 0 0 41 1 0 0 0:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pPF:M 2 42 1 0 0 0 41 1 0 0 1:=R rfl
lemma pPG:M 1 21 4 0 40 0 9 1 0 0 2:=P rfl
abbrev PG:=h fK fK
abbrev dV:=a PG cC
abbrev hZ:=b dV dV
lemma pPI:M 1 9 3 0 9 0 0 1 0 42 0:=P rfl
lemma pPJ:M 1 2 2 0 0 0 0 1 0 51 0:=P rfl
lemma pPK:M 1 3 3 0 3 0 0 1 0 53 0:=P rfl
lemma pPL:M 1 2 2 0 0 0 0 1 0 56 0:=P rfl
lemma pPM:M 1 2 2 0 0 0 0 1 0 58 0:=P rfl
lemma pPN:M 1 3 3 0 3 0 0 1 0 60 0:=P rfl
abbrev PH:=my 3 21 8
lemma pPO:M 1 10 2 0 0 0 0 1 0 63 0:=P rfl
abbrev PI:=my 4 10 5
abbrev PJ:=c PI PI
lemma pPP:M 1 4 2 0 0 0 0 1 0 73 0:=P rfl
abbrev dW:=my 2 4 4
lemma pPQ:M 1 2 2 0 0 0 0 1 0 77 0:=P rfl
lemma pPR:M 1 2 2 0 0 0 0 1 0 79 0:=P rfl
lemma pPS:M 1 3 3 0 3 0 0 1 0 81 0:=P rfl
abbrev zR:=my 3 11 5
abbrev zS:=c zR zR
lemma pPT:M 1 3 3 0 3 0 0 1 0 84 0:=P rfl
lemma pPU:M 1 6 2 0 0 0 0 1 0 87 0:=P rfl
lemma pPV:M 1 12 2 0 0 0 0 1 0 93 0:=P rfl
abbrev pX:=my 2 12 12
lemma pPW:M 1 9 3 0 9 0 0 1 0 105 0:=P rfl
lemma pPX:M 1 2 2 0 0 0 0 1 0 114 0:=P rfl
lemma pPY:M 1 3 3 0 3 0 0 1 0 116 0:=P rfl
lemma pPZ:M 1 2 2 0 0 0 0 1 0 119 0:=P rfl
lemma pP0:M 1 2 2 0 0 0 0 1 0 121 0:=P rfl
lemma pP1:M 1 3 3 0 3 0 0 1 0 123 0:=P rfl
abbrev PK:=my 3 42 18
lemma pP2:M 1 3 3 0 3 0 0 1 0 126 0:=P rfl
lemma pP3:M 1 6 2 0 0 0 0 1 0 129 0:=P rfl
lemma pP4:M 1 12 2 0 0 0 0 1 0 135 0:=P rfl
lemma pP5:M 1 22 2 0 0 0 0 1 0 147 0:=P rfl
abbrev zT:=my 2 22 22
abbrev PL:=my 3 43 21
lemma pP6:M 1 42 2 0 42 0 19 1 0 0 6:=P rfl
abbrev fU:=my 2 42 21
abbrev PM:=my 2 21 7
abbrev pY:=h PM PM
abbrev eX:=a dV pY
abbrev PN:=my 2 85 40
abbrev pZ:=h PN PN
lemma pP7:M 1 42 2 0 42 0 19 1 0 0 8:=P rfl
lemma pP8:M 1 3 3 0 3 0 0 1 0 169 0:=P rfl
lemma pP9:M 1 6 2 0 0 0 0 1 0 172 0:=P rfl
lemma pQA:M 1 2 2 0 0 0 0 1 0 178 0:=P rfl
lemma pQB:M 1 3 3 0 3 0 0 1 0 180 0:=P rfl
lemma pQC:M 1 2 2 0 0 0 0 1 0 183 0:=P rfl
lemma pQD:M 1 2 2 0 0 0 0 1 0 185 0:=P rfl
lemma pQE:M 1 3 3 0 3 0 0 1 0 187 0:=P rfl
abbrev PO:=my 2 21 9
lemma pQF:M 1 4 2 0 0 0 0 1 0 190 0:=P rfl
lemma pQG:M 1 6 3 0 6 0 0 1 0 194 0:=P rfl
abbrev PP:=my 2 10 4
lemma pQH:M 1 4 2 0 0 0 0 1 0 200 0:=P rfl
lemma pQI:M 1 2 2 0 0 0 0 1 0 204 0:=P rfl
lemma pQJ:M 1 2 2 0 0 0 0 1 0 206 0:=P rfl
lemma pQK:M 1 3 3 0 3 0 0 1 0 208 0:=P rfl
abbrev PQ:=my 2 11 5
abbrev PR:=h PQ PQ
lemma pQM:M 1 3 3 0 3 0 0 1 0 211 0:=P rfl
lemma pQN:M 1 6 2 0 0 0 0 1 0 214 0:=P rfl
lemma pQO:M 1 12 2 0 0 0 0 1 0 220 0:=P rfl
abbrev PS:=my 3 21 10
lemma pQP:M 1 11 2 0 0 0 0 1 0 232 0:=P rfl
lemma pQR:M 1 4 2 0 0 0 0 1 0 243 0:=P rfl
lemma pQS:M 1 2 2 0 0 0 0 1 0 247 0:=P rfl
lemma pQT:M 1 2 2 0 0 0 0 1 0 249 0:=P rfl
lemma pQU:M 1 3 3 0 3 0 0 1 0 251 0:=P rfl
abbrev zU:=h eX eX
abbrev PT:=my 4 43 21
lemma pQW:M 1 3 3 0 3 0 0 1 0 254 0:=P rfl
lemma pQX:M 1 6 2 0 0 0 0 1 0 257 0:=P rfl
lemma pQY:M 1 2 2 0 0 0 0 1 0 263 0:=P rfl
lemma pQZ:M 1 3 3 0 3 0 0 1 0 265 0:=P rfl
abbrev PU:=d (f (j pQY (N aB)) (N (U (V (U aA))))) (j pQZ (N aC))
lemma pQ0:M 1 2 2 0 0 0 0 1 0 268 0:=P rfl
lemma pQ1:M 1 2 2 0 0 0 0 1 0 270 0:=P rfl
lemma pQ2:M 1 3 3 0 3 0 0 1 0 272 0:=P rfl
abbrev PV:=my 4 21 9
lemma pQ3:M 1 10 2 0 0 0 0 1 0 275 0:=P rfl
lemma pQ4:M 1 4 2 0 0 0 0 1 0 285 0:=P rfl
lemma pQ5:M 1 2 2 0 0 0 0 1 0 289 0:=P rfl
lemma pQ6:M 1 2 2 0 0 0 0 1 0 291 0:=P rfl
lemma pQ7:M 1 3 3 0 3 0 0 1 0 293 0:=P rfl
lemma pRA:M 1 3 3 0 3 0 0 1 0 296 0:=P rfl
lemma pRB:M 1 6 2 0 0 0 0 1 0 299 0:=P rfl
lemma pRC:M 1 12 2 0 0 0 0 1 0 305 0:=P rfl
lemma pRD:M 1 22 2 0 0 0 0 1 0 317 0:=P rfl
abbrev PW:=my 5 43 21
abbrev pRE:=d (f (f (d (d (f pPE (f pPF (d (j pPG (N (V (my 4 21 11)))) (N (V hZ))))) (d (f (d (j pPI (N (V hB))) (d (d (f (j pPJ (N aB)) (N (U (V (U aA))))) (j pPK (N aC))) (d (f (j pPL (N aB)) (N (U (V (U aA))))) (d (f (j pPM (N aB)) (N (U (V (U aA))))) (j pPN (N aC)))))) (N (V (c PH PH)))) (d (f (j pPO (N (V jP))) (N (V PJ))) (f (d (f (j pPP (N (V dW))) (N (V (U aS)))) (d (f (j pPQ (N aB)) (N (U (V (U aA))))) (d (f (j pPR (N aB)) (N (U (V (U aA))))) (j pPS (N aC))))) (N (V zS)))))) (d (f (d (d (d (j pPT (N aC)) (f (j pPU (N (V aX))) (N (V (U aJ))))) (f (j pPV (N (V pX))) (N (V (U b9))))) (d (j pPW (N (V hB))) (d (d (f (j pPX (N aB)) (N (U (V (U aA))))) (j pPY (N aC))) (d (f (j pPZ (N aB)) (N (U (V (U aA))))) (d (f (j pP0 (N aB)) (N (U (V (U aA))))) (j pP1 (N aC))))))) (N (V (c PK PK)))) (f (d (d (d (j pP2 (N aC)) (f (j pP3 (N (V aX))) (N (V (U aJ))))) (f (j pP4 (N (V pX))) (N (V (U b9))))) (f (j pP5 (N (V zT))) (N (V (U eK))))) (N (V (c PL PL)))))) (d (d (j pP6 (N (V fU))) (N (V (U eX)))) (N (V (U pZ))))) (d (d (j pP7 (N (V fU))) (N (V (U eX)))) (N (V (U pZ))))) (d (f (d (f (d (f (d (d (j pP8 (N aC)) (f (j pP9 (N (V aX))) (N (V (U aJ))))) (d (d (f (j pQA (N aB)) (N (U (V (U aA))))) (j pQB (N aC))) (d (f (j pQC (N aB)) (N (U (V (U aA))))) (d (f (j pQD (N aB)) (N (U (V (U aA))))) (j pQE (N aC)))))) (N (V (U (h PO PO))))) (d (f (d (f (j pQF (N (V dW))) (N (V (U aS)))) (j pQG (N (V b8)))) (N (V (U (h PP PP))))) (f (d (f (j pQH (N (V dW))) (N (V (U aS)))) (d (f (j pQI (N aB)) (N (U (V (U aA))))) (d (f (j pQJ (N aB)) (N (U (V (U aA))))) (j pQK (N aC))))) (N (V (U PR)))))) (N (V (U (my 2 42 24))))) (d (f (d (d (j pQM (N aC)) (f (j pQN (N (V aX))) (N (V (U aJ))))) (f (j pQO (N (V pX))) (N (V (U b9))))) (N (V (c PS PS)))) (f (d (f (j pQP (N (V (my 2 11 11)))) (N (V cC))) (f (d (f (j pQR (N (V dW))) (N (V (U aS)))) (d (f (j pQS (N aB)) (N (U (V (U aA))))) (d (f (j pQT (N aB)) (N (U (V (U aA))))) (j pQU (N aC))))) (N (V (U (my 2 11 6)))))) (N (V (U (a cC PR))))))) (N (V (a zU (c PT PT))))) (f (d (f (d (f (d (d (j pQW (N aC)) (f (j pQX (N (V aX))) (N (V (U aJ))))) (d PU (d (f (j pQ0 (N aB)) (N (U (V (U aA))))) (d (f (j pQ1 (N aB)) (N (U (V (U aA))))) (j pQ2 (N aC)))))) (N (V (c PV PV)))) (f (d (f (j pQ3 (N (V jP))) (N (V PJ))) (f (d (f (j pQ4 (N (V dW))) (N (V (U aS)))) (d (f (j pQ5 (N aB)) (N (U (V (U aA))))) (d (f (j pQ6 (N aB)) (N (U (V (U aA))))) (j pQ7 (N aC))))) (N (V zS)))) (N (V (U (my 2 21 11)))))) (N (V (U (my 2 42 23))))) (f (d (d (d (j pRA (N aC)) (f (j pRB (N (V aX))) (N (V (U aJ))))) (f (j pRC (N (V pX))) (N (V (U b9))))) (f (j pRD (N (V zT))) (N (V (U eK))))) (N (V (c PW PW))))) (N (V (U pZ)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRF:M 1 42 4 0 80 0 20 1 0 0 10:=P rfl
abbrev PX:=my 4 42 22
abbrev PY:=my 4 85 40
lemma pRG:M 1 6 3 0 12 0 0 1 0 0 14:=P rfl
abbrev dX:=mz 2 21 1
abbrev eY:=g dX dV
abbrev p0:=a eY eY
abbrev p1:=g dX hZ
abbrev zV:=b dV hZ
abbrev h0:=g dX zV
abbrev p2:=g dX h0
abbrev h1:=W aT nE
abbrev PZ:=my 6 6 0
abbrev zW:=c PZ PZ
abbrev zX:=mz 2 20 1
abbrev zY:=my 2 20 10
abbrev zZ:=h zX zY
abbrev k2:=Z 1 0 0 (U (V dM)) bY
abbrev z0:=a k2 k2
abbrev h2:=O 0 zZ (O 0 a1 z0)
abbrev P0:=Y 35 0 0 h2 (U eX)
abbrev p3:=a bI bI
abbrev z1:=a cX cX
abbrev P1:=my 2 43 20
abbrev z2:=a eX (h P1 P1)
abbrev z3:=a pZ z2
abbrev z4:=mz 2 42 1
abbrev P2:=h z4 fU
abbrev P3:=q bY aH
abbrev p4:=Z 1 0 0 (U (V dM)) aH
abbrev P4:=a p4 oG
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRH:M 1 339 25 0 4550 0 155 1 0 0 22:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRJ:M 1 21 10 0 110 0 8 1 0 0 47:=P rfl
abbrev P5:=b hZ hZ
abbrev P6:=my 10 42 19
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRL:M 1 42 4 0 80 0 20 1 0 0 57:=P rfl
lemma pRM:M 2 4 1 0 0 1 2 1 0 0 61:=R rfl
lemma P7:M 2 4 1 0 2 0 2 1 0 0 62:=R rfl
abbrev P8:=f pRM P7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRN:M 1 21 8 0 88 0 8 1 0 0 63:=P rfl
abbrev P9:=my 8 42 19
abbrev p5:=my 9 42 21
abbrev Qa:=c p5 p5
abbrev z5:=b dV (b zV zV)
abbrev Qb:=g dX z5
abbrev Qc:=my 2 10 2
abbrev z6:=g cF b2
abbrev z7:=g cF z6
abbrev k3:=i xI xI
abbrev p6:=a z7 k3
abbrev Qd:=my 3 22 11
abbrev Qe:=c Qd Qd
abbrev Qf:=my 14 22 8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRQ:M 1 84 12 0 540 0 37 1 0 0 71:=P rfl
lemma pRS:M 2 4 1 0 0 1 2 1 0 0 83:=R rfl
lemma pRT:M 2 4 1 0 2 0 2 1 0 0 84:=R rfl
lemma z8:M 2 4 1 0 2 0 2 1 0 0 85:=R rfl
lemma Qg:M 2 4 1 0 2 0 2 1 0 0 86:=R rfl
lemma pRU:M 2 4 1 0 0 1 2 1 0 0 87:=R rfl
lemma pRV:M 2 4 1 0 2 0 2 1 0 0 88:=R rfl
abbrev h3:=i cR cR
abbrev Qh:=b eY eY
abbrev Qi:=i h3 jC
abbrev Qj:=a (b dR dR) Qi
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pRW:M 1 84 8 0 360 0 37 1 0 0 89:=P rfl
abbrev cI:=h w2 w2
abbrev Qk:=W aT JQ
abbrev Ql:=g eK (h wI wI)
abbrev Qm:=my 8 85 40
abbrev Qn:=my 15 85 40
abbrev Qo:=c (mz 3 42 3) (my 3 42 42)
abbrev fV:=c (mz 3 21 3) (my 3 21 21)
abbrev Qp:=a bM cA
abbrev Qq:=my 3 170 78
abbrev Qr:=my 6 170 78
abbrev Qs:=my 13 170 78
abbrev Qt:=my 25 170 78
lemma qc5:M 2 339 97 5 16469 0 307 1 0 0 0:=K 3 (f (K 2 pRE (s (u (d (d (j pRF (N (V PX))) (N (V zU))) (N (V (c PY PY)))) (s (f (d (d (d (d (j pRG (N (V jF))) (N aZ)) (N (V dT))) (N (V eY))) (N (V p0))) (d (d (d (d vD (N (V wA))) (N (V eE))) (N (V p1))) (N (V (a p1 p1))))) (N (V (e (a p2 p2) (e p2 (a (g h1 (o cE zW)) MU))))))) (N (V (b (e (a (g fU p0) P0) (e P0 (a (e (g fK p3) (a Lm g1)) (g eK z1)))) (g z3 (g z3 (Y 155 0 0 (a (a h2 P2) (a (q (a P3 P3) eL) (a P4 P4))) (U z3))))))))) (j pRH (N (V (my 25 339 157))))) (J 2 (u (d (f (d (d (j pRJ (N (V (my 10 21 10)))) (N (V (b dV P5)))) (N (V (c P6 P6)))) (f (d (j pRL (N (V PX))) (N (V zU))) (f (d (d (d (d P8 (N (V aH))) (N (V (U a1)))) (N (V eL))) (N (V P2))) (d (d (j pRN (N (V (my 8 21 10)))) (N (V P5))) (N (V (c P9 P9))))))) (N (V (a (b Qa (a Qb Qb)) (b (a (b (h (ml 2 21 0 15 14 0) (a (h Qc Qc) cC)) p6) (b Qe (a g0 g0))) (a z5 (c Qf Qf))))))) (s (f (j pRQ (N (V (my 12 84 39)))) (f (d (d (d (d (f (f pRS pRT) (f z8 (f Qg (f pRU pRV)))) (N h3)) (N (V NL))) (N (V Qh))) (N (V (a Qj Qj)))) (j pRW (N (V (my 8 84 39)))))) (N (V (b (b (e (g fU (h z4 z4)) (a (t (my 2 21 13) (e cI Qk)) Ql)) (c Qm Qm)) (c Qn Qn)))))) (N (V (b (b (b (b (e (e Qo (e fV (a Qp bW))) (e Qo (e fV (a gZ bW)))) (c Qq Qq)) (c Qr Qr)) (c Qs Qs)) (c Qt Qt)))))
lemma pR3:M 3 1 2 0 0 3 0 1 2 0 0:=Q rfl
lemma pR4:M 3 1 2 0 0 3 0 1 2 1 0:=Q rfl
abbrev bU:=a aE (a cS eJ)
abbrev fW:=a cU jM
abbrev z9:=a bU bU
abbrev Qu:=a dF aN
abbrev Aa:=e aE vK
abbrev Ab:=a oO cT
abbrev Ac:=a dE aN
abbrev h4:=a Ac Ac
abbrev Ad:=a k1 bL
abbrev Ae:=my 6 169 71
abbrev Af:=my 12 169 71
abbrev Qv:=r bA pN
abbrev Ag:=a (a Qv Qv) (c (mz 6 22 3) (my 6 22 11))
abbrev Ah:=my 6 42 17
abbrev Ai:=h (my 3 9 5) (a wH cR)
abbrev Qw:=h aC aZ
abbrev Aj:=Z 1 0 0 (V (U Qw)) (U (V (U Qw)))
abbrev fX:=a Ai (a Aj Aj)
abbrev Qx:=my 3 21 14
abbrev Ak:=c Qx (mz 3 21 2)
abbrev Qy:=b fX fX
abbrev Qz:=S 3 cS (Z 0 0 3 (V (U aZ)) (V (U yF)))
abbrev QA:=h zR zS
abbrev p7:=h QA QA
abbrev QB:=i p7 p7
abbrev QC:=y (b (c (my 12 42 24) (b Ag Ag)) (b (c (my 6 42 24) Ag) (c Ah (c Ah Ah)))) (F 3 (i (b fX (b fX (b (c Qx Ak) fX))) (b Qy Qy)) (i (b (x (a n6 n6) (y (h aE aE) (y (h cB cB) (L 3 cS Qz)))) (a p7 p7)) (i QB QB)))
abbrev QD:=my 2 42 14
abbrev p8:=h QD QD
abbrev p9:=Y 63 0 0 (q h2 h2) (U (a eX p8))
abbrev QE:=Y 12 0 0 Ai (U (h pM (c pM pM)))
abbrev Al:=c y1 (i k2 (r dW aU))
abbrev QF:=b fX (b fX (a QE (i Al Al)))
abbrev QG:=my 3 43 26
abbrev QH:=a aE (a aZ bK)
abbrev Am:=my 8 43 17
abbrev qA:=r bB aE
abbrev h5:=a bU fV
abbrev QI:=my 3 170 66
abbrev QJ:=my 6 170 66
abbrev An:=y (a (c (my 12 84 42) (b p9 (b p9 p9))) (a (a QF QF) (b (g QG (h QG (a QH jM))) (c Am (c Am Am))))) (C 3 (my 12 170 87) (b (b (e (e (a (e M9 qA) fV) (e fV (a qA bW))) (e h5 (a (a (a jH hA) bW) (c (mz 3 22 3) (my 3 22 22))))) (c QI QI)) (c QJ QJ)))
abbrev Ao:=a b2 dT
abbrev QK:=my 3 84 50
abbrev QL:=c fL (a g1 cO)
abbrev Ap:=a (g oP (h j5 (c j5 j5))) QL
abbrev Aq:=mz 4 10 1
abbrev h6:=h (my 2 42 28) h2
abbrev Ar:=h eF k2
abbrev QM:=a Ar Ar
abbrev qB:=mz 2 43 1
abbrev QN:=h eK eK
abbrev h7:=a dV QN
abbrev qC:=a (a (a b2 QM) eY) (g qB h7)
abbrev QO:=my 3 170 100
abbrev QP:=h (a (e h6 (a (a (a jG bI) cX) z1)) qC) (c QO QO)
abbrev As:=my 3 84 35
abbrev At:=my 4 84 42
abbrev QQ:=c At p9
abbrev k4:=my 7 21 9
abbrev Au:=Z 6 0 0 (U (V (U cW))) kQ
abbrev QR:=r bY jO
abbrev QS:=h Au Au
abbrev Av:=mr 2 22
abbrev QT:=h Av eK
abbrev QU:=a h6 (a Ao z1)
abbrev Aw:=my 5 85 36
abbrev QV:=c Aw (c Aw Aw)
abbrev QW:=my 2 84 34
abbrev k5:=a (h QW QW) z2
abbrev QX:=a (a nW nW) cX
abbrev QY:=a QX QX
abbrev Ax:=my 9 85 35
abbrev QZ:=c Ax (c Ax Ax)
abbrev Q0:=e (c (my 13 169 78) (g k5 (g k5 (g k5 (g k5 (g k5 (a (a QY QY) qC))))))) (b QP (a QZ QZ))
lemma qc6:M 3 339 97 22 16452 0 409 1 2 0 0:=K 7 (K 6 (J 6 (f (f (K 3 (d (d (d (d (d (d pR3 pR4) (N (V (U cB)))) (N (V (U bN)))) (N (V (U bU)))) (N (V (U fW)))) (N (V (U (a z9 (a Qu eD)))))) (N (V (h (n (a (a Aa bU) fW) (e (a (a Ab aN) Ac) (e bU (a (a oO cA) aN)))) (a (a h4 h4) (a fW (a bU (a Ad fB)))))))) (N (V (c Ae (c Ae Ae))))) (N (V (c Af (c Af Af))))) (N (V (y QC QC)))) (N (V (m An An)))) (N (V (k (m (l (e (a (h (a (a Ao Ao) p0) (c QK QK)) (a (a Ap Ap) (a Ap (a (c Aq Je) QL)))) QP) (e (a (g (h As (c As As)) QQ) (a (c (my 7 42 18) (a p6 p6)) (a (c k4 p6) (a (T Au (c (mz 7 7 3) (b cA QR))) (i QS QS))))) (g (a (e p0 (e eY (v (my 2 22 16) QT))) QU) (a QV QV)))) An) (l Q0 Q0))))
lemma pSK:M 1 3 3 0 4 1 0 1 2 0 0:=P rfl
lemma pSL:M 1 3 3 0 4 0 1 1 3 0 0:=P rfl
abbrev Q1:=my 3 21 7
abbrev fY:=c (mz 3 21 1) Q1
abbrev Ay:=c (mz 3 42 1) (my 3 42 14)
abbrev aD:=O 0 cI dG
abbrev h8:=q aD aD
abbrev Q2:=a h8 h8
abbrev Az:=a a5 eC
abbrev Q3:=a Qk dG
abbrev AA:=e h8 (W aD Q3)
abbrev Q4:=r aQ b2
abbrev qD:=a h6 (a fY (a Q4 Q4))
abbrev Q5:=a Mq aO
abbrev Q6:=e fV (a gZ Q5)
abbrev Q7:=e h5 (e bU (a gZ n2))
abbrev qE:=n (e (a z9 h5) (e z9 Q6)) (e Q7 Q7)
abbrev AB:=W aT jD
abbrev Q8:=q AB cY
abbrev Q9:=e (e Q2 AA) (a (e h8 (W aD Q8)) (a h8 (a (a a5 n0) fI)))
abbrev Ra:=k Q9 Q9
abbrev Rb:=a dR bJ
abbrev Rc:=a (a Ay (a Rb Rb)) (a h6 (a (a b2 L1) (a p3 bJ)))
abbrev Rd:=g eT bC
abbrev Re:=e Rc (a (e Ay (e fY (a (a Rd eB) cX))) qD)
abbrev Rf:=l Re Re
abbrev Rg:=my 6 169 45
abbrev Rh:=my 2 12 2
abbrev fZ:=a cF (h Rh Rh)
abbrev Ri:=my 2 43 12
abbrev AC:=a (a pY fZ) (h Ri Ri)
abbrev Rj:=my 2 85 20
abbrev qF:=a AC (h Rj Rj)
abbrev AD:=a (c Rg Rg) (g qF (h qF qF))
abbrev Rk:=B 6 AD (m qE qE)
abbrev Rl:=my 2 169 45
abbrev Rm:=D 4 (a (h Rl Rl) qF) Ra
abbrev Rn:=w Rm Rm
abbrev Ro:=my 2 84 23
abbrev qG:=g fZ fY
abbrev k6:=h nL nL
abbrev Rp:=e (g (a (h Ro Ro) AC) Rc) (a (e (a qG qG) (e qG (a (G 1 k6 nT) eE))) (g AC qD))
lemma qc7:M 2 339 97 47 16427 0 128 1 2 0 0:=K 21 (K 12 (K 4 (K 7 (J 2 (f (s (d (d (d (d (j pSK pSL) (N (V eB))) (N (V bJ))) (N (V fY))) (N (V h6))) (N (V (e Ay (e fY (g Av QN)))))) (N (V (a Q2 (a h8 (a Az fI)))))) (N (V (b (e AA AA) (a qD qD))))) (N (V (w qE Ra)))) (N (V (k Rf Rf)))) (N (V (B 6 Rk Rk)))) (N (V (B 5 (B 8 Rn Rn) (m (l Rp Rp) (m AD (b qE AD))))))
lemma pSP:M 2 4 1 0 2 0 2 1 0 0 3:=R rfl
lemma pSQ:M 2 4 1 0 0 1 2 1 0 0 4:=R rfl
lemma Rq:M 2 4 1 0 2 0 2 1 0 0 6:=R rfl
lemma Rr:M 2 4 1 0 2 0 2 1 0 0 8:=R rfl
lemma Rs:M 2 4 1 0 0 1 2 1 0 0 9:=R rfl
abbrev Rt:=f Rs HH
lemma Ru:M 2 4 1 0 2 0 2 1 0 0 11:=R rfl
lemma pSR:M 2 4 1 0 0 1 2 1 0 0 12:=R rfl
lemma pSS:M 2 4 1 0 2 0 2 1 0 0 13:=R rfl
abbrev Rv:=f pSR pSS
abbrev Rw:=f Ru Rv
lemma pST:M 2 4 1 0 0 1 2 1 0 0 17:=R rfl
abbrev Rx:=my 2 7 1
lemma pSU:M 1 3 3 0 3 0 0 1 0 0 19:=P rfl
lemma pSV:M 1 2 2 0 0 0 0 1 0 0 22:=P rfl
lemma pSW:M 1 3 3 0 3 0 0 1 0 0 24:=P rfl
lemma pSX:M 1 2 8 0 0 0 0 1 0 0 27:=P rfl
abbrev Ry:=mz 2 8 2
abbrev Rz:=my 4 8 0
lemma RA:M 2 4 1 0 2 0 2 1 0 0 35:=R rfl
lemma pSY:M 2 4 1 0 0 1 2 1 0 0 36:=R rfl
lemma pSZ:M 2 4 1 0 2 0 2 1 0 0 37:=R rfl
lemma RB:M 2 4 1 0 2 0 2 1 0 0 38:=R rfl
lemma pS0:M 2 4 1 0 2 0 2 1 0 0 39:=R rfl
lemma pS1:M 2 4 1 0 2 0 2 1 0 0 40:=R rfl
lemma pS2:M 2 4 1 0 0 1 2 1 0 0 41:=R rfl
lemma pS3:M 2 4 1 0 2 0 2 1 0 0 42:=R rfl
lemma pS4:M 1 4 2 0 4 0 0 1 0 0 43:=P rfl
lemma pS5:M 1 4 2 0 4 0 0 1 0 0 45:=P rfl
lemma RC:M 2 4 1 0 2 0 2 1 0 0 47:=R rfl
lemma AE:M 2 4 1 0 2 0 2 1 0 0 48:=R rfl
lemma pS6:M 2 4 1 0 0 1 2 1 0 0 49:=R rfl
lemma RD:M 2 4 1 0 2 0 2 1 0 0 50:=R rfl
lemma pS7:M 2 4 1 0 2 0 2 1 0 0 51:=R rfl
lemma RE:M 2 4 1 0 0 1 2 1 0 0 52:=R rfl
lemma pS8:M 2 4 1 0 2 0 2 1 0 0 53:=R rfl
abbrev RF:=f pS7 (f RE pS8)
lemma pS9:M 2 4 1 0 2 0 2 1 0 0 54:=R rfl
lemma RG:M 2 4 1 0 0 1 2 1 0 0 55:=R rfl
lemma pTA:M 2 4 1 0 2 0 2 1 0 0 56:=R rfl
lemma pTB:M 2 4 1 0 0 1 2 1 0 0 57:=R rfl
lemma pTC:M 2 4 1 0 2 0 2 1 0 0 58:=R rfl
lemma pTD:M 2 4 1 0 2 0 2 1 0 0 59:=R rfl
lemma pTE:M 2 4 1 0 2 0 2 1 0 0 60:=R rfl
lemma pTF:M 2 4 1 0 0 1 2 1 0 0 63:=R rfl
lemma AF:M 2 4 1 0 0 1 2 1 0 0 64:=R rfl
lemma RH:M 2 4 1 0 2 0 2 1 0 0 65:=R rfl
lemma pTG:M 1 2 2 0 0 0 0 1 0 0 66:=P rfl
abbrev RI:=my 2 11 0
abbrev eZ:=a y9 (a bA (h RI RI))
abbrev RJ:=my 4 65 11
abbrev RK:=mz 3 17 1
abbrev RL:=a eV (a a6 (O 0 a4 bQ))
abbrev RM:=h RL RL
abbrev RN:=my 2 21 15
abbrev AG:=a a5 dG
abbrev qH:=g RN (g RN AG)
abbrev RO:=b qH qH
abbrev RP:=b RO RO
abbrev h9:=b dL dL
abbrev AH:=r aR fG
abbrev RQ:=r aR AH
abbrev AI:=r aR RQ
abbrev RR:=my 8 21 6
abbrev RS:=my 17 21 6
abbrev pTH:=s (s (d (u (f (d (f (f (f pSP (f pSQ G6)) (f Rq (f G8 (f Rr Rt)))) (f Rw (f u9 (f HJ (f vA (f pST HL)))))) (N (U (a (h Rx Rx) cF)))) (f (d (f (j pSU (N (V aC))) (f (d (j pSV (N (V aB))) (N (U (V aA)))) (j pSW (N (V aC))))) (N (g dS zA))) (d (j pSX (N Ry)) (N (c Rz Rz))))) (d (u (f (f (f RA (f pSY pSZ)) (f RB (f pS0 (f pS1 (f pS2 pS3))))) (f (j pS4 (N (V aS))) (f (j pS5 (N (V aS))) (f RC (f AE (f pS6 RD)))))) (u (f RF (f pS9 (f RG (f pTA (f pTB pTC))))) (u (f pTD (f pTE P8)) (u pTF (u AF (u RH (d (s (j pTG (N (V aB))) (N (U eA))) (N (U aA))))))))) (N (U eZ)))) (N (c RJ RJ))) (N (b (e OZ (a (a yD OW) (c RK RK))) (b RM RM)))) (N (e (i RP RP) (i (b (e h9 (p AI (i (r dN fQ) jE))) (c RR RR)) (c RS RS))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pTI:M 1 6 33 0 132 0 0 1 0 0 68:=P rfl
abbrev AJ:=my 6 33 11
abbrev iA:=a a6 (a a4 bQ)
abbrev AK:=h iA iA
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pTJ:M 1 6 33 0 132 0 0 1 0 0 101:=P rfl
abbrev AL:=h eZ iA
abbrev a7:=h bT bT
abbrev AM:=e a6 (a hJ a7)
abbrev k7:=a dE dE
abbrev RT:=a a2 k7
abbrev RU:=g iA RT
abbrev RV:=g eZ RT
abbrev RW:=a RV RV
abbrev RX:=g eZ AK
abbrev k8:=i aU aU
abbrev RY:=a (a (a k8 k8) (a g7 (c (mz 5 9 5) (my 5 9 9)))) RU
abbrev iB:=i fF fF
abbrev RZ:=i iB hP
abbrev R0:=i RZ RZ
abbrev R1:=a aU yV
abbrev AN:=b R1 R1
abbrev R2:=l (b RY RY) (e (a R0 R0) (e (i AN AN) (p AN (i (o (g eT bI) fG) (i yV cE)))))
abbrev c5:=my 2 21 14
abbrev iC:=b aD aD
abbrev qI:=b aD iC
abbrev qJ:=g c5 (g c5 qI)
abbrev R3:=my 17 21 7
abbrev R4:=i fJ fJ
abbrev qK:=r aR n4
abbrev R5:=o bI qK
abbrev R6:=a qK R5
abbrev R7:=my 5 33 6
abbrev qL:=q vS a9
abbrev AO:=W a3 qL
abbrev R8:=a a6 (a j7 a7)
abbrev AP:=g dX p2
abbrev R9:=b AP AP
abbrev Sa:=my 16 85 29
abbrev f0:=g c5 Ak
abbrev AQ:=a f0 f0
abbrev qM:=b AQ AQ
abbrev k9:=b f0 f0
abbrev qN:=my 2 8 6
abbrev AR:=t cH (v qN hG)
abbrev Sb:=e k9 (a (i AR oW) pI)
abbrev Sc:=e qM Sb
abbrev qO:=g c5 f0
abbrev qP:=g c5 (g c5 (g c5 qO))
abbrev Sd:=a qP qP
abbrev AS:=b Sd Sd
abbrev Se:=my 8 43 15
abbrev Sf:=my 8 85 29
abbrev AT:=W cI h1
abbrev Sg:=e aD Q8
abbrev AU:=a qI qI
abbrev Sh:=o jR (b dP dP)
abbrev AV:=k (e AS (b Sb (c Se Se))) (k (c Sf Sf) (b (z (my 2 85 56) (e (a AT aD) Sg)) (a AU (a qI (a Sh Sh)))))
abbrev Si:=my 16 85 28
abbrev Sj:=i oD bV
abbrev Sk:=a Sj n7
abbrev qQ:=b dG dG
abbrev Sl:=my 4 22 7
abbrev Sm:=e k9 (b (a Sk qQ) (c Sl Sl))
abbrev Sn:=e qM Sm
abbrev So:=my 8 43 14
abbrev Sp:=my 8 85 28
abbrev AW:=W cI AB
abbrev Sq:=a AW aD
abbrev Sr:=a cS hA
abbrev qR:=a Sr fC
abbrev Ss:=b fI (b fI fI)
abbrev AX:=k (e AS (b Sm (c So So))) (k (c Sp Sp) (b (z (my 2 85 57) (e Sq (e aD (a h1 dG)))) (a AU (a (b qR qR) Ss))))
abbrev St:=F 6 (m (k (c Si Si) (l Sn Sn)) AX) (m AX AX)
lemma qc8:M 2 339 131 44 22148 0 180 1 0 0 3:=J 22 (J 11 (J 5 (K 3 pTH (s (u (s (d (j pTI (N AJ)) (N (h eZ eZ))) (N (b (e bO (e bK Ab)) (b AK AK)))) (s (d (j pTJ (N AJ)) (N AL)) (N (b (h AM iA) (g eZ RU))))) (N (l (b RW RW) (b (g (a AM iA) (c (mz 3 66 1) (my 3 66 22))) (a RX RX)))))) (N (y (l R2 R2) (p (F 2 (i (b qJ qJ) (c R3 R3)) (k (a (i (g fK (b p3 p3)) R4) (b R6 R6)) (k (c R7 R7) (g (e o7 (W a4 AO)) (h R8 R8))))) (i (b (b (h AM eZ) (c AJ (mz 6 33 2))) (b (c (mz 3 33 1) (my 3 33 11)) (b AL AL))) (i (b p1 (b eY (g dX Qh))) R9)))))) (N (F 6 (m (k (c Sa Sa) (l Sc Sc)) AV) (m AV AV)))) (N (V (F 11 St St)))
abbrev qS:=my 7 21 10
abbrev Su:=c qS (c qS qS)
abbrev qT:=mz 4 4 3
abbrev Sv:=c qT qT
abbrev lA:=mz 5 5 1
abbrev AY:=c lA lA
abbrev Sw:=T (Z 12 0 0 (U (V (U o9))) (h Sv Sv)) (X 20 0 0 (V lA) (c lA AY))
abbrev qU:=my 3 6 3
abbrev AZ:=h (r cQ aU) (g qU (h qU Ar))
abbrev A0:=my 7 21 11
abbrev Sx:=c A0 A0
abbrev A1:=c Sx Sx
abbrev Sy:=h A1 A1
abbrev qV:=i (g (h qS (c Su Su)) (h (g f0 (a Sw (a AZ AZ))) (c A0 A1))) (b Sy Sy)
abbrev qW:=i qV qV
abbrev Sz:=my 5 22 11
abbrev SA:=my 10 22 11
abbrev SB:=o nH (i cC (b eE eE))
abbrev SC:=my 5 11 5
abbrev SD:=c SC SC
abbrev SE:=c SD SD
abbrev SF:=h SE SE
abbrev SG:=i SF SF
abbrev SH:=a SG SG
abbrev SI:=my 3 10 5
abbrev SJ:=i fG fG
abbrev SK:=a (Z 0 0 1 (V dM) (U oI)) aH
abbrev SM:=my 2 12 4
abbrev A2:=g fE nY
abbrev SN:=i A2 A2
abbrev A3:=a SN SN
abbrev SO:=my 8 22 9
abbrev SP:=my 16 22 9
abbrev SQ:=my 5 11 6
abbrev SR:=c SQ SQ
abbrev SS:=c SR SR
abbrev SU:=h SS SS
abbrev SV:=i SU SU
abbrev SW:=a SV SV
abbrev SX:=e qW (p qV (c (i (b (e (b (c SI SI) SJ) (b (h SK (h SM SM)) A3)) (c SO SO)) (c SP SP)) (b SW SW)))
abbrev SY:=n (e (a qW qW) (e qW (p qV (c (i (b (g Av (c Sz Sz)) (c SA SA)) (i SB SB)) (b SH SH))))) (e SX SX)
abbrev A4:=a h0 h0
abbrev SZ:=a A4 A4
abbrev S0:=c (my 7 84 48) SZ
abbrev S1:=c k4 (c k4 k4)
abbrev S2:=h h0 (h k4 (c S1 S1))
abbrev S3:=a S2 S2
abbrev A5:=my 15 85 44
abbrev A6:=my 9 21 7
abbrev S4:=c (mz 9 21 3) A6
abbrev S5:=b dV AP
abbrev S6:=b h7 h7
abbrev S7:=c A5 A5
abbrev S8:=my 5 22 6
abbrev S9:=e SZ (e A4 (e h0 (g QT (c S8 S8))))
abbrev Ta:=c At At
abbrev Tb:=my 2 43 15
abbrev A7:=a eX (h Tb Tb)
abbrev qX:=g A7 QU
abbrev A8:=my 5 85 41
abbrev Tc:=c A8 A8
abbrev Td:=g qX (h A8 (c Tc Tc))
abbrev Te:=h (C 1 S9 S9) (a (c (my 7 84 45) (g QQ (h Ta Ta))) Td)
abbrev Tf:=my 5 170 85
abbrev A9:=mz 2 85 1
abbrev iD:=a (h fU fU) h7
abbrev Ba:=b iD iD
abbrev Bb:=b Ba Ba
abbrev Tg:=g A9 Bb
abbrev Th:=b (g A9 iD) (b Bb Bb)
abbrev Bc:=my 5 85 39
abbrev Ti:=c Bc Bc
abbrev f1:=my 5 170 87
abbrev lB:=a dI dI
abbrev Tj:=v eT eT
abbrev Bd:=g zT (g (mz 2 22 2) jM)
abbrev pTX:=D 5 f1 (D 5 f1 (D 5 f1 (E 5 f1 (C 5 f1 (C 5 f1 (A 5 (a (a (r aR dI) lB) (a lB lB)) (a (a (A 5 k8 (G 5 aU (G 5 bC (D 4 eT (k Tj Tj))))) Bd) (a Bd Bd))))))))
abbrev Tk:=my 14 21 8
abbrev Tl:=my 14 43 19
abbrev Tm:=b iD Ba
abbrev Be:=my 17 170 85
abbrev Tn:=a qH qH
abbrev To:=e (a Tn Tn) (e AQ (e f0 (t (my 2 22 17) (a (a (t dD nD) o0) Nx))))
abbrev Tp:=my 5 169 77
abbrev Tq:=c Tp Tp
abbrev Tr:=c Tq Tq
abbrev Ts:=c p5 Qa
abbrev Tt:=c p5 (c Ts Ts)
abbrev qY:=my 9 85 38
abbrev Tu:=c qY (c qY qY)
abbrev Tv:=i QR g7
abbrev Tw:=a (c Tv Tv) (c k3 k3)
abbrev qZ:=my 9 21 10
abbrev Tx:=c qZ (c qZ qZ)
abbrev Ty:=b (h Tw Tw) (c qZ (c Tx Tx))
abbrev Tz:=i b0 b0
abbrev TA:=my 9 43 17
abbrev TB:=c TA TA
abbrev Bf:=my 17 43 22
abbrev TC:=c Bf Bf
abbrev TD:=e (a Ty Ty) (c (b (e k9 (a (i AR Tz) pI)) TB) (c Bf (c TC TC)))
abbrev TE:=n (b (c (l To To) (h Tr Tr)) (a (a Tt Tt) (c qY (c Tu Tu)))) (e TD TD)
abbrev pTZ:=B 11 (B 9 SY (A 5 (w (a (g (c S0 S0) (a S3 S3)) (c (c A5 (a (a (b (h fZ fZ) (g fZ S4)) (b hZ S5)) (b S6 (b h7 (g qB (g qB (g qB (b h7 S6)))))))) (c S7 S7))) (k Te Te)) (C 5 (b (b (c Tf Tf) (a Tg Tg)) (a Th Th)) (b (B 5 (a Td (h (g z2 qC) (h Bc (c Ti Ti)))) (D 5 f1 pTX)) (c (a (b qC (a (a z5 (c Tk Tk)) (c Tl Tl))) (b iD (g A9 (b iD (b Tm Tm))))) (c Be (c Be Be))))))) (B 8 SY (w TE TE))
lemma qc9:Aug 7 339 131 23 22169 0 1105:=(V pTZ)
abbrev q0:=a cB cB
abbrev Bg:=a q0 bW
abbrev TF:=b Bg Bg
abbrev TG:=my 8 42 13
abbrev TH:=my 16 42 13
abbrev TI:=b (b (b (a (e a5 h1) aD) (a TF TF)) (c TG TG)) (c TH TH)
abbrev TJ:=g c5 iC
abbrev TK:=my 8 84 26
abbrev TL:=my 8 10 4
abbrev TM:=g fZ (g fZ bU)
abbrev TN:=a (i (p (c TL TL) (b (a nP fF) (o bI jY))) (i NM NN)) (b TM (b fY TM))
abbrev TO:=my 16 85 27
abbrev TP:=my 4 22 6
abbrev TQ:=e k9 (b (a Sk wW) (c TP TP))
abbrev TR:=e qM TQ
abbrev TS:=my 8 43 13
abbrev TT:=my 8 85 27
abbrev TU:=a Ad bW
abbrev TV:=my 16 85 30
abbrev Bh:=r cD pU
abbrev TW:=my 4 5 2
abbrev TX:=i Bh (c TW TW)
abbrev TY:=e qM (e k9 (a (i TX j1) pI))
abbrev iE:=my 2 85 55
abbrev Bi:=a aD aD
abbrev TZ:=a jW jW
abbrev T0:=g iE (g iE (g iE (a Bi (a aD TZ))))
abbrev Bj:=g iE (g iE (g iE T0))
abbrev T1:=e (c (my 4 10 10) (mz 4 10 4)) (e g3 (g cM fA))
abbrev q1:=e aD (q h1 cY)
abbrev T2:=m (k (c TV TV) (l TY TY)) (m (b Bj Bj) (m Bj (b (n (a T1 iC) (l q1 q1)) T0)))
abbrev T3:=my 2 339 113
abbrev T4:=a Aa fV
abbrev Bk:=a (e Bi q1) (a Bi (a (a a5 cY) fI))
abbrev T5:=D 6 (h T3 T3) (y (b (n (a T4 h5) (e T4 Q6)) (a (a h5 (a qR qR)) (a h5 (a bU (a n2 bW))))) (k Bk (l Bk Bk)))
abbrev T6:=my 17 339 113
abbrev T7:=b (B 6 T5 T5) (c T6 T6)
lemma qdA:Aug 2 339 131 44 22148 0 182:=(V (B 24 (A 10 (A 5 (m (e TI TI) (k (b (a (e (a eN eN) (e eN (i (i (g cM hC) b0) eM))) (b h6 (a TJ TJ))) (c TK TK)) (e TN TN))) (m (k (c TO TO) (l TR TR)) (k (e AS (b TQ (c TS TS))) (k (c TT TT) (b (z (my 2 85 58) (e (a (e a5 AB) aD) (e aD Q3))) (a AU (a (b TU TU) Ss))))))) (A 5 T2 T2)) (B 12 T7 T7)))
abbrev T8:=my 4 42 14
abbrev q2:=g c5 qP
abbrev q3:=a q2 q2
abbrev T9:=my 6 42 14
abbrev Ua:=g pY qP
abbrev Ub:=a qO qO
abbrev q4:=b (b (b (h (W zZ (W a1 SK)) p8) Ub) q3) (b q3 q3)
abbrev Bl:=p q4 q4
abbrev Uc:=c A6 A6
abbrev Ud:=my 18 21 7
abbrev Ue:=i (b qJ Uc) (c Ud Ud)
abbrev Uf:=i Ue Ue
abbrev q5:=g c5 (c (my 6 21 14) (mz 6 21 4))
abbrev Ug:=g pY q5
abbrev Bm:=a Ug Ug
abbrev Uh:=my 18 42 14
abbrev Ui:=my 2 17 1
abbrev Uj:=my 2 9 0
abbrev Uk:=h Uj Uj
abbrev q6:=a cF Uk
abbrev Bn:=a (a dP aE) aL
abbrev Ul:=g (a (h Ui Ui) q6) Bn
abbrev Um:=my 2 18 0
abbrev Un:=h Um Um
abbrev f2:=a (a eR Uk) Un
abbrev Bo:=a cN j0
abbrev lC:=a j0 Bo
abbrev iF:=a (g (my 2 18 15) k7) lC
abbrev lD:=b iF iF
abbrev Bp:=g f2 lD
abbrev q7:=my 2 143 127
abbrev dY:=a bQ bQ
abbrev lE:=a (a j2 cI) dY
abbrev Uo:=q dN aT
abbrev Bq:=a (a Uo a7) dY
abbrev Up:=e lE Bq
abbrev Uq:=q Uo a7
abbrev Br:=mz 2 18 1
abbrev e0:=h Br Br
abbrev f3:=a bQ a7
abbrev aW:=a dY f3
abbrev Ur:=a (a Uq e0) aW
abbrev lF:=h aW aW
abbrev q8:=g aW lF
abbrev Us:=k (a (a (b Ul Ul) Bp) (a Bp Bp)) (b (z q7 (z q7 (E 2 q7 (e Up Ur)))) (a (a (b Bn Bn) q8) (a q8 q8)))
abbrev iG:=my 2 573 507
abbrev q9:=q aQ aK
abbrev Ut:=a q9 q9
abbrev Uu:=a lE (a Ut Ut)
abbrev Uv:=a (q (a dN aT) a7) e0
abbrev Bs:=a Uv aW
abbrev rA:=e Uu Bs
abbrev lG:=a aW aW
abbrev a8:=a Uu lG
abbrev Uw:=a rA a8
abbrev lH:=q a3 aT
abbrev rB:=a (a (a (O 0 a4 lH) e0) aW) lG
abbrev Ux:=e a8 (a Ur lG)
abbrev rC:=a a8 a8
abbrev lI:=a f3 f3
abbrev Bt:=a rC (a a8 (a lG (a aW lI)))
abbrev rD:=e (a lE aW) Bs
abbrev Uy:=q AO a7
abbrev Uz:=E 2 iG (e (a rD a8) (e a8 (a (a (a Uy e0) aW) lG)))
abbrev UA:=w (b (x iG (n (h Uw (a a8 rB)) (v Ux Ux))) (g iG (g iG (h iG Bt)))) (w (g iG (h Bt Bt)) (k Uz Uz))
abbrev UB:=my 3 1145 131
abbrev Bu:=a Uw rC
abbrev dZ:=a k7 k7
abbrev rE:=a (a kL cU) dZ
abbrev UC:=a (a (a kB q0) aL) dZ
abbrev iH:=c (mz 3 9 3) (my 3 9 9)
abbrev f4:=a (a (a (a aO iH) aL) (a aL aL)) (a dZ dZ)
abbrev UD:=a (a (a Ab dE) aL) dZ
abbrev UE:=e rE UD
abbrev Bv:=a f4 f4
abbrev UF:=a pR aE
abbrev UG:=a UF UF
abbrev UH:=a UG UG
abbrev Bw:=y (z Bu (v Bu Bu)) (b (n (a (e rE UC) f4) (e UE (a UC (a (a aL k7) dZ)))) (a Bv (a f4 (a UH UH))))
abbrev UI:=B 12 (B 6 (c UB UB) Bw) (B 6 Bw Bw)
abbrev UJ:=a (a n4 jT) IN
abbrev UK:=b lF lF
abbrev Bx:=g aW UK
abbrev UM:=my 5 143 16
abbrev rF:=k (a (a (b UJ UJ) Bx) (a Bx Bx)) (k (c UM UM) (z rB (v rA rA)))
abbrev UN:=k rF rF
abbrev UO:=my 2 17 2
abbrev UP:=a (a aO nV) aL
abbrev By:=b eG eG
abbrev Bz:=g cV By
abbrev rG:=b dH dH
abbrev BA:=g bD jS
abbrev UQ:=my 9 22 10
abbrev UR:=my 18 22 10
abbrev US:=h Bq aW
abbrev f5:=g aW iF
abbrev BB:=b f5 f5
abbrev UT:=b (b US q8) BB
abbrev UU:=h rB rB
abbrev UV:=b (v q7 rA) (b UU UU)
abbrev rH:=o bP hE
abbrev rI:=b aE Ox
abbrev UW:=b rE rE
abbrev UX:=a xC xC
abbrev UY:=a fJ fJ
abbrev BC:=a (a pF UX) (a UY UY)
abbrev lJ:=mz 2 17 1
abbrev UZ:=my 4 35 3
abbrev U0:=b iF lD
abbrev U1:=g f2 lF
abbrev U2:=p (b lD U0) (b (b US U1) U0)
abbrev U3:=n (k (b (a (a (o rH rI) (a rI rI)) (c (mz 9 36 3) (my 9 36 12))) (b UW UW)) (k (b BC BC) (k BC (g (e (e (h lJ lJ) Uq) Uv) (a (c UZ UZ) (h f2 f2)))))) (p U2 U2)
abbrev U4:=my 2 71 9
abbrev U5:=my 2 36 3
abbrev lK:=a (h U4 U4) (a f2 (h U5 U5))
abbrev iI:=g lK f4
abbrev U6:=e Up Bs
abbrev U7:=g lK (g a8 f4)
abbrev U8:=b (k iI (g U6 f4)) (g a8 (g a8 U7))
abbrev U9:=my 2 286 253
abbrev Va:=h rC rC
abbrev Vb:=a bM bP
abbrev Vc:=e rD rD
abbrev Vd:=g Vc Bv
abbrev Ve:=h a8 a8
abbrev Vf:=g lK Ve
abbrev BD:=B 9 (A 4 U3 U3) (B 5 (n U8 U8) (k (m (g U9 Va) (b (e (e (e UP (a (a Vb dE) aL)) UD) UE) Bv)) (b Vd (a Vf Vf))))
abbrev Vg:=a (a (a qL aT) cY) aD
abbrev Vh:=e Vg (e aD (a Nj cY))
abbrev Vi:=my 6 85 34
abbrev Vj:=c Vi Vi
abbrev f6:=my 2 85 51
abbrev rJ:=h dX dX
abbrev cJ:=a aD rJ
abbrev lL:=q (a eW eW) cY
abbrev Vk:=a cJ (a lL TZ)
abbrev Vl:=g f6 (g f6 (g f6 Vk))
abbrev BE:=g f6 (g f6 (g f6 (g f6 Vl)))
abbrev Vm:=my 3 85 34
abbrev Vn:=my 18 85 34
abbrev rK:=k (c Vn Vn) (k BE (b (k Vk Vh) Vl))
abbrev Vo:=k rK rK
abbrev BF:=g fK cI
abbrev Vp:=b BF (i AH AH)
abbrev rL:=my 2 9 6
abbrev Vq:=g rL (g rL Kh)
abbrev Vr:=my 5 6 2
abbrev Vs:=c Vr Vr
abbrev BG:=g bT dR
abbrev Vt:=g bT BG
abbrev Vu:=g bT Vt
abbrev Vv:=my 18 21 8
abbrev BH:=h cF cF
abbrev lM:=b dE dE
abbrev Vw:=i lM lM
abbrev Vx:=o (b BH fJ) Vw
abbrev Vy:=b Vx Vx
abbrev Vz:=c (my 9 21 14) (mz 9 21 6)
abbrev VA:=b Uc Vz
abbrev VB:=t rL AO
abbrev BI:=b bQ bQ
abbrev BJ:=b BI BI
abbrev VC:=my 9 11 5
abbrev VD:=e VA (i (i (i VB BJ) (c VC VC)) (i kK kK))
abbrev pUC:=J 68 (J 36 (K 14 (K 7 (K 3 (K 2 (u (f (f (f (f (s (d (d OI (N (V cH))) (N (V (U a1)))) (N (V (U (W a1 vF))))) (N (V (U p8)))) (N (V (c T8 T8)))) (N (V q3))) (N (V (b (g h2 (c T9 T9)) (a Ua Ua))))) (N (V q4))) (N Bl)) (N (n (p Uf (b (b (b (Y 27 1 0 Sq (U p8)) Ub) Bm) (c Uh Uh))) Bl))) (N (y (k Us Us) (n (p Uf q4) Bl)))) (N (B 7 UA UA))) (N (B 18 UI UI))) (N (A 34 (A 17 (B 9 (A 4 UN UN) (B 5 (n rF rF) (n (n (e (b (g lE (g (a (h UO UO) q6) (g lE UP))) (a (i By (b eG (b Bz Bz))) (i (g cV (b eG By)) (b rG rG)))) (i (b (a (i Jb (b nV nV)) (g bD (g bD (g bD BA)))) (c UQ UQ)) (c UR UR))) (e UT UT)) (l UV UV)))) BD) (A 17 BD (A 9 (F 4 (k (b (b (b Vh Vj) BE) (b Vj (b (c Vm Vm) BE))) rK) Vo) (F 4 (k (n (i (i (p (i Vp Vp) (l (a Vq Vq) (a (i IU Vs) Vu))) (c Vv Vv)) (i Vy Vy)) (l VD VD)) rK) Vo)))))
abbrev rM:=h lK a8
abbrev VE:=k iI (g U6 Ve)
abbrev VF:=k (b iI iI) VE
abbrev VG:=b (h rD a8) U7
abbrev VH:=k (k (g lK (b rM rM)) VE) (l VG VG)
abbrev VI:=my 8 170 65
abbrev VJ:=my 4 170 65
abbrev VK:=a cJ (a aD (a n0 n0))
abbrev VL:=e cJ q1
abbrev VM:=e VL VL
abbrev VN:=g A7 (g A7 qX)
abbrev VO:=my 2 170 65
abbrev VP:=my 5 43 15
abbrev VQ:=my 9 43 15
abbrev VR:=e (a (b h0 S5) (b q2 q2)) (b (b (e iC (a (a Sj jE) (c (my 4 11 11) (mz 4 11 4)))) (c VP VP)) (c VQ VQ))
abbrev rN:=l VR VR
abbrev VS:=k rN rN
abbrev VT:=B 8 (w (k (k (c VI VI) (k (c VJ VJ) (k (a VK VK) (z (my 2 170 105) VM)))) (k (a VN VN) (b (z (h VO VO) VM) (a qX qX)))) (n rN rN)) (A 4 VS VS)
abbrev VU:=my 17 85 33
abbrev VV:=my 5 21 8
abbrev VW:=e Bm (a (b T1 (c VV VV)) (b Qe (a BA BA)))
abbrev VX:=l VW VW
abbrev VY:=my 18 85 33
abbrev rO:=k (c VY VY) VX
abbrev VZ:=k rO rO
abbrev BK:=F 4 (k (k (c VU VU) VX) rO) VZ
abbrev V0:=a rH rH
abbrev V1:=h bQ bQ
abbrev f7:=b V1 V1
abbrev V2:=i b2 f7
abbrev V3:=i V2 V2
abbrev V4:=mz 9 9 3
abbrev V5:=a (X 54 0 0 (V V4) V4) Vw
abbrev V6:=b V5 V5
abbrev BL:=T cD w3
abbrev iJ:=b eW eW
abbrev V7:=b (e Vz (a (i (a BL iJ) (c (my 6 9 6) (mz 6 9 4))) Kk)) TB
abbrev V8:=my 17 85 32
abbrev V9:=a Bh n7
abbrev Wa:=my 5 43 18
abbrev Wb:=e Bm (b (e (c (my 4 21 21) (mz 4 21 4)) (a V9 qQ)) (c Wa Wa))
abbrev Wc:=l Wb Wb
abbrev Wd:=my 18 85 32
abbrev BM:=k (c Wd Wd) Wc
abbrev rP:=k BM BM
abbrev We:=F 4 (k (k (c V8 V8) Wc) BM) rP
abbrev Wf:=my 10 85 32
abbrev Wg:=my 9 85 32
abbrev Wh:=my 2 85 53
abbrev BN:=e cJ Sg
abbrev Wi:=a S4 (a kK kK)
abbrev Wj:=my 7 85 32
abbrev Wk:=b BN (c Wj Wj)
lemma qdB:M 2 339 1145 262 193748 0 0 0 0 0 0:=J 130 pUC (N (A 65 (A 32 (B 16 BD (B 8 (w (k (k (a iI iI) Vd) (k (g U9 (a rM rM)) (g Vc Va))) (n VF VF)) (A 4 VH VH))) (F 16 VT VT)) (B 32 (A 17 (A 8 BK BK) (A 9 BK (F 4 (k (n (i (b (b (g (a Uy dY) dZ) (a V0 V0)) (a V3 V3)) (i V6 V6)) (l V7 V7)) rO) VZ))) (A 16 (A 8 We We) (A 8 (F 4 (k (k (b (a (a q5 q5) (a q5 (b eL (a jS jS)))) (c Wf Wf)) (k (c Wg Wg) (k (g Wh (a (c (my 3 42 28) (mz 3 42 2)) (a Ak Ql))) (z Wh (l BN BN))))) (k (a (a R9 VA) (b Wi Wi)) (l Wk Wk))) rP) (F 4 rP rP))))))
lemma pUM:M 1 6 3 0 6 0 0 1 0 6 0:=P rfl
lemma pUN:M 2 1 4 0 2 2 0 1 0 13 0:=Q rfl
lemma pUO:M 2 1 4 0 0 2 1 1 0 16 0:=Q rfl
lemma pUP:M 1 6 3 0 6 0 0 1 0 18 0:=P rfl
lemma pUQ:M 2 4 1 0 0 1 2 1 0 0 7:=R rfl
abbrev Wl:=f pUQ Rr
lemma Wm:M 2 4 1 0 0 1 2 1 0 0 10:=R rfl
abbrev rQ:=r aH jC
lemma pUR:M 2 1 4 0 0 2 1 1 0 24 0:=Q rfl
lemma pUS:M 2 1 4 0 2 2 0 1 0 25 0:=Q rfl
lemma pUT:M 2 1 4 0 0 2 1 1 0 26 0:=Q rfl
lemma pUU:M 2 1 4 0 2 2 0 1 0 27 0:=Q rfl
lemma pUV:M 2 1 4 0 0 2 1 1 0 28 0:=Q rfl
lemma pUW:M 2 1 4 0 0 2 1 1 0 30 0:=Q rfl
lemma pUX:M 2 1 4 0 0 2 1 1 0 34 0:=Q rfl
lemma pUY:M 2 1 4 0 2 2 0 1 0 35 0:=Q rfl
lemma pUZ:M 2 1 4 0 0 2 1 1 0 36 0:=Q rfl
lemma pU0:M 2 1 4 0 2 2 0 1 0 37 0:=Q rfl
lemma pU1:M 2 1 4 0 0 2 1 1 0 38 0:=Q rfl
lemma pU2:M 2 1 4 0 2 2 0 1 0 39 0:=Q rfl
lemma pU3:M 2 1 4 0 2 2 0 1 0 44 0:=Q rfl
lemma pU4:M 2 1 4 0 0 2 1 1 0 45 0:=Q rfl
lemma pU5:M 2 1 4 0 2 2 0 1 0 46 0:=Q rfl
lemma pU6:M 2 1 4 0 0 2 1 1 0 47 0:=Q rfl
lemma pU7:M 2 1 4 0 2 2 0 1 0 48 0:=Q rfl
abbrev Wn:=mz 3 13 1
abbrev Wo:=mz 7 12 2
abbrev Wp:=c Wo Wo
abbrev Wq:=b hI hI
abbrev Wr:=i Wq Wq
lemma pU9:M 1 12 3 0 12 0 0 1 0 49 0:=P rfl
lemma pVB:M 1 12 4 0 24 0 0 1 0 61 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pVD:M 1 25 5 0 75 0 0 1 0 73 0:=P rfl
abbrev rR:=my 5 25 10
abbrev Ws:=a aF hO
abbrev lN:=a aQ aQ
abbrev BO:=q lN b1
abbrev aM:=a aF BO
abbrev rS:=i aH b0
abbrev rT:=a g6 rS
abbrev lO:=g aM (h aM aM)
abbrev Wt:=my 3 6 0
abbrev BP:=b bL (c Wt Wt)
abbrev BQ:=i pQ pQ
lemma Wu:M 2 4 1 0 0 1 2 1 0 0 22:=R rfl
lemma BR:M 2 4 1 0 2 0 2 1 0 0 23:=R rfl
lemma pVF:M 2 4 1 0 0 1 2 1 0 0 24:=R rfl
lemma pVG:M 2 4 1 0 2 0 2 1 0 0 25:=R rfl
abbrev Wv:=f pVF pVG
lemma Ww:M 2 4 1 0 2 0 2 1 0 0 26:=R rfl
lemma pVH:M 2 4 1 0 2 0 2 1 0 0 27:=R rfl
lemma pVI:M 2 4 1 0 0 1 2 1 0 0 28:=R rfl
lemma pVJ:M 2 4 1 0 2 0 2 1 0 0 29:=R rfl
abbrev Wx:=r bA oF
abbrev Wy:=a j1 Wx
abbrev Wz:=a gT fD
abbrev rU:=a bA xP
abbrev BS:=W aK (q gW a3)
abbrev BT:=e aF BS
abbrev lP:=q BT aM
abbrev WA:=my 2 13 3
abbrev d0:=a jI (h WA WA)
abbrev WB:=my 2 25 5
abbrev WC:=h WB WB
abbrev d1:=a d0 WC
abbrev BU:=mz 2 50 1
abbrev rV:=my 2 50 25
abbrev WD:=h BU rV
abbrev BV:=h WD d1
abbrev WE:=b BV BV
lemma pVK:M 1 6 3 0 6 0 0 1 0 98 0:=P rfl
lemma pVL:M 1 6 4 0 12 0 0 1 0 104 0:=P rfl
lemma pVM:M 1 12 4 0 24 0 0 1 0 110 0:=P rfl
lemma pVN:M 1 6 4 0 12 0 0 1 0 122 0:=P rfl
lemma pVO:M 1 6 3 0 6 0 0 1 0 128 0:=P rfl
lemma pVP:M 1 6 4 0 12 0 0 1 0 134 0:=P rfl
lemma pVQ:M 1 2 4 0 4 0 0 1 0 140 0:=P rfl
lemma pVR:M 1 2 2 0 0 0 0 1 0 142 0:=P rfl
lemma pVS:M 1 3 3 0 3 0 0 1 0 144 0:=P rfl
abbrev c6:=my 2 49 35
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pVT:M 1 50 5 0 150 0 0 1 0 147 0:=P rfl
abbrev BW:=a lN lN
abbrev iK:=a BW BW
abbrev iL:=q aM aM
abbrev WF:=a (O 0 iK aM) iL
abbrev WG:=my 2 12 0
abbrev WH:=my 2 25 6
abbrev f8:=a (a jI (h WG WG)) (h WH WH)
abbrev lQ:=a b6 b1
abbrev bG:=a b7 (a aF lQ)
abbrev BX:=h f8 bG
abbrev lR:=g d0 aM
abbrev WI:=e BX (a (e oB (e fD (i KM b3))) lR)
abbrev lS:=a yJ (a (a oU eB) hL)
abbrev rW:=a fB fB
abbrev rX:=c (mz 3 13 3) (my 3 13 13)
abbrev rY:=a rW (a aN rX)
abbrev rZ:=b (b lS lS) (g f8 (g f8 (g bG rY)))
abbrev WJ:=my 7 25 6
abbrev r0:=o gW cB
abbrev BY:=g aV kU
abbrev BZ:=i BY BY
abbrev B0:=o bZ BZ
abbrev WK:=h d0 d0
abbrev pV0:=J 3 (K 2 (d (s (f (d (d K1 (f (j pUM (N (V b8))) (N (V g5)))) (d (f (d (d He pUN) (d Hf (d Hg (d pUO Hh)))) (N (V (U aH)))) (f (j pUP (N (V b8))) (N (V g5))))) (d (d (f (f G7 Wl) (f Rs (f Wm Rw))) (N (V (g kY rQ)))) (N (V dU)))) (u (f (d (d (d (d pUR pUS) (d pUT (d pUU (d pUV Hi)))) (d (d pUW u6) (d Hk (d u7 (d pUX pUY))))) (d (d (d pUZ pU0) (d pU1 (d pU2 (d Lf u8)))) (d Lg (d pU3 (d pU4 (d pU5 (d pU6 pU7))))))) (N (V (a jK (c Wn Wn))))) (N (V (e Wp (o (o qL (g (my 2 5 4) (h eW eW))) Wr)))))) (f (f (d (f (d (f (j pU9 (N (V Ny))) (N (V (U (my 2 12 8))))) (j pVB (N (V fL)))) (N (V (U (my 2 24 17))))) (j pVD (N (V rR)))) (N (V (U (O 0 Ws aM))))) (N (V (g (my 2 49 37) (a (a rT rT) lO)))))) (s (d (f (d (s (d (d (f (f u9 HK) vD) (N (U hY))) (N (U hY))) (N (r jD BP))) (N (V BQ))) (f (d (d (d (f Wu BR) (N dM)) (N (V (U aH)))) (N (V (U dJ)))) (d (d (d (f Wv (f Ww (f pVH (f pVI pVJ)))) (N (U lN))) (N (V nM))) (N (V Qi))))) (N (V (i (b Wy Wy) (i (b Wz Wz) (g rU (g rU yS))))))) (N (V (b (b (h lP d1) BV) WE))))) (u (K 2 (f (d (f (d (d (d (f (j pVK (N (V b8))) (N (V (U eF)))) (j pVL (N (V gS)))) (j pVM (N (V fL)))) (d (d (j pVN (N (V gS))) (f (j pVO (N (V b8))) (N (V (U eF))))) (d (j pVP (N (V gS))) (d (j pVQ (N bH)) (f (d (f (j pVR (N aB)) (N (U (V (U aA))))) (j pVS (N aC))) (N (V (U n9)))))))) (N (V (U c6)))) (j pVT (N (V (my 5 50 20))))) (N (V (U WF)))) (N (V (l WI WI)))) (N (V (e rZ (a (l (c WJ WJ) (e Lq (p xO (i (t (ml 2 7 0 3 6 0) r0) (h hI hI))))) (b (a B0 (c (mz 7 13 7) (my 7 13 13))) (b WK WK)))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pV1:M 1 24 4 0 48 0 0 1 0 197 0:=P rfl
abbrev r1:=my 4 24 12
abbrev WL:=my 2 24 6
lemma pV2:M 1 12 6 0 48 0 0 1 0 221 0:=P rfl
lemma pV3:M 1 6 3 0 6 0 0 1 0 233 0:=P rfl
lemma pV4:M 1 3 3 0 3 0 0 1 0 239 0:=P rfl
lemma pV5:M 1 2 2 0 0 0 0 1 0 242 0:=P rfl
lemma pV6:M 1 2 4 0 4 0 0 1 0 244 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pV7:M 1 50 4 0 100 0 0 1 0 246 0:=P rfl
abbrev r2:=my 4 50 25
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pV8:M 1 24 4 0 48 0 0 1 0 296 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pV9:M 1 25 5 0 75 0 0 1 0 320 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pWB:M 1 50 4 0 100 0 0 1 0 345 0:=P rfl
abbrev WM:=my 2 99 73
abbrev WN:=my 2 49 10
abbrev B1:=a eW a4
abbrev WO:=a (a b7 (a aF B1)) iL
abbrev WP:=t (my 2 14 11) (a r0 dF)
abbrev WQ:=e gV (e d9 WP)
abbrev B2:=b b7 b7
abbrev iM:=b aF aF
abbrev r3:=c d8 d8
abbrev WR:=g cD a3
abbrev B3:=e r3 (o WR b3)
abbrev WS:=g c6 bG
abbrev e1:=my 2 25 20
abbrev B4:=h e1 aM
abbrev WT:=my 6 99 24
abbrev WU:=b BX BX
abbrev r4:=c (my 8 12 6) (mz 8 12 4)
abbrev WV:=e r4 (p hP (g hG iB))
abbrev WW:=b lR lR
abbrev WX:=e WU (a WV WW)
lemma WY:M 2 4 1 0 0 1 2 1 0 0 30:=R rfl
lemma WZ:M 2 4 1 0 2 0 2 1 0 0 31:=R rfl
lemma W0:M 2 4 1 0 2 0 2 1 0 0 32:=R rfl
lemma W1:M 2 4 1 0 2 0 2 1 0 0 33:=R rfl
lemma pWG:M 2 4 1 0 0 1 2 1 0 0 34:=R rfl
lemma pWH:M 1 3 9 0 9 0 0 1 0 0 36:=P rfl
abbrev W2:=my 7 13 5
abbrev W3:=c W2 W2
abbrev W4:=b lQ lQ
abbrev W5:=my 12 15 4
abbrev W6:=c W5 W5
abbrev W7:=my 7 13 4
abbrev d2:=W aK (a nD a3)
abbrev W8:=c (my 6 7 7) (mz 6 7 6)
abbrev B5:=a (T aJ hD) W8
abbrev W9:=b d2 B5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pWK:M 1 12 16 0 96 0 4 1 0 0 45:=P rfl
abbrev Xa:=my 12 16 8
abbrev Xb:=my 8 13 4
abbrev Xc:=a NY o0
abbrev Xd:=b Xc Xc
abbrev Xe:=b Xd Xd
abbrev Xf:=i Xe Xe
abbrev Xg:=c (mz 5 8 5) (my 5 8 8)
abbrev Xh:=my 6 15 4
abbrev Xi:=my 13 15 4
abbrev r5:=c (my 16 24 12) (mz 16 24 8)
abbrev B6:=W a9 oD
abbrev B7:=e aK B6
abbrev r6:=e aF B7
abbrev Xj:=my 8 25 5
abbrev Xk:=my 7 99 24
abbrev r7:=h bG bG
abbrev Xl:=mz 4 4 4
abbrev Xm:=e r7 (a (e iM (e r3 (o nJ (X 0 0 0 Xl (V Xl))))) (b aM aM))
abbrev Xn:=e WU (a (e r4 (p hP (b oX pV))) WW)
abbrev B8:=k (k (c Xk Xk) (l Xm Xm)) (l Xn Xn)
lemma qdC:M 2 395 61 29 12057 0 163 1 0 0 0:=K 16 (J 7 pV0 (K 5 (K 2 (d (d (d (f (j pV1 (N (V r1))) (N (V (U (h WL WL))))) (d (j pV2 (N (V v4))) (d (f (j pV3 (N (V b8))) (N (V (c vE vE)))) (d (f (j pV4 (N aC)) (N kC)) (f (d (f (j pV5 (N aB)) (N (U cP))) (j pV6 (N bH))) (N (V (U xM)))))))) (f (j pV7 (N (V r2))) (N (V (U d1))))) (d (f (d (f (j pV8 (N (V r1))) (N (V (U gU)))) (j pV9 (N (V rR)))) (N (V (U (my 2 49 38))))) (f (j pWB (N (V r2))) (N (V (U d1)))))) (N (V (k (a (g WM (g WM (a (a b7 aM) iL))) (h (a (h WN WN) d1) WO)) (e (e (a gV gV) WQ) (a WQ (Y 25 0 0 iL (U WD)))))))) (N (V (n (b (b (n (e B2 (e iM B3)) (v lP lP)) (g (my 2 99 75) (a WS (a B4 B4)))) (g WF (c WT WT))) (l WX WX)))))) (J 8 (J 4 (J 2 (u (s (d (f (d (d (f (f WY WZ) (f W0 (f W1 (f pWG RA)))) (N (U jB))) (N h3)) (d (j pWH (N hB)) (N BJ))) (N (i W3 (b W4 W4)))) (N (V (p W6 (p (c W7 W7) W9))))) (s (d (j pWK (N Xa)) (N n8)) (N (V (p n8 (i W9 (c Xb Xb))))))) (N (V (l (e Xf (i (b (e x1 (g cZ Xg)) (c Xh Xh)) (c Xi Xi))) (e r5 (b (g r6 lO) (c Xj Xj))))))) (N (V B8))) (N (V (A 4 B8 B8))))
lemma pWP:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma pWQ:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
lemma pWR:M 3 1 2 0 0 3 0 1 4 0 0:=Q rfl
lemma pWS:M 3 1 2 0 0 3 0 1 4 1 0:=Q rfl
abbrev Xo:=a kS kS
abbrev r8:=o bI Xo
abbrev B9:=a lB (a dI (a cE jY))
abbrev Xp:=o bI iB
abbrev Xq:=my 2 14 14
abbrev Xr:=g Xq (g (mz 2 14 2) bN)
abbrev Xs:=my 2 24 10
abbrev f9:=a (h Xs Xs) d0
abbrev iN:=a bJ (a oU dR)
abbrev r9:=a (g (my 2 24 14) (a z0 z0)) iN
abbrev sA:=g f9 r9
abbrev Xt:=g d0 iN
abbrev Ca:=my 5 197 88
abbrev sB:=q aH aH
abbrev Xu:=c (b sB sB) (g b9 dT)
abbrev Xv:=h (my 4 24 15) (a Xu Xu)
abbrev e2:=my 2 25 15
abbrev Xw:=O 0 aK fM
abbrev aP:=a bX Xw
abbrev iO:=g e2 aP
abbrev Cb:=g e2 iO
abbrev Xx:=g e2 Cb
abbrev e3:=mz 2 25 1
abbrev e4:=a MF eG
abbrev sC:=b e4 e4
abbrev sD:=g e3 sC
abbrev Xy:=c Xx sD
abbrev Xz:=a (h Xv Xv) (h Xy Xy)
abbrev XA:=my 2 49 15
abbrev XB:=a Ws aM
abbrev Cc:=my 3 99 55
abbrev XC:=a QM dH
abbrev XD:=h (g (a (h XA XA) d1) (a XB iL)) (g Cc (h Cc (a r9 (a XC XC))))
abbrev XE:=my 6 49 18
abbrev XF:=my 6 99 33
abbrev XG:=a (a (c XE XE) (g f9 (h f9 f9))) (c XF XF)
abbrev Cd:=a bL fA
abbrev Ce:=a Cd Cd
abbrev XH:=a J2 rX
abbrev XI:=e Ce XH
abbrev lT:=c (mz 3 24 3) (my 3 24 24)
abbrev Cf:=a aN (a a0 iH)
abbrev Cg:=a lT Cf
abbrev XJ:=e fA (r bB bL)
abbrev Ch:=e fC XJ
abbrev sE:=a a0 aO
abbrev cK:=a sE rX
abbrev Ci:=my 15 197 88
abbrev XK:=a nF aO
abbrev Cj:=e fC XK
abbrev XL:=e lT Cj
abbrev Ck:=e fC (r bB aN)
abbrev XM:=c (mz 3 25 3) (my 3 25 25)
abbrev XN:=a Ck XM
abbrev XO:=a (a jV jV) (a jV (a sB oG))
abbrev XP:=my 2 99 63
abbrev e5:=h cV cV
abbrev Cl:=a BW e5
abbrev XQ:=my 8 98 36
abbrev XR:=my 2 50 21
abbrev Cm:=a f9 (h XR XR)
abbrev Cn:=h Cm Cm
abbrev Cp:=a (c XQ XQ) (b Cn Cn)
abbrev XS:=my 6 98 39
abbrev XT:=a (c XS XS) (g Cm Cn)
abbrev Cq:=my 16 197 84
abbrev XU:=my 5 198 111
abbrev Cr:=h vG vG
abbrev iP:=q aK b1
abbrev sF:=a Cr (O 0 bX iP)
abbrev XV:=h xL xL
abbrev XW:=a jW XV
abbrev b4:=o aI eD
abbrev lU:=a eD b4
abbrev Cs:=g (my 2 50 50) (g (mz 2 50 2) lU)
abbrev Ct:=my 9 198 87
abbrev XX:=c Ct Ct
abbrev Cu:=my 17 198 87
abbrev XY:=c Cu Cu
abbrev Cv:=g d0 Xt
abbrev XZ:=e r3 (g oL eJ)
abbrev X0:=e oA XZ
abbrev X1:=Z 2 0 0 (U (V (U aA))) aT
abbrev Cw:=a X1 X1
abbrev sG:=a (a Cw Cw) aM
abbrev X2:=m (a (g f9 sA) (a Cv (g e3 (b e4 sC)))) (b (n (e (b iK iK) (e oA (e g4 (o w9 b3)))) (e X0 X0)) (a (g f9 sG) (a Cb Cb)))
abbrev X3:=e bX d2
abbrev Cx:=a X3 aP
abbrev X4:=e sG Cx
abbrev c7:=a aP aP
abbrev X5:=my 4 198 75
abbrev X6:=my 8 198 75
abbrev Cy:=my 15 198 95
abbrev X7:=a bN bN
abbrev X8:=a n3 dF
abbrev X9:=e aN X8
abbrev Cz:=my 6 198 95
abbrev Ya:=a (a (g (my 2 24 15) jV) iN) (a iN iN)
abbrev Yb:=h Ya Ya
abbrev sH:=my 3 99 66
abbrev Yc:=g Cc (c sH (c sH (mz 3 99 2)))
lemma qdD:M 5 395 61 23 12063 0 813 1 2 0 0:=J 12 (K 6 (K 3 (f (u (s (d (d (d (d (j (d pWP pWQ) (d pWR pWS)) (N (V (U g7)))) (N (V (U (a g7 g7))))) (N (V (U (a r8 r8))))) (N (V (U B9)))) (N (V (U (e B9 (a (a (a (T eT aU) qK) r8) (a Xp Xr))))))) (N (V (U (h (e (a sA sA) (e sA (a (e (a hD hD) (o jH (c Nl yH))) Xt))) (c Ca (c Ca Ca))))))) (N (V (a (a Xz Xz) (h XD XD))))) (N (V (c (m XG (b (n (a XI Cg) (e (e lT (e aN (a IT eJ))) (a Ch cK))) XG)) (c Ci (c Ci Ci)))))) (N (V (C 3 (b (b (b (n (a XL Cg) (e (e lT Ck) XN)) (a (b XO XO) (g XP (g XP (a (a iK Cl) (a aM aP)))))) Cp) (b Cp Cp)) (b (C 3 (my 15 197 97) (m XT (b (n (a (e lT Ch) Cg) (e XL XN)) XT))) (c Cq (c Cq Cq))))))) (N (V (B 12 (b (g (c XU (c XU (a (g (a sF (a XW XW)) (a (a eD Cf) lU)) (a (a lB (a dI (c (mz 5 13 5) (my 5 13 13)))) Cs)))) (c Ct (c XX XX))) (c Cu (c XY XY))) (C 3 (m (y X2 X2) (b (b (e (l X4 X4) (e (b sG sG) (b Cx c7))) (c X5 X5)) (c X6 X6))) (m (c Cy (c Cy Cy)) (b (g (e (n (a vW b4) (a (e qA qA) X7)) (a (e eD X9) lU)) (c Cz (c Cz Cz))) (a (b Yb Yb) (b Yc Yc))))))))
lemma pW7:M 3 2 1 0 0 0 3 1 2 0 0:=R rfl
lemma pW8:M 3 2 1 0 0 0 3 1 2 0 1:=R rfl
abbrev Yd:=my 3 25 15
abbrev Ye:=my 3 49 28
abbrev Yf:=my 3 198 126
abbrev sI:=my 3 395 254
abbrev CA:=a bL eJ
abbrev Yg:=a aN CA
abbrev CB:=a eD Yg
abbrev Yh:=e aN XJ
abbrev CC:=e CB (a Yh cK)
abbrev sJ:=x sI (E 3 sI (n (e (a CB rY) CC) (e CC CC)))
abbrev Yi:=a dT dT
abbrev lV:=mz 2 49 1
abbrev gA:=a (h gX gX) e4
abbrev lW:=g lV gA
abbrev Yj:=g (mz 2 99 1) (a gA (h rV rV))
abbrev iQ:=g e3 e4
abbrev CD:=e (a (a (a Yi iN) lW) Yj) (a (e lW (a (e bJ (g (mr 2 13) eG)) iQ)) Yj)
abbrev Yk:=v CD CD
abbrev CE:=k Yk Yk
abbrev CF:=my 7 395 141
abbrev Yl:=C 1 sI CD
abbrev CG:=my 5 395 141
lemma qdE:M 3 395 61 26 12060 0 397 1 2 0 0:=K 13 (K 6 (K 4 (K 3 (d (d (d (d (d (d (d (f pW7 pW8) (N (V (U Lb)))) (N (V (U (c vJ vJ))))) (N (V (U (c vL vL))))) (N (V (U (c Yd Yd))))) (N (V (U (c Ye Ye))))) (N (V (U (c sH sH))))) (N (V (U (c Yf Yf))))) (N (V (x sI sJ)))) (N (V CE))) (N (V (B 6 (c CF (c CF CF)) (m sJ sJ))))) (N (V (B 8 (m (v Yl Yl) (b sJ (c CG (c CG CG)))) (w CE CE))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pXB:M 1 49 18 0 450 0 22 1 0 0 3:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pXD:M 1 49 9 0 225 0 22 1 0 0 21:=P rfl
lemma pXF:M 2 4 1 0 0 1 2 1 0 0 32:=R rfl
abbrev lX:=a b0 b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pXG:M 1 49 7 0 175 0 22 1 0 0 34:=P rfl
abbrev Ym:=g hY wL
abbrev Yn:=my 10 12 5
abbrev Yo:=i (i Ym Ym) (c Yn Yn)
abbrev Yp:=my 20 24 10
abbrev sK:=b sC sC
abbrev Yq:=b iQ (b sK sK)
abbrev sL:=h lV lV
abbrev Yr:=W bX d2
abbrev iR:=h e3 e3
abbrev Ys:=my 4 99 46
abbrev Yt:=my 11 99 46
abbrev Yu:=my 21 99 46
lemma pXI:M 2 4 1 0 2 0 2 1 0 0 41:=R rfl
lemma pXJ:M 2 4 1 0 0 1 2 1 0 0 42:=R rfl
lemma Yv:M 2 4 1 0 2 0 2 1 0 0 43:=R rfl
lemma Yw:M 2 4 1 0 2 0 2 1 0 0 44:=R rfl
lemma pXK:M 2 4 1 0 2 0 2 1 0 0 45:=R rfl
lemma Yx:M 2 4 1 0 2 0 2 1 0 0 46:=R rfl
lemma pXL:M 2 4 1 0 0 1 2 1 0 0 47:=R rfl
abbrev CH:=i g1 g1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pXM:M 1 24 10 0 130 0 9 1 0 0 49:=P rfl
abbrev Yy:=c Aq Aq
abbrev sM:=r aV kZ
abbrev Yz:=a sM sM
abbrev YA:=i sM sM
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pXO:M 1 24 22 0 308 0 8 1 0 0 59:=P rfl
abbrev CI:=my 22 24 10
abbrev YB:=b e4 sK
abbrev YC:=b e4 (b YB YB)
abbrev lY:=b gA gA
abbrev CJ:=b lY lY
abbrev CK:=b CJ CJ
abbrev YD:=g lV lY
abbrev lZ:=my 2 49 28
abbrev YE:=g lZ sF
abbrev YF:=my 11 49 21
abbrev YG:=my 5 25 12
abbrev YH:=my 11 25 12
abbrev YI:=g e3 sK
abbrev YJ:=my 22 50 23
abbrev pXP:=s (d (f (d (f (d (d (d (d (f (f pXI (f pXJ Yv)) (f Yw (f pXK (f Yx (f pXL AE))))) (N (U hY))) (N (U hY))) (N CH)) (N (V (i CH CH)))) (j pXM (N (V (my 10 24 11))))) (N (V (i (b (a zI Yy) Yz) (i YA YA))))) (d (j pXO (N (V CI))) (N (V YC)))) (N (V (b CK (b CJ (b lY (b gA (b YD YD)))))))) (N (V (b (e (b (g lZ (g lZ (g lZ (g lZ YE)))) (c YF YF)) (a (b (b (a (a nE aK) e5) (c YG YG)) (c YH YH)) (b YI YI))) (a (a (c CI CI) YC) (c YJ YJ)))))
abbrev YK:=my 39 198 95
abbrev YL:=my 19 198 95
abbrev YM:=my 10 198 95
abbrev sN:=a bM cT
abbrev YN:=my 4 10 2
abbrev YO:=b iQ (g e3 (b iQ iQ))
abbrev YP:=e (b lW (g lV (b lW lW))) (a (e (i jQ jQ) (p jQ (b sN (c YN YN)))) YO)
lemma qdF:M 2 395 78 4 15395 0 369 1 0 0 3:=J 2 (u (s (d (f (j pXB (N (V (my 18 49 24)))) (f (j pXD (N (V (my 9 49 24)))) (f (d (d (d (d (f WY (f WZ (f pXF W1))) (N (U bY))) (N (V b0))) (N (V lX))) (N (V (g e3 iQ)))) (j pXG (N (V (my 7 49 24))))))) (N (V (i (i (i Yo Yo) (c Yp Yp)) (i Yq Yq))))) (N (V (b (b (b (e sL (a Yr iR)) (c Ys Ys)) (c Yt Yt)) (c Yu Yu))))) pXP) (N (V (k (c YK YK) (k (c YL YL) (k (c YM YM) (e YP YP))))))
abbrev YQ:=my 38 49 22
abbrev YR:=my 38 99 47
abbrev YS:=my 38 198 94
abbrev YT:=my 10 197 94
abbrev YU:=my 2 99 47
abbrev YV:=my 2 50 22
abbrev sO:=a (h YU YU) (a gA (h YV YV))
abbrev YW:=h sO sO
abbrev YX:=a (c YT YT) (g sO (b YW YW))
abbrev YY:=e bX B7
abbrev YZ:=h BU BU
abbrev Y0:=my 2 197 94
abbrev Y1:=a (h Y0 Y0) sO
abbrev Y2:=h Y1 Y1
abbrev Y3:=b (e (e (a sF sL) (e sL (a YY iR))) (a (e sL (a (e bX BS) iR)) (a (a (a hO hO) iR) YZ))) (b Y2 Y2)
lemma qdG:Aug 2 395 78 4 15395 0 371:=(V (w (a (a (a (b (b gA lY) (b CK CK)) (c YQ YQ)) (c YR YR)) (c YS YS)) (w (b YX YX) (k Y3 Y3))))
abbrev CL:=my 3 39 26
abbrev sP:=a (a eR PG) (h zY zY)
abbrev l0:=g (mz 2 39 1) sP
abbrev CM:=c CL l0
abbrev CN:=c (my 3 18 12) (a dR dR)
abbrev CO:=h Q1 fY
abbrev Y4:=e sN sN
abbrev Y5:=a bM hA
abbrev CP:=a Y5 aE
abbrev Y6:=b (E 3 (a CM (a CN CO)) (E 3 (my 3 78 49) (e (n Qu Y4) (a CP (a q0 q0))))) (a (h CM CM) (a (h CN CN) (h CO CO)))
abbrev Y7:=a Sr aE
abbrev Y8:=my 3 38 6
abbrev Y9:=mz 6 9 3
abbrev Za:=i fH fH
abbrev Zb:=a (c Y9 Y9) Za
abbrev Zc:=c (mz 6 10 3) (my 6 10 5)
abbrev Zd:=b (a (o Kn oF) Zc) wE
abbrev CQ:=mz 4 9 1
abbrev CR:=c CQ CQ
abbrev CS:=Z 1 0 0 (U (V dM)) (V dM)
abbrev Ze:=b dN CS
abbrev Zf:=c v9 jO
abbrev Zg:=r aV fS
abbrev gB:=r aV Zg
abbrev CT:=g a1 (h a1 g2)
abbrev Zh:=mz 3 39 2
abbrev Zi:=c CL (c CL Zh)
abbrev CU:=my 3 39 13
abbrev Zj:=r MN pK
abbrev Zk:=a Zj Zj
abbrev sQ:=a (a Zk Zk) (c (my 3 25 21) (a fB rX))
abbrev Zl:=g (my 2 12 7) Cw
abbrev Zm:=h Zl Zl
abbrev CV:=mz 5 25 2
abbrev Zn:=g gX Cr
abbrev Zo:=r dD hC
abbrev CW:=X 24 0 0 K2 (V oF)
abbrev CX:=a CW CW
abbrev Zp:=b (e (h Zn Zn) (e Nt (a (r bM (Z 4 0 0 (V (U bV)) (V (U bV)))) (h Zo Zo)))) (a (a CX CX) (a CX (a CW (c x0 kV))))
abbrev CY:=c (mz 6 39 3) (b sP (b sP sP))
abbrev CZ:=b CY CY
abbrev Zq:=a I0 XV
abbrev Zr:=a sF (a Zq Zq)
abbrev Zs:=g (my 2 99 54) Zr
abbrev l1:=g e1 B4
abbrev Zt:=my 2 13 1
abbrev d3:=a rU (h Zt Zt)
abbrev Zu:=e rW XH
abbrev C0:=e Cj Cj
abbrev Zv:=n Zu C0
abbrev Zw:=Z 6 0 0 (V (U kC)) (V (U kC))
abbrev Zx:=r cW Nr
abbrev Zy:=h n5 (c n5 n5)
abbrev C1:=my 5 99 21
abbrev Zz:=b (g Zv (a (a (a hQ hQ) (a hQ (a (q fP fP) (h kD (c kD kD))))) (a (a hQ (O 0 kQ (q fP Zw))) (a (a Zx Zx) (a kG Zy))))) (c C1 (c C1 C1))
abbrev C2:=a cB bK
abbrev ZA:=a aN C2
abbrev ZB:=a (a eD ZA) lU
abbrev ZC:=h (my 3 99 54) ZB
abbrev ZD:=b (h Zv ZC) (c (my 5 99 54) (g Zr ZB))
abbrev ZE:=m ZD ZD
abbrev C3:=my 6 99 21
abbrev sR:=b eR eR
abbrev C4:=b eR sR
abbrev ZF:=i C4 C4
abbrev C5:=T bT (g bT (g bT C4))
abbrev ZG:=o (g bT sR) C5
abbrev ZH:=mz 6 50 3
abbrev ZI:=b lU (c ZH ZH)
abbrev ZJ:=my 3 99 79
abbrev sS:=c v3 y2
abbrev C6:=a sS sS
abbrev C7:=e C6 (e sS (r (mr 3 4) (h (c jJ jJ) cT)))
abbrev C8:=my 5 99 20
abbrev ZK:=m (c (my 9 99 53) (a (a (a ZF ZF) (a (o eR C5) ZG)) ZI)) (b (x ZJ (n (e (a C6 C6) C7) (e C7 C7))) (c C8 (c C8 C8)))
abbrev ZL:=e Ce Ch
abbrev C9:=b (x ZJ (h (n ZL C0) (a YE (g rV YZ)))) (a (c (my 5 49 28) B9) (c (my 5 50 25) Cs))
abbrev ZM:=my 4 7 7
abbrev ZN:=c ZM (mz 4 7 4)
abbrev ZO:=a r6 aM
abbrev ZP:=my 5 99 30
abbrev ZQ:=mz 6 26 3
abbrev ZR:=a g5 g5
abbrev ZS:=a ZR ZR
abbrev ZT:=a cK cK
abbrev ZU:=x (my 3 99 80) (h (n XI C0) (a (a ZS cK) ZT))
abbrev Da:=my 5 99 19
abbrev Db:=my 2 26 26
abbrev Dc:=g Db (g (mz 2 26 2) b4)
abbrev ZV:=c (my 5 99 52) (a (a (a Xp dI) Dc) Cs)
abbrev ZW:=b ZU ZV
abbrev ZX:=m ZW ZW
abbrev ZY:=my 2 49 6
abbrev Dd:=a (h ZY ZY) (a WC d3)
abbrev b5:=a n2 bN
abbrev ZZ:=mz 4 24 2
abbrev sT:=W aK (h oL aV)
abbrev Z0:=a (e bX sT) iR
lemma qdH:Aug 3 395 78 71 15328 0 164:=(V (A 36 (A 18 (F 7 (w (m Y6 Y6) (l (C 3 (my 12 78 43) (n (b (b (a CP Y7) (c Y8 Y8)) (a Zb Zb)) (e Zd Zd))) (a (b (e (a (c CQ CR) (c (mz 4 10 3) (b g2 g2))) (a (C 1 (my 4 10 8) (a Ze jR)) (a Zf Zf))) (c (my 9 39 15) (a (o (g cF gB) rI) (b (h (my 2 20 15) zZ) (a CT CT))))) (b (h Zi Zi) (g l0 (h l0 (h CU (c CU CU)))))))) (F 3 (k (k (g sQ (h sQ sQ)) (k (a (g (my 3 24 18) (a Zm Zm)) (c rR (c CV CV))) (h (z (my 2 49 25) (n Cr (n bX (n aK M2)))) sQ))) (l Zp Zp)) (F 3 (b CZ CZ) (m CZ (m CY (b (E 3 Zh (n CP Y4)) (h l0 l0))))))) (B 9 (B 6 (m (b (h Zs Zs) (g (my 3 99 78) (a (a (c pL (c yT yT)) (a (c (my 4 12 5) N8) I5)) (c (my 4 50 20) (a l1 (h d3 aP)))))) Zz) ZE) (B 6 (m (g ZC (c C3 (c C3 C3))) Zz) ZE))) (A 18 (B 9 (B 6 ZK (m C9 C9)) (B 6 ZK (m C9 (C 3 (mz 10 99 5) (b (x (my 2 99 69) (n (e B2 (e iM (a (i WR bV) ZN))) (l ZO ZO))) (c ZP ZP)))))) (B 9 (B 6 (m (c (my 9 99 52) (a (a (a (T bT (b sR sR)) ZG) (b b4 (c ZQ ZQ))) ZI)) (b ZU (c Da (c Da Da)))) ZX) (B 6 (m (c (my 9 99 30) (g Dd (g Dd (g Dd (a CB (a b5 cK)))))) (b (C 3 (my 5 99 45) (x (my 2 99 93) (n (e (c ZZ ZZ) (e (c w8 w8) B3)) (v Z0 Z0)))) ZV)) ZX)))))
abbrev Z1:=a aP (a iP iP)
abbrev gC:=a b5 (a Cd (a dF dF))
abbrev Z2:=g Z1 gC
abbrev Z3:=mz 4 26 2
abbrev Z4:=b b4 (c Z3 Z3)
abbrev iS:=a b5 b5
abbrev De:=b iS iS
abbrev Df:=e aP (a d2 e5)
abbrev Dg:=a lQ lQ
abbrev Z5:=a aP Dg
abbrev Z6:=e De (g Df (h Z5 Z5))
abbrev Z7:=b dT dT
abbrev Z8:=i Z7 Z7
abbrev Z9:=mz 12 13 6
abbrev paA:=a Z8 (c Z9 Z9)
abbrev paB:=b paA paA
abbrev paC:=b b5 b5
abbrev paD:=b paC paC
abbrev iT:=a bP aO
abbrev sU:=b iT iT
abbrev paE:=b sU sU
abbrev paF:=a B1 B1
abbrev gD:=a aP paF
abbrev d4:=a c7 gD
abbrev paG:=a (e aP (a sT e5)) gD
abbrev l2:=e d4 paG
abbrev Dh:=v l2 l2
abbrev paH:=z l2 Dh
abbrev sV:=a Q5 bN
abbrev iU:=a (a sV sV) gC
abbrev Di:=b iU iU
abbrev paI:=a Cl paF
abbrev iV:=a gD paI
abbrev Dj:=g iV (h iV iV)
abbrev sW:=a Di Dj
abbrev paJ:=a (b Di Di) (b Dj Dj)
abbrev paK:=a n3 jL
abbrev paL:=e b5 (e aN paK)
abbrev l3:=e iS paL
abbrev paM:=a cA aL
abbrev c8:=a (a paM paM) gC
abbrev Dk:=a (a X9 b4) gC
abbrev Dl:=e l3 Dk
abbrev l4:=a (a (a sE sE) b4) gC
abbrev sX:=a iS (a Yg b4)
abbrev l5:=a ZA b4
abbrev sY:=a l5 l5
abbrev l6:=a sX sY
abbrev Dm:=a (a l4 iU) l6
abbrev paN:=b (b (n (a l3 c8) Dl) Dm) (b Dm Dm)
abbrev sZ:=e b5 (a XK iT)
abbrev paO:=a sZ l5
abbrev paP:=e c8 paO
abbrev Dn:=e c8 Dk
abbrev Do:=a (a c8 l4) l6
abbrev paQ:=a hA aO
abbrev paR:=a b5 (a paQ paQ)
abbrev Dp:=b (n (e (a c8 c8) paP) (e Dn Dn)) (a Do (a l6 (a c8 (a paR paR))))
abbrev Dq:=m Dp Dp
abbrev Dr:=a d4 d4
abbrev gE:=a c7 paI
abbrev s0:=a (a aF e5) Dg
abbrev Ds:=a s0 s0
abbrev c9:=a gE Ds
abbrev s1:=a Dr c9
abbrev paS:=h c7 c7
abbrev Dt:=h aP aP
abbrev paT:=mz 4 13 2
abbrev paU:=c paT paT
abbrev paV:=h d4 d4
abbrev s2:=a c7 (a Cl Dg)
abbrev s3:=e s2 paG
abbrev paW:=x s1 (n (a (e paS (e Dt (a B3 paU))) paV) (v s3 s3))
abbrev Du:=my 2 405 365
abbrev Dv:=h Du s1
abbrev paX:=b Dv Dv
abbrev paY:=a (e c7 Df) d4
abbrev paZ:=b (g (e paY l2) (h s1 s1)) (g Du paX)
abbrev pa0:=k (b paW paX) paZ
abbrev Dw:=my 2 405 366
abbrev pa1:=a gE gE
abbrev s4:=a pa1 c9
abbrev Dx:=h Dw s4
abbrev pa2:=g (e Dr l2) (g Dw Dx)
abbrev pa3:=a h3 h3
abbrev pa4:=mz 6 13 3
abbrev pa5:=c pa4 pa4
abbrev pa6:=a pa3 pa5
abbrev pa7:=a h3 x1
abbrev s5:=a De (a pa6 (a pa7 pa7))
abbrev pa8:=g c9 (h c9 c9)
abbrev pa9:=x s4 (n (a (e paS (e Dt (a (e r3 (o nJ b3)) paU))) paV) Dh)
abbrev pbA:=m (a (a s5 s5) pa8) (x Dw pa9)
abbrev pbB:=h (my 2 101 92) gE
abbrev pbC:=b pbB pbB
abbrev pbD:=b pbC pbC
abbrev Dy:=a Df gD
abbrev pbE:=my 4 102 10
abbrev Dz:=a pa6 (a sU sU)
abbrev s6:=my 2 203 182
abbrev DA:=h s6 c9
abbrev pbF:=b DA DA
abbrev pbG:=k sW (z (my 2 203 183) (z (a (a c7 (a aP (a BO BO))) iV) Dh))
abbrev pbH:=b Dx Dx
abbrev pbI:=b pa9 pbH
abbrev pbJ:=e d4 Dy
abbrev l7:=b c8 c8
abbrev pbK:=b paW (a (a l7 l7) pa8)
abbrev pbL:=a (e aP (q d2 e5)) gD
abbrev s7:=e s2 pbL
abbrev pbM:=g (e Dr s7) (g Du Dv)
abbrev pbN:=B 5 (k pbK (l pbM pbM)) (k pbK paZ)
abbrev pbO:=e Dl paP
abbrev pbP:=a l6 (a (a iS gC) sY)
abbrev pbQ:=my 4 102 11
abbrev pbR:=a Cf b4
abbrev iW:=b pbR pbR
abbrev pbS:=e pbD (b (g pbL (c pbQ pbQ)) (a iW iW))
abbrev pbT:=my 2 50 45
abbrev pbU:=g d3 Dt
abbrev pbV:=mz 7 24 2
abbrev pbW:=my 2 51 45
abbrev pbX:=h pbW s0
abbrev pbY:=g pbW (b pbX pbX)
abbrev pbZ:=m paJ (b paH (a (a (g pbT (a pbU pbU)) (a (c pbV pbV) (a Wp (g xQ (b j3 j3))))) (a pbY pbY)))
abbrev pb0:=A 21 (A 10 (B 6 (k pbI (k pbH (g (e (a (e c7 (e aP (a BS e5))) d4) pbJ) (h s4 s4)))) (m pbI pbA)) pbN) (A 11 pbN (B 6 (k (b (b pbO pbP) (a sW sW)) (e pbS pbS)) (y pbZ pbZ)))
abbrev pb1:=my 2 101 10
abbrev pb2:=h pb1 pb1
abbrev pb3:=my 2 50 5
abbrev pb4:=my 2 26 2
abbrev gF:=a d3 (h pb4 pb4)
abbrev pb5:=my 2 203 21
abbrev iX:=a (a pb2 (a (h pb3 pb3) gF)) (h pb5 pb5)
abbrev DB:=a s2 s2
abbrev l8:=a DB (a (a (a aP iR) s0) Ds)
abbrev DC:=h iX l8
abbrev pb6:=g iX DC
abbrev pb7:=h l8 l8
abbrev DD:=g (e paY s3) pb7
abbrev pb8:=e iS sZ
abbrev pb9:=n (a pb8 c8) Dl
abbrev s8:=a (a iU iU) l6
abbrev pcA:=b (b pb9 s8) (g l8 (g l8 s8))
abbrev pcB:=w (m (k pb6 DD) (m pb6 (b pb9 DC))) (m (b (g (e DB s3) DC) (g iX pb7)) pcA)
abbrev pcC:=my 2 406 364
abbrev pcD:=e (h (my 2 405 369) (a pa1 (a d4 iV))) (v pcC (a s7 c9))
abbrev pcE:=l pcD pcD
abbrev l9:=a DB (a gE iV)
abbrev DE:=e l9 (a pbJ c9)
abbrev pcF:=v DE DE
abbrev pcG:=my 3 811 78
abbrev pcH:=B 5 (k pcE pcE) (k (z DE pcF) (k (c pcG pcG) pcF))
abbrev pYT:=J 78 (J 42 (J 20 (K 12 (K 6 (K 3 (u (J 2 (d (f (f (f (f J7 (N (r aR k8))) (N r8)) (N Dc)) (N Z2)) (N (a (a (a B0 B0) Z4) (g Z1 Z2)))) (N (l Z6 Z6))) (N (e (a paB paB) (e (b paD paD) (i (b (b (h (mr 2 24) gX) (g gX Yi)) (a k3 k3)) (i paE paE)))))) (N (b (b paH sW) paJ))) (N (m paN paN))) (N (B 6 Dq Dq))) (N (A 10 (A 5 pa0 pa0) (A 5 (m (l pa2 pa2) pbA) (w (a (e pbD (b (g Dy (c pbE pbE)) (a Dz Dz))) (b pbF pbF)) (n pbG pbG)))))) (N pb0)) (N (B 36 pb0 (A 18 (A 9 pcB pcB) (B 9 pcH pcH))))
abbrev pcI:=b lO lO
abbrev pcJ:=my 12 25 7
abbrev pcK:=a rS W8
abbrev DF:=b pcK pcK
abbrev pcL:=my 2 7 5
abbrev pcM:=my 9 13 5
abbrev pcN:=G 1 DF (i (e b0 (t pcL (t pcL B6))) (c pcM pcM))
abbrev pcO:=my 25 49 19
abbrev pcP:=my 12 25 10
abbrev pcQ:=a rT (c (my 6 13 13) (mz 6 13 6))
abbrev pcR:=b (b X3 iO) (g e2 (g e2 pcQ))
abbrev pcS:=mz 25 25 10
abbrev DG:=c pcS pcS
abbrev pcT:=a (p (c pcP pcP) pcR) DG
abbrev pcU:=my 25 99 39
abbrev pcV:=my 13 49 19
abbrev pcW:=my 13 25 10
abbrev pcX:=c pcW pcW
abbrev DH:=i pcR pcX
abbrev pcY:=my 25 99 38
abbrev pcZ:=my 12 99 38
abbrev pc0:=a ZS XM
abbrev pc1:=my 5 99 38
abbrev pc2:=k (a (b pc0 pc0) (a pcQ (b cK cK))) (b (e (e iK YY) (a Yr aP)) (c pc1 pc1))
abbrev pc3:=b r9 r9
abbrev pc4:=g e2 Xx
abbrev pc5:=my 13 99 38
abbrev pc6:=c pc5 pc5
abbrev DI:=o gT rQ
abbrev pc7:=mz 12 13 3
abbrev DJ:=c pc7 pc7
abbrev s9:=a (b DI DI) DJ
abbrev tA:=a s9 s9
abbrev pc8:=mz 12 25 3
abbrev pc9:=c pc8 pc8
abbrev pdA:=a (a BP BP) (c (mz 6 14 3) (my 6 14 7))
abbrev DK:=b sX sX
abbrev tB:=b DK DK
abbrev pdB:=my 2 25 0
abbrev pdC:=a d3 (h pdB pdB)
abbrev pdD:=my 4 51 6
abbrev pdE:=my 6 7 1
abbrev pdF:=o hE (c pdE pdE)
abbrev pdG:=my 6 13 0
abbrev pdH:=o bZ gB
abbrev pdI:=b (a pdF (c pdG pdG)) (a BZ (o kU pdH))
abbrev pdJ:=a pdI pdI
abbrev pdK:=a zW kV
abbrev pdL:=b CA CA
abbrev pdM:=r bY fQ
abbrev pdN:=g Db b4
abbrev pdO:=mz 8 26 2
abbrev DL:=l tB (e pdJ (a (G 1 (b pdK pdK) (l pdL (o (i jG (h wG wG)) (g qN (i pdM pdM))))) (b (g Db pdN) (c pdO pdO))))
abbrev pdP:=k (k (b (a tA (a pc9 (b pdA pdA))) tB) (k tB (k DK (b (e (a (a Qp bN) b5) paL) (a (h pdC pdC) (c pdD pdD)))))) (l DL DL)
abbrev DM:=h (my 2 102 90) Ds
abbrev DN:=b DM DM
abbrev pdQ:=b aP aP
abbrev tC:=e DG (i (b (e oA (e g4 (o oI k6))) (g e2 (b pdQ pdQ))) pcX)
abbrev pdR:=a De Dz
abbrev pdS:=mz 13 25 4
abbrev DO:=c pdS pdS
abbrev pdT:=a DO (b l1 (g e1 (g e1 (g e1 lO))))
abbrev DP:=g dQ (i b3 b3)
abbrev pdU:=mz 13 13 4
abbrev pdV:=c pdU pdU
abbrev pdW:=l (b pdR pdR) (e pdT (e DO (o (l B5 (b d2 (a AY DP))) pdV)))
abbrev tD:=l pdW pdW
abbrev pdX:=e DG DH
abbrev tE:=g d3 b5
abbrev pdY:=my 2 26 23
abbrev pdZ:=a j0 j0
abbrev pd0:=my 4 26 3
abbrev pd1:=a (h d3 d3) (c pd0 pd0)
abbrev DQ:=b e4 (b sD sD)
abbrev pd2:=e (l pdX pdX) (b (l (b iW iW) (b (e tE (t pdY (e pdZ WP))) (b pd1 pd1))) (o (b DQ DQ) (i DQ (b sD YO))))
abbrev DR:=y tD pd2
abbrev pd3:=B 5 (y (l (b (e tA (e pc9 (a (p u5 (b yY oB)) DJ))) tB) DL) (k (b (b (b (a (a Yh b4) gC) DM) DN) (b DN DN)) (e tC tC))) DR
abbrev pd4:=k (g iX (h iX iX)) DD
abbrev pd5:=b s8 s8
abbrev pd6:=B 5 (k pd4 pd4) (m (k pd5 DD) pcA)
abbrev pd7:=my 12 50 20
abbrev pd8:=g e2 (b iO iO)
abbrev pd9:=my 25 50 20
abbrev peA:=B 10 pd6 (A 5 (n (n (i (l (c pd7 pd7) (b (b (t (my 2 50 30) Cx) (a iO iO)) (a pd8 pd8))) (c pd9 pd9)) (l tC tC)) tD) DR)
abbrev peB:=my 6 13 3
abbrev peC:=b l4 l4
abbrev peD:=b peC peC
abbrev peE:=e aP (a B7 e5)
abbrev DS:=h gF gD
abbrev peF:=g gF DS
abbrev DT:=b l5 l5
abbrev DU:=b DT DT
abbrev peG:=l DU (l DT (c (mr 7 51) (my 7 51 8)))
abbrev peH:=y (l (b (e tA (e s9 (a (b (a (i NO cR) y6) (c peB peB)) DJ))) peD) (l peD (e pdJ (l iW (e (g d3 (c (mz 5 25 1) (my 5 25 5))) (t pdY (c (mr 6 26) (my 6 26 5)))))))) (k (b (b (g (a peE gD) (a DS DS)) (a peF peF)) (a DU DU)) (e peG peG))
abbrev peI:=my 2 202 20
abbrev peJ:=my 2 101 9
abbrev peK:=my 2 51 4
abbrev peL:=a gF (h peK peK)
abbrev DV:=a (h peI peI) (a (h peJ peJ) peL)
abbrev peM:=g s6 (g s6 (g s6 DA))
abbrev DW:=a c9 c9
abbrev peN:=h DW DW
abbrev peO:=h pcC DW
abbrev peP:=A 5 (m (k (g DV (h DV l9)) (g (e (a (e c7 peE) gE) (e gE Dy)) (h l9 l9))) (b (b (n (a l3 sX) (e l3 paO)) Do) (g DV (g l9 Do)))) (m (k (a peM peM) (g (e s7 s7) peN)) (m (b peO peO) (b (e (e pb8 Dk) Dn) peN)))
abbrev peQ:=a l4 sY
abbrev peR:=b peQ peQ
abbrev peS:=my 10 13 0
abbrev peT:=b b5 (a (i nS Jo) (c peS peS))
abbrev peU:=my 2 14 12
abbrev peV:=h gF gF
abbrev peW:=l (b l7 l7) (e (a peT peT) (b (e tE (e (a hE hE) (t peU (t peU paK)))) (b peV peV)))
abbrev peX:=my 3 14 0
abbrev DX:=a DI (b bN (c peX peX))
abbrev peY:=o cO HF
abbrev peZ:=a peY peY
abbrev DY:=i x4 x4
abbrev pe0:=my 2 14 2
abbrev pe1:=my 2 26 3
abbrev tF:=a (a peZ (a (o b6 DY) (a DY DY))) (g (a (a rU (h pe0 pe0)) (h pe1 pe1)) (a (a pdZ Lk) (a d9 (g Xq bN))))
abbrev pe2:=a iU sY
abbrev pe3:=my 2 51 6
abbrev pe4:=a pb2 (a (h pe3 pe3) gF)
abbrev pe5:=my 6 203 20
abbrev pe6:=b (e l7 (a (e (b sV sV) (a (b sT (b iP iP)) pa5)) iW)) (c pe5 pe5)
abbrev pe7:=a iT iT
abbrev pe8:=my 5 13 4
abbrev pe9:=l (b s5 s5) (e pdT (e DO (a (l B5 (b d2 (c pe8 pe8))) pdV)))
abbrev pfA:=y (l pe9 pe9) pd2
abbrev pY9:=A 77 (A 38 (A 20 (F 8 (F 5 (F 3 (F 2 (i (p (b pcI pcI) (p (c pcJ pcJ) pcN)) (c pcO pcO)) (l pcT pcT)) (m (c pcU pcU) (n (b (e (i DF DF) pcN) (c pcV pcV)) (p DH DH)))) (F 3 (k (c pcY pcY) (k (c pcZ pcZ) pc2)) (k (b (e (b pc3 pc3) (a (G 1 Z8 (p pa3 (g m9 nU))) (b pc4 pc4))) pc6) (k pc6 pc2)))) (F 4 pdP pdP)) (B 10 pd3 pd3)) (B 19 peA peA)) (B 38 (B 20 (A 10 pd6 (A 5 peH peH)) (B 10 peP peP)) (B 19 (B 10 (m Dq (b Dp (a pd5 (a peR peR)))) (A 5 (y (e peW peW) (m (a (a tA (a s9 (b DX DX))) (b tF tF)) (m (b pe2 pe2) (b (n l3 (e sZ sZ)) (h pe4 pe4))))) (m (e pe6 pe6) (m (a (a (a (a peZ DX) (g pbT (a tE tE))) (g peL (a (a (a Bo (g (my 2 12 11) sE)) pdN) (g (my 2 52 46) (a pe7 pe7))))) (a tF tF)) (m pbP (x (my 2 406 366) pbO)))))) (A 10 (A 5 (n tD tD) DR) (A 5 pfA pfA))))
lemma qdI:M 2 395 1621 318 319748 0 0 0 0 0 0:=J 154 pYT (N pY9)
lemma pZA:M 2 7 1 0 0 0 6 1 0 0 0:=R rfl
lemma pZB:M 2 1 5 0 0 0 1 1 0 0 1:=Q rfl
lemma pZC:M 2 6 1 0 0 0 5 1 0 1 1:=R rfl
lemma pZD:M 2 1 4 0 0 0 1 1 0 1 2:=Q rfl
abbrev tG:=mz 4 4 2
lemma pZE:M 1 3 3 0 3 0 0 1 0 7 0:=P rfl
lemma pZF:M 1 2 2 0 0 0 0 1 0 10 0:=P rfl
lemma pZG:M 1 3 3 0 3 0 0 1 0 12 0:=P rfl
lemma pZH:M 2 15 1 0 8 0 12 1 0 0 6:=R rfl
lemma pZI:M 2 15 1 0 8 0 12 1 0 0 7:=R rfl
lemma pZJ:M 1 2 4 0 4 0 0 1 0 15 0:=P rfl
lemma pZK:M 1 2 2 0 0 0 0 1 0 17 0:=P rfl
lemma pZL:M 1 3 3 0 3 0 0 1 0 22 0:=P rfl
lemma pZM:M 1 2 2 0 0 0 0 1 0 25 0:=P rfl
lemma pZN:M 1 3 3 0 3 0 0 1 0 27 0:=P rfl
abbrev pfB:=my 2 8 2
lemma pZO:M 2 4 1 0 0 1 2 1 0 0 14:=R rfl
lemma pfC:M 2 4 1 0 2 0 2 1 0 0 15:=R rfl
lemma pZP:M 2 4 1 0 0 1 2 1 0 0 16:=R rfl
abbrev pfD:=b a5 dL
abbrev tH:=b a5 pfD
abbrev mA:=q yU aT
lemma pZQ:M 1 7 2 0 8 0 1 1 0 0 18:=P rfl
lemma pZS:M 2 4 1 0 2 0 2 1 0 0 22:=R rfl
abbrev DZ:=h jB lN
abbrev mB:=T aS bV
abbrev pfE:=a mB mB
abbrev pfF:=b pfE pfE
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pZT:M 1 15 10 0 80 0 5 1 0 0 26:=P rfl
abbrev pfG:=my 7 8 2
abbrev pfH:=T cH (c pfG pfG)
lemma pZV:M 1 15 3 0 15 0 0 1 0 30 0:=P rfl
abbrev dA:=my 2 15 10
lemma pZW:M 1 2 2 0 0 0 0 1 0 45 0:=P rfl
lemma pZX:M 1 2 2 0 0 0 0 1 0 47 0:=P rfl
lemma pZY:M 1 3 3 0 3 0 0 1 0 52 0:=P rfl
lemma pZZ:M 1 2 2 0 0 0 0 1 0 55 0:=P rfl
lemma pZ0:M 1 3 3 0 3 0 0 1 0 57 0:=P rfl
abbrev pfI:=a eB dR
abbrev pfJ:=my 10 30 11
abbrev pfK:=c v8 (mz 6 9 2)
abbrev pfL:=i pfK C5
abbrev tI:=i pfL pfL
lemma pZ3:M 1 2 7 0 0 0 0 1 0 0 36:=P rfl
abbrev pfM:=my 7 9 3
lemma pZ5:M 2 4 1 0 0 1 2 1 0 0 45:=R rfl
lemma pZ6:M 2 4 1 0 2 0 2 1 0 0 49:=R rfl
abbrev D0:=g bF kN
abbrev tJ:=c c3 kE
abbrev D1:=g dA tJ
abbrev pfN:=my 11 15 5
abbrev pfO:=c pfN pfN
abbrev pfP:=i (g dA (g dA (g dA D1))) pfO
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pZ7:M 1 15 8 0 72 0 4 1 0 0 54:=P rfl
abbrev pfQ:=my 8 30 10
lemma pfR:M 2 4 1 0 2 0 2 1 0 0 63:=R rfl
lemma pZ9:M 2 4 1 0 0 1 2 1 0 0 66:=R rfl
lemma p0A:M 2 4 1 0 2 0 2 1 0 0 67:=R rfl
lemma pfS:M 2 4 1 0 2 0 2 1 0 0 68:=R rfl
lemma p0B:M 2 4 1 0 2 0 2 1 0 0 69:=R rfl
lemma p0C:M 2 4 1 0 0 1 2 1 0 0 70:=R rfl
lemma p0D:M 2 4 1 0 2 0 2 1 0 0 71:=R rfl
abbrev pfT:=a iJ g3
abbrev pfU:=a fQ gT
abbrev pfV:=b pfU pfU
abbrev pfW:=i pfV pfV
abbrev d5:=q (q bY a1) eU
abbrev D2:=a bR oK
abbrev tK:=Y 25 0 0 d5 (U D2)
lemma p0E:M 1 2 9 0 0 0 0 1 0 0 72:=P rfl
lemma pfX:M 2 4 1 0 2 0 2 1 0 0 81:=R rfl
lemma p0G:M 2 4 1 0 0 1 2 1 0 0 82:=R rfl
lemma p0H:M 2 4 1 0 2 0 2 1 0 0 83:=R rfl
abbrev pfY:=f p0G p0H
lemma pfZ:M 2 4 1 0 0 1 2 1 0 0 84:=R rfl
lemma pf0:M 2 4 1 0 2 0 2 1 0 0 87:=R rfl
lemma p0I:M 2 4 1 0 0 1 2 1 0 0 88:=R rfl
lemma p0J:M 2 4 1 0 2 0 2 1 0 0 89:=R rfl
lemma p0K:M 1 4 8 0 16 0 0 1 0 0 90:=P rfl
lemma p0L:M 2 4 1 0 2 0 2 1 0 0 98:=R rfl
lemma p0M:M 2 4 1 0 2 0 2 1 0 0 99:=R rfl
lemma p0N:M 2 4 1 0 0 1 2 1 0 0 100:=R rfl
lemma p0O:M 2 4 1 0 2 0 2 1 0 0 101:=R rfl
lemma p0P:M 2 4 1 0 2 0 2 1 0 0 102:=R rfl
lemma p0Q:M 2 4 1 0 2 0 2 1 0 0 103:=R rfl
lemma p0R:M 2 4 1 0 2 0 2 1 0 0 104:=R rfl
lemma p0S:M 2 4 1 0 2 0 2 1 0 0 105:=R rfl
lemma p0T:M 2 4 1 0 0 1 2 1 0 0 106:=R rfl
lemma p0U:M 2 4 1 0 2 0 2 1 0 0 107:=R rfl
abbrev pf1:=a aQ aK
abbrev pf2:=mz 3 4 1
abbrev pf3:=o (c pf2 pf2) aU
abbrev pf4:=mz 5 18 2
abbrev pf5:=b aL (c pf4 pf4)
abbrev pf6:=g dW cS
abbrev pf7:=a (a pf6 pf6) dL
abbrev pf8:=mz 8 18 3
abbrev pf9:=c pf8 pf8
abbrev pgA:=a (b pf7 pf7) pf9
lemma p0V:M 1 6 9 0 36 0 0 1 0 0 108:=P rfl
lemma p0W:M 1 5 10 0 30 0 0 1 0 0 117:=P rfl
abbrev iY:=a q9 a5
abbrev pgB:=h iY iY
lemma p0Z:M 2 4 1 0 2 0 2 1 0 0 127:=R rfl
lemma p00:M 2 4 1 0 0 1 2 1 0 0 128:=R rfl
lemma p01:M 2 4 1 0 2 0 2 1 0 0 129:=R rfl
lemma p02:M 2 4 1 0 2 0 2 1 0 0 130:=R rfl
lemma p03:M 2 4 1 0 2 0 2 1 0 0 131:=R rfl
lemma p04:M 2 4 1 0 2 0 2 1 0 0 132:=R rfl
lemma p05:M 2 4 1 0 0 1 2 1 0 0 133:=R rfl
lemma p06:M 2 4 1 0 2 0 2 1 0 0 134:=R rfl
lemma p07:M 1 4 11 0 22 0 0 1 0 0 135:=P rfl
abbrev D3:=mz 4 11 2
abbrev pgC:=my 2 19 18
abbrev pgD:=mz 8 11 3
abbrev D4:=a (g aX cE) (g hO Bo)
abbrev pgE:=a Ze cN
abbrev pgF:=mz 5 10 2
abbrev iZ:=a a7 a5
abbrev D5:=a lH cI
abbrev pgG:=a iZ D5
abbrev pgH:=h pgG pgG
abbrev pgI:=mz 15 18 6
abbrev pgJ:=c j6 j6
abbrev pgK:=o bC jY
abbrev pgL:=i (b (e ZN (a BL b3)) pgJ) (i (g fK (c (mz 5 10 5) (my 5 10 10))) (i pgK pgK))
abbrev pgM:=mz 15 37 6
abbrev pgN:=mz 15 37 5
abbrev pgO:=mz 15 18 5
abbrev D6:=g dA y5
abbrev tL:=b aG aG
abbrev tM:=g dA tL
abbrev pgP:=b tM tM
abbrev p1A:=K 2 (f (d (f (u (d (f (f (d (f pZA (d pZB (f pZC (d (d pZD (N (U dW))) (N (c tG tG)))))) (f (d (j pZE (N aC)) (d (f (j pZF (N aB)) (N (U (V (U aA))))) (j pZG (N aC)))) (N (V kI)))) pZH) pZI) (f (d (f (d (j pZJ (N bH)) (f (d (f (j pZK (N aB)) (N (U (V (U aA))))) K4) (N (V (U n9))))) (N (V (U (o wF bC))))) (f (d (j pZL (N aC)) (d (f (j pZM (N aB)) (N (U (V (U aA))))) (j pZN (N aC)))) (N (V kI)))) (N (V (U (a bZ (h pfB pfB))))))) (s (d (d (f (f G9 (f Ha (f Wm Ru))) (f Rv (f pZO (f pfC (f pZP vB))))) (N (U a1))) (N tH)) (N (V (i (g mA pfD) h9))))) (d (f (d (f (j pZQ (N (V (my 2 7 3)))) (d (f vC (f pZS (f BR Wv))) (N DZ))) (N pfF)) (j pZT (N (V (my 10 15 7))))) (N (b Yz (a pfH pfH))))) (f (f (f (f (d (f (j pZV (N (V c3))) (N (V (U dA)))) (d (f (d (f (j pZW (N aB)) (N (U (V (U aA))))) (d (f (j pZX (N aB)) (N (U (V (U aA))))) Lh)) (N (V (U yC)))) (f (d (j pZY (N aC)) (d (f (j pZZ (N aB)) (N (U (V (U aA))))) (j pZ0 (N aC)))) (N (V (U dS)))))) (N (V (U (my 2 30 19))))) (N (V (a pfI pfI)))) (N (V (c pfJ pfJ)))) (N (V (i tI tI))))) (f (d (d (f (d (d (j pZ3 (N (mz 2 7 2))) (N Pe)) (N (V (c pfM pfM)))) (d (d (f (f Yv (f Yw (f pZ5 Yx))) (f RC (f AE (f pZ6 (f RD RF))))) (N (U jW))) (N Kj))) (N (i D0 D0))) (N (V (i pfP pfP)))) (f (d (d (j pZ7 (N (V (my 8 15 6)))) (N (V kN))) (N (V (c pfQ pfQ)))) (d (d (d (d (f (f P7 (f pfR (f AF RH))) (f (f pZ9 p0A) (f pfS (f p0B (f p0C p0D))))) (N (U (a a3 b6)))) (N (b pfT pfT))) (N (V pfW))) (N (V (b d5 (b tK tK)))))))) (s (u (d (d (f (f (d (j p0E (N (mz 2 9 2))) (N CR)) (f (d (f pfX pfY) (N (U aQ))) (f (d (f pfZ z8) (N dM)) (d (f Qg (f pf0 (f p0I p0J))) (N (U oH)))))) (d (f (j p0K (N j8)) (f (f p0L (f p0M (f p0N p0O))) (f p0P (f p0Q (f p0R (f p0S (f p0T p0U))))))) (N (U (a pf1 pf1))))) (N (a (a (i pf3 pf3) tH) pf5))) (N (b pgA pgA))) (s (f (d (f (j p0V (N v8)) (d (j p0W (N (my 5 10 4))) (N (U (my 2 10 8))))) (N (b pgB pgB))) (d (d (d (f (f (f p0Z (f p00 p01)) (f p02 (f p03 (f p04 (f p05 p06))))) (j p07 (N D3))) (N (U pgC))) (N (U pgC))) (N (a (b pW pW) (c pgD pgD))))) (N (b (e (g f3 D4) (a (b pgE (a iJ iJ)) (b aE (c pgF pgF)))) (b pgH pgH))))) (N (b (a (e (c pgI pgI) pgL) (c pgM pgM)) (a (c pgN pgN) (a (c pgO pgO) (i D6 (b aG pgP)))))))
lemma p1B:M 2 4 1 0 0 1 2 1 0 0 146:=R rfl
lemma p1C:M 2 4 1 0 0 1 2 1 0 0 147:=R rfl
lemma p1D:M 2 4 1 0 2 0 2 1 0 0 148:=R rfl
lemma p1E:M 2 4 1 0 0 1 2 1 0 0 149:=R rfl
lemma p1F:M 2 4 1 0 2 0 2 1 0 0 150:=R rfl
lemma p1G:M 2 4 1 0 0 1 2 1 0 0 151:=R rfl
lemma p1H:M 2 4 1 0 2 0 2 1 0 0 152:=R rfl
lemma p1I:M 2 4 1 0 0 1 2 1 0 0 153:=R rfl
lemma p1J:M 2 4 1 0 2 0 2 1 0 0 154:=R rfl
lemma p1K:M 1 4 9 0 18 0 0 1 0 0 155:=P rfl
abbrev D7:=mz 4 9 2
lemma p1L:M 2 4 1 0 0 1 2 1 0 0 164:=R rfl
lemma p1M:M 2 4 1 0 0 1 2 1 0 0 165:=R rfl
lemma p1N:M 2 4 1 0 2 0 2 1 0 0 166:=R rfl
lemma p1O:M 2 4 1 0 2 0 2 1 0 0 167:=R rfl
lemma p1P:M 2 4 1 0 0 1 2 1 0 0 168:=R rfl
lemma p1Q:M 2 4 1 0 2 0 2 1 0 0 169:=R rfl
lemma p1R:M 2 4 1 0 0 1 2 1 0 0 170:=R rfl
lemma p1S:M 2 4 1 0 2 0 2 1 0 0 171:=R rfl
lemma p1T:M 1 2 10 0 0 0 0 1 0 0 172:=P rfl
abbrev pgQ:=mz 7 7 2
abbrev pgR:=o hI (c pgQ pgQ)
abbrev pgS:=g Bq f5
lemma p1U:M 2 4 1 0 2 0 2 1 0 0 182:=R rfl
lemma p1V:M 2 4 1 0 0 1 2 1 0 0 183:=R rfl
lemma p1W:M 2 4 1 0 2 0 2 1 0 0 184:=R rfl
lemma p1X:M 2 4 1 0 2 0 2 1 0 0 185:=R rfl
lemma p1Y:M 2 4 1 0 2 0 2 1 0 0 186:=R rfl
lemma p1Z:M 2 4 1 0 2 0 2 1 0 0 187:=R rfl
lemma p10:M 2 4 1 0 2 0 2 1 0 0 188:=R rfl
lemma p11:M 2 4 1 0 0 1 2 1 0 0 189:=R rfl
lemma p12:M 2 4 1 0 2 0 2 1 0 0 190:=R rfl
lemma p13:M 2 4 1 0 2 0 2 1 0 0 191:=R rfl
lemma p14:M 2 4 1 0 0 1 2 1 0 0 192:=R rfl
lemma p15:M 2 4 1 0 2 0 2 1 0 0 193:=R rfl
lemma p16:M 1 4 6 0 12 0 0 1 0 0 194:=P rfl
lemma p17:M 1 4 18 0 36 0 0 1 0 0 200:=P rfl
abbrev D8:=mz 4 18 2
abbrev pgT:=mz 8 17 4
abbrev D9:=a bQ cI
abbrev pgU:=h D9 D9
abbrev pgV:=a lC (g IM aL)
abbrev pgW:=b pgV pgV
abbrev Ea:=i gB gB
abbrev pgX:=my 9 14 7
abbrev Eb:=a eI CR
abbrev pgY:=i (i Ea (c pgX pgX)) (b (g q6 D4) (b Eb Eb))
abbrev pgZ:=i pgY pgY
lemma p18:M 1 2 8 0 0 0 0 1 0 0 218:=P rfl
abbrev pg0:=my 3 8 0
lemma p19:M 1 5 3 0 9 0 0 1 0 0 226:=P rfl
lemma p2A:M 2 4 1 0 0 1 2 1 0 0 229:=R rfl
lemma pg1:M 2 4 1 0 2 0 2 1 0 0 230:=R rfl
lemma pg2:M 2 4 1 0 2 0 2 1 0 0 231:=R rfl
lemma pg3:M 2 4 1 0 2 0 2 1 0 0 232:=R rfl
lemma p2B:M 2 4 1 0 2 0 2 1 0 0 233:=R rfl
lemma p2C:M 2 4 1 0 0 1 2 1 0 0 234:=R rfl
lemma p2D:M 2 4 1 0 2 0 2 1 0 0 235:=R rfl
lemma p2F:M 2 4 1 0 0 1 2 1 0 0 236:=R rfl
lemma p2G:M 2 4 1 0 0 1 2 1 0 0 237:=R rfl
lemma p2H:M 2 4 1 0 2 0 2 1 0 0 238:=R rfl
lemma p2I:M 2 4 1 0 2 0 2 1 0 0 239:=R rfl
lemma p2J:M 2 4 1 0 0 1 2 1 0 0 240:=R rfl
lemma p2K:M 2 4 1 0 2 0 2 1 0 0 241:=R rfl
lemma p2L:M 2 4 1 0 0 1 2 1 0 0 242:=R rfl
lemma p2M:M 2 4 1 0 2 0 2 1 0 0 243:=R rfl
lemma p2N:M 1 2 11 0 0 0 0 1 0 0 244:=P rfl
abbrev pg4:=my 3 11 0
abbrev tN:=a eI eI
abbrev pg5:=b tN tN
abbrev pg6:=mz 8 19 2
lemma p2Q:M 2 4 1 0 2 0 2 1 0 0 255:=R rfl
lemma p2R:M 2 4 1 0 0 1 2 1 0 0 256:=R rfl
lemma p2S:M 2 4 1 0 2 0 2 1 0 0 257:=R rfl
lemma p2T:M 2 4 1 0 2 0 2 1 0 0 258:=R rfl
lemma p2U:M 2 4 1 0 2 0 2 1 0 0 259:=R rfl
lemma p2V:M 2 4 1 0 2 0 2 1 0 0 260:=R rfl
lemma p2W:M 2 4 1 0 0 1 2 1 0 0 261:=R rfl
lemma p2X:M 2 4 1 0 2 0 2 1 0 0 262:=R rfl
lemma p2Y:M 2 4 1 0 2 0 2 1 0 0 263:=R rfl
lemma p2Z:M 2 4 1 0 2 0 2 1 0 0 264:=R rfl
lemma p20:M 2 4 1 0 0 1 2 1 0 0 265:=R rfl
lemma p21:M 2 4 1 0 2 0 2 1 0 0 266:=R rfl
lemma p22:M 2 4 1 0 0 1 2 1 0 0 267:=R rfl
lemma p23:M 2 4 1 0 2 0 2 1 0 0 268:=R rfl
lemma p24:M 2 4 1 0 2 0 2 1 0 0 269:=R rfl
lemma p25:M 2 4 1 0 2 0 2 1 0 0 270:=R rfl
lemma p26:M 2 4 1 0 0 1 2 1 0 0 271:=R rfl
lemma p27:M 2 4 1 0 2 0 2 1 0 0 272:=R rfl
lemma p28:M 1 4 19 0 38 0 0 1 0 0 273:=P rfl
abbrev Ec:=mz 4 19 2
abbrev pg7:=a e0 iZ
abbrev Ed:=g jB eB
abbrev pg8:=a Ed yS
abbrev pg9:=mz 8 19 1
abbrev phA:=my 9 10 5
abbrev phB:=i R4 (c phA phA)
abbrev phC:=b D4 phB
abbrev phD:=mz 8 18 4
abbrev gG:=a a5 cI
abbrev phE:=h gG gG
abbrev phF:=my 18 30 12
abbrev phG:=c phF phF
abbrev phH:=my 6 9 0
abbrev phI:=my 5 6 0
abbrev phJ:=i cE (c phI phI)
abbrev Ee:=b bS bS
abbrev phK:=b Ee Ee
abbrev phL:=i kX phK
abbrev Ef:=my 9 15 6
abbrev phM:=c Ef Ef
abbrev phN:=mz 15 19 6
abbrev phO:=a (i phM (g hS (g hS (g hS (a (i aH fH) K5))))) (c phN phN)
abbrev p29:=s (s (f (d (d (f (f (d (j p18 (N Ry)) (N (c pg0 pg0))) (f (j p19 (N (V It))) (d (f (f p2A pg1) (f pg2 (f pg3 (f p2B (f p2C p2D))))) (N (U (my 2 7 6)))))) (f (d (f (f p2F (f p2G p2H)) (f p2I (f p2J (f p2K (f p2L p2M))))) (N (U qN))) (d (j p2N (N (mz 2 11 2))) (N (c pg4 pg4))))) (N (U (my 2 37 34)))) (N (a pg5 (c pg6 pg6)))) (d (d (f (f (f (f p2Q (f p2R p2S)) (f p2T (f p2U (f p2V (f p2W p2X))))) (f (f p2Y (f p2Z (f p20 p21))) (f (f p22 p23) (f p24 (f p25 (f p26 p27)))))) (j p28 (N Ec))) (N (U pg7))) (N (a (b pg8 pg8) (c pg9 pg9))))) (N (e (a phC phC) (e (b (c phD phD) pf5) (b (g (a mA cI) phE) (g gG (g gG (g gG (a dL nR))))))))) (N (a (p phG (i (l (a fS (i o5 o5)) (g (e a7 mA) (a (c phH phH) phJ))) phL)) (b phO phO)))
abbrev p3A:=K 2 (d (f (s (f (d (d (f (f (f p1B (f p1C p1D)) (f (f p1E p1F) (f p1G (f p1H (f p1I p1J))))) (j p1K (N D7))) (N (U (q lH a7)))) (N (a (i xJ xJ) eN))) (d (f (d (f (f p1L (f p1M p1N)) (f p1O (f p1P (f p1Q (f p1R p1S))))) (N pR)) (d (j p1T (N KX)) (N nS))) (N (a pgR pgR)))) (N (b pgS lD))) (d (d (d (f (f (f (f p1U (f p1V p1W)) (f p1X (f p1Y (f p1Z (f p10 (f p11 p12)))))) (f (f p13 (f p14 p15)) (j p16 (N d8)))) (j p17 (N D8))) (N (U (a q6 Un)))) (N (a (c pgT pgT) (b pgU pgU)))) (N (b pgW pgW)))) (N (a pgZ pgZ))) p29
lemma p3B:M 2 1 4 0 0 2 1 1 0 60 0:=Q rfl
lemma p3C:M 2 1 4 0 0 2 1 1 0 61 0:=Q rfl
lemma p3D:M 2 1 4 0 0 2 1 1 0 62 0:=Q rfl
lemma p3E:M 2 1 4 0 0 2 1 1 0 64 0:=Q rfl
lemma p3F:M 1 2 4 0 0 2 0 1 0 66 0:=P rfl
lemma p3G:M 2 1 4 0 0 2 1 1 0 68 0:=Q rfl
lemma p3H:M 2 1 4 0 0 2 1 1 0 70 0:=Q rfl
lemma p3I:M 2 1 4 0 0 2 1 1 0 72 0:=Q rfl
lemma p3J:M 2 1 4 0 2 2 0 1 0 73 0:=Q rfl
lemma p3K:M 2 1 4 0 0 2 1 1 0 74 0:=Q rfl
lemma p3L:M 2 1 4 0 0 2 1 1 0 76 0:=Q rfl
lemma p3M:M 2 1 4 0 0 2 1 1 0 77 0:=Q rfl
lemma p3N:M 2 1 4 0 0 2 1 1 0 79 0:=Q rfl
lemma p3O:M 2 1 4 0 0 2 1 1 0 82 0:=Q rfl
lemma p3P:M 2 1 4 0 0 2 1 1 0 86 0:=Q rfl
lemma p3Q:M 2 1 4 0 0 2 1 1 0 87 0:=Q rfl
lemma p3R:M 2 1 4 0 0 2 1 1 0 89 0:=Q rfl
lemma p3S:M 2 1 4 0 2 2 0 1 0 90 0:=Q rfl
abbrev Eg:=my 2 31 18
lemma p3T:M 1 6 3 0 6 0 0 1 0 91 0:=P rfl
lemma p3U:M 1 3 3 0 3 0 0 1 0 97 0:=P rfl
lemma p3V:M 1 6 2 0 0 0 0 1 0 100 0:=P rfl
lemma p3W:M 1 6 2 0 0 0 0 1 0 106 0:=P rfl
lemma p3X:M 1 4 2 0 0 0 0 1 0 112 0:=P rfl
lemma p3Y:M 1 2 2 0 0 0 0 1 0 116 0:=P rfl
lemma p3Z:M 1 4 4 0 4 1 0 1 0 118 0:=P rfl
abbrev phP:=my 2 16 6
abbrev phQ:=my 2 31 13
abbrev phR:=h phQ phQ
abbrev phS:=my 3 8 4
abbrev tO:=a g9 g9
abbrev phT:=g c0 tO
abbrev Eh:=a fF fF
abbrev phU:=b a1 Eh
abbrev phV:=my 2 18 9
abbrev mC:=h Br phV
abbrev phW:=a xE xE
abbrev Ei:=a phW phW
abbrev phX:=mz 16 18 6
abbrev phY:=my 18 31 13
abbrev Ej:=c phY phY
abbrev p30:=f (u (f (d (f (f (d (d (d p3B (d p3C (d p3D (d Hs (d p3E Ht))))) (d (j p3F (N cQ)) (d p3G (d Hu (d p3H (d Hv (d p3I p3J))))))) (d (d p3K (d Hw (d p3L (d p3M (d Hx (d p3N Hy)))))) (d (d Hz (d p3O HA)) (d HB (d p3P (d p3Q (d HC (d p3R p3S)))))))) (N (V (U Eg)))) (N (V (U Eg)))) (d (f (d (j p3T (N (V b8))) (d (j p3U (N aC)) (f (j p3V (N (V aX))) (N (V (U aJ)))))) (N (V kR))) (f (d (f (j p3W (N (V aX))) (N (V aH))) (d (f (j p3X (N (V dW))) (N (V bY))) (d (f (f (j p3Y (N aB)) (N (U (V (U aA))))) (N (V (U aA)))) (j p3Z (N qT))))) (N (V (a CS dJ)))))) (N (V (U (a (a bR (h phP phP)) phR))))) (N (V (b (e tK (a (a (g cZ (c phS phS)) hR) phT)) (a (a (r aH phU) (b mC (a BG BG))) Ei))))) (N (V (a (i kP (c phX phX)) Ej)))
abbrev phZ:=h f3 f3
abbrev Ek:=b phZ phZ
abbrev ph0:=b Ek Ek
abbrev ph1:=b lC lC
abbrev ph2:=b ph1 ph1
abbrev ph3:=i ph2 ph2
abbrev ph4:=a (i (b lC phB) ph0) ph3
abbrev ph5:=c D8 D8
abbrev El:=i o3 o3
abbrev ph6:=a Zg (o c2 El)
abbrev ph7:=a (b aL ph5) ph6
abbrev ph8:=mz 14 19 7
abbrev ph9:=W a7 (q qL aT)
abbrev piA:=mz 2 19 1
abbrev piB:=h piA piA
abbrev piC:=a aL wB
abbrev piD:=mz 6 19 3
abbrev piE:=mz 4 19 1
abbrev piF:=a (a Eb (a (o b3 jO) Yy)) (a tN (c piE piE))
abbrev piG:=my 5 38 2
abbrev piH:=mz 8 11 4
abbrev tP:=a pfF (c piH piH)
abbrev piI:=b tP tP
abbrev piJ:=mz 31 36 13
abbrev piK:=t dA j9
abbrev Em:=b tJ D6
abbrev piL:=b iY iY
abbrev En:=b piL piL
abbrev piM:=e (c piJ piJ) (p Ej (i (i (b piK y5) Em) (b En En)))
abbrev tQ:=a kP kP
abbrev piN:=b bR fR
abbrev Eo:=i fR piN
abbrev piO:=a (i Ee piN) Eo
abbrev Ep:=i fR fR
abbrev Er:=b bS (b hV hV)
abbrev Es:=i Op Er
abbrev piP:=c D7 D7
abbrev piQ:=a lI pg7
abbrev piR:=my 4 146 12
abbrev piS:=a f3 piB
abbrev piT:=h piS piS
abbrev piU:=a UK (b piT piT)
lemma p31:M 1 6 2 0 0 0 0 1 0 122 0:=P rfl
lemma p32:M 1 3 3 0 3 0 0 1 0 128 0:=P rfl
lemma p33:M 1 2 2 0 0 0 0 1 0 131 0:=P rfl
lemma p34:M 1 3 3 0 3 0 0 1 0 133 0:=P rfl
lemma p35:M 2 1 4 0 0 2 1 1 0 139 0:=Q rfl
lemma p36:M 2 1 4 0 0 2 1 1 0 141 0:=Q rfl
lemma p37:M 2 1 4 0 0 2 1 1 0 150 0:=Q rfl
lemma p39:M 1 6 3 0 6 0 0 1 0 153 0:=P rfl
lemma p4A:M 1 3 3 0 3 0 0 1 0 159 0:=P rfl
lemma p4B:M 1 6 2 0 0 0 0 1 0 162 0:=P rfl
lemma p4C:M 1 2 2 0 0 0 0 1 0 168 0:=P rfl
lemma p4D:M 1 2 2 0 0 0 0 1 0 170 0:=P rfl
lemma p4E:M 1 4 4 0 4 1 0 1 0 172 0:=P rfl
lemma p4F:M 1 8 4 0 8 1 0 1 0 176 0:=P rfl
abbrev piV:=O 0 cH cH
abbrev Et:=a pO (a piV piV)
abbrev piW:=my 10 31 13
abbrev piX:=my 10 16 5
abbrev Eu:=a (c piW piW) (a kO (c piX piX))
lemma p4H:M 1 6 2 0 0 0 0 1 0 184 0:=P rfl
lemma p4I:M 1 3 3 0 3 0 0 1 0 190 0:=P rfl
lemma p4J:M 1 6 2 0 0 0 0 1 0 193 0:=P rfl
lemma p4K:M 1 15 3 0 15 0 0 1 0 199 0:=P rfl
lemma p4L:M 1 16 2 0 0 0 0 1 0 214 0:=P rfl
abbrev mD:=my 2 16 16
lemma p4M:M 1 16 4 0 16 1 0 1 0 230 0:=P rfl
abbrev piY:=my 3 32 14
abbrev piZ:=my 7 15 5
abbrev Ev:=b tJ (c piZ piZ)
abbrev tR:=i k6 k6
abbrev pi0:=a tR tR
abbrev Ew:=b pi0 pi0
abbrev pi1:=a Ev Ew
abbrev p4P:=d (f (f (d (f (d (f (d (f (j p31 (N (V aX))) (N (V (U aJ)))) (d (j p32 (N aC)) (d (f (j p33 (N aB)) (N (U (V (U aA))))) (j p34 (N aC))))) (N (V (a j2 j2)))) (f (d (d H2 (d LH (d H3 (d p35 (d H4 (d p36 LI)))))) (d (d LJ (d H6 (d H7 H8))) (d H9 (d LK (d Ia (d p37 (d Ib Ic))))))) (N (V (U (my 2 17 10)))))) (N (V (U Eg)))) (d (f (d (j p39 (N (V b8))) (d (j p4A (N aC)) (f (j p4B (N (V aX))) (N (V (U aJ)))))) (N (V kR))) (f (d (d (f (f (j p4C (N aB)) (N (U (V (U aA))))) (N (V (U aA)))) (d (f (f (j p4D (N aB)) (N (U (V (U aA))))) (N (V (U aA)))) (j p4E (N qT)))) (j p4F (N (V (my 4 8 6))))) (N (V (q p4 cH)))))) (N (V Et))) (N (V Eu))) (f (d (f (d (d (f (j p4H (N (V aX))) (N (V (U aJ)))) (d (j p4I (N aC)) (f (j p4J (N (V aX))) (N (V (U aJ)))))) (j p4K (N (V c3)))) (N (V (a (a hD z6) c4)))) (f (d (f (j p4L (N (V mD))) (N (V tO))) (f (j p4M (N (V (my 4 16 12)))) (N (V (U (my 2 16 10)))))) (N (V (c piY piY))))) (N (V (a pi1 pi1))))
abbrev pi2:=my 2 62 26
abbrev Ex:=h c0 c0
abbrev Ey:=a (h pi2 pi2) (a phR (a kT Ex))
abbrev Ez:=h Ey Ey
abbrev pi3:=b Ez Ez
abbrev EA:=h y4 y4
abbrev mE:=a aG EA
abbrev mF:=a (e eS oR) mE
abbrev pi4:=a mE mE
abbrev pi5:=a mF pi4
abbrev pi6:=o Rd fG
abbrev pi7:=c (mz 5 31 5) (my 5 31 31)
abbrev pi8:=my 5 62 26
abbrev pi9:=c pi8 pi8
abbrev EB:=b a5 a5
abbrev pjA:=b EB EB
abbrev EC:=i pjA pjA
abbrev pjB:=i h9 h9
abbrev pjC:=my 18 62 26
abbrev ED:=c pjC pjC
abbrev pjD:=mz 16 18 5
abbrev EE:=a Ej (i kP (c pjD pjD))
abbrev pjE:=a ED EE
abbrev EF:=a L4 eR
abbrev pjF:=a (i (o bL zW) f7) (g lJ (g lJ (g lJ (b EF (b EF EF)))))
abbrev pjG:=a (p Ep (b (b (c (mr 4 18) (my 4 18 5)) tN) (a f7 f7))) (b pjF pjF)
abbrev pjH:=my 9 15 5
abbrev pjI:=c (my 9 15 10) (mz 9 15 6)
abbrev EG:=i (c pjH pjH) pjI
abbrev pjJ:=i f7 f7
abbrev pjK:=i EG (i pjJ pjJ)
abbrev pjL:=my 2 15 6
abbrev pjM:=h pjL pjL
abbrev tS:=Z 3 0 0 (V CS) (V (U xM))
abbrev pjN:=i tS tS
abbrev pjO:=a pjN pjN
abbrev pjP:=a (Y 27 0 0 pO (U (a bR pjM))) (a pjO pjO)
abbrev pjQ:=a (e tK (a (a (i Ll mB) hR) phT)) pjP
abbrev tT:=a p4 p4
abbrev EH:=a tT tT
abbrev pjR:=a Et (a (O 0 oG tT) EH)
abbrev pjS:=my 10 62 26
abbrev pjT:=c pjS pjS
abbrev pjU:=a pjT Eu
abbrev pjV:=a (a (o gT phU) Oa) Ei
abbrev pjW:=a y3 Ei
abbrev pjX:=c (my 4 16 16) (mz 4 16 4)
abbrev pjY:=a tL pjX
abbrev pjZ:=a pjY pjY
abbrev tU:=a (e eS o7) mE
abbrev pj0:=my 3 62 26
abbrev pj1:=my 9 62 26
abbrev pj2:=c pj1 pj1
abbrev pj3:=b (b (l pjZ (b tU (c pj0 pj0))) pj2) ED
abbrev pj4:=my 3 10 0
abbrev pj5:=a (i (b (a rQ (b aE (c pj4 pj4))) Ek) ph0) ph3
abbrev pj6:=b pj5 pj5
abbrev pj7:=a nT z6
abbrev d6:=mz 2 31 1
abbrev dB:=a bR Ex
abbrev mG:=b dB dB
abbrev e6:=g d6 mG
abbrev EI:=a kS R5
abbrev tV:=c (mz 5 16 5) (my 5 16 16)
abbrev pj8:=a EI tV
abbrev pj9:=l ED (l pj2 (b (a (e c4 pj7) e6) (a pj8 pi7)))
abbrev pkA:=a (g bB a9) bP
abbrev gH:=c (mz 3 16 3) (my 3 16 16)
lemma p44:M 1 2 2 0 0 0 0 1 0 246 0:=P rfl
lemma p45:M 1 2 2 0 0 0 0 1 0 248 0:=P rfl
lemma p46:M 1 3 3 0 3 0 0 1 0 250 0:=P rfl
lemma p47:M 1 3 3 0 3 0 0 1 0 253 0:=P rfl
lemma p48:M 1 2 2 0 0 0 0 1 0 256 0:=P rfl
lemma p49:M 1 3 3 0 3 0 0 1 0 258 0:=P rfl
lemma p5A:M 1 2 4 0 4 0 0 1 0 261 0:=P rfl
lemma p5B:M 1 3 3 0 3 0 0 1 0 268 0:=P rfl
lemma p5C:M 1 2 2 0 0 0 0 1 0 271 0:=P rfl
lemma p5D:M 1 3 3 0 3 0 0 1 0 273 0:=P rfl
lemma p5E:M 1 15 3 0 15 0 0 1 0 276 0:=P rfl
lemma p5F:M 1 16 2 0 0 0 0 1 0 291 0:=P rfl
abbrev cL:=g d6 dB
lemma p5I:M 1 15 3 0 15 0 0 1 0 307 0:=P rfl
lemma p5J:M 1 16 2 0 0 0 0 1 0 322 0:=P rfl
lemma p5K:M 1 15 3 0 15 0 0 1 0 338 0:=P rfl
lemma p5L:M 1 16 2 0 0 0 0 1 0 353 0:=P rfl
lemma p5M:M 2 1 4 0 0 2 1 1 0 369 0:=Q rfl
lemma p5N:M 2 1 4 0 0 2 1 1 0 370 0:=Q rfl
lemma p5O:M 2 1 4 0 0 2 1 1 0 371 0:=Q rfl
lemma p5P:M 2 1 4 0 0 2 1 1 0 372 0:=Q rfl
lemma p5Q:M 2 1 4 0 0 2 1 1 0 373 0:=Q rfl
lemma p5R:M 2 1 4 0 2 2 0 1 0 374 0:=Q rfl
lemma p5S:M 1 3 4 0 0 2 0 1 0 375 0:=P rfl
lemma p5T:M 1 2 4 0 4 0 0 1 0 378 0:=P rfl
lemma p5U:M 2 1 4 0 0 2 1 1 0 380 0:=Q rfl
lemma p5V:M 2 1 4 0 0 2 1 1 0 381 0:=Q rfl
lemma p5W:M 2 1 4 0 0 2 1 1 0 382 0:=Q rfl
lemma p5X:M 2 1 4 0 2 2 0 1 0 383 0:=Q rfl
lemma p5Y:M 2 1 4 0 0 2 1 1 0 384 0:=Q rfl
lemma p5Z:M 2 1 4 0 0 2 1 1 0 385 0:=Q rfl
lemma p50:M 2 1 4 0 0 2 1 1 0 386 0:=Q rfl
lemma p51:M 2 1 4 0 0 2 1 1 0 387 0:=Q rfl
lemma p52:M 2 1 4 0 0 2 1 1 0 388 0:=Q rfl
lemma p53:M 2 1 4 0 0 2 1 1 0 389 0:=Q rfl
lemma p54:M 2 1 4 0 2 2 0 1 0 390 0:=Q rfl
lemma p55:M 1 3 4 0 0 2 0 1 0 391 0:=P rfl
lemma p56:M 1 2 4 0 0 2 0 1 0 394 0:=P rfl
lemma p57:M 2 1 4 0 0 2 1 1 0 396 0:=Q rfl
lemma p58:M 2 1 4 0 2 2 0 1 0 397 0:=Q rfl
lemma p59:M 2 1 4 0 0 2 1 1 0 398 0:=Q rfl
lemma p6A:M 2 1 4 0 2 2 0 1 0 399 0:=Q rfl
lemma p6B:M 1 5 4 0 0 2 0 1 0 400 0:=P rfl
abbrev pkB:=my 4 5 5
lemma p6C:M 1 2 4 0 0 2 0 1 0 405 0:=P rfl
lemma p6D:M 2 1 4 0 0 2 1 1 0 407 0:=Q rfl
lemma p6E:M 2 1 4 0 0 2 1 1 0 408 0:=Q rfl
lemma p6F:M 2 1 4 0 0 2 1 1 0 409 0:=Q rfl
lemma p6G:M 2 1 4 0 0 2 1 1 0 410 0:=Q rfl
lemma p6H:M 2 1 4 0 0 2 1 1 0 411 0:=Q rfl
lemma p6I:M 2 1 4 0 0 2 1 1 0 412 0:=Q rfl
lemma p6J:M 2 1 4 0 2 2 0 1 0 413 0:=Q rfl
lemma p6K:M 2 1 4 0 0 2 1 1 0 414 0:=Q rfl
lemma p6L:M 2 1 4 0 0 2 1 1 0 415 0:=Q rfl
lemma p6M:M 2 1 4 0 0 2 1 1 0 416 0:=Q rfl
lemma p6N:M 2 1 4 0 0 2 1 1 0 417 0:=Q rfl
lemma p6O:M 2 1 4 0 0 2 1 1 0 418 0:=Q rfl
lemma p6P:M 2 1 4 0 0 2 1 1 0 419 0:=Q rfl
lemma p6Q:M 2 1 4 0 2 2 0 1 0 420 0:=Q rfl
lemma p6R:M 1 3 4 0 0 2 0 1 0 421 0:=P rfl
lemma p6S:M 2 1 4 0 0 2 1 1 0 424 0:=Q rfl
lemma p6T:M 2 1 4 0 0 2 1 1 0 425 0:=Q rfl
lemma p6U:M 2 1 4 0 0 2 1 1 0 426 0:=Q rfl
lemma p6V:M 2 1 4 0 0 2 1 1 0 427 0:=Q rfl
lemma p6W:M 2 1 4 0 0 2 1 1 0 428 0:=Q rfl
lemma p6X:M 2 1 4 0 0 2 1 1 0 429 0:=Q rfl
lemma p6Y:M 2 1 4 0 2 2 0 1 0 430 0:=Q rfl
lemma p60:M 1 15 3 0 15 0 0 1 0 431 0:=P rfl
lemma p61:M 1 16 2 0 0 0 0 1 0 446 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma p62:M 1 31 5 0 31 2 0 1 0 462 0:=P rfl
abbrev pkC:=i mB tS
abbrev pkD:=a pkC pkC
abbrev p65:=d (d (f (d (d (d (f (d (f (j p44 (N aB)) (N (U (V (U aA))))) (d (f (j p45 (N aB)) (N (U (V (U aA))))) (j p46 (N aC)))) (N (V (U yC)))) (f (d (j p47 (N aC)) (d (f (j p48 (N aB)) (N (U (V (U aA))))) (j p49 (N aC)))) (N (V (U dS))))) (d (d (j p5A (N bH)) (f PU (N (V (U n9))))) (f (d (j p5B (N aC)) (d (f (j p5C (N aB)) (N (U (V (U aA))))) (j p5D (N aC)))) (N (V (U dS)))))) (d (f (j p5E (N (V c3))) (N (V (U dA)))) (f (j p5F (N (V mD))) (N (V Ex))))) (N (V (a (c (mz 5 30 3) (my 5 30 18)) (g d6 (g d6 cL)))))) (f (d (d (j p5I (N (V c3))) (f (j p5J (N (V mD))) (N (V (U c0))))) (d (j p5K (N (V c3))) (f (j p5L (N (V mD))) (N (V (U c0)))))) (N (V pjV)))) (f (d (f (d (d (d (d p5M (d p5N (d p5O (d p5P (d p5Q p5R))))) (d (j p5S (N pT)) (d (j p5T (N aS)) (d p5U (d p5V (d p5W p5X)))))) (d (d p5Y (d p5Z (d p50 (d p51 (d p52 (d p53 p54)))))) (d (j p55 (N pT)) (d (j p56 (N cQ)) (d p57 (d p58 (d p59 p6A))))))) (d (d (j p6B (N (V pkB))) (d (j p6C (N cQ)) (d p6D (d p6E (d p6F (d p6G (d p6H (d p6I p6J)))))))) (d (d p6K (d p6L (d p6M (d p6N (d p6O (d p6P p6Q)))))) (d (j p6R (N pT)) (d p6S (d p6T (d p6U (d p6V (d p6W (d p6X p6Y)))))))))) (N (V (U (my 2 62 36))))) (d (f (d (j p60 (N (V c3))) (f (j p61 (N (V mD))) (N (V (U c0))))) (N (V mE))) (j p62 (N (V (ml 5 31 0 31 25 0)))))) (N (V (a (a (g (my 2 30 18) (a hL bS)) (a pkD pkD)) pjP))))
abbrev pkE:=my 9 247 102
abbrev pkF:=c pkE pkE
abbrev mH:=a eP eP
abbrev mI:=a eS hX
abbrev EJ:=e (a mH mI) mF
abbrev pkG:=a hH EA
abbrev pkH:=a pkG pkG
abbrev pkI:=a tU pkH
abbrev pkJ:=e EJ pkI
abbrev pkK:=my 5 247 102
abbrev pkL:=my 11 247 102
abbrev pkM:=my 18 247 102
abbrev pkN:=my 2 247 145
abbrev i0:=a (a mH (a eP EA)) pkH
abbrev EK:=e i0 pkI
abbrev i1:=my 2 123 72
abbrev EL:=g i1 i0
abbrev tW:=g i1 EL
abbrev pkO:=my 11 123 51
abbrev pkP:=c pkO pkO
abbrev pkQ:=b (g i1 (g i1 (g i1 tW))) pkP
abbrev pkR:=my 18 123 51
abbrev pkS:=my 9 123 51
abbrev EM:=c LM (mz 4 8 4)
abbrev pkT:=e (c (my 4 15 15) (mz 4 15 4)) (a OQ EM)
abbrev pkU:=m i0 (n (e (b mH mH) pkT) (l mF mF))
abbrev pkV:=my 4 124 51
abbrev pkW:=a zP cH
abbrev pkX:=q pkW eU
abbrev EN:=a hU gH
abbrev EO:=a a2 gH
abbrev pkY:=b (a (e d5 pkX) Et) (a (a EN EN) (a EO (c (mz 3 31 3) (my 3 31 31))))
abbrev pkZ:=my 9 124 51
abbrev pk0:=c pkZ pkZ
abbrev pk1:=b (l (c pkV pkV) pkY) pk0
abbrev pk2:=my 18 124 51
abbrev pk3:=my 5 124 51
abbrev EP:=y (m (b pkQ pkQ) (m (c pkR pkR) (m (c pkS pkS) (m tW pkU)))) (k (b pk1 (c pk2 pk2)) (l pk1 (l pk0 (b pkY (c pk3 pk3)))))
lemma qdJ:M 2 493 292 49 71964 0 356 1 0 0 0:=J 25 (J 12 (J 6 (K 3 p1A p3A) (K 3 (K 2 (f p30 (N (V (b ph4 ph4)))) (N (l (l (a (b ph7 ph7) (a (i Ea Ea) (c ph8 ph8))) (b (g (a (e e0 ph9) (a dY piB)) (a (b piC piC) (a (a lM lM) (c piD piD)))) (b piF piF))) (e (b (g aW BB) (b f5 BB)) (b (b (b (e aL (a sN aE)) (c piG piG)) (a tP tP)) (a piI piI)))))) (N (l (e piM piM) (l (a (a tQ piO) (a tQ (a Ep Es))) (b (b (a (e lF (e ph5 (e piP (a Bh g3)))) (h piQ piQ)) (c piR piR)) (a piU piU))))))) (K 6 (K 3 (u (K 2 p4P (N (V (k pi3 (k Ez (z Ey (l pi5 pi5))))))) (N (V (b (l pi3 (a (b (a (e (c (mz 5 15 5) (my 5 15 15)) (a pi6 wL)) pi7) pi9) (a (a (i dL (b a5 h9)) EC) (a pjB pjB)))) pjE)))) (N (V (k (b (a pjG (a pjK pjK)) pjE) (l (b (b pjQ (b pjR pjR)) pjU) (b (b pjQ (a pjV pjW)) pjU)))))) (N (F 3 (p (p pj3 pj3) (i (b pjG EE) pj6)) (p (p pj9 pj9) (p pj6 (l EE (b (b (e (b (a aG eS) d5) (a (a (t dS pkA) pV) (g c0 gH))) pjW) Eu)))))))) (K 12 (K 6 (K 5 (K 2 (f p65 (N (V pkF))) (N (V (b (b pkJ (c pkK pkK)) (c pkL pkL))))) (N (V (B 5 (c pkM pkM) (B 5 pkF (m (z pkN (z pkN pkJ)) (k EK (l EK EK)))))))) (N (V EP))) (N (V (B 6 EP EP))))
abbrev pk4:=c kH kH
abbrev gI:=my 3 123 68
abbrev pk5:=c (mz 4 30 3) (b dO dO)
abbrev pk6:=my 2 31 8
abbrev pk7:=my 2 16 5
abbrev e7:=a (h pk6 pk6) (a c1 (h pk7 pk7))
abbrev pk8:=c (mz 4 62 3) (b e7 e7)
abbrev pk9:=a (a pk5 Ng) pk8
abbrev EQ:=my 9 123 55
abbrev tX:=c EQ (c EQ EQ)
abbrev ER:=my 18 123 55
abbrev ES:=c ER (c ER ER)
abbrev mJ:=o aI X7
abbrev mK:=a xV bO
abbrev tY:=e mK mK
abbrev plA:=a EI EI
abbrev tZ:=a jY k8
abbrev ET:=a tZ tV
abbrev plB:=r aR Xr
abbrev plC:=a plB tV
abbrev EU:=my 5 123 55
abbrev plD:=c EU (c EU EU)
abbrev plE:=b (b pk9 plD) tX
abbrev plF:=a (a bN a2) (a bO bO)
abbrev plG:=r aY bN
abbrev plH:=a (a kL kL) (a (a cA cA) aL)
abbrev gJ:=my 3 123 71
abbrev plI:=a zL zL
abbrev EV:=my 5 123 52
abbrev EW:=my 9 123 52
abbrev EX:=c EW (c EW EW)
abbrev plJ:=b (b (g gJ (h gJ (a (a mJ (a hU bO)) plI))) (c EV (c EV EV))) EX
abbrev plK:=b plJ plJ
abbrev EY:=my 18 123 52
abbrev plL:=c EY (c EY EY)
abbrev plM:=a pkA aO
abbrev plN:=n (e mJ (e a2 plM)) tY
abbrev plO:=a iB iB
abbrev plP:=a hL tO
abbrev EZ:=a plP plP
abbrev plQ:=h gJ (c gJ (a (a (h (my 2 30 20) d5) cL) EZ))
abbrev p7I:=J 6 (K 3 (K 3 (f (f (f (f (d (d (d (d (d (j vN (d IC (N (V (U cP))))) (N (U (V dD)))) (N (V (U BF)))) (N (V (U pk4)))) (N (V (U (a pk4 (g (my 2 16 9) (a fM a7))))))) (N (V (U (h (my 2 62 49) (a hW hW)))))) (N (V (U gI)))) (N (V (g (c gI gI) pk9)))) (N (V tX))) (N (V ES))) (N (V (m ES (m tX (b (x gI (x gI (E 3 gI (n (e mJ mK) tY)))) (c (my 5 123 96) (a (a plA ET) (a plC (a pF tV)))))))))) (N (V (m (b plE plE) (m ES (m tX (b (x gI (y (h plF plF) (h (e (n plG (e kB kB)) mK) plH))) plD))))))) (N (F 3 (m plK (m plL (m EX (b (x gJ (x gJ (E 3 gJ plN))) (c (my 5 123 93) (a (a plA pj8) (a (a tZ plO) plC))))))) (m plK (m plL (m EX (m plQ (g plN plQ)))))))
abbrev mL:=my 3 123 69
abbrev E0:=a mJ (a kA bO)
abbrev plR:=a E0 plH
abbrev plS:=h mL plR
abbrev E1:=my 5 123 54
abbrev plT:=c E1 (c E1 E1)
abbrev E2:=my 9 123 54
abbrev plU:=c E2 (c E2 E2)
abbrev plV:=b (b (g mL plS) plT) plU
abbrev plW:=b plV plV
abbrev E3:=my 18 123 54
abbrev plX:=c E3 (c E3 E3)
abbrev plY:=my 2 31 10
abbrev plZ:=my 2 62 24
abbrev E4:=a (a D2 (h plY plY)) (h plZ plZ)
abbrev pl0:=h (my 2 16 12) eU
abbrev E5:=a bS pl0
abbrev pl1:=a E5 E5
abbrev pl2:=g E4 (a (a (h (my 2 30 22) (a (Z 1 0 0 (U (V dM)) dJ) eU)) cL) pl1)
abbrev E6:=a xR hX
abbrev pl3:=e hK (a (g cZ a4) aO)
abbrev mM:=my 3 31 17
abbrev pl4:=c mM mM
abbrev pl5:=h pl4 pl4
abbrev t0:=a iT aL
abbrev E7:=my 9 31 14
abbrev pl6:=c E7 (c E7 E7)
abbrev E8:=my 18 31 14
abbrev pl7:=c E8 E8
abbrev pl8:=c E8 pl7
abbrev pl9:=my 6 16 7
abbrev pmA:=a (g hM (g kH (b hN hN))) (c (my 8 16 8) (b tT (c pl9 pl9)))
abbrev pmB:=c zQ (g (a aQ aT) Wx)
abbrev E9:=a (g bS (h hN hN)) (i pmB pmB)
abbrev pmC:=T (Z 6 0 0 (U (V (U cW))) Zw) (c (mz 5 5 3) kS)
abbrev pmD:=a (c pE c4) (a pmC pmC)
abbrev pmE:=b pmD pmD
abbrev pmF:=g cL E9
abbrev pmG:=my 18 62 23
abbrev pmH:=my 9 62 23
abbrev pmI:=c pmH pmH
abbrev pmJ:=W d5 pkX
abbrev pmK:=my 3 62 23
abbrev Fa:=my 5 62 31
abbrev gK:=my 3 62 31
abbrev t1:=c gK gK
abbrev pmL:=g gK (g gK (g gK (g gK pk8)))
abbrev Fb:=my 7 62 31
abbrev pmM:=my 2 124 72
abbrev pmN:=a tM (g c0 pjX)
abbrev pmO:=a pmN pmN
abbrev pmP:=my 9 124 52
abbrev pmQ:=my 18 124 52
abbrev pmR:=i c4 (b bR kW)
abbrev pmS:=a pmR (i kW kW)
abbrev pmT:=mz 16 18 3
abbrev pmU:=my 9 16 3
abbrev pmV:=b hJ kI
abbrev pmW:=mz 5 8 1
abbrev pmX:=c pmW pmW
abbrev t2:=b e6 e6
abbrev pmY:=i (l pmS (e (c pmT pmT) (p (c pmU pmU) (b (a pmV pmX) (a qK fJ))))) (i (b e6 (b dB t2)) (b t2 t2))
abbrev pmZ:=c mL mL
abbrev Fc:=my 8 123 54
abbrev pm0:=b (b plS (h pmZ pmZ)) (c Fc (c Fc Fc))
abbrev pm1:=my 3 31 19
abbrev Fd:=mz 3 5 1
abbrev Fe:=a pK pK
abbrev Ff:=my 10 61 27
abbrev Fg:=my 10 31 14
abbrev Fh:=o Al QE
abbrev pm2:=b Fh Fh
abbrev Fi:=my 3 16 9
abbrev Fj:=my 5 16 7
abbrev pm3:=c Fj (c Fj Fj)
abbrev Fk:=my 3 124 70
abbrev t3:=a mK t0
abbrev Fl:=my 10 62 27
abbrev Fm:=c Fl Fl
abbrev pm4:=c Fl Fm
abbrev pm5:=a (a o2 cL) EZ
abbrev Fn:=my 3 123 53
abbrev pm6:=h pm5 (h Fn (c Fn Fn))
abbrev pm7:=my 2 31 12
abbrev pm8:=my 2 62 25
abbrev pm9:=my 3 124 53
abbrev pnA:=e (a pm6 pm6) (C 1 (my 5 247 127) (e (g (a (a D2 (h pm7 pm7)) (h pm8 pm8)) pm5) (b (a (e d5 (q (q (h cZ dQ) cH) eU)) (a d5 EH)) (c pm9 pm9))))
abbrev pnB:=l pnA pnA
abbrev pnC:=k pnB pnB
abbrev pnD:=c pG pG
abbrev pnE:=h dP dP
abbrev pnF:=i pnE pnE
abbrev Fo:=my 11 31 14
abbrev Fp:=b (a (b pH (h pnD pnD)) (a pnF pnF)) (c Fo (c Fo Fo))
abbrev pnG:=my 3 123 70
abbrev Fq:=my 5 123 53
abbrev Fr:=my 9 123 53
abbrev mN:=my 3 247 138
abbrev Fs:=my 11 247 109
abbrev pnH:=B 7 (w (y (a pm0 pm0) (y (a (b (a (g NV pk5) (g pm1 (g pm1 (a (a (r (X 3 0 0 aC (V aC)) (h Fd (c Fd Fd))) Fe) (a Fe Fe))))) (c Ff (c Ff Ff))) (a (b (g mM (g mM (h mM t0))) (c Fg (c Fg Fg))) (o (i (a Aj Ai) pm2) (b (g Fi (g Fi (h Fi (a cT aE)))) (b pm3 pm3))))) (b (x Fk (x Fk (E 3 Fk (e tY t3)))) (a pm4 pm4)))) pnC) (w (y (a (a (a (i (i (b (g pG pH) (c j6 pgJ)) (c Ef phM)) (i Fh pm2)) Fp) (a Fp Fp)) (b (b (g pnG (h pnG (a E0 plI))) (c Fq (c Fq Fq))) (c Fr (c Fr Fr)))) (b (x mN (x mN (x mN (x mN (E 3 mN (n (e E0 t3) (e t3 t3))))))) (c Fs (c Fs Fs)))) pnC)
lemma qdK:M 3 493 292 53 71960 0 597 1 2 0 0:=K 28 (J 13 p7I (N (V (F 7 (F 3 (m plW (m plX (C 3 (my 19 123 69) (m (g E4 (g E4 pl2)) (b (m (a (a fO mI) (a E6 E6)) (n (e (c (mz 3 30 3) (my 3 30 30)) xW) (e pl3 pl3))) pl2))))) (m plW (m plX (m plU (b (x mL (h (n (e mJ (a Lz bO)) tY) plR)) plT))))) (F 3 (l (a (b (b (m (a pl5 pl5) (x (my 3 62 34) (a (a (a (L 3 Pv Qz) (h aO aO)) (h bO bO)) (h t0 t0)))) (a pl6 pl6)) (a pl8 pl8)) (b (a (b pmA pmA) (b E9 E9)) (a (b pmE pmE) (b pmF pmF)))) (a (C 1 (my 37 62 28) (l (c pmG pmG) (l pmI (b (g pmJ (c pmK pmK)) (a ET ET))))) (b (b (c Fa (c Fa Fa)) (g t1 (g gK pmL))) (b (c Fb (c Fb Fb)) (b (h t1 t1) (g t1 pmL)))))) (C 3 (my 73 124 63) (k (b (b (b (t pmM (t pmM (a tU pi4))) (a pmO pmO)) (c pmP pmP)) (c pmQ pmQ)) (e pmY pmY)))))))) (N (V (B 14 pnH pnH)))
lemma p7U:M 1 2 4 0 2 2 0 1 2 0 0:=P rfl
lemma p7V:M 3 2 1 0 0 0 3 1 3 0 0:=R rfl
lemma p7W:M 3 2 1 0 0 0 3 1 3 0 1:=R rfl
abbrev t4:=c (mz 3 18 3) (my 3 18 18)
abbrev pnI:=c (mz 3 36 3) (my 3 36 36)
abbrev Ft:=g (my 2 36 18) pnI
abbrev pnJ:=my 2 74 37
abbrev pnK:=c (mz 3 37 3) (my 3 37 37)
abbrev Fu:=a dZ (a aL (a iH aE))
abbrev pnL:=t (my 2 292 250) (a (a (e dZ (e aL (a Vb Ad))) Fu) (a Fu Fu))
abbrev pnM:=my 4 146 125
abbrev pnN:=mz 2 36 1
abbrev pnO:=mz 2 73 1
abbrev pnP:=a k2 dJ
abbrev Fv:=a dY dY
abbrev pnQ:=a Fv (a dY D9)
abbrev pnR:=h pnQ pnQ
abbrev pnS:=h pnR pnR
abbrev pnT:=h (C 1 pnM (C 1 pnM (b (a (e (h pnN pnN) (e e0 (W a7 mA))) (h pnO pnO)) (a (a (a (a aH sB) mC) (a pnP pnP)) (h (mz 2 74 1) pnJ))))) (a pnS pnS)
abbrev Fw:=my 3 7 3
abbrev pnU:=h Fw (c Fw Fw)
abbrev pnV:=T cA (h pnU pnU)
abbrev Fx:=mz 7 19 3
abbrev Fy:=c Fx (c Fx Fx)
abbrev pnW:=a (a (a pnV pnV) Fy) (a Fy Fy)
abbrev pnX:=c (my 3 18 17) (a dP bW)
abbrev Fz:=mz 3 37 1
abbrev pnY:=a (a pnX pnX) (h Fz (c Fz Fz))
abbrev FA:=mz 3 5 2
abbrev pnZ:=a (q kG (h FA (c FA FA))) Zy
abbrev FB:=mz 3 37 2
abbrev pn0:=a (a pnZ pnZ) (h FB (c FB FB))
abbrev pn1:=C 3 (my 15 146 72) (m (a pnW pnW) (x (a pnY pnY) (h (e (n pnI (n t4 (n iH (e nF nF)))) (a (a (a Y5 iH) t4) pnK)) (a pn0 pn0))))
abbrev gL:=q bQ bQ
abbrev FC:=mz 4 36 2
abbrev pn2:=mz 15 18 4
abbrev pn3:=my 7 19 8
abbrev FD:=g dQ EM
abbrev pn4:=i FD FD
abbrev pn5:=my 9 16 4
abbrev pn6:=l (e (b (b (g (my 2 36 27) (a gL gL)) (c (my 4 36 18) FC)) (c (my 8 36 18) (mz 8 36 4))) (e (c pn2 pn2) (l (c pn3 pn3) (a (i (g cZ o0) Xg) pn4)))) (e (c (my 16 36 18) (mz 16 36 8)) (e (c (my 16 18 9) (mz 16 18 8)) (p (c pn5 pn5) (b (a (g cZ (g dQ g9)) pmX) plO))))
abbrev pn7:=a e0 iY
abbrev pn8:=my 4 146 8
abbrev FE:=h zX zX
abbrev pn9:=a lI (a (a fM cI) FE)
abbrev poA:=h pn9 pn9
abbrev poB:=b poA poA
abbrev poC:=C 1 (n pn6 pn6) (l (a (a tQ pmS) (a tQ (a pmR Eo))) (b (b (a (e (h lI lI) (a (a (a BL g3) piP) (c Ec Ec))) (a (c FC FC) (h pn7 pn7))) (c pn8 pn8)) (a poB poB)))
abbrev p8M:=J 10 (J 6 (J 2 (J 2 (d (f (f (f (f (f (f (j p7U (f (f p7V p7W) (N (U (V a9))))) (N (U (V pU)))) (N (U dL))) (N (U (g phV t4)))) (N (U Ft))) (N (U (g pnJ (c (mz 3 74 3) (my 3 74 74)))))) (N (U (g (my 2 146 76) (a (a (a (a dE iH) t4) pnK) (c (mz 3 73 3) (my 3 73 73))))))) (N (U (my 4 292 250)))) (N (U (v pnL pnL)))) (N (e pnT pnT))) (N (y pn1 pn1))) (N (A 5 poC poC))
abbrev poD:=g f2 (g aW f5)
abbrev poE:=b U1 poD
abbrev poF:=my 18 31 11
abbrev poG:=c poF poF
abbrev poH:=b D1 D1
abbrev poI:=b tL tL
abbrev poJ:=r cD mB
abbrev poK:=my 4 19 6
abbrev poL:=p poG (p (i poH (g oK (g dA poI))) (b (b (e (b lH lH) (a poJ (c pkB (mz 4 5 4)))) (c poK poK)) En))
abbrev poM:=p poL poL
abbrev poN:=F 2 (p (b (b iF poD) poE) (b (b pgS (g f2 f5)) poE)) poM
abbrev poO:=my 4 62 22
abbrev poP:=q Li eU
abbrev FF:=a hK zM
abbrev poQ:=a EO FF
abbrev poR:=my 9 62 22
abbrev poS:=g cF lM
abbrev t5:=a poS poS
abbrev t6:=i EG (b t5 t5)
abbrev poT:=my 9 31 11
abbrev poU:=e (i t6 t6) (p poG (l (c poT poT) (e pgP (i (i AR iB) pn4))))
abbrev poV:=n (F 2 (b (b (l (c poO poO) (g (e d5 poP) poQ)) (c poR poR)) (a t6 t6)) poM) (l poU poU)
abbrev poW:=A 5 (y poN poN) poV
abbrev poX:=i z7 f7
abbrev poY:=i poX poX
abbrev poZ:=a poY poY
abbrev po0:=b poZ poZ
abbrev t7:=Y 9 0 0 gL (U mC)
abbrev mO:=g mC (g mC t7)
abbrev po1:=b mO mO
abbrev po2:=i (b (c vX (my 6 18 9)) mO) po1
abbrev po3:=my 10 10 0
abbrev po4:=o nS (c po3 po3)
abbrev po5:=my 7 73 13
abbrev po6:=a Fv (a gL iZ)
abbrev po7:=h po6 po6
abbrev po8:=a t5 t5
abbrev t8:=b t7 t7
abbrev po9:=mz 8 9 3
abbrev ppA:=c po9 po9
abbrev ppB:=my 5 8 3
abbrev ppC:=e po8 (e t8 (e ppA (i (o (g eT aT) fG) (c ppB ppB))))
abbrev ppD:=my 18 61 24
abbrev ppE:=c ppD ppD
abbrev ppF:=b eI eI
abbrev ppG:=a fR (i ppF ppF)
abbrev FG:=b ppG ppG
abbrev ppH:=my 9 61 24
abbrev ppI:=g dQ bK
abbrev ppJ:=a (g cZ ppI) KG
abbrev ppK:=e (g j4 (c (my 4 30 30) (mz 4 30 4))) (e tM ppJ)
abbrev ppL:=C 2 (k (e po0 (p po2 (i (i (b (a r0 aO) (a nM pfK)) po4) phL))) (k (b (c po5 po5) (b po7 po7)) (l ppC ppC))) (F 2 (b ppE (a (i Ep EG) FG)) (k ppE (k (c ppH ppH) (l ppK ppK))))
abbrev ppM:=a tI tI
abbrev ppN:=c ppM ppM
abbrev ppO:=mz 4 18 1
abbrev ppP:=b (b aL (c ppO ppO)) pf9
abbrev ppQ:=c ppP ppP
abbrev ppR:=my 7 19 4
abbrev ppS:=c ppR ppR
abbrev ppT:=c v2 v2
abbrev ppU:=Z 3 0 0 (V (U ppT)) (V (U ppT))
abbrev FH:=mz 4 5 3
abbrev ppV:=c FH (c FH FH)
abbrev ppW:=a ppV ppV
abbrev ppX:=c Ft Ft
abbrev ppY:=h ppX ppX
abbrev ppZ:=b ppY ppY
abbrev pp0:=mz 8 9 2
abbrev pp1:=my 5 8 2
abbrev FI:=c pp1 pp1
abbrev pp2:=a dY iZ
abbrev pp3:=h pp2 pp2
abbrev pp4:=b (e pg5 (e (c pp0 pp0) (i pi6 FI))) (b pp3 pp3)
abbrev pp5:=k (e ppN (e ppQ (l (c ppS ppS) (a (T (c (mr 4 8) (r bY fD)) (T (h v3 sS) (Z 12 0 0 (U (V (U ppU))) (V (U ppU))))) (g EB (h ppW ppW)))))) (n ppZ (C 1 pp4 pp4))
abbrev pp6:=i gB (b BH BH)
abbrev FJ:=i pp6 pp6
abbrev pp7:=my 4 4 0
abbrev pp8:=a (c pp7 pp7) aU
abbrev pp9:=a mO mO
abbrev pqA:=my 9 16 5
abbrev pqB:=my 2 10 7
abbrev pqC:=c v5 v5
abbrev pqD:=i iJ iJ
abbrev pqE:=l (e (a FJ FJ) (e FJ (i (i (b (W a3 yU) (o bC RQ)) (b pp8 pp8)) (b tZ tZ)))) (e (b pp9 pp9) (e po1 (p (c pqA pqA) (i (b (t pqB (t pqB mA)) pqC) (i pqD pqD)))))
abbrev pqF:=mz 31 36 14
abbrev pqG:=b iZ iZ
abbrev pqH:=b pqG pqG
abbrev pqI:=mz 31 73 14
abbrev pqJ:=my 7 73 14
abbrev pqK:=a Fv (a gL iY)
abbrev pqL:=h pqK pqK
abbrev pqM:=e po8 (e t8 (e ppA (i pmV AI)))
abbrev pqN:=g aW lD
abbrev pqO:=my 6 9 1
abbrev pqP:=mz 31 36 12
abbrev pqQ:=my 18 31 12
abbrev pqR:=C 2 (k (e po0 (p po2 (i (i (b (a (o bM fQ) Pn) pF) po4) Es))) (k (b (c pqJ pqJ) (b pqL pqL)) (l pqM pqM))) (l (e (b (b iF pqN) (b f5 pqN)) (p phG (i (l ph6 (g ph9 (a (c pqO pqO) phJ))) Es))) (e (c pqP pqP) (p (c pqQ pqQ) (b (e pjI (i (b VB (g rL BI)) BJ)) (a (c (my 10 15 15) (mz 10 15 10)) (i (b BF SJ) (b Eh Eh)))))))
abbrev pqS:=g bT (g bT Vu)
abbrev pqT:=o Vt (i a7 pqS)
abbrev pqU:=mz 8 8 2
abbrev pqV:=i kZ (c pqU pqU)
abbrev pqW:=my 9 16 6
abbrev pqX:=e (b t8 t8) (p (c pqW pqW) (i (i TX FI) (i DP DP)))
abbrev pqY:=k (e ppN (e ppQ (p (c pqT pqT) (g (e o3 (o I7 (X 8 0 0 tG (V tG)))) (c pqV pqV))))) (n ppZ (C 1 pqX pqX))
abbrev mP:=b dB mG
abbrev pqZ:=b mP mP
abbrev FK:=b dB pqZ
abbrev pq0:=b FK FK
abbrev pq1:=b dB pq0
abbrev FL:=b mG mG
abbrev pq2:=my 15 73 21
abbrev t9:=b gL (b gL t7)
abbrev pq3:=a t9 t9
abbrev pq4:=b D5 D5
abbrev pq5:=l (c pq2 pq2) (e (b pq3 pq3) (e (b t9 t9) (b (e pqS (i (g zP kI) AI)) (b pq4 pq4))))
abbrev pq6:=a fO E6
abbrev pq7:=my 6 30 10
abbrev pq8:=my 6 16 6
abbrev pq9:=my 6 62 22
abbrev prA:=my 2 31 11
abbrev prB:=my 2 62 22
abbrev i2:=a (a (a pjM kT) (h prA prA)) (h prB prB)
abbrev uA:=g i2 (a (a o2 E5) pl1)
abbrev prC:=b (b (e pq6 (a (e aG zF) k0)) (a (a (c pq7 pq7) (a (a kV hP) (c pq8 pq8))) (c pq9 pq9))) (b uA uA)
abbrev prD:=a hU hU
abbrev prE:=g i2 (g i2 (g i2 (a (a prD EN) poQ)))
abbrev FM:=e hK plM
abbrev prF:=m (l prC prC) (m (b prE prE) (m (g i2 (g i2 uA)) (b (m (a pq6 (a k0 k0)) (n (e prD (a (a r0 bK) gH)) (e FM FM))) uA)))
abbrev prG:=my 4 62 23
abbrev prH:=a eI (o A2 fD)
abbrev prI:=b prH prH
abbrev prJ:=my 5 16 4
abbrev prK:=l piO (e (b prI prI) (i (b (h hF eU) (c prJ prJ)) pfW))
abbrev prL:=F 2 (b (b (l (c prG prG) (g pmJ (a FF FF))) pmI) (a FG FG)) (p prK prK)
abbrev prM:=F 11 (F 5 prF prF) (B 5 (y prL prL) poV)
abbrev prN:=C 21 prM prM
lemma qdL:M 4 493 292 168 71845 0 535 1 2 0 0:=J 84 (J 42 (J 22 p8M (N (C 11 poW poW))) (N (A 21 (B 11 (A 5 ppL ppL) (B 5 (y pp5 pp5) (C 1 (n pqE pqE) (a (e (c pqF pqF) (p pl7 (i pgL (b pqH pqH)))) (c pqI pqI))))) (B 11 (A 5 pqR pqR) (B 5 (y pqY pqY) (C 2 (y (o pq1 (i (g d6 FK) pq0)) (y (i mG pq1) (F 3 (b dB (b FL FL)) (b (b (a (a (a yF k1) bK) gH) mP) pqZ)))) (e pq5 pq5))))))) (N (F 42 prN prN))
lemma p8U:M 2 4 1 0 0 1 2 1 0 0 3:=R rfl
lemma p8V:M 2 4 1 0 2 0 2 1 0 0 4:=R rfl
lemma p8W:M 2 4 1 0 0 1 2 1 0 0 5:=R rfl
lemma p8X:M 2 4 1 0 0 1 2 1 0 0 18:=R rfl
lemma p8Y:M 2 4 1 0 2 0 2 1 0 0 24:=R rfl
lemma p8Z:M 2 4 1 0 0 1 2 1 0 0 25:=R rfl
lemma p80:M 1 4 2 0 0 0 2 1 0 0 27:=P rfl
lemma p81:M 2 4 1 0 0 1 2 1 0 0 29:=R rfl
lemma p82:M 2 4 1 0 2 0 2 1 0 0 30:=R rfl
lemma p83:M 2 4 1 0 0 1 2 1 0 0 31:=R rfl
lemma p84:M 2 4 1 0 0 1 2 1 0 0 33:=R rfl
lemma p85:M 2 4 1 0 2 0 2 1 0 0 34:=R rfl
lemma p86:M 2 4 1 0 0 1 2 1 0 0 35:=R rfl
lemma p87:M 2 4 1 0 2 0 2 1 0 0 36:=R rfl
lemma p88:M 2 4 1 0 0 1 2 1 0 0 37:=R rfl
lemma p89:M 1 4 6 0 12 0 0 1 0 0 39:=P rfl
lemma p9A:M 1 2 7 0 0 0 0 1 0 0 45:=P rfl
lemma p9D:M 2 4 1 0 0 1 2 1 0 0 53:=R rfl
lemma p9E:M 2 4 1 0 0 1 2 1 0 0 54:=R rfl
lemma p9F:M 2 4 1 0 0 1 2 1 0 0 56:=R rfl
lemma p9G:M 2 4 1 0 2 0 2 1 0 0 57:=R rfl
lemma p9H:M 1 4 2 0 0 0 2 1 0 0 58:=P rfl
lemma p9I:M 2 4 1 0 0 1 2 1 0 0 60:=R rfl
lemma p9J:M 2 4 1 0 2 0 2 1 0 0 61:=R rfl
lemma p9K:M 2 4 1 0 0 1 2 1 0 0 62:=R rfl
lemma p9L:M 2 4 1 0 0 1 2 1 0 0 65:=R rfl
lemma p9M:M 2 4 1 0 2 0 2 1 0 0 66:=R rfl
lemma p9N:M 2 4 1 0 0 1 2 1 0 0 67:=R rfl
lemma p9O:M 1 4 2 0 0 0 2 1 0 0 69:=P rfl
lemma p9P:M 2 4 1 0 0 1 2 1 0 0 71:=R rfl
lemma p9Q:M 2 4 1 0 0 1 2 1 0 0 72:=R rfl
lemma p9R:M 2 4 1 0 2 0 2 1 0 0 73:=R rfl
lemma p9S:M 2 4 1 0 0 1 2 1 0 0 74:=R rfl
lemma p9T:M 2 4 1 0 2 0 2 1 0 0 75:=R rfl
lemma p9U:M 1 4 2 0 4 0 0 1 0 0 76:=P rfl
lemma p9V:M 2 4 1 0 0 1 2 1 0 0 78:=R rfl
lemma p9W:M 2 4 1 0 0 1 2 1 0 0 79:=R rfl
lemma p9X:M 2 4 1 0 0 1 2 1 0 0 80:=R rfl
lemma p9Y:M 2 4 1 0 0 1 2 1 0 0 86:=R rfl
lemma p9Z:M 1 4 6 0 12 0 0 1 0 0 88:=P rfl
lemma p90:M 1 4 7 0 0 0 2 1 0 0 94:=P rfl
abbrev i3:=a dU dU
abbrev FN:=a i3 i3
abbrev prO:=q nB cH
abbrev prP:=a lR lR
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma p92:M 1 4 24 0 48 0 0 1 0 0 101:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma p93:M 1 5 25 0 50 0 1 1 0 0 125:=P rfl
abbrev prQ:=my 5 25 15
abbrev prR:=a Ce cK
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma p94:M 1 7 49 0 196 0 1 1 0 0 150:=P rfl
abbrev prS:=my 7 49 21
abbrev prT:=my 7 196 51
abbrev prU:=my 4 8 3
abbrev prV:=c prU prU
abbrev prW:=e xF (e oC (p Mi (b yD prV)))
abbrev prX:=T aV (g aV o4)
abbrev prY:=m (c prT prT) (e (e prW prW) (a (e xF (e oC (i (i (t eF (t eF jD)) n7) (r aV prX)))) (g bG (g f8 r7))))
abbrev prZ:=e FN (e i3 (e dU (p eM Pz)))
abbrev uB:=l prZ prZ
abbrev p95:=J 7 (J 3 (u (s (f (u (f (d (f (f (f p8U p8V) (f p8W (f Rq Wl))) (f Rt HI)) (N (g nX aF))) (d (f (f pfC (f vA (f vB (f p8X HN)))) (f vC (f Wu (f BR (f p8Y (f p8Z Ww)))))) (N (a DZ DZ)))) (d (u (f (f (j p80 (N (V cQ))) (f p81 (f p82 (f p83 W0)))) (f (f p84 p85) (f p86 (f p87 (f p88 RB))))) (u (j p89 (N d8)) (d (s (j p9A (N (my 2 7 7))) (N (U oL))) (N (U aV))))) (N (g (my 2 25 18) (a aF Xw))))) (d (f (f (f (f RE (f p9D (f p9E (f RG (f p9F p9G))))) (f (j p9H (N (V cQ))) (f p9I (f p9J (f p9K pfR))))) (f (f AF (f p9L (f p9M (f p9N pfS)))) (f (j p9O (N (V cQ))) (f p9P (f p9Q (f p9R (f p9S p9T))))))) (f (f (f (j p9U (N (V aS))) (f p9V (f p9W (f p9X pfX)))) (f pfY (f pfZ (f z8 (f p9Y pf0))))) (f (j p9Z (N d8)) (j p90 (N ZM))))) (N (g (my 2 49 34) XB)))) (N (e FN (b (g (e Iu (W dJ prO)) (a aM aM)) prP)))) (f (s (f (d (j p92 (N r1)) (N vH)) (d (j p93 (N prQ)) (N (U d0)))) (N (b (e b7 BT) (b prR prR)))) (d (j p94 (N prS)) (N (b r7 r7))))) (N prY)) (N (w prY (n uB uB)))
abbrev pr0:=g nX (i jC jC)
abbrev FO:=i pr0 pr0
abbrev pr1:=my 6 14 2
abbrev pr2:=b oX (c xG j8)
abbrev i4:=g c6 WS
abbrev pr3:=g c6 i4
abbrev FP:=g c6 (g c6 pr3)
abbrev pr4:=c (my 8 24 12) (mz 8 24 4)
abbrev FQ:=b i4 i4
abbrev pr5:=a (e pr4 (e r4 (p hP pr2))) FQ
abbrev pr6:=w (k (a (e (i FO FO) (p FO (l (c pr1 pr1) (G 1 (T xP cE) pr2)))) (b FP FP)) (l pr5 pr5)) (k uB uB)
lemma p98:M 2 4 1 0 0 1 2 1 0 0 199:=R rfl
lemma p99:M 2 4 1 0 2 0 2 1 0 0 200:=R rfl
lemma qaA:M 2 4 1 0 0 1 2 1 0 0 201:=R rfl
lemma qaB:M 2 4 1 0 2 0 2 1 0 0 202:=R rfl
lemma qaC:M 2 4 1 0 0 1 2 1 0 0 203:=R rfl
lemma qaD:M 2 4 1 0 2 0 2 1 0 0 204:=R rfl
lemma qaE:M 2 4 1 0 0 1 2 1 0 0 205:=R rfl
lemma qaF:M 2 4 1 0 2 0 2 1 0 0 206:=R rfl
lemma qaG:M 2 4 1 0 0 1 2 1 0 0 207:=R rfl
lemma qaH:M 2 4 1 0 2 0 2 1 0 0 208:=R rfl
lemma qaI:M 2 4 1 0 0 1 2 1 0 0 209:=R rfl
lemma qaJ:M 2 4 1 0 2 0 2 1 0 0 210:=R rfl
lemma qaK:M 2 4 1 0 0 1 2 1 0 0 211:=R rfl
lemma qaL:M 2 4 1 0 2 0 2 1 0 0 212:=R rfl
lemma qaM:M 2 4 1 0 0 1 2 1 0 0 213:=R rfl
lemma qaN:M 2 4 1 0 2 0 2 1 0 0 214:=R rfl
lemma qaO:M 2 4 1 0 0 1 2 1 0 0 215:=R rfl
lemma qaP:M 2 4 1 0 2 0 2 1 0 0 216:=R rfl
lemma qaQ:M 1 4 6 0 12 0 0 1 0 0 217:=P rfl
lemma qaR:M 1 4 6 0 0 0 2 1 0 0 223:=P rfl
lemma qaS:M 2 4 1 0 2 0 2 1 0 0 229:=R rfl
lemma qaT:M 2 4 1 0 0 1 2 1 0 0 233:=R rfl
lemma qaU:M 2 4 1 0 2 0 2 1 0 0 234:=R rfl
lemma qaV:M 1 4 6 0 12 0 0 1 0 0 235:=P rfl
lemma qaW:M 1 4 2 0 0 0 2 1 0 0 241:=P rfl
lemma qaX:M 2 4 1 0 0 1 2 1 0 0 243:=R rfl
lemma qaY:M 2 4 1 0 0 1 2 1 0 0 244:=R rfl
lemma qaZ:M 2 4 1 0 2 0 2 1 0 0 245:=R rfl
lemma qa0:M 1 2 2 0 0 0 0 1 0 0 246:=P rfl
abbrev pr7:=my 3 49 11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qa1:M 1 7 49 0 147 0 2 1 0 0 248:=P rfl
abbrev pr8:=a yJ (a bJ dH)
abbrev pr9:=my 5 98 25
abbrev psA:=i Bz (b dH (g cV rG))
abbrev psB:=a (c (mz 15 24 5) (my 15 24 8)) (i (c (my 12 15 5) (mz 12 15 4)) psA)
abbrev qa7:=d (d (f (d (u (f (f (f (f p98 p99) (f qaA (f qaB (f qaC qaD)))) (f (f qaE qaF) (f qaG (f qaH (f qaI qaJ))))) (f (f (f qaK qaL) (f qaM (f qaN (f qaO qaP)))) (j qaQ (N d8)))) (u (f (j qaR (N Js)) (f qaS (f pg1 (f pg2 (f pg3 (f qaT qaU)))))) (u (j qaV (N d8)) (u (j qaW (N (V cQ))) (u qaX (u qaY (u qaZ (d (s (j qa0 (N (V aB))) (N (U eA))) (N (U aA)))))))))) (N (c pr7 pr7))) (j qa1 (N (my 7 49 28)))) (N (b (a pr8 pr8) (c pr9 pr9)))) (N (a psB psB))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qa8:M 1 4 24 0 48 0 0 1 0 0 297:=P rfl
lemma qa9:M 1 4 12 0 24 0 0 1 0 0 321:=P rfl
lemma qbA:M 1 2 2 0 0 0 0 1 0 0 333:=P rfl
lemma qbB:M 1 3 3 0 3 0 0 1 0 0 335:=P rfl
abbrev psC:=my 2 5 2
lemma qbC:M 1 2 2 0 0 0 0 1 0 0 338:=P rfl
lemma qbD:M 1 4 2 0 4 0 0 1 0 0 340:=P rfl
lemma qbE:M 1 2 2 0 0 0 0 1 0 0 342:=P rfl
lemma qbF:M 1 4 2 0 4 0 0 1 0 0 344:=P rfl
abbrev psD:=my 3 13 5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qbG:M 1 4 50 0 100 0 0 1 0 0 346:=P rfl
abbrev uC:=h d1 d1
abbrev psE:=a (a rW cK) ZT
abbrev psF:=my 4 49 14
abbrev psG:=my 2 49 14
abbrev psH:=h psG psG
abbrev FR:=e aF d2
abbrev psI:=e b7 FR
abbrev psJ:=my 8 49 14
abbrev FS:=c psJ psJ
abbrev uD:=b fM fM
abbrev psK:=e Xf (p W6 (p W3 (i (b xH ppI) (i uD uD))))
abbrev psL:=e pr4 (e r4 (p Tz (g hG FI)))
abbrev psM:=my 2 14 9
abbrev psN:=g f8 lS
abbrev FT:=e iM XZ
abbrev psO:=b (n (e B2 FT) (e FT FT)) (a (a (a A3 A3) l1) (c r2 (mz 4 50 2)))
abbrev FU:=b i3 i3
abbrev psP:=my 6 13 4
abbrev psQ:=a aF iP
abbrev psR:=b psQ psQ
abbrev FV:=b (b (e aF sT) (a pdF (c psP psP))) (b psR psR)
abbrev qbI:=J 11 (K 2 qa7 (J 2 (d (f (f (d (j qa8 (N r1)) (N (c pL pL))) (f (d (j qa9 (N fL)) (N (c yR yR))) (d (f (d (f (d (j qbA (N (V aB))) (N (U (V aA)))) (j qbB (N (V aC)))) (N (U (h psC psC)))) (d (f (f (d (j qbC (N (V aB))) (N (V (U cP)))) (j qbD (N (V bH)))) (f (d (j qbE (N (V aB))) (N (V (U cP)))) (j qbF (N (V bH))))) (N (U dS)))) (N (c psD psD))))) (d (j qbG (N r2)) (N uC))) (N (b psE (a (c psF psF) uC)))) (N (b (k psE (z (a psH d1) (e psI (q FR aM)))) (a FS (b uC uC)))))) (N (A 6 (m (e psK psK) (l (e psL psL) (e FN (e i3 (e dU (b (t psM (v psM prO)) (a uD uD))))))) (m (m (a (g f8 psN) (a Cv Cv)) psO) (n (e FU FV) (e FV FV)))))
abbrev uE:=a psH f8
abbrev psS:=g uE (h uE uE)
abbrev psT:=my 6 99 27
abbrev psU:=a psS (c psT psT)
abbrev psV:=e (e rW (e fC X8)) (a Ck cK)
abbrev FW:=q bG bG
abbrev psW:=e (b FW FW) (b (e bG lP) WO)
abbrev psX:=l psW psW
abbrev psY:=w (m psU (b (n (a Zu rY) psV) psU)) (k psX psX)
abbrev FX:=c (my 24 30 15) (mz 24 30 12)
abbrev psZ:=b a2 a2
abbrev ps0:=b psZ psZ
abbrev ps1:=my 3 12 6
abbrev ps2:=b lX lX
abbrev ps3:=my 12 31 6
abbrev FY:=e FX (b (e ps0 (i (b (g w4 (c ps1 ps1)) lX) ps2)) (c ps3 ps3))
abbrev ps4:=i (b (g w4 jK) lX) ps2
abbrev ps5:=my 12 31 7
abbrev ps6:=b (e ps0 ps4) (c ps5 ps5)
abbrev ps7:=n FY (e ps6 ps6)
abbrev ps8:=i Ed Ed
abbrev FZ:=my 2 62 31
abbrev mQ:=h (mz 2 62 1) FZ
abbrev uF:=h mQ e7
abbrev mR:=g mQ uF
abbrev ps9:=a (a eO (a oT (a ps8 ps8))) mR
abbrev ptA:=a plG gH
abbrev uG:=a cG ptA
abbrev gM:=a a2 (a jL bK)
abbrev ptB:=a uG (a kM gM)
abbrev mS:=e a2 (a kB bK)
abbrev F0:=e mS mS
abbrev ptC:=my 4 61 12
abbrev ptD:=h e7 e7
abbrev ptE:=m (b ptB ptB) (b (n (e cG mS) F0) (a (c ptC ptC) ptD))
abbrev ptF:=m ps7 (m (b ps9 ps9) ptE)
abbrev ptG:=B 6 ptF ptF
abbrev F1:=c (my 12 30 15) (mz 12 30 6)
abbrev mT:=i xN dU
abbrev ptH:=c (my 12 62 31) (mz 12 62 6)
abbrev ptI:=m ps7 (m (a (a F1 (a mT (i o6 o6))) ptH) ptE)
abbrev uH:=i xN oC
abbrev ptJ:=i uH uH
abbrev uI:=b kA kA
abbrev ptK:=l uI (o (T nB Vs) z7)
abbrev F2:=g c1 (h c1 c1)
abbrev F3:=l (a uH uH) (a ptK (b F2 (o BY (o c2 Mk))))
abbrev ptL:=g d0 (c (mz 5 25 3) prQ)
abbrev ptM:=my 2 50 15
abbrev ptN:=e FQ (a WV (b l1 l1))
abbrev ptO:=k (e rZ (l (a ptL ptL) (b (Y 29 1 0 (a BT aM) (U (h ptM ptM))) prP))) (l ptN ptN)
abbrev ptP:=m (n (p (i ptJ ptJ) F3) (p F3 F3)) ptO
abbrev ptQ:=g c1 hT
abbrev ptR:=i (g c1 (b ptQ ptQ)) psA
abbrev ptS:=mz 6 7 1
abbrev ptT:=c ptS ptS
abbrev ptU:=a eO (a (a ptT oW) LR)
abbrev ptV:=b uG uG
abbrev F4:=h dO dO
abbrev ptW:=my 4 31 6
abbrev ptX:=k ptV (b (e LA mS) (a F4 (c ptW ptW)))
abbrev ptY:=k FY (k (b ptU ptU) ptX)
abbrev ptZ:=F 3 ptY ptY
abbrev pt0:=a j1 rQ
abbrev pt1:=k FY (k (a F1 (a mT (b pt0 pt0))) ptX)
abbrev pt2:=o aZ bJ
abbrev pt3:=b pt2 pt2
abbrev pt4:=b pt3 pt3
abbrev pt5:=i pt4 pt4
abbrev pt6:=c (mz 6 16 3) (my 6 16 8)
abbrev pt7:=e r5 (p (c Xa (mz 12 16 6)) (l pt6 (b OX zH)))
abbrev pt8:=k (a (e pt5 (i (b (e ptT (i (t jB n3) jE)) uI) (i rG (b eG (g cV (g cV (g cV (g cV dH)))))))) rZ) (e pt7 pt7)
abbrev pt9:=my 6 99 28
abbrev puA:=a psS (c pt9 pt9)
abbrev puB:=a FW (a (a iK aM) iL)
abbrev puC:=my 2 99 28
abbrev puD:=k (b puB puB) (z (a uE (h puC puC)) (e (q psI bG) (W bG lP)))
abbrev puE:=A 7 (y pt8 pt8) (w (m puA (b (n (a ZL rY) psV) puA)) (k puD puD))
abbrev F5:=B 13 puE puE
lemma qdM:M 2 493 393 205 96646 0 30 1 0 0 3:=J 102 (J 48 (K 28 (J 14 p95 (N (A 7 pr6 pr6))) (J 14 qbI (N (B 7 psY psY)))) (N (A 24 (F 12 ptG ptG) (F 12 (B 6 ptI ptI) (F 6 ptP (m (m (a (b psN (b lS (c (mz 7 49 3) prS))) (a ptR ptR)) (b psO (a (a (a BQ BQ) (g e1 (g e1 (g e1 (c rR CV))))) WE))) ptO)))))) (N (B 52 (B 26 (A 12 (A 6 ptZ ptZ) (A 6 (F 3 pt1 pt1) ptP)) F5) (B 26 F5 F5)))
abbrev gN:=a (h j4 j4) dB
abbrev d7:=a gN (h FZ FZ)
abbrev uJ:=b d7 d7
abbrev F6:=b uJ uJ
abbrev puF:=b F6 F6
abbrev F7:=b d7 puF
abbrev puG:=b d7 F6
abbrev puH:=b d7 (b puG puG)
abbrev puI:=my 98 123 60
abbrev puJ:=a (b (b F7 F7) (b F7 (b puH puH))) (c puI puI)
abbrev puK:=my 98 246 119
abbrev puL:=my 49 246 119
abbrev puM:=my 24 246 119
abbrev puN:=my 12 246 119
abbrev puO:=my 6 246 119
abbrev puP:=my 3 246 119
abbrev puQ:=e (c (my 4 61 61) (mz 4 61 4)) (a pkT (c (my 4 31 31) (mz 4 31 4)))
abbrev puR:=mz 2 123 1
abbrev puS:=g puR uJ
abbrev puT:=a e6 e6
abbrev puU:=e (c puS puS) (a (a (e (c c4 c4) (a (c (mr 5 8) (T yI (X 20 0 0 (V lA) AY))) (c tR tR))) (c e6 e6)) (c puT puT))
abbrev puV:=my 12 247 121
abbrev puW:=c puV puV
abbrev puX:=my 25 247 121
abbrev puY:=c puX puX
abbrev puZ:=my 50 247 121
abbrev pu0:=c puZ puZ
abbrev pu1:=my 99 247 121
abbrev pu2:=c pu1 pu1
abbrev pu3:=a AZ Sw
abbrev pu4:=Z 8 0 0 (V (U tS)) (V (U (h k1 k1)))
abbrev pu5:=Z 1 0 0 (V (U pu4)) (V (U pu4))
abbrev pu6:=h hR prV
abbrev pu7:=a (c j6 (h bS hN)) (g (my 4 16 6) (a pu6 pu6))
abbrev pu8:=a (a (a pu3 pu3) (a (c c4 (c pE pE)) (a pu5 pu5))) (a pu7 pu7)
abbrev pu9:=a pu8 pu8
abbrev pvA:=my 2 123 60
abbrev pvB:=my 2 62 28
abbrev pvC:=h pvB pvB
abbrev pvD:=a (h pvA pvA) (a gN pvC)
abbrev pvE:=h pvD pvD
abbrev pvF:=b pvE pvE
abbrev pvG:=b pvF pvF
abbrev pvH:=b gN (b gN gN)
abbrev pvI:=my 14 62 29
abbrev pvJ:=my 14 123 59
abbrev pvK:=a (a (b gN (b pvH pvH)) (c pvI pvI)) (c pvJ pvJ)
abbrev pvL:=b pvK pvK
abbrev pvM:=c Mw o8
abbrev pvN:=my 16 124 60
abbrev pvO:=b d7 uJ
abbrev pvP:=b d7 (b pvO pvO)
abbrev pvQ:=my 30 124 60
abbrev pvR:=my 49 247 124
abbrev F8:=e (b (b pu9 (c pvG pvG)) (c pvL pvL)) (c (b (b (e (g puR d7) (a (a (a (e c2 pvM) tO) cL) (a cL cL))) (a puF (c pvN pvN))) (a (b d7 (b pvP pvP)) (c pvQ pvQ))) (c pvR pvR))
abbrev pvS:=my 2 30 12
abbrev pvT:=my 2 124 55
abbrev pvU:=my 5 247 135
abbrev F9:=e pu9 (c (t (a (a (a (h pvS pvS) dB) pvC) (h pvT pvT)) (e (a (g (mz 2 61 1) gN) EZ) (t (my 2 124 69) (a (e fN poP) (a pO EH))))) (c pvU pvU))
abbrev pvV:=l F9 F9
abbrev pvW:=m pvV (k F9 pvV)
lemma qdN:Aug 4 493 393 17 96834 0 948:=(V (B 13 (n (C 2 (b puJ puJ) (k (c puK puK) (k (c puL puL) (k (c puM puM) (k (c puN puN) (k (c puO puO) (k (c puP puP) (e puQ puQ)))))))) (b (b (b (b (l puU puU) (c puW puW)) (c puY puY)) (c pu0 pu0)) (c pu2 pu2))) (B 11 (l F8 F8) (B 10 F8 (B 5 pvW pvW)))))
abbrev Ga:=h aG aG
abbrev i5:=a LL a6
abbrev pvX:=h i5 i5
abbrev pvY:=my 6 16 5
abbrev pvZ:=c pvY pvY
abbrev pv0:=a F2 pvZ
abbrev pv1:=b pv0 pv0
abbrev Gb:=b (b (e Ga (a (o w9 k6) EM)) (b pvX pvX)) pv1
abbrev pv2:=W aG o7
abbrev i6:=a pv2 i5
abbrev pv3:=c (my 4 62 31) (mz 4 62 2)
abbrev pv4:=b (g i6 pv3) mR
abbrev Gc:=n (e FX Gb) (l pv4 pv4)
abbrev pv5:=g dO F4
abbrev pv6:=my 12 31 8
abbrev pv7:=c pv6 pv6
abbrev pv8:=a cG EO
abbrev pv9:=my 4 31 8
abbrev pwA:=l pv1 (b (e oT (a (r nE nM) K7)) (a (o o5 (o bZ prX)) (a El El)))
abbrev Gd:=i dU dU
abbrev Ge:=a cG (a kL gH)
abbrev pwB:=a gM ptA
abbrev pwC:=a Ge pwB
abbrev pwD:=my 4 61 15
abbrev pwE:=m (b pwC pwC) (b (n (e cG FM) F0) (a (c pwD pwD) ptD))
abbrev mU:=a hT (a c2 b2)
abbrev pwF:=a (a eO (b mU mU)) mR
abbrev pwG:=m Gc (m (b pwF pwF) pwE)
abbrev pwH:=mz 6 8 2
abbrev pwI:=my 6 16 4
abbrev pwJ:=a F2 (c pwI pwI)
abbrev pwK:=b pwJ pwJ
abbrev pwL:=my 6 16 3
abbrev pwM:=e oQ (a (b (a (b (o nD yX) jL) oJ) (c pwL pwL)) (i xK xK))
abbrev pwN:=h zE (h (mz 2 32 1) (my 2 32 16))
abbrev pwO:=a mU mU
abbrev mV:=a (a (a (r aQ bJ) hT) pwN) pwO
abbrev pwP:=b mV mV
abbrev uK:=a gM gM
abbrev pwQ:=a uG uK
abbrev pwR:=my 2 61 13
abbrev uL:=a (h pwR pwR) e7
abbrev pwS:=m (b pwP pwP) (m (b pwQ pwQ) (x uL (x uL (n L7 F0))))
abbrev pwT:=h hW hW
abbrev pwU:=e FX (b (b (e Ga (a (g cZ bK) zB)) (b pwT pwT)) pwK)
abbrev Gf:=a mT Le
abbrev pwV:=a (e mT (i (i (i Ok hD) Om) (b iM iM))) Gf
abbrev Gg:=m (n pwU (l pwV pwV)) pwS
abbrev pwW:=F 12 (B 6 (m (n (e (b oQ oQ) (b (b (e (g c1 Ga) (a (i jD g6) (c pwH pwH))) (b kM kM)) pwK)) (l pwM pwM)) pwS) Gg) (B 6 Gg Gg)
abbrev pwX:=b uI uI
abbrev Gh:=b (e pwX ps4) pv7
abbrev pwY:=e (e Gh Gh) (a Gh (b Gf Gf))
abbrev pwZ:=c (mz 6 124 3) (my 6 124 62)
abbrev pw0:=my 2 124 93
abbrev Gi:=e i6 i6
abbrev pw1:=h (mz 2 124 1) (my 2 124 62)
abbrev pw2:=h pw0 pw1
abbrev dC:=q i5 i5
abbrev pw3:=g e7 uF
abbrev pw4:=a rS rS
abbrev pw5:=mz 7 12 3
abbrev pw6:=mz 5 5 2
abbrev pw7:=my 8 49 10
abbrev uM:=b bG bG
abbrev pw8:=my 2 16 11
abbrev pw9:=b kY kY
abbrev pxA:=e FU (p Gd (l pvZ (b (t pw8 oR) (a pw9 pw9))))
abbrev pxB:=my 8 25 6
abbrev pxC:=e r5 (b (g FR (a (o wD y6) pdL)) (c pxB pxB))
abbrev pxD:=m (k (a (b (e (g gU (a pw4 pw4)) (e (c pw5 pw5) (b d2 (a (c pw6 pw6) FD)))) (c pw7 pw7)) (b (g c6 (b bG uM)) FS)) (e pxA pxA)) (k (a (e pt5 (p pwX ptK)) rZ) (e pxC pxC))
abbrev Gj:=e b7 r6
abbrev pxE:=b (b Gj (g c6 uM)) FS
abbrev pxF:=my 15 49 14
abbrev pxG:=b (b Gj pr3) FQ
abbrev pxH:=i hC fH
abbrev Gk:=e FU (p Gd (l (a pxH pxH) (a (i B6 KA) Wr)))
abbrev pxI:=l pxG Gk
abbrev pxJ:=my 8 25 8
abbrev pxK:=l pxG (e r5 (b (b r6 (a rT (b C2 C2))) (c pxJ pxJ)))
abbrev pxL:=g c6 FP
abbrev pxM:=my 2 123 94
abbrev pxN:=a bE zG
abbrev pxO:=t pxM (t pxM (e (h pxN pxN) (g i6 dC)))
abbrev Gl:=a hH a6
abbrev pxP:=my 5 123 29
abbrev Gm:=w (n pwU (e Gb Gb)) (k (l pxO pxO) (k (a ptV (b dC (b dC dC))) (g (e (e bE (W aG hF)) (a oS Gl)) (c pxP pxP))))
abbrev pxQ:=my 4 62 15
abbrev uN:=b gM gM
abbrev pxR:=b (g (a pv2 Gl) (c pxQ pxQ)) (a uN uN)
abbrev pxS:=i (c qU qU) fH
abbrev pxT:=e hT (v pw8 pkW)
abbrev mW:=o bZ kZ
abbrev pxU:=my 8 10 0
abbrev pxV:=my 10 16 4
abbrev pxW:=c pxV pxV
abbrev pxX:=l (b uN uN) (b pxT (a (i mW (c pxU pxU)) pxW))
abbrev pxY:=e pxX pxX
abbrev pxZ:=A 7 Gm (w (l (e pxR pxR) (a (e (b LD (g fN (g fN oN))) (a (b (t (my 2 16 13) pj7) (a pxS pxS)) n8)) (b pv3 (g mQ (g mQ (Y 31 0 0 dC (U mQ))))))) (n pxY pxY))
abbrev px0:=my 2 246 60
abbrev px1:=my 2 124 30
abbrev uO:=a uL (h px1 px1)
abbrev Gn:=a eP a6
abbrev px2:=e (a (e (a bE i5) i6) (a (a bE Gn) dC)) (e (a (a bE Gl) dC) (a (a oS hW) dC))
abbrev px3:=E 2 px2 px2
abbrev px4:=D 4 (a (h px0 px0) uO) px3
abbrev px5:=w px4 px4
abbrev px6:=g uL mV
abbrev px7:=my 2 61 16
abbrev px8:=a hL pl0
abbrev px9:=a (a (a (a bI b2) hT) pwN) (a px8 px8)
abbrev pyA:=e (a px6 px6) (e (g (a (h px7 px7) e7) px9) (t (my 2 124 94) (a (e LF (a (a (t qN pvM) (c zN (my 4 8 2))) (a hR hR))) uF)))
abbrev pyB:=my 6 246 60
abbrev Go:=a (c pyB pyB) (g uO (h uO uO))
abbrev pyC:=a mS gM
abbrev pyD:=e Ge pyC
abbrev uP:=n (a pyD (a Ge uK)) (e pyD (a pyC uK))
abbrev pyE:=e (a mV mV) (e px9 (a (a pxT mU) pwO))
abbrev pyF:=B 13 (k Go (l pyE pyE)) (B 7 (m uP uP) (w uP px3))
lemma qdO:Aug 2 493 393 205 96646 0 32:=(V (B 107 (A 49 (F 24 (F 12 (B 6 (w Gc (n (k (a (b pv5 pv5) pv7) (k (b pv8 pv8) (b (e oY xW) (a F4 (c pv9 pv9))))) (e pwA pwA))) (m Gc (m (a (a F1 (a mT Gd)) ptH) pwE))) (B 6 pwG pwG)) pwW) (F 25 pwW (F 12 (B 6 (w pwY (k (k pwZ (k (a uK pwB) (E 2 pw0 Gi))) (k pwZ (k pw2 (Y 60 0 2 (a dC dC) (U Gi)))))) (m pwY (k (b (a (g i6 uF) (c (mz 6 62 3) (my 6 62 31))) (a pw3 pw3)) (k (a mR mR) (k pw2 (E 2 pw1 Gi)))))) (F 6 pxD pxD)))) (B 51 (A 28 (A 14 (F 7 (w (e (l pxE pxE) (b (b (b Gj i4) (g c6 (b uM uM))) (c pxF pxF))) (n pxI pxI)) (m (n pxK pxK) (k (b (b (a (e vH (a (a Kv cR) dH)) lS) (a i4 i4)) (a pxL pxL)) (e Gk Gk)))) (B 7 Gm Gm)) (B 14 pxZ pxZ)) (B 30 (B 5 (B 8 px5 px5) (m (l pyA pyA) (m Go (b uP Go)))) (B 15 pyF pyF)))))
abbrev pyG:=a (e cU Aa) h4
abbrev pyH:=my 2 41 3
abbrev pyI:=my 2 10 0
abbrev pyJ:=my 2 21 0
abbrev pyK:=my 2 83 7
abbrev uQ:=a (a (h pyH pyH) (a (a g2 (h pyI pyI)) (h pyJ pyJ))) (h pyK pyK)
abbrev mX:=a FE lL
abbrev Gp:=a mX mX
abbrev gO:=a mX cJ
abbrev gP:=a Gp gO
abbrev uR:=h uQ gP
abbrev pyL:=b bS kW
abbrev pyM:=i yN pyL
abbrev Gq:=i kX (b kX kX)
abbrev pyN:=i fR phK
abbrev pyO:=mz 4 42 2
abbrev uS:=b fW (c pyO pyO)
abbrev pyP:=mz 8 42 4
abbrev Gr:=a (a Eo pyN) (b uS (c pyP pyP))
abbrev pyQ:=a (a (a pyM Gq) (a Gq Gq)) Gr
abbrev pyR:=my 4 9 3
abbrev pyS:=mz 15 21 6
abbrev pyT:=a (i Oc (i Za (i (c pyR pyR) wY))) (c pyS pyS)
abbrev pyU:=my 10 30 12
abbrev pyV:=c pyU pyU
abbrev Gs:=a kR kR
abbrev pyW:=my 21 30 12
abbrev pyX:=c pyW pyW
abbrev Gt:=e (b pyT pyT) (i (l pyV (b (b (a Lx eS) Gs) (b Gs Gs))) pyX)
abbrev Gu:=a gG rJ
abbrev pyY:=a Gu Gu
abbrev mY:=a Gu cJ
abbrev mZ:=a pyY mY
abbrev m0:=a FE aD
abbrev m1:=a m0 cJ
abbrev m2:=e mZ (a (e m0 Vg) m1)
abbrev pyZ:=v m2 m2
abbrev i7:=a m1 m1
abbrev gQ:=a (a Gp mY) i7
abbrev py0:=h gQ gQ
abbrev uT:=my 2 165 150
abbrev uU:=a (a m0 m0) (a (a (a q9 cY) aD) cJ)
abbrev py1:=g uT (h uU uU)
abbrev Gv:=b (g uT (g uT (h uT uU))) (b py1 py1)
abbrev py2:=g a1 CT
abbrev py3:=mz 15 21 5
abbrev py4:=c py3 py3
abbrev py5:=mz 15 42 5
abbrev Gw:=a (a (b (a mW (c (mz 7 10 7) (my 7 10 10))) (a py2 py2)) py4) (c py5 py5)
abbrev py6:=mz 15 41 5
abbrev Gx:=i Em pfO
abbrev py7:=a (c py6 py6) (a Gx Gx)
abbrev py8:=a AW rJ
abbrev Gy:=a (e m0 py8) gO
abbrev i8:=a gO gO
abbrev py9:=a Gy i8
abbrev Gz:=e gQ py9
abbrev GA:=my 2 663 610
abbrev m3:=a i8 i8
abbrev e8:=a gP i8
abbrev uV:=h e8 e8
abbrev pzA:=mz 4 21 2
abbrev pzB:=c pzA pzA
abbrev pzC:=h aD aD
abbrev pzD:=e (a phE pzB) (a (a (a poJ g3) (c D3 D3)) pzC)
abbrev i9:=h gO gO
abbrev pzE:=h m1 m1
abbrev pzF:=e uV (a (a pzD i9) (a pzE pzE))
abbrev pzG:=k (g Gz (g GA (g GA (h GA (a (a uU (a mY mY)) m3))))) (l pzF pzF)
abbrev GB:=e gP Gy
abbrev gR:=a (a cU Bg) fW
abbrev uW:=a (a (a cU (a aE (a bP bP))) h4) gR
abbrev pzH:=g gP uW
abbrev GC:=a (a UX (a Xo Jm)) (g (my 2 42 42) (g (mz 2 42 2) fW))
abbrev GD:=g aD bU
abbrev m4:=h mZ mZ
abbrev pzI:=mz 4 20 2
abbrev GF:=a (c pzI pzI) pzC
abbrev pzJ:=mz 4 10 2
abbrev pzK:=e GF (a (e (c pzJ pzJ) V9) pzB)
abbrev pzL:=a (a gG (a a7 hO)) cJ
abbrev pzM:=h pzL pzL
abbrev GG:=e m4 (a pzK pzM)
abbrev pzN:=l GG GG
abbrev uX:=a mW mW
abbrev pzO:=a fS (a fS fS)
abbrev pzP:=c (mz 7 11 7) (my 7 11 11)
abbrev uY:=a (a uX (a BZ pzP)) uS
abbrev pzQ:=a (a (a uX (a gB pdH)) (a pzO pzO)) uY
abbrev pzR:=mz 4 14 2
abbrev pzS:=g aD GD
abbrev pzT:=a uY (a (a (r aV (b bN (c pzR pzR))) Z4) (a pzS pzS))
abbrev pzU:=a uY uY
abbrev pzV:=a pzU pzT
abbrev m5:=a gP i7
abbrev GH:=a pzK i9
abbrev pzW:=a GH (a i9 i9)
abbrev pzX:=e GB py9
abbrev pzY:=a (a m5 m5) (a m5 m3)
abbrev pzZ:=my 2 662 53
abbrev pz0:=my 2 166 14
abbrev pz1:=my 2 332 26
abbrev GI:=a (a uQ (h pz0 pz0)) (h pz1 pz1)
abbrev pz2:=k (h pzY pzY) (E 2 (a (h pzZ pzZ) GI) (e (a GB gQ) Gz))
abbrev qcN:=J 14 (K 6 (K 3 (K 2 (d (d (d (u (f (f (f (f (f (d J5 (N (U aB))) (N (V (U aY)))) (N dP)) (N aE)) (N cU)) (N h4)) (N pyG)) (N uR)) (N (b uR uR))) (N pyQ)) (N (e Gt Gt))) (N (b (b (x (my 2 331 305) (z m2 pyZ)) (b py0 py0)) (a Gv (a Gw py7))))) (N (m pzG pzG))) (N (w (A 5 (w (g (a GB e8) (a (a pzH (a GC GC)) (a pzH (a GC (a (a plB Dc) (a GD GD)))))) (n pzN pzN)) (B 5 (a (a pzQ pzT) pzV) (w (e (h m5 m5) pzW) (E 2 pzX pzX)))) (k pz2 pz2)))
abbrev GJ:=a pzQ pzU
abbrev uZ:=a pyG gR
abbrev GK:=e uW uZ
abbrev pz3:=a e8 m3
abbrev GM:=h pz3 pz3
abbrev pz4:=y (m (a GJ GJ) (b (e pyZ (e m4 GH)) (a uV uV))) (b (b (n GK (e uZ uZ)) GM) (b GM GM))
abbrev GN:=a mZ i7
abbrev pz5:=a (a gQ e8) (a GN m3)
abbrev GO:=e mX py8
abbrev pz6:=a (a GO mY) i8
abbrev GP:=e (a m2 GN) (e e8 pz6)
abbrev GQ:=a gR gR
abbrev m6:=a uW GQ
abbrev pz7:=my 2 331 26
abbrev pz8:=my 2 166 13
abbrev pz9:=my 2 663 51
abbrev GR:=a (a (h pz7 pz7) (a uQ (h pz8 pz8))) (h pz9 pz9)
abbrev pAA:=h GR pz5
abbrev pAB:=b (E 2 GP GP) pAA
abbrev pAC:=my 20 62 27
abbrev pAD:=my 5 62 27
abbrev pAE:=e eS zF
abbrev pAF:=b mI mI
abbrev pAG:=i tH tH
abbrev pAH:=my 21 62 27
abbrev pAI:=c pAH pAH
abbrev pAJ:=my 4 10 0
abbrev pAK:=b aE (c pAJ pAJ)
abbrev pAL:=a (g cF rH) NF
abbrev u0:=b i9 i9
abbrev pAM:=b (b (a (e (a pAK pAK) (g AT qG)) (a pAL pAL)) u0) (b u0 u0)
abbrev pAN:=mz 16 20 4
abbrev pAO:=p pxW (b ppJ pt6)
abbrev pAP:=b cL t2
abbrev pAQ:=b cL cL
abbrev pAR:=p (i (l (a pyM (i D0 pyL)) (e (c pAN pAN) pAO)) (i (b mP pAP) (b (g d6 FL) pAP))) (b (a (p pyN pAO) (b (g d6 (g d6 (g d6 mP))) (b pAQ pAQ))) pAI)
abbrev pAS:=e mX (a AT rJ)
abbrev GS:=h gP gP
abbrev pAT:=mz 6 20 1
abbrev u1:=my 2 21 18
abbrev pAU:=mz 6 21 1
abbrev pAV:=b (g pAS (a (a (c pAT pAT) (g u1 (g u1 (g u1 (h u1 lL))))) (a (c (my 6 21 7) (mz 6 21 2)) (c pAU pAU)))) u0
abbrev pAW:=m (a pyQ (a Gr Gr)) (n (b (g (e Gp pAS) (g uQ uR)) (b GS GS)) (e pAV pAV))
abbrev pAX:=a GO gO
abbrev pAY:=a pAX i8
abbrev pAZ:=v pAY pAY
abbrev pA0:=e uV pzW
abbrev pA1:=l pA0 pA0
abbrev pA2:=w (m (a GJ pzV) (x GI (x GI (n GG pAZ)))) (k pA1 pA1)
abbrev pA3:=A 14 (A 6 (A 4 (n (i (l (c pAC pAC) (l Fm (l (c pAD pAD) (b (a pAE mI) (a pAF pAF))))) (b (b (a (a (i dL (g a1 h9)) EC) (a pAG pAG)) Fm) pAI)) (l pAM pAM)) (n pAR pAR)) (m pAW pAW)) (B 7 pA2 pA2)
abbrev pA4:=A 27 pA3 pA3
abbrev pA5:=i (b (a (i Zc eN) EC) pyV) pyX
abbrev pA6:=my 10 15 5
abbrev pA7:=c pA6 pA6
abbrev pA8:=a (i pA7 Em) py4
abbrev pA9:=i fH Ka
abbrev pBA:=mz 6 21 3
abbrev pBB:=a Y7 jM
abbrev pBC:=g (e pyY GO) (a (a (a (a pA9 pA9) (c pBA pBA)) (b pBB pBB)) (b gR gR))
abbrev pBD:=my 20 62 26
abbrev GU:=l (c pBD pBD) (l pjT (l pi9 (b tU pjZ)))
abbrev pBE:=i (i Ev Ev) (i Ew Ew)
abbrev pBF:=my 21 62 26
abbrev pBG:=mz 31 41 13
abbrev GV:=c pBG pBG
abbrev pBH:=b iC iC
abbrev pBI:=my 21 31 13
abbrev GW:=c pBI pBI
abbrev pBJ:=e GV (i (i (b (b AW qO) qJ) (b pBH pBH)) GW)
abbrev u2:=l pBJ pBJ
abbrev pBK:=my 20 123 51
abbrev pBL:=my 10 123 51
abbrev GX:=c pBL pBL
abbrev pBM:=my 5 123 51
abbrev pBN:=c pBM pBM
abbrev pBO:=my 21 123 51
abbrev pBP:=my 22 123 51
abbrev pBQ:=b (b (b tW tW) pkP) (c pBP pBP)
abbrev GY:=g bF hV
abbrev pBR:=b (a GY GY) (g j4 (a hV hV))
abbrev pBS:=my 10 31 10
abbrev pBT:=b Gn Gn
abbrev pBU:=my 21 61 25
abbrev pBV:=h Az Az
abbrev pBW:=b pBV pBV
abbrev pBX:=i (i (p pA7 (b piK poI)) (b pBW pBW)) GW
abbrev GZ:=m pBQ (n (b (e (b pBR (a Er Er)) (l (c pBS pBS) (b (t (my 2 31 21) L9) (b pBT pBT)))) (c pBU pBU)) (p pBX pBX))
abbrev pBY:=my 20 61 25
abbrev pBZ:=b bS (g bF (g bF (g bF GY)))
abbrev pB0:=my 41 61 25
abbrev pB1:=my 6 123 51
abbrev pB2:=my 13 123 51
abbrev e9:=my 2 663 611
abbrev m7:=a gQ m3
abbrev pB3:=n (e m4 (a pzD pzM)) pAZ
abbrev pB4:=h m7 m7
abbrev pB5:=g m7 pB4
abbrev pB6:=b (x e9 (x m7 pB3)) (g e9 (g e9 pB5))
abbrev pB7:=g (e m2 pz6) pB5
abbrev G0:=e mZ Gy
abbrev pB8:=h cJ cJ
abbrev pB9:=a (b GF GF) (b pB8 pB8)
abbrev pCA:=m (a Gv (a Gw Gw)) (b (z G0 (z GN (v G0 G0))) (a (b m4 m4) (a pB9 pB9)))
abbrev pCB:=b AG AG
abbrev pCC:=b pCB pCB
abbrev pCD:=h lL lL
abbrev pCE:=b pCD pCD
abbrev pCF:=i Gx (b pCE pCE)
abbrev pCG:=A 26 (A 12 (A 7 (m (k (e (a pA5 pA5) Gt) (k (a (a pA8 pA8) py7) (l pBC pBC))) (n (i GU (b (a pBE pBE) (c pBF pBF))) u2)) (F 3 (k (k (c pBK pBK) (k GX (k pBN (b (e (e mH pAE) mF) (b i0 i0))))) (k (c pBO pBO) (k GX (b (z i1 (l EJ EJ)) (b EL EL))))) GZ)) (A 6 (F 3 (F 2 (i (l (c pBY pBY) (e (b pBR (a pBZ pBZ)) (p (i (g oK D6) Oe) (p (i eN eN) (i (b h1 IY) (b qQ qQ)))))) (c pB0 pB0)) (p GU GU)) GZ) (F 3 (m pBQ (b (m GX (m pBN pkU)) (b (b i0 (c pB1 pB1)) (c pB2 pB2)))) GZ))) (B 13 (B 7 (m pB6 pB6) (w (m (g e9 (g e9 (g e9 (g e9 (h e9 m7))))) (b pB3 pB4)) (k pB7 pB7))) (A 7 (m pCA pCA) (y (n u2 u2) (e u2 (b (e GV (i (i (i (p (i o4 o4) (b pgE pqC)) (b tJ poH)) (b pCC pCC)) GW)) (a GV (i pCF pCF)))))))
abbrev pCH:=a (e (a cU bU) (a (a jH bO) bU)) gR
abbrev pCI:=e m6 (a pCH GQ)
abbrev pCJ:=e (a e8 e8) Gz
abbrev u3:=v pCJ pCJ
abbrev u4:=k u3 u3
abbrev pCK:=my 5 166 10
abbrev pCL:=e Gv (l (a (a (a uX (a gB Ml)) uS) (a (a uX (a mW pzP)) uS)) (b (a (a (e cU (e aE gZ)) h4) (a (a cU QH) fW)) (c pCK pCK)))
abbrev m8:=my 2 663 609
abbrev G1:=a gQ (a i7 i7)
abbrev pCM:=a pAX i7
abbrev G2:=y (e pCL pCL) (m (g m8 (g m8 (g m8 (g m8 (h m8 G1))))) (b (n (e GS GH) (v pCM pCM)) (h G1 G1)))
abbrev pCN:=A 5 G2 G2
abbrev G3:=w u4 u4
abbrev pCO:=B 8 G2 G3
abbrev pCP:=B 13 pCO pCO
abbrev pCQ:=B 26 pCP pCP
lemma qdP:M 2 493 2650 416 652703 0 0 0 0 0 0:=J 209 (J 102 (J 54 (K 25 qcN (N (B 13 (B 6 pz4 pz4) (B 8 (b (D 5 pz5 (x GP (n (a GK m6) (e GK (a uZ GQ))))) (g GR (g GR pAA))) (w pAB pAB))))) (N pA4)) (N (A 51 pCG pCG))) (N (B 104 (B 54 (B 26 (B 10 (B 8 (w (e (e (a (e uW pCH) m6) pCI) (e (a m6 m6) pCI)) (n u3 u3)) (A 4 u4 u4)) pCN) (B 16 pCN (A 8 G3 G3))) pA4) (A 52 pCQ pCQ)))

namespace Case54
open CriticalTensor.GapTransfers.BelowPanels
private theorem row0 : Block 0 0 2 185 22 9 2051 81 := by
  have mask : region 1 0 0 0 = (fun i j k => Masked.firstMask (0+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcR
private theorem row1 : Block 2 0 3 185 22 19 2051 98 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcS
private theorem row2 : Block 2 0 4 185 22 18 2051 199 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcT
private theorem row3 : Block 0 3 2 185 39 15 3600 98 := by
  have mask : region 1 0 0 3 = (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcU
private theorem row4 : Block 2 3 2 185 39 15 3600 100 := by
  exact Masked.ordinary qcV
private theorem row5 : Block 2 3 2 185 39 28 3600 26 := by
  exact Masked.ordinary qcW
theorem result : Aug 185 256 438 23653 0 0 0 := by
  have mainRows := CriticalTensor.GapTransfers.BelowPanels.rows 2 107 row0 row1 row2 (by decide) (by decide)
  have strips := CriticalTensor.GapTransfers.BelowPanels.rows 192 25 row3 row4 row5 (by decide) (by decide)
  have left : Masked.Aug Masked.firstMask 436 185 256 23543 108 0 0 :=
    recover (n:=6) (p:=5) (α:=78) (w:=39) (b:=22)
      (s:=3595) (r:=1973) (h:=436) (a:=185) mainRows strips (by decide) (by decide)
  have start : M 436 185 256 23543 108 0 0 1 0 0 0 := by
    have mask : region 1 0 0 0 = Masked.firstMask := by funext i j k; simp [region]
    unfold M; rw [mask]; exact left
  exact swap_last_two (swap_first_second (combine (by decide) start qcX))
end Case54


namespace Case82
open CriticalTensor.GapTransfers.BelowPanels
private theorem row0 : Block 0 0 2 241 48 23 5796 91 := by
  have mask : region 1 0 0 0 = (fun i j k => Masked.firstMask (0+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcY
private theorem row1 : Block 2 0 2 241 48 28 5796 73 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qcZ
private theorem row2 : Block 2 0 3 241 48 18 5796 253 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc0
private theorem row3 : Block 0 3 3 241 92 65 11075 126 := by
  have mask : region 1 0 0 3 = (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc1
private theorem row4 : Block 2 3 3 241 92 65 11075 128 := by
  exact Masked.ordinary qc2
private theorem row5 : Block 2 3 4 241 92 56 11075 281 := by
  exact Masked.ordinary qc3
theorem result : Aug 241 508 746 61173 0 0 0 := by
  have mainRows := CriticalTensor.GapTransfers.BelowPanels.rows 77 196 row0 row1 row2 (by decide) (by decide)
  have strips := CriticalTensor.GapTransfers.BelowPanels.rows 27 165 row3 row4 row5 (by decide) (by decide)
  have left : Masked.Aug Masked.firstMask 744 241 508 61007 164 0 0 :=
    recover (n:=5) (p:=15) (α:=89) (w:=92) (b:=48)
      (s:=11060) (r:=5707) (h:=744) (a:=241) mainRows strips (by decide) (by decide)
  have start : M 744 241 508 61007 164 0 0 1 0 0 0 := by
    have mask : region 1 0 0 0 = Masked.firstMask := by funext i j k; simp [region]
    unfold M; rw [mask]; exact left
  exact swap_last_two (swap_first_second (combine (by decide) start qc4))
end Case82


namespace Case131
open CriticalTensor.GapTransfers.BelowPanels
private theorem row0 : Block 0 0 2 339 97 5 16474 307 := by
  have mask : region 1 0 0 0 = (fun i j k => Masked.firstMask (0+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc5
private theorem row1 : Block 2 0 3 339 97 22 16474 409 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc6
private theorem row2 : Block 2 0 2 339 97 47 16474 128 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc7
private theorem row3 : Block 0 3 2 339 131 44 22192 180 := by
  have mask : region 1 0 0 3 = (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qc8
private theorem row4 : Block 2 3 7 339 131 23 22192 1105 := by
  exact Masked.ordinary qc9
private theorem row5 : Block 2 3 2 339 131 44 22192 182 := by
  exact Masked.ordinary qdA
theorem result : Aug 339 1145 1481 194012 0 0 0 := by
  have mainRows := CriticalTensor.GapTransfers.BelowPanels.rows 381 167 row0 row1 row2 (by decide) (by decide)
  have strips := CriticalTensor.GapTransfers.BelowPanels.rows 79 462 row3 row4 row5 (by decide) (by decide)
  have left : Masked.Aug Masked.firstMask 1479 339 1145 193748 262 0 0 :=
    recover (n:=8) (p:=3) (α:=238) (w:=131) (b:=97)
      (s:=22189) (r:=16236) (h:=1479) (a:=339) mainRows strips (by decide) (by decide)
  have start : M 1479 339 1145 193748 262 0 0 1 0 0 0 := by
    have mask : region 1 0 0 0 = Masked.firstMask := by funext i j k; simp [region]
    unfold M; rw [mask]; exact left
  exact swap_last_two (swap_first_second (combine (by decide) start qdB))
end Case131


namespace Case159
open CriticalTensor.GapTransfers.BelowPanels
private theorem row0 : Block 0 0 2 395 61 29 12086 163 := by
  have mask : region 1 0 0 0 = (fun i j k => Masked.firstMask (0+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdC
private theorem row1 : Block 2 0 5 395 61 23 12086 813 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdD
private theorem row2 : Block 2 0 3 395 61 26 12086 397 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdE
private theorem row3 : Block 0 3 2 395 78 4 15399 369 := by
  have mask : region 1 0 0 3 = (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdF
private theorem row4 : Block 2 3 2 395 78 4 15399 371 := by
  exact Masked.ordinary qdG
private theorem row5 : Block 2 3 3 395 78 71 15399 164 := by
  exact Masked.ordinary qdH
theorem result : Aug 395 1621 2013 320068 0 0 0 := by
  have mainRows := CriticalTensor.GapTransfers.BelowPanels.rows 277 208 row0 row1 row2 (by decide) (by decide)
  have strips := CriticalTensor.GapTransfers.BelowPanels.rows 742 175 row3 row4 row5 (by decide) (by decide)
  have left : Masked.Aug Masked.firstMask 2011 395 1621 319748 318 0 0 :=
    recover (n:=20) (p:=2) (α:=278) (w:=78) (b:=61)
      (s:=15397) (r:=11808) (h:=2011) (a:=395) mainRows strips (by decide) (by decide)
  have start : M 2011 395 1621 319748 318 0 0 1 0 0 0 := by
    have mask : region 1 0 0 0 = Masked.firstMask := by funext i j k; simp [region]
    unfold M; rw [mask]; exact left
  exact swap_last_two (swap_first_second (combine (by decide) start qdI))
end Case159


namespace Case208
open CriticalTensor.GapTransfers.BelowPanels
private theorem row0 : Block 0 0 2 493 292 49 72013 356 := by
  have mask : region 1 0 0 0 = (fun i j k => Masked.firstMask (0+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdJ
private theorem row1 : Block 2 0 3 493 292 53 72013 597 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdK
private theorem row2 : Block 2 0 4 493 292 168 72013 535 := by
  have mask : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j (0+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdL
private theorem row3 : Block 0 3 2 493 393 205 96851 30 := by
  have mask : region 1 0 0 3 = (fun i j k => Masked.firstMask (0+i) j (3+k)) := by
    funext i j k; simp [region]
  unfold Block; rw [← mask]; exact qdM
private theorem row4 : Block 2 3 4 493 393 17 96851 948 := by
  exact Masked.ordinary qdN
private theorem row5 : Block 2 3 2 493 393 205 96851 32 := by
  exact Masked.ordinary qdO
theorem result : Aug 493 2650 3140 653121 0 0 0 := by
  have mainRows := CriticalTensor.GapTransfers.BelowPanels.rows 824 166 row0 row1 row2 (by decide) (by decide)
  have strips := CriticalTensor.GapTransfers.BelowPanels.rows 572 424 row3 row4 row5 (by decide) (by decide)
  have left : Masked.Aug Masked.firstMask 3138 493 2650 652703 416 0 0 :=
    recover (n:=6) (p:=2) (α:=404) (w:=393) (b:=292)
      (s:=96849) (r:=71609) (h:=3138) (a:=493) mainRows strips (by decide) (by decide)
  have start : M 3138 493 2650 652703 416 0 0 1 0 0 0 := by
    have mask : region 1 0 0 0 = Masked.firstMask := by funext i j k; simp [region]
    unfold M; rw [mask]; exact left
  exact swap_last_two (swap_first_second (combine (by decide) start qdP))
end Case208

end Shift77Small.Trees

namespace Shift77D54

theorem span_185_256 : CriticalTensor.Spans 185 256 438 23653 := CriticalAugmented.zero_iff_spans.mp Shift77Small.Trees.Case54.result

end Shift77D54

namespace Shift77D82

theorem span_241_508 : CriticalTensor.Spans 241 508 746 61173 := CriticalAugmented.zero_iff_spans.mp Shift77Small.Trees.Case82.result

end Shift77D82

namespace Shift77D131

theorem span_339_1145 : CriticalTensor.Spans 339 1145 1481 194012 := CriticalAugmented.zero_iff_spans.mp Shift77Small.Trees.Case131.result

end Shift77D131

namespace Shift77D159

theorem span_395_1621 : CriticalTensor.Spans 395 1621 2013 320068 := CriticalAugmented.zero_iff_spans.mp Shift77Small.Trees.Case159.result

end Shift77D159

namespace Shift77D208

theorem span_493_2650 : CriticalTensor.Spans 493 2650 3140 653121 := CriticalAugmented.zero_iff_spans.mp Shift77Small.Trees.Case208.result

end Shift77D208

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R2.H2 := by
  intro d y hd low area
  obtain ⟨l,branches⟩ := shifted_seventy_seven_iff.mp area
  rcases branches with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have range : l=1 ∨ l=2 := by omega
    rcases range with rfl|rfl
    · exact Shift77D82.span_241_508
    exact Shift77D159.span_395_1621
  have range : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases range with rfl|rfl|rfl
  · exact Shift77D54.span_185_256
  · exact Shift77D131.span_339_1145
  exact Shift77D208.span_493_2650
