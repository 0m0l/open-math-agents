import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R2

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

namespace CriticalTensor.RectTail

/-- Only the starts are needed to propagate any given width. -/
theorem gap_origin {a : ℕ} (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ Starts a (a-3) d ∧
      b=d+2*t ∧ rank a b (a-3)=rank a d (a-3)+a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a (a-3) b
    · exact ⟨b,0,hb,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

end CriticalTensor.RectTail

/- # Removing the exceptional gap from the finite-width test

The width-two growth proof works even when the two initial widths are
reached from a smaller first side. For c = a+b−3 one can swap the short
sides after taking a backward step. It is therefore enough to test actual
rank drops, together with the starts in the first two dimensions. An
integral multiple of the long side is covered by width-two and width-three
panels without any additional tests.
-/

namespace CriticalTensor.RectTail

/-- A multiple of c is supplied by integral panels. -/
theorem gap_multiple {a b : ℕ} (ha : 4 ≤ a) (ab : a ≤ b)
    (multiple : (b+(a-3)) ∣ rank a b (a-3)) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  obtain ⟨m,eq⟩ := multiple
  have pos : 0 < rank a b (a-3) := by
    have h : 0 < a*b*(b+(a-3)) := by
      have h₁ : 0 < a := by omega
      have h₂ : 0 < b := by omega
      positivity
    by_contra! no
    have le := (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+(b+(a-3))-2)).mp no
    omega
  rw [Nat.mul_comm] at eq
  have hm : 0 < m := Nat.pos_of_mul_pos_right (eq ▸ pos)
  exact spans_of_band (Or.inl (band_of_multiple ha ab (by omega) rfl hm eq))

/-- The first two widths need no special treatment once the smaller
dimension is at least six, unless they also break the increment rule. -/
theorem gap_swap_step {a d : ℕ} (ha : 6 ≤ a) (ad : a ≤ d) (early : d < a+2)
    (step : rank a d (a-3)=rank a (d-2) (a-3)+a)
    (smaller : Spans (d-2) a (a+(d-2-3)) (rank (d-2) a (d-2-3))) :
    Spans a d (d+(a-3)) (rank a d (a-3)) := by
  let b := d-2
  have rankEq : rank b a (b-3) = rank a b (a-3) := by
    unfold rank
    rw [Nat.mul_comm b a, Nat.add_comm b a, show a+(b-3)=b+(a-3) by dsimp [b];omega]
  change Spans b a (a+(b-3)) (rank b a (b-3)) at smaller
  rw [rankEq, show a+(b-3)=b+(a-3) by dsimp [b];omega] at smaller
  have inner : Spans a b (b+(a-3)) (rank a b (a-3)) :=
    CriticalAugmented.zero_iff_spans.mp
      (CriticalAugmented.swap_first_second (CriticalAugmented.zero_iff_spans.mpr smaller))
  have grow := rect_grow a b (b+(a-3)) 2 _ a 1 inner
    (Gap.sharp ha (by dsimp [b];omega) (Gap.capacity (by omega) (by dsimp [b];omega))) (cross_width_two _ (by omega))
  rw [step]
  rw [show b+2*1=d by dsimp [b];omega,
      show b+(a-3)+2*1=d+(a-3) by dsimp [b];omega,Nat.mul_one] at grow
  exact grow

end CriticalTensor.RectTail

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

/- # Three starting witnesses on rows 56 and 57 -/

namespace Window57.Trees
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
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)

private theorem W (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U (V (U f))) g
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@E 0
abbrev f:=@F 0
abbrev g:=@G 0
abbrev h:=@A 3
abbrev i:=@A 1
abbrev j:=@H 0
abbrev k:=@A 2
abbrev l:=@L 0
abbrev m:=@C 3
abbrev n:=@E 3
abbrev o:=@B 3
abbrev p:=@O 0
abbrev q:=@S 0
abbrev r:=@D 3
abbrev s:=@A 6
abbrev t:=@A 7
abbrev u:=@G 3
abbrev v:=@C 2
abbrev w:=@A 5
abbrev x:=@W 0
abbrev y:=@B 5
abbrev z:=@C 7

abbrev bE:=ml 2 2 0 2 0 1
abbrev jB:=Z 2 0 0 (U (V (U bE))) (V (U bE))
abbrev a2:=ml 2 4 1 3 0 0
abbrev d8:=ml 2 4 0 4 2 0
abbrev dC:=c a2 d8
abbrev o6:=ml 2 8 0 8 0 1
abbrev cR:=ml 2 8 0 8 4 0
abbrev CP:=c o6 cR
abbrev f1:=ml 2 14 0 14 0 1
abbrev bF:=ml 2 14 0 14 7 0
abbrev dD:=c f1 bF
abbrev o7:=ml 2 28 0 28 14 0
abbrev CQ:=c (ml 2 28 0 28 0 1) o7
abbrev o8:=a (l (a (Z 0 0 1 (V jB) (U dC)) CP) dD) CQ
abbrev f2:=C 1 o8 o8
abbrev f3:=v o8 f2
abbrev o9:=ml 6 28 0 78 15 0
abbrev CR:=b o9 o9
abbrev f4:=ml 6 14 0 42 7 0
abbrev pA:=b f4 f4
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev pB:=c d8 d8
abbrev a9:=a aA pB
abbrev CS:=ml 2 7 0 14 0 0
abbrev CT:=c CS CS
abbrev bM:=a a9 CT
abbrev pC:=c bM bM
abbrev pD:=a CR (a pA (e bM pC))
abbrev CU:=ml 28 30 0 450 0 13
abbrev aW:=f aA aA
abbrev aH:=j aA aW
abbrev bA:=a aH aH
abbrev aI:=j aA bA
abbrev f5:=a aI aI
abbrev jC:=j aA f5
abbrev CV:=ml 9 30 0 150 0 4
abbrev CW:=ml 14 30 0 240 0 6
abbrev CX:=d (d f3 pD) (f (b CU CU) (d (d (e (ml 2 30 0 0 30 0) (e (ml 2 30 0 0 0 2) jC)) (b CV CV)) (b CW CW)))
abbrev f6:=d pD pD
abbrev f7:=d f6 f6
abbrev CY:=ml 28 86 0 1290 0 13
abbrev cS:=a aW aW
abbrev aF:=j aA cS
abbrev aJ:=a aF aF
abbrev bN:=a aJ aJ
abbrev f8:=j aA bN
abbrev aX:=j aA aJ
abbrev pE:=a aX aX
abbrev f9:=a f8 pE
abbrev CZ:=ml 9 86 0 430 0 4
abbrev C0:=ml 14 86 0 688 0 6
abbrev pF:=ml 22 28 0 308 14 0
abbrev C1:=b pF pF
abbrev C2:=ml 2 22 0 0 22 0
abbrev C3:=ml 9 22 0 110 0 4
abbrev C4:=b C3 C3
abbrev C5:=ml 15 22 0 198 0 6
abbrev C6:=a C1 (f (d (e C2 aX) C4) (b C5 C5))
abbrev pG:=d C6 C6
abbrev C7:=ml 8 28 0 112 14 0
abbrev C8:=ml 8 14 0 48 8 0
abbrev C9:=a (b C7 C7) (a (b C8 C8) (d pC pC))
abbrev Da:=m f3 f3
abbrev pH:=A 14 (A 9 (F 3 CX CX) (f (d (C 5 (v f2 f2) (m f2 f3)) f7) (d f7 f7))) (A 14 (d (b CY CY) (d (d (e (ml 2 86 0 0 86 0) (e (ml 2 86 0 0 0 2) f9)) (b CZ CZ)) (b C0 C0))) (F 14 pG (C 12 (d f2 (d C9 C9)) (C 6 Da Da))))
abbrev gA:=B 29 pH pH
abbrev jD:=B 58 pH gA
abbrev pI:=c bF bF
abbrev aG:=ml 2 3 0 3 0 1
abbrev bZ:=c aG aG
abbrev d9:=l bZ bZ
abbrev dE:=ml 2 6 0 6 0 1
abbrev aR:=ml 2 6 0 6 3 0
abbrev eA:=c dE aR
abbrev pJ:=Y 3 0 0 d9 (U eA)
abbrev gB:=ml 2 2 0 0 0 2
abbrev b0:=X 0 0 0 gB (V gB)
abbrev cT:=x bE b0
abbrev pK:=f cT cT
abbrev Db:=q a2 pK
abbrev b1:=ml 2 6 1 5 0 0
abbrev b2:=c dE dE
abbrev jE:=e aR b2
abbrev bO:=ml 2 4 0 2 3 0
abbrev aY:=q aG aA
abbrev b3:=g aG aY
abbrev Dc:=e bO b3
abbrev aD:=ml 2 7 0 7 0 1
abbrev eB:=d a9 a9
abbrev jF:=e aD eB
abbrev Dd:=a jF jF
abbrev De:=d Dd Dd
abbrev gC:=c dD bM
abbrev pL:=ml 18 28 0 234 15 0
abbrev pM:=b pL pL
abbrev a5:=d a9 eB
abbrev gD:=b a5 a5
abbrev jG:=c a5 gD
abbrev eC:=ml 3 3 0 0 0 3
abbrev pN:=X 0 0 0 (V eC) eC
abbrev a3:=b eC pN
abbrev Df:=p a3 a3
abbrev jH:=x eC Df
abbrev jI:=c jH jH
abbrev Dg:=a (a jG jG) (a jG (c jI jI))
abbrev Dh:=c Dg Dg
abbrev Di:=f (b (d (m (l dD dD) (n (a pI bM) (i (k pJ (F 1 Db Db)) (a (e b1 jE) (a Dc Dc))))) (a De (e bM (d gC gC)))) (b pM pM)) (d Dh Dh)
abbrev jJ:=ml 9 56 0 180 36 0
abbrev Dj:=ml 4 14 0 28 0 2
abbrev pO:=b Dj Dj
abbrev dF:=ml 2 2 1 1 0 0
abbrev dG:=c dF bE
abbrev aE:=ml 2 5 0 5 0 1
abbrev bP:=c aE aE
abbrev jK:=l dG bP
abbrev b4:=c aD aD
abbrev pP:=l jK b4
abbrev Dk:=k pO (C 1 pP pP)
abbrev gE:=c f1 f1
abbrev Dl:=l pP gE
abbrev aP:=ml 2 3 1 2 0 0
abbrev pQ:=D 1 aP aP
abbrev a4:=E 2 aP pQ
abbrev jL:=H 3 aA a4
abbrev gF:=H 3 aA jL
abbrev gG:=H 3 aA gF
abbrev eD:=a cS cS
abbrev aZ:=j aA eD
abbrev eE:=b (ml 3 14 0 0 0 3) (ml 3 14 0 0 14 0)
abbrev Dm:=B 9 jJ (B 9 jJ (B 9 jJ (B 9 jJ (C 5 (k Dk Dk) (n (i Dl Dl) (a (a (u aG gG) aZ) (a aI eE)))))))
abbrev pR:=ml 12 56 0 348 27 0
abbrev pS:=b pR (b pR pR)
abbrev pT:=ml 24 56 0 696 27 0
abbrev Dn:=b pT (b pT pT)
abbrev jM:=b Dn Dn
abbrev pU:=ml 56 87 0 2523 0 27
abbrev Do:=b pU (b pU pU)
abbrev Dp:=ml 3 56 0 81 29 0
abbrev pV:=u aG gF
abbrev Dq:=a eD eD
abbrev pW:=ml 25 56 0 725 27 0
abbrev Dr:=d (d (n Dp (r Dp (a (a pV eD) Dq))) pS) (b pW (b pW pW))
abbrev pX:=ml 45 56 0 1305 27 0
abbrev Ds:=b pX (b pX pX)
abbrev b5:=g aG aW
abbrev Dt:=f b5 b5
abbrev Du:=ml 6 8 0 40 0 1
abbrev Dv:=b Du Du
abbrev b6:=e aD a9
abbrev jN:=a b6 b6
abbrev Dw:=d jN jN
abbrev Dx:=d bM bM
abbrev Dy:=d bM Dx
abbrev Dz:=ml 6 14 0 60 4 0
abbrev DA:=b Dz Dz
abbrev DB:=a Dy DA
abbrev DC:=b DB DB
abbrev DD:=e (a (j (q b1 Dt) Dv) Dw) (c DC DC)
abbrev DE:=C 1 DD DD
abbrev DF:=d (k DE DE) jM
abbrev DG:=A 14 (a (F 9 (F 3 Di Di) (d (d Dm (b pS pS)) jM)) (b Do Do)) (A 8 (f (o Dr Dr) (b Ds Ds)) (F 4 DF DF))
abbrev pY:=ml 11 56 0 319 27 0
abbrev DH:=b pY (b pY pY)
abbrev pZ:=ml 22 56 0 638 27 0
abbrev DI:=b pZ (b pZ pZ)
abbrev DJ:=d (d Dm (b DH DH)) (b DI DI)
abbrev p0:=ml 44 56 0 1276 27 0
abbrev DK:=b p0 (b p0 p0)
abbrev DL:=b DK DK
abbrev p1:=ml 56 88 0 2552 0 27
abbrev DM:=b p1 (b p1 p1)
abbrev DN:=b DM DM
abbrev p2:=ml 42 56 0 1218 27 0
abbrev DO:=b p2 (b p2 p2)
abbrev DP:=b DO DO
abbrev b7:=g b0 aA
abbrev b8:=e aE b7
abbrev DQ:=f b8 b8
abbrev eF:=ml 2 5 1 4 0 0
abbrev p3:=D 1 eF eF
abbrev p4:=E 4 eF (v p3 p3)
abbrev p5:=G 5 aE p4
abbrev DR:=G 5 aE p5
abbrev DS:=G 5 aE DR
abbrev DT:=b (ml 5 14 0 0 0 5) (ml 5 14 0 0 14 0)
abbrev DU:=b (ml 5 28 0 0 0 5) (ml 5 28 0 0 28 0)
abbrev DV:=ml 5 56 0 150 26 0
abbrev DW:=ml 10 56 0 300 26 0
abbrev DX:=ml 25 56 0 750 26 0
abbrev DY:=y (ml 45 56 0 1215 29 0) (d (d (d (a (a (w DQ DS) DT) DU) (b DV DV)) (b DW DW)) (b DX DX))
abbrev DZ:=y DY DY
abbrev D0:=F 20 (b DP DP) (B 10 DZ DZ)
abbrev D1:=B 87 jD (B 58 DG (A 40 (a (f (B 9 DJ DJ) (b DL DL)) (b DN DN)) (A 20 D0 D0)))
abbrev p6:=B 58 gA gA
abbrev D2:=B 116 p6 p6
abbrev p7:=c b1 aR
abbrev p8:=a (l (l p7 CP) dD) CQ
abbrev jO:=D 1 p8 p8
abbrev p9:=E 2 p8 jO
abbrev qA:=m jO p9
abbrev jP:=b pL pM
abbrev jQ:=b jP jP
abbrev D3:=b jQ jQ
abbrev dH:=g dF cT
abbrev qB:=ml 4 8 0 16 0 2
abbrev jR:=b qB qB
abbrev D4:=ml 4 16 0 32 0 2
abbrev D5:=a (a (C 1 dH dH) jR) (b D4 D4)
abbrev D6:=ml 7 28 0 105 13 0
abbrev D7:=b D6 D6
abbrev D8:=ml 13 28 0 195 13 0
abbrev D9:=b D8 D8
abbrev Ea:=d (e D5 (b D7 D7)) (b D9 D9)
abbrev gH:=ml 10 28 0 130 15 0
abbrev eG:=u aG a4
abbrev jS:=u aG eG
abbrev bB:=u aG jS
abbrev bG:=ml 6 7 0 21 0 3
abbrev qC:=b bG bG
abbrev Eb:=ml 6 18 0 54 0 3
abbrev Ec:=m (B 2 (ml 4 28 0 52 15 0) D5) (o o9 (a (j bB qC) (b Eb Eb)))
abbrev qD:=b gH gH
abbrev Ed:=b gH qD
abbrev jT:=ml 11 28 0 165 13 0
abbrev Ee:=b jT jT
abbrev qE:=b Ee Ee
abbrev gI:=b jT qE
abbrev gJ:=y (B 2 Ea Ea) (d (c (y gH (y gH Ec)) (b Ed Ed)) (b gI gI))
abbrev Ef:=F 9 gJ gJ
abbrev Eg:=ml 3 14 0 24 6 0
abbrev bH:=f b3 b3
abbrev qF:=f bB bH
abbrev Eh:=b (ml 6 7 0 0 7 0) (ml 6 7 0 0 0 6)
abbrev Ei:=a qF Eh
abbrev Ej:=ml 9 14 0 84 0 3
abbrev Ek:=a (m (b Eg Eg) Ei) (b Ej Ej)
abbrev jU:=ml 9 28 0 117 15 0
abbrev qG:=b jU jU
abbrev qH:=b jU (b qG qG)
abbrev qI:=b jU qG
abbrev El:=b qI qI
abbrev qJ:=c El El
abbrev Em:=ml 22 28 0 330 13 0
abbrev En:=b Em Em
abbrev cU:=ml 4 5 0 10 0 2
abbrev qK:=g aP aY
abbrev qL:=S 1 bO (E 1 bO qK)
abbrev Eo:=ml 2 3 0 2 2 0
abbrev eH:=c o6 o6
abbrev qM:=e cR eH
abbrev Ep:=g Eo qM
abbrev dI:=f eB eB
abbrev Er:=ml 7 8 0 32 0 3
abbrev Es:=f dI (b Er Er)
abbrev Et:=b Es Es
abbrev Eu:=e (a (B 1 cU qL) (c Ep Ep)) Et
abbrev Ev:=F 1 Eu Eu
abbrev jV:=ml 5 28 0 65 15 0
abbrev bI:=d b7 b7
abbrev b9:=ml 3 4 0 6 2 0
abbrev qN:=O 3 aY a4
abbrev gK:=S 3 b9 qN
abbrev Ew:=O 3 (D 1 dH dH) gK
abbrev Ex:=S 5 bI Ew
abbrev Ey:=G 5 bI Ex
abbrev qO:=f bI bI
abbrev qP:=a qO qO
abbrev Ez:=b jV (b jV jV)
abbrev EA:=A 9 (f (e (b Ek qH) qJ) (d qJ qJ)) (y (F 4 (b En En) (F 2 Ev Ev)) (f (d (d (D 5 jV (a (G 5 bI (G 5 bI Ey)) (b qP qP))) (c Ez Ez)) gI) (d gI gI)))
abbrev EB:=B 12 EA EA
abbrev EC:=b Ek qI
abbrev qQ:=b jT (b qE qE)
abbrev ED:=f (d (r EC EC) qQ) (d qQ qQ)
abbrev EE:=B 6 ED ED
abbrev jW:=e aD b6
abbrev gL:=a jW jW
abbrev eI:=a aY aY
abbrev eJ:=g aG eI
abbrev EF:=d (g aP eJ) (b (ml 4 8 0 16 4 0) qB)
abbrev EG:=ml 10 28 0 160 12 0
abbrev jX:=ml 15 28 0 225 13 0
abbrev EH:=b jX jX
abbrev qR:=b EH EH
abbrev EI:=b jX (b qR qR)
abbrev EJ:=F 2 gJ (c (b (d (k (d gL gL) (F 1 EF EF)) (b EG EG)) (d qH qH)) (c EI EI))
abbrev EK:=F 22 (F 12 EE EE) (F 11 EJ EJ)
abbrev EL:=B 203 D2 (A 92 (A 48 (F 36 (C 18 (c (b (B 9 (ml 18 56 0 468 30 0) (C 5 (v jO jO) qA)) (a jQ jQ)) (a D3 D3)) (A 9 gJ gJ)) (F 18 Ef Ef)) (C 24 EB EB)) (A 46 EK EK))
abbrev EM:=D 435 (B 174 gA D1) EL
abbrev EN:=B 87 jD (B 29 gA DG)
abbrev qS:=ml 10 56 0 350 21 0
abbrev EO:=b qS (b qS qS)
abbrev EP:=ml 10 28 0 140 14 0
abbrev EQ:=ml 10 14 0 60 8 0
abbrev cA:=j a9 dI
abbrev ER:=ml 7 10 0 70 0 0
abbrev ES:=a (b EP EP) (a (b EQ EQ) (f cA (b ER ER)))
abbrev ET:=d ES ES
abbrev qT:=ml 2 8 1 7 0 0
abbrev dJ:=p cT cT
abbrev jY:=a dJ dJ
abbrev EU:=e qT (d jY jY)
abbrev EV:=F 1 EU EU
abbrev EW:=k EV EV
abbrev qU:=ml 4 28 0 56 0 2
abbrev eK:=l dG bZ
abbrev EX:=ml 4 5 0 16 1 0
abbrev jZ:=T 0 b0 b0
abbrev gM:=d jZ jZ
abbrev EY:=a (q eK (b EX EX)) (e cR (f gM gM))
abbrev EZ:=k (e (ml 2 28 0 14 21 0) (b (ml 4 28 0 56 14 0) qU)) (i EY EY)
abbrev E0:=B 2 EZ EZ
abbrev cV:=b (ml 3 7 0 0 0 3) (ml 3 7 0 0 7 0)
abbrev j0:=a gF cV
abbrev E1:=a j0 (a eJ eJ)
abbrev E2:=a E1 f5
abbrev E3:=b f6 f6
abbrev qV:=ml 22 56 0 770 21 0
abbrev eL:=ml 2 4 0 4 0 1
abbrev eM:=c eL d8
abbrev j1:=e a2 eM
abbrev E4:=F 1 j1 j1
abbrev E5:=b (ml 4 8 0 0 8 0) (ml 4 8 0 0 0 4)
abbrev qW:=a E4 E5
abbrev E6:=k pO qW
abbrev aK:=ml 2 9 0 9 0 1
abbrev cB:=c aK aK
abbrev E7:=l (a (g dF jZ) cB) gE
abbrev gN:=b (ml 3 11 0 0 0 3) (ml 3 11 0 0 11 0)
abbrev qX:=ml 3 10 0 0 0 3
abbrev cC:=b qX (ml 3 10 0 0 10 0)
abbrev E8:=j aA cC
abbrev E9:=C 5 (k E6 E6) (n (i E7 E7) (a (a (a a4 gN) aI) (a E8 eD)))
abbrev Fa:=d eJ eJ
abbrev Fb:=ml 2 3 0 6 0 0
abbrev cW:=a aA (c Fb Fb)
abbrev qY:=c eA cW
abbrev qZ:=q eA qY
abbrev Fc:=e (ml 2 12 0 6 9 0) (f qZ qZ)
abbrev Fd:=a (d (a qF Fa) DA) (f Fc Fc)
abbrev Fe:=ml 3 56 0 51 39 0
abbrev Ff:=B 6 (C 6 E9 (h Fd Fd)) (n (n Fe (r Fe (r (ml 3 56 0 63 35 0) E2))) (b (d f3 f6) (a jP jP)))
abbrev j2:=g aG b3
abbrev eN:=g aG j2
abbrev Fg:=S 3 aW qN
abbrev q0:=u aW Fg
abbrev Fh:=h (c eN eN) (u b9 q0)
abbrev gO:=c aI aI
abbrev q1:=ml 7 28 0 119 11 0
abbrev Fi:=d (a Fh gO) (b q1 (b q1 q1))
abbrev Fj:=ml 3 28 0 60 8 0
abbrev eO:=b (ml 3 8 0 0 0 3) (ml 3 8 0 0 8 0)
abbrev q2:=a aH eO
abbrev q3:=ml 14 28 0 238 11 0
abbrev q4:=ml 5 14 0 45 5 0
abbrev q5:=b q4 (b q4 q4)
abbrev dK:=ml 3 6 0 9 3 0
abbrev q6:=c dK aH
abbrev gP:=f q6 q6
abbrev gQ:=q aP aA
abbrev gR:=G 2 gQ (O 1 gQ gQ)
abbrev Fk:=ml 5 6 0 5 5 0
abbrev j3:=e aE b8
abbrev q7:=q aE j3
abbrev Fl:=g aE q7
abbrev j4:=b Fk Fl
abbrev q8:=ml 11 14 0 99 5 0
abbrev Fm:=f (m q5 (h gP (f gR j4))) (b q8 (b q8 q8))
abbrev Fn:=e aD jW
abbrev Fo:=e aD Fn
abbrev j5:=b (ml 6 7 0 7 0 5) Fo
abbrev q9:=ml 3 14 0 27 5 0
abbrev Fp:=c q9 (b q9 q9)
abbrev Fq:=c Fp Fp
abbrev Fr:=d Fq Fq
abbrev Fs:=ml 9 56 0 153 39 0
abbrev Ft:=ml 7 10 0 35 5 0
abbrev Fu:=b Ft (b cA cA)
abbrev Fv:=f Fu Fu
abbrev Fw:=ml 2 5 0 10 0 0
abbrev gS:=a b7 (c Fw Fw)
abbrev j6:=ml 2 10 0 10 0 1
abbrev dL:=ml 2 10 0 10 5 0
abbrev j7:=c j6 dL
abbrev j8:=c j7 gS
abbrev rA:=e gS j8
abbrev eP:=ml 5 6 0 15 3 0
abbrev Fx:=b Ft cA
abbrev rB:=f Fx Fx
abbrev cD:=ml 5 14 0 35 7 0
abbrev gT:=b cD cD
abbrev Fy:=b cD gT
abbrev gU:=d Fy Fy
abbrev Fz:=b gU gU
abbrev FA:=F 5 (c Fv Fv) (c (b (F 5 rA (E 5 j7 (f p5 (b eP eP)))) rB) Fz)
abbrev cE:=f b7 bI
abbrev FB:=b eP cE
abbrev FC:=D 1 b1 b1
abbrev FD:=E 2 aR FC
abbrev gV:=ml 3 3 0 3 0 2
abbrev j9:=ml 3 5 0 3 4 0
abbrev FE:=o j9 jS
abbrev FF:=W 3 gV FE
abbrev FG:=w FB (G 5 b8 (r FD FF))
abbrev rC:=ml 2 14 0 0 14 0
abbrev gW:=e (ml 2 14 0 0 0 2) aI
abbrev kA:=e rC gW
abbrev FH:=b cD kA
abbrev gX:=ml 7 14 0 49 7 0
abbrev rD:=b gX gX
abbrev kB:=b gX (b rD rD)
abbrev FI:=e cD (e cD (e gT (e gT (c cD (b cD FH)))))
abbrev rE:=f eG (b b9 b9)
abbrev FJ:=n cW rE
abbrev FK:=b (ml 6 8 0 24 0 3) (ml 6 8 0 24 4 0)
abbrev rF:=b bG a5
abbrev kC:=a rF rF
abbrev FL:=b bG gD
abbrev FM:=a FL FL
abbrev rG:=p gD gD
abbrev FN:=g bG (g a5 rG)
abbrev FO:=f (c (b (j FJ FK) kC) FM) (f FN FN)
abbrev FP:=ml 14 22 0 154 0 7
abbrev FQ:=b FP FP
abbrev FR:=E 1 (ml 2 7 0 4 5 0) (g dF d9)
abbrev cF:=g aG aH
abbrev rH:=ml 5 7 0 20 3 0
abbrev rI:=b rH rH
abbrev FS:=g FR (q cF (b rH rI))
abbrev rJ:=ml 7 13 0 52 0 3
abbrev FT:=b rJ (b rJ rJ)
abbrev kD:=B 2 FQ (f (F 1 FS FS) (f FT FT))
abbrev FU:=ml 7 11 0 55 0 2
abbrev dM:=Z 1 0 1 (V (U bE)) (U dG)
abbrev kE:=E 1 Eo dM
abbrev FV:=a kE qM
abbrev rK:=k (b FU FU) (E 2 (ml 2 11 0 10 6 0) (C 1 FV FV))
abbrev kF:=ml 11 14 0 77 7 0
abbrev rL:=b kF kF
abbrev rM:=b kF rL
abbrev FW:=f rM rM
abbrev FX:=c b5 b5
abbrev gY:=u aG jL
abbrev FY:=u aG gY
abbrev kG:=u aG FY
abbrev rN:=h aW kG
abbrev rO:=ml 9 11 0 63 4 0
abbrev FZ:=b rO (b rO rO)
abbrev F0:=D 7 (B 2 kD kD) (o (b (v rK rK) FW) (b (d (n (ml 3 22 0 24 14 0) (h (a FX FX) (c rN (a eI eI)))) (a FZ FZ)) FW))
abbrev gZ:=O 11 F0 F0
abbrev F1:=S 22 (B 11 (F 5 FA FA) (B 6 (d (e (a FG FH) (a kB kB)) (a FI FI)) (F 3 FO FO))) gZ
abbrev F2:=A 43 F1 F1
abbrev eQ:=ml 5 7 0 15 4 0
abbrev F3:=g aE cE
abbrev rP:=b eQ F3
abbrev F4:=c eQ (b eQ rP)
abbrev g0:=ml 2 7 1 6 0 0
abbrev rQ:=ml 7 11 0 44 0 3
abbrev F5:=b rQ rQ
abbrev rR:=b F5 F5
abbrev F6:=b rQ rR
abbrev F7:=ml 5 9 0 0 0 5
abbrev F8:=ml 5 9 0 0 9 0
abbrev kH:=b F7 F8
abbrev kI:=b F7 kH
abbrev F9:=f kI kI
abbrev aS:=ml 2 11 0 11 0 1
abbrev g1:=c aR aR
abbrev eR:=a b7 g1
abbrev rS:=d eR (d eR eR)
abbrev bJ:=a pB b7
abbrev kJ:=e aK bJ
abbrev dN:=e aK kJ
abbrev g2:=ml 2 5 0 4 3 0
abbrev Ga:=D 1 a2 a2
abbrev Gb:=W 2 bE Ga
abbrev rT:=E 2 g2 (E 2 g2 Gb)
abbrev Gc:=k (g bO dN) (a rT bH)
abbrev Gd:=j jW (b (ml 7 17 0 0 0 7) (ml 7 17 0 0 17 0))
abbrev Ge:=F 5 (a (O 2 (p F4 F4) (b (j (D 1 g0 g0) dI) (f rP rP))) (c F6 F6)) (B 4 (e (g aP aJ) (a F9 (b (ml 9 11 0 33 0 6) (e aS (e aS (e aS rS)))))) (d (B 2 Gc Gc) (b Gd Gd)))
abbrev Gf:=B 7 Ge Ge
abbrev Gg:=O 14 Gf Gf
abbrev Gh:=F 22 gZ gZ
abbrev eS:=ml 14 33 0 231 0 7
abbrev rU:=b eS eS
abbrev rV:=b rU rU
abbrev Gi:=b eS rV
abbrev rW:=b Gi Gi
abbrev Gj:=e eS (c rW rW)
abbrev Gk:=f Gj Gj
abbrev cX:=b (ml 3 12 0 0 0 3) (ml 3 12 0 0 12 0)
abbrev Gl:=ml 2 7 0 6 4 0
abbrev Gm:=E 1 Gl jK
abbrev Gn:=v (j aA cX) (i Gm Gm)
abbrev Go:=ml 9 28 0 144 12 0
abbrev Gp:=ml 18 28 0 288 12 0
abbrev kK:=b eS rU
abbrev Gq:=d kK kK
abbrev Gr:=b rV rV
abbrev Gs:=c Gr Gr
abbrev Gt:=ml 2 4 0 0 4 0
abbrev eT:=c cW cW
abbrev rX:=g Gt eT
abbrev Gu:=f rX rX
abbrev Gv:=ml 2 17 1 16 0 0
abbrev Gw:=c cR cR
abbrev Gx:=a Gw bJ
abbrev Gy:=k (a Gu Gu) (d (D 1 Gv Gv) (e (ml 2 17 0 17 0 1) (d Gx Gx)))
abbrev Gz:=ml 3 4 0 9 1 0
abbrev rY:=b Gz Gz
abbrev kL:=f rY gM
abbrev GA:=f kL kL
abbrev GB:=f GA GA
abbrev GC:=ml 8 14 0 80 4 0
abbrev dO:=b (ml 3 6 0 0 0 3) (ml 3 6 0 0 6 0)
abbrev rZ:=a a4 dO
abbrev GD:=b kK kK
abbrev kM:=b eS rW
abbrev GF:=c kM kM
abbrev GG:=f GF GF
abbrev GH:=a GG GG
abbrev GI:=a (A 11 (b Gk Gk) (O 7 (b (b (f (d (k Gn Gn) (b Go Go)) (b Gp Gp)) Gq) (c Gs Gs)) (b (b (b (m (v Gy Gy) (h (f GB GB) (F 3 (b GC GC) (f (m kJ rZ) (d dN dN))))) Gq) (d GD GD)) (d kM kM)))) (b GH GH)
abbrev dP:=ml 14 63 0 441 0 7
abbrev GJ:=ml 2 6 0 12 0 0
abbrev GK:=c GJ GJ
abbrev r0:=a GK bJ
abbrev GM:=ml 2 15 0 30 0 0
abbrev GN:=c GM GM
abbrev GO:=ml 2 33 0 66 0 0
abbrev GP:=a (a r0 GN) (c GO GO)
abbrev aB:=ml 2 15 0 15 0 1
abbrev r1:=c aB aB
abbrev GQ:=ml 2 33 0 33 0 1
abbrev GR:=a (l (l b2 cB) r1) (c GQ GQ)
abbrev GS:=c GP GR
abbrev cY:=b (ml 3 9 0 0 0 3) (ml 3 9 0 0 9 0)
abbrev GU:=e GR (a (a (j aA cY) aZ) (j aA Dq))
abbrev GV:=d GS (d GU GU)
abbrev r2:=b dP dP
abbrev GW:=b dP r2
abbrev GX:=b GW GW
abbrev r3:=b dP (b GX GX)
abbrev GY:=d (c (b dP GV) r3) (c r3 r3)
abbrev GZ:=ml 28 63 0 882 0 14
abbrev g3:=n aH gR
abbrev kN:=g aP aW
abbrev r4:=D 1 kN kN
abbrev G0:=A 4 g3 (F 2 r4 r4)
abbrev bQ:=ml 3 14 0 21 7 0
abbrev G1:=b bQ bQ
abbrev G2:=c G1 G1
abbrev r5:=d G2 G2
abbrev kO:=f r5 r5
abbrev g4:=D 1 bO dH
abbrev G3:=f g4 gM
abbrev G4:=F 1 G3 G3
abbrev G5:=F 2 G4 G4
abbrev r6:=ml 4 14 0 14 0 3
abbrev kP:=b r6 Dx
abbrev r7:=e bQ (e bQ (e bQ kP))
abbrev r8:=e bQ r7
abbrev r9:=ml 3 31 0 62 0 1
abbrev sA:=ml 5 31 0 93 0 2
abbrev G6:=a b3 b3
abbrev kQ:=a G6 G6
abbrev g5:=ml 3 4 0 3 3 0
abbrev G7:=b g5 b3
abbrev G8:=a G7 G7
abbrev G9:=a G8 G8
abbrev kR:=b r2 r2
abbrev kS:=b dP kR
abbrev kT:=b dP (b kS kS)
abbrev Ha:=b kR kR
abbrev Hb:=e (b GV kR) (c Ha Ha)
abbrev Hc:=c kT kT
abbrev Hd:=d Hc Hc
abbrev He:=f Hd Hd
abbrev Hf:=a (F 21 (b GY GY) (c (b (b (B 21 (b GZ GZ) (C 6 (A 8 (a (f (E 7 aI G0) r5) kO) (a (B 8 (ml 14 16 0 80 0 9) (F 4 G5 G5)) (f r8 r8))) (C 6 (b (ml 6 63 0 288 15 0) (e GP GS)) (n (h (c r9 (b r9 r9)) (r (ml 3 32 0 42 18 0) (a (a kG cS) eD))) (h (b sA (b sA sA)) (c (a (h cV gG) kQ) (a G9 G9))))))) (d kS kS)) (d kT kT)) (c Hb Hb))) (b He He)
abbrev pjE:=C 42 (D 22 (B 360 (A 69 (F 11 (C 19 (b (d (y (ml 10 56 0 260 30 0) qA) EO) (b ET ET)) (m (E 16 (e (ml 2 56 0 65 24 0) (a (a Dy pA) CR)) (B 8 (A 4 EW EW) (D 4 E0 E0))) (b (e E2 EO) E3))) (b (d (B 11 (ml 22 56 0 572 30 0) (C 6 qA (m p9 p9))) (b qV (b qV qV))) (b pG pG))) (F 27 (C 21 Ff Ff) (B 9 (F 9 (F 3 (m Fi Fi) (d (o (ml 9 28 0 99 17 0) (m (b Fj Fj) (d E1 (a q2 q2)))) (b q3 (b q3 q3)))) (F 3 (F 3 Fm Fm) (d (m (a q5 q5) (a (a (S 3 aH (S 3 b5 Fg)) j5) (a j5 j5))) (a Fr Fr)))) (d (d (B 9 Fs (B 9 Fs E9)) E3) (b f7 f7))))) (A 188 (C 86 F2 F2) (F 88 (E 44 (A 28 Gg Gg) (A 22 gZ gZ)) (F 44 Gh Gh)))) (D 11 GI GI)) (B 21 Hf Hf)
abbrev Hg:=b Ec (b qD qD)
abbrev sB:=b (ml 3 28 0 0 0 3) (ml 3 28 0 0 28 0)
abbrev Hh:=E 7 (ml 2 56 0 52 30 0) (C 4 (a (a j0 eE) sB) (A 4 (b (ml 4 28 0 0 28 0) (ml 4 28 0 0 0 4)) (k qW qW)))
abbrev g6:=n aR bB
abbrev Hi:=n aR g6
abbrev g7:=ml 3 5 1 8 0 0
abbrev Hj:=B 1 g7 g7
abbrev Hk:=D 2 Hj Hj
abbrev Hl:=D 15 (G 6 aR (F 3 Hi Hi)) (G 15 eP (G 15 eP (B 9 (G 6 aR (F 3 g6 g6)) (E 9 (ml 3 9 0 9 6 0) (G 8 g7 (F 4 Hk Hk))))))
abbrev Hm:=ml 7 15 0 0 0 7
abbrev Hn:=ml 7 15 0 0 15 0
abbrev sC:=b Hm Hn
abbrev sD:=b Hm (b Hn (b sC sC))
abbrev kU:=b jX qR
abbrev Ho:=b kU kU
abbrev Hp:=f kU kU
abbrev Hq:=b Hp Hp
abbrev Hr:=f (d (D 35 (w Hg Hg) (D 21 (B 7 Hh Hh) (E 21 (ml 6 56 0 156 30 0) (a (a Hl sD) (a sD sD))))) (a Ho Ho)) (f Hq Hq)
abbrev sE:=b cU cU
abbrev sF:=ml 4 7 0 0 7 0
abbrev sG:=b sF (ml 4 7 0 0 0 4)
abbrev Hs:=ml 5 8 0 40 0 0
abbrev sH:=d bJ bJ
abbrev Ht:=d sH sH
abbrev Hu:=d (a (g a2 (g eL sE)) sG) (j (b Hs Hs) Ht)
abbrev Hv:=F 1 Hu Hu
abbrev Hw:=F 2 Hv Hv
abbrev Hx:=b (A 4 Hw Hw) (b jM jM)
abbrev Hy:=c g0 aD
abbrev Hz:=l Hy b4
abbrev sI:=ml 4 6 1 15 0 0
abbrev eU:=ml 4 6 0 16 2 0
abbrev kV:=b sI eU
abbrev HA:=ml 6 10 0 30 5 0
abbrev sJ:=ml 6 14 0 42 0 3
abbrev sK:=ml 10 56 0 270 29 0
abbrev HB:=b sK (b sK sK)
abbrev HC:=e (i (e (i Hz Hz) (a gC gC)) (a (j kV (b (ml 6 10 0 30 0 3) HA)) (b sJ f4))) (b HB HB)
abbrev sL:=ml 20 56 0 540 29 0
abbrev HD:=b sL (b sL sL)
abbrev HF:=b HD HD
abbrev HG:=d (o HC HC) (b HF HF)
abbrev g8:=ml 3 7 0 12 3 0
abbrev sM:=b g8 g8
abbrev HH:=d jK sM
abbrev HI:=ml 17 28 0 255 13 0
abbrev sN:=ml 2 12 0 12 0 1
abbrev cZ:=ml 2 12 0 12 6 0
abbrev HJ:=c sN cZ
abbrev HK:=ml 6 7 0 24 3 0
abbrev HL:=a a5 (b HK HK)
abbrev HN:=b gX rD
abbrev kW:=f HN HN
abbrev HO:=b (f (Z 1 0 0 (U (V jB)) HJ) (d HL HL)) kW
abbrev HQ:=b kW kW
abbrev HR:=b (f HO HO) (f HQ HQ)
abbrev HS:=b (d (k (e bF gL) (i HH HH)) (b HI HI)) (c HR HR)
abbrev HT:=O 2 HS HS
abbrev HU:=F 4 HT HT
abbrev HV:=F 8 HU HU
abbrev HW:=A 32 (B 28 (B 45 Hr Hr) (F 12 (D 8 Hx Hx) (B 6 HG HG))) (B 16 HV HV)
abbrev HX:=D 150 HW HW
abbrev g9:=ml 3 7 0 7 0 2
abbrev sO:=b g9 g9
abbrev hA:=c g9 sO
abbrev kX:=l a3 hA
abbrev kY:=ml 3 11 0 11 0 2
abbrev eV:=c kY (b kY kY)
abbrev HY:=l kX eV
abbrev kZ:=ml 3 9 0 9 0 2
abbrev HZ:=g aG cF
abbrev bR:=g aG HZ
abbrev eW:=c kZ bR
abbrev sP:=D 1 (ml 3 4 0 4 0 2) qK
abbrev sQ:=c gV aY
abbrev k0:=T 0 sQ sQ
abbrev sR:=ml 3 6 0 6 0 2
abbrev H0:=c sR eI
abbrev H1:=a H0 H0
abbrev H2:=k sQ (T 1 sP sP)
abbrev k1:=ml 3 3 1 4 0 0
abbrev c0:=ml 3 3 0 6 0 1
abbrev k2:=b kZ kZ
abbrev cG:=c kZ k2
abbrev sS:=x c0 cG
abbrev dQ:=a a3 a3
abbrev hB:=a dQ dQ
abbrev H3:=l sS hB
abbrev H4:=c dL dL
abbrev H5:=a H4 eR
abbrev H6:=ml 2 22 0 22 11 0
abbrev sT:=ml 2 21 0 21 0 1
abbrev hC:=e sT H5
abbrev sU:=ml 3 21 0 42 7 0
abbrev eX:=c sU (b sU sU)
abbrev H7:=c hC eX
abbrev eY:=ml 5 5 0 15 0 2
abbrev sV:=X 6 0 0 (V c0) c0
abbrev eZ:=b eY (q (j (b gB gB) aA) (g cT sV))
abbrev dR:=q aY a3
abbrev sW:=p dR dR
abbrev H8:=j eZ sW
abbrev sX:=ml 7 7 0 42 0 1
abbrev H9:=ml 3 15 0 3 14 0
abbrev Ia:=ml 5 15 0 60 0 1
abbrev Ib:=a (X 42 0 0 (V sX) (b sX sX)) (e (b H9 H9) (b (ml 5 15 0 60 3 0) (b Ia Ia)))
abbrev sY:=b (ml 7 13 0 0 0 7) (ml 7 13 0 0 13 0)
abbrev sZ:=j a5 sY
abbrev Ic:=ml 4 22 0 44 0 2
abbrev k3:=d aX (b Ic Ic)
abbrev s0:=j aA pE
abbrev Ie:=ml 4 46 0 92 0 2
abbrev If:=d s0 (b Ie Ie)
abbrev Ig:=ml 2 4 0 6 1 0
abbrev cH:=p eM (c Ig Ig)
abbrev s1:=a aZ aZ
abbrev aL:=j aA s1
abbrev Ih:=ml 4 38 0 114 0 1
abbrev Ii:=g aP eN
abbrev Ij:=ml 2 4 0 8 0 0
abbrev Ik:=g (c Ij Ij) bI
abbrev Il:=j Ii (f Ik Ik)
abbrev Im:=i Il Il
abbrev Io:=C 4 (a (a sZ k3) If) (A 4 (j (f b5 (g bO cH)) (d aL (b Ih Ih))) (k Im Im))
abbrev bS:=b (ml 3 19 0 0 0 3) (ml 3 19 0 0 19 0)
abbrev Ip:=a aH dO
abbrev s2:=a bS (a Ip Ip)
abbrev Iq:=u aG pV
abbrev e0:=b (ml 3 15 0 0 0 3) (ml 3 15 0 0 15 0)
abbrev Ir:=h s2 (a (a (H 3 aA Iq) gN) (a cF e0))
abbrev k4:=b (ml 3 4 0 0 0 3) (ml 3 4 0 0 4 0)
abbrev s3:=a pN cS
abbrev s4:=b (ml 3 22 0 0 0 3) (ml 3 22 0 0 22 0)
abbrev s5:=c s4 s4
abbrev Is:=ml 7 87 0 261 0 4
abbrev It:=b Is Is
abbrev Iu:=ml 2 42 0 0 42 0
abbrev Iv:=e Iu (e Iu f8)
abbrev Iw:=ml 2 12 0 24 0 0
abbrev Ix:=c Iw Iw
abbrev Iy:=ml 2 24 0 48 0 0
abbrev Iz:=c Iy Iy
abbrev IA:=a jL dO
abbrev IB:=ml 7 87 0 348 0 3
abbrev IC:=b IB IB
abbrev ID:=D 12 (B 8 (d (E 9 (ml 3 87 0 51 70 0) (w (Y 21 0 4 (a HY (l eV eV)) (U (i (T 3 eW (r (ml 3 12 0 12 0 2) rN)) (a (a sP k0) H1)))) (e (i (k H2 H2) (a (g k1 eW) (a k0 k0))) (a H3 H3)))) (a (e (e (ml 2 43 0 43 0 1) (a H5 (c H6 H6))) (a H7 (a H8 H8))) (a Ib Ib))) (B 4 Io Io)) (D 6 (c (n Ir (n (ml 3 87 0 39 74 0) (h (c s2 s2) (a (a (h (c k4 k4) q0) (c s3 s3)) s5)))) (b It It)) (c (n Ir (o (ml 5 87 0 285 30 0) (h Iv (n (a (a bJ Ix) Iz) (h aX (a IA bA)))))) (b IC IC)))
abbrev IE:=D 29 ID ID
abbrev e1:=ml 21 56 0 588 28 0
abbrev s6:=c eX eX
abbrev hD:=ml 3 21 0 21 0 2
abbrev k5:=d s6 s6
abbrev IF:=e hC k5
abbrev hE:=G 5 aE (G 5 aE DS)
abbrev IG:=y (ml 7 10 0 10 0 6) (E 5 dL (E 5 j6 hE))
abbrev IH:=H 5 b7 p4
abbrev s7:=n dE bB
abbrev II:=n dE s7
abbrev s8:=S 3 aR II
abbrev k6:=u dE s8
abbrev IJ:=B 21 e1 (B 21 e1 (B 21 e1 (B 21 e1 (B 21 e1 (A 21 (f (e hC (e eX s6)) (d (c hC hC) (e hD k5))) (F 21 IF (F 11 (F 5 IG IG) (B 11 (ml 11 14 0 22 12 0) (C 6 (a IH (b (ml 5 7 0 0 0 5) (ml 5 7 0 0 7 0))) (h k6 k6))))))))))
abbrev IK:=e aS eR
abbrev k7:=e aS IK
abbrev IL:=ml 2 11 0 6 8 0
abbrev s9:=k k7 (E 2 IL (D 2 IL (T 2 bP FC)))
abbrev IM:=ml 11 14 0 112 0 3
abbrev IN:=b (f (C 4 (v (T 1 j7 (c (ml 2 12 1 11 0 0) cZ)) s9) (v s9 s9)) (f (j eR (f rS rS)) (b IM IM))) C1
abbrev hF:=ml 3 7 0 9 4 0
abbrev IP:=q FR (e hF (e hF (e hF (c hF cF))))
abbrev IQ:=F 1 IP IP
abbrev c1:=ml 7 7 0 28 0 3
abbrev tA:=b c1 c1
abbrev tB:=b c1 tA
abbrev IR:=a tB tB
abbrev IT:=d IR IR
abbrev k8:=B 4 IN (B 4 pF (d (k IQ IQ) (f IT IT)))
abbrev IU:=F 11 k8 k8
abbrev e2:=ml 14 87 0 609 0 7
abbrev tC:=b e2 e2
abbrev IV:=b tC tC
abbrev tD:=b IV IV
abbrev IW:=d tD tD
abbrev IX:=b e2 tC
abbrev IY:=b e2 (b IX IX)
abbrev IZ:=e e2 (c IY IY)
abbrev I0:=c IZ IZ
abbrev k9:=B 4 IN (F 2 kD kD)
abbrev I1:=F 11 k9 k9
abbrev I2:=b e2 tD
abbrev I3:=d I2 I2
abbrev I4:=D 87 (B 87 (C 58 IE IE) (b (F 44 (C 22 IJ (A 11 k8 k8)) (F 22 IU IU)) (d IW IW))) (B 87 (d I0 I0) (b (F 44 (C 22 (B 21 e1 IJ) (A 11 k9 k9)) (F 22 I1 I1)) (d I3 I3)))
abbrev tE:=ml 14 31 0 217 0 7
abbrev tF:=b tE tE
abbrev I5:=b gT gT
abbrev I6:=g kA (f kB kB)
abbrev tG:=w (b tE (b tF tF)) (a (f (e FG (c cD (b kA kA))) (c I5 I5)) I6)
abbrev I7:=a (a (f (d (o (ml 3 14 0 9 11 0) j0) kP) (d kP kP)) kO) (a kO kO)
abbrev tH:=B 6 tG (o I7 I7)
abbrev tI:=D 11 tH tH
abbrev tJ:=C 22 tI tI
abbrev lA:=ml 7 15 0 63 6 0
abbrev hG:=ml 7 9 0 21 6 0
abbrev I8:=g eC Df
abbrev I9:=c I8 I8
abbrev hH:=ml 6 14 0 0 14 0
abbrev tK:=ml 6 14 0 0 0 6
abbrev hI:=e aI gO
abbrev Ja:=b hH (b tK hI)
abbrev Jb:=ml 9 15 0 15 0 8
abbrev bT:=a a9 Gw
abbrev lB:=e aB bT
abbrev Jc:=e aB (e aB (e aB lB))
abbrev tL:=e aB (e aB Jc)
abbrev Jd:=b Jb (e aB tL)
abbrev Je:=p dJ dJ
abbrev tM:=ml 7 9 0 36 0 3
abbrev tN:=b tM tM
abbrev e3:=q aD a5
abbrev tO:=g aD (a e3 e3)
abbrev Jf:=ml 3 14 0 15 9 0
abbrev Jg:=b j9 j9
abbrev c2:=ml 3 10 0 15 5 0
abbrev hJ:=ml 4 10 0 10 0 3
abbrev Jh:=e Jf (e Jf (j (c Jg Jg) (e c2 (b hJ (d gS gS)))))
abbrev lC:=ml 9 14 0 63 7 0
abbrev Ji:=b lC (b lC lC)
abbrev tP:=b (d (j (q (n dK gR) (Z 8 0 0 (V (U Je)) (U (V (U Je))))) (b tN tN)) (b tO tO)) (q (b Jh Jh) (b lC (b Ji Ji)))
abbrev e4:=ml 7 9 0 27 0 4
abbrev e5:=ml 2 9 0 6 6 0
abbrev tQ:=H 3 k4 rE
abbrev Jj:=ml 7 12 0 48 0 3
abbrev Jk:=b Jj Jj
abbrev Jl:=ml 4 18 0 36 0 2
abbrev Jm:=b Jl Jl
abbrev tR:=d aZ Jm
abbrev Jn:=j cV tR
abbrev Jo:=c kL kL
abbrev tS:=ml 2 18 0 0 18 0
abbrev hK:=e (ml 2 18 0 0 0 2) aZ
abbrev Jp:=ml 9 18 0 90 0 4
abbrev Jq:=d (e tS hK) (b Jp Jp)
abbrev Jr:=a (d (a (o e4 (o e4 (n e5 (n e5 (n e5 tQ))))) (b Jk Jk)) (b Jn Jn)) (j (a Jo Jo) (b Jq Jq))
abbrev Js:=o Jr Jr
abbrev Jt:=b rK (b k3 k3)
abbrev Ju:=b rL rL
abbrev Jv:=b kF (b Ju Ju)
abbrev lD:=c eL eL
abbrev lE:=x bE lD
abbrev Jw:=c lE lE
abbrev Jx:=F 2 (g eA qZ) (f (i j1 j1) (f Jw Jw))
abbrev Jy:=q bG jG
abbrev Jz:=e f4 (f Jy Jy)
abbrev JA:=O 1 dC dC
abbrev JB:=b tK Ja
abbrev JC:=c eE eE
abbrev JD:=c JC JC
abbrev JE:=F 7 (c (v Jt Jt) (f Jv Jv)) (O 3 (b (b (F 2 Jx Jx) (g aI kW)) (f Jz Jz)) (o I6 (g (a (n cW (G 2 dC JA)) FK) (e JB (c JD JD)))))
abbrev e6:=u aG bB
abbrev lF:=f a5 a5
abbrev dS:=ml 7 15 0 45 0 4
abbrev tT:=b dS dS
abbrev tU:=b dS tT
abbrev lG:=d bT bT
abbrev c3:=d bT lG
abbrev JF:=e aB c3
abbrev tV:=b dS (b dS (b dS (b dS JF)))
abbrev JG:=ml 11 15 0 15 0 10
abbrev c4:=ml 5 15 0 45 0 2
abbrev lH:=ml 3 15 0 30 5 0
abbrev JH:=f (c (b (j e6 lF) tU) tV) (b JG (b JG (e (b c4 (b c4 c4)) (e c4 (e c4 (e c4 (c c4 (b c4 (c lB (c lH (b lH lH)))))))))))
abbrev hL:=f aY aY
abbrev bK:=ml 3 9 0 18 0 1
abbrev hM:=ml 3 9 0 18 3 0
abbrev JI:=a hL (b bK hM)
abbrev JJ:=f bH bH
abbrev JK:=a qF JJ
abbrev tW:=g aP eI
abbrev tX:=i tW tW
abbrev JL:=b (ml 7 9 0 28 5 0) (g aD dI)
abbrev JM:=b tT tT
abbrev JN:=c JM JM
abbrev tY:=O 2 (b (b (m (d JI JI) (n r0 JK)) (d tU tU)) (d tV tV)) (b (f (e tX (c jN jN)) (f JL JL)) (c JN JN))
abbrev lI:=ml 2 14 1 13 0 0
abbrev JO:=D 1 lI lI
abbrev JP:=ml 4 14 0 28 7 0
abbrev JQ:=d (E 2 bF JO) (b JP JP)
abbrev JR:=ml 14 14 0 98 0 7
abbrev JS:=b JR JR
abbrev JT:=g f1 FQ
abbrev JU:=S 1 (x bE bZ) (p dC (g gB aA))
abbrev tZ:=ml 6 6 0 18 0 3
abbrev JV:=b tZ tZ
abbrev lJ:=ml 2 6 0 0 6 0
abbrev JW:=ml 8 8 0 32 0 4
abbrev t0:=ml 3 5 0 15 0 0
abbrev hN:=x eC (c t0 (b t0 t0))
abbrev JX:=p hN hN
abbrev t1:=ml 4 4 0 12 0 1
abbrev dT:=ml 4 4 0 4 0 3
abbrev JY:=b dT dT
abbrev t2:=c JY JY
abbrev hO:=x t1 t2
abbrev JZ:=j (X 30 0 0 (V (ml 6 6 0 30 0 1)) JX) (e (ml 4 8 0 24 2 0) (p hO hO))
abbrev lK:=g aD cA
abbrev J0:=e bF (f lK lK)
abbrev e7:=c aS aS
abbrev J1:=ml 7 10 0 40 0 3
abbrev J2:=b J1 J1
abbrev J3:=d (a dM e7) (f cA J2)
abbrev J4:=e C2 (e (ml 2 22 0 0 0 2) aX)
abbrev J5:=d J4 C4
abbrev J6:=e (g g4 (c cX cX)) Et
abbrev J7:=k (b J5 J5) (F 1 J6 J6)
abbrev J8:=D 4 (o (a (j (B 2 JQ JQ) (b JS JS)) (b JT JT)) (k (f (f (g JU (b JV JV)) (b (f (Z 1 0 0 (U (V jB)) eA) (g lJ a5)) (b JW JW))) (d JZ JZ)) (B 2 (f J0 J0) (F 1 J3 J3)))) (B 2 J7 J7)
abbrev t3:=a dI dI
abbrev J9:=a t3 t3
abbrev Ka:=g aD J9
abbrev Kb:=ml 14 54 0 378 0 7
abbrev Kc:=a (d Ka Ka) (b Kb Kb)
abbrev Kd:=ml 10 14 0 70 7 0
abbrev t4:=b Kd Kd
abbrev Ke:=ml 6 7 0 12 5 0
abbrev Kf:=u aR (F 3 hL bB)
abbrev Kg:=f (o Ke (o Ke Kf)) gD
abbrev Kh:=F 6 (b t4 t4) (F 3 Kg Kg)
abbrev Ki:=g aD lF
abbrev Kj:=j (f Ki Ki) tF
abbrev Kk:=A 12 (b Kc Kc) (a (s Kh Kh) (b Kj Kj))
abbrev Kl:=B 12 Kk Kk
abbrev Km:=ml 4 14 0 24 8 0
abbrev t5:=b (a JU (e cR jY)) (b Km Km)
abbrev lL:=b (ml 6 12 0 0 12 0) (ml 6 12 0 0 0 6)
abbrev t6:=j g1 lL
abbrev Kn:=f rR rR
abbrev Ko:=ml 7 22 0 88 0 3
abbrev Kp:=b Ko Ko
abbrev Kq:=b Kp Kp
abbrev Kr:=x dT (b bH bH)
abbrev Ks:=g (B 1 (ml 4 7 0 12 4 0) (H 1 b3 (E 1 bO g4))) (f Kr Kr)
abbrev Kt:=F 2 Kn (F 1 Ks Ks)
abbrev Ku:=A 4 (a (f (e t5 (b t6 t6)) Kn) (d Kq Kq)) (k Kt Kt)
abbrev Kv:=y Ku Ku
abbrev Kw:=b rI rI
abbrev Kx:=p Kw Kw
abbrev Ky:=a Kx Kx
abbrev hP:=ml 4 6 0 6 0 3
abbrev t7:=o hP g6
abbrev c5:=c aF aF
abbrev t8:=ml 9 16 0 81 7 0
abbrev Kz:=c sM sM
abbrev lM:=f Kz Kz
abbrev KA:=a lM lM
abbrev KB:=o (d Ky Ky) (b (d (n (ml 3 16 0 21 9 0) (a t7 c5)) (b t8 (b t8 t8))) (d KA KA))
abbrev e8:=ml 7 7 0 21 0 4
abbrev t9:=b e8 (b e8 e8)
abbrev KC:=X 21 0 0 (V e8) t9
abbrev KD:=p KC KC
abbrev KE:=c (C 1 t5 t5) (p KD KD)
abbrev uA:=e aR dO
abbrev KF:=f bJ Ht
abbrev KG:=ml 14 16 0 96 0 8
abbrev uB:=b tA tA
abbrev KH:=p uB uB
abbrev KI:=a KH KH
abbrev KJ:=b (b (d (a (g dC uA) (e cR eO)) (f J2 KF)) (b KG KG)) (c KI KI)
abbrev KK:=ml 7 8 0 24 0 4
abbrev KL:=b KK KK
abbrev KM:=b KL KL
abbrev KN:=c KM KM
abbrev KO:=c (e tX kC) (p KN KN)
abbrev KP:=O 1 (O 2 KO KO) KJ
abbrev KQ:=B 175 (A 88 (F 44 (C 22 (D 11 (y tG tG) tH) tI) tJ) (F 44 tJ tJ)) (C 89 (A 43 (A 22 (C 12 (s (O 3 (c (e lA (g hG (c (g eJ (f I9 I9)) (c hH (b hH Ja))))) (e (ml 7 15 0 30 0 5) (b Jb (b Jd Jd)))) tP) (O 3 tP tP)) (D 6 Js Js)) (F 11 JE JE)) (C 22 (A 10 (w (o JH JH) tY) (w tY tY)) (A 11 J8 J8))) (C 41 (D 24 Kl Kl) (A 21 (D 10 Kv Kv) (A 10 (w (O 3 KB KB) (O 1 (O 2 KE KE) KJ)) (w KP KP)))))
abbrev KR:=A 700 (A 290 I4 I4) (B 350 KQ KQ)
abbrev uC:=A 3688 (C 1479 (C 667 EM EM) (C 870 (D 348 (B 174 jD D1) (B 174 EN EN)) (D 435 (B 232 (B 116 jD p6) D2) EL))) (C 2560 (A 600 pjE (F 300 HX HX)) (C 1280 KR KR))
lemma puN:Aug 56 697 750 19503 0 0 0:=F 13002 uC (C 6501 uC uC)
abbrev dU:=a bA bA
abbrev uD:=a dU dU
abbrev e9:=j aA uD
abbrev KS:=a uD e9
abbrev bU:=j aA dU
abbrev fA:=a cV aI
abbrev KT:=a fA f5
abbrev uE:=h (a (a (a aX (a aF e0)) e9) KS) (a (a (a (a (h k4 gF) bA) bU) KT) KS)
abbrev uF:=c aX aX
abbrev uG:=e aX uF
abbrev c6:=e aF c5
abbrev KU:=e e9 (c e9 e9)
abbrev uH:=c aH aH
abbrev hQ:=e aH uH
abbrev KV:=a hQ hQ
abbrev uI:=a (h (a KV KV) (h (a gP gP) (j FF c6))) (a (a j5 hI) (a hI hI))
abbrev uJ:=s (h (a (a uG (a c6 (b (ml 6 15 0 15 0 5) Jc))) KU) uI) (h uI uI)
abbrev uK:=C 9 uJ uJ
abbrev lN:=E 18 uE uK
abbrev uL:=C 21 lN lN
abbrev KW:=C 42 (E 36 uE (C 18 uK uK)) uL
abbrev uM:=b (ml 3 16 0 0 0 3) (ml 3 16 0 0 16 0)
abbrev fB:=ml 2 55 0 55 0 1
abbrev bV:=a g1 a9
abbrev KX:=a bV pI
abbrev uN:=a KX (c o7 o7)
abbrev KY:=d (d (a (a e6 uM) (b (ml 3 32 0 0 0 3) (ml 3 32 0 0 32 0))) (b (ml 9 55 0 0 0 9) (ml 9 55 0 0 55 0))) (e fB (e fB (e fB (e fB (e fB (e fB (d uN (d uN uN))))))))
abbrev KZ:=m KY KY
abbrev K0:=d (a (a hE (b (ml 5 15 0 0 0 5) (ml 5 15 0 0 15 0))) (b (ml 5 30 0 0 0 5) (ml 5 30 0 0 30 0))) (b (ml 6 55 0 0 55 0) (ml 6 55 0 0 0 6))
abbrev K1:=E 6 g0 (m e6 e6)
abbrev uO:=G 7 aD K1
abbrev K2:=b (ml 7 26 0 0 0 7) (ml 7 26 0 0 26 0)
abbrev K3:=b (ml 7 49 0 0 0 7) (ml 7 49 0 0 49 0)
abbrev K4:=d (a (a (G 7 aD (G 7 aD uO)) sY) K2) K3
abbrev K5:=d (C 14 (b (ml 13 98 0 0 0 13) (ml 13 98 0 0 98 0)) (t K4 K4)) (b (ml 28 98 0 0 98 0) (ml 28 98 0 0 0 28))
abbrev K6:=F 14 K5 K5
abbrev aC:=ml 2 13 0 13 0 1
abbrev uP:=e aC bV
abbrev uQ:=d bV bV
abbrev uR:=d uQ uQ
abbrev K7:=a (a (j (e aC (d uP uP)) (g aC (g aC (q aC (e aC (e aC (d bV uR))))))) (b (ml 13 25 0 0 0 13) (ml 13 25 0 0 25 0))) (b (ml 13 51 0 0 0 13) (ml 13 51 0 0 51 0))
abbrev K8:=a a4 cS
abbrev K9:=b (ml 3 25 0 0 0 3) (ml 3 25 0 0 25 0)
abbrev La:=a (a (u aG K8) cX) K9
abbrev Lb:=b (ml 4 12 0 0 12 0) (ml 4 12 0 0 0 4)
abbrev Lc:=c b1 dE
abbrev Ld:=l Lc b4
abbrev Le:=k (b (ml 4 24 0 0 24 0) (ml 4 24 0 0 0 4)) (k Lb (D 1 Ld Ld))
abbrev Lf:=ml 7 9 0 0 9 0
abbrev lO:=b (ml 7 9 0 0 0 7) Lf
abbrev Lg:=d aI pO
abbrev Lh:=j a9 lO
abbrev Li:=e bF (f Lh Lh)
abbrev Lj:=f Li Li
abbrev Lk:=ml 2 11 1 10 0 0
abbrev Ll:=D 1 Lk Lk
abbrev uS:=e aC uP
abbrev Lm:=e aC (e aC uS)
abbrev uT:=d bV uQ
abbrev uU:=e aC (e aC uT)
abbrev Ln:=h (F 4 (f Lj Lj) (d (d (a (v Ll Ll) (b (ml 4 17 0 0 17 0) (ml 4 17 0 0 0 4))) DU) (b (ml 16 28 0 0 28 0) (ml 16 28 0 0 0 16)))) (m (a (j Lm (g aC (g aC (q aC (e aC (e aC (e aC (e aC uU)))))))) (b (ml 13 28 0 0 0 13) (ml 13 28 0 0 28 0))) (a (f (d (j eG Lb) tL) (e aB (e aB (e aB (e aB (e aB JF)))))) (b (ml 15 25 0 0 0 15) (ml 15 25 0 0 25 0))))
abbrev lP:=l b4 b4
abbrev uV:=ml 2 26 0 26 0 1
abbrev lQ:=a (a cB lP) (c uV uV)
abbrev uW:=d lQ lQ
abbrev Lo:=d (h (b (ml 6 24 0 0 24 0) (ml 6 24 0 0 0 6)) (h lL (a (d bB dO) qC))) (d uW uW)
abbrev uX:=A 55 (F 28 (C 15 (s KZ KZ) (C 10 (d (d (a (a (a hE DT) (b (ml 5 29 0 0 0 5) (ml 5 29 0 0 29 0))) (b (ml 5 57 0 0 0 5) (ml 5 57 0 0 57 0))) (e (ml 2 110 0 110 55 0) (b (ml 6 110 0 0 110 0) (ml 6 110 0 0 0 6)))) (b (ml 12 110 0 0 110 0) (ml 12 110 0 0 0 12))) (d (w K0 K0) (b (ml 14 110 0 0 110 0) (ml 14 110 0 0 0 14))))) K6) (F 27 K6 (F 13 (z (z K7 (d (C 4 (a La (a (a aH eE) (b (ml 3 29 0 0 0 3) (ml 3 29 0 0 29 0)))) (k Le Le)) (a (a (a lO Lg) K2) K3))) Ln) (z (C 6 K7 (h Lo Lo)) Ln)))
abbrev Lp:=B 220 (C 84 KW (C 42 uL uL)) (B 110 uX uX)
abbrev uY:=ml 7 391 0 1274 209 0
abbrev Lq:=ml 2 97 0 97 0 1
abbrev Lr:=ml 2 24 0 24 0 1
abbrev cI:=c Lr Lr
abbrev cJ:=c sN sN
abbrev lR:=ml 2 49 0 49 0 1
abbrev lS:=c lR lR
abbrev aM:=c j6 j6
abbrev uZ:=c aC aC
abbrev Ls:=ml 2 98 0 98 0 1
abbrev Lt:=a (a (T 1 cI (l (l dG aM) uZ)) lS) (c Ls Ls)
abbrev lT:=i (i (c Lq Lq) (a (T 1 cI (T 1 cJ (l dG e7))) lS)) Lt
abbrev u0:=C 4 uE (D 2 lT lT)
abbrev Lu:=B 7 uY (B 7 uY (B 7 uY u0))
abbrev Lv:=z u0 u0
abbrev Lw:=B 14 Lv Lv
abbrev u1:=ml 7 97 0 245 62 0
abbrev u2:=ml 7 98 0 343 49 0
abbrev u3:=b u2 (b u2 u2)
abbrev Lx:=b (ml 3 13 0 0 0 3) (ml 3 13 0 0 13 0)
abbrev hR:=a aH Lx
abbrev Ly:=a hR sB
abbrev u4:=ml 6 50 0 0 50 0
abbrev u5:=ml 6 50 0 0 0 6
abbrev u6:=d eN eN
abbrev Lz:=a s8 u6
abbrev LA:=b (ml 6 25 0 0 25 0) (ml 6 25 0 0 0 6)
abbrev LB:=a b5 uM
abbrev u7:=a (a (a Lz lL) LA) (a (d LB LB) (b (ml 6 28 0 0 28 0) (ml 6 28 0 0 0 6)))
abbrev LC:=h (a (d Ly Ly) (b u4 u5)) u7
abbrev LD:=b (ml 3 49 0 0 0 3) (ml 3 49 0 0 49 0)
abbrev LF:=h LC (d (a (a La LD) (a (a (a aH cX) (b (ml 3 27 0 0 0 3) (ml 3 27 0 0 27 0))) (b (ml 3 53 0 0 0 3) (ml 3 53 0 0 53 0)))) (a (a (a (a cY aI) (b (ml 3 26 0 0 0 3) (ml 3 26 0 0 26 0))) LD) (b (ml 3 98 0 0 0 3) (ml 3 98 0 0 98 0))))
abbrev LG:=D 15 LF (B 9 LF uJ)
abbrev LH:=E 42 (a (a (b u1 (b u1 u1)) u3) (a u3 u3)) (D 21 LG LG)
abbrev LI:=ml 2 48 0 48 0 1
abbrev LJ:=c LI LI
abbrev LK:=l b0 aM
abbrev LL:=a LK LK
abbrev u8:=l bZ cB
abbrev u9:=l u8 cJ
abbrev LM:=ml 2 51 0 51 0 1
abbrev LN:=ml 2 47 0 47 0 1
abbrev c7:=l bP bP
abbrev LO:=ml 2 25 0 25 0 1
abbrev LP:=G 2 bE (i dM dM)
abbrev LQ:=v (a (a LJ (a cI LL)) (a (a u9 cI) (c LM LM))) (k (a (c LN LN) (a (a c7 r1) (c LO LO))) (k lS (k cI (T 2 cJ (T 2 b2 LP)))))
abbrev LR:=d lQ uW
abbrev lU:=t (C 4 LC (v LQ LQ)) (z (a (b (ml 6 98 0 0 98 0) (ml 6 98 0 0 0 6)) (a LR LR)) (C 6 Lt (h u7 u7)))
abbrev LS:=B 35 lU (B 21 lU lN)
abbrev LU:=C 49 LS LS
abbrev LV:=C 196 (E 84 (B 56 (z Lu Lu) (B 28 Lw Lw)) (B 42 LH LH)) (B 98 LU LU)
abbrev vA:=C 700 (B 385 Lp Lp) (C 350 LV LV)
abbrev LW:=ml 222 391 0 5553 366 0
abbrev LX:=ml 2 54 0 0 0 2
abbrev LY:=e LX (j aA (a bU bU))
abbrev LZ:=ml 15 54 0 0 0 15
abbrev L0:=ml 27 54 0 108 0 25
abbrev L1:=ml 50 54 0 216 0 46
abbrev L2:=ml 54 98 0 0 98 0
abbrev L3:=ml 54 196 0 378 189 0
abbrev L4:=ml 2 96 0 186 3 0
abbrev L5:=ml 2 51 0 102 0 0
abbrev lV:=a (c L4 L4) (a (a (a (a g1 cW) Ix) Iz) (c L5 L5))
abbrev L6:=d lV (d lV lV)
abbrev L7:=ml 14 196 0 98 189 0
abbrev L8:=B 21 (a (d lV (d L6 L6)) (b L7 L7)) lN
abbrev vB:=C 21 L8 L8
abbrev L9:=C 42 vB vB
abbrev Ma:=ml 3 195 0 507 26 0
abbrev Mb:=ml 5 195 0 285 138 0
abbrev Mc:=c bO eM
abbrev Md:=a sV Mc
abbrev Me:=b (ml 3 15 0 30 0 1) lH
abbrev bW:=ml 3 27 0 54 0 1
abbrev hS:=ml 3 27 0 54 9 0
abbrev Mf:=a (b (ml 3 24 0 48 0 1) (ml 3 24 0 48 8 0)) (a (a sV b6) Me)
abbrev vC:=ml 3 195 0 375 70 0
abbrev a0:=ml 3 5 0 9 2 0
abbrev Mg:=b g7 a0
abbrev dV:=e lJ aH
abbrev dW:=e lJ dV
abbrev vD:=ml 2 10 0 0 10 0
abbrev fC:=e vD aF
abbrev Mh:=e vD fC
abbrev Mi:=a Mh Mh
abbrev vE:=ml 5 49 0 170 15 0
abbrev Mj:=b vE vE
abbrev Mk:=ml 2 24 0 24 12 0
abbrev Ml:=e lR (a (c Mk Mk) (a (c cZ cZ) bV))
abbrev vF:=ml 7 49 0 98 35 0
abbrev Mm:=a (e (a (j Mg dW) (a Mi Mi)) (c vE (b Mj Mj))) (b (e lR (d Ml Ml)) (b vF (b vF vF)))
abbrev Mn:=k (e (e (i (a (a u9 u9) lQ) (a (i cI (T 1 cJ (c (ml 2 13 1 12 0 0) aC))) (a LL (l (x bE aM) gE)))) (b Ma Ma)) (b (b Mb Mb) (e (a (a (b (ml 3 48 0 96 0 1) (ml 3 48 0 96 16 0)) (a (a Md Me) (b bW hS))) (a Mf Mf)) (c vC (b vC vC))))) (i Mm Mm)
abbrev Mo:=m Mn Mn
abbrev Mp:=ml 12 391 0 2508 182 0
abbrev Mq:=v lT lT
abbrev Mr:=C 4 Mq Mq
abbrev vG:=C 14 lU lU
abbrev Ms:=C 100 uX (C 56 (C 28 (C 16 (b Mp Mp) (C 8 Mr Mr)) vG) (C 28 vG vG))
abbrev Mt:=B 210 Ms Ms
abbrev cK:=ml 57 195 0 6045 0 26
abbrev fD:=h (a (a (a cF uM) dU) e9) (a (h dU (h cX (a a4 aF))) KT)
abbrev Mu:=l Lc b2
abbrev vH:=i (i LJ (T 1 cI (l Mu uZ))) (a (T 1 cI (a Mu uZ)) lS)
abbrev Mv:=C 4 fD (D 2 vH vH)
abbrev Mw:=ml 2 97 0 176 9 0
abbrev Mx:=ml 2 24 0 32 8 0
abbrev My:=ml 2 49 0 98 0 0
abbrev fE:=a (c Mw Mw) (a (a (c Mx Mx) (a gS GN)) (c My My))
abbrev Mz:=ml 4 48 0 96 0 2
abbrev MA:=ml 4 24 0 48 0 2
abbrev MB:=ml 4 6 0 12 0 2
abbrev vI:=ml 4 12 0 24 0 2
abbrev MC:=b vI vI
abbrev MD:=ml 4 25 0 50 0 2
abbrev ME:=a (a (a (q a2 dJ) E5) MC) (b MD MD)
abbrev MF:=n vH fD
abbrev lW:=C 26 (d (z (m fD fD) Mv) (e fE (e fE (e fE (e fE (e fE (b (ml 5 195 0 780 0 1) (ml 5 195 0 780 39 0)))))))) (C 13 (z (m fD (k (i (b Mz Mz) (i (b MA MA) (a (a (e b1 dO) (b MB MB)) (b (ml 4 13 0 0 13 0) (ml 4 13 0 0 0 4))))) (i ME ME))) Mv) (C 10 (n fE fD) (C 5 MF MF)))
abbrev MG:=B 39 cK lW
abbrev hT:=b cK cK
abbrev vJ:=b cK hT
abbrev MH:=B 39 lW lW
abbrev MI:=B 117 cK (B 78 lW MH)
abbrev MJ:=b cK (b vJ vJ)
abbrev vK:=b MJ MJ
abbrev MK:=b vK vK
abbrev hU:=ml 57 97 0 3007 0 26
abbrev ML:=b hU (b hU hU)
abbrev MM:=b ML ML
abbrev MN:=b hU (b MM MM)
abbrev lX:=ml 3 29 0 51 12 0
abbrev vL:=o (ml 3 29 0 9 26 0) (a j0 e0)
abbrev MO:=h (a r7 r7) (n lX (n lX (n lX (n lX vL))))
abbrev vM:=ml 22 57 0 572 31 0
abbrev MP:=b vM (b vM vM)
abbrev MQ:=d (o MO MO) (b MP MP)
abbrev MR:=B 6 MQ MQ
abbrev MS:=B 12 MR MR
abbrev hV:=ml 49 57 0 1519 26 0
abbrev MT:=b hV (b hV hV)
abbrev MU:=b MT MT
abbrev vN:=b hV (b MU MU)
abbrev MV:=c bQ aI
abbrev lY:=h (a MV MV) vL
abbrev vO:=ml 13 57 0 338 31 0
abbrev MW:=b vO (b vO vO)
abbrev MX:=e (r lY lY) (b MW MW)
abbrev vP:=B 6 MX MX
abbrev vQ:=D 12 vP vP
abbrev fF:=ml 13 57 0 403 26 0
abbrev a6:=ml 7 57 0 182 31 0
abbrev vR:=b a6 a6
abbrev vS:=b a6 vR
abbrev MY:=d lY vS
abbrev MZ:=e bQ r8
abbrev vT:=ml 6 29 0 72 17 0
abbrev hW:=ml 4 57 0 124 26 0
abbrev M0:=b gL gL
abbrev hX:=ml 4 6 0 18 0 1
abbrev M1:=b hX hX
abbrev M2:=e qT jY
abbrev M3:=ml 4 9 0 27 0 1
abbrev M4:=a (e b1 hL) (b M3 M3)
abbrev pmY:=B 13 fF (B 13 fF (D 7 (o MY MY) (E 7 (ml 7 57 0 217 26 0) (B 4 (h (a MZ MZ) (d vL (b vT (b vT vT)))) (E 4 hW (E 4 hW (E 4 hW (E 4 hW (E 4 hW (k (k M0 (k (c M1 M1) (B 1 M2 M2))) (k M0 (D 1 M4 M4))))))))))))
abbrev lZ:=C 25 vQ (D 13 vP (E 13 (b fF (b fF fF)) (D 13 fF pmY)))
abbrev M5:=B 49 vN lZ
abbrev M6:=D 49 (b hV (b vN vN)) M5
abbrev vU:=b hT hT
abbrev M7:=b cK vU
abbrev M8:=b M7 M7
abbrev M9:=b M8 M8
abbrev bX:=ml 27 57 0 702 31 0
abbrev vV:=b bX bX
abbrev aT:=ml 2 27 0 27 0 1
abbrev l0:=e aT KX
abbrev l1:=c hS (b hS hS)
abbrev vW:=c l1 l1
abbrev Na:=a gY cY
abbrev Nb:=q aD Fo
abbrev vX:=d b6 b6
abbrev Nc:=H 7 vX uO
abbrev Nd:=B 7 (ml 7 29 0 63 20 0) (a Nc tO)
abbrev Nf:=B 27 bX (B 27 bX (A 27 (f (e l0 (e l1 vW)) (d (c l0 l0) (e (ml 3 27 0 27 0 2) (d vW vW)))) (C 14 (B 13 (ml 13 29 0 117 20 0) (H 13 (d uT uT) (H 13 bV (z (m Na Na) (t Nb uO))))) (z Nd Nd))))
abbrev Ng:=B 27 bX Nf
abbrev hY:=B 27 bX Ng
abbrev vY:=B 7 a6 (a (a (H 7 a9 K1) t3) J9)
abbrev vZ:=B 7 a6 vY
abbrev v0:=B 7 a6 (B 7 a6 vZ)
abbrev fG:=D 7 a6 v0
abbrev v1:=E 7 a6 (E 7 a6 (E 7 a6 fG))
abbrev v2:=D 7 v1 v1
abbrev v3:=C 14 v2 v2
abbrev v4:=ml 57 111 0 2886 0 31
abbrev Nh:=b v4 v4
abbrev v5:=z v0 v0
abbrev v6:=C 14 v5 v5
abbrev v7:=B 111 (b v4 (b Nh Nh)) (F 56 (C 28 Ng v6) (C 28 v6 v6))
abbrev Ni:=B 222 (B 111 (F 56 (C 28 (B 27 (b bX vV) hY) v3) (C 28 v3 v3)) v7) (B 111 v7 v7)
abbrev v8:=z vY vY
abbrev Nj:=E 7 a6 v1
abbrev l2:=ml 23 57 0 713 26 0
abbrev Nk:=b l2 (b l2 l2)
abbrev Nl:=b l2 (b Nk Nk)
abbrev Nm:=d (D 14 (B 14 v8 v5) (D 7 Nj Nj)) (b Nl Nl)
abbrev Nn:=B 42 Nm Nm
abbrev No:=l pQ lD
abbrev Np:=E 2 Gl No
abbrev Nq:=E 4 (r hF gF) (D 2 Np Np)
abbrev Nr:=b e3 e3
abbrev Ns:=c (t (X 21 0 0 (V e8) e3) Nq) (a Nr Nr)
abbrev Nt:=D 7 Ns Ns
abbrev v9:=g aD Lg
abbrev l3:=ml 3 4 1 6 0 0
abbrev l4:=o g5 eG
abbrev wA:=G 6 l3 (F 3 l4 l4)
abbrev Nu:=ml 3 9 0 3 8 0
abbrev hZ:=ml 6 9 0 27 0 3
abbrev l5:=ml 6 6 0 24 0 2
abbrev Nv:=t (c gX (c hH JB)) (D 7 v9 (B 7 v9 (j (E 7 b6 wA) (e Nu (b hZ (j eN (b l5 l5)))))))
abbrev l6:=ml 11 57 0 341 26 0
abbrev Nw:=b l6 (b l6 l6)
abbrev Nx:=b l6 (b Nw Nw)
abbrev Ny:=d Nx Nx
abbrev Nz:=d (D 56 v2 (B 42 (z vZ vZ) (A 14 (A 14 Nt Nt) (D 7 Nv Nv)))) (b Ny Ny)
abbrev NA:=B 70 Nz Nz
abbrev cL:=ml 21 57 0 651 26 0
abbrev NB:=b cL cL
abbrev NC:=y (ml 5 11 0 5 10 0) (G 5 aE hE)
abbrev ND:=C 5 NC NC
abbrev NE:=B 21 (b NB NB) (B 21 cL (B 21 cL (B 21 cL (B 21 cL (B 21 cL (B 21 cL (B 21 cL (a (F 21 IF (E 21 eX (G 20 (ml 3 11 1 20 0 0) (F 10 ND ND)))) (j H7 (f k5 k5))))))))))
abbrev wB:=ml 10 28 0 110 17 0
abbrev NF:=b wB (b wB wB)
abbrev wC:=a pI bT
abbrev wD:=d wC (d wC wC)
abbrev NG:=b wD wD
abbrev l7:=ml 2 57 0 30 42 0
abbrev wE:=l (c lI f1) gE
abbrev NH:=d lP lP
abbrev h0:=b (ml 3 5 0 0 0 3) (ml 3 5 0 0 5 0)
abbrev NI:=a a4 h0
abbrev NJ:=E 6 l7 (E 6 l7 (E 6 l7 (E 6 l7 (h (v wE (C 1 wE wE)) (h (d lP NH) (h qC (d NI eO)))))))
abbrev NK:=B 6 NJ NJ
abbrev wF:=ml 11 57 0 286 31 0
abbrev wG:=d lY (b wF (b wF wF))
abbrev NL:=o wG wG
abbrev h1:=g aD (g aD e3)
abbrev NM:=F 6 (b hG (b hG (b hG (b hG h1)))) (D 6 (b hZ (b hZ hZ)) (q (O 3 gK gK) (b eP FB)))
abbrev NN:=Z 0 0 0 (U (V (U a3))) (V (U a3))
abbrev wH:=c (ml 2 6 0 2 5 0) (a cT cT)
abbrev NO:=c wH wH
abbrev NP:=q (n (ml 3 7 0 3 6 0) (u a0 (u a0 (S 3 a0 (n a0 FE))))) (p (f NN NN) (c NO NO))
abbrev NQ:=a (f FD bH) JJ
abbrev l8:=g aE DQ
abbrev NR:=ml 3 57 0 93 26 0
abbrev wI:=b (ml 6 15 0 0 15 0) (ml 6 15 0 0 0 6)
abbrev NS:=C 6 (b NR NR) (h (a Ei (b hH tK)) (a (a Kf Eh) wI))
abbrev NT:=B 6 NS NS
abbrev wJ:=b sJ sJ
abbrev NU:=ml 3 57 0 27 48 0
abbrev fH:=ml 5 5 0 5 0 4
abbrev NV:=g a0 (b fH q7)
abbrev wK:=g g7 NV
abbrev NW:=i wK wK
abbrev wL:=g a0 NV
abbrev l9:=ml 5 5 0 10 0 3
abbrev wM:=b l9 l9
abbrev NX:=b l9 wM
abbrev fI:=a NX NX
abbrev NY:=a (y fH p4) fI
abbrev NZ:=B 9 (E 6 (ml 2 57 0 18 48 0) (h (a (a k6 Fa) wJ) (h wJ JK))) (E 9 NU (E 9 NU (w (k NW NW) (w (a wL wL) NY))))
abbrev N0:=a hA hA
abbrev N1:=e tX N0
abbrev N2:=g a0 (f dR dR)
abbrev N3:=w (k N1 N1) (w (a N2 N2) NY)
abbrev N4:=E 18 (ml 5 57 0 45 48 0) (D 9 N3 N3)
abbrev N5:=F 141 (C 36 NE (D 12 (D 24 (a (b NF NF) (e wD (c NG NG))) (B 12 NK NK)) (B 6 NL NL))) (C 120 NE (D 69 (D 24 (A 15 (s NM NM) (A 9 (F 3 NP NP) (D 5 (B 2 NQ NQ) (D 5 (g aE (a l8 l8)) (w (b l8 l8) (G 5 cU (G 5 cU Ex))))))) (B 12 NT NT)) (B 66 wG (D 36 (D 15 NZ NZ) (D 18 N4 N4)))))
abbrev N6:=B 198 N5 N5
abbrev N7:=B 27 bX hY
abbrev N8:=B 27 (b bX (b vV vV)) (B 27 bX N7)
abbrev N9:=e jC (c jC jC)
abbrev Oa:=b (ml 3 30 0 0 0 3) (ml 3 30 0 0 30 0)
abbrev Ob:=c Oa Oa
abbrev mA:=ml 15 57 0 465 26 0
abbrev Oc:=b mA (b mA mA)
abbrev wN:=b mA (b Oc Oc)
abbrev Od:=d (c (a (a Hl (a rG rG)) (c N9 (c Ob Ob))) (b vS vS)) wN
abbrev Oe:=B 21 Od Od
abbrev Of:=E 84 (D 27 (B 27 Nf N7) N8) (D 42 Oe Oe)
abbrev wO:=D 7 fG fG
abbrev Og:=e (B 14 (B 14 v8 v8) wO) (b wN wN)
abbrev wP:=D 84 (D 27 (B 27 hY hY) N8) (B 42 Og Og)
abbrev wQ:=F 165 wP wP
abbrev Oh:=b a6 (b vR vR)
abbrev Oi:=c Oh Oh
abbrev Oj:=z fG fG
abbrev Ok:=B 55 (C 28 (d fG (d Oi Oi)) (C 14 Oj Oj)) (C 28 hY (C 14 wO wO))
abbrev Ol:=D 165 (B 90 Ok Ok) wP
abbrev Om:=B 330 wQ wQ
lemma puO:Aug 57 391 445 11131 0 0 0:=F 5578 (B 2613 (B 1470 vA vA) (B 1143 vA (B 840 (B 303 (b LW LW) (C 138 (C 84 (B 81 (a (a (f (d (d (e LX LY) (b LZ LZ)) (b L0 L0)) (b L1 L1)) (b L2 L2)) (b L3 L3)) KW) L9) (C 84 (C 42 (C 6 Mo Mo) vB) L9))) (B 420 Mt Mt)))) (F 4798 (F 195 (D 195 (b (B 234 (B 78 (B 39 MG MG) (B 78 vJ MH)) (B 117 MI MI)) MK) (A 98 (B 97 (b hU (b MN MN)) (F 49 (D 24 MS MS) M5)) (O 49 M6 M6))) (E 195 (b vU (b hT (b vU (b hT (b cK (b M9 M9)))))) (D 195 MK (B 195 (b cK vK) (A 98 (F 49 (C 24 vQ vQ) lZ) (F 49 lZ lZ)))))) (C 2670 (A 1240 (D 444 Ni Ni) (O 792 (O 280 (D 84 Nn Nn) (D 140 NA NA)) (B 396 N6 N6))) (A 1320 (O 690 (B 330 (F 165 Of Of) wQ) (O 345 Ol Ol)) (O 660 Om Om))))
abbrev h2:=a cA cA
abbrev wR:=d e6 cV
abbrev c8:=ml 2 19 0 19 0 1
abbrev aQ:=c c8 c8
abbrev c9:=l aQ aQ
abbrev wS:=ml 2 20 0 20 0 1
abbrev bY:=c wS wS
abbrev On:=a c9 (l (a cB c7) bY)
abbrev wT:=a (a aH cY) (b (ml 3 24 0 0 0 3) (ml 3 24 0 0 24 0))
abbrev mB:=a aL wT
abbrev aU:=a aL bN
abbrev Oo:=ml 4 78 0 156 0 2
abbrev Op:=b Oo Oo
abbrev Oq:=q aD vX
abbrev Os:=a (g aD (a Oq Oq)) (a lF lF)
abbrev Ot:=g aD (f jF jF)
abbrev Ou:=e bF (f h1 h1)
abbrev Ov:=k (d Os Os) (a (f (d JO pA) (f Ot Ot)) (f Ou Ou))
abbrev Ow:=A 4 (d (h (a (a (j a9 sC) h2) (a h2 h2)) (a (h tR (h h1 (f wR a5))) (a (a dI lO) k3))) (a (e On (e On mB)) (d aU Op))) (k Ov Ov)
abbrev wU:=t Ow Ow
abbrev Ox:=ml 4 6 0 20 1 0
abbrev Oy:=f (b (ml 3 6 0 12 0 1) (ml 3 6 0 12 2 0)) (b Ox Ox)
abbrev Oz:=x bE b2
abbrev OA:=c Oz Oz
abbrev h3:=x c0 a3
abbrev OB:=b t1 t1
abbrev OC:=g eM OB
abbrev h4:=c OC OC
abbrev OD:=B 7 (ml 7 14 0 56 6 0) (H 7 (p (f h3 h3) h4) (q wA (p (e a0 dR) (Z 4 0 0 (U (V (U dT))) (V t2)))))
abbrev wV:=ml 4 5 0 15 0 1
abbrev mC:=b wV wV
abbrev fJ:=b (d cF (g eM mC)) tB
abbrev fK:=c e8 (b t9 t9)
abbrev OE:=g fJ fK
abbrev OF:=ml 5 7 0 25 2 0
abbrev wW:=f (l bZ lD) (b OF OF)
abbrev OG:=b wW wW
abbrev mD:=ml 7 11 0 33 0 4
abbrev mE:=b mD (b mD mD)
abbrev OH:=a (p OG OG) (c mD (b mE mE))
abbrev OI:=c OH OH
abbrev mF:=ml 7 19 0 57 0 4
abbrev OJ:=b mF (b mF mF)
abbrev wX:=c mF (b OJ OJ)
abbrev OK:=b e4 (b e4 e4)
abbrev OL:=b c1 wW
abbrev OM:=a wX (a (c e4 (b OK OK)) (g OL (x c1 fK)))
abbrev ON:=c OM OM
abbrev OO:=a (a (f (D 7 (j Oy (f OA OA)) OD) (p OE OE)) OI) ON
abbrev OP:=E 7 bF (E 7 bF (E 7 bF (E 6 lI (h wR wR))))
abbrev wY:=d (b qX qX) aF
abbrev wZ:=a wY wY
abbrev w0:=ml 3 5 0 5 0 2
abbrev OQ:=b w0 w0
abbrev fL:=c w0 OQ
abbrev dX:=a fL fL
abbrev fM:=a (l fL fL) dX
abbrev w1:=c fM fM
abbrev OR:=e (ml 5 20 0 5 19 0) (b wZ w1)
abbrev OS:=a (t OI (b (f OP t4) (d OR OR))) ON
abbrev OT:=c wX wX
abbrev OU:=X 28 0 0 c1 (V (X 28 0 0 (V c1) OL))
abbrev mG:=b c1 uB
abbrev OV:=p mG mG
abbrev mH:=f fJ fJ
abbrev mI:=c mH mH
abbrev OW:=a (t OT (f (c OD (f OU OU)) (p OV OV))) (a OT (f mI mI))
abbrev OX:=t OS OW
abbrev w2:=A 28 (A 14 (t OO OS) OX) (A 14 (t OO OW) OX)
abbrev OY:=e dD gC
abbrev mJ:=f fK fK
abbrev OZ:=b (q dD (d OY OY)) (c mJ mJ)
abbrev w3:=b gV gV
abbrev w4:=Y 3 0 0 (U (V gV)) (U w3)
abbrev O0:=D 1 b9 g4
abbrev O1:=G 1 w4 O0
abbrev O2:=q dR eZ
abbrev O3:=g aE F3
abbrev O4:=ml 10 14 0 100 4 0
abbrev O5:=a mJ mJ
abbrev O6:=D 7 (a OZ OZ) (b (H 5 (e (i O1 O1) (f (f sW sW) (f O2 O2))) (y (ml 14 15 0 120 0 6) (f (a p5 O3) (b O4 O4)))) (c O5 O5))
abbrev bC:=ml 9 14 0 45 9 0
abbrev pnL:=e bC (e bC (c bC (b bC (b bC (b bC (b bC (b bC (b bC (b bC (g aK (g aK (g aK (g aK KF)))))))))))))
abbrev O7:=a mG mG
abbrev O8:=c O7 O7
abbrev O9:=ml 6 6 0 36 0 0
abbrev Pa:=j aH (b O9 O9)
abbrev Pb:=ml 8 14 0 56 7 0
abbrev w5:=ml 7 8 0 35 3 0
abbrev Pc:=p (b (F 7 (g (p eZ (b eY (b eY eY))) (b (ml 6 9 0 45 0 1) (b Pa Pa))) (B 7 Pb (B 7 Pb (f (G 7 g9 Nq) (b w5 (b w5 w5)))))) (f mH mH)) (p mI mI)
abbrev h5:=t (p (q bC (e bC pnL)) (c O8 O8)) Pc
abbrev Pd:=g fJ (a fK fK)
abbrev Pe:=c Pd Pd
abbrev w6:=t h5 (t (c Pe Pe) Pc)
abbrev w7:=C 14 w6 w6
abbrev Pf:=A 56 (A 28 (A 14 (F 7 O6 O6) (z h5 h5)) w7) (A 28 w7 w7)
abbrev Pg:=A 112 Pf Pf
abbrev Ph:=E 224 (B 56 wU w2) Pg
abbrev mK:=a (a (a aH gN) aJ) bN
abbrev Pj:=ml 2 9 1 8 0 0
abbrev Pk:=a (e Pj cB) aF
abbrev fN:=a bR bR
abbrev aV:=a fN fA
abbrev Pl:=a (a (e eF bP) bA) aX
abbrev Pm:=a Pl aV
abbrev Pn:=k (i mK (a (a Pk aJ) aV)) (i Pm Pm)
abbrev Po:=a s3 f5
abbrev fO:=a aV aV
abbrev Pp:=d Pn (a (a mK (a Po Po)) (a fO fO))
abbrev w8:=ml 6 38 0 0 0 6
abbrev w9:=c aL aL
abbrev dY:=b w8 (e aL w9)
abbrev xA:=b w8 dY
abbrev Pq:=b dW dW
abbrev mL:=ml 3 6 0 3 5 0
abbrev xB:=n mL (r mL (o mL bB))
abbrev Pr:=p h3 h3
abbrev xC:=c (d cW cW) Pr
abbrev mM:=ml 6 10 0 0 0 6
abbrev fP:=b mM c6
abbrev h6:=b mM fP
abbrev dZ:=a h6 h6
abbrev Ps:=p xB xC
abbrev Pt:=ml 6 6 0 0 0 6
abbrev xD:=b Pt hQ
abbrev Pu:=b Pt xD
abbrev Pv:=a Pu Pu
abbrev mN:=a Pv Pv
abbrev Pw:=ml 5 15 0 15 0 4
abbrev Px:=b Pw Pw
abbrev Py:=a (c (a cE kH) (b Px Px)) mN
abbrev h7:=ml 6 10 0 0 10 0
abbrev Pz:=b h7 mM
abbrev xE:=ml 6 20 0 0 20 0
abbrev PA:=b xE (ml 6 20 0 0 0 6)
abbrev mO:=b (ml 6 39 0 0 39 0) (ml 6 39 0 0 0 6)
abbrev PB:=a t6 LA
abbrev PC:=a PB PB
abbrev fQ:=a fP fP
abbrev PD:=c dV dV
abbrev mP:=g qY (f PD PD)
abbrev PE:=a mP mP
abbrev PF:=Z 1 0 0 (U (V jB)) eM
abbrev mQ:=b (q PF (b eU eU)) (e lJ cE)
abbrev mR:=b sR sR
abbrev PG:=c mR mR
abbrev mS:=c (d d9 pJ) (c PG PG)
abbrev PH:=ml 6 22 0 0 0 6
abbrev dA:=ml 6 9 0 9 0 5
abbrev PI:=e aK dN
abbrev mT:=e aK PI
abbrev xF:=b dA mT
abbrev PJ:=d kX kX
abbrev xG:=b mM (b h7 fP)
abbrev PK:=a xG xG
abbrev xH:=h (a (g mQ (a mS mS)) (b PH (b (ml 6 22 0 0 22 0) (b PH uG)))) (a (b (h xF (j gR (f uH uH))) (a PJ PJ)) PK)
abbrev mU:=x c0 h3
abbrev xI:=ml 3 13 0 13 0 2
abbrev PL:=l mU (c xI (b xI xI))
abbrev mV:=d dQ dQ
abbrev PM:=g mQ (b hQ mV)
abbrev PN:=a PM PM
abbrev dB:=e (ml 2 38 0 0 0 2) aL
abbrev mW:=c dB dB
abbrev cM:=ml 4 4 1 9 0 0
abbrev d0:=e Gt aW
abbrev PO:=p cH cH
abbrev mX:=e (ml 2 6 0 0 0 2) aH
abbrev mY:=a mX mX
abbrev d1:=c mY mY
abbrev PP:=d c7 c7
abbrev xJ:=b hJ PP
abbrev xK:=c hJ xJ
abbrev PQ:=i mW (a (a (g cM (Z 10 0 0 (V (U d0)) (U PO))) d1) (a xK xK))
abbrev PR:=ml 2 4 0 0 0 2
abbrev h8:=e PR aW
abbrev xL:=c h8 h8
abbrev h9:=g cH xL
abbrev PS:=d d9 d9
abbrev iA:=b hP PS
abbrev PT:=c hP iA
abbrev PU:=a PT PT
abbrev iB:=e (ml 2 10 0 0 0 2) aF
abbrev iC:=a iB iB
abbrev iD:=c iC iC
abbrev PV:=a (a (g cM h9) PU) iD
abbrev xM:=i PV PV
abbrev PW:=a (g eL jR) (b qU qU)
abbrev iE:=ml 4 5 0 5 0 3
abbrev xN:=c iE (b iE j3)
abbrev xO:=ml 4 10 0 20 0 2
abbrev xP:=b xO xO
abbrev PX:=ml 4 20 0 40 0 2
abbrev PY:=b PX PX
abbrev mZ:=l bZ b2
abbrev PZ:=a mZ mZ
abbrev P0:=c sT sT
abbrev P1:=a PZ P0
abbrev P2:=a P1 P1
abbrev P3:=c P2 P2
abbrev iF:=a h8 h8
abbrev xQ:=c iF iF
abbrev P4:=x d0 xQ
abbrev P5:=a P4 P4
abbrev P6:=a (a (g cM (g d0 PO)) PU) iD
abbrev P7:=ml 4 39 0 78 0 2
abbrev xR:=b P7 P7
abbrev P8:=ml 4 19 0 38 0 2
abbrev m0:=b P8 P8
abbrev P9:=c m0 m0
abbrev Qa:=j (e a2 pB) sG
abbrev Qb:=k (c xR xR) (k P9 (k (a xN xN) (B 1 Qa Qa)))
abbrev Qc:=a iF iF
abbrev xS:=c Qc Qc
abbrev Qd:=x d0 xS
abbrev Qe:=a mY mY
abbrev xT:=c Qe Qe
abbrev Qf:=ml 2 77 0 77 0 1
abbrev m1:=c Qf Qf
abbrev d2:=a c7 aM
abbrev aN:=ml 2 39 0 39 0 1
abbrev a1:=c aN aN
abbrev Qg:=a (T 0 aQ d2) a1
abbrev Qh:=a m1 Qg
abbrev Qi:=T 1 aQ (l (l (c eF aE) bP) aM)
abbrev Qj:=ml 2 78 0 78 0 1
abbrev cN:=c Qj Qj
abbrev Qk:=i Qh (a (a Qi a1) cN)
abbrev Ql:=D 1 Qk Qk
abbrev Qm:=A 9 (s (c (k PQ xM) (a (a (c PW PW) (a (a (a xN (c sE sE)) (c xP xP)) (c PY PY))) (c P3 P3))) (D 4 (k (a mW (a P5 P5)) (i P6 P6)) (k Qb Qb))) (D 4 (A 4 (a PQ (a (a Qd Qd) (a (a xL (c r6 (b r6 NH))) xT))) (k xM xM)) (D 2 Ql Ql))
abbrev Qn:=D 36 (E 21 (h Pp Pp) (A 12 (B 9 (ml 6 310 0 48 302 0) (h (h (h xA (a (h (p Pq Pq) (g xB (p xC xC))) dZ)) (h xA (a (a (u (c jE hN) Ps) h6) dZ))) (a (a (j (r dW xB) mN) (a mN mN)) (a Py Py)))) (s (o (a (a (a (a (j bB (f hL hL)) Pz) PA) mO) PC) (a (h dY (a (a (b (f II Dt) wY) fP) fQ)) (a dY (a PE PE)))) (h xH (a (a (b (a (u dK (S 3 aH g3)) c6) (d PL PL)) PK) (a PN PN)))))) (D 18 Qm Qm)
abbrev d3:=b (ml 3 77 0 0 0 3) (ml 3 77 0 0 77 0)
abbrev aO:=b (ml 3 39 0 0 0 3) (ml 3 39 0 0 39 0)
abbrev Qo:=a Pl aO
abbrev bD:=b (ml 3 78 0 0 0 3) (ml 3 78 0 0 78 0)
abbrev Qp:=a (a (a kQ aX) aO) bD
abbrev iG:=a (a gQ s1) aO
abbrev iH:=i (i (i d3 Qo) (a Qo bD)) (i Qp (a iG bD))
abbrev xU:=r iH iH
abbrev Qq:=C 6 xU xU
abbrev xV:=ml 7 23 0 69 0 4
abbrev Qr:=b xV (b xV xV)
abbrev Qs:=b eQ (b eQ eQ)
abbrev Qt:=f Qs Qs
abbrev Qu:=a Qt Qt
abbrev Qv:=F 1 dM dM
abbrev Qw:=ml 3 10 0 20 0 1
abbrev Qx:=e (a Qv (b Qw Qw)) (f lM lM)
abbrev Qy:=e eU h4
abbrev Qz:=ml 7 22 0 66 0 4
abbrev QA:=b Qz Qz
abbrev QB:=ml 7 44 0 132 0 4
abbrev QC:=b QB QB
abbrev QD:=a (a (e (ml 4 11 0 8 9 0) (g eU (f Qy Qy))) (b QA QA)) (b QC QC)
abbrev QE:=b (A 4 (a (f (o (ml 3 14 0 6 12 0) (a gY eO)) (f mE mE)) (d Qr Qr)) (A 4 (d Qu Qu) (F 2 Qx Qx))) (d QD QD)
abbrev QF:=t h5 h5
abbrev QG:=A 28 (A 14 (D 7 QE QE) QF) (A 14 QF w6)
abbrev QH:=C 623 (C 294 Ph Ph) (C 336 (E 224 Qn Pg) (C 217 (D 63 w2 Qn) (E 182 (B 21 wU (C 12 (E 6 iH xU) Qq)) (E 168 wU (E 112 w2 (A 56 QG QG))))))
abbrev QI:=b (ml 4 38 0 0 38 0) (ml 4 38 0 0 0 4)
abbrev m2:=b (ml 4 19 0 0 19 0) (ml 4 19 0 0 0 4)
abbrev m3:=l (l dG b4) aM
abbrev QJ:=k QI (k m2 (C 1 m3 m3))
abbrev xW:=ml 3 76 0 141 29 0
abbrev QK:=X 9 0 0 (ml 9 9 0 9 0 8) (V (q aK (e aK (e aK mT))))
abbrev QL:=a (e c2 (e c2 (e c2 c6))) F9
abbrev QM:=ml 9 19 0 0 19 0
abbrev QN:=ml 9 19 0 0 0 9
abbrev m4:=b QN QM
abbrev QO:=b QM m4
abbrev iI:=f j2 j2
abbrev QP:=f g6 iI
abbrev QQ:=a QP Pz
abbrev xX:=a aW e0
abbrev xY:=ml 3 19 0 38 0 1
abbrev xZ:=c xY (b xY xY)
abbrev m5:=a xZ xZ
abbrev x0:=ml 3 17 0 34 0 1
abbrev QR:=c x0 (b x0 x0)
abbrev x1:=c c2 aF
abbrev x2:=ml 3 5 0 10 0 1
abbrev QS:=c x2 (b x2 x2)
abbrev fR:=a QS QS
abbrev QT:=a x1 fR
abbrev x3:=ml 3 7 0 14 0 1
abbrev x4:=b x3 x3
abbrev QU:=x aY (c x3 x4)
abbrev QV:=a QU QU
abbrev cO:=ml 3 21 0 42 0 1
abbrev x5:=a QV (c cO (b cO cO))
abbrev QW:=a (a QR QT) x5
abbrev QX:=d QW QW
abbrev x6:=a bJ H4
abbrev QY:=ml 2 20 0 20 10 0
abbrev QZ:=e aN (e aN (e aN (e aN (a x6 (c QY QY)))))
abbrev m6:=e aN (e aN (e aN (e aN (e aN (e aN QZ)))))
abbrev Q0:=e aN (e aN m6)
abbrev Q1:=b (ml 38 39 0 117 0 35) (d Q0 (d m6 m6))
abbrev m7:=h HZ IA
abbrev Q2:=a b5 b5
abbrev x7:=a Q2 Q2
abbrev x8:=a m7 x7
abbrev m8:=ml 3 39 0 39 0 2
abbrev x9:=b m8 m8
abbrev m9:=c x8 x9
abbrev Q3:=ml 5 39 0 0 0 5
abbrev iJ:=b Q3 (ml 5 39 0 0 39 0)
abbrev d4:=b Q3 iJ
abbrev Q4:=d m9 d4
abbrev nA:=d d4 d4
abbrev iK:=d Q4 nA
abbrev Q5:=l (T 2 lD p3) aM
abbrev yA:=a Q5 bY
abbrev Q6:=B 7 (ml 7 77 0 21 74 0) (C 4 (a (a (a Iq cC) bS) aO) (A 4 QI (v yA yA)))
abbrev yB:=p w3 w3
abbrev Q7:=a fR (a yB (c g9 b6))
abbrev yC:=ml 3 39 0 78 0 1
abbrev nB:=c yC (b yC yC)
abbrev iL:=a (a QR Q7) nB
abbrev yD:=d iL iL
abbrev Q8:=ml 3 77 0 147 28 0
abbrev yE:=d iL yD
abbrev Q9:=e Q8 (d yE yE)
abbrev a7:=c m8 x9
abbrev nC:=a a7 a7
abbrev yF:=ml 3 19 0 19 0 2
abbrev bL:=c yF (b yF yF)
abbrev nD:=ml 6 19 0 19 0 5
abbrev yG:=e c8 x6
abbrev iM:=e c8 yG
abbrev Ra:=b nD (e c8 (e c8 iM))
abbrev Rb:=a d4 d4
abbrev Rc:=ml 19 39 0 0 0 19
abbrev Rd:=b Rc (b Rc (ml 19 39 0 0 39 0))
abbrev Re:=ml 9 39 0 0 0 9
abbrev Rf:=b Re (ml 9 39 0 0 39 0)
abbrev nE:=b Re Rf
abbrev Rg:=d Q4 nE
abbrev Rh:=e aN (e aN (e aN (e aN (e aN Q0))))
abbrev Ri:=e aN Rh
abbrev Rj:=F 6 Q1 (m iK (d (d (e x8 a7) d4) nA))
abbrev Rk:=F 12 (C 6 (d (d (C 9 nC (h (h (e (r (ml 3 19 0 21 12 0) (a (u aG kG) aF)) bL) (a (f g3 j4) (f j4 j4))) (h Ra (n (ml 3 20 0 18 14 0) (e (a (a a4 cV) aF) (a sS sS)))))) (d Rb Rb)) (a Rd Rd)) (d (h Rg Rg) (b (ml 20 78 0 78 0 19) (a Ri Ri)))) (F 6 Rj Rj)
abbrev yH:=j dN (b (ml 9 15 0 0 0 9) (ml 9 15 0 0 15 0))
abbrev Rl:=b (ml 9 19 0 9 18 0) yH
abbrev Rm:=ml 3 8 0 12 4 0
abbrev Rn:=g aE (g aE Fl)
abbrev Ro:=a (H 3 (d Rl Rl) (o (ml 19 21 0 42 0 17) (f (j (n e5 (F 3 eO (d NI (b Rm Rm)))) (e dL (f Rn Rn))) (j HJ (b (ml 12 17 0 0 17 0) (ml 12 17 0 0 0 12)))))) (b (ml 19 39 0 39 0 18) Rh)
abbrev Rp:=m Ro Ro
abbrev nF:=ml 12 39 0 39 0 11
abbrev yI:=ml 9 9 0 0 0 9
abbrev nG:=b yI (X 0 0 0 (V yI) yI)
abbrev yJ:=a (f nG nG) QL
abbrev yK:=a a4 cX
abbrev yL:=b (ml 3 23 0 0 0 3) (ml 3 23 0 0 23 0)
abbrev Rq:=ml 3 38 0 57 19 0
abbrev Rr:=b (ml 6 38 0 0 38 0) w8
abbrev Rs:=a kI kI
abbrev Rt:=ml 9 27 0 0 27 0
abbrev Ru:=b Rt (b (ml 9 27 0 0 0 9) Rt)
abbrev yM:=l a3 dQ
abbrev yN:=c hM (b hM hM)
abbrev nH:=e bK yN
abbrev Rv:=e bK (e bK nH)
abbrev Rw:=e bK Rv
abbrev Rx:=e bK Rw
abbrev yO:=ml 3 11 0 22 0 1
abbrev Ry:=c yO (b yO yO)
abbrev Rz:=d Ry Ry
abbrev yP:=ml 3 23 0 46 0 1
abbrev RA:=c yP (b yP yP)
abbrev RB:=d RA RA
abbrev poU:=A 54 (F 27 (F 14 (F 6 (m (d (B 4 (ml 8 76 0 32 72 0) (v QJ QJ)) (e xW (e xW (a (a (f QK QK) QL) (a QO QO))))) (d (n xW (a (o (ml 6 38 0 24 34 0) (a QQ (d xX xX))) (d m5 m5))) (d QX QX))) (F 6 Q1 (m iK iK))) (F 7 (d (d Q6 (d yD yD)) Q9) (z Q9 (z yE (E 7 Q8 (z iL Q6)))))) Rk) (F 27 Rk (F 15 (C 6 Rp Rp) (C 6 (h (m (d (e x8 d4) (b nF m6)) iK) (F 3 (d yJ yJ) (m yJ (o (ml 12 38 0 60 33 0) (d (d (a yK yL) (b Rq Rq)) Rr))))) (h (F 3 (j (e fN (d Rs Rs)) (d Ru Ru)) (m (a (f (d yM (b dA (g aR (f uA uA)))) (q bK Rx)) (e cO (e cO (e cO (e cO (e cO (e cO eX))))))) (a (f (e rN hB) (f Rz Rz)) (d RB RB)))) (d iK (d nA nA))))))
abbrev iN:=ml 4 19 0 19 0 3
abbrev yQ:=a (c iN (b iN iM)) P9
abbrev d5:=l cB cB
abbrev RC:=d d5 d5
abbrev RD:=d RC RC
abbrev RE:=g cR (b (ml 8 9 0 0 9 0) (ml 8 9 0 0 0 8))
abbrev RF:=a RD (a RE RE)
abbrev yR:=a (a jR (b (ml 4 11 0 0 11 0) (ml 4 11 0 0 0 4))) m0
abbrev iO:=ml 6 6 0 6 0 5
abbrev yS:=q d8 dJ
abbrev RG:=c d2 d2
abbrev yT:=c RG iC
abbrev RH:=b cM cH
abbrev RI:=a iC iC
abbrev yU:=c RI RI
abbrev yV:=ml 2 38 0 38 0 1
abbrev RJ:=ml 2 38 0 38 19 0
abbrev RK:=c yV RJ
abbrev nI:=a d0 d0
abbrev RL:=c u8 u8
abbrev RM:=j (e (g dC nI) (b (ml 5 10 0 5 9 0) (e c2 c5))) (e RL (d d1 d1))
abbrev RN:=ml 7 19 0 38 0 5
abbrev RO:=b RN (b RN (e c8 (d yG yG)))
abbrev RP:=Y 5 0 0 c7 (U j7)
abbrev yW:=b (ml 5 20 0 0 0 5) (ml 5 20 0 0 20 0)
abbrev RQ:=d dY dY
abbrev yX:=b cM d0
abbrev RR:=i yX yX
abbrev nJ:=k yX RR
abbrev yY:=q dV (x dT (c mC mC))
abbrev nK:=f mP mP
abbrev RS:=m (i (a RO RO) (a (b (a (d jK (g g2 (e aR (b (ml 4 6 0 0 6 0) (ml 4 6 0 0 0 4))))) (e cZ lL)) (j vX sY)) (e (a RP fC) (b yW yW)))) (h RQ (a (f (e nJ (f yY yY)) nK) (d fQ fQ)))
abbrev RT:=T 0 cG kX
abbrev yZ:=a RT RT
abbrev iP:=l cG cG
abbrev iQ:=a dX dX
abbrev y0:=a yM yM
abbrev nL:=a y0 HY
abbrev RU:=a dB dB
abbrev y1:=c hK hK
abbrev y2:=h (c RU RU) (h mW (h y1 (h xK (u cH (g (r g5 l4) (c mX mX))))))
abbrev RV:=a dY dY
abbrev RW:=b g5 g5
abbrev y3:=p RW RW
abbrev fS:=a y3 y3
abbrev RX:=h (d RV RV) (h RQ (a (f (e (j gK fS) (f xD xD)) nK) (f nK nK)))
abbrev y4:=c aZ aZ
abbrev y5:=e aZ (d y4 y4)
abbrev y6:=b (ml 10 18 0 0 0 10) y5
abbrev RY:=ml 4 7 0 21 0 1
abbrev RZ:=c fC fC
abbrev R0:=q (j qK (b RY RY)) (d RZ RZ)
abbrev R1:=i R0 R0
abbrev R2:=H 4 (f y6 y6) (v R1 R1)
abbrev R3:=a fC fC
abbrev R4:=ml 4 10 0 30 0 1
abbrev R5:=b R4 R4
abbrev y7:=b h7 c6
abbrev R6:=a y7 y7
abbrev R7:=d R6 R6
abbrev R8:=b (ml 10 22 0 0 0 10) (e aX (d uF uF))
abbrev R9:=g cM xL
abbrev y8:=F 1 R9 R9
abbrev Sa:=a dV dV
abbrev Sb:=h y8 (r Sa nJ)
abbrev Sc:=ml 10 14 0 0 0 10
abbrev Sd:=b Sc (e aI (d gO gO))
abbrev Se:=g j8 y6
abbrev Sf:=d Se Se
abbrev Sg:=w (j (d (D 2 R3 (k R5 (i qL qL))) R7) (d R8 R8)) (j (d Sb (f Sd Sd)) Sf)
abbrev Sh:=t (A 4 R2 R2) Sg
abbrev Si:=ml 6 38 0 114 0 3
abbrev Sj:=a (a (d aL (b Si Si)) (a yH yH)) (b (ml 9 77 0 0 0 9) (ml 9 77 0 0 77 0))
abbrev Sk:=ml 2 18 0 18 0 1
abbrev Sl:=c Sk Sk
abbrev Sm:=T 0 aM aM
abbrev nM:=a Sl Sm
abbrev Sn:=l bZ cJ
abbrev nN:=a c9 (a Sn cI)
abbrev So:=a (a nM nM) nN
abbrev y9:=E 6 (c So So) (m y2 y2)
abbrev Sp:=ml 4 38 0 76 0 2
abbrev Sq:=b Sp Sp
abbrev zA:=d aL Sq
abbrev Sr:=j b6 (b (ml 7 16 0 0 0 7) (ml 7 16 0 0 16 0))
abbrev Ss:=a (a zA (a Sr Sr)) (b (ml 7 77 0 0 0 7) (ml 7 77 0 0 77 0))
abbrev zB:=C 15 (m (b Ss Ss) RX) Sh
abbrev zC:=a tW cX
abbrev St:=e g0 b4
abbrev Su:=a St bA
abbrev nO:=a aF cC
abbrev zD:=b (ml 3 38 0 0 0 3) (ml 3 38 0 0 38 0)
abbrev Sv:=a (g dV yY) (b (ml 6 30 0 0 0 6) N9)
abbrev Sw:=ml 4 8 0 24 0 1
abbrev zE:=b Sw Sw
abbrev Sx:=f h9 h9
abbrev Sy:=e (ml 2 26 0 0 0 2) bU
abbrev Sz:=c Sy Sy
abbrev SA:=e (a (i dN (g dH zE)) iM) (a (f Sx Sx) (d Sz Sz))
abbrev iR:=l b0 bP
abbrev zF:=ml 4 9 0 18 0 2
abbrev SB:=b zF zF
abbrev SC:=a (e (a (g a2 (g d8 (d iR iR))) SB) (g (f cH cH) (d xS xS))) (e RG (d iD iD))
abbrev SD:=C 1 SC SC
abbrev SE:=C 4 (v (e (c (i (i zC zC) (a Su bS)) (a (a fN nO) zD)) (a Sv Sv)) (i SA SA)) (k SD SD)
abbrev SF:=ml 4 77 0 112 49 0
abbrev nP:=c gW gW
abbrev SG:=d nP nP
abbrev SH:=ml 7 8 0 7 7 0
abbrev SI:=j (b SH (b SH (g aD Nb))) SG
abbrev SJ:=e (ml 2 42 0 0 0 2) f8
abbrev zG:=c SJ SJ
abbrev iS:=c yV yV
abbrev SK:=T 0 iS (a d5 (l cB cJ))
abbrev zH:=c SK SK
abbrev nQ:=ml 4 7 0 7 0 3
abbrev SM:=ml 10 38 0 0 0 10
abbrev zI:=d w9 w9
abbrev SN:=e aL zI
abbrev SO:=b SM SN
abbrev SP:=d SO SO
abbrev zJ:=ml 10 10 0 0 0 10
abbrev zK:=d c5 c5
abbrev nR:=e aF zK
abbrev nS:=b zJ nR
abbrev SQ:=w SP (j (d (E 5 (a (b (ml 4 10 0 20 5 0) xO) R5) (E 5 R3 Sb)) (f nS nS)) Sf)
abbrev SR:=a gW gW
abbrev SS:=c SR SR
abbrev zL:=ml 4 8 0 20 3 0
abbrev SU:=g cH d1
abbrev SV:=d SU SU
abbrev nT:=d c9 c9
abbrev nU:=b (ml 5 10 0 0 0 5) (ml 5 10 0 0 10 0)
abbrev SW:=b (ml 5 27 0 0 0 5) (ml 5 27 0 0 27 0)
abbrev SX:=a (j b7 nU) SW
abbrev SY:=a (d c9 (d nT nT)) (d SX SX)
abbrev SZ:=B 147 poU (A 75 (F 36 (C 21 (A 8 (C 4 (m (a (d yQ yQ) (b RF RF)) (m (a (c yR yR) yQ) (a (a (a (o iO (X 3 0 3 iO (V s8))) fP) fQ) (a fQ fQ)))) (v (v (a (a (a (c yS h8) (l (Y 4 0 0 (U (V dT)) (U (p rY rY))) (c iF (a yS yS)))) yT) (a yT yT)) (a (a (a (O 1 RH RH) (c iB iB)) iD) yU)) (k (e dB (e dB (e dB (e (Y 19 0 0 c9 (U RK)) mW)))) (E 2 yR (i RM RM))))) (C 4 RS RS)) (C 15 (m (n (c (ml 3 153 0 63 132 0) (a (a yZ yZ) (T 0 (a iP iQ) nL))) y2) RX) Sh)) (C 18 (C 12 (C 6 (b Sj Sj) y9) (C 6 y9 y9)) zB)) (F 36 (F 21 (F 9 SE SE) (F 9 (C 5 (z (e SF (a (a SG SI) (d zG zG))) (z (c zH zH) (E 7 zH (a (t nP (a (D 7 nQ wA) nP)) zG)))) SQ) (C 5 (d (E 4 SF (a (a (F 2 y8 y8) (d SS SS)) (a (g zL SV) (d xT xT)))) (b SY SY)) SQ))) (C 18 zB zB)))
abbrev zM:=ml 5 9 0 15 6 0
abbrev S0:=b zM (b zM zM)
abbrev zN:=b F8 kH
abbrev nV:=f zN zN
abbrev zO:=a nV nV
abbrev zP:=a zO zO
abbrev nW:=c bR k2
abbrev zQ:=ml 3 37 0 37 0 2
abbrev zR:=a (c zQ (b zQ zQ)) (a fM iQ)
abbrev S1:=d nC nC
abbrev S2:=s (d (h (i (a nW nW) (a (g l3 nW) xJ)) m9) (d zR zR)) (d (h m9 m9) S1)
abbrev S3:=C 10 (a (a (a (j S0 nV) zO) zP) (a zP zP)) S2
abbrev cP:=b (ml 3 20 0 0 0 3) (ml 3 20 0 0 20 0)
abbrev zS:=a Su cP
abbrev iT:=a zC aJ
abbrev S4:=k (i aL zS) (i iT iT)
abbrev zT:=a iQ iQ
abbrev iU:=a (a (a (l fL dX) iQ) zT) (a zT zT)
abbrev zU:=e bR cG
abbrev S5:=e nO fM
abbrev zV:=e aV a7
abbrev S6:=a (a (a (a zU zU) S5) zV) (a zV zV)
abbrev S7:=d S6 S6
abbrev S8:=m S3 (d (e S4 (d iU iU)) (e (ml 3 155 0 150 105 0) S7))
abbrev zW:=f zN S0
abbrev S9:=a cG cG
abbrev Ta:=d d2 d2
abbrev Tb:=a cV bA
abbrev Tc:=g aP bR
abbrev Td:=a (a (g aP cF) gN) aJ
abbrev iV:=c m8 aV
abbrev Te:=a hK hK
abbrev zX:=c Te Te
abbrev iW:=ml 4 9 0 9 0 3
abbrev zY:=e (ml 2 78 0 0 0 2) aU
abbrev nX:=c zY zY
abbrev Tf:=a (h zX (h y1 (a (r iW (o iW tQ)) d1))) nX
abbrev Tg:=T 0 eW eW
abbrev Th:=c hD fA
abbrev Ti:=l (a eW eW) Th
abbrev Tj:=c (ml 3 153 0 99 120 0) (a (a (a Tg Tg) (l (a k0 H1) Th)) (T 0 Ti Ti))
abbrev Tk:=e Tj (a (a (a SV SI) (d yU yU)) (d nX nX))
abbrev Tl:=d (m Tf Tf) Tk
abbrev zZ:=ml 2 10 1 9 0 0
abbrev nY:=k (a (a (g a2 Jm) m2) Sq) (D 2 nN (k nM (T 2 aQ (T 2 aM (D 1 zZ zZ)))))
abbrev Tm:=ml 2 76 0 84 34 0
abbrev Tn:=ml 2 19 0 38 0 0
abbrev z0:=a x6 (c Tn Tn)
abbrev To:=ml 2 39 0 48 15 0
abbrev z1:=l b0 b2
abbrev Tp:=ml 2 22 0 22 0 1
abbrev Tq:=c Tp Tp
abbrev Tr:=a (a z1 z1) Tq
abbrev z2:=a d5 P0
abbrev Ts:=e (a (c Tm Tm) (a z0 (c To To))) (a (a Tr Tr) (a c9 z2))
abbrev Tt:=B 1 cM cM
abbrev Tu:=O 2 Tt Tt
abbrev z3:=a d5 Sl
abbrev z4:=e RL d1
abbrev z5:=a (g (c mL q6) z4) (a z4 z4)
abbrev z6:=a (a (e (c z3 z3) zX) z5) (a z5 z5)
abbrev Tv:=a nS nS
abbrev Tw:=C 15 (d (e nY z6) Tk) (t (a (j (d (s (e (j JA OB) (c nI nI)) (r nJ nJ)) R7) (d Tv Tv)) SP) Sg)
abbrev Tx:=d (r nY nY) z6
abbrev ppV:=B 72 (C 29 (C 13 S8 S8) (C 15 (C 10 (d (m (a (a (a (l (g (ml 3 3 1 5 0 0) (l a3 fL)) dX) bL) a7) nC) (e S4 iU)) (a (a (a (e fN (a nG nG)) (e nO (a zW nV))) (e aV nE)) (e fO (a nE nE)))) S3) (C 10 (C 5 (a (a (a (e fN (d S9 S9)) (b (ml 8 20 0 20 0 7) (d Ta Ta))) (e aV (d a7 a7))) (e fO S1)) (C 5 iU (C 5 iU (h (e (E 2 (ml 2 77 0 56 49 0) (k nM (T 2 aQ (k c7 (i eK eK))))) zR) (e (i (k Tb (i Tc Tc)) Td) (a iV iV)))))) (C 10 S7 S2)))) (F 36 (C 18 (C 12 Tl (C 9 (d (c nY Ts) (c Ts Tj)) (d (a (A 9 zX (A 9 y1 (a (G 8 cM (A 4 Tu Tu)) d1))) nX) z6))) Tw) (C 18 (C 12 Tl (C 6 Tx Tx)) Tw))
abbrev z7:=e aL (d zI zI)
abbrev Ty:=ml 3 18 0 27 9 0
abbrev Tz:=c Ty aZ
abbrev TA:=d Tz Tz
abbrev TB:=F 5 c5 (E 5 c2 (H 3 r4 g3))
abbrev iX:=a nR nR
abbrev TC:=a (H 5 zK TB) iX
abbrev z8:=ml 3 15 0 15 10 0
abbrev z9:=ml 3 15 0 15 0 2
abbrev nZ:=c aU aU
abbrev TD:=e aU (d nZ nZ)
abbrev TE:=C 15 (e (ml 3 153 0 222 79 0) (a (a z7 z7) (a z7 (a (f (e Ty (e aZ y4)) (d TA TA)) (f y5 y5))))) (d (A 10 (a TC SN) (w TC (a (H 5 (e c2 zK) TB) iX))) (a (a (a (e (b z8 z9) (b (ml 8 15 0 15 0 7) tL)) iX) (a iX iX)) TD))
abbrev TF:=C 15 TE TE
abbrev TG:=b (ml 9 76 0 0 0 9) (ml 9 76 0 0 76 0)
abbrev TH:=b (ml 9 38 0 0 0 9) (ml 9 38 0 0 38 0)
abbrev Aa:=d bJ sH
abbrev TI:=g aK (q aK (e aK (e aK Aa)))
abbrev Ab:=h (b TG TG) (h (b TH TH) (h (b m4 m4) (a (f (r zF (g qN (c jE jE))) (b mT mT)) (b TI TI))))
abbrev TJ:=ml 2 76 0 76 0 1
abbrev TK:=k (c TJ TJ) (k iS (a Q5 d2))
abbrev TL:=a (a (a (d d5 RD) (b (ml 10 20 0 0 20 0) (ml 10 20 0 0 0 10))) (b (ml 10 38 0 0 38 0) SM)) (b (ml 10 77 0 0 77 0) (ml 10 77 0 0 0 10))
abbrev TM:=a (a z3 a1) cN
abbrev fT:=c TM TM
abbrev TN:=c fT fT
abbrev TO:=q eF j3
abbrev Ac:=b (ml 5 11 0 0 0 5) (ml 5 11 0 0 11 0)
abbrev TP:=b (ml 5 22 0 0 0 5) (ml 5 22 0 0 22 0)
abbrev TQ:=a (a (B 1 TO TO) (b Ac Ac)) (b TP TP)
abbrev TR:=ml 5 19 0 0 19 0
abbrev Ad:=b (ml 5 19 0 0 0 5) TR
abbrev Ae:=a aW h0
abbrev TS:=p aY aY
abbrev TT:=u b9 t7
abbrev TU:=r fT (a (a (a (h (c Ae Ae) (H 3 TS TT)) (c bS bS)) (c zD zD)) (c d3 d3))
abbrev TV:=m TU TU
abbrev TW:=C 21 (z (m Ab Ab) (C 4 Ab (e (D 2 TK TK) (b TL TL)))) (C 12 (C 9 (d TN TN) (E 9 fT (E 9 fT (E 9 fT (w (k TQ TQ) (a (a (a (G 5 cU Ey) (b nU nU)) (b Ad Ad)) (b iJ iJ))))))) (C 6 TV TV))
abbrev TX:=A 128 ppV (B 68 (F 30 TF TF) (F 34 TW TW))
abbrev Af:=ml 5 622 0 2765 69 0
abbrev TY:=b Af Af
abbrev TZ:=c a2 eL
abbrev T0:=l TZ bP
abbrev T1:=l (T 1 aQ (a T0 e7)) a1
abbrev Ag:=l (l b0 b4) cJ
abbrev a8:=a PZ Ag
abbrev Ah:=a a8 a8
abbrev T2:=a (a (a (l (c Pj aK) aM) bY) a1) Ah
abbrev Ai:=ml 5 17 0 0 17 0
abbrev T3:=b (ml 5 17 0 0 0 5) Ai
abbrev T4:=e vD iB
abbrev Aj:=a T4 T4
abbrev Ak:=e a8 aV
abbrev T5:=a Ak Ak
abbrev T6:=d (n (i (i (a iS (l (l eH e7) bY)) T1) T2) Pn) (a (a (a (a T3 Aj) (a Aj Aj)) (e (ml 2 78 0 0 78 0) zY)) (a T5 T5))
abbrev Al:=C 10 TY (w T6 T6)
abbrev Am:=C 15 (b Af TY) (E 12 iH Qq)
abbrev T7:=ml 10 622 0 70 615 0
abbrev T8:=a gG cC
abbrev An:=a T8 cP
abbrev T9:=g aE (g aE (g aE (g aE (g aE O3))))
abbrev Ua:=d (w (b (ml 5 155 0 0 0 5) (ml 5 155 0 0 155 0)) (m (k cN (k a1 (a (l (l pQ b2) aM) bY))) (a (a An aO) bD))) (a (a (a (a T9 yW) (b (ml 5 40 0 0 0 5) (ml 5 40 0 0 40 0))) (b (ml 5 79 0 0 0 5) (ml 5 79 0 0 79 0))) (b (ml 5 159 0 0 0 5) (ml 5 159 0 0 159 0)))
abbrev Ao:=w Ua Ua
abbrev Ub:=B 10 Ao Ao
abbrev n0:=a aU aU
abbrev iY:=a h0 aF
abbrev Ap:=a bN bN
abbrev n1:=a (a (a iY aJ) bN) Ap
abbrev Aq:=a (a (a (h aL (a (a rZ aF) aJ)) aU) n0) (a n1 n0)
abbrev Uc:=r Aq Aq
abbrev n2:=D 35 (B 20 (B 10 T7 Ao) Ub) (B 15 Ub (B 15 T7 (E 12 Aq (C 6 Uc Uc))))
abbrev n3:=D 65 n2 n2
abbrev n4:=ml 9 19 0 38 0 7
abbrev Ud:=c x4 x4
abbrev Ue:=g (g bO j3) (c Ud Ud)
abbrev n5:=ml 9 11 0 22 0 7
abbrev Uf:=g dF lE
abbrev Ug:=ml 3 10 0 30 0 0
abbrev Ar:=d aF (b Ug Ug)
abbrev Uh:=b (g Uf Dv) Ar
abbrev Ui:=ml 6 7 0 30 2 0
abbrev iZ:=c eT eT
abbrev Uj:=q Ar (e Ar (g (f hN hN) (c Ui (b Ui (p Pr iZ)))))
abbrev As:=d yN yN
abbrev Uk:=f As As
abbrev At:=b c0 c0
abbrev Ul:=p At At
abbrev Um:=l (a (T 0 Ul Ul) eV) bL
abbrev Un:=v (a (b QN m4) (j Rw Uk)) (d (i (a (j (c l3 Mc) (c mR eI)) xJ) (a (g l3 iA) (a iA iA))) (d Um Um))
abbrev Au:=ml 19 19 0 0 0 19
abbrev Uo:=b Au (X 0 0 0 (V Au) Au)
abbrev Up:=b bK bK
abbrev fU:=c bK Up
abbrev Uq:=c fU fU
abbrev i0:=b hX eT
abbrev Ur:=e bB i0
abbrev Us:=o l5 Ur
abbrev Av:=ml 6 19 0 76 0 2
abbrev Ut:=c nH nH
abbrev Aw:=b Av (a Ut (b rA rA))
abbrev Uu:=c Av Aw
abbrev Uv:=w (b Uo Uo) (f (e (w (b (ml 6 9 0 36 3 0) Uq) (u (D 1 kV kV) Us)) Uu) (c Aw Aw))
abbrev Ax:=ml 9 19 0 57 0 6
abbrev Uw:=b Ax (b Ax Ax)
abbrev Ux:=b Lf lO
abbrev Uy:=j Rv (f Ux Ux)
abbrev Uz:=c sO sO
abbrev UA:=b hP hP
abbrev UB:=c UA UA
abbrev UC:=e PS UB
abbrev UD:=g kV (f h4 h4)
abbrev UE:=c dX dX
abbrev UF:=c UE UE
abbrev UG:=l (x Us (b mV mV)) UF
abbrev UH:=C 5 (a (b Uw Uw) (b Uy Uy)) (r (k (a (c Uz Uz) (a UC UC)) (i UD UD)) (h (c nD (b nD (b nD Ra))) UG))
abbrev UI:=b hZ Aa
abbrev Ay:=ml 6 19 0 95 0 1
abbrev UJ:=c m5 m5
abbrev n6:=b TR Ad
abbrev UK:=a n6 n6
abbrev UM:=c UK UK
abbrev Az:=c UM UM
abbrev UN:=ml 6 38 0 152 0 2
abbrev UO:=ml 6 8 0 6 7 0
abbrev AA:=ml 5 6 0 0 0 5
abbrev UP:=j dH nI
abbrev AB:=k (a pJ Sa) (i UP UP)
abbrev UQ:=d fU fU
abbrev UR:=a (j (e bK As) (f UQ UQ)) (a zW zW)
abbrev US:=f iZ iZ
abbrev cQ:=ml 5 5 0 20 0 1
abbrev fV:=ml 5 5 0 0 0 5
abbrev AC:=X 0 0 0 (V fV) fV
abbrev fW:=b fV (b fV (b fV AC))
abbrev n7:=a fW fW
abbrev UT:=e (ml 5 11 0 10 9 0) (x cQ n7)
abbrev UU:=b iO iO
abbrev UV:=X 6 0 0 (V iO) (b UU UU)
abbrev UW:=q (g E4 (p iZ iZ)) (p UV UV)
abbrev UX:=C 5 (b UR UR) (A 4 (j (q (q p7 u6) (c US US)) (c UT UT)) (k UW UW))
abbrev UY:=i dJ Mg
abbrev UZ:=ml 6 10 0 50 0 1
abbrev U0:=c n6 n6
abbrev U1:=f (e (a (C 1 UY UY) (b UZ UZ)) (e Av Uu)) (c U0 U0)
abbrev U2:=ml 2 9 0 18 0 0
abbrev AD:=a bJ (c U2 U2)
abbrev U3:=d AD AD
abbrev U4:=ml 10 20 0 20 18 0
abbrev U5:=a (d AD (d U3 U3)) (b U4 U4)
abbrev U6:=l (g dF z1) aM
abbrev U7:=ml 5 13 0 0 13 0
abbrev U8:=b (ml 5 13 0 0 0 5) U7
abbrev U9:=a cE U8
abbrev Va:=A 9 (C 5 UX UX) (F 5 (F 2 U1 U1) (d (y U5 (b (d (m (i U6 U6) (a T8 hR)) (a U9 U9)) U5)) Az))
abbrev Vb:=A 38 (A 19 (A 10 (C 4 (C 5 (a (b n4 (b n4 (b n4 (b n4 (e c8 (d iM iM)))))) (j (c Ue Ue) (b n5 (b n5 (b n5 (b n5 (e aS (d k7 k7)))))))) (h (j (D 1 Uh Uh) Uj) (a (q (r (j aW (b sF sF)) (r (ml 4 10 0 28 3 0) (g eG fS))) (b h7 (b h7 y7))) Uj))) (B 2 Un Un)) (C 5 Uv Uv)) (A 9 (C 5 UH UH) (F 6 (d (e (a (h UI (o HA (F 3 qY (n eA rE)))) (b Ay (b Ay Ay))) (c UJ UJ)) Az) (C 6 Az (E 6 (b UN (b UN (e z0 (c RK z0)))) (B 6 (a (a (b UO UO) (f cE (b AA AA))) (b xE xE)) (E 4 AB (D 2 AB AB)))))))) (A 19 Va Va)
abbrev d6:=ml 19 622 0 1311 553 0
abbrev Vc:=ml 2 16 0 16 0 1
abbrev Vd:=ml 2 40 0 40 0 1
abbrev n8:=c Vd Vd
abbrev Ve:=l b0 bZ
abbrev Vf:=a Ve Ve
abbrev Vg:=T 0 aQ (a Vf Vf)
abbrev Vh:=a (a (a (c Vc Vc) Ag) n8) (a Vg Vg)
abbrev Vi:=T 1 aQ (l (l dG eH) aM)
abbrev n9:=i Vh (a (a Vi a1) Ah)
abbrev Vj:=C 1 n9 n9
abbrev Vk:=a (T 1 aQ (l (l (c aP aG) b4) aM)) a1
abbrev Vl:=a (a (a St aF) aX) aO
abbrev Vm:=g aP aZ
abbrev AE:=a (a Vm cP) aO
abbrev Vn:=a qO Ac
abbrev Vo:=a (a Vn Vn) iJ
abbrev Vp:=a Ak iJ
abbrev oA:=b (ml 5 78 0 0 0 5) (ml 5 78 0 0 78 0)
abbrev Vq:=d (m (i (i nN Vk) T2) (k (i d3 Vl) (i AE AE))) (a (a Vo Vp) (a Vp oA))
abbrev Vr:=B 19 d6 (B 19 d6 (B 19 d6 (B 19 d6 (B 19 d6 (B 19 d6 (B 19 d6 (C 10 (C 5 (k Vj Vj) (m (i n9 n9) iH)) (w Vq Vq))))))))
abbrev Vs:=a bH bH
abbrev AF:=ml 12 19 0 95 0 7
abbrev AG:=ml 12 39 0 195 0 7
abbrev i1:=b AG (b AG AG)
abbrev i2:=ml 3 12 0 21 5 0
abbrev Vt:=ml 3 6 0 6 4 0
abbrev Vu:=e gY dQ
abbrev Vv:=n i2 (n i2 (f (n Vt Vu) mV))
abbrev AH:=ml 11 12 0 55 7 0
abbrev AI:=b AH (b AH AH)
abbrev Vw:=h (a (a (a (f (b (ml 8 12 0 24 9 0) (d Vs Vs)) (b (ml 11 12 0 11 11 0) (g aS (q aS (e aS (e aS (e aS (e aS (e aS (e aS k7)))))))))) (b AF (b AF AF))) i1) (a i1 i1)) (a (a (a (f Vv AI) (e QT (j Rx Uk))) i1) (a (e iV (e iV (c nL iV))) i1))
abbrev Vx:=G 2 kE (O 1 kE kE)
abbrev AJ:=ml 5 12 0 25 7 0
abbrev oB:=b AJ (b AJ AJ)
abbrev AK:=f (c (j Vx Uq) (c oB oB)) (b AI AI)
abbrev AL:=ml 9 12 0 45 7 0
abbrev oC:=b AL (b AL AL)
abbrev Vy:=f oC oC
abbrev Vz:=ml 6 9 0 36 0 2
abbrev i3:=d oB oB
abbrev AM:=ml 12 21 0 105 0 7
abbrev VA:=a (f Vv i3) (b AM (b AM AM))
abbrev VB:=f i3 i3
abbrev AN:=h (o VA VA) (a (f (q (b (j gR gP) xF) (c dA (b dA (b dA xF)))) (b i3 i3)) (b VB VB))
abbrev VC:=d bR bR
abbrev VD:=ml 12 19 0 114 0 6
abbrev VE:=ml 8 38 0 114 0 5
abbrev VF:=d dB (b VE VE)
abbrev VG:=c i2 (b i2 i2)
abbrev VH:=d VG VG
abbrev AO:=f VH VH
abbrev VI:=a (j (x aY fR) AO) (a AO AO)
abbrev VJ:=ml 3 10 0 10 0 2
abbrev VK:=b VJ VJ
abbrev VL:=c VK VK
abbrev VM:=a (c (d c7 RP) (c VL VL)) xG
abbrev VN:=a AK (c VM VM)
abbrev VO:=r xH xH
abbrev VP:=A 12 (s (a (b (a (F 3 (f VC VC) (d (n cZ (j eG (b (ml 4 9 0 0 9 0) (ml 4 9 0 0 0 4)))) (a iI iI))) (b VD VD)) (b VF VF)) (b VI VI)) (h VN VN)) (s VO VO)
abbrev VQ:=A 42 (D 36 (o Vw Vw) (A 18 (A 9 (h (h AK AK) (h (b Vy Vy) (H 3 (b oC oC) (f (c (j gY (b Vz Vz)) (f mQ mQ)) (p mS mS))))) AN) (A 9 AN AN))) (D 21 VP VP)
abbrev VR:=C 84 VQ VQ
abbrev VS:=b AA (ml 5 6 0 0 6 0)
abbrev AP:=e aT (e aT (e aT (e aT (e aT (e aT (e aT l0))))))
abbrev VT:=ml 5 38 0 0 0 5
abbrev VU:=ml 19 38 0 0 0 19
abbrev VV:=b bW bW
abbrev AQ:=c hS VV
abbrev VW:=c (ml 3 27 0 9 24 0) AQ
abbrev VX:=ml 4 18 0 54 0 1
abbrev VY:=b VX VX
abbrev oD:=a (x dT (c zE zE)) (c VY VY)
abbrev VZ:=e VW oD
abbrev V0:=a fS fS
abbrev AR:=a (g t7 (c fS fS)) (c V0 V0)
abbrev AS:=ml 4 20 0 20 0 3
abbrev V1:=b AS AS
abbrev V2:=c V1 V1
abbrev V3:=b Ai (b Ai T3)
abbrev V4:=d V3 V3
abbrev AT:=f (e (b AS (ml 4 20 0 20 15 0)) (d V2 V2)) (f V4 V4)
abbrev V5:=f (C 6 VZ (m AR AR)) AT
abbrev V6:=ml 9 18 0 0 0 9
abbrev V7:=ml 15 18 0 0 0 15
abbrev V8:=e aT (e aT AP)
abbrev V9:=E 1 g2 eK
abbrev Wa:=ml 4 16 0 48 0 1
abbrev Wb:=b Wa Wa
abbrev Wc:=a (g (c V9 OQ) (f hO hO)) (e (ml 4 16 0 48 4 0) (c Wb Wb))
abbrev Wd:=C 1 Wc Wc
abbrev We:=v Wd Wd
abbrev Wf:=ml 4 12 0 36 3 0
abbrev Wg:=ml 4 12 0 36 0 1
abbrev AU:=b Wg Wg
abbrev Wh:=b Wf AU
abbrev Wi:=d AQ AQ
abbrev AV:=b (ml 3 18 0 0 0 3) (ml 3 18 0 0 18 0)
abbrev AW:=ml 7 10 0 0 0 7
abbrev Wj:=b AW AW
abbrev Wk:=ml 10 17 0 0 17 0
abbrev Wl:=j (d aF Wj) (b Wk Wk)
abbrev Wm:=b (d (d (a rZ AV) SW) V8) (d Wl Wl)
abbrev Wn:=F 3 (d (e (k Wh (a (B 2 eU (B 1 sI sI)) (c Nu (c hM Up)))) oD) (b (ml 12 27 0 36 24 0) (d Wi Wi))) Wm
abbrev Wo:=w Wn Wn
abbrev Wp:=e bW (e bW (e bW (e bW (e bW (e bW l1)))))
abbrev Wq:=b (ml 18 27 0 54 24 0) (d Wp Wp)
abbrev Wr:=ml 2 12 0 18 3 0
abbrev Ws:=a (c Wr Wr) r0
abbrev Wt:=c Ws Ws
abbrev Wu:=c AU AU
abbrev Wv:=ml 5 6 0 6 0 4
abbrev Ww:=n aR s7
abbrev Wx:=o Wv (o Wv Ww)
abbrev Wy:=b wV mC
abbrev Wz:=a Wy Wy
abbrev WA:=h (e Wf (d Wu Wu)) (n (g TS Wh) (j Wx (c Wz Wz)))
abbrev AX:=f (m (n Wt AR) (n Wt WA)) AT
abbrev AY:=b nQ nQ
abbrev WB:=b nQ AY
abbrev oE:=a WB WB
abbrev AZ:=c oE oE
abbrev WC:=F 3 Wq (m VZ (H 3 (d AZ AZ) (F 3 AZ (n oE (c Fh oE)))))
abbrev WD:=ml 10 27 0 10 26 0
abbrev WE:=b AW (ml 7 10 0 0 10 0)
abbrev WF:=d oD oD
abbrev oF:=i Qh (a Vk cN)
abbrev WG:=E 2 (ml 2 311 0 284 169 0) (C 1 oF oF)
abbrev WH:=D 1 oF oF
abbrev WI:=D 2 WH WH
abbrev WJ:=b (ml 3 40 0 0 0 3) (ml 3 40 0 0 40 0)
abbrev WK:=a (a m7 cP) aO
abbrev A0:=j aA h0
abbrev WL:=a (a A0 A0) K9
abbrev oG:=T 1 aQ (l (l TZ b2) aM)
abbrev WM:=a oG a1
abbrev WN:=i (i m1 WM) (a WM cN)
abbrev WO:=a (j a9 WE) (b (ml 7 25 0 0 0 7) (ml 7 25 0 0 25 0))
abbrev WP:=a (j a5 (b (ml 7 11 0 0 0 7) (ml 7 11 0 0 11 0))) (b (ml 7 22 0 0 0 7) (ml 7 22 0 0 22 0))
abbrev WQ:=a WP WP
abbrev WR:=b (C 4 (h (a (a (a iY cP) WJ) (b (ml 3 80 0 0 0 3) (ml 3 80 0 0 80 0))) (a WK (a WL WL))) (v WN WN)) (a (a (a WO WO) (b (ml 7 81 0 0 0 7) (ml 7 81 0 0 81 0))) (a WQ WQ))
abbrev WS:=C 14 (C 8 (B 2 WG WG) (C 4 WI WI)) (z WR WR)
abbrev WT:=B 26 WS WS
abbrev prO:=B 104 (A 39 (A 20 (A 10 (s (b (f (d (a (j jS VS) (b (ml 5 18 0 0 0 5) (ml 5 18 0 0 18 0))) (b (ml 13 27 0 0 0 13) (ml 13 27 0 0 27 0))) (d AP AP)) (d (d aL (b VT VT)) (b VU VU))) V5) (s (F 4 (e (ml 4 27 0 78 1 1) (b (f (d aZ (b V6 V6)) (b V7 V7)) (e aT (e aT (e aT (e aT (e aT (e aT V8)))))))) We) V5)) (A 10 Wo Wo)) (A 21 (A 9 (s (F 3 Wq Wm) AX) (h AX WC)) (A 10 (h (f (C 5 WA (y WD (y WD (a (f (E 5 dL hE) WE) (b (ml 10 14 0 0 14 0) Sc))))) AT) WC) (s (F 4 (e VW (d WF WF)) We) AX)))) (A 52 WT WT)
abbrev WU:=u a0 (u a0 Vu)
abbrev WV:=ml 3 5 0 12 1 0
abbrev WW:=b WV WV
abbrev WX:=c WW WW
abbrev WY:=c WU (f WX WX)
abbrev A1:=ml 6 78 0 0 0 6
abbrev WZ:=b A1 (b A1 (e aU nZ))
abbrev W0:=a dZ dZ
abbrev W1:=a (a (a WY h6) dZ) W0
abbrev W2:=h W1 W1
abbrev W3:=A 9 (s (a (s xA (a (h WY (u dW (b (j bB u6) (b dA (b dA dA))))) dZ)) WZ) W2) (s (a (a (a (a Ps h6) dZ) W0) WZ) W2)
abbrev W4:=g a0 wL
abbrev W5:=b hD hD
abbrev i4:=c hD W5
abbrev W6:=a fI fI
abbrev A2:=g aP cS
abbrev A3:=b (ml 3 21 0 0 0 3) (ml 3 21 0 0 21 0)
abbrev W7:=a (a A2 cY) A3
abbrev W8:=i W7 W7
abbrev W9:=c W8 (a nL nL)
abbrev Xa:=a mU mU
abbrev Xb:=a Xa Xa
abbrev Xc:=a (T 0 bL fM) (T 0 bL Xb)
abbrev oH:=a (a (a pN aI) cP) WJ
abbrev A4:=ml 5 39 0 78 0 3
abbrev i5:=b A4 (b A4 A4)
abbrev Xd:=a (a (a wK (g a0 (g a0 (g a0 zU)))) S5) i5
abbrev Xe:=A 4 (h (k (a (a (a W4 W4) (e fA i4)) (a W6 W6)) W9) (c (i W8 AE) (a Xc Xc))) (k (k (c oH (l (a iP Xb) a7)) W9) (i Xd Xd))
abbrev d7:=l a8 a8
abbrev A5:=a (T 0 iS (a d5 Ag)) d7
abbrev Xf:=i A5 (a (a (T 1 aQ (a (g dF iR) cJ)) a8) d7)
abbrev A6:=a (e (ml 2 19 1 18 0 0) aQ) aJ
abbrev A7:=a A6 aV
abbrev A8:=a (a (g aP (a cF cF)) dU) aO
abbrev Xg:=a fN A3
abbrev A9:=a Xg Xg
abbrev Xh:=a mK A9
abbrev Xi:=E 21 (n (i Xf Xf) (i (i (i mB A7) (a A8 fO)) (i Xh (a iG fO)))) W3
abbrev Xj:=a (a Pk cP) aO
abbrev Xk:=a (T 1 aQ (c (ml 2 20 1 19 0 0) wS)) a1
abbrev Xl:=i (i m1 Xk) (a Xk cN)
abbrev Ba:=a aV aO
abbrev Bb:=a Ba bD
abbrev Xm:=a a8 a1
abbrev Xn:=a Xm Xm
abbrev Xo:=d (C 4 (k (a (a (a Vm bS) aO) bD) (i Xj Xj)) (v Xl Xl)) (a (a (a (a sZ sZ) (b (ml 7 39 0 0 0 7) (ml 7 39 0 0 39 0))) (b (ml 7 78 0 0 0 7) (ml 7 78 0 0 78 0))) (d Bb (d Xn Xn)))
abbrev Xp:=t Xo Xo
abbrev Xq:=i aL (a (a A2 gN) aJ)
abbrev Xr:=a (a aL (a kQ yL)) aU
abbrev oI:=i (k (a (a (a kQ fA) bN) aU) (i Xq Xq)) (i Xr (a (a (a (a (e qT eH) aF) aJ) bN) aU))
abbrev Xs:=E 6 oI (r oI oI)
abbrev Xt:=B 35 Xp (B 21 Xp (E 18 oI (C 9 Xs Xs)))
abbrev Xu:=ml 3 9 0 12 5 0
abbrev oJ:=ml 5 9 0 9 0 4
abbrev Bc:=b oJ oJ
abbrev Bd:=ml 5 19 0 38 0 3
abbrev Xv:=b Bd (b Bd Bd)
abbrev Xw:=c i5 i5
abbrev Xx:=a i5 i5
abbrev Xy:=c Xx Xx
abbrev Be:=ml 5 21 0 42 0 3
abbrev Bf:=b Be Be
abbrev Xz:=a (a WU fI) (b Be Bf)
abbrev Bg:=s (a (a (a (a (c (n Xu (u aW q0)) (b oJ Bc)) (c fI fI)) (c Xv Xv)) Xw) Xy) (s Xy (s Xw (r Xz Xz)))
abbrev XA:=b Bf Bf
abbrev XB:=ml 5 43 0 86 0 3
abbrev XC:=b XB XB
abbrev XD:=ml 5 86 0 172 0 3
abbrev XE:=b XD XD
abbrev XF:=ml 5 78 0 156 0 3
abbrev XG:=b XF XF
abbrev XH:=ml 3 5 0 6 3 0
abbrev XI:=b XH XH
abbrev XJ:=ml 5 9 0 18 0 3
abbrev XK:=b XJ XJ
abbrev XL:=a (a (u (c XI XI) Wx) (b XK XK)) XA
abbrev XM:=s (a (a (a (X 5 0 0 (V fH) (b fH (b fH fH))) XA) (b XC XC)) (b XE XE)) (s (b XG XG) (h XL XL))
abbrev XN:=C 21 (C 9 Bg Bg) (C 12 Bg (D 6 XM XM))
abbrev XO:=a (a cE nU) (b (ml 5 23 0 0 0 5) (ml 5 23 0 0 23 0))
abbrev XP:=h (a (a (j bV (f uR uR)) (b (ml 13 19 0 0 0 13) (ml 13 19 0 0 19 0))) (b (ml 13 40 0 0 0 13) (ml 13 40 0 0 40 0))) (a (d An (d XO XO)) (a (g aC (f uU uU)) (b (ml 13 22 0 0 0 13) (ml 13 22 0 0 22 0))))
abbrev Bh:=a (a z2 z2) Qg
abbrev Bi:=d Bh Bh
abbrev XQ:=a (a (a m3 bY) a1) Ah
abbrev XR:=C 1 XQ XQ
abbrev XS:=b (ml 4 20 0 0 20 0) (ml 4 20 0 0 0 4)
abbrev XT:=a (a (g a2 jR) (b (ml 4 10 0 0 10 0) (ml 4 10 0 0 0 4))) XS
abbrev XU:=t (m XP XP) (m (C 4 Bi (v XR XR)) (d (m Bh (i (i XT XT) (a (i m2 (a (g a2 (c iR iR)) MC)) (b (ml 4 39 0 0 39 0) (ml 4 39 0 0 0 4))))) (d Bi Bi)))
abbrev XV:=b (ml 3 17 0 0 0 3) (ml 3 17 0 0 17 0)
abbrev Bj:=a (a XV x7) bN
abbrev XW:=e Bj (c Bj Bj)
abbrev oK:=c bU bU
abbrev XX:=ml 3 39 0 39 26 0
abbrev Bk:=a (a (j O0 c5) oK) (e XX a7)
abbrev Bl:=p g4 aW
abbrev XY:=g dK c6
abbrev XZ:=a gP hI
abbrev X0:=b (ml 6 39 0 39 0 5) QZ
abbrev X1:=a (a (f (d (H 2 Bl (F 1 Bl Bl)) (c bA bA)) (f XY XY)) (d XZ XZ)) (d X0 X0)
abbrev X2:=s (h (d XW XW) (v Bk (C 1 Bk Bk))) (h X1 X1)
abbrev X3:=A 9 X2 X2
abbrev X4:=g aP b3
abbrev X5:=a (a Ii bA) cP
abbrev X6:=l mU N0
abbrev X7:=d X6 X6
abbrev X8:=b X7 X7
abbrev X9:=c bL bL
abbrev Ya:=c X9 X9
abbrev oL:=h Ya UG
abbrev oM:=a y0 i4
abbrev Bm:=c oM oM
abbrev Bn:=c Bm Bm
abbrev Yb:=a (a yZ a7) (a oM oM)
abbrev Yc:=b z9 z9
abbrev Yd:=c Yc Yc
abbrev Ye:=j h4 (c Yd Yd)
abbrev Yf:=ml 3 18 0 18 0 2
abbrev Yg:=b Yf Yf
abbrev Yh:=c Yg Yg
abbrev Yi:=c k2 k2
abbrev Yj:=c Yi Yi
abbrev Yk:=ml 6 12 0 12 0 5
abbrev Yl:=h (c Yh Yh) (h Yj (b Lz (b Yk Yk)))
abbrev Ym:=g a2 gM
abbrev Yn:=b hJ hJ
abbrev i6:=c Yn Yn
abbrev Yo:=ml 3 20 0 20 0 2
abbrev Yp:=b Yo Yo
abbrev Yq:=c Yp Yp
abbrev Yr:=a (k Yj (e (i Ym Ym) i6)) (c Yq Yq)
abbrev Ys:=k Yr Yr
abbrev Yt:=z (h (h (a X8 X8) oL) (a oL Bn)) (D 7 (c Yb Yb) (A 4 (h (a Ye Ye) Yl) Ys))
abbrev Yu:=ml 3 13 0 9 10 0
abbrev Yv:=b Yu Yu
abbrev Yw:=e (a V9 qM) (c Yv Yv)
abbrev Bo:=ml 3 13 0 26 0 1
abbrev Yx:=c Bo (b Bo Bo)
abbrev Yy:=a Yx Yx
abbrev Yz:=c Yy Yy
abbrev YA:=ml 2 13 0 26 0 0
abbrev YB:=a bV (c YA YA)
abbrev YC:=ml 2 26 0 26 13 0
abbrev YD:=ml 3 26 0 52 0 1
abbrev Bp:=b YD YD
abbrev YE:=c Bp Bp
abbrev YF:=c YE YE
abbrev YG:=ml 10 12 0 10 11 0
abbrev YH:=a (b YG YG) (f Wj cA)
abbrev YI:=a (w VS IH) T9
abbrev YJ:=j bI kH
abbrev YK:=b U7 U8
abbrev YL:=a YK YK
abbrev YM:=c YL YL
abbrev YN:=m Bn (r Bm Yl)
abbrev YO:=s (F 5 (d (e (i Yw Yw) (c Yz Yz)) (e (e YB (c (c uV YC) YB)) (c YF YF))) (d (y YH (b (d YI (a YJ YJ)) YH)) (c YM YM))) (m YN YN)
abbrev YP:=A 13 YO YO
abbrev YQ:=e aR bH
abbrev Bq:=b iW iW
abbrev oN:=b iW Bq
abbrev YR:=a oN oN
abbrev Br:=ml 4 39 0 39 0 3
abbrev oO:=b Br (b Br Br)
abbrev Bs:=c oO oO
abbrev YS:=c hA hA
abbrev YT:=h Ya (l (g Ur (c YS YS)) UF)
abbrev YU:=a iP i4
abbrev YV:=a (a (a y0 fM) a7) (a YU YU)
abbrev YW:=ml 3 38 0 38 0 2
abbrev YX:=b YW YW
abbrev YY:=c YX YX
abbrev YZ:=ml 4 4 0 8 0 2
abbrev Y0:=ml 4 8 0 8 0 3
abbrev Y1:=b Y0 Y0
abbrev Y2:=ml 4 11 0 11 0 3
abbrev Y3:=b Y2 Y2
abbrev Y4:=z (h (b (h Rr (h (b (ml 6 19 0 0 19 0) (ml 6 19 0 0 0 6)) (a (f Ww iI) (f YQ YQ)))) (a (a (c YR YR) (b wZ wZ)) Bs)) (a YT Bn)) (D 7 (c YV YV) (A 4 (h (c YY YY) (e (h m2 (a (h (b YZ YZ) s7) PP)) (a (l (c Y1 Y1) (c Y3 Y3)) (T 0 i6 i6)))) Ys))
abbrev Y5:=B 104 (ml 26 622 0 1014 583 0) (A 52 (A 26 (C 13 Yt Yt) YP) (A 26 (C 13 Y4 Y4) YP))
abbrev Y6:=B 208 (C 65 (A 39 XN XN) (B 39 (A 13 XU XU) (C 21 X3 (E 18 (i (i (i mK (a (a (a A2 cC) aJ) aV)) (a (a (a (a X4 aI) cP) aV) aU)) (i Xr (a (a X5 aV) aU))) X3)))) (C 104 Y5 Y5)
abbrev i7:=b j9 j2
abbrev Y7:=a i7 i7
abbrev Y8:=a xZ (a Y7 Y7)
abbrev Y9:=g a4 dR
abbrev oP:=f a3 a3
abbrev Za:=a (a (a (a Y9 (a oP oP)) (a x1 x1)) nB) (a x5 x5)
abbrev Zb:=a QV Q7
abbrev Bt:=a Zb nB
abbrev Bu:=a (a (a AV aJ) aO) bD
abbrev Bv:=h (b (ml 3 155 0 30 145 0) Bu) Za
abbrev Zc:=m Bv Bv
abbrev Zd:=C 6 Bv Zc
abbrev Ze:=e aK (d kJ kJ)
abbrev Zf:=b (ml 9 21 0 0 0 9) (ml 9 21 0 0 21 0)
abbrev Zg:=a (d a8 (d a8 a8)) mO
abbrev Zh:=b (ml 9 311 0 162 293 0) (a (a (a (a (j bJ (g aK (f Ze Ze))) Zf) Rf) (b (ml 9 78 0 0 0 9) (ml 9 78 0 0 78 0))) (d Bb (a Zg Zg)))
abbrev Zi:=d Zd Zh
abbrev oQ:=b (ml 3 155 0 0 0 3) (ml 3 155 0 0 155 0)
abbrev Zj:=a aZ A3
abbrev Zk:=a oQ (a bD (a Zj Zj))
abbrev Zl:=C 6 (C 9 (b (ml 6 311 0 108 293 0) (d Zk Zk)) Zd) (d Zc Zh)
abbrev Zm:=C 30 (C 18 (a (h (a iL (a Y8 Y8)) Za) (a (a (a (a (g aY fU) (c bW VV)) Zb) Bt) (a Bt Bt))) (A 9 Zi Zi)) (A 15 Zl Zl)
abbrev Zn:=ml 2 80 0 80 0 1
abbrev Bw:=E 2 (ml 2 155 0 154 78 0) (a (a (a (a Gb aM) bY) n8) (c Zn Zn))
abbrev Zo:=C 5 (D 2 Bw Bw) (r Bw (r (ml 3 155 0 231 78 0) (a (a (a a4 aX) pE) f9)))
abbrev Zp:=ml 6 46 0 138 0 3
abbrev Zq:=ml 6 94 0 282 0 3
abbrev Bx:=a (a (g aK (d aI wJ)) (d s0 (b Zp Zp))) (d (a s0 uD) (b Zq Zq))
abbrev By:=ml 6 11 0 33 0 3
abbrev Zr:=b By (b By By)
abbrev Zs:=a Zr Zr
abbrev Bz:=c uG (c Zs Zs)
abbrev BA:=ml 6 43 0 129 0 3
abbrev Zt:=b BA (b BA BA)
abbrev Zu:=a Zt Zt
abbrev Zv:=a (a (g UI Bz) (a Bz Bz)) (c (e f9 (c f9 f9)) (c Zu Zu))
abbrev Zw:=a (a yB yB) (c kY IK)
abbrev Zx:=a (a Zw Zw) nB
abbrev Zy:=n e5 QP
abbrev BB:=ml 5 9 0 25 4 0
abbrev Zz:=b BB (b BB BB)
abbrev oR:=f Zz Zz
abbrev BC:=a oR oR
abbrev ZA:=h (e Zx (c (a (l bL bL) (a (l a3 hB) (a hB hB))) Zx)) (a (a (j (o (ml 8 9 0 24 6 0) (n e5 Zy)) oR) BC) (a BC BC))
abbrev ZB:=B 9 Bx (B 9 Bx Zo)
abbrev ZC:=k (e RJ (b (ml 12 38 0 0 38 0) (ml 12 38 0 0 0 12))) (d (E 2 (ml 2 39 0 38 20 0) (a (a No aM) Tq)) (a (g dL (b (ml 10 11 0 0 11 0) (ml 10 11 0 0 0 10))) (b (ml 10 27 0 0 27 0) (ml 10 27 0 0 0 10))))
abbrev BD:=q aE bI
abbrev ZD:=a cE cE
abbrev ZE:=b ZD ZD
abbrev ZF:=b (X 0 0 0 zJ (V zJ)) nR
abbrev BE:=a ZF ZF
abbrev ZG:=ml 2 78 1 77 0 0
abbrev BF:=E 2 (ml 2 78 0 78 39 0) (D 1 ZG ZG)
abbrev ZH:=b oA oA
abbrev BG:=ml 9 19 0 95 0 4
abbrev ZI:=b BG BG
abbrev BH:=ml 9 39 0 195 0 4
abbrev ZJ:=b BH BH
abbrev ZK:=e (a aA GK) h1
abbrev BI:=ml 9 21 0 105 0 4
abbrev ZL:=a (b (ml 9 18 0 72 0 5) (a ZK ZK)) (b BI (b BI BI))
abbrev BJ:=a (a (h (b BG ZI) (a (d (l l4 oP) c6) oR)) (b BH ZJ)) (a ZL ZL)
abbrev BK:=o BJ BJ
abbrev ZM:=ml 9 78 0 390 0 4
abbrev ZN:=k (b ZM ZM) (k ZJ (k ZI (d (E 2 (ml 2 20 0 18 11 0) (a (l Ga bP) e7)) (j iI wI))))
abbrev BL:=D 7 BK (B 4 BJ (B 2 ZN ZN))
abbrev ZO:=A 51 (C 27 (C 15 (c (b Zo (b (ml 9 155 0 693 78 0) Bx)) Zv) (D 9 (o ZA ZA) ZB)) (C 9 (A 9 (y (B 2 ZC ZC) (E 5 (b (ml 5 77 0 190 39 0) (a (g aE J4) (e (ml 2 54 0 0 54 0) LY))) (a (a (E 5 (g aE qP) (j (G 5 BD (y Fk (G 5 cU (S 5 cU Ew)))) (c ZE ZE))) BE) (a BE BE)))) (y (e (D 2 BF BF) (d ZH ZH)) (e (r BF (a (r (ml 3 39 0 57 20 0) (a K8 f5)) (a (l fU fR) (a fR fR)))) (b (ml 10 78 0 0 78 0) (b (ml 10 78 0 0 0 10) TD))))) (D 9 Zv ZB))) (C 26 (C 13 (D 6 BK BK) BL) (C 13 BL BL))
abbrev i8:=ml 13 622 0 611 575 0
abbrev ZP:=i d3 (a (a (a X4 eE) aJ) aO)
abbrev ZQ:=a zS aO
abbrev oS:=k ZP (i ZQ ZQ)
abbrev ZR:=d oS (a Bu Bb)
abbrev BM:=T 1 aQ (a (a dM d9) e7)
abbrev ZS:=a (a BM a1) cN
abbrev ZT:=i Vh ZS
abbrev ZU:=C 1 ZT ZT
abbrev ZV:=B 13 i8 (B 13 i8 (B 13 i8 (B 13 i8 (B 13 i8 (z (h ZR ZR) (C 4 (i (i ZP (a (a iT aO) bD)) (i Bu (a (a Td aO) bD))) (k ZU ZU)))))))
abbrev ZW:=C 13 ZV ZV
abbrev BN:=l BM a1
abbrev ZX:=i (i m1 BN) (a BN cN)
abbrev ZY:=ml 9 38 0 152 0 5
abbrev ZZ:=d uS uS
abbrev Z0:=d (z (m oS oS) (C 4 oS (v ZX ZX))) (a (a (a (d (e (ml 2 38 0 0 38 0) aL) (b ZY ZY)) (a (f ZZ ZZ) (b (ml 13 23 0 0 0 13) (ml 13 23 0 0 23 0)))) (b (ml 13 78 0 0 0 13) (ml 13 78 0 0 78 0))) (b (ml 13 156 0 0 0 13) (ml 13 156 0 0 156 0)))
abbrev Z1:=C 13 Z0 Z0
abbrev Z2:=a bL bL
abbrev Z3:=c Z2 Z2
abbrev Z4:=h (c Z3 Z3) oL
abbrev Z5:=c a7 a7
abbrev BO:=c Z5 Z5
abbrev Z6:=c eV eV
abbrev Z7:=a (a (a (u l5 (b k6 (g hX (p i0 i0)))) (c Z6 Z6)) (c w1 w1)) BO
abbrev Z8:=h Z7 Z7
abbrev Z9:=A 12 (s (h Z4 (a YT BO)) Z8) (s (h Z4 (a oL BO)) Z8)
abbrev paA:=a xX aJ
abbrev paB:=a paA paA
abbrev BP:=i A5 (a T1 d7)
abbrev paC:=h (d (k (i mB (a iT aV)) (i A7 A7)) (a Xh (a paB paB))) (E 2 BP (D 1 BP BP))
abbrev BQ:=b cQ cQ
abbrev paD:=b BQ BQ
abbrev paE:=p paD paD
abbrev BR:=ml 5 7 0 7 0 4
abbrev paF:=b BR BR
abbrev paG:=a (a paE paE) (T 0 (c oJ (b Bc Bc)) (l fW (c BR (b paF paF))))
abbrev paH:=x cQ (x cQ (x cQ fW))
abbrev BS:=b cQ BQ
abbrev paI:=p BS BS
abbrev paJ:=l paH (a paI paI)
abbrev paK:=a paG (a paJ paJ)
abbrev paL:=d An (a (j Aa (b (ml 9 12 0 0 0 9) (ml 9 12 0 0 12 0))) Zf)
abbrev paM:=b nF (b nF nF)
abbrev BT:=b (h paL paL) (a paM paM)
abbrev BU:=ml 9 12 0 9 11 0
abbrev paN:=g q7 (f fW fW)
abbrev BV:=d paN paN
abbrev paO:=a (f (b (d (n cZ (a a4 cY)) (b (ml 5 12 0 0 0 5) (ml 5 12 0 0 12 0))) (b BU (b BU BU))) BV) (f BV BV)
abbrev paP:=h paO paO
abbrev BW:=a n7 n7
abbrev paQ:=a paG (a BW BW)
abbrev paR:=a (a (x cQ paH) n7) BW
abbrev paS:=a paR paR
abbrev paT:=k cC (i kN kN)
abbrev paU:=E 24 paC Z9
abbrev paV:=C 30 paU paU
abbrev ptL:=C 120 (C 51 Z9 (E 45 paC (B 45 (ml 12 622 0 564 575 0) (A 22 (A 12 (s (C 5 paK (e (m (i (l m3 aQ) Vi) (h (a AV nO) (h bS (a (a jL h0) aF)))) paK)) BT) (s paP paP)) (A 11 (s (C 5 paQ (e (m (i (l (l T0 aM) aQ) oG) (h (a hR hR) (h bS (a (h aY FY) aF)))) paQ)) BT) (w BT (C 5 paS (e (m (i oG oG) (i (k hR paT) zS)) paS)))))))) (C 60 paV paV)
abbrev BX:=ml 5 311 0 1360 39 0
abbrev paW:=b BX (b BX BX)
abbrev paX:=a A6 aO
abbrev paY:=c (k (i d3 A8) (i paX paX)) (a Qp (a A9 A9))
abbrev paZ:=m paY paY
abbrev pa0:=a (a (a (g aP A0) aF) aJ) bN
abbrev pa1:=a iY dU
abbrev pa2:=h (c n1 n1) (a (a (a (a (u b9 (u b9 TT)) c5) (c aJ aJ)) (c pa1 pa1)) nZ)
abbrev pa3:=m pa2 pa2
abbrev pa4:=ml 10 311 0 80 303 0
abbrev pa5:=ml 2 155 0 155 0 1
abbrev pa6:=i (c pa5 pa5) ZS
abbrev pa7:=j bH wI
abbrev pa8:=a pa7 pa7
abbrev pa9:=b (ml 6 79 0 0 79 0) (ml 6 79 0 0 0 6)
abbrev pbA:=a (a (a QQ PA) mO) PC
abbrev pbB:=y pa4 (y pa4 (m (C 1 pa6 pa6) (h (a (a pa8 pa8) pa9) pbA)))
abbrev pbC:=l bP aM
abbrev BY:=b (ml 3 43 0 0 0 3) (ml 3 43 0 0 43 0)
abbrev pbD:=b (m (k (a (a (a pbC bY) n8) (a (a d2 bY) n8)) (k cN (k a1 yA))) (h oQ (a WK (a (a (a aH cV) s4) BY)))) (a (a Vo oA) (b (ml 5 156 0 0 0 5) (ml 5 156 0 0 156 0)))
abbrev pbE:=C 5 pbD pbD
abbrev pbF:=B 10 pbE pbE
abbrev pbG:=B 65 (C 15 (a paW paW) (E 12 (i (i (i d3 iG) (a (a X5 aO) Ba)) (i (a oH Ba) (a A8 bD))) (s paZ paZ))) (D 40 (B 10 (E 12 (i (k n1 (i pa0 pa0)) (a (a (i aL iT) aU) n0)) (s pa3 pa3)) (w pbB pbB)) (A 20 pbF pbF))
abbrev pbH:=D 80 pbG pbG
abbrev pbI:=C 160 pbH pbH
abbrev pbJ:=T 1 A5 (a (a (T 1 aQ (a Uf gE)) a8) d7)
abbrev pbK:=B 2 (ml 4 311 0 328 229 0) (D 1 pbJ pbJ)
abbrev pbL:=D 2 pbK pbK
abbrev pbM:=ml 7 622 0 2121 319 0
abbrev pbN:=ml 4 155 0 310 0 2
abbrev pbO:=k (b pbN pbN) (k Op (k xR (k m0 (k xP (j Qv sG)))))
abbrev BZ:=ml 3 622 0 27 613 0
abbrev pbP:=a (j aA eO) sB
abbrev pbQ:=a pbP pbP
abbrev pbR:=n BZ (r BZ (o BZ (a (a (a (a (a m7 bS) aO) bD) (b (ml 3 156 0 0 0 3) (ml 3 156 0 0 156 0))) (a (a pbQ pbQ) (b (ml 3 159 0 0 0 3) (ml 3 159 0 0 159 0))))))
abbrev B0:=ml 4 77 0 77 0 3
abbrev pbS:=b B0 (b B0 B0)
abbrev pbT:=c pbS pbS
abbrev pbU:=b iN (b iN iN)
abbrev pbV:=c pbU pbU
abbrev pbW:=c hX i0
abbrev oT:=g bB JX
abbrev oU:=ml 6 8 0 36 2 0
abbrev pbX:=o oU (o oU oT)
abbrev pbY:=c Bs Bs
abbrev pbZ:=a oO oO
abbrev pb0:=c pbZ pbZ
abbrev pb1:=c oN oN
abbrev pb2:=o (f eT eT) oT
abbrev pb3:=b iE (b iE iE)
abbrev pb4:=a pb3 pb3
abbrev pb5:=a pb4 pb4
abbrev pb6:=c pb5 pb5
abbrev pb7:=s (A 12 (c pbT pbT) (a (A 12 (c pbV pbV) (s (S 6 (p pbW pbW) (r oT oT)) (O 3 pbX pbX))) pbY)) (s (c pb0 pb0) (s pbY (a (s (c pb1 pb1) (O 3 pb2 pb2)) (c pb6 pb6))))
abbrev pb8:=E 36 (r pbR pbR) (A 18 pb7 pb7)
abbrev B1:=ml 13 155 0 930 0 7
abbrev pb9:=b B1 B1
abbrev pcA:=b pb9 pb9
abbrev pcB:=e g2 lE
abbrev pcC:=k (c pcB pcB) RR
abbrev pcD:=ml 10 13 0 60 7 0
abbrev pcE:=b pcD pcD
abbrev pcF:=ml 13 20 0 120 0 7
abbrev pcG:=b pcF pcF
abbrev pcH:=ml 13 40 0 240 0 7
abbrev pcI:=b pcH pcH
abbrev pcJ:=ml 13 79 0 474 0 7
abbrev pcK:=b pcJ pcJ
abbrev i9:=ml 5 13 0 35 6 0
abbrev B2:=b i9 i9
abbrev pcL:=B 1 k1 k1
abbrev pcM:=E 5 b8 (G 4 k1 (O 2 pcL pcL))
abbrev pcN:=b fV (b AC AC)
abbrev pcO:=c i9 (b B2 B2)
abbrev B3:=d pcO pcO
abbrev oV:=ml 13 39 0 234 0 7
abbrev pcP:=b oV oV
abbrev B4:=b pcP pcP
abbrev B5:=b oV B4
abbrev pcQ:=A 9 (b B1 (b pcA pcA)) (y (a (a (a (f (E 4 (ml 4 13 0 28 6 0) (D 2 pcC pcC)) (b pcE pcE)) (b pcG pcG)) (b pcI pcI)) (b pcK pcK)) (a (a (a (f (E 5 (b i9 B2) (E 5 i9 (x pcM (f pcN pcN)))) B3) (f B3 B3)) B5) (a B5 B5)))
abbrev fX:=ml 9 13 0 63 6 0
abbrev pcR:=ml 9 9 0 54 0 3
abbrev pcS:=j tQ (b pcR pcR)
abbrev B6:=F 9 Ut (E 9 dN (H 5 (D 2 rT rT) (y l9 pcM)))
abbrev pcT:=b fX fX
abbrev pcU:=b fX (b pcT pcT)
abbrev pcV:=c pcU pcU
abbrev B7:=ml 13 19 0 114 0 7
abbrev pcW:=b B7 B7
abbrev pcX:=b pcW pcW
abbrev pcY:=b B7 (b pcX pcX)
abbrev oW:=b oV (b B4 B4)
abbrev pcZ:=a (A 21 pcY (f (D 12 B6 (B 9 pcS B6)) pcV)) oW
abbrev pc0:=A 42 (a (a (a (f (D 9 (o fX pcS) (B 9 fX (B 9 fX B6))) pcV) pcY) oW) (a oW oW)) (A 21 pcZ pcZ)
abbrev pc1:=A 108 (D 9 pcQ pcQ) (D 54 pc0 pc0)
abbrev pc2:=ml 6 26 0 0 26 0
abbrev pc3:=ml 6 26 0 0 0 6
abbrev B8:=e bU oK
abbrev pc4:=g aD v9
abbrev pc5:=D 1 eK eK
abbrev pc6:=t (a (g bG (c pc2 (b pc3 (b pc2 (b pc3 B8))))) (c u4 (b u5 (b u4 (b u5 KU))))) (B 7 (a (a pc4 pc4) If) (t (b zA zA) (a (a (G 7 eB (S 7 eB (S 4 (u b9 gK) (D 2 pc5 pc5)))) (b lK lK)) (b h2 h2))))
abbrev pc7:=e b1 g1
abbrev pc8:=D 1 pc7 pc7
abbrev pc9:=f gU gU
abbrev B9:=ml 14 39 0 273 0 7
abbrev pdA:=b B9 B9
abbrev fY:=b B9 pdA
abbrev fZ:=a fY fY
abbrev pdB:=t (z pc6 pc6) (a (a (a (f (c (B 7 f4 (A 4 (o tZ FJ) (F 2 pc8 pc8))) FM) Fz) (b pc9 pc9)) (b fY fY)) (b fZ fZ))
abbrev pdC:=f (E 7 bQ (B 7 (ml 7 14 0 21 11 0) Nc)) rM
abbrev Ca:=ml 14 155 0 1085 0 7
abbrev pdD:=b Ca Ca
abbrev pdE:=ml 14 78 0 546 0 7
abbrev Cb:=ml 14 19 0 133 0 7
abbrev pdF:=b Cb Cb
abbrev pdG:=t pdD (t (b pdE pdE) (t pdA (t pdF (f OP De))))
abbrev pdH:=B 7 pdG pdG
abbrev pdI:=B 14 (a (a (a (t pdC pdC) fY) fZ) (a fZ fZ)) pdH
abbrev Cc:=ml 6 155 0 168 127 0
abbrev pdJ:=i (T 1 iS BM) BN
abbrev pdK:=l (c Bq Bq) i6
abbrev pdL:=x y3 UB
abbrev Cd:=a (a pdL pdL) (T 0 i6 (l t2 (c AY AY)))
abbrev pdM:=a Qi a8
abbrev pdN:=e rC (e rC aI)
abbrev pdO:=a (e tS (e tS aZ)) (a PI (a dW dW))
abbrev pdP:=b (ml 5 155 0 480 59 0) (a (a (a pdN (a Fn pdN)) Iv) (a pdO pdO))
abbrev pdQ:=b (ml 7 19 0 63 10 0) (g aD tR)
abbrev pdR:=d pdQ pdQ
abbrev pdS:=ml 2 6 0 4 4 0
abbrev pdT:=f (D 1 pdS p7) (f pK pK)
abbrev pdU:=k (b pdR pdR) (F 2 (b rB rB) (c (B 2 Dw (i pdT pdT)) (c kC kC)))
abbrev Ce:=a bS x7
abbrev pdV:=c Vt mR
abbrev pdW:=l w4 pdV
abbrev Cf:=ml 7 78 0 399 21 0
abbrev pdX:=f jI jI
abbrev pdY:=a (j (g dK hQ) (b tM tN)) (a pdX pdX)
abbrev pdZ:=a pdY pdY
abbrev pd0:=B 21 pdB (B 14 (t (b Ca pdD) (t fZ (t fY (t (b Cb pdF) (F 7 gU (d G0 (e bQ gO))))))) pdH)
abbrev pd1:=C 84 (D 42 (B 28 pdB pdI) (B 28 (t (m (D 4 (b Cc (b Cc Cc)) (e (v pdJ pdJ) (a (l (a pdK pdK) Cd) (a Cd Cd)))) (c (m (a nN (l (l aQ bY) a8)) (k (i nT (a (i SB (e zZ cC)) XS)) (C 1 pdM pdM))) (c pdP pdP))) (h (k pdU pdU) (b (d (n (a aV Ce) (c (i (k Tb paT) A6) (l (a (a pdW pdW) (c (ml 3 21 0 21 14 0) W5)) (c XX x9)))) (b Cf (b Cf Cf))) (d pdZ pdZ)))) pdI)) (D 42 pd0 pd0)
abbrev pd2:=B 350 (C 252 (D 84 (z (A 4 pbL pbL) (B 7 pbM (B 7 pbM (C 4 (a (a (a (h aL (a m7 aJ)) aU) n0) (a (a (a s1 aL) (a (a aI fA) f8)) (a Ap Ap))) (k pbO pbO))))) (B 42 pb8 pb8)) (C 126 pc1 pc1)) (A 175 pd1 pd1)
abbrev pd3:=C 701 pd2 pd2
abbrev Cg:=ml 7 155 0 465 0 4
abbrev pd4:=d jH jH
abbrev pd5:=f pd4 pd4
abbrev Ch:=a pd5 pd5
abbrev pd6:=e (ml 3 39 0 9 36 0) (a (d iP iP) (c i4 i4))
abbrev Ci:=h (b Cg (b Cg Cg)) (a (a (j (n g8 (n g8 (n g8 Y9))) Ch) (a Ch Ch)) (a pd6 pd6))
abbrev pd7:=o Ci Ci
abbrev pd8:=a q2 yL
abbrev pd9:=b (h (a (a (d pd8 pd8) mO) pa9) pbA) (a (a (d oH oH) (b (ml 6 78 0 0 78 0) A1)) (b (ml 6 156 0 0 156 0) (ml 6 156 0 0 0 6)))
abbrev peA:=r pd9 pd9
abbrev oX:=d lG lG
abbrev f0:=d bT oX
abbrev oY:=e aB lG
abbrev peB:=d c3 c3
abbrev peC:=d bT peB
abbrev Cj:=g aB (g aB (g aB (q aB peC)))
abbrev peD:=ml 3 42 0 84 0 1
abbrev peE:=ml 9 42 0 168 0 5
abbrev peF:=d (d f8 (b peD peD)) (b peE peE)
abbrev oZ:=j f0 (j oY (g aB (g aB (j bT (f f0 f0)))))
abbrev peG:=a (a (f (m bT yK) (e aB peB)) (g aB (g aB (g aB (j bT (f oX oX)))))) oZ
abbrev peH:=h (h (a (j (e aB (e aB f0)) (j oY Cj)) peF) peG) (a peG (a (a Cj Cj) peF))
abbrev peI:=c oQ oQ
abbrev peJ:=o (ml 3 8 0 6 6 0) kG
abbrev peK:=c cC cC
abbrev peL:=c BY BY
abbrev peM:=a wT wT
abbrev peN:=c peM peM
abbrev jA:=m Ci (h (d peI peI) (a (a (a (j peJ (d peK peK)) (d s5 s5)) (d peL peL)) (d peN peN)))
abbrev peO:=B 6 peH jA
abbrev Ck:=B 18 peO (B 12 jA peO)
abbrev peP:=D 30 (D 12 (D 6 pd7 pd7) (D 6 peA peA)) Ck
abbrev Cl:=C 30 Ck Ck
abbrev peQ:=B 60 Cl Cl
abbrev Cm:=d d7 (d d7 d7)
abbrev peR:=ml 6 155 0 726 34 0
abbrev peS:=ml 6 78 0 312 26 0
abbrev peT:=ml 2 39 0 52 13 0
abbrev peU:=ml 2 18 0 30 3 0
abbrev Cn:=a (c peT peT) (a (c peU peU) (a CT bM))
abbrev peV:=B 15 (B 6 jA jA) (B 9 jA (o peH (m (a (a (a (d c9 nT) (d Ce Ce)) Cm) (a Cm Cm)) (d (k (i mB Vl) (i iG iG)) (a (b peR peR) (a (b peS peS) (e Cn (c Cn Cn))))))))
abbrev peW:=ml 3 26 0 39 13 0
abbrev peX:=j Lx (q aC (e aC (e aC (e aC (e aC (e aC (e aC Lm)))))))
abbrev peY:=f peX peX
abbrev Cp:=b peY peY
abbrev peZ:=ml 9 26 0 104 0 5
abbrev pe0:=d (d bU Bp) (b peZ peZ)
abbrev Cq:=b pe0 pe0
abbrev pe1:=b Cq Cq
abbrev pe2:=ml 10 26 0 0 26 0
abbrev pe3:=ml 10 26 0 0 0 10
abbrev pe4:=b (ml 5 26 0 0 0 5) (ml 5 26 0 0 26 0)
abbrev pe5:=b pe4 pe4
abbrev pe6:=c pe5 pe5
abbrev pe7:=c (b pe2 (b pe3 (b pe2 (b pe3 (e bU (d oK oK)))))) (c pe6 pe6)
abbrev pe8:=c pe7 pe7
abbrev pe9:=a (f (b (b (e peW (e bU (e peW (d B8 B8)))) Cp) (b Cp Cp)) (e (b (ml 15 26 0 195 13 0) Cq) (c pe1 pe1))) (f pe8 pe8)
abbrev o0:=ml 26 30 0 390 15 0
abbrev pfA:=a jS aF
abbrev pfB:=ml 5 6 0 25 1 0
abbrev pfC:=a b8 b8
abbrev pfD:=e (ml 2 15 0 10 10 0) (j (b pfB pfB) (d pfC pfC))
abbrev pfE:=ml 11 15 0 110 5 0
abbrev pfF:=d pbC (b pfE pfE)
abbrev Cr:=d (d (E 5 (ml 2 30 0 20 20 0) (m (T 2 r1 (l LP eH)) (a pfA e0))) (a pfD pfD)) (a pfF pfF)
abbrev pfG:=b o0 o0
abbrev Cs:=b o0 pfG
abbrev pfH:=b Cs Cs
abbrev pfI:=ml 10 26 0 170 9 0
abbrev pfJ:=c cY cY
abbrev pfK:=x c0 dQ
abbrev pfL:=H 1 (c pfK pfK) (B 1 (ml 7 9 0 42 3 0) (f (g aP aH) Oy))
abbrev pfM:=y (d YI (b pfI pfI)) (F 2 (F 3 (e E8 (g b8 (a eZ eZ))) (j peJ (d pfJ pfJ))) (C 1 pfL pfL))
abbrev Ct:=F 10 pfM pfM
abbrev pfN:=O 30 (B 40 (b (y o0 Cr) pfH) (B 20 Ct Ct)) (y (B 20 (b Cr Cs) Ct) (b (y pfG Cr) pfH))
abbrev pfO:=ml 6 15 0 45 0 3
abbrev o1:=b c3 c3
abbrev Cu:=b pfO o1
abbrev pfP:=e pfO (c c3 o1)
abbrev pfQ:=ml 3 15 0 24 7 0
abbrev pfR:=b pfQ pfQ
abbrev pfS:=c pfR pfR
abbrev pfT:=d pfS pfS
abbrev pfU:=e aB oX
abbrev pfV:=g aB (f pfU pfU)
abbrev pfW:=o (q Cu (d pfP pfP)) (b (j (h oP (r Xu gG)) (f pfT pfT)) (b pfV pfV))
abbrev Cv:=ml 5 15 0 40 7 0
abbrev pfX:=b Cv Cv
abbrev Cw:=e (a (c (g PR bI) (e dK (c dK (c pdS PF)))) (q hO (X 20 0 0 (V cQ) BS))) (c Cv (b pfX pfX))
abbrev Cx:=ml 6 30 0 114 11 0
abbrev pfY:=ml 6 15 0 42 8 0
abbrev pfZ:=a (b pfY pfY) c3
abbrev pf0:=b pfZ pfZ
abbrev o2:=ml 5 15 0 30 9 0
abbrev pf1:=e (b o2 (b o2 o2)) (b (ml 10 15 0 75 0 5) (b f0 f0))
abbrev pf2:=b pf1 pf1
abbrev pf3:=r (F 3 pfW pfW) (c (r (a Cw Cw) (c (e (a pfA iY) (b Cx (b Cx Cx))) (c pf0 pf0))) (a pf2 pf2))
abbrev pf4:=ml 4 14 0 42 0 1
abbrev pf5:=ml 7 19 0 0 0 7
abbrev pf6:=ml 7 19 0 0 19 0
abbrev pf7:=b pf5 pf6
abbrev pf8:=e YC (b (ml 8 26 0 0 26 0) (ml 8 26 0 0 0 8))
abbrev pf9:=b pf8 pf8
abbrev pgA:=ml 12 26 0 192 10 0
abbrev o3:=b lA lA
abbrev Cy:=b lA o3
abbrev pgB:=b oY oY
abbrev Cz:=ml 9 15 0 81 6 0
abbrev pgC:=b Cz Cz
abbrev pgD:=a j8 j8
abbrev CA:=ml 5 15 0 35 8 0
abbrev pgE:=b CA (b CA CA)
abbrev pgF:=d pgE pgE
abbrev CB:=b (d (C 5 Sm (a (H 5 b8 DR) (a BD BD))) (d pgD pgD)) (f pgF pgF)
abbrev CC:=ml 7 15 0 56 7 0
abbrev pgG:=b CC CC
abbrev pgH:=b CC (b pgG pgG)
abbrev pgI:=c pgH pgH
abbrev CD:=f pgI pgI
abbrev pgJ:=F 5 (r (c (e (a (d (a gQ Ae) (b (ml 4 12 0 24 6 0) vI)) (d aI (b pf4 pf4))) (b (ml 7 26 0 7 25 0) (a (q bG (c bG (b bG (b bG rF)))) (b pf5 (b pf6 (b pf7 pf7)))))) (b pf9 pf9)) (b (o (d (a bR XV) (b pgA pgA)) (f (d (h (f i7 i7) (H 3 i7 g3)) Cy) (d Cy Cy))) (f (d Cu Cu) (d (c (ml 5 15 0 30 0 3) pgB) (b Cz (b pgC pgC)))))) (p (b CB CD) (b CD CD))
abbrev CE:=ml 18 30 0 252 16 0
abbrev o4:=l Hy eH
abbrev pgK:=C 1 o4 o4
abbrev pgL:=ml 9 30 0 189 9 0
abbrev CF:=F 5 CB CB
abbrev CG:=ml 15 39 0 273 0 8
abbrev pgM:=b CG CG
abbrev pgN:=b CG (b pgM pgM)
abbrev pgO:=a pgN pgN
abbrev pgP:=ml 15 78 0 546 0 8
abbrev pgQ:=b pgP pgP
abbrev pgR:=b pgQ pgQ
abbrev pgS:=b pgR pgR
abbrev pgT:=c pgS pgS
abbrev puJ:=D 75 (A 150 (c pe9 pe9) (A 75 pfN pfN)) (A 39 (A 18 (O 9 pf3 pf3) (D 9 pgJ pgJ)) (b (b (A 20 (F 10 (B 9 CE (B 9 CE (B 9 CE (d (C 5 (k pgK pgK) (m (i o4 o4) (a (a a4 bA) e0))) (b pgL pgL))))) CF) (F 10 CF CF)) (d pgO pgO)) (c pgT pgT)))
abbrev CH:=ml 9 15 0 72 7 0
abbrev pgU:=b CH CH
abbrev o5:=d (a i0 nH) (b CH pgU)
abbrev pgV:=a o5 o5
abbrev pgW:=ml 6 15 0 36 9 0
abbrev pgX:=a (b pgW pgW) c3
abbrev pgY:=h dO gG
abbrev pgZ:=a At (e cZ cJ)
abbrev pg0:=e pgY (c pgZ pgZ)
abbrev CI:=ml 6 30 0 66 19 0
abbrev pg1:=c o1 o1
abbrev pg2:=ml 3 15 0 18 9 0
abbrev pg3:=b pg2 pg2
abbrev pg4:=c pg3 pg3
abbrev pg5:=d pg4 pg4
abbrev pg6:=f pg5 pg5
abbrev pg7:=ml 13 15 0 117 6 0
abbrev pg8:=b pg7 pg7
abbrev pg9:=b o5 o5
abbrev phA:=b (f (d (o (ml 6 15 0 18 12 0) (e pgY (a iA nW))) (b o3 o3)) (b pg8 pg8)) (f pg9 pg9)
abbrev CJ:=ml 2 30 0 12 24 0
abbrev phB:=a e6 cS
abbrev CK:=ml 18 30 0 234 17 0
abbrev phC:=b CK (b CK CK)
abbrev phD:=ml 4 8 0 4 7 0
abbrev CL:=ml 8 11 0 33 0 5
abbrev phE:=b CL CL
abbrev phF:=b (f (m lB yK) peC) (j (b o2 pgB) (d (g (ml 5 7 0 14 0 3) (a fJ fJ)) (g (c phD (b phD (g (e bO jZ) (c aH wH)))) (b CL (b phE phE)))))
abbrev phG:=b wM wM
abbrev phH:=g (p eY (X 15 0 0 (V eY) eZ)) (b (ml 5 10 0 20 0 3) (f phG phG))
abbrev phI:=n phH (c (n lB (h pdV (h w4 Vx))) phH)
abbrev phJ:=ml 7 7 0 35 0 2
abbrev CM:=ml 8 9 0 45 0 3
abbrev phK:=b CM (b CM CM)
abbrev phL:=O 6 (o phI phI) (r (e (r z8 (o z8 phB)) (j (b (f Md rX) (b phJ phJ)) (e zL (p h9 h9)))) (r (d Sn o3) (O 3 (b (e bR (d cG cG)) (g zL (d xQ xQ))) (c (f pV (b oU oU)) (b phK phK)))))
abbrev phM:=d mZ mZ
abbrev phN:=ml 15 21 0 168 0 7
abbrev CN:=ml 15 15 0 105 0 8
abbrev phO:=b CN CN
abbrev phP:=b CN (b phO phO)
abbrev phQ:=o (b oZ (b oZ oZ)) (b (a (f (f Zy (d phM phM)) pgU) (b phN phN)) (j Cw (a phP phP)))
abbrev phR:=m phQ phQ
abbrev phS:=A 12 (O 33 (B 6 (B 6 (d pgV pgV) (d (E 6 pgX (E 6 pgX (b (h pg0 pg0) (b CI (b CI CI))))) (f (f pg1 pg1) (b pg6 pg6)))) (F 3 phA phA)) (D 24 (B 6 (e (n CJ (n CJ (n CJ (a phB iY)))) (b phC phC)) (F 3 phF phF)) (F 12 phL phL))) (B 6 phR phR)
abbrev phT:=A 57 phS phS
abbrev phU:=A 228 puJ (D 114 phT phT)
abbrev CO:=C 453 phU phU
abbrev phV:=F 1812 (C 906 (C 234 (D 120 (D 54 peP peP) peQ) (D 120 (B 60 (C 27 peV peV) Cl) peQ)) CO) (C 906 CO CO)
lemma puP:Aug 57 568 622 16175 0 0 0:=C 11818 (B 1935 (B 1211 QH QH) (B 915 (A 510 (B 255 SZ SZ) (B 255 TX TX)) (C 490 (C 190 (C 130 (D 80 (B 15 Al Am) (B 65 Am n2)) n3) (B 38 (A 76 Vb Vb) (C 19 Vr Vr))) (C 260 (C 130 (D 85 Am (B 75 Al (B 65 Al n2))) n3) (C 130 n3 n3))))) (B 6360 (C 2804 (B 1245 (C 702 (C 371 (C 168 VR VR) (C 189 prO (B 98 (C 52 (C 18 W3 (D 9 Xe Xe)) (C 26 Xi Xi)) (C 49 Xt Xt)))) (C 351 Y6 Y6)) (C 640 (C 299 (B 255 Zm (B 204 Zm (A 102 ZO ZO))) (B 247 (C 26 ZW ZW) (B 195 (A 26 Z1 Z1) ptL))) (C 320 pbI pbI))) (C 1402 pd3 pd3)) (F 3180 phV phV))

end Window57.Trees

namespace Window57

theorem span_56_697 : CriticalTensor.Spans 56 697 750 19503 := CriticalAugmented.zero_iff_spans.mp Trees.puN
theorem span_57_391 : CriticalTensor.Spans 57 391 445 11131 := CriticalAugmented.zero_iff_spans.mp Trees.puO
theorem span_57_568 : CriticalTensor.Spans 57 568 622 16175 := CriticalAugmented.zero_iff_spans.mp Trees.puP

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (56,697,750,19503),
  (57,391,445,11131),
  (57,568,622,16175)]

theorem count : cases.length = 3 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_56_697,
      span_57_391,
      span_57_568,by simp⟩
  exact all _ mem

end Window57

/- # Complementary tails through first side 57

The two parities on the 57 row meet their next integral starting
points at 981 and 3052. Before these the deficits are 25 and 26.
The odd widths on row 56 never change level past the given bound.
-/

namespace Window57Rows

open CriticalTensor
open CriticalTensor.RectTail (rank gap_multiple)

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

theorem row56_odd {b : ℕ} (low : 697≤b) (odd : b%2=1) :
    Spans 56 b (b+(56-3)) (rank 56 b (56-3)) := by
  have level : 56*b-2*rank 56 b (56-3)=26 := by
    apply (DeficitCensus.criterion (by decide : 3≤26) (by decide) (by omega : 56≤b)).mpr
    omega
  exact extend (u:=697) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window57.span_56_697

theorem row57_even {b : ℕ} (low : 568≤b) (even : b%2=0) :
    Spans 57 b (b+(57-3)) (rank 57 b (57-3)) := by
  by_cases small : b≤3050
  · have level : 57*b-2*rank 57 b (57-3)=26 := by
      apply (DeficitCensus.criterion (by decide : 3≤26) (by decide) (by omega : 57≤b)).mpr
      omega
    exact extend (u:=568) (by decide) (by decide) low (by omega) (by decide)
      (by decide) level Window57.span_57_568
  have level : 57*b-2*rank 57 b (57-3)=28 := by
    apply (DeficitCensus.criterion (by decide : 3≤28) (by decide) (by omega : 57≤b)).mpr
    omega
  apply extend (u:=3052) (by decide) (by decide) (by omega) (by omega) (by decide)
    (by decide) level
  apply gap_multiple (by decide) (by decide)
  exact ⟨28,by decide⟩

theorem row57_odd {b : ℕ} (low : 391≤b) (odd : b%2=1) :
    Spans 57 b (b+(57-3)) (rank 57 b (57-3)) := by
  by_cases small : b≤979
  · have level : 57*b-2*rank 57 b (57-3)=25 := by
      apply (DeficitCensus.criterion (by decide : 3≤25) (by decide) (by omega : 57≤b)).mpr
      omega
    exact extend (u:=391) (by decide) (by decide) low (by omega) (by decide)
      (by decide) level Window57.span_57_391
  have level : 57*b-2*rank 57 b (57-3)=27 := by
    apply (DeficitCensus.criterion (by decide : 3≤27) (by decide) (by omega : 57≤b)).mpr
    omega
  apply extend (u:=981) (by decide) (by decide) (by omega) (by omega) (by decide)
    (by decide) level
  apply gap_multiple (by decide) (by decide)
  exact ⟨27,by decide⟩

theorem tails (a b : ℕ)
    (side : (a=56 ∧ 697≤b ∧ b%2=1) ∨ (a=57 ∧ ((391≤b ∧ b%2=1) ∨ 568≤b))) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases side with ⟨rfl,low,odd⟩|⟨rfl,⟨low,odd⟩|high⟩
  · exact row56_odd low odd
  · exact row57_odd low odd
  rcases Nat.mod_two_eq_zero_or_one b with even|odd
  · exact row57_even high even
  exact row57_odd (by omega) odd

end Window57Rows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R2.H1 := by
  exact Window57Rows.tails
