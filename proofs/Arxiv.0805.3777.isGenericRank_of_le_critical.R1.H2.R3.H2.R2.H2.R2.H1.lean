import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R2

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

/- # Two smaller problems for the first odd shifted side

The first piece fixes the first dimension at three. The remaining
piece has one ordinary sample and third dimension three, four or five.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def ThreeHead (n : ℕ) : Prop :=
  let C := 3*(n+1)
  Aug 3 (2*C-1) C (2*n) (C*(C+1)-2-2*n) 0 (C+2)

def ThreeTail (g e : ℕ) : Prop :=
  let C := 2*g+3+e
  Aug g (2*C-1) (3+e) 1 ((3+e)*(C+1)-5) 0 ((C-2)*g-2)

end CriticalTensor.GapTransfers

/- # A linear-size interpolation problem for the first odd shifted side -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Here d=3n+1 and e is the excess of one half of the long axis. -/
def LinearThree (n e : ℕ) : Prop :=
  let C := 3*(n+1)
  let H := (C+3-e)/2
  Aug H (2*C-1) C (2*n+1) (C*(C+1)-2-(2*n+1)) 0 ((3*n+1)*H-6*n)

end CriticalTensor.GapTransfers

/- # Width 2d+1 panels at shifted short side three

The two point counts h−1 and 2h−1 use the same elementary pieces.
Ordinary pairs carry two, four or six points. A zero-point singleton
and a three-point triple absorb the parity corrections. The padding
and column extensions specialize the width-four construction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace WideThree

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

def mass (d t : ℕ) := (d+3-t)*(2*d+1)

def Block (d t a r : ℕ) : Prop :=
  2*r ≤ (d+t)*a ∧
  Aug a (2*d+3) (2*d+1) r (mass d t-r) 0 ((d+t)*a-2*r)

private theorem single {d t : ℕ} (hd : 10≤d) (ht : 1≤t) (hu : t≤2) :
    Block d t 1 0 := by
  refine ⟨by omega, matrix_leaf ?_⟩
  rw [show 2*d+3-0-((d+t)*1-2*0)=d+3-t by omega]
  exact le_rfl

/-- A pair of rows receives 2s points. Only its first 2s columns
require ordinary samples. -/
private theorem two {d t s : ℕ} (hd : 10≤d) (ht : 1≤t) (hu : t≤2)
    (hs : 1 ≤ s) (hm : s≤3) : Block d t 2 (2*s) := by
  let u := 2*s+3-2*t
  let v := 2*(d+t)-4*s
  let p := d+3-t
  have width : 2*s+u+v = 2*d+3 := by dsimp [u,v];omega
  have base : Aug 2 (2*s) (2*s) (2*s) 0 0 0 := by
    simpa using pencil (n:=2*s) (k:=2*s) (by omega) le_rfl
  have seed : Aug 2 (2*d+3) (2*s) (2*s) (s*u) 0 v := by
    have step := pad base (p:=s) (q:=1) (by omega) (by omega) u v
    simpa only [width,Nat.one_mul,Nat.zero_add] using step
  have ext := columns seed (p:=p+s) (by dsimp [p,v];omega) (2*d+1-2*s)
  have cost : s*u+(p+s)*(2*d+1-2*s)=mass d t-2*s := by
    apply Nat.eq_sub_of_add_eq
    change _ = p*(2*d+1)
    have ha : u+2*t=2*s+3 := by dsimp [u];omega
    have hb : p+t=d+3 := by dsimp [p];omega
    have hc : 2*d+1-2*s+2*s=2*d+1 := by omega
    nlinarith only [congrArg (s*·) ha,congrArg (s*·) hb,congrArg ((p+s)*·) hc]
  rw [cost,show 2*s+(2*d+1-2*s)=2*d+1 by omega,
    show v=(d+t)*2-2*(2*s) by dsimp [v];omega] at ext
  exact ⟨by omega,ext⟩

/-- Depending on the parity of d+t, the triple starts from a
3 by 3 by 3 or a 3 by 4 by 3 configuration. -/
private theorem three {d t : ℕ} (hd : 10≤d) (ht : 1≤t) (hu : t≤2) :
    Block d t 3 3 := by
  let x := d+8-3*t
  let z := 3*(d+t)-6
  have sum : x+z=4*d+2 := by dsimp [x,z];omega
  have low : 2≤z := by dsimp [z];omega
  have seed : Aug 3 (2*d+3) 3 3 x 0 z := by
    by_cases e : x%2=0
    · have p := pad threeSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
      rwa [show 3+x/2+(z-2)/2=2*d+3 by omega,
        show 0+2*(x/2)=x by omega,show 2+2*((z-2)/2)=z by omega] at p
    · have p := pad fourSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
      rwa [show 4+x/2+(z-2)/2=2*d+3 by omega,
        show 1+2*(x/2)=x by omega,show 3+2*((z-2)/2)=z by omega] at p
  let p := d+3-t
  have ext := columns seed (p:=p+1) (by dsimp [p,z];omega) (2*d-2)
  have cost : x+(p+1)*(2*d-2)=mass d t-3 := by
    apply Nat.eq_sub_of_add_eq
    change _ = p*(2*d+1)
    have aux : x+3+(2*d-2)=3*p := by dsimp [x,p];omega
    nlinarith only [aux,congrArg (p*·) (show 2*d-2+3=2*d+1 by omega)]
  rw [cost,show 3+(2*d-2)=2*d+1 by omega,
      show z=(d+t)*3-2*3 by dsimp [z];omega] at ext
  exact ⟨by omega,ext⟩

private theorem join {d t a b r s : ℕ} (one : Block d t a r) (two : Block d t b s)
    (room : r+s ≤ mass d t) : Block d t (a+b) (r+s) := by
  obtain ⟨ha,one⟩ := one
  obtain ⟨hb,two⟩ := two
  rw [show mass d t-r=mass d t-(r+s)+s by omega] at one
  rw [show mass d t-s=mass d t-(r+s)+r by omega] at two
  have step := split_first (α:=mass d t-(r+s)) (r₁:=r) (r₂:=s) one two
  unfold Block
  rw [Nat.mul_add (d+t) a b,show (d+t)*a+(d+t)*b-2*(r+s)=
    ((d+t)*a-2*r)+((d+t)*b-2*s) by omega]
  exact ⟨by omega,step⟩

private theorem build {d t h : ℕ} (hd : 10≤d) (ht : 1≤t) (hu : t≤2)
    (hh : 7≤h) (room : t*h-1 ≤ mass d t) : Block d t h (t*h-1) := by
  have ample : 16 ≤ mass d t :=
    Nat.mul_le_mul (by omega : 2 ≤ d+3-t) (by omega : 8 ≤ 2*d+1)
  have u := single hd ht hu
  have v := three hd ht hu
  have a := two hd ht hu (le_refl 1) (by decide)
  have b := two hd ht hu (by decide : 1 ≤ 2) (by decide)
  have c := two hd ht hu (by decide : 1 ≤ 3) (by decide)
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases seven : h=7
    · subst h
      obtain rfl|rfl : t=1 ∨ t=2 := by omega
      · have step := join u a (by omega)
        have next := join step a (by omega)
        exact join next a (by omega)
      · have step := join v c (by omega)
        exact join step b (by omega)
    by_cases eight : h=8
    · subst h
      have step := join u v (by omega)
      obtain rfl|rfl : t=1 ∨ t=2 := by omega
      · exact join (join step a (by omega)) a (by omega)
      · exact join (join step c (by omega)) c (by omega)
    have eq : t*(h-2)-1+2*t=t*h-1 := by
      have pos := Nat.mul_pos ht (by omega : 0 < h-2)
      have id := congrArg (t*·) (show h-2+2=h by omega)
      rw [Nat.mul_add,Nat.mul_comm t 2] at id
      omega
    have prev := ih (h-2) (by omega) (by omega) (by omega)
    have res := join prev (two hd ht hu ht (by omega)) (by omega)
    rwa [eq,Nat.sub_add_cancel (by omega : 2 ≤ h)] at res

end WideThree

/-- One broad panel for either permitted sample count. -/
theorem wide_three {d t h m : ℕ} (hd : 10≤d) (ht : 1≤t) (hu : t≤2) (hh : 8≤h)
    (count : m+(t*h-1)=(d+3-t)*(2*d+1)) :
    Aug h (2*d+3) (2*d+1) (t*h-1) m 0 ((d-t)*h+2) := by
  have res := (WideThree.build hd ht hu (by omega : 7≤h)
    (by unfold WideThree.mass;omega)).2
  have pos := Nat.mul_pos ht (by omega : 0<h)
  have le := Nat.mul_le_mul_right h (by omega : t≤d)
  have eq : (d+t)*h-2*(t*h-1)=(d-t)*h+2 := by
    rw [Nat.add_mul,Nat.sub_mul]
    omega
  rwa [eq,show WideThree.mass d t-(t*h-1)=m by unfold WideThree.mass;omega] at res

end CriticalTensor.GapTransfers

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

/- # The linear core at shifted short side three

Write d=3n+1, c=4d+y and C=d+2. Split c into two widths h as evenly
as possible. Each side uses d·h+1 ordinary samples and has excess
e=c+1−2h. Attach 2n copies of the square panel supplied by two
Vandermonde strips and elementary pure layers. The resulting first
width is h. Now attach n−1 panels of width 2d+1 with h−1 ordinary
samples and n+1 of the same width with 2h−1 ordinary samples.
The third width becomes 2d+y. The two sides have exactly the
complementary fiber counts needed for the final split.
-/

namespace CriticalTensor.GapTransfers.ShiftThree

open CriticalAugmented

theorem pure_layers {a b c : ℕ} (ha : 1 ≤ a) : Aug a b c 0 (b*c) 0 0 := by
  have cell : Aug 1 b c 0 (b*c) 0 0 := matrix_leaf (by simp)
  induction a,ha using Nat.le_induction with
  | base => exact cell
  | succ a _ ih =>
    exact split_first (α:=b*c) (r₁:=0) (r₂:=0) ih cell

/-- Two three-layer strips supply the two nondivisible fiber counts.
All remaining layers are filled in one transverse direction each. -/
theorem square {C : ℕ} (hc : 4 ≤ C)
    (strip : Aug C 3 C 0 (2*C-1) 0 (C+1)) :
    Aug C (2*C-1) C 0 (C*(C+1)-2) 0 ((C-2)*C+2) := by
  have pair := split_second (β:=0) (r₁:=0) (r₂:=0) strip strip
  have left : Aug C (C-3) C 0 ((C-3)*C) 0 0 := pure_layers (by omega)
  have right : Aug C (C-4) C 0 0 0 ((C-4)*C) :=
    swap_first_second (swap_last_two (swap_first_second (pure_layers (by omega))))
  have first := split_second (β:=0) (r₁:=0) (r₂:=0) pair left
  have result := split_second (β:=0) (r₁:=0) (r₂:=0) first right
  have shape : 3+3+(C-3)+(C-4)=2*C-1 := by omega
  have arcs : 2*C-1+(2*C-1)+(C-3)*C+0=C*(C+1)-2 := by
    have h := congrArg (·*C) (show C-3+3=C by omega)
    have p : 2*C-1+(2*C-1)+(C-3)*C+0+2=C*(C+1) := by
      nlinarith only [h,Nat.sub_add_cancel (show 1 ≤ 2*C by omega)]
    omega
  have cross : C+1+(C+1)+0+(C-4)*C=(C-2)*C+2 := by
    have h := congrArg (·*C) (show C-4+2=C-2 by omega)
    nlinarith only [h]
  rwa [shape,arcs,cross] at result

/-- Repeating an empty panel leaves its first-axis fibers unchanged. -/
theorem stack {C H r α γ w : ℕ} (copies : ℕ)
    (start : Aug H (2*C-1) C r α 0 γ)
    (panel : Aug C (2*C-1) C 0 (α+r) 0 w) :
    Aug (H+copies*C) (2*C-1) C r α 0 (γ+copies*w) := by
  induction copies with
  | zero => simpa using start
  | succ t ih =>
    rw [Nat.succ_mul t C, Nat.succ_mul t w,← Nat.add_assoc,← Nat.add_assoc]
    exact split_first (α:=α) (r₁:=r) (r₂:=0) ih panel

/-- The intermediate panel after all the square blocks are in place. -/
def Tall (n h : ℕ) : Prop :=
  let C := 3*(n+1)
  Aug h (2*C-1) C (2*n+1) (C*(C+1)-2-(2*n+1)) 0 ((3*n+1)*h-2*n)

theorem grow_first {n e h : ℕ} (hn : 3 ≤ n) (he : e ≤ 2)
    (hh : 2*h+e=12*(n*n)+15*n+6)
    (strip : Aug (3*(n+1)) 3 (3*(n+1)) 0 (2*(3*(n+1))-1) 0 (3*(n+1)+1))
    (inner : LinearThree n e) : Tall n h := by
  let C := 3*(n+1)
  let H := (C+3-e)/2
  let d := 3*n+1
  have c : C=3*n+3 := by dsimp [C];omega
  have x : H+2*n*C=h := by
    have w : 2*n*C=6*(n*n)+6*n := by dsimp [C];ring
    dsimp [H]
    omega
  have high : 2 ≤ H := by dsimp [H];omega
  have enough : 2*n+1 ≤ C*(C+1)-2 := by
    have h := Nat.le_mul_of_pos_right C (by omega : 0<C+1)
    omega
  have room : 6*n ≤ d*H := by
    have p := Nat.mul_le_mul_left d high
    dsimp [d] at *
    omega
  have outer := square (C:=C) (by omega) strip
  rw [← Nat.sub_add_cancel enough] at outer
  have result := stack (2*n) (H:=H) (r:=2*n+1) (α:=C*(C+1)-2-(2*n+1))
    (γ:=d*H-6*n) inner outer
  have cost : d*H-6*n+2*n*((C-2)*C+2) = d*h-2*n := by
    rw [show C-2=d by dsimp [d];omega,← x]
    have t : d*H-6*n+2*n*(d*C+2)+2*n = d*(H+2*n*C) := by
      nlinarith only [Nat.sub_add_cancel room]
    omega
  rw [x,cost] at result
  exact result

end CriticalTensor.GapTransfers.ShiftThree

namespace CriticalTensor.GapTransfers.ShiftThree

open CriticalAugmented

private theorem join {h b c w r α γ v m z k : ℕ}
    (start : Aug h b c r α 0 (γ+k*v)) (panel : Aug h b w v m 0 z)
    (sum : γ+(r+k*v)=z+v) :
    Aug h b (c+k*w) (r+k*v) (α+k*m) 0 γ := by
  induction k generalizing γ with
  | zero => simpa using start
  | succ k ih =>
    rw [Nat.succ_mul k v] at start sum
    have old := ih (γ:=γ+v) (by rw [show γ+v+k*v=γ+(k*v+v) by omega];exact start)
      (by omega)
    rw [show z=γ+(r+k*v) by omega] at panel
    have out := split_third (γ:=γ) (r₁:=r+k*v) (r₂:=v) old panel
    simpa only [Nat.succ_mul k,← Nat.add_assoc] using out

private theorem costs {d n y h e : ℕ}
    (hd : 10 ≤ d) (dn : d=3*n+1) (area : 3*y+5*d=4*d*d+4)
    (hh : 2*h+e=4*d+y+1) (he : e ≤ 2) :
    let C := d+2
    let w := 2*d+1
    let i := n-1
    let j := n+1
    let α := C*(C+1)-2-(2*n+1)
    let v := h-1
    let u := 2*h-1
    let A := (d+2)*w-v
    let B := (d+1)*w-u
    8 ≤ h ∧ 2*h+e=12*(n*n)+15*n+6 ∧
    A+v=(d+2)*w ∧ B+u=(d+1)*w ∧
    C+i*w+j*w=2*d+y ∧ 2*n+1+i*v+j*u=d*h+1 ∧
    i*v+j*u=d*h-2*n ∧ α+i*A+j*B=d*(4*d+y-h)+1 := by
  intro C w i j α v u A B
  have height : 8 ≤ h := by omega
  have hq : 2*h+e=12*(n*n)+15*n+6 := by
    rw [dn] at area hh
    nlinarith only [area,hh]
  have big : 10*d ≤ d*d := Nat.mul_le_mul_right _ hd
  have aw : h-1 ≤ (d+2)*w := by
    dsimp only [w]
    nlinarith only [area,hh,big,show h-1+1=h by omega,Nat.zero_le e,hd]
  have bw : 2*h-1 ≤ (d+1)*w := by
    dsimp only [w]
    nlinarith only [area,hh,big,show 2*h-1+1=2*h by omega,Nat.zero_le e,hd]
  have pa : A+v=(d+2)*w := Nat.sub_add_cancel aw
  have pb : B+u=(d+1)*w := Nat.sub_add_cancel bw
  have iq : i+1=n := by dsimp [i];omega
  have jq : j=n+1 := rfl
  have width : C+i*w+j*w=2*d+y := by
    rw [Nat.add_assoc,← add_mul,show i+j=2*n by omega]
    dsimp only [w,C]
    rw [dn] at area ⊢
    nlinarith only [area]
  have points : 2*n+1+i*v+j*u=d*h+1 := by
    have vi : v+1=h := by dsimp [v];omega
    have uj : u+1=2*h := by dsimp [u];omega
    have total : i+2*j=d := by omega
    nlinarith only [congrArg (i*·) vi,congrArg (j*·) uj,
      congrArg (·*h) total,iq,jq]
  have arms : α+i*A+j*B=d*(4*d+y-h)+1 := by
    have z : 2*n+1+2 ≤ C*(C+1) := by
      have := Nat.le_mul_of_pos_right C (by omega : 0<C+1)
      dsimp only [C] at *
      omega
    have base : α+(2*n+1)+2=(d+3)*C := by
      have z' : 2*n+1 ≤ C*(C+1)-2 := by omega
      dsimp only [α]
      rw [Nat.sub_add_cancel z',Nat.sub_add_cancel (by omega : 2 ≤ C*(C+1))]
      dsimp [C]
      ring
    have mass :
        (α+i*A+j*B)+(2*n+1+i*v+j*u)+2+d*w=(d+3)*(2*d+y) := by
      have total : i+2*j=d := by omega
      nlinarith only [congrArg (i*·) pa,congrArg (j*·) pb,base,
        congrArg (·*w) total,congrArg ((d+3)*·) width]
    have lo : h ≤ 4*d+y := by omega
    rw [points] at mass
    dsimp only [w] at mass
    nlinarith only [mass, area, congrArg (d*·) (Nat.sub_add_cancel lo)]
  exact ⟨height,hq,pa,pb,width,points,by omega,arms⟩

/-- Each half of the last axis uses n−1 broad panels of the first kind
and n+1 of the second. The other half contributes the first-axis fibers. -/
theorem half {d n y h e : ℕ}
    (hd : 10 ≤ d) (dn : d=3*n+1) (area : 3*y+5*d=4*d*d+4)
    (hh : 2*h+e=4*d+y+1) (he : e ≤ 2) (inner : LinearThree n e) :
    Aug h (2*d+3) (2*d+y) (d*h+1) (d*(4*d+y-h)+1) 0 0 := by
  let C := d+2
  let w := 2*d+1
  let i := n-1
  let j := n+1
  let α := C*(C+1)-2-(2*n+1)
  let v := h-1
  let u := 2*h-1
  let A := (d+2)*w-v
  let B := (d+1)*w-u
  obtain ⟨height,hq,pa,pb,width,points,needed,arms⟩ := costs hd dn area hh he
  have narrow : Aug h (2*d+3) C (2*n+1) α 0 (d*h-2*n) := by
    have start := grow_first (n:=n) (e:=e) (by omega) he hq
      (vandermonde_strip (by omega)) inner
    unfold Tall at start
    dsimp only at start
    rw [← dn,show 3*(n+1)=C by dsimp [C];omega,show 2*C-1=2*d+3 by dsimp [C];omega] at start
    exact start
  have first : Aug h (2*d+3) w v A 0 ((d-1)*h+2) := by
    have part := wide_three (t:=1) (m:=A) hd (by decide) (by decide) height
      (by rw [one_mul,show d+3-1=d+2 by omega]; exact pa)
    simpa only [one_mul] using part
  have second : Aug h (2*d+3) w u B 0 ((d-2)*h+2) := by
    apply wide_three (t:=2) hd (by decide) (by decide) height
    rw [show d+3-2=d+1 by omega]
    exact pb
  change i*v+j*u=d*h-2*n at needed
  change 2*n+1+i*v+j*u=d*h+1 at points
  have lo : v+1=h := by dsimp [v];omega
  have hi : u+1=2*h := by dsimp [u];omega
  have first_cost : j*u+(2*n+1+i*v)=(d-1)*h+2+v := by
    have q := congrArg (·*h) (show d-1+1=d by omega)
    nlinarith only [q,points,lo]
  have second_cost : 0+(2*n+1+i*v+j*u)=(d-2)*h+2+u := by
    have q := congrArg (·*h) (show d-2+2=d by omega)
    nlinarith only [q,points,hi]
  rw [← needed, Nat.add_comm (i*v)] at narrow
  have old := join (γ:=j*u) (k:=i) narrow first first_cost
  have last := join (γ:=0) (k:=j) (by rw [Nat.zero_add];exact old :
      Aug h (2*d+3) (C+i*w) (2*n+1+i*v) (α+i*A) 0 (0+j*u)) second second_cost
  change C+i*w+j*w=2*d+y at width
  change α+i*A+j*B=d*(4*d+y-h)+1 at arms
  rwa [width,points,arms] at last

end CriticalTensor.GapTransfers.ShiftThree

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- For shifted short side three at surplus two, it suffices to check
the linear cores at the parity of n. The last axis is split as evenly
as possible. Each summand carries one sample beyond d times its width. -/
theorem of_linear_three {d y n : ℕ} (hd : 10 ≤ d) (dn : d=3*n+1)
    (area : 3*y+5*d=4*d*d+4)
    (cores : ∀ e : ℕ, e ≤ 2 → n%2=e%2 → LinearThree n e) :
    Spans (2*d+3) (2*d+y) (4*d+y) (d*(4*d+y)+2) := by
  let c := 4*d+y
  let h := c/2
  let k := c-h
  have add : h+k=c := by dsimp [k,h];omega
  have formula : c=12*(n*n)+15*n+5 := by
    dsimp [c]
    rw [dn] at area ⊢
    nlinarith only [area]
  have leftHeight : 2*h ≤ 4*d+y+1 := by dsimp [h,c];omega
  have rightHeight : 2*k ≤ 4*d+y+1 := by dsimp [k,h,c];omega
  have L := ShiftThree.half (h:=h) (e:=c+1-2*h) hd dn area
    (by dsimp [c] at *;omega) (by dsimp [h];omega)
    (cores _ (by dsimp [h];omega) (by dsimp [h];omega))
  have R := ShiftThree.half (h:=k) (e:=c+1-2*k) hd dn area
    (by dsimp [c] at *;omega) (by dsimp [k,h];omega)
    (cores _ (by dsimp [k,h];omega) (by dsimp [k,h];omega))
  rw [show 4*d+y-h=k by rfl] at L
  rw [show 4*d+y-k=h by dsimp [c] at *;omega] at R
  have combined := split_first (α:=0) (r₁:=d*h+1) (r₂:=d*k+1)
    (a₁:=h) (a₂:=k) (b:=2*d+3) (c:=2*d+y) (β₁:=0) (β₂:=0) (γ₁:=0) (γ₂:=0)
    (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add])
  rw [show d*h+1+(d*k+1)=d*(h+k)+2 by ring,add] at combined
  exact zero_iff_spans.mp (swap_last_two (swap_first_second combined))

end CriticalTensor.GapTransfers

/- # Separating the three-row core from the single-sample tail

Cut the first axis after three coordinates, assigning all but one
ordinary sample to that head. In the complement, two square panels
can be filled by the three-column Vandermonde strip and pure fibers.
The remaining third-axis width is exactly three plus the excess.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- On the two equal axes, the Vandermonde witness moves one unit
between the fiber counts. The additional positions cost g fibers each. -/
private theorem squareLayer {C g : ℕ} (hc : 4 ≤ C) (hg : 1 ≤ g) :
    Aug g (2*C-1) g 0 ((C+1)*g+1) 0 ((C-2)*g-1) := by
  have start : Aug g 3 g 0 (g+1) 0 (2*g-1) :=
    swap_first_second (swap_last_two (swap_first_second (vandermonde_strip hg)))
  have left (k : ℕ) : Aug g (3+k) g 0 (g+1+k*g) 0 (2*g-1) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have one : Aug g 1 g 0 g 0 0 := swap_first_second (matrix_leaf (by simp))
      rw [Nat.succ_mul k g,← Nat.add_assoc,← Nat.add_assoc]
      exact split_second (β:=0) (r₁:=0) (r₂:=0) ih one
  have right (k : ℕ) : Aug g (3+C+k) g 0 (g+1+C*g) 0 (2*g-1+k*g) := by
    induction k with
    | zero => simpa using left C
    | succ k ih =>
      have one : Aug g 1 g 0 0 0 g := swap_first_second (matrix_leaf (by simp))
      rw [Nat.succ_mul k g,← Nat.add_assoc,← Nat.add_assoc]
      exact split_second (β:=0) (r₁:=0) (r₂:=0) (α₁:=g+1+C*g) (α₂:=0) ih one
  have hit := right (C-4)
  have last : 2*g-1+(C-4)*g=(C-2)*g-1 := by
    have e := congrArg (·*g) (show C-4+2=C-2 by omega)
    rw [Nat.add_mul] at e
    omega
  rw [last,show 3+C+(C-4)=2*C-1 by omega,show g+1+C*g=(C+1)*g+1 by ring] at hit
  exact hit

private theorem fillTail {C g e : ℕ} (hg : 1 ≤ g) (eq : 2*g+3+e=C)
    (tail : ThreeTail g e) :
    Aug g (2*C-1) C 1 (C*(C+1)-3) 0 ((C-2)*g-2) := by
  have hc : 5 ≤ C := by omega
  have enough : 2 ≤ (C-2)*g :=
    (show 2 ≤ C-2 by omega).trans (Nat.le_mul_of_pos_right _ hg)
  let z := (C-2)*g-2
  have panel := squareLayer (C:=C) (g:=g) (by omega) hg
  rw [show (C-2)*g-1=z+1 by omega] at panel
  have both := split_third (γ:=z+1) (r₁:=0) (r₂:=0) panel panel
  unfold ThreeTail at tail
  dsimp only at tail
  rw [eq] at tail
  have result := split_third (γ:=z) (r₁:=0) (r₂:=1) both tail
  have price : (C+1)*g+1+((C+1)*g+1)+((3+e)*(C+1)-5)=C*(C+1)-3 := by
    have h := congrArg (·*(C+1)) eq
    have full : 5 ≤ (3+e)*(C+1) :=
      (show 5 ≤ C+1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    apply Nat.eq_sub_of_add_eq
    nlinarith only [h,Nat.sub_add_cancel full]
  rw [show g+g+(3+e)=C by omega,price] at result
  exact result

/-- The first-axis head and a tail of bounded third dimension suffice. -/
theorem three_parts {n e : ℕ} (hn : 2 ≤ n) (he : e ≤ 2) (parity : n%2=e%2)
    (head : ThreeHead n) (tail : ThreeTail ((3*n-e)/2) e) : LinearThree n e := by
  let C := 3*(n+1)
  let g := (3*n-e)/2
  let x := C*(C+1)-2-(2*n+1)
  have eq : 2*g+3+e=C := by omega
  have hg : 1 ≤ g := by omega
  have ample : 2 ≤ (C-2)*g :=
    (show 2 ≤ C-2 by omega).trans (Nat.le_mul_of_pos_right _ hg)
  have large : C ≤ C*(C+1) := Nat.le_mul_of_pos_right _ (by omega)
  have other := fillTail hg eq tail
  change Aug 3 (2*C-1) C (2*n) (C*(C+1)-2-2*n) 0 (C+2) at head
  rw [show C*(C+1)-2-2*n=x+1 by omega] at head
  rw [show C*(C+1)-3=x+2*n by omega] at other
  have result := split_first (α:=x) (r₁:=2*n) (r₂:=1) head other
  have last : C+2+((C-2)*g-2) = (3*n+1)*(3+g)-6*n := by
    have aux := congrArg (·*g) (show C-2=3*n+1 by omega)
    apply Nat.eq_sub_of_add_eq
    nlinarith only [aux,Nat.sub_add_cancel ample,show C=3*(n+1) by rfl]
  rw [last,show 3+g=(C+3-e)/2 by omega] at result
  exact result

end CriticalTensor.GapTransfers

/- # The four fixed blocks for three rows -/

namespace CriticalTensor.GapTransfers.HeadTiles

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

private theorem start3_1 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
private theorem start3_2 : Aug 2 3 3 0 3 0 4 := X 3 0 0 start3_1 start3_1
private theorem start3_3 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U (V start3_1)) (U start3_2)
private theorem start3_4 : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
private theorem start3_5 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private theorem start3_6 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private theorem start3_7 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private theorem start3_8 : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U start3_6) (U start3_7)
private theorem start3_9 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U start3_5) (U start3_8)
private theorem start3_10 : Aug 3 3 4 1 2 6 1 := Y 6 1 0 (U start3_4) (U start3_9)
private theorem start3_11 : Aug 3 3 8 2 4 12 0 := Z 0 1 1 start3_10 start3_10
private theorem start3_12 : Aug 3 3 11 2 8 15 0 := Z 0 0 2 (U (V (U start3_3))) start3_11
theorem start3 : Aug 3 11 3 2 15 0 8 := (V (U start3_12))

private theorem tile3_1 : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
private theorem tile3_2 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
private theorem tile3_3 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private theorem tile3_4 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private theorem tile3_5 : Aug 2 2 2 0 0 2 2 := X 0 0 0 tile3_4 (V tile3_4)
private theorem tile3_6 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U tile3_3))) tile3_5
private theorem tile3_7 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 tile3_6 tile3_6
private theorem tile3_8 : Aug 2 3 6 0 9 2 2 := Y 2 0 0 (U tile3_2) (U tile3_7)
private theorem tile3_9 : Aug 3 3 6 0 5 9 2 := Y 9 0 0 (U tile3_1) (U tile3_8)
theorem tile3 : Aug 3 6 3 0 9 2 5 := (V (U tile3_9))

private theorem start6_1 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
private theorem start6_2 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
private theorem start6_3 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private theorem start6_4 : Aug 2 2 2 0 0 2 2 := X 0 0 0 start6_3 (V start6_3)
private theorem start6_5 : Aug 2 2 3 0 3 3 0 := two_two_three
private theorem start6_6 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U start6_4)) start6_5
private theorem start6_7 : Aug 2 3 5 1 5 4 0 := Y 4 1 0 (U start6_2) start6_6
private theorem start6_8 : Aug 3 3 5 1 5 7 0 := X 5 0 1 start6_1 start6_7
private theorem start6_9 : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
private theorem start6_10 : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
private theorem start6_11 : Aug 2 3 6 0 12 4 0 := X 12 0 0 start6_10 start6_10
private theorem start6_12 : Aug 3 3 6 0 4 12 1 := Y 12 0 0 (U start6_9) (U start6_11)
private theorem start6_13 : Aug 3 3 11 1 9 19 0 := Z 0 1 0 start6_8 start6_12
private theorem start6_14 : Aug 3 6 11 2 38 8 0 := Y 8 1 1 (U start6_13) (U start6_13)
theorem start6 : Aug 3 11 6 2 38 0 8 := (V start6_14)

private theorem tile6_1 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
private theorem tile6_2 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private theorem tile6_3 : Aug 2 2 3 0 3 3 0 := two_two_three
private theorem tile6_4 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U tile6_2)) (V tile6_3)
private theorem tile6_5 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U tile6_1) (U tile6_4)
private theorem tile6_6 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
private theorem tile6_7 : Aug 2 3 3 0 6 0 2 := X 6 0 0 tile6_6 tile6_6
private theorem tile6_8 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (U (V (U tile6_6))) (V (U tile6_7))
private theorem tile6_9 : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U tile6_5)) (V (U tile6_8))
private theorem tile6_10 : Aug 3 6 6 0 22 2 5 := Z 5 0 0 (V (U tile6_9)) (V (U tile6_9))
theorem tile6 : Aug 3 6 6 0 22 2 5 := tile6_10

end CriticalTensor.GapTransfers.HeadTiles

/- # Three rows for the first nonintegral shifted side

Write q=n+1. Begin with six columns carrying two samples, then
append q−2 triples, also with two samples apiece. Both blocks grow
along the middle axis in steps of six from the same width eleven.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace HeadTiles

theorem triple {q : ℕ} (hq : 2≤q) :
    Aug 3 (6*q-1) 3 2 (9*q-3) 0 (5*q-2) := by
  induction q,hq using Nat.le_induction with
  | base => exact start3
  | succ q h ih =>
    have h := split_second (β:=0) (r₁:=2) (r₂:=0) ih tile3
    rw [show 6*(q+1)-1=6*q-1+6 by omega,show 9*(q+1)-3=9*q-3+9 by omega,
      show 5*(q+1)-2=5*q-2+5 by omega]
    exact h

theorem initial {q : ℕ} (hq : 2≤q) :
    Aug 3 (6*q-1) 6 2 (22*q-6) 0 (5*q-2) := by
  induction q,hq using Nat.le_induction with
  | base => exact start6
  | succ q h ih =>
    have h := split_second (β:=0) (r₁:=2) (r₂:=0) ih tile6
    rw [show 6*(q+1)-1=6*q-1+6 by omega,show 22*(q+1)-6=22*q-6+22 by omega,
      show 5*(q+1)-2=5*q-2+5 by omega]
    exact h

theorem chain {q : ℕ} (hq : 2≤q) (j : ℕ) (hj : j≤q-2) :
    Aug 3 (6*q-1) (6+3*j) (2+2*j) (22*q-6+(9*q-3)*j) 0 (5*q-2-2*j) := by
  induction j with
  | zero => simpa using initial hq
  | succ j ih =>
    let g := 5*q-2-2*(j+1)
    have left := ih (by omega)
    have right := triple hq
    rw [show 5*q-2-2*j=g+2 by dsimp only [g];omega] at left
    rw [show 5*q-2=g+(2+2*j) by dsimp only [g];omega] at right
    have joined := split_third (γ:=g) (r₁:=2+2*j) (r₂:=2) left right
    rw [show 6+3*(j+1)=6+3*j+3 by omega,show 2+2*(j+1)=2+2*j+2 by omega,
      Nat.mul_succ (9*q-3),←Nat.add_assoc (22*q-6)]
    exact joined

end HeadTiles

theorem three_head {n : ℕ} (hn : 1≤n) : ThreeHead n := by
  let q:=n+1
  have hq : 2≤q := by omega
  have claim := HeadTiles.chain hq (q-2) le_rfl
  have count : 22*q-6+(9*q-3)*(q-2)=(3*q)*(3*q+1)-2-2*n := by
    have cancel := congrArg₂ (fun a b : ℕ => a*b)
      (show 9*q-3+3=9*q by omega) (show q-2+2=q by omega)
    rw [Nat.sub_sub]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [cancel,show 22*q-6+6=22*q by omega,
      show 9*q-3+3=9*q by omega,show q-2+2=q by omega,show q=n+1 from rfl]
  rw [count,show 6+3*(q-2)=3*q by omega,show 2+2*(q-2)=2*n by omega,
    show 5*q-2-2*(q-2)=3*q+2 by omega,show 6*q-1=2*(3*q)-1 by omega] at claim
  exact claim

end CriticalTensor.GapTransfers

/- # The remaining rank-one panels at shifted side three

Let w=3+e. Remove width-w panels on the first axis until the width
u lies between two and w+1. Four Vandermonde strips supply the
nonintegral part of the fiber ratio on each removed square panel.
The remainder grows by 4w middle coordinates when the first width
increases by w. There are only twelve starting pairs of widths.
All numerical split trees for these starts are verified below.
-/

namespace CriticalTensor.GapTransfers.ThreeEnds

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

private theorem tail1 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
private theorem tail2 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V tail1) tail1
private theorem tail3 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private theorem tail4 : Aug 2 2 3 0 3 3 0 := two_two_three
private theorem tail5 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U tail3)) (V tail4)
private theorem tail6 : Aug 2 3 6 0 9 4 1 := Z 1 0 0 tail2 (V tail5)
private theorem tail7 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private theorem tail8 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private theorem tail9 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U tail8) (U tail7)
private theorem tail10 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U tail7)) tail9
private theorem tail11 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U tail7))) (V (U tail7))
private theorem tail12 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U tail7)) tail11
private theorem tail13 : Aug 2 3 4 1 4 3 0 := Z 0 1 0 (V (U tail10)) (V (U tail12))
private theorem tail14 : Aug 2 3 7 1 10 4 0 := Z 0 0 1 tail2 tail13
private theorem tail15 : Aug 2 3 13 1 19 8 0 := Z 0 0 1 tail6 tail14
private theorem tail16 : Aug 2 3 12 0 18 8 1 := Z 1 0 0 tail6 tail6
private theorem tail17 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U tail1)) (V (U tail2))
private theorem tail18 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U tail3) tail10
private theorem tail19 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
private theorem tail20 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U tail19) (U tail5)
private theorem tail21 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U tail18)) (V (U tail20))
private theorem tail22 : Aug 3 3 8 1 9 11 0 := Z 0 0 1 (V (U tail17)) (U tail21)
private theorem tail23 : Aug 3 3 6 0 7 9 1 := Z 1 0 0 (U (V (U tail20))) (V (U tail17))
private theorem tail24 : Aug 3 3 9 0 10 14 1 := Z 1 0 0 (V (U tail20)) tail23
private theorem tail25 : Aug 3 3 17 1 19 25 0 := Z 0 1 0 tail22 tail24
private theorem tail26 : Aug 3 3 12 0 14 18 1 := Z 1 0 0 tail23 tail23
private theorem tail27 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
private theorem tail28 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V tail11)) (V tail11)
private theorem tail29 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private theorem tail30 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U tail29)) tail4
private theorem tail31 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V tail28) (V (U tail30))
private theorem tail32 : Aug 3 4 4 0 8 1 5 := X 8 0 0 tail27 tail31
private theorem tail33 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
private theorem tail34 : Aug 2 2 2 0 0 2 2 := X 0 0 0 tail29 (V tail29)
private theorem tail35 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U tail7)) tail34
private theorem tail36 : Aug 2 3 3 0 6 0 2 := Y 0 0 0 (U tail33) (U tail35)
private theorem tail37 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U tail2)) (V (U tail36))
private theorem tail38 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
private theorem tail39 : Aug 2 3 3 0 3 0 4 := Y 0 0 0 (U tail38) (U tail35)
private theorem tail40 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U tail5)) (V (U tail39))
private theorem tail41 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U tail37)) (V (U tail40))
private theorem tail42 : Aug 3 4 10 0 18 14 1 := Z 1 0 0 (V tail32) tail41
private theorem tail43 : Aug 2 3 4 1 0 3 2 := Z 2 1 0 (V tail10) (V tail35)
private theorem tail44 : Aug 3 4 5 1 6 8 0 := Z 0 1 0 (V (U tail43)) (V (U tail37))
private theorem tail45 : Aug 3 4 11 1 16 17 0 := Z 0 1 0 tail44 tail41
private theorem tail46 : Aug 3 4 21 1 34 31 0 := Z 0 0 1 tail42 tail45
private theorem tail47 : Aug 3 4 12 0 20 18 1 := Z 1 0 0 tail41 tail41
private theorem tail48 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
private theorem tail49 : Aug 2 2 3 0 2 3 1 := Z 1 0 0 (V (U tail48)) (V tail11)
private theorem tail50 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U tail29)) (V (U tail34))
private theorem tail51 : Aug 2 3 4 0 7 1 2 := Z 2 0 0 (V (U tail49)) (V (U tail50))
private theorem tail52 : Aug 2 4 7 0 15 5 1 := Z 1 0 0 (V tail51) (V tail31)
private theorem tail53 : Aug 2 2 4 1 0 3 1 := Z 1 1 0 tail9 tail34
private theorem tail54 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 tail11 tail34
private theorem tail55 : Aug 2 4 4 1 6 0 3 := Y 0 1 0 (U tail53) (U tail54)
private theorem tail56 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V tail11) (V tail11)
private theorem tail57 : Aug 2 2 2 0 0 0 4 := X 0 0 0 tail29 tail29
private theorem tail58 : Aug 2 2 4 0 2 6 0 := Z 0 0 0 (V tail57) (V (U tail34))
private theorem tail59 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U tail56)) (V (U tail58))
private theorem tail60 : Aug 2 4 8 1 16 5 0 := Z 0 1 0 (V tail55) (V tail59)
private theorem tail61 : Aug 2 4 15 1 31 10 0 := Z 0 0 1 tail52 tail60
private theorem tail62 : Aug 2 4 8 0 16 6 1 := Z 1 0 0 (V tail31) (V tail31)
private theorem tail63 : Aug 2 4 16 0 32 12 1 := Z 1 0 0 tail62 tail62
private theorem tail64 : Aug 1 3 4 0 1 4 0 := matrix_leaf (by decide)
private theorem tail65 : Aug 3 4 5 0 12 5 1 := Z 1 0 0 (V (U tail64)) (V tail32)
private theorem tail66 : Aug 3 4 9 0 20 10 1 := Z 1 0 0 (V tail32) tail65
private theorem tail67 : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U tail43)) (V tail32)
private theorem tail68 : Aug 3 4 10 1 19 12 0 := Z 0 0 1 (V tail32) tail67
private theorem tail69 : Aug 3 4 19 1 39 22 0 := Z 0 0 1 tail66 tail68
private theorem tail70 : Aug 3 4 8 0 16 10 1 := Z 1 0 0 (V tail32) (V tail32)
private theorem tail71 : Aug 3 4 16 0 32 20 1 := Z 1 0 0 tail70 tail70
private theorem tail72 : Aug 1 4 4 0 1 0 4 := matrix_leaf (by decide)
private theorem tail73 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 tail34 tail34
private theorem tail74 : Aug 2 4 4 0 8 0 4 := Y 0 0 0 (U tail73) (U tail73)
private theorem tail75 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U tail31)) (V (U tail74))
private theorem tail76 : Aug 4 4 5 0 8 11 1 := Z 1 0 0 (V (U tail72)) (U (V (U tail75)))
private theorem tail77 : Aug 2 4 4 1 0 3 3 := Y 3 1 0 tail53 tail73
private theorem tail78 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U tail77)) (V (U tail75))
private theorem tail79 : Aug 4 4 11 1 18 22 0 := Z 0 0 1 tail76 tail78
private theorem tail80 : Aug 2 4 4 0 6 1 4 := Y 1 0 0 (U tail54) (U tail54)
private theorem tail81 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
private theorem tail82 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V tail4) (V tail4)
private theorem tail83 : Aug 2 4 4 0 6 0 5 := Y 0 0 0 (U tail81) tail82
private theorem tail84 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U tail80) (U tail83)
private theorem tail85 : Aug 4 4 8 0 13 17 1 := Z 1 0 0 (V (U tail75)) (V (U tail84))
private theorem tail86 : Aug 4 4 12 0 20 25 1 := Z 1 0 0 (V (U tail75)) tail85
private theorem tail87 : Aug 4 4 23 1 38 47 0 := Z 0 1 0 tail79 tail86
private theorem tail88 : Aug 4 4 8 0 14 16 1 := Z 1 0 0 (V (U tail75)) (V (U tail75))
private theorem tail89 : Aug 4 4 16 0 28 32 1 := Z 1 0 0 tail88 tail88
private theorem tail90 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 tail34 tail12
private theorem tail91 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V tail4) tail5
private theorem tail92 : Aug 2 5 5 0 10 1 5 := Y 1 0 0 (U tail90) tail91
private theorem tail93 : Aug 2 2 5 0 0 5 2 := Z 2 0 0 tail34 tail35
private theorem tail94 : Aug 2 3 5 0 5 0 4 := Z 4 0 0 (V tail50) tail39
private theorem tail95 : Aug 2 5 5 0 10 0 6 := Y 0 0 0 (U tail93) tail94
private theorem tail96 : Aug 4 5 5 0 10 1 11 := X 10 0 0 tail92 tail95
private theorem tail97 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U tail74)) (V (U tail32))
private theorem tail98 : Aug 4 5 8 0 18 16 1 := Z 1 0 0 (V (U tail97)) (V (U tail97))
private theorem tail99 : Aug 4 5 13 0 28 27 1 := Z 1 0 0 (V tail96) tail98
private theorem tail100 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V tail73) (V tail43)
private theorem tail101 : Aug 4 5 7 1 14 14 0 := Z 0 1 0 (V (U tail100)) (V tail96)
private theorem tail102 : Aug 1 3 4 0 6 1 1 := matrix_leaf (by decide)
private theorem tail103 : Aug 3 3 4 0 1 6 4 := Y 6 0 0 (U tail102) (U tail82)
private theorem tail104 : Aug 3 4 5 0 1 7 6 := Z 6 0 0 (V (U tail82)) (V tail103)
private theorem tail105 : Aug 4 5 7 0 16 14 1 := Z 1 0 0 (V (U tail104)) (V (U tail97))
private theorem tail106 : Aug 4 5 14 1 30 28 0 := Z 0 1 0 tail101 tail105
private theorem tail107 : Aug 4 5 27 1 58 55 0 := Z 0 0 1 tail99 tail106
private theorem tail108 : Aug 4 5 16 0 36 32 1 := Z 1 0 0 tail98 tail98
private theorem tail109 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private theorem tail110 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U tail109) (U tail56)
private theorem tail111 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U tail58)) (V tail110)
private theorem tail112 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U tail34)) (V (U tail34))
private theorem tail113 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U tail12)) (V (U tail12))
private theorem tail114 : Aug 2 4 5 0 8 1 4 := Z 4 0 0 (V tail112) (V tail113)
private theorem tail115 : Aug 2 5 8 0 21 6 1 := Z 1 0 0 (V tail111) (V tail114)
private theorem tail116 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
private theorem tail117 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U tail116)) (V tail11)
private theorem tail118 : Aug 2 3 4 0 6 3 1 := Z 1 0 0 (V (U tail12)) (V (U tail117))
private theorem tail119 : Aug 2 4 5 0 11 1 3 := Z 3 0 0 (V (U tail30)) (V tail118)
private theorem tail120 : Aug 1 2 3 0 1 3 0 := matrix_leaf (by decide)
private theorem tail121 : Aug 2 3 3 1 5 0 1 := Y 0 0 1 (U tail120) (U tail10)
private theorem tail122 : Aug 2 3 5 1 9 0 1 := Z 1 0 1 (V (U tail50)) tail121
private theorem tail123 : Aug 2 5 5 1 13 0 3 := Y 0 0 1 (U tail90) tail122
private theorem tail124 : Aug 2 5 9 1 24 6 0 := Z 0 0 1 (V tail119) (V tail123)
private theorem tail125 : Aug 2 5 17 1 45 12 0 := Z 0 0 1 tail115 tail124
private theorem tail126 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V tail57) tail4
private theorem tail127 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U tail12)) tail2
private theorem tail128 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U tail126)) (V tail127)
private theorem tail129 : Aug 2 5 10 0 25 8 1 := Z 1 0 0 (V tail128) (V tail92)
private theorem tail130 : Aug 2 5 20 0 50 16 1 := Z 1 0 0 tail129 tail129
private theorem tail131 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U tail35)) (V (U tail35))
private theorem tail132 : Aug 1 3 3 0 1 0 3 := matrix_leaf (by decide)
private theorem tail133 : Aug 3 3 4 0 5 6 1 := Z 1 0 0 (V (U tail132)) (U (V (U tail20)))
private theorem tail134 : Aug 3 4 5 0 9 1 6 := Z 6 0 0 (V (U tail131)) (V tail133)
private theorem tail135 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U tail39)) (V tail20)
private theorem tail136 : Aug 3 5 6 0 18 6 1 := Z 1 0 0 (V (U tail135)) (V (U tail135))
private theorem tail137 : Aug 3 5 10 0 27 12 1 := Z 1 0 0 (V tail134) tail136
private theorem tail138 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
private theorem tail139 : Aug 3 5 5 0 15 1 5 := X 15 0 0 tail138 tail128
private theorem tail140 : Aug 3 3 3 1 0 2 5 := X 0 0 1 tail132 tail18
private theorem tail141 : Aug 3 3 5 1 0 4 5 := Z 5 0 1 (V (U tail36)) tail140
private theorem tail142 : Aug 3 5 6 1 13 8 0 := Z 0 1 0 (V (U tail141)) (V (U tail135))
private theorem tail143 : Aug 3 5 11 1 28 13 0 := Z 0 0 1 (V tail139) tail142
private theorem tail144 : Aug 3 5 21 1 55 25 0 := Z 0 0 1 tail137 tail143
private theorem tail145 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
private theorem tail146 : Aug 3 5 5 0 10 1 8 := X 10 0 0 tail145 tail92
private theorem tail147 : Aug 3 5 10 0 25 13 1 := Z 1 0 0 (V tail146) (V tail139)
private theorem tail148 : Aug 3 5 20 0 50 26 1 := Z 1 0 0 tail147 tail147
private theorem tail149 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V tail50) (V tail50)
private theorem tail150 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V tail149) (V tail82)
private theorem tail151 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U tail150) (U tail41)
private theorem tail152 : Aug 4 5 12 0 32 20 1 := Z 1 0 0 tail151 tail151
private theorem tail153 : Aug 3 3 4 1 0 3 5 := Z 5 1 0 (V (U tail121)) (V (U tail36))
private theorem tail154 : Aug 3 4 5 1 0 9 3 := Z 3 0 1 (V (U tail149)) (V tail153)
private theorem tail155 : Aug 1 4 4 0 9 0 2 := matrix_leaf (by decide)
private theorem tail156 : Aug 4 4 5 0 1 8 9 := Z 9 0 0 (V (U tail155)) tail84
private theorem tail157 : Aug 4 5 7 1 17 12 0 := Z 0 1 0 (V (U tail154)) (V (U tail156))
private theorem tail158 : Aug 4 5 13 1 33 22 0 := Z 0 0 1 tail151 tail157
private theorem tail159 : Aug 4 5 25 1 65 42 0 := Z 0 0 1 tail152 tail158
private theorem tail160 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U tail50)) tail36
private theorem tail161 : Aug 2 5 5 0 15 0 4 := Y 0 0 0 (U tail93) tail160
private theorem tail162 : Aug 4 5 5 0 15 1 7 := X 15 0 0 tail128 tail161
private theorem tail163 : Aug 4 5 10 0 25 18 1 := Z 1 0 0 (V tail162) (V tail96)
private theorem tail164 : Aug 4 5 20 0 50 36 1 := Z 1 0 0 tail163 tail163
private theorem tail165 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V tail35) tail18
private theorem tail166 : Aug 2 5 5 1 0 4 4 := Y 4 0 1 tail93 tail165
private theorem tail167 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U tail95) (U tail146)
private theorem tail168 : Aug 5 5 7 1 14 18 0 := Z 0 1 0 (V (U tail166)) (V (U tail167))
private theorem tail169 : Aug 1 5 5 0 1 0 5 := matrix_leaf (by decide)
private theorem tail170 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
private theorem tail171 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U tail170)) (V tail4)
private theorem tail172 : Aug 2 3 5 0 8 0 3 := Z 3 0 0 (V tail4) tail171
private theorem tail173 : Aug 2 5 6 0 13 7 0 := Z 0 0 0 (V tail94) (V tail172)
private theorem tail174 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U tail36)) tail17
private theorem tail175 : Aug 3 5 6 0 13 9 1 := Z 1 0 0 (V (U tail174)) (V (U tail135))
private theorem tail176 : Aug 5 5 6 0 13 16 1 := X 13 0 0 tail173 tail175
private theorem tail177 : Aug 5 5 7 0 16 18 1 := Z 1 0 0 (V (U tail169)) (U tail176)
private theorem tail178 : Aug 5 5 14 1 30 36 0 := Z 0 1 0 tail168 tail177
private theorem tail179 : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U tail161)) (V (U tail139))
private theorem tail180 : Aug 5 5 10 0 23 25 1 := Z 1 0 0 (U (V (U tail167))) (V (U tail179))
private theorem tail181 : Aug 5 5 15 0 33 39 1 := Z 1 0 0 (V (U tail167)) tail180
private theorem tail182 : Aug 5 5 29 1 63 75 0 := Z 0 1 0 tail178 tail181
private theorem tail183 : Aug 5 5 20 0 46 50 1 := Z 1 0 0 tail180 tail180
private theorem tail184 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V tail112) (V tail131)
private theorem tail185 : Aug 2 3 4 0 8 3 0 := Z 0 0 0 (V (U tail33)) (V tail171)
private theorem tail186 : Aug 2 4 5 0 13 0 3 := Z 3 0 0 (V (U tail30)) (V tail185)
private theorem tail187 : Aug 2 5 8 0 23 7 0 := Z 0 0 0 (V tail184) (V tail186)
private theorem tail188 : Aug 2 4 8 0 12 10 0 := Z 0 0 0 (V tail83) (V tail83)
private theorem tail189 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
private theorem tail190 : Aug 2 4 8 0 12 8 1 := Z 1 0 0 (V tail80) (V tail80)
private theorem tail191 : Aug 3 4 8 0 12 13 1 := X 12 0 0 tail189 tail190
private theorem tail192 : Aug 4 5 8 0 23 12 1 := Y 12 0 0 (U tail188) (U tail191)
private theorem tail193 : Aug 5 6 8 0 19 23 1 := Y 23 0 0 (U tail187) (U tail192)
private theorem tail194 : Aug 2 3 4 0 5 5 0 := Z 0 0 0 (V (U tail38)) (V tail171)
private theorem tail195 : Aug 2 4 5 0 8 0 5 := Z 5 0 0 (V tail30) (V tail194)
private theorem tail196 : Aug 2 5 8 0 18 9 0 := Z 0 0 0 (V tail195) (V tail184)
private theorem tail197 : Aug 5 6 8 0 25 18 1 := Y 18 0 0 (U tail196) (U tail98)
private theorem tail198 : Aug 5 6 16 0 44 41 1 := Z 1 0 0 tail193 tail197
private theorem tail199 : Aug 2 3 3 0 0 3 3 := Y 3 0 0 (U tail3) tail35
private theorem tail200 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V tail35) tail199
private theorem tail201 : Aug 2 5 6 1 0 5 4 := Z 4 1 0 (V tail165) (V tail200)
private theorem tail202 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V tail4) tail82
private theorem tail203 : Aug 2 6 6 0 18 0 6 := Y 0 0 0 tail202 tail202
private theorem tail204 : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
private theorem tail205 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 tail12 tail35
private theorem tail206 : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U tail30)) tail31
private theorem tail207 : Aug 2 6 6 0 18 1 5 := Y 1 0 0 (U tail205) tail206
private theorem tail208 : Aug 3 6 6 0 18 1 8 := X 18 0 0 tail204 tail207
private theorem tail209 : Aug 5 6 6 0 18 1 14 := X 18 0 0 tail203 tail208
private theorem tail210 : Aug 5 6 8 1 23 18 0 := Z 0 1 0 (V (U tail201)) (V tail209)
private theorem tail211 : Aug 2 4 6 0 9 0 5 := Z 5 0 0 (V tail30) tail83
private theorem tail212 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U tail35)) (V tail39)
private theorem tail213 : Aug 2 5 6 0 12 0 6 := Z 6 0 0 (V tail212) (V tail212)
private theorem tail214 : Aug 2 6 9 0 21 11 0 := Z 0 0 0 (V tail211) (V tail213)
private theorem tail215 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
private theorem tail216 : Aug 3 3 3 0 0 3 6 := X 0 0 0 tail215 tail199
private theorem tail217 : Aug 3 3 6 0 1 5 6 := Z 6 0 0 tail17 tail216
private theorem tail218 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V tail20) (V tail216)
private theorem tail219 : Aug 3 6 6 0 16 1 9 := Y 1 0 0 (U tail217) (U tail218)
private theorem tail220 : Aug 3 6 9 0 21 15 1 := Z 1 0 0 (V (U tail217)) (V tail219)
private theorem tail221 : Aug 5 6 9 0 21 26 1 := X 21 0 0 tail214 tail220
private theorem tail222 : Aug 5 6 17 1 44 44 0 := Z 0 1 0 tail210 tail221
private theorem tail223 : Aug 5 6 33 1 88 85 0 := Z 0 0 1 tail198 tail222
private theorem tail224 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U tail39)) (V tail216)
private theorem tail225 : Aug 3 5 5 0 15 0 6 := Y 0 0 0 (U tail200) (U tail224)
private theorem tail226 : Aug 5 5 6 0 1 11 15 := Z 15 0 0 (V (U tail139)) (V (U tail225))
private theorem tail227 : Aug 3 3 5 0 0 5 6 := Z 6 0 0 (V (U tail36)) tail216
private theorem tail228 : Aug 3 5 5 0 10 0 9 := Y 0 0 0 (U tail200) (U tail227)
private theorem tail229 : Aug 5 5 6 0 1 17 10 := Z 10 0 0 (V (U tail146)) (V (U tail228))
private theorem tail230 : Aug 5 6 10 0 28 25 1 := Z 1 0 0 (V (U tail226)) (V (U tail229))
private theorem tail231 : Aug 5 6 20 0 56 50 1 := Z 1 0 0 tail230 tail230

/-- The first width u is chosen between two and w+1. -/
def Head (u w : ℕ) : Prop :=
  let c := 2*u+w
  Aug u (2*c-1) w 1 (w*(c+1)-5) 0 ((c-2)*u-2)

/-- Increasing the original first dimension by w adds 4w layers. -/
def Tile (u w : ℕ) : Prop := Aug u (4*w) w 0 (2*w*w) 1 (2*w*u-4)

theorem seeds {u w : ℕ} (hw : 3 ≤ w) (hw' : w ≤ 5)
    (hu : 2 ≤ u) (size : u ≤ w+1) : Head u w ∧ Tile u w := by
  rcases (show w=3 ∨ w=4 ∨ w=5 by omega) with rfl|rfl|rfl
  · rcases (show u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl
    · exact ⟨(V tail15),(V tail16)⟩
    · exact ⟨(V (U tail25)),(V (U tail26))⟩
    · exact ⟨(V (U tail46)),(V (U tail47))⟩
  · rcases (show u=2 ∨ u=3 ∨ u=4 ∨ u=5 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨(V tail61),(V tail63)⟩
    · exact ⟨(V tail69),(V tail71)⟩
    · exact ⟨(V (U tail87)),(V (U tail89))⟩
    · exact ⟨(V (U tail107)),(V (U tail108))⟩
  · rcases (show u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨(V tail125),(V tail130)⟩
    · exact ⟨(V tail144),(V tail148)⟩
    · exact ⟨(V tail159),(V tail164)⟩
    · exact ⟨(V (U tail182)),(V (U tail183))⟩
    · exact ⟨(V (U tail223)),(V (U tail231))⟩

end CriticalTensor.GapTransfers.ThreeEnds

namespace CriticalTensor.GapTransfers.ThreeEnds

open CriticalAugmented

/-- Four copies of the Vandermonde strip, together with pure layers,
supply the fixed remainder of four in the two complementary counts. -/
theorem square {w C : ℕ} (hw : 3 ≤ w) (hc : 7 ≤ C) :
    Aug w (2*C-1) w 0 (w*(C+1)-4) 0 ((C-2)*w+4) := by
  have p := vandermonde_strip (by omega : 1 ≤ w)
  have q := split_second (β:=0) (r₁:=0) (r₂:=0) p p
  have four := split_second (β:=0) (r₁:=0) (r₂:=0) q q
  have left : Aug w (C-7) w 0 ((C-7)*w) 0 0 := ShiftThree.pure_layers (by omega)
  have right : Aug w (C-6) w 0 0 0 ((C-6)*w) := swap_first_second
    (swap_last_two (swap_first_second (ShiftThree.pure_layers (by omega))))
  have joined := split_second (β:=0) (r₁:=0) (r₂:=0) four left
  have result := split_second (β:=0) (r₁:=0) (r₂:=0) joined right
  have width : 3+3+(3+3)+(C-7)+(C-6)=2*C-1 := by omega
  have first : 2*w-1+(2*w-1)+(2*w-1+(2*w-1))+(C-7)*w+0=w*(C+1)-4 := by
    have h := congrArg (·*w) (show C-7+7=C by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add w C 1,Nat.mul_comm w C,Nat.mul_one]
    omega
  have last : w+1+(w+1)+(w+1+(w+1))+0+(C-6)*w=(C-2)*w+4 := by
    rw [show C-2=C-6+4 by omega,Nat.add_mul]
    omega
  rwa [width,first,last] at result

/-- Repeating an empty panel leaves its first-axis fibers unchanged. -/
private theorem stack {C b H r α γ w : ℕ} (copies : ℕ)
    (start : Aug H b C r α 0 γ)
    (panel : Aug C b C 0 (α+r) 0 w) :
    Aug (H+copies*C) b C r α 0 (γ+copies*w) := by
  induction copies with
  | zero => simpa using start
  | succ t ih =>
    rw [Nat.succ_mul t C, Nat.succ_mul t w,← Nat.add_assoc,← Nat.add_assoc]
    exact split_first (α:=α) (r₁:=r) (r₂:=0) ih panel

private theorem middle {u w : ℕ} (base : Head u w) (tile : Tile u w) (j : ℕ) :
    let c := 2*u+w
    Aug u (2*c-1+j*(4*w)) w 1 (w*(c+1)-5+j*(2*w*w)) 0
      ((c-2)*u-2+j*(2*w*u-4)) := by
  intro c
  induction j with
  | zero => simpa [Head,c] using base
  | succ j ih =>
    have add := split_second (β:=0) (r₁:=1) (r₂:=0) ih tile
    simpa only [Nat.succ_mul j,← Nat.add_assoc] using add

/-- The residue u is always between two and w+1, so a fixed finite
collection of heads and tiles covers every g. -/
theorem all {g w : ℕ} (hg : 2 ≤ g) (hw : 3 ≤ w) (hw' : w ≤ 5) :
    let C := 2*g+w
    Aug g (2*C-1) w 1 (w*(C+1)-5) 0 ((C-2)*g-2) := by
  intro C
  let j := (g-2)/w
  let u := (g-2)%w+2
  let c := 2*u+w
  have large : (g-2)%w<w := Nat.mod_lt _ (by omega)
  have small : 2 ≤ u ∧ u ≤ w+1 := by dsimp [u];omega
  have shape : u+j*w=g := by
    have decomp := Nat.mod_add_div (g-2) w
    dsimp [u,j]
    rw [Nat.mul_comm ((g-2)/w) w]
    omega
  have cn : 7 ≤ c := by dsimp [c];omega
  have Cn : 7 ≤ C := by dsimp [C];omega
  have eq : C=c+2*j*w := by dsimp [C,c]; rw [← shape]; ring
  obtain ⟨base,tile⟩ := seeds hw hw' small.1 small.2
  have first := middle base tile j
  dsimp only at first
  have dim : 2*c-1+j*(4*w)=2*C-1 := by
    have h : j*(4*w)=2*(2*j*w) := by ring
    omega
  have cost : w*(c+1)-5+j*(2*w*w)=w*(C+1)-5 := by
    have pos : 5 ≤ w*(c+1) := le_trans (by omega : 5 ≤ c+1)
      (Nat.le_mul_of_pos_left _ (by omega))
    have h : w*(C+1) = w*(c+1)+j*(2*w*w) := by rw [eq];ring
    omega
  change Aug u (2*c-1+j*(4*w)) w 1 (w*(c+1)-5+j*(2*w*w)) 0
    ((c-2)*u-2+j*(2*w*u-4)) at first
  rw [dim,cost] at first
  have panel := square hw Cn
  have enough : 5 ≤ w*(C+1) := le_trans (by omega : 5 ≤ C+1)
    (Nat.le_mul_of_pos_left _ (by omega))
  rw [show w*(C+1)-4=w*(C+1)-5+1 by omega] at panel
  have result := stack j first panel
  have final : (c-2)*u-2+j*(2*w*u-4)+j*((C-2)*w+4)=(C-2)*g-2 := by
    have h₁ : 4 ≤ 2*w*u := le_trans (by omega : 4 ≤ 2*w)
      (Nat.le_mul_of_pos_right _ (by omega))
    have h₂ : 2 ≤ (c-2)*u := le_trans (by omega : 2 ≤ c-2)
      (Nat.le_mul_of_pos_right _ (by omega))
    have triple : (C-2)*g=(c-2)*u+j*(2*w*u+(C-2)*w) := by
      rw [← shape, Nat.mul_add,show C-2=c-2+2*j*w by omega]
      ring
    rw [triple,Nat.add_assoc,← Nat.mul_add j,show 2*w*u-4+((C-2)*w+4)=2*w*u+(C-2)*w by omega]
    omega
  rwa [final,shape] at result

end CriticalTensor.GapTransfers.ThreeEnds

namespace CriticalTensor.GapTransfers

theorem three_tail {g e : ℕ} (hg : 2 ≤ g) (he : e ≤ 2) : ThreeTail g e := by
  have fit := ThreeEnds.all (g:=g) (w:=3+e) hg (by omega) (by omega)
  unfold ThreeTail
  rw [Nat.add_assoc (2*g) 3 e]
  exact fit

end CriticalTensor.GapTransfers

/- # Propagation along the third row of a deficit level

For a=2d+3 the least compatible width u satisfies 3u=d(4d+1)
or 3u=d(4d+1)+4. The first alternative is integral. The second
has two extra points and occurs exactly when d is 1 modulo 3.
Further widths differ by two, with rank increment a.
-/

namespace CriticalTensor.GapTransfers

open CriticalTensor.RectTail

private theorem third_balance (d b : ℕ) :
    let a := 2*d+3
    let c := b+(a-3)
    a*b+d*(4*d+1)=2*(c*d)+d+3*b := by
  intro a c
  rw [show c=b+2*d by dsimp only [a,c];omega]
  dsimp only [a]
  ring

private theorem third_parity (d : ℕ) : (d*(4*d+1))%2=d%2 := by
  rw [Nat.mul_mod,show (4*d+1)%2=1 by omega,mul_one]
  omega

/-- The surplus above the integral rank is half the width excess. -/
theorem third_rank (d b : ℕ) (hd : 10 ≤ d) (par : b%2=d%2)
    (width : d*(4*d+1) ≤ 3*b) :
    let a := 2*d+3
    let c := b+(a-3)
    rank a b (a-3)=c*d+(3*b-d*(4*d+1))/2 := by
  intro a c
  let e := (3*b-d*(4*d+1))/2
  have side : c=b+2*d := by dsimp only [a,c];omega
  have den : a+b+c-2=2*c+1 := by dsimp only [a];omega
  have balance : a*b+d*(4*d+1)=2*(c*d)+d+3*b := third_balance d b
  have area : a*b=2*(c*d+e)+d := by
    have := third_parity d
    dsimp only [e]
    omega
  have cost : (2*c+1)*(c*d+e)=a*b*c+e := by rw [area];ring
  have pos : 0 < 2*c+1 := by omega
  have small : e<2*c+1 := by dsimp only [e];omega
  change a*b*c ⌈/⌉ (a+b+c-2) = c*d+e
  rw [den]
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by omega))
  by_contra! bad
  have fit : a*b*c ≤ (2*c+1)*(a*b*c ⌈/⌉ (2*c+1)) :=
    (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have short := Nat.mul_le_mul_left (2*c+1) (Nat.succ_le_of_lt bad)
  rw [Nat.mul_succ] at short
  omega

/-- Exact membership in the third row, for either parity of d. -/
theorem third_level (d b : ℕ) (hd : 10 ≤ d) :
    let a := 2*d+3
    (a ≤ b ∧ a*b-2*rank a b (a-3)=d) ↔ b%2=d%2 ∧ d*(4*d+1) ≤ 3*b := by
  intro a
  let c := b+(a-3)
  let r := rank a b (a-3)
  have balance : a*b+d*(4*d+1)=2*(c*d)+d+3*b := third_balance d b
  change (a ≤ b ∧ a*b-2*r=d) ↔ _
  constructor
  · rintro ⟨ab,deficit⟩
    have den : a+b+c-2=2*c+1 := by dsimp only [a,c];omega
    have fit : a*b*c ≤ (a+b+c-2)*r :=
      (ceilDiv_le_iff_le_mul (by omega : 0<a+b+c-2)).mp le_rfl
    rw [den] at fit
    have area : a*b=2*r+d := by omega
    have low : c*d ≤ r := by nlinarith only [fit,congrArg (·*c) area]
    have mod : (a*b)%2=d%2 := by omega
    rw [Nat.mul_mod,show a%2=1 by dsimp only [a];omega,one_mul] at mod
    omega
  · rintro ⟨par,width⟩
    have price : r=c*d+(3*b-d*(4*d+1))/2 := third_rank d b hd par width
    have big := Nat.mul_le_mul_left d (show 10≤4*d+1 by omega)
    have := third_parity d
    dsimp only [a] at *
    omega

def third_start (d : ℕ) := (d*(4*d+1) + if d%3=1 then 4 else 0)/3

theorem third_start_spec (d : ℕ) :
    3*third_start d=d*(4*d+1)+(if d%3=1 then 4 else 0) ∧ third_start d%2=d%2 := by
  have rem : (d*(4*d+1))%3 = if d%3=1 then 2 else 0 := by
    rw [Nat.mul_mod]
    rcases (show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega) with h|h|h
    · rw [h,zero_mul];decide
    · rw [h,one_mul,if_pos rfl];omega
    · rw [h,show (4*d+1)%3=0 by omega,mul_zero];decide
  have := third_parity d
  unfold third_start
  split_ifs at * <;> omega

theorem third_width_iff (d b : ℕ) :
    (b%2=d%2 ∧ d*(4*d+1) ≤ 3*b) ↔ ∃ t : ℕ, b=third_start d+2*t := by
  obtain ⟨start,par⟩ := third_start_spec d
  constructor
  · rintro ⟨same,width⟩
    exact ⟨(b-third_start d)/2,by split at start <;> omega⟩
  · rintro ⟨t,rfl⟩
    split at start <;> omega

/-- Only the surplus-two start requires an additional witness. -/
theorem third_rows_from_seed (d b : ℕ) (hd : 10 ≤ d) (par : b%2=d%2)
    (width : d*(4*d+1) ≤ 3*b)
    (seed : ∀ y : ℕ, 3*y+5*d=4*d*d+4 →
      Spans (2*d+3) (2*d+y) (4*d+y) (d*(4*d+y)+2)) :
    let a := 2*d+3
    let c := b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  intro a c
  let u := third_start d
  obtain ⟨start,up⟩ := third_start_spec d
  change 3*u=d*(4*d+1)+(if d%3=1 then 4 else 0) at start
  change u%2=d%2 at up
  have low : d*(4*d+1) ≤ 3*u := by omega
  have au : a≤u := ((third_level d u hd).mpr ⟨up,low⟩).1
  obtain ⟨t,step⟩ := (third_width_iff d b).mp ⟨par,width⟩
  change b=u+2*t at step
  have price : rank a u (a-3)=(u+(a-3))*d+(3*u-d*(4*d+1))/2 :=
    third_rank d u hd up low
  have initial : Spans a u (u+(a-3)) (rank a u (a-3)) := by
    split at start
    · let y := u-2*d
      have area : 3*y+5*d=4*d*d+4 := by
        rw [Nat.mul_add d,Nat.mul_one,show d*(4*d)=4*d*d by ring] at start
        dsimp only [y,a] at *
        omega
      have hit := seed y area
      rw [show 2*d+y=u by dsimp only [y,a] at *;omega,
        show 4*d+y=u+(a-3) by dsimp only [y,a] at *;omega,Nat.mul_comm d] at hit
      rw [price,show (3*u-d*(4*d+1))/2=2 by omega]
      exact hit
    · apply gap_multiple (a:=a) (b:=u) (by dsimp only [a];omega) au
      exact ⟨d,by rw [price,show (3*u-d*(4*d+1))/2=0 by omega,Nat.add_zero]⟩
  have grown := Gap.grow (a:=a) (b:=u) (by dsimp only [a];omega) au initial t
  have next : rank a b (a-3)=rank a u (a-3)+a*t := by
    have lhs : rank a b (a-3)=(b+(a-3))*d+(3*b-d*(4*d+1))/2 :=
      third_rank d b hd par width
    rw [lhs,price,show b+(a-3)=u+(a-3)+2*t by omega,
      show (3*b-d*(4*d+1))/2=(3*u-d*(4*d+1))/2+3*t by omega]
    dsimp only [a]
    ring
  change Spans a b (b+(a-3)) (rank a b (a-3))
  rw [next,step]
  exact grown

end CriticalTensor.GapTransfers

/- # The third shifted row at every deficit from ten onwards

Only d congruent to one modulo three has a nonintegral initial
rectangle. The balanced split into two pieces of excess at most
two uses a three-row head and a one-sample tail on each side.
The remaining starting widths are integral. -/

namespace CriticalTensor.GapTransfers

theorem full_three {n e : ℕ} (hn : 2≤n) (he : e≤2) (par : n%2=e%2) :
    LinearThree n e :=
  three_parts hn he par (three_head (by omega)) (three_tail (by omega) he)

theorem third_seed {d y : ℕ} (hd : 10≤d) (area : 3*y+5*d=4*d*d+4) :
    Spans (2*d+3) (2*d+y) (4*d+y) (d*(4*d+y)+2) := by
  have id : 3*(2*d+y)=d*(4*d+1)+4 := by nlinarith only [area]
  have residue : d%3=1 := by
    by_contra bad
    have start := (third_start_spec d).1
    rw [if_neg bad] at start
    omega
  apply of_linear_three (n:=d/3) hd (by omega) area
  intro e he par
  exact full_three (by omega) he par

theorem all_third_rows (d b : ℕ) (hd : 10≤d) (par : b%2=d%2)
    (width : d*(4*d+1)≤3*b) :
    let a:=2*d+3
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) :=
  third_rows_from_seed d b hd par width (fun _ area => third_seed hd area)

theorem third25 : Spans 53 843 893 22327 :=
  third_seed (d:=25) (y:=793) (by decide) (by decide)

theorem third28 : Spans 59 1056 1112 31138 :=
  third_seed (d:=28) (y:=1000) (by decide) (by decide)

end CriticalTensor.GapTransfers

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro d b hd par width
  exact CriticalTensor.GapTransfers.all_third_rows d b (by omega) par width
