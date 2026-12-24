import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R3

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

/- # Two remaining starts through first dimension 65 -/

namespace Window65.Trees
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
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@A 1
abbrev f:=@E 0
abbrev g:=@F 0
abbrev h:=@A 2
abbrev i:=@A 3
abbrev j:=@C 3
abbrev k:=@H 0
abbrev l:=@C 2
abbrev m:=@G 0
abbrev n:=@C 1
abbrev o:=@D 1
abbrev p:=@B 15
abbrev q:=@O 0
abbrev r:=@B 3
abbrev s:=@C 4
abbrev t:=@D 3
abbrev u:=@D 2
abbrev v:=@L 0
abbrev w:=@S 0
abbrev x:=@E 3
abbrev y:=@B 2
abbrev z:=@E 2
abbrev W:=@B 13

abbrev wD:=mz 8 30 5
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev bD:=g aC aC
abbrev aY:=m aC bD
abbrev gR:=a aY aY
abbrev bE:=m aC gR
abbrev wE:=a bE bE
abbrev aZ:=m aC wE
abbrev wF:=mz 5 30 3
abbrev wG:=d aZ (b wF wF)
abbrev wH:=mz 16 30 9
abbrev wI:=my 30 32 16
abbrev bS:=a (g (d (b wD wD) wG) (b wH wH)) (b wI wI)
abbrev a6:=mr 2 3
abbrev aJ:=mz 2 3 1
abbrev cF:=c a6 aJ
abbrev eQ:=m cF aY
abbrev aH:=b (mz 3 8 3) (my 3 8 8)
abbrev bT:=a eQ aH
abbrev aN:=w aJ aC
abbrev aK:=k aJ aN
abbrev l3:=a aK aK
abbrev cG:=a l3 l3
abbrev l4:=a bT cG
abbrev wJ:=my 4 32 9
abbrev bU:=mz 2 2 1
abbrev a0:=c aJ aJ
abbrev gS:=Z 2 0 0 (U (V (U bU))) a0
abbrev eR:=q a0 a0
abbrev c9:=mz 2 6 1
abbrev aW:=my 2 6 3
abbrev cH:=c c9 aW
abbrev dA:=Y 3 0 0 eR (U cH)
abbrev dB:=my 2 4 3
abbrev dC:=f dB aK
abbrev cI:=a dC dC
abbrev bF:=mr 2 8
abbrev gT:=mz 2 8 1
abbrev aD:=c gT gT
abbrev cJ:=q (c bF gT) aD
abbrev wK:=l (a (m gS dA) cI) (n cJ cJ)
abbrev bG:=mr 2 4
abbrev dD:=mz 2 4 1
abbrev gU:=c bG dD
abbrev aI:=c dD dD
abbrev a7:=q gU aI
abbrev wL:=o (my 2 8 6) a7
abbrev wM:=mz 3 8 1
abbrev wN:=b wM wM
abbrev l5:=mz 4 16 1
abbrev wO:=my 4 16 4
abbrev l6:=q a0 aI
abbrev wP:=c l6 l6
abbrev l7:=g wP wP
abbrev wQ:=a l7 l7
abbrev wR:=mr 2 2
abbrev eS:=mz 2 2 2
abbrev cK:=X 0 0 0 eS (V eS)
abbrev aR:=Z 2 0 0 (U (V (U bU))) cK
abbrev aS:=k wR aR
abbrev gV:=Z 2 0 0 (U (V (U bU))) (V (U bU))
abbrev l8:=Z 1 0 0 (U (V gV)) (V gV)
abbrev l9:=d aS l8
abbrev wS:=q cK a0
abbrev dE:=T 0 a0 wS
abbrev wT:=d (a l9 dC) (d dE dE)
abbrev wU:=e wT wT
abbrev mA:=my 2 6 5
abbrev bV:=k aJ bD
abbrev wV:=k a6 bV
abbrev wW:=my 4 6 1
abbrev cL:=v aR aR
abbrev bH:=a cL cL
abbrev cM:=my 2 4 2
abbrev bW:=c dD cM
abbrev wX:=c dB bW
abbrev wY:=g wX wX
abbrev wZ:=g wY wY
abbrev w0:=a (a (g (E 1 mA wV) (b wW wW)) (d bH bH)) (a wZ wZ)
abbrev w1:=my 3 64 19
abbrev w2:=b w1 w1
abbrev gW:=b (C 5 (A 5 (s (d l4 (b wJ wJ)) (h wK wK)) (s (a (d (a wL wN) (b l5 wO)) wQ) (h wU wU))) (j (e w0 w0) (j w2 (d (e (e bT bT) l4) w2)))) bS
abbrev mB:=p bS gW
abbrev mC:=p bS mB
abbrev gX:=p bS mC
abbrev eT:=my 19 32 15
abbrev mD:=b eT eT
abbrev w3:=b eT mD
abbrev w4:=b eT (b w3 w3)
abbrev mE:=b eT (b w4 w4)
abbrev w5:=g mE mE
abbrev w6:=b (mz 15 38 15) (my 15 38 38)
abbrev gY:=b w6 w6
abbrev w7:=b gY gY
abbrev aA:=a bD bD
abbrev aB:=a aA aA
abbrev dF:=m aC aB
abbrev bI:=m aC aA
abbrev dG:=a dF (a bI bI)
abbrev w8:=f dG (c dG dG)
abbrev w9:=f dG (d w8 w8)
abbrev eU:=mz 16 19 7
abbrev eV:=b eU (b eU eU)
abbrev xA:=b eU (b eV eV)
abbrev xB:=b eU (b xA xA)
abbrev xC:=a xB xB
abbrev xD:=p bS (p bS gX)
abbrev xE:=p gX gX
abbrev dH:=my 15 16 9
abbrev mF:=b dH (b dH dH)
abbrev xF:=g mF mF
abbrev xG:=f aZ (c aZ aZ)
abbrev dI:=b (mz 3 30 3) (my 3 30 30)
abbrev xH:=c dI dI
abbrev gZ:=c xH xH
abbrev xI:=c gZ gZ
abbrev mG:=my 30 32 17
abbrev mH:=b mG (b mG mG)
abbrev mI:=b mH mH
abbrev xJ:=mz 32 38 16
abbrev bX:=w a6 aC
abbrev mJ:=mz 3 6 1
abbrev mK:=b mJ (my 3 6 2)
abbrev eW:=b (mz 3 9 1) (my 3 9 3)
abbrev aO:=mz 2 5 1
abbrev a1:=c aO aO
abbrev g0:=q aI a1
abbrev xK:=c g0 g0
abbrev mL:=T 0 cK cK
abbrev aP:=d mL mL
abbrev mM:=mz 4 5 1
abbrev g1:=b mM mM
abbrev xL:=m aP g1
abbrev g2:=d xL xL
abbrev xM:=g g2 g2
abbrev dJ:=mr 2 5
abbrev mN:=c dJ aO
abbrev g3:=q mN a1
abbrev mO:=mz 2 10 1
abbrev bY:=my 2 10 5
abbrev bZ:=c mO bY
abbrev xN:=c g3 bZ
abbrev xO:=a (g (d xN (b (my 4 10 5) (mz 4 10 2))) (b (my 8 10 5) (mz 8 10 4))) (b (mz 10 16 5) (my 10 16 8))
abbrev mP:=mz 4 38 2
abbrev xP:=b mP mP
abbrev xQ:=c xP xP
abbrev g4:=c xQ xQ
abbrev xR:=d g4 g4
abbrev xS:=d xR xR
abbrev mQ:=mz 8 9 3
abbrev xT:=b mQ mQ
abbrev a2:=k cK aC
abbrev bJ:=f aO a2
abbrev mR:=f aO bJ
abbrev eX:=w aO mR
abbrev xU:=my 5 8 3
abbrev dK:=b xU xU
abbrev xV:=e xT (g (m (f dJ a1) eX) dK)
abbrev xW:=n xV xV
abbrev xX:=F 2 xW xW
abbrev mS:=F 4 xX xX
abbrev xY:=b (mz 5 38 5) (my 5 38 38)
abbrev xZ:=b xY xY
abbrev x0:=c xZ xZ
abbrev x1:=d x0 x0
abbrev x2:=d x1 x1
abbrev x3:=b (mz 9 38 9) (my 9 38 38)
abbrev x4:=b x3 x3
abbrev x5:=b x4 x4
abbrev x6:=c x5 x5
abbrev x7:=b (b mS x2) (d x6 x6)
abbrev eY:=my 31 32 17
abbrev mT:=b eY eY
abbrev mU:=b mT mT
abbrev mV:=my 15 32 15
abbrev mW:=b mV mV
abbrev x8:=w bG cL
abbrev g5:=a x8 aP
abbrev x9:=mz 3 4 1
abbrev b0:=d a2 a2
abbrev mX:=m (b x9 x9) b0
abbrev eZ:=w cM cL
abbrev g6:=a eZ eZ
abbrev e0:=d g6 g6
abbrev yA:=a e0 e0
abbrev yB:=d (a (d g5 cI) (g mX mX)) yA
abbrev yC:=F 1 yB yB
abbrev yD:=b (l mW yC) (b eY mT)
abbrev g7:=v aN aN
abbrev mY:=o a6 a6
abbrev e1:=z a6 mY
abbrev mZ:=L 3 aN e1
abbrev m0:=S 3 bD mZ
abbrev m1:=c aA aA
abbrev m2:=c aB aB
abbrev yE:=my 3 32 17
abbrev yF:=b yE yE
abbrev m3:=my 8 32 15
abbrev yG:=b (C 5 (b mV (b mW mW)) (r yC (d (d (a (a (G 3 g7 m0) m1) m2) (c yF yF)) (b m3 (b m3 m3))))) (b eY mU)
abbrev yH:=A 14 (B 8 (B 8 (b (r xJ (F 2 (g (d (d (E 1 (my 2 18 14) (a (m bX mK) eW)) (a xK xK)) (a g2 g2)) (g xM xM)) (n xO xO))) xS) (b (B 8 xJ mS) x2)) x7) (L 10 (B 4 (b eY (b mU mU)) (y yD yD)) (B 5 yG yG))
abbrev yI:=A 33 yH yH
abbrev g8:=mz 8 31 5
abbrev g9:=b g8 g8
abbrev yJ:=mz 3 7 1
abbrev cN:=my 2 8 4
abbrev yK:=f cN aD
abbrev m4:=my 4 16 8
abbrev m5:=mz 4 16 2
abbrev dL:=q cK a1
abbrev aE:=q dL aD
abbrev cO:=q aS aI
abbrev cP:=q cO aD
abbrev yL:=T 1 aE cP
abbrev yM:=y g9 (l (a (f (my 2 15 11) (a (b yJ yJ) yK)) (b m4 m5)) (n yL yL))
abbrev e2:=b g8 (b g9 g9)
abbrev yN:=d e2 e2
abbrev yO:=c e2 e2
abbrev yP:=c yO yO
abbrev yQ:=c (b (l yM yM) yN) yP
abbrev yR:=F 4 yQ yQ
abbrev hA:=b g8 g9
abbrev yS:=a hA hA
abbrev yT:=d yS yS
abbrev dM:=mz 3 3 1
abbrev m6:=mz 3 3 3
abbrev m7:=X 0 0 0 (V m6) m6
abbrev hB:=b m6 m7
abbrev yU:=b dM dM
abbrev m8:=v yU yU
abbrev m9:=a m8 m8
abbrev yV:=a (q (Z 6 0 0 (U (V (U dM))) (a hB hB)) m9) (a m9 m9)
abbrev yW:=a yV yV
abbrev a3:=b (mz 3 15 3) (my 3 15 15)
abbrev aL:=k aJ aK
abbrev e3:=a (f a6 a0) aL
abbrev nA:=e e3 e3
abbrev nB:=m cF aL
abbrev yX:=a nB aH
abbrev aF:=b (mz 3 16 3) (my 3 16 16)
abbrev nC:=a yX aF
abbrev dN:=b (mz 3 5 3) (my 3 5 5)
abbrev hC:=m aC dN
abbrev cQ:=b (mz 3 17 3) (my 3 17 17)
abbrev e4:=a (a hC hC) cQ
abbrev yY:=c e4 e4
abbrev yZ:=d yY yY
abbrev y0:=mz 16 31 10
abbrev y1:=mz 8 15 4
abbrev bK:=g aK aK
abbrev y2:=g bK bK
abbrev y3:=e (b y1 y1) (f cJ (a y2 y2))
abbrev y4:=n y3 y3
abbrev y5:=b hA hA
abbrev y6:=b (y (b y0 y0) y4) (d y5 y5)
abbrev hD:=c a3 a3
abbrev y7:=d hD hD
abbrev y8:=g y7 y7
abbrev bL:=H 3 aJ e1
abbrev hE:=a bL aK
abbrev y9:=r (my 3 8 6) hE
abbrev nD:=a g7 g7
abbrev zA:=a y9 nD
abbrev hF:=b (mz 3 6 3) (my 3 6 6)
abbrev dO:=m aC hF
abbrev zB:=c dO dO
abbrev zC:=d zB zB
abbrev zD:=c (b (r y4 (G 3 y8 (g (d (x (my 3 16 8) zA) m2) (g zC zC)))) yN) yP
abbrev zE:=mz 16 31 8
abbrev zF:=my 2 6 1
abbrev zG:=c zF zF
abbrev zH:=my 2 6 0
abbrev zI:=c zH zH
abbrev hG:=a aC zI
abbrev a8:=a zG hG
abbrev hH:=c a8 aE
abbrev dP:=k a6 aN
abbrev nE:=E 1 dB dP
abbrev e5:=mz 4 4 1
abbrev dQ:=b e5 e5
abbrev zJ:=m nE dQ
abbrev dR:=g aP aP
abbrev zK:=e hH (a zJ dR)
abbrev zL:=n zK zK
abbrev nF:=b (mz 5 31 5) (my 5 31 31)
abbrev zM:=b nF nF
abbrev hI:=c zM zM
abbrev hJ:=d hI hI
abbrev zN:=c hI hI
abbrev zO:=c zN zN
abbrev hK:=c (b (B 4 (b zE zE) (l zL zL)) hJ) zO
abbrev zP:=F 4 hK hK
abbrev hL:=b (mz 3 62 3) (my 3 62 62)
abbrev hM:=c hL hL
abbrev zQ:=d hM hM
abbrev hN:=d zQ zQ
abbrev nG:=my 15 16 7
abbrev nH:=b nG nG
abbrev dS:=b nG nH
abbrev zR:=x (my 3 8 4) y9
abbrev dT:=my 3 8 5
abbrev hO:=k aJ aY
abbrev a9:=k aJ hO
abbrev zS:=c a9 a9
abbrev hP:=my 3 16 9
abbrev zT:=b hP hP
abbrev hQ:=c zT zT
abbrev nI:=d hQ hQ
abbrev zU:=G 3 dS (g (m (g zR m1) (f dT (f dT (f a9 zS)))) nI)
abbrev cR:=a aN aN
abbrev dU:=a cR bI
abbrev nJ:=my 9 16 7
abbrev zV:=b nJ nJ
abbrev nK:=b nJ zV
abbrev nL:=b (mz 5 62 5) (my 5 62 62)
abbrev zW:=b nL nL
abbrev zX:=c zW zW
abbrev hR:=mz 8 15 3
abbrev e6:=b hR hR
abbrev hS:=f aW hF
abbrev zY:=mz 8 8 3
abbrev zZ:=b zY zY
abbrev z0:=e e6 (m (d cO (g hS hS)) zZ)
abbrev e7:=n z0 z0
abbrev dV:=b hR e6
abbrev z1:=a (G 3 (v m7 m7) m0) m1
abbrev hT:=my 3 8 3
abbrev z2:=b hT hT
abbrev z3:=c hT z2
abbrev nM:=w a9 (c z3 z3)
abbrev hU:=c (b (r e7 (G 3 (g dV dV) (g (d z1 (b (my 4 16 10) (a cI cI))) (g nM nM)))) hJ) zO
abbrev z4:=L 4 hK hK
abbrev b1:=b (mz 3 31 3) (my 3 31 31)
abbrev hV:=c b1 b1
abbrev z5:=d hV hV
abbrev nN:=d z5 z5
abbrev nO:=g nN nN
abbrev z6:=A 17 (L 8 z4 z4) (L 10 (B 4 (r nO (b (j (a dS dS) (d (d (a z1 m2) (a hQ hQ)) (a nI nI))) nO)) (B 4 (g hJ hJ) (b (F 2 e7 e7) nO))) (L 5 hU hU))
abbrev z7:=D 66 (B 33 (F 17 (F 8 yR yR) (C 10 (D 4 (r yT (b (d (x yW (c (e (h a3 nA) nC) yW)) (a yZ yZ)) yT)) (h y6 y6)) (A 5 zD zD))) (F 17 (F 8 zP zP) (C 10 (D 4 (r hN (b (a zU (m (d (f hP (c hP dU)) nK) (g nK nK))) hN)) (B 4 (d zX zX) (b (h e7 e7) hN))) (A 5 hU hU)))) (D 33 z6 z6)
abbrev z8:=D 264 (B 132 (A 90 (g (D 45 (p mC gX) (B 30 mC (p mB mB))) (g (b w5 w5) (c (b (d w7 w7) (b (d gY gY) (b (my 30 38 38) (f dG (d w9 w9))))) (c xC xC)))) (F 45 (D 30 (p (b bS bS) xD) xE) (D 15 xE (p (a (g (b xF xF) (d (c (b (mz 6 30 6) xG) gZ) xI)) mI) xD)))) (C 66 yI yI)) (A 132 z7 z7)
abbrev z9:=F 561 z8 z8
abbrev e8:=mz 2 77 1
abbrev Aa:=my 2 38 19
abbrev nP:=c cM cM
abbrev b2:=a nP a2
abbrev Ab:=a b2 (c bY bY)
abbrev Ac:=my 2 20 10
abbrev Ad:=f e8 (f e8 (a (c Aa Aa) (a Ab (c Ac Ac))))
abbrev nQ:=f e8 Ad
abbrev Ae:=f e8 (f e8 nQ)
abbrev Af:=b (mz 3 11 3) (my 3 11 11)
abbrev Ag:=b (my 4 39 39) (mz 4 39 4)
abbrev Ah:=j (a Ae Ae) (i (b (my 8 76 76) (mz 8 76 8)) (d (a (i (b (my 4 18 18) (mz 4 18 4)) (x (mz 2 21 1) (a (a (H 3 aJ bL) dN) Af))) Ag) (b (my 4 78 78) (mz 4 78 4))))
abbrev Ai:=r Ah Ah
abbrev nR:=mz 8 154 4
abbrev Aj:=my 2 39 29
abbrev nS:=q a1 a1
abbrev nT:=a g0 nS
abbrev Ak:=e (b (my 4 38 19) mP) (E 1 Aj (E 1 Aj (T 1 nT (a g3 nS))))
abbrev Al:=n Ak Ak
abbrev nU:=mz 4 154 2
abbrev nV:=b nU nU
abbrev e9:=c nV nV
abbrev Am:=c e9 e9
abbrev hW:=a gS gS
abbrev An:=mz 2 11 1
abbrev Ao:=a hW (c An An)
abbrev Ap:=a Ao Ao
abbrev dW:=mz 2 19 1
abbrev hX:=c dW dW
abbrev nW:=c wR bU
abbrev nX:=q nW a0
abbrev cS:=c mO mO
abbrev Aq:=e (e Ap (e hX (q (q nX a1) cS))) (e Ap (e hX (q g3 cS)))
abbrev Ar:=a dP aL
abbrev As:=a (a Ar bI) (a (a bD dN) bI)
abbrev nY:=f (my 2 18 18) dF
abbrev hY:=f (my 2 10 10) bI
abbrev At:=my 2 154 77
abbrev nZ:=b (mz 3 38 3) (my 3 38 38)
abbrev Au:=f bG aI
abbrev dX:=b (mz 3 10 3) (my 3 10 10)
abbrev Av:=mr 2 19
abbrev Aw:=l hX (o Av Av)
abbrev Ax:=s (l (d (c (mz 2 154 1) At) (a nQ nQ)) (d (a (h nZ (a (a (e Au Au) dX) (b (mz 3 20 3) (my 3 20 20)))) (b (mz 3 78 3) (my 3 78 78))) (b (mz 5 154 5) (my 5 154 154)))) (s (b (my 8 154 154) (mz 8 154 8)) (s (b (my 4 154 154) (mz 4 154 4)) (A 4 (b (my 4 77 77) (mz 4 77 4)) (a (h Aw Aw) Ag))))
abbrev Ay:=B 6 Ax Ax
abbrev Az:=a bL dN
abbrev n0:=b (mz 3 19 3) (my 3 19 19)
abbrev AA:=d (a (a (a Az dX) n0) (b (mz 3 39 3) (my 3 39 39))) Ad
abbrev AB:=mz 4 77 2
abbrev AC:=b AB AB
abbrev AD:=c AC AC
abbrev n1:=d AD AD
abbrev dY:=d (d (r AA AA) n1) (d n1 n1)
abbrev AE:=B 6 dY dY
abbrev AF:=C 12 AE AE
abbrev AG:=b (mz 7 154 7) (my 7 154 154)
abbrev AH:=mr 2 154
abbrev AI:=z At (o AH AH)
abbrev AJ:=u AI AI
abbrev AK:=a dP dN
abbrev AL:=a bV bV
abbrev AM:=a (a AK bI) (a AL AL)
abbrev hZ:=k aJ a9
abbrev AN:=a hZ hZ
abbrev AO:=C 6 dY dY
abbrev AP:=C 24 (C 12 (s (C 7 (b AG AG) (j (D 4 nU AJ) (c (x (my 2 154 134) (e (e As AM) (e (a AN (a a9 gR)) AM))) nV))) (d (f AJ e9) (d e9 e9))) (A 6 dY dY)) (A 12 AO AO)
abbrev AQ:=F 94 (C 48 (C 24 (C 11 (B 6 Ai Ai) (E 7 (b (B 4 nR (h Al Al)) Am) (c (b (j (u Aq Aq) (h (E 1 (my 2 76 71) (a As dG)) (e (e nY (a xN hY)) (a (a (a l9 dA) hY) (a hY hY))))) (b nR nR)) Am))) (B 12 Ay Ay)) (A 24 AF AF)) (B 47 AP AP)
abbrev AR:=A 189 AQ AQ
abbrev n2:=B 378 AR AR
abbrev AS:=b (my 4 15 15) (mz 4 15 4)
abbrev h0:=my 3 4 2
abbrev AT:=b h0 h0
abbrev AU:=w bG AT
abbrev AV:=b (my 4 8 8) (mz 4 8 4)
abbrev AW:=b (my 4 31 31) (mz 4 31 4)
abbrev n3:=a aR aR
abbrev aT:=mz 2 9 1
abbrev h1:=c aT aT
abbrev n4:=a n3 h1
abbrev AX:=d n4 n4
abbrev AY:=a (e (b (my 4 61 61) (mz 4 61 4)) (a (e AS (a (a AU aP) AV)) AW)) (a (a (a AX AX) AW) (b (my 4 62 62) (mz 4 62 4)))
abbrev AZ:=B 1 AY AY
abbrev dZ:=c c9 c9
abbrev cT:=a a0 eR
abbrev b3:=a dZ cT
abbrev cU:=a b3 b3
abbrev d0:=mz 2 31 1
abbrev cV:=c d0 d0
abbrev n5:=a cU cV
abbrev A0:=mz 2 62 1
abbrev A1:=mz 2 60 1
abbrev n6:=mz 2 30 1
abbrev b4:=mz 2 15 1
abbrev cW:=c b4 b4
abbrev A2:=a (c A1 A1) (a (c n6 n6) (a cW (a cT h1)))
abbrev A3:=a (a n5 (c A0 A0)) A2
abbrev h2:=b (mz 3 61 3) (my 3 61 61)
abbrev A4:=m cF bV
abbrev A5:=a A4 aH
abbrev A6:=e (h h2 (e nC nC)) (a (a (a A5 a3) b1) hL)
abbrev aU:=a hC aA
abbrev A7:=t (c A3 A3) (c A6 (a (a (a (a aU a3) b1) hL) (b (mz 3 123 3) (my 3 123 123))))
abbrev h3:=t A7 A7
abbrev A8:=D 6 (u AZ AZ) h3
abbrev n7:=mz 4 8 2
abbrev cX:=b n7 n7
abbrev d1:=b m5 m5
abbrev A9:=mz 4 33 2
abbrev n8:=mz 4 4 2
abbrev Ba:=k eS aC
abbrev h4:=Z 3 0 0 (V l8) (V (U Ba))
abbrev n9:=b n8 h4
abbrev Bb:=mz 3 9 2
abbrev fA:=c Bb hZ
abbrev Bc:=c (my 3 9 8) fA
abbrev h5:=a n9 n9
abbrev fB:=a h5 h5
abbrev oA:=a aU aU
abbrev Bd:=my 2 8 7
abbrev Be:=E 1 Bd eQ
abbrev Bf:=a Be cI
abbrev Bg:=f Bd a9
abbrev h6:=a Bg Bg
abbrev oB:=b (mz 3 9 3) (my 3 9 9)
abbrev Bh:=b (mz 3 18 3) (my 3 18 18)
abbrev oC:=a (a aK oB) Bh
abbrev Bi:=c oC oC
abbrev Bj:=e (c (a (a (a AU cX) d1) (b A9 A9)) (a (a (a n9 Bc) fB) (a fB fB))) (c (e (f (my 2 30 25) oA) (a Bf h6)) (a Bi Bi))
abbrev Bk:=u Bj Bj
abbrev Bl:=s Bk Bk
abbrev h7:=a aS aI
abbrev h8:=q h7 aD
abbrev Bm:=a (e cW h8) cV
abbrev oD:=mz 2 16 1
abbrev aM:=c oD oD
abbrev Bn:=a b3 aM
abbrev Bo:=a n5 (a Bn Bn)
abbrev Bp:=a (e n5 Bm) Bo
abbrev Bq:=o Bp Bp
abbrev fC:=a aL bI
abbrev Br:=a fC fC
abbrev Bs:=a (a aL aA) dF
abbrev d2:=c bG cM
abbrev Bt:=v d2 Ba
abbrev Bu:=a Bt dC
abbrev Bv:=my 2 4 4
abbrev oE:=f Bv bD
abbrev h9:=a oE oE
abbrev d3:=a h9 h9
abbrev oF:=a aE cW
abbrev bA:=a hW hW
abbrev Bw:=a cW bA
abbrev Bx:=a Bw Bw
abbrev By:=a (a (a oF cV) Bx) Bo
abbrev Bz:=mr 3 3
abbrev oG:=mz 3 6 2
abbrev BA:=k Bz (c oG cR)
abbrev iA:=mz 5 7 4
abbrev aQ:=mz 2 7 1
abbrev a4:=a aC nP
abbrev fD:=f aQ a4
abbrev fE:=f aQ fD
abbrev BB:=f aQ fE
abbrev fF:=c aH aH
abbrev BC:=d fF fF
abbrev BD:=m (g BA (b iA BB)) BC
abbrev BE:=a (a (F 2 y8 (F 1 BD BD)) nN) hN
abbrev oH:=c n6 (my 2 30 15)
abbrev oI:=q aE aE
abbrev BF:=f oH (f oH (Y 15 0 0 oI (U oH)))
abbrev BG:=b (mz 3 15 1) (my 3 15 5)
abbrev iB:=d b2 b2
abbrev d4:=f aT b2
abbrev BH:=d d4 d4
abbrev oJ:=my 2 8 5
abbrev cY:=q d2 bW
abbrev oK:=o oJ cY
abbrev fG:=b (mz 3 4 3) (my 3 4 4)
abbrev fH:=w cM fG
abbrev BI:=Z 1 0 0 (U (V gV)) cH
abbrev BJ:=c BI BI
abbrev BK:=g BJ BJ
abbrev BL:=my 8 16 5
abbrev BM:=e aE cJ
abbrev BN:=my 6 16 4
abbrev oL:=b BN BN
abbrev fI:=T 0 aI aI
abbrev aG:=a fI fI
abbrev iC:=a aE aG
abbrev BO:=c iC iC
abbrev BP:=d (f BM (a (f a8 (c a8 a8)) oL)) (d BO BO)
abbrev BQ:=my 2 123 90
abbrev oM:=a b3 aG
abbrev BR:=a (a l6 fI) aG
abbrev iD:=f BQ (f BQ (a (a oI oM) (q BR BR)))
abbrev BS:=d iD iD
abbrev oN:=mz 8 61 3
abbrev BT:=b oN oN
abbrev iE:=c dE dE
abbrev cZ:=my 5 8 5
abbrev fJ:=g a2 b0
abbrev oO:=k aO (k aO fJ)
abbrev BU:=b cZ (b cZ oO)
abbrev BV:=b cZ cZ
abbrev iF:=b BV BV
abbrev oP:=mz 8 31 3
abbrev BW:=b oP oP
abbrev BX:=b BW BW
abbrev oQ:=mz 8 61 5
abbrev BY:=b oQ oQ
abbrev iG:=mz 8 15 5
abbrev BZ:=b iG iG
abbrev oR:=m (b eS eS) aC
abbrev B0:=d oR oR
abbrev iH:=mr 2 6
abbrev B1:=o iH iH
abbrev B2:=z iH B1
abbrev oS:=x aW B2
abbrev iI:=b (my 4 6 6) (mz 4 6 4)
abbrev B3:=g oS iI
abbrev oT:=Z 6 0 0 (U (V (U dM))) hB
abbrev B4:=q oT m8
abbrev B5:=b dK dK
abbrev B6:=mz 4 61 2
abbrev B7:=b B6 B6
abbrev B8:=mz 4 15 2
abbrev fK:=b B8 B8
abbrev B9:=f bG nP
abbrev iJ:=Z 2 0 0 (U (V (U bU))) aI
abbrev iK:=c iJ iJ
abbrev iL:=m B9 iK
abbrev Ca:=a (m d2 iK) cX
abbrev Cb:=mz 4 5 2
abbrev oU:=b Cb Cb
abbrev Cc:=k dD oU
abbrev oV:=c fG fG
abbrev d5:=my 3 4 3
abbrev fL:=v (c d5 (b d5 aK)) oV
abbrev Cd:=mz 4 31 2
abbrev fM:=b Cd Cd
abbrev Ce:=a iJ aD
abbrev oW:=mz 4 18 2
abbrev Cf:=b oW oW
abbrev Cg:=a (c Ce Ce) Cf
abbrev Ch:=c Cg Cg
abbrev Ci:=a (a (a (a (c Cc Cc) (k oV fL)) (c fK fK)) (c fM fM)) (a Ch Ch)
abbrev oX:=f (i B7 (e (h fK (e iL iL)) (a Ca d1))) (d Ci Ci)
abbrev Cj:=r oX oX
abbrev Ck:=D 12 (B 6 (b (h (e (d BF BF) (G 1 (g (f a8 (f a8 BG)) (m (f aT iB) (g d4 (f aT BH)))) (g (m (g (E 1 oJ oK) (a fH fH)) BK) (b BL BL)))) (e BP BP)) (d BS BS)) (j (i (b oN (b BT BT)) (a (i (b hR (b e6 e6)) (a (v (t iE zR) BU) (v iF iF))) (b oP BX))) (i (b oQ (b BY BY)) (a (i (b iG (b BZ BZ)) (a (x (g B0 B0) (b B3 (d B4 B4))) (v B5 B5))) e2)))) (D 6 Cj Cj)
abbrev Cl:=w bG (g aR aR)
abbrev iM:=a Cl aP
abbrev Cm:=e B7 (a (e fK (a iM cX)) fM)
abbrev Cn:=o Cm Cm
abbrev Cp:=mz 2 61 1
abbrev oY:=c Cp Cp
abbrev d6:=q a7 aD
abbrev Cq:=e oY (a (e cW d6) cV)
abbrev d7:=w aO b0
abbrev Cr:=g eX eX
abbrev Cs:=k aO eX
abbrev Ct:=k aO Cs
abbrev oZ:=k aO Ct
abbrev Cu:=b (my 10 62 62) (mz 10 62 10)
abbrev Cv:=a (a (a (g (d bZ Cr) (g oZ oZ)) (b (my 10 15 15) (mz 10 15 10))) (b (my 10 31 31) (mz 10 31 10))) Cu
abbrev Cw:=b (mz 5 8 5) (my 5 8 8)
abbrev iN:=b (mz 5 16 5) (my 5 16 16)
abbrev Cx:=a (a (a d7 Cw) iN) (b (mz 5 32 5) (my 5 32 32))
abbrev Cy:=a Cv (a (d Cx Cx) Cu)
abbrev Cz:=a (e oY Bm) A2
abbrev CA:=b (my 6 31 31) (mz 6 31 6)
abbrev CB:=b (my 6 62 62) (mz 6 62 6)
abbrev o0:=a aL dX
abbrev CC:=d o0 o0
abbrev CD:=d (n Cz Cz) (a (a (a (a (d aE (d aE aE)) (b (my 6 15 15) (mz 6 15 6))) CA) CB) (a (a (a CC CC) CA) CB))
abbrev CE:=a wS aD
abbrev o1:=mz 2 32 1
abbrev b5:=c o1 o1
abbrev CF:=e h7 h7
abbrev o2:=a hE aH
abbrev CG:=a (m mR (b (mz 5 9 5) (my 5 9 9))) (b (mz 5 17 5) (my 5 17 17))
abbrev o3:=b (d (j (h (a (a CE aM) b5) (h cV (h cW CF))) (i h2 (a (i a3 o2) oC))) (a (a CG CG) (b (mz 5 63 5) (my 5 63 63)))) Cv
abbrev CH:=C 14 (d (C 5 (h Cn Cn) (b (j (e Cq Cq) A6) (a (a (a (a (a d7 (m bJ (k aO (g bJ bJ)))) (b (mz 5 15 5) (my 5 15 15))) nF) nL) (b (mz 5 123 5) (my 5 123 123))))) (b Cy Cy)) (C 10 (y CD CD) (A 5 o3 o3))
abbrev CI:=B 23 CH CH
abbrev b6:=b (mz 3 7 3) (my 3 7 7)
abbrev CJ:=a (a b6 aA) aB
abbrev CK:=a (a aK aH) cQ
abbrev o4:=my 6 32 32
abbrev CL:=b o4 (mz 6 32 6)
abbrev CM:=a (d CK CK) CL
abbrev o5:=c hD hD
abbrev iO:=mz 4 6 2
abbrev CN:=r iO (H 2 d2 (L 1 d2 d2))
abbrev CO:=my 2 6 6
abbrev bM:=f CO aY
abbrev CP:=a dA bM
abbrev CQ:=b (mz 7 12 7) (my 7 12 12)
abbrev CR:=k Bc (f CP (b CQ CQ))
abbrev CS:=a CR CR
abbrev o6:=f aT (f aT d4)
abbrev o7:=w aT (f aT (f aT (f aT o6)))
abbrev CT:=b (mz 7 16 7) (my 7 16 16)
abbrev CU:=b (mz 7 32 7) (my 7 32 32)
abbrev CV:=C 5 (j (x (c (my 3 123 90) (c (my 3 123 74) (a (a aZ (a (a cR oB) aB)) (a CJ CJ)))) (i (b CM CM) (a (i o5 (a (g (t iO CN) (b bK bK)) (c fF fF))) (c hV hV)))) oX) (C 5 (a (a CS CS) (a (a (b (mz 9 15 8) (g (d fA fA) (X 9 0 0 (mz 9 9 8) (V o7)))) (f h6 (b CT CT))) (f (a h6 h6) (b CU CU)))) o3)
abbrev CW:=B 11 CV CV
abbrev CX:=B 22 CW CW
abbrev c0:=a (f bF aD) aA
abbrev CY:=a (e aU c0) (a o0 aB)
abbrev CZ:=a a9 aH
abbrev C0:=my 2 15 5
abbrev C1:=my 2 31 5
abbrev C2:=my 2 62 13
abbrev fN:=Z 2 0 0 (U (V (U bU))) dZ
abbrev fO:=q fN aD
abbrev o8:=a fO bA
abbrev C3:=c (a (a (a (c C0 C0) a8) (c C1 C1)) (c C2 C2)) (a (a oI o8) (a iC iC))
abbrev C4:=a iD iD
abbrev o9:=D 6 h3 h3
abbrev C5:=C 24 (C 12 (D 6 (b (d (x (my 2 246 195) (e (e (e oA (e aU bT)) CY) (e (a oA (a aU CZ)) CY))) (a C3 C3)) (d C4 C4)) h3) o9) (C 12 o9 o9)
abbrev C6:=C 178 (C 92 (C 42 (D 25 (D 10 A8 A8) (B 9 (A 8 Bl Bl) (B 4 (n (l Bq Bq) (d (e (f (my 2 122 116) (a (a aZ Br) (a Bs Bs))) (a (e (f (my 2 30 30) aZ) (a (a Bu cI) d3)) (a (f (my 2 30 27) Br) (a d3 d3)))) (c By By))) (h BE BE)))) (A 21 Ck Ck)) (B 46 CI CI)) (C 90 (A 44 CX CX) (B 45 C5 C5))
abbrev C7:=my 2 4 1
abbrev bN:=v bW (c C7 C7)
abbrev C8:=g bN bN
abbrev bO:=my 2 16 8
abbrev b7:=a bH bH
abbrev d8:=my 2 32 16
abbrev fP:=a b7 b7
abbrev C9:=a (a (a (g Bt eZ) C8) (f bO b7)) (f d8 fP)
abbrev Da:=B 1 C9 C9
abbrev Db:=u Da Da
abbrev Dc:=s Db Db
abbrev Dd:=F 31 (C 15 gW gW) (C 16 gW (C 8 Dc Dc))
abbrev De:=mz 16 122 9
abbrev aX:=a aB aB
abbrev fQ:=a aZ aX
abbrev iP:=a (a aZ aZ) fQ
abbrev Df:=mz 5 122 3
abbrev Dg:=mz 8 122 4
abbrev pA:=mz 32 122 17
abbrev Dh:=b pA pA
abbrev pB:=d (d (b De De) (d (d iP (b Df Df)) (b Dg Dg))) Dh
abbrev fR:=b pB pB
abbrev pC:=b Dd fR
abbrev pD:=mz 16 61 9
abbrev Di:=b pD (b pD pD)
abbrev Dj:=a Di Di
abbrev pE:=mz 5 61 3
abbrev Dk:=b pE (b pE pE)
abbrev Dl:=a Dk Dk
abbrev Dm:=b (mz 3 122 3) (my 3 122 122)
abbrev Dn:=c Dm Dm
abbrev Do:=c Dn Dn
abbrev Dp:=b pA Dh
abbrev Dq:=B 61 (d (d (b Dj Dj) (d (c (f iP (c iP iP)) (c Dl Dl)) (c Do Do))) (b Dp Dp)) pC
abbrev Dr:=B 61 pC Dq
abbrev iQ:=B 122 (b pC (b fR fR)) Dr
abbrev Ds:=D 183 iQ iQ
abbrev Dt:=B 61 fR (B 61 pB Dd)
abbrev Du:=B 61 Dt Dt
abbrev d9:=c gT cN
abbrev iR:=q cY d9
abbrev iS:=c oD bO
abbrev iT:=a iR iS
abbrev pF:=c o1 d8
abbrev pG:=a iT pF
abbrev pH:=o pG pG
abbrev pI:=l pH pH
abbrev pJ:=my 30 64 33
abbrev Dv:=b pJ (b pJ pJ)
abbrev bP:=my 15 64 33
abbrev pK:=b bP bP
abbrev Dw:=my 3 64 33
abbrev Dx:=t Dw (a (a (a (a e1 bV) aA) aB) aX)
abbrev pL:=mz 4 32 2
abbrev pM:=b pL pL
abbrev Dy:=Z 1 0 1 (V (U bU)) (U nW)
abbrev pN:=a Dy aI
abbrev Dz:=mz 4 9 2
abbrev DA:=b Dz Dz
abbrev DB:=a (o pN pN) DA
abbrev pO:=B 4 (my 4 64 33) (A 4 pM (h DB DB))
abbrev DC:=p bP (p bP (p bP (p bP (p bP (C 8 (E 4 Dx pO) (s pO pO))))))
abbrev DD:=p pK (p bP DC)
abbrev pP:=b bP pK
abbrev DE:=D 15 (b pP pP) (p pP (p pK DC))
abbrev fS:=my 39 64 31
abbrev pQ:=b fS fS
abbrev DF:=b fS pQ
abbrev DG:=b fS (b DF DF)
abbrev DH:=b fS (b DG DG)
abbrev fT:=mz 64 77 31
abbrev pR:=b fT fT
abbrev DI:=b fT pR
abbrev DJ:=b fT (b DI DI)
abbrev DK:=b fT (b DJ DJ)
abbrev DL:=b pR pR
abbrev DM:=b DL DL
abbrev DN:=my 19 64 31
abbrev DO:=b DN DN
abbrev pS:=my 9 64 31
abbrev pT:=b pS pS
abbrev DP:=a o2 aF
abbrev b8:=b (mz 3 32 3) (my 3 32 32)
abbrev DQ:=my 5 64 31
abbrev DR:=d (j (h b5 (h aM CF)) (a DP b8)) (b DQ DQ)
abbrev DS:=C 10 (b DO DO) (C 10 (b pT pT) (B 5 DR DR))
abbrev DT:=B 10 DS DS
abbrev DU:=b pQ pQ
abbrev DV:=b DU DU
abbrev DW:=A 40 (b DM DM) (g (B 20 DT DT) (b DV DV))
abbrev DX:=B 80 (a (g (D 30 (B 30 (b (C 8 (s (z pG pH) pI) (s pI pI)) (b Dv Dv)) (C 15 DD DD)) (D 15 DE DE)) (b DH DH)) (b DK DK)) (B 40 DW DW)
abbrev DY:=my 6 32 14
abbrev DZ:=b DY DY
abbrev D0:=my 3 32 14
abbrev D1:=b D0 D0
abbrev pU:=k aJ aL
abbrev pV:=a pU dX
abbrev D2:=a o2 pV
abbrev bB:=my 15 32 17
abbrev fU:=b bB bB
abbrev iU:=c cN cN
abbrev eA:=a a4 iU
abbrev pW:=d eA eA
abbrev iV:=d eA pW
abbrev pX:=f b4 iV
abbrev D3:=c g4 g4
abbrev D4:=c D3 D3
abbrev D5:=b (mz 17 38 17) (my 17 38 38)
abbrev D6:=b D5 D5
abbrev D7:=b D6 D6
abbrev D8:=b D7 D7
abbrev D9:=L 8 (B 8 (g (c (b (b (j DZ (j D1 (d D2 D1))) fU) (b bB (b fU fU))) (b fU (b bB (b bB (b bB (b bB (b bB (b bB (m (d iV iV) (g iV (d pX pX))))))))))) mE) x7) (b (b (b mS xS) (d D4 D4)) (c D8 D8))
abbrev Ea:=L 19 D9 D9
abbrev pY:=my 9 64 32
abbrev pZ:=mr 2 32
abbrev Eb:=c pZ d8
abbrev Ec:=y pL (o Eb Eb)
abbrev Ed:=e nA bT
abbrev Ee:=a nD nD
abbrev Ef:=b pY pY
abbrev Eg:=b Ef Ef
abbrev Eh:=b (mz 9 17 9) (my 9 17 17)
abbrev Ei:=b Eh Eh
abbrev Ej:=b Ei Ei
abbrev Ek:=c Ej Ej
abbrev El:=g Ek Ek
abbrev Em:=b (mz 9 33 9) (my 9 33 33)
abbrev En:=b Em Em
abbrev Eo:=b En En
abbrev Ep:=c Eo Eo
abbrev Er:=d Ep Ep
abbrev Es:=my 31 64 33
abbrev p0:=my 18 64 31
abbrev Et:=r (b Es Es) (d (d (x Dw Dx) (b pS pT)) (b p0 (b p0 p0)))
abbrev Eu:=r Et Et
abbrev Ev:=my 15 32 14
abbrev Ew:=b Ev Ev
abbrev p1:=d Bu iE
abbrev p2:=d iE iE
abbrev Ex:=g p1 p2
abbrev p3:=a bN bN
abbrev iW:=b (my 4 8 4) n7
abbrev Ey:=a (d g5 iW) zZ
abbrev iX:=d Ey yA
abbrev Ez:=mz 5 62 3
abbrev EA:=mz 8 62 4
abbrev EB:=mz 16 62 8
abbrev p4:=mz 5 31 3
abbrev EC:=b p4 (b p4 p4)
abbrev ED:=a EC EC
abbrev EE:=c hM hM
abbrev p5:=c EE EE
abbrev EF:=b (b (F 2 (j Ew (F 1 (F 1 Ex Ex) (d (a (d Be p3) BK) (a p2 p2)))) (l Ew (F 1 iX iX))) (d (d (d fQ (b Ez Ez)) (b EA EA)) (b EB EB))) (d (d (c (f fQ (c fQ fQ)) (c ED ED)) p5) (d p5 p5))
abbrev EG:=B 5 EF EF
abbrev EH:=B 20 (B 12 (d (d (c (B 9 pY (C 5 (h Ec Ec) (t (h (f d8 b5) (z d8 (o pZ pZ))) (a (r (my 3 32 26) Ed) (a Ee Ee))))) (b Eg Eg)) (a El El)) (g Er Er)) (C 6 Eu Eu)) (F 10 EG EG)
abbrev EI:=D 82 (F 38 Ea Ea) (F 41 EH EH)
abbrev p6:=k a6 aK
abbrev EJ:=a aL aL
abbrev p7:=a EJ EJ
abbrev iY:=b (my 4 8 5) cI
abbrev EK:=f dT iY
abbrev EL:=g EK EK
abbrev EM:=mz 2 12 1
abbrev EN:=a fN (c EM EM)
abbrev EO:=mz 2 20 1
abbrev EP:=a (a EN EN) (a (q cT cS) (c EO EO))
abbrev EQ:=c EP EP
abbrev ER:=f dB mL
abbrev ES:=mz 3 11 1
abbrev ET:=a (a ER ER) (b ES ES)
abbrev EU:=mz 3 39 1
abbrev EV:=mz 2 38 1
abbrev EW:=q (a (q nW aR) a1) cS
abbrev EX:=e (c EV EV) (e hX EW)
abbrev EY:=l (d EQ EQ) (l (f (my 2 77 73) (a (a ET ET) (b EU EU))) (o EX EX))
abbrev p8:=y EY EY
abbrev p9:=B 4 p8 p8
abbrev qA:=B 8 (B 4 (i (a eV eV) (i eV (d (d (c (e (e p6 p6) (a p6 dN)) p7) (c p7 p7)) (a EL EL)))) p8) p9
abbrev qB:=E 16 qA (D 8 p9 p9)
abbrev EZ:=c nZ nZ
abbrev E0:=d EZ EZ
abbrev E1:=c n0 n0
abbrev E2:=d E1 E1
abbrev E3:=c aL aL
abbrev E4:=g E3 E3
abbrev E5:=a aN b6
abbrev E6:=c E5 E5
abbrev E7:=d E6 E6
abbrev E8:=mz 8 38 4
abbrev E9:=mz 8 19 4
abbrev Fa:=f aW bK
abbrev Fb:=g Fa Fa
abbrev Fc:=e (b E8 E8) (e (b E9 E9) (f EW (a Fb Fb)))
abbrev iZ:=B 1 Fc Fc
abbrev Fd:=u iZ iZ
abbrev qC:=D 4 Fd Fd
abbrev qD:=B 8 (B 4 (i (d E0 E0) (i (d E2 E2) (g (d (x aB zA) (a E4 E4)) (g E7 E7)))) (l iZ iZ)) qC
abbrev qE:=E 16 qD (D 8 qC qC)
abbrev Fe:=B 123 (F 62 (C 31 (D 15 qA qA) qB) (C 31 qB qB)) (F 62 (C 31 (D 15 qD qD) qE) (C 31 qE qE))
abbrev eB:=mz 32 123 17
abbrev qF:=b eB eB
abbrev qG:=b qF qF
abbrev Ff:=b eB qG
abbrev i0:=b eB qF
abbrev i1:=b i0 i0
abbrev Fg:=b i1 i1
abbrev Fh:=c (b eB (b Ff Ff)) (b Fg Fg)
abbrev i2:=b eB (b qG qG)
abbrev Fi:=b i2 i2
abbrev Fj:=my 61 64 34
abbrev qH:=b (my 4 7 7) (mz 4 7 4)
abbrev Fk:=my 2 15 9
abbrev Fl:=my 8 15 6
abbrev Fm:=g (d (i qH (a (S 3 cM bL) aP)) (f Fk (f Fk b3))) (b Fl Fl)
abbrev i3:=e dP dP
abbrev Fn:=my 4 30 12
abbrev Fo:=my 8 30 12
abbrev a5:=c aQ aQ
abbrev Fp:=e a5 a7
abbrev Fq:=my 2 3 0
abbrev b9:=a aC (c Fq Fq)
abbrev Fr:=my 2 9 0
abbrev Fs:=c Fr Fr
abbrev Ft:=f (a b9 Fs) (d fC fC)
abbrev qI:=d (d (e (o Fp Fp) Ca) (c cU cU)) (a Ft Ft)
abbrev Fu:=B 6 (F 3 (F 3 Fm Fm) (d (d (x (my 2 30 18) (e (h b6 i3) yX)) (b Fn Fn)) (b Fo Fo))) (F 3 qI qI)
abbrev c1:=my 15 64 34
abbrev i4:=a cO aD
abbrev Fv:=a (o i4 i4) d1
abbrev Fw:=w aN hB
abbrev Fx:=mz 5 5 2
abbrev Fy:=X 6 0 0 (V dM) dM
abbrev qJ:=k aR Fy
abbrev qK:=b Fx (w oR qJ)
abbrev Fz:=w Fw qK
abbrev FA:=g (o (mz 3 8 2) (E 1 oJ cO)) Fz
abbrev FB:=e FA FA
abbrev FC:=h FB FB
abbrev FD:=p c1 (C 8 (E 4 (t (my 3 64 34) (a (a (a hE aA) aB) aX)) (B 4 (my 4 64 34) (h Fv Fv))) (A 4 FC FC))
abbrev i5:=a dR dR
abbrev qL:=b i5 i5
abbrev FE:=o dB aS
abbrev FF:=a (Z 1 1 0 (E 1 dB FE) (V aP)) dR
abbrev FG:=h qL (B 1 FF FF)
abbrev FH:=u FG FG
abbrev FI:=s FH FH
abbrev FJ:=c bO bO
abbrev qM:=f d0 (f d0 (f d0 (f d0 (a eA FJ))))
abbrev fV:=e aE d6
abbrev FK:=D 4 (b qM qM) (B 4 qM (l (e (T 1 a5 a7) cP) (n fV fV)))
abbrev FL:=s FK FK
abbrev FM:=d (e aE cP) (d o8 o8)
abbrev FN:=B 1 FM FM
abbrev FO:=u FN FN
abbrev qN:=mr 2 7
abbrev i6:=o h0 FE
abbrev FP:=a (a (F 1 i6 i6) fF) (c cQ cQ)
abbrev FQ:=my 2 31 8
abbrev FR:=my 2 16 5
abbrev FS:=c FR FR
abbrev FT:=a (c FQ FQ) (a a8 FS)
abbrev FU:=b (mz 4 62 1) (c FT FT)
abbrev FV:=C 15 (A 8 FL FL) (C 7 (A 4 FO FO) (c (D 4 (t (my 3 62 44) (t (my 3 62 38) (e (h aU (e eQ eQ)) (a (a (f qN a5) aA) aB)))) (h FP FP)) (c FU FU)))
abbrev FW:=c bF cN
abbrev FX:=q FW d9
abbrev qO:=a (q FX iS) pF
abbrev qP:=o qO qO
abbrev qQ:=l qP qP
abbrev FY:=c cH b9
abbrev cA:=g iK iK
abbrev i7:=f cN cA
abbrev eC:=a cA cA
abbrev FZ:=f bO eC
abbrev F0:=a (a (w (c iH c9) (w b9 FY)) i7) FZ
abbrev F1:=n F0 F0
abbrev F2:=my 6 16 8
abbrev i8:=b F2 F2
abbrev i9:=my 6 8 4
abbrev fW:=b i9 i9
abbrev F3:=my 3 6 0
abbrev F4:=a i8 (a fW (g (b F3 F3) fJ))
abbrev qR:=a FX iS
abbrev qS:=n qR qR
abbrev F5:=l qR qS
abbrev F6:=mz 4 7 2
abbrev jA:=b F6 F6
abbrev F7:=my 2 15 12
abbrev jB:=f F7 (c F7 fO)
abbrev F8:=c fO fO
abbrev F9:=b iG (f b4 pX)
abbrev Ga:=my 7 16 5
abbrev Gb:=d (c a7 d9) iW
abbrev Gc:=F 2 (b (r (my 15 16 10) (g (d (i jA (a (x dD bL) aP)) jB) (d F8 F8))) (g F9 F9)) (b (l (b Ga Ga) (F 1 Gb Gb)) (b nH nH))
abbrev Gd:=B 10 (b (j F1 (j F4 (d F5 F4))) mH) (F 5 Gc Gc)
abbrev jC:=b bB fU
abbrev Ge:=b jC jC
abbrev Gf:=D 15 (a Ge Ge) (p (a jC jC) (p (b c1 c1) (p c1 (p c1 (p c1 (p c1 FD))))))
abbrev fX:=mz 32 39 15
abbrev qT:=b fX fX
abbrev Gg:=b fX qT
abbrev Gh:=b fX (b Gg Gg)
abbrev Gi:=b fX (b Gh Gh)
abbrev Gj:=b Gi Gi
abbrev Gk:=b mD mD
abbrev Gl:=my 9 32 15
abbrev Gm:=b Gl Gl
abbrev Gn:=b Gm Gm
abbrev Go:=a i4 aM
abbrev qU:=a (a aL oB) Bh
abbrev Gp:=my 5 64 30
abbrev Gq:=d (j (e Go Go) (a DP qU)) (b Gp Gp)
abbrev Gr:=C 10 (a Gk Gk) (C 10 (a Gn Gn) (B 5 Gq Gq))
abbrev Gs:=B 10 Gr Gr
abbrev Gt:=b qT qT
abbrev Gu:=b Gt Gt
abbrev Gv:=b Gu Gu
abbrev Gw:=g (B 20 Gs Gs) (g Gv Gv)
abbrev Gx:=B 80 (g (D 30 (B 30 (b (C 8 (s (z qO qP) qQ) (s qQ qQ)) (a mI mI)) (A 15 Gd Gd)) (D 15 Gf Gf)) (g Gj Gj)) (B 40 Gw Gw)
abbrev Gy:=L 155 Gx Gx
abbrev qV:=g dS dS
abbrev Gz:=c b3 b3
abbrev GA:=d Gz Gz
abbrev GB:=mz 8 31 4
abbrev GC:=my 2 14 1
abbrev qW:=d hO hO
abbrev GD:=mz 8 16 3
abbrev qX:=b GD GD
abbrev fY:=mz 4 6 1
abbrev GF:=b fY fY
abbrev GG:=d (k aS GF) g6
abbrev GH:=l (a (a GA GA) (b GB GB)) (h (a (f (c GC GC) (a qW qW)) qX) (h e6 (e GG GG)))
abbrev qY:=o (mz 3 4 2) dP
abbrev GI:=c bH bH
abbrev GJ:=a (k qY (c qJ qJ)) GI
abbrev GK:=n GJ GJ
abbrev GM:=a Fy cL
abbrev GN:=d (a (d GM GM) BH) zV
abbrev GO:=Z 7 0 0 (X 2 0 0 (V fH) fH) (V (v h4 (b n8 n8)))
abbrev GP:=c GO GO
abbrev GQ:=g GP GP
abbrev GR:=b (G 4 dS (F 2 GK GK)) (m (b GN GN) (g GQ GQ))
abbrev GS:=c aE aE
abbrev GU:=b (mz 6 15 3) (f a8 GS)
abbrev GV:=mz 4 5 3
abbrev GW:=b GV mR
abbrev qZ:=a (a (k B9 GW) h5) fB
abbrev GX:=n qZ qZ
abbrev GY:=e qZ (a (a (o (my 3 7 6) BA) h5) fB)
abbrev GZ:=A 4 (h (f (a (e b6 eQ) a3) (a GU GU)) GX) (l GY GY)
abbrev cB:=a b3 bA
abbrev G0:=a oY (a cB cV)
abbrev G1:=c G0 G0
abbrev G2:=d G1 G1
abbrev G3:=d G2 G2
abbrev q0:=b (C 7 GZ GZ) (b G3 G3)
abbrev G4:=mz 4 12 1
abbrev q1:=k g7 (b (my 4 12 3) (b G4 G4))
abbrev G5:=a q1 q1
abbrev q2:=my 4 32 8
abbrev G6:=mz 4 32 1
abbrev q3:=b G6 G6
abbrev G7:=a (a G5 G5) (a (a q1 (b wO (b l5 l5))) (b q2 q3))
abbrev G8:=d G7 G7
abbrev jD:=a aE aE
abbrev G9:=a (f bF aH) cX
abbrev Ha:=a BM (a (a a5 fI) aG)
abbrev fZ:=f (mz 2 4 2) bD
abbrev Hb:=c fZ fZ
abbrev q4:=v bN bN
abbrev Hc:=a q4 q4
abbrev jE:=a fZ fZ
abbrev Hd:=a jE jE
abbrev q5:=mr 4 4
abbrev He:=f (mz 2 6 2) aY
abbrev jF:=c He He
abbrev Hf:=c jE jE
abbrev Hg:=n aS aS
abbrev q6:=mz 4 4 3
abbrev q7:=b q6 q6
abbrev Hh:=c Hg q7
abbrev Hi:=h Hf (T 2 q4 Hh)
abbrev Hj:=f bG bW
abbrev f0:=m Hj aP
abbrev Hk:=mz 4 7 3
abbrev Hl:=h (a (c f0 (b Hk Hk)) Hf) Hi
abbrev Hm:=E 9 (h (e (c jD jD) (e GS G9)) (o Ha Ha)) (A 6 (i (a (a (k bN Hb) Hc) (c Hd Hd)) (h (a (k q5 jF) Hc) Hi)) (i Hl Hl))
abbrev q8:=a bX aL
abbrev f1:=a q8 aH
abbrev Hn:=e aU f1
abbrev q9:=e a3 bT
abbrev jG:=k aJ bE
abbrev Ho:=a jG aF
abbrev Hp:=a dI Ho
abbrev Hq:=a Ho b1
abbrev Hr:=a Hp Hq
abbrev rA:=c (h (e dI Hn) (e q9 q9)) Hr
abbrev Hs:=t rA rA
abbrev Ht:=my 6 123 109
abbrev rB:=a (a cU cB) (a cB cB)
abbrev rC:=e AS (a iM (a aP aP))
abbrev Hu:=r Ht (r Ht (j rB (h (e (d cU cU) rC) (e rC rC))))
abbrev Hv:=my 3 123 109
abbrev rD:=c Hv (b Hv Hr)
abbrev Hw:=d rA rD
abbrev rE:=n a7 a7
abbrev Hx:=mz 4 15 3
abbrev Hy:=b Hx Hx
abbrev Hz:=c Hy Hy
abbrev f2:=c b9 b9
abbrev rF:=my 3 4 1
abbrev rG:=b rF rF
abbrev jH:=v rG rG
abbrev HA:=a jH jH
abbrev rH:=c (f (h f0 rE) Hz) (a (w f2 (f fY (c f2 f2))) (c HA HA))
abbrev rI:=f mA mK
abbrev HB:=c rI rI
abbrev rJ:=c fY (b fY f2)
abbrev jI:=c q7 q7
abbrev jJ:=k bW dQ
abbrev rK:=i rH (e (L 2 (v HB HB) (L 2 rJ (w Hg jI))) (c (w (b (mr 4 6) jJ) (f (my 4 6 2) (c jJ jJ))) (g rJ rJ)))
abbrev rL:=T 1 aE cJ
abbrev HC:=e (q (T 1 a5 h7) aE) rL
abbrev HD:=X 12 0 0 (V e5) dQ
abbrev HF:=mz 4 8 3
abbrev HG:=b HF HF
abbrev rM:=c HG HG
abbrev HH:=mz 4 31 3
abbrev HI:=b HH HH
abbrev HJ:=Z 12 0 0 (U (V (U dQ))) (Z 12 0 0 (U (V (U e5))) jI)
abbrev HK:=mz 4 16 3
abbrev rN:=b HK HK
abbrev HL:=c rN rN
abbrev HN:=f (n rL rL) (a (a HJ rM) HL)
abbrev HO:=c Hu (c rD rD)
abbrev HQ:=C 51 (C 15 (C 18 (b G8 G8) (D 6 Hm Hs)) (C 6 (t Hs Hu) (r Hw Hw))) (C 6 (C 21 (A 12 (A 6 (i rH rH) rK) (A 6 rK rK)) (D 12 (A 5 (f (l HC HC) (a (a (q (k e5 (v HD HD)) rM) Hz) (c HI HI))) (h (f (h (e qH iL) (e iM iM)) (a (q HJ rM) HL)) HN)) Hm)) (j HO HO))
abbrev rO:=my 15 64 27
abbrev HR:=b rO rO
abbrev HS:=b HR HR
abbrev HT:=my 9 64 37
abbrev cC:=d b2 iB
abbrev HU:=f aT cC
abbrev rP:=e i3 e3
abbrev HV:=d iB iB
abbrev HW:=B 9 HT (B 9 HT (A 9 (a (g cC cC) (m cC (g HU HU))) (a (C 5 (h rE rE) (j (e a7 a7) rP)) (g HV HV))))
abbrev HX:=B 9 HW HW
abbrev HY:=a (w gS h4) (f bY (a bJ bJ))
abbrev HZ:=my 2 16 4
abbrev jK:=c HZ HZ
abbrev H0:=mr 3 5
abbrev rQ:=my 5 32 15
abbrev rR:=f cN bH
abbrev H1:=mz 5 8 1
abbrev H2:=a (a (f bF rR) (b H1 H1)) (f bO i5)
abbrev H3:=B 1 H2 H2
abbrev H4:=s (o (f (my 2 32 17) (a HY HY)) (c (a (E 1 jK (a (H 1 aR (b H0 (my 3 5 2))) eW)) eC) (b rQ (b rQ rQ)))) (u H3 H3)
abbrev H5:=f cZ (c cZ (b cZ BU))
abbrev H6:=b (mz 5 10 5) (my 5 10 10)
abbrev H7:=a eX H6
abbrev H8:=b H7 H7
abbrev H9:=c H8 H8
abbrev Ia:=b (C 5 (a H5 H5) (c (a (H 5 b0 (S 5 b0 (L 3 (o aS aS) (S 3 h0 mZ)))) (b oO oO)) (a iF iF))) (g H9 H9)
abbrev Ib:=a (g (g (d cO z2) dK) (g cA cA)) (d eC eC)
abbrev Ic:=B 1 Ib Ib
abbrev Ie:=y Ic Ic
abbrev If:=D 4 Ie Ie
abbrev Ig:=B 36 (C 36 (b rO (b HS HS)) (D 18 HX HX)) (C 16 (A 10 (B 5 H4 H4) (A 5 Ia Ia)) (A 8 If If))
abbrev Ih:=a p3 p3
abbrev Ii:=e (l (a jB Ih) (o fV fV)) (e (f a8 (d aU aU)) Ey)
abbrev Ij:=j Ii Ii
abbrev Ik:=C 6 Ij Ij
abbrev Il:=d cY mX
abbrev Im:=a (a Il i7) FZ
abbrev Io:=a i8 (a fW (g (b mJ mJ) fJ))
abbrev rS:=a cY d9
abbrev Ip:=b m4 m4
abbrev Iq:=my 2 3 1
abbrev Ir:=a (c Iq Iq) a2
abbrev jL:=a iU Ir
abbrev Is:=a Ip (c jL jL)
abbrev It:=d Is Is
abbrev Iu:=d It It
abbrev Iv:=g iY iY
abbrev Iw:=l (a dV (a Iv Iv)) GX
abbrev Ix:=F 2 Iw Iw
abbrev Iy:=mz 6 7 3
abbrev f3:=x c9 B2
abbrev Iz:=f b4 pW
abbrev IA:=b (b (g (x fO (i (b Iy Iy) (g f3 bK))) (d jB jB)) mF) (b dH (b dH (b dH (g pW (d eA (d Iz Iz))))))
abbrev rT:=b (my 6 10 10) (mz 6 10 6)
abbrev IB:=d bZ rT
abbrev IC:=g IB IB
abbrev f4:=c bM bM
abbrev ID:=k zJ (f g6 (g f4 f4))
abbrev IE:=y (b IC IC) (F 1 ID ID)
abbrev IF:=u IE IE
abbrev IG:=C 8 (i IA IA) (F 4 IF IF)
abbrev IH:=b (mz 9 15 9) (my 9 15 15)
abbrev rU:=f aW dZ
abbrev II:=f (k i6 (c rU rU)) (b o6 o6)
abbrev IJ:=h (b IH IH) (F 1 II II)
abbrev IK:=y IJ IJ
abbrev IL:=k aQ (w aQ (f aQ BB))
abbrev IM:=k aQ IL
abbrev IN:=b IM IM
abbrev IP:=c IN IN
abbrev IQ:=c cT cT
abbrev IR:=d IQ IQ
abbrev jM:=q aR dZ
abbrev IT:=c jM jM
abbrev IU:=d IT IT
abbrev rV:=g IU IU
abbrev jN:=v cL cL
abbrev IV:=g (b q5 bN) jN
abbrev IW:=b oG oG
abbrev f5:=g IW fJ
abbrev IX:=d jM jM
abbrev IY:=b IX IX
abbrev IZ:=c (w IV (b f5 f5)) (c IY IY)
abbrev I0:=F 1 IZ IZ
abbrev I1:=a f5 fW
abbrev I2:=b I1 I1
abbrev I3:=my 3 16 12
abbrev rW:=mz 5 15 4
abbrev rX:=my 5 15 12
abbrev I4:=c (b rW (b rW (f b4 (f b4 (f b4 eA))))) (b rW (b rX (b rX rX)))
abbrev I5:=b (j I2 (f (t I3 (r I3 rP)) I2)) (g I4 I4)
abbrev I6:=c b6 b6
abbrev I7:=c I6 I6
abbrev I8:=b o7 o7
abbrev I9:=k (v (f i3 Fz) (v I7 I7)) (X 9 0 0 I8 (V I8))
abbrev Ja:=u I9 I9
abbrev cD:=my 5 16 9
abbrev Jb:=a (w (f H0 Fw) (b d7 d7)) (b cA cA)
abbrev Jc:=l (f cD (f cD (c cD (b cD (b cD (m b0 (m a2 (a d7 d7)))))))) (o Jb Jb)
abbrev Jd:=y Jc Jc
abbrev jO:=my 6 16 9
abbrev Je:=w cH (f cH dA)
abbrev Jf:=b Je Je
abbrev Jg:=b nM BC
abbrev Jh:=r (B 1 iX iX) (g (c (r jO (r jO (z iR (o iR iR)))) (a Jf Jf)) (g Jg Jg))
abbrev rY:=my 7 16 7
abbrev Ji:=b rY rY
abbrev Jj:=b rY (b Ji Ji)
abbrev Jk:=c Jj Jj
abbrev Jl:=my 4 8 1
abbrev Jm:=a (g (d iL (b Jl Jl)) e0) (g e0 e0)
abbrev rZ:=my 4 6 3
abbrev r0:=mz 6 8 3
abbrev Jn:=k aW qW
abbrev Jo:=my 6 32 18
abbrev Jp:=b jO jO
abbrev Jq:=b Jp Jp
abbrev Jr:=g (f cY dO) dK
abbrev Js:=mz 5 10 3
abbrev Jt:=b Jr (d bI (b Js Js))
abbrev Ju:=f bY dX
abbrev Jv:=F 1 (o Jt Jt) (c (b Jr (f bZ (f bZ (Y 5 0 0 nS (U bZ))))) (f Ju (c Ju (a (c GV GW) (c oU oU)))))
abbrev Jw:=t Jv Jv
abbrev Xr:=A 273 (B 168 (C 28 (C 14 (A 8 (B 4 (i qV zU) (y GH GH)) (A 4 GR GR)) q0) (C 14 q0 q0)) (B 84 HQ HQ)) (F 129 (C 72 Ig Ig) (F 64 (B 28 (W (B 12 Ik Ik) (B 8 (m (j (n Im Im) (j Io (d (l (a rS iS) (h i5 (n rS rS))) Io))) (g Iu Iu)) (F 4 Ix Ix))) (F 14 IG IG)) (B 35 (F 14 (F 7 (D 4 IK IK) (G 4 (t (g IP IP) (b (b (g (F 3 (c (ml 2 8 0 7 5 0) Ir) (g (g bL AT) dA)) IR) rV) (b rV rV))) (u I0 I0))) (C 8 (i I5 I5) (F 4 Ja Ja))) (F 17 (C 10 (A 4 Jd Jd) (F 5 Jh Jh)) (C 12 (D 5 (a Jk Jk) (t (B 1 Jm Jm) (c (b (a (a (g oS (b rZ rZ)) (b r0 r0)) (a Jn Jn)) (b Jo Jo)) (a Jq Jq)))) (F 6 Jw Jw))))))
abbrev c2:=mz 32 247 17
abbrev r1:=b c2 c2
abbrev jP:=b c2 r1
abbrev jQ:=mz 64 247 34
abbrev Jx:=a q8 aA
abbrev r2:=e a3 c0
abbrev Jy:=a a3 cG
abbrev r3:=a Jy Jy
abbrev Jz:=a Hp r3
abbrev JA:=my 3 123 108
abbrev JB:=b dT dT
abbrev JC:=c JB JB
abbrev eD:=g JC JC
abbrev JD:=e dV (m (d (k bX (c (my 3 6 4) IW)) (f dT zS)) eD)
abbrev JE:=e JD JD
abbrev r4:=a hO aH
abbrev JF:=a (a r4 r4) b1
abbrev jR:=a Hn b1
abbrev JG:=a r4 aF
abbrev JH:=a (a JF (a JG JG)) (a r3 r3)
abbrev JI:=my 3 247 219
abbrev r5:=e cW cJ
abbrev JJ:=a r5 cB
abbrev JK:=d (e (e cU r5) JJ) (d rB rB)
abbrev JL:=y JK JK
abbrev JM:=d cB cB
abbrev JN:=d JJ (a JM JM)
abbrev JO:=B 1 JN JN
abbrev JP:=u JO JO
abbrev JQ:=mz 8 30 4
abbrev JR:=d wG (b JQ JQ)
abbrev JS:=c o5 o5
abbrev JT:=d b9 b9
abbrev JU:=v (c aK aK) jH
abbrev JV:=g fL fL
abbrev JW:=i JS (c (a (g (b oS JT) JU) (k bM (w bM JU))) (a JV JV))
abbrev JX:=j JW JW
abbrev JY:=f aW iI
abbrev JZ:=b JY JY
abbrev J0:=v (B 1 i9 Il) (v JZ JZ)
abbrev J1:=h JS (e J0 J0)
abbrev r6:=A 6 (l J1 J1) JX
abbrev r7:=B 39 (C 16 (r (A 4 (d (c (h (e dI (e a3 Jx)) (e r2 r2)) Jz) (c JA (b JA Jz))) (h JE JE)) (d (c (h (e JF jR) (e jR jR)) JH) (c JI (b JI JH)))) (A 8 (D 4 JL JL) (A 4 JP JP))) (A 20 (A 10 (A 6 (b qI (b JR JR)) JX) r6) (A 10 r6 r6))
abbrev J2:=my 6 123 105
abbrev r8:=e (a jD cB) (a fV (a aE bA))
abbrev J3:=r J2 (r J2 (l r8 (n r8 r8)))
abbrev r9:=mz 8 17 3
abbrev J4:=a (m iY eD) (b r9 (b r9 r9))
abbrev J5:=a eD eD
abbrev J6:=a J5 J5
abbrev jS:=b iO iO
abbrev J7:=mz 4 6 3
abbrev J8:=d eR eR
abbrev J9:=c J7 (b J7 J8)
abbrev jT:=b mQ xT
abbrev Ka:=a jT jT
abbrev Kb:=c Hj aK
abbrev jU:=c h9 h9
abbrev Kc:=f bO aF
abbrev Kd:=a (a (w Kb Hb) jU) (b Kc Kc)
abbrev Ke:=b d5 d5
abbrev Kf:=v Ke Ke
abbrev jV:=a Kf Kf
abbrev f6:=a jV jV
abbrev Kg:=a (c (my 3 15 12) (c (my 3 15 8) jG)) f6
abbrev Kh:=f hH (c hH hH)
abbrev sA:=c f6 f6
abbrev eE:=c (mz 2 14 1) (my 2 14 7)
abbrev Ki:=my 2 7 0
abbrev Kj:=a a4 (c Ki Ki)
abbrev sB:=c eE Kj
abbrev Kk:=my 5 16 1
abbrev Kl:=m dC dQ
abbrev Km:=d Kl Kl
abbrev Kn:=g Km Km
abbrev Ko:=my 2 7 5
abbrev Kp:=a (c (E 1 Ko (E 1 Ko (T 1 a0 gU))) jA) jU
abbrev Kq:=b qX qX
abbrev Kr:=h (c (z (e (a (f (my 2 12 11) (a aK aA)) (a bM CP)) (a Bf d3)) (e Kd Kd)) (a (c Kg Kg) (a Kh sA))) (y (a (a (f eE (f eE sB)) (d dU (b Kk Kk))) (a Kn Kn)) (h BX (a (o Kp Kp) Kq)))
abbrev Ks:=my 2 123 101
abbrev sC:=e (a jD oM) (a (e aE h8) oM)
abbrev Kt:=e (a (c oF oF) fM) (a (e fK G9) fM)
abbrev Ku:=o Kt Kt
abbrev Kv:=c rF rG
abbrev Kw:=g Kv Kv
abbrev Kx:=w J8 (c Kw Kw)
abbrev Ky:=u (a Kh (a Kx Kx)) HN
abbrev Kz:=h Ky Ky
abbrev KA:=a r2 b1
abbrev KB:=a h2 Hq
abbrev KC:=a e4 e4
abbrev KD:=a A5 aF
abbrev sD:=a (a r5 cV) Bx
abbrev KE:=B 6 (d (h (e h2 jR) (e KA KA)) (a KB (a KC KC))) (i (d (h (e dI q9) (e KD KD)) KB) (l sD (n sD sD)))
abbrev KF:=B 247 (b jQ jQ) (B 247 jQ (C 117 (C 65 r7 r7) (C 52 r7 (D 33 (A 10 (t (t J3 J3) (i (a (b J4 J4) (b J6 J6)) (a (i (b dV dV) (a (c (g (t rZ CN) (c jS jS)) (g J9 J9)) (b eD eD))) (a (k (v fL fL) (b jT jT)) (b Ka Ka))))) (D 5 Kr Kr)) (D 18 (A 8 (B 4 (l (o Ks sC) (z Ks (o sC sC))) (u Ku Ku)) (A 4 Kz Kz)) (D 9 KE KE))))))
abbrev KG:=B 247 jQ KF
abbrev sE:=b r1 r1
abbrev sF:=b sE sE
abbrev KH:=b sF sF
abbrev sG:=b jP jP
abbrev KI:=b c2 sG
abbrev KJ:=b c2 sE
abbrev KK:=b sG sG
abbrev KL:=c (b c2 (b KJ KJ)) (b KK KK)
abbrev jW:=b c2 sF
abbrev KM:=b jW jW
abbrev Xy:=F 1239 (F 620 (F 123 (B 246 Fe Fe) (D 123 (c Fh Fh) (B 123 (d Fi Fi) (B 123 (d i2 i2) (B 123 (d i0 i0) (b (F 62 (B 61 Fj (B 61 Fj (C 31 (A 15 Fu Fu) (C 16 FD (A 8 FI FI))))) (F 31 FV FV)) (d i1 i1))))))) (F 310 Gy Gy)) (C 247 (D 247 (B 247 Xr (B 247 (d jP jP) KG)) (B 247 (d KH KH) (B 247 (d KI KI) KG))) (D 247 (c KL KL) (B 247 (d KM KM) (B 247 (d jW jW) KF))))
abbrev sH:=A 4625 (C 2982 (A 1122 z9 z9) (B 1470 (B 756 n2 n2) (B 714 n2 (A 357 C6 C6)))) (F 2474 (C 626 (A 732 (F 427 Ds (D 244 iQ (B 122 Du Du))) (F 366 Ds (D 183 iQ (B 122 (B 61 fR Dq) Dr)))) (A 316 (D 155 DX DX) (F 158 EI EI))) Xy)
lemma Zw:Aug 64 924 985 29553 0 0 0:=C 19702 sH (C 9851 sH sH)
abbrev KN:=my 7 519 146
abbrev KO:=my 3 519 146
abbrev KP:=q (a aR a1) aD
abbrev KQ:=a KP KP
abbrev sI:=a aG aG
abbrev sJ:=T 0 aD g0
abbrev KR:=e aG (T 1 aD (q aS a1))
abbrev sK:=e (a (a KQ KQ) (a sI (a aG sJ))) (a (e sI KR) (a sI (a aG (a dL cS))))
abbrev jX:=a cG cG
abbrev KS:=e aA Ar
abbrev KT:=e jX (e aF KS)
abbrev jY:=e aH (k a6 aA)
abbrev sL:=a aA dO
abbrev c3:=a jX (a sL cQ)
abbrev KU:=k bN jF
abbrev KV:=a KU KU
abbrev sM:=a KV KV
abbrev KW:=f (mz 2 18 2) dF
abbrev KX:=mz 4 10 1
abbrev KY:=a jJ (b KX KX)
abbrev KZ:=c KY KY
abbrev K0:=a KZ KZ
abbrev jZ:=k bW GF
abbrev K1:=c jZ jZ
abbrev sN:=mz 4 8 1
abbrev sO:=b sN sN
abbrev j0:=a bD aZ
abbrev j1:=a (a aU aB) j0
abbrev j2:=a b5 (a aM sJ)
abbrev K2:=a j2 j2
abbrev j3:=e aD (T 1 aI mN)
abbrev sP:=e aM j3
abbrev K3:=e b5 sP
abbrev K4:=l (f (my 2 130 125) (a j1 j1)) (u K2 (e K3 K3))
abbrev K5:=A 4 (c (i (a sM sM) (i sM (a (i jF (k (t d5 (r d5 bL)) jF)) (c KW KW)))) (a (a K0 K0) (a (c q3 q3) (a (a K1 K1) (a (c sO sO) (m jI (Z 4 0 0 (U (V (U q6))) (V jI)))))))) (y K4 K4)
abbrev K6:=D 7 K5 K5
abbrev K7:=mz 8 32 4
abbrev K8:=mz 8 16 4
abbrev K9:=e (b K7 K7) (e (b K8 K8) (a (g FW fW) IR))
abbrev La:=e K9 K9
abbrev j4:=T 1 aI nX
abbrev Lb:=e aM (e aD j4)
abbrev Lc:=a (e b5 Lb) j2
abbrev Ld:=mz 4 65 2
abbrev Le:=a jZ jZ
abbrev Lf:=mz 4 33 1
abbrev Lg:=a (a Le Le) (b Lf Lf)
abbrev Lh:=a Lg Lg
abbrev Li:=j (h La La) (d (e (o Lc Lc) (a (e pM (e d1 (e cX (a x8 (b (my 4 5 5) (mz 4 5 4)))))) (b Ld Ld))) (a Lh Lh))
abbrev Lj:=B 7 Li Li
abbrev Lk:=A 28 (D 14 K6 K6) (B 14 Lj Lj)
abbrev Ll:=E 112 (C 6 (b KN KN) (C 6 (b KO KO) (i (l sK (n sK sK)) (d (e (e KT KT) (a (e jX (e cG jY)) c3)) (a (a (a (a dU aF) (a aU AN)) c3) (a c3 c3)))))) (D 56 Lk Lk)
abbrev j5:=C 118 Ll Ll
abbrev Lm:=C 236 j5 j5
abbrev Ln:=k eZ f4
abbrev Lo:=a Ln Ln
abbrev j6:=a Lo Lo
abbrev sQ:=c d3 d3
abbrev Lp:=f dJ bJ
abbrev Lq:=e dQ Lp
abbrev sR:=e j6 (e sQ (e jU (c Lq DA)))
abbrev Lr:=e (a j6 j6) sR
abbrev Ls:=b hS hS
abbrev Lt:=e j6 (e sQ (e jU (k Kb Ls)))
abbrev Lu:=e Lt Lt
abbrev Lv:=a fC dF
abbrev Lw:=a (a (a jG jG) j0) (a Lv Lv)
abbrev Lx:=my 3 260 219
abbrev Ly:=e jX (a f1 cQ)
abbrev j7:=e aH (a bX cR)
abbrev Lz:=i (x (my 4 259 106) (h Lr Lu)) (t (f (my 2 260 252) (a Lw Lw)) (t Lx (r Lx (e (e Ly Ly) (a (e b8 (e cG j7)) c3)))))
abbrev LA:=D 6 Lz Lz
abbrev LB:=h Lr (e sR sR)
abbrev LC:=t LB LB
abbrev LD:=D 6 LC LC
abbrev LF:=m l8 (a bM bM)
abbrev LG:=a (c LF LF) (c nY nY)
abbrev LH:=c eZ fZ
abbrev LI:=g LH LH
abbrev LJ:=a LI LI
abbrev LK:=h (a (a LG LG) (a (a LJ LJ) (a sQ (a f4 (a Ls f4))))) Lu
abbrev LL:=u LK LK
abbrev LM:=mz 8 32 3
abbrev LN:=b LM LM
abbrev sS:=mz 8 17 4
abbrev j8:=e iW Lq
abbrev LO:=n j8 j8
abbrev LP:=h (b LN LN) (h Kq (y (b sS sS) LO))
abbrev LQ:=l LP LP
abbrev LR:=A 4 LQ LQ
abbrev eF:=my 3 6 3
abbrev LS:=b mM g1
abbrev LU:=a (c (my 3 6 5) (c eF aY)) (a LS LS)
abbrev LV:=a LU LU
abbrev sT:=mz 4 65 1
abbrev LW:=a (a LV LV) (b sT (b sT sT))
abbrev LX:=my 6 16 14
abbrev f7:=a a7 aD
abbrev LY:=a f6 f6
abbrev LZ:=c LY LY
abbrev L0:=my 2 5 3
abbrev L1:=o (mz 3 5 2) (E 1 L0 nX)
abbrev L2:=h aH (a (F 1 cF cF) bV)
abbrev L3:=b (mz 3 33 3) (my 3 33 33)
abbrev sU:=a (a f1 aF) L3
abbrev L4:=a e4 (b (mz 3 34 3) (my 3 34 34))
abbrev L5:=d (e (h b8 (h aF L2)) sU) (a L4 L4)
abbrev L6:=b o4 o4
abbrev sV:=my 6 16 16
abbrev L7:=b sV sV
abbrev sW:=my 6 8 8
abbrev L8:=b sW sW
abbrev L9:=my 6 65 65
abbrev Ma:=b L9 L9
abbrev Mb:=b L5 (a (a L6 (a L7 (a L8 cC))) Ma)
abbrev Mc:=e sU sU
abbrev f8:=b (mz 3 65 3) (my 3 65 65)
abbrev Md:=d (h (e (b (mz 3 64 3) (my 3 64 64)) (e b8 (e aF jY))) Mc) (a (a (a (a CZ aF) b8) f8) (a (a (a sL aF) L3) f8))
abbrev Me:=my 6 130 125
abbrev Mf:=b Md (a (a (a (a (a f5 L8) L7) L6) Ma) (b Me Me))
abbrev j9:=b sV (mz 6 16 6)
abbrev f9:=b sW (mz 6 8 6)
abbrev Mg:=my 5 6 3
abbrev Mh:=a CL (a j9 (a f9 (g bK (b Mg Mg))))
abbrev sX:=b eF eF
abbrev Mi:=b (my 6 33 33) (mz 6 33 6)
abbrev sY:=a (a (a f9 (g sX (g aL aL))) j9) Mi
abbrev Mj:=b Md (a (a (b (my 6 64 64) (mz 6 64 6)) Mh) (a sY sY))
abbrev Mk:=i aN (G 3 aC bL)
abbrev kA:=i aH Mk
abbrev Ml:=i b8 (i aF kA)
abbrev kB:=a pV pV
abbrev sZ:=a (a kB kB) f8
abbrev Mm:=d (d (i (a qU qU) Ml) sZ) (d sZ sZ)
abbrev s0:=mz 6 6 6
abbrev Mn:=m cH (X 0 0 0 s0 (V s0))
abbrev s1:=a Mn Mn
abbrev kC:=b L5 (a sY (a (a s1 s1) Mi))
abbrev Mo:=my 6 260 251
abbrev kD:=T 1 aD (a aS a1)
abbrev Mp:=e aM kD
abbrev Mq:=e b5 Mp
abbrev Mr:=mz 2 65 1
abbrev Ms:=a Mq (c Mr Mr)
abbrev kE:=a Ms K2
abbrev Mt:=t (i kC kC) (r Mo (r Mo (l kE (n kE kE))))
abbrev Mu:=D 9 Mt Mt
abbrev Mv:=A 36 (B 18 (C 6 (A 6 (C 6 (c LW LW) (i (a (a (r LX (r LX (l f7 (n f7 f7)))) sA) LZ) (i LZ (i sA (i (c jV jV) (c (t (my 3 9 7) (e (L 1 bX bX) L1)) (c d4 d4))))))) (j Mb Mb)) (j Mf Mf)) (C 12 (j Mj Mj) (A 6 (r Mm Mm) (j kC kC)))) (C 18 Mu Mu)
abbrev Mw:=b (mz 9 16 9) (my 9 16 16)
abbrev Mx:=c (mr 2 16) bO
abbrev My:=F 2 (b Mw Mw) (d (u d1 (o Mx Mx)) (b iN iN))
abbrev Mz:=mz 4 19 2
abbrev MA:=b Mz Mz
abbrev MB:=c MA MA
abbrev MC:=c MB MB
abbrev MD:=c MC MC
abbrev ME:=a (y My My) (d MD MD)
abbrev MF:=b (my 4 18 9) oW
abbrev s2:=my 2 9 6
abbrev s3:=a (w aW (b (mz 5 6 5) (my 5 6 6))) rT
abbrev MG:=a s3 (b (my 6 21 21) (mz 6 21 6))
abbrev MH:=f (e MF (e (f s2 (b (my 3 9 6) Bb)) (a Lp g1))) (b MG MG)
abbrev MI:=B 1 MH MH
abbrev MJ:=a fN cS
abbrev MK:=mz 4 20 2
abbrev ML:=a (c MJ MJ) (b MK MK)
abbrev MM:=d ML ML
abbrev s4:=d MM MM
abbrev MN:=q j4 cT
abbrev MO:=c MN (a b2 Fs)
abbrev MP:=my 2 18 9
abbrev MQ:=my 2 10 7
abbrev MR:=e (m dC g1) (E 1 MQ (E 1 MQ g3))
abbrev MS:=my 2 5 0
abbrev MT:=C 10 (B 4 ME ME) (D 6 (u MI MI) (B 6 (b s4 s4) (B 6 s4 (i (n (n MO MO) (d (c MN (c (mz 2 18 1) MP)) MF)) (n (n MR MR) (d (a (b (mr 4 9) (ml 4 9 0 25 3 0)) (c bZ (a a2 (c MS MS)))) (c nT nT)))))))
abbrev s5:=m bW iI
abbrev MU:=mz 10 10 10
abbrev s6:=m (f bY H6) (X 0 0 0 MU (V MU))
abbrev MV:=g (Z 6 1 0 (d (Z 2 1 0 l9 (V fH)) s5) (V (d s5 s5))) s6
abbrev MW:=b (mz 13 19 13) (my 13 19 19)
abbrev MX:=g (F 1 MV MV) (m MW (g (f dW (f dW (f dW (f dW Ab)))) MW))
abbrev MY:=f MP (b (mz 5 18 5) (my 5 18 18))
abbrev MZ:=d MY (b (my 10 18 18) (mz 10 18 10))
abbrev M0:=f L0 iJ
abbrev M1:=a jN jN
abbrev M2:=f bY rT
abbrev M3:=h (d MY (b (mz 11 18 11) (my 11 18 18))) (d (a (z (my 2 9 5) (F 2 iI (l dZ (z aW B1)))) M2) (m M2 (b (my 10 12 12) (mz 10 12 10))))
abbrev M4:=F 5 (y MX MX) (s (e (b MZ MZ) (g (f (a (k i6 (c M0 M0)) M1) (b s3 s3)) (b s6 s6))) (y M3 M3))
abbrev M5:=B 9 M4 M4
abbrev s7:=B 18 M5 M5
abbrev M6:=e Mc (a (e b8 (e aF j7)) f8)
abbrev M7:=a (a (a b8 (a dU cQ)) f8) (b (mz 3 130 3) (my 3 130 130))
abbrev M8:=d M6 M7
abbrev M9:=n gU gU
abbrev Na:=f bY cS
abbrev Nb:=m a2 Ct
abbrev Nc:=d (d (z (my 2 65 36) (e (a f7 aM) sP)) Mh) (a (b (my 10 32 32) (mz 10 32 10)) (a (b (my 10 16 16) (mz 10 16 10)) (g (d Na Cr) (g Nb Nb))))
abbrev Nd:=C 9 (j (j M6 M8) (j M7 M8)) (A 4 (C 5 (d (c (mz 2 130 1) (my 2 130 65)) (b (mz 7 130 7) (my 7 130 130))) (d (a (a (a (a (E 4 bF (h M9 M9)) Cw) iN) (b (mz 5 33 5) (my 5 33 33))) (b (mz 5 65 5) (my 5 65 65))) (b (mz 5 130 5) (my 5 130 130)))) (h Nc Nc))
abbrev Nf:=B 18 Nd Nd
abbrev Ng:=B 36 Nf Nf
abbrev Nh:=a dL h1
abbrev eG:=a Nh Nh
abbrev s8:=e (e (a (a b5 eG) j2) Ms) kE
abbrev s9:=u s8 s8
abbrev tA:=s s9 s9
abbrev Ni:=a aX aX
abbrev Nj:=a (e aX (e aB KS)) j1
abbrev bQ:=C 17 (C 8 tA tA) (C 9 tA (C 5 s9 (x s8 (h (e (a Ni (a aX (a aB (a aA (m aC b6))))) (a (a (a (a A4 aA) aB) j0) j1)) (e Nj Nj)))))
abbrev tB:=my 2 519 478
abbrev Nk:=a eG eG
abbrev tC:=a bA sJ
abbrev tD:=a eG tC
abbrev eH:=T 1 aD j4
abbrev Nl:=e aM eH
abbrev gA:=mz 2 17 1
abbrev Nm:=c gA gA
abbrev tE:=a eG (a (a dE dE) Nm)
abbrev Nn:=a Mq tD
abbrev kF:=a Nn (a tE tE)
abbrev tF:=a dU dU
abbrev tG:=e aX (e aB j7)
abbrev tH:=h (e (a tF tF) tG) (e tG tG)
abbrev tI:=g b0 b0
abbrev gB:=a tI tI
abbrev kG:=a gB gB
abbrev No:=k aJ cR
abbrev tJ:=a aX (a aB (a No dX))
abbrev Np:=f tD tJ
abbrev kH:=o kF kF
abbrev Nq:=j kH (z kF kH)
abbrev Nr:=a (a Ni (a aX (a aB (a pU Af)))) (a tJ tJ)
abbrev Ns:=d tH Nr
abbrev kI:=B 30 bQ (C 18 (C 10 (z tB (z tB (u tB (e (e (a Nk tD) (a (e eG Nl) tE)) kF)))) (A 5 (d (x (e (e Nk (e (a bA bA) Lb)) Nn) tH) (a (a (a kG kG) (a kG (a gB (a Cs (b (mz 5 11 5) (my 5 11 11)))))) (a Np Np))) Nq)) (A 9 (j (j tH Ns) (j Nr Ns)) (C 5 (l kH kH) Nq)))
abbrev Nt:=B 63 kI kI
abbrev Nu:=B 159 Nt (B 96 kI (B 63 bQ kI))
abbrev kJ:=B 33 bQ bQ
abbrev tK:=B 66 kJ kJ
abbrev Nv:=B 132 bQ tK
abbrev kK:=a dO dO
abbrev kL:=a kK kK
abbrev tL:=a (e kL (e aF (e aA AK))) c3
abbrev Nw:=h (e (a (a kL kL) c3) tL) (e tL tL)
abbrev Nx:=t Nw Nw
abbrev tM:=C 6 Nx Nx
abbrev tN:=my 9 519 88
abbrev Ny:=B 69 kJ (B 36 bQ (C 12 (C 12 tM tM) (d tM (b tN (b tN tN)))))
abbrev Nz:=D 270 (B 165 Nt Nv) (B 135 Ny Ny)
abbrev bC:=my 13 65 36
abbrev kM:=b bC bC
abbrev NA:=b bC (b kM kM)
abbrev tO:=i aB (i aA Az)
abbrev NB:=i aX tO
abbrev kN:=my 7 65 36
abbrev eI:=d a4 a4
abbrev eJ:=g eI eI
abbrev gC:=a eJ eJ
abbrev NC:=a gC gC
abbrev ND:=E 6 bF (F 3 f3 f3)
abbrev NE:=a ND (k aQ eJ)
abbrev NF:=A 7 NC (A 7 gC NE)
abbrev NG:=B 7 kN NF
abbrev NH:=W bC (W bC (W bC (W bC (W bC (W bC (C 7 (B 6 (my 6 65 36) (j NB NB)) NG))))))
abbrev kO:=b kN kN
abbrev kP:=b kO kO
abbrev NI:=c kP kP
abbrev NJ:=d (c (b NF kO) kP) NI
abbrev NK:=D 14 (D 13 NA (W kM NH)) (B 7 NJ NJ)
abbrev kQ:=my 27 65 36
abbrev NL:=T 0 d9 d9
abbrev NM:=f (my 2 32 20) (a NL NL)
abbrev NN:=e NM (e b7 (a (f bF iU) eW))
abbrev tP:=n NN NN
abbrev NO:=h kK L2
abbrev NP:=h (a bT aF) NO
abbrev NQ:=my 6 32 12
abbrev NR:=my 6 16 5
abbrev cE:=a iU b2
abbrev kR:=d cE cE
abbrev kS:=d cE kR
abbrev NS:=b kQ kQ
abbrev NT:=b (B 9 kQ (B 9 kQ (C 5 (l tP tP) (j tP (d NP (a (b NQ NQ) (a (b NR NR) kS))))))) (b NS NS)
abbrev tQ:=D 18 NK (B 9 NT NT)
abbrev NU:=C 7 NI (D 7 kP (B 7 kO NG))
abbrev tR:=F 54 tQ (D 27 NK (D 14 (D 13 NA (W (b bC kM) NH)) (B 7 NU NU)))
abbrev NV:=A 198 (G 99 (C 45 tQ tQ) tR) (A 99 tR tR)
abbrev c4:=my 27 65 35
abbrev NW:=a c0 cG
abbrev NX:=e c0 j7
abbrev NY:=j (e (a cJ aG) (e aG kD)) (h NW NX)
abbrev NZ:=my 2 32 10
abbrev N0:=my 2 8 2
abbrev N1:=c N0 N0
abbrev tS:=a (c NZ NZ) (a jK (a N1 hG))
abbrev N2:=c tS tS
abbrev N3:=E 5 tS NY
abbrev kT:=b c4 c4
abbrev kU:=b kT kT
abbrev kV:=b kU kU
abbrev bR:=my 13 65 35
abbrev tT:=b bR bR
abbrev N4:=mz 6 32 3
abbrev tU:=G 3 aC e1
abbrev N5:=i fG tU
abbrev N6:=i aB (i aA N5)
abbrev tV:=my 7 65 35
abbrev N7:=a e1 fG
abbrev N8:=A 7 NC (A 7 gC (A 7 eJ (G 7 a4 (E 6 qN (j N7 N7)))))
abbrev N9:=B 7 tV N8
abbrev Oa:=W bR (W bR (W bR (W bR (W bR (C 7 (B 6 (my 6 65 35) (A 6 (b N4 N4) (j N6 N6))) N9)))))
abbrev tW:=b tV tV
abbrev tX:=b tW tW
abbrev tY:=c (b N8 tW) tX
abbrev Ob:=d tY (c tX tX)
abbrev eK:=my 15 65 35
abbrev Oc:=e b7 (a oK eW)
abbrev Od:=e NM Oc
abbrev tZ:=n Od Od
abbrev Oe:=a c0 aF
abbrev Of:=my 5 6 0
abbrev Og:=a i8 (a fW (g aY (b Of Of)))
abbrev Oh:=my 6 33 11
abbrev Oi:=b Oh Oh
abbrev Oj:=j tZ (d (h Oe NO) (a Og Oi))
abbrev Ok:=B 5 eK Oj
abbrev t0:=o dJ dJ
abbrev t1:=h aM (h aD (T 2 aI t0))
abbrev t2:=h (a n4 Nm) t1
abbrev t3:=B 4 (my 4 65 35) (u t2 t2)
abbrev Ol:=s t3 t3
abbrev Om:=p (B 5 Ok Ok) (p (b eK (b eK eK)) (p eK (p eK (C 8 N9 Ol))))
abbrev On:=n cP cP
abbrev Oo:=my 7 32 11
abbrev gD:=q a5 a5
abbrev kW:=Y 7 0 0 gD (U eE)
abbrev t4:=my 14 16 8
abbrev Op:=mz 5 14 4
abbrev Oq:=mz 8 14 5
abbrev Os:=b t4 t4
abbrev t5:=a (g (d bE (b Op Op)) (b Oq Oq)) Os
abbrev t6:=b t5 t5
abbrev Ot:=b (b (d (s Ed (h On On)) (b Oo Oo)) (a (g (d gD kW) (d gD (d kW kW))) (b (mz 14 16 7) t4))) t6
abbrev t7:=f aQ eI
abbrev Ou:=m eI (m a4 (g t7 t7))
abbrev Ov:=my 7 33 21
abbrev Ow:=b Ov Ov
abbrev t8:=b Ow Ow
abbrev Ox:=my 7 33 17
abbrev Oy:=b Ox Ox
abbrev Oz:=b Oy Oy
abbrev OA:=c Oz Oz
abbrev OB:=A 7 (c Ot (b t6 t6)) (b (d (c (b (A 7 Ou NE) (a gC (a eJ (b (mz 7 9 7) (my 7 9 9))))) t8) (c t8 t8)) (d OA OA))
abbrev OC:=B 9 c4 (C 5 (l tZ tZ) Oj)
abbrev kX:=c fN fN
abbrev kY:=g kX kX
abbrev t9:=a kY kY
abbrev OD:=f cY dK
abbrev OE:=e (a t9 t9) (e t9 (a OD (f hG (f hG eW))))
abbrev OF:=my 14 65 33
abbrev OG:=b OF OF
abbrev kZ:=my 7 65 42
abbrev OH:=a a9 a9
abbrev OI:=h OH (a i3 hZ)
abbrev uA:=h (a bT aB) OI
abbrev OJ:=e aG (a cO h1)
abbrev OK:=e (a cP bA) OJ
abbrev uB:=u OK OK
abbrev OL:=s uA uB
abbrev OM:=b (B 7 kZ OL) (b kZ (b kZ kZ))
abbrev gE:=my 9 65 30
abbrev ON:=my 2 32 7
abbrev OO:=my 2 11 0
abbrev k0:=a jK (a b9 (c OO OO))
abbrev OP:=a (c ON ON) k0
abbrev OQ:=e (a f7 aG) (e aG j3)
abbrev OR:=a f1 aB
abbrev OS:=mr 2 9
abbrev OT:=B 5 gE (E 5 OP (E 5 OP (x OQ (h OR (h OH (h aA (z aT (o OS OS))))))))
abbrev uC:=b gE gE
abbrev uD:=b gE uC
abbrev k1:=b gE (b uD uD)
abbrev OU:=c k1 k1
abbrev uE:=C 5 (d (c (b OT uD) k1) OU) (d (c (b OT (b uC uC)) k1) OU)
abbrev OV:=B 20 (B 10 (C 16 (b OC (b c4 kT)) (C 14 (b (n OE OE) (b OG OG)) (C 7 OM OM))) uE) (B 10 uE uE)
abbrev OW:=my 12 65 28
abbrev OX:=my 6 65 28
abbrev OY:=my 3 65 28
abbrev OZ:=C 6 (b OW OW) (C 6 (b OX OX) (C 6 (b OY OY) (i (d D2 kB) (i s1 (i f9 (F 3 bK (x aW f3)))))))
abbrev O0:=B 6 OZ OZ
abbrev O1:=B 12 O0 O0
abbrev O2:=B 9 c4 OC
abbrev uF:=my 14 33 19
abbrev O3:=a fD fD
abbrev uG:=c O3 O3
abbrev k2:=my 7 8 5
abbrev O4:=k aQ (w aQ (d a4 eI))
abbrev O5:=mz 5 7 3
abbrev O6:=b O5 t7
abbrev O7:=h (b k2 O4) (g (u fD (z (my 2 7 4) (q mY aI))) O6)
abbrev uH:=b uF uF
abbrev O8:=A 7 Ot (b (B 7 uF (A 4 (g (d (t (mz 3 14 2) (a (t (my 3 7 4) (G 3 aC tU)) (c (mz 3 7 2) fD))) uG) (d uG uG)) (l O7 O7))) (b uH uH))
abbrev uI:=C 14 O8 O8
abbrev k3:=my 2 65 41
abbrev O9:=e bA eH
abbrev uJ:=z k3 (z k3 (e (a d6 bA) O9))
abbrev uK:=z k3 (z k3 uJ)
abbrev Pa:=s uK (l uJ uJ)
abbrev Pb:=B 6 Pa Pa
abbrev Pc:=B 12 Pb Pb
abbrev Pd:=L 55 (D 132 (D 45 (B 24 O1 O1) (B 18 (C 14 Oa (D 7 tY tY)) (B 9 O2 O2))) (D 76 (B 28 uI uI) (B 48 uI (C 24 Pc Pc)))) OV
abbrev uL:=b kV kV
abbrev Pe:=my 6 32 5
abbrev gF:=a t5 uH
abbrev k4:=b gF gF
abbrev c5:=e (a h8 aG) KR
abbrev Pf:=my 4 65 15
abbrev Pg:=u c5 c5
abbrev Ph:=D 10 (b k4 k4) (B 10 k4 (B 10 gF (C 8 (f c5 (b Pf Pf)) (s Pg Pg))))
abbrev Pj:=h (h qL (h (b dR dR) (F 2 (b aP aP) Hh))) (h qL (o j8 j8))
abbrev Pk:=my 9 65 33
abbrev Pl:=b Pk Pk
abbrev Pm:=d (E 4 (my 4 65 32) Pj) (b Pl Pl)
abbrev Pn:=B 4 Pm Pm
abbrev uM:=D 8 Pn Pn
abbrev Po:=my 7 65 45
abbrev Pp:=my 2 32 12
abbrev k5:=a jK (a N1 b2)
abbrev k6:=a e3 aA
abbrev Pq:=h kK (h aH (h aN (e bX bX)))
abbrev Pr:=h (a k6 aF) Pq
abbrev k7:=my 7 65 30
abbrev Ps:=b k2 k2
abbrev Pt:=b k2 (b Ps Ps)
abbrev Pu:=g Pt Pt
abbrev Pv:=c bE bE
abbrev Pw:=b iA iA
abbrev Px:=c iA (b Pw Pw)
abbrev Py:=a Px Px
abbrev Pz:=b (mz 5 14 5) (my 5 14 14)
abbrev PA:=b Pz Pz
abbrev PB:=c PA PA
abbrev PC:=c PB PB
abbrev uN:=my 7 33 19
abbrev PD:=b uN uN
abbrev PE:=b uN (b PD PD)
abbrev PF:=d PE PE
abbrev PG:=C 5 uM (c (b (d (B 5 Po (E 5 (a (c Pp Pp) k5) (j (e (a i4 aG) OJ) Pr))) (b k7 (b k7 k7))) k4) (a (a (v (c Pu Pu) (b (f bE (d Pv Pv)) (d Py Py))) (v PC PC)) (b PF PF)))
abbrev YR:=A 395 (G 280 (D 55 (D 78 (D 27 (b (b (p c4 (C 10 (d NY (d N2 N2)) (C 5 N3 N3))) kU) kV) (D 14 (D 13 (b bR (b tT tT)) (W tT (W bR Oa))) (B 7 Ob Ob))) (D 28 (D 25 Om Om) (D 14 OB OB))) OV) Pd) (A 115 Pd (B 94 (F 21 (c uL uL) (D 21 uL (B 21 kV (B 21 kU (B 21 kT (B 21 c4 (C 15 (C 6 (a (b Pe Pe) (f k0 (c k0 k0))) (j uA uA)) (C 8 OL (s uB uB))))))))) (F 42 (D 32 (D 10 Ph Ph) (D 16 uM uM)) (B 21 PG PG))))
abbrev PH:=D 850 (B 387 NV NV) YR
abbrev uO:=c (my 2 32 24) pF
abbrev PI:=f gA cE
abbrev uP:=a (a oK bH) PI
abbrev PJ:=e uO uP
abbrev k8:=h Oe Pq
abbrev PK:=my 6 8 0
abbrev PL:=b PK PK
abbrev uQ:=d k8 (a (a i8 (a f5 PL)) Oi)
abbrev uR:=j (n PJ PJ) uQ
abbrev eL:=my 15 65 34
abbrev k9:=b eL eL
abbrev PM:=b uR (b k9 k9)
abbrev uS:=b eL k9
abbrev lA:=B 4 (my 4 65 34) (A 4 pM (u t1 t1))
abbrev lB:=s lA lA
abbrev PN:=E 15 (B 5 PM PM) (D 15 (b uS uS) (p uS (p k9 (p eL (C 8 (E 4 (t (my 3 65 34) (i aX (i aB (i aA Mk)))) lA) lB)))))
abbrev lC:=my 33 65 34
abbrev lD:=b lC lC
abbrev PO:=b (C 6 uR (j uQ uQ)) (b lD lD)
abbrev uT:=b lC lD
abbrev YY:=B 33 uT (B 33 lD (B 33 lC (C 17 (C 8 lB lB) (C 9 lB (C 5 lA (B 5 (my 5 65 34) (a (a (A 5 fJ (G 5 a2 (G 5 a2 (E 4 dJ (l t0 t0))))) gB) (f (my 2 34 34) (f (mz 2 34 2) j0)))))))))
abbrev PP:=C 55 (D 25 PN PN) (B 33 (B 11 PO PO) (B 33 (b uT uT) YY))
abbrev uU:=e (a eC eC) (a (a (k mN (f zG mK)) cA) (f gA kR))
abbrev uV:=my 5 16 7
abbrev PQ:=b uV (b uV uV)
abbrev PR:=d PQ PQ
abbrev PS:=b PR PR
abbrev eM:=a FJ cE
abbrev uW:=d eM eM
abbrev eN:=d eM uW
abbrev PT:=b eN eN
abbrev lE:=c PT PT
abbrev PU:=f eN lE
abbrev lF:=my 7 65 29
abbrev PV:=b lF (b lF lF)
abbrev PW:=my 3 32 16
abbrev PX:=b PW PW
abbrev uX:=my 3 33 11
abbrev PY:=r kN (d (t (my 3 65 38) (i tF tO)) (a (c PX PX) (c (my 3 33 22) (c uX (b uX uX)))))
abbrev uY:=my 18 65 34
abbrev PZ:=b uY (b uY uY)
abbrev gG:=my 7 65 39
abbrev uZ:=b gG gG
abbrev P0:=e (a h8 aM) Mp
abbrev P1:=s (i (a aB sL) tO) (u P0 P0)
abbrev P2:=my 5 65 30
abbrev P3:=d t2 (b P2 P2)
abbrev lG:=y P3 P3
abbrev gH:=my 5 65 35
abbrev P4:=B 5 gH (A 5 kG (A 5 gB (a (j (e aS aS) hE) (k aO tI))))
abbrev P5:=C 16 (B 6 (f (u uU (B 1 uU uU)) (a (a PS PS) PU)) (E 6 (c lF (b PV PV)) (t PY PY))) (B 16 (b PZ PZ) (C 9 (D 7 (b uZ uZ) (b P1 (b gG uZ))) (D 5 lG (E 5 gH (E 5 gH (D 5 gH (B 5 gH P4)))))))
abbrev u0:=o iT iT
abbrev P6:=b (my 8 14 7) (mz 8 14 4)
abbrev P7:=g (f eE (f eE kW)) P6
abbrev P8:=my 14 32 17
abbrev P9:=b P8 P8
abbrev u1:=b P9 P9
abbrev lH:=a fE fE
abbrev Qa:=b lH lH
abbrev Qb:=e f0 f0
abbrev Qc:=b fE fE
abbrev Qd:=h (v Qc Qc) (w (Z 2 0 2 (V (U jH)) (U (V (U (L 1 nE nE))))) (b O5 O6))
abbrev Qe:=my 14 16 9
abbrev Qf:=d cE (d kS kS)
abbrev Qg:=a (b Qe Qe) Qf
abbrev u2:=b Qg Qg
abbrev Qh:=c (b (A 4 (F 1 (u Qa (y lH Qb)) (c (b (e dA (f bF yK)) lH) Qa)) (l Qd Qd)) u2) (b u2 u2)
abbrev Qi:=my 14 32 18
abbrev u3:=d eM (d eN eN)
abbrev Qj:=a (b Qi Qi) u3
abbrev Qk:=b Qj Qj
abbrev u4:=my 7 65 38
abbrev u5:=b u4 u4
abbrev u6:=B 7 u4 (a (A 7 Ou (a ND eJ)) (a (m eI (m a4 (k aQ O4))) (d dF Cf)))
abbrev u7:=D 7 (b u5 u5) (B 7 u5 u6)
abbrev lI:=my 9 65 34
abbrev Ql:=b lI (b lI lI)
abbrev Qm:=C 7 (A 7 (c (b (b (s (z iT u0) (l u0 u0)) (a P7 P7)) u1) (b u1 u1)) Qh) (D 7 (b Qk Qk) (c u7 (b lI (b Ql Ql))))
abbrev Qn:=B 42 (F 25 P5 P5) (F 21 Qm Qm)
abbrev Qo:=a (d jL jL) Ip
abbrev lJ:=d Qo Qo
abbrev Qp:=d lJ lJ
abbrev Qq:=c kX kX
abbrev Qr:=b kY kY
abbrev Qs:=g (c (c (a f0 jA) (f (mz 2 14 2) bE)) (a Qq Qq)) (g Qr Qr)
abbrev Qt:=F 1 Qs Qs
abbrev Qu:=g i7 i7
abbrev Qv:=g Qu Qu
abbrev Qw:=my 4 17 7
abbrev Qx:=b Qw Qw
abbrev Qy:=f (e sO (E 1 s2 (E 1 s2 j4))) (c Qx Qx)
abbrev Qz:=my 15 33 18
abbrev QA:=b Qz Qz
abbrev QB:=my 6 33 26
abbrev c6:=e aG eH
abbrev QC:=my 7 33 18
abbrev QD:=b QC QC
abbrev QE:=my 14 33 18
abbrev QF:=b QE QE
abbrev QG:=F 5 (F 4 (d (f (a (a IV GI) (c b7 b7)) (b lJ lJ)) (b Qp Qp)) (F 2 Qt Qt)) (F 3 (d (h (b Qv Qv) (n Qy Qy)) (b QA QA)) (d (d (x (my 4 33 15) (r QB (r QB (l c6 (n c6 c6))))) (b QD QD)) (b QF QF)))
abbrev QH:=B 10 QG QG
abbrev QI:=B 20 QH QH
abbrev QJ:=B 40 QI QI
abbrev QK:=e fP (e b7 (b (mr 3 17) (my 3 17 6)))
abbrev QL:=n QK QK
abbrev QM:=my 2 32 14
abbrev lK:=a FS cE
abbrev gI:=a (c QM QM) lK
abbrev QN:=C 5 (l QL QL) (C 5 (f gI (c gI gI)) (E 5 gI (E 5 gI (j (e (a cP aM) Nl) (i kB (i aF (i l3 N5)))))))
abbrev QO:=B 9 QN QN
abbrev u8:=B 18 QO QO
abbrev QP:=B 36 u8 u8
abbrev u9:=my 27 65 38
abbrev c7:=my 13 65 38
abbrev QQ:=a (c aW aW) a4
abbrev QR:=d QQ QQ
abbrev QS:=d QR QR
abbrev vA:=g QS QS
abbrev QT:=h hW (T 2 aI (T 2 cK mY))
abbrev QU:=W c7 (A 13 (a vA vA) (A 13 vA (C 7 (j kA kA) (s kA (l QT QT)))))
abbrev QV:=my 12 65 31
abbrev vB:=my 6 65 31
abbrev QW:=my 3 65 31
abbrev QX:=B 6 (B 27 u9 (C 14 QU (C 7 u6 u6))) (B 6 (b u9 u9) (C 6 (b QV QV) (C 6 (b vB vB) (C 6 (b QW QW) (i (a (a B3 f9) j9) (i j9 (i f9 (F 3 bK (x c9 f3)))))))))
abbrev QY:=B 7 gG (B 7 gG P1)
abbrev QZ:=my 4 32 12
abbrev Q0:=d NP (a (b QZ QZ) (c lK lK))
abbrev Q1:=my 4 8 3
abbrev Q2:=d e3 (b Q1 Q1)
abbrev Q3:=v h4 oV
abbrev Q4:=v Q3 Q3
abbrev Q5:=c JT (v oT oT)
abbrev Q6:=i (y (f d8 (d fP fP)) (h wQ (e Q2 Q2))) (f (h (a g5 cX) (o j3 j3)) (a (a Q4 Q4) (a Q5 (m (b Fx qK) Q5))))
abbrev Q7:=D 4 lG lG
abbrev Q8:=C 16 (C 10 (D 6 QY (r Q0 Q0)) (D 5 Q6 Q6)) (C 8 Q7 Q7)
abbrev Q9:=D 4 QY lG
abbrev lL:=my 17 65 35
abbrev Ra:=C 17 (C 11 Q9 Q9) (B 17 lL (B 17 lL (B 17 lL (B 17 lL (C 9 Ol (C 5 t3 P4))))))
abbrev Rb:=e fP (a (a (b (mr 3 8) hT) bH) PI)
abbrev Rc:=my 10 32 14
abbrev Rd:=d (n Rb Rb) (a (b Rc Rc) (d eM (d uW uW)))
abbrev vC:=a DZ eN
abbrev vD:=d Ml vC
abbrev vE:=F 9 (l Rd Rd) (C 6 (j vC vD) (j vD vD))
abbrev vF:=W vE vE
abbrev Re:=mz 32 54 18
abbrev Rf:=mz 8 54 4
abbrev Rg:=b Rf Rf
abbrev c8:=a (m aC (a gR gR)) wE
abbrev Rh:=mz 5 54 2
abbrev Ri:=mz 17 54 9
abbrev lM:=g (b Re Re) (d (d Rg (d c8 (b Rh Rh))) (b Ri Ri))
abbrev lN:=b lM lM
abbrev Rj:=my 7 16 4
abbrev Rk:=a eR a5
abbrev vG:=c Rk Rk
abbrev Rl:=d vG vG
abbrev Rm:=my 7 8 3
abbrev vH:=g (d cO oZ) (b Rm Rm)
abbrev vI:=F 1 vH vH
abbrev Rn:=s (a (d (a (g (c (q cF a0) cH) FY) (b r0 i9)) (b Rj Rj)) (g Rl Rl)) (h vI vI)
abbrev Ro:=mz 8 13 3
abbrev Rp:=e (b Ro Ro) (g OD IL)
abbrev Rq:=n Rp Rp
abbrev Rr:=a wV No
abbrev Rs:=my 2 13 1
abbrev Rt:=a (c Rs Rs) Kj
abbrev Ru:=d (a Rr (a pU aA)) (f Rt (a (a cR cR) aU))
abbrev Rv:=n Ru Ru
abbrev Rw:=my 4 54 9
abbrev vJ:=a CE gD
abbrev vK:=a vJ vJ
abbrev Rx:=q n3 a5
abbrev Ry:=e Rx (q (q cF aI) a5)
abbrev Rz:=q pN a5
abbrev RA:=e Rx Rz
abbrev RB:=mz 4 13 2
abbrev RC:=B 18 lN (B 18 lM (F 9 (F 4 Rn (F 2 Rq Rq)) (C 5 (h Rv Rv) (j (l (b Rw Rw) (u vK (e Ry Ry))) (j (c vK vK) (x (my 2 54 45) (e (o RA RA) (e (b RB RB) (a (k bG jS) qH)))))))))
abbrev vL:=B 18 RC RC
abbrev RD:=B 36 vL vL
abbrev RE:=mz 5 14 2
abbrev RF:=mz 8 14 3
abbrev RG:=a Os (g (d bE (b RE RE)) (b RF RF))
abbrev RH:=mz 32 54 17
abbrev RI:=my 6 16 2
abbrev gJ:=T 0 dZ dL
abbrev RJ:=c gJ gJ
abbrev RK:=d RJ RJ
abbrev RL:=g vH P6
abbrev RM:=my 27 32 17
abbrev RN:=b (l (a (n (b RI RI) (d Jx Ih)) (g RK RK)) (e RL RL)) (b RM RM)
abbrev RO:=mz 5 54 3
abbrev vM:=d (d c8 (b RO RO)) Rg
abbrev RP:=e gJ Rz
abbrev RQ:=f qN b6
abbrev RR:=e (o RP RP) (e vG (a RQ jA))
abbrev RS:=my 2 27 21
abbrev RT:=a gJ gD
abbrev RU:=my 2 13 3
abbrev RV:=a rI (b sN (my 4 8 2))
abbrev RW:=B 6 (b vM vM) (B 6 vM (j (d RR (a (f RS (c RS RT)) (c Rt vJ))) (d RR (a (c (c (mz 2 26 1) (my 2 26 13)) (a (a zI a4) (c RU RU))) (a RV RV)))))
abbrev RX:=my 10 16 7
abbrev RY:=a (b RX RX) (d cE (d kR kR))
abbrev RZ:=f (o uP uP) (b RY RY)
abbrev R0:=y RZ RZ
abbrev R1:=mz 4 4 4
abbrev R2:=my 6 16 12
abbrev R3:=my 6 8 7
abbrev vN:=my 3 16 7
abbrev vO:=b vN vN
abbrev vP:=c vO vO
abbrev R4:=b rR rR
abbrev R5:=f gA kS
abbrev R6:=my 14 16 7
abbrev R7:=a (b R6 R6) Qf
abbrev R8:=d (d (b (x (a aG (a fI cT)) (h (a (a Cl (X 0 0 0 R1 (V R1))) cX) (o kD kD))) (a (b R2 R2) (a (b R3 R3) cC))) (a (f vP (T 0 R4 R4)) (b R5 R5))) (b R7 R7)
abbrev R9:=r R8 R8
abbrev lO:=F 27 (B 12 (B 6 (b (F 7 (d F1 RG) (d (s F5 (l qS qS)) RG)) (b RH RH)) (F 3 RN RN)) (C 6 RW RW)) (F 12 (D 7 (D 4 R0 R0) Qh) (B 6 R9 R9))
abbrev Sa:=my 2 3 2
abbrev Sb:=f bO aM
abbrev Sc:=a aR aD
abbrev vQ:=a (c Sc Sc) d1
abbrev vR:=d (d (c (i (a bV aH) (a (i aN bL) hC)) (a (k Sa Na) Sb)) (b (my 4 27 14) vQ)) (b (my 8 27 14) (d vQ vQ))
abbrev Sd:=my 6 13 4
abbrev Se:=A 9 (F 3 vR vR) (F 6 vR (B 6 (mz 17 27 10) (C 6 (a (d gJ (b Sd Sd)) (d sB sB)) (j (h Rr (e nB nB)) (j RT (h (e jS RQ) Qb))))))
abbrev Sf:=e uO Oc
abbrev vS:=my 3 65 41
abbrev Sg:=b vS vS
abbrev Sh:=h OR (e k6 jY)
abbrev Si:=e (a d6 aG) c6
abbrev Sj:=B 7 Po (s Sh (u Si Si))
abbrev vT:=my 7 65 24
abbrev Sk:=d dL dL
abbrev Sl:=my 7 16 6
abbrev Sm:=F 1 vI (d (a (d q8 iW) (g Sk Sk)) (b Sl Sl))
abbrev Sn:=e Sb (e wN (a (E 1 Sa Dy) rU))
abbrev So:=my 7 33 12
abbrev Sp:=b So So
abbrev Sq:=my 5 33 12
abbrev Sr:=d O9 (b Sq Sq)
abbrev lP:=my 2 33 21
abbrev Ss:=d (z lP (e d6 eH)) (f lP (f lP tC))
abbrev St:=j tC (h (a g5 AV) (n eH eH))
abbrev vU:=F 11 (F 6 Rn (F 3 Sm Sm)) (F 7 (l (d (n Sn Sn) Sp) (n Sr Sr)) (j (l Ss Ss) (d (x lP St) Sp)))
abbrev Su:=my 3 65 45
abbrev Sv:=b Su Su
abbrev Sw:=f Sh (c Sv Sv)
abbrev lQ:=d vP vP
abbrev Sx:=b lQ lQ
abbrev Sy:=g lQ lQ
abbrev Sz:=b Sy Sy
abbrev SA:=my 6 33 15
abbrev SB:=my 2 32 15
abbrev SC:=z (a (c SB SB) lK) (e (a d6 aM) sP)
abbrev SD:=s (a Og (b SA SA)) (l SC SC)
abbrev SE:=d gF gF
abbrev SF:=C 8 (d (f Sw (a (a Sx Sx) lE)) (a (g Sz Sz) (d lE lE))) (b (s SD SD) (b SE SE))
abbrev SG:=B 11 vU SF
abbrev lR:=B 33 SG SG
abbrev lS:=B 66 lR lR
abbrev SH:=B 22 vU vU
abbrev SI:=my 5 65 21
abbrev SJ:=l Sj (y k7 (d OQ (b SI SI)))
abbrev Zf:=D 594 (G 189 (D 90 RD (B 54 vL lO)) (L 81 (B 54 lO lO) (B 27 lO (B 27 (b lN lN) (B 27 lN (B 27 lM (C 12 Se (C 7 (j (y vB (n Sf Sf)) (d (t vS (h (a c0 aB) OI)) (c Sg Sg))) (d Sj (b vT (b vT vT))))))))))) (G 330 (D 132 lS lS) (L 198 lS (B 132 lR (B 44 (B 44 SH SH) (B 11 (C 18 Se (C 9 SJ SJ)) SF)))))
abbrev Zg:=F 945 (D 680 (G 184 (B 105 PP PP) (B 92 Qn Qn)) (G 520 (D 80 QJ QJ) (B 247 (F 129 (D 72 QP QP) (D 63 (B 33 QX QX) (B 27 u8 (C 14 (W c7 (W c7 (W c7 (W c7 (W c7 (W c7 QU)))))) (D 7 u7 u7))))) (B 91 (F 78 (B 39 Q8 Q8) (B 39 Ra Ra)) (B 52 (B 26 vE vF) (B 26 vF vF)))))) Zf
abbrev SK:=f c8 (c c8 c8)
abbrev SM:=f c8 (d SK SK)
abbrev SN:=b (mz 15 54 15) (my 15 54 54)
abbrev lT:=b SN SN
abbrev lU:=b lT lT
abbrev SO:=c lU lU
abbrev gK:=my 27 33 18
abbrev SP:=b gK (b gK gK)
abbrev SQ:=b gK (b SP SP)
abbrev SR:=b gK (b SQ SQ)
abbrev SS:=g SR SR
abbrev lV:=my 15 65 27
abbrev SU:=d (B 5 eL uR) (b lV (b lV lV))
abbrev SV:=B 5 SU SU
abbrev SW:=my 30 32 14
abbrev eO:=a (b SW SW) (d eM (d u3 u3))
abbrev lW:=b eO eO
abbrev SX:=k Bv f2
abbrev SY:=g SX SX
abbrev SZ:=e p1 p1
abbrev S0:=my 5 33 7
abbrev S1:=o c6 c6
abbrev S2:=e uO (e BG (o (my 2 18 12) (q cY bZ)))
abbrev S3:=my 6 32 8
abbrev S4:=b S3 S3
abbrev S5:=p eO (p eO (p eO (C 5 (B 10 eL (A 5 (s (a (a (d wL C8) l7) (a SY SY)) (h SZ SZ)) (s (f c6 (b S0 S0)) (l S1 S1)))) (B 5 lV (j (n S2 S2) (d (h NW (e c0 jY)) (a S4 (a oL (a PL cC)))))))))
abbrev vV:=p eO S5
abbrev S6:=p lW vV
abbrev vW:=p lW S5
abbrev S7:=b lW lW
abbrev S8:=b vV (b S7 S7)
abbrev vX:=my 30 33 16
abbrev S9:=b vX (b vX vX)
abbrev vY:=a (g (d xI (c gZ (b (my 6 30 30) xG))) (b qV qV)) (b S9 S9)
abbrev eP:=my 35 65 32
abbrev lX:=b eP (b eP eP)
abbrev vZ:=b lX lX
abbrev v0:=my 3 65 11
abbrev Ta:=c bJ bJ
abbrev lY:=g Ta Ta
abbrev Tb:=a (m L1 qK) lY
abbrev Tc:=i (e Tb Tb) (i (a lY lY) (i lY (r (mz 5 9 2) (m tU (f CO bM)))))
abbrev Td:=f eF (c eF (c (my 2 6 4) (Z 1 0 0 (U (V gV)) bW)))
abbrev Te:=g Td Td
abbrev Tf:=c mA n3
abbrev Tg:=c Tf Tf
abbrev Th:=c sX sX
abbrev Ti:=g Th Th
abbrev Tj:=E 5 Pj (B 5 (my 5 65 32) Tc)
abbrev lZ:=b eP vZ
abbrev gL:=b (B 35 lX (C 18 (B 17 (my 17 65 32) (C 12 (E 5 (c v0 (b v0 v0)) Tc) (E 9 (r (my 3 65 54) Pr) (A 6 (a (f rP (b (my 4 16 12) rN)) (a Te Te)) (i (a (g (x eF (H 3 aN mZ)) Tg) Ti) (i Ti (F 3 Tg (S 3 bV m0)))))))) (C 9 Tj Tj))) lZ
abbrev l0:=B 35 (b eP (b vZ vZ)) gL
abbrev Tk:=a (b q2 q2) (c k5 k5)
abbrev v1:=d Tk Tk
abbrev Tl:=l c5 c5
abbrev Tm:=h l4 NX
abbrev Tn:=my 6 8 2
abbrev v2:=d Tm (a S4 (a oL (a (b Tn Tn) cC)))
abbrev To:=B 35 (b (b (p eP (C 6 (C 9 v1 (C 5 Tl (j c5 Tm))) (j v2 v2))) lX) lZ) gL
abbrev Tp:=D 345 (A 75 (F 65 (g (c (b (b (b (mz 30 54 30) (f c8 (d SM SM))) (d lT lT)) (d lU lU)) (c SO SO)) (b SS SS)) (D 30 (p (B 10 SV SV) S6) (p vW S6))) (F 45 (D 15 S8 S8) (D 15 (p vW vW) (p (b vY vY) (p vY vV))))) (A 170 (F 105 (D 35 l0 l0) (D 70 l0 (B 35 gL gL))) (F 70 (D 50 To To) (D 35 l0 (b gL (b lZ lZ)))))
abbrev Tq:=c hF hF
abbrev v3:=c Tq Tq
abbrev Tr:=c vN vO
abbrev Ts:=c Tr Tr
abbrev v4:=my 6 33 16
abbrev Tt:=b v4 (b v4 v4)
abbrev Tu:=a (a (a (v v3 v3) (v v3 (b s0 (f aY (c aY aY))))) (c Ts Ts)) (c Tt Tt)
abbrev Tv:=my 6 65 24
abbrev Tw:=my 3 65 24
abbrev Tx:=b cD (b cD cD)
abbrev Ty:=d Tx Tx
abbrev Tz:=b Ty Ty
abbrev TA:=C 9 (b (l uK uK) (d Tu Tu)) (r (C 6 (b Tv Tv) (C 6 (b Tw Tw) (i (d (e nA f1) kL) St))) (f (r vC Sw) (a (a Tz Tz) PU)))
abbrev TB:=W TA TA
abbrev TC:=F 66 (C 26 TB TB) lR
abbrev v5:=B 118 TC TC
abbrev v6:=A 472 (A 236 (F 132 RD lS) v5) (A 236 v5 v5)
abbrev gM:=mz 65 109 34
abbrev TD:=b gM gM
abbrev TE:=b gM TD
abbrev TF:=b gM (b TE TE)
abbrev TG:=b TD (b gM (b TF TF))
abbrev gN:=my 27 65 34
abbrev TH:=b gN gN
abbrev TI:=b gN TH
abbrev TJ:=b gN (b TI TI)
abbrev TK:=b TH (b gN (b TJ TJ))
abbrev TL:=d TK TK
abbrev aV:=my 17 65 31
abbrev TM:=a (a (b q5 oE) jN) M1
abbrev v7:=n TM TM
abbrev v8:=my 3 65 55
abbrev v9:=B 17 aV (B 17 aV (C 9 (A 4 (h v7 v7) (h v7 (y sS LO))) (j (t k8 k8) (x v8 (t v8 (r v8 k8))))))
abbrev wA:=B 17 aV (B 17 aV v9)
abbrev l1:=B 17 aV wA
abbrev gO:=b aV aV
abbrev gP:=b gO gO
abbrev TN:=B 17 gP (B 17 gO l1)
abbrev TO:=C 17 wA wA
abbrev TP:=B 34 TO TO
abbrev TQ:=my 2 32 8
abbrev TR:=a (c TQ TQ) k5
abbrev TS:=z TR c5
abbrev TT:=j (l TS TS) v2
abbrev TU:=c (mz 3 3 2) aN
abbrev TV:=E 4 TR Tl
abbrev TW:=my 34 65 31
abbrev TX:=b TW TW
abbrev TY:=b TX TX
abbrev TZ:=B 17 aV l1
abbrev T0:=B 17 gO TZ
abbrev T1:=B 17 gP T0
abbrev T2:=C 17 T1 T1
abbrev l2:=b aV gP
abbrev wB:=b aV gO
abbrev wC:=B 17 wB TZ
abbrev T3:=E 17 (b l2 l2) (D 17 l2 wC)
abbrev T4:=D 17 T3 T3
abbrev T5:=b aV (b wB wB)
abbrev T6:=b aV (b T5 T5)
abbrev T7:=d (D 17 (b aV (b gP gP)) (B 17 l2 T0)) (c T6 T6)
abbrev gQ:=my 55 65 34
abbrev T8:=b gQ gQ
abbrev T9:=b gQ T8
abbrev Ua:=b gQ (b T9 T9)
abbrev Ub:=b T8 (b gQ (b Ua Ua))
abbrev Zv:=A 102 (F 34 (D 34 (B 34 (b (C 13 (B 7 TT TT) (C 13 (b v1 v1) (E 8 (E 5 (ml 3 65 0 61 45 0) (i (u (mz 3 32 2) (e k6 k6)) (h (a (k Bz (T 0 TU TU)) fA) (a (T 1 qY qY) fA)))) (B 4 TV TV)))) (b TY TY)) T2) T4) (B 17 T7 T7)) (g (D 68 T4 (B 34 (C 17 wC wC) T2)) (b Ub Ub))
abbrev Uc:=E 1381 (B 912 v6 v6) (D 469 v6 (A 231 (A 238 (b TG TG) (F 238 (b TL TL) (D 136 (B 34 (B 34 (C 17 v9 v9) (C 17 l1 l1)) (C 17 TN TN)) (B 68 TP TP)))) Zv))
lemma Zx:Aug 65 519 581 16853 0 0 0:=F 12647 (B 2286 (C 976 (B 472 Lm Lm) (C 504 (B 236 j5 j5) (B 288 (E 144 (B 48 (C 12 LA LA) (A 24 (D 12 LD LD) (B 16 (s LL LL) (A 8 LR LR)))) (B 72 Mv Mv)) (A 144 (A 72 (A 36 (F 18 MT MT) s7) (A 36 s7 s7)) (B 72 Ng Ng))))) (C 1155 (C 561 (D 285 Nu Nu) Nz) (C 594 Nz (D 297 (B 264 bQ (B 132 tK tK)) (B 165 (B 66 kJ (B 33 bQ (B 33 (my 33 519 276) bQ))) Nv))))) (F 6410 (F 2989 (C 1624 PH PH) (F 970 Zg (C 485 Tp Tp))) (C 3205 Uc Uc))

end Window65.Trees

namespace Window65

theorem span_64_924 : CriticalTensor.Spans 64 924 985 29553 := CriticalAugmented.zero_iff_spans.mp Trees.Zw
theorem span_65_519 : CriticalTensor.Spans 65 519 581 16853 := CriticalAugmented.zero_iff_spans.mp Trees.Zx

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (64,924,985,29553),
  (65,519,581,16853)]

theorem count : cases.length = 2 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_64_924,
      span_65_519,by simp⟩
  exact all _ mem

end Window65

/- # Two constant-deficit progressions through first side 65

Row 64 stays at deficit 30 from width 923 onward. Its even progression
therefore starts at 924 and continues indefinitely. The odd widths on
row 65 have deficit 29 from 519 through 1291, followed by deficit 31.
-/

namespace Window65Rows

open CriticalTensor
open CriticalTensor.RectTail (rank)

private theorem extend {a u b d : ℕ} (ha : 6≤a) (hu : a≤u)
    (low : u≤b) (parity : u%2=b%2) (hd : 0<d)
    (start : a*u-2*rank a u (a-3)=d) (target : a*b-2*rank a b (a-3)=d)
    (seed : Spans a u (u+(a-3)) (rank a u (a-3))) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  let t := (b-u)/2
  have eq : u+2*t=b := by dsimp [t]; omega
  have area : a*u+2*(a*t)=a*b := by rw [←eq]; ring
  have price : rank a u (a-3)+a*t=rank a b (a-3) := by omega
  have res := Gap.grow (a:=a) (b:=u) ha hu seed t
  rwa [eq,price] at res

theorem row64_iff {b : ℕ} (hb : 64≤b) :
    64*b-2*rank 64 b (64-3)=30 ↔ 923≤b := by
  rw [DeficitCensus.criterion (by decide : 3≤30) (by decide) hb]
  omega

theorem row65_iff {b : ℕ} (hb : 65≤b) :
    65*b-2*rank 65 b (65-3)=29 ↔ 519≤b ∧ b<1293 ∧ b%2=1 := by
  rw [DeficitCensus.criterion (by decide : 3≤29) (by decide) hb]
  omega

theorem changes :
    64*922-2*rank 64 922 (64-3)=28 ∧
    65*517-2*rank 65 517 (65-3)=27 ∧
    65*1293-2*rank 65 1293 (65-3)=31 := by decide +kernel

theorem row64_924 {b : ℕ} (low : 924≤b) (par : b%2=0) :
    Spans 64 b (b+(64-3)) (rank 64 b (64-3)) := by
  have level := (row64_iff (by omega : 64≤b)).mpr (by omega)
  exact extend (u:=924) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window65.span_64_924

theorem row65_519 {b : ℕ} (low : 519≤b) (hi : b<1293) (par : b%2=1) :
    Spans 65 b (b+(65-3)) (rank 65 b (65-3)) := by
  have level := (row65_iff (by omega : 65≤b)).mpr ⟨low,hi,par⟩
  exact extend (u:=519) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window65.span_65_519

theorem intervals (a b : ℕ)
    (hit : (a=64 ∧ 924≤b ∧ b%2=0) ∨ (a=65 ∧ 519≤b ∧ b<1293 ∧ b%2=1)) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases hit with ⟨rfl,lo,par⟩|⟨rfl,lo,hi,par⟩
  · exact row64_924 lo par
  exact row65_519 lo hi par

end Window65Rows

/- # The additional start at first dimension 66 -/

namespace Window66.Trees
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


private theorem A (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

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
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@D 0
abbrev e:=@E 0
abbrev f:=@B 1
abbrev g:=@F 0
abbrev h:=@B 3
abbrev i:=@E 3
abbrev j:=@G 0
abbrev k:=@C 1
abbrev l:=@B 2
abbrev m:=@H 0

abbrev gW:=a (my 4 16 8) (mz 4 16 2)
abbrev gX:=mz 4 8 1
abbrev bD:=my 2 4 3
abbrev gY:=mr 2 2
abbrev aP:=mz 2 2 1
abbrev b5:=mz 2 2 2
abbrev a2:=X 0 0 0 b5 (V b5)
abbrev aL:=Z 2 0 0 (U (V (U aP))) a2
abbrev aQ:=j gY aL
abbrev gZ:=E 1 bD (k bD aQ)
abbrev aE:=mz 2 5 1
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aI:=j a2 aA
abbrev aR:=e aE aI
abbrev g0:=e aE aR
abbrev dL:=my 10 16 9
abbrev dM:=a dL dL
abbrev b6:=my 2 8 4
abbrev g1:=c b6 b6
abbrev bE:=my 2 4 2
abbrev g2:=c bE bE
abbrev bF:=b g2 aI
abbrev aM:=b g1 bF
abbrev dN:=d aM aM
abbrev g3:=d dN dN
abbrev b7:=d aM g3
abbrev dO:=b dM b7
abbrev g4:=e (f gW (f (a gX gX) (b gZ g0))) (a dO dO)
abbrev aG:=my 15 66 35
abbrev b8:=a aG aG
abbrev g5:=a b8 b8
abbrev g6:=my 30 66 35
abbrev g7:=a g6 g6
abbrev g8:=my 59 66 35
abbrev g9:=a g8 g8
abbrev hA:=my 2 16 5
abbrev hB:=b (c hA hA) aM
abbrev aB:=mz 2 3 1
abbrev aN:=c aB aB
abbrev dP:=Z 2 0 0 (U a2) aN
abbrev hC:=Z 2 0 0 aN (U dP)
abbrev b9:=mz 2 17 1
abbrev hD:=c b9 b9
abbrev aS:=a (mz 3 16 3) (my 3 16 16)
abbrev aF:=Z 3 0 0 (V (U aB)) (V aA)
abbrev aT:=j aB aF
abbrev dQ:=b aT aT
abbrev aH:=mr 2 3
abbrev dR:=E 2 aH (k aH aH)
abbrev hE:=H 3 aA dR
abbrev dS:=h (a (mz 3 4 3) (my 3 4 4)) hE
abbrev aU:=g aA aA
abbrev aJ:=m aA aU
abbrev cA:=j aB aJ
abbrev hF:=my 2 6 0
abbrev hG:=b aA (c hF hF)
abbrev cB:=my 3 9 3
abbrev cC:=a (mz 3 9 1) cB
abbrev hH:=e hG cC
abbrev bG:=mz 2 9 1
abbrev hI:=d bF (d bF bF)
abbrev hJ:=e bG hI
abbrev hK:=d (i hB (D 3 (b (b hC hC) hD) (h aS (h dQ dS)))) (b (m (d cA cA) (e hG hH)) (b hJ hJ))
abbrev hL:=h hK hK
abbrev bH:=a (mz 3 8 3) (my 3 8 8)
abbrev a3:=Z 2 1 0 (V (U aH)) (V aA)
abbrev hM:=l bH (l aF (f a3 a3))
abbrev dT:=b aF aF
abbrev dU:=f bH (b a3 dT)
abbrev dV:=f (l aS hM) (f aS dU)
abbrev bI:=my 4 66 27
abbrev dW:=a bI bI
abbrev hN:=my 8 66 27
abbrev dX:=my 15 66 27
abbrev hO:=a dX dX
abbrev hP:=D 6 (D 3 hL (d (d dV dW) (a hN hN))) (d hL hO)
abbrev cD:=my 3 6 3
abbrev dY:=Z 0 0 3 (V (U aF)) (V (U dR))
abbrev hQ:=c (my 2 6 5) (b aL aL)
abbrev hR:=c hQ hQ
abbrev hS:=c aJ aJ
abbrev cE:=g hS hS
abbrev hT:=j aB aU
abbrev aV:=j aB cA
abbrev hU:=a cD cD
abbrev hV:=i aJ (G 2 a3 (Z 2 1 1 (V (U a3)) (V (U a3))))
abbrev dZ:=E 9 (my 3 66 39) (h (h (b (g (i cD (G 3 aF dY)) hR) cE) (h cE (F 3 hR (Z 3 0 3 (V (U hT)) (V (Z 3 0 3 (V (U aU)) (V dY))))))) (h (b cE (e aV (c aV aV))) (h cE (F 3 (c hU hU) hV))))
abbrev hW:=a dX hO
abbrev cF:=my 7 66 27
abbrev d0:=a cF cF
abbrev d1:=d (d dZ (a cF d0)) hW
abbrev cG:=my 10 66 31
abbrev d2:=mz 2 4 1
abbrev aK:=c d2 d2
abbrev d3:=Z 2 0 0 aK (U aK)
abbrev cH:=b d3 d3
abbrev d4:=mz 2 8 1
abbrev aD:=c d4 d4
abbrev bJ:=c aE aE
abbrev bK:=Z 1 0 1 aD (U (Z 1 1 0 (U aQ) bJ))
abbrev a4:=f cH bK
abbrev cI:=j aB aT
abbrev d5:=b (e aH aN) cI
abbrev aC:=b aU aU
abbrev d6:=b aC aC
abbrev hX:=a (mz 3 9 3) (my 3 9 9)
abbrev hY:=f (f (b d5 aC) (f bH (j aH aC))) (f d6 (b d5 hX))
abbrev hZ:=my 5 66 15
abbrev d7:=d (i (f a4 a4) hY) (a hZ hZ)
abbrev h0:=A 5 cG d7
abbrev d8:=a cG cG
abbrev h1:=a d8 d8
abbrev h2:=a h1 h1
abbrev cJ:=a aG g5
abbrev cK:=d cJ cJ
abbrev h3:=d cK cK
abbrev d9:=my 14 16 9
abbrev aW:=d aM dN
abbrev bL:=d aM (d aW aW)
abbrev eA:=my 2 6 3
abbrev cL:=mz 2 6 1
abbrev eB:=c cL cL
abbrev eC:=e eA eB
abbrev cM:=c eC eC
abbrev a5:=g cM cM
abbrev bM:=b a5 a5
abbrev eD:=my 3 5 2
abbrev cN:=G 3 aB dR
abbrev h4:=my 2 8 5
abbrev eE:=mr 2 4
abbrev h5:=c eE bE
abbrev eF:=c d2 bE
abbrev eG:=Z 0 1 0 (U h5) eF
abbrev h6:=k h4 eG
abbrev bN:=Z 1 0 0 (V (U aL)) (V (U aL))
abbrev bO:=b bN bN
abbrev h7:=e b9 aM
abbrev h8:=b (b h6 bO) h7
abbrev h9:=k h8 h8
abbrev cO:=my 2 14 7
abbrev iA:=a (mz 3 14 3) (my 3 14 14)
abbrev cP:=e cO iA
abbrev cQ:=mz 4 7 3
abbrev bP:=mz 2 7 1
abbrev bQ:=b aA g2
abbrev iB:=mz 4 7 2
abbrev iC:=a iB iB
abbrev iD:=e cP (c cP (b (c cQ (a cQ (e bP (e bP bQ)))) (c iC iC)))
abbrev iE:=mz 14 17 7
abbrev eH:=a iE (a bL bL)
abbrev eI:=a (A 7 (b (a d9 d9) bL) (D 4 (h bM (h a5 (F 3 cM (Z 6 0 3 (V (U (a eD eD))) (V (i eD (A 3 (my 3 5 4) (G 3 aB cN)))))))) (D 2 h9 h9))) (b (a d9 (g iD iD)) eH)
abbrev iF:=k a4 a4
abbrev iG:=A 4 (my 4 66 47) (l iF iF)
abbrev aX:=my 6 66 31
abbrev eJ:=my 2 66 51
abbrev iH:=i eJ (i eJ (i eJ hY))
abbrev aO:=my 9 66 35
abbrev eK:=a aO aO
abbrev cR:=Z 1 1 0 (U aQ) aK
abbrev eL:=b cR aD
abbrev iI:=mz 4 17 2
abbrev iJ:=b (k eL eL) (a iI iI)
abbrev cS:=A 4 (my 4 66 35) (l iJ iJ)
abbrev bR:=m aA aC
abbrev iK:=e (my 2 10 10) (e (mz 2 10 2) bR)
abbrev iL:=m aA (b bR bR)
abbrev a6:=d aI aI
abbrev cT:=mr 2 5
abbrev eM:=k cT cT
abbrev iM:=m aA d6
abbrev iN:=e (my 2 18 18) (e (mz 2 18 2) iM)
abbrev sI:=A 9 aO (A 9 aO (A 9 aO (A 9 aO (A 9 aO (D 5 cS (A 5 (my 5 66 35) (B 5 (b (j aE iK) (e (my 2 22 22) (e (mz 2 22 2) iL))) (b (B 5 (g aI a6) (H 5 aI (H 5 aI (E 4 cT (D 2 eM eM))))) iN))))))))
abbrev aY:=my 29 66 35
abbrev iO:=b (h d6 (h aC (h aF (H 3 aA cN)))) (b (j aB bR) iL)
abbrev eN:=E 4 (C 3 (my 3 66 35) iO) cS
abbrev iP:=D 8 eN (D 4 cS cS)
abbrev bS:=my 5 16 9
abbrev eO:=Z 5 0 0 (V (U aE)) (V a6)
abbrev iQ:=e bS (e bS (c bS (a bS (a bS (m a6 (m aI (b eO eO)))))))
abbrev cU:=m aA (a (mz 3 6 3) (my 3 6 6))
abbrev iR:=my 5 8 3
abbrev iS:=g (e eG cU) (a iR iR)
abbrev cV:=my 5 16 7
abbrev eP:=a cV cV
abbrev cW:=c cV (a eP eP)
abbrev iT:=d cW cW
abbrev iU:=my 2 10 5
abbrev aZ:=c (mz 2 10 1) iU
abbrev iV:=e aZ (e aZ (Y 5 0 0 (Z 2 0 0 (U bJ) bJ) (U aZ)))
abbrev bT:=j aH aF
abbrev iW:=f bT bT
abbrev iX:=b dQ dQ
abbrev eQ:=Z 1 1 0 (U (c gY aP)) aN
abbrev iY:=mz 5 6 2
abbrev eR:=m eQ (a iY iY)
abbrev iZ:=F 5 (C 2 (c iQ iQ) (a (F 1 iS iS) iT)) (C 5 (a (g iV iV) iT) (a (A 5 dL (D 2 (i (my 3 16 12) (c (f iW d5) iX)) (A 2 (my 5 16 8) (f eR eR)))) (a dM dM)))
abbrev i0:=e cO (a (my 4 14 14) (mz 4 14 4))
abbrev i1:=my 2 5 3
abbrev eS:=E 1 i1 eQ
abbrev cX:=Z 5 0 0 (V (U aE)) (V g0)
abbrev i2:=Z 2 0 0 (U (V (U aP))) aK
abbrev cY:=c i2 i2
abbrev i3:=c cY cY
abbrev i4:=f (a i0 i0) (b (j (E 1 i1 eS) (X 5 0 0 cX (V cX))) (g i3 i3))
abbrev i5:=k i4 i4
abbrev a0:=m aA (b aJ aJ)
abbrev i6:=c aH aB
abbrev eT:=mz 2 14 1
abbrev eU:=c eT eT
abbrev i7:=b eU (Z 2 0 0 (U (Z 2 0 0 (U (V (U aP))) eB)) aD)
abbrev i8:=c i7 i7
abbrev i9:=b (b aT bH) (a (mz 3 17 3) (my 3 17 17))
abbrev jA:=c i9 i9
abbrev jB:=d jA jA
abbrev jC:=e (my 2 58 29) (a (my 4 58 58) (mz 4 58 4))
abbrev eV:=c bP bP
abbrev jD:=e eE aK
abbrev jE:=b a0 a0
abbrev jF:=b jE (m aA jE)
abbrev jG:=C 4 (a jC jC) (a (D 3 (b (f eU (Z 1 0 1 eV (U cR))) (b eU (Z 2 0 0 (U (Z 2 0 0 (U a2) bJ)) aD))) (f (l iA (l cA (f jD jD))) (b (b (m i6 hT) (a (mz 3 7 3) (my 3 7 7))) (a (mz 3 15 3) (my 3 15 15))))) (e (my 3 58 29) (c jF jF)))
abbrev jH:=D 15 (B 7 iZ iZ) (C 8 (C 3 (l i5 i5) (a (d (i (my 2 58 52) (f (l a0 (l (j aB dT) iW)) (f a0 (b (m i6 cI) aC)))) (b i8 i8)) (b jB jB))) (C 4 jG jG))
abbrev jI:=F 58 (D 29 (D 20 (B 7 eI eI) (C 9 (C 3 (C 4 iG iG) (C 3 aX (A 3 aX (A 3 aX (A 3 aX iH))))) (C 9 eK sI))) (A 29 (a aY (a aY aY)) (A 29 aY (A 29 aY (A 29 aY (A 29 aY (D 15 (D 7 eN eN) iP))))))) (F 29 jH jH)
abbrev eW:=my 7 16 9
abbrev jJ:=a eW eW
abbrev jK:=a eW (a jJ jJ)
abbrev jL:=d jK jK
abbrev jM:=a aW aW
abbrev cZ:=e aW (c jM jM)
abbrev a7:=b (a jL jL) (e b7 (c cZ cZ))
abbrev jN:=g (c eI a7) (c a7 a7)
abbrev bU:=mz 3 3 1
abbrev jO:=a bU bU
abbrev jP:=Z 1 0 0 (V (U (Z 6 0 0 (U (V (U bU))) (Z 6 0 0 (V (U jO)) (V (U jO)))))) (V (a (mz 5 5 3) eO))
abbrev jQ:=my 3 8 3
abbrev jR:=a jQ jQ
abbrev a1:=e bG bF
abbrev jS:=c cB (a cB cB)
abbrev jT:=mz 2 33 1
abbrev bV:=my 2 16 8
abbrev a8:=b (c bV bV) aM
abbrev eX:=my 3 33 11
abbrev jU:=c eX (a eX eX)
abbrev jV:=b (f (b jP jP) (b (e (mr 3 8) (c jR jR)) (c a1 jS))) (c (e jT a8) jU)
abbrev eY:=D 1 jV jV
abbrev jW:=my 2 66 27
abbrev eZ:=my 6 66 27
abbrev jX:=a eZ eZ
abbrev e0:=my 7 66 31
abbrev jY:=a e0 (a e0 e0)
abbrev jZ:=a jY jY
abbrev j0:=i eY (a (A 3 (my 12 66 35) (d (i (c jW jW) (i (my 2 66 39) dV)) jX)) (c jZ jZ))
abbrev j1:=C 5 j0 j0
abbrev j2:=A 20 (F 7 jN jN) (D 10 j1 j1)
abbrev c0:=C 34 j2 j2
abbrev j3:=Z 1646 68 68 (V (U c0)) (V (U c0))
abbrev j4:=my 3 66 23
abbrev j5:=a j4 j4
abbrev e1:=a (mz 3 5 3) (my 3 5 5)
abbrev c1:=f (l (b cU cU) hM) (f aS (f aC (b bT e1)))
abbrev e2:=d c1 j5
abbrev j6:=D 3 j5 e2
abbrev e3:=my 8 66 35
abbrev e4:=mr 2 8
abbrev j7:=f (f (b (e e4 aD) aC) dU) (f iX dU)
abbrev j8:=my 3 66 19
abbrev j9:=a aX (a aX aX)
abbrev kA:=Z 2 0 0 a2 (U a2)
abbrev c2:=d kA kA
abbrev kB:=Z 1 1 0 gZ (V c2)
abbrev e5:=g c2 c2
abbrev kC:=my 2 16 12
abbrev e6:=mz 2 16 1
abbrev bW:=c e6 bV
abbrev kD:=b (e e4 g1) cC
abbrev kE:=f (c kC bW) kD
abbrev kF:=e bD aT
abbrev kG:=b kF kF
abbrev kH:=d dP dP
abbrev e7:=g kH kH
abbrev kI:=my 2 6 6
abbrev kJ:=e kI (e kI aJ)
abbrev kK:=f (e kC (b kG kG)) (f e7 (m (j aH aT) kJ))
abbrev kL:=A 5 dO (D 2 (C 2 (b (b kB e5) (e b9 h7)) (k kE kE)) (A 1 kK kK))
abbrev kM:=D 5 kL kL
abbrev c3:=c e6 e6
abbrev kN:=f c3 bK
abbrev c4:=my 5 66 27
abbrev c5:=a c4 c4
abbrev kO:=my 10 66 27
abbrev kP:=my 20 66 35
abbrev kQ:=a kP kP
abbrev e8:=my 2 17 10
abbrev kR:=E 2 (my 2 33 18) (l (e bV (b e5 e5)) (E 2 e8 (E 2 e8 (E 2 e8 (l aD (Z 0 0 2 aK (U eM)))))))
abbrev kS:=my 2 16 4
abbrev kT:=my 2 3 0
abbrev kU:=my 2 11 0
abbrev c6:=Z 2 0 0 (U aN) aN
abbrev c7:=b aN c6
abbrev kV:=b cH (b aD c7)
abbrev e9:=d a8 a8
abbrev fA:=d a8 e9
abbrev kW:=a fA fA
abbrev kX:=c (A 2 kR kR) (c (e (b (c kS kS) (b (b aA (c kT kT)) (c kU kU))) (c kV kV)) kW)
abbrev kY:=my 6 16 9
abbrev fB:=b (a kY kY) aW
abbrev kZ:=a (mz 4 6 3) (d c6 c6)
abbrev fC:=mr 2 6
abbrev fD:=E 2 fC (k fC fC)
abbrev k0:=c cD aJ
abbrev k1:=a cV eP
abbrev k2:=d k1 k1
abbrev k3:=A 3 (D 4 kX kX) (d (i (a fB fB) (h (c bM bM) (Z 3 0 3 (c a5 a5) (U (Z 3 0 3 (V (U (c kZ kZ))) (U (V (U (a (g fD eC) (g k0 k0)))))))))) (b (a k2 k2) cZ))
abbrev k4:=F 11 k3 k3
abbrev k5:=D 2 eY eY
abbrev k6:=D 4 k5 k5
abbrev k7:=F 8 k6 k6
abbrev k8:=A 16 k7 k7
abbrev fE:=c bG bG
abbrev c8:=f cH (b cR fE)
abbrev k9:=my 5 66 23
abbrev fF:=e bG a1
abbrev c9:=b bO bO
abbrev dA:=f c9 (a (mr 3 17) (my 3 17 6))
abbrev fG:=m (a b5 b5) aA
abbrev lA:=c fG fG
abbrev lB:=f (b e7 e7) (f (g lA lA) (g (Z 1 0 1 (V (U bD)) (V (E 1 bD bT))) cX))
abbrev lC:=D 2 (D 2 (f gW (b kB fF)) (D 1 dA dA)) (D 1 lB lB)
abbrev lD:=D 10 (D 5 (D 3 c1 e2) (d (D 3 (f c8 c8) c1) (a k9 k9))) (B 5 lC lC)
abbrev lE:=A 21 lD lD
abbrev lF:=my 3 66 11
abbrev lG:=b (m aA e1) aC
abbrev lH:=j aB aV
abbrev lI:=d (h (b aV aV) (h aC dS)) (b lG (b lH lH))
abbrev fH:=my 3 33 19
abbrev lJ:=my 6 16 7
abbrev fI:=my 3 6 5
abbrev lK:=h bM (h a5 (F 3 cM (i fI (C 3 fI (A 3 fI fD)))))
abbrev fJ:=my 2 15 9
abbrev a9:=my 7 33 15
abbrev fK:=my 2 33 27
abbrev lL:=Z 3 1 0 (V (U eE)) (V (g aL aL))
abbrev lM:=mz 4 8 2
abbrev lN:=a lM lM
abbrev lO:=i fK (i fK (l (b (b lL c2) lN) (k bK bK)))
abbrev lP:=my 12 66 39
abbrev lQ:=mz 4 4 4
abbrev fL:=b aQ bJ
abbrev dB:=Z 1 0 1 aD (U fL)
abbrev lR:=i (b cH (b d3 c7)) (l (b (b lL (X 0 0 0 lQ (V lQ))) lN) (k dB dB))
abbrev lS:=a c4 c5
abbrev lT:=c lS lS
abbrev lU:=E 9 (A 6 (D 6 (a lF lF) (h lI lI)) (h (i (e fH (e fH (c fH (b lG iM)))) (A 3 (b (a lJ lJ) aW) lK)) (i (b (e fJ (e fJ (e fJ (b eB c7)))) (e (my 2 18 9) (b fF fF))) (A 3 a9 (A 3 a9 (A 3 a9 (i fK lO))))))) (a (A 9 lP (A 9 lP (D 3 (h lR lR) iH))) (d lT lT))
abbrev bX:=my 20 66 39
abbrev lV:=b aQ aK
abbrev lW:=g a6 a6
abbrev lX:=j aE cX
abbrev lY:=d (i (f (Z 1 1 0 (U lV) aD) dB) (h (b aC cU) (h aC (b cN e1)))) (b (b lW lW) (b lX (a (mz 5 11 5) (my 5 11 11))))
abbrev lZ:=A 15 bX (D 5 (B 5 lY lY) d7)
abbrev l0:=c c4 (a c5 c5)
abbrev l1:=d l0 l0
abbrev fM:=my 40 66 31
abbrev fN:=my 10 66 39
abbrev l2:=my 8 10 5
abbrev l3:=m aR (e (my 2 14 14) (e (mz 2 14 2) a0))
abbrev l4:=b (g (g (D 3 (f aQ aQ) (b cN aT)) (j aE (j aE lX))) (a l2 l2)) (d l3 l3)
abbrev l5:=A 10 fN (B 5 l4 l4)
abbrev l6:=my 10 66 15
abbrev l7:=a fM fM
abbrev l8:=a aO (a eK eK)
abbrev l9:=c l8 l8
abbrev mA:=d l9 l9
abbrev fO:=a (a (A 25 fM (D 5 (D 10 l5 l5) (A 5 (my 20 66 23) (d d7 (a l6 l6))))) (a l7 l7)) (d mA mA)
abbrev mB:=A 195 (B 64 (F 44 (D 25 (C 5 (C 3 (A 3 j6 j6) (C 3 (a e3 (a e3 e3)) (c (d j7 (a j8 j8)) (c j9 j9)))) (c (A 5 cG h0) h2)) (A 5 (B 10 kM kM) (a (d (d (D 3 (f kN kN) dV) c5) (a kO kO)) (a kQ kQ)))) (F 22 k4 k4)) (A 32 k8 k8)) (B 50 (F 25 (A 36 (A 42 lE lE) (D 15 lU (a (A 15 bX lZ) (d l1 l1)))) fO) (F 25 fO fO))
abbrev mC:=a fN fN
abbrev mD:=a cF (a d0 d0)
abbrev mE:=c mD mD
abbrev mF:=my 14 66 43
abbrev mG:=Z 7 0 0 (V (U bP)) (V (d bQ (d bQ bQ)))
abbrev fP:=e cO (g mG mG)
abbrev mH:=D 1 fL fL
abbrev dC:=B 7 (g fP fP) (F 7 fP (F 4 (F 3 (a (my 4 6 6) (mz 4 6 4)) (i eA (i cL fD))) (D 2 mH mH)))
abbrev mI:=A 7 dC dC
abbrev mJ:=A 14 mI mI
abbrev mK:=mz 5 14 4
abbrev mL:=mz 8 14 5
abbrev mM:=my 14 17 11
abbrev bY:=c cL eA
abbrev mN:=Y 3 0 0 c6 (U bY)
abbrev mO:=a (my 6 8 5) (g mN mN)
abbrev mP:=j aB cI
abbrev mQ:=c mP mP
abbrev bA:=my 3 9 4
abbrev fQ:=mz 3 3 3
abbrev fR:=X 0 0 0 (V fQ) fQ
abbrev mR:=Z 3 0 0 (V (U aF)) (V (a fQ fR))
abbrev mS:=h (g mQ mQ) (i bA (i bA (i bA (b dY mR))))
abbrev mT:=k dA dA
abbrev fS:=mz 4 14 3
abbrev bZ:=Z 2 0 0 (U eV) eV
abbrev mU:=a cQ cQ
abbrev mV:=c mU mU
abbrev mW:=Z 12 0 0 (U mV) mV
abbrev mX:=e (c fS (a fS (d bZ bZ))) mW
abbrev mY:=a (A 7 (b (g (d a0 (a mK mK)) (a mL mL)) (a mM mM)) (D 4 (h (b mO mO) mS) (D 2 mT mT))) (b (a (my 14 16 13) (g mX mX)) eH)
abbrev mZ:=B 7 mY mY
abbrev fT:=B 7 dC dC
abbrev b0:=my 3 14 7
abbrev m0:=j aH aU
abbrev m1:=k m0 m0
abbrev m2:=B 4 hV (F 2 m1 m1)
abbrev m3:=a b0 b0
abbrev m4:=c m3 m3
abbrev m5:=d m4 m4
abbrev m6:=my 2 7 0
abbrev m7:=b bQ (c m6 m6)
abbrev m8:=a fS (d m7 m7)
abbrev m9:=F 7 m5 (D 7 m8 m2)
abbrev fU:=my 5 14 7
abbrev nA:=a fU (a fU fU)
abbrev fV:=my 13 66 35
abbrev nB:=a fV fV
abbrev nC:=a fV (a nB nB)
abbrev nD:=a nC nC
abbrev nE:=c nD nD
abbrev nF:=my 14 66 39
abbrev nG:=D 1 c8 c8
abbrev nH:=my 7 66 23
abbrev nI:=f c9 kD
abbrev nJ:=k nI nI
abbrev nK:=D 4 (h bM mS) (D 2 nJ nJ)
abbrev dD:=my 14 16 11
abbrev nL:=d bZ (d bZ (Y 7 0 0 bZ (U (c eT cO))))
abbrev nM:=a nK (b (a dD (g nL nL)) (a iE bL))
abbrev nN:=e cP (e cP mW)
abbrev nO:=a (A 7 (b (a dD dD) bL) nK) (b (a dD (g nN nN)) eH)
abbrev fW:=my 7 66 39
abbrev nP:=a fW fW
abbrev nQ:=a fW (a nP nP)
abbrev nR:=c nQ nQ
abbrev nS:=d nR nR
abbrev fX:=A 35 (d nE nE) (d (C 14 (A 14 (A 7 nF (A 7 nF (d (D 4 c1 (l nG nG)) (a nH nH)))) (B 7 nM nM)) (B 7 nO nO)) (a nS nS))
abbrev nT:=my 39 66 31
abbrev nU:=b eL hD
abbrev nV:=my 5 66 31
abbrev nW:=my 20 66 31
abbrev nX:=F 5 (a nT nT) (d (d (d (D 3 (f nU nU) (b (h aS (h bH dS)) (b (b cI hX) (a (mz 3 19 3) (my 3 19 19))))) (a nV nV)) d8) (a nW nW))
abbrev nY:=A 5 nX nX
abbrev dE:=c d4 b6
abbrev nZ:=Z 0 0 1 dE (U (Z 0 1 0 (U h5) bY))
abbrev fY:=f (c (mz 2 32 1) (my 2 32 16)) (f bW nZ)
abbrev n0:=my 2 33 15
abbrev n1:=mz 2 15 1
abbrev n2:=b (c n1 n1) (b c7 fE)
abbrev n3:=mr 2 33
abbrev dF:=d a8 (d e9 e9)
abbrev n4:=my 10 33 15
abbrev dG:=d dF dF
abbrev n5:=my 20 33 15
abbrev n6:=mz 33 40 15
abbrev n7:=Z 1 0 0 dE (U dE)
abbrev fZ:=b n7 n7
abbrev f0:=f fZ (Z 0 0 1 bW (U (b eG aZ)))
abbrev n8:=my 2 33 12
abbrev n9:=Z 2 0 0 (U (V (U aP))) aN
abbrev oA:=b n9 n9
abbrev oB:=my 10 16 6
abbrev oC:=my 10 33 11
abbrev oD:=a oC oC
abbrev oE:=my 20 33 17
abbrev oF:=b (a oE oE) dG
abbrev oG:=a (d (D 3 (D 1 f0 f0) (i (b hB (c n8 n8)) (D 1 (f (f (b oA oA) (f aD (Z 1 0 1 aK (U (c cT aE))))) (f c3 dB)) f0))) (b (b (a oB oB) b7) oD)) (a oF oF)
abbrev oH:=D 5 oG oG
abbrev oI:=B 25 (A 10 nY nY) (A 20 (g (d (d (D 3 (D 1 fY fY) (i (b a8 (c n0 n0)) (D 1 (l n2 (k n3 n3)) fY))) (b dF (a n4 n4))) (b dG (a n5 n5))) (g (g dG dG) (a n6 n6))) (F 10 oH oH))
abbrev oJ:=A 45 oI oI
abbrev tR:=A 180 (B 70 (F 35 (A 147 (D 15 (A 21 (d (D 3 (c dW dW) (i bI (C 3 bI (A 3 bI (i (my 2 66 63) iO))))) (a mC mC)) lU) (a (a lZ (a bX (a bX bX))) (d mE mE))) (D 77 (C 14 (A 56 mF (B 28 mJ mJ)) mZ) (C 14 (A 49 (A 14 mF fT) (A 35 fT (A 21 fT (B 7 (B 7 (g (D 7 (c b0 a0) m2) m5) m9) (B 7 (g (e b0 (e b0 m8)) (d nA nA)) m9))))) mZ))) fX) (F 35 fX fX)) (A 90 oJ oJ)
abbrev f1:=F 1155 (F 272 (C 136 (A 242 (A 5 (A 75 (g (d (d (f g4 g4) g5) (a g7 g7)) (a g9 g9)) (A 45 (F 15 hP hP) (F 18 (D 9 (d (D 9 dZ dZ) hW) d1) (D 9 d1 d1)))) (g (d (d (c h0 h2) (a cJ cJ)) (a cK cK)) (a h3 h3))) (A 121 jI jI)) (F 68 c0 c0)) (Z 2400 136 136 (V (U j3)) (V (U j3)))) (C 471 (A 342 mB mB) tR)
abbrev f2:=my 29 33 17
abbrev oK:=a f2 f2
abbrev oL:=a oK oK
abbrev oM:=mr 4 4
abbrev oN:=my 2 4 1
abbrev oO:=g (a oM (Z 2 0 0 (V (U eF)) (V (U (c oN oN))))) (Z 4 0 0 (V (U bN)) (V (U bN)))
abbrev oP:=b oO (c a1 a1)
abbrev oQ:=f (c c9 c9) oP
abbrev oR:=E 2 (my 4 33 16) (k oQ oQ)
abbrev f3:=my 15 33 17
abbrev oS:=a f3 f3
abbrev oT:=a oS oS
abbrev f4:=my 7 33 17
abbrev oU:=a f4 f4
abbrev b1:=a f4 (a oU oU)
abbrev b2:=my 5 33 16
abbrev oV:=X 6 0 0 (V bU) bU
abbrev bB:=a (mz 5 5 2) (Z 3 0 0 (V (U fG)) (V (j aL oV)))
abbrev oW:=m (k (mz 3 5 2) eS) bB
abbrev oX:=c aR aR
abbrev f5:=g oX oX
abbrev oY:=h f5 (A 3 (mz 5 9 2) (m hE kJ))
abbrev f6:=j aR (j aR bB)
abbrev oZ:=c eS aR
abbrev f7:=b (F 1 oZ oZ) f6
abbrev f8:=B 4 (g (e (b bT dT) (g bB bB)) (g f6 f6)) (D 2 f7 f7)
abbrev b3:=my 10 33 16
abbrev f9:=a b3 b3
abbrev o0:=a f9 f9
abbrev o1:=a f3 oT
abbrev dH:=d (c (a f8 o0) (c b1 b1)) (a o1 o1)
abbrev dI:=A 5 dH dH
abbrev o2:=C 20 (A 10 (A 5 (F 4 oL (d (D 2 oR oR) oT)) (g (D 5 (d b1 b1) (D 5 b1 (c (A 5 b2 (h (f oW oW) oY)) (a b2 (b (b bB (a (my 5 10 5) iK)) (a (my 5 18 9) iN)))))) (a f2 oL))) (F 5 dH dH)) (F 10 dI dI)
abbrev o3:=Z 0 39 39 (V (U o2)) (V (U o2))
abbrev o4:=Z 412 10 10 (V (U dI)) (V (U dI))
abbrev o5:=Z 640 20 20 (V (U o4)) (V (U o4))
abbrev o6:=Z 0 40 40 (V (U o5)) (V (U o5))
abbrev dJ:=f fZ (Z 0 0 1 bW (U nZ))
abbrev o7:=my 6 8 4
abbrev o8:=my 5 6 0
abbrev o9:=my 6 17 7
abbrev pA:=my 6 33 11
abbrev pB:=k dJ dJ
abbrev pC:=D 3 pB (E 2 dJ pB)
abbrev pD:=mz 8 10 3
abbrev pE:=mz 5 10 1
abbrev pF:=my 10 17 7
abbrev gA:=d pC (b (b (g (a pD pD) (d bR (a pE pE))) (a pF pF)) oD)
abbrev gB:=mz 66 79 32
abbrev bC:=mz 33 79 16
abbrev gC:=a bC bC
abbrev pG:=a gC gC
abbrev b4:=a pG pG
abbrev pH:=a bC b4
abbrev gD:=my 39 66 32
abbrev pI:=a gD gD
abbrev pJ:=my 9 66 32
abbrev pK:=e bV c3
abbrev pL:=my 2 4 4
abbrev pM:=a oM (e pL aU)
abbrev pN:=j (my 2 3 2) (e b6 aD)
abbrev pO:=l (c pK pK) (b (f pM pM) (c pN pN))
abbrev pP:=b f5 f5
abbrev gE:=A 5 b3 f8
abbrev pQ:=A 5 b3 gE
abbrev pR:=a f8 (a b3 f9)
abbrev dK:=D 5 pR pR
abbrev gF:=D 20 (A 19 (my 19 66 32) (D 10 (A 9 pJ (A 9 pJ (D 5 (l pO pO) (l (h pP oY) (l pP f7))))) (B 5 pQ pQ))) (B 10 dK dK)
abbrev pS:=a gE o0
abbrev pT:=D 5 pS pS
abbrev pU:=F 10 pT pT
abbrev pV:=d b4 b4
abbrev gG:=a bC gC
abbrev gH:=a gG gG
abbrev gI:=a gH gH
abbrev pW:=a b2 b2
abbrev pX:=c b2 (a pW pW)
abbrev pY:=a gE (c pX pX)
abbrev pZ:=D 5 pY pY
abbrev p0:=F 10 pZ pZ
abbrev p1:=a bC gI
abbrev p2:=a p1 p1
abbrev p3:=F 10 dK dK
abbrev p4:=a bC gH
abbrev p5:=a gG (a b4 b4)
abbrev t1:=Z 2428 179 79 (V (U (A 79 (A 79 (a (a (F 10 (D 5 (D 5 (d (k (ml 2 66 0 47 43 0) dJ) (b (b (b (a o7 o7) (g aJ (a o8 o8))) (a o9 o9)) (a pA pA))) pC) gA) (D 5 gA gA)) (a gB gB)) (d pH pH)) (a (F 40 (A 39 pI gF) (F 20 pU pU)) pV)) (A 79 (d gI gI) (A 79 pV (F 40 (A 39 pI (A 39 gD gF)) (F 20 p0 p0))))))) (V (U (A 79 (d p2 p2) (a (a (A 79 gB (F 40 gF (F 20 p3 p3))) (d p4 p4)) (d p5 p5)))))
abbrev p6:=D 1 a4 a4
abbrev p7:=my 7 66 19
abbrev gJ:=my 14 66 35
abbrev p8:=a gJ (a gJ gJ)
abbrev gK:=a p8 p8
abbrev gL:=my 8 66 31
abbrev gM:=a gL (a gL gL)
abbrev p9:=a eZ jX
abbrev qA:=Z 1 0 0 (V (U mR)) (V bB)
abbrev qB:=Z 0 0 0 (V (U fR)) (V (U fR))
abbrev qC:=g aF aF
abbrev qD:=b qC cC
abbrev gN:=my 3 33 16
abbrev qE:=E 1 (k (my 2 66 43) (f fZ (f bW (Z 0 0 1 dE (U (c (mr 2 10) iU)))))) (b (f (b qA qA) (e (b h6 cC) (b (b qB qB) jS))) (e (b qD (c (my 2 18 12) (b bY (Z 1 0 0 (U bY) bY)))) (c gN (a gN gN))))
abbrev qF:=A 2 qE qE
abbrev qG:=Z 4 0 0 (V (U bE)) (V bN)
abbrev qH:=b qG qG
abbrev qI:=d qH qH
abbrev qJ:=my 6 8 1
abbrev qK:=my 8 16 9
abbrev qL:=b (a qK qK) g3
abbrev qM:=a (f (g qI qI) (d bK (b (a qJ qJ) hI))) (a qL qL)
abbrev qN:=k qM qM
abbrev qO:=C 15 (c (a (d (D 4 j7 (l p6 p6)) (a p7 p7)) gK) (a gK gK)) (C 12 (i (a gM gM) (C 3 gM (c e2 (c p9 p9)))) (C 4 (C 4 qF qF) (l qN qN)))
abbrev gO:=C 22 qO qO
abbrev gP:=C 44 gO gO
abbrev qP:=my 2 5 0
abbrev qQ:=e aZ (e aZ (c aZ (b aI (c qP qP))))
abbrev qR:=my 10 16 7
abbrev gQ:=b (a qR qR) b7
abbrev qS:=F 5 (d a7 a7) (D 5 a7 (C 5 (b (a (g qQ qQ) (c cW cW)) (a (mz 10 17 5) cZ)) (A 5 gQ (A 5 gQ (A 5 gQ (D 3 (f (b oO (c bO bO)) oP) lK))))))
abbrev qT:=A 5 qS qS
abbrev qU:=C 10 qT qT
abbrev qV:=E 1 h4 cR
abbrev qW:=Z 1 0 1 aD (U (Z 1 0 1 aK (U eQ)))
abbrev qX:=a a9 (a a9 a9)
abbrev qY:=my 6 33 15
abbrev qZ:=d n2 (a qY qY)
abbrev q0:=C 3 (e (Y 30 3 0 (f (C 2 (mz 3 16 2) (f qV qV)) (k (mz 3 17 2) (E 1 (my 2 17 11) qW))) (U jU)) (a qX qX)) (C 3 (a qZ qZ) (e lO (c fA kW)))
abbrev q1:=B 6 q0 q0
abbrev gR:=a aG b8
abbrev q2:=C 15 (C 12 q1 q1) (C 15 (a aG (a gR gR)) (A 15 gR (A 15 b8 (A 15 aG (A 15 aG (A 15 aG (A 15 aG (A 15 aG iP))))))))
abbrev q3:=C 39 q2 q2
abbrev gS:=my 3 33 14
abbrev q4:=e jT dF
abbrev q5:=mz 4 5 2
abbrev q6:=a q5 q5
abbrev q7:=c q6 q6
abbrev q8:=a (mz 5 10 5) (my 5 10 10)
abbrev q9:=a q8 q8
abbrev rA:=e (my 2 8 7) aV
abbrev rB:=c (b rA rA) (c aS aS)
abbrev rC:=my 6 17 8
abbrev rD:=d (b lV fE) (a rC rC)
abbrev rE:=my 3 17 7
abbrev rF:=a rE rE
abbrev rG:=c rF rF
abbrev rH:=d rG rG
abbrev gT:=D 3 (e (c (b qD (b a1 a1)) (c gS (a gS gS))) (a (my 11 33 18) (a q4 q4))) (H 2 (d (m (c eR (Z 0 0 0 (V (U q7)) (V (U q7)))) (c q9 q9)) (c rB rB)) (a (D 1 rD rD) (d rH rH)))
abbrev rI:=c bA (a bA bA)
abbrev rJ:=Y 12 0 0 (c (my 3 9 5) (b oV qC)) (U rI)
abbrev rK:=g cY cY
abbrev rL:=my 4 8 4
abbrev rM:=f (b rK rK) (b (e e4 (a rL rL)) hH)
abbrev rN:=A 1 rM rM
abbrev rO:=my 6 33 14
abbrev rP:=d (f c3 qW) (a rO rO)
abbrev gU:=my 16 33 18
abbrev rQ:=A 6 (A 6 gT (D 2 (D 4 (a fB (b (m (a (mz 6 6 3) (g (Z 1 0 0 (U (V (Z 2 0 0 (U (V (U aP))) (V (U aP))))) eF) (j pL a6))) (d (a (my 3 9 6) a1) rI)) (b rJ rJ))) (C 2 rN rN)) (a (D 1 rP rP) (a gU (a gU gU))))) (A 3 gT gT)
abbrev rR:=B 15 rQ rQ
abbrev rS:=F 104 gP (C 60 gO (C 30 rR rR))
abbrev gV:=B 3217 (F 1887 f1 f1) (F 1330 f1 (D 756 (B 258 (C 160 (F 78 o3 o3) (F 80 o6 o6)) t1) (B 384 (Z 2300 176 196 (V (U (Z 1574 88 88 (V (U gP)) (V (U gP))))) (V (U (Z 1538 40 156 (V (U (Z 0 20 20 (V (U qU)) (V (U qU))))) (V (U (C 78 q3 q3))))))) (C 192 rS rS))))
lemma uG:Aug 66 636 699 20973 0 0 0:=F 13982 gV (D 6991 gV gV)

end Window66.Trees

namespace Window66

theorem span_66_636 : CriticalTensor.Spans 66 636 699 20973 := CriticalAugmented.zero_iff_spans.mp Trees.uG

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (66,636,699,20973)]

theorem count : cases.length = 1 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_66_636,by simp⟩
  exact all _ mem

end Window66

/- # Adding the even progression of row 66

The widths of deficit 30 on this row run from 635 through 2031.
The new witness starts the 698 even widths from 636 through 2030.
-/

namespace Window66Rows

open CriticalTensor
open CriticalTensor.RectTail (rank)

theorem row66_iff {b : ℕ} (hb : 66≤b) :
    66*b-2*rank 66 b (66-3)=30 ↔ 635≤b ∧ b<2032 := by
  rw [DeficitCensus.criterion (by decide : 3≤30) (by decide) hb]
  omega

theorem changes :
    66*634-2*rank 66 634 (66-3)=28 ∧
    66*2032-2*rank 66 2032 (66-3)=32 := by decide +kernel

theorem row66_636 {b : ℕ} (low : 636≤b) (hi : b<2032) (par : b%2=0) :
    Spans 66 b (b+(66-3)) (rank 66 b (66-3)) := by
  have level := (row66_iff (by omega : 66≤b)).mpr ⟨by omega,hi⟩
  let t := (b-636)/2
  have eq : 636+2*t=b := by dsimp [t]; omega
  have cost : rank 66 636 (66-3)+66*t=rank 66 b (66-3) := by
    have base : rank 66 636 (66-3)=20973 := by decide
    omega
  have step := Gap.grow (a:=66) (b:=636) (by decide) (by decide) Window66.span_66_636 t
  rwa [eq,cost] at step

theorem intervals (a b : ℕ)
    (hit : (a=64 ∧ 924≤b ∧ b%2=0) ∨ (a=65 ∧ 519≤b ∧ b<1293 ∧ b%2=1) ∨
      (a=66 ∧ 636≤b ∧ b<2032 ∧ b%2=0)) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases hit with h|h|⟨rfl,lo,hi,par⟩
  · exact Window65Rows.intervals a b (.inl h)
  · exact Window65Rows.intervals a b (.inr h)
  exact row66_636 lo hi par

end Window66Rows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R3.H1 := by
  exact Window66Rows.intervals
