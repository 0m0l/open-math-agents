import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R3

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

theorem lower {d a b : ℕ} (hd : 3≤d) (ha : 4≤a) (ab : a≤b)
    (hit : a*b-2*rank a b (a-3)=d) : 2*d<a := by
  have pos := Nat.mul_pos (show 0<d by omega) (show 0<4*d-5 by omega)
  have bound := ((criterion hd ha ab).mp hit).2.1
  by_contra! small
  rw [Nat.sub_eq_zero_of_le small,zero_mul] at bound
  omega

end DeficitCensus

/- # A direct projection at either parity of the deficit

Choose the largest first index below 2d with the required parity
and no larger than a−2d. The least admissible width is obtained by
rounding a quotient upwards, then adjusting its parity once.
-/

namespace ParityFloor

open CriticalTensor.RectTail (rank)

def v (d : ℕ) := d*(4*d-5)

def index (d a : ℕ) := min (a-2*d) (2*d-2+a%2)

def width (d x t : ℕ) :=
  let q:=v d ⌈/⌉ x
  q+(q+t)%2

def cost (d x t : ℕ) := (x*width d x t-v d)/2

theorem parity (d x t : ℕ) : width d x t%2=t%2 := by
  dsimp only [width]
  omega

theorem least {d x t z : ℕ} (pos : 1≤x) (par : z%2=t%2) (fit : v d≤x*z) :
    width d x t≤z := by
  have bound : v d ⌈/⌉ x ≤ z := (ceilDiv_le_iff_le_mul pos).mpr fit
  dsimp only [width]
  omega

theorem bounds {d x : ℕ} (pos : 1≤x) (t : ℕ) :
    v d≤x*width d x t ∧ x*width d x t<v d+2*x := by
  have lo : v d ⌈/⌉ x ≤ width d x t := by dsimp only [width];omega
  refine ⟨(ceilDiv_le_iff_le_mul pos).mp lo,?_⟩
  by_contra! bad
  have small : 2≤width d x t := by
    by_contra! h
    have bound := Nat.mul_le_mul_left x (show width d x t≤1 by omega)
    omega
  have room : v d≤x*(width d x t-2) := by
    rw [Nat.mul_sub,Nat.mul_comm x 2]
    omega
  have := least (t:=t) pos (by have := parity d x t;omega) room
  omega

theorem ordered {d x : ℕ} (hd : 3≤d) (pos : 1≤x) (small : x<2*d) (t : ℕ) :
    x≤width d x t := by
  by_contra! bad
  have product := (bounds (d:=d) pos t).1
  have limit := Nat.mul_le_mul (show x≤2*d-1 by omega) (show width d x t≤2*d-2 by omega)
  have strict : (2*d-1)*(2*d-2)<v d := by
    obtain ⟨n,rfl⟩ : ∃ n, d=n+3 := ⟨d-3,by omega⟩
    rw [v,show 2*(n+3)-1=2*n+5 by omega,show 2*(n+3)-2=2*n+4 by omega,
      show 4*(n+3)-5=4*n+7 by omega]
    nlinarith
  omega

theorem decrease {d x z t : ℕ} (hd : 3≤d) (pos : 1≤x)
    (gap : x+2≤z) (small : z<2*d) : width d z t<width d x t := by
  by_contra! bad
  have hi := (bounds (d:=d) (by omega : 1≤z) t).2
  have lo := (bounds (d:=d) pos t).1
  have left := Nat.mul_le_mul_left x bad
  have right := Nat.mul_le_mul_right (width d z t) gap
  have side := ordered hd (by omega : 1≤z) small t
  rw [Nat.add_mul] at right
  omega

theorem width_mod (d x t : ℕ) : width d x (t%2)=width d x t := by
  dsimp only [width]
  omega

theorem floor_rank {d x t : ℕ} (hd : 3≤d)
    (pos : 1≤x) (small : x<2*d) (par : x*t%2=d%2) :
    let a:=2*d+x
    let b:=2*d+width d x t
    let c:=b+(a-3)
    a*b-2*rank a b (a-3)=d ∧ rank a b (a-3)=c*d+cost d x t := by
  intro a b c
  obtain ⟨lo,hi⟩ := bounds (d:=d) pos t
  have sides : c+3=4*d+x+width d x t := by dsimp [a,b,c];omega
  have same : (a*b)%2=d%2 := by
    rw [Nat.mul_mod] at par
    rw [Nat.mul_mod,show a%2=x%2 by dsimp [a];omega,
        show b%2=t%2 by dsimp [b];have := parity d x t;omega]
    exact par
  have area : a*b+v d=d*(2*c+1)+x*width d x t := by
    dsimp only [a,b,v]
    nlinarith only [congrArg (d*·) sides,
      congrArg (d*·) (show 4*d-5+5=4*d by omega)]
  have hit : a*b-2*rank a b (a-3)=d := by
    unfold rank
    rw [show a+b+(b+(a-3))-2 = 2*c+1 by dsimp [a,c];omega]
    apply (DeficitCensus.deficit_iff (by omega : 0<d) (a*b) c).mpr
    rw [Nat.add_mul d 2]
    exact ⟨same,by omega,by omega⟩
  have eq : d*(2*c+1)=2*(c*d)+d := by ring
  exact ⟨hit,by unfold cost;omega⟩

theorem project {a b d : ℕ} (hd : 3≤d) (ha : 4≤a) (ab : a≤b)
    (hit : a*b-2*rank a b (a-3)=d) :
    let x:=index d a
    1≤x ∧ x<2*d ∧ x*(b%2)%2=d%2 ∧
    ∃ i j : ℕ, a=2*d+x+2*i ∧ b=2*d+width d x (b%2)+2*j := by
  intro x
  have large := DeficitCensus.lower hd ha ab hit
  obtain ⟨par,area,_⟩ := (DeficitCensus.criterion hd ha ab).mp hit
  rw [Nat.mul_mod] at par
  have spec : 1≤x ∧ x<2*d ∧ x%2=a%2 ∧ 2*d+x≤a := by
    dsimp only [x,index]
    omega
  have product : x*(b%2)%2=d%2 := by
    rw [Nat.mul_mod,spec.2.2.1,Nat.mod_mod]
    exact par
  have mw : width d x (b%2) ≤ b-2*d := by
    apply least spec.1 (by omega)
    rcases le_total (a-2*d) (2*d-2+a%2) with h|h
    · rw [show x=a-2*d from min_eq_left h]
      exact area
    by_cases eq : 2*d-2+a%2=a-2*d
    · rw [show x=a-2*d from min_eq_left eq.ge]
      exact area
    have greater := Nat.mul_le_mul (show 2*d-2≤x by dsimp [x,index];omega)
      (show 2*d≤b-2*d by omega)
    apply le_trans _ greater
    obtain ⟨n,rfl⟩ : ∃ n, d=n+3 := ⟨d-3,by omega⟩
    rw [v,show 2*(n+3)-2=2*n+4 by omega,show 4*(n+3)-5=4*n+7 by omega]
    nlinarith
  have ow := parity d x (b%2)
  exact ⟨spec.1,spec.2.1,product,(a-(2*d+x))/2,(b-(2*d+width d x (b%2)))/2,
    by omega,by omega⟩

end ParityFloor

/- # A single predecessor for both parities

Project the first dimension onto the matching parity below 2d and choose
the least admissible width with the second side’s parity. At zero
surplus, an integral panel supplies the required tangent.
Otherwise only that one starting witness is needed. -/

namespace ParityFloor

open CriticalTensor
open CriticalTensor.RectTail (rank gap_multiple)

private theorem propagate {d a b u w i j : ℕ} (hd : 3≤d)
    (hu : 6≤u) (uw : u≤w) (room : 2*d≤u) (h : a=u+2*i) (k : b=w+2*j)
    (source : u*w-2*rank u w (u-3)=d) (target : a*b-2*rank a b (a-3)=d)
    (seed : Spans u w (w+(u-3)) (rank u w (u-3))) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  let p := rank u w (u-3)+u*j
  have line : u*b=2*p+d := by
    have base : u*w=2*rank u w (u-3)+d := by omega
    rw [k,Nat.mul_add]
    dsimp only [p]
    nlinarith only [base]
  have price : rank a b (a-3)=p+b*i := by
    have area : a*b=u*b+2*(b*i) := by rw [h];ring
    omega
  have side := Gap.grow (a:=u) (b:=w) (by omega) uw seed j
  rw [←k,show b+(u-3)=u+(b-3) by omega] at side
  have swap : Spans b u (u+(b-3)) p :=
    CriticalAugmented.zero_iff_spans.mp
      (CriticalAugmented.swap_first_second (CriticalAugmented.zero_iff_spans.mpr side))
  have cost : b*(2*u-1)≤4*p := by
    rw [Nat.mul_sub,Nat.mul_one,show b*(2*u)=2*(u*b) by ring]
    omega
  have both := rect_grow b u (u+(b-3)) 2 p b i swap
    (Gap.sharp (by omega) (by omega) cost) (cross_width_two b (by omega))
  rw [←h,show u+(b-3)+2*i=b+(a-3) by omega,←price] at both
  exact CriticalAugmented.zero_iff_spans.mp
    (CriticalAugmented.swap_first_second (CriticalAugmented.zero_iff_spans.mpr both))

theorem single {d a b : ℕ} (hd : 3≤d) (ha : 4≤a) (ab : a≤b)
    (level : a*b-2*rank a b (a-3)=d)
    (prove : let x:=index d a
      let t:=b%2
      let y:=width d x t
      let u:=2*d+x
      let w:=2*d+y
      let z:=w+(u-3)
      1≤x → x<2*d → x*t%2=d%2 → 0<cost d x t → Spans u w z (z*d+cost d x t)) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  obtain ⟨lo,hi,par,i,j,h,k⟩ := project hd ha ab level
  have sides := ordered hd lo hi (b%2)
  obtain ⟨base,price⟩ := floor_rank hd lo hi par
  apply propagate hd (by omega) (by omega) (by omega) h k base level
  by_cases integral : cost d (index d a) (b%2)=0
  · apply gap_multiple (by omega) (by omega)
    rw [price,integral,Nat.add_zero]
    exact dvd_mul_right _ _
  rw [price]
  exact prove lo hi par (Nat.pos_of_ne_zero integral)

end ParityFloor

/- # Complete tests above a first-side cutoff, at either parity

If the cutoff is no larger than 4d−2, the parity-preserving projection
cannot cross it. Thus one may discard the entire region below it without
having to supply any previously settled witness in that region. -/

namespace ParityFloor

open CriticalTensor
open CriticalTensor.RectTail (rank)

theorem cutoff_iff {d l : ℕ} (hd : 3≤d) (hl : 4≤l) (high : l≤4*d-2) :
    (∀ x t : ℕ, 1≤x → x<2*d → l≤2*d+x → t<2 → x*t%2=d%2 →
      let y:=width d x t
      let a:=2*d+x
      let b:=2*d+y
      let c:=b+(a-3)
      0<cost d x t → Spans a b c (c*d+cost d x t)) ↔
    ∀ a b : ℕ, l≤a → a≤b → a*b-2*rank a b (a-3)=d →
      Spans a b (b+(a-3)) (rank a b (a-3)) := by
  constructor
  · intro tests a b ha ab level
    apply single hd (hl.trans ha) ab level
    intro x t y u w z lo hi par pos
    have first : l≤2*d+x := by dsimp only [x,index];omega
    exact tests x t lo hi first (Nat.mod_lt _ (by decide : 0<2)) par pos
  intro all x t lo hi first _ par y a b c _
  have order := ordered hd lo hi t
  obtain ⟨level,price⟩ := floor_rank hd lo hi par
  have proof := all a b first (by dsimp only [a,b,y];omega) level
  change rank a b (a-3)=c*d+cost d x t at price
  rw [price] at proof
  exact proof

end ParityFloor

/- # A one-dimensional test at an odd deficit

Only one width parity is possible. A cutoff on the first dimension
keeps the test exact without any assumptions about smaller rows.
-/

namespace ParityFloor

open CriticalTensor CriticalTensor.RectTail

theorem odd_cutoff_iff {d l : ℕ} (hd : 3≤d) (odd : d%2=1) (hl : 4≤l) (high : l≤4*d-2) :
    (∀ x : ℕ, 1≤x → x<2*d → l≤2*d+x → x%2=1 →
      let a:=2*d+x
      let b:=2*d+width d x 1
      let c:=b+(a-3)
      0<cost d x 1 → Spans a b c (c*d+cost d x 1)) ↔
    ∀ a b : ℕ, l≤a → a≤b → a*b-2*rank a b (a-3)=d →
      Spans a b (b+(a-3)) (rank a b (a-3)) := by
  rw [←cutoff_iff hd hl high]
  constructor
  · intro h x t lo hi bound ht parity
    have one : t=1 := by
      by_contra! bad
      rw [show t=0 by omega,Nat.mul_zero] at parity
      omega
    subst t
    rw [Nat.mul_one] at parity
    exact h x lo hi bound (by omega)
  intro h x lo hi bound par
  exact h x 1 lo hi bound (by decide) (by rw [Nat.mul_one,par,odd])

end ParityFloor

namespace Deficit29A.Trees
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

private theorem a (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r (k+s) n m) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s (V f) g
abbrev b:=@A 0
abbrev c:=@B 0
abbrev d:=@C 0
abbrev e:=@D 0
abbrev f:=@A 1
abbrev g:=@E 0
abbrev h:=@A 3
abbrev i:=@F 0
abbrev j:=@A 2
abbrev k:=@C 3
abbrev l:=@E 3
abbrev m:=@B 3
abbrev n:=@G 0
abbrev o:=@H 0
abbrev p:=@C 2
abbrev q:=@L 0
abbrev r:=@D 1
abbrev s:=@C 6
abbrev t:=@D 3
abbrev u:=@C 4
abbrev v:=@C 1
abbrev w:=@B 5
abbrev x:=@E 2
abbrev y:=@C 5
abbrev z:=@S 0

abbrev DB:=mz 2 16 1
abbrev aN:=e DB DB
abbrev DC:=mz 2 8 1
abbrev aI:=e DC DC
abbrev aX:=mr 2 4
abbrev vE:=r aX aX
abbrev aK:=mz 2 5 1
abbrev bB:=e aK aK
abbrev PN:=q vE bB
abbrev pHC:=my 5 33 14
abbrev vF:=mz 4 8 1
abbrev fT:=mz 4 6 3
abbrev DD:=c fT fT
abbrev vG:=e DD DD
abbrev DE:=g vF (O 0 vG vG)
abbrev pHD:=mz 2 4 2
abbrev vH:=mz 2 2 2
abbrev iY:=X 0 0 0 vH (V vH)
lemma aE:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev cV:=n iY aE
abbrev bQ:=d cV cV
abbrev pHE:=n pHD bQ
abbrev bR:=my 3 6 3
abbrev vI:=my 2 6 4
abbrev dJ:=mz 2 2 1
abbrev vJ:=Z 2 0 0 (U (V (U dJ))) (V (U dJ))
abbrev o9:=mz 2 4 1
abbrev eY:=my 2 4 2
abbrev eZ:=e o9 eY
abbrev vK:=Z 1 0 0 (U (V vJ)) eZ
abbrev vL:=e vI vK
abbrev vM:=e bR vL
abbrev pHF:=e pHE (g bR vM)
abbrev pHG:=Z 1 0 0 (U (V vJ)) (V vJ)
abbrev pHH:=n vH aE
abbrev pA:=Z 3 0 0 (V pHG) (V (U pHH))
abbrev vN:=mz 4 5 2
abbrev iZ:=c vN vN
abbrev vO:=mz 7 7 1
abbrev pHI:=c vO vO
abbrev pHJ:=c vO pHI
abbrev PO:=z (n pA (e iZ iZ)) (a 0 vO pHJ)
abbrev pHK:=c (d (j aN (T 2 aI PN)) (c pHC pHC)) (b (b DE DE) (o (z pHE pHF) PO))
abbrev bS:=my 2 6 3
abbrev a0:=mz 2 3 1
abbrev a1:=z a0 aE
abbrev cJ:=n a0 a1
abbrev cK:=n a0 cJ
abbrev d4:=i cK cK
abbrev vP:=z bS d4
abbrev PP:=my 6 9 9
abbrev lH:=c PP (mz 6 9 6)
abbrev pB:=b vP lH
abbrev pHL:=c pB pB
abbrev PQ:=e pHL pHL
abbrev cW:=i a1 a1
abbrev gZ:=mz 3 9 1
abbrev i0:=my 3 9 3
abbrev cX:=c gZ i0
abbrev lI:=b cW cX
abbrev DF:=e eY eY
abbrev d5:=b aE DF
abbrev pHM:=my 2 8 1
abbrev pHN:=e pHM pHM
abbrev DG:=b d5 pHN
abbrev e0:=e a0 a0
abbrev cY:=e o9 o9
abbrev lJ:=q e0 cY
abbrev a5:=mr 2 3
abbrev g0:=r a5 a5
abbrev d6:=x a5 g0
abbrev cZ:=G 3 a0 d6
abbrev PR:=T 0 iY iY
abbrev b5:=d PR PR
abbrev vQ:=h (e lJ lJ) (b (l o9 cZ) b5)
abbrev pHO:=l DG vQ
abbrev pHP:=mz 9 15 5
abbrev pHQ:=c pHP pHP
abbrev PS:=my 2 16 12
abbrev DH:=mz 6 16 3
abbrev vR:=my 6 16 8
abbrev PT:=c DH vR
abbrev g1:=mr 2 8
abbrev pHR:=r g1 g1
abbrev d7:=W 0 dJ cY
abbrev pC:=e d7 d7
abbrev pHS:=i pC pC
abbrev pHT:=my 2 6 0
abbrev PU:=e pHT pHT
abbrev g2:=b aE PU
abbrev PV:=my 2 6 6
abbrev bT:=i aE aE
abbrev aR:=o aE bT
abbrev i1:=g PV aR
abbrev d8:=g PV i1
abbrev PW:=o cK d8
abbrev i2:=mz 2 6 1
abbrev a4:=e i2 i2
abbrev DI:=W 0 dJ a4
abbrev PX:=e DI DI
abbrev DJ:=i PX PX
abbrev aF:=mz 2 7 1
abbrev g3:=d d5 d5
abbrev g4:=d d5 g3
abbrev g5:=z aF g4
abbrev lK:=mz 7 7 4
abbrev pHU:=c lK (c lK lK)
abbrev PY:=mz 9 9 4
abbrev pHV:=c PY PY
abbrev vS:=c PY pHV
abbrev PZ:=mz 4 7 1
abbrev vT:=c PZ PZ
abbrev DK:=i bQ bQ
abbrev pD:=n aK DK
abbrev pHW:=c vS (c (d (n eZ vT) pD) pHV)
abbrev P0:=mr 2 2
abbrev pE:=e P0 dJ
abbrev vU:=q pE bB
abbrev pHX:=my 6 7 1
abbrev P1:=mz 7 9 7
abbrev pHY:=my 7 9 9
abbrev pF:=c P1 pHY
abbrev DL:=c P1 pF
abbrev pHZ:=c P1 DL
abbrev aL:=mz 2 9 1
abbrev cB:=b DF cV
abbrev i3:=d cB cB
abbrev c0:=d cB i3
abbrev pG:=g aL c0
abbrev P2:=my 3 33 16
abbrev vV:=mz 4 6 1
abbrev pH0:=my 2 3 0
abbrev cL:=b aE (e pH0 pH0)
abbrev fU:=e cL cL
abbrev lL:=c vV fU
abbrev pH1:=c i0 i0
abbrev cM:=e i0 pH1
abbrev g6:=g gZ cM
abbrev g7:=my 3 18 9
abbrev DM:=my 2 18 12
abbrev bH:=e i2 bS
abbrev vW:=mz 2 12 1
abbrev i4:=my 2 12 6
abbrev vX:=e vW i4
abbrev pH2:=q bH vX
abbrev pH3:=e DM pH2
abbrev pH4:=g (e P2 (c P2 P2)) (b (b lL g6) (g g7 (e g7 pH3)))
abbrev aG:=b bT bT
abbrev aA:=o aE aG
abbrev DN:=b d6 aA
abbrev bI:=b aA aA
abbrev pH:=mz 4 4 2
abbrev pH5:=c pH pH
abbrev c1:=W 0 dJ iY
abbrev dK:=O 0 c1 c1
abbrev pI:=z eY dK
abbrev vY:=g pHD bT
abbrev P3:=e pI vY
abbrev dL:=my 2 8 4
abbrev fV:=b dK dK
abbrev pH6:=my 4 8 5
abbrev P4:=b (O 0 (O 0 pA pH5) P3) (c (g dL fV) (c pH6 pH6))
abbrev pH7:=d P4 P4
abbrev DO:=e dL dL
abbrev c2:=b DO cB
abbrev cC:=mz 2 17 1
abbrev lM:=d c2 c2
abbrev c3:=d c2 lM
abbrev DP:=g cC c3
abbrev pH8:=d c2 (d DP DP)
abbrev pH9:=B 6 (k (p pHK pHK) (h (i PQ PQ) (F 3 PQ (c (k lI pHO) (c pHQ pHQ))))) (k (E 1 (j (g PS PT) (b (d pHR pHS) (g g2 PW))) (f (g (b DJ DJ) (z (z g5 (e lK (c pHU pHU))) pHW)) (i (n (z vU (c pHX pHX)) (e pHZ pHZ)) (n pG pHW)))) (c (k pH4 (g (b DN bI) pH4)) (o (i pH7 pH7) (c pH8 pH8))))
abbrev bC:=c (mz 3 11 3) (my 3 11 11)
abbrev DQ:=b a1 bC
abbrev pIA:=e DQ DQ
abbrev P5:=d pIA pIA
abbrev g8:=mr 4 4
abbrev P6:=my 2 4 4
abbrev lN:=g P6 bT
abbrev lO:=c g8 lN
abbrev pIB:=G 1 dK lO
abbrev bD:=e aF aF
abbrev cN:=e bH cL
abbrev DR:=z cL cN
abbrev P7:=n cL DR
abbrev DS:=c (mz 8 8 3) (g (W 0 dJ bD) P7)
abbrev pIC:=j (i P5 P5) (i (o (F 1 pIB pIB) DS) (g (my 3 14 13) P5))
abbrev pID:=mz 15 16 6
abbrev g9:=q e0 e0
abbrev aM:=e aL aL
abbrev lP:=b g9 aM
abbrev pIE:=d lP lP
abbrev P8:=d pIE pIE
abbrev e1:=my 2 15 9
abbrev lQ:=c (my 4 7 7) (mz 4 7 4)
abbrev DT:=h lQ (b (S 3 eY cZ) b5)
abbrev pIF:=l e1 (l e1 DT)
abbrev pIG:=my 15 33 19
abbrev pIH:=c pIG pIG
abbrev DU:=my 29 33 18
abbrev pII:=c DU (c DU DU)
abbrev lR:=O 0 a1 a1
abbrev vZ:=b lR lR
abbrev DV:=b vZ vZ
abbrev pIJ:=my 3 17 14
abbrev a6:=c (mz 3 8 3) (my 3 8 8)
abbrev fW:=H 3 aE d6
abbrev e2:=G 3 a0 fW
abbrev e3:=h a1 e2
abbrev DW:=h a6 e3
abbrev pIK:=m pIJ DW
abbrev pIL:=h DV pIK
abbrev P9:=my 12 33 17
abbrev dM:=mz 3 3 2
abbrev pJ:=e dM a1
abbrev DX:=Z 1 0 0 (V (U pJ)) (U (V (U pJ)))
abbrev pK:=my 3 9 5
abbrev dN:=mz 3 3 1
abbrev DY:=a 0 dN dN
abbrev DZ:=e pK (b DY cW)
abbrev Qa:=b DX DZ
abbrev D0:=b Qa (b DZ DZ)
abbrev v0:=my 3 33 22
abbrev D1:=mz 3 33 2
abbrev Qb:=c v0 D1
abbrev D2:=mz 4 16 2
abbrev Qc:=mr 2 16
abbrev hA:=my 2 16 8
abbrev Qd:=e Qc hA
abbrev pIM:=r Qd Qd
abbrev Qe:=f lO lO
abbrev Qf:=my 2 3 2
abbrev pIN:=g dL aI
abbrev Qg:=n Qf pIN
abbrev Qh:=my 7 33 16
abbrev pIO:=c Qh (c Qh Qh)
abbrev pIP:=c pIO pIO
abbrev pIQ:=B 7 (c (d pIL (c P9 (c P9 P9))) (d D0 (d D0 (d D0 (d (c v0 Qb) D0))))) (g (E 4 pIL (j (B 2 D2 pIM) (b Qe (e Qg Qg)))) (e pIP pIP))
abbrev dO:=my 3 34 17
abbrev pIR:=mz 4 34 3
abbrev pIS:=my 2 8 0
abbrev pIT:=my 2 17 4
abbrev v1:=b (b (e pIS pIS) cB) (e pIT pIT)
abbrev pIU:=g dO (g dO (g dO (g dO (g dO (g dO (c pIR (d v1 v1)))))))
abbrev D3:=mz 10 17 5
abbrev D4:=d lM lM
abbrev e4:=d c2 D4
abbrev pIV:=c D3 (c e4 e4)
abbrev pIW:=b pIV pIV
abbrev D5:=my 19 34 17
abbrev pIX:=c D5 (c D5 D5)
abbrev pIY:=c pIX pIX
abbrev pIZ:=g (e pIU (e pIW pIW)) (c D5 (c pIY pIY))
abbrev pI0:=my 3 17 9
abbrev a2:=b aR aR
abbrev Qi:=my 3 8 5
abbrev bU:=n a0 aR
abbrev e5:=n a0 bU
abbrev pL:=c gZ gZ
abbrev b6:=e gZ pL
abbrev Qj:=b (e Qi e5) b6
abbrev pI1:=b (t pI0 (b fW a2)) Qj
abbrev Qk:=my 5 34 17
abbrev pM:=c Qk (c Qk Qk)
abbrev Ql:=e dO (c dO dO)
abbrev pI2:=g dO (g dO pIU)
abbrev pI3:=d (d pI1 (d pM pM)) (d Ql (g dO pI2))
abbrev Qm:=my 2 34 17
abbrev Qn:=mr 2 34
abbrev pI4:=r Qn Qn
abbrev pI5:=x Qm pI4
abbrev D6:=my 11 34 17
abbrev pI6:=c D6 (c D6 D6)
abbrev Qo:=my 7 34 17
abbrev pI7:=g cC (g cC e4)
abbrev pI8:=b pI7 pI7
abbrev pI9:=mz 6 8 2
abbrev d9:=mr 2 6
abbrev Qp:=e d9 bS
abbrev Qq:=r vI Qp
abbrev a7:=g aK cV
abbrev dP:=g aK a7
abbrev eA:=z aK dP
abbrev hB:=n aK eA
abbrev pJA:=f (c pI9 pI9) (i (E 1 vI Qq) hB)
abbrev v2:=c (mz 3 4 3) (my 3 4 4)
abbrev v3:=h v2 fW
abbrev D7:=h aG v3
abbrev hC:=b cK a2
abbrev D8:=b D7 hC
abbrev lS:=mz 3 3 3
abbrev v4:=a 0 lS lS
abbrev cD:=c lS v4
abbrev c4:=i cD cD
abbrev i5:=n a1 c4
abbrev lT:=O 3 a1 d6
abbrev pJB:=G 3 a1 lT
abbrev pJC:=H 3 cD pJB
abbrev Qr:=my 6 34 17
abbrev pJD:=c Qr Qr
abbrev lU:=b fV fV
abbrev v5:=mr 2 9
abbrev pJE:=e v5 aL
abbrev lV:=T 1 aI pJE
abbrev cO:=n a5 a1
abbrev lW:=f cO cO
abbrev D9:=mz 3 5 3
abbrev Ea:=my 3 5 5
abbrev cP:=c D9 Ea
abbrev i6:=b bT cP
abbrev Qs:=b lW i6
abbrev Qt:=n a5 aG
abbrev eB:=f a6 Qt
abbrev pJF:=f Qs eB
abbrev pJG:=k (f lV lV) pJF
abbrev c5:=g cC c2
abbrev Eb:=g cC c5
abbrev i7:=c vF vF
abbrev Qu:=my 3 4 1
abbrev pN:=c Qu Qu
abbrev cE:=i cJ cJ
abbrev v6:=o pN cE
abbrev pJH:=b Eb (b i7 v6)
abbrev lX:=mz 4 4 1
abbrev i8:=c lX lX
abbrev pO:=a 0 lX i8
abbrev v7:=O 0 pO pO
abbrev v8:=n eZ i8
abbrev v9:=e v8 v8
abbrev hD:=my 2 4 3
abbrev Ec:=E 1 hD cO
abbrev pJI:=S 1 hD Ec
abbrev pJJ:=f (O 0 v7 v7) (S 1 v9 (z pJI (e bQ bQ)))
abbrev pJK:=my 3 34 27
abbrev a8:=c (mz 3 7 3) (my 3 7 7)
abbrev hE:=o aE a8
abbrev i9:=b lW hE
abbrev wA:=n a5 bU
abbrev aO:=c (mz 3 9 3) (my 3 9 9)
abbrev wB:=b wA aO
abbrev pJL:=f i9 wB
abbrev Qv:=my 6 34 19
abbrev pJM:=c Qv Qv
abbrev pJN:=B 10 (C 9 (e (f pJA pJA) (e pM pM)) (e (t (t D8 D8) (l (my 3 34 13) (h (b i5 i5) (h b6 pJC)))) (c pJD pJD))) (w (d (E 5 (b lU pH3) (w (my 5 34 25) pJG)) (c (my 8 34 20) (d pJH pJH))) (k (f pJJ pJJ) (g (t pJK (m pJK pJL)) (c pJM pJM))))
abbrev pJO:=C 55 (A 27 (F 13 pH9 pH9) (F 20 (c (k (B 2 pIC pIC) (c (h (c pID pID) (F 3 P8 (l e1 (l e1 (l e1 pIF))))) (c pIH pIH))) (c DU (c pII pII))) (C 10 pIQ pIQ))) (A 55 (i pIZ pIZ) (F 42 (B 7 (m pI3 pI3) (d (g (E 4 pI1 (D 2 pI5 pI5)) (c D6 (c pI6 pI6))) (g (c Qo Qo) (g Qo (c pI2 (c pI8 pI8)))))) (C 21 pJN pJN)))
abbrev pJP:=B 108 pJO pJO
abbrev wC:=my 25 67 31
abbrev pJQ:=c wC (c wC wC)
abbrev Ed:=c wC (c pJQ pJQ)
abbrev pJR:=my 3 67 31
abbrev wD:=c dN dN
abbrev Qw:=Z 6 0 0 (U (V (U dN))) (V (U wD))
abbrev wE:=c dM dM
abbrev Ee:=Y 3 0 0 (U (V dM)) (U wE)
abbrev lY:=Z 2 0 0 (V Qw) (V (U Ee))
abbrev jA:=my 3 9 4
abbrev Qx:=mz 3 7 1
abbrev lZ:=c Qx Qx
abbrev pJS:=o c1 lZ
abbrev Ef:=e jA pJS
abbrev Qy:=b lY Ef
abbrev pJT:=b Qy (b Ef Ef)
abbrev wF:=mz 2 33 1
abbrev pJU:=e hA hA
abbrev eC:=b pJU c2
abbrev fX:=g wF eC
abbrev aP:=c (mz 3 17 3) (my 3 17 17)
abbrev Qz:=b DW aP
abbrev pJV:=my 3 34 15
abbrev pJW:=l pJR (l pJR (h (d pJT (c v0 fX)) (m (my 6 34 23) (d Qz (c pJV pJV)))))
abbrev pJX:=m pJW pJW
abbrev QA:=my 5 67 31
abbrev QB:=my 5 67 49
abbrev bJ:=T 0 aI aI
abbrev e6:=Z 1 0 1 (V (U dJ)) (U pE)
abbrev wG:=b e6 a4
abbrev e7:=T 1 aI wG
abbrev l0:=f bJ e7
abbrev l1:=q aI aM
abbrev pJY:=b lV l1
abbrev QC:=f l0 pJY
abbrev aD:=b aG aG
abbrev fY:=n a0 cK
abbrev wH:=n a5 fY
abbrev bE:=c (mz 3 10 3) (my 3 10 10)
abbrev Eg:=f aD (b wH bE)
abbrev QD:=f eB eB
abbrev Eh:=j Eg QD
abbrev Ei:=my 4 67 31
abbrev pP:=i b5 b5
abbrev pJZ:=b pP pP
abbrev pJ0:=c pJZ pJZ
abbrev b7:=n P0 c1
abbrev hF:=r hD b7
abbrev Ej:=E 1 hD hF
abbrev pJ1:=mz 4 9 1
abbrev QE:=c pJ1 pJ1
abbrev pJ2:=b (Z 1 1 0 Ej (V b5)) QE
abbrev QF:=c Eb Eb
abbrev pJ3:=b Ej dP
abbrev pJ4:=f i7 pJ3
abbrev pJ5:=r pJ4 pJ4
abbrev pJ6:=E 4 Ei (E 4 Ei (E 4 Ei (E 4 Ei (j (j pJ0 (r pJ2 pJ2)) (j QF pJ5)))))
abbrev pJ7:=c Ed Ed
abbrev pJ8:=c wC pJ7
abbrev wI:=my 31 67 36
abbrev QG:=c wI wI
abbrev pJ9:=c wI (c QG QG)
abbrev pKA:=c wI (c pJ9 pJ9)
abbrev pKB:=my 10 33 11
abbrev pKC:=c pKB pKB
abbrev pKD:=my 10 17 5
abbrev pKE:=b pKC (b e4 (c pKD pKD))
abbrev Ek:=T 1 aN e7
abbrev bF:=e cC cC
abbrev QH:=q e7 bF
abbrev QI:=f Ek QH
abbrev wJ:=b cJ cJ
abbrev fZ:=b wJ wJ
abbrev QJ:=b fZ aP
abbrev wK:=e a5 a0
abbrev dQ:=b a1 a1
abbrev wL:=o wK dQ
abbrev wM:=b wL aO
abbrev wN:=f i9 wM
abbrev pKF:=k QI (h QJ wN)
abbrev pKG:=y pKE (d pKF pKE)
abbrev pKH:=w pKG pKG
abbrev pKI:=B 10 pKH pKH
abbrev pKJ:=my 3 33 29
abbrev pKK:=b pIK Qj
abbrev hG:=my 7 67 36
abbrev QK:=d (h (c pKJ QJ) pKK) (c hG (c hG hG))
abbrev pKL:=m QK QK
abbrev pKM:=my 10 33 22
abbrev pKN:=my 10 17 12
abbrev l2:=mz 6 7 3
abbrev l3:=c l2 l2
abbrev pKO:=n i2 l3
abbrev El:=mz 6 8 3
abbrev eD:=c El El
abbrev f0:=G 3 a0 cZ
abbrev bG:=G 3 a0 f0
abbrev f1:=l bS bG
abbrev wO:=c (mz 5 6 5) (my 5 6 6)
abbrev Em:=i f1 wO
abbrev pKP:=h eD Em
abbrev QL:=my 5 33 12
abbrev pKQ:=c QL QL
abbrev pKR:=e QL (c pKQ pKQ)
abbrev pQ:=e aX o9
abbrev l4:=q pQ cY
abbrev wP:=q l4 aM
abbrev pKS:=f wP wP
abbrev pKT:=l pKS D8
abbrev c6:=z aK bQ
abbrev jB:=i a7 a7
abbrev En:=b jB jB
abbrev pKU:=b c6 En
abbrev pKV:=my 10 17 13
abbrev QM:=b (c pKV pKV) e4
abbrev pR:=c (mz 3 33 3) (my 3 33 33)
abbrev Eo:=d eC eC
abbrev hH:=d eC Eo
abbrev wQ:=d hH hH
abbrev pKW:=my 12 34 15
abbrev QN:=d (h pR Qz) (b wQ (c pKW pKW))
abbrev pKX:=k QN QN
abbrev QO:=my 60 67 38
abbrev QP:=c QO QO
abbrev QQ:=c QP QP
abbrev QR:=c (s pKX pKX) QQ
abbrev Ep:=q b7 bB
abbrev l5:=T 1 aI Ep
abbrev pKY:=f aN l5
abbrev l6:=b l5 bF
abbrev Er:=f pKY l6
abbrev wR:=b aR aO
abbrev QS:=mz 3 18 3
abbrev dR:=c QS (my 3 18 18)
abbrev QT:=b wR dR
abbrev hI:=H 3 aE fW
abbrev wS:=H 3 aE hI
abbrev pS:=h a6 wS
abbrev pKZ:=h QT (b pS aP)
abbrev pK0:=my 10 17 8
abbrev pK1:=my 4 33 11
abbrev QU:=c pK1 pK1
abbrev pK2:=my 4 17 8
abbrev pK3:=b QU (b lM (c pK2 pK2))
abbrev pK4:=my 6 33 11
abbrev Es:=c pK4 pK4
abbrev QV:=my 6 17 8
abbrev pK5:=c QV QV
abbrev pK6:=b c3 pK5
abbrev pK7:=d Er (b Es pK6)
abbrev pK8:=p pK7 pK7
abbrev pK9:=f aD eB
abbrev l7:=n a5 dQ
abbrev bV:=n a0 e5
abbrev l8:=n a0 bV
abbrev hJ:=b l7 l8
abbrev pLA:=f hJ hJ
abbrev QW:=my 8 67 23
abbrev QX:=c hH hH
abbrev QY:=g hH (e QX QX)
abbrev QZ:=my 10 34 13
abbrev pLB:=c QZ (c QZ QZ)
abbrev Q0:=d Eo Eo
abbrev hK:=d eC Q0
abbrev pLC:=c hK hK
abbrev pLD:=c pLC pLC
abbrev Q1:=g hK (e pLD pLD)
abbrev Q2:=my 9 34 21
abbrev pLE:=c Q2 Q2
abbrev pLF:=c Q2 (c pLE pLE)
abbrev Et:=d pLF pLF
abbrev pLG:=i Et Et
abbrev wT:=my 15 67 36
abbrev pLH:=c wT wT
abbrev l9:=mr 2 7
abbrev pT:=G 3 a0 bG
abbrev wU:=E 6 l9 (k pT pT)
abbrev pLI:=H 7 d5 wU
abbrev pLJ:=H 7 g4 pLI
abbrev aC:=o aE aD
abbrev Eu:=mz 4 18 2
abbrev pU:=d aC (c Eu Eu)
abbrev f2:=b aD aD
abbrev aJ:=o aE f2
abbrev pLK:=mz 4 34 2
abbrev pLL:=c pLK pLK
abbrev pLM:=d aJ pLL
abbrev pLN:=b (b pLJ pU) pLM
abbrev pLO:=B 7 hG pLN
abbrev Q3:=mz 2 18 1
abbrev cF:=e Q3 Q3
abbrev Q4:=b lP cF
abbrev wV:=b (f b7 b7) aM
abbrev pLP:=j Q4 (j bF wV)
abbrev pLQ:=B 4 (my 4 67 36) (D 2 pLP pLP)
abbrev pLR:=B 15 wT (B 15 wT (C 8 pLO (u pLQ pLQ)))
abbrev Q5:=B 15 pLH pLR
abbrev Q6:=B 15 (c wT pLH) pLR
abbrev pV:=my 3 33 11
abbrev wW:=mz 3 33 1
abbrev Q7:=c wW pV
abbrev pLS:=e pJT (e pV Q7)
abbrev pLT:=f Qs hJ
abbrev pLU:=my 3 34 8
abbrev pLV:=t Eh Eh
abbrev pLW:=c v0 v0
abbrev Q8:=my 2 8 6
abbrev wX:=mr 3 8
abbrev hL:=my 3 8 3
abbrev pLX:=c wX hL
abbrev cG:=my 2 10 5
abbrev f3:=b a7 a7
abbrev pW:=g cG f3
abbrev Q9:=f (e fX pLW) (B 1 (my 4 34 19) (f (g hA lU) (b (E 1 Q8 pLX) pW)))
abbrev pLY:=r Q9 Q9
abbrev Ev:=k pLY (x Q9 pLY)
abbrev pLZ:=my 5 67 18
abbrev wY:=T 0 cY cY
abbrev bW:=q e0 a4
abbrev mA:=b wY bW
abbrev jC:=b bJ mA
abbrev pL0:=g g1 a6
abbrev Ra:=mz 4 8 2
abbrev hM:=c Ra Ra
abbrev pL1:=b pL0 hM
abbrev pL2:=k jC (j pL1 (v e7 e7))
abbrev pL3:=my 5 9 9
abbrev jD:=c (mz 5 9 5) pL3
abbrev Ew:=b DK jD
abbrev pL4:=C 10 (c pLZ pLZ) (A 5 (k (v l0 l0) pL2) (d pJG (b Ew Ew)))
abbrev Ex:=w (B 10 pL4 pL4) Ev
abbrev pL5:=D 25 (w (C 12 (l (my 3 67 49) (h pLS (m (my 6 34 16) (d pLT (c pLU pLU))))) (s pLV pLV)) Ev) Ex
abbrev pL6:=D 10 Ex (w Ev Ev)
abbrev pL7:=A 437 (B 216 pJP pJP) (B 347 (F 65 (d (e (B 25 Ed (C 13 (D 6 pJX pJX) (D 8 (E 5 (c QA (c QA QA)) (w QB (w QB (w QB (l QC Eh))))) (B 4 pJ6 pJ6)))) pJ8) (c QG (c wI (c pKA pKA)))) (C 25 (D 40 pJ8 (B 20 pKI pKI)) (D 25 pJ7 (B 25 Ed (C 13 (D 6 pKL pKL) (D 10 (m (b (c pKM pKM) (b (c pKN pKN) e4)) QK) (A 5 (c (w (my 10 33 21) (k (r Ek Ek) (h (b pKO pKO) pKP))) (d pKR pKR)) (c (c (d pKT (b pKU pKU)) QM) (c QM QM))))))))) (B 300 (F 23 (B 12 QR QR) (m (C 8 (C 7 (d (k Er pKZ) (b pKC (b e4 (c pK0 pK0)))) (d (E 7 (ml 2 67 0 55 40 0) (u pKZ (p Er Er))) (d pK3 pK3))) (u pK8 pK8)) (d (g (c (g (j pK9 pLA) (c QW (c QW QW))) (b QY (c pLB pLB))) (b Q1 (c Et Et))) (i (i Q1 Q1) (c pLG pLG))))) (F 145 (C 95 (B 30 (C 15 Q5 Q5) (C 15 Q6 Q6)) (C 50 pL5 (D 25 Ex Ex))) (C 65 (C 35 pL5 pL6) (E 35 (D 15 Q5 Q6) pL6)))))
abbrev pL8:=D 869 pL7 pL7
abbrev f4:=e aX eY
abbrev Ey:=q f4 eZ
abbrev Rb:=e DC dL
abbrev pL9:=b (r (my 2 16 11) (b Ey Rb)) c5
abbrev Rc:=d bU bU
abbrev Rd:=g g2 cX
abbrev Re:=g g2 Rd
abbrev pMA:=d (v pL9 pL9) (b (o Rc Re) (b pG pG))
abbrev b8:=n a0 bT
abbrev f5:=i b8 b8
abbrev mB:=g aL i3
abbrev Ez:=b mB mB
abbrev pMB:=my 2 16 5
abbrev pMC:=b (e pMB pMB) c2
abbrev pMD:=n eY lQ
abbrev pME:=b b5 b5
abbrev f6:=c (my 4 6 6) (mz 4 6 4)
abbrev pMF:=my 6 10 0
abbrev pMG:=c pMF pMF
abbrev EA:=d i3 i3
abbrev mC:=i cB EA
abbrev wZ:=n aL (n aL mC)
abbrev w0:=n aL wZ
abbrev pMH:=my 12 16 5
abbrev jE:=d c3 c3
abbrev pMI:=my 6 16 5
abbrev bK:=g aL cB
abbrev hN:=b bK bK
abbrev pMJ:=b lI hN
abbrev pMK:=q e0 bB
abbrev pML:=b (b pMK pMK) bF
abbrev aU:=c (mz 3 16 3) (my 3 16 16)
abbrev Rf:=h aU pS
abbrev pMM:=k (b (c pMH pMH) jE) (k (b (c pMI pMI) c3) (k pMJ (k pML Rf)))
abbrev pMN:=my 13 17 7
abbrev hO:=q iY bB
abbrev w1:=T 0 a4 hO
abbrev pMO:=d w1 w1
abbrev e8:=my 2 9 6
abbrev pX:=q pQ bB
abbrev Rg:=E 1 e8 pX
abbrev EB:=my 6 9 6
abbrev EC:=i c1 c1
abbrev Rh:=i EC EC
abbrev ED:=i Rh Rh
abbrev pMP:=my 7 8 4
abbrev pMQ:=i ED (c pMP pMP)
abbrev pMR:=my 4 26 4
abbrev eE:=q wK e0
abbrev Ri:=q eE bD
abbrev Rj:=b fY fY
abbrev aB:=o aE a2
abbrev pMS:=b Rj aB
abbrev pMT:=my 12 17 5
abbrev pMU:=my 6 17 5
abbrev pMV:=c pMU pMU
abbrev EE:=z eY v2
abbrev Rk:=b EE EE
abbrev Rl:=d Rk Rk
abbrev Rm:=my 2 8 5
abbrev w2:=z aX dK
abbrev Rn:=b w2 b5
abbrev pMW:=c (my 4 8 4) Ra
abbrev e9:=g aL bK
abbrev mD:=g aL e9
abbrev jF:=g aL mD
abbrev w3:=g aL jF
abbrev Ro:=g aL w3
abbrev pMX:=b (d Rn pMW) Ro
abbrev Rp:=k (b jE (c pMT pMT)) (k (b c3 pMV) (f (H 2 Rl (F 2 Rk (x Rm (F 1 Ec Ec)))) pMX))
abbrev pMY:=C 13 (A 6 (F 3 (p pMA pMA) (d (k (b (b f5 Rd) Ez) (l pMC (l pMC (h (b pMD pMD) (h pME (o cZ f6)))))) (b (i (o aR pMG) w0) (i w0 w0)))) (F 3 pMM pMM)) (A 6 (F 3 (F 2 (F 2 (c pMN pMN) (F 2 (d pMO pMO) (i (v Rg Rg) (g e8 (c EB (mz 6 9 4)))))) (p (b pMQ pMQ) (p (c pMR pMR) (g (f Ri Ri) pMS)))) Rp) (F 3 Rp Rp))
abbrev pMZ:=g g1 DO
abbrev Rq:=b pMZ cX
abbrev Rr:=f Q7 (b Rq c5)
abbrev pM0:=v Rr Rr
abbrev pM1:=n a5 aD
abbrev EF:=f aU pM1
abbrev pM2:=f wB wB
abbrev Rs:=j EF pM2
abbrev Rt:=f bJ l5
abbrev pY:=b e7 mA
abbrev Ru:=f Rt pY
abbrev pM3:=p Ru Ru
abbrev pM4:=u Rs pM3
abbrev pM5:=C 14 (p pM0 pM0) (C 7 pM4 pM4)
abbrev w4:=my 3 67 40
abbrev aS:=b cP aA
abbrev Rv:=b aS aC
abbrev Rw:=h Rv D8
abbrev Rx:=my 15 67 27
abbrev pM6:=c Rx Rx
abbrev pM7:=c Rx pM6
abbrev Ry:=my 30 67 27
abbrev pM8:=B 65 pMY (B 39 pMY (F 3 (B 36 (my 52 67 42) (C 18 pM5 pM5)) (d (d (l w4 (l w4 (l w4 (l w4 (t w4 Rw))))) pM7) (c Ry (c Ry Ry)))))
abbrev mE:=my 7 67 40
abbrev EG:=b e7 bF
abbrev Rz:=f pKY EG
abbrev RA:=B 7 mE (B 7 mE (u Rw (D 2 Rz Rz)))
abbrev pM9:=E 7 mE (D 7 mE (B 7 mE (B 7 mE (B 7 mE RA))))
abbrev pNA:=B 14 (C 7 RA RA) (D 7 pM9 pM9)
abbrev pNB:=D 28 pNA pNA
abbrev EH:=my 53 67 27
abbrev pNC:=c EH (c EH EH)
abbrev pND:=c EH (c pNC pNC)
abbrev pNE:=A 112 (B 91 pM8 pM8) (i (C 56 pNB pNB) (c pND pND))
abbrev pNF:=my 3 16 11
abbrev bL:=c (mz 3 6 3) (my 3 6 6)
abbrev pZ:=b bL aA
abbrev eF:=g aX eZ
abbrev EI:=e eF cJ
abbrev eG:=my 3 9 6
abbrev jG:=mz 3 9 2
abbrev w5:=e jG bK
abbrev pNG:=j (e pNF (c pNF pZ)) (b (F 1 EI EI) (g eG w5))
abbrev w6:=mz 4 4 3
abbrev w7:=c w6 w6
abbrev f7:=e w7 w7
abbrev jH:=W 0 lX f7
abbrev w8:=mz 5 5 1
abbrev pNH:=c w8 w8
abbrev RB:=a 0 w8 (c w8 pNH)
abbrev RC:=z jH RB
abbrev RD:=b (b pHF RC) (b RC RC)
abbrev pNI:=d (D 2 pNG pNG) (g (g (my 2 33 22) Qb) RD)
abbrev pNJ:=B 4 pNI pNI
abbrev p0:=c pH pA
abbrev EJ:=i p0 p0
abbrev RE:=r Rm Ey
abbrev pNK:=my 3 8 4
abbrev pNL:=c pNK pNK
abbrev pNM:=e RE pNL
abbrev pNN:=f (b EJ EJ) (b pNM g6)
abbrev pNO:=v pNN pNN
abbrev RF:=g hA aN
abbrev EK:=e fV fV
abbrev pNP:=i EK EK
abbrev pNQ:=c hL hL
abbrev w9:=e hL pNQ
abbrev EL:=i pO pO
abbrev pNR:=b (g wX w9) EL
abbrev xA:=c jG jG
abbrev aV:=e jG xA
abbrev pNS:=g eG aV
abbrev xB:=g aL pG
abbrev RG:=c (mz 8 9 5) xB
abbrev pNT:=my 2 16 3
abbrev mF:=q b7 cY
abbrev pNU:=q mF aI
abbrev mG:=T 1 aI pX
abbrev pNV:=x (b (e pNT pNT) c2) (f pNU mG)
abbrev pNW:=p pNV pNV
abbrev pNX:=e RD RD
abbrev pNY:=my 6 33 8
abbrev pNZ:=c pNY pNY
abbrev pN0:=e g1 DC
abbrev EM:=q pN0 aI
abbrev pN1:=f EM e7
abbrev pN2:=D 2 pN1 pN1
abbrev pN3:=z dL DJ
abbrev pN4:=b pN3 pN3
abbrev pN5:=d pN4 pN4
abbrev pN6:=i P3 P3
abbrev RH:=mz 4 7 2
abbrev f8:=c RH RH
abbrev fA:=mr 2 5
abbrev bX:=i cV bQ
abbrev xC:=n aK bX
abbrev pN7:=n fA xC
abbrev pN8:=mz 5 8 3
abbrev pN9:=H 1 (e pN6 pN6) (S 1 (W 0 pH (e f8 f8)) (c pN7 (c pN8 pN8)))
abbrev xD:=W 0 lX v7
abbrev pOA:=O 0 xD xD
abbrev pOB:=n P6 fU
abbrev pOC:=my 4 10 0
abbrev pOD:=d aA (c pOC pOC)
abbrev pOE:=my 7 17 5
abbrev pOF:=f (b pOA pOA) (c (b (d l7 pOB) pOD) (c pOE pOE))
abbrev pOG:=r pOF pOF
abbrev pOH:=B 4 (B 2 (C 8 (g l0 pNZ) (u pN2 pN2)) (H 2 (c pN5 pN5) (v pN9 pN9))) (p pOG pOG)
abbrev RI:=my 13 17 9
abbrev RJ:=c RI RI
abbrev pOI:=c RJ RJ
abbrev EN:=my 6 17 13
abbrev mH:=g bS cW
abbrev xE:=i mH mH
abbrev pOJ:=h xE Em
abbrev pOK:=m EN (m EN pOJ)
abbrev RK:=my 7 17 9
abbrev RL:=c RK RK
abbrev pOL:=c RL RL
abbrev pOM:=F 6 (c pOI pOI) (e (t pOK pOK) (e pOL pOL))
abbrev pON:=my 12 34 20
abbrev pOO:=z bH cN
abbrev EO:=n bH pOO
abbrev RM:=mz 6 18 3
abbrev xF:=my 6 18 9
abbrev EP:=c RM xF
abbrev xG:=my 6 34 18
abbrev bY:=Y 3 0 0 g9 (U bH)
abbrev RN:=g bH bY
abbrev RO:=z bH RN
abbrev mI:=T 0 aI bW
abbrev p1:=b l5 mI
abbrev p2:=g hD cJ
abbrev mJ:=b p2 p2
abbrev EQ:=d b7 pHG
abbrev RP:=my 2 10 10
abbrev ER:=g RP aA
abbrev pOP:=my 8 34 21
abbrev bM:=mz 2 13 1
abbrev ES:=e bS bS
abbrev f9:=b ES d5
abbrev ET:=g bM f9
abbrev jI:=g bM ET
abbrev EU:=c jI jI
abbrev p3:=mz 4 6 2
abbrev mK:=c p3 p3
abbrev xH:=f mK (g l9 a8)
abbrev pOQ:=B 1 xH xH
abbrev p4:=mz 5 13 3
abbrev EV:=d f9 f9
abbrev pOR:=c p4 (g bM EV)
abbrev pOS:=F 2 (e EU EU) (g pOQ (c p4 pOR))
abbrev pOT:=F 2 pOS pOS
abbrev RQ:=e aU aU
abbrev pOU:=my 4 16 8
abbrev pOV:=d hO hO
abbrev RR:=i pOV pOV
abbrev RS:=b RR RR
abbrev pOW:=d (D 2 RQ (B 2 pOU pIM)) (c RS RS)
abbrev jJ:=my 4 6 3
abbrev pOX:=O 1 f4 f4
abbrev EW:=G 2 f4 pOX
abbrev pOY:=m jJ EW
abbrev pOZ:=t jJ pOY
abbrev EX:=c f5 f5
abbrev EY:=my 2 6 5
abbrev RT:=d fV fV
abbrev pO0:=n EY RT
abbrev EZ:=c pO0 pO0
abbrev hP:=my 7 9 4
abbrev cH:=g aF d5
abbrev p5:=mz 7 7 3
abbrev xI:=my 5 7 2
abbrev pO1:=c xI xI
abbrev p6:=c p5 (i lJ pO1)
abbrev E0:=r fA fA
abbrev xJ:=T 2 cY E0
abbrev E1:=my 5 9 3
abbrev pO2:=c E1 E1
abbrev E2:=c hP (c hP hP)
abbrev pO3:=c E2 E2
abbrev pO4:=O 5 (B 2 pOW pOW) (D 2 (i (e (i pOZ EX) EZ) (e EZ EZ)) (F 2 (g hP (e hP (c hP (c hP (c hP (n cH p6)))))) (e (d xJ pO2) pO3)))
abbrev pO5:=O 9 pO4 pO4
abbrev pO6:=my 3 67 34
abbrev p7:=b d6 aG
abbrev pO7:=b p7 aC
abbrev pO8:=b aC aC
abbrev p8:=o aE pO8
abbrev pO9:=b pO7 p8
abbrev pPA:=t pO6 pO9
abbrev RU:=my 12 67 33
abbrev pPB:=d (l pO6 pPA) (c RU (c RU RU))
abbrev jK:=my 7 67 34
abbrev RV:=j cY (W 2 dJ vE)
abbrev pPC:=j aI RV
abbrev pPD:=j aN pPC
abbrev pPE:=mz 2 34 1
abbrev mL:=e pPE pPE
abbrev pPF:=x (my 2 67 34) (b pPD mL)
abbrev pPG:=B 7 jK (E 4 pPA (D 2 pPF pPF))
abbrev pPH:=c jK (c jK jK)
abbrev pPI:=c pPH pPH
abbrev pPJ:=B 7 (m pPB pPB) (g pPG (e pPI pPI))
abbrev xK:=q iY a4
abbrev p9:=b xK xK
abbrev jL:=b aI bW
abbrev RW:=j (b p9 bF) (j jL wV)
abbrev RX:=D 2 RW RW
abbrev pPK:=my 11 67 29
abbrev pPL:=c pPK pPK
abbrev pPM:=g RX (c pPL pPL)
abbrev pPN:=B 4 pPM pPM
abbrev pPO:=D 8 pPN pPN
abbrev E3:=mz 6 11 3
abbrev RY:=c E3 E3
abbrev RZ:=my 5 16 5
abbrev pPP:=c RZ (c RZ RZ)
abbrev pPQ:=d pPP pPP
abbrev pPR:=c c3 c3
abbrev R0:=g c3 (e pPR pPR)
abbrev pPS:=my 2 16 4
abbrev pPT:=my 2 8 2
abbrev R1:=b (e pPS pPS) (b (e pPT pPT) cB)
abbrev pPU:=o eF iZ
abbrev mM:=c (my 4 8 8) (mz 4 8 4)
abbrev pPV:=e R1 R1
abbrev pPW:=my 14 33 15
abbrev pPX:=c pPW pPW
abbrev R2:=my 13 16 7
abbrev pPY:=c R2 R2
abbrev pPZ:=c R2 (c pPY pPY)
abbrev pP0:=i pPZ pPZ
abbrev pP1:=e R0 R0
abbrev pP2:=mz 16 26 7
abbrev E4:=o c2 (i jE jE)
abbrev pP3:=i (c pP2 pP2) E4
abbrev pP4:=my 13 33 13
abbrev pP5:=c pP4 pP4
abbrev pP6:=my 13 33 18
abbrev R3:=i v8 v8
abbrev fB:=g aF cH
abbrev E5:=i fB fB
abbrev pP7:=n aX (n o9 iZ)
abbrev R4:=f f6 pP7
abbrev pP8:=my 9 13 4
abbrev pP9:=B 2 (c pP3 pP3) (p (c pP5 pP5) (B 2 (c pP6 pP6) (j (d (b R3 R3) (b E5 E5)) (i (v R4 R4) (c pP8 pP8)))))
abbrev pQA:=D 4 (c (k (g (A 6 (o f5 RY) (k D7 D7)) (b (c pPQ pPQ) R0)) (c (d (l R1 (j (b pPU mM) (v l5 l5))) (d pPV pPV)) (c pPX pPX))) (i (c pP0 pP0) (n e4 (i pP1 pP1)))) (B 2 pP9 pP9)
abbrev R5:=mz 34 52 16
abbrev pQB:=my 3 34 12
abbrev pQC:=d wN (c pQB pQB)
abbrev pQD:=my 6 34 12
abbrev pQE:=c pQD pQD
abbrev E6:=E 1 (my 2 17 11) mG
abbrev pQF:=my 8 17 6
abbrev pQG:=d (v E6 E6) (c pQF pQF)
abbrev pQH:=my 13 34 12
abbrev mN:=i cE cE
abbrev R6:=h mN Em
abbrev pQI:=my 7 34 12
abbrev E7:=my 13 17 8
abbrev R7:=c E7 E7
abbrev pQJ:=c E7 R7
abbrev pQK:=i pQJ pQJ
abbrev pQL:=b pQK pQK
abbrev pQM:=c pQL pQL
abbrev pQN:=c pQM pQM
abbrev pQO:=mz 17 52 8
abbrev R8:=c pQO pQO
abbrev jM:=b a8 aA
abbrev R9:=my 4 8 2
abbrev pQP:=v (d jM jM) (b (d pLX (c R9 R9)) Re)
abbrev pQQ:=F 1 pQP pQP
abbrev pQR:=B 4 (c R8 R8) (B 4 R8 (j pQQ pQQ))
abbrev pQS:=my 12 17 4
abbrev pQT:=b jE (c pQS pQS)
abbrev pQU:=my 6 17 4
abbrev pQV:=d mJ mJ
abbrev pQW:=f EQ EQ
abbrev xL:=n aK hB
abbrev Sa:=n aK xL
abbrev hQ:=q iY e0
abbrev qA:=d hQ hQ
abbrev xM:=i qA qA
abbrev Sb:=b xM xM
abbrev Sc:=g hA Sb
abbrev pQX:=my 2 4 1
abbrev fC:=O 0 eZ (e pQX pQX)
abbrev Sd:=i fC fC
abbrev pQY:=b Sd Sd
abbrev E8:=O 0 f4 pHH
abbrev pQZ:=b (i E8 pI) pW
abbrev pQ0:=f pQY pQZ
abbrev pQ1:=c E7 (c R7 R7)
abbrev pQ2:=i pQ1 pQ1
abbrev pQ3:=b pQ2 pQ2
abbrev pQ4:=d eC (d hK hK)
abbrev pQ5:=mz 34 50 15
abbrev pQ6:=my 10 34 15
abbrev pQ7:=b hK (c pQ6 pQ6)
abbrev pQ8:=c (mz 5 33 5) (my 5 33 33)
abbrev pQ9:=T 2 aI xJ
abbrev pRA:=j bF pQ9
abbrev pRB:=d eC wQ
abbrev Se:=d eC (d pRB pRB)
abbrev pRC:=my 30 34 15
abbrev E9:=F 5 (i (o Eo (o eC (i pQ4 pQ4))) (c pQ5 pQ5)) (d (y pQ7 (d (A 5 pQ8 (k pRA Qz)) pQ7)) (b Se (c pRC pRC)))
abbrev Fa:=my 5 8 5
abbrev mO:=O 0 wD wD
abbrev cQ:=b mO mO
abbrev pRD:=H 2 (c Fa (c Fa Fa)) (g lW (d cQ cQ))
abbrev pRE:=c (my 4 8 7) (g dL a6)
abbrev pRF:=g e3 (d aV aV)
abbrev hR:=mz 8 13 5
abbrev Fb:=h bL hI
abbrev Sf:=b bT aO
abbrev pRG:=b Fb Sf
abbrev eH:=b cD cD
abbrev xN:=mz 3 7 2
abbrev Sg:=c xN xN
abbrev jN:=e xN Sg
abbrev xO:=q eH jN
abbrev mP:=mz 3 5 2
abbrev Fc:=c mP mP
abbrev fD:=e mP Fc
abbrev Sh:=T 0 mO mO
abbrev mQ:=b fD Sh
abbrev pRH:=q xO mQ
abbrev xP:=f wH wH
abbrev xQ:=q cD cD
abbrev mR:=n dN xQ
abbrev pRI:=d mR mR
abbrev Fd:=A 8 (h (j pRD pRD) (b (H 3 pRE pRF) (c hR (c hR hR)))) (A 5 (g pRG (d pRH pRH)) (j (g Fb (d mQ mQ)) (g xP (b pRI pRI))))
abbrev pRJ:=my 3 105 85
abbrev Si:=my 3 105 20
abbrev Fe:=e Si (c Si Si)
abbrev pRK:=my 2 13 0
abbrev pRL:=e pRK pRK
abbrev mS:=b f9 pRL
abbrev pRM:=c (mz 4 26 1) (e mS mS)
abbrev Ff:=mz 4 10 1
abbrev pRN:=my 2 5 0
abbrev eI:=b cV (e pRN pRN)
abbrev Sj:=e eI eI
abbrev pRO:=c Ff Sj
abbrev aH:=mz 2 15 1
abbrev dS:=b d5 DO
abbrev cR:=g aH dS
abbrev mT:=my 3 15 10
abbrev Fg:=e cR (c mT mT)
abbrev qB:=mz 4 14 1
abbrev pRP:=my 2 7 0
abbrev hS:=b d5 (e pRP pRP)
abbrev Sk:=e hS hS
abbrev xR:=c qB Sk
abbrev pRQ:=b xR xR
abbrev pRR:=g Fe (g pRJ (b (b pRM pRM) (b (b pRO Fg) pRQ)))
abbrev Sl:=my 9 105 20
abbrev pRS:=B 60 E9 (C 15 (C 15 (C 15 Fd Fd) (d Fd (g pRJ pRR))) (C 15 (g Fe (g Fe (g Fe pRR))) (d Fd (c Sl (c Sl Sl)))))
abbrev Sm:=w E9 E9
abbrev pRT:=B 10 Sm Sm
abbrev r5H:=A 185 (F 52 (D 58 (A 62 (D 30 (D 15 (D 8 pNJ pNJ) (B 8 (m (p pNO pNO) (j (d (d (B 1 (ml 4 16 0 17 0 3) pL1) (e RF RF)) (b pNP pNP)) (i (v pNR pNR) (i (d pNS pNS) RG)))) (c (u pNW pNW) (d pNX pNX)))) (D 15 pOH pOH)) (D 36 (B 14 (F 6 pOM pOM) (B 8 (k (m pON (m pON (d (x pY (r pY pY)) (b (b EO EO) EP)))) (k (c xG (c xG (b (b RO RO) EP))) (c (v (r p1 p1) (f (b mJ mJ) (b (b EQ p2) ER))) (c pOP pOP)))) (F 4 pOT pOT))) (F 18 pO5 pO5))) (D 32 (D 13 pPJ pPJ) (D 16 pPO pPO))) (F 26 (O 13 pQA pQA) (B 13 (c (B 13 R5 (B 13 R5 (F 6 (u (d pQC pQE) (j pQG pQG)) (s (c pQH pQH) (d (h R6 R6) (c pQI pQI)))))) (d pQN pQN)) (w (u pQR pQR) (c (w R5 (F 2 (k pQT (k (b c3 (c pQU pQU)) (f (j pQV (i pQW Sa)) pMX))) (p pQT (p (b Sc EP) (v pQ0 pQ0))))) (d pQ3 pQ3)))))) (B 40 (B 75 (B 65 E9 pRS) (B 65 Sm pRS)) (B 20 pRT pRT))
abbrev pRU:=B 418 (B 294 pNE pNE) r5H
abbrev Sn:=mz 67 104 34
abbrev So:=c Sn Sn
abbrev pRV:=c Sn So
abbrev xS:=q l5 bF
abbrev pRW:=x (my 2 67 43) (f Ek xS)
abbrev pRX:=p pRW pRW
abbrev pRY:=my 14 67 24
abbrev pRZ:=d (u pRX pRX) (c pRY pRY)
abbrev pR0:=C 8 pRZ pRZ
abbrev pR1:=F 16 pR0 pR0
abbrev Sp:=my 6 67 33
abbrev pR2:=g pO9 (c Sp (c Sp Sp))
abbrev pR3:=D 7 (m pR2 pR2) (E 7 jK (D 7 jK (B 7 jK (B 7 jK pPG))))
abbrev pR4:=C 13 pR3 pR3
abbrev pR5:=C 26 pR4 pR4
abbrev Sq:=mz 6 33 3
abbrev Sr:=c Sq hH
abbrev pR6:=my 3 34 9
abbrev Fh:=h Sr (m Qr (d pJF (c pR6 pR6)))
abbrev Ss:=e Qm Qm
abbrev mU:=b eC Ss
abbrev pR7:=g (mr 2 67) mU
abbrev St:=r pR7 pR7
abbrev Su:=p St St
abbrev pR8:=u Fh Su
abbrev pR9:=C 7 (k Fh Fh) pR8
abbrev Sv:=d mU mU
abbrev hT:=d mU Sv
abbrev Sw:=d hT hT
abbrev Sx:=d Sw Sw
abbrev Sy:=d mU Sx
abbrev Fi:=h fZ DW
abbrev pSA:=g pHN (c vF R9)
abbrev pSB:=b pSA pSA
abbrev pSC:=mz 9 10 3
abbrev pSD:=c pSC pSC
abbrev pSE:=my 10 17 6
abbrev pSF:=c pSE pSE
abbrev pSG:=d wQ wQ
abbrev xT:=d eC pSG
abbrev Sz:=d lU lU
abbrev pSH:=my 8 12 2
abbrev Fj:=b cO e5
abbrev xU:=b c1 c1
abbrev mV:=e EY xU
abbrev pSI:=d mV mV
abbrev pSJ:=g dL RT
abbrev pSK:=i pSJ pSJ
abbrev pSL:=my 8 14 2
abbrev SA:=my 2 7 5
abbrev qC:=q pE hQ
abbrev pSM:=E 1 SA qC
abbrev xV:=b c6 c6
abbrev xW:=n aK xV
abbrev Fk:=o a7 xW
abbrev pSN:=v (f (d Sz Sz) (F 1 (c pSH pSH) (d Fj (b pSI pSI)))) (f (i pSK pSK) (F 1 (c pSL pSL) (d (b (E 1 SA pSM) vT) Fk)))
abbrev SB:=B 4 (c (k (d (k Fi Fi) (b (g (my 2 16 14) pSB) DP)) (d Fi (b (i pOD pSD) pSF))) xT) (B 2 pSN pSN)
abbrev SC:=mz 3 12 1
abbrev qD:=my 3 12 4
abbrev xX:=c SC qD
abbrev SD:=mz 2 14 1
abbrev dT:=my 2 14 7
abbrev mW:=e SD dT
abbrev dU:=z a5 aE
abbrev SE:=O 1 dU dU
abbrev SF:=G 2 dU SE
abbrev xY:=l bR SF
abbrev Fl:=e Qu pN
abbrev SG:=i Fl Fl
abbrev xZ:=my 3 7 6
abbrev gA:=o aE cP
abbrev pSO:=e xZ (c xZ gA)
abbrev SH:=mz 4 13 1
abbrev pSP:=c SH SH
abbrev pSQ:=c SH pSP
abbrev SI:=mz 2 26 1
abbrev Fm:=my 2 26 13
abbrev SJ:=e SI Fm
abbrev SK:=my 2 26 26
abbrev gB:=b a2 a2
abbrev eJ:=o aE gB
abbrev pSR:=g SK eJ
abbrev pSS:=e (e SJ mS) pSR
abbrev SM:=g dL mM
abbrev pST:=i (g g1 SM) RR
abbrev pSU:=g bM jI
abbrev qE:=g bM pSU
abbrev pSV:=g bM qE
abbrev x0:=g bM pSV
abbrev pSW:=e (B 1 pST pST) (c (mz 8 13 7) (c x0 x0))
abbrev SN:=d f9 EV
abbrev SO:=g bM SN
abbrev pSX:=g bM SO
abbrev SP:=c lS lS
abbrev SQ:=my 3 7 0
abbrev pSY:=e SQ (c SQ SQ)
abbrev SR:=W 0 SP pSY
abbrev x1:=v b7 b7
abbrev qF:=h b5 (G 2 aX x1)
abbrev SS:=l e8 qF
abbrev pSZ:=l e8 (l e8 SS)
abbrev qG:=n aK xC
abbrev gC:=n aK qG
abbrev SU:=mz 9 11 3
abbrev SV:=c SU SU
abbrev pS0:=S 3 (e hR (c hR (c hR (c hR (c hR (c hR pSX)))))) (c (F 3 (e SR SR) (m (mz 7 9 4) pSZ)) (n gC (c SU (c SV SV))))
abbrev SW:=B 26 (c pR9 (c Sy Sy)) (A 13 SB (F 6 (E 4 (c (l (b (g (my 2 12 10) xX) (e mW hS)) (b (o (e xY SG) (e pSO pSO)) (e pSQ pSQ))) (d pSS pSS)) (j pSW pSW)) (F 3 pS0 pS0)))
abbrev mX:=my 15 67 40
abbrev SX:=c mX mX
abbrev SY:=c mX SX
abbrev Fn:=d dS dS
abbrev Fo:=d Fn Fn
abbrev Fp:=i Fo Fo
abbrev SZ:=A 7 (c (mz 7 8 7) (my 7 8 8)) pLI
abbrev pS1:=p wV wV
abbrev pS2:=mz 8 34 4
abbrev pS3:=B 15 SY (B 15 mX (B 15 mX (B 15 mX (b (A 15 Fp (C 8 SZ (u pS1 pS1))) (d pLM (c pS2 pS2))))))
abbrev pS4:=A 147 (B 104 (B 64 pRV (B 32 pR1 pR1)) (F 52 pR5 pR5)) (F 69 (C 39 SW SW) (C 30 SW (D 15 (B 15 (c mX (c SX SX)) pS3) (B 15 (c SY SY) pS3))))
abbrev pS5:=B 315 pS4 pS4
abbrev Fq:=my 15 67 34
abbrev pS6:=c Fq (c Fq Fq)
abbrev pS7:=c pS6 pS6
abbrev pS8:=c Fq (c pS7 pS7)
abbrev pS9:=e pS8 pS8
abbrev S0:=d pS9 pS9
abbrev S1:=my 52 67 33
abbrev pTA:=my 6 33 7
abbrev Fr:=e v1 v1
abbrev Fs:=g v1 Fr
abbrev S2:=f aD wM
abbrev pTB:=b lV mA
abbrev pTC:=f Rt pTB
abbrev pTD:=C 7 (b (c pTA pTA) Fs) (u (j S2 QD) (D 2 pTC pTC))
abbrev pTE:=C 7 pTD pTD
abbrev pTF:=c S1 S1
abbrev S3:=c pTF pTF
abbrev S4:=mz 8 13 3
abbrev pTG:=c S4 (c S4 S4)
abbrev S5:=my 7 8 3
abbrev pTH:=i (g pMZ (e e5 e5)) (c S5 (c S5 S5))
abbrev pTI:=F 2 (i pTG pTG) (F 1 pTH pTH)
abbrev bN:=z a1 cD
abbrev qH:=mz 5 5 2
abbrev Ft:=o (c vH vH) aE
abbrev mY:=n c1 DY
abbrev dV:=c qH (z Ft mY)
abbrev x2:=z bN dV
abbrev mZ:=my 3 7 4
abbrev pTJ:=t mZ hI
abbrev S6:=mz 9 13 5
abbrev S7:=c S6 S6
abbrev pTK:=k (b (n (mz 3 8 2) DS) (o EK (o x2 DS))) (b (g (h c4 pTJ) (d xO xO)) (c S6 S7))
abbrev Fu:=c xT xT
abbrev pTL:=i Fu Fu
abbrev pTM:=c Fu Fu
abbrev pTN:=i pTM pTM
abbrev S8:=my 13 33 14
abbrev S9:=my 26 33 14
abbrev pTO:=m (c (c (s (j pTI pTI) (h pTK pTK)) pTL) pTN) (c (c (i (d (m (my 13 33 24) (k (g (my 2 33 24) (d jC jC)) (k jC pL2))) (c S8 (c S8 S8))) (c S9 (c S9 S9))) pTL) pTN)
abbrev Ta:=e w9 w9
abbrev pTP:=e Ta Ta
abbrev x3:=c c0 c0
abbrev Fv:=e c0 x3
abbrev x4:=O 0 SP SP
abbrev Fw:=b (T 0 x4 x4) cM
abbrev pTQ:=e Fw Fw
abbrev pTR:=b (b pTP Fv) (e pTQ pTQ)
abbrev pTS:=e pTR pTR
abbrev pTT:=my 6 17 11
abbrev qI:=b (c pTT pTT) c3
abbrev Fx:=e DB hA
abbrev x5:=mz 2 10 1
abbrev bZ:=e x5 cG
abbrev Tb:=T 1 Fx (q (e g1 dL) bZ)
abbrev pTU:=c (x Tb (r Tb Tb)) qI
abbrev m0:=l i2 bG
abbrev m1:=l bS m0
abbrev jO:=F 3 cE m1
abbrev Fy:=mz 6 17 3
abbrev m2:=c Fy Fy
abbrev Tc:=my 13 34 17
abbrev pTV:=c Tc Tc
abbrev pTW:=c pTV pTV
abbrev pTX:=c Tc (c pTW pTW)
abbrev Fz:=my 15 34 17
abbrev pTY:=c Fz (c Fz Fz)
abbrev pTZ:=c pTY pTY
abbrev pT0:=c Fz (c pTZ pTZ)
abbrev FA:=my 6 8 2
abbrev pT1:=i (c FA FA) E5
abbrev pT2:=my 5 26 7
abbrev Td:=c E4 E4
abbrev Te:=c Td Td
abbrev pT3:=O 0 (c (c (p (b pT1 pT1) (d (f xH xH) (c pT2 pT2))) Td) Te) (c Te Te)
abbrev pT4:=F 4 (e (c (C 9 pTS (E 6 (m qI pTU) (t (c (b (h eD jO) m2) qI) pTU))) (d pTX pTX)) (e pT0 pT0)) (O 2 pT3 pT3)
abbrev pT5:=B 13 Sy pR9
abbrev pT6:=C 7 (b pNZ Fs) (u Eh (D 2 QC QC))
abbrev Tf:=my 26 67 34
abbrev Tg:=my 6 67 27
abbrev pT7:=c Tg Tg
abbrev x6:=c (my 6 7 7) (mz 6 7 6)
abbrev Th:=n bS x6
abbrev m3:=c (my 6 8 8) (mz 6 8 6)
abbrev Ti:=v EG EG
abbrev pT8:=p EG Ti
abbrev Tj:=s pT7 (h (h (b Th Th) (h m3 (i m0 f5))) pT8)
abbrev Tk:=e mV mV
abbrev FB:=i Tk Tk
abbrev x7:=S 3 bT lT
abbrev Tl:=S 3 b8 x7
abbrev pT9:=S 3 aR Tl
abbrev hU:=e aA aA
abbrev eK:=g aA hU
abbrev x8:=e aR aR
abbrev qJ:=i x8 x8
abbrev FC:=F 3 Tk Tl
abbrev pUA:=h qJ FC
abbrev jP:=l aR SF
abbrev FD:=S 3 aR jP
abbrev pUB:=G 3 bR FD
abbrev jQ:=mz 6 9 5
abbrev gD:=c jQ jF
abbrev Tm:=c hT hT
abbrev FE:=g hT (e Tm Tm)
abbrev Tn:=e FE FE
abbrev To:=g (d mU (d Sv Sv)) Tn
abbrev pUC:=d Tn Tn
abbrev pUD:=w (F 29 (C 13 pT5 pT5) (C 15 (c (C 7 pT6 pT6) (c Tf (c Tf Tf))) (B 9 (d Tj pM6) (d (d (A 6 (h (b FB FB) (b pT9 eK)) (h pUA (b pUB gD))) (c Tg pT7)) pM7)))) (i (d (g (c (k St Fh) FE) To) (d To To)) (g FE (d pUC pUC)))
abbrev pUE:=e hT Tm
abbrev x9:=g hT (d pUE pUE)
abbrev pUF:=d mU Sw
abbrev Tp:=c x9 x9
abbrev pUG:=e pUF Tp
abbrev Tq:=g pUF (d pUG pUG)
abbrev pUH:=e Tp Tp
abbrev pUI:=g x9 (d pUH pUH)
abbrev pUJ:=my 30 34 21
abbrev yA:=b Se (c pUJ pUJ)
abbrev Tr:=my 6 8 5
abbrev pUK:=i bY bY
abbrev Ts:=c Tr pUK
abbrev Tt:=c Fy c3
abbrev pUL:=b (b Ts Ts) Tt
abbrev pUM:=my 3 34 11
abbrev Tu:=b RE cX
abbrev pUN:=f fX (b Tu c5)
abbrev pUO:=r pUN pUN
abbrev Tv:=p pUO pUO
abbrev pUP:=C 8 (u (h pUL (m Qv (d pJL (c pUM pUM)))) Tv) (u Tv Tv)
abbrev Tw:=B 15 yA pUP
abbrev yB:=B 15 (c yA yA) (B 15 yA (B 15 yA Tw))
abbrev Tx:=C 15 yB yB
abbrev FF:=B 30 Tw (B 15 pUP Tw)
abbrev pUQ:=B 120 (B 30 Tx Tx) (B 90 Tx (C 45 FF FF))
abbrev pUR:=O 180 pUQ pUQ
abbrev Ty:=B 15 yB yB
abbrev pUS:=my 26 34 14
abbrev FG:=b xT (c pUS pUS)
abbrev Tz:=i cN cN
abbrev TA:=i fU fU
abbrev qK:=c jJ p3
abbrev TB:=l bS f1
abbrev yC:=S 3 bS TB
abbrev TC:=F 3 qK yC
abbrev TD:=h Sr (m (my 6 34 14) (h (b Tz Tz) (h TA TC)))
abbrev pUT:=mr 4 8
abbrev pUU:=a 0 lX lX
abbrev FH:=o fC pUU
abbrev TE:=c pUT FH
abbrev pUV:=e c5 c5
abbrev yD:=e bK bK
abbrev pUW:=f (b (b TE EK) pUV) (b (b TE yD) pUV)
abbrev pUX:=c FG FG
abbrev pUY:=c (B 13 FG (B 13 FG (C 7 (k TD TD) (u TD (p pUW pUW))))) (c pUX pUX)
abbrev FI:=my 11 67 31
abbrev pUZ:=c FI (c FI FI)
abbrev pU0:=b (h aD D7) aJ
abbrev TF:=my 6 67 31
abbrev pU1:=g pU0 (c TF (c TF TF))
abbrev pU2:=D 7 hG (B 7 hG (B 7 hG (B 7 hG pLO)))
abbrev TG:=D 7 (m pU1 pU1) (E 7 hG pU2)
abbrev pU3:=D 13 (g pLN (c FI (c pUZ pUZ))) TG
abbrev yE:=my 3 67 36
abbrev pU4:=l yE (l yE (l yE (l yE (t yE pU0))))
abbrev pU5:=D 7 (m pU4 pU4) pU2
abbrev pU6:=D 92 (D 13 pUY pUY) (D 52 (D 20 pU3 pU3) (B 26 (C 13 pU5 pU5) (C 13 TG TG)))
abbrev pU7:=B 236 (F 120 (D 30 Ty Ty) (D 90 Ty (B 45 FF FF))) (F 118 pU6 pU6)
abbrev qL:=my 15 67 38
abbrev FJ:=c qL qL
abbrev pU8:=c qL FJ
abbrev yF:=i g3 g3
abbrev jR:=b yF yF
abbrev FK:=G 7 aF wU
abbrev TH:=n aF yF
abbrev pU9:=b FK TH
abbrev TI:=n aF jR
abbrev pVA:=B 15 qL (B 15 qL (C 8 (B 7 (my 7 67 38) (b (A 7 jR pU9) (b TI TI))) (B 8 (my 8 67 38) (u RX RX))))
abbrev pVB:=B 15 pU8 pVA
abbrev TJ:=B 15 (c qL (c FJ FJ)) pVB
abbrev pVC:=C 15 TJ TJ
abbrev pVD:=B 15 FJ pVA
abbrev pVE:=C 15 pVD pVD
abbrev qM:=my 7 67 35
abbrev FL:=h aG e3
abbrev TK:=t (my 3 67 35) (b (h aD FL) aJ)
abbrev pVF:=j aN (j aI xJ)
abbrev pVG:=B 4 (my 4 67 35) (b (D 2 pVF pVF) pLL)
abbrev pVH:=E 4 TK pVG
abbrev FM:=my 17 67 32
abbrev TL:=c FM FM
abbrev pVI:=c FM TL
abbrev pVJ:=my 14 67 27
abbrev pVK:=c pVJ pVJ
abbrev pVL:=d (B 6 Tj Tj) (c pVK pVK)
abbrev qN:=my 15 67 39
abbrev TM:=c qN qN
abbrev pVM:=c qN TM
abbrev m4:=o d5 yF
abbrev qO:=n aF m4
abbrev TN:=n aF qO
abbrev TO:=n aF TN
abbrev TP:=b m4 m4
abbrev pVN:=b TO TP
abbrev TQ:=B 7 (my 7 67 39) (A 7 pVN (b pU9 TI))
abbrev pVO:=f aN mG
abbrev pVP:=f pVO l6
abbrev pVQ:=D 2 pVP pVP
abbrev pVR:=B 15 pVM (B 15 qN (B 15 qN (C 8 TQ (B 8 (my 8 67 39) (u pVQ pVQ)))))
abbrev pVS:=my 26 34 18
abbrev qP:=b xT (c pVS pVS)
abbrev pVT:=T 1 aN mG
abbrev TR:=f pVT p1
abbrev pVU:=x (my 2 67 45) TR
abbrev pVV:=p pVU pVU
abbrev pVW:=u pVV pVV
abbrev pVX:=my 11 67 22
abbrev pVY:=c pVX pVX
abbrev pVZ:=B 20 (c qP qP) (u (B 8 pVW pVW) (g (B 4 (my 4 67 45) (D 2 TR TR)) (c pVY pVY)))
abbrev pV0:=my 6 33 10
abbrev TS:=f l0 pTB
abbrev pV1:=b l7 aA
abbrev pV2:=C 9 (b (c pV0 pV0) Fs) (y (p TS TS) (k TS (j (f aU pV1) QD)))
abbrev pV3:=C 9 pV2 pV2
abbrev TT:=b pZ aP
abbrev TU:=h (c (my 3 33 28) TT) pKK
abbrev TV:=my 12 67 35
abbrev pV4:=c TV (c TV TV)
abbrev pV5:=d TU pV4
abbrev FN:=my 7 67 32
abbrev TW:=c FN FN
abbrev m5:=my 9 67 35
abbrev TX:=c m5 (c m5 m5)
abbrev pV6:=f i7 (o hF cE)
abbrev pV7:=my 8 67 35
abbrev pV8:=c pV7 pV7
abbrev pV9:=E 7 FN (B 4 (d TU TX) (d (j (j pJ0 pJ5) (j QF (r pV6 pV6))) (c pV8 pV8)))
abbrev pWA:=d (l (my 3 67 32) TU) pV4
abbrev pWB:=F 41 (c (c (C 18 pV3 pV3) (c QO QP)) (c QQ QQ)) (C 26 yB (C 13 (B 7 (m pV5 pV5) (E 7 TW pV9)) (B 7 (m pWA pWA) (E 7 (c FN TW) pV9))))
abbrev pWC:=B 154 (F 143 (B 72 (C 30 pVC pVC) (B 60 QR (C 30 pVE pVE))) (C 73 (D 39 (B 24 (d (E 7 qM (E 7 qM (D 7 qM (B 7 qM (B 7 qM (B 7 qM pVH)))))) (c FM (c pVI pVI))) (B 12 pVL pVL)) (D 15 (B 15 (c (C 9 (b Es Fs) (y pM3 (k Ru Rs))) pVM) pVR) (B 15 (c qN (c TM TM)) pVR))) (D 40 (D 15 (B 15 (c QN pU8) pVB) TJ) (B 20 pVZ pVZ)))) (B 77 pWB pWB)
abbrev pWD:=D 429 pWC pWC
abbrev pWE:=my 30 34 22
abbrev qQ:=b Se (c pWE pWE)
abbrev TY:=c qQ qQ
abbrev pWF:=my 6 34 20
abbrev pWG:=mr 3 17
abbrev FO:=my 3 17 6
abbrev FP:=f fX (b (c pWG FO) c5)
abbrev pWH:=r FP FP
abbrev TZ:=p pWH pWH
abbrev T0:=C 8 (u (h pUL (m pWF pQC)) TZ) (u TZ TZ)
abbrev T1:=B 15 qQ T0
abbrev T2:=B 15 qQ T1
abbrev T3:=B 15 TY (B 15 qQ T2)
abbrev pWI:=B 15 T3 T3
abbrev yG:=b e6 bB
abbrev m6:=T 1 bD yG
abbrev jS:=T 0 a4 bW
abbrev T4:=b jS jS
abbrev T5:=e T4 T4
abbrev pWJ:=my 2 15 12
abbrev hV:=g bS a4
abbrev T6:=b hV pL
abbrev qR:=g pWJ T6
abbrev pWK:=b qR qR
abbrev pWL:=my 2 30 24
abbrev qS:=b pT aG
abbrev FQ:=b qS aS
abbrev T7:=k (d T5 T5) (d (l pWL FQ) (c (my 5 30 12) (mz 5 30 2)))
abbrev pWM:=B 15 T0 T1
abbrev T8:=B 30 T1 pWM
abbrev pWN:=my 6 17 6
abbrev pWO:=c pWN pWN
abbrev pWP:=f aN lV
abbrev FR:=b lV bF
abbrev T9:=f pWP FR
abbrev hW:=b dQ bC
abbrev pWQ:=k T9 (h QJ (b DW hW))
abbrev Ua:=my 15 67 32
abbrev pWR:=B 30 (B 9 qQ (d (B 9 (my 15 67 45) (C 9 (b Es (b c3 pWO)) (y (p T9 T9) pWQ))) (c Ua (c Ua Ua)))) pWM
abbrev pWS:=B 39 pWR pWR
abbrev pWT:=B 45 T8 T8
abbrev pWU:=A 255 (F 156 (D 72 pWI (B 45 (c (B 15 (A 6 (F 3 (d (d (f (r m6 m6) (b (o pQ qA) hM)) T5) (d pWK pWK)) T7) (F 3 T7 T7)) T0) (c TY TY)) T8)) (D 78 pWS pWS)) (F 135 (D 90 pWI pWT) (D 45 pWT (B 30 T3 (B 15 T2 T2))))
abbrev pWV:=B 513 pWU pWU
abbrev pWW:=my 4 17 5
abbrev pWX:=p QI QI
abbrev pWY:=my 14 16 3
abbrev pWZ:=my 14 34 13
abbrev pW0:=d (C 8 (b QU (b lM (c pWW pWW))) (u pWX pWX)) (b (b (c pWY pWY) (d c2 jE)) (c pWZ pWZ))
abbrev pW1:=C 8 pW0 pW0
abbrev pW2:=d qP qP
abbrev pW3:=i pW2 pW2
abbrev pW4:=my 3 34 10
abbrev Ub:=h Sr (m xG (d (f i9 eB) (c pW4 pW4)))
abbrev fE:=mr 3 5
abbrev cS:=my 3 5 2
abbrev m7:=c fE cS
abbrev pW5:=G 1 c1 m7
abbrev pW6:=b pW5 f3
abbrev pW7:=f fX (b pW6 c5)
abbrev pW8:=r pW7 pW7
abbrev Uc:=C 7 (k Ub Ub) (u Ub (p pW8 pW8))
abbrev pW9:=C 13 Uc Uc
abbrev pXA:=F 26 pW9 pW9
abbrev FS:=my 2 105 87
abbrev Ud:=o pQ b5
abbrev pXB:=mz 4 13 2
abbrev Ue:=c pXB pXB
abbrev m8:=q a4 bD
abbrev fF:=q m8 m8
abbrev Uf:=d fF fF
abbrev dW:=e bM bM
abbrev qT:=q vU bD
abbrev Ug:=f dW qT
abbrev pXC:=f fF Ug
abbrev Uh:=j (b (b (b Ud f8) Ue) Uf) (r pXC pXC)
abbrev pXD:=l FS (l FS (l FS Uh))
abbrev pXE:=l FS pXD
abbrev Ui:=g (mz 2 10 2) aA
abbrev jT:=g RP Ui
abbrev yH:=n aK jT
abbrev pXF:=n aK yH
abbrev Uj:=n aK pXF
abbrev jU:=mr 2 10
abbrev yI:=r jU jU
abbrev Uk:=my 4 10 5
abbrev qU:=n aK jB
abbrev pXG:=i qU qU
abbrev pXH:=j (d Uj Uj) (i (d yI (c Uk Uk)) pXG)
abbrev pXI:=e l9 aF
abbrev yJ:=q pXI bD
abbrev Ul:=f fF (f dW yJ)
abbrev pXJ:=r Ul Ul
abbrev pXK:=C 9 pXD (A 5 (j pXH pXH) (k pXJ (x Ul pXJ)))
abbrev pXL:=my 9 105 18
abbrev pXM:=C 18 (C 12 (k pXE pXE) pXK) (C 12 (d (k Uh Uh) (c pXL pXL)) pXK)
abbrev pXN:=my 24 34 12
abbrev pXO:=v FP FP
abbrev pXP:=b mG bF
abbrev pXQ:=h pR wN
abbrev pXR:=my 10 34 12
abbrev pXS:=my 18 34 12
abbrev pXT:=d (d pXQ (b hH pQE)) (b (d eC (d Q0 Q0)) (c pXS pXS))
abbrev FT:=F 6 (C 9 (b pSG (c pXN pXN)) (y (p pXO pXO) (d (k (f pVO pXP) pXQ) (b hK (c pXR pXR))))) (k pXT pXT)
abbrev yK:=B 15 FT FT
abbrev yL:=f bJ wP
abbrev hX:=b wH aA
abbrev qV:=f aU hX
abbrev pXU:=my 8 33 13
abbrev pXV:=d (k (f yL p1) (j qV pM2)) (b (c pXU pXU) (d Fr Fr))
abbrev pXW:=y pXV pXV
abbrev pXX:=C 10 pXW pXW
abbrev pXY:=F 20 pXX pXX
abbrev pXZ:=c So So
abbrev FU:=my 3 34 24
abbrev pX0:=h pLS (l FU (l FU (t FU (m FU pLT))))
abbrev pX1:=C 14 (k pX0 pX0) (C 7 TQ TQ)
abbrev pX2:=my 52 67 34
abbrev pX3:=c pX2 pX2
abbrev Um:=c pX3 pX3
abbrev FV:=my 5 67 38
abbrev pX4:=b v4 aA
abbrev pX5:=b FL hC
abbrev Un:=my 7 67 29
abbrev pX6:=c Un Un
abbrev Uo:=my 13 67 29
abbrev pX7:=c Uo Uo
abbrev pX8:=e QY QY
abbrev Up:=my 13 34 15
abbrev pX9:=c Up Up
abbrev pYA:=c Up (c pX9 pX9)
abbrev pYB:=d pYA pYA
abbrev jV:=my 27 67 35
abbrev Uq:=c jV jV
abbrev fG:=mz 2 27 1
abbrev Ur:=e dT dT
abbrev qW:=b f9 Ur
abbrev m9:=g fG qW
abbrev yM:=my 3 27 9
abbrev yN:=e yM (c yM yM)
abbrev Us:=e m9 yN
abbrev yO:=d Us Us
abbrev pYC:=d Us yO
abbrev nA:=mz 3 27 2
abbrev FW:=e yN yN
abbrev pYD:=g nA FW
abbrev Ut:=g yN FW
abbrev yP:=g m9 Ut
abbrev pYE:=d pYD yO
abbrev yQ:=h v4 fW
abbrev Uu:=b yQ aO
abbrev pYF:=B 7 (my 7 17 15) SZ
abbrev pYG:=B 27 jV (A 27 (i pYC (d pYD yP)) (F 27 pYE (F 14 (B 13 (my 13 17 15) (C 7 (k Uu Uu) SZ)) (C 7 pYF pYF))))
abbrev pYH:=A 72 (c (B 80 pRV (B 40 pXY pXY)) (c pXZ pXZ)) (F 32 (c (c (C 20 pX1 pX1) Um) (c Um Um)) (C 27 (c (d (d (D 5 (c FV FV) (w FV (w FV (l RW (h (b pX4 bI) pX5))))) (c Un (c pX6 pX6))) (c Uo (c pX7 pX7))) (b (g hK (d pX8 pX8)) (c pYB pYB))) (B 27 (c jV (c Uq Uq)) (B 27 (c jV Uq) (B 27 jV (B 27 jV (B 27 jV pYG)))))))
abbrev pYI:=d (j Q4 pI4) TW
abbrev pYJ:=d (B 2 pYI pYI) (c TL TL)
abbrev Uv:=e hV hV
abbrev FX:=i Uv Uv
abbrev pYK:=c vR (b FX FX)
abbrev b0:=c (mz 3 12 3) (my 3 12 12)
abbrev Uw:=g i4 b0
abbrev pYL:=c Uw Uw
abbrev FY:=my 3 4 3
abbrev FZ:=c FY cJ
abbrev F0:=e FY FZ
abbrev F1:=e v2 v2
abbrev pYM:=O 0 F0 F1
abbrev qX:=b g9 a4
abbrev pYN:=d qX qX
abbrev F2:=G 3 a0 e2
abbrev F3:=h b8 F2
abbrev pYO:=mz 3 12 2
abbrev pYP:=h (d pYK pYK) (F 3 (e pYL pYL) (l (b pYM pYM) (t pYN (e F3 (c pYO pYO)))))
abbrev qY:=c jJ jJ
abbrev pYQ:=i bG qY
abbrev eL:=mz 6 9 3
abbrev nB:=c eL eL
abbrev F4:=c RM RM
abbrev pYR:=my 6 17 9
abbrev Ux:=c pYR pYR
abbrev pYS:=c Ux Ux
abbrev pYT:=e (m xG (m xG (b (b pYQ nB) F4))) (b pYS pYS)
abbrev F5:=e pV (c pV pV)
abbrev F6:=my 5 17 10
abbrev pYU:=c lK g5
abbrev pYV:=W 0 dN eH
abbrev pYW:=f (g pLW (e fX F5)) (b (g Tu (c F6 (c F6 F6))) (o pYU (z pYV pYU)))
abbrev pYX:=D 2 (d Rs (b QU Fr)) (B 1 pYW pYW)
abbrev pYY:=B 22 (B 4 pYJ pYJ) (C 10 (A 6 (m pYP pYP) (t pYT pYT)) (D 5 pYX pYX))
abbrev pYZ:=C 30 pYY pYY
abbrev pY0:=o g0 a1
abbrev qZ:=c w6 b5
abbrev F7:=b qZ qZ
abbrev pY1:=b (e pY0 Fc) F7
abbrev q0:=d g9 g9
abbrev gE:=c fT q0
abbrev q1:=mr 3 4
abbrev yR:=mz 3 6 2
abbrev F8:=c yR yR
abbrev F9:=e F8 dQ
abbrev pY2:=n q1 F9
abbrev pY3:=f gE pY2
abbrev Ga:=g hD PR
abbrev q2:=O 0 Ga Ga
abbrev pY4:=e vT vT
abbrev pY5:=q (O 0 q2 q2) pY4
abbrev pY6:=my 5 8 3
abbrev Uy:=c pY6 pY6
abbrev pY7:=o Uy pQV
abbrev pY8:=c pY7 pY7
abbrev pY9:=e vY vY
abbrev pZA:=c dP dP
abbrev pZB:=Z 4 0 0 (U (V (c b5 b5))) pZA
abbrev pZC:=i (z (n g8 pY9) RB) (e pZB pZB)
abbrev pZD:=B 1 pZC pZC
abbrev pZE:=mz 17 26 9
abbrev Uz:=c pZE pZE
abbrev pZF:=my 6 13 4
abbrev pZG:=my 3 13 4
abbrev yS:=i cW cW
abbrev UA:=F 3 bL f1
abbrev pZH:=h yS UA
abbrev pZI:=k (c pZG pZG) pZH
abbrev pZJ:=F 3 (d w1 (c pZF pZF)) pZI
abbrev pZK:=B 6 (E 4 (e (e (m (my 4 26 21) (f pY1 pY3)) (b pY5 pY5)) (b pY8 pY8)) (j pZD pZD)) (B 6 (c Uz Uz) (B 6 Uz (F 3 pZJ pZJ)))
abbrev pZL:=A 26 (B 13 SB SB) (F 13 pZK pZK)
abbrev pZM:=C 52 pZL pZL
abbrev UB:=B 30 yK yK
abbrev pZN:=e hH QX
abbrev pZO:=d pZN pZN
abbrev Gb:=c RI RJ
abbrev pZP:=i Gb Gb
abbrev pZQ:=c pZP pZP
abbrev pZR:=my 11 67 30
abbrev yT:=my 13 67 35
abbrev Gc:=c yT yT
abbrev pZS:=c (d (j Q4 pRA) (c pZR pZR)) (c Gc Gc)
abbrev pZT:=c yT Gc
abbrev pZU:=c yT (c pZT pZT)
abbrev pZV:=u (B 13 (b (g hH (d pZO pZO)) (i pZQ pZQ)) (B 13 qP (B 13 qP Uc))) (g (B 2 pZS pZS) (e pZU pZU))
abbrev pZW:=my 2 105 21
abbrev Gd:=T 1 a4 vU
abbrev Ge:=q Gd dW
abbrev Gf:=b Ge fF
abbrev Gg:=b cP aG
abbrev dX:=n a0 dQ
abbrev UC:=b F2 dX
abbrev pZX:=h Gg UC
abbrev Gh:=b aR bL
abbrev a3:=c (mz 3 15 3) (my 3 15 15)
abbrev pZY:=b Gh a3
abbrev pZZ:=b eJ pZY
abbrev UD:=h (x Gf (r Gf Gf)) (d (h pMS pZX) pZZ)
abbrev UE:=f Gf (f fF (T 1 dW yJ))
abbrev pZ0:=D 2 UE UE
abbrev pZ1:=my 17 105 21
abbrev pZ2:=my 3 105 21
abbrev pZ3:=C 12 (g UE (c pZ2 pZ2)) (s UD UD)
abbrev UF:=mz 67 105 34
abbrev UG:=c UF UF
abbrev pZ4:=c UG UG
abbrev pZ5:=my 52 67 27
abbrev pZ6:=c pZ5 pZ5
abbrev pZ7:=c pZ6 pZ6
abbrev pZ8:=my 26 67 27
abbrev pZ9:=c pZ8 pZ8
abbrev p0A:=c pZ9 pZ9
abbrev Gi:=my 2 67 40
abbrev p0B:=x Gi (x Gi (x Gi (x Gi Rz)))
abbrev p0C:=j p9 wV
abbrev p0D:=o g4 pF
abbrev p0E:=C 14 (p p0B p0B) (A 7 (d (u Rf (p p0C p0C)) (b p0D (c (mz 7 18 7) (my 7 18 18)))) (u pT8 (p Ti Ti)))
abbrev p0F:=B 18 p0E p0E
abbrev p0G:=p E0 E0
abbrev jW:=E 4 fA p0G
abbrev UH:=my 2 18 18
abbrev UI:=g (mz 2 18 2) aC
abbrev c7:=g UH UI
abbrev UJ:=b c7 c7
abbrev p0H:=c m5 (c TX TX)
abbrev UK:=e p0H p0H
abbrev UM:=d UK UK
abbrev p0I:=B 9 (F 72 (c pZ7 pZ7) (C 72 (c p0A p0A) (B 36 p0F p0F))) (i (d (g (B 9 m5 (B 9 m5 (B 9 m5 (y pVG (w (my 5 67 35) (b (b (H 5 bQ (H 5 cV (H 5 cV jW))) c7) UJ)))))) UK) UM) (d UM UM))
abbrev hY:=b dQ dQ
abbrev p0J:=b hY aB
abbrev UN:=h (b p0J p0J) (h eJ pZX)
abbrev UO:=b g9 bD
abbrev UP:=b bB wY
abbrev q3:=e fG fG
abbrev p0K:=b (b (q m8 dW) (b UO UO)) (b (b UP UP) q3)
abbrev Gj:=b (b eJ eJ) pZZ
abbrev p0L:=my 2 26 0
abbrev p0M:=my 2 53 4
abbrev p0N:=b (b mS (e p0L p0L)) (e p0M p0M)
abbrev p0O:=e p0N p0K
abbrev UQ:=k (d UN (g p0N Gj)) (d UN (d Gj Gj))
abbrev p0P:=mz 67 105 35
abbrev UR:=c p0P p0P
abbrev p0Q:=c (C 12 (s (d (d UN (g p0K Gj)) (d p0O p0O)) UQ) (s UQ UQ)) UR
abbrev p0R:=C 7 (t TK TK) pVH
abbrev p0S:=B 13 Gc p0R
abbrev p0T:=C 13 p0S p0S
abbrev p0U:=B 13 yT p0R
abbrev p0V:=B 105 (B 21 p0Q p0Q) (B 105 (c UR UR) (F 53 (C 26 p0T p0T) (B 53 (my 53 67 35) (C 27 (C 13 p0U p0U) pYG))))
lemma swI:Aug 67 417 481 13955 0 0 0:=F 6992 (F 3487 (C 1738 pL8 pL8) (F 1475 (D 1006 pRU pRU) (D 215 (B 630 pS5 pS5) (A 135 (O 52 (D 28 (c S0 S0) (B 28 S0 (c (c (B 28 S1 (C 14 pTE pTE)) S3) (c S3 S3)))) (O 26 (O 13 pTO pTO) (D 13 pT4 pT4))) (B 15 (B 60 pUD pUD) (i (e (c (c (C 8 pR8 (u Su Su)) (g hT (d x9 x9))) Tq) (c Tq Tq)) (c (d hT (d Sx Sx)) (c pUI pUI)))))))) (F 3724 (F 1716 (D 832 (A 360 pUR pUR) (A 416 pU7 pU7)) (F 858 pWD pWD)) (F 1672 (D 1026 pWV pWV) (D 684 (B 589 (B 152 (A 111 (B 104 (c (F 16 pW1 pW1) (c pW3 pW3)) (B 52 pXA pXA)) (B 45 (B 30 pXM yK) (B 30 FT yK))) pYH) (A 261 (B 208 (F 60 pYZ pYZ) (F 104 pZM pZM)) (B 120 (B 60 (B 30 (B 15 pXM FT) yK) UB) (B 60 UB UB)))) (B 456 (B 152 (A 42 (F 17 pZV pZV) (c (c (C 28 (d (C 8 (E 6 (e pZW pZW) UD) (u pZ0 pZ0)) (c pZ1 pZ1)) (C 14 pZ3 pZ3)) (c UF UG)) (c pZ4 pZ4))) pYH) (A 294 (B 81 p0I p0I) (B 147 p0V p0V))))))
abbrev US:=b b8 b8
abbrev jX:=b gA aA
abbrev p0W:=b hX jX
abbrev jY:=b dU fY
abbrev q4:=f jY jY
abbrev yU:=j p0W (j hC q4)
abbrev p0X:=t yU yU
abbrev p0Y:=E 12 yU (s p0X p0X)
abbrev UT:=my 10 69 24
abbrev p0Z:=my 2 9 3
abbrev nC:=b cB (e p0Z p0Z)
abbrev UU:=f P4 (c pQZ (d nC nC))
abbrev p00:=v UU UU
abbrev q5:=e bZ eI
abbrev UV:=g bZ (g bZ q5)
abbrev UW:=o f0 wO
abbrev p01:=d e9 e9
abbrev yV:=i cB p01
abbrev nD:=b dP dP
abbrev p02:=d nD nD
abbrev Gk:=c (my 4 10 10) (mz 4 10 4)
abbrev bA:=e x5 x5
abbrev c8:=q bB bB
abbrev UX:=Y 5 0 0 c8 (U bZ)
abbrev p03:=d c8 UX
abbrev UY:=d c8 p03
abbrev jZ:=my 2 18 9
abbrev yW:=g jZ hN
abbrev UZ:=b jF jF
abbrev p04:=my 10 34 16
abbrev nE:=g cG bA
abbrev U0:=e nE nE
abbrev U1:=d U0 U0
abbrev p05:=c pL3 jD
abbrev q6:=my 5 9 6
abbrev U2:=c q6 q6
abbrev Gl:=c q6 U2
abbrev p06:=i p05 Gl
abbrev Gm:=my 9 10 5
abbrev Gn:=c Gm mC
abbrev p07:=my 10 18 12
abbrev j0:=q pJE aM
abbrev U3:=my 5 35 15
abbrev p08:=w (b (i U1 p06) (i Gn Gn)) (w (b e4 (c p07 p07)) (d (w (my 5 35 26) (k (f lV j0) (j eB q4))) (c U3 (c U3 U3))))
abbrev Go:=b (g aX v2) iZ
abbrev p09:=my 7 17 6
abbrev p1A:=d (f mM Go) (c p09 p09)
abbrev U4:=my 11 17 9
abbrev U5:=c U4 U4
abbrev p1B:=c U5 U5
abbrev p1C:=c p1B p1B
abbrev Gp:=b jX jX
abbrev p1D:=l (my 3 34 22) (e (f (b lW bV) hX) Gp)
abbrev Gq:=e FO (c FO FO)
abbrev p1E:=e Gq Gq
abbrev Gr:=c U4 U5
abbrev p1F:=c Gr Gr
abbrev p1G:=G 3 bT x7
abbrev U6:=G 3 bT p1G
abbrev U7:=e aO aO
abbrev U8:=my 7 35 15
abbrev gF:=e bK cM
abbrev q7:=b x2 gF
abbrev yX:=e cM cM
abbrev U9:=g jG yX
abbrev p1H:=my 2 9 0
abbrev p1I:=e p1H p1H
abbrev c9:=b cB p1I
abbrev yY:=e c9 c9
abbrev Gs:=g c9 yY
abbrev p1J:=b pK5 Gs
abbrev p1K:=d p1J p1J
abbrev hZ:=mz 2 35 1
abbrev Gt:=e jZ jZ
abbrev j1:=b c2 Gt
abbrev Gu:=d j1 j1
abbrev dY:=d j1 Gu
abbrev p1L:=g hZ dY
abbrev Va:=my 7 35 20
abbrev p1M:=c Va Va
abbrev Gv:=my 14 35 15
abbrev p1N:=c Gv (c Gv Gv)
abbrev q8:=q cY bB
abbrev q9:=T 0 aI q8
abbrev j2:=q Ep aM
abbrev nF:=f q9 j2
abbrev yZ:=f xS nF
abbrev p1O:=my 7 69 24
abbrev Vb:=my 6 8 3
abbrev Gw:=z aL xB
abbrev p1P:=e hE hE
abbrev p1Q:=d p1P p1P
abbrev rA:=z bK U9
abbrev Vc:=g cC D4
abbrev p1R:=b Vc Vc
abbrev p1S:=c p1R p1R
abbrev b9:=e vW vW
abbrev Gx:=b d7 b9
abbrev Vd:=f Ep Ep
abbrev p1T:=d (j Gx Vd) (c U8 U8)
abbrev Gy:=my 7 35 18
abbrev p1U:=my 2 17 6
abbrev Gz:=mz 5 35 3
abbrev p1V:=my 5 35 21
abbrev p1W:=c Gy (c Gy Gy)
abbrev GA:=A 4 (e (b (m (my 9 17 10) (i (i yQ (c Vb Vb)) Gw)) (i p1Q rA)) (c p1S p1S)) (e (B 2 p1T p1T) (e (c Gy (g (b (e p1U p1U) c9) (c Gz p1V))) (c p1W p1W)))
abbrev p1X:=D 7 (d (p yZ yZ) (c p1O p1O)) GA
abbrev p1Y:=D 11 p1X p1X
abbrev p1Z:=my 4 69 24
abbrev p10:=b jM aP
abbrev p11:=v nF nF
abbrev Ve:=p nF p11
abbrev p12:=my 12 69 24
abbrev p13:=d (s (c p1Z p1Z) (h (d wN p10) Ve)) (c p12 p12)
abbrev p14:=mz 17 22 6
abbrev p15:=i (o c2 (i e4 e4)) (c p14 p14)
abbrev p16:=i p15 p15
abbrev GB:=my 5 34 21
abbrev rB:=e fA aK
abbrev GC:=i dP dP
abbrev Vf:=b (b GC GC) c7
abbrev p17:=c GB (c GB GB)
abbrev Vg:=my 11 34 13
abbrev p18:=c Vg Vg
abbrev Vh:=c Vg (c p18 p18)
abbrev rC:=m fT f1
abbrev GD:=H 3 lR rC
abbrev rD:=n a0 aG
abbrev GF:=e rD rD
abbrev p19:=b GD GF
abbrev nG:=c dY dY
abbrev p2A:=d nG nG
abbrev p2B:=d Gu Gu
abbrev Vi:=d j1 p2B
abbrev p2C:=d Vi Vi
abbrev p2D:=d j1 p2C
abbrev Vj:=my 5 35 17
abbrev p2E:=c Vj Vj
abbrev p2F:=c p2E p2E
abbrev dA:=mz 2 19 1
abbrev Vk:=e cG cG
abbrev gG:=b cB Vk
abbrev GG:=d gG gG
abbrev y0:=g dA GG
abbrev p2G:=d (e Vj p2F) (e (b (g PS pQY) y0) p2F)
abbrev p2H:=d p2G p2G
abbrev p2I:=B 10 (s p13 p13) (F 5 (w (c p16 p16) (i (d (d (D 5 GB (c pKT Vf)) (e p17 p17)) Vh) (d Vh Vh))) (c (i (d (d (w (my 4 35 30) (h (r hX hX) p19)) nG) p2A) (c p2D p2D)) (i p2H p2H)))
abbrev Vl:=A 44 (F 44 (C 10 (B 20 (d p0Y (c UT (c UT UT))) (A 10 (w (k p00 (p UU p00)) (c (F 2 (k (b UV UV) (b (i UW mB) yV)) (F 2 pSF (F 2 p02 (p Gk (p bA (x cG yI)))))) (d (b (i UY UY) (d yW UZ)) (c p04 p04)))) (y p08 p08))) (A 5 (l (c (B 2 (my 11 34 18) (f p1A p1A)) (b p1C p1C)) (e (c (d p1D (b p1E p1E)) (b Gr Gr)) (b p1F p1F))) (c (d (d (w (my 4 35 25) (h (r eB eB) (b U6 U7))) (c U8 (b (g c5 q7) (b U9 U9)))) (c p1K p1K)) (d (e (c p1L p1L) (c Va (c p1M p1M))) (c Gv (c p1N p1N)))))) (C 22 p1Y p1Y)) (F 22 p2I p2I)
abbrev p2J:=my 6 8 1
abbrev p2K:=i (i wA (c p2J p2J)) Gw
abbrev p2L:=my 8 18 3
abbrev gH:=n a5 bT
abbrev y1:=b gH cP
abbrev GH:=f aG y1
abbrev rE:=d bV bV
abbrev p2M:=d D4 D4
abbrev p2N:=mz 17 18 7
abbrev Vm:=i (i c2 p2M) (c p2N p2N)
abbrev p2O:=c Vm Vm
abbrev rF:=b bU bE
abbrev h0:=b e3 hE
abbrev p2P:=h rF h0
abbrev dZ:=b bV bV
abbrev p2Q:=my 6 17 7
abbrev p2R:=my 12 35 20
abbrev p2S:=c p2R p2R
abbrev Vn:=my 12 35 15
abbrev p2T:=c Vn (c Vn Vn)
abbrev p2U:=c p2T p2T
abbrev p2V:=d Fw Fw
abbrev p2W:=d (l (c qI qI) (l qI (c (m pWF (x l6 (r l6 l6))) (b p2V p2V)))) pTS
abbrev GI:=f mA j0
abbrev p2X:=my 6 35 8
abbrev p2Y:=my 12 18 8
abbrev Vo:=b jE (c p2Y p2Y)
abbrev p2Z:=c Vo Vo
abbrev p20:=e (c (d (x GI (r GI GI)) (c p2X p2X)) Vo) (c p2Z p2Z)
abbrev p21:=A 6 (m p2W p2W) (t p20 p20)
abbrev Vp:=my 9 69 24
abbrev p22:=c Vp (c Vp Vp)
abbrev p23:=t (my 3 69 45) yU
abbrev p24:=k p23 p23
abbrev p25:=s p24 p24
abbrev p26:=my 4 34 11
abbrev Vq:=my 3 18 12
abbrev GJ:=mz 3 18 2
abbrev p27:=my 4 18 6
abbrev p28:=b lM (c p27 p27)
abbrev p29:=z cC p2M
abbrev p3A:=mz 17 17 9
abbrev p3B:=c p3A p3A
abbrev p3C:=c p3B p3B
abbrev GK:=my 6 8 4
abbrev p3D:=mz 3 4 1
abbrev p3E:=c p3D p3D
abbrev Vr:=d Ey (o p3E bQ)
abbrev rG:=e jA (c jA jA)
abbrev y2:=Y 12 0 0 DZ (U rG)
abbrev p3F:=e dY nG
abbrev GM:=d p3F p3F
abbrev GN:=F 39 (C 12 (h (c (c (F 1 (F 1 p2K p2K) (v (c p2L p2L) (d GH (b rE rE)))) Vm) (c p2O p2O)) (e (c (d (d p2P (b aP dZ)) (b (c p2Q p2Q) Gs)) (c p2S p2S)) (e p2U p2U))) p21) (C 12 (m (C 24 (c p22 p22) (B 12 p25 p25)) (E 1 (f (c (d p1 (c p26 p26)) pK6) (e (E 1 (my 2 35 23) (b E6 (c Vq GJ))) (e p28 p28))) (f (c (i p29 p29) (i p3C p3C)) (g (b (b (B 1 GK Vr) y2) (b y2 y2)) (g dY GM))))) p21)
abbrev GO:=my 3 5 4
abbrev y3:=c GO cK
abbrev p3G:=e GO y3
abbrev y4:=b vY vY
abbrev rH:=o aE bL
abbrev p3H:=n p3G (e y4 (e rH rH))
abbrev p3I:=my 6 6 0
abbrev p3J:=c p3I p3I
abbrev rI:=mz 9 9 3
abbrev y5:=c rI rI
abbrev Vs:=c rI y5
abbrev p3K:=n bK Vs
abbrev h1:=my 7 17 10
abbrev y6:=g aF g3
abbrev p3L:=e (F 3 (e p3H p3H) (c (d (b cZ bU) (o bX p3J)) p3K)) (g h1 (g h1 (g h1 (e h1 (c h1 (c h1 (c h1 (c h1 (c h1 (o g3 TO))))))))))
abbrev rJ:=q wG aM
abbrev p3M:=f mI rJ
abbrev p3N:=my 3 35 7
abbrev Vt:=l i2 m0
abbrev rK:=F 3 cE Vt
abbrev p3O:=h eD rK
abbrev p3P:=r j2 j2
abbrev p3Q:=x j2 p3P
abbrev p3R:=g hZ Vi
abbrev y7:=mz 6 35 3
abbrev GP:=e nG nG
abbrev p3S:=A 7 (h p3L p3L) (e (c (s (g p3M (c p3N p3N)) (h p3O p3Q)) (c p3R p3R)) (g y7 (g dY GP)))
abbrev p3T:=D 13 p3S p3S
abbrev p3U:=C 26 p3T p3T
abbrev p3V:=my 2 87 75
abbrev GQ:=q bB a4
abbrev y8:=q GQ GQ
abbrev Vu:=b bB g9
abbrev Vv:=b Vu Vu
abbrev a9:=mz 2 11 1
abbrev bO:=e a9 a9
abbrev GR:=b Vv (b GQ bO)
abbrev p3W:=b (b (b xK dW) y8) GR
abbrev nH:=b xU xU
abbrev rL:=b bW nH
abbrev p3X:=e rL rL
abbrev h2:=n aX EE
abbrev p3Y:=mz 4 11 2
abbrev GS:=c p3Y p3Y
abbrev j3:=q pE cY
abbrev GU:=T 1 bB j3
abbrev Vw:=q GU bO
abbrev p3Z:=b Vw Vv
abbrev p30:=j (f p3X (b (b h2 mK) GS)) (r p3Z p3Z)
abbrev p31:=my 3 87 12
abbrev Vx:=k (c p31 p31) (l p3W p30)
abbrev Vy:=k (k (e p3V p3W) (l p3V p30)) Vx
abbrev Vz:=C 12 (s Vy Vy) (s Vy (k Vx Vx))
abbrev y9:=my 3 87 75
abbrev p32:=mz 6 43 2
abbrev p33:=mz 6 22 2
abbrev p34:=mz 6 11 2
abbrev VA:=my 5 6 2
abbrev rM:=my 3 6 4
abbrev nI:=c (my 3 9 8) hE
abbrev j4:=b c4 c4
abbrev cT:=o aE bI
abbrev VB:=e (my 3 22 11) cT
abbrev p35:=e y9 (b (b (b nI j4) VB) (b VB VB))
abbrev zA:=z aX EC
abbrev d0:=q pE e0
abbrev VC:=q d0 a4
abbrev zB:=q VC bO
abbrev p36:=b zB y8
abbrev p37:=m (mz 5 87 3) (l (my 2 87 69) (j (f p3X (b (b zA lQ) GS)) (r p36 p36)))
abbrev zC:=c (mz 3 21 3) (my 3 21 21)
abbrev p38:=n a5 aA
abbrev p39:=b p38 bC
abbrev GV:=b cO dX
abbrev VD:=b GV bC
abbrev VE:=j (f zC p39) (f VD VD)
abbrev j5:=c (mz 3 22 3) (my 3 22 22)
abbrev gI:=b bT a8
abbrev p4A:=b gI gI
abbrev p4B:=b (b (b aO hY) j5) (b p4A p4A)
abbrev p4C:=c y9 y9
abbrev VF:=my 6 87 12
abbrev eM:=W 0 dN cD
abbrev GW:=q eM eH
abbrev rN:=mz 3 11 2
abbrev GX:=e rN (c rN rN)
abbrev eN:=g cS bN
abbrev p4D:=g e2 eH
abbrev zD:=G 3 cS p4D
abbrev GY:=mz 5 11 3
abbrev VG:=c GY (c GY GY)
abbrev p4E:=h b8 bG
abbrev zE:=o aE aO
abbrev p4F:=q fD eH
abbrev p4G:=b p4F p4F
abbrev GZ:=g fE bN
abbrev VH:=mz 5 7 3
abbrev nJ:=c VH (c VH VH)
abbrev p4H:=o GZ nJ
abbrev p4I:=my 2 12 2
abbrev p4J:=e p4I p4I
abbrev nK:=b hE a2
abbrev p4K:=g rL nK
abbrev p4L:=c (mz 9 21 5) (g rL (g (b g2 p4J) p4K))
abbrev G0:=H 3 lR x7
abbrev p4M:=e cK cK
abbrev VI:=n GO (i p4M p4M)
abbrev p4N:=g pK VI
abbrev VJ:=mz 9 11 4
abbrev VK:=c VJ VJ
abbrev p4O:=c VJ VK
abbrev G1:=d cL cL
abbrev G2:=g bR (c fT G1)
abbrev G3:=S 3 bR jP
abbrev rO:=mz 4 9 3
abbrev p4P:=i (g eG (c rO e9)) yX
abbrev p4Q:=d (l p4G (b (H 3 G2 G3) (c E3 RY))) (b p4P p4P)
abbrev p4R:=C 18 (C 12 (k (l y9 (l y9 (m (my 6 87 31) (h (c p32 p32) (h (c p33 p33) (h (c p34 p34) (F 3 (c VA VA) (d e2 (c rM yR))))))))) (k p35 p37)) (k (s (e VE p4B) (t VE VE)) (k (e p4C p4C) p37))) (C 9 (C 9 (g p4B (c VF (c VF VF))) (C 9 p35 (A 5 (h (e (b y1 bC) (q GW GX)) (b (H 3 eN zD) VG)) (j (g (b p4E zE) p4G) (f p4H p4H))))) (A 6 (h (d p4L p4L) (i (d (l (my 3 18 10) (b G0 hU)) (b p4N p4N)) (i p4O p4O))) (h p4Q p4Q)))
abbrev VL:=D 2 yZ yZ
abbrev p4S:=my 6 69 24
abbrev p4T:=d yZ (c p4S p4S)
abbrev p4U:=B 2 p4T p4T
abbrev p4V:=D 7 (D 8 (B 8 (my 8 69 45) (u VL VL)) (D 4 p4U p4U)) GA
abbrev p4W:=D 23 p4V p4V
abbrev p4X:=C 46 p4W p4W
abbrev p4Y:=B 24 Vz Vz
abbrev p4Z:=C 7 GA GA
abbrev VM:=u yU VL
abbrev eO:=my 7 69 45
abbrev VN:=D 7 eO (B 7 eO (B 7 eO (B 7 eO (B 7 eO (B 7 eO VM)))))
abbrev p40:=B 14 (B 14 (my 14 69 45) (C 7 VM VM)) (D 7 VN VN)
abbrev p41:=D 28 p40 p40
abbrev p42:=B 112 (C 14 p4Z p4Z) (C 56 p41 p41)
abbrev VO:=mz 5 7 5
abbrev rP:=c VO (my 5 7 7)
abbrev p43:=b rP jT
abbrev VP:=my 5 17 17
abbrev zF:=c (mz 5 17 5) VP
abbrev p44:=A 5 (d (k (f mG mG) wN) (b p43 zF)) (k p11 Ve)
abbrev G4:=my 11 69 24
abbrev p45:=c G4 (c G4 G4)
abbrev p46:=c G4 (c p45 p45)
abbrev VQ:=c eO eO
abbrev p47:=my 2 34 4
abbrev p48:=my 2 17 3
abbrev VR:=b (e p47 p47) (b (e p48 p48) c9)
abbrev p49:=m GO f0
abbrev VS:=l cS p49
abbrev p5A:=S 3 cS VS
abbrev zG:=H 3 bN p5A
abbrev p5B:=my 3 5 1
abbrev p5C:=c p5B p5B
abbrev p5D:=e p5C p5C
abbrev G5:=c jQ (c jQ jQ)
abbrev G6:=c rK G5
abbrev p5E:=h (e zG (i p5D p5D)) G6
abbrev VT:=my 3 5 0
abbrev VU:=e VT (c VT VT)
abbrev zH:=W 0 lS VU
abbrev rQ:=e hV zH
abbrev gJ:=O 0 eM eM
abbrev rR:=e G1 gJ
abbrev h3:=my 3 6 5
abbrev p5F:=m h3 bG
abbrev zI:=l h3 (t h3 p5F)
abbrev p5G:=G 3 rQ (O 0 zI rR)
abbrev p5H:=c eO VQ
abbrev p5I:=c p5H p5H
abbrev p5J:=d (D 21 (c VQ VQ) (D 21 (d VR (d VR VR)) (A 12 (h p5E (h (O 0 rQ rR) p5G)) (A 6 p5E (h G6 G6))))) (e p5I p5I)
abbrev zJ:=z aL Ro
abbrev p5K:=n aL zJ
abbrev p5L:=n aL p5K
abbrev VV:=c p5L p5L
abbrev VW:=mz 4 5 1
abbrev fH:=c VW VW
abbrev zK:=c VW fH
abbrev gK:=my 3 4 2
abbrev G7:=r gK hF
abbrev VX:=e i1 i1
abbrev p5M:=n (S 1 gK G7) VX
abbrev p5N:=O 3 (c VV VV) (m VV (m (my 9 11 10) (S 2 (o EI zK) (v p5M p5M))))
abbrev p5O:=my 2 34 24
abbrev h4:=b aG aO
abbrev p5P:=my 3 34 21
abbrev zL:=mz 3 17 2
abbrev p5Q:=e (x p5O (x p5O (j h4 i9))) (g p5P (g p5P (b (e zL c5) (c (my 3 17 13) h4))))
abbrev p5R:=b Ux c3
abbrev p5S:=d Gq Gq
abbrev VY:=my 9 35 14
abbrev p5T:=c VY VY
abbrev h5:=b mA cF
abbrev zM:=f bF rJ
abbrev p5U:=h m3 jO
abbrev zN:=b e3 aO
abbrev G8:=my 3 35 14
abbrev p5V:=g hZ j1
abbrev p5W:=g hZ (g hZ p5V)
abbrev VZ:=my 13 35 21
abbrev rS:=b cW cW
abbrev V0:=mz 3 18 1
abbrev V1:=my 3 18 6
abbrev rT:=c V0 V1
abbrev V2:=b (b mY rS) rT
abbrev p5X:=c p1V (g hZ Gu)
abbrev p5Y:=g V2 (g V2 p5X)
abbrev p5Z:=z eM p0
abbrev j6:=b gJ gJ
abbrev p50:=b p5Z j6
abbrev p51:=my 3 35 19
abbrev p52:=b FL aC
abbrev V3:=g a5 e0
abbrev G9:=c eG bK
abbrev Ha:=c Vq hN
abbrev p53:=b (b (n V3 DX) G9) Ha
abbrev p54:=r p53 p53
abbrev p55:=A 14 (D 7 (h p5N p5N) (t (D 2 p5Q p5Q) (l p5R (l p5R (c (m (my 6 34 22) (x xS (r xS xS))) (b p5S p5S)))))) (B 7 (c (C 7 p5T (C 7 h5 (s zM (h p5U (d zN (b hE hE)))))) (d (g G8 (c (my 5 35 28) p5W)) (c VZ (c VZ VZ)))) (C 7 (c p5Y p5Y) (E 4 (t (b (b p5Z g6) p50) (l p51 (t p51 p52))) (D 2 p54 p54))))
abbrev p56:=D 27 p55 p55
abbrev p57:=C 54 p56 p56
abbrev p58:=mz 17 26 11
abbrev p59:=my 26 35 20
abbrev rU:=b (i (c p58 p58) E4) (c p59 p59)
abbrev nL:=c eL c0
abbrev p6A:=b Ts nL
abbrev Hb:=i q0 q0
abbrev V4:=h (b p6A p6A) (h Tt (m (my 6 18 12) (h Hb TC)))
abbrev V5:=mz 3 6 1
abbrev V6:=my 3 6 2
abbrev h6:=c V5 V6
abbrev p6B:=o dU h6
abbrev p6C:=b p6B cX
abbrev p6D:=f (b c5 c5) (f c5 p6C)
abbrev p6E:=r p6D p6D
abbrev zO:=C 7 (k V4 V4) (u V4 (p p6E p6E))
abbrev Hc:=B 13 rU (B 13 rU zO)
abbrev Hd:=B 13 rU Hc
abbrev zP:=B 13 rU Hd
abbrev p6F:=B 26 Hd (B 13 Hc Hc)
abbrev p6G:=D 39 (B 13 Hc (B 13 rU zP)) p6F
abbrev p6H:=D 65 p6G p6G
abbrev He:=B 26 zO (B 26 rU (B 13 zO zO))
abbrev p6I:=B 78 (C 13 zP zP) (C 39 He He)
abbrev fI:=my 11 69 36
abbrev zQ:=b jW jT
abbrev p6J:=t (my 3 69 36) (h aJ p52)
abbrev V7:=B 11 fI (B 11 fI (s (w (my 5 69 36) (b (b zQ c7) UJ)) (t p6J p6J)))
abbrev V8:=B 11 fI V7
abbrev V9:=B 11 fI (B 11 fI V8)
abbrev p6K:=B 11 fI (B 11 fI V9)
abbrev Hf:=c fI fI
abbrev p6L:=c Hf Hf
abbrev p6M:=c p6L p6L
abbrev p6N:=g p6K (e p6M p6M)
abbrev p6O:=C 11 V9 V9
abbrev p6P:=B 22 (C 11 V7 V7) p6O
abbrev p6Q:=D 11 fI p6K
abbrev p6R:=E 11 Hf p6Q
abbrev Wa:=g cC lM
abbrev p6S:=f (b Wa Wa) (f Wa (b (g (e v5 (ml 2 9 0 9 5 0)) pH1) mB))
abbrev p6T:=my 12 69 33
abbrev Wb:=my 22 69 36
abbrev p6U:=C 11 V8 V8
abbrev p6V:=E 11 (c fI Hf) p6Q
abbrev p6W:=F 104 (D 39 (B 26 Hd (B 13 zO Hd)) p6F) (D 78 (B 13 zP zP) (B 39 He He))
abbrev p6X:=B 182 p6W p6W
abbrev Hg:=T 1 bF j0
abbrev p6Y:=f QH Hg
abbrev p6Z:=p p6Y p6Y
abbrev Wc:=f (b q7 q7) (g (b Rq rT) (e G8 (c G8 G8)))
abbrev p60:=x Wc (r Wc Wc)
abbrev p61:=l (D 4 p6Z (B 4 (my 4 69 59) p6Z)) p60
abbrev p62:=C 11 p61 p61
abbrev zR:=my 3 17 10
abbrev Wd:=my 5 7 4
abbrev p63:=my 5 10 4
abbrev p64:=i dV dV
abbrev p65:=b (c (g l9 g3) (c Wd (c Wd Wd))) (e (c p63 p63) p64)
abbrev p66:=x (g zR (g zR (b vZ w5))) (r p65 p65)
abbrev Hh:=b bY i1
abbrev Hi:=e b0 b0
abbrev We:=z hD p2
abbrev eP:=mz 5 5 4
abbrev p67:=X 5 0 0 eP (V eA)
abbrev p68:=n We (X 5 0 0 eP (V p67))
abbrev p69:=b (e Hh Hi) (b p68 p68)
abbrev p7A:=my 8 9 3
abbrev p7B:=h (F 2 p66 p66) (k (e p69 p69) (b (c (i SS (c p7A p7A)) (i gF (d yD yD))) (n (c gC gC) (c rI (c y5 y5)))))
abbrev p7C:=my 2 17 8
abbrev p7D:=b (e p7C p7C) c9
abbrev Hj:=g p7D (b (b (e Q8 Rb) cX) hN)
abbrev p7E:=my 3 35 30
abbrev Hk:=mz 3 4 2
abbrev zS:=r Hk cO
abbrev fJ:=e jG bV
abbrev p7F:=b e3 bV
abbrev Wf:=E 5 p7E (D 5 p7E (h (b (f zS zS) fJ) (t GJ p7F)))
abbrev Wg:=my 5 35 16
abbrev p7G:=c Wg Wg
abbrev p7H:=c Hj Hj
abbrev Wh:=d (e Wg (c p7G p7G)) (e p7H p7H)
abbrev p7I:=c FY FY
abbrev Wi:=O 0 p7I p7I
abbrev Wj:=Z 12 0 0 (U (V (U i8))) (V (U Wi))
abbrev Hl:=i Wj Wj
abbrev nM:=Z 4 0 0 (U (V (U w6))) (V f7)
abbrev p7J:=O 0 eN nM
abbrev p7K:=n h2 p7J
abbrev Hm:=mz 5 17 2
abbrev p7L:=my 2 35 22
abbrev zT:=q pX aM
abbrev p7M:=c eG eG
abbrev Wk:=e bK p7M
abbrev p7N:=b g6 g6
abbrev p7O:=l (j (b (f Hl p7K) (c Hm q7)) (e (x p7L (x p7L (f wP zT))) (b (b EJ Wk) p7N))) p60
abbrev p7P:=s p7O p7O
abbrev p7Q:=C 12 p7P p7P
abbrev p7R:=A 48 (F 29 (C 22 p62 p62) (F 15 (C 7 p7B p7B) (i (d (C 10 (D 5 Hj Wf) (E 10 Hj (D 5 Wf Wf))) Wh) (d Wh Wh)))) (F 24 p7Q p7Q)
abbrev p7S:=B 121 p7R p7R
abbrev Wl:=mz 3 17 1
abbrev p7T:=c Wl Wl
abbrev p7U:=my 3 17 8
abbrev p7V:=c p7U p7U
abbrev p7W:=e p7V p7V
abbrev Hn:=d p7W p7W
abbrev p7X:=d Hn Hn
abbrev zU:=e a8 a8
abbrev nN:=mz 9 9 5
abbrev j7:=z aL EA
abbrev Wm:=d rG rG
abbrev p7Y:=i G9 Wm
abbrev p7Z:=my 2 6 1
abbrev p70:=mz 6 12 1
abbrev fK:=b cV ES
abbrev Ho:=d fK fK
abbrev Hp:=d Ho Ho
abbrev p71:=n a9 (i Hp Hp)
abbrev Wn:=d cM cM
abbrev Wo:=g gZ Wn
abbrev p72:=b Wo Wo
abbrev p73:=i Gl Gl
abbrev p74:=f (d (g (b (E 1 (my 2 17 12) e7) p7T) (b Hn Hn)) (b p7X p7X)) (d (b (i (z RE (i zU zU)) (c nN j7)) (i p7Y p7Y)) (o (c (mz 17 17 7) (d (o (g (e p7Z p7Z) h6) (c p70 p70)) p71)) (d p72 (i p73 p73))))
abbrev p75:=p p74 p74
abbrev p76:=F 4 p75 p75
abbrev p77:=B 8 p76 p76
abbrev bP:=c (mz 3 13 3) (my 3 13 13)
abbrev Wp:=e bP bP
abbrev p78:=e Wp Wp
abbrev p79:=e p78 p78
abbrev Hq:=d gA gA
abbrev p8A:=i Hq Hq
abbrev p8B:=c p8A p8A
abbrev p8C:=my 6 9 4
abbrev Hr:=E 1 Qf e6
abbrev p8D:=O 1 Hr Hr
abbrev Wq:=G 2 Hr p8D
abbrev p8E:=e c4 c4
abbrev p8F:=m p8C (m p8C (o Wq p8E))
abbrev Wr:=my 7 9 5
abbrev Hs:=c Wr (c Wr Wr)
abbrev p8G:=i Hs Hs
abbrev Ht:=my 7 9 6
abbrev Hu:=n aF g5
abbrev Ws:=n aF Hu
abbrev p8H:=c Ht Ws
abbrev p8I:=i Fv (c Ht (c Ht (c Ht p8H)))
abbrev p8J:=t (j (e p79 p79) (O 0 (B 2 (d Hi Hi) (B 2 (my 8 12 6) (F 1 Vr Vr))) (e p8B p8B))) (e (b (z p8F (c Hs Hs)) (c p8G p8G)) (b p8I p8I))
abbrev p8K:=F 5 p8J p8J
abbrev p8L:=v pQ pQ
abbrev rV:=E 4 g1 (j p8L p8L)
abbrev Wt:=c (mz 5 18 5) (my 5 18 18)
abbrev zV:=my 4 35 15
abbrev p8M:=my 7 35 25
abbrev p8N:=my 2 35 20
abbrev p8O:=g p8N (b q9 cF)
abbrev p8P:=my 16 35 20
abbrev p8Q:=c p8P p8P
abbrev p8R:=c (y (g hZ (d dY dY)) (d (b (b rV jD) Wt) p2B)) (d (g zV (g zV (g zV (c p8M (c p8M (g p8N (d p8O p8O))))))) (c p8Q p8Q))
abbrev p8S:=w p8R p8R
abbrev p8T:=my 2 17 5
abbrev p8U:=b (b DO g2) (e p8T p8T)
abbrev p8V:=c gK gK
abbrev nO:=i cZ p8V
abbrev p8W:=i nO cN
abbrev p8X:=m El p8W
abbrev p8Y:=m QV (b p8X (e nI nI))
abbrev p8Z:=c RK RL
abbrev p80:=c p8Z p8Z
abbrev Wu:=c Gb Gb
abbrev Hv:=b aR a8
abbrev p81:=d Hv Hv
abbrev p82:=c p81 p81
abbrev Wv:=d w5 w5
abbrev Ww:=mz 9 13 7
abbrev p83:=i (F 3 (e p82 p82) (c (F 3 Wv (k aV GD)) (c Ww (c Ww Ww)))) Wu
abbrev Wx:=mz 8 8 1
abbrev p84:=b (o (a 0 Wx (c Wx Wx)) (g i0 Wo)) (g V1 p72)
abbrev Wy:=d p5X p84
abbrev p85:=e g6 g6
abbrev p86:=my 4 9 4
abbrev p87:=c p86 p86
abbrev nP:=e bR aR
abbrev p88:=Z 0 0 0 (U (V (U cD))) (V (U cD))
abbrev p89:=i p88 p88
abbrev Hw:=g gZ g6
abbrev rW:=g gZ Hw
abbrev h7:=i cM rW
abbrev p9A:=h (i p1Q (g fJ (o nP p89))) (i (z wS E2) h7)
abbrev p9B:=my 3 18 15
abbrev p9C:=d (d (l V2 (h Qj (m p9B zN))) p84) Wy
abbrev p9D:=F 13 (F 6 (d (d (D 6 (d (b e7 mI) (e p8U p8U)) (h p8Y p8Y)) (b p80 p80)) (b Wu Wu)) (F 3 p83 p83)) (F 6 (C 7 (c Wy Wy) (E 6 (f (b (O 0 v9 v9) p85) (b (e (E 1 e8 Rg) (e p87 p87)) (e Wk Wk))) (m p9A p9A))) (m p9C p9C))
abbrev p9E:=A 92 (B 16 p77 p77) (F 52 (F 20 (F 10 p8K p8K) (F 10 p8S p8S)) (B 26 p9D p9D))
abbrev p9F:=B 248 (B 242 p7S p7S) (B 124 p9E p9E)
abbrev p9G:=D 732 p9F p9F
abbrev Wz:=my 34 351 201
abbrev WA:=mz 2 22 1
abbrev j8:=e WA WA
abbrev Hx:=q c1 aI
abbrev p9H:=b Hx Hx
abbrev Hy:=b p9H p9H
abbrev Hz:=b (b (b aM nH) j8) Hy
abbrev WB:=e d9 i2
abbrev HA:=T 1 bB WB
abbrev p9I:=b HA bO
abbrev HB:=b p9I j8
abbrev HC:=b HB Hy
abbrev p9J:=b bO nH
abbrev rX:=b c1 aI
abbrev p9K:=b rX rX
abbrev p9L:=b p9K p9K
abbrev WC:=f (f Hz HC) (b (b (b (b GU bO) j8) GR) (b (b (b bW b9) p9J) p9L))
abbrev WD:=D 2 WC WC
abbrev WE:=b cT cT
abbrev p9M:=b V3 aG
abbrev p9N:=b p9M bC
abbrev WF:=b (b p9N cT) WE
abbrev zW:=j (f (b (b (b aA bC) cT) WE) WF) (f WF WF)
abbrev zX:=C 9 (u WD WD) (y WD (l WC zW))
abbrev HD:=C 17 zX zX
abbrev p9O:=B 34 HD HD
abbrev p9P:=B 68 p9O p9O
abbrev p9Q:=B 136 HD p9P
abbrev p9R:=B 17 zX zX
abbrev p9S:=B 34 p9R p9R
abbrev p9T:=D 136 zX (B 68 p9S p9S)
abbrev WG:=t zW zW
abbrev HF:=s WG WG
abbrev HG:=C 24 (E 12 zW HF) (C 12 HF HF)
abbrev p9U:=C 39 HG HG
abbrev HH:=c (mz 3 23 3) (my 3 23 23)
abbrev WH:=mz 3 14 3
abbrev aW:=c WH (my 3 14 14)
abbrev p9V:=b (b p4E bC) (b rH aW)
abbrev p9W:=d Hz Hz
abbrev p9X:=d (k Hz (h (b (b bV bC) HH) p9V)) (d p9W p9W)
abbrev zY:=g bM x0
abbrev p9Y:=d f9 zY
abbrev HI:=F 1 wK wK
abbrev p9Z:=d (b (b HI a6) aW) (c (my 8 26 26) (mz 8 26 8))
abbrev p90:=p (b p9Y p9Y) p9Z
abbrev p91:=F 2 p90 p90
abbrev WI:=v HB HB
abbrev j9:=my 5 6 3
abbrev zZ:=c j9 j9
abbrev rY:=mz 6 6 6
abbrev HJ:=X 0 0 0 rY (V rY)
abbrev p92:=o zZ HJ
abbrev WJ:=c (my 6 11 11) (mz 6 11 6)
abbrev p93:=c (my 6 22 22) (mz 6 22 6)
abbrev aT:=e SD SD
abbrev rZ:=g dT aT
abbrev z0:=g aF fB
abbrev kA:=g aF z0
abbrev HK:=z aF kA
abbrev p94:=i HK HK
abbrev p95:=d rZ p94
abbrev p96:=o cH pF
abbrev WK:=my 14 22 22
abbrev p97:=c WK (mz 14 22 14)
abbrev WL:=b cO a8
abbrev p98:=j j5 (f WL WL)
abbrev p99:=f p98 (b p9N j5)
abbrev qaA:=b bV b0
abbrev WM:=b qaA HH
abbrev nQ:=c (my 6 12 12) (mz 6 12 6)
abbrev HL:=b (o hV Hq) nQ
abbrev HN:=b HL HL
abbrev qaB:=o d5 pF
abbrev qaC:=i qaB qaB
abbrev WN:=mz 11 14 11
abbrev r0:=mr 2 14
abbrev WO:=r r0 r0
abbrev HO:=b kA kA
abbrev qaD:=j (i qaC qaC) (F 2 (c WN (my 11 14 14)) (d (d WO aW) HO))
abbrev HQ:=b zB j8
abbrev qaE:=p HQ (v HQ HQ)
abbrev nR:=d fY fY
abbrev WP:=o zZ nR
abbrev qaF:=d (d qaE (b (b WJ WP) p93)) (b p97 (i p95 (d HO HO)))
abbrev nS:=A 13 (A 7 (k p9X p9X) (h p91 (d (d (p HB WI) (b (b p92 WJ) p93)) (b (i p95 (i p96 p96)) p97)))) (A 6 (u (d (d p99 (b WM WM)) (b HN HN)) (j qaD qaD)) (h qaF qaF))
abbrev qaG:=C 26 nS nS
abbrev qaH:=B 26 nS nS
abbrev qaI:=B 104 nS (B 52 qaH qaH)
abbrev qaJ:=B 260 (B 104 p9U (B 52 qaG qaG)) (C 130 qaI qaI)
abbrev qaK:=E 6 zW WG
abbrev HR:=C 12 qaK HF
abbrev HS:=C 42 HG (C 21 HR HR)
abbrev WQ:=C 81 p9U HS
abbrev qaL:=c (mz 3 44 3) (my 3 44 44)
abbrev qaM:=b (b nK j5) qaL
abbrev WR:=d qaM qaM
abbrev qaN:=f (b rL j8) HQ
abbrev qaO:=v qaN qaN
abbrev HT:=g fG m9
abbrev HU:=g fG (g fG (g fG (g fG HT)))
abbrev WS:=g fG HU
abbrev HV:=b f0 a8
abbrev z1:=l vW HV
abbrev kB:=c (my 4 15 15) (mz 4 15 4)
abbrev qaP:=b z1 kB
abbrev qaQ:=d qaP (c (mz 7 27 7) (my 7 27 27))
abbrev HW:=g fG (g fG WS)
abbrev WT:=d qaQ HW
abbrev WU:=F 3 (d HU (d HT WS)) WT
abbrev qaR:=F 3 cW bG
abbrev qaS:=b Gk pYN
abbrev qaT:=d (b (H 3 wO qaR) (o bH lH)) (d qaS qaS)
abbrev qaU:=C 9 (u (d WR WR) (u WR (p qaO qaO))) (A 6 WU (s (b (o x0 (i jI zY)) (c (mz 13 23 13) (my 13 23 23))) (h qaT qaT)))
abbrev qaV:=d HL HL
abbrev HX:=n aX pI
abbrev WV:=b HX f6
abbrev qaW:=j (c (my 8 11 11) (mz 8 11 8)) (v WV WV)
abbrev qaX:=d HW HW
abbrev WW:=i WT qaX
abbrev HY:=F 3 (u (b qaV qaV) (u HN (j qaW qaW))) WW
abbrev qaY:=mr 2 26
abbrev z2:=c (mz 3 26 3) (my 3 26 26)
abbrev qaZ:=b (d (d (r qaY qaY) z2) (b qE qE)) HW
abbrev HZ:=b cZ a8
abbrev r1:=c (mz 3 27 3) (my 3 27 27)
abbrev qa0:=o x0 (c (mz 13 14 13) (my 13 14 14))
abbrev qa1:=h (i qa0 qa0) WT
abbrev WX:=g bM zY
abbrev WY:=g bM WX
abbrev WZ:=b WY WY
abbrev qa2:=F 2 (d WZ WZ) (p WZ p9Z)
abbrev qa3:=n aX b5
abbrev r2:=c (my 4 11 11) (mz 4 11 4)
abbrev qa4:=c (my 4 22 22) (mz 4 22 4)
abbrev W0:=b (b (b qa3 (i dK dK)) r2) qa4
abbrev qa5:=b (b Gw (c (mz 9 12 9) (my 9 12 12))) (c (mz 9 23 9) (my 9 23 23))
abbrev qa6:=b WV r2
abbrev qa7:=f qa6 qa6
abbrev W1:=c (mz 7 12 7) (my 7 12 12)
abbrev qa8:=c (mz 7 23 7) (my 7 23 23)
abbrev qa9:=b (b Ws W1) qa8
abbrev H0:=c (mz 7 10 7) (my 7 10 10)
abbrev W2:=o cH H0
abbrev qbA:=i W2 W2
abbrev qbB:=i (g dT (c (my 8 14 14) (mz 8 14 8))) qbA
abbrev qbC:=d f9 (d jI jI)
abbrev W3:=d ET ET
abbrev qbD:=c (mz 13 22 13) (my 13 22 22)
abbrev qbE:=c (mz 13 44 13) (my 13 44 44)
abbrev nT:=q d7 a4
abbrev qbF:=b r2 (e nT nT)
abbrev qbG:=d qaE (b (c (my 8 22 22) (mz 8 22 8)) (d qbF qbF))
abbrev qbH:=s (b (b (i qbC (d W3 W3)) qbD) qbE) (h qbG qbG)
abbrev qbI:=s (h p91 (d (d (d p9V WM) HN) (b qbB qbB))) qbH
abbrev H1:=A 53 (F 27 (F 13 qaU qaU) (C 13 (A 7 HY HY) (s (k (j qaZ qaZ) (k (g (my 2 106 53) (c (my 4 106 106) (mz 4 106 4))) (d (b (b (b HZ aW) r1) (c (mz 3 54 3) (my 3 54 54))) (c (mz 3 106 3) (my 3 106 106))))) (h qa1 qa1)))) (F 26 (F 13 (F 7 HY HY) (C 9 (j qa2 qa2) (C 7 (d (f W0 W0) (b qa5 qa5)) (d (u p99 (j qa7 qa7)) (b qa9 qa9))))) (F 13 qbI qbI))
abbrev qbJ:=B 583 (B 159 WQ WQ) (B 477 H1 (B 371 H1 (B 265 H1 (B 159 H1 WQ))))
abbrev qbK:=my 2 42 2
abbrev qbL:=my 2 21 1
abbrev qbM:=my 2 15 0
abbrev qbN:=e qbM qbM
abbrev qbO:=my 2 88 8
abbrev H2:=b (b (e qbK qbK) (b (e qbL qbL) (b g2 qbN))) (e qbO qbO)
abbrev W4:=d H2 (d H2 H2)
abbrev qbP:=my 6 176 162
abbrev qbQ:=B 9 (b W4 (c qbP qbP)) qaK
abbrev qbR:=my 14 176 162
abbrev qbS:=B 21 (b (d H2 (d W4 W4)) (c qbR qbR)) HR
abbrev H3:=C 21 (C 9 qbQ qbQ) qbS
abbrev qbT:=B 39 HG H3
abbrev qbU:=D 156 (B 104 (B 39 nS H3) (B 78 nS qbT)) (B 78 qbT (B 39 H3 H3))
abbrev qbV:=D 325 qbU qbU
abbrev qbW:=my 3 43 33
abbrev qbX:=b nK (b l8 b0)
abbrev z3:=my 3 7 3
abbrev qbY:=W 0 dM c4
abbrev W5:=mz 4 11 1
abbrev H4:=c W5 W5
abbrev qbZ:=c W5 H4
abbrev W6:=my 3 11 6
abbrev qb0:=n a0 aA
abbrev qb1:=f (e qbW (c qbW qbX)) (b (b (o EI (g z3 qbY)) qbZ) (b (g W6 (e W6 qb0)) qbZ))
abbrev W7:=my 7 43 10
abbrev z4:=n a7 dV
abbrev H5:=n a7 z4
abbrev W8:=O 0 zH zH
abbrev qb2:=i H5 (n nP W8)
abbrev qb3:=b qb2 qb2
abbrev qb4:=b (g qbX (c W7 (c W7 W7))) (b qb3 qb3)
abbrev H6:=o aE a6
abbrev kC:=g a9 fK
abbrev W9:=e rN kC
abbrev H7:=mz 6 21 3
abbrev Xa:=my 2 21 14
abbrev H8:=my 3 21 14
abbrev qb5:=mz 3 21 2
abbrev qb6:=b G7 lY
abbrev z5:=Z 3 0 0 (V (U a1)) (U (V (U a1)))
abbrev nU:=n dM z5
abbrev qb7:=O 0 nU nU
abbrev qb8:=W 0 Ee lY
abbrev qb9:=e qb8 qb8
abbrev Xb:=b (g qb6 (i qb7 qb7)) (i qb9 qb9)
abbrev H9:=my 2 22 11
abbrev qcA:=e WA H9
abbrev qcB:=my 2 11 0
abbrev qcC:=e qcB qcB
abbrev qcD:=b fK qcC
abbrev qcE:=e qcA qcD
abbrev qcF:=my 7 8 1
abbrev qcG:=mz 8 13 1
abbrev qcH:=b (d qcE qcE) (b (z xK (c qcF qcF)) (c qcG qcG))
abbrev qcI:=d y8 y8
abbrev qcJ:=e rX rX
abbrev qcK:=b qcI (b qcJ qcJ)
abbrev z6:=n b7 i8
abbrev qcL:=b (b (f dP z6) H4) (b H4 (b fH cE))
abbrev z7:=b gH bL
abbrev z8:=mz 6 6 1
abbrev qcM:=c z8 z8
abbrev qcN:=my 11 18 6
abbrev qcO:=i (i (d z7 (i bX qcM)) (o cB zJ)) (c qcN qcN)
abbrev qcP:=my 6 44 6
abbrev qcQ:=i mB mB
abbrev qcR:=n aL qcQ
abbrev qcS:=b qcR qcR
abbrev Xc:=w (my 35 88 38) (k (p (b qcH qcH) (p (b qcK qcK) (x (my 2 88 75) (f qcL qcL)))) (f (f qcO qcO) (d (d (b p39 cT) (c qcP qcP)) (b qcS qcS))))
abbrev Xd:=A 10 (A 5 (k (d (v qb1 qb1) qb4) (d (j (f (g (b (c (my 3 10 9) H6) W9) (c H7 (g Xa (g Xa (g Xa (c H8 qb5)))))) Xb) (f Xb Xb)) qb4)) Xc) (A 5 Xc Xc)
abbrev qcT:=b (b (b (b c8 bO) j8) p9L) (b Hy Hy)
abbrev Xe:=b hQ hQ
abbrev Xf:=q Xe bO
abbrev qcU:=d Xf Xf
abbrev Xg:=v HC HC
abbrev qcV:=p qcT (f (f (b Xf j8) (b Vw j8)) HC)
abbrev qcW:=u (k qcT (j (f (b qcU qa4) W0) Xg)) (p qcV qcV)
abbrev Xh:=b VD j5
abbrev qcX:=b zE zE
abbrev qcY:=b GR GR
abbrev Ia:=c (mz 7 13 7) (my 7 13 13)
abbrev qcZ:=b (o kA Ia) (c (mz 7 25 7) (my 7 25 25))
abbrev qc0:=d (u (f (f Xh Xh) (b (b (b GV (b v4 aG)) j5) qaL)) (j Xg Xg)) (b (d (b (b (b H6 a2) j5) (b qcX qcX)) (d qcY qcY)) (b qcZ qcZ))
abbrev qc1:=B 21 (A 7 qcW qc0) qbS
abbrev qc2:=B 35 HR qc1
abbrev qc3:=my 14 175 162
abbrev qc4:=my 14 88 80
abbrev z9:=d fK Ho
abbrev qc5:=i z9 z9
abbrev Xi:=o fK qc5
abbrev qc6:=my 14 44 44
abbrev qc7:=A 7 (c qcW (c qc3 qc3)) (c qc0 (b (c qc4 qc4) (b (b (i (c WN WN) Xi) (c WK WK)) (c qc6 qc6))))
abbrev Xj:=C 84 (D 56 qc1 qc2) (D 56 (B 14 qc7 qc7) qc2)
abbrev qc8:=mr 2 54
abbrev qc9:=mz 2 54 1
abbrev qdA:=g (my 2 54 27) (e qc9 qc9)
abbrev qdB:=d (d (r qc8 qc8) qdA) (c (my 6 54 54) (mz 6 54 6))
abbrev qdC:=p qdB qdB
abbrev qdD:=c (my 4 27 27) (mz 4 27 4)
abbrev qdE:=k qdC (b (d qaQ (d qW WS)) qaX)
abbrev qdF:=d Hx Hx
abbrev qdG:=d qdF qdF
abbrev h8:=g aH cR
abbrev r3:=g aH h8
abbrev Aa:=g aH r3
abbrev qdH:=g aH Aa
abbrev Xk:=g aH qdH
abbrev qdI:=g aH Xk
abbrev qdJ:=g aH (g aH qdI)
abbrev qdK:=i (d (j r2 (v GU GU)) (b qdG qdG)) (i qdJ qdJ)
abbrev qdL:=F 2 qdK qdK
abbrev qdM:=d qE qE
abbrev qdN:=mz 7 11 7
abbrev Ab:=c qdN (my 7 11 11)
abbrev qdO:=c (mz 7 22 7) (my 7 22 22)
abbrev qdP:=A 27 (A 14 (F 7 (F 3 WU WU) (k qdC (d (d (b qaP qdD) (c (mz 7 54 7) (my 7 54 54))) (d qdA (b HU HU))))) (F 7 qdE qdE)) (C 12 (A 7 (A 4 qdL qdL) (C 7 (b (b (i qbC qdM) qbD) qbE) (d (u (f p98 Xh) (j WI WI)) (b (b (b qO Ab) qdO) (c (mz 7 44 7) (my 7 44 44)))))) (A 6 qbH (h WW WW)))
abbrev cA:=b aB aB
abbrev qdQ:=b eJ cA
abbrev qdR:=mz 4 54 4
abbrev qdS:=mz 13 54 13
abbrev qdT:=mz 23 54 21
abbrev qdU:=mz 44 54 41
abbrev qdV:=my 54 88 81
abbrev qdW:=my 54 176 163
abbrev qdX:=b (b (i (d (d (d qdQ (c qdR qdR)) (c qdS qdS)) (c qdT qdT)) (c qdU qdU)) (c qdV qdV)) (c qdW qdW)
abbrev Xl:=B 81 qdX HS
abbrev qdY:=B 162 qdX (B 81 HS HS)
lemma swJ:Aug 69 351 417 12095 0 0 0:=F 6062 (F 2928 (F 1418 (D 959 (B 434 (B 161 Vl (A 104 GN (F 52 p3U p3U))) (B 301 Vl (A 184 (B 57 (B 36 Vz p4R) GN) (F 92 p4X p4X)))) (B 490 (A 280 (B 93 (B 48 p4Y p4Y) (B 57 p4R GN)) (F 140 p42 p42)) (B 357 Vl (A 216 (B 57 (F 42 (d (C 7 (B 25 p44 (B 15 p44 p0Y)) (E 7 eO (E 7 eO (E 7 eO VN)))) (d p46 p46)) (C 21 p5J p5J)) GN) (F 108 p57 p57))))) (F 728 (D 430 (F 130 p6H p6H) (B 222 (F 104 p6I p6I) (F 112 (C 88 (B 11 p6N p6N) (D 44 p6P p6P)) (C 66 (D 24 (D 11 p6R p6R) (B 22 (c (d (v p6S p6S) (c p6T p6T)) (c Wb (c Wb Wb))) p6O)) (D 22 (B 22 p6U p6U) (D 11 p6V p6V)))))) (O 364 p6X p6X))) (C 1464 p9G p9G)) (B 2560 (C 1802 (C 884 (D 442 (B 340 (B 34 Wz HD) (B 170 p9Q p9Q)) (B 306 (B 136 Wz p9P) (B 306 Wz (D 153 p9T p9T)))) (B 442 qaJ qaJ)) (B 901 qbJ qbJ)) (C 1260 (C 650 qbV qbV) (C 675 (D 350 (B 175 (B 40 Xd (B 20 Xd Xd)) Xj) (B 175 Xj Xj)) (B 324 (B 216 (B 81 qdP Xl) (B 162 qdP qdY)) (B 162 qdY (B 81 Xl Xl))))))
abbrev qdZ:=mz 35 46 19
abbrev qd0:=c qdZ qdZ
abbrev qd1:=my 23 35 19
abbrev qd2:=c qd1 qd1
abbrev qd3:=c qd2 qd2
abbrev qd4:=c e9 e9
abbrev Xm:=r cO cO
abbrev Xn:=c vV vV
abbrev Ac:=e Xn Xn
abbrev Ib:=n Xm Ac
abbrev qd5:=my 8 35 19
abbrev qd6:=c qd5 qd5
abbrev qd7:=d (j QF (j qd4 Ib)) (c qd6 qd6)
abbrev qd8:=F 4 qd3 (p qd7 qd7)
abbrev eQ:=b hC dR
abbrev Ic:=d (h h4 h0) eQ
abbrev qd9:=my 6 17 14
abbrev qeA:=d c9 c9
abbrev qeB:=d c9 qeA
abbrev Ad:=my 6 35 19
abbrev qeC:=c Ad Ad
abbrev Xo:=my 12 35 19
abbrev Xp:=c Xo Xo
abbrev Xq:=my 23 36 21
abbrev qeD:=c Xq Xq
abbrev Xr:=c Xq (c qeD qeD)
abbrev Ae:=my 5 36 15
abbrev qeE:=S 3 gK lT
abbrev qeF:=G 3 gK qeE
abbrev qeG:=G 3 gK qeF
abbrev Af:=c qH qH
abbrev Xs:=c qH Af
abbrev qeH:=b Xs Xs
abbrev Xt:=mz 5 19 2
abbrev qeI:=c Xt Xt
abbrev qeJ:=c Xt qeI
abbrev Xu:=my 7 36 21
abbrev qeK:=c Xu Xu
abbrev qeL:=d (t Ae (m Ae (b (b (l xZ (G 3 gK qeG)) qeH) qeJ))) (c Xu (c qeK qeK))
abbrev nV:=mz 5 5 3
abbrev r4:=mr 3 3
abbrev qeM:=B 1 r4 r4
abbrev Xv:=G 4 r4 (O 2 qeM qeM)
abbrev qeN:=E 5 a7 Xv
abbrev Xw:=mz 5 11 2
abbrev Xx:=c Xw Xw
abbrev Xy:=mz 5 21 2
abbrev qeO:=c Xy Xy
abbrev qeP:=c Ae (c Ae Ae)
abbrev Ie:=e qeP qeP
abbrev Xz:=d Ie Ie
abbrev XA:=mz 36 47 21
abbrev qeQ:=c XA XA
abbrev qeR:=my 6 36 22
abbrev qeS:=b dY (c qeR qeR)
abbrev If:=my 3 71 43
abbrev h9:=b jM aC
abbrev r5:=b e3 rD
abbrev XB:=b wJ aA
abbrev qeT:=h h9 (b r5 XB)
abbrev Ig:=l If (l If (l If (t If qeT)))
abbrev XC:=m qeS Ig
abbrev Ag:=t Ig Ig
abbrev r6:=s Ag Ag
abbrev XD:=C 12 (E 6 XC Ag) r6
abbrev XE:=ml 6 71 0 189 40 0
abbrev Ih:=my 11 71 43
abbrev qeU:=n a9 qc5
abbrev XF:=d fK Hp
abbrev qeV:=z a9 XF
abbrev qeW:=g a9 Hp
abbrev qeX:=s (k (f pX pX) h0) (h jO jO)
abbrev Ii:=my 5 71 43
abbrev qeY:=l (D 5 Ii (w Ii (w Ii (w Ii (l (f zM (b j0 cF)) qeT))))) (t qeS XC)
abbrev qeZ:=f p5V (b (b (f dK m7) bK) hN)
abbrev qe0:=my 20 36 17
abbrev qe1:=b p2C (c qe0 qe0)
abbrev Ij:=my 23 71 36
abbrev qe2:=c Ij (c Ij Ij)
abbrev qe3:=my 3 71 48
abbrev Ah:=b hX dZ
abbrev XG:=f GH GH
abbrev qe4:=t qe3 (t (my 3 71 46) (j Ah XG))
abbrev qe5:=t qe4 qe4
abbrev qe6:=s qe5 qe5
abbrev qe7:=c y7 dY
abbrev qe8:=my 2 18 4
abbrev nW:=e Q3 jZ
abbrev qe9:=my 2 18 14
abbrev Ik:=b jY bV
abbrev qfA:=l qe3 (h qe7 (m (my 6 36 17) (l (b c9 (e qe8 qe8)) (f (D 2 nW (j q8 xJ)) (E 1 qe9 Ik)))))
abbrev qfB:=m qfA qfA
abbrev qfC:=D 6 qfB qfB
abbrev qfD:=C 48 (c (g (r qeZ qeZ) (c qe1 qe1)) (c Ij (c qe2 qe2))) (B 24 (C 12 qe6 qe6) (C 12 qfC qfC))
abbrev qfE:=F 50 qfD qfD
abbrev qfF:=my 9 71 24
abbrev qfG:=my 3 71 24
abbrev fL:=b bW bW
abbrev XH:=o eF mK
abbrev fM:=c (my 4 9 9) (mz 4 9 4)
abbrev qfH:=b XH fM
abbrev qfI:=s (c qfF qfF) (s (c qfG qfG) (h Ve (k (b fL fL) (f (v zT zT) qfH))))
abbrev Il:=my 2 36 18
abbrev Im:=b j1 (e Il Il)
abbrev XI:=d Im Im
abbrev qfJ:=d XI XI
abbrev Ai:=b d6 cP
abbrev Io:=b mD mD
abbrev XJ:=h p5W (b (k Gt (b Ai bE)) Io)
abbrev Ip:=m XJ XJ
abbrev XK:=d Im XI
abbrev qfK:=c XK XK
abbrev qfL:=e qfK qfK
abbrev qfM:=g XK (d qfL qfL)
abbrev qfN:=e (B 27 (B 6 qfI qfI) (B 27 (d Im (d qfJ qfJ)) (C 15 (D 6 Ip Ip) (E 9 Ip (D 6 XJ Ip))))) (c qfM qfM)
abbrev qfO:=C 39 qfN qfN
abbrev kD:=my 11 71 42
abbrev XL:=i XF XF
abbrev qfP:=B 11 kD (B 11 kD (B 11 kD (B 11 kD (B 11 kD (B 11 kD (B 11 kD (b (A 11 p71 qeX) (b qeU (o kC XL)))))))))
abbrev qfQ:=my 3 71 42
abbrev qfR:=t qfQ (h h9 (b p7F aC))
abbrev XM:=my 6 71 29
abbrev qfS:=c XM (c XM XM)
abbrev qfT:=d qfR qfS
abbrev qfU:=m qfT qfT
abbrev qfV:=C 12 qfP (D 6 qfU qfU)
abbrev qfW:=C 23 qfV qfV
abbrev Iq:=F 46 qfW qfW
abbrev qfX:=my 2 35 15
abbrev Ir:=b Gt c9
abbrev XN:=f zM (b rJ cF)
abbrev qfY:=p XN XN
abbrev XO:=b bU aO
abbrev aY:=c (mz 3 19 3) (my 3 19 19)
abbrev Aj:=b dU bL
abbrev XP:=f Aj Aj
abbrev qfZ:=b jY aO
abbrev qf0:=h (b XO aY) (f XP qfZ)
abbrev qf1:=my 6 35 15
abbrev qf2:=c xF xF
abbrev qf3:=b qf2 Gs
abbrev qf4:=b (c qf1 qf1) qf3
abbrev qf5:=d qf4 qf4
abbrev qf6:=d (E 9 (b (e qfX qfX) Ir) (y qfY (k XN qf0))) qf5
abbrev qf7:=C 9 qf6 qf6
abbrev XQ:=mz 71 92 42
abbrev qf8:=c (F 18 qf7 qf7) (c XQ (c XQ XQ))
abbrev nX:=my 11 71 40
abbrev XR:=T 2 xK xJ
abbrev qf9:=k XR pS
abbrev qgA:=s qf9 (k pS pS)
abbrev qgB:=g UH aC
abbrev qgC:=mz 7 18 4
abbrev Is:=d qgB (c qgC qgC)
abbrev qgD:=c nX (c nX nX)
abbrev qgE:=c qgD qgD
abbrev r7:=n a5 b8
abbrev Ak:=f aP (b r7 a2)
abbrev Al:=b Qt aO
abbrev qgF:=b pWO Gs
abbrev qgG:=my 6 36 9
abbrev qgH:=my 9 71 31
abbrev qgI:=c qgH qgH
abbrev It:=c E1 pO2
abbrev XS:=i GD It
abbrev nY:=my 3 9 7
abbrev r8:=e pK rD
abbrev XT:=my 5 9 5
abbrev Am:=a 0 nN j7
abbrev XU:=H 3 aE e2
abbrev qgJ:=b (b XU aA) aC
abbrev XV:=my 6 71 31
abbrev qgK:=C 9 (c (d (j Ak (f Al Al)) (b qgF (c qgG qgG))) (c qgI qgI)) (m (h (h (c (mz 9 17 5) Vc) (i XS (d (e nY r8) (c XT pD)))) (b (i XS Am) (i Am Am))) (d (t (my 3 71 40) (h h9 qgJ)) (c XV (c XV XV))))
abbrev qgL:=D 24 (g (B 11 nX (B 11 nX (B 11 nX (B 11 nX (b (b qgA Is) (b Is Is)))))) (e qgE qgE)) (B 12 qgK qgK)
abbrev qgM:=C 35 qgL qgL
abbrev XW:=F 70 qgM qgM
abbrev qgN:=d (l qfQ qfR) qfS
abbrev qgO:=m qgN qgN
abbrev qgP:=C 12 (B 11 kD qfP) (D 6 qgO qgO)
abbrev qgQ:=C 23 qgP qgP
abbrev XX:=F 46 qgQ qgQ
abbrev qgR:=D 324 (B 164 (F 78 qfO qfO) (B 72 Iq (B 36 qf8 qf8))) (B 184 XW (B 92 Iq XX))
abbrev qgS:=B 368 (A 140 XW XW) (B 184 (A 92 Iq Iq) (A 92 XX XX))
abbrev qgT:=C 1296 (A 644 qgR qgR) (D 648 qgS qgS)
abbrev An:=my 11 71 39
abbrev XY:=H 5 a7 jW
abbrev Ao:=b xC xC
abbrev Iu:=g (my 2 22 22) (g (mz 2 22 2) cT)
abbrev XZ:=b aS bI
abbrev X0:=h XZ qgJ
abbrev X1:=my 5 35 14
abbrev Iv:=my 5 18 9
abbrev Iw:=c Iv (c Iv Iv)
abbrev qgU:=d (t (my 3 71 39) X0) (b (c X1 (c X1 X1)) (b Iw Iw))
abbrev qgV:=m qgU qgU
abbrev kE:=my 9 71 43
abbrev qgW:=c kE kE
abbrev Ix:=b j7 j7
abbrev qgX:=my 3 71 20
abbrev aZ:=q aM aM
abbrev X2:=b mI aZ
abbrev X3:=f hM (g v5 aO)
abbrev X4:=v rJ rJ
abbrev X5:=b i6 i6
abbrev qgY:=B 6 kE (s (c qgX qgX) (h (k X2 (j X3 X4)) (d (f q4 Al) (b X5 X5))))
abbrev qgZ:=B 6 qgY qgY
abbrev X6:=f (f mA rJ) (b j2 aZ)
abbrev X7:=D 2 X6 X6
abbrev qg0:=B 8 (my 8 71 50) (u X7 X7)
abbrev X8:=my 3 71 44
abbrev qg1:=b hJ aC
abbrev qg2:=j qg1 XG
abbrev X9:=t X8 qg2
abbrev Ya:=my 6 71 27
abbrev qg3:=d X9 (c Ya (c Ya Ya))
abbrev Yb:=m qg3 qg3
abbrev qg4:=s (B 8 qg0 qg0) Yb
abbrev qg5:=B 22 qg4 qg4
abbrev Yc:=D 44 qg5 qg5
abbrev saD:=F 176 (C 88 (B 33 (C 12 (B 11 An (B 11 An (B 11 An (B 11 An (B 11 An (s (w (my 5 71 39) (b (b (b XY pD) c7) (b Ao Iu))) (B 6 (my 6 71 39) (k X0 X0)))))))) (D 6 qgV qgV)) (C 24 (D 9 (c qgW qgW) (B 9 kE (B 9 kE (B 9 kE (B 9 kE (B 9 kE (b (b (y (p XR XR) qf9) Ix) (b Ix Ix)))))))) (D 12 qgZ qgZ))) Yc) (C 88 Yc Yc)
abbrev Yd:=b yG bA
abbrev Ye:=b eB aC
abbrev Yf:=my 5 71 22
abbrev Yg:=my 5 17 8
abbrev qg6:=c Yg Yg
abbrev qg7:=e Yg (c qg6 qg6)
abbrev qg8:=e qg7 qg7
abbrev qg9:=c mC mC
abbrev Yh:=my 5 9 4
abbrev qhA:=c Yh Yh
abbrev qhB:=e Yh (c qhA qhA)
abbrev qhC:=i qhB qhB
abbrev Yi:=my 5 36 17
abbrev qhD:=c Yi Yi
abbrev qhE:=e Yi (c qhD qhD)
abbrev qhF:=e qhE qhE
abbrev qhG:=b (b (e qg8 qg8) (O 0 (e mC (c qg9 qg9)) (e qhC qhC))) (e qhF qhF)
abbrev Iy:=my 23 71 39
abbrev Yj:=c Iy Iy
abbrev Yk:=c Iy (c Yj Yj)
abbrev r9:=b eB dZ
abbrev qhH:=l X6 (j r9 (f Ik Ik))
abbrev Yl:=my 5 71 27
abbrev qhI:=c Yl (c Yl Yl)
abbrev qhJ:=d (w (my 5 71 50) qhH) qhI
abbrev Ym:=my 10 71 27
abbrev qhK:=d qhJ (c Ym (c Ym Ym))
abbrev qhL:=w qhK qhK
abbrev qhM:=B 10 qhL qhL
abbrev Yn:=D 20 qhM qhM
abbrev Yo:=my 6 36 21
abbrev qhN:=b dY (c Yo Yo)
abbrev Yp:=q (q Ey bZ) nW
abbrev qhO:=x Yp (r Yp Yp)
abbrev Yq:=h qe7 (m Yo qhO)
abbrev qhP:=m qhN Yq
abbrev Yr:=t Yq Yq
abbrev Ys:=s Yr Yr
abbrev qhQ:=C 12 Ys Ys
abbrev Iz:=my 5 71 44
abbrev Ap:=f bF j0
abbrev qhR:=l (D 5 Iz (w Iz (w Iz (w Iz (l (f Ap (q j0 cF)) qg2))))) (t qhN qhP)
abbrev qhS:=e Ir Ir
abbrev IA:=c Iy Yj
abbrev qhT:=b aZ fL
abbrev Yt:=my 3 71 27
abbrev Yu:=mz 3 35 1
abbrev qhU:=m (my 3 18 14) h0
abbrev Aq:=b b6 b6
abbrev qhV:=m (h Ic (k qhT (f X4 (b (n aX hM) fM)))) (l Yt (l Yt (l Yt (h (e Yu (c Yu Yu)) (b qhU Aq)))))
abbrev qhW:=C 9 qhV qhV
abbrev qhX:=my 12 18 10
abbrev qhY:=b jE (c qhX qhX)
abbrev qhZ:=g c5 (d q7 q7)
abbrev IB:=mz 5 6 4
abbrev qh0:=m IB m1
abbrev Yv:=i Wm Wm
abbrev qh1:=m (d qhY qhY) (F 3 (i qhZ qhZ) (i (i (i (F 3 (i z5 z5) qh0) (e rG rG)) (i rW rW)) (i Yv Yv)))
abbrev Yw:=b fY b0
abbrev Yx:=b nI nI
abbrev nZ:=my 7 18 9
abbrev Yy:=c nZ nZ
abbrev qh2:=c nZ (c Yy Yy)
abbrev Yz:=my 13 18 9
abbrev qh3:=c Yz Yz
abbrev qh4:=c Yz (c qh3 qh3)
abbrev qh5:=d (g (m (my 5 36 18) (e (b zN Yw) (b Yx Yx))) (b qh2 qh2)) (b qh4 qh4)
abbrev qh6:=F 12 (C 36 (c (d (C 7 (b (c zV zV) qhS) (u qf0 qfY)) qf5) IA) (C 18 qhW qhW)) (F 6 (F 3 qh1 qh1) (F 3 qh5 qh5))
abbrev YA:=mz 2 20 1
abbrev iA:=e YA YA
abbrev YB:=j (b (b d7 bA) iA) (j cF Vd)
abbrev qh7:=my 5 71 33
abbrev qh8:=d YB (c qh7 qh7)
abbrev qh9:=my 14 71 33
abbrev qiA:=c qh9 qh9
abbrev qiB:=D 6 Yb Yb
abbrev YC:=C 12 qiB qiB
abbrev Ar:=f aP Ik
abbrev YD:=o wK bU
abbrev YE:=b YD aO
abbrev YF:=my 6 71 36
abbrev YG:=my 13 71 36
abbrev qiC:=l X8 X9
abbrev YH:=my 7 71 27
abbrev qiD:=c YH (c YH YH)
abbrev qiE:=d (l X8 qiC) qiD
abbrev qiF:=m qiE qiE
abbrev qiG:=D 6 qiF qiF
abbrev YI:=C 12 qiG qiG
abbrev YJ:=B 155 (B 110 (F 40 (C 24 (C 12 (E 6 qhP Yr) Ys) qhQ) (C 24 (C 8 qhR qhR) qhQ)) (B 55 qh6 qh6)) (B 75 (F 48 (C 24 (c (d (E 4 (D 2 YB YB) (B 2 qh8 qh8)) (c qiA qiA)) Yk) YC) (C 24 YC YC)) (F 48 (C 24 (c (c (d (d (l (my 3 71 35) (m (my 3 71 59) (j Ar (f YE YE)))) (c YF (c YF YF))) (c YG (c YG YG))) IA) (c IA IA)) YI) (C 24 YI YI)))
abbrev YK:=my 18 35 16
abbrev qiH:=c YK (c YK YK)
abbrev qiI:=c qiH qiH
abbrev YL:=my 9 35 16
abbrev qiJ:=c YL (c YL YL)
abbrev qiK:=c qiJ qiJ
abbrev qiL:=i m0 qY
abbrev qiM:=m Ad (m Ad (m Ad (b (b qiL nB) F4)))
abbrev qiN:=my 3 35 21
abbrev qiO:=c qiN qiN
abbrev YM:=my 17 35 18
abbrev YN:=my 20 35 16
abbrev qiP:=c YN (c YN YN)
abbrev qiQ:=i (c (d (d (e (h hC r5) h9) (e qiO qiO)) (c VY p5T)) (c YM (c YM YM))) (c qiP qiP)
abbrev qiR:=A 6 (F 9 (c qiI qiI) (D 9 (e qiK qiK) (m (k qiM qiM) (c (d Ic qgF) (c Xo Xp))))) (m qiQ qiQ)
abbrev YO:=my 18 36 17
abbrev qiS:=c YO (c YO YO)
abbrev YP:=my 9 36 17
abbrev qiT:=c YP (c YP YP)
abbrev sA:=g e8 v6
abbrev As:=my 2 18 15
abbrev qiU:=l As r5
abbrev qiV:=c g7 g7
abbrev qiW:=m (i yV (i sA sA)) (d (e qiU (e qiV qiV)) (c Ez Ez))
abbrev qiX:=my 6 36 19
abbrev qiY:=my 2 18 6
abbrev YQ:=my 11 36 17
abbrev qiZ:=c YQ (c YQ YQ)
abbrev YR:=my 22 36 17
abbrev qi0:=c YR (c YR YR)
abbrev YS:=i f1 f5
abbrev qi1:=b (c EB EB) c0
abbrev IC:=b qi1 qf2
abbrev qi2:=d Iw Iw
abbrev qi3:=e x3 x3
abbrev YT:=z c0 qi3
abbrev YU:=i It It
abbrev qi4:=i YT (c YU YU)
abbrev qi5:=b (c qi2 qi2) qi4
abbrev kF:=e nW c9
abbrev qi6:=my 4 36 18
abbrev qi7:=c qi6 qi6
abbrev ID:=b Fv (e yX yX)
abbrev qi8:=n cM p3K
abbrev qi9:=i qi8 qi8
abbrev qjA:=g (g (b yW kF) (e qi7 qi7)) (b (g (g nW kF) (d ID ID)) (c qi9 qi9))
abbrev qjB:=my 3 36 11
abbrev IE:=c eL x3
abbrev YV:=b IE IE
abbrev YW:=e xF YV
abbrev qjC:=B 6 (h (F 6 (c qiS qiS) (s (c qiT qiT) (h qiW qiW))) (i (g (m qiX (m qiX (l (b (e qiY qiY) c9) (f (j mJ (o x1 bY)) (E 1 (my 2 18 13) Al))))) (c qiZ qiZ)) (c qi0 qi0))) (h (i (d (e (c (b (b YS nB) F4) IC) (c IC IC)) qi5) qjA) (F 3 qjA (d (g (c (d (f q4 YE) (c qjB qjB)) IC) (q YW YW)) qi5)))
abbrev qjD:=l bH nO
abbrev qjE:=h EO (F 3 qK qjD)
abbrev YX:=h Tt (m xF qjE)
abbrev qjF:=c (k YX YX) GM
abbrev qjG:=g y7 (g dY (d GP GP))
abbrev YY:=T 1 l1 j0
abbrev qjH:=my 6 35 9
abbrev qjI:=g y7 GP
abbrev qjJ:=c y7 nG
abbrev qjK:=m dY YX
abbrev qjL:=b vS vS
abbrev qjM:=c qjL qjL
abbrev qjN:=c vS vS
abbrev YZ:=my 6 18 10
abbrev IF:=e VI VI
abbrev qjO:=h (d qjM qjM) (F 3 (i qjN qjN) (e (m YZ (m YZ (m YZ (l DM (l DM (l DM h0)))))) (b IF IF)))
abbrev IG:=m p3 EW
abbrev iB:=c j9 bX
abbrev sB:=g bK yX
abbrev qjP:=i gF gF
abbrev qjQ:=o sB qjP
abbrev Y0:=g jZ Ez
abbrev IH:=z ID (g Y0 (g Y0 (e Y0 ID)))
abbrev qjR:=c El GK
abbrev qjS:=c (h qjR (F 3 bY yC)) qi1
abbrev qjT:=i rA rA
abbrev Y1:=my 19 36 15
abbrev qjU:=i (i (d (b XS Vs) (b h7 h7)) (i qjT qjT)) (c Y1 (c Y1 Y1))
abbrev Y2:=b (q cM cM) (b cM cM)
abbrev qjV:=mz 4 18 3
abbrev qjW:=g g7 (g g7 (c qjV qeA))
abbrev Y3:=b nL nL
abbrev qjX:=b qjW Y3
abbrev qjY:=C 21 (A 9 (i (D 6 qjF qjF) (c qjG qjG)) (F 6 (g (c (d (p YY (v YY YY)) (c qjH qjH)) p2A) (e GM GM)) (D 6 (e qjI qjI) (B 6 (d qjJ qjJ) (k qjK qjK))))) (B 9 (s (h qjO qjO) (h (b (d (o (e (i IG iB) IE) YT) (c qjQ qjQ)) IH) (h IH (i (e qjS YW) qi4)))) (h (m qjU qjU) (F 3 (i IH IH) (k (e (d Y2 Y2) (e (my 6 36 18) (b YV YV))) (e (c qhO qjX) Ie)))))
abbrev qjZ:=A 84 (C 30 (B 15 qiR qiR) (B 15 qjC qjC)) (B 42 qjY qjY)
abbrev Y4:=my 9 71 27
abbrev qj0:=c Y4 (c Y4 Y4)
abbrev Y5:=d (B 9 (my 9 71 50) (y X7 qhH)) qj0
abbrev qj1:=B 9 Y5 Y5
abbrev Y6:=d X9 qhI
abbrev Y7:=my 11 71 27
abbrev qj2:=d Y6 (c Y7 (c Y7 Y7))
abbrev qj3:=s qj1 (m qj2 qj2)
abbrev qj4:=d qiC qiD
abbrev qj5:=C 12 qj1 (s (m Y6 Y6) (m qj4 qj4))
abbrev qj6:=y Y5 (y qj0 qhJ)
abbrev qj7:=B 14 qj6 qj6
abbrev qj8:=B 28 qj7 qj7
abbrev qj9:=A 112 (F 60 (B 24 qj3 qj3) (B 30 qj5 qj5)) (F 56 qj8 qj8)
abbrev qkA:=B 220 qj9 qj9
abbrev qkB:=F 1168 (F 700 (D 350 (B 125 saD (F 80 (C 40 (c (g (d (w (my 5 71 45) (l (f Hg (b Yd aZ)) (j Ye XG))) (c Yf (c Yf Yf))) (d qhG qhG)) (c Yk Yk)) Yn) (C 40 Yn Yn))) YJ) (D 350 YJ YJ)) (D 880 (B 144 qjZ qjZ) (B 440 qkA qkA))
lemma swK:Aug 71 307 375 10884 0 0 0:=E 10494 (A 200 (B 168 (C 11 (B 11 (mz 35 187 20) (A 7 (A 4 (c qd0 qd0) qd8) (h qd8 (F 3 qd3 (d (d (c Ic (b (c qd9 qd9) qeB)) (c qeC qeC)) (c Xp Xp)))))) (A 5 (A 6 (i Xr Xr) (F 6 Xr (k qeL qeL))) (b (i (d (d (b (n (w nV qeN) (e Xw (c Xx Xx))) (e Xy (c qeO qeO))) Ie) Xz) (d Xz Xz)) (c XA (c qeQ qeQ))))) (A 84 (F 42 (C 21 XD XD) (C 21 (C 12 (E 6 (m XE (m XE Ig)) Ag) r6) (C 9 r6 (Y 180 6 3 Ag (U (m XE XC)))))) (F 45 (C 16 (C 12 (B 11 Ih (B 11 Ih (B 11 Ih (B 11 Ih (A 11 (b qeU (b qeV qeV)) (A 11 (i qeW qeW) qeX)))))) r6) (C 8 qeY qeY)) (C 24 XD (C 12 r6 r6))))) (A 100 qfE qfE)) (F 5326 (F 2584 qgT qgT) (F 2663 qkB qkB))
abbrev qkC:=b wL aA
abbrev iC:=n a5 cJ
abbrev II:=f iC iC
abbrev gL:=q rB bB
abbrev At:=T 1 aM gL
abbrev qkD:=f (b zT aZ) (f aZ At)
abbrev qkE:=my 4 36 9
abbrev qkF:=my 4 19 9
abbrev qkG:=b (c qkE qkE) (b yY (c qkF qkF))
abbrev Y8:=mz 2 36 1
abbrev qkH:=e Y8 Y8
abbrev qkI:=j cF (j bW yI)
abbrev Au:=x (my 2 73 38) (j (g Il qkH) (x (my 2 37 20) qkI))
abbrev qkJ:=B 2 Au Au
abbrev qkK:=D 4 qkJ qkJ
abbrev qkL:=my 6 73 35
abbrev qkM:=d (j qkH qkI) (c qkL qkL)
abbrev qkN:=B 2 qkM qkM
abbrev qkO:=B 4 qkN qkN
abbrev qkP:=my 10 73 35
abbrev qkQ:=d Au (c qkP qkP)
abbrev qkR:=B 2 qkQ qkQ
abbrev qkS:=B 4 qkR qkR
abbrev qkT:=my 13 73 35
abbrev qkU:=c qkT qkT
abbrev qkV:=p Au Au
abbrev qkW:=u qkV qkV
abbrev qkX:=C 16 (c qkU qkU) (B 8 qkW qkW)
abbrev qkY:=B 16 qkX qkX
abbrev qkZ:=my 14 73 35
abbrev Y9:=my 6 18 18
abbrev qk0:=mz 6 18 6
abbrev qk1:=c Y9 qk0
abbrev n0:=c (my 4 18 18) (mz 4 18 4)
abbrev qk2:=j n0 (v Yd Yd)
abbrev Za:=b v3 aO
abbrev qk3:=f wG wG
abbrev d1:=e dA dA
abbrev qk4:=b qk3 d1
abbrev qk5:=C 14 (c qkZ qkZ) (A 7 (u (b (b Em lH) qk1) (p qk2 qk2)) (d (u (b Za aY) (p qk4 qk4)) (b (o fB Ab) qdO)))
abbrev qk6:=B 14 qk5 qk5
abbrev qk7:=my 29 73 35
abbrev qk8:=c qk7 qk7
abbrev qk9:=c qk8 qk8
abbrev qlA:=d (B 28 qk6 qk6) (c qk9 qk9)
abbrev Zb:=mz 9 14 9
abbrev IJ:=mz 6 14 3
abbrev kG:=c IJ IJ
abbrev IK:=d aB kG
abbrev qlB:=my 14 18 9
abbrev qlC:=my 14 37 19
abbrev Av:=b (b (i (c Zb Zb) IK) (c qlB qlB)) (c qlC qlC)
abbrev Zc:=b bW aM
abbrev IL:=mz 4 10 2
abbrev IM:=c IL IL
abbrev Zd:=my 6 10 7
abbrev dB:=my 3 10 5
abbrev Ze:=c dB dB
abbrev Zf:=d (b cZ bL) Ze
abbrev qlD:=my 2 37 18
abbrev qlE:=b Yw Yw
abbrev Aw:=h bT e2
abbrev qlF:=h aO Aw
abbrev qlG:=h qlE (h dR qlF)
abbrev qlH:=l (b Ir (e qlD qlD)) qlG
abbrev qlI:=m qlH qlH
abbrev sC:=B 21 Av (B 21 Av (C 12 (m (h (l (b Zc Zc) (f (f XH XH) (b pPU IM))) (h F4 (h nB (i Vt f5)))) (h qjX (h Y3 (h nL (m Zd Zf))))) (D 6 qlI qlI)))
abbrev Zg:=C 21 sC sC
abbrev qlJ:=d bW bW
abbrev qlK:=d qlJ qlJ
abbrev Zh:=b qK e9
abbrev qlL:=my 15 18 12
abbrev IN:=d jS jS
abbrev IP:=h dX yQ
abbrev qlM:=mz 9 15 6
abbrev Ax:=d dS Fn
abbrev IQ:=g aH Ax
abbrev IR:=g aH IQ
abbrev Ay:=g aH IR
abbrev IT:=c qlM Ay
abbrev qlN:=c (k IN (l DG IP)) IT
abbrev qlO:=B 6 (c (i (i pSZ qlK) (g e1 (d Zh Zh))) (c qlL qlL)) (F 3 qlN qlN)
abbrev Zi:=my 9 37 22
abbrev qlP:=c Zi (c Zi Zi)
abbrev Zj:=c j7 j7
abbrev sD:=g aX DF
abbrev Zk:=O 1 sD sD
abbrev Zl:=O 3 (r b7 b7) qeE
abbrev qlQ:=S 5 vN Zl
abbrev qlR:=G 5 vN qlQ
abbrev IU:=my 4 18 9
abbrev qlS:=f (c IU Eu) (b pJ3 nD)
abbrev qlT:=r qlS qlS
abbrev qlU:=G 5 aK jW
abbrev qlV:=H 5 bQ qlU
abbrev qlW:=my 5 37 22
abbrev qlX:=c qlW qlW
abbrev qlY:=A 18 (A 9 qlO qlO) (D 9 (B 9 qlP (A 9 (b Zj Zj) (A 9 Zj (F 9 (e i3 i3) (F 5 (O 2 Zk Zk) qlR))))) (D 5 (p qlT qlT) (e (c (A 5 (b pD pD) (A 5 pD qlV)) (b p43 (b jT jT))) (c qlX qlX))))
abbrev Zm:=e mP a7
abbrev qlZ:=b lR Zm
abbrev ql0:=b qlZ qlZ
abbrev sE:=b f0 b8
abbrev ql1:=h bV sE
abbrev ql2:=h (b ql0 ql0) (t (my 3 37 22) (h aC ql1))
abbrev Az:=mz 9 9 6
abbrev IV:=X 27 0 0 Az (V Gw)
abbrev Zn:=my 2 9 7
abbrev Zo:=e Zn q8
abbrev IW:=c eG jG
abbrev Zp:=c eG IW
abbrev ql3:=g wS Zp
abbrev ql4:=e IW IW
abbrev Zq:=mz 5 9 4
abbrev kH:=my 3 5 3
abbrev ql5:=t kH fW
abbrev Zr:=b ql5 bN
abbrev ql6:=l dB Zr
abbrev IX:=g dB hU
abbrev Zs:=C 9 (k ql2 ql2) (A 6 (b (o (k aV (g (m eG e3) aV)) IV) (b IV IV)) (h (i (F 3 (e Zo Zo) ql3) (d ql4 (c Zq mD))) (h IV (d ql6 IX))))
abbrev ql7:=B 15 Zs Zs
abbrev ql8:=C 66 Zg (C 45 sC (B 30 Zs ql7))
abbrev Zt:=F 216 (C 114 (B 42 Zg Zg) (D 72 (D 21 sC sC) (D 36 qlY qlY))) (B 108 ql8 ql8)
abbrev ql9:=mz 18 34 8
abbrev qmA:=mz 9 34 4
abbrev qmB:=mz 6 34 2
abbrev qmC:=my 34 37 16
abbrev qmD:=b (i (c ql9 ql9) (d (c qmA qmA) (d aJ (c qmB qmB)))) (c qmC qmC)
abbrev qmE:=b TE (c (my 4 10 4) (b i8 qK))
abbrev iD:=g dA gG
abbrev IY:=f (b qmE (e hN hN)) (b qmE (e iD iD))
abbrev Zu:=p IY IY
abbrev kI:=W 0 dN eM
abbrev IZ:=W 0 lS x4
abbrev qmF:=g nY (o kI (O 0 IZ IZ))
abbrev qmG:=b qmF qmF
abbrev Zv:=my 6 10 4
abbrev qmH:=G 3 cL (S 3 cL (l cL nO))
abbrev qmI:=y Zu (k IY (h (b qmG qmG) (h Y3 (h nL (m Zv qmH)))))
abbrev qmJ:=B 17 qmD (B 17 qmD (C 9 (u Zu Zu) qmI))
abbrev qmK:=B 17 qmJ qmJ
abbrev qmL:=B 34 qmK qmK
abbrev cI:=o aE cA
abbrev fN:=b cA cI
abbrev Zw:=e fN fN
abbrev qmM:=d Zw Zw
abbrev Zx:=d qmM qmM
abbrev qmN:=mz 17 29 17
abbrev qmO:=c qmN (my 17 29 29)
abbrev qmP:=c qmN (c qmO qmO)
abbrev qmQ:=b qmP qmP
abbrev I0:=mz 9 29 5
abbrev qmR:=c I0 I0
abbrev qmS:=c qmR qmR
abbrev Zy:=c qmS qmS
abbrev qmT:=g I0 (e Zy Zy)
abbrev I1:=b qmT qmT
abbrev qmU:=e I1 I1
abbrev I2:=my 29 37 21
abbrev qmV:=c I2 I2
abbrev qmW:=c qmV qmV
abbrev Zz:=c qmW qmW
abbrev qmX:=c I2 (c Zz Zz)
abbrev qmY:=i qmX qmX
abbrev qmZ:=B 136 (B 414 (F 112 (C 64 (D 16 (B 16 (B 16 (d (E 7 (ml 2 73 0 45 51 0) (u (j (b qkC dR) (j (b e5 bE) (j i6 II))) (p qkD qkD))) (d qkG qkG)) (C 8 qkK qkK)) (D 8 qkO qkO)) (D 8 qkS qkS)) (B 32 qkY qkY)) (B 56 qlA qlA)) Zt) (i (D 68 qmL qmL) (i (e (c (c (c (mz 34 58 34) (g fN (d Zx Zx))) (d qmQ qmQ)) (d I1 I1)) (e qmU qmU)) (c qmY qmY)))
abbrev qm0:=my 4 37 18
abbrev qm1:=b qhS (c qm0 qm0)
abbrev qm2:=x qm1 (D 2 qm1 IY)
abbrev qm3:=p qm2 qm2
abbrev qm4:=u qm3 qm3
abbrev qm5:=C 8 qm4 qm4
abbrev qm6:=mz 6 58 4
abbrev qm7:=mz 9 58 5
abbrev qm8:=mz 18 58 10
abbrev qm9:=mz 37 58 21
abbrev qnA:=i (d (d (d fN (c qm6 qm6)) (c qm7 qm7)) (c qm8 qm8)) (c qm9 qm9)
abbrev qnB:=c qnA qnA
abbrev qnC:=i (B 16 qm5 qm5) (c qnB qnB)
abbrev qnD:=B 414 (B 32 qnC qnC) Zt
abbrev ZA:=D 21 (c Av Av) (B 21 Av sC)
abbrev qnE:=D 21 ZA ZA
abbrev I3:=d bK bK
abbrev I4:=g aL I3
abbrev qnF:=b I4 I4
abbrev AA:=b e9 e9
abbrev qnG:=f f8 pL0
abbrev AB:=mz 5 15 4
abbrev sF:=c AB r3
abbrev qnH:=g (c qnG h8) (c AB sF)
abbrev n1:=mz 3 15 2
abbrev qnI:=c mT n1
abbrev I5:=x bS (r d9 d9)
abbrev I6:=i m0 cE
abbrev qnJ:=y qnI (h (i I5 cE) I6)
abbrev qnK:=c (my 9 15 10) qlM
abbrev ZB:=my 2 15 10
abbrev dC:=q hO aI
abbrev ZC:=d dC dC
abbrev ZD:=g i0 Wn
abbrev AC:=d b6 Hw
abbrev qnL:=i ZD AC
abbrev iE:=e n1 aS
abbrev sG:=q cD fD
abbrev AD:=T 0 jN sG
abbrev qnM:=mz 9 18 3
abbrev qnN:=c qnM qnM
abbrev qnO:=my 3 19 6
abbrev qnP:=h (i f6 zZ) (i Vt d4)
abbrev ZE:=k (c qnO qnO) qnP
abbrev qnQ:=b b7 a4
abbrev ZF:=T 1 aM qnQ
abbrev ZG:=f aZ ZF
abbrev qnR:=my 5 37 10
abbrev qnS:=d (v ZG ZG) (c qnR qnR)
abbrev ZH:=B 2 qnS qnS
abbrev I7:=my 5 15 9
abbrev kJ:=mz 5 15 3
abbrev qnT:=g aH Fn
abbrev I8:=my 5 15 6
abbrev ZI:=c I8 I8
abbrev I9:=g qnT (e qnT (e I8 (c ZI ZI)))
abbrev qnU:=i (E 10 (w I7 (w I7 zQ)) (D 10 kJ (w zQ zQ))) I9
abbrev Ja:=mz 10 15 5
abbrev sH:=d dS Fo
abbrev qnV:=my 6 37 18
abbrev qnW:=b qf3 (c qnV qnV)
abbrev qnX:=k qnW (d qlG qnW)
abbrev qnY:=m qnX qnX
abbrev ZJ:=B 6 qnY qnY
abbrev qnZ:=mz 18 18 8
abbrev qn0:=mz 9 18 4
abbrev qn1:=mz 6 18 2
abbrev qn2:=my 18 37 16
abbrev qn3:=b (i (c qnZ qnZ) (d (c qn0 qn0) (d aC (c qn1 qn1)))) (c qn2 qn2)
abbrev qn4:=B 9 qn3 (B 9 qn3 qmI)
abbrev qn5:=B 9 qn4 qn4
abbrev qn6:=D 18 qn5 qn5
abbrev qn7:=mz 9 29 9
abbrev qn8:=my 9 29 29
abbrev qn9:=c qn7 qn8
abbrev qoA:=c qn7 qn9
abbrev qoB:=b qoA qoA
abbrev qoC:=c qoB qoB
abbrev qoD:=e I0 Zy
abbrev Jb:=b qoD qoD
abbrev qoE:=e Jb Jb
abbrev qoF:=c I2 Zz
abbrev qoG:=i qoF qoF
abbrev qoH:=i (C 36 qn6 qn6) (i (e (c (c (g fN Zx) (d qoC qoC)) (d Jb Jb)) (e qoE qoE)) (c qoG qoG))
abbrev saY:=B 486 (B 72 (F 108 (C 81 qnE (E 60 ZA (B 30 ql7 (A 15 (B 10 (j (k (c qnF qnF) (d (t IU (m Eu qiU)) (c AA AA))) (F 1 qnH qnH)) (c (A 5 (i qnJ qnK) (i qnJ (g ZB (d ZC ZC)))) (b (i qnL qnL) (i (e iE iE) (g iE (g iE (e AD iE))))))) (D 8 (B 4 (m (my 9 37 18) (h qnN ZE)) ZH) (B 4 ZH ZH)))))) (C 66 qnE (E 24 (B 12 (b (A 15 qnU qnU) (b (i I9 I9) (i I9 (c Ja (c sH sH))))) ZJ) (D 12 ZJ ZJ)))) qoH) (B 414 qoH Zt)
abbrev n2:=c (my 4 5 5) (mz 4 5 4)
abbrev Jc:=b w2 n2
abbrev qoI:=mz 4 17 2
abbrev Jd:=c qoI qoI
abbrev qoJ:=b (f hM Jc) Jd
abbrev ZK:=b Vf Vf
abbrev qoK:=d (f (r FR FR) qoJ) ZK
abbrev sI:=b wY aM
abbrev sJ:=b sI sI
abbrev qoL:=b FR sJ
abbrev qoM:=e sI sI
abbrev ZL:=o i3 w0
abbrev qoN:=i ZL ZL
abbrev qoO:=my 8 18 9
abbrev qoP:=mr 2 18
abbrev qoQ:=p (c qoO qoO) (p (c IU IU) (d (r qoP qoP) dR))
abbrev qoR:=F 2 qoN qoQ
abbrev qoS:=i EA EA
abbrev qoT:=n aL qoS
abbrev Je:=q iY bD
abbrev ZM:=d Je Je
abbrev qoU:=mz 8 9 4
abbrev qoV:=c qoU qoU
abbrev qoW:=mz 4 9 2
abbrev fO:=c qoW qoW
abbrev sK:=A 9 (k (h qoK qoK) (d (f (r qoL qoL) (b qoJ (b qoM qoM))) (b ZK ZK))) (A 5 (j qoR qoR) (h (F 2 (i qoT qoT) qoQ) (H 3 qoN (k (b (d ZM ZM) qoV) (k (b ZM fO) p3Q)))))
abbrev qoX:=b pV1 aP
abbrev kK:=c (mz 3 34 3) (my 3 34 34)
abbrev ZN:=b hW hW
abbrev ZO:=b pM1 aP
abbrev qoY:=f kK Ak
abbrev Jf:=j (b (b qoX kK) (b ZN ZN)) (f (b ZO kK) qoY)
abbrev qoZ:=t Jf Jf
abbrev qo0:=s qoZ qoZ
abbrev Jg:=C 15 qo0 (E 12 Jf qo0)
abbrev qo1:=B 18 sK sK
abbrev qo2:=B 36 qo1 qo1
abbrev qo3:=B 27 Jg Jg
abbrev qo4:=B 108 Jg (B 54 qo3 qo3)
abbrev ZP:=my 57 273 241
abbrev qo5:=b (q l1 bF) sJ
abbrev Jh:=b jL jL
abbrev ZQ:=f Jh Ap
abbrev qo6:=f (b (b l6 sJ) qo5) (f qo5 ZQ)
abbrev ZR:=p qo6 qo6
abbrev ZS:=u Jf ZR
abbrev ZT:=C 7 ZS ZS
abbrev qo7:=B 57 ZP (B 57 ZP (C 29 (C 14 ZT ZT) (C 15 ZT (C 8 ZS (u ZR ZR)))))
abbrev qo8:=B 57 qo7 (B 57 ZP qo7)
abbrev ZU:=B 228 (C 270 (D 144 (B 81 sK (B 63 sK (B 45 sK (B 27 sK Jg)))) (B 72 qo2 qo2)) (D 135 qo4 qo4)) (B 114 qo8 qo8)
abbrev Ji:=my 3 273 137
abbrev qo9:=E 6 hI (t hI hI)
abbrev Jj:=e aC aC
abbrev sL:=g aC Jj
abbrev ZV:=e aJ aJ
abbrev Jk:=g aJ ZV
abbrev iF:=b aJ pO8
abbrev ZW:=e iF iF
abbrev AE:=g iF ZW
abbrev ZX:=E 9 Ji (b (b (b (b (G 9 aR (G 9 aR qo9)) sL) Jk) AE) (b AE AE))
abbrev qpA:=D 18 ZX (B 9 ZX ZX)
abbrev qpB:=D 27 qpA qpA
abbrev qpC:=t p7 p7
abbrev ZY:=g iF (d ZW ZW)
abbrev ZZ:=b (b (b (b (E 12 p7 (s qpC qpC)) (g aC (d Jj Jj))) (g aJ (d ZV ZV))) ZY) (b ZY ZY)
abbrev Z0:=E 15 Ji ZZ
abbrev qpD:=mz 2 136 1
abbrev qpE:=mz 2 68 1
abbrev Z1:=x (my 2 273 137) (j (e qpD qpD) (j (e qpE qpE) (j mL (b pPC cF))))
abbrev qpF:=b pO7 aJ
abbrev iG:=e aB aB
abbrev Z2:=d iG iG
abbrev Z3:=r gH gH
abbrev sM:=A 4 jP (F 2 Z3 Z3)
abbrev qpG:=F 14 sM (C 7 sM sM)
abbrev Z4:=g aJ (d Jk Jk)
abbrev Z5:=g iF (d AE AE)
abbrev Z6:=E 21 Ji (b (b (b (H 21 (g aB Z2) (G 21 aB (G 21 aB qpG))) Z4) Z5) (b Z5 Z5))
abbrev Z7:=C 117 (C 54 qpB qpB) (C 72 (B 30 Z0 (B 15 Z0 Z0)) (E 63 (B 9 (my 9 273 137) (y (D 2 Z1 Z1) (t Z1 (t Ji (b (b qpF iF) (b iF iF)))))) (B 42 Z6 (B 21 Z6 Z6))))
abbrev Z8:=b Ql Ql
abbrev Z9:=my 3 69 34
abbrev qpH:=b pM pM
abbrev paA:=my 5 137 68
abbrev qpI:=b qpG (i Z2 Z2)
abbrev paB:=g aJ (d Z4 Z4)
abbrev qpJ:=b aJ aJ
abbrev AF:=b qpJ iF
abbrev qpK:=g AF (e AF AF)
abbrev qpL:=g AF (d qpK qpK)
abbrev Jl:=my 5 273 224
abbrev Jm:=b mI mI
abbrev qpM:=b Jm Jm
abbrev qpN:=f mI j2
abbrev qpO:=b hX aP
abbrev n3:=b rF rF
abbrev qpP:=b qpO n3
abbrev sN:=f aP GH
abbrev paC:=f n3 sN
abbrev qpQ:=D 5 Jl (w Jl (w Jl (w Jl (k (f (b (b p1 Jm) qpM) (f qpM (f Jm qpN))) (j (b qpP (b n3 n3)) (f qpP paC))))))
abbrev Jn:=Y 9 0 0 aZ (U nW)
abbrev paD:=d aZ Jn
abbrev paE:=c GJ GJ
abbrev qpR:=e paE paE
abbrev qpS:=e qpR qpR
abbrev paF:=mz 9 9 9
abbrev sO:=c paF (a 0 paF paF)
abbrev qpT:=b sO sO
abbrev Jo:=c qpT qpT
abbrev qpU:=my 9 35 35
abbrev qpV:=c qpU (c (mz 9 35 9) qpU)
abbrev qpW:=c qpV qpV
abbrev qpX:=h F1 x7
abbrev qpY:=my 9 17 17
abbrev qpZ:=mz 9 17 9
abbrev qp0:=c qpZ qpY
abbrev sP:=c qpY qp0
abbrev qp1:=i sP sP
abbrev qp2:=i (d (e (B 9 (mz 6 18 4) (E 6 h0 (h qpX qpX))) qpS) Jo) (c qp1 qp1)
abbrev Jp:=b sP sP
abbrev qp3:=b Jp Jp
abbrev Jq:=G 3 aR FD
abbrev AG:=i b6 rW
abbrev qp4:=A 9 (c qp3 qp3) (A 9 (c Jp Jp) (A 9 (c sP sP) (c (s qhU (h Jq Jq)) (i AG AG))))
abbrev paG:=c wW wW
abbrev paH:=b vZ b6
abbrev paI:=c V0 V0
abbrev qp5:=e paI paI
abbrev qp6:=f (g pV (e paG paG)) (b (g Tu paH) (g V1 qp5))
abbrev kL:=e hD eZ
abbrev qp7:=O 0 a1 wE
abbrev AH:=z kL qp7
abbrev paJ:=c SC SC
abbrev qp8:=g qD (e paJ paJ)
abbrev qp9:=o AH qp8
abbrev qqA:=mz 3 36 1
abbrev qqB:=c qqA qqA
abbrev kM:=my 3 15 5
abbrev gM:=mz 3 15 1
abbrev qqC:=c gM gM
abbrev d2:=e gM qqC
abbrev qqD:=g kM d2
abbrev qqE:=g pWG (n cJ qqD)
abbrev AI:=my 2 5 3
abbrev AJ:=g AI d7
abbrev sQ:=my 3 21 7
abbrev sR:=mz 3 21 1
abbrev paK:=c sR sR
abbrev paL:=b (b kL xX) rT
abbrev paM:=b paL paL
abbrev qqF:=b paM paM
abbrev paN:=b (e PS Fx) rT
abbrev qqG:=c (mr 3 35) (my 3 35 12)
abbrev Jr:=e Wl p7T
abbrev Js:=b Jr Jr
abbrev Jt:=b Js Js
abbrev qqH:=b bN j4
abbrev qqI:=b qqH qqH
abbrev qqJ:=b Jt (b qqI qqI)
abbrev qqK:=h aP h0
abbrev qqL:=h qqJ (h Jt (h Js (m (my 3 35 31) qqK)))
abbrev paO:=E 6 (f qqF (f (b paN paN) (f paL qqG))) (k qqL qqL)
abbrev paP:=f qqF (c (mr 3 137) (my 3 137 46))
abbrev AK:=i f1 f6
abbrev paQ:=my 6 17 17
abbrev qqM:=b (b AK lH) (c paQ (mz 6 17 6))
abbrev paR:=i sO sO
abbrev paS:=b paR paR
abbrev qqN:=C 9 (x paP (r paP paP)) (h (s qqJ (A 6 (d Jt Jt) (B 6 (my 6 68 66) (h qqM qqM)))) (b (b (b (z e3 sO) paR) paS) (b paS paS)))
abbrev sbG:=B 395 (B 225 Z7 Z7) (B 170 Z7 (B 95 (C 45 (C 15 (E 15 (b (b Z8 Z8) (b Z8 (e Z9 (c Z9 Z9)))) ZZ) (C 15 (b (b qpH qpH) (c paA (c paA paA))) ZZ)) (b (b (b (G 45 cI (E 42 (b DN aC) (C 21 qpI qpI))) paB) (b paB paB)) (g AF (d qpL qpL)))) (C 49 (C 36 (D 5 qpQ qpQ) (A 18 (A 18 (b (i (d (e paD qpS) Jo) (d Jo Jo)) (d qpW qpW)) (A 9 qp2 qp2)) (C 9 qp4 qp4))) (B 24 (C 14 (C 7 (E 4 (ml 3 273 0 532 96 0) (j (f qp6 qp6) (j (b (b qp9 qp9) (g (my 3 36 12) (e qqB qqB))) (b (f qqE qqE) (b (n AJ qp8) (g sQ (e paK paK))))))) paO) (C 7 paO paO)) (C 12 qqN qqN)))))
abbrev qqO:=b hC hC
abbrev qqP:=b qqO qqO
abbrev qqQ:=i cO pN
abbrev qqR:=my 3 10 0
abbrev qqS:=d aA (c qqR qqR)
abbrev qqT:=f PT (b (i qqQ cN) qqS)
abbrev qqU:=e eE bH
abbrev qqV:=b a6 aA
abbrev paT:=b fZ qqV
abbrev qqW:=b h4 h4
abbrev paU:=b (b jM jM) eQ
abbrev paV:=my 5 137 34
abbrev qqX:=h (l (e (my 3 136 79) (b (b aJ Gp) qqP)) (m (my 6 136 56) (f (f qqT qqT) (b (f PT (b (i qqU cN) qqS)) (b (b P7 P7) EP))))) (d (e (j (b ZO paT) (f ZO Ak)) (b (b paT qqW) paU)) (c paV (c paV paV)))
abbrev qqY:=b Jh Jh
abbrev Ju:=b (b QH mL) qqY
abbrev AL:=b xU bO
abbrev qqZ:=b AL AL
abbrev Jv:=f bF j2
abbrev paW:=f qqZ Jv
abbrev AM:=f Ju (f qqY paW)
abbrev qq0:=D 2 AM AM
abbrev qq1:=b p0W aJ
abbrev paX:=b hJ dZ
abbrev qq2:=f aJ paX
abbrev kN:=j (b qq1 qqP) (f qq1 qq2)
abbrev paY:=l AM kN
abbrev paZ:=y qq0 paY
abbrev qq3:=C 19 (s qqX qqX) (B 19 (my 19 273 158) (C 10 paZ (y paY paY)))
abbrev qq4:=B 31 qq3 qq3
abbrev pa0:=C 9 paZ paZ
abbrev qq5:=my 2 136 12
abbrev qq6:=my 2 68 6
abbrev qq7:=my 2 34 1
abbrev qq8:=my 2 17 2
abbrev qq9:=my 2 12 0
abbrev qrA:=b cL (e qq9 qq9)
abbrev Jw:=b (e qq8 qq8) qrA
abbrev qrB:=b (e qq5 qq5) (b (e qq6 qq6) (b (e qq7 qq7) Jw))
abbrev Jx:=l qrB kN
abbrev qrC:=k kN kN
abbrev qrD:=C 15 pa0 (C 12 (l qrB Jx) (s qrC qrC))
abbrev qrE:=B 33 qrD qrD
abbrev qrF:=B 66 qrE qrE
abbrev pa1:=B 132 qrF qrF
abbrev pa2:=t kN kN
abbrev qrG:=E 6 kN pa2
abbrev AN:=E 18 kN (C 9 qrG qrG)
abbrev Jy:=C 21 AN AN
abbrev qrH:=B 84 Jy (B 42 Jy Jy)
abbrev pa3:=v Ju Ju
abbrev qrI:=p Ju pa3
abbrev pa4:=b hJ aP
abbrev Jz:=b XO dR
abbrev AO:=b cK b0
abbrev qrJ:=j (b pa4 kK) (j Jz (j AO XP))
abbrev qrK:=f qqZ zM
abbrev qrL:=f (b pXP Jh) qrK
abbrev JA:=d cH cH
abbrev JB:=n aF E5
abbrev pa5:=o d5 JB
abbrev qrM:=c (mz 7 17 7) (my 7 17 17)
abbrev qrN:=b g5 H0
abbrev pa6:=b (b qrN qrN) (c (mz 7 35 7) (my 7 35 35))
abbrev qrO:=A 7 (u qrI (p pa3 pa3)) (d (u qrJ (p qrL qrL)) (b (b (b (o JA pa5) qrM) (c (mz 7 34 7) (my 7 34 34))) pa6))
abbrev qrP:=my 14 68 62
abbrev qrQ:=my 14 17 17
abbrev pa7:=mz 8 14 7
abbrev qrR:=my 14 34 34
abbrev qrS:=my 14 137 126
abbrev qrT:=b (b (c qrP qrP) (b (b (c qrQ qrQ) (i (c pa7 pa7) IK)) (c qrR qrR))) (c qrS qrS)
abbrev qrU:=B 21 qrO AN
abbrev qrV:=D 70 (B 21 qrO (B 21 qrT (B 21 qrT AN))) (B 35 qrU qrU)
abbrev qrW:=D 462 (B 264 (B 62 qq4 qq4) pa1) (D 210 (B 126 qrH qrH) (D 105 qrV qrV))
abbrev qrX:=s pa2 pa2
abbrev AP:=C 45 Jy (C 24 AN (C 12 qrX qrX))
abbrev qrY:=mz 2 58 2
abbrev qrZ:=mz 11 58 11
abbrev qr0:=mz 18 58 17
abbrev qr1:=mz 34 58 31
abbrev qr2:=my 58 68 62
abbrev qr3:=my 58 137 126
abbrev qr4:=B 87 (b (b (i (d (d (g qrY (g qrY fN)) (c qrZ qrZ)) (c qr0 qr0)) (c qr1 qr1)) (c qr2 qr2)) (c qr3 qr3)) AP
abbrev JC:=n aF HK
abbrev AQ:=c (my 4 14 14) (mz 4 14 4)
abbrev qr5:=F 2 (i JC JC) (p AQ (d WO rZ))
abbrev qr6:=d (j qr5 qr5) (b (i Aa (d r3 r3)) (c (mz 15 18 15) (my 15 18 18)))
abbrev qr7:=mr 2 29
abbrev pa8:=my 6 29 29
abbrev qr8:=c pa8 (mz 6 29 6)
abbrev fP:=mz 2 29 1
abbrev kO:=b Ur dS
abbrev pa9:=g fP kO
abbrev pbA:=g fP pa9
abbrev qr9:=d (d (r qr7 qr7) qr8) (g fP (g fP (g fP (g fP (g fP pbA)))))
abbrev pbB:=b pbA pbA
abbrev pbC:=b f0 a6
abbrev sS:=c (mz 3 30 3) (my 3 30 30)
abbrev pbD:=k (j qr9 qr9) (k (c (my 8 58 58) (mz 8 58 8)) (k pbB (k (e (mz 2 58 1) (my 2 58 29)) (b (b pbC a3) sS))))
abbrev qsA:=F 7 pbD pbD
abbrev qsB:=h Jz qqK
abbrev pbE:=f l6 Jv
abbrev AR:=c (mz 3 35 3) (my 3 35 35)
abbrev qsC:=b n3 AR
abbrev qsD:=d qsC qsC
abbrev qsE:=b Gx Gx
abbrev qsF:=b Gx aZ
abbrev sT:=b qsE qsF
abbrev qsG:=d qsB (d sT sT)
abbrev qsH:=i Aa (d dS qdI)
abbrev pbF:=A 29 (A 14 (F 7 (F 4 qr6 qr6) pbD) qsA) (A 15 qsA (s (C 9 (d pa6 pa6) (p (u qsB (p pbE pbE)) (d pbE qsD))) (d (k qsG qsG) (b (b qsH qsH) (c (mz 15 35 15) (my 15 35 35))))))
abbrev qsI:=B 87 pbF AP
abbrev qsJ:=B 58 pbF pbF
abbrev qsK:=B 18 pa0 pa0
abbrev qsL:=my 4 273 158
abbrev qsM:=p AM AM
abbrev qsN:=u qsM qsM
abbrev qsO:=E 16 qsL (B 8 qsN qsN)
abbrev pbG:=d bU (n eZ fH)
abbrev pbH:=mz 3 5 1
abbrev pbI:=c pbH pbH
abbrev sU:=e pbH pbI
abbrev qsP:=z (n a1 sU) (a 0 vO pHI)
abbrev qsQ:=o (c p5 pbG) qsP
abbrev qsR:=b qsQ qsQ
abbrev qsS:=b qsR qsR
abbrev qsT:=my 3 137 104
abbrev qsU:=c qsT qsT
abbrev pbJ:=b AO AO
abbrev qsV:=b kK eQ
abbrev qsW:=h qrI (d qrJ (b (b pbJ pbJ) qsV))
abbrev qsX:=my 6 136 124
abbrev qsY:=my 6 8 7
abbrev qsZ:=my 6 34 34
abbrev qs0:=my 6 69 64
abbrev pbK:=C 58 (B 72 (my 18 273 158) (B 36 qsK qsK)) (E 26 (B 16 qsO qsO) (B 21 (v (B 4 qsL qq0) (f (b qsS qsS) (g (r (my 3 137 48) (f paM (f paN qqG))) (e qsU qsU)))) (E 15 qsW (E 15 (b (c qsX qsX) (b (b (b (b (c qsY qsY) c0) (c paQ paQ)) (c qsZ qsZ)) (c qs0 qs0))) (D 9 qsW (D 6 Jx (m Jx Jx)))))))
lemma swL:Aug 73 273 343 9950 0 0 0:=F 6643 (A 1745 (O 781 qmZ qmZ) (O 789 (B 478 qnD qnD) saY)) (B 3575 (C 1586 (C 741 ZU ZU) (C 845 ZU sbG)) (C 1768 (C 957 qrW (B 493 (B 290 (B 87 AP qr4) (B 145 qsI qsI)) (B 261 (B 116 qsJ qsJ) (B 174 qr4 (B 87 AP AP))))) (C 918 qrW (D 528 (B 260 pbK (B 130 pbK pbK)) (B 264 pa1 pa1)))))
abbrev pbL:=b gF gF
abbrev JD:=my 11 18 9
abbrev qs1:=c JD (c JD JD)
abbrev qs2:=g eL Fv
abbrev qs3:=g eL qs2
abbrev qs4:=e (c (d h0 (b sA sA)) (b RG RG)) (b qs3 qs3)
abbrev JE:=g a9 kC
abbrev pbM:=d kC kC
abbrev qs5:=g a9 pbM
abbrev pbN:=my 5 18 7
abbrev qs6:=c pbN (c pbN pbN)
abbrev qs7:=my 15 18 9
abbrev qs8:=i (d AA AA) (c qs7 qs7)
abbrev qs9:=mz 9 11 6
abbrev JF:=g a9 z9
abbrev pbO:=g a9 JF
abbrev AS:=g a9 pbO
abbrev qtA:=c qs9 (c qs9 AS)
abbrev JG:=e nC nC
abbrev qtB:=e JG JG
abbrev qtC:=F 3 (i qtA qtA) (d (e (h mJ (h p2 EW)) (b v6 v6)) (e qtB qtB))
abbrev pbP:=A 9 (B 6 (i (g (m nZ (m nZ (l As (l As (l fL r5))))) (e nZ (e paD (e pbL pbL)))) (c JD (c qs1 qs1))) (F 3 qs4 qs4)) (B 6 (c (F 3 (c (my 11 18 13) (o JE (i qs5 qs5))) (g r5 (d qs6 qs6))) (c qs8 qs8)) (m qtC qtC))
abbrev sV:=e b8 b8
abbrev qtD:=c (my 5 7 6) xL
abbrev qtE:=z (i (n dU Ee) sV) (e qtD qtD)
abbrev qtF:=c nN (X 36 0 0 nN (V Am))
abbrev qtG:=F 3 cN qjD
abbrev qtH:=c nZ Yy
abbrev qtI:=d qtH qtH
abbrev qtJ:=mr 2 11
abbrev pbQ:=g a9 JE
abbrev qtK:=g a9 pbQ
abbrev pbR:=g a9 qtK
abbrev qtL:=c (g qtJ pbR) (n dL (i SM SM))
abbrev qtM:=c xW xW
abbrev qtN:=e qtM qtM
abbrev qtO:=c (F 1 qtL qtL) (i qtN qtN)
abbrev sW:=mz 4 10 3
abbrev qtP:=c sW sW
abbrev JH:=e qtP qtP
abbrev JI:=e Sj Sj
abbrev qtQ:=d eI eI
abbrev JJ:=my 5 10 3
abbrev qtR:=c JJ JJ
abbrev qtS:=g qtQ (c (g (my 2 10 8) (b pUU cN)) qtR)
abbrev qtT:=c j9 iB
abbrev qtU:=i vG qtT
abbrev qtV:=F 3 (i (n vF (e JH JH)) (z JI qtS)) (d qjS (b qtU qtU))
abbrev qtW:=m qtV qtV
abbrev qtX:=D 21 pbP (A 12 (O 4 (m (d (f qtE qtE) (i qtF qtF)) (g qjE (c qtI qtI))) (O 2 qtO qtO)) (B 6 qtW qtW))
abbrev JK:=b pI pI
abbrev JL:=i VX VX
abbrev qtY:=mz 5 6 2
abbrev JM:=c qtY qtY
abbrev JN:=c bX bX
abbrev qtZ:=O 0 JN JN
abbrev qt0:=O 1 (g JK JL) (z (o d0 JM) qtZ)
abbrev qt1:=b qF fM
abbrev qt2:=i ZD ZD
abbrev gN:=g aB iG
abbrev qt3:=c l2 l3
abbrev AT:=b qt3 qt3
abbrev qt4:=e gN (e AT AT)
abbrev qt5:=c VK VK
abbrev qt6:=i eA eA
abbrev qt7:=i (F 1 Uy (n d9 Hq)) (n cG (i qt6 qt6))
abbrev qt8:=F 2 (i qt5 qt5) (B 1 qt7 qt7)
abbrev qt9:=n PU g4
abbrev quA:=o Jc (i qt9 qt9)
abbrev quB:=e hP pO3
abbrev JO:=mr 4 6
abbrev sX:=my 4 6 2
abbrev quC:=c sX sX
abbrev quD:=G 1 eM (c JO quC)
abbrev AU:=n pJ DX
abbrev quE:=e AU AU
abbrev quF:=o quD (i quE quE)
abbrev quG:=B 1 quF quF
abbrev quH:=F 4 (e (B 1 quA quA) (n TH (O 0 quB quB))) (D 2 quG quG)
abbrev quI:=G 5 aK XY
abbrev quJ:=m nY v3
abbrev JP:=my 13 18 7
abbrev quK:=c JP JP
abbrev quL:=c JP (c quK quK)
abbrev quM:=mz 9 11 5
abbrev quN:=c quM quM
abbrev quO:=c quN quN
abbrev quP:=c quO quO
abbrev quQ:=O 0 quP quP
abbrev quR:=G 5 bQ (S 5 bQ Zl)
abbrev quS:=c U2 U2
abbrev quT:=c XT XT
abbrev quU:=c quT quT
abbrev quV:=e quU quU
abbrev quW:=e (i (E 5 Gl (D 5 q6 (G 5 vN quR))) (e quS quS)) (i quV quV)
abbrev quX:=c S7 S7
abbrev quY:=c quX quX
abbrev quZ:=O 0 quY quY
abbrev AV:=b eH eH
abbrev qu0:=mz 10 45 8
abbrev pbS:=c Az Az
abbrev qu1:=d b6 b6
abbrev pbT:=i qu1 qu1
abbrev qu2:=b (b (c Az pbS) pbT) (b pbT pbT)
abbrev qu3:=d (d (b (q aV AV) (b AV AV)) (c (my 10 45 36) (c qu0 qu0))) (d qu2 qu2)
abbrev qu4:=my 2 45 27
abbrev qu5:=my 9 14 7
abbrev qu6:=c (my 12 14 14) (mz 12 14 12)
abbrev qu7:=c (my 14 24 24) (mz 14 24 14)
abbrev qu8:=c (mz 15 45 13) (g qu4 (b (i (c qu5 qu5) qu6) qu7))
abbrev qu9:=c kM kM
abbrev n4:=e kM qu9
abbrev JQ:=g gM n4
abbrev pbU:=g gM JQ
abbrev qvA:=d d2 d2
abbrev qvB:=d qvA qvA
abbrev qvC:=mz 5 45 4
abbrev pbV:=c qvC qvC
abbrev JR:=mz 2 24 1
abbrev eR:=e JR JR
abbrev AW:=b (q aM b9) eR
abbrev pbW:=d AW AW
abbrev n5:=mz 6 15 1
abbrev qvD:=c QS QS
abbrev qvE:=e qvD qvD
abbrev JS:=mz 8 9 7
abbrev qvF:=c JS (c JS JS)
abbrev qvG:=b qvF qvF
abbrev qvH:=c n5 (c n5 n5)
abbrev qvI:=e qvH qvH
abbrev qvJ:=d qvI qvI
abbrev qvK:=b (n n5 (n n5 (n n5 (d (e sL (e qvE qvE)) (c qvG qvG))))) (i qvJ qvJ)
abbrev sY:=mz 4 7 3
abbrev pbX:=c sY sY
abbrev AX:=c sY pbX
abbrev qvL:=e AX AX
abbrev JT:=d (c WH WH) aB
abbrev JU:=mz 4 17 3
abbrev JV:=c JU JU
abbrev qvM:=c JU JV
abbrev pbY:=b (b qvL (c JT JT)) (b (n vV (O 0 lL lL)) (e qvM qvM))
abbrev qvN:=e (b (o cP c7) (c (mz 5 24 5) (my 5 24 24))) (c pbV pbV)
abbrev qvO:=e pbY pbY
abbrev pbZ:=d qvK (d qvO qvO)
abbrev JW:=my 5 45 21
abbrev qvP:=my 5 22 11
abbrev qvQ:=my 5 6 5
abbrev qvR:=w qvQ qlR
abbrev sZ:=mz 5 15 2
abbrev qvS:=c sZ sZ
abbrev pb0:=c qvS qvS
abbrev pb1:=A 5 (e qvP (c Iu Iu)) (b (G 5 c6 qvR) (e sZ pb0))
abbrev qvT:=E 5 JW (E 5 JW pb1)
abbrev pb2:=c qvP Iu
abbrev AY:=b dV dV
abbrev pb3:=e a7 a7
abbrev AZ:=c cS cS
abbrev kP:=e fE AZ
abbrev JX:=g d9 bH
abbrev qvU:=G 4 kP (t JX (G 3 wE lT))
abbrev pb4:=c (mz 5 14 5) (my 5 14 14)
abbrev qvV:=b qG pb4
abbrev pb5:=mz 5 23 2
abbrev qvW:=c pb5 pb5
abbrev qvX:=g (A 5 pb2 (A 5 AY (H 5 pb3 qvU))) (b (c (my 5 22 19) (c qvV qvV)) (e pb5 (c qvW qvW)))
abbrev JY:=D 5 qvX qvX
abbrev qvY:=D 10 (D 5 qvT qvT) JY
abbrev pb6:=n a7 AY
abbrev qvZ:=d pb6 pb6
abbrev qv0:=b (k (G 2 Hk (G 2 dK Qe)) (o Wq (e i5 i5))) qvZ
abbrev pb7:=C 20 qvY (D 10 JY JY)
abbrev A0:=my 5 124 103
abbrev aQ:=e aH aH
abbrev qv1:=T 1 aQ (b b7 b9)
abbrev dD:=mz 2 31 1
abbrev dE:=e dD dD
abbrev qv2:=mz 2 62 1
abbrev qv3:=e qv2 qv2
abbrev pb8:=b (q qv1 dE) qv3
abbrev s0:=mz 6 15 3
abbrev JZ:=i f1 cE
abbrev pb9:=b JZ mN
abbrev A1:=mz 6 31 3
abbrev A2:=c A1 A1
abbrev qv4:=b (h (c s0 s0) pb9) A2
abbrev J0:=q j3 aM
abbrev qv5:=q J0 aN
abbrev qv6:=q qv5 dE
abbrev qv7:=g fA bB
abbrev pcA:=b qv7 aA
abbrev J1:=b pcA aU
abbrev J2:=b gH bE
abbrev A3:=b J2 aD
abbrev fQ:=c (mz 3 31 3) (my 3 31 31)
abbrev pcB:=b A3 fQ
abbrev kQ:=b DK DK
abbrev qv8:=b (b (b Uj zF) (b kQ kQ)) (c (mz 5 62 5) (my 5 62 62))
abbrev pcC:=q aQ aN
abbrev pcD:=q pcC pcC
abbrev qv9:=ml 2 3 0 3 2 0
abbrev J3:=e a5 qv9
abbrev qwA:=o J3 b8
abbrev kR:=b aS aU
abbrev qwB:=b kR kR
abbrev qwC:=C 7 (E 9 (c A0 (c A0 A0)) (B 9 (my 6 124 70) (B 6 (x pb8 (r pb8 pb8)) (h qv4 qv4)))) (D 2 (w A0 (c (k (f qv6 qv6) (f (f J1 J1) pcB)) qv8)) (c (v (b (b qv5 dE) pcD) (b (b (b (b qwA a6) aD) fQ) qwB)) (c A0 qv8)))
abbrev qwD:=my 3 19 11
abbrev qwE:=b GD hU
abbrev qwF:=c D9 D9
abbrev qwG:=e qwF qwF
abbrev qwH:=i qwG qwG
abbrev pcE:=my 5 11 0
abbrev qwI:=b qwH (c pcE (c pcE pcE))
abbrev qwJ:=d (l qwD qwE) (d qwI qwI)
abbrev A4:=mz 3 19 2
abbrev qwK:=b gF p64
abbrev qwL:=g iD qwK
abbrev qwM:=b qwJ (g A4 (d qwL qwL))
abbrev s1:=b iD iD
abbrev qwN:=e s1 s1
abbrev qwO:=d qwN qwN
abbrev qwP:=my 3 20 10
abbrev J4:=f kF (g (mr 2 20) (c qwP qwP))
abbrev qwQ:=v J4 J4
abbrev qwR:=u (m qwM qwM) (B 4 (d qwO qwO) (B 4 (my 16 38 19) (p qwQ qwQ)))
abbrev qwS:=F 10 qwR qwR
abbrev qwT:=my 2 10 0
abbrev qwU:=e qwT qwT
abbrev A5:=b cV qwU
abbrev J5:=n aK Fk
abbrev qwV:=g A5 (g A5 J5)
abbrev qwW:=mz 6 10 1
abbrev qwX:=c qwW qwW
abbrev qwY:=d aA qwX
abbrev qwZ:=my 7 9 3
abbrev qw0:=mz 9 20 3
abbrev pcF:=mz 9 15 2
abbrev J6:=d eH eH
abbrev qw1:=c nY nY
abbrev qw2:=e qw1 qw1
abbrev qw3:=n aL IK
abbrev pcG:=mz 9 15 3
abbrev qw4:=c pcG (c pcG pcG)
abbrev qw5:=b (c (my 9 15 8) qw3) qw4
abbrev qw6:=e eG cM
abbrev qw7:=d qw6 qw6
abbrev qw8:=i qw7 qw7
abbrev qw9:=b qw8 qw8
abbrev qxA:=e (B 6 (b (b qwV qwV) (b (g (ml 2 12 0 3 11 0) (g (b aE p1I) (g qX Hh))) (b qwY qwY))) (h (m (my 9 31 12) (b (i qF (c qwZ qwZ)) (c qw0 qw0))) (h (c pcF (c pcF pcF)) (i (G 3 hL (S 3 hL (l hL (z e2 J6)))) (d qw2 qw2))))) (b (c qw5 qw5) (c qw9 qw9))
abbrev A6:=n aK Ao
abbrev J7:=c kJ kJ
abbrev qxB:=c kJ J7
abbrev qxC:=r qG (n fE nJ)
abbrev qxD:=j (e A6 qxB) (f qxC qxC)
abbrev qxE:=D 2 qxD qxD
abbrev qxF:=e kJ (c J7 J7)
abbrev iH:=my 6 10 5
abbrev s2:=mz 5 5 5
abbrev pcH:=a 0 s2 s2
abbrev s3:=c s2 (c pcH pcH)
abbrev qxG:=g Fa (n dV s3)
abbrev qxH:=A 5 (c (my 10 15 9) (e qxF qxF)) (i (E 5 iH (E 5 iH (D 5 iH (w iH (w iH (E 5 nE (h Zk IG))))))) (O 0 qxG qxG))
abbrev qxI:=D 10 (A 4 qxE qxE) (A 5 qxH qxH)
abbrev qxJ:=D 36 (A 6 qxA qxA) (A 18 qxI qxI)
abbrev J8:=b d6 bL
abbrev pcI:=H 3 Hb (d J8 jD)
abbrev qxK:=l e1 pcI
abbrev qxL:=my 10 15 6
abbrev qxM:=mz 15 19 6
abbrev J9:=my 15 38 19
abbrev qxN:=c J9 J9
abbrev qxO:=c J9 qxN
abbrev qxP:=my 2 4 0
abbrev qxQ:=n (e qxP qxP) bQ
abbrev pcJ:=mz 6 12 3
abbrev qxR:=o cN (c pcJ (my 6 12 6))
abbrev qxS:=i (o HK (n (ml 2 7 0 5 5 0) (i qxQ qxQ))) (d qxR qxR)
abbrev pcK:=my 3 38 21
abbrev qxT:=t pcK (b r5 bI)
abbrev pcL:=my 12 38 17
abbrev pcM:=c pcL pcL
abbrev qxU:=c sB sB
abbrev pcN:=z pI pY9
abbrev pcO:=g PV bX
abbrev pcP:=c (z vK quC) pcO
abbrev A7:=z pcN pcP
abbrev qxV:=e A7 A7
abbrev qxW:=i (i qxU qxU) (i qxV qxV)
abbrev pcQ:=c JJ qtR
abbrev A8:=c eP eA
abbrev s4:=n cS A8
abbrev pcR:=n cS s4
abbrev qxX:=g xZ pcR
abbrev qxY:=b pHJ (i qxX qxX)
abbrev qxZ:=e (h qs2 (e Zf (e pcQ pcQ))) (c qxY qxY)
abbrev A9:=mz 6 10 3
abbrev Ka:=c A9 A9
abbrev gO:=b cP aB
abbrev Kb:=d gO gO
abbrev qx0:=my 6 19 15
abbrev dF:=d gG GG
abbrev qx1:=my 3 19 10
abbrev qx2:=c qx1 qx1
abbrev qx3:=e qx2 qx2
abbrev qx4:=t (c (b (b rK Ka) Kb) (b (c qx0 qx0) dF)) (e (t (my 3 38 29) qxT) (b qx3 qx3))
abbrev qx5:=m fT xY
abbrev qx6:=g kH nU
abbrev qx7:=my 4 6 5
abbrev qx8:=c EB Wv
abbrev Ba:=c fB fB
abbrev qx9:=my 8 9 5
abbrev qyA:=c qx9 qx9
abbrev qyB:=i (n w7 Ba) (c qyA qyA)
abbrev Kc:=e cS AZ
abbrev qyC:=O 0 Kc Kc
abbrev Bb:=e bE bE
abbrev pcS:=c iH iH
abbrev pcT:=c pcS pcS
abbrev qyD:=O 0 (c (g Aw (i qyC qyC)) (d Bb Bb)) (e pcT pcT)
abbrev qyE:=O 6 (O 0 (O 0 (e (z qx5 (O 0 qx6 qx6)) EZ) (e qx8 qx8)) (c qyB qyB)) (O 3 qyD qyD)
abbrev qyF:=B 36 (k (c (c (b (i qxK (c qxL qxL)) (c qxM qxM)) qxN) (c J9 (c qxO qxO))) (c (m (b qxS qxS) (d (l pcK qxT) (c pcL pcM))) (b qxW qxW))) (C 18 (D 12 (h qxZ qxZ) (D 6 qx4 qx4)) (A 9 qyE qyE))
abbrev qyG:=F 42 qyF qyF
abbrev qyH:=my 2 62 26
abbrev kS:=b dS pJU
abbrev Kd:=my 2 32 16
abbrev pcU:=f mF mF
abbrev qyI:=c (mz 3 62 3) (my 3 62 62)
abbrev pcV:=b (b yQ aG) aU
abbrev pcW:=E 5 (b (e qyH qyH) (b kS (e Kd Kd))) (k (j qv3 (j dE (T 2 aN pcU))) (h qyI (h fQ pcV)))
abbrev pcX:=w pcW pcW
abbrev pcY:=mz 4 31 3
abbrev qyJ:=c pcY (c pcY pcY)
abbrev qyK:=e Qc DB
abbrev s5:=T 1 aQ qyK
abbrev qyL:=f s5 qv1
abbrev qyM:=D 2 qyL qyL
abbrev qyN:=mz 4 30 3
abbrev n6:=q aQ aQ
abbrev pcZ:=c qyN (d n6 n6)
abbrev dG:=e bV xA
abbrev qyO:=b gE dG
abbrev Bc:=b dG dG
abbrev Ke:=O 0 fC fC
abbrev qyP:=Z 10 0 0 (V (U lN)) (U Ke)
abbrev qyQ:=n g8 qyP
abbrev eS:=b Ke Ke
abbrev pc0:=q qyQ eS
abbrev Kf:=c g8 fC
abbrev Bd:=Z 8 0 2 (V (U lN)) (U (O 1 Kf Kf))
abbrev qyR:=b eE bA
abbrev qyS:=T 1 aQ qyR
abbrev pc1:=T 0 aQ p9
abbrev Kg:=b qyS pc1
abbrev qyT:=b dC bJ
abbrev pc2:=f Kg (f qyT (q qyR aN))
abbrev qyU:=b dU b0
abbrev qyV:=b qyU aD
abbrev qyW:=b bP aC
abbrev Be:=o aE bC
abbrev qyX:=b Be aC
abbrev Kh:=f a8 Qt
abbrev iI:=my 4 9 3
abbrev pc3:=mz 4 12 3
abbrev qyY:=c pc3 pc3
abbrev qyZ:=e qyY qyY
abbrev pc4:=F 2 aE g0
abbrev Ki:=O 4 w7 (D 2 pc4 pc4)
abbrev qy0:=F 4 Ki Ki
abbrev qy1:=G 12 iI (G 12 iI (G 12 iI (C 12 qyZ (H 8 Ki qy0))))
abbrev qy2:=mz 9 31 6
abbrev qy3:=c qy2 qy2
abbrev qy4:=mz 9 64 6
abbrev qy5:=c qy4 qy4
abbrev qy6:=E 20 pcW (D 10 pcX pcX)
abbrev pc5:=my 3 19 14
abbrev qy7:=e i6 i6
abbrev Kj:=G 3 gK rC
abbrev pc6:=my 5 19 5
abbrev pc7:=c pc6 (c pc6 pc6)
abbrev kT:=e yR dQ
abbrev Kk:=n r4 kT
abbrev Bf:=T 0 pJ pJ
abbrev qy8:=d (b Kk (b Bf Bf)) pc7
abbrev qy9:=F 2 (d (l pc5 (h qy7 (H 3 lR Kj))) (d pc7 pc7)) (v qy8 qy8)
abbrev qzA:=my 3 38 28
abbrev pc8:=h e5 (b fW bL)
abbrev Kl:=b aO aA
abbrev pc9:=b pc8 Kl
abbrev qzB:=b Sh GX
abbrev qzC:=c pc5 pc5
abbrev qzD:=e qzC qzC
abbrev Km:=d qzD qzD
abbrev qzE:=d Km Km
abbrev Bg:=b aG bC
abbrev qzF:=my 6 8 0
abbrev pdA:=g aH Fo
abbrev qzG:=c bR bR
abbrev qzH:=my 13 15 6
abbrev qzI:=i pB (c qzH qzH)
abbrev qzJ:=z (g wX i5) (n mH pcP)
abbrev qzK:=my 10 16 1
abbrev qzL:=c qzK qzK
abbrev qzM:=i (F 1 qzJ qzJ) (c qzL qzL)
abbrev qzN:=u (b (c (k (d Bg Bg) (d pc8 (b (c qzF qzF) z9))) (n aH (i pdA pdA))) (c qzI qzI)) (j qzM qzM)
abbrev pdB:=my 7 63 51
abbrev qzO:=c pdB pdB
abbrev qzP:=b (b cZ a2) aU
abbrev s6:=n P0 xU
abbrev qzQ:=q s6 aM
abbrev n7:=T 1 aQ qzQ
abbrev qzR:=f n7 (q qzQ aN)
abbrev qzS:=u (h kR qzP) (p qzR qzR)
abbrev qzT:=i z0 z0
abbrev pdC:=c (mz 7 32 7) (my 7 32 32)
abbrev qzU:=B 7 pdB (c qzS (b (b (n aF qzT) TP) pdC))
abbrev Kn:=my 7 31 31
abbrev qzV:=c Kn Kn
abbrev pdD:=my 7 8 5
abbrev qzW:=c pdD pdD
abbrev qzX:=c pdD (c qzW qzW)
abbrev qzY:=b qzX qzX
abbrev qzZ:=C 7 (D 7 (c qzO qzO) qzU) (e qzU (b (c Kn (c qzV qzV)) (b qzY qzY)))
abbrev Ko:=b cI f2
abbrev Kp:=c (mz 3 32 3) (my 3 32 32)
abbrev Bh:=c DH DH
abbrev qz0:=b (b (n d9 vP) mN) Bh
abbrev qz1:=b gI bI
abbrev Kq:=d Ai a6
abbrev pdE:=b xE xE
abbrev qz2:=y (b Ko (b (b dX gB) Kp)) (h (f qz0 qz0) (h (d qz1 qz1) (b (b Kq eD) pdE)))
abbrev Kr:=c Zb (my 9 14 14)
abbrev qz3:=o UW Kr
abbrev pdF:=g dA (g dA dF)
abbrev qz4:=i (k dF qz3) (d pdF pdF)
abbrev qz5:=d gG (d dF dF)
abbrev Ks:=mr 2 19
abbrev Kt:=c (my 4 13 13) (mz 4 13 4)
abbrev qz6:=b (F 2 HI HI) Kt
abbrev Ku:=d GG GG
abbrev qz7:=d gG (d Ku Ku)
abbrev Kv:=q Kk fJ
abbrev qz8:=f iE Kv
abbrev qz9:=n r4 Bf
abbrev Kw:=h (f qz8 (T 1 iE Kv)) (j qz8 (f (b qz9 fJ) Kv))
abbrev qAA:=E 10 Kw (D 5 Kw Kw)
abbrev qAB:=b sU sU
abbrev pdG:=b Zm qAB
abbrev qAC:=f (e pdG (e kM qqC)) (B 1 vR (o (z f4 EE) (b pcO pcO)))
abbrev pdH:=my 3 63 52
abbrev qAD:=g i4 b9
abbrev qAE:=g jZ cF
abbrev qAF:=mz 2 32 1
abbrev pdI:=e qAF qAF
abbrev Bi:=g fA cV
abbrev Kx:=c nV nV
abbrev qAG:=i sV sV
abbrev qAH:=c kH kH
abbrev pdJ:=e qAH qAH
abbrev pdK:=i pdJ pdJ
abbrev qAI:=b (b (n Bi (a 0 nV Kx)) qAG) (b pdK pdK)
abbrev qAJ:=G 3 gK Kj
abbrev Ky:=e aG aG
abbrev qAK:=h (f qAI qAI) (l pdH (h (e kR kR) (b (b qAJ Ky) RQ)))
abbrev qAL:=my 9 125 25
abbrev qAM:=c qAL qAL
abbrev qAN:=c qAM qAM
abbrev qAO:=n g8 (Z 10 0 0 (U (V (U fC))) (V (U fC)))
abbrev pdL:=c sW (d c8 c8)
abbrev qAP:=e sW pdL
abbrev Bj:=b eS eS
abbrev n8:=e fT gE
abbrev qAQ:=q (n g8 n8) eS
abbrev pdM:=mz 4 8 3
abbrev Kz:=c pdM pdM
abbrev qAR:=v l4 l4
abbrev pdN:=T 2 eS (D 2 Kz qAR)
abbrev pdO:=T 2 aQ pcU
abbrev qAS:=e pbX pbX
abbrev qAT:=q qAS qAS
abbrev qAU:=j dC (f l4 l4)
abbrev KA:=mz 4 5 3
abbrev qAV:=c KA KA
abbrev qAW:=e qAV qAV
abbrev s7:=q qAW JH
abbrev qAX:=mz 4 16 3
abbrev qAY:=c qAX qAX
abbrev qAZ:=g (p qAU qAU) (b s7 (e qAY qAY))
abbrev qA0:=c sX v8
abbrev qA1:=e sX qA0
abbrev qA2:=e Kz Kz
abbrev qA3:=j (i qA1 qA1) (g qAR qA2)
abbrev qA4:=my 5 125 25
abbrev qA5:=c qA4 qA4
abbrev qA6:=c qA5 qA5
abbrev pdP:=my 3 75 20
abbrev s8:=i nP nP
abbrev KB:=c j9 zZ
abbrev qA7:=i KB KB
abbrev qA8:=b FC qA7
abbrev pdQ:=G 3 cS zG
abbrev KC:=c qvQ hB
abbrev qA9:=i KC KC
abbrev qBA:=b (l nY pdQ) qA9
abbrev qBB:=l e8 (F 3 a6 (d Ai pNL))
abbrev qBC:=my 3 38 25
abbrev s9:=my 6 38 21
abbrev Bk:=b aR bP
abbrev pdR:=my 3 38 12
abbrev qBD:=h (c (h (c (my 9 18 12) (mz 9 18 6)) (o qBB pSD)) qlP) (l (g qBC (g qBC (b (e A4 iD) (q b6 qAB)))) (m s9 (m s9 (m s9 (d (b pc8 Bk) (c pdR pdR))))))
abbrev Bl:=f (b (c (mz 4 18 1) yY) p50) (B 1 (my 4 38 19) J4)
abbrev qBE:=x Bl (r Bl Bl)
abbrev qBF:=m qBE qBE
abbrev pdS:=D 6 qBF qBF
abbrev pdT:=C 12 pdS pdS
abbrev qBG:=q (e Ks dA) d1
abbrev pdU:=v Bl Bl
abbrev pdV:=p pdU pdU
abbrev pdW:=u pdV pdV
abbrev qBH:=C 8 (u (p (w (my 5 75 55) (l (f ZG qBG) (h (b aP bI) pc9))) pdU) pdV) pdW
abbrev qBI:=B 19 qBH qBH
abbrev qBJ:=C 8 pdW pdW
abbrev qBK:=B 16 qBJ qBJ
abbrev qBL:=F 64 (B 38 qBI qBI) (B 32 qBK qBK)
abbrev sdI:=B 280 (B 205 (C 55 (C 50 (E 50 pcX (E 33 (A 9 (D 8 (b qyJ qyJ) (D 4 qyM qyM)) (D 9 (b pcZ (b qyO Bc)) (A 6 (j pc0 (T 2 eS Bd)) (T 4 (j eS Bd) (j Bd Bd))))) (B 33 (my 9 125 88) (B 24 (y (D 2 pc2 pc2) (l pc2 (j (b qyV qyW) (j qyX (f Kh Kh))))) (b (b (A 12 qy1 qy1) (c qy3 qy3)) (c qy5 qy5)))))) (C 25 qy6 qy6)) (A 28 (B 14 (F 3 (F 5 qy9 qy9) (d (d (l qzA (l qzA (g pc9 (b qzB qzB)))) (b Km Km)) (b qzE qzE))) (F 7 qzN qzN)) (C 14 qzZ qzZ))) (B 105 (C 25 (B 50 (C 15 (y qz2 qz2) (A 9 (h qz4 qz4) (A 9 (o gG (i qz5 qz5)) (i (C 9 dF (E 8 Ks (u qz6 qz6))) qz7)))) (C 20 (C 15 qAA qAA) (C 10 (E 5 Kw (h (f qAC qAC) (l (c pdH pdH) (e (h kR pcV) (b (b (n Qf qAD) qAE) (g Kd pdI)))))) (y qAK qAK)))) (B 25 (mz 38 125 14) (C 25 (d qAN qAN) (d (C 16 (A 5 (h (q (b qAO qAP) Bj) (j qAQ pdN)) (T 4 (q pc0 Bj) (j pdN pdN))) (A 8 (A 4 (g (p pdO pdO) (b qAT (e JV JV))) qAZ) (A 4 qAZ (j qA3 qA3)))) (d qA6 qA6))))) (F 48 (C 24 (C 12 (E 12 (E 9 (e pdP (c pdP pdP)) (A 6 (h (b gD gD) qA8) (h qBA qBA))) (D 6 qBD qBD)) pdS) pdT) (C 24 pdT pdT)))) (B 140 qBL qBL)
abbrev n9:=b Gt gG
abbrev qBM:=my 2 38 10
abbrev pdX:=b n9 (e qBM qBM)
abbrev qBN:=c (mz 3 37 3) (my 3 37 37)
abbrev pdY:=h qBN pc9
abbrev qBO:=l pdX (l pdX pdY)
abbrev pdZ:=a 0 rI Vs
abbrev qBP:=c Zd Zd
abbrev qBQ:=o f4 lQ
abbrev qBR:=e mK mK
abbrev qBS:=o (g qBQ (e dG (n F0 qBR))) (g sW (e JI JI))
abbrev qBT:=j (f (i pdZ pdZ) (H 1 pdZ (g (mr 4 10) (g (n eZ i7) (c qBP qBP))))) (f qBS qBS)
abbrev qBU:=c pbS pbS
abbrev qBV:=W 0 rI (e Az (c qBU qBU))
abbrev qBW:=B 1 IL (b EQ i1)
abbrev qBX:=e Ze Ze
abbrev qBY:=z aA (d qBX qBX)
abbrev qBZ:=c dF dF
abbrev qB0:=i (d qBW (n b8 pdK)) qBY
abbrev pd0:=my 10 38 21
abbrev qB1:=c pd0 (c pd0 pd0)
abbrev qB2:=b Xe Xe
abbrev KD:=j (b bF qB2) (T 2 d1 (b PN c8))
abbrev qB3:=l (x pdX KD) qBT
abbrev qB4:=k KD pdY
abbrev pd1:=d n9 n9
abbrev tA:=d n9 pd1
abbrev qB5:=my 6 38 10
abbrev qB6:=b tA (c qB5 qB5)
abbrev KE:=my 9 37 17
abbrev qB7:=my 3 18 5
abbrev qB8:=mz 9 19 3
abbrev qB9:=c KE KE
abbrev qCA:=c qB9 qB9
abbrev qCB:=c qCA qCA
abbrev qCC:=e g2 g2
abbrev qCD:=d qCC qCC
abbrev qCE:=o qCD AS
abbrev qCF:=b qlF aY
abbrev qCG:=my 6 38 16
abbrev qCH:=c qCG qCG
abbrev kU:=my 9 19 11
abbrev pd2:=c kU kU
abbrev qCI:=c kU pd2
abbrev qCJ:=c kU (c qCI qCI)
abbrev qCK:=C 21 (B 6 (k qBO qBO) (l qBT (j (f (O 0 qBV qBV) (c (i (d qBW (c JJ (g RP ER))) qBY) (g dF (e qBZ qBZ)))) (c (f qB0 qB0) (c qB1 qB1))))) (E 11 (w qB3 qB3) (B 6 (d qB4 qB6) (h (e (m KE (b (k (c qB7 qB7) (b rK rE)) (c qB8 qB8))) qCB) (l (b qCE qCE) (c (d qCF qCH) (b qCJ qCJ))))))
abbrev pd3:=d tA tA
abbrev qCL:=d pd3 pd3
abbrev qCM:=c (my 12 18 9) (mz 12 18 6)
abbrev qCN:=my 9 12 3
abbrev qCO:=h qCM (F 3 (c qCN qCN) (i (o bG x6) pcS))
abbrev Bm:=my 2 38 19
abbrev tB:=g Bm s1
abbrev KF:=O 0 pcN pcN
abbrev qCP:=b v3 aA
abbrev qCQ:=b qCP gO
abbrev qCR:=t tB (t (my 4 38 21) (t (my 3 38 26) (t (my 3 38 24) qCQ)))
abbrev qCS:=A 6 (B 6 qCL (k qCO qCO)) (s (g tB (g tB (g tB (b (b KF A7) (b A7 A7))))) (k qCR qCR))
abbrev qCT:=B 12 qCS qCS
abbrev qCU:=my 6 37 14
abbrev qCV:=d kF kF
abbrev tC:=a 0 qH dV
abbrev qCW:=i tC tC
abbrev qCX:=c Af Af
abbrev tD:=b wY bO
abbrev pd4:=c A9 iH
abbrev qCY:=my 5 38 19
abbrev qCZ:=c qCY qCY
abbrev qC0:=c qCZ qCZ
abbrev Bn:=h (c (d (T 2 cF (T 2 aM yI)) (c qCU qCU)) (b (c qCV (b sB sB)) (b (g sA (c c0 y2)) (e qCW (i qCX qCX))))) (c (l (q tD d1) (h (g As (b PW PW)) (b qmH pd4))) (e qC0 qC0))
abbrev qC1:=f (d hN hN) (b (i z6 jB) qwX)
abbrev qC2:=v qC1 qC1
abbrev qC3:=n aL yV
abbrev KG:=n aL qC3
abbrev pd5:=my 2 12 9
abbrev qC4:=b l4 bO
abbrev qC5:=T 1 cF qC4
abbrev qC6:=my 8 37 11
abbrev qC7:=c tA tA
abbrev qC8:=d qC7 qC7
abbrev Bo:=my 6 14 7
abbrev qC9:=c IJ Bo
abbrev qDA:=c (mz 6 20 3) (my 6 20 10)
abbrev qDB:=my 3 19 9
abbrev qDC:=c qDB qDB
abbrev qDD:=e qDC qDC
abbrev qDE:=d qDD qDD
abbrev qDF:=c qDE qDE
abbrev dH:=b aM c8
abbrev qDG:=e (b (b qF IM) (e dH dH)) (c tB tB)
abbrev qDH:=my 6 19 14
abbrev qDI:=q (e jU cG) bZ
abbrev pd6:=T 1 nW qDI
abbrev qDJ:=my 6 19 3
abbrev qDK:=c pcM pcM
abbrev qDL:=e yY yY
abbrev pd7:=my 4 8 6
abbrev qDM:=my 3 4 0
abbrev Bp:=e pd7 (e FH (o (c qDM qDM) bQ))
abbrev pd8:=g (c pd7 pd7) Bp
abbrev qDN:=i cX qCD
abbrev qDO:=mz 11 11 3
abbrev qDP:=my 9 38 19
abbrev qDQ:=c qDP qDP
abbrev pd9:=f (b (g p7N (e qDL qDL)) (i (z (O 0 f7 f7) pd8) (c (g rX qDN) (c qDO qDO)))) (g J4 (c qDQ qDQ))
abbrev KH:=B 1 pd9 pd9
abbrev oA:=q aV aV
abbrev qDR:=t (c UZ UZ) (c (b YS lH) (d oA oA))
abbrev qDS:=e g7 aC
abbrev qDT:=b qDS qDS
abbrev Bq:=b aV aV
abbrev qDU:=T 0 Bq Bq
abbrev qDV:=k (h qDR qDR) (t (c (my 6 36 30) (d qDT qDT)) (c (p (q j2 cF) (j n0 p3P)) (d qDU qDU)))
abbrev Br:=my 9 19 12
abbrev peA:=o cB (n aL (i xB xB))
abbrev peB:=c Br peA
abbrev peC:=c Br Br
abbrev peD:=c ZE (c peC peC)
abbrev qDW:=k bE Zf
abbrev qDX:=t (t (c (m Br ZE) peB) peD) (e (c (h y5 qDW) (c pd2 pd2)) (c kU (c kU (c kU (c kU (n aL Ix))))))
abbrev peE:=i Sa Sa
abbrev qDY:=g cG peE
abbrev qDZ:=my 9 19 9
abbrev qD0:=m (k peD peD) (c (m (my 18 19 12) (d (o qBB qDY) (c qDZ qDZ))) (d peB peB))
abbrev qD1:=F 9 qD0 qD0
abbrev qD2:=A 36 (F 18 (B 9 qDV qDV) (F 9 qDX qDX)) (F 18 qD1 qD1)
abbrev qD3:=d pd1 pd1
abbrev qD4:=my 18 38 10
abbrev peF:=y (p KD KD) qB4
abbrev qD5:=C 9 peF peF
abbrev qD6:=C 18 (b (d n9 (d qD3 qD3)) (c qD4 qD4)) qD5
abbrev qD7:=my 5 38 15
abbrev qD8:=c qD7 qD7
abbrev peG:=f (b (b DE qtS) (b pd8 PO)) (g (f yW (b (o E8 mH) pW)) (c qD8 qD8))
abbrev peH:=x peG (r peG peG)
abbrev qD9:=D 198 (D 81 (B 33 qCK qCK) (D 33 (B 24 qCT qCT) (B 18 (C 10 Bn (y Bn Bn)) (A 9 (w (B 4 qCL (p qC2 qC2)) (c (p (h qCM (F 3 KG (d (l pd5 F3) (i DR DR)))) (d (v qC5 qC5) (c qC6 qC6))) (d qC8 qC8))) (k (D 6 (g (b (o fU qC9) qDA) (b qDF qDF)) (t qDG (m (b (c qDH qDH) dF) qDG))) (c (d (x pd6 (r pd6 pd6)) (b dF (c qDJ qDJ))) (c qDK qDK))))))) (D 117 (B 72 (y (D 2 KH KH) (l KH (D 2 pd9 KH))) qD2) (B 72 (B 27 qD6 (B 9 qD6 (s peH (k peH peH)))) qD2))
abbrev qEA:=F 345 qD9 qD9
abbrev qEB:=mz 3 19 1
abbrev qEC:=c qEB qEB
abbrev peI:=my 10 37 21
abbrev qED:=c peI (c peI peI)
abbrev peJ:=my 20 37 21
abbrev peK:=my 11 37 21
abbrev peL:=d (m (my 6 37 33) (h qk1 qnP)) (c peK (c peK peK))
abbrev Bs:=q wG bA
abbrev qEE:=j n0 (v Bs Bs)
abbrev peM:=my 35 37 21
abbrev qEF:=A 6 (F 7 (d (d (b (B 2 (my 4 18 14) X4) (e qEC qEC)) qED) (c peJ (c peJ peJ))) (u peL (d (B 4 (my 8 37 33) (p qEE qEE)) qED))) (i (k peL peL) (c peM (c peM peM)))
abbrev peN:=f aJ r9
abbrev qEG:=f (b (f hX hX) XZ) peN
abbrev qEH:=mz 5 15 5
abbrev qEI:=my 5 15 15
abbrev Bt:=c qEH qEI
abbrev qEJ:=b Bt c7
abbrev peO:=b qEJ UJ
abbrev qEK:=b peO peO
abbrev qEL:=b mL X2
abbrev qEM:=h aG J8
abbrev qEN:=d (l qEL (h aJ (b qEM dZ))) peO
abbrev qEO:=m rM e2
abbrev KI:=my 7 10 5
abbrev peP:=c KI KI
abbrev peQ:=c KI peP
abbrev qEP:=o peQ (g aA (d hU hU))
abbrev peR:=my 17 19 10
abbrev peS:=mz 19 35 10
abbrev qEQ:=b (i (i (o (l jA (l jA (z qEO J6))) (X 9 0 0 (mz 9 9 8) (V zJ))) qEP) (c peR (c peR peR))) (c peS (c peS peS))
abbrev qER:=s (B 9 (mz 19 138 11) (s (d (l (my 2 138 123) qEG) qEK) (h qEN qEN))) (h qEQ qEQ)
abbrev gP:=my 7 37 22
abbrev tE:=z aF JA
abbrev qES:=n aF (b tE tE)
abbrev qET:=mz 4 22 2
abbrev peT:=d cT (c qET qET)
abbrev qEU:=h (g g7 qjW) (l qwD (h nL (l dB (l dB ql6))))
abbrev qEV:=b (o w2 fH) nD
abbrev qEW:=v qEV qEV
abbrev peU:=my 10 38 17
abbrev qEX:=my 3 38 15
abbrev qEY:=c qEX qEX
abbrev qEZ:=my 6 38 29
abbrev peV:=G 3 aR pT9
abbrev qE0:=g dA iD
abbrev qE1:=g dA (g dA qE0)
abbrev peW:=c (mz 6 19 5) qE1
abbrev qE2:=my 9 38 15
abbrev qE3:=c qE2 qE2
abbrev peX:=mr 2 38
abbrev peY:=q VU VU
abbrev qE4:=b cM peY
abbrev peZ:=f (b pbL qwK) (g (r (my 2 38 28) (e peX Bm)) (b qE4 qE4))
abbrev qE5:=my 9 37 20
abbrev qE6:=l e8 jO
abbrev qE7:=b (l e8 (l e8 qE6)) qDY
abbrev pe0:=my 7 19 9
abbrev qE8:=g nE qsP
abbrev KJ:=mz 9 9 7
abbrev qE9:=c KJ (c KJ KJ)
abbrev pe1:=mz 6 10 6
abbrev qFA:=c pe1 eK
abbrev tF:=c pe1 qFA
abbrev qFB:=g (o bN nJ) tF
abbrev qFC:=z (O 0 h7 (c KJ (c qE9 qE9))) (e qFB qFB)
abbrev pe2:=E 6 (x peZ (r peZ peZ)) (h (e (m qE5 (m qE5 (h qnN qE7))) (e KE qCB)) (g (b (g (b d6 aD) (c pe0 (c pe0 pe0))) (o h7 qE8)) (b qFC qFC)))
abbrev qFD:=E 18 (B 9 (A 7 (s (g gP (e gP (c gP (c gP (c gP (c gP (c gP (b qES peT)))))))) (D 6 (c gP (c gP gP)) (m qEU qEU))) (m (d (B 4 (my 8 38 23) (j qEW qEW)) (c peU (c peU peU))) (d (l (e qEY qEY) (m qEZ (b (b peV qA7) peW))) (c qE3 qE3)))) pe2) (D 9 pe2 pe2)
abbrev KK:=d aZ aZ
abbrev qFE:=d aZ KK
abbrev qFF:=my 6 10 10
abbrev iJ:=c qFF pe1
abbrev pe3:=my 11 37 19
abbrev qFG:=o (F 1 e6 e6) f6
abbrev qFH:=b qFG IM
abbrev qFI:=j n0 qFH
abbrev pe4:=my 5 9 0
abbrev qFJ:=c pe4 (c pe4 pe4)
abbrev qFK:=b qFJ qFJ
abbrev KL:=my 5 19 19
abbrev qFL:=c KL (c KL KL)
abbrev pe5:=d i6 i6
abbrev Bu:=n bS pe5
abbrev Bv:=my 2 20 10
abbrev qFM:=n aK GC
abbrev qFN:=i qFM qFM
abbrev Bw:=q cD eH
abbrev KM:=e Bw Bw
abbrev KN:=i Kc Kc
abbrev kV:=mz 5 7 2
abbrev Bx:=c kV kV
abbrev qFO:=n b8 (c kV Bx)
abbrev qFP:=b (H 3 (g fJ KM) (d (b lT c4) (i KN KN))) (o h7 (i qFO qFO))
abbrev KO:=A 7 (u (d (m (my 6 37 31) (h qFE (b rK iJ))) (c pe3 (c pe3 pe3))) (d (B 4 (my 8 37 31) (p qFI qFI)) (b (d qFK qFK) (d qFL qFL)))) (s (d (B 1 (my 7 38 27) (g peX (d s1 s1))) (c (my 10 38 28) (b (o p03 (i Bu Bu)) (g Bv (b qFN qFN))))) (k qFP qFP))
abbrev qFQ:=my 14 38 10
abbrev pe6:=C 18 (d pdY (b (d n9 pd3) (c qFQ qFQ))) qD5
abbrev qFR:=B 42 (B 63 KO (B 42 pe6 (B 21 pe6 pe6))) (B 28 KO (B 14 KO KO))
abbrev qFS:=D 238 (D 40 qFD qFD) (D 119 qFR qFR)
abbrev qFT:=F 318 qFS qFS
abbrev qFU:=A 636 qFT qFT
abbrev qFV:=i Hw Hw
abbrev KP:=o g6 (n gZ qFV)
abbrev qFW:=h (i KP KP) qwJ
abbrev KQ:=g h3 (e fY fY)
abbrev qFX:=O 0 KQ KQ
abbrev qFY:=F 3 (c KP KP) (F 3 (O 0 qFX qFX) (t (i KQ KQ) (e qtG pcT)))
abbrev KR:=c Hk Hk
abbrev tG:=e cO KR
abbrev qFZ:=f (c yW yW) (b (n tG (c mH mH)) (c pW pW))
abbrev qF0:=T 1 aM (e jU x5)
abbrev qF1:=my 6 19 5
abbrev qF2:=b (d qF0 (c qF1 qF1)) pdF
abbrev pe7:=E 10 (j (r qFZ qFZ) (B 1 qF2 qF2)) (D 5 Bn Bn)
abbrev qF3:=C 14 (B 12 (C 9 qB6 peF) (A 6 (m qFW qFW) (h qFY qFY))) pe7
abbrev qF4:=B 35 qF3 qF3
abbrev qF5:=B 70 qF4 qF4
abbrev qF6:=B 14 pe7 pe7
abbrev qF7:=D 28 qF6 qF6
abbrev qF8:=C 56 qF7 qF7
abbrev qF9:=D 224 (D 140 qF5 qF5) (B 112 qF8 qF8)
abbrev qGA:=O 504 qF9 qF9
abbrev qGB:=O 1008 qGA qGA
lemma swM:Aug 75 249 321 9323 0 0 0:=G 8016 (A 650 (D 336 (B 165 (A 78 (F 39 qtX (D 21 pbP (A 12 (B 4 (F 3 (f qt0 qt0) (c (d (k pH2 qt1) (d JG JG)) (i (c qt2 qt2) qt4))) (B 2 qt8 qt8)) (D 6 quH quH)))) (F 39 (D 21 pbP (A 10 (O 0 (g (i (F 6 (w (my 5 9 7) quI) (k quJ quJ)) (g rN (z i5 DS))) (c JP (c quL quL))) (O 0 quQ quQ)) (O 0 (O 5 quW quW) (O 0 quZ quZ)))) qtX)) (B 165 (c (b (i qu3 qu3) (i (d qu8 qu8) (d (b (i (g gM (g gM (g gM pbU))) (d d2 (d pbU pbU))) (i qvB qvB)) (d (c (my 5 45 36) pbV) (g (g qu4 AW) (c (mz 10 45 9) (d AW (d pbW pbW)))))))) (b (i (d qvK (g (c (d AW pbW) pbY) (e qvN qvN))) pbZ) (i pbZ pbZ))) (A 80 (F 40 (C 25 qvY (D 10 (B 10 (A 5 (d pb2 pb2) qv0) (D 5 pb1 pb1)) JY)) pb7) (F 40 pb7 pb7)))) (D 168 (B 96 (B 40 (C 16 qwC qwC) (A 20 qwS qwS)) (C 48 qxJ qxJ)) (A 84 qyG qyG))) sdI) (C 4032 (E 2604 (A 690 qEA qEA) (D 2544 (C 30 (A 15 qEF qEF) (A 15 qER qER)) (B 1272 qFU qFU))) (A 2016 qGB qGB))
abbrev qGC:=my 2 38 18
abbrev gQ:=b gG (e Bv Bv)
abbrev qGD:=c (mz 5 38 5) (my 5 38 38)
abbrev pe8:=c (mz 5 19 5) KL
abbrev qGE:=f d0 d0
abbrev qGF:=j bA qGE
abbrev pe9:=b fW cP
abbrev qGG:=b pe9 bE
abbrev qGH:=my 10 38 18
abbrev KS:=d gQ gQ
abbrev pfA:=d KS KS
abbrev pfB:=d gQ pfA
abbrev qGI:=my 20 38 18
abbrev qGJ:=c (mz 3 38 3) (my 3 38 38)
abbrev qGK:=my 6 38 18
abbrev By:=d gQ KS
abbrev qGL:=b (c qGK qGK) By
abbrev pfC:=d (h qGJ (h aY qGG)) qGL
abbrev tH:=b y0 y0
abbrev pfD:=S 1 Ft m7
abbrev Bz:=i c6 c6
abbrev qGM:=f tH (b (b (F 1 pC pfD) Bz) (b Bz Bz))
abbrev qGN:=v qGM qGM
abbrev qGO:=C 10 (d (d (E 5 (b (e qGC qGC) gQ) (A 5 qGD (A 5 pe8 (k qGF qGG)))) (b (c qGH qGH) pfB)) (b (c qGI qGI) (d pfB pfB))) (u (k pfC pfC) (p qGN qGN))
abbrev qGP:=b dU bU
abbrev gR:=f aO qGP
abbrev iK:=b Aj aA
abbrev qGQ:=f iK iK
abbrev KT:=j (f aC gR) qGQ
abbrev qGR:=my 2 19 4
abbrev qGS:=e qGR qGR
abbrev qGT:=my 2 38 7
abbrev qGU:=e qGT qGT
abbrev tI:=b (b qrA qGS) qGU
abbrev qGV:=b fL dH
abbrev KU:=b Je c8
abbrev qGW:=b KU KU
abbrev BA:=b qGV qGW
abbrev qGX:=b aC Bg
abbrev qGY:=b hE aA
abbrev pfE:=b qGY qGY
abbrev BB:=b qGX pfE
abbrev qGZ:=d KT BB
abbrev qG0:=k (d KT (g tI (e tI tI))) (k (e BA BA) qGZ)
abbrev BC:=c (mz 5 11 5) (my 5 11 11)
abbrev qG1:=d (k qk3 Za) (b xL BC)
abbrev KV:=mz 2 39 1
abbrev tJ:=g KV gQ
abbrev qG2:=g KV KS
abbrev pfF:=d By (d tJ (d qG2 qG2))
abbrev pfG:=i (d (A 10 (d qz3 (g dA (g dA (g dA qE1)))) (F 5 qG1 qG1)) pfF) (d pfF pfF)
abbrev qG3:=my 75 77 45
abbrev pfH:=c (F 13 (s qG0 qG0) pfG) (c qG3 qG3)
abbrev BD:=b jY l8
abbrev qG4:=b BD aY
abbrev BE:=b cO dQ
abbrev BF:=f aO BE
abbrev qG5:=f BF (b BE bE)
abbrev KW:=j qG4 qG5
abbrev qG6:=my 2 38 14
abbrev qG7:=my 2 19 6
abbrev qG8:=b Vk eI
abbrev qG9:=b (e qG7 qG7) qG8
abbrev pfI:=b (e qG6 qG6) qG9
abbrev pfJ:=e pfI pfI
abbrev qHA:=g pfI pfJ
abbrev qHB:=d KW qHA
abbrev pfK:=my 9 77 40
abbrev qHC:=c pfK pfK
abbrev gS:=b jY aA
abbrev kW:=b dX a2
abbrev pfL:=f BE BE
abbrev pfM:=j kW pfL
abbrev qHD:=j (b gS kW) pfM
abbrev qHE:=E 6 (my 3 77 47) (t qHD qHD)
abbrev qHF:=my 5 77 60
abbrev iL:=b bW c8
abbrev KX:=q d0 bB
abbrev KY:=b KX c8
abbrev qHG:=f iL KY
abbrev pfN:=b gR Bg
abbrev BG:=b qGP bE
abbrev qHH:=f gR BG
abbrev qHI:=w qHF (k (f (b ZF iL) qHG) (j pfN qHH))
abbrev qHJ:=w qHF qHI
abbrev qHK:=C 22 (c qHB (c pfK (c qHC qHC))) (B 10 (s qHE qHE) (y qHJ qHJ))
abbrev qHL:=C 25 qHK qHK
abbrev KZ:=my 9 77 37
abbrev qHM:=c KZ KZ
abbrev pfO:=my 3 77 65
abbrev qHN:=mz 6 10 5
abbrev qHO:=mz 10 10 7
abbrev qHP:=i (d aA (c qHN qHN)) (c qHO qHO)
abbrev qHQ:=my 10 19 13
abbrev qHR:=c qHQ qHQ
abbrev qHS:=my 10 39 26
abbrev K0:=b (b qHP qHR) (c qHS qHS)
abbrev qHT:=b gS aY
abbrev qHU:=j qHT (f BF BG)
abbrev pfP:=i eN eN
abbrev pfQ:=n cS pfP
abbrev qHV:=i jP KB
abbrev qHW:=g bV aV
abbrev oB:=c nV Kx
abbrev K1:=b oB oB
abbrev qHX:=c eL nB
abbrev pfR:=my 3 10 6
abbrev kX:=b fD fD
abbrev qHY:=b qHV (i G2 G2)
abbrev qHZ:=C 15 (D 9 (c KZ qHM) (B 9 qHM (B 9 KZ (k (t KW KW) (l pfO (t pfO (m pfO KW))))))) (B 15 (c K0 K0) (B 15 K0 (C 9 (t qHU qHU) (A 6 (b (h (g nY pfQ) qHV) (g (my 3 19 16) (b qHW K1))) (h qA8 qHY)))))
abbrev qH0:=C 24 qHZ qHZ
abbrev K2:=b gS gO
abbrev pfS:=b Kb Kb
abbrev qH1:=d K2 pfS
abbrev qH2:=d dH dH
abbrev oC:=n q1 AH
abbrev qH3:=j dG (f tG oC)
abbrev oD:=b xC En
abbrev qH4:=c oD oD
abbrev qH5:=k (B 1 qH1 qH1) (d (t (b qH2 qH2) (f qH3 (f dG (b tG gE)))) (b qH4 qH4))
abbrev pfT:=i JA JA
abbrev qH6:=d gS (b g5 pfT)
abbrev qH7:=f qH6 qH6
abbrev qH8:=u (d (b K2 (b gO gO)) (b pfS pfS)) (j qH7 qH7)
abbrev qH9:=my 9 39 19
abbrev qIA:=c qH9 qH9
abbrev K3:=b gL c8
abbrev pfU:=j iK (f y1 y1)
abbrev K4:=b jD jT
abbrev pfV:=c (mz 5 10 5) (my 5 10 10)
abbrev qIB:=my 10 20 15
abbrev qIC:=y (c qIA qIA) (c (d (l (f ZF K3) pfU) (b K4 (b jT pfV))) (b qHP (c qIB qIB)))
abbrev qID:=y qIC qIC
abbrev qIE:=F 20 (C 10 (A 5 qH5 qH5) (w qH8 qH8)) (F 10 qID qID)
abbrev qIF:=my 3 77 51
abbrev qIG:=c qIF qIF
abbrev iM:=T 1 aM KX
abbrev iN:=q bW bA
abbrev tK:=b iM iN
abbrev qIH:=ml 2 5 0 4 1 1
abbrev BH:=q KX bA
abbrev BI:=my 3 77 48
abbrev pfW:=j K2 pfM
abbrev qII:=l BI (t BI pfW)
abbrev qIJ:=c BI BI
abbrev qIK:=d qII (e qIJ qIJ)
abbrev K5:=my 5 77 48
abbrev K6:=b At tD
abbrev K7:=q gL bA
abbrev pfX:=f dH K7
abbrev pfY:=f K6 pfX
abbrev K8:=l pfY pfW
abbrev qIL:=c K5 K5
abbrev qIM:=e (w K5 (w K5 K8)) (c qIL qIL)
abbrev gT:=my 19 77 48
abbrev qIN:=D 2 pfY pfY
abbrev qIO:=y qIN K8
abbrev pfZ:=B 19 gT (B 19 gT (B 19 gT (B 19 gT (C 10 qIO (y K8 K8)))))
abbrev K9:=B 19 gT (B 19 gT pfZ)
abbrev qIP:=B 77 (B 40 qIE qIE) (C 38 (C 19 (C 10 (D 6 (u (e qIG qIG) (B 4 (ml 4 77 0 105 51 0) (j (r tK tK) (D 2 (b (b bW (b (e qIH qIH) d7)) qB2) (f iM BH))))) (m qIK qIK)) (D 5 qIM qIM)) K9) (C 19 K9 K9))
abbrev qIQ:=A 314 (F 196 (B 50 (B 25 (B 15 qGO qGO) pfH) (B 25 pfH pfH)) (B 96 (C 50 qHL qHL) (C 48 qH0 qH0))) (F 157 qIP qIP)
abbrev tL:=my 9 77 48
abbrev La:=c tL tL
abbrev qIR:=B 9 tL (B 9 tL qIO)
abbrev qIS:=D 9 (c tL (c La La)) (B 9 La (B 9 tL qIR))
abbrev qIT:=B 9 La qIR
abbrev qIU:=C 9 qIT qIT
abbrev qIV:=my 2 38 4
abbrev qIW:=b eI qwU
abbrev qIX:=b qGS qIW
abbrev pf0:=E 7 (b (e qIV qIV) qIX) (u pfW qIN)
abbrev qIY:=v K6 K6
abbrev Lb:=b wJ bC
abbrev pf1:=b iC cP
abbrev qIZ:=f II pf1
abbrev BJ:=b aA bE
abbrev qI0:=h gD (H 3 x8 G3)
abbrev tM:=mr 5 6
abbrev pf2:=e tM rR
abbrev qI1:=F 1 pf2 pf2
abbrev qI2:=j (G 3 d8 (S 3 d8 (t d8 zI))) qI1
abbrev qI3:=c d8 d8
abbrev qI4:=e tM qI3
abbrev qI5:=i bG hV
abbrev qI6:=c qI5 (i zH zH)
abbrev pf3:=c gT (c gT gT)
abbrev pf4:=c pf3 pf3
abbrev qI7:=B 19 pf3 (B 19 gT K9)
abbrev qI8:=C 19 pfZ pfZ
abbrev qI9:=my 75 77 48
abbrev pf5:=f fO (b qa3 n2)
abbrev BK:=j (f KK (f fO (b (g fA cP) iZ))) (f pf5 pf5)
abbrev qJA:=my 2 75 60
abbrev pf6:=b (b aZ dH) (b iL iL)
abbrev qJB:=g qJA (e pf6 pf6)
abbrev qJC:=k BK (l pf6 BK)
abbrev qJD:=d (l qJA BK) qJB
abbrev pf7:=k (d BK (c (my 5 75 30) (mz 5 75 2))) qJD
abbrev qJE:=s (s (d BK qJB) qJC) pf7
abbrev pf8:=g fA a7
abbrev qJF:=f c7 (f jD (o pf8 jB))
abbrev qJG:=v qJF qJF
abbrev tN:=b q8 c8
abbrev qJH:=e tN tN
abbrev Lc:=q pE c1
abbrev pf9:=b Lc bB
abbrev qJI:=e iL iL
abbrev qJJ:=g Bs (d qJI qJI)
abbrev pgA:=B 30 qI9 (F 15 qJE (C 9 pf7 (A 5 (p qJG qJG) (F 2 (i (k qJH (d ql1 Kl)) (d K4 K4)) (F 1 qJJ qJJ)))))
abbrev qJK:=B 30 pgA pgA
abbrev BL:=b bW bA
abbrev pgB:=b aZ BL
abbrev qJL:=g tI BB
abbrev pgC:=f (f fL At) tK
abbrev qJM:=g pgC BB
abbrev qJN:=B 25 qI9 (F 13 (C 7 (u (d (e (f pgB tK) tI) qJL) (p qJM qJM)) (y (d (D 2 BA pgC) qJL) (d (l pgC KT) (g BA BB)))) pfG)
abbrev pgD:=e Bm Bm
abbrev qJO:=g dA Ku
abbrev qJP:=p d1 (r Ks Ks)
abbrev pgE:=b dH dH
abbrev pgF:=f aM gL
abbrev qJQ:=d (g pgF Kb) (o JF (i pbM pbM))
abbrev Ld:=b (b fL tD) pgE
abbrev Le:=e Ld Ld
abbrev Lf:=b At dH
abbrev qJR:=f (b fL BL) Lf
abbrev qJS:=r qJR qJR
abbrev qJT:=b zA iZ
abbrev qJU:=l Ld (j (f (e fL fL) (b qJT IM)) (r Lf Lf))
abbrev pgG:=y (g (my 2 75 65) (d Le Le)) (k qJS qJU)
abbrev qJV:=y pgG (p (k Le qJU) (d qJS (g Ld Le)))
abbrev qJW:=F 10 (H 5 (u (d (d (g peX pgD) (g Bm tH)) (b qJO qJO)) (d (d (j qJP qJP) tH) (d tH tH))) (p (k (b peA peA) (d (l pgE (f (j bV (f gH gH)) gS)) (b oD oD))) (f qJQ qJQ))) qJV
abbrev qJX:=B 240 (C 114 (D 57 (D 36 (D 9 qIS qIS) (B 18 qIU qIU)) (e (c (C 36 (B 14 pf0 (B 7 pf0 pf0)) (D 21 (B 9 (h (p K6 qIY) (d (h Lb qIZ) (b aY BJ))) (A 6 (b (l kW qwE) peW) (h qI0 (b (i jP KC) qA9)))) (A 11 (A 5 qI2 qI2) (A 6 (j G6 (F 1 qI4 qI4)) (h (G 3 qI3 qI6) p5G))))) pf4) (c pf4 pf4))) (B 76 (C 19 qI7 qI7) (B 38 qI8 qI8))) (B 125 (B 55 qJK (B 25 pgA qJN)) (B 65 qJK (B 40 qJN (B 20 qJW qJW))))
abbrev qJY:=E 1 (my 2 10 7) gL
abbrev qJZ:=my 3 10 3
abbrev qJ0:=e bX JN
abbrev pgH:=n j9 qJ0
abbrev qJ1:=c eL (c eL nL)
abbrev pgI:=my 6 10 6
abbrev qJ2:=l bR xY
abbrev Lg:=e j9 JN
abbrev qJ3:=O 0 Lg Lg
abbrev qJ4:=F 3 (g (f I3 (d qJY (c qJZ qJZ))) (b (O 0 (z q0 (O 0 zK zK)) pgH) (O 0 pgH pgH))) (e (h qJ1 (m (c pgI pgI) (i qJ2 KB))) (b (O 0 (g fT n8) Lg) qJ3))
abbrev pgJ:=c s9 s9
abbrev qJ5:=F 3 f5 TB
abbrev qJ6:=h nB qJ5
abbrev pgK:=b a1 aD
abbrev pgL:=mz 6 9 1
abbrev qJ7:=c pgL pgL
abbrev BM:=c (mz 5 8 5) (my 5 8 8)
abbrev qJ8:=o j3 (g dL BM)
abbrev pgM:=my 3 10 1
abbrev qJ9:=e pgM (c pgM pgM)
abbrev qKA:=f (c pgL (c qJ7 qJ7)) (c qJ8 (d qJ9 qJ9))
abbrev qKB:=r qKA qKA
abbrev Lh:=my 6 9 3
abbrev pgN:=mz 9 19 5
abbrev pgO:=c pgN pgN
abbrev qKC:=n j9 qtZ
abbrev qKD:=k (c (o (d YD (c Lh (mz 6 9 2))) (i gC gC)) (c pgO pgO)) (H 3 (O 0 qKC qKC) (O 0 (m iH (m A9 (m A9 qtG))) qJ3))
abbrev qKE:=g p7M w5
abbrev qKF:=b Am YU
abbrev BN:=o hV nR
abbrev qKG:=f (c jQ (c BN BN)) (c qJ8 (d GW GW))
abbrev qKH:=r qKG qKG
abbrev pgP:=C 7 (A 4 qKD qKD) (u (b (h (c rA rA) (O 0 (c YS Wn) (e qKE qKE))) (c qKF qKF)) (j qKH qKH))
abbrev tO:=c Ff Ff
abbrev pgQ:=T 0 Bw (b kI kI)
abbrev qKI:=b pgQ (q Bw kX)
abbrev qKJ:=p (c (my 4 38 14) (b (b QE (c Uk IL)) (b (o b5 fH) tO))) (g (f gR BF) qKI)
abbrev qKK:=c nN (c nN nN)
abbrev tP:=O 0 bN bN
abbrev qKL:=g jA (g jA nI)
abbrev qKM:=c pgN pgO
abbrev qKN:=my 5 9 8
abbrev pgR:=O 0 pN pN
abbrev qKO:=O 0 b5 pgR
abbrev qKP:=i (B 1 qKN (n (mr 4 5) (i qKO qKO))) (c (my 7 9 7) (c JB JB))
abbrev pgS:=e a6 a6
abbrev qKQ:=z (i (E 1 EY (E 1 EY r7)) jB) (z Th (c (z e5 Ta) (d pgS pgS)))
abbrev qKR:=S 2 (r qKP qKP) (O 1 qKQ qKQ)
abbrev qKS:=D 8 (t (B 2 qKJ qKJ) (b (h (c qKK qKK) (O 0 p8F (e qKL qKL))) (c qKM qKM))) (A 4 qKR qKR)
abbrev qKT:=B 30 (B 15 (F 7 (F 4 qJ4 qJ4) (u (t (c pgJ pgJ) (m pgJ (m s9 (b qJ6 (d pgK pgK))))) (j qKB qKB))) pgP) (C 15 qKS qKS)
abbrev qKU:=e (c (my 9 12 7) wZ) (c wZ (c wZ wZ))
abbrev Li:=mz 10 12 5
abbrev qKV:=c Li Li
abbrev pgT:=my 10 12 6
abbrev qKW:=c Zv Zv
abbrev qKX:=i TC qKW
abbrev qKY:=g pK r8
abbrev qKZ:=i (n cL Hb) qKW
abbrev qK0:=g aX cY
abbrev pgU:=f (v j3 j3) Ud
abbrev qK1:=k qX pgU
abbrev pgV:=b s8 s8
abbrev qK2:=e s4 s4
abbrev BO:=g bS f6
abbrev qK3:=i BO BO
abbrev qK4:=i qK3 qK3
abbrev qK5:=mz 10 12 9
abbrev qK6:=c sW qtQ
abbrev Lj:=g dB qK6
abbrev qK7:=g dB (g dB (g dB (g dB Lj)))
abbrev qK8:=c qK7 qK7
abbrev Lk:=d peY peY
abbrev pgW:=e Lj Lj
abbrev qK9:=A 6 (O 6 (S 3 qKU (m (c qKV qKV) (m (c pgT pgT) (m Li qKX)))) (O 3 (e (c (i jO (c Lh Lh)) Yv) (i IF IF)) (t (c qKZ qKZ) (e (c qK1 pgV) (i qK2 qK2))))) (t (F 3 qKU (m (c qK4 qK4) (m (c qK5 qK5) (i (g (t pfR Aw) kX) (d kX kX))))) (S 3 (O 0 qK8 qK8) (e (c qKX (i Lk Lk)) (i pgW pgW))))
abbrev qLA:=C 15 qK9 qK9
abbrev qLB:=b rA Gn
abbrev qLC:=p qLB (B 2 (mz 10 19 7) (d qFH (b rE Bu)))
abbrev qLD:=j qLC qLC
abbrev qLE:=i AU (d AU AU)
abbrev Ll:=b jY bE
abbrev qLF:=e (f (j aO II) Ll) qKI
abbrev Lm:=mz 5 9 2
abbrev pgX:=c Lm Lm
abbrev tQ:=c Lm pgX
abbrev qLG:=d qLF (b (b tQ IX) qeJ)
abbrev qLH:=g (my 2 19 16) (b qoV (i xM xM))
abbrev qLI:=i tQ tQ
abbrev qLJ:=g kH sV
abbrev qLK:=d (d (f QE (b pf8 fH)) oD) (d oD oD)
abbrev qLL:=j (k (c qLH qLH) (m (mz 10 19 6) (H 3 qLI (d (l pfR (h (e bT bT) rC)) (b qLJ qLJ))))) (B 1 qLK qLK)
abbrev qLM:=y qLL qLL
abbrev tR:=i bN bN
abbrev qLN:=n cS tR
abbrev pgY:=mz 5 19 3
abbrev pgZ:=c pgY (c pgY pgY)
abbrev qLO:=o e6 pbI
abbrev pg0:=r z3 qLO
abbrev Ln:=my 5 19 12
abbrev qLP:=c Ln (c Ln Ln)
abbrev qLQ:=i (d (b pg0 (e qD paJ)) (b rW (i s4 s4))) (d qLP qLP)
abbrev qLR:=j (k (b (b h7 p06) (b h7 qFV)) (d qLF (b (b qLN (o bN pfQ)) pgZ))) (f qLQ qLQ)
abbrev BP:=c PZ vT
abbrev qLS:=c (mz 6 6 3) (i vK (n P6 bQ))
abbrev pg1:=c (my 5 10 7) (o a7 qU)
abbrev qLT:=o (i (n eF BP) (o DX qLS)) (i pg1 pg1)
abbrev pg2:=my 2 5 4
abbrev Lo:=e pg2 hQ
abbrev qLU:=e gH Lo
abbrev pg3:=i y3 y3
abbrev qLV:=c (my 5 19 10) (o a7 kQ)
abbrev qLW:=my 3 20 9
abbrev Lp:=b (q f4 bH) bZ
abbrev qLX:=r (my 2 20 14) Lp
abbrev qLY:=E 1 qLW (r qLW qLX)
abbrev pg4:=my 10 20 11
abbrev pg5:=mz 20 20 11
abbrev qLZ:=B 2 (F 1 (F 1 qLT qLT) (i (H 1 qLI (d (o qLU pg3) pg1)) (d qLV qLV))) (o (d (v qLY qLY) (c pg4 (c pg4 pg4))) (c pg5 (c pg5 pg5)))
abbrev qL0:=C 10 (w qLR qLR) (A 5 qLZ qLZ)
abbrev qL1:=B 20 qL0 qL0
abbrev qL2:=n aX pH5
abbrev qL3:=b qL2 n2
abbrev pg6:=f fM qL3
abbrev pg7:=d iN iN
abbrev qL4:=b lH Bu
abbrev qL5:=b qL4 qL4
abbrev Lq:=c eP eP
abbrev pg8:=O 0 rR rR
abbrev qL6:=f (j (n d8 (z d8 (O 0 eA (c Lq Lq)))) qI1) (b (n tM pg8) tF)
abbrev pg9:=D 6 (c (k (b pgE (b dH tD)) (f qIY (b pg6 pg7))) (b qL5 qL5)) (h qL6 qL6)
abbrev qL7:=my 2 19 5
abbrev qL8:=my 2 9 2
abbrev Lr:=b (e qL7 qL7) (b (e qL8 qL8) eI)
abbrev qL9:=g i0 b6
abbrev BQ:=b zK zK
abbrev qMA:=b qL9 BQ
abbrev phA:=o f7 nM
abbrev phB:=g iI (g iI phA)
abbrev qMB:=mz 9 12 6
abbrev qMC:=c qMB qMB
abbrev qMD:=b f7 jH
abbrev oE:=my 4 5 2
abbrev phC:=S 4 oE Ki
abbrev qME:=mz 9 10 6
abbrev qMF:=c qME qME
abbrev phD:=c qMF qMF
abbrev qMG:=c iI iI
abbrev phE:=e BP BP
abbrev qMH:=b (S 3 qMG (l iI (n f1 phE))) phD
abbrev BR:=b qF0 iL
abbrev qMI:=b pe5 Bu
abbrev qMJ:=b aC (b US US)
abbrev qMK:=e pfN (e pcK qMJ)
abbrev qML:=j (m qEZ (c (p BR (v BR BR)) (b qMI qMI))) (r qMK qMK)
abbrev phF:=O 0 dV dV
abbrev qMM:=n dV phF
abbrev qMN:=g Ln (b qMM (b s3 s3))
abbrev phG:=B 1 kH Bi
abbrev phH:=r kH phG
abbrev qMO:=mz 5 10 3
abbrev qMP:=b (G 2 p3G (O 1 phH phH)) (c (c qMO qMO) xV)
abbrev qMQ:=g pg2 (e hQ hQ)
abbrev qMR:=b qMQ qMQ
abbrev qMS:=b (g p9B (c qjV KK)) (c (mz 5 20 3) (b qMR qMR))
abbrev qMT:=E 7 kV (O 4 p5A phC)
abbrev qMU:=mz 7 21 7
abbrev qMV:=c qMU (my 7 21 21)
abbrev qMW:=C 12 (y qML qML) (A 7 (y (b qMN qMN) (D 4 (b (b (o GZ oB) K1) pgZ) (j qMP qMP))) (C 7 (e qMS qMS) (b (o qMT (c qdN (c Ab Ab))) (c qMU (c qMV qMV)))))
abbrev phI:=B 22 qMW qMW
abbrev qMX:=f fJ (b zS Bf)
abbrev qMY:=d pgQ pgQ
abbrev qMZ:=e (v qMX qMX) (c qMY qMY)
abbrev qM0:=o h2 Af
abbrev qM1:=mz 5 10 2
abbrev qM2:=c qM1 qM1
abbrev qM3:=c qM2 qM2
abbrev qM4:=e pg6 (g (my 3 19 7) (b b6 (b bN bN)))
abbrev phJ:=y (j qMZ qMZ) (w (b (o (c (my 8 10 5) (mz 8 10 4)) (z bZ UV)) (c (mz 10 20 5) (my 10 20 10))) (p (f (b (B 1 qM0 qM0) qM3) (b (c (i pJI eA) gC) qM3)) (f qM4 qM4)))
abbrev phK:=b Aj bE
abbrev Ls:=c rO rO
abbrev tS:=e Ls Ls
abbrev qM5:=b tS (b jH jH)
abbrev qM6:=my 4 5 1
abbrev qM7:=B 1 VA (z d0 (c qM6 qM6))
abbrev phL:=mz 6 6 5
abbrev qM8:=c phL phL
abbrev qM9:=c eP Lq
abbrev qNA:=a 0 eP qM9
abbrev qNB:=O 0 Lq qNA
abbrev qNC:=b (n qM7 (a 0 phL (c qM8 qM8))) (i qNB qNB)
abbrev BS:=my 5 10 5
abbrev BT:=c BS jT
abbrev qND:=d (b (n kP iB) BT) (b (g jG ql4) qeH)
abbrev qNE:=B 1 qND qND
abbrev qNF:=H 18 (C 9 phJ phJ) (F 9 phJ (u (D 2 (m (my 6 38 32) (g (l (my 2 38 22) qCF) (b qM5 qM5))) (f qNC qNC)) (j qNE qNE)))
abbrev qNG:=B 36 qNF qNF
abbrev qNH:=my 6 19 7
abbrev Lt:=c qNH qNH
abbrev qNI:=my 6 10 2
abbrev qNJ:=my 6 39 13
abbrev qNK:=c qNJ qNJ
abbrev qNL:=b (b Lt (b c0 (c qNI qNI))) qNK
abbrev phM:=b iK aY
abbrev phN:=j phM qG5
abbrev qNM:=my 24 38 21
abbrev phO:=d By By
abbrev BU:=d phO phO
abbrev phP:=my 5 77 44
abbrev Lu:=e (l BI qII) (c phP (c phP phP))
abbrev qNN:=k Lu Lu
abbrev tT:=mz 6 19 3
abbrev Lv:=c tT tT
abbrev qNO:=my 6 19 11
abbrev qNP:=b (c qNO qNO) dF
abbrev qNQ:=c (b qJ6 Lv) qNP
abbrev qNR:=my 6 39 20
abbrev Lw:=e dB aA
abbrev phQ:=b nI Lw
abbrev qNS:=m qNR (m qNR (h (e phQ phQ) (m (my 6 20 11) (b (o bG l3) Ka))))
abbrev qNT:=A 6 (l qNQ (t qNP qNQ)) (t qNS qNS)
abbrev qNU:=D 12 qNT qNT
abbrev Lx:=my 9 77 49
abbrev qNV:=f dH BH
abbrev phR:=f Lf qNV
abbrev qNW:=j gO pfL
abbrev qNX:=s (B 9 (c Lx Lx) (B 9 Lx (B 9 Lx (y (D 2 phR phR) (l phR (j K2 qNW)))))) (t Lu Lu)
abbrev qNY:=B 15 qNX qNX
abbrev qNZ:=b iM dH
abbrev tU:=k (d (f qNZ qNV) (d pfJ pfJ)) (k qHA qHB)
abbrev Ly:=my 25 77 35
abbrev phS:=w tU (w Ly tU)
abbrev phT:=my 9 77 42
abbrev qN0:=c phT phT
abbrev phU:=my 2 77 47
abbrev phV:=C 7 (c phT (c qN0 qN0)) (B 7 K0 (p qHI (B 2 (my 5 77 45) (x phU (x phU (x phU (f (b pgF tD) (f tD K7))))))))
abbrev qN1:=B 7 phV phV
abbrev phW:=D 21 qN1 (B 14 phV qN1)
abbrev sfJ:=O 418 (O 252 (D 125 (A 60 qKT qKT) (B 65 (A 30 qLA qLA) (B 35 (A 15 pgP pgP) (B 20 (A 7 (u qLD qLD) (k (k (f (b qLE qLE) (d (b (b lO Uv) U0) (b (n cS qHW) K1))) qLG) (k (b qLB (b (i yD It) Gn)) qLG))) (A 10 qLM qLM))))) (D 172 (B 40 qL1 qL1) (D 88 (B 44 (C 22 (D 9 pg9 pg9) (D 13 pg9 (B 10 (k (b (c (mz 4 38 3) (d Lr Lr)) (b qMA qMA)) (l (my 3 76 45) (e (f (f gS gS) (b (b YD aA) kW)) (b p8 pfE)))) (A 6 (A 4 (o (g iI phB) (c qMC qMC)) (b (u qMD (H 4 nM phC)) phD)) (h qMH qMH))))) phI) (B 44 phI phI)))) (B 145 (C 129 (B 72 qNG qNG) (D 60 (B 48 (B 12 (c (k (s qNL (k phN phN)) (d (d phN (c (ml 3 77 0 153 27 0) (my 3 77 26))) qNL)) (b (c qNM qNM) BU)) (s qNN qNN)) (C 24 qNU qNU)) (D 30 qNY qNY))) (C 70 (D 35 (B 20 (B 10 (w tU tU) phS) (B 10 phS phS)) phW) (D 35 phW phW)))
abbrev qN2:=my 75 77 47
abbrev qN3:=k (k BB qGZ) (d (l BA KT) (g tI (c (mz 3 75 1) (my 3 75 25))))
abbrev Lz:=B 25 qN2 (F 13 (s qN3 qN3) pfG)
abbrev LA:=B 25 Lz Lz
abbrev qN4:=B 50 (B 25 (B 30 qN2 (F 15 qJE (C 9 pf7 (k qJC qJD)))) Lz) LA
abbrev qN5:=F 10 (y pgG pgG) qJV
abbrev phX:=B 115 (B 50 LA LA) (B 65 LA (B 40 Lz (B 20 qN5 qN5)))
abbrev phY:=my 3 99 18
abbrev qN6:=b Gh Gh
abbrev phZ:=n a5 aR
abbrev tV:=f bL phZ
abbrev qN7:=b r7 dX
abbrev qN8:=f b0 qN7
abbrev ph0:=mz 4 49 3
abbrev iO:=q WB a4
abbrev b1:=T 0 a4 a4
abbrev ph1:=b iO b1
abbrev LB:=b b1 b1
abbrev ph2:=f b1 Gd
abbrev qN9:=b gE gE
abbrev oF:=mz 4 25 3
abbrev qOA:=d b1 b1
abbrev ph3:=f qOA xH
abbrev ph4:=n bH pUK
abbrev qOB:=i (i (n hF F1) (O 0 vM vM)) (c pgI ph4)
abbrev qOC:=c (mz 10 12 6) (i ph4 ph4)
abbrev LC:=mz 10 13 5
abbrev qOD:=my 7 10 4
abbrev oG:=g bR x8
abbrev ph5:=b oG oG
abbrev BV:=mz 5 13 2
abbrev ph6:=c BV BV
abbrev qOE:=f tG tG
abbrev ph7:=C 9 (E 9 (e phY (c phY phY)) (E 6 (j (f qN6 (f b0 tV)) (f qN8 qN8)) (h (m ph0 (j (g ph1 LB) (v ph2 ph2))) (f (j qN9 pY1) (B 1 oF ph3))))) (A 5 (j (f qOB qOB) (j qOC (B 2 LC (i (i (r eE eE) RN) (c qOD qOD))))) (j (h qOC (m (mz 10 13 7) (F 3 (i d4 d4) (d sE (b We We))))) (p (b ph5 (c BV ph6)) (x (my 3 25 19) (j qN9 (j AH qOE))))))
abbrev tW:=my 3 99 81
abbrev qOF:=c tW tW
abbrev LD:=b (b cJ aG) bP
abbrev qOG:=d (e qOF qOF) (g tW (g tW (e tW (c tW (b (b qN6 (b gI aW)) (b LD LD))))))
abbrev LF:=C 18 (C 18 ph7 ph7) (d ph7 (d qOG qOG))
abbrev oH:=my 2 99 81
abbrev qOH:=b LB (b b1 UO)
abbrev qOI:=b b1 UP
abbrev BW:=b b9 w1
abbrev qOJ:=b qOI BW
abbrev qOK:=e oH (b qOH qOJ)
abbrev BX:=b nH nH
abbrev qOL:=f b1 Ri
abbrev ph8:=f BX qOL
abbrev qOM:=b r7 a8
abbrev qON:=b a2 Sf
abbrev qOO:=my 2 99 18
abbrev qOP:=i eF dK
abbrev qOQ:=b (f b1 (b eE bD)) qOI
abbrev qOR:=j (f (e BX BX) (f qOA (b qOP f8))) (r qOQ qOQ)
abbrev qOS:=my 5 99 18
abbrev qOT:=l oH qOR
abbrev ph9:=k qOT qOT
abbrev qOU:=s (d qOR (c qOS qOS)) ph9
abbrev qOV:=C 21 (C 9 (d (s qOK (h (x ph8 (r ph8 ph8)) (d (f (j a2 (j bL (o g0 b8))) (f a2 qOM)) (b qON qON)))) (g (e qOO qOO) (g oH (g oH (g oH (g oH (g oH qOK))))))) qOU) (C 12 qOU (s ph9 ph9))
abbrev piA:=B 54 qOV LF
abbrev qOW:=mz 38 48 18
abbrev qOX:=my 24 38 18
abbrev qOY:=my 12 38 18
abbrev qOZ:=my 2 38 11
abbrev piB:=b (e qOZ qOZ) qG9
abbrev piC:=e eG xA
abbrev BY:=E 1 AI d0
abbrev piD:=r mP BY
abbrev qO0:=e rM F8
abbrev qO1:=e (my 3 19 12) gO
abbrev piE:=my 5 77 42
abbrev qO2:=c piE (c piE piE)
abbrev LG:=e qO2 qO2
abbrev qO3:=d LG LG
abbrev piF:=my 7 77 50
abbrev qO4:=b iK gO
abbrev qO5:=f iN BH
abbrev qO6:=f qNZ qO5
abbrev qO7:=g a9 Ho
abbrev qO8:=b (g Q8 Sd) qO7
abbrev qO9:=my 3 20 6
abbrev qPA:=f (b qO8 qO8) (f y0 (g Lp (c qO9 qO9)))
abbrev piG:=my 6 10 3
abbrev qPB:=c piG piG
abbrev qPC:=my 6 39 16
abbrev qPD:=b (b (b c0 qPB) Lt) (c qPC qPC)
abbrev qPE:=b gR aY
abbrev qPF:=j bE II
abbrev qPG:=k (v qPA qPA) (k qPD (d (j qPE (j Lb qPF)) qPD))
abbrev piH:=my 50 77 38
abbrev qPH:=F 10 (C 7 (d (d (B 7 (d piB (d piB piB)) (Y 63 4 3 (h (f (e Vq paE) (T 1 piC (r rN (E 1 (my 2 11 7) VC)))) (f (T 2 piC (f piD piD)) (T 1 piC (q piD qO0)))) (U (h (b qO1 qO1) (m (my 3 39 27) (j BD pfL)))))) LG) qO3) (C 7 qO3 (C 7 LG (B 7 piF (B 7 piF (B 7 piF (u (j qO4 qNW) (D 2 qO6 qO6)))))))) (c (y qPG qPG) (c piH (c piH piH)))
abbrev qPI:=B 177 (B 180 (B 108 LF (B 54 LF LF)) (B 90 piA piA)) (B 48 (B 90 (m qOV (F 3 (i (c qOW qOW) (i BU BU)) (k (b (c qOX qOX) BU) (k (b (c qOY qOY) phO) (k qGL pfC))))) piA) (B 24 qPH qPH))
abbrev LH:=my 9 77 51
abbrev BZ:=q pf9 bA
abbrev piI:=f tK (f iN BZ)
abbrev qPJ:=D 2 piI piI
abbrev piJ:=b pf1 aA
abbrev piK:=l piI (j qO4 (f iK piJ))
abbrev qPK:=y qPJ piK
abbrev qPL:=B 9 (c LH LH) (B 9 LH (B 9 LH qPK))
abbrev qPM:=D 9 qPL qPL
abbrev piL:=b pgD gQ
abbrev piM:=d piL (d piL piL)
abbrev piN:=c piM piM
abbrev piO:=g piM (e piN piN)
abbrev qPN:=e piO piO
abbrev LI:=mz 6 38 3
abbrev qPO:=D 2 (my 2 38 31) (f iM iM)
abbrev qPP:=mz 6 39 3
abbrev qPQ:=my 2 39 32
abbrev LJ:=b h2 iZ
abbrev qPR:=d (D 11 piN (B 7 (E 4 (b qGU qIX) qPJ) (h (B 4 LI (p qPO qPO)) (m qPP (l qPQ (l qPQ (j (f fO qL3) (f LJ LJ)))))))) piO
abbrev qPS:=B 11 qPR qPR
abbrev qPT:=D 44 (c (C 18 qPM qPM) (d qPN qPN)) (D 22 qPS qPS)
abbrev qPU:=C 80 qPT qPT
abbrev gU:=my 19 77 45
abbrev piP:=c gU gU
abbrev piQ:=c piP piP
abbrev qPV:=v rB rB
abbrev qPW:=F 2 qPV qPV
abbrev qPX:=E 8 jU (F 4 qPW qPW)
abbrev qPY:=o bK qoS
abbrev qPZ:=mz 6 22 3
abbrev qP0:=b ZL (d cT (c qPZ qPZ))
abbrev piR:=b iM d1
abbrev qP1:=b sE aA
abbrev qP2:=h kW qP1
abbrev qP3:=l (f piR (f d1 BZ)) (h (b kW kW) qP2)
abbrev qP4:=D 19 (c gU (c piQ piQ)) (B 19 (c gU piQ) (B 19 piP (B 19 gU (B 19 gU (B 19 gU (B 19 gU (B 19 gU (B 19 gU (C 10 (B 9 (my 9 77 45) (b (b (A 9 j7 qPX) qPY) qP0)) (B 10 (my 10 77 45) (y qP3 qP3)))))))))))
abbrev qP5:=c Ly Ly
abbrev piS:=c tU (c Ly qP5)
abbrev qP6:=B 10 (w (c tU qP5) piS) (w piS piS)
abbrev gV:=my 19 77 51
abbrev qP7:=c gV gV
abbrev qP8:=c gV qP7
abbrev piT:=B 19 gV (C 10 qPK (y piK piK))
abbrev piU:=B 19 gV (B 19 gV (B 19 gV piT))
abbrev piV:=B 19 gV piU
abbrev qP9:=B 19 gV piV
abbrev qQA:=B 19 qP8 (B 19 gV qP9)
abbrev B0:=C 19 piU piU
abbrev qQB:=C 19 piT piT
abbrev qQC:=B 38 qQB qQB
abbrev qQD:=B 19 qP8 (B 19 qP7 qP9)
abbrev qQE:=D 152 (B 76 (C 19 qQA qQA) (B 38 B0 B0)) (B 38 (B 76 B0 qQC) (C 19 qQD qQD))
abbrev qQF:=F 532 (B 78 qPU (C 40 (D 19 qP4 qP4) (D 20 qP6 qP6))) (D 266 qQE qQE)
abbrev piW:=my 3 77 41
abbrev piX:=h pgK qP1
abbrev qQG:=l piW (t piW (h p8 piX))
abbrev piY:=my 5 77 36
abbrev qQH:=d qQG (c piY (c piY piY))
abbrev qQI:=m qQH qQH
abbrev tX:=my 13 77 41
abbrev qQJ:=c LI LI
abbrev qQK:=mz 4 38 2
abbrev qQL:=d p8 (c qQK qQK)
abbrev qQM:=B 13 tX (B 13 tX (C 7 (B 6 (my 6 77 41) (A 6 qQJ (k piX piX))) (B 7 (my 7 77 41) (A 7 qQL (b (A 7 yF (H 7 g3 wU)) TP)))))
abbrev qQN:=C 13 (D 6 qQI qQI) (B 13 tX (B 13 tX (B 13 tX (B 13 tX qQM))))
abbrev qQO:=f iL K3
abbrev qQP:=b gR Kl
abbrev piZ:=my 5 77 34
abbrev pi0:=d (w (my 5 77 59) (k (f BR qQO) (j qQP qHH))) (c piZ (c piZ piZ))
abbrev pi1:=w pi0 pi0
abbrev qQQ:=my 10 39 24
abbrev qQR:=b (b qHR (d gG Ku)) (c qQQ qQQ)
abbrev qQS:=my 2 20 5
abbrev qQT:=e qQS qQS
abbrev qQU:=b Bi h6
abbrev qQV:=f cX qQU
abbrev qQW:=f tH (f y0 (E 1 qQT qQV))
abbrev qQX:=my 6 39 17
abbrev qQY:=b (b dF Lt) (c qQX qQX)
abbrev qQZ:=b gA b0
abbrev qQ0:=k (v qQW qQW) (k qQY (d (h (b qQZ qQZ) (h aY qIZ)) qQY))
abbrev pi2:=mz 6 6 2
abbrev qQ1:=c BS BS
abbrev LK:=o aR p3J
abbrev pi3:=i rB dP
abbrev qQ2:=b pi3 qU
abbrev qQ3:=F 2 (i LK Ws) (v qQ2 qQ2)
abbrev qQ4:=my 2 39 13
abbrev tY:=b HX n2
abbrev qQ5:=f (d q8 q8) tY
abbrev qQ6:=j qQ5 (f tY tY)
abbrev LL:=my 2 39 26
abbrev pi4:=my 3 39 26
abbrev qQ7:=mz 3 39 2
abbrev qQ8:=g LL (c pi4 qQ7)
abbrev pi5:=A 5 (u (f (d kF qCV) (i (d (b qqU i1) (b RN (c pi2 pi2))) (i qQ1 pXG))) (j qQ3 qQ3)) (p (d (l (e qQ4 qQ4) qQ6) qNK) (d (d (f iM BZ) qQ8) (g LL (g LL (g LL qQ8)))))
abbrev qQ9:=B 10 (my 25 77 41) pi5
abbrev qRA:=B 10 qQ0 qQ9
abbrev qRB:=D 55 (B 35 qQN (C 15 (D 10 pi1 pi1) (D 5 pi1 (w qQR (w qQR pi0))))) (B 30 qQN (B 15 qRA qRA))
abbrev qRC:=C 38 B0 B0
abbrev pi6:=B 76 qRC qRC
abbrev qRD:=B 38 qQC (C 19 piV piV)
abbrev pi7:=w pi5 qQ0
abbrev LM:=B 10 pi5 qQ9
abbrev pi8:=C 20 LM LM
abbrev pi9:=B 80 (B 40 (C 15 pi7 pi7) pi8) (B 40 pi8 pi8)
abbrev qRE:=l piW qQG
abbrev qRF:=t qRE qRE
abbrev qRG:=B 40 (B 25 pi7 (C 13 (s qRF qRF) qQM)) (B 20 LM LM)
abbrev qRH:=D 310 (B 150 pi9 pi9) (B 160 pi9 (C 80 qRG qRG))
lemma swN:Aug 77 229 303 8802 0 0 0:=E 8187 qIQ (E 7572 qIQ (F 3834 (F 1893 (O 915 (O 465 qJX qJX) sfJ) (O 1038 (O 430 (B 215 (B 105 qN4 qN4) phX) (B 215 phX phX)) (B 519 qPI qPI))) (F 2294 (D 770 qQF qQF) (D 1220 (F 684 (B 230 qPU (C 115 qRB qRB)) (B 380 (B 152 pi6 pi6) (B 228 pi6 (C 114 qRD qRD)))) (F 610 qRH qRH)))))
abbrev pjA:=d gQ (d pfA pfA)
abbrev qRI:=my 36 40 16
abbrev qRJ:=my 18 40 16
abbrev qRK:=b d7 d7
abbrev qRL:=f Lc Lc
abbrev pjB:=j (b d1 (b qRK qRK)) (j iA (j bA qRL))
abbrev LN:=c (mz 3 39 3) (my 3 39 39)
abbrev qRM:=b (b sE bE) (b H6 H6)
abbrev qRN:=h LN qRM
abbrev qRO:=y (p pjB pjB) (k pjB qRN)
abbrev tZ:=C 18 (b pjA (c qRJ qRJ)) (C 9 qRO qRO)
abbrev pjC:=C 18 (b (d pjA pjA) (c qRI qRI)) tZ
abbrev qRP:=B 54 (ml 79 144 0 4185 0 50) (F 36 pjC (C 18 tZ tZ))
abbrev B1:=my 9 79 52
abbrev qRQ:=b KX bA
abbrev iP:=T 0 bA bA
abbrev pjD:=f qO5 (b qRQ iP)
abbrev pjE:=b gR bI
abbrev qRR:=B 9 B1 (y (D 2 pjD pjD) (l pjD (j pjE (f piJ piJ))))
abbrev qRS:=B 9 B1 (B 9 B1 (B 9 B1 (B 9 B1 qRR)))
abbrev LO:=C 9 qRS qRS
abbrev qRT:=my 18 20 13
abbrev qRU:=my 18 40 24
abbrev qRV:=b (b qz7 (c qRT qRT)) (c qRU qRU)
abbrev LP:=e YA Bv
abbrev qRW:=r (my 2 40 27) (q qDI LP)
abbrev qRX:=f tJ qRW
abbrev pjF:=r qRX qRX
abbrev B2:=i iB iB
abbrev pjG:=b B2 B2
abbrev pjH:=q Lp LP
abbrev LQ:=B 9 qRV (B 9 qRV (y (p pjF pjF) (k pjF (h (b (b rW B2) pjG) (m (my 6 40 24) (x pjH (r pjH pjH)))))))
abbrev pjI:=C 9 LO LQ
abbrev qRY:=B 36 tZ (B 18 tZ tZ)
abbrev qRZ:=mz 5 18 4
abbrev qR0:=mz 11 18 8
abbrev qR1:=my 18 20 14
abbrev qR2:=my 18 40 30
abbrev LR:=b KY iP
abbrev LS:=r LR LR
abbrev qR3:=c (mz 3 39 1) (my 3 39 13)
abbrev qR4:=b f3 f3
abbrev pjJ:=f qR3 (b qQV qR4)
abbrev LU:=r pjJ pjJ
abbrev pjK:=C 18 (B 27 (b (b (i (d aC (c qRZ qRZ)) (c qR0 qR0)) (c qR1 qR1)) (c qR2 qR2)) (B 9 (A 9 (k (s (b aY bI) (k pfU pfU)) (h (o I4 (i I3 I3)) (b (i UW mD) yV))) (y (p LS LS) (k LS (x LR LS)))) (y (p LU LU) (k LU (x pjJ LU))))) LO
abbrev LV:=B 45 qRY pjK
abbrev B3:=b tQ tQ
abbrev qR5:=c Gm Gm
abbrev qR6:=c Gm qR5
abbrev qR7:=i qR6 qR6
abbrev pjL:=my 18 20 9
abbrev qR8:=c pjL (c pjL pjL)
abbrev pjM:=c qR8 qR8
abbrev qR9:=b (b (i (e (c Y9 sL) (e B3 B3)) (c qR7 qR7)) pjM) (b pjM pjM)
abbrev LW:=my 9 79 41
abbrev qSA:=c LW (c LW LW)
abbrev qSB:=c LW (c qSA qSA)
abbrev LX:=C 9 (C 9 LQ LQ) (d LQ (d qSB qSB))
abbrev LY:=B 27 (C 54 (d qR9 qR9) qRY) LX
abbrev LZ:=B 90 LV (B 45 pjK pjK)
abbrev L0:=B 27 LX LX
abbrev qSC:=my 26 40 24
abbrev pjN:=b (d gQ BU) (c qSC qSC)
abbrev L1:=d rD rD
abbrev qSD:=c H7 H7
abbrev qSE:=b qJ5 Ka
abbrev pjO:=d xQ xQ
abbrev pjP:=g bS bL
abbrev pjQ:=m (A 6 (b (b L1 L1) qSD) (h qSE qSE)) (h (b (b (z nP pjO) B2) pjG) (b (m (my 6 20 12) (l qG8 (f (b pOX pjP) (o zA bY)))) pjG))
abbrev qSF:=my 2 40 16
abbrev qSG:=l (b gQ (e qSF qSF)) qRN
abbrev qSH:=m qSG qSG
abbrev oI:=my 3 26 13
abbrev pjR:=mz 4 26 3
abbrev pjS:=d mS mS
abbrev pjT:=g oI (g oI (g oI (c pjR pjS)))
abbrev kY:=c sY fB
abbrev qSI:=b (n pc4 q2) kY
abbrev pjU:=h dQ F2
abbrev pjV:=mz 6 13 3
abbrev qSJ:=c pjV pjV
abbrev qSK:=Z 0 0 1 (V vJ) (U f4)
abbrev qSL:=b qSK Rb
abbrev pjW:=T 1 vX qSL
abbrev qSM:=H 3 Z3 jP
abbrev pjX:=E 5 aA qSM
abbrev pjY:=E 5 dB pjX
abbrev qSN:=x (my 2 26 19) (f tV tV)
abbrev pjZ:=h nR UA
abbrev L2:=O 0 wE wE
abbrev L3:=b L2 L2
abbrev qSO:=c JM JM
abbrev qSP:=O 0 rQ rQ
abbrev qSQ:=b sE l8
abbrev qSR:=my 5 7 5
abbrev pj0:=c qSR qU
abbrev qSS:=c qSR pj0
abbrev qST:=i qSS qSS
abbrev qSU:=mz 6 10 4
abbrev qSV:=d f3 f3
abbrev qSW:=w (i (c qSU qSU) m4) (F 5 pgW (w (g cG qSV) (E 5 nE (b (w eP jW) oB))))
abbrev qSX:=my 4 6 1
abbrev qSY:=c qSX qSX
abbrev qSZ:=b qSY g3
abbrev qS0:=G 2 lR (B 2 sX (B 1 JO JO))
abbrev qS1:=e (j (c SO SO) (x qSZ (D 2 qSZ (j pO qS0)))) (c pjT pjT)
abbrev qS2:=p qS1 qS1
abbrev pj1:=B 65 pjN (A 8 (F 18 (C 26 (B 13 (g oI (g oI pjT)) (E 9 (j qSI qSI) (m (b (k pjU pjU) qSJ) (x pjW (r pjW pjW))))) (B 13 (A 5 (F 5 (l aA Zr) pjY) (F 5 Lk pjX)) (C 9 (D 2 qSN qSN) (B 6 (p Ge (v Ge Ge)) (h pjZ pjZ))))) (F 10 (D 5 (b (e (n e2 (e L3 L3)) (i qSO qSO)) (g piG (O 0 qSP qSP))) (e (w (mz 7 20 5) (y iP (l (f gL gL) qSQ))) (b qST qST))) (F 5 qSW qSW))) (F 4 qS2 qS2))
abbrev pj2:=my 11 79 27
abbrev qS3:=c pj2 pj2
abbrev qS4:=c qS3 qS3
abbrev qS5:=g qRR (c pj2 (c qS4 qS4))
abbrev B4:=my 9 19 14
abbrev qS6:=c B4 B4
abbrev qS7:=c qE7 (c B4 (c qS6 qS6))
abbrev qS8:=c B4 (c B4 (o I4 KG))
abbrev kZ:=my 9 10 7
abbrev qS9:=c kZ kZ
abbrev qTA:=O 0 (c (F 3 v6 jO) (c kZ (c qS9 qS9))) (c kZ (c kZ (c kZ (c kZ (c kZ yV)))))
abbrev t0:=e Qx lZ
abbrev t1:=b t0 t0
abbrev pj3:=my 6 20 13
abbrev B5:=my 9 20 15
abbrev qTB:=c B5 (c B5 (b mC (c (mz 9 10 9) (my 9 10 10))))
abbrev pj4:=t (F 3 qTA qTA) (e (c (d (b p5F t1) (c pj3 (c pj3 pj3))) qTB) (c B5 (c B5 (c B5 qTB))))
abbrev pj5:=D 153 (D 130 (B 65 (B 39 pjN (B 39 pjN (C 21 (C 9 pjQ pjQ) (C 12 pjQ (D 6 qSH qSH))))) pj1) (B 65 pj1 pj1)) (B 54 LV (C 36 (D 9 qS5 qS5) (A 18 (A 9 (m (k qS7 qS7) (c (d (H 3 AG (m (my 9 10 8) qDW)) (c Br peC)) (d qS8 qS8))) pj4) (A 9 pj4 pj4))))
abbrev iQ:=my 9 79 46
abbrev pj6:=E 9 iQ (D 9 iQ (B 9 iQ (B 9 iQ (B 9 iQ (B 9 iQ (B 9 iQ (B 9 iQ (B 9 iQ (A 9 qP0 (A 9 (o i3 (o cB (i pG pG))) (b qPX mC)))))))))))
abbrev pj7:=D 9 pj6 pj6
abbrev pj8:=my 11 79 40
abbrev qTC:=c pj8 pj8
abbrev qTD:=c qTC qTC
abbrev qTE:=C 27 (C 18 pj7 pj7) (C 9 pj7 (e pj6 (c pj8 (c qTD qTD))))
abbrev qTF:=B 18 pjC pjC
abbrev qTG:=F 378 pj5 (D 189 LZ LZ)
abbrev t2:=my 55 79 40
abbrev oJ:=my 3 55 40
abbrev t3:=b hY aS
abbrev t4:=b aR a6
abbrev pj9:=my 14 55 15
abbrev qTH:=c oJ oJ
abbrev qTI:=e qTH qTH
abbrev t5:=mz 4 14 3
abbrev b2:=q bD bD
abbrev k0:=d b2 b2
abbrev eT:=c t5 k0
abbrev qTJ:=mz 3 14 2
abbrev qTK:=c qTJ qTJ
abbrev B6:=f l7 l7
abbrev pkA:=D 2 qTK B6
abbrev L4:=g d9 hV
abbrev qTL:=F 1 L4 L4
abbrev qTM:=i WB d4
abbrev qTN:=n (mr 3 6) (i (n dM bN) (c h3 hV))
abbrev qTO:=f qTN qTN
abbrev pkB:=C 10 (y qTI (E 5 oJ (E 5 oJ (A 4 (b pY3 eT) (j pkA pkA))))) (C 10 qTI (A 4 (j (H 2 (z pY0 (e Fc Fc)) (B 2 (mz 6 8 5) qTL)) (B 2 (mz 6 14 5) (f qTM qTM))) (j qTO qTO)))
abbrev qTP:=c t2 t2
abbrev L5:=c qTP qTP
abbrev qTQ:=c t2 L5
abbrev qTR:=c (B 45 t2 (F 30 (C 15 (d (g oJ (e oJ (c oJ (b t3 (b t4 t4))))) (c pj9 (c pj9 pj9))) pkB) (C 15 pkB pkB))) qTQ
abbrev qTS:=B 45 qTR qTR
abbrev B7:=my 2 55 45
abbrev qTT:=b bP aB
abbrev B8:=d b2 k0
abbrev qTU:=b B8 kG
abbrev fR:=b nH dC
abbrev L6:=q (b qC bD) aT
abbrev qTV:=f fR L6
abbrev b3:=b b2 b2
abbrev qTW:=b (b m8 aT) b3
abbrev pkC:=b pP7 lQ
abbrev pkD:=l qTW (j (f Ue pkC) (r L6 L6))
abbrev qTX:=mz 5 27 2
abbrev qTY:=f (c qTX qTX) (b (b (o d0 (X 5 0 0 eP (V eP))) Bx) (g dT AQ))
abbrev qTZ:=my 4 55 10
abbrev qT0:=mz 5 27 1
abbrev pkE:=c z3 z3
abbrev qT1:=d vU pkE
abbrev qT2:=mz 5 7 1
abbrev L7:=b fB fB
abbrev qT3:=f (c qT0 qT0) (b (b qT1 (c qT2 qT2)) (g dT L7))
abbrev qT4:=p (k (c qTZ qTZ) pkD) (v qT3 qT3)
abbrev qT5:=F 10 (y (y (g B7 (g B7 (g B7 (b (d qTT qTT) qTU)))) (k (r qTV qTV) pkD)) (p (k (g B7 (e B7 qTW)) pkD) (v qTY qTY))) (y qT4 qT4)
abbrev qT6:=c (B 20 qT5 qT5) qTQ
abbrev qT7:=my 13 19 16
abbrev pkF:=h aO sE
abbrev qT8:=j aM qRL
abbrev qT9:=u pkF (p qT8 qT8)
abbrev qUA:=B 7 (my 7 19 16) qT9
abbrev pkG:=d yO yO
abbrev qUB:=mz 2 40 1
abbrev qUC:=x (my 2 79 40) (b (b (b RV bA) iA) (e qUB qUB))
abbrev qUD:=B 7 (my 7 79 40) (E 4 (t (my 3 79 40) (b (b DN cT) WE)) (D 2 qUC qUC))
abbrev qUE:=C 7 qUD qUD
abbrev sgI:=O 315 (B 108 (B 81 qTE LY) (B 54 L0 L0)) (D 135 (B 90 qTS qTS) (B 55 (B 40 qT6 qT6) (c (B 55 L5 (B 55 t2 (C 28 (B 27 (my 27 79 40) (b (i (F 14 (B 13 qT7 (C 7 (k pkF pkF) qT9)) (C 7 qUA qUA)) pkG) (i pkG pkG))) (C 14 qUE qUE)))) (c t2 (c L5 L5)))))
abbrev qUF:=e oI eJ
abbrev qUG:=b qUF (c (my 3 27 25) (b gI aU))
abbrev qUH:=b cO aA
abbrev pkH:=f bP qUH
abbrev qUI:=b tV aW
abbrev qUJ:=f qUI qUI
abbrev L8:=m (my 3 107 94) (j (f z2 pkH) qUJ)
abbrev pkI:=h (b qUG qUG) L8
abbrev qUK:=mz 5 26 1
abbrev qUL:=mz 5 13 1
abbrev qUM:=mz 5 53 1
abbrev pkJ:=my 5 25 5
abbrev pkK:=mz 5 25 1
abbrev L9:=n (W 0 dM L2) (a 0 w8 pNH)
abbrev pkL:=my 3 27 24
abbrev Ma:=mz 3 27 1
abbrev qUN:=c Ma Ma
abbrev qUO:=e (c pkL pkL) (e yM qUN)
abbrev Mb:=b (f (c pkJ (c pkK pkK)) (b (b qM7 L9) (b rQ L9))) (b qUO qUO)
abbrev pkM:=x pkI (f (B 1 (my 5 106 27) (b (f (c qUK qUK) (f (c qUL qUL) (b (d eE (c V6 V6)) (g dL pP)))) (c qUM qUM))) Mb)
abbrev qUP:=D 10 pkM (w pkM pkM)
abbrev qUQ:=C 15 qUP qUP
abbrev qUR:=C 30 qUQ qUQ
abbrev qUS:=my 9 106 93
abbrev pkN:=e Ma qUN
abbrev pkO:=b kL cX
abbrev pkP:=c Ma yM
abbrev pkQ:=b (c (mr 3 53) (my 3 53 18)) (b (b pkO pkO) pkP)
abbrev qUT:=h (m qUS (m qUS (k (b (b (b (c (my 3 11 10) zE) t1) pkN) (b pkN pkN)) (x pkQ (r pkQ pkQ))))) (x Mb (r Mb Mb))
abbrev qUU:=b Gh aW
abbrev qUV:=j Be xP
abbrev t6:=n a5 cK
abbrev Mc:=b t6 aG
abbrev pkR:=mz 3 13 2
abbrev qUW:=e pkR (c pkR pkR)
abbrev t7:=b jN jN
abbrev Md:=q mQ t7
abbrev qUX:=b (q mQ qUW) Md
abbrev qUY:=l (my 3 13 11) (b p4D nJ)
abbrev qUZ:=my 3 7 5
abbrev qU0:=mz 6 7 5
abbrev Me:=c qU0 kA
abbrev pkS:=A 6 (l (my 3 106 94) (e (f (j qUU qUV) (f z2 (f bP Mc))) (b qUX qUX))) (h (h (c (mz 6 26 4) (d fF (Y 13 0 0 fF (U SJ)))) (b qUY AT)) (b (h (c pjV qSJ) (b (l qUZ zD) Me)) (e Md (c pkL pZY))))
abbrev qU1:=E 18 pkS (D 9 pkS pkS)
abbrev qU2:=B 54 (s qUT qUT) (C 27 qU1 qU1)
abbrev qU3:=C 66 qU2 qU2
abbrev qU4:=b (n aX (n eY n2)) f8
abbrev qU5:=f Uf (f Kt qU4)
abbrev qU6:=n aX mK
abbrev qU7:=b qU6 lQ
abbrev qU8:=f Uf (f Ue qU7)
abbrev qU9:=f (b fF (q w1 aT)) (b (T 1 m8 yJ) fR)
abbrev qVA:=r qU9 qU9
abbrev qVB:=g SK (g (mz 2 26 2) eJ)
abbrev qVC:=c (my 5 26 13) qVB
abbrev pkT:=my 2 14 14
abbrev qVD:=g (mz 2 14 2) aB
abbrev oK:=g pkT qVD
abbrev pkU:=b (n kP AY) (c (my 5 14 7) oK)
abbrev qVE:=f qVC pkU
abbrev qVF:=b (v hQ m7) xM
abbrev qVG:=g pkT aB
abbrev Mf:=h (f qVE qVE) (j (B 1 (mz 5 53 2) (f (g SK pSR) (b qVF (g pkT qVG)))) (f pkU pkU))
abbrev qVH:=C 11 (E 5 (A 4 (j (B 1 qU5 qU5) (r qU8 qU8)) (D 2 qVA qVA)) (w (my 5 213 96) Mf)) (B 11 (my 11 213 96) (s Mf (t pkI pkI)))
abbrev qVI:=B 24 qVH qVH
abbrev pkV:=my 13 20 9
abbrev qVJ:=c pkV pkV
abbrev qVK:=c pkV (c qVJ qVJ)
abbrev Mg:=my 5 20 9
abbrev pkW:=c Mg Mg
abbrev qVL:=w (my 5 8 6) (G 5 pb3 qlQ)
abbrev k1:=my 5 20 11
abbrev qVM:=c k1 (c k1 k1)
abbrev pkX:=my 4 20 10
abbrev qVN:=e (c pkX pkX) (c pkX (b pW q5))
abbrev qVO:=A 15 (i qVK qVK) (i (E 15 (e Mg (c pkW pkW)) (A 5 (F 5 qVL qVL) (w peE pjY))) (d (e qVM qVM) (e qVN qVN)))
abbrev qVP:=my 6 20 9
abbrev qVQ:=E 5 k1 (E 5 k1 (E 5 k1 (E 5 k1 (E 5 k1 (m (d qGF (c qVP qVP)) (d (t (my 3 20 11) (b Aw aA)) (c Mg pkW)))))))
abbrev pkY:=my 12 20 10
abbrev qVR:=i Bz Bz
abbrev pkZ:=my 15 20 9
abbrev qVS:=c pkZ pkZ
abbrev qVT:=c pkZ (c qVS qVS)
abbrev qVU:=i (c pkY (c (d (q bZ bZ) (i qVR (z eI (d q5 q5)))) (c pkY pkY))) qVT
abbrev qVV:=d yH yH
abbrev B9:=e q1 kL
abbrev qVW:=c rM rM
abbrev qVX:=c yR qVW
abbrev qVY:=A 15 (A 15 qVO qVO) (A 5 (b (F 5 qVQ qVQ) qVU) (b (i (w (g Bv (i qVV qVV)) (k (f (r pfR qJY) (T 0 B9 qVX)) (b (d Zr Lk) (i H5 H5)))) qVT) qVU))
abbrev qVZ:=B 45 qVY qVY
abbrev qV0:=E 180 (B 48 qVI qVI) (D 90 qVZ qVZ)
abbrev qV1:=mz 6 26 3
abbrev pk0:=c (my 9 26 13) (d eJ (c qV1 qV1))
abbrev qV2:=i yD sB
abbrev Ca:=b pk0 (b qV2 (o gF qjP))
abbrev qV3:=b jI jI
abbrev Cb:=my 4 8 3
abbrev pk1:=j (c qV3 qV3) (j EU (j Ac (D 2 Cb Qe)))
abbrev qV4:=h bP UC
abbrev qV5:=b z4 z4
abbrev qV6:=E 5 (j pk1 pk1) (w (my 5 106 48) (j (h (b AY (o pb3 pb6)) (e qV4 (e (my 3 27 10) (b pJS paI)))) (j qVC (b (b (O 1 kP kP) z4) qV5))))
abbrev qV7:=my 10 53 24
abbrev pk2:=c qV7 qV7
abbrev Mh:=e BV (c ph6 ph6)
abbrev qV8:=b Mh Mh
abbrev Mi:=e kV (c Bx Bx)
abbrev Mj:=A 5 (e qV8 qV8) (A 5 (e Mh Mh) (i (E 5 xV (D 5 (my 5 10 6) (G 5 bQ quR))) (O 0 Mi Mi)))
abbrev Mk:=w pk2 Mj
abbrev qV9:=y Mk Mk
abbrev Ml:=b p4J A5
abbrev pk3:=g Ml (g Ml (g fR t3))
abbrev qWA:=c (mz 9 54 4) (b pk3 pk3)
abbrev qWB:=my 5 107 48
abbrev pk4:=c qWB qWB
abbrev pk5:=c (mz 5 12 5) (my 5 12 12)
abbrev qWC:=o a7 pk5
abbrev qWD:=b (n c6 (i s3 s3)) (c (my 5 15 14) (c qWC qWC))
abbrev Mm:=c c6 c6
abbrev Mn:=A 5 (b (b (b Lg (O 0 oB oB)) (b Mi Mi)) qWD) (b (A 5 (o s3 (O 0 Mm Mm)) (D 5 oK (A 5 iB (G 5 a7 (t I5 pJB))))) qWD)
abbrev qWE:=E 5 pk4 Mn
abbrev pk6:=D 5 qWE qWE
abbrev pk7:=A 39 (C 20 (C 10 (B 9 (b Ca Ca) qV6) (A 5 Mk Mk)) (A 10 qV9 qV9)) (C 20 (C 10 (B 9 (b Ca qWA) (B 9 (my 9 107 48) (E 6 L8 (t L8 L8)))) pk6) (C 10 pk6 pk6))
abbrev qWF:=c (my 9 53 24) Ca
abbrev Mo:=w (c pk2 pk2) Mj
abbrev qWG:=y Mo Mo
abbrev Mp:=e Ml fR
abbrev qWH:=b (b (b (X 8 0 0 pH (V pH)) e9) pSP) Mp
abbrev qWI:=my 4 27 12
abbrev qWJ:=n b7 fH
abbrev pk8:=E 5 (c pk4 pk4) Mn
abbrev pk9:=D 5 pk8 pk8
abbrev plA:=o aE bE
abbrev plB:=b (m (my 3 53 46) (h qUU qV4)) (b qUF (b (c (my 3 12 11) plA) d2))
abbrev Cc:=b dX dX
abbrev qWK:=b tV Cc
abbrev plC:=m (my 3 107 93) (j (f z2 qWK) qUJ)
abbrev qWL:=A 9 (c (E 6 plB (t plB plB)) (b Ca (b pk0 (b qV2 qw4)))) (c (E 6 plC (t plC plC)) (b (b pk0 (c (mz 9 27 4) pk3)) qWA))
abbrev Mq:=y Mf Mf
abbrev qWM:=B 10 Mq Mq
abbrev plD:=C 10 Mq Mq
abbrev qWN:=B 20 plD plD
abbrev qWO:=C 80 (D 40 (D 18 qWL qWL) (D 20 qWM qWM)) (B 40 qWN qWN)
abbrev qWP:=B 156 pk7 qWO
abbrev shH:=D 468 (B 234 (B 78 pk7 pk7) (B 156 (A 39 (C 20 (E 10 (D 9 (b qWF qWF) (B 9 (my 9 106 48) qV6)) (A 5 Mo Mo)) (A 10 qWG qWG)) (C 20 (E 10 (w (u (b (e qWH qWH) (b (c HT HT) (e Mp Mp))) (j (x (my 4 53 24) pk1) (j (g qWI (b (b Ac Ba) (c L7 L7))) (x qWI (j EU (j (n w7 pZA) (r qWJ qWJ))))))) pk8) pk9) (C 10 pk9 pk9))) qWO)) (B 234 qWP qWP)
abbrev qWQ:=A 10 (A 5 Mj Mj) (D 5 Mn Mn)
abbrev qWR:=e SI SI
abbrev qWS:=g (g Fm qWR) (q xO xO)
abbrev qWT:=c nV c6
abbrev plE:=n mY qWT
abbrev qWU:=b (F 1 phG phG) plE
abbrev qWV:=j qWS (b qWU (b plE plE))
abbrev qWW:=o qb6 (c (mz 10 10 6) qVR)
abbrev qWX:=o Bi xV
abbrev iR:=q jN jN
abbrev plF:=g rZ iR
abbrev qWY:=b (B 1 p4 qWX) plF
abbrev qWZ:=b kT kT
abbrev qW0:=b bX bX
abbrev qW1:=b (e (b iC a8) qWZ) (c kJ A6)
abbrev qW2:=j (j qWS (b qWU plF)) (f qW1 qW1)
abbrev qW3:=A 8 (A 4 (p qWV qWV) (j (f qWW qWW) (v qWY qWY))) (u qW2 qW2)
abbrev plG:=C 16 qW3 qW3
abbrev qW4:=C 96 (B 60 (my 20 213 96) (B 40 plD (C 20 qWQ qWQ))) (B 64 plG (B 32 plG plG))
abbrev qW5:=B 156 qW4 qW4
abbrev qW6:=B 312 qW5 qW5
abbrev plH:=my 5 13 7
abbrev plI:=n aK qW0
abbrev qW7:=c plH (c plH plI)
abbrev qW8:=d qW7 qW7
abbrev Mr:=c KI (c peP peP)
abbrev qW9:=i Mr Mr
abbrev qXA:=my 10 13 7
abbrev qXB:=mz 5 8 2
abbrev qXC:=b (E 1 AI h2) (c qXB qXB)
abbrev qXD:=e plH (c plI plI)
abbrev qXE:=c (B 2 (c qXA qXA) (v qXC qXC)) (e qXD qXD)
abbrev qXF:=D 4 (w (b qW8 qW8) (b (i (D 5 BS (w BS (b qeN Xs))) Mr) qW9)) (j qXE qXE)
abbrev qXG:=my 3 13 6
abbrev plJ:=o bK p5K
abbrev qXH:=i (c (k (c qXG qXG) (b qI5 x6)) (c (my 9 13 10) (o bK (i mD mD)))) (c (my 9 13 11) (c plJ plJ))
abbrev Ms:=b gC gC
abbrev qXI:=b aZ cF
abbrev qXJ:=m rO qF
abbrev qXK:=g q6 (g q6 qMM)
abbrev qXL:=b qXK qXK
abbrev plK:=mz 5 18 3
abbrev qXM:=b (B 1 plK (b (n fA bX) xW)) (g qAE oA)
abbrev qXN:=b Jc fO
abbrev qXO:=d aZ (d Jn Jn)
abbrev qXP:=c plK plK
abbrev plL:=c qXP qXP
abbrev Cd:=mz 5 9 3
abbrev plM:=c Cd Cd
abbrev qXQ:=c plM plM
abbrev plN:=c Zq Zq
abbrev qXR:=my 2 9 5
abbrev qXS:=D 2 (g (e (my 2 36 27) (e Y8 Il)) Y2) (j plL (j qXQ (B 2 plN (x qXR qFG))))
abbrev qXT:=F 18 (F 9 qXF qXF) (C 9 (m (h qXH qXH) (d (t (b Ms Ms) (t (d qXI qXI) (b (b qXJ dG) Bc))) (b qXL qXL))) (D 4 (m (v qXM qXM) (c (k (b Jn (g As dZ)) (l qhT (f (f Go Go) qXN))) (b qXO qXO))) (D 2 qXS qXS)))
abbrev qXU:=my 9 26 23
abbrev qXV:=b pX4 bP
abbrev Mt:=g aR x8
abbrev plO:=c rY Mt
abbrev qXW:=e gA gA
abbrev qXX:=b p1G qXW
abbrev qXY:=b qC3 (c (mz 9 15 9) (my 9 15 15))
abbrev plP:=c s2 pcH
abbrev t8:=c s2 (c s2 plP)
abbrev qXZ:=n hB (g xI (z eA t8))
abbrev Ce:=my 3 10 7
abbrev plQ:=my 7 10 3
abbrev qX0:=i peQ peQ
abbrev plR:=A 6 (e (m qXU (l (e qXV qXV) (h (b plO plO) (e qXX (b AX AX))))) (c qXU (c qXY qXY))) (h (O 3 (O 0 qXZ (c jQ (c jQ gD))) (O 0 (e (l pK U6) (c plN plN)) (g E1 qXZ))) (c (i (l Ce (l Ce (H 3 bN zD))) (c plQ (c plQ plQ))) (c qX0 qX0)))
abbrev qX1:=O 0 Kx Mm
abbrev qX2:=c LC LC
abbrev qX3:=A 5 (b (e (b phF phF) (b qX1 qX1)) qW9) (A 5 (c LC (c qX2 qX2)) (i (E 5 qQ1 (G 5 Mm qvR)) Mr))
abbrev qX4:=C 19 (D 9 plR plR) (E 10 plR (D 5 qX3 qX3))
abbrev qX5:=d (b m7 fV) (d Be Be)
abbrev plS:=n bR qJ
abbrev Mu:=my 3 13 7
abbrev plT:=n a0 a2
abbrev qX6:=b Mt Mt
abbrev plU:=n bR qX6
abbrev qX7:=i (k (b plS gD) (l XB (l (my 3 18 11) p19))) (i (g Mu (g Mu (g Mu (e Mu plT)))) (d plU plU))
abbrev Mv:=i pjP pjP
abbrev plV:=c (mz 5 13 5) (my 5 13 13)
abbrev qX8:=c jQ (c jF jF)
abbrev qX9:=b qX8 qX8
abbrev qYA:=d plL plL
abbrev qYB:=c Cd mB
abbrev qYC:=c Cd qYB
abbrev Mw:=c (mz 7 9 6) (c w3 w3)
abbrev qYD:=O 0 (c (m (my 9 10 6) (F 3 qMG jO)) (i qYC qYC)) (O 0 Mw Mw)
abbrev qYE:=O 3 qYD qYD
abbrev qYF:=b Mw Mw
abbrev qYG:=F 6 (e (c (d (b SS pgX) Ms) qYA) (e qYF qYF)) qYE
abbrev plW:=A 18 (A 9 (B 4 (m (F 2 (i zY zY) (F 1 qX5 qX5)) qX7) (m (i (i (F 1 Mv (d mF Uy)) (i (g cG nD) peE)) (o plV (z bM (g bM WY)))) qX7)) (F 6 (t (e qX9 qX9) (c (m (mz 10 18 6) (l nC (l nC (l nC qt1)))) qYA)) qYE)) (A 9 qYG qYG)
abbrev qYH:=my 4 107 27
abbrev qYI:=b fF (b m8 b2)
abbrev Mx:=q s6 bD
abbrev qYJ:=T 1 qYI (q (T 1 dW Mx) fR)
abbrev plX:=p (c qYH qYH) (p (b qYI (q fR fR)) (v qYJ qYJ))
abbrev qYK:=c nA nA
abbrev plY:=my 5 107 27
abbrev qYL:=b (b bX wO) Bt
abbrev qYM:=w (my 5 107 101) (c (k (f (f qWR Ug) (b Ug q3)) (h (c (mz 3 53 3) (my 3 53 53)) (f qUV (b qOM aW)))) (b (c (mz 5 53 5) (my 5 53 53)) (b qYL qYL)))
abbrev qYN:=c p4 p4
abbrev plZ:=e p4 (c qYN qYN)
abbrev qYO:=b plZ plZ
abbrev qYP:=f dU dU
abbrev qYQ:=A 5 plZ (q (G 5 qH (w (c IB IB) (l qYP (G 2 Hr SE)))) (n Af (c eP (c eP p67))))
abbrev qYR:=A 5 qYO qYQ
abbrev pl0:=mz 5 27 3
abbrev qYS:=c pl0 pl0
abbrev qYT:=b qYQ (e pl0 (c qYS qYS))
abbrev qYU:=A 147 (C 74 (A 36 qXT qXT) (A 37 qX4 qX4)) (C 75 (C 36 plW plW) (C 39 plW (E 30 (w (B 2 plX plX) (m plX (d (g (j (f (b hY t4) qWK) (f pkH pkH)) (b (b (b mQ mQ) (e nA qYK)) (b Md Md))) (c plY (c plY plY))))) (B 20 (y qYM qYM) (A 10 (y qYR qYR) (y qYT qYT))))))
abbrev qYV:=B 293 qYU qYU
lemma swO:Aug 79 213 289 8399 0 0 0:=F 4214 (F 2097 (D 1071 (B 513 (B 279 (B 117 (B 54 qRP qRP) (F 54 (C 27 (C 18 LO LO) pjI) (C 27 pjI pjI))) (F 81 (C 99 LV LV) LY)) (F 135 (C 189 LZ LZ) (B 54 LY L0))) (F 297 (D 387 pj5 pj5) (B 180 (B 54 qTE L0) (B 99 LY (B 72 LX (B 36 qTF qTF)))))) (O 567 (B 765 qTG qTG) sgI)) (B 2420 (C 858 (B 552 (B 264 (C 60 qUR qUR) (C 132 qU3 qU3)) (C 276 qV0 qV0)) shH) (C 1172 (D 624 qW6 qW6) (B 586 qYV qYV)))
abbrev qYW:=h aP zN
abbrev qYX:=b plA aY
abbrev qYY:=b qYX qGJ
abbrev pl1:=b mR kX
abbrev pl2:=mz 3 35 2
abbrev qYZ:=b (b pl1 pl1) (e pl2 (c pl2 pl2))
abbrev My:=c Cd plM
abbrev pl3:=mz 5 17 3
abbrev Mz:=c pl3 (c pl3 pl3)
abbrev qY0:=c Gz (c Gz Gz)
abbrev iS:=q l1 l1
abbrev pl4:=f l1 j0
abbrev pl5:=b iS (b sI aZ)
abbrev qY1:=f (b (f iS pl4) pl5) (f pl5 (q GI (b q9 aZ)))
abbrev qY2:=p qY1 qY1
abbrev qY3:=D 8 (A 6 (e (b (h kK qYW) qYY) (b qYZ qYZ)) (h (b (b (b zG My) Mz) qY0) (b (h Mz (g zN oA)) qY0))) (D 4 qY2 (B 4 (my 4 277 213) qY2))
abbrev qY4:=D 17 qY3 qY3
abbrev pl6:=C 34 qY4 qY4
abbrev MA:=f (b qrK sT) (f sT (b (f bF zT) h5))
abbrev pl7:=o B9 F9
abbrev qY5:=b F7 dG
abbrev MB:=b (B 1 JU X3) Bc
abbrev qY6:=d iS iS
abbrev pl8:=o qp7 qZ
abbrev qY7:=n q1 pl8
abbrev qY8:=b qY7 dG
abbrev pl9:=b qY8 Bc
abbrev qY9:=E 7 (x (my 2 277 162) MA) (A 4 (f (f (b (f F7 pl7) qY5) MB) (f (c pIR qY6) pl9)) (j (f (b qY8 qY5) MB) (f MB MB)))
abbrev pmA:=O 0 fC lN
abbrev qZA:=b pmA pmA
abbrev qZB:=mz 2 6 2
abbrev k2:=g qZB aR
abbrev qZC:=b k2 k2
abbrev qZD:=b (b qZA qZA) (b n8 (e qZC qZC))
abbrev qZE:=e y4 y4
abbrev qZF:=f qZE (e (b w2 qA) Ls)
abbrev MC:=e k2 k2
abbrev qZG:=W 0 Kf MC
abbrev qZH:=j qZF (f qZG qZG)
abbrev pmB:=b (e X3 JV) (e UI UI)
abbrev qZI:=j bF Vd
abbrev qZJ:=j (b aN Zc) qZI
abbrev qZK:=b (T 0 f7 f7) tS
abbrev qZL:=b (b jH qyZ) (q tS tS)
abbrev qZM:=e (p qZJ qZJ) (b (b qZK qZK) qZL)
abbrev qZN:=j qsE qZI
abbrev qZO:=b xD JH
abbrev pmC:=c zL zL
abbrev qZP:=e pmC pmC
abbrev qZQ:=g Jc (q f7 qAW)
abbrev qZR:=j (e qZP qZP) (f qZQ qZQ)
abbrev qZS:=A 8 (A 4 qZM qZM) (A 4 (e (p qZN qZN) (b (b qZO qZO) qZL)) (j qZR qZR))
abbrev qZT:=f aG (b (i J3 aE) cK)
abbrev oL:=b iC aA
abbrev qZU:=j (b (f aJ (b qZT XB)) (b aJ (b h4 aC))) (f (f aJ Ye) (b (b oL bI) h9))
abbrev pmD:=b mL (b bF aZ)
abbrev qZV:=f (b (f mL Ap) pmD) (f pmD (b Ap (e hZ hZ)))
abbrev pmE:=f p10 Ar
abbrev pmF:=b Jz eQ
abbrev pmG:=b wB dR
abbrev pmH:=j (b pmE pmF) (f pmE (b pmG eQ))
abbrev qZW:=t pmH pmH
abbrev qZX:=E 12 pmH (s qZW qZW)
abbrev pmI:=B 15 qZX qZX
abbrev pmJ:=D 30 pmI pmI
abbrev qZY:=C 60 pmJ pmJ
abbrev qZZ:=C 120 qZY qZY
abbrev qZ0:=B 240 qZZ qZZ
abbrev qZ1:=m (my 6 69 52) (c (k (b iS (b mA aZ)) (j (g pJY iS) (v pl4 pl4))) (d paU paU))
abbrev qZ2:=t qZ1 qZ1
abbrev MD:=my 3 17 11
abbrev qZ3:=g MD (g MD (e MD jX))
abbrev pmK:=mz 4 35 3
abbrev qZ4:=c Hm (c Hm Hm)
abbrev qZ5:=g g7 Jj
abbrev qZ6:=my 3 8 7
abbrev pmL:=g qZ6 (n cS pcR)
abbrev pmM:=e qzG qzG
abbrev qZ7:=e (m (b (c EN EN) qeB) (h (b pmL gD) (b (F 3 pmM jP) gD))) (b (c Fy (c m2 m2)) (c Y9 (c qk0 sL)))
abbrev pmN:=b sJ X2
abbrev pmO:=b (f sJ Hg) pmN
abbrev qZ8:=r pmO pmO
abbrev ME:=b paT h9
abbrev qZ9:=b Ew c7
abbrev q0A:=d jL jL
abbrev q0B:=b q0A q0A
abbrev pmP:=c (my 4 17 17) (mz 4 17 4)
abbrev q0C:=f q0B (f pmP qfH)
abbrev q0D:=e jL jL
abbrev q0E:=f (b q0D q0D) (f Jd qXN)
abbrev q0F:=f sT (b Ap h5)
abbrev q0G:=r q0F q0F
abbrev q0H:=mz 3 138 2
abbrev q0I:=b F9 F9
abbrev pmQ:=b AH q0I
abbrev q0J:=A 4 (e (f (f (b hJ jX) paX) (f Gp paX)) (c q0H q0H)) (j (j (b pmQ pmQ) (j pmQ (f pl7 pl7))) (f pl9 pl9))
abbrev q0K:=B 22 (A 5 (k qZ8 (x pmO qZ8)) (d (l (f (f sJ nF) (b p3M h5)) (j (f aJ Ak) (f Ah Ah))) (b (g pmN ME) (b qZ9 qZ9)))) (E 14 (A 4 (j (B 1 q0C q0C) (r q0E q0E)) (D 2 q0G q0G)) (D 7 q0J q0J))
abbrev q0L:=D 32 q0K q0K
abbrev q0M:=C 128 (C 60 (D 30 (A 12 (A 6 qZ2 qZ2) (A 6 (h (c (d p1D (b qZ3 qZ3)) (b qEP (c D3 (c D3 D3)))) (e (m (my 6 35 26) (e (l (my 3 35 17) (m (my 3 35 29) (h hW h0))) (c pmK (c pmK pmK)))) (b (e qZ4 qZ4) (e qZ5 qZ5)))) (h qZ7 qZ7))) pmI) pmJ) (C 64 q0L q0L)
abbrev q0N:=B 242 q0M q0M
abbrev q0O:=C 968 (B 480 qZ0 qZ0) (B 484 q0N q0N)
abbrev q0P:=e (mz 3 69 2) ME
abbrev q0Q:=e (j Jz (j aP q4)) q0P
abbrev q0R:=f aP Al
abbrev pmR:=b fJ fJ
abbrev q0S:=A 4 (j q0Q q0Q) (r (j qoY (f q0R q0R)) (f q0P (b (b Kv pmR) (b pmR pmR))))
abbrev pmS:=D 8 q0S q0S
abbrev q0T:=C 16 pmS pmS
abbrev q0U:=C 32 q0T q0T
abbrev q0V:=B 64 q0U q0U
abbrev pmT:=f pmN (b nF h5)
abbrev pmU:=j (b (f aJ (b eB qqV)) ME) (f (f Gp Ah) (b r9 h9))
abbrev Cf:=B 9 (h (d (f (f pa4 Ar) pmE) (b pmF pmF)) (p pmT (v pmT pmT))) (E 6 pmU (t pmU pmU))
abbrev q0W:=C 15 pmS Cf
abbrev q0X:=B 31 q0W q0W
abbrev q0Y:=D 15 Cf Cf
abbrev q0Z:=f aP qkC
abbrev q00:=f n3 q0Z
abbrev pmV:=j (b q00 (b n3 eQ)) (f q00 (b sN eQ))
abbrev q01:=t pmV pmV
abbrev q02:=E 12 pmV (s q01 q01)
abbrev q03:=f kK q0Z
abbrev pmW:=j (b q03 qsV) (f q03 (b Ak AR))
abbrev q04:=t pmW pmW
abbrev pmX:=f qEL (b zM h5)
abbrev q05:=r pmX pmX
abbrev q06:=C 15 Cf Cf
abbrev q07:=C 30 q06 q06
abbrev MF:=C 60 q07 q07
abbrev q08:=B 120 MF MF
abbrev q09:=C 120 MF MF
abbrev q1A:=B 240 q09 q09
abbrev q1B:=k (b sT pmD) (f (v paW paW) (f q0B (f pmP (b Go fM))))
abbrev q1C:=my 2 34 16
abbrev q1D:=my 2 69 39
abbrev q1E:=f mL Hg
abbrev q1F:=o BO nQ
abbrev q1G:=d h5 (d h5 h5)
abbrev pmY:=j (d (l (b (e q1C q1C) p7D) (j (b (f mM qJT) pmP) (v Jv Jv))) qsD) (d (x q1D (v q1E q1E)) (g q1D (b (b q1F q1F) q1G)))
abbrev q1H:=C 10 (y (k q1B q1B) pmY) (y pmY pmY)
abbrev q1I:=B 21 q1H q1H
abbrev q1J:=j h4 (j aO (o g0 bU))
abbrev q1K:=d (e (j qpO q1J) (b (b hC aP) eQ)) (e (my 3 69 55) (b (e dO aJ) (e (my 3 35 20) XZ)))
abbrev q1L:=e mZ bU
abbrev q1M:=b (g mZ q1L) BQ
abbrev q1N:=g jZ Io
abbrev q1O:=e (c Ic (b (d rF rF) qFE)) (b (e q1M q1M) (c q1N q1N))
abbrev pmZ:=b jM dR
abbrev pm0:=d (j (f kK Ar) (f pmG pmG)) (b qYY (b pmZ pmZ))
abbrev q1P:=d hW hW
abbrev q1Q:=b h4 dR
abbrev q1R:=D 9 (A 6 (m q1K q1K) (h q1O q1O)) (t (m pm0 pm0) (c pm0 (b (b (b q1P q1P) (c (my 6 35 35) (mz 6 35 6))) (b (d q1Q q1Q) q1G))))
abbrev q1S:=C 21 q1R q1R
abbrev q1T:=A 84 (B 42 q1I q1I) (C 42 q1S q1S)
abbrev q1U:=my 6 69 54
abbrev pm1:=f iS qpN
abbrev pm2:=b qqW eQ
abbrev Cg:=q sG aV
abbrev q1V:=b Cg oA
abbrev q1W:=l pm2 (g (j qoX q1J) (b (b Cg Cg) q1V))
abbrev q1X:=E 6 (c (m q1U (p pm1 (v pm1 pm1))) (c q1U (d pm2 pm2))) (m q1W q1W)
abbrev q1Y:=b JX lZ
abbrev pm3:=my 9 13 6
abbrev q1Z:=i (g q1Y plU) (c pm3 (c pm3 pm3))
abbrev Ch:=n bR Mt
abbrev pm4:=my 5 13 6
abbrev pm5:=c pm4 (c pm4 pm4)
abbrev q10:=d (e q1Y plT) pm5
abbrev q11:=b L2 Zm
abbrev q12:=b (e pI0 (n a0 aD)) (b q11 q11)
abbrev q13:=b q12 q12
abbrev Ci:=b eM eM
abbrev q14:=q Ci aV
abbrev q15:=b q14 oA
abbrev q16:=A 5 (j (f q1Z q1Z) (j (i (n mZ (i Ch Ch)) (d pm5 pm5)) (F 1 q10 q10))) (y (e q13 q13) (y (b q15 q15) (j (e p2P eQ) (r sN sN))))
abbrev q17:=A 18 (A 9 q1X q1X) (B 9 q16 q16)
abbrev q18:=B 36 q17 q17
abbrev q19:=D 72 q18 q18
abbrev q2A:=b (b (l h3 qeG) tQ) B3
abbrev q2B:=b B3 B3
abbrev q2C:=b (t q2A q2A) (e q2B q2B)
abbrev pm6:=mz 5 139 2
abbrev q2D:=c pm6 (c pm6 pm6)
abbrev q2E:=my 6 34 30
abbrev q2F:=my 6 69 62
abbrev q2G:=my 6 139 124
abbrev pm7:=j (b peN (b aJ (b hW aC))) (f peN (b Ye h9))
abbrev pm8:=B 9 (b (b (b (c q2E q2E) (d Jw (d Jw Jw))) (c q2F q2F)) (c q2G q2G)) (E 6 pm7 (t pm7 pm7))
abbrev q2H:=C 18 (C 9 (b (A 6 q2C q2C) (e q2D q2D)) pm8) (C 9 pm8 pm8)
abbrev q2I:=my 3 6 1
abbrev q2J:=c q2I q2I
abbrev q2K:=e q2J q2J
abbrev q2L:=i q2K q2K
abbrev q2M:=c rO Ls
abbrev q2N:=e q2M q2M
abbrev q2O:=e q2N q2N
abbrev t9:=b (g qTL (e q2L q2L)) q2O
abbrev MG:=mr 6 8
abbrev q2P:=B 1 MG MG
abbrev q2Q:=B 2 TA q2P
abbrev q2R:=n fU qvL
abbrev q2S:=h t9 (b (g rK (e G5 G5)) (e q2R q2R))
abbrev pm9:=A 5 (j t9 (b (O 2 (O 0 Ac Ac) q2Q) q2O)) q2S
abbrev q2T:=D 9 pm9 pm9
abbrev q2U:=b pgR pgR
abbrev q2V:=e q2U q2U
abbrev MH:=e fU fU
abbrev MI:=g vV MH
abbrev q2W:=j (j (e q2V q2V) (O 0 q2Q (O 0 MI MI))) t9
abbrev q2X:=D 4 q2W q2W
abbrev q2Y:=D 2 t9 t9
abbrev q2Z:=mz 4 24 1
abbrev q20:=c q2Z q2Z
abbrev q21:=e q20 q20
abbrev q22:=my 8 24 6
abbrev q23:=mz 8 12 2
abbrev q24:=B 2 FA q2P
abbrev q25:=F 2 q24 q24
abbrev q26:=O 0 Fl Fl
abbrev q27:=b q26 q26
abbrev q28:=e q27 q27
abbrev q29:=e q25 (e q28 q28)
abbrev q3A:=e SG SG
abbrev q3B:=z (c MG TA) (O 0 q3A q3A)
abbrev q3C:=A 9 pm9 (A 4 q2S (j t9 (f q3B q3B)))
abbrev q3D:=D 18 q3C q3C
abbrev q3E:=A 72 (A 36 (C 18 q2T q2T) (A 20 (C 8 q2X q2X) (F 12 (F 4 q2Y q2Y) (C 8 (D 4 (e q21 q21) (B 4 q22 (B 4 q22 (A 4 (c (my 8 12 3) (c q23 q23)) q25)))) (A 4 q29 q29))))) (C 36 q3D q3D)
abbrev q3F:=my 3 277 57
abbrev q3G:=f iS nF
abbrev MJ:=z aX p8V
abbrev q3H:=b MJ n2
abbrev pnA:=b pZ dZ
abbrev q3I:=b aP aC
abbrev MK:=h (l (b pl5 (b iS qsF)) (f (r q3G q3G) (f qY6 (f (e q9 q9) (b q3H fO))))) (d (j (f pnA r9) (f r9 r9)) (b ME (b q3I q3I)))
abbrev q3J:=s (c q3F q3F) MK
abbrev q3K:=C 12 q3J (s MK MK)
abbrev q3L:=n y2 qt4
abbrev uA:=e cN cN
abbrev q3M:=l kH ql5
abbrev q3N:=A 6 (b q3L q3L) (A 6 (n x3 (n c0 (n eL YT))) (A 6 (z eL qi3) (O 0 (S 6 uA (O 3 q3M q3M)) IE)))
abbrev pnB:=b cK bC
abbrev q3O:=b pnB pnB
abbrev q3P:=c (mz 3 69 3) (my 3 69 69)
abbrev pnC:=d (h (b q3O qBN) (b qYW (b DQ zC))) (b q3P (b pmZ AR))
abbrev q3Q:=n mV qJ
abbrev q3R:=e cQ cQ
abbrev q3S:=c FC G5
abbrev ML:=e zL pmC
abbrev q3T:=e ML ML
abbrev pnD:=e q3T q3T
abbrev MM:=b Ci aV
abbrev q3U:=e MM MM
abbrev pnE:=g bG lL
abbrev q3V:=e aV aV
abbrev pnF:=e q3V q3V
abbrev q3W:=h (b (h (e q3R q3R) q3S) pnD) (h (e q3U q3U) (b (W 0 pnE (c J6 J6)) pnF))
abbrev pnG:=c V5 V5
abbrev q3X:=e pnG pnG
abbrev pnH:=h pnD (b q3S pnF)
abbrev q3Y:=E 24 MK (A 12 (A 6 q3W q3W) (A 6 (h (b (b (Z 21 3 0 (U (V (U (m pi2 pnE)))) (V (U (e q3X q3X)))) pnF) pnD) pnH) (h pnH pnH)))
abbrev q3Z:=B 111 q3K (B 93 q3K (C 60 (B 27 q3J (A 15 (A 6 q3N q3N) (D 9 (m pnC pnC) (B 6 pnC (h (h Jk (b pUA (b plS plS))) (b (b (h FB Jq) sL) (b (o oG eK) (b q3Q q3Q)))))))) (D 30 q3Y q3Y)))
abbrev q30:=D 129 q3Z q3Z
abbrev q31:=j (b paC (b ZN eQ)) (f paC (b Ar eQ))
abbrev q32:=k q31 q31
abbrev q33:=s q32 q32
abbrev q34:=C 12 q33 q33
abbrev q35:=C 24 q34 q34
abbrev q36:=B 48 (my 48 277 229) q35
abbrev q37:=my 6 138 65
abbrev q38:=my 2 70 35
abbrev pnI:=b (b Ss j1) (e q38 q38)
abbrev pnJ:=h (c (mz 3 138 3) (my 3 138 138)) (h q3P (f (j aP XP) (b wM dR)))
abbrev MN:=k pnJ pnJ
abbrev q39:=s (b (c q37 q37) (d pnI (d pnI pnI))) MN
abbrev Cj:=q cQ aV
abbrev q4A:=b Cj oA
abbrev pnK:=g (f pa4 sN) (b (q Cj Cj) q4A)
abbrev q4B:=A 5 (j pnK pnK) (h pnK (g (f (j hW q4) sN) (b q4A q1V)))
abbrev q4C:=D 9 q4B q4B
abbrev q4D:=E 36 (my 6 277 229) (D 18 q4C q4C)
abbrev q4E:=D 36 q4D q4D
abbrev q4F:=C 72 q4E q4E
abbrev siR:=B 3906 (C 1928 q0O q0O) (B 1971 (C 960 (C 480 (C 239 (B 128 q0V q0V) (D 115 (D 62 q0X q0X) (B 55 (C 30 q0Y q0Y) (C 25 (B 15 q02 q02) (B 10 (E 12 pmW (s q04 q04)) (B 10 (ml 10 277 0 1095 168 0) (A 5 (d (l (f ZQ ZQ) qEG) qEK) (k q05 (x pmX q05))))))))) (B 240 q08 q08)) (B 480 q1A q1A)) (C 981 (B 654 (C 168 q1T q1T) (C 366 (C 144 q19 q19) (B 288 (C 39 q2H q2H) (C 144 q3E q3E)))) (C 465 (C 258 q30 q30) (B 288 (B 81 (B 48 q35 q36) (B 48 (C 15 (C 12 q39 (s MN MN)) (s (k MN (d pnJ (c (ml 3 277 0 429 135 0) (my 3 277 134)))) q39)) q36)) (C 144 q4F q4F)))))
lemma swP:Aug 81 199 277 8045 0 0 0:=E 7762 (C 147 (C 68 pl6 pl6) (C 79 pl6 (B 52 (C 18 (B 9 (my 9 277 162) (y (D 2 MA MA) (l MA (j (b qq2 (b aJ (b rF aC))) (f (f aJ Ah) (b qg1 h9)))))) (C 9 qY9 qY9)) (C 26 (E 16 (A 5 (j (h qZD qZH) (f (b qZF (b qZE (n (c (ml 4 4 0 10 0 2) fC) n8))) pmB)) (A 4 (f qZD pmB) (h pmB qZH))) qZS) (E 20 (t qZU qZU) (E 16 (p qZV qZV) qZS)))))) siR
abbrev pnL:=mz 83 93 46
abbrev q4G:=G 5 aK rV
abbrev MO:=G 5 aK q4G
abbrev q4H:=mz 8 22 4
abbrev pnM:=d cT (c q4H q4H)
abbrev q4I:=h aA HZ
abbrev q4J:=b bI bI
abbrev MP:=o aE q4J
abbrev q4K:=b (h bI q4I) MP
abbrev q4L:=B 6 (my 6 83 46) (k q4K q4K)
abbrev pnN:=s q4L q4L
abbrev q4M:=C 12 (B 11 (my 11 83 46) (b (b qgA pnM) (b pnM pnM))) pnN
abbrev q4N:=B 23 (my 23 83 46) q4M
abbrev q4O:=F 47 (C 23 q4N q4N) (B 47 (my 47 83 46) (C 24 q4M (C 12 pnN pnN)))
abbrev eU:=mz 2 23 1
abbrev pnO:=e i4 i4
abbrev fS:=b fK pnO
abbrev Ck:=d fS fS
abbrev pnP:=d Ck Ck
abbrev Cl:=d fS pnP
abbrev MQ:=d fS Ck
abbrev q4P:=g eU (d fS (d MQ MQ))
abbrev q4Q:=q qnQ bO
abbrev q4R:=o bG eD
abbrev MR:=h iJ q4R
abbrev q4S:=k MR MR
abbrev q4T:=B 23 (my 23 83 55) (A 23 (o (g eU Cl) (i q4P q4P)) (C 12 (s (k (f q4Q q4Q) (b (b v3 b0) nK)) (h MR MR)) (A 6 q4S q4S)))
abbrev pnQ:=my 23 83 28
abbrev q4U:=b mF dW
abbrev pnR:=mz 2 21 1
abbrev q4V:=e pnR pnR
abbrev q4W:=D 2 (my 2 83 64) (f (T 1 iA q4U) (q q4U q4V))
abbrev q4X:=p q4W q4W
abbrev q4Y:=u q4X q4X
abbrev q4Z:=F 39 (d q4T (c pnQ (c pnQ pnQ))) (C 16 q4T (B 16 (my 24 83 46) (C 8 q4Y q4Y)))
abbrev q40:=B 62 q4Z q4Z
abbrev pnS:=B 124 (B 93 pnL q4O) q40
abbrev pnT:=B 217 pnS pnS
abbrev q41:=my 2 83 58
abbrev pnU:=b qSK bH
abbrev q42:=my 18 83 48
abbrev q43:=c q42 q42
abbrev pnV:=my 5 83 34
abbrev q44:=c pnV pnV
abbrev q45:=e pnV (c q44 q44)
abbrev q46:=d q45 q45
abbrev pnW:=my 11 83 34
abbrev q47:=c pnW pnW
abbrev q48:=g (A 5 (b J5 qVB) (b (b jW kQ) p4K)) (c pnW (c q47 q47))
abbrev q49:=w q48 q48
abbrev pnX:=my 10 41 13
abbrev q5A:=c pnX (c pnX pnX)
abbrev MS:=b Vk fK
abbrev pnY:=d MS (d MS MS)
abbrev q5B:=c pnY pnY
abbrev uB:=e sQ (c sQ sQ)
abbrev q5C:=g uB (e uB uB)
abbrev q5D:=g H8 q5C
abbrev MT:=my 3 83 44
abbrev q5E:=l MT (l MT (l MT (t MT (b (b qCP cT) MP))))
abbrev q5F:=m q5E q5E
abbrev q5G:=C 12 (b (c q5A q5A) (b (g pnY (e q5B q5B)) (c q5D q5D))) (D 6 q5F q5F)
abbrev q5H:=B 12 q5G q5G
abbrev pnZ:=mz 3 41 1
abbrev q5I:=c pnZ pnZ
abbrev q5J:=j q5I (j paK (x (my 2 21 11) (b RV b9)))
abbrev q5K:=p q5J q5J
abbrev q5L:=u q5K q5K
abbrev pn0:=my 9 83 46
abbrev q5M:=c pn0 (c pn0 pn0)
abbrev q5N:=c q5M q5M
abbrev q5O:=e q5N q5N
abbrev MU:=c (C 8 q5L q5L) (d q5O q5O)
abbrev q5P:=B 16 MU MU
abbrev q5Q:=C 16 MU MU
abbrev q5R:=B 32 q5Q q5Q
abbrev uC:=my 45 83 57
abbrev q5S:=q E0 a4
abbrev Cm:=j Vv (b q5S b1)
abbrev Cn:=my 3 45 30
abbrev q5T:=mz 3 45 2
abbrev q5U:=c Cn q5T
abbrev q5V:=d Cm q5U
abbrev q5W:=p q5V q5V
abbrev d3:=my 2 45 30
abbrev uD:=g d3 q5U
abbrev q5X:=g d3 (g d3 uD)
abbrev pn1:=b rL BX
abbrev pn2:=d pn1 pn1
abbrev q5Y:=g d3 pn2
abbrev q5Z:=d nT nT
abbrev q50:=h qcI (h q5Z z1)
abbrev q51:=k Cm q50
abbrev q52:=q eI qcC
abbrev uE:=b cP aR
abbrev q53:=d uE uE
abbrev q54:=i (k qcU (l q52 (l q52 (b Aw bC)))) (o (i gC LK) (i q53 q53))
abbrev q55:=b cX rS
abbrev q56:=b q55 q55
abbrev MV:=i nR nR
abbrev pn3:=d gI gI
abbrev q57:=i (d z1 MV) (i pn3 pn3)
abbrev q58:=F 15 (C 7 (u q5W q5W) (y (d Cm (g d3 (g d3 q5X))) (y q5Y q51))) (F 9 (F 3 q54 q54) (s (d (l (my 2 42 27) (f (b (f HX HX) r2) (b LJ r2))) (d q56 q56)) (h q57 q57)))
abbrev pn4:=h (b Lb cT) (b q4I nK)
abbrev q59:=s (l (f (T 1 iA (q gL bO)) (q (b (T 1 cY rB) b9) q4V)) pn4) (k pn4 pn4)
abbrev q6A:=g eU MQ
abbrev q6B:=q pf9 bO
abbrev q6C:=b (h bE p7) qaA
abbrev MW:=h iJ (o m0 l3)
abbrev q6D:=k MW MW
abbrev q6E:=C 23 (B 22 (my 22 83 57) (C 11 q59 q59)) (B 23 (my 23 83 57) (A 23 (o (d q6A q6A) (o Ck (i fS (g eU (g eU (g eU (d fS (d pnP pnP)))))))) (C 12 (s (k (f q6B q6B) q6C) (h MW MW)) (A 6 q6D q6D))))
abbrev pn5:=c uC (c uC uC)
abbrev MX:=c q6E pn5
abbrev q6F:=c MX (c pn5 pn5)
abbrev pn6:=my 6 41 20
abbrev q6G:=b uB uB
abbrev q6H:=my 3 20 7
abbrev MY:=g pnR MS
abbrev q6I:=b (b (e (mr 3 20) (c q6H q6H)) (c H8 MY)) (c (my 3 42 28) (b MY MY))
abbrev q6J:=v q6I q6I
abbrev pn7:=p q6J q6J
abbrev q6K:=C 8 (u (d (h (e pnZ q5I) (m (my 3 42 34) q6C)) (b (c pn6 (c pn6 pn6)) (d q6G q6G))) pn7) (u pn7 pn7)
abbrev q6L:=B 30 MX (B 15 q6K q6K)
abbrev q6M:=B 75 q6L q6L
abbrev pn8:=A 846 (D 868 (B 434 pnT pnT) (B 434 pnT (B 217 pnS (B 93 q40 (B 93 (c pnL pnL) q4O))))) (D 585 (F 128 (D 64 (E 48 (D 20 (c (g (E 1 q41 (r q41 (f (b LP (q (e (ml 2 9 0 8 1 1) qXR) vX)) (f LP (T 1 bZ pnU))))) (c q43 q43)) (d q46 q46)) (D 10 q49 q49)) (D 24 q5H q5H)) (D 32 q5P q5P)) (B 64 q5R q5R)) (F 285 (D 150 (B 45 (B 45 (B 60 uC (B 30 q58 q58)) MX) q6F) q6M) (D 150 (B 45 (B 45 (B 45 uC (B 45 uC q6E)) MX) q6F) q6M)))
lemma swQ:Aug 83 187 267 7746 0 0 0:=F 5164 pn8 (C 2582 pn8 pn8)
abbrev pn9:=my 2 261 216
abbrev uF:=b bJ bJ
abbrev q6N:=T 0 aN l1
abbrev MZ:=b uF q6N
abbrev k3:=b p9 p9
abbrev q6O:=b bJ sI
abbrev poA:=f k3 Rt
abbrev q6P:=e k3 k3
abbrev poB:=d bJ bJ
abbrev Cp:=b fZ fZ
abbrev q6Q:=f Cp (f aD hJ)
abbrev q6R:=f aD wB
abbrev dI:=b aS dZ
abbrev q6S:=b dI dI
abbrev M0:=h (l (b MZ (b k3 q6O)) (f (r poA poA) (f q6P (f poB (f hM q3H))))) (d (j q6Q (f q6R q6R)) (b (b (b pZ pZ) dI) q6S))
abbrev q6T:=E 6 pn9 M0
abbrev q6U:=s M0 M0
abbrev poC:=C 12 (E 6 pn9 (E 6 pn9 q6T)) q6U
abbrev cU:=b bJ jL
abbrev q6V:=b (b (b DI DI) cF) cU
abbrev q6W:=f aN e7
abbrev q6X:=f f2 S2
abbrev q6Y:=b f2 (b aD hW)
abbrev poD:=j (b q6X q6Y) (f q6X (b (b oL aC) dI))
abbrev poE:=l (f (b (f k3 (f aN wP)) q6V) (f q6V (b q6W pML))) poD
abbrev poF:=C 11 (y poE poE) (s poE (k poD poD))
abbrev M1:=my 3 261 216
abbrev q6Z:=c M1 M1
abbrev M2:=b dU cP
abbrev poG:=b M2 aG
abbrev q60:=b poG aU
abbrev M3:=f aU hJ
abbrev poH:=b sG sG
abbrev poI:=b poH poH
abbrev uG:=b Ci Ci
abbrev q61:=e (f q60 M3) (q poI (b uG Cj))
abbrev poJ:=T 0 uG q14
abbrev q62:=b poJ poJ
abbrev uH:=A 5 (j q61 q61) (h (g (f q60 qV) (T 0 poI poJ)) (g (f (j XO i9) M3) q62))
abbrev poK:=E 9 M1 uH
abbrev poL:=C 18 (C 9 (e q6Z q6Z) uH) (C 9 poK poK)
abbrev poM:=B 54 (B 27 poC poL) (B 27 poL poL)
abbrev q63:=C 198 (D 99 (B 63 (B 18 poC poC) (B 42 poF (B 21 poF poF))) poM) (D 99 poM poM)
abbrev poN:=D 9 uH uH
abbrev poO:=C 36 (E 18 uH poN) (C 18 poN poN)
abbrev Cq:=b uF (b bJ AL)
abbrev poP:=b q3O dI
abbrev q64:=b (b wA a6) aP
abbrev poQ:=j (b (f Kp Eg) poP) (f (f Cp q64) (b qV TT))
abbrev poR:=k (f (b (f k3 (f bJ (b mF aM))) Cq) (f Cq (b q6W cU))) poQ
abbrev poS:=C 11 (y poR poR) (s poR (k poQ poQ))
abbrev q65:=f Cp Eg
abbrev M4:=j (b q6Q poP) (f q65 (b M3 dI))
abbrev q66:=b cQ Ci
abbrev q67:=b q66 q66
abbrev oM:=T 0 cQ cQ
abbrev oN:=b oM pl1
abbrev q68:=g (f (b (g Qc aN) aD) EF) (b q67 oN)
abbrev poT:=b mR aV
abbrev Cr:=b poH ML
abbrev poU:=b cQ cQ
abbrev poV:=E 9 M4 (A 5 (j q68 q68) (h (g (f (b (b wH aO) aD) EF) (b (b poT poT) Cr)) (g (f (j pZ i9) EF) (b (T 0 poU Cj) Cr))))
abbrev q69:=l e5 G0
abbrev q7A:=e vL vL
abbrev Cs:=c pHY pF
abbrev poW:=o Cs AG
abbrev poX:=c (my 3 15 14) (b cJ bC)
abbrev q7B:=g (my 3 15 6) poX
abbrev q7C:=d q7B q7B
abbrev q7D:=i q7C q7C
abbrev poY:=o a1 xX
abbrev q7E:=e poY poY
abbrev q7F:=h c4 pJC
abbrev poZ:=h (b (d (b q69 (i q7A q7A)) poW) q7D) (h q7D (F 3 (d q7E q7E) (d q7F (d poX poX))))
abbrev po0:=b bX jD
abbrev q7G:=d Rf (b po0 Wt)
abbrev po1:=C 27 poV (A 15 (A 6 poZ poZ) (A 9 poZ (B 9 (mz 15 66 13) (s (k (b QT QT) (l (my 2 66 39) (f (j aU i9) q64))) (h q7G q7G)))))
abbrev po2:=B 39 po1 po1
abbrev q7H:=E 6 M4 (t M4 M4)
abbrev po3:=g hL (d i5 i5)
abbrev q7I:=z wX po3
abbrev q7J:=f q7I q7I
abbrev po4:=g pS Cg
abbrev M5:=e pL pL
abbrev q7K:=d M5 M5
abbrev q7L:=i q7K q7K
abbrev po5:=d (A 4 (j q7J q7J) (u oN (h (B 1 (mz 5 16 4) (b pN7 BM)) po4))) (b (b poW poW) (b q7L (o AC h7)))
abbrev q7M:=n fE qLN
abbrev q7N:=f q7M q7M
abbrev po6:=g Kh poT
abbrev q7O:=g qEM MM
abbrev q7P:=b (i AC AC) (c qpZ qp0)
abbrev po7:=C 45 (C 18 poV (C 9 q7H q7H)) (C 33 poV (A 17 (A 8 po5 po5) (A 9 po5 (d (C 9 (b Cr Cr) (A 4 (h q7N po4) (h po6 q7O))) (b q7P q7P)))))
abbrev po8:=b pYV aV
abbrev q7Q:=b (b uG po8) (e D1 (c D1 D1))
abbrev q7R:=b qAJ pgS
abbrev po9:=e aP aP
abbrev q7S:=e pkE pkE
abbrev M6:=i q7S q7S
abbrev M7:=b M6 M6
abbrev ppA:=mz 7 33 4
abbrev ppB:=mz 7 19 4
abbrev q7T:=b (o (v pg0 pg0) M6) (c ppB (c ppB ppB))
abbrev q7U:=B 12 q6T (A 7 (E 5 (b q7Q q7Q) (j (b (b q7R RQ) (e pR pR)) (b (b (b Xm U7) po9) (e AR AR)))) (A 4 (b (b (b (l wJ zG) M6) M7) (c ppA (c ppA ppA))) (j q7T q7T)))
abbrev q7V:=my 7 261 156
abbrev ppC:=E 9 M1 poK
abbrev q7W:=my 11 261 216
abbrev ppD:=z b7 pN
abbrev q7X:=mz 5 16 3
abbrev q7Y:=c q7X q7X
abbrev q7Z:=W 0 i8 vG
abbrev q70:=g (my 4 16 13) (b q7Z q7Z)
abbrev q71:=j q70 (b (D 2 Kz (r wL wL)) (g (my 4 9 7) qMD))
abbrev q72:=h (j (b (b (n ppD (g qx7 v7)) (i nM nM)) (c q7Y q7Y)) q71) (j (b (b (n ppD qNA) qXQ) q70) q71)
abbrev ppE:=b Sh sG
abbrev q73:=b ppE ppE
abbrev q74:=O 0 tC tC
abbrev q75:=Z 15 0 0 (V (U tC)) (U (V (U tC)))
abbrev M8:=mz 5 33 4
abbrev q76:=c M8 (c M8 (g wF (g wF fX)))
abbrev q77:=c (k q6O Fi) (c M8 M8)
abbrev q78:=D 18 q7U (B 9 ppC ppC)
abbrev q79:=B 75 po7 po7
abbrev sjE:=B 507 (C 273 (B 126 (B 63 poO poO) (B 63 poO (B 42 poS (B 21 poS poS)))) (B 156 (B 78 po1 po2) (B 78 po2 po2))) (B 300 (B 132 po7 (C 72 (C 33 (D 9 q7U (B 9 q7V (B 9 q7V ppC))) (B 33 q7W (B 33 q7W (E 24 uH (A 12 (D 6 q72 q72) (A 6 (h (g (g pcV q73) (b (b q74 q74) (b q75 q75))) (l (b (c kJ I7) Io) (b (n zI tF) (b tF tF)))) (D 6 (b q76 q76) (h q77 q77)))))))) (C 36 q78 q78))) (B 150 q79 q79))
abbrev M9:=D 1032 (B 396 q63 q63) sjE
abbrev q8A:=b Kh aU
abbrev ppF:=e (f q8A M3) (q q73 oN)
abbrev ppG:=b rH rH
abbrev q8B:=A 5 (j ppF ppF) (h ppF (e (f (j ppG i9) (f aU eB)) q62))
abbrev q8C:=my 3 261 222
abbrev q8D:=f aG (g (ml 2 9 1 7 1 0) (W 0 dJ aI))
abbrev q8E:=f aU q8D
abbrev ppH:=j (b (f Kp qV) poP) (f (f (b ppG ppG) (f fZ (g (ml 2 17 1 14 2 0) AL))) (b q8E TT))
abbrev q8F:=ml 3 3 1 5 0 0
abbrev ppI:=c q8F dN
abbrev ppJ:=q (b (Z 5 0 1 (V (U dN)) (U (V (U ppI)))) fD) cQ
abbrev ppK:=Z 5 1 0 (U (V (U ppI))) (V (U wD))
abbrev ppL:=f oM (T 1 cQ (q ppK fD))
abbrev ppM:=b oM oM
abbrev q8G:=b e5 e5
abbrev q8H:=b q8G q8G
abbrev q8I:=C 12 (s (j (b q65 q6Y) (f (f q8H (f fZ (f aG (g (ml 2 9 1 6 2 0) Je)))) (b (f fZ qZT) dI))) M0) q6U
abbrev q8J:=b poI oN
abbrev q8K:=b wR aP
abbrev q8L:=j aU Qs
abbrev ppN:=j q8K q8L
abbrev q8M:=f uF yL
abbrev q8N:=b uF (b bJ q9)
abbrev q8O:=e q8N q8N
abbrev q8P:=d (D 2 (my 2 130 101) (f q8M q8M)) (b q8O q8O)
abbrev q8Q:=l h4 po4
abbrev q8R:=z qLO (z h3 pjO)
abbrev ppO:=mz 7 17 4
abbrev q8S:=b (f q8R q8R) (c ppO (c ppO ppO))
abbrev q8T:=f Cq (q yL cU)
abbrev q8U:=x (my 2 131 102) (x (b MZ (q jC jC)) (r q8T q8T))
abbrev ppP:=A 11 (D 4 (A 4 (E 5 (b q67 Cr) (h (b (b (r iC iC) U7) (e dR dR)) (b q7R po9))) (E 4 q8J (D 2 ppN ppN))) (B 2 q8P q8P)) (D 4 (A 4 (h (b M7 M7) (h M7 q8Q)) (j q8S q8S)) (B 2 q8U q8U))
abbrev q8V:=E 48 ppP (D 24 ppP ppP)
abbrev q8W:=e AZ AZ
abbrev oO:=i q8W q8W
abbrev Na:=b oO oO
abbrev ppQ:=d Na Na
abbrev q8X:=e ppN q8J
abbrev q8Y:=p q8X q8X
abbrev q8Z:=b A8 VG
abbrev ppR:=b DV (c (my 3 17 16) AO)
abbrev q80:=b pmL pmL
abbrev q81:=n mV p89
abbrev uI:=g e3 aV
abbrev q82:=h (b q81 q81) (l pIJ (h oO uI))
abbrev q83:=A 6 (b (l (my 3 65 56) (e (j q8A q8L) (b ppM oN))) (e (b (q ppE poU) oN) (b (c (my 3 32 29) q8K) ppR))) (h (h (b q80 q80) q82) (b q82 (g pKJ (b (b pfP pfP) Mz))))
abbrev q84:=f Cp pK9
abbrev q85:=f (b (f k3 l0) Cq) (f Cq (b yL cU))
abbrev q86:=f uF pWP
abbrev q87:=f q86 q86
abbrev q88:=b wL a6
abbrev q89:=b q88 aD
abbrev q9A:=g cU dI
abbrev q9B:=b (b kQ (b eA BC)) q9A
abbrev ppS:=b mN mN
abbrev q9C:=f q6P (f poB (f hM qBQ))
abbrev q9D:=g yL (b kQ (b jB BC))
abbrev q9E:=v q9D q9D
abbrev q9F:=C 14 (E 7 (my 2 261 211) (u (j (b (f q8H (f fZ q8D)) (b (b aD pnB) dI)) (f q84 (b Eg dI))) (D 2 q85 q85))) (A 7 (p (E 5 (b MZ MZ) (l q87 (f (f q89 S2) q84))) (g q87 (b q9B q9B))) (A 4 (p (f (b pdE pdE) (f ppS (f eD (o JX HJ)))) (v q9C q9C)) (j q9E q9E)))
abbrev sjQ:=B 1824 (C 150 (C 72 (B 42 (C 18 (s q8B (E 6 q8C (t ppH ppH))) (C 9 (D 6 ppH (h (f (f (b ppJ oM) ppL) (f ppM (f oM (b (q (e (ml 3 4 1 3 0 1) KR) mO) aV)))) (j (f ppM (f oM (f cQ (q ppK kI)))) (f ppL ppL)))) (E 9 q8C q8B))) (B 21 q8I q8I)) q8V) (C 78 q8V (B 42 (C 18 (A 9 (A 4 (h (j ppQ (v po6 po6)) (h ppQ (k Cg q8Q))) q8Y) (A 5 q8Y (j (h ppQ (l jM (k MM q7O))) (j (d q8Z q8Z) (F 2 (i oO oO) (p (b eN eN) (x (ml 3 10 0 18 1 1) (o p8D (e lZ lZ))))))))) (C 9 q83 q83)) (B 21 q9F q9F)))) M9
lemma swR:Aug 85 179 261 7593 0 0 0:=E 5769 M9 (E 3945 M9 (D 2121 M9 sjQ))
abbrev q9G:=b (b p9M bI) fQ
abbrev Ct:=b aB aP
abbrev Cu:=b cO l8
abbrev uJ:=c n1 n1
abbrev iT:=e n1 uJ
abbrev uK:=g aS iT
abbrev q9H:=f uK (b (n fE tR) My)
abbrev q9I:=f q9H q9H
abbrev Nb:=c (mz 5 16 5) (my 5 16 16)
abbrev q9J:=b (n fA Ao) Nb
abbrev q9K:=h (B 2 (mz 5 62 4) (f q9J q9J)) (g (h Ct qzP) (b (b AD AD) oN))
abbrev Cv:=E 9 (j (b q9G (b Ct Ct)) (f q9G (f fQ (b Cu aC)))) (A 5 (j q9I q9I) q9K)
abbrev q9L:=mz 4 62 2
abbrev q9M:=c q9L q9L
abbrev q9N:=b (b (F 1 eF eF) hM) Jd
abbrev q9O:=my 5 62 45
abbrev q9P:=b J5 J5
abbrev q9Q:=c q9O (c q9O (b q9P (b (n aK oK) zF)))
abbrev q9R:=my 2 125 90
abbrev q9S:=g q9R (g q9R (b pcD (b (b aQ bJ) uF)))
abbrev iU:=b Sf aC
abbrev ppT:=b (b F2 aO) aD
abbrev ppU:=A 5 (g (A 4 q9M (j q9N q9N)) (b q9Q q9Q)) (E 5 q9S (D 5 q9S (D 5 (my 3 125 110) (h (D 2 (mz 3 62 2) (f A3 A3)) (t (mz 3 63 2) (h iU ppT))))))
abbrev q9T:=B 12 Cv Cv
abbrev q9U:=E 18 Cv (D 9 ppU ppU)
abbrev q9V:=my 5 22 10
abbrev ppV:=my 5 11 5
abbrev q9W:=c ppV ppV
abbrev q9X:=e ppV (c q9W q9W)
abbrev q9Y:=d q9X q9X
abbrev q9Z:=g qu9 d2
abbrev q90:=d (q t8 (b t8 t8)) (e q9Z q9Z)
abbrev q91:=mz 5 8 4
abbrev q92:=e Lo Lo
abbrev ppW:=i q92 q92
abbrev q93:=z (B 1 (c q91 q91) (n Bi oG)) (e ppW ppW)
abbrev q94:=r q93 q93
abbrev q95:=O 2 q94 q94
abbrev q96:=F 8 (c (d (D 5 q9V (w q9V (b (G 5 a7 qvU) (n mP AY)))) (b q9Y q9Y)) (i q90 q90)) (F 4 q95 q95)
abbrev q97:=F 13 q96 q96
abbrev q98:=F 26 q97 q97
abbrev q99:=b kB (c D2 D2)
abbrev raA:=d aS aS
abbrev raB:=h raA (b I6 mN)
abbrev ppX:=b DQ aD
abbrev Cw:=b ppX Kp
abbrev raC:=b qS aU
abbrev raD:=b raC (b hY aY)
abbrev raE:=m (s (g (my 2 62 47) (b q99 q99)) (h raB raB)) (k (e Cw Cw) (l Cw (e raD (b (q iT poU) (T 0 iT uG)))))
abbrev raF:=C 9 raE raE
abbrev raG:=C 18 raF raF
abbrev ppY:=my 2 63 54
abbrev raH:=b l3 lH
abbrev raI:=my 3 63 54
abbrev ppZ:=b ppX pR
abbrev raJ:=m (d (l ppY (h (b k0 Jd) (b (b (H 3 eZ m0) hM) (b JK JK)))) (b A2 (b raH raH))) (k (g raI (e ppZ ppZ)) (e (j (T 1 iT (b (n q8F xQ) aV)) (f ppJ ppJ)) (c raI ppZ)))
abbrev pp0:=i IZ IZ
abbrev raK:=e eA qM9
abbrev pp1:=b (e pi3 pp0) (T 0 raK raK)
abbrev raL:=j (f (e po0 (c AB (c AB AB))) pp1) (f pp1 pp1)
abbrev raM:=mz 6 32 3
abbrev raN:=c raM raM
abbrev raO:=m (my 6 63 34) (b (b (b (z pOY qBR) (c eD eD)) (c Bh Bh)) (c raN raN))
abbrev pp2:=D 6 (k raL raL) (t raO raO)
abbrev uL:=n aX q0
abbrev Cx:=c (my 4 31 31) (mz 4 31 4)
abbrev raP:=b jS bJ
abbrev Nc:=n g8 Ke
abbrev Nd:=e Ui Ui
abbrev pp3:=b (q Nc Nd) Bj
abbrev pp4:=h MC (t rO qXJ)
abbrev pp5:=c (my 4 16 16) (mz 4 16 4)
abbrev raQ:=b qU6 mM
abbrev raR:=e qyN pcZ
abbrev pp6:=q n8 Nd
abbrev raS:=mz 6 31 4
abbrev raT:=mz 3 10 2
abbrev raU:=d (c raT raT) aA
abbrev raV:=b (z (n f4 lN) (O 0 qZ qZ)) (c raU raU)
abbrev pp7:=A 7 (D 6 (b (b (f kB (b uL fO)) Cx) (b Cx (d raP raP))) (A 4 (f pp3 pp3) (h pp3 (b pp4 Bj)))) (A 4 (e (f (b (v m6 m6) pp5) (b raQ pp5)) (b raR (b pp6 pp6))) (j (B 2 (c raS raS) (v A3 A3)) (f raV raV)))
abbrev pp8:=g aH sH
abbrev raW:=g aH (g aH pp8)
abbrev raX:=z aH (g aH raW)
abbrev pp9:=mz 15 15 10
abbrev raY:=c raX (c pp9 pp9)
abbrev pqA:=my 2 7 4
abbrev pqB:=q g0 cY
abbrev raZ:=x pqA pqB
abbrev ra0:=g (b (x pqA raZ) i7) (e Fg Fg)
abbrev pqC:=A 4 raY (F 2 ra0 ra0)
abbrev ra1:=A 4 pqC pqC
abbrev ra2:=mz 15 31 10
abbrev Nf:=c p5 p5
abbrev pqD:=o (c pbG Nf) DE
abbrev pqE:=b dP tO
abbrev Ng:=my 5 15 12
abbrev ra3:=F 5 pqD (E 5 pqE (E 5 pqE (w Ng (w Ng (A 5 qU rV)))))
abbrev ra4:=C 14 pp7 pp7
abbrev pqF:=C 56 (C 35 pp7 (A 19 (A 8 ra1 ra1) (A 10 (A 4 (c (b (i (o qlU iJ) pdA) (i IR IR)) (c ra2 ra2)) pqC) (A 5 (A 5 raY ra3) (b ra3 (z pqE (d pqD pqD))))))) (C 28 ra4 ra4)
abbrev Cy:=q vU aI
abbrev pqG:=q Cy aN
abbrev ra5:=g hA (i Rl Rl)
abbrev ra6:=d pqG (b (o BN y5) ra5)
abbrev ra7:=f ra6 ra6
abbrev ra8:=my 5 124 44
abbrev pqH:=b Cu aP
abbrev ra9:=q yG aI
abbrev rbA:=my 7 31 11
abbrev rbB:=my 6 14 14
abbrev pqI:=mz 6 14 6
abbrev Nh:=c rbB pqI
abbrev rbC:=o cW Nh
abbrev rbD:=b B8 rbC
abbrev rbE:=d (d (j kB (r ra9 ra9)) (c rbA rbA)) (d rbD rbD)
abbrev rbF:=j rbE rbE
abbrev rbG:=my 2 45 15
abbrev rbH:=g (e rbG rbG) (g d3 (c (my 12 45 30) (mz 12 45 8)))
abbrev rbI:=d q50 pn2
abbrev pqJ:=d uD uD
abbrev rbJ:=d rbI pqJ
abbrev rbK:=d pn1 pn2
abbrev rbL:=p pqJ (d Cm rbK)
abbrev rbM:=b iU iU
abbrev rbN:=f poG poG
abbrev pqK:=j (b (b (b qN7 aC) fQ) Ko) (j rbM (j iU rbN))
abbrev pqL:=E 6 pqK (t pqK pqK)
abbrev pqM:=my 15 249 88
abbrev rbO:=C 9 pqL pqL
abbrev rbP:=C 390 (B 224 (C 60 (C 48 (D 21 Cv (B 9 Cv ppU)) (D 24 q9T q9T)) (C 30 q9U q9U)) (A 120 (A 52 q98 q98) (A 48 (B 36 raG raG) (C 24 (C 12 (B 6 raJ raJ) pp2) (C 12 pp2 pp2))))) (B 285 pqF (B 255 (A 15 (C 8 (k (j ra7 ra7) (k (c ra8 ra8) (d (f (f pqH pqH) pcB) (b Cw Cw)))) (A 4 rbF rbF)) (A 9 (F 3 (k rbH rbJ) (k rbH (d rbI (g d3 (g d3 rbK))))) (F 4 (k (d (d Cm q5Y) pqJ) rbJ) (p rbL rbL)))) (B 150 pqF (B 105 (C 36 (d pqL (c pqM (c pqM pqM))) (C 18 rbO rbO)) pqF))))
abbrev rbQ:=my 2 124 48
abbrev rbR:=my 2 31 8
abbrev rbS:=my 2 16 0
abbrev pqN:=b (e rbR rbR) (b dS (e rbS rbS))
abbrev rbT:=my 2 63 22
abbrev k4:=j (b (b qyV qyX) qyI) (f pcB (f fQ q89))
abbrev rbU:=l (b (e rbQ rbQ) (b pqN (e rbT rbT))) k4
abbrev rbV:=m rbU rbU
abbrev pqO:=b bU bU
abbrev rbW:=b oL aU
abbrev pqP:=f rbW rbW
abbrev rbX:=b phZ a6
abbrev rbY:=b rbX aD
abbrev Ni:=b bP dZ
abbrev rbZ:=q qyK aN
abbrev pqQ:=f pcD (T 1 dE rbZ)
abbrev rb0:=h (d (f pqP (b rbY fQ)) (b (b Ni Ni) (b iU fQ))) (p pqQ (v pqQ pqQ))
abbrev pqR:=my 3 124 47
abbrev pqS:=my 3 125 50
abbrev pqT:=mr 2 15
abbrev rb1:=b (g pqT aQ) aD
abbrev pqU:=j (b (b rb1 qyW) Ko) (j (b ppX f2) (j (b aS aD) rbN))
abbrev rb2:=t pqU pqU
abbrev rb3:=n a9 (i JF JF)
abbrev rb4:=i rb3 rb3
abbrev Cz:=b cE cE
abbrev pqV:=i xE xE
abbrev rb5:=F 3 rb4 (F 3 (i H0 qR5) (i (d (l i4 HV) Cz) pqV))
abbrev pqW:=b pbO pbO
abbrev pqX:=mr 2 22
abbrev rb6:=my 4 22 11
abbrev rb7:=b (o bQ jD) c7
abbrev rb8:=b qC aM
abbrev pqY:=T 1 aQ rb8
abbrev Nj:=q pqY dE
abbrev oP:=b dC dC
abbrev rb9:=h iU (b (b XU a6) aD)
abbrev CA:=b aS aS
abbrev rcA:=b CA dI
abbrev rcB:=d (l (b oP cU) rb9) (d rcA rcA)
abbrev gW:=g dD kS
abbrev k5:=c gM kM
abbrev pqZ:=f (e (my 2 124 93) (e (mz 2 124 1) (my 2 124 62))) (f (b gW gW) (f gW (f k5 Rq)))
abbrev rcC:=r pqZ pqZ
abbrev pq0:=x pqZ rcC
abbrev pq1:=k pq0 pq0
abbrev rcD:=s (k rcC pq0) pq1
abbrev rcE:=q dC aN
abbrev pq2:=k (f (b (q n7 dE) (b rcE rcE)) (f (b oP k3) (T 1 dE (q pNU aN)))) k4
abbrev rcF:=C 11 (y pq2 pq2) (s pq2 (k k4 k4))
abbrev pq3:=B 21 rcF rcF
abbrev rcG:=b (o GZ (b A8 A8)) Mz
abbrev rcH:=f rcG rcG
abbrev pq4:=A 5 (j rcH rcH) q9K
abbrev pq5:=D 9 pq4 pq4
abbrev Nk:=C 36 (E 18 pq4 pq5) (C 18 pq5 pq5)
abbrev rcI:=B 63 pq3 (B 63 (my 21 249 209) Nk)
abbrev pq6:=t k4 k4
abbrev rcJ:=s pq6 pq6
abbrev uM:=h qO0 (h Ee Wq)
abbrev pq7:=e uJ uJ
abbrev rcK:=my 3 13 5
abbrev rcL:=c rcK rcK
abbrev rcM:=e rcL rcL
abbrev rcN:=d rcM rcM
abbrev rcO:=b (d (l uJ uM) (d pq7 pq7)) (i rcN rcN)
abbrev pq8:=h rcO rcO
abbrev pq9:=q fD aV
abbrev rcP:=q (q pq9 ML) (b uG uG)
abbrev prA:=mz 5 31 3
abbrev rcQ:=c prA (c prA prA)
abbrev prB:=C 24 rcJ (A 12 (A 6 pq8 pq8) (A 6 pq8 (s (e rcP rcP) (l (h fQ ppT) (h rcQ (g ppT (b po8 po8)))))))
abbrev rcR:=B 36 prB prB
abbrev rcS:=E 6 k4 pq6
abbrev prC:=C 9 rcS rcS
abbrev Nl:=C 18 (E 12 k4 rcJ) prC
abbrev rcT:=B 33 Nl Nl
abbrev rcU:=C 165 (B 144 prB (B 72 rcR rcR)) (B 132 Nl (B 66 rcT rcT))
abbrev rcV:=my 3 46 23
abbrev rcW:=d (b pT aU) (c (my 6 23 23) (mz 6 23 6))
abbrev rcX:=mz 2 46 1
abbrev rcY:=e rcX rcX
abbrev rcZ:=G 7 aF FK
abbrev rc0:=d (b (G 7 aF rcZ) Ia) qa8
abbrev rc1:=my 11 46 23
abbrev prD:=g eU Ck
abbrev prE:=b prD prD
abbrev rc2:=d prE prE
abbrev Nm:=d (c rc1 rc1) (d rc2 rc2)
abbrev rc3:=i Nm Nm
abbrev rc4:=F 3 Kq Kq
abbrev rc5:=mr 2 46
abbrev rc6:=o vE fM
abbrev rc7:=p rc6 rc6
abbrev CB:=A 23 (b (i (C 14 (s (d (b (b f0 aW) r1) (c rcV rcV)) (h rcW rcW)) (C 14 rcY (A 7 rc0 rc0))) Nm) rc3) (A 23 rc3 (F 23 Nm (C 11 (A 12 (c (my 16 23 23) (mz 16 23 16)) (F 12 (c (mz 11 16 11) (my 11 16 16)) (F 6 rc4 rc4))) (C 9 (d (r rc5 rc5) prE) (b (E 8 pqX (A 4 rc7 rc7)) (c (mz 9 24 9) (my 9 24 24)))))))
abbrev prF:=B 46 CB CB
abbrev rc8:=B 92 (C 36 Nl (C 18 prC prC)) prF
abbrev prG:=B 92 prF prF
abbrev rc9:=B 161 CB rc8
abbrev rdA:=B 2487 rbP (D 1242 (D 690 (B 483 (C 33 (C 27 (D 6 rbV rbV) (B 15 (E 12 (my 2 249 171) (s rb0 rb0)) (E 15 (b (e pqR (c pqR pqR)) (e pqS (c pqS pqS))) (E 12 pqU (s rb2 rb2))))) (B 11 (A 11 (A 5 (h rb5 rb5) (j (F 3 rb4 (d (d (b pT a3) (b pbQ pbQ)) pqW)) (i (d (d (r pqX pqX) (c rb6 rb6)) (b AS AS)) (d pqW pqW)))) (A 6 (k (j (d rb7 rb7) (j (c Ja Ja) (F 2 p02 (d yI (i hB hB))))) (d (x Nj (r Nj Nj)) (b (d Ni Ni) A2))) (k rcB rcB))) rcD)) (E 273 (B 105 rcI rcI) (D 147 (B 63 Nk Nk) (B 84 Nk (B 42 pq3 pq3))))) (B 345 rcU rcU)) (D 713 (B 368 rc8 (B 184 prG prG)) (B 506 rc9 (B 322 prG (B 207 (B 69 CB (B 23 CB (C 12 rcD (s pq1 pq1)))) rc9)))))
lemma swS:Aug 89 163 249 7239 0 0 0:=E 6484 rbP (D 3242 rdA rdA)
abbrev eV:=b BL iP
abbrev Nn:=b (f tN K3) eV
abbrev rdB:=v Nn Nn
abbrev rdC:=b BH iP
abbrev rdD:=f BG BG
abbrev CC:=b dZ nK
abbrev rdE:=b (g eV CC) (b (b qG BC) (c (mz 5 21 5) (my 5 21 21)))
abbrev prH:=A 5 (k rdB (p Nn rdB)) (d (k (f qHG rdC) (j (f aY (b BE aA)) rdD)) rdE)
abbrev prI:=f (c (mz 3 78 1) (my 3 78 26)) (f qR3 qRW)
abbrev rdF:=r prI prI
abbrev prJ:=b iK BJ
abbrev prK:=q fD fD
abbrev rdG:=g nE (d prK pdL)
abbrev prL:=c sR sQ
abbrev rdH:=my 10 39 31
abbrev No:=f KU KY
abbrev prM:=f fM (o sD PX)
abbrev rdI:=k (b dH iP) (j prM (v BZ BZ))
abbrev rdJ:=c (mz 5 20 5) (my 5 20 20)
abbrev rdK:=b (b eA oK) rdJ
abbrev rdL:=my 5 79 63
abbrev rdM:=D 5 (c rdL rdL) (c (k (f No (b K7 iP)) (j (f aY (b y1 aA)) rdD)) rdE)
abbrev prN:=A 10 (A 5 (c (k (r prJ prJ) (h peW (l (my 3 20 15) (g (b pe9 l8) (b prK kX))))) (b (i rdG rdG) (d (e prL prL) (g sR (g sR (g sR uB)))))) (c (w rdH (k (v No No) rdI)) (c rdH (d rdK rdK)))) (D 5 rdM rdM)
abbrev CD:=D 20 (w prH (k rdF (x prI rdF))) prN
abbrev rdN:=C 75 (C 35 CD CD) (C 40 CD (D 20 prN prN))
abbrev rdO:=my 19 45 15
abbrev CE:=q j3 a4
abbrev CF:=T 1 bO CE
abbrev rdP:=v zB zB
abbrev prO:=my 19 45 20
abbrev oQ:=b cH cH
abbrev rdQ:=b (c (my 10 22 16) (o UY (d (g dT oQ) HO))) (c (mz 10 23 5) Cl)
abbrev prP:=c (C 15 (c rdO rdO) (C 10 (E 5 d3 (E 5 d3 (E 5 d3 q51))) (E 10 d3 (A 5 (k rdP (p zB rdP)) (d (k (j nT (f eE eE)) (h bC (h bT XU))) (b xV plV)))))) (d (c prO (c prO prO)) (d rdQ rdQ))
abbrev rdR:=my 9 45 15
abbrev prQ:=my 3 45 15
abbrev Np:=e prQ (c prQ prQ)
abbrev prR:=e Np Np
abbrev rdS:=mz 2 45 1
abbrev Nq:=b (e H9 H9) fS
abbrev rdT:=d Nq Nq
abbrev prS:=g rdS rdT
abbrev rdU:=mz 4 23 2
abbrev rdV:=my 2 45 32
abbrev rdW:=b d0 bD
abbrev rdX:=T 1 bO rdW
abbrev rdY:=l (f Vw CF) (j (b (b qL2 f6) GS) (r CF CF))
abbrev Nr:=B 15 (d prS prS) (E 10 (D 2 (b (b (h pC nO) GS) (c rdU rdU)) (x rdV (x rdV (f (q (b b7 bD) bO) rdX)))) (w rdY rdY))
abbrev rdZ:=C 15 (c (c rdR rdR) (c (mz 9 45 3) (g Np prR))) Nr
abbrev rd0:=my 2 23 7
abbrev rd1:=b qcD (e rd0 rd0)
abbrev rd2:=g d9 mH
abbrev rd3:=o rd2 nR
abbrev prT:=b bG dQ
abbrev prU:=h uE prT
abbrev prV:=y (e rd1 rd1) (h (f rd3 rd3) (d prU (b qb0 b0)))
abbrev prW:=B 60 (B 15 prP prP) (B 45 prP (C 30 rdZ (C 15 (B 10 prV (w prV prV)) Nr)))
abbrev rd4:=my 3 45 10
abbrev rd5:=o rd2 yS
abbrev prX:=d bG bL
abbrev prY:=b prX yS
abbrev prZ:=y (c rd4 rd4) (E 5 (my 2 45 35) (h (f rd5 rd5) (h WP prY)))
abbrev pr0:=my 3 45 25
abbrev uN:=b rS rS
abbrev rd6:=b (b cX (b vL vL)) uN
abbrev rd7:=g (c pr0 pr0) (e pr0 rd6)
abbrev pr1:=d rd7 rd7
abbrev rd8:=c prZ pr1
abbrev rd9:=D 5 rd8 rd8
abbrev reA:=D 10 rd9 rd9
abbrev reB:=y prZ prZ
abbrev pr2:=g rdS Nq
abbrev reC:=e pr2 Np
abbrev reD:=d reC reC
abbrev reE:=i (w qKN q4G) (n dQ (d t0 t0))
abbrev pr3:=mz 3 23 2
abbrev reF:=e pr3 (c pr3 pr3)
abbrev reG:=d pr1 pr1
abbrev reH:=d reG reG
abbrev uO:=my 4 157 48
abbrev reI:=e tO tO
abbrev pr4:=mz 4 20 1
abbrev pr5:=c pr4 pr4
abbrev reJ:=mz 4 19 1
abbrev reK:=c reJ reJ
abbrev reL:=E 1 AI BY
abbrev reM:=b reL fH
abbrev reN:=mz 4 39 1
abbrev reO:=f (c reN reN) (b (b (g jU f3) tO) pr5)
abbrev reP:=B 4 prH (E 4 uO (E 4 uO (E 4 uO (E 4 uO (E 4 uO (E 4 uO (j (j (b (b qd4 reI) (e pr5 pr5)) (j (e reK reK) (j reI (r reM reM)))) (r reO reO))))))))
abbrev reQ:=D 14 reP reP
abbrev Ns:=my 5 157 48
abbrev reR:=my 2 42 42
abbrev reS:=my 2 82 82
abbrev pr6:=my 2 157 140
abbrev pr7:=D 5 Ns (B 2 (b (b (b (o fW (b d8 d8)) (g UH qgB)) (g reR (g reR MP))) (g reS (g reS (b q4J MP)))) (x pr6 (x pr6 (D 2 pr6 (f (b (b qC4 iA) eV) (f eV (b qRQ iA)))))))
abbrev reT:=c Ns (c Ns Ns)
abbrev reU:=y (y pr7 pr7) (d pr7 (e reT reT))
abbrev reV:=b gS BJ
abbrev reW:=f reV (b (b Aj bC) bI)
abbrev Nt:=j (b (b BD BJ) CC) reW
abbrev reX:=t Nt Nt
abbrev reY:=z fE eN
abbrev pr8:=j K1 (f reY reY)
abbrev reZ:=j (b A8 (b nJ nJ)) pr8
abbrev oR:=c (mz 3 20 3) (my 3 20 20)
abbrev pr9:=A 5 (j reZ reZ) (A 4 (e (b gR oR) (b (b sG GX) (T 0 kX kX))) (j pr8 pr8))
abbrev re0:=my 9 157 109
abbrev psA:=f (b qQO eV) (f eV LR)
abbrev psB:=b d4 d4
abbrev re1:=h (c (my 12 19 19) (mz 12 19 12)) (i (d z1 nQ) (d psB psB))
abbrev re2:=e aY aY
abbrev re3:=t jJ IG
abbrev re4:=h (e re2 re2) (b (i (l p3 re3) (c d4 d4)) (e Bb Bb))
abbrev re5:=h (e LN LN) (e qRM (b BJ oR))
abbrev re6:=t re5 re5
abbrev re7:=C 24 (B 9 re0 (B 9 re0 (y (D 2 psA psA) (l psA (j (b prJ CC) reW))))) (A 12 (A 6 (m re1 re1) (k re4 re4)) (s re6 re6))
abbrev re8:=D 153 (D 56 (D 35 CD CD) (D 28 reQ reQ)) (D 123 (B 15 reU reU) (B 66 (C 32 (B 15 prH (E 12 Nt (s reX reX))) (C 18 (D 9 (l (f Nn (f eV (b K3 iP))) Nt) pr9) (D 9 pr9 pr9))) (B 33 re7 re7)))
abbrev skX:=C 558 (B 345 (B 145 rdN rdN) (A 165 (F 90 prW prW) (F 75 prW (B 35 (C 20 reA reA) (c (B 15 (C 10 reB reB) (C 15 (d reD reD) (d (E 15 Cn (A 5 (A 5 reE reE) (d (b (b Xv kT) qWZ) (d reF reF)))) (g (c Cn Cn) (g pr2 prR))))) (c reH reH)))))) (D 279 re8 re8)
abbrev re9:=my 2 22 6
abbrev k6:=b (e re9 re9) fS
abbrev psC:=g k6 (g k6 (g k6 rd6))
abbrev psD:=b prX nR
abbrev rfA:=my 20 22 6
abbrev rfB:=d (y psC (y (e k6 k6) (h (j WJ (v z7 z7)) (h pn3 psD)))) (b (c rfA rfA) (d Cl Cl))
abbrev psE:=k (f p9I (f bO iO)) (h j5 prU)
abbrev psF:=d (E 5 k6 (E 5 k6 psE)) (g k6 psC)
abbrev rfC:=A 15 (F 15 rfB (y (C 10 psC (y psE psE)) psF)) (F 10 rfB (y psF psF))
abbrev psG:=mz 5 9 1
abbrev rfD:=b G7 qVX
abbrev rfE:=q Zp Zp
abbrev rfF:=b Ef (b lY lY)
abbrev rfG:=d (j (b (c psG (c psG psG)) Lj) (D 2 qR4 (f rfD rfD))) (b (d rfE rfE) (e rfF rfF))
abbrev rfH:=my 5 39 18
abbrev psH:=my 6 19 19
abbrev psI:=my 11 39 12
abbrev psJ:=b cK cK
abbrev rfI:=f qeI (g Lp (b psJ psJ))
abbrev rfJ:=b (b hO b9) iP
abbrev rfK:=mz 4 19 2
abbrev psK:=c pi4 tJ
abbrev Nu:=e sQ prL
abbrev rfL:=my 5 40 16
abbrev rfM:=b E8 bY
abbrev psL:=h (c qPP By) (m (my 6 40 17) (l (b qQT qIW) (f (f rfM rfM) (b (o b7 (b lN lN)) UX))))
abbrev rfN:=k (b (g pi4 (e tJ tJ)) (c rfL (c rfL (mz 5 40 2)))) psL
abbrev rfO:=g (E 1 (my 2 20 12) (b gL bA)) (b Bw GX)
abbrev rfP:=e qQ7 tJ
abbrev rfQ:=b nU nU
abbrev rfR:=b rfQ rfQ
abbrev rfS:=b rfR rfR
abbrev rfT:=B 30 rfC (A 15 (C 8 (h (p rfG rfG) (d (m (mz 11 39 8) (k (c rfH rfH) (h (c psH (mz 6 19 6)) (b (i m1 d4) iJ)))) (c psI (c psI psI)))) (k (w (my 11 78 47) (k (f rfI rfI) (l (b rfJ rfJ) (f (D 2 eV (f At BH)) (f (c rfK rfK) (b (n aX fO) Gk)))))) (d (t (b psK (b Ha Nu)) (t (my 3 78 49) (f pfM pjE))) (b (e psK psK) (b (e Ha Ha) (e Nu Nu)))))) (C 9 (k rfN rfN) (s (d (j (g reV (b (b kT (b kT Bf)) (e qb5 nK))) (f rfO rfO)) (b (d rfP rfP) (e rfS rfS))) (k psL psL))))
abbrev rfU:=t (my 3 23 12) (b hI aD)
abbrev Nv:=g eU fS
abbrev rfV:=b (b (c (mr 3 11) (my 3 11 4)) kC) Nv
abbrev rfW:=r rfV rfV
abbrev rfX:=Z 1 0 0 (U (V vJ)) bZ
abbrev rfY:=my 10 24 11
abbrev rfZ:=n d7 Rd
abbrev rf0:=c JW (c JW (b (b rfZ rfZ) prD))
abbrev rf1:=g uD rf0
abbrev Nw:=c E3 z9
abbrev rf2:=b Nw Nw
abbrev psM:=mz 6 6 4
abbrev rf3:=c (k rfW (h rf2 (h Nw (i (m psM yC) pjO)))) (g uD (g uD (c (d Nq rdT) q5X)))
abbrev psN:=B 15 (C 30 rdZ (C 15 Nr Nr)) (C 10 (c (d (p (h (b W9 W9) rfU) rfW) (b (g H8 (g MY q5C)) (c (my 12 24 12) (d (b rfX rfX) (c rfY rfY))))) (d rf0 (d rf1 rf1))) (y rf3 rf3))
abbrev psO:=c tM d8
abbrev rf4:=H 1 (a 0 nV c6) psO
abbrev psP:=my 5 45 27
abbrev rf5:=c prS (c psP (c psP psP))
abbrev rf6:=g (j (f rf4 rf4) (j (c GY qO7) (f psO psO))) (d rf5 rf5)
abbrev rf7:=g (c Cn pr2) (g q5T prR)
abbrev rf8:=my 10 22 8
abbrev rf9:=b (c rf8 rf8) Cl
abbrev rgA:=b kC kC
abbrev rgB:=g qtJ fK
abbrev rgC:=mz 4 12 1
abbrev psQ:=b JE JE
abbrev rgD:=z d9 BO
abbrev rgE:=f rgD rgD
abbrev rgF:=my 7 23 8
abbrev psR:=my 3 11 7
abbrev rgG:=i (o bN KN) (e fJ fJ)
abbrev rgH:=c Ea Ea
abbrev rgI:=e rgH rgH
abbrev rgJ:=B 1 (j (d (g H9 psQ) (d psQ psQ)) (d (j p92 rgE) (c rgF rgF))) (d (f (b (o pO gJ) j6) (b (r psR (r (my 3 11 5) qQU)) j6)) (b (b rgG rgG) (b (i (n D9 (i rgI rgI)) KM) (i KM KM))))
abbrev rgK:=m rgJ rgJ
abbrev psS:=A 85 (F 60 psN psN) (F 25 psN (C 12 (D 5 (B 4 rf6 rf6) (D 5 (c rf7 rf7) (w rf9 (w rf9 (k (j (e rgA rgA) (b (r rgB rgB) (c (my 4 12 3) (c rgC rgC)))) (h rf2 (h Nw (o pnE W8)))))))) (D 6 rgK rgK)))
abbrev rgL:=W 0 dN aV
abbrev Nx:=k (b (b z4 (b iB iB)) (b BT BT)) (l (my 3 39 33) (h pgZ (g qSQ (b rgL rgL))))
abbrev Ny:=m Nx Nx
abbrev rgM:=my 5 39 12
abbrev rgN:=k (c rgM rgM) rdI
abbrev rgO:=D 9 Ny (B 6 Nx (m rgN rgN))
abbrev rgP:=b e3 aA
abbrev rgQ:=mz 5 39 3
abbrev rgR:=F 30 (C 15 (D 6 Ny Ny) rgO) (C 15 (D 9 Ny (B 6 Nx (k (c (l (b tN iA) qP2) (c rgQ rgQ)) (h (c Lv Lv) (b (i (l jJ pOZ) EX) (i EX EX)))))) rgO)
abbrev rgS:=b gO oR
abbrev rgT:=m (my 6 39 32) (c (k eV qQ6) (d rgS rgS))
abbrev rgU:=E 1 vI eE
abbrev rgV:=mz 4 4 4
abbrev rgW:=g cG iJ
abbrev rgX:=c qVF (g (my 3 13 9) (e Gg Gg))
abbrev rgY:=v rgX rgX
abbrev rgZ:=b (T 1 a4 pXI) m8
abbrev rg0:=c (mz 10 13 9) (c WX WX)
abbrev rg1:=e qWX pOR
abbrev rg2:=v rg1 rg1
abbrev rg3:=F 2 rg2 rg2
abbrev rg4:=my 2 24 18
abbrev oS:=my 2 24 12
abbrev psT:=e JR oS
abbrev Nz:=my 3 51 19
abbrev rg5:=my 3 25 14
abbrev rg6:=b bV aD
abbrev rg7:=b (e iC nU) qAG
abbrev NA:=j (g rg5 (e rg6 rg6)) (f rg7 rg7)
abbrev rg8:=D 2 NA NA
abbrev rg9:=p NA NA
abbrev rhA:=u rg9 rg9
abbrev rhB:=my 10 25 21
abbrev psU:=b aA aS
abbrev rhC:=f psU (b (b dU US) bP)
abbrev uP:=mz 2 25 1
abbrev psV:=b pnO f9
abbrev NB:=g uP (g uP psV)
abbrev rhD:=b gI aB
abbrev rhE:=mz 3 51 2
abbrev CG:=b hY hY
abbrev rhF:=g (h rhD (b pjU Gg)) (e rhE (b CG t3))
abbrev NC:=mz 4 12 2
abbrev rhG:=b (n aX (d d7 d7)) f8
abbrev rhH:=e rhE (g (mz 2 51 1) (b psV (e Fm Fm)))
abbrev rhI:=D 9 (w (b (c rhB rhB) (d mS (d pjS pjS))) (k (r rhC rhC) (h (c (mz 6 25 5) (g uP (g uP NB))) (l (my 3 26 19) (g (f (b qYP gA) tV) (b AV pq9)))))) (t (t rhF rhF) (c (l (b BW fF) (j (f (c NC NC) R4) (f rhG rhG))) (d rhH rhH)))
abbrev psW:=c Ce l8
abbrev rhJ:=g Ce (e Ce psW)
abbrev rhK:=e rhJ rhJ
abbrev rhL:=d psW psW
abbrev rhM:=l (b rhK rhK) (e qHY (b rhL rhL))
abbrev rhN:=c (my 5 11 7) xW
abbrev psX:=e Sg Sg
abbrev rhO:=F 2 (d rhN rhN) (F 2 pcQ (H 2 lY (g raZ psX)))
abbrev rhP:=mz 7 7 2
abbrev rhQ:=c rhP rhP
abbrev oT:=c (i (b DY kL) pOB) rhQ
abbrev psY:=z (n g8 MC) oT
abbrev rhR:=r psY psY
abbrev rhS:=b cY g9
abbrev rhT:=d rhS rhS
abbrev rhU:=d rhT rhT
abbrev rhV:=d (b (o h2 JM) (g cG Gk)) (b rhU rhU)
abbrev rhW:=c (mz 4 20 3) (my 4 20 15)
abbrev rhX:=d K7 rhW
abbrev psZ:=b c8 bA
abbrev rhY:=c (mz 5 13 4) pSU
abbrev rhZ:=b (z gH y3) ppW
abbrev rh0:=j (d rhY rhY) (v rhZ rhZ)
abbrev rh1:=p rh0 rh0
abbrev slS:=A 115 (F 57 rgR rgR) (F 58 (B 31 (F 13 (C 7 (k rgT rgT) (A 4 (c (p (b (i rgU hB) qtK) (b (p Qg (j (X 0 0 0 rgV (V rgV)) (G 2 eY (x (ml 2 4 0 4 1 1) HI)))) rgW)) (c qT7 (i pSV qdM))) (F 2 rgY rgY))) (F 8 (d (g (t (r rgZ rgZ) (l oI (m (my 3 26 21) pRG))) qYO) (b rg0 rg0)) (F 4 rg3 rg3))) (C 16 (C 8 (m (k (f (T 0 AV (q kI cQ)) (q (T 1 eH (W 0 ppI fD)) qUW)) (h (g (my 3 25 20) (c (mz 5 25 4) (b pXF plV))) (b qUY (c (mz 6 13 5) qE)))) (l (b (e rg4 psT) pkP) (l Nz (l Nz (l Nz (l Nz (h (b j4 (b c4 q1L)) (b (n d6 t0) Jr)))))))) (D 4 rg8 rg8)) (B 8 rhA rhA))) (C 30 (D 14 rhI rhI) (A 15 (F 9 (t rhM rhM) (D 5 (B 2 rhO rhO) (H 3 rhR (S 2 psY rhR)))) (B 8 (w (F 1 rhV rhV) (w (my 20 26 21) (F 3 (v rhX rhX) (d (k psZ (f (f h2 h2) tY)) (d psZ (d psZ rhW)))))) (B 4 rh1 rh1)))))
abbrev rh2:=f aY (b (g jU bA) aA)
abbrev rh3:=b K4 rdJ
abbrev ps0:=f eV (b KY iA)
abbrev rh4:=v ps0 ps0
abbrev rh5:=A 5 (d (k (f pfX pfX) (f (j Bk qPF) rh2)) (b rh3 rh3)) (k rh4 (p ps0 rh4))
abbrev rh6:=my 5 157 58
abbrev k7:=my 25 157 120
abbrev rh7:=b r7 aB
abbrev ps1:=j (b rh2 CC) (f (f aY rh7) (b rh7 oR))
abbrev ps2:=k ps1 ps1
abbrev rh8:=f (q No eV) (T 1 eV rdC)
abbrev rh9:=my 26 39 34
abbrev riA:=mz 4 26 4
abbrev riB:=mz 11 26 10
abbrev riC:=mz 21 26 18
abbrev riD:=my 26 79 68
abbrev riE:=b (b (c rh9 rh9) (i (d (d eJ (c riA riA)) (c riB riB)) (c riC riC))) (c riD riD)
abbrev ND:=j (b (b iK bI) CC) (f pjE (b BG bI))
abbrev riF:=E 6 ND (t ND ND)
abbrev riG:=C 9 riF riF
abbrev riH:=B 39 riE (C 21 riG (E 18 ND riG))
abbrev riI:=B 123 slS (C 78 (B 25 (c (C 10 rh5 (C 10 (c rh6 rh6) rh5)) (c k7 (c k7 k7))) (B 25 k7 (B 25 k7 (B 25 k7 (B 25 k7 (B 25 k7 (C 13 (s ps2 ps2) (C 7 ps2 (u ps1 (p rh8 rh8)))))))))) (B 39 riH (B 39 riE riH)))
abbrev riJ:=D 704 (D 410 (B 205 (B 100 rfT (B 65 rfC rfT)) psS) (B 205 psS psS)) (B 352 riI riI)
abbrev riK:=D 1484 riJ riJ
lemma swT:Aug 91 157 245 7129 0 0 0:=G 5936 skX (F 2968 riK riK)
abbrev ps3:=b Bs iN
abbrev ps4:=b iN iN
abbrev riL:=f (f pgB ps3) (b ps3 ps4)
abbrev ps5:=p riL riL
abbrev ps6:=C 8 (u (j (f (b dZ aY) qHT) (f phM phM)) ps5) (u ps5 ps5)
abbrev riM:=mz 7 10 2
abbrev riN:=f KK pg6
abbrev riO:=my 3 38 13
abbrev riP:=f fM LJ
abbrev riQ:=d iM (d Bk Bk)
abbrev riR:=p (v (c riO riO) (b riP pg7)) (f riQ riQ)
abbrev ps7:=b qQ5 pg7
abbrev riS:=f Ll Ll
abbrev ps8:=h (b (c (my 3 37 33) (b X5 aY)) (b phQ (b b6 Lw))) (m (my 3 76 67) (f riS qPE))
abbrev riT:=k ps8 ps8
abbrev ps9:=C 12 ps8 (s riT riT)
abbrev ptA:=my 15 151 84
abbrev ptB:=C 15 (C 15 ps9 ps9) (d ps9 (c ptA (c ptA ptA)))
abbrev riU:=i bH d4
abbrev ptC:=h x6 JZ
abbrev riV:=k lP pcI
abbrev riW:=o cV rP
abbrev riX:=i P8 P8
abbrev riY:=b (i qxK (i (g cG pfV) (i riW riW))) (o (g e1 lP) riX)
abbrev CH:=f fM tY
abbrev ptD:=h (b qlE LN) (f (f phK phK) (b phK aY))
abbrev riZ:=my 6 76 36
abbrev ri0:=c riZ riZ
abbrev ri1:=b gD eK
abbrev ri2:=b qI0 ri1
abbrev ri3:=A 6 (h (b sL (b gD (i oG oG))) ri2) (h (b (b FC eK) ri1) ri2)
abbrev ptE:=my 3 151 63
abbrev ri4:=C 9 ri3 (E 9 (e ptE (c ptE ptE)) ri3)
abbrev ptF:=my 2 151 88
abbrev ri5:=b fL d1
abbrev ri6:=b BL BL
abbrev NE:=b (b Bs d1) ri6
abbrev ri7:=v NE NE
abbrev ri8:=p NE ri7
abbrev ri9:=my 6 38 35
abbrev rjA:=my 6 76 69
abbrev rjB:=e i0 cX
abbrev rjC:=b G9 rjB
abbrev rjD:=n Qw (c rM cW)
abbrev rjE:=mz 4 38 1
abbrev ptG:=e Lr Lr
abbrev ptH:=f (e (my 3 75 55) (b (b rjC rjC) (b (b rjD rjD) Nu))) (b (B 1 (my 4 38 15) (f kF (b (o MJ cN) q5))) (c rjE ptG))
abbrev rjF:=B 9 (C 10 (x ptF (x ptF (x ptF (f (f ri5 piR) NE)))) (A 5 (d (k (f (f cF iM) piR) (j (b qfZ aY) riS)) (b (b Ms pe8) qGD)) (k ri7 ri8))) (k (h (c (k (b ri5 ri6) (j (f n0 riP) (f CH CH))) (b (b (b (i DD bX) (c PP PP)) (c psH psH)) (c ri9 ri9))) (m rjA (m rjA ri8))) (x ptH (r ptH ptH)))
abbrev rjG:=B 42 (B 36 (C 9 (A 6 (h (h (d (g jZ Wt) (i zJ zJ)) (F 3 (g e1 (g e1 (g e1 pB))) riV)) riY) (h riY (p (v (c (ml 3 38 0 63 18 0) (my 3 38 17)) (b CH (c (my 4 19 19) (mz 4 19 4)))) (j (c (my 8 19 19) (mz 8 19 8)) (v CH CH))))) (k (k ptD ptD) (d ptD (b (b tA qCH) ri0)))) (C 18 ri4 ri4)) (C 21 rjF rjF)
abbrev NF:=b n9 pgD
abbrev rjH:=d NF (d NF NF)
abbrev rjI:=my 6 76 40
abbrev rjJ:=b rjH (c rjI rjI)
abbrev ptI:=f (g (mz 2 75 1) NF) (b (b (b p6B f3) iD) s1)
abbrev rjK:=mz 6 75 3
abbrev rjL:=b (F 3 qY TB) Ka
abbrev rjM:=A 6 (c rjK rjK) (A 6 qQJ (h rjL rjL))
abbrev rjN:=B 6 rjM rjM
abbrev NG:=C 24 (t rjJ (m rjJ (x ptI (r ptI ptI)))) (D 12 rjN rjN)
abbrev ptJ:=C 27 NG NG
abbrev rjO:=o VS oB
abbrev ptK:=G 4 oE (G 4 oE (G 4 oE (G 4 oE phC)))
abbrev rjP:=c tT Lv
abbrev ptL:=g tT (e rjP rjP)
abbrev rjQ:=b (B 21 (my 7 18 15) (D 12 (h (H 3 p49 (S 3 AZ VS)) rjO) (A 4 qy0 (G 4 oE ptK)))) ptL
abbrev NH:=b ptL ptL
abbrev rjR:=b NH NH
abbrev ptM:=f (f aZ pgF) ps3
abbrev rjS:=my 3 37 19
abbrev rjT:=v (B 4 (my 4 75 61) (p ptM ptM)) (f (g rjS (e rjS (b plT gB))) (B 1 (my 4 38 28) (E 1 (my 2 38 24) qG4)))
abbrev rjU:=f (b aZ KU) BR
abbrev rjV:=v rjU rjU
abbrev rjW:=c (my 3 19 15) Bg
abbrev rjX:=my 3 75 50
abbrev rjY:=my 2 9 1
abbrev rjZ:=my 2 19 3
abbrev rj0:=my 2 38 6
abbrev rj1:=b tK ps4
abbrev rj2:=x (b (b (b (e rjY rjY) eI) (e rjZ rjZ)) (e rj0 rj0)) (r rj1 rj1)
abbrev ptN:=B 2 rj2 rj2
abbrev rj3:=my 3 76 19
abbrev ptO:=C 30 (b (b (C 21 rjQ rjQ) (d NH NH)) (d rjR rjR)) (A 15 (w (y rjT rjT) (v (B 4 (my 8 75 58) (p rjV rjV)) (g (b (f aC gS) qMJ) (d (b (e (my 3 37 21) (b jX bI)) (b rjW rjW)) (c rjX (c rjX (mz 3 75 2))))))) (C 7 (D 4 ptN ptN) (t ptN (c (d (f (f BD BD) qQP) (c rj3 rj3)) (b (c LI (my 6 38 19)) (b (b EO pd4) qDA))))))
abbrev rj4:=C 126 (C 54 ptJ ptJ) (C 72 ptJ ptO)
abbrev rj5:=B 468 (C 198 (B 90 (B 45 (C 27 (C 15 ps6 ps6) (C 12 ps6 (A 6 (h (p (f (d nW Io) (b (d pX sA) (c riM riM))) (v riN riN)) riR) (h riR (p (v (c (ml 3 38 0 78 13 0) pdR) ps7) (v ps7 ps7)))))) ptB) (B 45 ptB ptB)) (C 99 rjG rjG)) (B 234 rj4 rj4)
abbrev NI:=h (c (mz 3 75 3) (my 3 75 75)) (b (b (h aO pe9) aY) (b AO zC))
abbrev rj6:=mz 2 38 1
abbrev rj7:=j (b (b AL d1) (e KV KV)) (j (e rj6 rj6) (j d1 (j aM qGE)))
abbrev ptP:=p rj7 rj7
abbrev NJ:=C 8 (u NI ptP) (u ptP ptP)
abbrev CI:=my 15 151 148
abbrev ptQ:=k (k NI NI) (d NI (b rjH ri0))
abbrev ptR:=mz 9 9 2
abbrev ptS:=c (z g2 Re) (c ptR (c ptR ptR))
abbrev ptT:=g Ff JI
abbrev ptU:=o ptS (e ptT (O 0 t8 t8))
abbrev rj8:=b ptU ptU
abbrev rj9:=my 6 38 9
abbrev ptV:=my 9 38 11
abbrev ptW:=f (b (b (i ptS ptS) ptU) rj8) (b (c (d (f rT qLX) (c rj9 rj9)) (c ptV (c ptV ptV))) rj8)
abbrev rkA:=e pb0 pb0
abbrev rkB:=E 15 sZ (F 8 (G 7 kV (G 7 kV (S 7 kV qMT))) (D 4 ptK ptK))
abbrev rkC:=mz 15 19 15
abbrev ptX:=c rkC (my 15 19 19)
abbrev NK:=c rkC (c ptX ptX)
abbrev rkD:=b (F 15 rkA (E 15 sZ rkB)) NK
abbrev NL:=q tN tN
abbrev rkE:=b dZ Lb
abbrev NM:=e pd5 vX
abbrev rkF:=b cX f3
abbrev rkG:=b (h aC rgP) p8
abbrev rkH:=my 3 75 39
abbrev rkI:=f prM prM
abbrev ptY:=b TH H0
abbrev rkJ:=b pf5 qJH
abbrev rkK:=x (my 2 76 59) (f rkJ rkJ)
abbrev rkL:=B 2 rkK rkK
abbrev ptZ:=A 15 (C 7 (m (y (b pgB qGW) (k ptM (j (f dR gS) (f BF BF)))) (k (e (my 3 75 42) (b (b aC Kl) p8)) (e (h (b hC bI) (b rgP kW)) (e (my 2 75 58) (b (b aZ iN) NL))))) (B 6 (d (f (b aZ iL) qBG) (b (d rkE rkE) (d NL (d NL NL)))) (k (t (b (b (b h6 NM) iD) (b rkF rkF)) rkG) (l rkH (t rkH rkG))))) (C 8 (B 7 (my 7 76 59) (c (u (f (f gR gR) pfN) (j rkI rkI)) (b (b (b pF m4) ptY) (b ptY ptY)))) (D 4 rkL rkL))
abbrev rkM:=C 30 (A 15 (A 15 (b (F 15 rkA rkB) NK) rkD) (b rkD (b NK NK))) ptZ
abbrev rkN:=B 99 rkM (B 75 (C 15 ptQ NJ) rkM)
abbrev rkO:=b (b aC Bk) pfE
abbrev rkP:=c A4 A4
abbrev rkQ:=c (my 9 15 12) (o jF (z aL p01))
abbrev CJ:=my 3 15 8
abbrev pt0:=c Ng po0
abbrev NN:=b fW aA
abbrev rkR:=h (F 3 rkQ (d (l CJ (b x7 hU)) pt0)) (F 3 rkQ (d (l CJ (l CJ (t CJ NN))) pt0))
abbrev rkS:=g rjE (e ptG ptG)
abbrev rkT:=my 3 38 27
abbrev rkU:=c rkT rkT
abbrev pt1:=f (b (b (b (O 0 jH jH) (z jH (c c6 Kx))) (b ptT ptT)) rkS) (b (e (b (E 1 qe9 p6C) (c pr4 (my 4 20 5))) (e rkU rkU)) rkS)
abbrev rkV:=p pt1 (v pt1 pt1)
abbrev rkW:=B 27 NG NG
abbrev pt2:=D 54 (B 6 (A 12 (s (l (e (my 3 75 49) (b qGX (b dZ (b aA psJ)))) (e (j (f aC Ll) qGQ) (g (my 2 75 49) (b qGV ps4)))) (s (e rkO rkO) (h (h Bc (h dG (j tG (F 1 B9 B9)))) (f qH3 (e iK rkP))))) (A 6 rkR rkR)) (m rkV rkV)) rkW
abbrev pt3:=D 54 (B 39 ptZ (B 30 ptQ ptZ)) rkW
abbrev rkX:=C 123 pt2 pt3
abbrev rkY:=B 204 rkX rkX
abbrev rkZ:=b m7 cW
abbrev rk0:=b rkZ rS
abbrev NO:=f (b Nv Nv) (b rk0 uN)
abbrev pt4:=b e2 bL
abbrev rk1:=b pt4 b0
abbrev NP:=h (c (mz 3 46 3) (my 3 46 46)) (h HH rk1)
abbrev rk2:=my 6 46 22
abbrev CK:=b fS (e oS oS)
abbrev pt5:=d CK CK
abbrev rk3:=d CK pt5
abbrev rk4:=d NP (b (c rk2 rk2) rk3)
abbrev NQ:=k (v NO NO) rk4
abbrev pt6:=w NQ NQ
abbrev rk5:=mz 6 8 1
abbrev rk6:=b bN c4
abbrev rk7:=e rk6 rk6
abbrev rk8:=o (c (mz 11 11 4) (d yH (o h6 (c rk5 rk5)))) (i rk7 rk7)
abbrev rk9:=b (B 1 (my 3 23 14) rk0) (c (my 3 24 16) uN)
abbrev pt7:=my 8 47 17
abbrev pt8:=f (b rk8 rk8) (g rk9 (c pt7 (c pt7 pt7)))
abbrev rlA:=B 1 pt8 pt8
abbrev rlB:=B 20 NQ (B 10 pt6 pt6)
abbrev pt9:=r NO NO
abbrev puA:=c (mz 6 23 3) MQ
abbrev NR:=b ES cL
abbrev rlC:=my 2 12 3
abbrev rlD:=e rlC rlC
abbrev puB:=E 1 vI t6
abbrev rlE:=h puA (m (my 6 24 13) (l (b NR rlD) (f (f puB puB) (b puB bY))))
abbrev puC:=k pt9 (h (b puA puA) rlE)
abbrev NS:=C 10 (y (p pt9 pt9) puC) (y puC puC)
abbrev puD:=B 19 NS NS
abbrev CL:=B 57 puD (B 38 NS puD)
abbrev puE:=C 95 (C 50 (D 5 (B 10 NQ pt6) (t rlA (B 2 pt8 rlA))) (D 25 rlB rlB)) CL
abbrev rlF:=B 165 puE puE
abbrev rlG:=b yH pk5
abbrev rlH:=d (f HA iO) rlG
abbrev puF:=b nT b1
abbrev CM:=d puF puF
abbrev rlI:=h (p rlH rlH) (d (d prU CM) (b qO W1))
abbrev rlJ:=my 14 23 18
abbrev rlK:=mz 7 14 6
abbrev rlL:=mz 12 14 9
abbrev NT:=b vP vP
abbrev CN:=f nT iO
abbrev rlM:=p (d oQ oQ) (d WO AQ)
abbrev rlN:=A 4 (k (b WP NT) (l puF (x CN (r CN CN)))) (F 2 rlM rlM)
abbrev rlO:=my 14 47 36
abbrev rlP:=b (b a7 h6) xX
abbrev puG:=c (mz 3 24 1) (my 3 24 8)
abbrev puH:=f (b rlP rlP) (b (b rkZ xX) puG)
abbrev puI:=r puH puH
abbrev puJ:=B 21 (A 7 (c rlI (b (c rlJ rlJ) (i (d qVD (c rlK rlK)) (c rlL rlL)))) (c rlN (c rlO rlO))) (B 7 (A 7 rlI rlN) (u (x puH puI) (p puI puI)))
abbrev NU:=my 5 23 10
abbrev rlQ:=c NU (b H5 qV5)
abbrev rlR:=o BY Bx
abbrev rlS:=mz 10 13 4
abbrev rlT:=c NU NU
abbrev rlU:=e NU (c rlT rlT)
abbrev rlV:=e Lw Lw
abbrev rlW:=b (z nE qE8) (i rlV rlV)
abbrev rlX:=mz 10 11 4
abbrev rlY:=mr 5 7
abbrev rlZ:=H 1 pC (c rlY xI)
abbrev rl0:=B 2 (c rlX rlX) (v rlZ rlZ)
abbrev rl1:=b cN cN
abbrev rl2:=e (b qK Xn) rl1
abbrev rl3:=my 5 23 5
abbrev rl4:=d (f Xx (d (q Qp bH) plA)) (c rl3 rl3)
abbrev NV:=my 7 47 36
abbrev rl5:=b z7 hY
abbrev rl6:=b r7 bL
abbrev rl7:=f rl6 rl6
abbrev rl8:=b CE b1
abbrev rl9:=f rdX rl8
abbrev rmA:=b pfT pfT
abbrev rmB:=c NV NV
abbrev rmC:=e (B 7 NV (c (u (j rl5 rl7) (p rl9 rl9)) (b (b (o cH tE) Ia) rmA))) (c NV (c rmB rmB))
abbrev puK:=my 2 93 78
abbrev rmD:=b rX b1
abbrev NW:=b CF rmD
abbrev rmE:=f Fj Fj
abbrev puL:=E 6 puK (h (x NW (r NW NW)) (d (j (b z7 a2) rmE) (b (b gI a2) CG)))
abbrev puM:=E 6 puK (E 6 puK puL)
abbrev rmF:=b (n eM EL) j6
abbrev puN:=f (b rmF rmF) (E 1 (my 3 47 22) rk9)
abbrev rmG:=B 6 puM puM
abbrev puO:=f qcA (b pnU vX)
abbrev rmH:=r puO puO
abbrev rmI:=c Li pgT
abbrev rmJ:=O 1 a7 kP
abbrev rmK:=my 4 12 6
abbrev rmL:=g (my 3 12 9) (c rmK Hh)
abbrev rmM:=w (my 10 47 24) (h (b (i (F 1 rmJ rmJ) B2) qvZ) (d (l (my 3 24 18) (f (f oC oC) (b oC gE))) (b rmL rmL)))
abbrev puP:=A 5 (c (k rmH (x puO rmH)) (b (o (g bZ (g bZ (g bZ UX))) rmI) (c (mz 10 24 5) (my 10 24 12)))) rmM
abbrev puQ:=g eU (g eU Nv)
abbrev rmN:=my 2 24 11
abbrev puR:=h (b puQ puQ) (h puQ (l (e rmN rmN) rk1))
abbrev rmO:=m puR puR
abbrev rmP:=E 9 rmO (D 6 puR rmO)
abbrev rmQ:=D 40 (D 24 (m puM (x puN (r puN puN))) (B 12 rmG rmG)) (E 30 puP (D 15 rmP rmP))
abbrev rmR:=my 2 46 22
abbrev rmS:=b (e rmR rmR) CK
abbrev rmT:=e eU eU
abbrev puS:=j rcY (j rmT (j b9 (f j3 j3)))
abbrev puT:=x rmS puS
abbrev puU:=my 3 23 8
abbrev rmU:=O 0 cD cD
abbrev rmV:=b rmU rmU
abbrev NX:=f (b (b (o p0 gJ) j6) (b j6 j6)) (g (mr 3 47) (b (e puU (c puU puU)) (b rmV rmV)))
abbrev rmW:=l (B 2 puT puT) (r puT NX)
abbrev rmX:=b p7K qCW
abbrev rmY:=my 6 38 15
abbrev rmZ:=my 3 38 6
abbrev rm0:=i L1 L1
abbrev NY:=b f5 f5
abbrev rm1:=n bH RO
abbrev puV:=c (F 3 rm0 (d (l i4 z1) NY)) (i KG (i rm1 rm1))
abbrev rm2:=F 3 (F 2 (i (z (O 0 pA F1) RB) (e qKY qKY)) rl0) puV
abbrev rm3:=my 4 4 0
abbrev rm4:=b (c rm3 rm3) bQ
abbrev rm5:=v (c rmK NC) (g iO NM)
abbrev rm6:=j (f (d fK pbR) (i (f i8 pf8) (d rm4 rm4))) (f rm5 rm5)
abbrev rm7:=i m7 cK
abbrev puW:=mz 4 24 2
abbrev rm8:=i (d gL (b qA qA)) qPB
abbrev rm9:=h (p (b qDN (i rE rE)) (p rlG (j (o eA d8) (f rm7 rm7)))) (p (d (e ph1 psT) (g rg4 (c (my 4 24 12) puW))) (f rm8 rm8))
abbrev rnA:=C 42 (C 13 (C 7 rmW rmW) (C 10 (x NX (r NX NX)) puP)) (A 21 (F 10 (s (k (f rmX rmX) (m rmY (m rmY (d qCQ (c rmZ rmZ))))) (h puV puV)) (F 5 rm2 rm2)) (C 10 (y (m rm6 rm6) rmM) (w rm9 rm9)))
abbrev rnB:=B 69 rnA rnA
abbrev rnC:=B 138 rnB rnB
abbrev rnD:=my 38 46 24
abbrev puX:=d pt5 pt5
abbrev rnE:=d puX puX
abbrev puY:=b (c rnD rnD) (d rk3 (d rnE rnE))
abbrev puZ:=k (k NP NP) rk4
abbrev CO:=my 7 93 78
abbrev rnF:=b t6 dQ
abbrev rnG:=f NW (f rmD (q CE b9))
abbrev pu0:=O 0 gJ MH
abbrev pu1:=i pu0 pu0
abbrev pu2:=b PO pu1
abbrev rnH:=S 1 (W 0 dJ e0) E8
abbrev rnI:=e NR NR
abbrev rnJ:=f (b pu2 pu2) (f pu2 (b (e (b (B 1 jJ rnH) gJ) (e rnI rnI)) pu1))
abbrev rnK:=p (B 7 CO (B 7 CO (B 7 CO (B 7 CO (B 7 CO (u (j (b (b GV hY) HH) (f (f bC rnF) (b Fj b0))) (p rnG rnG))))))) (r rnJ rnJ)
abbrev rnL:=my 10 46 24
abbrev rnM:=E 7 rmS (u NP (p puS puS))
abbrev rnN:=f t6 t6
abbrev rnO:=j uE rnN
abbrev rnP:=my 3 46 12
abbrev rnQ:=mz 6 46 3
abbrev rnR:=l (b cT gB) (b rfU (b (b nU c4) (b nP nP)))
abbrev rnS:=mz 6 24 3
abbrev pu3:=b (b q4R (c pcJ pcJ)) (c rnS rnS)
abbrev rnT:=E 35 puP (D 35 (b (c rnL rnL) (d CK puX)) (D 21 (B 7 rnM rnM) (A 12 (D 6 (c (d (f rnO rl5) (c rnP rnP)) (c rnQ rnQ)) (t rnR rnR)) (D 6 (m pu3 pu3) (m pu3 rlE)))))
abbrev rnU:=f (b CF rmT) (f p9J (b CE b9))
abbrev rnV:=b Vu b1
abbrev pu4:=f rnV rl8
abbrev pu5:=f (b CN rnV) pu4
abbrev pu6:=my 2 93 65
abbrev rnW:=x pu6 (x pu6 (x pu6 pu5))
abbrev rnX:=B 6 puL puL
abbrev rnY:=B 39 puZ (C 24 (D 8 (B 7 (my 7 93 54) (u (j (b (b GV a2) (b bV aB)) (j (b b8 aC) rmE)) (D 2 rnU rnU))) (E 4 (D 2 pu5 pu5) (B 2 rnW rnW))) (D 12 rnX rnX))
abbrev NZ:=f bC (b cO aG)
abbrev rnZ:=d CM CM
abbrev pu7:=my 3 23 11
abbrev pu8:=my 3 12 6
abbrev pu9:=e a2 a2
abbrev rn0:=d (l pu8 (q qEO c4)) pu9
abbrev pvA:=my 3 23 10
abbrev rn1:=h sV rC
abbrev rn2:=B 12 (d (d (f rnO NZ) (b CM CM)) (b rnZ rnZ)) (A 6 (k (l (e pu7 (c pu7 pu7)) (b U6 iG)) (h (g W6 (n mZ (g dB eK))) rn0)) (k (l (e pvA (c pvA pvA)) (b rn1 pu9)) (h (g psR (g psR (o oG s8))) rn0)))
abbrev rn3:=f CN (b (q eE a4) b1)
abbrev rn4:=x (my 2 47 37) (r pu4 pu4)
abbrev rn5:=B 2 rn4 rn4
abbrev rn6:=C 8 (B 7 (my 7 47 37) (c (u (j NZ rl7) (p rn3 rn3)) (b (b qzT Ia) rmA))) (D 4 rn5 rn5)
abbrev rn7:=A 30 (C 15 rn2 rn2) (C 15 rn6 rn6)
abbrev rn8:=b (n B9 (i eM eM)) qK6
abbrev pvB:=r rn8 rn8
abbrev rn9:=F 4 (d (e (f (e bW bW) tY) (c (mz 4 19 3) qE0)) (c tT (c tT dF))) (p pvB pvB)
abbrev roA:=E 1 (my 2 19 14) (f pL (g jU bZ))
abbrev roB:=my 7 19 5
abbrev roC:=c roB roB
abbrev roD:=my 10 12 9
abbrev pvC:=q bH bH
abbrev roE:=i mY mY
abbrev roF:=b (b pfD d4) (b roE roE)
abbrev roG:=p (b AS (i LK LK)) (v roF roF)
abbrev roH:=my 11 19 7
abbrev roI:=my 5 11 3
abbrev roJ:=my 10 11 3
abbrev roK:=g bS cE
abbrev roL:=b nB (i roK roK)
abbrev N0:=i BN BN
abbrev roM:=mz 5 11 1
abbrev CP:=mr 2 12
abbrev roN:=f (c roM roM) (g CP (g i4 rS))
abbrev roO:=p (b SV N0) (v roN roN)
abbrev roP:=g eI q5
abbrev roQ:=F 2 (c (F 3 rm0 (k NY (k pnO HV))) (i KG rmI)) (p (b p85 (c roP roP)) pvB)
abbrev roR:=A 19 (F 9 (F 5 rn9 rn9) (F 4 (F 3 (g (r roA roA) (c roC roC)) (m (my 12 19 12) (F 3 (i qHX qHX) (m roD (k (d pvC pvC) qK1))))) (B 2 roG roG))) (F 10 (F 4 (F 3 (B 2 (c roH roH) (i (d (v HA HA) (c roI roI)) (c roJ roJ))) (c (d (h pe5 (i m1 wO)) Lt) (d roL roL))) (B 2 roO roO)) (F 5 roQ roQ))
abbrev roS:=B 38 roR roR
abbrev roT:=F 437 (D 342 (B 95 (B 19 puD (B 19 puY (B 19 puY (B 19 puY NS)))) CL) (D 216 (B 90 (B 18 (C 9 puZ puZ) (C 9 rnK rnK)) (C 45 rnT rnT)) (B 120 (C 48 rnY rnY) (B 60 rn7 rn7)))) (D 247 (B 95 CL CL) (B 152 CL (B 76 roS roS)))
abbrev snC:=O 1862 (O 996 (B 330 rlF rlF) (B 552 (B 165 (C 146 (C 63 (D 35 puJ puJ) (D 28 puJ (A 14 (A 7 (D 2 (c qv0 (d rlQ rlQ)) (c (b (v rlR rlR) (c rlS rlS)) (e rlU rlU))) (D 2 (w rlW (h rl0 (l rl2 (e pgU rl2)))) (B 2 rlW (B 1 rl4 rl4)))) (D 7 rmC rmC)))) (C 73 rmQ rmQ)) puE) (B 276 rnC rnC))) (B 931 roT roT)
lemma swU:Aug 93 151 241 7007 0 0 0:=F 3518 (B 1773 (B 858 rj5 rj5) (C 816 (B 564 (C 162 (B 174 (C 12 (B 15 (B 15 NJ NJ) (B 15 CI (B 15 CI (B 15 CI (B 15 CI (B 15 CI NJ)))))) (m ptQ (x ptW (r ptW ptW)))) rkN) (D 81 pt2 pt2)) (C 318 (D 123 pt3 pt3) (B 174 (B 72 ptO ptO) rkN))) (D 408 rkY rkY))) snC
abbrev roU:=f plF (b (z (o e6 wD) (e mY mY)) (g eG (e xA xA)))
abbrev roV:=b b2 aQ
abbrev pvD:=f e6 e6
abbrev pvE:=G 2 dJ pvD
abbrev pvF:=T 2 aQ (q pvE aI)
abbrev roW:=j (f roU roU) (g (x (my 2 59 38) (j roV pvF)) (b (b kI Bq) (b Bq Bq)))
abbrev oU:=e fP fP
abbrev roX:=r l9 l9
abbrev roY:=q roX aI
abbrev roZ:=j oU (T 2 aQ roY)
abbrev pvG:=mz 4 29 3
abbrev pvH:=c pvG pvG
abbrev ro0:=B 4 (my 6 59 44) (e (p roZ roZ) (T 0 (e pvH pvH) (b s7 s7)))
abbrev ro1:=A 8 (D 4 roW roW) (A 4 ro0 ro0)
abbrev pvI:=C 16 ro1 ro1
abbrev ro2:=C 32 pvI pvI
abbrev ro3:=c rY plO
abbrev ro4:=b ro3 ro3
abbrev N1:=o zZ iJ
abbrev CQ:=mz 6 15 5
abbrev ro5:=c CQ (c CQ CQ)
abbrev ro6:=c N1 ro5
abbrev ro7:=b (n (B 1 tM tM) ro4) ro6
abbrev ro8:=c pqI gN
abbrev ro9:=c pqI ro8
abbrev rpA:=b (n zI ro4) ro6
abbrev rpB:=h ro9 (G 3 rR (n zI pg8))
abbrev rpC:=o pf2 tF
abbrev rpD:=my 3 235 95
abbrev pvJ:=mz 3 29 1
abbrev rpE:=e pvJ (c pvJ pvJ)
abbrev pvK:=my 3 30 25
abbrev rpF:=l rpD (l rpD (h (c (my 3 117 108) (b (b t3 sS) (c (mz 3 60 3) (my 3 60 60)))) (b (h rpE (m pvK (b qS a3))) (b rpE (b pdG pdG)))))
abbrev rpG:=s (A 11 (A 6 (j ro7 ro7) (h (h ro9 (c (b pYQ m3) ro5)) rpA)) (A 5 (h rpB rpA) (j rpB (f rpC rpC)))) (t rpF rpF)
abbrev pvL:=c (my 4 12 12) (mz 4 12 4)
abbrev N2:=o DF pvL
abbrev rpH:=h N2 DT
abbrev k8:=e t5 eT
abbrev rpI:=q k8 k8
abbrev rpJ:=g (mz 2 30 2) cI
abbrev rpK:=e rpJ rpJ
abbrev pvM:=b pkA qyO
abbrev N3:=e aS uJ
abbrev rpL:=b pvM (b N3 N3)
abbrev rpM:=c (my 4 29 29) (mz 4 29 4)
abbrev CR:=q eE aM
abbrev rpN:=q CR aQ
abbrev rpO:=b y4 y4
abbrev pvN:=e rpO rpO
abbrev rpP:=b (n g8 pmA) qAP
abbrev rpQ:=A 7 (A 4 (e (b rpH (b q5Z n0)) (b rpI rpK)) (D 2 rpL rpL)) (D 4 (f (j rpM (v rpN rpN)) (f rpM (b (b Ud fO) kB))) (h (b (b (b qAO eS) pvN) raR) (j (b (n Kf Nd) Bj) (f rpP rpP))))
abbrev uQ:=my 17 97 50
abbrev rpR:=b q5S b9
abbrev rpS:=mz 4 50 2
abbrev pvO:=B 4 (my 4 97 50) (b (b (D 2 rpR rpR) (c puW puW)) (c rpS rpS))
abbrev rpT:=b oK oK
abbrev rpU:=b (b zQ rpT) (g (my 2 54 54) (g (mz 2 54 2) qdQ))
abbrev pvP:=C 9 (u pvO pvO) (y pvO (w (my 5 97 50) rpU))
abbrev pvQ:=B 17 uQ pvP
abbrev pvR:=B 17 uQ (B 17 uQ pvQ)
abbrev pvS:=B 17 uQ pvR
abbrev pvT:=C 17 pvS pvS
abbrev rpV:=B 34 (C 17 pvP pvP) (C 17 pvQ pvQ)
abbrev pvU:=B 17 uQ pvS
abbrev rpW:=B 34 rpV (C 17 pvU pvU)
abbrev rpX:=B 68 pvT rpV
abbrev pvV:=my 5 97 47
abbrev rpY:=c pvV pvV
abbrev rpZ:=c (my 10 12 12) (mz 10 12 10)
abbrev rp0:=c (my 10 24 24) (mz 10 24 10)
abbrev pvW:=C 10 rpY (A 5 (b (b (i (E 5 cG MO) iJ) rpZ) rp0) (A 5 rp0 (A 5 rpZ (i (E 5 x5 MO) (i xL xL)))))
abbrev rp1:=B 10 pvW pvW
abbrev N4:=i eK eK
abbrev rp2:=b N4 N4
abbrev N5:=C 15 (c pvV rpY) (A 10 (b (b (F 5 IX pjX) N4) rp2) (A 10 rp2 (A 10 N4 (F 5 qSM pjY))))
abbrev rp3:=D 45 (B 20 rp1 rp1) (B 30 N5 (B 15 N5 N5))
abbrev rp4:=C 85 rp3 rp3
abbrev rp5:=B 17 uQ pvU
abbrev pvX:=mr 2 48
abbrev pvY:=my 2 48 24
abbrev rp6:=b pqV pqV
abbrev pvZ:=b rp6 rp6
abbrev pv0:=b v4 a2
abbrev rp7:=d pv0 pv0
abbrev rp8:=d rp7 rp7
abbrev rp9:=i rp8 rp8
abbrev pv1:=b NY NY
abbrev rqA:=b pv1 pv1
abbrev pv2:=b aW aS
abbrev rqB:=b NN a3
abbrev rqC:=d (h pv2 rqB) (b (b gI aC) sS)
abbrev rqD:=k rqC rqC
abbrev rqE:=s rqD rqD
abbrev pv3:=b a8 aG
abbrev CS:=f aB qyU
abbrev CT:=b bP aD
abbrev CU:=T 0 dW p9
abbrev rqF:=b e6 b9
abbrev pv4:=q rqF aQ
abbrev N6:=f CU pv4
abbrev CV:=q aT aQ
abbrev rqG:=q CV CV
abbrev pv5:=b dW bJ
abbrev rqH:=b rqG (b pv5 n6)
abbrev pv6:=e (my 2 117 91) rqH
abbrev rqI:=mz 4 14 2
abbrev N7:=c rqI rqI
abbrev CW:=b b2 jS
abbrev rqJ:=f CW pv4
abbrev pv7:=l rqH (j (b (f N7 (b qOP fM)) (e CW CW)) (r rqJ rqJ))
abbrev rqK:=k pv7 pv7
abbrev k9:=T 1 aT rqF
abbrev rqL:=f (b k9 CU) N6
abbrev pv8:=my 29 97 66
abbrev pv9:=d kO kO
abbrev pwA:=d kO (d pv9 pv9)
abbrev rqM:=g fP (g fP (d kO (d pwA pwA)))
abbrev rqN:=c (mz 3 24 3) (my 3 24 24)
abbrev rqO:=j BX (T 2 b9 (T 2 a4 pvE))
abbrev pwB:=p rqO rqO
abbrev pwC:=u (h rqN (h a2 Fb)) pwB
abbrev rqP:=u pwB pwB
abbrev pwD:=B 29 pv8 (B 29 pv8 (B 29 pv8 (A 29 (i rqM rqM) (C 15 (C 7 pwC pwC) (C 8 pwC rqP)))))
abbrev pwE:=my 2 97 66
abbrev N8:=f (q (q iO b9) eR) (T 1 eR (q iO dW))
abbrev rqQ:=x pwE (x pwE (x pwE N8))
abbrev uR:=my 9 97 66
abbrev rqR:=b CG CG
abbrev N9:=b prT bP
abbrev Oa:=F 72 (C 29 pwD pwD) (C 43 pwD (C 18 (B 15 pvW N5) (C 9 (D 4 rpU (B 2 rqQ rqQ)) (B 9 uR (B 9 uR (B 9 uR (y (D 2 N8 N8) (l N8 (h rqR (h gB N9))))))))))
abbrev rqS:=B 130 (C 25 (A 24 (F 1 (d (d (d (r pvX pvX) (g pvY (b uN uN))) pvZ) (b rp9 rp9)) (d (d (g pvX (e pvY pvY)) (d rqA rqA)) (d pvZ pvZ))) (C 12 rqE rqE)) (C 13 (s (d (h (d (f (b B6 pv3) CS) (b CT CT)) (x N6 (r N6 N6))) (d pv6 pv6)) rqK) (C 7 rqK (u pv7 (u pv6 (D 2 rqL rqL)))))) Oa
abbrev uS:=my 5 97 31
abbrev pwF:=my 5 97 85
abbrev rqT:=b Rj Rj
abbrev rqU:=b F3 b0
abbrev rqV:=c (mz 3 25 3) (my 3 25 25)
abbrev pwG:=my 15 97 66
abbrev rqW:=c pwG pwG
abbrev pwH:=my 31 97 66
abbrev rqX:=c pwH pwH
abbrev sn2:=d (d (E 5 uS (E 5 uS (E 5 uS (E 5 uS (E 5 uS (E 5 uS (w pwF (w pwF (w pwF (k (f (b ph1 eR) (f eR ph2)) (h (b rqT rqT) (b rqU rqV)))))))))))) (c pwG (c rqW rqW))) (c pwH (c rqX rqX))
abbrev pwI:=b tP tP
abbrev rqY:=b pwI pwI
abbrev rqZ:=b Qq h6
abbrev rq0:=f (b rqY rqY) (b (b (B 1 (my 5 12 4) (E 1 rlD rqZ)) (g (my 3 12 10) (b lL lL))) (c pkJ (c pkK pkJ)))
abbrev rq1:=r rq0 rq0
abbrev rq2:=c uR uR
abbrev rq3:=c uR (c rq2 rq2)
abbrev rq4:=d (p rq1 rq1) (d rq3 rq3)
abbrev rq5:=B 767 (F 442 (D 272 (B 102 (B 34 pvT pvT) rpW) (B 170 rpX rp4)) (D 238 (B 102 rpX rpW) (B 170 (B 34 (C 17 pvR pvR) (C 17 rp5 rp5)) rp4))) (B 403 (B 182 rqS rqS) (B 143 (B 130 Oa Oa) (B 13 Oa (F 8 sn2 (u rq4 rq4)))))
abbrev pwJ:=my 14 97 47
abbrev rq6:=c pwJ pwJ
abbrev rq7:=b x1 mM
abbrev rq8:=my 7 15 15
abbrev CX:=c (mz 7 15 7) rq8
abbrev pwK:=c (mz 7 31 7) Kn
abbrev Ob:=C 14 rq6 (A 7 (b (i (F 4 (o m1 x6) (p rq7 rq7)) qu6) qu7) (d (A 7 (c (mz 7 24 7) (my 7 24 24)) (A 7 W1 (H 7 kA wU))) (b (o cH CX) pwK)))
abbrev rq9:=B 14 Ob Ob
abbrev pwL:=B 28 rq9 rq9
abbrev rrA:=my 14 48 36
abbrev rrB:=mz 13 14 9
abbrev rrC:=my 14 25 25
abbrev pwM:=f (c (mz 3 48 1) (my 3 48 16)) (f puG (b rqZ ET))
abbrev pwN:=r pwM pwM
abbrev pwO:=my 7 97 66
abbrev rrD:=c pwO pwO
abbrev rrE:=c pwO (c rrD rrD)
abbrev lA:=my 3 14 7
abbrev CY:=d gN gN
abbrev pwP:=i CY CY
abbrev Oc:=e lA aB
abbrev rrF:=C 7 Oc sM
abbrev pwQ:=d (A 14 (b (i (d (E 7 lA sM) gN) CY) pwP) (A 14 pwP (F 14 CY (C 7 sM rrF)))) (c pwJ rq6)
abbrev rrG:=B 42 pwQ (B 21 pwQ pwQ)
abbrev rrH:=B 63 pwL rrG
abbrev rrI:=q eH aV
abbrev rrJ:=d rrI rrI
abbrev rrK:=g wR rrJ
abbrev rrL:=g hL pRE
abbrev rrM:=O 0 uA uA
abbrev Od:=mz 9 15 7
abbrev rrN:=i uA uA
abbrev rrO:=i gJ gJ
abbrev rrP:=k (h (c rrK rrK) (b (O 0 (m Vb (G 3 cL (l cL EW))) (e rrL rrL)) (O 0 rrM rrM))) (h (c Od (c Od (c Od (c Od (g aH (d h8 h8)))))) (t (b rrN rrN) (c pb9 (b rrO rrO))))
abbrev rrQ:=b (e psX psX) (i v9 v9)
abbrev rrR:=e F8 F8
abbrev rrS:=c I7 J7
abbrev rrT:=c (my 5 17 13) Ew
abbrev rrU:=d (b (g l7 (e xN cH)) IX) (d rrT rrT)
abbrev rrV:=g qZB bX
abbrev rrW:=n (i kL kL) (c rrV rrV)
abbrev rrX:=e rrW rrW
abbrev rrY:=e r8 r8
abbrev rrZ:=i rrY rrY
abbrev rr0:=my 6 12 5
abbrev rr1:=S 3 (O 0 rrX rrX) (m rrZ (c (d pt4 (c rr0 rr0)) rrZ))
abbrev rr2:=D 11 (B 6 rrP rrP) (F 6 (B 2 (F 3 (e rrQ rrQ) (e (h (e rrR rrR) (g qF tS)) (e rrS rrS))) (B 1 rrU rrU)) (t rr1 rr1))
abbrev rr3:=O 23 rr2 rr2
abbrev rr4:=O 46 rr3 rr3
abbrev pwR:=my 10 49 23
abbrev pwS:=my 19 49 23
abbrev rr5:=my 3 24 12
abbrev rr6:=my 3 14 0
abbrev rr7:=b NT NT
abbrev pwT:=c (my 6 13 13) (mz 6 13 6)
abbrev pwU:=my 17 49 23
abbrev rr8:=f pLA (f aD (b iC bP))
abbrev rr9:=my 3 68 15
abbrev rsA:=b rbC m2
abbrev rsB:=b rsA rsA
abbrev rsC:=mz 12 17 5
abbrev rsD:=b (d pW6 (o bK Kr)) (c rsC rsC)
abbrev rsE:=n (W 0 dJ bB) (a 0 z8 z8)
abbrev rsF:=b (b rsE rsE) (g c9 kF)
abbrev rsG:=my 5 68 15
abbrev rsH:=y (p (d (d rr8 (c rr9 rr9)) rsB) (f rsD rsD)) (p (d (d rr8 (b aJ pbJ)) (b rsF rsF)) (p rsB (g (f pY pY) (c rsG rsG))))
abbrev rsI:=W 0 dM t0
abbrev rsJ:=b HJ RY
abbrev rsK:=b rsJ rsJ
abbrev rsL:=g pg2 Lo
abbrev rsM:=n bY (c GK (i pmM pmM))
abbrev rsN:=i (i (z phH (e rsL rsL)) (a 0 p5 p6)) (i rsM rsM)
abbrev rsO:=my 8 12 4
abbrev rsP:=b (c rsO rsO) (d EV EV)
abbrev rsQ:=i Mv Mv
abbrev rsR:=o J8 qcQ
abbrev pwV:=g bM pSX
abbrev rsS:=k (c rsP rsP) (h (c N0 N0) (c rsR pwV))
abbrev rsT:=g oS uN
abbrev rsU:=my 5 49 32
abbrev pwW:=e b6 b6
abbrev pwX:=c Lh pwW
abbrev rsV:=i pwX pwX
abbrev rsW:=d (E 5 (b (c (my 4 24 15) rsT) (b j6 (n eM pRO))) (w rsU (w rsU (A 5 (b En En) (A 5 qW0 (A 5 c6 rV)))))) (b (b rsV rsV) (b (z dG (e phA phA)) (g Sk (g qB (e xR xR)))))
abbrev rsX:=F 10 (F 6 (p (d (e (l (my 3 34 14) (h (b rsI rsI) (m (my 3 18 16) Za))) (e pnA pnA)) (c rsK rsK)) (f rsN rsN)) (F 3 rsS rsS)) (y rsW rsW)
abbrev rsY:=my 8 24 9
abbrev rsZ:=d qX (c pc3 (my 4 12 9))
abbrev rs0:=b rsZ rsZ
abbrev rs1:=my 11 24 9
abbrev rs2:=i (k (c rsY rsY) (d rqU rs0)) (d rs0 (c rs1 rs1))
abbrev rs3:=mz 6 17 2
abbrev rs4:=b (b (g l4 pMW) jF) (c rs3 rs3)
abbrev rs5:=v rs4 rs4
abbrev rs6:=mz 3 10 1
abbrev pwY:=c rs6 rs6
abbrev rs7:=b (b (g Qp Rh) (d aA pwY)) paD
abbrev rs8:=b (b (n d9 yS) iJ) m2
abbrev rs9:=C 8 (h rs2 rs2) (u (j rs5 rs5) (p (f rs7 rs7) (x (my 2 68 55) (f rs8 rs8))))
abbrev rtA:=B 14 rs9 rs9
abbrev rtB:=B 28 rtA rtA
abbrev rtC:=B 372 (C 238 (D 98 (B 56 pwL pwL) (B 63 (B 21 Ob (B 7 Ob (d (B 7 (b (c rrA rrA) (b (i Xi (c rrB rrB)) (c rrC rrC))) (u (x pwM pwN) (p pwN pwN))) (d rrE rrE)))) rrG)) (D 119 rrH rrH)) (F 188 (F 92 rr4 rr4) (B 112 (B 42 (B 20 (F 11 (d (d (h (b ph5 ph5) (l rg5 (b rn1 iG))) (c pwR (c pwR pwR))) (c pwS (c pwS pwS))) (d (B 11 (my 17 49 36) (k rqP (k (b (c rr5 rr5) (b (o (z qv9 aE) pNQ) (c rr6 rr6))) (h rr7 (b prY pwT))))) (c pwU (c pwU pwU)))) (B 10 rsH rsH)) (B 21 rsX rsX)) (B 56 rtB rtB)))
abbrev rtD:=O 820 rtC rtC
lemma swV:Aug 97 141 235 6824 0 0 0:=E 6582 (C 114 (C 64 ro2 ro2) (C 60 (C 27 rpG rpG) (C 28 pvI (B 28 (ml 13 235 0 1122 149 0) (E 28 (ml 4 235 0 93 212 0) (C 14 rpQ rpQ)))))) (F 3280 (O 1651 rq5 rq5) (O 1640 rtD rtD))
abbrev rtE:=my 2 99 35
abbrev rtF:=h (h rr7 (b psD pwT)) (k qOJ (f (j pvL (r Gd Gd)) (b (b h2 f8) Kt)))
abbrev rtG:=E 12 (e rtE rtE) (s rtF rtF)
abbrev pwZ:=f (T 1 eR (q rdW dW)) (q qOL (e uP uP))
abbrev rtH:=my 12 99 35
abbrev rtI:=p pwZ pwZ
abbrev rtJ:=u rtI rtI
abbrev pw0:=mz 3 25 1
abbrev pw1:=h (b (b j4 j4) (e (my 3 25 13) (n a0 gB))) (b (m (my 3 25 22) N9) (e pw0 (c pw0 pw0)))
abbrev pw2:=my 10 99 59
abbrev rtK:=c (my 6 25 25) (mz 6 25 6)
abbrev pw3:=d dX dX
abbrev pw4:=my 9 99 59
abbrev rtL:=my 3 99 40
abbrev rtM:=l (f (b puG (b (b DY cH) k5)) (r (ml 2 50 0 27 37 0) (f psT (b pnU mW)))) (l rtL (l rtL pw1))
abbrev pw5:=my 12 99 59
abbrev rtN:=B 20 (C 18 (C 12 rtG rtG) (C 16 (d pwZ (c rtH rtH)) (C 8 rtJ rtJ))) (C 11 (s (d pw1 (c pw2 (c pw2 pw2))) (d (B 6 (ml 7 99 0 87 87 0) (E 6 (my 2 99 54) (h (b (b prY nQ) rtK) (b (h nQ pZH) rtK)))) (c pw4 (c pw4 pw4)))) (k (u rtM rtM) (d pw1 (c pw5 (c pw5 pw5)))))
abbrev rtO:=mz 6 58 5
abbrev rtP:=mz 14 58 11
abbrev rtQ:=mz 26 58 21
abbrev rtR:=mz 50 58 40
abbrev pw6:=my 3 99 69
abbrev pw7:=h (b (o aE zC) eJ) (b (h b0 DN) psU)
abbrev Oe:=b tR tR
abbrev rtS:=h Oe (H 3 eN pdQ)
abbrev pw8:=A 6 (h (b Oe Oe) (h Oe (H 3 eN uI))) (h rtS rtS)
abbrev pw9:=C 18 (t pw6 (m pw6 pw7)) (C 9 pw8 pw8)
abbrev rtT:=t pw7 pw7
abbrev rtU:=s rtT rtT
abbrev rtV:=my 6 49 41
abbrev rtW:=my 2 25 0
abbrev CZ:=b psV (e rtW rtW)
abbrev pxA:=d CZ (d CZ CZ)
abbrev rtX:=my 4 12 5
abbrev rtY:=e cW qVW
abbrev rtZ:=e (c rtX rtX) (b rtY rtY)
abbrev rt0:=o dV x2
abbrev rt1:=c lA lA
abbrev rt2:=my 3 25 11
abbrev rt3:=c rt2 rt2
abbrev rt4:=e rt3 rt3
abbrev pxB:=f (b (b rtZ rtZ) (c (my 5 25 10) (b pwI rt0))) (e (f rsT (f rl1 (g r0 rt1))) (b rt4 rt4))
abbrev rt5:=r pxB pxB
abbrev pxC:=d (h ppS p5U) Es
abbrev rt6:=d cU cU
abbrev pxD:=my 33 49 31
abbrev rt7:=my 2 18 3
abbrev C0:=b A5 (e rt7 rt7)
abbrev Of:=g aH Ay
abbrev rt8:=d (g cU (g cU (g C0 (e cU cU)))) (o raW (i Of Of))
abbrev rt9:=q CE dW
abbrev pxE:=my 10 25 13
abbrev ruA:=c pxE (c pxE pxE)
abbrev ruB:=my 3 25 12
abbrev pxF:=my 11 25 13
abbrev ruC:=d (l ruB (m (my 6 25 21) (h nQ (b prX l3)))) (c pxF (c pxF pxF))
abbrev ruD:=c psM (d g9 bY)
abbrev ruE:=i ruD ruD
abbrev uT:=b f3 k5
abbrev ruF:=my 3 50 23
abbrev pxG:=b vK vK
abbrev ruG:=b (g (my 2 24 14) (b pxG pxG)) uT
abbrev ruH:=f ruG (r (my 2 50 37) (e (mr 2 50) (my 2 50 25)))
abbrev ruI:=r ruH ruH
abbrev pxH:=p ruI ruI
abbrev pxI:=u (h (b (b ruE ruE) (g uT (e uT uT))) (m (my 6 50 35) (d (b N9 rqV) (c ruF ruF)))) pxH
abbrev Og:=C 8 pxI (u pxH pxH)
abbrev C1:=C 15 (C 7 pxI pxI) Og
abbrev ruJ:=mz 8 58 6
abbrev ruK:=mz 13 58 9
abbrev ruL:=mz 25 58 17
abbrev ruM:=mz 50 58 35
abbrev ruN:=B 29 C1 (B 29 (i (d (d (d fN (c ruJ ruJ)) (c ruK ruK)) (c ruL ruL)) (c ruM ruM)) C1)
abbrev Oh:=i pw3 pw3
abbrev ruO:=j (i Oh Oh) (i (d (r CP CP) psB) (d Cz Cz))
abbrev ruP:=b xP aS
abbrev pxJ:=n a5 aB
abbrev lB:=f aW pxJ
abbrev ruQ:=f ruP lB
abbrev ruR:=my 3 58 15
abbrev C2:=c (my 6 15 15) (mz 6 15 6)
abbrev ruS:=b kG C2
abbrev ruT:=mz 12 14 5
abbrev ruU:=b (q vE bD) aT
abbrev ruV:=F 4 (i (c ruT ruT) (i f9 (d SN SN))) (d (p ruU ruU) (o pbR (c (mz 11 18 11) (my 11 18 18))))
abbrev ruW:=my 10 49 22
abbrev ruX:=b hF IW
abbrev ruY:=y (d (b (j pvL (v iO iO)) (c (my 4 25 25) (mz 4 25 4))) (c ruW ruW)) (k (j (b MV MV) (j MV (v ruX ruX))) (h (g oS (b rsQ rsQ)) (h N0 pZI)))
abbrev ruZ:=A 14 (C 8 (k (j ruO ruO) (d (d ruQ (c ruR ruR)) (b ruS ruS))) (A 4 ruV ruV)) (F 7 ruY ruY)
abbrev ru0:=b bG aG
abbrev ru1:=l (my 3 29 14) (m (my 3 29 24) (b ru0 a3))
abbrev uU:=mz 6 29 3
abbrev ru2:=d (e ru1 (c pvG pvH)) (c uU (c uU (d kO pv9)))
abbrev ru3:=f N7 (g pqT a3)
abbrev C3:=T 1 aT (e pqT aH)
abbrev pxK:=v C3 C3
abbrev Oi:=c (mz 7 16 7) (my 7 16 16)
abbrev ru4:=b TN Oi
abbrev ru5:=n aF (n aF TO)
abbrev ru6:=my 7 12 9
abbrev ru7:=n aF pa5
abbrev ru8:=c ru6 (c ru6 ru7)
abbrev Oj:=f uL uL
abbrev ru9:=e sY kY
abbrev rvA:=mz 7 7 5
abbrev rvB:=c rvA (X 14 0 0 rvA (V tE))
abbrev C4:=mz 4 15 3
abbrev eW:=c C4 h8
abbrev pxL:=e eW eW
abbrev rvC:=n q1 qZ
abbrev rvD:=b rvC pdL
abbrev rvE:=g vQ (e C4 eW)
abbrev rvF:=mz 7 15 5
abbrev pxM:=g aH (d cR cR)
abbrev Ok:=c rvF pxM
abbrev rvG:=F 5 (F 2 (i ru8 ru8) (d (g Oj (b ru9 ru9)) (b rvB rvB))) (F 3 (p pxL (r rvD rvD)) (d rvE (c rvF Ok)))
abbrev rvH:=C 14 (C 9 (h ru2 ru2) (C 7 (e (f ru3 ru3) (c pbB pbB)) (c (u ruQ (j pxK pxK)) (b ru4 (b ru5 ru5))))) (A 7 rvG rvG)
abbrev rvI:=C 58 (B 29 ruZ ruZ) (A 29 rvH rvH)
abbrev rvJ:=B 116 rvI rvI
abbrev rvK:=B 232 (F 58 ruN ruN) rvJ
abbrev rvL:=B 58 C1 (B 29 C1 C1)
abbrev rvM:=B 174 rvJ (F 87 rvL rvL)
abbrev rvN:=O 0 tP tP
abbrev rvO:=e paH paH
abbrev pxN:=my 7 33 20
abbrev pxO:=c pxN (c pxN pxN)
abbrev rvP:=d (l (my 6 33 13) (b (b (O 0 yC rvN) (e pwW pwW)) (e rvO rvO))) (c pxO pxO)
abbrev rvQ:=mz 12 16 3
abbrev pxP:=my 5 33 20
abbrev rvR:=c pxP (c pxP pxP)
abbrev rvS:=e rvR rvR
abbrev Ol:=my 3 33 13
abbrev rvT:=g Ol (g Ol (g Ol (g Ol (b d2 Yx))))
abbrev rvU:=c rvT rvT
abbrev pxQ:=my 14 33 20
abbrev rvV:=k fX (b HV zC)
abbrev rvW:=k (c pxQ (c pxQ pxQ)) (d (m (my 6 33 27) rvV) (c (my 9 33 31) (b plJ (c (mz 9 20 9) (my 9 20 20)))))
abbrev rvX:=m rvW rvW
abbrev rvY:=F 12 (k (m rvP rvP) (e (c (h (c rvQ rvQ) (d pOJ pMV)) (d rvS rvS)) (e rvU rvU))) (B 6 rvX rvX)
abbrev rvZ:=F 21 rvY rvY
abbrev rv0:=b lI lI
abbrev rv1:=b (b NM lI) rv0
abbrev rv2:=e rv1 rv1
abbrev rv3:=d rv2 rv2
abbrev rv4:=z Kk pcR
abbrev rv5:=F 1 rv4 rv4
abbrev rv6:=n V3 (O 0 pJ Qw)
abbrev b4:=b aB aW
abbrev rv7:=b f0 aA
abbrev rv8:=h aW rv7
abbrev Om:=h b4 rv8
abbrev rv9:=t Om Om
abbrev pxR:=D 21 (c rv3 rv3) (B 12 (A 5 (j rv5 rv5) (A 5 (d eT eT) (H 3 (v rv6 rv6) (l fJ rjO)))) (s rv9 rv9))
abbrev C5:=b fR oP
abbrev rwA:=b hO hO
abbrev rwB:=T 2 aT (b pvD aM)
abbrev rwC:=B 2 (my 4 57 47) (p C5 (j (b rwA rwA) rwB))
abbrev rwD:=my 5 57 47
abbrev eX:=b b2 aT
abbrev pxS:=j eX rwB
abbrev iV:=c (mz 3 28 3) (my 3 28 28)
abbrev On:=b hI a6
abbrev Oo:=h aB On
abbrev rwE:=h iV Oo
abbrev rwF:=k pxS rwE
abbrev rwG:=O 1 Ej Ej
abbrev rwH:=c VO (c VO rP)
abbrev rwI:=B 1 oE ppD
abbrev rwJ:=C 57 (D 21 pxR pxR) (D 36 pxR (D 27 (D 5 (D 2 rwC rwC) (e (w rwD rwF) (c rwD (b (c (mz 5 27 5) (my 5 27 27)) q9P)))) (B 18 (y (p pxS pxS) rwF) (A 9 (j (d (A 4 (t fT rC) (j rwG rwG)) (b rwH rwH)) (o Ib phD)) (A 5 (F 4 phB (p Ib Ib)) (y s7 (h (O 1 rwI rwI) (G 3 pdJ (m IB qh0)))))))))
abbrev rwK:=d hS hS
abbrev uV:=c t5 rwK
abbrev pxT:=c l2 g4
abbrev pxU:=c l2 pxT
abbrev pxV:=b pxU pxU
abbrev pxW:=a 0 lK g5
abbrev rwL:=i (e (l z3 (n d6 bN)) AX) (X 21 0 0 lK (V pxW))
abbrev rwM:=F 6 (d (e qXX uV) pxV) (F 3 rwL rwL)
abbrev rwN:=B 9 rwM rwM
abbrev rwO:=mz 3 8 1
abbrev rwP:=c rwO rwO
abbrev rwQ:=b I5 rwP
abbrev rwR:=F 4 (e pxV pxV) (D 4 (c kG kG) (c (p rwQ rwQ) (e Oc Oc)))
abbrev rwS:=c riU riU
abbrev Op:=O 0 rwS rwS
abbrev rwT:=z fU MI
abbrev Oq:=mr 3 14
abbrev oV:=my 3 14 5
abbrev rwU:=c Oq oV
abbrev rwV:=r rwU rwU
abbrev rwW:=g Cb (i n8 n8)
abbrev rwX:=n sX (g q0 vG)
abbrev pxX:=E 1 Rm mF
abbrev rwY:=f (D 2 (mz 3 16 2) (f pxX pxX)) (r zL E6)
abbrev rwZ:=k rwY rwY
abbrev oW:=my 2 25 15
abbrev rw0:=g oW BW
abbrev rw1:=my 11 25 10
abbrev rw2:=F 5 (d (d (j b9 (T 2 a4 roX)) rw0) (c rw1 rw1)) (y (g oW (g oW (g oW (g oW (g oW rw0))))) (E 5 oW (y BW (h rgE pjZ))))
abbrev rw3:=B 14 (d (s rwZ rwZ) (g F5 (c (mz 10 33 5) hK))) (B 7 rw2 rw2)
abbrev rw4:=D 52 (F 17 (D 18 rwN rwN) (O 9 (B 4 rwR rwR) (B 6 (F 3 (i Op Op) (t (b rwT rwT) (b qI6 pg8))) (B 2 (i (p rwV rwV) (i pfQ AG)) (F 2 (i rwW rwW) (g (r Cu Cu) (b rwX rwX))))))) (B 26 rw3 rw3)
abbrev rw5:=e dX dX
abbrev rw6:=i rw5 rw5
abbrev rw7:=l Qi (l Qi G0)
abbrev rw8:=h (b rw6 rw6) (l MD (b rw7 Wv))
abbrev rw9:=m rw8 rw8
abbrev Os:=my 12 33 19
abbrev rxA:=c H7 qSD
abbrev uW:=O 0 hF bT
abbrev rxB:=S 1 Ga uW
abbrev pxY:=F 1 rxB rxB
abbrev rxC:=s (c (my 7 33 25) (b jR qrM)) (E 6 pMJ (j (j pxY pxY) (b pxY (g Zo GF))))
abbrev rxD:=B 6 rxC rxC
abbrev rxE:=m (mz 7 33 5) (d (h aD Uu) (e jC jC))
abbrev rxF:=mz 4 21 2
abbrev rxG:=i pA pA
abbrev rxH:=e lU lU
abbrev rxI:=t zR FL
abbrev rxJ:=l (b (o cZ fO) (c rxF rxF)) (h (e (b rxG rxG) rxH) (m F6 (l zR (l zR rxI))))
abbrev pxZ:=e cH cH
abbrev rxK:=i pxZ pxZ
abbrev rxL:=e AJ AJ
abbrev px0:=i rxL rxL
abbrev rxM:=j (b rxK rxK) (b (g lW px0) Cs)
abbrev rxN:=r d0 d0
abbrev px1:=my 7 15 6
abbrev Ot:=c px1 px1
abbrev rxO:=mz 13 15 8
abbrev rxP:=c (d ptC Ot) (c rxO rxO)
abbrev rxQ:=m rxP rxP
abbrev rxR:=b reL pP
abbrev rxS:=i AJ AJ
abbrev rxT:=n AI (b rxS rxS)
abbrev rxU:=c rxT rxT
abbrev rxV:=o pfD pHS
abbrev rxW:=F 2 W2 (v rxV rxV)
abbrev rxX:=B 2 rxW rxW
abbrev rxY:=B 48 (C 24 (D 9 (D 6 rw9 rw9) (B 9 (c Os (c Os Os)) (B 9 Os (b (S 9 pu8 (E 9 pu8 (B 9 roD (s (b f1 bY) (A 6 vP (k bG bG)))))) (d rxA rxA))))) (B 12 rxD rxD)) (C 25 (D 11 (D 6 (m rxE rxE) (B 6 (g wW (d F5 F5)) rxJ)) (D 7 (B 2 rxM rxM) (D 7 pxO (A 7 (c jR jR) (A 7 (c Hu Hu) (S 7 pxZ (E 7 RH (S 4 qeF (D 2 rxN rxN))))))))) (A 13 (O 6 rxQ rxQ) (D 8 (F 3 (c (v rxR rxR) (e rxU rxU)) (c (m (mz 9 13 6) rsR) (c pwV pwV))) (B 4 rxX rxX))))
abbrev oX:=my 7 33 24
abbrev rxZ:=b CX pU
abbrev rx0:=c oX (c oX rxZ)
abbrev rx1:=j bJ (T 2 aI (r v5 v5))
abbrev rx2:=D 7 (c oX (c oX rx0)) (B 7 (c oX (c oX oX)) (c (u (h aD (b cZ bP)) (D 2 rx1 rx1)) rxZ))
abbrev rx3:=D 7 rx2 rx2
abbrev rx4:=C 14 rx3 rx3
abbrev rx5:=my 8 16 10
abbrev rx6:=v (m (my 6 33 26) (h ppS R6)) (f (c (mz 8 16 5) (c rx5 rx5)) (o (z pxX FX) AC))
abbrev rx7:=c qEI Bt
abbrev px2:=my 9 33 20
abbrev rx8:=c cE cE
abbrev rx9:=O 0 rx8 rx8
abbrev px3:=O 0 eN eN
abbrev ryA:=h (b rx9 rx9) (b (z xY px3) pwX)
abbrev px4:=h riX (F 3 Ot riV)
abbrev ryB:=C 18 (B 9 (B 4 rx6 rx6) (B 6 (d (h rx7 (b ql3 p05)) (c px2 (c px2 px2))) (s rx0 rxJ))) (B 9 (s (h (b Op Op) (b (e (n bG W8) (O 0 MH MH)) (c (mz 7 9 5) (g Lm (e gF gF))))) (t ryA ryA)) (B 6 (m (my 15 33 26) px4) (m px4 px4)))
abbrev ryC:=B 126 rvZ (C 70 (A 28 rx4 rx4) (A 35 ryB ryB))
abbrev ryD:=my 30 49 31
abbrev ryE:=d CZ (d pxA pxA)
abbrev ryF:=b (c ryD ryD) (d CZ (d ryE ryE))
abbrev ryG:=b jW pfV
abbrev ryH:=d ryG qdH
abbrev oY:=my 2 30 15
abbrev ryI:=b (b jW BM) zF
abbrev C6:=b cR cR
abbrev ryJ:=d C6 C6
abbrev ryK:=o cR (i pp8 pp8)
abbrev ryL:=i ryK ryK
abbrev ryM:=d ryG Xk
abbrev ryN:=B 15 (A 15 (i (y (A 5 ryH ryH) (d (E 5 oY ryI) ryJ)) ryL) (F 15 ryL (C 10 (d ryI (b IQ IQ)) (A 5 ryM ryM)))) Og
abbrev ryO:=B 45 ryF ryN
abbrev ryP:=B 15 Og Og
abbrev ryQ:=D 105 (B 45 ryO ryO) (B 75 (B 30 ryF ryP) (B 30 ryN ryP))
abbrev ryR:=D 195 ryQ ryQ
abbrev ryS:=A 1752 (B 812 (B 348 rvK rvK) (B 406 rvM rvM)) (O 780 (O 336 (B 396 (B 198 rvZ (F 99 rwJ rwJ)) (C 186 (A 105 rw4 rw4) (A 93 rxY rxY))) (B 168 ryC ryC)) (D 390 ryR ryR))
lemma swW:Aug 99 137 233 6767 0 0 0:=E 6520 (A 123 (F 62 rtN rtN) (F 36 (B 87 (i (d (d (d fN (c rtO rtO)) (c rtP rtP)) (c rtQ rtQ)) (c rtR rtR)) (C 45 (C 21 pw9 pw9) (C 24 pw9 (C 12 rtU rtU)))) (C 22 (y (B 9 (b (c rtV rtV) pxA) (E 9 pw6 pw8)) (E 4 pxB (p rt5 rt5))) (A 11 (c (F 5 (k pxC pxC) (p pxC (d (d (T 2 aN pQ9) Qb) (d rt6 rt6)))) (c pxD (c pxD pxD))) (B 11 (i rt8 rt8) (s (d (w (my 5 50 42) (k (f rt9 rt9) (b N9 LD))) (b ruA ruA)) (h ruC ruC))))))) (D 3260 ryS ryS)
abbrev px5:=f (b fX fX) (f Q7 (g Qn Ss))
abbrev px6:=r px5 px5
abbrev px7:=x px5 px6
abbrev Ou:=h (b (b (b AK eD) m2) (d Rv Rv)) (h (c Sq Sq) (b p3O (d jX jX)))
abbrev ryT:=B 6 Ou Ou
abbrev ryU:=E 24 px7 (D 12 ryT ryT)
abbrev px8:=D 27 ryU ryU
abbrev ryV:=b JB peT
abbrev ryW:=mz 14 35 7
abbrev ryX:=j q6N pKS
abbrev ryY:=u (h dI pX5) (D 2 ryX ryX)
abbrev Ov:=A 14 (b (d ryV ryV) (c ryW ryW)) (C 7 ryY ryY)
abbrev ryZ:=B 7 Ov (u px7 (p px6 px6))
abbrev ry0:=B 21 Ov ryZ
abbrev px9:=C 117 (C 54 px8 px8) (C 63 px8 (B 49 Ov (B 35 Ov ry0)))
abbrev pyA:=m Ou px7
abbrev pyB:=C 9 pyA pyA
abbrev ry1:=D 9 Ou pyA
abbrev pyC:=D 15 ry1 ry1
abbrev pyD:=C 65 (C 30 pyC pyC) (C 35 pyC ry0)
abbrev pyE:=i I5 f6
abbrev ry2:=g (q NR pRL) (d uT uT)
abbrev ry3:=mz 7 15 3
abbrev ry4:=g (my 2 25 20) (b rgW (c ry3 ry3))
abbrev ry5:=b ry4 ry4
abbrev ry6:=mr 2 13
abbrev pyF:=e oF (c oF NB)
abbrev ry7:=d r8 r8
abbrev pyG:=mz 9 25 4
abbrev pyH:=mz 12 15 5
abbrev ry8:=c pyH pyH
abbrev pyI:=my 3 12 5
abbrev ry9:=c pyI pyI
abbrev rzA:=my 9 12 5
abbrev rzB:=b Zh AA
abbrev rzC:=my 7 33 18
abbrev rzD:=k (c (h ry8 (i (k ry9 psD) (c rzA rzA))) wQ) (d (e (h poB (h pME (o cZ mK))) (c rzB rzB)) (c rzC (c rzC pVN)))
abbrev rzE:=F 6 rzD rzD
abbrev rzF:=b NB NB
abbrev rzG:=c rzF rzF
abbrev pyJ:=O 0 dK dK
abbrev rzH:=Z 8 0 0 (V (U pyJ)) (U (V (U pyJ)))
abbrev rzI:=mz 4 50 3
abbrev rzJ:=b f0 aG
abbrev rzK:=c oF (c oF oF)
abbrev rzL:=k (g oF (b pu1 (i pu0 oT))) (g (l ruB (h j4 (t (my 3 13 8) rzJ))) (e rzK rzK))
abbrev rzM:=B 125 pyD pyD
abbrev oZ:=my 3 133 56
abbrev Ow:=my 3 16 9
abbrev rzN:=b ppR ppR
abbrev Ox:=h rzN (h (e wW paG) (b rxI Jr))
abbrev Oy:=l oZ Ox
abbrev rzO:=l oZ (l oZ (l oZ Oy))
abbrev pyK:=m rzO rzO
abbrev rzP:=D 6 pyK pyK
abbrev Oz:=my 27 133 56
abbrev rzQ:=d pT a8
abbrev pyL:=E 6 r0 (h rzQ rzQ)
abbrev pyM:=E 7 dT pyL
abbrev rzR:=B 7 pa7 pyM
abbrev rzS:=F 14 (B 13 (my 13 16 14) (C 7 (h AK AK) (b FK JC))) (F 7 rzR rzR)
abbrev OA:=g yN (d FW FW)
abbrev rzT:=g m9 OA
abbrev rzU:=g nA yP
abbrev pyN:=d Ut Ut
abbrev rzV:=b (A 27 (i yP (d yP yP)) (i rzS rzT)) (b (i rzU (g m9 rzT)) (i pyN pyN))
abbrev rzW:=B 27 Oz rzV
abbrev rzX:=C 27 (C 12 rzP rzP) (B 27 Oz (B 27 Oz (B 27 Oz rzW)))
abbrev rzY:=my 9 133 36
abbrev rzZ:=b lT b6
abbrev rz0:=h rzN (b (b rzZ Aq) (b Aq Aq))
abbrev rz1:=E 6 (f (c (mz 3 66 1) (my 3 66 22)) Rr) (k rz0 rz0)
abbrev rz2:=B 7 rz1 rz1
abbrev rz3:=my 10 66 55
abbrev rz4:=d C0 C0
abbrev rz5:=d C0 (d rz4 rz4)
abbrev rz6:=my 10 34 32
abbrev rz7:=b (c rz3 rz3) (b rz5 (c rz6 rz6))
abbrev pyO:=h q6S Rw
abbrev rz8:=t pyO pyO
abbrev rz9:=B 15 rz7 (E 12 pyO (s rz8 rz8))
abbrev pyP:=q l0 (e wF wF)
abbrev rAA:=v pyP pyP
abbrev rAB:=k rAA (p pyP rAA)
abbrev rAC:=d pKF (b qEJ (c (mz 5 34 5) (my 5 34 34)))
abbrev rAD:=A 5 rAB rAC
abbrev rAE:=my 10 33 28
abbrev rAF:=c (my 6 16 16) (mz 6 16 6)
abbrev rAG:=b Fk pe8
abbrev rAH:=mz 3 16 1
abbrev rAI:=c rAH rAH
abbrev rAJ:=e rAI rAI
abbrev rAK:=b (b lO pyJ) M5
abbrev rAL:=c qZ6 rH
abbrev rAM:=d rAL rAL
abbrev rAN:=c rAM rAM
abbrev rAO:=S 3 bR qJ2
abbrev pyQ:=c VP zF
abbrev rAP:=e (w (my 5 67 58) pWQ) (b (b rx7 (c Iv c7)) (b pyQ pyQ))
abbrev rAQ:=my 10 66 57
abbrev rAR:=my 10 34 30
abbrev rAS:=D 25 (A 5 (w rAQ (w rAQ rAB)) (c rAC (b rz5 (c rAR rAR)))) (B 15 rAD (B 15 rz7 rz9))
abbrev rAT:=t Ox Ox
abbrev rAU:=s rAT rAT
abbrev rAV:=t Oy Oy
abbrev rAW:=s rAV rAV
abbrev pyR:=C 54 (B 24 (C 12 rAU rAU) (C 12 rAW rAW)) (B 27 rzV rzW)
abbrev pyS:=my 51 133 56
abbrev rAX:=c pyS pyS
abbrev rAY:=c rAX rAX
abbrev rAZ:=e oZ (c oZ oZ)
abbrev rA0:=d Ox (d rAZ rAZ)
abbrev rA1:=m rA0 rA0
abbrev rA2:=my 13 133 56
abbrev pyT:=my 7 133 56
abbrev C7:=e C0 cU
abbrev rA3:=mz 4 16 1
abbrev rA4:=mz 4 17 1
abbrev rA5:=b (b (o w2 i8) e9) (c rA4 rA4)
abbrev pyU:=B 13 rA2 (B 13 rA2 (D 7 pyK (D 7 pyT (B 7 pyT (B 7 pyT (D 4 Oy (j (D 2 (b C7 C7) (j C7 (j (c rA3 rA3) (j pP (x Zn (D 2 Zn PN)))))) (j (e C7 C7) (r rA5 rA5)))))))))
abbrev sp3:=B 153 (B 146 rzX (C 70 (C 45 (B 28 (d (j (b q8E dI) (j dI (f wM wM))) (c rzY rzY)) (D 14 rz2 rz2)) (D 30 rz9 (B 20 rAD (A 10 (A 5 (c (w rAE (k (j pp5 (b (o vE f6) fO)) (h rAF pKP))) (c rAE (d rAG rAG))) (l (j (e rAJ rAJ) (r rAK rAK)) (h (b rAN rAN) (b (O 0 rAO rvN) (e eL qJ1))))) (D 5 rAP rAP))))) (C 35 rAS rAS))) (B 51 pyR (B 51 rAY (C 26 (C 13 (D 6 rA1 rA1) pyU) (C 13 pyU pyU))))
abbrev rA6:=B 102 pyR pyR
abbrev pyV:=D 809 (D 775 (B 425 px9 (B 200 px9 (B 125 (C 39 (C 18 pyB pyB) (C 21 pyB ryZ)) pyD))) (B 475 (B 250 (A 25 (F 12 (C 8 (c (d (E 5 (b (b pvC pxG) SJ) (j (h nQ (o m1 eD)) (j NT (j yS pyE)))) (b ry2 ry2)) (d ry5 ry5)) (k (g (B 2 (j (b (g CP qAD) (b bY bY)) (j Uw (j bY pQW))) (f ph3 ph3)) (b pyF pyF)) (m (my 9 50 29) (b (h (i ry7 ry7) (i peV E2)) (c pyG (c pyG pyG)))))) rzE) (F 13 rzE (s (y (D 2 rzG (j pyF (j (b rzH rzH) pOQ))) (E 5 rzG (D 5 (c rzI rzI) (j (h pu9 (o lT Bb)) (j Hi (o SE hU)))))) (h rzL rzL)))) rzM) (B 250 px9 rzM))) (D 459 sp3 (B 255 rA6 (B 204 (B 51 (c pyS rAY) rzX) rA6)))
lemma swX:Aug 101 133 231 6702 0 0 0:=G 4468 pyV (O 2234 pyV pyV)
abbrev rA7:=my 3 131 66
abbrev C8:=t rA7 (b qpF qpJ)
abbrev pyW:=t C8 C8
abbrev rA8:=l rA7 C8
abbrev rA9:=t rA8 rA8
abbrev rBA:=B 12 (s pyW pyW) (s rA9 rA9)
abbrev rBB:=D 24 rBA rBA
abbrev rBC:=my 2 131 66
abbrev rBD:=mz 2 66 1
abbrev OB:=x rBC (b (j pdI pPD) (e rBD rBD))
abbrev OC:=D 2 OB OB
abbrev OD:=x rBC OB
abbrev pyX:=B 2 OD OD
abbrev rBE:=E 16 (B 8 (ml 7 131 0 204 102 0) (E 4 OC pyX)) (B 8 (u OC OC) (D 4 pyX pyX))
abbrev rBF:=D 24 rBE rBE
abbrev rBG:=B 96 (C 48 rBB rBB) (C 48 rBF rBF)
abbrev pyY:=C 7 pyW (E 4 C8 OC)
abbrev pyZ:=C 13 pyY pyY
abbrev rBH:=B 13 (my 13 131 66) pyY
abbrev py0:=C 13 rBH rBH
abbrev rBI:=B 26 pyZ py0
abbrev rBJ:=B 52 rBI rBI
abbrev rBK:=D 104 rBJ rBJ
abbrev rBL:=B 52 (C 26 pyZ pyZ) (C 26 py0 py0)
abbrev rBM:=B 104 rBL rBL
abbrev rBN:=B 208 rBM rBM
abbrev rBO:=D 832 (B 416 (C 192 rBG rBG) (C 208 rBK rBK)) (D 416 rBN rBN)
abbrev py1:=my 13 131 65
abbrev py2:=c py1 py1
abbrev rBP:=w (my 5 131 66) (t OB C8)
abbrev rBQ:=D 5 rBP rBP
abbrev rBR:=my 5 131 65
abbrev py3:=C 10 (c rBR rBR) (A 5 (d (b (b (b rV BM) Nb) pQ8) (c (mz 5 65 5) (my 5 65 65))) (b (A 5 (c (my 10 16 16) (mz 10 16 10)) (F 5 (c (my 8 10 10) (mz 8 10 8)) (y (g cG bE) MO))) (c (my 10 33 33) (mz 10 33 10))))
abbrev rBS:=f poA (b pVT cU)
abbrev py4:=p rBS rBS
abbrev rBT:=B 15 py3 (B 15 (my 15 131 108) (C 8 (u (j (f Cp (b q88 aP)) (f qV qV)) py4) (u py4 py4)))
abbrev py5:=C 25 rBT rBT
abbrev OE:=C 100 (C 50 (C 20 (c py1 (c py2 py2)) (C 10 rBQ rBQ)) py5) (C 50 py5 py5)
abbrev rBU:=p OD OD
abbrev py6:=C 10 py3 py3
abbrev OF:=C 40 (C 20 (C 8 py2 (u rBU rBU)) py6) (C 20 py6 py6)
abbrev C9:=B 68 OF OF
abbrev rBV:=B 136 OF C9
abbrev py7:=B 272 OE (B 136 C9 C9)
abbrev rBW:=B 442 py7 py7
lemma swY:Aug 103 131 231 6732 0 0 0:=F 3468 (D 1632 rBO rBO) (B 1768 (B 850 (B 510 (B 170 OE OE) (B 306 rBV (B 170 C9 OE))) (B 442 (B 204 rBV (B 136 (B 68 (ml 119 131 0 3468 102 0) OF) C9)) py7)) (B 884 rBW rBW))
abbrev rBX:=b (g l9 bD) aG
abbrev OG:=f aW rBX
abbrev rBY:=f b4 OG
abbrev py8:=b Hv aU
abbrev py9:=b phZ a8
abbrev pzA:=b py9 a3
abbrev rBZ:=f b4 pzA
abbrev o0:=f aW oL
abbrev rB0:=b o0 pv2
abbrev rB1:=T 1 aT Cy
abbrev Da:=f b2 Cy
abbrev pzB:=b b2 (b bD wY)
abbrev rB2:=f (b (f b3 rB1) C5) (f C5 (b Da pzB))
abbrev pzC:=p rB2 rB2
abbrev o1:=b aB a3
abbrev rB3:=b b4 o1
abbrev Db:=b (g r0 aT) aB
abbrev rB4:=j a8 lW
abbrev OH:=b iR t7
abbrev Dc:=b mR mR
abbrev rB5:=l rB3 (g (j Db (j Cc rB4)) (b OH (q Dc iT)))
abbrev pzD:=T 1 t7 (T 1 jN (q ppK mO))
abbrev rB6:=f b4 lB
abbrev Dd:=b pqO a3
abbrev pzE:=f gE qY7
abbrev pzF:=b pl8 pl8
abbrev rB7:=b pzE pzF
abbrev uX:=f eT (b oC dG)
abbrev rB8:=f rB7 uX
abbrev rB9:=f uX uX
abbrev rCA:=A 4 (f rB8 (f (b pzF pzF) uX)) (j (f (b (e (b (b (c r4 (ml 3 3 0 5 0 2)) cJ) dX) qTK) eT) uX) rB9)
abbrev OI:=f b3 (f b2 J0)
abbrev lC:=b b3 CW
abbrev rCB:=b k9 CW
abbrev pzG:=f b4 (f aW pcA)
abbrev uY:=b cA pv2
abbrev rCC:=f b4 CS
abbrev rCD:=f rCC (b lB CT)
abbrev rCE:=l (f (b OI lC) (f lC rCB)) (j (b pzG uY) rCD)
abbrev rCF:=w rCE rCE
abbrev rCG:=D 10 rCF rCF
abbrev pzH:=C 20 rCG rCG
abbrev pzI:=b b4 Dd
abbrev De:=f b4 o0
abbrev rCH:=f b3 Da
abbrev pzJ:=b b2 lP
abbrev rCI:=b b3 pzJ
abbrev rCJ:=f (b rCH rCI) (f rCI rCB)
abbrev pzK:=p rCJ rCJ
abbrev pzL:=u pzK pzK
abbrev pzM:=C 8 pzL pzL
abbrev pzN:=C 32 (C 16 (C 8 (u (j (b pzG pzI) (f De (b o0 Dd))) pzK) pzL) pzM) (C 16 pzM pzM)
abbrev rCK:=my 2 229 99
abbrev pzO:=mz 2 28 1
abbrev lD:=e pzO pzO
abbrev pzP:=T 0 aT jS
abbrev rCL:=b lD pzP
abbrev OJ:=b (b aT (b lJ lJ)) oU
abbrev pzQ:=T 1 bD pN0
abbrev o2:=f aT pzQ
abbrev rCM:=f lD o2
abbrev rCN:=v rCM rCM
abbrev rCO:=c (my 4 28 28) (mz 4 28 4)
abbrev rCP:=f f8 (o eF n2)
abbrev pzR:=f iV OG
abbrev pzS:=b l7 a8
abbrev pzT:=b pzS a3
abbrev pzU:=c (mz 3 29 3) (my 3 29 29)
abbrev rCQ:=E 6 (e rCK rCK) (h (k (b rCL OJ) (f rCN (f rCO (f AQ rCP)))) (d (j pzR (f pzT pzT)) (b (b (b Cc Cc) pzU) (c (mz 3 58 3) (my 3 58 58)))))
abbrev rCR:=s rCQ rCQ
abbrev rCS:=f lD rB1
abbrev rCT:=b o2 oU
abbrev pzV:=f (b rCS OJ) (f rCL rCT)
abbrev rCU:=p pzV pzV
abbrev rCV:=f a8 (o J3 aR)
abbrev rCW:=b gA gA
abbrev rCX:=b rCW rCW
abbrev rCY:=my 5 229 99
abbrev rCZ:=my 2 229 130
abbrev rC0:=x rCZ (x rCZ pzV)
abbrev rC1:=p rC0 rC0
abbrev Df:=b kY kY
abbrev pzW:=b Df Df
abbrev pzX:=b (b (e pSM bU) kY) eW
abbrev rC2:=f pzW pzX
abbrev rC3:=f (e aR mV) (o uW (c KA dP))
abbrev rC4:=h (f rC2 rC2) (j (f pzW (f Df rC3)) (f pzX pzX))
abbrev rC5:=y rC4 rC4
abbrev rC6:=C 10 rC5 rC5
abbrev rC7:=i po3 po3
abbrev pzY:=mz 8 29 5
abbrev rC8:=c (p (h (f pzE pzE) (h eT (e qS uJ))) (r De De)) (b (b rC7 rC7) (c pzY (c pzY pzY)))
abbrev rC9:=C 7 rC8 rC8
abbrev rDA:=C 14 rC9 rC9
abbrev rDB:=b k8 k8
abbrev pzZ:=T 2 qyQ Bd
abbrev rDC:=h rDB (h k8 pzZ)
abbrev rDD:=E 1 (f k0 raQ) (f k8 pc0)
abbrev rDE:=A 4 (l (d lC lC) rDC) (j rDD rDD)
abbrev rDF:=D 7 rDE rDE
abbrev rDG:=C 14 rDF rDF
abbrev rDH:=B 112 (C 20 rC6 rC6) (A 56 (A 28 rDA rDA) (C 28 rDG rDG))
abbrev pz0:=my 5 229 102
abbrev rDI:=f aB rBX
abbrev rDJ:=b (b a2 aS) cI
abbrev rDK:=f aB pcA
abbrev uZ:=j (b (f cA rDI) rDJ) (j rDJ (f rDK rDK))
abbrev rDL:=t uZ uZ
abbrev pz1:=C 15 (c pz0 (c pz0 pz0)) (E 12 uZ (s rDL rDL))
abbrev rDM:=b pY2 F7
abbrev pz2:=A 4 (f (f rB7 (f eT rDM)) (f (b eT eT) uX)) (j rB8 rB9)
abbrev rDN:=D 7 pz2 pz2
abbrev pz3:=C 21 rDN (E 14 pz2 rDN)
abbrev rDO:=B 35 pz3 pz3
abbrev rDP:=B 15 pz1 pz1
abbrev rDQ:=B 70 pz3 rDO
abbrev rDR:=C 210 (D 60 (B 70 pz1 rDO) (B 30 rDP rDP)) (D 105 rDQ rDQ)
abbrev OK:=f aT m6
abbrev pz4:=k uZ uZ
abbrev pz5:=C 12 (s (l (f (b (f lD OK) OJ) (f OJ rCT)) uZ) pz4) (s pz4 pz4)
abbrev rDS:=B 23 pz5 pz5
abbrev rDT:=B 46 rDS rDS
abbrev lE:=my 23 229 127
abbrev rDU:=B 23 lE (B 23 lE (B 23 lE (B 23 lE (B 23 lE pz5))))
abbrev rDV:=b poY rT
abbrev pz6:=my 8 33 21
abbrev rDW:=c pz6 (c pz6 pz6)
abbrev pz7:=my 16 33 21
abbrev o3:=my 3 33 12
abbrev pz8:=l o3 (l o3 (b (b xY M5) qp5))
abbrev pz9:=d pz8 rDW
abbrev pAA:=mr 2 17
abbrev rDX:=r pAA pAA
abbrev rDY:=p rDX rDX
abbrev rDZ:=C 12 pz9 (B 12 (my 15 33 30) (C 9 rvV (A 9 (c (mz 9 16 9) (my 9 16 16)) (E 8 pAA (u rDY rDY)))))
abbrev rD0:=F 15 (d (d (e rDV rDV) rDW) (c pz7 (c pz7 pz7))) rDZ
abbrev rD1:=l o3 pz8
abbrev pAB:=my 15 33 21
abbrev rD2:=d (k rD1 rD1) (c pAB (c pAB pAB))
abbrev rD3:=A 33 (A 15 rD0 rD0) (A 21 (F 6 (k pz9 pz9) rD2) (F 6 rDZ rD2))
abbrev rD4:=B 63 rD3 rD3
abbrev rD5:=B 126 rD4 rD4
abbrev rD6:=D 734 (B 355 rDR rDR) (D 504 (D 46 (B 92 rDT rDT) (B 23 rDU (B 23 (c lE lE) (B 23 lE rDU)))) (B 252 rD5 rD5))
abbrev rD7:=f b4 (f aB rbX)
abbrev pAC:=j (b rCC uY) (f rD7 (b CS CT))
abbrev pAD:=t pAC pAC
abbrev pAE:=s pAD pAD
abbrev pAF:=f eX o2
abbrev rD8:=b eX pv5
abbrev pAG:=b xD xD
abbrev pAH:=f eX (T 1 aT m6)
abbrev rD9:=r pAH pAH
abbrev rEA:=h rpI (h (q qyP eS) pzZ)
abbrev pAI:=c C4 C4
abbrev pAJ:=A 4 (f rDB (T 1 k8 (e qnG pAI))) (h (T 1 k8 qAQ) (h (T 0 MC eS) pzZ))
abbrev rEB:=A 10 (A 6 (Y 28 0 4 (b (b pAG pAG) (q pAG s7)) (U (D 2 rD9 rD9))) (t rEA rEA)) (D 5 pAJ pAJ)
abbrev rEC:=C 20 rEB rEB
abbrev rED:=C 40 rEC rEC
abbrev rEE:=B 160 (C 23 (C 12 pAE pAE) (C 11 pAE (E 9 (x (ml 2 229 0 171 144 0) (f (b pAF rD8) (f rD8 (b o2 roV)))) (E 6 pAC pAD)))) (B 80 rED rED)
abbrev pAK:=f aB J2
abbrev OL:=f b4 pAK
abbrev pAL:=r xZ Kk
abbrev pAM:=b q2 q2
abbrev rEF:=b aB Cc
abbrev pAN:=b b3 pzP
abbrev rEG:=mz 4 28 3
abbrev rEH:=f (c (my 4 28 21) (c rEG rEG)) (f iG (b (n hF (e cP cP)) Ky))
abbrev rEI:=r rEH rEH
abbrev rEJ:=u (m (p (r OL OL) (f (b (b pAL kY) Df) (f Df (b pAL pAM)))) (d (e (h rEF Oo) (g (my 2 57 40) pAN)) (c (my 4 57 40) (e pAN pAN)))) (D 2 rEI rEI)
abbrev rEK:=B 11 rEJ rEJ
abbrev rEL:=my 4 115 90
abbrev rEM:=E 5 (c rEL rEL) pAJ
abbrev rEN:=f CS CS
abbrev OM:=j OL rEN
abbrev rEO:=e OM (b uY (b o1 o1))
abbrev ON:=t rEO rEO
abbrev rEP:=D 12 (D 5 rEM rEM) (D 6 ON ON)
abbrev rEQ:=A 44 (A 22 rEK rEK) (D 22 rEP rEP)
abbrev rER:=C 88 rEQ rEQ
abbrev pAO:=b b8 bE
abbrev rES:=b aB pAO
abbrev rET:=b b4 rES
abbrev rEU:=d rET rET
abbrev pAP:=c (x OI (r OI OI)) rEU
abbrev Dg:=t pAP pAP
abbrev rEV:=D 6 Dg Dg
abbrev rEW:=b Oh Oh
abbrev Dh:=mr 2 24
abbrev rEX:=F 1 (p rEW (d (x oS (r Dh Dh)) (b Cz Cz))) (d (d (e Dh oS) pv1) rEW)
abbrev rEY:=m rEX rEX
abbrev pAQ:=b B8 raA
abbrev rEZ:=e (c (d (h (b fY aG) IP) CT) pAQ) (c pAQ pAQ)
abbrev rE0:=t rEZ rEZ
abbrev rE1:=s ON ON
abbrev rE2:=C 12 rE1 rE1
abbrev rE3:=A 48 (A 24 (C 12 rEV rEV) (A 12 (B 6 rEY rEY) (s rE0 rE0))) (B 24 rE2 rE2)
abbrev rE4:=B 96 rE3 rE3
abbrev rE5:=D 192 rE4 rE4
abbrev rE6:=B 768 (B 352 (C 207 rEE rEE) (C 176 rER rER)) (C 384 rE5 rE5)
lemma swZ:Aug 105 127 229 6653 0 0 0:=B 5956 (C 347 (B 189 (C 80 (C 40 (B 26 (C 8 (u (j (b rBY (b b4 py8)) (f rBZ rB0)) pzC) (u pzC pzC)) (C 14 (A 6 (h rB5 rB5) (k (j (f OH pzD) (f pzD pzD)) (e (j rB6 (f o0 o0)) (b rB3 (b o1 Dd))))) (C 7 rCA rCA))) pzH) (C 40 pzH pzH)) (B 126 pzN (B 63 pzN pzN))) (B 304 (C 19 (C 12 rCR rCR) (C 8 (k (u rCU rCU) (d (j (b (f iV (f aW rCV)) (b rCX pzU)) (f pzR (b OG pzU))) (c rCY rCY))) (u rC1 rC1))) (C 152 rDH rDH))) (D 3068 (D 1444 rD6 rD6) (D 1534 rE6 rE6))
abbrev rE7:=b IK Kr
abbrev rE8:=h rE7 (h Kr (o J8 (i c0 c0)))
abbrev OO:=i g4 g4
abbrev OP:=b OO OO
abbrev rE9:=c (mz 7 29 7) (my 7 29 29)
abbrev rFA:=k (k (v De De) rE8) (k (b (o fB OP) rE9) rE8)
abbrev u0:=my 7 62 31
abbrev pAR:=my 14 62 31
abbrev rFB:=d (b (f qC qC) aQ) (d py8 py8)
abbrev rFC:=F 4 (o Of ptX) (p rFB rFB)
abbrev rFD:=C 8 (d (d (b (b pyL Oi) pdC) (c u0 u0)) (c pAR pAR)) (A 4 rFC rFC)
abbrev OQ:=my 2 62 31
abbrev rFE:=d kS kS
abbrev rFF:=g dD rFE
abbrev rFG:=g dD (d rFF rFF)
abbrev Di:=d kS rFE
abbrev pAS:=g dD (g dD Di)
abbrev rFH:=g dD (d pAS pAS)
abbrev rFI:=mr 2 31
abbrev rFJ:=b HZ oR
abbrev pAT:=g dD pAS
abbrev rFK:=s (d (r rFI rFI) (c (my 12 31 31) (mz 12 31 12))) (d (k rFJ rFJ) pAT)
abbrev rFL:=A 31 (F 15 (F 8 rFA rFA) rFD) (F 16 rFD (C 16 (d (g OQ (b rFG rFG)) (b rFH rFH)) (A 8 rFK rFK)))
abbrev pAU:=mz 6 28 3
abbrev pAV:=my 6 28 14
abbrev rFM:=h (d (c pAU pAV) rE7) (H 3 (i mW qbA) (F 3 Ot pcI))
abbrev rFN:=mz 4 15 2
abbrev rFO:=f rCO (b qU7 (c rFN rFN))
abbrev rFP:=v rFO rFO
abbrev rFQ:=p rFP rFP
abbrev pAW:=q eX oU
abbrev rFR:=b pAW pAW
abbrev rFS:=T 1 lD o2
abbrev rFT:=b qTU qr8
abbrev pAX:=my 2 57 39
abbrev rFU:=f eF eF
abbrev rFV:=x pAX (j (g (my 2 28 21) (b B8 B8)) (j (g dT Nh) (j Nf (d rFU mM))))
abbrev rFW:=p rFV rFV
abbrev rFX:=b (f aQ (q (e (ml 2 8 1 5 2 0) (ml 2 8 0 6 2 1)) aI)) (b nH d1)
abbrev rFY:=p (b gW (b (e (my 2 15 11) (e aH (ml 2 15 0 15 8 0))) lU)) (v rFX rFX)
abbrev rFZ:=mz 6 7 2
abbrev pAY:=g dD gW
abbrev rF0:=g dD (g dD pAY)
abbrev pAZ:=mz 2 30 1
abbrev u1:=e pAZ oY
abbrev pA0:=f u1 (q Qd Fx)
abbrev rF1:=p pA0 (v pA0 pA0)
abbrev rF2:=g dD rF0
abbrev OR:=Y 7 0 0 b2 (U mW)
abbrev rF3:=mz 6 7 1
abbrev rF4:=j Cx (j kB (v EM EM))
abbrev pA1:=u (d rF1 (b (g dD rF2) (b (d OR OR) (g cC (g cC (g cC (g cC Eb))))))) (u (g (ml 2 62 0 55 35 0) (b (d gW gW) (b (b (c rF3 rF3) RT) Sz))) (p rF4 rF4))
abbrev OS:=j (b rBY uY) rCD
abbrev pA2:=t OS OS
abbrev rF5:=E 6 OS pA2
abbrev rF6:=s pA2 pA2
abbrev pA3:=C 12 rF6 rF6
abbrev pA4:=B 93 rFL (C 48 (C 24 (E 18 OS (C 9 rF5 rF5)) pA3) (C 24 pA3 pA3))
abbrev pA5:=j (b pzR uY) (f pzG rB0)
abbrev pA6:=t pA5 pA5
abbrev pA7:=s pA6 pA6
abbrev pA8:=d iR eT
abbrev rF7:=mz 3 26 1
abbrev rF8:=l (b (o c1 pbI) (c rF7 rF7)) (l o3 (l o3 (b q7F Aq)))
abbrev rF9:=b (o (g pTJ jN) Cs) (b Cs Cs)
abbrev pA9:=my 7 33 21
abbrev pBA:=s (d rF9 (c pA9 (c pA9 pA9))) (k pz8 (l o3 (l o3 rF9)))
abbrev pBB:=F 9 (s (o (d pA8 pA8) (i (d iR iR) (d iR (d iR pA8)))) (k rF8 rF8)) pBA
abbrev pBC:=C 63 (C 24 (C 12 (E 6 pA5 pA6) pA7) (C 12 pA7 pA7)) (A 33 (A 15 pBB pBB) (A 18 pBB (F 9 pBA pBA)))
abbrev rGA:=b GW (e A4 rkP)
abbrev rGB:=r pAF pAF
abbrev rGC:=f rD7 OL
abbrev rGD:=D 2 rGC rGC
abbrev OT:=my 2 28 14
abbrev rGE:=e OT OT
abbrev pBD:=b rGE kO
abbrev rGF:=d pBD pBD
abbrev rGG:=my 6 57 22
abbrev rGH:=h l3 Kq
abbrev OU:=c (mz 5 32 5) (my 5 32 32)
abbrev rGI:=f cA (b (b qwA a8) a3)
abbrev rGJ:=e cA cA
abbrev rGK:=f (r rGI rGI) (f rGJ (b (o G7 qy7) po9))
abbrev rGL:=k rGK rGK
abbrev rGM:=mz 4 28 2
abbrev rGN:=c rGM rGM
abbrev rGO:=b rGN (d CU CU)
abbrev rGP:=n kL q0I
abbrev rGQ:=h (b rGP rGP) (b (j oC qOE) N3)
abbrev rGR:=a 0 (ml 3 3 1 2 0 1) dM
abbrev rGS:=n bR s8
abbrev rGT:=b rGS rGS
abbrev rGU:=f iG (n hF Wp)
abbrev rGV:=c NC Hh
abbrev rGW:=f pzW (b (n sD rGV) eW)
abbrev pBE:=b wR wR
abbrev rGX:=b (b r1 pBE) fN
abbrev rGY:=f C5 (b Da oU)
abbrev rGZ:=r rGY rGY
abbrev OV:=j (f cA OG) rEN
abbrev rG0:=e OV rGX
abbrev rG1:=k rG0 rG0
abbrev pBF:=s rG1 rG1
abbrev pBG:=mz 3 29 2
abbrev rG2:=b rvC dG
abbrev pBH:=b t3 pBE
abbrev rG3:=e pBH pBH
abbrev rG4:=my 7 57 39
abbrev rG5:=mz 4 30 2
abbrev rG6:=d cI (c rG5 rG5)
abbrev rG7:=e iV iV
abbrev rG8:=e aW aW
abbrev pBI:=e rG8 rG8
abbrev rG9:=B 6 (d (s (b (b Dc Dc) (e pBG (c pBG pBG))) (A 4 (f rG2 rG2) (A 4 eT (b (B 4 fT (G 4 eY p0G)) dG)))) (d rG3 rG3)) (s (c rG4 (c rG4 (b (b pa5 Oi) rG6))) (l (h rGN (h N7 vQ)) (h (e rG7 rG7) (h pBI rvE))))
abbrev rHA:=d uM pq7
abbrev rHB:=g aH (g aH Of)
abbrev rHC:=g aH (g aH rHB)
abbrev pBJ:=d eW eW
abbrev rHD:=l qR (j (c qT1 y6) (O 1 Nc Nc))
abbrev rHE:=my 7 15 12
abbrev pBK:=n aF (n aF ru7)
abbrev rHF:=c rHE p0D
abbrev u2:=c rHE rHF
abbrev rHG:=d u2 u2
abbrev rHH:=e qR qR
abbrev rHI:=c (my 7 15 13) (o g3 Ab)
abbrev OW:=q pSY (b x4 x4)
abbrev rHJ:=X 3 0 0 dM (V a1)
abbrev OX:=b rHJ rHJ
abbrev rHK:=b OX b6
abbrev rHL:=i bG cE
abbrev rHM:=b rHL mN
abbrev rHN:=d rHM (d IN IN)
abbrev rHO:=d Ax Ax
abbrev rHP:=m (H 3 (d rHI rHI) (F 3 (d OW OW) (d (h c4 (t pK wS)) (d rHK rHK)))) (c (i rHN (z aH rHC)) (o rHO (c (mz 15 17 15) (my 15 17 17))))
abbrev pBL:=A 24 (A 12 rG9 rG9) (A 12 (B 6 (h (i (d rHA Ok) (c (mz 14 15 11) rHC)) (F 3 (d Ok Ok) (d rHA pBJ))) (h (i (d rHD u2) rHG) (H 3 rHG (i rHD (d rHH rHH))))) (A 6 rHP rHP))
abbrev Dj:=f b3 k9
abbrev pBM:=b Dj C5
abbrev OY:=r pBM pBM
abbrev pBN:=b uY (b (b bP aS) CA)
abbrev rHQ:=A 9 (y (p OY OY) (k OY (x pBM OY))) (k (s pBN (k OV OV)) (d OV (d pBN pBN)))
abbrev OZ:=q mW mW
abbrev rHR:=e pzO OT
abbrev rHS:=q (q eZ bZ) Fx
abbrev Dk:=mz 3 57 1
abbrev Dl:=my 3 57 19
abbrev pBO:=f (e (my 2 114 76) (b (b OZ rHR) (b OZ rHS))) (f (c Dk Dl) (b (b (r (my 2 14 10) (e r0 dT)) k5) pa9))
abbrev O0:=r pBO pBO
abbrev srO:=C 603 (B 310 (B 155 (B 55 rFL (A 28 (C 13 (C 8 (h rFM rFM) (A 4 rFQ rFQ)) (C 8 (p (d (f (j b4 (b B6 a3)) rBZ) (d rFR rFR)) (d (f rFS rFS) (b rFT rFT))) (A 4 rFW rFW))) (F 14 (C 7 (k (p rFY rFY) (p (b (f Aa (b (n (ml 2 6 1 3 2 0) (c rFZ rFZ)) ED)) rF0) (d (j dE (j dC (b pvE aM))) (b (b qC9 Sc) (g Kd (b Sb Sb)))))) pA1) (C 7 pA1 pA1)))) pA4) (B 155 pA4 pA4)) (B 297 (B 198 pBC (B 108 (A 45 (C 23 (C 10 (C 8 (u (b (b OH (b t7 t7)) (b rGA rGA)) (B 4 (my 4 114 71) (j rGB rGB))) (u rGD rGD)) (B 10 (mz 16 114 12) (C 10 (b (d pBD rGF) (c rGG rGG)) (A 5 (k rCN (h (c (my 6 28 28) (mz 6 28 6)) (h Nh rGH))) (d (A 5 (c (mz 5 28 5) (my 5 28 28)) (A 5 pb4 (A 5 jB quI))) (b (b gC Nb) OU)))))) (C 11 (s rGL rGL) (A 5 (s (c (my 8 57 37) (d rGO rGO)) (k rGQ rGQ)) (p (j (g (b (b rGR bC) aB) (b rGT rGT)) (v rGU rGU)) (v rGW rGW))))) (C 24 (C 12 (u (E 5 (my 3 115 80) (E 5 rGX (A 4 (f (e qYK t3) (b rDM N3)) (j pvM pvM)))) (B 4 (my 8 115 73) (p rGZ rGZ))) pBF) (C 12 pBF pBF))) pBC)) (B 189 pBC (C 93 (C 48 pBL pBL) (C 45 pBL (B 27 rHQ (B 9 rHQ (y (p O0 O0) (k O0 (x pBO O0)))))))))
abbrev rHT:=b qR (c pOU D2)
abbrev rHU:=g (f Fg (b pNM EJ)) (e rHT rHT)
abbrev rHV:=b (O 0 Nc nM) Hl
abbrev rHW:=h (f rHU rHU) (l (g ppY (e ppY (q qyT pdI))) (j (b (f p7J (g pUT (e FH FH))) (b Hl Hl)) (f rHV rHV)))
abbrev rHX:=y rHW rHW
abbrev rHY:=c rq8 CX
abbrev rHZ:=my 6 14 4
abbrev rH0:=m (my 9 14 6) (d UC (c rHZ rHZ))
abbrev rH1:=z uL (e kY kY)
abbrev rH2:=j u2 (f rH1 rH1)
abbrev rH3:=B 4 (h (d rHY rHY) (F 3 (i pxW pxW) rH0)) (p rH2 rH2)
abbrev rH4:=C 7 rH3 rH3
abbrev pBP:=my 7 63 47
abbrev rH5:=h a8 wS
abbrev rH6:=f s5 rbZ
abbrev rH7:=B 7 (c pBP (c pBP pBP)) (c (u (h (b a3 aD) (b rH5 fZ)) (p rH6 rH6)) (b pwK (b jR jR)))
abbrev rH8:=C 7 rH7 rH7
abbrev rH9:=B 56 (C 10 rHX rHX) (A 28 (A 14 rH4 rH4) (C 14 rH8 rH8))
abbrev rIA:=C 76 rH9 rH9
abbrev rIB:=C 152 rIA rIA
abbrev rIC:=B 304 rIB rIB
abbrev rID:=B 608 rIC rIC
abbrev rIE:=b pzQ aN
abbrev O1:=q rIE dE
abbrev pBQ:=v O1 O1
abbrev rIF:=my 14 62 50
abbrev rIG:=d dS rHO
abbrev rIH:=my 14 16 12
abbrev rII:=my 14 32 32
abbrev rIJ:=n aX (e hO hO)
abbrev rIK:=j kB (f rIJ rIJ)
abbrev rIL:=d pv3 pv3
abbrev rIM:=d pc1 pc1
abbrev pBR:=T 1 dE (q EM aN)
abbrev O2:=v pBR pBR
abbrev rIN:=p pBR O2
abbrev rIO:=A 7 (h (u (d kR kR) (p rIK rIK)) (d (h rIL (b qiL m3)) (d rIM rIM))) (u rIN (p O2 O2))
abbrev rIP:=b On aU
abbrev pBS:=b rIP fQ
abbrev pBT:=v s6 s6
abbrev rIQ:=b pBT fM
abbrev pBU:=A 4 (c (my 4 62 62) (mz 4 62 4)) (A 4 Cx (j rIQ rIQ))
abbrev rIR:=u (b pBS (c (mz 3 63 3) (my 3 63 63))) pBU
abbrev pBV:=my 7 125 81
abbrev O3:=B 35 (A 7 (c (u (p O1 pBQ) (p pBQ pBQ)) (c rIF rIF)) (c (d qzS (b (c (mz 7 30 7) (my 7 30 30)) (g cU q9A))) (b (b rIG (c rIH rIH)) (c rII rII)))) (B 21 rIO (B 7 rIO (d (B 7 (my 7 125 122) rIR) (c pBV (c pBV pBV)))))
abbrev rIS:=C 49 O3 O3
abbrev gX:=my 15 125 81
abbrev rIT:=my 2 125 40
abbrev pBW:=my 2 125 85
abbrev rIU:=f n7 n7
abbrev rIV:=f (j a3 (f wA wA)) J1
abbrev rIW:=f Nj (T 1 dE (q rb8 aN))
abbrev pBX:=D 2 rIW rIW
abbrev rIX:=B 15 (B 10 gX (E 10 (e rIT rIT) (E 10 pBW (E 10 pBW (E 10 pBW (A 5 (d (k rIU rIV) (b (b (b hB hB) c7) OU)) (k O2 rIN))))))) (B 15 gX (B 15 gX (B 15 gX (B 15 gX (B 15 gX (B 15 gX (C 8 (u (h rbM rb9) pBX) (u pBX pBX))))))))
abbrev rIY:=C 148 (B 98 rIS rIS) (D 50 (D 49 O3 O3) (D 25 rIX rIX))
abbrev pBY:=v n7 n7
abbrev pBZ:=c (my 6 31 31) (mz 6 31 6)
abbrev rIZ:=b lP bJ
abbrev rI0:=h rIL (b JZ m3)
abbrev pB0:=g oY C6
abbrev O4:=b h8 h8
abbrev rI1:=d O4 O4
abbrev rI2:=my 8 30 15
abbrev rI3:=c (my 4 30 30) (mz 4 30 4)
abbrev rI4:=F 1 qK0 qK0
abbrev rI5:=u rI3 (b (j rI4 rI4) n0)
abbrev rI6:=u rI1 rI5
abbrev rI7:=B 15 (A 15 (s (p (u rIV (j pBY pBY)) (d rIU (b (d iU iU) pBZ))) (s (b (b (i kA kA) pU) pdC) (s (b rIZ rIZ) (h rI0 rI0)))) (A 8 (F 4 (d (d (b HZ aY) pB0) rI1) (u (c rI2 rI2) rI5)) (F 4 rI6 rI6))) (d (B 15 (my 15 125 122) (C 8 rIR (u pBU pBU))) (c gX (c gX gX)))
abbrev Dm:=b UA eD
abbrev rI8:=d (e Dm (e sF sF)) (e pxL pxL)
abbrev rI9:=h rI8 rI8
abbrev pB1:=mz 3 30 2
abbrev rJA:=c pB1 pB1
abbrev pB2:=e rJA rJA
abbrev rJB:=e pB2 pB2
abbrev rJC:=mz 6 30 4
abbrev rJD:=c rJC rJC
abbrev rJE:=B 6 rJD (h Dm Dm)
abbrev rJF:=my 2 15 3
abbrev rJG:=l (b dS (e rJF rJF)) (b DT IN)
abbrev Dn:=b eW eW
abbrev rJH:=e Dn Dn
abbrev rJI:=A 15 (F 9 rI9 (k (D 6 rJB rJE) (e (c rJG rJD) rJH))) (F 9 rI9 (k (D 6 rJH rJE) (e (c rJG (d n6 (Y 15 0 0 n6 (U u1)))) rJB)))
abbrev rJJ:=X 60 0 0 (mz 15 15 11) (V (z aH (d pxM pxM)))
abbrev rJK:=H 3 rJJ (i (d uM (c qEH Bt)) pBJ)
abbrev rJL:=c (mz 8 15 7) Xk
abbrev pB3:=l n1 uM
abbrev rJM:=s pB2 (h pB3 pB3)
abbrev u3:=c CQ Aa
abbrev rJN:=d Dn Dn
abbrev rJO:=A 9 (k rJK rJK) (F 3 (s (b rJL rJL) rJM) (d (g FQ (b u3 u3)) rJN))
abbrev rJP:=C 15 rJO rJO
abbrev rJQ:=B 120 (C 45 rI7 rI7) (A 60 (C 30 rJI rJI) (B 30 rJP rJP))
abbrev rJR:=B 210 rJQ rJQ
abbrev rJS:=C 840 (B 344 rIY rIY) (B 420 rJR rJR)
lemma sw0:Aug 107 125 229 6673 0 0 0:=B 5488 srO (F 3056 (B 1216 rID rID) (B 1528 rJS rJS))
abbrev pB4:=s (D 6 (c (my 6 57 41) rEU) (t (h (d eX eX) (h N2 vQ)) rDC)) Dg
abbrev rJT:=my 3 57 32
abbrev pB5:=d OZ OZ
abbrev rJU:=g lA gN
abbrev pB6:=mz 8 9 3
abbrev rJV:=h (c (mz 8 28 5) (d pB5 pB5)) (h (g lA rJU) (o rw7 (c pB6 (c pB6 pB6))))
abbrev rJW:=s Dg Dg
abbrev rJX:=C 12 pB4 rJW
abbrev pB7:=my 7 57 27
abbrev Do:=h qdD (b DT kB)
abbrev pB8:=k Do Do
abbrev pB9:=s (c pB7 pB7) pB8
abbrev rJY:=my 11 57 27
abbrev rJZ:=C 12 (d Do (c rJY rJY)) (s pB8 pB8)
abbrev lF:=my 2 57 30
abbrev Dp:=e cR n4
abbrev rJ0:=b Dp (b x2 x2)
abbrev rJ1:=g A5 k5
abbrev rJ2:=b rJ1 rJ1
abbrev pCA:=f (b (b Dp Dp) rJ0) (B 1 (my 5 62 15) (f rJ2 (c (mr 5 32) (my 5 32 7))))
abbrev O5:=r pCA pCA
abbrev pCB:=x pCA O5
abbrev rJ3:=my 4 30 27
abbrev rJ4:=mz 5 10 1
abbrev rJ5:=c rJ4 rJ4
abbrev rJ6:=f (c sZ Dp) (c (mr 5 16) (b rQ (c (my 5 10 2) rJ5)))
abbrev pCC:=j (b (r (c rJ3 rJ3) (b (b (B 1 qx7 L4) qL9) qqD)) (c (mz 5 31 2) rJ0)) (f rJ6 rJ6)
abbrev rJ7:=s (E 6 pCC (t pCC pCC)) (k pCB pCB)
abbrev rJ8:=b cI (b uE oR)
abbrev pCD:=h s8 Jq
abbrev rJ9:=h Me peV
abbrev rKA:=c (mz 12 15 9) rHB
abbrev u4:=i FZ FZ
abbrev rKB:=g pd5 b1
abbrev rKC:=e rKB rKB
abbrev pCE:=b pAM pAM
abbrev rKD:=o uW q2
abbrev pCF:=h (j Dn (b (H 1 uW (e p38 (b EC lZ))) pCE)) (f (j eW (f rKD rKD)) (b rC3 pCE))
abbrev rKE:=y pCF pCF
abbrev rKF:=b eN BQ
abbrev rKG:=l (my 2 30 27) (b ru0 aD)
abbrev rKH:=my 2 15 6
abbrev rKI:=b dS (e rKH rKH)
abbrev rKJ:=b u2 u2
abbrev rKK:=c Ng pt0
abbrev rKL:=my 7 15 11
abbrev rKM:=z uL (c qU0 Me)
abbrev rKN:=j (c rKL (c rKL qES)) (f rKM rKM)
abbrev rKO:=p rKN rKN
abbrev O6:=v Kg Kg
abbrev rKP:=p Kg O6
abbrev rKQ:=my 14 62 49
abbrev rKR:=c (u rKP (p O6 O6)) (c rKQ rKQ)
abbrev rKS:=B 28 (C 20 (A 9 (s (c (my 6 61 43) (d rJ8 rJ8)) (h (b pCD u3) (h u3 rJ9))) (h (s (c (my 6 31 23) (b C2 Bh)) (h pCD rJ9)) (h rKA (i (i pUB (i u4 u4)) (d rKC rKC))))) (C 10 rKE rKE)) (A 14 (A 8 (k (d (l (b rKF rKF) (e rKG (e rKI rKI))) rKJ) (d (g rKG (b rKK rKK)) rKJ)) (u rKO rKO)) (C 7 rKR rKR))
abbrev rKT:=c h8 h8
abbrev rKU:=j rKT (j (e i7 i7) (n Xm nM))
abbrev rKV:=g ZB ZC
abbrev rKW:=mz 5 16 2
abbrev rKX:=b (b (g (o e6 p3E) lY) qYB) (b px0 px0)
abbrev rKY:=e oY oY
abbrev lG:=b rKY kS
abbrev rKZ:=d lG lG
abbrev rK0:=my 4 62 26
abbrev rK1:=b (B 1 (my 4 15 5) (o Ec H4)) rxH
abbrev rK2:=D 2 (j (B 2 (my 5 61 39) (j (b rKV rKV) (b (d roY qnI) (c rKW rKW)))) (f rKX rKX)) (D 2 (b rKZ (c rK0 rK0)) (f (f (e C6 C6) rK1) (b rK1 (e gW gW))))
abbrev rK3:=E 12 (D 4 pCF (j (j (c O4 O4) rKU) (j (c pAY pAY) rKU))) (D 6 rK2 rK2)
abbrev rK4:=h KN uI
abbrev rK5:=b rK4 Na
abbrev rK6:=E 9 (my 3 123 114) (A 6 (b (b rK4 qxB) rcQ) (h rK5 rK5))
abbrev rK7:=ml 4 6 0 15 1 1
abbrev rK8:=r z6 z6
abbrev rK9:=e z6 i1
abbrev rLA:=F 1 rK9 rK9
abbrev rLB:=A 4 (n rK7 (o uA qFA)) (j rLA rLA)
abbrev pCG:=mz 4 61 1
abbrev rLC:=my 3 62 53
abbrev rLD:=h (c pCG (c pCG pCG)) (t rLC (m rLC raD))
abbrev rLE:=b IT IT
abbrev pCH:=mz 3 31 2
abbrev rLF:=e pCH gW
abbrev pCI:=b z5 z5
abbrev rLG:=b qbY pCI
abbrev rLH:=b L3 L3
abbrev rLI:=b (m (my 3 31 22) (h aS rH5)) (b rLG (b pCI pCI))
abbrev rLJ:=my 9 61 43
abbrev rLK:=c (my 9 30 20) (mz 9 30 6)
abbrev O7:=e (my 3 30 15) cI
abbrev rLL:=b F0 F0
abbrev rLM:=b rLL rLL
abbrev rLN:=j aS (o g0 aW)
abbrev rLO:=f rLN J1
abbrev rLP:=m (my 3 62 51) rLO
abbrev O8:=my 3 62 31
abbrev rLQ:=B 6 (A 6 (h rLE (h IT (l Ow (l Ow (l Ow (b q69 qJ)))))) (s (b rLF (q rLG rLH)) (k rLI rLI))) (h (m rLJ (m rLJ (h rLK (h qnK (d (b cZ b0) Sc))))) (l (b (e pvK O7) (b rLM rLM)) (m (my 6 62 41) (d rLP (e O8 (c O8 O8))))))
abbrev rLR:=B 237 (B 78 (A 48 (F 24 (C 12 pB4 pB4) (C 12 (s (t (Y 36 3 0 (h OH (h pq9 (T 3 mR (T 3 cD (m (ml 3 5 0 3 0 3) f0))))) (U (e rJT (b rhD f2)))) pAP) (m rJV rJV)) rJW)) (F 24 rJX rJX)) (B 24 (A 27 (F 15 (s pB9 pB9) rJZ) (F 12 rJZ (s pB9 (k (d Do (g lF (g lF (e (ml 2 57 0 54 3 1) lF)))) (l lF (l lF (l lF (l lF Do)))))))) (C 15 (y (p O5 O5) (k O5 pCB)) rJ7))) (C 111 (B 63 rKS rKS) (C 69 (B 21 rK3 rK3) (D 30 (E 21 (D 9 rK6 rK6) (D 6 (A 8 (A 4 (h ro8 (b (m (i G1 G1) JZ) JL)) (b (A 4 (n rK7 (z i1 (W 0 w6 (e fH fH)))) (F 2 rK8 rK8)) (b JL JL))) (A 4 rLB rLB)) (t rLD rLD))) (D 15 rLQ rLQ))))
abbrev rLS:=n gH pg3
abbrev rLT:=j (c kJ (b BO pgX)) (f rLS rLS)
abbrev pCJ:=A 4 (h (g pvK pcZ) (t (c pCH pCH) (t (my 3 31 20) (b On aD)))) (j rLT rLT)
abbrev O9:=D 7 pCJ pCJ
abbrev pCK:=j rI3 pBY
abbrev rLU:=my 9 61 25
abbrev rLV:=my 27 61 45
abbrev rLW:=my 5 14 9
abbrev rLX:=b (c rLW (c rLW Fk)) (c VP pyQ)
abbrev rLY:=g (b (f gJ quD) (b EL EL)) (d rLX rLX)
abbrev rLZ:=my 14 62 44
abbrev rL0:=q pqB aI
abbrev rL1:=b rL0 aN
abbrev rL2:=my 7 62 29
abbrev rL3:=A 9 (c (C 7 (d pCK (c rLU rLU)) (u (h (b pB pB) (h C2 (b (i f1 qY) m3))) (p pCK pCK))) (c rLV rLV)) (C 7 (f rLY rLY) (B 7 rLZ (B 7 rLZ (d (u pBS (A 4 Cx (p rL1 rL1))) (c rL2 rL2)))))
abbrev Pa:=i g5 g5
abbrev rL4:=F 7 Pa pyM
abbrev pCL:=mz 14 15 7
abbrev rL5:=c pCL pCL
abbrev rL6:=b tE OP
abbrev rL7:=d rL6 rL6
abbrev rL8:=my 14 30 20
abbrev rL9:=d Di Di
abbrev pCM:=d kS rL9
abbrev rMA:=mz 14 16 7
abbrev rMB:=my 14 62 36
abbrev rMC:=A 5 rpK (b (b (D 5 KA (E 5 mP Xv)) Nd) pp6)
abbrev rMD:=O 1 lO lO
abbrev rME:=d pvN pvN
abbrev rMF:=A 10 (y rMC rMC) (A 6 (b (o (E 4 Cb (F 2 rMD rMD)) (d eS eS)) rME) (b (k pp4 pp4) rME))
abbrev rMG:=C 40 (A 7 (c (b (b rL4 rL5) rL7) (b (c rL8 rL8) pCM)) (c (b (b rL4 (c rMA rMA)) rL7) (c rMB rMB))) (C 20 rMF rMF)
abbrev pCN:=my 7 123 27
abbrev rMH:=h uK (b zD My)
abbrev rMI:=C 12 (c pCN (c pCN pCN)) (E 9 (j (f CA (f a3 (b (n a5 (n (ml 2 3 0 3 3 0) aR)) a6))) pqP) (A 5 (h (b (o GZ VG) uK) rMH) (j rMH (j (b tR My) q7N))))
abbrev Dq:=c s0 Ax
abbrev rMJ:=b p8W qjR
abbrev rMK:=g (mr 2 61) lG
abbrev rML:=r rMK rMK
abbrev rMM:=v s5 s5
abbrev rMN:=my 7 62 16
abbrev rMO:=A 7 (B 7 (mz 14 61 7) (u (h (b Dq Dq) (h Dq (m vR rMJ))) (p rML rML))) (c (d (u (f (j aS (f M2 M2)) rb1) (j rMM rMM)) (c rMN rMN)) (c (mz 14 62 7) pAR))
abbrev pCO:=B 14 rMO rMO
abbrev o4:=b lG (e OQ OQ)
abbrev pCP:=k o4 (b (b (b Ai aU) pR) (c (mz 3 66 3) (my 3 66 66)))
abbrev pCQ:=m pCP pCP
abbrev rMP:=d o4 (d o4 o4)
abbrev pCR:=d o4 (d rMP rMP)
abbrev pCS:=y o4 (b (b (b (G 5 aK MO) Nb) OU) (c (mz 5 64 5) (my 5 64 64)))
abbrev pCT:=w pCS pCS
abbrev rMQ:=mz 6 61 3
abbrev rMR:=c rMQ rMQ
abbrev rMS:=my 3 30 8
abbrev rMT:=z bG iB
abbrev rMU:=m s0 (b rMT FX)
abbrev rMV:=m vR (m DH rMJ)
abbrev rMW:=h rMU rMV
abbrev rMX:=e rMW (c A1 (c A2 A2))
abbrev pCU:=k pbC pbC
abbrev rMY:=C 7 o4 (b (b (b (E 6 ry6 pCU) Oi) pwK) (c (mz 7 63 7) (my 7 63 63)))
abbrev rMZ:=B 7 rMY rMY
abbrev rM0:=b cI qYX
abbrev rM1:=b G3 eK
abbrev rM2:=my 3 8 6
abbrev rM3:=m rM2 yQ
abbrev rM4:=b rM3 vZ
abbrev rM5:=d GF GF
abbrev rM6:=g oY (b r3 r3)
abbrev rM7:=my 3 11 8
abbrev rM8:=b (e rM7 (c rM7 uE)) (b BQ BQ)
abbrev rM9:=my 3 61 50
abbrev pCV:=h pBE raC
abbrev rNA:=t rM9 (m rM9 pCV)
abbrev rNB:=d hS rwK
abbrev rNC:=my 6 17 15
abbrev rND:=my 6 31 26
abbrev rNE:=c (d rLO qwB) (b (b rNB (c rNC rNC)) (c rND rND))
abbrev rNF:=B 12 (A 9 (s (c (my 6 61 45) (d rM0 rM0)) (h (b (o SF qX6) u3) (h u3 rM1))) (h (s (c (my 6 31 24) (d Ct Ct)) (h pCD rM1)) (h rKA (d rM4 (i rM5 rM5))))) (A 6 (s (b (c rM6 rM6) (e rM8 rM8)) (t rNA rNA)) (k rNE rNE))
abbrev u5:=b dS qbN
abbrev rNG:=e u1 u5
abbrev rNH:=my 3 62 11
abbrev pCW:=h (b (c (mz 6 30 2) (g u5 rNG)) (c A1 Di)) (m (my 6 62 26) (d (b (b (b e2 aO) aD) iU) (c rNH rNH)))
abbrev rNI:=t pCW pCW
abbrev rNJ:=my 2 62 21
abbrev rNK:=x (b lG (e rNJ rNJ)) (j (b oP dE) (j dE pdO))
abbrev o5:=e pAZ pAZ
abbrev pCX:=j (f sS rbY) pqP
abbrev rNL:=T 1 o5 qyS
abbrev rNM:=f rLN pqH
abbrev rNN:=my 15 61 45
abbrev rNO:=mz 3 11 1
abbrev rNP:=f (g oY o5) (b (b eF (c rNO rNO)) RF)
abbrev rNQ:=e cR cR
abbrev rNR:=f (e rNQ rNQ) (b (z oC v7) phB)
abbrev pCY:=e n1 cR
abbrev rNS:=b Wi Wi
abbrev rNT:=b (g mT pCY) (b rNS rNS)
abbrev rNU:=my 6 62 44
abbrev rNV:=my 3 62 29
abbrev pCZ:=A 5 (w rNN (w rNN (k (v rNP rNP) (h rLK (b (i qE6 qlK) ra5))))) (k (f rNR rNR) (l (b rNT rNT) (m rNU (m rNU (d pBS (c rNV rNV))))))
abbrev rNW:=E 50 (D 27 rNF rNF) (B 35 (E 12 pCW (s rNI rNI)) (B 10 (E 21 (B 2 rNK rNK) (B 10 (s (k (f (T 1 o5 rIE) O1) pCX) (k pCX pCX)) (E 10 (my 2 123 79) (A 5 (k (v rNL rNL) (h (b N1 N1) (h C2 pb9))) (d (k (f pqG pqG) rNM) (b (b (o cV pk5) kQ) OU)))))) pCZ))
abbrev rNX:=my 3 15 9
abbrev rNY:=h pg3 (H 3 y3 jP)
abbrev rNZ:=l rNX (l rNX rNY)
abbrev rN0:=b lZ pIN
abbrev pC0:=e rN0 rN0
abbrev rN1:=b (i rNZ (d pC0 pC0)) rJJ
abbrev rN2:=c (mz 8 15 5) IR
abbrev rN3:=F 6 (d (g FQ (b sF sF)) (b rN2 rN2)) (s rJN rJM)
abbrev rN4:=h (X 75 0 0 pp9 (V raX)) (i (d uM sF) pBJ)
abbrev rN5:=B 20 (A 15 (H 9 (k rN1 rN1) rN3) (A 6 rN3 (k rN4 rN4))) (C 10 pCZ pCZ)
abbrev rN6:=B 50 rN5 rN5
abbrev rN7:=T 1 o5 n7
abbrev rN8:=my 9 61 10
abbrev rN9:=g (j dC pcU) (b (o cV BC) c7)
abbrev rOA:=my 15 27 9
abbrev rOB:=c rOA rOA
abbrev rOC:=h Kt (b nO JK)
abbrev pC1:=my 2 27 18
abbrev rOD:=c (my 3 27 18) nA
abbrev Pb:=g pC1 rOD
abbrev rOE:=d rOC Pb
abbrev rOF:=my 16 27 9
abbrev iW:=A 9 (C 7 (d (r rN7 rN7) (c rN8 rN8)) (A 4 (b rHN rL5) (p rN9 rN9))) (h (F 6 rOB (k rOE rOE)) (i (d (k rOD rOC) (d Pb Pb)) (c rOF rOF)))
abbrev rOG:=B 18 iW iW
abbrev rOH:=B 36 rOG rOG
abbrev pC2:=my 13 123 21
abbrev rOI:=e oV (c oV oV)
abbrev pC3:=d rOI rOI
abbrev rOJ:=i (n d6 j4) (d pC3 pC3)
abbrev rOK:=g lW cQ
abbrev rOL:=g (B 1 Oq Oq) pC3
abbrev rOM:=A 4 (F 3 (g oV (g oV (n a1 j4))) (l oV (i uI sO))) (F 2 rOL rOL)
abbrev Pc:=C 27 (c pC2 (c pC2 pC2)) (A 14 (A 7 (h rOJ rOJ) (A 4 (k rrJ (H 3 (d w9 w9) pRF)) (d (j rOK rOK) q7L))) (A 7 rOM rOM))
abbrev Pd:=B 27 iW Pc
abbrev rON:=B 117 rOH (B 90 Pc (B 45 Pd Pd))
abbrev o6:=my 11 123 69
abbrev pC4:=c o6 o6
abbrev rOO:=mz 8 30 4
abbrev rOP:=D 11 (c o6 (c pC4 pC4)) (B 11 (c o6 pC4) (B 11 o6 (B 11 o6 (B 11 o6 (A 11 (b (n a9 (n a9 (n a9 Is))) (b XL XL)) (b (A 11 (n a9 Xi) (s (b rV GC) (h I6 I6))) (n a9 (d cI (c rOO rOO)))))))))
abbrev iX:=my 7 123 65
abbrev rOQ:=d Ko q9M
abbrev Pe:=my 11 61 38
abbrev rOR:=c Pe (c Pe Pe)
abbrev Pf:=my 11 62 31
abbrev rOS:=c Pf (c Pf Pf)
abbrev rOT:=e (E 7 iX (E 7 iX (E 7 iX (E 7 iX (D 7 iX (B 7 iX (B 7 iX (B 7 iX (B 7 iX (b (A 7 rG6 (b (H 7 g4 rcZ) jR)) rOQ)))))))))) (b (c Pe (c rOR rOR)) (c Pf (c rOS rOS)))
abbrev pC5:=B 81 iW (B 63 iW (B 45 iW Pd))
abbrev rOU:=C 234 (D 189 rON rON) (D 198 (D 14 (D 11 rOP rOP) (D 7 rOT rOT)) (B 99 pC5 pC5))
abbrev rOV:=my 13 61 17
abbrev pC6:=f n6 pqY
abbrev rOW:=l (my 2 61 44) (p pC6 (v pC6 pC6))
abbrev pC7:=s (c rOV rOV) (k rOW rOW)
abbrev rOX:=my 3 30 20
abbrev pC8:=my 9 61 17
abbrev rOY:=b pCY pCY
abbrev rOZ:=l (my 3 61 44) (h (d rOY rOY) (m (my 6 31 17) (b (b qaR eD) m2)))
abbrev rO0:=h (c s0 Dq) rMV
abbrev rO1:=g O8 (c (mz 4 62 3) (d pqN pqN))
abbrev rO2:=mr 2 62
abbrev rO3:=x OQ (r rO2 rO2)
abbrev pC9:=e (B 7 u0 (E 4 rLP (D 2 rO3 rO3))) (c u0 (c u0 (c u0 rOQ)))
abbrev rO4:=A 27 (B 15 (B 6 pC7 pC7) (B 9 pC7 (s (d (h (g rOX (b iT iT)) (h (e a3 a3) (b rC hU))) (c pC8 (c pC8 pC8))) (k rOZ rOZ)))) (C 14 (D 7 (e (h rO0 rO0) (e rO1 rO1)) pC9) (D 7 pC9 pC9))
abbrev rO5:=my 12 30 5
abbrev rO6:=g Ml (e fR fR)
abbrev rO7:=d pkP (d rO6 rO6)
abbrev rO8:=d lG rKZ
abbrev rO9:=d rO8 rO8
abbrev rPA:=d lG (d rO9 rO9)
abbrev rPB:=my 6 31 12
abbrev rPC:=d rF1 (b Di (c rPB rPB))
abbrev rPD:=my 30 31 12
abbrev rPE:=my 13 62 24
abbrev rPF:=b (f rhQ (g g1 Hb)) (g hA (b ED ED))
abbrev rPG:=z PU bX
abbrev rPH:=my 6 14 0
abbrev rPI:=my 18 62 24
abbrev rPJ:=C 27 Pc Pc
abbrev rPK:=B 162 (C 54 rO4 rO4) (B 108 (B 18 (C 18 iW iW) (A 9 (c (k (s (b (c rO5 rO5) rL9) (d (k pCV pCV) (b (c (mz 9 30 3) (my 9 30 10)) pAT))) (h (i rO7 rO7) (F 3 (o Ay (i Ay Ay)) (d (d (b Fb aB) Mp) (c (mz 9 27 3) (my 9 27 9)))))) (d lG (d rPA rPA))) (m (d (k rPC rPC) (b (d kS (d pCM pCM)) (c rPD rPD))) (d (k (c rPE rPE) (v (f rPF rPF) (b (b (o pW5 (i rPG rPG)) RS) rF2))) (d (b (b (d aB (c rPH rPH)) (g cC (g cC DP))) pAT) (c rPI rPI)))))) (B 54 rPJ rPJ))
abbrev rPL:=my 9 123 68
abbrev rPM:=b rCV aU
abbrev rPN:=my 6 123 48
abbrev rPO:=my 18 123 58
abbrev rPP:=c rPO rPO
abbrev rPQ:=B 66 pC5 (B 21 Pd (m iW (d (m rPL (m rPL (d (j (f sS (f a3 (b (o J3 cJ) aA))) (f rPM rPM)) (c rPN rPN)))) (c rPP rPP))))
abbrev rPR:=h uK (h nJ uI)
abbrev rPS:=A 6 (h (b uK uK) (b (h tR pdQ) Na)) (h rPR rPR)
abbrev pDA:=my 8 123 30
abbrev pDB:=my 7 123 30
abbrev rPT:=ml 2 8 0 7 1 1
abbrev rPU:=b pxJ aU
abbrev rPV:=f rPU rPU
abbrev rPW:=B 72 (C 12 (d rPS (c pDA (c pDA pDA))) (C 12 (c pDB (c pDB pDB)) (E 9 (j (f CA (f a3 (b (g (ml 2 8 1 6 1 0) (e rPT rPT)) aG))) rPV) rPS))) rOH
abbrev rPX:=C 93 rPW rPW
abbrev rPY:=h (b O7 (b d2 (e Ow (o e0 aB)))) (m (my 3 62 52) rNM)
abbrev rPZ:=c n5 (o bX pMG)
abbrev rP0:=b rPZ rPZ
abbrev rP1:=e rjB SR
abbrev rP2:=mz 14 15 4
abbrev rP3:=n xN (b p6 p6)
abbrev rP4:=d M2 (c Cb Cb)
abbrev rP5:=F 1 rP4 rP4
abbrev pDC:=i p6 p6
abbrev rP6:=r Mx Mx
abbrev rP7:=e oQ oQ
abbrev rP8:=d rP7 rP7
abbrev rP9:=i OA OA
abbrev pDD:=my 21 27 9
abbrev pDE:=mz 27 39 9
abbrev Pg:=b (A 27 rP9 (F 27 OA rzS)) (o (g m9 (c pDD (c pDD pDD))) (c pDE (c pDE pDE)))
abbrev gY:=my 27 123 50
abbrev Ph:=B 27 gY Pg
abbrev pDF:=c gY gY
abbrev rQA:=B 27 gY Ph
abbrev rQB:=B 27 gY (B 27 gY rQA)
abbrev rQC:=B 27 gY rQB
abbrev rQD:=B 27 Ph rQB
abbrev rQE:=B 27 Pg Pg
abbrev pDG:=c pDF pDF
abbrev stP:=C 189 (D 108 (B 27 (B 54 (C 14 (v (t rPY rPY) (E 1 (ml 3 123 0 56 105 0) (f (b rP0 (b (n (ml 3 6 0 1 6 0) (i (z (c h3 h3) lL) (a 0 z8 qcM))) (b rP1 rP1))) (f rP0 (B 1 (my 6 32 8) (b (b (c MG FA) R3) pSB)))))) (A 7 (A 4 (m (mz 14 30 6) (b (k (d lI lI) (l DG rHM)) (c rP2 rP2))) (A 4 (d rP3 rP3) (B 4 (mz 14 16 8) (F 2 rP5 rP5)))) (h (b (F 4 pDC (B 4 (my 8 14 9) (p rP6 rP6))) (n oQ (i pDC pDC))) (b (F 3 (b pxT pxT) rH0) (i rP8 rP8))))) (B 27 Pg Ph)) (B 27 (c gY pDF) rQC)) (B 54 rQD rQD)) (D 27 (B 81 (B 54 Ph rQE) (B 54 rQA rQE)) (B 27 (c gY (c pDG pDG)) (B 27 pDG (B 27 gY rQC))))
abbrev rQF:=d rM4 (d DV DV)
abbrev rQG:=h (i p8H (c JS Ro)) rQF
abbrev rQH:=h (b (b (c (my 3 14 11) t4) rLH) rLF) (t (my 3 62 34) (h cI (b (b Ai aG) aD)))
abbrev rQI:=k rQH rQH
abbrev rQJ:=E 10 (my 2 123 86) (A 5 (d (k (f (q (b Lc bA) aQ) pqY) (h CA rIP)) (b (b A6 A6) (c (mz 5 31 5) (my 5 31 31)))) (k O6 rKP))
abbrev rQK:=C 20 (C 12 (A 6 (h rLE (h (c (my 9 15 13) (n aL (i w3 w3))) rQF)) (h rQG rQG)) (s rQI rQI)) (B 20 (my 22 123 92) (C 10 rQJ rQJ))
abbrev pDH:=o FZ rGV
abbrev rQL:=n sD u4
abbrev rQM:=f rQL rQL
abbrev pDI:=h (j (b pDH pDH) (j eW rQM)) (f (j pDH rQM) (b (b pAL (b p0 p0)) pCE))
abbrev pDJ:=D 5 pDI pDI
abbrev rQN:=my 10 123 59
abbrev rQO:=h (b (b (b rHL m3) C2) pBZ) (b (b ptC rAF) pBZ)
abbrev pDK:=j (f cI (b WL oR)) rPV
abbrev rQP:=s (k (f (f n6 s5) (b s5 pcC)) pDK) (k pDK pDK)
abbrev rQQ:=C 34 (C 20 (E 10 pDI pDJ) (C 10 pDJ pDJ)) (B 22 (C 12 (c rQN rQN) (s rQO rQO)) (C 11 rQP rQP))
abbrev rQR:=B 138 (C 41 rQK rQK) (C 69 rQQ rQQ)
abbrev rQS:=B 220 rQR rQR
abbrev rQT:=B 880 stP (B 440 rQS rQS)
lemma sw1:Aug 109 123 229 6689 0 0 0:=G 5024 (D 843 (B 411 rLR rLR) (B 408 (B 213 (C 123 (B 36 (C 35 (C 14 O9 O9) (C 21 O9 (E 14 pCJ O9))) (B 18 rL3 rL3)) (B 108 rJ7 (B 54 rMG rMG))) (C 105 (C 56 (D 28 (B 12 rMI rMI) pCO) (D 35 (E 15 pCQ (E 12 pCP (D 6 pCQ pCQ))) (B 35 pCR (E 20 (B 10 pCS pCT) (D 10 pCT pCT))))) (E 56 (B 49 (c pCR pCR) (D 28 (A 12 (D 9 (c rMR rMR) (A 6 (c (d (b On aS) (c rMS rMS)) (e O7 O7)) (B 6 A1 rMW))) (A 6 rMX rMX)) (B 14 rMZ rMZ))) (D 28 pCO pCO)))) (E 200 (D 104 rNW rNW) (B 100 rN6 rN6)))) (B 2558 (F 1242 (B 612 rOU rOU) (D 642 (B 330 rPK (C 165 rPQ rPQ)) (B 372 rPK (B 186 rPX rPX)))) (F 1279 rQT rQT))
abbrev rQU:=my 6 59 20
abbrev rQV:=my 15 59 20
abbrev rQW:=b (f rZ (b JX pL)) (c rOX pB1)
abbrev rQX:=x (my 2 59 39) (v rQW rQW)
abbrev rQY:=p rQX rQX
abbrev pDL:=b fH nD
abbrev rQZ:=d pvF (b pDL pDL)
abbrev rQ0:=my 5 6 1
abbrev rQ1:=g ZB (o (c rQ0 rQ0) qSV)
abbrev rQ2:=b rQ1 rQ1
abbrev rQ3:=b rQ2 rQ2
abbrev rQ4:=my 12 15 5
abbrev rQ5:=d dC (c rQ4 rQ4)
abbrev rQ6:=b rQ5 rQ5
abbrev rQ7:=j oP pvF
abbrev rQ8:=my 2 30 20
abbrev rQ9:=g rQ8 (e rQ8 rHS)
abbrev rRA:=my 5 8 1
abbrev rRB:=o (c rRA rRA) (i qG qG)
abbrev rRC:=b rRB rRB
abbrev pDM:=A 11 (C 8 (d (d (h (d Dd Dd) (b ptC (d pAO pAO))) (c rQU rQU)) (c rQV rQV)) (u rQY rQY)) (C 7 (d (d (j rQZ rQZ) rQ3) (b rQ6 rQ6)) (p (d (y (b oP oP) (k rQ7 (f (f J2 J2) (b oL a3)))) rQ3) (d (d rQ7 (b rQ9 rQ9)) (b rRC rRC))))
abbrev rRD:=mz 27 29 9
abbrev rRE:=my 9 15 6
abbrev rRF:=F 7 (d (v CR CR) (c rRE rRE)) (F 7 p94 pyM)
abbrev rRG:=my 13 27 9
abbrev rRH:=my 24 27 9
abbrev rRI:=B 13 (my 13 14 13) (G 13 bM (E 12 ry6 (s pCU pCU)))
abbrev pDN:=my 3 119 40
abbrev pDO:=mz 3 69 1
abbrev rRJ:=T 2 aT rL0
abbrev rRK:=g (v J0 J0) s7
abbrev pDP:=j rRK rRK
abbrev rRL:=D 16 (l pDN (l pDN (l pDN (b (b (n d6 t1) Js) (e pDO (c pDO pDO)))))) (A 8 (A 4 (g (p rRJ rRJ) (b qAT (e pAI pAI))) pDP) (A 4 pDP pDP))
abbrev rRM:=C 19 rRL rRL
abbrev rRN:=B 121 pDM (C 76 (B 27 (A 9 (A 9 (c rRD rRD) (i rRF (d fR (c rRG rRG)))) (b (i rRF rOB) (i (g pC1 (g pC1 Pb)) (c rRH rRH)))) (B 27 (my 27 119 53) (A 27 (b (i rzU pYE) rP9) (A 27 (i yO (g m9 pyN)) (F 27 pYC (E 27 nA (G 26 Oq (F 13 rRI rRI)))))))) (C 38 rRM rRM))
abbrev rRO:=B 143 (B 22 pDM pDM) rRN
abbrev rRP:=my 6 59 15
abbrev rRQ:=my 6 30 0
abbrev rRR:=f (T 1 oU (q m6 aQ)) (q (b pzQ aQ) o5)
abbrev rRS:=D 2 rRR rRR
abbrev rRT:=C 8 (b (c rRP rRP) (b (g u5 (e u5 u5)) (c rRQ rRQ))) (u rRS rRS)
abbrev rRU:=B 8 rRT rRT
abbrev rRV:=B 16 rRU rRU
abbrev pDQ:=b qJ qJ
abbrev rRW:=o KC eK
abbrev rRX:=e bY bY
abbrev rRY:=h (c rbB gN) (b (S 3 k2 (l k2 (e nO k2))) (i rRX rRX))
abbrev rRZ:=my 10 119 67
abbrev rR0:=c rRZ rRZ
abbrev rR1:=my 5 59 16
abbrev rR2:=c rR1 rR1
abbrev rR3:=d (c (k (f k9 pv4) (h o1 rqB)) (b (n aK rpT) (c (mz 5 30 5) (my 5 30 30)))) (c rR2 rR2)
abbrev rR4:=c Ja sH
abbrev rR5:=my 10 30 16
abbrev pDR:=my 5 59 21
abbrev rR6:=A 5 c6 qlV
abbrev Dr:=g u1 (g u1 (g u1 rNG))
abbrev rR7:=c (c (y rJ2 (b rR6 A6)) Dr) (c Dr Dr)
abbrev rR8:=my 2 30 5
abbrev rR9:=b u5 (e rR8 rR8)
abbrev rSA:=d b2 OR
abbrev rSB:=i rnH (n hD dP)
abbrev rSC:=g pB0 (g pB0 (b (o pcP KF) (b KF KF)))
abbrev rSD:=C 39 (D 32 rRV rRV) (B 30 (d (A 6 (m (ml 6 59 0 19 56 0) (b (b (h s8 FD) pDQ) (b rRW rRW))) (h rRY rRY)) (c rR0 rR0)) (A 15 (D 5 (w rR3 rR3) (w (b (b (i prK (d BT BT)) (i U1 U1)) (b rR4 rR4)) (w (b pwA (c rR5 rR5)) (d (w (my 5 59 40) (l (j pzJ (j dC (T 2 bD pHR))) (h (b zE aC) (b IP aS)))) (c pDR (c pDR pDR)))))) (D 5 (A 5 rR7 rR7) (c (c (E 5 rR9 (E 5 rR9 (j (l pWL (l T4 FQ)) (j rSA (f rSB rSB))))) (b Dr Dr)) (b rSC rSC)))))
abbrev rSE:=B 103 rSD rSD
abbrev pDS:=my 6 55 37
abbrev rSF:=T 1 q3 L6
abbrev rSG:=B 2 (my 4 55 36) (r rSF rSF)
abbrev pDT:=D 4 (c pDS (c pDS pDS)) (D 2 rSG rSG)
abbrev rSH:=D 4 pDT pDT
abbrev pDU:=C 8 rSH rSH
abbrev rSI:=C 16 pDU pDU
abbrev rSJ:=d qW (d qW qW)
abbrev pDV:=my 6 28 17
abbrev rSK:=b rSJ (c pDV pDV)
abbrev pDW:=b Ur hS
abbrev rSL:=t rSK (m rSK (h (c (mz 6 27 3) rSJ) (m pDV (l pDW (f (j bY (F 1 zA zA)) (b L4 mJ))))))
abbrev rSM:=b (b qO CX) rE9
abbrev rSN:=f s6 s6
abbrev rSO:=j q3 (T 2 aT rSN)
abbrev rSP:=C 17 pDU (C 11 (t rSL rSL) (E 7 pDT (B 7 (c (my 7 55 50) rSM) (c (u (b (b rzJ aW) iV) (p rSO rSO)) rSM))))
abbrev rSQ:=F 66 (B 32 rSI rSI) (B 33 rSP rSP)
abbrev rSR:=b OX OX
abbrev rSS:=b rSR rSR
abbrev pDX:=n dM OX
abbrev pDY:=d pDX pDX
abbrev pDZ:=i pDY pDY
abbrev rST:=b pDZ pDZ
abbrev rSU:=i (k (d rSS rSS) (g (b pt4 a2) (b pgV pgV))) (d rST rST)
abbrev rSV:=W 0 dM sU
abbrev rSW:=b rSV rSV
abbrev rSX:=b (b rSW rSW) (e (my 3 25 15) psU)
abbrev rSY:=d rSX rSX
abbrev pD0:=b u4 u4
abbrev rSZ:=b pD0 pD0
abbrev rS0:=G 1 Ga (e (b eF pnG) aA)
abbrev rS1:=mz 4 11 3
abbrev rS2:=c rS1 rS1
abbrev rS3:=T 0 (e rS2 rS2) (q f7 tS)
abbrev rS4:=c ph0 ph0
abbrev rS5:=g (h (j rSZ (f rS0 rS0)) (h rSZ (h pD0 (j qLU (F 1 uW uW))))) (b (b rS3 rS3) (e rS4 rS4))
abbrev rS6:=y rS5 rS5
abbrev rS7:=B 20 (A 7 (F 3 rSU rSU) (d (A 7 pwP (F 7 CY (C 7 (g lA iG) rrF))) (g ruG (d rSY rSY)))) (C 10 rS6 rS6)
abbrev rS8:=B 33 rS7 rS7
abbrev rS9:=B 66 rS8 rS8
abbrev Pj:=my 49 111 87
abbrev Pk:=b qUH aW
abbrev pD1:=j (f r1 (b rnF aD)) (f Pk Pk)
abbrev pD2:=k pD1 pD1
abbrev pD3:=s pD2 pD2
abbrev rTA:=b (q rB aI) aQ
abbrev Pl:=f (T 1 q3 rTA) (q rTA lD)
abbrev rTB:=C 13 pD3 (C 7 pD2 (u pD1 (p Pl Pl)))
abbrev pD4:=B 49 Pj (C 25 (C 12 pD3 pD3) rTB)
abbrev rTC:=C 49 pD4 pD4
abbrev pD5:=B 49 Pj pD4
abbrev rTD:=B 98 rTC (C 49 pD5 pD5)
abbrev rTE:=B 196 rTD rTD
abbrev rTF:=b qo9 gN
abbrev Pm:=g cI (e cI cI)
abbrev rTG:=b (b rTF Pm) (b Pm Pm)
abbrev pD6:=my 6 111 55
abbrev rTH:=d rTG (c pD6 (c pD6 pD6))
abbrev rTI:=C 9 rTH rTH
abbrev rTJ:=C 18 rTI rTI
abbrev rTK:=B 36 rTJ rTJ
abbrev rTL:=n i2 Bh
abbrev rTM:=mz 12 38 6
abbrev rTN:=e pyI ry9
abbrev rTO:=e cW cW
abbrev rTP:=i pgU (i rJ5 m4)
abbrev rTQ:=c rTP (d AT AT)
abbrev rTR:=h rTQ rTQ
abbrev pD7:=my 3 111 56
abbrev rTS:=E 9 pD7 rTG
abbrev rTT:=B 9 rTS rTS
abbrev pD8:=my 10 111 55
abbrev rTU:=g (b (b NN f2) (b f2 f2)) (c pD8 (c pD8 pD8))
abbrev rTV:=m rTU rTU
abbrev pD9:=my 12 111 55
abbrev rTW:=c pD9 (c pD9 pD9)
abbrev rTX:=b rTF (b pDQ pDQ)
abbrev rTY:=g fN Zw
abbrev pEA:=b (C 9 rTX rTX) (d rTY rTY)
abbrev rTZ:=E 18 pD7 pEA
abbrev rT0:=C 36 (c rTW rTW) (B 18 rTZ rTZ)
abbrev pEB:=my 24 111 55
abbrev rT1:=c pEB (c pEB pEB)
abbrev rT2:=E 36 pD7 (C 18 pEA pEA)
abbrev rT3:=C 72 (c rT1 rT1) (B 36 rT2 rT2)
abbrev rT4:=B 72 rT3 rT3
abbrev rT5:=f rqN (n a5 gB)
abbrev Pn:=j (f (b gB gB) (b (b jY bP) r1)) (f rT5 rT5)
abbrev rT6:=b LB LB
abbrev pEC:=T 1 eR (b pf9 aQ)
abbrev Po:=q pEC qOH
abbrev pED:=f (f rT6 pEC) Po
abbrev pEE:=u Pn (D 2 pED pED)
abbrev pEF:=C 7 pEE pEE
abbrev Pp:=C 14 (C 7 (k Pn Pn) pEE) pEF
abbrev Pq:=C 28 Pp (C 14 pEF pEF)
abbrev rT7:=B 27 Pp Pp
abbrev rT8:=j (b (g Dh eR) gB) (j CG (b rnN Be))
abbrev rT9:=v Po Po
abbrev rUA:=p Po rT9
abbrev pEG:=l pED Pn
abbrev rUB:=w pEG pEG
abbrev rUC:=D 10 pEG rUB
abbrev rUD:=B 25 (A 5 (d (k (f (q (e Dh JR) eR) (T 1 eR (b yG bF))) rT8) (b (b Ao (g (my 2 34 34) (g (mz 2 34 2) aJ))) (c (mz 5 49 5) (my 5 49 49)))) (k rT9 rUA)) (E 15 rUB rUC)
abbrev rUE:=D 35 rUD rUD
abbrev pEH:=D 15 (h (d rT8 (b rqR (b (b aO aB) z2))) rUA) rUC
abbrev rUF:=E 42 (B 21 (my 7 195 144) pEH) (D 21 pEH pEH)
abbrev rUG:=B 63 rUF rUF
abbrev rUH:=D 126 rUG rUG
abbrev pEI:=C 504 (B 275 (B 110 (B 55 Pq Pq) (B 55 Pq (B 55 (my 55 195 144) Pq))) (C 140 (B 81 rT7 (B 54 Pp rT7)) (C 70 rUE rUE))) (C 252 rUH rUH)
abbrev suE:=B 999 (F 288 (C 147 (B 72 rTK rTK) (C 72 (C 12 (D 36 (A 12 (B 15 (b (d rTL rTL) (c rTM rTM)) (A 9 (b (i (H 3 G3 (X 9 0 3 psM (V yC))) (e rTN rTN)) (c pyH ry8)) (h (F 3 (m (ml 6 12 0 33 7 0) (d prT (c qD qD))) (i (G 3 bR (G 3 bR rAO)) (i rTO rTO))) (m (mz 12 14 6) rTP)))) (A 6 rTR rTR)) (D 18 rTT rTT)) (B 6 rTV rTV)) (B 36 rT0 rT0))) (C 144 rT4 rT4)) pEI
abbrev rUI:=my 3 27 15
abbrev rUJ:=b NM cR
abbrev rUK:=b (g rUI (e rUI rUJ)) pRQ
abbrev rUL:=e rUK rUK
abbrev Pr:=d rUL rUL
abbrev rUM:=d Pr Pr
abbrev rUN:=c qFF eK
abbrev rUO:=e ER ER
abbrev Ps:=b Zl rUO
abbrev rUP:=c (my 6 30 30) Pm
abbrev pEJ:=b (H 15 (i rUN rUN) (C 10 Ps (y Ps Ps))) (d rUP rUP)
abbrev rUQ:=my 12 55 45
abbrev rUR:=my 2 27 12
abbrev rUS:=b (e rUR rUR) pDW
abbrev rUT:=b LD sS
abbrev rUU:=b pvD aI
abbrev rUV:=b (b cZ aA) aW
abbrev pEK:=k (j q3 (T 2 aT rUU)) (h r1 rUV)
abbrev rUW:=y (b BW (b dC aQ)) pEK
abbrev pEL:=w rUQ (w rUQ (y (g rUS rUT) rUW))
abbrev rUX:=z AH Wj
abbrev rUY:=g qB (e qB xR)
abbrev rUZ:=g (my 2 30 30) cI
abbrev rU0:=b (A 5 rUO Ps) (e rUZ rUZ)
abbrev rU1:=C 10 (b (b (c BV rt0) (b rUX rUX)) (b rUY rUY)) (y rU0 rU0)
abbrev rU2:=my 25 55 45
abbrev rU3:=b (b OP OP) (b (o rP pU) (c (mz 7 26 7) (my 7 26 26)))
abbrev rU4:=f rT6 (T 1 eR (b VC aT))
abbrev rU5:=x (f (q (b yG aN) eR) pEC) (x (my 2 97 74) (r rU4 rU4))
abbrev rU6:=B 8 (d rU3 rU3) (u rU5 rU5)
abbrev rU7:=C 8 rU6 rU6
abbrev rU8:=e qUZ pDX
abbrev rU9:=e rU8 rU8
abbrev rVA:=i rU9 rU9
abbrev rVB:=e (n aX pC) k2
abbrev rVC:=mz 7 13 5
abbrev rVD:=j (b rVA rVA) (b (D 2 (n dK (e pwY pwY)) (f rVB rVB)) (c rVC (c rVC (g bM W3))))
abbrev rVE:=p rVD rVD
abbrev rVF:=u rVE rVE
abbrev rVG:=F 8 rVF rVF
abbrev rVH:=my 5 111 24
abbrev Pt:=my 5 55 33
abbrev rVI:=b qW rGE
abbrev rVJ:=c Pt (c Pt Pt)
abbrev rVK:=my 7 56 22
abbrev pEM:=my 9 56 25
abbrev pEN:=f (g Pt (g (g (mz 2 55 1) (d rVI rVI)) (e rVJ rVJ))) (c (d (q (b qSL mW) rHR) (c rVK rVK)) (c pEM (c pEM pEM)))
abbrev pEO:=x pEN (r pEN pEN)
abbrev rVL:=l (d (D 2 Pl Pl) (c rVH rVH)) pEO
abbrev rVM:=k pEO pEO
abbrev pEP:=my 25 111 87
abbrev pEQ:=B 25 pEP (B 25 pEP rTB)
abbrev rVN:=B 25 pEP pEQ
abbrev rVO:=B 50 (C 25 pEQ pEQ) (C 25 rVN rVN)
abbrev rVP:=B 49 (c Pj Pj) pD5
abbrev rVQ:=B 98 rTC (C 49 rVP rVP)
abbrev suL:=D 2775 (B 1578 (F 784 (F 264 (B 130 rSQ rSQ) (D 132 rS9 rS9)) (B 392 rTE rTE)) suE) (B 1998 (B 618 (C 64 (A 30 (F 45 (C 20 rUM (y pEJ pEL)) (C 15 (C 15 pEJ pEJ) (C 10 pEL rU1))) (F 15 (C 15 rUM (B 15 (c rU2 rU2) (C 10 (y (g rUS (b rUJ (b (b h6 fV) oQ))) rUW) (C 10 rUT (y pEK pEK))))) (C 10 (d pEL Pr) (C 10 Pr rU1)))) (A 32 (C 16 rU7 rU7) (F 16 rVG rVG))) (F 392 (C 200 (E 12 (D 7 rVL rVL) (B 6 rVM rVM)) (B 100 rVO rVO)) (B 196 rVQ rVQ))) (B 999 pEI pEI))
lemma sw2:Aug 111 119 227 6590 0 0 0:=G 5661 (C 412 (B 374 rRN (B 187 rRO rRO)) (D 206 rSE rSE)) suL
abbrev rVR:=my 2 58 28
abbrev pER:=b kO rKY
abbrev rVS:=A 5 (c (mz 5 58 5) (my 5 58 58)) (A 5 (c (mz 5 29 5) (my 5 29 29)) (b (A 5 rP XY) Bt))
abbrev pES:=E 5 (b (e rVR rVR) pER) rVS
abbrev pET:=w pES pES
abbrev pEU:=my 5 29 18
abbrev pEV:=b (b bX rP) kQ
abbrev pEW:=my 7 29 11
abbrev rVT:=c pEW pEW
abbrev rVU:=my 5 29 11
abbrev pEX:=c rVU rVU
abbrev rVV:=d o2 pEX
abbrev rVW:=b g5 peT
abbrev pEY:=b z0 z0
abbrev rVX:=c pEY pEY
abbrev rVY:=d rVX rVX
abbrev rVZ:=g mZ (e bU bU)
abbrev rV0:=mz 7 8 2
abbrev rV1:=c (o (d qC (g SA (d lJ lJ))) (c rV0 rV0)) (g mT Dq)
abbrev rV2:=r rV1 rV1
abbrev rV3:=x (my 2 59 30) (b (j aT (b pqB aI)) o5)
abbrev pEZ:=my 7 59 30
abbrev rV4:=c pEZ pEZ
abbrev rV5:=e (B 7 (b (o cH pU) qQL) (E 4 (t (my 3 59 30) (b (b p7 aD) f2)) (D 2 rV3 rV3))) (c pEZ (c rV4 rV4))
abbrev pE0:=D 28 (E 20 (B 10 pES pET) (D 10 pET pET)) (A 14 (A 7 (B 2 (d (E 5 (c pEU pEU) (D 5 pEU (c (A 5 Ao rR6) pEV))) (c pEW (c rVT rVT))) (c (v rVV rVV) (c (my 14 29 15) (d rVW rVW)))) (H 4 (r (c (F 2 (i pj0 pj0) (g (f BY BY) (b plP plP))) rVY) (c (i (i (n hF sV) pDY) (i rVZ rVZ)) rVY)) (D 2 rV2 rV2))) (D 7 rV5 rV5))
abbrev pE1:=D 63 pE0 pE0
abbrev rV6:=b aB aS
abbrev Pu:=b C3 CV
abbrev pE2:=f Pu (f CV (q Cy dC))
abbrev rV7:=k pE2 (j (b lB o1) (f lB (b pxJ a3)))
abbrev rV8:=my 7 117 88
abbrev rV9:=c rV8 rV8
abbrev Ds:=my 9 117 88
abbrev rWA:=my 8 58 28
abbrev rWB:=d pER pER
abbrev rWC:=mz 2 59 1
abbrev rWD:=b (j oU (b rUU aQ)) (e rWC rWC)
abbrev rWE:=C 9 (b (c rWA rWA) (d rWB rWB)) (y (p rWD rWD) rVS)
abbrev rWF:=B 9 rWE rWE
abbrev pE3:=b pqO pqO
abbrev rWG:=h (b pE3 pE3) (h cA Oo)
abbrev rWH:=f (b (q qT aT) lD) rCS
abbrev pE4:=my 7 113 28
abbrev rWI:=d (B 7 (my 7 113 65) (u rWG (D 2 rWH rWH))) (c pE4 (c pE4 pE4))
abbrev rWJ:=d rFU pP
abbrev rWK:=F 2 rWJ rWJ
abbrev rWL:=A 15 (b (o IQ (n aH Fp)) (b Fp Fp)) (b (C 8 (u (f xP Cu) (j Oj Oj)) (A 4 rWK rWK)) (o Ax (o cR (i sH sH))))
abbrev pE5:=B 15 (my 15 113 65) rWL
abbrev rWM:=C 30 (B 7 rWI rWI) (B 15 pE5 pE5)
abbrev rWN:=mz 14 14 6
abbrev rWO:=mz 7 14 3
abbrev rWP:=c rWO rWO
abbrev pE6:=c qB qB
abbrev rWQ:=my 14 28 11
abbrev rWR:=my 14 57 24
abbrev rWS:=b fC tO
abbrev rWT:=e (b pi3 BM) (g (my 4 14 4) (e rWS rWS))
abbrev rWU:=f rWT rWT
abbrev rWV:=c l2 pxU
abbrev rWW:=b rWV rWV
abbrev rWX:=e KR KR
abbrev rWY:=O 1 G2 (g JO (O 0 rWX rWX))
abbrev rWZ:=j aW B6
abbrev rW0:=b Mc aW
abbrev rW1:=h (m (my 5 56 50) (l (b cA cA) (m (my 3 56 46) (f rWZ rW0)))) (l (my 4 57 24) (m (my 4 57 54) (h rGJ (h iG pB3))))
abbrev rW2:=my 5 113 28
abbrev Dt:=b yJ b2
abbrev rW3:=b oK pb4
abbrev rW4:=r Dj Dj
abbrev rW5:=C 40 (B 21 (b (b (i (c rWN rWN) (d rWP (d aB pE6))) (c rWQ rWQ)) (c rWR rWR)) (C 12 (A 5 (j rWU rWU) (h (j rWW (f rWY rWY)) (h rWW (h (c DR p8E) (e uI (n Ea qwH)))))) (D 6 rW1 rW1))) (B 25 pE5 (B 10 rWL (C 10 (c rW2 rW2) (A 5 (d (l (f Dt Dt) (f (f py9 py9) (b (b t6 a6) aB))) (b rW3 rW3)) (k rW4 (x Dj rW4))))))
abbrev rW6:=B 122 (C 44 rWM rWM) (C 61 rW5 rW5)
abbrev rW7:=B 210 rW6 rW6
abbrev Pv:=my 3 113 65
abbrev rW8:=l Pv (l Pv (t Pv rWG))
abbrev rW9:=f Db o0
abbrev rXA:=f (b Dt b3) Dj
abbrev pE7:=my 8 113 48
abbrev rXB:=k (C 7 (l Pv rW8) (B 7 (my 7 113 85) (u (j (b Db b4) rW9) (p rXA rXA)))) (d rW8 (c pE7 (c pE7 pE7)))
abbrev rXC:=mz 7 26 5
abbrev rXD:=mz 14 26 9
abbrev rXE:=my 26 28 14
abbrev rXF:=my 26 57 34
abbrev pE8:=b (b (i (d (c rXC rXC) (d eJ (c pjR pjR))) (c rXD rXD)) (c rXE rXE)) (c rXF rXF)
abbrev pE9:=B 13 pE8 rXB
abbrev rXG:=B 13 pE8 pE9
abbrev rXH:=D 39 (B 13 rXB (B 13 pE8 rXG)) (B 26 rXG (B 13 pE9 pE9))
abbrev pFA:=my 3 56 45
abbrev rXI:=f rWZ Pk
abbrev pFB:=l (c pFA pFA) (l pFA (e rXI (b b4 rCX)))
abbrev pFC:=my 7 56 45
abbrev rXJ:=f pkC pkC
abbrev rXK:=b pBK pBK
abbrev rXL:=mz 7 28 3
abbrev rXM:=c rXL rXL
abbrev rXN:=j rWP (j Nf (x pqA pyE))
abbrev rXO:=D 4 pFB (A 4 (c rXM rXM) (B 2 rXN rXN))
abbrev rXP:=C 14 (E 7 (m pFB pFB) (B 7 (c pFC (c pFC pFC)) (c (u rXI (j rXJ rXJ)) (b rXK ru4)))) (C 7 rXO rXO)
abbrev rXQ:=o Tz xB
abbrev pFD:=l (b (O 0 (c rY rY) qJ0) pTP) (c (l DG pHO) (c rXQ rXQ))
abbrev rXR:=my 8 15 6
abbrev rXS:=my 9 15 9
abbrev Pw:=d aB N7
abbrev rXT:=c (my 7 15 8) (n aF Pw)
abbrev rXU:=d CR ZI
abbrev rXV:=B 1 rXU rXU
abbrev rXW:=B 4 (d rXT rXT) (p rXV rXV)
abbrev pFE:=e n4 n4
abbrev rXX:=g mT pFE
abbrev rXY:=b (g d9 ES) cX
abbrev rXZ:=mz 8 8 2
abbrev rX0:=d (v rXY rXY) (o Hu (X 48 0 0 rXZ (V rXZ)))
abbrev rX1:=my 7 15 3
abbrev rX2:=my 14 15 6
abbrev pFF:=A 7 (F 4 rXW rXW) (B 7 (i (c pCL rIG) (d rXX rXX)) (F 3 (B 2 rX0 rX0) (c (d (l pWJ Dm) (c rX1 rX1)) (c rX2 rX2))))
abbrev rX3:=D 57 (B 27 rXP rXP) (D 30 (B 15 (A 6 (F 3 pFD pFD) (F 3 pFD (c (d pIF (c rXR rXR)) (d (c I8 Dp) (c rXS (c rXS (o cB w0))))))) pFF) (B 15 pFF pFF))
abbrev rX4:=my 7 14 6
abbrev rX5:=c pbG (c p5 Nf)
abbrev rX6:=b g4 (c Tr Tr)
abbrev Du:=my 7 29 20
abbrev rX7:=E 7 (b (c rX4 (i rX5 rX5)) (e (o qLS (d G9 rG)) (c rX6 rX6))) (B 7 Du (B 7 Du (B 7 Du (B 7 Du (B 7 Du (b (A 7 tE wU) (o cH TN)))))))
abbrev rX8:=D 7 rX7 rX7
abbrev pFG:=my 6 29 12
abbrev rX9:=n bS HJ
abbrev rYA:=my 7 29 12
abbrev rYB:=d (j (b rX9 rX9) (b pyE Mv)) (c rYA rYA)
abbrev pFH:=B 2 rYB rYB
abbrev pFI:=B 4 (k (c pFG (c pFG pFG)) (h rJU (d uM eW))) pFH
abbrev rYC:=H 29 (C 14 rX8 rX8) (F 15 (D 7 pFI pFI) (D 8 pFI (B 4 pFH pFH)))
abbrev u6:=my 7 14 11
abbrev rYD:=c u6 u6
abbrev rYE:=c u6 rYD
abbrev pFJ:=v qT qT
abbrev rYF:=c rYD (c u6 (c u6 (c u6 pBK)))
abbrev pFK:=my 7 29 7
abbrev rYG:=c pFK pFK
abbrev rYH:=r k9 k9
abbrev rYI:=p rYG (x (my 2 29 22) (x CV rYH))
abbrev pFL:=c px1 Ot
abbrev rYJ:=d rNZ pFL
abbrev Dv:=j (g Dt b3) (v k9 k9)
abbrev pFM:=b (F 1 kP kP) oO
abbrev rYK:=n fE s4
abbrev rYL:=e Dl (c Dl Dl)
abbrev rYM:=C 30 (A 7 (e (B 7 (b rYE rYE) (c (u rUV (j pFJ pFJ)) rXK)) (b rYF rYF)) (B 4 (d (l o1 (l (my 3 29 22) (h (e t4 t4) (h qXW G0)))) (c pFK rYG)) (B 2 rYI rYI))) (B 18 (A 6 (F 3 (d (l pv0 rNY) pFL) rYJ) (H 3 rYJ (F 3 pFL (d (b Kj Ky) pC0)))) (s (E 9 Dv (B 9 (my 5 57 39) (A 5 (j pFM pFM) (h (f rYK rYK) (b zD oO))))) (E 6 (g Dk rYL) (t Dv (h (b uV uV) ru1)))))
abbrev rYN:=B 44 rYM rYM
abbrev rYO:=g dT (b y6 y6)
abbrev rYP:=r MJ MJ
abbrev pFN:=my 7 13 3
abbrev rYQ:=e bL bL
abbrev rYR:=A 8 (B 7 (d uV (g lA (d uV uV))) (C 7 (c rYO rYO) (E 7 (e rZ rZ) (A 4 (t p3 IG) (F 2 rYP rYP))))) (w (F 3 (c pFN (c pFN pFN)) (F 3 (i rYQ rYQ) (d rM3 Ky))) (y (e JQ JQ) (e (A 4 (n q1 gE) (B 4 pdM (j x1 x1))) rKT)))
abbrev pFO:=n aF OO
abbrev rYS:=c (my 7 13 7) pFO
abbrev rYT:=i rYS rYS
abbrev rYU:=e OW OW
abbrev rYV:=i pFO pFO
abbrev rYW:=mz 8 10 6
abbrev rYX:=i m4 (c rYW rYW)
abbrev rYY:=j (c rYV rYV) (g (j qA0 qS0) (c rYX rYX))
abbrev rYZ:=B 7 (C 15 rYR rYR) (B 4 (F 3 (i rYT rYT) (i (k rYU (l CJ (o Tl eK))) (d rYU rHF))) (p rYY rYY))
abbrev rY0:=D 37 rYZ rYZ
abbrev rY1:=z (mr 3 7) (i xQ gE)
abbrev rY2:=f rY1 rY1
abbrev rY3:=h (g (f xP pzS) (b iR Dc)) (g rv8 (b Dc AD))
abbrev rY4:=C 15 (k (A 5 (j rY2 rY2) (y (b iR AD) (h (B 2 t5 Oj) (m C4 vQ)))) (m pB7 (l (my 2 57 54) (h (c pAU pAU) (h kG Dm))))) (C 9 (E 6 (g lF (b (b qX aQ) o5)) rY3) (E 6 (j (q (f kT qz9) iE) (q (j kT (T 1 zS zS)) iE)) rY3))
abbrev rY5:=g mZ Ch
abbrev rY6:=b rY5 rY5
abbrev pFP:=my 7 57 25
abbrev rY7:=b b3 CU
abbrev Px:=f b2 CR
abbrev rY8:=b pB5 (b L7 pDL)
abbrev rY9:=n aF JC
abbrev pFQ:=i (g dT pEY) (i rY9 rY9)
abbrev pFR:=mz 15 15 5
abbrev rZA:=c pFR pFR
abbrev rZB:=my 2 29 9
abbrev rZC:=k (b eX pzB) rwE
abbrev rZD:=B 21 (B 27 rY4 rY4) (B 12 (s (d (h (b rY6 rY6) (l (my 3 29 16) (h gN (b FD FB)))) (c pFP (c pFP pFP))) (k (d (t rJT (h cA (h aB IP))) (c (my 4 57 44) (d rY7 rY7))) (m (my 8 57 39) (k (g pAX pAW) (l pAX (j (b (b (o sD b5) lQ) k0) (v Px Px))))))) (s (k (l rY8 (c (l (my 2 57 45) (j (b (b uL f8) k0) (r Da Da))) (g (mz 2 57 1) rGF))) (l rY8 (m (mz 5 57 4) (l (my 3 57 30) (e (h cA (h aB rv7)) (e (my 2 57 46) (b b3 pv5))))))) (B 6 (b (i pFQ pFQ) (o pFQ rZA)) (k (l (b pDW (e rZB rZB)) rZC) (k (b (b pkO k5) pa9) rZC)))))
abbrev Dw:=my 15 113 44
abbrev pFS:=my 9 15 5
abbrev rZE:=g cR (c pFS (c pFS pFS))
abbrev pFT:=g n4 rZE
abbrev rZF:=B 7 (my 7 8 7) FK
abbrev rZG:=g cR pFE
abbrev rZH:=c pFR rZA
abbrev pFU:=B 15 Dw (B 15 Dw (b (A 15 (i pFT pFT) (F 15 pFT (C 15 pFE (G 14 wX (F 7 rZF rZF))))) (b (o rZE (i rZG rZG)) (b rZH rZH))))
abbrev rZI:=B 15 (c Dw (c Dw Dw)) pFU
abbrev rZJ:=B 30 (C 15 pFU pFU) (C 15 rZI rZI)
abbrev pFV:=C 120 (A 150 (F 74 rY0 rY0) (B 75 rZD rZD)) (B 60 rZJ rZJ)
abbrev rZK:=f (b (q yJ aT) eX) pAH
abbrev rZL:=D 2 rZK rZK
abbrev u7:=my 7 113 59
abbrev rZM:=mz 4 58 2
abbrev pFW:=B 7 u7 (b (b (A 7 OO pLJ) (b Pw Pw)) (d fN (c rZM rZM)))
abbrev pFX:=B 7 u7 pFW
abbrev pFY:=D 7 u7 (B 7 u7 (B 7 u7 pFX))
abbrev rZN:=C 7 pFW pFW
abbrev rZO:=E 7 u7 pFY
abbrev rZP:=b (c Bo Bo) (g hS Sk)
abbrev rZQ:=my 6 57 21
abbrev rZR:=b (b (c pAV pAV) rZP) (c rZQ rZQ)
abbrev rZS:=my 3 28 21
abbrev rZT:=b OR qVG
abbrev rZU:=g rZS (g rZS (c (my 4 28 14) rZT))
abbrev pFZ:=my 3 57 44
abbrev rZV:=my 2 14 0
abbrev pF0:=b hS (e rZV rZV)
abbrev rZW:=my 2 29 4
abbrev rZX:=j aW (j bU (o g0 bL))
abbrev pF1:=b j7 qPY
abbrev rZY:=A 9 (b pF1 pF1) (A 9 pF1 (b (y (j pBT pBT) (k rSN (b hI a8))) qw3))
abbrev rZZ:=my 3 56 9
abbrev rZ0:=o fU pd4
abbrev rZ1:=b Oc t1
abbrev rZ2:=my 3 14 12
abbrev rZ3:=my 3 113 27
abbrev Py:=b (b qT b2) b3
abbrev rZ4:=C 15 (h (c (d (f (f Mc Mc) (b pzS aB)) (c rZZ rZZ)) (b (b rZ0 rZ0) (g pF0 rZT))) (m (my 6 57 23) (h (e rZ1 rZ1) (b (l rZ2 (l rZ2 (b Kj zU))) (e d2 d2))))) (B 6 rZY (s (c rZ3 rZ3) (h (x Py (r Py Py)) (l lC (j (b qU4 k0) rYH)))))
abbrev rZ5:=my 14 28 17
abbrev rZ6:=mz 7 14 4
abbrev rZ7:=mz 14 14 8
abbrev rZ8:=my 14 57 34
abbrev Dx:=b (b (c rZ5 rZ5) (i (d (d aB (c t5 t5)) (c rZ6 rZ6)) (c rZ7 rZ7))) (c rZ8 rZ8)
abbrev rZ9:=F 7 Pa pyL
abbrev pF2:=i rt1 (i qO qO)
abbrev r0A:=b (n aF (i y6 y6)) pU
abbrev r0B:=f Py rCH
abbrev pF3:=my 7 113 49
abbrev pF4:=D 21 (B 42 (C 12 (m rZR (h (b rZU rZU) (l pFZ (m (my 5 57 24) (l (b pF0 (e rZW rZW)) (h pE3 Oo)))))) (B 9 (d (j (b rW0 iV) (j (b Hv a3) rZX)) rZR) (B 9 (my 9 113 64) rZY))) (B 21 rZ4 rZ4)) (D 21 (c Dx Dx) (B 21 Dx (B 21 Dx (B 21 Dx (B 7 (A 7 (b (A 7 (i Pa Pa) rZ9) (b pF2 pF2)) (b (b rZ9 pF2) (d r0A r0A))) (d (B 7 (my 7 113 86) (u (j (b Pk b4) rW9) (p r0B r0B))) (c pF3 (c pF3 pF3))))))))
abbrev r0C:=O 1569 (D 642 (B 420 rW7 rW7) (B 512 (C 65 rXH rXH) (F 290 (F 111 rX3 rX3) (B 176 (F 57 rYC rYC) (F 88 rYN rYN))))) (D 733 (B 418 pFV pFV) (B 315 pFV (C 156 (D 78 (E 42 (B 14 (B 14 (u (u (j (b Db cA) (j rEF (j aB rB4))) rZL) (u (c (ml 3 113 0 294 16 0) (my 3 113 15)) rZL)) (C 7 pFX pFX)) (D 7 pFY pFY)) (D 14 (B 14 rZN rZN) (D 7 rZO rZO))) pF4) (D 78 pF4 pF4))))
lemma sw3:Aug 113 117 227 6596 0 0 0:=G 6102 (C 242 (C 126 pE1 pE1) (C 116 pE1 (D 53 pE0 (B 36 (C 9 (c (y (t (ml 3 117 0 149 68 0) (j (b (f aB (b (b rGR cJ) aG)) rV6) (j rV6 (f oL oL)))) (w (my 5 117 88) rV7)) (g (ml 4 117 0 352 30 0) (c rV9 rV9))) (B 9 Ds (B 9 Ds (B 9 Ds (B 9 Ds (B 9 Ds (y (p pE2 pE2) rV7))))))) (B 18 rWF rWF))))) (O 3051 r0C r0C)
abbrev Pz:=f eX OK
abbrev pF5:=f Pz (b o2 (b aT jS))
abbrev PA:=j (f iV lB) (f pzA pzA)
abbrev PB:=k pF5 PA
abbrev pF6:=k PA PA
abbrev u8:=s PB pF6
abbrev PC:=my 3 57 25
abbrev pF7:=my 5 29 16
abbrev PD:=f (d (e PC (c PC PC)) (g PC (b (b (b vM vM) (e kM k5)) (e (my 3 30 14) rv0)))) (b (g (b (b Qq fV) k5) (c pF7 (c pF7 pF7))) (b (c rX4 (o (i h6 qSY) DJ)) (g gM (d n4 n4))))
abbrev r0D:=O 0 kI kI
abbrev r0E:=g kM JQ
abbrev r0F:=f (b (o dV (z (W 0 dN mO) qWT)) r0E) (b (f tP (n qv7 tP)) r0E)
abbrev r0G:=b (g (b rgU rwP) (c (my 4 14 10) (o p2 nD))) (d Qy Qy)
abbrev pF8:=my 10 29 16
abbrev r0H:=c pF8 (c pF8 pF8)
abbrev r0I:=my 6 29 11
abbrev r0J:=my 6 58 23
abbrev r0K:=b (b rZP (c r0I r0I)) (c r0J r0J)
abbrev r0L:=s pF6 pF6
abbrev pF9:=C 23 (d (y PB PB) (d r0K r0K)) (C 12 u8 r0L)
abbrev r0M:=B 33 pF9 pF9
abbrev pGA:=B 66 (y (B 22 (my 22 115 101) (C 11 u8 u8)) (u PD (j (p (b (b (g qD (b r0D r0D)) (d Qa Qa)) (c (my 6 30 20) ryJ)) (v r0F r0F)) (d (f r0G r0G) (b r0H r0H))))) r0M
abbrev r0N:=B 93 pGA pGA
abbrev r0O:=B 99 (ml 45 115 0 1308 86 0) (B 66 pF9 r0M)
abbrev r0P:=y (p pF5 pF5) PB
abbrev pGB:=my 9 115 101
abbrev r0Q:=my 4 28 15
abbrev r0R:=b MI Bp
abbrev r0S:=my 3 58 29
abbrev r0T:=c pEX pEX
abbrev pGC:=f (b (g (c r0Q r0Q) (b r0R r0R)) (b (i oT oT) (o oT pd8))) (g (g (mr 2 58) (c r0S r0S)) (b r0T r0T))
abbrev r0U:=x pGC (r pGC pGC)
abbrev pGD:=my 3 115 101
abbrev r0V:=l pGD (t pGD (m pGD PA))
abbrev r0W:=t r0V r0V
abbrev Dy:=my 11 115 101
abbrev r0X:=B 11 u8 u8
abbrev r0Y:=D 44 (B 11 Dy (B 11 Dy (B 11 Dy (B 11 Dy (B 11 Dy u8))))) (B 22 r0X r0X)
abbrev r0Z:=my 5 115 14
abbrev r00:=r Pz Pz
abbrev r01:=B 1 PD PD
abbrev pGE:=l r01 (D 2 PD r01)
abbrev r02:=C 25 (D 55 r0Y r0Y) (D 10 (w (C 10 (c r0Z r0Z) (A 5 (k r00 (x Pz r00)) (d (l (f OK OK) (f (b (o g0 a2) aS) rDI)) (b pEV pEV)))) pGE) (w pGE pGE))
abbrev r03:=B 135 (B 99 pGA r0O) r02
abbrev u9:=my 45 115 86
abbrev PE:=j rB6 (f lB lB)
abbrev pGF:=k PE PE
abbrev PF:=s (k (f (f b3 C3) Pu) PE) pGF
abbrev r04:=C 11 PF PF
abbrev PG:=C 12 PF (s pGF pGF)
abbrev pGG:=C 23 r04 PG
abbrev pGH:=B 45 u9 pGG
abbrev r05:=B 45 u9 pGH
abbrev pGI:=B 45 pGH r05
abbrev r06:=B 90 pGI pGI
abbrev r07:=c u9 u9
abbrev r08:=B 45 u9 r05
abbrev r09:=j Db ruP
abbrev r1A:=f Dt C3
abbrev r1B:=r Pu Pu
abbrev Dz:=A 7 (d (u r09 (D 2 r1A r1A)) (b (d b4 (d b3 b3)) (b Pw CX))) (u (k rqG (f pxK (f k0 rCP))) (p r1B r1B))
abbrev pGJ:=h (c (mz 6 14 4) rSA) (g (m mT qS) iT)
abbrev r1C:=A 6 (h (c (my 6 28 21) (b JT JT)) pGJ) (h pGJ pGJ)
abbrev r1D:=B 21 Dz (E 18 PE (C 9 r1C r1C))
abbrev pGK:=my 7 115 29
abbrev r1E:=c pGK pGK
abbrev r1F:=c pGK (c r1E r1E)
abbrev r1G:=d r1D (d r1F r1F)
abbrev PH:=my 13 115 86
abbrev r1H:=c PH (c PH PH)
abbrev r1I:=c PH (c r1H r1H)
abbrev r1J:=B 91 (B 35 r1G r1G) (d (B 63 (B 14 Dz Dz) (B 49 Dz (B 35 Dz r1D))) (e r1I r1I))
abbrev pGL:=C 23 PG PG
abbrev r1K:=B 46 (my 46 115 86) pGL
abbrev vA:=my 23 115 86
abbrev pGM:=B 23 vA (B 23 vA PG)
abbrev r1L:=B 46 r1K (C 23 pGM pGM)
abbrev r1M:=B 23 vA (B 23 vA (B 23 vA (B 23 vA pGM)))
abbrev r1N:=D 368 (D 161 r1J r1J) (B 184 (B 92 r1L r1L) (B 46 (B 92 r1K (B 46 pGL pGL)) (C 23 r1M r1M)))
abbrev vB:=my 11 115 86
abbrev pGN:=B 11 vB (B 11 vB (B 11 vB PF))
abbrev pGO:=B 22 r04 (C 11 pGN pGN)
abbrev pGP:=B 44 pGO pGO
abbrev r1O:=B 11 vB (B 11 vB (B 11 vB pGN))
abbrev vC:=my 2 57 42
abbrev r1P:=k lC Dv
abbrev pGQ:=my 7 57 15
abbrev pGR:=c pGQ pGQ
abbrev PI:=d (l vC r1P) pGR
abbrev r1Q:=s PI (s (g vC (g vC (g vC (g vC (g vC lC))))) (k Dv Dv))
abbrev PJ:=f (f b3 (b Mx aQ)) (b Px pzP)
abbrev r1R:=my 2 29 6
abbrev r1S:=b pF0 (e r1R r1R)
abbrev r1T:=my 4 58 10
abbrev r1U:=D 2 PJ PJ
abbrev r1V:=C 8 (g PJ (b (e r1S r1S) (c r1T r1T))) (u r1U r1U)
abbrev r1W:=D 2 (ml 2 115 0 41 95 0) (f (f b3 (f aT Cy)) (b Px pzJ))
abbrev pGS:=my 8 115 33
abbrev DA:=my 3 115 82
abbrev r1X:=t OM OM
abbrev r1Y:=mz 4 29 2
abbrev pGT:=g (m pFZ Om) (c (my 4 57 32) (b (e eX eX) (c r1Y r1Y)))
abbrev pGU:=my 7 57 13
abbrev r1Z:=d (l pzI (l pFZ (e Om pzI))) (c pGU (c pGU pGU))
abbrev r10:=my 2 57 6
abbrev r11:=b Rc Rc
abbrev o7:=my 3 57 42
abbrev r12:=l o7 (e r09 (b (g OT lD) (g (my 2 29 20) pzB)))
abbrev r13:=d (l pBH r12) (c pGQ pGR)
abbrev r14:=e (my 3 57 34) (b cA rES)
abbrev r15:=g B6 t7
abbrev r16:=E 9 r14 (A 5 (j r15 r15) (h pFM (g qS iT)))
abbrev r17:=A 27 (C 9 (k (k pGT pGT) r1Z) (s r1Z (k pGT (m (my 8 57 27) (l (e r10 r10) (h (b r11 r11) (h kG rGH))))))) (F 15 (C 9 r13 (C 9 (g o7 (g o7 (g o7 (e o7 r14)))) r16)) (C 12 r13 (C 9 (l o7 (l o7 r12)) r16)))
abbrev pGV:=B 45 r17 r17
abbrev sv7:=F 1359 (D 690 (D 360 (B 135 r06 (B 45 pGI (B 45 r07 r08))) (B 180 r06 (B 45 (B 90 pGH (B 45 pGG pGG)) (B 45 (c u9 r07) r08)))) r1N) (D 690 (B 339 (C 154 (D 88 pGP pGP) (D 66 pGP (B 22 pGO (C 11 r1O r1O)))) (B 180 (B 90 (B 39 (A 18 (F 6 (k PI PI) (k PI (k pGR (k lC r1P)))) (F 9 r1Q r1Q)) (C 19 (B 20 (ml 28 115 0 1544 60 0) (C 10 r1V r1V)) (C 15 (d (B 4 (my 6 115 58) (p r1W r1W)) (c pGS (c pGS pGS))) (C 12 (l DA (l DA (l DA (t DA (m DA OM))))) (s r1X r1X))))) pGV) (B 90 pGV pGV))) r1N)
abbrev PK:=j (f cA o0) (f pAK pAK)
abbrev PL:=k PK PK
abbrev pGW:=s (l PJ PK) PL
abbrev pGX:=C 23 (B 22 (my 22 115 76) (C 11 pGW pGW)) (B 23 (my 23 115 76) (C 12 pGW (s PL PL)))
abbrev vD:=my 45 115 76
abbrev r18:=c vD vD
abbrev r19:=B 45 vD pGX
abbrev pGY:=c vD r18
abbrev o8:=my 13 115 39
abbrev pGZ:=h (g Dl (e Dk (c Dk Dk))) (l (my 3 58 20) (b (b rzZ d2) (b d2 d2)))
abbrev pG0:=mz 5 15 1
abbrev pG1:=c pG0 (c pG0 pG0)
abbrev r2A:=S 1 fB (c rlY (c xI pO1))
abbrev r2B:=b (f r2A r2A) (n sY (b oT oT))
abbrev r2C:=l (my 3 115 39) pGZ
abbrev r2D:=O 0 Bp Bp
abbrev r2E:=o (z m1 (e pp0 pp0)) r2D
abbrev r2F:=mz 5 6 1
abbrev r2G:=c r2F r2F
abbrev PM:=n (v d0 d0) (c r2G r2G)
abbrev r2H:=D 2 L9 PM
abbrev r2I:=H 4 (e L9 Bp) (O 2 PM PM)
abbrev r2J:=A 4 (F 2 r2H r2H) r2I
abbrev r2K:=e Ft Ft
abbrev pG2:=my 3 115 76
abbrev r2L:=l pG2 (l pG2 (t pG2 PK))
abbrev r2M:=D 6 PL (t r2L r2L)
abbrev swE:=C 58 (B 13 o8 (B 13 o8 (B 13 o8 (B 13 o8 (B 13 o8 (B 13 o8 (B 13 o8 (C 7 (t pGZ pGZ) (A 4 (g (h (b N2 N2) rpH) (b (b (b px3 px3) (c (my 5 15 3) pG1)) (c (my 5 30 6) (b pG1 pG1)))) (j r2B r2B)))))))))) (B 24 (C 28 (t r2C r2C) (A 14 (A 8 (h r2E r2E) r2J) (A 8 (A 4 (o (D 2 (i r2K r2K) PM) r2D) r2I) r2J))) (C 12 r2M r2M))
abbrev r2N:=i sU sU
abbrev r2O:=d t1 t1
abbrev r2P:=h pw3 AK
abbrev r2Q:=h Nh r2P
abbrev r2R:=b Ch Ch
abbrev r2S:=h (b r2R r2R) (h gN (h Me (l rM2 zG)))
abbrev r2T:=h pOO (i nO qK)
abbrev r2U:=c uU uU
abbrev r2V:=c uU r2U
abbrev r2W:=e r2V r2V
abbrev pG3:=my 3 29 10
abbrev r2X:=e pG3 (c pG3 pG3)
abbrev r2Y:=B 1 fE fE
abbrev r2Z:=D 2 r2Y r2Y
abbrev pG4:=c qn8 qn9
abbrev r20:=d (p (b qT aT) (j AQ pFJ)) (b pwT N1)
abbrev r21:=h pBI (h (e zU zU) (F 3 (e qY qY) re3))
abbrev r22:=h pBI (m CQ (g NN (e T6 T6)))
abbrev r23:=k r22 r22
abbrev pG5:=B 24 (C 9 (b rYL (b r2X r2X)) (b (b (b (i (E 9 bV (G 8 fE (F 4 r2Z r2Z))) DL) (i DL DL)) pG4) (b pG4 pG4))) (A 12 (A 6 (m r20 r20) (k r21 r21)) (A 6 r23 r23))
abbrev r24:=B 129 swE (C 66 (D 33 (A 15 (B 6 (A 6 (b (i (g F3 (b r2N r2N)) pDZ) (d r2O r2O)) (B 6 (my 12 29 26) (k r2Q r2Q))) (k r2S r2S)) (A 6 (d (D 9 uU (A 6 (m kG (m Bo r2T)) (B 6 s0 (h (m l2 rMT) (m GK p8X))))) r2W) (s r2W (D 6 r2U (h (m Bo (m IJ r2T)) rMU))))) pG5) (D 33 pG5 pG5))
abbrev r25:=C 400 (B 45 (B 45 (B 45 pGX pGX) (B 45 vD (B 45 r18 r19))) (B 45 (c pGY pGY) (B 45 pGY (B 45 vD r19)))) (D 200 r24 r24)
abbrev r26:=T 1 bO (e CP vW)
abbrev r27:=f (f y8 r26) (b r26 (b GQ b1))
abbrev pG6:=p r27 r27
abbrev pG7:=u (j (f cT (b pf1 bP)) (f NZ NZ)) pG6
abbrev pG8:=C 7 pG7 pG7
abbrev pG9:=B 29 (my 29 91 68) (C 15 pG8 (C 8 pG7 (u pG6 pG6)))
abbrev pHA:=F 58 (C 29 (B 28 (my 28 91 68) (C 14 pG8 pG8)) pG9) (C 29 pG9 pG9)
abbrev r28:=B 115 pHA pHA
abbrev r29:=b Ba pY4
abbrev r3A:=b qqQ i7
abbrev r3B:=mz 4 15 1
abbrev r3C:=c r3B r3B
abbrev r3D:=j (b r29 r29) (b (r r3A r3A) (e r3C r3C))
abbrev r3E:=e pE6 pE6
abbrev r3F:=j (d r3E r3E) (F 2 (i Ba Ba) (Y 6 0 2 qA2 (U (r Rn Rn))))
abbrev r3G:=my 13 115 76
abbrev r3H:=c r3G r3G
abbrev r3I:=b (z DD qtT) phE
abbrev pHB:=mz 4 29 1
abbrev r3J:=c pHB (c pHB pHB)
abbrev r3K:=b BP BP
abbrev r3L:=e r3K r3K
abbrev r3M:=my 6 15 12
abbrev r3N:=my 6 15 13
abbrev r3O:=c (d (f rZX pzT) (b iV (b aS a3))) (b (b rNB (c r3N r3N)) (c pa8 pa8))
abbrev r3P:=A 6 (s (b (b r3I r3I) (e r3J r3J)) (h (b (b (O 3 u4 qx5) phE) r3L) (h r3L (m r3M (m r3M r2P))))) (k r3O r3O)
abbrev r3Q:=C 24 (d (A 4 (p r3D r3D) (j r3F r3F)) (c r3H r3H)) (C 12 r3P r3P)
abbrev r3R:=B 32 r3Q r3Q
abbrev r3S:=my 46 115 76
abbrev r3T:=c r3S r3S
abbrev r3U:=c r3T r3T
abbrev r3V:=c r3U r3U
abbrev r3W:=B 128 (B 460 pHA (B 230 r28 r28)) (d (B 64 r3R r3R) (c r3V r3V))
lemma sw4:Aug 115 115 227 6598 0 0 0:=G 5290 (C 654 (D 282 (B 186 r0N r0N) (B 135 (B 48 r0O (C 27 (k (B 9 r0P (B 9 pGB (B 9 pGB (B 9 pGB r0P)))) r0U) (k (B 12 r0L (s r0W r0W)) r0U))) r02)) (D 327 r03 r03)) (D 2566 sv7 (B 1406 (F 580 r25 r25) (F 703 r3W r3W)))

end Deficit29A.Trees

namespace Deficit29A

theorem span_67_417 : CriticalTensor.Spans 67 417 481 13955 := CriticalAugmented.zero_iff_spans.mp Trees.swI
theorem span_69_351 : CriticalTensor.Spans 69 351 417 12095 := CriticalAugmented.zero_iff_spans.mp Trees.swJ
theorem span_71_307 : CriticalTensor.Spans 71 307 375 10884 := CriticalAugmented.zero_iff_spans.mp Trees.swK
theorem span_73_273 : CriticalTensor.Spans 73 273 343 9950 := CriticalAugmented.zero_iff_spans.mp Trees.swL
theorem span_75_249 : CriticalTensor.Spans 75 249 321 9323 := CriticalAugmented.zero_iff_spans.mp Trees.swM
theorem span_77_229 : CriticalTensor.Spans 77 229 303 8802 := CriticalAugmented.zero_iff_spans.mp Trees.swN
theorem span_79_213 : CriticalTensor.Spans 79 213 289 8399 := CriticalAugmented.zero_iff_spans.mp Trees.swO
theorem span_81_199 : CriticalTensor.Spans 81 199 277 8045 := CriticalAugmented.zero_iff_spans.mp Trees.swP
theorem span_83_187 : CriticalTensor.Spans 83 187 267 7746 := CriticalAugmented.zero_iff_spans.mp Trees.swQ
theorem span_85_179 : CriticalTensor.Spans 85 179 261 7593 := CriticalAugmented.zero_iff_spans.mp Trees.swR
theorem span_89_163 : CriticalTensor.Spans 89 163 249 7239 := CriticalAugmented.zero_iff_spans.mp Trees.swS
theorem span_91_157 : CriticalTensor.Spans 91 157 245 7129 := CriticalAugmented.zero_iff_spans.mp Trees.swT
theorem span_93_151 : CriticalTensor.Spans 93 151 241 7007 := CriticalAugmented.zero_iff_spans.mp Trees.swU
theorem span_97_141 : CriticalTensor.Spans 97 141 235 6824 := CriticalAugmented.zero_iff_spans.mp Trees.swV
theorem span_99_137 : CriticalTensor.Spans 99 137 233 6767 := CriticalAugmented.zero_iff_spans.mp Trees.swW
theorem span_101_133 : CriticalTensor.Spans 101 133 231 6702 := CriticalAugmented.zero_iff_spans.mp Trees.swX
theorem span_103_131 : CriticalTensor.Spans 103 131 231 6732 := CriticalAugmented.zero_iff_spans.mp Trees.swY
theorem span_105_127 : CriticalTensor.Spans 105 127 229 6653 := CriticalAugmented.zero_iff_spans.mp Trees.swZ
theorem span_107_125 : CriticalTensor.Spans 107 125 229 6673 := CriticalAugmented.zero_iff_spans.mp Trees.sw0
theorem span_109_123 : CriticalTensor.Spans 109 123 229 6689 := CriticalAugmented.zero_iff_spans.mp Trees.sw1
theorem span_111_119 : CriticalTensor.Spans 111 119 227 6590 := CriticalAugmented.zero_iff_spans.mp Trees.sw2
theorem span_113_117 : CriticalTensor.Spans 113 117 227 6596 := CriticalAugmented.zero_iff_spans.mp Trees.sw3
theorem span_115_115 : CriticalTensor.Spans 115 115 227 6598 := CriticalAugmented.zero_iff_spans.mp Trees.sw4

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (67,417,481,13955),
  (69,351,417,12095),
  (71,307,375,10884),
  (73,273,343,9950),
  (75,249,321,9323),
  (77,229,303,8802),
  (79,213,289,8399),
  (81,199,277,8045),
  (83,187,267,7746),
  (85,179,261,7593),
  (89,163,249,7239),
  (91,157,245,7129),
  (93,151,241,7007),
  (97,141,235,6824),
  (99,137,233,6767),
  (101,133,231,6702),
  (103,131,231,6732),
  (105,127,229,6653),
  (107,125,229,6673),
  (109,123,229,6689),
  (111,119,227,6590),
  (113,117,227,6596),
  (115,115,227,6598)]

theorem count : cases.length = 23 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_67_417,
      span_69_351,
      span_71_307,
      span_73_273,
      span_75_249,
      span_77_229,
      span_79_213,
      span_81_199,
      span_83_187,
      span_85_179,
      span_89_163,
      span_91_157,
      span_93_151,
      span_97_141,
      span_99_137,
      span_101_133,
      span_103_131,
      span_105_127,
      span_107_125,
      span_109_123,
      span_111_119,
      span_113_117,
      span_115_115,by simp⟩
  exact all _ mem

end Deficit29A

namespace Deficit29A

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12500000 in
theorem census : ∀ i : Fin 58,
    let x:=i.val
    67≤58+x → x%2=1 → 0<ParityFloor.cost 29 x 1 →
    let a:=58+x
    let b:=58+ParityFloor.width 29 x 1
    let c:=b+(a-3)
    (a,b,c,c*29+ParityFloor.cost 29 x 1) ∈ cases := by decide +kernel

end Deficit29A

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro a b ha ab c r level
  refine (ParityFloor.odd_cutoff_iff (by decide : 3≤29) (by decide)
    (by decide : 4≤67) (by decide)).mp ?_ a b ha ab level
  intro x _ hi cut odd u v w positive
  exact Deficit29A.spans _ _ _ _ (Deficit29A.census ⟨x,hi⟩ cut odd positive)
