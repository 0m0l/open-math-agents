import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3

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

/- # Height and price identities for the cyclic split

The height is at least six times the excess d−x minus one. In the
range d < 3x it is also less than fourteen times that excess minus two.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def cyclicHeight (d x y : ℕ) := 4*d+x+y-3-3*(2*d+x-2)

def CyclicCore (d x y : ℕ) : Prop :=
  let X := cyclicHeight d x y
  let p := d-x
  Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) (x*X+1) 0
    (3*(p*(2*d+x-2)+1))

private theorem cyclic_gap {x a b r : ℕ} (pos : 0 < r) (small : r < x)
    (gap : x*a=x*b+r) : False := by
  have less : b<a := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  have h := Nat.mul_le_mul_left x less
  rw [Nat.mul_succ] at h
  omega

theorem cyclic_bounds {d x y : ℕ} (hx : 3 ≤ x) (hd : x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let A := 2*d+x
    let L := 2*d+x-2
    let C := 4*d+x+y-3
    let p := d-x
    let X := cyclicHeight d x y
    2 ≤ p ∧ X+3*L=C ∧ x*C+d+x=A*L+2 ∧
    x*(X+2)+p=2*p*L+2 ∧ x*(X+2)+5*p=x*(6*p)+4*p*p+2 ∧
    6*p ≤ X+1 ∧ (d<3*x → X+2<14*p) := by
  intro A L C p X
  have first : p+x=d := Nat.sub_add_cancel hd
  have len : L+2=2*d+x := by dsimp [L];omega
  have side : C+3=4*d+x+y := by dsimp [C];omega
  have index : x*(y+5)+5*p=x*(4*x+8*p)+4*p*p+2 := by
    nlinarith only [area,first,congrArg (fun a : ℕ => a*a) first]
  have hp : 2 ≤ p := by
    by_contra! low
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · rw [e] at index
      exact cyclic_gap (x:=x) (a:=y+5) (b:=4*x) (r:=2) (by decide) (by omega)
        (by nlinarith only [index])
    · rw [e] at index
      exact cyclic_gap (x:=x) (a:=y+5) (b:=4*x+8) (r:=1) (by decide) (by omega)
        (by nlinarith only [index])
  have price : x*C+d+x=A*L+2 := by
    dsimp only [A]
    nlinarith only [area,congrArg (x*·) side,congrArg ((2*d+x)*·) len]
  have raw : x*(C+2)+5*p=x*(3*L+6*p)+4*p*p+2 := by
    nlinarith only [index,congrArg (x*·) side,congrArg (x*·) first,congrArg (x*·) len]
  have strict : 3*L+6*p<C+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    nlinarith only [raw,Nat.mul_le_mul_right p hp,hp]
  have cut : X+3*L=C := by
    change C-3*L+3*L=C
    omega
  have coeff : x*(X+2)+p=2*p*L+2 := by
    dsimp only [A] at price
    nlinarith only [price,first,congrArg (x*·) cut,congrArg (·*L) first]
  have bound : x*(X+2)+5*p=x*(6*p)+4*p*p+2 := by
    nlinarith only [raw,congrArg (x*·) cut]
  refine ⟨hp,cut,price,coeff,bound,by omega,?_⟩
  intro endpt
  apply Nat.lt_of_mul_lt_mul_left (a:=x)
  nlinarith only [bound,hp,Nat.mul_le_mul_right p (show p≤2*x by omega)]

end CriticalTensor.GapTransfers

/- # Coupling along the middle dimension

Put A = 2d+x and L = A−2. The short summand has width 2L−1, with
one surplus test. Reading the last coordinate first, its first two rows
use the diagonal mask. All further rows arrive in pairs or triples.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace CyclicRight

private theorem grow_middle {n b r a z s : ℕ} (count : n*(n-s)=r)
    (core : Aug n b n r a 0 z) (u v : ℕ) :
    Aug n (b+u+v) n r (a+s*u) 0 (z+s*v) := by
  have left (j : ℕ) : Aug n (b+j) n r (a+s*j) 0 z := by
    induction j with
    | zero => simpa using core
    | succ j ih =>
      have line : Aug n 1 n 0 s r 0 :=
        swap_first_second (matrix_leaf (by simpa using count.le))
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
      exact split_second (β:=0) (r₁:=r) (r₂:=0) (γ₁:=z) (γ₂:=0)
        ih (by rwa [Nat.zero_add])
  induction v with
  | zero => simpa using left u
  | succ v ih =>
    have line : Aug n 1 n 0 0 r s :=
      swap_first_second (matrix_leaf (by simpa [Nat.mul_comm] using count.le))
    rw [Nat.mul_succ s v,←Nat.add_assoc (b+u) v,←Nat.add_assoc z]
    exact split_second (β:=0) (r₁:=r) (r₂:=0) (α₁:=a+s*u) (α₂:=0)
      ih (by rwa [Nat.zero_add])

private theorem active_pair {a z b : ℕ} (count : a+z+2=b) :
    Aug 2 b 2 2 a 0 z := by
  have line : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have cube : Aug 2 2 2 2 0 0 0 := split_first (α:=0) (r₁:=1) (r₂:=1) line line
  simpa only [show 2+a+z=b by omega,Nat.one_mul,Nat.zero_add] using
    grow_middle (s:=1) (by decide) cube a z

private theorem empty_pair {a z : ℕ} :
    Aug 2 (3+a+z) 2 0 (3+2*a) 0 (3+2*z) :=
  grow_middle (s:=2) (by decide) (swap_last_two two_two_three) a z

private theorem active_triple {a z b : ℕ} (count : a+z+4=2*b) (room : 2 ≤ z) :
    Aug 3 b 3 3 a 0 z := by
  have triple : Aug 3 2 3 3 0 0 0 := by
    have point : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
    have pair : Aug 2 2 3 2 1 0 0 :=
      split_first (r₁:=1) (r₂:=1) (α:=1) point point
    exact split_first (r₁:=1) (r₂:=2) (α:=0) point pair
  by_cases even : a%2=0
  · have line : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
    have seed : Aug 3 3 3 3 0 0 2 :=
      split_first (r₁:=0) (r₂:=3) (α:=0) line (swap_first_second triple)
    have hit := grow_middle (s:=2) (by decide) seed (a/2) ((z-2)/2)
    rwa [show 3+a/2+(z-2)/2=b by omega,
      show 0+2*(a/2)=a by omega,show 2+2*((z-2)/2)=z by omega] at hit
  · have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
    have left : Aug 3 2 3 0 3 3 1 :=
      split_first (r₁:=0) (r₂:=0) (α:=3) line two_two_three
    have rev : Aug 3 2 3 0 1 3 3 :=
      swap_first_second (swap_last_two (swap_first_second left))
    have seed : Aug 3 4 3 3 1 0 3 :=
      split_second (β:=0) (r₁:=0) (r₂:=3) rev triple
    have hit := grow_middle (s:=2) (by decide) seed (a/2) ((z-3)/2)
    rwa [show 4+a/2+(z-3)/2=b by omega,
      show 1+2*(a/2)=a by omega,show 3+2*((z-3)/2)=z by omega] at hit

private def mark (i j k : ℕ) := Masked.secondMask k j i

private theorem first_column {d x : ℕ} (hd : 3 ≤ d) :
    Masked.Aug mark 2 (2*d+x) 1 0 (d+x-1) 0 (2*d-1) := by
  apply Masked.swap_last_two (s:=fun i k j => mark i j k)
  apply Masked.swap_first_second (s:=fun k i j => mark i j k)
  apply Masked.matrix_leaf
  let T := {z : Fin (2-0-0) × Fin (2*d+x-0-(d+x-1)) // mark z.1.val z.2.val 0 = false}
  have high (z : T) : 2 ≤ z.val.2.val := by
    have h := z.property
    by_contra! small
    simp [mark,Masked.secondMask,small,show z.val.1.val < 2 by omega] at h
  let f : T → Fin (2*d-1) := fun z =>
    ⟨if z.val.1.val=0 then z.val.2.val-2 else d-1+(z.val.2.val-2),by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq := congrArg Fin.val e
    have hi := high i
    have hj := high j
    dsimp [f] at eq
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> split_ifs at eq <;> omega
  exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le

private def diag (i j _ : ℕ) := decide (j<2) && j == i

private theorem active_marked {d x : ℕ} (hd : 3 ≤ d) (hx : 3 ≤ x) :
    Masked.Aug diag 2 (2*d+x) 2 2 (x-1) 0 (2*d-3) := by
  have start : Masked.Aug diag 2 2 2 0 0 2 0 := by
    apply Masked.split_second (b₁:=1) (b₂:=1) (r₁:=0) (r₂:=0)
      (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    · apply Masked.swap_first_second (s:=fun j i k => diag i j k)
      exact Masked.matrix_leaf (by decide +kernel)
    · apply Masked.swap_first_second (s:=fun j i k => diag i (1+j) k)
      exact Masked.matrix_leaf (by decide +kernel)
  have tail := active_pair (a:=x-1) (z:=2*d-3) (b:=2*d+x-2) (by omega)
  have full := Masked.split_second (s:=diag) (β:=0) (r₁:=0) (r₂:=2)
    (α₁:=0) (γ₁:=0) start (Masked.ordinary tail)
  simpa only [Nat.zero_add,show 2+(2*d+x-2)=2*d+x by omega] using full

private theorem empty_marked {d x : ℕ} (hd : 3 ≤ d) :
    Masked.Aug diag 2 (2*d+x) 2 0 (2*d+2*x-1) 0 (2*d-1) := by
  have start : Masked.Aug diag 2 2 2 0 0 0 2 := by
    apply Masked.split_third (c₁:=1) (c₂:=1) (r₁:=0) (r₂:=0)
      (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=0)
    · apply Masked.swap_last_two (s:=fun i k j => diag i j k)
      apply Masked.swap_first_second (s:=fun k i j => diag i j k)
      exact Masked.matrix_leaf (by decide +kernel)
    · apply Masked.swap_last_two (s:=fun i k j => diag i j (1+k))
      apply Masked.swap_first_second (s:=fun k i j => diag i j (1+k))
      exact Masked.matrix_leaf (by decide +kernel)
  have tail := empty_pair (a:=d+x-2) (z:=d-3)
  have full := Masked.split_second (s:=diag) (β:=0) (r₁:=0) (r₂:=0)
    (α₁:=0) (γ₁:=2) start (Masked.ordinary tail)
  rw [show 2+(3+(d+x-2)+(d-3))=2*d+x by omega,show 0+(3+2*(d+x-2))=2*d+2*x-1 by omega,
    show 2+(3+2*(d-3))=2*d-1 by omega] at full
  exact full

/-- Adjacent column blocks have a common sum of ordinary points and
last-axis fibers. This is preserved by the split rule. -/
private def Piece (s : Masked.Mask) (n b M w r a : ℕ) : Prop :=
  ∃ g, g+r=M ∧ Masked.Aug s n b w r a 0 g

private theorem append {s n b M w r a k t f}
    (one : Piece s n b M w r a)
    (next : Piece (fun i j z => s i j (w+z)) n b M k t f)
    (cap : r+t ≤ M) : Piece s n b M (w+k) (r+t) (a+f) := by
  obtain ⟨g,hg,left⟩ := one
  obtain ⟨e,he,right⟩ := next
  let z := M-(r+t)
  rw [show g=z+t by dsimp [z];omega] at left
  rw [show e=z+r by dsimp [z];omega] at right
  exact ⟨z,by dsimp [z];omega,Masked.split_third (γ:=z) (r₁:=r) (r₂:=t) left right⟩

private theorem chain {s n b M w r a k t f v}
    (one : Piece s n b M w r a) (start : v ≤ w)
    (next : ∀ u, v ≤ u → Piece (fun i j z => s i j (u+z)) n b M k t f)
    (j : ℕ) (cap : r+j*t ≤ M) :
    Piece s n b M (w+j*k) (r+j*t) (a+j*f) := by
  induction j with
  | zero => simpa using one
  | succ j ih =>
    rw [Nat.succ_mul j t] at cap
    rw [Nat.succ_mul j k,Nat.succ_mul j t,Nat.succ_mul j f,
      ←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact append (ih (by omega)) (next _ (by omega)) (by omega)

private theorem many {s : Masked.Mask} {n b M w r a : ℕ}
    (one : ∀ t : Masked.Mask, Piece t n b M w r a)
    {k : ℕ} (hk : 1 ≤ k) (cap : k*r ≤ M) : Piece s n b M (k*w) (k*r) (k*a) := by
  have step (b : ℕ) : b+(k-1)*b=k*b := by
    rw [Nat.add_comm,←Nat.succ_mul,show (k-1).succ=k by omega]
  have hit := chain (one s) (Nat.zero_le w) (fun _ _ => one _) (k-1)
    (by rw [step];exact cap)
  rw [step,step,step] at hit
  exact hit

private theorem flip {s : Masked.Mask} {n b M w r a R g : ℕ}
    (one : Piece (fun i j k => s k j i) n b M w r a)
    (cost : a+r=R) (fibers : g+r=M) :
    Piece s w b R n r g := by
  obtain ⟨z,eq,core⟩ := one
  rw [show z=g by omega] at core
  exact ⟨a,cost,Masked.swap_first_second (Masked.swap_last_two
    (Masked.swap_first_second core))⟩

private theorem marked {d x C : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2) :
    Piece Masked.secondMask (2*(2*d+x-2)-1) (2*d+x) (x*C-2)
      2 (2*x-2) (2*(d-x)+1) := by
  let W := 2*(2*d+x-2)-1
  let M := 2*d-1
  have start : Piece mark 2 (2*d+x) M 1 0 (d+x-1) :=
    ⟨M,rfl,first_column (by omega)⟩
  have shift (u : ℕ) (hu : 1 ≤ u) : (fun i j k => mark i j (u+k)) = diag := by
    funext i j k
    simp [mark,Masked.secondMask,diag,show u ≠ 0 by omega]
  have active := chain (t:=2) (k:=2) (f:=x-1) start (le_refl 1)
    (fun u hu => by rw [shift u hu];exact ⟨2*d-3,by dsimp [M];omega,
      active_marked (by omega) hx⟩) (x-1) (by dsimp [M];omega)
  have all := chain (t:=0) (k:=2) (f:=2*d+2*x-1) active (by omega : 1 ≤ _)
    (fun u hu => by rw [shift u hu];exact ⟨M,rfl,empty_marked (by omega)⟩)
    (2*d-2) (by dsimp [M];omega)
  rw [show 1+(x-1)*2+(2*d-2)*2=W by dsimp [W];omega,
    show 0+(x-1)*2+(2*d-2)*0=2*x-2 by omega] at all
  refine flip all ?_ (by dsimp [M];omega)
  have l : 2*d+x-2+2=2*d+x := by omega
  have exactCost := congrArg ((2*d+x)*·) l
  have shift1 : (x-1)*(x-1)+2*x=x*x+1 := by
    have h : x-1+1=x := by omega
    nlinarith only [h,congrArg (fun t : ℕ => t*t) h]
  have shift2 : (2*d-2)*(2*d+2*x-1)+6*d+4*x=4*d*d+4*d*x+2 := by
    have a : 2*d-2+2=2*d := by omega
    have b : 2*d+2*x-1+1=2*d+2*x := by omega
    nlinarith only [a,b,congrArg (·*(2*d+2*x-1)) a,congrArg (2*d*·) b]
  apply Nat.eq_sub_of_add_eq
  nlinarith only [area,exactCost,shift1,shift2,
    Nat.sub_add_cancel (by omega : 1≤d+x),Nat.sub_add_cancel (by omega : 2≤2*x)]

private theorem ordinary {d x C n a g : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2)
    (size : 2 ≤ n ∧ n ≤ 3)
    (alpha : a+n+(2*d+x-2)=(d+x)*n) (gamma : g+n=n*d)
    (one : Aug n (2*d+x) n n a 0 g) (s : Masked.Mask) :
    Piece s (2*(2*d+x-2)-1) (2*d+x) (x*C-2) n (n*x) (n*(d-x)) := by
  let W := 2*(2*d+x-2)-1
  have cap := Nat.mul_le_mul_left n (by omega : x ≤ d)
  have base (t : Masked.Mask) : Piece t n (2*d+x) (n*d) n n a :=
    ⟨g,gamma,Masked.ordinary one⟩
  have start := many (s:=fun i j k => s k j i) base (by omega : 1 ≤ x)
    (by rw [Nat.mul_comm x n];exact cap)
  have single : Aug n (2*d+x) 1 0 (d+x) 0 (n*d) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    rw [show 2*d+x-0-(d+x)=d by omega,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm]
  have hit := chain (k:=1) (t:=0) (f:=d+x) start (Nat.zero_le _)
    (fun _ _ => ⟨n*d,rfl,Masked.ordinary single⟩) (W-x*n) (by rw [Nat.mul_comm x n];omega)
  have fit : x*n ≤ W := by
    have bound := Nat.mul_le_mul_left x size.2
    dsimp [W]
    omega
  rw [Nat.mul_one,Nat.add_sub_of_le fit,Nat.mul_zero,Nat.add_zero,Nat.mul_comm x n] at hit
  refine flip hit ?_ ?_
  · have len : W+1=2*(2*d+x-2) := by dsimp [W];omega
    have rest : W-n*x+n*x=W := Nat.sub_add_cancel (by rw [Nat.mul_comm n x];exact fit)
    apply Nat.eq_sub_of_add_eq
    nlinarith only [area,congrArg (x*·) alpha,congrArg ((d+x)*·) rest,
      congrArg ((d+x)*·) len]
  · rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : x ≤ d)]

private theorem pairs {d x C : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2) (s : Masked.Mask) :
    Piece s (2*(2*d+x-2)-1) (2*d+x) (x*C-2) 2 (2*x) (2*(d-x)) :=
  ordinary (a:=x) (g:=2*d-2) hx hd area (by decide) (by omega)
    (by omega) (active_pair (by omega)) s

private theorem triples {d x C : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2) (s : Masked.Mask) :
    Piece s (2*(2*d+x-2)-1) (2*d+x) (x*C-2) 3 (3*x) (3*(d-x)) :=
  ordinary (a:=d+2*x-1) (g:=3*d-3) hx hd area (by decide) (by omega)
    (by omega) (active_triple (by omega) (by omega)) s

theorem construct {d x C : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2)
    {i j : ℕ} (eq : C=2+i*2+j*3) :
    Masked.Aug Masked.secondMask (2*(2*d+x-2)-1) (2*d+x) C
      (x*C-2) ((d-x)*C+1) 0 0 := by
  have samples : 2*x-2+i*(2*x)+j*(3*x)=x*C-2 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [congrArg (x*·) eq,Nat.sub_add_cancel (by omega : 2≤2*x)]
  have fibers : 2*(d-x)+1+i*(2*(d-x))+j*(3*(d-x))=(d-x)*C+1 := by
    rw [eq]
    ring
  have first := chain (marked hx hd area) (Nat.zero_le _) (fun _ _ => pairs hx hd area _)
    i (by omega)
  have second := chain first (Nat.zero_le _) (fun _ _ => triples hx hd area _)
    j samples.le
  rw [samples,fibers,←eq] at second
  obtain ⟨z,cost,done⟩ := second
  rwa [show z=0 by omega] at done

end CyclicRight

/-- A short coupled panel at the middle axis. Its odd width is one
less than twice the original transfer width, and it uses the sole
surplus test in the first column. -/
theorem cyclic_right {d x C : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (hc : 5 ≤ C) (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2) :
    Masked.Aug Masked.secondMask (2*(2*d+x-2)-1) (2*d+x) C
      (x*C-2) ((d-x)*C+1) 0 0 := by
  by_cases even : C%2=0
  · exact CyclicRight.construct (i:=(C-2)/2) (j:=0) hx hd area (by omega)
  · exact CyclicRight.construct (i:=(C-5)/2) (j:=1) hx hd area (by omega)

namespace CyclicRight

private def leading (_i j k : ℕ) := decide (j < 2) && j == k

private theorem wide_marked {d x : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d) :
    Piece leading (2*(2*d+x-2)) (2*d+x) ((2*d+x)*(2*d+x-2))
      2 (2*x-2) (2*(d-x)+1) := by
  let M := 2*d-1
  have start : Piece diag 2 (2*d+x) M 2 2 (x-1) :=
    ⟨2*d-3,by dsimp [M];omega,active_marked (by omega) hx⟩
  have active := chain (t:=2) (k:=2) (f:=x-1) start (Nat.zero_le 2)
    (fun _ _ => start) (x-2) (by dsimp [M];omega)
  have all := chain (t:=0) (k:=2) (f:=2*d+2*x-1) active (Nat.zero_le _)
    (fun _ _ => ⟨M,rfl,empty_marked (by omega)⟩) (2*d-1) (by dsimp [M];omega)
  rw [show 2+(x-2)*2+(2*d-1)*2=2*(2*d+x-2) by omega,
    show 2+(x-2)*2+(2*d-1)*0=2*x-2 by omega] at all
  refine flip all ?_ (by dsimp [M];omega)
  have a : x-1+1=x := by omega
  have b : 2*d-1+1=2*d := by omega
  have c : 2*d+2*x-1+1=2*d+2*x := by omega
  have shift1 : x-1+(x-2)*(x-1)+2*x=x*x+1 := by
    nlinarith only [a,congrArg (fun s : ℕ => s*s) a,
      congrArg (·*(x-1)) (show x-2+1=x-1 by omega)]
  have shift2 : (2*d-1)*(2*d+2*x-1)+4*d+2*x=4*d*d+4*d*x+1 := by
    nlinarith only [b,c,congrArg (·*(2*d+2*x-1)) b,congrArg (2*d*·) c]
  nlinarith only [shift1,shift2,Nat.sub_add_cancel (by omega : 2≤2*x),
    congrArg ((2*d+x)*·) (show 2*d+x-2+2=2*d+x by omega)]

private theorem widen {d x C n : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (hc : 5 ≤ C) (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2)
    (block : ∀ s : Masked.Mask,
      Piece s (2*(2*d+x-2)-1) (2*d+x) (x*C-2) n (n*x) (n*(d-x)))
    (s : Masked.Mask) :
    Piece s (2*(2*d+x-2)) (2*d+x) ((2*d+x)*(2*d+x-2)) n (n*x) (n*(d-x)) := by
  obtain ⟨a,cost,part⟩ := block s
  have last : Aug 1 (2*d+x) n 0 (n*(d-x)+n*x) 0 (d+x) := by
    apply matrix_leaf
    rw [show 2*d+x-0-(d+x)=d by omega,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm d n,
      ← Nat.mul_add,Nat.sub_add_cancel (by omega : x≤d)]
  have hit := Masked.split_first (s:=s) (α:=n*(d-x)) (r₁:=n*x) (r₂:=0)
    (β₁:=0) (β₂:=0) (γ₁:=a) (γ₂:=d+x) part (Masked.ordinary last)
  have pos : 2 ≤ x*C := by nlinarith only [hx,hc]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(2*d+x-2)),Nat.add_zero] at hit
  exact ⟨a+(d+x),by omega,hit⟩

theorem wide_construct {d x C X : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (hc : X ≤ C) (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2)
    {i j : ℕ} (eq : X=2+i*2+j*3) (big : 5 ≤ X)
    {g : ℕ} (count : g+(x*X-2)=(2*d+x)*(2*d+x-2)) :
    Masked.Aug (fun _ j k => j < 2 && j == k) (2*(2*d+x-2)) (2*d+x) X
      (x*X-2) ((d-x)*X+1) 0 g := by
  have samples : 2*x-2+i*(2*x)+j*(3*x)=x*X-2 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [congrArg (x*·) eq,Nat.sub_add_cancel (by omega : 2≤2*x)]
  have fibers : 2*(d-x)+1+i*(2*(d-x))+j*(3*(d-x))=(d-x)*X+1 := by
    rw [eq]
    ring
  have more := widen hx hd (big.trans hc) area (n:=2) (pairs hx hd area)
  have last := widen hx hd (big.trans hc) area (n:=3) (triples hx hd area)
  have first := chain (wide_marked hx hd) (Nat.zero_le _) (fun _ _ => more _) i (by omega)
  have second := chain first (Nat.zero_le _) (fun _ _ => last _) j (by omega)
  rw [samples,fibers,←eq] at second
  obtain ⟨z,cost,done⟩ := second
  rwa [show z=g by omega] at done

end CyclicRight

/-- After the first two columns, the cross in the second mask is gone.
The same construction then covers a full double-width diagonal panel. -/
theorem cyclic_wide {d x C X g : ℕ} (hx : 3 ≤ x) (hd : x+1 ≤ d)
    (hc : X ≤ C) (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2)
    (big : 5 ≤ X) (count : g+(x*X-2)=(2*d+x)*(2*d+x-2)) :
    Masked.Aug (fun _ j k => j < 2 && j == k) (2*(2*d+x-2)) (2*d+x) X
      (x*X-2) ((d-x)*X+1) 0 g := by
  by_cases even : X%2=0
  · exact CyclicRight.wide_construct (i:=(X-2)/2) (j:=0) hx hd hc area (by omega) big count
  · exact CyclicRight.wide_construct (i:=(X-5)/2) (j:=1) hx hd hc area (by omega) big count

end CriticalTensor.GapTransfers

/- # The complementary strips in the cyclic reduction

Two prescribed zeros in each layer lie in the first column. A
two-column start incorporates them. On an odd width add one ordinary
triple, then use ordinary pairs of the two adjacent multiplicities.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace Cyclic

def mark : Masked.Mask := fun _ j k => k == 0 && j < 2

def Strip (d x w r : ℕ) : Prop :=
  ∃ p g, p+2*r+2=(d+x)*w ∧ g+r=d*(2*d+x-2) ∧
    Masked.Aug mark (2*d+x-2) (2*d+x) w r p 0 g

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

private theorem marked_rows {n α β : ℕ} (hn : 1 ≤ n)
    (one : Masked.Aug mark 1 2 2 0 α β 0) :
    Masked.Aug mark n 2 2 0 α (n*β) 0 := by
  induction n,hn using Nat.le_induction with
  | base => simpa using one
  | succ n _ ih =>
    rw [Nat.succ_mul]
    exact Masked.split_first (α:=α) (r₁:=0) (r₂:=0) ih one

private theorem empty {A : ℕ} (large : 7 ≤ A) (odd : A%2=1) :
    Masked.Aug mark 2 A 2 0 (A-2) 0 A := by
  have head : Masked.Aug mark 2 2 2 0 2 0 0 :=
    marked_rows (by decide : 1≤2) (β:=0) (by apply Masked.matrix_leaf;decide +kernel)
  have core := empty_pair (b:=A-4) (by omega) (by omega)
  have unit : Aug 2 1 2 0 0 0 2 := swap_first_second (matrix_leaf (by decide))
  have pad := split_second (β:=0) (r₁:=0) (r₂:=0) unit unit
  have rest := split_second (β:=0) (r₁:=0) (r₂:=0) core pad
  have all := Masked.split_second (β:=0) (r₁:=0) (r₂:=0) head (Masked.ordinary rest)
  simpa only [Nat.zero_add,Nat.add_zero,show 2+(A-4+2)=A by omega,
    show 2+(A-4)=A-2 by omega,show A-4+4=A by omega] using all

private theorem empty_rows {A n : ℕ} (large : 7 ≤ A) (odd : A%2=1) (hn : 1≤n) :
    Masked.Aug mark (2*n) A 2 0 (A-2) 0 (n*A) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using empty large odd
  | succ n _ ih =>
    rw [Nat.mul_succ 2 n,Nat.succ_mul n A]
    exact Masked.split_first (α:=A-2) (r₁:=0) (r₂:=0) ih (empty large odd)

/-- The mask pays for two of the first-axis fibers on every row. -/
theorem start {d x : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : 3≤d) : Strip d x 2 x := by
  let A := 2*d+x
  have first : Masked.Aug mark x 2 2 0 0 x 0 := by
    simpa using marked_rows (n:=x) (α:=0) (β:=1) (by omega)
      (by apply Masked.matrix_leaf;decide +kernel)
  have core := pencil (n:=x) (b:=A-2) (by omega) (by dsimp only [A];omega)
  have big : 7≤A := by dsimp only [A];omega
  have head : Masked.Aug mark x A 2 x (2*d-2) 0 0 := by
    have left := Masked.split_second (s:=mark) (β:=0) (r₁:=0) (r₂:=x)
      (a:=x) (b₁:=2) (c:=2) (α₁:=0) (γ₁:=0) (by simpa using first) (Masked.ordinary core)
    simpa only [Nat.zero_add,show 2+(A-2)=A by omega,
      show A-2-x=2*d-2 by dsimp only [A];omega] using left
  have tail := empty_rows big (by dsimp only [A];omega) (by omega : 1≤d-1)
  have joined := Masked.split_first (s:=mark) (α:=2*d-2) (r₁:=x) (r₂:=0) head
    (by rwa [show 2*d-2+x=A-2 by dsimp only [A];omega] :
      Masked.Aug mark (2*(d-1)) A 2 0 (2*d-2+x) 0 ((d-1)*A))
  refine ⟨2*d-2,(d-1)*A,?_,?_,?_⟩
  · omega
  · have a := congrArg (·*(2*d+x)) (show d-1+1=d by omega)
    have b := congrArg (d*·) (show 2*d+x-2+2=2*d+x by omega)
    dsimp only [A]
    nlinarith only [a,b]
  · simpa only [Nat.zero_add,Nat.add_zero,A,show x+2*(d-1)=2*d+x-2 by omega] using joined

/-- Extend the perfect 2m by 2m+1 by 3 seed by pairs of middle positions. -/
private theorem triple_head {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Aug (2*m) (2*m+1+2*n) 3 (3*m) (3*n) 0 0 := by
  induction n with
  | zero =>
    obtain ⟨α,h,ready⟩ := Bands.base_three hm
    have zero : α=0 := by
      rw [show 2*m+(2*m+1)+3-2=4*m+2 by omega] at h
      nlinarith only [h]
    subst α
    simpa using swap_last_two (swap_first_second ready)
  | succ n ih =>
    have tile : Aug (2*m) 2 3 0 3 (3*m) 0 := by
      have step := Bands.repeat_first (n:=m) (a:=2) (b:=2) (c:=3) (r:=0)
        (α:=3) (β:=3) (γ:=0) hm (by simpa using two_two_three)
      simpa using step
    have more := split_second (β:=0) (r₁:=3*m) (r₂:=0) ih
      (by rw [Nat.zero_add];exact tile : Aug (2*m) 2 3 0 3 (0+3*m) 0)
    simpa only [Nat.mul_succ,←Nat.add_assoc,Nat.add_zero] using more

theorem triple {d x : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : 3≤d) :
    OddPanels.Strip d x 3 (3*((x+1)/2)) := by
  let m := (x+1)/2
  have mx : 2*m=x+1 := by dsimp only [m];omega
  have head := triple_head (by omega : 1 ≤ m) (d-1)
  rw [show 2*m+1+2*(d-1)=2*d+x by omega] at head
  have single : Aug 1 (2*d+x) 3 0 (3*(d-1)+3*m) 0 (d+m) := matrix_leaf (by omega)
  have tail : Aug (2*d-3) (2*d+x) 3 0 (3*(d-1)+3*m) 0 ((d+m)*(2*d-3)) := by
    have step := Bands.repeat_first (n:=2*d-3) (a:=1) (b:=2*d+x) (c:=3) (r:=0)
      (α:=3*(d-1)+3*m) (β:=0) (γ:=d+m) (by omega) (by simpa using single)
    simpa using step
  have full := split_first (α:=3*(d-1)) (r₁:=3*m) (r₂:=0) head tail
  refine ⟨3*(d-1),(d+m)*(2*d-3),?_,?_,?_⟩
  · change 3*(d-1)+2*(3*m)=(d+x)*3
    omega
  · change (d+m)*(2*d-3)+3*m=d*(2*d+x-2)
    have p := congrArg ((d+m)*·) (show 2*d-3+3=2*d by omega)
    have q := congrArg (d*·) (show 2*d+x-2+2=2*d+x by omega)
    nlinarith only [p,q,congrArg (d*·) mx]
  · simpa only [Nat.zero_add,Nat.add_zero,show 2*m+(2*d-3)=2*d+x-2 by omega] using full

private theorem append {d x w r n s : ℕ} (left : Strip d x w r)
    (right : OddPanels.Strip d x n s) (cap : r+s ≤ d*(2*d+x-2)) : Strip d x (w+n) (r+s) := by
  obtain ⟨α,γ,a,b,h⟩ := left
  obtain ⟨p,g,u,v,part⟩ := right
  let k := d*(2*d+x-2)-(r+s)
  refine ⟨α+p,k,?_,by dsimp [k];omega,?_⟩
  · rw [mul_add (d+x) w n]
    omega
  · rw [show γ=k+s by dsimp [k];omega] at h
    rw [show g=k+r by dsimp [k];omega] at part
    exact Masked.split_third (s:=mark) (γ:=k) (r₁:=r) (r₂:=s)
      (β₁:=0) (β₂:=0) h (Masked.ordinary part)

private theorem chain {d x w r n s : ℕ} (left : Strip d x w r)
    (right : OddPanels.Strip d x n s) (k : ℕ) (cap : r+s*k ≤ d*(2*d+x-2)) :
    Strip d x (w+n*k) (r+s*k) := by
  induction k with
  | zero => simpa using left
  | succ k ih =>
    rw [Nat.mul_succ s k] at cap
    rw [Nat.mul_succ n k,Nat.mul_succ s k,← Nat.add_assoc,← Nat.add_assoc]
    exact append (ih (by omega)) right (by omega)

private theorem finish {d x N s w r j : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : 3≤d)
    (base : Strip d x w r) (shape : N=w+2*j)
    (lo : r+x*j ≤ s) (hi : s ≤ r+x*j+j) (cap : s ≤ d*(2*d+x-2)) :
    Strip d x N s := by
  let k := s-(r+x*j)
  let i := j-k
  have split : i+k=j := by dsimp only [i,k];omega
  have fit : w+2*i+2*k=N := by omega
  have count : r+x*i+(x+1)*k=s := by
    have pay : k+(r+x*j)=s := Nat.sub_add_cancel lo
    nlinarith only [pay,congrArg (x*·) split]
  have h := chain base (OddPanels.plain hd hx odd) i (by omega)
  have result := chain h (OddPanels.extra hd hx odd) k (by omega)
  rwa [fit,count] at result

theorem size {d x N : ℕ} (hx : 3≤x) (hd : x+1≤d)
    (width : x*N+(d-x)=2*((d-x)*(2*d+x-2)+1)) :
    2≤d-x ∧ 6*(d-x)<N ∧ (d-x)*(2*d+x-2)+1 ≤ d*(2*d+x-2) := by
  let p := d-x
  let L := 2*d+x-2
  have level : p+x=d := Nat.sub_add_cancel (by omega)
  have tall : L+2=2*d+x := by dsimp only [L];omega
  change x*N+p=2*(p*L+1) at width
  have count : x*N+5*p=x*(6*p)+4*p*p+2 := by
    nlinarith only [width,congrArg (p*·) level,congrArg (p*·) tall]
  have many : 6*p<N := by
    apply Nat.lt_of_mul_lt_mul_left (show x*(6*p)<x*N from ?_)
    by_cases small : p=1
    · rw [small] at count ⊢
      omega
    have large := Nat.mul_le_mul_right p (show 2≤p by omega)
    nlinarith only [count,large]
  have two : 2≤p := by
    by_contra! bad
    rw [show p=1 by omega] at count
    have more := Nat.mul_le_mul_left x (show 7≤N by omega)
    nlinarith only [count,more,hx]
  have pos := Nat.mul_pos (show 0<x by omega) (show 0<L by omega)
  change 2≤p ∧ 6*p<N ∧ p*L+1≤d*L
  exact ⟨two,many,by nlinarith only [pos,congrArg (·*L) level]⟩

theorem assemble {d x N : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : x+1≤d)
    (width : x*N+(d-x)=2*((d-x)*(2*d+x-2)+1)) :
    Strip d x N ((d-x)*(2*d+x-2)+1) := by
  obtain ⟨two,many,cap⟩ := size hx hd width
  let s := (d-x)*(2*d+x-2)+1
  change x*N+(d-x)=2*s at width
  have first := start hx odd (by omega : 3≤d)
  rcases Nat.mod_two_eq_zero_or_one N with even|uneven
  · let j := (N-2)/2
    have shape : N=2+2*j := by dsimp only [j];omega
    have count : 2*s=2*x+2*(x*j)+(d-x) := by rw [←width,shape];ring
    change s≤_ at cap
    exact finish hx odd (by omega) first shape (by omega) (by omega) cap
  · let j := (N-5)/2
    have shape : N=5+2*j := by dsimp only [j];omega
    have count : 2*s=5*x+2*(x*j)+(d-x) := by rw [←width,shape];ring
    change s≤_ at cap
    have head := append first (triple hx odd (by omega : 3≤d)) (by omega)
    exact finish hx odd (by omega) head shape (by omega) (by omega) cap

end Cyclic

theorem cyclic_strip {d x N : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : x+1≤d)
    (width : x*N+(d-x)=2*((d-x)*(2*d+x-2)+1)) :
    let L := 2*d+x-2
    let s := (d-x)*L+1
    ∃ a g, a+2*s+2=(d+x)*N ∧ g+s=d*L ∧
      Masked.Aug (fun _ j k => k == 0 && j < 2) L (2*d+x) N s a 0 g :=
  Cyclic.assemble hx odd hd width

namespace Cyclic

/-- Interchange the two outer factors and assemble the three copies.
Beyond the first two columns, only the markings on row zero remain. -/
private theorem restore {X A L r s α p g : ℕ} (large : 2≤X)
    (core : Masked.Aug Masked.firstMask (X+2) A X r α 0 (3*s))
    (piece : Masked.Aug mark L A (X+2) s p 0 g) (cost : p=r+2*s) :
    Masked.Aug Masked.firstMask (X+2) A (X+3*L) (r+3*s) (α+3*g) 0 0 := by
  let line : Masked.Mask := fun i j _ => i == 0 && j < 2
  have tile : Masked.Aug line (X+2) A L s g 0 (r+s+s) := by
    rw [show r+s+s=p by omega]
    exact Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second piece))
  have pair := Masked.split_third (s:=line) (γ:=r+s) (r₁:=s) (r₂:=s) tile tile
  have three := Masked.split_third (s:=line) (γ:=r) (r₁:=s+s) (r₂:=s) pair
    (by rw [←Nat.add_assoc];exact tile :
      Masked.Aug (fun i j k => line i j (L+L+k)) (X+2) A L s g 0 (r+(s+s)))
  have mask : (fun i j k => Masked.firstMask i j (X+k)) = line := by
    funext i j k
    by_cases low : j<2
    · have l : (j == X+k) = false :=
        Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
      simp [Masked.firstMask,line,low,l]
      omega
    · simp [Masked.firstMask,line,low,show ¬X+k<2 by omega]
      omega
  rw [show L+L+L=3*L by omega,show s+s+s=3*s by omega,show g+g+g=3*g by omega] at three
  rw [← mask] at three
  exact Masked.split_third (s:=Masked.firstMask) (γ:=0) (r₁:=r) (r₂:=3*s)
    (by rw [Nat.zero_add];exact core)
    (by rw [Nat.zero_add];exact three)

end Cyclic

/-- Reattach the three stripped blocks to the reduced cyclic core. -/
theorem cyclic_left {d x C X : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : x+1≤d)
    (area : x*C+d+x=(2*d+x)*(2*d+x-2)+2) (eq : X+3*(2*d+x-2)=C)
    (core : Masked.Aug Masked.firstMask (X+2) (2*d+x) X ((d-x)*X-2)
      (x*X+1) 0 (3*((d-x)*(2*d+x-2)+1))) :
    Masked.Aug Masked.firstMask (X+2) (2*d+x) C ((d-x)*C+1) (x*C-2) 0 0 := by
  let L := 2*d+x-2
  let k := d-x
  let s := k*L+1
  have dx : k+x=d := Nat.sub_add_cancel (by omega)
  have level := congrArg (·*L) dx
  have cols := congrArg (x*·) eq
  change x*(X+3*L)=x*C at cols
  change x*C+d+x=(2*d+x)*L+2 at area
  have width : x*(X+2)+k=2*s := by
    dsimp only [s]
    nlinarith only [area,level,cols,dx]
  obtain ⟨two,many,_⟩ := Cyclic.size hx hd (N:=X+2) width
  have large : 2≤X := by omega
  have volume : 2≤k*X := by simpa using Nat.mul_le_mul (show 1≤k by dsimp only [k];omega) large
  obtain ⟨p,g,budget,back,piece⟩ := cyclic_strip hx odd hd (N:=X+2) width
  change p+2*s+2=(d+x)*(X+2) at budget
  change g+s=d*L at back
  have cost : p=k*X-2+2*s := by
    nlinarith only [budget,width,dx,congrArg (·*X) dx,Nat.sub_add_cancel volume]
  have joined := Cyclic.restore (s:=s) large core piece cost
  have points : k*X-2+3*s=k*C+1 := by
    have sizes := congrArg (k*·) eq
    change k*(X+3*L)=k*C at sizes
    dsimp only [s]
    nlinarith only [sizes,Nat.sub_add_cancel volume]
  have fibers : x*X+1+3*g=x*C-2 := by
    apply Nat.eq_sub_of_add_eq
    dsimp only [s] at back
    nlinarith only [level,cols,back]
  change Masked.Aug Masked.firstMask (X+2) (2*d+x) (X+3*L)
    (k*X-2+3*s) (x*X+1+3*g) 0 0 at joined
  rw [show X+3*L=C from eq,points,fibers] at joined
  exact joined

end CriticalTensor.GapTransfers

/- # Cyclic reduction to two outside dimensions differing by two

Couple along the middle axis. Its short summand uses the single
surplus test. The other summand has exact count and is reconstructed
from three equal strips and the supplied core.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem of_cyclic_core {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : x ≤ d) (area : x*y+5*d=4*d*d+2) (core : CyclicCore d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  intro a b c
  let C := 4*d+x+y-3
  let X := cyclicHeight d x y
  let L := 2*d+x-2
  let W := 2*L-1
  obtain ⟨hp,cut,price,_,_,low,_⟩ := cyclic_bounds hx hd area
  change X+3*L=C at cut
  change x*C+d+x=(2*d+x)*(2*d+x-2)+2 at price
  have large : 5 ≤ C := by dsimp only [C];omega
  have width : X+2+W=b := by dsimp only [C,W,L,b] at *;omega
  have length : C=c := by dsimp only [a,b,c,C];omega
  have one := cyclic_left hx odd (by omega) price cut core
  have two := cyclic_right hx (by omega) large price
  have sz : 0 < X+2 ∧ 0 < W ∧ 2 ≤ 2*d+x ∧ 2 ≤ C := by dsimp only [W,L];omega
  have all := Masked.coupled sz one two
  have enough : 2 ≤ x*C := by nlinarith only [hx,large]
  have cost : (d-x)*C+1+(x*C-2)+2=C*d+1 := by
    nlinarith only [congrArg (·*C) (Nat.sub_add_cancel hd),Nat.sub_add_cancel enough]
  rw [cost,width,length] at all
  exact zero_iff_spans.mp (swap_first_second all)

end CriticalTensor.GapTransfers

/- # Dimension identities after five exterior strips

Subtracting the shift from d reduces the area equation to the
three-strip range. The new height increases by exactly 4p−1, where
p is the excess over twice the shift.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def cyclicFiveHeight (d x y : ℕ) := 4*d+x+y-3-5*(2*d+x-2)

def CyclicFive (d x y : ℕ) : Prop :=
  let X := cyclicFiveHeight d x y
  let p := d-2*x
  Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) (2*x*X+1) 0
    (((2*d+x-2*p)*X+3*(d+x))/2)

theorem cyclic_five_bounds {d x y : ℕ} (hx : 3 ≤ x) (hd : 2*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let A := 2*d+x
    let L := 2*d+x-2
    let C := 4*d+x+y-3
    let p := d-2*x
    let X := cyclicFiveHeight d x y
    2 ≤ p ∧ X+5*L=C ∧ x*C+d+x=A*L+2 ∧
    x*X+d+x=2*p*L+2 ∧ x*(X+3)+5*p=x*(10*p)+4*p*p+2 ∧
    10*p ≤ X+2 ∧ (d<3*x → X+3<14*p) := by
  intro A L C p X
  let e := d-x
  let Y := y+4*x+5-8*d
  have size : e+x=d := Nat.sub_add_cancel (by omega)
  have fit : 8*d ≤ y+4*x+5 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    nlinarith only [area,size,congrArg (fun z : ℕ => z*z) size,congrArg (x*·) size,
      Nat.mul_le_mul_right e (by omega : 3 ≤ e)]
  have yid : Y+8*d=y+4*x+5 := Nat.sub_add_cancel fit
  have previous : x*Y+5*e=4*e*e+2 := by
    nlinarith only [area,size,congrArg (fun z : ℕ => z*z) size,congrArg (x*·) size,
      congrArg (x*·) yid]
  let Z := cyclicHeight e x Y
  obtain ⟨hp,old,_,_,formula,high,_⟩ := cyclic_bounds hx (show x ≤ e by omega) previous
  rw [show e-x=p by dsimp [p];omega] at hp formula high
  change Z+3*(2*e+x-2)=4*e+x+Y-3 at old
  change x*(Z+2)+5*p=x*(6*p)+4*p*p+2 at formula
  change 6*p ≤ Z+1 at high
  have price := (cyclic_bounds hx (by omega : x ≤ d) area).2.2.1
  change x*C+d+x=A*L+2 at price
  have cut : X+5*L=C := by
    change C-5*L+5*L=C
    dsimp only [L,C,p] at *
    omega
  have gap : X+1=Z+4*p := by
    dsimp only [L,C,p] at *
    omega
  have coeff : x*X+d+x=2*p*L+2 := by
    dsimp only [A] at price
    nlinarith only [price,congrArg (x*·) cut,congrArg (·*L) (Nat.sub_add_cancel hd),
      show p=d-2*x by rfl,show p*L=(d-2*x)*L by rfl]
  have bound : x*(X+3)+5*p=x*(10*p)+4*p*p+2 := by
    nlinarith only [formula,congrArg (x*·) gap]
  refine ⟨hp,cut,price,coeff,bound,by omega,?_⟩
  intro endpt
  apply Nat.lt_of_mul_lt_mul_left (a:=x)
  nlinarith only [bound,hp,Nat.mul_le_mul_right p (show p≤x by dsimp [p];omega)]

end CriticalTensor.GapTransfers

/- # Five-strip reduction for the second range of odd shifts

A second wide summand has no exceptional cross. Insert it on the first
axis, then insert two more copies of the existing exterior strip.
This recovers the three-strip core and the earlier cyclic reduction
finishes the construction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace CyclicFiveStep

/-- Reinsert the full double-width summand after the initial rows. -/
private theorem widen {d x X C p L : ℕ} (hx : 3 ≤ x)
    (hp : 2 ≤ p) (cut : X+5*L=C) (len : L=2*d+x-2)
    (price : x*C+d+x=(2*d+x)*L+2) (divide : p+2*x=d)
    (balance : x*X+d+x=2*p*L+2) (high : 5 ≤ X)
    (core : Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) (2*x*X+1) 0
      (((2*d+x-2*p)*X+3*(d+x))/2)) :
    Masked.Aug Masked.firstMask (X+2*L+2) (2*d+x) X ((d-x)*X-4) (x*X+3) 0
      (5*((d-x)*L+1)) := by
  let g := 5*x*L+d+x
  let s := (d-x)*L+1
  have enough : 2 ≤ x*X := by nlinarith only [hx,high]
  have paid : 2 ≤ p*X := by nlinarith only [hp,high]
  have count : g+(x*X-2)=(2*d+x)*L := by
    dsimp only [g]
    nlinarith only [balance,Nat.sub_add_cancel enough,congrArg (·*L) divide]
  have panel : Masked.Aug (fun _ j k => j < 2 && j == k) (2*L) (2*d+x) X
      (x*X-2) ((d-x)*X+1) 0 g := by
    rw [len] at price count ⊢
    exact cyclic_wide hx (by omega) (by omega : X ≤ C) price high count
  have mark : (fun i j k => Masked.firstMask (X+2+i) j k) =
      (fun (_ j k : ℕ) => j < 2 && j == k) := by
    funext i j k
    simp [Masked.firstMask]
  rw [← mark] at panel
  have points : p*X-2+(x*X-2)=(d-x)*X-4 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel enough,Nat.sub_add_cancel paid,
      congrArg (·*X) (show p+x=d-x by omega)]
  have price₁ : x*X+3+(x*X-2)=2*x*X+1 := by
    nlinarith only [Nat.sub_add_cancel enough]
  have price₂ : x*X+3+(p*X-2)=(d-x)*X+1 := by
    nlinarith only [Nat.sub_add_cancel paid,congrArg (·*X) (show p+x=d-x by omega)]
  have twice : (2*d+x-2*p)*X+3*(d+x)+2*g=10*s := by
    dsimp only [g,s]
    nlinarith only [congrArg (·*X) (show 2*d+x-2*p=5*x by omega),
      congrArg (·*L) (show p+x=d-x by omega),balance]
  have bill : ((2*d+x-2*p)*X+3*(d+x))/2+g=5*s := by omega
  rw [← price₁] at core
  rw [← price₂] at panel
  have full := Masked.split_first (s:=Masked.firstMask) (r₁:=p*X-2) (r₂:=x*X-2)
    (α:=x*X+3) core panel
  rw [show X+2+2*L=X+2*L+2 by omega,points,bill] at full
  exact full

/-- The first-mask restriction is constant along all columns past X. -/
private theorem append_two {X A L r s a g : ℕ} (high : 2 ≤ X)
    (core : Masked.Aug Masked.firstMask (X+2*L+2) A X r a 0 (5*s))
    (tile : Masked.Aug (fun _ j k => k == 0 && j < 2) L A (X+2*L+2) s
      (r+4*s) 0 g) :
    Masked.Aug Masked.firstMask (X+2*L+2) A (X+2*L) (r+2*s) (a+2*g) 0 (3*s) := by
  let line : Masked.Mask := fun i j _ => i == 0 && j < 2
  have step : Masked.Aug line (X+2*L+2) A L s g 0 (3*s+r+s) := by
    rw [show 3*s+r+s=r+4*s by omega]
    exact Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second tile))
  have pair := Masked.split_third (s:=line) (r₁:=s) (r₂:=s) (γ:=3*s+r) step step
  have mark : (fun i j k => Masked.firstMask i j (X+k))=line := by
    funext i j k
    simp [Masked.firstMask,line,show ¬X+k<2 by omega]
    omega
  rw [← mark] at pair
  rw [show 5*s=3*s+(s+s) by omega] at core
  have full := Masked.split_third (s:=Masked.firstMask) (r₁:=r) (r₂:=s+s) (γ:=3*s) core pair
  simpa only [two_mul] using full

end CyclicFiveStep

theorem cyclic_five_implies_core {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 2*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : CyclicFive d x y) :
    CyclicCore d x y := by
  let X := cyclicFiveHeight d x y
  let C := 4*d+x+y-3
  let L := 2*d+x-2
  let p := d-2*x
  let k := d-x
  let s := k*L+1
  obtain ⟨hp,cut,price,balance,_,low,_⟩ := cyclic_five_bounds hx hd area
  change 2 ≤ p at hp
  change X+5*L=C at cut
  change x*C+d+x=(2*d+x)*L+2 at price
  change x*X+d+x=2*p*L+2 at balance
  change 10*p ≤ X+2 at low
  have high : 5 ≤ X := by omega
  have divide : p+2*x=d := Nat.sub_add_cancel hd
  have rel : p+x=k := by dsimp [k];omega
  have grown := CyclicFiveStep.widen hx hp cut rfl price divide balance high core
  have width : x*(X+2*L+2)+k=2*s := by
    dsimp only [s]
    nlinarith only [balance,divide,rel,congrArg (·*L) rel]
  obtain ⟨a,g,budget,back,tile⟩ := cyclic_strip hx odd (by omega) width
  change a+2*s+2=(d+x)*(X+2*L+2) at budget
  change g+s=d*L at back
  have volume : 4 ≤ k*X := by nlinarith only [rel,high,hp]
  have cost : a=k*X-4+4*s := by
    dsimp only [s] at budget ⊢
    have dx : k+x=d := by omega
    nlinarith only [budget,width,dx,Nat.sub_add_cancel volume,congrArg (·*X) dx,
      congrArg (·*L) dx,congrArg (·*(X+2*L+2)) dx,
      show x*(X+2*L+2)+k=2*(k*L+1) from width]
  rw [cost] at tile
  have full := CyclicFiveStep.append_two (s:=s) (by omega) grown tile
  have points : k*X-4+2*s=k*(X+2*L)-2 := by
    dsimp only [s]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel volume]
  have front : x*X+3+2*g=x*(X+2*L)+1 := by
    dsimp only [s] at back
    nlinarith only [back,congrArg (·*L) (show k+x=d by omega)]
  have height : cyclicHeight d x y=X+2*L := by
    change C-3*L=X+2*L
    omega
  unfold CyclicCore
  dsimp only
  rw [height]
  rw [points,front] at full
  exact full

theorem of_cyclic_five {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 2*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : CyclicFive d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) :=
  of_cyclic_core hx odd (by omega) area (cyclic_five_implies_core hx odd hd area core)

end CriticalTensor.GapTransfers

/- # Empty middle strips for an (X+2) by B by X masked block

A pair of new middle positions uses 2p rows for the middle fibers.
The first two rows save two fibers through the mask. Each row after
the first 2p contributes one last-axis fiber. One middle position
alone can instead be handled as a single matrix.
-/

namespace CriticalTensor.GapTransfers.Middle29

open CriticalAugmented

/-- One new middle position leaves a p by X matrix. Its first row
has two masked cells, even if the offset is less than two. -/
theorem single {p X : ℕ} (hp : 1 ≤ p) (hx : 2 ≤ X) (fit : p ≤ X+2) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      (X+2) 1 X 0 0 (p*X-2) (X+2-p) := by
  apply Masked.swap_first_second (s:=fun i j k => Masked.firstMask j (u+i) k)
  apply Masked.matrix_leaf
  rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show X+2-(X+2-p)=p by omega]
  let free (q : Fin p × Fin X) := Masked.firstMask q.1.val (u+0) q.2.val = false
  let two : Fin 2 → {q // ¬free q} := fun k =>
    ⟨(⟨0,by omega⟩,⟨k.val,by omega⟩),by simp [free,Masked.firstMask]; omega⟩
  have inj : Function.Injective two := by
    intro i j h
    exact Fin.ext (congrArg (fun q : {q // ¬free q} => q.val.2.val) h)
  have count := Fintype.card_le_of_injective two inj
  rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin] at count
  change Fintype.card {q // free q} ≤ _
  omega

private theorem two : Aug 2 2 2 0 2 2 0 := by
  have col : Aug 2 2 1 0 2 0 0 :=
    swap_last_two (swap_first_second (matrix_leaf (by decide)))
  exact split_third (γ:=0) (r₁:=0) (r₂:=0) col (swap_first_second col)

private theorem balanced {X : ℕ} (hx : 2 ≤ X) : Aug 2 2 X 0 X X 0 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases a : X=2
    · subst X; exact two
    by_cases b : X=3
    · subst X; exact two_two_three
    have step := split_third (γ:=0) (r₁:=0) (r₂:=0) (ih (X-2) (by omega) (by omega)) two
    rwa [Nat.sub_add_cancel hx] at step

private theorem corner (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 2 2 4 0 4 2 0 := by
  have marked : Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 1 2 4 0 4 0 0 := by
    apply Masked.matrix_leaf
    rw [Fintype.card_subtype]
    let tail := Finset.univ.filter (fun q : Fin 2 × Fin 4 => 2 ≤ q.2.val)
    apply le_trans _ (show tail.card ≤ 4 by decide)
    apply Finset.card_le_card
    intro q h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! bad
    simp [Masked.firstMask] at h
    omega
  have other : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
  exact Masked.split_first (α:=4) (r₁:=0) (r₂:=0) marked (Masked.ordinary other)

/-- The first two rows carry X−2 middle fibers and each additional pair
carries X. No ordinary samples are used in this panel. -/
private theorem active {p X : ℕ} (hp : 1 ≤ p) (hx : 6 ≤ X) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      (2*p) 2 X 0 X (p*X-2) 0 := by
  induction p,hp using Nat.le_induction with
  | base =>
    have step := Masked.split_third (γ:=0) (r₁:=0) (r₂:=0) (corner u)
      (Masked.ordinary (balanced (by omega : 2 ≤ X-4)))
    simpa only [Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,
      show 4+(X-4)=X by omega,show 2+(X-4)=X-2 by omega] using step
  | succ p hp ih =>
    have step := Masked.split_first (α:=X) (r₁:=0) (r₂:=0) ih (Masked.ordinary (balanced (by omega : 2 ≤ X)))
    have size : 2 ≤ p*X := le_trans (by omega : 2≤X) (Nat.le_mul_of_pos_left X hp)
    rw [Nat.mul_succ 2 p,Nat.succ_mul p X,show p*X+X-2=p*X-2+X by omega]
    exact step

private theorem remaining {X n : ℕ} (hn : 1 ≤ n) : Aug n 2 X 0 X 0 n := by
  have row : Aug 1 2 X 0 X 0 1 := matrix_leaf (by simp)
  induction n,hn using Nat.le_induction with
  | base => exact row
  | succ n _ ih => exact split_first (α:=X) (r₁:=0) (r₂:=0) ih row

/-- Pair of new middle positions, at an arbitrary offset. -/
theorem pair {p X : ℕ} (hp : 1 ≤ p) (hx : 6 ≤ X) (fit : 2*p ≤ X+1) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      (X+2) 2 X 0 X (p*X-2) (X+2-2*p) := by
  have step := Masked.split_first (α:=X) (r₁:=0) (r₂:=0) (active hp hx u)
    (Masked.ordinary (remaining (X:=X) (by omega : 1 ≤ X+2-2*p)))
  simpa only [show 2*p+(X+2-2*p)=X+2 by omega,Nat.add_zero,Nat.zero_add] using step

/-- Repeat the two-position extension j times, then add k singleton
positions. Both steps preserve the full sample count and first mask. -/
theorem extend {X B p a g : ℕ} (hp : 2 ≤ p) (hx : 2*p+2 ≤ X)
    (core : Masked.Aug Masked.firstMask (X+2) B X (p*X-2) a 0 g) (j k : ℕ) :
    Masked.Aug Masked.firstMask (X+2) (B+2*j+k) X (p*X-2) (a+j*X)
      0 (g+j*(X+2-2*p)+k*(X+2-p)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    induction j with
    | zero => simpa using core
    | succ j ih =>
      have more := pair (by omega : 1 ≤ p) (by omega : 6 ≤ X) (by omega) (B+2*j)
      have step := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
        (b₂:=2) (α₂:=X) (γ₂:=X+2-2*p) ih (by rw [Nat.zero_add]; exact more)
      rw [Nat.mul_succ 2 j, Nat.succ_mul j X, Nat.succ_mul j (X+2-2*p)]
      simpa only [Nat.add_assoc,Nat.add_zero] using step
  | succ k ih =>
    have more := single (by omega : 1 ≤ p) (by omega : 2 ≤ X) (by omega) (B+2*j+k)
    have step := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
      (b₂:=1) (α₂:=0) (γ₂:=X+2-p) ih (by rw [Nat.zero_add];exact more)
    rw [Nat.succ_mul k (X+2-p)]
    simpa only [Nat.add_assoc,Nat.add_zero] using step

end CriticalTensor.GapTransfers.Middle29

/- # Two-row panels for a strip away from the initial columns

Permuting the first and last axes turns the prescribed zeros into a
single masked column in each of the first two middle positions. Reserve
these positions and use a square pencil for the tangent points. Pairs
of additional columns and a possible final column use ordinary fibers.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace Cyclic

private def mask (_ j k : ℕ) : Bool := j < 2 && k == 0

private theorem square_pencil {r : ℕ} (hr : 1 ≤ r) : Aug 2 r r r 0 0 0 := by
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

private theorem maskedPair : Masked.Aug mask 2 2 2 0 0 2 0 := by
  have row (i : ℕ) (hi : i < 2) :
      Masked.Aug (fun a j k => mask a (i+j) k) 2 1 2 0 0 2 0 := by
    apply Masked.swap_first_second (s:=fun j a k => mask a (i+j) k)
    apply Masked.matrix_leaf
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · decide
    · decide
  exact Masked.split_second (β:=2) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using row 0 (by decide)) (row 1 (by decide))

private theorem square {r : ℕ} (hr : 2 ≤ r) : Aug 2 2 r 0 r r 0 :=
  swap_last_two (swap_first_second (FourFive.balanced hr))

private theorem front {r : ℕ} (hr : 4 ≤ r) :
    Masked.Aug mask 2 (2+r) r r (r-2) 0 0 := by
  have left := Masked.split_third (γ:=0) (r₁:=0) (r₂:=0)
    maskedPair (Masked.ordinary (square (by omega : 2 ≤ r-2)))
  rw [show 2+(r-2)=r by omega,Nat.zero_add (r-2)] at left
  have cut := Masked.split_second (s:=mask) (β:=0) (r₁:=0) (r₂:=r)
    (a:=2) (b₁:=2) (c:=r) (α₁:=r-2) (γ₁:=0)
    (by rw [Nat.zero_add];exact left) (Masked.ordinary (square_pencil (by omega : 1 ≤ r)))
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

private theorem extendMiddle {b r a : ℕ} (core : Masked.Aug mask 2 b r r a 0 0)
    (n : ℕ) : Masked.Aug mask 2 (b+n) r r a 0 n := by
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
    (core : Masked.Aug mask 2 B r r a 0 v)
    (n : ℕ) : Masked.Aug mask 2 B (r+2*n) r (a+n*(B+t)) 0 v := by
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
    ∃ a, 2*a+B*r+4=(B+t)*C ∧ Masked.Aug mask 2 B C r a 0 (B-t-r) := by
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

end Cyclic

/-- A pair extending in the direction of the first axis. -/
theorem cyclic_panel {B N t r : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r)
    (room : t+r ≤ B) (size : r ≤ N) (even : t%2=0 ∨ r%2=0)
    (fit : (N-r)%2=0 ∨ B%2=t%2) :
    ∃ a, 2*a+B*r+4=(B+t)*N ∧
      Masked.Aug (fun _ j k => j < 2 && k == 0) 2 B N r a 0 (B-t-r) := by
  by_cases parity : (N-r)%2=0
  · exact Cyclic.panel ht hr room size parity even
  obtain ⟨a,cost,initial⟩ := Cyclic.panel (C:=N-1) ht hr room
    (by omega) (by omega) even
  let b := (B+t)/2
  have half : 2*b=B+t := by omega
  have last : Aug 2 B 1 0 b 0 (B-t-r+r) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    simp
    omega
  have cut := Masked.split_third (γ:=B-t-r) (r₁:=r) (r₂:=0) initial (Masked.ordinary last)
  rw [show N-1+1=N by omega] at cut
  refine ⟨a+b,?_,cut⟩
  have h := congrArg ((B+t)*·) (show N-1+1=N by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- Restore the initial axis order and allow any offset of at least two. -/
theorem cyclic_panel_swap {B N t r c : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r)
    (room : t+r ≤ B) (size : r ≤ N) (even : t%2=0 ∨ r%2=0)
    (fit : (N-r)%2=0 ∨ B%2=t%2) (hc : 2 ≤ c) :
    ∃ a, 2*a+B*r+4=(B+t)*N ∧
      Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 2 r (B-t-r) 0 a := by
  obtain ⟨a,cost,strip⟩ := cyclic_panel ht hr room size even fit
  refine ⟨a,cost,?_⟩
  have mask : (fun i j k => Masked.firstMask i j (c+k)) =
      (fun i j (_ : ℕ) => j < 2 && i == 0) := by
    funext i j k
    by_cases h : j < 2
    · have neq : (j == c+k) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp [Masked.firstMask,h,neq]
    · simp [Masked.firstMask,h,show ¬c+k<2 by omega]
  rw [mask]
  exact Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second strip))

/-- Explicit strip counts when the two offsets satisfy the area identity. -/
theorem cyclic_pair {B N t r p u m T G c : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r)
    (room : t+r ≤ B) (size : r ≤ N) (even : t%2=0 ∨ r%2=0)
    (fit : (N-r)%2=0 ∨ B%2=t%2) (hc : 2 ≤ c)
    (hu : u ≤ 2*p) (hrp : r = 2*p-u) (hb : B = 2*T+2*p+t+m)
    (relation : u*(B-2)+2 = m*N) (cost : G+p*(B-2)+3 = (B-T-p)*N) :
    Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 2 r (2*T+u+m) 0 (G-r) := by
  obtain ⟨a,price,strip⟩ := cyclic_panel_swap ht hr room size even fit hc
  have h₁ := congrArg (·*N) (show B+t+m=2*(B-T-p) by omega)
  have h₂ := congrArg (·*(B-2)) (show r+u=2*p by omega)
  have h₃ := congrArg (r*·) (show B-2+2=B by omega)
  have balance : a+r=G := by nlinarith only [h₁,h₂,h₃,relation,cost,price]
  rw [show G-r=a by omega,show 2*T+u+m=B-t-r by omega]
  exact strip

end CriticalTensor.GapTransfers

/- # Reassembling the cyclic core from a short masked head

Use n copies of a two-column piece, then j two-position pads and k
single middle positions. While the final columns are being added,
the sum G of the sample count and the last fiber count is fixed.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- The first h columns in the original axis order. -/
def CyclicHead (B X p T u m h : ℕ) : Prop :=
  let N := X+2
  let n := (X-h)/2
  let G := (B-T-p)*N-p*(B-2)-3
  let R := p*h-2+u*n
  Masked.Aug Masked.firstMask N B h R (h*T+1-(u+m)*n) 0 (G-R)

namespace CyclicReassembly

/-- Attach a repeated pair at successive offsets. -/
theorem attach {N B h R g G r v : ℕ} (hh : 2≤h)
    (head : Masked.Aug Masked.firstMask N B h R g 0 (G-R))
    (pair : ∀ c, 2≤c →
      Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 2 r v 0 (G-r))
    (n : ℕ) (capacity : R+n*r ≤ G) :
    Masked.Aug Masked.firstMask N B (h+2*n) (R+n*r) (g+n*v) 0 (G-(R+n*r)) := by
  induction n with
  | zero => simpa using head
  | succ n ih =>
    rw [Nat.succ_mul n r] at capacity
    have left := ih (by omega)
    have right := pair (h+2*n) (by omega)
    let γ := G-(R+n*r+r)
    rw [show G-(R+n*r)=γ+r by dsimp only [γ]; omega] at left
    rw [show G-r=γ+(R+n*r) by dsimp only [γ]; omega] at right
    have step := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
      (r₁:=R+n*r) (r₂:=r) left right
    rw [Nat.mul_succ 2 n,Nat.succ_mul n r,Nat.succ_mul n v]
    simpa only [γ,Nat.add_assoc,Nat.add_zero] using step

/-- The middle pads bring the last-axis count up to the full core price. -/
theorem charge {d x p X B T j k G : ℕ}
    (hp : 2≤p) (hx : 2*p+2≤X) (hd : d=x+p)
    (balance : x*(X+2)+p=2*p*(2*d+x-2)+2)
    (middle : B+2*j+k=2*d+x) (front : T+j=x)
    (wide : T+p≤B) (cost : G+p*(B-2)+3=(B-T-p)*(X+2))
    (paid : p*X-2≤G) :
    G-(p*X-2)+j*(X+2-2*p)+k*(X+2-p)=3*(p*(2*d+x-2)+1) := by
  have enough : 2 ≤ p*X := by have := Nat.mul_le_mul_right X hp; omega
  have total := congrArg (·*(X+2)) (show B-T-p+j+k=2*x+p by omega)
  have equal := congrArg (p*·) (show B-2+2*j+k=2*d+x-2 by omega)
  have pairs := congrArg (j*·) (show X+2-2*p+2*p=X+2 by omega)
  have singles := congrArg (k*·) (show X+2-p+p=X+2 by omega)
  nlinarith only [Nat.sub_add_cancel enough,Nat.sub_add_cancel paid,
    total,equal,pairs,singles,cost,balance]

end CyclicReassembly

/-- Reconstruct the cyclic core at explicitly specified dimensions. -/
theorem cyclic_reassemble {d x p X B T j k h n u m : ℕ}
    (hp : 2≤p) (hx : 2*p+2≤X) (hd : d=x+p)
    (balance : x*(X+2)+p=2*p*(2*d+x-2)+2)
    (middle : B+2*j+k=2*d+x) (front : T+j=x)
    (hh : 2≤h) (split : X=h+2*n)
    (ht : 4≤B-2*T-2*p-m) (hr : 4≤2*p-u)
    (even : (B-2*T-2*p-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+2-(2*p-u))%2=0 ∨ B%2=(B-2*T-2*p-m)%2)
    (relation : u*(B-2)+2=m*(X+2))
    (budget : (u+m)*n≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicHead B X p T u m h) :
    Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) (x*X+1) 0
      (3*(p*(2*d+x-2)+1)) := by
  let N := X+2
  let G := (B-T-p)*N-p*(B-2)-3
  let R := p*h-2+u*n
  let r := 2*p-u
  let t := B-2*T-2*p-m
  let g := h*T+1-(u+m)*n
  let v := 2*T+u+m
  have cost : G+p*(B-2)+3=(B-T-p)*N := by dsimp only [G,N]; omega
  have paid : p*X-2≤G := by dsimp only [G,N]; omega
  have pair (c : ℕ) (hc : 2≤c) :
      Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 2 r v 0 (G-r) := by
    exact cyclic_pair ht hr (by omega) (by dsimp only [N]; omega)
      even fit hc (by omega) rfl (by omega) relation cost
  have points : R+n*r=p*X-2 := by
    have room : 2≤p*h := by
      have := Nat.mul_le_mul hp hh
      omega
    have count := congrArg (n*·) (show r+u=2*p by dsimp [r]; omega)
    dsimp only [R]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel room,count,congrArg (p*·) split]
  have arms : g+n*v=T*X+1 := by
    dsimp only [g,v]
    nlinarith only [Nat.sub_add_cancel budget,congrArg (T*·) split]
  have old : Masked.Aug Masked.firstMask N B h R g 0 (G-R) := by
    unfold CyclicHead at head
    dsimp only at head
    rw [show (X-h)/2=n by omega] at head
    exact head
  have part := CyclicReassembly.attach hh old pair n (by rw [points]; exact paid)
  rw [←split,points,arms] at part
  have all := Middle29.extend hp hx part j k
  have last := CyclicReassembly.charge hp hx hd balance middle front (by omega) cost paid
  have first : T*X+1+j*X=x*X+1 := by nlinarith only [congrArg (·*X) front]
  rw [middle,first,last] at all
  exact all

/-- Specialize to the dimensions determined by the cyclic split. -/
theorem cyclic_core_of_head {d x y p X B T j k h n u m : ℕ}
    (hx : 3≤x) (hd : x≤d) (area : x*y+5*d=4*d*d+2)
    (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (middle : B+2*j+k=2*d+x) (front : T+j=x)
    (hh : 2≤h) (split : X=h+2*n)
    (ht : 4≤B-2*T-2*p-m) (hr : 4≤2*p-u)
    (even : (B-2*T-2*p-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+2-(2*p-u))%2=0 ∨ B%2=(B-2*T-2*p-m)%2)
    (relation : u*(B-2)+2=m*(X+2))
    (budget : (u+m)*n≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicHead B X p T u m h) :
    CyclicCore d x y := by
  subst p X
  obtain ⟨hp,_,_,balance,_,size,_⟩ := cyclic_bounds hx hd area
  exact cyclic_reassemble hp (by omega) (by omega) balance middle front hh split
    ht hr even fit relation budget capacity head

end CriticalTensor.GapTransfers

/- # Reassembly with an arbitrary residual point slope

Writing d=z*x+p changes the first-fiber slope from x to z*x=d-p.
The last-fiber count still follows from the same area balance. The
proof below applies without choosing z, then specializes to five
removed strips by taking p=d-2*x.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace CyclicReassembly

/-- The two middle operations give the exact last-axis price.
Doubling removes the division by two in its closed expression. -/
theorem general_charge {d x p X B T j k G : ℕ}
    (hp : 2≤p) (hx : 2*p+2≤X) (hd : p≤d)
    (balance : x*X+d+x=2*p*(2*d+x-2)+2)
    (middle : B+2*j+k=2*d+x) (front : T+j=d-p)
    (wide : T+p≤B) (cost : G+p*(B-2)+3=(B-T-p)*(X+2))
    (paid : p*X-2≤G) :
    G-(p*X-2)+j*(X+2-2*p)+k*(X+2-p)=((2*d+x-2*p)*X+3*(d+x))/2 := by
  have enough : 2 ≤ p*X := by have := Nat.mul_le_mul_right X hp; omega
  have total := congrArg (·*(X+2)) (show B-T-p+j+k=d+x by omega)
  have equal := congrArg (p*·) (show B-2+2*j+k=2*d+x-2 by omega)
  have pairs := congrArg (j*·) (show X+2-2*p+2*p=X+2 by omega)
  have singles := congrArg (k*·) (show X+2-p+p=X+2 by omega)
  have target := congrArg (·*X) (show 2*d+x-2*p+2*p=2*d+x by omega)
  have twice : 2*(G-(p*X-2)+j*(X+2-2*p)+k*(X+2-p)) =
      (2*d+x-2*p)*X+3*(d+x) := by
    nlinarith only [Nat.sub_add_cancel enough,Nat.sub_add_cancel paid,
      total,equal,pairs,singles,cost,balance,target]
  omega

end CyclicReassembly

/-- Reconstruct the cyclic core at explicitly specified dimensions. -/
theorem cyclic_reassemble_general {d x p X B T j k h n u m : ℕ}
    (hp : 2≤p) (hx : 2*p+2≤X) (hd : p≤d)
    (balance : x*X+d+x=2*p*(2*d+x-2)+2)
    (middle : B+2*j+k=2*d+x) (front : T+j=d-p)
    (hh : 2≤h) (split : X=h+2*n)
    (ht : 4≤B-2*T-2*p-m) (hr : 4≤2*p-u)
    (even : (B-2*T-2*p-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+2-(2*p-u))%2=0 ∨ B%2=(B-2*T-2*p-m)%2)
    (relation : u*(B-2)+2=m*(X+2))
    (budget : (u+m)*n≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicHead B X p T u m h) :
    Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) ((d-p)*X+1) 0
      (((2*d+x-2*p)*X+3*(d+x))/2) := by
  let N := X+2
  let G := (B-T-p)*N-p*(B-2)-3
  let R := p*h-2+u*n
  let r := 2*p-u
  let g := h*T+1-(u+m)*n
  let v := 2*T+u+m
  have cost : G+p*(B-2)+3=(B-T-p)*N := by dsimp only [G,N]; omega
  have paid : p*X-2≤G := by dsimp only [G,N]; omega
  have pair (c : ℕ) (hc : 2≤c) :
      Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 2 r v 0 (G-r) := by
    exact cyclic_pair ht hr (by omega) (by dsimp only [N]; omega)
      even fit hc (by omega) rfl (by omega) relation cost
  have points : R+n*r=p*X-2 := by
    have room : 2≤p*h := by
      have := Nat.mul_le_mul hp hh
      omega
    have count := congrArg (n*·) (show r+u=2*p by dsimp [r]; omega)
    dsimp only [R]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel room,count,congrArg (p*·) split]
  have arms : g+n*v=T*X+1 := by
    dsimp only [g,v]
    nlinarith only [Nat.sub_add_cancel budget,congrArg (T*·) split]
  have old : Masked.Aug Masked.firstMask N B h R g 0 (G-R) := by
    unfold CyclicHead at head
    dsimp only at head
    rw [show (X-h)/2=n by omega] at head
    exact head
  have part := CyclicReassembly.attach hh old pair n (by rw [points]; exact paid)
  rw [←split,points,arms] at part
  have all := Middle29.extend hp hx part j k
  have last := CyclicReassembly.general_charge hp hx hd balance middle front (by omega) cost paid
  have first : T*X+1+j*X=(d-p)*X+1 := by nlinarith only [congrArg (·*X) front]
  rw [middle,first,last] at all
  exact all

/-- Specialize to the dimensions determined by five removed strips. -/
theorem cyclic_core_of_five_head {d x y p X B T j k h n u m : ℕ}
    (hx : 3≤x) (hd : 2*x≤d) (area : x*y+5*d=4*d*d+2)
    (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (middle : B+2*j+k=2*d+x) (front : T+j=2*x)
    (hh : 2≤h) (split : X=h+2*n)
    (ht : 4≤B-2*T-2*p-m) (hr : 4≤2*p-u)
    (even : (B-2*T-2*p-m)%2=0 ∨ (2*p-u)%2=0)
    (fit : (X+2-(2*p-u))%2=0 ∨ B%2=(B-2*T-2*p-m)%2)
    (relation : u*(B-2)+2=m*(X+2))
    (budget : (u+m)*n≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicHead B X p T u m h) :
    CyclicFive d x y := by
  subst p X
  obtain ⟨hp,_,_,balance,_,size,_⟩ := cyclic_five_bounds hx hd area
  have same : d-(d-2*x)=2*x := by omega
  have all := cyclic_reassemble_general hp (by omega) (by omega) balance middle
    (front.trans same.symm) hh split ht hr even fit relation budget capacity head
  rw [same] at all
  exact all

end CriticalTensor.GapTransfers

/- # Growth after interchanging the first and last axes

The repeated middle and last strips use the counts of VariableGrowth.
Here the two marked diagonal entries are present on every last-axis
slice. Only slice zero has the additional face. Thus moving in the
last direction removes the face alone. Moving in the middle direction
removes the diagonal, while the face still includes its first two rows.
-/

namespace CriticalTensor.GapTransfers.SwapGrowth

open CriticalAugmented

abbrev M := Masked.Aug (fun i j k => Masked.firstMask k j i)
abbrev J := Masked.Aug (fun i j k => Masked.firstMask k (2+j) i)
abbrev L := Masked.Aug (fun i j k => Masked.firstMask (2+k) j i)
abbrev I := Masked.Aug (fun i j k => Masked.firstMask (2+k) (2+j) i)

/-- Return the enlarged block to its original orientation. -/
theorem unswap {h B N r α g : ℕ} (p : M h B N r α 0 g) :
    Masked.Aug Masked.firstMask N B h r g 0 α :=
  Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))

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

/-- A positive last-axis offset leaves precisely the two diagonals. -/
theorem last_mask {u : ℕ} (hu : 0 < u) (i j k : ℕ) :
    Masked.firstMask (u+k) j i = (j < 2 && j == i) := by
  have off : (u+k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [Masked.firstMask, off]

private theorem shift_last {u : ℕ} (hu : 2 ≤ u) :
    (fun i j k => Masked.firstMask (u+k) j i) =
      (fun i j k => Masked.firstMask (2+k) j i) := by
  funext i j k
  rw [last_mask (by omega : 0 < u),last_mask (by decide : 0 < 2)]

private theorem columns {h b c r A g w R a G : ℕ} (hc : 2 ≤ c)
    (head : M h b c r A 0 g)
    (strip : L h b w R a 0 G)
    (balance : g+r=G+R) (m : ℕ) (fit : m*R ≤ g) :
    M h b (c+m*w) (r+m*R) (A+m*a) 0 (g-m*R) := by
  induction m with
  | zero => simpa using head
  | succ m ih =>
    have step : (m+1)*R=m*R+R := Nat.succ_mul m R
    let q := g-(m+1)*R
    have left := ih (by omega)
    rw [show g-m*R=q+R by dsimp only [q];omega] at left
    have right : Masked.Aug (fun i j k => Masked.firstMask (c+m*w+k) j i)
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
    (head : Masked.Aug (fun i j k => Masked.firstMask (v k) j i) h b c r A 0 g)
    (side : Masked.Aug (fun i j k => Masked.firstMask (v k) (2+j) i) h K c 0 f r z)
    (special : Masked.Aug (fun i j k => Masked.firstMask (v k) (2+j) i)
      h K c 0 (f+c) r (z-h))
    (n q : ℕ) (hq : q ≤ n) :
    Masked.Aug (fun i j k => Masked.firstMask (v k) j i)
      h (b+n*K) c r (A+n*f+q*c) 0 (g+n*z-q*h) := by
  have shift (u : ℕ) (hu : 2 ≤ u) :
      (fun i j k => Masked.firstMask (v k) (u+j) i) =
      (fun i j k => Masked.firstMask (v k) (2+j) i) := by
    funext i j k
    exact shift_middle hu (v k) j i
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

end CriticalTensor.GapTransfers.SwapGrowth

/- # Independent weights for the two kinds of strips

Each special middle strip trades D groups of last-axis fibers for
first-axis fibers. Each special column strip trades e groups in the
other direction. Their intersection records both adjustments. The
two natural subtractions are justified by the respective budgets.
-/

namespace CriticalTensor.GapTransfers.SwapGrowth

open CriticalAugmented

namespace Weighted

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
    (fun i j k => Masked.firstMask (u+k) j i) =
      (fun i j k => Masked.firstMask (2+k) j i) := by
  funext i j k
  rw [last_mask (by omega : 0 < u),last_mask (by decide : 0 < 2)]

private theorem columns {h b c r A g w R a G : ℕ} (hc : 2 ≤ c)
    (head : M h b c r A 0 g)
    (strip : L h b w R a 0 G)
    (balance : g+r=G+R) (m : ℕ) (fit : m*R ≤ g) :
    M h b (c+m*w) (r+m*R) (A+m*a) 0 (g-m*R) := by
  induction m with
  | zero => simpa using head
  | succ m ih =>
    have step : (m+1)*R=m*R+R := Nat.succ_mul m R
    let q := g-(m+1)*R
    have left := ih (by omega)
    rw [show g-m*R=q+R by dsimp only [q];omega] at left
    have right : Masked.Aug (fun i j k => Masked.firstMask (c+m*w+k) j i)
        h b w R a 0 (q+(r+m*R)) := by
      rw [shift_last (by omega : 2 ≤ c+m*w),show q+(r+m*R)=G by dsimp only [q];omega]
      exact strip
    have link := Masked.split_third (γ:=q) (r₁:=r+m*R) (r₂:=R) left right
    rw [Nat.succ_mul m w,Nat.succ_mul m R,Nat.succ_mul m a]
    simpa only [q,step,Nat.add_assoc,Nat.add_zero] using link

private theorem parts {n q : ℕ} (hq : q ≤ n) (x : ℕ) :
    (n-q)*x+q*x=n*x := by
  rw [←Nat.add_mul,Nat.sub_add_cancel hq]

private theorem mixed_middle {v : ℕ → ℕ} {h b c r A g K f z D : ℕ}
    (hb : 2 ≤ b) (hz : D*h ≤ z)
    (head : Masked.Aug (fun i j k => Masked.firstMask (v k) j i) h b c r A 0 g)
    (side : Masked.Aug (fun i j k => Masked.firstMask (v k) (2+j) i) h K c 0 f r z)
    (special : Masked.Aug (fun i j k => Masked.firstMask (v k) (2+j) i)
      h K c 0 (f+D*c) r (z-D*h))
    (n q : ℕ) (hq : q ≤ n) :
    Masked.Aug (fun i j k => Masked.firstMask (v k) j i)
      h (b+n*K) c r (A+n*f+q*D*c) 0 (g+n*z-q*D*h) := by
  have shift (u : ℕ) (hu : 2 ≤ u) :
      (fun i j k => Masked.firstMask (v k) (u+j) i) =
      (fun i j k => Masked.firstMask (v k) (2+j) i) := by
    funext i j k
    exact shift_middle hu (v k) j i
  have one := middle (K:=K) (f:=f) (z:=z) hb head (fun u hu => by
    rw [shift u hu];exact side) (n-q)
  have two := middle (K:=K) (f:=f+D*c) (z:=z-D*h) (by omega) one (fun u hu => by
    rw [shift u hu];exact special) q
  have remain : g+(n-q)*z+q*(z-D*h)=g+n*z-q*D*h := by
    have := parts hq z
    have extra : q*(z-D*h)+q*(D*h)=q*z := by rw [←Nat.mul_add,Nat.sub_add_cancel hz]
    rw [Nat.mul_assoc q D h]
    omega
  rw [Nat.add_assoc b,parts hq K,remain,Nat.mul_add q f,← Nat.mul_assoc q D c] at two
  have share := parts hq f
  rwa [show A+(n-q)*f+(q*f+q*D*c)=A+n*f+q*D*c by omega] at two

private theorem mixed_columns {h b c r A g w R a F G H δ : ℕ}
    (hc : 2 ≤ c) (paid : F ≤ a) (head : M h b c r A 0 g)
    (strip : L h b w R a 0 G) (special : L h b w (R+δ) (a-F) 0 H)
    (bal : g+r=G+R) (bal' : g+r=H+(R+δ)) (m l : ℕ)
    (hl : l ≤ m) (fit : m*R+l*δ ≤ g) :
    M h b (c+m*w) (r+m*R+l*δ) (A+m*a-l*F) 0 (g-m*R-l*δ) := by
  have spent : (m-l)*R+l*(R+δ)=m*R+l*δ := by
    rw [Nat.mul_add,←Nat.add_assoc,parts hl R]
  have one := columns hc head strip bal (m-l) (by omega)
  have two := columns (by omega) one special (by omega) l (by omega)
  have charge : A+(m-l)*a+l*(a-F)=A+m*a-l*F := by
    have := parts hl a
    have extra : l*(a-F)+l*F=l*a := by rw [←Nat.mul_add,Nat.sub_add_cancel paid]
    omega
  rw [Nat.add_assoc c,parts hl w,Nat.add_assoc r,spent,←Nat.add_assoc r,charge,
    show g-(m-l)*R-l*(R+δ)=g-m*R-l*δ by omega] at two
  exact two

end Weighted

/-- Grow n middle strips, q special, and v column strips, l special.
The counts D and e are independent and may be zero. -/
theorem grow_weighted {h b c r A g K f z w R a f' D e : ℕ}
    (hb : 2 ≤ b) (hc : 2 ≤ c) (room : R+e*h ≤ g+r) (hz : D*h ≤ z)
    (fee : e*(h+b-2) ≤ a) (tileFee : K*e ≤ f')
    (head : M h b c r A 0 g)
    (side : J h K c 0 f r z) (specialSide : J h K c 0 (f+D*c) r (z-D*h))
    (strip : L h b w R a 0 (g+r-R))
    (specialStrip : L h b w (R+e*h) (a-e*(h+b-2)) 0 (g+r-(R+e*h)))
    (tile : I h K w 0 f' R z) (tileSide : I h K w 0 (f'+D*w) R (z-D*h))
    (tileStrip : I h K w 0 (f'-K*e) (R+e*h) z)
    (tileBoth : I h K w 0 (f'-K*e+D*w) (R+e*h) (z-D*h))
    (n q v l : ℕ) (hq : q ≤ n) (hl : l ≤ v) (fit : q*D*h+v*R+l*(e*h) ≤ g+n*z) :
    M h (b+n*K) (c+v*w) (r+v*R+l*(e*h))
      (A+n*f+v*(a+n*f')+q*D*(c+v*w)-l*e*(h+(b+n*K)-2)) 0
      (g+n*z-q*D*h-v*R-l*(e*h)) := by
  have full := Weighted.mixed_middle (v:=id) hb hz head side specialSide n q hq
  have normal := Weighted.mixed_middle (v:=fun k => 2+k) hb hz strip tile tileSide n q hq
  have extra := Weighted.mixed_middle (v:=fun k => 2+k) hb hz specialStrip tileStrip tileBoth n q hq
  let F := e*(h+(b+n*K)-2)
  have cost : F=e*(h+b-2)+n*(K*e) := by
    dsimp only [F]
    rw [show h+(b+n*K)-2=h+b-2+n*K by omega]
    ring
  have credit := Nat.mul_le_mul_left n tileFee
  have paid : F ≤ a+n*f'+q*D*w := by omega
  have changed : a-e*(h+b-2)+n*(f'-K*e)+q*D*w=a+n*f'+q*D*w-F := by
    rw [Nat.mul_sub n f' (K*e)]
    omega
  rw [changed] at extra
  have funds : q*D*h≤n*z := by rw [Nat.mul_assoc];exact Nat.mul_le_mul hq hz
  have result := Weighted.mixed_columns (δ:=e*h) hc paid full normal extra (by omega)
    (by omega) v l hl (by omega)
  have total : A+n*f+q*D*c+v*(a+n*f'+q*D*w)=A+n*f+v*(a+n*f')+q*D*(c+v*w) := by ring
  rw [total,show l*F=l*e*(h+(b+n*K)-2) by dsimp only [F];ring] at result
  exact result

end CriticalTensor.GapTransfers.SwapGrowth

/- # The two cyclic ranges for an odd shifted side -/

namespace CriticalTensor.GapTransfers

def CyclicRegion (d x : ℕ) : Prop :=
  x%2=1 ∧ ((5≤d-x ∧ 2*(d-x)≤x) ∨ (5≤d-2*x ∧ 2*(d-2*x)≤x))

end CriticalTensor.GapTransfers

/- # Four local counts for cyclic cores with a wide shifted side

Write p=d−x, X for the reduced width and N=X+2. When 2p≤x,
the middle dimension can be N or N+1. The positive part of half the
excess over the available middle positions fixes q. This leaves the
initial block with height eight for even X and five for odd X.
-/

namespace CriticalTensor.GapTransfers

/-- Sufficient parameters for the even-width initial block. -/
def CyclicFullEven : Prop :=
  ∀ p X q T : ℕ, 5 ≤ p → p%2=0 → X%2=0 → 6*p ≤ X+1 → X+4 ≤ 8*p →
    2*T+2*p+7+2*q=X+3 →
    (q=0 ∨ 8*q+29 ≤ X) → 4*((X-8)/2) ≤ 8*T+1 →
    CyclicHead (X+3) X p T 2 2 8

/-- Sufficient parameters for the odd-width initial block. -/
def CyclicFullOdd : Prop :=
  ∀ p X q T : ℕ, 5 ≤ p → p%2=1 → X%2=1 → 6*p ≤ X+1 → X+4 ≤ 8*p →
    2*T+2*p+5+2*q=X+2 →
    (q=0 ∨ 8*q+29 ≤ X) → 2*((X-5)/2) ≤ 5*T+1 →
    CyclicHead (X+2) X p T 1 1 5

/-- The unit-surplus equation bounds the width and fixes its parity. -/
theorem cyclic_full_bounds {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y) :
    6*p ≤ X+1 ∧ X+4 ≤ 8*p ∧ p%2=X%2 := by
  obtain ⟨_,_,_,balance,identity,low,_⟩ :=
    cyclic_bounds (by omega : 3 ≤ x) (by omega : x ≤ d) area
  rw [← hpX,← hxX] at balance identity low
  have bound : X+4 ≤ 8*p := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    have one := Nat.mul_le_mul_right (2*p-2) wide
    have restore : 2*p-2+2=2*p := by omega
    nlinarith only [identity,one,congrArg (x*·) restore,congrArg ((2*p)*·) restore,hp]
  have parity := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2, Nat.add_mod, Nat.mul_mod x,odd,Nat.one_mul] at parity
  exact ⟨low,bound,by omega⟩

private theorem cyclic_capacity {B X T p : ℕ}
    (hp : 5 ≤ p) (small : B ≤ X+3) (large : 3*p+T ≤ B) :
    p*X-2+p*(B-2)+3 ≤ (B-T-p)*(X+2) := by
  have left := Nat.mul_le_mul_left p (show B-2 ≤ X+1 by omega)
  have right := Nat.mul_le_mul_right (X+2) (show 2*p ≤ B-T-p by omega)
  rw [Nat.mul_add p X 1,Nat.mul_one] at left
  rw [Nat.mul_add (2*p) X 2,Nat.mul_assoc 2 p X] at right
  omega

/-- Build the even-width cyclic core from the initial block alone. -/
theorem cyclic_even_core {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=0) (head : CyclicFullEven) : CyclicCore d x y := by
  obtain ⟨lo,hi,eq⟩ := cyclic_full_bounds odd hp wide area hpX hxX
  let q := (X-2*d-4)/2
  let T := (X-2*p-4-2*q)/2
  have price : 2*T+2*p+7+2*q=X+3 := by dsimp [T,q]; omega
  have limit : q=0 ∨ (8*q+29 ≤ X ∧ 2*q+6*p+6 ≤ X) := by dsimp [q]; omega
  have budget : 4*((X-8)/2) ≤ 8*T+1 := by omega
  have start := head p X q T hp (by omega) parity lo hi price (by omega) budget
  have front : T+(x-T)=x := by dsimp [T,q]; omega
  have middle : X+3+2*(x-T)+(x-7-2*q)=2*d+x := by omega
  exact cyclic_core_of_head (by omega) (by omega) area hpX hxX middle front
    (by decide : 2 ≤ 8) (by omega : X=8+2*((X-8)/2))
    (by omega : 4 ≤ X+3-2*T-2*p-2) (by omega : 4 ≤ 2*p-2)
    (by omega) (by omega) (by omega) budget
    (cyclic_capacity hp (by omega) (by omega)) start

/-- Build the odd-width cyclic core from the initial block alone. -/
theorem cyclic_odd_core {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=1) (head : CyclicFullOdd) : CyclicCore d x y := by
  obtain ⟨lo,hi,eq⟩ := cyclic_full_bounds odd hp wide area hpX hxX
  let q := (X-2*d-3)/2
  let T := (X-2*p-3-2*q)/2
  have price : 2*T+2*p+5+2*q=X+2 := by dsimp [T,q]; omega
  have limit : q=0 ∨ (8*q+29 ≤ X ∧ 2*q+6*p+5 ≤ X) := by dsimp [q]; omega
  have budget : 2*((X-5)/2) ≤ 5*T+1 := by omega
  have start := head p X q T hp (by omega) parity lo hi price (by omega) budget
  have front : T+(x-T)=x := by dsimp [T,q]; omega
  have middle : X+2+2*(x-T)+(x-5-2*q)=2*d+x := by omega
  exact cyclic_core_of_head (by omega) (by omega) area hpX hxX middle front
    (by decide : 2 ≤ 5) (by omega : X=5+2*((X-5)/2))
    (by omega : 4 ≤ X+2-2*T-2*p-1) (by omega : 4 ≤ 2*p-1)
    (by omega) (by omega) (by omega) budget
    (cyclic_capacity hp (by omega) (by omega)) start

/-- Together the two parity cases cover the full middle-width regime. -/
theorem cyclic_full_core {d x y : ℕ} (odd : x%2=1)
    (hp : 5 ≤ d-x) (wide : 2*(d-x) ≤ x) (area : x*y+5*d=4*d*d+2)
    (evenHead : CyclicFullEven) (oddHead : CyclicFullOdd) : CyclicCore d x y := by
  rcases Nat.mod_two_eq_zero_or_one (cyclicHeight d x y) with h|h
  · exact cyclic_even_core odd hp wide area rfl rfl h evenHead
  · exact cyclic_odd_core odd hp wide area rfl rfl h oddHead

end CriticalTensor.GapTransfers

/- # Initial blocks for the five-strip cyclic construction

Now p=d−2x, so the reduced width X has parity opposite to p. The
available first-axis padding is 2x. The two local counts for the
middle strips and both terminal heights stay the same.
-/

namespace CriticalTensor.GapTransfers

/-- Sufficient parameters for the even-width initial block. -/
def CyclicFiveEven : Prop :=
  ∀ p X q T : ℕ, 5 ≤ p → p%2=1 → X%2=0 → 10*p ≤ X+2 → X+6 ≤ 12*p →
    2*T+2*p+7+2*q=X+3 →
    (q=0 ∨ 8*q+29 ≤ X) → 4*((X-8)/2) ≤ 8*T+1 →
    CyclicHead (X+3) X p T 2 2 8

/-- Sufficient parameters for the odd-width initial block. -/
def CyclicFiveOdd : Prop :=
  ∀ p X q T : ℕ, 6 ≤ p → p%2=0 → X%2=1 → 10*p ≤ X+2 → X+6 ≤ 12*p →
    2*T+2*p+5+2*q=X+2 →
    (q=0 ∨ 8*q+29 ≤ X) → 2*((X-5)/2) ≤ 5*T+1 →
    CyclicHead (X+2) X p T 1 1 5

/-- The unit-surplus equation bounds the width and fixes its parity. -/
theorem cyclic_five_full_bounds {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y) :
    10*p ≤ X+2 ∧ X+6 ≤ 12*p ∧ p%2+X%2=1 := by
  obtain ⟨_,_,_,balance,identity,low,_⟩ :=
    cyclic_five_bounds (by omega : 3 ≤ x) (by omega : 2*x ≤ d) area
  rw [← hpX,← hxX] at balance identity low
  have bound : X+6 ≤ 12*p := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    have one := Nat.mul_le_mul_right (2*p-3) (by omega : 2*p+1 ≤ x)
    have restore : 2*p-3+3=2*p := by omega
    nlinarith only [identity,one,congrArg (x*·) restore,congrArg ((2*p+1)*·) restore,hp]
  have parity := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2, Nat.add_mod (x*X+d), Nat.add_mod (x*X), Nat.mul_mod x,odd,Nat.one_mul] at parity
  exact ⟨low,bound,by omega⟩

private theorem five_capacity {B X T p : ℕ}
    (hp : 5 ≤ p) (small : B ≤ X+3) (large : 3*p+T ≤ B) :
    p*X-2+p*(B-2)+3 ≤ (B-T-p)*(X+2) := by
  have left := Nat.mul_le_mul_left p (show B-2 ≤ X+1 by omega)
  have right := Nat.mul_le_mul_right (X+2) (show 2*p ≤ B-T-p by omega)
  rw [Nat.mul_add p X 1,Nat.mul_one] at left
  rw [Nat.mul_add (2*p) X 2,Nat.mul_assoc 2 p X] at right
  omega

/-- Build the even-width cyclic core from the initial block alone. -/
theorem cyclic_five_even_core {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=0) (head : CyclicFiveEven) : CyclicFive d x y := by
  obtain ⟨lo,hi,eq⟩ := cyclic_five_full_bounds odd hp wide area hpX hxX
  let q := (X-2*d-4)/2
  let T := (X-2*p-4-2*q)/2
  have price : 2*T+2*p+7+2*q=X+3 := by dsimp [T,q]; omega
  have limit : q=0 ∨ (8*q+29 ≤ X ∧ 2*q+10*p+8 ≤ X) := by dsimp [q]; omega
  have budget : 4*((X-8)/2) ≤ 8*T+1 := by omega
  have start := head p X q T (by omega) (by omega) parity lo hi price (by omega) budget
  have front : T+(2*x-T)=2*x := by dsimp [T,q]; omega
  have middle : X+3+2*(2*x-T)+(x-7-2*q)=2*d+x := by omega
  exact cyclic_core_of_five_head (by omega) (by omega) area hpX hxX middle front
    (by decide : 2 ≤ 8) (by omega : X=8+2*((X-8)/2))
    (by omega : 4 ≤ X+3-2*T-2*p-2) (by omega : 4 ≤ 2*p-2)
    (by omega) (by omega) (by omega) budget
    (five_capacity hp (by omega) (by omega)) start

/-- Build the odd-width cyclic core from the initial block alone. -/
theorem cyclic_five_odd_core {d x y p X : ℕ}
    (odd : x%2=1) (hp : 5 ≤ p) (wide : 2*p ≤ x)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=1) (head : CyclicFiveOdd) : CyclicFive d x y := by
  obtain ⟨lo,hi,eq⟩ := cyclic_five_full_bounds odd hp wide area hpX hxX
  let q := (X-2*d-3)/2
  let T := (X-2*p-3-2*q)/2
  have price : 2*T+2*p+5+2*q=X+2 := by dsimp [T,q]; omega
  have limit : q=0 ∨ (8*q+29 ≤ X ∧ 2*q+10*p+7 ≤ X) := by dsimp [q]; omega
  have budget : 2*((X-5)/2) ≤ 5*T+1 := by omega
  have start := head p X q T (by omega) (by omega) parity lo hi price (by omega) budget
  have front : T+(2*x-T)=2*x := by dsimp [T,q]; omega
  have middle : X+2+2*(2*x-T)+(x-5-2*q)=2*d+x := by omega
  exact cyclic_core_of_five_head (by omega) (by omega) area hpX hxX middle front
    (by decide : 2 ≤ 5) (by omega : X=5+2*((X-5)/2))
    (by omega : 4 ≤ X+2-2*T-2*p-1) (by omega : 4 ≤ 2*p-1)
    (by omega) (by omega) (by omega) budget
    (five_capacity hp (by omega) (by omega)) start

/-- Together the two parity cases cover the full middle-width regime. -/
theorem cyclic_five_full_core {d x y : ℕ} (odd : x%2=1)
    (hp : 5 ≤ d-2*x) (wide : 2*(d-2*x) ≤ x) (area : x*y+5*d=4*d*d+2)
    (evenHead : CyclicFiveEven) (oddHead : CyclicFiveOdd) : CyclicFive d x y := by
  rcases Nat.mod_two_eq_zero_or_one (cyclicFiveHeight d x y) with h|h
  · exact cyclic_five_even_core odd hp wide area rfl rfl h evenHead
  · exact cyclic_five_odd_core odd hp wide area rfl rfl h oddHead

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsCycle29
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
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)
abbrev a:=@I 0
abbrev b:=@J 0
abbrev c:=@A 0
abbrev d:=@K 0
abbrev e:=@B 0
abbrev f:=@D 0
abbrev g:=@C 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@G 0

lemma m0:M 2 9 1 0 0 0 8 1 0 0 0:=R rfl
lemma fM:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma m1:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma m2:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev aC:=mz 2 2 1
abbrev fN:=a m2 (N aC)
lemma m3:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
abbrev aI:=my 2 6 3
abbrev cY:=e aI aI
lemma m4:M 1 5 2 0 0 0 0 1 0 9 0:=P rfl
abbrev fO:=my 2 5 5
abbrev aF:=mz 2 2 2
abbrev bE:=X 0 0 0 aF (V aF)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aE:=h bE aD
lemma m5:M 1 2 2 0 0 0 0 1 0 14 0:=P rfl
lemma m6:M 1 2 2 0 0 0 0 1 0 16 0:=P rfl
lemma m7:M 1 3 3 0 3 0 0 1 0 18 0:=P rfl
abbrev a8:=mz 3 3 2
lemma m9:M 2 21 1 1 0 0 18 1 0 0 4:=R rfl
lemma nA:M 1 4 2 0 4 0 0 1 0 0 5:=P rfl
abbrev aU:=my 2 4 2
abbrev aO:=f aE cY
lemma nB:M 2 21 1 1 0 0 18 1 0 0 7:=R rfl
lemma nC:M 3 1 2 0 0 3 0 1 2 0 0:=Q rfl
lemma nD:M 3 1 2 0 0 3 0 1 2 1 0:=Q rfl
abbrev bY:=b nC nD
lemma nE:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma nF:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
abbrev cZ:=d nE nF
lemma nG:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma nH:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev fP:=d nG nH
lemma nI:M 3 1 2 0 0 3 0 1 9 0 0:=Q rfl
lemma nJ:M 3 1 2 0 0 3 0 1 9 1 0:=Q rfl
abbrev fQ:=a bY (a cZ (a fP (b nI nJ)))
abbrev aA:=mz 2 3 1
abbrev aV:=e aA aA
abbrev aW:=Z 2 0 0 (U bE) aV
abbrev aP:=mr 2 2
abbrev fR:=e aP aC
abbrev bZ:=Z 1 1 0 (U fR) aV
abbrev fS:=G 1 bZ bZ
abbrev a9:=Z 2 0 0 (U (V (U aC))) bE
abbrev bF:=h aP a9
abbrev fT:=my 3 4 1
abbrev c0:=c fT fT
abbrev c1:=O 0 bF c0
abbrev fU:=B 1 c1 c1
abbrev c2:=mz 4 6 3
abbrev fV:=my 3 6 3
abbrev aQ:=mr 2 3
abbrev b0:=O 0 aQ aD
abbrev fW:=L 1 b0 b0
abbrev b1:=E 2 b0 fW
abbrev fX:=A 3 c2 (C 3 fV b1)
abbrev c3:=C 1 (my 2 5 3) bZ
abbrev aB:=mz 2 5 1
abbrev aJ:=g aB aE
abbrev fY:=e c3 aJ
abbrev fZ:=F 2 (B 3 c2 fX) (L 1 fY fY)
abbrev c4:=my 3 5 2
abbrev bG:=j aE aE
abbrev c5:=i aE bG
abbrev f0:=my 3 6 5
abbrev aK:=my 3 4 2
abbrev aL:=O 0 aA aD
abbrev c6:=B 1 aQ aQ
abbrev b2:=C 2 aQ c6
abbrev f1:=O 3 aK (L 3 aL b2)
abbrev c7:=E 3 aK f1
abbrev c8:=E 3 aK c7
abbrev c9:=C 3 f0 c8
abbrev dA:=my 3 8 5
abbrev f2:=H 3 aD b2
abbrev bH:=H 3 aD f2
abbrev dB:=E 3 aA bH
abbrev f3:=C 3 dA (C 3 dA (B 3 dA dB))
abbrev f4:=F 6 (E 3 (i bZ (c c4 c4)) (B 3 c5 c9)) (B 3 f3 f3)
lemma t0:M 12 21 8 40 5 0 40 1 0 0 0:=I 38 (K 1 (d (K 1 (b (d m0 (b fM (b (d m1 fN) (d m3 (N (V cY)))))) (b (d (a m4 (N (V fO))) (N (V aE))) (d (b (d (a m5 (N aF)) (N (U (V (U aC))))) (b (d (a m6 (N aF)) (N (U (V (U aC))))) (a m7 (N a8)))) (N (V (U (my 2 7 4))))))) m9) (b (b (a nA (N (V aU))) (N (V cY))) (N (V aO)))) nB) (J 20 (J 10 (K 4 (K 4 (b fQ (N (U (V (U (f aW aW)))))) (N (U (V (U (D 2 fS fS)))))) (N (U (V (U (D 2 fU fU)))))) (N (U (V (B 5 fZ fZ))))) (N (V (U (B 10 f4 f4)))))
lemma f5:M 1 4 8 0 12 3 0 1 0 2 0:=P rfl
abbrev dC:=my 2 8 4
abbrev b3:=L 0 a9 a9
abbrev dD:=f b3 b3
abbrev f6:=g dC dD
abbrev f7:=my 7 8 5
abbrev aX:=mz 2 7 1
abbrev f8:=e aU aU
abbrev aR:=f aD f8
abbrev b4:=j aR aR
abbrev f9:=O 0 aX (j aR b4)
abbrev b5:=h aX f9
lemma t1:M 12 4 8 0 12 40 9 1 0 2 0:=a (a f5 (N (c f6 f6))) (N (U (c f7 (c f7 b5))))
lemma nL:M 1 4 8 0 4 5 0 1 0 2 0:=P rfl
abbrev dE:=O 0 aU b3
abbrev aM:=i aD aD
abbrev dF:=mz 4 4 3
abbrev gA:=i aL aL
abbrev dG:=g aI gA
abbrev gB:=i dG dG
lemma t2:M 12 4 8 0 4 40 21 1 0 2 0:=a (a nL (N (f (e dE (g (mz 2 4 2) aM)) (Y 4 0 0 (U (V dF)) (U (L 0 c0 c0)))))) (N (U (g (my 4 8 7) (c gB gB))))
lemma nO:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma nP:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
abbrev bI:=d nO nP
lemma nQ:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma nR:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
abbrev gC:=b nQ nR
abbrev aY:=mz 2 4 1
abbrev b6:=e aY aU
abbrev bJ:=my 2 4 3
abbrev b7:=B 1 bJ bF
abbrev gD:=mz 4 11 1
abbrev dH:=mz 4 4 1
abbrev bK:=X 12 0 0 (V dH) (c dH dH)
abbrev gE:=my 3 5 3
abbrev bL:=mr 2 5
abbrev b8:=A 1 gE (g bL aE)
abbrev b9:=my 3 6 4
abbrev gF:=e gA (c b9 b9)
abbrev gG:=f (H 1 bK (B 1 gE b8)) (f gF gF)
lemma t3:M 4 21 8 4 41 0 47 1 2 0 0:=K 2 (b (J 2 (b (a bI gC) (N (U (V b6)))) (N (V (U (F 1 b7 b7))))) (N (V (U (c gD gD))))) (N (V (B 1 gG gG)))
lemma dI:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma gH:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
lemma gI:M 1 2 2 0 2 0 0 1 4 0 0:=P rfl
lemma gJ:M 1 2 2 0 2 0 0 1 5 0 0:=P rfl
abbrev gK:=my 4 8 0
abbrev gL:=my 4 11 11
abbrev bA:=mz 2 6 1
abbrev dJ:=E 3 aA b2
abbrev bM:=E 3 aA dJ
abbrev bN:=E 3 aA bM
abbrev gM:=C 3 bA bN
abbrev gN:=C 3 bA gM
abbrev cA:=h aA aL
abbrev cB:=h aA cA
abbrev dK:=i cB cB
abbrev cC:=C 3 aI gM
abbrev gO:=h aA cB
abbrev gP:=D 3 (i gN dK) (H 0 cC (j gO gO))
lemma t4:M 4 21 8 12 33 0 20 1 2 0 0:=K 12 (b (b (a dI (a gH (a gI gJ))) (N (V (U (c gK gK))))) (N (V (U (c gL gL))))) (N (V (A 6 gP gP)))
abbrev gQ:=f dE dE
abbrev gR:=e gQ gQ
lemma t5:M 4 4 8 0 12 4 8 1 2 2 0:=(N (U gR))
abbrev gS:=c dF dF
abbrev gT:=e gS gS
lemma t6:M 4 4 8 0 4 4 12 1 2 2 0:=(N (Z 12 0 0 gT (U gT)))
abbrev cD:=Z 2 0 0 bE (U bE)
abbrev gU:=j cD cD
abbrev gV:=c gU gU
lemma t7:M 4 4 8 0 12 12 4 1 2 2 0:=(N (Z 4 0 0 (V gV) (U (V gV))))
lemma t8:M 4 4 8 0 4 12 8 1 2 2 0:=(N gR)
lemma nS:M 3 3 1 0 0 0 4 1 0 0 0:=R rfl
lemma nT:M 3 3 1 0 0 0 4 1 0 0 1:=R rfl
lemma nU:M 1 3 3 0 0 0 1 1 0 0 2:=P rfl
abbrev bO:=mz 3 3 3
abbrev gW:=X 0 0 0 (V bO) bO
lemma nV:M 1 6 2 0 0 0 0 1 0 3 0:=P rfl
abbrev aN:=e bA bA
lemma nW:M 1 2 3 0 2 0 0 1 0 9 0:=P rfl
abbrev dL:=Z 1 0 1 (V (U aC)) (U fR)
lemma nX:M 3 1 3 0 0 1 2 1 0 11 0:=Q rfl
lemma nY:M 3 1 3 0 0 1 2 1 0 12 0:=Q rfl
lemma nZ:M 1 3 3 0 3 0 0 1 0 13 0:=P rfl
lemma n0:M 3 1 3 0 0 1 2 1 0 16 0:=Q rfl
lemma n1:M 3 1 3 0 0 1 2 1 0 17 0:=Q rfl
lemma n2:M 3 1 3 0 0 1 2 1 0 18 0:=Q rfl
lemma n3:M 1 4 3 0 4 0 0 1 0 19 0:=P rfl
abbrev gX:=my 2 12 9
abbrev dM:=h aP aW
lemma n4:M 1 23 3 0 24 0 13 1 0 0 5:=P rfl
abbrev dN:=B 1 bL bL
abbrev gY:=f a9 a9
lemma n6:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma n7:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
lemma n8:M 2 2 1 0 0 0 2 1 6 0 0:=R rfl
lemma n9:M 2 2 1 0 0 0 2 1 6 0 1:=R rfl
abbrev dO:=d n8 n9
lemma oA:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma oB:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
abbrev gZ:=b oA oB
lemma oC:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma oD:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
abbrev g0:=d oC oD
lemma oE:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma oF:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
abbrev g1:=b oE oF
abbrev g2:=e aQ aA
abbrev dP:=my 3 5 5
abbrev dQ:=c (mz 3 5 3) dP
abbrev aG:=mz 5 5 4
abbrev g3:=X 5 0 0 aG (V aG)
abbrev bP:=g aB aJ
abbrev aZ:=O 0 aB bP
abbrev dR:=my 5 7 6
abbrev dS:=C 4 bL (G 2 dN dN)
abbrev g4:=E 5 aB dS
abbrev g5:=E 5 aB g4
abbrev cE:=e bA aI
abbrev g6:=my 2 3 0
abbrev g7:=e g6 g6
abbrev dT:=f aD g7
abbrev g8:=g dM (e cE dT)
abbrev g9:=A 1 g8 g8
abbrev dU:=O 4 (E 5 (my 5 6 5) (C 5 (my 5 7 2) (A 5 dR (A 5 dR (A 5 dR g5))))) (L 2 g9 g9)
lemma t9:M 14 23 8 42 9 0 70 1 0 0 0:=I 37 (K 2 (J 2 (J 1 (d nS (d nT (a nU (N gW)))) (d (J 1 (d (a nV (N (V aN))) (N (V (U b9)))) (I 1 nW (N dL))) (N (V (U dD))))) (K 2 (b (b nX (b nY (a nZ (N aL)))) (b n0 (b n1 (b n2 (a n3 (N (V b3))))))) (N (V (U (B 2 gX (D 1 dM dM))))))) (I 2 n4 (N (V (C 2 (my 2 23 15) (f (Z 0 2 0 (U dN) aN) (f gY gY))))))) (J 18 (J 9 (K 6 (K 3 (J 1 (a (b n6 n7) (a dO (a gZ (a g0 g1)))) (N (U (V (U (H 0 g2 (f aM dQ))))))) (N (U (V (U (D 3 g3 cC)))))) (N (U (V (U (D 6 (X 5 0 0 aZ (V aZ)) (L 3 c7 c7))))))) (N (U (V dU)))) (N (V (U (L 9 dU dU)))))
abbrev hA:=my 5 8 5
abbrev dV:=h aB c5
abbrev bB:=h aB dV
abbrev hB:=g bJ cA
abbrev hC:=f hB hB
abbrev hD:=e hC hC
lemma uA:M 14 4 8 0 12 42 13 1 0 2 0:=a (a f5 (N (U (c hA (c hA bB))))) (N (U (V (e hD hD))))
lemma oJ:M 2 1 4 0 0 2 1 1 0 2 0:=Q rfl
lemma oK:M 2 1 4 0 0 2 1 1 0 3 0:=Q rfl
lemma oL:M 2 1 4 0 0 2 1 1 0 4 0:=Q rfl
lemma oM:M 2 1 4 0 2 2 0 1 0 5 0:=Q rfl
abbrev dW:=c (mz 3 4 3) (my 3 4 4)
abbrev hE:=c b5 b5
lemma uB:M 14 4 8 0 4 42 27 1 0 2 0:=a (a (d (b oJ (b oK (b oL oM))) (N (V (O 0 aU dW)))) (N (U (c bB bB)))) (N (U hE))
lemma oP:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma oQ:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
abbrev dX:=d oP oQ
abbrev hF:=a bI dX
abbrev hG:=my 2 4 0
abbrev cF:=mr 2 4
abbrev dY:=e cF aU
abbrev hH:=my 2 4 1
abbrev hI:=L 0 b6 (e hH hH)
abbrev hJ:=H 0 (L 0 dY (h aF aD)) (i hI hI)
abbrev hK:=B 1 hJ hJ
lemma uC:M 4 23 8 4 47 0 51 1 2 0 0:=J 4 (b (d (b hF (N (U (V (e hG hG))))) (N (L 0 bK bK))) (N hE)) (N (V (G 2 hK hK)))
abbrev hL:=my 2 6 0
abbrev hM:=f aD (e hL hL)
abbrev hN:=e hM hM
abbrev hO:=my 4 12 12
abbrev hP:=c (mz 3 12 3) (my 3 12 12)
abbrev hQ:=f (H 3 aD (E 3 aA dB)) hP
abbrev hR:=G 3 hQ hQ
lemma uD:M 4 23 8 12 39 0 22 1 2 0 0:=K 12 (b (b hF (N (V (U hN)))) (N (V (U (c hO hO))))) (N (V (A 6 hR hR)))
lemma oT:M 1 2 5 0 0 0 0 1 0 0 0:=P rfl
lemma oU:M 2 2 1 0 0 0 2 1 1 0 0:=R rfl
lemma oV:M 2 2 1 0 0 0 2 1 1 0 1:=R rfl
lemma oW:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma oX:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev cG:=b oW oX
lemma oY:M 2 1 2 0 0 2 0 1 7 0 0:=Q rfl
lemma oZ:M 2 1 2 0 0 2 0 1 7 1 0:=Q rfl
abbrev bQ:=b oY oZ
abbrev hS:=my 3 8 2
lemma hT:M 3 1 3 0 1 4 0 1 0 2 0:=Q rfl
lemma o0:M 3 1 3 0 1 4 0 1 0 3 0:=Q rfl
lemma o1:M 3 1 3 0 1 4 0 1 0 4 0:=Q rfl
lemma o2:M 3 1 3 0 1 4 0 1 0 5 0:=Q rfl
lemma o3:M 3 1 3 0 0 4 1 1 0 6 0:=Q rfl
lemma hU:M 3 1 3 0 1 4 0 1 0 7 0:=Q rfl
lemma o4:M 3 1 3 0 0 4 1 1 0 8 0:=Q rfl
abbrev cH:=my 5 6 3
lemma o5:M 1 12 3 0 12 0 0 1 0 9 0:=P rfl
abbrev hV:=h aQ cB
abbrev hW:=A 6 (mz 6 6 5) (B 3 c8 c8)
lemma hX:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
lemma hY:M 1 2 2 0 2 0 0 1 10 0 0:=P rfl
abbrev hZ:=a hX hY
abbrev h0:=C 3 aI bN
abbrev dZ:=C 3 aI h0
abbrev aH:=mz 2 11 1
abbrev d0:=g aH (g aH (g aH aO))
lemma uE:M 11 21 5 25 7 0 27 1 0 0 0:=I 3 (J 14 (J 8 (a oT (d (a (d oU oV) (a cG (a cZ bQ))) (N (U (V (c hS hS)))))) (I 6 (K 2 (b hT (b o0 (b o1 (b o2 (b o3 (b hU o4)))))) (N (V (U (H 0 c6 dQ))))) (N (V (U (E 6 cH (L 3 c9 c9))))))) (I 12 (K 2 (a o5 (N (V (c (my 3 12 8) (mz 3 12 2))))) (N (V (U (D 1 hV hV))))) (N (V (U (D 6 hW hW)))))) (b (J 3 (d (b hZ (N (U (V (c aF aF))))) (N (V aM))) (N (V dZ))) (N (V d0)))
lemma a0:M 1 5 5 0 10 1 0 1 0 2 0:=P rfl
abbrev a1:=mz 5 5 3
abbrev cI:=c a1 a1
abbrev d1:=X 10 0 0 (V a1) cI
abbrev d2:=mz 5 7 2
abbrev h1:=c d2 d2
lemma uF:M 11 5 5 0 10 25 6 1 0 2 0:=a (a a0 (N d1)) (N (U (V (U (e d2 (c h1 h1))))))
lemma bR:M 1 5 5 0 5 2 0 1 0 2 0:=P rfl
abbrev d3:=X 5 0 0 aG (V aZ)
abbrev h2:=c aG d3
abbrev h3:=Z 5 0 0 (V (U d3)) (U (V (U d3)))
lemma uG:M 11 5 5 0 5 25 17 1 0 2 0:=a (a bR (N (V h2))) (N (U (V h3)))
lemma o9:M 3 2 1 0 0 0 3 1 9 0 0:=R rfl
lemma pA:M 3 2 1 0 0 0 3 1 9 0 1:=R rfl
abbrev h4:=a bQ (d o9 pA)
abbrev h5:=my 2 5 0
abbrev aS:=f aE (e h5 h5)
abbrev h6:=b (a bY (a cZ h4)) (N (U (V aS)))
abbrev d4:=c (mz 3 10 3) (my 3 10 10)
abbrev h7:=d h6 (N (U (V (U (e d4 d4)))))
abbrev bS:=mz 3 3 1
abbrev bT:=Z 6 0 0 (U (V (U bS))) (c bO gW)
abbrev h8:=e (j dT dT) (L 0 bT bT)
abbrev h9:=H 5 aE dS
abbrev iA:=H 5 aE (H 5 aE h9)
abbrev iB:=my 5 11 7
abbrev iC:=c iB iB
abbrev iD:=c iC iC
lemma uH:M 10 21 5 5 27 0 118 1 2 0 0:=J 5 (b h7 (N (U (V (U (c (my 6 10 3) (i h8 h8))))))) (N (V (U (g iA (e iD iD)))))
abbrev d5:=i g4 (c cH cH)
abbrev bC:=O 0 aB bG
abbrev cJ:=X 10 0 0 (V a1) bC
abbrev iE:=i cJ cJ
abbrev d6:=mz 4 5 2
abbrev iF:=L 3 (B 1 bF bF) f1
abbrev iG:=X 0 0 5 aG (V (O 5 d6 iF))
abbrev cK:=my 3 10 5
abbrev iH:=mz 4 10 3
abbrev iI:=g cK (c iH (j aS aS))
abbrev iJ:=e iI iI
lemma uI:M 10 21 5 15 17 0 70 1 2 0 0:=J 10 (d (J 5 h6 (N (U (V (U d5))))) (N (V (U (i iE iE))))) (N (V (U (i (Z 2 5 5 (U iG) iG) iJ))))
abbrev cL:=my 5 10 5
abbrev d7:=my 2 10 10
abbrev cM:=f aM aM
abbrev cN:=H 0 aD cM
abbrev d8:=g d7 (g (mz 2 10 2) cN)
abbrev cO:=e cL (c d8 d8)
lemma uJ:M 10 5 5 0 10 5 25 1 2 2 0:=(N (U (V cO)))
abbrev iK:=mz 5 8 1
lemma uK:M 10 5 5 0 5 5 35 1 2 2 0:=(N (U (V (e (my 5 10 3) (c (g d7 (g d7 cN)) (h aW (c iK iK)))))))
abbrev bU:=c aZ aZ
abbrev a2:=X 5 0 0 aG (V bU)
lemma uL:M 10 5 5 0 10 15 15 1 2 2 0:=(N (U (V (Z 10 0 0 (U a2) a2))))
abbrev iL:=e cL (c cL (c cL d8))
lemma uM:M 10 5 5 0 5 15 25 1 2 2 0:=(N (U (V iL)))
lemma pG:M 1 10 3 0 8 0 0 1 0 0 0:=P rfl
lemma pH:M 1 4 2 0 2 0 2 1 1 0 0:=P rfl
lemma pI:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma pJ:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev d9:=b pI pJ
abbrev iM:=mz 3 6 2
lemma pL:M 1 13 3 0 13 0 0 1 0 10 0:=P rfl
lemma pO:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
abbrev iN:=Z 2 0 0 (U (V (U aC))) aN
lemma pR:M 3 1 2 0 0 3 0 1 4 0 0:=Q rfl
lemma pS:M 3 1 2 0 0 3 0 1 4 1 0:=Q rfl
abbrev cP:=b pR pS
abbrev eA:=c (mz 3 6 3) (my 3 6 6)
abbrev eB:=f b2 eA
abbrev a3:=H 0 aD aM
abbrev iO:=f a3 a3
lemma iP:M 1 2 2 0 2 0 0 1 7 0 0:=P rfl
lemma iQ:M 1 2 2 0 2 0 0 1 8 0 0:=P rfl
abbrev iR:=my 2 3 1
abbrev eC:=e iR iR
abbrev iS:=Z 2 0 0 (U aV) aN
abbrev eD:=g (my 2 9 6) (j iS iS)
abbrev iT:=F 1 c3 c3
abbrev eE:=D 2 iT iT
lemma iU:M 1 2 2 0 2 0 0 1 11 0 0:=P rfl
lemma pX:M 1 2 2 0 2 0 0 1 12 0 0:=P rfl
lemma uN:M 13 23 5 26 10 0 55 1 0 0 0:=I 4 (I 4 (I 4 (I 6 (K 4 (J 2 (I 2 pG (b (d (I 2 pH (J 2 d9 (N (A 1 aP aP)))) (N (V (U (mz 3 4 2))))) (N (V (U (e b9 (c iM iM))))))) (I 2 (a pL (N (V (mz 3 13 2)))) (N (V (C 2 (my 2 13 8) (Z 0 0 2 aN (U (E 2 aC (D 1 dL dL))))))))) (J 3 (b (a (J 1 (b (a pO (N (V aF))) (N (U (V aC)))) (N (U aP))) (N (V cD))) (N (V (U (e iN iN))))) (N (V (U (H 0 dJ (c (my 4 9 9) (mz 4 9 4)))))))) (K 3 (b (J 3 cP (N (V (U eB)))) (N (V (U iO)))) (N (V (U (B 3 (my 3 23 14) (f (D 3 dW bH) iO))))))) (J 4 (b (d (a iP iQ) (N eC)) (N (V eD))) (N (V eE)))) (J 4 (b (d hZ (N eC)) (N (V eD))) (N (V eE)))) (J 4 (b (d (a iU pX) (N eC)) (N (V eD))) (N (V eE)))
abbrev iV:=c a1 cI
abbrev iW:=c a1 cJ
lemma uO:M 13 5 5 0 10 26 11 1 0 2 0:=a (a (a a0 (N a1)) (N (V iV))) (N (U (V (U (L 0 iW iW)))))
abbrev iX:=a bR (N aG)
abbrev cQ:=mz 5 7 3
abbrev eF:=g aX b4
lemma uP:M 13 5 5 0 5 26 24 1 0 2 0:=a (a iX (N (V bU))) (N (U (V (e cQ (c eF eF)))))
abbrev eG:=h aB (i aJ aJ)
abbrev iY:=my 5 7 5
abbrev iZ:=c iY iY
abbrev i0:=c iZ iZ
abbrev eH:=my 10 12 5
abbrev eI:=Z 2 0 0 (U (V (U aC))) (V (U aC))
abbrev i1:=Z 0 0 1 (V eI) (U dY)
abbrev i2:=c aK aK
abbrev cR:=i dJ i2
abbrev i3:=C 5 aS (H 3 (G 1 i1 i1) (C 3 cE cR))
lemma uQ:M 10 23 5 5 31 0 128 1 2 0 0:=J 5 (b h7 (N (U (V (U (h eG (L 0 i0 i0))))))) (N (V (U (A 5 eH (A 5 eH (A 5 eH (E 5 aS (C 5 aS i3))))))))
lemma pY:M 3 2 1 0 0 0 3 1 2 0 0:=R rfl
lemma pZ:M 3 2 1 0 0 0 3 1 2 0 1:=R rfl
lemma p0:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma p1:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
abbrev bV:=b p0 p1
abbrev i4:=a bV h4
abbrev i5:=my 2 3 2
abbrev i6:=mz 3 9 2
abbrev bW:=f (A 5 aG dS) iV
abbrev a4:=my 2 10 5
abbrev eJ:=g a4 (f aJ aJ)
abbrev i7:=j bF (Z 1 0 0 (U (V eI)) (V eI))
abbrev i8:=C 5 eJ (E 3 (A 1 i7 i7) (e cR dG))
lemma uR:M 10 23 5 15 21 0 76 1 2 0 0:=J 10 (b (J 5 (d (a (d pY pZ) i4) (N (U (V (h i5 (c (my 3 9 6) i6)))))) (N (U (V bW)))) (N (U (V (U iJ))))) (N (V (U (A 10 (my 10 12 7) (F 5 i8 i8)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma p4:M 1 30 3 0 28 0 0 1 0 0 0:=P rfl
lemma p5:M 3 1 2 0 0 3 0 1 1 0 0:=Q rfl
lemma p6:M 3 1 2 0 0 3 0 1 1 1 0:=Q rfl
abbrev i9:=Z 3 0 0 (V (U aL)) (U (V (U aL)))
abbrev jA:=e dC dC
lemma qB:M 1 30 2 0 22 0 17 1 0 0 3:=P rfl
abbrev cS:=E 3 aA bN
lemma qE:M 2 1 2 0 0 2 0 1 9 0 0:=Q rfl
lemma qF:M 2 1 2 0 0 2 0 1 9 1 0:=Q rfl
abbrev eK:=b qE qF
lemma qG:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma qH:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma qI:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma qJ:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
abbrev eL:=b qI qJ
abbrev jB:=a fP (a eK (a (d qG qH) eL))
abbrev eM:=e bL aB
abbrev jC:=Z 1 1 0 (U eM) aN
abbrev eN:=h aX b5
abbrev jD:=B 1 aK b7
abbrev jE:=E 3 aK (A 3 c2 h0)
abbrev jF:=my 3 15 5
abbrev jG:=e bJ b6
abbrev jH:=e (mr 3 4) jG
abbrev eO:=j aO aO
lemma uS:M 15 30 5 27 23 0 103 1 0 0 0:=I 21 (K 3 (I 3 p4 (b (b (J 3 (d (b p5 p6) (N (U (V (U (mz 2 3 2)))))) (N (V (A 3 (my 3 5 4) bM)))) (N (V (f i9 i9)))) (N (V (e (mz 3 15 2) (g (mz 2 15 1) (f aR jA))))))) (I 3 qB (N (V (U (f (f cS cM) (c (mz 3 15 3) (my 3 15 15)))))))) (J 9 (K 10 (b (J 2 (a cP jB) (N (U (V (U (G 1 jC jC)))))) (N (U (V (U (i hN eN)))))) (N (V (U (G 5 (D 3 (F 1 jD jD) (E 3 aK (E 3 aK jE))) (C 5 (e jF (c (mz 3 15 1) jF)) (D 3 (F 1 jH jH) (A 3 (mz 4 9 3) (H 3 dW cR))))))))) (N (V (U (c (C 9 (my 2 15 9) (G 6 (f (E 3 aY cR) (c (my 4 8 8) (mz 4 8 4))) (D 3 (E 3 bA (O 3 aI gN)) (i bN dK)))) (c (my 11 15 12) (h aH (h aH (h aH (h aH (O 0 aH (g aH (g aH (g aH (g aH (j aO eO))))))))))))))))
lemma qR:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
lemma qS:M 1 3 3 0 3 0 0 1 0 4 0:=P rfl
abbrev jI:=my 2 5 2
abbrev eP:=c bC bC
abbrev jJ:=h aB (i bP bP)
lemma uT:M 15 5 5 0 10 27 16 1 0 2 0:=a (a (d (b (d (a qR (N aF)) (N (U (V (U aC))))) (a qS (N a8))) (N (V (U (e jI jI))))) (N (V eP))) (N (U (V (U (c (my 5 9 7) (c jJ jJ))))))
lemma eQ:M 1 5 2 0 0 0 0 1 0 2 0:=P rfl
abbrev jK:=d (a eQ (N (V fO))) (N (V aJ))
abbrev jL:=Z 5 0 0 (V (U bU)) (U (V (U bU)))
lemma uU:M 15 5 5 0 5 27 31 1 0 2 0:=a (a jK (N a2)) (N (U (V jL)))
lemma qU:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma qV:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev jM:=d qU qV
lemma qW:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma qX:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
abbrev eR:=b qW qX
abbrev eS:=a bI (a dX (a dO (a jM eR)))
abbrev jN:=d eS (N (U (V (H 0 aD (c (mz 3 8 3) (my 3 8 8))))))
abbrev eT:=mz 8 10 4
abbrev eU:=my 7 15 4
abbrev jO:=c eU eU
lemma uV:M 10 30 5 5 45 0 163 1 2 0 0:=b (J 5 (b jN (N (U (V cO)))) (N (U (V (U (A 5 eT (A 5 eT (A 5 eT i3)))))))) (N (V (U (g (c (my 5 15 11) (h aB (f eG eG))) (c eU (c jO jO))))))
abbrev aT:=my 5 10 7
abbrev eV:=h aB bB
abbrev bX:=h aB eV
abbrev eW:=c aT bX
abbrev eX:=C 1 bJ (h aQ aL)
abbrev jP:=A 5 aT (B 5 iH (D 3 (L 1 eX eX) fX))
abbrev eY:=my 7 10 5
abbrev jQ:=i b4 b4
abbrev eZ:=mz 2 10 1
abbrev jR:=e eZ a4
lemma uW:M 10 30 5 15 35 0 97 1 2 0 0:=J 5 (J 5 (J 5 (d fQ (N (U (V (h aA (h aA (h aA (h aA a3)))))))) (N (U (V (B 5 (g a4 (f bP bP)) bW))))) (N (U (V (U (B 5 eW jP)))))) (N (V (U (F 5 (c eY (c eY (c eY (H 0 aR jQ)))) (A 5 (mz 8 10 5) (c (C 5 jR d5) (i bB bB)))))))
lemma q2:M 2 6 1 0 0 0 5 1 0 0 0:=R rfl
lemma q3:M 2 5 1 0 0 0 4 1 0 1 1:=R rfl
lemma q4:M 1 2 4 0 4 0 0 1 0 6 0:=P rfl
lemma q5:M 2 8 1 0 4 0 6 1 0 0 4:=R rfl
lemma q6:M 1 2 2 0 0 0 0 1 0 8 0:=P rfl
lemma q7:M 1 12 2 0 0 0 0 1 0 10 0:=P rfl
abbrev jS:=my 3 12 6
abbrev jT:=b (b (d (b (d q2 (b fM (d q3 (b fN (N (V aD)))))) (a q4 (N aY))) q5) (d (a q6 (N aF)) (N (U aV)))) (d (a q7 (N (V (my 2 12 12)))) (N (V (c jS jS))))
abbrev e0:=h a9 (X 6 0 0 (V bS) bS)
abbrev jU:=D 3 (O 1 e0 b8) (A 3 (mz 5 6 4) cC)
abbrev jV:=D 4 jU jU
lemma rA:M 3 1 2 0 0 3 0 1 7 0 0:=Q rfl
lemma rB:M 3 1 2 0 0 3 0 1 7 1 0:=Q rfl
abbrev jW:=b rA rB
lemma rC:M 3 2 1 0 0 0 3 1 14 0 0:=R rfl
lemma rD:M 3 2 1 0 0 0 3 1 14 0 1:=R rfl
abbrev jX:=Z 0 1 0 (U dY) cE
abbrev jY:=Z 1 1 0 (U (e cF aY)) aN
abbrev jZ:=E 3 aA f2
abbrev j0:=E 3 aA jZ
abbrev j1:=c cH c5
abbrev j2:=i (C 5 (mz 3 10 2) (H 3 fW jE)) (i j1 j1)
lemma uX:M 17 22 5 28 6 0 102 1 0 0 0:=I 17 (I 11 jT (K 8 (b (J 3 (b (a bI cP) (N (U (V (U e0))))) (N (V (U dZ)))) (N (V (U d0)))) (N (V (U jV))))) (K 10 (J 3 (J 2 (J 2 (a jW (a eR (a g1 (d rC rD)))) (N (U (V (U (B 1 jX jX)))))) (N (U (V (U (G 1 jY jY)))))) (N (V (U (G 3 (c (my 4 12 6) (mz 4 12 2)) (C 3 gX (G 3 (Z 2 0 0 aN (U aN)) (D 3 aM (E 3 aA j0))))))))) (N (V (U (D 5 j2 j2)))))
abbrev j3:=g (my 2 5 4) (e aW aW)
abbrev cT:=mz 5 9 3
abbrev a5:=mz 2 9 1
abbrev a6:=f f8 aE
abbrev cU:=j a6 a6
abbrev e1:=g a5 cU
abbrev j4:=e cT (c cT (c cT e1))
lemma uY:M 17 5 5 0 10 28 21 1 0 2 0:=a (a (a a0 (N (V j3))) (N (U a2))) (N (U (V (U j4))))
abbrev j5:=a bR (N aZ)
abbrev j6:=c aG h2
abbrev j7:=e cT (c e1 e1)
lemma uZ:M 17 5 5 0 5 28 38 1 0 2 0:=a (a j5 (N j6)) (N (U (V j7)))
abbrev j8:=a bI (a dX (a dO (a jM g0)))
abbrev e2:=g a4 (e eZ eZ)
abbrev cV:=my 5 10 9
abbrev a7:=my 5 6 4
abbrev cW:=mz 3 5 2
abbrev e3:=mr 3 3
abbrev j9:=A 1 e3 e3
abbrev e4:=mz 10 11 5
abbrev kA:=j aO (j eO eO)
lemma u0:M 10 22 5 5 29 0 123 1 2 0 0:=b (J 5 (b (d j8 (N (U (V e2)))) (N (U (V (c cV cV))))) (N (U (V (U (C 5 cV (E 5 a7 (E 5 a7 (E 5 a7 (E 5 a7 (L 5 a7 (A 5 a7 (A 5 a7 (O 5 cW (C 5 aJ (E 4 e3 (L 2 j9 j9))))))))))))))))) (N (V (U (c e4 (c kA kA)))))
abbrev kB:=c cK cK
abbrev kC:=d j8 (N (U (V kB)))
abbrev kD:=B 5 aT jP
lemma u1:M 10 22 5 15 19 0 73 1 2 0 0:=J 5 (J 5 (J 5 kC (N (U (V bW)))) (N (U (V (U kD))))) (N (V (U (O 5 iL kD))))
lemma rI:M 3 1 3 0 0 4 0 1 0 0 0:=Q rfl
lemma rJ:M 3 1 3 0 0 4 0 1 0 1 0:=Q rfl
lemma rK:M 3 1 3 0 0 4 1 1 0 3 0:=Q rfl
lemma rL:M 1 4 2 0 4 0 0 1 0 0 3:=P rfl
abbrev kE:=mr 2 6
lemma rM:M 3 1 5 1 0 6 0 1 0 4 0:=Q rfl
lemma rN:M 3 1 3 0 0 4 1 1 0 5 0:=Q rfl
lemma kF:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma rO:M 3 1 3 0 0 4 1 1 0 7 0:=Q rfl
lemma rP:M 3 1 3 0 1 4 0 1 0 8 0:=Q rfl
lemma rQ:M 3 1 3 0 0 4 1 1 0 9 0:=Q rfl
abbrev kG:=b rP rQ
lemma kH:M 3 1 3 0 1 4 0 1 0 10 0:=Q rfl
lemma rR:M 3 1 3 0 0 4 1 1 0 11 0:=Q rfl
lemma rS:M 3 1 3 0 1 4 0 1 0 12 0:=Q rfl
lemma rT:M 3 1 3 0 1 4 0 1 0 13 0:=Q rfl
lemma rU:M 3 1 3 0 1 4 0 1 0 14 0:=Q rfl
lemma rV:M 3 1 3 0 1 4 0 1 0 15 0:=Q rfl
lemma rW:M 3 1 3 0 0 4 1 1 0 16 0:=Q rfl
lemma rX:M 3 1 3 0 1 4 0 1 0 17 0:=Q rfl
lemma rY:M 3 1 3 0 0 4 1 1 0 18 0:=Q rfl
abbrev kI:=b rS (b rT (b rU (b rV (b rW (b rX rY)))))
abbrev kJ:=A 1 (my 4 5 2) c1
abbrev kK:=g aI eA
abbrev cX:=mr 3 5
abbrev kL:=A 1 cX cX
abbrev kM:=B 2 kL kL
lemma u2:M 9 19 5 24 4 0 3 1 0 0 0:=J 21 (I 2 (K 1 (b rI (b rJ (b hT rK))) (I 1 (a rL (N (V aY))) (N (V cF)))) (d (J 2 (a cG (a bV bQ)) (N (U (V (U (B 1 kE kE)))))) (N (U (V (U (i bT bT))))))) (I 14 (J 3 (J 3 rM (K 3 (b rN (b kF (b rO kG))) (N (V (U bM))))) (K 3 (b (b kH rR) kI) (N (V (U eB))))) (N (V (U (D 9 (B 2 (F 3 aJ bM) (L 1 kJ kJ)) (A 9 (h aI (i kK kK)) (C 9 i6 (E 8 cX (F 4 kM kM)))))))))
abbrev kN:=mz 3 5 1
abbrev kO:=d (a eQ (N (V (mz 2 5 2)))) (N (V (c kN kN)))
abbrev bD:=mz 5 5 5
abbrev e5:=X 0 0 0 (V bD) bD
lemma u3:M 9 5 5 0 10 24 1 1 0 2 0:=a kO (N (U (V (U (O 0 bC (c bD (c e5 e5)))))))
abbrev kP:=c aG aZ
abbrev e6:=L 0 kP kP
lemma u4:M 9 5 5 0 5 24 10 1 0 2 0:=a (a bR (N g3)) (N (U (V (U e6))))
abbrev kQ:=e aY aY
abbrev kR:=mz 7 8 2
abbrev kS:=h aP cD
abbrev kT:=my 8 10 3
abbrev kU:=my 3 19 13
abbrev kV:=c kU kU
abbrev kW:=e kV kV
lemma u5:M 10 19 5 5 23 0 108 1 2 0 0:=K 3 (J 2 (b eS (N (U (V (U (H 0 (Z 2 0 0 (U aV) kQ) (c kR kR))))))) (N (U (V (U (i (D 1 kS kS) (c kT kT))))))) (N (V (U (g (f eB cN) (j kW kW)))))
lemma r1:M 1 2 2 0 2 0 0 1 6 0 0:=P rfl
abbrev kX:=c aT (c aT aT)
abbrev kY:=mz 10 10 7
abbrev kZ:=C 3 (my 2 8 6) dB
lemma u6:M 10 19 5 15 13 0 64 1 2 0 0:=J 15 (b (b (d (a dI (a gH (a gI (a gJ (a r1 (a iP (a iQ (a hX (a hY iU))))))))) (N (U (V cN)))) (N (U (V aT)))) (N (U (V (U (e kX kX)))))) (N (U (V (U (A 15 kY (C 15 eJ (F 9 (B 3 kZ kZ) (A 9 (my 6 8 6) (E 9 fV (C 6 bH (B 3 bH bH)))))))))))
lemma r4:M 2 1 5 0 0 4 0 1 0 0 0:=Q rfl
lemma r5:M 2 1 5 0 0 4 0 1 0 1 0:=Q rfl
lemma r6:M 1 4 5 0 8 1 0 1 0 2 0:=P rfl
abbrev k0:=c cX c4
abbrev k1:=A 3 f0 bN
lemma r8:M 3 1 3 0 1 4 0 1 0 11 0:=Q rfl
abbrev e7:=my 3 8 3
abbrev k2:=A 5 (my 5 8 7) (E 5 aB g5)
abbrev k3:=mr 2 10
abbrev k4:=G 1 eM eM
abbrev k5:=C 4 k3 (D 2 k4 k4)
abbrev k6:=E 5 aB k5
lemma sB:M 3 1 3 0 1 4 0 1 0 19 0:=Q rfl
lemma sC:M 3 1 3 0 0 4 1 1 0 20 0:=Q rfl
abbrev k7:=my 2 6 6
lemma u7:M 11 21 5 30 2 0 3 1 0 0 0:=J 1 (J 21 (I 8 (b r4 (b r5 (a r6 (N (my 4 5 3))))) (I 6 (J 2 (d bY (N (U (V (c bS bS))))) (N (B 1 k0 k0))) (K 6 (b (a bV (a bQ eK)) (N (U (V (U (i cA cA)))))) (N (V (U (F 3 k1 k1))))))) (K 11 (I 10 (b (b kF (b hU kG)) (b kH (b r8 kI))) (N (V (U (H 10 (e e7 (c e7 e7)) (F 5 k2 k2)))))) (N (V (U (H 11 aO (C 10 (mr 2 11) (G 5 k6 k6)))))))) (a (a (K 1 (b sB sC) (N (U (V (U g2))))) (N (U aW))) (N (U (V (g k7 (g k7 a3))))))
abbrev k8:=c cI cI
lemma u8:M 11 5 5 0 10 30 1 1 0 2 0:=a (a a0 (N (V bC))) (N (U (V (U (L 0 k8 k8)))))
lemma u9:M 11 5 5 0 5 30 12 1 0 2 0:=a (a iX (N (V (c aG aG)))) (N (U (V (U (Z 5 0 0 (U (V (U aG))) (Z 5 0 0 (U (V (U aG))) (V (c bD (c bD (c bD e5))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma sD:M 1 33 3 0 31 0 0 1 0 0 0:=P rfl
lemma sE:M 1 2 2 0 2 0 0 1 1 0 0:=P rfl
abbrev k9:=my 3 9 0
abbrev lA:=my 3 17 17
lemma sF:M 3 3 1 0 1 0 4 1 0 0 3:=R rfl
lemma sG:M 3 3 1 0 0 1 4 1 0 0 4:=R rfl
abbrev lB:=g a5 a6
abbrev lC:=mr 2 7
abbrev lD:=e lC aX
abbrev lE:=G 1 lD lD
abbrev lF:=mz 2 8 1
abbrev e8:=e lF lF
abbrev e9:=mr 2 9
abbrev fA:=B 1 e9 e9
abbrev lG:=D 2 (Z 2 0 0 e8 (U e8)) (Z 0 0 2 e8 (U fA))
lemma sK:M 3 1 2 0 0 3 0 1 10 0 0:=Q rfl
lemma sL:M 3 1 2 0 0 3 0 1 10 1 0:=Q rfl
lemma sM:M 2 1 2 0 0 2 0 1 15 0 0:=Q rfl
lemma sN:M 2 1 2 0 0 2 0 1 15 1 0:=Q rfl
abbrev lH:=b sM sN
lemma sO:M 2 1 2 0 0 2 0 1 17 0 0:=Q rfl
lemma sP:M 2 1 2 0 0 2 0 1 17 1 0:=Q rfl
abbrev lI:=b sO sP
lemma sQ:M 2 2 1 0 0 0 2 1 19 0 0:=R rfl
lemma sR:M 2 2 1 0 0 0 2 1 19 0 1:=R rfl
lemma sS:M 2 1 2 0 0 2 0 1 21 0 0:=Q rfl
lemma sT:M 2 1 2 0 0 2 0 1 21 1 0:=Q rfl
abbrev fB:=g a5 lB
abbrev lJ:=g a5 fB
abbrev lK:=mz 6 6 2
abbrev lL:=mz 6 8 2
abbrev lM:=i bK bK
abbrev lN:=c bO bO
abbrev lO:=L 0 lN lN
abbrev fC:=my 3 9 3
abbrev lP:=g a5 (g a5 (j a6 cU))
abbrev lQ:=G 2 fA fA
lemma vA:M 23 33 5 36 20 0 219 1 0 0 0:=I 21 (I 14 (K 1 (a sD (b (b (b (d (a sE dI) (N (U (V (U aF))))) (N (V (c dP dP)))) (N (V (c k9 k9)))) (N (V (c lA lA))))) (J 1 (b (b (d sF sG) (N (V (U jG)))) (N (V (U dD)))) (N (V (U (f (H 0 b0 (c (mz 3 6 1) (my 3 6 2))) lB)))))) (K 7 (J 4 (b (J 3 (b (a cG (a bV jW)) (N (U (V aR)))) (N (U (V (U cS))))) (N (V (U eN)))) (N (V (U (f (F 2 lE lE) (h aX jQ)))))) (N (V (U (A 7 (my 7 33 24) (G 4 (D 3 (f cM cM) (f bM hP)) (B 2 lG lG)))))))) (K 10 (J 7 (J 3 (J 1 (a (b sK sL) (a eL (a lH (a lI (a (d sQ sR) (b sS sT)))))) (N (U (V (U (H 0 (O 1 bJ eX) lJ)))))) (N (U (V (U (i (H 0 jZ (c lK lK)) eN)))))) (N (V (U (G 7 (f (c lL lL) (g a5 lJ)) (D 7 f9 (H 7 aR (E 7 aX (C 6 lC (G 3 cS cS)))))))))) (N (V (U (G 9 (D 1 (f lM lM) (g (mr 3 17) (Z 0 0 0 (f lO lO) (U (e fC (c fC fC)))))) (A 9 (my 9 33 24) (D 9 (i lP lP) (H 9 (j fB fB) (C 8 e9 (G 4 lQ lQ))))))))))
abbrev fD:=L 0 d1 d1
lemma vB:M 23 5 5 0 10 36 31 1 0 2 0:=a (a (a a0 (N cJ)) (N (U (V (e cQ (c cQ (c cQ eF))))))) (N (U (V (U (f fD fD)))))
lemma vC:M 23 5 5 0 5 36 54 1 0 2 0:=a (a (a bR (N (V bU))) (N (U (V h3)))) (N (U (V (f e6 e6))))
abbrev fE:=g a4 (c (my 4 10 10) (mz 4 10 4))
abbrev fF:=mz 4 10 1
abbrev lR:=c fF (e aS aS)
abbrev lS:=g fF (e fF lR)
abbrev fG:=f jA a6
abbrev lT:=j fG fG
abbrev lU:=e e2 e2
lemma vD:M 10 33 5 5 51 0 178 1 2 0 0:=J 5 (b (b (b jN (N (U (V fE)))) (N (U (V (c fE fE))))) (N (U (V (U (e lS lS)))))) (N (V (U (A 5 (j fG (j lT lT)) (F 5 (j lU lU) (G 5 lR bW))))))
lemma sY:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma sZ:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev fH:=i bG bG
abbrev fI:=h aB fH
abbrev lV:=H 0 aD eA
abbrev lW:=h b7 (e lV lV)
abbrev lX:=G 1 lW lW
abbrev lY:=C 5 a4 k5
abbrev lZ:=e cW (c cW cW)
lemma vE:M 10 33 5 15 41 0 106 1 2 0 0:=J 10 (K 4 (b (b (J 1 (a d9 (a gC (a (b sY sZ) (a gZ eR)))) (N (U (V k3)))) (N (U (V (U eJ))))) (N (U (V (U (i fI fI)))))) (N (V (U (F 2 lX lX))))) (N (V (U (A 5 (H 0 lY (c e4 e4)) (i (G 5 (Z 6 0 0 (U lZ) lZ) bW) (c (my 9 10 5) (i a6 (j cU cU))))))))
lemma s1:M 3 6 1 0 0 0 10 1 0 0 0:=R rfl
lemma s2:M 3 1 3 0 0 0 2 1 0 0 1:=Q rfl
lemma s3:M 3 5 1 0 0 0 8 1 0 1 1:=R rfl
lemma s4:M 3 1 2 0 0 0 2 1 0 1 2:=Q rfl
lemma s5:M 1 8 4 0 16 0 0 1 0 6 0:=P rfl
abbrev l0:=my 4 8 4
lemma s6:M 1 16 2 0 0 0 0 1 0 14 0:=P rfl
abbrev l1:=my 2 16 8
lemma s9:M 3 30 1 0 14 0 46 1 0 0 4:=R rfl
abbrev l2:=O 0 (g cF b6) bT
abbrev l3:=L 1 l2 l2
abbrev l4:=c a8 a8
abbrev fJ:=L 0 l4 l4
abbrev l5:=H 2 (Z 3 0 0 (U (V (U a8))) fJ) (F 1 b8 b8)
abbrev l6:=B 2 l5 l5
abbrev l7:=A 5 (mz 5 15 3) (H 5 aE (H 5 aE iA))
abbrev l8:=B 5 l7 l7
lemma vF:M 15 30 5 32 18 0 70 1 0 0 0:=I 32 (d (b (b (d s1 (b s2 (d s3 (b s4 (N (V (U i2))))))) (a s5 (N (V (c l0 l0))))) (a (d (a s6 (N (V (my 2 16 16)))) (N (V (e l1 l1)))) (N (V (my 4 16 12))))) s9) (J 20 (J 8 (J 4 (d (a (a cG bV) jB) (N (U (V (c (mz 3 12 1) (my 3 12 4)))))) (N (U (V (D 2 l3 l3))))) (N (U (V (U (F 4 l6 l6)))))) (N (V (U (G 10 l8 l8)))))
lemma vG:M 15 5 5 0 10 32 11 1 0 2 0:=a (a kO (N (V eP))) (N (U (V (U j4))))
lemma vH:M 15 5 5 0 5 32 26 1 0 2 0:=a (a jK (N (V j6))) (N (U (V jL)))
abbrev l9:=h aP (Z 2 0 0 (U (V (U aC))) kQ)
abbrev mA:=Z 2 0 0 (U aV) aV
abbrev mB:=H 0 (G 1 l9 l9) (j mA (Y 3 0 0 mA (U cE)))
abbrev mC:=h aQ aM
abbrev fK:=my 3 5 0
abbrev mD:=e fK (c fK fK)
abbrev mE:=Z 0 0 0 (U mD) mD
abbrev mF:=H 0 c6 a3
lemma tD:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma tE:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
lemma tF:M 3 1 2 0 0 3 0 1 14 0 0:=Q rfl
lemma tG:M 3 1 2 0 0 3 0 1 14 1 0:=Q rfl
lemma vI:M 17 22 5 33 1 0 77 1 0 0 0:=I 11 (I 22 jT (K 15 (J 4 (J 3 (b (a bY i4) (N (U (V (f g7 aR))))) (N (U (V (U (i cC dK)))))) (N (V (U (F 2 mB mB))))) (N (V (U (D 10 (i (H 3 (B 1 mC mC) (C 3 a3 b1)) (j mE mE)) (E 10 cK (O 10 kB (F 6 (B 2 mF mF) (E 6 a3 (F 3 b1 b1))))))))))) (K 8 (b (J 3 (b (a (d tD tE) (b tF tG)) (N (U (V (U e0))))) (N (V (U dZ)))) (N (V (U d0)))) (N (V (U jV))))
abbrev mG:=f a2 a2
lemma vJ:M 17 5 5 0 10 33 16 1 0 2 0:=a (a (a a0 (N j3)) (N (V eP))) (N (U (V (U mG))))
lemma vK:M 17 5 5 0 5 33 33 1 0 2 0:=a (a j5 (N a2)) (N (U (V j7)))
lemma tH:M 2 19 1 0 0 0 18 1 0 0 0:=R rfl
lemma tI:M 2 19 1 0 0 0 18 1 0 0 1:=R rfl
lemma tJ:M 1 3 2 0 2 0 0 1 0 0 2:=P rfl
lemma tK:M 1 9 2 0 0 0 0 1 0 19 0:=P rfl
lemma tM:M 1 2 2 0 0 0 0 1 0 28 0:=P rfl
lemma tN:M 1 2 2 0 0 0 0 1 0 30 0:=P rfl
lemma tO:M 1 2 2 0 0 0 0 1 0 32 0:=P rfl
lemma tP:M 1 2 2 0 0 0 0 1 0 34 0:=P rfl
lemma tQ:M 1 3 3 0 3 0 0 1 0 36 0:=P rfl
abbrev fL:=e aB aB
abbrev mH:=c d6 d6
abbrev mI:=H 5 (e mH mH) (O 5 bG iF)
lemma tS:M 2 1 2 0 0 2 0 1 11 0 0:=Q rfl
lemma tT:M 2 1 2 0 0 2 0 1 11 1 0:=Q rfl
abbrev mJ:=mz 2 12 1
abbrev mK:=f j0 d4
abbrev mL:=G 3 mK mK
abbrev mM:=G 6 mL mL
abbrev mN:=h aA aM
abbrev mO:=i mN mN
abbrev mP:=f mO mO
abbrev mQ:=c mP mP
abbrev mR:=j mQ mQ
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma tU:M 19 39 1 0 28 0 207 1 0 0 4:=R rfl
lemma vL:M 19 39 5 34 34 0 173 1 0 0 0:=d (I 24 (I 10 (b (d tH (d tI (b (b (a tJ (N (V i5))) (N (V aE))) (N (V aO))))) (b (d (a tK (N (V (my 2 9 9)))) (N (V a6))) (d (b (d (a tM (N aF)) (N (U (V (U aC))))) (b (d (a tN (N aF)) (N (U (V (U aC))))) (b (d (a tO (N aF)) (N (U (V (U aC))))) (b (d (a tP (N aF)) (N (U (V (U aC))))) (a tQ (N a8)))))) (N (V (U (my 2 11 6))))))) (J 5 (J 5 (b (d (a d9 cP) (N (U (V (U fL))))) (N (V (U (c dV dV))))) (N (V (U mI)))) (N (V (U (f mI (c bX bX))))))) (b (J 24 (d (a bQ (a eK (a (b tS tT) (a eL (a lH lI))))) (N (U (V (U (e mJ mJ)))))) (N (V (U (A 12 mM mM))))) (N (V (U (i mR mR)))))) tU
lemma vM:M 19 5 5 0 10 34 21 1 0 2 0:=a (a (a a0 (N bC)) (N (U (V (U fD))))) (N (U (V (U mG))))
abbrev mS:=my 5 8 0
abbrev mT:=my 5 10 10
lemma vN:M 19 5 5 0 5 34 40 1 0 2 0:=d (a (a eQ (N (U (V (U (c mS mS)))))) (N (U (V (U (c mT mT)))))) (N (U (V (U (c (my 5 19 11) (H 0 dQ (f fH fH)))))))
abbrev mU:=c cV (H 0 aE (c (mz 5 8 5) (my 5 8 8)))
abbrev mV:=my 5 20 13
abbrev mW:=c mV mV
abbrev mX:=c mW mW
lemma vO:M 10 39 5 5 63 0 208 1 2 0 0:=J 5 (b (b (d (b eS (N (U (V (my 2 10 9))))) (N (U (V (Z 3 0 0 (U (V (U aL))) (f fJ fJ)))))) (N (U (V (U (e mU mU)))))) (N (U (V (U (e cO cO)))))) (N (V (U (g (D 5 fI (H 5 aJ (E 5 aB h9))) (e mX mX)))))
abbrev mY:=my 4 10 5
abbrev mZ:=X 30 5 0 (V (G 5 (Y 5 0 0 (Z 2 0 0 (U fL) fL) (U jR)) d5)) (O 0 a4 (i eV eV))
lemma vP:M 10 39 5 15 53 0 124 1 2 0 0:=J 10 (J 5 (b (b kC (N (U (V aT)))) (N (U (V (U (e eW eW)))))) (N (U (V (U (X 25 0 5 kY (V (X 25 5 0 (V (F 5 (c mY mY) lY)) (j bX bX))))))))) (N (V (U (A 10 (my 10 20 13) (D 5 mZ mZ)))))


theorem initial0 : SwapGrowth.M 8 21 12 40 40 0 5 := by
  suffices p : Masked.Aug Masked.firstMask 12 21 8 40 5 0 40 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t0

theorem side0 : SwapGrowth.J 8 4 12 0 9 40 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 12 4 8 0 12 40 9 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t1

theorem specialSide0 : SwapGrowth.J 8 4 12 0 21 40 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 12 4 8 0 4 40 21 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t2

theorem strip0 : SwapGrowth.L 8 21 4 4 47 0 41 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 4 21 8 4 41 0 47 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t3

theorem specialStrip0 : SwapGrowth.L 8 21 4 12 20 0 33 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 4 21 8 12 33 0 20 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t4

theorem tile0 : SwapGrowth.I 8 4 4 0 8 4 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 12 4 8 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t5

theorem tileSide0 : SwapGrowth.I 8 4 4 0 12 4 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 4 4 12 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t6

theorem tileStrip0 : SwapGrowth.I 8 4 4 0 4 12 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 12 12 4 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t7

theorem tileBoth0 : SwapGrowth.I 8 4 4 0 8 12 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 4 12 8 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t8

theorem initial1 : SwapGrowth.M 8 23 14 42 70 0 9 := by
  suffices p : Masked.Aug Masked.firstMask 14 23 8 42 9 0 70 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t9

theorem side1 : SwapGrowth.J 8 4 14 0 13 42 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 14 4 8 0 12 42 13 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uA

theorem specialSide1 : SwapGrowth.J 8 4 14 0 27 42 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 14 4 8 0 4 42 27 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uB

theorem strip1 : SwapGrowth.L 8 23 4 4 51 0 47 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 4 23 8 4 47 0 51 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uC

theorem specialStrip1 : SwapGrowth.L 8 23 4 12 22 0 39 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 4 23 8 12 39 0 22 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uD

theorem tile1 : SwapGrowth.I 8 4 4 0 8 4 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 12 4 8 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t5

theorem tileSide1 : SwapGrowth.I 8 4 4 0 12 4 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 4 4 12 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t6

theorem tileStrip1 : SwapGrowth.I 8 4 4 0 4 12 12 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 12 12 4 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t7

theorem tileBoth1 : SwapGrowth.I 8 4 4 0 8 12 4 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 4 4 8 0 4 12 8 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact t8

theorem initial2 : SwapGrowth.M 5 21 11 25 27 0 7 := by
  suffices p : Masked.Aug Masked.firstMask 11 21 5 25 7 0 27 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uE

theorem side2 : SwapGrowth.J 5 5 11 0 6 25 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 5 5 0 10 25 6 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uF

theorem specialSide2 : SwapGrowth.J 5 5 11 0 17 25 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 5 5 0 5 25 17 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uG

theorem strip2 : SwapGrowth.L 5 21 10 5 118 0 27 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 21 5 5 27 0 118 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uH

theorem specialStrip2 : SwapGrowth.L 5 21 10 15 70 0 17 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 21 5 15 17 0 70 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uI

theorem tile2 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide2 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip2 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth2 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial3 : SwapGrowth.M 5 23 13 26 55 0 10 := by
  suffices p : Masked.Aug Masked.firstMask 13 23 5 26 10 0 55 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uN

theorem side3 : SwapGrowth.J 5 5 13 0 11 26 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 5 5 0 10 26 11 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uO

theorem specialSide3 : SwapGrowth.J 5 5 13 0 24 26 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 5 5 0 5 26 24 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uP

theorem strip3 : SwapGrowth.L 5 23 10 5 128 0 31 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 23 5 5 31 0 128 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uQ

theorem specialStrip3 : SwapGrowth.L 5 23 10 15 76 0 21 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 23 5 15 21 0 76 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uR

theorem tile3 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide3 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip3 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth3 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial4 : SwapGrowth.M 5 30 15 27 103 0 23 := by
  suffices p : Masked.Aug Masked.firstMask 15 30 5 27 23 0 103 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uS

theorem side4 : SwapGrowth.J 5 5 15 0 16 27 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 5 5 0 10 27 16 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uT

theorem specialSide4 : SwapGrowth.J 5 5 15 0 31 27 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 5 5 0 5 27 31 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uU

theorem strip4 : SwapGrowth.L 5 30 10 5 163 0 45 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 30 5 5 45 0 163 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uV

theorem specialStrip4 : SwapGrowth.L 5 30 10 15 97 0 35 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 30 5 15 35 0 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uW

theorem tile4 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide4 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip4 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth4 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial5 : SwapGrowth.M 5 22 17 28 102 0 6 := by
  suffices p : Masked.Aug Masked.firstMask 17 22 5 28 6 0 102 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uX

theorem side5 : SwapGrowth.J 5 5 17 0 21 28 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 5 5 0 10 28 21 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uY

theorem specialSide5 : SwapGrowth.J 5 5 17 0 38 28 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 5 5 0 5 28 38 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uZ

theorem strip5 : SwapGrowth.L 5 22 10 5 123 0 29 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 22 5 5 29 0 123 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u0

theorem specialStrip5 : SwapGrowth.L 5 22 10 15 73 0 19 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 22 5 15 19 0 73 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u1

theorem tile5 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide5 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip5 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth5 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial6 : SwapGrowth.M 5 19 9 24 3 0 4 := by
  suffices p : Masked.Aug Masked.firstMask 9 19 5 24 4 0 3 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u2

theorem side6 : SwapGrowth.J 5 5 9 0 1 24 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 5 5 0 10 24 1 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u3

theorem specialSide6 : SwapGrowth.J 5 5 9 0 10 24 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 5 5 0 5 24 10 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u4

theorem strip6 : SwapGrowth.L 5 19 10 5 108 0 23 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 19 5 5 23 0 108 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u5

theorem specialStrip6 : SwapGrowth.L 5 19 10 15 64 0 13 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 19 5 15 13 0 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u6

theorem tile6 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide6 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip6 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth6 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial7 : SwapGrowth.M 5 21 11 30 3 0 2 := by
  suffices p : Masked.Aug Masked.firstMask 11 21 5 30 2 0 3 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u7

theorem side7 : SwapGrowth.J 5 5 11 0 1 30 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 5 5 0 10 30 1 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u8

theorem specialSide7 : SwapGrowth.J 5 5 11 0 12 30 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 5 5 0 5 30 12 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u9

theorem strip7 : SwapGrowth.L 5 21 10 5 118 0 27 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 21 5 5 27 0 118 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uH

theorem specialStrip7 : SwapGrowth.L 5 21 10 15 70 0 17 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 21 5 15 17 0 70 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uI

theorem tile7 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide7 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip7 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth7 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial8 : SwapGrowth.M 5 33 23 36 219 0 20 := by
  suffices p : Masked.Aug Masked.firstMask 23 33 5 36 20 0 219 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vA

theorem side8 : SwapGrowth.J 5 5 23 0 31 36 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 23 5 5 0 10 36 31 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vB

theorem specialSide8 : SwapGrowth.J 5 5 23 0 54 36 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 23 5 5 0 5 36 54 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vC

theorem strip8 : SwapGrowth.L 5 33 10 5 178 0 51 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 33 5 5 51 0 178 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vD

theorem specialStrip8 : SwapGrowth.L 5 33 10 15 106 0 41 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 33 5 15 41 0 106 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vE

theorem tile8 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide8 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip8 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth8 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial9 : SwapGrowth.M 5 30 15 32 70 0 18 := by
  suffices p : Masked.Aug Masked.firstMask 15 30 5 32 18 0 70 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vF

theorem side9 : SwapGrowth.J 5 5 15 0 11 32 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 5 5 0 10 32 11 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vG

theorem specialSide9 : SwapGrowth.J 5 5 15 0 26 32 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 5 5 0 5 32 26 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vH

theorem strip9 : SwapGrowth.L 5 30 10 5 163 0 45 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 30 5 5 45 0 163 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uV

theorem specialStrip9 : SwapGrowth.L 5 30 10 15 97 0 35 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 30 5 15 35 0 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uW

theorem tile9 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide9 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip9 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth9 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial10 : SwapGrowth.M 5 22 17 33 77 0 1 := by
  suffices p : Masked.Aug Masked.firstMask 17 22 5 33 1 0 77 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vI

theorem side10 : SwapGrowth.J 5 5 17 0 16 33 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 5 5 0 10 33 16 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vJ

theorem specialSide10 : SwapGrowth.J 5 5 17 0 33 33 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 5 5 0 5 33 33 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vK

theorem strip10 : SwapGrowth.L 5 22 10 5 123 0 29 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 22 5 5 29 0 123 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u0

theorem specialStrip10 : SwapGrowth.L 5 22 10 15 73 0 19 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 22 5 15 19 0 73 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact u1

theorem tile10 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide10 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip10 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth10 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

theorem initial11 : SwapGrowth.M 5 39 19 34 173 0 34 := by
  suffices p : Masked.Aug Masked.firstMask 19 39 5 34 34 0 173 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vL

theorem side11 : SwapGrowth.J 5 5 19 0 21 34 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 5 5 0 10 34 21 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vM

theorem specialSide11 : SwapGrowth.J 5 5 19 0 40 34 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 5 5 0 5 34 40 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vN

theorem strip11 : SwapGrowth.L 5 39 10 5 208 0 63 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 39 5 5 63 0 208 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vO

theorem specialStrip11 : SwapGrowth.L 5 39 10 15 124 0 53 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 10 39 5 15 53 0 124 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vP

theorem tile11 : SwapGrowth.I 5 5 10 0 25 5 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 5 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uJ

theorem tileSide11 : SwapGrowth.I 5 5 10 0 35 5 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 5 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uK

theorem tileStrip11 : SwapGrowth.I 5 5 10 0 15 15 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 10 15 15 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uL

theorem tileBoth11 : SwapGrowth.I 5 5 10 0 25 15 5 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 10 5 5 0 5 15 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uM

end CriticalTensor.GapTransfers.SeedsCycle29

/- # Initial blocks for the two cyclic reductions

The even-height case uses steps of four. In the odd case use
two steps of five in the middle for each step of ten on the end.
Each special last strip raises the rate by two in the odd case.
The two starting rates account for the two possible parities.
-/

namespace CriticalTensor.GapTransfers.CyclicSeeds29

open SeedsCycle29

private theorem price_change {B C t p q h a r T s l e : ℕ}
    (hb : 2≤B) (rate : p=s+l*e) (eq : 2*T+2*p+t+2*q=B)
    (cost : (B+t)*C+4*s=2*(a+r)+2*s*B+6) :
    (B-T-p)*C-p*(B-2)-3-(r+l*(e*h))=
      a+q*1*C-l*e*(h+B-2) := by
  have diff : (B-T-p)*C+l*e*(h+B-2)=
      p*(B-2)+3+(r+l*(e*h))+(a+q*1*C) := by
    have diff₁ := congrArg (·*C) (show 2*(B-T-p)=B+t+2*q by omega)
    have diff₂ := congrArg (p*·) (Nat.sub_add_cancel hb)
    have diff₃ := congrArg (l*e*·) (show h+B-2+2=h+B by omega)
    have diff₄ := congrArg (·*B) rate
    nlinarith only [cost,diff₁,diff₂,diff₃,diff₄,rate]
  omega

def Even (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 5≤p → 4*p+10≤X → 2*T+2*p+7+2*q=X+3 →
    (q=0 ∨ 8*q+29≤X) → 4*((X-8)/2)≤8*T+1 →
    CyclicHead (X+3) X p T 2 2 8

def Odd (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 5≤p → p%2=1 → 6*p≤X+1 → 2*T+2*p+5+2*q=X+2 →
    (q=0 ∨ 8*q+29≤X) → 2*((X-5)/2)≤5*T+1 →
    CyclicHead (X+2) X p T 1 1 5

def Five (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 6≤p → p%2=0 → 10*p≤X+2 → 2*T+2*p+5+2*q=X+2 →
    (q=0 ∨ 8*q+29≤X) → 2*((X-5)/2)≤5*T+1 →
    CyclicHead (X+2) X p T 1 1 5

private theorem branch0 (k : ℕ) : Even (30+4*k) := by
  intro p q T hp low eq steps room
  let l := (p-5)/1
  have rate : p=5+l*1 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial0 side0 specialSide0
    strip0 specialStrip0 tile0 tileSide0 tileStrip0 tileBoth0
    (3+1*k) q (5+1*k) l (by omega) (by omega) (by omega)
  have cost : ((33+4*k)+7)*(32+4*k)+4*5 =
      2*((40+(3+1*k)*9+(5+1*k)*(47+(3+1*k)*8))+(40+(5+1*k)*4))+2*5*(33+4*k)+6 := by ring
  have price := price_change (q:=q) (h:=8) (T:=T) (by omega) rate (by omega) cost
  rw [show 21+(3+1*k)*4=(33+4*k) by omega,show 12+(5+1*k)*4=(32+4*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (30+4*k)+3=(33+4*k) by omega,show (30+4*k)+2=(32+4*k) by omega,
    show p*8-2+2*(((30+4*k)-8)/2)=(40+(5+1*k)*4)+l*(1*8) by omega,
    show 8*T+1-(2+2)*(((30+4*k)-8)/2)=5+(3+1*k)*12-q*1*8-(5+1*k)*4-l*(1*8) by omega]
  exact SwapGrowth.unswap grown

private theorem branch1 (k : ℕ) : Even (32+4*k) := by
  intro p q T hp low eq steps room
  let l := (p-5)/1
  have rate : p=5+l*1 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial1 side1 specialSide1
    strip1 specialStrip1 tile1 tileSide1 tileStrip1 tileBoth1
    (3+1*k) q (5+1*k) l (by omega) (by omega) (by omega)
  have cost : ((35+4*k)+7)*(34+4*k)+4*5 =
      2*((70+(3+1*k)*13+(5+1*k)*(51+(3+1*k)*8))+(42+(5+1*k)*4))+2*5*(35+4*k)+6 := by ring
  have price := price_change (q:=q) (h:=8) (T:=T) (by omega) rate (by omega) cost
  rw [show 23+(3+1*k)*4=(35+4*k) by omega,show 14+(5+1*k)*4=(34+4*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (32+4*k)+3=(35+4*k) by omega,show (32+4*k)+2=(34+4*k) by omega,
    show p*8-2+2*(((32+4*k)-8)/2)=(42+(5+1*k)*4)+l*(1*8) by omega,
    show 8*T+1-(2+2)*(((32+4*k)-8)/2)=9+(3+1*k)*12-q*1*8-(5+1*k)*4-l*(1*8) by omega]
  exact SwapGrowth.unswap grown

private theorem branch2 (k : ℕ) : Odd (29+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial2 side2 specialSide2
    strip2 specialStrip2 tile2 tileSide2 tileStrip2 tileBoth2
    (2+2*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((31+10*k)+5)*(31+10*k)+4*5 =
      2*((27+(2+2*k)*6+(2+1*k)*(118+(2+2*k)*25))+(25+(2+1*k)*5))+2*5*(31+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 21+(2+2*k)*5=(31+10*k) by omega,show 11+(2+1*k)*10=(31+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (29+10*k)+2=(31+10*k) by omega,
    show p*5-2+1*(((29+10*k)-5)/2)=(25+(2+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((29+10*k)-5)/2)=7+(2+2*k)*10-q*1*5-(2+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch3 (k : ℕ) : Odd (31+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial3 side3 specialSide3
    strip3 specialStrip3 tile3 tileSide3 tileStrip3 tileBoth3
    (2+2*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((33+10*k)+5)*(33+10*k)+4*5 =
      2*((55+(2+2*k)*11+(2+1*k)*(128+(2+2*k)*25))+(26+(2+1*k)*5))+2*5*(33+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 23+(2+2*k)*5=(33+10*k) by omega,show 13+(2+1*k)*10=(33+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (31+10*k)+2=(33+10*k) by omega,
    show p*5-2+1*(((31+10*k)-5)/2)=(26+(2+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((31+10*k)-5)/2)=10+(2+2*k)*10-q*1*5-(2+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch4 (k : ℕ) : Odd (33+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial4 side4 specialSide4
    strip4 specialStrip4 tile4 tileSide4 tileStrip4 tileBoth4
    (1+2*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((35+10*k)+5)*(35+10*k)+4*5 =
      2*((103+(1+2*k)*16+(2+1*k)*(163+(1+2*k)*25))+(27+(2+1*k)*5))+2*5*(35+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 30+(1+2*k)*5=(35+10*k) by omega,show 15+(2+1*k)*10=(35+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (33+10*k)+2=(35+10*k) by omega,
    show p*5-2+1*(((33+10*k)-5)/2)=(27+(2+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((33+10*k)-5)/2)=23+(1+2*k)*10-q*1*5-(2+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch5 (k : ℕ) : Odd (35+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial5 side5 specialSide5
    strip5 specialStrip5 tile5 tileSide5 tileStrip5 tileBoth5
    (3+2*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((37+10*k)+5)*(37+10*k)+4*5 =
      2*((102+(3+2*k)*21+(2+1*k)*(123+(3+2*k)*25))+(28+(2+1*k)*5))+2*5*(37+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 22+(3+2*k)*5=(37+10*k) by omega,show 17+(2+1*k)*10=(37+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (35+10*k)+2=(37+10*k) by omega,
    show p*5-2+1*(((35+10*k)-5)/2)=(28+(2+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((35+10*k)-5)/2)=6+(3+2*k)*10-q*1*5-(2+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch6 (k : ℕ) : Odd (37+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial6 side6 specialSide6
    strip6 specialStrip6 tile6 tileSide6 tileStrip6 tileBoth6
    (4+2*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((39+10*k)+5)*(39+10*k)+4*5 =
      2*((3+(4+2*k)*1+(3+1*k)*(108+(4+2*k)*25))+(24+(3+1*k)*5))+2*5*(39+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 19+(4+2*k)*5=(39+10*k) by omega,show 9+(3+1*k)*10=(39+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (37+10*k)+2=(39+10*k) by omega,
    show p*5-2+1*(((37+10*k)-5)/2)=(24+(3+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((37+10*k)-5)/2)=4+(4+2*k)*10-q*1*5-(3+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch7 (k : ℕ) : Five (39+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial7 side7 specialSide7
    strip7 specialStrip7 tile7 tileSide7 tileStrip7 tileBoth7
    (4+2*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((41+10*k)+5)*(41+10*k)+4*6 =
      2*((3+(4+2*k)*1+(3+1*k)*(118+(4+2*k)*25))+(30+(3+1*k)*5))+2*6*(41+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 21+(4+2*k)*5=(41+10*k) by omega,show 11+(3+1*k)*10=(41+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (39+10*k)+2=(41+10*k) by omega,
    show p*5-2+1*(((39+10*k)-5)/2)=(30+(3+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((39+10*k)-5)/2)=2+(4+2*k)*10-q*1*5-(3+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch8 (k : ℕ) : Five (41+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial8 side8 specialSide8
    strip8 specialStrip8 tile8 tileSide8 tileStrip8 tileBoth8
    (2+2*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((43+10*k)+5)*(43+10*k)+4*6 =
      2*((219+(2+2*k)*31+(2+1*k)*(178+(2+2*k)*25))+(36+(2+1*k)*5))+2*6*(43+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 33+(2+2*k)*5=(43+10*k) by omega,show 23+(2+1*k)*10=(43+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (41+10*k)+2=(43+10*k) by omega,
    show p*5-2+1*(((41+10*k)-5)/2)=(36+(2+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((41+10*k)-5)/2)=20+(2+2*k)*10-q*1*5-(2+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch9 (k : ℕ) : Five (43+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial9 side9 specialSide9
    strip9 specialStrip9 tile9 tileSide9 tileStrip9 tileBoth9
    (3+2*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((45+10*k)+5)*(45+10*k)+4*6 =
      2*((70+(3+2*k)*11+(3+1*k)*(163+(3+2*k)*25))+(32+(3+1*k)*5))+2*6*(45+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 30+(3+2*k)*5=(45+10*k) by omega,show 15+(3+1*k)*10=(45+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (43+10*k)+2=(45+10*k) by omega,
    show p*5-2+1*(((43+10*k)-5)/2)=(32+(3+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((43+10*k)-5)/2)=18+(3+2*k)*10-q*1*5-(3+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch10 (k : ℕ) : Five (45+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial10 side10 specialSide10
    strip10 specialStrip10 tile10 tileSide10 tileStrip10 tileBoth10
    (5+2*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((47+10*k)+5)*(47+10*k)+4*6 =
      2*((77+(5+2*k)*16+(3+1*k)*(123+(5+2*k)*25))+(33+(3+1*k)*5))+2*6*(47+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 22+(5+2*k)*5=(47+10*k) by omega,show 17+(3+1*k)*10=(47+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (45+10*k)+2=(47+10*k) by omega,
    show p*5-2+1*(((45+10*k)-5)/2)=(33+(3+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((45+10*k)-5)/2)=1+(5+2*k)*10-q*1*5-(3+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

private theorem branch11 (k : ℕ) : Five (47+10*k) := by
  intro p q T hp parity low eq steps room
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial11 side11 specialSide11
    strip11 specialStrip11 tile11 tileSide11 tileStrip11 tileBoth11
    (2+2*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((49+10*k)+5)*(49+10*k)+4*6 =
      2*((173+(2+2*k)*21+(3+1*k)*(208+(2+2*k)*25))+(34+(3+1*k)*5))+2*6*(49+10*k)+6 := by ring
  have price := price_change (q:=q) (h:=5) (T:=T) (by omega) rate (by omega) cost
  rw [show 39+(2+2*k)*5=(49+10*k) by omega,show 19+(3+1*k)*10=(49+10*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (47+10*k)+2=(49+10*k) by omega,
    show p*5-2+1*(((47+10*k)-5)/2)=(34+(3+1*k)*5)+l*(2*5) by omega,
    show 5*T+1-(1+1)*(((47+10*k)-5)/2)=34+(2+2*k)*10-q*1*5-(3+1*k)*5-l*(2*5) by omega]
  exact SwapGrowth.unswap grown

theorem coverEven {X : ℕ} (lo : 30≤X) (par : X%2=0) : Even X := by
  let k := (X-30)/4
  have choices : X=30+4*k ∨ X=32+4*k := by
    dsimp only [k]
    omega
  rcases choices with e|e
  · rw [e]
    exact branch0 k
  · rw [e]
    exact branch1 k

theorem coverOdd {X : ℕ} (lo : 29≤X) (par : X%2=1) : Odd X := by
  let k := (X-29)/10
  have choices : X=29+10*k ∨ X=31+10*k ∨ X=33+10*k ∨ X=35+10*k ∨ X=37+10*k := by
    dsimp only [k]
    omega
  rcases choices with e|e|e|e|e
  · rw [e]
    exact branch2 k
  · rw [e]
    exact branch3 k
  · rw [e]
    exact branch4 k
  · rw [e]
    exact branch5 k
  · rw [e]
    exact branch6 k

theorem coverFive {X : ℕ} (lo : 39≤X) (par : X%2=1) : Five X := by
  let k := (X-39)/10
  have choices : X=39+10*k ∨ X=41+10*k ∨ X=43+10*k ∨ X=45+10*k ∨ X=47+10*k := by
    dsimp only [k]
    omega
  rcases choices with e|e|e|e|e
  · rw [e]
    exact branch7 k
  · rw [e]
    exact branch8 k
  · rw [e]
    exact branch9 k
  · rw [e]
    exact branch10 k
  · rw [e]
    exact branch11 k

end CriticalTensor.GapTransfers.CyclicSeeds29

/- # Uniform odd-shift interpolation using three or five exterior panels

Write d = zx + p with z = 1 or 2. If 5 ≤ p ≤ x/2 then the middle
axis has room for the complete reduced width. Five or eight positions
suffice for the short block, independent of the shifted side x.
-/

namespace CriticalTensor.GapTransfers

open CyclicSeeds29

theorem cyclic_full_span {d x y : ℕ} (region : CyclicRegion d x)
    (area : x*y+5*d=4*d*d+2) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  rcases region with ⟨odd,⟨hp,wide⟩|⟨hp,wide⟩⟩
  · refine of_cyclic_core (by omega) odd (by omega) area
      (cyclic_full_core odd hp wide area ?_ ?_)
    · intro p X q T rate _ par lo _ eq steps room
      exact coverEven (by omega) par p q T rate (by omega) eq steps room
    intro p X q T rate rem par lo _ eq steps room
    exact coverOdd (by omega) par p q T rate rem lo eq steps room
  refine of_cyclic_five (by omega) odd (by omega) area
    (cyclic_five_full_core odd hp wide area ?_ ?_)
  · intro p X q T rate _ par lo _ eq steps room
    exact coverEven (by omega) par p q T rate (by omega) eq steps room
  intro p X q T rate rem par lo _ eq steps room
  exact coverFive (by omega) par p q T rate rem lo eq steps room

end CriticalTensor.GapTransfers

/- # Five remaining starts through first dimension 68 -/

namespace Window68.Trees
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
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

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
abbrev a:=@B 0
abbrev b:=@A 0
abbrev c:=@C 0
abbrev d:=@D 0
abbrev e:=@A 1
abbrev f:=@E 0
abbrev g:=@F 0
abbrev h:=@C 3
abbrev i:=@A 2
abbrev j:=@A 3
abbrev k:=@G 0
abbrev l:=@C 2
abbrev m:=@H 0
abbrev n:=@F 3
abbrev o:=@B 9
abbrev p:=@C 1
abbrev q:=@B 3
abbrev r:=@D 1
abbrev s:=@C 5
abbrev t:=@E 3
abbrev u:=@E 2
abbrev v:=@C 4
abbrev w:=@C 9
abbrev x:=@O 0
abbrev y:=@B 5
abbrev z:=@L 0
abbrev W:=@S 0

abbrev e2:=mz 4 4 3
abbrev QD:=a e2 e2
abbrev e3:=d QD QD
abbrev Ar:=Z 4 0 0 (U (V (U e2))) (V e3)
abbrev QE:=z Ar Ar
abbrev aT:=mr 2 3
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev a4:=f aC aC
abbrev QF:=my 2 5 4
abbrev j6:=mz 2 2 2
abbrev dO:=X 0 0 0 j6 (V j6)
abbrev aE:=mz 2 3 1
abbrev bI:=d aE aE
abbrev gU:=W dO bI
abbrev QG:=d QF gU
abbrev dP:=mz 4 4 1
abbrev gV:=a dP dP
abbrev o9:=my 3 4 3
abbrev QH:=a o9 o9
abbrev e4:=z QH QH
abbrev gW:=mz 4 10 1
abbrev a5:=m dO aC
abbrev QI:=my 2 5 0
abbrev j7:=b a5 (d QI QI)
abbrev j8:=d j7 j7
abbrev j9:=a gW j8
abbrev QJ:=e (b QE QE) (b (x (d (m aT a4) QG) (Z 12 0 0 (U (V (U gV))) (V (U e4)))) (g gW (d gW j9)))
abbrev pA:=my 3 33 19
abbrev kA:=a (mz 3 5 3) (my 3 5 5)
abbrev aK:=b a4 a4
abbrev aB:=k aC aK
abbrev As:=b kA aB
abbrev aO:=b aK aK
abbrev aA:=k aC aO
abbrev QK:=b As aA
abbrev QL:=my 6 16 7
abbrev cC:=my 2 8 4
abbrev At:=d cC cC
abbrev e5:=my 2 4 2
abbrev Au:=d e5 e5
abbrev bJ:=b Au a5
abbrev bC:=b At bJ
abbrev bK:=c bC bC
abbrev aD:=c bC bK
abbrev bD:=my 2 6 3
abbrev gX:=mz 2 6 1
abbrev aZ:=d gX gX
abbrev dQ:=g bD aZ
abbrev Av:=d dQ dQ
abbrev Aw:=f Av Av
abbrev QM:=b Aw Aw
abbrev kB:=my 3 17 12
abbrev kC:=my 3 17 10
abbrev aP:=x aE aC
abbrev QN:=r aT aT
abbrev kD:=F 2 aT QN
abbrev pB:=G 3 aC kD
abbrev pC:=H 3 aE pB
abbrev e6:=j aP pC
abbrev pD:=j aK e6
abbrev QO:=D 3 kB (D 3 kC pD)
abbrev pE:=n (g pA (g pA (d pA QK))) (q (b (a QL QL) aD) (j QM (n kB (n kB QO))))
abbrev QP:=h (r QJ QJ) pE
abbrev dR:=mz 2 2 1
abbrev pF:=mz 2 4 1
abbrev bX:=d pF pF
abbrev kE:=Z 2 0 0 (U (V (U dR))) bX
abbrev Ax:=d kE kE
abbrev QQ:=f Ax Ax
abbrev QR:=b QQ QQ
abbrev Ay:=mr 4 4
abbrev bY:=d pF e5
abbrev QS:=my 2 4 1
abbrev bL:=z bY (d QS QS)
abbrev QT:=my 2 4 4
abbrev Az:=g QT a4
abbrev QU:=m Ay (z bL Az)
abbrev aG:=mz 2 9 1
abbrev c5:=c bJ bJ
abbrev cD:=g aG c5
abbrev QV:=a cD cD
abbrev QW:=i (a QR QR) (b (L 1 QU QU) QV)
abbrev QX:=mz 8 8 2
abbrev QY:=a QX QX
abbrev AA:=my 2 8 6
abbrev QZ:=mr 3 8
abbrev kF:=my 3 8 3
abbrev Q0:=a QZ kF
abbrev aU:=mz 2 5 1
abbrev bE:=g aU a5
abbrev bM:=g aU bE
abbrev AB:=my 3 4 1
abbrev e7:=a AB AB
abbrev pG:=k e7 bM
abbrev Q1:=mz 8 9 2
abbrev Q2:=a Q1 Q1
abbrev Q3:=b (e QY (f (F 1 AA Q0) (f bM bM))) (k (f pG pG) Q2)
abbrev Q4:=mz 4 8 1
abbrev e8:=a Q4 Q4
abbrev a6:=m aE aP
abbrev bZ:=f a6 a6
abbrev gY:=k e7 bZ
abbrev AC:=mz 4 9 1
abbrev dS:=a AC AC
abbrev AD:=b (b e8 gY) (b pG dS)
abbrev pH:=mz 2 8 1
abbrev aN:=d pH pH
abbrev bN:=mr 2 4
abbrev gZ:=d bN pF
abbrev cE:=d aU aU
abbrev cF:=W gZ cE
abbrev g0:=T 1 aN cF
abbrev dT:=W bX cE
abbrev bF:=T 0 aN dT
abbrev e9:=b g0 bF
abbrev Q5:=F 2 e9 (r e9 e9)
abbrev kG:=my 2 35 28
abbrev aL:=d aG aG
abbrev bO:=W aL aL
abbrev aQ:=b bF bO
abbrev Q6:=g kG (d kG aQ)
abbrev Q7:=my 3 35 7
abbrev AE:=mz 4 8 2
abbrev g1:=a AE AE
abbrev g2:=my 3 4 2
abbrev AF:=a g2 g2
abbrev Q8:=x bN AF
abbrev AG:=a (my 4 5 5) (mz 4 5 4)
abbrev AH:=b Q8 AG
abbrev fA:=a (mz 3 4 3) (my 3 4 4)
abbrev Q9:=g bN fA
abbrev Ra:=mz 4 5 2
abbrev AI:=a Ra Ra
abbrev kH:=b Q9 AI
abbrev Rb:=h (c Q6 Q6) (h (a Q7 Q7) (n aQ (i (e g1 AH) (e kH kH))))
abbrev AJ:=mz 17 69 8
abbrev a0:=mz 2 7 1
abbrev fB:=b aC Au
abbrev pI:=c fB fB
abbrev Rc:=m a0 (x a0 (c fB pI))
abbrev Rd:=mz 8 9 1
abbrev Re:=mz 8 17 1
abbrev pJ:=mz 5 35 2
abbrev dU:=a (mz 3 7 3) (my 3 7 7)
abbrev cG:=b dU aB
abbrev a7:=b cG aA
abbrev Rf:=b (b cG cG) a7
abbrev kI:=b aP aP
abbrev AK:=m aT kI
abbrev cH:=m aE a4
abbrev Rg:=b cH cH
abbrev b0:=b AK Rg
abbrev c6:=b (k aC kA) aB
abbrev fC:=d aT aE
abbrev aM:=k aC a4
abbrev cI:=m aE aM
abbrev pK:=k fC cI
abbrev AL:=i (b b0 c6) (i c6 (e pK pK))
abbrev Rh:=C 6 (b (b (k (g (my 2 8 7) Rc) (a Rd Rd)) (a Re Re)) (g kG (g kG (g kG (a (my 5 35 14) pJ))))) (C 6 Rf (h AL AL))
abbrev Ri:=B 6 AJ Rh
abbrev g3:=my 2 16 8
abbrev c7:=b (d g3 g3) bC
abbrev kJ:=c c7 c7
abbrev pL:=c kJ kJ
abbrev bP:=c c7 pL
abbrev Rj:=my 10 34 20
abbrev AM:=b bP (a Rj Rj)
abbrev Rk:=a AM AM
abbrev b1:=my 9 67 37
abbrev c8:=c c5 c5
abbrev pM:=f c8 c8
abbrev g4:=mr 2 9
abbrev AN:=r g4 g4
abbrev Rl:=l AN AN
abbrev Rm:=F 8 g4 (v Rl Rl)
abbrev Rn:=G 9 c8 Rm
abbrev dV:=b aO aO
abbrev aF:=k aC dV
abbrev Ro:=mz 6 34 3
abbrev AO:=c aF (a Ro Ro)
abbrev kK:=o b1 (b (A 9 pM Rn) AO)
abbrev AP:=o b1 kK
abbrev AQ:=o b1 (o b1 AP)
abbrev AR:=o b1 AQ
abbrev Rp:=D 9 (a Rk Rk) (F 9 b1 (D 9 b1 (o b1 AR)))
abbrev g5:=mz 2 33 1
abbrev fD:=g g5 c7
abbrev dW:=mr 2 8
abbrev kL:=mz 3 9 1
abbrev g6:=my 3 9 3
abbrev fE:=a kL g6
abbrev aJ:=mz 2 17 1
abbrev a1:=g aJ bC
abbrev Rq:=e fD (b (b (g dW At) fE) a1)
abbrev cJ:=c c7 kJ
abbrev kM:=a (mz 6 33 3) cJ
abbrev pN:=my 6 34 20
abbrev aV:=a (mz 3 8 3) (my 3 8 8)
abbrev AS:=i aV (k QN cI)
abbrev dX:=x aT aC
abbrev aW:=m aE a6
abbrev kN:=b dX aW
abbrev aR:=a (mz 3 9 3) (my 3 9 9)
abbrev dY:=b kN aR
abbrev Rr:=my 3 34 12
abbrev AT:=q pN (c (e AS dY) (a Rr Rr))
abbrev AU:=my 5 33 15
abbrev Rs:=a AU AU
abbrev Rt:=d AU (a Rs Rs)
abbrev AV:=d Rt Rt
abbrev pO:=my 5 17 8
abbrev AW:=a pO pO
abbrev kO:=a AW AW
abbrev pP:=d pO kO
abbrev Ru:=d pP pP
abbrev pQ:=a (mz 5 10 5) (my 5 10 10)
abbrev Rv:=a pQ pQ
abbrev pR:=d aB aB
abbrev Rw:=c pR pR
abbrev pS:=my 5 9 4
abbrev AX:=a pS pS
abbrev Rx:=d pS (a AX AX)
abbrev Ry:=f Rx Rx
abbrev kP:=b (d AV AV) (b (d Ru Ru) (z (a (c Rv Rv) (a (mz 10 10 10) (g aB Rw))) (d Ry Ry)))
abbrev pT:=E 5 (w Rp Rp) (c (d (y AM (h (r Rq Rq) (j kM AT))) kP) (d kP kP))
abbrev AY:=T 0 dO dO
abbrev bG:=c AY AY
abbrev b2:=f bG bG
abbrev AZ:=b b2 b2
abbrev Rz:=mr 2 2
abbrev bQ:=Z 2 0 0 (U (V (U dR))) dO
abbrev a2:=m Rz bQ
abbrev A0:=mz 4 7 1
abbrev pU:=a A0 A0
abbrev RA:=m a2 pU
abbrev RB:=e AZ (e b2 RA)
abbrev RC:=my 9 33 13
abbrev RD:=a RC RC
abbrev RE:=c (p RB RB) RD
abbrev RF:=B 2 RE RE
abbrev RG:=my 8 33 13
abbrev A1:=a RG RG
abbrev RH:=a A1 A1
abbrev A2:=L 3 aP kD
abbrev kQ:=O 3 a4 A2
abbrev RI:=my 3 33 21
abbrev RJ:=a RI RI
abbrev A3:=my 8 33 20
abbrev RK:=a A3 (a A3 A3)
abbrev RL:=my 17 33 13
abbrev RM:=a RL RL
abbrev aX:=W bI aZ
abbrev A4:=c aX aX
abbrev dZ:=c A4 A4
abbrev A5:=my 3 17 5
abbrev RN:=a A5 A5
abbrev A6:=mz 3 6 3
abbrev c9:=a A6 (my 3 6 6)
abbrev A7:=my 5 6 3
abbrev RO:=a A7 A7
abbrev RP:=f c9 RO
abbrev kR:=H 3 aE kD
abbrev A8:=H 3 aE kR
abbrev g7:=H 3 aE A8
abbrev pV:=n gX g7
abbrev pW:=t bZ (n gX pV)
abbrev RQ:=j RP pW
abbrev RR:=j (f dZ dZ) (h RN RQ)
abbrev RS:=t RM (c RR RD)
abbrev RT:=q RS RS
abbrev A9:=a AJ AJ
abbrev Ba:=mz 17 69 9
abbrev Bb:=a Ba Ba
abbrev RU:=my 2 34 7
abbrev RV:=my 2 17 2
abbrev RW:=my 2 3 0
abbrev cK:=b aC (d RW RW)
abbrev RX:=my 2 12 0
abbrev RY:=d RX RX
abbrev RZ:=b cK RY
abbrev R0:=b (d RV RV) RZ
abbrev R1:=n (b (d RU RU) R0) AL
abbrev Bc:=T 0 bX bX
abbrev a8:=b Bc aX
abbrev pX:=mz 2 18 1
abbrev dA:=d pX pX
abbrev aH:=b a8 dA
abbrev R2:=b (b a8 a8) aH
abbrev Bd:=mz 2 16 1
abbrev cL:=d Bd g3
abbrev g8:=d gX bD
abbrev pY:=mz 2 12 1
abbrev Be:=my 2 12 6
abbrev Bf:=d pY Be
abbrev pZ:=W g8 Bf
abbrev p0:=T 0 cL pZ
abbrev R3:=my 6 17 7
abbrev p1:=a R3 R3
abbrev R4:=a p1 p1
abbrev R5:=b R4 R4
abbrev Bg:=my 3 34 22
abbrev fF:=m aT aP
abbrev p2:=e fF fF
abbrev fG:=m aE cI
abbrev bR:=m aE fG
abbrev R6:=b p2 bR
abbrev Bh:=e R6 b0
abbrev d0:=my 2 4 3
abbrev dB:=r d0 a2
abbrev Bi:=d aW aW
abbrev g9:=a (mz 3 10 3) (my 3 10 10)
abbrev R7:=d g9 g9
abbrev Bj:=my 5 17 7
abbrev Bk:=a Bj Bj
abbrev R8:=g (b (m dB Bi) R7) (a Bk Bk)
abbrev Bl:=my 9 17 7
abbrev kS:=a Bl Bl
abbrev R9:=a kS kS
abbrev Bm:=d aH aH
abbrev Sa:=c Bm Bm
abbrev Sb:=mz 9 17 3
abbrev Sc:=a Sb Sb
abbrev Sd:=d fA fA
abbrev d1:=my 2 9 6
abbrev hA:=g d1 A4
abbrev Se:=mz 9 9 3
abbrev Sf:=a Se Se
abbrev Sg:=h (a Sa Sa) (j (a Sc Sc) (k (c (D 3 (my 4 9 6) (j Sd kQ)) (a hA hA)) (a Sf Sf)))
abbrev Bn:=m aT cH
abbrev Sh:=my 5 6 1
abbrev d2:=z bQ bQ
abbrev d3:=b d2 d2
abbrev Bo:=c d3 d3
abbrev Si:=my 6 16 8
abbrev p3:=x bN d2
abbrev Bp:=mz 4 5 1
abbrev fH:=a Bp Bp
abbrev p4:=e b2 (k p3 fH)
abbrev Sj:=my 4 17 7
abbrev Bq:=a Sj Sj
abbrev Sk:=my 3 33 22
abbrev Sl:=mz 3 33 2
abbrev Sm:=a Sk Sl
abbrev p5:=my 4 8 6
abbrev Sn:=a p5 p5
abbrev So:=X 12 0 0 (V dP) dP
abbrev Sp:=k bL So
abbrev Sq:=my 3 4 0
abbrev bH:=c a5 a5
abbrev Br:=k (a Sq Sq) bH
abbrev Sr:=d p5 (d Sp Br)
abbrev Ss:=x Sn (g Sn Sr)
abbrev Bs:=mz 4 8 3
abbrev Bt:=a Bs Bs
abbrev kT:=d Bt Bt
abbrev p6:=Z 12 0 0 (U (V (U dP))) kT
abbrev p7:=f bH bH
abbrev kU:=m aU p7
abbrev St:=c (m bY pU) kU
abbrev p8:=mz 9 9 4
abbrev Su:=a p8 p8
abbrev Sv:=c (e (a (b (f Bn (a Sh Sh)) Bo) (a Si Si)) (d p4 (d Bq Bq))) (g (g (my 2 33 22) Sm) (b (f Ss Ss) (f (d p6 p6) (a St Su))))
abbrev b3:=d Bd Bd
abbrev fI:=mr 2 5
abbrev p9:=r fI fI
abbrev kV:=T 2 bX p9
abbrev Sw:=T 2 aN kV
abbrev fJ:=a (mz 3 16 3) (my 3 16 16)
abbrev qA:=j aV e6
abbrev Sx:=my 10 16 6
abbrev cM:=c bK bK
abbrev aY:=c bC cM
abbrev Sy:=mz 16 20 6
abbrev Sz:=d dT dT
abbrev SA:=c Sz Sz
abbrev SB:=f SA SA
abbrev kW:=a (my 4 8 8) (mz 4 8 4)
abbrev kX:=g bN bY
abbrev Bu:=mz 4 6 2
abbrev qB:=a Bu Bu
abbrev Bv:=e kW (k kX qB)
abbrev SC:=my 5 17 5
abbrev Bw:=a SC SC
abbrev SD:=e SB (c Bv Bw)
abbrev fK:=c cM cM
abbrev SE:=my 16 17 5
abbrev SF:=my 8 17 5
abbrev Bx:=a SF SF
abbrev SG:=my 4 17 5
abbrev SH:=b bK (a SG SG)
abbrev kY:=d bN e5
abbrev hB:=W kY bY
abbrev By:=mz 2 10 1
abbrev cN:=my 2 10 5
abbrev bS:=d By cN
abbrev SI:=b hB bS
abbrev qC:=T 1 cL SI
abbrev Bz:=d Rz dR
abbrev SJ:=Z 1 0 1 (V (U dR)) (U Bz)
abbrev hC:=b SJ aZ
abbrev b4:=T 1 aN hC
abbrev aS:=d aJ aJ
abbrev qD:=b b4 aS
abbrev BA:=p qD qD
abbrev SK:=t (b fK (a SE SE)) (h (b cM Bx) (h SH (l qC BA)))
abbrev hD:=d d0 bY
abbrev BB:=mz 4 11 1
abbrev kZ:=a BB BB
abbrev SM:=b (f hD hD) kZ
abbrev a9:=g aG bJ
abbrev cO:=g aG a9
abbrev SN:=d dS dS
abbrev SO:=b (a cO cO) SN
abbrev SP:=b (d SM SM) SO
abbrev k0:=x e5 d2
abbrev hE:=g (mz 2 4 2) a4
abbrev BC:=d k0 hE
abbrev BD:=z e7 e7
abbrev cP:=f a5 bH
abbrev hF:=m aU cP
abbrev qE:=m aU hF
abbrev BE:=d o9 (a o9 a6)
abbrev SQ:=m BE (d qB qB)
abbrev hG:=mz 5 9 3
abbrev BF:=b aX aL
abbrev fL:=mz 3 9 2
abbrev k1:=a fL fL
abbrev k2:=d bR k1
abbrev SR:=d k2 SQ
abbrev SS:=h (d SP SP) (b (G 3 (x (b BC (Y 4 0 0 (U (V e2)) (U BD))) (a qE qE)) (n SQ (q hG (q hG (k A8 cP))))) (g (c BF BF) (b SR SR)))
abbrev SU:=B 23 pT pT
abbrev BG:=L 92 (B 92 (B 23 (C 23 (A 13 (E 5 QP QP) (E 6 (h (D 2 QW QW) pE) (h pE pE))) (B 12 (A 6 (h (p Q3 Q3) (h (c AD AD) (h AD Q5))) (h Rb Rb)) (C 6 Ri Ri))) pT) (B 46 (C 23 (A 12 (t (B 4 RF RF) (n (d RH RH) (d (c (j (d aO aO) (j (d aV aV) (H 3 a4 (H 3 a4 kQ)))) (d RJ RJ)) (a RK RK)))) (B 6 RT RT)) (B 11 (C 6 (B 6 A9 Rh) (B 6 Bb (h (h Rf R1) (h (d R2 R2) R1)))) (A 6 (u (h (g (d p0 p0) R5) (g (n Bg (D 3 Bg Bh)) R5)) (c (e R8 R8) (b R9 R9))) (h Sg Sg)))) (B 23 (C 12 (A 7 (u Sv Sv) (B 2 (f (c (h (i b3 Sw) (j fJ qA)) (b (a Sx Sx) aY)) (f (a Sy Sy) (f aY aY))) (u RM (p SD SD)))) (A 6 (q SK SK) (h SS SS))) pT))) (B 46 SU SU)
abbrev SV:=mz 4 9 2
abbrev k3:=a SV SV
abbrev BH:=f bQ bQ
abbrev hH:=x bN BH
abbrev fM:=a (my 4 6 6) (mz 4 6 4)
abbrev d4:=d a0 a0
abbrev BI:=W dO d4
abbrev d5:=d By By
abbrev BJ:=W BI d5
abbrev d6:=W cE cE
abbrev BK:=b aX d6
abbrev SW:=b a2 aZ
abbrev BL:=e BK (W SW d5)
abbrev SX:=i (b (e k3 (b hH fM)) (d BJ BJ)) (r BL BL)
abbrev SY:=my 2 19 5
abbrev SZ:=my 2 10 0
abbrev S0:=d SZ SZ
abbrev S1:=my 2 39 7
abbrev fN:=b (b (d SY SY) (b bJ S0)) (d S1 S1)
abbrev S2:=b dT d6
abbrev S3:=e (b (T 1 aL SW) BJ) BL
abbrev S4:=D 2 S3 S3
abbrev S5:=v S4 S4
abbrev BM:=a (mz 3 19 3) (my 3 19 19)
abbrev fO:=b bR bR
abbrev k4:=k aC dU
abbrev d7:=b aM aM
abbrev S6:=h S5 (c SX (g fN (b (b (m aE aA) BM) (b fO (b k4 d7)))))
abbrev BN:=C 11 (C 11 (C 8 (c SX (d fN (b (W S2 S2) (b (b dT d5) (b d6 d6))))) S5) S6) (c S6 (c (d fN fN) (g fN (g fN (g fN (a (mz 7 77 3) (my 7 77 33)))))))
abbrev BO:=B 33 BN BN
abbrev k5:=m aT cI
abbrev d8:=b k5 aR
abbrev BP:=e aO d8
abbrev BQ:=e b0 b0
abbrev BR:=my 8 67 24
abbrev BS:=a cJ cJ
abbrev qF:=d BS BS
abbrev k6:=g cJ qF
abbrev BT:=a Bj Bk
abbrev hI:=c BT BT
abbrev S7:=a hI hI
abbrev S8:=b k6 (b S7 S7)
abbrev S9:=a (g (i BP BQ) (a BR (a BR BR))) S8
abbrev Ta:=a (mr 4 8) Sp
abbrev qG:=d d3 d3
abbrev qH:=d a1 a1
abbrev qI:=d a9 a9
abbrev Tb:=b (b Ta qI) qH
abbrev BU:=my 6 8 3
abbrev fP:=d g8 cK
abbrev Tc:=a BU (f fP fP)
abbrev Td:=mz 6 17 3
abbrev Te:=a Td aD
abbrev BV:=b a4 kA
abbrev Tf:=b p2 BV
abbrev k7:=b dX c9
abbrev dC:=e aK k7
abbrev Tg:=e Tf dC
abbrev Th:=my 3 34 8
abbrev Ti:=my 10 34 14
abbrev Tj:=a Ti Ti
abbrev BW:=b bP Tj
abbrev Tk:=a BW BW
abbrev Tl:=a bP bP
abbrev BX:=a Tl Tl
abbrev Tm:=d bP BX
abbrev BY:=my 11 17 10
abbrev Tn:=a BY BY
abbrev To:=a BY (a Tn Tn)
abbrev Tp:=f To To
abbrev Tq:=a Tp Tp
abbrev Tr:=E 5 (c (D 3 S9 S9) (c kP kP)) (c (F 5 S8 (d (h (e (b (b Ta qG) qH) Tb) (j (b (b Tc Tc) Te) (q (my 6 34 16) (c Tg (a Th Th))))) (a Tk Tk))) (b (g bP (c Tm Tm)) (f Tq Tq)))
abbrev BZ:=B 11 (B 66 BO BO) Tr
abbrev Ts:=A 792 (E 253 BG BG) (E 539 BG (D 286 (B 143 (B 11 (B 66 BN BO) Tr) BZ) (B 143 BZ BZ)))
abbrev qJ:=r bN bN
abbrev Tt:=mz 4 7 2
abbrev Tu:=a Tt Tt
abbrev Tv:=my 6 9 4
abbrev B0:=a Tv Tv
abbrev Tw:=g (k qJ Tu) (a B0 B0)
abbrev d9:=x e5 fA
abbrev qK:=b d9 d9
abbrev qL:=c qK qK
abbrev qM:=b SJ cE
abbrev B1:=p qM qM
abbrev Tx:=d fG fG
abbrev Ty:=A 4 (D 2 Tw Tw) (L 4 (a qL qL) (X 4 4 0 (V (l B1 B1)) (c Tx Tx)))
abbrev Tz:=C 8 Ty Ty
abbrev k8:=W hC aL
abbrev B2:=e aS k8
abbrev qN:=a (my 6 8 8) (mz 6 8 6)
abbrev TA:=n bD pV
abbrev k9:=t bZ TA
abbrev B3:=j qN k9
abbrev B4:=b e6 aR
abbrev B5:=C 6 B2 (j B3 (c B4 (b k4 k4)))
abbrev eA:=mz 2 35 1
abbrev bT:=my 2 18 9
abbrev TB:=b bC (d bT bT)
abbrev B6:=g eA (g eA (g eA (g eA (g eA (g eA TB)))))
abbrev TC:=d kX a6
abbrev B7:=d hE hE
abbrev B8:=my 2 10 10
abbrev B9:=g B8 aB
abbrev TD:=r a2 a2
abbrev Ca:=x k0 B7
abbrev qO:=r g2 dB
abbrev TE:=L 1 hE (O 1 g2 qO)
abbrev TF:=b b2 dS
abbrev TG:=i bX (Z 0 0 2 (U (V (U dR))) qJ)
abbrev TH:=F 2 (my 2 9 5) (p hC hC)
abbrev eB:=g aJ a1
abbrev Cb:=g aJ eB
abbrev TI:=g aJ Cb
abbrev TJ:=d bH bH
abbrev TK:=my 5 8 4
abbrev lA:=mr 2 6
abbrev Cc:=F 2 bD (r lA lA)
abbrev TL:=a kU kU
abbrev cQ:=my 9 67 32
abbrev TM:=k aC c9
abbrev TN:=b aK TM
abbrev aI:=a (mz 3 17 3) (my 3 17 17)
abbrev TO:=my 3 17 14
abbrev TP:=q TO qA
abbrev qP:=a kL kL
abbrev hJ:=d kL qP
abbrev TQ:=b (d (my 3 8 5) fG) hJ
abbrev Cd:=j (a (my 3 33 28) (b TN aI)) (b TP TQ)
abbrev TR:=o cQ (o cQ (o cQ (F 6 Cd (D 3 Cd Cd))))
abbrev TS:=a cQ cQ
abbrev TT:=a cQ TS
abbrev TU:=a TT TT
abbrev qQ:=my 17 67 32
abbrev qR:=a qQ qQ
abbrev hK:=my 4 67 32
abbrev qS:=e e8 (b (F 1 d0 dB) bM)
abbrev TV:=r qS qS
abbrev Ce:=a eB eB
abbrev Cf:=e e8 (k dB bZ)
abbrev TW:=F 4 hK (F 4 hK (F 4 hK (F 4 hK (F 4 hK (F 4 hK (i (i (a AZ AZ) TV) (i Ce (r Cf Cf))))))))
abbrev TX:=F 9 cQ (D 9 cQ (o cQ (o cQ TR)))
abbrev TY:=D 9 (B 4 TW TW) TX
abbrev Cg:=D 17 (a qQ (a qR qR)) (B 17 qR (B 17 qQ TY))
abbrev qaC:=E 34 (D 17 (o (A 35 (E 16 Tz Tz) (C 14 (D 14 (a B5 B6) (B 7 B5 (B 7 (mz 8 35 7) B5))) (D 9 (c (A 4 (b (x TC B7) (d B9 B9)) (i (m TD Ca) (e TE TE))) (b (d TF TF) SO)) (A 5 (a (G 4 (x cC (a (mz 7 8 7) (my 7 8 8))) (l (F 2 (ml 2 9 0 8 1 1) TG) TH)) (a (mz 8 17 7) (g aJ (g aJ TI)))) (b (O 5 (f TJ TJ) (D 5 TK (y TK (H 5 bE (D 3 Cc (H 3 aP A2)))))) (d TL TL)))))) (g TR (d TU TU))) Cg) (D 17 Cg Cg)
abbrev Ch:=mz 67 69 32
abbrev TZ:=a Ch (a Ch Ch)
abbrev Ci:=B 17 qR TY
abbrev T0:=F 9 TS TX
abbrev Cj:=d fI aU
abbrev T1:=my 2 6 1
abbrev T2:=d T1 T1
abbrev Ck:=my 3 6 2
abbrev qT:=a (mz 3 6 1) Ck
abbrev T3:=m Cj (g T2 qT)
abbrev hL:=g aJ bK
abbrev qU:=b (b T3 cD) hL
abbrev T4:=e (g g5 kJ) qU
abbrev T5:=B 1 T4 T4
abbrev T6:=my 3 67 42
abbrev T7:=d Sl fD
abbrev qV:=my 3 34 20
abbrev eC:=b aW d7
abbrev qW:=b pD eC
abbrev T8:=D 3 qV qW
abbrev qX:=my 5 67 38
abbrev Cl:=a qX (a qX qX)
abbrev T9:=h (D 2 T5 T5) (g (n T6 (n T6 (j T7 T8))) (d Cl Cl))
abbrev Ua:=C 7 T9 T9
abbrev Ub:=E 14 Ua Ua
abbrev Uc:=f b2 b2
abbrev Ud:=mz 8 9 4
abbrev qY:=a Ud Ud
abbrev Ue:=b Uc qY
abbrev Cm:=mz 8 35 4
abbrev Cn:=mz 3 33 1
abbrev Uf:=mz 3 7 1
abbrev Ug:=k bQ (a Uf Uf)
abbrev Uh:=b Ug Ug
abbrev Ui:=mz 5 34 2
abbrev Uj:=a Ui Ui
abbrev Uk:=mz 5 17 2
abbrev Ul:=a Uk Uk
abbrev qZ:=mz 5 5 2
abbrev Um:=a qZ qZ
abbrev Cp:=k (m bN d9) Um
abbrev Cq:=mz 16 17 7
abbrev Cr:=a Cq (a Cq Cq)
abbrev dD:=my 3 9 6
abbrev Cs:=a dD fL
abbrev lB:=a dD Cs
abbrev Un:=L 1 dX dX
abbrev q0:=H 2 dX Un
abbrev Uo:=h lB (G 3 (a (my 3 5 4) aW) (n aM q0))
abbrev hM:=m aE aK
abbrev Ct:=d hM hM
abbrev Up:=c Ct Ct
abbrev Cu:=my 9 16 7
abbrev Uq:=q (l (b (b Ue Ue) (a Cm Cm)) (l (b (a Cn Cn) (b Uh Uh)) (i Uj (i Ul (e Cp Cp))))) (j (b Cr Cr) (j Cr (f (f Uo Up) (a Cu (a Cu Cu)))))
abbrev Ur:=mz 17 34 7
abbrev Cv:=mz 17 17 7
abbrev Cw:=a Cv Cv
abbrev Us:=my 5 7 2
abbrev Ut:=my 3 10 5
abbrev cR:=x aU bM
abbrev q1:=m aU cR
abbrev Uu:=k (f (k kX bG) (a Us Us)) (c (a Ut Ut) (f q1 q1))
abbrev Cx:=E 1 Uu Uu
abbrev Cy:=a Cv Cw
abbrev Uv:=d BV BV
abbrev Cz:=c Uv Uv
abbrev Uw:=a g6 g6
abbrev fQ:=d g6 Uw
abbrev CA:=d dD fQ
abbrev bA:=d fL k1
abbrev CB:=h CA (g e6 bA)
abbrev q2:=d fQ fQ
abbrev Ux:=q (i (a Ur Ur) (i Cw Cx)) (j (b Cy Cy) (j Cy (h (b Cz Cz) (b CB (x a9 (g fL q2))))))
abbrev Uy:=mz 8 10 5
abbrev cS:=f bJ c8
abbrev Uz:=f (a Uy Uy) cS
abbrev CC:=a Uz Uz
abbrev lC:=g cN (b bM bM)
abbrev UA:=a lC lC
abbrev hN:=g cN d5
abbrev eD:=mz 5 5 4
abbrev CD:=F 4 fI (l p9 p9)
abbrev CE:=mz 5 5 3
abbrev UB:=a CE CE
abbrev hO:=my 5 17 10
abbrev UC:=b cR (b cP cP)
abbrev q3:=a hO (a hO hO)
abbrev UD:=d q3 q3
abbrev q4:=mz 17 17 8
abbrev lD:=a q4 q4
abbrev CF:=a lD lD
abbrev UE:=b (L 5 (a CC CC) (y CC (E 5 (d UA UA) (y (c bS (f hF hF)) (s (d hN hN) (b (y eD CD) (a CE UB))))))) (a (f (d hO (a hO (a hO UC))) (c UD UD)) (a q4 CF))
abbrev UF:=O 3 g2 A2
abbrev UG:=H 5 bH (H 5 bH (O 5 bH (L 3 TD UF)))
abbrev lE:=b p7 p7
abbrev hP:=m aU lE
abbrev UH:=my 5 34 19
abbrev UI:=a UH UH
abbrev q5:=my 9 34 15
abbrev lF:=a q5 q5
abbrev UJ:=a lF lF
abbrev CG:=a q5 UJ
abbrev UK:=f (c (d (b (A 5 (a hF hF) UG) (a hP hP)) (a UI UI)) CG) (c CG CG)
abbrev UM:=A 40 (B 28 Ub Ub) (C 20 (C 10 (y Uq Uq) (y Ux Ux)) (A 10 (s UE UE) (y UK UK)))
abbrev dE:=my 2 34 17
abbrev UN:=d dE dE
abbrev b5:=b c7 UN
abbrev q6:=c b5 b5
abbrev q7:=c q6 q6
abbrev CH:=c q7 q7
abbrev UO:=c b5 (c CH CH)
abbrev UP:=a UO UO
abbrev UQ:=g (mr 2 67) b5
abbrev CI:=r UQ UQ
abbrev q8:=l CI CI
abbrev CJ:=my 6 34 17
abbrev UR:=m aT aK
abbrev bU:=e aV UR
abbrev q9:=e Tf bU
abbrev US:=my 3 34 9
abbrev UT:=c q9 (a US US)
abbrev rA:=j kM (q CJ UT)
abbrev CK:=w (v q8 q8) (s q8 (h CI rA))
abbrev hQ:=c b5 q7
abbrev CL:=c b5 (c hQ hQ)
abbrev UU:=a CL CL
abbrev UV:=a UU UU
abbrev UW:=a UV UV
abbrev CM:=d (B 51 (a UP UP) (B 34 CK (B 17 CK CK))) (g CL (d UW UW))
abbrev b6:=my 19 67 36
abbrev CN:=a b6 b6
abbrev UX:=a CN CN
abbrev CO:=a b6 UX
abbrev hR:=W bI bI
abbrev UY:=b hR aL
abbrev fR:=b UY dA
abbrev UZ:=i aS (b (e a2 a2) aL)
abbrev U0:=i fR UZ
abbrev rB:=my 5 67 36
abbrev CP:=b (G 5 bE CD) kU
abbrev U1:=A 5 lE CP
abbrev U2:=mz 2 34 2
abbrev U3:=g U2 aF
abbrev U4:=g (my 2 34 34) U3
abbrev lG:=y rB (b U1 U4)
abbrev U5:=s (B 4 (my 4 67 36) (D 2 U0 U0)) lG
abbrev U6:=s lG lG
abbrev U7:=B 19 b6 (B 19 b6 (B 19 b6 (B 19 b6 (B 19 b6 (B 19 b6 (C 10 U5 U6))))))
abbrev U8:=a rB rB
abbrev lH:=my 9 67 31
abbrev CQ:=a lH lH
abbrev CR:=a CQ CQ
abbrev CS:=c (d (y rB lG) (a U8 U8)) (a lH CR)
abbrev U9:=y CS CS
abbrev rC:=my 3 67 31
abbrev rD:=d aM aM
abbrev hS:=f rD rD
abbrev Va:=my 2 6 5
abbrev Vb:=b bQ bQ
abbrev rE:=d Va Vb
abbrev Vc:=d rE rE
abbrev Vd:=O 3 cH kQ
abbrev Ve:=t Vc Vd
abbrev CT:=j hS Ve
abbrev bB:=k aC d7
abbrev CU:=d bB bB
abbrev Vf:=g bB CU
abbrev CV:=my 21 67 31
abbrev rF:=my 39 67 36
abbrev Vg:=a rF (a rF rF)
abbrev Vh:=a (c (c (F 9 (d rC (a rC rC)) (A 6 (j (b hS hS) CT) (j (k q0 Vf) CT))) (a lH CQ)) (a CV (a CV CV))) (a Vg Vg)
abbrev Vi:=a CO CO
abbrev CW:=my 17 67 31
abbrev Vj:=a CW CW
abbrev Vk:=c CS (a CW (a Vj Vj))
abbrev Vl:=y Vk Vk
abbrev Vm:=D 20 (g (B 19 UX (B 19 b6 U7)) (d Vi Vi)) (B 10 Vl Vl)
abbrev Vn:=mz 67 78 36
abbrev CX:=a Vn Vn
abbrev CY:=a CX CX
abbrev cT:=T 0 aN aN
abbrev CZ:=T 1 bX Cj
abbrev lI:=e aN CZ
abbrev rG:=T 0 aN aX
abbrev C0:=e (e cT lI) (b b4 rG)
abbrev Vo:=D 2 C0 C0
abbrev Vp:=e aO dY
abbrev C1:=n C0 (i Vp (e dC dC))
abbrev Vq:=my 6 33 5
abbrev Vr:=my 2 8 0
abbrev Vs:=b (d Vr Vr) bJ
abbrev Vt:=my 2 17 4
abbrev hT:=b Vs (d Vt Vt)
abbrev C2:=d hT hT
abbrev C3:=g hT C2
abbrev Vu:=c Vo (b (a Vq Vq) C3)
abbrev Vv:=B 27 rF (C 8 (C 10 (s Vo C1) (s C1 C1)) (v Vu Vu))
abbrev Vw:=B 54 (a CY CY) (B 54 CY (B 54 CX (E 27 Vv Vv)))
abbrev cU:=my 9 67 36
abbrev C4:=o cU (o cU U5)
abbrev Vx:=o cU C4
abbrev Vy:=F 9 cU (D 9 cU (o cU (o cU Vx)))
abbrev Vz:=a cU (a cU cU)
abbrev VA:=a Vz Vz
abbrev VB:=g Vx (d VA VA)
abbrev VC:=d lH (a CR CR)
abbrev VD:=d VC VC
abbrev VE:=c VD VD
abbrev cV:=my 21 67 36
abbrev hU:=b d7 d7
abbrev VF:=b hM hU
abbrev fS:=m aE aO
abbrev VG:=b pD fS
abbrev VH:=j VF VG
abbrev VI:=B 21 cV (B 21 cV (B 21 cV (C 11 U6 (C 6 lG (B 6 (my 6 67 36) (h VH VH))))))
abbrev VJ:=B 21 cV (B 21 cV (B 21 cV VI))
abbrev C5:=a cV cV
abbrev C6:=a cV C5
abbrev VK:=a C5 C5
abbrev VL:=a cV (a VK VK)
abbrev VM:=a VL VL
abbrev VN:=B 63 (f (D 18 (B 18 (w C4 C4) (D 9 Vy Vy)) (D 9 VB VB)) (a VE VE)) (f (D 21 (B 21 VI VJ) (B 21 (a C6 C6) (B 21 C6 VJ))) (d VM VM))
abbrev C7:=c b5 CH
abbrev eE:=c b5 q6
abbrev C8:=c eE eE
abbrev VO:=c b5 (c C8 C8)
abbrev rH:=f C7 (c VO VO)
abbrev rI:=my 35 67 27
abbrev C9:=a rI rI
abbrev rJ:=p b4 b4
abbrev VP:=i SB (c rJ Bw)
abbrev VQ:=my 8 34 14
abbrev VR:=t dZ (h aX (n d1 k9))
abbrev Da:=my 5 9 3
abbrev hV:=a Da Da
abbrev VS:=c aX hV
abbrev rK:=m aU q1
abbrev Db:=c bS (f rK rK)
abbrev VT:=k VS Db
abbrev VU:=h (a VQ VQ) (b VR VT)
abbrev VV:=E 14 C9 (E 7 (E 4 (h A1 RR) (l VP VP)) (E 4 VU (u Cx Cx)))
abbrev VW:=my 35 67 40
abbrev eF:=W aN aL
abbrev VX:=b cT eF
abbrev VY:=c VX VX
abbrev eG:=mz 4 6 1
abbrev dF:=a eG eG
abbrev VZ:=k a6 dF
abbrev V0:=c VZ VZ
abbrev V1:=my 2 6 0
abbrev V2:=d V1 V1
abbrev cW:=b aC V2
abbrev V3:=d cW cW
abbrev lJ:=b kD c9
abbrev cX:=c bJ c5
abbrev V4:=my 2 16 4
abbrev V5:=b (d V4 V4) Vs
abbrev V6:=d g4 aG
abbrev dG:=T 1 aN V6
abbrev V7:=l (d V5 V5) (g (e (W (d dW pH) aN) dG) (b aO aI))
abbrev V8:=my 2 17 6
abbrev rL:=d V8 V8
abbrev V9:=my 2 9 0
abbrev Wa:=b bJ (d V9 V9)
abbrev Dc:=b rL Wa
abbrev eH:=mz 3 3 1
abbrev Dd:=X 6 0 0 (V eH) eH
abbrev hW:=m bQ Dd
abbrev dH:=f aP aP
abbrev Wb:=b dH dH
abbrev De:=mz 3 18 1
abbrev Wc:=my 3 18 6
abbrev Wd:=a De Wc
abbrev We:=b (b hW Wb) Wd
abbrev bV:=b aK aR
abbrev rM:=b e6 k4
abbrev Wf:=e b4 k8
abbrev Wg:=C 7 aQ (v (j bV rM) (l Wf Wf))
abbrev Wh:=g Dc aQ
abbrev Wi:=f (B 21 VW (E 14 (E 4 (h (c VY VY) (j (f V0 V0) (t (c V3 V3) (f lJ cX)))) (l V7 V7)) (C 7 (C 7 (g Dc (c We We)) Wg) (C 7 (c Wh Wh) Wg)))) (a rI C9)
abbrev Df:=B 21 VV Wi
abbrev rN:=a eE eE
abbrev Dg:=d rN rN
abbrev rO:=g eE (c Dg Dg)
abbrev Wj:=d eE rN
abbrev Wk:=c Wj Wj
abbrev Wl:=g eE (c Wk Wk)
abbrev Dh:=f rO (c Wl Wl)
abbrev Wm:=my 6 33 12
abbrev Wn:=b (a Wm Wm) C3
abbrev lK:=b AK aB
abbrev Wo:=e fJ lK
abbrev Di:=e d8 d8
abbrev Wp:=my 2 16 0
abbrev Dj:=b At cW
abbrev lL:=b (d Wp Wp) Dj
abbrev Wq:=g lL (a Cn (my 3 33 11))
abbrev Wr:=e Wq qU
abbrev Ws:=p Wr Wr
abbrev lM:=W a2 cE
abbrev fT:=T 1 aN lM
abbrev Dk:=e b3 fT
abbrev Wt:=e Dk qD
abbrev Wu:=D 2 Wt Wt
abbrev rP:=my 9 67 40
abbrev rQ:=f cD cD
abbrev Dl:=m aG rQ
abbrev Wv:=k bJ Dl
abbrev rR:=b cS cS
abbrev Ww:=W dO aZ
abbrev Dm:=T 2 Ww kV
abbrev Wx:=l Dm Dm
abbrev lN:=G 3 aC pB
abbrev Dn:=G 3 aC lN
abbrev Do:=j aV Dn
abbrev eI:=m aG pM
abbrev Dp:=b (s Wx (h Dm Do)) eI
abbrev rS:=o rP (A 9 (b Wv rR) Dp)
abbrev Wy:=C 18 (w (B 8 (my 8 67 40) (v Wu Wu)) rS) (w rS rS)
abbrev Wz:=my 8 33 7
abbrev WA:=my 3 33 7
abbrev hX:=e cT g0
abbrev WB:=r hX hX
abbrev WC:=my 5 33 7
abbrev WD:=c WB (a WC WC)
abbrev WE:=my 8 34 7
abbrev WF:=my 2 34 27
abbrev WG:=my 2 7 5
abbrev Dq:=T 1 bI gZ
abbrev Dr:=F 1 WG Dq
abbrev Ds:=mz 3 17 1
abbrev rT:=a Ds Ds
abbrev WH:=b p3 AG
abbrev Dt:=e g1 WH
abbrev WI:=e Dt Dt
abbrev Du:=my 5 34 7
abbrev WJ:=a Du Du
abbrev WK:=c WI WJ
abbrev WL:=a rH rH
abbrev rU:=a rH (a WL WL)
abbrev Dv:=a (B 63 (E 35 (a (v (h Wn (c (i Wo Di) Wn)) (l Ws Ws)) C9) (B 35 VW Wy)) (B 49 VV (E 14 Wy (B 14 rI (E 7 (E 4 (h (a Wz Wz) (h (a WA WA) (F 2 hX WB))) (l WD WD)) (E 4 (h (a WE WE) (l (F 1 WF (b (b Dr hN) rT)) (F 2 WF WI))) (l WK WK))))))) rU
abbrev WM:=B 35 Df Df
abbrev WN:=a rU rU
abbrev WO:=L 91 (B 105 (a (B 35 rH Df) (a Dh Dh)) Dv) (a (B 70 (a Wi Dh) WM) WN)
abbrev WP:=L 175 (a Dv WN) (B 70 Dv (B 70 rU WM))
abbrev WQ:=E 2040 (C 1298 Ts Ts) (E 1022 (E 420 (D 210 (B 192 (A 69 qaC (B 69 (a TZ TZ) (E 35 (C 17 Ci Ci) (C 18 Ci (D 9 T0 T0))))) (B 96 UM UM)) (A 108 (L 51 CM CM) (L 57 CM (B 18 (C 20 (B 19 CO (B 19 (a b6 CN) U7)) (D 10 U9 U9)) (o Vh Vh))))) (E 234 (D 108 (E 39 Vm Vm) (B 54 Vw Vw)) (L 117 VN VN))) (E 560 (E 231 WO WO) (E 280 WP WP)))
abbrev WR:=E 4636 WQ WQ
lemma qkQ:Aug 67 554 618 18544 0 0 0:=E 9272 WR WR
abbrev lO:=c c7 (c pL pL)
abbrev WS:=f lO lO
abbrev rV:=k pL (k kJ (k c7 WS))
abbrev WT:=a rV rV
abbrev WU:=a WT WT
abbrev Dw:=my 25 34 15
abbrev WV:=a Dw Dw
abbrev WW:=a WV WV
abbrev WX:=a Dw (a WW WW)
abbrev WY:=f WX WX
abbrev fU:=f (a rV (a WU WU)) (a WY WY)
abbrev WZ:=a fU fU
abbrev W0:=z WZ WZ
abbrev Dx:=mz 34 50 15
abbrev W1:=a Dx Dx
abbrev lP:=f rV W1
abbrev Dy:=my 6 34 15
abbrev Dz:=e R6 dC
abbrev W2:=my 3 34 7
abbrev DA:=j kM (q Dy (c Dz (a W2 W2)))
abbrev DB:=h DA DA
abbrev W3:=a Ay bL
abbrev W4:=e (b (b (f W3 (z d2 d2)) qG) qH) Tb
abbrev W5:=B 25 lP (C 13 (C 6 DB DB) (C 7 DB (v DA (l W4 W4))))
abbrev W6:=a (mz 5 50 5) (my 5 50 50)
abbrev rW:=a W6 W6
abbrev W7:=d rW rW
abbrev rX:=b hU (k aC hU)
abbrev W8:=d rX rX
abbrev DC:=mz 17 25 8
abbrev W9:=a DC DC
abbrev Xa:=a DC (a W9 W9)
abbrev Xb:=b Xa Xa
abbrev DD:=a Xb Xb
abbrev DE:=f (c (d (d W7 W7) (a (c rW rW) (a (my 10 50 50) (g rX (c W8 W8))))) DD) (c DD DD)
abbrev DF:=a lP lP
abbrev DG:=a DF DF
abbrev Xc:=A 50 W0 (L 25 (a (a W5 DE) (a DE DE)) (B 25 (a DG DG) (B 25 DG (B 25 DF (B 25 lP (B 25 lP W5))))))
abbrev lQ:=my 25 67 38
abbrev lR:=e cT b4
abbrev rY:=b dG a8
abbrev DH:=e lR rY
abbrev Xd:=my 10 33 10
abbrev Xe:=g hT (c C2 C2)
abbrev lS:=e bU bU
abbrev DI:=i Wo lS
abbrev DJ:=my 25 67 25
abbrev rZ:=g cJ (c qF qF)
abbrev Xf:=a Dx W1
abbrev Xg:=a (c (B 15 lQ (C 13 (c DH (b (a Xd Xd) Xe)) (C 7 (h DI DI) (v DI (l DH DH))))) (a DJ (a DJ DJ))) (f (k qF (m BS (m cJ (f rZ rZ)))) (a Xf Xf))
abbrev Xh:=B 30 fU (B 15 Xg Xg)
abbrev Xi:=A 60 W0 (L 30 Xh Xh)
abbrev DK:=g bP (d BX BX)
abbrev lT:=my 9 34 19
abbrev DL:=a lT lT
abbrev Xj:=a lT (a DL DL)
abbrev r0:=c Xj Xj
abbrev Xk:=f r0 r0
abbrev DM:=f (f DK DK) (a Xk Xk)
abbrev DN:=my 8 67 25
abbrev DO:=my 10 34 15
abbrev Xl:=a DO (a DO DO)
abbrev Xm:=a (g (i (e aO bU) BQ) (a DN (a DN DN))) (b k6 (a Xl Xl))
abbrev Xn:=my 3 67 16
abbrev Xo:=F 2 lR (r lR lR)
abbrev DP:=b a6 a6
abbrev Xp:=b (b DP DP) (b aV aB)
abbrev DQ:=j fA pB
abbrev Xq:=j aK DQ
abbrev DR:=my 10 67 26
abbrev DS:=my 13 67 31
abbrev Xr:=a DS (a DS DS)
abbrev Xs:=n (C 6 (a Xn Xn) (j Xo (c Tg Xp))) (a (c (D 3 (my 3 67 41) (j (b (b dU aK) aA) (b Xq eC))) (a DR (a DR DR))) (a Xr Xr))
abbrev Xt:=my 18 34 19
abbrev r1:=a Xt Xt
abbrev eJ:=b lO r1
abbrev cY:=my 9 67 38
abbrev lU:=x aG c8
abbrev Xu:=f cX cX
abbrev DT:=b lU (b Xu Xu)
abbrev DU:=A 9 eI Rn
abbrev Xv:=o cY (A 9 DT DU)
abbrev Xw:=a cY cY
abbrev Xx:=a cY (a Xw Xw)
abbrev r2:=my 13 67 34
abbrev Xy:=a r2 r2
abbrev DV:=a Xy Xy
abbrev DW:=o eJ (d (g Xv (d Xx Xx)) (a r2 (a DV DV)))
abbrev DX:=w DW DW
abbrev Xz:=B 81 (A 6 (f DM DM) (E 6 DM (C 6 (b DK (a r0 r0)) (D 3 Xm Xm)))) (A 36 (E 18 (w (D 9 Xs Xs) DW) DX) (E 18 DX DX))
abbrev XA:=a lQ lQ
abbrev DY:=a XA XA
abbrev XB:=my 3 67 38
abbrev hY:=mz 3 3 3
abbrev DZ:=X 0 0 0 (V hY) hY
abbrev dI:=b aB aB
abbrev lV:=b (b DZ aB) dI
abbrev D0:=j lV qW
abbrev XC:=n XB (D 3 XB D0)
abbrev D1:=D 3 XC XC
abbrev XD:=my 7 67 38
abbrev r3:=f pI pI
abbrev XE:=b r3 r3
abbrev XF:=mr 2 7
abbrev D2:=H 3 aE g7
abbrev XG:=F 6 XF (h D2 D2)
abbrev D3:=m a0 XE
abbrev XH:=b D3 D3
abbrev D4:=B 25 DY (B 25 lQ (C 13 (C 6 D1 D1) (C 7 D1 (B 7 XD (B 7 XD (b (A 7 XE (b (H 7 a0 XG) (m a0 r3))) XH))))))
abbrev XI:=a D4 (a lQ (a DY DY))
abbrev XJ:=C 25 D4 D4
abbrev D5:=B 50 XJ XJ
abbrev D6:=B 100 D5 D5
abbrev r4:=my 7 67 29
abbrev D7:=a r4 r4
abbrev XK:=g D0 (a r4 D7)
abbrev XL:=h XK XK
abbrev XM:=C 6 XL XL
abbrev XN:=E 12 XM XM
abbrev XO:=A 24 XN XN
abbrev XP:=B 48 XO XO
abbrev XQ:=e b3 g0
abbrev fV:=b fT aS
abbrev XR:=e XQ fV
abbrev XS:=my 10 67 28
abbrev XT:=a XS XS
abbrev D8:=my 13 67 33
abbrev XU:=a D8 D8
abbrev XV:=a (g (B 4 (my 4 67 39) (D 2 XR XR)) (a XT XT)) (a D8 (a XU XU))
abbrev XW:=D 4 XV XV
abbrev XX:=C 8 XW XW
abbrev XY:=E 16 XX XX
abbrev XZ:=B 64 (B 96 XP XP) (A 32 XY XY)
abbrev X0:=B 256 XZ XZ
abbrev X1:=C 1948 (A 120 (D 50 Xc Xc) (D 60 Xi Xi)) (A 1024 (D 750 (B 87 Xz Xz) (A 400 (L 200 (B 100 (C 25 XI XI) D5) D6) (L 200 D6 D6))) (D 512 X0 X0))
abbrev D9:=mz 67 100 32
abbrev r5:=a D9 D9
abbrev r6:=my 50 67 32
abbrev Ea:=a r6 r6
abbrev fW:=my 25 67 32
abbrev lW:=a fW fW
abbrev Eb:=T 0 aZ aZ
abbrev Ec:=c Eb Eb
abbrev Ed:=c Ec Ec
abbrev lX:=n bD g7
abbrev X2:=a (mz 5 6 5) (my 5 6 6)
abbrev X3:=f BH BH
abbrev Ee:=f X3 X3
abbrev fX:=W Bz cE
abbrev X4:=b (F 1 (my 2 7 4) fX) hN
abbrev X5:=my 7 33 16
abbrev r7:=W a2 bX
abbrev X6:=a kF kF
abbrev X7:=c r7 X6
abbrev X8:=my 7 8 3
abbrev X9:=a X8 X8
abbrev Ya:=m aG cS
abbrev Ef:=m aG Ya
abbrev Eg:=g aJ aY
abbrev Eh:=g aJ Eg
abbrev Ei:=f dH dH
abbrev r8:=m aU rK
abbrev Yb:=f (F 2 (my 2 13 9) (i Ei (f Cc fM))) (f lC (f r8 r8))
abbrev Ej:=C 10 lW (A 5 (l (j (f Ed Ed) (t Ed (f (f lX X2) B0))) (c (i (b Ee Ee) (p X4 X4)) (a X5 X5))) (v (b (f (f X7 X9) Ef) Eh) (i Yb Yb)))
abbrev Yc:=my 8 200 25
abbrev Ek:=d pY pY
abbrev r9:=W fC bI
abbrev lY:=W dO cE
abbrev El:=T 0 aZ lY
abbrev hZ:=b Ek El
abbrev sA:=b (b (T 1 Ek (W r9 d4)) hZ) (b hZ hZ)
abbrev sB:=r sA sA
abbrev Yd:=l sB sB
abbrev Ye:=A 4 Yd Yd
abbrev sC:=b aB As
abbrev Yf:=b (e d7 (e c9 (m aT aM))) sC
abbrev Yg:=b sC sC
abbrev Em:=n (e sA sA) (e (e Yf Yf) (b (b (e d7 (b (m aT a6) aV)) sC) Yg))
abbrev Yh:=s (i sB sB) Em
abbrev Yi:=b (T 1 Ek (T 1 aZ fX)) hZ
abbrev En:=mz 4 12 2
abbrev Yj:=a En En
abbrev lZ:=Y 3 0 0 hR (U g8)
abbrev Yk:=my 2 6 6
abbrev l0:=g Yk aM
abbrev Yl:=b lZ l0
abbrev Ym:=W d4 d4
abbrev Eo:=mz 2 14 1
abbrev Yn:=my 2 14 7
abbrev Yo:=c (e (r Yi Yi) (b (e Yj (e qB (g XF dU))) (d hZ hZ))) (b (b (b Yl Yl) (b (g (my 2 12 11) (k bI aB)) (Y 7 0 0 Ym (U (d Eo Yn))))) (g (my 2 50 45) Yg))
abbrev Yp:=my 3 200 25
abbrev Yq:=my 4 200 25
abbrev Ep:=C 25 (C 17 (C 8 (a Yc Yc) Ye) (w Ye Yh)) (C 10 (w (j Yo Yo) Yh) (s (s (a Yp Yp) Em) (s (a Yq Yq) Em)))
abbrev sD:=my 5 67 35
abbrev Yr:=mz 2 18 2
abbrev Er:=g Yr aA
abbrev fY:=g (my 2 18 18) Er
abbrev Ys:=y sD (b (b (G 5 bH (G 5 a5 (G 5 a5 CD))) fY) (b fY fY))
abbrev sE:=a sD (a sD sD)
abbrev Yt:=d sE sE
abbrev sF:=my 13 67 32
abbrev Yu:=a sF sF
abbrev Es:=a Yu Yu
abbrev sG:=a sF Es
abbrev h0:=c (c (d Ys sE) Yt) sG
abbrev Et:=a lW lW
abbrev h1:=a fW Et
abbrev l1:=c h0 h1
abbrev Yv:=A 10 (E 5 (s h0 h0) l1) (E 5 l1 l1)
abbrev sH:=a fW (a Et Et)
abbrev Yw:=c sH sH
abbrev sI:=f Yw Yw
abbrev Yx:=d bD bD
abbrev Yy:=b Yx cK
abbrev Yz:=my 2 13 3
abbrev h2:=b Yy (d Yz Yz)
abbrev YA:=g h2 (d h2 h2)
abbrev YB:=j (g (e r9 r9) Ec) (j Ei (c D2 dU))
abbrev YC:=F 5 h2 YB
abbrev Eu:=b (b hW hW) (b dH fE)
abbrev YD:=s Eu YB
abbrev YE:=my 8 12 3
abbrev Ev:=a YE YE
abbrev h3:=my 2 12 9
abbrev YF:=E 1 Ev (p (a (my 4 12 6) En) (g (W (d lA gX) aZ) (d h3 Bf)))
abbrev YG:=my 3 14 0
abbrev Ew:=mz 6 18 3
abbrev YH:=my 6 18 9
abbrev YI:=a Ew YH
abbrev fZ:=W b4 aS
abbrev Ex:=my 2 17 12
abbrev YJ:=F 2 Ex rJ
abbrev YK:=A 5 (E 10 (c (g h2 (b Eb (b cE Bc))) (c YA YA)) (s YC YD)) (h (e YF YF) (h (b (m g8 (c bB (a YG YG))) YI) (F 2 fZ (i Ul YJ))))
abbrev YL:=a YK lW
abbrev YM:=C 15 YL YL
abbrev l2:=c h1 h1
abbrev Ey:=B 15 fW YK
abbrev YN:=C 15 Ey Ey
abbrev Ez:=a (a YN l2) (a l2 l2)
abbrev YO:=a h1 h1
abbrev EA:=my 3 67 48
abbrev h4:=i Vp lS
abbrev EB:=my 5 67 32
abbrev YP:=a EB (a EB EB)
abbrev b7:=my 9 67 35
abbrev EC:=a b7 b7
abbrev l3:=a b7 (a EC EC)
abbrev YQ:=my 6 33 7
abbrev sJ:=e (e cT fT) rY
abbrev YR:=D 2 sJ sJ
abbrev YS:=w (c h4 (b (a YQ YQ) C3)) (s YR (n sJ h4))
abbrev YT:=B 12 YS YS
abbrev YU:=B 48 (c (g (n EA (D 3 EA (q EA h4))) (d YP YP)) l3) (B 24 YT YT)
abbrev YV:=A 207 (B 125 (B 25 (B 50 (A 10 r5 (E 10 Ea Ej)) Ep) Yv) (B 25 (B 50 Ep Ep) Yv)) (A 147 (B 60 sI (a (E 30 YM YM) (f l2 l2))) (E 117 Ez (C 102 (a (a Ey h1) YO) (D 51 YU YU))))
abbrev YW:=B 417 YV YV
abbrev f0:=my 25 67 34
abbrev YX:=g h2 (c Eu Eu)
abbrev ED:=my 2 6 4
abbrev YY:=E 1 Ev (c (F 1 h3 (b (r ED (d lA bD)) qT)) (b cP X2))
abbrev YZ:=mz 6 6 3
abbrev Y0:=my 3 10 0
abbrev sK:=c aB (a Y0 Y0)
abbrev f1:=b fT bF
abbrev Y1:=mz 5 9 2
abbrev Y2:=b (g hB TM) (a Y1 Y1)
abbrev EE:=B 15 f0 (A 5 (E 5 (s YX YC) (s YX YD)) (h (e YY YY) (h (b (b (X 18 0 0 (V YZ) YZ) sK) YI) (F 2 f1 (e Y2 Y2)))))
abbrev Y3:=C 15 EE EE
abbrev Y4:=mz 67 100 34
abbrev Y5:=a Y4 Y4
abbrev Y6:=a (E 30 Y3 Y3) (a Y5 Y5)
abbrev EF:=a f0 f0
abbrev EG:=a EF EF
abbrev l4:=a f0 (a EG EG)
abbrev Y7:=c l4 l4
abbrev Y8:=f Y7 Y7
abbrev Y9:=b r7 aL
abbrev EH:=e cT Y9
abbrev EI:=e EH e9
abbrev Za:=my 10 33 11
abbrev EJ:=a Za Za
abbrev Zb:=my 10 17 4
abbrev Zc:=e fJ bU
abbrev EK:=i Zc Di
abbrev EL:=my 25 67 30
abbrev EM:=a EL (a EL EL)
abbrev EN:=my 50 67 30
abbrev EO:=a EN (a EN EN)
abbrev Zd:=f (c (B 15 (my 25 67 43) (C 13 (c EI (b EJ (b aY (a Zb Zb)))) (C 7 (h EK EK) (v EK (l EI EI))))) EM) EO
abbrev f2:=mz 3 3 2
abbrev EP:=my 6 67 37
abbrev Ze:=j lV VG
abbrev Zf:=D 3 Ze Ze
abbrev Zg:=C 6 Zf Zf
abbrev sL:=my 13 67 30
abbrev EQ:=a sL sL
abbrev Zh:=a sL EQ
abbrev sM:=d k6 k6
abbrev eK:=my 5 17 9
abbrev ER:=a eK eK
abbrev sN:=a eK ER
abbrev Zi:=d sN sN
abbrev Zj:=c Zi Zi
abbrev Zk:=a Zj Zj
abbrev Zl:=c sN sN
abbrev ES:=a Zl Zl
abbrev ET:=my 8 67 28
abbrev Zm:=g (j QK qW) (a ET (a ET ET))
abbrev Zn:=g bP (c sM sM)
abbrev sO:=my 13 17 8
abbrev Zo:=a sO sO
abbrev EU:=a Zo Zo
abbrev Zp:=a sO EU
abbrev Zq:=f Zp Zp
abbrev Zr:=a Zq Zq
abbrev sP:=b Zn (f Zr Zr)
abbrev l5:=my 3 5 2
abbrev Zs:=b bE bE
abbrev EV:=b (H 1 bQ (a (mr 3 5) l5)) Zs
abbrev Zt:=e fD (b EV a1)
abbrev Zu:=e AS bU
abbrev Zv:=my 3 34 10
abbrev Zw:=a Zv Zv
abbrev Zx:=c Zu Zw
abbrev Zy:=h (r Zt Zt) (j kM (q (my 6 34 18) Zx))
abbrev Zz:=my 10 34 18
abbrev l6:=b bP (a Zz Zz)
abbrev ZA:=a l6 l6
abbrev EW:=my 7 17 8
abbrev sQ:=a EW EW
abbrev ZB:=a sQ sQ
abbrev sR:=a EW ZB
abbrev sS:=c sR sR
abbrev ZC:=a sS sS
abbrev ZD:=b (g bP sM) (b ZC ZC)
abbrev ZE:=c (d Zy (a ZA ZA)) ZD
abbrev qa3:=B 21 (A 29 (B 15 Zd Zd) (E 29 (a EO EO) (C 29 (a EM EM) (c (F 24 (a (F 5 (my 2 67 57) (n (e (T 1 b3 b4) fZ) (i (e aO (e aV (b (X 2 1 0 (V (ml 3 3 1 2 0 1)) f2) aM))) BQ))) (a EP (a EP EP))) (B 12 Zg Zg)) (a Zh Zh))))) (A 5 (E 10 (c (C 6 (b sM (b Zk Zk)) (D 6 (b k6 (b ES ES)) (q Zm Zm))) sP) (s ZE ZE)) (f (c (g (y l6 (y l6 (y l6 Zy))) ZD) sP) (c sP sP)))
abbrev ZF:=my 3 67 45
abbrev EX:=my 3 34 23
abbrev ZG:=q EX Dz
abbrev ZH:=c (c (d (n ZF (D 3 ZF (j T7 ZG))) sE) Yt) sG
abbrev ZI:=h ZH ZH
abbrev ZJ:=E 6 ZI ZI
abbrev ZK:=A 12 ZJ ZJ
abbrev ZL:=B 24 ZK ZK
abbrev ZM:=y l1 l1
abbrev ZN:=y h0 h0
abbrev ZO:=c h0 (c sG sG)
abbrev ZP:=A 30 (E 10 ZM ZM) (E 10 (C 10 ZN ZN) (y ZO ZO))
abbrev ZQ:=B 196 (A 80 (a (A 60 Y6 Y6) (b Y8 Y8)) qa3) (A 100 (B 48 ZL ZL) (B 50 ZP ZP))
abbrev ZR:=my 10 17 6
abbrev EY:=b aY (a ZR ZR)
abbrev ZS:=b EJ EY
abbrev EZ:=e b3 dG
abbrev sT:=b dG aS
abbrev h5:=e dY dY
abbrev ZT:=s ZS (c (h (e EZ sT) (i Zc h5)) ZS)
abbrev E0:=s ZT ZT
abbrev ZU:=a D9 r5
abbrev ZV:=a ZU ZU
abbrev ZW:=a (a (E 10 E0 E0) (a r5 r5)) (a ZV ZV)
abbrev ZX:=B 20 ZW ZW
abbrev E1:=a sI sI
abbrev ZY:=my 4 33 9
abbrev ZZ:=c lR (a ZY ZY)
abbrev Z0:=my 7 33 9
abbrev Z1:=b b4 a8
abbrev Z2:=my 7 34 10
abbrev Z3:=a Z2 Z2
abbrev Z4:=c El El
abbrev Z5:=c Z4 Z4
abbrev Z6:=my 7 13 4
abbrev Z7:=u Z5 (c (i hR (T 2 bI qJ)) (a Z6 Z6))
abbrev Z8:=A 5 (h (p ZZ ZZ) (c (h (b cT a8) (i (b (g dW aV) g1) rJ)) (a Z0 Z0))) (v (c (c Z1 Zw) Z3) (i Z7 Z7))
abbrev Z9:=B 20 r6 (C 10 Z8 Z8)
abbrev paA:=B 30 (a r6 Ea) YN
abbrev paB:=E 100 (D 40 ZX ZX) (D 100 (a E1 E1) (B 100 E1 (B 100 sI (B 60 (E 20 Z9 Z9) (E 30 paA paA)))))
abbrev paC:=a fW YO
abbrev sU:=a sH sH
abbrev paD:=a lW (a fW sU)
abbrev paE:=mz 5 50 3
abbrev paF:=mz 8 50 4
abbrev paG:=mz 17 50 10
abbrev paH:=mz 34 50 20
abbrev E2:=f (c (c (c rX (a paE paE)) (a paF paF)) (a paG paG)) (a paH paH)
abbrev E3:=f lZ lZ
abbrev paI:=a (my 6 8 5) E3
abbrev E4:=j (b (b paI paI) Te) AT
abbrev E5:=h E4 E4
abbrev sV:=my 3 17 6
abbrev paJ:=a (mr 3 17) sV
abbrev paK:=e fD (b paJ a1)
abbrev paL:=r paK paK
abbrev sW:=C 13 (C 6 E5 E5) (C 7 E5 (v E4 (l paL paL)))
abbrev paM:=B 25 E2 sW
abbrev E6:=B 25 (B 10 Ej Ej) paM
abbrev paN:=B 50 sW (B 25 sW sW)
abbrev E7:=E 190 (a (a (B 10 Ea E0) (c paC paC)) (c paD paD)) (B 100 (B 45 E6 E6) (B 75 (B 25 E2 (B 25 E2 paM)) paN))
abbrev paO:=B 75 E6 paN
abbrev paP:=mz 16 18 12
abbrev a3:=f bC fK
abbrev paQ:=my 18 34 21
abbrev E8:=mr 2 34
abbrev paR:=e fD (r (my 2 34 25) (d E8 dE))
abbrev E9:=r paR paR
abbrev paS:=d f2 aP
abbrev l7:=my 3 9 5
abbrev sX:=d l7 (b Dd dH)
abbrev paT:=c (a Sk Sm) (b (b (Z 1 0 0 (V (U paS)) (U (V (U paS)))) sX) (b sX sX))
abbrev sY:=my 3 34 18
abbrev paU:=b (b (G 3 aC pC) aK) aA
abbrev paV:=D 3 sY paU
abbrev paW:=s (l E9 E9) (h E9 (j paT (n sY (n sY (n sY paV)))))
abbrev sZ:=o (b (f (a paP paP) a3) (a paQ paQ)) paW
abbrev paX:=o sZ sZ
abbrev Fa:=d sU sU
abbrev paY:=b (f (d (D 27 paX (B 18 sZ paX)) sU) Fa) (f Fa Fa)
abbrev paZ:=my 16 18 9
abbrev pa0:=my 8 18 9
abbrev Fb:=mr 2 18
abbrev pa1:=k qJ (a (my 4 7 7) (mz 4 7 4))
abbrev pa2:=l pa1 pa1
abbrev pa3:=w (a pa0 pa0) (F 8 Fb (A 4 pa2 pa2))
abbrev s0:=my 17 18 9
abbrev pa4:=a s0 s0
abbrev Fc:=r E8 E8
abbrev pa5:=i fR Fc
abbrev pa6:=s (B 4 (my 4 67 35) (D 2 pa5 pa5)) Ys
abbrev pa7:=o b7 pa6
abbrev Fd:=o b7 pa7
abbrev pa8:=my 18 67 22
abbrev Fe:=f bZ bZ
abbrev pa9:=c (e kN kN) (b Fe Fe)
abbrev f3:=b aN aX
abbrev pbA:=c f3 f3
abbrev s1:=W gZ bX
abbrev f4:=b s1 aL
abbrev pbB:=p f4 f4
abbrev l8:=c cO cO
abbrev l9:=g aG cO
abbrev pbC:=f (k kR fM) l9
abbrev pbD:=G 3 l8 pbC
abbrev s2:=e AS d8
abbrev h6:=b cI g9
abbrev Ff:=c h6 h6
abbrev pbE:=my 2 34 23
abbrev h7:=d pH cC
abbrev Fg:=mr 2 10
abbrev Fh:=e cL (T 1 h7 (d Fg cN))
abbrev pbF:=r pbE Fh
abbrev pbG:=e fD pbF
abbrev Fi:=r pbG pbG
abbrev pbH:=s (l Fi Fi) (h Fi (j paT (n qV (n qV (n qV T8)))))
abbrev pbI:=mz 16 18 11
abbrev pbJ:=my 18 34 20
abbrev s3:=o (b (f (a pbI pbI) a3) (a pbJ pbJ)) pbH
abbrev Fj:=o s3 s3
abbrev pbK:=a b1 b1
abbrev pbL:=a b1 (a pbK pbK)
abbrev pbM:=g kK (d pbL pbL)
abbrev pbN:=F 9 b7 (D 9 b7 (o b7 (o b7 (o b7 Fd))))
abbrev pbO:=F 9 b7 pbN
abbrev pbP:=D 9 pbO pbO
abbrev pbQ:=d l3 l3
abbrev pbR:=g pa7 pbQ
abbrev pbS:=D 9 pbR pbR
abbrev pbT:=F 9 EC pbN
abbrev pbU:=D 9 pbT pbT
abbrev pbV:=C 18 pbU pbU
abbrev pbW:=g pa6 pbQ
abbrev pbX:=D 9 pbW pbW
abbrev pbY:=C 18 pbX pbX
abbrev pbZ:=e fD (b (b Q0 a9) a1)
abbrev Fk:=r pbZ pbZ
abbrev pb0:=my 3 34 11
abbrev pb1:=s (l Fk Fk) (h Fk (j kM (q (my 6 34 19) (c s2 (a pb0 pb0)))))
abbrev s4:=o eJ pb1
abbrev s5:=o s4 s4
abbrev s6:=B 18 pb1 s5
abbrev s7:=C 27 s6 s6
abbrev pb2:=E 54 s7 s7
abbrev Fl:=o cY Xv
abbrev pb3:=o cY (o cY (o cY (o cY (o cY Fl))))
abbrev pb4:=B 18 (w Fl Fl) (w pb3 pb3)
abbrev qbB:=A 1053 (E 900 paB (E 500 (D 200 E7 E7) (D 300 E7 (E 240 (B 30 Ez Ez) (B 120 paO paO))))) (E 873 paB (D 783 (B 45 paY paY) (B 450 (A 144 (E 72 (B 45 (B 27 (C 18 (o (A 9 (E 9 (a paZ paZ) pa3) (f pa3 pa4)) paW) (w Fd Fd)) (o (C 18 (a pa8 pa8) (A 9 (E 5 (u pa9 pa9) (E 5 (c pbA pbA) (h pbB B3))) (h (j pbD pbD) (c s2 (b Ff Ff))))) (c sZ (c l3 l3)))) (C 18 (B 18 pbH Fj) (D 9 pbM pbM))) (B 36 (C 18 pbP pbP) (C 18 pbS pbS))) (B 72 (E 36 pbV pbV) (E 36 pbY pbY))) (A 234 (B 108 pb2 pb2) (E 126 (B 54 s7 s7) (D 72 (D 27 s6 s6) (D 36 pb4 pb4)))))))
abbrev pb5:=a l4 l4
abbrev mA:=d (D 27 Fj (B 18 s3 Fj)) pb5
abbrev pb6:=my 6 33 10
abbrev s8:=g g3 b3
abbrev pb7:=mz 3 10 1
abbrev pb8:=e s8 (b Dr (a pb7 pb7))
abbrev pb9:=my 7 33 10
abbrev pcA:=my 4 6 3
abbrev pcB:=a pcA Bu
abbrev pcC:=b pcB dF
abbrev pcD:=c pcC pcC
abbrev pcE:=my 6 18 7
abbrev pcF:=W aZ d4
abbrev pcG:=c pcF pcF
abbrev pcH:=e dX dX
abbrev Fm:=mz 6 6 1
abbrev pcI:=a Fm Fm
abbrev Fn:=m aU qE
abbrev pcJ:=u (c pcG pcG) (f (k pcH pcI) (g cW Fn))
abbrev pcK:=a f0 EF
abbrev pcL:=a (A 5 (l (c (l hX (p hX hX)) (a pb6 pb6)) (c (p pb8 pb8) (a pb9 pb9))) (v (e (f pcD pcD) (c (b (x r9 (c hR lZ)) (m g8 E3)) (a pcE pcE))) (i pcJ pcJ))) (a f0 (a pcK pcK))
abbrev pcM:=B 10 pcL pcL
abbrev pcN:=E 40 mA (D 20 pcM pcM)
abbrev pcO:=B 85 pcN pcN
abbrev pcP:=L 170 pcO pcO
abbrev pcQ:=E 340 pcP pcP
abbrev s9:=E 45 mA mA
abbrev pcR:=A 90 s9 s9
abbrev Fo:=a f0 EG
abbrev pcS:=a (a EE Fo) (a Fo Fo)
abbrev pcT:=D 15 pcS pcS
abbrev mB:=b aA aA
abbrev pcU:=b (b (b kD aB) aA) mB
abbrev Fp:=my 8 67 33
abbrev pcV:=g pcU (a Fp (a Fp Fp))
abbrev Fq:=q pcV pcV
abbrev f5:=my 7 67 34
abbrev pcW:=my 3 67 34
abbrev pcX:=i aN TG
abbrev Fr:=mz 2 34 1
abbrev mC:=d Fr Fr
abbrev pcY:=F 2 (my 2 67 34) (b (i b3 pcX) mC)
abbrev qbD:=E 25 pcT (D 25 pb5 (B 25 l4 (C 13 (D 6 Fq Fq) (D 7 Fq (F 7 f5 (F 7 f5 (F 7 f5 (D 7 f5 (B 7 f5 (B 7 f5 (B 7 f5 (F 4 (D 3 pcW pcU) (D 2 pcY pcY)))))))))))))
abbrev pcZ:=A 55 s9 qbD
abbrev pc0:=A 290 (B 180 pcR pcR) (B 145 pcZ pcZ)
abbrev pc1:=A 1300 (A 680 pcQ pcQ) (D 650 pc0 pc0)
abbrev pc2:=my 6 33 8
abbrev Fs:=my 12 33 16
abbrev Ft:=a Fs Fs
abbrev pc3:=a Fs Ft
abbrev pc4:=a pc3 pc3
abbrev pc5:=g (a (c Xo (a pc2 pc2)) (a Ft Ft)) (d pc4 pc4)
abbrev pc6:=D 3 pc5 pc5
abbrev pc7:=L 6 pc6 pc6
abbrev pc8:=my 8 18 6
abbrev pc9:=a pc8 pc8
abbrev Fu:=b gY gY
abbrev h8:=b aX aX
abbrev pdA:=mz 17 18 9
abbrev tA:=a pdA pdA
abbrev bW:=my 9 17 9
abbrev Fv:=a bW bW
abbrev mD:=a bW Fv
abbrev tB:=a mD mD
abbrev pdB:=a bW tB
abbrev Fw:=f pdB pdB
abbrev pdC:=a sO (a EU EU)
abbrev pdD:=z (a (a (h pc9 (h Fu (h h8 rM))) tA) Fw) (z pdC pdC)
abbrev pdE:=L 3 pdD pdD
abbrev pdF:=L 6 pdE pdE
abbrev pdG:=L 24 (L 12 pc7 pc7) (L 12 pdF pdF)
abbrev pdH:=L 48 pdG pdG
abbrev pdI:=c cJ cJ
abbrev pdJ:=c c7 (c pdI pdI)
abbrev pdK:=my 26 34 16
abbrev pdL:=b pdJ (a pdK pdK)
abbrev pdM:=a pdL pdL
abbrev tC:=my 5 67 37
abbrev Fx:=y tC (b U1 (b hP hP))
abbrev Fy:=my 7 67 30
abbrev pdN:=a Fy Fy
abbrev pdO:=c (c (d Fx (a tC (a tC tC))) (a Fy (a pdN pdN))) (a sL (a EQ EQ))
abbrev pdP:=B 10 (a pdM pdM) (y pdO pdO)
abbrev pdQ:=D 10 pdP pdP
abbrev pdR:=E 20 pdQ pdQ
abbrev pdS:=A 40 pdR pdR
abbrev pdT:=D 160 (A 96 pdH pdH) (B 80 pdS pdS)
abbrev pdU:=A 352 pdT pdT
abbrev tD:=my 9 67 33
abbrev Fz:=a tD tD
abbrev pdV:=a tD (a Fz Fz)
abbrev pdW:=c s3 (c pdV pdV)
abbrev pdX:=E 9 pdW pdW
abbrev pdY:=a rP rP
abbrev pdZ:=a rP (a pdY pdY)
abbrev FA:=a sF (a Es Es)
abbrev tE:=c (d (g rS (d pdZ pdZ)) FA) (d FA FA)
abbrev FB:=E 9 tE tE
abbrev pd0:=B 18 (B 18 pdX pdX) FB
abbrev pd1:=A 18 FB FB
abbrev pd2:=D 18 mA (o tE tE)
abbrev pd3:=L 63 pd2 pd2
abbrev pd4:=D 252 (B 72 (A 54 pd0 pd0) (B 36 pd1 pd1)) (A 126 pd3 pd3)
abbrev mE:=my 9 33 18
abbrev FC:=a mE mE
abbrev pd5:=a FC FC
abbrev pd6:=a mE pd5
abbrev pd7:=c pd6 pd6
abbrev tF:=mz 33 36 18
abbrev tG:=g a0 fB
abbrev tH:=g a0 tG
abbrev pd8:=b (x s1 (f tH tH)) Q2
abbrev pd9:=p pd8 pd8
abbrev peA:=a (my 4 36 18) (mz 4 36 2)
abbrev h9:=W V6 aL
abbrev FD:=m aE aW
abbrev FE:=b dX FD
abbrev FF:=e FE FE
abbrev FG:=b FE bR
abbrev FH:=my 11 33 15
abbrev peB:=a FH FH
abbrev peC:=a peB peB
abbrev peD:=a FH (a peC peC)
abbrev peE:=d peD peD
abbrev peF:=a (o (f pd7 pd7) (a (o tF (s (i pd9 pd9) (h (l peA (D 2 (d (mz 2 36 1) (my 2 36 18)) (e h9 h9))) (h peA (h (b bO bO) (e FF FG)))))) (a tF (a tF tF)))) (f peE peE)
abbrev eL:=my 9 17 10
abbrev FI:=a eL eL
abbrev peG:=a eL (a FI FI)
abbrev peH:=f peG peG
abbrev FJ:=a aY aY
abbrev FK:=a FJ FJ
abbrev peI:=x aY (d FK FK)
abbrev peJ:=f (a peH peH) peI
abbrev peK:=g d1 gY
abbrev FL:=my 9 17 6
abbrev tI:=a FL FL
abbrev peL:=mz 17 18 10
abbrev FM:=f (a peL peL) a3
abbrev peM:=a (E 1 (u kS (G 2 dZ (c (p cF cF) peK))) (f (G 1 dZ (f AH hV)) tI)) (a FM FM)
abbrev peN:=my 8 17 4
abbrev peO:=my 4 17 4
abbrev FN:=b bK (a peO peO)
abbrev peP:=p fZ fZ
abbrev peQ:=l fZ peP
abbrev FO:=f mD mD
abbrev tJ:=a FO FO
abbrev peR:=f tJ tJ
abbrev peS:=a Fw Fw
abbrev peT:=L 3 (D 6 peJ (q peM peM)) (d (a (h (b cM (a peN peN)) (h FN peQ)) peR) (f peS peS))
abbrev tK:=my 9 16 9
abbrev peU:=a tK (a tK tK)
abbrev peV:=a tK (a peU peU)
abbrev peW:=f peV peV
abbrev iA:=c aD aD
abbrev f6:=c bC iA
abbrev peX:=a f6 f6
abbrev peY:=a peX peX
abbrev peZ:=mz 16 18 9
abbrev FP:=my 3 33 14
abbrev pe0:=q (f (a peZ peZ) a3) (c (q (g g5 (g g5 cJ)) (n (d FP (a FP FP)) (n (b s8 rT) (D 3 pA (j aO Xq))))) AV)
abbrev pe1:=j fJ (j aK lJ)
abbrev pe2:=d bE bE
abbrev tL:=mz 3 5 2
abbrev FQ:=k (a j6 j6) aC
abbrev mF:=a qZ (x FQ hW)
abbrev pe3:=a mE FC
abbrev FR:=a mE (a pe3 pe3)
abbrev pe4:=c (d (a (c (D 3 pe1 pe1) (b (k pe2 (m tL (b mF mF))) (a (my 5 18 9) fY))) pd5) FR) (d FR FR)
abbrev mG:=g aJ cM
abbrev pe5:=m aJ a3
abbrev tM:=k mG pe5
abbrev pe6:=my 8 17 7
abbrev tN:=a pe6 pe6
abbrev pe7:=my 16 17 7
abbrev tO:=a pe7 pe7
abbrev pe8:=u (a tM tM) (f (c (r p4 p4) (a tN tN)) (a tO tO))
abbrev pe9:=c q3 q3
abbrev FS:=a aD aD
abbrev iB:=d FS FS
abbrev dJ:=g aD iB
abbrev pfA:=W (d dW cC) bS
abbrev eM:=e cL pfA
abbrev pfB:=r eM eM
abbrev FT:=Y 5 0 0 d6 (U bS)
abbrev pfC:=my 10 17 10
abbrev pfD:=b (a pfC pfC) aY
abbrev tP:=my 7 17 7
abbrev tQ:=a tP tP
abbrev pfE:=a tP (a tQ tQ)
abbrev pfF:=c pfE pfE
abbrev pfG:=y (B 2 pe8 pe8) (c (D 5 (b (a pe9 pe9) dJ) (a (a (h pfB (F 2 eM pfB)) (b (f (g bS FT) (g bS (c FT FT))) (a (mz 10 18 5) (my 10 18 9)))) (a pfD pfD))) (b (g aY (d dJ dJ)) (a pfF pfF)))
abbrev pfH:=E 18 (L 12 (D 6 (f (a peW peW) (x f6 (d peY peY))) (q pe0 pe0)) (B 6 pe4 pe4)) (L 9 pfG pfG)
abbrev pfI:=B 72 (C 18 (A 9 peF peF) (A 9 peT peT)) (E 36 pfH pfH)
abbrev tR:=d aA aA
abbrev iC:=g aA tR
abbrev pfJ:=F 9 pcW (b (b (H 9 aM (H 9 aM (H 9 aM (F 6 lN (D 3 lN lN))))) iC) (b iC iC))
abbrev pfK:=a tD Fz
abbrev FU:=my 19 67 33
abbrev pfL:=a FU (a FU FU)
abbrev pfM:=c (c (o pfJ pfJ) (a pfK pfK)) (a pfL pfL)
abbrev FV:=my 38 67 33
abbrev pfN:=a FV (a FV FV)
abbrev pfO:=a pfN pfN
abbrev pfP:=f (B 18 pfM pfM) (a pfO pfO)
abbrev pfQ:=B 36 pfP pfP
abbrev pfR:=e b3 lI
abbrev iD:=b g0 aS
abbrev FW:=my 13 67 29
abbrev pfS:=a FW FW
abbrev tS:=my 13 34 15
abbrev pfT:=a tS tS
abbrev FX:=a pfT pfT
abbrev pfU:=a tS FX
abbrev pfV:=c pfU pfU
abbrev FY:=b Zn (a pfV pfV)
abbrev pfW:=d (a (c (c (d (y qX (n (e pfR iD) D0)) Cl) (a r4 (a D7 D7))) (a FW (a pfS pfS))) FY) (a FY FY)
abbrev pfX:=a rZ rZ
abbrev pfY:=g lO (d pfX pfX)
abbrev tT:=my 19 34 19
abbrev pfZ:=a tT (a tT tT)
abbrev pf0:=a pfZ pfZ
abbrev pf1:=a tT (a pf0 pf0)
abbrev pf2:=f pf1 pf1
abbrev pf3:=f (m pdJ (z pfY pfY)) (a pf2 pf2)
abbrev pf4:=E 154 (L 108 pfI pfI) (L 10 (B 72 pfQ pfQ) (z (D 5 pfW pfW) (d pf3 pf3)))
abbrev pf5:=D 27 s5 (B 18 s4 s5)
abbrev pf6:=E 90 fU (C 45 pf5 pf5)
abbrev FZ:=B 18 eJ s5
abbrev pf7:=A 63 (A 90 pf6 pf6) (A 63 (f fU fU) (E 63 fU (C 27 (D 18 FZ FZ) (D 18 (o eJ (o eJ (o eJ s4))) (B 18 (a eJ eJ) FZ)))))
abbrev pf8:=B 243 pf7 pf7
abbrev pf9:=D 486 pf8 pf8
abbrev pgA:=C 972 pf9 pf9
abbrev iE:=c q7 (c q6 (c b5 (c C7 C7)))
abbrev F0:=f iE iE
abbrev pgB:=my 25 67 27
abbrev F1:=c FD FD
abbrev F2:=a (my 6 9 9) (mz 6 9 6)
abbrev pgC:=my 6 33 13
abbrev pgD:=e s8 (F 1 Ex b4)
abbrev pgE:=my 7 33 13
abbrev pgF:=e b2 (k fF dF)
abbrev pgG:=mz 8 8 1
abbrev F3:=F 1 d1 cF
abbrev F4:=my 6 9 6
abbrev pgH:=u Z5 (f (p F3 F3) (g d1 (a F4 (mz 6 9 4))))
abbrev pgI:=C 10 (a pgB pgB) (A 5 (l (c (j (b (m bD F1) F2) (j Fe (c lJ aR))) (a pgC pgC)) (c (p pgD pgD) (a pgE pgE))) (v (b (c pgF (k (a pgG pgG) c8)) Eh) (i pgH pgH)))
abbrev F5:=E 10 pgI pgI
abbrev pgJ:=B 40 (b F0 F0) (A 20 F5 F5)
abbrev F6:=a hQ hQ
abbrev F7:=a F6 F6
abbrev pgK:=g hQ (d F7 F7)
abbrev F8:=g F7 (g F6 (g hQ (c pgK pgK)))
abbrev pgL:=f F8 F8
abbrev F9:=h rA rA
abbrev mH:=C 13 (C 6 F9 F9) (C 7 F9 (v rA q8))
abbrev tU:=a mH (c Dg (g rN (g eE (c rO rO))))
abbrev tV:=E 25 tU tU
abbrev pgM:=A 50 tV tV
abbrev Ga:=B 100 pgM pgM
abbrev pgN:=D 400 (B 200 (a (B 40 pgJ pgJ) (b pgL pgL)) Ga) (B 200 Ga Ga)
abbrev pgO:=a iE iE
abbrev pgP:=a pgO pgO
abbrev tW:=a iE (a pgP pgP)
abbrev Gb:=B 25 tU tU
abbrev pgQ:=B 50 Gb Gb
abbrev pgR:=A 175 (L 100 (B 50 tW Gb) pgQ) (L 75 pgQ (B 75 tW (a (B 50 mH (B 25 mH mH)) F8)))
abbrev Gc:=D 325 pgR pgR
abbrev pgS:=B 25 iE mH
abbrev pgT:=B 50 (B 20 F0 F5) (E 25 pgS pgS)
abbrev pgU:=B 50 tV tV
abbrev pgV:=D 200 (B 140 (f tW tW) (B 70 pgT pgT)) (B 100 pgU pgU)
abbrev pgW:=A 75 s9 (E 30 mA pcT)
abbrev Gd:=mz 6 9 1
abbrev Ge:=a Gd Gd
abbrev Gf:=my 6 34 14
abbrev pgX:=my 3 34 6
abbrev tX:=d fL a9
abbrev pgY:=g dD tX
abbrev pgZ:=c pgY pgY
abbrev Gg:=d (my 2 9 7) dT
abbrev pg0:=G 3 (c qI qI) CB
abbrev Gh:=c b5 C8
abbrev pg1:=a Gh Gh
abbrev pg2:=a pg1 pg1
abbrev Gi:=g Gh (d pg2 pg2)
abbrev tY:=my 25 67 35
abbrev pg3:=my 10 33 7
abbrev pg4:=a tY (a tY tY)
abbrev pg5:=b aM aR
abbrev Gj:=mz 3 18 3
abbrev eN:=a Gj (my 3 18 18)
abbrev pg6:=e (b p2 aR) dY
abbrev pg7:=j (b pg5 eN) pg6
abbrev pg8:=my 10 17 7
abbrev Gk:=b aY (a pg8 pg8)
abbrev pg9:=b EJ Gk
abbrev phA:=a (g (D 3 pg7 pg7) (a pg9 pg9)) (a r2 DV)
abbrev phB:=C 12 (a (B 15 tY (C 13 (g sJ (b (a pg3 pg3) Xe)) (C 7 (h h4 h4) (v h4 YR)))) (a pg4 pg4)) (C 6 phA phA)
abbrev Gl:=B 27 phB phB
abbrev Gm:=B 54 Gl Gl
abbrev phC:=mz 34 36 14
abbrev phD:=my 18 34 14
abbrev iF:=Z 2 0 0 (U (V (U dR))) aZ
abbrev phE:=b iF iF
abbrev phF:=mz 2 19 1
abbrev Gn:=i (b phE (d phF phF)) (i aS Sw)
abbrev eO:=b aW (a (mz 3 12 3) (my 3 12 12))
abbrev phG:=b qA eO
abbrev phH:=j (a (mz 3 33 3) (my 3 33 33)) phG
abbrev phI:=h Gn phH
abbrev phJ:=s (l Gn Gn) phI
abbrev phK:=my 20 34 14
abbrev phL:=b (c bP bP) (a phK phK)
abbrev phM:=a Gf Gf
abbrev phN:=c phH (b cJ phM)
abbrev tZ:=A 11 (E 18 (f WS (a phC phC)) (C 18 (b lO (a phD phD)) (w phJ phJ))) (E 6 (c (c phI BW) phL) (c (h phN phN) phL))
abbrev mI:=mz 67 145 37
abbrev phO:=a mI (a mI mI)
abbrev t0:=a phO phO
abbrev phP:=w AR AR
abbrev phQ:=C 18 phP phP
abbrev t1:=mz 67 73 37
abbrev phR:=w AP AP
abbrev phS:=B 73 t1 (E 37 (C 18 phR phR) (B 37 (my 37 67 37) (C 19 (w kK kK) (C 10 kK (s Fx Fx)))))
abbrev Go:=B 145 t0 (A 73 (E 36 phQ phQ) (B 73 (a t1 t1) phS))
abbrev phT:=B 145 (a (B 58 tZ (B 29 tZ tZ)) t0) Go
abbrev phU:=w AQ AQ
abbrev phV:=C 18 phU phU
abbrev phW:=B 29 mI tZ
abbrev qbW:=A 957 (D 392 (B 165 pgW pgW) (A 216 (L 108 (B 54 (c (d (a (w (n (D 2 rC (D 2 (ml 2 67 0 19 58 0) (e EZ fZ))) (j (b QM (b Aw (a Gd Ge))) (q Gf (c Bh (a pgX pgX))))) (A 6 (j (f pgZ pgZ) (t (c CA CA) (t (d Gg Gg) (g Dn lB)))) (j pg0 pg0))) rO) Gi) (d Gi Gi)) Gl) Gm) (L 108 Gm Gm))) (D 493 (B 232 phT phT) (B 145 (B 145 (B 58 (A 73 (E 36 phV phV) (B 73 t1 phS)) (B 29 phW phW)) Go) (a Go (a mI (a t0 t0)))))
lemma qkR:Aug 67 801 865 26818 0 0 0:=E 17889 (A 4593 (E 2168 X1 X1) (C 2133 (C 792 (D 834 YW YW) (D 396 ZQ ZQ)) qbB)) (E 9557 (C 3012 (C 2660 pc1 pc1) (A 1604 (C 704 pdU pdU) (E 740 (E 432 pd4 pd4) (E 370 pf4 pf4)))) (E 5669 (C 1944 pgA pgA) (E 3009 (E 1300 (C 680 pgN pgN) (E 650 Gc Gc)) (C 1679 (A 650 (E 340 pgV pgV) Gc) qbW))))
abbrev Gp:=a bM bM
abbrev phX:=d fH fH
abbrev phY:=a gW gW
abbrev iG:=d phY phY
abbrev t2:=my 2 20 10
abbrev phZ:=a (mz 3 20 3) (my 3 20 20)
abbrev ph0:=b j7 S0
abbrev Gq:=a (g t2 phZ) (c ph0 ph0)
abbrev ph1:=j (a Bs p5) (j (X 4 0 0 (V e2) e2) lX)
abbrev t3:=mz 4 18 3
abbrev ph2:=c bO bO
abbrev ph3:=a t3 ph2
abbrev iH:=mz 5 9 5
abbrev ph4:=my 5 9 9
abbrev cZ:=a iH ph4
abbrev t4:=a iH cZ
abbrev mJ:=a iH t4
abbrev t5:=b mJ mJ
abbrev ph5:=t (c (c (b (b Gp phX) iG) Gq) (c Gq Gq)) (f (c (d ph1 ph3) t5) (c t5 t5))
abbrev mK:=mz 4 17 3
abbrev t6:=W Bz bI
abbrev ph6:=g h9 bO
abbrev Gr:=mz 4 35 3
abbrev mL:=a Gr Gr
abbrev iI:=a Gr mL
abbrev Gs:=g (i (d mK (a mK eB)) (r ph6 ph6)) (d iI iI)
abbrev eP:=b p3 (c gU gU)
abbrev mM:=e (b bG bG) eP
abbrev ph7:=e eP eP
abbrev ph8:=i mM ph7
abbrev Gt:=mz 5 35 5
abbrev f7:=a Gt (my 5 35 35)
abbrev t7:=a Gt f7
abbrev t8:=a Gt t7
abbrev mN:=c t8 t8
abbrev Gu:=a mK (a mK mK)
abbrev t9:=a eD eD
abbrev ph9:=m (m d0 bL) (a cR t9)
abbrev Gv:=mz 4 10 3
abbrev piA:=c d6 d6
abbrev Gw:=d a8 a8
abbrev uA:=c dT dT
abbrev piB:=b AH uA
abbrev uB:=e Gw piB
abbrev piC:=e (b (d mM Gu) (b ph9 (g Gv (d Gv (a Gv piA))))) (d uB iI)
abbrev piD:=l piC piC
abbrev Gx:=mz 5 17 5
abbrev mO:=a Gx (my 5 17 17)
abbrev mP:=a Gx (a Gx mO)
abbrev uC:=b mP mP
abbrev piE:=c uC uC
abbrev Gy:=e mM mM
abbrev piF:=b Gu Gu
abbrev mQ:=z bL bL
abbrev piG:=my 4 16 4
abbrev Gz:=mz 4 5 3
abbrev GA:=a Gz Gz
abbrev GB:=d GA GA
abbrev piH:=f GB GB
abbrev uD:=a Gz GA
abbrev piI:=b uD uD
abbrev iJ:=d piI piI
abbrev piJ:=g piA iJ
abbrev mR:=z uD uD
abbrev piK:=b mR mR
abbrev GC:=c piK piK
abbrev piL:=b So (g Va qT)
abbrev piM:=E 1 kX kX
abbrev uE:=d AB e7
abbrev piN:=f uE uE
abbrev GD:=z uE uE
abbrev piO:=b GD GD
abbrev piP:=f gZ d2
abbrev piQ:=e piP piP
abbrev piR:=mz 4 21 1
abbrev piS:=a piR piR
abbrev GF:=d piS piS
abbrev piT:=k dB pU
abbrev piU:=d kZ kZ
abbrev GG:=my 5 21 21
abbrev uF:=a GG (a GG (a (mz 5 21 5) GG))
abbrev piV:=b (k (g (b kQ Bi) iJ) GC) (c uF uF)
abbrev mS:=mz 4 9 3
abbrev uG:=a mS mS
abbrev mT:=a mS uG
abbrev GH:=b mT mT
abbrev piW:=d ph1 GH
abbrev GI:=my 9 11 11
abbrev mU:=mz 9 11 9
abbrev GJ:=a mU GI
abbrev GK:=a GI (a GI GJ)
abbrev GM:=my 9 21 21
abbrev GN:=a (mz 9 21 9) GM
abbrev piX:=a GM GN
abbrev f8:=a GM piX
abbrev GO:=b (f (c piW t5) (f GK GK)) (c f8 f8)
abbrev piY:=c GF GF
abbrev piZ:=D 2 Bt (r kN kN)
abbrev pi0:=b BD BD
abbrev pi1:=i (c iG iG) (f piZ (d pi0 pi0))
abbrev pi2:=my 2 42 21
abbrev pi3:=b (b A8 kA) (a (mz 3 11 3) (my 3 11 11))
abbrev pi4:=a (my 4 42 42) (mz 4 42 4)
abbrev pi5:=my 2 21 0
abbrev pi6:=b (b cW RY) (d pi5 pi5)
abbrev pi7:=c pi6 pi6
abbrev pi8:=c pi7 pi7
abbrev dK:=a hY DZ
abbrev GP:=f dK dK
abbrev uH:=m aP GP
abbrev pi9:=g (my 3 20 7) (b uH (b GP GP))
abbrev pjA:=my 2 11 3
abbrev pjB:=b (d pjA pjA) (b a5 V2)
abbrev pjC:=a BB kZ
abbrev pjD:=b pjC pjC
abbrev mV:=mz 6 18 6
abbrev GQ:=mz 11 18 11
abbrev pjE:=my 18 22 22
abbrev f9:=mz 2 21 1
abbrev pjF:=n f9 pi3
abbrev pjG:=a (my 4 21 21) (mz 4 21 4)
abbrev pjH:=b pjF pjG
abbrev pjI:=mz 4 20 1
abbrev pjJ:=a pjI pjI
abbrev GR:=d pjJ pjJ
abbrev pjK:=b bL dF
abbrev iK:=d pjK pjK
abbrev pjL:=d dF dF
abbrev pjM:=b GR (b iK (b Gp pjL))
abbrev GS:=my 2 5 3
abbrev GU:=F 1 GS t6
abbrev uI:=F 1 GS GU
abbrev pjN:=b (b uI fH) kZ
abbrev pjO:=i GR (r pjN pjN)
abbrev mW:=f mJ mJ
abbrev GV:=b mW mW
abbrev pjP:=my 9 10 9
abbrev GW:=g aG l9
abbrev pjQ:=g aG GW
abbrev uJ:=g aG pjQ
abbrev uK:=f aL uJ
abbrev pjR:=a pjP (a pjP uK)
abbrev pjS:=h (v (c pjM pjM) (F 4 (my 4 41 12) (l pjO pjO))) (j (c GV GV) (t (f pjR pjR) (c piW (d GH GH))))
abbrev pjT:=E 7 pjS pjS
abbrev GX:=b mQ mQ
abbrev uL:=mz 4 6 3
abbrev pjU:=c hR hR
abbrev GY:=d uL (a uL pjU)
abbrev pjV:=m (a Ay Az) GY
abbrev iL:=j bG (H 2 bN (p a2 a2))
abbrev GZ:=q mS iL
abbrev pjW:=E 5 (l mN Gs) (s mN (s t8 (F 5 mL (A 4 (e GX pjV) (j (Z 9 1 0 (U (V (U W3))) GY) (D 3 mS GZ))))))
abbrev G0:=mz 5 11 5
abbrev G1:=my 5 11 11
abbrev pjX:=a G0 G1
abbrev pjY:=a G0 (a G0 pjX)
abbrev gA:=k (g j8 iG) (c pjY pjY)
abbrev pjZ:=b phX (a bZ bZ)
abbrev G2:=g fI a5
abbrev dL:=d cK cK
abbrev G3:=mz 4 7 3
abbrev G4:=a G3 G3
abbrev pj0:=a G3 G4
abbrev pj1:=m dL (d pj0 pj0)
abbrev uM:=mz 5 9 4
abbrev pj2:=b (b (f (d iL mT) (a uM (a uM l9))) mW) f8
abbrev pj3:=C 6 (i (f gA gA) (u gA (u (c pjZ pjZ) (f (B 2 (k (c kE kE) Um) (G 2 bE (E 1 G2 G2))) pj1)))) (h pj2 pj2)
abbrev G5:=mz 5 69 5
abbrev pj4:=a G5 (my 5 69 69)
abbrev pj5:=a G5 (a G5 pj4)
abbrev pj6:=c pj5 pj5
abbrev G6:=mz 5 7 5
abbrev pj7:=a G6 (my 5 7 7)
abbrev pj8:=a G6 (a G6 pj7)
abbrev G7:=g j8 (f pj8 pj8)
abbrev uN:=f G7 G7
abbrev G8:=a e2 bG
abbrev pj9:=j (b G8 G8) GZ
abbrev pkA:=b iK piU
abbrev uO:=d mT mT
abbrev G9:=my 9 13 13
abbrev Ha:=k (g iL uO) (a G9 (a G9 (a (mz 9 13 9) G9)))
abbrev pkB:=h Ha Ha
abbrev Hb:=mr 3 4
abbrev uP:=a f2 f2
abbrev pkC:=x hD (z aP uP)
abbrev Hc:=x dL mR
abbrev Hd:=my 5 13 13
abbrev pkD:=a Hd (a Hd (a (mz 5 13 5) Hd))
abbrev iM:=Z 12 0 0 (U (V (U dP))) e3
abbrev iN:=b kT p6
abbrev uQ:=mz 11 11 11
abbrev pkE:=mr 4 5
abbrev pkF:=i G7 (f (m (B 1 pkE pkE) ph9) pj1)
abbrev He:=mz 11 17 11
abbrev Hf:=my 17 23 23
abbrev Hg:=my 9 23 23
abbrev Hh:=b (k (g iL mJ) GK) (a Hg (a Hg (a (mz 9 23 9) Hg)))
abbrev pkG:=h Hh Hh
abbrev pkH:=C 6 (b (f (g mM mP) (a He (a He (a He (my 11 17 17))))) (a Hf (a Hf (a (mz 17 23 17) Hf)))) pkG
abbrev pkI:=b SN iK
abbrev pkJ:=mz 4 22 1
abbrev pkK:=a pkJ pkJ
abbrev pkL:=d pkK pkK
abbrev pkM:=C 6 (h (b (c pkI pkI) (c pkL pkL)) Hh) pkG
abbrev pkN:=mz 4 69 3
abbrev pkO:=a pkN pkN
abbrev pkP:=Z 12 0 0 (U (V (U e4))) (V (U e4))
abbrev mX:=m e4 pkP
abbrev pkQ:=b mX mX
abbrev iO:=b iN pkQ
abbrev pkR:=d mL mL
abbrev iP:=e a8 h9
abbrev pkS:=b kT mX
abbrev Hi:=b pkS pkS
abbrev uR:=e eF h9
abbrev pkT:=mz 4 16 3
abbrev pkU:=a pkT pkT
abbrev Hj:=d pkU pkU
abbrev pkV:=mz 4 37 3
abbrev pkW:=a pkV pkV
abbrev pkX:=C 6 (b (d pkO pkO) (b iO pkR)) (j (g (i (b Bv (c eF eF)) (p iP iP)) (b Hi pkR)) (g (e (p uR uR) uB) (b (b Hj iN) (d pkW pkW))))
abbrev Hk:=e uB uB
abbrev Hl:=mz 7 35 7
abbrev Hm:=a Hl (a Hl (my 7 35 35))
abbrev pkY:=a Hl Hm
abbrev Hn:=b pkY pkY
abbrev Ho:=mz 4 70 3
abbrev uS:=a Ho Ho
abbrev pkZ:=T 1 eF h9
abbrev pk0:=e pkZ uR
abbrev pk1:=d ph8 mL
abbrev pk2:=b iI iI
abbrev pk3:=b pk2 pk2
abbrev mY:=x aU bH
abbrev pk4:=a mY UB
abbrev pk5:=a eD (X 5 0 0 eD (V cR))
abbrev pk6:=mz 5 17 4
abbrev uT:=Z 2 0 0 (U (V (U dR))) (V (U dR))
abbrev Hp:=Z 1 0 0 (U (V uT)) (V uT)
abbrev mZ:=c a2 Hp
abbrev m0:=g d0 a6
abbrev pk7:=b mZ m0
abbrev m1:=g cC aV
abbrev pk8:=E 1 fC fC
abbrev pk9:=b (d G4 G4) (b iM iM)
abbrev plA:=b pk9 pk9
abbrev plB:=c iK iK
abbrev Hq:=Z 12 0 0 (U (V (U gV))) iM
abbrev Hr:=b kT (b e3 Hq)
abbrev Hs:=b a8 bO
abbrev plC:=g (my 4 9 7) p6
abbrev uU:=W aQ aQ
abbrev Ht:=b UR aR
abbrev Hu:=e cG Ht
abbrev Hv:=s (c (D 2 uS Hk) (g (c uU uU) (d uS uS))) (c (D 5 Ho (i (d (i bU FF) (b h6 fO)) (r Hu Hu))) Hn)
abbrev Hw:=b cF aL
abbrev Hx:=e aS Hw
abbrev gB:=a (mz 3 34 3) (my 3 34 34)
abbrev uV:=b qE cZ
abbrev Hy:=b (b uV mO) f7
abbrev plD:=c Hy Hy
abbrev plE:=b a5 Yx
abbrev plF:=b (d cN cN) plE
abbrev plG:=g f9 (g f9 plF)
abbrev plH:=g f9 plG
abbrev Hz:=g f9 plH
abbrev plI:=g f9 (g f9 Hz)
abbrev plJ:=a (my 12 21 21) (mz 12 21 12)
abbrev plK:=c Hz plJ
abbrev plL:=f (c plI plI) plK
abbrev plM:=a (mz 21 35 21) (my 21 35 35)
abbrev plN:=c (c (c (h (e (b f4 aS) Hx) (j gB (j aI rM))) Hy) plD) (b plL plM)
abbrev m2:=mz 2 41 1
abbrev HA:=g m2 (g m2 (g m2 (b (d t2 t2) plF)))
abbrev HB:=a (mz 9 10 9) (my 9 10 10)
abbrev plO:=h (c (g m2 (g m2 HA)) (c HA HA)) (c (b (b (f (h aL lJ) cZ) HB) GN) (a (mz 9 41 9) (my 9 41 41)))
abbrev plP:=p gZ gZ
abbrev HC:=mz 5 18 5
abbrev eQ:=a HC (my 5 18 18)
abbrev plQ:=a (my 10 35 35) (mz 10 35 10)
abbrev HD:=b iF d5
abbrev plR:=b HD HD
abbrev plS:=f bE bE
abbrev plT:=a (mz 5 36 5) (my 5 36 36)
abbrev HF:=b (b (b plS cZ) eQ) plT
abbrev plU:=c HF HF
abbrev plV:=c (c (c (h (i plR (i aS (e hC hC))) (j gB (j aI B4))) HF) plU) (b (f (c plG (a (my 10 21 21) (mz 10 21 10))) (c Hz (a (mz 13 21 13) (my 13 21 21)))) (a (mz 21 36 21) (my 21 36 36)))
abbrev HG:=f cR cR
abbrev plW:=c hN HG
abbrev HH:=k a5 pj7
abbrev m3:=f HH HH
abbrev plX:=a (my 10 18 18) (mz 10 18 10)
abbrev plY:=b (f plW m3) plX
abbrev HI:=c plY plY
abbrev iQ:=W cF aL
abbrev m4:=e aS iQ
abbrev plZ:=e k7 k7
abbrev pl0:=i eO plZ
abbrev pl1:=b dY eN
abbrev uW:=m aU plS
abbrev pl2:=b uW (k bE uW)
abbrev c0:=mz 2 11 1
abbrev uX:=g c0 plE
abbrev pl3:=g c0 (c uX uX)
abbrev pl4:=s (b HI HI) (c (c (h (e m4 m4) (e pl0 pl1)) (b (b pl2 eQ) f7)) (b (b (f pl3 (c uX pl3)) (a GQ (my 11 18 18))) (a (mz 11 35 11) (my 11 35 35))))
abbrev uY:=d g5 g5
abbrev iR:=b uY (b BF dA)
abbrev gC:=b bF dA
abbrev eR:=b gC gC
abbrev pl5:=b iR eR
abbrev pl6:=b CZ aL
abbrev c1:=d eA eA
abbrev HJ:=b (e aS pl6) c1
abbrev pl7:=e pl5 (b HJ eR)
abbrev c2:=b aH c1
abbrev HK:=b c2 c2
abbrev pl8:=b f3 f3
abbrev m5:=b pl8 c1
abbrev pl9:=c m5 m5
abbrev b8:=a (mz 3 35 3) (my 3 35 35)
abbrev HL:=c aH aH
abbrev HN:=b (g (mr 2 35) b8) HL
abbrev iS:=b B2 c1
abbrev uZ:=h (b pl5 HK) (i (e pl9 HN) (l HK (e iS iS)))
abbrev u0:=h (p pl7 pl7) uZ
abbrev HO:=s u0 u0
abbrev pmA:=C 11 HO (C 6 u0 (h uZ uZ))
abbrev pmB:=A 41 (A 20 (E 11 (E 5 plN plN) (s (j plO plO) (b (f (c (c (b (b (F 4 dW (i plP plP)) cZ) eQ) f7) plQ) plM) (a (mz 35 41 35) (my 35 41 41))))) (E 10 (E 5 plV plV) (E 5 pl4 pl4))) (C 21 (C 10 HO HO) pmA)
abbrev qdU:=B 164 (A 117 (A 58 (C 30 (A 15 (E 7 (t ph5 ph5) (t (l Gs Gs) (c (c (d ph8 iI) t8) mN))) (C 7 (v piD piD) (A 5 (l piE (l uC (d Gy piF))) (E 4 (c (g (mr 4 20) (k (Z 10 0 0 (V (U Az)) (U mQ)) (g piG (b piH piH)))) (k piJ GC)) (l (F 2 (b piL piL) (b (x piM (d piN piN)) (d piO piO))) (k (g piQ iJ) GC)))))) (A 15 (E 7 (h (h (F 2 (b (g (my 2 18 15) Wd) (a (mz 4 24 1) (my 4 24 6))) (i GF (b (r piT piT) piU))) piV) GO) (h (A 4 (c piY piY) (l pi1 pi1)) GO)) (E 9 (h (a (c (c (n pi2 (b pi3 (a (mz 3 21 3) (my 3 21 21)))) pi4) (a (my 8 42 42) (mz 8 42 8))) (c pi8 pi8)) (h (b (a (my 8 20 18) (c pi9 pi9)) (g (d pjB pjB) (d pjD pjD))) piV)) (h (B 6 (b (f (c aA (a mV mV)) (a GQ GQ)) (a pjE pjE)) (h (c pjH (a (mz 5 42 5) (my 5 42 42))) (c pjH (g pi2 pi4)))) GO)))) (C 30 (A 14 pjT pjT) (A 16 (E 7 pjW pjW) (E 8 pj3 pj3)))) (C 54 (A 32 (C 31 (b (c pj6 pj6) (b (f (c (c GR (d (my 4 20 5) (b j9 j9))) GV) (f uN uN)) (c mN mN))) (A 16 (A 9 (C 6 piE (C 6 uC (D 6 piF (j pj9 pj9)))) (E 6 (h (c pkA pkA) Ha) pkB)) (A 8 (E 6 (c (b (x (H 1 Hb (m Hb pkC)) Hc) (f Hc Hc)) (k piJ (c pkD pkD))) pkB) (E 4 (f (v iN (g Wx iN)) (k (g (ml 4 11 0 33 3 0) (a G1 (a G1 pjX))) (a uQ (a uQ (X 0 0 0 (V uQ) uQ))))) (l pkF pkF))))) (A 18 (E 7 pkH pkH) (E 9 pkM pkM))) (C 28 (A 14 (C 6 pkX pkX) (C 10 (g (B 4 (mz 4 140 3) (i Hk Hk)) (b Hn Hn)) (c (A 6 (D 4 uS (l pk0 pk0)) (j pk1 pk1)) (d pk3 pk3)))) (A 14 (A 7 (A 4 (h (b gA gA) (h (b (b (m (g QF QG) pk4) (b pk5 pk5)) (a pk6 (a pk6 Cb))) (g (i (b pk7 m1) (F 2 (my 2 18 10) (i aR (b pk8 aW)))) plA))) (v (b (f plB plB) (g (c BK BK) (c Hr Hr))) (v (b Hj Hr) (F 4 (c Hs Hs) (i (b piZ plC) (i plC (B 2 (a uM uM) TH))))))) Hv) (A 7 Hv Hv))))) (B 82 pmB pmB)
abbrev pmC:=mz 2 82 2
abbrev pmD:=k aC dI
abbrev pmE:=b dI pmD
abbrev pmF:=b (b dI dI) pmE
abbrev pmG:=mz 9 82 9
abbrev pmH:=mz 19 82 19
abbrev pmI:=mz 36 82 34
abbrev pmJ:=mz 70 82 67
abbrev pmK:=my 82 139 132
abbrev pmL:=my 82 279 265
abbrev pmM:=b (b (f (c (c (c (g pmC (g pmC pmF)) (a pmG pmG)) (a pmH pmH)) (a pmI pmI)) (a pmJ pmJ)) (a pmK pmK)) (a pmL pmL)
abbrev iT:=b bB bB
abbrev gD:=k aC iT
abbrev m6:=d aF aF
abbrev u1:=b b0 aA
abbrev pmN:=d aK aK
abbrev pmO:=j (d a4 a4) (H 3 g2 UF)
abbrev HQ:=j pmN pmO
abbrev HR:=b aW aB
abbrev u2:=b HR dI
abbrev HS:=b (b HQ tR) (d u2 u2)
abbrev HT:=T 0 e3 e3
abbrev pmP:=b HT (d uG uG)
abbrev pmQ:=X 12 0 0 (V dP) gV
abbrev pmR:=z pmQ pmQ
abbrev pmS:=m e4 pmR
abbrev HU:=b pmS pmS
abbrev pmT:=b pmP HU
abbrev pmU:=b pmT iO
abbrev eS:=b c6 aA
abbrev HV:=b aF eS
abbrev pmV:=i HV (i eS (i fS (b pcH d7)))
abbrev u3:=b iO iO
abbrev HW:=d (D 2 pmV pmV) (b (b plA pmT) u3)
abbrev u4:=b dC aA
abbrev HX:=e aF u4
abbrev pmW:=b (m aT aB) hU
abbrev m7:=b pmW a7
abbrev pmX:=e HX m7
abbrev pmY:=b pmP pkQ
abbrev m8:=d cH cH
abbrev pmZ:=b (m dB m8) (b m8 m8)
abbrev m9:=W e3 GB
abbrev pm0:=b HT m9
abbrev pm1:=c aA (a t3 t3)
abbrev pm2:=b (d pmZ pm0) (a pm1 pm1)
abbrev pm3:=i (d HS u3) (e pm2 pm2)
abbrev HY:=b pK aR
abbrev nA:=e aI HY
abbrev pm4:=e aI Ht
abbrev HZ:=b pm4 b8
abbrev iU:=a (mz 3 69 3) (my 3 69 69)
abbrev pm5:=e aI (b pK bR)
abbrev H0:=b pm5 b8
abbrev pm6:=e (e (e gB nA) HZ) (e iU H0)
abbrev b9:=b aI (b DP aB)
abbrev nB:=b b9 b8
abbrev H1:=b iU nB
abbrev H2:=a (mz 3 70 3) (my 3 70 70)
abbrev pm7:=mz 6 34 6
abbrev H3:=g aF m6
abbrev iV:=a pm7 (a pm7 H3)
abbrev H4:=my 3 5 0
abbrev H5:=Z 0 0 0 (U (V (U hY))) (d H4 (a H4 H4))
abbrev nC:=d dQ H5
abbrev pm8:=mz 6 14 6
abbrev iW:=mr 5 6
abbrev dM:=g Yk l0
abbrev H6:=z nC nC
abbrev pm9:=m iW (m dM H6)
abbrev pnA:=e pm9 pm9
abbrev H7:=c cK cK
abbrev c3:=Z 6 0 0 (U (V (U eH))) dK
abbrev u5:=d H7 (z c3 c3)
abbrev H8:=mz 6 10 6
abbrev H9:=g aB pR
abbrev nD:=a H8 (a H8 H9)
abbrev pnB:=a iW dM
abbrev pnC:=mz 6 6 6
abbrev nE:=g aM rD
abbrev pnD:=a pnC nE
abbrev Ia:=a pnC pnD
abbrev Ib:=b Ia Ia
abbrev Ic:=a dM dM
abbrev u6:=z Ic Ic
abbrev pnE:=z u5 u5
abbrev Ie:=e u6 (m iW pnE)
abbrev nF:=a mV (a mV iC)
abbrev pnF:=b Ie nF
abbrev pnG:=e (i (b (z nC u5) nD) (b (L 1 pnB pnB) Ib)) pnF
abbrev If:=j (i iV (i (m nC (a pm8 (a pm8 Vf))) pnA)) pnG
abbrev u7:=mz 6 9 5
abbrev iX:=a u7 (a u7 u7)
abbrev iY:=b (j u6 (a pW iX)) nF
abbrev pnH:=mz 5 15 4
abbrev pnI:=a pnH pnH
abbrev Ig:=b nD nD
abbrev pnJ:=b (d (b hF (a (mz 5 8 5) (my 5 8 8))) (a pnI pnI)) Ig
abbrev pnK:=b iY pnJ
abbrev pnL:=D 21 (j (c pm6 (b H1 (b (b (b h6 h6) b8) H2))) uZ) (A 11 (A 5 If If) (A 6 If (j pnK pnG)))
abbrev pnM:=D 27 (A 9 (A 4 (d (j (i m6 (r u1 u1)) HS) (b (b (b iN iN) iO) pmU)) HW) (A 5 (d (D 2 pmX pmX) (b (b Hi pmY) u3)) pm3)) pnL
abbrev Ih:=C 45 pnM pnM
abbrev pnN:=A 4 (d (j (i m6 (r u4 u4)) HS) (b (b Hi iO) pmU)) HW
abbrev pnO:=A 5 HW pm3
abbrev pnP:=A 18 (D 9 pnN pnN) (D 9 pnO pnO)
abbrev pnQ:=e m5 iS
abbrev pnR:=h (e pnQ pnQ) pm6
abbrev pnS:=b mY mY
abbrev u8:=b UC eQ
abbrev nG:=b u8 f7
abbrev nH:=a (mz 5 70 5) (my 5 70 70)
abbrev pnT:=my 10 278 266
abbrev pnU:=my 2 139 8
abbrev pnV:=my 2 70 5
abbrev pnW:=d pnV pnV
abbrev pnX:=my 2 17 1
abbrev Ii:=b (d pnX pnX) RZ
abbrev pnY:=my 2 35 0
abbrev iZ:=b (d pnU pnU) (b pnW (b Ii (d pnY pnY)))
abbrev u9:=c iZ iZ
abbrev pnZ:=c u9 u9
abbrev pn0:=b u2 u2
abbrev pn1:=b HX pn0
abbrev Ij:=m aE kI
abbrev vA:=b Ij g9
abbrev pn2:=b vA aA
abbrev Ik:=b aF pn2
abbrev dN:=b aF mB
abbrev c4:=b a7 a7
abbrev vB:=i (b pn1 (b Ik dN)) (e pn1 (b (b (b (b Bn aB) aA) mB) c4))
abbrev Il:=D 3 vB vB
abbrev vC:=F 12 vB (C 6 Il Il)
abbrev pn3:=B 15 (A 5 (c pnR (b (b pj4 nG) (b (b (b uV uV) f7) nH))) u0) (B 15 (b (a pnT pnT) (c iZ pnZ)) vC)
abbrev pn4:=C 25 pn3 pn3
abbrev pn5:=c plH plJ
abbrev pn6:=f (c (c pjF pjG) GN) plK
abbrev pn7:=b (b (k G2 cR) cZ) eQ
abbrev pn8:=p pn7 pn7
abbrev Im:=g c0 (g c0 (g c0 (g c0 (g c0 uX))))
abbrev pn9:=b (f Im Im) (a (mz 11 19 11) (my 11 19 19))
abbrev Io:=a (my 10 17 17) (mz 10 17 10)
abbrev poA:=i Io (u HB (c (l d5 (r Fg Fg)) HG))
abbrev poB:=b (k (a (my 4 11 11) (mz 4 11 4)) (f (d c0 c0) (g c0 Im))) (a (mz 11 20 11) (my 11 20 20))
abbrev poC:=k a5 rK
abbrev poD:=f poC poC
abbrev poE:=b (b Io (f Db poD)) plQ
abbrev poF:=b plD poE
abbrev poG:=f dQ (f aW aW)
abbrev poH:=b poG F2
abbrev Ip:=a (my 6 35 35) (mz 6 35 6)
abbrev Iq:=c c2 c2
abbrev poI:=e (b (b poH poH) Ip) (c iS Iq)
abbrev poJ:=my 42 278 266
abbrev poK:=c iZ u9
abbrev poL:=c iZ (c poK poK)
abbrev poM:=F 6 vB Il
abbrev poN:=d iG iG
abbrev nI:=mz 8 9 7
abbrev poO:=a nI nI
abbrev Ir:=b (t (d poN poN) (z (q nI (q nI (c (d Dn Gg) Ct))) (a nI (a poO poO)))) (a gA gA)
abbrev poP:=mz 3 5 1
abbrev poQ:=d (b GU (a poP poP)) aB
abbrev poR:=my 5 10 1
abbrev poS:=a poR poR
abbrev poT:=a poS poS
abbrev Is:=a mW mW
abbrev vD:=f (a (p poQ poQ) (d poT poT)) Is
abbrev It:=my 4 10 3
abbrev poU:=my 4 10 2
abbrev poV:=c (a (mr 4 10) It) (a poU poU)
abbrev nJ:=mz 5 5 5
abbrev Iu:=X 0 0 0 (V nJ) nJ
abbrev poW:=a nJ (a nJ Iu)
abbrev poX:=f poW poW
abbrev vE:=i vD (u Is (d (B 1 poV poV) (d poX poX)))
abbrev poY:=v vE vE
abbrev vF:=mr 6 8
abbrev Iv:=B 1 vF vF
abbrev Iw:=a eG dL
abbrev Ix:=d eG Iw
abbrev nK:=g eG Ix
abbrev poZ:=A 16 (A 8 (h Ir Ir) poY) (A 8 (E 4 (u vD vD) (E 4 (a uN uN) (D 4 (d HU HU) (b (z (B 2 Iv Iv) (z nK nK)) (d uO uO))))) poY)
abbrev po0:=my 4 8 1
abbrev po1:=mr 4 6
abbrev Iy:=my 4 6 2
abbrev po2:=a po1 Iy
abbrev po3:=mz 8 10 2
abbrev po4:=g gW (d j8 j8)
abbrev po5:=i vD (u Is (d (a (u (a po0 po0) (E 1 po2 po2)) (a po3 po3)) (d po4 po4)))
abbrev po6:=A 4 po5 vE
abbrev po7:=d mP mP
abbrev po8:=e (p lM lM) eP
abbrev po9:=c h8 h8
abbrev ppA:=a iH (a iH iH)
abbrev ppB:=b ppA ppA
abbrev ppC:=A 15 (A 8 (A 4 Ir po5) po6) (A 7 po6 (j vE (j (d po7 po7) (d (a (c po8 po9) (c aA (a HC HC))) (d iC (d ppB ppB))))))
abbrev ppD:=A 60 (A 30 poZ poZ) (C 30 ppC ppC)
abbrev ppE:=my 3 11 9
abbrev ppF:=a ppE ppE
abbrev ppG:=a (my 4 8 2) e8
abbrev ppH:=m Un ppG
abbrev vG:=B 2 (mz 8 21 2) (i (c j9 j9) (l (d ppF ppF) ppH))
abbrev ppI:=c (D 2 vG vG) (a f8 f8)
abbrev ppJ:=A 4 ppI ppI
abbrev Iz:=mz 4 42 1
abbrev ppK:=a Iz Iz
abbrev ppL:=d ppK ppK
abbrev IA:=d ppL ppL
abbrev ppM:=i vG vG
abbrev ppN:=D 4 IA ppM
abbrev ppO:=my 2 42 39
abbrev nL:=n ppO (n ppO (j (b sK sK) (j sK (n h3 (n h3 (n h3 (b pC kI)))))))
abbrev ppP:=my 2 21 7
abbrev ppQ:=my 2 12 2
abbrev ppR:=b (d ppP ppP) (b cW (d ppQ ppQ))
abbrev vH:=d ppR ppR
abbrev ppS:=a nL (c vH vH)
abbrev ppT:=b uF uF
abbrev IB:=d ppT ppT
abbrev ppU:=d ppS IB
abbrev ppV:=h ppN ppU
abbrev ppW:=q nL nL
abbrev IC:=d ppW IB
abbrev ID:=my 7 21 21
abbrev ppX:=a ID (a ID (a (mz 7 21 7) ID))
abbrev ppY:=b ppX ppX
abbrev ppZ:=d nL (d ppY ppY)
abbrev i0:=C 7 (C 6 (d ppS IA) IC) (h (d ppM IB) ppZ)
abbrev pp0:=E 16 i0 i0
abbrev pp1:=A 32 (E 16 (C 7 ppJ ppV) i0) pp0
abbrev pp2:=mz 8 42 2
abbrev pp3:=g Iz (d vH vH)
abbrev pp4:=b f8 f8
abbrev pp5:=my 2 278 78
abbrev pp6:=my 2 139 39
abbrev pp7:=my 2 70 21
abbrev pp8:=my 2 35 7
abbrev pp9:=d pp8 pp8
abbrev pqA:=W eF eF
abbrev gE:=b Bc aL
abbrev pqB:=b pqA (b gE bO)
abbrev IE:=b pqA Hs
abbrev nM:=b aQ aQ
abbrev pqC:=b IE nM
abbrev i1:=e a8 k8
abbrev pqD:=mz 4 69 2
abbrev IF:=a pqD pqD
abbrev IG:=mz 4 17 2
abbrev vI:=a IG IG
abbrev pqE:=b hH AG
abbrev pqF:=mz 4 35 2
abbrev vJ:=a pqF pqF
abbrev pqG:=e IF (b (e vI (b pqE k3)) vJ)
abbrev nN:=e (a (my 4 69 69) (mz 4 69 4)) HN
abbrev vK:=b gC c1
abbrev pqH:=b iR vK
abbrev pqI:=b Y9 dA
abbrev IH:=e pqH (b (b pqI c1) c2)
abbrev pqJ:=r IH IH
abbrev pqK:=A 4 (i (r pqG pqG) (B 1 nN nN)) (D 2 pqJ pqJ)
abbrev pqL:=F 16 (F 2 (b (d pp5 pp5) (b (d pp6 pp6) (b (d pp7 pp7) (b Dc pp9)))) (e (b (e pqB (W uR aQ)) pqC) (e pqC (b (W i1 aQ) nM)))) (C 8 pqK pqK)
abbrev pqM:=C 18 pqL pqL
abbrev vL:=b pl8 (b aS h8)
abbrev pqN:=e vL (b Hx aH)
abbrev pqO:=b mC aH
abbrev i2:=b aH aH
abbrev vM:=b pqN (b pqO i2)
abbrev pqP:=p vM vM
abbrev pqQ:=b qM aL
abbrev pqR:=b pqQ dA
abbrev vN:=b pqR aH
abbrev pqS:=b vN i2
abbrev pqT:=b gB (b cG eN)
abbrev vO:=e aI FG
abbrev pqU:=b vO b8
abbrev pqV:=A 5 (h pqP (l vM pqP)) (c (h (e pqN pqS) (i (e pqT pqU) (e H0 H0))) (b (b (b (b (b cR cZ) eQ) (a (mz 5 37 5) (my 5 37 37))) nG) (b nG nG)))
abbrev pqW:=C 10 pqV pqV
abbrev pqX:=C 20 pqW pqW
abbrev II:=e vM (e (b vL eR) pqS)
abbrev IJ:=D 2 II II
abbrev vP:=b h6 aA
abbrev IK:=b aF vP
abbrev pqY:=b u1 a7
abbrev IL:=b aF a7
abbrev pqZ:=b (b lK aA) a7
abbrev vQ:=s IJ (n II (i (b (e IK pqY) (b IL c4)) (e (e (b aF (b bV aA)) pqY) (b pqZ c4))))
abbrev pq0:=o vQ vQ
abbrev pq1:=D 36 vQ (B 18 pq0 pq0)
abbrev pq2:=C 45 pq1 pq1
abbrev IM:=w (v IJ IJ) vQ
abbrev pq3:=B 17 IM IM
abbrev pq4:=B 68 IM (B 34 pq3 pq3)
abbrev pq5:=D 85 pq4 pq4
abbrev pq6:=mz 34 34 18
abbrev pq7:=g aJ f6
abbrev IN:=f bC pq7
abbrev vR:=f IN IN
abbrev pq8:=f vR vR
abbrev cA:=my 3 34 17
abbrev eT:=a cA cA
abbrev i3:=d eT eT
abbrev pq9:=g cA (a (mz 4 34 3) (c hT hT))
abbrev IP:=g cA (g cA (g cA pq9))
abbrev vS:=g cA IP
abbrev prA:=c i3 (g eT vS)
abbrev IQ:=my 19 34 17
abbrev prB:=a IQ (a IQ IQ)
abbrev gF:=my 3 17 9
abbrev prC:=D 3 gF (b lN aB)
abbrev vT:=z aP aP
abbrev prD:=a (my 3 9 8) k4
abbrev nO:=b prC TQ
abbrev prE:=d cA eT
abbrev i4:=my 11 34 17
abbrev IR:=a i4 i4
abbrev vU:=a i4 IR
abbrev prF:=g fI bE
abbrev nP:=e gV prF
abbrev prG:=c nP uA
abbrev prH:=l (e prG prG) (l (b uA uA) (F 2 (my 2 18 13) ph7))
abbrev prI:=my 2 17 3
abbrev nQ:=b (d prI prI) Wa
abbrev prJ:=d i1 nQ
abbrev gG:=b bV fO
abbrev prK:=i b0 FF
abbrev i5:=b rG bO
abbrev IT:=s (g nQ (c gG gG)) (s (d i5 i5) (n (e fT k8) prK))
abbrev prL:=mz 34 35 21
abbrev gH:=my 5 34 17
abbrev vV:=a gH gH
abbrev gI:=a gH vV
abbrev IU:=c gI (c prE vS)
abbrev IV:=c (n cA nO) pq9
abbrev nR:=my 9 34 17
abbrev IW:=a nR nR
abbrev IX:=a nR IW
abbrev IY:=my 20 34 17
abbrev IZ:=my 6 17 9
abbrev vW:=b (a IZ IZ) aD
abbrev prM:=a vW vW
abbrev prN:=my 12 17 11
abbrev prO:=h prM (a (c (l eM (p eM eM)) (b aD p1)) (b (a prN prN) iA))
abbrev I0:=t (a (my 17 34 19) IU) prO
abbrev prP:=A 9 (A 21 (a (a pq6 pq6) (a pq8 (f prA prB))) (B 10 (E 8 (c (c nO prE) vU) (B 8 (my 18 34 23) (E 4 prH prH))) (a (s (h (p prJ prJ) (h gG (c prK gG))) IT) (a prL prL)))) (B 6 (b (t IU (c IV IX)) (f prA (a IY (a IY IY)))) (j I0 I0))
abbrev I1:=my 2 17 11
abbrev prQ:=g eT IP
abbrev vX:=p f1 f1
abbrev prR:=l i3 (B 2 (my 4 34 28) vX)
abbrev I2:=c gI gI
abbrev prS:=c i3 i3
abbrev I3:=i (u (c (c nO gI) vS) (c prR I2)) (f (l prS prR) prB)
abbrev vY:=b gE gE
abbrev prT:=b (b vY aH) eR
abbrev prU:=b i2 i2
abbrev prV:=my 2 139 14
abbrev prW:=my 2 35 5
abbrev I4:=W lM aL
abbrev prX:=e aS I4
abbrev prY:=b (b IK c4) (b c4 c4)
abbrev nS:=b u4 a7
abbrev prZ:=b Hx c1
abbrev pr0:=b prZ c2
abbrev I5:=i (e (d iR iR) (b (e vI (b WH k3)) vJ)) (r pr0 pr0)
abbrev pr1:=e aF u1
abbrev pr2:=b hM hM
abbrev i6:=b pr1 (b aF (b pr2 pr2))
abbrev pr3:=b pmW eS
abbrev pr4:=e pr3 pr3
abbrev vZ:=mz 2 69 1
abbrev I6:=d vZ vZ
abbrev pr5:=b I6 c2
abbrev pr6:=mz 4 34 2
abbrev I7:=a pr6 pr6
abbrev pr7:=b pqI aH
abbrev pr8:=e (b I7 Bm) (d pr7 eR)
abbrev pr9:=r pr8 pr8
abbrev I8:=T 0 kT m9
abbrev psA:=e (e mC B2) vN
abbrev psB:=g psA (b (b lV mB) c4)
abbrev psC:=b hE hE
abbrev psD:=d psC psC
abbrev psE:=e psD pjV
abbrev psF:=mz 2 10 2
abbrev v0:=g psF aB
abbrev psG:=b psE (b (T 0 mQ mQ) (d v0 v0))
abbrev psH:=mz 6 14 3
abbrev psI:=m aG (c bB (a psH psH))
abbrev v1:=b psI (b rQ rQ)
abbrev psJ:=c (r psG psG) (a v1 v1)
abbrev psK:=i psJ psJ
abbrev I9:=A 61 (A 30 prP prP) (B 33 (A 14 (A 7 (A 4 (f (h IP IV) IU) (t (c (g (b (F 1 I1 g0) rT) gI) prQ) (c IV vS))) I3) (A 7 I3 I3)) (C 16 (B 12 (h (l (b (d prT prT) (d prU prU)) (D 2 (b (d prV prV) (b (b (d prW prW) Ii) pnW)) (e (e vL (b prX aH)) (b (b m4 aH) i2)))) (h prY (c (i (e IK nS) (e nS nS)) prY))) (C 6 (h I5 I5) (h (i i6 pr4) (n (b pr5 HK) I5)))) (A 8 (v (D 2 pr9 pr9) (F 4 (b (b (b I8 I8) pmY) u3) (B 2 psB psB))) (A 4 psK psK))))
abbrev psL:=B 242 I9 (B 121 I9 I9)
abbrev qeR:=C 1398 (B 697 (B 369 qdU (B 369 pmM (C 189 (C 90 Ih Ih) (C 99 Ih (C 63 pnP (F 36 pnL pnP)))))) (B 492 (C 105 (C 50 pn4 pn4) (B 63 (A 21 (C 7 (A 7 (A 4 (j (f pn5 pn5) pn6) (c (i pn8 pn8) (b pn9 pn9))) (A 4 (j plL pn6) (c (i poA poA) (b poB poB)))) (C 7 (b poF poF) (l pnR (e poI poI)))) pmA) (B 63 (b (a poJ poJ) (c pnZ (c u9 (c iZ (c poL poL))))) (C 33 (C 15 vC vC) (C 18 vC (w poM poM)))))) (B 492 pmM (C 252 (C 120 ppD ppD) (A 126 (A 63 pp1 pp1) (A 63 (A 32 (E 16 (C 7 ppJ (h ppN ppZ)) i0) pp0) (A 31 (E 16 (w ppV (h IC (d (a nL (a pp2 pp2)) (d pp3 pp3)))) i0) (E 15 i0 (w (c (D 6 IA ppW) (a pp4 pp4)) (h IC ppU)))))))))) (C 726 (B 340 (B 180 (B 80 (C 36 pqM pqM) (B 40 pqX pqX)) (C 90 pq2 pq2)) (C 170 pq5 pq5)) (D 363 psL psL))
abbrev psM:=b pqO eR
abbrev Ja:=e (b (e (b plR aH) pr7) psM) (e psM (b vN eR))
abbrev Jb:=b vA vA
abbrev Jc:=b Jb b8
abbrev psN:=e Jc pqU
abbrev psO:=b aW aR
abbrev Jd:=b pl1 b8
abbrev v2:=i (b psN (b (b (b psO eN) (a (mz 3 37 3) (my 3 37 37))) nB)) (e psN (b Jd nB))
abbrev Je:=h Ja v2
abbrev psP:=y Je Je
abbrev Jf:=b m4 c1
abbrev Jg:=e (b (e iR Jf) pqH) IH
abbrev nT:=b IL dN
abbrev psQ:=b pqZ dN
abbrev nU:=i (b i6 nT) (e i6 psQ)
abbrev i7:=s (D 2 Jg Jg) (n Jg nU)
abbrev psR:=my 3 139 127
abbrev Jh:=a eH eH
abbrev i8:=z Jh Jh
abbrev psS:=W c3 i8
abbrev i9:=W psS bA
abbrev nV:=b bA bA
abbrev Ji:=d tL (a tL tL)
abbrev psT:=W c3 Ji
abbrev Jj:=W psT psT
abbrev psU:=Z 6 0 0 (U (V (U eH))) c3
abbrev psV:=b i8 psU
abbrev Jk:=b (b psS bA) (b psV psV)
abbrev Jl:=h (d psR (a psR (b pqT nB))) (d (i (e gB vO) (e nA nA)) (b (b (b i9 i9) (b i9 nV)) (b (b i9 Jj) Jk)))
abbrev psW:=mz 5 35 3
abbrev Jm:=a psW psW
abbrev psX:=b uH hJ
abbrev psY:=b psX (b prD prD)
abbrev psZ:=a l7 l7
abbrev Jn:=d psZ psZ
abbrev ps0:=g cW (m a0 Rc)
abbrev ps1:=C 21 (D 10 psP psP) (B 12 i7 (A 6 (j Jl Jl) (j Jl (b (c (d (e pl0 nA) nB) (b (a (my 5 35 21) Jm) (a pJ (a pJ pJ)))) (b (g psY (d Jk psY)) (b (k (c (g l7 (d l7 hM)) Jn) (a p8 Su)) (a (mz 9 18 5) (b ps0 ps0))))))))
abbrev ps2:=C 41 ps1 ps1
abbrev ps3:=B 82 ps2 ps2
abbrev Jo:=B 164 ps3 ps3
abbrev ps4:=b cG aI
abbrev nW:=b b9 b9
abbrev Jp:=b aW g9
abbrev ps5:=b Jp BM
abbrev ps6:=c (e (e (e ps4 pm5) (b vO b9)) (e (b Jb b9) (b pm4 b9))) (b (b (b (b eO eO) b9) nW) (b (b ps5 b9) nW))
abbrev ps7:=b bF bF
abbrev ps8:=b ps7 aQ
abbrev ps9:=e rG I4
abbrev gJ:=b gE h8
abbrev Jq:=e (b ps8 (b aQ aH)) (b (b ps9 aQ) (b gJ gJ))
abbrev ptA:=l Jq (p Jq Jq)
abbrev ptB:=j ps6 ptA
abbrev ptC:=B 6 ptB ptB
abbrev ptD:=my 6 139 116
abbrev ptE:=my 2 34 4
abbrev v3:=b (d ptE ptE) nQ
abbrev ptF:=my 6 70 59
abbrev ptG:=my 6 279 233
abbrev ptH:=my 6 278 233
abbrev ptI:=my 2 139 22
abbrev ptJ:=my 2 70 14
abbrev Jr:=b (d ptI ptI) (b (d ptJ ptJ) (b pp9 R0))
abbrev v4:=b Xp a7
abbrev Js:=e v4 (b (e cG FG) a7)
abbrev ptK:=b v4 (b vP vP)
abbrev v5:=b b0 fO
abbrev ptL:=b v5 a7
abbrev Jt:=i (b Js ptK) (e Js (b ptL (b gG gG)))
abbrev ptM:=C 15 (D 12 ptC ptC) (D 9 (j (a ps6 (b (a ptD ptD) (b (c v3 (c v3 v3)) (a ptF ptF)))) (q ptG (q ptG ptA))) (o (b (a ptH ptH) (c Jr (c Jr Jr))) (F 6 Jt (D 3 Jt Jt))))
abbrev Ju:=l Ja Ja
abbrev ptN:=C 8 (v v2 Ju) (v Ju Ju)
abbrev ptO:=B 15 ptN ptN
abbrev ptP:=o i7 i7
abbrev ptQ:=D 63 (B 30 ptO ptO) (F 45 (o i7 (o (my 9 557 295) i7)) (D 36 i7 (B 18 ptP ptP)))
abbrev ptR:=a Bb Bb
abbrev ptS:=a Ba (a ptR ptR)
abbrev ptT:=mz 17 35 12
abbrev ptU:=a ptT ptT
abbrev ptV:=a ptU ptU
abbrev jA:=b lY d5
abbrev Jv:=i jA (i aX AN)
abbrev ptW:=l Jv Jv
abbrev ptX:=my 7 35 15
abbrev ptY:=r bU bU
abbrev ptZ:=my 2 17 10
abbrev pt0:=g ptZ f3
abbrev Jw:=mz 5 8 3
abbrev pt1:=q dD e6
abbrev pt2:=i Ww kV
abbrev Jx:=F 2 I1 pt2
abbrev pt3:=h (B 2 (my 3 17 11) Jx) (q (my 6 17 13) RQ)
abbrev pt4:=B 19 (l (v ptW ptW) (c Jv (a ptX ptX))) (A 10 (s (l ptY ptY) (s (d pt0 pt0) (j (B 2 Jw (E 1 uI uI)) (D 3 k1 pt1)))) (E 5 pt3 pt3))
abbrev v6:=mz 17 35 9
abbrev Jy:=a v6 v6
abbrev pt5:=a Jy Jy
abbrev pt6:=a v6 (a pt5 pt5)
abbrev Jz:=mz 17 139 9
abbrev pt7:=a Jz Jz
abbrev pt8:=a pt7 pt7
abbrev pt9:=a Jz (a pt8 pt8)
abbrev JA:=b Q8 bG
abbrev puA:=n (my 2 34 30) (e (r lI lI) (b JA k3))
abbrev JB:=F 2 dE Fc
abbrev JC:=D 3 JB nO
abbrev puB:=a IW IW
abbrev nX:=a nR puB
abbrev JD:=my 17 34 17
abbrev puC:=a JD JD
abbrev nY:=a JD (a puC puC)
abbrev JE:=mz 34 35 17
abbrev puD:=a JE JE
abbrev puE:=a JE (a puD puD)
abbrev nZ:=g aG cX
abbrev jB:=g aG nZ
abbrev puF:=b kR fA
abbrev JF:=my 5 8 5
abbrev v7:=g kL fQ
abbrev puG:=q (G 3 jB pbC) (f (f (n kF (q (my 3 8 7) puF)) (a JF (a JF JF))) (f fQ (g qP v7)))
abbrev puH:=e m1 (k hH lZ)
abbrev JG:=my 3 5 3
abbrev puI:=a JG JG
abbrev puJ:=mz 5 6 4
abbrev puK:=H 3 (d puI puI) (q puJ (q puJ TA))
abbrev puL:=a Fn Fn
abbrev puM:=d puK (d (my 5 9 6) puL)
abbrev puN:=A 23 (b (f (c (F 10 puA (D 5 JC JC)) nX) nY) puE) (b (E 23 nY (E 11 (E 6 puG puG) (C 6 (q (p puH puH) (h Jj (g B4 Jj))) (j puM puM)))) puE)
abbrev puO:=B 36 puN puN
abbrev v8:=my 3 17 8
abbrev JH:=a v8 v8
abbrev JI:=d JH JH
abbrev puP:=f (c (n v8 TP) JI) mD
abbrev JJ:=mz 17 17 9
abbrev v9:=a v6 Jy
abbrev puQ:=b (b puP FO) v9
abbrev JK:=A 6 (b (b (b puP (a JJ (a JJ JJ))) v9) (b v9 v9)) (j puQ puQ)
abbrev puR:=e mC m4
abbrev puS:=c jA jA
abbrev JL:=a (my 4 35 35) (mz 4 35 4)
abbrev puT:=b (b puS puS) JL
abbrev puU:=c Iq Iq
abbrev puV:=c (e puR (b prX c1)) (b (c puT puT) puU)
abbrev puW:=B 2 puV puV
abbrev puX:=g cN pQ
abbrev puY:=k puX (a (my 10 11 11) (mz 10 11 10))
abbrev puZ:=a puY puY
abbrev pu0:=f kR AF
abbrev wA:=d aX aX
abbrev pu1:=mz 5 18 3
abbrev JM:=a pu1 pu1
abbrev pu2:=c aA JM
abbrev pu3:=g bT eN
abbrev n0:=d pX bT
abbrev pu4:=a mO mO
abbrev pu5:=d pu4 pu4
abbrev pu6:=a m3 m3
abbrev pu7:=b mZ l0
abbrev pu8:=a (mz 7 10 7) (my 7 10 10)
abbrev pu9:=a pu8 pu8
abbrev JN:=i (d pu5 pu5) (u (a pu6 pu6) (d (p pu7 pu7) (d pu9 pu9)))
abbrev wB:=b kI aR
abbrev JO:=g aT bI
abbrev wC:=b JO aW
abbrev JP:=b wC aR
abbrev wD:=b JP eN
abbrev pvA:=b pl2 mO
abbrev pvB:=b plU poE
abbrev JQ:=b pr1 pn0
abbrev pvC:=O 3 aM Vd
abbrev n1:=my 3 6 3
abbrev pvD:=m n1 hS
abbrev pvE:=b pvD pvD
abbrev pvF:=m rE nE
abbrev pvG:=m n1 nE
abbrev pvH:=b nE nE
abbrev pvI:=b (b pvF pvF) (b pvG pvH)
abbrev pvJ:=b (b (b pvC H9) pvE) pvI
abbrev pvK:=f (n d1 iL) hV
abbrev pvL:=a cX cX
abbrev wE:=x cX (d pvL pvL)
abbrev pvM:=z wE wE
abbrev eU:=my 9 10 5
abbrev wF:=a cS cS
abbrev wG:=a wF wF
abbrev pvN:=d eU wG
abbrev pvO:=b (m (a pvK (a eU wF)) (d cS wG)) (f pvN pvN)
abbrev JR:=mz 6 7 3
abbrev pvP:=a JR JR
abbrev pvQ:=a JR (a pvP pvP)
abbrev pvR:=b pvQ pvQ
abbrev pvS:=D 38 (B 18 JK (o JK JK)) (D 21 (A 9 (B 4 puW puW) (A 4 (i (j (a puZ puZ) (d (a (b (c (G 3 AF pu0) wA) qY) pu2) (a pu2 (g pu3 (d pu3 (d (Y 9 0 0 bO (U n0)) Er)))))) JN) (i JN JN))) (A 11 (y (a (c (h (e puR Jf) (j (b (b wB eN) (a (mz 3 36 3) (my 3 36 36))) (e (i aI plZ) wD))) (b (b pvA f7) nH)) pvB) (y pvB (h (r JQ JQ) (j (b H3 (g eS (d eS eS))) pvJ)))) (A 5 (j (b (m (a pvK cS) pvM) (m (a eU cS) (z wG wG))) pvO) (i pvO (i (m cS (m eU (a (g bB (c CU CU)) (d pvR pvR)))) (m (a (l (a It It) (F 2 (my 2 10 7) piQ)) wF) pvM))))))
abbrev pvT:=A 130 (B 144 (b (A 58 (c ptS ptS) (b (B 58 (c ptV ptV) (C 29 pt4 pt4)) (c pt6 pt6))) (c pt9 pt9)) (A 72 puO puO)) (D 65 pvS pvS)
abbrev JS:=h v2 v2
abbrev JT:=C 6 Je JS
abbrev JU:=C 23 (C 11 JT JT) (C 12 JT (C 6 JS JS))
abbrev pvU:=B 45 JU JU
abbrev pvV:=my 2 557 410
abbrev pvW:=b i5 i5
abbrev pvX:=d IF IF
abbrev jC:=a (my 4 17 17) (mz 4 17 4)
abbrev n2:=a (my 4 9 9) (mz 4 9 4)
abbrev wH:=b (e jC (b eP n2)) JL
abbrev pvY:=b kH k3
abbrev pvZ:=mz 2 139 1
abbrev pv0:=mz 2 70 1
abbrev pv1:=b iS (d pv0 pv0)
abbrev pv2:=e (d pvZ pvZ) pv1
abbrev pv3:=r pv2 pv2
abbrev pv4:=A 4 (i (i pvX (B 1 wH wH)) (i pvX (i (d vJ vJ) (i (d vI vI) (r pvY pvY))))) (D 2 pv3 pv3)
abbrev JV:=F 16 (F 2 pvV (F 2 pvV (e (b (e IE (W iP aQ)) (b pqB uU)) (e (W IE pvW) (b (b pkZ aQ) uU))))) (C 8 pv4 pv4)
abbrev pv5:=e Ik nS
abbrev pv6:=b psO BM
abbrev pv7:=b (c pv6 pv6) (a (my 6 36 36) (mz 6 36 6))
abbrev JW:=a (my 12 17 17) (mz 12 17 12)
abbrev wI:=g bD fM
abbrev pv8:=a (my 6 10 10) H8
abbrev pv9:=b (k wI pv8) (a (my 6 20 20) (mz 6 20 6))
abbrev pwA:=j (c pv7 pv7) (b (j JW (f (h (a (my 4 12 12) (mz 4 12 4)) (n Be (n pY (b g7 c9)))) (a (mz 9 12 9) (my 9 12 12)))) (c pv9 pv9))
abbrev pwB:=d iU iU
abbrev wJ:=b Jp phZ
abbrev pwC:=c wJ wJ
abbrev pwD:=j (d pwB pwB) (a (l prZ (i JL (i jC (p Hw Hw)))) (b pwC pwC))
abbrev JX:=a (mz 3 139 3) (my 3 139 139)
abbrev pwE:=b wJ wJ
abbrev pwF:=j (d JX JX) (d (e (e wD wD) (b wD b8)) (b pwE pwE))
abbrev pwG:=D 3 pwF pwF
abbrev pwH:=D 3 nU nU
abbrev pwI:=j (b H3 (b (b hS (a u7 GW)) iC)) pvJ
abbrev JY:=b (b pvG H9) (b (x rE rD) pvH)
abbrev JZ:=A 6 (b pwI (g nT (d nT nT))) (j pwI (b (b (b CT pvE) JY) (b JY JY)))
abbrev pwJ:=w JZ JZ
abbrev J0:=my 3 557 295
abbrev pwK:=B 189 (B 90 pvU pvU) (B 108 (C 45 (C 18 JV JV) (C 27 JV (F 24 (D 3 (my 3 557 410) (D 3 (my 3 557 332) (i (b pv5 (b Ik c4)) (e pv5 (b nS c4))))) (A 12 (A 6 (q pwA pwA) (h pwD pwD)) (C 6 pwG pwG))))) (B 63 JU (C 30 (C 18 (F 12 nU (C 6 pwH pwH)) pwJ) (C 18 (w (n J0 (n J0 (D 3 J0 nU))) JZ) pwJ))))
abbrev pwL:=mz 17 82 9
abbrev pwM:=mz 5 82 2
abbrev pwN:=mz 9 82 5
abbrev pwO:=mz 34 82 17
abbrev pwP:=c (c (a pwL pwL) (c (c pmF (a pwM pwM)) (a pwN pwN))) (a pwO pwO)
abbrev pwQ:=b dG eF
abbrev pwR:=e pwQ pwQ
abbrev pwS:=h pwR (e lS (b bU bV))
abbrev pwT:=my 5 68 18
abbrev pwU:=c pwS (a pwT pwT)
abbrev pwV:=my 10 17 9
abbrev J1:=a pwV pwV
abbrev J2:=my 10 34 17
abbrev n3:=a J2 J2
abbrev n4:=b (b J1 aY) n3
abbrev J3:=a pwU n4
abbrev pwW:=s J3 J3
abbrev pwX:=c (n Dj Do) uV
abbrev pwY:=my 5 34 11
abbrev pwZ:=my 5 6 2
abbrev pw0:=e Ee (f (F 1 ED (k fC a6)) (a pwZ pwZ))
abbrev pw1:=l (a pwY pwY) (e pw0 pw0)
abbrev pw2:=my 2 11 2
abbrev pw3:=b j7 (d pw2 pw2)
abbrev J4:=b d6 (W kE aZ)
abbrev pw4:=d pw3 J4
abbrev pw5:=h (c pw4 pw4) (h (d J4 J4) (n pw3 (j aB (j kA pC))))
abbrev J5:=mz 4 10 2
abbrev pw6:=e (a (my 4 10 5) J5) (b uI dF)
abbrev pw7:=my 6 10 0
abbrev J6:=c wA wA
abbrev pw8:=c (p pw6 pw6) (b (c aB (a pw7 pw7)) (f fE J6))
abbrev wK:=d bS j7
abbrev J7:=g cW fE
abbrev pw9:=b T3 J7
abbrev pxA:=c pw9 (c cG cG)
abbrev pxB:=mz 17 42 9
abbrev pxC:=mz 5 42 2
abbrev pxD:=mz 9 42 5
abbrev J8:=mz 34 42 17
abbrev pxE:=a J8 J8
abbrev pxF:=E 21 (C 10 pwW pwW) (a (E 7 (E 6 (l (j pwX pwX) pw1) (t pw5 pw5)) (t (u pw8 pw8) (l (e (a (mz 10 16 5) (my 10 16 8)) (k (c (b prF fH) wK) (x bS (c wK wK)))) (e pxA pxA)))) (f (c (a pxB pxB) (c (c pmE (a pxC pxC)) (a pxD pxD))) pxE))
abbrev J9:=B 41 pwP pxF
abbrev wL:=my 5 68 40
abbrev pxG:=e fV fV
abbrev pxH:=e lK lK
abbrev Ka:=my 5 68 29
abbrev pxI:=a Ka (a Ka Ka)
abbrev Kb:=my 10 68 29
abbrev wM:=a Kb (a Kb Kb)
abbrev n5:=my 3 68 39
abbrev pxJ:=n n5 (D 3 n5 (e pxH (b lK eC)))
abbrev pxK:=n n5 pxJ
abbrev Kc:=my 11 68 29
abbrev pxL:=c (h pxK pxK) (a Kc (a Kc Kc))
abbrev pxM:=C 12 (c (d (F 5 wL (D 5 wL (y wL (y wL (n pxG (e pxH (b b0 eC))))))) (d pxI pxI)) (a wM wM)) (B 6 pxL pxL)
abbrev pxN:=A 34 J9 (E 17 pxM pxM)
abbrev Kd:=b dJ dJ
abbrev pxO:=b (b ES dJ) Kd
abbrev wN:=d pxO pxO
abbrev Ke:=a CJ CJ
abbrev pxP:=b vW Ke
abbrev n6:=my 6 68 39
abbrev pxQ:=T 1 cL pfA
abbrev pxR:=Z 1 0 0 (U (V uT)) g8
abbrev pxS:=b (b pxR pxR) pZ
abbrev Kf:=b pxQ pxS
abbrev wO:=r Kf Kf
abbrev pxT:=F 2 Kf wO
abbrev pxU:=q n6 pxT
abbrev pxV:=a pO AW
abbrev pxW:=c pxV pxV
abbrev Kg:=b Kd (b dJ (a pxW pxW))
abbrev pxX:=c (c (n pxP (n pxP (a pxU (a n6 (a n6 n6))))) Kg) (c Kg Kg)
abbrev pxY:=b EY Tj
abbrev Kh:=W hB bS
abbrev Ki:=T 1 cL Kh
abbrev wP:=b Ki pxS
abbrev pxZ:=p wP wP
abbrev px0:=l wP pxZ
abbrev px1:=my 2 34 14
abbrev px2:=b (b bC rL) (d px1 px1)
abbrev Kj:=d px2 px2
abbrev px3:=c wP Kj
abbrev Kk:=C 7 (c pxY pxY) (l (h pxZ px0) (p px3 px3))
abbrev jD:=my 21 34 17
abbrev Kl:=a jD jD
abbrev px4:=a jD Kl
abbrev Km:=a px4 px4
abbrev px5:=a jD Km
abbrev px6:=f px5 px5
abbrev px7:=a J8 pxE
abbrev px8:=a px7 px7
abbrev px9:=f px8 px8
abbrev wQ:=a IR IR
abbrev Kn:=a i4 wQ
abbrev pyA:=c Kn Kn
abbrev pyB:=a pyA pyA
abbrev wR:=d aY FK
abbrev Ko:=f wR wR
abbrev pyC:=m aY Ko
abbrev wS:=my 11 17 8
abbrev n7:=a wS wS
abbrev Kp:=a wS (a n7 n7)
abbrev pyD:=f Kp Kp
abbrev Kq:=my 23 34 17
abbrev pyE:=a Kq Kq
abbrev pyF:=a Kq (a pyE pyE)
abbrev pyG:=f pyF pyF
abbrev Kr:=b pmD hU
abbrev pyH:=d Kr Kr
abbrev Ks:=mz 5 23 2
abbrev pyI:=a Ks Ks
abbrev pyJ:=d Ks (a pyI pyI)
abbrev pyK:=b pyJ pyJ
abbrev Kt:=mz 9 23 5
abbrev pyL:=a Kt Kt
abbrev pyM:=a Kt (a pyL pyL)
abbrev pyN:=b pyM pyM
abbrev Ku:=mz 17 23 8
abbrev pyO:=a Ku Ku
abbrev pyP:=a Ku (a pyO pyO)
abbrev pyQ:=b pyP pyP
abbrev Kv:=b Ki p0
abbrev Kw:=r Kv Kv
abbrev pyR:=q (my 6 68 40) (F 2 Kv Kw)
abbrev Kx:=my 6 68 29
abbrev pyS:=a Kx Kx
abbrev pyT:=my 12 17 9
abbrev pyU:=my 12 34 17
abbrev pyV:=b (b (a pyT pyT) iA) (a pyU pyU)
abbrev wT:=d aD FS
abbrev pyW:=b wT wT
abbrev pyX:=c pyW pyW
abbrev Ky:=c wT wT
abbrev wU:=d v8 JH
abbrev wV:=d wU wU
abbrev pyY:=c wV wV
abbrev pyZ:=b pyX (b Ky (a pyY pyY))
abbrev py0:=d (a (c pyR (a Kx pyS)) (a pyV pyV)) (d pyZ pyZ)
abbrev Kz:=my 22 34 17
abbrev py1:=a Kz (a Kz Kz)
abbrev KA:=a py1 py1
abbrev py2:=f dJ dJ
abbrev KB:=a wS n7
abbrev py3:=f KB KB
abbrev py4:=b KA (f (m aD py2) (a py3 py3))
abbrev py5:=c py0 (a py4 py4)
abbrev py6:=B 29 (B 75 pxN pxN) (A 11 (E 7 (B 6 (c (g J3 wN) (c wN wN)) (q pxX pxX)) (a (a (B 7 (my 42 68 34) Kk) (f px6 px6)) (a px9 px9))) (B 6 (f (c (g pwU wN) (b pyB (f pyC (a pyD pyD)))) (f (a pyG pyG) (c (d (a (g Kr (c pyH pyH)) (c pyK pyK)) (d pyN pyN)) (a pyQ pyQ)))) (t py5 py5)))
abbrev cB:=my 17 68 39
abbrev py7:=b (p JA JA) qY
abbrev py8:=i py7 py7
abbrev eV:=my 9 68 39
abbrev KC:=b eI eI
abbrev wW:=o eV (A 9 KC DU)
abbrev wX:=w (B 8 (my 8 68 39) (A 4 py8 py8)) wW
abbrev KD:=B 17 cB (B 17 cB wX)
abbrev py9:=C 17 KD KD
abbrev pzA:=my 34 68 39
abbrev KE:=l wO wO
abbrev wY:=s KE (h wO pxT)
abbrev KF:=w (v KE KE) wY
abbrev pzB:=B 17 pzA (B 17 pzA KF)
abbrev KG:=r fV fV
abbrev pzC:=q pN (F 2 fV KG)
abbrev wZ:=my 6 17 10
abbrev KH:=a wZ wZ
abbrev pzD:=a KH KH
abbrev pzE:=mz 6 8 3
abbrev pzF:=a pzE pzE
abbrev KI:=f cH cH
abbrev pzG:=g kC (b (b vT vT) tX)
abbrev KJ:=g kC pzG
abbrev pzH:=d (q wZ (q wZ (j pzF (f lX KI)))) (d KJ KJ)
abbrev pzI:=a kC kC
abbrev w0:=d pzI pzI
abbrev gK:=c w0 w0
abbrev pzJ:=k qO (f vT vT)
abbrev pzK:=a hG cD
abbrev pzL:=u gK (f (p pzJ pzJ) (f (d Cs Cs) pzK))
abbrev pzM:=B 2 pzL pzL
abbrev pzN:=E 8 (C 6 (d (q pN pzC) (b pzD pzD)) (j pzH pzH)) (E 4 pzM pzM)
abbrev n8:=a cB cB
abbrev KK:=a cB n8
abbrev pzO:=a KK KK
abbrev KL:=a cB pzO
abbrev pzP:=a n8 n8
abbrev pzQ:=B 17 cB (B 17 cB (B 17 cB KD))
abbrev pzR:=B 17 n8 pzQ
abbrev pzS:=D 17 KL (B 17 pzP pzR)
abbrev KM:=D 17 pzS pzS
abbrev pzT:=D 17 pzO (B 17 KK pzR)
abbrev pzU:=mz 17 22 8
abbrev pzV:=a pzU pzU
abbrev KN:=a pzV pzV
abbrev pzW:=e bM (f fF e7)
abbrev pzX:=my 9 11 4
abbrev pzY:=B 2 n7 (f (p pzW pzW) (a pzX pzX))
abbrev pzZ:=B 4 KN (u pzY pzY)
abbrev pz0:=my 2 34 26
abbrev pz1:=mz 5 8 2
abbrev pz2:=e (a pz1 pz1) (k GU wI)
abbrev pz3:=a lT DL
abbrev pz4:=a KN KN
abbrev pz5:=k pB dM
abbrev pz6:=a eL FI
abbrev n9:=k cD Ef
abbrev KO:=my 11 17 7
abbrev KP:=a KO KO
abbrev pz7:=a KP KP
abbrev pz8:=f (d (a (t J6 (h wA pz5)) pz6) (a eL (a eL (a eL (a eL n9))))) (a KO (a pz7 pz7))
abbrev pz9:=L 6 (q (E 4 pzZ pzZ) (g (a (l (F 1 pz0 (r pz0 rY)) (e pz2 pz2)) (a lT (a pz3 pz3))) (a tS (a FX FX)))) (B 6 (f pz4 pz4) (t pz8 pz8))
abbrev pAA:=B 17 n8 (B 17 cB pzQ)
abbrev pAB:=C 17 wX wX
abbrev pAC:=a cB pzP
abbrev pAD:=c pAC pAC
abbrev pAE:=A 204 (E 68 (D 34 (B 51 (B 34 py9 py9) (B 34 pzB (E 17 pzN pzN))) KM) (D 34 (D 17 pzT pzT) (E 17 pz9 pz9))) (E 119 (D 34 (B 34 (a KF (c KL KL)) (C 17 pAA pAA)) KM) (D 34 (a (B 68 pzB (B 34 pAB pAB)) (a pAD pAD)) KM))
abbrev gL:=my 35 68 39
abbrev KQ:=B 35 gL (B 35 gL (C 18 wX (w wW wW)))
abbrev KR:=mz 68 70 39
abbrev w1:=a gL gL
abbrev pAF:=B 35 gL (B 35 gL KQ)
abbrev pAG:=B 35 (a gL w1) pAF
abbrev KS:=E 35 pAG pAG
abbrev KT:=a w1 w1
abbrev pAH:=B 35 (a KT KT) (B 35 KT (B 35 w1 pAF))
abbrev pAI:=E 35 pAH pAH
abbrev KU:=B 70 (B 70 KS KS) pAI
abbrev w2:=A 420 (L 210 (B 70 (B 70 (B 35 (E 35 KQ KQ) (B 35 KR (B 35 KR (B 35 KR (E 18 KF (w wY wY)))))) KS) pAI) KU) (L 210 KU KU)
abbrev pAJ:=my 3 68 28
abbrev pAK:=a pAJ pAJ
abbrev KV:=e JP JP
abbrev pAL:=b bU aI
abbrev pAM:=e KV pAL
abbrev w3:=h pAK (c pAM pAK)
abbrev w4:=a eV eV
abbrev oA:=a eV w4
abbrev pAN:=a w3 oA
abbrev pAO:=h pAN pAN
abbrev pAP:=B 6 pAO pAO
abbrev KW:=my 18 68 39
abbrev pAQ:=a w4 w4
abbrev w5:=a eV pAQ
abbrev KX:=o eV (o eV wW)
abbrev pAR:=D 9 pAQ (o w4 KX)
abbrev pAS:=C 27 (D 12 pAP pAP) (D 18 (a (o KW (o KW (o KW wY))) (c w5 w5)) (D 9 pAR pAR))
abbrev pAT:=A 102 (B 82 (B 41 pwP J9) (B 41 pxF J9)) (E 51 pAS pAS)
abbrev w6:=D 450 py6 (B 225 pAT pAT)
abbrev pAU:=E 1258 (C 875 (D 425 py6 pAE) w2) (C 629 w6 w6)
abbrev jE:=g aJ iA
abbrev pAV:=my 13 68 34
abbrev pAW:=a pAV pAV
abbrev w7:=my 13 34 17
abbrev pAX:=a w7 w7
abbrev pAY:=a w7 (a pAX pAX)
abbrev pAZ:=a w7 (a pAY pAY)
abbrev w8:=a jD (a Km Km)
abbrev pA0:=f w8 w8
abbrev jF:=d Fr dE
abbrev w9:=b (e cL Kh) jF
abbrev xA:=r w9 w9
abbrev pA1:=F 2 w9 xA
abbrev pA2:=h xA pA1
abbrev KY:=my 7 68 33
abbrev pA3:=a KY KY
abbrev pA4:=a KY (a pA3 pA3)
abbrev KZ:=my 13 68 33
abbrev pA5:=a KZ KZ
abbrev pA6:=a KZ (a pA5 pA5)
abbrev oB:=my 11 17 9
abbrev K0:=a oB oB
abbrev K1:=a K0 K0
abbrev pA7:=a oB K1
abbrev pA8:=f pA7 pA7
abbrev K2:=b (f (a pA8 pA8) pyC) pyB
abbrev K3:=a (g (a pA2 (d pA4 pA4)) (a pA6 pA6)) K2
abbrev K4:=mz 34 84 17
abbrev pA9:=a K4 (a K4 K4)
abbrev pBA:=a jD (a Kl Kl)
abbrev pBB:=f pBA pBA
abbrev pBC:=b pBB pBB
abbrev xB:=a pBC pBC
abbrev pBD:=a xB xB
abbrev pBE:=C 875 (D 30 pAE (A 14 (B 15 (f (c (d (a (b (b (c (F 1 I1 (e d3 (a (ml 3 9 1 17 0 0) g6))) tI) jE) (b jE jE)) (a pAW pAW)) (b pAZ pAZ)) (b w8 w8)) (f pA0 pA0)) (E 5 (D 5 K3 K3) (d K3 (a K2 K2)))) (a (a (a (E 7 Kk Kk) (c pA9 pA9)) (c xB xB)) (c pBD pBD)))) w2
lemma qkS:Aug 68 492 557 16713 0 0 0:=C 11142 (B 2710 qeR (C 1402 (C 652 (D 328 Jo Jo) (D 324 Jo (B 246 (C 39 ptM ptM) (C 123 ptQ ptQ)))) (C 738 (D 332 pvT pvT) (B 369 pwK pwK)))) (E 5668 (E 2737 pAU pAU) (C 3008 (A 1330 pBE pBE) (C 1750 (A 629 w6 w6) (A 875 w2 w2))))
abbrev xC:=mz 34 57 17
abbrev K5:=mz 7 7 3
abbrev pBF:=a K5 K5
abbrev pBG:=my 7 17 5
abbrev xD:=c (e (g cC qN) (k fX pBF)) (a pBG pBG)
abbrev pBH:=E 1 xD xD
abbrev K6:=my 4 8 4
abbrev oC:=a K6 AE
abbrev gM:=b m0 m0
abbrev pBI:=c gM gM
abbrev pBJ:=c F3 hA
abbrev pBK:=e pBI pBJ
abbrev K7:=k QY c8
abbrev pBL:=my 14 34 15
abbrev K8:=b hH bG
abbrev pBM:=e Tu K8
abbrev pBN:=f (p pBM pBM) (g (b T2 cW) (k (g a0 pI) (k tG (x a0 (c tG tG)))))
abbrev pBO:=E 4 (f (f (c (e b2 nP) K7) (c K7 K7)) tM) (v (a pBL pBL) (i pBN pBN))
abbrev pBP:=B 10 (o xC (E 5 (u pBH pBH) (h (e xD xD) (h Z3 (e (l (b oC gY) rJ) pBK))))) (y pBO pBO)
abbrev pBQ:=a xC xC
abbrev oD:=a pBQ pBQ
abbrev pBR:=a xC oD
abbrev pBS:=a pBR pBR
abbrev pBT:=a (E 19 pBP pBP) (f pBS pBS)
abbrev xE:=a oD oD
abbrev pBU:=a xE xE
abbrev K9:=my 57 68 34
abbrev pBV:=p dG dG
abbrev pBW:=my 7 34 9
abbrev La:=c (v q9 (i pBV pBV)) (a pBW pBW)
abbrev pBX:=mz 14 34 7
abbrev xF:=my 14 34 17
abbrev pBY:=a La (a pBX xF)
abbrev pBZ:=C 7 pBY pBY
abbrev Lb:=B 7 pBX La
abbrev pB0:=b dC aI
abbrev pB1:=e Di pB0
abbrev jG:=e oC nP
abbrev pB2:=F 1 TO (B 1 IG jG)
abbrev pB3:=e pB2 pB2
abbrev pB4:=p jG jG
abbrev pB5:=i pB4 pB4
abbrev pB6:=B 4 (mz 8 34 4) pB5
abbrev Lc:=L 57 (B 38 pBT pBT) (B 57 (f pBU pBU) (B 57 (f xE xE) (B 57 (f oD oD) (B 57 K9 (B 57 K9 (B 57 K9 (C 29 (A 14 pBZ pBZ) (B 29 (my 29 68 34) (C 15 (A 7 Lb Lb) (C 8 (F 4 pB1 (i pB3 pB3)) (A 4 pB6 pB6)))))))))))
abbrev pB7:=my 17 68 41
abbrev pB8:=e g1 kH
abbrev pB9:=p pB8 pB8
abbrev pCA:=i pB9 pB9
abbrev jH:=my 9 68 41
abbrev Ld:=k cX Wv
abbrev pCB:=b psI Ld
abbrev pCC:=o jH (A 9 pCB Dp)
abbrev Le:=my 17 68 34
abbrev pCD:=mz 34 34 19
abbrev pCE:=mz 5 34 3
abbrev pCF:=mz 9 34 5
abbrev pCG:=a pCF pCF
abbrev pCH:=mz 17 34 9
abbrev pCI:=a pCH pCH
abbrev eW:=f (a pCD pCD) (c (c (c aF (a pCE pCE)) pCG) pCI)
abbrev xG:=T 0 bI gU
abbrev pCJ:=c pk7 (c xG xG)
abbrev xH:=my 2 18 12
abbrev pCK:=my 4 34 11
abbrev pCL:=e kW (b hH AI)
abbrev pCM:=l (a pCK pCK) (F 2 pbE (e pCL pCL))
abbrev pCN:=b k0 k0
abbrev Lf:=c pCN pCN
abbrev pCO:=my 6 8 1
abbrev pCP:=a pCO pCO
abbrev pCQ:=k Lf (f fG pCP)
abbrev Lg:=k m0 gV
abbrev pCR:=c Lg Lg
abbrev pCS:=f pCR pCR
abbrev pCT:=my 2 18 6
abbrev pCU:=my 2 34 24
abbrev pCV:=g cC kW
abbrev pCW:=mz 5 7 2
abbrev pCX:=e pCV (k t6 (a pCW pCW))
abbrev pCY:=l (F 1 pCU (F 1 pCU Z1)) (e pCX pCX)
abbrev pCZ:=e s1 CZ
abbrev pC0:=u Bx (c (F 2 Ex pCZ) (b qN (f bZ RO)))
abbrev pC1:=B 17 eW (a (E 8 (u (l (j (e pCJ pCJ) (c (n xH rM) po9)) pCM) (l (b pCQ pCQ) pCM)) (E 4 (h (e pCS (c (d Kh (d pCT pCT)) Fu)) pCY) (u pC0 pC0))) eW)
abbrev pC2:=B 17 eW pC1
abbrev pC3:=B 17 eW pC2
abbrev pC4:=B 17 eW pC3
abbrev gN:=my 35 68 35
abbrev xI:=a gN gN
abbrev pC5:=a gN xI
abbrev pC6:=a pC5 pC5
abbrev Lh:=a gN (a pC6 pC6)
abbrev Li:=a xI xI
abbrev pC7:=b (r fX fX) (a J5 J5)
abbrev pC8:=i pC7 pC7
abbrev xJ:=B 4 (my 4 68 35) (A 4 I7 pC8)
abbrev pC9:=g dE mC
abbrev pDA:=D 3 (my 3 68 35) (b paU aF)
abbrev Lj:=D 3 (i pC9 (F 2 (my 2 34 18) UZ)) pDA
abbrev xK:=s xJ Lj
abbrev qf8:=A 278 (L 133 Lc Lc) (L 145 Lc (L 35 (D 51 (B 17 (B 17 (C 8 (B 17 pB7 (B 17 pB7 (w (B 8 (my 8 68 41) (A 4 pCA pCA)) pCC))) (a (v (l xA xA) (h (r (ml 2 68 0 37 50 0) w9) pA1)) (a Le (a Le Le)))) pC2) (B 17 eW (B 17 (a eW eW) pC3))) (B 34 pC4 (B 17 pC1 pC4))) (D 35 (a Lh Lh) (B 35 Lh (B 35 (a Li Li) (B 35 Li (B 35 xI (B 35 gN (B 35 gN (B 35 gN (C 18 (w (v xJ xJ) xK) (w xK xK))))))))))))
abbrev jI:=g aD Ky
abbrev pDB:=x f6 (g (mz 14 17 7) (d f6 (a jI jI)))
abbrev Lk:=my 7 34 17
abbrev Ll:=a Lk Lk
abbrev Lm:=a Lk Ll
abbrev pDC:=d A5 RN
abbrev pDD:=c pDC pDC
abbrev pDE:=d ED (Z 1 0 0 (U (V uT)) bY)
abbrev pDF:=d pDE pDE
abbrev pDG:=a n1 n1
abbrev pDH:=d pDG pDG
abbrev pDI:=D 6 Lm (D 6 (b pDD pDD) (B 6 (my 6 34 24) (j (j (f pDF pDF) (g pt1 bA)) (j (f pDH pDH) Ve))))
abbrev pDJ:=my 3 14 11
abbrev pDK:=b aM aV
abbrev pDL:=d pDJ (a pDJ pDK)
abbrev pDM:=c pDL pDL
abbrev pDN:=a (t pDM (f (h tX pmO) (g dD q2))) jI
abbrev Ln:=a xF xF
abbrev Lo:=a Ln Ln
abbrev eX:=my 9 34 21
abbrev pDO:=a eX eX
abbrev xL:=f jB jB
abbrev oE:=x aG jB
abbrev pDP:=b xL (k nZ Dl)
abbrev pDQ:=b jI jI
abbrev pDR:=my 4 34 10
abbrev pDS:=a Ll Ll
abbrev pDT:=c aF I7
abbrev pDU:=E 7 (g (a (c (e bU d8) (a pDR pDR)) pDS) (a i4 (a vU vU))) (c (D 7 pDS (B 7 pDT (F 4 nO (D 2 JB JB)))) (a nR (a IX IX)))
abbrev Lp:=b bV eN
abbrev pDV:=d Lp Lp
abbrev pDW:=mz 4 16 1
abbrev Lq:=a hG hG
abbrev pDX:=a hG Lq
abbrev pDY:=l (c pDV pDV) (c (i (a piG (a pDW pDW)) (i ppG ppH)) (b (b (m l5 (a eD cR)) (m l5 (m l5 (g bR bA)))) (b pDX pDX)))
abbrev pDZ:=F 1 d0 fF
abbrev oF:=a ER ER
abbrev pD0:=g Cf oF
abbrev Lr:=a J1 J1
abbrev pD1:=a gF gF
abbrev xM:=d pD1 pD1
abbrev Ls:=my 6 34 22
abbrev pD2:=my 3 34 14
abbrev Lt:=a Fv Fv
abbrev pD3:=b Lt Lt
abbrev pD4:=b f3 h8
abbrev Lu:=mz 9 17 5
abbrev Lv:=mz 9 9 5
abbrev xN:=c hL hL
abbrev pD5:=k pq7 (f xN xN)
abbrev pD6:=a (h (B 1 Cm (c (e (b oC dS) (b nP dS)) (d pD4 pD4))) (j (a Lu (a Lu Lu)) (b (f (G 3 i8 (n n1 q0)) (a (my 5 9 8) HH)) (a Lv (a Lv Lv))))) (a pD5 pD5)
abbrev pD7:=C 35 (A 17 (E 18 (f pDB pDB) (D 6 (D 6 pDI pDI) (j pDN pDN))) (E 10 (D 7 (a Lo Lo) (B 7 Lo (B 7 Ln Lb))) (D 7 (d (a pCY (a eX (a pDO pDO))) (a eX (a eX (a eX (a eX (a eX pDP)))))) (a (B 7 xF La) pDQ)))) (B 17 (A 9 pDU pDU) (A 8 (y (l pDY pDY) (t (c (e pD0 pD0) (b Lr Lr)) (c (n (b xM xM) (q Ls (q Ls (c phG (a pD2 pD2))))) pD3))) (v pD6 pD6)))
abbrev pD8:=B 70 pD7 pD7
abbrev pD9:=b d8 aI
abbrev pEA:=e h5 pD9
abbrev pEB:=my 7 68 27
abbrev pEC:=my 14 68 27
abbrev pED:=a tP tQ
abbrev pEE:=c pED pED
abbrev pEF:=b jI (a pEE pEE)
abbrev pEG:=b pDQ pEF
abbrev pEH:=my 3 17 13
abbrev pEI:=F 2 (my 2 17 9) pcX
abbrev pEJ:=l i9 (D 2 (a pEH pEH) pEI)
abbrev Lw:=my 3 34 26
abbrev pEK:=d Zu (b bV bV)
abbrev Lx:=my 14 34 19
abbrev xO:=a Lx (a Lx Lx)
abbrev pEL:=a (a (h (i pEJ pEJ) (n (a Lw Lw) (n Lw pEK))) xO) (a xO xO)
abbrev pEM:=my 14 34 18
abbrev oG:=my 2 8 5
abbrev pEN:=F 1 oG r7
abbrev Ly:=my 3 34 27
abbrev pEO:=n Ly (d s2 (b eC aI))
abbrev Lz:=my 7 17 9
abbrev pEP:=a Lz Lz
abbrev oH:=a pEP pEP
abbrev pEQ:=a Lz oH
abbrev xP:=c pEQ pEQ
abbrev pER:=a xP xP
abbrev pES:=d (a (B 7 (a pEM pEM) (h (n (e s8 (b pEN hN)) pEO) (n (a Ly Ly) pEO))) (b xP xP)) (b pER pER)
abbrev pET:=z Ca Ca
abbrev LA:=b (b pET pET) (a (g bT (b cD cD)) (b (a F4 F4) cX))
abbrev LB:=mz 3 4 2
abbrev xQ:=r LB fF
abbrev pEU:=b (m xQ pe2) qI
abbrev pEV:=m j6 aC
abbrev LC:=Z 3 0 0 (V Hp) (V (U pEV))
abbrev LD:=z LC Sd
abbrev oI:=mz 5 5 1
abbrev pEW:=a oI oI
abbrev pEX:=X 20 0 0 (V oI) (a oI pEW)
abbrev pEY:=b (z LD LD) (x iM pEX)
abbrev pEZ:=c pEY pEY
abbrev LF:=my 7 9 4
abbrev xR:=a LF (a LF LF)
abbrev pE0:=t pDM (f (t (d (my 3 7 4) cI) pvC) xR)
abbrev pE1:=B 6 (p (c LA LA) (p LA (b (g pEU ZB) pEZ))) (c (a (j pE0 pE0) xO) pEF)
abbrev LG:=a jH jH
abbrev pE2:=o LG (o jH (o jH pCC))
abbrev LH:=w pE2 pE2
abbrev pE3:=T 0 h7 h7
abbrev xS:=b qC (b pE3 pZ)
abbrev xT:=r xS xS
abbrev pE4:=s (l xT xT) (h xT (F 2 xS xT))
abbrev pE5:=a jH (a LG LG)
abbrev pE6:=D 27 (B 18 LH LH) (o LH (a pE4 (c pE5 pE5)))
abbrev pE7:=E 126 (D 28 (B 14 (c (c (v pEA (i BA BA)) (a pEB pEB)) (a pEC pEC)) (C 14 (a pEG pEG) (A 7 pEL pEL))) (A 14 (D 7 pES pES) (B 7 pE1 pE1))) (D 63 pE6 pE6)
abbrev xU:=c qD SH
abbrev pE8:=my 3 68 27
abbrev pE9:=a pE8 pE8
abbrev pFA:=my 15 68 27
abbrev pFB:=c (h (e xU xU) (h pE9 (c pEA pE9))) (a pFA pFA)
abbrev pFC:=y pFB pFB
abbrev pFD:=B 10 pFC pFC
abbrev pFE:=a (mz 3 30 3) (my 3 30 30)
abbrev pFF:=d pFE pFE
abbrev LI:=d gD gD
abbrev xV:=mz 9 15 5
abbrev LJ:=a xV xV
abbrev pFG:=a xV LJ
abbrev pFH:=b pFG pFG
abbrev xW:=my 15 17 8
abbrev LK:=a xW xW
abbrev pFI:=a xW LK
abbrev pFJ:=f pFI pFI
abbrev LL:=a pFJ pFJ
abbrev pFK:=my 30 34 17
abbrev LM:=a pFK pFK
abbrev pFL:=mz 5 30 2
abbrev pFM:=mz 9 30 5
abbrev xX:=c (c gD (a pFL pFL)) (a pFM pFM)
abbrev pFN:=mz 17 30 7
abbrev jJ:=b LM (f xX (a pFN pFN))
abbrev jK:=my 2 15 10
abbrev xY:=mz 3 15 2
abbrev pFO:=g jK (g jK (a (my 3 15 10) xY))
abbrev pFP:=t VS (h aX k9)
abbrev pFQ:=my 8 15 5
abbrev LN:=a pFQ pFQ
abbrev xZ:=W lY aN
abbrev pFR:=i (t (g jK (g jK (g jK pFO))) pFP) (u LN (c (F 2 jK (i lY (S 1 a2 a2))) (c xZ (c xZ xZ))))
abbrev pFS:=my 4 34 8
abbrev pFT:=g rY (a pFS pFS)
abbrev pFU:=my 3 68 16
abbrev pFV:=a pFU pFU
abbrev LO:=B 15 jJ (B 15 jJ (a (s (A 5 pFR pFR) (h (e pFT pFT) (h pFV (c (e lS (b dC cG)) pFV)))) jJ))
abbrev pFW:=B 15 (b (f (c (d (d pFF pFF) (a (my 6 30 30) (g gD LI))) (a pFH pFH)) LL) (f LL LL)) (B 15 (a jJ jJ) LO)
abbrev pFX:=B 100 pE7 (E 45 (D 15 (B 20 pFD pFD) pFW) (D 15 (B 15 LO (B 15 jJ LO)) pFW))
abbrev pFY:=mz 6 8 2
abbrev pFZ:=e (a pFY pFY) (c cF gY)
abbrev x0:=g Td iB
abbrev pF0:=t (c (d (e pFZ pFZ) (d gI gI)) Kd) (c (g UT (a Lm Lm)) (b x0 x0))
abbrev pF1:=A 5 pF0 pF0
abbrev pF2:=a q4 lD
abbrev LP:=d dH dH
abbrev LQ:=mz 3 6 2
abbrev pF3:=L 1 kY kY
abbrev LR:=g gF (g gF (d gF fS))
abbrev x1:=my 9 17 8
abbrev gO:=a x1 x1
abbrev gP:=a x1 gO
abbrev pF4:=a gP gP
abbrev pF5:=d Hb hD
abbrev pF6:=e (d qG qG) (d (m pF5 (f c3 c3)) v7)
abbrev x2:=f gP gP
abbrev pF7:=a x2 x2
abbrev pF8:=i (j (a pF2 pF2) (f (d (q IZ (j (f LP LP) (t LP (n LQ (q pcA (H 2 kY pF3)))))) (d LR LR)) pF4)) (b (f (r pF6 pF6) pF4) pF7)
abbrev LS:=mz 6 7 5
abbrev x3:=g a0 (g a0 tH)
abbrev x4:=my 7 9 7
abbrev LU:=k fB (x a0 x3)
abbrev LV:=f (d iJ iJ) wE
abbrev pF9:=f (b (z (m (mr 3 6) (a (mz 6 6 5) F1)) (a LS (a LS (a LS x3)))) (a x4 (a x4 (a x4 (a x4 LU))))) LV
abbrev pGA:=d c9 c9
abbrev pGB:=b (z (d pGA pGA) pnD) (d q2 q2)
abbrev pGC:=j (B 1 pF9 pF9) (z (a (t Ev (h (b fP fP) (n h3 (e piM (f (g bN Au) d2))))) (d pGB pGB)) (d LV LV))
abbrev pGD:=C 20 (B 10 pF1 pF1) (C 10 (y pF8 pF8) (A 5 pGC pGC))
abbrev pGE:=A 5 IT IT
abbrev pGF:=my 4 70 15
abbrev pGG:=d nQ i5
abbrev pGH:=e rG k8
abbrev x5:=b (a (mz 3 15 1) (my 3 15 5)) (d (my 2 20 15) (d (mz 2 20 1) t2))
abbrev pGI:=g nQ (c x5 x5)
abbrev pGJ:=r i1 i1
abbrev pGK:=my 2 68 41
abbrev pGL:=my 4 68 30
abbrev oJ:=b KH aD
abbrev pGM:=F 1 (F 1 pGK (F 1 pGK xS)) (a (c (b Fh (b pE3 n0)) (a pGL pGL)) (b oJ Ke))
abbrev pGN:=my 3 68 30
abbrev pGO:=a pGN pGN
abbrev pGP:=my 9 68 30
abbrev LW:=c (h pGO (c (e KV (b dY aI)) pGO)) (a pGP pGP)
abbrev pGQ:=my 18 34 17
abbrev LX:=a pGQ pGQ
abbrev gQ:=b FM LX
abbrev pGR:=my 18 68 41
abbrev pGS:=o pGR (o pGR pE4)
abbrev x6:=A 585 (L 275 (B 140 pD8 pD8) pFX) (L 275 (B 135 pE7 (B 95 pGD (B 40 (B 25 (C 15 (s pGE (h (l (a pGF pGF) (D 2 pvW (e i1 i1))) (h (b pGG pGG) (n (my 2 70 55) (e (r iP iP) (d pGH aQ)))))) (s pGE (s (b pGI pGI) (p (i pGJ pGJ) (g (b iP aQ) (b x5 x5)))))) (E 18 (h (l pGM pGM) (a LW gQ)) (w pGS pGS))) pGD))) pFX)
abbrev pGT:=C 1140 x6 x6
abbrev LY:=mz 34 230 17
abbrev eY:=c a1 a1
abbrev pGU:=g aJ eY
abbrev pGV:=e mZ mZ
abbrev jL:=c a9 a9
abbrev pGW:=g aG jL
abbrev pGX:=my 7 34 16
abbrev pGY:=a pGX pGX
abbrev pGZ:=my 14 34 16
abbrev pG0:=a pGZ pGZ
abbrev pG1:=my 29 34 16
abbrev pG2:=a pG1 pG1
abbrev x7:=W bI bX
abbrev pG3:=my 8 17 8
abbrev LZ:=a pG3 pG3
abbrev pG4:=c (k (c Dq (g WG (c x7 x7))) (c bS HG)) LZ
abbrev pG5:=i (f (c (c (i pGU (b (l X6 pGV) pGW)) pGY) pG0) pG2) (u pG2 (l pG0 (e pG4 pG4)))
abbrev L0:=a (mz 3 57 3) (my 3 57 57)
abbrev L1:=a (mz 3 15 3) (my 3 15 15)
abbrev L2:=a (mz 3 29 3) (my 3 29 29)
abbrev L3:=b (b cH aV) fJ
abbrev pG6:=a (mz 3 14 3) (my 3 14 14)
abbrev L4:=W dK i8
abbrev L5:=mz 3 7 2
abbrev L6:=d L5 (a L5 L5)
abbrev x8:=b L4 L6
abbrev L7:=mz 3 29 2
abbrev pG7:=d L7 (a L7 L7)
abbrev pG8:=d xY (a xY xY)
abbrev pG9:=b x8 pG8
abbrev pHA:=b pG9 pG9
abbrev pHB:=d (e (i L0 (i L3 (b (b (e JO JO) aV) Jp))) (e L0 (b (e pG6 (e dU k5)) L2))) (b (b (b (b x8 x8) pG7) pHA) (b (b (b x8 (b L6 L6)) pG7) pHA))
abbrev L8:=mz 4 57 1
abbrev x9:=a A0 pU
abbrev pHC:=my 3 15 8
abbrev L9:=mz 4 29 1
abbrev Ma:=mz 4 115 1
abbrev pHD:=h (n (a (my 3 230 223) (b (b L0 (b (b bB L1) L2)) (a (mz 3 115 3) (my 3 115 115)))) pHB) (h (b (b (a L8 (a L8 L8)) (b (b (b x9 x9) (g pHC (d pHC (m aE bB)))) (a L9 (a L9 L9)))) (a Ma (a Ma Ma))) pHB)
abbrev Mb:=mz 17 57 8
abbrev oK:=a Mb Mb
abbrev Mc:=mz 17 29 8
abbrev yA:=a Mc Mc
abbrev yB:=a yA yA
abbrev pHE:=my 14 17 8
abbrev yC:=a pHE pHE
abbrev oL:=a yC yC
abbrev pHF:=g cN pv8
abbrev pHG:=c (b (c fX (m GS wI)) pHF) LZ
abbrev pHH:=i (a oK oK) (i yB (u oL (B 1 pHG pHG)))
abbrev pHI:=B 2 pHH pHH
abbrev pHJ:=mz 17 28 8
abbrev pHK:=a pHJ pHJ
abbrev pHL:=a pHK pHK
abbrev pHM:=a pHL pHL
abbrev pHN:=a oL oL
abbrev Md:=d wB wB
abbrev Me:=W iF aN
abbrev pHO:=my 5 15 6
abbrev Mf:=mz 5 15 2
abbrev Mg:=my 3 9 4
abbrev Mh:=a Mg Mg
abbrev pHP:=d Mh Mh
abbrev pHQ:=b (f (c Md Md) (c Md (a (mz 5 15 3) (g (my 2 15 12) (d Me Me))))) (f (g (a (my 3 15 13) wB) (a pHO (a Mf Mf))) (f (m (my 3 7 5) (g kF (c uH uH))) (c pHP pHP)))
abbrev pHR:=b puF aR
abbrev pHS:=h eT (c (b pHR aI) eT)
abbrev pHT:=b p3 bG
abbrev pHU:=c pHT oC
abbrev Mi:=k pHU l8
abbrev pHV:=p pGY (b Mi (c eB eB))
abbrev pHW:=u (f yB yB) (l (b oL oL) (B 1 pHV pHV))
abbrev Mj:=b iT gD
abbrev pHX:=mz 5 230 2
abbrev pHY:=mz 9 230 5
abbrev pHZ:=c (c (b (b (b iT iT) Mj) (b Mj Mj)) (a pHX pHX)) (a pHY pHY)
abbrev jM:=d Eo Eo
abbrev pH0:=b Ym jM
abbrev pH1:=b pH0 (b (b gU aN) b3)
abbrev pH2:=b jM xZ
abbrev pH3:=e pH1 (b (e jM (T 1 d4 qM)) pH2)
abbrev pH4:=mz 2 15 1
abbrev Mk:=T 1 d4 r7
abbrev pH5:=g (e (e pH0 (b (b (W fC bX) d4) (d pH4 pH4))) (b (e jM Mk) pH2)) (b (b iT (b bB pg5)) (b (b bB (b Ij Ij)) (b HR HR)))
abbrev pH6:=b jM Me
abbrev pH7:=b pH1 (b pH6 pH6)
abbrev pH8:=my 2 7 0
abbrev pH9:=my 2 14 0
abbrev pIA:=my 2 29 1
abbrev pIB:=my 2 58 6
abbrev pIC:=k fC aW
abbrev pID:=e bB (b pIC aK)
abbrev pIE:=h (d pH7 pH7) (n (b (b (b (b fB (d pH8 pH8)) (d pH9 pH9)) (d pIA pIA)) (d pIB pIB)) (i (e iT (e bB (b AK aV))) (e pID pID)))
abbrev pIF:=C 6 (v (D 2 (my 2 230 209) (e pH3 pH3)) (i pH5 pH5)) (j pIE pIE)
abbrev pIG:=mz 4 4 4
abbrev Ml:=b hH (X 0 0 0 pIG (V pIG))
abbrev Mm:=i oK (i yA (u yC (l sQ (b (p Ml Ml) (a (my 8 9 9) (mz 8 9 8))))))
abbrev pIH:=a Mb oK
abbrev pII:=d L3 L3
abbrev pIJ:=c pII pII
abbrev Mn:=b e4 e4
abbrev pIK:=b (b (g JG (m f2 (Z 3 0 0 (V (U aP)) (U (V (U aP)))))) Mn) (b Mn Mn)
abbrev pIL:=b (b L4 L4) pG8
abbrev oM:=Z 2 1 0 mZ (V d9)
abbrev pIM:=k (E 1 oM oM) uJ
abbrev Mo:=i oK (i yA (u yC (l sQ pIM)))
abbrev pIN:=b (b pDK L1) L2
abbrev pIO:=d pIN pIN
abbrev Mp:=mz 9 29 4
abbrev pIP:=D 18 (B 24 (a pHZ pHZ) (B 12 pIF pIF)) (A 9 (y (B 2 Mm Mm) (q Mm (j pIH (h (b pIJ pIJ) (h (b pIK pIK) (d (e (i pG6 (i dU p2)) (b (b pIC dU) L1)) (b pIL pIL))))))) (y (B 2 Mo Mo) (q Mo (j pIH (h (c pIO pIO) (b (j (f xR xR) (t xR Uo)) (a Mp (a Mp Mp))))))))
abbrev pIQ:=b bQ aZ
abbrev pIR:=c pIQ pIQ
abbrev yD:=k dQ F1
abbrev Mq:=G 2 tO (u tN (G 2 (c pIR pIR) (c (F 2 d1 kV) yD)))
abbrev jN:=mz 17 33 9
abbrev yE:=a jN jN
abbrev eZ:=a yE yE
abbrev Mr:=a jN eZ
abbrev pIS:=a Mq Mr
abbrev oN:=b cT gE
abbrev pIT:=d oN oN
abbrev pIU:=c pIT pIT
abbrev pIV:=i (b K8 g1) (r fT fT)
abbrev pIW:=my 5 33 6
abbrev yF:=h pIU (c pIV (a pIW pIW))
abbrev pIX:=q jN yF
abbrev pIY:=a jN yE
abbrev Ms:=a jN (a pIY pIY)
abbrev pIZ:=D 3 (B 2 pIS pIS) (a (a pIX eZ) Ms)
abbrev yG:=d oH oH
abbrev pI0:=c yG yG
abbrev pI1:=my 4 34 18
abbrev Mt:=C 7 (b pI0 pI0) (C 7 (b yG yG) (D 7 (b oH oH) (B 7 XH (F 4 paV (B 4 pI1 pC8)))))
abbrev Mu:=a Mt (f Ms Ms)
abbrev yH:=my 15 34 17
abbrev pI2:=a yH yH
abbrev yI:=a pI2 pI2
abbrev Mv:=a yI yI
abbrev pI3:=m bY gV
abbrev pI4:=f pI3 pI3
abbrev pI5:=g bD dH
abbrev pI6:=b pgF (b Lg cO)
abbrev Mw:=p pI6 pI6
abbrev pI7:=a (a Mq eZ) (a eZ eZ)
abbrev pI8:=u pI7 pI7
abbrev Mx:=f eZ eZ
abbrev pI9:=B 2 yE Mq
abbrev pJA:=B 11 pI8 (B 4 Mt (B 4 Mx (u pI9 pI9)))
abbrev pJB:=my 33 34 18
abbrev pJC:=my 16 34 16
abbrev pJD:=f (k (c pHT gM) l8) gO
abbrev My:=my 4 8 3
abbrev pJE:=a My My
abbrev gR:=g aJ aD
abbrev yJ:=c gR gR
abbrev pJF:=b (f (f (c pEN pJE) X9) (f nZ nZ)) yJ
abbrev yK:=a LK LK
abbrev yL:=c (B 1 pJF pJF) (b yK yK)
abbrev yM:=B 2 yL yL
abbrev pJG:=B 4 yM yM
abbrev pJH:=a cP cP
abbrev pJI:=b (A 5 pJH UG) (a fY fY)
abbrev Mz:=b oF oF
abbrev pJJ:=a Mc yB
abbrev qg8:=A 60 (A 30 (L 14 (L 7 pIZ pIZ) (B 7 Mu (C 7 (d Mv Mv) (D 7 Mv (B 7 yI (y (l (g (ml 2 34 0 23 23 0) (b (b pI4 pI4) (k (x bD KI) (g Yy (b pI5 fP))))) Mw) (y yH (i (t LN pFP) (u LN (c (p Mk Mk) pFO)))))))))) (L 15 pJA pJA)) (A 33 (L 16 (B 4 Mu pI8) (o Mu (B 2 Mt (a (B 2 pJB (l (a pJC pJC) (E 1 pJD pJD))) (f Mr Mr))))) (B 17 (E 8 pJG pJG) (o (E 4 yM yM) (y (u yL yL) (f (s (b sS sS) (s (b sR sR) (d pJI Mz))) (f pJJ pJJ))))))
abbrev pJK:=c nX nX
abbrev pJL:=a pJK pJK
abbrev pJM:=a (q LW LW) (b peJ pJL)
abbrev pJN:=D 6 pJM pJM
abbrev oO:=x aD (c iB iB)
abbrev MA:=b peR (f tJ oO)
abbrev pJO:=e lS (b d8 bV)
abbrev pJP:=my 3 68 19
abbrev pJQ:=a pJP pJP
abbrev pJR:=c pJO pJQ
abbrev pJS:=o gQ (o gQ (o gQ (a (h (h pJO pJR) (h pJQ pJR)) gQ)))
abbrev pJT:=o MA pJS
abbrev MB:=o (a gQ gQ) pJS
abbrev pJU:=C 18 (D 9 (a MA MA) pJT) (D 9 MB pJT)
abbrev pJV:=a (mz 9 30 9) (my 9 30 30)
abbrev pJW:=a pJV pJV
abbrev pJX:=c LI LI
abbrev pJY:=a LJ LJ
abbrev pJZ:=d xV (a pJY pJY)
abbrev pJ0:=b pJZ pJZ
abbrev pJ1:=a xW (a yK yK)
abbrev pJ2:=f pJ1 pJ1
abbrev MC:=d pJ2 pJ2
abbrev pJ3:=A 45 (E 27 (C 12 pJN pJN) pJU) (E 18 pJU (c (D 9 MB MB) (b (z (a (a (c pJW pJW) (a (my 18 30 30) (g gD (c pJX pJX)))) (c pJ0 pJ0)) MC) (z MC MC))))
abbrev qhC:=A 3849 (E 2280 (C 1140 qf8 x6) pGT) (E 2280 (C 1140 (D 192 (C 118 (B 84 (B 15 (B 12 (B 8 LY (A 4 pG5 pG5)) (B 12 (a LY LY) (C 6 pHD pHD))) (A 7 (v pHI pHI) (A 4 (t (f pHM pHM) (h (b pHN pHN) (q pHQ (a (h Ke pHS) pHQ)))) (B 2 pHW pHW)))) (D 42 pIP pIP)) qg8) (B 96 pJ3 pJ3)) x6) pGT)
abbrev pJ4:=b HJ c2
abbrev MD:=e (e m5 HJ) pJ4
abbrev ME:=D 2 MD MD
abbrev MF:=f hL Eh
abbrev pJ5:=mz 5 70 2
abbrev pJ6:=mz 9 70 5
abbrev pJ7:=k f6 (f gR yJ)
abbrev pJ8:=b pJ7 pJ7
abbrev pJ9:=a (w (v ME ME) (s ME (n MD (i JQ pr4)))) (b (b (b (k jE (f aD yJ)) (b MF (f aD (c a1 xN)))) (c (c dN (a pJ5 pJ5)) (a pJ6 pJ6))) (b pJ8 pJ8))
abbrev pKA:=B 17 pJ9 pJ9
abbrev pKB:=e (b iR c2) pJ4
abbrev pKC:=r pKB pKB
abbrev yN:=D 2 pKC pKC
abbrev pKD:=D 4 yN yN
abbrev pKE:=a JM JM
abbrev pKF:=mz 5 36 3
abbrev pKG:=a pKF pKF
abbrev pKH:=g (my 4 6 5) pmR
abbrev pKI:=mz 5 11 3
abbrev pKJ:=a pKI pKI
abbrev MG:=X 5 0 0 (V eD) (a eD t9)
abbrev pKK:=mz 5 10 3
abbrev yO:=a pKK pKK
abbrev pKL:=mz 5 20 3
abbrev pKM:=a pKL pKL
abbrev pKN:=a Jm Jm
abbrev pKO:=mz 5 17 3
abbrev pKP:=a pKO pKO
abbrev pKQ:=B 1 (my 4 5 2) (x a2 e7)
abbrev pKR:=m pKQ pKH
abbrev MH:=my 4 9 8
abbrev pKS:=j (j (b (b (g (my 4 15 13) (b Hq HT)) pKE) (a pKG pKG)) (b (j (b pKH (a pKJ pKJ)) (b puK (a Lq Lq))) (b (b MG (a yO yO)) (a pKM pKM)))) (e (i pKN (i (a pKP pKP) (e pKR pKR))) (b (b (b (m pKQ MG) (d MH m9)) pKE) pKN))
abbrev pKT:=F 20 (D 8 pKD pKD) (D 12 (v yN yN) (D 6 pKS pKS))
abbrev pKU:=C 72 (A 34 pKA pKA) (A 36 pKT pKT)
abbrev MI:=B 140 pKU pKU
abbrev pKV:=c aF Uj
abbrev pKW:=c pKV pCG
abbrev MJ:=c pCI pKW
abbrev pKX:=my 17 34 18
abbrev MK:=a vR (a pKX pKX)
abbrev ML:=d a6 a6
abbrev pKY:=b (f ML ML) (a AC dS)
abbrev MM:=g (b pKY pKY) prM
abbrev pKZ:=b Dd hD
abbrev pK0:=mz 7 7 2
abbrev pK1:=E 1 (d mX mX) (g pqE (m tH (a (f pKZ (m QT dL)) (a pK0 pK0))))
abbrev pK2:=u MK (l MM (e pK1 pK1))
abbrev pK3:=A 4 (j (a MJ MJ) I0) (i pK2 pK2)
abbrev pK4:=j pq8 (t vR (h (b mG mG) pHS))
abbrev pK5:=my 16 17 9
abbrev pK6:=c f4 p1
abbrev pK7:=f BC BC
abbrev MN:=d iF iF
abbrev pK8:=m e5 MN
abbrev pK9:=O 1 (d pK8 pK8) (a (k Cj cP) (a Jw Jw))
abbrev pLA:=G 1 (d pK7 pK7) pK9
abbrev MO:=g cC d3
abbrev pLB:=a MO MO
abbrev pLC:=e (T 1 pLB (H 1 (a d9 d9) (Z 1 0 1 (V (U d9)) (U (V (U (z dB a4))))))) (r (my 4 17 9) pEU)
abbrev oP:=b cM LZ
abbrev pLD:=my 5 8 3
abbrev pLE:=a pLD pLD
abbrev pLF:=f (f X7 pLE) rQ
abbrev pLG:=mz 34 35 19
abbrev MP:=f bL bL
abbrev pLH:=b MP MP
abbrev MQ:=z kY pEV
abbrev pLI:=e pLH (b (f MQ k0) (g cN Zs))
abbrev pLJ:=p pLI pLI
abbrev pLK:=my 2 8 2
abbrev pLL:=m bL B7
abbrev pLM:=g My (f pLL pLL)
abbrev pLN:=a Bp fH
abbrev pLO:=my 5 8 7
abbrev pLP:=a pLO (a pLO r8)
abbrev pLQ:=f pLP pLP
abbrev MR:=t J6 (h fE (G 3 (a Ck Ck) (n cK pu0)))
abbrev MS:=my 4 17 8
abbrev pLR:=k (a bG bG) Ar
abbrev pLS:=mz 17 20 9
abbrev pLT:=a pLS pLS
abbrev pLU:=B 1 MH (m dB (d cI cI))
abbrev pLV:=d e8 e8
abbrev pLW:=k (g d0 AY) dF
abbrev pLX:=d pLW pLW
abbrev pLY:=x aP dK
abbrev yP:=d a9 (a dD dD)
abbrev pLZ:=d yP yP
abbrev MT:=my 3 9 7
abbrev pL0:=mz 9 9 6
abbrev pL1:=d Ii gC
abbrev pL2:=d pL1 pL1
abbrev MU:=mz 9 17 6
abbrev pL3:=a MU MU
abbrev MV:=a pL3 pL3
abbrev oQ:=my 4 9 3
abbrev pL4:=h (d pL2 pL2) (j MV (b (O 3 (a oQ oQ) (n oQ (m lX (d x9 x9)))) (g MH (d m9 m9))))
abbrev pL5:=q pL4 pL4
abbrev qhI:=B 51 (B 7 pK3 pK3) (A 25 (B 20 (q pK4 pK4) (A 10 (E 6 (i (B 2 (a pK5 pK5) (p pK6 pK6)) (p pLA pLA)) (l (l pLC pLC) (B 2 (c (b (b Hp Bf) n0) oP) (e pLF pLF)))) (B 10 (a pLG pLG) (E 5 (h pLJ (h FN (l fZ (e dY (e aV (b (f (d aT (ml 2 3 0 3 2 0)) aC) aW)))))) (h pLJ (h FN (F 2 qC peP))))))) (C 12 (A 6 (A 6 (x (G 1 (d pLM pLM) (d (c cF hV) (z (x pjU (z pLN pLN)) (m A7 (d cP pJH))))) (x (a pLQ pLQ) (a eU (a eU wE)))) (a (t MR MR) tJ)) (B 6 (k (c (g MS (b (a b2 b2) pLR)) Lr) (a pLT pLT)) (h (d (i (e (a m1 m1) (m TC (d l0 l0))) (e pLU pLU)) (b (b pLV pLR) (b pLX pLX))) (j (k (m (g l5 pLY) nK) (f pLZ pLZ)) (b (O 3 yP (D 3 yP (D 3 MT (q MT DQ)))) (a oE (a pL0 pL0))))))) (A 6 pL5 pL5)))
abbrev pL6:=my 4 34 17
abbrev pL7:=a pL6 pL6
abbrev yQ:=d pL7 pL7
abbrev gS:=c yQ yQ
abbrev pL8:=c Fc eT
abbrev MW:=v gS (v yQ (B 2 pL8 pL8))
abbrev pL9:=my 3 34 25
abbrev pMA:=mz 3 4 1
abbrev MX:=k (a pMA pMA) bH
abbrev pMB:=g bD c9
abbrev pMC:=c aB yO
abbrev pMD:=b (x MX (x pMB (g pMB pkP))) (a pMC pMC)
abbrev pME:=b pMD pMD
abbrev pMF:=k pa4 (c Ld Ld)
abbrev MY:=a K6 K6
abbrev pMG:=b (z iM iM) (x LD pEX)
abbrev pMH:=f (i (g (b BE BE) (d MY MY)) (O 2 Hq (m (l a5 p9) (a qZ mF)))) (c pMG pMG)
abbrev MZ:=f tA a3
abbrev pMI:=a MZ MZ
abbrev pMJ:=f (u pMH pMH) pMI
abbrev pMK:=B 4 pMJ pMJ
abbrev M0:=b vY gJ
abbrev pML:=d M0 M0
abbrev pMM:=e vY (e gE iQ)
abbrev M1:=my 2 69 60
abbrev pMN:=l (c pML pML) (c (r pMM pMM) (g M1 (g M1 (d M1 M0))))
abbrev pMO:=my 2 17 5
abbrev pMP:=my 2 9 3
abbrev pMQ:=b (d pMO pMO) (b bJ (d pMP pMP))
abbrev pMR:=b a9 a9
abbrev M2:=b (b (d AA h7) fE) pMR
abbrev pMS:=g pMQ (g pMQ M2)
abbrev pMT:=e bF iQ
abbrev pMU:=p pMT pMT
abbrev pMV:=mz 17 70 10
abbrev pMW:=d v3 (b vY i5)
abbrev pMX:=my 2 70 10
abbrev oR:=my 2 35 30
abbrev pMY:=g oR (d oR gJ)
abbrev pMZ:=b v4 (b eS gG)
abbrev M3:=b c6 c6
abbrev pM0:=h (e (c pMW pMW) (c (d (b ps9 aH) (d pMX pMX)) (b pMY pMY))) (h pMZ (c (i (e M3 v5) (e v5 v5)) pMZ))
abbrev pM1:=c a8 a8
abbrev yR:=my 7 9 3
abbrev pM2:=mz 17 17 6
abbrev pM3:=mr 5 17
abbrev yS:=my 5 17 4
abbrev pM4:=b J7 J7
abbrev pM5:=f a9 l8
abbrev pM6:=c (p vP (b (a pM3 yS) pM4)) (b xL (k jB pM5))
abbrev pM7:=f a9 pGW
abbrev pM8:=c (p pn2 (b pw9 pM4)) (b (k jL Dl) (k l8 pM7))
abbrev pM9:=p pM8 pM8
abbrev pNA:=d hW hW
abbrev pNB:=b hD qT
abbrev pNC:=d pNB pNB
abbrev M4:=d a9 fQ
abbrev M5:=b (x pLY mF) M4
abbrev pND:=f (f (k (g wC (f pNA pNA)) (c pNC pNC)) pz6) (f M5 (g a1 (c M5 M5)))
abbrev pNE:=d eO eO
abbrev pNF:=H 1 c3 (a po1 (a Iy Iy))
abbrev M6:=mz 8 8 3
abbrev pNG:=m (mz 3 8 2) (a M6 (g (b bQ cE) (m cK (x cK fP))))
abbrev pNH:=g gJ (d gJ gJ)
abbrev pNI:=c (g (e lI pl6) pNH) (g oR (g oR (g oR pNH)))
abbrev pNJ:=d bF bF
abbrev pNK:=my 6 7 0
abbrev pNL:=my 5 6 0
abbrev pNM:=f cP (a pNL pNL)
abbrev pNN:=g aJ (g aJ gR)
abbrev pNO:=f (k (c cF hA) (f hA hA)) kS
abbrev pNP:=t MK prO
abbrev pNQ:=my 9 34 23
abbrev pNR:=my 2 34 22
abbrev pNS:=e pCV Cp
abbrev M7:=f MN MN
abbrev pNT:=x cC M7
abbrev pNU:=G 1 (a pNT pNT) pK9
abbrev pNV:=my 16 17 8
abbrev pNW:=a pNV pNV
abbrev e0:=b fK pNW
abbrev pNX:=my 3 7 3
abbrev oS:=b (c fX (a pNX pNX)) lC
abbrev pNY:=mz 17 18 8
abbrev oT:=a pNY pNY
abbrev M8:=mr 2 17
abbrev pNZ:=j (u e0 (l oP (i (c a1 pGU) (p oS oS)))) (p (i oT (u gO (k (F 2 d1 (u bZ (l aZ Cc))) Db))) (b (f (c (d M8 aJ) aD) xN) (f mG mG)))
abbrev yT:=k Eg (f iA iA)
abbrev pN0:=j IN (f (c pHR aD) pNN)
abbrev pN1:=B 6 pNZ (A 6 (c yT yT) (h pN0 pN0))
abbrev M9:=f (g (k xQ Vc) puL) (a oE oE)
abbrev pN2:=i CF (E 1 M9 M9)
abbrev pN3:=B 2 pN2 pN2
abbrev pN4:=v pN3 pN3
abbrev Na:=A 8 pN4 pN4
abbrev pN5:=F 1 oG wC
abbrev pN6:=b (f (k (c pN5 qK) uJ) gO) oT
abbrev pN7:=p pN6 pN6
abbrev pN8:=a eK (a eK hP)
abbrev pN9:=f (g eK (d eK pN8)) Kp
abbrev yU:=a gO gO
abbrev jO:=a x1 yU
abbrev pOA:=E 5 (f pN9 pN9) (c (F 5 Mz (D 5 (my 5 34 18) pJI)) (b jO jO))
abbrev pOB:=B 19 Na (B 10 (B 4 pNZ (i pN7 pN7)) (A 5 pOA pOA))
abbrev pOC:=A 135 (B 69 qhI (B 38 (A 16 (a (A 7 (E 4 MW MW) (t MW (c (n i3 (d (D 3 pL9 (q pL9 q9)) i3)) puB))) (k Mx (c (c pME pME) (a pMF pMF)))) (A 8 pMK pMK)) (B 21 (C 8 (A 5 (B 2 pMN pMN) (a (s (g (my 2 70 45) (b pMS pMS)) (p (i pMU pMU) (c (b pGH aH) (b M2 M2)))) (a pMV pMV))) (B 4 pM0 pM0)) (B 14 (A 4 (i (c (b (p (c pM1 pM1) (G 1 dZ (f cF (a yR yR)))) Cw) (b (a pM2 pM2) (c (c a8 Bw) (f plW poD)))) (p pM6 pM6)) (i pM9 pM9)) (A 7 (A 5 (E 1 pND pND) (t (u (f (g gF LR) KB) (l (c pNE pNE) (k (p pNF pNF) (a p8 St)))) (f (f (t Cz (c GZ (a (my 5 9 5) kU))) gP) (c (b pNG pNG) (a (mz 9 18 6) (b oE oE)))))) (B 7 (mz 34 70 19) (j (l pNI pNI) (u (f (p (c pNJ pNJ) (c b0 (b (a pNK pNK) pNM))) (f eY (c bC pNN))) (E 1 pNO pNO))))))))) (B 70 (B 32 (B 22 (A 5 (j pNP pNP) (i (t MK (c (q pNQ (q pNQ (l (F 1 pNR (F 1 pNR e9)) (e pNS pNS)))) MM)) (f (c (e pNU pNU) MM) pMI))) (A 11 pN1 pN1)) (A 16 Na Na)) (A 35 pOB pOB))
abbrev pOD:=b (b jA jA) (b gE dA)
abbrev pOE:=e (c pOD pOD) HN
abbrev pOF:=B 1 pOE pOE
abbrev pOG:=D 2 pOF pOF
abbrev pOH:=c aA (a Ew Ew)
abbrev pOI:=k nZ (f jL jL)
abbrev pOJ:=b (k c5 Ef) pOI
abbrev Nb:=b (b (b lU rR) (b rR rR)) (b pOJ pOJ)
abbrev pOK:=a (b (A 9 KC (A 9 eI (A 9 lU Rm))) (b pCB (b pOH pOH))) Nb
abbrev pOL:=a Nb Nb
abbrev pOM:=c (F 2 (my 2 139 77) psA) (b (c Jc Jc) (b (c aH HL) Ip))
abbrev pON:=B 2 pOM pOM
abbrev pOO:=D 17 (F 9 (D 4 pOG pOG) (a pOK pOL)) (D 9 (B 4 pON pON) (D 9 pOL (o (my 9 139 77) pOK)))
abbrev pOP:=my 6 17 8
abbrev Nc:=a pOP pOP
abbrev pOQ:=c HD Nc
abbrev pOR:=a pOQ pOQ
abbrev pOS:=a pOR pOR
abbrev pOT:=c JI JI
abbrev pOU:=d wV wV
abbrev pOV:=f M9 yU
abbrev pOW:=B 1 pOV pOV
abbrev pOX:=mz 3 8 1
abbrev Nd:=a pOX pOX
abbrev pOY:=c (e (d Nd Nd) (m qO Av)) BT
abbrev pOZ:=i (x (a MR tB) (d bW (a bW (a bW (a bW (a bW (a bW (a bW eI)))))))) (a (E 1 pOY pOY) (f x0 x0))
abbrev pO0:=B 10 (E 4 (h (b pOS pOS) (D 3 (b pOT pOT) (d Zx (b pOU pOU)))) (u pOW pOW)) (s pOZ pOZ)
abbrev pO1:=A 17 pO0 pO0
abbrev yV:=a (my 4 18 18) (mz 4 18 4)
abbrev Nf:=b Jf eR
abbrev pO2:=i (e pl9 (b (b (b Ml n2) yV) HL)) (p Nf Nf)
abbrev yW:=e (e m5 vN) Nf
abbrev pO3:=a (my 6 18 18) mV
abbrev Ng:=b (b RP F2) pO3
abbrev pO4:=l (h pO2 pO2) (c (F 2 (my 2 279 154) yW) (b (c H1 H1) (b (b Ng Ng) (b Ng Ip))))
abbrev pO5:=B 8 pO4 pO4
abbrev pO6:=s (D 2 yW yW) (n yW (i (e IL m7) (e m7 m7)))
abbrev pO7:=mz 6 70 3
abbrev pO8:=b v1 v1
abbrev pO9:=b (b (b AO (b xL pOI)) (c dN (a pO7 pO7))) (b pO8 pO8)
abbrev Nh:=a pO6 pO9
abbrev pPA:=B 36 (B 16 pO5 pO5) (F 18 (o Nh Nh) (D 9 Nh (o pO9 (o (my 9 279 154) pO6))))
abbrev pPB:=B 272 MI (A 136 (A 68 (D 34 pOO pOO) (A 34 pO1 pO1)) (D 68 pPA pPA))
abbrev Ni:=D 552 pPB pPB
abbrev pPC:=b jF (W (b (T 0 bY bY) bS) n0)
abbrev Nj:=e I6 iS
abbrev pPD:=p nN nN
abbrev pPE:=a (my 4 34 34) (mz 4 34 4)
abbrev pPF:=f TI JW
abbrev pPG:=c (c (g dE pPE) (a (my 10 34 34) (mz 10 34 10))) (f pPF pPF)
abbrev jP:=my 2 15 9
abbrev Nk:=g jP UY
abbrev pPH:=f puX m3
abbrev pPI:=x aG uJ
abbrev pPJ:=f pPI pPI
abbrev pPK:=k GW HB
abbrev pPL:=n pX (b lJ aR)
abbrev pPM:=t (f pPK pPK) (h (a (my 8 18 18) (mz 8 18 8)) (h yV (n bT pPL)))
abbrev pPN:=t (k (f (g jP (g jP (g jP (g jP Nk)))) pPH) (c (c (g bT dA) (b l9 l9)) pPJ)) pPM
abbrev pPO:=c fR fR
abbrev pPP:=a (my 6 16 16) (mz 6 16 6)
abbrev pPQ:=j pPP B3
abbrev pPR:=k pjQ GJ
abbrev Nl:=f (h (c pPO pPO) (h (g (my 2 33 18) fR) pPQ)) (k (c (g bT yV) plX) (c pPR pPR))
abbrev pPS:=g (my 2 35 20) (c gC gC)
abbrev pPT:=mz 2 32 1
abbrev yX:=d pPT pPT
abbrev oU:=b yX (b b3 bF)
abbrev Nm:=c oU oU
abbrev Nn:=g (my 2 65 35) Nm
abbrev pPU:=f (g lA dQ) fM
abbrev pPV:=b B6 B6
abbrev pPW:=mr 2 70
abbrev pPX:=a (mz 9 70 9) (my 9 70 70)
abbrev pPY:=s (c (g (my 2 70 35) nH) (a (my 10 70 70) (mz 10 70 10))) (c (b (j (l jC (l aS (r M8 M8))) (c pPL yV)) (a (my 8 35 35) (mz 8 35 8))) pPX)
abbrev No:=A 15 (w (v (l (b (a (my 8 69 69) (mz 8 69 8)) puU) (l (b (g vZ (g vZ (b UN TB))) (c pPC pPC)) (p Nj Nj))) (l pPD pPD)) (A 6 (j pPG pPN) (j Nl Nl))) (A 7 (E 5 (t (c (c gC (c pPS pPS)) HI) pPN) (s (c Nn (c oU (c Nn Nn))) (s (c Nm Nm) (s oU (s oU (j (i pPP (e pPU pPU)) pPQ)))))) (s (l (c pPV pPV) (c (c (r pPW pPW) nH) pPX)) pPY))
abbrev pPZ:=A 30 No No
abbrev pP0:=B 60 pPZ pPZ
abbrev Np:=b aA dI
abbrev pP1:=b (b (b (b cI aA) Np) (b Np Np)) (b dN c4)
abbrev pP2:=e aF (b (b k5 Rg) aA)
abbrev Nq:=i i6 (e pP2 pP2)
abbrev pP3:=C 6 (d pP1 (d (my 2 279 225) (b (b ps8 nM) (b nM nM)))) (D 3 Nq Nq)
abbrev yY:=d Nq pP1
abbrev Nr:=h yY yY
abbrev pP4:=r i6 i6
abbrev pP5:=my 3 8 4
abbrev Ns:=b kR a6
abbrev pP6:=b (m aE aB) hU
abbrev pP7:=d pP6 pP6
abbrev pP8:=c pP7 pP7
abbrev Nt:=r oG hB
abbrev pP9:=b (x Nt hS) Rw
abbrev Nu:=b u8 u8
abbrev pQA:=C 24 (w (C 6 pP3 pP3) (h Nr (c yY (g (my 3 279 147) (a (my 3 279 225) (b (b (b ps4 b9) nW) (b nW nW))))))) (C 12 (C 6 Nr Nr) (h (A 5 (l pP4 pP4) (i (b (b (b (f (n pP5 (q (my 3 8 6) Ns)) pmN) Up) (c tR tR)) pP8) (i (c m6 m6) (e pP9 pP9)))) (c yY (a (my 5 279 225) (b (b (b pvA u8) Nu) (b Nu Nu))))))
abbrev Nv:=A 45 pQA pQA
abbrev jQ:=e pr5 (b (b pqR c1) c2)
abbrev jR:=r jQ jQ
abbrev Nw:=D 2 jR jR
abbrev Nx:=v Nw Nw
abbrev pQB:=C 17 (C 8 Nx Nx) (w Nx (s Nw (a (h (e Nj pv1) (i (e iU (b nA b8)) (e Jd Jd))) (b (b (b (b (k bM cZ) eQ) plT) (a (mz 5 72 5) (my 5 72 72))) (b nG nH)))))
abbrev pQC:=C 33 pQB pQB
abbrev pQD:=B 66 pQC pQC
abbrev pQE:=my 33 558 542
abbrev yZ:=p jQ jQ
abbrev y0:=l yZ yZ
abbrev pQF:=v y0 y0
abbrev pQG:=e jQ jQ
abbrev pQH:=B 33 pQE (B 33 pQE (C 17 (A 8 pQF pQF) (w (A 4 y0 y0) (s (i yZ yZ) (h pQG (e (e (e iU HZ) (b HZ H2)) (e JX (b (b (e bV HY) b8) H2))))))))
abbrev pQI:=g U2 U3
abbrev pQJ:=a pQI pQI
abbrev pQK:=mz 5 6 1
abbrev pQL:=a pQK pQK
abbrev pQM:=m (p t6 t6) (a pQL pQL)
abbrev pQN:=d FQ FQ
abbrev pQO:=f pQN pQN
abbrev pQP:=a t9 t9
abbrev pQQ:=g Yr Er
abbrev pQR:=a pQQ pQQ
abbrev pQS:=d pQR pQR
abbrev pQT:=g psF v0
abbrev pQU:=a pQT pQT
abbrev pQV:=b (k (D 2 (m (Z 3 0 0 (U (V (U f2))) (z uP uP)) (X 20 0 0 (V oI) pEW)) pQM) (d pQU pQU)) pQS
abbrev Ny:=i pQV pQV
abbrev pQW:=A 8 (A 4 (i (d pQJ pQJ) (b (b (L 2 Sr pQM) (x pQO (g pQO (z pQP MG)))) pQS)) Ny) (A 4 Ny Ny)
abbrev y1:=C 14 pQW pQW
abbrev pQX:=C 28 y1 y1
abbrev pQY:=m iW Ia
abbrev pQZ:=b (b (e pQY pQY) Ig) pnJ
abbrev y2:=b iY (b (m nC u6) (b Ib Ib))
abbrev oV:=f H5 H5
abbrev pQ0:=a (f g7 dQ) oV
abbrev pQ1:=b (b (m iW H6) nD) nF
abbrev Nz:=my 3 6 5
abbrev y3:=z cR pQP
abbrev pQ2:=x dM y3
abbrev pQ3:=m dM pQ2
abbrev pQ4:=b pQ3 pQ3
abbrev pQ5:=e iV (b (b (m iW pQ2) (f y3 y3)) nF)
abbrev pQ6:=h (A 9 (A 6 (j iV iY) (j iY iY)) (j (j (b (k (D 3 dM (n Nz (D 3 Nz (q Nz g7)))) nD) Ig) iY) y2)) (i (b (e iV pnF) (b iV (b pQ4 pQ4))) (e pQ5 pQ5))
abbrev NA:=my 2 279 147
abbrev pQ7:=b (b I6 vK) (b vK vK)
abbrev pQ8:=i nN (e wH wH)
abbrev NB:=h (n NA (h pQ7 pQ8)) (c pQ8 (g NA (g NA pQ7)))
abbrev NC:=B 6 NB NB
abbrev pQ9:=d cA aF
abbrev pRA:=d HV HV
abbrev ND:=my 3 35 17
abbrev NE:=b (c (n (d ND (a ND ND)) (b (b kQ pR) (d dI dI))) pP8) (c pvI (a (my 9 35 28) (b n9 (a (mz 9 18 9) (my 9 18 18)))))
abbrev pRB:=D 27 (B 12 NC NC) (B 15 NC (o NB (A 6 (j (c (b (g cA (c pQ9 pQ9)) (a (my 7 35 25) (g (my 2 35 25) (b Ff (c bO ph2))))) (c pRA pRA)) NE) (j NE NE))))
abbrev pRC:=l jR jR
abbrev y4:=e kW eP
abbrev pRD:=B 1 y4 y4
abbrev pRE:=D 2 pRD pRD
abbrev NF:=a yT yT
abbrev NG:=b NF NF
abbrev pRF:=b (b (b (w (A 4 pRE pRE) (a DU pDP)) NF) NG) (b NG NG)
abbrev pRG:=B 17 pRF pRF
abbrev pRH:=B 34 pRG pRG
abbrev pRI:=F 153 (A 51 pRB pRB) (D 136 (w (A 4 pRC pRC) (s (i jR jR) (n pQG (e (e (b HX dN) psQ) (e nT (b m7 dN)))))) (A 68 pRH pRH))
abbrev pRJ:=C 255 pRI pRI
abbrev qiS:=C 1020 (C 561 (B 270 (B 120 pP0 pP0) (B 180 Nv (B 90 Nv Nv))) (B 297 (A 132 pQD pQD) (B 231 (C 33 pQH pQH) (C 119 (A 56 pQX pQX) (C 63 (A 28 y1 y1) (C 42 (A 10 (A 6 (j pQZ y2) (j y2 y2)) (A 5 (j pQZ pnK) (i (j iV (b (j u6 (H 3 Ic pQ0)) nF)) (e pQ1 pQ1)))) (A 21 pQ6 pQ6))))))) (C 510 pRJ pRJ)
abbrev pRK:=e pPE (e jC piB)
abbrev pRL:=p pRK pRK
abbrev pRM:=mz 15 15 12
abbrev pRN:=b (f pHF m3) Io
abbrev pRO:=b (k n2 uK) (a (mz 9 19 9) (my 9 19 19))
abbrev pRP:=f (f (u (a (mz 8 16 7) (my 8 16 14)) (c (e oM oM) (b q1 pQ))) (f Cb JW)) (c pRO pRO)
abbrev pRQ:=i pRP pRP
abbrev pRR:=A 4 pRQ pRQ
abbrev NH:=A 16 (C 6 (A 5 (c (l pRL pRL) (b (c (g dE (a (mz 5 34 5) (my 5 34 34))) (a (mz 11 34 11) (my 11 34 34))) (c aH (g (my 2 35 21) (b (a (my 14 17 17) (mz 14 17 14)) (f (c (g Yn jM) (b x3 x3)) (f LU LU))))))) pPY) (j (j pPG (t (k (f (g jP (c Nk Nk)) pPH) (c (g bT pO3) (f uK uK))) pPM)) (b Nl (f (b (X 45 0 0 pRM (V pRM)) (c (g bT eQ) pPJ)) (c pRN pRN))))) (C 8 pRR pRR)
abbrev pRS:=C 62 (C 31 No NH) (C 31 NH NH)
abbrev pRT:=A 123 pRS pRS
abbrev pRU:=B 246 pRT pRT
abbrev oW:=e bF I4
abbrev NI:=mz 3 17 2
abbrev NJ:=d NI (a NI NI)
abbrev pRV:=b NJ NJ
abbrev pRW:=b (b (b c3 c3) bA) nV
abbrev pRX:=g (F 1 (my 2 69 45) (e ps7 oW)) (b (c pRV pRV) (c pRW pRW))
abbrev NK:=D 2 (mz 3 70 2) (F 2 (my 2 70 46) (e oW oW))
abbrev NL:=b t7 t7
abbrev pRY:=c (i NK NK) (b NL NL)
abbrev NM:=A 4 (i pRX (c NK NL)) pRY
abbrev NN:=d fF (a LB LB)
abbrev pRZ:=b (b NN G8) k2
abbrev pR0:=b k2 k2
abbrev NO:=b pRZ pR0
abbrev NP:=d (a LQ LQ) kI
abbrev pR1:=b pkC (b NP NP)
abbrev pR2:=b NO (b pR1 pR0)
abbrev NQ:=A 4 (i pRX (p pR2 pR2)) pRY
abbrev pR3:=A 7 NM NQ
abbrev pR4:=b dC c6
abbrev pR5:=mz 3 34 2
abbrev pR6:=k pF5 NP
abbrev y5:=mz 3 69 2
abbrev pR7:=d y5 (a y5 y5)
abbrev oX:=mz 3 35 2
abbrev y6:=d oX (a oX oX)
abbrev pR8:=b Jk y6
abbrev pR9:=i c6 (i bR (b pk8 cH))
abbrev pSA:=D 2 oX pR9
abbrev NR:=d fL bR
abbrev NS:=b NR NR
abbrev pSB:=b (b (r (mz 3 16 2) (b wC aK)) NS) (b NS NS)
abbrev pSC:=e (i pSA pSA) pSB
abbrev pSD:=b Hm Hm
abbrev NT:=mz 3 139 2
abbrev pSE:=a NT NT
abbrev pSF:=mz 3 140 2
abbrev pSG:=mz 5 279 5
abbrev oY:=A 9 (A 5 (c (j (e (d pR4 (a pR5 pR5)) NO) (e (i pR1 (e pR6 pR6)) NO)) (b (c pR7 pR7) (c pR8 pR8))) (c pSC (b pSD pSD))) (c (A 5 (F 4 pSE (e (D 3 y5 (i pR4 pR9)) pSB)) (F 5 (a pSF pSF) pSC)) (a pSG (a pSG (my 5 279 279))))
abbrev pSH:=C 19 oY oY
abbrev pSI:=a mU GJ
abbrev y7:=k (g g6 (a ph4 cZ)) pSI
abbrev NU:=f y7 y7
abbrev pSJ:=b dK dK
abbrev NV:=Z 6 0 0 (U (V (U eH))) pSJ
abbrev pSK:=b Ji Ji
abbrev pSL:=b (c NV NV) (c pSK pSK)
abbrev pSM:=mz 9 35 9
abbrev pSN:=mz 19 35 19
abbrev oZ:=f (c (c (F 5 oX (j (b (e xQ xQ) NR) (D 3 (mz 3 18 2) (b e6 bR)))) t7) (a pSM (a pSM (my 9 35 35)))) (a pSN (a pSN (my 19 35 35)))
abbrev NW:=E 5 oZ oZ
abbrev pSO:=A 10 (E 5 (t (f NU NU) (h (b y7 y7) (c (e (b (e NN NN) k2) pRZ) (b pSL pSL)))) oZ) NW
abbrev pSP:=b hJ hJ
abbrev pSQ:=mz 3 12 1
abbrev pSR:=i (g Wc pSP) (F 1 (mr 3 19) (b (d (mr 3 7) pKZ) (d (my 3 12 4) (a pSQ pSQ))))
abbrev NX:=b (k (g bR (d k1 k1)) (f t4 t4)) piX
abbrev pSS:=c NX NX
abbrev pST:=c bA bA
abbrev NY:=C 73 (C 38 pR3 pSH) (A 36 (A 19 pSO (A 9 NW (E 4 oZ (c (c (l pSR pSR) NX) pSS)))) (A 18 pSO (A 10 (E 5 (c (j NU (c (j (g fE (c hJ hJ)) (q (my 8 10 9) (t (k bY fM) (f lX fM)))) (k (g bR t4) (f pST pST)))) pSS) oZ) NW)))
abbrev pSU:=C 7 NM NM
abbrev pSV:=C 7 NQ NQ
abbrev pSW:=b vL i2
abbrev pSX:=g (mz 2 6 2) aM
abbrev pSY:=d pSX pSX
abbrev pSZ:=d t3 ph3
abbrev pS0:=b (e psD (d eP uG)) pSZ
abbrev pS1:=mz 6 140 4
abbrev pS2:=mz 6 9 3
abbrev pS3:=e (c c6 c6) (b (c lM (c BI BI)) (a pS2 pS2))
abbrev pS4:=e pS3 pS3
abbrev pS5:=A 4 (D 3 (c pSW pSW) (i (e (b (b GX GX) (b pSY (b GY pSY))) (b psE pSZ)) (e pS0 pS0))) (B 4 (a pS1 pS1) (i pS4 pS4))
abbrev pS6:=D 7 pS5 pS5
abbrev pS7:=C 14 pS6 pS6
abbrev pS8:=C 28 pS7 pS7
abbrev NZ:=my 7 558 369
abbrev N0:=mz 3 69 1
abbrev pS9:=b psX pSP
abbrev N1:=mz 3 35 1
abbrev y8:=d N1 (a N1 N1)
abbrev y9:=b y8 y8
abbrev N2:=b (j (b (d N0 (a N0 N0)) (b pS9 pS9)) (b (b (q (my 3 35 33) (j aI (b DQ aR))) y8) y9)) (b (b (b (b (a (my 3 17 16) eO) (d Ds rT)) y8) y9) (b y9 y9))
abbrev N3:=C 6 N2 (h N2 N2)
abbrev N4:=mz 6 34 5
abbrev pTA:=a N4 N4
abbrev N5:=a pTA pTA
abbrev pTB:=mz 6 17 5
abbrev N6:=a pTB pTB
abbrev pTC:=i poG (p k7 k7)
abbrev N7:=B 2 N6 pTC
abbrev N8:=f Ix Ix
abbrev pTD:=my 6 6 0
abbrev zA:=b iX iX
abbrev pTE:=l iQ (p iQ iQ)
abbrev N9:=a pTE zA
abbrev jS:=mz 9 9 9
abbrev pTF:=a jS (a jS (a jS (a jS (X 0 0 0 (V jS) jS))))
abbrev pTG:=j (c (j (d N8 N8) (g pW (d iX iX))) (k (d (k aM (a pTD pTD)) (a Ge Ge)) (a mU (a mU (a mU pSI))))) (c (D 3 zA N9) (b pTF pTF))
abbrev Oa:=mz 6 35 5
abbrev zB:=a Oa Oa
abbrev zC:=a zB zB
abbrev pTH:=a Oa zB
abbrev Ob:=s (d zC zC) (D 5 zC (a (j pTC pTE) pTH))
abbrev pTI:=A 5 pTG Ob
abbrev zD:=z Iw Iw
abbrev Oc:=d dL dL
abbrev Od:=f Oc Oc
abbrev pTJ:=m GD Od
abbrev Oe:=b zD pTJ
abbrev pTK:=l (b jA bO) (p oW oW)
abbrev zE:=c aM (a A6 A6)
abbrev pTL:=a zE zE
abbrev pTM:=m eG zD
abbrev zF:=m dF pTM
abbrev pTN:=d zF zF
abbrev pTO:=b (x (a vF (my 6 8 2)) (z pTL pTL)) pTN
abbrev pTP:=m eG Od
abbrev pTQ:=f dL dL
abbrev pTR:=b Od uO
abbrev pTS:=f H7 H7
abbrev pTT:=b pTS pTS
abbrev pTU:=c (a Gj Gj) aA
abbrev pTV:=a pTU pTU
abbrev pTW:=b (b pTM iJ) pTV
abbrev pTX:=b H6 (m dM (a yD iX))
abbrev pTY:=b (W dK dK) pSJ
abbrev pTZ:=k y3 (a (b zE zE) (d pTY pTY))
abbrev Of:=mz 6 33 5
abbrev pT0:=a Of (a Of Of)
abbrev pT1:=b oV oV
abbrev pT2:=g (c (e (e d8 HY) vO) (b b9 Lp)) (b (d pT0 pT0) (b (d zA zA) (b (Z 30 0 0 (U (V (U Fm))) (d oV oV)) (d pT1 pT1))))
abbrev pT3:=b (b Oe pTV) (b pTR (b zF zF))
abbrev Og:=j pTX N9
abbrev pT4:=A 39 (C 18 (A 11 (A 6 (v (d N5 N5) (D 4 N5 (B 4 N4 (i N7 N7)))) pTG) pTI) (w (A 5 (i (i (d Oe Oe) (D 2 (a N6 N6) N7)) (D 2 zC (B 2 zB pTK))) (i (i pTO (i (d pTP pTP) (z (B 2 pTQ Iv) (z mR mR)))) (e pTO (b (x (a vF pTQ) (z zD zD)) pTN)))) (D 9 (b (b (b (b (x dL (g eG Oc)) (f nK nK)) pTR) (b (a pTT pTT) (b N8 pTJ))) (b pTW pTW)) (A 5 (i (e Ie Ie) (i pTX pnA)) (i (j pTZ (j pnE (H 3 u5 pQ0))) (a pTK pTH)))))) (C 18 (A 10 pTI (A 5 Ob Ob)) (C 12 (j pT2 pT2) (D 12 (b pT3 pT3) (A 6 (j Og Og) (j Og (j pTZ N9))))))
abbrev Oh:=b dC fO
abbrev pT5:=b (e bV Ht) a7
abbrev Oi:=b (b NV bA) nV
abbrev Oj:=mz 3 71 2
abbrev Ok:=b Hu a7
abbrev pT6:=b Oi (b nV nV)
abbrev pT7:=b ptL (b a7 b9)
abbrev Ol:=C 38 (F 19 (D 3 (my 3 558 369) (e (e Js pT7) (e ptK pT7))) oY) pSH
abbrev Om:=C 60 (C 33 (C 19 (A 4 (j (g (e (e M3 Oh) pT5) (b (b Oi Oi) (d Oj (a Oj Oj)))) (g (e (e Oh Oh) Ok) (b pT6 pT6))) (F 1 (i (e v4 pT5) (e Ok Ok)) (e (d NT pSE) (b (b (e NJ (b (b (Z 5 1 0 (U (V (U (a (ml 3 3 1 5 0 0) eH)))) (V (U Jh))) psU) bA)) y6) (b y6 y6))))) oY) (C 19 pR3 oY)) Ol
abbrev On:=C 60 Ol Ol
lemma qkT:Aug 68 493 558 16747 0 0 0:=C 8934 qhC (B 4524 (C 2208 (C 1104 (D 538 (B 280 MI MI) (A 269 pOC pOC)) Ni) (C 1104 Ni Ni)) (B 2433 qiS (B 1449 (B 492 pRU pRU) (C 723 (C 351 (B 250 NY (B 125 NY NY)) (C 183 (B 112 (A 28 (C 14 pSU pSU) (C 14 pSV pSV)) (A 56 pS8 pS8)) (B 156 (C 18 (w (a NZ (a NZ NZ)) N3) (w N3 N3)) (A 78 pT4 pT4)))) (C 360 (B 242 Om (B 121 Om Om)) (B 240 On (B 120 On On)))))))
abbrev zG:=my 6 34 21
abbrev pT8:=c (n oJ (a (q zG (F 2 sT (r sT sT))) (a zG (a zG zG)))) (b iB (a gK gK))
abbrev pT9:=j pT8 pT8
abbrev pUA:=my 2 34 13
abbrev Oo:=b (d pUA pUA) (b (b (d pLK pLK) bJ) rL)
abbrev pUB:=q (my 6 68 42) (n Oo (e (F 2 (my 2 34 21) h5) (e (b gM gM) (b oM (g cN g9)))))
abbrev Op:=my 9 68 31
abbrev pUC:=a Op Op
abbrev Oq:=my 18 68 31
abbrev pUD:=a Oq Oq
abbrev pUE:=c (c pUB (a Op pUC)) (a Oq pUD)
abbrev o0:=mz 34 66 17
abbrev pUF:=my 16 34 14
abbrev zH:=h (a pUF pUF) VU
abbrev Os:=t zH zH
abbrev Ot:=B 6 o0 Os
abbrev pUG:=my 16 34 15
abbrev Ou:=a pUG pUG
abbrev Ov:=my 8 34 15
abbrev zI:=a Ov Ov
abbrev pUH:=h Ou (h zI (b VR (k peK (f yD yD))))
abbrev pUI:=q pJB pUH
abbrev zJ:=mz 17 33 8
abbrev zK:=a zJ zJ
abbrev pUJ:=a zJ zK
abbrev pUK:=f pUI (f pUJ pUJ)
abbrev pUL:=q Ot pUK
abbrev pUM:=E 9 pUL pUL
abbrev pUN:=mz 6 8 1
abbrev zL:=b (e (a pUN pUN) (g g4 cD)) eY
abbrev pUO:=a zL (a oJ oJ)
abbrev pUP:=f hI hI
abbrev pUQ:=c (r pUO pUO) (f py2 (a pUP pUP))
abbrev pUR:=a zL oJ
abbrev pUS:=r pUR pUR
abbrev pUT:=l pUS pUS
abbrev pUU:=A 4 pUT pUT
abbrev Ow:=b Ki jF
abbrev Ox:=r Ow Ow
abbrev pUV:=F 2 Ow Ox
abbrev Oy:=my 5 68 31
abbrev pUW:=a Oy (a Oy Oy)
abbrev Oz:=my 10 68 31
abbrev OA:=a Oz (a Oz Oz)
abbrev pUX:=C 11 (i pUQ pUQ) (h pUU (c (d pUV (d pUW pUW)) (a OA OA)))
abbrev OB:=my 17 68 31
abbrev pUY:=a OB (a OB OB)
abbrev pUZ:=c pUU (a pUY pUY)
abbrev pU0:=E 16 pUX (C 8 pUZ pUZ)
abbrev pU1:=A 62 (A 33 (E 18 (C 6 (C 6 pT9 pT9) (q pUE pUE)) pUM) (E 18 pUX pUM)) (A 31 pU0 pU0)
abbrev OC:=my 10 68 35
abbrev jT:=my 5 68 35
abbrev pU2:=F 5 jT (F 5 jT (F 5 jT (F 5 jT (D 5 jT (y jT Lj)))))
abbrev zM:=my 17 68 33
abbrev pU3:=a zM zM
abbrev OD:=a pU3 pU3
abbrev pU4:=a zM OD
abbrev jU:=my 33 68 33
abbrev o1:=a jU jU
abbrev OE:=a jU (a o1 o1)
abbrev OF:=my 67 68 33
abbrev pU5:=a OF OF
abbrev pU6:=a OF (a pU5 pU5)
abbrev OG:=my 65 68 33
abbrev pU7:=a OG (a OG OG)
abbrev pU8:=a pU7 pU7
abbrev pU9:=a jU o1
abbrev OH:=a pU9 pU9
abbrev pVA:=a yF eZ
abbrev pVB:=q (t pVA pVA) (a pUH Mx)
abbrev OI:=B 18 (f (c (c (D 10 (y OC (y OC (y OC pA2))) (D 5 pU2 pU2)) (a pU4 pU4)) (a OE OE)) (a pU6 pU6)) (E 18 (a pU8 pU8) (C 18 (a OH OH) (A 9 pVB pVB)))
abbrev OJ:=my 6 34 11
abbrev pVC:=a wQ wQ
abbrev o2:=a i4 pVC
abbrev pVD:=d o2 o2
abbrev OK:=e kW kH
abbrev pVE:=my 7 17 6
abbrev pVF:=c OK (a pVE pVE)
abbrev pVG:=a oB K0
abbrev pVH:=b pVG pVG
abbrev zN:=a oB (a K1 K1)
abbrev pVI:=b zN zN
abbrev pVJ:=z zN zN
abbrev pVK:=f pVJ pVJ
abbrev pVL:=a sV sV
abbrev zO:=d sV pVL
abbrev pVM:=d zO zO
abbrev pVN:=E 5 (t (c (d (a pw1 wQ) pVC) pVD) (c (d (a (c (n EX (d Dz (b TN fO))) (a OJ (a OJ OJ))) vU) o2) pVD)) (t (c (d (a (e pVF pVF) pVH) pVI) pVK) (c (d (a (c (n Bg (d Bh M3)) (b pVM pVM)) pVH) pVI) pVK))
abbrev OL:=my 7 68 29
abbrev o3:=my 11 68 35
abbrev OM:=a o3 o3
abbrev zP:=a OM OM
abbrev ON:=a o3 (a zP zP)
abbrev pVO:=c (d (a (c pxJ (a OL (a OL OL))) (a o3 OM)) ON) (d ON ON)
abbrev pVP:=h pVO pVO
abbrev OO:=B 262 pU1 (B 131 pU1 (A 65 (A 33 OI OI) (A 32 OI (E 12 (B 10 pVN pVN) (B 6 pVP pVP)))))
abbrev OP:=D 393 OO OO
abbrev pVQ:=my 7 34 13
abbrev pVR:=my 3 34 13
abbrev pVS:=my 8 34 13
abbrev OQ:=a pVS pVS
abbrev pVT:=mz 17 30 10
abbrev OR:=f (a pVT pVT) xX
abbrev OS:=a (l (h (a pVQ pVQ) (e (G 2 qL (u qK (F 2 oG (E 1 pDZ pDZ)))) (G 1 qL (f (b Q9 bG) pLE)))) (c (l (a pVR pVR) (e y4 y4)) OQ)) OR
abbrev pVU:=y (y OS OS) (a OS (a OR OR))
abbrev OT:=l Ox Ox
abbrev e1:=my 15 68 37
abbrev OU:=a e1 e1
abbrev OV:=a OU OU
abbrev pVV:=a e1 OV
abbrev OW:=a OV OV
abbrev zQ:=a e1 OW
abbrev zR:=a e1 OU
abbrev pVW:=mz 8 11 4
abbrev pVX:=k (c (r dW dW) MY) (a pVW pVW)
abbrev pVY:=i pVX pVX
abbrev pVZ:=B 15 e1 (B 15 e1 (C 8 (B 7 (my 7 68 37) (b (A 7 D3 (b XG (k fB r3))) pDT)) (B 8 (my 8 68 37) (A 4 pVY pVY))))
abbrev o4:=g (B 15 (a zR zR) (B 15 zR (B 15 e1 pVZ))) (d zQ zQ)
abbrev jV:=my 33 34 17
abbrev pV0:=my 6 33 6
abbrev OX:=a jV jV
abbrev o5:=a OX OX
abbrev OY:=a (B 6 jV (t (h (g oN (a pV0 pV0)) (n oN (n (my 2 33 27) (n oN pIV)))) yF)) o5
abbrev pV1:=a zH OX
abbrev pV2:=B 6 OY (q pV1 pV1)
abbrev jW:=a o0 o0
abbrev jX:=b fK tO
abbrev gT:=c jX jX
abbrev OZ:=b cM tN
abbrev pV3:=b bK Bq
abbrev O0:=G 3 gT (t jX (h OZ (h pV3 (b (j qN pW) (k wI (a (my 6 12 12) (mz 6 12 6)))))))
abbrev O1:=B 6 jW Os
abbrev pV4:=B 21 (E 12 pV2 pV2) (B 12 (o (a o0 jW) (q Os O0)) (B 6 O1 O1))
abbrev O2:=E 90 (C 30 (D 15 (A 15 pVU pVU) (a (a (C 8 (v pUV OT) (v OT OT)) (c pVV pVV)) (c zQ zQ))) (B 15 o4 o4)) (E 45 pV4 pV4)
abbrev pV5:=my 6 68 26
abbrev pV6:=h (e zL zL) (c (e h5 pAL) (a pV5 pV5))
abbrev pV7:=y pV6 pV6
abbrev pV8:=E 30 (C 15 (c (D 15 (B 10 pV7 pV7) (B 15 zR pVZ)) (d OW OW)) o4) (C 15 o4 o4)
abbrev pV9:=b (g QZ (a (my 4 8 7) m1)) pzK
abbrev pWA:=b (r (my 3 16 9) (b (g dW h7) Nd)) (b lB lB)
abbrev pWB:=a Ov zI
abbrev O3:=my 18 34 15
abbrev zS:=a O3 O3
abbrev pWC:=q jV zH
abbrev O4:=E 5 (t (c (c (e pV9 pV9) (b gP gP)) (f x2 x2)) pUI) (t (c (c (p pWA pWA) pWB) (a O3 zS)) pWC)
abbrev pWD:=my 2 68 39
abbrev pWE:=e iD iD
abbrev O5:=my 8 68 29
abbrev o6:=a O5 O5
abbrev pWF:=a o3 zP
abbrev pWG:=d (a (c (F 2 pWD pWE) o6) zP) (a pWF pWF)
abbrev zT:=a vV vV
abbrev pWH:=b (d gH zT) (b pP pP)
abbrev O6:=d pWH pWH
abbrev O7:=b qC p0
abbrev zU:=my 9 68 33
abbrev pWI:=a zU zU
abbrev O8:=a zU pWI
abbrev O9:=my 18 68 33
abbrev pWJ:=a O9 O9
abbrev pWK:=c (c (q (my 6 68 44) (l O7 (p O7 O7))) O8) (a O9 pWJ)
abbrev pWL:=b qA aI
abbrev pWM:=my 3 68 31
abbrev Pa:=my 33 68 31
abbrev pWN:=a Pa Pa
abbrev jY:=b dV aF
abbrev pWO:=mz 5 66 2
abbrev pWP:=c jY (a pWO pWO)
abbrev pWQ:=mz 9 66 5
abbrev pWR:=c pWP (a pWQ pWQ)
abbrev pWS:=mz 17 66 8
abbrev zV:=a pWS pWS
abbrev pWT:=c pWR zV
abbrev Pb:=mz 34 66 16
abbrev Pc:=a Pb Pb
abbrev pWU:=f pWT Pc
abbrev pWV:=a pWU pWU
abbrev Pd:=b Fh jF
abbrev pWW:=r Pd Pd
abbrev pWX:=d jO jO
abbrev pWY:=b pWX pWX
abbrev zW:=f jO jO
abbrev pWZ:=a zW zW
abbrev pW0:=f pWZ pWZ
abbrev pW1:=b zW zW
abbrev pW2:=a pW1 pW1
abbrev pW3:=c pW2 pW2
abbrev pW4:=E 8 (B 15 (B 20 O4 (B 10 O4 O4)) (C 11 (l pWG pWG) (B 6 (c (g Lj O6) (c O6 O6)) (q pWK pWK)))) (y (a (c (c (c (c (b pWL ps5) (a pWM pWM)) pUC) pUD) pWN) (a pWV pWV)) (c (c (d (y (my 10 68 36) (h pWW (F 2 Pd pWW))) (b pWY pWY)) (b pW0 pW0)) (f pW3 pW3)))
abbrev pW5:=d Oo Oo
abbrev Pe:=c pW5 pW5
abbrev pW6:=c (c (F 6 (b (T 1 cL (d Fb bT)) (W cL n0)) (j (c pg6 Jb) peQ)) Pe) (c Pe Pe)
abbrev pW7:=mz 9 16 3
abbrev pW8:=G 3 dZ (f iL hV)
abbrev pW9:=my 3 18 9
abbrev pXA:=c (p qS qS) (k jL pM5)
abbrev o7:=b cT f3
abbrev zX:=d lL o7
abbrev Pf:=b As fO
abbrev pXB:=h (c zX zX) (c (j aO Do) (c Pf Pf))
abbrev pXC:=b zX zX
abbrev pXD:=e cT f4
abbrev pXE:=mz 4 16 2
abbrev Pg:=a pXE pXE
abbrev Ph:=c gS gS
abbrev pXF:=b tM (b a3 a3)
abbrev pXG:=f fK fK
abbrev pXH:=mz 17 32 8
abbrev pXI:=c pqQ Nc
abbrev pXJ:=my 3 68 33
abbrev pXK:=mz 17 66 9
abbrev pXL:=f (c (a pXK pXK) pWR) jW
abbrev pXM:=t (u (u (c Ph Ph) (l Ph (l gS (l yQ (i Ce (r jG jG)))))) (l (a pXF pXF) (B 2 (b pXG pXG) (i (a pXH pXH) (u pNW (p pXI pXI)))))) (a (c (c (c (c (b (b (b Ns aR) aI) gB) (a pXJ pXJ)) pWI) pWJ) o1) pXL)
abbrev pXN:=my 3 68 32
abbrev pXO:=my 9 68 32
abbrev pXP:=my 18 68 32
abbrev pXQ:=my 33 68 32
abbrev pXR:=f jW pWT
abbrev Pj:=b (e Bo (k Bn pcI)) eY
abbrev pXS:=my 15 68 28
abbrev pXT:=mz 17 30 8
abbrev pXU:=my 9 68 28
abbrev pXV:=a (c w3 (a pXU pXU)) (b LX (f a3 oT))
abbrev pXW:=B 11 (a (c (c (c (c (b pWL gB) (a pXN pXN)) (a pXO pXO)) (a pXP pXP)) (a pXQ pXQ)) pXR) (B 11 pXR (C 6 (a (c (h (e Pj Pj) w3) (a pXS pXS)) (b LM (f xX (a pXT pXT)))) (h pXV pXV)))
abbrev pXX:=A 28 (B 14 (E 22 (C 7 pW6 pW6) (E 11 (E 5 (t yF (h pIU (j (a pW7 pW7) pW8))) (v (c (e pCS (c (g Fb (a pW9 pW9)) (b cO cO))) OQ) (u pXA pXA))) (s (j pXB pXB) (h (l pXC (D 2 (b o7 o7) (e EH EH))) (h pXC (n (my 2 66 55) (e (r pXD pXD) (e Pg Bv)))))))) (B 7 pXM pXM)) (E 14 pXW pXW)
abbrev pXY:=A 156 (A 53 pW4 pW4) (B 78 pXX pXX)
abbrev Pk:=D 524 (A 325 (A 165 O2 O2) (A 160 O2 (B 80 pV8 pV8))) (B 262 pXY pXY)
abbrev pXZ:=a tA tA
abbrev zY:=u (f pXZ pXZ) (l pD3 (c (i Ce TV) Mz))
abbrev zZ:=B 2 zY zY
abbrev z0:=B 4 zZ zZ
abbrev pX0:=B 8 z0 z0
abbrev z1:=x mY (a nJ (a Iu Iu))
abbrev Pl:=g B8 v0
abbrev Pm:=mr 3 3
abbrev pX1:=B 1 Pm Pm
abbrev z2:=a bW Lt
abbrev z3:=f z2 z2
abbrev pX2:=b z3 z3
abbrev qjZ:=B 17 (A 8 z0 z0) (o (A 4 zZ zZ) (y (i zY zY) (b (f (c (F 5 (b kO kO) (b (A 5 z1 (D 5 Pl (k (F 5 bE (H 4 Pm (L 2 pX1 pX1))) mF))) (b z1 (d (my 5 10 5) (a Pl Pl))))) (b z2 z2)) (f z3 z3)) (c pX2 pX2))))
abbrev Pn:=a r1 r1
abbrev Po:=a Pn Pn
abbrev Pp:=q MU pW8
abbrev z4:=a yS (a yS yS)
abbrev pX3:=D 9 (a Po Po) (o Po (o Pn (o r1 (h (j Pp Pp) (c pEK (b z4 z4))))))
abbrev pX4:=a zV zV
abbrev pX5:=my 6 17 6
abbrev Pq:=a pX5 pX5
abbrev pX6:=c f1 (b Pq (b pCP cX))
abbrev Pr:=p pX6 pX6
abbrev pX7:=l Pr Pr
abbrev pX8:=b rL Dj
abbrev Ps:=d pX8 pX8
abbrev pX9:=my 16 34 13
abbrev pYA:=h (a pX9 pX9) (h OQ (b (G 3 dZ (h Uw k9)) VT))
abbrev pYB:=a zK zK
abbrev pYC:=a zJ pYB
abbrev pYD:=b pYC pYC
abbrev pYE:=D 15 (E 9 pX3 pX3) (B 6 (o (c pX4 pX4) (o Pc (o Pb (G 5 pX7 (t Pr (h (c Ps Ps) (h Ps (l f1 vX)))))))) (a (B 6 Pc (t pYA pYA)) (c pYD pYD)))
abbrev pYF:=E 66 (D 33 (A 16 pX0 pX0) qjZ) (E 33 pYE pYE)
abbrev pYG:=A 131 pYF pYF
abbrev pYH:=f LC LC
abbrev pYI:=my 4 16 8
abbrev pYJ:=a pYI pYI
abbrev pYK:=Y 12 0 0 sX (U (d Mg Mh))
abbrev pYL:=a YH (b pYK pYK)
abbrev pYM:=b (g (b pYH pYH) (d pYJ pYJ)) pYL
abbrev pYN:=d bK bK
abbrev pYO:=mz 5 8 1
abbrev pYP:=g iK (a (g B8 B9) (m gU (a pYO pYO)))
abbrev pYQ:=g g3 (b M7 M7)
abbrev pYR:=b (a pYQ pYQ) (g (b fP (g Be Wb)) pYL)
abbrev pYS:=c pYR pYR
abbrev pYT:=c (p pYM (b (g jG (c pYN pYN)) pEZ)) pYS
abbrev z5:=a jV o5
abbrev pYU:=k bC pe5
abbrev pYV:=k Eg pYU
abbrev pYW:=a pYV pYV
abbrev pYX:=a BU BU
abbrev pYY:=x MO (a pYX pYX)
abbrev pYZ:=mz 9 16 5
abbrev pY0:=E 1 (b pYY pYY) (a (k (g g4 c5) Ya) (a pYZ pYZ))
abbrev pY1:=my 12 34 19
abbrev pY2:=G 2 (u pYW (E 1 pY0 pY0)) (u pYS (l pYM (B 2 (a pY1 pY1) (p xU xU))))
abbrev pY3:=A 8 (t (B 1 pYT pYT) (a pWC z5)) (B 4 pY2 pY2)
abbrev pY4:=my 3 28 1
abbrev pY5:=f Br Br
abbrev pY6:=b pY5 pY5
abbrev pY7:=mz 5 70 1
abbrev pY8:=b (j aO pD) VF
abbrev pY9:=mz 4 66 1
abbrev pZA:=mz 4 18 1
abbrev Pt:=b (b pcB dS) (a pZA pZA)
abbrev pZB:=my 2 32 1
abbrev jZ:=b (b phE dA) o7
abbrev pZC:=b bL bL
abbrev pZD:=mz 4 17 1
abbrev pZE:=b (d (b (d pZB pZB) lL) jZ) (b (b (b pZC pZC) (a pZD pZD)) Pt)
abbrev pZF:=c pZE pZE
abbrev pZG:=a uL uL
abbrev pZH:=Z 12 0 0 (U (V (U dP))) (d pZG pZG)
abbrev pZI:=b pZH pZH
abbrev pZJ:=mz 9 34 6
abbrev pZK:=a pZJ pZJ
abbrev pZL:=mz 9 33 6
abbrev pZM:=a pZL pZL
abbrev pZN:=g RA (g oQ (g oQ (m ML pjL)))
abbrev pZO:=i (b (b (g (my 4 14 11) (c pZI pZI)) MV) (a pZK pZK)) (i (a pZM pZM) (b (E 1 pZN pZN) MV))
abbrev z6:=b (b xG xG) aS
abbrev pZP:=b fR fR
abbrev pZQ:=b (b yX z6) pZP
abbrev pZR:=d pZQ pZQ
abbrev pZS:=c pZR pZR
abbrev z7:=e aO b0
abbrev pZT:=e z7 z7
abbrev pZU:=b lV lV
abbrev pZV:=b lE lE
abbrev pZW:=g o7 Pf
abbrev Pu:=g (my 2 66 66) (g (mz 2 66 2) jY)
abbrev pZX:=h (b pZS pZS) (c (n (my 2 262 250) (e (i (b (b (b DZ aK) aA) mB) pZT) (b (e dV z7) pZU))) (b (b (b pZV pZW) Pu) (b (g jZ (b dV (b aO vA))) Pu)))
abbrev pZY:=C 6 (v (a (j (b (b (c (a pY4 pY4) (b pnS fY)) (b pY6 pY6)) (c dN (a pY7 pY7))) (c (n (my 2 132 129) (b pY8 jY)) (b (a pY9 pY9) (b Pt Pt)))) (b pZF pZF)) (i pZO pZO)) (q pZX pZX)
abbrev pZZ:=y gH JC
abbrev Pv:=b hL hL
abbrev pZ0:=A 5 (k (c (c (D 5 puA pZZ) (d zT zT)) nY) (f nY nY)) (f (c (c (D 5 gH pZZ) Kn) (g zT (g vV (g gH (a (c Pv Pv) prQ))))) z5)
abbrev pZ1:=my 5 34 9
abbrev pZ2:=c (h (e dG dG) q9) (a pZ1 pZ1)
abbrev z8:=b wR wR
abbrev j0:=k cM (k bK pYU)
abbrev pZ3:=a j0 j0
abbrev Pw:=a pZ3 pZ3
abbrev Px:=a j0 Pw
abbrev pZ4:=f Px Px
abbrev pZ5:=a yH yI
abbrev pZ6:=f (h (a pZ5 pZ5) (d (q I2 (a (c (g s2 (b (W (b i8 i8) bA) i9)) (a Du WJ)) I2)) (d nX nX))) (a z5 z5)
abbrev Py:=mz 10 17 5
abbrev pZ7:=b (m FJ (m aY (m Py peI))) (b Ko Ko)
abbrev Pz:=a n3 n3
abbrev PA:=a Pz Pz
abbrev pZ8:=F 2 ptZ (i aN kV)
abbrev pZ9:=B 7 (a Py Py) (v QO (F 4 (a kB kB) (D 2 pZ8 pZ8)))
abbrev p0A:=C 14 (d PA PA) (D 14 PA (B 14 Pz (A 7 pZ9 pZ9)))
abbrev PB:=d oF oF
abbrev p0B:=d kO kO
abbrev p0C:=c p0B p0B
abbrev p0D:=b (a (f (c (d (y eK (D 3 pEI prC)) pN8) PB) (c PB PB)) (f p0C p0C)) Px
abbrev z9:=a a3 a3
abbrev j1:=a z9 z9
abbrev p0E:=a j1 j1
abbrev PC:=a (a (h pc9 (h Fu (n xH po8))) a3) z9
abbrev p0F:=E 6 tI (C 6 pVL (j (f pV bZ) k9))
abbrev PD:=d (a p0F oO) (a s0 j1)
abbrev p0G:=A 21 (A 12 (z (a (a (o s0 (f (s (D 2 Jx Jx) (y (my 5 17 11) CP)) (a FL tI))) z9) j1) p0E) (O 6 (q PC PC) PD)) (A 9 (O 6 (a (B 6 a3 p0F) (a oO oO)) PD) (O 6 (a PC j1) PD))
abbrev p0H:=b (k qO Bi) R7
abbrev p0I:=c (p p0H p0H) (k (c tX (a Da hV)) (f M4 M4))
abbrev p0J:=b (L 4 p0E (B 4 j1 (B 4 a3 (B 2 p0I p0I)))) (d j0 (a Pw Pw))
abbrev p0K:=f j0 j0
abbrev p0L:=a p0K p0K
abbrev PE:=d gS gS
abbrev PF:=A 9 (D 4 p0J p0J) (y (E 4 (a p0L p0L) (v (c PE PE) (v PE (D 4 gS (a pB5 prS))))) (f (c (g (y J2 pZ2) z8) (c z8 z8)) pZ4))
abbrev p0M:=D 135 (B 75 (A 26 (A 13 pY3 pY3) (B 13 pZY pZY)) (A 41 (A 8 (B 13 pZ0 pZ0) (j (f (c (g (a pZ2 n3) z8) pJL) pZ4) pZ6)) (A 13 (A 28 (c pZ7 pZ7) (E 14 p0A p0A)) (j (s p0D p0D) pZ6)))) (A 34 (A 17 (D 42 p0G p0G) PF) (A 17 PF PF))
abbrev p0N:=mz 17 65 8
abbrev p0O:=a p0N p0N
abbrev PG:=c (b MQ m0) (k fA AI)
abbrev PH:=k (f (e PG PG) (k jL pM7)) lD
abbrev p0P:=mz 8 65 3
abbrev p0Q:=mz 8 9 3
abbrev Aa:=a p0Q p0Q
abbrev p0R:=mz 8 18 3
abbrev p0S:=b (k E3 Aa) (a p0R p0R)
abbrev p0T:=b (a p0P p0P) (b p0S p0S)
abbrev p0U:=b pM pM
abbrev p0V:=D 3 MT (S 3 (Y 3 0 0 (U (V f2)) (U uP)) q0)
abbrev p0W:=a lU lU
abbrev p0X:=a DT DT
abbrev p0Y:=a gT gT
abbrev p0Z:=my 3 7 2
abbrev PI:=b (c Dq (a p0Z p0Z)) lC
abbrev p00:=mz 17 18 7
abbrev p01:=f a3 (a p00 p00)
abbrev PJ:=c (c (B 2 Pv (e PI PI)) (a Gk Gk)) (a p01 p01)
abbrev p02:=c a1 jE
abbrev p03:=b (c PI KP) p02
abbrev p04:=mz 17 34 8
abbrev Ab:=a p04 p04
abbrev p05:=mz 9 34 4
abbrev p06:=c Ab (c pKV (a p05 p05))
abbrev p07:=k (p p03 p03) p06
abbrev p08:=A 6 (h (A 4 (a p0O p0O) (A 4 pYB (B 2 PH PH))) (h (a p0T p0T) (b (j (a p0U p0U) (b (k (g p0V (d c5 c5)) p0W) (a eI eI))) (b p0X p0X)))) (A 4 (u p0Y PJ) (B 2 p07 p07))
abbrev p09:=f gT gT
abbrev p1A:=c (b (f pN5 pJE) Aa) n9
abbrev PK:=a M6 M6
abbrev p1B:=k PK c8
abbrev p1C:=c p1B p1B
abbrev p1D:=mz 8 17 3
abbrev p1E:=mz 9 66 4
abbrev p1F:=p (i zV (i zK PH)) (b (e (f p1C p1C) (c (b (e PK pBJ) (a p1D p1D)) (b n9 n9))) (c pWP (a p1E p1E)))
abbrev p1G:=my 8 8 0
abbrev p1H:=b (a p1G p1G) c8
abbrev PL:=c p1H p1H
abbrev p1I:=c eY eY
abbrev p1J:=my 6 7 1
abbrev p1K:=f (G 1 PL (p (c Gw Gw) (c paJ (b (a p1J p1J) pNM)))) (k yJ (f gR p1I))
abbrev p1L:=i (c (e (f PL PL) (c (c BP Wq) (g lL (g lL pZW)))) (b (k jE (f aD p1I)) (b MF MF))) (E 1 p1K p1K)
abbrev p1M:=j p1L p1L
abbrev p1N:=T 1 pLB (d nP c5)
abbrev p1O:=p p1N p1N
abbrev p1P:=l p1O p1O
abbrev p1Q:=a Dy Dy
abbrev p1R:=my 33 34 15
abbrev p1S:=a p1R p1R
abbrev p1T:=d gM gM
abbrev p1U:=h (b (d p1T p1T) (a Aa Aa)) (k (g p0V QV) p0W)
abbrev p1V:=b Vb d5
abbrev p1W:=b p1V p1V
abbrev Ac:=b p1W z6
abbrev p1X:=mz 3 66 1
abbrev p1Y:=mz 5 65 2
abbrev p1Z:=mz 5 33 2
abbrev p10:=mz 5 16 2
abbrev p11:=l (b (d (my 2 65 60) Ac) (a p1X p1X)) (i (a p1Y p1Y) (i (a p1Z p1Z) (i (a p10 p10) YJ)))
abbrev p12:=b (b p1W uY) pZP
abbrev p13:=c p12 p12
abbrev p14:=s (B 2 p11 p11) (F 5 (a p13 p13) (a (n (e (e yX pfR) (b XQ uY)) (j (b gD eS) pY8)) (b (b pZV (b lE (b p7 cZ))) Pu)))
abbrev PM:=b Ax Yj
abbrev p15:=b (b (k (g PM yU) CF) (a Ab Ab)) (a A9 A9)
abbrev p16:=c p15 p15
abbrev p17:=b pLV (k e3 Gp)
abbrev p18:=l (d p17 p17) (F 2 I8 (b (m (O 2 d0 pF3) pk4) (a yO pnS)))
abbrev p19:=A 4 (E 4 p0Y (v (a jX jX) (u p18 p18))) (u PJ PJ)
abbrev p2A:=A 8 p19 p19
abbrev j2:=c e0 e0
abbrev p2B:=T 0 Hj pm0
abbrev p2C:=h (d p2B p2B) (j (m v7 (m v7 pYP)) (k (q yR (q yR (n cW pz5))) pYP))
abbrev p2D:=b (c oS n7) p02
abbrev PN:=c pKW Ab
abbrev p2E:=k (p p2D p2D) PN
abbrev p2F:=A 4 (E 6 (a j2 j2) (t p2C p2C)) (B 2 p2E p2E)
abbrev p2G:=u pYW (k (c (B 1 oS oS) yU) (a oT oT))
abbrev p2H:=a e0 e0
abbrev PO:=b gR gR
abbrev Ad:=e cL SI
abbrev p2I:=c Ad oP
abbrev p2J:=B 1 p2I p2I
abbrev p2K:=d x7 x7
abbrev p2L:=k (f p2K p2K) qY
abbrev p2M:=k (c (G 1 (c p2L p2L) (f (b PG (f MX MX)) (f (f uW uW) (a eU eU)))) e0) PN
abbrev p2N:=B 1 p2M p2M
abbrev p2O:=G 3 j2 (t e0 (h oP (h (b bK (a MS MS)) (l Ad (i jC (b B1 n2))))))
abbrev p2P:=A 6 (j (f j2 j2) (G 3 j2 (t e0 (h oP (h (b (b d9 (a (my 4 10 10) (mz 4 10 4))) (a (my 4 20 20) (mz 4 20 4))) (l Ad (i eB (b (p hB hB) cO)))))))) (j p2O p2O)
abbrev p2Q:=o p2P p2P
abbrev p2R:=A 36 (A 15 (B 10 p2F p2F) (A 4 (E 7 (B 2 p2G p2G) (C 7 (a p2H p2H) (F 4 (d (n pI1 (q pN AT)) (a PO PO)) (B 2 p2J p2J)))) (B 2 p2N p2N))) (B 18 p2Q p2Q)
abbrev p2S:=b pG e8
abbrev p2T:=c p2S p2S
abbrev p2U:=b lY aX
abbrev p2V:=d p2U p2U
abbrev p2W:=my 2 32 5
abbrev p2X:=my 16 17 6
abbrev p2Y:=a p2X p2X
abbrev p2Z:=c bF bF
abbrev p20:=E 4 (u (h (b p2T p2T) (h (b p2V p2V) (n (d p2W p2W) (b (b Ns aK) (b fG fG))))) (u p2Y (l (c p2Z p2Z) (c pt2 Pq)))) pX7
abbrev p21:=l Mw Mw
abbrev p22:=v p21 p21
abbrev p23:=my 16 68 23
abbrev p24:=my 8 68 23
abbrev p25:=mz 34 129 17
abbrev p26:=a p25 p25
abbrev p27:=a p26 p26
abbrev p28:=E 1 oC (F 1 h7 (r AA s1))
abbrev p29:=my 4 4 0
abbrev p3A:=b (a p29 p29) bH
abbrev p3B:=E 1 (b Lf Lf) (f p28 (c p3A p3A))
abbrev p3C:=G 1 Uc p28
abbrev p3D:=my 9 34 13
abbrev p3E:=l (e p3B p3B) (c (e p3C p3C) (a p3D p3D))
abbrev p3F:=q (B 8 o0 (E 4 p3E p3E)) pUK
abbrev PP:=E 11 p3F p3F
abbrev Ae:=mz 34 261 17
abbrev p3G:=a Ae (a Ae Ae)
abbrev p3H:=a Ae (a p3G p3G)
abbrev p3I:=a p3H p3H
abbrev p3J:=b eM jF
abbrev p3K:=my 8 34 17
abbrev PQ:=b (a p3K p3K) OZ
abbrev p3L:=mz 34 34 16
abbrev p3M:=a p3L p3L
abbrev PR:=f PN p3M
abbrev PS:=mz 68 131 33
abbrev p3N:=a PS PS
abbrev PT:=mz 34 132 17
abbrev p3O:=f (b pHU PK) xL
abbrev p3P:=my 17 34 15
abbrev p3Q:=a p3P p3P
abbrev Af:=c (e p3O p3O) p3Q
abbrev p3R:=u Af Af
abbrev p3S:=a PT PT
abbrev p3T:=a (B 8 PT (A 4 p3R p3R)) (a p3S p3S)
abbrev Ag:=my 19 68 33
abbrev p3U:=a Ag (a Ag Ag)
abbrev p3V:=c (g (F 4 pDA xJ) (a zU (a O8 O8))) (a Ag (a p3U p3U))
abbrev p3W:=c zO zO
abbrev p3X:=c xM xM
abbrev p3Y:=c PM PM
abbrev p3Z:=a p3Y p3Y
abbrev p30:=a De De
abbrev p31:=mz 6 11 3
abbrev p32:=b Ei (a p31 p31)
abbrev p33:=p (b p3Z p3Z) (a (c (b (b Dr qP) p30) (b p32 p32)) AO)
abbrev p34:=B 1 p33 p33
abbrev p35:=B 4 (f (c (n vW (a (q Ls Q5) (b p3W p3W))) (b iB (a p3X p3X))) (f oO pF7)) (l p34 p34)
abbrev p36:=a jU OH
abbrev Ah:=c p36 p36
abbrev p37:=f Ah Ah
abbrev qkD:=B 133 (C 142 (B 69 (B 25 (A 13 p08 p08) (B 12 (A 6 (j (A 4 p09 (G 4 gT (l (i lD (f pIM gO)) (e p1A p1A)))) p1F) (j (j p09 (G 3 gT (t jX (h OZ (h pV3 (l eM (i jC pbB))))))) p1F)) (A 6 p1M p1M))) (A 32 (a (A 18 (A 6 (E 11 (c (c (B 1 qU qU) UJ) (a zS zS)) (h (A 4 p1P p1P) (h (a zI zI) (g (D 3 EX ZG) (a p1Q p1Q))))) (E 6 (a p1S p1S) (C 6 (a Ou Ou) (t p1U p1U)))) (w p14 p14)) (b p16 p16)) (B 16 p2A p2A))) (B 71 p2R p2R)) (A 46 (a (B 87 (mz 68 261 34) (A 44 (a (E 25 (E 9 p20 p20) (w (A 8 p22 p22) (w (a p23 p23) (w (a p24 p24) (s (i vX vX) (h (e f1 f1) pB1)))))) (c p27 p27)) (E 22 PP PP))) (c p3I p3I)) (B 28 (A 16 (a (k (c (c (c (F 2 (ml 2 68 0 65 36 0) (p p3J p3J)) PQ) (c PQ PQ)) PR) (f PR PR)) (a PS (a p3N p3N))) (C 8 p3T p3T)) (b (f (C 14 (B 7 p3V p3V) (E 7 p35 p35)) (a Ah Ah)) (a p37 p37))))
abbrev p38:=a (mz 3 32 3) (my 3 32 32)
abbrev p39:=e (d p38 p38) (e (d fJ fJ) pmZ)
abbrev p4A:=c lB (a pS AX)
abbrev p4B:=f p4A p4A
abbrev p4C:=c Jn Jn
abbrev p4D:=c (g EV KJ) (a Bl kS)
abbrev PU:=j (E 1 p4D p4D) pIX
abbrev p4E:=E 10 (s (h (p p39 p39) (j (b p4B p4B) (j (f p4C p4C) Pp))) PU) (s PU PU)
abbrev p4F:=mz 17 30 9
abbrev PV:=b (f (a p4F p4F) xX) LM
abbrev p4G:=a PV PV
abbrev p4H:=my 15 68 40
abbrev p4I:=my 4 17 6
abbrev p4J:=a p4I p4I
abbrev p4K:=b (c g0 p4J) eY
abbrev p4L:=e KV pD9
abbrev PW:=c p4L pyS
abbrev p4M:=h (e p4K p4K) PW
abbrev p4N:=c n4 n4
abbrev p4O:=a p4N p4N
abbrev p4P:=y p4E (s p4G (c (y p4H (y p4H p4M)) p4O))
abbrev PX:=my 66 68 33
abbrev p4Q:=my 4 6 1
abbrev p4R:=E 1 Af (c (c (b (e Bo (E 1 (a p4Q p4Q) (m fI mY))) eY) lF) zS)
abbrev PY:=t p4R p4R
abbrev p4S:=a PX PX
abbrev p4T:=a (B 6 PX PY) (a p4S p4S)
abbrev p4U:=E 6 p4P p4T
abbrev p4V:=my 3 34 19
abbrev p4W:=a p4V p4V
abbrev p4X:=c (b HQ (d fS fS)) (d p4W p4W)
abbrev p4Y:=c p4X pWB
abbrev p4Z:=b (B 1 (my 4 17 12) (b (k dB bM) cO)) qH
abbrev p40:=p p4Z p4Z
abbrev p41:=g EV pzG
abbrev p42:=g dD bA
abbrev p43:=G 3 (c (k (f (r pP5 Nt) (f m8 m8)) (a (mz 8 9 5) jB)) gK) (t gK (G 3 (c p42 p42) CB))
abbrev p44:=my 2 68 17
abbrev p45:=my 33 68 40
abbrev Ai:=b p4 eB
abbrev p46:=p Ai Ai
abbrev p47:=l p46 p46
abbrev PZ:=mz 68 132 33
abbrev p48:=a PZ PZ
abbrev j3:=A 57 (A 31 p4U p4U) (A 12 (E 6 (B 13 (E 13 (E 7 (h p4Y p4Y) (h (l p40 p40) (c p4X (a q5 lF)))) (E 8 (l (c (c (b HQ (d eC eC)) (b w0 w0)) (b gK gK)) (c (e p41 p41) (b hI hI))) (E 4 p43 p43))) (C 11 (c (g (D 2 (d p44 p44) pwR) (a n4 n4)) p4O) (B 11 p45 (B 11 p45 (h (A 4 p47 p47) (h o6 PW)))))) p4T) (a (B 12 PZ (E 6 PY PY)) (a p48 p48)))
abbrev p49:=my 8 17 6
abbrev p5A:=a p49 p49
abbrev p5B:=e (l p5A (i pBI (f pGV r8))) (c pBK Bx)
abbrev p5C:=e h5 (b b0 aI)
abbrev p5D:=my 6 68 24
abbrev j4:=my 9 68 35
abbrev Aj:=a j4 (a j4 j4)
abbrev P0:=my 11 68 33
abbrev p5E:=a P0 P0
abbrev p5F:=a p5E p5E
abbrev p5G:=q (j p5B p5B) (g (a (c p5C (a p5D p5D)) Aj) (a P0 (a p5F p5F)))
abbrev P1:=g g3 (b d3 d3)
abbrev p5H:=b (e P1 (b (F 1 oG Nt) wK)) (b pLH (g bT pMR))
abbrev p5I:=my 6 68 25
abbrev p5J:=b tB tB
abbrev P2:=n (p p5H p5H) (a (c (e h5 pB0) (a p5I p5I)) (b p5J p5J))
abbrev P3:=D 5 P2 P2
abbrev j5:=my 5 68 37
abbrev p5K:=a j5 (a j5 j5)
abbrev p5L:=d p5K p5K
abbrev P4:=my 3 68 37
abbrev p5M:=c (n P4 pUB) OA
abbrev P5:=B 6 (c (D 5 j5 (y j5 (y j5 (b (b CP hP) U4)))) (c p5L p5L)) (q p5M p5M)
abbrev P6:=my 11 68 37
abbrev P7:=a P6 P6
abbrev p5N:=a P7 P7
abbrev p5O:=C 11 (d P2 (a p5N p5N)) P5
abbrev p5P:=E 32 (C 21 (w p5G p5G) (C 11 P3 P5)) (C 16 p5O p5O)
abbrev p5Q:=my 8 68 31
abbrev p5R:=a P6 P7
abbrev p5S:=a (c (i pC9 (F 2 (my 2 34 20) (e f4 f4))) (a p5Q p5Q)) (a p5R p5R)
abbrev Ak:=my 66 68 34
abbrev p5T:=b (e P1 (e MP (k MQ pI5))) (b P1 (g xH (d xH pZ)))
abbrev p5U:=p p5T p5T
abbrev p5V:=l p5U p5U
abbrev p5W:=c Kj Kj
abbrev p5X:=b (b aD Pq) phM
abbrev p5Y:=B 11 Ak (h (v p5V p5V) (h (c p5W p5W) (c px0 (c p5X p5X))))
abbrev P8:=b pxQ jF
abbrev p5Z:=c (l P8 (p P8 P8)) (b n3 EY)
abbrev p50:=c (h p5Z p5Z) (f p3M p06)
abbrev Al:=b z6 z6
abbrev p51:=d Al Al
abbrev p52:=c p51 p51
abbrev p53:=g (my 2 33 30) (b (b dQ qP) p30)
abbrev p54:=mz 5 18 1
abbrev p55:=b (a pHO Mf) (a p54 p54)
abbrev p56:=h (h p52 (h (b p53 p53) (n Al (e (b (e k5 k5) eC) z7)))) (h p52 (c (e (r Dk Dk) (e Pg (e g1 eP))) (b p55 p55)))
abbrev p57:=my 16 68 28
abbrev p58:=my 8 68 28
abbrev P9:=b K8 n2
abbrev p59:=e P9 P9
abbrev p6A:=c (o (my 33 68 37) (w (a p57 p57) (w (a p58 p58) (s (i p59 p59) (h pxG pAM))))) (a Pa pWN)
abbrev p6B:=my 16 68 29
abbrev Qa:=p iD iD
abbrev p6C:=e Ai Ai
abbrev p6D:=my 9 68 29
abbrev p6E:=a p6D p6D
abbrev p6F:=my 19 68 29
abbrev Am:=l (w (a p6B p6B) (w o6 (s (i Qa Qa) (h pWE p4L)))) (c (c (F 2 pWD p6C) p6E) (a p6F p6F))
abbrev p6G:=my 15 68 29
abbrev p6H:=c p4M (a p6G p6G)
abbrev p6I:=a (c PW p6E) (b MZ LX)
abbrev Qb:=C 6 (a p6H PV) (h p6I p6I)
abbrev Qc:=B 11 Am Qb
abbrev Qd:=E 22 Qc Qc
abbrev An:=a Af o5
abbrev p6J:=u An An
abbrev Qe:=E 4 p6J p6J
abbrev p6K:=E 8 (v (a p6H p4G) (i An An)) Qe
abbrev p6L:=E 8 Qe Qe
abbrev p6M:=a oA oA
abbrev p6N:=a w3 p6M
abbrev p6O:=D 3 p6N p6N
abbrev p6P:=l Kw Kw
abbrev Qf:=c (n n5 pyR) wM
abbrev o8:=h (B 8 (my 16 68 40) (v p6P p6P)) Qf
abbrev p6Q:=B 22 o8 (B 11 o8 o8)
abbrev p6R:=C 33 (C 6 p6O p6O) p6Q
abbrev p6S:=B 1 n5 (b pbF (b a1 a1))
abbrev p6T:=r p6S p6S
abbrev Qg:=a O5 o6
abbrev Qh:=my 18 68 29
abbrev Qi:=C 11 (c (c p6T Qg) (a Qh (a Qh Qh))) o8
abbrev p6U:=my 5 34 14
abbrev p6V:=c fV (a p6U p6U)
abbrev p6W:=B 1 p6V p6V
abbrev p6X:=D 2 p6W p6W
abbrev p6Y:=v p6X p6X
abbrev Ao:=my 17 68 40
abbrev p6Z:=l KG KG
abbrev Qj:=my 66 68 32
abbrev p60:=my 32 68 30
abbrev p61:=u p3Q (c (e Mi Mi) lF)
abbrev Qk:=b fK p2Y
abbrev p62:=G 3 (c Qk Qk) (t Qk (h (b cM p5A) (h (b bK p4J) (l iD Qa))))
abbrev p63:=E 10 (C 12 (C 17 (A 8 p6Y p6Y) (B 17 Ao (B 17 Ao (B 17 Ao (B 17 Ao (w (B 8 (my 8 68 40) (A 4 p6Z p6Z)) (o (my 9 68 40) (b Dp KC)))))))) (A 6 OY OY)) (B 6 (B 4 Qj (v (a p60 p60) (u p61 p61))) (B 6 (a Qj Qj) (t p62 p62)))
abbrev p64:=b (c Ad (b aD Nc)) (g dE PO)
abbrev p65:=B 1 p64 p64
abbrev p66:=B 2 p65 p65
abbrev p67:=D 4 p66 p66
abbrev p68:=mz 34 34 17
abbrev Ql:=f MJ (a p68 p68)
abbrev p69:=my 8 68 18
abbrev p7A:=g pCZ (c bV bV)
abbrev p7B:=i p7A p7A
abbrev p7C:=my 9 68 18
abbrev p7D:=C 17 (C 8 p67 p67) (B 17 Ql (B 17 Ql (a (C 8 (w (a p69 p69) (s (i Gy Gy) pwS)) (c (A 4 p7B p7B) (a p7C p7C))) Ql)))
abbrev p7E:=E 33 p7D p7D
abbrev Ap:=A 242 (B 180 (A 16 p6K p6L) (A 90 (E 45 p6R p6R) (E 51 (B 26 Qi (B 13 Qi Qi)) (C 18 p6Q (w (D 9 p6M (o oA (o eV KX))) (g (o oA KX) (d w5 w5))))))) (B 132 (A 55 p63 p63) (A 66 p7E p7E))
abbrev p7F:=B 11 pXL Qb
abbrev p7G:=E 11 p7F p7F
abbrev p7H:=A 22 p6K p7G
abbrev Aq:=A 38 p7H (A 22 p6L p7G)
abbrev p7I:=B 154 Aq (B 77 Aq Aq)
abbrev p7J:=B 231 p7I p7I
abbrev p7K:=D 462 (B 742 j3 (B 455 (A 145 (A 71 p5P p5P) (A 77 (E 33 (C 15 (C 10 P3 P3) (C 11 (D 2 p5S p5S) P5)) (B 22 (B 11 (a Ak Ak) p5Y) PP)) (B 44 (B 21 (E 6 p50 p50) (E 9 (B 12 (my 66 68 35) (E 6 p56 p56)) p6A)) Qd))) Ap)) p7J
abbrev p7L:=B 119 j3 j3
abbrev p7M:=B 357 p7L (B 238 j3 p7L)
abbrev p7N:=b (b Ac Ac) (b Ac Al)
abbrev p7O:=my 6 261 21
abbrev Qm:=b (e yX (e b3 b4)) jZ
abbrev p7P:=F 6 p7N (F 6 (my 2 261 240) (j (F 2 Qm (r Qm Qm)) (c (i (e dV BP) pZT) (b (b dV (b aO eO)) pZU))))
abbrev p7Q:=mz 4 32 2
abbrev p7R:=e jZ (b EZ uY)
abbrev p7S:=i (b (e (a p7Q p7Q) (e Pg Dt)) (d jZ jZ)) (r p7R p7R)
abbrev Qn:=C 6 (h p7S p7S) p7P
abbrev Qo:=C 24 (C 12 (C 6 (g p7N (a p7O p7O)) p7P) Qn) (C 12 Qn Qn)
abbrev p7T:=B 6 p5Y (B 6 Ak (t O0 O0))
abbrev p7U:=o (E 6 Ot Ot) p6A
abbrev Qp:=D 462 (B 784 j3 (B 455 (A 164 (B 81 (B 42 Qo Qo) (B 39 Qo p7H)) (A 88 (B 42 (E 17 p7T p7T) (E 21 p7U p7U)) (B 44 Qd Qd))) Ap)) p7J
abbrev p7V:=mz 17 262 9
abbrev p7W:=mz 5 262 2
abbrev p7X:=mz 9 262 5
abbrev p7Y:=mz 34 262 17
abbrev p7Z:=c (c (a p7V p7V) (c (c (b (b (b dV dV) jY) (b jY jY)) (a p7W p7W)) (a p7X p7X))) (a p7Y p7Y)
abbrev p70:=my 6 17 11
abbrev Qq:=b (a p70 p70) aD
abbrev p71:=a hY hY
abbrev p72:=z p71 p71
abbrev p73:=b (T 0 p72 p72) fQ
abbrev p74:=c p73 p73
abbrev p75:=a Pj Qq
abbrev p76:=l (n Qq (a pzC (b p74 p74))) (r p75 p75)
abbrev p77:=s p76 p76
abbrev p78:=a (b (j pzF (f pV KI)) (c fS fS)) Qq
abbrev p79:=B 22 Am (B 11 Am Am)
abbrev p8A:=c p6T wM
abbrev p8B:=C 11 (l p8A p8A) o8
abbrev p8C:=my 16 68 24
abbrev p8D:=my 8 68 24
abbrev p8E:=e OK OK
abbrev p8F:=a (o o1 (o jU (w (a p8C p8C) (w (a p8D p8D) (s (i p8E p8E) (h (e e9 e9) p5C)))))) OE
abbrev p8G:=w p8F p8F
abbrev p8H:=B 245 Aq (A 114 (B 131 p7Z (B 131 p7Z (A 63 (E 33 (C 15 (A 10 p77 p77) (C 6 (c (D 3 (j p78 p78) (q n6 pxU)) (a Qg Qg)) (q Qf Qf))) p79) (E 33 (B 15 p8B p8B) p79)))) (A 36 (E 33 (B 25 p4E p4P) (B 22 Qb Qc)) (E 18 p8G p8G)))
abbrev Qr:=k (a (c cI (m bY fH)) (a K5 pBF)) (z z1 z1)
abbrev Qs:=b (b (g pM3 (d z4 z4)) Qr) (b Qr Qr)
abbrev Qt:=r Qs Qs
abbrev Qu:=s Qt (F 4 Qs (l Qt Qt))
abbrev p8I:=my 22 68 34
abbrev Qv:=a p8I p8I
abbrev p8J:=my 11 34 14
abbrev p8K:=c P9 tQ
abbrev p8L:=l (a p8J p8J) (e p8K p8K)
abbrev Qw:=my 6 68 31
abbrev Qx:=my 12 68 31
abbrev p8M:=c o2 o2
abbrev p8N:=a p8M p8M
abbrev p8O:=d (q (B 4 (a Qv Qv) (B 4 Qv (i p8L p8L))) (a (c (c (n P4 (D 3 P4 (b qW aF))) (a Qw (a Qw Qw))) (a Qx (a Qx Qx))) (b KA KA))) (b p8N p8N)
abbrev p8P:=B 7 Qu p8O
abbrev p8Q:=c wU wU
abbrev p8R:=c p8Q p8Q
abbrev p8S:=a (c p6C o6) (b (b (a p8R p8R) Ky) pyX)
abbrev Qy:=h (D 2 p8S p8S) py0
abbrev Qz:=B 7 Qy p8O
abbrev QA:=D 14 p8P Qz
abbrev p8T:=E 14 Qz Qz
abbrev p8U:=O 56 (L 28 QA QA) (D 28 p8T p8T)
abbrev p8V:=a jV (a o5 o5)
abbrev QB:=f p8V p8V
abbrev p8W:=a (B 6 (a jW jW) O1) QB
abbrev QC:=a zM (a OD OD)
abbrev p8X:=F 28 p8P (D 21 Qy (B 14 Qy (B 7 Qu Qu)))
abbrev p8Y:=A 84 (E 21 QA (o (E 6 p8W p8W) (a (c (c (F 9 (a Aj Aj) (D 9 Aj (o j4 (o j4 (o j4 xK))))) QC) (c QC QC)) (f QB QB)))) (E 42 p8X p8X)
abbrev p8Z:=E 10094 (E 3932 (C 1834 (C 1179 OP Pk) (C 1048 OP (B 524 (A 262 pYG pYG) (C 262 p0M p0M)))) (C 2358 (C 788 OP (D 395 OO qkD)) (C 1179 Pk Pk))) (E 4893 (C 2688 (C 1190 p7K (D 595 p7M p7M)) (C 1365 p7K Qp)) (C 2730 (C 490 (D 1029 (B 322 p8H p8H) (B 910 j3 (B 455 Ap Ap))) (A 266 (A 112 p8U p8U) (D 133 p8Y p8Y))) (C 1365 Qp Qp)))
lemma qkU:Aug 68 1049 1114 35650 0 0 0:=E 17825 p8Z p8Z

end Window68.Trees

namespace Window68

theorem span_67_554 : CriticalTensor.Spans 67 554 618 18544 := CriticalAugmented.zero_iff_spans.mp Trees.qkQ
theorem span_67_801 : CriticalTensor.Spans 67 801 865 26818 := CriticalAugmented.zero_iff_spans.mp Trees.qkR
theorem span_68_492 : CriticalTensor.Spans 68 492 557 16713 := CriticalAugmented.zero_iff_spans.mp Trees.qkS
theorem span_68_493 : CriticalTensor.Spans 68 493 558 16747 := CriticalAugmented.zero_iff_spans.mp Trees.qkT
theorem span_68_1049 : CriticalTensor.Spans 68 1049 1114 35650 := CriticalAugmented.zero_iff_spans.mp Trees.qkU

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (67,554,618,18544),
  (67,801,865,26818),
  (68,492,557,16713),
  (68,493,558,16747),
  (68,1049,1114,35650)]

theorem count : cases.length = 5 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_67_554,
      span_67_801,
      span_68_492,
      span_68_493,
      span_68_1049,by simp⟩
  exact all _ mem

end Window68

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3.H1 := by
  intro d x y e j hd order area kind a b c r fit
  refine CriticalTensor.Gap.shift_span (e:=e) (by omega : 3≤d) order area ?_ j fit
  rcases kind with ⟨rfl,odd,_,_,_,region⟩|finite
  · exact cyclic_full_span ⟨odd,region⟩ area
  rcases finite with ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩
  · exact Window68.span_67_554
  · exact Window68.span_67_801
  · exact Window68.span_68_492
  · exact Window68.span_68_493
  · exact Window68.span_68_1049
