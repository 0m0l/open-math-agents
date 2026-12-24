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

/- # Halving the middle dimension at even cyclic widths

When p lies strictly between x/2 and x, the full middle width
is too large. Use B=X/2+2 and the identity 2(B−2)+2=X+2.
The first sixteen columns retain the mask. A baseline cost of
five or six matches the parity of B, leaving pairs of columns
for the remainder of the construction.
-/

namespace CriticalTensor.GapTransfers

/-- The three-strip family uses even p. -/
def CyclicHalfEven : Prop :=
  ∀ p X q T : ℕ, 6 ≤ p → p%2=0 → X%2=0 → 8*p ≤ X+2 → X+7 ≤ 10*p →
    2*T+2*p+(if (X/2+2)%2=1 then 5 else 6)+2*q=X/2+2 →
    (q=0 ∨ 8*q+32 ≤ X/2+2) → 3*((X-16)/2) ≤ 16*T+1 →
    CyclicHead (X/2+2) X p T 2 1 16

/-- The five-strip family uses odd p. -/
def CyclicFiveHalfEven : Prop :=
  ∀ p X q T : ℕ, 5 ≤ p → p%2=1 → X%2=0 → 12*p ≤ X+4 → X+8 ≤ 14*p →
    2*T+2*p+(if (X/2+2)%2=1 then 5 else 6)+2*q=X/2+2 →
    (q=0 ∨ 8*q+32 ≤ X/2+2) → 3*((X-16)/2) ≤ 16*T+1 →
    CyclicHead (X/2+2) X p T 2 1 16

namespace CyclicHalf

/-- Bounds on the common quotient (4p²−5p+2)/x. -/
private theorem fraction {p x N z : ℕ} (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (raw : x*N+5*p=x*z+4*p*p+2) :
    z+2*p ≤ N+1 ∧ N+5 ≤ z+4*p := by
  constructor
  · by_contra! h
    have low := Nat.mul_le_mul_left x (show N+2 ≤ z+2*p by omega)
    have small := Nat.mul_le_mul_right (2*p-2) (show x+1≤2*p by omega)
    have e : 2*p-2+2=2*p := by omega
    nlinarith only [raw,low,small,congrArg ((x+1)*·) e,congrArg ((2*p)*·) e,hp]
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    have large := Nat.mul_le_mul_right (4*p-5) (show p+1≤x by omega)
    have e : 4*p-5+5=4*p := by omega
    nlinarith only [raw,large,congrArg ((p+1)*·) e,congrArg (x*·) e,hp]

/-- For even X, bounds on the width and a parity test for p. -/
theorem three_bounds {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=0) : 8*p ≤ X+2 ∧ X+7 ≤ 10*p ∧ p%2=0 := by
  obtain ⟨_,_,_,balance,identity,_⟩ :=
    cyclic_bounds (by omega : 3 ≤ x) (by omega : x ≤ d) area
  rw [← hpX,← hxX] at balance identity
  have tails := fraction hp near narrow identity
  have key := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2,Nat.add_mod,Nat.mul_mod x,odd,Nat.one_mul] at key
  omega

/-- Two further external strips reverse the parity of the rate. -/
theorem five_bounds {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=0) : 12*p ≤ X+4 ∧ X+8 ≤ 14*p ∧ p%2=1 := by
  obtain ⟨_,_,_,balance,identity,_⟩ :=
    cyclic_five_bounds (by omega : 3 ≤ x) (by omega : 2*x ≤ d) area
  rw [← hpX,← hxX] at balance identity
  have tails := fraction hp near narrow identity
  have key := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2,Nat.add_mod (x*X+d),Nat.add_mod (x*X),Nat.mul_mod x,odd,Nat.one_mul] at key
  omega

/-- Choose a compatible number of special strips. The two inequalities
on B give the initial budget and enough room to distribute these strips. -/
private theorem select {p X d x : ℕ}
    (hp : 5 ≤ p) (near : p<x) (hd : 2*p+1 ≤ d) (parity : X%2=0)
    (wide : 4*p+1 ≤ X/2+2) (upper : 3*(X/2+2)+12 ≤ 8*d)
    (space : X/2+2 ≤ 2*d+x) :
    let B := X/2+2
    let t := if B%2=1 then 5 else 6
    let q := (B-2*d-t)/2
    let T := (B-2*p-t-2*q)/2
    2*T+2*p+t+2*q=B ∧ (q=0 ∨ 8*q+32 ≤ B) ∧ 3*((X-16)/2) ≤ 16*T+1 ∧
      T+(d-p-T)=d-p ∧ B+2*(d-p-T)+(x-t-2*q)=2*d+x ∧
      4 ≤ B-2*T-2*p-1 ∧ 3*p+T ≤ B := by
  intro B t q T
  have base : 5 ≤ t ∧ t ≤ 6 ∧ B%2=t%2 := by
    dsimp only [t]
    split <;> omega
  have fee : 2*q+t ≤ x ∧ (q=0 ∨ 2*q+t+2*d=B) := by dsimp only [q]; omega
  have price : 2*T+2*p+t+2*q=B := by dsimp only [T]; omega
  have kept : T ≤ d-p := by dsimp only [q] at price; omega
  exact ⟨price,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem capacity {B X T p : ℕ}
    (hp : 5 ≤ p) (small : B ≤ X+3) (large : 3*p+T ≤ B) :
    p*X-2+p*(B-2)+3 ≤ (B-T-p)*(X+2) := by
  have left := Nat.mul_le_mul_left p (show B-2 ≤ X+1 by omega)
  have right := Nat.mul_le_mul_right (X+2) (show 2*p ≤ B-T-p by omega)
  rw [Nat.mul_add p X 1,Nat.mul_one] at left
  rw [Nat.mul_add (2*p) X 2,Nat.mul_assoc 2 p X] at right
  omega

end CyclicHalf

/-- Apply the sixteen-column head in the three-strip range. -/
theorem cyclic_half_even_core {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=0) (head : CyclicHalfEven) : CyclicCore d x y := by
  obtain ⟨lo,hi,pe⟩ := CyclicHalf.three_bounds odd hp near narrow area hpX hxX parity
  obtain ⟨price,limit,budget,front,middle,ht,large⟩ :=
    CyclicHalf.select (d:=d) hp near (by omega) parity (by omega) (by omega) (by omega)
  have start := head p X _ _ (by omega) pe parity lo hi price limit budget
  exact cyclic_core_of_head (by omega) (by omega) area hpX hxX middle
    (front.trans (by omega)) (by decide : 2 ≤ 16) (by omega : X=16+2*((X-16)/2))
    ht (by omega : 4 ≤ 2*p-2) (by omega) (by omega) (by omega) budget
    (CyclicHalf.capacity hp (by omega) large) start

/-- Apply the same construction after five external strips. -/
theorem cyclic_five_half_even_core {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=0) (head : CyclicFiveHalfEven) : CyclicFive d x y := by
  obtain ⟨lo,hi,pe⟩ := CyclicHalf.five_bounds odd hp near narrow area hpX hxX parity
  obtain ⟨price,limit,budget,front,middle,ht,large⟩ :=
    CyclicHalf.select (d:=d) hp near (by omega) parity (by omega) (by omega) (by omega)
  have start := head p X _ _ hp pe parity lo hi price limit budget
  exact cyclic_core_of_five_head (by omega) (by omega) area hpX hxX middle
    (front.trans (by omega)) (by decide : 2 ≤ 16) (by omega : X=16+2*((X-16)/2))
    ht (by omega : 4 ≤ 2*p-2) (by omega) (by omega) (by omega) budget
    (CyclicHalf.capacity hp (by omega) large) start

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsHalf29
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
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g
abbrev a:=@A 0
abbrev b:=@I 0
abbrev c:=@B 0
abbrev d:=@J 0
abbrev e:=@C 0
abbrev f:=@K 0
abbrev g:=@D 0
abbrev h:=@E 0
abbrev i:=@G 0
abbrev j:=@F 0
abbrev k:=@H 0
abbrev l:=@L 0
abbrev m:=@O 0
abbrev n:=@D 3
abbrev o:=@A 3
abbrev p:=@S 0
abbrev q:=@J 2
abbrev r:=@B 1
abbrev s:=@C 3
abbrev t:=@B 3
abbrev u:=@C 1
abbrev v:=@G 3
abbrev w:=@J 8
abbrev x:=@E 2
abbrev y:=@F 2
abbrev z:=@J 4
abbrev T:=@B 2
abbrev W:=@A 5

lemma I3:M 2 11 1 0 0 0 10 1 0 0 0:=R rfl
lemma iA:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma I4:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma I5:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev aA:=mz 2 2 1
abbrev oW:=f I4 (b I5 (N aA))
abbrev oX:=d iA oW
lemma I6:M 2 8 1 0 0 0 8 1 0 3 1:=R rfl
abbrev aN:=my 2 8 4
abbrev iB:=c aN aN
lemma I7:M 1 3 3 0 3 0 0 1 0 11 0:=P rfl
abbrev aG:=mz 3 3 2
lemma I8:M 1 10 2 0 0 0 0 1 0 14 0:=P rfl
abbrev iC:=my 2 10 10
abbrev bA:=my 2 10 5
abbrev oY:=my 2 13 7
lemma I9:M 2 24 1 0 12 0 22 1 0 0 4:=R rfl
lemma Ja:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma Jb:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
abbrev bH:=f Ja Jb
lemma Jc:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma Jd:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
abbrev dO:=d Jc Jd
lemma Je:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma Jf:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
abbrev oZ:=b dO (f Je Jf)
abbrev o0:=my 2 7 1
abbrev b5:=my 3 4 3
abbrev fB:=mr 3 4
abbrev a1:=my 2 4 3
abbrev aO:=mz 2 4 1
abbrev bI:=my 2 4 2
abbrev aR:=c aO bI
abbrev o1:=c a1 aR
abbrev fC:=c fB o1
abbrev aB:=mz 2 3 1
lemma aH:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aJ:=l aB aH
abbrev fD:=a aG aG
abbrev o2:=l o1 (m aJ fD)
abbrev fE:=mz 4 4 1
abbrev fF:=a fE fE
abbrev o3:=a b5 b5
abbrev iD:=m o3 o3
abbrev o4:=l o2 (Z 12 0 0 (U (V (U fF))) (V (U iD)))
abbrev aL:=mr 2 3
abbrev a2:=h aH aH
abbrev iE:=i aL a2
abbrev dP:=mz 5 5 4
abbrev aF:=mz 2 5 1
abbrev aC:=mz 2 2 2
abbrev aK:=X 0 0 0 aC (V aC)
abbrev a3:=i aK aH
abbrev bU:=g aF a3
abbrev bV:=g aF bU
abbrev cP:=l aF bV
abbrev o5:=X 5 0 0 dP (V cP)
abbrev o6:=i iE o5
abbrev o7:=r o6 o6
lemma Jg:M 2 2 1 0 0 0 2 1 9 0 0:=R rfl
lemma Jh:M 2 2 1 0 0 0 2 1 9 0 1:=R rfl
abbrev cQ:=f Jg Jh
lemma Ji:M 2 1 2 0 0 2 0 1 11 0 0:=Q rfl
lemma Jj:M 2 1 2 0 0 2 0 1 11 1 0:=Q rfl
abbrev iF:=d Ji Jj
lemma Jk:M 2 2 1 0 0 0 2 1 13 0 0:=R rfl
lemma Jl:M 2 2 1 0 0 0 2 1 13 0 1:=R rfl
abbrev iG:=f Jk Jl
lemma Jm:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma Jn:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
abbrev o8:=f Jm Jn
lemma Jo:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma Jp:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
lemma Jq:M 3 1 2 0 0 3 0 1 19 0 0:=Q rfl
lemma Jr:M 3 1 2 0 0 3 0 1 19 1 0:=Q rfl
abbrev o9:=b o8 (b (f Jo Jp) (d Jq Jr))
abbrev iH:=c aL aB
abbrev bJ:=e a2 a2
abbrev pA:=i aB bJ
abbrev iI:=mr 2 13
abbrev aD:=my 2 6 3
abbrev dQ:=c aD aD
abbrev iJ:=c bI bI
abbrev aI:=e aH iJ
abbrev cR:=e dQ aI
abbrev pB:=g iI cR
abbrev pC:=r pB pB
abbrev pD:=mz 12 13 7
abbrev iK:=my 2 5 3
abbrev bB:=mr 2 2
abbrev fG:=c bB aA
abbrev aW:=c aB aB
abbrev cS:=p fG aW
abbrev cT:=D 1 iK cS
abbrev pE:=mz 3 8 1
abbrev iL:=a pE pE
abbrev pF:=e (r cT cT) (c iL iL)
abbrev pG:=A 4 (my 6 13 6) (T pF pF)
lemma Ju:M 1 6 11 0 22 0 2 1 0 0 5:=P rfl
abbrev cU:=my 3 11 7
abbrev iM:=m aJ aJ
abbrev bW:=my 3 4 2
abbrev fH:=r aL aL
abbrev b6:=D 2 aL fH
abbrev fI:=O 3 aJ b6
abbrev iN:=L 3 a2 fI
abbrev pH:=v a2 iN
abbrev pI:=v bW pH
abbrev aS:=c aF aF
abbrev bX:=mr 2 6
abbrev bY:=mz 2 6 1
abbrev pJ:=c bX bY
abbrev pK:=Z 1 0 1 aS (U pJ)
abbrev pL:=A 2 (my 4 11 8) (F 1 pK pK)
abbrev aX:=i aB aJ
abbrev cV:=i aB aX
abbrev fJ:=i aB cV
abbrev iO:=X 12 0 0 (V fE) fF
abbrev pM:=mz 2 4 2
abbrev a4:=j a3 a3
abbrev pN:=i pM a4
abbrev aP:=my 3 6 3
abbrev dR:=my 2 6 4
abbrev cW:=Z 2 0 0 (U (V (U aA))) (V (U aA))
abbrev fK:=Z 1 0 0 (U (V cW)) aR
abbrev pO:=l pN (c pN (g aP (c aP (c dR fK))))
abbrev pP:=i (g (i aL fJ) (i iM iO)) (m pO pO)
abbrev iP:=mz 3 5 2
abbrev iQ:=mr 3 3
abbrev pQ:=A 1 iQ iQ
abbrev iR:=G 4 iQ (O 2 pQ pQ)
abbrev pR:=L 5 iP (D 5 bU iR)
abbrev fL:=my 3 5 4
abbrev bK:=mz 4 4 3
abbrev fM:=Z 2 0 0 aK (U aK)
abbrev bZ:=j fM fM
abbrev pS:=a bK bZ
abbrev pT:=D 1 fL (i fB pS)
abbrev pU:=my 2 3 0
abbrev aY:=e aH (c pU pU)
abbrev aM:=c bY aD
abbrev bC:=c aM aY
abbrev pV:=l aY bC
abbrev dS:=mz 3 3 3
abbrev aZ:=a dS (X 0 0 0 (V dS) dS)
abbrev fN:=h aZ aZ
abbrev pW:=a pV (c fN fN)
abbrev dT:=Z 3 0 0 (V (U aJ)) (U (V (U aJ)))
abbrev iS:=mz 3 7 1
abbrev iT:=c iS (a iS iS)
abbrev pX:=e dT iT
abbrev pY:=c pX pX
abbrev pZ:=h pY pY
abbrev p0:=r bX bX
abbrev aT:=mz 2 9 1
abbrev bD:=e iJ a3
abbrev bL:=g aT bD
abbrev cX:=g aT (g aT bL)
abbrev iU:=my 2 11 7
abbrev dU:=mr 2 5
abbrev iV:=r dU dU
abbrev a5:=c bY bY
abbrev p1:=a (my 4 8 8) (mz 4 8 4)
abbrev p2:=g aN p1
abbrev p3:=j (D 2 iU (p iV a5)) (i aN (h p2 p2))
abbrev p4:=A 4 (j (Z 0 0 2 aS (U p0)) (i aT (h cX cX))) (A 2 p3 p3)
abbrev p5:=O 6 p4 p4
lemma Jy:M 3 2 1 0 0 0 3 1 22 0 0:=R rfl
lemma Jz:M 3 2 1 0 0 0 3 1 22 0 1:=R rfl
lemma JA:M 2 2 1 0 0 0 2 1 25 0 0:=R rfl
lemma JB:M 2 2 1 0 0 0 2 1 25 0 1:=R rfl
lemma JC:M 2 1 2 0 0 2 0 1 27 0 0:=Q rfl
lemma JD:M 2 1 2 0 0 2 0 1 27 1 0:=Q rfl
lemma JE:M 2 2 1 0 0 0 2 1 29 0 0:=R rfl
lemma JF:M 2 2 1 0 0 0 2 1 29 0 1:=R rfl
lemma JG:M 2 1 2 0 0 2 0 1 31 0 0:=Q rfl
lemma JH:M 2 1 2 0 0 2 0 1 31 1 0:=Q rfl
lemma JI:M 2 2 1 0 0 0 2 1 33 0 0:=R rfl
lemma JJ:M 2 2 1 0 0 0 2 1 33 0 1:=R rfl
lemma JK:M 2 1 2 0 0 2 0 1 35 0 0:=Q rfl
lemma JL:M 2 1 2 0 0 2 0 1 35 1 0:=Q rfl
lemma JM:M 2 2 1 0 0 0 2 1 37 0 0:=R rfl
lemma JN:M 2 2 1 0 0 0 2 1 37 0 1:=R rfl
lemma JO:M 2 2 1 0 0 0 2 1 39 0 0:=R rfl
lemma JP:M 2 2 1 0 0 0 2 1 39 0 1:=R rfl
lemma JQ:M 2 2 1 0 0 0 2 1 41 0 0:=R rfl
lemma JR:M 2 2 1 0 0 0 2 1 41 0 1:=R rfl
lemma JS:M 3 1 2 0 0 3 0 1 43 0 0:=Q rfl
lemma JT:M 3 1 2 0 0 3 0 1 43 1 0:=Q rfl
abbrev b7:=v aB b6
abbrev fO:=v aB b7
abbrev b8:=v aB fO
abbrev dV:=n bY b8
abbrev fP:=mz 4 6 2
abbrev iW:=a fP fP
abbrev p6:=e dV iW
abbrev fQ:=c aT aT
abbrev p7:=p aW fQ
abbrev iX:=c p7 p7
abbrev p8:=e p6 iX
abbrev iY:=e dQ aY
abbrev p9:=my 2 12 0
abbrev fR:=e bC bC
abbrev qA:=i aB a2
abbrev iZ:=h qA qA
abbrev qB:=my 6 8 2
abbrev qC:=mz 4 9 1
abbrev qD:=k aX (a qC qC)
abbrev qE:=my 6 24 13
abbrev b9:=my 2 12 6
abbrev i0:=c b9 b9
abbrev qF:=my 2 9 0
abbrev qG:=c qF qF
abbrev i1:=e aH qG
abbrev qH:=D 1 dR (i aL cV)
abbrev b0:=Z 2 0 0 (U (V (U aA))) aK
abbrev a0:=i bB b0
abbrev cY:=g a1 aX
abbrev bM:=e cY cY
abbrev qI:=n (e i0 i1) (u (u qH qH) (e (j a0 (Z 1 0 0 (U (V cW)) (V cW))) bM))
abbrev cA:=a (mz 3 6 3) (my 3 6 6)
abbrev qJ:=my 2 4 1
abbrev cB:=m aR (c qJ qJ)
abbrev dW:=g pM a2
abbrev qK:=my 4 6 2
abbrev fS:=my 2 6 6
abbrev cC:=h a3 a4
abbrev qL:=g fS cC
abbrev i2:=a (l fK (a qK qK)) qL
abbrev i3:=e (h (c (g bX cA) (i cB (c dW dW))) i2) (h i2 i2)
abbrev aQ:=k aH bJ
abbrev qM:=mz 9 10 9
abbrev qN:=my 10 12 6
abbrev qO:=e (h aQ (a qM qM)) (a qN qN)
abbrev dX:=mz 5 5 5
abbrev qP:=X 0 0 0 (V dX) dX
abbrev i4:=D 4 dU (y iV iV)
abbrev qQ:=H 5 a3 i4
abbrev i5:=my 5 12 12
abbrev qR:=my 5 24 11
abbrev i6:=a (j (e (C 5 qP qQ) (a (mz 5 12 5) i5)) (a qR qR)) qO
abbrev i7:=my 14 24 13
abbrev cD:=j aI aI
abbrev dY:=L 3 bW fI
abbrev i8:=v bW dY
abbrev qS:=r cS cS
abbrev qT:=L 4 i8 (T qS qS)
abbrev aE:=mz 2 7 1
abbrev i9:=g aE cD
abbrev dZ:=my 3 5 3
abbrev qU:=F 1 cS cS
abbrev qV:=D 2 iK qU
abbrev fT:=my 7 14 7
abbrev bN:=my 5 6 3
abbrev fU:=mr 2 7
abbrev qW:=g fU aI
abbrev qX:=r qW qW
abbrev jA:=my 7 14 9
abbrev cZ:=mz 3 7 2
abbrev bO:=g aE aI
abbrev qY:=o b5 b7
abbrev qZ:=E 3 qY qY
abbrev jB:=G 6 fB qZ
abbrev bP:=j aI cD
abbrev fV:=l aE bP
abbrev q0:=A 7 jA (A 7 jA (A 7 jA (k (D 7 cZ (D 7 bO jB)) (X 21 0 0 (V (mz 7 7 4)) fV))))
abbrev J1:=A 45 (E 3 (o qE (o qE qI)) (y i3 (F 1 i3 i3))) (L 35 (A 10 qO (W i6 i6)) (A 35 i7 (A 35 i7 (A 35 i7 (E 14 (B 7 (C 7 (X 7 0 7 (V (mz 7 7 5)) (L 7 cD qT)) (L 7 i9 (O 4 (n dZ iN) (A 2 qV qV)))) (B 7 fT (A 7 fT (A 7 fT (A 7 fT (H 4 (l b8 (a bN cC)) (x qX qX))))))) (B 7 q0 q0))))))
lemma Qx:M 46 24 16 122 7 0 433 1 0 0 0:=I 60 (K 42 (I 14 (I 6 (f (d (f I3 (d oX (f I6 (N (V iB))))) (f (d (b I7 (N aG)) (f (b I8 (N (V iC))) (N (V (U bA))))) (N (V (U oY))))) I9) (z (d (K 2 (d (b bH oZ) (N (U (V (c o0 o0))))) (N (U (V (U (G 2 b5 (O 1 fC fC))))))) (N (V (U (m o4 o4))))) (N (V (U (x o7 o7)))))) (w (f (z (q (f (b (b cQ iF) (b iG o9)) (N (U (V (U (my 2 13 9)))))) (N (U (V (e (E 1 iH iH) pA))))) (N (U (V (U (y pC pC)))))) (N (U (V (U (a pD pD)))))) (N (U (V (U (F 4 pG pG))))))) (I 24 (J 9 (I 2 (z (I 3 Ju (N (n cU (n cU (H 3 iM pI))))) (N (T pL pL))) (N (V (O 1 pP pP)))) (N (V (c (g (S 2 (W (E 1 cT cT) pR) (O 1 pT pT)) (h pW pW)) (a pZ pZ))))) (N (V (C 12 p5 p5))))) (K 51 (J 3 (J 3 (J 3 (b (b (f Jy Jz) (b (f JA JB) (b (d JC JD) (b (f JE JF) (d JG JH))))) (b (b (f JI JJ) (d JK JL)) (b (f JM JN) (b (f JO JP) (b (f JQ JR) (d JS JT)))))) (N (U (V (U p8))))) (N (U (V (U (n (e iY (c p9 p9)) p8)))))) (N (U (V (U (F 3 (e fR (a (mz 4 12 1) (my 4 12 3))) (e (h (h b8 iZ) (a qB qB)) (j qD qD)))))))) (N (U (V (U J1)))))
lemma q1:M 1 8 4 0 8 1 0 1 0 2 0:=P rfl
abbrev q2:=c aX aX
abbrev jC:=my 3 4 1
abbrev bQ:=a jC jC
abbrev jD:=h bQ bZ
abbrev q3:=c jD jD
abbrev d0:=h aX aX
abbrev jE:=e d0 d0
abbrev q4:=a jE jE
abbrev q5:=e aJ aJ
abbrev q6:=e q5 (a (mz 3 17 3) (my 3 17 17))
abbrev q7:=j q6 q6
abbrev q8:=j q7 q7
abbrev q9:=a q8 q8
abbrev fW:=mz 8 23 5
abbrev cE:=mz 2 23 1
abbrev cF:=e a3 dQ
abbrev fX:=e cF i0
abbrev rA:=a fW (a fW (g cE (g cE (j fX (j fX fX)))))
abbrev rB:=a fW (a fW rA)
lemma Qy:M 46 8 16 0 56 122 145 1 0 2 0:=b (f (b (b (b q1 (N (V (h q2 q2)))) (N (V (U (h q3 q3))))) (N (U (V (U (c q4 q4)))))) (N (U (V (a q9 q9))))) (N (U (V (g rA (c rB rB)))))
lemma jF:M 1 8 2 0 0 0 0 1 0 2 0:=P rfl
abbrev jG:=b jF (N (V (my 2 8 8)))
abbrev jH:=mz 2 8 1
abbrev d1:=c jH aN
abbrev rC:=my 4 8 7
abbrev rD:=mz 8 8 2
abbrev jI:=a rD rD
abbrev b1:=h aJ aJ
abbrev c0:=g aD b1
abbrev d2:=h c0 c0
abbrev rE:=h d2 d2
abbrev rF:=my 3 8 5
abbrev aU:=k aH a2
abbrev jJ:=i aB aU
abbrev rG:=i aB jJ
abbrev rH:=c rF rG
abbrev jK:=mz 8 17 3
abbrev rI:=k (j rH rH) (a jK (a jK jK))
abbrev rJ:=a rI rI
abbrev rK:=g cE fX
abbrev rL:=g cE (g cE (g cE rK))
abbrev rM:=j rK (g cE (j rL rL))
abbrev rN:=a rM rM
lemma Qz:M 46 8 16 0 40 122 191 1 0 2 0:=b (f (b (b (b (f jG (N (V d1))) (N (V rC))) (N (V (U (X 48 0 0 jI (V jI)))))) (N (U (V (U (a rE rE)))))) (N (U (V (c rJ rJ))))) (N (U (V (a rN rN))))
lemma J5:M 3 2 1 0 0 0 3 1 4 0 0:=R rfl
lemma J6:M 3 2 1 0 0 0 3 1 4 0 1:=R rfl
abbrev rO:=b bH (f J5 J6)
lemma J7:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma J8:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev jL:=f J7 J8
lemma J9:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma Ka:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
abbrev rP:=f J9 Ka
lemma Kb:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma Kc:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
abbrev rQ:=d Kb Kc
lemma Kd:M 3 2 1 0 0 0 3 1 15 0 0:=R rfl
lemma Ke:M 3 2 1 0 0 0 3 1 15 0 1:=R rfl
abbrev rR:=b rQ (f Kd Ke)
abbrev rS:=b jL (b cQ (b rP rR))
abbrev rT:=b (f rO (N (U (V aS)))) (f rS (N (U (V (p aK fQ)))))
abbrev fY:=mz 4 6 1
abbrev jM:=a fY fY
abbrev rU:=i aR jM
abbrev rV:=c rU rU
abbrev jN:=mz 3 11 1
abbrev rW:=e (a fL cV) (c jN (a jN jN))
abbrev rX:=j rW rW
abbrev rY:=j rX rX
abbrev rZ:=i fB o2
abbrev d3:=mz 3 10 2
abbrev r0:=j (a d3 d3) aQ
abbrev r1:=e (r rZ rZ) (a r0 r0)
abbrev r2:=T r1 r1
abbrev fZ:=c aO aO
abbrev c1:=Z 2 0 0 (U (V (U aA))) fZ
abbrev r3:=i bB c1
abbrev r4:=my 4 12 4
abbrev r5:=j (p r3 a5) (a r4 r4)
abbrev r6:=mz 3 10 1
abbrev f0:=a r6 r6
abbrev r7:=c f0 f0
abbrev r8:=c r7 r7
abbrev jO:=h (A 1 r5 r5) (h r8 r8)
abbrev r9:=A 2 jO jO
lemma QA:M 16 24 16 16 113 0 215 1 2 0 0:=w (w (f (d rT (N (U (V (e rV rV))))) (N (U (V (a rY rY))))) (N (U (F 4 r2 r2)))) (N (U (O 4 r9 r9)))
lemma Kf:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma Kg:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev f1:=d Kf Kg
lemma Kh:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma Ki:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
abbrev c2:=f Kh Ki
lemma Kj:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma Kk:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev d4:=d Kj Kk
abbrev sA:=b c2 d4
lemma Kl:M 3 1 2 0 0 3 0 1 8 0 0:=Q rfl
lemma Km:M 3 1 2 0 0 3 0 1 8 1 0:=Q rfl
abbrev jP:=d Kl Km
abbrev sB:=b iF rR
abbrev sC:=b (b f1 sA) (b jP sB)
abbrev sD:=p iH aS
abbrev cG:=c jH jH
abbrev jQ:=p sD cG
abbrev a6:=mr 2 4
abbrev bE:=c a6 bI
abbrev sE:=p bE aR
abbrev sF:=p sE d1
abbrev sG:=r sF sF
abbrev jR:=y sG sG
abbrev sH:=i a0 fF
abbrev sI:=e aU aU
abbrev bR:=k aH sI
abbrev sJ:=mz 8 14 5
abbrev sK:=j (g (mz 2 14 2) bR) (a sJ sJ)
abbrev d5:=c aY aY
abbrev sL:=h d5 d5
abbrev d6:=h b7 (a bW bW)
abbrev sM:=n aY d6
abbrev jS:=i aJ fN
abbrev sN:=c jS jS
abbrev sO:=t (my 6 16 6) (a (s sL (L 3 aM sM)) (e sN sN))
abbrev f2:=l aL aH
abbrev jT:=O 1 f2 f2
abbrev f3:=G 2 f2 jT
abbrev c3:=n aP f3
abbrev jU:=a b5 aX
abbrev jV:=h jU jU
abbrev sP:=mz 6 6 3
abbrev sQ:=a sP sP
abbrev sR:=X 18 0 0 sQ (V sQ)
abbrev sS:=k (c c3 jV) sR
abbrev sT:=s sS sS
abbrev sU:=D 12 qI (B 6 sT sT)
lemma QB:M 16 24 16 48 81 0 139 1 2 0 0:=K 35 (J 6 (K 2 (z (J 1 sC (N (U (V (U jQ))))) (N (U (V (U jR))))) (N (U (V (U (i (u sH sH) (a sK sK))))))) (N (U (V (U (t sO sO)))))) (N (V (U (D 30 i6 (B 15 sU sU)))))
abbrev sV:=l aN (a (mz 7 8 7) (my 7 8 8))
abbrev jW:=e sV sV
abbrev sW:=j jW jW
abbrev f4:=a sW sW
lemma QC:M 16 8 16 0 56 16 64 1 2 2 0:=(N (U (a f4 f4)))
abbrev sX:=my 2 4 4
abbrev f5:=g sX a2
abbrev sY:=m cB f5
abbrev sZ:=e sY sY
abbrev s0:=j sZ sZ
abbrev s1:=a s0 s0
abbrev s2:=e s1 s1
lemma QD:M 16 8 16 0 40 16 80 1 2 2 0:=(N (U (j s2 s2)))
abbrev cH:=m b0 b0
abbrev f6:=l bI cH
abbrev s3:=c (e f6 f6) bM
abbrev f7:=j s3 s3
abbrev s4:=e f7 f7
abbrev s5:=a s4 s4
abbrev s6:=j s5 s5
lemma QE:M 16 8 16 0 56 48 48 1 2 2 0:=(N (U (V s6)))
abbrev s7:=p aK aS
abbrev jX:=j s7 s7
abbrev s8:=l aN (h jX jX)
abbrev s9:=e s8 s8
abbrev tA:=j s9 s9
abbrev tB:=a tA tA
abbrev jY:=a tB tB
lemma QF:M 16 8 16 0 40 48 64 1 2 2 0:=(N (U jY))
lemma tC:M 1 25 3 0 23 0 0 1 0 0 0:=P rfl
lemma Kr:M 3 1 2 0 0 3 0 1 1 0 0:=Q rfl
lemma Ks:M 3 1 2 0 0 3 0 1 1 1 0:=Q rfl
abbrev f8:=mz 2 3 2
abbrev tD:=X 3 0 0 aG (V aJ)
abbrev jZ:=e tD tD
abbrev f9:=my 3 13 8
abbrev tE:=t f9 (e fO bJ)
lemma Kt:M 1 4 2 0 2 0 2 1 4 0 0:=P rfl
lemma Ku:M 3 1 2 0 0 3 0 1 5 0 0:=Q rfl
lemma Kv:M 3 1 2 0 0 3 0 1 5 1 0:=Q rfl
lemma Kw:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma Kx:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
abbrev c4:=d Kw Kx
lemma Ky:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma Kz:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
abbrev gA:=f Ky Kz
lemma KA:M 3 1 2 0 0 3 0 1 12 0 0:=Q rfl
lemma KB:M 3 1 2 0 0 3 0 1 12 1 0:=Q rfl
abbrev gB:=e b0 b0
abbrev gC:=i bB gB
abbrev b2:=Z 1 0 1 (V (U aA)) (U fG)
abbrev c5:=my 3 9 6
abbrev c6:=mz 3 9 2
abbrev tF:=k b2 (a c5 c6)
abbrev j0:=my 5 13 3
abbrev gD:=my 3 6 4
abbrev j1:=mz 3 6 2
abbrev j2:=a j1 j1
abbrev tG:=Y 3 0 0 (U (V aG)) (U fD)
abbrev tH:=C 2 (c gD j2) (S 2 tG jT)
lemma tI:M 1 3 3 0 4 1 0 1 15 0 0:=P rfl
lemma tJ:M 1 3 3 0 4 1 0 1 16 0 0:=P rfl
lemma KD:M 1 3 3 0 4 1 0 1 17 0 0:=P rfl
lemma KE:M 1 3 3 0 4 1 0 1 18 0 0:=P rfl
lemma KF:M 1 3 3 0 4 0 1 1 19 0 0:=P rfl
lemma tK:M 1 3 3 0 4 1 0 1 20 0 0:=P rfl
lemma KG:M 1 3 3 0 4 0 1 1 21 0 0:=P rfl
lemma tL:M 1 3 3 0 4 1 0 1 22 0 0:=P rfl
lemma tM:M 1 3 3 0 4 1 0 1 23 0 0:=P rfl
lemma KH:M 1 3 3 0 4 0 1 1 24 0 0:=P rfl
lemma KI:M 1 3 3 0 4 1 0 1 25 0 0:=P rfl
lemma tN:M 1 3 3 0 4 1 0 1 26 0 0:=P rfl
lemma tO:M 1 3 3 0 4 0 1 1 27 0 0:=P rfl
lemma KJ:M 1 3 3 0 4 1 0 1 28 0 0:=P rfl
lemma KK:M 1 3 3 0 4 0 1 1 29 0 0:=P rfl
lemma KL:M 1 3 3 0 4 1 0 1 30 0 0:=P rfl
lemma KM:M 1 3 3 0 4 0 1 1 31 0 0:=P rfl
abbrev gE:=i aB rG
abbrev tP:=c c6 gE
abbrev gF:=a fY d5
abbrev gG:=mz 6 9 3
abbrev gH:=j bD bD
abbrev cI:=j bD gH
abbrev b3:=i aL aJ
abbrev j3:=D 1 a1 b3
abbrev d7:=L 1 a1 j3
abbrev j4:=mz 5 7 1
abbrev j5:=a j4 (a j4 j4)
abbrev tQ:=mz 4 14 2
abbrev tR:=a tQ tQ
abbrev tS:=A 2 (my 4 17 9) (k (E 1 b2 b2) tR)
abbrev tT:=J 6 (d (J 5 (b (b tI (b tJ (b KD (b KE (b KF (b tK KG)))))) (b (b tL (b tM KH)) (b KI (b tN (b tO (b KJ (b KK (b KL KM)))))))) (N (U (V (p (C 5 (c aG aJ) iR) tP))))) (N (U (V (U (e (h gF gF) (a gG cI))))))) (N (U (V (U (F 4 (e (A 2 (my 5 8 4) (E 1 d7 d7)) (i cV j5)) (y tS tS))))))
lemma KP:M 1 4 2 0 4 0 0 1 0 0 3:=P rfl
lemma KQ:M 1 3 3 0 3 0 0 1 0 0 5:=P rfl
abbrev b4:=my 2 3 2
lemma KR:M 1 4 8 0 16 0 0 1 0 0 8:=P rfl
abbrev gI:=my 4 8 4
abbrev tU:=f (f (b KP (N (V aO))) (d (b KQ (N (V aG))) (N (U b4)))) (b KR (N gI))
abbrev tV:=my 2 6 0
abbrev j6:=c tV tV
abbrev tW:=E 3 b1 b8
abbrev gJ:=i aB q5
abbrev tX:=j gJ gJ
abbrev c7:=p aW aW
abbrev a7:=Y 3 0 0 c7 (U aM)
abbrev j7:=g aM a7
abbrev gK:=my 2 7 5
abbrev j8:=u b2 b2
abbrev gL:=G 2 aA j8
abbrev tY:=T gK gL
abbrev tZ:=i aE (i aE (i aE (i aE (i aE fV))))
abbrev j9:=mz 2 12 1
abbrev t0:=c j9 j9
abbrev gM:=Z 0 0 2 a5 (U (r fU fU))
abbrev t1:=Z 0 0 2 t0 (U gM)
abbrev kA:=y t1 t1
abbrev t2:=a c6 c6
abbrev t3:=g gE (c c6 t2)
abbrev t4:=c t3 t3
abbrev c8:=mz 3 9 1
abbrev gN:=a c8 c8
abbrev t5:=c gN gN
abbrev cJ:=my 3 7 4
abbrev kB:=H 3 aH b6
abbrev cK:=H 3 aH kB
abbrev t6:=t cJ cK
abbrev kC:=my 5 7 4
abbrev t7:=a kC (a kC kC)
abbrev kD:=O 1 bE bE
abbrev c9:=G 2 bE kD
abbrev dA:=mz 6 7 3
abbrev t8:=a dA dA
abbrev t9:=a t8 t8
abbrev gO:=g aT cX
abbrev uA:=X 9 0 0 (mz 9 9 8) (V (l aT (g aT (g aT gO))))
abbrev uB:=i (i c9 t9) (X 9 0 0 uA (V uA))
abbrev uC:=c aU aU
abbrev gP:=g aP uC
abbrev gQ:=g fY (c d5 d5)
abbrev bS:=my 3 5 2
abbrev uD:=o fL fO
abbrev uE:=L 3 bS (n bS uD)
abbrev uF:=my 9 13 5
abbrev uG:=a uF uF
abbrev uH:=a uG uG
abbrev uI:=my 6 12 3
abbrev gR:=j cR cR
abbrev gS:=j cR gR
abbrev uJ:=v aB kB
abbrev kE:=v aB uJ
abbrev uK:=v aB kE
abbrev uL:=F 7 (e (a uI uI) gS) (F 4 (e (s a2 uK) (a (mz 3 13 3) (my 3 13 13))) kA)
abbrev uM:=A 7 uL uL
abbrev uN:=A 14 uM uM
lemma QG:M 32 25 16 108 36 0 240 1 0 0 0:=K 86 (I 11 (I 8 (I 3 tC (J 3 (d (d (f (d Kr Ks) (N (U (V (U f8))))) (N (V iM))) (N (V jZ))) (N (V tE)))) (z (f (q (d (I 1 (I 1 Kt (J 1 (d (d Ku Kv) (N (U (V aB)))) (N (U (V aL))))) (J 1 (b c4 (b gA (d KA KB))) (N (U (V (U gC)))))) (N (U (V iU)))) (N (U (V (U (D 2 iU (F 1 tF tF))))))) (N (V (U (my 11 12 8))))) (N (V (U (F 4 (a j0 (a j0 j0)) (T tH tH))))))) tT) (I 56 (I 12 (I 11 (z (J 3 (d tU (N (U (e j6 aI)))) (N (e tW tX))) (N (j (C 4 j7 (y tY tY)) (i aE tZ)))) (N (V (n (B 4 kA (A 4 (my 4 25 21) kA)) (s (h t4 t4) (E 3 (a (my 6 9 3) (c t5 t5)) (l (n cJ (n cJ t6)) (c t7 t7)))))))) (N (V (E 6 (t uB uB) (m (D 6 (i dZ (e gP gP)) (G 6 gQ (O 6 gQ (O 3 uE uE)))) (a uH uH)))))) (N (V (U (B 28 uN uN)))))
lemma kF:M 1 8 16 0 56 7 0 1 0 2 0:=P rfl
abbrev uO:=mz 2 8 2
abbrev gT:=h cD cD
abbrev uP:=g uO gT
abbrev kG:=k bQ bV
abbrev gU:=h kG kG
abbrev uQ:=a gU gU
abbrev uR:=b (b kF (N (a (my 8 16 9) (e uP uP)))) (N (h uQ uQ))
abbrev uS:=a f7 f7
lemma QH:M 32 8 16 0 56 108 89 1 0 2 0:=b (b uR (N (U (h uS uS)))) (N (U (V s6)))
lemma d8:M 1 8 16 0 40 9 0 1 0 2 0:=P rfl
abbrev kH:=mz 8 13 5
abbrev uT:=b d8 (N (k jS (a kH (a kH kH))))
abbrev bF:=g aE bO
abbrev kI:=g (my 2 8 6) (h bF bF)
abbrev kJ:=e kI kI
abbrev gV:=a kJ kJ
abbrev uU:=b uT (N gV)
lemma QI:M 32 8 16 0 40 108 121 1 0 2 0:=b (b uU (N (U (c gV gV)))) (N (U jY))
abbrev uV:=b bH sA
lemma KZ:M 3 2 1 0 0 0 3 1 8 0 0:=R rfl
lemma K0:M 3 2 1 0 0 0 3 1 8 0 1:=R rfl
abbrev uW:=f KZ K0
lemma K1:M 3 1 2 0 0 3 0 1 15 0 0:=Q rfl
lemma K2:M 3 1 2 0 0 3 0 1 15 1 0:=Q rfl
abbrev uX:=b rP (b iG (d K1 K2))
abbrev uY:=b uW uX
abbrev gW:=b uV uY
abbrev uZ:=my 2 5 0
abbrev u0:=c uZ uZ
abbrev a8:=e a3 u0
abbrev kK:=Z 0 0 1 (V cW) (U bE)
abbrev u1:=F 1 kK kK
abbrev d9:=n aM d6
abbrev u2:=H 3 u1 d9
abbrev u3:=D 5 a8 u2
abbrev u4:=e a7 a7
abbrev u5:=mz 8 14 3
abbrev u6:=j (g (my 2 14 14) bR) (a u5 u5)
abbrev eA:=h cV cV
abbrev kL:=mz 6 11 3
abbrev kM:=a (my 4 6 6) (mz 4 6 4)
abbrev u7:=l aD iZ
abbrev u8:=e aZ aZ
abbrev u9:=l u7 (a (g aU uC) (j u8 u8))
abbrev vA:=m gQ gQ
abbrev vB:=m vA vA
abbrev eB:=c aE aE
abbrev vC:=my 6 13 4
abbrev vD:=mz 4 8 1
abbrev eC:=a vD vD
abbrev vE:=j gH gH
abbrev vF:=a (j (p pJ eB) (a vC vC)) (k eC vE)
abbrev vG:=r vF vF
abbrev vH:=x vG vG
lemma QJ:M 16 25 16 16 128 0 215 1 2 0 0:=w (K 3 (f (J 5 gW (N (U (V (U (G 5 a8 (G 5 a8 (G 5 a8 (D 5 a8 u3))))))))) (N (U (V (U (i u4 (a u6 u6))))))) (N (U (V (U (c (n (k eA (a kL kL)) (i (T (k bE kM) (c (k kD fF) (e f5 f5))) (h u9 u9))) (h vB vB))))))) (N (U (B 4 vH vH)))
lemma K6:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma K7:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev kN:=f K6 K7
lemma K8:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma K9:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
abbrev gX:=f K8 K9
lemma La:M 2 2 1 0 0 0 2 1 14 0 0:=R rfl
lemma Lb:M 2 2 1 0 0 0 2 1 14 0 1:=R rfl
abbrev eD:=f La Lb
lemma Lc:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma Ld:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
abbrev vI:=d Lc Ld
abbrev vJ:=b kN (b gA (b gX (b eD vI)))
abbrev vK:=b uV vJ
abbrev kO:=p aK a5
abbrev vL:=e dW dW
abbrev vM:=k cH (a (my 4 13 13) (mz 4 13 4))
abbrev vN:=l bX iZ
abbrev eE:=mz 6 10 3
abbrev kP:=a eE eE
abbrev vO:=a kP kP
abbrev vP:=j gR gR
abbrev dB:=mz 3 3 1
abbrev dC:=a dB dB
abbrev vQ:=e (k b2 dC) (g aN cG)
abbrev vR:=my 10 13 5
abbrev vS:=i sX a4
abbrev vT:=k (i a6 (j c1 c1)) (h vS vS)
abbrev vU:=A 1 vT vT
abbrev kQ:=mz 4 5 3
abbrev vV:=a kQ bV
abbrev vW:=g a6 iJ
abbrev kR:=O 1 vW vW
abbrev vX:=C 4 vV (C 2 kR kR)
abbrev vY:=B 4 vX vX
abbrev vZ:=p aZ aZ
abbrev gY:=j vZ vZ
abbrev v0:=s (h gY gY) (n f9 (n f9 (n f9 tE)))
abbrev v1:=o v0 v0
abbrev v2:=B 6 v1 v1
lemma QK:M 16 25 16 48 96 0 137 1 2 0 0:=K 44 (q (q (d (f (d vK (N (U (V (e kO kO))))) (N (U (V (U (e vL vL)))))) (N (U (V vM)))) (N (U (V (U (e (A 1 vN vN) vO)))))) (N (U (V (U (A 2 (h vP vP) (h (F 1 vQ vQ) (a vR vR)))))))) (N (V (U (B 24 (C 16 (y vU vU) (F 8 vY vY)) (B 12 v2 v2)))))
lemma Lg:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma Lh:M 1 2 4 0 4 0 0 1 0 3 0:=P rfl
lemma Li:M 1 2 4 0 4 0 0 1 0 5 0:=P rfl
abbrev kS:=b Li (N aO)
lemma Lj:M 1 6 3 0 6 0 0 1 0 7 0:=P rfl
lemma Lk:M 1 2 4 0 4 0 0 1 0 13 0:=P rfl
lemma Ll:M 1 3 3 0 3 0 0 1 0 15 0:=P rfl
lemma Lm:M 1 2 2 0 0 0 0 1 0 18 0:=P rfl
lemma Ln:M 1 6 3 0 6 0 0 1 0 20 0:=P rfl
abbrev gZ:=my 2 8 5
lemma Lo:M 1 2 2 0 0 0 0 1 0 0 4:=P rfl
abbrev v3:=d (b Lo (N (V aC))) (N (U (V aA)))
abbrev v4:=d v3 (N (U aA))
abbrev eF:=p aW a5
lemma Lp:M 1 5 10 0 20 0 1 1 0 0 6:=P rfl
abbrev dD:=mr 3 5
abbrev g0:=a dD bS
abbrev eG:=p aK aW
abbrev kT:=j eG eG
abbrev v5:=h g0 kT
abbrev v6:=k (L 2 a1 kD) cX
lemma Ls:M 1 4 2 0 2 0 2 1 11 0 0:=P rfl
lemma Lt:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma Lu:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
lemma Lv:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma Lw:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
abbrev v7:=d Lv Lw
abbrev v8:=b v7 vI
abbrev v9:=my 6 7 3
abbrev wA:=e kK aM
abbrev wB:=F 1 wA wA
abbrev wC:=y wB wB
abbrev dE:=my 4 6 3
abbrev wD:=o fP c9
abbrev wE:=t dE wD
abbrev g1:=o dE c9
abbrev kU:=a (mz 5 6 5) (my 5 6 6)
abbrev g2:=i aC aH
abbrev eH:=m bE g2
abbrev wF:=e eH cY
abbrev wG:=my 4 7 4
abbrev wH:=c (u wF wF) (e (a wG wG) gH)
abbrev kV:=mz 6 6 4
abbrev wI:=L 3 aP (n aP c3)
abbrev wJ:=c jV jV
abbrev wK:=Z 9 3 0 (U (V (U (X 9 0 3 (V kV) wI)))) (V (U wJ))
abbrev wL:=S 3 wK wK
abbrev wM:=p aM aM
abbrev eI:=j fJ fJ
abbrev kW:=F 3 wM (Z 1 3 0 sM (V eI))
abbrev wN:=A 6 kW (o kW kW)
abbrev kX:=a cZ cZ
abbrev wO:=m cH cH
abbrev kY:=Z 8 0 0 (V (U wO)) (U (V (U wO)))
abbrev wP:=c (v aP (g t6 (c cZ kX))) (h kY kY)
abbrev wQ:=O 3 wP wP
abbrev wR:=v aP wI
abbrev wS:=A 6 (my 6 14 9) (s wR wR)
abbrev wT:=Z 0 0 2 aS (U gL)
abbrev wU:=G 5 aF i4
abbrev eJ:=a bN bN
abbrev dF:=my 6 10 5
abbrev wV:=a eE dF
abbrev wW:=e b1 b1
abbrev wX:=g b9 (j wW wW)
lemma QL:M 18 26 16 94 49 0 65 1 0 0 0:=I 86 (K 6 (K 2 (d (d (d (f Lg oX) (b Lh (N aO))) (d kS (f (b Lj (N (V gD))) (N (V (U dR)))))) (d (d (b Lk (N aO)) (f (b Ll (N aG)) (N (V (U b4))))) (f (d (f (b Lm (N aC)) (N (U (V (U aA))))) (b Ln (N (V gD)))) (N (V (U gZ)))))) (q (d v4 (N (V eF))) (N (V (Z 0 0 2 a5 (U gL)))))) (z (q (d (b Lp (N (my 5 10 6))) (N (U (my 2 10 7)))) (N (E 1 v5 v5))) (N (V (y v6 v6))))) (K 63 (J 13 (K 8 (d (J 1 (I 1 (d (b f1 (b dO d4)) (N (U (V (U a5))))) (I 1 (d jP (N (U (V (U aW))))) (I 1 Ls (J 1 (d (b (d Lt Lu) v8) (N (U (V bY)))) (N (U (V bX))))))) (N (U (V (U (e sE d1)))))) (N (U (V (U (e (a v9 v9) cI)))))) (N (U (V (U (E 4 wC wC)))))) (N (U (V (U (F 4 (s (E 3 wE wE) (l g1 (a kU kU))) (T wH wH))))))) (N (V (U (L 33 (B 18 (F 6 wL wL) (E 9 wN wN)) (O 21 (O 6 wQ wQ) (A 9 (F 6 wS wS) (a (E 5 (y wT wT) (h (h wU eJ) wV)) (h wX wX)))))))))
lemma LA:M 1 2 4 0 4 0 0 1 0 2 0:=P rfl
lemma LB:M 1 6 6 0 12 2 0 1 0 4 0:=P rfl
abbrev wY:=j c7 a7
abbrev wZ:=c j2 j2
abbrev w0:=c wZ wZ
abbrev kZ:=p aS aS
abbrev k0:=mz 2 10 1
abbrev g3:=c k0 bA
abbrev k1:=Y 5 0 0 kZ (U g3)
abbrev g4:=c iP bU
abbrev k2:=e g4 g4
abbrev w1:=j k2 k2
abbrev w2:=c eF eF
abbrev w3:=j w2 w2
abbrev w4:=a w3 w3
abbrev dG:=mz 8 9 5
abbrev w5:=g aT cI
abbrev k3:=g aT w5
lemma QM:M 18 8 16 0 56 94 33 1 0 2 0:=f (b (b (d (f (b LA (N aO)) (N (V cW))) (b LB (N kV))) (N (V (U (i qL (c wY w0)))))) (N (U (V (U (g (j kZ k1) (c w1 w1))))))) (N (U (V (c (g (my 2 18 12) (k bP (a (mz 7 12 7) (my 7 12 12)))) (p (c w4 w4) (c dG (a dG (a dG (a dG (a dG (a dG k3)))))))))))
lemma w6:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
abbrev w7:=b w6 (N aC)
lemma LG:M 1 2 2 0 0 0 0 1 0 4 0:=P rfl
abbrev w8:=b LG (N aC)
lemma w9:M 1 4 4 0 4 1 0 1 0 6 0:=P rfl
abbrev xA:=f (d (f (f w7 (N (U (V (U aA))))) (N (V (U aA)))) (d (f (f w8 (N (U (V (U aA))))) (N (V (U aA)))) (b w9 (N bK)))) (N (V (Z 1 0 0 (U (V cW)) aM)))
abbrev k4:=l aM bC
abbrev k5:=c aP aU
abbrev xB:=h k5 k5
abbrev k6:=Z 21 0 0 (U (V (U k4))) (a xB gY)
abbrev xC:=mz 6 10 4
abbrev g5:=my 7 10 5
abbrev g6:=k aI gT
abbrev k7:=k aH (a (mz 3 5 3) (my 3 5 5))
abbrev k8:=j k7 k7
abbrev k9:=i aD k8
abbrev lA:=mz 3 4 3
abbrev lB:=my 3 4 4
abbrev lC:=a lA lB
abbrev dH:=l bI lC
abbrev xD:=e dH dH
abbrev xE:=g gZ xD
abbrev xF:=a xE xE
abbrev xG:=i dA (i dA (l dA (c bP (a bP bP))))
lemma QN:M 18 8 16 0 40 94 51 1 0 2 0:=f (b (b xA (N (V (U k6)))) (N (U (V (U (g xC (a g5 (a g5 (a g5 (a g5 g6)))))))))) (N (U (V (i (l k9 (a (mz 8 8 5) (c xF xF))) (a (mz 10 12 8) (g (my 7 12 6) (m xG xG)))))))
lemma LM:M 3 2 1 0 0 0 3 1 2 0 0:=R rfl
lemma LN:M 3 2 1 0 0 0 3 1 2 0 1:=R rfl
abbrev xH:=f LM LN
lemma xI:M 1 3 3 0 4 0 1 1 5 0 0:=P rfl
lemma LO:M 1 3 3 0 4 0 1 1 6 0 0:=P rfl
lemma xJ:M 1 3 3 0 4 0 1 1 7 0 0:=P rfl
lemma LP:M 1 3 3 0 4 0 1 1 8 0 0:=P rfl
lemma LQ:M 1 3 3 0 4 0 1 1 9 0 0:=P rfl
lemma xK:M 1 3 3 0 4 0 1 1 10 0 0:=P rfl
lemma xL:M 1 3 3 0 4 0 1 1 11 0 0:=P rfl
lemma xM:M 1 3 3 0 4 0 1 1 12 0 0:=P rfl
lemma xN:M 1 3 3 0 4 0 1 1 13 0 0:=P rfl
lemma LR:M 1 3 3 0 4 0 1 1 14 0 0:=P rfl
lemma LS:M 1 3 3 0 4 0 1 1 15 0 0:=P rfl
lemma LU:M 1 3 3 0 4 0 1 1 17 0 0:=P rfl
abbrev xO:=b tJ LU
abbrev xP:=b LS xO
abbrev eK:=my 3 9 3
abbrev eL:=c eK (a eK eK)
abbrev xQ:=g c5 (c eL eL)
abbrev xR:=my 4 12 6
abbrev xS:=g (mr 2 12) (a xR xR)
abbrev lD:=my 5 12 7
abbrev xT:=a lD (a lD lD)
abbrev xU:=c xT xT
abbrev lE:=i a1 bV
abbrev xV:=p aW fZ
abbrev lF:=c xV xV
abbrev lG:=l aN (h lF lF)
abbrev xW:=mz 14 14 5
abbrev xX:=a xW xW
abbrev xY:=a xX xX
abbrev LW:=J 1 (K 2 (d (b (d (f xH (N (U (V (U aB))))) (N (U (V dS)))) (b xI (b LO (b xJ (b LP (b LQ (b xK (b xL (b xM (b xN (b LR xP))))))))))) (N (U (V (U (i bL (h xQ xQ))))))) (N (U (V (U (i (A 1 xS xS) (h xU xU))))))) (N (U (V (U (i (h (h (L 1 (Z 2 0 0 (U (V (U aA))) aW) eH) lE) lG) (a xY xY))))))
abbrev xZ:=h cB cB
abbrev x0:=c xZ xZ
abbrev lH:=mz 3 4 2
abbrev x1:=a lH lH
abbrev x2:=u (e (c d7 a4) x0) (e (O 1 dH (c b3 x1)) x0)
abbrev x3:=my 4 13 11
abbrev g7:=mz 6 12 3
abbrev x4:=my 6 12 6
abbrev x5:=my 6 13 5
abbrev lI:=a dP cP
abbrev x6:=g gZ (Z 1 0 0 aR (U aR))
abbrev x7:=c x6 x6
abbrev g8:=j aY aY
abbrev dI:=Z 6 0 0 (U (V (U dB))) aZ
abbrev lJ:=m dI dI
abbrev lK:=k (a aC aC) aH
abbrev x8:=L 1 lK g0
abbrev lL:=my 5 7 3
abbrev x9:=a lL lL
abbrev yA:=u (c g8 lJ) (a (L 1 c1 x8) x9)
abbrev cL:=mz 4 6 3
abbrev cM:=n aD b8
abbrev yB:=o cL cM
abbrev lM:=v bW yB
abbrev yC:=e iD iD
abbrev yD:=j yC yC
abbrev yE:=my 5 13 8
abbrev yF:=a yE yE
abbrev yG:=a yF yF
lemma QO:M 16 26 16 16 127 0 231 1 2 0 0:=K 13 LW (N (V (U (B 6 (t (T x2 x2) (n (e (a x3 x3) gR) (a (s (a g7 x4) (k d9 sL)) (e gS (a x5 x5))))) (s (A 2 (h (i dD (i bS (i bS lI))) (h x7 x7)) (r yA yA)) (c (k (n (my 3 8 6) (v bW lM)) yD) (c yG yG)))))))
lemma LY:M 2 2 1 0 0 0 2 1 6 0 0:=R rfl
lemma LZ:M 2 2 1 0 0 0 2 1 6 0 1:=R rfl
abbrev eM:=f LY LZ
lemma L0:M 2 2 1 0 0 0 2 1 16 0 0:=R rfl
lemma L1:M 2 2 1 0 0 0 2 1 16 0 1:=R rfl
abbrev lN:=f L0 L1
abbrev yH:=b eM (b kN (b gA (b gX (b eD lN))))
abbrev dJ:=my 2 16 8
abbrev yI:=l fJ gY
abbrev yJ:=h yI yI
abbrev lO:=F 1 jQ jQ
abbrev lP:=y lO lO
abbrev yK:=F 4 lP lP
abbrev yL:=X 40 0 8 (mz 16 16 13) (V yK)
abbrev eN:=my 2 7 4
abbrev g9:=D 2 aD p0
abbrev yM:=mz 7 9 3
abbrev yN:=e (D 2 eN (h g9 kM)) (a yM yM)
abbrev lQ:=A 2 yN yN
abbrev yO:=B 4 lQ lQ
abbrev lR:=my 4 6 5
abbrev yP:=n (e (a lR lR) cD) (s sR (l c3 kY))
abbrev yQ:=t yP yP
abbrev yR:=E 6 yQ yQ
lemma QP:M 16 26 16 48 95 0 151 1 2 0 0:=J 24 (J 16 (w (f (d (f (b bH (b c2 yH)) (N (U (V (c (mz 2 16 1) dJ))))) (N (U (V (my 4 16 14))))) (N (U (V (h yJ yJ))))) (N (U yL))) (N (U (V (F 8 yO yO))))) (N (U (B 12 yR yR)))
lemma L5:M 1 3 4 0 2 0 0 1 0 0 0:=P rfl
lemma L6:M 3 2 1 0 0 0 3 1 1 0 0:=R rfl
lemma L7:M 3 2 1 0 0 0 3 1 1 0 1:=R rfl
lemma L8:M 1 6 4 0 6 1 0 1 0 3 0:=P rfl
abbrev hA:=D 1 b4 b2
lemma L9:M 1 10 4 0 10 1 0 1 0 9 0:=P rfl
abbrev yS:=g a6 aR
abbrev yT:=l yS dI
lemma Ma:M 1 19 2 0 14 0 10 1 0 0 4:=P rfl
abbrev lS:=r a6 a6
abbrev hB:=c k0 k0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Mc:M 1 19 10 0 70 0 10 1 0 0 6:=P rfl
abbrev lT:=G 5 aF qQ
abbrev lU:=g (mz 2 10 2) aQ
abbrev hC:=i aF (g iC lU)
abbrev yU:=W (my 5 19 12) (e lT hC)
lemma Mf:M 2 1 2 0 0 2 0 1 15 0 0:=Q rfl
lemma Mg:M 2 1 2 0 0 2 0 1 15 1 0:=Q rfl
lemma Mh:M 3 2 1 0 0 0 3 1 17 0 0:=R rfl
lemma Mi:M 3 2 1 0 0 0 3 1 17 0 1:=R rfl
abbrev yV:=c j9 b9
abbrev eO:=i aF (i aF cC)
abbrev yW:=e (G 5 aF (G 5 aF wU)) eO
abbrev yX:=my 5 16 5
abbrev yY:=mz 8 14 7
abbrev eP:=j cF (j cF cF)
abbrev yZ:=k cF (h eP eP)
abbrev dK:=h (a yY yY) yZ
abbrev eQ:=my 2 14 7
abbrev lV:=mz 2 14 1
abbrev y0:=D 7 cZ jB
abbrev lW:=mz 5 7 3
abbrev y1:=e y0 (a lW (a lW lW))
abbrev y2:=L 3 aD (n aD cM)
abbrev cN:=i bB eG
abbrev y3:=D 1 dR cN
abbrev y4:=r y3 y3
abbrev y5:=O 1 j3 j3
abbrev dL:=my 3 14 7
abbrev y6:=my 2 7 0
abbrev lX:=e aI (c y6 y6)
abbrev y7:=my 7 10 6
abbrev y8:=A 7 y7 (h jB (a dA bP))
abbrev y9:=E 14 (B 14 (D 7 (g eQ (c lV lV)) y1) (B 7 (C 4 (X 9 0 3 kV (V y2)) (x y4 y4)) (D 7 (g eQ (e bO bO)) (C 4 (o cL c3) (C 2 y5 y5))))) (A 14 (g dL (g dL (g dL (g dL (g dL (g dL (a (mz 4 14 3) (j lX lX)))))))) (E 7 y8 y8))
lemma QQ:M 20 19 16 96 6 0 48 1 0 0 0:=I 80 (K 10 (K 2 (q (q (b L5 (f (d (f L6 L7) (N (U (V f8)))) (N (V (U fD))))) (I 2 L8 (N (V (Z 1 0 2 (V dI) (V (U (O 1 hA f2)))))))) (I 2 L9 (N (V (u yT yT))))) (I 2 Ma (N (V (U (D 2 (my 2 19 12) (p (p lS aS) hB))))))) (I 10 Mc (N (V (F 5 yU yU))))) (K 70 (J 5 (J 5 (d (b (b dO (b d4 uW)) (b iF (b rQ (b (d Mf Mg) (f Mh Mi))))) (N (U (V (p aR yV))))) (N (U (V (U yW))))) (N (U (V (U (j yW (a yX yX))))))) (N (V (U (D 70 dK (B 35 y9 y9))))))
abbrev lY:=b jF (N (V uO))
abbrev zA:=g gZ kO
abbrev hD:=c zA zA
abbrev zB:=c bM bM
abbrev zC:=a cX cX
abbrev zD:=c zC zC
abbrev lZ:=h c7 wY
abbrev zE:=h (i bI (a (my 4 7 7) (mz 4 7 4))) lZ
abbrev zF:=a zE zE
abbrev zG:=a zF zF
lemma QR:M 20 8 16 0 56 96 41 1 0 2 0:=b (f (b (f lY (N (V (h a4 a4)))) (N (U (V (U (a (j hD hD) (c zB zB))))))) (N (U (V (m zD zD))))) (N (U (m zG zG)))
abbrev hE:=e lG lG
abbrev zH:=i bI jX
abbrev zI:=g (my 2 16 11) (e zH zH)
abbrev zJ:=a zI zI
abbrev cO:=my 3 10 5
abbrev zK:=g k1 (a xC (g cO (g cO (a (mz 4 10 3) (j a8 a8)))))
abbrev zL:=a zK zK
abbrev zM:=h zL zL
lemma QS:M 20 8 16 0 40 96 61 1 0 2 0:=b (b (b d8 (N (a hE kJ))) (N (c zJ zJ))) (N (U zM))
lemma Mp:M 3 2 1 0 0 0 3 1 5 0 0:=R rfl
lemma Mq:M 3 2 1 0 0 0 3 1 5 0 1:=R rfl
abbrev zN:=f Mp Mq
abbrev zO:=b (d xH (N (U (V (my 2 3 3))))) (d (b zN vJ) (N (U (V (my 2 13 12)))))
abbrev hF:=i aY pV
abbrev zP:=mz 10 13 4
abbrev zQ:=E 3 bC d9
abbrev dM:=e cH cH
abbrev zR:=u dM (a (mr 3 11) (my 3 11 4))
abbrev zS:=r zR zR
abbrev zT:=A 7 dK (A 7 dK (F 4 (s (g c8 (g c8 (g c8 eL))) (o dF zQ)) (y zS zS)))
lemma QT:M 16 19 16 16 86 0 167 1 2 0 0:=K 14 (q (d zO (N (U (V (U (e hF hF)))))) (N (U (V (U (k (u cT cT) (a zP zP))))))) (N (V (U (B 14 dK (A 7 zT zT)))))
lemma Mu:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma Mv:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev zU:=b bH (b c2 (d Mu Mv))
abbrev zV:=b zU (b cQ uX)
abbrev zW:=d zV (N (U (V (my 2 16 13))))
abbrev zX:=E 1 b3 b3
abbrev zY:=g (p (c dU aF) aS) (g a8 (c g3 a8))
abbrev l0:=my 9 14 7
abbrev zZ:=mz 6 14 3
abbrev z0:=j bR (a zZ zZ)
abbrev hG:=my 6 10 8
abbrev z1:=my 4 5 4
abbrev z2:=t (a z1 z1) iN
abbrev z3:=O 3 z2 z2
abbrev z4:=A 21 dK (E 21 (a l0 (a l0 (a l0 z0))) (E 12 (A 9 hG (A 9 hG (G 9 aU (G 9 aP (D 6 cK (t cK cK)))))) (E 6 z3 z3)))
lemma QU:M 16 19 16 48 54 0 101 1 2 0 0:=K 42 (q (z zW (N (U (V (U (e (x zX zX) d2)))))) (N (U (V (U (E 1 zY zY)))))) (N (V (U (B 42 dK (A 21 z4 z4)))))
lemma Mx:M 1 20 3 0 18 0 0 1 0 0 0:=P rfl
lemma My:M 2 1 2 0 0 2 0 1 1 0 0:=Q rfl
lemma Mz:M 2 1 2 0 0 2 0 1 1 1 0:=Q rfl
abbrev l1:=d My Mz
lemma MA:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma MB:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
lemma MC:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma MD:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
abbrev l2:=Z 2 0 0 (V (Z 6 0 0 (U (V (U dB))) (V (U dC)))) (V (U tG))
abbrev z5:=my 3 6 2
abbrev z6:=a z5 z5
abbrev z7:=j cN z6
lemma ME:M 1 4 2 0 2 0 2 1 7 0 0:=P rfl
abbrev z8:=mz 3 6 1
abbrev hH:=a z8 z8
lemma MF:M 3 1 2 0 0 3 0 1 10 0 0:=Q rfl
lemma MG:M 3 1 2 0 0 3 0 1 10 1 0:=Q rfl
abbrev z9:=d MF MG
abbrev Aa:=o gD uJ
lemma MH:M 2 1 2 0 0 2 0 1 17 0 0:=Q rfl
lemma MI:M 2 1 2 0 0 2 0 1 17 1 0:=Q rfl
lemma MJ:M 3 2 1 0 0 0 3 1 19 0 0:=R rfl
lemma MK:M 3 2 1 0 0 0 3 1 19 0 1:=R rfl
abbrev l3:=mr 2 9
abbrev l4:=r l3 l3
lemma MN:M 1 4 13 0 13 0 1 1 0 0 3:=P rfl
abbrev eR:=mz 4 5 2
abbrev hI:=a eR eR
abbrev Ab:=i aO hI
abbrev Ac:=i a6 Ab
abbrev Ad:=i aB gE
abbrev Ae:=g (my 3 10 7) (c Ad Ad)
abbrev Af:=e bV bV
abbrev l5:=g bA Af
abbrev eS:=mz 5 5 3
abbrev hJ:=c bU bU
abbrev Ag:=m hJ hJ
abbrev Ah:=O 3 (r a0 a0) dY
abbrev Ai:=L 5 a4 Ah
abbrev Aj:=W (my 5 13 9) (C 5 Ag (G 5 eR Ai))
abbrev Ak:=F 5 Aj Aj
abbrev Al:=a (mz 3 7 3) (my 3 7 7)
abbrev Am:=e b6 Al
abbrev An:=j Am (a cO cO)
abbrev Ao:=v aB b8
abbrev Ap:=F 3 Ao Ao
abbrev l6:=D 6 fU Ap
abbrev Aq:=G 7 aE l6
abbrev Ar:=F 7 (o (my 6 20 12) (e An wV)) (A 7 (my 7 20 15) (e (G 7 aE (G 7 aE Aq)) (h i9 i9)))
abbrev As:=A 10 Ar Ar
lemma QV:M 22 20 16 98 3 0 86 1 0 0 0:=K 82 (I 7 (I 3 (I 2 (I 4 Mx (q (d (f (q (b l1 (b (f MA MB) (d MC MD))) (N (U (V j8)))) (N (U (V (U cL))))) (N (V (U (c l2 l2))))) (N (V (U (A 2 dF (E 1 z7 z7))))))) (J 1 (d (f (I 1 ME (J 1 (d c4 (N (U (V aA)))) (N (U bB)))) (N (V (U b5)))) (N (V l2))) (N (V (r cO (e yS hH)))))) (d (J 3 (d (f z9 (N (U (V (U f8))))) (N (U fD))) (N (V Aa))) (N (V k2)))) (J 5 (d (f (q (b iG (b o8 (b (d MH MI) (f MJ MK)))) (N (U (V l4)))) (N (U (V (U (my 4 9 5)))))) (N (U (V (U (h (c b1 b1) (h g4 g4))))))) (N (V (U (D 5 d3 (W (my 8 10 5) u3))))))) (I 40 (J 20 (I 5 (J 9 (I 8 MN (N (S 2 (t d6 d6) (r Ac Ac)))) (N (A 9 (my 6 13 8) (e (L 6 c9 (O 3 dY dY)) t9)))) (N (E 5 (c Ae Ae) (D 5 l5 (B 5 l5 (e (W dP i4) (a eS (a eS eS)))))))) (N (A 10 Ak Ak))) (N (V (A 20 As As))))
abbrev l7:=c cY f6
abbrev hK:=h l7 l7
abbrev hL:=c hK hK
abbrev At:=a lZ lZ
abbrev l8:=m At At
abbrev eT:=e l8 l8
abbrev l9:=my 11 16 11
abbrev bG:=mz 2 11 1
abbrev eU:=g bG cF
abbrev Au:=j eU eU
abbrev Av:=a l9 (a l9 (k eU (i bG (h Au Au))))
lemma QW:M 22 8 16 0 56 98 49 1 0 2 0:=b (b (b kF (N (e hL hL))) (N eT)) (N (U (a Av Av)))
abbrev Aw:=my 3 8 3
abbrev mA:=i aF cP
abbrev mB:=i aF mA
abbrev Ax:=k (a lA lA) a4
abbrev mC:=h Ax Ax
abbrev Ay:=a (h (a Aw Aw) (i aF mB)) mC
abbrev Az:=l aM j7
abbrev AA:=a Az Az
abbrev mD:=m AA AA
abbrev mE:=e mD mD
abbrev AB:=mz 7 11 4
abbrev AC:=g bG eP
abbrev mF:=a AB AC
abbrev AD:=a mF mF
lemma QX:M 22 8 16 0 40 98 71 1 0 2 0:=b (b (b d8 (N (e Ay Ay))) (N mE)) (N (U (a l9 (i (a AB mF) (m AD AD)))))
abbrev hM:=l aJ aZ
abbrev AE:=c c8 gN
abbrev AF:=n (my 3 16 6) (e (i b6 hM) AE)
abbrev mG:=c a6 aO
abbrev AG:=h b0 b0
abbrev AH:=k mG (h AG AG)
abbrev AI:=mz 4 10 1
abbrev AJ:=c AI (a AI (c a8 a8))
abbrev AK:=c (mr 4 10) (a (my 4 10 3) (i aR eC))
abbrev mH:=my 6 20 13
abbrev mI:=my 11 20 7
abbrev AL:=a mI (a mI mI)
abbrev AM:=g (o mH (o mH (o mH (e An (i aM (h a7 a7)))))) (a AL AL)
lemma QY:M 16 20 16 16 85 0 183 1 2 0 0:=K 6 (q (J 5 (J 3 (f gW (N (U (V (e a5 kZ))))) (N (U (V AF)))) (N (U (V (U (t (u AH AH) AF)))))) (N (U (V (U (x (c AJ AJ) (r AK AK))))))) (N (V (U (o AM AM))))
abbrev AN:=my 2 11 0
abbrev mJ:=mz 6 8 3
abbrev mK:=a mJ mJ
abbrev AO:=my 7 10 3
abbrev AP:=H 1 kT x8
abbrev eV:=v aB cK
abbrev AQ:=t rF eV
abbrev AR:=A 9 (my 8 10 7) (E 6 pI (F 3 AQ AQ))
abbrev AS:=my 7 10 0
abbrev AT:=h bD vE
abbrev AU:=h (a AS AS) AT
abbrev AV:=my 10 20 13
abbrev AW:=B 5 kQ (D 5 iP iR)
abbrev AX:=my 6 20 10
abbrev mL:=mz 3 10 3
abbrev AY:=j (a mL mL) g6
abbrev mM:=g bA hB
abbrev mN:=c bN (a cC cC)
abbrev AZ:=B 5 (a AY AY) (m (W dF (W dF (D 5 mM (s kR wD)))) (m mN mN))
lemma QZ:M 16 20 16 48 53 0 115 1 2 0 0:=K 25 (K 18 (q (J 3 (d gW (N (U (V (e a3 (c AN AN)))))) (N (U (V (U (s mK (h cM d0))))))) (N (U (V (U (x (a AO AO) (E 1 AP AP))))))) (N (V (U (h (E 9 AR AR) (a AU AU)))))) (N (V (U (B 10 (A 15 AV (A 15 AV (F 5 (C 10 (c lU lU) (C 5 AW AW)) (a (e u2 (j aQ f0)) (a AX AX))))) (O 5 AZ AZ)))))
lemma MZ:M 2 1 5 0 0 4 0 1 0 0 0:=Q rfl
lemma M0:M 2 1 5 0 0 4 0 1 0 1 0:=Q rfl
lemma M1:M 3 1 2 0 0 3 0 1 4 0 0:=Q rfl
lemma M2:M 3 1 2 0 0 3 0 1 4 1 0:=Q rfl
abbrev A0:=b bH (d M1 M2)
abbrev A1:=Z 0 0 2 (U (V (U aA))) lS
abbrev A2:=n fL i8
lemma M3:M 1 11 5 0 22 1 0 1 0 10 0:=P rfl
abbrev hN:=my 3 6 5
abbrev mO:=v bW i8
abbrev A3:=n hN mO
abbrev A4:=my 5 7 0
abbrev A5:=a A4 A4
abbrev A6:=a i5 i5
lemma M4:M 3 2 1 0 0 0 3 1 11 0 0:=R rfl
lemma M5:M 3 2 1 0 0 0 3 1 11 0 1:=R rfl
lemma M6:M 2 2 1 0 0 0 2 1 18 0 0:=R rfl
lemma M7:M 2 2 1 0 0 0 2 1 18 0 1:=R rfl
abbrev A7:=f M6 M7
lemma M8:M 2 2 1 0 0 0 2 1 20 0 0:=R rfl
lemma M9:M 2 2 1 0 0 0 2 1 20 0 1:=R rfl
abbrev A8:=f M8 M9
lemma Na:M 2 1 2 0 0 2 0 1 22 0 0:=Q rfl
lemma Nb:M 2 1 2 0 0 2 0 1 22 1 0:=Q rfl
abbrev A9:=b eD (b lN (b A7 (b A8 (d Na Nb))))
abbrev Ba:=g b9 t0
abbrev mP:=my 5 11 7
abbrev Bb:=a mP mP
abbrev Bc:=a Bb Bb
lemma Nd:M 2 4 1 0 0 1 2 1 0 0 5:=R rfl
lemma Bd:M 2 4 1 0 2 0 2 1 0 0 6:=R rfl
lemma Nf:M 1 2 2 0 0 0 0 1 0 0 7:=P rfl
abbrev Be:=b Nf (N (V aC))
lemma Ng:M 2 4 1 0 0 1 2 1 0 0 9:=R rfl
lemma Bf:M 2 4 1 0 0 1 2 1 0 0 10:=R rfl
lemma Nh:M 2 4 1 0 2 0 2 1 0 0 11:=R rfl
lemma Bg:M 2 4 1 0 0 1 2 1 0 0 12:=R rfl
lemma Bh:M 2 4 1 0 2 0 2 1 0 0 13:=R rfl
lemma Ni:M 1 2 2 0 0 0 0 1 0 0 14:=P rfl
abbrev Bi:=K 1 Bg (K 1 Bh (d (J 1 (b Ni (N (V aC))) (N (U bB))) (N (U aA))))
abbrev Bj:=my 6 11 4
abbrev Bk:=mz 5 7 2
abbrev Bl:=k qU (a Bk Bk)
abbrev hO:=g fS aU
abbrev Bm:=t hN (o hN b8)
abbrev Bn:=i g9 (c (Z 3 0 0 (U (V (U aJ))) iT) (c eK gN))
abbrev hP:=my 3 21 7
abbrev Bo:=c hP (a hP hP)
abbrev Bp:=Z 0 0 2 hB (U (p lS eB))
abbrev Bq:=y Bp Bp
abbrev Br:=F 4 Bq Bq
abbrev hQ:=s aQ (e kB cA)
abbrev Bs:=t hQ hQ
abbrev mQ:=y l4 l4
abbrev Bt:=k jM bP
abbrev mR:=k (H 9 bD (D 8 l3 (F 4 mQ mQ))) (h Bt Bt)
abbrev mS:=my 5 21 14
abbrev Bu:=Z 20 0 0 (U (V (U (mz 5 5 1)))) (a dX (a dX (a dX qP)))
abbrev Bv:=my 5 6 0
abbrev Bw:=i fS (h cC (a Bv Bv))
lemma Q0:M 24 21 16 100 16 0 104 1 0 0 0:=K 74 (I 10 (b (b (J 6 (I 10 (d MZ (d M0 (f lY (N (V iL))))) (J 6 (K 2 (q A0 (N (U (V A1)))) (N (U (V (U (r g0 g0)))))) (N (V (U (O 3 A2 A2)))))) (I 6 M3 (N (V (U (H 6 mN (O 3 A3 A3))))))) (d (d (f jL (N (U aW))) (N (V A5))) (N (V A6)))) (d (d (f cQ (N (U aW))) (N (V A5))) (N (V A6)))) (J 5 (J 3 (f (q (b (f M4 M5) A9) (N (U (V (r iI iI))))) (N (U (V (U (i lH (c Ba Ba))))))) (N (U (V (U (o (my 6 13 7) (i g1 vO))))))) (N (U (V (U (h (B 5 mP (G 5 hJ (G 5 a4 Ai))) (c Bc Bc)))))))) (I 45 (I 16 (J 7 (I 4 (d (K 1 (K 1 Nd (K 1 Bd (d (J 1 Be (N (U bB))) (N (U aA))))) (K 1 Ng (K 1 Bf (K 1 Nh Bi)))) (N (a Bj Bj))) (N (A 4 (j hC hC) (y Bl Bl)))) (N (L 4 (l (t (g fS hO) (n hN Bm)) (c gP gP)) (T Bn Bn)))) (N (V (D 16 (g hP Bo) (A 8 Br Br))))) (N (V (U (B 33 (D 12 Bo (F 6 Bs Bs)) (B 15 (A 9 mR mR) (A 6 mR (F 1 (W mS (W mS (W mS (e (G 5 aF lT) (i aF hC))))) (u (m Bu Bu) (a (mr 6 11) (a Bw Bw)))))))))))
abbrev Bx:=mz 8 14 4
abbrev By:=f jG (N (a Bx Bx))
abbrev Bz:=b By (N (h hL hL))
abbrev mT:=l aD kU
abbrev BA:=h fK mT
abbrev BB:=a BA BA
abbrev BC:=c BB BB
abbrev eW:=mz 6 6 5
abbrev hR:=l a7 (X 6 0 0 eW (V xB))
abbrev BD:=h hR hR
abbrev BE:=a BD BD
abbrev BF:=h BE BE
lemma Q1:M 24 8 16 0 56 100 57 1 0 2 0:=b (b Bz (N (h BC BC))) (N (U BF))
abbrev hS:=h bZ bZ
abbrev eX:=c c1 c1
abbrev eY:=h eX eX
abbrev BG:=f (f jG (N (V hS))) (N (h eY eY))
abbrev BH:=X 4 0 0 bZ (V bZ)
abbrev BI:=Z 6 0 0 BH (U BH)
abbrev BJ:=j BI BI
abbrev BK:=i Ab wJ
abbrev BL:=c BK BK
abbrev BM:=h BL BL
abbrev BN:=g b9 (h k8 k8)
abbrev BO:=h BN BN
abbrev BP:=a BO BO
abbrev BQ:=a BP BP
lemma Q2:M 24 8 16 0 40 100 81 1 0 2 0:=b (b (b BG (N (e BJ BJ))) (N BM)) (N (U BQ))
abbrev mU:=n aU f3
abbrev BR:=L 3 aP mU
abbrev mV:=g aQ (c aQ aQ)
abbrev BS:=e j5 j5
abbrev BT:=my 10 16 15
abbrev BU:=k a3 (a (mz 5 14 5) (my 5 14 14))
abbrev BV:=a (my 5 16 15) (a BU BU)
abbrev BW:=mz 4 7 1
abbrev hT:=a BW BW
abbrev BX:=k (a cL cL) bP
abbrev BY:=g (k (l a6 cH) hT) (a BX BX)
abbrev BZ:=A 1 BY BY
abbrev B0:=x BZ BZ
lemma Q3:M 16 21 16 16 100 0 183 1 2 0 0:=w (K 5 (d (J 3 (f (b rO rS) (N (U (V vM)))) (N (U (V (e BR mV))))) (N (U (V (i eA (c BS BS)))))) (N (U (V (a (W (a BT BT) (E 5 (g cO mV) (D 5 aQ (D 5 aQ (H 3 (r iE iE) mU))))) (j BV BV)))))) (N (U (B 4 B0 B0)))
abbrev B1:=my 4 16 7
abbrev eZ:=p fG aS
abbrev B2:=mz 5 9 2
abbrev B3:=e (D 2 eN (F 1 eZ eZ)) (a B2 B2)
abbrev B4:=A 2 B3 B3
abbrev B5:=B 4 B4 B4
abbrev B6:=g bG AC
abbrev B7:=l a1 bZ
abbrev B8:=a B7 B7
abbrev B9:=m B8 B8
abbrev e0:=m bQ bQ
abbrev Ca:=E 6 (a B6 B6) (E 6 B9 (c (t eV eV) (e e0 e0)))
abbrev Cb:=A 6 Ca Ca
lemma Q4:M 16 21 16 48 68 0 113 1 2 0 0:=J 24 (J 16 (w (f (f rT (N (U (V (a B1 B1))))) (N (U (V jW)))) (N (U yL))) (N (U (E 8 B5 B5)))) (N (U (B 12 Cb Cb)))
lemma No:M 2 15 1 0 0 0 14 1 0 0 0:=R rfl
lemma Np:M 2 4 1 0 0 0 3 1 0 1 1:=R rfl
lemma Nq:M 2 1 2 0 0 0 1 1 0 1 2:=Q rfl
abbrev Cc:=my 2 3 1
abbrev Cd:=c Cc Cc
abbrev Ce:=d iA (f Np (d Nq (N (V (U Cd)))))
lemma Nr:M 2 10 1 0 0 0 10 1 0 5 1:=R rfl
lemma Ns:M 1 6 4 0 12 0 0 1 0 15 0:=P rfl
lemma Nt:M 1 2 2 0 0 0 0 1 0 21 0:=P rfl
lemma Nu:M 1 2 2 0 0 0 0 1 0 23 0:=P rfl
lemma Nv:M 1 2 2 0 0 0 0 1 0 25 0:=P rfl
lemma Nw:M 1 3 3 0 3 0 0 1 0 27 0:=P rfl
abbrev mW:=my 2 9 5
abbrev Cf:=d (f No (d Ce (f Nr (N (V (c bA bA)))))) (d (b Ns (N (V dE))) (f (d (f (b Nt (N aC)) (N (U (V (U aA))))) (d (f (b Nu (N aC)) (N (U (V (U aA))))) (d (f (b Nv (N aC)) (N (U (V (U aA))))) (b Nw (N aG))))) (N (V (U mW)))))
lemma Nx:M 1 4 2 0 2 0 2 1 2 0 0:=P rfl
lemma Ny:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma Nz:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
abbrev hU:=i bE a7
abbrev mX:=u hU hU
abbrev hV:=c lV eQ
abbrev mY:=Z 0 0 1 hV (U (c (mr 2 16) dJ))
abbrev e1:=F 1 mY mY
lemma NB:M 1 4 2 0 2 0 2 1 6 0 0:=P rfl
lemma NC:M 3 1 2 0 0 3 0 1 7 0 0:=Q rfl
lemma ND:M 3 1 2 0 0 3 0 1 7 1 0:=Q rfl
lemma NE:M 1 4 2 0 2 0 2 1 10 0 0:=P rfl
lemma NF:M 3 1 2 0 0 3 0 1 11 0 0:=Q rfl
lemma NG:M 3 1 2 0 0 3 0 1 11 1 0:=Q rfl
abbrev Cg:=d NF NG
abbrev Ch:=K 2 (q (d (d (I 1 NE (J 1 (d Cg (N (U (V aB)))) (N (U (V aL))))) (N (U (V g2)))) (N (V (U bM)))) (N (V (U mX)))) (N (V (U e1)))
lemma NH:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma NI:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
lemma NJ:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma NK:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
abbrev Ci:=f NJ NK
lemma NL:M 2 1 2 0 0 2 0 1 24 0 0:=Q rfl
lemma NM:M 2 1 2 0 0 2 0 1 24 1 0:=Q rfl
abbrev Cj:=e gB gB
abbrev Ck:=my 11 12 4
abbrev Cl:=D 2 (my 2 15 9) (p gL cG)
abbrev Cm:=y Cl Cl
abbrev e2:=e aI iB
abbrev Cn:=my 2 15 4
lemma NO:M 1 6 12 0 24 0 2 1 0 0 4:=P rfl
abbrev Cp:=Z 0 0 0 (U (V (U aZ))) (V (U aZ))
abbrev Cq:=g bA (a mL (my 3 10 10))
abbrev mZ:=c kQ vV
abbrev Cr:=i a6 bZ
abbrev Cs:=A 1 Cr Cr
abbrev Ct:=Z 2 0 0 (U (V (U aA))) a5
abbrev Cu:=c Ct Ct
abbrev m0:=h Cu Cu
abbrev m1:=e m0 m0
abbrev Cv:=z (d (I 3 NO (N (e BR (h Cp Cp)))) (N (i kG (g Cq (c Cq (e mZ (c hI hI))))))) (N (V (j (C 4 (h mZ mZ) (O 2 Cs Cs)) (a m1 m1))))
abbrev m2:=p eZ cG
abbrev Cw:=mz 4 5 1
abbrev m3:=a Cw Cw
abbrev Cx:=s (j m2 (e m3 Af)) (n (e j6 bD) (s lF (k b7 kT)))
abbrev Cy:=A 4 Cx Cx
abbrev Cz:=B 8 Cy Cy
abbrev CA:=F 1 m2 m2
abbrev CB:=my 7 30 10
abbrev m4:=l aE (j bO bO)
abbrev m5:=mz 4 7 2
abbrev CC:=my 7 15 5
abbrev CD:=a CC CC
abbrev m6:=j (C 7 (a m4 m4) (G 7 m5 (L 7 m5 (D 7 m5 qT)))) (a CD CD)
abbrev CE:=mz 6 14 4
abbrev CF:=A 7 (h (a CE CE) z0) m6
abbrev CG:=A 14 (A 14 (j (F 4 (e (e fO aQ) (a (mz 3 15 3) (my 3 15 15))) (C 2 CA CA)) (a CB CB)) (C 7 m6 m6)) (C 7 CF CF)
lemma Q5:M 26 30 16 102 69 0 213 1 0 0 0:=K 74 (I 13 (I 5 (I 5 (I 5 Cf (K 2 (q (d (d (I 1 Nx (J 1 (d (d Ny Nz) (N (U (V aB)))) (N (U (V aL))))) (N (U (V g2)))) (N (V (U bM)))) (N (V (U mX)))) (N (V (U e1))))) (K 2 (q (d (d (I 1 NB (J 1 (d (d NC ND) (N (U (V aB)))) (N (U (V aL))))) (N (U (V g2)))) (N (V (U bM)))) (N (V (U mX)))) (N (V (U e1))))) Ch) (K 5 (w (d (d (b v8 (b A7 (b (d NH NI) (b Ci (d NL NM))))) (N (U (V (U Cj))))) (N (U (V (U (a Ck Ck)))))) (N (V (U (F 4 Cm Cm))))) (N (V (U (D 5 (e e2 (c Cn Cn)) (F 3 e1 (y mY e1)))))))) (I 35 (I 32 Cv (N (V (B 16 Cz Cz)))) (N (V (U CG))))
lemma NS:M 1 3 3 0 3 0 0 1 0 2 0:=P rfl
lemma NT:M 1 3 3 0 3 0 0 1 0 7 0:=P rfl
abbrev CH:=f (b NT (N aG)) (N (V (U b4)))
abbrev CI:=my 3 6 1
abbrev CJ:=a CI CI
abbrev CK:=l (c CJ CJ) Ag
abbrev m7:=m CK CK
abbrev a9:=mz 2 13 1
abbrev CL:=c a9 a9
abbrev hW:=p CL CL
abbrev CM:=j hW (j hW (j hW (Y 13 0 0 hW (U (c (mz 2 26 1) (my 2 26 13))))))
abbrev CN:=a (mz 10 13 7) (g a9 (g a9 (g a9 (g a9 gS))))
abbrev CO:=e CN CN
lemma Q6:M 26 8 16 0 56 102 65 1 0 2 0:=f (b (b (d (f (b NS (N aG)) (N dC)) (f (d kS CH) (N (V (U lK))))) (N (U (V (U m7))))) (N (U (V (U (e m7 m7)))))) (N (U (V (a CM (a CO CO)))))
lemma NX:M 1 2 2 0 0 0 0 1 0 6 0:=P rfl
lemma NY:M 1 2 4 0 4 0 0 1 0 8 0:=P rfl
abbrev m8:=d (f w7 (N (U aK))) (d (f w8 (N (U aK))) (d (f (b NX (N aC)) (N (U aK))) (b NY (N aO))))
abbrev CP:=c bO bO
abbrev CQ:=c CP CP
abbrev e3:=g (mz 6 8 5) (m CQ CQ)
abbrev CR:=my 2 13 0
abbrev CS:=e cR (c CR CR)
abbrev CT:=g (my 3 26 13) (a (mz 4 26 3) (j CS CS))
abbrev CU:=c CT CT
lemma Q7:M 26 8 16 0 40 102 91 1 0 2 0:=f (b (b (f m8 (N (V (U (i aC aI))))) (N (U (V (U e3))))) (N (U (V (U (e e3 e3)))))) (N (U (V (a CM (c CU CU)))))
abbrev CV:=b cQ sB
abbrev CW:=my 5 16 4
abbrev m9:=mz 6 14 6
abbrev CX:=my 6 14 14
abbrev CY:=g bR (c bR bR)
abbrev CZ:=a CX (a m9 CY)
abbrev C0:=c (i aE (i aE (i aE (i aE g6)))) (c m9 (a m9 CZ))
abbrev nA:=my 4 8 3
abbrev C1:=j sD (a nA nA)
abbrev C2:=mz 8 10 3
abbrev C3:=a C2 C2
abbrev nB:=a C3 C3
abbrev C4:=k (A 1 C1 C1) nB
abbrev C5:=T C4 C4
abbrev nC:=E 4 C5 C5
abbrev dN:=i bB c7
abbrev C6:=mz 6 6 1
abbrev C7:=k (a C6 C6) cI
abbrev C8:=g (e (D 1 gK (D 1 gK dN)) hS) (a C7 C7)
abbrev C9:=r C8 C8
abbrev Da:=x C9 C9
lemma Q8:M 16 30 16 16 155 0 263 1 2 0 0:=w (w (f (d (b (b f1 oZ) CV) (N (U (V (U (a CW CW)))))) (N (U (V (h C0 C0))))) (N (U nC))) (N (U (B 4 Da Da)))
abbrev Db:=c c6 bL
abbrev nD:=g bG (g bG (g bG eU))
abbrev nE:=k eU (i bG (h nD nD))
abbrev Dc:=e (k a0 hO) bM
abbrev Dd:=r Dc Dc
abbrev De:=y Dd Dd
abbrev e4:=mr 2 8
abbrev Df:=g e4 d1
abbrev Dg:=l (r Df Df) (a eY eY)
abbrev Dh:=T Dg Dg
abbrev Di:=C 4 Dh Dh
abbrev Dj:=a (mz 3 12 3) (my 3 12 12)
abbrev Dk:=my 5 15 7
abbrev Dl:=a Dk Dk
abbrev Dm:=g (k fI (c Dj Dj)) (a Dl Dl)
abbrev Dn:=o Dm Dm
abbrev Do:=E 6 Dn Dn
lemma Q9:M 16 30 16 48 123 0 175 1 2 0 0:=J 24 (J 16 (w (f (f zW (N (U (V (e iT Db))))) (N (U (V (a (my 11 16 13) nE))))) (N (U (V (E 4 De De))))) (N (U (F 8 Di Di)))) (N (U (B 12 Do Do)))
lemma N5:M 1 15 3 0 13 0 0 1 0 0 0:=P rfl
lemma N6:M 1 7 3 0 7 0 0 1 0 15 0:=P rfl
lemma N7:M 1 3 3 0 3 0 0 1 0 22 0:=P rfl
abbrev Dp:=X 3 0 0 aG (V aG)
lemma N8:M 1 3 3 0 3 0 0 1 0 25 0:=P rfl
lemma N9:M 1 3 2 0 0 0 0 1 0 28 0:=P rfl
lemma Oa:M 1 31 3 0 28 0 21 1 3 0 0:=P rfl
abbrev Dq:=v aB eV
abbrev nF:=c bL bL
abbrev Dr:=e dT dT
abbrev nG:=a dE dE
abbrev Ds:=o (my 6 8 5) (h cM nG)
lemma Od:M 1 3 3 0 4 1 0 1 13 0 0:=P rfl
lemma Dt:M 1 3 3 0 4 1 0 1 14 0 0:=P rfl
lemma Oe:M 2 1 2 0 0 2 0 1 18 0 0:=Q rfl
lemma Of:M 2 1 2 0 0 2 0 1 18 1 0:=Q rfl
abbrev Du:=d Oe Of
lemma Og:M 1 3 3 0 4 1 0 1 21 0 0:=P rfl
lemma Oh:M 1 3 3 0 4 1 0 1 24 0 0:=P rfl
lemma Oi:M 1 3 3 0 4 0 1 1 25 0 0:=P rfl
abbrev hX:=my 3 7 3
abbrev nH:=my 6 7 6
abbrev Dv:=L 3 aD (n bY dV)
abbrev nI:=v bY Dv
abbrev nJ:=k (v hX (L 3 hX (o nH nI))) yD
lemma Oj:M 1 2 7 0 0 0 0 1 0 0 3:=P rfl
abbrev Dw:=my 7 9 3
abbrev Dx:=my 7 14 14
abbrev Dy:=my 7 28 19
abbrev Dz:=c jC bQ
abbrev DA:=h b3 bQ
abbrev DB:=r DA DA
abbrev DC:=c kX kX
abbrev DD:=B 7 (C 4 (c c3 (h Dz Dz)) (x DB DB)) (e (A 7 (mz 6 7 5) (D 7 cZ y0)) (c DC DC))
abbrev DE:=A 28 (my 9 28 21) (D 28 (my 6 28 21) (C 14 DD DD))
abbrev hY:=my 7 28 9
abbrev DF:=a hY (a hY hY)
abbrev On:=K 63 (I 12 (I 9 (b (q (b N5 (d (d (f l1 (N (U (V (U aC))))) (N (V dC))) (N (V mM)))) (d (I 2 N6 (N (V (D 2 eN (p fH fZ))))) (d (b N7 (N Dp)) (d (b N8 (N Dp)) (f (b N9 (N (V aW))) (N (U (V (U aG))))))))) Oa) (J 6 (d (J 3 (f (b dO (b d4 (b c4 z9))) (N (U (V (U (mz 2 9 2)))))) (N (U (V (U (g Dq Db)))))) (N (U (V (U (j nF nF)))))) (N (V (U (F 6 (e Dr Dr) (s Ds Ds))))))) (J 6 (J 3 (J 3 (b (b Od (b Dt (b tI xO))) (b (d (f Du (N (U (V (U aC))))) (N (U b4))) (b tK (b Og (b tL (b tM (b Oh (b Oi (b tN tO))))))))) (N (U (V (U (s (c cA cA) (v a2 pH))))))) (N (U (V (U nJ))))) (N (V (U (E 3 nJ nJ)))))) (J 28 (J 28 (J 7 (b (b (b Oj (N (U hT))) (N (U (V (a Dw Dw))))) (N (U (V (a Dx Dx))))) (N (U (V (A 7 Dy (A 7 Dy (e (C 7 m4 l6) (e fV fV)))))))) (N (U (V (U DE))))) (N (U (V (U (D 28 (c hY (a DF DF)) DE))))))
lemma Oo:M 1 6 2 0 6 0 1 1 0 0 10:=P rfl
abbrev hZ:=c dJ dJ
abbrev DG:=e e2 hZ
abbrev nK:=j DG DG
abbrev DH:=a (mz 3 9 3) (my 3 9 9)
abbrev DI:=e (e b6 DH) (a (mz 3 19 3) (my 3 19 19))
abbrev nL:=F 6 nK (F 3 DI DI)
abbrev DJ:=j nK nK
abbrev nM:=j DJ DJ
lemma Ou:M 1 6 2 0 6 0 1 1 0 0 12:=P rfl
lemma Ov:M 1 6 2 0 6 0 1 1 0 0 14:=P rfl
lemma Ra:M 28 31 16 104 82 0 241 1 0 0 0:=K 6 (K 6 (K 6 On (b (I 6 (d (d (b Oo (N (V aD))) (N (V bD))) (N (V hZ))) (N (V (U nL)))) (N (V (U nM))))) (b (I 6 (d (d (b Ou (N (V aD))) (N (V bD))) (N (V hZ))) (N (V (U nL)))) (N (V (U nM))))) (b (I 6 (d (d (b Ov (N (V aD))) (N (V bD))) (N (V hZ))) (N (V (U nL)))) (N (V (U nM))))
lemma Ow:M 1 4 3 0 4 0 0 1 0 2 0:=P rfl
abbrev DK:=Z 6 0 0 (U (V (U cY))) (V (U cY))
abbrev DL:=Z 5 0 0 (U (V DK)) (V DK)
abbrev DM:=h DL DL
abbrev e5:=my 4 12 9
abbrev DN:=g dZ (i aG dT)
abbrev DO:=m DN DN
abbrev DP:=e DO DO
abbrev DQ:=my 6 8 4
abbrev DR:=i aD eI
abbrev DS:=a DR DR
abbrev nN:=c a7 a7
abbrev DT:=g aD cA
abbrev DU:=mz 4 12 2
abbrev DV:=c (e nN (a DT DT)) (c (a DU DU) (e c0 bC))
abbrev DW:=c DV DV
lemma Rb:M 28 8 16 0 56 104 73 1 0 2 0:=f (b (b (d (f (b Ow (N (V dT))) (N (U (V (U bK))))) (b w9 (N pS))) (N (V (U (l bM (c hD hD)))))) (N (U (V (U (e DM DM)))))) (N (U (V (e (l (g (a e5 jE) DP) (m mD (l DQ (m DS DS)))) (h DW DW)))))
lemma Ox:M 1 6 4 0 6 1 0 1 0 4 0:=P rfl
abbrev DX:=a cL g8
abbrev nO:=k aX m3
abbrev DY:=j nO nO
abbrev DZ:=m nN nN
abbrev D0:=l (g aN dM) DZ
abbrev D1:=mz 4 12 3
abbrev nP:=a D1 D1
abbrev D2:=mz 4 7 3
abbrev D3:=c (e (c eX eX) (c D2 (a D2 bF))) (c iX u4)
abbrev D4:=c D3 D3
lemma Rc:M 28 8 16 0 40 104 101 1 0 2 0:=f (b (b (d (f (b w6 (N (U (V Cd)))) (N (U (V aR)))) (b Ox (N (V DX)))) (N (V (U (X 36 0 0 (V DY) DY))))) (N (U (V (U (h D0 D0)))))) (N (U (V (k (g (g (a e5 nP) DP) (m l8 (c hR hR))) (h D4 D4)))))
abbrev nQ:=mz 7 7 7
abbrev D5:=a nQ (X 0 0 0 (V nQ) nQ)
abbrev D6:=i bO (h D5 D5)
abbrev D7:=p (c e4 aN) d1
abbrev D8:=g dJ (e dM dM)
abbrev D9:=h (c (F 1 D7 D7) (a D8 D8)) (h nB nB)
abbrev Ea:=A 2 D9 D9
abbrev Eb:=O 4 Ea Ea
lemma Rd:M 16 31 16 16 170 0 263 1 2 0 0:=w (w (d (f zO (N (U (V (j D6 D6))))) (N (U f4))) (N (U nC))) (N (U Eb))
abbrev nR:=l aF a4
abbrev Ec:=i (g dD (c bS (a bS bS))) (X 10 0 0 eS (V (X 10 0 0 (V eS) nR)))
abbrev Ed:=my 5 8 3
abbrev Ee:=a Ed Ed
abbrev Ef:=h (i aL k7) Ee
abbrev Eg:=A 1 Ef Ef
abbrev Eh:=j (k (j (k b7 eX) (a gI (mz 4 8 2))) jI) hE
abbrev Ei:=k (a eW eW) cI
abbrev Ej:=j Ei Ei
abbrev Ek:=a cM g8
abbrev El:=c hO hO
abbrev Em:=e mT mT
abbrev nS:=a Em Em
abbrev En:=h b1 b1
abbrev nT:=a aP aP
abbrev nU:=my 5 31 19
abbrev Eo:=a nU (a nU nU)
abbrev Ep:=j (e (A 9 (C 6 (i aD En) (E 3 dV dV)) (s (E 3 f3 f3) (E 3 (c nT nT) mU))) (i eJ CZ)) (c Eo Eo)
lemma Re:M 16 31 16 48 138 0 173 1 2 0 0:=K 36 (J 6 (z (q (f zV (N (U (V (Z 2 0 0 eB (U eF)))))) (N (U (V (U (u Ec Ec)))))) (N (U (V (U (C 2 Eg Eg)))))) (N (U (V (U (o Eh Eh)))))) (N (V (U (B 30 (s (a (E 3 tZ (j p6 fR)) (a Ej Ej)) (h (c (k Ek (h El El)) nS) (c nS nS))) (A 15 Ep Ep)))))
lemma Er:M 2 5 1 0 0 0 4 1 0 0 0:=R rfl
lemma Oz:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma OA:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma OB:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
lemma OC:M 2 2 1 0 0 0 2 1 0 3 1:=R rfl
lemma OD:M 1 2 2 0 0 0 0 1 0 5 0:=P rfl
lemma OE:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma OF:M 1 9 3 0 9 0 0 1 0 9 0:=P rfl
lemma OG:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
lemma OH:M 2 4 1 1 0 0 1 1 0 0 5:=R rfl
lemma OI:M 1 4 2 0 4 0 0 1 0 0 7:=P rfl
lemma OJ:M 2 4 1 0 2 0 2 1 0 0 9:=R rfl
lemma Es:M 2 4 1 0 0 1 2 1 0 0 11:=R rfl
lemma OK:M 2 4 1 0 0 1 2 1 0 0 14:=R rfl
lemma OL:M 2 4 1 0 2 0 2 1 0 0 15:=R rfl
abbrev Et:=p mG aS
abbrev nV:=r Et Et
abbrev e6:=mz 5 5 2
abbrev Eu:=a e6 e6
abbrev Ev:=k (i a6 dH) Eu
abbrev h0:=p (p fG a5) cG
abbrev Ew:=r h0 h0
abbrev Ex:=a mJ DQ
abbrev Ey:=O 3 x1 fI
abbrev Ez:=a eA eA
abbrev EA:=l (E 3 Ey Ey) (m Ez Ez)
abbrev EB:=E 6 EA EA
abbrev EC:=a dE fP
abbrev ED:=k b3 EC
abbrev EE:=F 1 ED ED
abbrev EF:=D 2 mW (h (u hA hA) eI)
abbrev EG:=A 2 EF EF
abbrev EH:=B 4 EG EG
abbrev EI:=B 16 (x EE EE) (E 8 EH EH)
lemma Rf:M 18 18 16 78 9 0 64 1 0 0 0:=I 71 (K 4 (K 1 (K 2 (d (d (f Er (d Oz (d (b OA OB) (f OC (N (U (V (U aA)))))))) (f (b OD (N aC)) (N (U (V (U aA)))))) (d (f (b OE (N aC)) (N (U (V (U aA))))) (b OF (N (V c5))))) (d (q (b OG (N (V aC))) (N (V j8))) (N (V hB)))) (d (d (f OH Bd) (N (V (U aR)))) (N (V g3)))) (q (q (f (b OI (N (V bI))) (f OJ (f Bf (f Es (f Bg (f Bh (f OK OL))))))) (N nV)) (N (V (E 1 Ev Ev))))) (K 40 (K 24 (J 5 (q (d (b zU CV) (N (U (V (e aI qG))))) (N (U (V (U Ew))))) (N (U (V (U (F 3 Ew (e (v aY (n aY c9)) Ex))))))) (N (V (U (E 12 EB EB))))) (N (V (U (O 20 EI EI)))))
lemma OM:M 1 8 5 0 16 1 0 1 0 2 0:=P rfl
abbrev EJ:=i b4 mM
abbrev EK:=c EJ EJ
abbrev nW:=my 9 16 11
abbrev EL:=j bL bL
abbrev EM:=a nW (a nW (k bL (i aT (h EL EL))))
lemma Rg:M 18 8 16 0 56 78 41 1 0 2 0:=b (b (f (b OM (N (V eY))) (N (j EK EK))) (N eT)) (N (U (a EM EM)))
abbrev nX:=mz 7 9 4
abbrev nY:=a nX w5
abbrev EN:=a nY nY
lemma Rh:M 18 8 16 0 40 78 59 1 0 2 0:=b (b (b d8 (N (e mC mC))) (N mE)) (N (U (a nW (i (a nX nY) (m EN EN)))))
abbrev EO:=f (d (f (b bH c2) (N (U (V (U aO))))) (N (U (V (a lB lB))))) (N (V (U fE)))
abbrev EP:=a CX CY
abbrev EQ:=l a0 bQ
abbrev ER:=E 1 EQ EQ
abbrev ES:=a dZ dZ
abbrev ET:=c ES ES
abbrev EU:=h ET ET
abbrev EV:=l ER (c EU EU)
abbrev EW:=C 2 EV EV
abbrev EX:=my 7 8 2
abbrev EY:=c c5 eL
abbrev EZ:=j EY EY
abbrev E0:=c (l (u a0 a0) (a EX EX)) (a EZ EZ)
abbrev E1:=x E0 E0
lemma Ri:M 16 18 16 16 71 0 167 1 2 0 0:=w (w (f (b EO (d (b (f (f eM (N (U (V (U aA))))) (N (V (U aA)))) (f uY (N (U (V (U (p aR aM))))))) (N (U (V (a e5 e5)))))) (N (U (V (i iX (j EP EP)))))) (N (U (F 4 EW EW)))) (N (U (B 4 E1 E1)))
abbrev nZ:=K 2 gW (N (U (V (Z 0 0 2 cG (U (p fH aS))))))
abbrev E2:=r d7 d7
abbrev E3:=C 4 (a eO eO) (x E2 E2)
abbrev E4:=B 4 E3 E3
abbrev h1:=e (c f6 dW) (Y 4 0 0 (U (V bK)) (U e0))
abbrev E5:=i aL gJ
abbrev E6:=Z 7 0 2 h1 (U (T (mz 4 8 3) (r E5 E5)))
abbrev E7:=g lR (m iO iO)
abbrev E8:=l ER (m E7 E7)
abbrev E9:=B 4 (y E6 E6) (C 2 E8 E8)
lemma Rj:M 16 18 16 48 39 0 103 1 2 0 0:=J 16 (J 16 (w (K 4 (K 2 nZ (N (U (V lO)))) (N (U (V lP)))) (N (U yK))) (N (U (F 8 E4 E4)))) (N (U (B 8 E9 E9)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma OO:M 1 27 4 0 50 0 0 1 0 0 0:=P rfl
lemma OP:M 1 2 2 0 2 0 0 1 1 0 0:=P rfl
lemma Fa:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma Fb:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
lemma Fc:M 1 2 2 0 2 0 0 1 4 0 0:=P rfl
lemma Fd:M 1 2 2 0 2 0 0 1 5 0 0:=P rfl
abbrev Fe:=mz 2 5 2
abbrev Ff:=my 5 11 11
abbrev Fg:=a Ff Ff
abbrev Fh:=my 5 14 0
abbrev Fi:=a Fh Fh
lemma OQ:M 6 27 1 0 15 0 70 1 0 0 4:=R rfl
lemma OR:M 6 27 1 0 15 0 70 1 0 0 5:=R rfl
lemma OS:M 6 27 1 0 15 0 70 1 0 0 6:=R rfl
abbrev Fj:=mz 5 14 1
abbrev Fk:=u gC gC
abbrev Fl:=mz 6 13 3
abbrev Fm:=v aD tW
abbrev Fn:=C 6 (a Fl Fl) (s Fm Fm)
lemma OT:M 1 2 2 0 0 0 0 1 0 0 9:=P rfl
abbrev Fo:=b OT (N (V aC))
abbrev OU:=K 8 (K 8 (I 4 (f (f (f (b OO (d (d (f (b OP (b Fa (b Fb (b Fc Fd)))) (N (U (V (c Fe Fe))))) (N (V (U (a Fg Fg))))) (N (V (U (a Fi Fi)))))) OQ) OR) OS) (K 2 (q (d (d (d d4 (N (U (V aA)))) (N (U aA))) (N (V (U eF)))) (N (V (u dN dN)))) (N (V (e (D 2 oY (e u1 bF)) (a Fj Fj)))))) (I 6 (q (d (d Be (N (V (U aK)))) (N (V fQ))) (N (V Fk))) (N (V (U Fn))))) (I 6 (q (d (d Fo (N (V (U aK)))) (N (V fQ))) (N (V Fk))) (N (V (U Fn))))
lemma OV:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma OW:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
abbrev Fp:=d OV OW
abbrev Fq:=b lN Du
abbrev Fr:=my 9 12 4
abbrev n0:=D 1 eN eZ
abbrev Fs:=F 1 n0 n0
abbrev Ft:=x Fs Fs
abbrev Fu:=c (my 3 9 5) pA
abbrev h2:=my 2 9 6
abbrev Fv:=H 3 lC d6
abbrev Fw:=E 3 (c Fu Fu) (o nX (n h2 (n h2 (n h2 Fv))))
abbrev e7:=my 3 7 5
abbrev Fx:=g cJ (g cJ (c cJ jJ))
abbrev Fy:=g cJ Fx
abbrev Fz:=l (n e7 (n e7 lM)) (a Fy Fy)
abbrev FA:=C 6 (o Fw Fw) (E 3 Fz Fz)
abbrev FB:=my 2 5 2
abbrev FC:=mz 2 6 2
abbrev FD:=g aP DX
abbrev FE:=j eZ (a hX hX)
abbrev FF:=A 1 FE FE
abbrev FG:=A 4 y7 (x FF FF)
abbrev FH:=c (D 2 gK (F 1 dN dN)) Fx
abbrev FI:=x FH FH
abbrev FJ:=C 4 FI FI
lemma Rk:M 20 27 16 80 78 0 130 1 0 0 0:=K 28 (I 32 OU (K 24 (w (d (d (b (b c4 Fp) (b gX (b v7 Fq))) (N (U (V (U Cj))))) (N (U (V (U (a Fr Fr)))))) (N (V (U (E 4 Ft Ft))))) (N (V (U (B 12 FA FA)))))) (J 16 (w (I 3 (b (b (d (K 1 Es Bi) (N (U (c FB FB)))) (N (V (g FC (g FC aU))))) (N (U (V (U (m FD FD)))))) (N (U (V (U (o dF (o eE (o eE zQ)))))))) (N (U (V (U (C 4 FG FG)))))) (N (U (V (U (F 8 FJ FJ))))))
abbrev FK:=l aN m0
abbrev FL:=h (k aH cA) Ee
abbrev h3:=c (my 2 5 4) eG
abbrev FM:=e (h h3 h3) l5
abbrev FN:=a FM FM
abbrev FO:=c cO aQ
abbrev FP:=g k1 (a (mz 6 10 5) (j FO FO))
abbrev FQ:=a FP FP
lemma Rl:M 20 8 16 0 56 80 49 1 0 2 0:=b (b (b kF (N (a (e FK FK) (h FL FL)))) (N (c FN FN))) (N (U (h FQ FQ)))
abbrev FR:=e k9 k9
abbrev n1:=a FR FR
lemma Rm:M 20 8 16 0 40 80 69 1 0 2 0:=b (b uT (N (c n1 n1))) (N (U zM))
lemma O0:M 1 3 3 0 4 0 1 1 2 0 0:=P rfl
lemma O1:M 1 3 3 0 4 0 1 1 3 0 0:=P rfl
lemma O2:M 1 3 3 0 4 0 1 1 4 0 0:=P rfl
lemma O3:M 1 3 3 0 4 1 0 1 6 0 0:=P rfl
lemma O4:M 1 2 2 0 2 0 0 1 8 0 0:=P rfl
lemma O5:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
abbrev FS:=b O4 O5
abbrev FT:=my 3 16 15
abbrev n2:=a (mz 3 14 3) (my 3 14 14)
abbrev FU:=c n2 n2
abbrev FV:=my 3 14 10
abbrev n3:=mz 7 11 2
abbrev FW:=a n3 (a n3 n3)
abbrev aV:=my 13 27 17
abbrev e8:=e (s cA cK) bR
abbrev Pb:=A 13 aV (A 13 aV (A 13 aV (A 13 aV (A 13 aV (A 13 aV (A 13 aV (A 13 aV (A 13 aV (F 7 (A 6 (my 6 27 17) (F 3 e8 e8)) (A 7 (my 7 27 17) (e (H 7 cD Aq) (i aE (j bR tR)))))))))))))
lemma Rn:M 16 27 16 16 142 0 231 1 2 0 0:=K 13 (J 3 (d (d (b (b O0 (b O1 (b O2 (b xI (b O3 xJ))))) (b (d (f FS (N (U (V (U aC))))) (N (U f8))) (b xK (b xL (b xM (b xN (b Dt xP))))))) (N (U (V (a FT FT))))) (N (U (V (U (i bJ (j FU FU))))))) (N (U (V (U (h (n FV (t FV (t (my 3 14 8) (e b7 aQ)))) (h FW FW))))))) (N (V (U (D 13 aV (D 13 aV (B 13 (a aV aV) Pb))))))
abbrev FX:=my 2 8 0
abbrev FY:=mz 7 8 1
abbrev FZ:=h (n (p aY (c FX FX)) (e nI tX)) (h gT (a FY FY))
abbrev F0:=D 6 e8 (t e8 e8)
abbrev n4:=my 10 27 10
abbrev F1:=a n4 (a n4 n4)
abbrev F2:=j (A 9 F0 F0) (a F1 F1)
lemma Ro:M 16 27 16 48 110 0 149 1 2 0 0:=K 36 (J 6 (z (d nZ (N (U (V (e hK hK))))) (N (U (V (U lQ))))) (N (U (V (U (o FZ FZ)))))) (N (V (U (A 18 F2 F2))))
lemma Pc:M 2 9 1 0 0 0 8 1 0 0 0:=R rfl
lemma Pd:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
lemma Pe:M 1 4 4 0 8 0 0 1 0 9 0:=P rfl
lemma Pg:M 1 7 2 0 0 0 0 1 0 13 0:=P rfl
lemma Pj:M 1 2 2 0 2 0 0 1 6 0 0:=P rfl
lemma Pk:M 1 2 2 0 2 0 0 1 7 0 0:=P rfl
abbrev F3:=r b3 b3
abbrev F4:=a bK bK
abbrev F5:=Z 4 0 0 (U (V (U bK))) (V (c F4 F4))
abbrev e9:=i b0 (X 6 0 0 (V dB) dB)
abbrev F6:=h e9 e9
abbrev F7:=k (i bB fM) F6
abbrev F8:=A 1 F7 F7
lemma Pl:M 3 2 1 0 0 0 3 1 12 0 0:=R rfl
lemma Pm:M 3 2 1 0 0 0 3 1 12 0 1:=R rfl
abbrev F9:=b Fp (f Pl Pm)
abbrev n5:=E 1 fC fC
abbrev Ga:=o (mz 5 6 3) (n j1 g1)
abbrev Gb:=g bS hM
abbrev Gc:=m Gb Gb
abbrev Gd:=e Gc Gc
lemma Po:M 1 2 2 0 0 0 0 1 0 0 6:=P rfl
lemma Pp:M 1 2 2 0 0 0 0 1 0 0 8:=P rfl
lemma Pq:M 1 4 4 0 4 0 1 1 0 0 10:=P rfl
abbrev Ge:=p bE aM
abbrev fA:=e bU bU
abbrev Gf:=n (my 2 20 15) (e Am aQ)
abbrev Gg:=t Gf Gf
abbrev Gh:=D 12 (e (k eH c0) (g bA fA)) (F 6 Gg Gg)
abbrev Gi:=o eW (X 3 0 3 eW (V Dv))
abbrev Gj:=o hG (v bC (v bC Gi))
abbrev Gk:=m lI lI
abbrev Gl:=E 6 (t Gj Gj) (B 6 (h Gk Gk) (A 6 hG (H 3 Ek Gi)))
lemma Ps:M 1 3 2 0 2 0 0 1 0 0 14:=P rfl
abbrev n6:=h cP cP
abbrev Gm:=mz 9 14 4
lemma Rp:M 22 20 16 82 19 0 120 1 0 0 0:=K 3 (K 59 (I 12 (I 8 (d (f Pc (d iA (d oW (f Pd (N (V dQ)))))) (d (b Pe (N (mz 4 4 2))) (f (b Pg (N (V (my 2 7 7)))) (N (V aI))))) (z (d (z (f (b Fa (b Fb (b Fc (b Fd (b Pj (b Pk FS)))))) (N (U (V (U cG))))) (N (U (V (x F3 F3))))) (N (U (V (U (m F5 F5)))))) (N (V (U (x F8 F8)))))) (d (J 6 (z (K 2 (b F9 o9) (N (U (V (S 1 cN cN))))) (N (U (V (C 2 n5 n5))))) (N (U (V (U (s Ga Ga)))))) (N (U (V (U (j Gd Gd))))))) (I 24 (I 26 (J 5 (q (q (f v4 (f (d (d (b Po (N (V aC))) (N (U (V aA)))) (N (U aA))) (f (d (d (b Pp (N (V aC))) (N (U (V aA)))) (N (U aA))) (b Pq (N (V bK)))))) (N (p fH eB))) (N (F 1 Ge Ge))) (N (V (D 5 g3 (G 4 e4 (y nV nV)))))) (N (V (A 13 Gh Gh)))) (N (V (U (B 12 Gl Gl)))))) (b (I 3 (d (d (b Ps (N (V b4))) (N (V dQ))) (N (V cF))) (N (V (U (e (E 3 a7 y2) (g bA n6)))))) (N (V (U (h (a Gm Gm) yZ)))))
abbrev Gn:=my 5 6 5
abbrev Go:=m cB cB
abbrev Gp:=g nA (h Go Go)
abbrev Gq:=c Gp Gp
abbrev Gr:=a e6 Eu
abbrev Gs:=e Gr Gr
abbrev Gt:=c mV (c Gs Gs)
lemma Rq:M 22 8 16 0 56 82 57 1 0 2 0:=f (b (b (f (b q1 (N (V (h e0 e0)))) (N (V (U nO)))) (N (V (m (j jZ jZ) (c Gn (i e6 (a dP (a dP o5)))))))) (N (U (V (U (h k6 k6)))))) (N (U (V (e (g (g bA (h mB mB)) (Z 40 0 0 (U (V (U Gq))) (V (U Gq)))) (m Gt Gt)))))
abbrev Gu:=a nE nE
lemma Rr:M 22 8 16 0 40 82 79 1 0 2 0:=b (b (b d8 (N gV)) (N mE)) (N (U (a Gu Gu)))
lemma Pt:M 2 2 1 0 0 0 1 1 0 0 0:=R rfl
lemma Pu:M 2 2 1 0 0 0 1 1 0 0 1:=R rfl
lemma Pv:M 24 1 2 0 0 4 21 1 0 2 0:=Q rfl
lemma Pw:M 24 3 1 0 0 10 40 1 0 0 2:=R rfl
lemma Px:M 24 3 1 0 0 10 40 1 0 0 3:=R rfl
lemma Py:M 1 6 4 0 12 0 0 1 0 3 0:=P rfl
abbrev n7:=a eJ eJ
abbrev Gv:=l c9 (a d0 d0)
lemma Pz:M 1 12 2 0 0 0 0 1 0 9 0:=P rfl
abbrev Gw:=t cL yB
abbrev Gx:=e lJ lJ
abbrev Gy:=c Gx Gx
abbrev Gz:=o x4 (o g7 (k d9 k4))
lemma PB:M 1 3 9 0 9 0 0 1 0 0 4:=P rfl
abbrev GA:=c gE t2
abbrev GB:=my 9 11 7
abbrev n8:=a (mz 3 8 3) (my 3 8 8)
abbrev GC:=mz 6 9 5
abbrev n9:=a gO gO
abbrev GD:=t cU (H 3 aH Dq)
abbrev GF:=n cU (n cU (n cU GD))
abbrev GG:=H 5 hJ pR
abbrev GH:=i bU (a e6 (l lK e9))
abbrev GI:=h nR nR
abbrev GJ:=c GG (a GI GI)
abbrev GK:=e (l dU bV) (i aF eO)
abbrev GM:=my 6 14 8
abbrev GN:=o (my 6 7 4) (l g1 (c nG nG))
lemma PG:M 4 4 1 0 1 0 10 1 0 0 13:=R rfl
lemma PH:M 4 4 1 0 1 0 10 1 0 0 14:=R rfl
lemma PI:M 4 4 1 0 0 1 10 1 0 0 15:=R rfl
abbrev oA:=my 9 11 4
abbrev GO:=A 6 (my 6 21 14) (F 3 hQ hQ)
lemma Rs:M 24 21 16 84 32 0 139 1 0 0 0:=K 15 (K 45 (J 12 (J 12 (f (f (d (b (b (f Pt Pu) (b bH (b c2 (b eM c4)))) (b (b gA gX) A9)) Pv) Pw) Px) (I 6 (I 6 (b Py (N (V (U n7)))) (N (U (V (U (t mO mO)))))) (N (U (V (U (s Gv Gv))))))) (I 6 (b (I 6 (f (b Pz (N (V (my 2 12 12)))) (N (V i0))) (N (V (s Gw Gw)))) (N (V (U Gy)))) (N (V (U (E 3 Gz Gz)))))) (I 33 (I 9 (J 3 (d (b PB (N (U tP))) (N (c GA (i (c b5 jU) (c iW iW))))) (N (V (o GB (o GB (j (e b6 n8) eP)))))) (N (V (C 6 (m (a (h dV eA) (a GC gO)) (a GC n9)) (D 6 (a kL eP) (t GF GF)))))) (N (V (U (E 18 (A 10 (W (my 10 14 8) (h (D 5 d3 (D 5 d3 GG)) (h GH GH))) (E 5 GJ GJ)) (B 9 (D 7 (A 1 GK GK) (B 7 (g eQ (e bF bF)) y1)) (B 6 (o GM (o GM (k cM kP))) (s GN GN))))))))) (I 12 (J 3 (d (b (f PG (f PH PI)) (N (U (V (U (a (my 4 8 2) eC)))))) (N (U (V (U (k k5 (a gG (a gG gG)))))))) (N (U (V (U (h GD (a oA (a oA oA)))))))) (N (V (U (F 6 GO GO)))))
lemma Rt:M 24 8 16 0 56 84 65 1 0 2 0:=b (b Bz (N eT)) (N (U BF))
abbrev GP:=a hE hE
abbrev GQ:=m dC dC
abbrev GR:=l (m GQ GQ) (a mA mA)
abbrev GS:=m GR GR
lemma Ru:M 24 8 16 0 40 84 89 1 0 2 0:=b (b (b BG (N GP)) (N (e GS GS))) (N (U BQ))
abbrev GU:=r hU hU
abbrev GV:=u bF (i a0 jM)
abbrev GW:=r GV GV
lemma PL:M 3 1 2 0 0 3 0 1 16 0 0:=Q rfl
lemma PM:M 3 1 2 0 0 3 0 1 16 1 0:=Q rfl
lemma PN:M 2 1 2 0 0 2 0 1 19 0 0:=Q rfl
lemma PO:M 2 1 2 0 0 2 0 1 19 1 0:=Q rfl
lemma PP:M 2 1 2 0 0 2 0 1 21 0 0:=Q rfl
lemma PQ:M 2 1 2 0 0 2 0 1 21 1 0:=Q rfl
lemma PR:M 3 2 1 0 0 0 3 1 23 0 0:=R rfl
lemma PS:M 3 2 1 0 0 0 3 1 23 0 1:=R rfl
abbrev GX:=u bV (i a0 m3)
abbrev oB:=F 1 GX GX
abbrev GY:=my 5 6 1
abbrev GZ:=e (r dR (c bX aD)) bL
abbrev G0:=C 2 (k (a GY GY) (j fA fA)) (F 1 GZ GZ)
abbrev G1:=e (l r3 F6) (j dM dM)
abbrev G2:=A 1 G1 G1
abbrev G3:=my 6 15 10
abbrev G4:=o G3 (o G3 (e nI mK))
abbrev G5:=B 6 (T G2 G2) (t G4 G4)
lemma Rv:M 26 30 16 86 85 0 257 1 0 0 0:=K 62 (I 11 (I 5 (I 8 Cf (z (z (d (f (b bH (b c2 (b eM kN))) (N (U (V iB)))) (N (U (V (U B9))))) (N (U (V (U (T GU GU)))))) (N (V (U (T GW GW)))))) Ch) (K 4 (z (q (d (I 1 (d (b eD (d PL PM)) (N (U (V (U eG))))) (J 1 (b (d PN PO) (b (d PP PQ) (f PR PS))) (N (U (V dN))))) (N (U (V (e u0 aI))))) (N (U (V (U oB))))) (N (V (U (x oB oB))))) (N (V (U (y G0 G0)))))) (I 35 (I 20 Cv (N (V (C 10 G5 G5)))) (N (V (U CG))))
abbrev G6:=e gU gU
abbrev G7:=k jD (g b9 (h eI eI))
abbrev G8:=a G7 G7
abbrev G9:=my 13 16 13
abbrev Ha:=g a9 cR
abbrev Hb:=g a9 (g a9 (g a9 Ha))
abbrev oC:=k Ha (l a9 (j Hb Hb))
abbrev oD:=a oC oC
lemma Rw:M 26 8 16 0 56 86 73 1 0 2 0:=b (b (b By (N (a G6 G6))) (N (c G8 G8))) (N (U (a G9 (a oC (a G9 oD)))))
abbrev Hc:=g (my 4 16 11) n1
lemma Rx:M 26 8 16 0 40 86 99 1 0 2 0:=b (b (b (f (f m8 (N (V (i a1 bF)))) (N kI)) (N GP)) (N (c Hc Hc))) (N (U (a oD oD)))
lemma PU:M 2 23 1 0 0 0 22 1 0 0 0:=R rfl
lemma PV:M 2 23 1 0 0 0 22 1 0 0 1:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma PW:M 1 23 8 0 88 0 10 1 0 0 2:=P rfl
abbrev Hd:=mz 6 6 6
abbrev He:=D 2 mW (k g9 (X 0 0 0 Hd (V Hd)))
abbrev Hf:=g aD a5
abbrev Hg:=e hA Hf
abbrev Hh:=r Hg Hg
abbrev Hi:=T Hh Hh
abbrev Hj:=e (s lC cK) sI
abbrev Hk:=t Hj Hj
abbrev Hl:=D 12 (my 3 23 14) (F 6 Hk Hk)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma PZ:M 1 23 10 0 88 0 14 1 11 0 0:=P rfl
lemma P0:M 1 2 3 0 0 0 0 1 0 0 10:=P rfl
abbrev Hm:=A 1 dD dD
abbrev Hn:=T Hm Hm
abbrev oE:=G 8 dD (E 4 Hn Hn)
abbrev Ho:=h hM hM
abbrev Hp:=e Ho Ho
abbrev Hq:=A 7 (my 7 23 14) (C 7 gT (H 7 aI (H 7 aI (H 7 aI (H 7 aI l6)))))
lemma P2:M 1 2 3 0 0 0 0 1 0 0 13:=P rfl
lemma Ry:M 12 23 16 72 58 0 6 1 0 0 0:=K 16 (K 16 (b (I 40 (f PU (f PV (b PW (N (V (my 8 23 12)))))) (K 24 (w (z (K 4 (d (b f1 (b dO (b eM jP))) (N (U (V (U (p aK eB)))))) (N (U (V (U mQ))))) (N (U (V (U (A 2 He He)))))) (N (V (U (E 4 Hi Hi))))) (N (V (U (A 12 Hl Hl)))))) PZ) (I 7 (d (J 9 (b P0 (N (U (V bQ)))) (N (V (U oE)))) (N (V (U Hp)))) (N (V (U Hq))))) (I 7 (d (J 9 (b P2 (N (U (V bQ)))) (N (V (U oE)))) (N (V (U Hp)))) (N (V (U Hq))))
abbrev Hr:=g dJ m1
lemma Rz:M 12 8 16 0 56 72 17 1 0 2 0:=b (b (f xA (N (g iC g6))) (N (a Hr Hr))) (N (h e3 e3))
abbrev Hs:=mz 5 8 3
abbrev Ht:=g fK z6
abbrev Hu:=a Ht Ht
lemma RA:M 12 8 16 0 40 72 29 1 0 2 0:=b (f (f (b jF (N (V (U (a Hs Hs))))) (N (V (U (m Hu Hu))))) (N (c n9 n9))) (N BM)
abbrev Hv:=i aL jJ
abbrev Hw:=mz 5 16 3
abbrev Hx:=a hF hF
abbrev oF:=mz 7 11 1
abbrev h4:=my 3 12 6
abbrev h5:=my 9 23 14
abbrev Hy:=a h5 (a h5 h5)
abbrev bT:=my 9 23 10
abbrev oG:=mz 9 15 3
abbrev Hz:=D 9 (a bT bT) (D 9 bT (B 9 bT (A 9 bT (A 9 bT (A 9 bT (A 9 bT (A 9 bT (k (D 9 eL oE) (a oG (a oG oG))))))))))
lemma RB:M 16 23 16 16 114 0 199 1 2 0 0:=K 12 (q (d (f (q vK (N (U (V (U (u Hv Hv)))))) (N (U (V (U (a Hw Hw)))))) (N (U (V (U (e Hx Hx)))))) (N (U (V (U jO))))) (N (V (U (B 9 (g (s (a oF (a oF oF)) (n h4 (n h4 (n h4 (n h4 (p Aa fN)))))) (a h5 (a Hy Hy))) Hz))))
abbrev HA:=e Hf f0
abbrev oH:=g a1 fM
abbrev HB:=c (g bX nT) (h oH oH)
abbrev HC:=E 1 HB HB
abbrev oI:=L 3 aM d9
abbrev oJ:=n e7 (t e7 (o e7 kE))
abbrev oK:=my 3 12 7
abbrev HD:=n oK (n oK (n oK (e dY (c bJ bJ))))
abbrev oL:=o HD HD
lemma RC:M 16 23 16 48 82 0 125 1 2 0 0:=K 36 (J 6 (z (d nZ (N (U (V (c HA HA))))) (N (U (V (U (C 2 HC HC)))))) (N (U (V (U (E 6 (c (e (a c0 c0) (c bC bC)) (c fR (c iY iY))) (A 6 (j wM (h En k4)) (E 3 oI oI)))))))) (N (V (U (B 9 (H 12 (B 6 (E 3 (t oJ oJ) (c oJ (a lL x9))) oL) (O 6 oL oL)) Hz))))
lemma P3:M 1 2 2 0 0 0 0 1 0 10 0:=P rfl
lemma P4:M 1 2 2 0 0 0 0 1 0 12 0:=P rfl
lemma P5:M 1 2 4 0 4 0 0 1 0 14 0:=P rfl
lemma P6:M 1 2 2 0 0 0 0 1 0 16 0:=P rfl
lemma P7:M 1 2 4 0 4 0 0 1 0 18 0:=P rfl
lemma P8:M 1 3 3 0 3 0 0 1 0 20 0:=P rfl
lemma P9:M 1 9 3 0 9 0 0 1 0 23 0:=P rfl
abbrev HF:=my 8 12 3
abbrev HG:=l cN j7
abbrev HH:=E 1 HG HG
abbrev HI:=my 12 32 16
lemma Qa:M 1 3 3 0 3 0 0 1 0 0 6:=P rfl
lemma Qb:M 1 2 2 0 0 0 0 1 0 0 11:=P rfl
lemma Qc:M 1 3 3 0 3 0 0 1 0 0 13:=P rfl
abbrev HJ:=h (r a1 a0) aX
abbrev HK:=h lE lE
abbrev HL:=j c7 c7
abbrev HN:=a (e oI (h HL HL)) (e (a nH nH) cI)
abbrev HO:=a (j (r e4 e4) (a gI gI)) DZ
abbrev HQ:=x HO HO
abbrev HR:=my 3 32 13
abbrev HS:=my 6 9 9
abbrev HT:=my 6 16 8
abbrev HU:=a HT HT
abbrev HV:=a (j (e (s gJ (v aB uK)) (a (mz 3 16 3) (my 3 16 16))) (a HR HR)) (e (e bP (a HS HS)) HU)
abbrev HW:=F 3 HV HV
lemma Qf:M 2 2 1 0 0 0 2 1 24 0 0:=R rfl
lemma Qg:M 2 2 1 0 0 0 2 1 24 0 1:=R rfl
lemma Qh:M 2 2 1 0 0 0 2 1 26 0 0:=R rfl
lemma Qi:M 2 2 1 0 0 0 2 1 26 0 1:=R rfl
lemma Qj:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma Qk:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
abbrev HX:=j (k b2 hH) eO
abbrev HY:=h gC (l j6 cC)
abbrev HZ:=e (i a0 EC) hS
abbrev H0:=A 1 HZ HZ
abbrev H1:=g (p mG fZ) Ex
abbrev H2:=A 1 H1 H1
abbrev H3:=C 4 (T H0 H0) (x H2 H2)
abbrev H4:=e bJ bJ
abbrev H5:=e (e kE DH) H4
abbrev H6:=n (my 2 32 25) H5
abbrev H7:=e aX aX
abbrev H8:=my 3 32 10
abbrev H9:=my 6 7 5
abbrev Ia:=F 3 (t H6 H6) (a (j (e (e eV n8) (e H7 H7)) (a H8 H8)) (e (e (a H9 H9) cI) HU))
abbrev Ib:=A 9 Ia Ia
lemma RD:M 30 32 16 90 95 0 345 1 0 0 0:=I 56 (K 28 (I 6 (d (d (d (f Er Ce) kS) (d CH (d (f (b P3 (N aC)) (N (U aK))) (d (f (b P4 (N aC)) (N (U aK))) (b P5 (N aO)))))) (d (d (f (b P6 (N aC)) (N (U aK))) (d (b P7 (N aO)) (f (b P8 (N aG)) (N (V (U b4)))))) (f (b P9 (N (V c5))) (N (V (U h2)))))) (f (z (d (q (b A0 (b jL (b cQ Cg))) (N (U (V (U (g (u cN cN) fR)))))) (N (U (V (U (a HF HF)))))) (N (V (U (x HH HH))))) (N (V (U (a HI HI)))))) (I 12 (w (I 6 (d (q (f (d (f v3 (b Qa (N (V aG)))) (N (U iK))) (d (f (d Fo (N (U (V aA)))) (f (d (b Qb (N (V aC))) (N (U (V aA)))) (b Qc (N (V aG))))) (N (U eN)))) (N (u HJ HJ))) (N (h HK HK))) (N (V (F 3 HN HN)))) (N (V (E 4 HQ HQ)))) (N (V (A 6 HW HW))))) (K 36 (K 16 (q (q (d (b (b eD Fq) (b A8 (b Ci (b (f Qf Qg) (b (f Qh Qi) (d Qj Qk)))))) (N (U (V (U (e d2 d2)))))) (N (U (V (U (u HX HX)))))) (N (U (V (U (j (u HY HY) (h k3 k3))))))) (N (V (U (F 8 H3 H3))))) (N (V (U (B 18 Ib Ib)))))
abbrev Ic:=c e9 e9
abbrev Ie:=a n6 n6
abbrev If:=g bG nD
abbrev Ig:=i bG (h If If)
abbrev Ih:=a Ig Ig
abbrev h6:=mz 8 15 5
abbrev Ii:=mz 2 15 1
abbrev Ij:=a h6 (a h6 (g Ii (g Ii (j e2 (j e2 e2)))))
abbrev Ik:=a h6 (a h6 Ij)
lemma RE:M 30 8 16 0 56 90 89 1 0 2 0:=b (f (b (b (f lY (N (V bJ))) (N (V (h Ic Ic)))) (N (U (V (U (c Ie Ie)))))) (N (U (V (a Ih Ih))))) (N (U (l Ij (c Ik Ik))))
abbrev Il:=a rC (i oH (c aU (c (my 2 6 5) gB)))
abbrev oM:=c Il Il
abbrev Im:=mz 5 14 2
abbrev Io:=g eQ n2
abbrev Ip:=g Io (c Io (e (a bF bF) (c hT hT)))
lemma RF:M 30 8 16 0 40 90 119 1 0 2 0:=f (b (b (b m8 (N (V (U h1)))) (N (U (V (U oM))))) (N (U (V (U (e oM oM)))))) (N (U (V (e (g (j bR (a Im Im)) (g (g hV (g hV (c hV lX))) (c Ip Ip))) (c eT eT)))))
abbrev oN:=mz 4 11 1
abbrev Iq:=a oN (a oN oN)
abbrev Ir:=c Iq Iq
lemma RG:M 16 32 16 16 169 0 279 1 2 0 0:=w (w (d (f (b EO (d (f yH (N (U (V yV)))) (N (U (V (j i1 i1)))))) (N (U (V (h (g e5 (c nP nP)) (h Ir Ir)))))) (N (U f4))) (N (U nC))) (N (U Eb))
abbrev Is:=mz 7 10 1
abbrev It:=e (h cM kM) mK
abbrev Iu:=my 5 32 7
abbrev Iv:=F 5 (s It It) (j (n (u h0 h0) H5) (a Iu Iu))
abbrev oO:=my 5 32 18
abbrev oP:=my 5 32 15
abbrev Iw:=a oP (a oP oP)
abbrev Ix:=my 10 16 9
abbrev oQ:=c fA fA
abbrev oR:=my 5 16 7
abbrev Iy:=a oR oR
abbrev Iz:=c oR (a Iy Iy)
abbrev IA:=a (W Ix (W Ix (h (F 5 oQ (H 3 jT lM)) (j oQ oQ)))) (j Iz Iz)
lemma RH:M 16 32 16 48 137 0 187 1 2 0 0:=K 15 (K 22 (w (d (J 3 sC (N (U (V (U (e (k b7 hI) p1)))))) (N (U (V (U (h (a Is Is) AT)))))) (N (V (U (E 4 jR jR))))) (N (V (U (A 11 Iv Iv))))) (N (V (U (D 10 (c (B 5 (my 5 32 20) (B 5 oO (W oO (W oO (e (H 5 a4 (H 5 a3 lT)) (g (my 2 18 18) (g (mz 2 18 2) (k aH H4)))))))) (c Iw Iw)) (S 5 IA IA)))))
lemma Qq:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma Qr:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev IB:=mz 4 10 2
abbrev IC:=c n0 (i dS (m aZ aZ))
abbrev ID:=k (a (mr 4 5) (i a1 cB)) (g c5 nF)
abbrev IE:=e aU Al
abbrev oS:=my 9 12 7
abbrev oT:=my 5 13 7
abbrev IF:=my 3 5 1
abbrev IG:=e (g cS (a IF IF)) (g aN hS)
abbrev IH:=A 1 IG IG
abbrev II:=my 6 12 9
abbrev oU:=e (a II II) gS
abbrev IJ:=a bN eJ
abbrev IK:=m IJ IJ
abbrev IL:=my 4 5 2
abbrev IM:=h A1 (a IL IL)
abbrev IN:=D 21 oU (D 21 oU (D 21 oU (B 15 (C 6 (a g7 g7) (C 6 u7 Ap)) (C 15 (e IK IK) (H 9 (B 6 bN (B 6 g8 qZ)) (O 4 (W bN (t g9 (Z 0 0 3 (U (V (U aG))) uD))) (A 2 IM IM)))))))
abbrev IP:=i bE f5
abbrev h7:=mz 9 9 3
abbrev IQ:=F 3 (C 2 Gy (H 2 (m gF gF) (O 2 (h dI dI) (r IP IP)))) (s (l GA (X 54 0 0 (V h7) (a h7 (a h7 h7)))) (h (i Bm w0) (c (g eK AE) (Z 4 0 0 (U (V (U bK))) (c eC eC)))))
abbrev h8:=my 3 15 5
abbrev h9:=mz 3 15 1
abbrev IR:=g (a h8 h8) (c h9 (a h9 h9))
abbrev IT:=mz 13 15 6
abbrev oV:=c h8 (a h9 h8)
lemma RI:M 32 25 16 92 52 0 279 1 0 0 0:=K 73 (I 11 (I 4 (I 4 tC (f (z (d (b l1 (d Qq Qr)) (N (V (U (a IB IB))))) (N (V (U (T gM gM))))) (N (V (U (my 4 25 16)))))) (q (q (f (d (b zN (b c4 F9)) (N (U (V (U (e h3 h3)))))) (N (U (V (U (mz 5 10 3)))))) (N (U (V (U (E 1 IC IC)))))) (N (V (U (F 1 ID ID)))))) tT) (I 20 (I 42 (J 6 (I 3 (d (q tU (N (U gM))) (N (j IE IE))) (N (h (e c3 (c hH hH)) (a oS (a oS oS))))) (N (L 4 (c (H 2 cP (D 2 (my 2 8 7) (u eH eH))) (a oT (a oT oT))) (T IH IH)))) (N (V (A 21 IN IN)))) (N (V (U (A 15 IQ (A 10 IQ (E 5 (j (e (G 5 bN (L 5 bN (W Gn (G 5 eR (L 5 eR Ah))))) (m n7 n7)) (c IR IR)) (W IT (W IT (F 5 (c oV oV) (D 5 oV (s n5 (o (mz 4 9 3) Fv)))))))))))))
abbrev IU:=a xD (g aN n8)
abbrev IV:=c IU IU
abbrev IW:=e IV IV
abbrev IX:=e l7 (X 2 0 0 (V dH) dH)
abbrev IY:=j IX IX
abbrev IZ:=a IY IY
abbrev I0:=e IZ IZ
lemma RJ:M 32 8 16 0 56 92 97 1 0 2 0:=b (b uR (N (U (c IW IW)))) (N (U (V (j I0 I0))))
abbrev I1:=c h1 h1
abbrev I2:=e I1 I1
lemma RK:M 32 8 16 0 40 92 129 1 0 2 0:=b (b uU (N (U (c I2 I2)))) (N (U jY))


theorem initial0 : SwapGrowth.M 16 24 46 122 433 0 7 := by
  suffices p : Masked.Aug Masked.firstMask 46 24 16 122 7 0 433 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Qx

theorem side0 : SwapGrowth.J 16 8 46 0 145 122 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 46 8 16 0 56 122 145 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Qy

theorem specialSide0 : SwapGrowth.J 16 8 46 0 191 122 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 46 8 16 0 40 122 191 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Qz

theorem strip0 : SwapGrowth.L 16 24 16 16 215 0 113 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 24 16 16 113 0 215 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QA

theorem specialStrip0 : SwapGrowth.L 16 24 16 48 139 0 81 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 24 16 48 81 0 139 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QB

theorem tile0 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide0 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip0 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth0 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial1 : SwapGrowth.M 16 25 32 108 240 0 36 := by
  suffices p : Masked.Aug Masked.firstMask 32 25 16 108 36 0 240 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QG

theorem side1 : SwapGrowth.J 16 8 32 0 89 108 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 32 8 16 0 56 108 89 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QH

theorem specialSide1 : SwapGrowth.J 16 8 32 0 121 108 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 32 8 16 0 40 108 121 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QI

theorem strip1 : SwapGrowth.L 16 25 16 16 215 0 128 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 16 16 128 0 215 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QJ

theorem specialStrip1 : SwapGrowth.L 16 25 16 48 137 0 96 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 16 48 96 0 137 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QK

theorem tile1 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide1 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip1 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth1 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial2 : SwapGrowth.M 16 26 18 94 65 0 49 := by
  suffices p : Masked.Aug Masked.firstMask 18 26 16 94 49 0 65 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QL

theorem side2 : SwapGrowth.J 16 8 18 0 33 94 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 8 16 0 56 94 33 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QM

theorem specialSide2 : SwapGrowth.J 16 8 18 0 51 94 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 8 16 0 40 94 51 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QN

theorem strip2 : SwapGrowth.L 16 26 16 16 231 0 127 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 26 16 16 127 0 231 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QO

theorem specialStrip2 : SwapGrowth.L 16 26 16 48 151 0 95 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 26 16 48 95 0 151 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QP

theorem tile2 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide2 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip2 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth2 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial3 : SwapGrowth.M 16 19 20 96 48 0 6 := by
  suffices p : Masked.Aug Masked.firstMask 20 19 16 96 6 0 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QQ

theorem side3 : SwapGrowth.J 16 8 20 0 41 96 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 20 8 16 0 56 96 41 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QR

theorem specialSide3 : SwapGrowth.J 16 8 20 0 61 96 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 20 8 16 0 40 96 61 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QS

theorem strip3 : SwapGrowth.L 16 19 16 16 167 0 86 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 19 16 16 86 0 167 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QT

theorem specialStrip3 : SwapGrowth.L 16 19 16 48 101 0 54 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 19 16 48 54 0 101 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QU

theorem tile3 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide3 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip3 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth3 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial4 : SwapGrowth.M 16 20 22 98 86 0 3 := by
  suffices p : Masked.Aug Masked.firstMask 22 20 16 98 3 0 86 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QV

theorem side4 : SwapGrowth.J 16 8 22 0 49 98 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 22 8 16 0 56 98 49 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QW

theorem specialSide4 : SwapGrowth.J 16 8 22 0 71 98 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 22 8 16 0 40 98 71 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QX

theorem strip4 : SwapGrowth.L 16 20 16 16 183 0 85 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 16 16 85 0 183 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QY

theorem specialStrip4 : SwapGrowth.L 16 20 16 48 115 0 53 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 16 48 53 0 115 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QZ

theorem tile4 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide4 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip4 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth4 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial5 : SwapGrowth.M 16 21 24 100 104 0 16 := by
  suffices p : Masked.Aug Masked.firstMask 24 21 16 100 16 0 104 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q0

theorem side5 : SwapGrowth.J 16 8 24 0 57 100 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 24 8 16 0 56 100 57 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q1

theorem specialSide5 : SwapGrowth.J 16 8 24 0 81 100 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 24 8 16 0 40 100 81 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q2

theorem strip5 : SwapGrowth.L 16 21 16 16 183 0 100 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 21 16 16 100 0 183 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q3

theorem specialStrip5 : SwapGrowth.L 16 21 16 48 113 0 68 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 21 16 48 68 0 113 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q4

theorem tile5 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide5 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip5 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth5 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial6 : SwapGrowth.M 16 30 26 102 213 0 69 := by
  suffices p : Masked.Aug Masked.firstMask 26 30 16 102 69 0 213 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q5

theorem side6 : SwapGrowth.J 16 8 26 0 65 102 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 26 8 16 0 56 102 65 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q6

theorem specialSide6 : SwapGrowth.J 16 8 26 0 91 102 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 26 8 16 0 40 102 91 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q7

theorem strip6 : SwapGrowth.L 16 30 16 16 263 0 155 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 16 16 155 0 263 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q8

theorem specialStrip6 : SwapGrowth.L 16 30 16 48 175 0 123 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 16 48 123 0 175 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q9

theorem tile6 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide6 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip6 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth6 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial7 : SwapGrowth.M 16 31 28 104 241 0 82 := by
  suffices p : Masked.Aug Masked.firstMask 28 31 16 104 82 0 241 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ra

theorem side7 : SwapGrowth.J 16 8 28 0 73 104 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 28 8 16 0 56 104 73 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rb

theorem specialSide7 : SwapGrowth.J 16 8 28 0 101 104 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 28 8 16 0 40 104 101 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rc

theorem strip7 : SwapGrowth.L 16 31 16 16 263 0 170 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 31 16 16 170 0 263 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rd

theorem specialStrip7 : SwapGrowth.L 16 31 16 48 173 0 138 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 31 16 48 138 0 173 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Re

theorem tile7 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide7 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip7 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth7 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial8 : SwapGrowth.M 16 18 18 78 64 0 9 := by
  suffices p : Masked.Aug Masked.firstMask 18 18 16 78 9 0 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rf

theorem side8 : SwapGrowth.J 16 8 18 0 41 78 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 8 16 0 56 78 41 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rg

theorem specialSide8 : SwapGrowth.J 16 8 18 0 59 78 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 8 16 0 40 78 59 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rh

theorem strip8 : SwapGrowth.L 16 18 16 16 167 0 71 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 18 16 16 71 0 167 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ri

theorem specialStrip8 : SwapGrowth.L 16 18 16 48 103 0 39 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 18 16 48 39 0 103 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rj

theorem tile8 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide8 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip8 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth8 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial9 : SwapGrowth.M 16 27 20 80 130 0 78 := by
  suffices p : Masked.Aug Masked.firstMask 20 27 16 80 78 0 130 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rk

theorem side9 : SwapGrowth.J 16 8 20 0 49 80 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 20 8 16 0 56 80 49 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rl

theorem specialSide9 : SwapGrowth.J 16 8 20 0 69 80 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 20 8 16 0 40 80 69 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rm

theorem strip9 : SwapGrowth.L 16 27 16 16 231 0 142 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 27 16 16 142 0 231 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rn

theorem specialStrip9 : SwapGrowth.L 16 27 16 48 149 0 110 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 27 16 48 110 0 149 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ro

theorem tile9 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide9 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip9 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth9 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial10 : SwapGrowth.M 16 20 22 82 120 0 19 := by
  suffices p : Masked.Aug Masked.firstMask 22 20 16 82 19 0 120 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rp

theorem side10 : SwapGrowth.J 16 8 22 0 57 82 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 22 8 16 0 56 82 57 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rq

theorem specialSide10 : SwapGrowth.J 16 8 22 0 79 82 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 22 8 16 0 40 82 79 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rr

theorem strip10 : SwapGrowth.L 16 20 16 16 183 0 85 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 16 16 85 0 183 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QY

theorem specialStrip10 : SwapGrowth.L 16 20 16 48 115 0 53 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 16 48 53 0 115 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QZ

theorem tile10 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide10 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip10 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth10 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial11 : SwapGrowth.M 16 21 24 84 139 0 32 := by
  suffices p : Masked.Aug Masked.firstMask 24 21 16 84 32 0 139 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rs

theorem side11 : SwapGrowth.J 16 8 24 0 65 84 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 24 8 16 0 56 84 65 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rt

theorem specialSide11 : SwapGrowth.J 16 8 24 0 89 84 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 24 8 16 0 40 84 89 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ru

theorem strip11 : SwapGrowth.L 16 21 16 16 183 0 100 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 21 16 16 100 0 183 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q3

theorem specialStrip11 : SwapGrowth.L 16 21 16 48 113 0 68 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 21 16 48 68 0 113 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q4

theorem tile11 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide11 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip11 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth11 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial12 : SwapGrowth.M 16 30 26 86 257 0 85 := by
  suffices p : Masked.Aug Masked.firstMask 26 30 16 86 85 0 257 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rv

theorem side12 : SwapGrowth.J 16 8 26 0 73 86 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 26 8 16 0 56 86 73 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rw

theorem specialSide12 : SwapGrowth.J 16 8 26 0 99 86 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 26 8 16 0 40 86 99 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rx

theorem strip12 : SwapGrowth.L 16 30 16 16 263 0 155 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 16 16 155 0 263 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q8

theorem specialStrip12 : SwapGrowth.L 16 30 16 48 175 0 123 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 16 48 123 0 175 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Q9

theorem tile12 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide12 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip12 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth12 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial13 : SwapGrowth.M 16 23 12 72 6 0 58 := by
  suffices p : Masked.Aug Masked.firstMask 12 23 16 72 58 0 6 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ry

theorem side13 : SwapGrowth.J 16 8 12 0 17 72 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 12 8 16 0 56 72 17 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Rz

theorem specialSide13 : SwapGrowth.J 16 8 12 0 29 72 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 12 8 16 0 40 72 29 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RA

theorem strip13 : SwapGrowth.L 16 23 16 16 199 0 114 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 23 16 16 114 0 199 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RB

theorem specialStrip13 : SwapGrowth.L 16 23 16 48 125 0 82 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 23 16 48 82 0 125 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RC

theorem tile13 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide13 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip13 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth13 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial14 : SwapGrowth.M 16 32 30 90 345 0 95 := by
  suffices p : Masked.Aug Masked.firstMask 30 32 16 90 95 0 345 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RD

theorem side14 : SwapGrowth.J 16 8 30 0 89 90 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 30 8 16 0 56 90 89 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RE

theorem specialSide14 : SwapGrowth.J 16 8 30 0 119 90 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 30 8 16 0 40 90 119 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RF

theorem strip14 : SwapGrowth.L 16 32 16 16 279 0 169 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 32 16 16 169 0 279 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RG

theorem specialStrip14 : SwapGrowth.L 16 32 16 48 187 0 137 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 32 16 48 137 0 187 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RH

theorem tile14 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide14 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip14 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth14 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

theorem initial15 : SwapGrowth.M 16 25 32 92 279 0 52 := by
  suffices p : Masked.Aug Masked.firstMask 32 25 16 92 52 0 279 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RI

theorem side15 : SwapGrowth.J 16 8 32 0 97 92 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 32 8 16 0 56 92 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RJ

theorem specialSide15 : SwapGrowth.J 16 8 32 0 129 92 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 32 8 16 0 40 92 129 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact RK

theorem strip15 : SwapGrowth.L 16 25 16 16 215 0 128 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 16 16 128 0 215 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QJ

theorem specialStrip15 : SwapGrowth.L 16 25 16 48 137 0 96 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 16 48 96 0 137 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QK

theorem tile15 : SwapGrowth.I 16 8 16 0 64 16 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 16 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QC

theorem tileSide15 : SwapGrowth.I 16 8 16 0 80 16 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 16 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QD

theorem tileStrip15 : SwapGrowth.I 16 8 16 0 48 48 56 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 56 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QE

theorem tileBoth15 : SwapGrowth.I 16 8 16 0 64 48 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 16 0 40 48 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact QF

end CriticalTensor.GapTransfers.SeedsHalf29

/- # Halving the middle width when the last width is even

The first 16 columns retain the original mask. For each step of 16 in
width, grow the middle dimension by eight and optionally increase the
starting rate by two. The middle adjustment is independent.
-/

namespace CriticalTensor.GapTransfers.CyclicHalf29

open SeedsHalf29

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

def Three (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 6≤p → p%2=0 → 8*p≤X+2 →
    2*T+2*p+(if (X/2+2)%2=1 then 5 else 6)+2*q=X/2+2 →
    (q=0 ∨ 8*q+32≤X/2+2) → 3*((X-16)/2)≤16*T+1 →
    CyclicHead (X/2+2) X p T 2 1 16

def Five (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 5≤p → p%2=1 → 12*p≤X+4 →
    2*T+2*p+(if (X/2+2)%2=1 then 5 else 6)+2*q=X/2+2 →
    (q=0 ∨ 8*q+32≤X/2+2) → 3*((X-16)/2)≤16*T+1 →
    CyclicHead (X/2+2) X p T 2 1 16

private theorem branch0 (k : ℕ) : Three (44+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial0 side0 specialSide0
    strip0 specialStrip0 tile0 tileSide0 tileStrip0 tileBoth0
    (0+1*k) q (0+1*k) l (by omega) (by omega) (by omega)
  have cost : ((24+8*k)+6)*(46+16*k)+4*6 =
      2*((433+(0+1*k)*145+(0+1*k)*(215+(0+1*k)*64))+(122+(0+1*k)*16))+2*6*(24+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 24+(0+1*k)*8=(24+8*k) by omega,show 46+(0+1*k)*16=(46+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (44+16*k)/2+2=(24+8*k) by omega,show (44+16*k)+2=(46+16*k) by omega,
    show p*16-2+2*(((44+16*k)-16)/2)=(122+(0+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((44+16*k)-16)/2)=7+(0+1*k)*56-q*1*16-(0+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch1 (k : ℕ) : Three (46+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial1 side1 specialSide1
    strip1 specialStrip1 tile1 tileSide1 tileStrip1 tileBoth1
    (0+1*k) q (1+1*k) l (by omega) (by omega) (by omega)
  have cost : ((25+8*k)+5)*(48+16*k)+4*6 =
      2*((240+(0+1*k)*89+(1+1*k)*(215+(0+1*k)*64))+(108+(1+1*k)*16))+2*6*(25+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 25+(0+1*k)*8=(25+8*k) by omega,show 32+(1+1*k)*16=(48+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (46+16*k)/2+2=(25+8*k) by omega,show (46+16*k)+2=(48+16*k) by omega,
    show p*16-2+2*(((46+16*k)-16)/2)=(108+(1+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((46+16*k)-16)/2)=36+(0+1*k)*56-q*1*16-(1+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch2 (k : ℕ) : Three (48+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial2 side2 specialSide2
    strip2 specialStrip2 tile2 tileSide2 tileStrip2 tileBoth2
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((26+8*k)+6)*(50+16*k)+4*6 =
      2*((65+(0+1*k)*33+(2+1*k)*(231+(0+1*k)*64))+(94+(2+1*k)*16))+2*6*(26+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 26+(0+1*k)*8=(26+8*k) by omega,show 18+(2+1*k)*16=(50+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (48+16*k)/2+2=(26+8*k) by omega,show (48+16*k)+2=(50+16*k) by omega,
    show p*16-2+2*(((48+16*k)-16)/2)=(94+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((48+16*k)-16)/2)=49+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch3 (k : ℕ) : Three (50+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial3 side3 specialSide3
    strip3 specialStrip3 tile3 tileSide3 tileStrip3 tileBoth3
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((27+8*k)+5)*(52+16*k)+4*6 =
      2*((48+(1+1*k)*41+(2+1*k)*(167+(1+1*k)*64))+(96+(2+1*k)*16))+2*6*(27+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 19+(1+1*k)*8=(27+8*k) by omega,show 20+(2+1*k)*16=(52+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (50+16*k)/2+2=(27+8*k) by omega,show (50+16*k)+2=(52+16*k) by omega,
    show p*16-2+2*(((50+16*k)-16)/2)=(96+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((50+16*k)-16)/2)=6+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch4 (k : ℕ) : Three (52+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial4 side4 specialSide4
    strip4 specialStrip4 tile4 tileSide4 tileStrip4 tileBoth4
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((28+8*k)+6)*(54+16*k)+4*6 =
      2*((86+(1+1*k)*49+(2+1*k)*(183+(1+1*k)*64))+(98+(2+1*k)*16))+2*6*(28+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 20+(1+1*k)*8=(28+8*k) by omega,show 22+(2+1*k)*16=(54+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (52+16*k)/2+2=(28+8*k) by omega,show (52+16*k)+2=(54+16*k) by omega,
    show p*16-2+2*(((52+16*k)-16)/2)=(98+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((52+16*k)-16)/2)=3+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch5 (k : ℕ) : Three (54+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial5 side5 specialSide5
    strip5 specialStrip5 tile5 tileSide5 tileStrip5 tileBoth5
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((29+8*k)+5)*(56+16*k)+4*6 =
      2*((104+(1+1*k)*57+(2+1*k)*(183+(1+1*k)*64))+(100+(2+1*k)*16))+2*6*(29+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 21+(1+1*k)*8=(29+8*k) by omega,show 24+(2+1*k)*16=(56+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (54+16*k)/2+2=(29+8*k) by omega,show (54+16*k)+2=(56+16*k) by omega,
    show p*16-2+2*(((54+16*k)-16)/2)=(100+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((54+16*k)-16)/2)=16+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch6 (k : ℕ) : Three (56+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial6 side6 specialSide6
    strip6 specialStrip6 tile6 tileSide6 tileStrip6 tileBoth6
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((30+8*k)+6)*(58+16*k)+4*6 =
      2*((213+(0+1*k)*65+(2+1*k)*(263+(0+1*k)*64))+(102+(2+1*k)*16))+2*6*(30+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 30+(0+1*k)*8=(30+8*k) by omega,show 26+(2+1*k)*16=(58+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (56+16*k)/2+2=(30+8*k) by omega,show (56+16*k)+2=(58+16*k) by omega,
    show p*16-2+2*(((56+16*k)-16)/2)=(102+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((56+16*k)-16)/2)=69+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch7 (k : ℕ) : Three (58+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-6)/2
  have rate : p=6+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial7 side7 specialSide7
    strip7 specialStrip7 tile7 tileSide7 tileStrip7 tileBoth7
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((31+8*k)+5)*(60+16*k)+4*6 =
      2*((241+(0+1*k)*73+(2+1*k)*(263+(0+1*k)*64))+(104+(2+1*k)*16))+2*6*(31+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 31+(0+1*k)*8=(31+8*k) by omega,show 28+(2+1*k)*16=(60+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (58+16*k)/2+2=(31+8*k) by omega,show (58+16*k)+2=(60+16*k) by omega,
    show p*16-2+2*(((58+16*k)-16)/2)=(104+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((58+16*k)-16)/2)=82+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch8 (k : ℕ) : Five (48+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial8 side8 specialSide8
    strip8 specialStrip8 tile8 tileSide8 tileStrip8 tileBoth8
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((26+8*k)+6)*(50+16*k)+4*5 =
      2*((64+(1+1*k)*41+(2+1*k)*(167+(1+1*k)*64))+(78+(2+1*k)*16))+2*5*(26+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 18+(1+1*k)*8=(26+8*k) by omega,show 18+(2+1*k)*16=(50+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (48+16*k)/2+2=(26+8*k) by omega,show (48+16*k)+2=(50+16*k) by omega,
    show p*16-2+2*(((48+16*k)-16)/2)=(78+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((48+16*k)-16)/2)=9+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch9 (k : ℕ) : Five (50+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial9 side9 specialSide9
    strip9 specialStrip9 tile9 tileSide9 tileStrip9 tileBoth9
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((27+8*k)+5)*(52+16*k)+4*5 =
      2*((130+(0+1*k)*49+(2+1*k)*(231+(0+1*k)*64))+(80+(2+1*k)*16))+2*5*(27+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 27+(0+1*k)*8=(27+8*k) by omega,show 20+(2+1*k)*16=(52+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (50+16*k)/2+2=(27+8*k) by omega,show (50+16*k)+2=(52+16*k) by omega,
    show p*16-2+2*(((50+16*k)-16)/2)=(80+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((50+16*k)-16)/2)=78+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch10 (k : ℕ) : Five (52+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial10 side10 specialSide10
    strip10 specialStrip10 tile10 tileSide10 tileStrip10 tileBoth10
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((28+8*k)+6)*(54+16*k)+4*5 =
      2*((120+(1+1*k)*57+(2+1*k)*(183+(1+1*k)*64))+(82+(2+1*k)*16))+2*5*(28+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 20+(1+1*k)*8=(28+8*k) by omega,show 22+(2+1*k)*16=(54+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (52+16*k)/2+2=(28+8*k) by omega,show (52+16*k)+2=(54+16*k) by omega,
    show p*16-2+2*(((52+16*k)-16)/2)=(82+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((52+16*k)-16)/2)=19+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch11 (k : ℕ) : Five (54+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial11 side11 specialSide11
    strip11 specialStrip11 tile11 tileSide11 tileStrip11 tileBoth11
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((29+8*k)+5)*(56+16*k)+4*5 =
      2*((139+(1+1*k)*65+(2+1*k)*(183+(1+1*k)*64))+(84+(2+1*k)*16))+2*5*(29+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 21+(1+1*k)*8=(29+8*k) by omega,show 24+(2+1*k)*16=(56+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (54+16*k)/2+2=(29+8*k) by omega,show (54+16*k)+2=(56+16*k) by omega,
    show p*16-2+2*(((54+16*k)-16)/2)=(84+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((54+16*k)-16)/2)=32+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch12 (k : ℕ) : Five (56+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial12 side12 specialSide12
    strip12 specialStrip12 tile12 tileSide12 tileStrip12 tileBoth12
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((30+8*k)+6)*(58+16*k)+4*5 =
      2*((257+(0+1*k)*73+(2+1*k)*(263+(0+1*k)*64))+(86+(2+1*k)*16))+2*5*(30+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 30+(0+1*k)*8=(30+8*k) by omega,show 26+(2+1*k)*16=(58+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (56+16*k)/2+2=(30+8*k) by omega,show (56+16*k)+2=(58+16*k) by omega,
    show p*16-2+2*(((56+16*k)-16)/2)=(86+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((56+16*k)-16)/2)=85+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch13 (k : ℕ) : Five (58+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial13 side13 specialSide13
    strip13 specialStrip13 tile13 tileSide13 tileStrip13 tileBoth13
    (1+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((31+8*k)+5)*(60+16*k)+4*5 =
      2*((6+(1+1*k)*17+(3+1*k)*(199+(1+1*k)*64))+(72+(3+1*k)*16))+2*5*(31+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 23+(1+1*k)*8=(31+8*k) by omega,show 12+(3+1*k)*16=(60+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (58+16*k)/2+2=(31+8*k) by omega,show (58+16*k)+2=(60+16*k) by omega,
    show p*16-2+2*(((58+16*k)-16)/2)=(72+(3+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((58+16*k)-16)/2)=58+(1+1*k)*56-q*1*16-(3+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch14 (k : ℕ) : Five (60+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial14 side14 specialSide14
    strip14 specialStrip14 tile14 tileSide14 tileStrip14 tileBoth14
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((32+8*k)+6)*(62+16*k)+4*5 =
      2*((345+(0+1*k)*89+(2+1*k)*(279+(0+1*k)*64))+(90+(2+1*k)*16))+2*5*(32+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 32+(0+1*k)*8=(32+8*k) by omega,show 30+(2+1*k)*16=(62+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (60+16*k)/2+2=(32+8*k) by omega,show (60+16*k)+2=(62+16*k) by omega,
    show p*16-2+2*(((60+16*k)-16)/2)=(90+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((60+16*k)-16)/2)=95+(0+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

private theorem branch15 (k : ℕ) : Five (62+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial15 side15 specialSide15
    strip15 specialStrip15 tile15 tileSide15 tileStrip15 tileBoth15
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((33+8*k)+5)*(64+16*k)+4*5 =
      2*((279+(1+1*k)*97+(2+1*k)*(215+(1+1*k)*64))+(92+(2+1*k)*16))+2*5*(33+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=16) (T:=T) (by omega) rate (by omega) cost
  rw [show 25+(1+1*k)*8=(33+8*k) by omega,show 32+(2+1*k)*16=(64+16*k) by omega,←price] at grown
  unfold CyclicHead
  dsimp only
  rw [show (62+16*k)/2+2=(33+8*k) by omega,show (62+16*k)+2=(64+16*k) by omega,
    show p*16-2+2*(((62+16*k)-16)/2)=(92+(2+1*k)*16)+l*(2*16) by omega,
    show 16*T+1-(2+1)*(((62+16*k)-16)/2)=52+(1+1*k)*56-q*1*16-(2+1*k)*16-l*(2*16) by omega]
  exact SwapGrowth.unswap grown

theorem coverThree {X : ℕ} (lo : 44≤X) (par : X%2=0) : Three X := by
  let k := (X-44)/16
  have choices : X=44+16*k ∨
      X=46+16*k ∨
      X=48+16*k ∨
      X=50+16*k ∨
      X=52+16*k ∨
      X=54+16*k ∨
      X=56+16*k ∨
      X=58+16*k := by
    dsimp only [k]
    omega
  rcases choices with e|e|e|e|e|e|e|e
  · rw [e]
    exact branch0 k
  · rw [e]
    exact branch1 k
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
  · rw [e]
    exact branch7 k

theorem coverFive {X : ℕ} (lo : 48≤X) (par : X%2=0) : Five X := by
  let k := (X-48)/16
  have choices : X=48+16*k ∨
      X=50+16*k ∨
      X=52+16*k ∨
      X=54+16*k ∨
      X=56+16*k ∨
      X=58+16*k ∨
      X=60+16*k ∨
      X=62+16*k := by
    dsimp only [k]
    omega
  rcases choices with e|e|e|e|e|e|e|e
  · rw [e]
    exact branch8 k
  · rw [e]
    exact branch9 k
  · rw [e]
    exact branch10 k
  · rw [e]
    exact branch11 k
  · rw [e]
    exact branch12 k
  · rw [e]
    exact branch13 k
  · rw [e]
    exact branch14 k
  · rw [e]
    exact branch15 k

end CriticalTensor.GapTransfers.CyclicHalf29

/- # The even-width branch with a halved middle dimension -/

namespace CriticalTensor.GapTransfers

theorem half_even_span {d x y : ℕ} (odd : x%2=1)
    (region : (5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ cyclicHeight d x y%2=0) ∨
      (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ cyclicFiveHeight d x y%2=0))
    (area : x*y+5*d=4*d*d+2) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  rcases region with ⟨hp,near,narrow,par⟩|⟨hp,near,narrow,par⟩
  · refine of_cyclic_core (by omega) odd (by omega) area
      (cyclic_half_even_core odd hp near narrow area rfl rfl par ?_)
    intro p X q T rate rem parity lo _ eq steps room
    refine CyclicHalf29.coverThree (by omega) parity p q T rate rem lo ?_ steps room
    exact eq
  refine of_cyclic_five (by omega) odd (by omega) area
    (cyclic_five_half_even_core odd hp near narrow area rfl rfl par ?_)
  intro p X q T rate rem parity lo _ eq steps room
  refine CyclicHalf29.coverFive (by omega) parity p q T rate rem lo ?_ steps room
  exact eq

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3.H2 := by
  intro d x y e j hd order area kind a b c r fit
  refine CriticalTensor.Gap.shift_span (e:=e) (by omega : 3≤d) order area ?_ j fit
  obtain ⟨rfl,odd,_,_,_,region⟩ := kind
  exact half_even_span odd region area
