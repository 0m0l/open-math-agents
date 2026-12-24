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

/- # Three terminal columns for an odd reduced width

When the ordinary count and the fiber assignment per column are
integral, one triple replaces three halves of the repeated pair.
This keeps the initial height even when the reduced width is odd.
A single masked row accounts for the two marked middle positions.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace CyclicTriple

/-- A three-column block with one point per column. Each extra
middle position supplies two fibers, in either outside direction. -/
private theorem extend {B a z : ℕ} (base : Aug 3 B 3 3 a 0 z) (u v : ℕ) :
    Aug 3 (B+u+v) 3 3 (a+2*u) 0 (z+2*v) := by
  have first (j : ℕ) : Aug 3 (B+j) 3 3 (a+2*j) 0 z := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have row : Aug 3 1 3 0 2 3 0 := swap_first_second (matrix_leaf (by decide))
      rw [Nat.mul_succ,← Nat.add_assoc B,← Nat.add_assoc a]
      exact split_second (β:=0) (r₁:=3) (r₂:=0) (γ₁:=z) (γ₂:=0) ih row
  induction v with
  | zero => simpa using first u
  | succ v ih =>
    have row : Aug 3 1 3 0 0 3 2 := swap_first_second (matrix_leaf (by decide))
    rw [Nat.mul_succ 2 v,← Nat.add_assoc (B+u),← Nat.add_assoc z]
    exact split_second (β:=0) (r₁:=3) (r₂:=0) (α₁:=a+2*u) (α₂:=0) ih row

private theorem seed {B a z : ℕ} (price : a+z+4=2*B) (large : 3 ≤ z) :
    Aug 3 B 3 3 a 0 z := by
  have point : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
  have two : Aug 2 2 3 2 1 0 0 := split_first (α:=1) (r₁:=1) (r₂:=1) point point
  have base : Aug 3 2 3 3 0 0 0 := split_first (α:=0) (r₁:=1) (r₂:=2) point two
  by_cases even : a%2=0
  · have grow := extend base (a/2) (z/2)
    rwa [show 2+a/2+z/2=B by omega,show 0+2*(a/2)=a by omega,
      show 0+2*(z/2)=z by omega] at grow
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have left : Aug 3 2 3 0 3 3 1 :=
    split_first (α:=3) (r₁:=0) (r₂:=0) line two_two_three
  have right := swap_first_second (swap_last_two (swap_first_second left))
  have four : Aug 3 4 3 3 1 0 3 := split_second (β:=0) (r₁:=0) (r₂:=3) right base
  have grow := extend four (a/2) ((z-3)/2)
  rwa [show 4+a/2+(z-3)/2=B by omega,show 1+2*(a/2)=a by omega,
    show 3+2*((z-3)/2)=z by omega] at grow

private theorem active {B a z r : ℕ} (hr : 1 ≤ r)
    (price : a+z+3*r+1=2*B) (large : 3 ≤ z) :
    Aug 3 B (3*r) (3*r) (a*r) 0 z := by
  induction r,hr using Nat.le_induction generalizing z with
  | base => simpa using seed (a:=a) (z:=z) (B:=B) (by omega) large
  | succ r hr ih =>
    have more := ih (z:=z+3) (by omega) (by omega)
    have last := seed (a:=a) (z:=z+3*r) (B:=B) (by omega) (by omega)
    rw [Nat.mul_succ 3 r,Nat.mul_succ a r]
    exact split_third (γ:=z) (r₁:=3*r) (r₂:=3) more last

/-- The first row has two prescribed zeros in each column. -/
private theorem first {B c V : ℕ} (room : 2 ≤ c) (price : c+V=B)
    {w : ℕ} :
    Masked.Aug (fun i j k => Masked.firstMask i j (w+k)) 1 B 3 0 (3*V) 0 (c-2) := by
  apply Masked.matrix_leaf
  let free := {p : Fin (B-0-(c-2)) × Fin (3-0-0) //
    Masked.firstMask 0 p.1.val (w+p.2.val) = false}
  have high (u : free) : 2 ≤ u.val.1.val := by
    have marked := u.property
    by_contra! low
    simp [Masked.firstMask,low] at marked
  let f : free → Fin 3 × Fin V := fun p => (p.val.2,⟨p.val.1.val-2,by have := high p;omega⟩)
  have inj : Function.Injective f := by
    intro a b h
    have ha := high a
    have hb := high b
    have eq := congrArg (fun t => t.2.val) h
    exact Subtype.ext (Prod.ext (Fin.ext (by change a.val.1.val-2=b.val.1.val-2 at eq;omega))
      (congrArg Prod.fst h))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bound
  exact bound

private theorem more {B N r a z c : ℕ} (price : 3*z+3*r=3*(B-c))
    (core : Aug 3 B N (3*r) a 0 (3*z)) (j : ℕ) :
    Aug 3 B (N+j) (3*r) (a+c*j) 0 (3*z) := by
  induction j with
  | zero => simpa using core
  | succ j ih =>
    have col : Aug 3 B 1 0 c 0 (3*z+3*r) := by
      apply swap_last_two
      apply swap_first_second
      apply matrix_leaf
      simpa only [Nat.sub_zero,Nat.mul_comm] using price.ge
    rw [Nat.mul_succ c j,← Nat.add_assoc N,← Nat.add_assoc a]
    exact split_third (γ:=3*z) (r₁:=3*r) (r₂:=0) (β₁:=0) (β₂:=0) ih col

/-- At rank 3r the two exterior directions take 3v and G−3r fibers. -/
theorem block {N B r v G : ℕ} (hr : 1 ≤ r) (hv : 1 ≤ v)
    (space : 3*v+3*r+1 ≤ 2*B) (room : r+v+2 ≤ B)
    (size : 3*r+1 ≤ N) (price : G+r*(B-2)+2=(B-v-r)*N)
    (w : ℕ) (_hw : 2 ≤ w) :
    Masked.Aug (fun i j k => Masked.firstMask i j (w+k))
      N B 3 (3*r) (3*v) 0 (G-3*r) := by
  let c := B-v-r
  let a := 2*B-3*v-3*r-1
  let j := N-(3*r+1)
  have slots : c+v+r=B := by dsimp [c];omega
  have sum : a+3*v+3*r+1=2*B := by dsimp [a];omega
  have start := first (c:=c) (B:=B) (V:=v+r) (w:=w) (by omega) (by omega)
  have right := active hr sum (by omega)
  have tail := more (c:=c) (by omega) right j
  have turn : Aug (3*r+j) B 3 (3*r) (3*v) 0 (a*r+c*j) :=
    swap_first_second (swap_last_two (swap_first_second tail))
  rw [Nat.mul_add 3 v r] at start
  have full := Masked.split_first (s:=fun i j k => Masked.firstMask i j (w+k))
    (α:=3*v) (r₁:=0) (r₂:=3*r) start (Masked.ordinary turn)
  have width : 1+(3*r+j)=N := by dsimp [j];omega
  have paid : c-2+(a*r+c*j)=G-3*r := by
    apply Nat.eq_sub_of_add_eq
    change G+r*(B-2)+2=c*N at price
    nlinarith only [price,congrArg (r*·) sum,congrArg (r*·) slots,congrArg (c*·) width,
      Nat.sub_add_cancel (by omega : 2 ≤ c),
      congrArg (r*·) (show B-2+2=B by omega)]
  rw [width,Nat.zero_add,paid] at full
  exact full

end CyclicTriple

theorem cyclic_triple {N B p T G : ℕ}
    (hp : 4 ≤ p) (fit : 2*p+2*T+4 ≤ B)
    (size : 3*(p-2)+1 ≤ N) (relation : 4*(B-2)+2=2*N)
    (cost : G+p*(B-2)+3=(B-T-p)*N) (c : ℕ) (hc : 2 ≤ c) :
    Masked.Aug (fun i j k => Masked.firstMask i j (c+k)) N B 3
      (3*(p-2)) (3*(T+3)) 0 (G-3*(p-2)) := by
  apply CyclicTriple.block (by omega) (by omega) (by omega) (by omega) size _ c hc
  nlinarith only [cost,relation,congrArg (·*(B-2)) (show p-2+2=p by omega),
    congrArg (·*N) (show B-(T+3)-(p-2)+1=B-T-p by omega)]

end CriticalTensor.GapTransfers

/- # Odd-width reassembly after a three-column block

The initial block has even width h. Adding three columns takes the
width to h+3, leaving an even number of columns. The resulting head
has exactly the sample and fiber counts for the pair construction
with u=4 and m=2.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def CyclicOddHead (B X p T h : ℕ) : Prop :=
  let N := X+2
  let G := (B-T-p)*N-p*(B-2)-3
  let R := p*h-2+2*(X-h)
  Masked.Aug Masked.firstMask N B h R (h*T+1-3*(X-h)) 0 (G-R)

/-- The cost G is unchanged after the triple. All remaining unassigned
columns can now be counted in pairs. -/
theorem cyclic_attach_triple {B X p T h : ℕ}
    (hh : 2≤h) (split : h+3≤X) (odd : X%2=1) (even : h%2=0)
    (hp : 4≤p) (budget : 3*(X-h)≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicOddHead B X p T h)
    (triple : let G := (B-T-p)*(X+2)-p*(B-2)-3
      Masked.Aug (fun i j k => Masked.firstMask i j (h+k)) (X+2) B 3
        (3*(p-2)) (3*(T+3)) 0 (G-3*(p-2))) :
    CyclicHead B X p T 4 2 (h+3) := by
  let G := (B-T-p)*(X+2)-p*(B-2)-3
  let n := (X-(h+3))/2
  let R := p*h-2+2*(X-h)
  let r := 3*(p-2)
  let g := h*T+1-3*(X-h)
  have shape : X=h+3+2*n := by dsimp [n]; omega
  have points : R+r=p*(h+3)-2+4*n := by
    have enough := Nat.mul_le_mul hp hh
    dsimp only [R,r]
    rw [Nat.mul_add]
    omega
  have arms : g+3*(T+3)=(h+3)*T+1-(4+2)*n := by
    dsimp only [g]
    rw [Nat.add_mul]
    omega
  have paid : R+r≤G := by
    have restore := congrArg (p*·) shape
    rw [Nat.mul_add p (h+3),Nat.mul_left_comm p 2 n] at restore
    have room := Nat.mul_le_mul_right n hp
    dsimp only [G]
    omega
  change Masked.Aug Masked.firstMask (X+2) B h R g 0 (G-R) at head
  change Masked.Aug (fun i j k => Masked.firstMask i j (h+k)) (X+2) B 3
    r (3*(T+3)) 0 (G-r) at triple
  let γ := G-(R+r)
  rw [show G-R=γ+r by dsimp only [γ]; omega] at head
  rw [show G-r=γ+R by dsimp only [γ]; omega] at triple
  have joined := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
    (r₁:=R) (r₂:=r) head triple
  change Masked.Aug Masked.firstMask (X+2) B (h+3) (p*(h+3)-2+4*n)
    ((h+3)*T+1-(4+2)*n) 0 (G-(p*(h+3)-2+4*n))
  rw [←points,←arms]
  exact joined

private theorem prepare_odd {B X p T h : ℕ}
    (hh : 2≤h) (split : h+3≤X) (odd : X%2=1) (even : h%2=0)
    (hp : 4≤p) (fit : 2*p+2*T+6≤B) (size : 3*(p-2)+1≤X+2)
    (relation : 4*(B-2)+2=2*(X+2))
    (budget : 3*(X-h)≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicOddHead B X p T h) :
    ∃ n, X=h+3+2*n ∧ (4+2)*n≤(h+3)*T+1 ∧ CyclicHead B X p T 4 2 (h+3) := by
  let n := (X-(h+3))/2
  have shape : X=h+3+2*n := by dsimp [n]; omega
  let G := (B-T-p)*(X+2)-p*(B-2)-3
  have cost : G+p*(B-2)+3=(B-T-p)*(X+2) := by dsimp only [G]; omega
  have triple := cyclic_triple hp (by omega : 2*p+2*T+4≤B) size relation cost h hh
  refine ⟨n,shape,?_,cyclic_attach_triple hh split odd even hp budget capacity head triple⟩
  rw [Nat.add_mul h 3 T]
  omega

/-- At any residual slope, the odd width can be assembled with one
triple followed by ordinary pairs and the prescribed middle pads. -/
theorem cyclic_reassemble_odd {d x p X B T j k h : ℕ}
    (hp : 4≤p) (hx : 2*p+2≤X) (hd : p≤d)
    (balance : x*X+d+x=2*p*(2*d+x-2)+2)
    (middle : B+2*j+k=2*d+x) (front : T+j=d-p)
    (hh : 2≤h) (split : h+3≤X) (odd : X%2=1) (even : h%2=0)
    (fit : 2*p+2*T+6≤B) (size : 3*(p-2)+1≤X+2)
    (relation : 4*(B-2)+2=2*(X+2))
    (budget : 3*(X-h)≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicOddHead B X p T h) :
    Masked.Aug Masked.firstMask (X+2) (2*d+x) X (p*X-2) ((d-p)*X+1) 0
      (((2*d+x-2*p)*X+3*(d+x))/2) := by
  obtain ⟨n,shape,paid,core⟩ :=
    prepare_odd hh split odd even hp fit size relation budget capacity head
  exact cyclic_reassemble_general (u:=4) (m:=2) (by omega) hx hd balance middle front
    (by omega : 2≤h+3) shape (by omega) (by omega) (by omega) (by omega)
    relation paid capacity core

/-- Odd-width reassembly for three removed exterior strips. -/
theorem cyclic_core_of_odd_head {d x y p X B T j k h : ℕ}
    (hx : 3≤x) (hd : x≤d) (area : x*y+5*d=4*d*d+2)
    (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (middle : B+2*j+k=2*d+x) (front : T+j=x)
    (hh : 2≤h) (split : h+3≤X) (odd : X%2=1) (even : h%2=0)
    (hp : 4≤p) (fit : 2*p+2*T+6≤B)
    (relation : 4*(B-2)+2=2*(X+2))
    (budget : 3*(X-h)≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicOddHead B X p T h) :
    CyclicCore d x y := by
  have low := (cyclic_bounds hx hd area).2.2.2.2.2.1
  have size : 3*(p-2)+1≤X+2 := by omega
  obtain ⟨n,shape,paid,core⟩ :=
    prepare_odd hh split odd even hp fit size relation budget capacity head
  exact cyclic_core_of_head (u:=4) (m:=2) hx hd area hpX hxX middle front
    (by omega : 2≤h+3) shape (by omega) (by omega) (by omega) (by omega)
    relation paid capacity core

/-- Odd-width reassembly for five removed exterior strips. -/
theorem cyclic_core_of_five_odd_head {d x y p X B T j k h : ℕ}
    (hx : 3≤x) (hd : 2*x≤d) (area : x*y+5*d=4*d*d+2)
    (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (middle : B+2*j+k=2*d+x) (front : T+j=2*x)
    (hh : 2≤h) (split : h+3≤X) (odd : X%2=1) (even : h%2=0)
    (hp : 4≤p) (fit : 2*p+2*T+6≤B)
    (relation : 4*(B-2)+2=2*(X+2))
    (budget : 3*(X-h)≤h*T+1)
    (capacity : p*X-2+p*(B-2)+3≤(B-T-p)*(X+2))
    (head : CyclicOddHead B X p T h) :
    CyclicFive d x y := by
  have low := (cyclic_five_bounds hx hd area).2.2.2.2.2.1
  have size : 3*(p-2)+1≤X+2 := by omega
  obtain ⟨n,shape,paid,core⟩ :=
    prepare_odd hh split odd even hp fit size relation budget capacity head
  exact cyclic_core_of_five_head (u:=4) (m:=2) hx hd area hpX hxX middle front
    (by omega : 2≤h+3) shape (by omega) (by omega) (by omega) (by omega)
    relation paid capacity core

end CriticalTensor.GapTransfers

/- # Half-width middle blocks for odd cyclic heights

Put B=(X+5)/2. One triple allows the initial height to be 32.
The baseline of six or seven matches the parity of B. Each special
middle strip reduces the remaining allocation by one.
-/

namespace CriticalTensor.GapTransfers

def CyclicHalfOdd : Prop :=
  ∀ p X q T : ℕ, 5 ≤ p → p%2=1 → X%2=1 → 8*p ≤ X+2 → X+7 ≤ 10*p →
    2*T+2*p+(6+((X+5)/2)%2)+2*q=(X+5)/2 →
    (q=0 ∨ 8*q+32 ≤ (X+5)/2) → 3*(X-32) ≤ 32*T+1 →
    CyclicOddHead ((X+5)/2) X p T 32

def CyclicFiveHalfOdd : Prop :=
  ∀ p X q T : ℕ, 6 ≤ p → p%2=0 → X%2=1 → 12*p ≤ X+4 → X+8 ≤ 14*p →
    2*T+2*p+(6+((X+5)/2)%2)+2*q=(X+5)/2 →
    (q=0 ∨ 8*q+32 ≤ (X+5)/2) → 3*(X-32) ≤ 32*T+1 →
    CyclicOddHead ((X+5)/2) X p T 32

namespace CyclicHalfOddArithmetic

/-- The common quotient lies between 2p and 4p−5. At the lower
boundary equality with 2p−1 is impossible even when x=2p−1. -/
private theorem fraction {p x N z : ℕ} (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (raw : x*N+5*p=x*z+4*p*p+2) :
    z+2*p ≤ N ∧ N+5 ≤ z+4*p := by
  constructor
  · have weak : z+2*p ≤ N+1 := by
      by_contra! h
      have low := Nat.mul_le_mul_left x (show N+2 ≤ z+2*p by omega)
      have small := Nat.mul_le_mul_right (2*p-2) (show x+1≤2*p by omega)
      have e : 2*p-2+2=2*p := by omega
      nlinarith only [raw,low,small,congrArg ((x+1)*·) e,congrArg ((2*p)*·) e,hp]
    by_contra! bad
    have edge := congrArg (x*·) (show N+1=z+2*p by omega)
    by_cases eq : x+1=2*p
    · nlinarith only [raw,edge,eq,congrArg (p*·) eq,hp]
    · have strict := Nat.mul_le_mul_left (2*p) (show x+2≤2*p by omega)
      nlinarith only [raw,edge,strict,near]
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    have large := Nat.mul_le_mul_right (4*p-5) (show p+1≤x by omega)
    have e : 4*p-5+5=4*p := by omega
    nlinarith only [raw,large,congrArg ((p+1)*·) e,congrArg (x*·) e,hp]

theorem three_bounds {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=1) : 8*p ≤ X+2 ∧ X+7 ≤ 10*p ∧ p%2=1 := by
  obtain ⟨_,_,_,balance,identity,_⟩ :=
    cyclic_bounds (by omega : 3 ≤ x) (by omega : x ≤ d) area
  rw [← hpX,← hxX] at balance identity
  have tails := fraction hp near narrow identity
  have key := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2,Nat.add_mod,Nat.mul_mod x,odd,Nat.one_mul] at key
  omega

theorem five_bounds {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=1) : 12*p ≤ X+4 ∧ X+8 ≤ 14*p ∧ p%2=0 := by
  obtain ⟨_,_,_,balance,identity,_⟩ :=
    cyclic_five_bounds (by omega : 3 ≤ x) (by omega : 2*x ≤ d) area
  rw [← hpX,← hxX] at balance identity
  have tails := fraction hp near narrow identity
  have key := congrArg (fun v : ℕ => v%2) balance
  rw [Nat.mul_assoc 2,Nat.add_mod (x*X+d),Nat.add_mod (x*X),Nat.mul_mod x,odd,Nat.one_mul] at key
  omega

/-- Choose as few special strips as possible so that T ≤ d−p. -/
theorem select {p X d x : ℕ}
    (hp : 5 ≤ p) (near : p<x) (odd : x%2=1) (hd : 2*p+1 ≤ d) (parity : X%2=1)
    (wide : 4*p ≤ (X+5)/2) (upper : 3*((X+5)/2)+8 ≤ 8*d)
    (space : (X+5)/2 ≤ 2*d+x) :
    let B := (X+5)/2
    let t := 6+B%2
    let q := (B-2*d-t)/2
    let T := (B-2*p-t-2*q)/2
    2*T+2*p+t+2*q=B ∧ (q=0 ∨ 8*q+32 ≤ B) ∧ 3*(X-32) ≤ 32*T+1 ∧
      T+(d-p-T)=d-p ∧ B+2*(d-p-T)+(x-t-2*q)=2*d+x ∧
      2*p+2*T+6 ≤ B ∧ 3*p+T ≤ B := by
  intro B t q T
  have base : 6 ≤ t ∧ t ≤ 7 ∧ B%2=t%2 := by dsimp only [t];omega
  have fee : 2*q+t ≤ x ∧ (q=0 ∨ 2*q+t+2*d=B) := by dsimp only [q];omega
  have price : 2*T+2*p+t+2*q=B := by dsimp only [T];omega
  have kept : T ≤ d-p := by dsimp only [q] at price;omega
  exact ⟨price,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem capacity {B X T p : ℕ}
    (hp : 5 ≤ p) (small : B ≤ X+3) (large : 3*p+T ≤ B) :
    p*X-2+p*(B-2)+3 ≤ (B-T-p)*(X+2) := by
  have left := Nat.mul_le_mul_left p (show B-2 ≤ X+1 by omega)
  have right := Nat.mul_le_mul_right (X+2) (show 2*p ≤ B-T-p by omega)
  rw [Nat.mul_add p X 1,Nat.mul_one] at left
  rw [Nat.mul_add (2*p) X 2,Nat.mul_assoc 2 p X] at right
  omega

end CyclicHalfOddArithmetic

theorem cyclic_half_odd_core {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-x) (hxX : X=cyclicHeight d x y)
    (parity : X%2=1) (head : CyclicHalfOdd) : CyclicCore d x y := by
  obtain ⟨lo,hi,pe⟩ := CyclicHalfOddArithmetic.three_bounds odd hp near narrow area hpX hxX parity
  obtain ⟨price,limit,budget,front,middle,fit,large⟩ :=
    CyclicHalfOddArithmetic.select (d:=d) hp near odd (by omega) parity
      (by omega) (by omega) (by omega)
  have start := head p X _ _ hp pe parity lo hi price limit budget
  exact cyclic_core_of_odd_head (by omega) (by omega) area hpX hxX middle
    (front.trans (by omega)) (by decide : 2 ≤ 32) (by omega) parity (by decide)
    (by omega) fit (by omega) budget (CyclicHalfOddArithmetic.capacity hp (by omega) large) start

theorem cyclic_five_half_odd_core {d x y p X : ℕ} (odd : x%2=1)
    (hp : 5 ≤ p) (near : p<x) (narrow : x<2*p)
    (area : x*y+5*d=4*d*d+2) (hpX : p=d-2*x) (hxX : X=cyclicFiveHeight d x y)
    (parity : X%2=1) (head : CyclicFiveHalfOdd) : CyclicFive d x y := by
  obtain ⟨lo,hi,pe⟩ := CyclicHalfOddArithmetic.five_bounds odd hp near narrow area hpX hxX parity
  obtain ⟨price,limit,budget,front,middle,fit,large⟩ :=
    CyclicHalfOddArithmetic.select (d:=d) hp near odd (by omega) parity
      (by omega) (by omega) (by omega)
  have start := head p X _ _ (by omega) pe parity lo hi price limit budget
  exact cyclic_core_of_five_odd_head (by omega) (by omega) area hpX hxX middle
    (front.trans (by omega)) (by decide : 2 ≤ 32) (by omega) parity (by decide)
    (by omega) fit (by omega) budget (CyclicHalfOddArithmetic.capacity hp (by omega) large) start

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsOddHalf29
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
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g
abbrev a:=@A 0
abbrev b:=@I 0
abbrev c:=@K 0
abbrev d:=@C 0
abbrev e:=@B 0
abbrev f:=@J 0
abbrev g:=@D 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@G 0
abbrev k:=@H 0
abbrev l:=@L 0
abbrev m:=@O 0
abbrev n:=@K 1
abbrev o:=@A 3
abbrev p:=@B 1
abbrev q:=@S 0
abbrev r:=@D 3
abbrev s:=@C 2
abbrev t:=@B 3
abbrev u:=@E 2
abbrev v:=@A 5
abbrev w:=@B 2
abbrev x:=@F 2
abbrev y:=@K 4
abbrev z:=@A 9

lemma n0:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma JQ:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma JR:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma JS:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
abbrev hE:=c n0 (f JQ (b JR JS))
lemma JT:M 1 3 3 0 3 0 0 1 0 3 0:=P rfl
abbrev aK:=mz 3 3 2
lemma JU:M 1 2 2 0 0 0 0 1 0 6 0:=P rfl
abbrev aC:=mz 2 2 2
abbrev n1:=b JU (N aC)
abbrev aA:=mz 2 2 1
abbrev n2:=c n1 (N (U (V (U aA))))
abbrev n3:=f (f hE (b JT (N aK))) n2
lemma JV:M 1 3 3 0 3 0 0 1 0 8 0:=P rfl
lemma JW:M 1 2 2 0 0 0 0 1 0 11 0:=P rfl
abbrev n4:=c (b JW (N aC)) (N (U (V (U aA))))
lemma JX:M 1 2 2 0 0 0 0 1 0 13 0:=P rfl
lemma JY:M 1 2 2 0 0 0 0 1 0 15 0:=P rfl
lemma JZ:M 1 3 3 0 3 0 0 1 0 17 0:=P rfl
lemma J0:M 3 1 2 0 0 3 0 1 2 0 0:=Q rfl
lemma J1:M 3 1 2 0 0 3 0 1 2 1 0:=Q rfl
abbrev eH:=mz 2 3 2
abbrev aB:=mz 2 3 1
lemma aF:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aH:=m aB aF
abbrev eI:=my 3 5 4
abbrev aO:=mr 2 3
abbrev eJ:=p aO aO
abbrev b0:=D 2 aO eJ
abbrev dH:=G 3 aB b0
abbrev eK:=G 3 aB dH
abbrev n5:=Z 0 0 3 (U (V (U aK))) (o eI eK)
abbrev hF:=mz 3 5 1
abbrev n6:=e hF (a hF hF)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma J2:M 1 20 12 0 84 0 11 1 0 0 3:=P rfl
abbrev dI:=my 4 6 3
abbrev cJ:=mz 4 6 2
abbrev n7:=a dI cJ
abbrev cK:=mz 2 6 1
abbrev aE:=my 2 6 3
abbrev a0:=e cK aE
abbrev dJ:=my 3 4 2
abbrev cL:=h dH (a dJ dJ)
abbrev hG:=r a0 cL
abbrev aP:=my 2 10 5
abbrev aD:=mz 2 5 1
abbrev aJ:=X 0 0 0 aC (V aC)
abbrev bA:=j aJ aF
abbrev bB:=g aD bA
abbrev cM:=g aD bB
abbrev eL:=m aD cM
abbrev n8:=h eL eL
abbrev n9:=g aP n8
abbrev oA:=d (E 3 n7 hG) n9
abbrev dK:=j aD eL
abbrev a1:=mr 2 2
abbrev hH:=e a1 aA
abbrev b1:=Z 1 0 1 (V (U aA)) (U hH)
abbrev a2:=mz 3 3 1
abbrev dL:=a a2 a2
abbrev oB:=k b1 dL
abbrev oC:=E 1 oB oB
abbrev oD:=u dK oC
abbrev oE:=u oD oD
lemma J3:M 1 2 2 0 0 0 0 1 0 0 15:=P rfl
abbrev aS:=Z 2 0 0 (U (V (U aA))) aJ
lemma J4:M 1 5 5 0 10 0 1 1 0 0 17:=P rfl
abbrev dM:=mz 5 5 3
lemma J5:M 1 5 10 0 20 0 1 1 0 0 22:=P rfl
abbrev bM:=i bA bA
abbrev aT:=h bA bM
abbrev bN:=j aD (j aD aT)
abbrev eM:=mr 2 5
abbrev eN:=p eM eM
abbrev eO:=D 4 eM (x eN eN)
abbrev oF:=G 5 aD eO
abbrev hI:=G 5 aD oF
abbrev oG:=G 5 aD hI
abbrev bC:=e aB aB
abbrev cN:=q aJ bC
abbrev eP:=i cN cN
abbrev eQ:=h eP eP
abbrev dN:=H 3 aF b0
abbrev cO:=my 2 6 6
abbrev aQ:=h aF aF
abbrev aU:=k aF aQ
abbrev hJ:=g cO aU
abbrev oH:=g cO hJ
abbrev oI:=C 3 eQ (k dN oH)
abbrev aL:=mr 2 4
abbrev b2:=mz 2 4 1
abbrev hK:=e aL b2
abbrev bD:=e cK cK
abbrev hL:=q hK bD
abbrev oJ:=F 1 hL hL
abbrev oK:=x oJ oJ
abbrev hM:=my 9 10 5
abbrev oL:=a hM (a hM hM)
lemma R7:M 5 20 32 36 184 0 6 1 0 0 0:=K 19 (K 14 (I 3 (f n3 (f (b JV (N aK)) (f n4 (f (c (b JX (N aC)) (N (U (V (U aA))))) (f (c (b JY (N aC)) (N (U (V (U aA))))) (b JZ (N aK))))))) (f (J 3 (f (c (f J0 J1) (N (U (V (U eH))))) (N (U (V aH)))) (N (V (U n5)))) (N (V (d n6 n6))))) (I 14 J2 (N (V (A 8 (F 3 oA oA) (E 4 oE oE)))))) (I 8 (J 6 (J 5 (c (c (f (b J3 (N (V aC))) (N (V (U aS)))) (b J4 (N (V dM)))) (b J5 (N (my 5 10 6)))) (N (C 5 bN (G 5 aD oG)))) (N (F 3 oI oI))) (N (V (i (A 8 (my 8 20 16) (C 4 oK oK)) (d oL oL)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma dO:M 1 8 32 0 112 16 0 1 0 2 0:=P rfl
abbrev aR:=my 2 8 4
abbrev oM:=Z 2 0 0 (U (V (U aA))) bD
abbrev hN:=e oM oM
abbrev eR:=m aR (h hN hN)
abbrev oN:=d eR eR
abbrev oO:=d oN oN
abbrev hO:=my 3 4 1
abbrev b3:=a hO hO
abbrev oP:=k b3 cM
abbrev oQ:=h oP oP
abbrev hP:=d oQ oQ
abbrev eS:=d hP hP
lemma R8:M 5 8 32 0 112 36 13 1 0 2 0:=b dO (N (a oO eS))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma eT:M 1 8 32 0 80 20 0 1 0 2 0:=P rfl
abbrev aV:=my 2 4 2
abbrev bE:=l aS aS
abbrev eU:=m aV bE
abbrev eV:=mz 2 4 2
abbrev dP:=g eV aQ
abbrev oR:=e eU dP
abbrev bO:=mz 4 4 3
abbrev oS:=Y 4 0 0 (U (V bO)) (U (l b3 b3))
abbrev hQ:=d oR oS
abbrev oT:=e hQ hQ
abbrev oU:=d oT oT
abbrev oV:=d oU oU
lemma R9:M 5 8 32 0 80 36 18 1 0 2 0:=b eT (N oV)
lemma J8:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma J9:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
abbrev bP:=c J8 J9
lemma Ka:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma Kb:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
abbrev b4:=c Ka Kb
lemma Kc:M 2 2 1 0 0 0 2 1 6 0 0:=R rfl
lemma Kd:M 2 2 1 0 0 0 2 1 6 0 1:=R rfl
abbrev hR:=c Kc Kd
lemma Ke:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma Kf:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev eW:=c Ke Kf
lemma Kg:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma Kh:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
abbrev eX:=c Kg Kh
lemma Ki:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma Kj:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
abbrev hS:=c Ki Kj
lemma Kk:M 2 2 1 0 0 0 2 1 14 0 0:=R rfl
lemma Kl:M 2 2 1 0 0 0 2 1 14 0 1:=R rfl
abbrev hT:=c Kk Kl
lemma Km:M 2 2 1 0 0 0 2 1 16 0 0:=R rfl
lemma Kn:M 2 2 1 0 0 0 2 1 16 0 1:=R rfl
abbrev oW:=c Km Kn
abbrev oX:=b hS (b hT oW)
abbrev cP:=b bP (b b4 (b hR (b eW (b eX oX))))
abbrev hU:=f cP (N (U (V (mz 2 16 2))))
abbrev oY:=mz 7 16 2
abbrev oZ:=mz 5 16 2
abbrev o0:=a oZ oZ
abbrev o1:=a o0 o0
abbrev a3:=j a1 aS
abbrev o2:=m a3 b3
abbrev o3:=mz 5 8 3
abbrev hV:=a o3 o3
abbrev o4:=a hV hV
abbrev o5:=j (E 1 o2 o2) (e o4 o4)
abbrev o6:=w o5 o5
abbrev hW:=mz 3 4 2
abbrev dQ:=j aO aH
abbrev o7:=p hW dQ
abbrev hX:=mz 4 7 1
abbrev dR:=a hX hX
abbrev o8:=a hX dR
abbrev hY:=a dM dM
abbrev o9:=a hY hY
abbrev pA:=l o9 o9
abbrev pB:=e (h (Z 3 1 1 o7 (U o7)) (h o8 o8)) (l pA pA)
abbrev pC:=u pB pB
abbrev pD:=d aU aU
abbrev cQ:=k aF pD
abbrev pE:=mz 7 14 2
abbrev pF:=k hL (i cQ (a pE pE))
abbrev pG:=A 1 pF pF
abbrev pH:=A 2 pG pG
abbrev pI:=L 4 pH pH
lemma Sa:M 16 20 32 32 188 0 159 1 2 0 0:=J 16 (K 8 (K 8 (c (f hU (N (U (V (U (a oY oY)))))) (N (U (V (U (i o1 o1)))))) (N (U (V (L 4 o6 o6))))) (N (U (B 4 pC pC)))) (N (U (C 8 pI pI)))
lemma Kp:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma Kq:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev pJ:=f Kp Kq
abbrev hZ:=b bP (b b4 pJ)
lemma Kr:M 3 2 1 0 0 0 3 1 8 0 0:=R rfl
lemma Ks:M 3 2 1 0 0 0 3 1 8 0 1:=R rfl
abbrev h0:=c Kr Ks
lemma Kt:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma Ku:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
abbrev cR:=c Kt Ku
lemma Kv:M 2 2 1 0 0 0 2 1 13 0 0:=R rfl
lemma Kw:M 2 2 1 0 0 0 2 1 13 0 1:=R rfl
abbrev eY:=c Kv Kw
lemma Kx:M 3 1 2 0 0 3 0 1 15 0 0:=Q rfl
lemma Ky:M 3 1 2 0 0 3 0 1 15 1 0:=Q rfl
abbrev pK:=b cR (b eY (f Kx Ky))
abbrev h1:=b hZ (b h0 pK)
abbrev pL:=my 2 11 0
abbrev pM:=mz 6 8 3
abbrev h2:=a pM pM
abbrev cS:=G 3 aB eK
abbrev a4:=r aE cS
abbrev bF:=j aB aH
abbrev cT:=h bF bF
abbrev b5:=e b2 b2
abbrev eZ:=q hK b5
abbrev h3:=mz 2 8 1
abbrev dS:=e h3 h3
abbrev h4:=q eZ dS
abbrev pN:=my 3 6 0
abbrev pO:=a pN pN
abbrev e0:=mz 6 10 3
abbrev h5:=my 6 10 5
abbrev pP:=a e0 h5
abbrev b6:=q bC bC
abbrev b7:=Y 3 0 0 b6 (U a0)
abbrev pQ:=r aE a4
abbrev e1:=O 3 aE pQ
abbrev h6:=my 6 10 7
abbrev e2:=r cK cS
abbrev pR:=r aE e2
abbrev dT:=j aB aQ
abbrev pS:=h dT dT
abbrev h7:=o h6 (o h6 (h pR pS))
abbrev pT:=o h6 h7
abbrev pU:=B 6 (o (my 6 20 14) (d (E 3 b7 e1) n9)) (C 3 pT pT)
abbrev bQ:=mr 2 6
abbrev pV:=e bQ aE
abbrev cU:=j aB bF
abbrev b8:=j aB cU
abbrev pW:=g pV b8
abbrev pX:=A 1 pW pW
abbrev pY:=u pX pX
abbrev pZ:=A 8 (E 3 h7 h7) (E 4 pY pY)
abbrev bG:=mz 2 9 1
abbrev cV:=e aV aV
abbrev aW:=d cV bA
abbrev dU:=g bG aW
abbrev p0:=g bG dU
abbrev e3:=g bG p0
abbrev h8:=mr 2 9
abbrev p1:=p h8 h8
abbrev p2:=x p1 p1
abbrev h9:=D 8 h8 (F 4 p2 p2)
abbrev p3:=my 9 20 8
abbrev iA:=i (C 9 (h e3 e3) (G 9 bG h9)) (a p3 p3)
abbrev dV:=d aQ aQ
abbrev p4:=d dV dV
abbrev p5:=k aF p4
abbrev p6:=mz 6 18 4
abbrev p7:=mz 11 18 7
abbrev iB:=a iA (h (i p5 (a p6 p6)) (a p7 p7))
lemma Sb:M 16 20 32 96 124 0 59 1 2 0 0:=K 45 (K 46 (J 2 (J 3 (f h1 (N (U (V (d bA (e pL pL)))))) (N (U (V (U (C 3 h2 (h a4 cT))))))) (N (U (V (U (i (p h4 h4) (d (i aU pO) pP))))))) (N (V (U (B 28 (B 9 pU pU) (E 14 pZ pZ)))))) (N (V (A 18 (z (z iA iA) iB) (z iB iB))))
abbrev p8:=m aR (a (mz 7 8 7) (my 7 8 8))
abbrev p9:=d p8 p8
abbrev e4:=i p9 p9
abbrev qA:=a e4 e4
abbrev qB:=a qA qA
lemma Sc:M 16 8 32 0 112 32 64 1 2 2 0:=(N (U (d qB qB)))
abbrev b9:=e b2 aV
abbrev qC:=my 2 4 1
abbrev qD:=e qC qC
abbrev cA:=l b9 qD
abbrev cW:=my 2 4 4
abbrev cX:=g cW aQ
abbrev qE:=l cA cX
abbrev qF:=d qE qE
abbrev qG:=i qF qF
abbrev qH:=a qG qG
abbrev qI:=d qH qH
abbrev qJ:=i qI qI
lemma Sd:M 16 8 32 0 80 32 80 1 2 2 0:=(N (U (d qJ qJ)))
abbrev dW:=d eU eU
abbrev bH:=my 2 4 3
abbrev iC:=g bH bF
abbrev qK:=e dW (d iC iC)
abbrev e5:=i qK qK
abbrev qL:=d e5 e5
abbrev qM:=a qL qL
abbrev qN:=i qM qM
lemma Se:M 16 8 32 0 112 96 48 1 2 2 0:=(N (U (h qN qN)))
abbrev bR:=e aD aD
abbrev iD:=q aJ bR
abbrev qO:=i iD iD
abbrev qP:=m aR (h qO qO)
abbrev qQ:=d qP qP
abbrev qR:=i qQ qQ
abbrev qS:=a qR qR
abbrev qT:=a qS qS
lemma Sf:M 16 8 32 0 80 96 64 1 2 2 0:=(N (U (d qT qT)))
lemma iE:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma KC:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma KD:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev qU:=b KD (N aA)
abbrev qV:=c KC qU
lemma qW:M 1 2 4 0 4 0 0 1 0 3 0:=P rfl
lemma KE:M 1 8 2 0 0 0 0 1 0 5 0:=P rfl
abbrev iF:=my 2 8 8
abbrev e6:=e aR aR
lemma KF:M 1 13 4 0 14 0 9 1 2 0 0:=P rfl
lemma KG:M 1 13 4 0 14 0 9 1 3 0 0:=P rfl
lemma KH:M 1 6 6 0 12 0 2 1 0 0 4:=P rfl
abbrev iG:=mz 6 6 4
abbrev a5:=h aH aH
abbrev cY:=a aK aK
abbrev iH:=l aH cY
abbrev iI:=mr 4 4
abbrev e7:=a iI cX
abbrev qX:=O 1 iH e7
lemma KI:M 1 3 2 0 2 0 0 1 0 0 10:=P rfl
abbrev iJ:=mr 3 3
abbrev e8:=A 1 iJ iJ
lemma KJ:M 1 3 2 0 2 0 0 1 0 0 12:=P rfl
lemma KK:M 1 6 18 0 18 0 3 1 0 0 14:=P rfl
abbrev qY:=h cU cU
abbrev iK:=h e2 qY
abbrev dX:=my 2 7 5
abbrev iL:=G 2 aA (C 1 b1 b1)
abbrev qZ:=D 2 dX (w dX iL)
abbrev e9:=my 3 5 2
abbrev bI:=mz 3 3 3
abbrev a6:=a bI (X 0 0 0 (V bI) bI)
abbrev q0:=m aH a6
abbrev dY:=mz 4 4 1
abbrev iM:=a dY dY
abbrev fA:=my 3 4 3
abbrev q1:=a fA fA
abbrev dZ:=l q1 q1
abbrev q2:=h (w qZ qZ) (m (g e9 q0) (Z 12 0 0 (U (V (U iM))) (V (U dZ))))
lemma KM:M 3 2 1 0 0 0 3 1 4 0 0:=R rfl
lemma KN:M 3 2 1 0 0 0 3 1 4 0 1:=R rfl
abbrev iN:=c KM KN
abbrev fB:=mr 3 5
abbrev iO:=A 1 fB fB
abbrev iP:=w iO iO
abbrev iQ:=mz 5 9 3
abbrev iR:=C 1 dQ dQ
abbrev q3:=l dL dL
abbrev q4:=g iR (d q3 q3)
abbrev cZ:=m aO aF
abbrev d0:=my 3 6 4
abbrev q5:=mz 3 6 2
abbrev iS:=a q5 q5
abbrev q6:=e d0 iS
abbrev q7:=j cZ q6
abbrev q8:=C 1 q7 q7
abbrev iT:=mz 5 5 4
abbrev q9:=j iO (j e9 (a iT eL))
abbrev rA:=s q9 q9
lemma Sg:M 7 13 32 40 66 0 11 1 0 0 0:=I 20 (K 14 (K 2 (K 2 (K 2 (b (b (f (f (c n0 (f iE qV)) (b qW (N b2))) (c (b KE (N (V iF))) (N (V e6)))) KF) KG) (J 2 (b KH (N (a iG (h a5 a5)))) (N (V (p qX qX))))) (f (f (I 2 KI (N (V (U e8)))) (N (U (V (U bF))))) (N (V (U dR))))) (f (f (I 2 KJ (N (V (U e8)))) (N (U (V (U bF))))) (N (V (U dR))))) (J 8 (I 6 KK (N (A 6 (mz 6 18 5) (C 3 iK iK)))) (N (C 4 q2 q2)))) (J 12 (y (c (y (f (c iN (N (U (V (U aB))))) (N (U a6))) (N (V iP))) (N (a iQ (a iQ iQ)))) (N (s q4 q4))) (N (D 8 (s q8 q8) (C 4 rA rA))))
lemma KO:M 1 8 16 0 32 10 0 1 0 2 0:=P rfl
abbrev iU:=mz 8 16 6
abbrev rB:=mz 8 16 3
abbrev rC:=a rB rB
abbrev a7:=my 5 6 3
abbrev rD:=e aT (a aT aT)
abbrev fC:=my 5 8 3
abbrev iV:=a fC fC
abbrev rE:=e fC (a iV iV)
abbrev rF:=k (j a7 (j a7 rD)) (l rE rE)
lemma KP:M 7 8 32 0 112 40 21 1 0 2 0:=b (c (b KO (N iU)) (N rC)) (N (d rF rF))
lemma iW:M 1 8 2 0 0 0 0 1 0 2 0:=P rfl
abbrev d1:=b iW (N (V iF))
abbrev iX:=a (my 4 8 8) (mz 4 8 4)
abbrev rG:=mz 8 16 4
abbrev rH:=c (c (c d1 (N (V iX))) (N (h eQ eQ))) (N (a rG rG))
abbrev iY:=my 5 10 10
abbrev iZ:=d aT (a (mz 5 10 5) iY)
abbrev rI:=a iZ iZ
abbrev rJ:=e rI rI
lemma Sh:M 7 8 32 0 80 40 28 1 0 2 0:=b rH (N (d rJ rJ))
abbrev cB:=my 2 16 8
abbrev c0:=mz 4 6 3
abbrev i0:=i b6 b6
abbrev rK:=a c0 i0
abbrev rL:=q a6 a6
abbrev i1:=i rL rL
abbrev fD:=j aB aU
abbrev c1:=j aB (j aB fD)
abbrev rM:=mz 7 9 7
abbrev rN:=a rM (a rM (my 7 9 9))
abbrev rO:=d rN rN
abbrev d2:=Z 2 0 0 (U (V (U aA))) b5
abbrev d3:=j a1 d2
abbrev fE:=F 1 d3 d3
abbrev rP:=d fE (a (my 4 10 10) (mz 4 10 4))
abbrev rQ:=x rP rP
abbrev i2:=X 8 0 8 (mz 16 16 15) (V (F 4 rQ rQ))
abbrev i3:=X 12 0 0 (V dY) iM
abbrev fF:=mz 4 4 4
abbrev rR:=my 2 3 0
abbrev c2:=e rR rR
abbrev aX:=d aF c2
abbrev cC:=e aX aX
abbrev rS:=l (e (mr 4 7) (m iH i3)) (j fF (e cC cC))
abbrev rT:=L 1 rS rS
abbrev rU:=s rT rT
abbrev rV:=F 4 rU rU
lemma Si:M 16 13 32 32 74 0 111 1 2 0 0:=J 16 (J 16 (c (c (f (c cP (N (U (V (g cB (a (mz 5 16 5) (my 5 16 16))))))) (N (U (V (my 8 16 15))))) (N (U (V (k rK (h i1 i1)))))) (N (U (g (d c1 c1) (i rO rO))))) (N (U (C 8 i2 i2)))) (N (U (C 8 rV rV)))
abbrev fG:=mr 2 16
abbrev i4:=e (mz 2 16 1) cB
abbrev cD:=e aL aV
abbrev rW:=G 2 cD (L 1 cD cD)
abbrev fH:=o cJ rW
abbrev i5:=t dI fH
abbrev i6:=r dI i5
abbrev fI:=mz 5 5 5
abbrev rX:=a fI (a fI (X 0 0 0 (V fI) fI))
abbrev rY:=X 6 0 0 (V a2) a2
abbrev rZ:=j aS rY
abbrev r0:=mz 6 7 3
abbrev bJ:=d aF cV
abbrev bS:=i bJ bJ
abbrev bT:=i bJ bS
abbrev i7:=a r0 bT
abbrev fJ:=my 2 5 3
abbrev i8:=q hH bC
abbrev d4:=D 1 fJ i8
abbrev cE:=mz 3 5 2
abbrev i9:=a cE cE
abbrev r1:=e i9 i9
abbrev c3:=j aL eU
abbrev r2:=e dP dP
abbrev r3:=j iI r2
abbrev r4:=my 9 13 11
abbrev jA:=p aL aL
abbrev r5:=Z 0 0 2 (U (V (U aA))) jA
abbrev r6:=q r5 dS
abbrev r7:=a (mz 5 6 5) (my 5 6 6)
abbrev r8:=H 5 bA eO
abbrev jB:=mz 2 6 2
abbrev jC:=g jB aT
abbrev r9:=o iG e1
abbrev jD:=o iG r9
abbrev cF:=mz 3 9 2
abbrev sA:=a cF cF
abbrev sB:=a c0 c0
abbrev sC:=e sB sB
abbrev sD:=e (e c1 sA) (Z 12 0 0 (U (V (U dZ))) sC)
abbrev c4:=G 3 aB dN
abbrev jE:=d a6 a6
abbrev sE:=g c4 jE
abbrev jF:=mz 5 7 3
abbrev sF:=G 3 e9 sE
abbrev sG:=D 9 (my 3 27 21) (C 6 (d sE (a jF (a jF jF))) (C 3 sF sF))
abbrev sH:=B 9 sG sG
abbrev sI:=d rY (e bH b9)
abbrev sJ:=e (mr 3 7) sI
abbrev sK:=p sJ sJ
abbrev sL:=u sK sK
abbrev fK:=mz 3 7 2
abbrev sM:=a fK fK
abbrev sN:=e fK sM
abbrev jG:=mz 3 11 2
abbrev c5:=q bR bR
abbrev fL:=Z 2 0 0 aJ (U aJ)
abbrev c6:=i fL fL
abbrev fM:=a bO c6
abbrev sO:=mr 3 4
abbrev sP:=o fA dH
abbrev sQ:=G 6 sO (E 3 sP sP)
abbrev sR:=F 7 (q (q a6 sN) (e jG (a jG jG))) (C 7 (a (mz 4 10 3) (i c5 c5)) (C 7 fM sQ))
abbrev sS:=A 7 sR sR
lemma Sj:M 16 13 32 96 10 0 25 1 2 0 0:=K 87 (J 5 (J 3 (c (n cP (N (U (V (U fG))))) (N (U (V i4)))) (N (U (V (d i6 (h rX rX)))))) (N (U (V (U (H 4 (a (m d3 (h rZ rZ)) i7) (t (j d4 (h r1 r1)) (G 2 c3 (E 1 r3 r3))))))))) (N (U (B 72 (H 6 (z r4 (z r4 (F 5 (x r6 r6) (C 5 r7 r8)))) (i (C 6 (a jC jC) (C 3 jD jD)) (d sD sD))) (B 36 (F 18 sH sH) (G 28 (A 4 sL sL) (B 14 sS sS))))))
lemma K7:M 1 2 2 0 0 0 0 1 0 8 0:=P rfl
abbrev jH:=c (b K7 (N aC)) (N (U (V (U aA))))
lemma K8:M 1 4 2 0 0 0 0 1 0 10 0:=P rfl
abbrev sT:=my 4 6 1
abbrev bK:=p bH a3
abbrev fN:=p dJ bK
abbrev sU:=L 1 fN fN
lemma La:M 1 4 2 0 0 0 2 1 0 0 3:=P rfl
abbrev sV:=my 2 5 0
abbrev sW:=d bA (e sV sV)
abbrev d5:=Z 2 0 0 (U (V (U aA))) (V (U aA))
abbrev fO:=Z 0 0 1 (V d5) (U cD)
lemma Lb:M 1 2 2 0 2 0 0 1 8 0 0:=P rfl
lemma Lc:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
lemma Ld:M 1 6 2 0 6 0 1 1 0 0 5:=P rfl
abbrev c7:=e h3 aR
abbrev sX:=my 8 14 5
abbrev jI:=a sX sX
lemma Le:M 1 6 2 0 6 0 1 1 0 0 7:=P rfl
lemma Lf:M 2 2 1 0 0 0 2 1 18 0 0:=R rfl
lemma Lg:M 2 2 1 0 0 0 2 1 18 0 1:=R rfl
lemma Lh:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma Li:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
lemma Lj:M 3 2 1 0 0 0 3 1 22 0 0:=R rfl
lemma Lk:M 3 2 1 0 0 0 3 1 22 0 1:=R rfl
abbrev c8:=g aE bD
abbrev jJ:=e c8 c8
abbrev fP:=L 3 aH b0
abbrev sY:=G 1 fP e7
abbrev sZ:=C 4 jJ (G 4 bE sY)
abbrev jK:=g jB aU
abbrev bU:=my 3 6 3
abbrev s0:=L 1 cZ cZ
abbrev fQ:=G 2 cZ s0
abbrev jL:=r bU fQ
abbrev jM:=my 6 10 10
abbrev aY:=k aF dV
abbrev jN:=g aY (e aY aY)
abbrev s1:=my 7 15 5
abbrev aG:=mz 2 7 1
abbrev fR:=g aG bJ
abbrev jO:=mz 7 7 5
abbrev s2:=a jO (a jO jO)
abbrev s3:=a s2 s2
lemma Lo:M 1 2 2 0 0 0 0 1 0 0 9:=P rfl
abbrev s4:=my 7 14 5
abbrev s5:=mz 14 16 5
lemma Lp:M 1 2 9 0 0 0 0 1 0 0 11:=P rfl
abbrev fS:=mz 4 9 3
abbrev s6:=G 6 bU (G 6 aU (E 3 fQ fQ))
lemma Lr:M 1 6 12 0 12 0 3 1 0 0 20:=P rfl
abbrev c9:=H 3 aF dN
abbrev s7:=my 2 12 0
abbrev jP:=a e0 e0
abbrev jQ:=i b8 b8
abbrev fT:=mz 2 10 1
abbrev jR:=e fT fT
abbrev s8:=s jR (q eN bD)
abbrev s9:=A 4 (my 4 21 12) (w s8 s8)
abbrev tA:=mz 7 7 2
abbrev jS:=a tA tA
abbrev tB:=my 3 7 3
abbrev tC:=j b0 q0
abbrev tD:=r tB tC
abbrev cG:=my 4 7 3
abbrev tE:=B 4 cG sY
abbrev fU:=mz 14 17 9
abbrev tF:=a fU (a fU fU)
abbrev a8:=my 13 14 5
abbrev jT:=a a8 a8
abbrev tG:=a a8 jT
abbrev tH:=j aO dT
abbrev tI:=l i3 i3
abbrev tJ:=m (p tH tH) tI
abbrev jU:=my 3 14 5
abbrev jV:=h a6 a6
abbrev tK:=d jV jV
abbrev jW:=my 3 14 11
abbrev dA:=a (mz 3 7 3) (my 3 7 7)
abbrev tL:=d c9 dA
abbrev tM:=r jW (t jW (o jW tL))
abbrev Lx:=G 13 a8 (G 13 a8 (G 13 a8 (O 13 tG (B 13 a8 (A 13 a8 (A 13 jT (A 13 tG (D 9 (A 4 (my 6 14 11) (s tJ tJ)) (B 6 (r jU (r jU (r jU (j b0 tK)))) (t tM tM))))))))))
lemma Sk:M 25 14 32 76 60 0 135 1 0 0 0:=K 46 (K 2 (I 17 (n (n (b (K 5 (I 4 (f (f n3 jH) (c (b K8 (N (V cW))) (N (V (U aV))))) (J 4 (c (f hZ (N (U (V (U (a sT sT)))))) (N (V (U (mz 6 6 2))))) (N (V (U (u sU sU)))))) (J 5 (b (b La (N (V eV))) (N (U (V (U cC))))) (N (V (U (D 5 sW (H 3 (F 1 fO fO) hG))))))) (f (c (f (b Lb Lc) (N (U aJ))) (N (V b3))) (N (V (a iY iY))))) (b (f (I 1 Ld (N (V bQ))) (N (V c7))) (N (V (U jI))))) (b (f (I 1 Le (N (V bQ))) (N (V c7))) (N (V (U jI))))) (J 7 (K 6 (J 4 (c (f (b (b eX hS) (b hT (b oW (b (c Lf Lg) (b (f Lh Li) (c Lj Lk)))))) (N (U (V (my 2 15 14))))) (N (U (V (U (my 3 15 6)))))) (N (U (V (U sZ))))) (N (U (V (U (j (O 3 pQ (t (g jB jK) (r bU jL))) (e jM (a jM (a jM (a (mz 6 10 6) jN)))))))))) (N (U (V (D 7 s1 (D 7 s1 (j (D 7 fK (D 7 fR sQ)) (l s3 s3))))))))) (b (b (f (J 2 (b Lo (N (V aC))) (N (V jA))) (N (V (U dS)))) (N (V (U (a s4 s4))))) (N (U (V (U (a s5 s5))))))) (I 13 (I 7 (J 11 (K 9 (I 6 (f (b Lp (N (mz 2 9 2))) (N (a fS fS))) (N s6)) (I 9 Lr (N (z (mz 6 12 5) (H 9 (e aU aU) (G 9 bU (D 6 c9 (t c9 c9)))))))) (N (A 8 (r (d aW (e s7 s7)) (C 3 jP (k (r cK e2) jQ))) (F 4 s9 s9)))) (N (j (C 7 (a (h sI (j cW cC)) jS) (B 4 tD tE)) (a fU (a tF tF))))) (N (G 13 a8 (G 13 a8 Lx))))
abbrev jX:=h bS bS
abbrev jY:=g (mz 2 8 2) jX
abbrev fV:=d jY jY
abbrev jZ:=d fV fV
abbrev tN:=k a5 (a (my 6 13 13) (mz 6 13 6))
abbrev tO:=g (my 4 16 9) (a tN tN)
abbrev tP:=e tO tO
abbrev j0:=d tP tP
abbrev aI:=mz 2 13 1
abbrev j1:=e aE aE
abbrev d6:=d j1 bJ
abbrev tQ:=j aI (j aI (j aI (m aI (g aI (g aI (g aI (g aI (g aI (g aI (g aI (g aI (g aI (g aI d6)))))))))))))
abbrev tR:=a tQ tQ
abbrev tS:=a tR tR
lemma Sl:M 25 8 32 0 112 76 93 1 0 2 0:=b (b (b dO (N (a jZ oO))) (N j0)) (N (U (d tS tS)))
lemma LC:M 1 2 3 0 2 0 0 1 0 2 0:=P rfl
abbrev tT:=h aS aS
lemma LD:M 1 6 2 0 0 0 0 1 0 4 0:=P rfl
abbrev dB:=my 3 6 5
abbrev j2:=my 2 8 5
abbrev tU:=j aC aF
abbrev j3:=Z 3 0 0 (V (Z 1 0 0 (U (V d5)) (V d5))) (V (U tU))
abbrev fW:=my 2 9 6
abbrev fX:=q bC bD
abbrev dC:=a (mz 3 6 3) (my 3 6 6)
abbrev j4:=g aE dC
abbrev j5:=j aE (h j4 j4)
abbrev tV:=mz 4 9 2
abbrev fY:=a tV tV
abbrev tW:=d (e fS (a fS p0)) (e fY fY)
abbrev j6:=j cA r2
abbrev tX:=k aF dC
abbrev fZ:=d dP dP
abbrev j7:=e fZ fZ
abbrev tY:=j (a cG cG) (k (m (e b8 b8) j6) (g (e tX tX) j7))
abbrev tZ:=e tY tY
abbrev d7:=mz 7 13 2
abbrev j8:=mz 6 6 1
abbrev d8:=my 5 6 5
abbrev t0:=a d8 (a d8 d8)
abbrev t1:=l t0 t0
abbrev d9:=mz 7 7 6
abbrev bV:=g aG fR
abbrev t2:=g aG bV
abbrev t3:=g aG t2
abbrev t4:=a (my 13 16 15) (j d7 (j d7 (m (a d7 (a d7 d7)) (m (g (my 6 11 10) (j j8 (Z 30 0 0 (U (V (U t1))) (V (U t1))))) (j (a jS jS) (a d9 (a d9 (a d9 (a d9 (X 7 0 0 d9 (V (m aG t3))))))))))))
abbrev t5:=d t4 t4
lemma Sm:M 25 8 32 0 80 76 118 1 0 2 0:=b (b (c (c (c (f (b LC (N (U (V tT)))) (b (b (c (b LD (N (V cO))) (N (V (U aE)))) (N (V dB))) (N (V c8)))) (N (V (U (g j2 (h j3 j3)))))) (N (g (g fW (i fX fX)) (a (mz 6 9 5) (a j5 j5))))) (N (a (mz 8 18 5) (e tW tW)))) (N (d tZ tZ))) (N (U t5))
lemma LL:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma LM:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma LN:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma LO:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
abbrev j9:=c LN LO
abbrev t6:=my 4 7 1
abbrev t7:=a t6 t6
lemma LP:M 2 2 1 0 0 0 2 1 9 0 0:=R rfl
lemma LQ:M 2 2 1 0 0 0 2 1 9 0 1:=R rfl
abbrev bW:=c LP LQ
lemma LR:M 7 6 1 0 1 0 28 1 11 0 0:=R rfl
lemma LS:M 3 6 1 0 1 0 12 1 11 0 1:=R rfl
abbrev f0:=mz 3 6 1
abbrev kA:=a f0 f0
lemma LU:M 4 2 1 0 0 0 4 1 14 0 1:=R rfl
abbrev f1:=j a1 cN
abbrev t8:=my 3 14 0
abbrev t9:=j f1 (i cQ (a t8 t8))
abbrev uA:=A 1 t9 t9
abbrev uB:=C 1 e7 e7
abbrev kB:=my 4 8 3
abbrev uC:=D 1 bH bK
abbrev uD:=j uC oR
abbrev uE:=E 1 uD uD
abbrev uF:=E 4 (j uB (j kB (i j7 j7))) (u uE uE)
abbrev kC:=m aD bM
abbrev uG:=d kC kC
abbrev kD:=a (mz 3 5 3) (my 3 5 5)
abbrev uH:=d aQ kD
abbrev uI:=mz 6 11 3
abbrev uJ:=C 3 (X 4 0 0 (V bO) bO) a4
abbrev f2:=mz 8 10 6
abbrev uK:=l cA cA
abbrev eA:=d uK uK
abbrev kE:=mz 3 4 3
abbrev kF:=my 3 4 4
abbrev uL:=a kE kF
abbrev dD:=m aV uL
abbrev uM:=j aL dD
abbrev uN:=A 1 uM uM
abbrev uO:=F 10 (a (D 5 (my 2 20 15) (d (H 5 bB hI) uG)) (d (i uH uH) (a uI uI))) (C 4 (a (F 3 uJ uJ) (a f2 f2)) (B 4 (Z 10 0 0 (U (V (U cA))) eA) (s uN uN)))
abbrev uP:=a bT bT
abbrev kG:=my 5 7 6
abbrev uQ:=a kG (a kG kG)
abbrev uR:=h uQ uQ
abbrev uS:=h (j bT (l uP uP)) (a uR uR)
abbrev uT:=h uS uS
lemma Sn:M 16 14 32 32 104 0 111 1 2 0 0:=K 15 (J 12 (y (I 1 (f (c (b bP (b (f LL LM) j9)) (N (U (V iD)))) (N (U (V (e t7 t7))))) (I 1 (f (c bW (N (U aJ))) (N (a fF fF))) (n LR (I 1 (c LS (N (V (U kA)))) (f (c (n LU (N (U (V (U aL))))) (N (U (V (U aV))))) (N (V (U dZ)))))))) (N (U (V (w uA uA))))) (N (U (V (A 6 uF uF))))) (N (U (e uO (a uT uT))))
abbrev uU:=q (e aO aB) bR
abbrev f3:=q uU dS
abbrev uV:=d eK (a (mz 3 11 3) (my 3 11 11))
abbrev uW:=r cB uV
abbrev eB:=h c6 c6
abbrev uX:=a eB eB
abbrev f4:=mz 4 6 1
abbrev uY:=a f4 f4
abbrev uZ:=s uX (j (F 1 a3 a3) (e uY uY))
abbrev u0:=t cJ fH
abbrev u1:=mz 4 5 1
abbrev f5:=a u1 u1
abbrev u2:=Z 4 0 0 (U (V (U bO))) (e f5 f5)
abbrev u3:=e f4 (a f4 cC)
abbrev u4:=my 2 16 9
abbrev u5:=G 3 aB c4
abbrev u6:=a (mz 3 9 3) (my 3 9 9)
abbrev u7:=d u5 u6
abbrev u8:=r u4 u7
abbrev u9:=o u8 u8
abbrev vA:=F 12 (d (l u0 u2) (l u3 u3)) (B 6 u9 u9)
abbrev vB:=d fO c7
abbrev kH:=i b6 b7
abbrev kI:=d b0 kD
abbrev vC:=my 3 8 4
abbrev eC:=my 5 14 11
abbrev kJ:=h bB bB
abbrev kK:=j aD kJ
abbrev vD:=d hI kK
abbrev kL:=my 5 7 4
abbrev kM:=a kL kL
abbrev vE:=a kM kM
abbrev vF:=d vE vE
abbrev vG:=v (F 3 (F 1 vB vB) (H 3 kH (i kI (a vC vC)))) (i (v eC (v eC vD)) vF)
abbrev vH:=E 10 vG vG
lemma So:M 16 14 32 96 40 0 23 1 2 0 0:=K 55 (K 30 (J 4 (J 6 (n h1 (N (U (V f3)))) (N (U (V (o uW uW))))) (N (U (V (U (w uZ uZ)))))) (N (U (V (U (A 15 vA vA)))))) (N (U (B 40 uO (A 20 vH vH))))
lemma L2:M 2 23 1 0 0 0 22 1 0 0 0:=R rfl
lemma L3:M 2 23 1 0 0 0 22 1 0 0 1:=R rfl
lemma L4:M 1 23 2 0 22 0 10 1 0 0 2:=P rfl
lemma L6:M 1 23 4 0 22 0 17 1 2 0 0:=P rfl
lemma L7:M 1 23 4 0 22 0 17 1 3 0 0:=P rfl
lemma L8:M 1 23 4 0 22 0 17 1 4 0 0:=P rfl
lemma L9:M 5 23 1 0 8 0 73 1 0 0 4:=R rfl
lemma Ma:M 5 23 1 0 8 0 73 1 0 0 5:=R rfl
lemma Mb:M 5 23 1 0 8 0 73 1 0 0 6:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Mc:M 1 23 25 0 200 0 13 1 0 0 7:=P rfl
abbrev vI:=mz 23 25 15
abbrev vJ:=a vI vI
lemma Md:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma Me:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
abbrev kN:=q eJ b5
abbrev f6:=e aI aI
abbrev vK:=a (my 6 7 7) (mz 6 7 6)
abbrev kO:=k (E 1 b1 b1) iX
abbrev vL:=a (mz 7 10 7) (my 7 10 10)
abbrev kP:=E 7 (E 4 (k a4 vK) (x kO kO)) (h (F 4 (d dN dA) (s fE fE)) (k bJ vL))
abbrev vM:=my 16 23 10
abbrev kQ:=a vM vM
lemma Mj:M 2 1 2 0 0 2 0 1 7 0 0:=Q rfl
lemma Mk:M 2 1 2 0 0 2 0 1 7 1 0:=Q rfl
lemma Ml:M 2 1 2 0 0 2 0 1 9 0 0:=Q rfl
lemma Mm:M 2 1 2 0 0 2 0 1 9 1 0:=Q rfl
abbrev vN:=f Ml Mm
lemma Sp:M 11 23 32 48 198 0 85 1 0 0 0:=I 16 (I 16 (I 16 (c (c (c (c (b (b (b (c L2 (c L3 (b L4 (N (V (my 2 23 12)))))) L6) L7) L8) L9) Ma) Mb) (b Mc (N (a vJ vJ)))) (c (K 14 (f (J 2 (f (f Md Me) (N (U aA))) (N (V kN))) (N (V f6))) (N (V kP))) (N (V kQ)))) (c (K 14 (f (J 2 (f (f Mj Mk) (N (U aA))) (N (V kN))) (N (V f6))) (N (V kP))) (N (V kQ)))) (c (K 14 (f (J 2 (f vN (N (U aA))) (N (V kN))) (N (V f6))) (N (V kP))) (N (V kQ)))
abbrev vO:=c d1 (N (V (U aR)))
abbrev vP:=e d2 d2
abbrev vQ:=h vP vP
abbrev vR:=mz 8 19 4
abbrev vS:=c (c vO (N (h vQ vQ))) (N (a vR vR))
lemma Sq:M 11 8 32 0 112 48 37 1 0 2 0:=b (b vS (N eS)) (N j0)
abbrev vT:=e fX fX
abbrev kR:=mz 8 16 5
abbrev kS:=a kR kR
abbrev vU:=k bT vL
abbrev vV:=a vU vU
abbrev vW:=e vV vV
lemma Sr:M 11 8 32 0 80 48 48 1 0 2 0:=b (c (b (c (c d1 (N (V eQ))) (N (i vT vT))) (N (a iU iU))) (N (a kS kS))) (N (d vW vW))
lemma Mn:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma Mo:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
abbrev vX:=b eW (b eX (b hS (b hT (f Mn Mo))))
abbrev kT:=b hZ vX
abbrev f7:=k aS kA
abbrev vY:=A 1 (j aR (a (my 8 9 9) (mz 8 9 8))) (g (d (g aL b9) kA) jN)
abbrev kU:=m aL tT
abbrev vZ:=mz 8 8 8
abbrev v0:=k (E 1 kU kU) (X 0 0 0 vZ (V vZ))
abbrev v1:=e hO b3
abbrev v2:=h v1 v1
abbrev v3:=m i0 (e v2 v2)
abbrev v4:=h v3 v3
abbrev v5:=r aU fQ
abbrev kV:=O 3 bU v5
abbrev kW:=my 3 13 0
abbrev v6:=j a6 (e kW (a kW kW))
abbrev kX:=mz 3 11 1
abbrev v7:=d (a eI cU) (e kX (a kX kX))
abbrev v8:=i v7 v7
abbrev v9:=e (a (d kV jN) (i v6 v6)) (a v8 v8)
abbrev kY:=mz 8 10 7
abbrev kZ:=mr 2 10
abbrev wA:=e eM aD
abbrev f8:=F 1 wA wA
abbrev f9:=D 4 kZ (s f8 f8)
abbrev k0:=D 5 aP f9
abbrev wB:=mz 2 10 2
abbrev gA:=g wB aY
abbrev gB:=g wB gA
abbrev wC:=a gB gB
abbrev gC:=mz 3 10 2
abbrev k1:=a gC gC
abbrev wD:=a d8 dK
abbrev wE:=a a7 a7
abbrev wF:=a a7 wE
abbrev wG:=g (i k1 aY) (l (e wD wD) (l wF wF))
abbrev wH:=e (d (v kY (v kY (v kY (F 5 jR k0)))) (e wC wC)) (d wG wG)
abbrev wI:=my 10 12 8
abbrev k2:=a h5 h5
abbrev wJ:=e k1 k1
abbrev gD:=e wJ wJ
abbrev wK:=e gD gD
abbrev wL:=l (a (v wI (v wI (h k0 k2))) (h gD gD)) (l wK wK)
lemma Ss:M 16 23 32 32 214 0 191 1 2 0 0:=K 20 (J 6 (J 4 (K 2 (f kT (N (U (V (U (d f7 f7)))))) (N (U (V (E 1 vY vY))))) (N (U (V (a (u v0 v0) (h v4 v4)))))) (N (U (V (t v9 v9))))) (N (V (L 10 (B 5 wH wH) (L 5 wL wL))))
abbrev gE:=my 4 16 6
abbrev wM:=g bG (g bG (g bG e3))
abbrev aN:=mz 2 17 1
abbrev eD:=d e6 aW
abbrev k3:=g aN (g aN (g aN (g aN (g aN (g aN eD)))))
abbrev wN:=c (c (c kT (N (U (V (a gE gE))))) (N (U (V (h wM wM))))) (N (U (i k3 k3)))
abbrev wO:=mr 3 8
abbrev wP:=m b8 i1
abbrev wQ:=m (A 1 wO wO) wP
abbrev wR:=s wQ wQ
abbrev wS:=C 4 wR wR
abbrev k4:=q bC b5
abbrev k5:=e k4 k4
abbrev wT:=j aV k5
abbrev k6:=d wT wT
abbrev wU:=g f3 k6
abbrev wV:=A 1 wU wU
abbrev wW:=w wV wV
abbrev wX:=F 4 wW wW
abbrev k7:=i aX aX
abbrev wY:=C 1 (l kU oS) (a (m cD dD) k7)
abbrev wZ:=x wY wY
abbrev w0:=E 4 wZ wZ
abbrev w1:=C 8 w0 w0
abbrev w2:=A 16 w1 w1
lemma St:M 16 23 32 96 150 0 85 1 2 0 0:=J 64 (J 16 (J 16 wN (N (U (F 8 wS wS)))) (N (U (E 8 wX wX)))) (N (U (B 32 w2 w2)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Mr:M 1 3 32 0 30 0 0 1 0 0 0:=P rfl
lemma Ms:M 2 2 1 0 0 0 2 1 1 0 0:=R rfl
lemma Mt:M 2 2 1 0 0 0 2 1 1 0 1:=R rfl
abbrev w3:=c Ms Mt
abbrev w4:=c w3 (N (U (V (U aA))))
lemma Mu:M 4 1 3 0 1 4 0 1 3 0 0:=Q rfl
lemma Mv:M 4 2 1 0 0 0 4 1 3 1 1:=R rfl
abbrev w5:=e (my 2 5 4) cN
abbrev w6:=j aO aQ
abbrev gF:=g bH fL
abbrev w7:=l bK aQ
abbrev w8:=O 1 gF w7
abbrev k8:=my 2 6 4
abbrev w9:=j aO cU
abbrev xA:=D 1 k8 w9
abbrev xB:=E 1 xA xA
lemma My:M 3 2 1 0 0 0 3 1 7 0 0:=R rfl
lemma Mz:M 3 2 1 0 0 0 3 1 7 0 1:=R rfl
abbrev k9:=my 3 5 3
abbrev lA:=t k9 dN
abbrev xC:=l aH aH
abbrev xD:=d xC xC
abbrev lB:=Z 3 0 0 (V (U aH)) (U (V (U aH)))
abbrev xE:=d lB lB
abbrev xF:=d xE xE
lemma MA:M 3 2 1 0 0 0 3 1 10 0 0:=R rfl
lemma MB:M 3 2 1 0 0 0 3 1 10 0 1:=R rfl
abbrev xG:=c MA MB
lemma MC:M 1 7 4 0 14 0 0 1 0 3 0:=P rfl
abbrev xH:=D 2 fJ (F 1 i8 i8)
abbrev xI:=L 4 (r k9 (O 3 aQ fP)) (A 2 xH xH)
abbrev gG:=g aG bS
abbrev lC:=mz 7 7 3
abbrev xJ:=a (i fD (j b9 f5)) (a lC (a lC lC))
abbrev xK:=G 3 aB u5
abbrev xL:=a (mz 3 16 3) (my 3 16 16)
abbrev lD:=mz 4 16 2
abbrev xM:=e fG cB
abbrev xN:=A 2 lD (p xM xM)
abbrev xO:=mz 5 7 5
abbrev lE:=a xO (my 5 7 7)
abbrev xP:=a lE lE
abbrev xQ:=l xP xP
abbrev xR:=d xQ xQ
lemma MH:M 3 1 3 0 0 1 2 1 0 10 0:=Q rfl
lemma MI:M 3 1 3 0 0 1 2 1 0 11 0:=Q rfl
lemma MJ:M 1 4 3 0 4 0 0 1 0 12 0:=P rfl
lemma MK:M 1 8 2 0 0 0 0 1 0 16 0:=P rfl
abbrev xS:=j a1 b6
abbrev lF:=D 1 dX xS
abbrev xT:=j bK (e dT dT)
abbrev xU:=E 1 xT xT
abbrev lG:=g dX k4
abbrev xV:=m cS (a a7 aT)
abbrev xW:=e lG lG
abbrev xX:=d (O 3 lG xV) (h xW xW)
abbrev xY:=p bQ bQ
abbrev xZ:=D 2 aE xY
abbrev x0:=O 5 a7 (B 5 a7 (v a7 (t xZ n5)))
abbrev dE:=mz 4 5 2
abbrev x1:=L 3 (p a3 a3) (O 3 dJ fP)
abbrev x2:=G 5 dE (O 5 dE x1)
abbrev x3:=G 5 wE (O 5 a7 (v d8 x2))
abbrev gH:=g aP jR
abbrev x4:=g aL cV
abbrev lH:=L 1 x4 x4
abbrev x5:=e (v e0 (D 5 gH (C 3 lH fH))) (a k2 k2)
abbrev x6:=h bN bN
abbrev lI:=C 10 (h x6 x6) (E 5 (D 5 aP (D 5 fT f9)) (F 5 (d cM cM) f9))
abbrev x7:=my 5 32 16
lemma Su:M 13 24 32 116 160 0 0 1 0 0 0:=J 81 (J 21 (I 3 (I 3 (I 8 Mr (y (K 2 (K 2 (b (f w4 (N (U eH))) (f Mu (c (N (U (V (U aV)))) (c Mv (N (U (V (U aV)))))))) (N (U (V (O 2 w5 (p w6 w6)))))) (N (U (E 1 w8 w8)))) (N (U (A 4 (mz 6 16 4) (s xB xB)))))) (c (c (K 3 (f (c (c My Mz) (N (U (V (U aB))))) (N (U (V bI)))) (N lA)) (N xD)) (N xF))) (c (c (K 3 (f (c xG (N (U (V (U aB))))) (N (U (V bI)))) (N lA)) (N xD)) (N xF))) (I 7 (c (K 7 (K 7 (b MC (N (V (e bS bS)))) (N (V xI))) (N (O 7 gG xI))) (N (j gG (d xJ xJ)))) (N (U (e (D 4 (o (my 3 32 26) (d (d xK dV) xL)) (s xN xN)) (d xR xR)))))) (I 65 (K 6 (y (K 2 (J 2 (K 2 (f MH (f MI (b MJ (N (V bE))))) (N (V (U (C 1 cZ cZ))))) (K 2 (b MK (N (V dS))) (N (V (U (C 1 fN fN)))))) (N (V (U (w (my 3 14 8) (C 1 lF lF)))))) (N (V (u xU xU)))) (N (F 3 xX xX))) (N (B 35 (C 10 (E 10 (D 10 pP (L 5 x0 x0)) (L 5 x3 x3)) (E 5 x5 x5)) (A 25 lI (A 15 lI (v lI (i (d (d eO (a (mz 5 9 5) (my 5 9 9))) (a (mz 5 18 5) (my 5 18 18))) (a x7 x7))))))))
abbrev x8:=my 3 16 7
abbrev x9:=a x8 x8
abbrev yA:=e x9 x9
abbrev yB:=a hP (i yA yA)
lemma Sv:M 13 8 32 0 112 116 29 1 0 2 0:=b (b dO (N (d yB yB))) (N j0)
abbrev yC:=b rH (N oV)
abbrev yD:=my 6 7 2
abbrev yE:=k (a yD yD) (g aP (h dK dK))
abbrev yF:=a yE yE
abbrev yG:=e yF yF
lemma Sw:M 13 8 32 0 80 116 42 1 0 2 0:=b yC (N (d yG yG))
abbrev yH:=j hJ (m hJ u2)
abbrev yI:=g aP (a (mz 3 10 3) (my 3 10 10))
abbrev lJ:=l gF gF
abbrev yJ:=e dR dR
abbrev yK:=e yI (Z 4 0 0 (U (V (U lJ))) yJ)
abbrev yL:=d (e (g bQ c8) (l fM fM)) yK
abbrev eE:=mz 6 6 3
abbrev yM:=k xY (a eE eE)
abbrev yN:=mz 3 14 1
abbrev yO:=i cQ (a yN yN)
abbrev yP:=a yO yO
abbrev yQ:=e yP yP
abbrev yR:=y (K 2 (f (K 2 cP (N (U (V (i (p fG fG) (g cB xL)))))) (N (U (V (k hQ (h yH yH)))))) (N (U (V (p yL yL))))) (N (U (g (s yM yM) (h yQ yQ))))
abbrev yS:=j eV bM
abbrev lK:=h yS yS
abbrev yT:=d lK lK
abbrev bX:=e bG bG
abbrev yU:=d xS bX
abbrev yV:=s (a yT yT) (e (F 1 yU yU) (d eA eA))
abbrev yW:=w yV yV
abbrev yX:=J 8 yR (N (U (F 4 yW yW)))
abbrev yY:=e a5 a5
abbrev yZ:=my 10 12 7
abbrev lL:=a yZ yZ
abbrev y0:=h (u (l yY yY) (g fE tI)) (a lL lL)
abbrev y1:=A 2 y0 y0
abbrev y2:=B 4 y1 y1
lemma Sx:M 16 24 32 32 244 0 191 1 2 0 0:=J 16 yX (N (U (C 8 y2 y2)))
lemma MS:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma MT:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev y3:=b bP (b b4 (f MS MT))
lemma MU:M 2 1 2 0 0 2 0 1 11 0 0:=Q rfl
lemma MV:M 2 1 2 0 0 2 0 1 11 1 0:=Q rfl
lemma MW:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma MX:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
abbrev y4:=f MW MX
lemma MY:M 3 2 1 0 0 0 3 1 15 0 0:=R rfl
lemma MZ:M 3 2 1 0 0 0 3 1 15 0 1:=R rfl
abbrev y5:=b y4 (c MY MZ)
abbrev y6:=mz 4 8 1
abbrev gI:=a y6 y6
abbrev y7:=a cJ cJ
abbrev lM:=d e2 y7
abbrev y8:=my 8 12 3
abbrev lN:=mz 6 12 3
abbrev y9:=e a0 aX
abbrev zA:=m a0 y9
abbrev zB:=a lN lN
abbrev zC:=e (o (my 6 12 6) (o lN (k hG zA))) (a zB zB)
abbrev zD:=t zC zC
abbrev zE:=D 2 fJ r5
abbrev zF:=mz 6 8 2
abbrev zG:=a zF zF
abbrev lO:=a fA bF
abbrev zH:=h lO lO
abbrev zI:=mz 3 10 1
abbrev zJ:=a zI zI
abbrev zK:=i aY zJ
abbrev zL:=h cC cC
abbrev lP:=r aX cL
abbrev gJ:=j aH jV
abbrev zM:=e gJ gJ
abbrev zN:=t (e (d (E 4 b8 (u zE zE)) zG) (d (e zH zH) (a zK zK))) (t (my 6 16 6) (a (C 3 zL (O 3 a0 lP)) (d zM zM)))
abbrev gK:=d cT cT
abbrev zO:=q pV a0
abbrev lQ:=s gK (p zO zO)
abbrev cH:=my 2 12 6
abbrev zP:=mz 4 12 3
abbrev cI:=i aW aW
abbrev zQ:=z (my 9 12 8) (E 9 (e cI cI) (D 9 cI (E 5 (L 2 lH lH) x2)))
abbrev zR:=E 9 zQ zQ
abbrev zS:=mz 3 18 2
abbrev zT:=a zS zS
abbrev zU:=e zT zT
abbrev zV:=e zU zU
abbrev zW:=q bX bX
abbrev zX:=i zW (Y 9 0 0 zW (U (e (mz 2 18 1) (my 2 18 9))))
abbrev zY:=d fO a0
abbrev lR:=F 1 zY zY
abbrev zZ:=z (i zV zV) (z (i zX zX) (z (mz 12 18 8) (E 5 (x lR lR) (F 3 lR (h e1 kH)))))
lemma Sy:M 16 24 32 96 180 0 83 1 2 0 0:=K 63 (K 26 (J 3 (J 3 (J 1 (b y3 (b bW (b (f MU MV) y5))) (N (U (V (U (d (k bK cM) gI)))))) (N (U (V (U (d (h a4 (a (my 4 6 6) (mz 4 6 4))) h2)))))) (N (U (V (U (h (i lM (d b7 b7)) (a y8 y8))))))) (N (V (U (L 14 (L 6 zD zD) (B 7 zN zN)))))) (N (V (A 18 (A 36 (F 5 (x lQ lQ) (F 3 lQ (r (d (e cH cH) (d j1 aX)) (d (r cH (d b0 u6)) (a zP (my 4 12 9)))))) (E 18 zR zR)) (E 9 zZ zZ))))
lemma M9:M 1 4 3 0 2 0 0 1 0 0 0:=P rfl
lemma z0:M 3 1 3 0 0 1 2 1 0 4 0:=Q rfl
lemma z1:M 3 1 3 0 0 1 2 1 0 5 0:=Q rfl
lemma Na:M 3 1 3 0 0 1 2 1 0 6 0:=Q rfl
lemma Nb:M 3 1 3 0 0 1 2 1 0 7 0:=Q rfl
lemma Nc:M 3 1 3 0 0 1 2 1 0 8 0:=Q rfl
lemma Nd:M 3 1 3 0 0 1 2 1 0 9 0:=Q rfl
lemma Nf:M 1 2 3 0 2 0 0 1 0 10 0:=P rfl
lemma Ng:M 3 4 1 1 0 0 4 1 0 0 3:=R rfl
lemma Nh:M 1 2 6 0 0 0 0 1 0 0 4:=P rfl
lemma Nj:M 1 4 3 0 0 1 0 1 0 12 0:=P rfl
abbrev z2:=a kF kF
lemma Nk:M 1 2 3 0 0 1 0 1 0 16 0:=P rfl
abbrev lS:=e eH eH
lemma Nl:M 3 1 3 0 0 1 2 1 0 18 0:=Q rfl
lemma Nm:M 3 1 3 0 0 1 2 1 0 19 0:=Q rfl
lemma Nn:M 3 1 3 0 0 1 2 1 0 20 0:=Q rfl
lemma No:M 1 4 3 0 4 0 0 1 0 21 0:=P rfl
abbrev z3:=j aO (d aH aH)
abbrev z4:=p z3 z3
lemma Np:M 1 25 3 0 33 0 12 1 0 0 10:=P rfl
abbrev z5:=my 3 25 14
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Nq:M 1 25 19 0 209 0 12 1 0 0 13:=P rfl
abbrev z6:=my 19 25 14
abbrev z7:=c (c (J 4 (y (f (b M9 (c (f w3 (N (U aJ))) (N (V (U b2))))) (f z0 (f z1 (f Na (f Nb (f Nc (f Nd (b Nf (N (U aS)))))))))) (f (f (K 3 Ng (J 3 (b Nh (N bD)) (N (U c4)))) (N (U sM))) (N (a (mz 6 7 5) t3)))) (y (f (b Nj (N (V z2))) (f (b Nk (N lS)) (f Nl (f Nm (f Nn (b No (N (V bE)))))))) (N (V (H 4 (a xO lE) (u z4 z4)))))) (b Np (N (V (a z5 z5))))) (b Nq (N (V (a z6 z6))))
lemma Nr:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma Ns:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
abbrev z8:=c Nr Ns
lemma Nt:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma Nu:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
abbrev gL:=c Nt Nu
lemma Nv:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma Nw:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev dF:=c Nv Nw
abbrev z9:=X 3 0 0 aK (V aH)
abbrev lT:=d z9 z9
abbrev Aa:=o (my 3 7 6) (G 3 aB cS)
abbrev Ab:=F 3 Aa Aa
abbrev gM:=l cY cY
abbrev lU:=d gM gM
abbrev Ac:=d (e cE bB) lU
abbrev Ad:=e Ac Ac
abbrev Ae:=j aK (j aK lB)
abbrev lV:=my 3 13 8
abbrev lW:=d a5 a5
abbrev Af:=a fB e9
abbrev lX:=d bE bE
abbrev Ag:=d Af lX
abbrev lY:=s (e lW lW) (p Ag Ag)
abbrev Ah:=F 4 (Z 0 0 3 (d Ae Ae) (U (t lV (d eK dV)))) (x lY lY)
abbrev Ai:=A 7 Ah Ah
abbrev eF:=my 3 9 6
abbrev lZ:=G 3 aB c9
abbrev Aj:=G 3 aB lZ
abbrev eG:=e cF sA
abbrev l0:=mz 6 9 3
abbrev l1:=i aW cI
abbrev Ak:=t cF Aj
abbrev gN:=j aG (m aG bT)
abbrev Al:=j aG gN
abbrev Am:=C 6 (h (g (o eF Aj) eG) (a l0 l1)) (h (F 3 Ak Ak) (a (my 7 9 6) Al))
abbrev An:=F 9 Am Am
abbrev Ao:=A 18 An An
lemma Sz:M 15 25 32 120 154 0 36 1 0 0 0:=I 112 z7 (K 72 (K 28 (f (J 12 (f (c (b (b z8 gL) (b dF (b vN (b cR y4)))) (N (U (V (U (my 2 12 8)))))) (N (U (V (d lT lT))))) (N (U (V (U (E 6 Ab Ab)))))) (N (V (U (i Ad Ad))))) (N (V (U (B 14 Ai Ai))))) (N (V (A 36 Ao Ao))))
lemma NA:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
abbrev Ap:=b NA (N aC)
lemma NB:M 1 2 2 0 0 0 0 1 0 4 0:=P rfl
lemma NC:M 1 2 4 0 4 0 0 1 0 8 0:=P rfl
abbrev gO:=Z 1 0 0 (U (V d5)) a0
abbrev Aq:=c (f (c Ap (N (U aJ))) (f (c (b NB (N aC)) (N (U aJ))) (f (c n1 (N (U aJ))) (b NC (N b2))))) (N (V gO))
abbrev Ar:=e fT aP
abbrev l2:=Y 5 0 0 c5 (U Ar)
abbrev As:=g iF jX
abbrev At:=c (c Aq (N (i c5 (i c5 l2)))) (N (d As As))
abbrev l3:=a eS eS
lemma SA:M 15 8 32 0 112 120 37 1 0 2 0:=b (b At (N (a (my 8 32 18) l3))) (N (U (e l3 l3)))
abbrev l4:=i cI cI
abbrev Au:=d (a cT cT) yJ
abbrev a9:=mz 2 11 1
abbrev gP:=d bA j1
abbrev l5:=i gP gP
abbrev Av:=j a9 (j a9 (m a9 (i gP (i l5 l5))))
abbrev Aw:=a Av Av
abbrev Ax:=g aN (g aN (g aN (g aN (g aN (g aN (g aN k3))))))
abbrev Ay:=a Ax Ax
lemma SB:M 15 8 32 0 80 120 52 1 0 2 0:=c (c (b (b iW (N (V (U hV)))) (N (U (V (U l4))))) (N (U (V (m (i Au Au) (a Aw Aw)))))) (N (U (a Ay Ay)))
abbrev Az:=D 1 fJ d4
abbrev AA:=mz 8 8 2
abbrev AB:=a lV lV
abbrev AC:=e AB AB
abbrev AD:=i AC AC
abbrev AE:=e (k (E 1 Az Az) (a AA AA)) (a AD AD)
abbrev AF:=u AE AE
abbrev AG:=B 4 AF AF
lemma SC:M 16 25 32 32 242 0 207 1 2 0 0:=J 16 yX (N (U (C 8 AG AG)))
abbrev AH:=b y3 (b bW pK)
abbrev AI:=c AH (N (U (V (U (d gO gO)))))
abbrev AJ:=j a3 n7
abbrev AK:=p AJ AJ
abbrev AL:=E 3 i5 i5
abbrev AM:=m aL bE
abbrev AN:=C 1 AM AM
abbrev AO:=my 11 16 5
abbrev AP:=a AO AO
abbrev l6:=i d6 d6
abbrev gQ:=d lL (i d6 (i l6 l6))
abbrev gR:=e bU aU
abbrev AQ:=e gR gR
abbrev l7:=v gQ (F 3 lY (C 3 (h AQ AQ) (k r9 i7)))
abbrev AR:=v gQ l7
abbrev AS:=e cF dU
abbrev l8:=k dH y7
abbrev AT:=C 9 (D 6 (a gK gK) (B 6 zP (t lM lM))) (E 9 (a (my 6 9 6) (i AS AS)) (D 6 l8 (G 3 (r k9 lA) (r cJ u0))))
abbrev l9:=my 6 12 5
abbrev gS:=i d6 l6
abbrev AU:=d (a l9 l9) gS
abbrev AV:=mz 6 9 2
abbrev mA:=g cO aT
abbrev AW:=D 9 AU (B 9 AU (C 6 (o l9 (a (k c4 (a AV AV)) (d mA mA))) (A 6 (mz 6 13 3) (H 3 (X 15 0 3 eE (V (X 15 0 3 eE (V lP)))) (o r0 xV)))))
abbrev AX:=D 18 AT (B 9 AW AW)
lemma SD:M 16 25 32 96 178 0 97 1 2 0 0:=K 66 (K 10 (J 4 (J 12 (J 4 AI (N (U (V (s AK AK))))) (N (U (V (U (C 6 AL AL)))))) (N (U (V (U (g (s AN AN) (a AP AP))))))) (N (V (U (D 10 gQ (B 5 AR AR)))))) (N (V (B 33 AX AX)))
lemma NG:M 1 9 3 0 9 0 0 1 0 3 0:=P rfl
lemma NH:M 1 2 2 0 0 0 0 1 0 12 0:=P rfl
abbrev AY:=c (b NH (N aC)) (N (U (V (U aA))))
lemma NI:M 1 3 3 0 3 0 0 1 0 14 0:=P rfl
lemma NJ:M 1 9 3 0 9 0 0 1 0 17 0:=P rfl
lemma NK:M 3 2 1 0 0 0 3 1 2 0 0:=R rfl
lemma NL:M 3 2 1 0 0 0 3 1 2 0 1:=R rfl
abbrev AZ:=c NK NL
abbrev gT:=my 3 6 2
abbrev A0:=a gT gT
lemma NN:M 5 26 1 0 13 0 63 1 0 0 3:=R rfl
lemma NO:M 1 2 10 0 0 0 0 1 0 0 4:=P rfl
abbrev A1:=my 2 10 10
abbrev mB:=e aP aP
abbrev A2:=my 4 10 5
abbrev A3:=a A2 A2
abbrev A4:=e cE i9
abbrev A5:=q A4 A4
abbrev A6:=d (v iT eO) (a dM hY)
abbrev A7:=j aB c1
abbrev A8:=g (my 3 10 7) (e A7 A7)
lemma NQ:M 3 3 1 0 1 0 4 1 0 0 14:=R rfl
lemma NR:M 3 3 1 0 1 0 4 1 0 0 15:=R rfl
lemma A9:M 3 3 1 0 1 0 4 1 0 0 16:=R rfl
lemma NS:M 3 3 1 0 1 0 4 1 0 0 17:=R rfl
lemma Ba:M 3 3 1 0 1 0 4 1 0 0 18:=R rfl
lemma NT:M 3 3 1 0 1 0 4 1 0 0 19:=R rfl
lemma Bb:M 3 3 1 0 0 1 4 1 0 0 20:=R rfl
lemma NU:M 1 3 2 0 2 0 0 1 0 0 21:=P rfl
abbrev Bc:=my 2 3 1
lemma NV:M 3 3 1 0 1 0 4 1 0 0 23:=R rfl
lemma NW:M 3 3 1 0 1 0 4 1 0 0 24:=R rfl
lemma NX:M 3 3 1 0 1 0 4 1 0 0 25:=R rfl
lemma NY:M 3 3 1 0 1 0 4 1 0 0 26:=R rfl
lemma NZ:M 3 3 1 0 1 0 4 1 0 0 27:=R rfl
lemma N0:M 3 3 1 0 1 0 4 1 0 0 28:=R rfl
lemma N1:M 3 3 1 0 0 1 4 1 0 0 29:=R rfl
lemma N2:M 3 3 1 0 1 0 4 1 0 0 30:=R rfl
lemma N3:M 3 3 1 0 0 1 4 1 0 0 31:=R rfl
abbrev Bd:=c N1 (c N2 N3)
abbrev mC:=mz 7 15 4
abbrev Be:=my 3 13 7
abbrev Bf:=a Be Be
abbrev Bg:=e Bf Bf
abbrev Bh:=i Bg Bg
abbrev Bi:=my 14 26 13
lemma N4:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma N5:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
abbrev Bj:=c N4 N5
abbrev mD:=my 3 5 0
abbrev Bk:=Z 0 0 0 (U (V (U bI))) (e mD (a mD mD))
abbrev mE:=h jJ jJ
abbrev Bl:=k (o eE lP) i7
abbrev mF:=my 5 13 5
abbrev Bm:=a mF mF
abbrev Bn:=e mF (a Bm Bm)
abbrev Bo:=e Bn Bn
abbrev mG:=my 5 13 7
abbrev Bp:=a mG (a mG mG)
abbrev Bq:=e (k (g c4 lT) (e lU lU)) (e Bp Bp)
abbrev Br:=t Bq Bq
abbrev Bs:=k (E 1 d4 d4) zG
abbrev gU:=a bI (a bI bI)
abbrev mH:=my 3 7 0
abbrev Bt:=q (h gU gU) (e mH (a mH mH))
abbrev Bu:=e Bt Bt
abbrev Bv:=i Bu Bu
abbrev Bw:=a (x Bs Bs) (a Bv Bv)
abbrev Bx:=L 4 Bw Bw
lemma SE:M 17 26 32 60 244 0 171 1 0 0 0:=I 39 (K 5 (K 15 (c (I 1 (f (f hE (b NG (N (V eF)))) (f (f AY (b NI (N aK))) (b NJ (N (V eF))))) (f (f (f (n AZ (N (U (V (U aO))))) (N (V (a d0 a5)))) (N (V (e f0 A0)))) (N (V (a (my 3 12 8) lW))))) NN) (J 5 (I 5 (J 5 (f (b NO (N A1)) (N mB)) (N (F 5 A3 f9))) (N (V (E 5 (g gH A5) (F 5 A5 A6))))) (N (V (E 5 (e A8 A8) (D 5 gB (B 5 gB A6))))))) (I 2 (f (J 3 (f (c (c NQ (c NR (c A9 (c NS (c Ba (c NT Bb)))))) (c (b NU (N (V (e Bc Bc)))) (c NV (c NW (c NX (c NY (c NZ (c N0 Bd)))))))) (N (U (d gR tK)))) (N (k tC (a mC (a mC mC))))) (N (j (j aB pD) (h Bh Bh)))) (N (V (i (d (x mB (p kZ kZ)) (d eB eB)) (a Bi Bi)))))) (K 16 (K 12 (K 5 (J 6 (f (f (c (b gL (b dF (b bW (b cR (b eY Bj))))) (N (U (V (U cH))))) (N (U (V (d Bk Bk))))) (N (U (V (U (h mE mE)))))) (N (V (U (F 3 Bl Bl))))) (N (V (U (g (C 5 (d aT aT) (d oF bN)) (d Bo Bo)))))) (N (V (U (C 6 Br Br))))) (N (V (E 8 Bx Bx))))
abbrev By:=g u4 (k bE (a (my 4 13 13) (mz 4 13 4)))
abbrev Bz:=a By By
abbrev BA:=e Bz Bz
abbrev BB:=a gG gG
abbrev BC:=g (my 4 10 9) (h BB BB)
abbrev BD:=e BC BC
abbrev BE:=h BD BD
lemma SF:M 17 8 32 0 112 60 61 1 0 2 0:=b (b vS (N (d BA BA))) (N (U (d BE BE)))
abbrev BF:=h pO aT
abbrev BG:=a BF BF
abbrev BH:=l BG BG
abbrev BI:=d BH BH
abbrev mI:=d BI BI
abbrev BJ:=g yI yK
abbrev BK:=e BJ BJ
abbrev BL:=h BK BK
lemma SG:M 17 8 32 0 80 60 78 1 0 2 0:=b (b eT (N mI)) (N (U (d BL BL)))
abbrev mJ:=j aG Al
abbrev mK:=k bJ jX
abbrev BM:=d (j aG (j aG mJ)) (d mK mK)
abbrev BN:=mz 7 24 4
abbrev BO:=a BN BN
abbrev BP:=B 4 (a BM BM) (d (G 4 cG (O 4 cG (D 4 cG (D 4 cG tE)))) (a BO BO))
abbrev BQ:=a j8 j8
abbrev BR:=k BQ bT
abbrev BS:=g (d (D 1 k8 (D 1 k8 f1)) bV) (a BR BR)
abbrev BT:=p BS BS
abbrev BU:=u BT BT
abbrev BV:=B 4 BU BU
lemma SH:M 16 26 32 32 272 0 207 1 2 0 0:=J 16 (J 8 yR (N (U (F 4 BP BP)))) (N (U (C 8 BV BV)))
abbrev mL:=d lJ lJ
abbrev BW:=g iR mL
abbrev BX:=d c8 zJ
abbrev BY:=e BX BX
abbrev BZ:=j bH cM
abbrev B0:=d (k d3 mA) (h BZ BZ)
abbrev B1:=A 1 B0 B0
abbrev mM:=w B1 B1
abbrev mN:=D 1 dX lF
abbrev B2:=p mN mN
abbrev B3:=C 4 (a gN gN) (u B2 B2)
abbrev B4:=B 4 B3 B3
abbrev B5:=F 8 B4 B4
abbrev mO:=my 3 13 9
abbrev B6:=r mO (r mO (o (my 6 13 8) (k pR h2)))
abbrev B7:=o (my 8 13 7) B6
abbrev B8:=t B7 B7
abbrev B9:=E 6 B8 B8
abbrev Ca:=B 12 B9 B9
lemma SI:M 16 26 32 96 208 0 95 1 2 0 0:=J 48 (J 32 (K 8 (y (f (y hU (N (U (V (s BW BW))))) (N (U (V (i BY BY))))) (N (U (V mM)))) (N (U (V (F 4 mM mM))))) (N (U (C 16 B5 B5)))) (N (U (C 24 Ca Ca)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Ob:M 1 27 3 0 25 0 0 1 0 0 0:=P rfl
abbrev Cb:=my 3 8 0
abbrev Cc:=my 3 15 15
lemma Oc:M 1 27 3 0 25 0 18 1 3 0 0:=P rfl
lemma Od:M 4 27 1 0 13 0 54 1 0 0 3:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Oe:M 1 27 10 0 80 0 17 1 0 0 4:=P rfl
abbrev Cd:=my 2 27 9
abbrev gV:=e aG aG
abbrev Ce:=Z 0 0 2 f6 (U (Z 0 0 2 gV (U iL)))
abbrev Cf:=x Ce Ce
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma Og:M 1 5 18 0 54 0 0 1 0 0 14:=P rfl
abbrev Cg:=mz 5 5 1
abbrev Ch:=k c3 (a Cg Cg)
abbrev Ci:=a bO bO
abbrev gW:=e Ci Ci
abbrev Cj:=e (j bK (e fD fD)) (j dY (Z 12 0 0 gW (U gW)))
abbrev Ck:=j a3 f5
abbrev Cl:=i (s (a bV bV) (p Ck Ck)) vF
lemma Oj:M 1 2 4 0 2 2 0 1 4 0 0:=P rfl
lemma Ok:M 2 1 2 0 0 2 0 1 17 0 0:=Q rfl
lemma Ol:M 2 1 2 0 0 2 0 1 17 1 0:=Q rfl
abbrev mP:=q f1 bX
abbrev Cm:=my 2 15 9
abbrev Cn:=i dU dU
abbrev Cp:=E 3 a5 cS
abbrev Cq:=G 3 aE Cp
abbrev Cr:=a (my 6 8 8) (mz 6 8 6)
abbrev Cs:=a (mz 3 12 3) (my 3 12 12)
abbrev Ct:=k w5 (g cH gK)
abbrev Cu:=g (k fP (e Cs Cs)) (a Ct Ct)
abbrev Cv:=E 3 Cu Cu
abbrev mQ:=mr 2 7
abbrev Cw:=my 2 4 0
abbrev Cx:=j (e Cw Cw) bM
abbrev Cy:=k (h (p mQ mQ) t2) (h Cx Cx)
abbrev Cz:=A 2 Cy Cy
abbrev CA:=B 4 Cz Cz
abbrev CB:=E 8 CA CA
abbrev mR:=C 16 CB CB
lemma SJ:M 19 27 32 128 174 0 101 1 0 0 0:=I 112 (K 8 (K 8 (c (b (b Ob (f (f (f w4 (N lS)) (N (V (a Cb Cb)))) (N (V (a Cc Cc))))) Oc) Od) (I 8 Oe (N (V (A 8 (my 10 27 19) (D 8 (e Cd Cd) (F 4 Cf Cf))))))) (J 4 (J 2 (f (I 2 Og (N (A 2 (mz 5 18 2) (C 1 Ch Ch)))) (N (U (my 4 18 16)))) (N (C 1 Cj Cj))) (N (u Cl Cl)))) (J 64 (J 32 (J 12 (K 3 (c (n (b (b Oj (c (b gL dF) (N (U (V b5))))) (c (b bW (b cR (b eY (b Bj (f Ok Ol))))) (N (U (V (d d2 d2)))))) (N (U (V mP)))) (N (U (V (a (my 10 15 12) (mz 10 15 8)))))) (N (U (E 3 (g Cm (k zA Cn)) (r Cm (F 3 (d b6 bX) (d Cq Cr))))))) (N (U (C 6 Cv Cv)))) (N (U mR))) (N (U (A 32 mR mR))))
abbrev CC:=b dO (N jZ)
abbrev mS:=h b6 kH
abbrev CD:=a mS mS
abbrev CE:=l CD CD
abbrev CF:=d CE CE
abbrev CG:=d CF CF
abbrev CH:=g (my 4 10 8) (a mJ mJ)
abbrev CI:=e CH CH
abbrev CJ:=h CI CI
lemma SK:M 19 8 32 0 112 128 53 1 0 2 0:=b (b CC (N CG)) (N (U (d CJ CJ)))
lemma Ou:M 1 8 16 0 48 8 0 1 0 2 0:=P rfl
abbrev CK:=b Ou (N kS)
abbrev CL:=d mL mL
abbrev CM:=i CL CL
abbrev CN:=g (my 2 8 6) (h bV bV)
abbrev CO:=m aR (h k5 k5)
abbrev gX:=d CO CO
abbrev CP:=a (d CN CN) (a gX gX)
abbrev CQ:=my 3 5 1
abbrev CR:=a CQ CQ
abbrev CS:=e CR CR
abbrev CT:=j aD (j aD bN)
abbrev CU:=g (d CS CS) (a CT CT)
abbrev CV:=e CU CU
abbrev CW:=h CV CV
abbrev CX:=d CW CW
lemma SM:M 19 8 32 0 80 128 72 1 0 2 0:=b (b (c CK (N CM)) (N (d CP CP))) (N (U CX))
abbrev mT:=my 2 3 3
lemma Ow:M 3 2 1 0 0 0 3 1 5 0 0:=R rfl
lemma Ox:M 3 2 1 0 0 0 3 1 5 0 1:=R rfl
abbrev CY:=my 3 16 1
abbrev CZ:=mz 4 14 2
abbrev C0:=d aS aS
abbrev C1:=j a1 C0
abbrev C2:=a gS gS
abbrev C3:=a eC (a eC eC)
abbrev C4:=i C3 C3
abbrev mU:=my 10 27 12
abbrev C5:=my 5 27 12
abbrev mV:=my 5 27 20
abbrev C6:=D 5 C5 (D 5 C5 (v mV (v mV (v mV (C 5 (j aD (d kJ kJ)) vD)))))
abbrev mW:=B 10 (d (g gS (e C2 C2)) (a C4 C4)) (B 10 (a mU (a mU mU)) (B 5 C6 C6))
lemma SN:M 16 27 32 32 270 0 223 1 2 0 0:=K 20 (K 10 (J 2 (f (f (b (f AZ (N (U (V mT)))) (f (b (c Ow Ox) vX) (N (U (V (my 2 13 12)))))) (N (U (V (U (a CY CY)))))) (N (U (V (U (j aG (j aG (i cQ (a CZ CZ))))))))) (N (U (V (U (h (D 2 (my 2 14 9) (C 1 C1 C1)) jT)))))) (N (V (U mW)))) (N (V (B 10 mW mW)))
abbrev mX:=mz 3 8 2
abbrev C7:=a mX mX
abbrev C8:=g iR (e C7 C7)
abbrev mY:=D 1 j2 uU
abbrev C9:=e (my 2 6 5) C0
abbrev Da:=e C9 C9
abbrev Db:=h Da Da
abbrev Dc:=g (C 1 mY mY) (d Db Db)
abbrev Dd:=y (c (y hU (N (U (V (s C8 C8))))) (N (U (V CM)))) (N (U (V (x Dc Dc))))
abbrev De:=j sO (k iH fM)
abbrev gY:=F 1 De De
abbrev Df:=s gY gY
abbrev Dg:=C 4 Df Df
abbrev mZ:=a (mz 3 8 3) (my 3 8 8)
abbrev Dh:=d (d lZ mZ) p4
abbrev Di:=i Dh (d k6 k6)
abbrev Dj:=o Di Di
abbrev Dk:=B 6 Dj Dj
abbrev gZ:=k (a aC aC) aF
abbrev m0:=e gZ gZ
abbrev Dl:=h (i tL (k m0 n8)) jI
abbrev Dm:=o Dl Dl
abbrev Dn:=A 6 Dm Dm
abbrev Do:=L 12 Dn Dn
lemma SO:M 16 27 32 96 206 0 109 1 2 0 0:=J 48 (J 24 (J 16 Dd (N (U (F 8 Dg Dg)))) (N (U (F 12 Dk Dk)))) (N (U (C 24 Do Do)))
lemma OD:M 2 7 1 0 0 0 6 1 0 0 0:=R rfl
lemma OE:M 2 4 1 0 0 0 4 1 0 3 1:=R rfl
lemma OF:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma OG:M 1 2 2 0 0 0 0 1 0 9 0:=P rfl
lemma OH:M 1 3 3 0 3 0 0 1 0 13 0:=P rfl
abbrev m1:=my 2 9 5
lemma OI:M 2 16 1 1 0 0 13 1 0 0 4:=R rfl
lemma OJ:M 2 4 1 0 2 0 2 1 0 0 5:=R rfl
lemma OK:M 2 4 1 0 0 1 2 1 0 0 6:=R rfl
lemma OL:M 2 4 1 0 2 0 2 1 0 0 7:=R rfl
lemma OM:M 2 4 1 0 2 0 2 1 0 0 8:=R rfl
lemma ON:M 2 4 1 0 0 1 2 1 0 0 9:=R rfl
lemma OO:M 2 4 1 0 2 0 2 1 0 0 10:=R rfl
lemma OP:M 2 4 1 0 0 1 2 1 0 0 11:=R rfl
lemma OQ:M 2 4 1 0 2 0 2 1 0 0 12:=R rfl
lemma OR:M 2 4 1 0 0 1 2 1 0 0 13:=R rfl
lemma OS:M 2 4 1 0 2 0 2 1 0 0 14:=R rfl
abbrev Dp:=e cN cN
abbrev Dq:=E 1 c3 c3
lemma OT:M 2 4 1 0 2 0 2 1 0 0 15:=R rfl
lemma OU:M 2 4 1 0 2 0 2 1 0 0 16:=R rfl
lemma OV:M 2 4 1 0 2 0 2 1 0 0 17:=R rfl
lemma OW:M 2 4 1 0 0 1 2 1 0 0 18:=R rfl
lemma OX:M 2 4 1 0 2 0 2 1 0 0 19:=R rfl
lemma OY:M 1 2 2 0 0 0 0 1 0 0 20:=P rfl
lemma OZ:M 2 4 1 0 2 0 2 1 0 0 22:=R rfl
lemma O0:M 2 4 1 0 2 0 2 1 0 0 23:=R rfl
lemma O1:M 2 4 1 0 0 1 2 1 0 0 24:=R rfl
lemma O2:M 2 4 1 0 2 0 2 1 0 0 25:=R rfl
lemma Dr:M 2 4 1 0 0 1 2 1 0 0 26:=R rfl
lemma O3:M 2 4 1 0 2 0 2 1 0 0 27:=R rfl
lemma O4:M 2 4 1 0 2 0 2 1 0 0 28:=R rfl
lemma Ds:M 2 4 1 0 2 0 2 1 0 0 29:=R rfl
lemma O5:M 2 4 1 1 0 0 1 1 0 0 30:=R rfl
lemma O6:M 2 4 1 0 2 0 2 1 0 0 31:=R rfl
abbrev Dt:=q (C 1 a3 a3) bX
abbrev g0:=d dD dD
abbrev m2:=i g0 g0
abbrev Du:=mz 8 9 4
abbrev Dv:=a Du Du
abbrev Dw:=k b1 (a eF cF)
abbrev Dx:=a dE dE
abbrev Dy:=t cL cL
abbrev Dz:=C 6 (e Dx Dx) Dy
abbrev DA:=k (q hH bR) (g fW j5)
abbrev DB:=A 1 DA DA
abbrev DC:=mr 4 6
abbrev DD:=A 1 DC DC
abbrev DE:=E 4 (a kK kK) (O 4 (j b9 iM) (D 4 (my 4 6 2) (w DD DD)))
abbrev DF:=B 4 DE DE
abbrev g1:=my 6 8 4
abbrev DG:=d (O 3 j4 (l (t dB (o dB cS)) (l gM gM))) (a g1 mE)
abbrev DH:=my 6 7 5
abbrev DI:=O 3 (e dA dA) (o DH (o DH Cq))
abbrev DJ:=C 3 DI DI
abbrev DK:=B 6 DJ DJ
lemma SP:M 13 16 32 84 80 0 17 1 0 0 0:=I 73 (K 6 (y (n (f (c OD (f iE (f qV (c OE (N (V cV)))))) (c (f (c (b OF (N aC)) (N (U (V (U aA))))) (f (c (b OG (N aC)) (N (U (V (U aA))))) (f n4 (b OH (N aK))))) (N (V (U m1))))) OI) (J 4 (f (c (c OJ (c OK OL)) (c OM (c ON (c OO (c OP (c OQ (c OR OS))))))) (N (d Dp Dp))) (N (u Dq Dq)))) (f (J 4 (n (n OT (n OU (n OV (n OW (n OX (f (J 1 (b OY (N (V aC))) (N (U a1))) (N (U aA)))))))) (n (c OZ (c O0 (c O1 O2))) (n Dr (n O3 (n O4 (n Ds (c O5 O6))))))) (N (w Dt Dt))) (N (d m2 Dv)))) (K 39 (J 16 (J 4 (K 12 (J 2 (c (b bP (b b4 (b hR (b eW xG)))) (N (U (V l5)))) (N (U (V (F 1 Dw Dw))))) (N (U (V (F 6 Dz Dz))))) (N (U (u DB DB)))) (N (U (L 8 DF DF)))) (N (A 24 (E 6 (z (my 6 16 13) (C 6 (g (t (my 3 7 4) c9) sN) s6)) (F 3 DG DG)) (F 12 DK DK))))
abbrev DL:=a g0 (g aR mZ)
abbrev DM:=e DL DL
abbrev DN:=d DM DM
abbrev DO:=d DN DN
abbrev DP:=k (h b3 c6) (g cH (h jQ jQ))
abbrev DQ:=a DP DP
abbrev DR:=e DQ DQ
lemma SQ:M 13 8 32 0 112 84 37 1 0 2 0:=b (b At (N DO)) (N (d DR DR))
abbrev DS:=my 4 16 11
abbrev DT:=k aF kD
abbrev DU:=j aE (i DT DT)
abbrev DV:=d DU DU
abbrev DW:=g DS (a DV DV)
abbrev DX:=e DW DW
lemma SR:M 13 8 32 0 80 84 50 1 0 2 0:=b yC (N (d DX DX))
abbrev DY:=k eN r7
abbrev DZ:=j aL i0
abbrev D0:=d DZ (a (my 4 9 9) (mz 4 9 4))
abbrev D1:=F 1 D0 D0
abbrev D2:=mz 16 32 15
abbrev D3:=a lD lD
abbrev D4:=d DZ fY
abbrev D5:=s (e D3 D3) (p D4 D4)
abbrev D6:=x D5 D5
abbrev D7:=F 4 D6 D6
abbrev D8:=mz 5 14 1
abbrev D9:=k eZ (i cQ (a D8 D8))
abbrev Ea:=A 1 D9 D9
abbrev Eb:=w Ea Ea
abbrev Ec:=E 4 Eb Eb
lemma SS:M 16 16 32 32 132 0 127 1 2 0 0:=J 16 (J 8 (f (y (c (y cP (N (U (V (s DY DY))))) (N (U (V (a (mz 9 16 9) (my 9 16 16)))))) (N (U (x D1 D1)))) (N (U (a D2 D2)))) (N (U D7))) (N (U (C 8 Ec Ec)))
abbrev Ed:=mz 4 8 2
abbrev Ee:=d (k dH eP) (a Ed Ed)
abbrev Ef:=mz 2 12 1
abbrev Eg:=g cH (e Ef Ef)
abbrev Eh:=i u7 (d gF Eg)
abbrev g2:=mr 2 8
abbrev m3:=e g2 aR
abbrev Ei:=p m3 m3
abbrev Ej:=w gE (A 2 gE (s gI Ei))
abbrev m4:=g aE a5
abbrev Ek:=a bU bU
abbrev g3:=e Ek Ek
abbrev g4:=e dC dC
abbrev El:=e g4 g4
abbrev Em:=d gU gU
abbrev En:=d (l El El) (l (i Em Em) rD)
abbrev Eo:=mz 9 10 9
abbrev Ep:=a (i (d oG bN) iZ) (h mK (a Eo Eo))
abbrev Er:=e gA gA
abbrev m5:=mz 4 5 3
abbrev Es:=G 4 iJ (L 2 e8 e8)
abbrev Et:=B 5 m5 (D 5 cE Es)
abbrev Eu:=e l2 l2
abbrev Ev:=i (C 10 Er (C 5 Et Et)) (q Eu Eu)
abbrev Ew:=e Ei (e lX lX)
abbrev Ex:=L 2 Ew Ew
abbrev Ey:=F 3 (e cB cB) uV
abbrev Ez:=o Ey Ey
abbrev EA:=B 12 (C 4 Ex Ex) (B 6 Ez Ez)
lemma SU:M 16 16 32 96 68 0 35 1 2 0 0:=K 70 (K 9 (J 4 (J 6 (K 6 (J 1 h1 (N (U (V h4)))) (N (U (V (t Ee Ee))))) (N (U (V (o Eh Eh))))) (N (U (V (U (A 4 rC (w Ej Ej))))))) (N (U (V (U (m (d (E 3 Dy (e cL m4)) (a g1 (h g3 g3))) (e En En))))))) (N (U (A 40 (A 20 (E 5 Ep Ep) (F 10 Ev Ev)) (E 20 EA EA))))
lemma Pe:M 3 1 2 0 0 3 0 1 5 0 0:=Q rfl
lemma Pf:M 3 1 2 0 0 3 0 1 5 1 0:=Q rfl
lemma Pg:M 3 1 2 0 0 3 0 1 12 0 0:=Q rfl
lemma Ph:M 3 1 2 0 0 3 0 1 12 1 0:=Q rfl
abbrev EB:=Z 1 0 0 (U (V d5)) b9
abbrev EC:=mz 3 9 1
abbrev m6:=a EC EC
abbrev ED:=e m6 m6
abbrev EE:=e ED ED
abbrev EF:=D 2 (my 2 13 8) (Z 0 0 2 bD (U iL))
abbrev EG:=x EF EF
abbrev EH:=F 4 EG EG
abbrev EI:=i c1 c1
abbrev EJ:=my 9 13 9
abbrev EK:=my 3 13 5
abbrev EL:=C 3 (h (G 3 (e dB gR) jD) (a EI EI)) (o EJ (o EJ (F 3 (a EK EK) (d e1 vK))))
abbrev EM:=B 12 AT (A 6 EL EL)
lemma SV:M 15 25 32 88 186 0 91 1 0 0 0:=I 80 z7 (K 54 (K 10 (J 16 (f (c (f (b (b z8 (f Pe Pf)) (b eW (b eX (f Pg Ph)))) (N (U (V (my 2 12 9))))) (N (U (V (U (g (my 2 12 7) (d EB EB))))))) (N (U (V (U (h EE EE)))))) (N (V (U (A 8 EH EH))))) (N (V (U (D 10 gQ (B 5 l7 l7)))))) (N (V (B 27 EM EM))))
abbrev bL:=mz 2 15 1
abbrev g5:=d bJ e6
abbrev EN:=i g5 g5
abbrev EO:=a e5 e5
abbrev EP:=h EO EO
lemma SW:M 15 8 32 0 112 88 45 1 0 2 0:=b KP (N (U (d EP EP)))
abbrev EQ:=mz 5 8 2
abbrev ER:=a EQ EQ
abbrev m7:=i EN EN
abbrev m8:=g bL g5
abbrev ES:=g bL (g bL m8)
abbrev m9:=g bL ES
abbrev ET:=g bL (g bL (g bL (g bL m9)))
abbrev EU:=a ET ET
abbrev EV:=h ES (g bL (i m9 m9))
abbrev EW:=a EV EV
lemma SX:M 15 8 32 0 80 88 60 1 0 2 0:=c (c (c (b (b iW (N (V (U ER)))) (N (U (V (U l4))))) (N (U (V (U m7))))) (N (U (V (a EU EU))))) (N (U (a EW EW)))
lemma Pm:M 1 6 3 0 4 0 0 1 0 0 0:=P rfl
lemma Pn:M 1 2 2 0 2 0 0 1 1 0 0:=P rfl
lemma Po:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
abbrev EX:=b Pm (f (c (b Pn Po) (N (U (V (U aC))))) (N (V z2)))
lemma Pp:M 1 3 2 0 0 0 0 1 0 6 0:=P rfl
abbrev EY:=c (b Pp (N (V c2))) (N (U (V (U a2))))
lemma Pq:M 1 3 2 0 0 0 0 1 0 9 0:=P rfl
abbrev EZ:=c (b Pq (N (V c2))) (N (U (V (U a2))))
lemma Pr:M 1 6 3 0 6 0 0 1 0 12 0:=P rfl
abbrev E0:=a d0 d0
lemma Ps:M 3 18 1 0 8 0 28 1 0 0 3:=R rfl
lemma Pt:M 3 18 1 0 8 0 28 1 0 0 4:=R rfl
lemma Pu:M 1 18 5 0 28 0 12 1 3 0 0:=P rfl
lemma Pv:M 1 4 2 0 4 0 0 1 0 0 5:=P rfl
lemma Pw:M 1 3 2 0 0 0 1 1 0 0 7:=P rfl
abbrev E1:=my 3 3 0
lemma Px:M 2 1 2 0 0 2 0 1 15 0 0:=Q rfl
lemma Py:M 2 1 2 0 0 2 0 1 15 1 0:=Q rfl
abbrev E2:=mz 7 11 3
abbrev E3:=a E2 E2
abbrev E4:=D 2 m1 (q eJ bD)
abbrev E5:=mz 9 10 4
abbrev E6:=a E5 E5
abbrev E7:=my 7 9 3
abbrev E8:=o (h (G 6 aE (E 3 a4 a4)) (a E7 E7)) (r mO B6)
lemma Pz:M 1 18 2 0 12 0 10 1 0 0 9:=P rfl
abbrev nA:=h a4 qY
abbrev E9:=C 3 nA nA
abbrev Fa:=my 10 18 6
abbrev Fb:=a Fa Fa
lemma PA:M 1 18 2 0 12 0 10 1 0 0 11:=P rfl
lemma PB:M 1 2 7 0 0 0 0 1 0 0 13:=P rfl
lemma PD:M 1 4 4 0 0 0 2 1 0 0 20:=P rfl
lemma PE:M 1 4 2 0 0 0 2 1 0 0 24:=P rfl
lemma PF:M 2 4 1 0 0 1 2 1 0 0 27:=R rfl
lemma PG:M 2 4 1 0 0 1 2 1 0 0 28:=R rfl
lemma PH:M 1 2 2 0 0 0 0 1 0 0 30:=P rfl
abbrev Fc:=my 4 19 9
abbrev Fd:=u f8 f8
abbrev Fe:=C 8 Dv (E 4 Fd Fd)
abbrev nB:=G 5 aD r8
abbrev Ff:=v (my 5 19 12) (d nB (j aD (g A1 gA)))
abbrev Fg:=F 5 Ff Ff
abbrev bY:=mz 18 19 12
abbrev Fh:=D 1 fW (q hK bR)
abbrev Fi:=p Fh Fh
abbrev Fj:=X 10 0 0 (V dM) kC
abbrev Fk:=i (H 3 s0 (G 3 dJ (o c0 a4))) (h Fj Fj)
abbrev PK:=I 19 (J 20 (I 16 (f (n (f (J 1 (b PB (N (my 2 7 7))) (N (U mQ))) (N (U aG))) (n (b PD (N (V fF))) (n (b PE (N (V eV))) (n Dr (n PF (n PG (n Ds (f (J 1 (b PH (N (V aC))) (N (U a1))) (N (U aA)))))))))) (N (a Fc Fc))) (N (A 8 Fe Fe))) (N (A 10 Fg Fg))) (N (A 19 bY (A 19 bY (A 19 bY (A 19 bY (A 19 bY (A 19 bY (A 19 bY (A 19 bY (E 10 (F 5 (s Fi Fi) (v (my 5 18 12) (d nB uG))) (E 5 Fk Fk)))))))))))
lemma SY:M 17 18 32 92 100 0 62 1 0 0 0:=K 57 (K 6 (K 6 (I 22 (c (n (b (c (c (f EX (f EY (f EZ (b Pr (N (V E0)))))) Ps) Pt) Pu) (f (f (b (I 1 Pv (N (V aL))) (N (V cV))) (N (U (V (U cA))))) (N (V (U (e Ar sW)))))) (f (f (b Pw (N (V (U (a E1 E1))))) (N (V (U bM)))) (N (V (U A3))))) (K 18 (J 4 (f (c (b iN (b dF (b bW (b cR (b eY (f Px Py)))))) (N (U (V (q aJ (e a9 a9)))))) (N (U (V (U (j hN (a E3 E3))))))) (N (U (V (U (j (w E4 E4) (a E6 E6))))))) (N (V (U (E 9 E8 E8)))))) (b (I 6 Pz (N (V (U E9)))) (N (V (U Fb))))) (b (I 6 PA (N (V (U E9)))) (N (V (U Fb))))) PK
lemma PL:M 1 6 3 0 6 0 0 1 0 4 0:=P rfl
abbrev g6:=my 5 8 5
abbrev g7:=mz 8 11 3
abbrev Fl:=a g7 (a g7 g7)
abbrev Fm:=g aR iX
abbrev Fn:=h Fm Fm
abbrev Fo:=h Fn Fn
abbrev Fp:=a Fo Fo
abbrev Fq:=mz 8 9 3
abbrev Fr:=a Fq Fq
abbrev Fs:=k (a m2 m2) (a Fr Fr)
abbrev Ft:=e Fs Fs
lemma SZ:M 17 8 32 0 112 92 53 1 0 2 0:=c (b (c (b (f (c Ap (N (U (V (U aA))))) (b PL (N (V d0)))) (N (V (U (a g6 bN))))) (N (j gN (a g7 (a Fl Fl))))) (N (U (a Fp Fp)))) (N (U (V (i Ft Ft))))
abbrev nC:=e bB bB
abbrev Fu:=a (mz 7 11 7) (my 7 11 11)
abbrev Fv:=k bJ Fu
abbrev Fw:=a Fv Fv
abbrev Fx:=mz 8 8 5
abbrev g8:=i dW dW
abbrev Fy:=a Fx (a g8 g8)
abbrev Fz:=l Fy Fy
abbrev FA:=mz 4 9 1
abbrev FB:=a FA FA
abbrev FC:=q uX (e FB FB)
abbrev FD:=i FC FC
abbrev FE:=i FD FD
lemma S0:M 17 8 32 0 80 92 70 1 0 2 0:=c (b (c (b vO (N (V (U (h nC nC))))) (N (e Fw Fw))) (N (U (h Fz Fz)))) (N (U (V (a FE FE))))
lemma PO:M 1 2 4 0 2 2 0 1 11 0 0:=P rfl
abbrev FF:=i kI mZ
abbrev FG:=h m0 m0
abbrev nD:=d FG FG
abbrev nE:=mz 5 7 1
abbrev FH:=a nE nE
abbrev FI:=Z 5 0 0 (U (V (U iT))) (e nE (a FH FH))
abbrev FJ:=g nD (d FI FI)
abbrev FK:=mz 5 10 1
abbrev FL:=A 2 nD (d oC (a FK FK))
abbrev FM:=w FL FL
abbrev FN:=k bK cT
abbrev FO:=F 1 FN FN
abbrev FP:=my 5 9 3
abbrev FQ:=a FP FP
abbrev FR:=a FQ FQ
abbrev FS:=e FR FR
abbrev FT:=a (A 4 (mz 9 16 6) (u FO FO)) (h FS FS)
abbrev FU:=B 4 FT FT
lemma S1:M 16 18 32 32 160 0 143 1 2 0 0:=J 16 (J 8 (f (K 6 (c (n (I 1 (c (b bP (b b4 hR)) (N (U (V bD)))) (I 1 (c h0 (N (U (V bC)))) (I 1 PO (n (c oX (N (U (V (U cK))))) (N (U (V (U bQ)))))))) (N (U (V (d (q cD b9) c7))))) (N (U (V (j aP (a (my 10 15 15) (mz 10 15 10))))))) (N (U (V (E 6 (a (my 8 16 16) (mz 8 16 8)) (F 6 i4 (C 3 FF FF))))))) (N (U (d e4 e4)))) (N (U (C 8 (m nD (i FJ FJ)) (E 4 FM FM))))) (N (U (C 8 FU FU)))
abbrev nF:=F 1 f3 f3
abbrev FV:=x nF nF
abbrev FW:=F 4 FV FV
abbrev FX:=my 2 16 13
abbrev FY:=d (l cD tU) iC
abbrev FZ:=D 2 FX (C 1 FY FY)
abbrev F0:=A 2 FZ FZ
abbrev F1:=B 4 F0 F0
abbrev F2:=E 8 F1 F1
abbrev nG:=my 6 8 3
abbrev F3:=a (h xK (a nG nG)) l4
abbrev F4:=t F3 F3
abbrev F5:=E 6 F4 F4
abbrev F6:=B 12 F5 F5
lemma S2:M 16 18 32 96 96 0 47 1 2 0 0:=J 48 (J 32 (J 16 wN (N (U (C 8 FW FW)))) (N (U (C 16 F2 F2)))) (N (U (C 24 F6 F6)))
lemma PU:M 2 1 3 0 1 2 0 1 2 0 0:=Q rfl
lemma PV:M 2 2 1 0 0 0 2 1 2 1 1:=R rfl
lemma PW:M 4 3 1 0 0 2 4 1 0 0 3:=R rfl
lemma PX:M 4 3 1 0 0 2 4 1 0 0 4:=R rfl
lemma PY:M 1 3 2 0 2 0 0 1 0 0 5:=P rfl
abbrev F7:=my 2 3 2
abbrev g9:=D 1 F7 b1
lemma PZ:M 4 3 1 0 0 2 4 1 0 0 7:=R rfl
lemma P0:M 1 3 8 0 8 0 0 1 0 0 8:=P rfl
lemma P1:M 4 1 16 0 0 16 2 1 0 0 16:=Q rfl
lemma P2:M 2 2 1 0 1 0 1 1 0 1 16:=R rfl
lemma P3:M 2 2 1 0 1 0 1 1 0 1 17:=R rfl
lemma P4:M 2 2 1 0 1 0 1 1 0 1 18:=R rfl
lemma P5:M 2 2 1 0 1 0 1 1 0 1 19:=R rfl
lemma P6:M 2 2 1 0 1 0 1 1 0 1 20:=R rfl
lemma P7:M 2 2 1 0 1 0 1 1 0 1 21:=R rfl
lemma P8:M 2 2 1 0 0 1 1 1 0 1 22:=R rfl
lemma P9:M 1 2 2 0 2 0 0 1 0 1 23:=P rfl
lemma Qa:M 2 2 1 0 1 0 1 1 0 1 25:=R rfl
lemma Qb:M 2 2 1 0 1 0 1 1 0 1 26:=R rfl
lemma Qc:M 2 2 1 0 0 1 1 1 0 1 27:=R rfl
lemma Qd:M 2 2 1 0 1 0 1 1 0 1 28:=R rfl
lemma Qe:M 2 2 1 0 0 1 1 1 0 1 29:=R rfl
lemma Qf:M 1 2 2 0 2 0 0 1 0 1 30:=P rfl
lemma Qg:M 4 1 4 1 0 7 0 1 0 3 0:=Q rfl
lemma Qh:M 1 4 4 0 0 2 0 1 0 4 0:=P rfl
abbrev F8:=m bH c6
abbrev F9:=a F8 F8
abbrev Ga:=L 1 dD (e dQ (a hW hW))
abbrev Gb:=L 1 Ga Ga
lemma Qi:M 1 2 2 0 0 0 0 1 0 10 0:=P rfl
abbrev Gc:=c (b Qi (N aC)) (N (U (V (U aA))))
lemma Qj:M 1 2 2 0 0 0 0 1 0 14 0:=P rfl
lemma Qk:M 1 3 3 0 3 0 0 1 0 16 0:=P rfl
abbrev Gd:=t l8 l8
abbrev Ge:=d (Z 1 0 1 (V (U dD)) (U (V (U w7)))) (a m4 m4)
abbrev Gf:=F 1 Ge Ge
lemma Ql:M 3 2 1 0 0 0 3 1 9 0 0:=R rfl
lemma Qm:M 3 2 1 0 0 0 3 1 9 0 1:=R rfl
lemma Qn:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma Qo:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
lemma Qp:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma Qq:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
lemma Qr:M 3 2 1 0 0 0 3 1 16 0 0:=R rfl
lemma Qs:M 3 2 1 0 0 0 3 1 16 0 1:=R rfl
abbrev Gg:=k bS Fu
abbrev Gh:=F 1 mP mP
abbrev Gi:=x Gh Gh
abbrev Gj:=d (j aL eP) fY
abbrev Gk:=p Gj Gj
abbrev Gl:=x Gk Gk
abbrev Gm:=i f1 A0
abbrev Gn:=mz 5 9 1
abbrev Go:=a Gn Gn
abbrev Gp:=d (A 1 Gm Gm) (a Go Go)
abbrev Gq:=w Gp Gp
abbrev Gr:=E 4 Gq Gq
abbrev Gs:=h Af cU
abbrev Gt:=my 9 10 3
abbrev Gu:=h (E 1 Gs Gs) (a Gt Gt)
abbrev Gv:=A 2 Gu Gu
abbrev Gw:=A 4 Gv Gv
abbrev Gx:=L 8 Gw Gw
lemma S3:M 19 19 32 96 94 0 97 1 0 0 0:=I 64 (J 21 (J 7 (K 2 (n (n (c (c (b hE (f PU (c (N (V (U aA))) (c PV (N (V (U aA))))))) PW) PX) (I 1 PY (N (V (U g9))))) (n PZ (I 1 P0 (N (U (p mX mY)))))) (J 2 P1 (I 1 (n (c P2 (c P3 (c P4 (c P5 (c P6 (c P7 P8)))))) (n (b P9 (N aA)) (n Qa (n Qb (n Qc (n Qd (n Qe (I 1 Qf (N a1))))))))) (N (U (q m3 c7)))))) (y (c (K 2 (f Qg (b Qh (N (e aQ aQ)))) (N (V (p c3 c3)))) (N (l F9 F9))) (N (s Gb Gb)))) (y (K 15 (b (K 2 (f jH (f Gc (f AY (f (c (b Qj (N aC)) (N (U (V (U aA))))) (b Qk (N aK)))))) (N (V kO))) (N (V (g a9 (g a9 (g a9 (g a9 (g a9 gP)))))))) (N (V (O 12 (H 3 lO fH) (F 6 Gd Gd))))) (N (u Gf Gf)))) (J 32 (J 16 (K 8 (J 8 (c (b (b b4 j9) (b (c Ql Qm) (b (f Qn Qo) (b (f Qp Qq) (c Qr Qs))))) (N (U (V (i Gg Gg))))) (N (U (E 4 Gi Gi)))) (N (U (E 4 Gl Gl)))) (N (U (C 8 Gr Gr)))) (N (U (C 16 Gx Gx))))
abbrev Gy:=e fR fR
abbrev Gz:=e Gy Gy
abbrev GA:=g (mz 6 8 5) (l Gz Gz)
abbrev GB:=d GA GA
abbrev GC:=j cW bS
abbrev GD:=h GC mS
abbrev GF:=a GD GD
abbrev GG:=e GF GF
abbrev GH:=h GG GG
lemma S4:M 19 8 32 0 112 96 61 1 0 2 0:=b (b CC (N (d GB GB))) (N (U (d GH GH)))
abbrev GI:=d gX gX
lemma S5:M 19 8 32 0 80 96 80 1 0 2 0:=b (b (b eT (N GI)) (N mI)) (N (U CX))
abbrev GJ:=f (b (c (b bP iN) (N (U (V bR)))) (c (b dF (b bW (b cR y5))) (N (U (V (q aJ bX)))))) (N (U (V (my 4 16 15))))
abbrev GK:=j aX (m aX y9)
abbrev GM:=a GK GK
abbrev GN:=a (k (j a1 fL) oH) ER
abbrev GO:=E 1 GN GN
abbrev GP:=d (q jA bR) c5
abbrev GQ:=my 14 19 6
abbrev GR:=a GQ GQ
abbrev GS:=g (w GP GP) (a GR GR)
abbrev nH:=my 7 19 6
abbrev GU:=a nH nH
abbrev GV:=a nH (a GU GU)
abbrev GW:=g (C 5 bN (H 5 bB nB)) (i GV GV)
abbrev GX:=v GW GW
lemma S6:M 16 19 32 32 158 0 159 1 2 0 0:=K 20 (K 8 (J 4 (f GJ (N (U (V (U (d GM GM)))))) (N (U (V (U (u GO GO)))))) (N (V (U (A 4 GS GS))))) (N (L 10 GX GX))
abbrev GY:=my 5 6 2
abbrev GZ:=h w9 (a GY GY)
abbrev G0:=j aO bF
abbrev G1:=my 5 10 3
abbrev G2:=i (C 1 G0 G0) (a G1 G1)
abbrev G3:=C 6 (E 3 g3 v5) (H 3 jL kV)
abbrev nI:=my 5 19 6
abbrev G4:=a nI (a nI nI)
abbrev G5:=i G4 G4
abbrev G6:=i (z G3 G3) (a G5 G5)
abbrev bZ:=my 9 19 13
abbrev nJ:=z bZ (H 9 l1 (H 9 aW (H 9 aW h9)))
abbrev G7:=F 9 nJ nJ
abbrev G8:=B 9 bZ (z bZ (z bZ (z bZ (z bZ (z bZ (z bZ nJ))))))
lemma S7:M 16 19 32 96 94 0 61 1 2 0 0:=K 54 (K 36 (J 4 (J 2 (f AH (N (U (V FX)))) (N (U (V (U (C 1 GZ GZ)))))) (N (U (V (U (u G2 G2)))))) (N (V (U (A 18 G6 G6))))) (N (V (A 18 (A 18 G7 G7) (B 9 G8 G8))))
lemma Qv:M 5 3 1 0 0 0 8 1 0 0 0:=R rfl
lemma Qw:M 5 3 1 0 0 0 8 1 0 0 1:=R rfl
lemma Qx:M 1 3 6 0 6 0 0 1 0 0 2:=P rfl
lemma Qy:M 1 4 2 0 0 0 0 1 0 5 0:=P rfl
lemma Qz:M 1 2 4 0 4 0 0 1 0 9 0:=P rfl
lemma QA:M 1 3 2 0 0 0 0 1 0 11 0:=P rfl
abbrev G9:=mz 5 5 2
abbrev Ha:=a G9 G9
lemma QB:M 1 6 2 0 0 0 0 1 0 14 0:=P rfl
abbrev Hb:=my 2 6 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma QC:M 1 20 24 0 168 0 11 1 0 0 8:=P rfl
abbrev nK:=l j6 j6
abbrev Hc:=a m5 m5
abbrev Hd:=d (j (g bQ dC) nK) (m (Z 12 0 0 (U (V (U dY))) (e Hc Hc)) (a (m aE pS) jC))
abbrev He:=F 1 Hd Hd
lemma S8:M 5 20 32 4 216 0 56 1 0 0 0:=y (f (f (c Qv (c Qw (b Qx (N (U (e iS iS)))))) (b (c (f (b qW (N (U b5))) (b (c (b Qy (N (V cW))) (N (V cV))) (N bO))) (N (V g3))) (N lK))) (f (c (b (f (b Qz (N (U b5))) (c (b QA (N (V c2))) (N (U (V (U dL)))))) (N (V (i gZ gZ)))) (N (U (V (U (a Ha Ha)))))) (b (c (b QB (N (V (e Hb Hb)))) (N (e jE jE))) (N (h k7 k7))))) (I 4 QC (N (u He He)))
lemma QD:M 1 2 3 0 0 1 0 1 0 2 0:=P rfl
lemma QE:M 1 4 3 0 4 0 0 1 0 6 0:=P rfl
abbrev Hf:=k aF dA
abbrev Hg:=e Hf Hf
abbrev Hh:=a (mz 3 20 3) (my 3 20 20)
abbrev Hi:=e Hh Hh
lemma S9:M 5 8 32 0 112 4 21 1 0 2 0:=b (c (c (f (b QD (N lS)) (f z0 (f z1 (b QE (N (V bE)))))) (N (i Hg Hg))) (N (i Hi Hi))) (N jZ)
abbrev hA:=my 3 8 3
abbrev Hj:=a g6 (a g6 g6)
abbrev Hk:=h Hj Hj
abbrev Hl:=k (a kE kE) bM
abbrev Hm:=h Hl Hl
abbrev Hn:=d Hm Hm
abbrev Ho:=d Hn Hn
lemma Ta:M 5 8 32 0 80 4 26 1 0 2 0:=b (c (c (b (c d1 (N (V c7))) (N (V (my 4 8 7)))) (N (m hA (g hA wP)))) (N (d Hk Hk))) (N Ho)
lemma QI:M 2 29 1 0 0 0 28 1 0 0 0:=R rfl
lemma QJ:M 2 29 1 0 0 0 28 1 0 0 1:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma QK:M 1 29 6 0 84 0 13 1 0 0 2:=P rfl
lemma QM:M 1 4 2 0 2 0 2 1 2 0 0:=P rfl
lemma QN:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma QO:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev Hp:=C 1 bK bK
abbrev Hq:=mz 3 16 1
abbrev nL:=my 6 29 16
lemma QP:M 1 29 4 0 32 0 19 1 0 0 8:=P rfl
abbrev Hr:=my 2 29 21
abbrev nM:=D 2 Hr (D 2 Hr (s (q gV gV) (Z 0 0 2 gV (U (p g2 g2)))))
lemma QQ:M 1 29 2 0 16 0 19 1 0 0 12:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma QR:M 1 29 18 0 198 0 16 1 0 0 14:=P rfl
abbrev dG:=my 4 29 14
abbrev Hs:=mz 2 14 1
abbrev Ht:=g (my 2 14 7) (e Hs Hs)
abbrev Hu:=D 4 dG (D 4 dG (D 4 dG (D 4 dG (D 4 dG (B 4 dG (C 4 (e Ht Ht) sZ))))))
lemma QT:M 3 2 1 0 0 0 3 1 11 0 0:=R rfl
lemma QU:M 3 2 1 0 0 0 3 1 11 0 1:=R rfl
lemma QV:M 3 2 1 0 0 0 3 1 14 0 0:=R rfl
lemma QW:M 3 2 1 0 0 0 3 1 14 0 1:=R rfl
lemma QX:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma QY:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
lemma QZ:M 2 2 1 0 0 0 2 1 19 0 0:=R rfl
lemma Q0:M 2 2 1 0 0 0 2 1 19 0 1:=R rfl
lemma Q1:M 2 2 1 0 0 0 2 1 21 0 0:=R rfl
lemma Q2:M 2 2 1 0 0 0 2 1 21 0 1:=R rfl
abbrev Hv:=mz 3 12 1
abbrev Hw:=d uB (e gH gH)
abbrev Hx:=d dL Eg
abbrev Hy:=a eI eI
abbrev Hz:=e Hy Hy
abbrev nN:=my 9 15 4
abbrev HA:=mz 14 18 4
abbrev HB:=h (a HA HA) (k g5 (h m7 m7))
abbrev nO:=a HB HB
abbrev aZ:=my 17 29 19
abbrev nP:=a aZ aZ
abbrev HC:=i eD (i eD eD)
abbrev HD:=d xZ m6
abbrev HF:=w HD HD
abbrev Q6:=A 17 aZ (A 17 (a nP nP) (A 17 nP (A 17 aZ (A 17 aZ (A 17 aZ (A 17 aZ (A 17 aZ (A 17 aZ (A 17 aZ (E 17 (a (mz 14 17 7) (i eD (i HC HC))) (E 9 (F 4 HF HF) (z (my 9 15 12) (H 9 Cn h9)))))))))))))
abbrev Q7:=K 17 (c (c (J 3 (J 4 (f (b (c (f (b gL (b dF bW)) (N (U (V cO)))) (N (U (V (U gT))))) (b (c (f (c QT QU) (N (U (V mT)))) (N (V (U a2)))) (b (c (f (c QV QW) (N (U (V mT)))) (N (V (U a2)))) (f (c (b (c QX QY) (b (c QZ Q0) (c Q1 Q2))) (N (U (V (U aE))))) (N (U (V dB))))))) (N (U (V (d (a dB c8) (e (my 3 12 4) (a Hv Hv))))))) (N (U (V (U (x Hw Hw)))))) (N (U (V (U (h (F 3 (e Hx Hx) (d (r tB tD) (h Hz Hz))) (a nN (a nN nN)))))))) (N (V (U nO)))) (N (V (U (a nO nO))))) (N (V (U (B 17 aZ Q6))))
lemma Tb:M 23 29 32 40 290 0 351 1 0 0 0:=I 24 (K 8 (K 2 (y (I 2 (c QI (c QJ (b QK (N (V (my 6 29 15)))))) (c (f (J 2 (f (b QM (f (f QN QO) (N (V (U aJ))))) (N (U (V F7)))) (N (V (U Hp)))) (N (V (U (a Hq Hq))))) (N (V (a nL (a nL nL)))))) (I 4 QP (N (V (w nM nM))))) (I 2 QQ (N (V (U nM))))) (I 8 QR (N (V (F 4 Hu Hu))))) Q7
lemma Q8:M 1 8 12 0 32 6 0 1 0 2 0:=P rfl
abbrev HG:=a (mz 5 20 5) (my 5 20 20)
abbrev HH:=a HG HG
abbrev HI:=i gO GC
abbrev HJ:=a HI HI
abbrev HK:=l HJ HJ
abbrev HL:=d HK HK
abbrev HN:=a jY (a eR eR)
abbrev HO:=l HN HN
abbrev HQ:=h HO HO
lemma Tc:M 23 8 32 0 112 40 93 1 0 2 0:=b (b (c (b Q8 (N (h nK nK))) (N (e HH HH))) (N (d HL HL))) (N (U (d HQ HQ)))
abbrev HR:=mz 5 10 4
abbrev HS:=i aY (a HR HR)
abbrev HT:=a HS HS
abbrev HU:=k aF (d aY aY)
abbrev HV:=mz 5 22 4
abbrev HW:=i HU (a HV HV)
abbrev HX:=my 2 22 11
abbrev nQ:=mz 3 22 3
abbrev HY:=mz 4 11 3
abbrev HZ:=a HY HY
abbrev H0:=e HZ HZ
lemma Td:M 23 8 32 0 80 40 116 1 0 2 0:=b (c (b (c Aq (N (V (j bH bV)))) (N (U (e HT HT)))) (N (U (g HW (e HW (e (g HX (a (mz 5 22 5) (my 5 22 22))) (e (i (a nQ nQ) HU) (g (g HX (a nQ (my 3 22 22))) (q H0 H0))))))))) (N (U t5))
abbrev aM:=mz 2 19 1
abbrev Ri:=g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (g aM (d aW mB)))))))))))))
abbrev H1:=c (c GJ (N (U (V (a (my 9 16 15) (k dU (a (mz 9 13 9) (my 9 13 13)))))))) (N (U (a (mz 16 19 15) (g aM Ri))))
abbrev H2:=d fZ fZ
abbrev H3:=a iI cA
abbrev H4:=L 1 H3 H3
abbrev H5:=s eA (G 2 cX H4)
abbrev H6:=s (e H2 H2) H5
abbrev H7:=x H6 H6
abbrev nR:=F 4 H7 H7
abbrev H8:=k bC cQ
abbrev H9:=e H8 H8
abbrev Ia:=i H9 H9
abbrev Ib:=i Ia Ia
abbrev Ic:=k BQ l1
abbrev Ie:=g (d mN eB) (a Ic Ic)
abbrev If:=p Ie Ie
abbrev Ig:=u If If
abbrev Ih:=B 4 Ig Ig
abbrev Ii:=C 8 Ih Ih
lemma Te:M 16 29 32 32 298 0 239 1 2 0 0:=J 16 (J 8 (J 8 H1 (N (U nR))) (N (U (A 8 (d Ib Ib) nR)))) (N (U Ii))
abbrev hB:=mz 6 6 5
abbrev Ij:=m (k eJ bF) (X 6 0 0 (V hB) (a hB hB))
abbrev Ik:=e f7 f7
abbrev nS:=h Ik Ik
abbrev Il:=h (A 1 (my 3 8 5) (g g2 e6)) (a (my 5 8 7) (j aD (j aD dK)))
abbrev Im:=C 1 Il Il
abbrev Io:=A 4 (my 8 16 13) (u gY gY)
abbrev Ip:=E 4 Io Io
abbrev Iq:=d dC aY
abbrev Ir:=r (my 2 32 26) (i Dh (d Iq Iq))
abbrev Is:=o Ir Ir
abbrev It:=B 6 Is Is
abbrev Iu:=r (my 4 15 9) (o (my 7 15 9) (i (C 3 q6 (C 3 (Y 3 0 0 (U (V aK)) (U cY)) (G 2 g9 (L 1 g9 g9)))) (e m8 m8)))
abbrev Iv:=t Iu Iu
abbrev Iw:=E 6 Iv Iv
abbrev Ix:=B 12 Iw Iw
lemma Tf:M 16 29 32 96 234 0 121 1 2 0 0:=J 48 (J 24 (J 16 (y (c (y (f kT (N (U (V (my 2 16 14))))) (N (U (V (s Ij Ij))))) (N (U (V (h nS nS))))) (N (U (x Im Im)))) (N (U (C 8 Ip Ip)))) (N (U (F 12 It It)))) (N (U (C 24 Ix Ix)))
lemma Iy:M 1 3 3 0 3 0 0 1 0 12 0:=P rfl
lemma Rq:M 1 3 2 0 0 0 0 1 0 15 0:=P rfl
lemma Rr:M 1 3 3 0 3 0 0 1 0 18 0:=P rfl
lemma Rs:M 1 3 2 0 0 0 0 1 0 21 0:=P rfl
lemma Rt:M 1 6 3 0 6 0 0 1 0 24 0:=P rfl
lemma Ru:M 3 3 1 0 1 0 4 1 0 0 3:=R rfl
lemma Rv:M 3 3 1 0 1 0 4 1 0 0 4:=R rfl
lemma Rw:M 3 3 1 0 1 0 4 1 0 0 5:=R rfl
lemma Rx:M 3 3 1 0 1 0 4 1 0 0 6:=R rfl
lemma Ry:M 3 3 1 0 1 0 4 1 0 0 7:=R rfl
lemma Rz:M 3 3 1 0 0 1 4 1 0 0 8:=R rfl
lemma RA:M 3 3 1 0 1 0 4 1 0 0 9:=R rfl
lemma RB:M 3 3 1 0 0 1 4 1 0 0 10:=R rfl
abbrev hC:=mz 3 15 1
abbrev nT:=my 3 15 5
abbrev hD:=e nT (a nT nT)
abbrev Iz:=g hC hD
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma RD:M 1 7 21 0 63 0 2 1 0 0 11:=P rfl
abbrev IA:=mz 4 18 2
abbrev nU:=my 7 8 3
abbrev IB:=a nU (a nU nU)
abbrev nV:=my 9 15 10
lemma RE:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma RF:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
abbrev IC:=a kL kM
abbrev ID:=h IC IC
abbrev IE:=a ID ID
abbrev nW:=mz 8 9 5
abbrev IF:=a nW (a nW nW)
abbrev IG:=q bC bX
abbrev IH:=d jK jK
abbrev II:=g (e IG IG) (e IH IH)
abbrev IJ:=j f0 (e eG eG)
abbrev IK:=j cW bM
abbrev IL:=O 1 (e IJ IJ) (p (j gT (i eG eG)) (e (k d3 (h IK IK)) (a jP jP)))
abbrev IM:=E 1 IL IL
lemma Tg:M 9 30 32 12 348 0 142 1 0 0 0:=I 7 (K 3 (K 2 (f (f EX (f EY (f EZ (b Iy (N cY))))) (f (f (c (b Rq (N (V c2))) (N (U (V (U a2))))) (b Rr (N cY))) (f (c (b Rs (N (V c2))) (N (U (V (U a2))))) (b Rt (N (V E0)))))) (f (J 2 (f (c Ru (c Rv (c Rw (c Rx (c Ry (c Rz (c RA RB))))))) (N (a (my 4 8 2) gI))) (N (m Hp (h g4 g4)))) (N (V (i Iz Iz))))) (f (J 3 (b RD (N (k dA (i p5 (a IA IA))))) (N (k (g lZ (a fC iV)) (h IB IB)))) (N (k (i hD hD) (h hD (g (a hC hC) (g hC (a nV (a nV nV))))))))) (y (J 3 (c (f (b (f RE RF) j9) (N (V (U (k b7 zL))))) (N (V (h IE IE)))) (N (V (h (j (o nG (G 3 aX (r aX rW))) (a IF IF)) (e II II))))) (N (V (u IM IM))))
abbrev IN:=a (mz 4 4 2) j3
abbrev IP:=d IN IN
abbrev IQ:=d IP IP
abbrev IR:=j cO bT
abbrev IT:=a IR IR
abbrev IU:=l IT IT
abbrev IV:=d IU IU
lemma Th:M 9 8 32 0 112 12 37 1 0 2 0:=b (c CK (N (i IQ IQ))) (N (d IV IV))
lemma Ti:M 9 8 32 0 80 12 46 1 0 2 0:=b (c (c (b (c d1 (N (V (a g1 g1)))) (N Fx)) (N nS)) (N (a kR (d g8 g8)))) (N mI)
abbrev IW:=e dW dW
abbrev IX:=s (a fV fV) (w (d IW IW) H5)
abbrev IY:=w IX IX
lemma Tj:M 16 30 32 32 328 0 239 1 2 0 0:=J 16 (J 8 (J 8 H1 (N (U D7))) (N (U (F 4 IY IY)))) (N (U Ii))
abbrev IZ:=d (Z 1 1 0 uC (V c6)) gI
abbrev I0:=p IZ IZ
abbrev I1:=x I0 I0
abbrev I2:=E 4 I1 I1
abbrev I3:=e kB (a kB (d cX cX))
abbrev I4:=d I3 I3
abbrev nX:=Z 8 0 2 (V (U cX)) (U H4)
abbrev I5:=B 6 (d I4 I4) (Z 4 2 4 (s eA nX) (U (s nX nX)))
abbrev I6:=B 6 I5 I5
abbrev I7:=my 4 6 5
abbrev I8:=my 6 15 9
abbrev I9:=r (d (a I7 I7) cI) (o I8 (o I8 (d Cp (a l0 l0))))
abbrev Ja:=t I9 I9
abbrev Jb:=E 6 Ja Ja
abbrev Jc:=B 12 Jb Jb
lemma Tk:M 16 30 32 96 264 0 119 1 2 0 0:=J 48 (J 24 (J 16 Dd (N (U (C 8 I2 I2)))) (N (U (F 12 I6 I6)))) (N (U (C 24 Jc Jc)))
lemma RH:M 2 6 1 0 0 0 5 1 0 0 0:=R rfl
lemma RI:M 2 5 1 0 0 0 4 1 0 1 1:=R rfl
lemma RJ:M 1 6 2 0 6 0 1 1 0 0 4:=P rfl
lemma RK:M 2 15 1 1 0 0 12 1 0 0 6:=R rfl
lemma RL:M 2 15 1 1 0 0 12 1 0 0 7:=R rfl
lemma RM:M 2 15 1 1 0 0 12 1 0 0 8:=R rfl
lemma RN:M 2 15 1 1 0 0 12 1 0 0 9:=R rfl
lemma RO:M 1 6 2 0 6 0 1 1 0 0 10:=P rfl
abbrev Jd:=mz 9 12 7
abbrev Je:=my 6 9 7
abbrev Jf:=o Je (o Je nA)
abbrev Jg:=t Jf Jf
lemma RQ:M 3 3 1 0 0 1 4 1 0 0 12:=R rfl
lemma RR:M 3 3 1 0 0 1 4 1 0 0 13:=R rfl
lemma RS:M 3 3 1 0 0 1 4 1 0 0 14:=R rfl
lemma RT:M 3 3 1 0 0 1 4 1 0 0 15:=R rfl
lemma RU:M 3 3 1 0 0 1 4 1 0 0 17:=R rfl
lemma RV:M 3 3 1 0 0 1 4 1 0 0 19:=R rfl
lemma RW:M 3 3 1 0 1 0 4 1 0 0 21:=R rfl
lemma RX:M 3 3 1 0 0 1 4 1 0 0 22:=R rfl
lemma RY:M 3 3 1 0 0 1 4 1 0 0 23:=R rfl
lemma RZ:M 3 3 1 0 0 1 4 1 0 0 24:=R rfl
lemma R0:M 3 3 1 0 0 1 4 1 0 0 25:=R rfl
lemma R1:M 3 3 1 0 0 1 4 1 0 0 26:=R rfl
lemma R2:M 3 3 1 0 0 1 4 1 0 0 27:=R rfl
lemma R3:M 3 3 1 0 0 1 4 1 0 0 28:=R rfl
abbrev Jh:=p cE d4
abbrev Ji:=C 1 Jh Jh
abbrev Jj:=o (my 5 9 6) (r fW (H 3 uL cL))
abbrev Jk:=E 3 Jj Jj
abbrev Jl:=g j2 g0
abbrev Jm:=e (r hA (r hA (o (my 3 8 7) kI))) (a Jl Jl)
abbrev nY:=my 5 8 6
abbrev Jn:=a nY nY
abbrev Jo:=O 6 Jn (L 3 i6 i6)
abbrev Jp:=L 12 (L 3 Jm Jm) (L 6 Jo Jo)
lemma Tl:M 11 15 32 80 54 0 3 1 0 0 0:=K 52 (I 24 (c (n (n (n (n (c (f (c RH (f iE (c RI (f qU (N (V aF)))))) (c (f n2 (f jH (f Gc (b Iy (N aK))))) (N (V (U m1))))) (f (b RJ (N (V aE))) (N (V aW)))) RK) RL) RM) RN) (f (b RO (N (V aE))) (N (V aW)))) (J 12 (J 9 (K 3 (c (b bP (b b4 (b pJ h0))) (N (U (V (j qD bV))))) (N (U (V iK)))) (N (U (z (a Jd Jd) (h (D 9 cF (G 8 fB (E 4 iP iP))) (g eF (a (mz 5 9 4) e3))))))) (N (U (L 6 Jg Jg))))) (I 36 (J 12 (J 4 (c (c RQ (c RR (c RS (c RT (c A9 (c RU (c Ba RV))))))) (c (c Bb (c RW RX)) (c RY (c RZ (c R0 (c R1 (c R2 (c R3 Bd)))))))) (N (U (s Ji Ji)))) (N (C 6 Jk Jk))) (N (E 18 Jp Jp)))
lemma Tm:M 11 8 32 0 112 80 29 1 0 2 0:=b (b dO (N DO)) (N CG)
abbrev Jq:=m a0 (g a0 b7)
abbrev Jr:=a Jq Jq
abbrev Js:=l Jr Jr
abbrev Jt:=d Js Js
lemma Tn:M 11 8 32 0 80 80 40 1 0 2 0:=b (b eT (N (a Ho GI))) (N (d Jt Jt))
abbrev Ju:=i gJ gJ
abbrev Jv:=h Ju Ju
abbrev Jw:=mz 4 10 1
abbrev Jx:=a Jw Jw
abbrev Jy:=e Jx Jx
abbrev Jz:=k (e (F 1 eZ eZ) (l gW gW)) (e Jy Jy)
abbrev JA:=w Jz Jz
abbrev JB:=E 4 JA JA
lemma To:M 16 15 32 32 102 0 127 1 2 0 0:=J 16 (J 8 (K 8 (c (f (c cP (N (U (V i4)))) (N (U (V (my 4 16 14))))) (N (U (V (h Jv Jv))))) (N (U i2))) (N (U nR))) (N (U (C 8 JB JB)))
abbrev JC:=d c4 aY
abbrev JD:=t JC JC
abbrev JE:=O 3 b7 (X 3 0 3 hB (V kV))
abbrev JF:=E 3 JE JE
abbrev JG:=o c0 jL
abbrev JH:=e (m JG sC) (m (e c0 rK) (Z 12 0 0 (U (V (U dZ))) (V (U dZ))))
abbrev JI:=L 3 JH JH
abbrev JJ:=B 5 Jn (v nY (G 5 dE (G 5 dE (O 5 bM x1))))
abbrev nZ:=mz 7 10 5
abbrev JK:=a nZ nZ
abbrev JL:=E 5 (L 5 JJ JJ) (e (v nZ (D 5 gC (D 5 gC (H 5 nC (O 5 cE (D 5 bB Es)))))) (a JK JK))
abbrev JM:=my 10 16 13
abbrev JN:=v JM (v JM (F 3 nF (d (h a4 (a dI dI)) Cr)))
abbrev JO:=D 1 bH dQ
abbrev JP:=C 5 (i (C 3 (L 1 JO JO) JG) Er) (v f2 (v f2 (D 5 aP (D 5 aP k0))))
lemma Tp:M 16 15 32 96 38 0 37 1 2 0 0:=K 60 (J 12 (J 12 (K 12 (f AI (N (U (V DS)))) (N (U (V (F 6 JD JD))))) (N (U (V (E 6 JF JF))))) (N (U (V (E 6 JI JI))))) (N (U (A 30 (E 15 JL JL) (A 20 (E 5 JN JN) (F 10 JP JP)))))


theorem initial0 : SwapGrowth.M 32 20 5 36 6 0 184 := by
  suffices p : Masked.Aug Masked.firstMask 5 20 32 36 184 0 6 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact R7

theorem side0 : SwapGrowth.J 32 8 5 0 13 36 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 8 32 0 112 36 13 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact R8

theorem specialSide0 : SwapGrowth.J 32 8 5 0 18 36 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 8 32 0 80 36 18 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact R9

theorem strip0 : SwapGrowth.L 32 20 16 32 159 0 188 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 32 32 188 0 159 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sa

theorem specialStrip0 : SwapGrowth.L 32 20 16 96 59 0 124 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 32 96 124 0 59 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sb

theorem tile0 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide0 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip0 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth0 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial1 : SwapGrowth.M 32 13 7 40 11 0 66 := by
  suffices p : Masked.Aug Masked.firstMask 7 13 32 40 66 0 11 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sg

theorem side1 : SwapGrowth.J 32 8 7 0 21 40 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 7 8 32 0 112 40 21 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact KP

theorem specialSide1 : SwapGrowth.J 32 8 7 0 28 40 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 7 8 32 0 80 40 28 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sh

theorem strip1 : SwapGrowth.L 32 13 16 32 111 0 74 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 13 32 32 74 0 111 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Si

theorem specialStrip1 : SwapGrowth.L 32 13 16 96 25 0 10 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 13 32 96 10 0 25 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sj

theorem tile1 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide1 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip1 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth1 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial2 : SwapGrowth.M 32 14 25 76 135 0 60 := by
  suffices p : Masked.Aug Masked.firstMask 25 14 32 76 60 0 135 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sk

theorem side2 : SwapGrowth.J 32 8 25 0 93 76 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 25 8 32 0 112 76 93 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sl

theorem specialSide2 : SwapGrowth.J 32 8 25 0 118 76 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 25 8 32 0 80 76 118 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sm

theorem strip2 : SwapGrowth.L 32 14 16 32 111 0 104 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 14 32 32 104 0 111 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sn

theorem specialStrip2 : SwapGrowth.L 32 14 16 96 23 0 40 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 14 32 96 40 0 23 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact So

theorem tile2 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide2 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip2 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth2 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial3 : SwapGrowth.M 32 23 11 48 85 0 198 := by
  suffices p : Masked.Aug Masked.firstMask 11 23 32 48 198 0 85 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sp

theorem side3 : SwapGrowth.J 32 8 11 0 37 48 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 8 32 0 112 48 37 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sq

theorem specialSide3 : SwapGrowth.J 32 8 11 0 48 48 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 8 32 0 80 48 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sr

theorem strip3 : SwapGrowth.L 32 23 16 32 191 0 214 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 23 32 32 214 0 191 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ss

theorem specialStrip3 : SwapGrowth.L 32 23 16 96 85 0 150 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 23 32 96 150 0 85 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact St

theorem tile3 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide3 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip3 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth3 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial4 : SwapGrowth.M 32 24 13 116 0 0 160 := by
  suffices p : Masked.Aug Masked.firstMask 13 24 32 116 160 0 0 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Su

theorem side4 : SwapGrowth.J 32 8 13 0 29 116 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 8 32 0 112 116 29 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sv

theorem specialSide4 : SwapGrowth.J 32 8 13 0 42 116 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 8 32 0 80 116 42 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sw

theorem strip4 : SwapGrowth.L 32 24 16 32 191 0 244 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 24 32 32 244 0 191 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sx

theorem specialStrip4 : SwapGrowth.L 32 24 16 96 83 0 180 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 24 32 96 180 0 83 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sy

theorem tile4 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide4 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip4 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth4 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial5 : SwapGrowth.M 32 25 15 120 36 0 154 := by
  suffices p : Masked.Aug Masked.firstMask 15 25 32 120 154 0 36 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sz

theorem side5 : SwapGrowth.J 32 8 15 0 37 120 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 8 32 0 112 120 37 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SA

theorem specialSide5 : SwapGrowth.J 32 8 15 0 52 120 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 8 32 0 80 120 52 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SB

theorem strip5 : SwapGrowth.L 32 25 16 32 207 0 242 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 32 32 242 0 207 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SC

theorem specialStrip5 : SwapGrowth.L 32 25 16 96 97 0 178 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 32 96 178 0 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SD

theorem tile5 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide5 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip5 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth5 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial6 : SwapGrowth.M 32 26 17 60 171 0 244 := by
  suffices p : Masked.Aug Masked.firstMask 17 26 32 60 244 0 171 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SE

theorem side6 : SwapGrowth.J 32 8 17 0 61 60 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 8 32 0 112 60 61 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SF

theorem specialSide6 : SwapGrowth.J 32 8 17 0 78 60 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 8 32 0 80 60 78 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SG

theorem strip6 : SwapGrowth.L 32 26 16 32 207 0 272 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 26 32 32 272 0 207 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SH

theorem specialStrip6 : SwapGrowth.L 32 26 16 96 95 0 208 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 26 32 96 208 0 95 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SI

theorem tile6 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide6 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip6 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth6 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial7 : SwapGrowth.M 32 27 19 128 101 0 174 := by
  suffices p : Masked.Aug Masked.firstMask 19 27 32 128 174 0 101 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SJ

theorem side7 : SwapGrowth.J 32 8 19 0 53 128 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 8 32 0 112 128 53 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SK

theorem specialSide7 : SwapGrowth.J 32 8 19 0 72 128 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 8 32 0 80 128 72 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SM

theorem strip7 : SwapGrowth.L 32 27 16 32 223 0 270 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 27 32 32 270 0 223 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SN

theorem specialStrip7 : SwapGrowth.L 32 27 16 96 109 0 206 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 27 32 96 206 0 109 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SO

theorem tile7 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide7 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip7 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth7 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial8 : SwapGrowth.M 32 16 13 84 17 0 80 := by
  suffices p : Masked.Aug Masked.firstMask 13 16 32 84 80 0 17 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SP

theorem side8 : SwapGrowth.J 32 8 13 0 37 84 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 8 32 0 112 84 37 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SQ

theorem specialSide8 : SwapGrowth.J 32 8 13 0 50 84 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 13 8 32 0 80 84 50 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SR

theorem strip8 : SwapGrowth.L 32 16 16 32 127 0 132 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 16 32 32 132 0 127 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SS

theorem specialStrip8 : SwapGrowth.L 32 16 16 96 35 0 68 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 16 32 96 68 0 35 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SU

theorem tile8 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide8 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip8 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth8 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial9 : SwapGrowth.M 32 25 15 88 91 0 186 := by
  suffices p : Masked.Aug Masked.firstMask 15 25 32 88 186 0 91 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SV

theorem side9 : SwapGrowth.J 32 8 15 0 45 88 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 8 32 0 112 88 45 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SW

theorem specialSide9 : SwapGrowth.J 32 8 15 0 60 88 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 15 8 32 0 80 88 60 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SX

theorem strip9 : SwapGrowth.L 32 25 16 32 207 0 242 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 32 32 242 0 207 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SC

theorem specialStrip9 : SwapGrowth.L 32 25 16 96 97 0 178 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 25 32 96 178 0 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SD

theorem tile9 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide9 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip9 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth9 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial10 : SwapGrowth.M 32 18 17 92 62 0 100 := by
  suffices p : Masked.Aug Masked.firstMask 17 18 32 92 100 0 62 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SY

theorem side10 : SwapGrowth.J 32 8 17 0 53 92 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 8 32 0 112 92 53 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact SZ

theorem specialSide10 : SwapGrowth.J 32 8 17 0 70 92 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 17 8 32 0 80 92 70 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S0

theorem strip10 : SwapGrowth.L 32 18 16 32 143 0 160 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 18 32 32 160 0 143 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S1

theorem specialStrip10 : SwapGrowth.L 32 18 16 96 47 0 96 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 18 32 96 96 0 47 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S2

theorem tile10 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide10 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip10 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth10 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial11 : SwapGrowth.M 32 19 19 96 97 0 94 := by
  suffices p : Masked.Aug Masked.firstMask 19 19 32 96 94 0 97 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S3

theorem side11 : SwapGrowth.J 32 8 19 0 61 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 8 32 0 112 96 61 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S4

theorem specialSide11 : SwapGrowth.J 32 8 19 0 80 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 19 8 32 0 80 96 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S5

theorem strip11 : SwapGrowth.L 32 19 16 32 159 0 158 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 19 32 32 158 0 159 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S6

theorem specialStrip11 : SwapGrowth.L 32 19 16 96 61 0 94 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 19 32 96 94 0 61 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S7

theorem tile11 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide11 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip11 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth11 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial12 : SwapGrowth.M 32 20 5 4 56 0 216 := by
  suffices p : Masked.Aug Masked.firstMask 5 20 32 4 216 0 56 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S8

theorem side12 : SwapGrowth.J 32 8 5 0 21 4 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 8 32 0 112 4 21 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact S9

theorem specialSide12 : SwapGrowth.J 32 8 5 0 26 4 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 8 32 0 80 4 26 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ta

theorem strip12 : SwapGrowth.L 32 20 16 32 159 0 188 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 32 32 188 0 159 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sa

theorem specialStrip12 : SwapGrowth.L 32 20 16 96 59 0 124 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 20 32 96 124 0 59 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sb

theorem tile12 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide12 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip12 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth12 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial13 : SwapGrowth.M 32 29 23 40 351 0 290 := by
  suffices p : Masked.Aug Masked.firstMask 23 29 32 40 290 0 351 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tb

theorem side13 : SwapGrowth.J 32 8 23 0 93 40 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 23 8 32 0 112 40 93 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tc

theorem specialSide13 : SwapGrowth.J 32 8 23 0 116 40 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 23 8 32 0 80 40 116 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Td

theorem strip13 : SwapGrowth.L 32 29 16 32 239 0 298 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 29 32 32 298 0 239 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Te

theorem specialStrip13 : SwapGrowth.L 32 29 16 96 121 0 234 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 29 32 96 234 0 121 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tf

theorem tile13 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide13 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip13 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth13 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial14 : SwapGrowth.M 32 30 9 12 142 0 348 := by
  suffices p : Masked.Aug Masked.firstMask 9 30 32 12 348 0 142 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tg

theorem side14 : SwapGrowth.J 32 8 9 0 37 12 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 8 32 0 112 12 37 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Th

theorem specialSide14 : SwapGrowth.J 32 8 9 0 46 12 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 8 32 0 80 12 46 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ti

theorem strip14 : SwapGrowth.L 32 30 16 32 239 0 328 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 32 32 328 0 239 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tj

theorem specialStrip14 : SwapGrowth.L 32 30 16 96 119 0 264 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 30 32 96 264 0 119 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tk

theorem tile14 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide14 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip14 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth14 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

theorem initial15 : SwapGrowth.M 32 15 11 80 3 0 54 := by
  suffices p : Masked.Aug Masked.firstMask 11 15 32 80 54 0 3 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tl

theorem side15 : SwapGrowth.J 32 8 11 0 29 80 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 8 32 0 112 80 29 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tm

theorem specialSide15 : SwapGrowth.J 32 8 11 0 40 80 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 11 8 32 0 80 80 40 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tn

theorem strip15 : SwapGrowth.L 32 15 16 32 127 0 102 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 15 32 32 102 0 127 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact To

theorem specialStrip15 : SwapGrowth.L 32 15 16 96 37 0 38 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 16 15 32 96 38 0 37 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Tp

theorem tile15 : SwapGrowth.I 32 8 16 0 64 32 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 32 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sc

theorem tileSide15 : SwapGrowth.I 32 8 16 0 80 32 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 32 80 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sd

theorem tileStrip15 : SwapGrowth.I 32 8 16 0 48 96 112 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 112 96 48 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Se

theorem tileBoth15 : SwapGrowth.I 32 8 16 0 64 96 80 := by
  suffices p : Masked.Aug (fun i j k => Masked.firstMask (2+i) (2+j) k) 16 8 32 0 80 96 64 from
    Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second p))
  have eq : region 1 2 2 0 = (fun i j k => Masked.firstMask (2+i) (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Sf

end CriticalTensor.GapTransfers.SeedsOddHalf29

/- # Halving the middle width when the last width is odd

The first 32 columns retain the original mask. For each step of 16 in
width, grow the middle dimension by eight and optionally increase the
starting rate by two. The middle adjustment is independent.
-/

namespace CriticalTensor.GapTransfers.CyclicOddHalf29

open SeedsOddHalf29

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
  ∀ p q T : ℕ, 5≤p → p%2=1 → 8*p≤X+2 →
    2*T+2*p+(if ((X+5)/2)%2=1 then 7 else 6)+2*q=(X+5)/2 →
    (q=0 ∨ 8*q+32≤(X+5)/2) → 3*(X-32)≤32*T+1 →
    CyclicOddHead ((X+5)/2) X p T 32

def Five (X : ℕ) : Prop :=
  ∀ p q T : ℕ, 6≤p → p%2=0 → 12*p≤X+4 →
    2*T+2*p+(if ((X+5)/2)%2=1 then 7 else 6)+2*q=(X+5)/2 →
    (q=0 ∨ 8*q+32≤(X+5)/2) → 3*(X-32)≤32*T+1 →
    CyclicOddHead ((X+5)/2) X p T 32

private theorem branch0 (k : ℕ) : Three (35+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-3)/2
  have rate : p=3+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial0 side0 specialSide0
    strip0 specialStrip0 tile0 tileSide0 tileStrip0 tileBoth0
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((20+8*k)+6)*(37+16*k)+4*3 =
      2*((6+(0+1*k)*13+(2+1*k)*(159+(0+1*k)*64))+(36+(2+1*k)*32))+2*3*(20+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 20+(0+1*k)*8=(20+8*k) by omega,show 5+(2+1*k)*16=(37+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((35+16*k)+5)/2=(20+8*k) by omega,show (35+16*k)+2=(37+16*k) by omega,
    show p*32-2+2*((35+16*k)-32)=(36+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((35+16*k)-32)=184+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch1 (k : ℕ) : Three (37+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-3)/2
  have rate : p=3+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial1 side1 specialSide1
    strip1 specialStrip1 tile1 tileSide1 tileStrip1 tileBoth1
    (1+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((21+8*k)+7)*(39+16*k)+4*3 =
      2*((11+(1+1*k)*21+(2+1*k)*(111+(1+1*k)*64))+(40+(2+1*k)*32))+2*3*(21+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 13+(1+1*k)*8=(21+8*k) by omega,show 7+(2+1*k)*16=(39+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((37+16*k)+5)/2=(21+8*k) by omega,show (37+16*k)+2=(39+16*k) by omega,
    show p*32-2+2*((37+16*k)-32)=(40+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((37+16*k)-32)=66+(1+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch2 (k : ℕ) : Three (39+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-3)/2
  have rate : p=3+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial2 side2 specialSide2
    strip2 specialStrip2 tile2 tileSide2 tileStrip2 tileBoth2
    (1+1*k) q (1+1*k) l (by omega) (by omega) (by omega)
  have cost : ((22+8*k)+6)*(41+16*k)+4*3 =
      2*((135+(1+1*k)*93+(1+1*k)*(111+(1+1*k)*64))+(76+(1+1*k)*32))+2*3*(22+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 14+(1+1*k)*8=(22+8*k) by omega,show 25+(1+1*k)*16=(41+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((39+16*k)+5)/2=(22+8*k) by omega,show (39+16*k)+2=(41+16*k) by omega,
    show p*32-2+2*((39+16*k)-32)=(76+(1+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((39+16*k)-32)=60+(1+1*k)*112-q*1*32-(1+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch3 (k : ℕ) : Three (41+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-3)/2
  have rate : p=3+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial3 side3 specialSide3
    strip3 specialStrip3 tile3 tileSide3 tileStrip3 tileBoth3
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((23+8*k)+7)*(43+16*k)+4*3 =
      2*((85+(0+1*k)*37+(2+1*k)*(191+(0+1*k)*64))+(48+(2+1*k)*32))+2*3*(23+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 23+(0+1*k)*8=(23+8*k) by omega,show 11+(2+1*k)*16=(43+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((41+16*k)+5)/2=(23+8*k) by omega,show (41+16*k)+2=(43+16*k) by omega,
    show p*32-2+2*((41+16*k)-32)=(48+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((41+16*k)-32)=198+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch4 (k : ℕ) : Three (43+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial4 side4 specialSide4
    strip4 specialStrip4 tile4 tileSide4 tileStrip4 tileBoth4
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((24+8*k)+6)*(45+16*k)+4*5 =
      2*((0+(0+1*k)*29+(2+1*k)*(191+(0+1*k)*64))+(116+(2+1*k)*32))+2*5*(24+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 24+(0+1*k)*8=(24+8*k) by omega,show 13+(2+1*k)*16=(45+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((43+16*k)+5)/2=(24+8*k) by omega,show (43+16*k)+2=(45+16*k) by omega,
    show p*32-2+2*((43+16*k)-32)=(116+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((43+16*k)-32)=160+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch5 (k : ℕ) : Three (45+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial5 side5 specialSide5
    strip5 specialStrip5 tile5 tileSide5 tileStrip5 tileBoth5
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((25+8*k)+7)*(47+16*k)+4*5 =
      2*((36+(0+1*k)*37+(2+1*k)*(207+(0+1*k)*64))+(120+(2+1*k)*32))+2*5*(25+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 25+(0+1*k)*8=(25+8*k) by omega,show 15+(2+1*k)*16=(47+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((45+16*k)+5)/2=(25+8*k) by omega,show (45+16*k)+2=(47+16*k) by omega,
    show p*32-2+2*((45+16*k)-32)=(120+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((45+16*k)-32)=154+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch6 (k : ℕ) : Three (47+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-3)/2
  have rate : p=3+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial6 side6 specialSide6
    strip6 specialStrip6 tile6 tileSide6 tileStrip6 tileBoth6
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((26+8*k)+6)*(49+16*k)+4*3 =
      2*((171+(0+1*k)*61+(2+1*k)*(207+(0+1*k)*64))+(60+(2+1*k)*32))+2*3*(26+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 26+(0+1*k)*8=(26+8*k) by omega,show 17+(2+1*k)*16=(49+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((47+16*k)+5)/2=(26+8*k) by omega,show (47+16*k)+2=(49+16*k) by omega,
    show p*32-2+2*((47+16*k)-32)=(60+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((47+16*k)-32)=244+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch7 (k : ℕ) : Three (49+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-5)/2
  have rate : p=5+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial7 side7 specialSide7
    strip7 specialStrip7 tile7 tileSide7 tileStrip7 tileBoth7
    (0+1*k) q (2+1*k) l (by omega) (by omega) (by omega)
  have cost : ((27+8*k)+7)*(51+16*k)+4*5 =
      2*((101+(0+1*k)*53+(2+1*k)*(223+(0+1*k)*64))+(128+(2+1*k)*32))+2*5*(27+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 27+(0+1*k)*8=(27+8*k) by omega,show 19+(2+1*k)*16=(51+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((49+16*k)+5)/2=(27+8*k) by omega,show (49+16*k)+2=(51+16*k) by omega,
    show p*32-2+2*((49+16*k)-32)=(128+(2+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((49+16*k)-32)=174+(0+1*k)*112-q*1*32-(2+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch8 (k : ℕ) : Five (59+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-4)/2
  have rate : p=4+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial8 side8 specialSide8
    strip8 specialStrip8 tile8 tileSide8 tileStrip8 tileBoth8
    (2+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((32+8*k)+6)*(61+16*k)+4*4 =
      2*((17+(2+1*k)*37+(3+1*k)*(127+(2+1*k)*64))+(84+(3+1*k)*32))+2*4*(32+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 16+(2+1*k)*8=(32+8*k) by omega,show 13+(3+1*k)*16=(61+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((59+16*k)+5)/2=(32+8*k) by omega,show (59+16*k)+2=(61+16*k) by omega,
    show p*32-2+2*((59+16*k)-32)=(84+(3+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((59+16*k)-32)=80+(2+1*k)*112-q*1*32-(3+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch9 (k : ℕ) : Five (61+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-4)/2
  have rate : p=4+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial9 side9 specialSide9
    strip9 specialStrip9 tile9 tileSide9 tileStrip9 tileBoth9
    (1+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((33+8*k)+7)*(63+16*k)+4*4 =
      2*((91+(1+1*k)*45+(3+1*k)*(207+(1+1*k)*64))+(88+(3+1*k)*32))+2*4*(33+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 25+(1+1*k)*8=(33+8*k) by omega,show 15+(3+1*k)*16=(63+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((61+16*k)+5)/2=(33+8*k) by omega,show (61+16*k)+2=(63+16*k) by omega,
    show p*32-2+2*((61+16*k)-32)=(88+(3+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((61+16*k)-32)=186+(1+1*k)*112-q*1*32-(3+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch10 (k : ℕ) : Five (63+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-4)/2
  have rate : p=4+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial10 side10 specialSide10
    strip10 specialStrip10 tile10 tileSide10 tileStrip10 tileBoth10
    (2+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((34+8*k)+6)*(65+16*k)+4*4 =
      2*((62+(2+1*k)*53+(3+1*k)*(143+(2+1*k)*64))+(92+(3+1*k)*32))+2*4*(34+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 18+(2+1*k)*8=(34+8*k) by omega,show 17+(3+1*k)*16=(65+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((63+16*k)+5)/2=(34+8*k) by omega,show (63+16*k)+2=(65+16*k) by omega,
    show p*32-2+2*((63+16*k)-32)=(92+(3+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((63+16*k)-32)=100+(2+1*k)*112-q*1*32-(3+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch11 (k : ℕ) : Five (65+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-4)/2
  have rate : p=4+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial11 side11 specialSide11
    strip11 specialStrip11 tile11 tileSide11 tileStrip11 tileBoth11
    (2+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((35+8*k)+7)*(67+16*k)+4*4 =
      2*((97+(2+1*k)*61+(3+1*k)*(159+(2+1*k)*64))+(96+(3+1*k)*32))+2*4*(35+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 19+(2+1*k)*8=(35+8*k) by omega,show 19+(3+1*k)*16=(67+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((65+16*k)+5)/2=(35+8*k) by omega,show (65+16*k)+2=(67+16*k) by omega,
    show p*32-2+2*((65+16*k)-32)=(96+(3+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((65+16*k)-32)=94+(2+1*k)*112-q*1*32-(3+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch12 (k : ℕ) : Five (67+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-2)/2
  have rate : p=2+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial12 side12 specialSide12
    strip12 specialStrip12 tile12 tileSide12 tileStrip12 tileBoth12
    (2+1*k) q (4+1*k) l (by omega) (by omega) (by omega)
  have cost : ((36+8*k)+6)*(69+16*k)+4*2 =
      2*((56+(2+1*k)*21+(4+1*k)*(159+(2+1*k)*64))+(4+(4+1*k)*32))+2*2*(36+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 20+(2+1*k)*8=(36+8*k) by omega,show 5+(4+1*k)*16=(69+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((67+16*k)+5)/2=(36+8*k) by omega,show (67+16*k)+2=(69+16*k) by omega,
    show p*32-2+2*((67+16*k)-32)=(4+(4+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((67+16*k)-32)=216+(2+1*k)*112-q*1*32-(4+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch13 (k : ℕ) : Five (69+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-2)/2
  have rate : p=2+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial13 side13 specialSide13
    strip13 specialStrip13 tile13 tileSide13 tileStrip13 tileBoth13
    (1+1*k) q (3+1*k) l (by omega) (by omega) (by omega)
  have cost : ((37+8*k)+7)*(71+16*k)+4*2 =
      2*((351+(1+1*k)*93+(3+1*k)*(239+(1+1*k)*64))+(40+(3+1*k)*32))+2*2*(37+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 29+(1+1*k)*8=(37+8*k) by omega,show 23+(3+1*k)*16=(71+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((69+16*k)+5)/2=(37+8*k) by omega,show (69+16*k)+2=(71+16*k) by omega,
    show p*32-2+2*((69+16*k)-32)=(40+(3+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((69+16*k)-32)=290+(1+1*k)*112-q*1*32-(3+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch14 (k : ℕ) : Five (71+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_neg (by omega)] at eq
  let l := (p-2)/2
  have rate : p=2+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial14 side14 specialSide14
    strip14 specialStrip14 tile14 tileSide14 tileStrip14 tileBoth14
    (1+1*k) q (4+1*k) l (by omega) (by omega) (by omega)
  have cost : ((38+8*k)+6)*(73+16*k)+4*2 =
      2*((142+(1+1*k)*37+(4+1*k)*(239+(1+1*k)*64))+(12+(4+1*k)*32))+2*2*(38+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 30+(1+1*k)*8=(38+8*k) by omega,show 9+(4+1*k)*16=(73+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((71+16*k)+5)/2=(38+8*k) by omega,show (71+16*k)+2=(73+16*k) by omega,
    show p*32-2+2*((71+16*k)-32)=(12+(4+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((71+16*k)-32)=348+(1+1*k)*112-q*1*32-(4+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

private theorem branch15 (k : ℕ) : Five (73+16*k) := by
  intro p q T hp parity low eq steps room
  rw [if_pos (by omega)] at eq
  let l := (p-4)/2
  have rate : p=4+l*2 := by dsimp only [l];omega
  have grown := SwapGrowth.grow_weighted (D:=1) (e:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) initial15 side15 specialSide15
    strip15 specialStrip15 tile15 tileSide15 tileStrip15 tileBoth15
    (3+1*k) q (4+1*k) l (by omega) (by omega) (by omega)
  have cost : ((39+8*k)+7)*(75+16*k)+4*4 =
      2*((3+(3+1*k)*29+(4+1*k)*(127+(3+1*k)*64))+(80+(4+1*k)*32))+2*4*(39+8*k)+6 := by ring
  have price := price_change (q:=q) (h:=32) (T:=T) (by omega) rate (by omega) cost
  rw [show 15+(3+1*k)*8=(39+8*k) by omega,show 11+(4+1*k)*16=(75+16*k) by omega,←price] at grown
  unfold CyclicOddHead
  dsimp only
  rw [show ((73+16*k)+5)/2=(39+8*k) by omega,show (73+16*k)+2=(75+16*k) by omega,
    show p*32-2+2*((73+16*k)-32)=(80+(4+1*k)*32)+l*(2*32) by omega,
    show 32*T+1-3*((73+16*k)-32)=54+(3+1*k)*112-q*1*32-(4+1*k)*32-l*(2*32) by omega]
  exact SwapGrowth.unswap grown

theorem coverThree {X : ℕ} (lo : 35≤X) (par : X%2=1) : Three X := by
  let k := (X-35)/16
  have choices : X=35+16*k ∨
      X=37+16*k ∨
      X=39+16*k ∨
      X=41+16*k ∨
      X=43+16*k ∨
      X=45+16*k ∨
      X=47+16*k ∨
      X=49+16*k := by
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

theorem coverFive {X : ℕ} (lo : 59≤X) (par : X%2=1) : Five X := by
  let k := (X-59)/16
  have choices : X=59+16*k ∨
      X=61+16*k ∨
      X=63+16*k ∨
      X=65+16*k ∨
      X=67+16*k ∨
      X=69+16*k ∨
      X=71+16*k ∨
      X=73+16*k := by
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

end CriticalTensor.GapTransfers.CyclicOddHalf29

/- # The odd-width branch with a halved middle dimension -/

namespace CriticalTensor.GapTransfers

theorem half_odd_span {d x y : ℕ} (odd : x%2=1)
    (region : (5≤d-x ∧ d-x<x ∧ x<2*(d-x) ∧ cyclicHeight d x y%2=1) ∨
      (5≤d-2*x ∧ d-2*x<x ∧ x<2*(d-2*x) ∧ cyclicFiveHeight d x y%2=1))
    (area : x*y+5*d=4*d*d+2) :
    let a:=2*d+x
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) := by
  rcases region with ⟨hp,near,narrow,par⟩|⟨hp,near,narrow,par⟩
  · refine of_cyclic_core (by omega) odd (by omega) area
      (cyclic_half_odd_core odd hp near narrow area rfl rfl par ?_)
    intro p X q T rate rem parity lo _ eq steps room
    refine CyclicOddHalf29.coverThree (by omega) parity p q T rate rem lo ?_ steps room
    split <;> omega
  refine of_cyclic_five (by omega) odd (by omega) area
    (cyclic_five_half_odd_core odd hp near narrow area rfl rfl par ?_)
  intro p X q T rate rem parity lo _ eq steps room
  refine CyclicOddHalf29.coverFive (by omega) parity p q T rate rem lo ?_ steps room
  split <;> omega

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R3.H3 := by
  intro d x y e j hd order area kind a b c r fit
  refine CriticalTensor.Gap.shift_span (e:=e) (by omega : 3≤d) order area ?_ j fit
  obtain ⟨rfl,odd,_,_,_,region⟩ := kind
  exact half_odd_span odd region area
