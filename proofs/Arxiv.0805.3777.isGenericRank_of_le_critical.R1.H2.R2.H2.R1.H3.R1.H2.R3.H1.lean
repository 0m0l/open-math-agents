import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R3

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

/- # Three remaining starts through first dimension 61 -/

namespace Window61.Trees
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
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@A 1
abbrev d:=@D 0
abbrev e:=@C 0
abbrev f:=@E 0
abbrev g:=@F 0
abbrev h:=@A 2
abbrev i:=@A 3
abbrev j:=@G 0
abbrev k:=@H 0
abbrev l:=@C 3
abbrev m:=@C 1
abbrev n:=@B 3
abbrev o:=@O 0
abbrev p:=@E 3
abbrev q:=@C 2
abbrev r:=@L 0
abbrev s:=@D 1
abbrev t:=@A 5
abbrev u:=@A 6
abbrev v:=@C 4
abbrev w:=@S 0
abbrev x:=@F 3
abbrev y:=@D 3
abbrev z:=@B 15
abbrev W:=@D 2

abbrev oD:=mz 2 12 1
abbrev d9:=d oD oD
abbrev fQ:=mz 2 6 1
abbrev aF:=d fQ fQ
abbrev fR:=mz 2 2 2
abbrev dE:=X 0 0 0 fR (V fR)
abbrev aK:=mz 2 5 1
abbrev bZ:=d aK aK
abbrev b0:=o dE bZ
abbrev b1:=a d9 (T 0 aF b0)
abbrev Bi:=mz 2 25 1
abbrev dF:=d Bi Bi
abbrev aR:=a b1 dF
abbrev bK:=a aR aR
abbrev Bj:=T 0 aF aF
abbrev b2:=mz 2 13 1
abbrev cO:=d b2 b2
abbrev i2:=a Bj cO
abbrev Bk:=mz 2 26 1
abbrev oE:=d Bk Bk
abbrev Bl:=a i2 oE
abbrev Bm:=a bK (a aR Bl)
abbrev b3:=mz 2 2 1
abbrev Bn:=mr 2 2
abbrev oF:=d Bn b3
abbrev eA:=Z 1 0 1 (V (U b3)) (U oF)
abbrev fS:=mz 2 4 1
abbrev bA:=d fS fS
abbrev i3:=a eA bA
abbrev oG:=T 1 aF i3
abbrev eB:=mr 2 7
abbrev aL:=mz 2 7 1
abbrev Bo:=d eB aL
abbrev oH:=a (T 1 aF Bo) cO
abbrev Bp:=c dF oH
abbrev oI:=c aR Bp
abbrev Bq:=l Bm (h (e (a (a (c d9 oG) dF) aR) bK) (m oI oI))
abbrev eC:=my 2 14 7
abbrev oJ:=mz 2 14 1
abbrev aU:=d oJ oJ
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev cP:=my 2 4 2
abbrev oK:=d cP cP
abbrev a1:=a aC oK
abbrev bB:=f aL a1
abbrev cQ:=f aL bB
abbrev i4:=f aL cQ
abbrev Br:=mz 7 9 7
abbrev Bs:=my 7 9 9
abbrev i5:=b Br Bs
abbrev Bt:=j i4 i5
abbrev Bu:=j (e (f eC aU) (b (my 8 14 14) (mz 8 14 8))) (e Bt Bt)
abbrev fT:=b (my 4 14 14) (mz 4 14 4)
abbrev Bv:=f aL i4
abbrev eD:=r aL Bv
abbrev Bw:=e (f eC fT) (g eD eD)
abbrev Bx:=j cQ i5
abbrev By:=b (my 14 25 25) (mz 14 25 14)
abbrev eE:=e a1 a1
abbrev i6:=f aL eE
abbrev Bz:=g i6 i6
abbrev BA:=j a1 Bz
abbrev BB:=b (mz 7 25 7) (my 7 25 25)
abbrev BC:=a (a BA (b (mz 7 13 7) (my 7 13 13))) BB
abbrev oL:=b (mz 7 51 7) (my 7 51 51)
abbrev eF:=a BC oL
abbrev aM:=mz 2 3 1
abbrev aV:=r aM aC
abbrev aN:=k aM aV
abbrev a2:=k aM aN
abbrev b4:=k aM a2
abbrev BD:=e b4 b4
abbrev bL:=my 2 6 3
abbrev bC:=d fQ bL
abbrev cR:=g aN aN
abbrev bD:=b (mz 3 8 3) (my 3 8 8)
abbrev i7:=a aN bD
abbrev BE:=a (a i7 i7) (b (mz 3 27 3) (my 3 27 27))
abbrev oM:=a (a (a (a BD (g bC cR)) (b (my 6 13 13) (mz 6 13 6))) (b (my 6 25 25) (mz 6 25 6))) (e BE BE)
abbrev aO:=b (mz 3 7 3) (my 3 7 7)
abbrev oN:=a aV aO
abbrev dG:=b (mz 3 15 3) (my 3 15 15)
abbrev oO:=a oN dG
abbrev i8:=a oO oO
abbrev aW:=mr 2 3
abbrev cS:=d aW aM
abbrev oP:=a (j cS aN) aO
abbrev BF:=c oP oP
abbrev BG:=h oO BF
abbrev oQ:=h i8 BG
abbrev b5:=b (mz 3 50 3) (my 3 50 50)
abbrev a3:=b (mz 3 25 3) (my 3 25 25)
abbrev aX:=g aC aC
abbrev cT:=k aM aX
abbrev fU:=k aW cT
abbrev bM:=a aV aV
abbrev bN:=k aM bM
abbrev i9:=a fU bN
abbrev bE:=b (mz 3 13 3) (my 3 13 13)
abbrev BH:=c a3 (a i9 bE)
abbrev fV:=c b5 BH
abbrev BI:=c oQ fV
abbrev fW:=o cS bA
abbrev fX:=c aR (c dF (a (T 1 aF fW) cO))
abbrev jA:=m fX fX
abbrev oR:=d bL bL
abbrev jB:=a oR a1
abbrev fY:=f b2 jB
abbrev oS:=f b2 fY
abbrev BJ:=f b2 (f b2 (f b2 (f b2 oS)))
abbrev BK:=e fY BJ
abbrev BL:=e fY fY
abbrev BM:=b (mz 13 25 13) (my 13 25 25)
abbrev oT:=b (mz 13 51 13) (my 13 51 51)
abbrev BN:=j BK (b (mz 13 14 13) (my 13 14 14))
abbrev oU:=a (a BN BN) oT
abbrev BO:=A 7 (e (l Bq Bq) (a (a (a Bu Bu) (a (g Bw (g Bx Bx)) By)) (e eF eF))) (e (C 7 (a oM oM) (v BI (h jA jA))) (a (a (a (j BK (g BL BJ)) BM) oT) oU))
abbrev a4:=Z 2 0 0 (U (V (U b3))) dE
abbrev fZ:=a a4 a4
abbrev BP:=a (a fZ fZ) cO
abbrev oV:=a aR (a BP oE)
abbrev eG:=a Bm (a oV oV)
abbrev BQ:=c bK fX
abbrev jC:=a oG cO
abbrev BR:=c dF jC
abbrev jD:=c aR BR
abbrev oW:=a aR (a b1 oE)
abbrev jE:=c BQ (a jD oW)
abbrev BS:=e bK bK
abbrev jF:=e aR aR
abbrev f0:=b (my 4 25 25) (mz 4 25 4)
abbrev bO:=b (my 4 6 6) (mz 4 6 4)
abbrev b6:=mr 2 4
abbrev BT:=f b6 oK
abbrev f1:=T 0 dE dE
abbrev a5:=e f1 f1
abbrev BU:=j BT a5
abbrev f2:=b (my 4 13 13) (mz 4 13 4)
abbrev cU:=d b6 cP
abbrev bP:=Z 2 0 0 (U (V (U b3))) bA
abbrev oX:=d bP bP
abbrev oY:=j cU oX
abbrev BV:=c bO oY
abbrev BW:=c f0 (a BV f2)
abbrev BX:=c jF BW
abbrev BY:=l (q eG jE) (l eG (h (c BS (c jF (c f0 (a (c bO BU) f2)))) (c BX BX)))
abbrev aG:=j aC aX
abbrev a6:=a aG aG
abbrev BZ:=a a6 a6
abbrev aS:=j aC BZ
abbrev aD:=a BZ aS
abbrev a7:=b (mz 3 5 3) (my 3 5 5)
abbrev aA:=j aC a6
abbrev bF:=a (a a7 aG) aA
abbrev bQ:=a bF bF
abbrev B0:=a aD bQ
abbrev cV:=k aM aG
abbrev oZ:=k aM cV
abbrev B1:=a fU oZ
abbrev o0:=c aD (c bF (c a6 B1))
abbrev B2:=c B0 o0
abbrev o1:=k aW aN
abbrev aE:=a aX aX
abbrev B3:=a o1 aE
abbrev o2:=a a2 aE
abbrev B4:=c bF (a B3 o2)
abbrev jG:=c aD B4
abbrev B5:=b (mz 3 9 3) (my 3 9 9)
abbrev o3:=a aN B5
abbrev B6:=a a6 o3
abbrev B7:=a aD (a B6 aS)
abbrev o4:=a aD (a (a a6 (a cT bD)) aS)
abbrev B8:=a B0 o4
abbrev o5:=c (c B2 (a jG B7)) (c B8 (a jG o4))
abbrev o6:=h B2 (c jG jG)
abbrev B9:=a B8 (a o4 B7)
abbrev f3:=d o6 B9
abbrev Ca:=l f3 f3
abbrev Cb:=E 12 o5 (u Ca Ca)
abbrev Cc:=b (p jE o6) (f eG B9)
abbrev Cd:=D 5 Cc Cc
abbrev Ce:=C 10 Cd Cd
abbrev Cf:=e eG (e eG eG)
abbrev o7:=b (mz 3 12 3) (my 3 12 12)
abbrev Cg:=h (a (a (c o7 i9) a3) b5) oQ
abbrev Ch:=mz 2 24 1
abbrev bG:=d aM aM
abbrev dH:=o bG bG
abbrev o8:=a bG dH
abbrev bR:=a aF o8
abbrev f4:=a aR (a (d Ch Ch) (a d9 bR))
abbrev o9:=a bK f4
abbrev Ci:=e Cg (e o9 o9)
abbrev jH:=c b5 (c a3 (a B3 bE))
abbrev Cj:=m jD jD
abbrev pA:=b (mz 7 14 7) (my 7 14 14)
abbrev pB:=a (j bB (g cQ cQ)) pA
abbrev pC:=C 13 (b Cf Cf) (A 7 (n Ci Ci) (b (v (c oQ jH) (h Cj Cj)) (a (a (a pB pB) oL) eF)))
abbrev Ck:=A 13 pC pC
abbrev Cl:=B 26 Ck Ck
abbrev bH:=mz 2 15 1
abbrev f5:=my 2 8 4
abbrev bI:=a a1 (d f5 f5)
abbrev f6:=e bI bI
abbrev f7:=f bH f6
abbrev jI:=e f6 f6
abbrev Cm:=e bI jI
abbrev jJ:=e bI (e f7 f7)
abbrev Cn:=a (j f7 (j bI (g jI jI))) (j Cm (g f7 jJ))
abbrev Cp:=mz 4 50 2
abbrev Cq:=b Cp Cp
abbrev Cr:=mz 8 50 4
abbrev Cs:=e (e aD Cq) (b Cr Cr)
abbrev Ct:=g jJ jJ
abbrev f8:=f bH bI
abbrev Cu:=e f8 f8
abbrev Cv:=g f7 (e f8 (f bH Cu))
abbrev Cw:=a Cs (a Ct (j jJ Cv))
abbrev bS:=e bI f6
abbrev jK:=f bH bS
abbrev pD:=f bH jK
abbrev pE:=a (a (a Cn Cn) Cw) (a (a Cs (a Ct (j (f bH Cm) (g pD pD)))) Cw)
abbrev pF:=W jE jE
abbrev Cx:=C 8 (v o6 pF) (v pF pF)
abbrev jL:=b Cx pE
abbrev bT:=my 5 15 7
abbrev f9:=b bT bT
abbrev Cy:=mz 2 4 2
abbrev dI:=k dE aC
abbrev cW:=e dI dI
abbrev dJ:=my 3 6 3
abbrev cX:=d fS cP
abbrev Cz:=Z 1 0 0 (U (V (Z 2 0 0 (U (V (U b3))) (V (U b3))))) cX
abbrev CA:=d (my 2 6 4) Cz
abbrev dK:=mz 4 4 1
abbrev gA:=mz 4 4 3
abbrev gB:=b gA gA
abbrev CB:=d gB gB
abbrev pG:=Z 12 0 0 (U (V (U dK))) CB
abbrev jM:=mz 5 5 1
abbrev CC:=b jM jM
abbrev pH:=a (d (k Cy cW) (f dJ (d dJ CA))) (r pG (X 20 0 0 (V jM) (b jM CC)))
abbrev CD:=d f9 pH
abbrev gC:=d bT (b f9 f9)
abbrev gD:=my 8 15 10
abbrev CE:=my 2 15 5
abbrev CF:=d CE CE
abbrev pI:=f aW bG
abbrev CG:=c pI pI
abbrev jN:=g aV aV
abbrev bU:=mr 2 6
abbrev CH:=s bU bU
abbrev gE:=E 2 bU CH
abbrev CI:=C 5 gC (B 5 gD (B 5 gD (B 5 gD (E 5 CF (i (g CG (f bL jN)) (g (p fQ gE) cR))))))
abbrev pJ:=mz 15 25 8
abbrev CJ:=b pJ pJ
abbrev gF:=b pJ (b CJ CJ)
abbrev b7:=f aK dI
abbrev pK:=mz 5 5 2
abbrev CK:=j (b fR fR) aC
abbrev b8:=mz 3 3 1
abbrev pL:=X 6 0 0 (V b8) b8
abbrev eH:=b pK (r CK (k a4 pL))
abbrev CL:=k b7 eH
abbrev jO:=mr 3 3
abbrev CM:=B 1 jO jO
abbrev CN:=H 4 jO (S 2 CM CM)
abbrev pM:=my 7 15 8
abbrev CO:=b pM pM
abbrev gG:=b pM (b CO CO)
abbrev pN:=mz 15 27 8
abbrev CP:=b pN pN
abbrev CQ:=a gF gF
abbrev pO:=f pH (f pH gC)
abbrev CR:=t CQ (t gF (F 5 pO CI))
abbrev dL:=t (t (t (a (F 5 (e CD CD) CI) gF) (a (g (E 5 bT (E 5 bT (E 5 bT (E 5 bT (D 5 bT (B 5 bT (t CL (j CN eH)))))))) (e gG gG)) (b pN (b CP CP)))) CR) (a CR (a CQ (a gF (g pO pO))))
abbrev CS:=B 20 Cx dL
abbrev jP:=D 55 (B 35 (z pE jL) CS) (B 20 CS (B 20 pE dL))
abbrev gH:=a aN aE
abbrev cY:=a gH bE
abbrev eI:=a cY a3
abbrev pP:=a eI b5
abbrev pQ:=b (mz 3 51 3) (my 3 51 51)
abbrev pR:=a eI pQ
abbrev pS:=mz 3 3 3
abbrev CT:=X 0 0 0 (V pS) pS
abbrev b9:=b pS CT
abbrev cA:=Z 6 0 0 (U (V (U b8))) b9
abbrev pT:=Z 6 0 0 (U (V (U b8))) cA
abbrev CU:=k b8 pT
abbrev CV:=a CU CU
abbrev jQ:=mz 3 9 2
abbrev CW:=b jQ jQ
abbrev gI:=d jQ CW
abbrev pU:=a cA gI
abbrev pV:=a CV pU
abbrev pW:=mz 3 25 2
abbrev CX:=d pW (b pW pW)
abbrev jR:=a pV CX
abbrev CY:=o b9 b9
abbrev cZ:=a b9 b9
abbrev pX:=mz 3 13 2
abbrev gJ:=d pX (b pX pX)
abbrev pY:=a (a CY cZ) gJ
abbrev CZ:=a pY pY
abbrev pZ:=b b8 b8
abbrev dM:=w pZ pZ
abbrev jS:=o b9 dM
abbrev p0:=a CZ (a (a CV gJ) (a (T 0 cZ jS) pU))
abbrev p1:=p (a pP pR) (d Cg (a (a (a pV pV) jR) p0))
abbrev C0:=a bK oW
abbrev C1:=d bU bL
abbrev C2:=mz 5 12 4
abbrev C3:=mz 5 13 3
abbrev C4:=b C3 C3
abbrev C5:=b C4 C4
abbrev p2:=mz 5 25 3
abbrev p3:=b p2 p2
abbrev C6:=b p3 p3
abbrev C7:=a (a (b (e (o C1 bC) i7) (b C2 C2)) C5) C6
abbrev gK:=b dK dK
abbrev eJ:=my 3 4 3
abbrev C8:=b eJ eJ
abbrev jT:=w C8 C8
abbrev C9:=Z 12 0 0 (U (V (U gK))) (V (U jT))
abbrev Da:=mz 5 15 3
abbrev Db:=b Da Da
abbrev Dc:=a (d (my 4 10 9) (a C9 C9)) (b Db Db)
abbrev gL:=b (mz 3 4 3) (my 3 4 4)
abbrev gM:=r cP gL
abbrev p4:=my 3 4 1
abbrev jU:=b p4 p4
abbrev Dd:=d p4 jU
abbrev aY:=k Bn a4
abbrev p5:=r aY jU
abbrev eK:=mz 5 5 4
abbrev p6:=D 4 p1 (E 4 (e C0 C0) (h (c C7 C7) (h (a Dc Dc) (h C6 (h C5 (c (d (r cU gM) (g Dd Dd)) (k p5 (X 5 0 0 (V eK) (b eK (b eK eK))))))))))
abbrev De:=C 14 (E 7 (n p1 p1) p6) (C 7 p6 p6)
abbrev Df:=my 2 3 0
abbrev dN:=a aC (d Df Df)
abbrev eL:=d dN dN
abbrev jV:=d eL eL
abbrev gN:=mz 4 7 3
abbrev jW:=b gN gN
abbrev jX:=b gN jW
abbrev Dg:=d jX jX
abbrev Dh:=a jX jX
abbrev Di:=d Dh Dh
abbrev Dj:=a (j jV Dg) Di
abbrev p7:=mz 3 6 3
abbrev jY:=e aG (b p7 p7)
abbrev Dk:=a jY jY
abbrev p8:=mz 4 13 3
abbrev jZ:=b p8 (b p8 p8)
abbrev Dl:=a jZ jZ
abbrev p9:=d (n (my 6 101 96) (q fX jA)) (a (a Dj Dj) (a (a (b Dk Dk) (d jZ jZ)) (d Dl Dl)))
abbrev dO:=mz 4 6 3
abbrev Dm:=b dO dO
abbrev gO:=d Dm Dm
abbrev qA:=X 12 0 0 (V dK) gK
abbrev Dn:=w qA qA
abbrev gP:=d jW jW
abbrev Do:=a (T 0 gO gO) (o Dn gP)
abbrev Dp:=mz 5 51 3
abbrev Dq:=b Dp Dp
abbrev j0:=f jA (a (d (my 4 50 45) (a Do Do)) (b Dq Dq))
abbrev Dr:=E 4 p9 (W j0 j0)
abbrev Ds:=C 14 (E 7 (i p9 p9) (D 4 (p (a pR pR) (d BI (a p0 p0))) (h j0 j0))) (A 7 Dr Dr)
abbrev Dt:=A 54 (C 27 De De) (C 27 Ds Ds)
abbrev Du:=c BQ (a jD oV)
abbrev Dv:=b (v (h (c pP fV) (c jH jH)) (q Du Du)) (a (a (a BC (b (mz 7 50 7) (my 7 50 50))) eF) (a eF eF))
abbrev Dw:=C 14 pC (C 7 Dv Dv)
abbrev Dx:=C 27 Dw Dw
abbrev Dy:=n (my 4 403 383) f3
abbrev j1:=l Dy Dy
abbrev Dz:=C 6 j1 j1
abbrev DA:=C 12 (B 9 (my 6 806 766) (E 6 o5 (i f3 f3))) (u j1 j1)
abbrev j2:=B 20 dL dL
abbrev DB:=D 40 j2 j2
abbrev DC:=c o9 (a oI oW)
abbrev j3:=s DC DC
abbrev DD:=q j3 j3
abbrev DE:=D 35 (z jL jL) (B 20 jL dL)
abbrev DF:=C 105 jP jP
abbrev qB:=b (mz 3 100 3) (my 3 100 100)
abbrev a8:=b p7 (my 3 6 6)
abbrev DG:=k aW aG
abbrev j4:=c a8 DG
abbrev DH:=a a7 aE
abbrev DI:=c a3 (a j4 DH)
abbrev DJ:=a j4 bE
abbrev j5:=c b5 (c a3 DJ)
abbrev DK:=h (c qB (c b5 DI)) (c j5 j5)
abbrev DL:=a aG a8
abbrev DM:=a (a DL bE) a3
abbrev qC:=b (mz 3 101 3) (my 3 101 101)
abbrev DN:=a bN bN
abbrev DO:=a DL DN
abbrev DP:=a (a (a DM DM) qC) (a (a b5 (a a3 DO)) qC)
abbrev DQ:=e DK DP
abbrev DR:=i DQ DQ
abbrev qD:=a aD aD
abbrev DS:=a i9 o2
abbrev DT:=c bF DS
abbrev DU:=a aG aO
abbrev DV:=a a6 DU
abbrev DW:=a (c aD (a (c a6 j4) aS)) (a aD (a DV aS))
abbrev DX:=a a6 bE
abbrev gQ:=c (c (c qD (c aD DT)) DW) (c (a qD (a aD (a DX aS))) DW)
abbrev qE:=E 6 gQ (y gQ gQ)
abbrev DY:=D 15 DR (B 9 DR qE)
abbrev DZ:=a bQ bQ
abbrev D0:=c bQ B4
abbrev eM:=a bF DO
abbrev D1:=a (a (a gH gH) aS) eM
abbrev D2:=a CT aE
abbrev D3:=a D2 aA
abbrev c0:=a b1 b1
abbrev aH:=d aL aL
abbrev D4:=a dH aH
abbrev qF:=a D4 D4
abbrev qG:=c (a (a c0 c0) (a c0 (a i2 qF))) (a (c c0 (c b1 oH)) (a c0 (a BP qF)))
abbrev qH:=mz 2 50 1
abbrev dP:=d qH qH
abbrev D5:=a aR dP
abbrev j6:=mz 2 8 1
abbrev bJ:=d j6 j6
abbrev qI:=a bP bJ
abbrev j7:=a dP (a b1 (a qI qI))
abbrev D6:=a D5 j7
abbrev gR:=c dP (c dF (o oG cO))
abbrev qJ:=c D6 (a gR j7)
abbrev D7:=s qJ qJ
abbrev qK:=v gQ (h D7 D7)
abbrev D8:=B 7 qK qK
abbrev D9:=d b6 fS
abbrev Ea:=T 1 bG D9
abbrev j8:=c aR (c dF (a (c aF Ea) cO))
abbrev Eb:=c (c D5 j8) (a gR (a dP Bl))
abbrev Ec:=v DK (q Eb Eb)
abbrev j9:=a D6 (a j7 j7)
abbrev qL:=e Ec (e j9 (e j9 DP))
abbrev Ed:=A 7 qL qL
abbrev Ee:=C 9 qE qE
abbrev kA:=E 18 gQ Ee
abbrev Ef:=B 35 Ed (B 21 Ed kA)
abbrev Eg:=h b5 BG
abbrev Eh:=h (a (a (c o7 j4) a3) b5) Eg
abbrev Ei:=a pB BB
abbrev qM:=a (a Ei Ei) (b (mz 7 101 7) (my 7 101 101))
abbrev Ej:=f b2 BL
abbrev gS:=o aF aH
abbrev Ek:=a f2 (d gS gS)
abbrev El:=e (q gR (m gR gR)) (a (b (my 8 50 50) (mz 8 50 8)) (a (b (my 8 25 25) (mz 8 25 8)) (e Ek Ek)))
abbrev Em:=C 12 (C 7 (C 7 (e qJ (e j9 j9)) Ec) qL) (u (e (e (l Eh Eh) qM) (e qM qM)) (C 6 (a (a (a (j (e fY (e oS oS)) (g Ej Ej)) BM) oT) (b (mz 13 101 13) (my 13 101 101))) (i El El)))
abbrev En:=A 27 Em Em
abbrev qN:=B 135 En (B 81 En (C 42 (C 21 Ee kA) (C 21 kA kA)))
abbrev Eo:=my 2 25 5
abbrev Ep:=d Eo Eo
abbrev Er:=my 2 6 0
abbrev qO:=d Er Er
abbrev qP:=a dN qO
abbrev Es:=my 2 13 1
abbrev Et:=d Es Es
abbrev kB:=a qP Et
abbrev Eu:=my 2 50 5
abbrev qQ:=o fZ aH
abbrev kC:=a Bj qQ
abbrev Ev:=a (a kC b1) c0
abbrev Ew:=d (a (a Ep kB) (d Eu Eu)) Ev
abbrev kD:=d kB b1
abbrev Ex:=a kD kD
abbrev Ey:=my 2 25 20
abbrev Ez:=f Ey (d Ey kC)
abbrev EA:=mz 4 5 1
abbrev eN:=b EA EA
abbrev EB:=mz 4 13 1
abbrev EC:=my 2 50 50
abbrev cB:=f EC aD
abbrev eO:=a cB cB
abbrev kE:=d eO eO
abbrev eP:=d cB cB
abbrev ED:=e eP eP
abbrev qR:=f (my 2 6 6) aG
abbrev eQ:=a qR qR
abbrev eR:=d eQ eQ
abbrev kF:=f bL a8
abbrev EE:=b kF kF
abbrev gT:=my 3 4 2
abbrev dQ:=my 2 4 3
abbrev eS:=s dQ aY
abbrev EF:=L 1 gT (s gT eS)
abbrev eT:=f Cy aX
abbrev eU:=d eT eT
abbrev kG:=r EF eU
abbrev EG:=my 2 26 26
abbrev gU:=f EG aS
abbrev gV:=d gU gU
abbrev qS:=a (c eR (c EE kG)) gV
abbrev EH:=my 2 26 6
abbrev EI:=a b1 (a gS gS)
abbrev qT:=my 2 5 3
abbrev EJ:=o oF bG
abbrev EK:=E 1 qT EJ
abbrev kH:=mz 3 5 2
abbrev EL:=b kH kH
abbrev gW:=d aE aE
abbrev qU:=c eR (B 1 (my 4 13 12) (a (d EK EL) gW))
abbrev EM:=E 2 (a Ex (d (a kB (d EH EH)) EI)) (h ED (a (m qU qU) (e gV gV)))
abbrev EN:=A 4 (E 2 (c Ew (c Ex (c Ez (a (c cR (k aY eN)) (b EB EB))))) (h (e kE kE) (h ED (m qS qS)))) (h EM EM)
abbrev EO:=c eP (a qU gV)
abbrev gX:=h (c kE (c eP qS)) (c EO EO)
abbrev kI:=l gX gX
abbrev EP:=C 6 kI kI
abbrev EQ:=my 13 806 699
abbrev qV:=a eI eI
abbrev gY:=a cY cY
abbrev ER:=c eI (c cY DJ)
abbrev qW:=b (mz 3 26 3) (my 3 26 26)
abbrev ES:=a qV (a gY (a DX qW))
abbrev ET:=a bM bM
abbrev EU:=a eI (a cY (a DU bE))
abbrev EV:=e (h (c qV (c gY DI)) (c ER ER)) (a ES (a (a gY (a (a ET bE) qW)) EU))
abbrev EW:=a (k aW a6) bE
abbrev EX:=a (c gY BH) EU
abbrev EY:=c (a Ev (a (a i2 i2) EI)) (a (c c0 (c kC oH)) (a c0 (a kC qF)))
abbrev EZ:=m EY EY
abbrev gZ:=Y 3 0 0 dH (U bC)
abbrev E0:=j cS aG
abbrev E1:=c gZ (E 1 (my 2 8 7) E0)
abbrev E2:=c eO (c cB (a (c eQ (E 1 (my 2 14 12) B1)) gU))
abbrev E3:=i gX gX
abbrev E4:=E 6 (h (c (a eO eO) (c eO (c cB (a (c eQ E1) gU)))) (c E2 E2)) E3
abbrev qX:=f aD (d aD aD)
abbrev kJ:=b (my 6 50 50) qX
abbrev E5:=a kJ kJ
abbrev E6:=mz 2 6 2
abbrev g0:=f E6 aG
abbrev qY:=b eJ aN
abbrev E7:=d eJ qY
abbrev E8:=d gL gL
abbrev E9:=w E7 E8
abbrev Fa:=my 6 14 14
abbrev c1:=d aA aA
abbrev kK:=f aA c1
abbrev Fb:=my 6 30 30
abbrev aP:=a aA aA
abbrev cC:=j aC aP
abbrev Fc:=f cC (d cC cC)
abbrev Fd:=a (j (f g0 E9) (b Fa kK)) (b Fb Fc)
abbrev qZ:=mz 6 6 6
abbrev g1:=d aG aG
abbrev q0:=f aG g1
abbrev kL:=b qZ q0
abbrev q1:=g kL kL
abbrev Fe:=a q1 q1
abbrev q2:=a kL kL
abbrev q3:=a g0 g0
abbrev c2:=d q3 q3
abbrev dR:=r aW aC
abbrev q4:=H 2 dR (S 1 dR dR)
abbrev Ff:=p dJ q4
abbrev q5:=b (mz 5 6 5) (my 5 6 6)
abbrev dS:=a dH aF
abbrev Fg:=f (d dS dS) c2
abbrev g2:=p bL gE
abbrev Fh:=n dO g2
abbrev kM:=d a8 a8
abbrev Fi:=b (my 6 26 26) (f aS (d aS aS))
abbrev Fj:=i (e kJ kJ) (a (G 3 (e Fg Fg) (g (y q3 (a Fh kM)) (e c2 c2))) (e Fi Fi))
abbrev Fk:=u (i (e E5 E5) (i (e Fd Fd) (i (e Fe Fe) (G 3 (e q2 q2) (x q2 (l c2 (a (y dO (n dO Ff)) (b q5 q5)))))))) (i Fj Fj)
abbrev Fl:=p (my 4 403 154) gX
abbrev Fm:=C 15 (i Fl Fl) (C 9 E3 E4)
abbrev Fn:=C 21 (A 9 Fk Fk) Fm
abbrev c3:=mz 4 6 1
abbrev kN:=b c3 c3
abbrev Fo:=E 1 dQ eS
abbrev Fp:=G 1 aN Fo
abbrev q6:=f dQ f1
abbrev q7:=mz 4 7 1
abbrev c4:=b q7 q7
abbrev Fq:=mz 4 13 2
abbrev Fr:=b Fq Fq
abbrev Fs:=a (c eR (d (c kN (f eB bB)) Fr)) gV
abbrev Ft:=E 1 (c Ew (c (a Ez kD) (c kD (a (c kN Fp) (a (g q6 q6) c4))))) (c kE (c eP Fs))
abbrev Fu:=my 2 13 3
abbrev q8:=my 4 6 3
abbrev q9:=mz 4 6 2
abbrev rA:=b q8 q9
abbrev Fv:=a rA kN
abbrev Fw:=f Fv eR
abbrev Fx:=my 2 5 4
abbrev cD:=o dE bG
abbrev rB:=d Fx cD
abbrev Fy:=my 2 4 1
abbrev cE:=w cX (d Fy Fy)
abbrev g3:=k cE eU
abbrev Fz:=g g3 g3
abbrev c5:=w a4 a4
abbrev FA:=g c5 c5
abbrev FB:=a (c Fw (j (L 1 (f Fx rB) (S 1 eT EF)) Fz)) (a Fw (j g3 (k FA Fz)))
abbrev FC:=h (f cB (f cB (f cB (f (d (d qH (my 2 50 25)) (a (a (a oR dN) (d Fu Fu)) Ep)) eP)))) (m FB FB)
abbrev FD:=A 4 (q Ft Ft) (h FC FC)
abbrev FE:=C 21 (A 8 FD FD) Fm
abbrev FF:=C 37 FE FE
abbrev FG:=C 148 (C 78 (C 34 (C 24 (A 7 EN EN) (A 12 EP EP)) (C 21 (B 13 EQ (B 13 EQ (C 7 (i EV EV) (v (c (c (c qV (c gY (c a3 EW))) EX) (c ES EX)) (h EZ EZ))))) (C 12 E4 (u kI kI)))) (C 39 Fn Fn)) (C 74 FF FF)
abbrev paU:=B 596 (C 378 (C 189 (C 98 (C 41 (D 21 DY DY) (E 28 (B 7 (E 6 (ml 2 806 0 169 722 0) (i (e (h (c DZ (c bQ DT)) (c D0 D0)) (a (a DZ D1) (a D1 (a (a D3 D3) eM)))) (E 2 qG (s qG qG)))) (B 7 (my 7 806 429) qK)) (D 14 D8 D8))) (C 49 Ef Ef)) qN) (C 189 qN qN)) (B 298 FG FG)
abbrev FH:=d dJ aG
abbrev dT:=f bL aF
abbrev rC:=d dT dT
abbrev eV:=mz 6 13 3
abbrev rD:=b eV eV
abbrev eW:=b eV rD
abbrev kO:=d eW eW
abbrev FI:=e (d (G 3 (d FH FH) (r q4 rC)) eW) kO
abbrev dU:=mz 5 13 2
abbrev kP:=r aV b9
abbrev rE:=r eW (b (mz 10 13 9) (f (b dU dU) (f dU (f dU (f dU (d dU (b dU (j eH (r kP eH)))))))))
abbrev g4:=mz 6 25 3
abbrev FJ:=b g4 (b g4 g4)
abbrev kQ:=d FJ FJ
abbrev g5:=f g4 (e kQ kQ)
abbrev rF:=mz 6 7 3
abbrev FK:=b rF (b rF rF)
abbrev rG:=a FK FK
abbrev kR:=d rG rG
abbrev FL:=my 6 14 7
abbrev rH:=mz 6 14 3
abbrev rI:=r bC (d bC dN)
abbrev g6:=s aW aW
abbrev g7:=E 2 aW g6
abbrev c6:=H 3 aM g7
abbrev rJ:=b gT gT
abbrev FM:=i rI (g (g c6 rJ) rA)
abbrev FN:=l kR (y rG (n FL (n rH FM)))
abbrev FO:=f g4 kQ
abbrev FP:=e FO FO
abbrev FQ:=a (x (e kR kR) FN) FP
abbrev FR:=C 6 (a (a (j FI rE) g5) (a g5 g5)) (i FQ FQ)
abbrev rK:=G 3 aC c6
abbrev FS:=mz 12 13 6
abbrev FT:=b rD rD
abbrev FU:=d FT FT
abbrev rL:=f eV (e kO kO)
abbrev rM:=a (j FI rL) (a rL rL)
abbrev dV:=my 3 14 7
abbrev FV:=e c1 c1
abbrev FW:=f dV c1
abbrev rN:=i aV c6
abbrev dW:=j aC a7
abbrev FX:=n (my 3 14 11) (a rN dW)
abbrev FY:=i (f aD (e qX qX)) (i (j (f dV FV) (g c1 (f aA (e FW FW)))) (g (e (p aA FX) FV) (f dV (e kK kK))))
abbrev FZ:=n FY FY
abbrev eX:=mz 6 27 3
abbrev F0:=my 2 7 0
abbrev g8:=a a1 (d F0 F0)
abbrev g9:=a Et g8
abbrev F1:=a cD bJ
abbrev aI:=o aH aH
abbrev F2:=a F1 aI
abbrev rO:=b eX eX
abbrev rP:=b rO rO
abbrev kS:=b eX rO
abbrev hA:=d kS kS
abbrev F3:=l (f (b eX (b eX (f g9 (d F2 F2)))) (d rP rP)) (l hA (d (i (b eV (e jB (e jB jB))) (n FL FM)) rP))
abbrev rQ:=T 1 gS (o Bo aH)
abbrev F4:=my 6 27 7
abbrev F5:=f eX (e hA hA)
abbrev F6:=f eV kO
abbrev F7:=l rM (i FP (g FN (g F6 F6)))
abbrev F8:=A 12 (x (n F3 F3) (e (d (b (n (mz 12 27 6) (e (q rQ (m rQ rQ)) (b F4 F4))) (e kS kS)) (d hA hA)) (b F5 F5))) (B 6 F7 F7)
abbrev F9:=A 42 (A 21 (B 9 FR FR) (C 12 (u (a (j (d (b (x (g rI rI) (e (a rK bM) (b (my 4 12 6) (mz 4 12 2)))) (b FS FS)) (d FU FU)) (b rE rE)) (b g5 g5)) (n rM rM)) (B 6 FZ FZ))) (A 21 F8 F8)
abbrev rR:=a (a (a (a fU a8) bE) a3) pQ
abbrev Ga:=c rR rR
abbrev kT:=a a2 a2
abbrev Gb:=a (a (a kT bE) qW) (b (mz 3 52 3) (my 3 52 52))
abbrev Gc:=a bF cY
abbrev kU:=a bQ Gc
abbrev rS:=c bQ (c bF EW)
abbrev Gd:=a (a bF DV) eM
abbrev Ge:=a dS cO
abbrev Gf:=mz 2 101 1
abbrev Gg:=c dP BR
abbrev Gh:=a (a f1 aH) aU
abbrev Gi:=mz 2 51 1
abbrev Gj:=d Gi Gi
abbrev Gk:=c (a (a dP (a Ge Ge)) (d Gf Gf)) (a Gg (a (a Gh Gh) Gj))
abbrev Gl:=s Gk Gk
abbrev Gm:=b (my 4 50 50) (mz 4 50 4)
abbrev rT:=f b6 cX
abbrev rU:=j rT a5
abbrev Gn:=c bO rU
abbrev Go:=c (b (my 4 100 100) (mz 4 100 4)) (c Gm (c f0 (a Gn (e qQ qQ))))
abbrev Gp:=mz 4 25 2
abbrev Gq:=mz 4 101 2
abbrev Gr:=a (c Cq (c (b Gp Gp) (a BV Fr))) (b Gq Gq)
abbrev Gs:=A 4 (W Gl Gl) (h (B 1 Go Go) (s Gr Gr))
abbrev Gt:=C 16 (i (y (my 4 403 209) (d (h (c qB j5) Ga) (a (a (a i8 i8) qC) (a Gb Gb)))) (n (my 4 403 345) (d (h (c kU rS) (c rS rS)) (a (a kU (a bQ eM)) (a Gd Gd))))) (C 8 Gs Gs)
abbrev Gu:=a i9 DH
abbrev Gv:=c bQ (c cY Gu)
abbrev Gw:=a (a bF B6) eM
abbrev rV:=a j8 f4
abbrev Gx:=mz 5 7 5
abbrev c7:=b Gx (my 5 7 7)
abbrev Gy:=a (j b7 c7) (b (mz 5 15 5) (my 5 15 15))
abbrev Gz:=a Gy Gy
abbrev kV:=j cW c7
abbrev c8:=b (mz 5 14 5) (my 5 14 14)
abbrev GA:=a kV c8
abbrev rW:=a (a GA GA) (b (mz 5 51 5) (my 5 51 51))
abbrev rX:=a bK (a aR Gj)
abbrev GB:=a rX (a f4 f4)
abbrev GC:=c (c bK Gg) rV
abbrev GD:=c jF (c f0 (a Gn f2))
abbrev GF:=t (e (l (c (c bK (c dP Bp)) rV) (h (c pP j5) (c fV fV))) (a (a (a Gz Gz) rW) (a rW rW))) (l (q GB GC) (l GB (h (c BS (c Gm BW)) (c GD GD))))
abbrev rY:=d (my 2 6 5) fZ
abbrev aB:=j aC aE
abbrev eY:=d aB aB
abbrev GG:=a (k rY (g g1 g1)) (j (f dJ g1) (f aB eY))
abbrev GH:=a (b GG GG) kQ
abbrev rZ:=mz 3 25 1
abbrev kW:=d rZ (b rZ rZ)
abbrev GI:=a kW kW
abbrev hB:=a (a pY CX) (a (a (T 0 cZ cZ) gJ) (a gJ gJ))
abbrev r0:=b (i (e GI GI) (i (e kW kW) (n (my 6 26 23) (q jC (m jC jC))))) (e hB hB)
abbrev GJ:=u (i (a GH GH) r0) (i r0 r0)
abbrev GK:=A 9 GJ GJ
abbrev GM:=Z 0 0 0 (U (V (U b9))) (V (U b9))
abbrev GN:=g GM GM
abbrev GO:=b dJ dJ
abbrev GP:=r CA (d GO GO)
abbrev GQ:=a (a (a GN GN) (a GP GP)) (a eW eW)
abbrev r1:=b p2 p3
abbrev kX:=mz 3 7 2
abbrev hC:=d kX (b kX kX)
abbrev GR:=o cZ hC
abbrev r2:=mz 3 51 2
abbrev GS:=d r2 (b r2 r2)
abbrev GU:=C 27 GK (E 18 (i (i (i (a GQ GQ) (p (my 3 101 97) (i (a r1 r1) (i r1 (d (c (h a8 (j g6 cT)) oP) (a GR GR)))))) (p (my 3 202 196) (d (c Eg rR) (a hB hB)))) (p (my 3 403 393) (d (h (c qB jH) Ga) (a (a (a jR jR) (a jR GS)) (a hB (a CZ GS)))))) GK)
abbrev kY:=f b6 bA
abbrev GV:=g kY c5
abbrev r3:=m j8 j8
abbrev GW:=l rX (h (a (a (a (a GV bO) f2) f0) jF) r3)
abbrev GX:=b (mz 7 8 7) (my 7 8 8)
abbrev GY:=j i6 GX
abbrev GZ:=k aL eD
abbrev G0:=a (j bB GZ) pA
abbrev G1:=a (a G0 G0) oL
abbrev G2:=e (l GW GW) (a (a (a By (g Bw (g GY GY))) (b (my 14 50 50) (mz 14 50 14))) (e G1 G1))
abbrev G3:=a aX aO
abbrev r4:=mz 3 14 3
abbrev aT:=b r4 (my 3 14 14)
abbrev G4:=a G3 aT
abbrev G5:=a (a G4 G4) pQ
abbrev r5:=e G5 G5
abbrev G6:=a oM r5
abbrev r6:=a fX f4
abbrev r7:=m r6 r6
abbrev G7:=A 13 (A 7 G2 (e (C 7 (a r5 r5) (v (c (h i8 (h a3 BF)) fV) (h r3 r3))) (a oU oU))) (A 7 G2 (C 7 (e G6 G6) (v (q r6 r7) (q r7 r7))))
abbrev G8:=B 26 G7 G7
abbrev G9:=B 52 G8 G8
abbrev Ha:=my 26 403 386
abbrev Hb:=my 2 25 0
abbrev Hc:=my 2 50 0
abbrev Hd:=my 2 101 5
abbrev He:=my 2 202 8
abbrev kZ:=a (a (a (a kB (d Hb Hb)) (d Hc Hc)) (d Hd Hd)) (d He He)
abbrev Hf:=e kZ (e kZ kZ)
abbrev Hg:=e Hf Hf
abbrev eZ:=a oK dI
abbrev k0:=e eZ eZ
abbrev hD:=e eZ k0
abbrev hE:=my 3 9 4
abbrev k1:=d hE (b hE hE)
abbrev Hh:=d k1 k1
abbrev r8:=a (d hD (b hD hD)) (d Hh Hh)
abbrev r9:=d r8 r8
abbrev k2:=g r9 r9
abbrev sA:=my 3 18 9
abbrev Hi:=my 2 18 12
abbrev Hj:=b sA sA
abbrev Hk:=d Hj Hj
abbrev sB:=my 15 18 9
abbrev e0:=k aW aV
abbrev sC:=mz 9 9 4
abbrev Hl:=b sC (b sC sC)
abbrev Hm:=e (n (my 4 18 12) (p Hi (c (a (F 1 cS cS) cT) (a e0 a7)))) (g Hl Hl)
abbrev Hn:=u k2 (B 6 (g (e (d sA (d Hi (a bC (o bC bC)))) (e Hk Hk)) (b sB (b sB sB))) (x Hm Hm))
abbrev hF:=o D9 bA
abbrev sD:=d j6 f5
abbrev sE:=mz 2 10 1
abbrev e1:=my 2 10 5
abbrev k3:=d sE e1
abbrev Ho:=T 2 dE g6
abbrev Hp:=my 2 9 3
abbrev Hq:=a eZ (d Hp Hp)
abbrev Hr:=d Hq Hq
abbrev sF:=d (h (d hF sD) (W k3 (h cD Ho))) (d Hr Hr)
abbrev sG:=my 7 9 4
abbrev Hs:=b sG (b sG sG)
abbrev Ht:=g Hs Hs
abbrev sH:=g (d kK kR) (b Ht Ht)
abbrev Hu:=a (g (y sF sF) sH) (g sH sH)
abbrev Hv:=d (my 3 9 5) (a pL jN)
abbrev sI:=Y 12 0 0 Hv (U k1)
abbrev sJ:=b hD sI
abbrev sK:=i k2 (x r9 (p r8 (d sF (d (my 6 18 9) (a sJ sJ)))))
abbrev sL:=i (a k2 k2) sK
abbrev Hw:=A 9 sL (i Hn sK)
abbrev Hx:=A 24 (A 12 (i (u Hn Hu) sL) Hw) (A 12 Hw (A 9 sL (i Hu sK)))
abbrev Hy:=a gZ qR
abbrev Hz:=f (my 2 12 11) gH
abbrev HA:=a (a Hy Hz) gU
abbrev HB:=d HA HA
abbrev HC:=a eQ eQ
abbrev HD:=r cP c5
abbrev k4:=r HD eU
abbrev k5:=f f5 bD
abbrev sM:=b k5 k5
abbrev HF:=a k4 sM
abbrev HG:=a eR HF
abbrev HH:=a (d HC HC) HG
abbrev HI:=d rT aN
abbrev HJ:=c HB Fs
abbrev HK:=h (c (a HB HH) (c HH (a (c eR (c EE (r HI eU))) HG))) (c HJ HJ)
abbrev HL:=y HK HK
abbrev k6:=f EC (f (mz 2 50 2) aD)
abbrev cF:=g dI cW
abbrev sN:=a cF cF
abbrev sO:=g b7 b7
abbrev sP:=r aK cW
abbrev hG:=k aK cF
abbrev sQ:=k aK (k aK hG)
abbrev HN:=a sP sQ
abbrev k7:=b (mz 5 8 5) (my 5 8 8)
abbrev HO:=a k6 (a (a sN (a sP k7)) (f EG (f (mz 2 26 2) aS)))
abbrev sR:=c rX rV
abbrev HQ:=s sR sR
abbrev HR:=t (e (p GC (h (c qD (c aD (c bF Gu))) (c o0 o0))) (a (a (a k6 k6) (a k6 (a (a sN (a cF c7)) (a (a sO sO) HN)))) (a HO HO))) (l HQ (E 2 sR HQ))
abbrev HS:=C 20 (u HL HL) (B 10 HR HR)
abbrev HT:=B 32 HS HS
abbrev HU:=B 438 (C 157 (A 81 F9 F9) (C 90 (B 45 Gt (B 22 (E 20 (p (my 2 806 673) (c (c (c kU Gv) (a Gv Gw)) (c (a kU (a Gc eM)) (a (c bQ (c cY DS)) Gw)))) (B 10 GF GF)) Gt)) (B 45 GU GU))) (C 230 (B 104 G9 (B 104 (a (b Ha Ha) (e kZ (e Hg Hg))) G9)) (D 128 (B 51 Hx Hx) (B 64 HT HT)))
abbrev HV:=C 757 HU HU
abbrev sS:=C 1514 HV HV
abbrev HW:=F 6056 (C 3028 (B 1344 (C 845 (C 405 (C 210 (B 104 (B 65 (A 13 BO BO) (C 40 (z (t BY BY) Cb) (A 20 Ce Ce))) (C 52 Cl Cl)) (A 105 jP jP)) (B 189 (A 108 Dt Dt) (B 81 (A 54 Dx Dx) (C 42 (C 24 (z (my 10 806 766) Cb) (A 12 Dz Dz)) (C 21 DA DA))))) (C 420 (C 225 (E 160 (A 20 dL dL) (A 80 DB DB)) (E 130 (B 80 (C 8 (v o5 (h j3 j3)) (A 4 DD DD)) (A 40 j2 j2)) (A 65 DE DE))) (A 210 DF DF))) paU) sS) (C 3028 sS sS)
lemma pi6:Aug 60 806 863 24166 0 0 0:=B 12083 HW HW
abbrev HX:=b (mz 3 56 3) (my 3 56 56)
abbrev bV:=b (mz 3 28 3) (my 3 28 28)
abbrev sT:=b (mz 3 29 3) (my 3 29 29)
abbrev e2:=a (a (a o3 o3) sT) (b (mz 3 58 3) (my 3 58 58))
abbrev HY:=a i7 (b (mz 3 17 3) (my 3 17 17))
abbrev HZ:=my 4 453 217
abbrev H0:=mz 2 56 1
abbrev e3:=d H0 H0
abbrev H1:=mz 2 28 1
abbrev cG:=d H1 H1
abbrev H2:=o aY bA
abbrev hH:=T 1 aH H2
abbrev H3:=c aU hH
abbrev sU:=c cG H3
abbrev H4:=c e3 sU
abbrev e4:=Z 2 0 0 (U (V (U b3))) aF
abbrev H5:=a e4 e4
abbrev k8:=a H5 H5
abbrev H6:=mz 2 57 1
abbrev k9:=d H6 H6
abbrev lA:=a H4 (a (a cG k8) k9)
abbrev e5:=o b0 bJ
abbrev H7:=a aU e5
abbrev H8:=a sU k9
abbrev H9:=c lA (c (a e3 (a cG H7)) H8)
abbrev Ia:=q H9 H9
abbrev sV:=v Ia Ia
abbrev hI:=b (mz 5 28 5) (my 5 28 28)
abbrev Ib:=b (mz 5 57 5) (my 5 57 57)
abbrev Ic:=a (a (a (a (j (d (mr 2 5) aK) sP) c7) c8) hI) Ib
abbrev sW:=b (mz 5 56 5) (my 5 56 56)
abbrev sX:=k aK sO
abbrev hJ:=f aK b7
abbrev hK:=r aK hJ
abbrev hL:=k aK hK
abbrev sY:=k aK hL
abbrev Ie:=a (a (a (f bU bO) (k aK sY)) c8) (b (mz 5 29 5) (my 5 29 29))
abbrev If:=m lA lA
abbrev Ig:=c e0 e0
abbrev lB:=j cS a2
abbrev lC:=a lB aO
abbrev Ih:=a (a lC aT) sT
abbrev Ii:=a (a (a (a HN c8) hI) Ib) (b (mz 5 114 5) (my 5 114 114))
abbrev Ij:=C 10 (E 5 (my 2 453 236) (i (c Ic Ic) (h (c sW (c hI (c c8 (c sX (g (r (ml 2 4 1 2 1 0) gM) hJ))))) (c Ie Ie)))) (t (l If (q lA If)) (e (l (c H4 H8) (i e2 (c (h bV (h aT (h aO Ig))) Ih))) Ii))
abbrev a0:=a aA aT
abbrev Ik:=c (a a0 bV) Ih
abbrev lD:=a (f eB aH) aE
abbrev Il:=c aT lD
abbrev sZ:=a dW dW
abbrev e6:=a sZ sZ
abbrev c9:=a k8 k8
abbrev aJ:=a aI aU
abbrev e7:=d bH bH
abbrev dX:=o bG bA
abbrev s0:=T 0 bA bA
abbrev Im:=a c9 (a cG (a aU (a dX s0)))
abbrev hM:=mr 2 8
abbrev Io:=d hM j6
abbrev s1:=c aU (T 1 aH Io)
abbrev lE:=c cG s1
abbrev Ip:=mz 2 16 1
abbrev s2:=d Ip Ip
abbrev lF:=a aJ (a F1 s2)
abbrev Iq:=c (a (c c9 (c aJ (a (a i3 aH) e7))) Im) (c Im (a lE lF))
abbrev s3:=q Iq Iq
abbrev s4:=v s3 s3
abbrev s5:=C 8 s4 s4
abbrev lG:=C 32 (C 16 (C 8 (v (h (a Ik (a HX (a bV (a aA dG)))) (c Ik (a (c bV Il) (a e6 sT)))) s3) s4) s5) (C 16 s5 s5)
abbrev Ir:=my 63 453 421
abbrev Is:=B 63 Ir lG
abbrev It:=B 126 (C 30 (C 16 (C 8 (e (h (a (c HX (c bV (c aT (c aO (a (g (d aW (ml 2 3 0 3 2 0)) aC) aN))))) e2) (h e2 (h (a (a (a b4 b4) dG) (b (mz 3 30 3) (my 3 30 30))) (a (h aT (a CG bD)) HY)))) (b HZ HZ)) sV) (C 8 sV sV)) (C 15 Ij Ij)) (B 63 lG Is)
abbrev s6:=B 63 lG lG
abbrev Iu:=j cS cT
abbrev e8:=a (a Iu aO) aA
abbrev s7:=c aA (a lB bD)
abbrev s8:=c aP s7
abbrev Iv:=a cV cV
abbrev Iw:=a Iv Iv
abbrev Ix:=a Iw Iw
abbrev a9:=b (mz 3 10 3) (my 3 10 10)
abbrev Iy:=a aP (a aA (a a2 a9))
abbrev aQ:=a aE aE
abbrev Iz:=a gH aQ
abbrev e9:=a dW aE
abbrev IA:=e (c (c (a e8 aP) s8) (c Ix s8)) (a (a Ix Iy) (a (a Iz Iz) (a a0 (a aA e9))))
abbrev IB:=n IA IA
abbrev IC:=b (my 4 56 56) (mz 4 56 4)
abbrev lH:=b (my 4 28 28) (mz 4 28 4)
abbrev s9:=a fW bJ
abbrev fA:=b (my 4 7 7) (mz 4 7 4)
abbrev tA:=g a4 a4
abbrev ID:=a (r b6 tA) a5
abbrev IE:=c fA ID
abbrev hN:=f (mz 2 14 2) aA
abbrev lI:=a hN hN
abbrev IF:=a lI lI
abbrev hO:=d lI lI
abbrev hP:=d hN hN
abbrev lJ:=mr 4 4
abbrev IG:=k lJ g3
abbrev lK:=w cE cE
abbrev tB:=a lK lK
abbrev lL:=k cE c2
abbrev IH:=a lL lL
abbrev cH:=d g0 g0
abbrev tC:=n eJ c6
abbrev II:=i cH (k (y eJ tC) cH)
abbrev tD:=f (mz 2 30 2) cC
abbrev tE:=d tD tD
abbrev tF:=a (i c2 II) tE
abbrev IJ:=D 4 (c (h IC (h lH (h fT (m s9 s9)))) (c IC (c lH (c fT IE)))) (i (c (d IF IF) (c hO (c hP (a IG tB)))) (i (a IH IH) tF))
abbrev IK:=C 14 (D 6 IB IB) (D 7 IJ IJ)
abbrev IL:=mz 3 14 2
abbrev IM:=e (b IL IL) aA
abbrev IN:=a IM IM
abbrev IP:=a IN IN
abbrev tG:=my 3 6 4
abbrev IQ:=my 2 4 4
abbrev tH:=k IQ cW
abbrev IR:=mz 3 10 2
abbrev IT:=e (b IR IR) aB
abbrev IU:=a IT IT
abbrev lM:=f E6 cF
abbrev IV:=a lM lM
abbrev lN:=e dH dH
abbrev lO:=b dO lN
abbrev IW:=a (d dO lO) cH
abbrev IX:=i (a (r (d jN (b tG tG)) (d tH tH)) (b IU IU)) (i (b IV IV) (i (b lM lM) (d (p oD (a gE a8)) IW)))
abbrev IY:=mz 2 27 1
abbrev IZ:=a (d IY IY) (a bR e7)
abbrev I0:=d (m aY aY) gB
abbrev I1:=T 2 eU I0
abbrev I2:=h IG I1
abbrev dY:=a aJ aJ
abbrev I3:=a b0 b0
abbrev tI:=a aU (a dX dX)
abbrev hQ:=c aH hF
abbrev I4:=c aU hQ
abbrev I5:=c aJ I4
abbrev hR:=a aJ H7
abbrev I6:=c (a (a tI tI) lF) (a I5 hR)
abbrev I7:=E 2 (a (a dY (a aJ (a I3 e7))) (a (a aJ (a aU bR)) lF)) (s I6 I6)
abbrev I8:=D 4 (u (i (b IP IP) IX) (i IX (y (e IZ IZ) (i hO (i hP I2))))) (B 2 I7 I7)
abbrev I9:=C 13 I8 I8
abbrev tJ:=A 52 (C 26 IK IK) (C 26 I9 I9)
abbrev tK:=j aC a8
abbrev lP:=a eT eT
abbrev dA:=d lP lP
abbrev tL:=f (d tK tK) dA
abbrev tM:=g tL tL
abbrev tN:=g tM tM
abbrev tO:=f eC aT
abbrev Ja:=my 2 14 14
abbrev aZ:=f Ja aA
abbrev lQ:=d aZ aZ
abbrev fB:=a (b tO tO) lQ
abbrev lR:=c fB (c lQ (a kG sM))
abbrev Jb:=m lR lR
abbrev Jc:=A 4 (h (g tN tN) (F 2 tN (F 2 tM (F 2 tL (F 1 kG kG))))) (q Jb Jb)
abbrev Jd:=a fB fB
abbrev Je:=my 2 7 5
abbrev Jf:=mz 4 7 2
abbrev cI:=b Jf Jf
abbrev hS:=f IQ aX
abbrev lS:=a hS hS
abbrev tP:=d lS lS
abbrev Jg:=h (c Jd (c fB (c lQ (a (d (E 1 Je (E 1 Je Ea)) cI) tP)))) (c lR lR)
abbrev Jh:=l Jg Jg
abbrev Ji:=A 12 (u Jc Jc) (C 6 Jh Jh)
abbrev Jj:=C 24 Ji Ji
abbrev lT:=a aY bA
abbrev tQ:=c aU (T 1 aH lT)
abbrev Jk:=c cG tQ
abbrev tR:=c e3 Jk
abbrev tS:=a fU aE
abbrev tT:=a (a D2 aQ) cC
abbrev fC:=a aP aP
abbrev tU:=c aP (c aA lD)
abbrev Jl:=p (c tR tR) (c (a (h aP (c tS tS)) tT) (c fC tU))
abbrev lU:=d dY dY
abbrev Jm:=d aJ aJ
abbrev Jn:=mz 4 14 2
abbrev dB:=b Jn Jn
abbrev Jo:=c lU (c Jm (c dB (c cI (f hM bD))))
abbrev Jp:=B 2 Jl (E 2 (my 2 226 197) (c Jo Jo))
abbrev fD:=f Ja hN
abbrev hT:=a fD fD
abbrev tV:=j dI sQ
abbrev hU:=g cW cW
abbrev tW:=f (my 2 30 30) tD
abbrev Jq:=a (a tV (a hU hU)) tW
abbrev tX:=a (a (a hT hT) (a hT (a fD (a sX sX)))) (a Jq Jq)
abbrev Jr:=C 5 (D 7 Jp Jp) (E 5 tX (D 5 tX (b Jl tX)))
abbrev Js:=C 19 Jr Jr
abbrev Jt:=mz 5 7 2
abbrev Ju:=b Jt Jt
abbrev Jv:=f qT bP
abbrev Jw:=mz 5 9 2
abbrev Jx:=a dX aH
abbrev Jy:=e Jx Jx
abbrev tY:=d aG rY
abbrev Jz:=a tY (k q6 tY)
abbrev JA:=a (a (b (a (f C1 b4) Ju) (k aK sN)) (b (a (g Jv Jv) (b Jw Jw)) (k aK fD))) (d (a Jy Jy) (a Jz Jz))
abbrev JB:=my 2 28 7
abbrev JC:=d JB JB
abbrev JD:=my 2 15 3
abbrev JE:=a lC aA
abbrev lV:=a Iu bN
abbrev JF:=c aO E0
abbrev tZ:=mz 5 5 5
abbrev JG:=X 0 0 0 (V tZ) tZ
abbrev JH:=b cF cF
abbrev JI:=w JH JH
abbrev t0:=f (p (a JC (a g8 (d JD JD))) (h JE (c lV JF))) (a (a (f (my 5 11 7) (k eH (k eH (b tZ (b JG JG))))) (a JI JI)) (b Fb (b (mz 6 30 6) Fc)))
abbrev JJ:=a cV bD
abbrev t1:=a aP (a aA JJ)
abbrev JK:=f (c tR (a lE k9)) (a (a fC t1) (a tT tT))
abbrev JL:=B 2 JK JK
abbrev JM:=C 8 (u (i (s JA JA) t0) (i t0 t0)) (D 4 JL JL)
abbrev JN:=C 19 JM JM
abbrev t2:=B 248 (C 104 tJ tJ) (B 152 (C 48 Jj Jj) (A 76 (C 38 Js Js) (C 38 JN JN)))
abbrev JO:=my 2 226 213
abbrev JP:=mz 2 29 1
abbrev JQ:=d JP JP
abbrev lW:=a c9 (a k8 JQ)
abbrev JR:=E 1 JO (s JO (a (c c9 sU) lW))
abbrev JS:=s JR JR
abbrev JT:=my 8 226 213
abbrev t3:=mz 3 27 2
abbrev JU:=d t3 (b t3 t3)
abbrev JV:=mr 3 8
abbrev lX:=k aM oZ
abbrev JW:=f lX (e gI gI)
abbrev fE:=mz 3 15 2
abbrev t4:=b fE fE
abbrev lY:=d fE t4
abbrev JX:=a b4 aE
abbrev JY:=h cV (c kY kY)
abbrev t5:=a jS hC
abbrev t6:=a hC hC
abbrev t7:=a t5 t6
abbrev t8:=mz 3 29 2
abbrev t9:=d t8 (b t8 t8)
abbrev hV:=Z 6 0 0 (U (V (U b8))) cZ
abbrev JZ:=a hV hV
abbrev lZ:=mz 3 57 2
abbrev uA:=b lZ lZ
abbrev J0:=a (a (a JZ JZ) (a pU lY)) (d lZ uA)
abbrev J1:=mz 6 14 1
abbrev uB:=b J1 J1
abbrev J2:=e aA uB
abbrev uC:=a aX a7
abbrev J3:=my 4 4 0
abbrev J4:=a (b J3 J3) cW
abbrev J5:=g (e uC uC) (e J4 J4)
abbrev cJ:=mz 2 9 1
abbrev dC:=f cJ eZ
abbrev J6:=d jQ dC
abbrev J7:=my 6 9 6
abbrev hW:=my 3 9 6
abbrev hX:=my 3 9 3
abbrev hY:=d hX (b hX hX)
abbrev uD:=d hY hY
abbrev l0:=f hW uD
abbrev J8:=g l0 l0
abbrev uE:=mz 9 13 3
abbrev uF:=mz 6 9 3
abbrev l1:=j uD (r hY (b uF hD))
abbrev J9:=a (b uE (b uE uE)) l1
abbrev Ka:=d dC hY
abbrev Kb:=f dC Ka
abbrev Kc:=a (a (g Ka (f dC uD)) l1) (a (g Kb Kb) l1)
abbrev uG:=mz 3 27 1
abbrev Kd:=my 5 30 6
abbrev Ke:=b (mz 5 30 1) Kd
abbrev uH:=mz 9 27 3
abbrev uI:=mz 9 15 3
abbrev Kf:=a (b uH (b uH uH)) (a l1 (b uI (b uI uI)))
abbrev uJ:=a c6 aN
abbrev Kg:=i bN uJ
abbrev uK:=d oJ eC
abbrev l2:=d uK g8
abbrev Kh:=my 4 5 1
abbrev Ki:=mz 6 8 1
abbrev Kj:=mz 6 16 1
abbrev Kk:=n Kf (b (e (i aP (i aA Kg)) (a (a (f uK l2) uB) (a (j (r cD (b Kh Kh)) (b Ki Ki)) (b Kj Kj)))) Kf)
abbrev Kl:=A 12 (D 7 (q JS JS) (B 7 (b JT JT) (i (i (c (f (a ET e9) (e JU JU)) (a (j (f JV (b (my 4 8 7) k5)) JW) (f e9 (e lY lY)))) (f (h e8 (h JX JY)) (a (e t7 t7) (e t9 t9)))) (f (h (a (a lV aA) a0) (c e8 s7)) (e J0 J0))))) (u (i (n (a (a J2 J2) (a J5 J5)) (a (a (g (y (e J6 J6) (n J7 (n J7 (g g2 (g cT cT))))) (b l0 l0)) (b J8 J8)) (b J9 J9))) (n Kc (b (e (h (a (a (f eB aO) cI) dB) (s s1 s1)) (a (f g9 (b uG (my 3 27 9))) Ke)) Kc))) (i Kk Kk))
abbrev Km:=D 23 Kl Kl
abbrev Kn:=B 92 tJ (C 46 Km Km)
abbrev uL:=C 196 Kn Kn
abbrev hZ:=a dM dM
abbrev l3:=a hZ hZ
abbrev uM:=a cA cA
abbrev Ko:=a hZ uM
abbrev l4:=a (a (a jS hZ) l3) (a Ko Ko)
abbrev uN:=o cA dM
abbrev Kp:=a dR a2
abbrev Kq:=a (a Kp bD) aQ
abbrev Kr:=a pI a2
abbrev Ks:=a (a Kr bD) aQ
abbrev l5:=mz 3 9 1
abbrev l6:=b l5 l5
abbrev uO:=d l5 l6
abbrev Kt:=j (b Bs i5) (g uO (f l6 (f l5 hY)))
abbrev uP:=d l6 l6
abbrev Ku:=e uP uP
abbrev uQ:=g Ku Ku
abbrev Kv:=a uQ uQ
abbrev Kw:=l (a l4 (a (a (a uN hZ) l3) (a l3 l3))) (f (h (c (a (a bM B5) aQ) Kq) (c Ks Ks)) (a (e l4 (e l4 l4)) (a (a Kt uQ) Kv)))
abbrev Kx:=l Kw Kw
abbrev Ky:=f e9 lY
abbrev Kz:=mr 3 5
abbrev l7:=my 3 5 2
abbrev KA:=f lX gI
abbrev uR:=mz 9 9 9
abbrev l8:=b uR (X 0 0 0 (V uR) uR)
abbrev KB:=e (c Ky (a (k Kz (g kP kP)) (k l7 KA))) (a (j (f hX uP) l8) (a l8 l8))
abbrev KC:=m KB KB
abbrev uS:=mz 3 7 1
abbrev uT:=b uS uS
abbrev KD:=d uS uT
abbrev KE:=a KD KD
abbrev KF:=a kP uO
abbrev KG:=a KF KF
abbrev KH:=g KA l8
abbrev KI:=a KH KH
abbrev KJ:=mz 9 15 9
abbrev KK:=k (my 3 14 5) (e Ky (b KJ (b KJ (my 9 15 15))))
abbrev KL:=g KK KK
abbrev uU:=a (f hM bJ) aE
abbrev uV:=a aN aN
abbrev uW:=a uV uV
abbrev KM:=f hX uO
abbrev KN:=e KM KM
abbrev dZ:=mz 3 15 1
abbrev uX:=b dZ dZ
abbrev KO:=d uX uX
abbrev KP:=e KO KO
abbrev uY:=g KP KP
abbrev h0:=my 3 15 5
abbrev d0:=d h0 (b h0 h0)
abbrev KQ:=b dZ h0
abbrev KR:=d KQ KQ
abbrev KS:=e (e (d (c (c uU uU) Kq) (a (a aQ (a oZ bD)) (a uW uW))) (a (a (g KN KN) Kt) Kv)) (a (a uY (g (e (d dZ uX) (f dZ (f dZ d0))) (e KR KR))) (a uY uY))
abbrev uZ:=r b6 rJ
abbrev KT:=a uZ a5
abbrev KU:=b (my 4 8 8) (mz 4 8 4)
abbrev h1:=o Io bJ
abbrev KV:=a s0 s0
abbrev u0:=a h1 KV
abbrev u1:=mz 5 63 5
abbrev u2:=mz 7 63 7
abbrev u3:=e (f (h (c (d e5 e5) (a KT KU)) (m u0 u0)) (b u1 (b u1 (b u1 (my 5 63 63))))) (b u2 (b u2 (b u2 (my 7 63 63))))
abbrev KW:=mz 14 63 13
abbrev KX:=mz 2 63 1
abbrev u4:=my 2 16 8
abbrev KY:=my 2 32 16
abbrev KZ:=e qP qP
abbrev K0:=my 8 16 16
abbrev K1:=a (e KZ KZ) (b K0 K0)
abbrev K2:=e K1 K1
abbrev K3:=e bP bP
abbrev K4:=a K3 (b (my 4 9 9) (mz 4 9 4))
abbrev K5:=e K4 K4
abbrev K6:=g K5 K5
abbrev K7:=o cU cX
abbrev K8:=b (my 4 10 10) (mz 4 10 4)
abbrev K9:=a (k cP (b (my 4 5 5) (mz 4 5 4))) K8
abbrev u5:=e (a (e K7 (j cX bO)) (f f5 k7)) (e K9 K9)
abbrev La:=d c4 c4
abbrev Lb:=a (k gB (Z 4 0 0 (U (V (U gA))) (V CB))) La
abbrev Lc:=e Lb Lb
abbrev Ld:=g Lc Lc
abbrev Le:=m h1 h1
abbrev Lf:=mz 4 16 3
abbrev Lg:=b Lf Lf
abbrev fF:=d Lg Lg
abbrev Lh:=F 2 Ld (e (f Le fF) (e fF fF))
abbrev Li:=A 4 (B 2 (g K2 K2) (F 2 (g K6 K6) (F 1 u5 u5))) (F 2 Lh Lh)
abbrev Lj:=mz 14 16 13
abbrev Lk:=a (b u5 (b Lj Lj)) Ld
abbrev Ll:=c u0 (a (o lT bJ) KV)
abbrev u6:=Z 12 0 0 (U (V (U dK))) gO
abbrev l9:=a u6 u6
abbrev Lm:=mz 4 17 3
abbrev Ln:=b Lm Lm
abbrev u7:=d Ln Ln
abbrev Lo:=mz 4 33 3
abbrev Lp:=b Lo Lo
abbrev u8:=d Lp Lp
abbrev u9:=e l9 l9
abbrev Lq:=v (c Lk Lk) (e (f (q Ll Ll) (a (a l9 u7) u8)) (a (a u9 (e u7 u7)) (e u8 u8)))
abbrev Lr:=u Lq Lq
abbrev Ls:=f FA g3
abbrev Lt:=mz 6 9 5
abbrev Lu:=f cJ dC
abbrev Lv:=f cJ (f cJ Lu)
abbrev h2:=b gA a5
abbrev vA:=w h2 h2
abbrev Lw:=g vA vA
abbrev Lx:=g k4 k4
abbrev vB:=a Lx Lx
abbrev Ly:=a vB vB
abbrev Lz:=a (k lJ cH) tB
abbrev LA:=a lP lP
abbrev fG:=d LA LA
abbrev LB:=k cE cH
abbrev LC:=a LB LB
abbrev mA:=a LC LC
abbrev LD:=a (a Lz fG) mA
abbrev LF:=mz 4 8 3
abbrev vC:=b LF LF
abbrev LG:=m hF hF
abbrev LH:=v (c (a (a (a Ls (b Lt (b Lt Lv))) (a Lw Lw)) Ly) (a (a (a (k (k cU hS) Ls) (g vA k4)) vB) Ly)) (h (m LD LD) (q (a mA mA) (h mA (h fG (h dA (W vC LG))))))
abbrev LI:=C 5 LH LH
abbrev LJ:=B 10 LI LI
abbrev LK:=my 2 10 10
abbrev d1:=f LK aB
abbrev vD:=b hJ hJ
abbrev mB:=a vD (d eN eN)
abbrev LL:=j (a (d HD eT) (Y 4 0 0 (U (V gA)) (U (w jU jU)))) (f d1 (f d1 mB))
abbrev LM:=g LL LL
abbrev LN:=f (g BT c5) cH
abbrev vE:=g cH cH
abbrev fH:=f (mz 2 10 2) aB
abbrev LO:=mz 4 5 3
abbrev h3:=mz 4 5 2
abbrev fI:=b h3 h3
abbrev mC:=j aC aQ
abbrev LP:=d mC mC
abbrev vF:=F 2 (g LM LM) (e (a (F 1 LN LN) (a vE vE)) (j (f fH (f fH (f fH (a (d LO (b LO hJ)) (d fI fI))))) (b (my 10 18 18) (f mC (e LP LP)))))
abbrev LQ:=a (b cQ cQ) La
abbrev LR:=f (a Fp c4) (k gZ q1)
abbrev LS:=F 2 (k aZ (r aZ (f aZ (f aZ (f aZ (f aZ LQ)))))) (F 1 LR LR)
abbrev LU:=F 6 (F 2 vF vF) (F 4 vF (F 2 LS LS))
abbrev LV:=B 10 LU LU
abbrev pdN:=B 80 (B 45 (A 13 (C 6 Kx Kx) (u (x (F 2 KC KC) (e (e (p (my 3 56 20) (e (a (n (my 3 28 26) (a (a rN aO) aT)) (a KE KE)) (a KG KG))) (a KI KI)) (a KL KL))) (l KS KS))) (A 24 (A 12 (l (l u3 u3) (e u3 (b KW (b KW (e (f KX (f KX (a (a bI (d u4 u4)) (d KY KY)))) (b (my 10 63 63) (mz 10 63 10))))))) (C 6 Li Li)) (C 12 Lr Lr))) (A 40 (C 20 LJ LJ) (A 20 LV LV))
abbrev mD:=mz 15 31 10
abbrev LW:=b mD (b mD mD)
abbrev LX:=b mD (b LW LW)
abbrev vG:=my 14 15 5
abbrev LY:=mz 3 6 1
abbrev LZ:=mr 4 6
abbrev vH:=k cX gK
abbrev L0:=L 1 (d (my 3 6 2) (b LY LY)) (b LZ vH)
abbrev d2:=my 5 7 4
abbrev vI:=my 2 7 4
abbrev L1:=o g6 bA
abbrev vJ:=E 2 vI L1
abbrev vK:=my 7 9 1
abbrev vL:=b vG vG
abbrev L2:=my 5 15 3
abbrev L3:=f hH (b L2 L2)
abbrev vM:=b vL vL
abbrev L4:=b vM vM
abbrev vN:=my 7 15 5
abbrev vO:=b vN vN
abbrev L5:=b vO vO
abbrev L6:=d L5 L5
abbrev L7:=g L6 L6
abbrev L8:=b L7 L7
abbrev vP:=a (w (B 2 (B 5 vG (x (c L0 L0) (g (F 2 (L 1 cA (b lJ hS)) (B 2 d2 (E 2 vI (E 2 vI vJ)))) (b vK (b vK vK))))) (B 2 vL (m L3 L3))) L4) L8
abbrev h4:=my 3 7 5
abbrev vQ:=my 5 7 2
abbrev L9:=b vQ vQ
abbrev Ma:=b vQ L9
abbrev Mb:=g Ma Ma
abbrev Mc:=n vN (j (p h4 (y h4 (n h4 rN))) Mb)
abbrev Md:=u L8 (S 6 L4 (B 6 vM (l Mc Mc)))
abbrev Me:=u Md Md
abbrev Mf:=A 24 (A 14 (A 7 (b LX LX) vP) (A 7 vP vP)) (A 12 Me Me)
abbrev h5:=T 0 hC uN
abbrev vR:=T 0 dM dM
abbrev vS:=a vR vR
abbrev Mg:=a uM uM
abbrev vT:=a Mg Mg
abbrev Mh:=a (a h5 vS) vT
abbrev mE:=a vT vT
abbrev Mi:=a mE mE
abbrev vU:=mz 9 9 5
abbrev vV:=d hE (j a4 uT)
abbrev Mj:=f hE vV
abbrev Mk:=e Mj Mj
abbrev vW:=my 5 9 5
abbrev Ml:=e vV (b vW (b vW vW))
abbrev Mm:=g Ml Ml
abbrev vX:=a Mm Mm
abbrev vY:=my 7 8 5
abbrev vZ:=my 3 8 3
abbrev Mn:=b vZ vZ
abbrev Mo:=d Mn Mn
abbrev Mp:=g Mo Mo
abbrev Mq:=f (my 3 32 29) (a (j (b vY (b vY vY)) JW) (a Mp Mp))
abbrev Mr:=a Mq Mq
abbrev d3:=a aQ aQ
abbrev Ms:=a Kr aE
abbrev v0:=c (a (a JJ aQ) d3) (a (a Ms aQ) d3)
abbrev Mt:=a Kp aE
abbrev v1:=a (a uU aQ) d3
abbrev h6:=Z 12 0 0 (U (V (U gK))) pG
abbrev v2:=d vC vC
abbrev Mu:=Z 12 0 0 (U (V (U dK))) (V (U jT))
abbrev Mv:=a Mu Mu
abbrev Mw:=a Mv Mv
abbrev mF:=a Mw Mw
abbrev v3:=a mF mF
abbrev Mx:=a v3 v3
abbrev My:=a (d rU jW) dA
abbrev Mz:=w cE hS
abbrev MA:=a Mz Mz
abbrev MB:=a MA MA
abbrev mG:=a MB MB
abbrev MC:=h mG (h fG (h tB I1))
abbrev MD:=A 4 (a (a (a My fG) mG) (a mG mG)) (h MC MC)
abbrev h7:=C 10 (d (i (s v0 v0) (d (c (h d3 (c Mt Mt)) v1) (a (a d3 d3) (a d3 (a aQ (a b4 a9)))))) (a (a (a (a (o h6 v2) fF) mF) v3) Mx)) (D 5 MD MD)
abbrev mH:=z (e (a (a (d Mh Mh) (d mE mE)) (d Mi Mi)) (a (a (a (a (j (e (b hW dC) k1) (b vU (b vU vU))) (g Mk Mk)) vX) (a vX vX)) (a Mr Mr))) h7
abbrev mI:=D 30 Mf (z mH mH)
abbrev h8:=w aV aV
abbrev ME:=a h8 h8
abbrev MF:=a ME ME
abbrev MG:=d fE e9
abbrev MH:=f MG (d h5 MG)
abbrev h9:=my 3 15 10
abbrev fJ:=d kH EL
abbrev MI:=f (o dM fJ) (j (b tG jN) (f b4 lO))
abbrev MJ:=e (d (a (a h5 (a vR uN)) (a vS vS)) (a (b (my 3 31 27) (a dG uW)) (a MF MF))) (a (a MH MH) (a (f (d h9 t4) (e h5 h5)) (a MI MI)))
abbrev MK:=my 6 15 10
abbrev ML:=b h9 f8
abbrev fK:=mz 3 3 2
abbrev v4:=g (b MK Cu) (e ML (e (a (Z 2 0 0 (V (Z 6 0 0 (U (V (U b8))) (V (U pZ)))) (V (U (Y 3 0 0 (U (V fK)) (U (b fK fK)))))) vV) ML))
abbrev MM:=f bH pD
abbrev MN:=g MM MM
abbrev v5:=mz 15 18 10
abbrev MO:=a v4 (b v5 MN)
abbrev MP:=z (a (a MJ (a (a v4 v4) (b (mz 15 33 10) (a Cv MN)))) (a MJ (a MO MO))) h7
abbrev MQ:=z MP MP
abbrev MR:=mz 15 63 10
abbrev MS:=b MR MR
abbrev MT:=f bU dT
abbrev MU:=F 1 MT MT
abbrev MV:=my 2 6 1
abbrev iA:=a aC qO
abbrev v6:=a (d MV MV) iA
abbrev MW:=e v6 v6
abbrev MX:=b gD gD
abbrev MY:=mz 15 16 10
abbrev MZ:=b MY MY
abbrev v7:=a (g (b (G 3 MU (e (p cJ (a c6 a7)) Lu)) (e MW MW)) (b MX MX)) (b MZ MZ)
abbrev v8:=mz 4 8 1
abbrev v9:=b v8 v8
abbrev M0:=a (k gB vD) (d v9 v9)
abbrev wA:=my 9 15 10
abbrev wB:=b wA wA
abbrev M1:=b wB wB
abbrev M2:=b v5 v5
abbrev M3:=mz 15 17 10
abbrev M4:=b M3 M3
abbrev M5:=mz 15 34 10
abbrev M6:=b M5 M5
abbrev M7:=A 10 (t (b MS MS) (a v7 (j (e (f (my 4 15 5) M0) M1) (b M2 M2)))) (a (t v7 v7) (a (j (e M0 M1) (b M4 M4)) (b M6 M6)))
abbrev mJ:=C 75 mI (E 45 MQ (D 30 mH (z M7 M7)))
abbrev M8:=b (mz 7 10 7) (my 7 10 10)
abbrev wC:=g eE eE
abbrev wD:=a wC wC
abbrev wE:=a wD wD
abbrev M9:=j eE BA
abbrev Na:=a M9 M9
abbrev Nb:=a Na Na
abbrev Nc:=a (a (a (a (j i4 M8) wD) wE) (a wE wE)) (a Nb Nb)
abbrev Nd:=mz 2 18 1
abbrev Nf:=Z 2 0 0 (U (V (U b3))) bG
abbrev Ng:=a Nf Nf
abbrev Nh:=a Ng Ng
abbrev Ni:=mz 2 32 1
abbrev Nj:=d Ni Ni
abbrev wF:=d cJ cJ
abbrev Nk:=a b0 wF
abbrev Nl:=a Nk Nk
abbrev Nm:=c (c (a (a qI (d Nd Nd)) (a Nh Nh)) (a (a (o H2 bJ) s2) Nj)) (a (a (a h1 s2) Nj) (a Nl Nl))
abbrev Nn:=d lX CW
abbrev mK:=a h2 h2
abbrev mL:=a mK mK
abbrev No:=mz 3 4 2
abbrev Np:=d dQ cX
abbrev wG:=mz 3 6 2
abbrev Nq:=d (b wG wG) bM
abbrev wH:=k Np Nq
abbrev Nr:=mz 3 16 2
abbrev Ns:=d Ms (b Nr Nr)
abbrev Nt:=a mL mL
abbrev Nu:=a (a Ns (a wH wH)) Nt
abbrev Nv:=Z 12 0 0 (U (V (U qA))) pG
abbrev Nw:=a fF (a Nv Nv)
abbrev Nx:=f (h (c (c (a (a lO Nn) mL) (a (a (a (d e0 (b No No)) h2) mK) (a wH mK))) (a (a Ns mL) Nt)) (c Nu Nu)) (a (a (a (a (o u6 v2) fF) mF) (a Nw Nw)) Mx)
abbrev wI:=z (E 8 (D 7 (b (my 7 255 142) Nc) (b (v (h v0 (c v1 v1)) (W Nm Nm)) Nc)) (D 4 Nx Nx)) mH
abbrev Ny:=e d0 d0
abbrev mM:=f dZ Ny
abbrev Nz:=e d0 mM
abbrev NA:=g Ny Nz
abbrev wJ:=a NA NA
abbrev wK:=a wJ wJ
abbrev NB:=mr 2 14
abbrev NC:=c a0 (a lC dG)
abbrev ND:=c aJ (c aI s9)
abbrev wL:=c dY ND
abbrev NE:=m wL wL
abbrev NF:=a eD eD
abbrev NG:=a NF NF
abbrev iB:=a aI aI
abbrev wM:=my 7 29 29
abbrev NH:=b (mz 7 29 7) wM
abbrev NI:=a (a NG NG) (a (e a0 (e iB iB)) NH)
abbrev NJ:=a dY (a aJ (a aI (a fZ wF)))
abbrev d4:=d sE sE
abbrev NK:=a aJ (a aI (a bP d4))
abbrev mN:=c NJ (a ND NK)
abbrev wN:=m mN mN
abbrev NL:=A 7 (e (v (c (c (a (a (f NB aU) aA) bV) NC) (c (a e6 e6) (c bV (c aA (f (mr 2 15) e7))))) (h NE NE)) (a NI NI)) (v (q mN wN) (q wN wN))
abbrev NM:=e hO hO
abbrev NN:=S 1 cU cU
abbrev NO:=c hP My
abbrev NP:=i (a (a (Z 10 0 0 (U (V (U cE))) dA) fG) tE) tF
abbrev NQ:=f (mz 2 54 2) (a aS aP)
abbrev NR:=a (i (a (h c2 (a (a I0 eU) dA)) hO) tF) (a (d NQ NQ) (a (a c2 (a cH IW)) tE))
abbrev wO:=A 10 (u (h (h NM (h (e lL lL) (j (f (j NN gK) tP) (e dA dA)))) (h NM (m NO NO))) (l NP NP)) (C 5 NR NR)
abbrev mO:=C 20 wO wO
abbrev NS:=C 40 mO mO
abbrev NT:=c (a wL NJ) mN
abbrev NU:=q NT NT
abbrev mP:=v NU NU
abbrev NV:=C 8 mP mP
abbrev NW:=C 20 (B 8 mP mP) wO
abbrev NX:=C 36 NW NW
abbrev NY:=C 72 NX NX
abbrev NZ:=C 288 (C 152 (C 80 (C 40 (B 14 NL NL) mO) NS) (C 72 NS (C 40 (B 16 NV NV) (E 40 (my 4 453 287) mO)))) (C 144 NY NY)
abbrev N0:=B 588 NZ NZ
abbrev pd0:=B 3537 (B 1548 (C 912 (C 456 (B 252 It (B 126 s6 s6)) t2) (C 456 t2 t2)) (C 784 (C 392 (B 189 It (B 63 s6 (B 63 Ir Is))) uL) (C 392 uL uL))) (B 2352 (F 600 (C 285 (C 150 pdN mJ) (C 150 (C 60 mI (D 30 wI wI)) (C 75 mI (E 45 MQ (D 30 (z (a (a (a (j (e mM mM) (g mM Nz)) wJ) wK) (a wK wK)) h7) (z h7 h7)))))) (C 300 (C 150 (C 75 (D 30 Mf wI) mI) mJ) (C 150 mJ mJ))) (B 1176 N0 N0))
abbrev N1:=my 6 15 6
abbrev wP:=a i3 bJ
abbrev mQ:=j kY a5
abbrev N2:=my 2 15 6
abbrev N3:=d N2 N2
abbrev N4:=a bI N3
abbrev N5:=e bI (e bS bS)
abbrev N6:=my 14 15 6
abbrev wQ:=a N5 (b N6 N6)
abbrev N7:=e (l (a bS (b N1 N1)) (e (c (m wP wP) (a mQ KU)) (d N4 N4))) wQ
abbrev N8:=my 3 30 12
abbrev N9:=my 7 30 12
abbrev Oa:=my 5 30 15
abbrev Ob:=f bH jI
abbrev Oc:=mz 7 28 3
abbrev Od:=b Oc Oc
abbrev Oe:=e cV (k cX eN)
abbrev Of:=a Oe Oe
abbrev Og:=mz 8 9 4
abbrev Oh:=j (g oX oX) (b Og Og)
abbrev Oi:=a Oh Oh
abbrev Oj:=b d2 d2
abbrev Ok:=k E8 E9
abbrev Ol:=k fS fI
abbrev Om:=mz 8 14 3
abbrev On:=b Om Om
abbrev Oo:=a (r HI (b gM gM)) sM
abbrev Op:=i (e (b Od (a Of Of)) (b Oi Oi)) (q (a (j (b (f eB eE) Oj) (d Nn Ok)) (d (d e9 t4) (a (d Ol Ol) Ok))) (h (b On On) (s Oo Oo)))
abbrev Oq:=u (x (n N7 N7) (l (b wQ wQ) (b (e (l (b N8 N8) (c (m hQ hQ) IE)) (b N9 N9)) (e (b Oa Oa) (a Ob Ob))))) (l Op Op)
abbrev wR:=r bH N5
abbrev Os:=j bI wR
abbrev Ot:=mz 4 30 2
abbrev Ou:=mz 8 30 4
abbrev wS:=e (e cC (b Ot Ot)) (b Ou Ou)
abbrev wT:=a wS wS
abbrev Ov:=a (a (a Os wS) wT) (a wT wT)
abbrev iC:=b Kz l7
abbrev Ow:=mz 4 14 1
abbrev iD:=b Ow Ow
abbrev wU:=e aA iD
abbrev Ox:=my 2 14 11
abbrev Oy:=E 1 Ox lV
abbrev Oz:=d dX dX
abbrev OA:=mz 5 14 2
abbrev OB:=b OA OA
abbrev OC:=a (e Oy (a Oz Oz)) (e aA OB)
abbrev OD:=my 2 57 51
abbrev OE:=d OD hR
abbrev wV:=l (f OD (e OE OE)) (e (h (a (a mQ cI) dB) (s tQ tQ)) (d hR hR))
abbrev OF:=B 12 Ov (u (i (q (a (a (Z 4 1 0 (e (H 1 a4 iC) (e b0 b0)) (V eD)) wU) (a wU wU)) (c OC OC)) wV) (i wV wV))
abbrev mR:=A 24 (A 15 Oq Oq) (C 12 OF OF)
abbrev OG:=k cD CC
abbrev OH:=a OG OG
abbrev wW:=a OH OH
abbrev OI:=mz 5 29 1
abbrev OJ:=a (a wW wW) (a wW (b OI OI))
abbrev OK:=a fW aH
abbrev mS:=e aI aI
abbrev OL:=b rH rH
abbrev OM:=a o2 aQ
abbrev ON:=c (e lU lU) (f (c aJ (a OK e7)) (a (a (e aI mS) OL) (e OM OM)))
abbrev OO:=Y 7 0 0 aI (U uK)
abbrev wX:=my 7 15 6
abbrev wY:=b wX (b wX wX)
abbrev OP:=e wY wY
abbrev wZ:=g (g (b (mz 6 14 4) (e aI OO)) (b (my 9 14 7) (e aA OL))) OP
abbrev OQ:=b h4 bN
abbrev OR:=f h4 (d OQ OQ)
abbrev w0:=mz 7 15 2
abbrev w1:=d aT aT
abbrev mT:=my 2 15 9
abbrev OS:=f mT (f mT bR)
abbrev OT:=i wZ (l (a (a OR OR) (b w0 (b w0 w0))) (i (e w1 w1) (n (mz 8 15 6) (e (i fA (a (L 3 cP c6) a5)) OS))))
abbrev w2:=S 3 aV g7
abbrev w3:=L 3 aX w2
abbrev OU:=a (H 3 rJ w3) gW
abbrev w4:=B 12 (q (f (a (c dY I5) (a dY lF)) (a OJ OJ)) (c ON ON)) (u (i (a (l (b (my 7 28 12) Od) (e (d (c (c lB lB) lC) e6) (d e6 e6))) wZ) OT) (i (a (g (e (l (d (my 3 15 9) (a a2 aB)) OU) wY) OP) wZ) OT))
abbrev iE:=a aP cC
abbrev OV:=a L1 bJ
abbrev OW:=mz 2 114 1
abbrev OX:=E 2 (my 2 227 114) (a (h e3 (h cG (h aU OV))) (d OW OW))
abbrev w5:=W OX OX
abbrev w6:=z Ov (C 8 (E 4 (y (my 3 227 114) (a (a (a (a (a g7 aE) aA) aP) iE) (a iE iE))) w5) (v w5 w5))
abbrev OY:=my 4 6 1
abbrev OZ:=mz 6 7 1
abbrev O0:=mz 6 28 1
abbrev O1:=mz 6 57 1
abbrev O2:=mz 6 113 1
abbrev w7:=my 6 226 39
abbrev mU:=my 7 56 8
abbrev O3:=b (mz 7 56 1) mU
abbrev O4:=a (f (my 2 10 9) (b (mz 5 10 1) (my 5 10 2))) (b (mz 6 18 1) (my 6 18 3))
abbrev O5:=my 2 14 0
abbrev mV:=a g8 (d O5 O5)
abbrev O6:=my 2 29 1
abbrev O7:=my 2 58 7
abbrev O8:=my 6 56 10
abbrev O9:=my 2 29 6
abbrev w8:=a mV (d O9 O9)
abbrev Pa:=my 6 114 19
abbrev Pb:=b mU mU
abbrev mW:=mz 7 7 1
abbrev w9:=b mW mW
abbrev Pc:=b mW (b w9 w9)
abbrev Pd:=a Pc Pc
abbrev Pe:=a Pd Pd
abbrev Pf:=my 3 7 6
abbrev xA:=b mW w9
abbrev mX:=a xA xA
abbrev xB:=mz 7 29 1
abbrev Pg:=f (my 3 27 24) (b (mz 6 27 1) (f g9 (d g9 g9)))
abbrev xC:=my 3 30 5
abbrev Ph:=a CF v6
abbrev Pj:=f (d xC (b xC xC)) (b (mz 4 30 1) (d Ph Ph))
abbrev Pk:=a Pg Pj
abbrev Pl:=c (d (b Pb Pb) (a Pe Pe)) (d (a (a (j (f (k jO (d wG bM)) (d Pf (b Pf dW))) xA) mX) (b xB (b xB xB))) (b Pk Pk))
abbrev xD:=mz 7 113 1
abbrev iF:=my 3 15 11
abbrev xE:=mz 7 57 1
abbrev Pm:=b mU O3
abbrev Pn:=my 3 30 26
abbrev Po:=my 7 28 4
abbrev Pp:=a (a Pm (a Pg (f (b Pn Pn) (b Kd Ke)))) (a Pm (a (b (mz 7 28 1) (b Po Po)) Pj))
abbrev mY:=a oY fA
abbrev Pq:=o gP gP
abbrev mZ:=mz 4 14 3
abbrev Pr:=b mZ mZ
abbrev xF:=d Pr Pr
abbrev m0:=a Pq xF
abbrev Ps:=my 4 6 2
abbrev Pt:=b Ps vH
abbrev xG:=a (k LZ (f lN gO)) (k Ps (w Pt Pt))
abbrev xH:=c xG xG
abbrev Pu:=g (g gP gP) (g h6 h6)
abbrev Pv:=e m0 m0
abbrev Pw:=a h6 h6
abbrev Px:=mz 4 15 3
abbrev Py:=b Px Px
abbrev xI:=a m0 (a xF (o (k dK Dn) v2))
abbrev m1:=e (i xH (f (h mY (m hH hH)) (a Pw (d Py Py)))) (e xI xI)
abbrev Pz:=o i3 aH
abbrev PA:=t (e (h (c (f (m Pz Pz) l9) xG) xH) (a (a u9 u9) Pv)) m1
abbrev PB:=A 20 (A 10 (t (e (h (f (c (c mQ mQ) mY) m0) xH) (a (a Pu Pu) Pv)) m1) PA) (A 10 PA (t m1 m1))
abbrev PC:=D 87 (A 15 w4 w6) (D 80 (E 5 (c (E 1 (my 5 226 202) (b (a (a (a (a (a (g fU (b OY OY)) (b OZ OZ)) uB) (b O0 O0)) (b O1 O1)) (b O2 O2)) (b w7 (b w7 w7)))) (B 1 (a (a O3 (f (my 2 56 51) (a O4 O4))) (f (a (a mV (d O6 O6)) (d O7 O7)) (b (mz 5 115 1) (my 5 115 23)))) (E 1 (my 3 227 201) (b (mr 6 227) (a (a (b O8 O8) (f w8 (d w8 w8))) (b Pa Pa)))))) (i (c Pl Pl) (d (i (b xD (b xD xD)) (a (i (a mX mX) (i mX (p iF (p iF (p iF (y iF (n iF Kg))))))) (b xE (b xE xE)))) (b Pp Pp)))) (B 40 PB PB))
abbrev PD:=B 54 mR mR
abbrev PE:=B 108 PD PD
abbrev PF:=E 1 dQ e0
abbrev PG:=L 1 dQ PF
abbrev PH:=a lS lS
abbrev PI:=a HF lQ
abbrev PJ:=D 4 (a (c (e c9 c9) (c lH (c fT (c fA (a (r b6 c5) a5))))) (e lW lW)) (i (c Jd (c fB (a (a (d PG fI) tP) (d PH PH)))) (i (a PI PI) (i fB (n (my 4 29 27) (i c1 OU)))))
abbrev PK:=D 5 PJ PJ
abbrev PL:=C 10 PK PK
abbrev PM:=a fC Iy
abbrev xJ:=a aP (a aA (a aO aE))
abbrev PN:=c (d PM PM) (a (c (d aP aP) (c c1 (a (k eS (d a7 a7)) gW))) (d xJ xJ))
abbrev xK:=c cG (c aU (T 1 aH hF))
abbrev PO:=a tI JQ
abbrev PP:=c (c c9 xK) (a Jk PO)
abbrev PQ:=q PP PP
abbrev PR:=B 8 (m PN PN) (B 8 (my 8 227 214) (v PQ PQ))
abbrev PS:=C 10 PR PR
abbrev PT:=A 40 (C 20 PL PL) (C 20 PS PS)
abbrev PU:=a (a (d gN (b gN cQ)) (d cI cI)) (d dB dB)
abbrev PV:=a PU PU
abbrev PW:=c lH (c fT (c fA KT))
abbrev PX:=mz 4 28 2
abbrev PY:=b PX PX
abbrev PZ:=c PY (c dB (c cI ID))
abbrev xL:=c lW (a lE PO)
abbrev P0:=s xL xL
abbrev P1:=A 4 (h (h PV (B 1 PW PW)) (h PV (s PZ PZ))) (W P0 P0)
abbrev P2:=C 8 P1 P1
abbrev P3:=C 16 P2 P2
abbrev P4:=C 32 P3 P3
abbrev P5:=S 3 (s aY aY) (L 3 gT w2)
abbrev P6:=b fD fD
abbrev P7:=b tW tW
abbrev P8:=f (my 2 58 58) (f (mz 2 58 2) iE)
abbrev P9:=b P8 P8
abbrev Qa:=d P9 P9
abbrev Qb:=b pK pK
abbrev Qc:=j bP Qb
abbrev Qd:=a Qc Qc
abbrev Qe:=a Qd Qd
abbrev Qf:=mz 5 28 2
abbrev Qg:=c (a Qe Qe) (c (b Qf Qf) (c OB (c Ju (f hM k5))))
abbrev Qh:=B 1 Qg Qg
abbrev Qi:=v (a (a (a (H 5 hU (L 5 hU (L 5 hG (L 5 cF (B 5 (my 5 6 5) (H 5 h3 (L 5 h3 P5))))))) (d P6 P6)) (d P7 P7)) Qa) (W Qh Qh)
abbrev Qj:=C 9 Qi Qi
abbrev Qk:=C 18 Qj Qj
abbrev Ql:=Z 2 0 0 (U (V (U b3))) bZ
abbrev Qm:=a (a Ql Ql) e7
abbrev Qn:=y (e Qm Qm) (a (j w2 gW) (d aQ aQ))
abbrev Qo:=b hT hT
abbrev Qp:=f (my 2 114 114) (f (mz 2 114 2) (a fC iE))
abbrev Qq:=b Qp Qp
abbrev Qr:=mz 4 15 2
abbrev Qs:=a (c aJ H3) hR
abbrev Qt:=p (my 2 227 203) (h (c lU (c Jm (a (a oY cI) (b Qr Qr)))) (s Qs Qs))
abbrev Qu:=n Qt Qt
abbrev Qv:=C 12 (a (a (a (y Qn Qn) (d Qo Qo)) Qa) (d Qq Qq)) (D 6 Qu Qu)
abbrev Qw:=C 18 Qv Qv
abbrev m2:=B 272 (C 80 PT PT) (B 144 (C 64 P4 P4) (A 72 (A 36 Qk Qk) (C 36 Qw Qw)))
abbrev Qx:=C 432 m2 m2
abbrev xM:=my 7 453 138
abbrev Qy:=b xM xM
abbrev Qz:=my 2 453 315
abbrev QA:=a a0 a0
abbrev QB:=a QA (a a0 HY)
abbrev QC:=o b0 aH
abbrev QD:=a QC QC
abbrev xN:=c (a (a QD QD) (a iB (a aI bR))) (a (c iB (c aI hH)) (a aJ (a aI e5)))
abbrev QE:=i (e (c (c (a (a lV aT) a0) (c a0 Il)) (c QA NC)) (a QB QB)) (q xN (m xN xN))
abbrev QF:=E 6 Qz QE
abbrev QG:=C 6 Qy QF
abbrev QH:=my 2 28 0
abbrev QI:=my 2 57 3
abbrev QJ:=my 2 113 6
abbrev m3:=a aZ aZ
abbrev QK:=a OO aZ
abbrev xO:=f dQ aN
abbrev QL:=a xO xO
abbrev QM:=my 3 14 0
abbrev xP:=e aA (b QM QM)
abbrev xQ:=a (f mV QK) (a xP xP)
abbrev iG:=mz 6 6 3
abbrev QN:=my 3 30 0
abbrev QO:=my 3 227 13
abbrev QP:=b QO QO
abbrev QQ:=a xF Pw
abbrev QR:=c c9 (c cG I4)
abbrev QS:=s QR QR
abbrev fL:=a (d mZ (b mZ mS)) hP
abbrev QT:=a fL fL
abbrev QU:=a lK (d fH fH)
abbrev QV:=i QT (i fL (i QU II))
abbrev QW:=A 4 (c QT (c fL (a (a (k lJ lK) dA) fG))) (i (c fL (c hP Lz)) (i fL (i QU I2)))
abbrev xR:=C 20 (i (b (p (a (a (a mV (d QH QH)) (d QI QI)) (d QJ QJ)) (h (a (a (a E1 aZ) m3) (a QK m3)) (c (a (a Oy aZ) m3) (c m3 (c aZ (a (a (w cU (k fR aC)) xO) QL)))))) (a (a xQ xQ) (a xQ (a (a (a (X 18 0 0 (V iG) iG) (g eL eL)) xP) (e cC (b QN QN)))))) (d (d (h (c fC s8) (c tU tU)) (a (a fC xJ) (a t1 t1))) (d QP QP))) (A 10 (u (D 4 (a (a QQ QQ) xI) (W QS QS)) (y QV QV)) (D 5 QW QW))
abbrev m4:=my 7 14 7
abbrev m5:=my 3 7 4
abbrev xS:=G 3 aC g7
abbrev QX:=y m5 (G 3 aC xS)
abbrev QY:=b (mz 7 7 3) (g dX L9)
abbrev m6:=b m4 m4
abbrev iH:=b m6 m6
abbrev m7:=d iH iH
abbrev m8:=mz 7 7 4
abbrev QZ:=b m8 (b m8 m8)
abbrev Q0:=d m8 (b QZ QZ)
abbrev Q1:=Z 0 0 0 (U (V (U Q0))) (V (U Q0))
abbrev iI:=g Q1 Q1
abbrev Q2:=my 5 14 5
abbrev m9:=a iI iI
abbrev Q3:=b m4 m6
abbrev Q4:=W Ox (c fW fW)
abbrev Q5:=s uZ uZ
abbrev Q6:=A 4 (y q9 (n q9 (H 2 cU NN))) (F 2 Q5 Q5)
abbrev Q7:=f eC (a bB bB)
abbrev xT:=g g2 bO
abbrev Q8:=m lT lT
abbrev Q9:=F 7 m6 (F 4 xT (q Q8 Q8))
abbrev Ra:=d dV aA
abbrev Rb:=p aG q4
abbrev iJ:=k aW aX
abbrev xU:=s iJ iJ
abbrev Rc:=b dV dV
abbrev Rd:=d Rc Rc
abbrev xV:=mz 14 15 7
abbrev xW:=b xV (b xV xV)
abbrev Re:=a (j (e Ra (e Rd Rd)) xW) (a xW xW)
abbrev xX:=mz 14 115 7
abbrev Rf:=mz 14 113 7
abbrev Rg:=b Rf Rf
abbrev Rh:=mz 14 28 7
abbrev Ri:=b Rh Rh
abbrev Rj:=mz 14 14 7
abbrev Rk:=b Rj Rj
abbrev Rl:=my 4 14 7
abbrev Rm:=b Rl Rl
abbrev Rn:=mz 4 18 2
abbrev Ro:=mz 4 34 2
abbrev Rp:=a (j i6 (e mC (b Rn Rn))) (e (a aX cC) (b Ro Ro))
abbrev Rq:=e Rp Rp
abbrev iK:=B 49 xR (A 7 (A 21 (A 14 (a (j (f (B 7 m4 (a (E 4 QX (W vJ vJ)) QY)) m7) (g m7 m7)) (a iI (r (b (e I3 (b Q2 Q2)) iH) m7))) (A 14 m9 (A 14 iI (B 7 (F 7 Q3 (l (W Q4 Q4) (p dV FX))) (F 7 iH (e Q6 (b Q7 Q7))))))) (A 21 (a m9 m9) (A 21 m9 (A 21 iI (B 14 Q9 (B 7 Q9 (F 7 Q3 (C 7 Ra (A 4 Rb (F 2 xU xU)))))))))) (B 7 (a (a Re Re) (b xX (b xX xX))) (A 7 (b Rg Rg) (a (A 7 (b Ri Ri) (A 7 (b Rk Rk) (F 7 iH (e Q6 (d Rm Rm))))) (b Rq Rq)))))
abbrev xY:=my 5 453 315
abbrev Rr:=b xY (b xY xY)
abbrev xZ:=my 3 453 315
abbrev Rs:=c a0 (c aA JF)
abbrev x0:=a (a t5 t5) t9
abbrev x1:=f (c (a (a (a DG aO) aA) a0) Rs) (a (a t7 (a t6 t6)) x0)
abbrev Rt:=B 26 xR xR
abbrev Ru:=D 52 Rt Rt
abbrev Rv:=C 104 Ru Ru
abbrev x2:=C 208 Rv Rv
abbrev peX:=C 416 (C 225 (C 90 (D 75 (B 6 QG QG) iK) (D 75 (C 15 (d Rr Rr) (B 9 (E 6 Qz QF) (E 9 xZ (E 9 xZ (E 9 xZ (t (h x1 x1) (i x1 (f (c (c JE s7) Rs) (a x0 x0))))))))) iK)) (E 150 iK (D 75 iK iK))) x2
abbrev Rw:=mz 5 113 5
abbrev Rx:=b Rw (b Rw (my 5 113 113))
abbrev Ry:=h e8 (h JX (h bN Ig))
abbrev x3:=mz 3 113 2
abbrev x4:=e (i (W (mz 3 56 2) (c e8 e8)) (y lZ Ry)) (d x3 (b x3 x3))
abbrev Rz:=mz 5 227 5
abbrev RA:=f Ry (d uA uA)
abbrev nA:=A 11 (C 10 (a Rx Rx) (t x4 x4)) (C 11 (b Rz (b Rz (my 5 227 227))) (u x4 (i RA RA)))
abbrev RB:=my 11 453 438
abbrev RC:=b RB RB
abbrev x5:=b nA (b RC RC)
abbrev x6:=f e1 K8
abbrev RD:=g x6 (b (mz 9 10 9) (my 9 10 10))
abbrev RE:=a RD RD
abbrev RF:=b (my 10 113 111) (a (a RE RE) (b (my 10 57 57) (mz 10 57 10)))
abbrev RG:=my 10 226 222
abbrev RH:=mz 2 113 1
abbrev x7:=a (c e3 lE) (d RH RH)
abbrev RI:=m x7 x7
abbrev RJ:=mz 7 56 2
abbrev RK:=mz 7 28 2
abbrev RL:=mz 7 14 2
abbrev RM:=mz 7 7 2
abbrev RN:=mz 7 113 2
abbrev x8:=my 9 55 53
abbrev x9:=my 9 29 29
abbrev RO:=b x9 (b x9 x9)
abbrev RP:=mz 4 56 2
abbrev RQ:=h (b RP RP) (h PY (h dB (s hQ hQ)))
abbrev RR:=b Br i5
abbrev yA:=g RR RR
abbrev yB:=a yA yA
abbrev RS:=f hW gI
abbrev yC:=mz 4 9 1
abbrev RT:=b yC yC
abbrev RU:=a E7 (b yC RT)
abbrev yD:=mz 4 29 1
abbrev iL:=b yD (b yD yD)
abbrev RV:=a jT jT
abbrev yE:=mz 4 15 1
abbrev RW:=b yE yE
abbrev nB:=b yE RW
abbrev RX:=a nB nB
abbrev nC:=b q7 c4
abbrev RY:=a nC nC
abbrev yF:=my 5 227 222
abbrev yG:=D 5 (b yF yF) (B 5 yF (b (l (c (c e3 xK) (a xK k9)) (i e2 (a (i bV (i aT (i aO uJ))) (a (a (a aV bD) dG) (b (mz 3 31 3) (my 3 31 31)))))) Ii))
abbrev yH:=my 3 227 222
abbrev RZ:=b (mz 3 57 3) (my 3 57 57)
abbrev R0:=p yH (p yH (p yH (i (d e2 e2) (a (i (d bV bV) (i w1 (i (d aO aO) (G 3 h8 w3)))) (d RZ RZ)))))
abbrev R1:=C 42 x5 (A 21 (C 16 (B 5 (a RF RF) (B 5 RG (B 5 RG (l RI (q x7 RI))))) (E 15 (a (c (b RJ RJ) (c (b RK RK) (c (b RL RL) (c (b RM RM) (e (f hM sD) (g a5 a5)))))) (b RN RN)) (u (B 9 (a (b x8 (b x8 x8)) (a RO RO)) (C 5 (W RQ RQ) (t (b sW sW) (t (b hI hI) (t (b c8 c8) (t (b c7 c7) (g P5 vD))))))) (B 6 (a (a yB yB) (a yB (a yA (g (b (mz 7 9 6) (f cJ Lv)) (e RS RS))))) (E 6 (a (a (a RU RU) iL) (a iL iL)) (i (a (a (k Fh (d RV RV)) (d nB nB)) (d RX RX)) (a (a (a (r Ff gO) (d nC nC)) (d RY RY)) (d iL iL)))))))) (C 11 (D 5 yG yG) (D 6 yG (n R0 R0))))
abbrev yI:=b xM Qy
abbrev R2:=my 33 453 438
abbrev R3:=b R2 R2
abbrev yJ:=C 63 (C 21 (E 21 yI x5) (E 21 (b yI yI) x5)) (b (C 42 nA (C 21 nA nA)) (b R3 R3))
abbrev R4:=k aL GZ
abbrev yK:=g (f eC c8) (g R4 R4)
abbrev yL:=g yK yK
abbrev R5:=b (my 6 7 7) (mz 6 7 6)
abbrev R6:=g g2 cR
abbrev R7:=i R5 R6
abbrev R8:=e bR bR
abbrev R9:=my 15 113 101
abbrev yM:=b (i (a yL yL) (i yL (x yK (e (p mT R7) (e R8 R8))))) (b R9 R9)
abbrev Sa:=my 7 28 25
abbrev nD:=e a1 eE
abbrev Sb:=a (b Sa (b Sa (a (j nD GX) pA))) (b wM (b wM NH))
abbrev yN:=mz 4 28 1
abbrev Sc:=b yN yN
abbrev yO:=c Sc (c iD (c c4 (Z 1 1 0 Fo (V a5))))
abbrev Sd:=b yN (my 4 28 7)
abbrev Se:=my 2 8 6
abbrev Sf:=my 2 57 18
abbrev Sg:=a (d Sf Sf) (a JC (a g8 N3))
abbrev Sh:=f (my 2 57 54) (a (b uG uG) (d (my 2 30 27) (a bR bR)))
abbrev Si:=a vH v9
abbrev Sj:=d Si Si
abbrev Sk:=a Sj Sj
abbrev yP:=a LQ (d iD iD)
abbrev Sl:=j f1 eN
abbrev Sm:=a (a Sl Sl) RW
abbrev Sn:=my 2 227 214
abbrev So:=E 1 Sn (s Sn xL)
abbrev nE:=h (h (a (a Sk Sk) (a yP (d Sm Sm))) (h (a yP yP) (s yO yO))) (s So So)
abbrev yQ:=v nE nE
abbrev Sp:=C 8 yQ yQ
abbrev Sq:=C 16 Sp Sp
abbrev yR:=a OK aI
abbrev yS:=b c3 eL
abbrev yT:=d c3 yS
abbrev yU:=g jV jV
abbrev Sr:=j (f c3 yT) (k c3 yU)
abbrev d5:=mz 6 7 5
abbrev Ss:=b d5 Bv
abbrev yV:=d d5 (b d5 (b d5 Ss))
abbrev St:=a yV yV
abbrev yW:=e (b r4 r4) aA
abbrev Su:=c aI wP
abbrev nF:=k c3 (w yS yS)
abbrev yX:=a nF nF
abbrev Sv:=i (a (d (q yR (m yR yR)) (a Sr Sr)) (a St (d yW (f tO Pq)))) (b (l NK (h (a (f NB aT) mS) (m Su Su))) (a (a yX yX) (a yX (a Dg yU))))
abbrev nG:=b yW yW
abbrev Sw:=f c3 jV
abbrev Sx:=r eL Sw
abbrev Sy:=a nG (a Sx Sx)
abbrev Sz:=e dN dN
abbrev SA:=g Sz Sz
abbrev SB:=a SA SA
abbrev SC:=o jS hV
abbrev SD:=d SC SC
abbrev SE:=d SD SD
abbrev SF:=i (a SE SE) (i St (i yV (d R6 yU)))
abbrev yY:=d nG nG
abbrev SG:=g (f bU aF) cR
abbrev SH:=b d5 d5
abbrev SI:=b d5 (b SH SH)
abbrev SJ:=h yY (d (B 2 (mz 6 14 5) (c SG SG)) (a SI SI))
abbrev SK:=b jY jY
abbrev SM:=w nF nF
abbrev SN:=g (f (mr 6 8) (w SK SK)) SM
abbrev yZ:=c SN SN
abbrev SO:=h SJ yZ
abbrev SP:=mz 8 15 7
abbrev SQ:=b SP SP
abbrev SR:=i yY (b (l bR R7) (b SQ SQ))
abbrev SS:=i SJ SR
abbrev SU:=t SO SS
abbrev SV:=my 3 6 1
abbrev SW:=b SV SV
abbrev SX:=d SW SW
abbrev SY:=g SX SX
abbrev y0:=A 18 (A 9 SU (t SO (i yZ SR))) (A 9 SU (A 4 SS (h yZ (h yY (G 2 SM (f MU (d SY SY)))))))
abbrev y1:=C 36 y0 y0
abbrev SZ:=C 72 y1 y1
abbrev pfK:=B 282 (C 32 (C 16 (u (i yM yM) (i yM (l (a Sb Sb) (e (s (c (c Sc (c iD (c c4 (g PF a5)))) yO) (c (a (a l2 l2) Sd) (c Sd (c l2 (a (E 1 Se (b JV vZ)) (b v8 (my 4 8 2))))))) (d (d Sg Sg) (a Sh Sh)))))) (C 8 yQ (v nE (E 4 (my 4 453 138) nE)))) Sq) (C 144 (C 72 (C 42 (A 12 (u Sv (d (i (l (a iB aJ) (c (c mY mY) (a (a BU fA) mS))) (e (h (a tS aT) (h sZ JY)) (a a0 (a DN dG)))) (a (a Sy Sy) (a (a nG Di) (a (j Sw (g yT yT)) (b SB SB)))))) (u Sv (i SF SF))) (E 36 QE y0)) y1) SZ)
abbrev S0:=B 144 Sq SZ
abbrev y2:=C 176 S0 S0
lemma pi7:Aug 61 453 511 13803 0 0 0:=F 6915 pd0 (B 3489 (C 1728 (C 864 (C 432 (D 234 (B 114 mR (B 60 mR (A 30 (C 15 w4 w4) (C 15 w6 w6)))) (D 117 PC PC)) (D 216 PE PE)) (B 432 m2 m2)) (B 864 Qx Qx)) (B 1839 (C 832 peX (C 416 x2 x2)) (B 1398 (C 210 (C 105 (C 63 R1 R1) yJ) (C 105 yJ yJ)) (C 704 (C 352 pfK y2) (C 352 y2 y2)))))
abbrev S1:=mz 2 20 1
abbrev fM:=d S1 S1
abbrev y3:=o cS bG
abbrev y4:=T 1 bZ y3
abbrev S2:=T 1 d4 y4
abbrev S3:=c fM S2
abbrev fN:=T 0 d4 (o bP aF)
abbrev y5:=a fM fN
abbrev S4:=a S3 y5
abbrev cK:=o bZ bZ
abbrev y6:=a cK d4
abbrev S5:=a wF dS
abbrev S6:=a (a y6 S5) y5
abbrev S7:=d S6 S6
abbrev S8:=mz 8 20 3
abbrev S9:=c aB (a iJ a8)
abbrev Ta:=my 2 12 2
abbrev Tb:=a iA (d Ta Ta)
abbrev d6:=a aB G3
abbrev y7:=Y 5 0 0 cK (U k3)
abbrev iM:=a y7 d1
abbrev Tc:=my 2 12 0
abbrev nH:=a lX a6
abbrev Td:=a (c (b S8 S8) (e S9 (f Tb d6))) (a (e iM iM) (f (a iA (d Tc Tc)) (e nH nH)))
abbrev y8:=r aL nD
abbrev Te:=j nD (a y8 y8)
abbrev bW:=a aB aB
abbrev nI:=j aC bW
abbrev nJ:=a bW nI
abbrev Tf:=mz 4 42 2
abbrev Tg:=a (a Te Te) (e nJ (b Tf Tf))
abbrev y9:=a (k aM aA) aS
abbrev Th:=j c5 cI
abbrev Ti:=mz 4 21 2
abbrev Tj:=a (a Th Th) (b Ti Ti)
abbrev Tk:=a Tj Tj
abbrev Tl:=l (a Tg Tg) (e (p (my 2 164 160) (a (a (i bW (i aB (i cT rK))) y9) (a y9 y9))) (a Tk Tk))
abbrev Tm:=mz 3 20 1
abbrev zA:=a eA bG
abbrev Tn:=T 1 bZ zA
abbrev To:=mz 3 41 1
abbrev Tp:=m (a (a bW (a aB kT)) (a nH nH)) (E 1 (my 2 82 76) (a (c (b Tm Tm) (E 1 (my 2 21 15) (c cK Tn))) (b To To)))
abbrev iN:=b (mz 3 21 3) (my 3 21 21)
abbrev zB:=a (a (a iJ a7) a9) iN
abbrev Tq:=c zB zB
abbrev bX:=b (mz 3 20 3) (my 3 20 20)
abbrev Tr:=a o1 bM
abbrev Ts:=c bX (c a9 Tr)
abbrev iO:=b (mz 3 41 3) (my 3 41 41)
abbrev zC:=b (mz 3 11 3) (my 3 11 11)
abbrev Tt:=b (mz 3 22 3) (my 3 22 22)
abbrev nK:=a (a uV zC) Tt
abbrev Tu:=a nK nK
abbrev zD:=a Tu Tu
abbrev zE:=l (B 2 (mz 7 164 3) (c Tp Tp)) (e (d (c Tq (a Ts iO)) zD) (d zD zD))
abbrev nL:=B 5 zE zE
abbrev Tv:=A 20 (A 10 (B 6 (q (e (W (my 2 164 149) (c S4 S4)) (a S7 S7)) (c Td Td)) (n Tl Tl)) nL) (A 10 nL nL)
abbrev d7:=C 40 Tv Tv
abbrev Tw:=B 10 zE nL
abbrev Tx:=my 11 15 7
abbrev Ty:=mz 15 23 7
abbrev Tz:=a (g (e OV f9) (b Tx Tx)) (b Ty Ty)
abbrev zF:=j a1 wC
abbrev TA:=a zF zF
abbrev zG:=k aL (k aL y8)
abbrev TB:=mz 4 10 2
abbrev TC:=b TB TB
abbrev bY:=mz 2 11 1
abbrev nM:=d bY bY
abbrev TD:=a (a (o a4 aF) nM) fN
abbrev TE:=my 4 82 10
abbrev zH:=b h9 fE
abbrev TF:=e zH vO
abbrev TG:=my 10 15 5
abbrev zI:=b TG TG
abbrev zJ:=my 2 15 10
abbrev TH:=b MK (mz 6 15 4)
abbrev TI:=h b0 (O 1 aY aY)
abbrev TJ:=a bW bW
abbrev cL:=a TJ nJ
abbrev TK:=mz 4 82 2
abbrev TL:=mz 8 82 4
abbrev iP:=d gC gC
abbrev d8:=my 5 15 8
abbrev TM:=d (b d8 d8) (f (b h9 h9) (d fE f8))
abbrev zK:=my 13 15 7
abbrev TN:=b zK zK
abbrev TO:=mz 4 10 3
abbrev TP:=f e1 d4
abbrev iQ:=o fJ fJ
abbrev TQ:=b x6 x6
abbrev fO:=mz 15 21 7
abbrev zL:=b fO fO
abbrev zM:=a (t (g iP (e TM TM)) (g (E 5 d8 (E 5 d8 (E 5 d8 (D 5 d8 (B 5 d8 (t CL (g (E 5 kH CN) (d b7 b7)))))))) (b zK (b TN TN)))) (a (g (g (b (e aB (b TO TO)) (f TP (f TP iQ))) (d TQ TQ)) iP) (b fO (b zL zL)))
abbrev TR:=g iP iP
abbrev TS:=d fK aV
abbrev zN:=Z 1 0 0 (V (U TS)) (U (V (U TS)))
abbrev zO:=a zN Hv
abbrev zP:=b iG (g Cz tH)
abbrev TT:=f Se (g cE cE)
abbrev TU:=g Bz (g TT TT)
abbrev zQ:=my 5 15 6
abbrev TV:=b zQ (b zQ zQ)
abbrev TW:=my 2 8 1
abbrev TX:=my 3 10 7
abbrev TY:=a gL aG
abbrev TZ:=b TX TY
abbrev zR:=mz 7 21 2
abbrev T0:=a (a TY a9) iN
abbrev T1:=d T0 T0
abbrev T2:=a (i (b (mz 15 20 7) (g TU TU)) (x (e TV TV) (l (b (my 5 15 11) (a c7 hU)) (n (my 6 15 9) (p (a a1 (d TW TW)) (h rU LG)))))) (e (a (a (f TX (d TZ TZ)) Mb) (b zR (b zR zR))) (e T1 T1))
abbrev zS:=my 5 9 3
abbrev zT:=my 3 15 7
abbrev zU:=b zT zT
abbrev T3:=d zT zU
abbrev zV:=d T3 T3
abbrev nN:=b fO zL
abbrev zW:=my 9 15 7
abbrev T4:=a xS aB
abbrev T5:=i (a (g (j (d hV hV) (f dC (b zS (b zS zS)))) (e zV zV)) nN) (a (x (b zW (b zW zW)) (e (f T4 (a (w cA cA) (d dC (b hW hW)))) zV)) nN)
abbrev zX:=b bT f9
abbrev iR:=e zX zX
abbrev T6:=g iR iR
abbrev T7:=my 6 15 8
abbrev T8:=X 3 0 0 fK (V fK)
abbrev zY:=mz 3 5 1
abbrev nO:=b zY zY
abbrev zZ:=d zY nO
abbrev T9:=k T8 zZ
abbrev Ua:=b q8 q8
abbrev z0:=g rC rC
abbrev Ub:=a (g CY lO) z0
abbrev z1:=mz 15 41 7
abbrev Uc:=b z1 (b z1 z1)
abbrev Ud:=A 30 (A 15 Tw Tw) (A 15 (B 5 (t (B 1 (h Tz Tz) (m (a (a TA (a zG (j i4 (r aL (e bB bB))))) (a TA (a zF (b (mz 7 11 7) (my 7 11 11))))) (e (a (c (d y6 y6) (c TC (c fI (f bU a8)))) (d TD TD)) (b TE TE)))) (b (h (i (g TF TF) (x zI (l (f zJ (e e5 e5)) (i (e bN bN) xT)))) (h (g zI (e zH (f zJ TH))) (F 2 zI (e (e TI zH) TH)))) (e (e cL (b TK TK)) (b TL TL)))) (a zM (a (a TR (b (j f6 Os) (g (e zO (e zO zO)) (g (a zP zP) (g sI sI))))) (a TR (g iP (f gC (j (b (b iG iG) zP) sJ))))))) (B 9 (i T2 T2) (i (n T5 T5) (a (i (b T6 T6) (x (b iR iR) (f (n T7 (n T7 (i (d T9 T9) (n (my 6 8 5) (g g2 Ua))))) (b Ub Ub)))) (b Uc Uc)))))
abbrev nP:=C 60 Ud Ud
abbrev Ue:=B 200 d7 (B 120 d7 nP)
abbrev dD:=my 15 30 16
abbrev Uf:=mz 6 15 3
abbrev Ug:=b Uf bS
abbrev Uh:=a g7 gL
abbrev Ui:=E 2 zJ TI
abbrev Uj:=W Ui Ui
abbrev Uk:=z dD (z dD (z dD (z dD (z dD (Z 0 0 15 (g (d d0 d0) (f d0 Ug)) (V (F 8 (B 7 (my 7 15 10) (G 7 nD (G 7 a1 (E 6 eB (l Uh Uh))))) (v Uj Uj))))))))
abbrev iS:=mz 15 15 8
abbrev z2:=b iS iS
abbrev z3:=b z2 z2
abbrev Ul:=g wR wR
abbrev iT:=b iS z3
abbrev Um:=X 5 0 0 eK (V hK)
abbrev z4:=E 1 qT EK
abbrev Un:=F 1 z4 z4
abbrev Uo:=my 5 15 10
abbrev iU:=my 2 12 6
abbrev Up:=j rB (f iU (a cR cR))
abbrev Uq:=d (B 5 Uo (B 5 Uo (t hG (l (c aY aY) uJ)))) (b Up Up)
abbrev Ur:=d (my 2 15 12) (o e4 bJ)
abbrev z5:=my 2 11 7
abbrev z6:=a bZ dH
abbrev Us:=e z6 z6
abbrev Ut:=g (E 2 z5 (G 2 (f bL cR) (e CH bO))) (e Us Us)
abbrev z7:=B 2 Ut Ut
abbrev Uu:=S 15 (S 10 (B 5 (f h0 (b wA wB)) (B 5 (my 10 15 10) (F 4 (f (a iC b7) (g Um Um)) (B 4 (my 8 10 6) (F 2 Un Un))))) (D 5 Uq Uq)) (D 8 (B 4 (l (b (my 5 15 12) (a hG k7)) (p Ur (d T4 Ur))) z7) (B 4 z7 z7))
abbrev z8:=b iT iT
abbrev Uv:=w z8 z8
abbrev z9:=b bS bS
abbrev Uw:=d z9 z9
abbrev Ux:=w z8 (b iT (r z9 (f bS (f Uf Uw))))
abbrev Aa:=w Ux Ux
abbrev nQ:=g (w Uv Uv) Aa
abbrev Ab:=a nQ nQ
abbrev nR:=b iS z2
abbrev Uy:=b iS (b nR nR)
abbrev Uz:=g nR nR
abbrev UA:=z (b dD dD) Uk
abbrev UB:=a (g (D 15 (g Uy Uy) (z Uz UA)) Aa) nQ
abbrev UC:=k aL (e aA dB)
abbrev UD:=mr 3 4
abbrev UE:=c cQ (k aY kN)
abbrev UF:=d zU zU
abbrev UG:=b (m UE UE) (e UF UF)
abbrev UH:=W UG UG
abbrev UI:=D 8 (g (d (B 7 UC (A 7 QY (g (H 6 UD (x tC tC)) (d bB bB)))) gG) (d gG gG)) (F 4 UH UH)
abbrev Ac:=g (S 15 UI UI) Aa
abbrev UJ:=b Ul Uz
abbrev UK:=b fO (b nN nN)
abbrev UM:=d fO (b UK UK)
abbrev UN:=A 135 (a (a (a (F 60 (d (z dD Uk) (b (g z3 z3) (b Ul (g iT iT)))) (S 30 Uu Uu)) nQ) Ab) (a Ab Ab)) (A 105 (A 15 UB UB) (A 45 (A 30 Ac Ac) (A 15 Ac (g (d UA (b UJ UJ)) (w UM UM)))))
abbrev Ad:=D 370 (B 120 nP nP) (B 290 d7 (B 210 d7 UN))
abbrev UO:=b (my 5 15 9) (f mT OS)
abbrev UP:=d kX bB
abbrev UQ:=a T8 uT
abbrev UR:=f cJ k0
abbrev US:=g (e UQ UQ) (g UR UR)
abbrev UT:=a zZ zZ
abbrev Ae:=a UT (d (my 3 11 6) (k aM aB))
abbrev nS:=mz 3 21 2
abbrev Af:=d nS d6
abbrev UU:=a (i (g (g (e iQ iQ) (b (my 9 10 5) (g eZ (e k0 k0)))) iR) (x (e UO UO) (l zX (i (e UP UP) (n (my 6 8 7) xT))))) (a (b (mz 15 20 8) (g US US)) (e (d Ae Af) (f Ae (d Af Af))))
abbrev UV:=i UU UU
abbrev Ag:=c bX (c a9 (a e0 cV))
abbrev UW:=b eK hK
abbrev UX:=a UW UW
abbrev Ah:=mz 5 21 3
abbrev UY:=a (a UX UX) (b Ah (b Ah Ah))
abbrev UZ:=a UY UY
abbrev U0:=b d2 Oj
abbrev Ai:=g U0 U0
abbrev U1:=E 1 z5 y4
abbrev U2:=mz 5 11 5
abbrev Aj:=a iQ (a fJ fJ)
abbrev Ak:=mz 7 21 4
abbrev U3:=a (c (a Ai Ai) (c Ai (f U1 (b U2 (b U2 (my 5 11 11)))))) (a (f (my 3 20 15) (e Aj Aj)) (b Ak (b Ak Ak)))
abbrev Al:=my 5 8 3
abbrev U4:=b Al (b Al Al)
abbrev Am:=g U4 U4
abbrev U5:=a nO dT
abbrev U6:=f (my 3 8 5) (b (my 4 8 5) QL)
abbrev U7:=g U6 U6
abbrev An:=mz 8 21 3
abbrev Ao:=a (a U7 U7) (b An (b An An))
abbrev U8:=a (c (a Am Am) (c Am (e (a (d iJ rB) (g qY qY)) (d U5 U5)))) Ao
abbrev U9:=c U8 U8
abbrev Ap:=my 3 328 294
abbrev Va:=a kT kT
abbrev iV:=a Va iN
abbrev Vb:=a Ag iV
abbrev Vc:=c bX (c a9 (k aW aB))
abbrev Vd:=a iV iV
abbrev Aq:=a aB a9
abbrev nT:=a (a (a Aq iN) iV) Vd
abbrev Ve:=mz 4 40 1
abbrev Ar:=mz 4 21 1
abbrev As:=b Ar Ar
abbrev At:=mz 4 41 1
abbrev Vf:=b At At
abbrev Vg:=mz 4 10 1
abbrev Vh:=b Vg Vg
abbrev Vi:=q (d nT nT) (B 2 (my 4 164 44) (h (a (b Ve Ve) (a (a RT Fv) As)) (h Vf (a (h Vh (c p5 p5)) As))))
abbrev Vj:=v (p (b Ap Ap) (p Ap (d (c (c Vb Vb) (a (a Vc iV) Vd)) (a nT nT)))) (h Vi Vi)
abbrev Vk:=D 330 (B 160 (B 80 (C 14 (A 9 (u UV UV) (v (h (f (c (c Ag Ag) (a (c bX S9) iO)) (a UZ UZ)) (c U3 U3)) (h U9 U9))) (A 7 Vj Vj)) d7) (B 80 d7 d7)) (B 210 nP UN)
abbrev Vl:=C 610 Ad Ad
abbrev nU:=my 11 31 16
abbrev Au:=b nU nU
abbrev Vm:=b nU (b Au Au)
abbrev Vn:=my 5 31 8
abbrev Vo:=C 5 (b Vn Vn) (i (m lD lD) (q h1 Le))
abbrev Vp:=b nU Au
abbrev nV:=my 21 31 15
abbrev Vq:=b nV nV
abbrev Vr:=b nV (b Vq Vq)
abbrev Vs:=g (D 10 (b Vm Vm) (b (B 5 Vo Vo) (b Vp Vp))) (b nV (b Vr Vr))
abbrev Vt:=A 10 Vs Vs
abbrev Vu:=d d2 (b d2 (b d2 hG))
abbrev Vv:=g Vu Vu
abbrev nW:=mz 7 21 3
abbrev Av:=b nW nW
abbrev Aw:=b nW (b Av Av)
abbrev Vw:=a hK hK
abbrev Vx:=a (a Vw Vw) (b (mz 5 21 5) (my 5 21 21))
abbrev Vy:=mz 4 20 1
abbrev Vz:=b Vy Vy
abbrev VA:=mz 4 11 1
abbrev VB:=a (a z4 eN) (b VA VA)
abbrev VC:=q (a (a Vv Vv) Aw) (W (b Vx Vx) (E 2 (my 4 41 12) (h (d Vz Vz) (s VB VB))))
abbrev VD:=mz 16 20 7
abbrev VE:=my 10 16 7
abbrev Ax:=g rT c5
abbrev VF:=c (b VD VD) (F 1 (b VE VE) (m (a hL (b (mz 5 10 5) (my 5 10 10))) (a (g Ax rA) (g lN lN))))
abbrev VG:=my 3 10 5
abbrev VH:=a (a (d VG aB) UT) Ae
abbrev VI:=a iQ (a pT cZ)
abbrev VJ:=a Aj VI
abbrev VK:=C 5 (h VC VC) (n (c VF VF) (e (p (a VH VH) (d (c (h (a oN oN) (h a9 (h a7 (c dR dR)))) Ts) (a VJ VJ))) (a Ao Ao)))
abbrev Ay:=e nK nK
abbrev VL:=b (my 6 41 39) Ay
abbrev cM:=mz 2 41 1
abbrev iW:=d cM cM
abbrev nX:=a S3 iW
abbrev VM:=mz 5 10 2
abbrev VN:=e aB (b VM VM)
abbrev iX:=a VN VN
abbrev VO:=mz 3 11 2
abbrev VP:=mz 5 12 2
abbrev VQ:=a (j K3 Qb) (b VP VP)
abbrev VR:=c (b iX iX) (f (c eY (d U1 (b VO VO))) (b VQ VQ))
abbrev VS:=d bX bX
abbrev VT:=d VS VS
abbrev VU:=d VT VT
abbrev iY:=f bL bO
abbrev VV:=b iY iY
abbrev VW:=w VV VV
abbrev VX:=a VW VW
abbrev Az:=d (mr 2 16) u4
abbrev VY:=d kM kM
abbrev VZ:=w VY VY
abbrev V0:=i (e VU VU) (x (d VX VX) (f (b (E 2 Az (s Az Az)) (a z0 z0)) (a VZ VZ)))
abbrev AA:=my 5 16 7
abbrev nY:=b AA (b AA AA)
abbrev V1:=e nY nY
abbrev V2:=b V1 V1
abbrev AB:=a (f bS Uw) V2
abbrev V3:=e AB AB
abbrev AC:=my 6 16 9
abbrev AD:=a bS (b AC AC)
abbrev V4:=mz 6 8 3
abbrev V5:=mz 6 16 3
abbrev AE:=o K7 sD
abbrev V6:=n AC (E 2 AE (s AE AE))
abbrev AF:=g jK (e jK jK)
abbrev V7:=d (my 3 16 9) (a bM aB)
abbrev V8:=B 39 (A 20 Vt Vt) (B 21 (A 9 VK VK) (A 9 (C 6 (l (y (a VL VL) (b (q nX (m nX nX)) (a Ay Ay))) (B 2 (c (a iX iX) (c iX (c (e cK (e cK y7)) (f (a y3 aF) (f dS Hy))))) (c VR VR))) (i V0 V0)) (i (F 6 V3 (C 6 AB (E 6 (b AD AD) (D 6 AD (n (a (a (g gE Ua) (b V4 V4)) (b V5 V5)) (i Ug V6)))))) (x V3 (x (b AF (b AF AF)) (x V2 (p (d nY nY) (d V6 (d V7 V7)))))))))
abbrev V9:=D 79 V8 V8
abbrev Wa:=C 158 V9 V9
abbrev Wb:=A 316 Wa Wa
abbrev nZ:=a cK cK
abbrev AG:=a cD cD
abbrev AH:=a nZ (o AG nM)
abbrev AI:=a AH AH
abbrev AJ:=a (a (a (c nZ S2) AH) AI) (a AI AI)
abbrev Wc:=q AJ (m AJ AJ)
abbrev cN:=mz 2 21 1
abbrev AK:=a dI oR
abbrev Wd:=a (d e1 e1) AK
abbrev We:=f cN (f cN (f cN (f cN Wd)))
abbrev Wf:=my 6 41 33
abbrev Wg:=my 4 41 15
abbrev Wh:=mz 4 4 2
abbrev Wi:=a (X 8 0 0 Wh (V Wh)) c4
abbrev AL:=f Wg (f Wg (a (a mB mB) (a mB (d Wi Wi))))
abbrev Wj:=a (a (b (a (a (g (g iC a2) hL) (g hL hL)) We) (b Wf Wf)) AL) (a AL AL)
abbrev Wk:=c Wj Wj
abbrev AM:=my 5 7 3
abbrev Wl:=b AM (b AM AM)
abbrev n0:=g Wl Wl
abbrev Wm:=a n0 n0
abbrev Wn:=g a2 a2
abbrev Wo:=a w3 kM
abbrev AN:=mz 7 41 3
abbrev n1:=b AN (b AN AN)
abbrev Wp:=a n1 n1
abbrev AO:=mz 7 11 3
abbrev AP:=b nW Av
abbrev Wq:=a (j (p m5 (p m5 (p m5 QX))) (b AO (b AO AO))) AP
abbrev n2:=a AP AP
abbrev Wr:=a n2 n2
abbrev Ws:=b Gx c7
abbrev AQ:=g Ws Ws
abbrev Wt:=b (mz 5 40 5) (my 5 40 40)
abbrev AR:=r qO cF
abbrev Wu:=a (f iA sQ) (g AR AR)
abbrev Wv:=a (b (a (a (g (k UD Nq) Ss) AQ) (a AQ AQ)) (f (a iM iM) (b Wt Wt))) (d (a Wu Wu) (a Aw Aw))
abbrev Ww:=c Wv Wv
abbrev n3:=E 4 (u (a (a (A 9 (b Wm Wm) (A 9 (b n0 n0) (D 6 (n (my 6 11 9) (G 3 Wn (g gE dT))) (y Wo Wo)))) (b n1 n1)) (b Wp Wp)) (a (a (n Wq Wq) (b n2 n2)) (b Wr Wr))) (h Ww Ww)
abbrev Wx:=C 19 n3 n3
abbrev AS:=mz 2 22 1
abbrev Wy:=my 2 22 11
abbrev AT:=b (my 6 22 22) (mz 6 22 6)
abbrev Wz:=e (d AS Wy) AT
abbrev WA:=e Wz (b (my 12 22 22) (mz 12 22 12))
abbrev WB:=j b7 k7
abbrev WC:=e WB WB
abbrev WD:=a (H 3 aM c6) a7
abbrev iZ:=mz 2 23 1
abbrev AU:=j bC R5
abbrev WE:=a AU (b Fa (mz 6 14 6))
abbrev WF:=e (a (e (E 2 (my 2 11 6) (a Ho aF)) (j dT (b (my 6 8 8) (mz 6 8 6)))) (g AU AU)) (e WE WE)
abbrev WG:=h (e Wz (b (mz 13 22 13) (my 13 22 22))) WF
abbrev AV:=b (my 6 10 10) (mz 6 10 6)
abbrev WH:=j (e k3 AV) (b (my 10 13 13) (mz 10 13 10))
abbrev WI:=e k3 M8
abbrev WJ:=j kF BD
abbrev WK:=b (my 6 11 11) (mz 6 11 6)
abbrev WL:=a WJ WK
abbrev WM:=b (my 6 21 21) (mz 6 21 6)
abbrev WN:=a (a WJ AV) WM
abbrev WO:=e WN WN
abbrev WP:=g (G 2 (e WH WH) (e (h WI (e (E 2 z5 (h bP (c eA eA))) (j kF (e dW dW)))) (e WL WL))) (e WO WO)
abbrev n4:=F 4 (v (i (b WA WA) (b (x (g WC WC) (e (e (a WD a9) bX) (b (my 6 20 20) (mz 6 20 6)))) (e (f iZ (f iZ (f iZ (f iZ (f iZ (a AK (d iU iU))))))) (b (mz 13 23 13) (my 13 23 23))))) (B 2 WG WG)) (B 2 WP WP)
abbrev WQ:=A 11 n4 n4
abbrev WR:=A 22 WQ WQ
abbrev WS:=A 44 WR WR
abbrev WT:=B 11 n4 n4
abbrev WU:=B 22 WT WT
abbrev WV:=A 44 WU WU
abbrev WW:=A 88 WV WV
abbrev WX:=B 352 (B 176 (C 76 (E 38 (D 4 (B 6 (my 6 656 526) (i Wc Wc)) (h Wk Wk)) (A 19 n3 n3)) (A 38 Wx Wx)) (B 88 WS WS)) (A 176 WW WW)
abbrev AW:=a cL cL
abbrev AX:=a bX d6
abbrev WY:=d (my 3 82 41) cL
abbrev WZ:=d (y (my 3 328 165) (a (a (i TJ (i bW (i aB (a xS cV)))) cL) AW)) (a (b (my 3 164 135) (a (a (a (a tK o7) d6) AX) (a AX AX))) (a WY WY))
abbrev W0:=b uF uF
abbrev W1:=my 5 6 3
abbrev W2:=b W1 W1
abbrev W3:=r rY g1
abbrev W4:=d fN fN
abbrev W5:=mz 6 21 3
abbrev W6:=b W5 W5
abbrev W7:=a (c (d (f iA (d o8 o8)) (b W0 W0)) (r (b (r bU W2) (g zN zN)) (b W3 W3))) (d (f Tb W4) (b W6 W6))
abbrev W8:=c W7 W7
abbrev W9:=h W8 W8
abbrev Xa:=A 4 W9 W9
abbrev Xb:=a (a (b (my 4 20 10) iM) (b Ar As)) (b At Vf)
abbrev Xc:=a Vc iO
abbrev Xd:=a cA cZ
abbrev Xe:=o pT fJ
abbrev Xf:=a (a (a Xd Xd) VI) (a (a Xe Xe) (d nS (b nS nS)))
abbrev Xg:=l (a Xb Xb) (d (c Tq Xc) (a Xf Xf))
abbrev Xh:=i Xg Xg
abbrev Xi:=my 4 656 149
abbrev AY:=a nZ (a cK z6)
abbrev Xj:=o (a AG AG) fN
abbrev Xk:=a Xj Xj
abbrev Xl:=a (a (a (c nZ (c cK y4)) AY) (a AY AY)) (a Xk Xk)
abbrev n5:=a Va d6
abbrev AZ:=a (a (c Aq (c aB (a o1 a8))) n5) (a (a Aq d6) n5)
abbrev Xm:=a n5 n5
abbrev Xn:=mz 3 10 1
abbrev Xo:=b Xn Xn
abbrev A0:=mz 3 21 1
abbrev A1:=b A0 A0
abbrev Xp:=a (a uC aB) nI
abbrev Xq:=e Xp Xp
abbrev Xr:=f (a (a (a (B 1 h3 PG) (d nO nO)) (d Xo Xo)) (d A1 A1)) (b Xq Xq)
abbrev Xs:=c Xr Xr
abbrev Xt:=h Xs Xs
abbrev Xu:=A 4 Xt Xt
abbrev Xv:=e aB Vh
abbrev Xw:=g sY sY
abbrev Xx:=e cD cD
abbrev Xy:=mz 4 26 2
abbrev Xz:=a UC (e aS (b Xy Xy))
abbrev XA:=b (c (a Xv Xv) (c Xw (g (g iC Xx) AR))) (b Xz Xz)
abbrev XB:=k gZ vE
abbrev A2:=g XB XB
abbrev XC:=w eS aX
abbrev XD:=a (a (g q5 W2) AV) WM
abbrev XE:=e XD XD
abbrev XF:=y (s XA XA) (b (i (g A2 A2) (x A2 (n (mz 11 12 10) (e (p (my 3 12 6) (a (L 1 (F 2 aC g6) XC) tY)) (a q0 q0))))) (b XE XE))
abbrev XG:=t XF XF
abbrev XH:=A 10 XG XG
abbrev XI:=A 20 XH XH
abbrev XJ:=A 40 XI XI
abbrev XK:=a fM S5
abbrev n6:=a XK XK
abbrev XL:=a n6 n6
abbrev n7:=a (a (a (c fM (T 1 d4 Tn)) iW) n6) XL
abbrev XM:=c (a (a nX n6) XL) n7
abbrev XN:=a y5 iW
abbrev XO:=a (a (a dR bM) aB) nI
abbrev XP:=f LK fH
abbrev XQ:=a (a XP XP) (f fN d6)
abbrev XR:=mz 10 20 5
abbrev XS:=a Xx fI
abbrev XT:=mz 10 41 5
abbrev XU:=a (c (b XR XR) (a (f (a (o oF a4) bZ) (e XS XS)) (e tV tV))) (b XT XT)
abbrev XV:=s n7 n7
abbrev XW:=mz 3 4 1
abbrev XX:=mz 3 11 1
abbrev A3:=mz 3 42 1
abbrev XY:=mz 3 84 1
abbrev XZ:=a (a (a (a pL Np) (b (mz 3 12 1) (my 3 12 4))) (b A0 (my 3 21 7))) (b A3 (my 3 42 14))
abbrev n8:=my 2 20 10
abbrev X0:=f n8 bX
abbrev A4:=f e1 a9
abbrev X1:=a (a d1 d1) (a y7 Hz)
abbrev X2:=a (a (b X0 X0) (a (b A4 A4) (d d1 d1))) (d X1 X1)
abbrev X3:=mz 4 20 2
abbrev X4:=b X3 X3
abbrev A5:=a X4 W4
abbrev X5:=a (a (c X4 (c TC (a (k b6 gM) (g tA tA)))) A5) (a A5 A5)
abbrev X6:=s X5 X5
abbrev X7:=B 10 (v (d (d (a (a (a (a (j eA (b XW XW)) (b XX XX)) A1) (b A3 A3)) (b XY XY)) (a XZ XZ)) (a X2 X2)) (W X6 X6)) (t zM zM)
abbrev X8:=A 15 X7 X7
abbrev A6:=f aB (e eY eY)
abbrev A7:=a A6 A6
abbrev n9:=d cL cL
abbrev X9:=e n9 n9
abbrev Ya:=d bW bW
abbrev Yb:=k eS gW
abbrev oA:=d nJ nJ
abbrev Yc:=b (my 7 41 34) (a (a zG (j a1 zG)) (b (mz 7 21 7) (my 7 21 21)))
abbrev Yd:=a Yc Yc
abbrev Ye:=q (a (t (a A7 A7) (t A7 (t A6 (F 5 (f VG eY) (E 5 aB (G 3 xU Rb)))))) (f cL X9)) (e (h n9 (a (h Ya (c Yb Yb)) oA)) (a Yd Yd))
abbrev Yf:=A 7 Ye Ye
abbrev Yg:=a (k eS (d aX aX)) c1
abbrev Yh:=m Yg Yg
abbrev Yi:=A 4 X9 (a (h Yh Yh) (e oA oA))
abbrev Yj:=C 8 (a (a (a (a (a (a XC (g h8 h8)) eY) Ya) oA) n9) (d AW AW)) (A 4 Yi Yi)
abbrev Yk:=A 9 Yj Yj
abbrev A8:=C 36 (A 14 Yf Yf) (C 18 Yk Yk)
abbrev Yl:=B 64 A8 A8
abbrev A9:=B 192 Yl (B 128 A8 Yl)
abbrev ph0:=C 640 (C 320 (C 154 (D 80 (D 33 (E 16 (i WZ WZ) (A 8 Xa Xa)) (D 21 (u Xh Xh) (B 16 (C 5 (b Xi Xi) (p (c Xl Xl) (c (c AZ AZ) (a AZ (a Xm Xm))))) (A 8 Xu Xu)))) XJ) (D 80 (B 60 (C 10 (E 4 (ml 2 656 0 51 631 0) (W XM XM)) (t (h (e (p (a XN XN) (c (c XO XO) (a (c bW (c aB Tr)) (a (a bN a6) nI)))) (a (f (my 2 82 82) (f (mz 2 82 2) cL)) (a XQ XQ))) (c XU XU)) (l XV (E 2 n7 XV)))) (A 30 X8 X8)) XJ)) A9) (C 320 A9 A9)
abbrev Ym:=mz 2 82 1
abbrev Yn:=d AS AS
abbrev Yo:=a (a e4 d9) Yn
abbrev Yp:=a Yo Yo
abbrev i0:=a (a (a (c fM (c d4 (T 1 bZ (d bU fQ)))) iW) (d Ym Ym)) (a Yp Yp)
abbrev Yq:=m i0 i0
abbrev i1:=q i0 Yq
abbrev Ba:=l Yq i1
abbrev Bb:=l i1 i1
abbrev Yr:=C 6 Ba Bb
abbrev Ys:=C 11 Yr Yr
abbrev Yt:=b (mz 3 82 3) (my 3 82 82)
abbrev Yu:=a (a zB iO) Yt
abbrev Yv:=c (c Yu Yu) (a (a Xc Yt) (b (mz 3 164 3) (my 3 164 164)))
abbrev Yw:=i i1 i1
abbrev Yx:=my 3 656 319
abbrev Yy:=mr 2 22
abbrev oB:=f bY AK
abbrev Bc:=f bY (f bY (f bY (f bY (f bY oB))))
abbrev Yz:=g nM (f bY Bc)
abbrev YA:=h (b (my 22 41 41) (mz 22 41 22)) (F 2 (b (my 20 22 22) (mz 20 22 20)) (e (e (q Yn (s Yy Yy)) AT) (g Yz Yz)))
abbrev Bd:=b (my 4 11 11) (mz 4 11 4)
abbrev YB:=a (e e4 e4) Bd
abbrev YC:=e (c (f n8 fM) (a (a (E 1 (my 2 3 2) eA) dT) (f iU d9))) (a (e YB YB) (b (my 8 23 23) (mz 8 23 8)))
abbrev YD:=c YC YC
abbrev Be:=a (a (a b4 zC) Tt) (b (mz 3 43 3) (my 3 43 43))
abbrev YE:=a (j bC (X 0 0 0 qZ (V qZ))) (b (my 6 12 12) (mz 6 12 6))
abbrev YF:=b (my 6 42 42) (mz 6 42 6)
abbrev YG:=a (a YE YE) YF
abbrev YH:=b (mz 11 12 11) (my 11 12 12)
abbrev YI:=d cN cN
abbrev YJ:=f cN (f cN We)
abbrev YK:=e YI (f cN YJ)
abbrev YL:=e iW (f cM (f cM (f cM (f cM (f cM (f cM (f cM (a (d n8 n8) Wd))))))))
abbrev YM:=j WI (b (my 10 14 14) (mz 10 14 10))
abbrev YN:=F 2 (e YM YM) WF
abbrev YO:=v (a (g (g (g (e (a (L 1 CK iC) Wn) kV) (e kV kV)) (j Bc YH)) (g YK YK)) (e YL YL)) (h YN YN)
abbrev fP:=a (a (g A4 Xw) (b (my 10 11 11) (mz 10 11 10))) (b (my 10 23 23) (mz 10 23 10))
abbrev YP:=e fP fP
abbrev oC:=a YI (a dS d9)
abbrev YQ:=l YP (l fP (l (e oC oC) (p (my 2 45 24) (i AT (i WK (l dS (c (m zA zA) GV)))))))
abbrev Bf:=e nM Bc
abbrev YR:=c (a Bf Bf) (c Bf (g (g Ax (f bC gZ)) (g iY iY)))
abbrev Bg:=a oC oC
abbrev Bh:=b (my 4 22 22) (mz 4 22 4)
abbrev YS:=o y3 aF
abbrev YT:=c (f Wy Bh) (a (a (g EJ (b l7 l7)) iY) (f iU (b (my 4 12 12) (mz 4 12 4))))
abbrev YU:=g YJ (b (my 14 21 21) (mz 14 21 14))
abbrev YV:=mz 2 42 1
abbrev YW:=x (q YP (q fP (m YT YT))) (x (g YU YU) (l (b (mz 11 42 11) (my 11 42 42)) (e (e (a (a WD zC) iN) (f (my 2 42 21) (d YV YV))) YF)))
abbrev YX:=A 21 (C 10 (C 7 (h YA YA) (l (h YD YD) (e (e (a (a (i bX (i a9 (i a7 rK))) iO) Be) (a Be Be)) (a YG YG)))) (t YO YO)) (F 10 (C 5 (i YQ YQ) (l (q (a fP fP) (c YR YR)) (e (l (e Bg Bg) (l Bg (c (h Bh (h Bd (m YS YS))) (c Bh (c Bd (a Ax bO)))))) (a (a (j (e oB (f bY (e oB oB))) YH) (b (mz 11 23 11) (my 11 23 23))) (b (mz 11 45 11) (my 11 45 45)))))) (F 5 YW YW))
abbrev YY:=C 84 (C 42 (A 22 Ys Ys) (C 21 (C 11 (t Ba Ba) (C 6 (l (c i0 i0) Yv) Yw)) (C 9 (u Bb Bb) (l Yw (e Yv (b Yx Yx)))))) (A 42 YX YX)
abbrev YZ:=B 170 YY YY
abbrev Y0:=B 340 YZ YZ
abbrev Y1:=B 5177 (C 2440 (C 1210 (C 610 (D 280 Ue Ue) Ad) (C 605 Vk Vk)) (C 1220 Vl Vl)) (C 2609 (C 1304 (A 632 Wb Wb) (C 652 WX WX)) (B 1360 ph0 (B 680 Y0 Y0)))
lemma pi8:Aug 61 656 714 19994 0 0 0:=F 9997 Y1 Y1

end Window61.Trees

namespace Window61

theorem span_60_806 : CriticalTensor.Spans 60 806 863 24166 := CriticalAugmented.zero_iff_spans.mp Trees.pi6
theorem span_61_453 : CriticalTensor.Spans 61 453 511 13803 := CriticalAugmented.zero_iff_spans.mp Trees.pi7
theorem span_61_656 : CriticalTensor.Spans 61 656 714 19994 := CriticalAugmented.zero_iff_spans.mp Trees.pi8

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (60,806,863,24166),
  (61,453,511,13803),
  (61,656,714,19994)]

theorem count : cases.length = 3 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_60_806,
      span_61_453,
      span_61_656,by simp⟩
  exact all _ mem

end Window61

/- # Three constant-deficit progressions through first side 61

The even progression on row 60 stays at deficit 28 indefinitely.
On row 61 the odd progression changes from deficit 27 to 29 at 1131,
and the even progression changes from 28 to 30 at 3510. At each change
the next rank is an integral multiple of the long side.
-/

namespace Window61Rows

open CriticalTensor
open CriticalTensor.RectTail (rank)

private theorem extend {a u b d : ℕ} (ha : 6≤a) (hu : a≤u)
    (low : u≤b) (parity : u%2=b%2) (hd : 3≤d)
    (start : a*u-2*rank a u (a-3)=d) (target : a*b-2*rank a b (a-3)=d)
    (seed : Spans a u (u+(a-3)) (rank a u (a-3))) :
    Spans a b (b+(a-3)) (rank a b (a-3)) := by
  let t := (b-u)/2
  have eq : u+2*t=b := by dsimp [t]; omega
  have area : a*u+2*(a*t)=a*b := by rw [←eq]; ring
  have price : rank a u (a-3)+a*t=rank a b (a-3) := by omega
  have res := Gap.grow (a:=a) (b:=u) (by omega) hu seed t
  rwa [eq,price] at res

theorem row60_806 {b : ℕ} (low : 806≤b) (par : b%2=0) :
    Spans 60 b (b+(60-3)) (rank 60 b (60-3)) := by
  have level : 60*b-2*rank 60 b (60-3)=28 := by
    apply (DeficitCensus.criterion (by decide : 3≤28) (by decide) (by omega : 60≤b)).mpr
    omega
  exact extend (u:=806) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window61.span_60_806

theorem row61_453 {b : ℕ} (low : 453≤b) (hi : b<1131) (par : b%2=1) :
    Spans 61 b (b+(61-3)) (rank 61 b (61-3)) := by
  have level : 61*b-2*rank 61 b (61-3)=27 := by
    apply (DeficitCensus.criterion (by decide : 3≤27) (by decide) (by omega : 61≤b)).mpr
    omega
  exact extend (u:=453) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window61.span_61_453

theorem row61_656 {b : ℕ} (low : 656≤b) (hi : b<3510) (par : b%2=0) :
    Spans 61 b (b+(61-3)) (rank 61 b (61-3)) := by
  have level : 61*b-2*rank 61 b (61-3)=28 := by
    apply (DeficitCensus.criterion (by decide : 3≤28) (by decide) (by omega : 61≤b)).mpr
    omega
  exact extend (u:=656) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window61.span_61_656

theorem intervals (a b : ℕ)
    (hit : (a=60 ∧ 806≤b ∧ b%2=0) ∨
      (a=61 ∧ ((453≤b ∧ b<1131 ∧ b%2=1) ∨ (656≤b ∧ b<3510 ∧ b%2=0)))) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases hit with ⟨rfl,l,p⟩|⟨rfl,⟨l,h,p⟩|⟨l,h,p⟩⟩
  · exact row60_806 l p
  · exact row61_453 l h p
  exact row61_656 l h p

end Window61Rows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R3.H1 := by
  exact Window61Rows.intervals
