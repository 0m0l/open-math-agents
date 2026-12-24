import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3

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

/- The reduced target at shifted short side four. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Three dimensions and the number of ordinary points are linear
in the deficit. The two nonzero fiber counts are quadratic. -/
def LinearFour (d : ℕ) : Prop :=
  let x := 7*(d/4)+3
  Masked.Aug Masked.firstMask x (2*d+4) (x+2) (2*x-2)
    (d*x+3*(d/2)+2) 0 ((d-2)*x+1)

end CriticalTensor.GapTransfers

/- # A width 2d+2 panel at shifted short side four

The first row uses the prescribed mask. The other rows are arranged in
pairs and triples. Two pairs carry six ordinary samples each. Ordinary
pairs thereafter carry four samples, while a triple absorbs the parity
difference. The construction works for both parities of the height.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace WideFour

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

private theorem sixSeed : Aug 3 4 6 6 2 0 0 := by
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have left : Aug 3 2 3 0 3 3 1 :=
    split_first (r₁:=0) (r₂:=0) (α:=3) line two_two_three
  have rev : Aug 3 2 3 0 1 3 3 :=
    swap_first_second (swap_last_two (swap_first_second left))
  have half : Aug 3 4 3 3 1 0 3 :=
    split_second (β:=0) (r₁:=0) (r₂:=3) rev triple
  exact split_third (γ:=0) (r₁:=3) (r₂:=3) half half

def mass (d : ℕ) := (d+2)*(2*d+2)

def Block (d a r : ℕ) : Prop :=
  Aug a (2*d+4) (2*d+2) r (mass d-r) 0 ((d+2)*a-2*r)

theorem pairFour {d : ℕ} (hd : 6 ≤ d) : Block d 2 4 := by
  have base : Aug 2 4 4 4 0 0 0 := pencil (n:=4) (by decide) le_rfl
  have seed : Aug 2 (2*d+4) 4 4 8 0 (2*d-4) := by
    have t := pad base (p:=2) (q:=1) (by decide) (by decide) 4 (2*d-4)
    simpa only [show 4+4+(2*d-4)=2*d+4 by omega,Nat.one_mul,Nat.zero_add] using t
  have t := columns seed (p:=d+4) (by omega) (2*d-2)
  have eq : 8+(d+4)*(2*d-2)=mass d-4 := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    nlinarith only [congrArg ((d+4)*·) (show 2*d-2+2=2*d by omega)]
  rw [eq,show 4+(2*d-2)=2*d+2 by omega,show 2*d-4=(d+2)*2-2*4 by omega] at t
  exact t

theorem pairSix {d : ℕ} (hd : 6 ≤ d) : Block d 2 6 := by
  have base : Aug 2 6 6 6 0 0 0 := pencil (n:=6) (by decide) le_rfl
  have seed : Aug 2 (2*d+4) 6 6 18 0 (2*d-8) := by
    have t := pad base (p:=3) (q:=1) (by decide) (by decide) 6 (2*d-8)
    simpa only [show 6+6+(2*d-8)=2*d+4 by omega,Nat.one_mul,Nat.zero_add] using t
  have t := columns seed (p:=d+5) (by omega) (2*d-4)
  have eq : 18+(d+5)*(2*d-4)=mass d-6 := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    nlinarith only [congrArg ((d+5)*·) (show 2*d-4+4=2*d by omega)]
  rw [eq,show 6+(2*d-4)=2*d+2 by omega,show 2*d-8=(d+2)*2-2*6 by omega] at t
  exact t

theorem tripleThree {d : ℕ} (hd : 6 ≤ d) (de : d%2=0) : Block d 3 3 := by
  have seed : Aug 3 (2*d+4) 3 3 (d+4) 0 (3*d) := by
    have t := pad threeSeed (p:=2) (q:=2) (by decide) (by decide) ((d+4)/2) ((3*d-2)/2)
    rw [show 3+(d+4)/2+(3*d-2)/2=2*d+4 by omega,show 0+2*((d+4)/2)=d+4 by omega,
      show 2+2*((3*d-2)/2)=3*d by omega] at t
    exact t
  have t := columns seed (p:=d+3) (by omega) (2*d-1)
  have eq : d+4+(d+3)*(2*d-1)=mass d-3 := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    nlinarith only [congrArg ((d+3)*·) (show 2*d-1+1=2*d by omega)]
  rw [eq,show 3+(2*d-1)=2*d+2 by omega,show 3*d=(d+2)*3-2*3 by omega] at t
  exact t

theorem tripleSix {d : ℕ} (hd : 6 ≤ d) (de : d%2=0) : Block d 3 6 := by
  have seed : Aug 3 (2*d+4) 6 6 (2*d+14) 0 (3*d-6) := by
    have t := pad sixSeed (p:=4) (q:=2) (by decide) (by decide) ((d+6)/2) ((3*d-6)/2)
    rw [show 4+(d+6)/2+(3*d-6)/2=2*d+4 by omega,show 2+4*((d+6)/2)=2*d+14 by omega,
      show 0+2*((3*d-6)/2)=3*d-6 by omega] at t
    exact t
  have t := columns seed (p:=d+4) (by omega) (2*d-4)
  have eq : 2*d+14+(d+4)*(2*d-4)=mass d-6 := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    nlinarith only [congrArg ((d+4)*·) (show 2*d-4+4=2*d by omega)]
  rw [eq,show 6+(2*d-4)=2*d+2 by omega,show 3*d-6=(d+2)*3-2*6 by omega] at t
  exact t

def Frame (d u h r : ℕ) : Prop :=
  2*r+2 ≤ (d+2)*h ∧
  Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
    h (2*d+4) (2*d+2) r (mass d-r) 0 ((d+2)*h-(2*r+2))

private theorem firstRow (d u : ℕ) : Frame d u 1 0 := by
  refine ⟨by omega,?_⟩
  apply Masked.matrix_leaf
  let T := {p : Fin (2*d+4-0-((d+2)*1-(2*0+2))) × Fin (2*d+2-0-0) //
    Masked.firstMask 0 p.1.val (u+p.2.val) = false}
  have left (p : T) : 2 ≤ p.val.1.val := by
    have hp := p.property
    by_contra! h
    simp [Masked.firstMask,h] at hp
  let f : T → Fin (d+2) × Fin (2*d+2) :=
    fun p => (⟨p.val.1.val-2,by have := left p; omega⟩,p.val.2)
  have inj : Function.Injective f := by
    intro p q he
    have same : p.val.1.val-2=q.val.1.val-2 := congrArg (fun z => z.1.val) he
    have hp := left p
    have hq := left q
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (congrArg (fun z : Fin (d+2) × Fin (2*d+2) => z.2) he))
  change Fintype.card T ≤ mass d - 0
  simpa only [Fintype.card_prod,Fintype.card_fin,mass,Nat.sub_zero] using
    Fintype.card_le_of_injective f inj

private theorem join {d u h r a s : ℕ} (start : Frame d u h r) (next : Block d a s)
    (room : 2*s ≤ (d+2)*a) (cost : r+s ≤ mass d) : Frame d u (h+a) (r+s) := by
  obtain ⟨budget,first⟩ := start
  unfold Block at next
  rw [show mass d-r=mass d-(r+s)+s by omega] at first
  rw [show mass d-s=mass d-(r+s)+r by omega] at next
  have res := Masked.split_first (α:=mass d-(r+s)) (r₁:=r) (r₂:=s) first (Masked.ordinary next)
  unfold Frame
  rw [Nat.mul_add (d+2) h a,show (d+2)*h+(d+2)*a-(2*(r+s)+2)=
    ((d+2)*h-(2*r+2))+((d+2)*a-2*s) by omega]
  exact ⟨by omega,res⟩

private theorem build {d : ℕ} (hd : 6 ≤ d) (de : d%2=0) (u : ℕ) {h : ℕ}
    (hp : 8 ≤ h) (skip : h ≠ 9) (hm : 2*h-1 ≤ mass d) :
    Frame d u h (2*h-1) := by
  have t : Frame d u 4 3 := join (firstRow d u) (tripleThree hd de) (by omega) (by omega)
  have s : Frame d u 6 9 := join t (pairSix hd) (by omega) (by omega)
  have first : Frame d u 8 15 := join s (pairSix hd) (by omega) (by omega)
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases e : h=8
    · subst h
      exact first
    by_cases e : h=11
    · subst h
      exact join first (tripleSix hd de) (by omega) hm
    have prev := ih (h-2) (by omega) (by omega) (by omega) (by omega)
    have added := join prev (pairFour hd) (by omega) (by omega)
    rwa [show h-2+2=h by omega,show 2*(h-2)-1+4=2*h-1 by omega] at added

end WideFour

/-- Panel independent of the parity of its first dimension. -/
theorem wide_four {d : ℕ} (hd : 6 ≤ d) (de : d%2=0) (u : ℕ) {h m : ℕ}
    (hp : 11 ≤ h) (count : m+(2*h-1)=(d+2)*(2*d+2)) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+4) (2*d+2) (2*h-1) m 0 (h*(d-2)) := by
  have res := (WideFour.build hd de u (h:=h) (by omega) (by omega)
    (by unfold WideFour.mass;omega)).2
  have eq : (d+2)*h-(2*(2*h-1)+2)=h*(d-2) := by
    rw [Nat.mul_sub h d 2,Nat.add_mul,Nat.mul_comm d h]
    omega
  rwa [show WideFour.mass d-(2*h-1)=m by unfold WideFour.mass;omega,eq] at res

private theorem endFour {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+4) 1 0 (d+4) 0 (h*d-1) := by
  apply Masked.swap_last_two (s:=fun i j k => Masked.firstMask i k (u+j))
  apply Masked.swap_first_second (s:=fun i j k => Masked.firstMask j k (u+i))
  apply Masked.matrix_leaf
  let p : Fin (h-0-0) × Fin (2*d+4-0-(d+4)) := (⟨0,by omega⟩,⟨0,by omega⟩)
  have hlt := Fintype.card_subtype_lt
    (p:=fun z : Fin (h-0-0) × Fin (2*d+4-0-(d+4)) =>
      Masked.firstMask z.1.val z.2.val (u+0) = false) (x:=p) (by simp [p,Masked.firstMask])
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    show 2*d+4-0-(d+4)=d by omega,Nat.sub_zero,Nat.sub_zero] at hlt
  rw [show 2*d+4-0-(d+4)=d by omega]
  exact Nat.le_sub_one_of_lt hlt

/-- Reattach the panel and the single slice, using the ordinary points
of each part as third-axis fibers in the other part. -/
theorem reattach_four {d h w m t : ℕ} (hd : 6 ≤ d) (de : d%2=0) (hp : 11 ≤ h)
    (count : m+(2*h-1)=(d+2)*(2*d+2))
    (core : Masked.Aug Masked.firstMask h (2*d+4) w (h*(d-2)) t 0 (2*h-1)) :
    Masked.Aug Masked.firstMask h (2*d+4) (w+(2*d+2)+1) (d*h-1) (t+m+(d+4)) 0 0 := by
  have cost : h*(d-2)+(2*h-1)=d*h-1 := by
    rw [Nat.mul_sub h d 2,Nat.mul_comm h d,Nat.mul_comm h 2]
    have := Nat.mul_le_mul_right h (by omega : 2 ≤ d)
    omega
  have part := Masked.split_third (γ:=0) (r₁:=h*(d-2)) (r₂:=2*h-1)
    (s:=Masked.firstMask) (a:=h) (b:=2*d+4) (c₁:=w) (c₂:=2*d+2)
    (α₁:=t) (α₂:=m) (β₁:=0) (β₂:=0)
    (by rwa [Nat.zero_add]) (by rw [Nat.zero_add];exact wide_four hd de w hp count)
  rw [cost] at part
  exact Masked.split_third (γ:=0) (r₁:=d*h-1) (r₂:=0) (α₂:=d+4) (β₂:=0) (c₂:=1) part
    (by rw [Nat.zero_add,Nat.mul_comm d h];exact endFour (by omega) (by omega) _)

def FourReduced (d y : ℕ) : Prop :=
  let h := 4*d+y-1
  Masked.Aug Masked.firstMask h (2*d+4) (y-3) (h*(d-2)) (d/2-10) 0 (2*h-1)

theorem four_reduced_implies_left {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : FourReduced d y) :
    let h := 4*d+y-1
    Masked.Aug Masked.firstMask h (2*d+4) (2*d+y) (4*y-3+d*(4+y)) (2*d) 0 0 := by
  intro h
  rw [Nat.mul_assoc 4 d d] at area
  have big : 22*d ≤ d*d := Nat.mul_le_mul_right d hd
  have positive : 3 ≤ y := by omega
  have size : h+1=4*d+y := by dsimp [h];omega
  have count : (d/2+6)+(2*h-1)=(d+2)*(2*d+2) := by
    rw [show (d+2)*(2*d+2)=2*(d*d)+6*d+4 by ring]
    omega
  have charge : d*h-1=4*y-3+d*(4+y) := by
    have aux : d*h=4*y-3+d*(4+y)+1 := by
      nlinarith only [area,congrArg (d*·) size,Nat.sub_add_cancel (by omega : 3≤4*y)]
    omega
  have res := reattach_four (d:=d) (w:=y-3) (t:=d/2-10) (by omega)
    (by omega) (by omega) count core
  rw [charge,show y-3+(2*d+2)+1=2*d+y by omega,show d/2-10+(d/2+6)+(d+4)=2*d by omega] at res
  exact res

end CriticalTensor.GapTransfers

/- # Recovering tangent span from the width-four shifted configuration -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem of_four_reduced {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : FourReduced d y) :
    let a := 2*d+4
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have big : 22*d ≤ 4*d*d := Nat.mul_le_mul_right d (by omega)
  apply of_left (by omega) (by decide : 2 ≤ 4) (by omega : 2 ≤ y) area
  unfold Left
  dsimp only
  rw [show 2*d+y+(2*d+4-3)-2=4*d+y-1 by omega]
  exact four_reduced_implies_left hd parity area core

theorem of_four22
    (core : Masked.Aug Masked.firstMask 544 48 454 10880 1 0 1087) :
    Spans 48 501 546 12013 :=
  of_four_reduced (d:=22) (y:=457) (by decide) (by decide) (by decide) core

theorem of_four26
    (core : Masked.Aug Masked.firstMask 747 56 641 17928 3 0 1493) :
    Spans 56 696 749 19475 :=
  of_four_reduced (d:=26) (y:=644) (by decide) (by decide) (by decide) core

end CriticalTensor.GapTransfers

/- # Linear-size reduction at shifted short side four

Assume d ≥ 22, d ≡ 2 mod 4 and 4y+5d = 4d²+2. Begin with
the masked remainder from the wide-panel step. Remove d/2 identical
panels of first width 2d+2. To arrange the required point counts,
use a masked width-two strip, four- and six-point strips, and a
five- or nine-point strip according to the parity of y−3.

The first dimension is now X=(7d−2)/4. The wide-panel construction
applies again at that height. Removing d/2−2 more panels leaves a
single core of size X by 2d+4 by X+2, with 2X−2 ordinary points.
The split rules are the ordinary and masked three-factor augmented
tangent inductions. Every finite leaf below is checked directly. -/

namespace CriticalTensor.GapTransfers.FourWidth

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

private theorem piece1 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private theorem piece2 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private theorem piece3 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U piece2) (U piece1)
private theorem piece4 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U piece1)) piece3
private theorem piece5 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V piece4) (V piece4)
private theorem piece6 : Aug 2 4 6 4 0 2 0 := Z 0 2 2 (V piece5) (V piece5)
private theorem piece7 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private theorem piece8 : Aug 2 2 2 0 0 2 2 := X 0 0 0 piece7 (V piece7)
private theorem piece9 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 piece8 piece8
private theorem piece10 : Aug 2 2 4 1 1 2 1 := Z 1 1 0 (U piece3) piece8
private theorem piece11 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 piece10 piece10
private theorem piece12 : Aug 2 4 6 3 3 3 0 := Z 0 1 2 (V piece10) (V piece11)
private theorem piece13 : Aug 2 6 8 6 6 0 0 := Z 0 3 3 (V piece12) (V piece12)
private theorem piece14 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U piece1)) piece8
private theorem piece15 : Aug 2 2 6 0 0 6 2 := Z 2 0 0 piece14 piece14
private theorem piece16 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U piece1)) (U piece3)
private theorem piece17 : Aug 2 2 6 2 1 3 0 := Z 0 1 1 piece16 piece4
private theorem piece18 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U piece1))) (V (U piece1))
private theorem piece19 : Aug 2 2 4 1 2 3 0 := Z 0 1 0 (V (U piece3)) (V piece18)
private theorem piece20 : Aug 2 4 4 2 4 1 1 := Y 1 1 1 piece10 (U piece19)
private theorem piece21 : Aug 2 4 6 3 5 2 0 := Z 0 1 2 (V piece10) piece20
private theorem piece22 : Aug 2 6 6 5 6 0 0 := Y 0 2 3 piece17 piece21
private theorem piece23 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U piece1)) piece18
private theorem piece24 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 piece23 piece14
private theorem piece25 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
private theorem piece26 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private theorem piece27 : Aug 2 2 3 2 0 1 0 := Z 0 1 1 (V (U piece2)) piece3
private theorem piece28 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U piece26) piece27
private theorem piece29 : Aug 3 3 3 3 0 0 2 := X 0 0 3 piece25 piece28
private theorem piece30 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
private theorem piece31 : Aug 2 3 3 0 3 2 2 := Y 2 0 0 (U piece30) piece23
private theorem piece32 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U piece25) (U piece31)
private theorem piece33 : Aug 3 3 6 3 2 6 0 := Z 0 3 0 (V piece29) (V piece32)
private theorem piece34 : Aug 2 2 3 0 3 3 0 := two_two_three
private theorem piece35 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V piece34) piece28
private theorem piece36 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V piece34) (V piece34)
private theorem piece37 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private theorem piece38 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U piece37)) (V piece34)
private theorem piece39 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U piece38)) (V (U piece28))
private theorem piece40 : Aug 3 4 5 3 1 3 3 := Z 3 0 3 (V (U piece36)) (V piece39)
private theorem piece41 : Aug 3 5 6 6 1 3 0 := Z 0 3 3 (V (U piece35)) (V piece40)
private theorem piece42 : Aug 3 6 8 9 3 0 0 := Z 0 3 6 (V piece33) (V piece41)
private theorem piece43 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V piece34) piece36
private theorem piece44 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U piece7)) (V (U piece8))
private theorem piece45 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 piece34 piece44

theorem four_seed : Aug 4 6 2 4 2 0 0 := (V (U piece6))
theorem four_step : Aug 4 2 2 0 2 4 0 := (U (V (U piece9)))
theorem six_seed : Aug 6 8 2 6 0 0 6 := (V (U piece13))
theorem six_step : Aug 6 2 2 0 2 6 0 := (U (V (U piece15)))
theorem five_seed : Aug 6 6 2 5 0 0 6 := (V (U piece22))
theorem five_step : Aug 6 2 2 0 2 5 1 := (U (V (U piece24)))
theorem nine_seed : Aug 6 8 3 9 0 0 3 := (V (U piece42))
theorem nine_step : Aug 6 2 3 0 3 9 0 := (U (V piece43))
theorem empty_seed : Aug 2 6 2 0 5 0 7 := (V piece45)
theorem empty_step : Aug 2 2 2 0 2 0 2 := (U piece8)

end CriticalTensor.GapTransfers.FourWidth

namespace CriticalTensor.GapTransfers.FourWidth

open CriticalAugmented

private theorem many {n b c α γ : ℕ} (hn : 1 ≤ n)
    (one : Aug 1 b c 0 α 0 γ) : Aug n b c 0 α 0 (n*γ) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using one
  | succ n _ ih =>
    rw [Nat.succ_mul n γ]
    exact split_first (α:=α) (r₁:=0) (r₂:=0) ih one

private theorem four_rows {d : ℕ} (hd : 1 ≤ d) :
    Aug 4 (2*d+4) 2 4 (2*d) 0 0 := by
  induction d,hd using Nat.le_induction with
  | base => exact four_seed
  | succ d _ ih =>
    rw [Nat.mul_succ 2 d,show 2*d+2+4=2*d+4+2 by omega]
    exact split_second (β:=0) (r₁:=4) (r₂:=0) ih four_step

private theorem six_rows {d : ℕ} (hd : 2 ≤ d) :
    Aug 6 (2*d+4) 2 6 (2*d-4) 0 6 := by
  induction d,hd using Nat.le_induction with
  | base => exact six_seed
  | succ d hd ih =>
    rw [Nat.mul_succ 2 d,show 2*d+2+4=2*d+4+2 by omega,show 2*d+2-4=2*d-4+2 by omega]
    exact split_second (β:=0) (r₁:=6) (r₂:=0) ih six_step

private theorem five_rows {d : ℕ} (hd : 1 ≤ d) :
    Aug 6 (2*d+4) 2 5 (2*d-2) 0 (d+5) := by
  induction d,hd using Nat.le_induction with
  | base => exact five_seed
  | succ d hd ih =>
    rw [Nat.mul_succ 2 d,show 2*d+2+4=2*d+4+2 by omega,show 2*d+2-2=2*d-2+2 by omega,
      show d+1+5=d+5+1 by omega]
    exact split_second (β:=0) (r₁:=5) (r₂:=0) ih five_step

private theorem nine_rows {d : ℕ} (hd : 2 ≤ d) :
    Aug 6 (2*d+4) 3 9 (3*d-6) 0 3 := by
  induction d,hd using Nat.le_induction with
  | base => exact nine_seed
  | succ d hd ih =>
    rw [Nat.mul_succ 2 d, Nat.mul_succ 3 d,show 2*d+2+4=2*d+4+2 by omega,
      show 3*d+3-6=3*d-6+3 by omega]
    exact split_second (β:=0) (r₁:=9) (r₂:=0) ih nine_step

private theorem empty_rows {d : ℕ} (hd : 1 ≤ d) :
    Aug 2 (2*d+4) 2 0 (2*d+3) 0 (2*d+5) := by
  induction d,hd using Nat.le_induction with
  | base => exact empty_seed
  | succ d _ ih =>
    rw [Nat.mul_succ 2 d,show 2*d+2+4=2*d+4+2 by omega,
      show 2*d+2+3=2*d+3+2 by omega,show 2*d+2+5=2*d+5+2 by omega]
    exact split_second (β:=0) (r₁:=0) (r₂:=0) ih empty_step

private theorem empty_many {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Aug (2*n) (2*d+4) 2 0 (2*d+3) 0 (n*(2*d+5)) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using empty_rows hd
  | succ n _ ih =>
    rw [Nat.mul_succ 2 n, Nat.succ_mul n]
    exact split_first (α:=2*d+3) (r₁:=0) (r₂:=0) ih (empty_rows hd)

/-- The common sum of the ordinary sample and last-axis fiber counts. -/
def budget (d : ℕ) := 2*(d*d)+2*d

theorem strip_four {d : ℕ} (hd : 3 ≤ d) :
    Aug (2*d+2) (2*d+4) 2 4 (2*d) 0 (budget d-4) := by
  have single : Aug 1 (2*d+4) 2 0 (2*d+4) 0 (d+2) := matrix_leaf (by omega)
  have other := many (n:=2*d-2) (by omega) single
  have full := split_first (α:=2*d) (r₁:=4) (r₂:=0) (four_rows (by omega : 1≤d)) other
  have eq : (2*d-2)*(d+2)+4=budget d := by
    have aux := congrArg (·*(d+2)) (show 2*d-2+2=2*d by omega)
    unfold budget
    nlinarith only [aux]
  simpa only [show 4+(2*d-2)=2*d+2 by omega, show 0+(2*d-2)*(d+2)=budget d-4 by omega]
    using full

private theorem more {d : ℕ} (hd : 3 ≤ d) :
    (2*d-4)*(d+3)+12=budget d := by
  have aux := congrArg (·*(d+3)) (show 2*d-4+4=2*d by omega)
  unfold budget
  nlinarith only [aux]

theorem strip_six {d : ℕ} (hd : 3 ≤ d) :
    Aug (2*d+2) (2*d+4) 2 6 (2*d-4) 0 (budget d-6) := by
  have single : Aug 1 (2*d+4) 2 0 (2*d-4+6) 0 (d+3) := matrix_leaf (by omega)
  have other := many (n:=2*d-4) (by omega) single
  have full := split_first (α:=2*d-4) (r₁:=6) (r₂:=0) (six_rows (by omega : 2≤d)) other
  have eq := more hd
  rwa [show 6+(2*d-4)=2*d+2 by omega,show 6+(2*d-4)*(d+3)=budget d-6 by omega] at full

theorem strip_nine {d : ℕ} (hd : 3 ≤ d) :
    Aug (2*d+2) (2*d+4) 3 9 (3*d-6) 0 (budget d-9) := by
  have single : Aug 1 (2*d+4) 3 0 (3*d-6+9) 0 (d+3) := matrix_leaf (by omega)
  have other := many (n:=2*d-4) (by omega) single
  have full := split_first (α:=3*d-6) (r₁:=9) (r₂:=0) (nine_rows (by omega : 2≤d)) other
  have eq := more hd
  rwa [show 6+(2*d-4)=2*d+2 by omega,show 3+(2*d-4)*(d+3)=budget d-9 by omega] at full

theorem strip_five {d : ℕ} (hd : 3 ≤ d) :
    Aug (2*d+2) (2*d+4) 2 5 (2*d-2) 0 (budget d-5) := by
  have other := empty_many (d:=d) (n:=d-2) (by omega) (by omega)
  rw [show 2*d+3=2*d-2+5 by omega] at other
  have full := split_first (α:=2*d-2) (r₁:=5) (r₂:=0) (five_rows (by omega : 1≤d)) other
  have eq : d+5+(d-2)*(2*d+5)+5=budget d := by
    have aux := congrArg (·*(2*d+5)) (show d-2+2=d by omega)
    unfold budget
    nlinarith only [aux]
  rwa [show 6+2*(d-2)=2*d+2 by omega,show d+5+(d-2)*(2*d+5)=budget d-5 by omega] at full

end CriticalTensor.GapTransfers.FourWidth

namespace CriticalTensor.GapTransfers.FourWidth

open CriticalAugmented

/-- Away from the first row the first mask consists of two diagonal fibers. -/
def diagonal : Masked.Mask := fun _ j k => (j < 2 && j == k)

private theorem unit (d : ℕ) : Masked.Aug diagonal 1 (2*d+4) 2 0 (2*d+6) 0 d := by
  apply Masked.matrix_leaf
  let T := Fin (2*d+4-0-d) × Fin (2-0-0)
  let free (p : T) := diagonal 0 p.1.val p.2.val = false
  let f : Fin 2 → {p : T // ¬ free p} :=
    fun j => ⟨(⟨j.val,by omega⟩,j),by simp [free,diagonal]; omega⟩
  have inj : Function.Injective f := fun i j h => congrArg (fun t => t.val.2) h
  have paired := Fintype.card_le_of_injective f inj
  have total := Fintype.card_subtype_compl free
  change Fintype.card {p : T // free p} ≤ 2*d+6
  simp only [T,Fintype.card_prod,Fintype.card_fin] at paired total ⊢
  omega

theorem initial {d n : ℕ} (pos : 1 ≤ n) :
    Masked.Aug diagonal n (2*d+4) 2 0 (2*d+6) 0 (n*d) := by
  induction n,pos using Nat.le_induction with
  | base => simpa using unit d
  | succ n _ ih =>
    rw [Nat.succ_mul n d]
    exact Masked.split_first (s:=diagonal) (α:=2*d+6) (r₁:=0) (r₂:=0)
      (β₁:=0) (β₂:=0) (γ₁:=n*d) (γ₂:=d) ih (unit d)

/-- The two fixed diagonal fibers are subtracted exactly once.
The last fiber count and the point count have constant sum. -/
def Piece (d w r : ℕ) : Prop :=
  ∃ α γ, α+2*r+2=(d+4)*w ∧ γ+r=budget d ∧
      Masked.Aug diagonal (2*d+2) (2*d+4) w r α 0 γ

theorem start {d : ℕ} (hd : 10 ≤ d) : Piece d 2 0 := by
  refine ⟨2*d+6,(2*d+2)*d,by omega,by unfold budget;ring,initial (by omega)⟩

theorem append {d w r n t p g : ℕ} (left : Piece d w r)
    (right : Aug (2*d+2) (2*d+4) n t p 0 g)
    (cost : p+2*t=(d+4)*n) (balance : g+t=budget d) (room : r+t≤budget d) :
    Piece d (w+n) (r+t) := by
  obtain ⟨α,γ,ec,eb,h⟩ := left
  let q := budget d-(r+t)
  refine ⟨α+p,q,?_,by dsimp [q];omega,?_⟩
  · rw [mul_add (d+4) w n]
    omega
  · rw [show γ=q+t by dsimp [q];omega] at h
    rw [show g=q+r by dsimp [q];omega] at right
    exact Masked.split_third (s:=diagonal) (γ:=q) (r₁:=r) (r₂:=t)
      (β₁:=0) (β₂:=0) h (Masked.ordinary right)

/-- Repeat an ordinary strip, with a decreasing number of last-axis
fibers available as each group of ordinary marks is appended. -/
theorem chain {d w r n t p g : ℕ} (left : Piece d w r)
    (right : Aug (2*d+2) (2*d+4) n t p 0 g)
    (cost : p+2*t=(d+4)*n) (balance : g+t=budget d)
    (k : ℕ) (room : r+t*k≤budget d) : Piece d (w+n*k) (r+t*k) := by
  induction k with
  | zero => simpa using left
  | succ k ih =>
    rw [Nat.mul_succ] at room
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact append (ih (by omega)) right cost balance (by omega)

private theorem finish {d w r : ℕ} (hd : 22 ≤ d) (initial : Piece d w r)
    (i j : ℕ) (cap : r+4*i+6*j ≤ budget d) :
    Piece d (w+2*i+2*j) (r+4*i+6*j) := by
  have big : 22 ≤ budget d := by unfold budget; omega
  have step := chain initial (strip_four (by omega : 3 ≤ d)) (by omega)
    (by omega) i (by omega)
  exact chain step (strip_six (by omega : 3 ≤ d)) (by omega) (by omega) j cap

/-- In both parity cases the first two columns contain the two diagonal
fibers. Supply the odd mark count by a strip of width two or three,
then use strips of width two with either four or six ordinary marks. -/
theorem panel {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) :
    Piece d (y-3) ((2*d+2)*(d-2)+1) := by
  let w := y-3
  let r := (2*d+2)*(d-2)+1
  have large : 22*d ≤ d*d := Nat.mul_le_mul_right _ hd
  rw [Nat.mul_assoc 4 d d] at area
  have hw : w+3=y := by dsimp [w];omega
  have hr : r+2*d+3=2*(d*d) := by
    have h := congrArg ((2*d+2)*·) (show d-2+2=d by omega)
    dsimp [r]
    nlinarith only [h]
  have cap : r ≤ budget d := by unfold budget;omega
  have big : 22 ≤ budget d := by unfold budget;omega
  have head := start (by omega : 10 ≤ d)
  change Piece d w r
  by_cases even : w%2=0
  · let j := d/4+3
    let i := (w-4)/2-j
    have first : Piece d 4 5 :=
      append head (strip_five (by omega : 3 ≤ d)) (by omega) (by omega) (by omega)
    have width : 4+2*i+2*j=w := by dsimp [i,j];omega
    have count : 5+4*i+6*j=r := by dsimp [i,j];omega
    rw [← width,← count]
    exact finish hd first i j (by omega)
  · let j := d/4+2
    let i := (w-5)/2-j
    have first : Piece d 5 9 :=
      append head (strip_nine (by omega : 3 ≤ d)) (by omega) (by omega) (by omega)
    have width : 5+2*i+2*j=w := by dsimp [i,j];omega
    have count : 9+4*i+6*j=r := by dsimp [i,j];omega
    rw [← width,← count]
    exact finish hd first i j (by omega)

end CriticalTensor.GapTransfers.FourWidth

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Reassemble identical first-axis panels. The first-axis fiber count on
a panel includes all ordinary marks in the other summands. -/
private theorem append_first_four {d w x r α γ R U V k : ℕ} (hx : 0 < x)
    (core : Masked.Aug Masked.firstMask x (2*d+4) w r (α+k*R) 0 γ)
    (panel : Masked.Aug FourWidth.diagonal (2*d+2) (2*d+4) w R U 0 V)
    (cost : U+R=α+k*R+r) :
    Masked.Aug Masked.firstMask (x+k*(2*d+2)) (2*d+4) w (r+k*R) α 0 (γ+k*V) := by
  induction k generalizing α with
  | zero => simpa using core
  | succ k ih =>
    rw [Nat.succ_mul k R] at core cost
    have eq : α+R+k*R=α+(k*R+R) := by omega
    have start := ih (α:=α+R) (by rwa [eq]) (by omega)
    have mask : (fun i j l => Masked.firstMask (x+k*(2*d+2)+i) j l) = FourWidth.diagonal := by
      funext i j l
      simp [Masked.firstMask,FourWidth.diagonal,show x≠0 by omega]
    have aux : U=α+(r+k*R) := by omega
    have result := Masked.split_first (s:=Masked.firstMask) (a₁:=x+k*(2*d+2)) (a₂:=2*d+2)
      (b:=2*d+4) (c:=w) (r₁:=r+k*R) (r₂:=R) (α:=α) (β₁:=0) (β₂:=0)
      (γ₁:=γ+k*V) (γ₂:=V) start (by rw [mask,← aux];exact panel)
    simpa only [Nat.succ_mul k,← Nat.add_assoc] using result

/-- Removing d/2 rows of panels of width 2d+2 leaves first dimension
(7d−2)/4. The third dimension has not yet been reduced. -/
def TallFour (d y : ℕ) : Prop :=
  let x := 7*(d/4)+3
  let R := (2*d+2)*(d-2)+1
  Masked.Aug Masked.firstMask x (2*d+4) (y-3)
    (x*(d-2)-d/2) (d/2-10+d/2*R) 0 (2*x-1+d/2)

/-- Repeat the first-axis panels exactly d/2 times. -/
theorem tall_four_implies_reduced {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : TallFour d y) : FourReduced d y := by
  let w := y-3
  let x := 7*(d/4)+3
  let q := d/2
  let R := (2*d+2)*(d-2)+1
  let α := q-10
  let γ := 2*x-1+q
  let h := 4*d+y-1
  have large : 22*d ≤ d*d := Nat.mul_le_mul_right _ hd
  have xx : 4*x+2=7*d := by dsimp [x];omega
  have dq : d=2*q := by dsimp [q];omega
  obtain ⟨u,v,h₁,h₂,block⟩ := FourWidth.panel hd parity area
  rw [Nat.mul_assoc 4 d d] at area
  have hw : w+3=y := by dsimp [w];omega
  have hh : h=w+4*d+2 := by dsimp [h,w];omega
  have hsize : x+q*(2*d+2)=h := by
    nlinarith only [area,hw,hh,xx,dq,congrArg (·*d) dq]
  have rn : R+2*d+3=2*(d*d) := by
    dsimp only [R]
    have h := congrArg ((2*d+2)*·) (show d-2+2=d by omega)
    nlinarith only [h]
  have count : x*(d-2)-q+q*R=h*(d-2) := by
    have bound : q ≤ x*(d-2) :=
      le_trans (by omega : q ≤ 2*(d-2)) (Nat.mul_le_mul_right _ (by omega))
    rw [← hsize]
    dsimp only [R]
    nlinarith only [Nat.sub_add_cancel bound]
  have fiber : γ+q*v=2*h-1 := by
    change v+R=2*(d*d)+2*d at h₂
    have hv : v+1=2*(2*d+2) := by omega
    have hg : γ+1=2*x+q := by dsimp [γ];omega
    have hp := congrArg (q*·) hv
    rw [← hsize]
    have total : γ+q*v+1=2*(x+q*(2*d+2)) := by nlinarith only [hp,hg]
    omega
  have cost : u+R=α+q*R+(x*(d-2)-q) := by
    rw [Nat.add_assoc, Nat.add_comm (q*R), count]
    change u+2*R+2=(d+4)*w at h₁
    have ha : 2*α+20=d := by dsimp [α];omega
    have hd' := congrArg (h*·) (show d-2+2=d by omega)
    have hs := congrArg (·*d) hh
    nlinarith only [area,hw,hh,ha,rn,h₁,hd',hs]
  have result := append_first_four (k:=q) (d:=d) (w:=w) (x:=x) (r:=x*(d-2)-q) (α:=α)
    (γ:=γ) (R:=R) (by omega) core block cost
  rw [hsize,count,fiber] at result
  exact result

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- A strip attached on the third axis sees one third-axis fiber for
each ordinary sample in the part already assembled. -/
private theorem append_wide_four {d x w r α γ m n : ℕ}
    (hd : 6 ≤ d) (de : d%2=0) (hx : 11 ≤ x)
    (count : m+(2*x-1)=(d+2)*(2*d+2))
    (core : Masked.Aug Masked.firstMask x (2*d+4) w r α 0 (γ+n*(2*x-1)))
    (room : γ+(r+n*(2*x-1))=x*(d-2)+(2*x-1)) :
    Masked.Aug Masked.firstMask x (2*d+4) (w+n*(2*d+2)) (r+n*(2*x-1)) (α+n*m) 0 γ := by
  induction n generalizing γ with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n (2*x-1)] at core room
    have eq : γ+(2*x-1)+n*(2*x-1)=γ+(n*(2*x-1)+(2*x-1)) := by omega
    have left := ih (γ:=γ+(2*x-1)) (by rwa [eq]) (by omega)
    have right := wide_four hd de (w+n*(2*d+2)) hx count
    rw [show x*(d-2)=γ+(r+n*(2*x-1)) by omega] at right
    have joined := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
      (r₁:=r+n*(2*x-1)) (r₂:=2*x-1) (β₁:=0) (β₂:=0) left right
    simpa only [Nat.succ_mul n,← Nat.add_assoc] using joined

/-- Reattach d/2−2 panels of last width 2d+2 to the linear target. -/
theorem linear_four_implies_tall {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : LinearFour d) : TallFour d y := by
  let q := d/2
  let x := 7*(d/4)+3
  let R := (2*d+2)*(d-2)+1
  let m := 2*(d*d)+6*d+5-2*x
  let n := q-2
  let γ := 2*x-1+q
  have xx : 4*x+2=7*d := by dsimp [x];omega
  have dq : d=2*q := by dsimp [q];omega
  have nq : n+2=q := by dsimp [n];omega
  have gq : γ+1=2*x+q := by dsimp [γ];omega
  have large : 22*d ≤ d*d := Nat.mul_le_mul_right _ hd
  have hi : 11 ≤ x := by omega
  have upper : q ≤ x*(d-2) :=
    le_trans (by omega : q ≤ 2*(d-2)) (Nat.mul_le_mul_right _ (by omega))
  rw [Nat.mul_assoc 4 d d] at area
  have width : x+2+n*(2*d+2)=y-3 := by
    have h := congrArg (·*d) (show d=2*n+4 by omega)
    have lo : 3 ≤ y := by omega
    nlinarith only [area,xx,nq,h,dq,Nat.sub_add_cancel lo]
  have count : m+(2*x-1)=(d+2)*(2*d+2) := by
    rw [show (d+2)*(2*d+2)=2*(d*d)+6*d+4 by ring]
    dsimp [m]
    omega
  have samples : 2*x-2+n*(2*x-1)=x*(d-2)-q := by
    have hn := congrArg (n*·) (show 2*x-1+1=2*x by omega)
    have hs := congrArg (x*·) (show d-2=2*n+2 by omega)
    nlinarith only [nq,hn,hs,Nat.sub_add_cancel upper,
      Nat.sub_add_cancel (show 2 ≤ 2*x by omega)]
  have extra : γ+n*(2*x-1)=(d-2)*x+1 := by
    rw [Nat.mul_comm (d-2) x]
    omega
  have fibers : d*x+3*q+2+n*m = q-10+q*R := by
    have md : m+2*x=2*(d*d)+6*d+5 := by dsimp [m];omega
    have rd : R+2*d+3=2*(d*d) := by
      have t := congrArg ((2*d+2)*·) (show d-2+2=d by omega)
      dsimp [R]
      nlinarith only [t]
    have relation : m+2*x=R+8*d+8 := by omega
    have prod := congrArg (q*·) relation
    have whole := congrArg (·*m) nq
    have e : d*x=2*(q*x) := by rw [dq];ring
    have f : d*d=2*(q*d) := by rw [dq];ring
    nlinarith only [prod,whole,xx,md,dq,e,f,Nat.sub_add_cancel (by omega : 10 ≤ q)]
  have result := append_wide_four (d:=d) (n:=n) (x:=x) (w:=x+2) (r:=2*x-2)
    (α:=d*x+3*q+2) (γ:=γ) (by omega) (by omega) hi count
    (by rw [extra]; exact core) (by rw [samples]; omega)
  rw [width,samples,fibers] at result
  exact result

/-- The resulting core depends only on d. Its dimensions are
(7d−2)/4, 2d+4 and (7d+6)/4. -/
theorem linear_four_implies_reduced {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : LinearFour d) : FourReduced d y :=
  tall_four_implies_reduced hd parity area (linear_four_implies_tall hd parity area core)

theorem linear_four22 (core : Masked.Aug Masked.firstMask 38 48 40 74 871 0 761) :
    FourReduced 22 457 :=
  linear_four_implies_reduced (d:=22) (y:=457) (by decide) (by decide) (by decide) core

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers

/-- Compose both panel reductions, leaving the linear-size core. -/
theorem linear_four_implies_left {d y : ℕ} (hd : 22 ≤ d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) (core : LinearFour d) :
    let h := 4*d+y-1
    CriticalAugmented.Masked.Aug CriticalAugmented.Masked.firstMask h (2*d+4) (2*d+y)
      (4*y-3+d*(4+y)) (2*d) 0 0 :=
  four_reduced_implies_left hd parity area (linear_four_implies_reduced hd parity area core)

end CriticalTensor.GapTransfers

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

/- # Removing pairs of first-axis rows and middle-axis strips

The odd case puts two ordinary samples in each new pair of rows.
The even case puts three in each pair. In both cases, after the
first-axis extension, the middle axis grows by two positions per
step, with no additional ordinary samples.
-/

namespace CriticalTensor.GapTransfers.FourFive

open CriticalAugmented

private theorem firstTwo (b : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (b+j) k) 2 2 2 0 0 0 2 := by
  have row : Masked.Aug (fun i j k => Masked.firstMask i (b+j) k) 1 2 2 0 0 0 0 := by
    apply Masked.matrix_leaf
    rw [Nat.le_zero,Fintype.card_subtype,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have hk : p.2.val < 2 := p.2.isLt
    simp [Masked.firstMask] at hp
    omega
  have other : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  exact Masked.split_first (α:=0) (r₁:=0) (r₂:=0) row (Masked.ordinary other)

private theorem columns {x : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    Aug x 2 n 0 n 0 x := by
  have col : Aug x 2 1 0 1 0 x :=
    swap_last_two (swap_first_second (matrix_leaf (by simp)))
  induction n,hn using Nat.le_induction with
  | base => exact col
  | succ n _ ih => exact split_third (γ:=x) (r₁:=0) (r₂:=0) ih col

private theorem strip {x : ℕ} (hx : 4 ≤ x) (b : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (b+j) k) x 2 (x+2) 0 (x-2) (2*x-2) x := by
  have head : Masked.Aug (fun i j k => Masked.firstMask i (b+j) k) x 2 2 0 0 (x-2) x := by
    have rest := balanced (by omega : 2 ≤ x-2)
    have first := Masked.split_first (α:=0) (r₁:=0) (r₂:=0)
      (firstTwo b) (Masked.ordinary rest)
    simpa only [Nat.zero_add,show 2+(x-2)=x by omega] using first
  have four := Masked.split_third (γ:=x) (r₁:=0) (r₂:=0) head
    (Masked.ordinary (balanced (by omega : 2 ≤ x)))
  have cut := Masked.split_third (γ:=x) (r₁:=0) (r₂:=0)
    four (Masked.ordinary (columns (x-2) (by omega)))
  simpa only [Nat.zero_add,Nat.add_zero,show 2+2+(x-2)=x+2 by omega,
    show x-2+x=2*x-2 by omega] using cut

theorem step {x k : ℕ} (hx : 4 ≤ x) (hk : 4 ≤ k) (core : ThinTwo x k) :
    ThinTwo x (k+1) := by
  unfold ThinTwo at *
  have cut := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=2*x-2) (r₂:=0)
    (b₂:=2) (α₂:=x-2) (γ₂:=x) core (by rw [Nat.zero_add];exact strip hx (2*k))
  rw [Nat.mul_succ 2 k,Nat.succ_mul k (x-2),show k+1-4=k-4+1 by omega,Nat.succ_mul (k-4) x]
  rwa [Nat.add_right_comm (k*(x-2)) (x-2) 7,Nat.add_right_comm ((k-4)*x) x 1]

private theorem twoFront (n : ℕ) :
    Masked.Aug diag 2 (4+2*n) 2 2 0 0 (2*n) := by
  induction n with
  | zero => exact twoStart
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Masked.split_second (β:=0) (r₁:=2) (r₂:=0) ih (Masked.ordinary balancedTwo)

private theorem twoTail {k : ℕ} (hk : 4 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    Aug 2 (2*k) n 0 ((k+1)*n) 0 (2*k-2) := by
  have col : Aug 2 (2*k) 1 0 (k+1) 0 (2*k-2) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    simp
    omega
  induction n,hn using Nat.le_induction with
  | base => simpa using col
  | succ n _ ih =>
    rw [Nat.mul_succ]
    exact split_third (γ:=2*k-2) (r₁:=0) (r₂:=0) ih col

/-- Two samples in a pair for the odd-axis construction. -/
theorem twoPair {k : ℕ} (hk : 4 ≤ k) :
    Masked.Aug diag 2 (2*k) (2*k-1) 2 ((k+1)*(2*k-3)) 0 (2*k-4) := by
  have old := twoFront (k-2)
  rw [show 4+2*(k-2)=2*k by omega,show 2*(k-2)=2*k-4 by omega] at old
  have more := twoTail hk (2*k-3) (by omega)
  rw [show 2*k-2=2*k-4+2 by omega] at more
  have cut := Masked.split_third (γ:=2*k-4) (r₁:=2) (r₂:=0) old (Masked.ordinary more)
  simpa only [Nat.zero_add,show 2+(2*k-3)=2*k-1 by omega] using cut

private theorem threeFront {k : ℕ} (hk : 4 ≤ k) :
    Masked.Aug diag 2 (2*k) 4 3 (k+4) 0 (2*k-6) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases tiny : k=4
    · subst k; exact frontFour
    by_cases small : k=5
    · subst k; exact frontFive
    have old := ih (k-2) (by omega) (by omega)
    have cut := Masked.split_second (β:=0) (r₁:=3) (r₂:=0) old (Masked.ordinary frontStep)
    rw [show 2*(k-2)+4=2*k by omega,show k-2+4+2=k+4 by omega,
      show 2*(k-2)-6+4=2*k-6 by omega] at cut
    exact cut

private theorem threeTail {k : ℕ} (hk : 4 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    Aug 2 (2*k) (2*n) 0 (n*(2*k+3)) 0 (2*k-3) := by
  have pair : Aug 2 (2*k) 2 0 (2*k+3) 0 (2*k-3) := by
    have empty : Aug 2 3 2 0 6 0 0 := by
      have one : Aug 2 1 2 0 2 0 0 := swap_first_second (matrix_leaf (by decide))
      have two := split_second (β:=0) (r₁:=0) (r₂:=0) one one
      exact split_second (β:=0) (r₁:=0) (r₂:=0) two one
    have rest := swap_first_second (balanced (by omega : 2 ≤ 2*k-3))
    have cut := split_second (β:=0) (r₁:=0) (r₂:=0) empty rest
    rw [show 3+(2*k-3)=2*k by omega,show 6+(2*k-3)=2*k+3 by omega] at cut
    simpa only [Nat.zero_add] using cut
  induction n,hn using Nat.le_induction with
  | base => simpa using pair
  | succ n _ ih =>
    rw [Nat.mul_succ 2 n,Nat.succ_mul n]
    exact split_third (γ:=2*k-3) (r₁:=0) (r₂:=0) ih pair

/-- Three samples in a pair for the even-axis construction. -/
theorem threePair {k : ℕ} (hk : 4 ≤ k) :
    Masked.Aug diag 2 (2*k) (2*k) 3 (2*k*k-2) 0 (2*k-6) := by
  have more := threeTail hk (k-2) (by omega)
  rw [show 2*k-3=2*k-6+3 by omega] at more
  have cut := Masked.split_third (γ:=2*k-6) (r₁:=3) (r₂:=0)
    (threeFront hk) (Masked.ordinary more)
  have price : k+4+(k-2)*(2*k+3)=2*k*k-2 := by
    have eq := congrArg (·*(2*k+3)) (show k-2+2=k by omega)
    apply Nat.eq_sub_of_add_eq
    nlinarith only [eq]
  rw [price,show 4+2*(k-2)=2*k by omega] at cut
  exact cut

/-- Reattach n pairs outside the initial rows. Each new ordinary
sample uses one of the first-axis fibers on all earlier rows. -/
theorem attach {m b c a r t u v w : ℕ} (hm : 1 ≤ m)
    (pair : Masked.Aug diag 2 b c t w 0 v) (n : ℕ)
    (core : Masked.Aug Masked.firstMask m b c r (a+n*t) 0 u)
    (cost : w+t=a+n*t+r) :
    Masked.Aug Masked.firstMask (m+n*2) b c (r+n*t) a 0 (u+n*v) := by
  induction n generalizing a with
  | zero => simpa using core
  | succ n ih =>
    have shift : a+t+n*t = a+(n+1)*t := by rw [Nat.succ_mul]; omega
    have first := ih (a:=a+t) (by rwa [shift]) (by rwa [shift])
    have mask : (fun i j k => Masked.firstMask (m+n*2+i) j k) = diag := by
      funext i j k
      simp [Masked.firstMask,diag,show m ≠ 0 by omega]
    have price : w=a+(r+n*t) := by rw [Nat.succ_mul] at cost; omega
    rw [← mask,price] at pair
    have result := Masked.split_first (α:=a) (r₁:=r+n*t) (r₂:=t) first pair
    simpa only [Nat.succ_mul,Nat.add_assoc] using result

end CriticalTensor.GapTransfers.FourFive

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Reassemble an odd first axis from five distinguished rows. -/
theorem five_to_thin {k : ℕ} (hk : 4 ≤ k) (core : FiveCore k) :
    ThinTwo (2*k-3) k := by
  let x := 2*k-3
  let n := k-4
  let a := k*(x-2)+7
  have charge : a+n*2 = k*x-1 := by
    dsimp only [a]
    apply Nat.eq_sub_of_add_eq
    have h := congrArg (k*·) (show x-2+2=x by omega)
    nlinarith only [h,show n+4=k by omega]
  have price : (k+1)*x+2=a+n*2+2*k := by
    have large : 1 ≤ k*x := Nat.mul_pos (by omega) (by omega)
    rw [charge,Nat.succ_mul]
    omega
  have old : Masked.Aug Masked.firstMask 5 (2*k) (2*k-1) (2*k) (a+n*2) 0 (k-3) := by
    rw [charge]
    exact core
  have hit := FourFive.attach (by decide : 1 ≤ 5) (FourFive.twoPair hk) n old price
  have last : k-3+n*(2*k-4)=(k-4)*x+1 := by
    have h := congrArg (n*·) (show 2*k-4+1=x by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    dsimp only [n] at *
    omega
  rw [last,show 5+n*2=x by omega,show 2*k+n*2=2*x-2 by omega,
    show 2*k-1=x+2 by omega] at hit
  exact hit

/-- Reassemble an even first axis from four distinguished rows. -/
theorem even_four_to_thin {k : ℕ} (hk : 5 ≤ k) (core : EvenFourCore k) :
    ThinTwo (2*k-2) k := by
  let x := 2*k-2
  let n := k-3
  let a := k*(x-2)+7
  have charge : a+n*3 = 2*k*k-k-2 := by
    rw [Nat.sub_sub]
    dsimp only [a]
    apply Nat.eq_sub_of_add_eq
    have h := congrArg (k*·) (show x-2+4=2*k by omega)
    nlinarith only [h,show n+3=k by omega]
  have price : 2*k*k-2+3=a+n*3+(k+3) := by
    rw [charge]
    omega
  have old : Masked.Aug Masked.firstMask 4 (2*k) (2*k) (k+3) (a+n*3) 0 (2*k-9) := by
    rw [charge]
    exact core
  have hit := FourFive.attach (by decide : 1 ≤ 4) (FourFive.threePair (by omega : 4 ≤ k))
    n old price
  have last : 2*k-9+n*(2*k-6)=(k-4)*x+1 := by
    have h := congrArg (n*·) (show 2*k-6+4=x by omega)
    have g := congrArg (·*x) (show k-4+1=n by omega)
    nlinarith only [h,g,show 2*k-9+9=2*k by omega,show x+2=2*k by omega,show n+3=k by omega]
  rw [last,show 4+n*2=x by omega,show k+3+n*3=2*x-2 by omega] at hit
  change Masked.Aug Masked.firstMask x (2*k) (x+2) (2*x-2) a 0 ((k-4)*x+1)
  rw [show x+2=2*k by omega]
  exact hit

/-- The two fixed first-axis problems suffice for every admissible deficit. -/
theorem cores_to_linear_four {d : ℕ} (hd : 10 ≤ d) (parity : d%4=2)
    (five : ∀ k, 10 ≤ k → k%7=3 → FiveCore k)
    (four : ∀ k, 5 ≤ k → EvenFourCore k) : LinearFour d := by
  let x := 7*(d/4)+3
  have middle : ThinTwo x (d+2) := by
    have grow (k : ℕ) (hk : 4 ≤ k) (hi : k ≤ d+2) (h : ThinTwo x k) :
        ThinTwo x (d+2) := by
      have all (j : ℕ) (hj : k ≤ j) : ThinTwo x j := by
        induction j,hj using Nat.le_induction with
        | base => exact h
        | succ j hj ih => exact FourFive.step (by omega) (by omega) ih
      exact all _ hi
    by_cases even : x%2=0
    · let k := (x+2)/2
      have h := even_four_to_thin (k:=k) (by omega) (four k (by omega))
      rw [show 2*k-2=x by omega] at h
      exact grow k (by omega) (by omega) h
    · let k := (x+3)/2
      have h := five_to_thin (k:=k) (by omega) (five k (by omega) (by omega))
      rw [show 2*k-3=x by omega] at h
      exact grow k (by omega) (by omega) h
  have price : (d+2)*(x-2)+7=d*x+3*(d/2)+2 := by
    have h := congrArg ((d+2)*·) (show x-2+2=x by omega)
    nlinarith only [h,show 2*x+2=2*d+3*(d/2)+1 by omega]
  unfold ThinTwo at middle
  rw [price,show 2*(d+2)=2*d+4 by omega,show d+2-4=d-2 by omega] at middle
  exact middle

end CriticalTensor.GapTransfers

/- # Six fixed certificates for a four-row masked square

The two head sizes cover the two parities. The strip and the three
extension blocks use the same ordinary and masked splitting rules.
-/

namespace CriticalTensor.GapTransfers.Even24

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

namespace Tree_evenHead

private lemma p1 : M 1 6 4 0 8 0 0 1 0 0 0 := P (by decide)
private lemma p2 : M 3 1 2 0 0 3 0 1 1 0 0 := Q (by decide)
private lemma p3 : M 3 1 2 0 0 3 0 1 1 1 0 := Q (by decide)
private lemma p4 : M 3 2 2 0 0 3 0 1 1 0 0 := J 3 0 0 p2 p3
private lemma p5 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma p6 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U p5) (U p5)
private lemma p7 : M 3 4 2 2 0 1 0 1 1 0 0 := J 1 0 2 p4 (N 1 1 2 0 (U (V (U p6))))
private lemma p8 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma p9 : M 3 6 2 2 0 1 3 1 1 0 0 := J 1 2 0 p7 (N 1 1 4 0 (U (V p8)))
private lemma p10 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
private lemma p11 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
private lemma p12 : Aug 2 2 6 2 0 4 0 := Y 4 1 1 (U p11) (U p11)
private lemma p13 : Aug 2 3 6 2 3 4 0 := Y 4 0 2 (U p10) p12
private lemma p14 : M 3 6 4 4 4 1 1 1 1 0 0 := K 1 2 2 p9 (N 1 1 0 2 (V (U p13)))
private lemma p15 : M 4 6 4 4 4 1 1 1 0 0 0 := I 4 0 4 p1 p14
private lemma p16 : M 1 2 4 0 4 0 0 1 0 6 0 := P (by decide)
private lemma p17 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma p18 : M 2 2 4 1 3 0 0 1 0 6 0 := I 3 0 1 p16 (N 1 1 6 0 p17)
private lemma p19 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma p20 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U p19) (U p19)
private lemma p21 : M 4 2 4 1 3 4 0 1 0 6 0 := I 3 1 0 p18 (N 1 2 6 0 p20)
private lemma p22 : M 4 8 4 5 7 0 1 1 0 0 0 := J 0 4 1 p15 p21

theorem result : Masked.Aug Masked.firstMask 4 8 4 5 7 0 1 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact p22

end Tree_evenHead

theorem evenHead : Masked.Aug Masked.firstMask 4 8 4 5 7 0 1 := Tree_evenHead.result

namespace Tree_evenTile

private lemma p1 : M 1 4 2 0 0 0 0 1 0 2 0 := P (by decide)
private lemma p2 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma p3 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p2) (V p2)
private lemma p4 : M 4 4 2 0 0 3 6 1 0 2 0 := I 0 0 0 p1 (N 1 1 2 0 (V (U p3)))
private lemma p5 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma p6 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma p7 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p6)) (V p2)
private lemma p8 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U p6)) p7
private lemma p9 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 (U p5) p8
private lemma p10 : M 4 4 4 0 3 5 6 1 0 2 0 := K 6 0 0 p4 (N 1 0 2 2 (U (V (U p9))))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 4 4 4 0 3 5 6 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact p10

end Tree_evenTile

theorem evenTile : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 4 4 4 0 3 5 6 := Tree_evenTile.result

namespace Tree_oddHead

private lemma p1 : M 1 4 10 0 16 0 0 1 0 0 0 := P (by decide)
private lemma p2 : M 1 4 2 0 2 0 2 1 1 0 0 := P (by decide)
private lemma p3 : M 2 1 2 0 0 2 0 1 2 0 0 := Q (by decide)
private lemma p4 : M 2 1 2 0 0 2 0 1 2 1 0 := Q (by decide)
private lemma p5 : M 2 2 2 0 0 2 0 1 2 0 0 := J 2 0 0 p3 p4
private lemma p6 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private lemma p7 : Aug 2 2 2 2 0 0 0 := X 0 1 1 p6 p6
private lemma p8 : M 2 4 2 2 0 0 0 1 2 0 0 := J 0 0 2 p5 (N 1 2 2 0 p7)
private lemma p9 : M 3 4 2 2 0 0 2 1 1 0 0 := I 0 0 2 p2 p8
private lemma p10 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma p11 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma p12 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma p13 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p11)) (V p12)
private lemma p14 : Aug 2 3 4 1 3 1 2 := Z 2 1 0 (V (U p10)) p13
private lemma p15 : M 3 4 4 3 1 2 1 1 1 0 0 := K 1 2 1 p9 (N 1 1 0 2 (V (U p14)))
private lemma p16 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
private lemma p17 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
private lemma p18 : Aug 2 2 6 0 0 6 2 := Y 6 0 0 (U p17) (U p17)
private lemma p19 : Aug 2 3 6 0 3 6 2 := Y 6 0 0 (U p16) p18
private lemma p20 : Aug 3 4 6 0 12 3 4 := Y 3 0 0 (U p19) (U p19)
private lemma p21 : M 3 4 10 3 13 5 1 1 1 0 0 := K 1 3 0 p15 (N 1 1 0 4 p20)
private lemma p22 : M 4 4 10 3 13 5 1 1 0 0 0 := I 13 0 3 p1 p21
private lemma p23 : M 1 2 4 0 4 0 0 1 0 4 0 := P (by decide)
private lemma p24 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma p25 : M 2 2 4 1 3 0 0 1 0 4 0 := I 3 0 1 p23 (N 1 1 4 0 p24)
private lemma p26 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma p27 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U p26) (U p26)
private lemma p28 : M 4 2 4 1 3 4 0 1 0 4 0 := I 3 1 0 p25 (N 1 2 4 0 p27)
private lemma p29 : M 1 4 3 0 4 0 0 1 0 6 0 := P (by decide)
private lemma p30 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
private lemma p31 : Aug 2 3 3 2 3 0 0 := X 3 1 1 p30 p30
private lemma p32 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U p31)) (V (U p31))
private lemma p33 : M 4 4 3 4 0 1 0 1 0 6 0 := I 0 0 4 p29 (N 1 1 6 0 (V p32))
private lemma p34 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
private lemma p35 : M 4 4 4 4 3 1 0 1 0 6 0 := K 0 4 0 p33 (N 1 0 6 3 (U (V (U p34))))
private lemma p36 : M 4 6 4 5 6 0 0 1 0 4 0 := J 0 1 4 p28 p35
private lemma p37 : Aug 1 6 6 0 24 0 2 := matrix_leaf (by decide)
private lemma p38 : Aug 1 2 3 0 6 0 0 := matrix_leaf (by decide)
private lemma p39 : Aug 2 2 3 0 0 6 0 := Y 6 0 0 (U p38) (U p38)
private lemma p40 : Aug 2 2 6 0 3 9 0 := Z 0 0 0 p12 p39
private lemma p41 : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U p17) (U p16)
private lemma p42 : Aug 2 4 6 0 15 3 1 := Y 3 0 0 (U p41) (U p40)
private lemma p43 : Aug 2 6 6 0 24 1 3 := Z 3 0 0 (V (U p40)) (V p42)
private lemma p44 : Aug 3 6 6 0 24 3 3 := X 24 0 0 p37 (V p43)
private lemma p45 : Aug 4 6 6 0 24 3 5 := X 24 0 0 p37 p44
private lemma p46 : M 4 6 10 5 30 3 0 1 0 4 0 := K 0 5 0 p36 (N 1 0 4 4 p45)
private lemma p47 : M 4 10 10 8 43 0 1 1 0 0 0 := J 0 3 5 p22 p46

theorem result : Masked.Aug Masked.firstMask 4 10 10 8 43 0 1 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact p47

end Tree_oddHead

theorem oddHead : Masked.Aug Masked.firstMask 4 10 10 8 43 0 1 := Tree_oddHead.result

namespace Tree_oddTile

private lemma p1 : M 1 2 2 0 0 0 0 1 0 2 0 := P (by decide)
private lemma p2 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma p3 : M 2 2 2 0 0 0 2 1 0 2 0 := I 0 0 0 p1 (N 1 1 2 0 p2)
private lemma p4 : Aug 2 2 2 0 0 2 2 := X 0 0 0 p2 (V p2)
private lemma p5 : M 2 2 4 0 2 0 2 1 0 2 0 := K 2 0 0 p3 (N 1 0 2 2 (U p4))
private lemma p6 : M 1 2 4 0 4 0 0 1 0 4 0 := P (by decide)
private lemma p7 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma p8 : M 2 2 4 0 4 0 1 1 0 4 0 := I 4 0 0 p6 (N 1 1 4 0 p7)
private lemma p9 : M 2 4 4 0 6 0 3 1 0 2 0 := J 0 0 0 p5 p8
private lemma p10 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma p11 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma p12 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma p13 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p11)) (V p12)
private lemma p14 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U p11)) p13
private lemma p15 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 (U p10) p14
private lemma p16 : M 4 4 4 0 6 2 6 1 0 2 0 := I 6 0 0 p9 (N 1 2 2 0 p15)
private lemma p17 : Aug 2 2 3 0 0 3 2 := Y 3 0 0 (U p11) (U p11)
private lemma p18 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U p17) p17
private lemma p19 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
private lemma p20 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
private lemma p21 : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U p19) (U p20)
private lemma p22 : Aug 2 4 6 0 9 3 3 := Y 3 0 0 p18 (U p21)
private lemma p23 : Aug 4 4 6 0 6 9 6 := Y 9 0 0 (U p22) (U p22)
private lemma p24 : M 4 4 10 0 15 8 6 1 0 2 0 := K 6 0 0 p16 (N 1 0 2 4 (U p23))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 4 4 10 0 15 8 6 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact p24

end Tree_oddTile

theorem oddTile : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 4 4 10 0 15 8 6 := Tree_oddTile.result

namespace Tree_stripHead

private lemma p1 : M 2 8 1 0 6 0 2 1 0 0 2 := R (by decide)
private lemma p2 : M 1 8 3 0 15 0 1 1 0 0 3 := P (by decide)
private lemma p3 : Aug 1 3 8 1 14 0 0 := matrix_leaf (by decide)
private lemma p4 : M 2 8 3 1 14 0 1 1 0 0 3 := I 14 0 1 p2 (N 1 1 0 3 (V p3))
private lemma p5 : M 2 8 4 1 20 0 1 1 0 0 2 := K 1 0 1 p1 p4
private lemma p6 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
private lemma p7 : Aug 1 3 8 0 15 3 0 := matrix_leaf (by decide)
private lemma p8 : Aug 2 3 8 1 14 3 0 := X 14 1 0 p3 p7
private lemma p9 : Aug 2 4 8 1 20 3 0 := Y 3 0 1 (U p6) p8
private lemma p10 : M 4 8 4 2 19 0 4 1 0 0 2 := I 19 1 1 p5 (N 1 2 0 2 (V p9))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 4 8 4 2 19 0 4 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact p10

end Tree_stripHead

theorem stripHead : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 4 8 4 2 19 0 4 := Tree_stripHead.result

namespace Tree_stripTile

private lemma p1 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma p2 : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
private lemma p3 : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
private lemma p4 : Aug 2 3 4 0 0 4 3 := X 0 0 0 p2 p3
private lemma p5 : Aug 2 4 4 0 2 3 4 := Z 4 0 0 (V (U p1)) (V p4)

theorem result : Aug 4 2 4 0 4 2 3 := (U (V p5))

end Tree_stripTile

theorem stripTile : Aug 4 2 4 0 4 2 3 := Tree_stripTile.result

end CriticalTensor.GapTransfers.Even24

/- # Four-row square cores at deficit 24

Start with four columns for even k and ten columns for odd k. Repeated
four-row extensions reach the middle dimension 2k. Each additional
four-column strip then costs two ordinary points. The same strip works
for both parities because every added column lies past the masked corner.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace Even24

private theorem growHead {b c r x y g : ℕ} (hb : 2 ≤ b)
    (start : Masked.Aug Masked.firstMask 4 b c r x 0 g)
    (tile : Masked.Aug (fun i j l => Masked.firstMask i (2+j) l) 4 4 c 0 y r 6)
    (s : ℕ) : Masked.Aug Masked.firstMask 4 (b+4*s) c r (x+y*s) 0 (g+6*s) := by
  induction s with
  | zero => simpa using start
  | succ s ih =>
    have eq : (fun i j l => Masked.firstMask i (b+4*s+j) l) =
        (fun i j l => Masked.firstMask i (2+j) l) := by
      funext i j l
      simp [Masked.firstMask,show ¬b+4*s+j<2 by omega,show ¬2+j<2 by omega]
    have more := tile
    rw [← eq] at more
    have h := Masked.split_second (β:=0) (r₁:=r) (r₂:=0) ih
      (by simpa using more :
        Masked.Aug (fun i j l => Masked.firstMask i (b+4*s+j) l) 4 4 c 0 y (0+r) 6)
    simpa only [Nat.mul_succ,← Nat.add_assoc,Nat.add_zero] using h

private theorem strip {k : ℕ} (hk : 4 ≤ k) :
    Masked.Aug (fun i j l => Masked.firstMask i j (2+l))
      4 (2*k) 4 2 (4*k+3) 0 (3*k-8) := by
  induction k,hk using Nat.le_induction with
  | base => exact stripHead
  | succ k hk ih =>
    have h := Masked.split_second (β:=0) (r₁:=2) (r₂:=0) (b₂:=2) (α₂:=4) (γ₂:=3)
      ih (Masked.ordinary stripTile)
    rw [show 4*(k+1)+3=4*k+3+4 by omega,show 3*(k+1)-8=3*k-8+3 by omega,Nat.mul_succ]
    exact h

private theorem extend {k c r x g : ℕ} (hk : 5 ≤ k) (hc : 2 ≤ c)
    (start : Masked.Aug Masked.firstMask 4 (2*k) c r x 0 g)
    (balance : g+r=3*k-6) (j : ℕ) (fit : 2*j ≤ g) :
    Masked.Aug Masked.firstMask 4 (2*k) (c+4*j) (r+2*j) (x+(4*k+3)*j) 0 (g-2*j) := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    let z := g-2*(j+1)
    have left := ih (by omega)
    rw [show g-2*j=z+2 by dsimp [z]; omega] at left
    have right : Masked.Aug (fun i u n => Masked.firstMask i u (c+4*j+n))
        4 (2*k) 4 2 (4*k+3) 0 (z+(r+2*j)) := by
      have eq : (fun i u n => Masked.firstMask i u (c+4*j+n)) =
          (fun i u n => Masked.firstMask i u (2+n)) := by
        funext i u n
        by_cases low : u<2
        · have l : (u == c+4*j+n) = false :=
            Bool.eq_false_iff.mpr (by intro bad; have := beq_iff_eq.mp bad; omega)
          have s : (u == 2+n) = false :=
            Bool.eq_false_iff.mpr (by intro bad; have := beq_iff_eq.mp bad; omega)
          simp [Masked.firstMask,low,l,s]
        · simp [Masked.firstMask,low,show ¬c+4*j+n<2 by omega,show ¬2+n<2 by omega]
      rw [eq,show z+(r+2*j)=3*k-8 by dsimp [z]; omega]
      exact strip (by omega)
    have h := Masked.split_third (γ:=z) (r₁:=r+2*j) (r₂:=2) left right
    rw [Nat.mul_succ (4*k+3) j,show c+4*(j+1)=c+4*j+4 by omega,
      show r+2*(j+1)=r+2*j+2 by omega,← Nat.add_assoc x]
    exact h

private theorem finish {k c r x g : ℕ} (hk : 5 ≤ k)
    (start : Masked.Aug Masked.firstMask 4 (2*k) c r x 0 g)
    (j : ℕ) (hc : 2 ≤ c) (width : c+4*j=2*k) (samples : r+2*j=k+3)
    (balance : g+r=3*k-6) (price : x+(4*k+3)*j+k+2=2*k*k) : EvenFourCore k := by
  have h := extend hk hc start balance j (by omega)
  rw [width,samples,show x+(4*k+3)*j=2*k*k-k-2 by omega,show g-2*j=2*k-9 by omega] at h
  exact h

theorem square {k : ℕ} (hk : 5 ≤ k) : EvenFourCore k := by
  let s := (k-4)/2
  have cases : k=4+2*s ∨ k=5+2*s := by dsimp [s]; omega
  rcases cases with h|h
  · have start := growHead (by decide) evenHead evenTile s
    rw [show 8+4*s=2*k by omega] at start
    exact finish hk start (1+s) (by decide) (by omega) (by omega) (by omega) (by rw [h]; ring)
  · have start := growHead (by decide) oddHead oddTile s
    rw [show 10+4*s=2*k by omega] at start
    exact finish hk start s (by decide) (by omega) (by omega) (by omega) (by rw [h]; ring)

end Even24

theorem even_four {k : ℕ} (hk : 5 ≤ k) : EvenFourCore k := Even24.square hk

end CriticalTensor.GapTransfers

/- # Fixed seeds for the five-row interpolation problem -/

namespace CriticalTensor.GapTransfers.Five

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

namespace Treeseed_end3
private lemma n1 : M 2 6 1 0 4 0 2 1 0 0 2 := R (by decide)
private lemma n2 : M 2 6 1 0 4 0 2 1 0 0 3 := R (by decide)
private lemma n3 : M 2 6 1 0 4 0 2 1 0 0 4 := R (by decide)
private lemma n4 : M 1 6 2 0 6 0 1 1 0 0 5 := P (by decide)
private lemma n5 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
private lemma n6 : M 2 6 2 1 5 0 1 1 0 0 5 := I 5 0 1 n4 (N 1 1 0 5 (V n5))
private lemma n7 : M 2 6 3 1 9 0 1 1 0 0 4 := K 1 0 1 n3 n6
private lemma n8 : M 2 6 4 1 13 0 1 1 0 0 3 := K 1 0 1 n2 n7
private lemma n9 : M 2 6 5 1 17 0 1 1 0 0 2 := K 1 0 1 n1 n8
private lemma n10 : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
private lemma n11 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
private lemma n12 : Aug 2 3 5 2 7 0 0 := X 7 1 1 n11 n11
private lemma n13 : Aug 3 3 5 2 2 7 0 := Y 7 0 2 (U n10) (U n12)
private lemma n14 : Aug 3 5 6 4 14 0 0 := Z 0 2 2 (V (U n13)) (V (U n13))
private lemma n15 : M 5 6 5 5 13 0 1 1 0 0 2 := I 13 1 4 n9 (N 1 2 0 2 (V n14))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 5 6 5 5 13 0 1 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n15

end Treeseed_end3

theorem seed_end3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 5 6 5 5 13 0 1 := Treeseed_end3.result

namespace Treeseed_start5
private lemma n1 : M 1 3 3 0 1 0 0 1 0 0 0 := P (by decide)
private lemma n2 : M 4 1 3 0 1 4 0 1 1 0 0 := Q (by decide)
private lemma n3 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n4 : M 4 2 1 0 0 0 4 1 1 1 1 := R (by decide)
private lemma n5 : M 4 2 2 0 0 2 4 1 1 1 1 := K 4 0 0 n4 (N 1 1 1 2 (U (V (U n3))))
private lemma n6 : M 4 2 3 0 0 4 4 1 1 1 0 := K 4 0 0 (N 1 1 1 0 (U (V (U n3)))) n5
private lemma n7 : M 4 3 3 0 1 4 4 1 1 0 0 := J 4 0 0 n2 n6
private lemma n8 : M 5 3 3 0 1 4 4 1 0 0 0 := I 1 0 0 n1 n7
private lemma n9 : M 5 1 3 0 0 4 3 1 0 3 0 := Q (by decide)
private lemma n10 : M 5 4 3 0 1 4 7 1 0 0 0 := J 4 0 0 n8 n9
private lemma n11 : M 1 4 2 0 4 0 0 1 0 0 3 := P (by decide)
private lemma n12 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma n13 : M 2 4 2 1 3 0 0 1 0 0 3 := I 3 0 1 n11 (N 1 1 0 3 (V n12))
private lemma n14 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
private lemma n15 : Aug 2 3 4 0 6 4 0 := X 6 0 0 n14 n14
private lemma n16 : M 5 4 2 1 3 0 6 1 0 0 3 := I 3 1 0 n13 (N 1 2 0 3 (V (U n15)))
private lemma n17 : M 5 4 5 1 4 4 6 1 0 0 0 := K 6 0 1 n10 n16
private lemma n18 : M 1 4 2 0 4 0 0 1 0 0 5 := P (by decide)
private lemma n19 : M 2 4 2 1 3 0 0 1 0 0 5 := I 3 0 1 n18 (N 1 1 0 5 (V n12))
private lemma n20 : M 5 4 2 1 3 0 6 1 0 0 5 := I 3 1 0 n19 (N 1 2 0 5 (V (U n15)))
private lemma n21 : M 5 4 7 2 7 4 5 1 0 0 0 := K 5 1 1 n17 n20
private lemma n22 : M 1 2 6 0 6 1 0 1 0 4 0 := P (by decide)
private lemma n23 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
private lemma n24 : M 2 2 6 0 6 1 1 1 0 4 0 := I 6 0 0 n22 (N 1 1 4 0 n23)
private lemma n25 : M 1 4 6 0 16 0 0 1 0 6 0 := P (by decide)
private lemma n26 : Aug 1 4 6 1 15 0 0 := matrix_leaf (by decide)
private lemma n27 : M 2 4 6 1 15 0 0 1 0 6 0 := I 15 0 1 n25 (N 1 1 6 0 n26)
private lemma n28 : M 2 6 6 1 21 0 1 1 0 4 0 := J 0 0 1 n24 n27
private lemma n29 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
private lemma n30 : M 2 6 7 1 26 0 1 1 0 4 0 := K 1 1 0 n28 (N 1 0 4 6 (V (U n29)))
private lemma n31 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n32 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma n33 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U n32) (U n32)
private lemma n34 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U n32) n33
private lemma n35 : Aug 2 3 4 3 0 1 0 := Z 0 0 3 (V (U n31)) n34
private lemma n36 : Aug 2 3 5 3 0 2 0 := Z 0 0 3 (V (U n31)) n35
private lemma n37 : Aug 2 3 6 3 0 3 0 := Z 0 0 3 (V (U n31)) n36
private lemma n38 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
private lemma n39 : Aug 2 2 6 0 0 6 2 := Y 6 0 0 (U n23) (U n23)
private lemma n40 : Aug 2 3 6 0 3 6 2 := Y 6 0 0 (U n38) n39
private lemma n41 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
private lemma n42 : Aug 1 3 5 0 15 0 0 := matrix_leaf (by decide)
private lemma n43 : Aug 2 3 5 0 15 0 0 := X 15 0 0 n42 n42
private lemma n44 : Aug 3 3 5 0 0 15 0 := Y 15 0 0 (U n42) (U n43)
private lemma n45 : Aug 3 3 6 0 3 15 0 := Z 0 0 0 (U (V (U n41))) n44
private lemma n46 : Aug 3 5 6 0 21 3 2 := Y 3 0 0 (U n40) (U n45)
private lemma n47 : Aug 3 6 7 3 24 2 0 := Z 0 3 0 (V (U n37)) (V n46)
private lemma n48 : M 5 6 7 4 23 2 1 1 0 4 0 := I 23 1 3 n30 (N 1 2 4 0 n47)
private lemma n49 : M 5 10 7 6 30 0 6 1 0 0 0 := J 0 2 4 n21 n48
private lemma n50 : M 1 10 2 0 8 0 4 1 0 0 7 := P (by decide)
private lemma n51 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private lemma n52 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n53 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U n51) (U n52)
private lemma n54 : Aug 2 2 3 0 0 3 2 := Y 3 0 0 (U n31) (U n31)
private lemma n55 : Aug 2 2 5 1 1 3 1 := Z 1 1 0 (U n53) n54
private lemma n56 : Aug 2 4 5 2 2 2 2 := Y 2 1 1 n55 n55
private lemma n57 : Aug 2 4 10 4 4 4 0 := Z 0 2 2 n56 n56
private lemma n58 : M 5 10 2 4 4 0 8 1 0 0 7 := I 4 0 4 n50 (N 1 1 0 7 (V (U n57)))
private lemma n59 : M 5 10 9 10 34 0 2 1 0 0 0 := K 2 6 4 n49 n58

theorem result : Masked.Aug Masked.firstMask 5 10 9 10 34 0 2 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n59

end Treeseed_start5

theorem seed_start5 : Masked.Aug Masked.firstMask 5 10 9 10 34 0 2 := Treeseed_start5.result

namespace Treeseed_tile5
private lemma n1 : M 1 4 3 0 4 0 0 1 0 2 0 := P (by decide)
private lemma n2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n3 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n4 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n3 (V n3)
private lemma n5 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U n2))) n4
private lemma n6 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U n5)) (V (U n5))
private lemma n7 : M 3 4 3 0 4 1 4 1 0 2 0 := I 4 0 0 n1 (N 1 1 2 0 (V n6))
private lemma n8 : M 3 1 3 0 0 1 2 1 0 6 0 := Q (by decide)
private lemma n9 : M 1 5 3 0 5 0 0 1 0 7 0 := P (by decide)
private lemma n10 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n11 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n12 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n4)) n11
private lemma n13 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n10) n12
private lemma n14 : M 3 5 3 0 5 1 5 1 0 7 0 := I 5 0 0 n9 (N 1 1 7 0 (V n13))
private lemma n15 : M 3 6 3 0 5 1 7 1 0 6 0 := J 1 0 0 n8 n14
private lemma n16 : M 3 10 3 0 9 1 11 1 0 2 0 := J 1 0 0 n7 n15
private lemma n17 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n18 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n11) (V n11)
private lemma n19 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V n11) n18
private lemma n20 : Aug 2 3 7 0 9 1 3 := Z 3 0 0 (V (U n17)) n19
private lemma n21 : Aug 2 3 8 0 9 2 3 := Z 3 0 0 (V (U n17)) n20
private lemma n22 : Aug 2 3 9 0 9 3 3 := Z 3 0 0 (V (U n17)) n21
private lemma n23 : Aug 2 3 10 0 9 4 3 := Z 3 0 0 (V (U n17)) n22
private lemma n24 : M 5 10 3 0 9 4 15 1 0 2 0 := I 9 0 0 n16 (N 1 3 2 0 (V n23))
private lemma n25 : Aug 1 3 10 0 15 5 0 := matrix_leaf (by decide)
private lemma n26 : Aug 1 4 10 0 10 0 3 := matrix_leaf (by decide)
private lemma n27 : Aug 1 2 5 0 10 0 0 := matrix_leaf (by decide)
private lemma n28 : Aug 2 2 5 0 0 10 0 := Y 10 0 0 (U n27) (U n27)
private lemma n29 : Aug 2 2 10 0 5 15 0 := Z 0 0 0 n12 n28
private lemma n30 : Aug 2 4 10 0 10 15 0 := Y 15 0 0 n29 n29
private lemma n31 : Aug 3 4 10 0 10 15 3 := X 10 0 0 n26 n30
private lemma n32 : Aug 3 5 10 0 15 15 3 := Y 15 0 0 (U n25) n31
private lemma n33 : Aug 5 6 10 0 30 15 6 := Y 15 0 0 (U n32) (U n32)
private lemma n34 : M 5 10 9 0 39 10 15 1 0 2 0 := K 15 0 0 n24 (N 1 0 2 3 (V n33))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 9 0 39 10 15 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n34

end Treeseed_tile5

theorem seed_tile5 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 9 0 39 10 15 := Treeseed_tile5.result

namespace Treeseed_start6
private lemma n1 : M 1 5 4 0 6 0 0 1 0 0 0 := P (by decide)
private lemma n2 : M 1 2 4 0 2 2 0 1 1 0 0 := P (by decide)
private lemma n3 : M 3 2 1 0 0 0 3 1 2 0 0 := R (by decide)
private lemma n4 : M 3 2 1 0 0 0 3 1 2 0 1 := R (by decide)
private lemma n5 : M 3 2 2 0 0 0 3 1 2 0 0 := K 3 0 0 n3 n4
private lemma n6 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma n7 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U n6) (U n6)
private lemma n8 : M 3 2 4 2 0 0 1 1 2 0 0 := K 1 0 2 n5 (N 1 2 0 2 (U (V n7)))
private lemma n9 : M 4 2 4 2 0 2 1 1 1 0 0 := I 0 0 2 n2 n8
private lemma n10 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma n11 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n12 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n11 (V n11)
private lemma n13 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 n12 (U n12)
private lemma n14 : Aug 2 3 4 0 5 2 2 := Y 2 0 0 (U n10) n13
private lemma n15 : Aug 3 4 4 0 4 4 5 := Z 5 0 0 (V (U n14)) (V (U n14))
private lemma n16 : M 4 5 4 2 4 2 6 1 1 0 0 := J 2 2 0 n9 (N 1 1 2 0 (U n15))
private lemma n17 : M 5 5 4 2 4 2 6 1 0 0 0 := I 4 0 2 n1 n16
private lemma n18 : M 3 5 1 0 3 0 4 1 0 0 4 := R (by decide)
private lemma n19 : M 1 4 2 0 4 0 0 1 0 0 5 := P (by decide)
private lemma n20 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma n21 : M 2 4 2 1 3 0 0 1 0 0 5 := I 3 0 1 n19 (N 1 1 0 5 (V n20))
private lemma n22 : M 1 4 4 0 4 0 1 1 0 0 7 := P (by decide)
private lemma n23 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
private lemma n24 : M 2 4 4 0 4 3 1 1 0 0 7 := I 4 0 0 n22 (N 1 1 0 7 (V n23))
private lemma n25 : M 2 4 6 1 7 3 0 1 0 0 5 := K 0 1 0 n21 n24
private lemma n26 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
private lemma n27 : M 2 5 6 1 11 3 0 1 0 0 5 := J 3 1 0 n25 (N 1 0 4 5 (U n26))
private lemma n28 : Aug 1 5 6 0 12 0 3 := matrix_leaf (by decide)
private lemma n29 : M 3 5 6 1 11 3 3 1 0 0 5 := I 11 1 0 n27 (N 1 2 0 5 n28)
private lemma n30 : M 3 5 7 1 14 3 3 1 0 0 4 := K 3 0 1 n18 n29
private lemma n31 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
private lemma n32 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n33 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private lemma n34 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U n33) (U n32)
private lemma n35 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U n32)) (U n34)
private lemma n36 : Aug 2 2 6 2 2 2 0 := Z 0 1 1 n35 n35
private lemma n37 : Aug 2 2 7 2 2 3 0 := Z 0 0 2 (V (U n32)) n36
private lemma n38 : Aug 2 4 7 4 6 0 0 := Y 0 2 2 (U n37) (U n37)
private lemma n39 : Aug 2 5 7 4 11 0 0 := Y 0 0 4 (U n31) n38
private lemma n40 : M 5 5 7 5 10 3 3 1 0 0 4 := I 10 1 4 n30 (N 1 3 0 4 n39)
private lemma n41 : M 5 5 11 7 14 5 1 1 0 0 0 := K 1 2 5 n17 n40
private lemma n42 : M 2 1 4 0 2 2 0 1 0 5 0 := Q (by decide)
private lemma n43 : M 2 1 4 0 2 2 0 1 0 6 0 := Q (by decide)
private lemma n44 : M 2 1 4 0 2 2 0 1 0 7 0 := Q (by decide)
private lemma n45 : M 2 1 4 0 0 2 1 1 0 8 0 := Q (by decide)
private lemma n46 : M 2 1 4 0 2 2 0 1 0 9 0 := Q (by decide)
private lemma n47 : M 2 1 4 0 0 2 1 1 0 10 0 := Q (by decide)
private lemma n48 : M 2 1 4 0 2 2 0 1 0 11 0 := Q (by decide)
private lemma n49 : M 2 2 4 0 2 2 1 1 0 10 0 := J 2 0 0 n47 n48
private lemma n50 : M 2 3 4 0 4 2 1 1 0 9 0 := J 2 0 0 n46 n49
private lemma n51 : M 2 4 4 0 4 2 2 1 0 8 0 := J 2 0 0 n45 n50
private lemma n52 : M 2 5 4 0 6 2 2 1 0 7 0 := J 2 0 0 n44 n51
private lemma n53 : M 2 6 4 0 8 2 2 1 0 6 0 := J 2 0 0 n43 n52
private lemma n54 : M 2 7 4 0 10 2 2 1 0 5 0 := J 2 0 0 n42 n53
private lemma n55 : Aug 1 2 7 0 2 6 0 := matrix_leaf (by decide)
private lemma n56 : M 2 7 5 0 16 2 2 1 0 5 0 := K 2 0 0 n54 (N 1 0 5 4 (V (U n55)))
private lemma n57 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
private lemma n58 : Aug 2 3 5 0 6 6 0 := X 6 0 0 n57 n57
private lemma n59 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n60 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n61 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n12)) n60
private lemma n62 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n59) n61
private lemma n63 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
private lemma n64 : Aug 2 3 3 2 3 0 0 := X 3 1 1 n63 n63
private lemma n65 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U n64)) (V (U n64))
private lemma n66 : Aug 3 3 5 5 0 0 0 := Z 0 1 4 (V (U n63)) n65
private lemma n67 : Aug 3 5 5 5 5 0 1 := Y 0 0 5 (U n62) n66
private lemma n68 : Aug 3 5 7 5 11 0 1 := Z 1 0 5 (V (U n58)) n67
private lemma n69 : M 5 7 5 5 11 3 2 1 0 5 0 := I 11 0 5 n56 (N 1 2 5 0 (V n68))
private lemma n70 : Aug 1 6 7 0 28 0 2 := matrix_leaf (by decide)
private lemma n71 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
private lemma n72 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
private lemma n73 : Aug 2 3 3 0 0 3 3 := X 0 0 0 (V n72) n72
private lemma n74 : Aug 3 3 3 0 0 3 6 := X 0 0 0 n72 n73
private lemma n75 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (U (V (U n71))) n74
private lemma n76 : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V n75) (V n75)
private lemma n77 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma n78 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n79 : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U n77) (U n78)
private lemma n80 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
private lemma n81 : Aug 2 4 4 0 12 0 2 := X 12 0 0 n80 n80
private lemma n82 : Aug 2 4 6 0 16 1 2 := Z 2 0 0 (V (U n79)) n81
private lemma n83 : Aug 4 4 6 0 2 16 4 := Y 16 0 0 (U n82) (U n82)
private lemma n84 : Aug 4 6 7 0 28 7 2 := Z 2 0 0 (V (U n76)) (V (U n83))
private lemma n85 : Aug 5 6 7 0 28 7 4 := X 28 0 0 n70 n84
private lemma n86 : M 5 7 11 5 39 7 2 1 0 5 0 := K 2 5 0 n69 (N 1 0 5 5 (V n85))
private lemma n87 : M 5 12 11 12 53 0 3 1 0 0 0 := J 0 7 5 n41 n86

theorem result : Masked.Aug Masked.firstMask 5 12 11 12 53 0 3 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n87

end Treeseed_start6

theorem seed_start6 : Masked.Aug Masked.firstMask 5 12 11 12 53 0 3 := Treeseed_start6.result

namespace Treeseed_tile6
private lemma n1 : M 1 10 2 0 0 0 0 1 0 2 0 := P (by decide)
private lemma n2 : Aug 1 2 10 0 0 0 2 := matrix_leaf (by decide)
private lemma n3 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n4 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n3) (V n3)
private lemma n5 : Aug 2 3 8 0 12 0 3 := Z 3 0 0 n4 n4
private lemma n6 : Aug 2 3 10 0 15 0 3 := Z 3 0 0 (V n3) n5
private lemma n7 : Aug 2 4 10 0 15 0 5 := Y 0 0 0 (U n2) n6
private lemma n8 : M 5 10 2 0 0 5 15 1 0 2 0 := I 0 0 0 n1 (N 1 1 2 0 (V (U n7)))
private lemma n9 : Aug 1 5 10 0 15 7 0 := matrix_leaf (by decide)
private lemma n10 : Aug 2 5 10 0 15 14 0 := X 15 0 0 n9 n9
private lemma n11 : M 5 10 4 0 14 5 15 1 0 2 0 := K 15 0 0 n8 (N 1 0 2 2 (V (U n10)))
private lemma n12 : Aug 1 7 10 0 35 5 0 := matrix_leaf (by decide)
private lemma n13 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n14 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U n13) (U n13)
private lemma n15 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 n3 n14
private lemma n16 : Aug 2 4 7 0 14 7 0 := Y 7 0 0 n15 n15
private lemma n17 : Aug 2 7 8 0 28 0 7 := Z 7 0 0 (V n16) (V n16)
private lemma n18 : Aug 2 7 10 0 35 0 7 := Z 7 0 0 (V n15) n17
private lemma n19 : Aug 3 7 10 0 35 5 7 := X 35 0 0 n12 n18
private lemma n20 : Aug 4 7 10 0 35 10 7 := X 35 0 0 n12 n19
private lemma n21 : Aug 5 7 10 0 35 15 7 := X 35 0 0 n12 n20
private lemma n22 : M 5 10 11 0 49 12 15 1 0 2 0 := K 15 0 0 n11 (N 1 0 2 4 (V n21))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 11 0 49 12 15 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n22

end Treeseed_tile6

theorem seed_tile6 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 11 0 49 12 15 := Treeseed_tile6.result

namespace Treeseed_start7
private lemma n1 : M 1 14 4 0 24 0 0 1 0 0 0 := P (by decide)
private lemma n2 : M 2 2 1 0 0 0 2 1 1 0 0 := R (by decide)
private lemma n3 : M 2 2 1 0 0 0 2 1 1 0 1 := R (by decide)
private lemma n4 : M 2 2 2 0 0 0 2 1 1 0 0 := K 2 0 0 n2 n3
private lemma n5 : M 2 1 2 0 0 2 0 1 3 0 0 := Q (by decide)
private lemma n6 : M 2 1 2 0 0 2 0 1 3 1 0 := Q (by decide)
private lemma n7 : M 2 2 2 0 0 2 0 1 3 0 0 := J 2 0 0 n5 n6
private lemma n8 : M 4 2 2 0 0 2 2 1 1 0 0 := I 0 0 0 n4 n7
private lemma n9 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n10 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n9 (V n9)
private lemma n11 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 n10 (U n10)
private lemma n12 : M 4 2 4 0 2 4 2 1 1 0 0 := K 2 0 0 n8 (N 1 1 0 2 (U (V n11)))
private lemma n13 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n14 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n15 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n10)) n14
private lemma n16 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n13) n15
private lemma n17 : Aug 2 4 5 0 5 5 2 := Y 5 0 0 (U n13) n16
private lemma n18 : Aug 4 4 5 0 5 10 4 := X 5 0 0 n17 n17
private lemma n19 : M 4 7 4 0 12 4 7 1 1 0 0 := J 4 0 0 n12 (N 1 1 2 0 (V (U n18)))
private lemma n20 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
private lemma n21 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma n22 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U n21) (U n21)
private lemma n23 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma n24 : Aug 2 2 4 0 0 4 2 := Y 4 0 0 (U n23) (U n23)
private lemma n25 : Aug 2 2 7 2 1 4 0 := Z 0 2 0 (U n22) n24
private lemma n26 : Aug 2 3 7 2 5 4 0 := Y 4 0 2 (U n20) n25
private lemma n27 : Aug 2 4 7 2 9 4 0 := Y 4 0 2 (U n20) n26
private lemma n28 : Aug 4 4 7 4 7 8 0 := X 7 2 2 n27 n27
private lemma n29 : M 4 14 4 4 20 0 14 1 1 0 0 := J 0 0 4 n19 (N 1 1 7 0 (V (U n28)))
private lemma n30 : M 5 14 4 4 20 0 14 1 0 0 0 := I 20 0 4 n1 n29
private lemma n31 : M 5 14 1 0 10 0 18 1 0 0 4 := R (by decide)
private lemma n32 : M 5 14 5 4 30 0 14 1 0 0 0 := K 14 4 0 n30 n31
private lemma n33 : M 5 14 1 0 10 0 18 1 0 0 5 := R (by decide)
private lemma n34 : M 5 14 6 4 40 0 14 1 0 0 0 := K 14 4 0 n32 n33
private lemma n35 : M 5 14 1 0 10 0 18 1 0 0 6 := R (by decide)
private lemma n36 : M 5 14 7 4 50 0 14 1 0 0 0 := K 14 4 0 n34 n35
private lemma n37 : M 1 6 2 0 0 0 4 1 0 0 7 := P (by decide)
private lemma n38 : Aug 1 2 6 0 0 0 2 := matrix_leaf (by decide)
private lemma n39 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n14) (V n14)
private lemma n40 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V n14) n39
private lemma n41 : Aug 2 4 6 0 9 0 5 := Y 0 0 0 (U n38) n40
private lemma n42 : M 5 6 2 0 0 5 13 1 0 0 7 := I 0 0 0 n37 (N 1 1 0 7 (V (U n41)))
private lemma n43 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
private lemma n44 : Aug 2 2 5 2 0 3 0 := Y 3 1 1 (U n43) (U n43)
private lemma n45 : Aug 2 4 5 4 0 1 0 := Y 1 2 2 n44 n44
private lemma n46 : Aug 2 5 5 5 0 0 0 := Y 0 1 4 (U n43) n45
private lemma n47 : Aug 2 5 6 5 0 1 0 := Z 0 0 5 (V (U n13)) n46
private lemma n48 : Aug 2 5 7 5 0 2 0 := Z 0 0 5 (V (U n13)) n47
private lemma n49 : Aug 2 5 8 5 0 3 0 := Z 0 0 5 (V (U n13)) n48
private lemma n50 : M 5 14 2 5 3 0 13 1 0 0 7 := J 0 0 5 n42 (N 1 0 6 7 (V (U n49)))
private lemma n51 : M 5 14 9 9 53 0 9 1 0 0 0 := K 9 4 5 n36 n50
private lemma n52 : M 5 14 1 0 10 0 18 1 0 0 9 := R (by decide)
private lemma n53 : M 5 14 10 9 63 0 9 1 0 0 0 := K 9 9 0 n51 n52
private lemma n54 : M 1 3 3 0 3 0 0 1 0 0 10 := P (by decide)
private lemma n55 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
private lemma n56 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n57 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U n56)) (V n14)
private lemma n58 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U n56)) n57
private lemma n59 : Aug 3 3 4 0 3 5 3 := X 3 0 0 n55 n58
private lemma n60 : M 5 3 3 0 3 5 3 1 0 0 10 := I 3 0 0 n54 (N 1 1 0 10 (U (V (U n59))))
private lemma n61 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
private lemma n62 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
private lemma n63 : Aug 2 3 3 2 3 0 0 := X 3 1 1 n62 n62
private lemma n64 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U n63)) (V (U n63))
private lemma n65 : Aug 3 3 5 5 0 0 0 := Z 0 1 4 (V (U n62)) n64
private lemma n66 : Aug 3 4 5 5 0 0 2 := Y 0 0 5 (U n61) n65
private lemma n67 : M 5 7 3 5 5 0 3 1 0 0 10 := J 0 0 5 n60 (N 1 0 3 10 (U (V (U n66))))
private lemma n68 : Aug 1 5 7 0 10 5 0 := matrix_leaf (by decide)
private lemma n69 : Aug 2 5 6 0 10 2 5 := Z 5 0 0 (V n16) (V n16)
private lemma n70 : Aug 2 5 7 0 10 3 5 := Z 5 0 0 (V (U n13)) n69
private lemma n71 : Aug 3 5 7 0 10 8 5 := X 10 0 0 n68 n70
private lemma n72 : M 5 14 3 5 13 0 13 1 0 0 10 := J 0 5 0 n67 (N 1 0 7 10 (V (U n71)))
private lemma n73 : M 5 14 13 14 76 0 4 1 0 0 0 := K 4 9 5 n53 n72

theorem result : Masked.Aug Masked.firstMask 5 14 13 14 76 0 4 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n73

end Treeseed_start7

theorem seed_start7 : Masked.Aug Masked.firstMask 5 14 13 14 76 0 4 := Treeseed_start7.result

namespace Treeseed_tile7
private lemma n1 : M 1 4 3 0 4 0 0 1 0 2 0 := P (by decide)
private lemma n2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n3 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n4 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n3 (V n3)
private lemma n5 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U n2))) n4
private lemma n6 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U n5)) (V (U n5))
private lemma n7 : M 3 4 3 0 4 1 4 1 0 2 0 := I 4 0 0 n1 (N 1 1 2 0 (V n6))
private lemma n8 : M 3 1 3 0 0 1 2 1 0 6 0 := Q (by decide)
private lemma n9 : M 1 5 3 0 5 0 0 1 0 7 0 := P (by decide)
private lemma n10 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n11 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n12 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n4)) n11
private lemma n13 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n10) n12
private lemma n14 : M 3 5 3 0 5 1 5 1 0 7 0 := I 5 0 0 n9 (N 1 1 7 0 (V n13))
private lemma n15 : M 3 6 3 0 5 1 7 1 0 6 0 := J 1 0 0 n8 n14
private lemma n16 : M 3 10 3 0 9 1 11 1 0 2 0 := J 1 0 0 n7 n15
private lemma n17 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n18 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n11) (V n11)
private lemma n19 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V n11) n18
private lemma n20 : Aug 2 3 7 0 9 1 3 := Z 3 0 0 (V (U n17)) n19
private lemma n21 : Aug 2 3 8 0 9 2 3 := Z 3 0 0 (V (U n17)) n20
private lemma n22 : Aug 2 3 9 0 9 3 3 := Z 3 0 0 (V (U n17)) n21
private lemma n23 : Aug 2 3 10 0 9 4 3 := Z 3 0 0 (V (U n17)) n22
private lemma n24 : M 5 10 3 0 9 4 15 1 0 2 0 := I 9 0 0 n16 (N 1 3 2 0 (V n23))
private lemma n25 : Aug 1 5 10 0 15 7 0 := matrix_leaf (by decide)
private lemma n26 : Aug 2 5 10 0 15 14 0 := X 15 0 0 n25 n25
private lemma n27 : M 5 10 5 0 23 4 15 1 0 2 0 := K 15 0 0 n24 (N 1 0 2 3 (V (U n26)))
private lemma n28 : Aug 2 4 5 0 10 5 0 := Y 5 0 0 n12 n12
private lemma n29 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V n12) (V n28)
private lemma n30 : Aug 2 5 7 0 15 1 5 := Z 5 0 0 (V (U n10)) n29
private lemma n31 : Aug 2 5 8 0 15 2 5 := Z 5 0 0 (V (U n10)) n30
private lemma n32 : Aug 2 5 9 0 15 3 5 := Z 5 0 0 (V (U n10)) n31
private lemma n33 : Aug 2 5 10 0 15 4 5 := Z 5 0 0 (V (U n10)) n32
private lemma n34 : Aug 3 5 10 0 15 11 5 := X 15 0 0 n25 n33
private lemma n35 : Aug 4 5 10 0 15 18 5 := X 15 0 0 n25 n34
private lemma n36 : Aug 5 8 10 0 36 15 10 := Y 15 0 0 (U n35) (U n35)
private lemma n37 : M 5 10 13 0 59 14 15 1 0 2 0 := K 15 0 0 n27 (N 1 0 2 5 (V n36))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 13 0 59 14 15 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n37

end Treeseed_tile7

theorem seed_tile7 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 13 0 59 14 15 := Treeseed_tile7.result

namespace Treeseed_start8
private lemma n1 : M 1 3 4 0 2 0 0 1 0 0 0 := P (by decide)
private lemma n2 : M 2 1 2 0 0 2 0 1 1 0 0 := Q (by decide)
private lemma n3 : M 2 1 2 0 0 2 0 1 1 1 0 := Q (by decide)
private lemma n4 : M 2 2 2 0 0 2 0 1 1 0 0 := J 2 0 0 n2 n3
private lemma n5 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n6 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n5 (V n5)
private lemma n7 : M 2 2 4 0 2 4 0 1 1 0 0 := K 0 0 0 n4 (N 1 1 0 2 (V (U n6)))
private lemma n8 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma n9 : M 2 3 4 0 2 4 1 1 1 0 0 := J 4 0 0 n7 (N 1 1 2 0 (U n8))
private lemma n10 : M 3 3 4 0 2 4 1 1 0 0 0 := I 2 0 0 n1 n9
private lemma n11 : M 1 2 2 0 0 0 0 1 0 3 0 := P (by decide)
private lemma n12 : M 2 2 2 0 0 0 2 1 0 3 0 := I 0 0 0 n11 (N 1 1 3 0 n5)
private lemma n13 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n14 : M 2 2 3 0 1 0 2 1 0 3 0 := K 2 0 0 n12 (N 1 0 3 2 (U (V (U n13))))
private lemma n15 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private lemma n16 : M 2 2 4 1 1 0 1 1 0 3 0 := K 1 0 1 n14 (N 1 0 3 3 (V (U n15)))
private lemma n17 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma n18 : M 3 2 4 1 1 3 1 1 0 3 0 := I 1 1 0 n16 (N 1 2 3 0 n17)
private lemma n19 : M 3 5 4 1 3 3 2 1 0 0 0 := J 3 0 1 n10 n18
private lemma n20 : M 1 2 2 0 0 0 0 1 0 5 0 := P (by decide)
private lemma n21 : M 2 2 2 0 0 0 2 1 0 5 0 := I 0 0 0 n20 (N 1 1 5 0 n5)
private lemma n22 : M 2 2 3 0 1 0 2 1 0 5 0 := K 2 0 0 n21 (N 1 0 5 2 (U (V (U n13))))
private lemma n23 : M 2 2 4 1 1 0 1 1 0 5 0 := K 1 0 1 n22 (N 1 0 5 3 (V (U n15)))
private lemma n24 : M 3 2 4 1 1 3 1 1 0 5 0 := I 1 1 0 n23 (N 1 2 5 0 n17)
private lemma n25 : M 3 7 4 2 4 2 3 1 0 0 0 := J 2 1 1 n19 n24
private lemma n26 : M 1 2 4 0 4 0 0 1 0 7 0 := P (by decide)
private lemma n27 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n28 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U n27) (U n27)
private lemma n29 : M 3 2 4 0 4 4 0 1 0 7 0 := I 4 0 0 n26 (N 1 1 7 0 n28)
private lemma n30 : M 1 7 2 0 0 0 0 1 0 9 0 := P (by decide)
private lemma n31 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
private lemma n32 : Aug 2 2 7 0 0 7 2 := Y 7 0 0 (U n31) (U n31)
private lemma n33 : M 3 7 2 0 0 2 7 1 0 9 0 := I 0 0 0 n30 (N 1 1 9 0 (V n32))
private lemma n34 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
private lemma n35 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma n36 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U n35) (U n35)
private lemma n37 : Aug 2 2 4 0 0 4 2 := Y 4 0 0 (U n8) (U n8)
private lemma n38 : Aug 2 2 7 2 1 4 0 := Z 0 2 0 (U n36) n37
private lemma n39 : Aug 2 3 7 2 5 4 0 := Y 4 0 2 (U n34) n38
private lemma n40 : M 3 7 4 2 4 2 5 1 0 9 0 := K 5 0 2 n33 (N 1 0 9 2 (V (U n39)))
private lemma n41 : M 3 9 4 2 8 2 5 1 0 7 0 := J 2 0 2 n29 n40
private lemma n42 : M 3 16 4 4 12 0 8 1 0 0 0 := J 0 2 2 n25 n41
private lemma n43 : M 2 1 2 0 0 2 0 1 3 0 0 := Q (by decide)
private lemma n44 : M 2 1 2 0 0 2 0 1 3 1 0 := Q (by decide)
private lemma n45 : M 2 2 2 0 0 2 0 1 3 0 0 := J 2 0 0 n43 n44
private lemma n46 : M 2 2 4 0 2 4 0 1 3 0 0 := K 0 0 0 n45 (N 1 3 0 2 (V (U n6)))
private lemma n47 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n48 : Aug 2 2 3 0 0 3 2 := Y 3 0 0 (U n47) (U n47)
private lemma n49 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U n48) n48
private lemma n50 : Aug 2 4 6 0 6 3 4 := Y 3 0 0 n49 n49
private lemma n51 : M 2 8 4 0 8 4 3 1 3 0 0 := J 4 0 0 n46 (N 1 3 2 0 (V n50))
private lemma n52 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U n13))) n6
private lemma n53 : Aug 2 2 4 1 1 2 1 := Z 1 1 0 (V (U n15)) n52
private lemma n54 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 n53 n53
private lemma n55 : Aug 2 4 8 4 4 2 0 := Z 0 2 2 n54 n54
private lemma n56 : M 2 16 4 4 12 0 5 1 3 0 0 := J 0 0 4 n51 (N 1 3 8 0 (V n55))
private lemma n57 : M 5 16 4 8 8 0 13 1 0 0 0 := I 8 4 4 n42 n56
private lemma n58 : M 1 4 2 0 2 0 1 1 0 0 4 := P (by decide)
private lemma n59 : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U n8) (U n27)
private lemma n60 : Aug 1 2 4 0 6 1 0 := matrix_leaf (by decide)
private lemma n61 : Aug 2 2 4 0 2 6 0 := Y 6 0 0 (U n60) (U n60)
private lemma n62 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U n59)) (V (U n61))
private lemma n63 : M 5 4 2 0 2 1 11 1 0 0 4 := I 2 0 0 n58 (N 1 1 0 4 (U (V (U n62))))
private lemma n64 : M 1 4 2 0 2 0 1 1 0 0 6 := P (by decide)
private lemma n65 : M 5 4 2 0 2 1 11 1 0 0 6 := I 2 0 0 n64 (N 1 1 0 6 (U (V (U n62))))
private lemma n66 : M 1 4 2 0 2 0 1 1 0 0 8 := P (by decide)
private lemma n67 : M 5 4 2 0 2 1 11 1 0 0 8 := I 2 0 0 n66 (N 1 1 0 8 (U (V (U n62))))
private lemma n68 : M 1 2 5 0 0 0 0 1 0 0 10 := P (by decide)
private lemma n69 : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
private lemma n70 : Aug 2 4 5 0 5 0 6 := X 5 0 0 n69 n69
private lemma n71 : M 5 2 5 0 0 5 6 1 0 0 10 := I 0 0 0 n68 (N 1 1 0 10 (U n70))
private lemma n72 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n73 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n74 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n6)) n73
private lemma n75 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n72) n74
private lemma n76 : Aug 2 4 5 0 5 5 2 := Y 5 0 0 (U n72) n75
private lemma n77 : Aug 2 5 5 0 5 3 5 := Z 5 0 0 (V (U n72)) (V n76)
private lemma n78 : M 5 4 5 0 3 5 11 1 0 0 10 := J 5 0 0 n71 (N 1 0 2 10 (U n77))
private lemma n79 : M 5 4 7 0 5 6 11 1 0 0 8 := K 11 0 0 n67 n78
private lemma n80 : M 5 4 9 0 7 7 11 1 0 0 6 := K 11 0 0 n65 n79
private lemma n81 : M 5 4 11 0 9 8 11 1 0 0 4 := K 11 0 0 n63 n80
private lemma n82 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U n47)) (V n73)
private lemma n83 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U n47)) n82
private lemma n84 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V (U n47)) n83
private lemma n85 : Aug 3 4 5 0 6 3 6 := Y 3 0 0 (U n84) (U n84)
private lemma n86 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma n87 : Aug 2 2 4 1 2 3 0 := Y 3 1 0 (U n86) (U n27)
private lemma n88 : Aug 2 4 4 2 6 0 1 := Z 1 1 1 (V (U n87)) (V (U n87))
private lemma n89 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
private lemma n90 : Aug 2 4 4 0 12 0 2 := X 12 0 0 n89 n89
private lemma n91 : Aug 2 4 8 2 18 1 0 := Z 0 2 0 (V n88) n90
private lemma n92 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
private lemma n93 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
private lemma n94 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n73) (V n73)
private lemma n95 : Aug 2 4 4 0 10 0 3 := Y 0 0 0 (U n93) n94
private lemma n96 : Aug 3 4 4 1 9 0 3 := X 9 1 0 n92 n95
private lemma n97 : Aug 3 4 8 2 18 0 2 := Z 2 1 1 n96 n96
private lemma n98 : Aug 4 5 8 4 1 16 2 := Y 16 2 2 (U n91) (U n97)
private lemma n99 : Aug 4 5 11 4 4 22 2 := Z 2 0 4 (V (U n85)) n98
private lemma n100 : M 5 8 11 4 31 4 13 1 0 0 4 := J 4 0 4 n81 (N 1 0 4 4 (U n99))
private lemma n101 : Aug 2 3 5 1 6 0 2 := Z 2 1 0 (V (U n35)) n94
private lemma n102 : Aug 3 4 5 2 0 5 4 := Y 5 1 1 (U n101) (U n101)
private lemma n103 : Aug 3 5 8 4 0 8 3 := Z 3 2 2 (V n102) (V n102)
private lemma n104 : Aug 1 8 8 0 56 0 1 := matrix_leaf (by decide)
private lemma n105 : Aug 2 8 8 0 56 0 2 := X 56 0 0 n104 n104
private lemma n106 : Aug 4 8 8 0 56 0 4 := X 56 0 0 n105 n105
private lemma n107 : Aug 5 8 8 0 56 1 4 := X 56 0 0 (V n104) n106
private lemma n108 : Aug 5 8 11 4 64 4 0 := Z 0 4 0 (V (U n103)) n107
private lemma n109 : M 5 16 11 8 95 0 13 1 0 0 4 := J 0 4 4 n100 (N 1 0 8 4 n108)
private lemma n110 : M 5 16 15 16 103 0 5 1 0 0 0 := K 5 8 8 n57 n109

theorem result : Masked.Aug Masked.firstMask 5 16 15 16 103 0 5 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n110

end Treeseed_start8

theorem seed_start8 : Masked.Aug Masked.firstMask 5 16 15 16 103 0 5 := Treeseed_start8.result

namespace Treeseed_tile8
private lemma n1 : M 1 4 3 0 4 0 0 1 0 2 0 := P (by decide)
private lemma n2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n3 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n4 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n3 (V n3)
private lemma n5 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U n2))) n4
private lemma n6 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U n5)) (V (U n5))
private lemma n7 : M 3 4 3 0 4 1 4 1 0 2 0 := I 4 0 0 n1 (N 1 1 2 0 (V n6))
private lemma n8 : M 3 1 3 0 0 1 2 1 0 6 0 := Q (by decide)
private lemma n9 : M 1 5 3 0 5 0 0 1 0 7 0 := P (by decide)
private lemma n10 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n11 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n12 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n4)) n11
private lemma n13 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n10) n12
private lemma n14 : M 3 5 3 0 5 1 5 1 0 7 0 := I 5 0 0 n9 (N 1 1 7 0 (V n13))
private lemma n15 : M 3 6 3 0 5 1 7 1 0 6 0 := J 1 0 0 n8 n14
private lemma n16 : M 3 10 3 0 9 1 11 1 0 2 0 := J 1 0 0 n7 n15
private lemma n17 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n18 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n11) (V n11)
private lemma n19 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V n11) n18
private lemma n20 : Aug 2 3 7 0 9 1 3 := Z 3 0 0 (V (U n17)) n19
private lemma n21 : Aug 2 3 8 0 9 2 3 := Z 3 0 0 (V (U n17)) n20
private lemma n22 : Aug 2 3 9 0 9 3 3 := Z 3 0 0 (V (U n17)) n21
private lemma n23 : Aug 2 3 10 0 9 4 3 := Z 3 0 0 (V (U n17)) n22
private lemma n24 : M 5 10 3 0 9 4 15 1 0 2 0 := I 9 0 0 n16 (N 1 3 2 0 (V n23))
private lemma n25 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
private lemma n26 : Aug 2 4 5 0 5 5 2 := Y 5 0 0 (U n10) n13
private lemma n27 : Aug 2 4 10 0 10 10 2 := Z 2 0 0 n26 n26
private lemma n28 : Aug 2 5 10 0 15 10 2 := Y 10 0 0 (U n25) n27
private lemma n29 : Aug 4 5 10 0 15 20 4 := X 15 0 0 n28 n28
private lemma n30 : M 5 10 7 0 29 8 15 1 0 2 0 := K 15 0 0 n24 (N 1 0 2 3 (V (U n29)))
private lemma n31 : Aug 5 8 10 0 40 15 8 := Y 15 0 0 (U n29) (U n29)
private lemma n32 : M 5 10 15 0 69 16 15 1 0 2 0 := K 15 0 0 n30 (N 1 0 2 7 (V n31))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 15 0 69 16 15 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n32

end Treeseed_tile8

theorem seed_tile8 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 15 0 69 16 15 := Treeseed_tile8.result

namespace Treeseed_start9
private lemma n1 : M 1 3 4 0 2 0 0 1 0 0 0 := P (by decide)
private lemma n2 : M 2 1 2 0 0 2 0 1 1 0 0 := Q (by decide)
private lemma n3 : M 2 1 2 0 0 2 0 1 1 1 0 := Q (by decide)
private lemma n4 : M 2 2 2 0 0 2 0 1 1 0 0 := J 2 0 0 n2 n3
private lemma n5 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n6 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n5 (V n5)
private lemma n7 : M 2 2 4 0 2 4 0 1 1 0 0 := K 0 0 0 n4 (N 1 1 0 2 (V (U n6)))
private lemma n8 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma n9 : M 2 3 4 0 2 4 1 1 1 0 0 := J 4 0 0 n7 (N 1 1 2 0 (U n8))
private lemma n10 : M 3 3 4 0 2 4 1 1 0 0 0 := I 2 0 0 n1 n9
private lemma n11 : M 3 1 4 0 2 4 0 1 0 3 0 := Q (by decide)
private lemma n12 : M 3 4 4 0 4 4 1 1 0 0 0 := J 4 0 0 n10 n11
private lemma n13 : M 1 2 2 0 0 0 0 1 0 4 0 := P (by decide)
private lemma n14 : M 2 2 2 0 0 0 2 1 0 4 0 := I 0 0 0 n13 (N 1 1 4 0 n5)
private lemma n15 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
private lemma n16 : M 2 2 3 0 1 0 2 1 0 4 0 := K 2 0 0 n14 (N 1 0 4 2 (U (V (U n15))))
private lemma n17 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
private lemma n18 : M 2 2 4 1 1 0 1 1 0 4 0 := K 1 0 1 n16 (N 1 0 4 3 (V (U n17)))
private lemma n19 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma n20 : M 3 2 4 1 1 3 1 1 0 4 0 := I 1 1 0 n18 (N 1 2 4 0 n19)
private lemma n21 : M 3 6 4 1 5 3 2 1 0 0 0 := J 3 0 1 n12 n20
private lemma n22 : M 1 2 2 0 0 0 0 1 0 6 0 := P (by decide)
private lemma n23 : M 2 2 2 0 0 0 2 1 0 6 0 := I 0 0 0 n22 (N 1 1 6 0 n5)
private lemma n24 : M 2 2 3 0 1 0 2 1 0 6 0 := K 2 0 0 n23 (N 1 0 6 2 (U (V (U n15))))
private lemma n25 : M 2 2 4 1 1 0 1 1 0 6 0 := K 1 0 1 n24 (N 1 0 6 3 (V (U n17)))
private lemma n26 : M 3 2 4 1 1 3 1 1 0 6 0 := I 1 1 0 n25 (N 1 2 6 0 n19)
private lemma n27 : M 3 8 4 2 6 2 3 1 0 0 0 := J 2 1 1 n21 n26
private lemma n28 : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
private lemma n29 : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 n28 (N 1 1 8 0 n5)
private lemma n30 : M 2 2 3 0 1 0 2 1 0 8 0 := K 2 0 0 n29 (N 1 0 8 2 (U (V (U n15))))
private lemma n31 : M 2 2 4 1 1 0 1 1 0 8 0 := K 1 0 1 n30 (N 1 0 8 3 (V (U n17)))
private lemma n32 : M 3 2 4 1 1 3 1 1 0 8 0 := I 1 1 0 n31 (N 1 2 8 0 n19)
private lemma n33 : M 3 1 4 0 2 4 0 1 0 10 0 := Q (by decide)
private lemma n34 : M 3 1 4 0 2 4 0 1 0 11 0 := Q (by decide)
private lemma n35 : M 3 1 4 0 2 4 0 1 0 12 0 := Q (by decide)
private lemma n36 : M 3 1 4 0 2 4 0 1 0 13 0 := Q (by decide)
private lemma n37 : M 3 1 4 0 2 4 0 1 0 14 0 := Q (by decide)
private lemma n38 : M 3 1 4 0 2 4 0 1 0 15 0 := Q (by decide)
private lemma n39 : M 1 2 2 0 0 0 0 1 0 16 0 := P (by decide)
private lemma n40 : M 2 2 2 0 0 0 2 1 0 16 0 := I 0 0 0 n39 (N 1 1 16 0 n5)
private lemma n41 : M 2 2 3 0 1 0 2 1 0 16 0 := K 2 0 0 n40 (N 1 0 16 2 (U (V (U n15))))
private lemma n42 : M 2 2 4 1 1 0 1 1 0 16 0 := K 1 0 1 n41 (N 1 0 16 3 (V (U n17)))
private lemma n43 : M 3 2 4 1 1 3 1 1 0 16 0 := I 1 1 0 n42 (N 1 2 16 0 n19)
private lemma n44 : M 3 3 4 1 3 3 1 1 0 15 0 := J 3 0 1 n38 n43
private lemma n45 : M 3 4 4 1 5 3 1 1 0 14 0 := J 3 0 1 n37 n44
private lemma n46 : M 3 5 4 1 7 3 1 1 0 13 0 := J 3 0 1 n36 n45
private lemma n47 : M 3 6 4 1 9 3 1 1 0 12 0 := J 3 0 1 n35 n46
private lemma n48 : M 3 7 4 1 11 3 1 1 0 11 0 := J 3 0 1 n34 n47
private lemma n49 : M 3 8 4 1 13 3 1 1 0 10 0 := J 3 0 1 n33 n48
private lemma n50 : M 3 10 4 2 14 2 2 1 0 8 0 := J 2 1 1 n32 n49
private lemma n51 : M 3 18 4 4 20 0 5 1 0 0 0 := J 0 2 2 n27 n50
private lemma n52 : M 2 2 1 0 0 0 2 1 3 0 0 := R (by decide)
private lemma n53 : M 2 2 1 0 0 0 2 1 3 0 1 := R (by decide)
private lemma n54 : M 2 2 2 0 0 0 2 1 3 0 0 := K 2 0 0 n52 n53
private lemma n55 : M 2 2 4 0 0 2 2 1 3 0 0 := K 2 0 0 n54 (N 1 3 0 2 n6)
private lemma n56 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
private lemma n57 : Aug 2 2 4 2 0 2 0 := Y 2 1 1 (U n56) (U n56)
private lemma n58 : M 2 4 4 2 2 0 2 1 3 0 0 := J 0 0 2 n55 (N 1 3 2 0 (U n57))
private lemma n59 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
private lemma n60 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n61 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n6)) n60
private lemma n62 : Aug 2 3 5 0 5 5 1 := Y 5 0 0 (U n59) n61
private lemma n63 : Aug 2 4 5 0 5 5 2 := Y 5 0 0 (U n59) n62
private lemma n64 : M 2 9 4 2 7 0 7 1 3 0 0 := J 0 2 0 n58 (N 1 3 4 0 (V n63))
private lemma n65 : Aug 1 3 4 0 9 1 0 := matrix_leaf (by decide)
private lemma n66 : Aug 2 3 4 0 9 2 0 := X 9 0 0 n65 n65
private lemma n67 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n68 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U n67)) (V n60)
private lemma n69 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U n67)) n68
private lemma n70 : Aug 2 4 6 0 6 6 2 := Z 2 0 0 (V n69) (V n69)
private lemma n71 : Aug 2 4 9 0 15 6 2 := Z 2 0 0 (V n66) n70
private lemma n72 : M 2 18 4 2 22 0 13 1 3 0 0 := J 0 2 0 n64 (N 1 3 9 0 (V n71))
private lemma n73 : M 5 18 4 6 18 0 18 1 0 0 0 := I 18 4 2 n51 n72
private lemma n74 : M 3 3 1 0 1 0 4 1 0 0 4 := R (by decide)
private lemma n75 : M 3 3 1 0 0 1 4 1 0 0 5 := R (by decide)
private lemma n76 : M 3 3 2 0 1 1 4 1 0 0 4 := K 4 0 0 n74 n75
private lemma n77 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (U (V (U n15))) n6
private lemma n78 : M 5 3 2 0 1 3 6 1 0 0 4 := I 1 0 0 n76 (N 1 3 0 4 (V n77))
private lemma n79 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
private lemma n80 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
private lemma n81 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U n80) (U n80)
private lemma n82 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U n80) n81
private lemma n83 : Aug 2 3 4 3 0 1 0 := Z 0 0 3 (V (U n67)) n82
private lemma n84 : Aug 2 3 5 3 0 2 0 := Z 0 0 3 (V (U n67)) n83
private lemma n85 : Aug 2 3 6 3 0 3 0 := Z 0 0 3 (V (U n67)) n84
private lemma n86 : Aug 2 4 6 3 3 3 0 := Y 3 0 3 (U n79) n85
private lemma n87 : Aug 2 5 6 3 6 3 0 := Y 3 0 3 (U n79) n86
private lemma n88 : M 5 9 2 3 4 0 12 1 0 0 4 := J 0 0 3 n78 (N 1 0 3 4 (V (U n87)))
private lemma n89 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
private lemma n90 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n91 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U n90) (U n90)
private lemma n92 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 n91 n61
private lemma n93 : Aug 2 3 9 0 9 9 1 := Y 9 0 0 (U n89) n92
private lemma n94 : Aug 2 4 9 0 9 9 2 := Y 9 0 0 (U n89) n93
private lemma n95 : Aug 2 5 9 0 9 9 3 := Y 9 0 0 (U n89) n94
private lemma n96 : M 5 18 2 3 13 0 21 1 0 0 4 := J 0 3 0 n88 (N 1 0 9 4 (V (U n95)))
private lemma n97 : M 5 18 6 9 31 0 15 1 0 0 0 := K 15 6 3 n73 n96
private lemma n98 : M 3 3 1 0 1 0 4 1 0 0 6 := R (by decide)
private lemma n99 : M 3 3 1 0 1 0 4 1 0 0 7 := R (by decide)
private lemma n100 : M 3 3 1 0 1 0 4 1 0 0 8 := R (by decide)
private lemma n101 : M 3 3 1 0 1 0 4 1 0 0 9 := R (by decide)
private lemma n102 : M 3 3 1 0 1 0 4 1 0 0 10 := R (by decide)
private lemma n103 : M 3 3 1 0 1 0 4 1 0 0 11 := R (by decide)
private lemma n104 : M 3 3 1 0 1 0 4 1 0 0 12 := R (by decide)
private lemma n105 : M 3 3 1 0 1 0 4 1 0 0 13 := R (by decide)
private lemma n106 : M 3 3 1 0 1 0 4 1 0 0 14 := R (by decide)
private lemma n107 : M 3 3 1 0 1 0 4 1 0 0 15 := R (by decide)
private lemma n108 : M 3 3 1 0 0 1 4 1 0 0 16 := R (by decide)
private lemma n109 : M 3 3 2 0 1 1 4 1 0 0 15 := K 4 0 0 n107 n108
private lemma n110 : M 3 3 3 0 2 1 4 1 0 0 14 := K 4 0 0 n106 n109
private lemma n111 : M 3 3 4 0 3 1 4 1 0 0 13 := K 4 0 0 n105 n110
private lemma n112 : M 3 3 5 0 4 1 4 1 0 0 12 := K 4 0 0 n104 n111
private lemma n113 : M 3 3 6 0 5 1 4 1 0 0 11 := K 4 0 0 n103 n112
private lemma n114 : M 3 3 7 0 6 1 4 1 0 0 10 := K 4 0 0 n102 n113
private lemma n115 : M 3 3 8 0 7 1 4 1 0 0 9 := K 4 0 0 n101 n114
private lemma n116 : M 3 3 9 0 8 1 4 1 0 0 8 := K 4 0 0 n100 n115
private lemma n117 : M 3 3 10 0 9 1 4 1 0 0 7 := K 4 0 0 n99 n116
private lemma n118 : M 3 3 11 0 10 1 4 1 0 0 6 := K 4 0 0 n98 n117
private lemma n119 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
private lemma n120 : Aug 2 3 3 0 6 0 2 := X 6 0 0 n119 n119
private lemma n121 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
private lemma n122 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
private lemma n123 : Aug 2 2 8 0 0 8 2 := Y 8 0 0 (U n122) (U n122)
private lemma n124 : Aug 2 3 8 0 4 8 2 := Y 8 0 0 (U n121) n123
private lemma n125 : Aug 2 3 11 0 10 8 2 := Z 2 0 0 n120 n124
private lemma n126 : M 5 3 11 0 10 9 6 1 0 0 6 := I 10 0 0 n118 (N 1 3 0 6 n125)
private lemma n127 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
private lemma n128 : Aug 1 4 6 0 12 3 0 := matrix_leaf (by decide)
private lemma n129 : Aug 2 2 4 1 2 3 0 := Y 3 1 0 (U n56) (U n90)
private lemma n130 : Aug 2 4 4 2 6 0 1 := Z 1 1 1 (V (U n129)) (V (U n129))
private lemma n131 : Aug 2 4 6 3 9 0 0 := Z 0 1 2 (V (U n129)) n130
private lemma n132 : Aug 3 4 6 3 9 3 0 := X 9 0 3 n128 n131
private lemma n133 : Aug 3 5 6 3 9 3 2 := Y 3 0 3 (U n127) n132
private lemma n134 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V n60) (V n60)
private lemma n135 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V (U n67)) n134
private lemma n136 : Aug 2 5 6 0 12 6 1 := Z 1 0 0 (V n135) (V n135)
private lemma n137 : Aug 4 5 6 0 12 12 2 := X 12 0 0 n136 n136
private lemma n138 : Aug 5 6 8 0 24 4 12 := Z 12 0 0 (V (U n137)) (V (U n137))
private lemma n139 : Aug 5 6 11 3 27 6 9 := Z 9 3 0 (V (U n133)) n138
private lemma n140 : M 5 9 11 3 37 6 15 1 0 0 6 := J 6 0 3 n126 (N 1 0 3 6 n139)
private lemma n141 : Aug 1 9 11 0 72 3 0 := matrix_leaf (by decide)
private lemma n142 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V n60) n82
private lemma n143 : Aug 2 3 7 3 6 0 0 := Z 0 0 3 (V n60) n142
private lemma n144 : Aug 2 3 9 3 9 0 0 := Z 0 0 3 (V n60) n143
private lemma n145 : Aug 1 2 6 0 12 0 0 := matrix_leaf (by decide)
private lemma n146 : Aug 2 2 6 0 0 12 0 := Y 12 0 0 (U n145) (U n145)
private lemma n147 : Aug 2 2 9 0 3 15 0 := Z 0 0 0 n60 n146
private lemma n148 : Aug 2 4 9 0 30 3 0 := Y 3 0 0 (U n147) (U n147)
private lemma n149 : Aug 2 8 9 0 60 3 0 := Y 3 0 0 n148 n148
private lemma n150 : Aug 2 9 11 3 69 0 0 := Z 0 3 0 (V n144) (V n149)
private lemma n151 : Aug 4 9 11 6 66 0 0 := X 66 3 3 n150 n150
private lemma n152 : Aug 5 9 11 6 66 3 0 := X 66 0 6 n141 n151
private lemma n153 : M 5 18 11 9 103 0 15 1 0 0 6 := J 0 3 6 n140 (N 1 0 9 6 n152)
private lemma n154 : M 5 18 17 18 134 0 6 1 0 0 0 := K 6 9 9 n97 n153

theorem result : Masked.Aug Masked.firstMask 5 18 17 18 134 0 6 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n154

end Treeseed_start9

theorem seed_start9 : Masked.Aug Masked.firstMask 5 18 17 18 134 0 6 := Treeseed_start9.result

namespace Treeseed_tile9
private lemma n1 : M 1 4 2 0 0 0 0 1 0 2 0 := P (by decide)
private lemma n2 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
private lemma n3 : M 2 4 2 0 0 0 4 1 0 2 0 := I 0 0 0 n1 (N 1 1 2 0 (V n2))
private lemma n4 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
private lemma n5 : Aug 2 2 4 0 4 4 0 := Y 4 0 0 (U n4) (U n4)
private lemma n6 : M 2 4 4 0 4 0 4 1 0 2 0 := K 4 0 0 n3 (N 1 0 2 2 (V n5))
private lemma n7 : M 1 2 2 0 0 0 0 1 0 6 0 := P (by decide)
private lemma n8 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
private lemma n9 : M 2 2 2 0 0 0 2 1 0 6 0 := I 0 0 0 n7 (N 1 1 6 0 n8)
private lemma n10 : Aug 2 2 2 0 0 2 2 := X 0 0 0 n8 (V n8)
private lemma n11 : M 2 2 4 0 2 0 2 1 0 6 0 := K 2 0 0 n9 (N 1 0 6 2 (U n10))
private lemma n12 : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
private lemma n13 : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 n12 (N 1 1 8 0 n8)
private lemma n14 : M 2 2 4 0 2 0 2 1 0 8 0 := K 2 0 0 n13 (N 1 0 8 2 (U n10))
private lemma n15 : M 1 2 4 0 4 0 0 1 0 10 0 := P (by decide)
private lemma n16 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
private lemma n17 : M 2 2 4 0 4 0 1 1 0 10 0 := I 4 0 0 n15 (N 1 1 10 0 n16)
private lemma n18 : M 2 4 4 0 6 0 3 1 0 8 0 := J 0 0 0 n14 n17
private lemma n19 : M 2 6 4 0 8 0 5 1 0 6 0 := J 0 0 0 n11 n18
private lemma n20 : M 2 10 4 0 12 0 9 1 0 2 0 := J 0 0 0 n6 n19
private lemma n21 : Aug 1 3 4 0 8 0 1 := matrix_leaf (by decide)
private lemma n22 : Aug 2 3 4 0 8 0 2 := X 8 0 0 n21 n21
private lemma n23 : Aug 2 2 3 0 3 3 0 := two_two_three
private lemma n24 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 n23 n5
private lemma n25 : Aug 2 4 7 0 14 7 0 := Y 7 0 0 n24 n24
private lemma n26 : Aug 2 4 10 0 22 9 0 := Z 0 0 0 (V n22) n25
private lemma n27 : M 2 10 8 0 34 0 9 1 0 2 0 := K 9 0 0 n20 (N 1 0 2 4 (V n26))
private lemma n28 : Aug 1 3 8 0 9 5 0 := matrix_leaf (by decide)
private lemma n29 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
private lemma n30 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
private lemma n31 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
private lemma n32 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U n31)) (V n23)
private lemma n33 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U n31)) n32
private lemma n34 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 (U n30) n33
private lemma n35 : Aug 2 4 8 0 12 4 3 := Z 3 0 0 n34 n34
private lemma n36 : Aug 3 4 8 0 12 9 3 := X 12 0 0 n29 n35
private lemma n37 : Aug 3 5 8 0 17 9 3 := Y 9 0 0 (U n28) n36
private lemma n38 : Aug 3 8 10 0 34 6 9 := Z 9 0 0 (V n37) (V n37)
private lemma n39 : M 5 10 8 0 34 9 15 1 0 2 0 := I 34 0 0 n27 (N 1 2 2 0 (V n38))
private lemma n40 : Aug 1 9 10 0 45 5 0 := matrix_leaf (by decide)
private lemma n41 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U n10)) n23
private lemma n42 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 n5 n41
private lemma n43 : Aug 2 4 9 0 18 9 0 := Y 9 0 0 n42 n42
private lemma n44 : Aug 2 8 9 0 36 9 0 := Y 9 0 0 n43 n43
private lemma n45 : Aug 2 9 10 0 45 0 9 := Z 9 0 0 (V n42) (V n44)
private lemma n46 : Aug 3 9 10 0 45 5 9 := X 45 0 0 n40 n45
private lemma n47 : Aug 4 9 10 0 45 10 9 := X 45 0 0 n40 n46
private lemma n48 : Aug 5 9 10 0 45 15 9 := X 45 0 0 n40 n47
private lemma n49 : M 5 10 17 0 79 18 15 1 0 2 0 := K 15 0 0 n39 (N 1 0 2 8 (V n48))

theorem result : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 17 0 79 18 15 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact n49

end Treeseed_tile9

theorem seed_tile9 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 5 10 17 0 79 18 15 := Treeseed_tile9.result

end CriticalTensor.GapTransfers.Five

/- # An unbounded five-row interpolation theorem

Start with a square parameter k between five and nine. Increasing k
by five adds ten middle rows to the fixed head and two five-column
strips on the right. The head always retains its original odd width.
The total number of fixed seeds therefore does not depend on k. -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace Five

private theorem tile : Aug 5 2 5 0 5 5 3 := by
  have s : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
  have e : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  have u : Aug 2 2 2 0 0 2 2 :=
    split_first (α:=0) (r₁:=0) (r₂:=0) e (swap_last_two e)
  have t : Aug 2 2 5 0 5 5 0 :=
    split_third (γ:=0) (r₁:=0) (r₂:=0)
      (swap_last_two (swap_first_second u)) two_two_three
  have p : Aug 2 3 5 0 5 5 1 :=
    split_second (β:=5) (r₁:=0) (r₂:=0) (swap_first_second s) t
  have q : Aug 2 4 5 0 5 5 2 :=
    split_second (β:=5) (r₁:=0) (r₂:=0) (swap_first_second s) p
  have r : Aug 2 5 5 0 5 3 5 :=
    split_third (γ:=5) (r₁:=0) (r₂:=0)
      (swap_last_two (swap_first_second s)) (swap_last_two q)
  exact swap_first_second (swap_last_two r)

theorem strip {k : ℕ} (hk : 3≤k) :
    Masked.Aug (fun i j l => Masked.firstMask i j (2+l))
      5 (2*k) 5 5 (5*k-2) 0 (3*k-8) := by
  induction k,hk using Nat.le_induction with
  | base => exact seed_end3
  | succ k hk ih =>
    have h := Masked.split_second (β:=0) (r₁:=5) (r₂:=0) (b₂:=2) (α₂:=5) (γ₂:=3)
      ih (Masked.ordinary tile)
    rw [show 5*(k+1)-2=5*k-2+5 by omega,show 3*(k+1)-8=3*k-8+3 by omega,Nat.mul_succ]
    exact h

def Head (k w j : ℕ) :=
  Masked.Aug Masked.firstMask 5 (2*k) w (w+1) (k*(w-2)+2*j-1) 0 (3*k-w-4)

def Rows (w : ℕ) :=
  Masked.Aug (fun i l n => Masked.firstMask i (2+l) n) 5 10 w 0 (5*w-6) (w+1) 15

theorem first {k : ℕ} (lo : 5≤k) (hi : k≤9) :
    Head k (2*k-1) 0 ∧ Rows (2*k-1) := by
  interval_cases k
  · exact ⟨seed_start5,seed_tile5⟩
  · exact ⟨seed_start6,seed_tile6⟩
  · exact ⟨seed_start7,seed_tile7⟩
  · exact ⟨seed_start8,seed_tile8⟩
  · exact ⟨seed_start9,seed_tile9⟩

theorem extend {k w j : ℕ} (hk : 5≤k) (hw : 5≤w) (eq : 2*k-1=w+5*j)
    (head : Head k w j) (rows : Rows w) : Head (k+5) w (j+2) := by
  have tw : Masked.Aug (fun i l n => Masked.firstMask i (2*k+l) n)
      5 10 w 0 (5*w-6) (w+1) 15 := by
    have e : (fun i l n => Masked.firstMask i (2*k+l) n) =
        (fun i l n => Masked.firstMask i (2+l) n) := by
      funext i l n
      simp [Masked.firstMask,show ¬2*k+l<2 by omega,show ¬2+l<2 by omega]
    rw [e]
    exact rows
  rw [← Nat.zero_add (w+1)] at tw
  have link := Masked.split_second (β:=0) (r₁:=w+1) (r₂:=0) head tw
  have pos := Nat.mul_le_mul_left k (show 1≤w-2 by omega)
  rw [Nat.mul_one] at pos
  have cost : (k+5)*(w-2)+2*(j+2)-1=k*(w-2)+2*j-1+(5*w-6) := by
    rw [Nat.add_mul,Nat.mul_sub 5]
    omega
  unfold Head
  rw [cost,show 3*(k+5)-w-4=3*k-w-4+15 by omega,show 2*(k+5)=2*k+10 by omega]
  exact link

theorem assembled {k : ℕ} (hk : 5≤k) :
    ∃ w j, 5≤w ∧ 2*k-1=w+5*j ∧ Head k w j ∧ Rows w := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases low : k≤9
    · exact ⟨2*k-1,0,by omega,by omega,first hk low⟩
    obtain ⟨w,j,hw,eq,h,r⟩ := ih (k-5) (by omega) (by omega)
    exact ⟨w,j+2,hw,by omega,by
      have := extend (by omega : 5≤k-5) hw eq h r
      rwa [Nat.sub_add_cancel (by omega : 5≤k)] at this,r⟩

theorem fill {k w j : ℕ} (hk : 5≤k) (hw : 5≤w) (eq : 2*k-1=w+5*j) (h : Head k w j)
    (m : ℕ) (room : m ≤ j) :
    Masked.Aug Masked.firstMask 5 (2*k) (w+5*m) (w+1+5*m)
      (k*(w-2)+2*j-1+(5*k-2)*m) 0 (3*k-w-4-5*m) := by
  induction m with
  | zero => simpa [Head] using h
  | succ m ih =>
    let g:=3*k-w-4-5*(m+1)
    have l := ih (by omega)
    rw [show 3*k-w-4-5*m=g+5 by dsimp [g];omega] at l
    have right : Masked.Aug (fun i u n => Masked.firstMask i u (w+5*m+n))
        5 (2*k) 5 5 (5*k-2) 0 (g+(w+1+5*m)) := by
      have same : (fun i u n => Masked.firstMask i u (w+5*m+n)) =
          (fun i u n => Masked.firstMask i u (2+n)) := by
        funext i u n
        by_cases low : u<2
        · have left : (u == w+5*m+n) = false :=
            Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
          have small : (u == 2+n) = false :=
            Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
          simp [Masked.firstMask,low,left,small]
        · simp [Masked.firstMask,low,show ¬w+5*m+n<2 by omega,show ¬2+n<2 by omega]
      rw [same,show g+(w+1+5*m)=3*k-8 by dsimp only [g];omega]
      exact strip (by omega)
    have step := Masked.split_third (γ:=g) (r₁:=w+1+5*m) (r₂:=5) l right
    rw [Nat.mul_succ (5*k-2) m,show w+5*(m+1)=w+5*m+5 by omega,
      show w+1+5*(m+1)=w+1+5*m+5 by omega,←Nat.add_assoc (k*(w-2)+2*j-1)]
    exact step

end Five

theorem five_core {k : ℕ} (hk : 5≤k) : FiveCore k := by
  obtain ⟨w,j,hw,eq,h,_⟩ := Five.assembled hk
  have result := Five.fill hk hw eq h j le_rfl
  have pos := Nat.mul_le_mul_left k (show 1≤w-2 by omega)
  rw [Nat.mul_one] at pos
  have price : k*(w-2)+2*j-1+(5*k-2)*j=k*(2*k-3)-1 := by
    rw [show 2*k-3=w-2+5*j by omega,Nat.mul_add k,Nat.sub_mul,
        show k*(5*j)=5*k*j by ring]
    have room := Nat.mul_le_mul_right j (show 2≤5*k by omega)
    omega
  rw [price,show w+1+5*j=2*k by omega,←eq,show 3*k-w-4-5*j=k-3 by omega] at result
  exact result

end CriticalTensor.GapTransfers

/- # The parity progression from the fourth shifted row

At width b=2d+y the tangent count has one equation to spare.
Adding two to b increases this surplus by four and the count
by 2d+4, exactly the cost of the width-two border.
-/

namespace CriticalTensor.Gap

theorem four_price {d y : ℕ} (hd : 10≤d) (area : 4*y+5*d=4*d*d+2) (t : ℕ) :
    let a := 2*d+4
    let b := 2*d+y+2*t
    let c := b+(a-3)
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=d ∧ r=c*d+1+4*t ∧ r*(a+b+c-2)=a*b*c+(1+4*t) := by
  intro a b c r
  let q := c*d+1+4*t
  have den : a+b+c-2=2*c+1 := by dsimp only [c,a];omega
  have spare : 1+4*t < 2*c+1 := by dsimp only [c,b,a];omega
  have balance : a*b=2*q+d := by
    dsimp only [q,c,b,a]
    rw [show 2*d+4-3=2*d+1 by omega]
    nlinarith only [area]
  have slack : (2*c+1)*q=a*b*c+(1+4*t) := by
    rw [balance]
    dsimp only [q]
    ring
  have price : r=q := by
    dsimp only [r]
    rw [den]
    have pos : 0<2*c+1 := by omega
    apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr (by omega))
    by_contra! low
    have fit : a*b*c ≤ (2*c+1)*(a*b*c ⌈/⌉ (2*c+1)) :=
      (ceilDiv_le_iff_le_mul pos).mp le_rfl
    have more := Nat.mul_le_mul_left (2*c+1) (Nat.succ_le_of_lt low)
    rw [Nat.mul_succ] at more
    omega
  refine ⟨by omega,price,?_⟩
  rw [den,price,Nat.mul_comm q,slack]

/-- A single witness proves the critical rank count and tangent span at
every later width of the same parity. -/
theorem four_rows {d y : ℕ} (hd : 10≤d) (area : 4*y+5*d=4*d*d+2)
    (seed : let a := 2*d+4
            let b := 2*d+y
            let c := b+(a-3)
            Spans a b c (c*d+1)) (t : ℕ) :
    let a := 2*d+4
    let b := 2*d+y+2*t
    let c := b+(a-3)
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=d ∧ r=c*d+1+4*t ∧ Spans a b c r := by
  intro a b c r
  obtain ⟨lev,price,_⟩ := four_price hd area t
  refine ⟨lev,price,?_⟩
  let u := 2*d+y
  have high : 10*d ≤ 4*d*d := Nat.mul_le_mul_right d (by omega)
  have au : a≤u := by dsimp only [a,u];omega
  have base : RectTail.rank a u (a-3)=(u+(a-3))*d+1 := by
    simpa only [RectTail.rank,a,u,Nat.mul_zero,Nat.add_zero] using (four_price hd area 0).2.1
  have initial : Spans a u (u+(a-3)) (RectTail.rank a u (a-3)) := by
    rw [base]
    exact seed
  have grown := Gap.grow (a:=a) (b:=u) (by omega) au initial t
  change r=c*d+1+4*t at price
  have cost : r=RectTail.rank a u (a-3)+a*t := by
    have eq : c=u+(a-3)+2*t := by dsimp only [c,b,u];omega
    rw [price,base,eq]
    dsimp only [a]
    ring
  rw [cost]
  exact grown

end CriticalTensor.Gap

/- # Unit surplus at shifted first side four

The two fixed first-axis problems together remove the remaining
interpolation hypothesis. Growth then supplies every later width
of the same parity. -/

namespace CriticalTensor.GapTransfers

theorem four_core {d : ℕ} (hd : 10≤d) (parity : d%4=2) : LinearFour d :=
  cores_to_linear_four hd parity (fun _ hk _ => five_core (by omega)) (fun _ hk => even_four hk)

theorem fourth_seed {d y : ℕ} (hd : 22≤d) (parity : d%4=2)
    (area : 4*y+5*d=4*d*d+2) :
    let a:=2*d+4
    let b:=2*d+y
    let c:=b+(a-3)
    Spans a b c (c*d+1) :=
  of_four_reduced hd parity area (linear_four_implies_reduced hd parity area
    (four_core (by omega) parity))

theorem fourth_ray {d y : ℕ} (hd : 22≤d) (parity : d%4=2) (area : 4*y+5*d=4*d*d+2)
    (t : ℕ) :
    let a:=2*d+4
    let b:=2*d+y+2*t
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) :=
  (Gap.four_rows (by omega) area (fourth_seed hd parity area) t).2.2

theorem fourth26 : Spans 56 696 749 19475 :=
  fourth_seed (d:=26) (y:=644) (by decide) (by decide) (by decide)

end CriticalTensor.GapTransfers

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3.H1 := by
  intro d y t hd parity area
  exact CriticalTensor.GapTransfers.fourth_ray (by omega) parity area t
