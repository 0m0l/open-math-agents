import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R3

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

/- # Three final starts through first dimension 53 -/

namespace WindowSeeds.Trees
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
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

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
abbrev h:=@B 3
abbrev i:=@H 0
abbrev j:=@B 1
abbrev k:=@B 2
abbrev l:=@C 3
abbrev m:=@A 3
abbrev n:=@F 3
abbrev o:=@C 2
abbrev p:=@S 0
abbrev q:=@L 0
abbrev r:=@O 0
abbrev s:=@E 3
abbrev t:=@C 1
abbrev u:=@D 1
abbrev v:=@A 5
abbrev w:=@A 7
abbrev x:=@A 2
abbrev y:=@A 9
abbrev z:=@B 6

abbrev Ks:=ml 30 52 0 780 26 0
abbrev w4:=ml 2 12 0 12 0 1
abbrev dF:=ml 2 12 0 12 6 0
abbrev eE:=c w4 dF
abbrev a6:=ml 2 2 0 2 0 1
abbrev fU:=Z 2 0 0 (U (V (U a6))) (V (U a6))
abbrev aP:=ml 2 4 1 3 0 0
abbrev dG:=ml 2 4 0 4 2 0
abbrev dH:=c aP dG
abbrev mY:=Z 0 0 1 (V fU) (U dH)
abbrev mZ:=ml 2 8 0 8 0 1
abbrev cI:=ml 2 8 0 8 4 0
abbrev Kt:=c mZ cI
abbrev w5:=T 1 eE (b mY Kt)
abbrev aF:=ml 2 13 0 13 0 1
abbrev aH:=ml 2 6 0 6 3 0
abbrev m0:=c aH aH
lemma aB:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev w6:=c dG dG
abbrev bW:=b aB w6
abbrev a7:=b m0 bW
abbrev cJ:=f aF a7
abbrev a8:=f aF cJ
abbrev Ku:=ml 2 13 0 8 9 0
abbrev eF:=ml 2 6 0 6 0 1
abbrev aZ:=c eF eF
abbrev m1:=ml 2 7 1 6 0 0
abbrev Kv:=u m1 m1
abbrev m2:=k a8 (F 2 Ku (F 2 Ku (T 2 aZ Kv)))
abbrev iC:=o w5 m2
abbrev w7:=o m2 m2
abbrev w8:=ml 2 30 0 30 0 1
abbrev Kw:=ml 2 30 0 30 15 0
abbrev w9:=c w8 Kw
abbrev fV:=b bW (c cI cI)
abbrev Kx:=ml 2 15 0 30 0 0
abbrev Ky:=c Kx Kx
abbrev iD:=b fV Ky
abbrev xA:=c w9 iD
abbrev m3:=d xA xA
abbrev Kz:=d m3 m3
abbrev xB:=ml 26 30 0 390 0 13
abbrev KA:=a xB (a xB xB)
abbrev KB:=a KA KA
abbrev KC:=a (A 15 Ks (A 15 Ks (e (E 8 (C 4 iC w7) (C 4 w7 w7)) (d m3 (f iD Kz))))) (e KB KB)
abbrev KD:=ml 2 13 0 26 0 0
abbrev cK:=b a7 (c KD KD)
abbrev m4:=d cK cK
abbrev KE:=d cK (d m4 m4)
abbrev KF:=ml 10 26 0 170 9 0
abbrev iE:=b KE (a KF KF)
abbrev eG:=ml 2 2 1 1 0 0
abbrev iF:=ml 2 2 0 0 0 2
abbrev eH:=X 0 0 0 iF (V iF)
abbrev a9:=W 0 a6 eH
abbrev bA:=g eG a9
abbrev aI:=ml 2 9 0 9 0 1
abbrev bX:=c aI aI
abbrev cL:=c aF aF
abbrev KG:=p (p bA bX) cL
abbrev aD:=ml 2 3 0 3 0 1
abbrev aR:=ml 2 3 1 2 0 0
abbrev iG:=u aR aR
abbrev bK:=F 2 aR iG
abbrev m5:=G 3 aD bK
abbrev iH:=G 3 aD m5
abbrev aJ:=e aB aB
abbrev aS:=b aJ aJ
abbrev xC:=b iH aS
abbrev bY:=a (ml 3 13 0 0 0 3) (ml 3 13 0 0 13 0)
abbrev xD:=b xC bY
abbrev aG:=i aB aJ
abbrev a0:=a (ml 3 7 0 0 0 3) (ml 3 7 0 0 7 0)
abbrev eI:=b aG a0
abbrev KH:=b eI eI
abbrev KI:=ml 5 52 0 180 16 0
abbrev KJ:=v iE (a (d (l (j KG KG) (b xD KH)) (a KI KI)) iE)
abbrev KK:=v iE KJ
abbrev KL:=D 5 KK KK
abbrev xE:=a (ml 5 6 0 0 0 5) (ml 5 6 0 0 6 0)
abbrev bZ:=g eH aB
abbrev dI:=ml 2 5 1 4 0 0
abbrev KM:=u dI dI
abbrev m6:=F 4 dI (o KM KM)
abbrev m7:=H 5 bZ m6
abbrev xF:=B 5 xE m7
abbrev aC:=ml 2 5 0 5 0 1
abbrev cM:=f aC bZ
abbrev KN:=e cM cM
abbrev KO:=b KN KN
abbrev xG:=g aC KO
abbrev KP:=ml 5 26 0 90 8 0
abbrev iI:=ml 2 10 0 10 0 1
abbrev b0:=ml 2 10 0 10 5 0
abbrev iJ:=c iI b0
abbrev dJ:=c aC aC
abbrev KQ:=p dJ dJ
abbrev KR:=Y 5 0 0 KQ (U iJ)
abbrev m8:=ml 5 13 0 35 6 0
abbrev xH:=a m8 m8
abbrev m9:=c m8 (a xH xH)
abbrev KS:=d m9 m9
abbrev KT:=c (v (ml 10 26 0 120 14 0) (a (d (b xF xG) (a KP KP)) (i (f iJ (d KR KR)) (a (ml 10 16 0 80 0 5) (ml 10 16 0 80 8 0))))) (b KS KS)
abbrev KU:=a iE iE
abbrev KV:=a KU KU
abbrev xI:=E 15 KC (d (F 10 KJ (S 5 KT KT)) (c KV KV))
abbrev KW:=B 60 (B 30 (E 20 KC (C 10 KL KL)) xI) (B 30 xI xI)
abbrev KX:=A 125 KW KW
abbrev KY:=A 250 KX KX
abbrev aV:=b aS aS
abbrev b1:=i aB aV
abbrev KZ:=b b1 b1
abbrev K0:=ml 8 38 0 114 0 5
abbrev K1:=ml 14 38 0 228 0 8
abbrev K2:=ml 26 38 0 456 0 14
abbrev fW:=e (d (d (f (ml 2 38 0 0 38 0) (i aB KZ)) (a K0 K0)) (a K1 K1)) (a K2 K2)
abbrev eJ:=ml 2 26 1 25 0 0
abbrev xJ:=u aP aP
abbrev nA:=a (ml 4 7 0 0 7 0) (ml 4 7 0 0 0 4)
abbrev K3:=i xJ nA
abbrev K4:=o K3 K3
abbrev K5:=C 9 (a (ml 4 18 0 0 18 0) (ml 4 18 0 0 0 4)) (F 8 (ml 2 18 1 17 0 0) (B 4 K4 K4))
abbrev xK:=ml 19 26 0 247 13 0
abbrev xL:=a xK xK
abbrev b2:=b w6 bZ
abbrev K6:=c b0 b0
abbrev K7:=ml 2 19 0 38 0 0
abbrev K8:=b (b b2 K6) (c K7 K7)
abbrev K9:=c (c (ml 2 38 0 38 0 1) (ml 2 38 0 38 19 0)) K8
abbrev xM:=d K9 K9
abbrev xN:=a (e (e (F 18 eJ (E 9 K5 K5)) xL) (d xM (f K8 (d xM xM)))) fW
abbrev La:=A 19 fW xN
abbrev nB:=A 19 xN xN
abbrev nC:=A 19 fW La
abbrev Lb:=A 19 nB nC
abbrev iK:=ml 13 31 0 217 0 6
abbrev Lc:=a iK iK
abbrev xO:=a Lc Lc
abbrev Ld:=a iK (a xO xO)
abbrev Le:=f iK (c Ld Ld)
abbrev nD:=b Le Le
abbrev Lf:=c nD nD
abbrev bB:=b aG aG
abbrev aA:=i aB bB
abbrev aQ:=b aA aA
abbrev aK:=i aB aQ
abbrev iL:=b aV aV
abbrev b3:=b aK iL
abbrev Lg:=c b3 b3
abbrev Lh:=d Lg Lg
abbrev Li:=f b3 (d Lh Lh)
abbrev Lj:=ml 19 31 0 0 31 0
abbrev Lk:=a Lj (a (ml 19 31 0 0 0 19) Lj)
abbrev Ll:=b Lk Lk
abbrev xP:=ml 9 31 0 0 31 0
abbrev Lm:=ml 9 31 0 0 0 9
abbrev Ln:=a Lm xP
abbrev Lo:=a xP (a Lm (a xP (a Ln Ln)))
abbrev Lp:=f (ml 7 31 0 124 0 3) (d Lo Lo)
abbrev Lq:=b Lp Lp
abbrev eK:=ml 19 52 0 399 31 0
abbrev bC:=c mZ mZ
abbrev xQ:=p (W 2 a6 xJ) bC
abbrev iM:=d b2 b2
abbrev iN:=d b2 iM
abbrev iO:=b bB bB
abbrev aN:=i aB iO
abbrev Lr:=ml 6 26 0 78 0 3
abbrev Ls:=G 5 aC m6
abbrev Lt:=G 5 aC (G 5 aC Ls)
abbrev nE:=G 5 aC (G 5 aC Lt)
abbrev Lu:=F 5 b0 nE
abbrev dK:=d bZ bZ
abbrev aT:=e bZ dK
abbrev iP:=g aC aT
abbrev Lv:=e iP iP
abbrev Lw:=e Lu Lv
abbrev xR:=ml 10 13 0 65 0 5
abbrev Lx:=b Lw (a xR xR)
abbrev Ly:=a xK (a xL xL)
abbrev Lz:=b Ly Ly
abbrev LA:=d (A 19 eK (A 19 eK (A 19 eK (A 19 eK (A 19 eK (A 19 eK (A 19 eK (C 10 (y (ml 9 52 0 189 31 0) (b (b (C 5 (o xQ xQ) xF) (g aI (e iN iN))) (d aN (a Lr Lr)))) (A 10 (ml 10 52 0 210 31 0) (B 5 Lx Lx)))))))))) (a Lz Lz)
abbrev LB:=A 19 fW LA
abbrev LC:=L 57 (A 38 LB (A 19 nC nC)) (A 38 (A 19 (a fW fW) LB) (A 19 nC LA))
abbrev dL:=ml 3 3 0 3 0 2
abbrev aO:=r aD aB
abbrev xS:=X 3 0 0 dL (V aO)
abbrev LD:=b xS xS
abbrev xT:=b LD LD
abbrev iQ:=H 3 aB bK
abbrev LF:=G 3 aD iQ
abbrev xU:=G 3 aD LF
abbrev nF:=G 3 aD xU
abbrev fX:=b aO aO
abbrev fY:=b fX fX
abbrev LG:=s (d xT xT) (l xT (c (h aJ nF) fY))
abbrev LH:=h LG LG
abbrev xV:=ml 13 19 0 152 0 5
abbrev LI:=a xV (a xV xV)
abbrev LJ:=e LI LI
abbrev LK:=d (z LH LH) (b LJ LJ)
abbrev xW:=ml 13 31 0 248 0 5
abbrev LL:=a xW (a xW xW)
abbrev LM:=d LL LL
abbrev LN:=ml 26 31 0 468 13 0
abbrev a1:=G 3 aD iH
abbrev nG:=ml 6 10 0 0 10 0
abbrev LO:=ml 6 10 0 0 0 6
abbrev xX:=a nG LO
abbrev LP:=i a1 xX
abbrev LQ:=l LP LP
abbrev eL:=n aH a1
abbrev b4:=g aD aJ
abbrev eM:=e b4 b4
abbrev xY:=a (ml 6 9 0 0 9 0) (ml 6 9 0 0 0 6)
abbrev LR:=b (e eL eM) xY
abbrev aW:=ml 2 14 0 14 7 0
abbrev nH:=ml 2 14 0 14 0 1
abbrev eN:=ml 2 14 1 13 0 0
abbrev nI:=G 3 aD a1
abbrev xZ:=d nI a0
abbrev x0:=F 6 eN (h xZ xZ)
abbrev aE:=ml 2 7 0 7 0 1
abbrev a2:=f aE bW
abbrev a3:=f aE a2
abbrev x1:=e a3 a3
abbrev LS:=g aE x1
abbrev LU:=e LS LS
abbrev cN:=a (ml 3 6 0 0 0 3) (ml 3 6 0 0 6 0)
abbrev cO:=H 3 aB iQ
abbrev x2:=h cN cO
abbrev nJ:=T 0 eH eH
abbrev iR:=g eG nJ
abbrev nK:=a (ml 4 8 0 0 8 0) (ml 4 8 0 0 0 4)
abbrev nL:=b (t iR iR) nK
abbrev LV:=C 4 (b x2 bY) (k nL nL)
abbrev LW:=o nL nL
abbrev LX:=ml 15 26 0 225 11 0
abbrev nM:=ml 15 52 0 375 27 0
abbrev LY:=a nM (a nM nM)
abbrev LZ:=a nM (a LY LY)
abbrev L0:=a (A 15 (ml 30 52 0 750 27 0) (e (e (C 8 LV (B 4 LW LW)) (a LX LX)) (d m3 (f w9 Kz)))) (d LZ LZ)
abbrev L1:=ml 10 26 0 180 8 0
abbrev eO:=b KE (a L1 L1)
abbrev nN:=c eG a6
abbrev cP:=ml 2 11 0 11 0 1
abbrev L2:=c cP cP
abbrev x3:=p (p nN L2) cL
abbrev L3:=j x3 x3
abbrev eP:=r aR aB
abbrev bD:=g aD aO
abbrev b5:=g aD bD
abbrev iS:=b eP (b b5 b5)
abbrev bE:=c aD aD
abbrev aL:=i aB aS
abbrev nO:=i bE aL
abbrev L4:=g aR nO
abbrev L5:=ml 5 52 0 185 15 0
abbrev nP:=a (d (l L3 (j (j iS iS) (b L4 bY))) (a L5 L5)) eO
abbrev L6:=a eO eO
abbrev L7:=a L6 L6
abbrev fZ:=ml 5 13 0 25 8 0
abbrev x4:=a fZ fZ
abbrev nQ:=a fZ x4
abbrev L8:=d nQ nQ
abbrev f0:=d a7 a7
abbrev aM:=d a7 f0
abbrev nR:=a aM aM
abbrev nS:=c nR nR
abbrev cQ:=f aM nS
abbrev f1:=b cQ cQ
abbrev nT:=b (b (a L8 L8) cQ) f1
abbrev L9:=f nP (c nT nT)
abbrev Ma:=ml 6 26 0 96 10 0
abbrev x5:=a Ma Ma
abbrev nU:=ml 3 26 0 48 10 0
abbrev nV:=a nU nU
abbrev cR:=e aO aO
abbrev nW:=s cR a1
abbrev dM:=g aD fX
abbrev f2:=d dM dM
abbrev Mb:=b nW f2
abbrev Mc:=a (ml 6 13 0 0 13 0) (ml 6 13 0 0 0 6)
abbrev Md:=b Mb Mc
abbrev Me:=l nV Md
abbrev x6:=l x5 Me
abbrev Mf:=ml 15 26 0 240 10 0
abbrev Mg:=e x6 (a Mf Mf)
abbrev Mh:=s Mg Mg
abbrev Mi:=E 6 Mh Mh
abbrev x7:=ml 15 52 0 405 25 0
abbrev Mj:=a x7 x7
abbrev Mk:=a Mj Mj
abbrev Ml:=a x7 (a Mk Mk)
abbrev Mm:=d Ml Ml
abbrev Mn:=g aR aJ
abbrev x8:=ml 5 10 0 40 0 1
abbrev dN:=f aF f0
abbrev Mo:=b dN dN
abbrev x9:=ml 7 52 0 189 25 0
abbrev Mp:=a x9 x9
abbrev Mq:=a x9 (a Mp Mp)
abbrev Mr:=ml 6 13 0 60 3 0
abbrev Ms:=b aM (a Mr Mr)
abbrev b6:=ml 2 26 0 26 13 0
abbrev yA:=f aF aM
abbrev nX:=b yA yA
abbrev yB:=f b6 nX
abbrev Mt:=b (f w5 Ms) yB
abbrev Mu:=A 1 Mt Mt
abbrev Mv:=D 2 Mu Mu
abbrev Mw:=A 8 (f (b (b (i Mn (a x8 (ml 5 10 0 40 2 0))) dN) Mo) (d Mq Mq)) (D 4 Mv Mv)
abbrev Mx:=C 9 Mw Mw
abbrev yC:=ml 2 26 0 26 0 1
abbrev nY:=c yC b6
abbrev yD:=b w5 nY
abbrev My:=ml 12 26 0 108 17 0
abbrev nZ:=c cK cK
abbrev Mz:=f cK nZ
abbrev MA:=b (a My My) (d Mz Mz)
abbrev n0:=ml 15 26 0 195 13 0
abbrev iT:=a n0 n0
abbrev MB:=a iT iT
abbrev MC:=a n0 MB
abbrev MD:=a n0 (a MC MC)
abbrev ME:=e MD MD
abbrev iU:=ml 17 26 0 221 13 0
abbrev yE:=a iU (a iU iU)
abbrev MF:=a iU (a yE yE)
abbrev MG:=a iU (a MF MF)
abbrev MH:=e MG MG
abbrev MI:=c MH MH
abbrev iV:=ml 26 67 0 871 0 13
abbrev MJ:=a iV (a iV iV)
abbrev MK:=a iV (a MJ MJ)
abbrev n1:=a iV (a MK MK)
abbrev ML:=c n1 n1
abbrev MM:=b n1 n1
abbrev MN:=c MM MM
abbrev MO:=C 643 (D 500 KY KY) (D 168 (B 228 (b (L 133 (A 57 (A 38 La nB) Lb) (A 57 (A 38 nB nB) Lb)) (c (c Lf Lf) (a (d nD nD) (a (a (f b3 (d Li Li)) (d Ll Ll)) (d Lq Lq))))) (B 114 LC LC)) (m (B 60 (A 55 (B 26 (E 12 LK LK) (E 26 (e LM LM) (A 26 (ml 31 52 0 559 34 0) (E 26 (a LN LN) (E 13 (F 12 eJ (z LQ LQ)) (E 7 (l LR LR) (e (F 7 aW (F 7 nH x0)) LU))))))) (B 25 (E 15 L0 (d (F 10 (v eO nP) (D 10 eO (v nP nP))) (c L7 L7))) (E 10 L0 (C 5 L9 L9)))) (B 36 (a (A 12 Mi Mi) (e Mm Mm)) (E 18 Mx Mx))) (b (i (f (a (d (o yD (t yD yD)) (d MA MA)) (e ME ME)) (q MI MI)) (c ML ML)) (c MN MN))))
abbrev iW:=ml 10 26 0 90 17 0
abbrev iX:=r aC dK
abbrev MP:=B 5 iX Lt
abbrev yF:=a (ml 5 13 0 0 0 5) (ml 5 13 0 0 13 0)
abbrev MQ:=b MP yF
abbrev yG:=ml 5 26 0 75 11 0
abbrev n2:=a yG yG
abbrev MR:=ml 10 13 0 60 7 0
abbrev yH:=a MR MR
abbrev iY:=a yH yH
abbrev MS:=b iY iY
abbrev yI:=a a8 a8
abbrev MT:=ml 4 8 0 24 0 1
abbrev MU:=a MT MT
abbrev MV:=b (f dI cM) MU
abbrev n3:=ml 6 13 0 18 10 0
abbrev MW:=n eF a1
abbrev MX:=O 3 aH (n eF MW)
abbrev MY:=m n3 (b MX f2)
abbrev MZ:=m n3 MY
abbrev M0:=ml 13 20 0 120 0 7
abbrev M1:=a M0 M0
abbrev M2:=a M1 M1
abbrev n4:=f aH aZ
abbrev yJ:=c n4 n4
abbrev cS:=ml 3 4 0 6 2 0
abbrev dO:=ml 2 4 0 2 3 0
abbrev cT:=u dO bA
abbrev f3:=u cS cT
abbrev f4:=ml 4 4 1 9 0 0
abbrev yK:=ml 2 4 0 0 4 0
abbrev dP:=f yK aJ
abbrev cU:=a f4 dP
abbrev M3:=k yJ (G 1 f3 cU)
abbrev n5:=ml 4 13 0 28 6 0
abbrev iZ:=ml 4 4 0 4 0 3
abbrev M4:=a iZ iZ
abbrev n6:=c M4 M4
abbrev i0:=Z 4 0 0 (U (V (U iZ))) (V n6)
abbrev bL:=d nJ nJ
abbrev i1:=e bL bL
abbrev M5:=f n5 (b i0 (a i1 i1))
abbrev yL:=ml 11 13 0 66 7 0
abbrev yM:=a yL yL
abbrev M6:=e (f M3 (f n5 M5)) (a yM yM)
abbrev M7:=ml 13 40 0 240 0 7
abbrev M8:=a M7 M7
abbrev M9:=a M8 M8
abbrev i2:=ml 2 4 0 4 0 1
abbrev dQ:=c i2 dG
abbrev Na:=ml 2 4 0 6 1 0
abbrev Nb:=c Na Na
abbrev bM:=q dQ Nb
abbrev yN:=q bM dP
abbrev yO:=f aI b2
abbrev yP:=f aI (f aI yO)
abbrev Nc:=i (g f4 yN) (a yP yP)
abbrev Nd:=ml 13 21 0 126 0 7
abbrev Nf:=a Nd Nd
abbrev Ng:=b (E 2 iY (t Nc Nc)) (a Nf Nf)
abbrev Nh:=B 4 (B 4 (E 8 (d (v iW (v iW (d MQ n2))) MS) (C 8 MS (C 6 (k yI (u MV MV)) (h MZ MZ)))) (E 4 (e M2 M2) (E 2 M6 M6))) (B 4 (d M9 M9) (o Ng Ng))
abbrev f5:=ml 5 26 0 45 17 0
abbrev Ni:=ml 2 10 0 0 10 0
abbrev Nj:=ml 2 10 0 0 0 2
abbrev n7:=f Nj aL
abbrev i3:=f Ni n7
abbrev yQ:=g aC (g aC i3)
abbrev f6:=g aC yQ
abbrev f7:=ml 5 13 0 30 7 0
abbrev n8:=a f7 f7
abbrev Nk:=a n8 n8
abbrev f8:=c Nk Nk
abbrev Nl:=a iY iY
abbrev Nm:=ml 8 12 0 60 0 3
abbrev Nn:=f dO bD
abbrev No:=b Nn Nn
abbrev Np:=b (g dH dP) No
abbrev b7:=ml 3 13 0 18 7 0
abbrev Nq:=a b7 b7
abbrev Nr:=c Nq Nq
abbrev f9:=d Nr Nr
abbrev Ns:=a f9 f9
abbrev Nt:=ml 12 13 0 72 7 0
abbrev yR:=a Nt Nt
abbrev n9:=a yR yR
abbrev Nu:=a n9 n9
abbrev oA:=f aF yA
abbrev Nv:=a oA oA
abbrev gA:=g aR aO
abbrev Nw:=O 1 dO (F 1 dO gA)
abbrev yS:=e bM bM
abbrev Nx:=b (c Nw dK) (c yS yS)
abbrev Ny:=d (k Nv (t Nx Nx)) (b n9 n9)
abbrev Nz:=x Ny Ny
abbrev pQL:=B 8 (E 2 (d (c (F 5 f5 (F 5 f5 (D 5 f5 (v f5 (v f5 (v f5 (b (H 5 dK (G 5 aC (G 5 aC m7))) f6))))))) (b f8 f8)) (b Nl Nl)) (d (c (k (a Nm Nm) (t Np Np)) (b Ns Ns)) (b Nu Nu))) (E 4 Nz Nz)
abbrev NA:=ml 6 40 0 120 0 3
abbrev oB:=a NA NA
abbrev NB:=ml 6 20 0 60 0 3
abbrev oC:=a NB NB
abbrev bN:=ml 2 6 1 5 0 0
abbrev i4:=a (ml 6 8 0 0 8 0) (ml 6 8 0 0 0 6)
abbrev NC:=ml 6 11 0 33 0 3
abbrev oD:=a NC NC
abbrev ND:=b (g bN (g aH i4)) oD
abbrev oE:=L 3 aO bK
abbrev NE:=ml 3 10 0 20 0 1
abbrev NF:=a NE NE
abbrev NG:=ml 3 20 0 40 0 1
abbrev NH:=a NG NG
abbrev yT:=ml 3 41 0 82 0 1
abbrev yU:=a yT yT
abbrev NI:=ml 4 5 0 5 0 3
abbrev NJ:=a NI NI
abbrev NK:=c NJ NJ
abbrev yV:=ml 4 10 0 10 0 3
abbrev NL:=a yV yV
abbrev NM:=b (p NK NK) (c NL NL)
abbrev NN:=ml 4 8 0 8 0 3
abbrev NO:=a NN NN
abbrev NP:=ml 4 11 0 11 0 3
abbrev NQ:=a NP NP
abbrev NR:=ml 4 22 0 22 0 3
abbrev NS:=a NR NR
abbrev NT:=l (k (a oB oB) (k (a oC oC) (A 1 ND ND))) (c (b (b (b (i (D 3 (ml 3 4 0 4 0 2) oE) yJ) (c NF NF)) (c NH NH)) (c yU yU)) (b (b NM NM) (b (p (c NO NO) (c NQ NQ)) (c NS NS))))
abbrev NU:=v NT NT
abbrev NV:=ml 3 5 0 0 0 3
abbrev eQ:=a NV (ml 3 5 0 0 5 0)
abbrev NW:=b eQ aA
abbrev gB:=ml 6 21 0 63 0 3
abbrev oF:=a gB gB
abbrev NX:=b (d NW NW) oF
abbrev eR:=g aD b5
abbrev oG:=g aR eR
abbrev NY:=b oG aA
abbrev NZ:=k (b NX NX) (k oB (k oC (t NY NY)))
abbrev N0:=i aB a0
abbrev N1:=b (d N0 N0) oD
abbrev N2:=ml 6 81 0 243 0 3
abbrev N3:=ml 7 40 0 160 0 3
abbrev dR:=c iI iI
abbrev N4:=T 0 dR dR
abbrev N5:=k dR (j iR iR)
abbrev oH:=ml 2 5 0 2 4 0
abbrev cV:=p eH bE
abbrev N6:=c cV cV
abbrev N7:=f oH N6
abbrev N8:=b N7 N7
abbrev N9:=b N8 N8
abbrev Oa:=ml 7 81 0 324 0 3
abbrev Ob:=ml 4 10 0 30 0 1
abbrev yW:=a Ob Ob
abbrev Oc:=d iM iM
abbrev yX:=e b2 Oc
abbrev Od:=e yW yX
abbrev yY:=e Od Od
abbrev Oe:=b yY yY
abbrev Of:=ml 2 5 0 10 0 0
abbrev gC:=b bZ (c Of Of)
abbrev Og:=ml 2 20 0 40 0 0
abbrev Oh:=c Og Og
abbrev Oi:=ml 2 41 0 82 0 0
abbrev Oj:=b (b (b K6 gC) Oh) (c Oi Oi)
abbrev yZ:=b KQ dR
abbrev y0:=b yZ yZ
abbrev Ok:=ml 4 16 0 32 0 2
abbrev Ol:=a Ok Ok
abbrev i5:=e m5 (a cS cS)
abbrev Om:=ml 4 15 0 30 0 2
abbrev eS:=a Om Om
abbrev On:=n Oj (h (c y0 y0) (h (b bL Ol) (b i5 eS)))
abbrev y1:=d a2 a2
abbrev Oo:=ml 7 13 0 0 13 0
abbrev y2:=a (ml 7 13 0 0 0 7) Oo
abbrev bO:=d bW bW
abbrev cW:=e bO bO
abbrev dS:=i bW cW
abbrev Op:=b dS dS
abbrev oI:=b aL aL
abbrev oJ:=b oI oI
abbrev Oq:=i aB oJ
abbrev Os:=ml 4 42 0 84 0 2
abbrev Ot:=h (b Oe Oe) (d On (b (b (i y1 y2) Op) (d Oq (a Os Os))))
abbrev Ou:=ml 4 10 0 36 1 0
abbrev y3:=f aI iM
abbrev Ov:=e (a Ou Ou) (e y3 y3)
abbrev Ow:=e Ov Ov
abbrev Ox:=b Ow Ow
abbrev Oy:=ml 2 20 0 20 0 1
abbrev Oz:=c Oy Oy
abbrev cX:=c i2 i2
abbrev cY:=W 0 a6 cX
abbrev OA:=b cY cY
abbrev OB:=b OA OA
abbrev OC:=b OB OB
abbrev OD:=b OC OC
abbrev OE:=e b4 (g dO bM)
abbrev OF:=e OE OE
abbrev OG:=b OF OF
abbrev OH:=b OG OG
abbrev oK:=b aJ eQ
abbrev OI:=b (d oK oK) oD
abbrev cZ:=ml 6 10 0 30 0 3
abbrev y4:=a cZ cZ
abbrev oL:=n aH MW
abbrev oM:=d eR eR
abbrev OJ:=i oL oM
abbrev y5:=ml 2 81 0 18 72 0
abbrev OK:=b xY oD
abbrev OL:=ml 6 41 0 123 0 3
abbrev OM:=b cV cV
abbrev ON:=ml 2 41 0 41 0 1
abbrev OO:=b (b (b OM OM) N4) (c ON ON)
abbrev OP:=c y5 OO
abbrev OQ:=d OP OP
abbrev OR:=f aW LU
abbrev OS:=ml 10 26 0 160 10 0
abbrev OT:=a OS OS
abbrev OU:=d (b (a (ml 10 12 0 60 0 5) (ml 10 12 0 60 6 0)) OR) OT
abbrev OV:=ml 20 26 0 320 10 0
abbrev y6:=f aF oA
abbrev OW:=f aF y6
abbrev OX:=g aP bL
abbrev y7:=ml 2 6 0 0 6 0
abbrev oN:=f y7 aG
abbrev i6:=f y7 oN
abbrev oO:=f oH (c oH cV)
abbrev OY:=e oO oO
abbrev OZ:=e (i OX i6) (e OY OY)
abbrev O0:=ml 2 18 0 0 18 0
abbrev y8:=f O0 b1
abbrev i7:=e b5 b5
abbrev y9:=b i7 i7
abbrev O1:=ml 2 42 0 0 42 0
abbrev O2:=f O1 Oq
abbrev i8:=f aF (d cJ cJ)
abbrev O3:=e i8 i8
abbrev eT:=d f0 f0
abbrev dT:=d a7 eT
abbrev zA:=f aF dT
abbrev oP:=f aF zA
abbrev O4:=g aF (r aF oP)
abbrev O5:=ml 9 42 0 168 0 5
abbrev O6:=ml 26 80 0 1120 0 12
abbrev O7:=ml 26 40 0 560 0 12
abbrev O8:=a O7 O7
abbrev O9:=ml 20 26 0 280 12 0
abbrev zB:=a O9 O9
abbrev i9:=ml 3 13 0 21 6 0
abbrev zC:=a i9 i9
abbrev oQ:=i oL i4
abbrev eU:=ml 2 9 0 6 6 0
abbrev Pa:=c aP i2
abbrev Pb:=p Pa dJ
abbrev Pc:=p bE aZ
abbrev zD:=d Pc Pc
abbrev Pd:=l oQ oQ
abbrev Pe:=ml 26 161 0 2254 0 12
abbrev Pf:=b (B 17 (a O6 O6) (B 17 O8 (E 17 zB (C 12 (k (l zC oQ) (e (F 2 eU (t Pb Pb)) (d zD zD))) (z Pd Pd))))) (a Pe Pe)
abbrev zE:=C 56 (B 35 (A 21 Nh Nh) (B 20 pQL (C 10 NU NU))) (A 34 (A 10 (C 6 (o (k NZ NZ) (k (f (ml 2 161 0 14 154 0) (b (b oB (b N1 N1)) (a N2 N2))) (b (k (a N3 N3) (f (k N4 N5) (b N9 N9))) (a Oa Oa)))) (h Ot Ot)) (B 5 (h (o (b Ox Ox) (d (f (k y0 (k Oz N5)) (c OD OD)) (b OH OH))) (d (d (h (b OI OI) (h oC (h y4 OJ))) (f y5 (b (b OK OK) (a OL OL)))) (f y5 (d OQ OQ)))) (h (k (e OU OU) (E 2 (a OV OV) (E 2 (e OW OW) (E 1 OZ OZ)))) (d (l (b (b (f O0 y8) (b (i b5 i6) y9)) (f O1 O2)) (n Oj On)) (b (b (i a7 (g aF O3)) (i i8 (g aF O4))) (d O2 (a O5 O5))))))) (A 17 Pf Pf))
abbrev zF:=A 133 zE zE
abbrev Pg:=d eO eO
abbrev Ph:=d Pg Pg
abbrev Pj:=ml 20 52 0 640 20 0
abbrev jA:=ml 4 6 0 12 3 0
abbrev jB:=ml 4 6 0 12 0 2
abbrev zG:=a jA jB
abbrev aX:=c eF aH
abbrev oR:=n aX i5
abbrev oS:=ml 6 10 0 30 5 0
abbrev gD:=f aE a3
abbrev Pk:=e gD gD
abbrev Pl:=d (b (s zG oR) (a cZ oS)) (b Pk Pk)
abbrev Pm:=s Pl Pl
abbrev Pn:=C 12 (a Pj Pj) (z Pm Pm)
abbrev oT:=d nT nT
abbrev Po:=d oT oT
abbrev zH:=ml 2 9 0 8 5 0
abbrev Pp:=ml 8 8 0 0 0 8
abbrev zI:=ml 11 13 0 88 5 0
abbrev zJ:=a zI zI
abbrev Pq:=e (e (F 2 zH (F 2 zH (F 2 zH (p iG aZ)))) (g cI (X 0 0 0 Pp (V Pp)))) zJ
abbrev zK:=ml 20 26 0 220 15 0
abbrev Pr:=a (E 2 Pq Pq) (a zK (a zK zK))
abbrev oU:=ml 10 26 0 130 13 0
abbrev jC:=a oU oU
abbrev Ps:=ml 5 26 0 95 7 0
abbrev zL:=d (b MP xG) (a Ps Ps)
abbrev zM:=a dT dT
abbrev Pt:=a xR zM
abbrev Pu:=a zM zM
abbrev Pv:=c dT Pu
abbrev zN:=b Pv Pv
abbrev Pw:=E 5 (A 4 Pr Pr) (d (c (v jC (v oU zL)) (b Pt Pt)) zN)
abbrev zO:=b zN zN
abbrev oV:=ml 5 26 0 65 13 0
abbrev zP:=a oV oV
abbrev Px:=a zP zP
abbrev Py:=c oV Px
abbrev Pz:=b Py Py
abbrev PA:=v (ml 10 26 0 130 0 5) zL
abbrev PB:=h b4 nF
abbrev b8:=g aD fY
abbrev PC:=b PB b8
abbrev zQ:=ml 8 52 0 248 21 0
abbrev PD:=e cT bD
abbrev gE:=f aH cR
abbrev PE:=a gE gE
abbrev oW:=c a2 a2
abbrev PF:=i (q PD PE) (c oW oW)
abbrev PG:=j PF PF
abbrev PH:=ml 19 52 0 551 23 0
abbrev PI:=a PH PH
abbrev dU:=ml 25 52 0 675 25 0
abbrev zR:=a dU dU
abbrev PJ:=a dU zR
abbrev oX:=a PJ PJ
abbrev PK:=a (d (k PG PG) (a PI PI)) oX
abbrev PL:=A 4 PK PK
abbrev PM:=D 8 PL PL
abbrev oY:=b iR (T 0 cX cX)
abbrev eV:=b oY cL
abbrev PN:=j eV eV
abbrev oZ:=b PB bY
abbrev bP:=g aD aG
abbrev o0:=g aD bP
abbrev gF:=g aD o0
abbrev PO:=a (ml 3 17 0 0 0 3) (ml 3 17 0 0 17 0)
abbrev zS:=b oZ (b gF PO)
abbrev zT:=l PN zS
abbrev PP:=ml 5 52 0 160 20 0
abbrev PQ:=ml 15 52 0 480 20 0
abbrev PR:=a PQ PQ
abbrev PS:=d (d zT (a PP PP)) PR
abbrev PT:=a (v dU PS) (a dU oX)
abbrev PU:=v PT PT
abbrev b9:=ml 3 26 0 39 13 0
abbrev zU:=ml 12 52 0 300 27 0
abbrev PV:=d (b (m (ml 3 26 0 12 22 0) oZ) (c b9 aN)) (a zU (a zU zU))
abbrev zV:=ml 26 52 0 650 27 0
abbrev PW:=a zV (a zV zV)
abbrev PX:=d (m PV PV) (a PW PW)
abbrev aY:=ml 13 52 0 351 25 0
abbrev zW:=a aY (a aY aY)
abbrev PY:=ml 3 13 0 9 10 0
abbrev PZ:=O 3 aJ oE
abbrev o1:=G 3 aJ PZ
abbrev P0:=n PY (h (c cN cN) o1)
abbrev P1:=n PY P0
abbrev o2:=H 3 aB cO
abbrev P2:=b (G 3 aD o2) aV
abbrev jD:=p nN bE
abbrev jE:=u jD jD
abbrev c0:=ml 3 3 0 0 0 3
abbrev o3:=X 0 0 0 (V c0) c0
abbrev bF:=a c0 o3
abbrev jF:=e bF bF
abbrev o4:=W 0 dL jF
abbrev jG:=ml 7 7 0 28 0 3
abbrev jH:=p bE cX
abbrev zX:=ml 5 7 0 25 2 0
abbrev gG:=a jG (e jH (a zX zX))
abbrev P3:=e (c o4 o4) gG
abbrev gH:=c cJ cJ
abbrev o5:=ml 5 15 0 45 0 2
abbrev bQ:=q a9 a9
abbrev jI:=b bQ bQ
abbrev dV:=r aO bF
abbrev gI:=ml 5 5 0 15 0 2
abbrev o6:=i (a iF iF) aB
abbrev cA:=ml 3 3 0 6 0 1
abbrev zY:=X 6 0 0 (V cA) cA
abbrev zZ:=r o6 (g a9 zY)
abbrev cB:=a gI zZ
abbrev P4:=r dV cB
abbrev aU:=c aE aE
abbrev P5:=ml 2 3 0 6 0 0
abbrev cC:=b aB (c P5 P5)
abbrev c1:=c aX cC
abbrev z0:=r cC c1
abbrev o7:=a (ml 8 8 0 40 0 3) (f (W 0 a6 aU) (g cC z0))
abbrev pQ1:=A 13 aY (A 13 aY (A 13 aY (A 13 aY (A 13 aY (A 13 aY (A 13 aY (b (C 7 (h P1 P1) (F 4 (D 3 (ml 3 26 0 36 14 0) P2) (A 4 (ml 4 26 0 48 14 0) (b (k jE jE) Ol)))) (i P3 (i gH (d (a o5 (i b5 (b i6 i6))) (g jI (i P4 o7))))))))))))
abbrev gJ:=ml 25 52 0 625 27 0
abbrev P6:=a gJ (a gJ gJ)
abbrev z1:=a P6 P6
abbrev P7:=A 77 (B 39 (a (A 24 (e Ph Ph) (E 12 Pn Pn)) (e Po Po)) (E 13 (E 13 Pw Pw) (C 13 (d zO zO) (C 13 zO (D 13 (d Pz Pz) (m (B 5 PA PA) (f (b PC aN) (a zQ (a zQ zQ))))))))) (B 45 (E 16 PM PM) (E 25 (D 10 PU PU) (A 13 (A 6 PX PX) (d (F 13 zW (D 13 aY (A 13 aY (A 13 aY pQ1)))) (a gJ (a z1 z1))))))
abbrev P8:=A 266 zF zF
abbrev z2:=ml 26 125 0 1625 0 13
abbrev P9:=ml 2 125 0 20 115 0
abbrev eW:=p dJ dR
abbrev Qa:=ml 2 16 0 16 0 1
abbrev o8:=c Qa Qa
abbrev z3:=p eW o8
abbrev Qb:=ml 2 63 0 63 0 1
abbrev Qc:=c P9 (b (b z3 z3) (c Qb Qb))
abbrev z4:=ml 6 31 0 93 0 3
abbrev jJ:=a z4 z4
abbrev Qd:=u bN bN
abbrev z5:=F 2 aH Qd
abbrev bG:=e bD bD
abbrev Qe:=ml 6 16 0 48 0 3
abbrev Qf:=b bK eQ
abbrev gK:=a (ml 3 8 0 0 0 3) (ml 3 8 0 0 8 0)
abbrev z6:=ml 6 8 0 24 0 3
abbrev o9:=a z6 z6
abbrev Qg:=e gE gE
abbrev Qh:=F 5 P9 (h (k jJ (b (b (e z5 bG) (e bG bG)) (a Qe Qe))) (h jJ (b (b (d Qf gK) o9) (b Qg Qg))))
abbrev gL:=i aB eQ
abbrev z7:=d gL gL
abbrev Qi:=ml 6 17 0 51 0 3
abbrev z8:=a Qi Qi
abbrev Qj:=b (b z7 z7) z8
abbrev Qk:=ml 6 63 0 189 0 3
abbrev z9:=a iK xO
abbrev Aa:=g aC (b aT aT)
abbrev Ab:=a f7 Aa
abbrev jK:=ml 5 5 0 10 0 3
abbrev Ac:=a jK jK
abbrev Ql:=X 10 0 0 (V jK) Ac
abbrev jL:=ml 4 5 0 10 0 2
abbrev Qm:=O 3 cS oE
abbrev Qn:=L 3 (u bA bA) Qm
abbrev Qo:=O 5 jL Qn
abbrev jM:=ml 7 13 0 49 6 0
abbrev Ad:=a jM jM
abbrev Ae:=a Ad Ad
abbrev Qp:=a jM Ae
abbrev Qq:=B 5 (b z9 z9) (B 5 z9 (b (e (F 5 Ab (B 5 (q Ql Ql) (v (ml 5 7 0 5 6 0) (G 5 jL (G 5 jL Qo))))) f8) (g Aa (e Qp Qp))))
abbrev Qr:=C 10 (A 10 (a z2 z2) (A 10 z2 (C 5 (C 5 (d Qc Qc) Qh) (C 5 (b (b Qj Qj) (a Qk Qk)) Qh)))) (C 5 Qq Qq)
abbrev Qs:=A 20 Qr Qr
abbrev Qt:=A 40 Qs Qs
abbrev Qu:=A 80 Qt Qt
abbrev Af:=ml 10 52 0 250 27 0
abbrev Ag:=c bN aH
abbrev jN:=c nH aW
abbrev Ah:=b (b (p Ag aX) jN) nY
abbrev pA:=u Ah Ah
abbrev Qv:=F 2 Ah pA
abbrev Ai:=ml 5 52 0 135 25 0
abbrev Qw:=a Ai Ai
abbrev Qx:=c Ai (a Qw Qw)
abbrev Aj:=c Qx Qx
abbrev Qy:=c (v Af (v Af (v Af (l pA Qv)))) (c Aj Aj)
abbrev Qz:=C 5 Qy Qy
abbrev jO:=ml 5 52 0 125 27 0
abbrev QA:=c yC yC
abbrev QB:=f b6 QA
abbrev pB:=g eG cY
abbrev a4:=c nH nH
abbrev QC:=G 3 aD cO
abbrev pC:=D 3 (ml 3 52 0 75 27 0) (b (b QC aA) aK)
abbrev QD:=v jO (D 3 (k QB (F 2 (ml 2 26 0 24 14 0) (b (j pB pB) a4))) pC)
abbrev jP:=ml 9 52 0 243 25 0
abbrev Ak:=a jP jP
abbrev gM:=ml 17 52 0 459 25 0
abbrev QE:=a gM gM
abbrev QF:=d (f QD (a jP (a Ak Ak))) (a gM (a QE QE))
abbrev Al:=ml 5 26 0 50 16 0
abbrev pD:=e dK dK
abbrev jQ:=g aC pD
abbrev QG:=i Qn (a jQ jQ)
abbrev QH:=a x4 x4
abbrev QI:=c QH QH
abbrev QJ:=d (F 5 Al (F 5 Al (D 5 Al (b QG (a f6 f6))))) (b QI QI)
abbrev QK:=E 5 QJ QJ
abbrev QL:=B 10 QK QK
abbrev dW:=ml 4 6 0 6 0 3
abbrev dX:=p bE bE
abbrev Am:=d dX dX
abbrev An:=a dW Am
abbrev QM:=c dW An
abbrev jR:=a (ml 4 6 0 0 6 0) (ml 4 6 0 0 0 4)
abbrev QN:=f aH jR
abbrev QO:=a QN QN
abbrev c2:=ml 6 7 0 21 0 3
abbrev bH:=d bW bO
abbrev c3:=a bH bH
abbrev Ao:=a c2 c3
abbrev QP:=ml 2 6 0 12 0 0
abbrev Ap:=c QP QP
abbrev pE:=b aB Ap
abbrev QQ:=c pE pE
abbrev QR:=b (e (i iH aT) (d QQ QQ)) y6
abbrev pF:=ml 9 26 0 117 13 0
abbrev Aq:=a pF pF
abbrev QS:=a pF Aq
abbrev QT:=l (b (g (f dW QM) (q QO QO)) (b Ao Ao)) (a QR QS)
abbrev QU:=ml 12 26 0 192 10 0
abbrev QV:=a QU QU
abbrev QW:=b iP iP
abbrev QX:=g aC QW
abbrev pG:=ml 5 15 0 30 0 3
abbrev pH:=a pG (a pG pG)
abbrev QY:=i aB cN
abbrev Ar:=b oN oN
abbrev QZ:=c Ar Ar
abbrev Q0:=g (c QY QY) (d QZ QZ)
abbrev Q1:=c (f QX (c pH pH)) (a Q0 Q0)
abbrev Q2:=ml 2 30 0 0 30 0
abbrev As:=f Q2 aK
abbrev Q3:=ml 9 30 0 120 0 5
abbrev Q4:=d As (a Q3 Q3)
abbrev At:=ml 13 15 0 120 0 5
abbrev Q5:=a c0 (a c0 c0)
abbrev Q6:=e Q5 Q5
abbrev jS:=ml 3 10 0 15 5 0
abbrev Q7:=f jS (a yV (d gC gC))
abbrev Q8:=c bN eF
abbrev gN:=p Q8 aU
abbrev Q9:=u gN gN
abbrev Ra:=A 4 Q4 (B 4 (a At (a At At)) (E 4 (g (W 0 c0 Q6) (f jS (f jS Q7))) (A 4 (ml 8 13 0 32 9 0) (o Q9 Q9))))
abbrev Au:=ml 3 6 0 12 0 1
abbrev gO:=ml 3 6 0 12 2 0
abbrev Av:=a Au gO
abbrev Aw:=b Av a2
abbrev c4:=W 0 cA bF
abbrev dY:=q c4 c4
abbrev jT:=a dL dL
abbrev Rb:=q aO jT
abbrev Rc:=j dY (O 1 Rb cU)
abbrev Rd:=F 2 Aw (t Rc Rc)
abbrev Re:=f Nj n7
abbrev jU:=ml 5 7 0 14 0 3
abbrev Ax:=a jU jU
abbrev Rf:=f b0 (a (ml 8 10 0 0 10 0) (ml 8 10 0 0 0 8))
abbrev Rg:=a Rf Rf
abbrev Rh:=q (x Rd Rd) (q (f Re (f Re (W 0 cB (c jU (a Ax Ax))))) (a Rg Rg))
abbrev Ay:=a (ml 6 12 0 36 0 3) (ml 6 12 0 36 6 0)
abbrev Ri:=n cC i5
abbrev Rj:=i Ri (a z6 (ml 6 8 0 24 4 0))
abbrev Rk:=h Ay Rj
abbrev cD:=a b9 b9
abbrev Az:=c b9 cD
abbrev AA:=d Az Az
abbrev Rl:=a Rk AA
abbrev AB:=ml 5 11 0 33 0 2
abbrev Rm:=a AB AB
abbrev bR:=b eQ aL
abbrev eX:=ml 3 15 0 15 0 2
abbrev bS:=ml 2 15 0 15 0 1
abbrev gP:=f bS fV
abbrev pI:=a (ml 3 22 0 0 0 3) (ml 3 22 0 0 22 0)
abbrev Rn:=ml 12 26 0 168 12 0
abbrev pJ:=a Rn Rn
abbrev Ro:=m (ml 3 26 0 15 21 0) xD
abbrev AC:=d AA AA
abbrev AD:=a cA cA
abbrev pK:=q AD AD
abbrev Rp:=r (W 0 cA pK) (a jK iX)
abbrev Rq:=i cB Rp
abbrev AE:=c Rq Rq
abbrev gQ:=g eG cV
abbrev AF:=d gQ (a gO gO)
abbrev dZ:=a c2 c2
abbrev AG:=a c2 (a dZ dZ)
abbrev jV:=f aE bO
abbrev Rr:=ml 4 5 0 15 0 1
abbrev AH:=a Rr Rr
abbrev Rs:=g dQ AH
abbrev Rt:=d bP Rs
abbrev pL:=a jG jG
abbrev eY:=a jG pL
abbrev jW:=a Rt eY
abbrev Ru:=E 1 AE (e (g AF AG) (g jV jW))
abbrev Rv:=A 1 Ru Ru
abbrev gR:=d aM aM
abbrev c5:=e a7 gR
abbrev jX:=g aF c5
abbrev pM:=ml 3 6 0 6 4 0
abbrev jY:=b bF bF
abbrev Rw:=f LF jY
abbrev AI:=ml 6 9 0 27 0 3
abbrev pN:=a AI AI
abbrev Rx:=a AI pN
abbrev eZ:=ml 3 7 0 7 0 2
abbrev Ry:=g eZ (b gG gG)
abbrev Rz:=a (m jX (d (b (n pM Rw) Rx) Ry)) (a (ml 13 15 0 91 8 0) (a jX jX))
abbrev gS:=ml 3 13 0 15 8 0
abbrev pO:=b o3 aL
abbrev RA:=f gS (f gS (c gS pO))
abbrev RB:=c RA RA
abbrev RC:=ml 7 9 0 42 3 0
abbrev RD:=a RC RC
abbrev AJ:=ml 9 13 0 54 7 0
abbrev AK:=a AJ (a AJ AJ)
abbrev RE:=ml 3 6 0 18 0 0
abbrev RF:=d aG (a RE RE)
abbrev RG:=b RF RF
abbrev pP:=ml 5 7 0 21 0 2
abbrev pQ:=ml 4 14 0 14 0 3
abbrev AL:=a pQ pQ
abbrev jZ:=d aA AL
abbrev AM:=ml 7 11 0 33 0 4
abbrev RH:=b (s RB (a (e (e eL i7) RD) AK)) (d (a (ml 6 15 0 66 4 0) (g dY (a RG RG))) (g pP (a jZ (i o4 (a AM (a AM AM))))))
abbrev RI:=B 25 (A 16 (s (m QT QT) (a (d oZ QV) (e Q1 Q1))) (C 8 (A 4 Ra Ra) (B 4 Rh Rh))) (A 12 (E 4 (m (l Rl (n (b (a AB Rm) (f bR (c eX gP))) Rl)) (m (d (b bD pI) pJ) (d Ro AC))) (E 2 Rv Rv)) (C 6 (h Rz Rz) (m RH RH)))
abbrev AN:=ml 9 26 0 126 12 0
abbrev RJ:=ml 6 10 0 60 0 0
abbrev RK:=f dI bZ
abbrev RL:=ml 3 9 0 6 7 0
abbrev AO:=ml 2 3 0 2 2 0
abbrev AP:=f b0 dR
abbrev RM:=g AO AP
abbrev RN:=c RM RM
abbrev RO:=e (g RK (f RL (c oK oK))) (d RN RN)
abbrev AQ:=b yH dT
abbrev pR:=d AQ AQ
abbrev AR:=a pR pR
abbrev RP:=a (a (o (m AN (b (i o2 (d aL (a RJ RJ))) y6)) (j RO RO)) AR) (a AR AR)
abbrev e0:=a (ml 3 9 0 0 0 3) (ml 3 9 0 0 9 0)
abbrev e1:=ml 4 6 0 18 0 1
abbrev RQ:=i (a e1 e1) iN
abbrev RR:=d RQ RQ
abbrev gT:=ml 6 13 0 39 0 3
abbrev pS:=a gT gT
abbrev RS:=a (e (b (E 2 aB iG) e0) RR) (d (g aT (a gT (a pS pS))) (g jU (b jW jW)))
abbrev RT:=E 2 RS RS
abbrev RU:=a aY (a zW zW)
abbrev RV:=C 15 (B 5 RP RP) (D 7 (B 4 RT RT) (c (C 4 Qv (o pA pA)) (c RU RU)))
abbrev RW:=A 25 RV RV
abbrev e2:=ml 52 65 0 1755 0 25
abbrev RX:=ml 8 52 0 256 20 0
abbrev RY:=ml 22 52 0 704 20 0
abbrev RZ:=ml 10 52 0 320 20 0
abbrev R0:=ml 9 26 0 144 10 0
abbrev R1:=d Me (a R0 R0)
abbrev R2:=C 6 (d zT (a RZ RZ)) (h R1 R1)
abbrev R3:=A 13 e2 (E 11 (d (d PN (a RX RX)) (a RY RY)) R2)
abbrev AS:=a e2 e2
abbrev R4:=a e2 AS
abbrev R5:=a R4 R4
abbrev R6:=a (A 13 R3 R3) (a e2 (a R5 R5))
abbrev R7:=a AS AS
abbrev R8:=a e2 (a R7 R7)
abbrev R9:=ml 2 22 0 0 22 0
abbrev j0:=i aB oI
abbrev Sa:=ml 9 22 0 88 0 5
abbrev pT:=d (f R9 j0) (a Sa Sa)
abbrev Sb:=g aF (g aF pT)
abbrev Sc:=ml 4 7 0 21 0 1
abbrev Sd:=a Sc Sc
abbrev AT:=b (f bN cR) Sd
abbrev AU:=a n5 n5
abbrev Se:=c AT AU
abbrev Sf:=t Se Se
abbrev Sg:=ml 13 16 0 96 0 7
abbrev AV:=a Sg Sg
abbrev Sh:=E 2 (a Sb Sb) (i Sf (a AV AV))
abbrev Si:=x Sh Sh
abbrev Sj:=A 4 Si Si
abbrev Sk:=L 8 Sj Sj
abbrev pU:=ml 33 52 0 891 25 0
abbrev Sl:=a pU pU
abbrev AW:=a pU (a Sl Sl)
abbrev Sm:=k Nv Sf
abbrev Sn:=x Sm Sm
abbrev So:=D 4 Sn Sn
abbrev AX:=k yI (u AT AT)
abbrev Sp:=F 4 (ml 4 52 0 108 25 0) (k AX AX)
abbrev AY:=ml 4 26 0 52 0 2
abbrev AZ:=ml 4 8 0 16 0 2
abbrev A0:=b Nw (a (ml 4 8 0 16 4 0) AZ)
abbrev A1:=j A0 A0
abbrev Sq:=x AY A1
abbrev Sr:=G 1 bQ cU
abbrev j1:=f aW a4
abbrev A2:=ml 3 13 0 26 0 1
abbrev Ss:=a A2 A2
abbrev e3:=ml 3 5 1 8 0 0
abbrev c6:=ml 3 5 0 9 2 0
abbrev pV:=a c6 c6
abbrev St:=g (c e3 pV) (a (ml 5 10 0 25 5 0) i3)
abbrev pRP:=A 33 AW (A 33 pU (C 17 (B 8 So So) (A 17 gM (A 17 gM (A 17 gM (C 9 (D 4 Sp Sp) (y jP (y jP (C 5 (k Sq (b (j Sr Sr) (c j1 j1))) (k (D 3 QB (b (D 3 gS xC) (c A2 Ss))) (j St St)))))))))))
abbrev Su:=E 387 (D 160 Qu Qu) (E 117 (L 100 (A 100 (A 50 (E 10 Qz Qz) (A 40 (E 5 QF QF) (C 20 QL QL))) (C 50 RI RI)) (L 50 RW RW)) (L 65 (A 26 R6 R6) (A 65 (a e2 (a R8 R8)) (E 33 (E 16 Sk Sk) (A 33 (a AW AW) pRP)))))
abbrev gU:=ml 13 25 0 175 0 6
abbrev A3:=a gU gU
abbrev j2:=a A3 A3
abbrev Sv:=a gU j2
abbrev Sw:=a Sv Sv
abbrev j3:=c Sw Sw
abbrev Sx:=e j3 j3
abbrev Sy:=ml 5 11 0 35 4 0
abbrev pW:=e a9 a9
abbrev Sz:=r aP pW
abbrev j4:=p eH dJ
abbrev A4:=d j4 j4
abbrev SA:=ml 13 14 0 126 0 4
abbrev pX:=a gU A3
abbrev j5:=a pX pX
abbrev SB:=c (a (i (E 2 (a Sy Sy) (e (E 1 Sz Sz) (e A4 A4))) (a SA SA)) j5) (a j5 j5)
abbrev pY:=q aO aO
abbrev A5:=G 3 cS o1
abbrev pZ:=h (e pY pY) A5
abbrev A6:=ml 7 13 0 56 5 0
abbrev p0:=a A6 (a A6 A6)
abbrev p1:=e p0 p0
abbrev A7:=a j2 j2
abbrev SC:=a gU A7
abbrev SD:=e SC SC
abbrev p2:=f gU j3
abbrev SE:=e p2 p2
abbrev e4:=ml 25 26 0 325 13 0
abbrev j6:=a e4 e4
abbrev j7:=a j6 j6
abbrev p3:=a e4 j7
abbrev p4:=a p3 p3
abbrev p5:=a p4 p4
abbrev p6:=a (ml 4 13 0 0 13 0) (ml 4 13 0 0 0 4)
abbrev A8:=c dI aC
abbrev d0:=p A8 bC
abbrev SF:=k p6 (t d0 d0)
abbrev p7:=ml 7 26 0 105 11 0
abbrev p8:=a p7 p7
abbrev A9:=ml 14 26 0 210 11 0
abbrev SG:=a A9 A9
abbrev p9:=d (d SF p8) SG
abbrev Ba:=a j7 j7
abbrev SH:=a p9 Ba
abbrev SI:=c bB bB
abbrev Bb:=a e4 j6
abbrev SJ:=a Bb Bb
abbrev SK:=a e4 Ba
abbrev Bc:=a e4 p5
abbrev SM:=a zR zR
abbrev qA:=a dU SM
abbrev Bd:=a qA qA
abbrev qB:=a Bd Bd
abbrev SN:=b cR cR
abbrev gV:=ml 3 6 0 9 3 0
abbrev Be:=a gV gV
abbrev SO:=j (f dF SN) (b (f bN Be) yS)
abbrev qC:=b cJ cJ
abbrev SP:=b SO (f b6 qC)
abbrev SQ:=A 1 SP SP
abbrev Bf:=ml 13 21 0 147 0 6
abbrev SR:=a Bf Bf
abbrev j8:=a SR SR
abbrev SS:=a j8 j8
abbrev SU:=e SS SS
abbrev qD:=ml 43 52 0 1075 27 0
abbrev SV:=a qD (a qD qD)
abbrev SW:=a SV SV
abbrev SX:=a SW SW
abbrev j9:=ml 3 5 0 5 0 2
abbrev Bg:=a j9 j9
abbrev c7:=c j9 Bg
abbrev qE:=b c7 c7
abbrev Bh:=b qE qE
abbrev e5:=ml 3 9 0 9 0 2
abbrev kA:=a e5 e5
abbrev cE:=c e5 kA
abbrev Bi:=ml 3 11 0 11 0 2
abbrev SY:=p cE (c Bi (a Bi Bi))
abbrev Bj:=ml 3 41 0 41 0 2
abbrev SZ:=b (b (b (b (p c7 c7) qE) Bh) (b Bh Bh)) (b (b SY SY) (c Bj (a Bj Bj)))
abbrev S0:=ml 2 40 0 40 0 1
abbrev S1:=b (b (b yZ Oz) (c S0 S0)) OO
abbrev S2:=f S1 (b (b oJ oJ) (b oJ (b (g aD b1) pI)))
abbrev Bk:=ml 3 5 0 10 0 1
abbrev Bl:=a Bk Bk
abbrev S3:=c Bk Bl
abbrev qF:=b S3 S3
abbrev Bm:=b qF qF
abbrev S4:=c e5 yO
abbrev Bn:=ml 3 11 0 22 0 1
abbrev S5:=a Bn Bn
abbrev S6:=c Bn S5
abbrev S7:=b S4 S6
abbrev S8:=b (b (b (b (c jS aL) qF) Bm) (b Bm Bm)) (b (b S7 S7) (c yT yU))
abbrev S9:=ml 2 10 0 20 0 0
abbrev Ta:=c S9 S9
abbrev Tb:=ml 2 40 0 80 0 0
abbrev Tc:=ml 2 81 0 144 9 0
abbrev Td:=b xF yF
abbrev Te:=ml 5 26 0 70 12 0
abbrev Tf:=ml 10 26 0 140 12 0
abbrev Tg:=e (d (d Td (a Te Te)) (a Tf Tf)) zB
abbrev Th:=e pR pR
abbrev Ti:=b Th Th
abbrev c8:=ml 6 6 0 18 0 3
abbrev Tj:=m c8 Ri
abbrev Tk:=m c8 (m c8 Tj)
abbrev kB:=ml 6 14 0 42 0 3
abbrev Tl:=f bN m0
abbrev Tm:=u Tl Tl
abbrev Tn:=a oV zP
abbrev Bo:=c Tn Tn
abbrev Bp:=ml 26 41 0 533 0 13
abbrev To:=a Bp (a Bp Bp)
abbrev Tp:=A 23 (d (f SZ (a (ml 7 161 0 483 0 4) (f S1 S2))) (d (c SZ S8) (f S8 (a (ml 7 161 0 644 0 3) (f (b (b (b (b gC Ta) Oh) (c Tb Tb)) (c Tc Tc)) S2))))) (B 13 (a (B 5 Tg Tg) (a Ti Ti)) (b (e (d (c (B 7 (h Tk Tk) (w kB (w kB (B 4 Tj (E 2 Tm Tm))))) Bo) f1) (d f1 f1)) (a To To)))
abbrev Tq:=C 23 Tp Tp
abbrev Bq:=d qA qA
abbrev Br:=a Bq Bq
abbrev Bs:=a Br Br
abbrev qG:=i aB (b iO iO)
abbrev Tr:=ml 9 50 0 200 0 5
abbrev Ts:=ml 13 50 0 350 0 6
abbrev Tt:=d (d (f (ml 2 50 0 0 50 0) qG) (a Tr Tr)) (a Ts Ts)
abbrev Bt:=c aR aD
abbrev Bu:=E 1 Bt Bt
abbrev Tu:=a AZ AZ
abbrev Tv:=b Ae Ae
abbrev Tw:=ml 13 14 0 98 0 6
abbrev Bv:=a Tw Tw
abbrev Tx:=a Bv Bv
abbrev Ty:=e Tx Tx
abbrev qH:=ml 13 27 0 189 0 6
abbrev Bw:=a qH qH
abbrev Bx:=a Bw Bw
abbrev Tz:=d Bx Bx
abbrev TA:=a (ml 3 50 0 0 0 3) (ml 3 50 0 0 50 0)
abbrev TB:=c TA TA
abbrev TC:=c TB TB
abbrev TD:=b pX pX
abbrev TE:=d (f (a (ml 6 50 0 0 50 0) (a (ml 6 50 0 0 0 6) (f qG (c qG qG)))) (c TC TC)) (a TD TD)
abbrev TF:=a (x (a Tt Tt) (i (d (f (b (i Bu Tu) eS) Tv) Ty) Tz)) (a TE TE)
abbrev TG:=D 2 TF TF
abbrev kC:=a (ml 6 7 0 0 7 0) (ml 6 7 0 0 0 6)
abbrev TH:=b nW kC
abbrev TI:=d eI eI
abbrev TJ:=b TH TI
abbrev By:=O 3 aH (n aH eL)
abbrev qI:=b By kC
abbrev Bz:=p Ag Kt
abbrev BA:=T 1 eE Bz
abbrev BB:=p BA nY
abbrev BC:=u BB BB
abbrev qJ:=F 2 BB BC
abbrev TK:=ml 26 26 0 442 0 9
abbrev TL:=ml 9 26 0 182 0 2
abbrev TM:=ml 14 26 0 234 0 5
abbrev BD:=ml 50 52 0 1350 25 0
abbrev d1:=ml 41 52 0 1025 27 0
abbrev TN:=a d1 d1
abbrev TO:=a d1 TN
abbrev BE:=a TO TO
abbrev TP:=a BE BE
abbrev TQ:=a d1 (a TP TP)
abbrev TR:=D 23 Tq (B 15 (L 8 (a Bs Bs) (L 4 TG TG)) (q (a (a (a (a (d (C 6 (l (h TJ (b qI TI)) qJ) (l qJ qJ)) (e (a TK TK) (d (d aN (a TL TL)) (a TM TM)))) (a BD (a BD BD))) Bq) Br) Bs) (c TQ TQ)))
abbrev TS:=b AQ jC
abbrev TT:=d TS TS
abbrev TU:=d TT TT
abbrev TV:=ml 20 52 0 660 19 0
abbrev TW:=ml 4 13 0 40 3 0
abbrev BF:=b aJ e0
abbrev TX:=l (b f0 (a TW TW)) (b qI (d BF BF))
abbrev TY:=l TX TX
abbrev TZ:=C 12 (a TV TV) (z TY TY)
abbrev qK:=a f7 n8
abbrev BG:=d qK qK
abbrev T0:=b (b (a BG BG) cQ) f1
abbrev T1:=d T0 T0
abbrev T2:=d T1 T1
abbrev T3:=ml 26 39 0 507 0 13
abbrev T4:=b (b bK cN) PO
abbrev T5:=d (d T4 cD) iT
abbrev T6:=ml 5 9 0 27 0 2
abbrev gW:=c w4 w4
abbrev T7:=f aH bG
abbrev T8:=l (p bX gW) (h (e T7 T7) OJ)
abbrev T9:=b pN (a (ml 6 12 0 0 12 0) (ml 6 12 0 0 0 6))
abbrev Ua:=m (z (a T3 T3) (s T5 T5)) (h O8 (s zB (e (l (b (a T6 T6) (f dF (a (ml 4 12 0 0 12 0) (ml 4 12 0 0 0 4)))) T8) (f (ml 2 21 0 12 15 0) (d T9 T9)))))
abbrev Ub:=C 9 Ua Ua
abbrev Uc:=t bA bA
abbrev qL:=a (ml 4 9 0 0 9 0) (ml 4 9 0 0 0 4)
abbrev Ud:=b Uc qL
abbrev Ue:=k Ud Ud
abbrev Uf:=ml 21 52 0 567 25 0
abbrev Ug:=ml 42 52 0 1134 25 0
abbrev Uh:=B 45 (a (A 24 (e TU TU) (E 12 TZ TZ)) (e T2 T2)) (A 27 Ub (A 18 (e (d (d (C 5 (B 4 (a (ml 4 26 0 0 26 0) (ml 4 26 0 0 0 4)) Ue) (b Td (a (ml 5 26 0 0 0 5) (ml 5 26 0 0 26 0)))) Ak) (a Uf Uf)) (a Ug Ug)) Ub))
abbrev Ui:=A 69 Tq Uh
abbrev Uj:=ml 5 6 0 18 0 2
abbrev Uk:=ml 5 14 0 42 0 2
abbrev Ul:=b (k (a Uj Uj) (o aZ z5)) (a Uk Uk)
abbrev Um:=A 4 oU (o Ul Ul)
abbrev kD:=a jC jC
abbrev BH:=a kD kD
abbrev Un:=a (a (C 4 Um Um) (d kD kD)) (d BH BH)
abbrev Uo:=E 8 Un Un
abbrev Up:=B 16 Uo Uo
abbrev Uq:=ml 2 8 1 7 0 0
abbrev Ur:=j eE (T 1 aX (c Uq cI))
abbrev Us:=L 1 dH dH
abbrev Ut:=b (O 2 Nb Us) a3
abbrev Uu:=ml 13 14 0 112 0 5
abbrev BI:=ml 13 17 0 119 0 6
abbrev Uv:=a BI BI
abbrev Uw:=g Ab (a BI (a Uv Uv))
abbrev Ux:=g gE (c (g dG nA) (e yN yN))
abbrev Uy:=c bO bO
abbrev qM:=ml 6 7 0 12 5 0
abbrev Uz:=l (b Ux Ux) (h (e Uy Uy) (e (m qM (m qM (G 3 aH nW))) c3))
abbrev UA:=m Uz Uz
abbrev UB:=A 12 (a (d (o Ur (k a8 Ut)) (e c5 (a Uu Uu))) (e Uw Uw)) (E 6 UA UA)
abbrev BJ:=b bG bG
abbrev BK:=p bF cE
abbrev BL:=ml 5 11 0 55 0 0
abbrev UC:=p bE bX
abbrev UD:=c UC UC
abbrev UE:=e (g NV (a BL (a BL BL))) (a (ml 8 12 0 36 0 5) (d UD UD))
abbrev UF:=a fZ (a fZ f6)
abbrev UG:=ml 3 5 0 6 3 0
abbrev UH:=i (L 1 oO (u UG (A 1 UG RK))) (q i0 i0)
abbrev UI:=E 2 (d UF UF) (t UH UH)
abbrev UJ:=ml 8 13 0 56 6 0
abbrev UK:=a UJ UJ
abbrev UM:=d (W 0 a6 gW) UK
abbrev UN:=a UM UM
abbrev UO:=ml 7 10 0 30 0 4
abbrev UP:=E 2 (g jB (a pN pN)) (x (a UO UO) (i Kv cW))
abbrev UQ:=A 4 (e UN UN) (E 2 UP UP)
abbrev UR:=r aI (f aI (f aI iN))
abbrev US:=d fV fV
abbrev BM:=d fV US
abbrev UT:=f bS BM
abbrev BN:=ml 5 13 0 39 0 2
abbrev BO:=ml 12 13 0 60 8 0
abbrev UU:=ml 6 13 0 48 5 0
abbrev BP:=a UU UU
abbrev d2:=a gT aM
abbrev UV:=b (a BO BO) gR
abbrev UW:=ml 5 9 0 36 0 1
abbrev UX:=f dF BJ
abbrev UY:=ml 9 13 0 90 3 0
abbrev BQ:=b eQ aG
abbrev BR:=d BQ BQ
abbrev UZ:=e (l (b (a UW UW) UX) T8) (e (a UY UY) (e eE (e BR BR)))
abbrev BS:=f c6 dV
abbrev e6:=ml 3 4 0 3 3 0
abbrev U0:=a e6 e6
abbrev U1:=q U0 U0
abbrev U2:=b BS (b U1 U1)
abbrev U3:=b yR gR
abbrev U4:=B 30 (E 15 UB UB) (E 15 (A 8 (A 4 (l (a (ml 8 26 0 80 16 0) (b (d BJ BJ) (a (ml 8 14 0 56 7 0) (ml 8 14 0 56 0 4)))) (b (s (c BK BK) (n BK (k cU (j cU cU)))) UE)) (E 2 UI UI)) (E 4 UQ UQ)) (y (l (m (b (r pE UR) (f bS (f bS UT))) (f (b P0 (a BN (a BN BN))) Bo)) (a (b (m BO (d qI BP)) (d d2 d2)) (a UV UV))) (m (m UZ UZ) (d (n (b U2 U2) (a iC (b (a n3 n3) aM))) (a U3 U3)))))
abbrev qN:=ml 6 6 0 0 0 6
abbrev U5:=X 0 0 0 qN (V qN)
abbrev U6:=ml 6 26 0 108 8 0
abbrev BT:=ml 2 5 0 4 3 0
abbrev BU:=F 1 BT jD
abbrev U7:=F 1 BT BU
abbrev U8:=i U7 (f eU zD)
abbrev U9:=ml 8 26 0 144 8 0
abbrev BV:=o (d (b qI (b U5 dZ)) (a U6 U6)) (d (j U8 U8) (a U9 U9))
abbrev Va:=a (a BV Bb) p3
abbrev BW:=a Va p4
abbrev Vb:=L 5 BW BW
abbrev Vc:=E 10 Vb Vb
abbrev Vd:=a (x p9 p9) SJ
abbrev Ve:=A 4 Vd Vd
abbrev Vf:=L 5 Ve BW
abbrev Vg:=L 5 Ve (a Va (a e4 p4))
abbrev Vh:=D 345 (A 115 Ui Ui) (A 161 (B 120 (C 32 Up Up) (C 60 U4 U4)) (A 92 Uh (B 52 (E 20 Vc Vc) (E 26 (E 13 Vf Vf) (E 13 Vg Vg)))))
abbrev Vi:=ml 26 42 0 588 0 12
abbrev Vj:=ml 21 26 0 294 12 0
abbrev BX:=ml 6 26 0 84 12 0
abbrev Vk:=ml 26 44 0 616 0 12
abbrev Vl:=ml 6 13 0 42 6 0
abbrev Vm:=a Vl Vl
abbrev Vn:=d (i dH (a (ml 4 11 0 0 11 0) (ml 4 11 0 0 0 4))) Vm
abbrev Vo:=d (j Vn Vn) pJ
abbrev BY:=B 4 (h (a Vi Vi) (s (a Vj Vj) (d (d (b TH Mc) (a BX BX)) pJ))) (B 4 (a Vk Vk) (E 2 Vo Vo))
abbrev qO:=ml 26 175 0 2275 0 13
abbrev qP:=w BY (w qO BY)
abbrev BZ:=a BY (a qO (a qO qO))
abbrev Vp:=w qP BZ
abbrev qQ:=A 14 Vp (w BZ BZ)
abbrev Vq:=D 35 qQ qQ
abbrev Vr:=D 70 Vq Vq
abbrev Vs:=A 14 qP qP
abbrev gX:=ml 6 26 0 72 14 0
abbrev Vt:=a c8 c8
abbrev Vu:=m gX (b (i a1 Vt) z8)
abbrev B0:=ml 3 7 0 21 0 0
abbrev qR:=p Q6 (c B0 (a B0 B0))
abbrev qS:=c qR qR
abbrev B1:=c qS qS
abbrev Vv:=b B1 B1
abbrev kE:=ml 11 13 0 77 6 0
abbrev B2:=a kE kE
abbrev qT:=a kE B2
abbrev qU:=a qT qT
abbrev B3:=ml 13 23 0 161 0 6
abbrev Vw:=a B3 (a B3 B3)
abbrev Vx:=a Vw Vw
abbrev B4:=d qS qS
abbrev B5:=a B4 B4
abbrev Vy:=b B5 B5
abbrev Vz:=d (c (m gX Vu) Vv) Vy
abbrev B6:=s Vz Vz
abbrev VA:=C 91 (D 35 (A 28 Vs Vs) qQ) (D 56 qQ (A 35 Vp (A 21 qP (B 12 (z (e (d (c Vu Vv) (b qU qU)) (e Vx Vx)) B6) (z B6 B6)))))
abbrev VB:=C 364 (D 140 Vr Vr) (A 182 VA VA)
abbrev pSI:=E 1288 (C 1150 (F 138 (B 9 (C 7 (h (B 4 (c Sx Sx) (L 4 (q j3 j3) (L 2 SB SB))) (b (q (a (a (d (d (h (c nO nO) pZ) (b p0 p0)) (e p1 p1)) (e j5 j5)) SD) (q p2 p2)) (c SE SE))) (h (B 4 (q p5 p5) (L 4 p5 (x SH SH))) (b (q (a (a (d (d (h SI pZ) (a p7 p8)) (a A9 SG)) SJ) SK) Bc) (q Bc Bc)))) (B 5 (E 4 (c qB qB) (D 4 qB (a (f (D 2 SQ SQ) (b SU SU)) (a oX oX)))) (e (c (a (a PS SM) (a dU Bd)) (a dU qB)) (a qD (a SX SX))))) (B 69 TR TR)) (B 575 Vh Vh)) (E 644 VB VB)
abbrev B7:=ml 3 12 0 24 4 0
abbrev VC:=ml 2 14 0 8 10 0
abbrev B8:=c eN aW
abbrev VD:=u VC B8
abbrev B9:=ml 4 26 0 78 0 1
abbrev VE:=b (F 1 nU (u nU (j (a (ml 3 12 0 24 0 1) B7) VD))) (a B9 nZ)
abbrev VF:=d cK m4
abbrev VG:=ml 12 26 0 216 8 0
abbrev VH:=b (d VF VF) (a VG VG)
abbrev VI:=a VH VH
abbrev bI:=ml 13 52 0 325 27 0
abbrev VJ:=a bI bI
abbrev VK:=ml 4 10 0 20 0 2
abbrev VL:=i xJ (a VK VK)
abbrev qV:=ml 4 28 0 56 0 2
abbrev VM:=a qV qV
abbrev VN:=A 13 bI (A 13 bI (A 13 bI (A 13 bI (A 13 bI (A 13 bI (A 13 bI (A 13 bI (A 13 bI (C 7 (D 3 pC pC) (F 4 pC (A 4 (ml 4 52 0 100 27 0) (b (k VL VL) VM))))))))))))
abbrev VO:=ml 6 52 0 192 20 0
abbrev Ca:=ml 3 52 0 51 35 0
abbrev VP:=i aB gK
abbrev VQ:=b VP aV
abbrev VR:=a jO (a jO jO)
abbrev Cb:=f (n Ca (D 3 Ca (m Ca (b PC VQ)))) (c VR VR)
abbrev VS:=m (d zS (a VO VO)) Cb
abbrev Cc:=ml 6 14 0 42 7 0
abbrev VT:=a kB Cc
abbrev kF:=c aM nR
abbrev qW:=d kF kF
abbrev qX:=ml 3 13 0 24 5 0
abbrev VU:=c qX (a qX qX)
abbrev VV:=c VU VU
abbrev VW:=d VV VV
abbrev kG:=a m8 xH
abbrev Cd:=d kG kG
abbrev VX:=c qU qU
abbrev VY:=D 3 (f (b (i c1 (e Am Am)) VT) (b qW (a VW VW))) (c (f P2 (b Cd Cd)) (b VX VX))
abbrev qY:=D 18 (D 13 (f (t VE VE) (a VI VI)) (F 13 VJ (D 13 bI VN))) (D 6 (C 6 VS VS) (h VY VY))
abbrev Ce:=D 33 qY qY
abbrev qZ:=C 6 (d (D 5 jO QD) Aj) (l Cb Cb)
abbrev Cf:=A 11 qZ qZ
abbrev VZ:=e j2 j2
abbrev V0:=ml 25 26 0 350 12 0
abbrev V1:=a V0 V0
abbrev V2:=ml 13 13 0 130 0 3
abbrev V3:=i (e (l (c dF dF) (n dF (b bK e0))) (e f2 f2)) (a V2 V2)
abbrev q0:=ml 3 15 0 30 0 1
abbrev q1:=a q0 q0
abbrev V4:=b AP q1
abbrev V5:=r bN eM
abbrev q2:=b cM cM
abbrev q3:=d q2 q2
abbrev V6:=ml 13 15 0 165 0 2
abbrev V7:=ml 12 13 0 96 5 0
abbrev V8:=a V7 V7
abbrev V9:=a V8 V8
abbrev Wa:=ml 7 26 0 112 10 0
abbrev Wb:=a Wa Wa
abbrev Wc:=d Md Wb
abbrev Wd:=E 11 (L 5 (A 6 (e A7 A7) (A 6 VZ (A 6 V1 (s V3 V3)))) (a (a (a (e (C 5 (d V4 V4) (F 5 (ml 2 25 0 10 20 0) (h (j V5 V5) (b (d a1 cN) dZ)))) (i (g b0 (e q3 q3)) (a V6 V6))) V1) VZ) SD)) (L 5 (A 6 Ba (A 6 j7 (C 6 (b V9 V9) (m Wc Wc)))) (a (a (a BV j6) j7) SK))
abbrev We:=B 143 (E 66 Ce Ce) (E 77 Ce (D 22 (A 33 Cf (A 22 qZ (A 11 R2 qZ))) Wd))
abbrev Wf:=E 55 (D 33 (A 22 Cf Cf) qY) (D 22 qY Wd)
abbrev Wg:=D 132 Wf Wf
abbrev e7:=ml 3 9 0 18 0 1
abbrev gY:=ml 3 9 0 18 3 0
abbrev Cg:=c gY (a gY gY)
abbrev Wh:=ml 9 15 0 0 0 9
abbrev Wi:=ml 9 15 0 0 15 0
abbrev Wj:=a Wh Wi
abbrev Wk:=a Wh Wj
abbrev Wl:=f (b e0 bB) (i (f e7 (f e7 (f e7 Cg))) Wk)
abbrev d3:=r aE bH
abbrev Ch:=g aE d3
abbrev q4:=g aE Ch
abbrev Wm:=g aE q4
abbrev e8:=c cC cC
abbrev Wn:=g yK e8
abbrev Ci:=ml 7 7 0 35 0 2
abbrev q5:=a Ci Ci
abbrev kH:=a (e (b zY (c dO dQ)) Wn) q5
abbrev q6:=ml 7 7 0 14 0 5
abbrev Wo:=a q6 q6
abbrev Wp:=a q6 Wo
abbrev q7:=q cT aJ
abbrev d4:=c aG aG
abbrev q8:=f aG d4
abbrev kI:=g gV q8
abbrev Cj:=a e1 e8
abbrev Wq:=f e1 (c e1 Cj)
abbrev Wr:=g e1 (e Wq Wq)
abbrev Ck:=D 3 (a Wl Wl) (H 3 (f (g aE Wm) (g kH (c q6 (a Wp Wp)))) (a (d (H 2 q7 (E 1 q7 q7)) (e kI kI)) (e Wr Wr)))
abbrev Ws:=h Ck Ck
abbrev Wt:=D 6 Ws Ws
abbrev Wu:=n b7 MY
abbrev q9:=ml 13 13 0 91 0 6
abbrev Cl:=a q9 q9
abbrev kJ:=a q9 Cl
abbrev gZ:=ml 7 7 0 21 0 4
abbrev kK:=e cR cR
abbrev Wv:=E 1 (g aG Rx) (i (O 1 c4 cU) (a gZ (f (ml 2 7 0 2 6 0) (g aH kK))))
abbrev Ww:=e e8 e8
abbrev rA:=c qK qK
abbrev Wx:=c (h Ay (i By Ww)) (b rA rA)
abbrev kL:=ml 13 15 0 90 0 7
abbrev Cm:=a kL kL
abbrev g0:=a kL Cm
abbrev rB:=a g0 g0
abbrev Wy:=e rB rB
abbrev Wz:=ml 7 12 0 63 3 0
abbrev d5:=ml 7 13 0 42 7 0
abbrev Cn:=a d5 d5
abbrev kM:=a d5 Cn
abbrev rC:=a kM kM
abbrev Cp:=ml 13 13 0 78 0 7
abbrev WA:=a Cp Cp
abbrev WB:=a Cp WA
abbrev WC:=a WB WB
abbrev WD:=g (a (e (b nW kK) (a Wz Wz)) (c rC rC)) (a WC WC)
abbrev rD:=ml 22 26 0 308 12 0
abbrev g1:=b bZ m0
abbrev WE:=ml 2 11 0 22 0 0
abbrev rE:=b g1 (c WE WE)
abbrev WF:=f rE (c rE rE)
abbrev Cq:=G 3 eF MX
abbrev WG:=ml 11 14 0 88 6 0
abbrev WH:=ml 13 22 0 154 0 6
abbrev WI:=a WH WH
abbrev WJ:=a WI WI
abbrev WK:=a WJ WJ
abbrev WL:=c WK WK
abbrev WM:=B 25 (D 12 Wt Wt) (L 11 (A 6 (m (E 2 (i (n b7 (n b7 Wu)) kJ) (E 1 Wv Wv)) (d Wx Wy)) (s WD WD)) (c (A 11 rD (A 11 rD (A 11 rD (A 11 rD (E 11 (d WF WF) (e (C 6 (b m7 (a (ml 5 7 0 0 0 5) (ml 5 7 0 0 7 0))) (h Cq Cq)) (a WG WG))))))) (q WL WL)))
abbrev WN:=D 49 WM WM
abbrev rF:=c yG (a n2 n2)
abbrev kN:=ml 6 13 0 30 8 0
abbrev WO:=i oL o9
abbrev WP:=c (m kN (m kN (m kN WO))) RB
abbrev g2:=ml 10 26 0 110 15 0
abbrev Cr:=a oS oS
abbrev WQ:=ml 10 15 0 75 0 5
abbrev WR:=a WQ WQ
abbrev WS:=a g2 (a g2 g2)
abbrev WT:=C 5 (D 6 (d rF rF) (h WP WP)) (c (v g2 (v g2 (v g2 (b (e nE Cr) WR)))) (a WS WS))
abbrev WU:=ml 22 26 0 176 18 0
abbrev WV:=ml 13 22 0 286 0 0
abbrev rG:=b (a WU WU) (e pT (a WV WV))
abbrev WW:=b x2 b8
abbrev Cs:=d b8 b8
abbrev WX:=b Mb Cs
abbrev WY:=ml 11 52 0 440 12 0
abbrev WZ:=d SF n2
abbrev rH:=ml 11 26 0 165 11 0
abbrev Ct:=a rH rH
abbrev W0:=d WZ Ct
abbrev W1:=A 4 (ml 20 52 0 500 27 0) (k W0 W0)
abbrev W2:=ml 4 13 0 32 5 0
abbrev Cu:=a W2 W2
abbrev W3:=c Cu Cu
abbrev rI:=b c1 c1
abbrev W4:=b m0 cC
abbrev W5:=c W4 W4
abbrev kO:=Z 1 0 0 (U (V fU)) dQ
abbrev g3:=a c8 (e kO (g yK dK))
abbrev g4:=ml 4 4 0 12 0 1
abbrev Cv:=W 0 g4 n6
abbrev kP:=a g4 g4
abbrev W6:=b (b (g bA kP) a3) a8
abbrev W7:=ml 16 52 0 480 22 0
abbrev W8:=ml 10 26 0 80 18 0
abbrev W9:=b (a W8 W8) (f cK (d nZ nZ))
abbrev Xa:=d W9 W9
abbrev Cw:=l (A 4 W1 W1) (F 2 (b (c (f eJ cD) (b W3 W3)) (b (f rI (c W5 W5)) (i (a c8 g3) (f (ml 4 8 0 24 2 0) (q Cv Cv))))) (a (d (j W6 W6) (a W7 W7)) (a Xa Xa)))
abbrev Xb:=A 11 Cw Cw
abbrev Cx:=A 22 (C 11 (B 11 WT WT) (A 11 rG (A 11 rG (A 11 rG (a (d (C 6 (n L3 (b WW (b b8 b8))) (h WX WX)) (a WY WY)) rG))))) Xb
abbrev Xc:=E 55 Cx Cx
abbrev Xd:=ml 9 21 0 0 0 9
abbrev Xe:=ml 9 21 0 0 21 0
abbrev Xf:=a Xd Xe
abbrev Xg:=ml 3 11 0 21 4 0
abbrev rJ:=d cE cE
abbrev Cy:=ml 11 11 0 44 0 7
abbrev Xh:=h (f (b a0 aA) (a Xd Xf)) (b (O 3 Xg (s (W 0 cA cE) (f (h aO xU) (g gO rJ)))) (a Cy (a Cy Cy)))
abbrev Xi:=ml 5 20 0 25 15 0
abbrev Xj:=a Xi (b i3 (a (ml 5 10 0 0 0 5) (ml 5 10 0 0 10 0)))
abbrev Cz:=ml 7 23 0 115 0 2
abbrev Xk:=a Cz Cz
abbrev g5:=Z 1 0 1 (V (U a6)) (U nN)
abbrev rK:=F 1 AO g5
abbrev Xl:=ml 3 23 0 46 0 1
abbrev bT:=ml 3 21 0 42 0 1
abbrev CA:=a bT bT
abbrev kQ:=c bT CA
abbrev g6:=a e7 e7
abbrev rL:=c e7 g6
abbrev Xm:=ml 6 21 0 18 18 0
abbrev Xn:=i oL kK
abbrev g7:=G 2 eP (L 1 eP eP)
abbrev Xo:=n gV g7
abbrev CB:=a e6 bD
abbrev CC:=e CB CB
abbrev CD:=ml 4 11 0 33 0 1
abbrev CE:=a CD (a CD CD)
abbrev Xp:=D 10 (m Xh Xh) (D 10 (b (f Xi (c Xj Xj)) (a Cz (a Xk Xk))) (D 6 (n (b (b (b rK n4) S5) (a Xl Xl)) (n (ml 3 43 0 75 18 0) (h kQ (b (D 3 (ml 3 11 0 15 6 0) (b bK aS)) (W 0 jT rL))))) (h (m Xm (m Xm (h xX Xn))) (b (e (D 3 dW (m dW Xo)) (c CC CC)) (c CE CE)))))
abbrev Xq:=C 16 Xp Xp
abbrev Xr:=E 32 Xq Xq
abbrev Xs:=a iX iX
abbrev rM:=a pP pP
abbrev Xt:=c pP (a rM rM)
abbrev Xu:=p bE bC
abbrev CF:=c Xu Xu
abbrev Xv:=ml 8 8 0 24 0 5
abbrev Xw:=a Xv Xv
abbrev Xx:=a Xw Xw
abbrev kR:=f aC cM
abbrev kS:=r aC kR
abbrev Xy:=ml 2 8 0 2 7 0
abbrev Xz:=g iF aB
abbrev CG:=q dH Xz
abbrev XA:=c m9 m9
abbrev XB:=W 0 aO qF
abbrev XC:=c XB XB
abbrev rN:=q c3 c3
abbrev g8:=g bH rN
abbrev XD:=k Ck (O 2 (q (r (b Xs Xs) (e Xt Xt)) (f (d CF CF) (g o7 (c Xx Xx)))) (a (f (H 2 kS (F 2 Xy (j CG CG))) XA) (r (c XC XC) (g c2 (g c2 g8)))))
abbrev CH:=c nQ nQ
abbrev CI:=a zJ zJ
abbrev rO:=a (ml 3 4 0 0 0 3) (ml 3 4 0 0 4 0)
abbrev kT:=r dG rO
abbrev rP:=g aP kT
abbrev XE:=F 1 BT rP
abbrev XF:=ml 8 10 0 48 4 0
abbrev rQ:=e qT qT
abbrev XG:=b rQ rQ
abbrev CJ:=i xQ yY
abbrev CK:=a B2 B2
abbrev XH:=a kE (a CK CK)
abbrev XI:=e XH XH
abbrev XJ:=B 11 (D 5 XD XD) (D 4 (a (k (e (d (D 5 fZ QG) CH) (a zI CI)) (e (a (e (j XE XE) (a XF XF)) BG) (d CH CH))) (a XG XG)) (a (k CJ CJ) (b XI XI)))
abbrev XK:=D 21 XJ XJ
abbrev XL:=B 84 (E 55 (A 64 Xr Xr) Cx) (C 42 XK XK)
abbrev XM:=B 534 (B 220 (D 98 WN WN) (A 110 Xc Xc)) (A 267 XL XL)
abbrev XN:=c eJ b6
abbrev kU:=ml 6 26 0 66 15 0
abbrev rR:=g aO jF
abbrev CL:=c rR rR
abbrev rS:=a yB yB
abbrev XO:=ml 4 12 0 24 6 0
abbrev XP:=a XO XO
abbrev rT:=W 0 a6 bE
abbrev XQ:=O 1 rT CG
abbrev CM:=ml 4 14 0 24 8 0
abbrev XR:=j (c (b gE c1) XP) (a (b XQ (f cI jI)) (a CM CM))
abbrev XS:=k rS (t XR XR)
abbrev CN:=e jX jX
abbrev XT:=f b6 CN
abbrev XU:=ml 16 26 0 192 14 0
abbrev XV:=t mY mY
abbrev XW:=b XV a3
abbrev rU:=k a8 XW
abbrev XX:=ml 12 13 0 84 6 0
abbrev CO:=a XX XX
abbrev XY:=k (a XT XT) (x (a XU XU) (d rU (b gR CO)))
abbrev CP:=C 4 (F 4 (b (f (u (ml 2 26 0 14 19 0) XN) (a kU (a kU kU))) (b (e CL CL) (e CL o7))) (x XS XS)) (x XY XY)
abbrev XZ:=ml 3 52 0 96 20 0
abbrev X0:=a XZ XZ
abbrev X1:=k p6 (t oY oY)
abbrev X2:=d (C 9 X0 (C 5 (k X1 X1) zT)) PR
abbrev X3:=p XN nY
abbrev CQ:=c b6 b6
abbrev X4:=b CQ cK
abbrev X5:=c X4 X4
abbrev CR:=d eV nV
abbrev X6:=c rF rF
abbrev X7:=b (b U7 i1) a8
abbrev X8:=ml 16 52 0 432 25 0
abbrev X9:=F 2 (F 4 (n (ml 2 52 0 40 32 0) (d zS X0)) (x (d (u X3 X3) (d X5 X5)) (f (j CR CR) (b X6 X6)))) (a (d (j X7 X7) (a X8 X8)) (a oT oT))
abbrev rV:=y CP X9
abbrev Ya:=D 18 (A 18 CP (y X2 CP)) rV
abbrev Yb:=q dV dV
abbrev Yc:=b Yb Yb
abbrev Yd:=f gO dY
abbrev Ye:=b Yc (b Yd Rp)
abbrev CS:=a e3 c6
abbrev Yf:=O 1 o6 CS
abbrev CT:=c cY cY
abbrev rW:=e CT CT
abbrev Yg:=i Yf rW
abbrev Yh:=ml 3 7 0 18 1 0
abbrev Yi:=i (a Yh Yh) (f b0 q3)
abbrev Yj:=a Yi Yi
abbrev Yk:=c Yj Yj
abbrev Yl:=b (b bK aL) bY
abbrev CU:=t gN gN
abbrev Ym:=ml 7 26 0 126 8 0
abbrev Yn:=a Ym Ym
abbrev Yo:=a Cn Cn
abbrev Yp:=a d5 Yo
abbrev rX:=e Yp Yp
abbrev Yq:=ml 3 26 0 27 17 0
abbrev Yr:=c b4 b4
abbrev Ys:=G 3 cS (m dW eL)
abbrev Yt:=c pO pO
abbrev Yu:=b (h Yr (G 3 cS Ys)) Yt
abbrev CV:=ml 8 26 0 136 9 0
abbrev Yv:=a CV CV
abbrev CW:=ml 7 26 0 119 9 0
abbrev Yw:=a CW CW
abbrev g9:=ml 3 7 0 9 4 0
abbrev CX:=ml 4 13 0 39 0 1
abbrev rY:=ml 6 26 0 78 13 0
abbrev Yx:=a rY rY
abbrev hA:=a Yx Yx
abbrev Yy:=ml 18 26 0 234 13 0
abbrev Yz:=a Yy Yy
abbrev YA:=y (A 18 X2 (E 9 (E 7 (f (D 2 Ye (k (a dN dN) (A 1 Yg Yg))) (b Yk Yk)) (a (d (C 4 Yl (k CU CU)) Yn) (e rX rX))) (m (s (d (n Yq Yu) (a CV Yv)) (d (n Yq (n VQ Yu)) (a CW Yw))) (e (f (b (n i9 (h jF (D 3 g9 cO))) (a CX (a CX CX))) hA) (a Yz Yz))))) X9
abbrev YB:=E 72 Ya (D 36 YA YA)
abbrev YC:=ml 6 26 0 102 9 0
abbrev CY:=ml 2 26 0 18 17 0
abbrev YD:=A 10 gJ (B 5 BV (o (d TJ (a YC YC)) (d (F 2 CY (k p6 (u d0 d0))) Yv)))
abbrev YE:=a kI kI
abbrev YF:=e YE YE
abbrev YG:=b xS S6
abbrev YH:=d YG YG
abbrev kV:=ml 3 7 0 12 3 0
abbrev kW:=ml 4 7 0 7 0 3
abbrev CZ:=a kW kW
abbrev YI:=c a0 a0
abbrev C0:=ml 6 14 0 0 0 6
abbrev hB:=c aA aA
abbrev cF:=f aA hB
abbrev rZ:=a C0 cF
abbrev YJ:=D 3 (e YF YF) (m (d YH YH) (d (b (c (n kV (g bK dV)) (a kW CZ)) (c YI YI)) rZ))
abbrev YK:=s YJ YJ
abbrev C1:=E 63 Ya (D 45 rV (D 25 (a (A 10 YD YD) (a gJ z1)) (D 13 (z YK YK) (D 13 VJ VN))))
abbrev r0:=a gI gI
abbrev YL:=e (i rP r0) (g cI (e i1 i1))
abbrev C2:=a CO CO
abbrev YM:=e (A 1 YL YL) C2
abbrev YN:=a kE CK
abbrev YO:=a Bf j8
abbrev YP:=ml 3 26 0 51 9 0
abbrev YQ:=ml 13 15 0 105 0 6
abbrev C3:=a YQ YQ
abbrev YR:=a C3 C3
abbrev YS:=d (m kU (m kU (d xD (a YP YP)))) (e YR YR)
abbrev bU:=a (ml 3 14 0 0 0 3) (ml 3 14 0 0 14 0)
abbrev YT:=b (b iQ a0) bU
abbrev YU:=ml 3 26 0 42 12 0
abbrev YV:=ml 24 26 0 336 12 0
abbrev YW:=a YV YV
abbrev hC:=c gV aG
abbrev r1:=e hC hC
abbrev C4:=a rH Ct
abbrev C5:=ml 25 26 0 375 11 0
abbrev r2:=b a1 aS
abbrev C6:=ml 18 26 0 270 11 0
abbrev YX:=a C6 (a C6 C6)
abbrev C7:=ml 5 13 0 40 5 0
abbrev YY:=a C7 (a C7 C7)
abbrev YZ:=d YY YY
abbrev Y0:=b f1 (b cQ (a YZ YZ))
abbrev Y1:=e rJ rJ
abbrev Y2:=g (ml 6 9 0 18 6 0) (a Y1 Y1)
abbrev Y3:=b Y2 Y2
abbrev Y4:=H 3 BS (f (G 3 aD QC) cE)
abbrev r3:=ml 7 13 0 39 0 4
abbrev hD:=a r3 (a r3 r3)
abbrev C8:=ml 7 13 0 26 0 5
abbrev Y5:=a C8 (a C8 C8)
abbrev Y6:=b Y5 Y5
abbrev Y7:=ml 3 13 0 12 9 0
abbrev C9:=ml 7 13 0 52 0 3
abbrev Da:=a C9 (a C9 C9)
abbrev Y8:=b hD hD
abbrev r4:=D 3 Y3 (c (b (n Y7 (n Y7 Y4)) Da) (a Y8 Y8))
abbrev Y9:=A 22 Cw Xb
abbrev r5:=ml 52 85 0 2125 0 27
abbrev Za:=ml 2 21 0 21 0 1
abbrev Zb:=c Za Za
abbrev Zc:=D 2 (ml 2 85 0 34 68 0) (j (p (b (b g5 dX) gW) Zb) (T 1 Zb (b (T 1 dJ Q8) L2)))
abbrev Zd:=o Zc Zc
abbrev Ze:=ml 14 85 0 952 17 0
abbrev Db:=a (ml 5 8 0 0 0 5) (ml 5 8 0 0 8 0)
abbrev Zf:=d (b m6 Db) yF
abbrev Zg:=C 11 (d (o CQ (u eJ eJ)) (d qC qC)) (F 10 eJ (B 5 Zf Zf))
abbrev Zh:=f aF eT
abbrev Dc:=b Zh Zh
abbrev Zi:=b zA zA
abbrev Zj:=C 26 (d (C 4 Zd Zd) (a Ze Ze)) (B 13 (e Zg (d cD (d Dc Dc))) (e Zg (d Zi Zi)))
abbrev Zk:=a r5 (a r5 r5)
abbrev Zl:=b mY aX
abbrev Dd:=b Zl jN
abbrev Zm:=X 18 0 0 (V c8) c8
abbrev Zn:=h Ay (h Zm (O 3 aX oR))
abbrev Zo:=ml 5 6 0 30 0 0
abbrev Zp:=e aT (a Zo Zo)
abbrev Zq:=a (l (u Dd Dd) Zn) (b (e Zp Zp) OR)
abbrev Zr:=C 5 Zq Zq
abbrev De:=ml 3 21 0 21 0 2
abbrev Df:=ml 3 21 0 42 7 0
abbrev Zs:=a Df Df
abbrev Dg:=c Df Zs
abbrev Zt:=c Dg Dg
abbrev Dh:=f De (d Zt Zt)
abbrev Zu:=G 5 aC nE
abbrev Zv:=v (ml 5 11 0 5 10 0) Zu
abbrev Zw:=C 5 Zv Zv
abbrev Zx:=ml 13 22 0 198 0 4
abbrev Di:=a yL yM
abbrev Zy:=e Di Di
abbrev Zz:=c pI pI
abbrev ZA:=c Zz Zz
abbrev ZB:=e (a Zy Zy) (f (a (ml 6 22 0 0 22 0) (a (ml 6 22 0 0 0 6) (f j0 (c j0 j0)))) (c ZA ZA))
abbrev ZC:=ml 13 22 0 132 0 7
abbrev ZD:=e (a ZC ZC) pT
abbrev ZE:=ml 22 26 0 330 11 0
abbrev Dj:=f dO nJ
abbrev ZF:=e Dj Dj
abbrev ZG:=b a3 a3
abbrev kX:=ml 5 5 0 20 0 1
abbrev ZH:=a kX kX
abbrev ZI:=ml 3 10 0 21 3 0
abbrev ZJ:=j (f dF (d y9 y9)) (e (g jD (i N6 ZH)) (g eU (d (a ZI ZI) (e i7 i7))))
abbrev ZK:=o (b CI CI) (A 1 ZJ ZJ)
abbrev ZL:=A 11 (a (e (C 6 (l m2 iC) (l iC iC)) (e pT (a Zx Zx))) (e ZB ZB)) (A 4 (w (e ZD ZD) (E 7 (a ZE ZE) (C 7 Ct (C 7 (b (b ZF ZF) ZG) LV)))) (E 2 ZK ZK))
abbrev pTA:=E 44 (A 41 (a d1 BE) (A 41 TN (A 41 d1 (A 41 d1 (A 41 d1 (C 21 (B 10 Zr Zr) (A 21 (ml 21 52 0 525 27 0) (B 21 (e Dh Dh) (E 21 Dh (F 21 De (F 21 De (G 20 (ml 3 11 1 20 0 0) (E 10 Zw Zw))))))))))))) (E 22 ZL ZL)
abbrev ZM:=D 18 rV rV
abbrev hE:=ml 26 30 0 330 0 15
abbrev Dk:=a hE hE
abbrev Dl:=a hE Dk
abbrev ZN:=a (s x6 x6) Dl
abbrev ZO:=A 6 ZN ZN
abbrev ZP:=ml 5 15 0 0 0 5
abbrev r6:=a ZP (ml 5 15 0 0 15 0)
abbrev Dm:=d (b Zu r6) jC
abbrev kY:=f (ml 2 30 0 0 0 2) aK
abbrev Dn:=f Q2 kY
abbrev c9:=c bS bS
abbrev e9:=p c9 c9
abbrev ZQ:=Y 15 0 0 e9 (U w9)
abbrev ZR:=d (a (ml 5 30 0 75 15 0) Dn) (a (ml 8 30 0 90 0 5) (d ZQ ZQ))
abbrev ZS:=ml 10 26 0 150 11 0
abbrev ZT:=d MQ (a ZS ZS)
abbrev Do:=E 5 ZT ZT
abbrev ZU:=a Do (a Dk Dk)
abbrev ZV:=A 10 (a (e Dm iT) (d ZR ZR)) ZU
abbrev ZW:=E 15 ZV ZV
abbrev ZX:=ml 30 52 0 660 30 0
abbrev Dp:=o BC BC
abbrev ZY:=A 15 ZX (C 8 (C 4 qJ Dp) (C 4 Dp Dp))
abbrev hF:=ml 15 26 0 165 15 0
abbrev Dq:=a hF hF
abbrev r7:=a hF Dq
abbrev ZZ:=a r7 r7
abbrev Z0:=a hF ZZ
abbrev Z1:=e Z0 Z0
abbrev kZ:=a (ml 3 15 0 0 0 3) (ml 3 15 0 0 15 0)
abbrev Z2:=ml 3 30 0 60 10 0
abbrev Z3:=d (b (b iH aL) kZ) (a Z2 Z2)
abbrev Dr:=ml 2 15 0 10 10 0
abbrev Z4:=f Dr (a (ml 6 15 0 30 10 0) (ml 6 15 0 30 0 4))
abbrev Z5:=b Z4 Z4
abbrev Ds:=j g5 g5
abbrev Z6:=G 2 a6 Ds
abbrev Z7:=b kR kR
abbrev Z8:=b AH Z7
abbrev Z9:=d (T 2 c9 (p Z6 bC)) (b Z8 Z8)
abbrev paA:=ml 5 6 0 25 1 0
abbrev paB:=a paA paA
abbrev paC:=f Dr (i paB q3)
abbrev paD:=v hE (o (d Z3 Z5) (d Z9 (b paC paC)))
abbrev paE:=a paD Dl
abbrev paF:=v ZU paE
abbrev paG:=D 45 (A 30 (E 12 ZO ZO) ZW) (A 30 (a ZY (e Z1 Z1)) (E 15 paF paF))
abbrev paH:=v (A 10 hE Do) paD
abbrev Dt:=a Dq Dq
abbrev paI:=a hF (a Dt Dt)
abbrev k0:=a hF Dt
abbrev paJ:=e k0 k0
abbrev paK:=v (a Do (e paI paI)) (v paJ paE)
abbrev r8:=ml 7 26 0 77 15 0
abbrev Du:=a r8 r8
abbrev paL:=a r8 (a Du Du)
abbrev paM:=e c3 c3
abbrev Dv:=ml 4 7 0 14 0 2
abbrev paN:=G 3 cS Qm
abbrev paO:=O 4 paN (D 2 jE jE)
abbrev paP:=H 7 c3 (O 7 bO (F 7 Dv paO))
abbrev paQ:=B 7 paM paP
abbrev paR:=a rH (a C4 C4)
abbrev paS:=f cI bC
abbrev paT:=g AO paS
abbrev k1:=i MU Oc
abbrev paU:=f (b (c gA bQ) (c paT paT)) (a k1 k1)
abbrev paV:=A 1 paU paU
abbrev paW:=E 2 paV paV
abbrev k2:=A 8 (d (D 7 paL (w Du paQ)) paR) (E 4 paW paW)
abbrev paX:=L 15 k2 k2
abbrev paY:=L 30 paX paX
abbrev Dw:=ml 5 15 0 45 6 0
abbrev r9:=m e6 m5
abbrev paZ:=G 6 (ml 3 4 1 6 0 0) (s r9 r9)
abbrev pa0:=F 7 eZ paZ
abbrev pa1:=g cT d4
abbrev Dx:=ml 11 15 0 99 6 0
abbrev pa2:=ml 13 15 0 117 6 0
abbrev pa3:=ml 3 5 0 12 1 0
abbrev sA:=H 3 rO i5
abbrev sB:=h jR sA
abbrev sC:=a (a (E 6 (a pa2 pa2) (C 6 (i (a pa3 pa3) UX) (l sB sB))) r7) ZZ
abbrev pa4:=E 12 (D 9 (a k0 k0) (y k0 (a (e (C 9 (a Dw (a Dw Dw)) (H 2 (E 7 (c eZ a2) pa0) (t pa1 pa1))) (f (b o3 bB) (a Dx (a Dx Dx)))) r7))) (D 6 sC sC)
abbrev Dy:=E 6 sC sC
abbrev sD:=b aG e0
abbrev pa5:=l (d sD sD) (H 3 f2 (n pE (i iQ i6)))
abbrev pa6:=ml 7 30 0 147 9 0
abbrev pa7:=B 45 (D 21 pa4 pa4) (L 21 (A 12 Dy Dy) (y Dy (y paJ (a (y hE (l (h pa5 pa5) (d (d (b (b bK bB) kZ) (b sD sD)) (a pa6 pa6)))) Dl))))
abbrev Dz:=ml 12 26 0 180 11 0
abbrev pa8:=d WZ (a Dz Dz)
abbrev pa9:=x pa8 pa8
abbrev pbA:=B 30 (E 15 (A 8 (d (c (w r8 paQ) paL) paR) (A 4 pa9 pa9)) k2) (E 15 k2 k2)
abbrev pbB:=D 60 pbA pbA
abbrev pbC:=F 1278 (B 207 (B 117 YB YB) (B 99 C1 (A 66 (E 15 (E 9 (v (E 4 (e j8 j8) (E 2 YM YM)) (e (d (v iW (v iW (v iW (b Lw (d f6 f6))))) (b YN YN)) (e YO YO))) (m (s YS YS) (a (e (d (d YT (a YU YU)) pJ) YW) (e (d (b (b r1 r1) cF) C4) (a C5 (a C5 C5)))))) (C 12 (a (f (b (h fY r2) aN) (b YX YX)) (d Y0 Y0)) (E 6 (l (D 3 Y3 (c (b (n b8 Y4) hD) (a Y6 Y6))) r4) (l r4 r4)))) (E 33 Y9 Y9)))) (B 630 (D 423 (B 72 (A 85 (a (A 68 r5 (A 34 Zj Zj)) (a Zk Zk)) pTA) (E 36 ZM ZM)) (B 225 (E 99 paG paG) (E 120 (D 30 (A 30 (A 30 (A 15 ZX ZY) (E 15 paH paH)) ZW) (E 15 paK paK)) (L 60 paY paY)))) (D 414 (B 108 C1 C1) (B 240 (D 87 pa7 pa7) (D 120 pbB pbB))))
lemma p1C:Aug 52 595 644 15458 0 0 0:=C 9015 (B 3157 (E 1643 MO MO) (C 1414 (C 1064 (D 280 (A 266 zE zF) (B 140 P7 P7)) (D 532 P8 P8)) (B 707 Su Su))) (E 6416 pSI (C 3438 (C 1900 (B 528 (D 275 We We) (B 264 Wg Wg)) (D 950 XM XM)) (C 1719 pbC pbC)))
abbrev k3:=ml 6 15 0 45 0 3
abbrev k4:=a k3 k3
abbrev pbD:=a k4 k4
abbrev sE:=a k3 pbD
abbrev pbE:=c sE sE
abbrev hG:=ml 5 5 0 0 0 5
abbrev DA:=X 0 0 0 (V hG) hG
abbrev DB:=a hG DA
abbrev pbF:=Z 0 0 0 (U (V (U DB))) (V (U DB))
abbrev pbG:=ml 5 8 0 5 7 0
abbrev DC:=ml 5 5 0 5 0 4
abbrev pbH:=c pbG (g gI (g r0 (a DC (a DC (X 5 0 0 DC (V kS))))))
abbrev DD:=q pbH pbH
abbrev pbI:=k pbE (e (c (E 1 AF AF) (e pbF pbF)) DD)
abbrev pbJ:=b AG AG
abbrev pbK:=g oS (c pbJ pbJ)
abbrev DE:=f aP w6
abbrev pbL:=G 2 dH Us
abbrev pbM:=m jB pbL
abbrev hH:=ml 5 6 0 15 3 0
abbrev k5:=a hH hH
abbrev pbN:=a k5 k5
abbrev pbO:=q pbN pbN
abbrev pbP:=b pbO pbO
abbrev hI:=a k3 k4
abbrev DF:=b hI hI
abbrev DG:=Z 0 0 0 (U (V (U bF))) (V (U bF))
abbrev pbQ:=e DG DG
abbrev pbR:=i hC (b pbQ pbQ)
abbrev k6:=a c2 dZ
abbrev pbS:=a z4 jJ
abbrev pbT:=b Cs z8
abbrev pbU:=b pbT pbT
abbrev pbV:=a pbU pbU
abbrev DH:=ml 6 61 0 183 0 3
abbrev pbW:=a DH DH
abbrev DI:=a pbW pbW
abbrev pbX:=C 6 (B 5 (k pbI pbI) (B 5 (b pbK pbK) (b (e (F 5 cZ (D 5 cZ (v cZ (v cZ (F 5 AP (h (L 1 DE DE) pbM)))))) DD) (c pbP pbP)))) (f (z (b DF (b pbR pbR)) (b (b (z k6 (G 6 aG (s g7 g7))) hI) pbS)) (b (c pbV pbV) (c DI DI)))
abbrev pbY:=b sE sE
abbrev pbZ:=a hH (a hH aT)
abbrev pb0:=h (c pbY pbY) (h pbE (e (c (m cZ (m cZ (s c1 oR))) (e pbZ pbZ)) DD))
abbrev pb1:=h pb0 pb0
abbrev pb2:=b aA bR
abbrev pb3:=ml 6 32 0 96 0 3
abbrev pb4:=b (d pb2 pb2) (a pb3 pb3)
abbrev pb5:=n aG g7
abbrev pb6:=O 3 aG pb5
abbrev pb7:=c Be Be
abbrev hJ:=e pb7 pb7
abbrev DJ:=b hJ hJ
abbrev pb8:=ml 3 8 0 9 5 0
abbrev pb9:=b pK pK
abbrev pcA:=h (c DF DF) (h (c hI hI) (p (c (n pb8 (n pb8 A5)) (c pb9 pb9)) (c hJ hJ)))
abbrev sF:=c aK aK
abbrev k7:=ml 3 6 0 6 0 2
abbrev sG:=Y 3 0 0 (U (V dL)) (U jT)
abbrev pcB:=G 2 rK (L 1 rK rK)
abbrev pcC:=n eX (h (c pM (a k7 k7)) (h sG pcB))
abbrev pcD:=c aV aV
abbrev pcE:=h sF (b pcC pcD)
abbrev DK:=m jA pbL
abbrev DL:=a jB jB
abbrev pcF:=a eX eX
abbrev fA:=c eX pcF
abbrev pcG:=b fA fA
abbrev DM:=f aK sF
abbrev pcH:=a (d pcG pcG) DM
abbrev pcI:=ml 7 31 0 0 0 7
abbrev pcJ:=ml 7 31 0 0 31 0
abbrev pcK:=a pcI pcJ
abbrev pcL:=a pcI (a pcJ (a pcK pcK))
abbrev pcM:=B 33 (C 15 pbX pbX) (C 15 (C 12 pb1 (F 6 (A 6 (b pb4 pb4) (h (b (b (b pb6 hJ) hI) pbS) (b (b (i pb5 hJ) DJ) (b DJ DJ)))) (h pcA pcA))) (C 9 pb1 (f (h (D 3 pcE pcE) (b (b (b (r DK (c DL DL)) (a o9 o9)) pbD) (a jJ jJ))) (b (f (ml 6 60 0 150 35 0) (b pcH pcH)) (b pcL pcL)))))
abbrev pcN:=e (a x8 x8) dS
abbrev pcO:=e pcN pcN
abbrev hK:=a oF oF
abbrev sH:=a gB hK
abbrev pcP:=b sH sH
abbrev pcQ:=ml 10 12 0 90 3 0
abbrev DN:=d g1 g1
abbrev sI:=d g1 DN
abbrev pcR:=s (a pcQ pcQ) (e (i a1 i4) sI)
abbrev sJ:=a (m (ml 12 21 0 126 0 6) pcR) (d sH sH)
abbrev pcS:=d hK hK
abbrev sK:=c hK hK
abbrev k8:=f gB sK
abbrev k9:=c (a pcR pcS) (c k8 k8)
abbrev DO:=C 6 (D 6 (a (h pcO (d (b Xn BR) (a (ml 6 22 0 66 0 3) (ml 6 22 0 66 11 0)))) (d pcP pcP)) (h sJ sJ)) (h k9 k9)
abbrev pcT:=ml 3 22 0 48 6 0
abbrev DP:=ml 2 9 1 8 0 0
abbrev pcU:=u DP DP
abbrev pcV:=o pcU pcU
abbrev pcW:=F 8 DP (C 4 pcV pcV)
abbrev DQ:=ml 6 42 0 126 0 3
abbrev pcX:=a DQ DQ
abbrev lA:=a pcX pcX
abbrev pcY:=b k8 k8
abbrev pcZ:=ml 2 21 0 18 12 0
abbrev DR:=ml 6 21 0 90 6 0
abbrev pc0:=c (a (d (n (ml 3 21 0 18 15 0) (m (ml 5 21 0 21 0 4) (n pcZ (h qL (b i5 jR))))) (a DR (a DR DR))) pcS) (c sK sK)
abbrev DS:=E 6 k9 (D 3 sJ sJ)
abbrev pc1:=ml 2 20 0 36 2 0
abbrev pc2:=ml 4 11 0 22 0 2
abbrev pc3:=a pc2 pc2
abbrev pc4:=f aP dQ
abbrev pc5:=p r9 jF
abbrev pc6:=d (c (m gB (n (f pcZ (b dX c9)) (b (n jS pc5) CE))) hK) sK
abbrev pc7:=C 6 (d (c (m DQ (n (b (c pc1 pc1) rE) (j (b (j rP rP) pc3) (b (i pc4 A4) pc3)))) lA) (c lA lA)) (h pc6 pc6)
abbrev pc8:=B 9 (s k9 k9) DS
abbrev pc9:=ml 6 21 0 84 7 0
abbrev pdA:=ml 7 21 0 0 21 0
abbrev pdB:=a pdA (a (ml 7 21 0 0 0 7) pdA)
abbrev DT:=a pdB pdB
abbrev pdC:=f pc9 (d DT DT)
abbrev DU:=c kQ kQ
abbrev pdD:=c (d cC cC) dY
abbrev pdE:=n Xg (g bK rL)
abbrev pdF:=z (e pdD pdD) (D 3 pdE pdE)
abbrev sL:=D 6 DU pdF
abbrev pdG:=c CA CA
abbrev pdH:=c pdG pdG
abbrev pdI:=d sL (c pdH pdH)
abbrev pdJ:=E 6 pdC pdI
abbrev DV:=ml 6 10 0 40 0 2
abbrev pdK:=ml 4 6 1 15 0 0
abbrev hL:=ml 4 6 0 16 2 0
abbrev pdL:=a pdK hL
abbrev pdM:=W 0 kX (a hG (a hG DB))
abbrev pdN:=f pbG (W 0 kX (W 0 kX pdM))
abbrev sM:=a ZP r6
abbrev pdO:=c sM sM
abbrev pdP:=b sM sM
abbrev pdQ:=c pdP pdP
abbrev pdR:=ml 6 7 0 35 0 1
abbrev pdS:=i (g aP CT) (a pdR pdR)
abbrev pdT:=ml 9 11 0 0 11 0
abbrev pdU:=a pdT (a (ml 9 11 0 0 0 9) pdT)
abbrev pdV:=ml 11 17 0 0 0 11
abbrev pdW:=a pdV (a pdV (ml 11 17 0 0 17 0))
abbrev pdX:=b (r (A 1 pdS pdS) (a pdU pdU)) (a pdW pdW)
abbrev pdY:=ml 13 21 0 0 21 0
abbrev pdZ:=f Zs (a pdY (a (ml 13 21 0 0 0 13) pdY))
abbrev pd0:=c e8 e8
abbrev pd1:=q dY dY
abbrev sN:=b (g eL (q dY pd0)) (b pd1 pd1)
abbrev DW:=D 3 DU (m pc9 sN)
abbrev pd2:=s (E 6 (a pdZ pdZ) pdI) (e (l DT DW) pdC)
abbrev pd3:=ml 2 7 0 14 0 0
abbrev pd4:=c pd3 pd3
abbrev sO:=b bW pd4
abbrev pd5:=b pd4 sO
abbrev pd6:=ml 2 21 0 42 0 0
abbrev d6:=Y 3 0 0 dX (U aX)
abbrev pd7:=f (ml 2 12 0 2 11 0) nO
abbrev pd8:=ml 5 21 0 0 21 0
abbrev pd9:=a (ml 5 21 0 0 0 5) pd8
abbrev peA:=a pd8 pd9
abbrev peB:=b peA peA
abbrev DX:=ml 3 42 0 84 0 1
abbrev peC:=a DX DX
abbrev peD:=c peC peC
abbrev DY:=c peD peD
abbrev DZ:=D 3 DU sN
abbrev sP:=a Xe Xf
abbrev lB:=a sP sP
abbrev peE:=d DZ lB
abbrev peF:=f bT Dg
abbrev D0:=f bT (f bT (f bT peF))
abbrev peG:=b D0 D0
abbrev peH:=ml 3 10 0 30 0 0
abbrev sQ:=d aL (a peH peH)
abbrev peI:=h (b sQ sQ) (h sQ (d (h eQ cO) (a B7 B7)))
abbrev peJ:=a DX (ml 3 42 0 84 14 0)
abbrev peK:=c peJ peJ
abbrev peL:=b sP sP
abbrev peM:=e (f pdF lB) (d lB lB)
abbrev D1:=E 12 (l (C 6 (a peG peG) (h DW DW)) (d (c peI (c peK peK)) (a peL peL))) (E 6 peM peM)
abbrev peN:=ml 15 21 0 0 21 0
abbrev peO:=a peN (a (ml 15 21 0 0 0 15) peN)
abbrev peP:=b peO peO
abbrev peQ:=c DY DY
abbrev peR:=b kQ kQ
abbrev peS:=c peR peR
abbrev peT:=c peS peS
abbrev peU:=d peF (f bT (f bT (f bT (f bT D0))))
abbrev peV:=E 6 (a peU peU) (d sL lB)
abbrev peW:=E 12 pd2 (E 6 peV peV)
abbrev pT0:=B 84 (B 42 (B 21 (C 9 (z pdJ pdJ) (C 4 (b (b (e (F 5 DV (D 5 DV (v DV (G 3 (u pdL pdL) (m (ml 6 6 0 24 0 2) (f a1 Cj)))))) (q pdN pdN)) (c pdO pdO)) (c pdQ pdQ)) (k pdX pdX))) (E 12 pd2 (C 6 (C 6 (c (f (b pd5 (c pd6 pd6)) (b (b d6 Ar) (b pd7 pd7))) (c peB peB)) (D 6 DY (h sN sN))) (h peE peE)))) (B 21 D1 D1)) (B 42 (B 21 (E 9 (C 12 (a peP peP) (d (z sL sL) peQ)) (l (d (h DZ DZ) peQ) (l (f (ml 6 42 0 168 14 0) peT) (f peI peT)))) D1) (B 21 peW peW))
abbrev D2:=ml 6 486 0 246 445 0
abbrev D3:=a (ml 3 60 0 0 0 3) (ml 3 60 0 0 60 0)
abbrev hM:=a (ml 3 30 0 0 0 3) (ml 3 30 0 0 30 0)
abbrev peX:=a (ml 3 10 0 0 0 3) (ml 3 10 0 0 10 0)
abbrev D4:=b Mn peX
abbrev lC:=a (ml 3 31 0 0 0 3) (ml 3 31 0 0 31 0)
abbrev peY:=b (b (b (f dI dJ) aL) kZ) lC
abbrev sR:=k (j D3 (j hM (b D4 aV))) (j peY peY)
abbrev sS:=b bD bD
abbrev peZ:=b aA (b sS sS)
abbrev D5:=a (ml 3 61 0 0 0 3) (ml 3 61 0 0 61 0)
abbrev pe0:=b (b peZ hM) D5
abbrev pe1:=a (ml 3 11 0 0 0 3) (ml 3 11 0 0 11 0)
abbrev sT:=i aB pe1
abbrev sU:=d sR (b pe0 (b (b (b sT aV) lC) (a (ml 3 62 0 0 0 3) (ml 3 62 0 0 62 0))))
abbrev pe2:=b bU bR
abbrev pe3:=b (b (b eP peX) aV) iL
abbrev pe4:=b pe1 aV
abbrev pe5:=b (b pe4 iL) b3
abbrev D6:=b bP bP
abbrev lD:=j (k (b (b pe2 aK) b3) (j pe3 pe3)) (j pe5 (b (j aK (b (f (ml 2 15 1 14 0 0) c9) aV)) (b (b D6 D6) (b bR (b gF gF)))))
abbrev pe6:=ml 6 30 0 0 30 0
abbrev sV:=a pe6 DM
abbrev pe7:=b sV sV
abbrev pe8:=d pe7 pe7
abbrev sW:=d sV sV
abbrev sX:=f bS gP
abbrev pe9:=a (ml 6 15 0 15 0 5) (f bS (f bS sX))
abbrev pfA:=b q8 q8
abbrev hN:=c aS aS
abbrev D7:=g cT hN
abbrev hO:=ml 2 6 0 0 0 2
abbrev fB:=f hO aG
abbrev D8:=c rO rO
abbrev pfB:=r fB (f fB (q (c e6 CB) D8))
abbrev sY:=e pfB pfB
abbrev D9:=c fB fB
abbrev pfC:=e D9 D9
abbrev pfD:=b pfC pfC
abbrev pfE:=d pfD pfD
abbrev pfF:=h sW (b (e (m (ml 7 12 0 12 0 6) (n bB (b (n k7 DK) (e c7 c7)))) sY) pfE)
abbrev pfG:=b fB fB
abbrev Ea:=c pfG pfG
abbrev pfH:=e (f (b pbM CC) Ea) sY
abbrev pfI:=h sW (b pfH pfE)
abbrev pfJ:=B 9 (z (h pe8 (h sW (m (ml 12 31 0 36 28 0) (h (d pe9 pe9) (s pfA (E 2 D7 (t D7 D7))))))) (h pfF pfF)) (z (h pe8 (h sW (b pfH (e sY sY)))) (h pfI pfI))
abbrev pfK:=ml 3 486 0 1335 41 0
abbrev Eb:=b eW eW
abbrev pfL:=p aZ bX
abbrev pfM:=ml 2 61 0 61 0 1
abbrev Ec:=c pfM pfM
abbrev d7:=c w8 w8
abbrev fC:=g eG dX
abbrev sZ:=j (b (b Eb (b pfL pfL)) Ec) (b (T 1 d7 (T 1 c9 (b fC bX))) Ec)
abbrev pfN:=O 1 cS f3
abbrev pfO:=f Ni aL
abbrev s0:=a (ml 3 16 0 0 0 3) (ml 3 16 0 0 16 0)
abbrev pfP:=f (ml 2 16 0 16 8 0) s0
abbrev pfQ:=b (g pfN (c pfO pfO)) (a pfP pfP)
abbrev pfR:=f (ml 2 62 0 0 62 0) b3
abbrev hP:=f (ml 2 4 0 0 0 2) aJ
abbrev pfS:=f cI gK
abbrev pfT:=b (L 1 hP pfN) (a pfS pfS)
abbrev s1:=b dP dP
abbrev s2:=b s1 s1
abbrev pfU:=b s2 s2
abbrev pfV:=c pfU pfU
abbrev pfW:=b (b pfT (c s2 s2)) pfV
abbrev pfX:=k (b (b pfQ (c As As)) (c pfR pfR)) (j pfW pfW)
abbrev pfY:=ml 4 29 0 87 0 1
abbrev pfZ:=a pfY pfY
abbrev pf0:=ml 4 15 0 45 0 1
abbrev pf1:=a pf0 pf0
abbrev Ed:=b (b (a kR kR) (c yW yW)) (c pf1 pf1)
abbrev Ee:=c bD bD
abbrev Ef:=ml 4 12 0 36 0 1
abbrev pf2:=a Ef Ef
abbrev pf3:=g Ee (c pf2 pf2)
abbrev pf4:=ml 4 32 0 96 0 1
abbrev pf5:=a pf4 pf4
abbrev pf6:=ml 4 62 0 186 0 1
abbrev pf7:=a pf6 pf6
abbrev Eg:=a (ml 4 15 0 0 15 0) (ml 4 15 0 0 0 4)
abbrev pf8:=p eH aU
abbrev s3:=d cV cV
abbrev pf9:=h (a (ml 4 121 0 0 121 0) (ml 4 121 0 0 0 4)) (b (b (b sB Eg) (b (d pf8 pf8) (a (ml 4 22 0 0 22 0) (ml 4 22 0 0 0 4)))) (b (b (b s3 s3) (a (ml 4 17 0 0 17 0) (ml 4 17 0 0 0 4))) (a (ml 4 34 0 0 34 0) (ml 4 34 0 0 0 4))))
abbrev pgA:=A 12 (C 5 (a pfK pfK) (n (j sZ sZ) lD)) (z (D 3 pfX pfX) (D 6 (b (b (b (c pfZ pfZ) Ed) (b (b pf3 pf3) (c pf5 pf5))) (b (b Ed Ed) (c pf7 pf7))) (m pf9 pf9)))
abbrev pgB:=D 17 pgA pgA
abbrev pgC:=A 287 (B 126 (A 63 pcM pcM) (B 63 (B 33 (E 15 DO DO) (E 18 (C 6 (c (a (B 9 pcO (C 9 (a pcT pcT) (b (G 9 aI (G 9 aI pcW)) (g aI yX)))) (d lA lA)) (c pcY pcY)) (h pc0 pc0)) (E 9 DS DS))) (B 30 (E 18 DO (y pc7 pc7)) (C 15 pc8 pc8)))) (A 119 pT0 (C 68 (F 36 (F 15 D2 (D 15 D2 (A 15 D2 (y (h sU sU) (F 6 lD (D 3 lD lD)))))) (A 18 pfJ pfJ)) (C 34 pgB pgB)))
abbrev pgD:=ml 2 60 0 60 0 1
abbrev Eh:=c pgD pgD
abbrev pgE:=T 1 d7 (p (p pB bX) o8)
abbrev Ei:=d g1 (d DN DN)
abbrev pgF:=g cP (g cP (g cP (g cP (r cP Ei))))
abbrev pgG:=b pgF pgF
abbrev hQ:=d (C 6 (l (j (j Eh pgE) (b pgE Ec)) sR) (l sR sR)) (b (b (b pgG pgG) (a (ml 11 61 0 0 0 11) (ml 11 61 0 0 61 0))) (a (ml 11 122 0 0 0 11) (ml 11 122 0 0 122 0)))
abbrev pgH:=C 11 hQ hQ
abbrev pgI:=A 22 (ml 22 486 0 902 445 0) (B 11 hQ hQ)
abbrev Ej:=b aK aK
abbrev Ek:=b eP (g aD gF)
abbrev pgJ:=j aK (b (g aR D6) s0)
abbrev pgK:=g aD aA
abbrev pgL:=b pe2 iL
abbrev El:=c kZ kZ
abbrev Em:=c hM hM
abbrev En:=c D5 D5
abbrev pgM:=a (ml 3 122 0 0 0 3) (ml 3 122 0 0 122 0)
abbrev pgN:=h (m (ml 4 243 0 144 207 0) (c (k (j Ej (j hM (b Ek b1))) (j pgJ pgJ)) (b (b Ej (b (b pgK pgK) lC)) (b pgL pgL)))) (D 3 (ml 4 243 0 468 126 0) (b (b (b (b pcC El) Em) En) (c pgM pgM)))
abbrev pgO:=ml 4 30 0 60 0 2
abbrev hR:=a pgO pgO
abbrev pgP:=c eS eS
abbrev Eo:=a jL jL
abbrev pgQ:=g aP (g i2 Eo)
abbrev pgR:=b pgQ nK
abbrev pgS:=ml 4 61 0 122 0 2
abbrev s4:=a pgS pgS
abbrev pgT:=c s4 s4
abbrev pgU:=g dG (a (ml 4 5 0 0 5 0) (ml 4 5 0 0 0 4))
abbrev Ep:=g aP pgU
abbrev pgV:=b Ep Tu
abbrev pgW:=ml 4 31 0 62 0 2
abbrev pgX:=a pgW pgW
abbrev pgY:=k pgT (b (k pgP (u pgV pgV)) (c pgX pgX))
abbrev pgZ:=ml 4 121 0 242 0 2
abbrev pg0:=a pgZ pgZ
abbrev pg1:=d jH jH
abbrev pg2:=g aP pg1
abbrev pg3:=k pg0 (k s4 (k hR (k eS (j pg2 pg2))))
abbrev pg4:=C 8 pgN (B 4 (k (b (k (c hR hR) (k pgP (A 1 pgR pgR))) pgT) pgY) (D 2 pg3 pg3))
abbrev pg5:=ml 3 486 0 609 283 0
abbrev lE:=p nN dJ
abbrev pg6:=p lE bC
abbrev pg7:=a (ml 6 15 0 0 15 0) (ml 6 15 0 0 0 6)
abbrev pg8:=a jA jA
abbrev pg9:=e kS kS
abbrev phA:=d (l (b (k (a (ml 4 30 0 0 30 0) (ml 4 30 0 0 0 4)) (k Eg (t pg6 pg6))) (a (ml 4 61 0 0 61 0) (ml 4 61 0 0 0 4))) (h (a (ml 6 60 0 0 60 0) (ml 6 60 0 0 0 6)) (h (a pe6 (ml 6 30 0 0 0 6)) (h pg7 (b (e eL pg8) i4))))) (b (b (b (i iJ (e pg9 pg9)) (a (ml 10 16 0 0 16 0) (ml 10 16 0 0 0 10))) (a (ml 10 31 0 0 31 0) (ml 10 31 0 0 0 10))) (a (ml 10 62 0 0 62 0) (ml 10 62 0 0 0 10)))
abbrev s5:=c gK gK
abbrev Er:=b (h (c Em Em) (h (c El El) (b (r DK (a eM eM)) (c s5 s5)))) (c En En)
abbrev phB:=l pgY Er
abbrev phC:=b (g aC (g aC kS)) pd9
abbrev phD:=b (b phC phC) (a (ml 5 65 0 0 0 5) (ml 5 65 0 0 65 0))
abbrev phE:=g eP sG
abbrev phF:=ml 3 9 0 12 5 0
abbrev phG:=a (ml 5 31 0 0 0 5) (ml 5 31 0 0 31 0)
abbrev phH:=a (ml 5 61 0 0 0 5) (ml 5 61 0 0 61 0)
abbrev phI:=B 5 (a phD phD) (b (b (b (v (ml 5 15 0 15 0 4) (h (E 1 phE phE) (n phF (G 3 aJ o1)))) (a r6 r6)) (a phG phG)) (a phH phH))
abbrev phJ:=C 5 phI phI
abbrev phK:=ml 3 10 0 10 0 2
abbrev phL:=d (a phK phK) dS
abbrev Es:=c aL aL
abbrev phM:=f aL Es
abbrev phN:=a LO phM
abbrev s6:=a hH k5
abbrev s7:=e s6 s6
abbrev phO:=c phN (c s7 s7)
abbrev phP:=q phO phO
abbrev phQ:=g (v phL (a (F 5 gC (F 5 iJ (e Ls k5))) phL)) (b phP phP)
abbrev phR:=B 5 phQ phQ
abbrev phS:=ml 10 10 0 0 0 10
abbrev Et:=a hG (a DA DA)
abbrev phT:=b Et Et
abbrev Eu:=a (a (X 0 0 0 phS (V phS)) (f aL (d Es Es))) (d phT phT)
abbrev phU:=e Eu Eu
abbrev Ev:=b (i aB iL) KZ
abbrev phV:=c Ev Ev
abbrev Ew:=ml 5 35 0 105 0 2
abbrev phW:=a Ew Ew
abbrev phX:=c Ew (a phW phW)
abbrev phY:=b phX phX
abbrev Ex:=a o5 o5
abbrev phZ:=c o5 (a Ex Ex)
abbrev ph0:=b phZ phZ
abbrev Ey:=a (a (a (ml 10 30 0 0 30 0) (ml 10 30 0 0 0 10)) (f aK (d sF sF))) (d ph0 ph0)
abbrev s8:=ml 3 3 1 4 0 0
abbrev ph1:=A 1 s8 s8
abbrev ph2:=g cB Et
abbrev ph3:=f (G 5 cM (O 5 j9 (F 5 cM (G 4 s8 (L 2 ph1 ph1))))) ph2
abbrev ph4:=F 5 gC (H 3 XV oR)
abbrev ph5:=a Cr Cr
abbrev ph6:=c ph5 ph5
abbrev ph7:=ml 8 10 0 40 5 0
abbrev ph8:=q (v ph7 (v ph7 ph4)) ph6
abbrev s9:=b Ej b3
abbrev ph9:=c s9 s9
abbrev piA:=a DH DI
abbrev piB:=b piA piA
abbrev tA:=B 25 (b (B 10 phR phR) (b (b (r (r b0 (e jQ jQ)) Eu) (b phU phU)) (a (a (a (ml 10 70 0 0 70 0) (ml 10 70 0 0 0 10)) (f Ev (d phV phV))) (d phY phY)))) (b (B 25 (b Ey Ey) (B 25 Ey (B 10 (D 15 (g iI WR) (Z 20 10 5 (V (Z 0 5 5 (U (V (U ph3))) (V (U ph3)))) (V (U (c ph4 ph6))))) (L 5 ph8 ph8)))) (a (a (ml 10 122 0 0 122 0) (f s9 (d ph9 ph9))) (c piB piB)))
abbrev piC:=b e9 e9
abbrev piD:=b piC (b e9 z3)
abbrev piE:=T 1 d7 (b (T 1 aU (c Uq mZ)) o8)
abbrev tB:=T 0 bC bC
abbrev piF:=ml 2 31 0 31 0 1
abbrev Ez:=c piF piF
abbrev piG:=j (j piD (b piE (T 0 d7 (b c9 tB)))) (j piD (b piE (p (b a4 tB) Ez)))
abbrev piH:=ml 2 30 0 50 5 0
abbrev piI:=ml 2 61 0 92 15 0
abbrev piJ:=c piI piI
abbrev piK:=ml 2 121 0 198 22 0
abbrev piL:=ml 2 9 0 18 0 0
abbrev piM:=b (a Ef (ml 4 12 0 36 3 0)) (c (c (ml 2 18 0 18 0 1) (ml 2 18 0 18 9 0)) (b b2 (c piL piL)))
abbrev piN:=b piM piM
abbrev EA:=ml 2 60 0 20 50 0
abbrev piO:=ml 2 31 0 46 8 0
abbrev piP:=c piO piO
abbrev piQ:=ml 2 16 0 32 0 0
abbrev EB:=b bZ Ta
abbrev lF:=ml 3 15 0 30 5 0
abbrev EC:=a q0 lF
abbrev piR:=f EB EC
abbrev piS:=b piR piR
abbrev piT:=b (b iD piP) piJ
abbrev piU:=f (ml 2 60 0 60 30 0) D3
abbrev piV:=f Kw hM
abbrev piW:=j (a piV piV) (b pfT (c y8 y8))
abbrev piX:=k (j (a piU piU) (b pfQ pfV)) (j piW piW)
abbrev ED:=b Eb Eb
abbrev piY:=c ED ED
abbrev EE:=j piY (j hR (j eS (b (g aP (e bQ bQ)) qL)))
abbrev EF:=ml 4 12 0 24 0 2
abbrev piZ:=j hR (j Eg (b (r aP bQ) (a EF EF)))
abbrev tC:=p bE gW
abbrev pi0:=g dI QW
abbrev pi1:=b pD pD
abbrev EG:=b aN aN
abbrev tD:=i aB EG
abbrev tE:=b aJ tD
abbrev pi2:=ml 2 14 0 0 14 0
abbrev EH:=f (ml 2 14 0 0 0 2) aA
abbrev lG:=f pi2 EH
abbrev pi3:=b lG lG
abbrev EI:=ml 2 15 0 12 9 0
abbrev pi4:=p gQ bX
abbrev pi5:=ml 5 31 0 93 0 2
abbrev EJ:=a (i (d cY cY) Rm) (g aC lG)
abbrev pi6:=ml 2 6 0 2 5 0
abbrev tF:=b a9 a9
abbrev EK:=c pi6 tF
abbrev pi7:=c pgU (c aG EK)
abbrev pi8:=j (b EJ EJ) (j EJ (i (Z 1 0 1 (V (U kT)) (U (V (U q7)))) (b pi7 pi7)))
abbrev pi9:=F 9 (h piX piX) (F 9 (ml 4 486 0 164 445 0) (B 4 (x (n (ml 2 243 0 66 210 0) (k EE (j piZ piZ))) (k (f (b Eh (b d7 (b tC tB))) pe5) (k (b Dn Dn) (b (j pi0 pi0) (b pi1 pi1))))) (k (x (b (f (ml 2 58 0 0 58 0) (f (ml 2 58 0 0 0 2) tE)) (b pi3 (b (g aC (g aC (g aC (g aC (g aC (g aC iP)))))) (f R9 (f (ml 2 22 0 0 0 2) j0))))) (k (f EA piY) (b (k Ex (F 2 EI (t pi4 pi4))) (a pi5 pi5)))) (j pi8 pi8))))
abbrev pjA:=A 11 hQ hQ
abbrev pjB:=A 22 pjA pjA
abbrev pjC:=l sU sU
abbrev pjD:=A 6 pjC pjC
abbrev pjE:=A 12 pjD pjD
abbrev pjF:=b kY kY
abbrev pjG:=c pjF pjF
abbrev hS:=c kY kY
abbrev pjH:=q bM bM
abbrev lH:=b pjH pjH
abbrev pjI:=b lH lH
abbrev pjJ:=ml 4 9 0 9 0 3
abbrev pjK:=h hS (b (h D9 (D 3 pjJ (m pjJ sA))) (W 0 bM (c EH EH)))
abbrev hT:=a f4 bM
abbrev pjL:=c n7 n7
abbrev pjM:=f (ml 2 62 0 0 0 2) b3
abbrev EL:=c pjM pjM
abbrev pjN:=b bL bL
abbrev pjO:=ml 4 13 0 13 0 3
abbrev tG:=b hP hP
abbrev tH:=b tG tG
abbrev hU:=c tH tH
abbrev pjP:=b tH tH
abbrev tI:=c pjP pjP
abbrev pjQ:=b (b (c (b OX pjN) (a pjO pjO)) hU) tI
abbrev pjR:=k (b (b (b (g hT pjL) pjI) hS) EL) (j pjQ pjQ)
abbrev pjS:=g aI UR
abbrev pjT:=h (a (ml 12 60 0 0 60 0) (ml 12 60 0 0 0 12)) (h (a (ml 12 30 0 0 30 0) (ml 12 30 0 0 0 12)) (d (b (h cN o2) s0) (b (g aI pjS) (a (ml 9 20 0 0 0 9) (ml 9 20 0 0 20 0)))))
abbrev EM:=A 1 f4 f4
abbrev EN:=c tG tG
abbrev pjU:=W 0 hT Ea
abbrev EO:=B 4 (b (b (b (W 0 hT lH) hU) tI) EL) (k (b (b (p (L 2 dP EM) EN) hU) tI) (b (j pjU pjU) tI))
abbrev pjV:=a (ml 3 19 0 0 0 3) (ml 3 19 0 0 19 0)
abbrev pjW:=b sS pjV
abbrev pjX:=h (a (ml 6 121 0 0 121 0) (ml 6 121 0 0 0 6)) (b (b (b (b (e a1 pg8) i4) pg7) (a (ml 6 31 0 0 31 0) (ml 6 31 0 0 0 6))) (b (d pjW pjW) (a (ml 6 34 0 0 34 0) (ml 6 34 0 0 0 6))))
abbrev pjY:=l pjX pjX
abbrev pjZ:=u sZ sZ
abbrev pj0:=o pjZ pjZ
abbrev pj1:=ml 5 30 0 60 0 3
abbrev tJ:=d aK (a pj1 pj1)
abbrev pj2:=b tJ tJ
abbrev pj3:=ml 3 8 0 6 6 0
abbrev EP:=m pj3 nF
abbrev pj4:=g hO bH
abbrev pj5:=e pj4 pj4
abbrev pj6:=g (D 3 pj3 EP) (a pj5 pj5)
abbrev pj7:=r dG bQ
abbrev pj8:=ml 3 4 0 9 1 0
abbrev EQ:=a pj8 pj8
abbrev pj9:=b (c pj7 hP) (Y 4 0 0 (U (V iZ)) (U (q EQ EQ)))
abbrev pkA:=c pj9 pj9
abbrev ER:=c bP bP
abbrev pkB:=ml 5 10 0 20 0 3
abbrev pkC:=a pkB pkB
abbrev pkD:=f (ml 2 8 0 0 0 2) cW
abbrev pkE:=b pkD pkD
abbrev pkF:=b pkE pkE
abbrev pkG:=b (h (f (b ER ER) (i i0 (a pkC pkC))) pj6) (a pkF pkF)
abbrev pkH:=ml 4 20 0 40 0 2
abbrev pkI:=h pg0 (b (b (b (h DL sA) eS) (b CF (a pkH pkH))) s4)
abbrev pkJ:=A 18 (B 4 pj0 pj0) (B 9 (z (h (a pj2 pj2) (h (a tJ tJ) (b pj6 (b pkA pkA)))) (h pkG pkG)) (D 3 (D 3 pkI pkI) (k (b (b (b (b (g f4 (Z 10 0 0 (U (V (U bM))) (V (U bM)))) lH) hU) hS) EL) (k pjG (k hS (k hU (k lH (Z 8 0 2 (V (U dP)) (U (L 1 hT hT))))))))))
abbrev pkK:=D 26 pkJ pkJ
abbrev pkL:=C 52 pkK pkK
abbrev pkM:=C 208 (C 102 (B 44 pjB pjB) (C 54 (B 24 pjE pjE) (B 27 (A 12 (C 6 (z (h pjG (h hS (b (g (D 3 e6 r9) Ea) pjI))) (h pjK pjK)) (l pjR pjR)) (z (m pjT pjT) (l Er Er))) (A 12 (C 10 EO (C 5 EO EO)) (A 6 pjY pjY))))) (C 104 pkL pkL)
abbrev pW1:=C 1176 (C 539 pgC pgC) (A 796 (C 215 (A 77 (A 44 (B 22 pgH pgH) (C 22 pgI pgI)) (A 77 (ml 44 486 0 1804 445 0) (C 49 (C 14 pg4 pg4) (C 40 (l pgN (m (ml 4 486 0 648 324 0) (n pg5 (D 3 pg5 lD)))) (B 20 (B 10 (v phA phA) (C 5 phB phB)) (C 10 phJ phJ)))))) (C 170 tA (F 165 (t (D 2 piG piG) (j (f (b (b (b iD (c piH piH)) piJ) (c piK piK)) (b (b piN piN) (b (f EA (a (ml 3 60 0 120 0 1) (ml 3 60 0 120 20 0))) (c (c (ml 2 62 0 62 0 1) (ml 2 62 0 62 31 0)) (b piP (b fV (c piQ piQ))))))) (b (j (f EA (b piS piS)) (j (f iD xA) (F 1 (ml 2 32 0 8 28 0) (a (ml 5 32 1 124 0 0) (ml 5 32 0 125 7 0))))) (f piT (c (c (ml 2 122 0 122 0 1) (ml 2 122 0 122 61 0)) piT))))) (F 150 pi9 (C 105 tA (C 60 tA (F 45 pi9 tA))))))) (A 398 pkM pkM))
abbrev pkN:=p aU bC
abbrev pkO:=b pkN pkN
abbrev pkP:=j (b ED (b d7 (b eW tB))) (b (T 1 d7 (T 1 c9 (b bA gW))) (p pkO Ez))
abbrev pkQ:=ml 9 243 0 1890 33 0
abbrev pkR:=b bR bR
abbrev pkS:=b pkR pkR
abbrev pkT:=ml 6 30 0 90 0 3
abbrev pkU:=a pkT pkT
abbrev ES:=g aE (b d3 d3)
abbrev pkV:=d ES ES
abbrev pkW:=u eN eN
abbrev ET:=ml 4 14 0 28 7 0
abbrev EU:=a ET ET
abbrev hV:=r aE y1
abbrev pkX:=f aW (e hV hV)
abbrev pkY:=k (b pkV pkV) (b (e (d pkW EU) (e q4 q4)) (e pkX pkX))
abbrev pkZ:=C 7 (d (u pkP pkP) (a pkQ pkQ)) (B 4 (o (j (d pkS pkS) (j pkU (j k4 (b (g bN kK) xY)))) (t EE EE)) (k pkY pkY))
abbrev tK:=B 9 pkZ pkZ
abbrev fD:=ml 2 27 0 24 15 0
abbrev pk0:=h oQ (b (e a1 bG) kC)
abbrev pk1:=ml 16 27 0 240 12 0
abbrev pk2:=a pk1 pk1
abbrev pk3:=ml 27 32 0 480 0 12
abbrev pk4:=ml 27 65 0 975 0 12
abbrev pk5:=b (i (d (F 6 fD (F 6 fD pk0)) pk2) (a pk3 pk3)) (a pk4 pk4)
abbrev pk6:=ml 27 30 0 450 0 12
abbrev EV:=a pk6 pk6
abbrev hW:=ml 15 27 0 225 12 0
abbrev EW:=a hW hW
abbrev EX:=a EW EW
abbrev pk7:=ml 2 27 0 12 21 0
abbrev EY:=ml 3 5 0 3 4 0
abbrev tL:=h fX nF
abbrev pk8:=ml 4 27 0 48 15 0
abbrev pk9:=a (ml 5 12 0 0 0 5) (ml 5 12 0 0 12 0)
abbrev plA:=a pk9 pk9
abbrev plB:=ml 8 27 0 120 12 0
abbrev tM:=a plB plB
abbrev EZ:=ml 27 61 0 915 0 12
abbrev plC:=a EZ EZ
abbrev E0:=a plC plC
abbrev plD:=ml 27 60 0 900 0 12
abbrev E1:=ml 9 27 0 135 12 0
abbrev E2:=a E1 E1
abbrev plE:=d pk0 E2
abbrev plF:=B 12 (a plD plD) (B 12 EV (E 6 plE plE))
abbrev plG:=ml 27 123 0 1845 0 12
abbrev plH:=a plG plG
abbrev pW5:=A 48 tK (B 24 (B 12 (A 6 pk5 pk5) (b (B 12 (a EV EV) (E 12 EX (d (F 9 (n pk7 (h (b (a (ml 3 5 0 3 0 3) EY) aS) tL)) (F 9 pk8 (B 9 plA (B 9 (a xE xE) (H 5 (Z 0 0 4 (U (V (U iZ))) (V (L 2 EM EM))) Qo))))) (a tM tM)))) E0)) (b (A 12 plF plF) (a plH plH)))
abbrev tN:=a hW (a EX EX)
abbrev hX:=e tN tN
abbrev plI:=b hX hX
abbrev plJ:=W 0 dL (b pY pY)
abbrev plK:=d plJ plJ
abbrev plL:=s plK (f o2 plK)
abbrev E3:=g aE dS
abbrev E4:=g aE E3
abbrev tO:=g aE (g aE E4)
abbrev E5:=D 7 (a tO tO) (w (ml 7 14 0 35 9 0) paP)
abbrev lI:=ml 3 27 0 36 15 0
abbrev plM:=F 9 lI (b (B 9 r1 (F 6 cO (D 3 cO cO))) cF)
abbrev E6:=F 9 lI plM
abbrev plN:=a E2 E2
abbrev lJ:=c E1 (a plN plN)
abbrev plO:=g aD aS
abbrev plP:=c plO plO
abbrev E7:=d plP plP
abbrev E8:=b (n (ml 3 16 0 21 9 0) (i (d EP hN) E7)) (e E7 E7)
abbrev plQ:=ml 2 17 0 17 0 1
abbrev E9:=i aB e0
abbrev plR:=d (F 2 (ml 2 32 0 30 17 0) (b (b Ds bX) (c plQ plQ))) (b (d E9 E9) (a (ml 6 21 0 0 21 0) (ml 6 21 0 0 0 6)))
abbrev Fa:=A 4 E8 (x plR plR)
abbrev plS:=B 27 plI (B 27 hX (C 14 (D 7 (m E8 E8) Fa) (D 7 Fa Fa)))
abbrev cG:=ml 2 27 0 27 0 1
abbrev dA:=b a7 (c aW aW)
abbrev fE:=d dA dA
abbrev tP:=d fE fE
abbrev Fb:=f cG tP
abbrev plT:=r lJ (f Fb (c lJ lJ))
abbrev Fc:=ml 27 63 0 945 0 12
abbrev plU:=a Fc Fc
abbrev plV:=a plU plU
abbrev Fd:=B 27 (B 27 (B 54 plI (B 54 hX (E 27 (E 14 (D 7 (m plL plL) E5) (D 7 E5 E5)) (c (D 18 E6 (y E6 E6)) lJ)))) plS) (B 27 (b (b plT plT) (a Fc (a plV plV))) plS)
abbrev fF:=e dV dV
abbrev Fe:=ml 5 9 0 18 0 3
abbrev plW:=a Fe (a Fe Fe)
abbrev plX:=b fF plW
abbrev plY:=b plX plX
abbrev plZ:=c pV pV
abbrev pl0:=b (g e3 fF) (e plZ plZ)
abbrev Ff:=ml 5 19 0 38 0 3
abbrev pl1:=j aA (b gA (a (ml 3 12 0 0 0 3) (ml 3 12 0 0 12 0)))
abbrev Fg:=b pl1 lC
abbrev pl2:=p fA fA
abbrev pl3:=b c4 c4
abbrev Fh:=ml 3 17 0 17 0 2
abbrev pl4:=b pH pH
abbrev pl5:=b aT (a (ml 5 9 0 0 0 5) (ml 5 9 0 0 9 0))
abbrev pl6:=g e3 (g c6 fF)
abbrev Fi:=ml 5 31 0 62 0 3
abbrev pl7:=b (f pl1 (b (p c7 qE) fA)) (a Fi (a Fi Fi))
abbrev Fj:=ml 3 243 0 630 33 0
abbrev Fk:=c Fj (a Fj Fj)
abbrev pl8:=b Fk Fk
abbrev pl9:=k (j D3 (j aK (b (g aR VP) (a (ml 3 20 0 0 0 3) (ml 3 20 0 0 20 0))))) (j Fg Fg)
abbrev pmA:=b peZ lC
abbrev pmB:=c pl9 (b pe0 (b pmA pmA))
abbrev pmC:=c (ml 3 30 0 45 15 0) aK
abbrev Fl:=ml 3 29 0 58 0 1
abbrev Fm:=ml 3 7 0 14 0 1
abbrev tQ:=a Fm Fm
abbrev Fn:=c Fm tQ
abbrev pmD:=W 0 dL Fn
abbrev pmE:=b pmD pmD
abbrev pmF:=c pl9 (b (b (b pmC pmC) (b (c Fl (a Fl Fl)) (b pmE pmE))) (c (ml 3 122 0 183 61 0) s9))
abbrev pmG:=l (l pmB pmB) (n Fk pmF)
abbrev pmH:=C 18 (d (B 4 (h (k (b plY plY) (b (j pl0 pl0) (b (b fF fF) (a Ff (a Ff Ff))))) (c (j (b (j D4 D4) (b fY pjV)) Fg) (b (b pl2 (T 0 fA (b pl3 pl3))) (b pl2 (p (p c7 cE) (c Fh (a Fh Fh))))))) (k (k (b pl4 (a (ml 5 30 0 30 0 4) (b pl5 pl5))) (k pl4 (k (f bR fA) (j pl6 pl6)))) (j pl7 pl7))) (c pl8 pl8)) (B 9 pmG pmG)
abbrev Fo:=A 243 tK (A 135 Fd (A 108 pmH Fd))
abbrev pmI:=ml 3 243 0 99 210 0
abbrev Fp:=n pmI pmF
abbrev pmJ:=n pmI Fp
abbrev pmK:=m pmJ pmJ
abbrev pmL:=b tC tC
abbrev pmM:=ml 3 123 0 246 0 1
abbrev pmN:=c (ml 3 243 0 468 87 0) (b (c (ml 2 120 0 12 114 0) (b Eh (b pmL pmL))) (a pmM pmM))
abbrev pmO:=b piC (b pkO Ez)
abbrev pmP:=b e9 (p c9 o8)
abbrev pmQ:=p pmP pmP
abbrev pmR:=ml 4 30 0 30 0 3
abbrev Fq:=c pmR (a pmR (d e9 e9))
abbrev Fr:=b (i m5 bL) pjN
abbrev lK:=ml 4 15 0 15 0 3
abbrev pmS:=c Fr (a lK lK)
abbrev pmT:=h Fq (b pmS hU)
abbrev pmU:=C 15 (F 6 (D 3 Fp Fp) pmK) (C 6 (D 9 (d pmN pmN) (F 9 (b (c pmO pmO) (d pmQ pmQ)) (z (h (b Fq hS) (h Fq (b pmS (p QM pjL)))) (h pmT pmT)))) pmK)
abbrev tR:=ml 9 27 0 108 15 0
abbrev pmV:=b (T 2 aZ Z6) a4
abbrev pmW:=D 2 pmV pmV
abbrev lL:=ml 5 27 0 60 15 0
abbrev Fs:=y tR (y tR (y tR (y tR (C 5 (A 4 pk8 pmW) (v lL (b m7 (b i3 i3)))))))
abbrev pmX:=C 9 Fs Fs
abbrev pmY:=c Fs lJ
abbrev pmZ:=B 54 (a hX hX) (L 18 (A 18 pmX pmX) (D 9 pmY pmY))
abbrev pm0:=c tN tN
abbrev tS:=e pm0 pm0
abbrev pm1:=c tS tS
abbrev pm2:=c hC hC
abbrev pm3:=g e6 (e Ee Ee)
abbrev pm4:=c (m (ml 6 9 0 24 5 0) (i pcB pm2)) (c pm3 pm3)
abbrev lM:=ml 7 9 0 28 5 0
abbrev tT:=g aE cW
abbrev pm5:=a lM (a lM tT)
abbrev Ft:=c dL aO
abbrev Fu:=Z 1 0 0 (V (U Ft)) (U (V (U Ft)))
abbrev pm6:=F 2 eU (F 2 eU (i z5 oM))
abbrev pm7:=A 4 (s (g (f aR bE) Fu) (m (ml 6 8 0 12 6 0) (e eL bG))) (x pm6 pm6)
abbrev pm8:=L 8 pm7 pm7
abbrev hY:=ml 9 27 0 90 17 0
abbrev pm9:=y hY (y hY (y hY (y hY (y hY (y hY (B 9 yX (H 9 iM (H 9 b2 (H 9 b2 pcW)))))))))
abbrev Fv:=c Cg Cg
abbrev pnA:=A 1 e3 e3
abbrev pnB:=D 2 pnA pnA
abbrev tU:=ml 13 27 0 169 14 0
abbrev Fw:=a tU tU
abbrev pnC:=a Fw Fw
abbrev pnD:=f (B 9 (g e5 (e Fv Fv)) (E 9 (f e5 Fv) (F 9 yO (G 8 e3 (E 4 pnB pnB))))) (a tU (a pnC pnC))
abbrev pnE:=c b5 b5
abbrev pnF:=e pnE pnE
abbrev tV:=ml 13 27 0 182 13 0
abbrev Fx:=a tV tV
abbrev pnG:=a tV Fx
abbrev tW:=e eT eT
abbrev pnH:=i a7 tW
abbrev pnI:=ml 14 18 0 108 0 8
abbrev tX:=H 1 bD (F 1 dO cT)
abbrev Fy:=k gH (x CM (j tX tX))
abbrev pnJ:=h Zm (O 3 aX By)
abbrev pnK:=ml 14 18 0 90 0 9
abbrev Fz:=ml 4 14 0 20 9 0
abbrev tY:=e cT bL
abbrev FA:=k gH (x Fz (j tY tY))
abbrev pnL:=ml 6 14 0 30 9 0
abbrev tZ:=f aX d6
abbrev FB:=ml 3 8 0 12 4 0
abbrev pnM:=m pnL (H 3 tZ (d Qf (a FB FB)))
abbrev pnN:=C 5 (o FA FA) (l FA (h d2 pnM))
abbrev pnO:=ml 27 36 0 432 0 15
abbrev pnP:=a pnO pnO
abbrev pnQ:=a pnP pnP
abbrev pnR:=a EZ (a E0 E0)
abbrev pnS:=a pnR pnR
abbrev pnT:=B 27 (B 81 (D 54 pmZ pmZ) (E 81 pm1 (D 81 tS (E 18 (A 18 (E 32 (D 7 (h pm4 pm4) (c (w (ml 7 18 0 56 10 0) (b (O 7 a2 (F 7 eZ (F 7 a2 paZ))) (g a2 gG))) (b pm5 pm5))) (E 16 pm8 pm8)) (C 9 pm9 pm9)) (D 9 pnD pnD))))) (b (E 27 pm1 (D 27 tS (a (E 18 (y (d (b (g EY Q7) (b pnF pnF)) pnG) (y (e pnH (a pnI pnI)) (C 5 (o Fy Fy) (l Fy (h d2 (m (ml 6 14 0 36 8 0) pnJ)))))) (A 18 (e pnH (a pnK pnK)) (y pnN pnN))) (a pnQ pnQ)))) (c pnS pnS))
abbrev pnU:=F 459 (B 27 pmU pmU) (F 432 pmH (B 216 pnT pnT))
abbrev pnV:=ml 26 30 0 150 0 21
abbrev a5:=d dA fE
abbrev t0:=d a5 a5
abbrev fG:=d dA t0
abbrev FC:=e fG fG
abbrev t1:=e (a pnV pnV) (i dA FC)
abbrev bJ:=ml 15 53 0 405 26 0
abbrev lN:=a bJ bJ
abbrev pnW:=ml 5 53 0 135 26 0
abbrev FD:=ml 10 26 0 0 26 0
abbrev FE:=ml 10 26 0 0 0 10
abbrev pnX:=e bH bH
abbrev lO:=g aE pnX
abbrev pnY:=e lO lO
abbrev pnZ:=e pnY pnY
abbrev pn0:=b jV jV
abbrev t2:=e d3 d3
abbrev lP:=a (ml 3 26 0 0 0 3) (ml 3 26 0 0 26 0)
abbrev pn1:=b x2 aA
abbrev pn2:=h lP pn1
abbrev FF:=p cX bX
abbrev pn3:=b FF FF
abbrev pn4:=k pn3 (T 2 cL (b Ds bC))
abbrev FG:=o pn4 pn4
abbrev pn5:=C 4 pn2 FG
abbrev t3:=ml 7 53 0 189 26 0
abbrev FH:=a t3 (a t3 t3)
abbrev pn6:=ml 2 12 0 18 3 0
abbrev lQ:=b (c pn6 pn6) (b Ap b2)
abbrev pn7:=b cO a0
abbrev lR:=h b8 pn7
abbrev FI:=n lQ lR
abbrev pn8:=h (b (i (c o6 o6) (e s3 s3)) (b gD gD)) FI
abbrev pn9:=m pn8 pn8
abbrev poA:=D 6 pn9 pn9
abbrev poB:=C 24 (w (B 14 pnZ (H 7 (C 7 pn0 (F 7 aW x0)) (E 7 t2 x0))) (d (w (ml 7 53 0 70 43 0) pn5) FH)) (C 12 poA poA)
abbrev FJ:=A 45 t1 poB
abbrev poC:=a lN lN
abbrev FK:=a bJ poC
abbrev poD:=a bJ (a FK FK)
abbrev FL:=d poD poD
abbrev poE:=b (e (A 45 (A 10 t1 (C 10 lN (C 10 (a pnW pnW) (B 10 (a FD FE) (B 10 (a (ml 10 13 0 0 13 0) (ml 10 13 0 0 0 10)) (E 5 (F 5 iI nE) (C 5 dR Lu))))))) FJ) FL) (e FL FL)
abbrev poF:=A 55 poE poE
abbrev poG:=f Dr (i k5 xX)
abbrev FM:=c lK (a lK sX)
abbrev poH:=ml 7 15 0 45 0 4
abbrev poI:=d (f Fr FM) (a poH (a poH UT))
abbrev poJ:=m lK Fr
abbrev poK:=b sX sX
abbrev FN:=ml 3 9 0 9 6 0
abbrev poL:=b n4 g6
abbrev poM:=E 15 (v (E 5 Dm Dm) (o (d Z3 (b poG poG)) (d Z9 Z5))) (C 9 (h poI poI) (l (c (h poJ poJ) (a poK poK)) (f (b (n (ml 3 15 0 18 9 0) (b g7 (c FN kA))) (c poL poL)) (b FM FM))))
abbrev t4:=a bJ lN
abbrev FO:=d (A 15 (ml 15 53 0 150 43 0) (C 8 pn5 (C 4 FG FG))) t4
abbrev lS:=A 45 poM FJ
abbrev poN:=A 15 FO FO
abbrev FP:=a t4 t4
abbrev FQ:=c lF (a lF lF)
abbrev poO:=c FQ FQ
abbrev poP:=f eX (d poO poO)
abbrev FR:=F 6 m1 (l nI nI)
abbrev poQ:=D 2 (ml 2 13 0 6 10 0) (p Qd aU)
abbrev poR:=D 2 poQ poQ
abbrev poS:=c gP FQ
abbrev lT:=A 15 bJ (A 15 bJ (b (E 15 poP (E 8 (w (ml 7 13 0 21 10 0) (H 7 bO (G 7 aE (G 7 aE FR)))) (C 4 poR poR))) (i (d poS poS) (e (c gP gP) poP))))
abbrev lU:=A 15 lN (A 15 bJ (A 15 bJ (A 15 bJ lT)))
abbrev poT:=a bJ (a FP FP)
abbrev poU:=d (D 15 FP (A 15 t4 lU)) (c poT poT)
abbrev FS:=A 15 poU poU
abbrev poV:=D 345 (A 110 poF poF) (B 60 (L 30 (D 135 (A 75 (A 15 poM (A 15 t1 (A 15 t1 FO))) lS) (A 60 lS (A 30 poN poN))) FS) (L 30 FS FS))
abbrev dB:=ml 53 61 0 1647 0 26
abbrev poW:=a dB dB
abbrev FT:=a poW poW
abbrev FU:=a FT FT
abbrev FV:=a FU FU
abbrev poX:=a dB FT
abbrev poY:=a dB (a poX poX)
abbrev t5:=a dB (a poY poY)
abbrev poZ:=A 15 bJ lU
abbrev po0:=D 15 poC poZ
abbrev FW:=D 15 po0 po0
abbrev t6:=ml 31 53 0 837 26 0
abbrev FX:=a t6 t6
abbrev hZ:=ml 4 53 0 108 26 0
abbrev lV:=b a2 a2
abbrev po1:=f eN lV
abbrev FY:=F 4 hZ (k AX (k yI (A 1 po1 po1)))
abbrev po2:=F 4 hZ (F 4 hZ (F 4 hZ (F 4 hZ (F 4 hZ FY))))
abbrev po3:=A 4 po2 po2
abbrev FZ:=C 16 lU (D 8 po3 po3)
abbrev po4:=E 31 FW (A 31 (a t6 (a FX FX)) FZ)
abbrev po5:=a dB FU
abbrev po6:=a po5 po5
abbrev po7:=O 61 (a dB (a FV FV)) (D 61 t5 (a po4 po6))
abbrev po8:=E 61 po7 po7
abbrev t7:=g eG tF
abbrev F0:=k pn3 (T 2 cL (j t7 t7))
abbrev po9:=b (b iQ gK) aA
abbrev ppA:=h lP po9
abbrev F1:=ml 12 53 0 312 27 0
abbrev F2:=a F1 F1
abbrev F3:=ml 24 53 0 624 27 0
abbrev F4:=a F3 F3
abbrev F5:=d (d (y (ml 9 53 0 81 44 0) (C 5 (o F0 F0) (l F0 ppA))) (a F1 F2)) (a F3 F4)
abbrev ppB:=y F5 F5
abbrev F6:=A 27 ppB (A 18 F5 ppB)
abbrev ppC:=A 45 F6 F6
abbrev ppD:=q bQ bQ
abbrev F7:=n (c bY bY) (H 3 (c An An) (r Xo (Z 8 0 0 (V (U ppD)) (U (V (U ppD))))))
abbrev ppE:=ml 3 14 0 18 8 0
abbrev ppF:=d (d (z (h F7 F7) (h F7 (m (ml 9 14 0 18 12 0) (n ppE (i (n FB (n aS EP)) (d hN hN)))))) (a F2 F2)) (a F4 F4)
abbrev ppG:=A 12 ppF ppF
abbrev F8:=C 15 lU lU
abbrev ppH:=E 31 F8 FZ
abbrev ppI:=B 61 (E 30 F8 F8) ppH
abbrev F9:=ml 53 121 0 3267 0 26
abbrev ppJ:=a F9 F9
abbrev ppK:=a F9 (a ppJ ppJ)
abbrev ppL:=B 363 (B 408 (L 90 ppC ppC) (L 93 (D 165 (A 75 lS lS) (A 90 lS (A 45 poB FJ))) (A 48 F6 (A 24 ppG ppG)))) (A 121 (A 121 ppI ppI) (A 121 (a ppK ppK) (B 61 (E 30 FW FW) po4)))
abbrev ppM:=D 951 ppL ppL
abbrev ppN:=C 15 lT lT
abbrev ppO:=D 4 FY FY
abbrev ppP:=C 8 ppO ppO
abbrev ppQ:=A 61 (E 62 (A 30 ppN ppN) (C 32 (A 15 lT lT) (A 16 ppP ppP))) ppH
abbrev ppR:=B 183 ppQ ppQ
abbrev ppS:=b t5 t5
abbrev ppT:=a dB FV
abbrev ppU:=D 15 FK poZ
abbrev ppV:=a t6 FX
abbrev ppW:=O 61 (a dB (a ppT ppT)) (D 61 t5 (a (E 31 (D 15 ppU ppU) (A 31 (a ppV ppV) FZ)) po6))
abbrev ppX:=E 122 (c (A 732 (ml 53 122 0 3294 0 26) (A 366 ppR ppR)) (a ppS ppS)) (E 61 ppW ppW)
abbrev ppY:=E 854 ppX ppX
lemma p1D:Aug 53 486 536 12867 0 0 0:=E 8594 (A 2019 pW1 (C 1026 (C 522 (D 279 (A 126 pW5 (A 108 tK Fd)) (A 261 tK Fo)) (D 261 Fo Fo)) (C 513 pnU pnU))) (E 3416 (E 3804 (E 244 (E 565 poV poV) (E 122 po8 po8)) (C 1902 ppM ppM)) (E 1708 ppY ppY))
abbrev Ga:=b c4 cE
abbrev ppZ:=c Ga Ga
abbrev pp0:=c ppZ ppZ
abbrev pp1:=b pp0 pp0
abbrev t8:=g aR b4
abbrev h0:=b t8 o0
abbrev pp2:=ml 4 26 0 96 2 0
abbrev pp3:=ml 7 26 0 130 0 2
abbrev pp4:=a pp3 pp3
abbrev pp5:=F 1 pp1 (a (d (j bB h0) (a pp2 pp2)) (a pp4 pp4))
abbrev pp6:=t pp5 pp5
abbrev pp7:=ml 26 26 0 390 0 11
abbrev pp8:=i a9 Bl
abbrev pp9:=b tZ (d pp8 pp8)
abbrev pqA:=ml 12 14 0 112 0 4
abbrev pqB:=b E3 (b Ch Ch)
abbrev pqC:=g bA AH
abbrev pqD:=j bG pqC
abbrev pqE:=ml 4 13 0 24 7 0
abbrev Gb:=c pqD (a pqE pqE)
abbrev pqF:=ml 13 28 0 196 0 6
abbrev pqG:=a pqF pqF
abbrev pqH:=a pqG pqG
abbrev lW:=a a5 a5
abbrev fH:=c lW lW
abbrev Gc:=f (ml 6 27 0 81 0 3) fH
abbrev pqI:=c c6 pV
abbrev Gd:=G 3 c6 Rw
abbrev Ge:=ml 5 27 0 30 21 0
abbrev pqJ:=c a5 lW
abbrev t9:=d pqJ pqJ
abbrev dC:=d dA tP
abbrev pqK:=d dC dC
abbrev pqL:=f cG fE
abbrev Gf:=i pqK (e dC (d pqL (d dA (d tP tP))))
abbrev fI:=C 9 (k (k pp6 pp6) (x (b (a pp7 pp7) (d (b (d pp9 pp9) (a pqA pqA)) (d pqB pqB))) (i (d (d (j Gb Gb) Tv) Ty) (d pqH pqH)))) (b (e (C 9 (f lW Gc) (f (c (z (h (e pqI pqI) Gd) (h Gd Gd)) (a Ge (a Ge Ge))) fH)) (f a5 (d t9 t9))) (a Gf (a Gf Gf)))
abbrev d8:=ml 3 14 0 21 7 0
abbrev lX:=a d8 d8
abbrev Gg:=j rI (f eN lX)
abbrev pqM:=ml 8 26 0 128 10 0
abbrev pqN:=A 1 Dz (d Gg (a pqM pqM))
abbrev uA:=ml 3 27 0 45 12 0
abbrev dD:=c uA (a uA uA)
abbrev pqO:=ml 2 12 0 6 9 0
abbrev pqP:=c pqO eE
abbrev uB:=c lI (b pqP gP)
abbrev h1:=Y 36 0 0 uB (U dD)
abbrev pqQ:=f dD (f dD h1)
abbrev pqR:=b pqN pqQ
abbrev pqS:=b Aw Aw
abbrev pqT:=j cJ VD
abbrev pqU:=j pqS pqT
abbrev Gh:=t pqU pqU
abbrev Gi:=j oG oG
abbrev uC:=k (b iS bY) (k BF Gi)
abbrev pqV:=ml 6 13 0 54 4 0
abbrev pqW:=a pqV pqV
abbrev Gj:=ml 6 27 0 108 9 0
abbrev Gk:=a Gj Gj
abbrev lY:=b (b aM pqW) Gk
abbrev Gl:=d uC lY
abbrev uD:=l Gh Gl
abbrev pqX:=ml 3 12 0 12 8 0
abbrev pqY:=ml 4 14 0 32 6 0
abbrev pqZ:=b (j (f pqX Yc) (A 1 Cc (d Bz (a pqY pqY)))) h1
abbrev lZ:=ml 15 53 0 375 28 0
abbrev pq0:=C 5 (t pqZ pqZ) (v lZ uD)
abbrev Gm:=H 14 (C 9 (t pqR pqR) (y (ml 27 53 0 675 28 0) (C 5 (o Gh Gh) uD))) (E 7 pq0 pq0)
abbrev l0:=A 15 fI fI
abbrev pq1:=A 70 fI (A 45 Gm (A 30 fI l0))
abbrev pq2:=D 85 pq1 pq1
abbrev Gn:=A 30 l0 l0
abbrev pq3:=D 100 Gn (A 60 (A 15 Gm fI) Gn)
abbrev pq4:=E 160 pq2 pq3
abbrev pq5:=ml 26 52 0 728 0 12
abbrev pq6:=ml 26 26 0 364 0 12
abbrev pq7:=ml 13 26 0 182 12 0
abbrev pq8:=a pq7 pq7
abbrev uE:=ml 2 6 0 4 4 0
abbrev Go:=F 1 uE gQ
abbrev pq9:=ml 6 7 0 28 0 2
abbrev l1:=a pq9 pq9
abbrev prA:=e (d (b (e Go (e pW pW)) l1) (b hV hV)) O3
abbrev prB:=ml 3 26 0 52 0 1
abbrev prC:=ml 7 26 0 78 0 4
abbrev uF:=d (d aN (a prB prB)) (a prC prC)
abbrev prD:=ml 13 26 0 182 0 6
abbrev uG:=d uF (a prD prD)
abbrev prE:=b uG uG
abbrev prF:=a prE prE
abbrev prG:=a uG uG
abbrev prH:=ml 2 6 0 10 1 0
abbrev prI:=c EB eW
abbrev prJ:=H 3 pm2 (r g7 yJ)
abbrev prK:=m (i RR (d prI (i y3 pjS))) (i (c prJ nR) (e cQ cQ))
abbrev prL:=z (a prF prF) (z (a prG prG) (l prK prK))
abbrev prM:=b Dj g6
abbrev prN:=d prM prM
abbrev prO:=f aW lV
abbrev prP:=e tT tT
abbrev prQ:=i (d prN prN) (d prO prP)
abbrev prR:=e prQ prQ
abbrev prS:=a e7 gY
abbrev prT:=b DE prS
abbrev prU:=ml 6 8 0 48 0 0
abbrev Gp:=ml 3 5 0 15 0 0
abbrev prV:=r (W 0 c0 (c Gp (a Gp Gp))) Cj
abbrev prW:=e prV (a jG Rt)
abbrev Gq:=W 0 cA c4
abbrev prX:=p Gq c7
abbrev prY:=c prX prX
abbrev Gr:=ml 13 15 0 75 0 8
abbrev Gs:=ml 7 12 0 49 5 0
abbrev Gt:=a Gs Gs
abbrev prZ:=a Gs Gt
abbrev uH:=W 0 cA jY
abbrev Gu:=c uH uH
abbrev pr0:=e Gu prV
abbrev pr1:=Z 1 0 0 (U (V fU)) eE
abbrev pr2:=ml 6 7 0 24 3 0
abbrev pr3:=b bH (a pr2 pr2)
abbrev pr4:=a (ml 14 14 0 98 0 7) (e pr1 (d pr3 pr3))
abbrev pr5:=b pr4 pr4
abbrev Gv:=e d4 d4
abbrev l2:=b cF cF
abbrev Gw:=b (b (b (g EK Gv) pfA) l2) (b (b (i hC Gv) cF) DM)
abbrev Gx:=a Gw Gw
abbrev uI:=c g9 bP
abbrev pr6:=q jT jT
abbrev pr7:=p aZ aU
abbrev pr8:=b pr7 a4
abbrev Gy:=b gW tC
abbrev pr9:=b pr8 Gy
abbrev fJ:=g aD bB
abbrev fK:=p aU aU
abbrev psA:=b (Y 7 0 0 fK (U jN)) (f pi2 aA)
abbrev Gz:=c aN aN
abbrev GA:=a FD (a FE (a FD (a FE (f aN (d Gz Gz)))))
abbrev psB:=ml 2 10 1 9 0 0
abbrev psC:=F 2 b0 (u psB psB)
abbrev psD:=ml 3 105 0 24 97 0
abbrev psE:=i BS plW
abbrev psF:=b psE psE
abbrev psG:=a jU Ax
abbrev psH:=b fF psG
abbrev GB:=ml 5 27 0 54 0 3
abbrev GC:=ml 4 14 0 28 0 2
abbrev uJ:=a GC GC
abbrev l3:=d aA uJ
abbrev psI:=ml 4 58 0 116 0 2
abbrev psJ:=d tE (a psI psI)
abbrev psK:=b (b (i bW (g aE l3)) (d aK hR)) psJ
abbrev psL:=a psK psK
abbrev GD:=d (B 7 (b GA GA) (B 7 GA (B 7 (q g8 g8) (O 7 g8 (D 7 (a dS dS) (w dS (F 4 pc5 (D 2 psC psC)))))))) (f (f psD (f psD (b (b psF psF) (b (b psH psH) (a GB (a GB GB)))))) (c psL psL))
abbrev pYC:=A 50 fI (A 35 fI (C 21 (w (A 6 (j (a pq5 pq5) (j (a pq6 pq6) (E 1 pq8 prA))) prL) (A 6 (j (a (ml 26 52 0 676 0 13) (b prR prR)) (i (e (i (A 1 (ml 11 13 0 99 4 0) (d prT (e (a prU prU) cW))) (e prW prW)) (i (g (ml 3 10 0 3 9 0) (e prY prY)) (a Gr (a Gr Gr)))) (d (b (e prZ prZ) (e pr0 pr0)) pr5))) prL)) (D 14 (w (d Gx (d Gx (f (b (b (a (ml 6 24 0 72 0 3) (f (ml 2 24 0 4 22 0) (b yQ yQ))) (b (b g3 g3) (c (b uI (b pr6 pr6)) (c eX bR)))) (a (ml 6 54 0 162 0 3) (f pr9 (b (f (ml 2 26 0 2 25 0) (b fJ fJ)) psA)))) Gx))) GD) (w GD GD))))
abbrev GF:=b dM dM
abbrev GG:=ml 2 53 0 14 46 0
abbrev l4:=p (c m1 aE) aU
abbrev psM:=j cL l4
abbrev uK:=c t3 (a FH FH)
abbrev uL:=c uK uK
abbrev psN:=d uL uL
abbrev d9:=ml 27 53 0 729 26 0
abbrev uM:=a d9 d9
abbrev GH:=a d9 uM
abbrev uN:=a GH GH
abbrev uO:=a d9 uN
abbrev psO:=e uO uO
abbrev psP:=A 30 Gm l0
abbrev pYE:=E 160 (D 110 (A 11 l0 (i (d (c (a (C 5 (h (F 2 eV (u eV eV)) (h (d fJ fJ) (d r2 GF))) (o (k (b L4 pO) (j (b (i (c aR (ml 2 3 0 3 2 0)) aJ) dM) h0)) (F 2 GG (F 2 GG (D 2 GG (j eV psM)))))) (d uK uK)) (c uL uL)) (a psN psN)) (a psO psO))) (A 55 psP psP)) pq3
abbrev psQ:=B 641 (B 295 pq4 (E 125 pq2 (D 65 Gn pYC))) (B 311 pq4 pYE)
abbrev psR:=ml 24 26 0 384 10 0
abbrev psS:=d t0 t0
abbrev psT:=b QV t0
abbrev psU:=b x5 a5
abbrev l5:=h bY tL
abbrev psV:=h lP l5
abbrev l6:=l psT (l psU (d psV psU))
abbrev GI:=ml 51 53 0 1428 25 0
abbrev psW:=d rA rA
abbrev uP:=ml 2 8 0 6 5 0
abbrev psX:=f uP (b rT rT)
abbrev psY:=f aH cN
abbrev GJ:=ml 4 8 0 20 3 0
abbrev psZ:=E 1 (e psY psY) (d (F 1 uP (p bA cX)) (a GJ GJ))
abbrev l7:=l Yw (j (E 2 (d psX psX) (d (F 2 uP (j bA bA)) (b kT kT))) psZ)
abbrev ps0:=e g0 g0
abbrev ps1:=s (b psW psW) (a l7 ps0)
abbrev GK:=b a1 a0
abbrev ps2:=H 3 gR (s aM (d GK aM))
abbrev l8:=ml 3 27 0 27 0 2
abbrev fL:=b fY bR
abbrev uQ:=b eY eY
abbrev ps3:=e EQ bL
abbrev ps4:=d fC ps3
abbrev ps5:=ml 7 13 0 65 0 2
abbrev ps6:=b (i ps4 q5) (a ps5 ps5)
abbrev uR:=ml 2 7 0 4 5 0
abbrev ps7:=f uR ps3
abbrev ps8:=d (b (d fC ps7) q5) tO
abbrev GM:=ml 14 27 0 189 0 7
abbrev ps9:=a GM (a GM GM)
abbrev GN:=b ps9 ps9
abbrev uS:=H 12 (a (l (b (a psR psR) psS) l6) (a GI (a GI GI))) (C 6 (h ps1 ps1) (l (b (a ps2 (d (c (a (ml 3 27 0 9 24 0) (b eI bU)) (c l8 fL)) (b (i kI eY) uQ))) (a qH Bx)) (a (k (d ps6 (b E3 ES)) (j ps8 ps8)) GN)))
abbrev ptA:=u (ml 2 14 0 10 9 0) Bz
abbrev ptB:=ml 8 26 0 120 11 0
abbrev uT:=c uE kO
abbrev ptC:=f uE uT
abbrev ptD:=e (f hO aT) Vt
abbrev ptE:=e ptD ptD
abbrev ptF:=ml 9 14 0 81 5 0
abbrev ptG:=ml 7 14 0 56 0 3
abbrev uU:=a ptG ptG
abbrev ptH:=ml 4 14 0 42 0 1
abbrev ptI:=a ptH ptH
abbrev GO:=d aA ptI
abbrev ptJ:=e (g (b ptC ptC) (a ptE ptE)) (a (e (b (f (c prH prH) Av) rW) (a ptF ptF)) (d uU GO))
abbrev ptK:=b kJ kJ
abbrev GP:=a (i (e (b zZ zZ) (e rW rW)) (e k1 k1)) (a ptK ptK)
abbrev ptL:=a Au Au
abbrev ptM:=k GP (G 2 (r ph2 (a (e (Z 1 0 0 (U (V fU)) aX) (e ptL aT)) (d s5 s5))) (a CJ (a rQ rQ)))
abbrev ptN:=F 1 (ml 2 27 0 14 20 0) (j Ss (f eN jN))
abbrev GQ:=c fE fE
abbrev GR:=d GQ GQ
abbrev ptO:=c GR GR
abbrev GS:=a fG fG
abbrev uV:=a GS GS
abbrev ptP:=e uV uV
abbrev ptQ:=ml 3 27 0 21 20 0
abbrev ptR:=a ptQ ptQ
abbrev ptS:=A 10 uS (C 5 (B 4 (b (e (a (d SO (a ptB ptB)) Vy) (a ptJ ptJ)) (d GP GP)) (o ptM ptM)) (h (i (d (f (t ptN ptN) ptO) uV) ptP) (i (d (f (d (h (c eI eI) (b o1 (c gL gL))) (c ptR ptR)) ptO) uV) ptP)))
abbrev uW:=ml 3 53 0 75 28 0
abbrev ptT:=D 3 uW (h aN (b xC aA))
abbrev GU:=ml 6 53 0 168 25 0
abbrev GV:=ml 13 53 0 364 25 0
abbrev GW:=ml 26 53 0 728 25 0
abbrev GX:=d (d (d (n (a uW uW) (n uW ptT)) (a GU (a GU GU))) (a GV (a GV GV))) (a GW (a GW GW))
abbrev GY:=ml 51 53 0 1377 26 0
abbrev ptU:=ml 13 16 0 128 0 5
abbrev ptV:=ml 13 24 0 168 0 6
abbrev ptW:=a ptV ptV
abbrev ptX:=a ptW ptW
abbrev ptY:=a ptX ptX
abbrev GZ:=d (b (F 1 uE Go) a3) k1
abbrev ptZ:=ml 3 14 0 28 0 1
abbrev pt0:=a ptZ ptZ
abbrev l9:=d aA pt0
abbrev pt1:=f a5 fH
abbrev pt2:=c pt1 pt1
abbrev pt3:=F 1 uR fC
abbrev uX:=F 1 uR pt3
abbrev pt4:=ml 8 13 0 64 5 0
abbrev pt5:=a pt4 pt4
abbrev G0:=d (j bG uX) pt5
abbrev pt6:=a AK AK
abbrev G1:=d jY jY
abbrev G2:=a q8 G1
abbrev pt7:=g (r aH eM) (e G2 G2)
abbrev mA:=a gZ (a gZ gZ)
abbrev pt8:=g jW (c gZ (a mA mA))
abbrev pt9:=e pt8 pt8
abbrev puA:=c (d pt7 pt7) pt9
abbrev puB:=ml 7 8 0 40 0 2
abbrev puC:=a aT aT
abbrev puD:=q (a qN qN) (c aT puC)
abbrev puE:=e puD puD
abbrev puF:=j (e (q (a G0 B4) (c pt6 pt6)) puA) (E 1 puA (c (g (i uX (a puB puB)) (c puE puE)) pt9))
abbrev puG:=o puF puF
abbrev puH:=H 6 (m (m GX GX) (a GX (a GY (a GY GY)))) (E 4 (H 1 (O 1 (d cD Dc) (a (a (d (d Ur (b aM BP)) (e tW (a ptU ptU))) YW) (e ptY ptY))) (a (e (i GZ (d l9 uU)) pnZ) (f dC (d pt2 pt2)))) puG)
abbrev puI:=A 15 uS puH
abbrev puJ:=A 30 puH puI
abbrev puK:=A 15 uS uS
abbrev puL:=A 30 puK puI
abbrev uY:=D 45 puL puJ
abbrev puM:=f bN aX
abbrev puN:=b (f (b puM tQ) kG) P3
abbrev G3:=E 2 pqN (t puN puN)
abbrev G4:=b pqP (b cR prS)
abbrev G5:=T 0 aZ j4
abbrev puO:=n lQ (l (b G5 fK) lR)
abbrev puP:=l (d G4 G4) puO
abbrev puQ:=b fJ bU
abbrev puR:=n lQ FI
abbrev G6:=ml 3 105 0 30 95 0
abbrev G7:=b sT sT
abbrev puS:=k (b (b Ek bY) lP) (k G7 (k sT Gi))
abbrev G8:=b (b G7 G7) (b KH (a (ml 3 27 0 0 0 3) (ml 3 27 0 0 27 0)))
abbrev puT:=a G6 G8
abbrev puU:=i g5 Bl
abbrev G9:=a kV kV
abbrev puV:=f puU (c G9 G9)
abbrev Ha:=b mA mA
abbrev puW:=b (E 1 puV puV) Ha
abbrev Hb:=f kV o4
abbrev puX:=i (f puU Hb) mA
abbrev Hc:=b uH uH
abbrev puY:=f tL Hc
abbrev puZ:=ml 4 52 0 156 0 1
abbrev uZ:=ml 3 9 0 15 4 0
abbrev pu0:=c uZ (i a9 tQ)
abbrev pu1:=ml 4 16 0 48 0 1
abbrev pu2:=ml 4 28 0 84 0 1
abbrev pu3:=a pu2 pu2
abbrev pu4:=ml 7 15 0 63 6 0
abbrev pu5:=d (n EI (n EI sB)) (a pu4 pu4)
abbrev u0:=c kL (a rB rB)
abbrev pu6:=e u0 u0
abbrev Hd:=f uA (d dD dD)
abbrev mB:=ml 13 27 0 195 12 0
abbrev u1:=a mB mB
abbrev u2:=a mB u1
abbrev He:=a mB (a u2 u2)
abbrev Hf:=ml 26 27 0 390 12 0
abbrev pu7:=a Hf Hf
abbrev Hg:=ml 2 13 0 10 8 0
abbrev h2:=j aZ fC
abbrev pu8:=b (F 1 Hg h2) j1
abbrev pu9:=ml 7 27 0 105 12 0
abbrev pvA:=a pu9 pu9
abbrev pvB:=a tV (a Fx Fx)
abbrev pvC:=d pvB pvB
abbrev pvD:=ml 3 14 0 30 4 0
abbrev Hh:=j dN (f B8 (a pvD pvD))
abbrev pvE:=j Mo Hh
abbrev pvF:=A 1 pvE pvE
abbrev u3:=j qC pqT
abbrev pvG:=ml 14 26 0 224 10 0
abbrev Hi:=ml 17 53 0 476 25 0
abbrev pvH:=ml 12 26 0 156 13 0
abbrev h3:=ml 5 26 0 55 15 0
abbrev pvI:=ml 8 26 0 104 13 0
abbrev Hj:=d h2 BP
abbrev pvJ:=c q2 q2
abbrev pvK:=g cM cB
abbrev pvL:=u j9 BU
abbrev pvM:=d (j pvL pvL) pvJ
abbrev Hk:=ml 10 27 0 120 15 0
abbrev Hl:=a Hk (a Hk Hk)
abbrev pvN:=a mB (a u1 u1)
abbrev Hm:=j x3 (j pr7 l4)
abbrev Hn:=ml 5 53 0 160 21 0
abbrev pvO:=f (F 2 (ml 2 53 0 30 38 0) Hm) (a Hn (a Hn Hn))
abbrev pvP:=o pvO pvO
abbrev pYQ:=E 105 (D 105 puL (A 45 (A 30 (C 15 (B 9 (h G3 G3) (z G3 (A 6 (ml 26 27 0 297 0 15) (l puP (l (d puQ puQ) puR))))) (C 9 (l (c (m G6 puS) puT) (n puT (c puS G8))) (d (B 5 (k puW puW) (h (j puX puX) (h hD (n GF puY)))) (f G8 (f G6 (b (a (ml 4 52 0 156 13 0) (a puZ puZ)) (b (b (c RL pu0) (a (ml 4 16 0 48 4 0) (a pu1 pu1))) (a (ml 4 28 0 84 7 0) pu3)))))))) puK) (H 27 (E 9 (b (q (y Wy (y ps0 (m (s pu5 pu5) l7))) (q u0 u0)) (c pu6 pu6)) (x (e (d (F 7 (a Hd Hd) (D 7 Hd (B 7 paM (H 7 c3 (G 7 bO (O 7 bO paO)))))) He) (d He He)) (a (x (ml 27 52 0 728 0 13) (E 2 pu7 (o u1 (d (t pu8 pu8) pvA)))) (e pvC pvC)))) (E 12 (A 10 (t (D 2 pvF pvF) (a (d u3 (b (a pvG pvG) fG)) (a Hi (a Hi Hi)))) (B 5 (o (m (d hA hA) (a (m pvH (d (d oZ nV) x5)) AC)) (D 2 (f (a h3 (b KO lG)) (a p7 (a p8 p8))) (c (x (a pvI pvI) (j Hj Hj)) (c hA hA)))) (d (c (a (B 4 (e (f (b gA fX) pvJ) (e pvK pvK)) (E 2 pvM pvM)) Hl) (a Hl Hl)) (a pvN pvN)))) (A 4 (C 4 pvP pvP) puG))))) uY
abbrev pvQ:=ml 7 26 0 98 12 0
abbrev Ho:=a pvQ pvQ
abbrev pvR:=ml 14 26 0 196 12 0
abbrev pvS:=a pvR pvR
abbrev pvT:=e (d (C 4 YT Ue) Ho) pvS
abbrev pvU:=ml 26 28 0 392 0 12
abbrev pvV:=a pvU pvU
abbrev pvW:=b pvT pvV
abbrev pvX:=ml 13 14 0 84 0 7
abbrev Hp:=a pvX pvX
abbrev pvY:=e Hp c5
abbrev mC:=e pvY pvY
abbrev u4:=b mC mC
abbrev pvZ:=b u4 u4
abbrev pv0:=a pvZ pvZ
abbrev Hq:=a pv0 pv0
abbrev fM:=e c5 Bv
abbrev Hr:=e fM fM
abbrev Hs:=ml 26 56 0 728 0 13
abbrev pv1:=a Hs Hs
abbrev pv2:=a Hs pv1
abbrev pv3:=e (a rX rX) (r dT (c cQ cQ))
abbrev pv4:=e pv3 pv3
abbrev Ht:=b pv4 pv4
abbrev pv5:=c d8 aA
abbrev Hu:=b pv5 (b Fn Fn)
abbrev pv6:=a qV psA
abbrev pv7:=d (c Hu Hu) (f Hu pv6)
abbrev fN:=c eZ (a eZ eZ)
abbrev pv8:=p fN fN
abbrev Hv:=d fK fK
abbrev pv9:=a lM (a lM lM)
abbrev pwA:=d pv6 (b (f j1 (d pv8 (a pQ Hv))) (e pv9 pv9))
abbrev pwB:=a (d (b pv7 pv7) (b pwA pwA)) Ht
abbrev Hw:=f aN Gz
abbrev u5:=f aN (d Hw Hw)
abbrev pwC:=a Oo y2
abbrev pwD:=b pwC pwC
abbrev Hx:=a u5 (d pwD pwD)
abbrev pwE:=c r3 (a hD hD)
abbrev pwF:=b pwE pwE
abbrev pwG:=a q9 (a kJ kJ)
abbrev pwH:=b pwG pwG
abbrev pwI:=c (a Hx (d pwF pwF)) (c pwH pwH)
abbrev mD:=e kM kM
abbrev fO:=r aM qW
abbrev pwJ:=e (a mD mD) fO
abbrev pwK:=i Fu g3
abbrev pwL:=f g9 uI
abbrev Hy:=ml 7 9 0 36 0 3
abbrev Hz:=a Hy (a Hy Hy)
abbrev pwM:=c b7 fJ
abbrev mE:=f b7 pwM
abbrev mF:=ml 9 13 0 63 6 0
abbrev HA:=a mF mF
abbrev u6:=a mF HA
abbrev HB:=e (d (i (A 1 jA XQ) pwK) (i pwL Hz)) (e mE u6)
abbrev pwN:=f b7 mE
abbrev pwO:=e pwN Cd
abbrev pwP:=f g9 pwL
abbrev u7:=ml 5 7 0 20 3 0
abbrev u8:=a u7 u7
abbrev pwQ:=a u7 u8
abbrev pwR:=i pc4 bL
abbrev pwS:=j jR pwR
abbrev pwT:=d (l nV (j (t h2 h2) pwS)) Wb
abbrev eA:=a jM Ad
abbrev HC:=c jM (a eA eA)
abbrev pwU:=e HC HC
abbrev pwV:=q (c c5 (a fO fO)) (c pwU pwU)
abbrev pwW:=E 7 (q pwI pwI) (c (w (e pwJ pwJ) (A 6 (e HB (e pwO (d (f (ml 3 15 0 3 14 0) (a pG QX)) (i pwP (e pwQ pwQ))))) (A 6 mC (s pwT pwT)))) (e pwV pwV))
abbrev pwX:=E 7 pwW pwW
abbrev pwY:=a hL hL
abbrev pwZ:=f y7 aT
abbrev pw0:=b cE cE
abbrev mG:=f b1 (c b1 b1)
abbrev pw1:=b (g (a (r kO pwY) pwZ) G2) (a (d pw0 pw0) mG)
abbrev u9:=d pw1 pw1
abbrev HD:=f aW bU
abbrev HF:=b fK a4
abbrev pw2:=b rZ rZ
abbrev pw3:=e (H 2 aB Bu) pwY
abbrev pw4:=a l9 l9
abbrev pw5:=ml 7 9 0 0 0 7
abbrev pw6:=ml 7 9 0 0 9 0
abbrev pw7:=a pw5 pw6
abbrev pw8:=a pw5 pw7
abbrev pw9:=b pw8 pw8
abbrev pxA:=E 2 (d u9 u9) (o (a (i (d HD (a (ml 8 14 0 0 14 0) (ml 8 14 0 0 0 8))) (a (ml 14 16 0 0 16 0) (ml 14 16 0 0 0 14))) (f (c HF HF) (d pw2 pw2))) (i (f (b pw3 l1) (c pw4 pw4)) (a (f b1 (d mG mG)) (d pw9 pw9))))
abbrev pxB:=a l8 l8
abbrev pxC:=ml 9 27 0 0 0 9
abbrev mH:=i (f aP cX) bL
abbrev pxD:=d cF cF
abbrev pxE:=f d8 pxD
abbrev pxF:=b pxE pxE
abbrev HG:=f aA pxD
abbrev HH:=ml 7 7 0 0 0 7
abbrev pxG:=a HH (X 0 0 0 (V HH) HH)
abbrev pxH:=b pxG pxG
abbrev vA:=a HG (d pxH pxH)
abbrev pxI:=b vA vA
abbrev pxJ:=b (f gQ c1) (e c1 c1)
abbrev pxK:=b l9 l9
abbrev HI:=a pxK pxK
abbrev pxL:=e Hx Hx
abbrev HJ:=b pxL pxL
abbrev vB:=ml 6 14 0 0 14 0
abbrev pxM:=a vB rZ
abbrev pxN:=a C0 pxM
abbrev pxO:=b pxN pxN
abbrev pxP:=k bU Gi
abbrev vC:=i Bt b4
abbrev vD:=p bF pK
abbrev pxQ:=T 0 fN vD
abbrev vE:=b fN fN
abbrev mI:=b pv8 vE
abbrev pxR:=ml 3 14 0 14 0 2
abbrev pxS:=d (a pxR pxR) aA
abbrev vF:=b pxS pxS
abbrev pxT:=b vF vF
abbrev pxU:=j (d dX d6) (d (i g5 ptL) o0)
abbrev HK:=a vF vF
abbrev pxV:=d (c (j pxU pxU) HK) (c HK HK)
abbrev pY0:=E 7 (s (E 2 pxA pxA) (o (t (b u9 u9) (a (j (d (c pxB fL) (a pxC (a pxC (ml 9 27 0 0 27 0)))) (b (A 1 (ml 13 14 0 14 0 12) (d (b mH nA) (i qL (e bX (f aI (f aI (f aI yP))))))) (d (c bR pcF) Wk))) (b pxF pxF))) (k (d pxI pxI) (E 2 (e vA vA) (d (c (j pxJ pxJ) HI) (c HI HI)))))) (E 7 (d HJ HJ) (C 7 HJ (C 4 (l (b pxO pxO) (c (n (ml 3 56 0 15 51 0) (c (j pxP (b (b vC a0) bU)) (b (b pxQ pxQ) mI))) (a pxT pxT))) (k pxV pxV))))
abbrev pxW:=b tF tF
abbrev vG:=r EK d4
abbrev pxX:=b (b cV bC) fK
abbrev pxY:=c tD tD
abbrev pxZ:=c EG EG
abbrev px0:=d pxZ pxZ
abbrev px1:=b (i f3 hN) hB
abbrev vH:=c aQ aQ
abbrev px2:=b (t px1 px1) (d vH vH)
abbrev px3:=e (d (f b6 lP) (a (ml 8 26 0 0 26 0) (ml 8 26 0 0 0 8))) (a (ml 16 26 0 0 26 0) (ml 16 26 0 0 0 16))
abbrev px4:=e px3 px3
abbrev HL:=b d6 oN
abbrev px5:=a (ml 7 12 0 0 0 7) (ml 7 12 0 0 12 0)
abbrev px6:=g (b dP d6) (f (a EF HL) (a px5 px5))
abbrev px7:=b kT nK
abbrev px8:=b (d px7 px7) (a (ml 8 16 0 0 16 0) (ml 8 16 0 0 0 8))
abbrev px9:=d px8 px8
abbrev pyA:=a (ml 13 27 0 0 0 13) (ml 13 27 0 0 27 0)
abbrev pyB:=a (ml 7 27 0 0 0 7) (ml 7 27 0 0 27 0)
abbrev pyC:=ml 4 27 0 54 0 2
abbrev pyD:=ml 4 13 0 26 0 2
abbrev vI:=a pyD pyD
abbrev HN:=j uX uX
abbrev pyE:=a (ml 7 26 0 0 0 7) (ml 7 26 0 0 26 0)
abbrev pyF:=a pyE pyE
abbrev mJ:=a u5 (d pyF pyF)
abbrev HO:=b d3 Op
abbrev pyG:=c bH c3
abbrev pyH:=r c2 pyG
abbrev pyI:=b pyH (b g8 g8)
abbrev pyJ:=b (b mJ mJ) (b mJ (f HO (c pyI pyI)))
abbrev pyK:=e mJ mJ
abbrev pyL:=b pyK pyK
abbrev pyM:=e u5 u5
abbrev pyN:=m (ml 3 14 0 9 11 0) pn7
abbrev pyO:=f aA (d hB hB)
abbrev pyP:=i (f d8 cF) (e pyO pyO)
abbrev pyQ:=a (ml 13 28 0 0 0 13) (ml 13 28 0 0 28 0)
abbrev vJ:=a (ml 3 28 0 0 0 3) (ml 3 28 0 0 28 0)
abbrev pyR:=c (ml 2 28 1 27 0 0) (ml 2 28 0 28 14 0)
abbrev pyS:=a (ml 7 28 0 0 0 7) (ml 7 28 0 0 28 0)
abbrev pyT:=a (ml 27 28 0 0 0 27) (ml 27 28 0 0 28 0)
abbrev pyU:=e (o (a pyQ pyQ) (d (D 2 (c vJ vJ) (x qV (u pyR pyR))) (a pyS pyS))) (a pyT pyT)
abbrev HQ:=E 7 (d (m (C 4 (d Gw (b (b (f (c (ml 2 24 0 8 20 0) (b pxW pxW)) (c iO iO)) (b (e vG vG) (i vG (e (a k7 (a pM pM)) vG)))) (f (c (ml 2 54 0 18 45 0) (b pxX pxX)) pxY))) (B 4 (d px0 px0) (o px2 px2))) (h (a px4 px4) (s (d (b px6 px6) (a px9 px9)) (s (a pyA pyA) (l (a pyB pyB) (n (a pyC pyC) (k (f A0 (c vI vI)) (f HN (c uJ uJ))))))))) (d pyJ pyJ)) (E 7 (d pyL pyL) (A 4 (l (b pyM pyM) (b (d (l l2 (d (b pyN pv5) vH)) (b HG HG)) (e pyP pyP))) (E 2 pyU pyU)))
abbrev HR:=ml 26 55 0 715 0 13
abbrev HS:=a HR HR
abbrev HT:=ml 26 28 0 364 0 13
abbrev vK:=a HT HT
abbrev HU:=a vK vK
abbrev HV:=ml 14 26 0 182 13 0
abbrev HW:=a HV HV
abbrev mK:=a HW HW
abbrev pyV:=ml 4 26 0 52 13 0
abbrev vL:=a pyV pyV
abbrev pyW:=d T4 vL
abbrev mL:=a nX nX
abbrev vM:=c vL vL
abbrev pyX:=E 2 mK (o mL (f Sq vM))
abbrev h4:=c cD cD
abbrev vN:=a Aq Aq
abbrev pyY:=B 7 (z (a HS HS) (z HU (E 6 mK (d (m pyW pyW) mL)))) (h (k pyX pyX) (j (E 2 mK (o mL (f A1 Px))) (e (d (c Gg h4) vN) (d mL mL))))
abbrev pyZ:=b bP b1
abbrev py0:=b aA GF
abbrev py1:=b aQ py0
abbrev HX:=i jV Wm
abbrev fP:=b l3 l3
abbrev eB:=b fP fP
abbrev py2:=d (h (b (d pyZ pyZ) pkU) (d (b (b r2 aA) aQ) py1)) (b (b (b E4 HX) fP) eB)
abbrev vO:=ml 2 13 1 12 0 0
abbrev HY:=l GK GK
abbrev py3:=B 7 (l py2 py2) (b (b (e (C 7 nX (b (F 6 vO HY) y2)) HW) vK) pv1)
abbrev py4:=a HR HS
abbrev py5:=a (ml 4 26 0 26 0 3) m4
abbrev HZ:=ml 7 26 0 91 13 0
abbrev H0:=a HZ HZ
abbrev H1:=a HZ H0
abbrev vP:=d H1 H1
abbrev py6:=e (d (d Ro py5) H1) vP
abbrev fQ:=a HT vK
abbrev py7:=b py6 fQ
abbrev H2:=u CY BA
abbrev py8:=f b9 py5
abbrev py9:=f H2 py8
abbrev vQ:=k fQ (E 2 vP (t py9 py9))
abbrev pzA:=f b9 (f b9 (f b9 py8))
abbrev pzB:=f b9 pzA
abbrev pzC:=d Az pzB
abbrev mM:=d h4 h4
abbrev pzD:=d mM mM
abbrev pzE:=b py6 (e pzC pzD)
abbrev pzF:=c H2 cD
abbrev pzG:=d h4 (f cD pzB)
abbrev pzH:=a (ml 3 55 0 0 0 3) (ml 3 55 0 0 55 0)
abbrev pzI:=b b5 e0
abbrev pzJ:=b pzI pzI
abbrev mN:=b pzJ pzJ
abbrev pzK:=b (b pzH mN) (b mN mN)
abbrev pzL:=a (ml 3 223 0 36 211 0) pzK
abbrev H3:=b (g aR aG) a0
abbrev pzM:=b (b H3 bU) vJ
abbrev pzN:=b Hc Hc
abbrev pzO:=b o3 aS
abbrev vR:=b (b pzO aA) aK
abbrev pzP:=b l2 l2
abbrev H4:=b (f vR (c vR vR)) pzP
abbrev vS:=b k6 k6
abbrev pzQ:=b vS vS
abbrev pzR:=a gT pS
abbrev pzS:=i (f gV d4) phM
abbrev pzT:=b (c pzR pzR) (a pzS pzS)
abbrev pzU:=O 3 b4 PZ
abbrev pzV:=f aE gD
abbrev pzW:=b (O 3 aG pzU) (a (ml 6 7 0 7 0 5) pzV)
abbrev H5:=e aX bG
abbrev pzX:=a vB C0
abbrev pzY:=b (b (b (b H5 kC) pzX) (a (ml 6 28 0 0 28 0) (ml 6 28 0 0 0 6))) (a (ml 6 56 0 0 56 0) (ml 6 56 0 0 0 6))
abbrev vT:=b fC aU
abbrev pzZ:=ml 2 28 0 28 0 1
abbrev fR:=c pzZ pzZ
abbrev pz0:=ml 2 56 0 56 0 1
abbrev pz1:=t vT vT
abbrev pz2:=b E9 s0
abbrev pz3:=b (d pz2 pz2) (a (ml 6 29 0 0 29 0) (ml 6 29 0 0 0 6))
abbrev pz4:=ml 3 14 0 27 5 0
abbrev pz5:=l (a pz4 pz4) pnJ
abbrev cH:=ml 9 14 0 63 7 0
abbrev H6:=a cH cH
abbrev pz6:=a kB kB
abbrev pz7:=a cH (a cH (d aA pz6))
abbrev pz8:=a cH (a cH (a cH pz7))
abbrev pz9:=a cH H6
abbrev H7:=a cH (a pz9 pz9)
abbrev mO:=q H7 H7
abbrev H8:=b mO mO
abbrev pAA:=a (m cH pz5) pz7
abbrev pAB:=b (b (q pAA H7) mO) H8
abbrev mP:=f cG a5
abbrev H9:=f cG mP
abbrev pAC:=d pqL (f cG H9)
abbrev Ia:=b FC FC
abbrev pAD:=b (b (b (e (f cG dC) (d H9 H9)) (e pAC pAC)) Ia) (b Ia Ia)
abbrev fS:=ml 7 27 0 98 13 0
abbrev mQ:=a fS fS
abbrev pAE:=d (F 2 (ml 2 27 0 26 14 0) (b (k aZ (p iG cX)) a4)) mQ
abbrev pAF:=ml 15 27 0 210 13 0
abbrev pAG:=a pAF pAF
abbrev pAH:=g vO c5
abbrev Ib:=ml 5 14 0 35 7 0
abbrev pAI:=c u7 (a u8 u8)
abbrev pAJ:=p pAI pAI
abbrev pAK:=s (a pAH pwO) (e (c (b (H 2 jD (F 2 oH jE)) rM) (a Ib (a Ib Ib))) (d pAJ pAJ))
abbrev pAL:=c phF (b zY cR)
abbrev pAM:=Y 12 0 0 pAL (U (c uZ (a uZ uZ)))
abbrev pAN:=ml 7 8 0 24 0 4
abbrev pAO:=c d8 lX
abbrev pAP:=E 1 (g (q cB (a gI r0)) (a iN pAM)) (A 1 (e (a pAN pAN) cW) (f ptA (d pAO pAO)))
abbrev Ic:=o (i (f (a (b (f Ag eR) rM) n8) f8) (e f8 f8)) (j pAP pAP)
abbrev pAQ:=ml 2 14 0 20 4 0
abbrev vU:=b a7 (c pAQ pAQ)
abbrev pAR:=ml 14 14 0 140 0 4
abbrev pAS:=e (l (l l5 (k pwS pz1)) (n vU (n vU l5))) (e c5 (a pAR pAR))
abbrev Ie:=ml 27 28 0 336 0 15
abbrev pAT:=a Ie Ie
abbrev pAU:=B 9 Ic (a pAS (a Ie pAT))
abbrev If:=r e8 (f e1 pd0)
abbrev Ig:=e If kH
abbrev pAV:=ml 10 13 0 70 6 0
abbrev pAW:=b dT (a pAV pAV)
abbrev pAX:=d pAW pAW
abbrev pAY:=e (d (k (g aX (d iJ Z7)) (o lV (F 2 aW pkW))) (b eT UK)) fM
abbrev Ih:=b aM Vm
abbrev Ii:=ml 4 7 0 12 4 0
abbrev pAZ:=j PE (a tX (a Ii Ii))
abbrev pA0:=s (a fM fM) (l (a Ih Ih) (t (j pAZ pAZ) (j (c HL XP) (a (F 1 VC H3) (a Fz Fz)))))
abbrev pA1:=z (B 4 (e (b Ig Ig) (a pAX pAX)) (x pAY pAY)) (h pA0 pA0)
abbrev pA2:=d bP bP
abbrev pA3:=a pA2 pA2
abbrev Ij:=c gF kA
abbrev Ik:=t (b pA3 pA3) (i (a (O 1 cY Yf) u8) (c Ij (i n6 i0)))
abbrev pA4:=E 1 Ik Ik
abbrev pA5:=d (j (e H5 H5) (i (f gQ d6) (e d6 d6))) (b eT pt5)
abbrev Il:=a kW a3
abbrev pA6:=c Il Il
abbrev mR:=a Dv Dv
abbrev pA7:=b (c kW Il) (c mR mR)
abbrev pA8:=h (E 2 pA4 pA4) (E 1 (A 1 pA5 pA5) (E 1 (e (e pA6 pA6) (a Gt Gt)) (t (c HD pA7) (c (a (b pwR nA) HD) pA7))))
abbrev pA9:=ml 26 28 0 308 0 15
abbrev pBA:=B 21 (A 10 pA1 pA1) (w (B 7 pA8 pA8) (b (b (w pA9 (w pA9 pvT)) (a mC mC)) (a u4 u4)))
abbrev pBB:=f fD Gy
abbrev h5:=ml 2 27 0 18 18 0
abbrev Im:=ml 3 27 0 27 18 0
abbrev pBC:=a Im l8
abbrev pBD:=f h5 (f h5 (f h5 pBC))
abbrev pBE:=f (a a5 pBD) fH
abbrev pBF:=a lL lL
abbrev Io:=ml 8 8 0 56 0 1
abbrev pBG:=a Io Io
abbrev pBH:=r (g ZH pdM) (X 56 0 0 (V Io) (a pBG pBG))
abbrev pBI:=ml 10 10 0 60 0 4
abbrev pBJ:=r (g pj7 (c s1 s1)) (a (d (i bQ mR) (g aX Ww)) (a pBI pBI))
abbrev pBK:=ml 14 27 0 210 12 0
abbrev pBL:=d fH fH
abbrev vV:=a (e (d (n fD (n fD (n fD (h p6 (j (t lE lE) mH))))) pvA) (a pBK pBK)) (e pBE pBL)
abbrev pBM:=h (s (a (d (f fD pBB) tM) pBE) (f (c (m lL (m lL FI)) (a pBF pBF)) (b (c pBH pBH) (a pBJ pBJ)))) vV
abbrev pBN:=d puO (b i8 (f (ml 2 14 0 2 13 0) (i zG sQ)))
abbrev Ip:=ml 14 27 0 168 15 0
abbrev pBO:=a Ip (a Ip Ip)
abbrev Iq:=a pBN (a pBO pBO)
abbrev pBP:=h (s Iq Iq) vV
abbrev pBQ:=ml 7 27 0 126 9 0
abbrev vW:=p lE aU
abbrev Ir:=j d0 vW
abbrev pBR:=a Ha Ha
abbrev pBS:=ml 4 6 0 20 1 0
abbrev pBT:=a pBS pBS
abbrev pBU:=c Bg Bg
abbrev pBV:=e pBU pBU
abbrev pBW:=q (c (e (F 1 pi6 t8) pBT) (c pBV pBV)) (q gG jW)
abbrev pBX:=L 1 pBW pBW
abbrev pBY:=ml 2 4 0 8 0 0
abbrev pBZ:=d t7 (g (c pBY pBY) dK)
abbrev pB0:=ml 7 8 0 32 0 3
abbrev pB1:=a pB0 pB0
abbrev pB2:=e cW pB1
abbrev pB3:=e (a (b pBZ y1) (f aW pn0)) (a pB2 pB2)
abbrev pB4:=A 1 pB3 pB3
abbrev pB5:=ml 5 14 0 25 9 0
abbrev pB6:=h M5 (a (n pr1 tL) (a pB5 pB5))
abbrev Is:=a mP mP
abbrev pB7:=e dC (d Fb Fb)
abbrev pB8:=a pB7 pB7
abbrev pB9:=b (e (d (n fE pB6) Is) GS) pB8
abbrev pCA:=x ET HN
abbrev pCB:=E 2 Ik (E 2 (a t2 t2) (f pCA (c EU EU)))
abbrev It:=s pCB pCB
abbrev pCC:=C 84 (B 41 pBA pBA) (B 54 (B 15 (B 9 pBM pBP) (z pBP (h vV vV))) (B 33 (B 15 pBM (B 8 (s (a (C 4 (a pBQ pBQ) (C 4 pBC (o Ir Ir))) (e fO (d pBR pBR))) Iq) (C 4 (k pBX pBX) (k pB4 pB4)))) (A 27 (h pB9 pB9) (B 15 (z It It) (B 9 It (a pAS pAT))))))
abbrev pCD:=A 332 (C 66 (A 39 (B 13 pyY pyY) (A 13 (B 13 py3 py3) (z (B 4 (h py4 py7) (k vQ vQ)) (h (h py4 pzE) (j vQ (b (e (d pzF QS) pzG) fQ)))))) (B 42 (C 12 (y (l (c pzL pzL) (n pzK (c (k (j pzH (b (b h0 bU) vJ)) (j pzM pzM)) (b (b (b (c l8 pxB) mI) (b pzN pzN)) (b (b mI mI) (b mI (b vE vE))))))) (F 6 (h (a H4 H4) (b (b (b (b (a (m (ml 6 7 0 6 6 0) Cq) (d vD vD)) (c k6 k6)) (c vS vS)) (c pzQ pzQ)) (b pzT pzT))) (D 3 (h H4 (b (b (b pzW cF) l2) pzP)) (h (a pzY pzY) (a (o (b (b (b vT a4) fR) (c pz0 pz0)) (k (a (ml 4 56 0 0 56 0) (ml 4 56 0 0 0 4)) (k (a (ml 4 28 0 0 28 0) (ml 4 28 0 0 0 4)) (k (a (ml 4 14 0 0 14 0) (ml 4 14 0 0 0 4)) pz1)))) (b pz3 pz3)))))) (z (h (b (i (c (a pz5 (a H6 H6)) pz8) mO) H8) pAB) (h (b (b (q pAA pz8) mO) H8) pAB))) (A 42 (a pAD pAD) (B 24 (z (H 8 (A 4 (ml 25 27 0 325 14 0) (d (x pAE pAE) (a pAG pAG))) (E 4 pAK pAK)) (h Ic Ic)) (B 12 pAU pAU))))) (A 166 pCC pCC)
abbrev pCE:=ml 28 53 0 896 21 0
abbrev pCF:=ml 14 53 0 448 21 0
abbrev vX:=b gN cL
abbrev Iu:=t vX vX
abbrev pCG:=j h2 vT
abbrev pCH:=B 7 (C 4 (o vX Iu) (o Iu Iu)) (d (C 4 l5 (o pCG pCG)) (b (i gD x1) (a (ml 7 14 0 0 0 7) (ml 7 14 0 0 14 0))))
abbrev Iv:=E 14 (a pCE pCE) (C 14 (a pCF pCF) pCH)
abbrev pCI:=A 14 Iv Iv
abbrev vY:=ml 7 53 0 161 30 0
abbrev vZ:=a AY AY
abbrev pCJ:=B 7 d3 FR
abbrev v0:=ml 11 53 0 330 23 0
abbrev pCK:=a v0 (a v0 v0)
abbrev v1:=ml 17 53 0 459 26 0
abbrev pCL:=a v1 (a v1 v1)
abbrev pCM:=a pCL pCL
abbrev Iw:=a v1 pCM
abbrev Ix:=a Iw Iw
abbrev Iy:=e (c (a (f (w vY (w vY (w vY (w vY (B 7 (d aN vZ) (B 7 lO pCJ)))))) (a v0 (a pCK pCK))) Iw) Ix) (c Ix Ix)
abbrev pCN:=w (A 28 pCI pCI) Iy
abbrev pCO:=e (l Ih (j (o f0 (b (t A8 A8) nK)) (e (f (p Pa cX) No) x1))) fM
abbrev pCP:=A 6 (b (e prA pvS) pvV) (z (a Hr Hr) (m pCO pCO))
abbrev mS:=ml 27 28 0 364 0 14
abbrev Iz:=f lQ G4
abbrev pCQ:=d (j oY l4) Iz
abbrev pCR:=w mS (s (o pCQ pCQ) pBN)
abbrev IA:=a mS mS
abbrev v2:=a mS IA
abbrev pCS:=a (a pCR v2) (a v2 v2)
abbrev pCT:=C 14 (w pCP pCP) (B 7 pCS pCS)
abbrev h6:=ml 7 26 0 70 16 0
abbrev pCU:=a H0 H0
abbrev IB:=b (e (c (D 7 h6 (w h6 (w h6 (w h6 (w h6 (w h6 (B 7 lO (H 7 bH FR)))))))) (c pCU pCU)) (a mK mK)) (a HU HU)
abbrev pCV:=f gT kF
abbrev pCW:=b pCV pCV
abbrev pCX:=b Hj oA
abbrev pCY:=D 2 (f rY pCW) (x rS (A 1 pCX pCX))
abbrev v3:=b (a kN kN) aM
abbrev pCZ:=a (b WO pS) v3
abbrev pC0:=c pCZ (a v3 v3)
abbrev v4:=ml 13 14 0 91 7 0
abbrev pC1:=a v4 fO
abbrev IC:=a IA IA
abbrev pC2:=a (a (w mS pCR) IC) (a IC IC)
abbrev pC3:=L 7 pC2 pC2
abbrev pC4:=L 56 pCN (D 28 (D 14 (w IB IB) (w IB (h (E 2 pCY pCY) (e (c pC0 (a rS rS)) (a HV (e pC1 pC1)))))) (E 14 pC3 pC3))
abbrev pC5:=A 28 Iv pCT
abbrev pC6:=A 42 pC5 pC5
abbrev pC7:=L 84 pC6 pC6
abbrev pC8:=B 168 pC7 pC7
abbrev pC9:=i pzU Gv
abbrev pDA:=f aF (f aF a8)
abbrev pDB:=h (b fY aA) pn1
abbrev pDC:=D 3 pDB pDB
abbrev v5:=ml 7 53 0 224 21 0
abbrev ID:=a v5 v5
abbrev pDD:=a v5 (a ID ID)
abbrev IE:=d pDD pDD
abbrev pDE:=e (d (A 21 pCH (C 12 (z (b pC9 (a (ml 6 13 0 13 0 5) pDA)) (h (h r1 pb6) pzW)) (C 6 pDC pDC))) IE) (d IE IE)
abbrev pDF:=w (A 35 pDE pDE) Iy
abbrev IF:=C 2088 (B 375 (B 210 (E 105 (D 45 (A 25 ptS ptS) puJ) uY) (E 105 uY uY)) (B 105 pYQ (A 56 (C 28 (C 7 (c (a (B 7 pvW pvW) Hq) (a Hq Hq)) (c (a (b (w (ml 26 56 0 672 0 14) (b (e (C 4 (o Dd rU) (o rU rU)) fM) Hr)) pv2) (b Ht Ht)) (b pwB pwB))) (B 14 pwX pwX)) (A 28 (A 14 pY0 HQ) (A 14 HQ HQ))))) (F 1162 (A 463 pCD pCD) (B 609 (B 336 (H 119 (D 35 pCN (w pCT Iy)) pC4) pC8) (B 336 (H 119 (D 77 pDF pDF) pC4) pC8)))
abbrev mT:=g dQ kP
abbrev pDG:=e (e t8 pBT) hV
abbrev pDH:=ml 4 26 0 68 9 0
abbrev pDI:=b kH kH
abbrev pDJ:=d (b If If) pDI
abbrev pDK:=a (t (j pDG pDG) (d (F 1 CY (b d0 FF)) (a pDH pDH))) (e pDJ pDJ)
abbrev IG:=s pDK pDK
abbrev pDL:=B 12 (z (s (a (j G0 G0) (b C2 C2)) (a (l Yn (j (o (b mT a3) CU) psZ)) MB)) IG) (z IG IG)
abbrev IH:=b pe4 aQ
abbrev pDM:=b eR aS
abbrev pDN:=b pDM pDM
abbrev pDO:=b IH (b pDN pDN)
abbrev II:=b (b cC Ap) Ky
abbrev pDP:=ml 2 28 0 48 4 0
abbrev pDQ:=ml 2 56 0 96 8 0
abbrev pDR:=b (b II (c pDP pDP)) (c pDQ pDQ)
abbrev pDS:=b H3 aA
abbrev pDT:=j pDS pDS
abbrev pDU:=b (b fL py0) (b aQ (b aA bU))
abbrev pDV:=ml 2 13 0 24 1 0
abbrev pDW:=ml 2 28 0 50 3 0
abbrev pDX:=b (b (c pDV pDV) sO) (c pDW pDW)
abbrev pDY:=ml 4 56 0 196 7 0
abbrev pDZ:=b (b bB bR) aQ
abbrev pD0:=b (b vC dM) aA
abbrev dE:=b aQ aQ
abbrev pD1:=b IH dE
abbrev pD2:=ml 2 28 0 54 1 0
abbrev pD3:=i gA kP
abbrev pD4:=k (f (b II (c pD2 pD2)) (b (b xG lG) pi3)) (o py1 (k pu3 (k ptI (j pD3 pD3))))
abbrev pD5:=C 4 (d (j (k vR (k aQ (j h0 h0))) (j pDZ (b pD0 aQ))) (b pD1 pD1)) (k pD4 pD4)
abbrev pD6:=a g9 g9
abbrev pD7:=c pD6 pD6
abbrev v6:=e pD7 pD7
abbrev IJ:=r pt3 pwP
abbrev pD8:=b oG a0
abbrev pD9:=h (k (b (i uI v6) (b v6 v6)) (k uQ (j IJ IJ))) (f (m (ml 3 56 0 12 52 0) (j pxP (b pD8 bU))) (c mN mN))
abbrev IK:=q (e c4 c4) (c mT mT)
abbrev IL:=X 12 0 0 (V g4) kP
abbrev IM:=q IL IL
abbrev v7:=a Wo (c ER (g g4 IM))
abbrev IN:=q IK IK
abbrev pEA:=c aJ aJ
abbrev pEB:=i (A 1 (a qM qM) (q (g cT pEA) IM)) IN
abbrev pEC:=j pEB pEB
abbrev pED:=C 7 (v pD9 pD9) (B 4 (h (b (g IK v7) (b IN IN)) (b (b (L 3 l1 (L 3 (e Gq Gq) (F 2 pdK (r Uc n6)))) v7) (b v7 v7))) (k pEC pEC))
abbrev pEE:=C 54 (B 23 pDL pDL) (C 34 (A 14 (h (l (d pDO pDO) (n pDR (n pDR (k (j fL (b (b gA aS) aV)) pDT)))) (l (d pDU pDU) (d (k (j fL (b h0 aA)) pDT) (b (c pDX pDX) (a pDY pDY))))) (w pD5 pD5)) (B 17 pED pED))
abbrev pEF:=A 100 pEE pEE
abbrev pEG:=j pqS (b prT (b Av jI))
abbrev IP:=t pEG pEG
abbrev pEH:=ml 6 6 0 30 0 1
abbrev pEI:=a uM uM
abbrev v8:=ml 3 27 0 54 9 0
abbrev IQ:=c v8 (a v8 v8)
abbrev v9:=c IQ IQ
abbrev pEJ:=k (B 7 fF pa0) (f (j vC vC) vE)
abbrev pEK:=F 9 IQ pEJ
abbrev pEL:=f Im v9
abbrev IR:=A 27 uN (A 27 GH (A 27 uM (A 27 d9 (H 18 (C 9 (d v9 v9) (C 9 v9 pEK)) (e (C 9 pEJ pEK) (d pEL pEL))))))
abbrev pEM:=a uN uN
abbrev pEN:=D 27 (a d9 pEM) IR
abbrev pEO:=a uO uO
abbrev wA:=c pEO pEO
abbrev p0H:=B 27 (B 27 (E 27 (D 27 (a (y d9 (y d9 (C 5 (o IP IP) (l IP (d pn2 (b (b (i (a pEH pEH) bH) pqW) Gk)))))) (a pEI pEI)) IR) pEN) (e pEN wA)) (b (e (D 27 pEM IR) wA) (e wA wA))
abbrev mU:=ml 53 225 0 5625 0 28
abbrev IT:=a mU mU
abbrev pEP:=ml 2 26 0 34 9 0
abbrev IU:=b (c pEP pEP) vU
abbrev pEQ:=T 1 cL l4
abbrev IV:=j (p gN cL) pEQ
abbrev pER:=F 2 IU IV
abbrev pES:=C 4 lY (o pER pER)
abbrev pET:=c IU IU
abbrev pEU:=d (l uC uC) (d pET pET)
abbrev pEV:=ml 13 14 0 140 0 3
abbrev pEW:=ml 14 27 0 238 10 0
abbrev pEX:=b (e c5 (a pEV pEV)) (a pEW pEW)
abbrev pEY:=C 4 uC (o IV IV)
abbrev pEZ:=C 14 pEX (C 7 pEY pEY)
abbrev pE0:=ml 53 111 0 2775 0 28
abbrev pE1:=a pE0 pE0
abbrev pE2:=E 5 pEZ (C 5 pEX uD)
abbrev pE3:=ml 53 114 0 2850 0 28
abbrev pE4:=a pE3 pE3
abbrev IW:=a mU IT
abbrev fT:=ml 7 53 0 175 28 0
abbrev IX:=A 4 (ml 4 53 0 100 28 0) (B 4 vZ pmW)
abbrev wB:=F 4 ptT IX
abbrev IY:=w fT wB
abbrev pE5:=F 7 (a fT fT) (F 7 fT (D 7 fT (w fT (w fT IY))))
abbrev pE6:=D 7 pE5 pE5
abbrev pE7:=C 14 pE6 pE6
abbrev IZ:=E 28 pE7 pE7
abbrev wC:=ml 53 57 0 1425 0 28
abbrev pE8:=C 7 IY IY
abbrev pE9:=a wC wC
abbrev pFA:=A 225 IW (A 225 mU (B 113 (B 56 IZ IZ) (B 57 IZ (a (A 57 wC (E 29 (C 14 pE8 pE8) (A 29 (ml 29 53 0 725 28 0) (C 15 (C 7 wB wB) (C 8 wB (C 4 IX IX)))))) (a wC (a pE9 pE9))))))
abbrev pFB:=a IW IW
abbrev pFC:=d (f (D 2 (ml 2 26 0 10 21 0) (j d0 d0)) h4) mM
abbrev pFD:=E 2 pFC pFC
abbrev pFE:=B 4 pv2 (B 4 fQ pFD)
abbrev pFF:=B 9 (B 4 (h (b (e (d pzF mM) pzG) fQ) pzE) pFE) (B 4 (k py7 vQ) pFE)
abbrev pFG:=A 17 pFF pFF
abbrev h7:=b HF fR
abbrev wD:=b h7 h7
abbrev pFH:=b (b (b (b (b a9 bC) a4) d7) h7) wD
abbrev pFI:=b fR (b a4 (b jH jH))
abbrev pFJ:=b pFI pFI
abbrev pFK:=b pFJ pFJ
abbrev pFL:=j pFH (b (b (b (b (b t7 aU) a4) fR) h7) wD)
abbrev pFM:=F 2 (b pFH pFK) (u pFL pFL)
abbrev pFN:=b (b pDZ dE) (b dE dE)
abbrev pFO:=b bP oI
abbrev pFP:=b (b pFO pFO) tE
abbrev I0:=h (c pFN pFN) (b (b (b (b pZ hB) vH) (c dE dE)) (c pFP pFP))
abbrev pFQ:=ml 4 114 0 228 0 2
abbrev pFR:=b j4 j4
abbrev pFS:=b Gy (b pFR pFR)
abbrev I1:=b eB eB
abbrev pFT:=A 13 (o pFM (F 2 (ml 2 447 0 46 424 0) pFM)) (C 7 (D 3 I0 I0) (a (B 7 (b (b (b (b tT (i bO E4)) fP) eB) (d (b dE tE) (a pFQ pFQ))) (B 7 (b (b HO HO) psJ) (b (b (b pCJ l3) fP) eB))) (b (b (b (f pFS (f pFS IH)) eB) I1) (b I1 I1))))
abbrev I2:=b (b (b pD8 aA) aQ) dE
abbrev pFU:=k (j (b (b fL aQ) dE) I2) (j I2 I2)
abbrev pFV:=ml 2 55 0 55 0 1
abbrev pFW:=b (b (b (c pFV pFV) h7) wD) pFK
abbrev pFX:=W 0 a6 aZ
abbrev pFY:=b pFX pFX
abbrev I3:=b pFY pFY
abbrev pFZ:=b (b (b G5 a4) fR) (b fR I3)
abbrev pF0:=b I3 I3
abbrev pF1:=b (b (b (b (b lE aU) a4) fR) h7) wD
abbrev pF2:=C 6 (d pFU (c pFW pFW)) (l pFU (k (j (c pFZ pFZ) (b (b (b (b mH mR) uJ) VM) (c pF0 pF0))) (u pF1 pF1)))
abbrev pF3:=c AL AL
abbrev pF4:=ml 4 28 0 28 0 3
abbrev pF5:=a pF4 pF4
abbrev I4:=c pF5 pF5
abbrev pF6:=ml 4 56 0 56 0 3
abbrev pF7:=a pF6 pF6
abbrev pF8:=c pF7 pF7
abbrev pF9:=a dW dW
abbrev pGA:=W 0 g4 (c pF9 pF9)
abbrev pGB:=b pGA pGA
abbrev pGC:=b I4 (b pGB pGB)
abbrev I5:=W 0 kP Cv
abbrev pGD:=b pF8 (b I4 (b pF3 (b I5 I5)))
abbrev pGE:=ml 7 28 0 112 0 3
abbrev I6:=a pGE pGE
abbrev pGF:=ml 7 56 0 224 0 3
abbrev I7:=a pGF pGF
abbrev pGG:=ml 7 112 0 448 0 3
abbrev pGH:=ml 7 224 0 896 0 3
abbrev pGI:=b (b (b (b (f pk7 (b Cs (d fK Hv))) I6) I7) (a pGG pGG)) (a pGH pGH)
abbrev pGJ:=ml 7 14 0 42 8 0
abbrev pGK:=a t2 (a pGJ pGJ)
abbrev pGL:=ml 7 14 0 42 0 4
abbrev wE:=d (a pGL pGL) l3
abbrev pGM:=a wE wE
abbrev wF:=b wE wE
abbrev pGN:=a wF wF
abbrev pGO:=b wF wF
abbrev pGP:=a pGO pGO
abbrev pGQ:=f Ep (g oO (a iX Ac))
abbrev pGR:=j pGQ pGQ
abbrev pGS:=b (d fC (f uR pg1)) pL
abbrev pGT:=k (a I7 I7) (k (a I6 I6) (k (a uU uU) (A 1 pGS pGS)))
abbrev wG:=b jZ jZ
abbrev pGU:=b wG wG
abbrev pGV:=a pGU pGU
abbrev pGW:=f (g cT Yr) I5
abbrev pGX:=e (c hO hO) aT
abbrev pGY:=e pGX pGX
abbrev pGZ:=g pqC (a pGY pGY)
abbrev pG0:=j pGZ pGZ
abbrev pG1:=C 72 (A 34 pFG pFG) (C 38 (A 17 pFT pFT) (A 26 (m pF2 (d (c I0 (b (b (b (b (b (p IM (c CZ CZ)) pF3) I4) pF8) (b pGC pGC)) (b pGD pGD))) (a pGI pGI))) (A 17 pF2 (B 10 (B 4 (b (b (i (d (m pnL pnM) pGK) pGM) pGN) pGP) (B 4 pGP (B 4 pGN (B 4 pGM (o pGR pGR))))) (C 6 (k pGT pGT) (B 4 (k pGV (k (a wG wG) (k (a jZ jZ) (j pGW pGW)))) (B 4 pGV (k pG0 pG0))))))))
abbrev wH:=ml 26 27 0 351 0 13
abbrev I8:=a wH wH
abbrev pG2:=a wH I8
abbrev I9:=a vP vP
abbrev Ja:=e (d (c (m rY Rk) hA) pCW) I9
abbrev pG3:=ml 14 27 0 196 13 0
abbrev pG4:=ml 27 28 0 392 0 13
abbrev pG5:=k M3 (x GC HN)
abbrev wI:=ml 7 27 0 91 14 0
abbrev Jb:=a wI wI
abbrev pG6:=a Jb Jb
abbrev pG7:=ml 15 27 0 195 14 0
abbrev pG8:=a pG7 pG7
abbrev pG9:=a pG8 pG8
abbrev pHA:=ml 27 30 0 390 0 14
abbrev pHB:=a pHA pHA
abbrev pHC:=b Gu (c fN fN)
abbrev Jc:=ml 7 9 0 45 0 2
abbrev pHD:=a Jc Jc
abbrev Jd:=a (i ps7 pHD) (a GO GO)
abbrev Je:=f (c pHC pHC) Jd
abbrev pHE:=g c0 (q bF bF)
abbrev Jf:=ml 7 9 0 18 0 5
abbrev pHF:=a Jf (a Jf Jf)
abbrev pHG:=E 1 Je (d (g (a (r pB paB) (c pHE pHE)) (a pHF pHF)) Jd)
abbrev pHH:=E 1 pHG pHG
abbrev Jg:=C 9 (z (h (a pG2 pG2) Ja) (h Ja Ja)) (B 4 (A 4 (b (e (d (b (b (e puM cN) kC) pzX) mQ) (a pG3 pG3)) (a pG4 pG4)) (i (d (f pG5 pG6) pG9) (a pHB pHB))) (k pHH pHH))
abbrev Jh:=A 18 Jg Jg
abbrev pHI:=A 36 Jg Jh
abbrev eC:=e eA eA
abbrev pHJ:=h (a qH Bw) (b (e (n b7 pC9) eA) eC)
abbrev pHK:=b eC eC
abbrev pHL:=ml 3 62 0 124 0 1
abbrev pHM:=ml 7 62 0 186 0 4
abbrev pHN:=b (b (i cJ tW) Q4) (d (d b3 (a pHL pHL)) (a pHM pHM))
abbrev Ji:=d pHN pHN
abbrev pHO:=a Ji Ji
abbrev pHP:=ml 13 55 0 385 0 6
abbrev pHQ:=b (b z7 dZ) pz6
abbrev pHR:=b t8 aS
abbrev pHS:=h (a pHP pHP) (l (b pHQ pHQ) (d (j (j pHR pHR) pD0) (f (ml 2 56 0 10 51 0) (b aQ (b aA (b gL gL))))))
abbrev wJ:=ml 27 55 0 715 0 14
abbrev pHT:=a wJ (a wJ wJ)
abbrev pHU:=a c2 bH
abbrev pHV:=b (e pHU pHU) Ry
abbrev pHW:=b jF uI
abbrev pHX:=w fS (F 4 (h pHW pyN) pG5)
abbrev Jj:=a fS mQ
abbrev wK:=c fS (a Jj Jj)
abbrev wL:=d wK wK
abbrev pHY:=e wL wL
abbrev pHZ:=ml 13 28 0 168 0 7
abbrev pH0:=a pHZ pHZ
abbrev pH1:=ml 13 56 0 336 0 7
abbrev pH2:=a pH1 pH1
abbrev pH3:=b (b (b (e (H 2 (a oM oM) (O 2 (c eR eR) (L 1 cU cU))) Yo) (a Hp Hp)) (a pH0 pH0)) (a pH2 pH2)
abbrev pH4:=ml 7 27 0 81 0 4
abbrev Jk:=a pH4 pH4
abbrev pH5:=ml 3 27 0 57 8 0
abbrev pH6:=j G5 l4
abbrev pH7:=a fP fP
abbrev pH8:=a eB eB
abbrev pH9:=b (b (D 2 (a Jk Jk) (x Jk (o (a pH5 pH5) (t pH6 pH6)))) (c pH7 pH7)) (c pH8 pH8)
abbrev pIA:=C 15 (A 6 (a (h (l pHJ pHJ) (b (e (d (n (b qR qR) (h SI (h d4 A5))) (b eA eA)) (e eC eC)) (d pHK pHK))) pHO) (A 6 pHO (a (l pHS pHS) Ji))) (A 8 (B 7 (a wJ (a pHT pHT)) (b (e (d (D 7 pHV pHX) wK) wL) pHY)) (C 4 (x pH3 pH3) (D 2 pH9 pH9)))
abbrev Jl:=d h2 Cu
abbrev pIB:=ml 6 13 0 36 7 0
abbrev Jm:=a pIB pIB
abbrev Jn:=a Jm Jm
abbrev pIC:=ml 3 26 0 54 8 0
abbrev pID:=c kG kG
abbrev pIE:=c q0 q1
abbrev pIF:=f EC (d pIE pIE)
abbrev pIG:=g bM (c hP hP)
abbrev pIH:=c (a pIF pIF) (g (c (d rR rR) (e pIG pIG)) (a (f gF rJ) (g GJ (d EN EN))))
abbrev pII:=d (f lF (c q1 q1)) (a Wi Wj)
abbrev h8:=ml 3 7 0 6 5 0
abbrev Jo:=c (i (f h8 (c h8 (a h8 dM))) (a Jc pHD)) (c vB (a vB pxM))
abbrev Jp:=a (a pII pII) (r Jd Jo)
abbrev pIJ:=f vO a7
abbrev pIK:=u pIJ pIJ
abbrev pIL:=H 5 Jp (D 4 (a pAH (e (c f7 (a f7 Ab)) XA)) (r (o pIK pIK) (c nS nS)))
abbrev pIM:=b (O 1 pW hT) oW
abbrev pIN:=b pIM (c lV lV)
abbrev pIO:=ml 8 27 0 104 14 0
abbrev pIP:=a pIO pIO
abbrev pIQ:=d (u pIN pIN) (a pIP pIP)
abbrev pIR:=ml 27 29 0 377 0 14
abbrev pIS:=a pIR pIR
abbrev pIT:=b (E 2 pIQ pIQ) (a pIS pIS)
abbrev Jq:=C 15 (B 10 (q (a (n (a (j Jl Jl) (b Jn Jn)) (c (m gX (m gX (d Yl (a pIC pIC)))) (b pID pID))) (e pIH pIH)) (q Jp Jp)) (D 5 pIL pIL)) (A 8 (B 7 pHY (E 7 wL (C 7 wK (c pHX (a fS pHV))))) (A 4 pIT pIT))
abbrev pIU:=f i9 pHW
abbrev pIV:=e (f (b Go tQ) (f i9 pIU)) kM
abbrev Jr:=ml 13 29 0 174 0 7
abbrev pIW:=a Jr (a Jr Jr)
abbrev Js:=e (g CS psG) (a (ml 9 9 0 45 0 4) (d (g dQ Sd) jQ))
abbrev pIX:=f uT DG
abbrev pIY:=ml 4 9 0 27 0 1
abbrev wM:=e (e (b pIX pIX) (e s7 s7)) (a (ml 15 15 0 120 0 7) (d (b mT (a pIY pIY)) (g cP (i g1 (e sI sI)))))
abbrev pIZ:=ml 8 13 0 48 7 0
abbrev pI0:=b (a pIZ pIZ) eT
abbrev pI1:=e AV tW
abbrev pI2:=ml 8 27 0 112 13 0
abbrev Jt:=a pI2 pI2
abbrev pI3:=ml 16 27 0 224 13 0
abbrev pI4:=a dC dC
abbrev pI5:=s (A 1 (e (b oP oP) iT) (e (f (b pIM gH) (a pI0 pI0)) (a pI1 pI1))) (x (e (d (b (b BU paS) j1) Jt) (a pI3 pI3)) (e (f (k gH pCA) GQ) (d pI4 pI4)))
abbrev wN:=b g0 g0
abbrev pI6:=a wN wN
abbrev pI7:=e (f (h d2 (m Cc Rj)) t9) (f lW (f a5 Gc))
abbrev Ju:=E 12 (A 4 pI5 pI5) (E 6 (A 6 (d pI6 pI6) (A 6 (d wN wN) (A 6 (ml 26 30 0 360 0 14) (s l7 l7)))) (m pI7 pI7))
abbrev pI8:=A 20 (l (b (E 2 (e mD mD) (E 1 pIV pIV)) (d pIW pIW)) (b (l (i (d pwM f9) (e f9 f9)) (H 2 Js (E 1 Js Js))) (e wM wM))) Ju
abbrev pI9:=B 25 Jq pI8
abbrev Jv:=F 630 (B 525 (A 117 (A 200 pEF pEF) p0H) (A 225 (A 225 (A 75 (a mU (a IT IT)) (B 38 (a (B 26 (E 8 (l (d lY lY) (l lY Gl)) (C 4 pES pES)) (E 14 (C 6 pEU pEU) pEZ)) (a pE1 pE1)) (a (B 19 pE2 pE2) (a pE4 pE4)))) pFA) (A 225 (a pFB pFB) pFA))) (D 350 (A 140 pG1 pG1) (B 170 (A 108 (B 36 Jh Jh) (B 54 pHI pHI)) (B 110 (A 30 pIA pIA) (A 55 pI9 pI9))))
abbrev pJA:=e (e (d (u b9 H2) mM) pzD) (a (ml 27 27 0 351 0 14) (e mP pqK))
abbrev Jw:=E 1 pJA pJA
abbrev pJB:=x Jw Jw
abbrev pJC:=A 4 pJB pJB
abbrev pJD:=A 8 pJC pJC
abbrev Jx:=A 16 Jw pJD
abbrev Jy:=D 18 Jx Jx
abbrev Jz:=O 36 (A 18 pJD Jx) Jy
abbrev pJE:=d vM vM
abbrev wO:=a u6 u6
abbrev pJF:=r (a d5 (a d5 (a d5 lO))) (a mF wO)
abbrev pJG:=T 0 dR (p cY aZ)
abbrev pJH:=b cW cW
abbrev pJI:=i jV pJH
abbrev pJJ:=a pJI pJI
abbrev JA:=a (f (a (f pd5 (c pJG pJG)) (a gB oF)) k8) (f (g Ao (b rN rN)) (c pJJ pJJ))
abbrev pJK:=f gY (c g6 g6)
abbrev pJL:=c gY g6
abbrev pJM:=e pJL (a pw6 pw7)
abbrev pJN:=O 1 (c (i PD pwZ) (a y4 y4)) (g pBZ rN)
abbrev pJO:=E 7 JA (L 4 (O 3 (r (g cB (q cB cB)) (c pJK (g (a jK Ac) (c hH puC)))) (L 3 (a pJM pJM) (c (g (m h8 xU) (a Ci q5)) (c nG (a nG (a nG phN)))))) (L 4 (d AE AE) (D 2 pJN pJN)))
abbrev JB:=a wI pG6
abbrev JC:=d JB JB
abbrev pJP:=p dH dQ
abbrev pJQ:=ml 5 8 0 25 3 0
abbrev pJR:=r aE pzV
abbrev pJS:=b (u (ml 2 12 0 8 8 0) Zl) EC
abbrev pJT:=u pJS pJS
abbrev JD:=B 5 (e JC JC) (E 5 JC (C 5 JB (A 4 (j (f aF (f aF pDA)) (e (f pJP (a pJQ pJQ)) (g aE pJR))) (o pJT pJT))))
abbrev JE:=ml 14 27 0 182 14 0
abbrev pJU:=h v2 (s (a JE (a JE JE)) (l (a wI Jb) (h (d mE mE) (e (n sS (H 3 dV (O 3 c6 (n c6 (m EY iH))))) (e Hb Hb)))))
abbrev pJV:=ml 6 6 0 36 0 0
abbrev JF:=ml 6 9 0 45 0 1
abbrev h9:=ml 9 9 0 0 0 9
abbrev pJW:=a h9 (X 0 0 0 (V h9) h9)
abbrev pJX:=i pJK pJW
abbrev pJY:=e (c (g (a (i aG (a pJV pJV)) (a JF (a JF JF))) (a h9 (a h9 (a h9 pJW)))) Jo) (c (a pJX pJX) Jo)
abbrev pJZ:=a HA HA
abbrev pJ0:=a mF pJZ
abbrev pJ1:=j gH (b (A 1 Ii tX) oW)
abbrev pJ2:=d (u pJ1 pJ1) (a Jt Jt)
abbrev pJ3:=ml 27 29 0 406 0 13
abbrev pJ4:=a pJ3 pJ3
abbrev JG:=a fS (a mQ mQ)
abbrev JH:=d JG JG
abbrev pJ5:=b tY a3
abbrev JI:=ml 3 27 0 39 14 0
abbrev pJ6:=a JI JI
abbrev JJ:=C 9 (z (e (m (d h4 (f cD pzA)) (d Wx (b rC rC))) pJY) (E 6 pJY (s (r (a (e (n eU (n eU sA)) RD) u6) (c pJ0 pJ0)) (O 3 (e (c Ij Ij) (g a3 kH)) (m Di (f prJ nS)))))) (v (b (E 2 pJ2 pJ2) (a pJ4 pJ4)) (B 5 (e JH JH) (E 5 JH (C 5 JG (m (k (d a8 a8) (t pJ5 pJ5)) (d (b (i oE hN) pcD) (c pJ6 pJ6)))))))
abbrev pJ7:=A 36 JJ (A 18 JJ JJ)
abbrev pJ8:=E 210 Jz (O 108 (A 60 (C 21 (B 14 (q (D 2 (c (a zL kD) BH) (a (d (f A1 vM) pJE) (e pJF pJF))) (q JA JA)) (D 7 pJO pJO)) (A 11 (v JD JD) (A 6 JD (m pJU pJU)))) (A 30 Jq Jq)) (D 54 pJ7 pJ7))
abbrev pJ9:=b f3 pu0
abbrev pKA:=c zC zC
abbrev pKB:=d pKA pKA
abbrev JK:=ml 13 17 0 102 0 7
abbrev JL:=b Yd P4
abbrev pKC:=ml 4 26 0 60 11 0
abbrev pKD:=u (b (f (b uT uT) (b s6 s6)) (a (ml 7 14 0 49 7 0) (i Rs Lv))) (c (d BA (a pKC pKC)) Bo)
abbrev pKE:=b Ig pGK
abbrev JM:=ml 5 27 0 70 13 0
abbrev pKF:=a JM JM
abbrev pKG:=c JM (a pKF pKF)
abbrev JN:=k (t pKD pKD) (o (c pKE pKE) (a (t Hh Hh) (c pKG pKG)))
abbrev pKH:=A 4 JN JN
abbrev pKI:=ml 14 26 0 140 16 0
abbrev eD:=b (a pKI pKI) fG
abbrev pKJ:=w eD (w eD (w eD (d (w (ml 7 53 0 105 38 0) (C 4 (k (b iS b8) (k b8 (k dM (k aO Bu)))) (D 2 Hm Hm))) (a v5 ID))))
abbrev pKK:=ml 6 26 0 60 16 0
abbrev mV:=b (a pKK pKK) a5
abbrev JO:=h (b d2 d2) (h d2 (m (ml 6 14 0 24 10 0) (d (b nI a0) lX)))
abbrev pKL:=m mV JO
abbrev wP:=n mV (D 3 mV pKL)
abbrev wQ:=ml 2 53 0 42 32 0
abbrev pKM:=a (F 2 wQ (F 2 wQ (F 2 wQ (F 2 wQ (j vX psM))))) (a mV mV)
abbrev pKN:=Z 6 0 0 (U (V (U cA))) (V (U AD))
abbrev pKO:=j (Z 2 0 0 (V pKN) (V (U sG))) (G 1 sG f3)
abbrev pKP:=b (j pKO pKO) (c JI (b (f Hg (b dX aU)) pt0))
abbrev pKQ:=ml 3 26 0 21 19 0
abbrev pKR:=a pKQ pKQ
abbrev pKS:=a FN (a FN e5)
abbrev pKT:=a h8 h8
abbrev pKU:=c pKT pKT
abbrev pKV:=ml 4 26 0 64 10 0
abbrev pKW:=b (A 1 BX (d (T 1 eE B8) (a pKV pKV))) (b (a (ml 6 12 0 48 4 0) (e z0 z0)) (i g3 pAM))
abbrev JP:=b B1 (g (a G1 G1) pyG)
abbrev mW:=c dD dD
abbrev pKX:=b JP (c mW mW)
abbrev pKY:=c pKX pKX
abbrev pKZ:=F 15 (D 6 (o pKM pKM) (D 3 wP wP)) (x (C 9 (D 2 pKP pKP) (z (l (c pKR pKR) (f WW (b (T 0 jY vD) Ga))) (h (s (c pKS pKS) (l S4 (h pEA paN))) (l (b pKU pKU) puY)))) (f (t pKW pKW) (c pKY pKY)))
abbrev pK0:=ml 15 26 0 180 14 0
abbrev pK1:=a l7 (a pK0 pK0)
abbrev pK2:=a Cm Cm
abbrev pK3:=a kL (a pK2 pK2)
abbrev wR:=a tU Fw
abbrev JQ:=ml 6 27 0 102 10 0
abbrev JR:=ml 3 27 0 51 10 0
abbrev JS:=a (l (a JQ (a JQ JQ)) (n (c JR (a JR JR)) (h Yt pZ))) wR
abbrev pK4:=h (a pK1 (e pK3 pK3)) (D 3 (a wR wR) (m wR JS))
abbrev pK5:=ml 9 53 0 225 28 0
abbrev pK6:=a pK5 pK5
abbrev JT:=ml 11 53 0 308 25 0
abbrev JU:=a JT JT
abbrev pK7:=a JU JU
abbrev pK8:=a lZ lZ
abbrev pK9:=a pK8 pK8
abbrev pLA:=a lZ pK9
abbrev pLB:=G 1 a9 CS
abbrev pLC:=q Ft pKN
abbrev wS:=b (T 1 (a pqX SN) (A 1 ppE (b pLB a2))) (b (b pLC pLC) (b Fu pAL))
abbrev pLD:=u wS wS
abbrev pLE:=o pLD pLD
abbrev pLF:=A 4 pLE pLE
abbrev pLG:=m l6 l6
abbrev pLH:=g aD aL
abbrev pLI:=h fJ r2
abbrev pLJ:=n (b CQ vU) psV
abbrev pLK:=m pLJ pLJ
abbrev pLL:=a eD eD
abbrev pLM:=a pLL pLL
abbrev pLN:=D 21 (A 12 (C 10 pLF (F 8 (t wS wS) pLF)) (A 6 pLG pLG)) (f (A 21 eD (A 21 eD (A 21 eD (C 12 (m (z (b (d pLH pLH) k4) (l pLI pLI)) JO) (D 6 pLK pLK))))) (c pLM pLM))
abbrev pLO:=b Jm aM
abbrev pLP:=D 3 pLO (a Zn pLO)
abbrev pLQ:=a eC eC
abbrev JV:=e fO pLQ
abbrev JW:=e (d (b ps4 l1) tO) O4
abbrev pLR:=ml 26 27 0 378 0 12
abbrev pLS:=a Cl Cl
abbrev pLT:=e pLS pLS
abbrev pLU:=i eM dZ
abbrev pLV:=d lX prP
abbrev pLW:=j (b dY (r Rb IL)) (c ptA lX)
abbrev pLX:=u pLW pLW
abbrev pLY:=o pLX pLX
abbrev pLZ:=a wM wM
abbrev iA:=ml 27 27 0 378 0 13
abbrev JX:=a iA iA
abbrev pL0:=a iA JX
abbrev pL1:=a iA (a (e (d pBB tM) pk2) pL0)
abbrev JY:=ml 17 53 0 442 27 0
abbrev pL2:=a JY (a JY JY)
abbrev JZ:=a pL2 pL2
abbrev pL3:=ml 9 53 0 234 27 0
abbrev pL4:=a pL3 pL3
abbrev J0:=ml 11 53 0 297 26 0
abbrev pL5:=a J0 J0
abbrev pL6:=a pL5 pL5
abbrev pL7:=D 3 (a JZ JZ) (m JZ (f (a (d ppA (b Ms Gk)) (a pL4 pL4)) (a J0 (a pL6 pL6))))
abbrev J1:=ml 13 29 0 203 0 6
abbrev pL8:=b (b (e Wu eA) eC) (a J1 (a J1 J1))
abbrev pL9:=c kA kA
abbrev pMA:=d (i (f hL (c hL (a hL mT))) (c pL9 pL9)) pDI
abbrev J2:=e pMA pMA
abbrev pMB:=d (a Im (f cG dA)) dD
abbrev wT:=ml 15 27 0 180 15 0
abbrev pMC:=a wT wT
abbrev wU:=a wT pMC
abbrev J3:=ml 27 30 0 360 0 15
abbrev pMD:=ml 14 27 0 126 18 0
abbrev pME:=k (j jR pgQ) (j mH mH)
abbrev pMF:=ml 4 27 0 72 9 0
abbrev pMG:=f cG fG
abbrev pMH:=C 9 (m (l pL8 pL8) (h (e J2 J2) (s J2 pK1))) (y (b (e (d pMB pMB) wU) (a J3 (a J3 J3))) (B 9 pB8 (e (y pMD (y pMD (l (h (h kK xZ) (o vW (t vW vW))) (d pME (a pMF pMF))))) (a pMG pMG))))
abbrev pMI:=A 36 Ju (A 18 pMH pMH)
abbrev pMJ:=A 56 pMI pMI
abbrev pMK:=f aW ZG
abbrev wV:=ml 17 53 0 425 28 0
abbrev J4:=a wV wV
abbrev pML:=a wV J4
abbrev J5:=F 2 (d u3 (b OT dC)) (a (a (d (F 2 (ml 2 53 0 50 28 0) (k (f b6 (b a8 a8)) (b (F 2 Hg Ut) pMK))) JU) (a J4 J4)) (a wV (a pML pML)))
abbrev pMM:=E 6 J5 (l J5 J5)
abbrev pMN:=D 45 (y pMM pMM) (A 25 Ju pI8)
abbrev J6:=B 665 (B 280 pJ8 pJ8) (B 350 (E 245 Jz (O 126 (A 70 (A 42 (l (b pFD (e pzC yE)) (t (b (k mD (e (t pJ9 pJ9) pKB)) (i (d pIU pKB) (a JK (a JK JK)))) (j pr5 (b (e (H 1 g3 (f (u uP pJP) (e D8 D8))) (e (g gO Gu) o7)) (e JL (d JL JL)))))) (E 26 (D 8 pKH pKH) (D 12 (D 7 pKJ pKJ) (A 6 (l wP wP) (A 4 (d (t u3 u3) psT) JN))))) (O 20 (D 25 pKZ pKZ) (A 8 (C 6 pK4 pK4) (D 5 (m pCM (f (a Gl (a pK6 pK6)) (a JT (a pK7 pK7)))) (c (a uD pK9) (a lZ (a pLA pLA))))))) (L 24 (L 51 pLN pLN) (A 6 (C 9 (m (b (e (l pLP pLP) JV) (e JV JV)) (x (b (E 1 pq8 JW) (a pLR pLR)) (k Tz (E 2 pLT (A 1 JW JW))))) (b (e (D 8 (b (E 1 (a pLU pLU) (a (i tY pB1) pnX)) (a pLV pLV)) (A 4 pLY pLY)) (a pLZ pLZ)) (a pL1 pL1))) (s pL7 pL7))))) (F 126 (B 112 pMJ pMJ) (B 63 pMN pMN)))
abbrev pMO:=i bG dZ
abbrev pMP:=a (i (g (ml 2 11 0 2 10 0) (e pMO pMO)) C3) (a uF uF)
abbrev pMQ:=Z 3 0 0 (V (Z 1 0 0 (U (V fU)) (V fU))) (V (U Xz))
abbrev pMR:=r rT pMQ
abbrev pMS:=d (b (b pMR pMR) prO) (a AN AN)
abbrev wW:=ml 13 26 0 169 13 0
abbrev J7:=a wW wW
abbrev pMT:=E 1 pwK (g pLB (a gZ d3))
abbrev pMU:=o Ye (j pMT pMT)
abbrev pMV:=B 4 (d pMP pMP) (E 4 (a pMS (a J7 J7)) (x pMU pMU))
abbrev pMW:=A 4 pMV pMV
abbrev pMX:=d aN (a B9 B9)
abbrev pMY:=F 1 pp1 (a ps6 (a pMX pMX))
abbrev pMZ:=A 1 pMY pMY
abbrev pM0:=c Gg vL
abbrev pM1:=r aF gR
abbrev pM2:=a pM1 pM1
abbrev pM3:=e (e Gb pJZ) pM2
abbrev pM4:=A 1 pM3 pM3
abbrev pM5:=a Je Je
abbrev pM6:=e pM5 pM5
abbrev pM7:=ml 6 14 0 56 0 2
abbrev pM8:=d (b (b (f gQ zG) l1) (a pM7 pM7)) (b (i bW q4) pJH)
abbrev wX:=a I8 I8
abbrev pM9:=A 1 (o (b ps2 (i dT (e dN oP))) (j pM8 pM8)) (b (e (d pM0 pJE) (a CN CN)) wX)
abbrev pNA:=a Hf pu7
abbrev pNB:=H 3 pNA (s u2 (d (n dD (b (h d4 Ys) hB)) (f lI mW)))
abbrev J8:=ml 13 27 0 208 11 0
abbrev J9:=ml 26 27 0 364 13 0
abbrev Ka:=ml 27 27 0 405 0 12
abbrev pNC:=a Ka (a Ka Ka)
abbrev Kb:=a hW EW
abbrev pND:=B 9 (i pNA (e (d mW mW) (d h1 (d uB h1)))) (b (E 9 u2 (d plM (f lI (d uB uB)))) (e pqQ Kb))
abbrev pNE:=b (f pqO rI) (f bS US)
abbrev pNF:=l pNE (d l5 pNE)
abbrev pNG:=ml 9 12 0 81 3 0
abbrev pNH:=d dA psS
abbrev pNI:=c kV G9
abbrev pNJ:=c pNI pNI
abbrev pNK:=e pNJ pNJ
abbrev pNL:=a pNK pNK
abbrev pNM:=g aH U5
abbrev pNN:=a pNM pNM
abbrev pNO:=b rL rL
abbrev pNP:=b Hz Hz
abbrev pNQ:=a (ml 3 18 0 0 0 3) (ml 3 18 0 0 18 0)
abbrev pNR:=c pNQ pNQ
abbrev pNS:=b pyH (c mG (c pNR pNR))
abbrev pNT:=a uQ uQ
abbrev Kc:=e fO (d pNT pNT)
abbrev pNU:=ml 6 26 0 0 26 0
abbrev pNV:=b Da Da
abbrev pNW:=a v4 (a v4 v4)
abbrev pNX:=e pNW pNW
abbrev Kd:=ml 3 27 0 54 0 1
abbrev iB:=c Kd (a Kd Kd)
abbrev pNY:=b iB iB
abbrev Ke:=ml 7 27 0 108 0 3
abbrev pNZ:=a Ke (a Ke Ke)
abbrev pN0:=b pNZ pNZ
abbrev mX:=C 36 (B 19 (B 8 pMW pMW) (B 12 (h (o pMZ pMZ) (e (x (d pM0 vN) pM4) pM6)) (A 6 pM9 pM9))) (y (B 18 (h (m pNB pNB) (i (a (d (m (ml 13 27 0 156 15 0) (d (n h5 (n h5 pME)) (f h5 pBD))) (a J8 (a J8 J8))) (a J9 (a J9 J9))) (a pNC pNC))) (y pND pND)) (z (b (i (a (d pNF (i (e rI (a pNG pNG)) (f bS (d BM BM)))) (a pNH pNH)) (e (b qW (e pNL pNL)) (a (e (d prI (a (ml 9 15 0 90 0 3) (ml 9 15 0 90 5 0))) (d HX HX)) pG9))) (i (e (i (g (r (f hO fB) (q r0 (X 15 0 0 (V gI) cB))) (q pNN pNN)) (f (a mG (d pNO pNO)) (a pNP pNP))) (d pNS pNS)) (e Kc Kc))) (b (H 6 (e (f (a pNU (a pNU (a (ml 6 26 0 0 0 6) Hw))) (a pNV pNV)) (a pNX pNX)) (e (m pNF (d pB6 GR)) Kc)) (d (f (a (f tD pxY) (d pNY pNY)) (a pN0 pN0)) (a GN GN)))))
abbrev pN1:=A 71 mX mX
abbrev pN2:=a gS gS
abbrev pN3:=c pN2 pN2
abbrev wY:=d pN3 pN3
abbrev pN4:=a wY wY
abbrev pN5:=b (b pN4 pN4) fH
abbrev pN6:=f pKL pN5
abbrev wZ:=ml 13 53 0 273 32 0
abbrev pN7:=a p1 p1
abbrev pN8:=E 13 (l pN6 pN6) (d (A 13 wZ (A 13 wZ (A 13 wZ (A 13 wZ (B 13 uF (b (F 12 vO (C 6 HY HY)) c5)))))) (b (e pN7 pN7) (f a5 t9)))
abbrev pN9:=e wY wY
abbrev pOA:=a pN9 pN9
abbrev Kf:=s l6 l6
abbrev Kg:=B 33 (B 19 pN8 pN8) (B 18 (s (H 6 (s (Y 66 3 0 (D 3 v3 pCZ) (U JP)) (n JP pC0)) (l JS JS)) (d (f JO pN5) (b (e pOA pOA) pBL))) (A 12 Kf (A 6 Kf Kf)))
abbrev pOB:=A 142 mX (A 71 Kg mX)
abbrev pOC:=j GZ GZ
abbrev pOD:=b kF kF
abbrev pOE:=d pOD pOD
abbrev pOF:=F 2 (d (b (b kO kO) jN) Ho) (a (x pvH pOC) pOE)
abbrev pOG:=a fQ fQ
abbrev pOH:=x (H 4 (a (x j6 p9) p3) (E 2 pOF pOF)) (i (f (a (a pOC AC) pOE) (a I9 I9)) (a pOG pOG))
abbrev Kh:=a wW J7
abbrev pOI:=c pM4 (c (f (a gX (a gX (b (e tZ tZ) VT))) (b wO wO)) (a wW (a Kh Kh)))
abbrev Ki:=a vN vN
abbrev pOJ:=e (r (c pqD (c AU AU)) wO) (a WA pM2)
abbrev Kj:=x (e (c (m pF QR) Ki) (c Ki Ki)) (e (A 1 pOJ pOJ) pM6)
abbrev pOK:=j aN (b iS aA)
abbrev w0:=k (b pOK (b (b BQ aA) aQ)) (j pOK (b (b Ek aA) (b pzO aV)))
abbrev pOL:=ml 2 26 0 48 2 0
abbrev pOM:=ml 2 53 0 100 3 0
abbrev pON:=ml 2 107 0 200 7 0
abbrev w1:=b QA pr8
abbrev pOO:=n (b (b (b (c pOL pOL) II) (c pOM pOM)) (c pON pON)) (n (b (b w1 w1) (b w1 pr9)) w0)
abbrev pOP:=j w1 (b pEQ (c cG cG))
abbrev Kk:=ml 27 53 0 742 0 13
abbrev Kl:=ml 27 107 0 1498 0 13
abbrev pOQ:=a (C 9 (l (l w0 w0) pOO) (C 6 pOO (l w0 (k (b (j vZ (j vI (b Ep mR))) (b vZ (b vI Hv))) (u pOP pOP))))) (b (b (i (d (d (b (f b7 pwN) (f d8 (f d8 (a pQ (d sO sO))))) Jj) pnG) pL0) (a Kk (a Kk Kk))) (a Kl (a Kl Kl)))
abbrev bV:=ml 11 27 0 143 14 0
abbrev pOR:=a bV (a bV bV)
abbrev pOS:=a bV (a pOR pOR)
abbrev pOT:=a iA (a JX JX)
abbrev Km:=a iA (a pOT pOT)
abbrev w2:=ml 27 109 0 1526 0 13
abbrev pOU:=a w2 w2
abbrev pOV:=a w2 (a pOU pOU)
abbrev p04:=a (A 18 pOQ pOQ) (b (b (i (f (a bV (a bV (a bV (a bV (a bV (a bV (a bV (i (f cP sI) (e Ei Ei))))))))) (c pOS pOS)) Km) (b Km Km)) (a w2 (a pOV pOV)))
abbrev w3:=D 213 pN1 (A 71 (A 71 Kg Kg) (C 36 (B 19 (B 8 pOH pOH) (B 10 (B 5 (L 2 pOI pOI) Kj) (B 5 Kj Kj))) p04))
abbrev pOW:=B 72 Jz (E 36 Jy Jy)
abbrev pOX:=D 2 (t (a k3 (f EB (c eW eW))) (b IJ v6)) (q (c (x d5 (H 2 f2 (d (i iG b4) Wn))) HC) Pu)
abbrev pOY:=a Jl Jn
abbrev pOZ:=z (D 5 (s pOX pOX) (D 3 (i (u pOY pOY) pLQ) r4)) (a (a (A 6 wH (l (l Iz (d lR Iz)) puP)) wX) (a wX wX))
abbrev Kn:=ml 9 13 0 45 8 0
abbrev pO0:=ml 5 13 0 60 1 0
abbrev pO1:=ml 7 8 0 28 4 0
abbrev Ko:=e (e (F 1 qX (b f3 pJL)) (a Kn (a Kn Kn))) (a (ml 13 13 0 104 0 5) (d (a pO0 pO0) (e (d jI jI) (a pO1 pO1))))
abbrev pO2:=D 3 (A 1 HB HB) (x Ko (A 1 Ko Ko))
abbrev pO3:=b qW B5
abbrev pO4:=a h3 h3
abbrev pO5:=a pO4 pO4
abbrev pO6:=f (b (j eM (a (ml 5 7 1 24 0 0) zX)) dN) (a pMS Kh)
abbrev pO7:=c iB iB
abbrev pO8:=ml 5 27 0 0 0 5
abbrev pO9:=f fL (a pO8 (a pO8 (ml 5 27 0 0 27 0)))
abbrev pPA:=ml 7 7 0 7 0 6
abbrev pPB:=X 7 0 0 pPA (V pJR)
abbrev pPC:=a pL pL
abbrev pPD:=d (k i8 (e pw3 hV)) Ho
abbrev pPE:=E 4 pLT (x pPD pPD)
abbrev pPF:=A 8 (d (u (f Gj (c pO7 pO7)) (A 1 (f v8 (d iB iB)) (j (f HL plA) (b (f (u (ml 3 7 0 3 6 0) (g s8 (c k7 fX))) (g pMQ (c Eo Eo))) (f (f Xy o0) (a Db Db)))))) (c (a pO9 pO9) (b (g (a eY eY) (a pPB (a pPA pPB))) (g (a eY gG) (q pPC pPC))))) (A 4 pPE pPE)
abbrev Kp:=a wU wU
abbrev pPG:=b (F 2 (ml 2 13 0 12 7 0) XW) pMK
abbrev pPH:=d (D 9 mP (D 4 (v (ml 5 27 0 45 18 0) (n Ir po9)) (x pPG pPG))) (c Is Is)
abbrev pPI:=y Kp pPH
abbrev Kq:=d (c h1 h1) Gc
abbrev pPJ:=a wT Kp
abbrev pPK:=a Kq pPJ
abbrev Kr:=L 9 pPK (a pPH pPJ)
abbrev pPL:=a hW (a Kb Kb)
abbrev pPM:=i (D 9 pPI (y Kp (y wU (a (l (l lR lR) (n lQ puR)) pMC)))) (q (a Kq Kq) (c hW (a pPL pPL)))
abbrev p1B:=A 142 mX (C 72 (B 36 (B 17 pOZ pOZ) (B 18 (B 8 (L 5 pO2 pO2) (L 8 (f (b (d mE f9) UE) (c pO3 pO3)) (D 2 (d (F 5 CR (D 5 h3 (v h3 (v h3 (B 5 Aa (b m6 pD)))))) (c pO5 pO5)) (A 1 pO6 pO6)))) (B 9 pPF pPF))) (B 36 (B 18 (H 9 (c pPI pPK) Kr) pPM) (B 18 pPM (B 9 Kr Kr))))
lemma p1E:Aug 53 843 893 22327 0 0 0:=E 11176 (E 5746 (C 2873 (C 1266 psQ psQ) IF) (C 2873 IF IF)) (E 5382 (C 2450 (C 1672 Jv Jv) (C 1225 J6 J6)) (C 2485 (C 1225 Jv J6) (B 1278 (E 497 (C 355 (D 213 pN1 pOB) w3) (C 355 pOW w3)) (E 710 (C 426 pOW (D 213 p1B pOB)) (C 355 w3 w3)))))

end WindowSeeds.Trees

namespace WindowSeeds

theorem span_52_595 : CriticalTensor.Spans 52 595 644 15458 := CriticalAugmented.zero_iff_spans.mp Trees.p1C
theorem span_53_486 : CriticalTensor.Spans 53 486 536 12867 := CriticalAugmented.zero_iff_spans.mp Trees.p1D
theorem span_53_843 : CriticalTensor.Spans 53 843 893 22327 := CriticalAugmented.zero_iff_spans.mp Trees.p1E

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (52,595,644,15458),
  (53,486,536,12867),
  (53,843,893,22327)]

theorem count : cases.length = 3 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_52_595,
      span_53_486,
      span_53_843,by simp⟩
  exact all _ mem

end WindowSeeds

/- # The two tails completing the first-side window through 53

The even widths on row 53 undergo one change of deficit. The new
integral panel at width 2626 is essential for the rank count in
the second progression. -/

namespace WindowRows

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

theorem row52 {b : ℕ} (low : 594≤b) :
    Spans 52 b (b+(52-3)) (rank 52 b (52-3)) := by
  have level : 52*b-2*rank 52 b (52-3)=24 := by
    apply (DeficitCensus.criterion (by decide : 3≤24) (by decide) (by omega : 52≤b)).mpr
    omega
  rcases Nat.mod_two_eq_zero_or_one b with even|odd
  · apply extend (u:=594) (by decide) (by decide) low (by omega) (by decide) (by decide) level
    apply gap_multiple (by decide) (by decide)
    exact ⟨24,by decide⟩
  exact extend (u:=595) (by decide) (by decide) (by omega) (by omega) (by decide)
    (by decide) level WindowSeeds.span_52_595

theorem row53_even {b : ℕ} (low : 486≤b) (even : b%2=0) :
    Spans 53 b (b+(53-3)) (rank 53 b (53-3)) := by
  by_cases small : b≤2624
  · have level : 53*b-2*rank 53 b (53-3)=24 := by
      apply (DeficitCensus.criterion (by decide : 3≤24) (by decide) (by omega : 53≤b)).mpr
      omega
    exact extend (u:=486) (by decide) (by decide) low (by omega) (by decide)
      (by decide) level WindowSeeds.span_53_486
  have level : 53*b-2*rank 53 b (53-3)=26 := by
    apply (DeficitCensus.criterion (by decide : 3≤26) (by decide) (by omega : 53≤b)).mpr
    omega
  apply extend (u:=2626) (by decide) (by decide) (by omega) (by omega) (by decide)
    (by decide) level
  apply gap_multiple (by decide) (by decide)
  exact ⟨26,by decide⟩

theorem row53_odd {b : ℕ} (low : 843≤b) (odd : b%2=1) :
    Spans 53 b (b+(53-3)) (rank 53 b (53-3)) := by
  have level : 53*b-2*rank 53 b (53-3)=25 := by
    apply (DeficitCensus.criterion (by decide : 3≤25) (by decide) (by omega : 53≤b)).mpr
    omega
  exact extend (u:=843) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level WindowSeeds.span_53_843

theorem tails (a b : ℕ)
    (side : (a=52 ∧ 594≤b) ∨ (a=53 ∧ ((486≤b ∧ b%2=0) ∨ 843≤b))) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases side with ⟨rfl,low⟩|⟨rfl,⟨low,even⟩|high⟩
  · exact row52 low
  · exact row53_even low even
  rcases Nat.mod_two_eq_zero_or_one b with even|odd
  · exact row53_even (by omega) even
  exact row53_odd high odd

end WindowRows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R3.H1 := by
  exact WindowRows.tails
