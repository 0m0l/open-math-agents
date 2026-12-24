import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1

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

/- # Repeated first-axis panels for every even shift

Put L=2d+2t−2. A panel has dimensions L, L+2 and y+2−2t. Two
diagonal fibers are fixed by the mask. The ordinary count is
(d−t)L+1, equal to t times the third dimension plus d/2.
After the first two columns, which carry the diagonal fibers,
the remaining columns split into strips of width two or three.
A single width-three strip and a single additional point on a
width-two strip can correct both parities. The elementary strips
are supplied by augmented induction and the integral-slope seed. -/

namespace CriticalTensor.GapTransfers.EvenPanels

open CriticalAugmented

private theorem cube : Aug 2 2 2 2 0 0 0 := by
  have u : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=1) (r₂:=1) u u

/-- A rank-two block may be extended in either transverse direction. -/
theorem pair (p q : ℕ) : Aug 2 (2+p+q) 2 2 p 0 q := by
  have left (p : ℕ) : Aug 2 (2+p) 2 2 p 0 0 := by
    induction p with
    | zero => exact cube
    | succ p ih =>
      have u : Aug 2 1 2 0 1 2 0 := swap_first_second (matrix_leaf (by decide))
      rw [show 2+(p+1)=2+p+1 by omega]
      exact split_second (β:=0) (r₁:=2) (r₂:=0) ih u
  induction q with
  | zero => exact left p
  | succ q ih =>
    have u : Aug 2 1 2 0 0 2 1 := swap_first_second (matrix_leaf (by decide))
    rw [show 2+p+(q+1)=2+p+q+1 by omega]
    exact split_second (β:=0) (r₁:=2) (r₂:=0) ih u

/-- A strip joining two independently marked diagonal blocks. -/
private theorem cross {m : ℕ} (hm : 1 ≤ m) : Aug 2 m 2 0 (m-1) 2 1 := by
  induction m,hm using Nat.le_induction with
  | base => exact swap_first_second (matrix_leaf (by decide))
  | succ m hm ih =>
    have u : Aug 2 1 2 0 1 2 0 := swap_first_second (matrix_leaf (by decide))
    rw [show m+1-1=m-1+1 by omega]
    exact split_second (β:=2) (r₁:=0) (r₂:=0) ih u

private theorem first_odd : Aug 4 4 2 3 0 0 4 := by
  have u : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
  have v : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
  have h := swap_last_two (swap_first_second u)
  have two := split_third (γ:=2) (r₁:=0) (r₂:=0) (swap_first_second h) h
  have one := split_second (β:=1) (r₁:=1) (r₂:=0)
    (swap_first_second v) (swap_first_second u)
  have left := split_third (γ:=0) (r₁:=0) (r₂:=2) two cube
  have right := split_third (γ:=0) (r₁:=1) (r₂:=0)
    (swap_first_second (swap_last_two (swap_first_second one))) (swap_last_two two)
  have result := split_second (β:=0) (r₁:=2) (r₂:=1) left (swap_first_second right)
  exact swap_last_two (swap_first_second result)

/-- Each additional diagonal cube increases the ordinary count by two.
There is one last-axis fiber in each of the two off-diagonal pieces. -/
private theorem odd_step {m : ℕ} (hm : 4 ≤ m)
    (old : Aug m m 2 (m-1) 0 0 m) : Aug (m+2) (m+2) 2 (m+1) 0 0 (m+2) := by
  have edge := cross (by omega : 1 ≤ m)
  have first := split_second (β:=0) (r₁:=m-1) (r₂:=0)
    (γ₁:=m) (γ₂:=1) (α₁:=0) (α₂:=2) old
    (by rw [Nat.zero_add]; exact swap_first_second edge)
  have next := split_second (β:=0) (r₁:=0) (r₂:=2) edge cube
  have both := split_first (α:=0) (r₁:=m-1) (r₂:=2) first
    (by simpa using next : Aug 2 (m+2) 2 2 (0+(m-1)) 0 1)
  simpa [show m-1+2=m+1 by omega] using both

private theorem odd_square {t : ℕ} (ht : 1 ≤ t) :
    Aug (2*t+2) (2*t+2) 2 (2*t+1) 0 0 (2*t+2) := by
  induction t,ht using Nat.le_induction with
  | base => exact first_odd
  | succ t ht ih =>
    rw [Nat.mul_succ]
    exact odd_step (m:=2*t+2) (by omega) ih

theorem odd_rectangle {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    Aug (2*t+2) (2*d+2*t) 2 (2*t+1) (2*d-2) 0 (d+2*t+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [show 2*1+2*t=2*t+2 by omega,show 1+2*t+1=2*t+2 by omega]
    exact odd_square ht
  | succ d hd ih =>
    have tile := swap_first_second (cross (by omega : 1 ≤ 2*t+2))
    have result := split_second (β:=0) (r₁:=2*t+1) (r₂:=0) ih
      (by simpa using tile : Aug (2*t+2) 2 2 0 2 (0+(2*t+1)) 1)
    rw [Nat.mul_succ,show 2*d+2+2*t=2*d+2*t+2 by omega,
      show 2*d+2-2=2*d-2+2 by omega,show d+1+2*t+1=d+2*t+1+1 by omega]
    exact result


theorem empty_pair {n : ℕ} (hn : 2 ≤ n) :
    Aug 2 (2*n) 2 0 (2*n-1) 0 (2*n+1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have u : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
    have res := split_third (γ:=0) (r₁:=0) (r₂:=0)
      (swap_last_two (swap_first_second u)) two_two_three
    exact swap_last_two res
  | succ n hn ih =>
    have u : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
    have tile := swap_first_second (split_first (α:=0) (r₁:=0) (r₂:=0) u (swap_last_two u))
    rw [Nat.mul_succ,show 2*n+2-1=2*n-1+2 by omega,show 2*n+2+1=2*n+1+2 by omega]
    exact split_second (β:=0) (r₁:=0) (r₂:=0) ih tile


/-- A three-column panel starts with the integral-slope rectangle of
transverse widths 2m and 2m+1. -/
private theorem third_seed {m : ℕ} (hm : 1 ≤ m) :
    Aug (2*m) (2*m+2) 3 (3*m) 0 0 m := by
  obtain ⟨α,h,ready⟩ := Bands.base_three hm
  have zero : α=0 := by
    rw [show 2*m+(2*m+1)+3-2=4*m+2 by omega] at h
    nlinarith only [h]
  subst α
  have part := swap_last_two (swap_first_second ready)
  have row : Aug (2*m) 1 3 0 0 (3*m) m := by
    apply swap_first_second
    apply matrix_leaf
    rw [show 2*m-0-m=m by omega, Nat.mul_comm]
  simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using split_second (β:=0) (r₁:=3*m) (r₂:=0) part
    (by simpa using row : Aug (2*m) 1 3 0 0 (0+3*m) m)

theorem third_rectangle {d t : ℕ} (hd : 2 ≤ d) :
    Aug (2*t+2) (2*d+2*t) 3 (3*t+3) (3*d-6) 0 (t+1) := by
  induction d,hd using Nat.le_induction with
  | base =>
    have point := third_seed (m:=t+1) (by omega)
    rwa [Nat.mul_succ 2 t, Nat.mul_succ 3 t,show 2*t+2+2=2*2+2*t by omega] at point
  | succ d hd ih =>
    have tile : Aug (2*t+2) 2 3 0 3 (3*t+3) 0 := by
      have step := Bands.repeat_first (n:=t+1) (a:=2) (b:=2) (c:=3) (r:=0)
        (α:=3) (β:=3) (γ:=0) (by omega) (by simpa using two_two_three)
      simpa only [Nat.mul_succ,zero_mul,zero_add] using step
    have more := split_second (β:=0) (r₁:=3*t+3) (r₂:=0) ih
      (by rw [Nat.zero_add];exact tile : Aug (2*t+2) 2 3 0 3 (0+(3*t+3)) 0)
    rw [Nat.mul_succ 2 d,Nat.mul_succ 3 d,show 2*d+2+2*t=2*d+2*t+2 by omega,
      show 3*d+3-6=3*d-6+3 by omega]
    exact more

end CriticalTensor.GapTransfers.EvenPanels

namespace CriticalTensor.GapTransfers.EvenPanels

open CriticalAugmented

/-- A regular strip of width w in a panel of first width 2d+2t−2.
Both displayed counts add when adjoining strips. -/
def Strip (d t w r : ℕ) : Prop :=
  ∃ p g, p+2*r=(d+2*t)*w ∧ g+r=d*(2*d+2*t-2) ∧
    Aug (2*d+2*t-2) (2*d+2*t) w r p 0 g

private theorem lines {b w n α γ : ℕ} (hn : 0<n)
    (u : Aug 1 b w 0 α 0 γ) : Aug n b w 0 α 0 (n*γ) := by
  have lifted := Bands.repeat_first (a:=1) (b:=b) (c:=w) (r:=0) (α:=α)
    (β:=0) (γ:=γ) hn (by simpa using u)
  simpa [Nat.mul_comm γ n] using lifted

/-- The ordinary count 2t uses t cubes with the same transverse padding. -/
theorem plain {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t) := by
  have one : Aug 2 (2*d+2*t) 2 2 (2*d+2*(t-1)) 0 0 := by
    have base := pair (2*d+2*(t-1)) 0
    rwa [show 2+(2*d+2*(t-1))+0=2*d+2*t by omega] at base
  have head := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=2) (α:=2*d)
    (β:=0) (γ:=0) (n:=t) ht one
  rw [Nat.zero_mul] at head
  have single : Aug 1 (2*d+2*t) 2 0 (2*d+2*t) 0 (d+t) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-2) (by omega) single
  have full := split_first (α:=2*d) (r₁:=2*t) (r₂:=0) head tail
  refine ⟨2*d,0+(2*d-2)*(d+t),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t)) (show 2*d-2+2=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+(2*d-2)=2*d+2*t-2 by omega] at full

/-- The next even ordinary count uses t+1 cubes. -/
theorem paired {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t+2) := by
  have one : Aug 2 (2*d+2*t) 2 2 (2*d-4+2*(t+1-1)) 0 2 := by
    have base := pair (2*d-4+2*(t+1-1)) 2
    rwa [show 2+(2*d-4+2*(t+1-1))+2=2*d+2*t by omega] at base
  have head := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=2) (α:=2*d-4)
    (β:=0) (γ:=2) (n:=t+1) (by omega) one
  rw [Nat.zero_mul,Nat.mul_succ 2 t] at head
  have single : Aug 1 (2*d+2*t) 2 0 (2*d-4+(2*t+2)) 0 (d+t+1) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-4) (by omega) single
  have full := split_first (α:=2*d-4) (r₁:=2*t+2) (r₂:=0) head tail
  refine ⟨2*d-4,2*t+2+(2*d-4)*(d+t+1),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t+1)) (show 2*d-4+4=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+(2*d-4)=2*d+2*t-2 by omega] at full

/-- An extra point on a width-two strip corrects the parity. -/
theorem odd {d t : ℕ} (hd : 6 ≤ d) (ht : 1 ≤ t) : Strip d t 2 (2*t+1) := by
  have one : Aug 2 (2*d+2*t) 2 0 (2*d-2+(2*t+1)) 0 (2*d+2*t+1) := by
    have base := empty_pair (n:=d+t) (by omega)
    rwa [Nat.mul_add,show 2*d+2*t-1=2*d-2+(2*t+1) by omega] at base
  have tail := Bands.repeat_first (a:=2) (b:=2*d+2*t) (c:=2) (r:=0)
    (α:=2*d-2+(2*t+1)) (β:=0) (γ:=2*d+2*t+1) (n:=d-2) (by omega) (by simpa using one)
  rw [Nat.zero_mul] at tail
  have full := split_first (α:=2*d-2) (r₁:=2*t+1) (r₂:=0)
    (odd_rectangle (by omega : 1≤d) ht) tail
  refine ⟨2*d-2,d+2*t+1+(2*d+2*t+1)*(d-2),by omega,?_,?_⟩
  · have p := congrArg ((2*d+2*t+1)*·) (show d-2+2=d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+2*(d-2)=2*d+2*t-2 by omega] at full

/-- A single width-three strip suffices when the whole width is odd. -/
theorem triple {d t : ℕ} (hd : 6 ≤ d) : Strip d t 3 (3*t+3) := by
  have single : Aug 1 (2*d+2*t) 3 0 (3*d-6+(3*t+3)) 0 (d+t+1) := matrix_leaf (by omega)
  have tail := lines (n:=2*d-4) (by omega) single
  have full := split_first (α:=3*d-6) (r₁:=3*t+3) (r₂:=0)
    (third_rectangle (by omega : 2≤d)) tail
  refine ⟨3*d-6,t+1+(2*d-4)*(d+t+1),by omega,?_,?_⟩
  · have p := congrArg (·*(d+t+1)) (show 2*d-4+4=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*t-2+2=2*d+2*t by omega)
    nlinarith only [p,q]
  · rwa [show 2*t+2+(2*d-4)=2*d+2*t-2 by omega] at full

end CriticalTensor.GapTransfers.EvenPanels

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

namespace CriticalTensor.GapTransfers.UpperMiddle29

open CriticalAugmented

/-- The first row leaves two cells, both in the mask. After that row
the ordinary matrix has p−1 uncovered rows of length X. -/
theorem single {p X N : ℕ} (hp : 1 ≤ p) (hx : 2 ≤ X) (fit : p ≤ N) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      N 1 X 0 0 (p*X-2) (N-p) := by
  have head : Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      1 1 X 0 0 (X-2) 0 := by
    apply Masked.matrix_leaf
    rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show X-(X-2)=2 by omega,
      Nat.le_zero,Fintype.card_subtype,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro q h
    have low : q.2.val < 2 := q.2.isLt
    simp [Masked.firstMask] at h
    omega
  have rest : Aug (N-1) 1 X 0 0 ((p-1)*X) (N-p) := by
    apply swap_first_second
    apply matrix_leaf
    rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show N-1-(N-p)=p-1 by omega]
  have step := Masked.split_first (α:=0) (r₁:=0) (r₂:=0) head (Masked.ordinary rest)
  have cost : X-2+(p-1)*X=p*X-2 := by
    have total := congrArg (·*X) (Nat.sub_add_cancel hp)
    rw [Nat.add_mul,one_mul] at total
    omega
  simpa only [show 1+(N-1)=N by omega,cost,Nat.zero_add] using step

/-- Use the same 2p-row core as in the lower family. The number of
ordinary rows below it is independent of the final width. -/
theorem pair {p X N : ℕ} (hp : 1 ≤ p) (hx : 6 ≤ X) (size : 2*p+1 ≤ N) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      N 2 X 0 X (p*X-2) (N-2*p) := by
  have step := Masked.split_first (α:=X) (r₁:=0) (r₂:=0) (CriticalTensor.GapTransfers.Middle29.active hp hx u)
    (Masked.ordinary (CriticalTensor.GapTransfers.Middle29.remaining (X:=X) (by omega : 1 ≤ N-2*p)))
  simpa only [show 2*p+(N-2*p)=N by omega,Nat.add_zero,Nat.zero_add] using step

private theorem repeat_strip {N B X r a g width first last : ℕ}
    (core : Masked.Aug Masked.firstMask N B X r a 0 g)
    (strip : ∀ u, Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      N width X 0 first r last) (n : ℕ) :
    Masked.Aug Masked.firstMask N (B+width*n) X r (a+n*first) 0 (g+n*last) := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    have step := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=r) (r₂:=0)
      (b₂:=width) (α₂:=first) (γ₂:=last) ih (by rw [Nat.zero_add]; exact strip _)
    rw [Nat.mul_succ width n,Nat.succ_mul n first,Nat.succ_mul n last]
    simpa only [Nat.add_assoc,Nat.add_zero] using step

/-- Append j pairs and then k singleton middle positions without adding
ordinary samples. The first dimension can be any N at least 2p+1. -/
theorem extend {X B p a g N : ℕ} (hp : 2 ≤ p) (hx : 6 ≤ X) (size : 2*p+1 ≤ N)
    (core : Masked.Aug Masked.firstMask N B X (p*X-2) a 0 g) (j k : ℕ) :
    Masked.Aug Masked.firstMask N (B+2*j+k) X (p*X-2) (a+j*X)
      0 (g+j*(N-2*p)+k*(N-p)) := by
  have wide := repeat_strip core (pair (by omega : 1 ≤ p) hx size) j
  have full := repeat_strip wide (single (by omega : 1 ≤ p) (by omega : 2 ≤ X)
    (by omega : p ≤ N)) k
  simpa only [Nat.one_mul,Nat.mul_zero,Nat.add_zero] using full

end CriticalTensor.GapTransfers.UpperMiddle29

/- # Repeated two-column pieces with an arbitrary first dimension

In the new split the first dimension can be more than twice the
last. The two-column pencil still works. It suffices to match
its fiber cost to the total G fixed by the first h columns.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem upper_head29 {N B h R g t r G p X : ℕ}
    (n j k : ℕ) (hp : 2≤p) (hx : 6≤X) (size : 2*p+1≤N)
    (hh : 2≤h) (ht : 4≤t) (hr : 4≤r) (room : t+r≤B) (small : r≤N)
    (even : t%2=0 ∨ r%2=0) (fit : (N-r)%2=0 ∨ B%2=t%2)
    (width : h+2*n=X) (samples : R+n*r=p*X-2) (cap : R+n*r≤G)
    (price : 2*(G-r)+B*r+4=(B+t)*N)
    (head : Masked.Aug Masked.firstMask N B h R g 0 (G-R)) :
    Masked.Aug Masked.firstMask N (B+2*j+k) X (p*X-2)
      (g+n*(B-t-r)+j*X) 0 (G-(p*X-2)+j*(N-2*p)+k*(N-p)) := by
  have grown := CyclicReassembly.attach (G:=G) (r:=r) (v:=B-t-r) hh head
    (fun c hc => by
      obtain ⟨a,cost,strip⟩ := cyclic_panel_swap ht hr room small even fit hc
      rwa [show a=G-r by omega] at strip) n cap
  rw [width,samples] at grown
  exact UpperMiddle29.extend hp hx size grown j k

end CriticalTensor.GapTransfers

/- # Splitting a unit-surplus start above the deficit

For d < x < 2d, put p = 2d−x and m = x−d. The unit equation imposes
two divisibility tests. Their small residues exclude the initial rates.
Two complementary widths then have sample counts that sum to dL+1.
-/

namespace CriticalTensor.GapTransfers

namespace UpperBounds29

private theorem gap {x u v r : ℕ} (pos : 0 < r) (small : r < x)
    (eq : x*u=x*v+r) : False := by
  have strict : v<u := by
    by_contra! low
    have := Nat.mul_le_mul_left x low
    omega
  have bound := Nat.mul_le_mul_left x strict
  rw [Nat.mul_succ] at bound
  omega

/-- Doubling the area equation gives the residue 2p²−5p+4 modulo x. -/
theorem short_rate {d x y p : ℕ} (hd : 30 ≤ d) (sum : x+p=2*d)
    (area : x*y+5*d=4*d*d+2) : 7 ≤ p := by
  have residue : x*(2*y+5)+5*p=x*(2*x+4*p)+2*p*p+4 := by
    nlinarith only [area,sum,congrArg (fun n : ℕ => n*n) sum]
  by_contra! low
  have size : 0 < 2*p*p+4-5*p ∧ 2*p*p+4-5*p ≤ 46 := by
    interval_cases p <;> decide
  exact gap (u:=2*y+5) (v:=2*x+4*p) (x:=x) size.1 (by omega) (by omega)

/-- The residue 4m²+5m+2 is odd at m=3. An even x therefore forces m≥4. -/
theorem long_rate {d x y m : ℕ} (hd : 30 ≤ d) (sum : d+m=x)
    (area : x*y+5*d=4*d*d+2) : 3 ≤ m ∧ (x%2=0 → 4 ≤ m) := by
  have residue : x*(y+8*m+5)=x*(4*x)+(4*m*m+5*m+2) := by
    nlinarith only [area,congrArg (fun n : ℕ => n*n) sum,congrArg (·*m) sum,sum]
  have enough : 3 ≤ m := by
    by_contra! low
    have small : 4*m*m+5*m+2 ≤ 28 := by interval_cases m <;> decide
    exact gap (by omega) (by omega) residue
  refine ⟨enough,?_⟩
  intro even
  by_contra! low
  have v : 2 ∣ x := Nat.dvd_of_mod_eq_zero even
  have a := dvd_mul_of_dvd_left v (y+8*m+5)
  have b := dvd_mul_of_dvd_left v (4*x)
  have c : 4*m*m+5*m+2=53 := by rw [show m=3 by omega]
  omega

end UpperBounds29

/- Geometric widths, rates and exact sample counts for two complementary
sets of strips. All subtractions in the identities have sufficient room. -/
set_option maxHeartbeats 1200000 in
theorem upper_bounds29 {d x y : ℕ} (hd : 30≤d) (lo : d<x) (hi : x<2*d)
    (area : x*y+5*d=4*d*d+2) :
    let A := 2*d+x
    let B := 2*d+y
    let L := A-2
    let C := B+(A-3)
    let D := y-x+1
    let p := 2*d-x
    let m := x-d
    let N := 2*D+3
    let W := A-D-4
    let s := p*L+2
    let t := m*L-1
    7 ≤ p ∧ 3 ≤ m ∧ (x%2=0 → 4 ≤ m) ∧ 2 ≤ D ∧ D+2*L=C ∧ N+W=B ∧
      p+6 ≤ N ∧ m+4 ≤ W ∧ x*N+p=2*s ∧ x*W+m=2*t ∧
      s ≤ d*L ∧ t ≤ d*L ∧ s+t=d*L+1 ∧
      (d+x)*N=(p*D-2)+3*s+2 ∧ (d+x)*W=(m*D-1)+3*t := by
  intro A B L C D p m N W s t
  have short : x+p=2*d := by dsimp only [p]; omega
  have long : d+m=x := by dsimp only [m]; omega
  have hp := UpperBounds29.short_rate hd short area
  obtain ⟨hm,even⟩ := UpperBounds29.long_rate hd long area
  have length : L+2=2*d+x := by dsimp only [L,A]; omega
  have height : x<y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    have square := congrArg (fun n : ℕ => n*n) short
    have wx := Nat.mul_le_mul_right x hp
    nlinarith only [square,wx,area,lo,Nat.zero_le (p*p)]
  have delta : D+x=y+1 := by dsimp only [D]; omega
  have first : x*N+p=2*s := by
    dsimp only [N,s]
    nlinarith only [area,short,congrArg (x*·) delta,congrArg (p*·) length,
      congrArg (d*·) short,congrArg (x*·) short]
  have spare : x*A+m+2=x*(D+4)+2*(m*L) := by
    dsimp only [A]
    nlinarith only [area,long,congrArg (x*·) delta,congrArg (m*·) length,
      congrArg (d*·) long,congrArg (x*·) long]
  have half : 2*x ≤ L+1 := by omega
  have room : m+2 ≤ 2*(m*L) := by
    have := Nat.mul_le_mul_left m (show 1≤L by omega)
    omega
  have wide : D+4 ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x by omega)
    omega
  have back : W+D+4=A := by dsimp only [W]; omega
  have second : x*W+m=2*t := by
    have v := congrArg (x*·) back
    rw [Nat.mul_add,Nat.mul_add] at v
    rw [Nat.mul_add x D] at spare
    dsimp only [t]
    omega
  have a : p+6 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x by omega)
    dsimp only [s] at first
    nlinarith only [first,Nat.mul_le_mul_left p half,Nat.mul_le_mul_right x hp,
      show p ≤ x by omega,lo,hd]
  have b : m+4 ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x by omega)
    have v : t+1=m*L := by dsimp only [t];omega
    nlinarith only [second,v,Nat.mul_le_mul_left m half,Nat.mul_le_mul_right x hm,
      show m ≤ x by omega,lo,hd]
  have sum : s+t=d*L+1 := by
    have v := congrArg (·*L) (show p+m=d by omega)
    rw [Nat.add_mul] at v
    dsimp only [s,t]
    omega
  have ends : 1 ≤ s ∧ 1 ≤ t := by dsimp only [s,t]; omega
  have core : (d+x)*N=(p*D-2)+3*s+2 := by
    have cut := Nat.sub_add_cancel (by
      have := Nat.mul_le_mul hp (show 2 ≤ D by omega)
      omega : 2 ≤ p*D)
    have u := congrArg (·*N) short
    have v := congrArg (p*·) (show N=2*D+3 from rfl)
    nlinarith only [first,u,v,cut]
  have strip : (d+x)*W=(m*D-1)+3*t := by
    have cut := Nat.sub_add_cancel (by
      have := Nat.mul_le_mul hm (show 2 ≤ D by omega)
      omega : 1 ≤ m*D)
    have u := congrArg (·*W) long
    have v := congrArg (m*·) (show W+D+2=L by dsimp only [L];omega)
    have h : t+1=m*L := by dsimp only [t];omega
    nlinarith only [second,u,v,cut,h]
  exact ⟨hp,hm,even,by omega,by dsimp only [C,B,A,L];omega,
    by dsimp only [N,B,A] at *;omega,a,b,first,second,by omega,by omega,sum,core,strip⟩

end CriticalTensor.GapTransfers

/- # Strip assembly for odd shifts above the deficit

At even width begin with an ordinary pair. At odd width the triple
uses three units of the excess, which is odd in this case. Subsequent
pairs carry either x or x+1 samples. The marked version places the
two prescribed cells in an additional initial pair.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace UpperStrips

theorem append_plain {d x w r n s : ℕ} (left : OddPanels.Strip d x w r)
    (right : OddPanels.Strip d x n s) (cap : r+s ≤ d*(2*d+x-2)) : OddPanels.Strip d x (w+n) (r+s) := by
  obtain ⟨α,γ,a,b,h⟩ := left
  obtain ⟨p,g,u,v,part⟩ := right
  let k := d*(2*d+x-2)-(r+s)
  refine ⟨α+p,k,?_,by dsimp [k];omega,?_⟩
  · rw [mul_add (d+x) w n]
    omega
  · rw [show γ=k+s by dsimp [k];omega] at h
    rw [show g=k+r by dsimp [k];omega] at part
    exact split_third (γ:=k) (r₁:=r) (r₂:=s) (β₁:=0) (β₂:=0) h part

theorem append_marked {d x w r n s : ℕ} (left : Cyclic.Strip d x w r)
    (right : OddPanels.Strip d x n s) (cap : r+s ≤ d*(2*d+x-2)) : Cyclic.Strip d x (w+n) (r+s) := by
  obtain ⟨α,γ,a,b,h⟩ := left
  obtain ⟨p,g,u,v,part⟩ := right
  let k := d*(2*d+x-2)-(r+s)
  refine ⟨α+p,k,?_,by dsimp [k];omega,?_⟩
  · rw [mul_add (d+x) w n]
    omega
  · rw [show γ=k+s by dsimp [k];omega] at h
    rw [show g=k+r by dsimp [k];omega] at part
    exact Masked.split_third (s:=Cyclic.mark) (γ:=k) (r₁:=r) (r₂:=s)
      (β₁:=0) (β₂:=0) h (Masked.ordinary part)

theorem chain {d x w r n s : ℕ} (left : OddPanels.Strip d x w r)
    (right : OddPanels.Strip d x n s) (k : ℕ) (cap : r+s*k ≤ d*(2*d+x-2)) :
    OddPanels.Strip d x (w+n*k) (r+s*k) := by
  induction k with
  | zero => simpa using left
  | succ k ih =>
    rw [Nat.mul_succ s k] at cap
    rw [Nat.mul_succ n k,Nat.mul_succ s k,← Nat.add_assoc,← Nat.add_assoc]
    exact append_plain (ih (by omega)) right (by omega)

private theorem finish {d x N s w r j : ℕ} (hx : 3≤x) (odd : x%2=1) (hd : 3≤d)
    (base : OddPanels.Strip d x w r) (shape : N=w+2*j)
    (lo : r+x*j ≤ s) (hi : s ≤ r+x*j+j) (cap : s ≤ d*(2*d+x-2)) :
    OddPanels.Strip d x N s := by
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

end UpperStrips

theorem upper_plain_odd {d x N s t : ℕ} (hd : 6 ≤ d) (hx : 3 ≤ x) (odd : x%2=1)
    (ht : 2 ≤ t) (hn : t+4 ≤ N) (width : x*N+t=2*s)
    (cap : s ≤ d*(2*d+x-2)) : OddPanels.Strip d x N s := by
  have large : 3 ≤ d := by omega
  rcases Nat.mod_two_eq_zero_or_one N with even|uneven
  · let j := (N-2)/2
    have shape : N=2+2*j := by dsimp only [j];omega
    have count : 2*s=2*x+2*(x*j)+t := by rw [←width,shape];ring
    exact UpperStrips.finish hx odd large (OddPanels.plain large hx odd) shape
      (by omega) (by omega) cap
  · let j := (N-3)/2
    have shape : N=3+2*j := by dsimp only [j];omega
    have count : 2*s=3*x+2*(x*j)+t := by rw [←width,shape];ring
    exact UpperStrips.finish hx odd large (Cyclic.triple hx odd large) shape
      (by omega) (by omega) cap

theorem upper_marked_odd {d x N s t : ℕ} (hd : 6 ≤ d) (hx : 3 ≤ x) (odd : x%2=1)
    (ht : 6 ≤ t) (hn : t+6 ≤ N) (width : x*N+t=2*s)
    (cap : s ≤ d*(2*d+x-2)) : Cyclic.Strip d x N s := by
  have small := Nat.mul_le_mul_left x (show 2 ≤ N by omega)
  have cost : x*(N-2)+t=2*(s-x) := by rw [Nat.mul_sub x N 2];omega
  have tail := upper_plain_odd hd hx odd (by omega : 2≤t) (by omega) cost (by omega)
  have joined := UpperStrips.append_marked (Cyclic.start hx odd (by omega)) tail (by omega)
  rwa [show 2+(N-2)=N by omega,show x+(s-x)=s by omega] at joined

end CriticalTensor.GapTransfers

/- # Upper strips for even shifts

Write x = 2m. Transposing the integral pencil puts its longer side first.
Each pair of new middle positions then costs three first-axis fibers and
one third-axis fiber. This gives an ordinary triple with exactly 3m points,
so odd widths require no extra surplus. The marked strip begins with one
pair carrying the two prescribed cells.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace UpperEven

private theorem triple {d m : ℕ} (hd : 6 ≤ d) (hm : 1 ≤ m) :
    OddPanels.Strip d (2*m) 3 (3*m) := by
  obtain ⟨α,cost,base⟩ := Bands.base_three hm
  have zero : α=0 := by
    rw [show 2*m+(2*m+1)+3-2=4*m+2 by omega] at cost
    nlinarith only [cost]
  subst α
  have pencil := swap_first_second (swap_last_two (swap_first_second base))
  have body : Aug (2*m) 2 3 0 3 (3*m) 0 := by
    have step := Bands.repeat_first (n:=m) (a:=2) (b:=2) (c:=3) (r:=0)
      (α:=3) (β:=3) (γ:=0) hm (by simpa using two_two_three)
    simpa using step
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have block := split_first (α:=3) (r₁:=0) (r₂:=0) body line
  have pad : Aug (2*m+1) (2*d) 3 0 (3*d) (3*m) d := by
    have step := Bands.repeat_first (n:=d) (a:=2) (b:=2*m+1) (c:=3) (r:=0)
      (α:=3*m) (β:=3) (γ:=1) (by omega) (by simpa using swap_first_second block)
    simpa using swap_first_second step
  have head : Aug (2*m+1) (2*d+2*m) 3 (3*m) (3*d) 0 d := by
    have one := split_second (β:=0) (r₁:=3*m) (r₂:=0) pencil
      (by rw [Nat.zero_add];exact pad : Aug (2*m+1) (2*d) 3 0 (3*d) (0+3*m) d)
    simpa only [Nat.add_zero,Nat.zero_add,Nat.add_comm (2*m) (2*d)] using one
  have single : Aug 1 (2*d+2*m) 3 0 (3*d+3*m) 0 (d+m) := matrix_leaf (by omega)
  have tail : Aug (2*d-3) (2*d+2*m) 3 0 (3*d+3*m) 0 ((d+m)*(2*d-3)) := by
    have step := Bands.repeat_first (n:=2*d-3) (a:=1) (b:=2*d+2*m) (c:=3) (r:=0)
      (α:=3*d+3*m) (β:=0) (γ:=d+m) (by omega) (by simpa using single)
    simpa using step
  have full := split_first (α:=3*d) (r₁:=3*m) (r₂:=0) head tail
  refine ⟨3*d,d+(d+m)*(2*d-3),by omega,?_,?_⟩
  · have p := congrArg ((d+m)*·) (show 2*d-3+3=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*m-2+2=2*d+2*m by omega)
    nlinarith only [p,q]
  · rwa [show 2*m+1+(2*d-3)=2*d+2*m-2 by omega] at full

private theorem rows {a b p q g : ℕ} (ha : 1 ≤ a)
    (one : Masked.Aug Cyclic.mark 1 b 2 0 p q g) :
    Masked.Aug Cyclic.mark a b 2 0 p (a*q) (a*g) := by
  induction a,ha using Nat.le_induction with
  | base => simpa using one
  | succ n _ ih =>
    rw [Nat.succ_mul n q,Nat.succ_mul n g]
    exact Masked.split_first (α:=p) (r₁:=0) (r₂:=0) ih one

private theorem start {d m : ℕ} (hd : 6 ≤ d) (hm : 1 ≤ m) :
    Cyclic.Strip d (2*m) 2 (2*m) := by
  let A := 2*d+2*m
  have big : A=2*d+2*m := rfl
  have marked : Masked.Aug Cyclic.mark (2*m) 2 2 0 0 (2*m) 0 := by
    have line : Masked.Aug Cyclic.mark 1 2 2 0 0 1 0 := by
      apply Masked.matrix_leaf
      decide +kernel
    simpa using rows (by omega : 1 ≤ 2*m) line
  have pencil : Aug (2*m) (A-2) 2 (2*m) (2*d-2) 0 0 := by
    have one := EvenPanels.pair (2*d-2+2*(m-1)) 0
    rw [show 2+(2*d-2+2*(m-1))+0=A-2 by omega] at one
    have step := Bands.repeat_first (n:=m) (a:=2) (b:=A-2) (c:=2) (r:=2)
      (α:=2*d-2) (β:=0) (γ:=0) hm one
    simpa using step
  have first : Masked.Aug Cyclic.mark (2*m) A 2 (2*m) (2*d-2) 0 0 := by
    have cut := Masked.split_second (s:=Cyclic.mark) (β:=0) (r₁:=0) (r₂:=2*m)
      (a:=2*m) (b₁:=2) (c:=2) (α₁:=0) (γ₁:=0)
      (by simpa using marked) (Masked.ordinary pencil)
    simpa only [Nat.zero_add,show 2+(A-2)=A by omega] using cut
  have empty : Masked.Aug Cyclic.mark 1 A 2 0 (2*d-2+2*m) 0 (d+m) := by
    have left : Masked.Aug Cyclic.mark 1 2 2 0 2 0 0 := by
      apply Masked.matrix_leaf
      decide +kernel
    have right : Aug 1 (A-2) 2 0 (A-4) 0 (d+m) := matrix_leaf (by omega)
    have cut := Masked.split_second (β:=0) (r₁:=0) (r₂:=0) left (Masked.ordinary right)
    simpa only [Nat.zero_add,show 2+(A-2)=A by omega,
      show 2+(A-4)=2*d-2+2*m by omega] using cut
  have tail := rows (by omega : 1 ≤ 2*d-2) empty
  rw [Nat.mul_zero] at tail
  have whole := Masked.split_first (s:=Cyclic.mark) (α:=2*d-2) (r₁:=2*m) (r₂:=0) first tail
  refine ⟨2*d-2,(2*d-2)*(d+m),by omega,?_,?_⟩
  · have p := congrArg (·*(d+m)) (show 2*d-2+2=2*d by omega)
    have q := congrArg (d*·) (show 2*d+2*m-2+2=2*d+2*m by omega)
    nlinarith only [p,q]
  · simpa only [A,Nat.zero_add,Nat.add_zero,show 2*m+(2*d-2)=2*d+2*m-2 by omega] using whole

private theorem finish {d m N s t w r j : ℕ} (hd : 6 ≤ d) (hm : 1 ≤ m)
    (base : OddPanels.Strip d (2*m) w r) (shape : N=w+2*j)
    (rate : r=m*w) (space : t ≤ 2*j) (width : 2*m*N+t=2*s)
    (cap : s ≤ d*(2*d+2*m-2)) : OddPanels.Strip d (2*m) N s := by
  have pay : 2*(r+2*m*j)+t=2*s := by
    nlinarith only [width,congrArg (m*·) shape,rate]
  let k := s-(r+2*m*j)
  let i := j-k
  have split : i+k=j := by dsimp only [i,k];omega
  have fit : w+2*i+2*k=N := by omega
  have count : r+2*m*i+(2*m+1)*k=s := by
    have paid : k+(r+2*m*j)=s := by dsimp only [k];omega
    nlinarith only [paid,congrArg (m*·) split]
  have low : OddPanels.Strip d (2*m) 2 (2*m) := EvenPanels.plain hd hm
  have high : OddPanels.Strip d (2*m) 2 (2*m+1) := EvenPanels.odd hd hm
  have first := UpperStrips.chain base low i (by omega)
  have full := UpperStrips.chain first high k (by omega)
  rwa [fit,count] at full

end UpperEven

/-- The initial pair or triple has slope x/2. Each further pair may
carry one additional point. -/
theorem upper_plain_even {d x N s t : ℕ} (hd : 6 ≤ d) (hx : 3 ≤ x) (even : x%2=0)
    (ht : 2 ≤ t) (hn : t+4 ≤ N) (width : x*N+t=2*s)
    (cap : s ≤ d*(2*d+x-2)) : OddPanels.Strip d x N s := by
  obtain ⟨m,rfl⟩ : ∃ m, x=2*m := ⟨x/2,by omega⟩
  have hm : 1 ≤ m := by omega
  rcases Nat.mod_two_eq_zero_or_one N with e|o
  · have shape : N=2+2*((N-2)/2) := by omega
    have low : OddPanels.Strip d (2*m) 2 (2*m) := EvenPanels.plain hd hm
    exact UpperEven.finish hd hm low shape (by omega) (by omega) width cap
  · have shape : N=3+2*((N-3)/2) := by omega
    exact UpperEven.finish hd hm (UpperEven.triple hd hm) shape (by omega) (by omega) width cap

/-- The first pair incorporates the two marked entries on every row.
The remaining width is an ordinary strip with the same excess. -/
theorem upper_marked_even {d x N s t : ℕ} (hd : 6 ≤ d) (hx : 3 ≤ x) (even : x%2=0)
    (ht : 6 ≤ t) (hn : t+6 ≤ N) (width : x*N+t=2*s)
    (cap : s ≤ d*(2*d+x-2)) : Cyclic.Strip d x N s := by
  have small := Nat.mul_le_mul_left x (show 2 ≤ N by omega)
  have cost : x*(N-2)+t=2*(s-x) := by rw [Nat.mul_sub x N 2];omega
  have tail := upper_plain_even hd hx even (by omega : 2 ≤ t) (by omega) cost (by omega)
  have head : Cyclic.Strip d x 2 x := by
    obtain ⟨m,rfl⟩ : ∃ m, x=2*m := ⟨x/2,by omega⟩
    exact UpperEven.start hd (by omega)
  have full := UpperStrips.append_marked head tail (by omega)
  rwa [show 2+(N-2)=N by omega,show x+(s-x)=s by omega] at full

end CriticalTensor.GapTransfers

/- # Restoring the two sides of the upper-shift split

Each side has a core of width D and two strips of width L. Beyond
the first two columns the left mask marks the first two positions
on row zero. The right mask is empty there. Swapping the outer axes
of each strip therefore puts it in precisely the required position.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- Each strip spends s of the remaining last-axis fibers and contributes
s ordinary points and g first-axis fibers. -/
private theorem restore_two {mask : Masked.Mask} {H A D L r s a g : ℕ}
    (core : Masked.Aug mask H A D r a 0 (2*s))
    (tile : ∀ c, D≤c →
      Masked.Aug (fun i j k => mask i j (c+k)) H A L s g 0 (r+s)) :
    Masked.Aug mask H A (D+2*L) (r+2*s) (a+2*g) 0 0 := by
  have first := Masked.split_third (s:=mask) (a:=H) (b:=A) (c₁:=D) (c₂:=L)
    (r₁:=r) (r₂:=s) (α₁:=a) (α₂:=g) (β₁:=0) (β₂:=0) (γ:=s)
    (by rw [← Nat.two_mul]; exact core)
    (by rw [Nat.add_comm s r]; exact tile D le_rfl)
  have both := Masked.split_third (s:=mask) (a:=H) (b:=A) (c₁:=D+L) (c₂:=L)
    (r₁:=r+s) (r₂:=s) (α₁:=a+g) (α₂:=g) (β₁:=0) (β₂:=0) (γ:=0)
    (by rw [Nat.zero_add]; exact first)
    (by rw [Nat.zero_add]; exact tile (D+L) (by omega))
  simpa only [Nat.two_mul,Nat.add_assoc,Nat.zero_add] using both

/-- Reattach the two marked strips to the left core. -/
theorem upper_left29 {d x p m D C N s : ℕ}
    (sum : p+m=d) (start : 2≤p*D) (large : 2≤D)
    (cut : D+2*(2*d+x-2)=C) (fee : s=p*(2*d+x-2)+2)
    (charge : (d+x)*N=(p*D-2)+3*s+2)
    (strip : Cyclic.Strip d x N s)
    (core : Masked.Aug Masked.firstMask N (2*d+x) D (p*D-2) (m*D+1) 0 (2*s)) :
    Masked.Aug Masked.firstMask N (2*d+x) C (p*C+2) (m*C-3) 0 0 := by
  obtain ⟨a,g,price,last,piece⟩ := strip
  let L := 2*d+x-2
  have tile (c : ℕ) (hc : D≤c) :
      Masked.Aug (fun i j k => Masked.firstMask i j (c+k))
        N (2*d+x) L s g 0 (p*D-2+s) := by
    have mask : (fun i j k => Masked.firstMask i j (c+k)) =
        (fun i j (_ : ℕ) => i == 0 && j < 2) := by
      funext i j k
      by_cases low : j<2
      · have diff : (j == c+k) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp [Masked.firstMask,low,diff]
      · simp [Masked.firstMask,low,show ¬c+k<2 by omega]
    rw [mask,show p*D-2+s=a by omega]
    exact Masked.swap_first_second (Masked.swap_last_two (Masked.swap_first_second piece))
  have full := restore_two core tile
  change D+2*L=C at cut
  change s=p*L+2 at fee
  change g+s=d*L at last
  have points : p*D-2+2*s=p*C+2 := by
    nlinarith only [Nat.sub_add_cancel start,fee,congrArg (p*·) cut]
  have arms : m*D+1+2*g=m*C-3 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [fee,last,congrArg (·*L) sum,congrArg (m*·) cut]
  rwa [cut,points,arms] at full

/-- The right mask is empty on the two new strips. -/
theorem upper_right29 {d x p m D C W t : ℕ}
    (sum : p+m=d) (start : 1 ≤ m*D)
    (cut : D+2*(2*d+x-2)=C) (fee : t+1=m*(2*d+x-2))
    (charge : (d+x)*W=(m*D-1)+3*t)
    (strip : OddPanels.Strip d x W t)
    (core : Masked.Aug Masked.secondMask W (2*d+x) D (m*D-1) (p*D) 0 (2*t)) :
    Masked.Aug Masked.secondMask W (2*d+x) C (m*C-3) (p*C+2) 0 0 := by
  obtain ⟨a,g,price,last,piece⟩ := strip
  let L := 2*d+x-2
  have tile (c : ℕ) (_ : D≤c) :
      Masked.Aug (fun i j k => Masked.secondMask i j (c+k))
        W (2*d+x) L t g 0 (m*D-1+t) := by
    rw [show m*D-1+t=a by omega]
    exact Masked.ordinary (swap_first_second (swap_last_two (swap_first_second piece)))
  have full := restore_two core tile
  change D+2*L=C at cut
  change t+1=m*L at fee
  change g+t=d*L at last
  have points : m*D-1+2*t=m*C-3 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel start,fee,congrArg (m*·) cut]
  have arms : p*D+2*g=p*C+2 := by
    nlinarith only [fee,last,congrArg (·*L) sum,congrArg (p*·) cut]
  rwa [cut,points,arms] at full

/-- The restored counts are complementary. Coupling adds two ordinary
points and gives the predicted count C*d+1 in the original order. -/
theorem upper_join29 {d x y : ℕ} (lo : d<x) (hi : x<2*d) :
    let A := 2*d+x
    let B := 2*d+y
    let L := A-2
    let C := B+(A-3)
    let D := y-x+1
    let p := 2*d-x
    let m := x-d
    let N := 2*D+3
    let W := A-D-4
    let s := p*L+2
    let t := m*L-1
    2≤D → D+2*L=C → N+W=B → 0<W →
    (d+x)*N=(p*D-2)+3*s+2 → (d+x)*W=(m*D-1)+3*t →
    Cyclic.Strip d x N s → OddPanels.Strip d x W t →
    Masked.Aug Masked.firstMask N A D (p*D-2) (m*D+1) 0 (2*s) →
    Masked.Aug Masked.secondMask W A D (m*D-1) (p*D) 0 (2*t) →
    Spans A B C (C*d+1) := by
  intro A B L C D p m N W s t large cut width pos leftFee rightFee leftStrip rightStrip left right
  have sum : p+m=d := by dsimp only [p,m]; omega
  have lp : 1≤p := by dsimp only [p]; omega
  have lm : 1 ≤ m := by dsimp only [m]; omega
  have span : 1≤L := by dsimp only [L,A]; omega
  have enoughLeft : 2≤p*D := large.trans (Nat.le_mul_of_pos_left D lp)
  have enoughRight : 1 ≤ m*D := Nat.mul_pos lm (by omega)
  have cost : t+1=m*L := Nat.sub_add_cancel (Nat.mul_pos lm span)
  have one := upper_left29 sum enoughLeft large cut rfl leftFee leftStrip left
  have two := upper_right29 sum enoughRight cut cost rightFee rightStrip right
  have size : 0<N ∧ 0<W ∧ 2≤A ∧ 2≤C := by dsimp only [N,A] at *; omega
  have all := Masked.coupled size one two
  have enough : 3 ≤ m*C := le_trans (by omega : 3≤C) (Nat.le_mul_of_pos_left C lm)
  have points : p*C+2+(m*C-3)+2=C*d+1 := by
    nlinarith only [Nat.sub_add_cancel enough,congrArg (·*C) sum]
  rw [width,points] at all
  exact zero_iff_spans.mp (swap_first_second all)

end CriticalTensor.GapTransfers

/- # The cyclic split above the deficit

For either parity of the shift, the area equation supplies the dimensions
and charges of both strips. Two masked core witnesses then suffice to
obtain the full tangent span at the predicted point count.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem upper_cyclic29 {d x y : ℕ} (hd : 30≤d) (lo : d<x) (hi : x<2*d)
    (area : x*y+5*d=4*d*d+2) :
    let A := 2*d+x
    let B := 2*d+y
    let L := A-2
    let C := B+(A-3)
    let D := y-x+1
    let p := 2*d-x
    let m := x-d
    let N := 2*D+3
    let W := A-D-4
    Masked.Aug Masked.firstMask N A D (p*D-2) (m*D+1) 0 (2*(p*L+2)) →
    Masked.Aug Masked.secondMask W A D (m*D-1) (p*D) 0 (2*(m*L-1)) →
    Spans A B C (C*d+1) := by
  intro A B L C D p m N W left right
  obtain ⟨hp,hm,_,large,cut,width,nsize,wsize,nu,wu,scap,tcap,_,leftFee,rightFee⟩ :=
    upper_bounds29 hd lo hi area
  refine upper_join29 (y:=y) lo hi large cut width (by omega)
    leftFee rightFee ?_ ?_ left right
  · rcases Nat.mod_two_eq_zero_or_one x with even|odd
    · exact upper_marked_even (by omega) (by omega) even (by omega : 6≤p) nsize nu scap
    exact upper_marked_odd (by omega) (by omega) odd (by omega : 6≤p) nsize nu scap
  · rcases Nat.mod_two_eq_zero_or_one x with even|odd
    · exact upper_plain_even (by omega) (by omega) even (by omega : 2 ≤ m) wsize wu tcap
    exact upper_plain_odd (by omega) (by omega) odd (by omega : 2 ≤ m) wsize wu tcap

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper37X67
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
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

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
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g
abbrev a:=@A 0
abbrev b:=@C 0
abbrev c:=@I 0
abbrev d:=@B 0
abbrev e:=@D 0
abbrev f:=@J 0
abbrev g:=@E 0
abbrev h:=@A 1
abbrev i:=@F 0
abbrev j:=@K 0
abbrev k:=@H 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma jM:M 1 56 3 0 55 0 0 1 0 0 0:=P rfl
lemma jN:M 2 1 2 0 0 2 0 1 1 0 0:=Q rfl
lemma jO:M 2 1 2 0 0 2 0 1 1 1 0:=Q rfl
lemma jP:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma jQ:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
abbrev aC:=mz 2 5 1
abbrev aB:=mz 2 3 1
abbrev aF:=mr 2 3
abbrev c4:=E 2 aF (D 1 aF aF)
abbrev bQ:=G 3 aB c4
abbrev c5:=mz 2 2 2
abbrev aN:=X 0 0 0 c5 (V c5)
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aO:=G 0 aN aA
abbrev a1:=g aC (g aC aO)
abbrev aP:=i aA aA
abbrev aW:=Z 3 0 0 (V aA) aP
abbrev aX:=Z 3 0 0 (V aA) (a aW aW)
abbrev c6:=mr 2 5
abbrev a2:=d aO aO
abbrev c7:=Z 5 0 0 (V (U aC)) (V a2)
abbrev c8:=Z 4 1 0 (V (g c6 aO)) (G 0 aC (a c7 c7))
lemma jU:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma jV:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
lemma jW:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma jX:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
lemma jY:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma jZ:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma j0:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma j1:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
abbrev a3:=b (mz 3 8 3) (my 3 8 8)
abbrev c9:=mz 8 9 4
abbrev a4:=mr 2 8
abbrev aG:=mz 2 2 1
abbrev a5:=mz 2 4 1
abbrev aQ:=e a5 a5
abbrev dA:=Z 2 0 0 (U (V (U aG))) aQ
abbrev dB:=e dA dA
abbrev dC:=d (D 1 a4 a4) (i dB dB)
abbrev dD:=mz 4 14 2
abbrev dE:=mr 2 2
abbrev dF:=e dE aG
abbrev a6:=e aC aC
abbrev a7:=mz 2 7 1
abbrev dG:=k (k dF a6) (e a7 a7)
abbrev dH:=A 2 (b dD dD) (B 1 dG dG)
lemma j6:M 1 3 3 0 4 1 0 1 14 0 0:=P rfl
lemma j7:M 1 3 3 0 4 1 0 1 15 0 0:=P rfl
lemma j8:M 1 3 3 0 4 1 0 1 16 0 0:=P rfl
lemma j9:M 1 3 3 0 4 1 0 1 17 0 0:=P rfl
lemma kA:M 1 3 3 0 4 0 1 1 18 0 0:=P rfl
lemma kB:M 1 3 3 0 4 1 0 1 19 0 0:=P rfl
lemma kC:M 1 3 3 0 4 1 0 1 20 0 0:=P rfl
lemma kD:M 1 3 3 0 4 0 1 1 21 0 0:=P rfl
lemma kE:M 1 3 3 0 4 1 0 1 22 0 0:=P rfl
lemma kF:M 1 3 3 0 4 1 0 1 23 0 0:=P rfl
lemma kG:M 1 3 3 0 4 1 0 1 24 0 0:=P rfl
lemma kH:M 1 3 3 0 4 1 0 1 25 0 0:=P rfl
lemma kI:M 1 3 3 0 4 0 1 1 26 0 0:=P rfl
lemma kJ:M 1 3 3 0 4 1 0 1 27 0 0:=P rfl
lemma kK:M 1 3 3 0 4 0 1 1 28 0 0:=P rfl
abbrev aR:=mr 2 4
abbrev bR:=mz 2 10 1
abbrev dI:=e bR bR
abbrev dJ:=E 2 (my 2 15 8) (a (Z 0 0 2 (U (V (U aG))) (D 1 aR aR)) dI)
abbrev dK:=my 3 6 2
abbrev bS:=mz 3 6 1
abbrev aY:=my 2 4 2
abbrev a8:=e a5 aY
abbrev dL:=mz 4 4 1
abbrev dM:=b dL dL
abbrev aH:=mz 2 9 1
abbrev dN:=e aY aY
abbrev aK:=a dN aO
abbrev dO:=d aK aK
abbrev dP:=g aH (d aK dO)
abbrev aZ:=Z 3 0 0 (V (U aB)) (V aA)
abbrev bT:=a aZ aZ
abbrev dQ:=G 0 aF bT
abbrev dR:=h dQ dQ
abbrev aL:=a aA dN
abbrev dS:=g a7 aL
abbrev a9:=a dS dS
abbrev bU:=d aL aL
abbrev dT:=i bU bU
abbrev bV:=b (my 7 9 5) (G 0 a7 dT)
abbrev dU:=D 2 (mz 3 14 2) dR
abbrev dV:=a a9 a9
abbrev bW:=e dV dV
lemma pG:M 29 56 3 24 31 0 580 1 0 0 0:=I 11 (I 8 (I 5 jM (j (J 2 (f (f (J 3 (f (c (f jN jO) (f jP jQ)) (N (U (V aC)))) (N (U (V (U (G 3 aB bQ)))))) (N (V (U (G 0 aC (G 0 aC (G 0 aC (Z 5 0 0 (V (U aC)) (V a1))))))))) (N (V (U (g (my 2 14 14) (g (mz 2 14 2) aX)))))) (N (V (U (h c8 c8))))) (N (V (U (my 5 56 37)))))) (J 4 (j (J 4 (f (f (c (f jU jV) (c (f jW jX) (c (f jY jZ) (f j0 j1)))) (N (U (V (U a3))))) (N (V (U (b c9 c9))))) (N (V (U (F 2 dC dC))))) (N (V (U (my 8 28 19))))) (N (V (U (C 4 (my 8 28 18) (B 2 dH dH))))))) (J 4 (J 2 (J 1 (J 4 (c (c j6 (c j7 (c j8 (c j9 kA)))) (c (c kB (c kC kD)) (c kE (c kF (c kG (c kH (c kI (c kJ kK)))))))) (N (U (V (U (D 2 dJ dJ)))))) (N (U (V (U (Z 4 1 0 (V (Z 1 0 1 (V (U (e dK (b bS bS)))) (V (b (mr 4 6) (G 0 a8 dM))))) (b (mz 7 9 4) dP))))))) (N (U (V (U (i (g dR (e a9 a9)) (i bV bV))))))) (N (V (U (d (d (A 2 dU dU) bW) (d bW bW))))))
lemma kQ:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma kR:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
lemma kS:M 2 1 2 0 0 2 0 0 2 0 0:=Q rfl
lemma kT:M 2 1 2 0 0 2 0 0 2 1 0:=Q rfl
lemma kU:M 3 2 1 0 0 0 3 0 4 0 0:=R rfl
lemma kV:M 3 2 1 0 0 0 3 0 4 0 1:=R rfl
lemma kW:M 2 2 1 0 0 0 2 0 7 0 0:=R rfl
lemma kX:M 2 2 1 0 0 0 2 0 7 0 1:=R rfl
lemma kY:M 2 1 2 0 0 2 0 0 9 0 0:=Q rfl
lemma kZ:M 2 1 2 0 0 2 0 0 9 1 0:=Q rfl
lemma k0:M 2 2 1 0 0 0 2 0 11 0 0:=R rfl
lemma k1:M 2 2 1 0 0 0 2 0 11 0 1:=R rfl
lemma k2:M 2 1 2 0 0 2 0 0 13 0 0:=Q rfl
lemma k3:M 2 1 2 0 0 2 0 0 13 1 0:=Q rfl
lemma k4:M 2 2 1 0 0 0 2 0 15 0 0:=R rfl
lemma k5:M 2 2 1 0 0 0 2 0 15 0 1:=R rfl
lemma k6:M 2 1 2 0 0 2 0 0 17 0 0:=Q rfl
lemma k7:M 2 1 2 0 0 2 0 0 17 1 0:=Q rfl
lemma k8:M 2 2 1 0 0 0 2 0 19 0 0:=R rfl
lemma k9:M 2 2 1 0 0 0 2 0 19 0 1:=R rfl
lemma lA:M 2 1 2 0 0 2 0 0 21 0 0:=Q rfl
lemma lB:M 2 1 2 0 0 2 0 0 21 1 0:=Q rfl
lemma lC:M 2 2 1 0 0 0 2 0 23 0 0:=R rfl
lemma lD:M 2 2 1 0 0 0 2 0 23 0 1:=R rfl
lemma lE:M 2 1 2 0 0 2 0 0 25 0 0:=Q rfl
lemma lF:M 2 1 2 0 0 2 0 0 25 1 0:=Q rfl
lemma lG:M 2 2 1 0 0 0 2 0 27 0 0:=R rfl
lemma lH:M 2 2 1 0 0 0 2 0 27 0 1:=R rfl
lemma lI:M 2 1 2 0 0 2 0 0 29 0 0:=Q rfl
lemma lJ:M 2 1 2 0 0 2 0 0 29 1 0:=Q rfl
lemma lK:M 2 1 2 0 0 2 0 0 31 0 0:=Q rfl
lemma lL:M 2 1 2 0 0 2 0 0 31 1 0:=Q rfl
lemma lM:M 2 1 2 0 0 2 0 0 33 0 0:=Q rfl
lemma lN:M 2 1 2 0 0 2 0 0 33 1 0:=Q rfl
lemma lO:M 3 2 1 0 0 0 3 0 35 0 0:=R rfl
lemma lP:M 3 2 1 0 0 0 3 0 35 0 1:=R rfl
lemma lQ:M 2 2 1 0 0 0 2 0 38 0 0:=R rfl
lemma lR:M 2 2 1 0 0 0 2 0 38 0 1:=R rfl
lemma lS:M 2 1 2 0 0 2 0 0 40 0 0:=Q rfl
lemma lT:M 2 1 2 0 0 2 0 0 40 1 0:=Q rfl
lemma lU:M 2 2 1 0 0 0 2 0 42 0 0:=R rfl
lemma lV:M 2 2 1 0 0 0 2 0 42 0 1:=R rfl
lemma lW:M 2 1 2 0 0 2 0 0 44 0 0:=Q rfl
lemma lX:M 2 1 2 0 0 2 0 0 44 1 0:=Q rfl
lemma lY:M 2 2 1 0 0 0 2 0 46 0 0:=R rfl
lemma lZ:M 2 2 1 0 0 0 2 0 46 0 1:=R rfl
lemma l0:M 2 1 2 0 0 2 0 0 48 0 0:=Q rfl
lemma l1:M 2 1 2 0 0 2 0 0 48 1 0:=Q rfl
lemma l2:M 2 2 1 0 0 0 2 0 50 0 0:=R rfl
lemma l3:M 2 2 1 0 0 0 2 0 50 0 1:=R rfl
lemma l4:M 2 1 2 0 0 2 0 0 52 0 0:=Q rfl
lemma l5:M 2 1 2 0 0 2 0 0 52 1 0:=Q rfl
lemma l6:M 2 2 1 0 0 0 2 0 54 0 0:=R rfl
lemma l7:M 2 2 1 0 0 0 2 0 54 0 1:=R rfl
lemma l8:M 2 1 2 0 0 2 0 0 56 0 0:=Q rfl
lemma l9:M 2 1 2 0 0 2 0 0 56 1 0:=Q rfl
lemma mA:M 2 2 1 0 0 0 2 0 58 0 0:=R rfl
lemma mB:M 2 2 1 0 0 0 2 0 58 0 1:=R rfl
lemma mC:M 2 1 2 0 0 2 0 0 60 0 0:=Q rfl
lemma mD:M 2 1 2 0 0 2 0 0 60 1 0:=Q rfl
lemma mE:M 2 1 2 0 0 2 0 0 62 0 0:=Q rfl
lemma mF:M 2 1 2 0 0 2 0 0 62 1 0:=Q rfl
lemma mG:M 2 1 2 0 0 2 0 0 64 0 0:=Q rfl
lemma mH:M 2 1 2 0 0 2 0 0 64 1 0:=Q rfl
lemma mI:M 3 2 1 0 0 0 3 0 66 0 0:=R rfl
lemma mJ:M 3 2 1 0 0 0 3 0 66 0 1:=R rfl
lemma mK:M 2 2 1 0 0 0 2 0 69 0 0:=R rfl
lemma mL:M 2 2 1 0 0 0 2 0 69 0 1:=R rfl
lemma mM:M 2 1 2 0 0 2 0 0 71 0 0:=Q rfl
lemma mN:M 2 1 2 0 0 2 0 0 71 1 0:=Q rfl
lemma mO:M 2 2 1 0 0 0 2 0 73 0 0:=R rfl
lemma mP:M 2 2 1 0 0 0 2 0 73 0 1:=R rfl
lemma mQ:M 2 1 2 0 0 2 0 0 75 0 0:=Q rfl
lemma mR:M 2 1 2 0 0 2 0 0 75 1 0:=Q rfl
lemma mS:M 2 2 1 0 0 0 2 0 77 0 0:=R rfl
lemma mT:M 2 2 1 0 0 0 2 0 77 0 1:=R rfl
lemma mU:M 2 1 2 0 0 2 0 0 79 0 0:=Q rfl
lemma mV:M 2 1 2 0 0 2 0 0 79 1 0:=Q rfl
lemma mW:M 2 2 1 0 0 0 2 0 81 0 0:=R rfl
lemma mX:M 2 2 1 0 0 0 2 0 81 0 1:=R rfl
lemma mY:M 2 1 2 0 0 2 0 0 83 0 0:=Q rfl
lemma mZ:M 2 1 2 0 0 2 0 0 83 1 0:=Q rfl
lemma m0:M 2 2 1 0 0 0 2 0 85 0 0:=R rfl
lemma m1:M 2 2 1 0 0 0 2 0 85 0 1:=R rfl
lemma m2:M 2 1 2 0 0 2 0 0 87 0 0:=Q rfl
lemma m3:M 2 1 2 0 0 2 0 0 87 1 0:=Q rfl
lemma m4:M 2 2 1 0 0 0 2 0 89 0 0:=R rfl
lemma m5:M 2 2 1 0 0 0 2 0 89 0 1:=R rfl
lemma m6:M 2 1 2 0 0 2 0 0 91 0 0:=Q rfl
lemma m7:M 2 1 2 0 0 2 0 0 91 1 0:=Q rfl
lemma m8:M 2 1 2 0 0 2 0 0 93 0 0:=Q rfl
lemma m9:M 2 1 2 0 0 2 0 0 93 1 0:=Q rfl
lemma nA:M 2 1 2 0 0 2 0 0 95 0 0:=Q rfl
lemma nB:M 2 1 2 0 0 2 0 0 95 1 0:=Q rfl
lemma nC:M 3 2 1 0 0 0 3 0 97 0 0:=R rfl
lemma nD:M 3 2 1 0 0 0 3 0 97 0 1:=R rfl
lemma nE:M 2 2 1 0 0 0 2 0 100 0 0:=R rfl
lemma nF:M 2 2 1 0 0 0 2 0 100 0 1:=R rfl
lemma nG:M 2 1 2 0 0 2 0 0 102 0 0:=Q rfl
lemma nH:M 2 1 2 0 0 2 0 0 102 1 0:=Q rfl
lemma nI:M 2 2 1 0 0 0 2 0 104 0 0:=R rfl
lemma nJ:M 2 2 1 0 0 0 2 0 104 0 1:=R rfl
lemma nK:M 2 1 2 0 0 2 0 0 106 0 0:=Q rfl
lemma nL:M 2 1 2 0 0 2 0 0 106 1 0:=Q rfl
lemma nM:M 2 2 1 0 0 0 2 0 108 0 0:=R rfl
lemma nN:M 2 2 1 0 0 0 2 0 108 0 1:=R rfl
lemma nO:M 2 1 2 0 0 2 0 0 110 0 0:=Q rfl
lemma nP:M 2 1 2 0 0 2 0 0 110 1 0:=Q rfl
lemma nQ:M 2 2 1 0 0 0 2 0 112 0 0:=R rfl
lemma nR:M 2 2 1 0 0 0 2 0 112 0 1:=R rfl
lemma nS:M 2 1 2 0 0 2 0 0 114 0 0:=Q rfl
lemma nT:M 2 1 2 0 0 2 0 0 114 1 0:=Q rfl
lemma nU:M 3 1 2 0 0 3 0 0 116 0 0:=Q rfl
lemma nV:M 3 1 2 0 0 3 0 0 116 1 0:=Q rfl
lemma nW:M 2 1 2 0 0 2 0 0 119 0 0:=Q rfl
lemma nX:M 2 1 2 0 0 2 0 0 119 1 0:=Q rfl
lemma nY:M 3 2 1 0 0 0 3 0 121 0 0:=R rfl
lemma nZ:M 3 2 1 0 0 0 3 0 121 0 1:=R rfl
abbrev dW:=my 6 124 32
abbrev dX:=mz 3 7 1
abbrev dY:=b dX dX
abbrev bA:=my 2 8 4
abbrev bB:=mz 2 8 1
abbrev aI:=e bB bB
abbrev dZ:=g bA aI
abbrev d0:=a (g (my 2 15 11) (a dY dZ)) (b (my 4 16 8) (mz 4 16 2))
abbrev d1:=a d0 d0
abbrev bX:=mz 2 16 1
abbrev bY:=e bX (my 2 16 8)
abbrev d2:=a (a (Z 1 0 0 (U (V (Z 2 0 0 (U (V (U aG))) (V (U aG))))) (e (mz 2 12 1) (my 2 12 6))) bY) (e (mz 2 32 1) (my 2 32 16))
abbrev d3:=b (mz 3 5 3) (my 3 5 5)
abbrev aJ:=a aP aP
abbrev bC:=a (Z 3 0 0 (V aA) d3) aJ
abbrev aE:=G 0 aB aZ
abbrev aS:=G 0 aB aE
abbrev bZ:=a (Z 2 1 0 (V (U aF)) (V aA)) aS
abbrev b0:=h bC (a bZ a3)
abbrev b1:=e aF aB
abbrev d4:=a (Z 2 1 0 (V b1) aW) a3
abbrev bD:=h bC d4
abbrev bE:=G 0 aB aW
abbrev d5:=G 0 aB bE
abbrev bF:=a bC (a d5 a3)
abbrev d6:=mz 9 15 2
abbrev d7:=my 3 16 8
abbrev aM:=e aB aB
abbrev d8:=k aN aM
abbrev d9:=d d8 d8
abbrev eA:=i d9 d9
abbrev eB:=h (b d6 d6) (d (g (mr 2 16) (b d7 d7)) (a eA eA))
abbrev eC:=my 4 62 16
abbrev eD:=a (b (mz 5 7 5) (my 5 7 7)) (i a2 a2)
abbrev eE:=i a1 a1
abbrev eF:=B 1 (h eB eB) (B 1 (b eC eC) (a (h eD (a (Z 4 1 0 (V (e c6 aC)) (i aO a2)) (b (mz 5 8 5) (my 5 8 8)))) (a eD (a eE eE))))
abbrev eG:=Z 2 0 0 aQ (U aQ)
abbrev b2:=k aQ a6
abbrev eH:=a eG b2
abbrev bG:=Z 1 0 1 aQ (U (k dF aM))
abbrev eI:=k aM aM
abbrev aD:=a aM eI
abbrev bH:=k bG aD
abbrev b3:=Z 1 0 1 eH (U bH)
abbrev eJ:=mz 5 8 2
abbrev aT:=my 2 9 6
abbrev b4:=d aD aD
abbrev bI:=g aT b4
abbrev eK:=my 8 35 9
abbrev eL:=my 2 35 26
abbrev eM:=k aD aD
abbrev b5:=g eL (g eL (a eH eM))
abbrev eN:=B 2 (d (d b3 (a (a (b eJ eJ) bI) (a bI bI))) (b eK eK)) (B 2 (d b5 b5) (B 2 b5 (B 1 b3 b3)))
abbrev eO:=F 3 eN eN
abbrev b6:=my 7 17 5
abbrev eP:=a aJ (Z 3 0 0 (V aA) (b (mz 3 7 3) (my 3 7 7)))
abbrev eQ:=e eP eP
abbrev b7:=my 2 15 9
abbrev b8:=mz 2 6 1
abbrev eR:=e b8 b8
abbrev b9:=a eR aD
abbrev eS:=Z 2 0 0 aN (U aN)
abbrev aU:=d eS eS
abbrev eT:=my 7 15 6
abbrev eU:=mz 3 9 1
abbrev eV:=my 2 9 0
abbrev eW:=h (g (my 2 17 13) (a dZ (b eU eU))) (e bH (a aK (e eV eV)))
abbrev eX:=B 1 eW eW
abbrev eY:=B 4 (A 3 (d (b b6 (b b6 b6)) (d eQ eQ)) (C 3 (my 15 18 11) (i (B 3 (g b7 (g b7 b9)) (E 3 b7 (A 3 (b (my 4 7 7) (mz 4 7 4)) (a (Z 1 0 3 (V (U aY)) (V bQ)) aU)))) (d b9 (b eT eT))))) (C 4 (my 16 35 17) (B 2 eX eX))
abbrev eZ:=F 7 eY eY
abbrev e0:=k (e aR a5) aQ
abbrev e1:=e bB bA
abbrev e2:=g (my 2 4 4) aP
abbrev cA:=a e2 e2
abbrev e3:=my 2 6 1
abbrev e4:=my 2 6 0
abbrev e5:=a (e e3 e3) (a aA (e e4 e4))
abbrev aV:=k (k aN a6) aI
abbrev e6:=e e5 aV
abbrev e7:=mz 4 16 1
abbrev e8:=mz 4 15 1
abbrev e9:=my 2 4 1
abbrev fA:=Z 2 0 0 (V (U a8)) (V (U (e e9 e9)))
abbrev fB:=a fA fA
abbrev fC:=a fB fB
abbrev fD:=my 3 15 10
abbrev fE:=mz 3 15 2
abbrev bJ:=mz 2 15 1
abbrev fF:=e bA bA
abbrev cB:=a aL fF
abbrev bK:=my 3 4 3
abbrev fG:=b bK bK
abbrev fH:=Z 3 0 0 (V (U fG)) (V (U fG))
abbrev fI:=a fH fH
abbrev fJ:=a bT (b (mz 3 9 3) (my 3 9 9))
abbrev cC:=mz 3 7 2
abbrev cD:=mz 3 3 1
abbrev cE:=mz 3 3 3
abbrev cF:=X 0 0 0 (V cE) cE
abbrev cG:=Z 6 0 0 (U (V (U cD))) (b cE cF)
abbrev fK:=b cD cD
abbrev cH:=k cG (Z 6 0 0 (V (U fK)) (V (U fK)))
abbrev fL:=my 3 9 6
abbrev fM:=b fL (mz 3 9 2)
abbrev fN:=b fL fM
abbrev fO:=e (my 2 9 7) b2
abbrev bL:=my 3 9 5
abbrev fP:=b bL bL
abbrev fQ:=e fP fP
abbrev fR:=g bL fN
abbrev fS:=d fR fR
abbrev fT:=a (B 3 (a (g fD (e fE (g bJ cB))) (a fI fI)) (e (A 3 fJ (a (a bQ aE) (Z 3 0 0 (V aA) (b (mz 3 6 3) (my 3 6 6))))) (Z 6 0 0 (Z 6 0 0 (e cC (b cC cC)) (U cH)) (U (a cH cH))))) (a (i (d fN (e fO fO)) (d fQ fQ)) (i fS fS))
abbrev fU:=my 4 62 4
abbrev fV:=e bJ bJ
abbrev fW:=a e0 aI
abbrev fX:=h fV fW
abbrev fY:=a aS (Z 3 0 0 (V aA) aJ)
abbrev fZ:=a aJ aJ
abbrev f0:=B 5 (B 3 (d (C 1 (my 4 62 25) (h (g (my 2 30 30) (Z 3 0 0 (V aA) (a aX aX))) (a (a (e e0 e1) cA) (a cA cA)))) (b (my 4 62 20) (a (a e6 (b e7 e7)) (a (b e8 e8) fC)))) fT) (B 2 fT (C 2 (my 9 62 21) (B 2 (b fU fU) (g (h fX fX) (a (a fY fY) (a (a bE bE) (Z 3 0 0 (V aA) fZ)))))))
abbrev f1:=Z 2 0 0 (U (V (U aG))) aM
abbrev f2:=a f1 f1
abbrev f3:=Z 2 0 0 (U (V (U aG))) eR
abbrev f4:=k f3 aI
abbrev cI:=a f4 (e bX bX)
abbrev f5:=my 2 15 0
abbrev f6:=g (my 2 6 6) aW
abbrev f7:=e b8 (my 2 6 3)
abbrev f8:=my 2 3 0
abbrev f9:=e f7 (a aA (e f8 f8))
abbrev gA:=i f9 f9
abbrev cJ:=a gA gA
abbrev gB:=a cJ cJ
abbrev gC:=my 3 14 0
abbrev gD:=h bC (a (g a4 aI) aJ)
abbrev gE:=b (mz 3 10 3) (my 3 10 10)
abbrev cK:=my 6 31 9
abbrev gF:=b cK (b cK cK)
abbrev gG:=a gF gF
abbrev bM:=Z 2 0 0 (U (V (U aG))) aN
abbrev bN:=G 0 dE bM
abbrev gH:=A 3 aU (G 2 aR (B 1 bN bN))
abbrev gI:=my 8 9 3
abbrev gJ:=b gI gI
abbrev gK:=mz 9 16 3
abbrev gL:=mz 9 31 3
abbrev gM:=mz 9 62 3
abbrev cL:=my 9 124 43
abbrev gN:=mz 6 14 3
abbrev gO:=i aE aE
abbrev gP:=i gO gO
abbrev gQ:=A 2 (G 0 aH (d aX (b gN gN))) (d (h bZ bZ) (a gP gP))
abbrev cM:=B 2 gQ gQ
abbrev cN:=mr 2 18
abbrev cO:=my 2 18 9
abbrev gR:=g aH dO
abbrev gS:=g aH dP
abbrev gT:=a gS gS
abbrev cP:=my 4 18 9
abbrev cQ:=mz 2 18 1
abbrev gU:=my 2 15 10
abbrev gV:=d aV aV
abbrev cR:=a aE aE
abbrev cS:=Z 2 0 0 (V bM) dY
abbrev gW:=e cS cS
abbrev gX:=A 3 (b (mz 9 15 7) (g gU (d gV gV))) (i (F 3 (a cG cG) (E 3 cR (Z 3 0 3 (V (Z 0 0 0 (V (U cF)) (V (U cF)))) (Z 3 0 3 (V (U aP)) (V (Z 0 0 3 (V (U aZ)) (V (U c4)))))))) (d gW gW))
abbrev gY:=A 3 gX gX
abbrev gZ:=a bF bF
abbrev cT:=my 5 31 8
abbrev g0:=b cT (b cT cT)
abbrev g1:=a g0 g0
abbrev g2:=k (e aR aY) a8
abbrev g3:=e bR (my 2 10 5)
abbrev cU:=g aT fM
abbrev cV:=a cU cU
abbrev g4:=my 8 18 6
abbrev g5:=i (d (E 1 aT bG) bI) gJ
abbrev g6:=mz 9 15 3
abbrev g7:=my 6 9 3
abbrev g8:=d b4 b4
abbrev g9:=h (b g6 g6) (i (d bG (b g7 g7)) g8)
abbrev hA:=a e6 fC
abbrev hB:=mz 4 8 2
abbrev hC:=h (e aV aV) (a (a (Z 3 1 0 (V (U aR)) (V (Z 1 0 0 (V (U bM)) (V (U bM))))) aU) (b hB hB))
abbrev hD:=B 2 (a hA hA) (E 2 (my 2 62 53) (h hC hC))
abbrev hE:=d cB cB
abbrev hF:=b (mz 9 15 5) (g bJ (d hE hE))
abbrev hG:=e bK (b bK aE)
abbrev hH:=a hG hG
abbrev cW:=G 0 aF aZ
abbrev cX:=a (g aF aM) aS
abbrev cY:=mz 4 7 1
abbrev hI:=G 0 aE (b cY (b cY cY))
abbrev hJ:=d hI hI
abbrev hK:=my 3 9 7
abbrev hL:=e hK (e bL (G 0 aB aJ))
abbrev hM:=e hK (e (my 3 9 4) cS)
abbrev hN:=d hM hM
abbrev hO:=a (i bV (d hL hL)) (i hN hN)
abbrev hP:=a (F 3 (i hF hF) (i (B 3 (a hH hH) (E 3 (my 3 16 12) (e (h (h cW cW) cX) (a cR cR)))) (i hJ hJ))) (d hO hO)
abbrev hQ:=C 6 (A 4 (A 2 (F 2 (d (d (D 1 (my 2 18 12) (k g2 g3)) cV) (b g4 g4)) (F 1 g5 g5)) (B 1 g9 g9)) (B 2 hD hD)) (A 3 hP hP)
abbrev hR:=my 2 31 12
abbrev hS:=my 2 8 1
abbrev hT:=my 2 16 7
abbrev hU:=a (e hR hR) (a (a aL (e hS hS)) (e hT hT))
abbrev hV:=e hU hU
abbrev hW:=d hV hV
abbrev hX:=h fV (k (e a4 bB) aI)
abbrev bO:=Z 0 0 1 (k (k a8 g3) bY) (U (k (k g2 e1) bY))
abbrev hY:=B 1 (h (h aV fW) hX) bO
abbrev hZ:=my 10 31 12
abbrev h0:=mz 8 10 2
abbrev h1:=my 10 16 6
abbrev h2:=d (B 3 hY hY) (a (b hZ hZ) (a (i (Z 7 0 0 (V aL) dT) (b h0 h0)) (b h1 h1)))
abbrev h3:=my 6 31 12
abbrev h4:=my 6 8 2
abbrev h5:=my 6 16 6
abbrev h6:=a (b h3 h3) (a (a (d aL bU) (b h4 h4)) (b h5 h5))
abbrev bP:=a fF aK
abbrev h7:=d bP bP
abbrev cZ:=mz 2 17 1
abbrev h8:=a (a cW aS) (G 0 aB d5)
abbrev h9:=my 4 18 4
abbrev iA:=my 8 18 4
abbrev iB:=e aH aH
abbrev a0:=h (Z 2 0 0 aI (U b2)) (k bG iB)
abbrev iC:=my 2 17 5
abbrev iD:=my 2 9 3
abbrev iE:=Y 24 1 0 a0 (U (a (e iC iC) (a aK (e iD iD))))
abbrev iF:=B 1 iE iE
abbrev iG:=B 4 (h (d h7 (d bP (g cZ (g cZ (g cZ (d bP h7)))))) (d (d h8 (b h9 h9)) (b iA iA))) (B 2 iF iF)
abbrev iH:=A 5 iG iG
abbrev iI:=my 2 70 45
abbrev iJ:=my 8 70 25
abbrev iK:=b iJ iJ
abbrev iL:=my 16 70 25
abbrev iM:=my 15 70 25
abbrev c0:=k (a bN a6) iB
abbrev iN:=my 2 70 25
abbrev iO:=B 1 a0 a0
abbrev iP:=my 2 4 3
abbrev iQ:=h (g gU (b fD fE)) (a (Z 1 1 0 (E 1 iP (D 1 iP bN)) (V aU)) (i aU aU))
abbrev iR:=my 9 31 12
abbrev iS:=b iR iR
abbrev iT:=F 3 (d (B 1 iQ iQ) iS) (d (A 3 (b (my 9 15 10) (mz 9 15 6)) (i (d gH cU) g8)) iS)
abbrev iU:=my 5 31 12
abbrev iV:=d hX (b iU iU)
abbrev iW:=my 10 62 24
abbrev iX:=my 3 62 24
abbrev iY:=b iX iX
abbrev iZ:=my 9 62 24
abbrev i0:=my 7 35 8
abbrev i1:=a eG aD
abbrev i2:=g bH eM
abbrev c1:=h (e i1 i1) i2
abbrev i3:=B 2 (b i0 i0) (B 1 c1 c1)
abbrev i4:=my 4 35 8
abbrev i5:=d c1 (b i4 i4)
abbrev i6:=C 1 i5 i5
abbrev i7:=my 4 6 1
abbrev i8:=i bE (i (b bS dK) (b i7 i7))
abbrev i9:=a i8 i8
abbrev jA:=a dM a1
abbrev jB:=a jA jA
abbrev jC:=my 7 15 3
abbrev jD:=g f4 (b jC jC)
abbrev c2:=g aH aK
abbrev jE:=a c2 c2
abbrev jF:=g aH c2
abbrev jG:=a jF jF
abbrev c3:=e bH (e cQ cO)
abbrev jH:=d cV cV
abbrev jI:=b (B 1 (B 1 c3 c3) (d c3 (b cP (mz 4 18 2)))) (d jH jH)
abbrev jJ:=A 9 (B 4 (C 2 i3 i3) (B 2 i6 i6)) (B 6 (b (B 3 (a i9 i9) (d (h (B 1 c0 c0) i2) (a jB jB))) (a (i jD jD) (d (g cO (d jE jE)) (d jG jG)))) (A 3 jI jI))
abbrev jK:=B 17 jJ jJ
abbrev jL:=F 68 (F 30 (C 15 (F 9 (B 6 (d hW hW) h2) (B 3 h2 (B 3 h6 (d (B 2 bO (B 1 bO bO)) h6)))) (B 5 iH (d (d (E 5 iI (E 5 iI (B 3 (h a0 a0) (h (A 2 (a (G 0 aB bT) gE) (A 2 (a aP d3) (a (F 1 b1 b1) aS))) (h (b (mz 3 17 3) (my 3 17 17)) h8))))) iK) (b iL iL)))) (C 15 (B 5 iH (B 5 (b iM iM) (d (B 4 (Y 49 1 0 (a (h (Z 2 0 0 aI (U aD)) c0) (a (a f3 dI) (a aD aD))) (U (e iN iN))) (A 2 iO iO)) iK))) (F 5 (F 5 iT iT) (B 3 (d (h iV iV) (b iW iW)) (d (B 3 iY (d (h (A 2 fJ (h cX cX)) (h (b (mz 3 15 3) (my 3 15 15)) d4)) iY)) (b iZ iZ)))))) (F 34 jK jK)
lemma pH:M 124 141 13 389 91 0 8338 0 0 0 0:=K 256 (J 66 (K 46 (J 12 (J 6 (J 3 (f (c (c (c (c (c (f kQ kR) (c (f kS kT) (j kU kV))) (c (c (j kW kX) (f kY kZ)) (c (j k0 k1) (f k2 k3)))) (c (c (c (j k4 k5) (f k6 k7)) (c (j k8 k9) (f lA lB))) (c (c (j lC lD) (f lE lF)) (c (j lG lH) (f lI lJ))))) (c (c (c (f lK lL) (c (f lM lN) (j lO lP))) (c (c (j lQ lR) (f lS lT)) (c (j lU lV) (f lW lX)))) (c (c (c (j lY lZ) (f l0 l1)) (c (j l2 l3) (f l4 l5))) (c (c (j l6 l7) (f l8 l9)) (c (j mA mB) (f mC mD)))))) (c (c (c (c (f mE mF) (c (f mG mH) (j mI mJ))) (c (c (j mK mL) (f mM mN)) (c (j mO mP) (f mQ mR)))) (c (c (c (j mS mT) (f mU mV)) (c (j mW mX) (f mY mZ))) (c (c (j m0 m1) (f m2 m3)) (c (j m4 m5) (f m6 m7))))) (c (c (c (f m8 m9) (c (f nA nB) (j nC nD))) (c (c (j nE nF) (f nG nH)) (c (j nI nJ) (f nK nL)))) (c (c (c (j nM nN) (f nO nP)) (c (j nQ nR) (f nS nT))) (c (f nU nV) (c (f nW nX) (j nY nZ))))))) (N (U (V (U (b dW dW)))))) (N (U (V (U (B 3 (a d1 d1) (E 3 (a d2 d2) (h (h b0 b0) (a bD bF))))))))) (N (U (V (U (A 3 eF eF)))))) (N (U (V (U (A 6 eO eO)))))) (N (U (V (U (F 18 (F 14 eZ eZ) (F 9 f0 f0))))))) (N (U (V (U (B 30 (B 30 (B 3 (C 3 (g (a (a (a b9 (a f2 f2)) cI) (a cI cI)) (a (a (g (a e5 (e f5 f5)) (a (g (my 2 12 11) (a aE aJ)) (a f6 (a (Y 3 0 0 eI (U f7)) f6)))) gB) (a (a (d aX (b gC gC)) cJ) gB))) (g (h (h gD gD) (a bD (a (a aS gE) fZ))) (a gG gG))) (b (a (a (a (i (E 3 aT (E 3 aT (E 3 aT gH))) gJ) (b gK gK)) (b gL gL)) (b gM gM)) (b cL (b cL cL)))) (C 15 (A 7 (A 4 cM cM) (A 3 cM (F 2 (d (d (e cN cO) (a gR gR)) gT) (B 2 gT (B 2 (b cP cP) (B 2 (e cQ cQ) (D 1 cN cN))))))) (B 3 (A 6 gY gY) (d (e (h (h bD bD) (a b0 bF)) (a gZ gZ)) (a g1 g1))))) (B 15 hQ hQ))))))) (N (V (U (C 128 jL jL))))


theorem first0 : Masked.Aug Masked.firstMask 29 56 3 24 31 0 580 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact pG

theorem second1 : Masked.Aug Masked.secondMask 124 141 13 389 91 0 8338 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact pH

end CriticalTensor.GapTransfers.SeedsUpper37X67

/- # Upper unit start at deficit 37 and shift 67 -/

namespace CriticalTensor.GapTransfers

theorem upper_37_67 : Spans 141 153 291 10768 := by
  refine upper_cyclic29 (d:=37) (x:=67) (y:=79)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper37X67.second1
  exact upper_head29 (N:=29) (B:=56) (h:=3) (R:=24) (g:=31)
    (t:=10) (r:=13) (G:=604) (p:=7) (X:=13) 5 15 55
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper37X67.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper48X67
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
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@I 0
abbrev d:=@D 0
abbrev e:=@C 0
abbrev f:=@E 0
abbrev g:=@F 0
abbrev h:=@A 1
abbrev i:=@G 0
abbrev j:=@A 3
abbrev k:=@J 0
abbrev l:=@K 0
abbrev m:=@H 0
abbrev n:=@L 0
abbrev o:=@E 3
abbrev p:=@B 3
abbrev q:=@C 3
abbrev r:=@A 2

lemma s0:M 1 17 3 0 15 0 0 1 0 0 0:=P rfl
lemma s1:M 2 1 3 0 1 2 0 1 1 0 0:=Q rfl
abbrev bD:=mz 2 2 1
lemma s2:M 2 2 1 0 0 0 2 1 1 1 1:=R rfl
abbrev aU:=mr 2 2
abbrev bU:=my 2 5 3
abbrev d1:=mz 2 4 1
abbrev aV:=d d1 d1
abbrev a4:=Z 2 0 0 (U (V (U bD))) aV
abbrev d2:=f bU a4
abbrev bV:=my 3 9 6
abbrev a5:=mz 3 9 2
abbrev aW:=b bV a5
lemma s3:M 5 1 3 0 1 5 0 1 3 0 0:=Q rfl
lemma s4:M 1 2 2 0 1 0 1 1 3 1 1:=P rfl
lemma s5:M 1 2 2 0 1 0 1 1 4 1 1:=P rfl
lemma s6:M 1 2 2 0 1 0 1 1 5 1 1:=P rfl
lemma s7:M 2 1 2 0 0 2 0 1 6 1 1:=Q rfl
abbrev d3:=mz 5 5 4
abbrev aC:=mz 2 5 1
abbrev bW:=mz 2 2 2
abbrev bE:=X 0 0 0 bW (V bW)
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aI:=i bE aA
abbrev bF:=f aC aI
abbrev d4:=f aC bF
abbrev cM:=O 0 aC d4
abbrev cN:=e aI aI
abbrev hY:=b (my 5 9 5) (i aC (g cN cN))
lemma s9:M 1 3 2 0 0 0 0 1 0 17 0:=P rfl
abbrev aB:=mz 2 3 1
abbrev aN:=d aB aB
abbrev aJ:=mz 3 3 2
lemma tA:M 1 5 3 0 5 0 0 1 0 20 0:=P rfl
abbrev d5:=n (d aU bD) aN
abbrev hZ:=E 1 bU d5
lemma tB:M 1 9 3 0 9 0 0 1 0 25 0:=P rfl
abbrev h0:=g bF bF
abbrev cO:=g aI cN
abbrev h1:=i aC (i aC (i aC cO))
abbrev h2:=b (my 5 17 11) (a h0 (m aI h1))
lemma tD:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma tE:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
lemma tF:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma tG:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
lemma tH:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma tI:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
lemma tJ:M 3 2 1 0 0 0 3 1 14 0 0:=R rfl
lemma tK:M 3 2 1 0 0 0 3 1 14 0 1:=R rfl
abbrev aF:=mz 2 9 1
abbrev aX:=b (mz 3 9 3) (my 3 9 9)
abbrev d6:=mz 4 9 1
abbrev d7:=b d6 d6
abbrev d8:=mz 9 9 3
abbrev d9:=my 9 17 5
abbrev h3:=b d9 d9
abbrev eA:=b d9 h3
lemma tN:M 3 2 1 0 0 0 3 1 17 0 0:=R rfl
lemma tO:M 3 2 1 0 0 0 3 1 17 0 1:=R rfl
lemma tQ:M 5 1 3 0 1 5 0 1 20 0 0:=Q rfl
lemma tR:M 1 2 2 0 1 0 1 1 20 1 1:=P rfl
lemma tS:M 1 2 2 0 1 0 1 1 21 1 1:=P rfl
lemma tT:M 1 2 2 0 1 0 1 1 22 1 1:=P rfl
lemma tU:M 2 1 2 0 0 2 0 1 23 1 1:=Q rfl
lemma tV:M 3 1 2 0 0 3 0 1 25 0 0:=Q rfl
lemma tW:M 3 1 2 0 0 3 0 1 25 1 0:=Q rfl
lemma tY:M 2 2 1 0 0 0 2 1 28 0 0:=R rfl
lemma tZ:M 2 2 1 0 0 0 2 1 28 0 1:=R rfl
lemma t0:M 2 2 1 0 0 0 2 1 30 0 0:=R rfl
lemma t1:M 2 2 1 0 0 0 2 1 30 0 1:=R rfl
lemma t2:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma t3:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
abbrev aY:=my 2 6 3
abbrev bX:=my 2 4 2
abbrev h4:=d bX bX
abbrev aO:=a h4 aI
abbrev aL:=f aF aO
abbrev cP:=e aO aO
abbrev eB:=e aO cP
abbrev eC:=O 0 aF (f aF (f aF eB))
abbrev h5:=m aO eC
abbrev h6:=m (e aL aL) h5
abbrev h7:=b (my 9 17 11) h6
abbrev eD:=my 3 4 3
abbrev h8:=b eD eD
abbrev h9:=Z 3 0 0 (V (U h8)) (V (U h8))
abbrev iA:=a h9 h9
abbrev iB:=e iA iA
abbrev iC:=my 2 8 5
abbrev bG:=Z 2 0 0 (U (V (U bD))) bE
abbrev aP:=i aU bG
abbrev a6:=mz 3 3 1
abbrev cQ:=mz 3 3 3
abbrev aZ:=b cQ (X 0 0 0 (V cQ) cQ)
abbrev aQ:=Z 6 0 0 (U (V (U a6))) aZ
abbrev iD:=g aQ aQ
lemma t6:M 1 15 3 0 15 0 0 1 0 34 0:=P rfl
abbrev iE:=mz 3 15 2
lemma t7:M 1 7 3 0 7 0 0 1 0 49 0:=P rfl
abbrev iF:=mz 3 7 2
lemma t8:M 1 4 3 0 4 0 0 1 0 56 0:=P rfl
abbrev iG:=mz 3 4 2
lemma t9:M 1 2 3 0 2 0 0 1 0 60 0:=P rfl
abbrev iH:=my 2 3 1
lemma uA:M 3 1 3 0 1 4 0 1 0 62 0:=Q rfl
lemma uB:M 3 1 3 0 1 4 0 1 0 63 0:=Q rfl
lemma uC:M 3 1 3 0 1 4 0 1 0 64 0:=Q rfl
lemma uD:M 3 1 3 0 1 4 0 1 0 65 0:=Q rfl
lemma uE:M 3 1 3 0 1 4 0 1 0 66 0:=Q rfl
lemma uF:M 3 1 3 0 0 4 1 1 0 67 0:=Q rfl
abbrev eE:=my 3 34 23
abbrev eF:=mz 2 17 1
abbrev cR:=my 2 8 4
abbrev bY:=a (d cR cR) aO
abbrev cS:=f eF bY
abbrev bH:=b (mz 3 5 3) (my 3 5 5)
abbrev a0:=g aA aA
abbrev aG:=a a0 a0
abbrev aD:=m aA aG
abbrev a1:=a (m aA bH) aD
abbrev aH:=mr 2 3
abbrev aE:=O 0 aB aA
abbrev bI:=i aH aE
abbrev aM:=m aA a0
abbrev eG:=i aB aM
abbrev eH:=i aB eG
abbrev bJ:=i aB eH
abbrev eI:=h aG (a bI bH)
abbrev eJ:=b (mz 3 6 3) (my 3 6 6)
abbrev iI:=m aA eJ
abbrev eK:=a bJ bJ
abbrev eL:=a (a aG iI) eK
abbrev eM:=my 5 34 11
abbrev eN:=my 8 34 11
abbrev eO:=mz 2 8 1
abbrev cT:=d eO eO
abbrev cU:=Z 1 0 1 aV (U d5)
abbrev a7:=d aC aC
abbrev eP:=n aV a7
abbrev bK:=Z 2 0 0 cT (U eP)
abbrev eQ:=a (Z 1 0 1 cT (U cU)) bK
lemma uN:M 1 3 3 0 4 1 0 1 34 0 0:=P rfl
lemma uO:M 1 3 3 0 4 1 0 1 35 0 0:=P rfl
lemma uP:M 1 3 3 0 4 0 1 1 36 0 0:=P rfl
lemma uQ:M 1 3 3 0 4 0 1 1 37 0 0:=P rfl
lemma uR:M 1 3 3 0 4 1 0 1 38 0 0:=P rfl
lemma uS:M 1 3 3 0 4 0 1 1 39 0 0:=P rfl
lemma uT:M 1 3 3 0 4 1 0 1 40 0 0:=P rfl
lemma uU:M 1 3 3 0 4 0 1 1 41 0 0:=P rfl
lemma uV:M 1 3 3 0 4 1 0 1 42 0 0:=P rfl
lemma uW:M 1 3 3 0 4 1 0 1 43 0 0:=P rfl
lemma uX:M 1 3 3 0 4 0 1 1 44 0 0:=P rfl
lemma uY:M 1 3 3 0 4 1 0 1 45 0 0:=P rfl
lemma uZ:M 1 3 3 0 4 0 1 1 46 0 0:=P rfl
lemma u0:M 1 3 3 0 4 1 0 1 47 0 0:=P rfl
lemma u1:M 1 3 3 0 4 0 1 1 48 0 0:=P rfl
lemma u2:M 1 3 3 0 4 1 0 1 49 0 0:=P rfl
lemma u3:M 1 3 3 0 4 0 1 1 50 0 0:=P rfl
lemma u4:M 1 3 3 0 4 1 0 1 51 0 0:=P rfl
lemma u5:M 1 3 3 0 4 1 0 1 52 0 0:=P rfl
lemma u6:M 1 3 3 0 4 0 1 1 53 0 0:=P rfl
lemma u7:M 1 3 3 0 4 1 0 1 54 0 0:=P rfl
lemma u8:M 1 3 3 0 4 0 1 1 55 0 0:=P rfl
lemma u9:M 1 3 3 0 4 1 0 1 56 0 0:=P rfl
lemma vA:M 1 3 3 0 4 0 1 1 57 0 0:=P rfl
lemma vB:M 1 3 3 0 4 1 0 1 58 0 0:=P rfl
lemma vC:M 1 3 3 0 4 0 1 1 59 0 0:=P rfl
lemma vD:M 1 3 3 0 4 1 0 1 60 0 0:=P rfl
lemma vE:M 1 3 3 0 4 1 0 1 61 0 0:=P rfl
lemma vF:M 1 3 3 0 4 0 1 1 62 0 0:=P rfl
lemma vG:M 1 3 3 0 4 1 0 1 63 0 0:=P rfl
lemma vH:M 1 3 3 0 4 0 1 1 64 0 0:=P rfl
lemma vI:M 1 3 3 0 4 1 0 1 65 0 0:=P rfl
lemma vJ:M 1 3 3 0 4 0 1 1 66 0 0:=P rfl
lemma vK:M 1 3 3 0 4 1 0 1 67 0 0:=P rfl
lemma vL:M 1 3 3 0 4 0 1 1 68 0 0:=P rfl
abbrev iJ:=my 2 10 10
abbrev eR:=f iJ (f (mz 2 10 2) aD)
abbrev iK:=i aC eR
abbrev iL:=a cO cO
abbrev iM:=b (my 5 35 18) (a iK (a iL iL))
abbrev eS:=Z 2 0 0 bE (U bE)
abbrev a8:=e eS eS
abbrev a9:=mr 2 4
abbrev bZ:=Z 1 0 0 (V (U bG)) (V (U bG))
abbrev iN:=O 0 a9 bZ
abbrev iO:=n bE aN
abbrev eT:=a iN (e iO iO)
abbrev iP:=h (a a8 a8) eT
abbrev eU:=mz 2 10 1
abbrev a2:=d eU eU
abbrev iQ:=a a4 a2
abbrev iR:=mz 4 20 2
abbrev iS:=a (d iQ iQ) (b iR iR)
abbrev b0:=a aM aM
abbrev iT:=a b0 b0
abbrev bA:=mr 2 5
abbrev cV:=Z 1 0 1 aV (U (d bA aC))
abbrev bL:=d aF aF
abbrev iU:=my 4 17 0
abbrev iV:=my 2 9 0
abbrev eV:=d iV iV
abbrev eW:=a aO eV
abbrev eX:=my 3 4 2
abbrev cW:=my 2 4 3
abbrev iW:=D 1 eX (D 1 cW aP)
abbrev eY:=my 3 5 3
abbrev eZ:=Z 3 0 0 (V (U aE)) (U (V (U aE)))
abbrev e0:=i aJ eZ
abbrev iX:=f eY e0
abbrev e1:=m aA b0
abbrev iY:=mz 6 14 3
abbrev iZ:=e (h iB (g (i iW (d d2 d2)) (g iX iX))) (b (my 9 17 9) (m aO (i aF (e e1 (b iY iY)))))
abbrev cX:=my 3 17 12
abbrev i0:=b cX cX
abbrev cY:=d i0 i0
abbrev i1:=mr 2 9
abbrev i2:=a aQ aQ
abbrev b1:=d a5 (b a5 a5)
abbrev i3:=a i2 b1
abbrev i4:=f (h (r aG (E 2 aF (D 1 i1 i1))) eI) (a i3 i3)
abbrev vT:=I 10 (J 5 (I 2 (c (J 1 (I 1 (I 1 s0 (k (k (J 1 s1 (K 1 (N (V (U bD))) (K 1 s2 (N (V (U aU)))))) (N (V d2))) (N (V aW)))) (k (k (J 1 s3 (K 1 (N (U (V (U bU)))) (I 1 s4 (I 1 s5 (I 1 s6 (J 1 s7 (N (U aU)))))))) (N (U (V (U (X 5 0 0 d3 (V cM))))))) (N (V (U hY))))) (c (k (J 1 (l (c s9 (N (V aN))) (N (U (V (U aJ))))) (I 1 tA (N (V hZ)))) (c tB (N (V aW)))) (N (V (U h2))))) (k (k (k (k (l (c (l tD tE) (c (l tF tG) (c (l tH tI) (l tJ tK)))) (N (U (V (U aF))))) (N (U (V aX)))) (N (U (V (U (b d6 d7)))))) (N (U (V (U (b d8 (b d8 d8))))))) (N (V (U eA))))) (J 1 (k (k (c (I 1 (l (k (l tN tO) (N (U (V (mz 2 3 2))))) (N (V (U aJ)))) (J 1 tQ (K 1 (N (U (V (U bU)))) (I 1 tR (I 1 tS (I 1 tT (J 1 tU (N (U aU))))))))) (k (c (l (k tV tW) (N (U (V (U (my 2 3 3)))))) (l (c (l tY tZ) (c (l t0 t1) (l t2 t3))) (N (U (V (U aY)))))) (N (U (V a5))))) (N (U (V (U h2))))) (N (U (V (U h7))))) (N (V (U (g (h iB (O 0 (D 1 (mz 3 8 2) (E 1 iC (n aP aV))) (g iD iD))) h7)))))) (I 2 (I 3 (c (k (c t6 (N (V (b iE iE)))) (k (c t7 (N (V (b iF iF)))) (k (c t8 (N (V (b iG iG)))) (k (c t9 (N (d iH iH))) (k uA (k uB (k uC (k uD (k uE uF))))))))) (N (V (U (f eE (d eE (a (d (mz 3 17 2) cS) (d (my 3 17 11) a1)))))))) (N (V (U (e (d (h (a (h bI bI) bJ) eI) eL) (b eM (b eM eM))))))) (N (V (U (C 2 (b eN (b eN eN)) (e (B 2 (my 4 34 22) (D 1 eQ eQ)) (f eE (d eL eL))))))))) (J 5 (J 2 (J 3 (k (c (c (c (c uN (c uO uP)) (c uQ (c uR (c uS (c uT uU))))) (c (c uV (c uW uX)) (c (c uY uZ) (c u0 (c u1 (c u2 u3)))))) (c (c (c u4 (c u5 u6)) (c (c u7 u8) (c u9 (c vA (c vB vC))))) (c (c vD (c vE vF)) (c (c vG vH) (c vI (c vJ (c vK vL))))))) (N (U (V (U iM))))) (N (U (V (U (e (p (mz 4 35 3) (r iP (h eT eT))) iM)))))) (N (U (V (U (C 2 (b (my 8 35 18) (e iS iS)) (E 2 (d (my 3 35 18) (a (i aB aD) iT)) (B 2 (my 6 35 10) (f (h (h cT cU) (a cV bL)) (a (b iU iU) (d eW eW))))))))))) (N (U (V (U (F 3 (F 1 iZ iZ) (e (q (a cY cY) i4) (a eA eA))))))))
lemma vU:M 1 3 3 0 4 1 0 1 69 0 0:=P rfl
lemma vV:M 1 3 3 0 4 1 0 1 70 0 0:=P rfl
lemma vW:M 1 3 3 0 4 0 1 1 71 0 0:=P rfl
lemma vX:M 1 3 3 0 4 1 0 1 72 0 0:=P rfl
lemma vY:M 1 3 3 0 4 1 0 1 73 0 0:=P rfl
lemma vZ:M 1 3 3 0 4 0 1 1 74 0 0:=P rfl
lemma v0:M 1 3 3 0 4 1 0 1 75 0 0:=P rfl
lemma v1:M 1 3 3 0 4 0 1 1 76 0 0:=P rfl
lemma v2:M 1 3 3 0 4 1 0 1 77 0 0:=P rfl
lemma v3:M 1 3 3 0 4 1 0 1 78 0 0:=P rfl
lemma v4:M 1 3 3 0 4 0 1 1 79 0 0:=P rfl
lemma v5:M 1 3 3 0 4 1 0 1 80 0 0:=P rfl
lemma v6:M 1 3 3 0 4 0 1 1 81 0 0:=P rfl
lemma v7:M 1 3 3 0 4 1 0 1 82 0 0:=P rfl
lemma v8:M 1 3 3 0 4 0 1 1 83 0 0:=P rfl
lemma v9:M 1 3 3 0 4 1 0 1 84 0 0:=P rfl
lemma wA:M 1 3 3 0 4 0 1 1 85 0 0:=P rfl
lemma wB:M 1 3 3 0 4 1 0 1 86 0 0:=P rfl
lemma wC:M 1 3 3 0 4 1 0 1 87 0 0:=P rfl
lemma wD:M 1 3 3 0 4 0 1 1 88 0 0:=P rfl
lemma wE:M 1 3 3 0 4 1 0 1 89 0 0:=P rfl
lemma wF:M 1 3 3 0 4 0 1 1 90 0 0:=P rfl
lemma wG:M 1 3 3 0 4 1 0 1 91 0 0:=P rfl
lemma wH:M 1 3 3 0 4 0 1 1 92 0 0:=P rfl
lemma wI:M 1 3 3 0 4 1 0 1 93 0 0:=P rfl
lemma wJ:M 1 3 3 0 4 0 1 1 94 0 0:=P rfl
lemma wK:M 1 3 3 0 4 1 0 1 95 0 0:=P rfl
lemma wL:M 1 3 3 0 4 1 0 1 96 0 0:=P rfl
lemma wM:M 1 3 3 0 4 0 1 1 97 0 0:=P rfl
lemma wN:M 1 3 3 0 4 1 0 1 98 0 0:=P rfl
lemma wO:M 1 3 3 0 4 0 1 1 99 0 0:=P rfl
lemma wP:M 1 3 3 0 4 1 0 1 100 0 0:=P rfl
lemma wQ:M 1 3 3 0 4 0 1 1 101 0 0:=P rfl
lemma wR:M 1 3 3 0 4 1 0 1 102 0 0:=P rfl
lemma wS:M 1 3 3 0 4 0 1 1 103 0 0:=P rfl
lemma wT:M 1 3 3 0 4 1 0 1 104 0 0:=P rfl
lemma wU:M 1 3 3 0 4 1 0 1 105 0 0:=P rfl
lemma wV:M 1 3 3 0 4 0 1 1 106 0 0:=P rfl
lemma wW:M 1 3 3 0 4 1 0 1 107 0 0:=P rfl
lemma wX:M 1 3 3 0 4 1 0 1 108 0 0:=P rfl
lemma wY:M 1 3 3 0 4 0 1 1 109 0 0:=P rfl
lemma wZ:M 1 3 3 0 4 1 0 1 110 0 0:=P rfl
lemma w0:M 1 3 3 0 4 0 1 1 111 0 0:=P rfl
lemma w1:M 1 3 3 0 4 1 0 1 112 0 0:=P rfl
lemma w2:M 1 3 3 0 4 1 0 1 113 0 0:=P rfl
lemma w3:M 1 3 3 0 4 0 1 1 114 0 0:=P rfl
lemma w4:M 1 3 3 0 4 1 0 1 115 0 0:=P rfl
lemma w5:M 1 3 3 0 4 0 1 1 116 0 0:=P rfl
lemma w6:M 1 3 3 0 4 1 0 1 117 0 0:=P rfl
lemma w7:M 1 3 3 0 4 0 1 1 118 0 0:=P rfl
lemma w8:M 1 3 3 0 4 1 0 1 119 0 0:=P rfl
lemma w9:M 1 3 3 0 4 0 1 1 120 0 0:=P rfl
lemma xA:M 1 3 3 0 4 1 0 1 121 0 0:=P rfl
lemma xB:M 1 3 3 0 4 1 0 1 122 0 0:=P rfl
lemma xC:M 1 3 3 0 4 0 1 1 123 0 0:=P rfl
lemma xD:M 1 3 3 0 4 1 0 1 124 0 0:=P rfl
lemma xE:M 1 3 3 0 4 0 1 1 125 0 0:=P rfl
lemma xF:M 1 3 3 0 4 1 0 1 126 0 0:=P rfl
lemma xG:M 1 3 3 0 4 0 1 1 127 0 0:=P rfl
lemma xH:M 1 3 3 0 4 1 0 1 128 0 0:=P rfl
lemma xI:M 1 3 3 0 4 0 1 1 129 0 0:=P rfl
lemma xJ:M 1 3 3 0 4 1 0 1 130 0 0:=P rfl
lemma xK:M 1 3 3 0 4 1 0 1 131 0 0:=P rfl
lemma xL:M 1 3 3 0 4 0 1 1 132 0 0:=P rfl
lemma xM:M 1 3 3 0 4 1 0 1 133 0 0:=P rfl
lemma xN:M 1 3 3 0 4 0 1 1 134 0 0:=P rfl
lemma xO:M 1 3 3 0 4 1 0 1 135 0 0:=P rfl
lemma xP:M 1 3 3 0 4 1 0 1 136 0 0:=P rfl
lemma xQ:M 1 3 3 0 4 1 0 1 137 0 0:=P rfl
lemma xR:M 1 3 3 0 4 0 1 1 138 0 0:=P rfl
abbrev i5:=a aG aX
abbrev bM:=O 0 aH aA
abbrev i6:=a aE aE
abbrev b2:=a bM i6
abbrev i7:=b (mz 3 17 3) (my 3 17 17)
abbrev i8:=h (h i5 (a b2 aX)) (h i7 (a b2 bJ))
abbrev cZ:=mz 3 5 2
abbrev i9:=n aQ (d cZ (b cZ cZ))
abbrev jA:=n i9 i9
abbrev jB:=b a6 a6
abbrev c0:=Z 6 0 0 (V (U jB)) (V (U jB))
abbrev jC:=mz 4 17 1
abbrev e2:=mz 4 4 1
abbrev e3:=b e2 e2
abbrev jD:=my 2 17 2
abbrev jE:=my 2 6 0
abbrev b3:=mz 2 6 1
abbrev b4:=d b3 b3
abbrev e4:=Z 2 0 0 (U (V (U bD))) b4
abbrev b5:=n aN aN
abbrev aR:=a aN b5
abbrev c1:=d a9 bX
abbrev jF:=n c1 (d d1 bX)
abbrev jG:=mz 5 9 2
abbrev jH:=mz 5 18 2
abbrev jI:=a (a (f jF iI) (b jG jG)) (b jH jH)
abbrev jJ:=p (my 9 70 29) (C 2 (a (h (b jC jC) (a (h e3 (f bA bF)) d7)) (d (a (d jD jD) (a (a aA (d jE jE)) eV)) (a (a e4 a2) (a aR aR)))) (h jI jI))
abbrev jK:=i bX (d e4 e4)
abbrev jL:=mz 4 19 2
abbrev jM:=a (a jK jK) (b jL jL)
abbrev jN:=mz 2 34 1
abbrev jO:=f cR cT
abbrev c2:=i (my 2 3 2) jO
abbrev jP:=a c2 c2
abbrev e5:=q (C 2 (b (my 4 70 37) (a jM jM)) (D 2 (a (f (my 2 34 17) (d jN jN)) (a jP jP)) i8)) jJ
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma xY:M 1 33 3 0 33 0 0 1 0 68 0:=P rfl
lemma x1:M 1 3 3 0 3 0 0 1 0 101 0:=P rfl
abbrev jQ:=X 3 0 0 aJ (V aJ)
lemma x2:M 1 3 3 0 3 0 0 1 0 104 0:=P rfl
lemma x3:M 1 3 2 0 0 0 0 1 0 107 0:=P rfl
lemma x4:M 1 9 3 0 9 0 0 1 0 110 0:=P rfl
lemma x5:M 1 18 3 0 18 0 0 1 0 119 0:=P rfl
abbrev jR:=my 3 18 12
abbrev jS:=d aJ aE
abbrev b6:=my 3 9 3
abbrev e6:=b (mz 3 9 1) b6
abbrev b7:=a aL aL
abbrev e7:=my 3 9 7
abbrev jT:=d e7 (d (my 3 9 5) (i aB aG))
abbrev jU:=e cP cP
abbrev jV:=X 36 0 0 (V (mz 9 9 5)) (O 0 aF jU)
abbrev e8:=e bY bY
abbrev e9:=my 3 35 23
abbrev jW:=b e9 e9
abbrev jX:=d a1 a1
abbrev bN:=E 2 aH (D 1 aH aH)
abbrev b8:=G 3 aB bN
abbrev fA:=H 3 aA b8
abbrev fB:=j aE fA
abbrev jY:=q (d jW jW) (o e9 (j jX (d (a fB bJ) eK)))
abbrev jZ:=my 3 17 14
abbrev j0:=b jZ jZ
abbrev j1:=d j0 j0
abbrev j2:=my 3 5 2
abbrev j3:=b j2 j2
abbrev fC:=d j3 j3
abbrev j4:=C 1 (e j1 j1) (e (B 1 (mz 4 17 3) iP) (a (g fC fC) (f bJ b1)))
abbrev j5:=a aG aG
abbrev bO:=m aA j5
abbrev fD:=my 6 35 12
abbrev c3:=O 0 aE aZ
abbrev fE:=mz 5 5 2
abbrev fF:=i bG (X 6 0 0 (V a6) a6)
abbrev j6:=b fE (O 0 (m (b bW bW) aA) fF)
abbrev j7:=O 0 c3 j6
abbrev j8:=d b6 (b b6 b6)
abbrev j9:=d aL j8
abbrev fG:=f aY b4
abbrev kA:=a (i iW (d fG fG)) (d c2 c2)
abbrev c4:=f aF aL
abbrev kB:=b (mz 4 9 3) c4
abbrev fH:=my 5 9 3
abbrev fI:=b fH (b fH fH)
abbrev kC:=r (g (b (mz 6 17 3) (e bY e8)) (e (d cS cS) (a (f (a bZ bZ) j7) (f aL j9)))) (e (C 1 kA kA) (a jV (g kB fI)))
abbrev kD:=a i7 eK
abbrev kE:=d kD kD
abbrev kF:=my 4 10 3
abbrev fJ:=mr 4 10
abbrev b9:=i aB aE
abbrev fK:=f cW b9
abbrev kG:=mz 4 5 1
abbrev fL:=mz 5 17 2
abbrev kH:=f a5 (d aW aW)
abbrev kI:=mz 6 10 2
abbrev kJ:=m (g (m bI e3) (i aC h0)) (e aD (b kI kI))
abbrev kK:=mz 18 18 7
abbrev c5:=my 2 35 20
abbrev fM:=mz 2 18 1
abbrev kL:=my 11 35 15
abbrev kM:=my 2 35 15
abbrev bB:=i aB b9
abbrev kN:=a (a (f aH aN) bB) aX
abbrev fN:=a aP a7
abbrev kO:=a iN (b (my 4 5 5) (mz 4 5 4))
abbrev kP:=j (C 1 kN kN) (q (a aR bL) (h (C 1 fN fN) kO))
abbrev kQ:=my 9 35 15
abbrev kR:=e (E 5 (d kM kM) kP) (b kQ kQ)
abbrev kS:=my 3 35 15
abbrev kT:=C 5 (b kS kS) kP
abbrev kU:=my 4 7 0
abbrev kV:=my 2 5 0
abbrev c6:=a aI (d kV kV)
abbrev kW:=a (b kU kU) (d c6 c6)
abbrev kX:=e (e kW kW) h6
abbrev kY:=n aN aV
abbrev kZ:=f (my 2 7 5) kY
abbrev k0:=b e7 e7
abbrev fO:=b bV aW
abbrev fP:=b (mz 6 9 3) eB
abbrev k1:=a (g (F 1 (d kZ kZ) (O 0 (f bA a7) j6)) (g (d k0 k0) hY)) (f (a fO fO) (a fP fP))
abbrev k2:=my 2 35 28
abbrev c7:=n aR aR
abbrev fQ:=my 10 35 12
abbrev k3:=d (my 3 18 15) (d (my 3 18 9) bO)
abbrev k4:=mz 6 18 3
abbrev k5:=e bO (b k4 k4)
abbrev k6:=b (my 9 18 9) k5
abbrev k7:=d (my 2 9 7) eP
abbrev k8:=H 3 aA bN
abbrev k9:=H 3 aA k8
abbrev lA:=H 3 aA k9
abbrev fR:=mz 9 9 4
abbrev yT:=J 43 (I 20 vT (J 10 (J 5 (J 3 (J 2 (c (c (c (c (c vU (c vV vW)) (c vX (c vY (c vZ (c v0 v1))))) (c (c v2 (c v3 v4)) (c (c v5 v6) (c v7 (c v8 (c v9 wA)))))) (c (c (c wB (c wC wD)) (c (c wE wF) (c wG (c wH (c wI wJ))))) (c (c wK (c wL wM)) (c (c wN wO) (c wP (c wQ (c wR wS))))))) (c (c (c (c wT (c wU wV)) (c wW (c wX (c wY (c wZ w0))))) (c (c w1 (c w2 w3)) (c (c w4 w5) (c w6 (c w7 (c w8 w9)))))) (c (c (c xA (c xB xC)) (c (c xD xE) (c xF (c xG (c xH xI))))) (c (c xJ (c xK xL)) (c (c xM xN) (c xO (c xP (c xQ xR)))))))) (N (U (V (U (f i8 (a (a (n i2 b1) jA) (a (n (n aQ c0) b1) jA)))))))) (N (U (V (U jJ))))) (N (U (V (U e5))))) (N (U (V (U (C 5 e5 e5))))))) (I 25 (I 8 (I 5 (I 3 (I 2 (k (c xY (N (V (b (my 3 33 22) (mz 3 33 2))))) (k (k (k (c x1 (N jQ)) (k (c x2 (N jQ)) (l (c x3 (N (V aN))) (N (U (V (U aJ))))))) (c x4 (N (V aW)))) (c x5 (N (V (b jR (mz 3 18 2))))))) (N (V (U (d (E 2 (my 2 69 45) (h eQ (h bK (n (n aP a7) bL)))) (a (a (a (Z 1 0 0 (V (U jS)) (U (V (U jS)))) (d b6 e6)) (b jR b7)) (b (my 3 36 24) (a b7 b7)))))))) (N (V (U (j (a (g (e jT jT) jV) (b (mz 9 17 5) (f eF (e e8 e8)))) jY))))) (N (V (U (j (F 1 j4 j4) (q (f (a (a eH aX) bO) (b fD (b fD fD))) jY)))))) (N (V (U (F 4 (C 2 kC kC) (C 2 (C 2 (e kE kE) (e (a (r (i (Z 3 0 0 (V (U aE)) (V (U aE))) (X 12 0 0 (V e2) e3)) (B 2 kF (B 1 fJ fJ))) (b (my 4 18 6) (a (m fK (b kG kG)) d7))) (a (b fL (b fL fL)) (a kH kH)))) (B 2 (my 18 35 15) (m (F 1 kJ kJ) (b kK kK))))))))) (N (U (V (U (F 5 (B 20 (my 35 69 42) (H 15 (C 5 (e (f c5 (f c5 (f c5 (f c5 (a bK (d fM fM)))))) (b kL kL)) kR) (F 10 kR (C 5 kT kT)))) (F 3 (F 2 (b (my 17 34 14) (g kX kX)) (C 1 k1 k1)) (F 3 (e (b (my 7 35 22) (f k2 (a (e a1 a1) (e c7 (e c7 c7))))) (b fQ (b fQ fQ))) (F 3 (e (e k3 k3) k6) (e (a (F 3 (d k7 k7) (f lA fO)) (b fR (b fR fR))) k6))))))))))
lemma yU:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
lemma yV:M 1 3 3 0 3 0 0 1 0 0 5:=P rfl
abbrev lB:=my 5 17 12
abbrev lC:=g a8 a8
abbrev cA:=mz 4 4 3
abbrev lD:=b cA cA
abbrev cB:=my 2 9 6
abbrev fS:=e aR aR
abbrev lE:=f cB fS
abbrev lF:=a (i (B 1 (my 4 5 3) (E 1 bU hZ)) (X 5 0 0 cM (V cM))) (b lE lE)
abbrev lG:=my 8 9 4
abbrev lH:=g b9 b9
abbrev fT:=mr 2 6
abbrev c8:=E 2 fT (D 1 fT fT)
abbrev lI:=o b3 c8
abbrev lJ:=mz 9 17 4
abbrev fU:=m aA (b (mz 3 7 3) (my 3 7 7))
abbrev lK:=d fU fU
abbrev lL:=g (e lK lK) (O 0 j8 fP)
abbrev fV:=Z 2 0 0 aV (U aV)
abbrev cC:=a fV eP
abbrev lM:=e cC cC
abbrev lN:=my 6 8 0
abbrev lO:=C 1 (e lM lM) (e (a (D 1 iC jF) e6) (a (b lN lN) eB))
abbrev lP:=e cY cY
abbrev lQ:=d cX (b cX (a aG fU))
abbrev lR:=d eO cR
abbrev c9:=my 2 18 9
abbrev lS:=a (Z 1 0 0 lR (U lR)) (d fM c9)
abbrev lT:=d lS lS
abbrev lU:=e lT lT
abbrev lV:=my 7 9 3
abbrev lW:=my 6 8 1
abbrev lX:=g (g eH (b lW lW)) eC
abbrev dA:=a (n bE a7) a2
abbrev lY:=d dA dA
abbrev cD:=b (mz 3 8 3) (my 3 8 8)
abbrev lZ:=i aH aG
abbrev l0:=my 8 9 3
abbrev l1:=f cB aW
abbrev l2:=mz 9 11 3
abbrev l3:=q (C 2 (b (my 4 34 19) (a lY lY)) (D 2 (f (my 2 34 19) (a dA dA)) (h (h cD lZ) (h cD b2)))) (p (my 9 34 15) (a (H 3 (b l0 l0) (q l1 (o cB (j a8 (G 2 a9 (C 1 aP aP)))))) (m (f cB (f cB l1)) (b l2 l2))))
abbrev dB:=f eF cS
abbrev l4:=a dB dB
abbrev l5:=mz 4 7 1
abbrev l6:=i aP (b l5 l5)
abbrev fW:=E 2 (my 4 69 33) (r (b l4 l4) (r (b dB dB) (r (b c4 c4) (D 1 l6 l6))))
abbrev dC:=my 2 10 5
abbrev l7:=a (m a4 (b fE fE)) (f dC (b (my 4 10 10) (mz 4 10 4)))
abbrev l8:=a bK c7
abbrev l9:=b eY eY
abbrev mA:=d l9 l9
abbrev fX:=b aJ aJ
abbrev mB:=Y 3 0 0 (U (V aJ)) (U fX)
abbrev dD:=my 3 6 3
abbrev mC:=h (g mA mA) (m (i bM mB) (f dD (d aM aM)))
abbrev mD:=o aY c8
abbrev mE:=C 7 (D 2 fW fW) (D 5 fW (D 5 (a (a l7 l7) (f k2 (d l8 l8))) (j (h mC mC) (o (my 3 35 24) (j jX (p (mz 4 18 3) (j (b (mz 4 8 3) (my 4 8 6)) (j (X 4 0 0 (V cA) cA) mD))))))))
abbrev mF:=i bA cO
abbrev mG:=a (h mF mF) (a eR eR)
abbrev mH:=a (O 0 (Z 6 0 0 (U (V (U a6))) c0) (b (mz 5 5 3) (O 0 aC cN))) j9
abbrev mI:=a mH mH
abbrev mJ:=my 2 6 6
abbrev mK:=a (f (my 2 8 6) (a fK fK)) (m bB (f mJ (f mJ aM)))
abbrev fY:=mz 2 20 1
abbrev dE:=my 2 20 10
abbrev mL:=h (a mK mK) (f (h (a fV aR) (n fN bL)) (a (b (mz 3 15 1) (my 3 15 5)) (d (my 2 20 15) (d fY dE))))
abbrev fZ:=r (d (r mG mG) (a mI mI)) (D 2 (my 5 69 35) (B 1 mL mL))
abbrev f0:=D 6 fZ fZ
abbrev mM:=C 24 (E 12 fZ f0) (C 12 f0 f0)
abbrev f1:=a (h fV cV) cC
abbrev mN:=b (my 4 68 34) (mz 4 68 2)
abbrev f2:=a b4 aR
abbrev mO:=f (my 2 15 9) f2
abbrev dF:=d mO mO
abbrev f3:=my 3 15 11
abbrev mP:=i aB i6
abbrev f4:=a b8 b9
abbrev mQ:=my 2 3 0
abbrev cE:=a aA (d mQ mQ)
abbrev f5:=d cE cE
abbrev f6:=m cP h5
abbrev mR:=a (F 3 (e dF dF) (q dF (o f3 (D 3 f3 (p f3 (j mP f4)))))) (g (e dF (a (b (mz 4 6 1) f5) (d aL (b bV bV)))) (b (my 9 15 9) f6))
abbrev mS:=d f2 f2
abbrev f7:=g f6 f6
abbrev dG:=my 3 15 9
abbrev mT:=Z 2 1 1 (V (U bM)) (V (U bM))
abbrev mU:=mz 3 6 2
abbrev mV:=b dG dG
abbrev f8:=d mV mV
abbrev f9:=my 9 15 6
abbrev mW:=b f9 (b f9 f9)
abbrev mX:=mz 3 7 1
abbrev mY:=a (b mX mX) jO
abbrev mZ:=Z 0 0 3 (V (U aE)) (V (U bN))
abbrev m0:=q (d mY mY) (o dG (a (G 3 (b eX eX) (O 3 a0 mZ)) (d aG aG)))
abbrev m1:=F 3 (e f8 f8) m0
abbrev gA:=d bK bK
abbrev m2:=a gA gA
abbrev m3:=f (my 2 34 29) m2
abbrev gB:=my 3 68 44
abbrev gC:=h aG (a bI bB)
abbrev m4:=mz 4 9 2
abbrev gD:=my 3 69 44
abbrev m5:=A 4 (D 3 (a m3 m3) (o gB (o gB (D 3 gB (h (h gC gC) (a eI a1)))))) (D 3 (E 1 (my 2 69 58) (h m2 (h gA (a kO (b m4 m4))))) (o gD (o gD (D 3 gD (r (a gC a1) (r a1 (h b2 b2)))))))
abbrev m6:=D 7 m5 m5
abbrev zX:=I 91 (I 42 (J 22 (J 11 (I 5 (I 3 (I 2 (k (c (J 1 (k (l (k (c yU (N (V bW))) (N (U (V bD)))) (c yV (N (V aJ)))) (N (X 5 0 0 d3 (V d3)))) (N (V (f (d (ml 2 9 1 9 0 0) (my 2 9 4)) (a a0 bH))))) (N (V (b lB lB)))) (N (V (f (my 4 17 8) (a (b lC lC) (m (b a8 a8) (Z 4 0 0 (U (V (U cA))) (V (d lD lD))))))))) (N (V (h lF lF)))) (N (V (U (b (a (H 3 (b lG lG) (q aW (F 3 lH (o aY lI)))) (b lJ lJ)) (a lL lL)))))) (N (V (U (p (h lO lO) (q (a lP lP) (q (a lQ lQ) i4))))))) (N (V (U (X 551 1 10 (F 1 (e lU lU) (g (g (H 1 (e fS fS) (g cU (b lV lV))) h3) (g lX lX))) (V (C 5 l3 l3))))))) (N (V (U (C 11 mE mE))))) (N (V (U mM)))) (N (V (U (C 42 (C 28 (A 12 (B 6 (C 2 (e (D 1 (my 2 68 51) (a f1 (n cC cC))) mN) (C 2 mN (D 2 (d (mz 2 68 1) (my 2 68 34)) (h f1 f1)))) (j mR mR)) (B 12 (a (m (e (f (a cE eV) (b (mz 5 15 1) (my 5 15 3))) (e mS mS)) f7) (a f7 f7)) (A 6 (j (g (e (o dG (h (r mB mT) (i bM (d (my 3 6 4) (b mU mU))))) f8) mW) m1) (j m1 (g m0 mW))))) (C 14 m6 m6)) mM))))
lemma CN:M 139 137 8 260 61 0 8748 1 0 0 0:=K 177 yT zX
lemma zY:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma zZ:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma z0:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma z1:M 2 2 1 0 0 0 2 0 3 0 0:=R rfl
lemma z2:M 2 2 1 0 0 0 2 0 3 0 1:=R rfl
lemma z3:M 3 1 2 0 0 3 0 0 5 0 0:=Q rfl
lemma z4:M 3 1 2 0 0 3 0 0 5 1 0:=Q rfl
lemma z5:M 3 2 1 0 0 0 3 0 8 0 0:=R rfl
lemma z6:M 3 2 1 0 0 0 3 0 8 0 1:=R rfl
lemma z7:M 2 2 1 0 0 0 2 0 11 0 0:=R rfl
lemma z8:M 2 2 1 0 0 0 2 0 11 0 1:=R rfl
lemma z9:M 2 2 1 0 0 0 2 0 13 0 0:=R rfl
lemma Aa:M 2 2 1 0 0 0 2 0 13 0 1:=R rfl
lemma Ab:M 2 1 2 0 0 2 0 0 15 0 0:=Q rfl
lemma Ac:M 2 1 2 0 0 2 0 0 15 1 0:=Q rfl
lemma Ad:M 2 2 1 0 0 0 2 0 17 0 0:=R rfl
lemma Ae:M 2 2 1 0 0 0 2 0 17 0 1:=R rfl
lemma Af:M 2 1 2 0 0 2 0 0 19 0 0:=Q rfl
lemma Ag:M 2 1 2 0 0 2 0 0 19 1 0:=Q rfl
lemma Ah:M 2 2 1 0 0 0 2 0 21 0 0:=R rfl
lemma Ai:M 2 2 1 0 0 0 2 0 21 0 1:=R rfl
lemma Aj:M 2 2 1 0 0 0 2 0 23 0 0:=R rfl
lemma Ak:M 2 2 1 0 0 0 2 0 23 0 1:=R rfl
lemma Al:M 2 1 2 0 0 2 0 0 25 0 0:=Q rfl
lemma Am:M 2 1 2 0 0 2 0 0 25 1 0:=Q rfl
lemma An:M 2 1 2 0 0 2 0 0 27 0 0:=Q rfl
lemma Ao:M 2 1 2 0 0 2 0 0 27 1 0:=Q rfl
lemma Ap:M 3 2 1 0 0 0 3 0 29 0 0:=R rfl
lemma Aq:M 3 2 1 0 0 0 3 0 29 0 1:=R rfl
lemma Ar:M 2 2 1 0 0 0 2 0 32 0 0:=R rfl
lemma As:M 2 2 1 0 0 0 2 0 32 0 1:=R rfl
lemma At:M 2 1 2 0 0 2 0 0 34 0 0:=Q rfl
lemma Au:M 2 1 2 0 0 2 0 0 34 1 0:=Q rfl
lemma Av:M 2 2 1 0 0 0 2 0 36 0 0:=R rfl
lemma Aw:M 2 2 1 0 0 0 2 0 36 0 1:=R rfl
lemma Ax:M 2 2 1 0 0 0 2 0 38 0 0:=R rfl
lemma Ay:M 2 2 1 0 0 0 2 0 38 0 1:=R rfl
lemma Az:M 2 2 1 0 0 0 2 0 40 0 0:=R rfl
lemma AA:M 2 2 1 0 0 0 2 0 40 0 1:=R rfl
lemma AB:M 3 1 2 0 0 3 0 0 42 0 0:=Q rfl
lemma AC:M 3 1 2 0 0 3 0 0 42 1 0:=Q rfl
lemma AD:M 2 2 1 0 0 0 2 0 45 0 0:=R rfl
lemma AE:M 2 2 1 0 0 0 2 0 45 0 1:=R rfl
lemma AF:M 2 2 1 0 0 0 2 0 47 0 0:=R rfl
lemma AG:M 2 2 1 0 0 0 2 0 47 0 1:=R rfl
lemma AH:M 2 2 1 0 0 0 2 0 49 0 0:=R rfl
lemma AI:M 2 2 1 0 0 0 2 0 49 0 1:=R rfl
lemma AJ:M 3 1 2 0 0 3 0 0 51 0 0:=Q rfl
lemma AK:M 3 1 2 0 0 3 0 0 51 1 0:=Q rfl
lemma AL:M 2 2 1 0 0 0 2 0 54 0 0:=R rfl
lemma AM:M 2 2 1 0 0 0 2 0 54 0 1:=R rfl
lemma AN:M 2 1 2 0 0 2 0 0 56 0 0:=Q rfl
lemma AO:M 2 1 2 0 0 2 0 0 56 1 0:=Q rfl
lemma AP:M 2 2 1 0 0 0 2 0 58 0 0:=R rfl
lemma AQ:M 2 2 1 0 0 0 2 0 58 0 1:=R rfl
lemma AR:M 2 2 1 0 0 0 2 0 60 0 0:=R rfl
lemma AS:M 2 2 1 0 0 0 2 0 60 0 1:=R rfl
lemma AT:M 2 2 1 0 0 0 2 0 62 0 0:=R rfl
lemma AU:M 2 2 1 0 0 0 2 0 62 0 1:=R rfl
lemma AV:M 3 1 2 0 0 3 0 0 64 0 0:=Q rfl
lemma AW:M 3 1 2 0 0 3 0 0 64 1 0:=Q rfl
lemma AX:M 2 2 1 0 0 0 2 0 67 0 0:=R rfl
lemma AY:M 2 2 1 0 0 0 2 0 67 0 1:=R rfl
lemma AZ:M 2 2 1 0 0 0 2 0 69 0 0:=R rfl
lemma A0:M 2 2 1 0 0 0 2 0 69 0 1:=R rfl
lemma A1:M 2 1 2 0 0 2 0 0 71 0 0:=Q rfl
lemma A2:M 2 1 2 0 0 2 0 0 71 1 0:=Q rfl
lemma A3:M 2 1 2 0 0 2 0 0 73 0 0:=Q rfl
lemma A4:M 2 1 2 0 0 2 0 0 73 1 0:=Q rfl
lemma A5:M 3 2 1 0 0 0 3 0 75 0 0:=R rfl
lemma A6:M 3 2 1 0 0 0 3 0 75 0 1:=R rfl
lemma A7:M 2 2 1 0 0 0 2 0 78 0 0:=R rfl
lemma A8:M 2 2 1 0 0 0 2 0 78 0 1:=R rfl
lemma A9:M 2 1 2 0 0 2 0 0 80 0 0:=Q rfl
lemma Ba:M 2 1 2 0 0 2 0 0 80 1 0:=Q rfl
lemma Bb:M 2 2 1 0 0 0 2 0 82 0 0:=R rfl
lemma Bc:M 2 2 1 0 0 0 2 0 82 0 1:=R rfl
lemma Bd:M 2 2 1 0 0 0 2 0 84 0 0:=R rfl
lemma Be:M 2 2 1 0 0 0 2 0 84 0 1:=R rfl
lemma Bf:M 2 2 1 0 0 0 2 0 86 0 0:=R rfl
lemma Bg:M 2 2 1 0 0 0 2 0 86 0 1:=R rfl
lemma Bh:M 3 1 2 0 0 3 0 0 88 0 0:=Q rfl
lemma Bi:M 3 1 2 0 0 3 0 0 88 1 0:=Q rfl
abbrev gE:=n a7 a7
abbrev m7:=mz 2 15 1
abbrev m8:=d m7 m7
abbrev m9:=mz 2 23 1
abbrev nA:=d m9 m9
abbrev nB:=my 2 91 51
abbrev gF:=mz 2 12 1
abbrev cF:=d gF gF
abbrev nC:=mz 2 24 1
abbrev nD:=mz 2 13 1
abbrev nE:=d nD nD
abbrev nF:=mz 2 25 1
abbrev nG:=E 2 nB (E 2 nB (r (a (n bL cF) (d nC nC)) (a (a (h aP aP) nE) (d nF nF))))
abbrev gG:=a bL (Z 2 0 0 b4 (U b4))
abbrev nH:=my 3 45 24
abbrev cG:=my 2 12 6
abbrev dH:=g aE aE
abbrev nI:=a dH dH
abbrev aS:=a aD aD
abbrev nJ:=d cZ bF
abbrev gH:=mz 3 13 1
abbrev gI:=my 3 46 23
abbrev nK:=j (f (d (my 2 45 36) (a gG (Z 2 0 0 cF (U cF)))) (f nH (d nH (a (a e6 (d (my 2 12 9) (d gF cG))) (a nI nI))))) (e (a (D 3 (my 3 23 12) (a bN aS)) (a (a nJ nJ) (d gH (b gH gH)))) (d gI (b gI gI)))
abbrev nL:=my 5 45 18
abbrev nM:=my 2 22 11
abbrev bP:=a aI (d aY aY)
abbrev cH:=a bP (d cG cG)
abbrev gJ:=my 3 45 15
abbrev nN:=d gJ (b gJ gJ)
abbrev gK:=d (f (mz 2 45 1) (a (d nM nM) cH)) nN
abbrev nO:=mz 4 5 2
abbrev nP:=b nO nO
abbrev dI:=a aA h4
abbrev dJ:=e dI (e dI dI)
abbrev nQ:=mz 6 6 5
abbrev nR:=n aZ aZ
abbrev gL:=e nR nR
abbrev nS:=b (b nQ nQ) gL
abbrev nT:=e cH (e cH cH)
abbrev nU:=h (d (b nL nL) (b (mz 5 45 2) gK)) (a (a (i (O 0 (O 1 cW (E 1 cW bI)) (d nP nP)) (b (mz 6 7 3) (b dJ dJ))) (g nS nS)) (b (mz 6 23 3) (b nT nT)))
abbrev nV:=e eG eG
abbrev bQ:=my 3 11 7
abbrev gM:=mz 3 5 1
abbrev gN:=d gM (b gM gM)
abbrev nW:=g aZ aZ
abbrev nX:=f bQ (f bQ (n gN nW))
abbrev gO:=d nX nX
abbrev nY:=g (d (p (my 6 11 7) (m (D 3 (my 4 6 3) (p (mz 4 6 2) (G 2 c1 (Z 1 1 1 (V (U c1)) (V (U c1)))))) (b nV nV))) gO) (d gO gO)
abbrev cI:=my 3 10 5
abbrev nZ:=d aD aD
abbrev n0:=f aD nZ
abbrev gP:=my 10 23 8
abbrev n1:=e (a (g (n (p eD b8) nW) (f cI (f cI (f cI (f cI (b (mz 4 10 3) (e c6 c6))))))) (g n0 n0)) (b gP (b gP gP))
abbrev n2:=p n1 n1
abbrev gQ:=my 3 20 15
abbrev dK:=Y 5 0 0 gE (U (d eU dC))
abbrev n3:=f gQ (b (my 4 20 10) (a dK (f iJ aD)))
abbrev n4:=b (my 5 6 5) (i aC cM)
abbrev dL:=b (mz 3 10 3) (my 3 10 10)
abbrev dM:=b gQ (a aD dL)
abbrev n5:=b (m (i a9 (e a4 a4)) (e b5 (Y 3 0 0 b5 (U (d b3 aY))))) (f dK (d dK dK))
abbrev n6:=Z 13 1 1 (V (U n5)) (V (U n5))
abbrev Bz:=J 25 (J 2 (J 6 (K 4 (k (c (c (c (c zY (c (l zZ z0) (c (l z1 z2) (k z3 z4)))) (c (l z5 z6) (c (l z7 z8) (c (l z9 Aa) (c (k Ab Ac) (c (l Ad Ae) (k Af Ag))))))) (c (c (l Ah Ai) (c (l Aj Ak) (c (k Al Am) (c (k An Ao) (l Ap Aq))))) (c (c (l Ar As) (k At Au)) (c (l Av Aw) (c (l Ax Ay) (c (l Az AA) (k AB AC))))))) (c (c (c (l AD AE) (c (l AF AG) (c (l AH AI) (k AJ AK)))) (c (c (l AL AM) (k AN AO)) (c (l AP AQ) (c (l AR AS) (c (l AT AU) (k AV AW)))))) (c (c (l AX AY) (c (l AZ A0) (c (k A1 A2) (c (k A3 A4) (l A5 A6))))) (c (c (l A7 A8) (k A9 Ba)) (c (l Bb Bc) (c (l Bd Be) (c (l Bf Bg) (k Bh Bi)))))))) (N (U (V (a (a (a gE a2) (a gE m8)) (n nA nA)))))) (N (U (V (U (B 2 nG nG)))))) (N (U (V (p nK nK))))) (N (U (V (U (D 1 nU nU)))))) (N (U (V (U (A 13 (A 6 (F 3 nY nY) n2) (A 6 (F 4 (D 3 (d n3 n3) (b (a (o (my 3 10 8) (H 3 fC (f fA (a aZ aZ)))) (g n4 n4)) (e dM dM))) (F 2 n6 n6)) n2))))))
abbrev n7:=d gK gK
abbrev n8:=my 7 10 2
abbrev n9:=f aY lH
abbrev oA:=g n9 n9
abbrev oB:=my 10 23 11
abbrev oC:=b oB oB
abbrev gR:=mz 5 5 1
abbrev oD:=i c3 j7
abbrev oE:=Z 1 0 0 (V (U c3)) (V (U c3))
abbrev gS:=a oD (a oE oE)
abbrev oF:=d gS gS
abbrev oG:=h (d n7 n7) (a (b (a (g (b fJ kF) (b n8 n8)) (g oA oA)) (b oC oC)) (d oF oF))
abbrev gT:=my 11 21 9
abbrev oH:=b gT (b gT gT)
abbrev cJ:=i aH a0
abbrev oI:=G 2 bM mT
abbrev dN:=f aF c4
abbrev oJ:=h (H 3 (D 1 cJ cJ) (o aM oI)) (i cJ (b (mz 5 9 4) dN))
abbrev oK:=b (mz 3 11 3) (my 3 11 11)
abbrev gU:=a aD oK
abbrev oL:=b (my 6 21 16) (e gU gU)
abbrev gV:=F 6 oH (C 6 oL (E 6 (my 3 21 12) oJ))
abbrev oM:=my 3 91 44
abbrev dO:=mz 2 7 1
abbrev dP:=d dO dO
abbrev oN:=a bG bG
abbrev oO:=a oN oN
abbrev gW:=a (a dP (n dP dP)) (a oO oO)
abbrev oP:=b (mz 3 15 3) (my 3 15 15)
abbrev oQ:=a aG oP
abbrev gX:=my 13 91 47
abbrev dQ:=my 3 81 47
abbrev gY:=a aS aS
abbrev oR:=a (G 3 aB lA) oK
abbrev gZ:=j gY (j aS oR)
abbrev oS:=o dQ (o dQ (D 3 dQ gZ))
abbrev oT:=D 3 gZ gZ
abbrev oU:=C 6 oT oT
abbrev g0:=my 24 81 34
abbrev g1:=b g0 (b g0 g0)
abbrev oV:=e (C 24 oS (C 12 oU oU)) g1
abbrev oW:=a bB bB
abbrev oX:=a oW oW
abbrev g2:=a oX oX
abbrev g3:=b (mz 3 20 3) (my 3 20 20)
abbrev dR:=my 3 81 27
abbrev oY:=o dQ oS
abbrev g4:=my 11 81 34
abbrev oZ:=b g4 (b g4 g4)
abbrev o0:=my 2 22 2
abbrev o1:=a (d o0 o0) cH
abbrev o2:=mz 3 45 1
abbrev o3:=f o2 (f o2 nN)
abbrev o4:=d f5 f5
abbrev o5:=Z 6 0 0 (V (U (Z 1 0 0 (V (U aQ)) (V (U aQ))))) (V (U o4))
abbrev a3:=e bP (e bP bP)
abbrev o6:=my 6 11 1
abbrev o7:=a a3 (b o6 o6)
abbrev o8:=b o7 o7
abbrev o9:=g gL gL
abbrev g5:=my 12 23 18
abbrev pA:=B 6 (f (d o1 o1) (b (my 10 45 36) (e o3 o3))) (j (f (a (Z 3 3 0 (V (U (b mD (e cE cE)))) (V (U o4))) (a o5 o5)) (d o8 o8)) (b (g (p (mz 11 12 8) (g (m c8 (b (my 6 8 8) (mz 6 8 6))) a3)) (g o9 o9)) (b g5 (b g5 g5))))
abbrev aK:=mz 2 11 1
abbrev g6:=i aK (O 0 aK (f aK (f aK (f aK (f aK a3)))))
abbrev g7:=b (my 11 12 9) (b g6 g6)
abbrev pB:=m aA aX
abbrev pC:=e pB pB
abbrev pD:=mz 3 12 2
abbrev pE:=b pD pD
abbrev pF:=d dD aM
abbrev pG:=g pF pF
abbrev pH:=j (g g7 g7) (F 3 g7 (p (O 0 cG (g pC pC)) (e (f (j a0 f4) (d pE pE)) (a pG pG))))
abbrev dS:=m aA aS
abbrev pI:=a k8 eJ
abbrev g8:=my 9 45 19
abbrev pJ:=f (j dS (a pI b0)) (b g8 (b g8 g8))
abbrev pK:=b a3 a3
abbrev g9:=d pK pK
abbrev pL:=g g9 g9
abbrev pM:=D 3 (p pJ pJ) (a (O 0 (o bQ (o bQ (o bQ (D 3 bQ (H 3 aA fB))))) (f a3 g9)) (a pL pL))
abbrev pN:=a bH aM
abbrev pO:=e pN pN
abbrev pP:=g pO pO
abbrev pQ:=i aB bB
abbrev pR:=e pQ pQ
abbrev hA:=g pR pR
abbrev pS:=my 5 13 13
abbrev pT:=my 5 15 15
abbrev pU:=b (mz 5 15 5) pT
abbrev pV:=b pT pU
abbrev hB:=my 7 45 29
abbrev pW:=b (j (g pP pP) (m (e (o cG (m b8 (b (my 4 9 9) (mz 4 9 4)))) hA) (g hA hA))) (e (a (i bF (b pS (b (mz 5 13 5) pS))) (a pV pV)) (b hB (b hB hB)))
abbrev pX:=p pW pW
abbrev hC:=my 3 5 0
abbrev hD:=a (a (b (mr 5 11) (a (X 20 0 0 (V gR) (b gR gR)) (d fG (Z 0 0 0 (U (V (U cQ))) (d hC (b hC hC)))))) (b (mz 5 11 2) oD)) (b (mz 5 23 2) gS)
abbrev pY:=E 2 hD (D 1 hD hD)
abbrev pZ:=mz 7 10 6
abbrev p0:=e aD (b pZ pZ)
abbrev p1:=j aD (a bN cD)
abbrev p2:=a c0 c0
abbrev p3:=a bH j5
abbrev hE:=my 12 41 11
abbrev p4:=e (j (f gQ (b (my 10 20 15) (a p0 p0))) (e (f p1 (n (Z 6 0 0 (U (V (U a6))) aQ) (a p2 p2))) (b (my 6 21 13) (e p3 p3)))) (b hE (b hE hE))
abbrev p5:=p p4 p4
abbrev p6:=b (my 5 11 6) iK
abbrev p7:=e p6 p6
abbrev p8:=i aE (a eZ eZ)
abbrev p9:=e p8 p8
abbrev qA:=j (b p7 p7) (b (e (a (o dD (o dD oI)) (Z 4 0 0 (V (U e0)) (V (U e0)))) (b (my 5 12 9) (i aC (i aC (i aC h1))))) (g p9 p9))
abbrev qB:=G 3 aB c8
abbrev qC:=my 6 14 0
abbrev qD:=mz 14 14 3
abbrev qE:=my 21 23 8
abbrev qF:=b qE qE
abbrev qG:=F 7 (q qA qA) (b (e (a (H 7 dI (G 7 dO (E 6 (mr 2 7) (q qB qB)))) (i dO (g dJ dJ))) (g (e e1 (b qC qC)) (b qD qD))) (b qF qF))
abbrev qH:=B 26 (A 6 p5 p5) (A 13 qG qG)
abbrev B4:=J 130 (K 63 (J 29 Bz (N (U (V (U (C 27 (C 1 oG oG) (p (A 12 (A 6 (F 6 oH (e oJ oL)) gV) (A 6 gV gV)) (e (o oM (o oM (p (my 6 91 77) (j (e gW (e gW gW)) (a (a (m (o b3 lI) (g dH dH)) (b (my 6 12 12) (mz 6 12 6))) (e oQ oQ)))))) (b gX (b gX gX)))))))))) (N (U (V (U (F 9 (B 27 oV oV) (e (e (E 6 (p (my 6 81 47) (d (j (d g2 g2) (j (d g3 g3) (j nZ (m mZ (d cD cD))))) (f dR (d dR (b dR dR))))) (p oY oY)) (b oZ oZ)) (b g1 g1)))))))) (N (U (V (U (F 76 (F 27 (C 15 (D 6 pA pA) (D 9 (p pH pH) pM)) (C 15 (D 6 pX pX) (D 9 (p pY pY) pM))) (C 38 qH qH))))))
abbrev qI:=my 4 81 24
abbrev bC:=d fY fY
abbrev hF:=Z 2 0 0 bC (U bC)
abbrev qJ:=mz 4 13 2
abbrev qK:=Z 1 0 1 bC (U (a cV cF))
abbrev hG:=q (a hF (a (Z 2 0 0 a2 (U a2)) (a b5 m8))) (r (a (a (i a9 (g bZ bZ)) (b qJ qJ)) (b (my 4 20 20) (mz 4 20 4))) (C 1 qK qK))
abbrev qL:=my 12 81 24
abbrev qM:=my 11 81 24
abbrev dT:=mz 2 21 1
abbrev dU:=a (d dC dC) bP
abbrev qN:=a (b (mz 5 20 1) (my 5 20 4)) (f dT (e dU dU))
abbrev qO:=r dL (h cJ cJ)
abbrev qP:=b (mz 3 13 3) (my 3 13 13)
abbrev qQ:=i aH bB
abbrev dV:=b (mz 3 21 3) (my 3 21 21)
abbrev qR:=i aB a0
abbrev qS:=a qR qR
abbrev qT:=a (a qS qS) dV
abbrev qU:=my 11 82 25
abbrev hH:=f aK bP
abbrev qV:=my 12 20 5
abbrev qW:=e gG gG
abbrev qX:=mz 10 12 2
abbrev qY:=F 3 (g (m (e hH hH) (i aK (i aK g6))) (b qV qV)) (g (e oR (e qW qW)) (g (b qX qX) (g a3 a3)))
abbrev dW:=A 9 (C 6 (e (q (b qI qI) hG) (b qL qL)) (C 6 (b qM qM) (q hG hG))) (C 6 (e (q (a qN qN) (e (h (a qO (a aG qP)) (a (a qQ e1) dV)) (a qT qT))) (b qU qU)) (j qY qY))
abbrev hI:=B 18 dW dW
abbrev qZ:=my 2 21 0
abbrev q0:=my 2 42 0
abbrev hJ:=a (a eW (d qZ qZ)) (d q0 q0)
abbrev q1:=a (a (a aM aX) dS) (a dS dS)
abbrev q2:=a (j aS p1) (a i5 iT)
abbrev q3:=my 6 82 10
abbrev q4:=j q1 q2
abbrev q5:=q q4 q4
abbrev hK:=my 21 163 72
abbrev q6:=d aH aB
abbrev hL:=d dT dT
abbrev q7:=Z 1 0 1 bC (U (a (i aU kY) nE))
abbrev q8:=a a4 a4
abbrev q9:=b (mz 3 22 3) (my 3 22 22)
abbrev rA:=h aS (a (i aH mP) qP)
abbrev hM:=r (h gY (a (a lZ dL) q9)) (h rA rA)
abbrev bR:=o (h (h hF (n (n (n q6 dP) a2) hL)) (a q7 (n (a q8 q8) hL))) hM
abbrev hN:=my 5 163 114
abbrev rB:=b hN (b hN hN)
abbrev rC:=e (D 10 bR (B 5 bR bR)) (d rB rB)
abbrev rD:=C 11 (C 5 bR bR) (C 6 bR (q hM hM))
abbrev cK:=my 21 163 114
abbrev rE:=B 21 cK rD
abbrev rF:=i aU eS
abbrev rG:=a (r a2 (h rF rF)) hL
abbrev rH:=D 1 bA bA
abbrev rI:=my 2 40 20
abbrev cL:=a (d dE dE) dU
abbrev dX:=a (d rI rI) cL
abbrev rJ:=e dX (e dX dX)
abbrev rK:=my 12 82 39
abbrev rL:=B 9 cK (e (C 5 (A 4 (b (my 4 81 81) (mz 4 81 4)) (A 4 (b (my 4 41 41) (mz 4 41 4)) (C 2 rG rG))) (A 5 (b (mz 5 81 5) (my 5 81 81)) (a (A 5 (b (mz 5 20 5) (my 5 20 20)) (A 5 (b (mz 5 10 5) (my 5 10 10)) (H 5 aI (G 5 aC (G 5 aC (H 5 aI (E 4 bA (C 2 rH rH)))))))) (b (mz 5 41 5) (my 5 41 41))))) (a (e rJ rJ) (b rK rK)))
abbrev rM:=B 9 rL rL
abbrev rN:=D 36 (B 21 (B 21 rD rE) (B 21 cK (B 21 cK (B 21 cK rE)))) (B 18 rM rM)
abbrev rO:=a (h aX (i aH aD)) dV
abbrev rP:=mz 2 40 1
abbrev rQ:=mz 2 16 1
abbrev rR:=Z 1 0 1 bC (U (a d5 (d rQ rQ)))
abbrev rS:=mz 2 41 1
abbrev rT:=h (Z 1 0 1 (d rP rP) (U rR)) (n rR (d rS rS))
abbrev rU:=my 14 81 27
abbrev rV:=e cL (e cL cL)
abbrev rW:=my 14 41 13
abbrev rX:=b (mz 3 21 1) (my 3 21 7)
abbrev rY:=a fF fF
abbrev rZ:=h (f (mz 2 81 1) dX) (a (a (h aL (b (mr 3 11) (my 3 11 4))) rX) (a (a rY rY) rX))
abbrev r0:=C 1 rZ rZ
abbrev r1:=C 2 r0 r0
abbrev dY:=C 8 (e (C 4 (r (h (b (mz 3 40 3) (my 3 40 40)) (h aS (a qQ oP))) (h rO rO)) (C 2 rT rT)) (a (b rU rU) (a (e cL (e rV rV)) (b rW rW)))) (C 4 r1 r1)
abbrev hO:=B 15 dY dY
abbrev r2:=f bV kB
abbrev hP:=b (my 9 10 5) (g aO jU)
abbrev r3:=a (g r2 r2) hP
abbrev hQ:=g fI fI
abbrev r4:=d (mz 3 21 2) (f dT dU)
abbrev r5:=d a5 aL
abbrev r6:=j (a hP hP) (j hQ (g (f fB b1) (e r5 r5)))
abbrev r7:=Z 3 0 0 (V (U fX)) (V (U fX))
abbrev r8:=j (a (a dM dM) (a (a (d cI aD) (a gN gN)) (a (Z 3 0 0 (U (V (U aE))) (a r7 r7)) (d (mz 3 11 2) hH)))) (D 3 (my 3 82 44) (j gY (j aS (j aD (j bH k9)))))
abbrev r9:=D 3 r8 r8
abbrev hR:=C 6 r9 r9
abbrev sA:=C 24 (C 12 (A 6 (j (a r3 r3) (j (a hQ hQ) (f (p (my 3 21 14) (j aD pI)) (e r4 r4)))) (j r6 r6)) hR) (C 12 hR hR)
abbrev sB:=B 45 dY sA
abbrev sC:=B 60 sA sB
abbrev sD:=h hF q7
abbrev sE:=C 1 sD sD
abbrev sF:=a d4 d4
abbrev sG:=a sF sF
abbrev sH:=i aU b5
abbrev sI:=my 5 7 2
abbrev sJ:=mz 9 14 2
abbrev sK:=i aF eC
abbrev hS:=F 2 (g sK sK) (e (m (D 1 a9 a9) (b (my 4 16 16) (mz 4 16 4))) (e b7 b7))
abbrev sL:=f aF dN
abbrev sM:=i aF (g dN dN)
abbrev sN:=m aI pU
abbrev sO:=e sN sN
abbrev sP:=mz 4 18 1
abbrev sQ:=mz 10 18 5
abbrev sR:=j (g sO sO) (m (a (G 3 aB fA) dL) (e (e bO (b sP sP)) (b sQ sQ)))
abbrev sS:=j (b (mz 9 20 9) (my 9 20 20)) (m (a bN eJ) k5)
abbrev sT:=my 3 82 23
abbrev sU:=a (i aB bO) q9
abbrev bS:=my 35 163 114
abbrev hT:=h (n (a cV (d aK aK)) bC) (Z 1 0 1 bC (U (n cU cF)))
abbrev hU:=C 2 hT hT
abbrev hV:=C 5 hU (q hT (j g2 (j g3 (a (G 3 aB f4) b0))))
abbrev aT:=mz 2 35 1
abbrev bT:=a bY (d c9 c9)
abbrev hW:=e bT bT
abbrev dZ:=e bT hW
abbrev hX:=f aT dZ
abbrev sV:=f aT hX
abbrev sW:=f aT (f aT (f aT (e bT (e hW hW))))
abbrev sX:=B 35 bS (a (C 18 (C 9 (C 4 hU hU) hV) (C 9 hV hV)) (a (g (e hX hX) (e dZ (e bT (f aT (e sV sV))))) (g (f aT (f aT (f aT (e bT (e dZ dZ))))) (e sW sW))))
abbrev d0:=b bS bS
abbrev sY:=B 35 bS sX
abbrev sZ:=B 35 (B 35 (B 35 (A 15 (C 9 (C 2 (C 2 sE sE) (r (f (my 2 40 30) (b (my 8 40 20) (mz 8 40 4))) (r (f dE (e sG sG)) (m (g (C 1 sH sH) (b sI sI)) (b sJ sJ))))) (A 5 (r hS hS) (j hS (g (e (o c9 (a b8 (b (mz 3 14 3) (my 3 14 14)))) (a sL sL)) (g sM sM))))) (C 9 (j sR sR) (q (j sS sS) (q (b sT sT) (e (h (a qO gU) (a (m q6 bO) dV)) (a sU sU)))))) sX) (B 35 d0 sY)) (B 35 (b bS (b d0 d0)) (B 35 d0 (B 35 bS sY)))
lemma CO:M 91 163 68 1291 1972 0 6116 0 0 0 0:=K 645 (K 387 B4 (N (V (U (C 198 (B 117 (B 36 hI hI) (B 63 (B 36 dW hI) (B 45 dW (C 30 (b (C 12 (j (f hJ (f hJ (f hJ q1))) (e q2 (b q3 q3))) (C 6 q5 q5)) (b hK (b hK hK))) (C 15 rC rC))))) (C 99 rN rN)))))) (N (V (U (C 270 (B 270 (B 75 hO (B 45 hO (B 30 dY hO))) (B 165 sC (B 105 sB sC))) (D 135 sZ sZ)))))


theorem first0 : Masked.Aug Masked.firstMask 139 137 8 260 61 0 8748 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CN

theorem second1 : Masked.Aug Masked.secondMask 91 163 68 1291 1972 0 6116 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact CO

end CriticalTensor.GapTransfers.SeedsUpper48X67

/- # Upper unit start at deficit 48 and shift 67 -/

namespace CriticalTensor.GapTransfers

theorem upper_48_67 : Spans 163 230 390 18721 := by
  refine upper_cyclic29 (d:=48) (x:=67) (y:=134)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper48X67.second1
  exact upper_head29 (N:=139) (B:=137) (h:=8) (R:=260) (g:=61)
    (t:=48) (r:=57) (G:=9008) (p:=29) (X:=68) 30 4 18
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper48X67.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper44X71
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
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@J 0
abbrev d:=@D 0
abbrev e:=@I 0
abbrev f:=@C 0
abbrev g:=@E 0
abbrev h:=@A 1
abbrev i:=@K 0
abbrev j:=@F 0
abbrev k:=@G 0
abbrev l:=@A 2
abbrev m:=@L 0
abbrev n:=@H 0

lemma pH:M 2 9 1 0 0 0 8 1 0 0 0:=R rfl
lemma pI:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma pJ:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma pK:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
abbrev aI:=mz 2 2 1
lemma pL:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
abbrev bF:=my 2 6 3
lemma pM:M 1 9 3 0 9 0 0 1 0 9 0:=P rfl
abbrev bZ:=my 3 9 6
abbrev aT:=my 2 9 6
lemma pN:M 1 3 3 0 3 0 0 1 0 18 0:=P rfl
abbrev b0:=mz 3 3 2
lemma pO:M 1 2 2 0 0 0 0 1 0 21 0:=P rfl
abbrev bG:=mz 2 2 2
lemma pP:M 1 3 3 0 3 0 0 1 0 23 0:=P rfl
lemma pQ:M 1 4 2 0 0 0 0 1 0 26 0:=P rfl
abbrev f2:=my 2 4 4
abbrev aU:=my 2 4 2
lemma pR:M 1 6 3 0 6 0 0 1 0 30 0:=P rfl
abbrev c8:=my 3 6 4
lemma pT:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma pU:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
lemma pV:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma pW:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
lemma pX:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma pY:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev b1:=mz 2 6 1
abbrev f3:=d b1 bF
abbrev aA:=mz 2 3 1
abbrev aV:=d aA aA
abbrev f4:=m aV aV
abbrev f5:=Y 3 0 0 f4 (U f3)
abbrev aM:=mr 2 4
abbrev b2:=mz 2 4 1
abbrev b3:=d b2 aU
abbrev f6:=g aM b3
abbrev f7:=mz 3 5 1
abbrev f8:=a f6 (b f7 f7)
abbrev c9:=my 4 6 2
abbrev f9:=mr 2 5
abbrev aC:=mz 2 5 1
abbrev a7:=d f9 aC
abbrev a8:=X 0 0 0 bG (V bG)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aN:=k a8 aD
abbrev aW:=g aC aN
abbrev b4:=g aC aW
abbrev dA:=mz 6 9 2
abbrev gA:=my 6 9 5
abbrev gB:=d aU aU
abbrev aX:=a gB aN
abbrev b5:=f aX aX
abbrev dB:=f aX b5
abbrev gC:=my 6 18 9
lemma p0:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma p1:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
lemma p2:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma p3:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma p4:M 3 1 2 0 0 3 0 1 12 0 0:=Q rfl
lemma p5:M 3 1 2 0 0 3 0 1 12 1 0:=Q rfl
lemma p6:M 3 2 1 0 0 0 3 1 15 0 0:=R rfl
lemma p7:M 3 2 1 0 0 0 3 1 15 0 1:=R rfl
abbrev aY:=d aC aC
abbrev aB:=m aY aY
abbrev gD:=mz 4 5 1
abbrev gE:=b gD gD
abbrev aZ:=m a7 aY
abbrev gF:=f aB aB
abbrev dC:=mz 2 10 1
abbrev bH:=my 2 10 5
abbrev gG:=d dC bH
abbrev dD:=Y 5 0 0 aB (U gG)
abbrev b6:=my 3 5 2
abbrev b7:=b (mr 3 5) b6
abbrev gH:=my 2 6 6
abbrev aG:=j aD aD
abbrev aO:=n aD aG
abbrev gI:=g gH aO
abbrev dE:=g gH gI
abbrev aE:=mz 2 9 1
abbrev bI:=g aE aX
abbrev gJ:=g aE bI
abbrev a9:=g aE gJ
abbrev gK:=Z 5 0 0 (V (U aC)) (V b4)
abbrev dF:=n aN (k aC (k aC gK))
abbrev gL:=f (a (n b7 dE) a9) (a dF dF)
lemma p9:M 3 2 1 0 0 0 3 1 18 0 0:=R rfl
lemma qA:M 3 2 1 0 0 0 3 1 18 0 1:=R rfl
lemma qB:M 2 1 2 0 0 2 0 1 21 0 0:=Q rfl
lemma qC:M 2 1 2 0 0 2 0 1 21 1 0:=Q rfl
lemma qD:M 3 2 1 0 0 0 3 1 23 0 0:=R rfl
lemma qE:M 3 2 1 0 0 0 3 1 23 0 1:=R rfl
abbrev bJ:=k aA aO
abbrev gM:=k aA bJ
lemma qF:M 2 2 1 0 0 0 2 1 26 0 0:=R rfl
lemma qG:M 2 2 1 0 0 0 2 1 26 0 1:=R rfl
lemma qH:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma qI:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
lemma qJ:M 2 2 1 0 0 0 2 1 30 0 0:=R rfl
lemma qK:M 2 2 1 0 0 0 2 1 30 0 1:=R rfl
lemma qL:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma qM:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
lemma qN:M 3 1 2 0 0 3 0 1 34 0 0:=Q rfl
lemma qO:M 3 1 2 0 0 3 0 1 34 1 0:=Q rfl
abbrev bK:=b (mz 3 5 3) (my 3 5 5)
abbrev a0:=Z 2 0 0 (U (V (U aI))) a8
abbrev b8:=d b1 b1
abbrev gN:=a (m a0 b8) aB
abbrev gO:=Z 9 0 0 (V (U aE)) (V (f b5 b5))
abbrev aJ:=mr 2 3
abbrev aP:=Z 3 0 0 (V (U aA)) (V aD)
abbrev a1:=k aA aP
abbrev gP:=k aJ a1
abbrev gQ:=h gP gP
abbrev aK:=k aA a1
abbrev gR:=j aK aK
abbrev gS:=j gR gR
abbrev gT:=mr 2 2
abbrev a2:=k gT a0
abbrev gU:=my 5 9 3
abbrev gV:=b gU gU
abbrev gW:=Z 9 0 0 (V (U aE)) (V (g aE (g aE dB)))
abbrev aH:=d b2 b2
abbrev gX:=d gT aI
abbrev gY:=m gX aV
abbrev gZ:=Z 1 0 1 aH (U gY)
abbrev g0:=b bZ (mz 3 9 2)
abbrev g1:=j bI (g aE (f bI bI))
abbrev a3:=a aV f4
abbrev dG:=m a3 a3
abbrev b9:=k aJ aP
abbrev cA:=a b9 aK
abbrev g2:=k aA gM
abbrev g3:=C 3 (a dG dG) (h (h cA cA) (a cA g2))
abbrev g4:=d (mz 2 18 1) (my 2 18 9)
abbrev g5:=Y 9 0 0 dG (U g4)
lemma qY:M 3 1 2 0 0 3 0 1 37 0 0:=Q rfl
lemma qZ:M 3 1 2 0 0 3 0 1 37 1 0:=Q rfl
lemma q0:M 2 2 1 0 0 0 2 1 40 0 0:=R rfl
lemma q1:M 2 2 1 0 0 0 2 1 40 0 1:=R rfl
lemma q2:M 2 2 1 0 0 0 2 1 42 0 0:=R rfl
lemma q3:M 2 2 1 0 0 0 2 1 42 0 1:=R rfl
lemma q4:M 2 1 2 0 0 2 0 1 44 0 0:=Q rfl
lemma q5:M 2 1 2 0 0 2 0 1 44 1 0:=Q rfl
lemma q6:M 3 2 1 0 0 0 3 1 46 0 0:=R rfl
lemma q7:M 3 2 1 0 0 0 3 1 46 0 1:=R rfl
lemma q8:M 2 1 2 0 0 2 0 1 49 0 0:=Q rfl
lemma q9:M 2 1 2 0 0 2 0 1 49 1 0:=Q rfl
lemma rA:M 2 2 1 0 0 0 2 1 51 0 0:=R rfl
lemma rB:M 2 2 1 0 0 0 2 1 51 0 1:=R rfl
lemma rC:M 2 1 2 0 0 2 0 1 53 0 0:=Q rfl
lemma rD:M 2 1 2 0 0 2 0 1 53 1 0:=Q rfl
lemma rE:M 2 2 1 0 0 0 2 1 55 0 0:=R rfl
lemma rF:M 2 2 1 0 0 0 2 1 55 0 1:=R rfl
lemma rG:M 3 1 2 0 0 3 0 1 57 0 0:=Q rfl
lemma rH:M 3 1 2 0 0 3 0 1 57 1 0:=Q rfl
lemma rI:M 2 1 2 0 0 2 0 1 60 0 0:=Q rfl
lemma rJ:M 2 1 2 0 0 2 0 1 60 1 0:=Q rfl
lemma rK:M 3 2 1 0 0 0 3 1 62 0 0:=R rfl
lemma rL:M 3 2 1 0 0 0 3 1 62 0 1:=R rfl
lemma rM:M 2 2 1 0 0 0 2 1 65 0 0:=R rfl
lemma rN:M 2 2 1 0 0 0 2 1 65 0 1:=R rfl
lemma rO:M 2 1 2 0 0 2 0 1 67 0 0:=Q rfl
lemma rP:M 2 1 2 0 0 2 0 1 67 1 0:=Q rfl
lemma rQ:M 2 1 2 0 0 2 0 1 69 0 0:=Q rfl
lemma rR:M 2 1 2 0 0 2 0 1 69 1 0:=Q rfl
lemma rS:M 2 2 1 0 0 0 2 1 71 0 0:=R rfl
lemma rT:M 2 2 1 0 0 0 2 1 71 0 1:=R rfl
lemma rU:M 2 1 2 0 0 2 0 1 73 0 0:=Q rfl
lemma rV:M 2 1 2 0 0 2 0 1 73 1 0:=Q rfl
abbrev dH:=my 2 20 10
abbrev g6:=my 2 38 28
abbrev g7:=b (mz 3 4 3) (my 3 4 4)
abbrev g8:=a cA (a g7 aO)
abbrev g9:=b (mz 3 9 3) (my 3 9 9)
abbrev hA:=Z 2 1 0 (V (U aJ)) (V aD)
abbrev cB:=a hA bJ
abbrev a4:=a aG aG
abbrev bL:=n aD a4
abbrev cC:=b (mz 3 10 3) (my 3 10 10)
abbrev hB:=a (a g9 bL) (a (k aA a4) cC)
abbrev hC:=my 2 4 3
abbrev hD:=E 1 hC b9
abbrev hE:=g aT g0
abbrev hF:=g aT hE
abbrev cD:=m a8 aV
abbrev hG:=f cD cD
abbrev hH:=my 3 10 3
abbrev hI:=b hH hH
abbrev hJ:=C 1 (a hG hG) (f aZ hI)
abbrev dI:=F 1 hJ hJ
abbrev hK:=F 2 (f (a (n hD gE) gJ) (a hF hF)) dI
abbrev dJ:=a aP aP
abbrev dK:=j aX (g aE (g aE a9))
abbrev dL:=Z 4 1 0 (f (a hA dJ) (b (my 6 9 3) dA)) (V dK)
abbrev hL:=Z 2 0 0 (U (V (U aI))) (V (U aI))
abbrev hM:=my 5 10 3
abbrev dM:=f (E 1 aT gZ) (b (my 6 9 6) (mz 6 9 4))
abbrev dN:=my 4 9 3
abbrev hN:=k aA aK
abbrev hO:=n (g bF b8) (f hN hN)
abbrev hP:=a dM (j (b dN dN) hO)
abbrev hQ:=C 1 hP hP
lemma r6:M 3 1 3 0 1 4 0 1 0 36 0:=Q rfl
lemma r7:M 3 1 3 0 1 4 0 1 0 37 0:=Q rfl
lemma r8:M 3 1 3 0 0 4 1 1 0 38 0:=Q rfl
lemma r9:M 3 1 3 0 1 4 0 1 0 39 0:=Q rfl
lemma sA:M 3 1 3 0 0 4 1 1 0 40 0:=Q rfl
lemma sB:M 3 1 3 0 1 4 0 1 0 41 0:=Q rfl
lemma sC:M 3 1 3 0 0 4 1 1 0 42 0:=Q rfl
lemma sD:M 3 1 3 0 1 4 0 1 0 43 0:=Q rfl
lemma sE:M 3 1 3 0 0 4 1 1 0 44 0:=Q rfl
lemma sF:M 3 1 3 0 1 4 0 1 0 45 0:=Q rfl
lemma sG:M 3 1 3 0 1 4 0 1 0 46 0:=Q rfl
lemma sH:M 3 1 3 0 0 4 1 1 0 47 0:=Q rfl
lemma sI:M 3 1 3 0 1 4 0 1 0 48 0:=Q rfl
lemma sJ:M 3 1 3 0 0 4 1 1 0 49 0:=Q rfl
lemma sK:M 3 1 3 0 1 4 0 1 0 50 0:=Q rfl
lemma sL:M 3 1 3 0 1 4 0 1 0 51 0:=Q rfl
lemma sM:M 3 1 3 0 1 4 0 1 0 52 0:=Q rfl
lemma sN:M 3 1 3 0 0 4 1 1 0 53 0:=Q rfl
lemma sO:M 3 1 3 0 1 4 0 1 0 54 0:=Q rfl
lemma sP:M 3 1 3 0 1 4 0 1 0 55 0:=Q rfl
lemma sQ:M 3 1 3 0 0 4 1 1 0 56 0:=Q rfl
lemma sR:M 3 1 3 0 1 4 0 1 0 57 0:=Q rfl
lemma sS:M 3 1 3 0 0 4 1 1 0 58 0:=Q rfl
lemma sT:M 3 1 3 0 1 4 0 1 0 59 0:=Q rfl
lemma sU:M 3 1 3 0 0 4 1 1 0 60 0:=Q rfl
lemma sV:M 3 1 3 0 1 4 0 1 0 61 0:=Q rfl
lemma sW:M 3 1 3 0 0 4 1 1 0 62 0:=Q rfl
lemma sX:M 3 1 3 0 1 4 0 1 0 63 0:=Q rfl
lemma sY:M 3 1 3 0 0 4 1 1 0 64 0:=Q rfl
lemma sZ:M 3 1 3 0 1 4 0 1 0 65 0:=Q rfl
lemma s0:M 3 1 3 0 0 4 1 1 0 66 0:=Q rfl
lemma s1:M 3 1 3 0 1 4 0 1 0 67 0:=Q rfl
lemma s2:M 3 1 3 0 0 4 1 1 0 68 0:=Q rfl
lemma s3:M 3 1 3 0 1 4 0 1 0 69 0:=Q rfl
lemma s4:M 3 1 3 0 1 4 0 1 0 70 0:=Q rfl
lemma s5:M 3 1 3 0 1 4 0 1 0 71 0:=Q rfl
lemma s6:M 3 1 3 0 0 4 1 1 0 72 0:=Q rfl
abbrev hR:=my 6 9 2
abbrev hS:=my 6 19 7
abbrev hT:=a (a dB (b hR hR)) (b hS hS)
abbrev dO:=B 1 dM dM
abbrev hU:=D 1 aJ aJ
abbrev dP:=E 2 aJ hU
abbrev hV:=g aT (f a3 a3)
abbrev dQ:=m aH aY
abbrev hW:=a dQ aB
abbrev hX:=my 2 6 0
abbrev hY:=a aD (d hX hX)
abbrev hZ:=b (mz 3 9 1) (my 3 9 3)
abbrev dR:=mr 2 10
abbrev h0:=C 1 cD b7
abbrev h1:=l (a (n aK dE) a9) (l a9 (h h0 h0))
abbrev h2:=C 4 (h (j dK dK) (C 1 (d hW hW) (h (g hY hZ) (g (d dR bH) hI)))) (C 2 h1 h1)
abbrev h3:=k aJ aG
abbrev h4:=my 2 6 1
abbrev h5:=d h4 h4
abbrev h6:=b (mz 3 6 1) (my 3 6 2)
abbrev h7:=g h5 h6
abbrev h8:=n (b bG bG) aD
abbrev h9:=Z 2 1 0 (Z 2 0 1 (V (U h8)) (V b7)) (V gK)
abbrev iA:=F 3 (F 2 dL dI) (C 3 (a gO (b (mz 9 10 9) (my 9 10 10))) (H 2 (j (n h3 h7) dF) (C 1 h9 h9)))
abbrev iB:=B 6 iA iA
lemma yG:M 75 73 4 82 21 0 1932 1 0 0 0:=J 43 (I 21 (I 10 (I 5 (I 3 (c (c (i pH (c (c pI (i pJ (e pK (N aI)))) (i pL (N (V (d bF bF)))))) (i (e pM (N (V bZ))) (N (V (U aT))))) (i (c (c (e pN (N b0)) (c (i (e pO (N bG)) (N (U (V (U aI))))) (e pP (N b0)))) (c (i (e pQ (N (V f2))) (N (V (U aU)))) (e pR (N (V c8))))) (N (V (U (my 2 18 11)))))) (i (J 1 (J 2 (c (c (e (c pT pU) (e (i pV pW) (c pX pY))) (N (U (V (my 2 6 4))))) (N (V (U (g f3 f5))))) (N (V (U (C 1 f8 f8))))) (N (V (U (a (F 1 (b c9 c9) (j a7 b4)) (b dA dA)))))) (N (V (U (a (a (b gA gA) dB) (b gC gC))))))) (K 2 (J 1 (J 1 (J 1 (c (e (e (i p0 p1) (c p2 p3)) (e (c p4 p5) (i p6 p7))) (N (U (V aB)))) (N (U (V (U (a (g f9 aW) gE)))))) (N (U (V (U (g aZ (f gF gF))))))) (N (V (U (j (g aZ (f aB dD)) (f aB (f dD dD))))))) (N (V (U (h gL gL)))))) (K 6 (J 2 (J 2 (c (e (c (e (i p9 qA) (e (c qB qC) (i qD qE))) (N (U (V (U gM))))) (c (e (e (i qF qG) (c qH qI)) (e (i qJ qK) (e (i qL qM) (c qN qO)))) (N (U (V (U (a bK aO))))))) (N (U (V (U (d gN gN)))))) (N (U (V (U (l gO (f gQ gS))))))) (N (U (V (U (F 1 (j (j (E 1 aT (a (E 1 (ml 2 4 0 3 1 1) a2) aK)) gV) gW) (j (j (f gZ g0) gV) g1))))))) (N (V (U (C 3 (C 3 (b (my 4 36 18) (mz 4 36 2)) g3) (f g3 (g (my 2 36 27) (a g5 g5))))))))) (K 9 (J 6 (J 3 (J 2 (I 1 (c (e (e (c qY qZ) (e (i q0 q1) (e (i q2 q3) (c q4 q5)))) (e (i q6 q7) (e (c q8 q9) (e (i rA rB) (c rC rD))))) (N (U (V g4)))) (J 1 (e (e (e (i rE rF) (c rG rH)) (e (c rI rJ) (i rK rL))) (e (e (i rM rN) (c rO rP)) (e (c rQ rR) (e (i rS rT) (c rU rV))))) (N (U (V (d (mr 2 20) dH)))))) (N (U (V (U (E 2 g6 (E 2 g6 (h g8 (h g9 cB))))))))) (N (U (V (U (C 3 hB (f (h (l (a aG bK) gQ) g8) hB))))))) (N (U (V (U (A 3 hK hK)))))) (N (U (V (U (F 4 (C 3 (h dL dL) (h dI (j (f (a (f a2 (Z 1 0 0 (U (V hL)) (V hL))) f5) (b hM hM)) (j a9 a9)))) (F 2 hQ hQ)))))))) (I 24 (I 10 (I 9 (e (i (c (c (c (c r6 (c r7 r8)) (c (c r9 sA) (c sB (c sC (c sD sE))))) (c (c sF (c sG sH)) (c (c sI sJ) (c sK (c sL (c sM sN)))))) (c (c (c sO (c sP sQ)) (c (c sR sS) (c sT (c sU (c sV sW))))) (c (c sX (c sY (c sZ s0))) (c (c s1 s2) (c s3 (c s4 (c s5 s6))))))) (N (V (U (my 3 37 32))))) (N (V (U (b hT hT))))) (N (V (U (A 5 (l dO dO) (A 3 dO (j (B 3 (mz 5 9 4) (E 3 (my 3 9 5) (G 3 aG (G 3 aG (Z 3 0 3 (V (U aG)) (V (Z 0 0 3 (V (U aP)) (V (U dP))))))))) (b hV hV)))))))) (N (V (U (B 5 h2 h2))))) (N (U (V (U (F 12 iB iB))))))
lemma tG:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma tH:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
lemma tI:M 2 1 2 0 0 2 0 0 2 0 0:=Q rfl
lemma tJ:M 2 1 2 0 0 2 0 0 2 1 0:=Q rfl
lemma tK:M 3 2 1 0 0 0 3 0 4 0 0:=R rfl
lemma tL:M 3 2 1 0 0 0 3 0 4 0 1:=R rfl
lemma tM:M 2 1 2 0 0 2 0 0 7 0 0:=Q rfl
lemma tN:M 2 1 2 0 0 2 0 0 7 1 0:=Q rfl
lemma tO:M 2 1 2 0 0 2 0 0 9 0 0:=Q rfl
lemma tP:M 2 1 2 0 0 2 0 0 9 1 0:=Q rfl
lemma tQ:M 3 2 1 0 0 0 3 0 11 0 0:=R rfl
lemma tR:M 3 2 1 0 0 0 3 0 11 0 1:=R rfl
lemma tS:M 2 1 2 0 0 2 0 0 14 0 0:=Q rfl
lemma tT:M 2 1 2 0 0 2 0 0 14 1 0:=Q rfl
lemma tU:M 2 1 2 0 0 2 0 0 16 0 0:=Q rfl
lemma tV:M 2 1 2 0 0 2 0 0 16 1 0:=Q rfl
lemma tW:M 3 2 1 0 0 0 3 0 18 0 0:=R rfl
lemma tX:M 3 2 1 0 0 0 3 0 18 0 1:=R rfl
lemma tY:M 2 2 1 0 0 0 2 0 21 0 0:=R rfl
lemma tZ:M 2 2 1 0 0 0 2 0 21 0 1:=R rfl
lemma t0:M 2 1 2 0 0 2 0 0 23 0 0:=Q rfl
lemma t1:M 2 1 2 0 0 2 0 0 23 1 0:=Q rfl
lemma t2:M 2 2 1 0 0 0 2 0 25 0 0:=R rfl
lemma t3:M 2 2 1 0 0 0 2 0 25 0 1:=R rfl
lemma t4:M 2 1 2 0 0 2 0 0 27 0 0:=Q rfl
lemma t5:M 2 1 2 0 0 2 0 0 27 1 0:=Q rfl
lemma t6:M 2 1 2 0 0 2 0 0 29 0 0:=Q rfl
lemma t7:M 2 1 2 0 0 2 0 0 29 1 0:=Q rfl
lemma t8:M 2 1 2 0 0 2 0 0 31 0 0:=Q rfl
lemma t9:M 2 1 2 0 0 2 0 0 31 1 0:=Q rfl
lemma uA:M 3 2 1 0 0 0 3 0 33 0 0:=R rfl
lemma uB:M 3 2 1 0 0 0 3 0 33 0 1:=R rfl
lemma uC:M 2 2 1 0 0 0 2 0 36 0 0:=R rfl
lemma uD:M 2 2 1 0 0 0 2 0 36 0 1:=R rfl
lemma uE:M 2 1 2 0 0 2 0 0 38 0 0:=Q rfl
lemma uF:M 2 1 2 0 0 2 0 0 38 1 0:=Q rfl
lemma uG:M 2 2 1 0 0 0 2 0 40 0 0:=R rfl
lemma uH:M 2 2 1 0 0 0 2 0 40 0 1:=R rfl
lemma uI:M 2 1 2 0 0 2 0 0 42 0 0:=Q rfl
lemma uJ:M 2 1 2 0 0 2 0 0 42 1 0:=Q rfl
lemma uK:M 2 1 2 0 0 2 0 0 44 0 0:=Q rfl
lemma uL:M 2 1 2 0 0 2 0 0 44 1 0:=Q rfl
lemma uM:M 2 1 2 0 0 2 0 0 46 0 0:=Q rfl
lemma uN:M 2 1 2 0 0 2 0 0 46 1 0:=Q rfl
lemma uO:M 3 2 1 0 0 0 3 0 48 0 0:=R rfl
lemma uP:M 3 2 1 0 0 0 3 0 48 0 1:=R rfl
lemma uQ:M 2 2 1 0 0 0 2 0 51 0 0:=R rfl
lemma uR:M 2 2 1 0 0 0 2 0 51 0 1:=R rfl
lemma uS:M 2 1 2 0 0 2 0 0 53 0 0:=Q rfl
lemma uT:M 2 1 2 0 0 2 0 0 53 1 0:=Q rfl
lemma uU:M 2 2 1 0 0 0 2 0 55 0 0:=R rfl
lemma uV:M 2 2 1 0 0 0 2 0 55 0 1:=R rfl
lemma uW:M 2 1 2 0 0 2 0 0 57 0 0:=Q rfl
lemma uX:M 2 1 2 0 0 2 0 0 57 1 0:=Q rfl
lemma uY:M 2 1 2 0 0 2 0 0 59 0 0:=Q rfl
lemma uZ:M 2 1 2 0 0 2 0 0 59 1 0:=Q rfl
lemma u0:M 2 1 2 0 0 2 0 0 61 0 0:=Q rfl
lemma u1:M 2 1 2 0 0 2 0 0 61 1 0:=Q rfl
lemma u2:M 3 2 1 0 0 0 3 0 63 0 0:=R rfl
lemma u3:M 3 2 1 0 0 0 3 0 63 0 1:=R rfl
lemma u4:M 2 2 1 0 0 0 2 0 66 0 0:=R rfl
lemma u5:M 2 2 1 0 0 0 2 0 66 0 1:=R rfl
lemma u6:M 2 1 2 0 0 2 0 0 68 0 0:=Q rfl
lemma u7:M 2 1 2 0 0 2 0 0 68 1 0:=Q rfl
lemma u8:M 2 2 1 0 0 0 2 0 70 0 0:=R rfl
lemma u9:M 2 2 1 0 0 0 2 0 70 0 1:=R rfl
lemma vA:M 2 1 2 0 0 2 0 0 72 0 0:=Q rfl
lemma vB:M 2 1 2 0 0 2 0 0 72 1 0:=Q rfl
lemma vC:M 2 1 2 0 0 2 0 0 74 0 0:=Q rfl
lemma vD:M 2 1 2 0 0 2 0 0 74 1 0:=Q rfl
lemma vE:M 2 1 2 0 0 2 0 0 76 0 0:=Q rfl
lemma vF:M 2 1 2 0 0 2 0 0 76 1 0:=Q rfl
lemma vG:M 3 2 1 0 0 0 3 0 78 0 0:=R rfl
lemma vH:M 3 2 1 0 0 0 3 0 78 0 1:=R rfl
lemma vI:M 2 2 1 0 0 0 2 0 81 0 0:=R rfl
lemma vJ:M 2 2 1 0 0 0 2 0 81 0 1:=R rfl
lemma vK:M 2 1 2 0 0 2 0 0 83 0 0:=Q rfl
lemma vL:M 2 1 2 0 0 2 0 0 83 1 0:=Q rfl
lemma vM:M 2 2 1 0 0 0 2 0 85 0 0:=R rfl
lemma vN:M 2 2 1 0 0 0 2 0 85 0 1:=R rfl
lemma vO:M 2 1 2 0 0 2 0 0 87 0 0:=Q rfl
lemma vP:M 2 1 2 0 0 2 0 0 87 1 0:=Q rfl
lemma vQ:M 2 1 2 0 0 2 0 0 89 0 0:=Q rfl
lemma vR:M 2 1 2 0 0 2 0 0 89 1 0:=Q rfl
lemma vS:M 2 1 2 0 0 2 0 0 91 0 0:=Q rfl
lemma vT:M 2 1 2 0 0 2 0 0 91 1 0:=Q rfl
lemma vU:M 3 2 1 0 0 0 3 0 93 0 0:=R rfl
lemma vV:M 3 2 1 0 0 0 3 0 93 0 1:=R rfl
lemma vW:M 2 2 1 0 0 0 2 0 96 0 0:=R rfl
lemma vX:M 2 2 1 0 0 0 2 0 96 0 1:=R rfl
lemma vY:M 2 1 2 0 0 2 0 0 98 0 0:=Q rfl
lemma vZ:M 2 1 2 0 0 2 0 0 98 1 0:=Q rfl
lemma v0:M 2 2 1 0 0 0 2 0 100 0 0:=R rfl
lemma v1:M 2 2 1 0 0 0 2 0 100 0 1:=R rfl
lemma v2:M 2 1 2 0 0 2 0 0 102 0 0:=Q rfl
lemma v3:M 2 1 2 0 0 2 0 0 102 1 0:=Q rfl
lemma v4:M 2 1 2 0 0 2 0 0 104 0 0:=Q rfl
lemma v5:M 2 1 2 0 0 2 0 0 104 1 0:=Q rfl
lemma v6:M 2 1 2 0 0 2 0 0 106 0 0:=Q rfl
lemma v7:M 2 1 2 0 0 2 0 0 106 1 0:=Q rfl
lemma v8:M 3 2 1 0 0 0 3 0 108 0 0:=R rfl
lemma v9:M 3 2 1 0 0 0 3 0 108 0 1:=R rfl
lemma wA:M 2 2 1 0 0 0 2 0 111 0 0:=R rfl
lemma wB:M 2 2 1 0 0 0 2 0 111 0 1:=R rfl
lemma wC:M 2 1 2 0 0 2 0 0 113 0 0:=Q rfl
lemma wD:M 2 1 2 0 0 2 0 0 113 1 0:=Q rfl
lemma wE:M 2 2 1 0 0 0 2 0 115 0 0:=R rfl
lemma wF:M 2 2 1 0 0 0 2 0 115 0 1:=R rfl
lemma wG:M 2 1 2 0 0 2 0 0 117 0 0:=Q rfl
lemma wH:M 2 1 2 0 0 2 0 0 117 1 0:=Q rfl
abbrev iC:=my 2 59 14
abbrev iD:=my 2 30 10
abbrev iE:=my 2 15 5
abbrev iF:=d iE iE
abbrev iG:=a h5 hY
abbrev bM:=a iF iG
abbrev iH:=a (d iC iC) (a (d iD iD) bM)
abbrev cE:=mz 2 7 1
abbrev aQ:=d cE cE
abbrev aR:=m aQ aQ
abbrev iI:=Z 2 0 0 aH (U aH)
abbrev iJ:=m a2 aH
abbrev bN:=Z 1 0 1 aQ (U iJ)
abbrev cF:=mz 2 8 1
abbrev iK:=d cF cF
abbrev aF:=m (m a8 aY) iK
abbrev dS:=m bN aF
abbrev dT:=Z 1 0 1 aQ (U (a a2 aH))
abbrev cG:=m dT aF
abbrev bO:=m aF aF
abbrev iL:=h (h (a aR (a (m aV aH) iI)) dS) (a cG bO)
abbrev dU:=n aD (a aO aO)
abbrev a5:=b (mz 3 15 3) (my 3 15 15)
abbrev dV:=d aJ aA
abbrev cH:=k aA aG
abbrev iM:=n dV cH
abbrev cI:=b (mz 3 8 3) (my 3 8 8)
abbrev aL:=a (n aD bK) a4
abbrev dW:=a (a iM cI) aL
abbrev iN:=C 3 iL (l (h (a dU a5) dW) (h dW dW))
abbrev dX:=a aD gB
abbrev bA:=g cE dX
abbrev iO:=a bA bA
abbrev iP:=j aP aP
abbrev dY:=a iP hZ
abbrev iQ:=a iO dY
abbrev dZ:=b (mz 3 30 1) (my 3 30 10)
abbrev iR:=my 2 60 45
abbrev iS:=a (a iQ dZ) (d iR (d (mz 2 60 1) (my 2 60 30)))
abbrev d0:=C 5 (f iL iS) iN
abbrev iT:=my 10 29 9
abbrev d1:=d bM bM
abbrev iU:=g bM (f d1 d1)
abbrev iV:=my 10 60 15
abbrev d2:=f d0 (a (a (b iT iT) iU) (b iV iV))
abbrev iW:=my 4 29 6
abbrev cJ:=my 3 15 5
abbrev iX:=b (mz 3 15 1) cJ
abbrev iY:=E 1 (a (a aR aF) bO) (a (a (a (G 1 a0 b7) bA) iX) dZ)
abbrev d3:=C 1 iY iY
abbrev d4:=C 2 d3 d3
abbrev iZ:=mz 7 9 3
abbrev i0:=a (m gX a0) aY
abbrev cK:=Z 2 0 0 (U (V (U aI))) aH
abbrev i1:=f cK cK
abbrev i2:=my 8 19 4
abbrev i3:=f (h (b iZ iZ) (f (E 1 (my 2 10 6) i0) (a i1 i1))) (b i2 i2)
abbrev i4:=F 1 i3 i3
abbrev bP:=m (Z 2 0 0 (U (V (U aI))) b8) iK
abbrev i5:=a bP bP
abbrev d5:=a (g (mr 2 7) aQ) a4
abbrev i6:=h d5 d5
abbrev i7:=a (n dV aK) a4
abbrev i8:=a i7 aL
abbrev i9:=my 2 30 24
abbrev jA:=b (mz 3 7 3) (my 3 7 7)
abbrev jB:=g i9 (g i9 (a aL (a jA a4)))
abbrev bQ:=f aN aN
abbrev cL:=Z 5 0 0 (V (U aC)) (V bQ)
abbrev d6:=j b4 b4
abbrev jC:=a (a (n a7 cL) d6) (a cL (n aW (k aC (j aW aW))))
abbrev jD:=my 7 10 3
abbrev jE:=b jD jD
abbrev jF:=F 1 jE (f aZ gS)
abbrev jG:=my 7 10 1
abbrev jH:=d cK cK
abbrev cM:=a (b (mz 5 7 5) (my 5 7 7)) (j bQ bQ)
abbrev cN:=my 2 30 15
abbrev jI:=f (d dS (d (mz 2 30 1) cN)) (b (mz 6 30 3) (my 6 30 15))
abbrev jJ:=g iG aL
abbrev jK:=a (F 1 jE (j (k a7 h7) d6)) (f jJ jJ)
abbrev jL:=C 1 jK jK
abbrev jM:=my 19 119 50
abbrev jN:=my 10 119 50
abbrev jO:=b jN jN
abbrev jP:=g cE bA
abbrev jQ:=g (my 2 14 7) (a jP jP)
abbrev jR:=mz 5 7 1
abbrev cO:=my 2 8 4
abbrev jS:=Z 2 0 0 a8 (U a8)
abbrev cP:=f jS jS
abbrev bB:=mz 2 15 1
abbrev bR:=a dX (d cO cO)
abbrev d7:=g bB bR
abbrev d8:=g bB d7
abbrev d9:=my 2 15 9
abbrev bC:=a b8 a3
abbrev jT:=g d9 (g d9 (g d9 bC))
abbrev jU:=a jT jT
abbrev jV:=mz 2 14 1
abbrev jW:=d jV jV
abbrev jX:=a bC bC
abbrev jY:=m (d aM b2) aH
abbrev eA:=Z 1 0 1 aQ (U jY)
abbrev jZ:=d bB bB
abbrev cQ:=a (a eA jZ) jX
abbrev eB:=h (a (a jW bC) jX) cQ
abbrev eC:=my 3 119 50
abbrev j0:=f eB (b eC eC)
abbrev j1:=C 2 jO (C 1 j0 j0)
abbrev j2:=C 4 (C 2 (b jM jM) (C 2 jO (C 2 (a (a (a jQ (a (b jR jR) (g cO (j cP cP)))) (g cN (a d8 d8))) (a jU jU)) (E 2 (my 2 119 69) (C 1 eB eB))))) (C 2 j1 j1)
abbrev w4:=K 12 (K 34 (J 14 (J 7 (J 7 (J 5 (c (e (e (e (e (e (c tG tH) (e (c tI tJ) (i tK tL))) (e (c tM tN) (e (c tO tP) (i tQ tR)))) (e (e (c tS tT) (e (c tU tV) (i tW tX))) (e (e (i tY tZ) (c t0 t1)) (e (i t2 t3) (c t4 t5))))) (e (e (e (c t6 t7) (e (c t8 t9) (i uA uB))) (e (e (i uC uD) (c uE uF)) (e (i uG uH) (c uI uJ)))) (e (e (c uK uL) (e (c uM uN) (i uO uP))) (e (e (i uQ uR) (c uS uT)) (e (i uU uV) (c uW uX)))))) (e (e (e (e (c uY uZ) (e (c u0 u1) (i u2 u3))) (e (e (i u4 u5) (c u6 u7)) (e (i u8 u9) (c vA vB)))) (e (e (c vC vD) (e (c vE vF) (i vG vH))) (e (e (i vI vJ) (c vK vL)) (e (i vM vN) (c vO vP))))) (e (e (e (c vQ vR) (e (c vS vT) (i vU vV))) (e (e (i vW vX) (c vY vZ)) (e (i v0 v1) (c v2 v3)))) (e (e (c v4 v5) (e (c v6 v7) (i v8 v9))) (e (e (i wA wB) (c wC wD)) (e (i wE wF) (c wG wH))))))) (N (U (V iH)))) (N (U (V (U iN))))) (N (U (V (U d0))))) (N (U (V (U d2))))) (N (U (V (U (C 7 d2 d2)))))) (N (U (V (U (C 17 (A 9 (C 4 (C 2 (C 2 (a (b iW iW) d1) (g (h (h aR bN) cG) (a (a (a bJ bJ) a5) (a aL aL)))) d3) d4) (C 5 (l i4 i4) (C 2 (f (E 3 (a i5 i5) (h i6 i8)) (a jB jB)) (C 2 (b (my 5 60 24) (mz 5 60 2)) (h jC jC))))) (A 9 (C 4 d4 d4) (F 4 (F 2 (F 1 (F 1 jF jF) (j (F 1 (b jG jG) (f (a hD gI) (a jH jH))) (f cM cM))) (C 1 jI jI)) (F 2 jL jL))))))))) (N (U (V (U (B 6 j2 j2)))))
abbrev cR:=a aX (d bH bH)
abbrev j3:=d hC b3
abbrev j4:=my 4 10 2
abbrev j5:=f (a j3 h6) (b j4 j4)
abbrev j6:=a (g (mz 2 19 1) (f cR (f cR cR))) (a j5 j5)
abbrev bS:=my 5 39 28
abbrev eD:=a (a b9 bK) bL
abbrev eE:=a h3 bK
abbrev j7:=h eE eE
abbrev j8:=D 5 (b j6 j6) (E 5 bS (D 5 bS (B 5 bS (B 5 bS (B 5 bS (E 3 (h (Z 1 0 1 a3 (U aZ)) (a aZ aB)) (l eD j7)))))))
abbrev eF:=my 3 39 13
abbrev j9:=b eF eF
abbrev kA:=f dQ dQ
abbrev kB:=b (my 4 5 5) (mz 4 5 4)
abbrev eG:=a (k aM (Z 4 0 0 (V (U aU)) (V (Z 1 0 0 (V (U a0)) (V (U a0)))))) kB
abbrev bT:=my 2 39 26
abbrev eH:=my 3 39 26
abbrev eI:=mz 3 39 2
abbrev eJ:=f (C 3 j9 (l (h kA eG) (h eG eG))) (g bT (g bT (g bT (g bT (g bT (b eH eI))))))
abbrev eK:=mz 4 7 1
abbrev kC:=b eK eK
abbrev kD:=d a1 a1
abbrev eL:=my 5 15 4
abbrev kE:=k aC (k aC (k aC (j aN bQ)))
abbrev eM:=b (my 5 15 9) (n bQ (n aN kE))
abbrev kF:=f eM eM
abbrev eN:=my 3 15 11
abbrev eO:=B 6 (B 3 eJ eJ) (B 3 eJ (A 3 (j (f (a (b eK kC) (j kD kD)) (b eL (b eL eL))) kF) (j (f (E 3 eN (D 3 eN (B 3 eN (A 3 (k aA dJ) (a (G 3 aA dP) a1))))) eM) kF)))
abbrev kG:=C 12 eO eO
abbrev cS:=my 15 39 15
abbrev bD:=my 2 15 10
abbrev cT:=g bD (g bD (b (my 3 15 10) (mz 3 15 2)))
abbrev kH:=g bD (g bD (g bD (g bD cT)))
abbrev kI:=mz 15 21 5
abbrev kJ:=b cS (b cS cS)
abbrev kK:=my 8 9 3
abbrev kL:=j (g aT hO) (b kK kK)
abbrev kM:=my 2 4 1
abbrev eP:=Z 2 0 0 (V (U b3)) (V (U (d kM kM)))
abbrev cU:=Z 10 0 0 (V (U eP)) (V (U eP))
abbrev eQ:=mz 4 4 3
abbrev eR:=b eQ eQ
abbrev cV:=mz 5 15 2
abbrev kN:=b (my 5 15 6) cV
abbrev kO:=my 6 10 4
abbrev kP:=d cJ (b cJ cJ)
abbrev kQ:=f bR bR
abbrev cW:=my 9 10 7
abbrev eS:=mr 2 6
abbrev kR:=B 3 cW (F 3 hE (F 3 (j a1 a1) (E 3 bF (E 3 b1 (E 2 eS (D 1 eS eS))))))
abbrev kS:=b cW (b cW g1)
abbrev kT:=Z 21 3 3 (V (U (b kR kS))) (V (U (b (B 3 cW kR) kS)))
abbrev eT:=a aR bC
abbrev eU:=a bN aF
abbrev bU:=a aF aF
abbrev kU:=b (mz 3 29 3) (my 3 29 29)
abbrev eV:=a d5 a5
abbrev eW:=h jA (n dV aO)
abbrev kV:=a eW a5
abbrev kW:=D 3 (l (h (f eT eT) (f eU bU)) (C 2 (a bU bU) (h eU eU))) (E 3 eC (B 3 (my 3 119 108) (l (h kU eV) (h kV kV))))
abbrev kX:=C 6 kW kW
abbrev kY:=C 12 kX kX
abbrev a6:=mz 5 5 2
abbrev kZ:=mz 5 10 1
abbrev cX:=a cT cT
abbrev eX:=a iM a4
abbrev cY:=a eX a5
abbrev k0:=l (h kU cY) (h eV eV)
abbrev k1:=D 6 (a (a (a jQ (a (X 15 0 0 a6 (V a6)) (b kZ kZ))) cX) (a cX cX)) (E 6 (my 3 119 104) (D 3 k0 k0))
abbrev k2:=D 6 k1 k1
abbrev k3:=C 12 k2 k2
abbrev xO:=C 96 (A 45 (F 24 (C 12 (D 5 j8 j8) eO) kG) (F 21 kG (C 21 (b (b cS (a (j kH kH) (b kI kI))) (b kJ kJ)) (A 12 (B 6 (F 3 (b kL kL) (f (E 3 (my 4 15 12) (Z 7 1 2 (Z 9 1 0 (U (V (U (b (mr 4 4) eP)))) cU) (U (Z 8 0 2 cU (U (d (C 1 a2 a2) eR)))))) (b kN kN))) (B 3 (F 3 (n b5 (n aX gW)) (F 3 (b kO kO) (j (n (H 3 aD dP) dE) kE))) (F 3 (g kP (b (mz 6 15 3) (f bR kQ))) (f (E 3 d7 (h (D 2 (mz 3 7 2) (E 2 (my 2 7 4) (m hU aH))) (D 1 (mz 3 8 2) (E 1 (my 2 8 5) iJ)))) (b (mz 5 15 3) (g bB kQ)))))) (F 6 kT kT))))) (B 48 (C 24 kY kY) (C 24 k3 k3))
abbrev k4:=mz 4 14 3
abbrev k5:=f aR aR
abbrev k6:=mz 4 7 3
abbrev eY:=m (d (n f6 cP) (b k6 k6)) (a cU cU)
abbrev eZ:=h eY eY
abbrev k7:=mz 4 6 2
abbrev k8:=b (my 4 7 7) (mz 4 7 4)
abbrev k9:=C 1 bN bN
abbrev bV:=mz 4 4 1
abbrev e0:=b bV bV
abbrev bW:=X 12 0 0 (V bV) e0
abbrev lA:=k bV (Z 12 0 0 (V (U bW)) (V (U bW)))
abbrev lB:=mz 4 15 3
abbrev lC:=b lB lB
abbrev lD:=d eR eR
abbrev lE:=mz 4 8 3
abbrev lF:=b lE lE
abbrev lG:=g k9 (a (Z 12 0 0 (U (V (U e0))) (Z 12 0 0 (U (V (U bV))) lD)) (d lF lF))
abbrev lH:=mr 4 6
abbrev lI:=k b3 e0
abbrev e1:=d lI lI
abbrev lJ:=a (Z 14 2 0 (V (U (B 2 c9 (B 1 lH lH)))) (V e1)) (j e1 e1)
abbrev lK:=my 3 4 2
abbrev lL:=mz 6 30 5
abbrev lM:=my 2 59 12
abbrev lN:=my 2 30 5
abbrev lO:=g (a (d lM lM) (a bM (d lN lN))) (a (a (a iO iX) dZ) (b (mz 3 60 1) (my 3 60 20)))
abbrev lP:=b lO lO
abbrev e2:=f lP lP
abbrev lQ:=my 2 59 25
abbrev e3:=a (d lQ lQ) (a (d cN cN) (a bR iF))
abbrev lR:=d e3 e3
abbrev lS:=g e3 (f lR lR)
abbrev lT:=f lS lS
abbrev lU:=f lT lT
abbrev lV:=my 2 59 19
abbrev lW:=my 2 15 6
abbrev lX:=my 2 8 1
abbrev lY:=a dX (d lX lX)
abbrev lZ:=my 2 30 9
abbrev bX:=a (d lV lV) (a (a (d lW lW) lY) (d lZ lZ))
abbrev e4:=a dY dY
abbrev l0:=a (a iQ e4) (a e4 e4)
abbrev l1:=g bX (g bX l0)
abbrev e5:=a dT aF
abbrev l2:=h (h eT e5) (a e5 bU)
abbrev l3:=a (b (mz 3 14 3) (my 3 14 14)) aL
abbrev e6:=a i7 a5
abbrev l4:=C 5 (f l2 l0) (C 3 l2 (l (h l3 cY) (h e6 e6)))
abbrev l5:=C 14 (f (g bX (d bX bX)) (f l1 l1)) (C 7 l4 l4)
abbrev l6:=B 14 l5 l5
abbrev xV:=C 56 (b (f (f (C 14 (A 4 (l (h (d k4 (b k4 k5)) eY) eZ) (l eZ eZ)) (A 7 (A 4 (g (l (a (k aM (b k7 k7)) k8) k9) (a (a lA lA) (d lC lC))) (l lG lG)) (A 3 (l lJ lJ) (b (C 3 (a bP bC) (h (C 1 eA eA) (h k8 (a (Z 3 1 0 (V (U aM)) (V (b lK lK))) cP)))) (b lL lL))))) e2) (f e2 e2)) (b lU lU)) (B 28 l6 l6)
abbrev l7:=Z 3 0 0 (V (U (Z 7 0 0 (V (U j3)) (V (Z 3 0 0 (V (U aP)) (V (U (b b0 b0)))))))) (V (U (Z 4 0 0 (U (V (U eQ))) (V lD))))
abbrev e7:=mz 5 15 1
abbrev e8:=b e7 (b e7 e7)
abbrev l8:=b cV (d d7 kP)
abbrev l9:=a l8 l8
abbrev mA:=mz 5 14 1
abbrev mB:=my 2 29 5
abbrev mC:=my 2 15 0
abbrev mD:=a lY (d mC mC)
abbrev mE:=my 2 30 6
abbrev mF:=a (d mE mE) mD
abbrev mG:=C 5 (a (a (a (a l7 l7) (b (my 5 15 3) e8)) (b (my 5 30 6) (a e8 e8))) (a l9 l9)) (A 3 (B 2 (a (a (b mA mA) cT) cX) (E 2 (a (d mB mB) mD) (h (h dU eW) i8))) (D 3 (f mF mF) (d (h (h eX eX) (a (k aJ dU) aL)) (g iR (a bO bO)))))
abbrev mH:=my 14 20 10
abbrev mI:=d dH dH
abbrev mJ:=C 1 a7 a7
abbrev mK:=my 8 20 10
abbrev mL:=mz 20 30 10
abbrev mM:=D 1 cQ cQ
abbrev mN:=C 3 mM (E 2 cQ mM)
abbrev mO:=my 10 29 10
abbrev mP:=my 10 60 20
abbrev mQ:=mr 2 8
abbrev mR:=a (Z 1 0 1 aQ (U (d mQ cF))) aF
abbrev mS:=C 3 (h (h (a aR (a aQ iI)) e5) (a mR bU)) (l (h l3 e6) (h cY cY))
abbrev mT:=mz 3 29 1
abbrev mU:=d (my 2 15 12) bP
abbrev e9:=h (a jW aF) (a dT jZ)
abbrev mV:=my 7 10 4
abbrev mW:=F 1 (b mV mV) (j (E 1 (d cF cO) (D 1 (my 2 8 6) jY)) d6)
abbrev mX:=h mW mW
abbrev mY:=A 4 (C 3 (g (my 2 59 53) (a (b mT mT) (a mU mU))) (E 2 e9 (D 1 e9 e9))) (l mX mX)
abbrev mZ:=C 7 mY mY
abbrev m0:=g iH iS
abbrev m1:=C 7 (f m0 m0) d0
abbrev m2:=my 20 119 28
abbrev cZ:=h (a aR bP) dS
abbrev m3:=my 3 119 28
abbrev m4:=g (h cZ (a mR bO)) (b m3 m3)
abbrev m5:=D 1 cZ cZ
abbrev m6:=a cM cM
abbrev fA:=C 10 (C 2 m4 m4) (A 5 (C 3 m5 (E 2 cZ m5)) (f (E 3 (h cG cG) (h i6 (a eW aL))) (a m6 m6)))
abbrev c0:=my 3 119 98
abbrev m7:=a bJ cI
abbrev fB:=a m7 m7
abbrev m8:=mz 4 7 2
abbrev fC:=h (b m8 m8) (g mQ cI)
abbrev fD:=h fC fC
abbrev m9:=E 7 c0 (A 4 (B 3 (mz 4 59 3) (l (h k5 fC) fD)) (B 4 (mz 4 60 3) (l fD fD)))
abbrev fE:=C 7 (g c0 (d c0 (b c0 (a (a (a (a aO cI) a5) fB) (a fB fB))))) m9
abbrev fF:=C 7 fE fE
abbrev fG:=my 5 119 21
abbrev x5:=J 252 (K 187 w4 (N (U (V (U xO))))) (N (U (V (U (B 175 xV (B 98 (C 42 (C 25 (C 5 mG mG) (B 10 (A 10 (a (F 5 (b mH mH) (f (C 5 mI (a (E 4 dR (l mJ mJ)) (b (mz 5 10 5) (my 5 10 10)))) (b mK mK))) (b mL mL)) (C 5 mN mN)) (C 10 (a (a (b mO mO) iU) (b mP mP)) (C 5 mS mS)))) (B 14 (C 14 mZ mZ) (C 7 m1 m1))) (B 56 (C 28 (C 14 (b m2 m2) fA) (C 14 fA fA)) (C 28 (C 14 fF fF) (C 14 fF (C 7 fE (f m9 (b fG (b fG fG)))))))))))))
abbrev nA:=a bL bL
abbrev nB:=a (a g2 cC) nA
abbrev fH:=a b9 dJ
abbrev fI:=a (a fH cC) nA
abbrev nC:=l (h nB fI) (h fI fI)
abbrev nD:=my 3 159 106
abbrev nE:=d nC (b nD nD)
abbrev fJ:=my 3 159 53
abbrev c1:=d fJ (b fJ fJ)
abbrev nF:=h fH fH
abbrev fK:=b eI eI
abbrev nG:=D 2 (mz 3 20 2) nF
abbrev fL:=mz 5 5 5
abbrev nH:=b fL (X 0 0 0 (V fL) fL)
abbrev nI:=a nH nH
abbrev nJ:=a nI nI
abbrev fM:=f (l nG nG) (a nJ nJ)
abbrev fN:=a aW aW
abbrev nK:=my 2 5 0
abbrev c2:=a aN (d nK nK)
abbrev fO:=d gG c2
abbrev nL:=a (g bH fN) fO
abbrev fP:=b (my 4 20 10) nL
abbrev fQ:=mz 4 10 1
abbrev c3:=b fQ (d c2 c2)
abbrev nM:=a c3 c3
abbrev fR:=mz 3 3 1
abbrev fS:=mz 3 3 3
abbrev nN:=Z 6 0 0 (U (V (U fR))) (b fS (X 0 0 0 (V fS) fS))
abbrev nO:=n bW (Z 1 0 0 (V (U nN)) (V (U nN)))
abbrev nP:=my 3 10 5
abbrev fT:=h (a (a (a (d bI (b bZ bZ)) (n bW (d iP (b c8 c8)))) fP) (a nM (a nO nO))) (a (a (a (B 1 (my 4 10 6) (g dR (b nP nP))) c3) nM) (a fP fP))
abbrev nQ:=my 2 19 4
abbrev nR:=my 2 10 0
abbrev bE:=d dC dC
abbrev c4:=a aB aB
abbrev c5:=a (a a3 bE) c4
abbrev bY:=g (mz 2 39 1) (a cR mI)
abbrev nS:=a fN fN
abbrev c6:=d aM aU
abbrev nT:=g f2 aG
abbrev nU:=my 3 5 3
abbrev nV:=b nU nU
abbrev nW:=d nV nV
abbrev nX:=X 15 0 0 (V a6) (b a6 (Z 3 0 0 (V (U h8)) (V (k a0 (X 6 0 0 (V fR) fR)))))
abbrev nY:=g fQ (d fQ c3)
abbrev nZ:=a (a (d (k c6 (a nT nT)) (a nW nW)) (j nX nX)) (a nY nY)
abbrev n0:=l (h (d (d (a (d nQ nQ) (a c2 (d nR nR))) c5) (d bY (b eH eH))) (a (D 1 (a fO fO) (a (B 1 dN (k a2 kC)) (a bW (d bA bA)))) (d nL (d nS nS)))) (h nZ nZ)
abbrev n1:=B 9 (C 15 (C 3 nE nE) (E 15 c1 (A 8 (A 4 (f (d (l eD nF) fK) (d fK fK)) fM) (A 4 fM fM)))) (C 6 (E 2 fT (D 1 fT fT)) (C 3 n0 n0))
abbrev n2:=my 15 159 106
abbrev fU:=m gY aY
abbrev aS:=a aB bE
abbrev fV:=m i0 bE
abbrev n3:=h (h c5 (a (a fU aB) aS)) (a (a fV c4) (a aS aS))
abbrev fW:=D 2 n3 n3
abbrev c7:=C 8 (C 4 nC fW) (C 4 fW fW)
abbrev n4:=B 30 c7 (B 15 c7 c7)
abbrev n5:=f c1 c1
abbrev n6:=my 3 79 29
abbrev n7:=h c5 (a (a fU bE) aS)
abbrev n8:=my 8 79 29
abbrev n9:=f (C 2 (b n6 n6) (C 1 n7 n7)) (b n8 n8)
abbrev fX:=my 7 79 29
abbrev oA:=b fX fX
abbrev oB:=a (d aE aE) aB
abbrev oC:=m aZ bE
abbrev oD:=a cH cH
abbrev fY:=a eE bL
abbrev oE:=a cL cL
abbrev oF:=a oE oE
abbrev oG:=my 5 79 50
abbrev oH:=b oG oG
abbrev oI:=my 6 79 24
abbrev oJ:=my 3 79 24
abbrev oK:=mz 4 4 2
abbrev oL:=a aK aK
abbrev oM:=a oL oL
abbrev oN:=d bY bY
abbrev oO:=b a6 (b a6 a6)
abbrev oP:=j oO oO
abbrev oQ:=a oP oP
abbrev fZ:=b b6 b6
abbrev oR:=d b6 fZ
abbrev oS:=k cH (Z 6 0 0 (V (U oR)) (V (U oR)))
abbrev oT:=j oS oS
abbrev oU:=a oT oT
abbrev oV:=A 3 (f (g bY (d bY (d eF j9))) (f oN oN)) (f (g (h (h cB cB) fY) (a oQ oQ)) (a oU oU))
abbrev oW:=mz 7 39 2
abbrev oX:=my 2 5 4
abbrev oY:=g oX (d oX cD)
abbrev oZ:=a oY oY
abbrev o0:=a oZ oZ
abbrev o1:=Z 2 0 0 (U (V (U aI))) aV
abbrev o2:=mz 2 11 1
abbrev o3:=a (a (a o1 o1) (d o2 o2)) aS
abbrev o4:=mz 4 5 2
abbrev o5:=mz 4 10 2
abbrev o6:=h (d o3 o3) (a (a (a (k aM (Z 4 0 0 (V (U aU)) (V g7))) (b o4 o4)) (b o5 o5)) (d aS aS))
abbrev o7:=D 15 (B 5 (B 2 n9 n9) (C 5 (b fX (b oA oA)) (d (b (E 3 (h (h oB oC) (a (m fU bE) aS)) (l (a eD (a oD oD)) (h fY fY))) (a (g c5 nB) (a oF oF))) (b oH oH)))) (B 6 (B 3 (C 6 (b oI oI) (C 6 (b oJ oJ) (A 3 (C 3 (a oB c4) (l (h kA (a (k aM (b oK oK)) kB)) (C 1 fV fV))) (f (h j7 (a cB cC)) (a oM oM))))) oV) (B 3 (C 2 (h (b oW oW) (f (D 1 (my 2 40 32) (a oC c4)) (a o0 o0))) (C 1 o6 o6)) oV))
abbrev o8:=mz 5 6 2
abbrev o9:=b o8 o8
abbrev pA:=b cV cV
abbrev pB:=g bB d8
abbrev pC:=a pB pB
abbrev f0:=b pC pC
abbrev pD:=f (g (a (A 3 (b o9 o9) (G 3 (d fZ fZ) (B 3 (mz 5 6 3) (E 3 (mz 3 6 2) (B 3 (my 4 6 3) (G 2 c6 (Z 1 1 1 (V (U c6)) (V (U c6))))))))) (b pA pA)) (b (my 5 30 24) f0)) (b (my 10 30 24) (f f0 f0))
abbrev pE:=B 3 pD pD
abbrev pF:=D 6 pE pE
abbrev pG:=F 12 pF pF
abbrev f1:=A 48 (D 24 o7 o7) (A 24 pG pG)
lemma yH:M 119 159 36 971 612 0 8476 0 0 0 0:=K 453 x5 (N (V (U (C 192 (C 96 (D 105 (B 30 n1 n1) (D 60 (B 45 (b n2 n2) n4) (B 45 (b c7 (f c1 (f n5 n5))) n4))) f1) (C 96 f1 f1)))))


theorem first0 : Masked.Aug Masked.firstMask 75 73 4 82 21 0 1932 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact yG

theorem second1 : Masked.Aug Masked.secondMask 119 159 36 971 612 0 8476 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact yH

end CriticalTensor.GapTransfers.SeedsUpper44X71

/- # Upper unit start at deficit 44 and shift 71 -/

namespace CriticalTensor.GapTransfers

theorem upper_44_71 : Spans 159 194 350 15401 := by
  refine upper_cyclic29 (d:=44) (x:=71) (y:=106)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper44X71.second1
  exact upper_head29 (N:=75) (B:=73) (h:=4) (R:=82) (g:=21)
    (t:=12) (r:=33) (G:=2014) (p:=17) (X:=36) 16 14 58
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper44X71.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper46X71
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
abbrev a:=@A 0
abbrev b:=@J 0
abbrev c:=@B 0
abbrev d:=@I 0
abbrev e:=@D 0
abbrev f:=@E 0
abbrev g:=@A 1
abbrev h:=@K 0
abbrev i:=@C 0
abbrev j:=@F 0
abbrev k:=@G 0

lemma kO:M 3 1 3 0 0 4 0 1 0 0 0:=Q rfl
lemma kP:M 3 1 3 0 0 4 0 1 0 1 0:=Q rfl
lemma kQ:M 3 1 3 0 1 4 0 1 0 2 0:=Q rfl
lemma kR:M 3 1 3 0 0 4 1 1 0 3 0:=Q rfl
lemma kS:M 3 1 3 0 1 4 0 1 0 4 0:=Q rfl
lemma kT:M 3 1 3 0 0 4 1 1 0 5 0:=Q rfl
lemma kU:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma kV:M 3 1 3 0 1 4 0 1 0 7 0:=Q rfl
lemma kW:M 3 1 3 0 0 4 1 1 0 8 0:=Q rfl
lemma kX:M 3 1 3 0 1 4 0 1 0 9 0:=Q rfl
lemma kY:M 3 1 3 0 0 4 1 1 0 10 0:=Q rfl
lemma kZ:M 3 1 3 0 1 4 0 1 0 11 0:=Q rfl
lemma k0:M 3 1 3 0 1 4 0 1 0 12 0:=Q rfl
lemma k1:M 3 1 3 0 0 4 1 1 0 13 0:=Q rfl
lemma k2:M 3 1 3 0 1 4 0 1 0 14 0:=Q rfl
lemma k3:M 3 1 3 0 0 4 1 1 0 15 0:=Q rfl
lemma k4:M 3 1 3 0 1 4 0 1 0 16 0:=Q rfl
lemma k5:M 3 1 3 0 0 4 1 1 0 17 0:=Q rfl
lemma k6:M 3 1 3 0 1 4 0 1 0 18 0:=Q rfl
lemma k7:M 3 1 3 0 1 4 0 1 0 19 0:=Q rfl
lemma k8:M 3 1 3 0 1 4 0 1 0 20 0:=Q rfl
lemma k9:M 3 1 3 0 1 4 0 1 0 21 0:=Q rfl
lemma lA:M 3 1 3 0 0 4 1 1 0 22 0:=Q rfl
lemma lB:M 3 1 3 0 1 4 0 1 0 23 0:=Q rfl
lemma lC:M 3 1 3 0 1 4 0 1 0 24 0:=Q rfl
lemma lD:M 3 1 3 0 1 4 0 1 0 25 0:=Q rfl
lemma lE:M 3 1 3 0 0 4 1 1 0 26 0:=Q rfl
lemma lF:M 3 1 3 0 1 4 0 1 0 27 0:=Q rfl
lemma lG:M 3 1 3 0 0 4 1 1 0 28 0:=Q rfl
lemma lH:M 3 1 3 0 1 4 0 1 0 29 0:=Q rfl
lemma lI:M 3 1 3 0 1 4 0 1 0 30 0:=Q rfl
lemma lJ:M 3 1 3 0 0 4 1 1 0 31 0:=Q rfl
lemma lK:M 3 1 3 0 1 4 0 1 0 32 0:=Q rfl
lemma lL:M 3 1 3 0 0 4 1 1 0 33 0:=Q rfl
lemma lM:M 3 1 3 0 1 4 0 1 0 34 0:=Q rfl
lemma lN:M 3 1 3 0 1 4 0 1 0 35 0:=Q rfl
lemma lO:M 3 1 3 0 0 4 1 1 0 36 0:=Q rfl
lemma lP:M 3 1 3 0 1 4 0 1 0 37 0:=Q rfl
lemma lQ:M 3 1 3 0 0 4 1 1 0 38 0:=Q rfl
lemma lR:M 3 1 3 0 1 4 0 1 0 39 0:=Q rfl
lemma lS:M 3 1 3 0 0 4 1 1 0 40 0:=Q rfl
lemma lT:M 3 1 3 0 1 4 0 1 0 41 0:=Q rfl
lemma lU:M 3 1 3 0 1 4 0 1 0 42 0:=Q rfl
lemma lV:M 3 1 3 0 1 4 0 1 0 43 0:=Q rfl
lemma lW:M 3 1 3 0 1 4 0 1 0 44 0:=Q rfl
lemma lX:M 3 1 3 0 0 4 1 1 0 45 0:=Q rfl
lemma lY:M 3 46 1 0 40 0 16 1 0 0 3:=R rfl
lemma lZ:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma l0:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev b5:=mr 2 2
abbrev aI:=mz 2 2 1
abbrev aU:=mz 2 7 1
abbrev aV:=e aU aU
abbrev aA:=mz 2 3 1
abbrev aE:=e aA aA
abbrev bK:=Z 2 0 0 (U aE) aE
abbrev bL:=mz 2 6 1
abbrev aC:=e bL bL
abbrev aW:=a bK aC
abbrev dZ:=my 2 23 9
abbrev bM:=mz 2 11 1
abbrev d0:=mz 2 2 2
abbrev b6:=X 0 0 0 d0 (V d0)
lemma aB:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aX:=k b6 aB
abbrev aO:=my 2 6 3
abbrev d1:=e aO aO
abbrev d2:=a aX d1
abbrev aY:=mr 2 6
abbrev aJ:=Z 3 0 0 (V (U aA)) (V aB)
abbrev aP:=j aJ aJ
abbrev d3:=f aY aP
abbrev d4:=mz 4 6 1
lemma l1:M 3 1 2 0 0 3 0 1 5 0 0:=Q rfl
lemma l2:M 3 1 2 0 0 3 0 1 5 1 0:=Q rfl
lemma l3:M 3 2 1 0 0 0 3 1 8 0 0:=R rfl
lemma l4:M 3 2 1 0 0 0 3 1 8 0 1:=R rfl
abbrev d5:=my 2 3 0
abbrev b7:=a aB (e d5 d5)
abbrev b8:=mz 4 6 2
abbrev d6:=c b8 b8
abbrev a4:=c (mz 3 5 3) (my 3 5 5)
abbrev d7:=H 0 aB a4
abbrev d8:=i d7 d7
abbrev a5:=mr 2 4
abbrev a6:=my 2 4 2
abbrev d9:=e a6 a6
abbrev aD:=Z 2 0 0 (U (V (U aI))) b6
abbrev aQ:=Z 1 0 0 (V (U aD)) (V (U aD))
abbrev b9:=j (f a5 d9) aQ
abbrev eA:=my 3 4 3
abbrev aZ:=k aA aJ
abbrev cA:=c eA aZ
abbrev bN:=c (mz 3 4 3) (my 3 4 4)
abbrev eB:=Z 8 0 0 (V (U (e eA cA))) (V (U (e bN bN)))
abbrev cB:=my 2 4 3
abbrev aF:=j aB aB
abbrev bO:=c (mz 3 12 3) (my 3 12 12)
abbrev eC:=a (g (e a4 a4) (k (D 1 cB (k b5 aD)) (e aF aF))) (e bO bO)
lemma mB:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma mC:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma mD:M 3 1 2 0 0 3 0 1 13 0 0:=Q rfl
lemma mE:M 3 1 2 0 0 3 0 1 13 1 0:=Q rfl
lemma mF:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma mG:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
lemma mH:M 2 1 2 0 0 2 0 1 18 0 0:=Q rfl
lemma mI:M 2 1 2 0 0 2 0 1 18 1 0:=Q rfl
lemma mJ:M 3 2 1 0 0 0 3 1 20 0 0:=R rfl
lemma mK:M 3 2 1 0 0 0 3 1 20 0 1:=R rfl
abbrev bP:=my 2 12 6
abbrev eD:=c (my 4 6 3) b8
abbrev aK:=e bL aO
abbrev aR:=Y 3 0 0 bK (U aK)
abbrev cC:=f aK aR
abbrev aG:=mr 2 3
abbrev bQ:=e aG aA
abbrev a7:=Z 1 1 0 (U bQ) aE
abbrev eE:=mz 6 6 3
abbrev eF:=H 0 (f a7 eD) (X 18 0 0 (V eE) eE)
abbrev eG:=F 1 eF eF
abbrev eH:=j aD aD
abbrev eI:=mz 6 6 2
abbrev cD:=mz 6 12 3
abbrev eJ:=my 3 46 23
abbrev eK:=mz 2 23 1
abbrev eL:=e bP bP
abbrev cE:=a d2 eL
abbrev eM:=i cE cE
abbrev eN:=f eK (i eM eM)
lemma mO:M 2 2 1 0 0 0 2 1 23 0 0:=R rfl
lemma mP:M 2 2 1 0 0 0 2 1 23 0 1:=R rfl
lemma mQ:M 2 2 1 0 0 0 2 1 25 0 0:=R rfl
lemma mR:M 2 2 1 0 0 0 2 1 25 0 1:=R rfl
lemma mS:M 2 2 1 0 0 0 2 1 27 0 0:=R rfl
lemma mT:M 2 2 1 0 0 0 2 1 27 0 1:=R rfl
lemma mU:M 3 2 1 0 0 0 3 1 29 0 0:=R rfl
lemma mV:M 3 2 1 0 0 0 3 1 29 0 1:=R rfl
lemma mW:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma mX:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
lemma mY:M 2 2 1 0 0 0 2 1 34 0 0:=R rfl
lemma mZ:M 2 2 1 0 0 0 2 1 34 0 1:=R rfl
lemma m0:M 2 2 1 0 0 0 2 1 36 0 0:=R rfl
lemma m1:M 2 2 1 0 0 0 2 1 36 0 1:=R rfl
lemma m2:M 2 2 1 0 0 0 2 1 38 0 0:=R rfl
lemma m3:M 2 2 1 0 0 0 2 1 38 0 1:=R rfl
lemma m4:M 2 2 1 0 0 0 2 1 40 0 0:=R rfl
lemma m5:M 2 2 1 0 0 0 2 1 40 0 1:=R rfl
lemma m6:M 2 2 1 0 0 0 2 1 42 0 0:=R rfl
lemma m7:M 2 2 1 0 0 0 2 1 42 0 1:=R rfl
lemma m8:M 3 2 1 0 0 0 3 1 44 0 0:=R rfl
lemma m9:M 3 2 1 0 0 0 3 1 44 0 1:=R rfl
abbrev eO:=my 2 24 12
abbrev bR:=j cA cA
abbrev a8:=a bR bR
abbrev a9:=Z 1 1 0 (U (e aY bL)) aC
abbrev bA:=Z 2 0 0 aC (U aC)
abbrev eP:=a a9 bA
abbrev cF:=a aR aR
abbrev eQ:=f eP (a cF cF)
abbrev eR:=my 4 12 9
abbrev eS:=C 2 (e a8 a8) (D 2 a8 (B 2 eR (C 1 a9 a9)))
abbrev cG:=a cC cC
abbrev eT:=a cG cG
abbrev cH:=f a9 cF
abbrev eU:=C 2 (i (f eP (f (my 2 24 18) (a bA bA))) eT) (C 2 eT (g cH cH))
lemma nB:M 2 1 2 0 0 2 0 1 47 0 0:=Q rfl
lemma nC:M 2 1 2 0 0 2 0 1 47 1 0:=Q rfl
lemma nD:M 3 2 1 0 0 0 3 1 49 0 0:=R rfl
lemma nE:M 3 2 1 0 0 0 3 1 49 0 1:=R rfl
lemma nF:M 2 2 1 0 0 0 2 1 52 0 0:=R rfl
lemma nG:M 2 2 1 0 0 0 2 1 52 0 1:=R rfl
lemma nH:M 2 2 1 0 0 0 2 1 54 0 0:=R rfl
lemma nI:M 2 2 1 0 0 0 2 1 54 0 1:=R rfl
lemma nJ:M 3 1 2 0 0 3 0 1 56 0 0:=Q rfl
lemma nK:M 3 1 2 0 0 3 0 1 56 1 0:=Q rfl
lemma nL:M 2 1 2 0 0 2 0 1 59 0 0:=Q rfl
lemma nM:M 2 1 2 0 0 2 0 1 59 1 0:=Q rfl
lemma nN:M 3 2 1 0 0 0 3 1 61 0 0:=R rfl
lemma nO:M 3 2 1 0 0 0 3 1 61 0 1:=R rfl
lemma nP:M 2 2 1 0 0 0 2 1 64 0 0:=R rfl
lemma nQ:M 2 2 1 0 0 0 2 1 64 0 1:=R rfl
lemma nR:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma nS:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma nT:M 3 2 1 0 0 0 3 1 68 0 0:=R rfl
lemma nU:M 3 2 1 0 0 0 3 1 68 0 1:=R rfl
lemma nV:M 2 1 2 0 0 2 0 1 71 0 0:=Q rfl
lemma nW:M 2 1 2 0 0 2 0 1 71 1 0:=Q rfl
lemma nX:M 3 2 1 0 0 0 3 1 73 0 0:=R rfl
lemma nY:M 3 2 1 0 0 0 3 1 73 0 1:=R rfl
lemma nZ:M 2 2 1 0 0 0 2 1 76 0 0:=R rfl
lemma n0:M 2 2 1 0 0 0 2 1 76 0 1:=R rfl
lemma n1:M 2 1 2 0 0 2 0 1 78 0 0:=Q rfl
lemma n2:M 2 1 2 0 0 2 0 1 78 1 0:=Q rfl
lemma n3:M 3 2 1 0 0 0 3 1 80 0 0:=R rfl
lemma n4:M 3 2 1 0 0 0 3 1 80 0 1:=R rfl
lemma n5:M 2 1 2 0 0 2 0 1 83 0 0:=Q rfl
lemma n6:M 2 1 2 0 0 2 0 1 83 1 0:=Q rfl
lemma n7:M 3 2 1 0 0 0 3 1 85 0 0:=R rfl
lemma n8:M 3 2 1 0 0 0 3 1 85 0 1:=R rfl
lemma n9:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma oA:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma oB:M 2 1 2 0 0 2 0 1 90 0 0:=Q rfl
lemma oC:M 2 1 2 0 0 2 0 1 90 1 0:=Q rfl
lemma oD:M 3 2 1 0 0 0 3 1 92 0 0:=R rfl
lemma oE:M 3 2 1 0 0 0 3 1 92 0 1:=R rfl
abbrev eV:=a aD aD
abbrev eW:=a eV eV
abbrev bS:=a (a (a a7 aC) bA) (a eW eW)
abbrev eX:=f aY aK
abbrev cI:=j aP aP
abbrev cJ:=a cI cI
abbrev bB:=a aJ aJ
abbrev eY:=a bB bB
abbrev eZ:=a eY eY
abbrev cK:=j aZ aZ
abbrev e0:=j aK cK
abbrev e1:=a e0 e0
abbrev cL:=k aA bB
abbrev e2:=H 0 (f aO cK) (i cL cL)
abbrev cM:=e b5 aI
abbrev bT:=a (Z 1 0 1 (V (U aI)) (U cM)) aE
abbrev e3:=Z 1 1 0 (U bT) aC
abbrev bU:=mz 2 4 1
abbrev bC:=e bU bU
abbrev e4:=j (f a5 bC) aQ
abbrev e5:=i bK aR
abbrev e6:=my 2 6 6
abbrev aL:=H 0 aB aF
abbrev e7:=f e6 aL
abbrev e8:=a (a e5 e5) (f aW (a aR e7))
abbrev bD:=a aP aP
abbrev e9:=i bD bD
abbrev fA:=j e9 e9
abbrev fB:=Z 1 1 0 (U a7) aC
abbrev fC:=e cB (e bU a6)
abbrev cN:=j fC fC
abbrev fD:=i (f fB (a cN cN)) cJ
abbrev fE:=my 2 48 30
abbrev fF:=e aK b7
abbrev fG:=a (f aO aP) fF
abbrev fH:=a fG fG
abbrev fI:=H 0 bQ aZ
abbrev fJ:=k aG aF
abbrev fK:=a aW aW
abbrev fL:=i fB (c (mz 4 12 3) eR)
abbrev fM:=a (Z 0 0 1 (V (Z 2 0 0 (U (V (U aI))) (V (U aI)))) (U (e a5 a6))) aK
abbrev cO:=k aA aZ
abbrev fN:=k aA cO
abbrev fO:=i fN fN
abbrev fP:=a fO fO
abbrev fQ:=H 1 (C 1 fL fL) (i (i (D 1 (my 2 12 8) fM) (c (my 3 12 8) (mz 3 12 2))) fP)
abbrev fR:=Z 3 0 0 (V (U aK)) (V fF)
abbrev cP:=a a4 aL
abbrev fS:=i cP cP
abbrev fT:=i cH cG
abbrev fU:=C 2 (a (i (f a9 (e (my 2 12 9) (e (mz 2 12 1) bP))) (j fR fR)) (j fS fS)) (F 1 fT fT)
abbrev oL:=I 25 (I 12 (I 6 (I 4 (I 2 (h (b (b (b (b kO (b kP (b kQ kR))) (b (b kS kT) (b kU (b kV (b kW (b kX kY)))))) (b (b kZ (b k0 (b k1 (b k2 k3)))) (b (b k4 k5) (b k6 (b k7 (b k8 (b k9 lA))))))) (b (b (b lB (b lC (b lD lE))) (b (b lF lG) (b lH (b lI (b lJ (b lK lL)))))) (b (b lM (b lN (b lO (b lP lQ)))) (b (b lR lS) (b lT (b lU (b lV (b lW lX)))))))) lY) (J 1 (h (b (b (b (J 1 (b lZ l0) (N (U b5))) (N (U aI))) (N (V aV))) (N (V aW))) (N (V (U (e dZ dZ))))) (N (V (g (f bM (f bM d2)) (a d3 (c d4 d4))))))) (J 2 (J 2 (b (b (h (d (b l1 l2) (h l3 l4)) (N (U (V (U b7))))) (N (U (V d6)))) (N (V (U (c d8 d8))))) (N (V (U (f (g b9 b9) (a eB eB)))))) (N (V (U (D 1 eC eC)))))) (h (J 3 (J 2 (b (J 1 (d (d (h mB mC) (b mD mE)) (d (b mF mG) (d (b mH mI) (h mJ mK)))) (N (U (V (e (mr 2 12) bP))))) (N (U (V (U (H 0 eD (Z 3 0 0 (V (U aK)) (V cC)))))))) (N (V (U eG)))) (N (V (U (g eG (i (H 0 (i a7 (j eH eH)) (c eI eI)) (c cD (my 6 12 6)))))))) (N (V (U (i (c eJ eJ) (a eN eN))))))) (J 6 (J 4 (J 2 (b (h (d (d (h mO mP) (d (h mQ mR) (d (h mS mT) (h mU mV)))) (d (d (h mW mX) (h mY mZ)) (d (h m0 m1) (d (h m2 m3) (d (h m4 m5) (d (h m6 m7) (h m8 m9))))))) (N (U (V (e eO eO))))) (N (U (V (a a8 a8))))) (N (U (V (U (B 1 eQ eQ)))))) (N (U (V (U (A 2 eS eS)))))) (N (U (V (U (B 3 eU eU))))))) (K 15 (J 5 (J 3 (J 1 (J 1 (d (d (d (d (b nB nC) (h nD nE)) (d (h nF nG) (d (h nH nI) (b nJ nK)))) (d (d (b nL nM) (h nN nO)) (d (h nP nQ) (d (b nR nS) (h nT nU))))) (d (d (d (b nV nW) (h nX nY)) (d (h nZ n0) (d (b n1 n2) (h n3 n4)))) (d (d (b n5 n6) (h n7 n8)) (d (h n9 oA) (d (b oB oC) (h oD oE)))))) (N (U (V bS)))) (N (U (V (U (a (a (a (j eX aP) cI) cJ) (i eZ eZ))))))) (N (U (V (U (i (E 2 bS (D 1 bS bS)) (a (a e1 e1) (a e2 (c cD cD))))))))) (N (U (V (U (A 2 (i (i (E 3 (a bA aW) (g (D 1 e3 e3) (a e4 d6))) (a e2 cJ)) (i e8 e8)) (C 2 (a fA fA) (g fD fD)))))))) (N (U (V (U (C 6 (C 6 (C 3 (f fE (a fH fH)) (i (g (A 2 bO (g fI fI)) (a (a fJ cL) bO)) (f fE (a fK fK)))) (A 3 fQ fQ)) (A 3 fU fU)))))))
lemma oM:M 3 1 3 0 1 4 0 1 0 46 0:=Q rfl
lemma oN:M 3 1 3 0 1 4 0 1 0 47 0:=Q rfl
lemma oO:M 3 1 3 0 1 4 0 1 0 48 0:=Q rfl
lemma oP:M 3 1 3 0 0 4 1 1 0 49 0:=Q rfl
lemma oQ:M 3 1 3 0 1 4 0 1 0 50 0:=Q rfl
lemma oR:M 3 1 3 0 0 4 1 1 0 51 0:=Q rfl
lemma oS:M 3 1 3 0 1 4 0 1 0 52 0:=Q rfl
lemma oT:M 3 1 3 0 1 4 0 1 0 53 0:=Q rfl
lemma oU:M 3 1 3 0 1 4 0 1 0 54 0:=Q rfl
lemma oV:M 3 1 3 0 1 4 0 1 0 55 0:=Q rfl
lemma oW:M 3 1 3 0 0 4 1 1 0 56 0:=Q rfl
lemma oX:M 3 1 3 0 1 4 0 1 0 57 0:=Q rfl
lemma oY:M 3 1 3 0 1 4 0 1 0 58 0:=Q rfl
lemma oZ:M 3 1 3 0 0 4 1 1 0 59 0:=Q rfl
lemma o0:M 3 1 3 0 1 4 0 1 0 60 0:=Q rfl
lemma o1:M 3 1 3 0 0 4 1 1 0 61 0:=Q rfl
lemma o2:M 3 1 3 0 1 4 0 1 0 62 0:=Q rfl
lemma o3:M 3 1 3 0 0 4 1 1 0 63 0:=Q rfl
lemma o4:M 3 1 3 0 1 4 0 1 0 64 0:=Q rfl
lemma o5:M 3 1 3 0 1 4 0 1 0 65 0:=Q rfl
lemma o6:M 3 1 3 0 1 4 0 1 0 66 0:=Q rfl
lemma o7:M 3 1 3 0 1 4 0 1 0 67 0:=Q rfl
lemma o8:M 3 1 3 0 0 4 1 1 0 68 0:=Q rfl
lemma o9:M 3 1 3 0 1 4 0 1 0 69 0:=Q rfl
lemma pA:M 3 1 3 0 1 4 0 1 0 70 0:=Q rfl
lemma pB:M 3 1 3 0 0 4 1 1 0 71 0:=Q rfl
lemma pC:M 3 1 3 0 1 4 0 1 0 72 0:=Q rfl
lemma pD:M 3 1 3 0 0 4 1 1 0 73 0:=Q rfl
lemma pE:M 3 1 3 0 1 4 0 1 0 74 0:=Q rfl
lemma pF:M 3 1 3 0 0 4 1 1 0 75 0:=Q rfl
lemma pG:M 3 1 3 0 1 4 0 1 0 76 0:=Q rfl
lemma pH:M 3 1 3 0 1 4 0 1 0 77 0:=Q rfl
lemma pI:M 3 1 3 0 1 4 0 1 0 78 0:=Q rfl
lemma pJ:M 3 1 3 0 1 4 0 1 0 79 0:=Q rfl
lemma pK:M 3 1 3 0 0 4 1 1 0 80 0:=Q rfl
lemma pL:M 3 1 3 0 1 4 0 1 0 81 0:=Q rfl
lemma pM:M 3 1 3 0 1 4 0 1 0 82 0:=Q rfl
lemma pN:M 3 1 3 0 0 4 1 1 0 83 0:=Q rfl
lemma pO:M 3 1 3 0 1 4 0 1 0 84 0:=Q rfl
lemma pP:M 3 1 3 0 0 4 1 1 0 85 0:=Q rfl
lemma pQ:M 3 1 3 0 1 4 0 1 0 86 0:=Q rfl
lemma pR:M 3 1 3 0 0 4 1 1 0 87 0:=Q rfl
lemma pS:M 3 1 3 0 1 4 0 1 0 88 0:=Q rfl
lemma pT:M 3 1 3 0 1 4 0 1 0 89 0:=Q rfl
lemma pU:M 3 1 3 0 1 4 0 1 0 90 0:=Q rfl
lemma pV:M 3 1 3 0 1 4 0 1 0 91 0:=Q rfl
lemma pW:M 3 1 3 0 0 4 1 1 0 92 0:=Q rfl
abbrev fV:=my 2 23 8
abbrev fW:=a (e fV fV) (a eL (a d1 b7))
abbrev fX:=e fW fW
abbrev fY:=i fX fX
abbrev fZ:=mz 3 3 1
abbrev f0:=c (mz 3 12 1) (my 3 12 4)
abbrev f1:=a (a (a (X 6 0 0 (V fZ) fZ) (a aQ aQ)) f0) (a bD bD)
abbrev f2:=i f1 f1
abbrev f3:=i f2 f2
abbrev bV:=my 2 10 5
abbrev cQ:=mz 2 10 1
abbrev a0:=e cQ cQ
abbrev cR:=f bV a0
abbrev f4:=k (my 2 3 2) cR
abbrev f5:=E 2 aG (D 1 aG aG)
abbrev cS:=H 3 aB (G 3 aA f5)
abbrev cT:=a cO cO
abbrev f6:=a cT (c (mz 3 13 3) (my 3 13 13))
abbrev cU:=f b9 (e aR aR)
abbrev f7:=g cU cU
abbrev f8:=A 4 (e (A 3 (e f4 f4) (D 3 bD (a cS bB))) (e f6 f6)) (A 2 f7 f7)
abbrev f9:=C 7 f8 f8
abbrev gA:=mz 3 3 2
abbrev gB:=c (mz 3 6 3) (my 3 6 6)
abbrev gC:=my 3 23 7
abbrev gD:=my 5 6 3
abbrev gE:=mz 6 6 6
abbrev gF:=my 6 23 10
abbrev gG:=a cU (e bR bR)
abbrev gH:=C 1 gG gG
abbrev gI:=e (mz 3 23 2) (f eK cE)
abbrev gJ:=X 3 0 0 gA (V aJ)
abbrev cV:=a gJ gJ
abbrev gK:=e (my 3 6 3) aL
abbrev gL:=a cV cV
abbrev gM:=B 3 (my 6 47 30) (A 3 (i gI gI) (a (a (f (B 3 (my 3 6 4) cS) cV) (e gK gK)) (i gL gL)))
abbrev cW:=C 3 gM gM
lemma uU:M 95 93 4 103 39 0 2922 1 0 0 0:=J 54 oL (I 26 (I 28 (d (d (h (b (b (b (b oM (b oN (b oO oP))) (b (b oQ oR) (b oS (b oT (b oU (b oV oW)))))) (b (b oX (b oY (b oZ (b o0 o1)))) (b (b o2 o3) (b o4 (b o5 (b o6 (b o7 o8))))))) (b (b (b o9 (b pA (b pB (b pC pD)))) (b (b pE pF) (b pG (b pH (b pI (b pJ pK)))))) (b (b pL (b pM (b pN (b pO pP)))) (b (b pQ pR) (b pS (b pT (b pU (b pV pW)))))))) (N (V (U (my 3 47 42))))) (N (V (U (c fY fY))))) (N (V (U (c f3 f3))))) (N (V (U (C 14 f9 f9))))) (N (U (V (U (F 12 (C 6 (A 4 (B 3 (i (i (g cP (a (a (X 2 1 0 (V (ml 3 3 1 2 0 1)) gA) aJ) gB)) (c gC gC)) (a (H 0 (c gD gD) (X 0 0 0 gE (V gE))) fP)) (i (A 3 (c (my 6 11 11) (mz 6 11 6)) (C 3 aW (g (C 1 bT bT) e4))) (c gF gF))) (F 2 gH gH)) cW) (C 6 cW cW)))))))
lemma qC:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma qD:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
lemma qE:M 2 1 2 0 0 2 0 0 2 0 0:=Q rfl
lemma qF:M 2 1 2 0 0 2 0 0 2 1 0:=Q rfl
lemma qG:M 3 2 1 0 0 0 3 0 4 0 0:=R rfl
lemma qH:M 3 2 1 0 0 0 3 0 4 0 1:=R rfl
lemma qI:M 2 1 2 0 0 2 0 0 7 0 0:=Q rfl
lemma qJ:M 2 1 2 0 0 2 0 0 7 1 0:=Q rfl
lemma qK:M 2 1 2 0 0 2 0 0 9 0 0:=Q rfl
lemma qL:M 2 1 2 0 0 2 0 0 9 1 0:=Q rfl
lemma qM:M 3 2 1 0 0 0 3 0 11 0 0:=R rfl
lemma qN:M 3 2 1 0 0 0 3 0 11 0 1:=R rfl
lemma qO:M 2 2 1 0 0 0 2 0 14 0 0:=R rfl
lemma qP:M 2 2 1 0 0 0 2 0 14 0 1:=R rfl
lemma qQ:M 2 2 1 0 0 0 2 0 16 0 0:=R rfl
lemma qR:M 2 2 1 0 0 0 2 0 16 0 1:=R rfl
lemma qS:M 3 1 2 0 0 3 0 0 18 0 0:=Q rfl
lemma qT:M 3 1 2 0 0 3 0 0 18 1 0:=Q rfl
lemma qU:M 2 2 1 0 0 0 2 0 21 0 0:=R rfl
lemma qV:M 2 2 1 0 0 0 2 0 21 0 1:=R rfl
lemma qW:M 2 2 1 0 0 0 2 0 23 0 0:=R rfl
lemma qX:M 2 2 1 0 0 0 2 0 23 0 1:=R rfl
lemma qY:M 3 1 2 0 0 3 0 0 25 0 0:=Q rfl
lemma qZ:M 3 1 2 0 0 3 0 0 25 1 0:=Q rfl
lemma q0:M 2 2 1 0 0 0 2 0 28 0 0:=R rfl
lemma q1:M 2 2 1 0 0 0 2 0 28 0 1:=R rfl
lemma q2:M 2 2 1 0 0 0 2 0 30 0 0:=R rfl
lemma q3:M 2 2 1 0 0 0 2 0 30 0 1:=R rfl
lemma q4:M 3 1 2 0 0 3 0 0 32 0 0:=Q rfl
lemma q5:M 3 1 2 0 0 3 0 0 32 1 0:=Q rfl
lemma q6:M 2 2 1 0 0 0 2 0 35 0 0:=R rfl
lemma q7:M 2 2 1 0 0 0 2 0 35 0 1:=R rfl
lemma q8:M 2 2 1 0 0 0 2 0 37 0 0:=R rfl
lemma q9:M 2 2 1 0 0 0 2 0 37 0 1:=R rfl
lemma rA:M 3 1 2 0 0 3 0 0 39 0 0:=Q rfl
lemma rB:M 3 1 2 0 0 3 0 0 39 1 0:=Q rfl
lemma rC:M 2 2 1 0 0 0 2 0 42 0 0:=R rfl
lemma rD:M 2 2 1 0 0 0 2 0 42 0 1:=R rfl
lemma rE:M 2 2 1 0 0 0 2 0 44 0 0:=R rfl
lemma rF:M 2 2 1 0 0 0 2 0 44 0 1:=R rfl
lemma rG:M 3 1 2 0 0 3 0 0 46 0 0:=Q rfl
lemma rH:M 3 1 2 0 0 3 0 0 46 1 0:=Q rfl
lemma rI:M 2 2 1 0 0 0 2 0 49 0 0:=R rfl
lemma rJ:M 2 2 1 0 0 0 2 0 49 0 1:=R rfl
lemma rK:M 2 2 1 0 0 0 2 0 51 0 0:=R rfl
lemma rL:M 2 2 1 0 0 0 2 0 51 0 1:=R rfl
lemma rM:M 3 1 2 0 0 3 0 0 53 0 0:=Q rfl
lemma rN:M 3 1 2 0 0 3 0 0 53 1 0:=Q rfl
lemma rO:M 2 1 2 0 0 2 0 0 56 0 0:=Q rfl
lemma rP:M 2 1 2 0 0 2 0 0 56 1 0:=Q rfl
lemma rQ:M 2 1 2 0 0 2 0 0 58 0 0:=Q rfl
lemma rR:M 2 1 2 0 0 2 0 0 58 1 0:=Q rfl
lemma rS:M 3 2 1 0 0 0 3 0 60 0 0:=R rfl
lemma rT:M 3 2 1 0 0 0 3 0 60 0 1:=R rfl
lemma rU:M 2 2 1 0 0 0 2 0 63 0 0:=R rfl
lemma rV:M 2 2 1 0 0 0 2 0 63 0 1:=R rfl
lemma rW:M 2 2 1 0 0 0 2 0 65 0 0:=R rfl
lemma rX:M 2 2 1 0 0 0 2 0 65 0 1:=R rfl
lemma rY:M 3 1 2 0 0 3 0 0 67 0 0:=Q rfl
lemma rZ:M 3 1 2 0 0 3 0 0 67 1 0:=Q rfl
lemma r0:M 2 2 1 0 0 0 2 0 70 0 0:=R rfl
lemma r1:M 2 2 1 0 0 0 2 0 70 0 1:=R rfl
lemma r2:M 2 2 1 0 0 0 2 0 72 0 0:=R rfl
lemma r3:M 2 2 1 0 0 0 2 0 72 0 1:=R rfl
lemma r4:M 3 1 2 0 0 3 0 0 74 0 0:=Q rfl
lemma r5:M 3 1 2 0 0 3 0 0 74 1 0:=Q rfl
lemma r6:M 2 2 1 0 0 0 2 0 77 0 0:=R rfl
lemma r7:M 2 2 1 0 0 0 2 0 77 0 1:=R rfl
lemma r8:M 2 2 1 0 0 0 2 0 79 0 0:=R rfl
lemma r9:M 2 2 1 0 0 0 2 0 79 0 1:=R rfl
lemma sA:M 3 1 2 0 0 3 0 0 81 0 0:=Q rfl
lemma sB:M 3 1 2 0 0 3 0 0 81 1 0:=Q rfl
lemma sC:M 2 2 1 0 0 0 2 0 84 0 0:=R rfl
lemma sD:M 2 2 1 0 0 0 2 0 84 0 1:=R rfl
lemma sE:M 2 2 1 0 0 0 2 0 86 0 0:=R rfl
lemma sF:M 2 2 1 0 0 0 2 0 86 0 1:=R rfl
lemma sG:M 3 1 2 0 0 3 0 0 88 0 0:=Q rfl
lemma sH:M 3 1 2 0 0 3 0 0 88 1 0:=Q rfl
lemma sI:M 2 2 1 0 0 0 2 0 91 0 0:=R rfl
lemma sJ:M 2 2 1 0 0 0 2 0 91 0 1:=R rfl
lemma sK:M 2 2 1 0 0 0 2 0 93 0 0:=R rfl
lemma sL:M 2 2 1 0 0 0 2 0 93 0 1:=R rfl
lemma sM:M 3 1 2 0 0 3 0 0 95 0 0:=Q rfl
lemma sN:M 3 1 2 0 0 3 0 0 95 1 0:=Q rfl
lemma sO:M 2 2 1 0 0 0 2 0 98 0 0:=R rfl
lemma sP:M 2 2 1 0 0 0 2 0 98 0 1:=R rfl
lemma sQ:M 2 2 1 0 0 0 2 0 100 0 0:=R rfl
lemma sR:M 2 2 1 0 0 0 2 0 100 0 1:=R rfl
lemma sS:M 3 1 2 0 0 3 0 0 102 0 0:=Q rfl
lemma sT:M 3 1 2 0 0 3 0 0 102 1 0:=Q rfl
lemma sU:M 2 2 1 0 0 0 2 0 105 0 0:=R rfl
lemma sV:M 2 2 1 0 0 0 2 0 105 0 1:=R rfl
lemma sW:M 2 1 2 0 0 2 0 0 107 0 0:=Q rfl
lemma sX:M 2 1 2 0 0 2 0 0 107 1 0:=Q rfl
lemma sY:M 2 2 1 0 0 0 2 0 109 0 0:=R rfl
lemma sZ:M 2 2 1 0 0 0 2 0 109 0 1:=R rfl
lemma s0:M 2 1 2 0 0 2 0 0 111 0 0:=Q rfl
lemma s1:M 2 1 2 0 0 2 0 0 111 1 0:=Q rfl
abbrev bE:=Z 2 0 0 (U aE) bC
abbrev gN:=a bE bE
abbrev gO:=a gN gN
abbrev aS:=Z 2 0 0 (U aV) aV
abbrev cX:=a aS aS
abbrev gP:=mz 2 8 1
abbrev gQ:=my 2 56 42
abbrev gR:=k aD f0
abbrev gS:=g (e gQ (e (mz 2 56 1) (my 2 56 28))) (g (a gR gR) (c (mr 3 29) (my 3 29 10)))
abbrev cY:=mz 2 14 1
abbrev cZ:=my 2 14 7
abbrev aM:=e cY cZ
abbrev c0:=Y 7 0 0 aS (U aM)
abbrev c1:=a c0 c0
abbrev gT:=my 2 14 14
abbrev gU:=a aL aL
abbrev bF:=H 0 aB gU
abbrev a1:=a aB d9
abbrev gV:=f aU a1
abbrev gW:=f aU gV
abbrev gX:=g (f gQ (a c1 c1)) (g (f (my 2 28 21) c1) (g (f gT (f gT bF)) (g (f aU gW) (H 0 (Z 1 1 0 (U cM) aD) (f e6 e7)))))
abbrev gY:=my 10 56 14
abbrev gZ:=my 10 28 7
abbrev c2:=i a1 a1
abbrev c3:=H 0 a1 (j c2 c2)
abbrev g0:=my 7 10 0
abbrev g1:=my 10 15 7
abbrev c4:=e a5 bU
abbrev bW:=k aA aF
abbrev bX:=a aF aF
abbrev c5:=c (mz 3 14 3) (my 3 14 14)
abbrev g2:=a (a (k aG bW) bX) c5
abbrev g3:=C 3 (g (a (a (Z 1 1 0 (U (Z 1 1 0 (U bQ) bC)) aV) aS) cX) (g cX (g aS (Z 1 0 1 aV (U (Z 1 1 0 (U c4) bC)))))) (A 2 (a g2 (a bF c5)) (g g2 (g c5 (a (H 0 bQ bW) bX))))
abbrev g4:=mz 4 14 1
abbrev g5:=mz 4 8 1
abbrev g6:=a cN (c g5 g5)
abbrev g7:=Z 1 0 1 aE (U c4)
abbrev g8:=e cY cY
abbrev c6:=a (a (a g7 aV) g8) (a aS g8)
abbrev g9:=my 2 7 5
abbrev hA:=mz 7 7 2
abbrev hB:=H 0 (f g9 bE) (c hA hA)
abbrev hC:=f aU c2
abbrev hD:=a hC hC
abbrev hE:=a (j hB hB) (i hD hD)
abbrev hF:=my 2 28 14
abbrev hG:=my 2 8 4
abbrev hH:=mr 2 57
abbrev hI:=my 2 7 0
abbrev c7:=a a1 (e hI hI)
abbrev hJ:=c (mz 4 14 3) (i c7 c7)
abbrev hK:=my 3 29 15
abbrev aH:=H 0 aB bX
abbrev aN:=a aH aH
abbrev hL:=e (C 2 (a (e hF hF) (a (e cZ cZ) (a a1 (e hG hG)))) (D 1 hH hH)) (a (a hJ hJ) (f hK (e hK (a (k aA bX) aN))))
abbrev hM:=A 4 (c (C 3 (a (a (c (my 4 14 7) (mz 4 14 2)) (c g4 g4)) (a g6 g6)) (E 2 c6 (D 1 c6 c6))) (a hE hE)) (C 2 hL hL)
abbrev hN:=my 2 20 15
abbrev c8:=mz 2 20 1
abbrev hO:=my 2 20 10
abbrev c9:=c (my 4 20 10) (mz 4 20 2)
abbrev a2:=mz 2 5 1
abbrev hP:=f a2 aX
abbrev hQ:=k a2 (j hP hP)
abbrev hR:=my 4 6 0
abbrev hS:=g (i (e hN (e c8 hO)) c9) (g (j hQ hQ) (j (c (mr 5 7) (my 5 7 2)) (j aL (c hR hR))))
abbrev dA:=C 1 hS hS
abbrev hT:=C 2 dA dA
abbrev bG:=e a2 a2
abbrev aT:=Z 2 0 0 (U bG) bG
abbrev hU:=my 5 20 5
abbrev hV:=my 2 6 0
abbrev dB:=a aB (e hV hV)
abbrev hW:=my 5 12 4
abbrev hX:=i (g (f dB (f dB (c (mz 3 9 1) (my 3 9 3)))) (f fM (c hW hW))) (a c3 (c (mz 7 11 7) (my 7 11 11)))
abbrev hY:=f aM (f aM (f aM (e aM c7)))
abbrev hZ:=k aG aJ
abbrev h0:=mz 4 4 1
abbrev bY:=my 2 15 10
abbrev h1:=c (my 3 15 10) (mz 3 15 2)
abbrev h2:=g hY (i (g gW (H 0 (E 1 cB hZ) (c h0 h0))) (f bY (f bY (f bY h1))))
abbrev h3:=k a2 (j aX (i aX aX))
abbrev h4:=a (a (G 1 aD (c (mr 3 5) (my 3 5 2))) gV) (c (mz 3 15 1) (my 3 15 5))
abbrev h5:=A 8 (F 3 hT (F 2 (j (i (f (a (Z 1 1 0 (U (e (mr 2 5) a2)) bG) aT) (c hU hU)) (a c3 (c (mz 7 10 7) (my 7 10 10)))) (c (mz 14 20 7) (my 14 20 10))) (F 1 hX hX))) (F 4 hT (F 2 (C 1 h2 h2) (C 2 (a (f aM (f aM (f aM c0))) (i h1 (f bY (c (my 6 15 10) (mz 6 15 4))))) (C 2 (a (a h3 h3) (c (mz 5 15 5) (my 5 15 15))) (C 1 h4 h4)))))
abbrev dC:=a aT aT
abbrev h6:=mz 7 10 2
abbrev h7:=i bE bE
abbrev bZ:=g (i (f hN dC) c9) (g (c h6 h6) (H 0 (E 1 g9 g7) (j h7 h7)))
abbrev b0:=C 1 bZ bZ
abbrev h8:=a bN aL
abbrev h9:=my 2 5 3
abbrev iA:=Z 1 1 0 (U cM) aE
abbrev iB:=mz 4 5 1
abbrev iC:=c iB iB
abbrev iD:=my 7 10 2
abbrev a3:=e cQ bV
abbrev iE:=my 2 5 0
abbrev iF:=a aX (e iE iE)
abbrev iG:=e a3 iF
abbrev iH:=f a3 (f a3 iG)
abbrev b1:=j (c (mz 6 10 3) (my 6 10 5)) iH
abbrev iI:=my 5 7 3
abbrev iJ:=my 7 11 3
abbrev iK:=F 1 b1 (j (F 1 (c iI iI) (j eX (c (my 4 6 6) (mz 4 6 4)))) (c iJ iJ))
abbrev iL:=F 3 (C 2 b0 b0) (F 2 (j (j (j (C 1 h8 (a (E 1 h9 (E 1 h9 iA)) iC)) (c iD iD)) (H 0 iG (Z 5 0 0 (V (U a3)) (V iH)))) (j (c (mz 10 14 5) (my 10 14 7)) hY)) (F 1 iK iK))
abbrev iM:=F 7 iL iL
abbrev iN:=mz 5 5 4
abbrev iO:=my 6 7 3
abbrev iP:=my 7 11 2
abbrev bH:=c (mz 3 10 3) (my 3 10 10)
abbrev b2:=a aH bH
abbrev iQ:=g bH (k aG aH)
abbrev iR:=g b2 iQ
abbrev b3:=a cT cT
abbrev iS:=a aH (a aF (c (mz 3 7 3) (my 3 7 7)))
abbrev iT:=a b3 iS
abbrev iU:=my 4 82 20
abbrev iV:=my 7 41 10
abbrev iW:=j c4 aQ
abbrev iX:=g (i dC dC) (g (i aT aT) (a iW (j aQ aQ)))
abbrev iY:=C 2 (c iV iV) (C 1 iX iX)
abbrev iZ:=C 7 (C 3 (A 2 b0 b0) (g dA (g (j b1 b1) (F 1 b1 (j (j (H 0 iA (X 5 0 0 iN (V iN))) (c iO iO)) (c iP iP)))))) (C 4 (C 1 (g bZ bZ) (i (a iR iT) (c iU iU))) (A 2 iY iY))
abbrev t9:=J 56 (J 30 (J 14 (K 10 (J 2 (J 2 (b (d (d (d (d (d (b qC qD) (d (b qE qF) (h qG qH))) (d (b qI qJ) (d (b qK qL) (h qM qN)))) (d (d (h qO qP) (d (h qQ qR) (b qS qT))) (d (h qU qV) (d (h qW qX) (b qY qZ))))) (d (d (d (h q0 q1) (d (h q2 q3) (b q4 q5))) (d (h q6 q7) (d (h q8 q9) (b rA rB)))) (d (d (h rC rD) (d (h rE rF) (b rG rH))) (d (h rI rJ) (d (h rK rL) (b rM rN)))))) (d (d (d (d (b rO rP) (d (b rQ rR) (h rS rT))) (d (h rU rV) (d (h rW rX) (b rY rZ)))) (d (d (h r0 r1) (d (h r2 r3) (b r4 r5))) (d (h r6 r7) (d (h r8 r9) (b sA sB))))) (d (d (d (h sC sD) (d (h sE sF) (b sG sH))) (d (h sI sJ) (d (h sK sL) (b sM sN)))) (d (d (h sO sP) (d (h sQ sR) (b sS sT))) (d (d (h sU sV) (b sW sX)) (d (h sY sZ) (b s0 s1))))))) (N (U (V (a (a gO gO) (a cX (a aS (Z 2 0 0 (U (Z 2 0 0 (U (V (U aI))) aC)) (e gP gP))))))))) (N (U (V (U (C 1 gS gS)))))) (N (U (V (U (C 1 gX gX)))))) (N (U (V (U (C 10 (a (c gY gY) (a (c gZ gZ) (a (j c3 (c g0 g0)) (c g1 g1)))) (C 5 g3 g3))))))) (N (U (V (U (C 7 hM hM)))))) (N (U (V (U (B 15 h5 h5)))))) (N (U (V (U (F 28 (B 14 iM iM) (B 14 iZ iZ))))))
abbrev bI:=my 56 163 81
abbrev dD:=k aA aL
abbrev i0:=g bH (a hZ dD)
abbrev i1:=g b2 i0
abbrev i2:=A 2 (g (a b2 b2) (g (c (mz 3 20 3) (my 3 20 20)) (g aH (a fJ gB)))) (g i1 i1)
abbrev i3:=my 2 20 5
abbrev i4:=my 2 41 10
abbrev i5:=a (a (a (e bV bV) iF) (e i3 i3)) (e i4 i4)
abbrev i6:=e i5 i5
abbrev i7:=my 8 82 24
abbrev i8:=i (C 3 i2 i2) (a (i i6 i6) (c i7 i7))
abbrev i9:=C 6 i8 i8
abbrev dE:=my 7 10 5
abbrev jA:=c dE (c dE dE)
abbrev jB:=j jA jA
abbrev jC:=c jB jB
abbrev dF:=mz 3 7 1
abbrev jD:=e dF (c dF dF)
abbrev jE:=a jD jD
abbrev jF:=e jE jE
abbrev dG:=my 7 10 3
abbrev jG:=c dG (c dG dG)
abbrev jH:=j jG jG
abbrev dH:=my 14 41 18
abbrev jI:=c dH (c dH dH)
abbrev dI:=my 14 82 35
abbrev jJ:=c dI (c dI dI)
abbrev dJ:=a (a (a (j jC jC) (j (e (c (my 6 14 14) (f bF (e bF bF))) (e jF jF)) (c jH jH))) (c jI jI)) (c jJ jJ)
abbrev bJ:=my 3 163 105
abbrev dK:=a bW bW
abbrev jK:=a dK dK
abbrev jL:=g aN i0
abbrev jM:=E 3 bJ (E 3 bJ (E 3 bJ (E 3 bJ (D 3 bJ (A 2 (g (a jK jK) (g aN (g bH (a (k aG aZ) bB)))) (g jL jL))))))
abbrev dL:=my 7 163 81
abbrev jN:=a (k aA dD) gU
abbrev jO:=a aN aN
abbrev dM:=e c8 c8
abbrev jP:=Z 2 0 0 (U b6) aE
abbrev dN:=a (g dM (Z 1 0 1 a0 (U (Z 1 0 1 bG (U bT))))) (a dM (Z 2 0 0 (U (a jP jP)) (e bM bM)))
abbrev jQ:=A 3 (i (A 3 (a jN jN) (A 3 aN (A 3 aH (A 3 a4 cS)))) (a jO (a aN (a dK (c (mz 3 11 3) (my 3 11 11)))))) (E 2 dN (D 1 dN dN))
abbrev jR:=B 6 jQ jQ
abbrev dO:=a aT a0
abbrev dP:=a dO dO
abbrev jS:=g dO (Z 1 0 1 a0 (U (Z 1 0 1 bG (U a7))))
abbrev dQ:=Z 2 0 0 (U (V (U aI))) bC
abbrev jT:=a dQ dQ
abbrev dR:=g (g dP jS) (a jS (a (a jT jT) (Z 2 0 0 a0 (U (Z 2 0 0 (U dQ) aC)))))
abbrev jU:=my 2 40 5
abbrev jV:=my 2 20 2
abbrev jW:=my 2 12 2
abbrev jX:=my 2 82 13
abbrev jY:=a (a (e jU jU) (a (e jV jV) (a dB (e jW jW)))) (e jX jX)
abbrev jZ:=D 2 dR dR
abbrev dS:=C 8 (f dR (e jY jY)) (C 4 jZ jZ)
abbrev j0:=C 10 dS dS
abbrev j1:=B 40 bI (C 20 j0 j0)
abbrev j2:=B 40 j1 j1
abbrev j3:=f aO aC
abbrev j4:=f hO dM
abbrev j5:=e j4 j4
abbrev dT:=mz 4 10 2
abbrev j6:=g (c (my 4 10 5) dT) (g iC d3)
abbrev j7:=g c9 j6
abbrev j8:=B 7 jM (E 4 (A 3 (c (my 3 81 69) (a (a b3 b3) (a b3 (c (mz 3 21 3) (my 3 21 21))))) (D 3 (my 3 82 42) (A 3 jO (A 3 aN (A 3 aH (a (H 3 aB f5) dD)))))) (A 2 (g (a (a (a (c (mr 4 4) (f (my 2 4 4) aF)) (e j3 j3)) (e cR cR)) j5) (g j5 (B 1 (mz 4 21 2) j6))) (B 2 (mz 4 82 2) (g j7 j7))))
abbrev b4:=D 10 j8 j8
abbrev j9:=D 20 b4 b4
abbrev kA:=mz 6 10 2
abbrev kB:=a (f a3 (Y 5 0 0 aT (U a3))) (c kA kA)
abbrev kC:=mz 4 5 2
abbrev kD:=c kC kC
abbrev kE:=a iW kD
abbrev dU:=my 2 15 9
abbrev kF:=f dU (a aC (a aE bK))
abbrev kG:=my 7 15 6
abbrev kH:=i kF (c kG kG)
abbrev kI:=my 10 15 6
abbrev dV:=my 3 82 61
abbrev dW:=c dV dV
abbrev kJ:=e (g (g (a (f (mr 2 10) a0) aH) iQ) iR) (a iT (a (a h8 bH) iS))
abbrev kK:=C 12 (B 10 (my 14 163 81) dS) (A 6 (B 6 (my 15 81 43) (A 3 (C 3 (f (my 2 40 35) (a kB kB)) (i (g (g kE kE) (a (a (k a5 (Z 4 0 0 (V (U a6)) (V bN))) kD) (c dT dT))) (e dP dP))) (A 3 (j kH kH) (F 3 (c kI kI) (C 3 (f dU (f dU kF)) (A 3 (c (my 6 7 7) (mz 6 7 6)) (j (E 3 aO (E 2 aY (D 1 aY aY))) cK))))))) (C 3 (E 3 dW (E 3 dV kJ)) (i kJ (e dW dW))))
abbrev kL:=B 22 kK kK
abbrev dX:=B 44 kL kL
abbrev kM:=C 20 b4 b4
abbrev kN:=B 40 kM kM
abbrev dY:=D 80 kN kN
lemma uV:M 113 163 46 1149 966 0 8048 0 0 0 0:=K 656 (K 328 (K 51 t9 (N (V (U (C 27 (B 24 (c bI (c bI bI)) (B 24 bI (C 12 i9 i9))) (C 27 (i dJ dJ) (C 27 dJ (C 24 (c jM (c dL (c dL dL))) (D 12 jR jR))))))))) (N (V (U (C 168 (B 80 j2 j2) (C 88 (C 40 j9 j9) dX)))))) (N (V (U (C 336 (C 160 dY dY) (C 176 dY (B 88 dX dX))))))


theorem first0 : Masked.Aug Masked.firstMask 95 93 4 103 39 0 2922 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uU

theorem second1 : Masked.Aug Masked.secondMask 113 163 46 1149 966 0 8048 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact uV

end CriticalTensor.GapTransfers.SeedsUpper46X71

/- # Upper unit start at deficit 46 and shift 71 -/

namespace CriticalTensor.GapTransfers

theorem upper_46_71 : Spans 163 208 368 16929 := by
  refine upper_cyclic29 (d:=46) (x:=71) (y:=116)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper46X71.second1
  exact upper_head29 (N:=95) (B:=93) (h:=4) (R:=103) (g:=39)
    (t:=10) (r:=41) (G:=3025) (p:=21) (X:=46) 21 5 60
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper46X71.first0

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1.H1 := by
  intro d x y j kind a b c r fit
  rcases kind with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=37) (x:=67) (y:=79)
      (by decide) (by decide) (by decide) upper_37_67 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=48) (x:=67) (y:=134)
      (by decide) (by decide) (by decide) upper_48_67 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=44) (x:=71) (y:=106)
      (by decide) (by decide) (by decide) upper_44_71 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=46) (x:=71) (y:=116)
      (by decide) (by decide) (by decide) upper_46_71 j fit
