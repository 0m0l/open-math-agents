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

/- # A square block beside the left initial configuration

Placing the square block after two or more rows leaves only the two
diagonal markings. Its ordinary samples pay the missing first fibers
of the initial block and conversely.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem upper_square29 {N D A r s a g w : ℕ} (hn : 2≤N)
    (one : Masked.Aug Masked.firstMask N A D r (a+s) 0 g)
    (two : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) D A D s (a+r) 0 w) :
    Masked.Aug Masked.firstMask (N+D) A D (r+s) a 0 (g+w) := by
  have shift : (fun i j k => Masked.firstMask (N+i) j k) =
      (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    have a : (N+i == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have b : (2+i == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [Masked.firstMask,a,b]
  exact Masked.split_first (s:=Masked.firstMask) (α:=a) (r₁:=r) (r₂:=s)
    one (by rw [shift];exact two)

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper38X44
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
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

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
abbrev c:=@I 0
abbrev d:=@C 0
abbrev e:=@E 0
abbrev f:=@D 0
abbrev g:=@F 0
abbrev h:=@J 0
abbrev i:=@G 0
abbrev j:=@K 0
abbrev k:=@H 0
abbrev l:=@A 1
abbrev m:=@L 0
abbrev n:=@C 3
abbrev o:=@A 2
abbrev p:=@D 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma n2:M 2 87 1 0 0 0 86 1 0 0 0:=R rfl
lemma n3:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma n4:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma n5:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
lemma n6:M 2 6 1 0 0 0 6 1 0 3 1:=R rfl
abbrev aW:=my 2 6 3
lemma n7:M 2 12 1 0 0 0 12 1 0 9 1:=R rfl
abbrev a5:=my 2 12 6
lemma n8:M 2 22 1 0 0 0 22 1 0 21 1:=R rfl
abbrev cF:=my 2 22 11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma n9:M 2 44 1 0 0 0 44 1 0 43 1:=R rfl
lemma oB:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma oC:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev a6:=mz 2 2 2
lemma oE:M 2 1 3 0 1 2 0 1 4 0 0:=Q rfl
abbrev aP:=mz 2 2 1
lemma oF:M 2 2 1 0 0 0 2 1 4 1 1:=R rfl
lemma oG:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma oH:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev bP:=mz 3 3 1
abbrev cG:=mz 3 3 3
abbrev a7:=b cG (X 0 0 0 (V cG) cG)
abbrev eX:=m a7 a7
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aH:=g aA aA
abbrev aG:=k aA aH
abbrev bQ:=b (mz 3 6 3) (my 3 6 6)
abbrev cH:=my 3 5 2
abbrev aB:=mz 2 3 1
abbrev aK:=Z 3 0 0 (V (U aB)) (V aA)
abbrev eY:=Z 3 0 0 (V (U aK)) (V a7)
abbrev aE:=mr 2 3
abbrev aI:=D 2 aE (E 1 aE aE)
abbrev eZ:=H 3 aA aI
abbrev e0:=G 3 cH (G 3 cH (f (G 3 aB eZ) (a a7 a7)))
abbrev bR:=b (mz 3 7 3) (my 3 7 7)
abbrev e1:=a aH bR
abbrev e2:=H 3 aA eZ
abbrev e3:=b (mz 3 11 3) (my 3 11 11)
abbrev bS:=mz 3 5 2
abbrev e4:=e bS (b bS bS)
abbrev e5:=i bP (m e4 e4)
abbrev e6:=my 3 7 3
abbrev cI:=mz 3 9 2
abbrev e7:=e cI (b cI cI)
abbrev a8:=my 3 4 2
abbrev cJ:=Z 0 0 3 (V (U aK)) (V (U aI))
abbrev cK:=mz 7 11 4
abbrev e8:=a (G 3 (b e6 e6) (n e7 (G 3 a8 (G 3 a8 (G 3 aH (Z 3 0 3 (V (U aH)) (V cJ))))))) (b cK (b cK cK))
lemma oQ:M 2 1 2 0 0 2 0 1 9 0 0:=Q rfl
lemma oR:M 2 1 2 0 0 2 0 1 9 1 0:=Q rfl
abbrev e9:=my 2 3 2
lemma oS:M 1 3 3 0 4 1 0 1 11 0 0:=P rfl
lemma oT:M 1 3 3 0 4 1 0 1 12 0 0:=P rfl
lemma oU:M 1 3 3 0 4 1 0 1 13 0 0:=P rfl
lemma oV:M 1 3 3 0 4 1 0 1 14 0 0:=P rfl
lemma oW:M 1 3 3 0 4 1 0 1 15 0 0:=P rfl
lemma oX:M 1 3 3 0 4 1 0 1 16 0 0:=P rfl
lemma oY:M 1 3 3 0 4 0 1 1 17 0 0:=P rfl
lemma oZ:M 1 3 3 0 4 1 0 1 18 0 0:=P rfl
lemma o0:M 1 3 3 0 4 0 1 1 19 0 0:=P rfl
abbrev fA:=Z 6 0 0 (U (V (U (b bP bP)))) e7
abbrev cL:=my 3 11 3
abbrev fB:=e cL (b cL cL)
abbrev cM:=e fB fB
abbrev fC:=H 3 eY e0
abbrev cN:=mz 11 11 3
abbrev fD:=b cN (b cN cN)
abbrev cO:=a (d fC cM) fD
abbrev o1:=I 9 (I 12 (j n2 (h (h (h (h n3 (h (c n4 n5) (j n6 (N (V (U aW)))))) (j n7 (N (V (U a5))))) (j n8 (N (V (U cF))))) (j n9 (N (V (U (my 2 44 22))))))) (J 6 (J 3 (J 3 (h (c (h (j (h oB oC) (N (V (U a6)))) (N (U (my 2 3 1)))) (c (h oE (j (N (V (U aP))) (j oF (N (V (U aP)))))) (h (j (h oG oH) (N (U (V (U (my 2 3 3)))))) (N (U (V bP)))))) (N (U (V (U (Z 3 0 0 (V (U (my 3 6 5))) (V (d eX eX)))))))) (N (V (U (p (a aG bQ) (H 3 (f cH eY) e0)))))) (N (V (U (p (a e1 e1) (f (a (H 3 aA (G 3 aB (G 3 aB e2))) e3) (a e5 e5))))))) (N (V (U (A 3 e8 e8)))))) (J 6 (J 3 (h (h (c (h (j (h oQ oR) (N (U (V (U a6))))) (N (U e9))) (c oS (c oT (c oU (c oV (c oW (c oX (c oY (c oZ o0))))))))) (N (U (V (U (d fA fA)))))) (N (V (U (g cM cM))))) (N (V (U cO)))) (N (V (U (A 3 cO cO)))))
lemma o2:M 1 3 3 0 4 1 0 1 20 0 0:=P rfl
lemma o3:M 1 3 3 0 4 1 0 1 21 0 0:=P rfl
lemma o4:M 1 3 3 0 4 1 0 1 22 0 0:=P rfl
lemma o5:M 1 3 3 0 4 1 0 1 23 0 0:=P rfl
lemma o6:M 1 3 3 0 4 1 0 1 24 0 0:=P rfl
lemma o7:M 1 3 3 0 4 1 0 1 25 0 0:=P rfl
lemma o8:M 1 3 3 0 4 1 0 1 26 0 0:=P rfl
lemma o9:M 1 3 3 0 4 0 1 1 27 0 0:=P rfl
lemma pA:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma pB:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
lemma pC:M 1 3 3 0 4 1 0 1 30 0 0:=P rfl
lemma pD:M 1 3 3 0 4 1 0 1 31 0 0:=P rfl
lemma pE:M 1 3 3 0 4 1 0 1 32 0 0:=P rfl
lemma pF:M 1 3 3 0 4 1 0 1 33 0 0:=P rfl
lemma pG:M 1 3 3 0 4 1 0 1 34 0 0:=P rfl
lemma pH:M 1 3 3 0 4 1 0 1 35 0 0:=P rfl
lemma pI:M 1 3 3 0 4 1 0 1 36 0 0:=P rfl
lemma pJ:M 1 3 3 0 4 1 0 1 37 0 0:=P rfl
lemma pK:M 1 3 3 0 4 1 0 1 38 0 0:=P rfl
lemma pL:M 1 3 3 0 4 1 0 1 39 0 0:=P rfl
lemma pM:M 1 3 3 0 4 1 0 1 40 0 0:=P rfl
lemma pN:M 1 3 3 0 4 1 0 1 41 0 0:=P rfl
lemma pO:M 1 3 3 0 4 0 1 1 42 0 0:=P rfl
abbrev pP:=c (c o2 (c o3 (c o4 (c o5 (c o6 (c o7 (c o8 o9))))))) (c (h (j (h pA pB) (N (U (V (U a6))))) (N (U e9))) (c pC (c pD (c pE (c pF (c pG (c pH (c pI (c pJ (c pK (c pL (c pM (c pN pO)))))))))))))
abbrev fE:=e (my 3 6 3) aG
abbrev fF:=g fE fE
abbrev cP:=my 11 23 7
abbrev cQ:=mz 3 9 1
abbrev fG:=a (X 3 0 0 (mz 3 3 2) (V aK)) (e cQ (b cQ cQ))
abbrev fH:=A 3 fD (d (B 3 (my 5 12 9) (n (e a5 a5) (a aI (b (mz 3 9 3) (my 3 9 9))))) (d fG fG))
abbrev cR:=b (mz 3 8 3) (my 3 8 8)
abbrev cS:=a aI cR
abbrev bT:=a aG aG
abbrev cT:=my 9 23 7
abbrev fI:=f (a cS bT) (b cT (b cT cT))
abbrev fJ:=n fI fI
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pZ:M 43 87 1 0 44 0 1848 1 0 0 3:=R rfl
lemma p0:M 2 1 2 0 0 2 0 1 43 0 0:=Q rfl
lemma p1:M 2 1 2 0 0 2 0 1 43 1 0:=Q rfl
lemma p2:M 2 1 2 0 0 2 0 1 45 0 0:=Q rfl
lemma p3:M 2 1 2 0 0 2 0 1 45 1 0:=Q rfl
lemma p4:M 2 1 2 0 0 2 0 1 47 0 0:=Q rfl
lemma p5:M 2 1 2 0 0 2 0 1 47 1 0:=Q rfl
lemma p6:M 3 2 1 0 0 0 3 1 49 0 0:=R rfl
lemma p7:M 3 2 1 0 0 0 3 1 49 0 1:=R rfl
lemma p8:M 2 1 2 0 0 2 0 1 52 0 0:=Q rfl
lemma p9:M 2 1 2 0 0 2 0 1 52 1 0:=Q rfl
lemma qA:M 2 1 2 0 0 2 0 1 54 0 0:=Q rfl
lemma qB:M 2 1 2 0 0 2 0 1 54 1 0:=Q rfl
lemma qC:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma qD:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma qE:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma qF:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
abbrev fK:=h qE qF
lemma qG:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma qH:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma qI:M 2 1 2 0 0 2 0 1 62 0 0:=Q rfl
lemma qJ:M 2 1 2 0 0 2 0 1 62 1 0:=Q rfl
lemma qK:M 3 1 2 0 0 3 0 1 64 0 0:=Q rfl
lemma qL:M 3 1 2 0 0 3 0 1 64 1 0:=Q rfl
lemma qM:M 2 1 2 0 0 2 0 1 67 0 0:=Q rfl
lemma qN:M 2 1 2 0 0 2 0 1 67 1 0:=Q rfl
abbrev fL:=h qM qN
lemma qO:M 2 1 2 0 0 2 0 1 69 0 0:=Q rfl
lemma qP:M 2 1 2 0 0 2 0 1 69 1 0:=Q rfl
lemma qQ:M 3 2 1 0 0 0 3 1 71 0 0:=R rfl
lemma qR:M 3 2 1 0 0 0 3 1 71 0 1:=R rfl
lemma qS:M 2 1 2 0 0 2 0 1 74 0 0:=Q rfl
lemma qT:M 2 1 2 0 0 2 0 1 74 1 0:=Q rfl
lemma qU:M 2 1 2 0 0 2 0 1 76 0 0:=Q rfl
lemma qV:M 2 1 2 0 0 2 0 1 76 1 0:=Q rfl
lemma qW:M 2 1 2 0 0 2 0 1 78 0 0:=Q rfl
lemma qX:M 2 1 2 0 0 2 0 1 78 1 0:=Q rfl
lemma qY:M 2 2 1 0 0 0 2 1 80 0 0:=R rfl
lemma qZ:M 2 2 1 0 0 0 2 1 80 0 1:=R rfl
lemma q0:M 2 2 1 0 0 0 2 1 82 0 0:=R rfl
lemma q1:M 2 2 1 0 0 0 2 1 82 0 1:=R rfl
abbrev fM:=j q0 q1
lemma q2:M 3 1 2 0 0 3 0 1 84 0 0:=Q rfl
lemma q3:M 3 1 2 0 0 3 0 1 84 1 0:=Q rfl
abbrev aQ:=k aA bT
abbrev fN:=a bR aQ
abbrev fO:=my 5 44 15
abbrev fP:=my 4 10 5
abbrev fQ:=mr 2 10
abbrev aL:=mz 2 5 1
abbrev cU:=e (mr 2 5) aL
abbrev fR:=C 1 cU cU
abbrev fS:=mz 10 13 5
abbrev fT:=k (C 5 (b fP fP) (D 4 fQ (o fR fR))) (b fS fS)
abbrev aX:=X 0 0 0 a6 (V a6)
abbrev aM:=i aX aA
abbrev aY:=d aM aM
abbrev bU:=Z 5 0 0 (V (U aL)) (V aY)
abbrev fU:=i aL (a bU bU)
abbrev fV:=my 6 8 0
abbrev fW:=k aG (b fV fV)
abbrev fX:=k (d fU fU) (g fW fW)
abbrev fY:=a fX fX
abbrev bV:=mz 2 6 1
abbrev fZ:=e bV bV
abbrev f0:=my 2 6 0
abbrev a9:=a aA (e f0 f0)
abbrev aF:=mz 2 7 1
abbrev bA:=my 2 4 2
abbrev cV:=e bA bA
abbrev aZ:=a aA cV
abbrev bW:=d aZ (d aZ aZ)
abbrev f1:=i aF (i aF (Z 7 0 0 (V (U aF)) (V bW)))
abbrev f2:=g (m cU fZ) (g (e a9 a9) f1)
abbrev f3:=l f2 f2
abbrev aJ:=mr 2 4
abbrev bX:=mz 2 4 1
abbrev bY:=e aL aL
abbrev bZ:=m aX bY
abbrev f4:=d bZ bZ
abbrev f5:=mz 4 22 2
abbrev f6:=my 7 44 10
abbrev f7:=C 1 (o f3 f3) (d (a (a (k (e aJ bX) f4) (b (my 4 13 13) (mz 4 13 4))) (b f5 f5)) (b f6 f6))
abbrev aC:=mz 2 11 1
abbrev f8:=e aC aC
abbrev f9:=m (e (mr 2 11) aC) f8
abbrev gA:=e aE aB
abbrev cW:=b (mz 3 5 3) (my 3 5 5)
abbrev gB:=k gA (a aH cW)
abbrev aR:=i aB aK
abbrev gC:=a aK aK
abbrev aS:=a aH aH
abbrev aN:=k aA aS
abbrev b0:=a aN aN
abbrev gD:=k aA b0
abbrev gE:=f (my 2 22 22) (f (mz 2 22 2) gD)
abbrev gF:=my 6 22 6
abbrev a0:=a aM (e aW aW)
abbrev gG:=my 2 11 0
abbrev cX:=a a0 (e gG gG)
abbrev gH:=a (b gF gF) (f cX (e cX cX))
abbrev gI:=d (b (n (l f9 f9) (l (l gB gB) (a (k gA (a aR aR)) (a gC gC)))) (a gE (b (mz 5 22 5) (my 5 22 22)))) (b gH gH)
abbrev gJ:=C 5 gI gI
lemma wX:M 87 87 4 82 5 0 3765 1 0 0 0:=I 40 (j (I 21 o1 (J 12 (J 6 (h (J 3 (h pP (N (U (V (my 3 23 16))))) (N (U (V (U (a (p (my 3 11 8) fC) (a fF fF))))))) (N (U (V (U (b cP (b cP cP))))))) (N (U (V (U (n fH fH)))))) (N (V (U (F 6 fJ fJ)))))) pZ) (J 20 (J 10 (h (K 10 (h (c (c (c (h p0 p1) (c (h p2 p3) (c (h p4 p5) (j p6 p7)))) (c (c (h p8 p9) (h qA qB)) (c (j qC qD) (c fK (c (j qG qH) (h qI qJ)))))) (c (c (h qK qL) (c fL (c (h qO qP) (j qQ qR)))) (c (c (h qS qT) (h qU qV)) (c (h qW qX) (c (j qY qZ) (c fM (h q2 q3))))))) (N (U (V (U (d (a fN (b (mz 3 23 3) (my 3 23 23))) (b fO fO))))))) (N (U (V (U (A 5 fT fT)))))) (N (U (V (U (b fY fY)))))) (N (U (V (U (B 5 f7 f7)))))) (N (U (V (U (F 10 gJ gJ))))))
lemma rG:M 2 2 1 0 0 0 1 0 0 0 0:=R rfl
lemma rH:M 2 2 1 0 0 0 1 0 0 0 1:=R rfl
lemma rI:M 2 1 2 0 0 2 0 0 2 0 0:=Q rfl
lemma rJ:M 2 1 2 0 0 2 0 0 2 1 0:=Q rfl
lemma rK:M 2 1 2 0 0 2 0 0 4 0 0:=Q rfl
lemma rL:M 2 1 2 0 0 2 0 0 4 1 0:=Q rfl
lemma rM:M 2 1 2 0 0 2 0 0 6 0 0:=Q rfl
lemma rN:M 2 1 2 0 0 2 0 0 6 1 0:=Q rfl
lemma rO:M 2 1 2 0 0 2 0 0 8 0 0:=Q rfl
lemma rP:M 2 1 2 0 0 2 0 0 8 1 0:=Q rfl
lemma rQ:M 2 1 2 0 0 2 0 0 10 0 0:=Q rfl
lemma rR:M 2 1 2 0 0 2 0 0 10 1 0:=Q rfl
lemma rS:M 3 2 1 0 0 0 3 0 12 0 0:=R rfl
lemma rT:M 3 2 1 0 0 0 3 0 12 0 1:=R rfl
lemma rU:M 2 1 2 0 0 2 0 0 15 0 0:=Q rfl
lemma rV:M 2 1 2 0 0 2 0 0 15 1 0:=Q rfl
lemma rW:M 2 2 1 0 0 0 2 0 17 0 0:=R rfl
lemma rX:M 2 2 1 0 0 0 2 0 17 0 1:=R rfl
lemma rY:M 2 1 2 0 0 2 0 0 19 0 0:=Q rfl
lemma rZ:M 2 1 2 0 0 2 0 0 19 1 0:=Q rfl
lemma r0:M 2 1 2 0 0 2 0 0 21 0 0:=Q rfl
lemma r1:M 2 1 2 0 0 2 0 0 21 1 0:=Q rfl
lemma r2:M 2 1 2 0 0 2 0 0 23 0 0:=Q rfl
lemma r3:M 2 1 2 0 0 2 0 0 23 1 0:=Q rfl
lemma r4:M 2 1 2 0 0 2 0 0 25 0 0:=Q rfl
lemma r5:M 2 1 2 0 0 2 0 0 25 1 0:=Q rfl
lemma r6:M 2 1 2 0 0 2 0 0 27 0 0:=Q rfl
lemma r7:M 2 1 2 0 0 2 0 0 27 1 0:=Q rfl
lemma r8:M 3 2 1 0 0 0 3 0 29 0 0:=R rfl
lemma r9:M 3 2 1 0 0 0 3 0 29 0 1:=R rfl
abbrev gK:=my 5 32 11
abbrev gL:=b (my 4 8 8) (mz 4 8 4)
abbrev gM:=a (i aJ (e bZ bZ)) gL
abbrev gN:=C 1 gM gM
abbrev gO:=my 15 32 11
abbrev b1:=G 3 aB aI
abbrev gP:=Z 2 0 0 aX (U aX)
abbrev bB:=d gP gP
abbrev gQ:=a (k b1 bB) (a bB bB)
abbrev gR:=mz 4 15 2
abbrev gS:=b gR gR
abbrev gT:=f (my 2 6 6) aG
abbrev aD:=mz 2 9 1
abbrev bC:=e aD aD
abbrev gU:=mz 4 6 1
abbrev aT:=a cV aM
abbrev bD:=f aD aT
abbrev cY:=f aD bD
abbrev gV:=mz 4 15 1
abbrev gW:=a (a (b gU gU) cY) (b gV gV)
abbrev gX:=d (d (a gQ gS) (a (a gT gT) (Y 9 0 0 (m bC bC) (U (e (mz 2 18 1) (my 2 18 9)))))) (d gW gW)
abbrev bE:=mz 2 8 1
abbrev gY:=mz 8 14 4
abbrev gZ:=i bE (b gY gY)
abbrev cZ:=g aM aY
abbrev c0:=a cZ (b (mz 5 9 5) (my 5 9 9))
abbrev g0:=d (A 3 bQ (H 3 aA e2)) c0
abbrev g1:=F 6 (g gZ gZ) (F 3 g0 g0)
abbrev aO:=f aL aM
abbrev g2:=i aL (g aO aO)
abbrev g3:=my 10 16 3
abbrev g4:=d (k aM (a g2 g2)) (b g3 g3)
abbrev g5:=g g4 g4
abbrev g6:=my 14 30 15
abbrev bF:=my 2 8 4
abbrev b2:=a aZ (e bF bF)
abbrev g7:=my 2 15 0
abbrev a1:=a b2 (e g7 g7)
abbrev g8:=f a1 (e a1 a1)
abbrev g9:=my 14 60 21
abbrev c1:=a (a (b g6 g6) (f a1 (d g8 g8))) (b g9 g9)
abbrev b3:=e (mz 2 14 1) (my 2 14 7)
abbrev hA:=mr 2 8
abbrev hB:=e bE bF
abbrev hC:=m (e hA bF) hB
abbrev c2:=mz 2 30 1
abbrev b4:=my 2 30 15
abbrev c3:=e c2 b4
abbrev c4:=mz 2 60 1
abbrev hD:=e c4 (my 2 60 30)
abbrev hE:=m (a (l b3 hC) c3) hD
abbrev c5:=E 1 hE hE
abbrev hF:=a (e b4 b4) a1
abbrev hG:=my 2 60 21
abbrev c6:=e aF aF
abbrev bG:=e aJ bA
abbrev hH:=f bF cR
abbrev hI:=l (Y 7 0 0 (m c6 c6) (U b3)) (a (i bG (f aW bQ)) hH)
abbrev c7:=D 1 (my 2 6 4) (i aE (i aB aR))
abbrev hJ:=b (mz 3 16 3) (my 3 16 16)
abbrev aU:=mz 2 15 1
abbrev bH:=e aU aU
abbrev hK:=Y 15 0 0 (m bH bH) (U c3)
abbrev hL:=C 9 c1 (C 5 (C 2 c5 c5) (n c5 (p (a hF (e hG hG)) (l (l hI hI) (a (a (a c7 hH) (f (my 2 16 8) hJ)) hK)))))
abbrev c8:=B 9 hL hL
abbrev c9:=a cW aN
abbrev dA:=i aB aG
abbrev hM:=i aE (a dA dA)
abbrev dB:=i aB aH
abbrev b5:=b (mz 3 10 3) (my 3 10 10)
abbrev hN:=l (o (a c9 c9) (l hM hM)) (a (l aQ (a (i aE dB) b5)) (k aA (a aQ aQ)))
abbrev hO:=mz 4 30 2
abbrev dC:=mr 2 2
abbrev dD:=e dC aP
abbrev aV:=e aB aB
abbrev bI:=m dD aV
abbrev hP:=o (b hO hO) (o gS (a (C 1 bI bI) (b (my 4 10 10) (mz 4 10 4))))
abbrev hQ:=o hP hP
abbrev hR:=my 7 120 14
abbrev hS:=b hR hR
abbrev hT:=d (C 4 hN hQ) hS
abbrev hU:=b hT c1
abbrev dE:=my 9 120 73
abbrev hV:=mz 2 12 1
abbrev hW:=e hV hV
abbrev hX:=m aV hW
abbrev hY:=a hX hX
abbrev dF:=e c2 c2
abbrev hZ:=Z 1 0 1 c6 (U (e hA bE))
abbrev h0:=o (a hY hY) (o dF (l hZ hZ))
abbrev h1:=C 5 hQ (p h0 hN)
abbrev h2:=B 9 dE (B 9 dE (B 9 dE h1))
abbrev h3:=f aD (f aD cY)
abbrev h4:=g (a aI bQ) h3
abbrev h5:=mz 6 14 3
abbrev h6:=i aD (d aQ (b h5 h5))
abbrev dG:=g h6 h6
abbrev h7:=a (g (C 6 (n (a bD bD) (a b1 (b (mz 3 14 3) (my 3 14 14)))) (F 3 h4 h4)) dG) (g dG dG)
abbrev h8:=A 9 h7 h7
abbrev dH:=my 15 18 9
abbrev dI:=i aE aG
abbrev h9:=E 1 dI dI
abbrev iA:=i aE aH
abbrev dJ:=Z 2 1 0 (V (U aE)) (V aA)
abbrev a2:=my 3 18 9
abbrev iB:=my 2 9 0
abbrev iC:=a aT (e iB iB)
abbrev iD:=f a2 (f a2 (f a2 (f a2 (b (mz 4 18 3) (d iC iC)))))
abbrev dK:=F 9 (b dH (b dH dH)) (d (A 5 (F 2 h9 h9) (D 5 aN (H 3 (E 1 iA iA) (p aG (G 2 dJ (Z 2 1 1 (V (U dJ)) (V (U dJ)))))))) iD)
abbrev dL:=my 5 18 9
abbrev iE:=b dL (b dL dL)
abbrev iF:=d iE iE
abbrev sV:=K 102 (K 18 (J 12 (J 6 (h (J 4 (h (c (c (c (j rG rH) (h rI rJ)) (c (h rK rL) (c (h rM rN) (c (h rO rP) (c (h rQ rR) (j rS rT)))))) (c (c (h rU rV) (c (j rW rX) (h rY rZ))) (c (h r0 r1) (c (h r2 r3) (c (h r4 r5) (c (h r6 r7) (j r8 r9))))))) (N (U (V (U (b gK gK)))))) (N (U (V (U (o gN gN)))))) (N (U (V (U (b gO gO)))))) (N (U (V (U (F 3 gX gX)))))) (N (V (U (d (A 6 g1 g1) (a g5 g5)))))) (N (V (U c8)))) (N (V (U (C 81 (B 14 hT (B 14 c1 (B 7 hU hU))) (B 63 (C 9 h2 h2) (B 45 h8 (B 27 h8 (A 9 (A 9 dK dK) (a dK (k (f a2 (f a2 iD)) (g iF iF)))))))))))
abbrev iG:=mz 8 15 4
abbrev iH:=mr 2 7
abbrev dM:=e bE bE
abbrev iI:=m (E 1 iH iH) dM
abbrev iJ:=a bR aS
abbrev iK:=o (b iG iG) (f iI (d iJ iJ))
abbrev iL:=C 2 iK iK
abbrev iM:=A 4 iL iL
abbrev iN:=C 9 (A 8 iM iM) (C 9 hS h1)
abbrev iO:=B 25 iN iN
abbrev iP:=B 18 c8 c8
abbrev dN:=mz 2 10 1
abbrev dO:=e dN dN
abbrev dP:=m bY dO
abbrev dQ:=a dP dP
abbrev iQ:=m bI dO
abbrev iR:=o (d dQ dQ) (o (b (my 4 15 15) (mz 4 15 4)) (C 1 iQ iQ))
abbrev iS:=mz 2 13 1
abbrev dR:=C 2 (a (m (m dD (e iS iS)) bH) dF) iR
abbrev iT:=n iR dR
abbrev dS:=b (mz 3 30 3) (my 3 30 30)
abbrev iU:=a dI cR
abbrev b6:=b (mz 3 15 3) (my 3 15 15)
abbrev iV:=my 21 120 47
abbrev dT:=d (C 11 (A 5 iT iT) (C 6 (n h0 (l (o dS (l iU iU)) (a (a (i aE aQ) b6) dS))) (A 3 dR dR))) (b iV iV)
abbrev iW:=mz 9 42 6
abbrev iX:=mz 16 42 11
abbrev iY:=mz 30 42 19
abbrev iZ:=my 42 60 38
abbrev i0:=a (g (d (d (f (my 2 42 42) (f (mz 2 42 2) (k aA (a b0 b0)))) (b iW iW)) (b iX iX)) (b iY iY)) (b iZ iZ)
abbrev i1:=b dT i0
abbrev i2:=B 21 i1 i1
abbrev i3:=B 42 dT i2
lemma wY:M 32 120 84 503 2688 0 1414 0 0 0 0:=K 189 (K 172 sV (N (V (U (B 72 (B 50 iO iO) (B 36 iP iP)))))) (N (V (B 126 (B 42 dT (B 42 i0 i2)) (B 63 i3 i3))))
lemma s4:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma s5:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
lemma s6:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma s7:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma s8:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma s9:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
lemma tA:M 3 2 1 0 0 0 3 1 9 0 0:=R rfl
lemma tB:M 3 2 1 0 0 0 3 1 9 0 1:=R rfl
lemma tC:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma tD:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
lemma tE:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma tF:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
lemma tG:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma tH:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
lemma tI:M 3 2 1 0 0 0 3 1 18 0 0:=R rfl
lemma tJ:M 3 2 1 0 0 0 3 1 18 0 1:=R rfl
lemma tK:M 2 2 1 0 0 0 2 1 21 0 0:=R rfl
lemma tL:M 2 2 1 0 0 0 2 1 21 0 1:=R rfl
lemma tM:M 2 2 1 0 0 0 2 1 23 0 0:=R rfl
lemma tN:M 2 2 1 0 0 0 2 1 23 0 1:=R rfl
lemma tO:M 2 1 2 0 0 2 0 1 25 0 0:=Q rfl
lemma tP:M 2 1 2 0 0 2 0 1 25 1 0:=Q rfl
lemma tQ:M 3 2 1 0 0 0 3 1 27 0 0:=R rfl
lemma tR:M 3 2 1 0 0 0 3 1 27 0 1:=R rfl
lemma tS:M 3 2 1 0 0 0 3 1 30 0 0:=R rfl
lemma tT:M 3 2 1 0 0 0 3 1 30 0 1:=R rfl
lemma tU:M 2 2 1 0 0 0 2 1 33 0 0:=R rfl
lemma tV:M 2 2 1 0 0 0 2 1 33 0 1:=R rfl
lemma tW:M 2 2 1 0 0 0 2 1 35 0 0:=R rfl
lemma tX:M 2 2 1 0 0 0 2 1 35 0 1:=R rfl
lemma tY:M 2 1 2 0 0 2 0 1 37 0 0:=Q rfl
lemma tZ:M 2 1 2 0 0 2 0 1 37 1 0:=Q rfl
lemma t0:M 2 2 1 0 0 0 2 1 39 0 0:=R rfl
lemma t1:M 2 2 1 0 0 0 2 1 39 0 1:=R rfl
lemma t2:M 2 1 2 0 0 2 0 1 41 0 0:=Q rfl
lemma t3:M 2 1 2 0 0 2 0 1 41 1 0:=Q rfl
lemma t4:M 2 2 1 0 0 0 2 1 43 0 0:=R rfl
lemma t5:M 2 2 1 0 0 0 2 1 43 0 1:=R rfl
lemma t6:M 2 2 1 0 0 0 2 1 45 0 0:=R rfl
lemma t7:M 2 2 1 0 0 0 2 1 45 0 1:=R rfl
lemma t8:M 2 2 1 0 0 0 2 1 47 0 0:=R rfl
lemma t9:M 2 2 1 0 0 0 2 1 47 0 1:=R rfl
lemma uA:M 2 1 2 0 0 2 0 1 49 0 0:=Q rfl
lemma uB:M 2 1 2 0 0 2 0 1 49 1 0:=Q rfl
lemma uC:M 3 2 1 0 0 0 3 1 51 0 0:=R rfl
lemma uD:M 3 2 1 0 0 0 3 1 51 0 1:=R rfl
lemma uE:M 2 2 1 0 0 0 2 1 54 0 0:=R rfl
lemma uF:M 2 2 1 0 0 0 2 1 54 0 1:=R rfl
lemma uG:M 2 1 2 0 0 2 0 1 56 0 0:=Q rfl
lemma uH:M 2 1 2 0 0 2 0 1 56 1 0:=Q rfl
lemma uI:M 3 2 1 0 0 0 3 1 60 0 0:=R rfl
lemma uJ:M 3 2 1 0 0 0 3 1 60 0 1:=R rfl
lemma uK:M 2 2 1 0 0 0 2 1 63 0 0:=R rfl
lemma uL:M 2 2 1 0 0 0 2 1 63 0 1:=R rfl
lemma uM:M 2 2 1 0 0 0 2 1 65 0 0:=R rfl
lemma uN:M 2 2 1 0 0 0 2 1 65 0 1:=R rfl
lemma uO:M 3 2 1 0 0 0 3 1 69 0 0:=R rfl
lemma uP:M 3 2 1 0 0 0 3 1 69 0 1:=R rfl
lemma uQ:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma uR:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma uS:M 2 2 1 0 0 0 2 1 74 0 0:=R rfl
lemma uT:M 2 2 1 0 0 0 2 1 74 0 1:=R rfl
lemma uU:M 2 2 1 0 0 0 2 1 76 0 0:=R rfl
lemma uV:M 2 2 1 0 0 0 2 1 76 0 1:=R rfl
lemma uW:M 2 2 1 0 0 0 2 1 78 0 0:=R rfl
lemma uX:M 2 2 1 0 0 0 2 1 78 0 1:=R rfl
lemma uY:M 2 1 2 0 0 2 0 1 80 0 0:=Q rfl
lemma uZ:M 2 1 2 0 0 2 0 1 80 1 0:=Q rfl
lemma u0:M 2 1 2 0 0 2 0 1 84 0 0:=Q rfl
lemma u1:M 2 1 2 0 0 2 0 1 84 1 0:=Q rfl
abbrev dU:=my 3 84 58
abbrev i4:=a (f (mr 2 9) bC) bT
abbrev i5:=i aB (i aB dA)
abbrev b7:=b (mz 3 12 3) (my 3 12 12)
abbrev dV:=my 5 84 62
abbrev bJ:=mz 2 21 1
abbrev i6:=m (e (mr 2 21) bJ) (e bJ bJ)
abbrev i7:=l b5 (i aE aN)
abbrev i8:=a (b (mz 5 20 5) (my 5 20 20)) gE
abbrev dW:=m bY bY
abbrev b8:=my 2 10 5
abbrev bK:=e dN b8
abbrev dX:=Y 5 0 0 dW (U bK)
abbrev dY:=my 2 4 3
abbrev bL:=Z 2 0 0 (U (V (U aP))) aX
abbrev dZ:=i dC bL
abbrev i9:=m aV dM
abbrev jA:=Z 5 0 1 (e dX dX) (U (e (a (D 1 dY (E 1 dY dZ)) (f aF (f aF aZ))) (e i9 i9)))
abbrev jB:=E 1 jA jA
abbrev jC:=f bJ (a (e b8 b8) a0)
abbrev jD:=f bJ jC
abbrev jE:=a jD jD
abbrev jF:=b jE jE
abbrev jG:=e bX bX
abbrev jH:=Z 2 0 0 (U (V (U aP))) jG
abbrev jI:=G 3 aB b1
abbrev a3:=G 3 aB jI
abbrev jJ:=A 3 (d dW dW) (A 3 (e jH jH) (p bV a3))
abbrev jK:=mz 4 21 3
abbrev d0:=b jK jK
abbrev jL:=e jJ d0
abbrev jM:=E 6 (o jB jB) (D 6 jF (A 3 jL jL))
abbrev d1:=mz 6 7 3
abbrev d2:=m aV jG
abbrev jN:=my 5 7 2
abbrev jO:=b (mz 7 7 3) (g d2 (b jN jN))
abbrev b9:=my 2 21 14
abbrev jP:=mz 3 21 2
abbrev jQ:=f b9 (f b9 (f b9 (f b9 (b (my 3 21 14) jP))))
abbrev jR:=m aV aV
abbrev d3:=e bV aW
abbrev bM:=g aR aR
abbrev a4:=f aC (f aC a0)
abbrev jS:=a (g (i bG (Y 3 0 0 jR (U d3))) (g bM bM)) (d a4 a4)
abbrev jT:=B 1 jS jS
abbrev jU:=E 4 (e (b (my 7 21 10) (k (b d1 bW) (i (mz 3 7 2) (a jO jO)))) (b jQ jQ)) (B 2 jT jT)
abbrev jV:=A 4 jU jU
abbrev vD:=J 16 (J 20 (K 5 (J 3 (j (c (c (c (c (j s4 s5) (c (h s6 s7) (j s8 s9))) (c (j tA tB) (c (j tC tD) (c (h tE tF) (c (h tG tH) (j tI tJ)))))) (c (c (j tK tL) (c (j tM tN) (c (h tO tP) (j tQ tR)))) (c (j tS tT) (c (j tU tV) (c (j tW tX) (c (h tY tZ) (c (j t0 t1) (h t2 t3)))))))) (c (c (c (j t4 t5) (c (j t6 t7) (c (j t8 t9) (h uA uB)))) (c (j uC uD) (c (j uE uF) (c (h uG uH) (c fK (j uI uJ)))))) (c (c (j uK uL) (c (j uM uN) (c fL (j uO uP)))) (c (c (j uQ uR) (j uS uT)) (c (j uU uV) (c (j uW uX) (c (h uY uZ) (c fM (h u0 u1))))))))) (N (U (V (U (my 2 84 54)))))) (N (U (V (U (p dU (E 3 dU (B 3 dU (l (l i4 i4) (l b0 (a (i aE i5) b7))))))))))) (N (U (V (U (E 5 (b dV dV) (B 5 dV (b (p (l i6 i6) (l (l i7 i7) (a (a (i aE aS) b7) fN))) (a i8 i8))))))))) (N (U (V (A 10 jM jM))))) (N (U (V (U (A 8 jV jV)))))
abbrev d4:=my 3 21 7
abbrev d5:=e d4 (b d4 d4)
abbrev d6:=f b8 dO
abbrev jW:=Z 1 0 0 (V (U bL)) (V (U bL))
abbrev jX:=f (my 2 4 4) aH
abbrev jY:=C 4 (b (mz 7 21 3) (f jP (e d5 d5))) (Y 17 0 4 (e d0 d0) (U (E 4 (my 4 21 10) (A 4 (e d6 d6) (G 4 jW (G 4 jW (G 1 cJ (b (mr 4 4) jX))))))))
abbrev d7:=i aE aR
abbrev jZ:=b (mz 5 21 2) (e jC d5)
abbrev j0:=e bX bA
abbrev j1:=k (f aJ j0) (e d2 d2)
abbrev j2:=mz 4 11 3
abbrev j3:=a (E 1 j1 j1) (e j2 (b j2 a4))
abbrev j4:=my 6 10 2
abbrev cA:=d aT aT
abbrev j5:=g (b j4 j4) (i aD (Z 9 0 0 (V (U aD)) (V (f aD (f aD (d aT cA))))))
abbrev j6:=b (mz 3 4 3) (my 3 4 4)
abbrev j7:=m fZ bC
abbrev j8:=mz 6 6 2
abbrev j9:=a (b j8 j8) h3
abbrev kA:=my 10 30 9
abbrev bN:=d a0 (d a0 a0)
abbrev kB:=F 3 (n (a j5 j5) (d (p (my 2 30 21) (a (A 3 (b (my 4 6 6) (mz 4 6 4)) (H 3 j6 (g b1 (b a8 a8)))) (e j7 j7))) (a j9 j9))) (n (b kA kA) (a (k cS (g bN bN)) (b (mz 11 15 11) (my 11 15 15))))
abbrev kC:=b (my 6 10 10) (mz 6 10 6)
abbrev kD:=a aI bR
abbrev kE:=my 3 10 5
abbrev kF:=my 11 15 6
abbrev d8:=my 2 21 15
abbrev cB:=m bC hW
abbrev kG:=d cB cB
abbrev d9:=d c0 c0
abbrev kH:=a cW aG
abbrev kI:=my 6 7 0
abbrev kJ:=my 2 7 0
abbrev eA:=a aZ (e kJ kJ)
abbrev kK:=f aD (d bD bD)
abbrev kL:=my 8 30 9
abbrev kM:=n (a d9 d9) (d (a (a aI bT) b6) (b kL kL))
abbrev eB:=F 3 kM kM
abbrev kN:=my 9 10 5
abbrev kO:=g kC (b kN kN)
abbrev kP:=a (G 3 aB a3) aS
abbrev kQ:=g aK aK
abbrev kR:=mz 7 9 1
abbrev kS:=k (i aW (g kQ kQ)) (b kR kR)
abbrev kT:=n (a kO kO) (d (p (my 2 30 24) (a kP c9)) (a kS kS))
abbrev kU:=F 3 kT kT
abbrev kV:=a (b (mz 7 9 7) (my 7 9 9)) (g bW bW)
abbrev kW:=mz 4 11 2
abbrev kX:=b kW kW
abbrev kY:=mz 4 12 1
abbrev kZ:=a cY (b kY kY)
abbrev k0:=mz 15 21 6
abbrev eC:=Z 4 0 0 (V (U bA)) (V j6)
abbrev k1:=a eC eC
abbrev k2:=f a5 (b (my 6 12 12) (mz 6 12 6))
abbrev k3:=mz 15 21 4
abbrev k4:=my 7 21 9
abbrev eD:=g bL bL
abbrev k5:=Z 3 1 0 (V (U aJ)) (V eD)
abbrev k6:=g eD eD
abbrev k7:=o (b k3 k3) (C 2 (b k4 k4) (a (g (F 1 k5 k5) (g k6 k6)) (b (my 8 11 11) (mz 8 11 8))))
abbrev k8:=B 9 (F 6 kU kU) (F 4 (C 2 (n (a kV kV) (d (l (a (k (E 1 aJ aJ) gL) kX) (a (k (f aJ cV) (b (my 4 7 7) (mz 4 7 4))) kX)) (a kZ kZ))) (o (b k0 k0) (g (D 2 (my 2 15 9) (g (D 2 (my 2 8 5) (F 1 c7 c7)) (d k1 k1))) (i a5 (g k2 k2))))) (C 2 k7 k7))
abbrev k9:=my 9 15 4
abbrev lA:=b d1 d1
abbrev eE:=b (my 6 8 8) (mz 6 8 6)
abbrev lB:=a lA eE
abbrev lC:=g (b k9 k9) (d lB lB)
abbrev eF:=a aN e3
abbrev lD:=my 6 10 0
abbrev lE:=b lD lD
abbrev lF:=n (d eF eF) (A 3 (d aN lE) (d cS bN))
abbrev lG:=B 6 (g lC lC) (F 3 lF lF)
abbrev lH:=A 6 lG lG
abbrev lI:=C 12 lH lH
abbrev lJ:=mz 4 9 1
abbrev lK:=b lJ lJ
abbrev lL:=a bM lK
abbrev lM:=mz 4 10 1
abbrev lN:=mr 4 7
abbrev eG:=g bB bB
abbrev lO:=my 2 30 6
abbrev lP:=a d7 (i aB i5)
abbrev lQ:=f dY aR
abbrev cC:=a lQ lQ
abbrev lR:=a cC cC
abbrev lS:=my 2 5 0
abbrev lT:=f bK (e bK (a aM (e lS lS)))
abbrev lU:=a (g lT lT) (b (mz 10 18 5) (my 10 18 9))
abbrev lV:=b (n (o (a lL lL) (o (a (f aL aO) (b lM lM)) (a (B 1 lN lN) eG))) (p (a a1 (e lO lO)) (l (D 2 (my 2 30 23) (l lP lP)) (a (a (i bG jX) cC) lR)))) (a lU lU)
abbrev lW:=A 5 lV lV
abbrev lX:=my 2 7 5
abbrev eH:=f aU b2
abbrev lY:=f aU eH
abbrev lZ:=mz 4 30 1
abbrev l0:=b lZ lZ
abbrev l1:=i aE aK
abbrev l2:=mz 4 4 1
abbrev l3:=my 3 4 1
abbrev l4:=my 2 3 0
abbrev l5:=e d3 (a aA (e l4 l4))
abbrev l6:=b (mz 6 16 3) (my 6 16 8)
abbrev l7:=a (k (g l1 (b l3 l3)) (i d3 (g l5 l5))) l6
abbrev l8:=m aX aV
abbrev l9:=my 3 10 0
abbrev eI:=my 5 15 7
abbrev mA:=b eI eI
abbrev mB:=e eI (b mA mA)
abbrev mC:=a mB mB
abbrev mD:=a mC mC
abbrev mE:=a mD mD
abbrev mF:=e mE mE
abbrev eJ:=e mF mF
abbrev eK:=my 11 15 8
abbrev mG:=b eK eK
abbrev mH:=b eK (b mG mG)
abbrev mI:=g mH mH
abbrev mJ:=a mI mI
abbrev mK:=b mJ mJ
abbrev mL:=d mK mK
abbrev mM:=g mL mL
abbrev wD:=K 25 (J 90 (J 54 vD (N (U (V (U (A 27 (B 12 (C 7 (A 4 jY jY) (C 4 (f (o (a (f fQ d6) dX) (D 2 (my 2 22 13) (a (l d7 d7) b7))) (a jZ jZ)) (E 4 jF (o j3 j3)))) (B 6 kB kB)) (B 12 (B 6 (n (A 3 (g (F 3 kC (n b5 (d kD (b kE kE)))) (b kF kF)) (d (p d8 (p d8 (p d8 jJ))) (d kG kG))) (a (F 3 d9 (F 3 (d kH kH) (Z 0 0 3 (V (U a9)) (V (p a9 (p a9 (k jI cZ))))))) (d (a (b kI kI) (f eA (e eA eA))) (k (f aD cA) (k aT (g kK kK)))))) eB) (B 6 eB eB)))))))) (N (U (V (U (B 48 (F 21 k8 k8) (F 24 lI lI))))))) (N (V (U (d (d (d (E 15 lW (B 10 (n (l (a (a (a (D 1 lX (D 1 lX (i dC jR))) eG) lY) l0) (a (a (a (k l1 (b l2 l2)) eG) lY) l0)) (l (l l7 l7) (a (a (k (i aJ (e l8 l8)) (d aN (b l9 l9))) l6) (b (mz 6 30 3) (my 6 30 15))))) lW)) eJ) (d eJ eJ)) (a mM mM)))))
abbrev mN:=my 4 6 3
abbrev mO:=a (a (a (g a3 (b mN mN)) eE) (b (my 6 15 15) (mz 6 15 6))) (b (my 6 30 30) (mz 6 30 6))
abbrev mP:=my 11 120 56
abbrev bO:=d (C 6 (n (o (e c4 c4) (o dF (Z 0 0 2 bH (U iI)))) (a (a (a kP b6) dS) (b (mz 3 60 3) (my 3 60 60)))) (A 3 mO mO)) (b mP mP)
abbrev eL:=B 11 bO bO
abbrev mQ:=my 6 22 11
abbrev eM:=f aC a4
abbrev mR:=d (a a3 hJ) (f cF (a eM eM))
abbrev mS:=n (b mQ mQ) mR
abbrev eN:=f aC (f aC bN)
abbrev mT:=mr 2 22
abbrev eO:=a a4 a4
abbrev mU:=d (E 1 mT mT) (f cF eO)
abbrev mV:=g (k a3 eE) bN
abbrev mW:=my 18 22 11
abbrev eP:=B 11 (A 11 (A 5 (F 3 mS mS) (F 2 (g (d gQ (i aF (i aF (i aF (i aF (i aF (i aF f1))))))) (i aC (i aC (i aC (i aC (Z 11 0 0 (V (U aC)) (V (f aC (f aC eN))))))))) (d mU (a eN eN)))) (A 5 (g (F 3 mV mV) (b mW mW)) (F 2 (n (b (my 6 22 22) (mz 6 22 6)) mR) (d mU (d eO eO))))) bO
abbrev mX:=B 66 (B 22 bO eL) (B 33 eP eP)
abbrev eQ:=mr 3 3
abbrev mY:=B 1 eQ eQ
abbrev mZ:=g bU bU
abbrev eR:=b mZ mZ
abbrev m0:=i aL (f (my 2 14 14) (f (mz 2 14 2) aQ))
abbrev cD:=e (my 5 15 8) (b m0 m0)
abbrev m1:=e (g (e (H 5 (e aO aO) (Z 0 0 5 (V (U bS)) (V (D 5 aO (G 4 eQ (Z 1 2 2 (V (U mY)) (V (U mY)))))))) eR) (e eR eR)) (e cD cD)
abbrev m2:=f (my 2 18 18) (f (mz 2 18 2) (k aA (a aS aS)))
abbrev m3:=g dB dB
abbrev cE:=b m3 m3
abbrev m4:=Z 12 0 0 (V (U cE)) (V (U cE))
abbrev m5:=g (e (B 3 (my 6 10 6) (k a3 lA)) (g cE cE)) (Z 24 0 0 (V (U m4)) (V (U m4)))
abbrev m6:=D 11 (A 5 m1 m1) (E 6 (d (E 5 (my 5 30 16) (a (G 5 aY (G 5 aY (G 5 aY (Z 5 0 5 (V (U aY)) (V (Z 1 2 3 (V (U (E 1 dZ dZ))) (V (U (Z 3 0 3 (V (U a8)) (V cJ)))))))))) (b m2 m2))) (a cD cD)) (A 3 m5 m5))
abbrev m7:=F 21 m6 m6
abbrev m8:=F 42 m7 m7
abbrev eS:=my 42 120 64
abbrev m9:=a (m (Z 0 0 1 b3 (U (a (m bG j0) hB))) c3) hD
abbrev nA:=my 2 60 12
abbrev nB:=a (a (Z 2 1 0 (V (U bG)) (V eC)) cC) lR
abbrev eT:=p (a hF (e nA nA)) (l (l nB nB) (a (f (Z 0 0 1 b3 (U hC)) dQ) hK))
abbrev eU:=n (E 1 m9 m9) eT
abbrev nC:=f aU (d b2 b2)
abbrev nD:=k cZ lE
abbrev nE:=Z 1 0 1 (V (U aP)) (U dD)
abbrev nF:=my 5 6 1
abbrev nG:=a aO aO
abbrev nH:=f (my 2 15 10) (k (b nF nF) (d nG nG))
abbrev nI:=my 10 15 5
abbrev nJ:=d dP (b nI nI)
abbrev eV:=m bK bK
abbrev nK:=my 3 22 0
abbrev nL:=mz 8 21 4
abbrev nM:=a aG b6
abbrev nN:=mz 16 21 6
abbrev nO:=my 6 8 3
abbrev nP:=a (g (i aJ f4) (b nO nO)) (f aC (f aC (f aC eM)))
abbrev nQ:=my 2 42 30
abbrev nR:=a lK (a bM bM)
abbrev nS:=a nR nR
abbrev nT:=my 9 15 3
abbrev nU:=mz 6 6 6
abbrev nV:=mz 6 9 3
abbrev nW:=a (X 0 0 0 nU (V nU)) (b nV nV)
abbrev nX:=g (b nT nT) (d nW nW)
abbrev nY:=my 12 30 15
abbrev nZ:=my 26 30 15
abbrev n0:=B 3 (d (d (p nQ (p nQ (n (a cB cB) (a (A 3 b5 (a aI aS)) eF)))) (d nS nS)) (a nX nX)) (g (d (p b4 (a kD (b (mz 3 20 3) (my 3 20 20)))) (b nY nY)) (b nZ nZ))
abbrev n1:=B 12 (B 9 (my 42 60 32) (F 4 (F 2 (g (g (d (a aI b7) (f aU (d eH eH))) (f aU (d nC nC))) (g (i aD (i aD (i aD (i aD (i aD (g aT (d cA cA))))))) (d nD nD))) (d (d (Z 0 0 2 bH (U (m (G 2 aP (l nE nE)) dM))) (a nH nH)) (a nJ nJ))) (C 2 (C 2 (a (d eV (d eV eV)) (d gD (b nK nK))) (o (b nL nL) (d (m (l bI bI) f8) (d nM nM)))) (o (b nN nN) (C 1 nP nP))))) (F 6 n0 n0)
abbrev eW:=C 231 (D 165 (B 99 eL mX) (E 99 (B 55 bO (B 22 eP eL)) mX)) (B 63 (A 84 m8 m8) (B 42 (B 21 eS (B 21 eS (B 21 eS (C 11 (C 5 eU eU) (C 6 eU (n eT eT)))))) (A 21 n1 n1)))
lemma wZ:M 84 120 84 1764 1427 0 2645 1 2 0 0:=K 1034 (K 517 wD (N (V (U eW)))) (N (V (U (B 517 eW eW))))


theorem first0 : Masked.Aug Masked.firstMask 87 87 4 82 5 0 3765 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact wX

theorem second1 : Masked.Aug Masked.secondMask 32 120 84 503 2688 0 1414 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact wY

theorem square2 : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 84 120 84 1764 1427 0 2645 := by
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact wZ

end CriticalTensor.GapTransfers.SeedsUpper38X44

/- # Upper unit start at deficit 38 and shift 44 -/

namespace CriticalTensor.GapTransfers

theorem upper_38_44 : Spans 120 203 320 12161 := by
  refine upper_cyclic29 (d:=38) (x:=44) (y:=127)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper38X44.second1
  refine upper_square29 (N:=87) (D:=84) (A:=120) (r:=922) (s:=1764)
    (a:=505) (g:=4911) (w:=2645) (by decide) ?_ SeedsUpper38X44.square2
  exact upper_head29 (N:=87) (B:=87) (h:=4) (R:=82) (g:=5)
    (t:=22) (r:=21) (G:=3847) (p:=11) (X:=84) 40 6 21
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper38X44.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper39X43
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
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@I 0
abbrev d:=@C 0
abbrev e:=@D 0
abbrev f:=@J 0
abbrev g:=@K 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@A 3
abbrev k:=@A 1
abbrev l:=@H 0
abbrev m:=@L 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma lA:M 1 50 4 0 96 0 0 1 0 0 0:=P rfl
lemma lB:M 2 2 1 0 0 0 2 1 1 0 0:=R rfl
lemma lC:M 2 2 1 0 0 0 2 1 1 0 1:=R rfl
lemma lD:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma lE:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
lemma lF:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma lG:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
abbrev a5:=mz 2 6 1
abbrev aS:=e a5 a5
abbrev cH:=mz 3 6 1
abbrev eF:=b cH cH
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev bI:=my 2 4 2
abbrev eG:=e bI bI
abbrev aL:=a aA eG
abbrev bJ:=d aL aL
abbrev cI:=d aL bJ
abbrev aH:=my 2 6 3
abbrev eH:=e aH aH
abbrev aT:=a eH aL
abbrev eI:=d aT aT
abbrev aU:=d aT eI
abbrev bK:=my 2 12 6
abbrev eJ:=e bK bK
abbrev bL:=a eJ aT
abbrev bM:=d bL bL
abbrev eK:=d bL bM
lemma lH:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma lI:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev cJ:=mz 2 2 2
abbrev aM:=X 0 0 0 cJ (V cJ)
abbrev eL:=mz 3 4 2
lemma lJ:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
lemma lK:M 1 2 2 0 2 0 0 1 10 0 0:=P rfl
lemma lL:M 1 2 2 0 2 0 0 1 11 0 0:=P rfl
lemma lM:M 1 2 2 0 2 0 0 1 12 0 0:=P rfl
lemma lN:M 1 2 2 0 2 0 0 1 13 0 0:=P rfl
lemma lO:M 1 2 2 0 2 0 0 1 14 0 0:=P rfl
lemma lP:M 1 2 2 0 2 0 0 1 15 0 0:=P rfl
lemma lQ:M 1 2 2 0 2 0 0 1 16 0 0:=P rfl
lemma lR:M 1 2 2 0 2 0 0 1 17 0 0:=P rfl
lemma lS:M 1 2 2 0 2 0 0 1 18 0 0:=P rfl
lemma lT:M 1 2 2 0 2 0 0 1 19 0 0:=P rfl
lemma lU:M 1 2 2 0 2 0 0 1 20 0 0:=P rfl
lemma lV:M 1 2 2 0 2 0 0 1 21 0 0:=P rfl
lemma lW:M 1 2 2 0 2 0 0 1 22 0 0:=P rfl
lemma lX:M 1 2 2 0 2 0 0 1 23 0 0:=P rfl
lemma lY:M 1 2 2 0 2 0 0 1 24 0 0:=P rfl
abbrev lZ:=c lK (c lL (c lM (c lN (c lO (c lP (c lQ (c lR (c lS (c lT (c lU (c lV (c lW (c lX lY)))))))))))))
abbrev eM:=mz 3 16 1
abbrev eN:=mz 7 16 4
abbrev eO:=mz 13 16 8
abbrev eP:=d bM bM
abbrev aB:=mz 2 3 1
abbrev aN:=Z 3 0 0 (V (U aB)) (V aA)
abbrev aV:=m aN aN
abbrev bN:=e a5 aH
abbrev eQ:=my 2 3 0
abbrev eR:=e bN (a aA (e eQ eQ))
abbrev eS:=a (h aH aV) eR
abbrev bO:=a aV aV
abbrev aW:=mz 2 2 1
abbrev aX:=e aB aB
abbrev bP:=mr 2 4
abbrev cK:=my 2 8 4
abbrev bQ:=Z 2 0 0 (U (V (U aW))) aM
abbrev cL:=Z 1 0 0 (V (U bQ)) (V (U bQ))
abbrev cM:=a cL cL
abbrev eT:=k (a eS eS) (k (h bK bO) (a (Z 0 0 1 (V (U (Z 2 0 0 (U (V (U aW))) aX))) (V (Z 2 1 0 (V (U (e bP bI))) (V (U (G 0 cJ aA)))))) (h cK cM)))
abbrev eU:=C 1 eT eT
lemma l0:M 1 50 2 0 24 0 36 1 0 0 4:=P rfl
abbrev aD:=mr 2 3
abbrev a6:=G 0 aB aN
abbrev bR:=G 0 aB a6
abbrev eV:=G 0 aD bR
abbrev cN:=a aN aN
abbrev bS:=a cN cN
abbrev aY:=m aA aA
abbrev aO:=l aA aY
abbrev aP:=a aO aO
abbrev a7:=Z 2 1 0 (V (U aD)) (V aA)
abbrev eW:=my 8 50 12
abbrev eX:=D 1 aD aD
abbrev bT:=E 2 aD eX
abbrev eY:=H 3 aA bT
abbrev cO:=G 3 aB eY
abbrev eZ:=G 3 aB (G 3 aB cO)
abbrev e0:=j aY eZ
abbrev bU:=b (mz 3 13 3) (my 3 13 13)
abbrev cP:=a e0 bU
abbrev bV:=mz 2 12 1
abbrev aF:=e bV bV
abbrev a8:=mr 2 7
abbrev e1:=D 1 a8 a8
abbrev e2:=Z 0 0 2 aF (U (Z 0 0 2 aS (U e1)))
abbrev a9:=mz 2 13 1
abbrev e3:=h a9 aT
abbrev e4:=h a9 (h a9 aU)
lemma l5:M 1 3 3 0 4 1 0 1 25 0 0:=P rfl
lemma l6:M 1 3 3 0 4 1 0 1 26 0 0:=P rfl
lemma l7:M 1 3 3 0 4 0 1 1 27 0 0:=P rfl
lemma l8:M 1 3 3 0 4 1 0 1 28 0 0:=P rfl
lemma l9:M 1 3 3 0 4 0 1 1 29 0 0:=P rfl
lemma mA:M 1 3 3 0 4 1 0 1 30 0 0:=P rfl
lemma mB:M 1 3 3 0 4 0 1 1 31 0 0:=P rfl
lemma mC:M 1 3 3 0 4 1 0 1 32 0 0:=P rfl
lemma mD:M 1 3 3 0 4 0 1 1 33 0 0:=P rfl
lemma mE:M 1 3 3 0 4 1 0 1 34 0 0:=P rfl
lemma mF:M 1 3 3 0 4 0 1 1 35 0 0:=P rfl
lemma mG:M 1 3 3 0 4 1 0 1 36 0 0:=P rfl
lemma mH:M 1 3 3 0 4 0 1 1 37 0 0:=P rfl
lemma mI:M 1 3 3 0 4 1 0 1 38 0 0:=P rfl
lemma mJ:M 1 3 3 0 4 0 1 1 39 0 0:=P rfl
lemma mK:M 1 3 3 0 4 1 0 1 40 0 0:=P rfl
lemma mL:M 1 3 3 0 4 0 1 1 41 0 0:=P rfl
lemma mM:M 1 3 3 0 4 1 0 1 42 0 0:=P rfl
lemma mN:M 1 3 3 0 4 1 0 1 43 0 0:=P rfl
lemma mO:M 1 3 3 0 4 1 0 1 44 0 0:=P rfl
lemma mP:M 1 3 3 0 4 1 0 1 45 0 0:=P rfl
lemma mQ:M 1 3 3 0 4 0 1 1 46 0 0:=P rfl
lemma mR:M 1 3 3 0 4 1 0 1 47 0 0:=P rfl
lemma mS:M 1 3 3 0 4 0 1 1 48 0 0:=P rfl
abbrev bW:=mz 3 3 3
abbrev cQ:=X 0 0 0 (V bW) bW
abbrev bX:=b bW cQ
abbrev e5:=m bX bX
abbrev e6:=i (B 3 (my 3 12 8) e0) (a e5 e5)
abbrev e7:=mz 3 10 1
abbrev e8:=l bQ (b e7 e7)
abbrev e9:=d e8 e8
abbrev cR:=my 3 13 5
abbrev fA:=e cR (b cR cR)
abbrev fB:=e fA fA
abbrev aE:=a aY aY
abbrev fC:=l aA aE
abbrev fD:=mr 2 6
abbrev fE:=e fD a5
abbrev aG:=mz 2 7 1
abbrev bA:=e aG aG
abbrev fF:=i fE bA
abbrev fG:=E 2 (a cQ fC) (B 2 (my 4 13 9) (D 1 fF fF))
abbrev bB:=mr 2 2
abbrev fH:=e bB aW
abbrev bY:=i fH aX
abbrev cS:=mz 2 8 1
abbrev aI:=e cS cS
abbrev fI:=B 1 (my 3 25 16) (E 1 (my 2 25 17) (Z 1 0 1 aF (U (i bY aI))))
abbrev fJ:=D 1 fI fI
abbrev fK:=m aV aV
abbrev fL:=G 3 aB (G 3 aB bT)
abbrev bZ:=G 3 aB fL
abbrev cT:=E 3 aH bZ
abbrev fM:=b (my 6 7 7) (mz 6 7 6)
abbrev fN:=my 6 25 7
abbrev cU:=i fE aS
abbrev fO:=my 8 25 10
abbrev fP:=d (a (C 1 cU cU) (b (my 4 13 13) (mz 4 13 4))) (b fO fO)
abbrev fQ:=Z 1 0 1 (V (U aW)) (U fH)
abbrev fR:=mz 2 10 1
abbrev fS:=e fR fR
abbrev b0:=Z 1 0 1 aF (U (a fQ fS))
abbrev cV:=my 8 25 11
abbrev fT:=d (B 2 (my 4 25 19) (C 1 b0 b0)) (b cV (b cV cV))
abbrev m5:=K 8 (J 7 (J 4 (f (J 3 (c (c (c l5 (c l6 l7)) (c (c l8 l9) (c mA (c mB (c mC (c mD (c mE mF))))))) (c (c mG (c mH (c mI mJ))) (c (c mK mL) (c mM (c mN (c mO (c mP (c mQ (c mR mS))))))))) (N (U (V e6)))) (N (U (V (U (b (my 6 24 10) (a e9 e9))))))) (N (U (V (U (L 4 (d fB fB) (C 2 fG fG))))))) (N (V (U (C 3 (C 2 fJ fJ) (B 3 (my 12 25 13) (d (j (a fK fK) (a (Z 3 0 3 (V (U aH)) (V (E 3 aH cT))) fM)) (b fN fN)))))))) (N (V (U (A 4 (B 4 (my 24 25 14) (C 2 fP fP)) (C 2 fT fT)))))
lemma m6:M 2 50 1 0 34 0 30 1 0 0 6:=R rfl
lemma m7:M 1 3 3 0 0 0 1 1 0 0 7:=P rfl
abbrev fU:=G 0 aB cN
abbrev fV:=G 0 aB aY
abbrev fW:=my 3 25 8
abbrev fX:=b fW fW
abbrev fY:=e fX fX
abbrev fZ:=my 7 50 28
abbrev cW:=G 3 aB bZ
abbrev f0:=G 7 aG (E 6 a8 (C 3 cW cW))
abbrev cX:=a aP aP
abbrev f1:=mz 4 26 2
abbrev f2:=B 7 fZ (a (A 7 (l aL (m bJ bJ)) (H 7 cI f0)) (d (l aA cX) (b f1 f1)))
abbrev f3:=my 6 25 14
abbrev f4:=E 3 a5 bZ
abbrev f5:=mz 6 7 3
abbrev f6:=mz 6 14 3
abbrev cY:=a (l f4 (b f5 f5)) (b f6 f6)
abbrev cZ:=B 3 f3 cY
abbrev f7:=B 3 f3 cZ
abbrev f8:=C 3 f7 f7
abbrev f9:=C 3 cZ cZ
abbrev nC:=K 47 (I 22 (K 16 (I 4 (c (c lA (f (f (f (f (g (c (g lB lC) (c (g lD lE) (g lF lG))) (N (U (V aS)))) (N (U (V (e eF eF))))) (N (V (U (b cI cI))))) (N (V (U (b aU aU))))) (N (V (U (b eK eK)))))) (f (f (f (f (g (g lH lI) (N (U aM))) (N (b eL eL))) (N (V bJ))) (N (V eI))) (N (V bM)))) (K 4 (f (f (f (f (c lJ lZ) (N (U (V (U (b eM eM)))))) (N (U (V (U (b eN eN)))))) (N (U (V (U (b eO eO)))))) (N (V (U (d eP eP))))) (N (V (U (C 2 eU eU)))))) (I 13 (c (I 3 l0 (N (V (U (k (a (k eV eV) (G 0 aB bS)) (k aP (a a7 (b (mz 3 10 3) (my 3 10 10))))))))) (N (V (U (b eW eW))))) (N (V (U (a (C 7 (C 3 cP cP) (C 4 cP (C 2 e2 e2))) (l aU (l e3 (m e4 e4))))))))) m5) (I 25 (I 12 (I 7 (c (K 3 m6 (J 1 (f (f (J 2 (c m7 (N (V bW))) (N eX)) (N (V fU))) (N (V (a aO (b (mz 3 7 3) (my 3 7 7)))))) (N (V (a (l (e aD aB) (a fV fV)) bU))))) (N (V (a fY fY)))) (N (V (U (B 7 fZ f2))))) (N (V (U (A 6 f8 f8))))) (N (V (U (B 25 (my 25 50 28) (C 13 (A 6 f9 f9) (C 7 (B 6 (my 6 50 28) (j cY cY)) f2)))))))
lemma nD:M 2 6 1 0 4 0 2 1 0 0 10:=R rfl
lemma nE:M 1 6 2 0 6 0 1 1 0 0 11:=P rfl
abbrev c0:=my 10 25 10
abbrev gA:=b c0 (b c0 c0)
abbrev gB:=mz 6 12 3
abbrev c1:=j (b gB gB) (l (E 3 aH f4) (b (my 6 8 8) (mz 6 8 6)))
abbrev c2:=C 3 c1 c1
abbrev c3:=my 12 25 10
abbrev c4:=my 3 25 10
abbrev gC:=e c4 (b c4 c4)
abbrev aZ:=b (mz 3 5 3) (my 3 5 5)
abbrev b1:=a aE aE
abbrev c5:=b (my 3 5 4) bR
abbrev gD:=m c5 c5
abbrev gE:=G 0 aD aY
abbrev gF:=L 5 (b c3 (b c3 c3)) (C 5 (e gC gC) (E 5 (a (l aA aZ) (l aA b1)) (A 5 (a gD gD) (H 3 (D 1 gE gE) (H 3 c5 (E 3 aO (G 2 a7 (Z 2 1 1 (V (U a7)) (V (U a7))))))))))
lemma nN:M 3 2 1 0 0 0 3 1 49 0 0:=R rfl
lemma nO:M 3 2 1 0 0 0 3 1 49 0 1:=R rfl
lemma nP:M 2 2 1 0 0 0 2 1 52 0 0:=R rfl
lemma nQ:M 2 2 1 0 0 0 2 1 52 0 1:=R rfl
lemma nR:M 2 1 2 0 0 2 0 1 54 0 0:=Q rfl
lemma nS:M 2 1 2 0 0 2 0 1 54 1 0:=Q rfl
abbrev gG:=f nR nS
lemma nT:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma nU:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma nV:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma nW:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
lemma nX:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma nY:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma nZ:M 3 1 2 0 0 3 0 1 62 0 0:=Q rfl
lemma n0:M 3 1 2 0 0 3 0 1 62 1 0:=Q rfl
lemma n1:M 2 2 1 0 0 0 2 1 65 0 0:=R rfl
lemma n2:M 2 2 1 0 0 0 2 1 65 0 1:=R rfl
lemma n3:M 2 1 2 0 0 2 0 1 67 0 0:=Q rfl
lemma n4:M 2 1 2 0 0 2 0 1 67 1 0:=Q rfl
lemma n5:M 2 2 1 0 0 0 2 1 69 0 0:=R rfl
lemma n6:M 2 2 1 0 0 0 2 1 69 0 1:=R rfl
lemma n7:M 2 1 2 0 0 2 0 1 71 0 0:=Q rfl
lemma n8:M 2 1 2 0 0 2 0 1 71 1 0:=Q rfl
abbrev bC:=mz 2 9 1
abbrev a0:=e bC bC
abbrev gH:=i (a fQ a0) aF
lemma n9:M 3 2 1 0 0 0 3 1 73 0 0:=R rfl
lemma oA:M 3 2 1 0 0 0 3 1 73 0 1:=R rfl
lemma oB:M 2 2 1 0 0 0 2 1 76 0 0:=R rfl
lemma oC:M 2 2 1 0 0 0 2 1 76 0 1:=R rfl
lemma oD:M 2 1 2 0 0 2 0 1 78 0 0:=Q rfl
lemma oE:M 2 1 2 0 0 2 0 1 78 1 0:=Q rfl
abbrev gI:=f oD oE
lemma oF:M 2 2 1 0 0 0 2 1 80 0 0:=R rfl
lemma oG:M 2 2 1 0 0 0 2 1 80 0 1:=R rfl
lemma oH:M 2 1 2 0 0 2 0 1 82 0 0:=Q rfl
lemma oI:M 2 1 2 0 0 2 0 1 82 1 0:=Q rfl
lemma oJ:M 2 1 2 0 0 2 0 1 84 0 0:=Q rfl
lemma oK:M 2 1 2 0 0 2 0 1 84 1 0:=Q rfl
lemma oL:M 3 2 1 0 0 0 3 1 86 0 0:=R rfl
lemma oM:M 3 2 1 0 0 0 3 1 86 0 1:=R rfl
lemma oN:M 2 2 1 0 0 0 2 1 89 0 0:=R rfl
lemma oO:M 2 2 1 0 0 0 2 1 89 0 1:=R rfl
lemma oP:M 2 2 1 0 0 0 2 1 91 0 0:=R rfl
lemma oQ:M 2 2 1 0 0 0 2 1 91 0 1:=R rfl
lemma oR:M 2 2 1 0 0 0 2 1 93 0 0:=R rfl
lemma oS:M 2 2 1 0 0 0 2 1 93 0 1:=R rfl
lemma oT:M 3 1 2 0 0 3 0 1 95 0 0:=Q rfl
lemma oU:M 3 1 2 0 0 3 0 1 95 1 0:=Q rfl
abbrev gJ:=i bY bA
abbrev gK:=e a9 a9
abbrev gL:=mz 2 24 1
abbrev gM:=a cU gK
abbrev gN:=mz 3 24 1
abbrev gO:=k (b gN gN) (E 1 (my 2 25 15) gM)
abbrev gP:=a bS bS
abbrev gQ:=b (mz 3 9 3) (my 3 9 9)
abbrev b2:=b (mz 3 8 3) (my 3 8 8)
abbrev gR:=my 4 49 10
abbrev c6:=mr 2 12
abbrev c7:=G 0 aB aO
abbrev gS:=d c7 c7
abbrev gT:=m (d (D 1 c6 c6) bO) (m gS gS)
abbrev gU:=mz 13 24 2
abbrev gV:=mz 2 5 1
abbrev b3:=e gV gV
abbrev aJ:=mz 2 15 1
abbrev a1:=e aJ aJ
abbrev gW:=a (i b3 b3) a1
abbrev gX:=my 9 25 10
abbrev gY:=my 2 24 8
abbrev c8:=G 0 aM aA
abbrev gZ:=my 2 5 0
abbrev g0:=my 2 15 0
abbrev b4:=a (e gY gY) (a (a c8 (e gZ gZ)) (e g0 g0))
abbrev g1:=h b4 (a cX (a fU (b (mz 3 18 3) (my 3 18 18))))
abbrev c9:=G 0 bB bQ
abbrev dA:=i (i c9 aI) aF
abbrev g2:=k dA (Z 1 0 1 aF (U (i c9 a0)))
abbrev g3:=C 7 g1 (C 4 (j cX (a (j aZ (H 3 aA eY)) bU)) (D 2 g2 g2))
abbrev g4:=a bT aZ
abbrev g5:=my 6 8 4
abbrev dB:=i aX a0
abbrev g6:=e dB dB
abbrev g7:=D 1 b0 b0
abbrev b5:=L 7 (C 7 g3 (C 7 g1 (A 4 (a (m (d g4 b2) (b g5 g5)) (d g6 g6)) (C 2 g7 g7)))) (d g3 (h b4 (h b4 (h b4 (b (mz 7 49 3) (my 7 49 21))))))
abbrev dC:=my 3 50 25
abbrev dD:=b dC dC
abbrev g8:=e dC dD
abbrev dE:=d g8 g8
abbrev g9:=b (my 4 12 12) (mz 4 12 4)
abbrev dF:=mz 2 4 1
abbrev hA:=e dF dF
abbrev dG:=Z 2 0 0 (U (V (U aW))) hA
abbrev hB:=i (G 0 bB dG) bA
abbrev hC:=A 2 g9 (D 1 hB hB)
abbrev hD:=e dD dD
abbrev dH:=d hD hD
lemma s4:M 98 50 13 223 21 0 1990 1 0 0 0:=I 111 (K 23 nC (I 10 (I 12 (c (f (f (f (K 1 nD (I 1 nE (N (V fD)))) (N (V (b cH (my 3 6 2))))) (N (V e3))) (N (V (h (mz 2 25 1) bL)))) (N (V (U (a gA gA))))) (N (V (U (B 12 (my 12 50 36) (A 6 c2 c2)))))) (N (V (U (L 5 gF gF)))))) (K 91 (J 10 (J 5 (J 2 (J 1 (I 1 (J 1 (c (c (g nN nO) (c (g nP nQ) (c gG (c (g nT nU) (f nV nW))))) (c (c (g nX nY) (f nZ n0)) (c (g n1 n2) (c (f n3 n4) (c (g n5 n6) (f n7 n8)))))) (N (U (V gH)))) (J 1 (c (c (g n9 oA) (c (g oB oC) (c gI (c (g oF oG) (f oH oI))))) (c (c (f oJ oK) (g oL oM)) (c (g oN oO) (c (g oP oQ) (c (g oR oS) (f oT oU)))))) (N (U (V (i gJ gK)))))) (N (U (V (Z 1 0 1 (e gL gL) (U gM)))))) (N (U (V (U (C 1 gO gO)))))) (N (U (V (U (C 2 (j (d gP gP) c1) (d (k (a (a a7 gQ) aP) (k aP (a (l (e aD (ml 2 3 0 3 2 0)) aN) b2))) (b gR gR)))))))) (N (U (V (U (d (A 6 (A 2 gT gT) c2) (a (b gU gU) (d (d gW gW) (b gX gX))))))))) (N (V (U (B 70 b5 (B 49 b5 (B 28 b5 (B 7 b5 (C 3 (C 4 (d dE dE) (d (B 4 (my 4 50 41) (A 2 hC hC)) dH)) (d (d (B 3 (my 3 50 41) (a (j (b (mz 3 12 3) (my 3 12 12)) (a fL aE)) (a bS bU))) dE) (d dH dH)))))))))))
lemma pB:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma pC:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma pD:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma pE:M 2 2 1 0 0 0 2 0 3 0 0:=R rfl
lemma pF:M 2 2 1 0 0 0 2 0 3 0 1:=R rfl
lemma pG:M 2 2 1 0 0 0 2 0 5 0 0:=R rfl
lemma pH:M 2 2 1 0 0 0 2 0 5 0 1:=R rfl
lemma pI:M 2 1 2 0 0 2 0 0 7 0 0:=Q rfl
lemma pJ:M 2 1 2 0 0 2 0 0 7 1 0:=Q rfl
lemma pK:M 3 2 1 0 0 0 3 0 9 0 0:=R rfl
lemma pL:M 3 2 1 0 0 0 3 0 9 0 1:=R rfl
lemma pM:M 2 2 1 0 0 0 2 0 12 0 0:=R rfl
lemma pN:M 2 2 1 0 0 0 2 0 12 0 1:=R rfl
lemma pO:M 2 2 1 0 0 0 2 0 14 0 0:=R rfl
lemma pP:M 2 2 1 0 0 0 2 0 14 0 1:=R rfl
lemma pQ:M 2 2 1 0 0 0 2 0 16 0 0:=R rfl
lemma pR:M 2 2 1 0 0 0 2 0 16 0 1:=R rfl
lemma pS:M 2 2 1 0 0 0 2 0 18 0 0:=R rfl
lemma pT:M 2 2 1 0 0 0 2 0 18 0 1:=R rfl
lemma pU:M 2 1 2 0 0 2 0 0 20 0 0:=Q rfl
lemma pV:M 2 1 2 0 0 2 0 0 20 1 0:=Q rfl
abbrev hE:=mz 4 9 1
abbrev hF:=l (Z 2 0 0 aM (U aM)) (b hE hE)
abbrev bD:=a eG c8
abbrev hG:=d bD bD
abbrev hH:=h bC (h bC (d bD hG))
abbrev hI:=my 5 15 7
abbrev hJ:=my 13 15 7
abbrev hK:=my 7 8 2
abbrev hL:=e (mr 2 8) cS
abbrev aQ:=a aL (e cK cK)
abbrev dI:=h aJ aQ
abbrev hM:=h aJ dI
abbrev dJ:=d aQ aQ
abbrev b6:=d aQ dJ
abbrev hN:=d aQ (d b6 b6)
abbrev hO:=my 14 15 4
abbrev hP:=my 6 60 34
abbrev hQ:=h bC bD
abbrev hR:=l (Z 3 0 0 (V (U bN)) (V eR)) (d hQ hQ)
abbrev hS:=a hR hR
abbrev hT:=my 16 60 29
abbrev hU:=b hT hT
abbrev hV:=my 3 61 41
abbrev b7:=mz 3 15 2
abbrev hW:=e b7 dI
abbrev hX:=a hW hW
abbrev hY:=d hX hX
abbrev hZ:=mz 6 15 3
abbrev dK:=b hZ hZ
abbrev h0:=m a6 a6
abbrev h1:=a (m bZ (m bR bR)) (m h0 h0)
abbrev dL:=my 8 61 35
abbrev dM:=my 7 15 6
abbrev h2:=b dM (b dM dM)
abbrev h3:=d h2 h2
abbrev h4:=b h3 h3
abbrev h5:=my 2 16 8
abbrev b8:=a aQ (e h5 h5)
abbrev b9:=d b8 (d b8 b8)
abbrev h6:=e b9 (b b9 b9)
abbrev a2:=my 7 121 72
abbrev dN:=b a2 a2
abbrev h7:=a cQ aP
abbrev cA:=a h7 h7
abbrev dO:=l aA aP
abbrev a3:=l aA (a dO dO)
abbrev aK:=a aZ fC
abbrev h8:=a g4 aE
abbrev h9:=i aM aX
abbrev iA:=mz 2 30 1
abbrev aR:=e iA iA
abbrev iB:=i aX aX
abbrev iC:=Z 1 0 1 a1 (U (a (G 0 bB iB) a0))
abbrev iD:=k (a (i (i (G 0 bB h9) a0) a1) aR) (k aR iC)
abbrev iE:=D 7 (b dN dN) (B 7 a2 (B 7 a2 (B 7 a2 (B 7 a2 (C 4 (j (a cA cA) (j a3 (j aK h8))) (D 2 iD iD))))))
abbrev iF:=a iB a0
abbrev iG:=mz 2 16 1
abbrev iH:=A 2 (a aR (a iF iF)) (A 2 aR (a (i e1 aI) (e iG iG)))
abbrev iI:=my 5 121 55
abbrev iJ:=b iI iI
abbrev iK:=B 4 dN (h (D 2 iH iH) (b iJ iJ))
abbrev iL:=D 4 iK iK
abbrev p0:=K 30 (J 3 (g (J 1 (J 2 (f (f (c (c pB (c (g pC pD) (c (g pE pF) (c (g pG pH) (f pI pJ))))) (c (g pK pL) (c (g pM pN) (c (g pO pP) (c (g pQ pR) (c (g pS pT) (f pU pV))))))) (N (U (V (U (a hF hF)))))) (N (U (V (U (l hG (l bD (m hH hH)))))))) (N (U (V (U (m (d (a (C 1 bY bY) (b (my 4 10 10) (mz 4 10 4))) (b hI hI)) (b hJ hJ))))))) (N (V (U (d (a (L 1 (b hK hK) (m hL (d cM cM))) (d hM hM)) (a hN (b hO hO))))))) (N (V (U (d (b (b hP hP) (a hS hS)) (b hU hU)))))) (N (V (U (d (b (E 3 hV (E 3 hV (j hY (B 3 (my 6 31 20) (j dK h1))))) (b dL (b dL dL))) (a (a h4 h4) (h b9 (d h6 h6)))))))) (N (V (U (D 16 (D 7 iE iE) (D 8 iL iL)))))
abbrev iM:=my 6 121 55
abbrev iN:=my 4 6 3
abbrev iO:=j fM (m cT (b iN iN))
abbrev iP:=b (my 6 15 15) (mz 6 15 6)
abbrev iQ:=b (my 6 30 30) (mz 6 30 6)
abbrev iR:=my 15 121 55
abbrev cB:=d (C 6 (b iM iM) (j (a (a iO iP) iQ) (j iQ (j iP h1)))) (b iR iR)
abbrev dP:=my 14 60 27
abbrev iS:=b dP (b dP dP)
abbrev dQ:=my 2 30 15
abbrev dR:=a (e dQ dQ) b8
abbrev cC:=d dR (d dR dR)
abbrev iT:=e cC (b cC cC)
abbrev iU:=a (b iS iS) (h cC (d iT iT))
abbrev aC:=my 15 121 72
abbrev dS:=a cO gQ
abbrev iV:=i (e a8 aG) aI
abbrev cD:=C 1 iV iV
abbrev iW:=C 2 cD cD
abbrev iX:=Z 15 0 0 (V (U aJ)) (V hN)
abbrev iY:=h aJ (h aJ b6)
abbrev dT:=d dJ dJ
abbrev iZ:=l aQ (m dT dT)
abbrev p5:=B 15 aC (B 15 aC (B 15 aC (B 15 aC (B 15 aC (B 15 aC (B 15 aC (B 15 aC (B 15 aC (a (a (C 8 (C 4 (a dS aK) (A 2 cD cD)) (A 4 iW iW)) (a iX iX)) (a (l b6 (l dI (m iY iY))) (a iZ iZ)))))))))))
abbrev cE:=my 3 9 7
abbrev dU:=my 3 5 2
abbrev i0:=b cE cE
abbrev i1:=e i0 i0
abbrev dV:=h dQ aR
abbrev dW:=my 3 15 5
abbrev i2:=b dW dW
abbrev dX:=my 3 15 0
abbrev i3:=h dV (h dV (e dV (a (e dW i2) (e dX (b dX dX)))))
abbrev i4:=mz 9 16 3
abbrev i5:=mz 8 30 4
abbrev i6:=mz 8 62 4
abbrev i7:=C 13 (j (a (a (m (E 3 cE (E 3 cE (G 3 dU (G 3 dU (G 3 dU (h cO (a bX bX))))))) (d i1 i1)) (b (mz 9 15 5) (h aJ dT))) i3) (j i3 (B 3 (my 9 31 15) (a (C 3 i2 iO) (b i4 i4))))) (B 13 (my 13 121 66) (a (a (H 13 (d aU aU) (H 13 aT (C 7 (C 3 dS dS) (A 7 (Z 7 0 0 (V (U aG)) (V (h aG (h aG (h aG (h aG aL)))))) f0)))) (d (h (my 2 30 30) (h (mz 2 30 2) a3)) (b i5 i5))) (d (h (my 2 62 62) (h (mz 2 62 2) (a a3 (a b1 b1)))) (b i6 i6))))
abbrev i8:=B 19 i7 i7
abbrev i9:=B 38 i8 i8
abbrev jA:=D 76 i9 i9
lemma s5:M 22 121 95 379 3325 0 950 0 0 0 0:=K 304 (K 39 p0 (N (V (B 33 cB (B 27 cB (B 21 cB (B 15 cB (E 15 (b iU iU) (B 15 (b aC (b aC aC)) p5))))))))) (N (V (C 152 jA jA)))
lemma qD:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma qE:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
lemma qF:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma qG:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma qH:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma qI:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
lemma qJ:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma qK:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
lemma qL:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma qM:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma qN:M 2 2 1 0 0 0 2 1 12 0 0:=R rfl
lemma qO:M 2 2 1 0 0 0 2 1 12 0 1:=R rfl
lemma qP:M 3 1 2 0 0 3 0 1 14 0 0:=Q rfl
lemma qQ:M 3 1 2 0 0 3 0 1 14 1 0:=Q rfl
lemma qR:M 3 1 2 0 0 3 0 1 17 0 0:=Q rfl
lemma qS:M 3 1 2 0 0 3 0 1 17 1 0:=Q rfl
lemma qT:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma qU:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
lemma qV:M 3 2 1 0 0 0 3 1 22 0 0:=R rfl
lemma qW:M 3 2 1 0 0 0 3 1 22 0 1:=R rfl
lemma qX:M 2 2 1 0 0 0 2 1 25 0 0:=R rfl
lemma qY:M 2 2 1 0 0 0 2 1 25 0 1:=R rfl
lemma qZ:M 3 1 2 0 0 3 0 1 27 0 0:=Q rfl
lemma q0:M 3 1 2 0 0 3 0 1 27 1 0:=Q rfl
lemma q1:M 2 1 2 0 0 2 0 1 30 0 0:=Q rfl
lemma q2:M 2 1 2 0 0 2 0 1 30 1 0:=Q rfl
lemma q3:M 2 1 2 0 0 2 0 1 32 0 0:=Q rfl
lemma q4:M 2 1 2 0 0 2 0 1 32 1 0:=Q rfl
lemma q5:M 3 2 1 0 0 0 3 1 34 0 0:=R rfl
lemma q6:M 3 2 1 0 0 0 3 1 34 0 1:=R rfl
lemma q7:M 2 2 1 0 0 0 2 1 37 0 0:=R rfl
lemma q8:M 2 2 1 0 0 0 2 1 37 0 1:=R rfl
lemma q9:M 3 1 2 0 0 3 0 1 39 0 0:=Q rfl
lemma rA:M 3 1 2 0 0 3 0 1 39 1 0:=Q rfl
lemma rB:M 2 1 2 0 0 2 0 1 42 0 0:=Q rfl
lemma rC:M 2 1 2 0 0 2 0 1 42 1 0:=Q rfl
lemma rD:M 2 1 2 0 0 2 0 1 44 0 0:=Q rfl
lemma rE:M 2 1 2 0 0 2 0 1 44 1 0:=Q rfl
lemma rF:M 3 2 1 0 0 0 3 1 46 0 0:=R rfl
lemma rG:M 3 2 1 0 0 0 3 1 46 0 1:=R rfl
lemma rH:M 2 2 1 0 0 0 2 1 49 0 0:=R rfl
lemma rI:M 2 2 1 0 0 0 2 1 49 0 1:=R rfl
lemma rJ:M 3 1 2 0 0 3 0 1 51 0 0:=Q rfl
lemma rK:M 3 1 2 0 0 3 0 1 51 1 0:=Q rfl
lemma rL:M 2 1 2 0 0 2 0 1 56 0 0:=Q rfl
lemma rM:M 2 1 2 0 0 2 0 1 56 1 0:=Q rfl
lemma rN:M 3 2 1 0 0 0 3 1 58 0 0:=R rfl
lemma rO:M 3 2 1 0 0 0 3 1 58 0 1:=R rfl
lemma rP:M 2 2 1 0 0 0 2 1 61 0 0:=R rfl
lemma rQ:M 2 2 1 0 0 0 2 1 61 0 1:=R rfl
lemma rR:M 3 1 2 0 0 3 0 1 63 0 0:=Q rfl
lemma rS:M 3 1 2 0 0 3 0 1 63 1 0:=Q rfl
lemma rT:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma rU:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma rV:M 2 1 2 0 0 2 0 1 68 0 0:=Q rfl
lemma rW:M 2 1 2 0 0 2 0 1 68 1 0:=Q rfl
lemma rX:M 3 2 1 0 0 0 3 1 70 0 0:=R rfl
lemma rY:M 3 2 1 0 0 0 3 1 70 0 1:=R rfl
lemma rZ:M 2 2 1 0 0 0 2 1 73 0 0:=R rfl
lemma r0:M 2 2 1 0 0 0 2 1 73 0 1:=R rfl
lemma r1:M 3 1 2 0 0 3 0 1 75 0 0:=Q rfl
lemma r2:M 3 1 2 0 0 3 0 1 75 1 0:=Q rfl
lemma r3:M 2 1 2 0 0 2 0 1 80 0 0:=Q rfl
lemma r4:M 2 1 2 0 0 2 0 1 80 1 0:=Q rfl
lemma r5:M 3 2 1 0 0 0 3 1 82 0 0:=R rfl
lemma r6:M 3 2 1 0 0 0 3 1 82 0 1:=R rfl
lemma r7:M 2 2 1 0 0 0 2 1 85 0 0:=R rfl
lemma r8:M 2 2 1 0 0 0 2 1 85 0 1:=R rfl
lemma r9:M 3 1 2 0 0 3 0 1 87 0 0:=Q rfl
lemma sA:M 3 1 2 0 0 3 0 1 87 1 0:=Q rfl
lemma sB:M 2 1 2 0 0 2 0 1 90 0 0:=Q rfl
lemma sC:M 2 1 2 0 0 2 0 1 90 1 0:=Q rfl
lemma sD:M 2 1 2 0 0 2 0 1 92 0 0:=Q rfl
lemma sE:M 2 1 2 0 0 2 0 1 92 1 0:=Q rfl
lemma sF:M 3 2 1 0 0 0 3 1 94 0 0:=R rfl
lemma sG:M 3 2 1 0 0 0 3 1 94 0 1:=R rfl
abbrev jB:=mz 5 11 1
abbrev jC:=e (my 2 5 4) h9
abbrev jD:=m jC jC
abbrev dY:=a jD jD
abbrev dZ:=a dY dY
abbrev jE:=mz 2 11 1
abbrev jF:=Z 2 0 0 (e jE jE) (U dB)
abbrev d0:=Z 2 0 0 aS (U aS)
abbrev jG:=a d0 d0
abbrev jH:=k (k jF gH) (a (i gJ aF) jG)
abbrev jI:=C 2 jH jH
abbrev jJ:=mz 7 7 2
abbrev jK:=mz 7 16 1
abbrev jL:=a bO bO
abbrev jM:=i (e c6 bV) aF
abbrev jN:=k (i (Z 2 0 0 (U (V (U aW))) fS) aF) jM
abbrev d1:=C 1 jN jN
abbrev jO:=a (i bN bN) (e bV bK)
abbrev jP:=a jO jO
abbrev jQ:=e jP jP
abbrev jR:=e dG dG
abbrev jS:=a (G 0 bP jR) (b (my 4 6 6) (mz 4 6 4))
abbrev jT:=mz 4 7 2
abbrev jU:=d (k (k jS jS) (a (a (G 0 bP (Z 4 0 0 (V (U bI)) (V cL))) (b jT jT)) g9)) jQ
abbrev jV:=my 8 47 13
abbrev jW:=my 7 48 15
abbrev jX:=j (d (E 2 (my 2 47 34) (C 2 (a jF jG) d1)) (b jV jV)) (C 3 (b jW jW) jU)
abbrev bE:=i (i aM b3) aI
abbrev jY:=i hL aI
abbrev jZ:=Z 1 0 1 bE (U jY)
abbrev j0:=my 7 61 17
abbrev j1:=mz 3 15 1
abbrev d2:=i c9 hA
abbrev j2:=k (b (my 3 30 20) (mz 3 30 2)) (k (b j1 j1) (E 1 (my 2 16 9) (a d2 aI)))
abbrev j3:=C 1 j2 j2
abbrev d3:=C 2 j3 j3
abbrev j4:=C 4 d3 d3
abbrev j5:=i bE bE
abbrev d4:=k j5 iC
abbrev j6:=my 6 61 17
abbrev j7:=d (C 2 d4 (C 1 d4 d4)) (b j6 j6)
abbrev cF:=my 47 121 68
abbrev j8:=b cF (b cF cF)
abbrev bF:=my 3 121 85
abbrev j9:=a (a (G 0 aD aO) b2) aK
abbrev d5:=a aK aK
abbrev kA:=k aK (a (G 0 aD c7) b2)
abbrev d6:=my 7 121 53
abbrev d7:=b d6 (b d6 d6)
abbrev d8:=b d7 d7
abbrev kB:=d (e (b (E 3 bF (E 3 bF (E 3 bF (D 3 bF (B 3 bF (A 2 (a j9 d5) (k (a (a (h a8 bA) aE) aK) kA))))))) d7) d8) (e d8 d8)
abbrev a4:=my 7 121 70
abbrev kC:=a a3 d5
abbrev kD:=k (a (i (Z 1 0 1 bA (U d2)) a1) aR) (k aR (Z 1 0 1 a1 (U (i d2 aI))))
abbrev kE:=B 7 a4 (B 7 a4 (C 4 (j kC (j a3 (j aK (a eZ aE)))) (D 2 kD kD)))
abbrev kF:=B 7 a4 kE
abbrev kG:=b a4 a4
abbrev bG:=B 7 kG kE
abbrev d9:=C 7 bG bG
abbrev kH:=b a4 kG
abbrev kI:=e bG (b kH kH)
abbrev kJ:=B 14 d9 d9
abbrev bH:=my 3 121 68
abbrev kK:=E 3 bH (E 3 bH (E 3 bH (E 3 bH (D 3 bH (j kC (j a3 (a (a cW aE) b1)))))))
abbrev kL:=B 3 kK kK
abbrev kM:=D 6 kL kL
abbrev kN:=D 7 bG bG
abbrev kO:=C 28 (C 12 kM kM) (C 14 kN kN)
abbrev sS:=K 202 (K 6 (J 29 (J 10 (J 9 (J 8 (f (c (c (c (c (c (g qD qE) (f qF qG)) (c (f qH qI) (c (g qJ qK) (f qL qM)))) (c (c (g qN qO) (f qP qQ)) (c (f qR qS) (c (f qT qU) (g qV qW))))) (c (c (c (g qX qY) (f qZ q0)) (c (f q1 q2) (c (f q3 q4) (g q5 q6)))) (c (c (g q7 q8) (f q9 rA)) (c (f rB rC) (c (f rD rE) (g rF rG)))))) (c (c (c (c (g rH rI) (f rJ rK)) (c gG (c (f rL rM) (g rN rO)))) (c (c (g rP rQ) (f rR rS)) (c (f rT rU) (c (f rV rW) (g rX rY))))) (c (c (c (g rZ r0) (f r1 r2)) (c gI (c (f r3 r4) (g r5 r6)))) (c (c (g r7 r8) (f r9 sA)) (c (f sB sC) (c (f sD sE) (g sF sG))))))) (N (U (V (U (a (a (a (b jB jB) dY) dZ) (a dZ dZ))))))) (N (U (V (U (C 4 jI jI)))))) (N (U (V (U (A 5 (C 4 (a (a (X 35 0 0 jJ (V jJ)) (b jK jK)) (h (my 2 24 12) (d jL jL))) (C 2 d1 d1)) (C 3 (d (E 2 (my 2 48 33) (k dA dA)) jQ) jU))))))) (N (U (V (U (C 5 jX jX)))))) (N (U (V (U (L 14 (C 8 (C 4 (d (A 2 (a (a (l (e bP dF) jR) (b (my 4 8 8) (mz 4 8 4))) (e bE bE)) (C 1 jZ jZ)) (b j0 j0)) d3) j4) (C 8 (C 3 j7 j7) j4))))))) (N (V (U (C 6 (b cF (b j8 j8)) (C 3 kB kB)))))) (N (V (U (C 104 (C 56 (D 14 (B 14 (C 7 kF kF) d9) (D 7 kI kI)) (D 28 kJ kJ)) (B 52 kO kO)))))
abbrev eA:=Z 1 0 1 (a (i b3 aS) d0) (U jM)
abbrev eB:=my 5 47 12
abbrev kP:=b eB (b eB eB)
abbrev kQ:=e (mz 3 23 2) (h (mz 2 23 1) (a (a c8 eH) eJ))
abbrev kR:=e (my 3 6 3) aO
abbrev kS:=a kR kR
abbrev kT:=B 3 (my 6 47 35) (j (d kQ kQ) (d e6 (a kS kS)))
abbrev kU:=C 6 (e (C 2 eA (C 1 eA eA)) (e kP kP)) (D 3 kT kT)
abbrev kV:=C 9 kU kU
abbrev eC:=my 6 61 22
abbrev eD:=k j5 (Z 1 0 1 a1 (U jY))
abbrev kW:=E 2 eD (D 1 eD eD)
abbrev kX:=C 6 (d (E 3 (my 3 61 39) (j (e cA cA) (j (h (my 3 15 10) (e b7 (b b7 b7))) (a (l (Z 0 0 3 (V (U aN)) (V (U bT))) (e aZ aZ)) (e aE aE))))) (b eC (b eC eC))) (B 6 (my 12 61 42) (C 3 kW kW))
abbrev kY:=a a6 a6
abbrev kZ:=j hY (B 3 (my 6 31 19) (j dK (d h8 (a kY kY))))
abbrev cG:=my 6 61 32
abbrev k0:=mz 6 8 3
abbrev k1:=mz 6 31 3
abbrev k2:=Y 123 6 3 (D 3 kZ kZ) (U (D 3 cG (B 3 cG (B 3 cG (B 3 cG (a (a (a (L 3 aV cT) (b k0 k0)) dK) (b k1 k1)))))))
abbrev k3:=B 3 (my 3 121 87) (A 2 (a (a (G 0 aD dO) (b (mz 3 15 3) (my 3 15 15))) d5) (k j9 kA))
abbrev k4:=D 3 k3 k3
abbrev k5:=C 6 k4 k4
abbrev k6:=C 12 k5 k5
abbrev k7:=C 24 k6 k6
abbrev k8:=C 96 (A 36 (L 18 kV kV) (C 18 (B 9 kX kX) (C 9 k2 k2))) (B 48 k7 k7)
abbrev k9:=B 168 k8 k8
abbrev eE:=B 336 k9 k9
lemma s6:M 95 121 95 2280 1424 0 2653 1 2 0 0:=K 1344 (K 672 sS (N (V (U eE)))) (N (V (U (B 672 eE eE))))


theorem first0 : Masked.Aug Masked.firstMask 98 50 13 223 21 0 1990 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact s4

theorem second1 : Masked.Aug Masked.secondMask 22 121 95 379 3325 0 950 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact s5

theorem square2 : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 95 121 95 2280 1424 0 2653 := by
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact s6

end CriticalTensor.GapTransfers.SeedsUpper39X43

/- # Upper unit start at deficit 39 and shift 43 -/

namespace CriticalTensor.GapTransfers

theorem upper_39_43 : Spans 121 215 333 12988 := by
  refine upper_cyclic29 (d:=39) (x:=43) (y:=137)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper39X43.second1
  refine upper_square29 (N:=98) (D:=95) (A:=121) (r:=1043) (s:=2280)
    (a:=381) (g:=5681) (w:=2653) (by decide) ?_ SeedsUpper39X43.square2
  exact upper_head29 (N:=98) (B:=50) (h:=13) (R:=223) (g:=21)
    (t:=5) (r:=20) (G:=2213) (p:=11) (X:=95) 41 17 37
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper39X43.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper44X53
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
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@E 0
abbrev f:=@F 0
abbrev g:=@A 1
abbrev h:=@I 0
abbrev i:=@J 0
abbrev j:=@C 3
abbrev k:=@G 0
abbrev l:=@A 3
abbrev m:=@H 0
abbrev n:=@K 0
abbrev o:=@A 2
abbrev p:=@C 2
abbrev q:=@B 3
abbrev r:=@C 1
abbrev s:=@S 0
abbrev t:=@E 3
abbrev u:=@D 1
abbrev v:=@O 0
abbrev w:=@L 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma CP:M 1 93 3 0 91 0 0 1 0 0 0:=P rfl
lemma CQ:M 1 2 2 0 2 0 0 1 1 0 0:=P rfl
lemma CR:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma CS:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
lemma CT:M 1 2 2 0 2 0 0 1 4 0 0:=P rfl
lemma CU:M 1 2 2 0 2 0 0 1 5 0 0:=P rfl
abbrev lZ:=my 3 5 5
abbrev gE:=mz 4 5 1
abbrev cY:=b gE gE
abbrev l0:=b gE cY
abbrev dY:=mz 3 5 3
abbrev l1:=c dY (b dY dY)
abbrev l2:=f l1 l1
abbrev gF:=my 5 23 0
abbrev gG:=my 5 47 15
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma CW:M 6 93 1 0 41 0 310 1 0 0 3:=R rfl
lemma CX:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma CY:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev l3:=i CX CY
abbrev dZ:=mz 2 2 2
abbrev a7:=X 0 0 0 dZ (V dZ)
abbrev cZ:=mz 2 4 1
abbrev aG:=mz 2 5 1
abbrev aY:=c aG aG
abbrev l4:=s a7 aY
abbrev l5:=mz 4 13 2
abbrev l6:=mz 4 11 2
abbrev aT:=mr 2 4
abbrev aC:=mz 2 3 1
abbrev bF:=c aC aC
abbrev bG:=s a7 bF
abbrev gH:=d bG bG
abbrev gI:=k aT gH
abbrev gJ:=mz 2 23 1
abbrev a8:=mz 2 2 1
abbrev l7:=mr 2 2
abbrev gK:=c l7 a8
abbrev gL:=Z 1 0 1 (V (U a8)) (U gK)
abbrev aK:=mz 2 9 1
abbrev aU:=c aK aK
abbrev l8:=mz 2 12 1
abbrev d0:=c l8 l8
abbrev l9:=Z 1 0 1 (c gJ gJ) (U (s (a gL aU) d0))
lemma CZ:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma C0:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev aI:=c cZ cZ
abbrev d1:=my 4 6 3
abbrev mA:=b d1 d1
abbrev mB:=my 4 13 13
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aL:=k a7 aA
abbrev bH:=my 2 6 3
abbrev mC:=c bH bH
abbrev aZ:=a aL mC
abbrev c0:=my 2 12 6
abbrev d2:=a aZ (c c0 c0)
abbrev mD:=my 4 47 30
abbrev C1:=h (I 4 (n (h CP (i (i (i (i (i (n (h CQ (h CR (h CS (h CT CU)))) (N (U (V (U (mz 2 5 2)))))) (N (U (V lZ)))) (N (V (U (f l0 l0))))) (N (V (U (a l2 l2))))) (N (V (U (b gF (b gF gF)))))) (N (V (U (b gG (b gG gG))))))) CW) (J 2 (J 2 (i (i (i (n l3 (N (V (U a7)))) (N (U cZ))) (N (V (d l4 l4)))) (N (V (b l5 l5)))) (N (V (o (b l6 l6) (g gI gI))))) (N (V (u l9 l9))))) (i (i (i (i (i (n (n CZ C0) (N (U a7))) (N (U aI))) (N (V mA))) (N (V (b mB mB)))) (N (V (d d2 d2)))) (N (V (b mD mD))))
lemma C2:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma C3:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma C4:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma C5:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
lemma C6:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma C7:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
lemma C8:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma C9:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
lemma Da:M 2 1 2 0 0 2 0 1 18 0 0:=Q rfl
lemma Db:M 2 1 2 0 0 2 0 1 18 1 0:=Q rfl
lemma Dc:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma Dd:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
abbrev aO:=f aA aA
abbrev aE:=m aA aO
abbrev gM:=k aC aE
abbrev mE:=d gM gM
abbrev mF:=b (my 6 11 11) (mz 6 11 6)
abbrev aB:=w aC aA
abbrev a9:=f aB aB
abbrev aP:=mr 2 3
abbrev d3:=E 2 aP (u aP aP)
abbrev c1:=G 3 aC d3
abbrev d4:=G 3 aC (G 3 aC c1)
abbrev gN:=f a9 a9
abbrev mG:=a (F 3 a9 d4) gN
abbrev mH:=l mF mG
abbrev bI:=b (mz 3 11 3) (my 3 11 11)
abbrev mI:=c bI bI
abbrev b1:=my 2 4 2
abbrev bA:=c aT b1
abbrev mJ:=G 2 bA (O 1 bA bA)
abbrev aH:=k aC aB
abbrev b2:=f aH aH
abbrev mK:=b b2 b2
abbrev mL:=c a9 a9
abbrev mM:=l (c mI mI) (a (w mJ mK) (v mL mL))
abbrev mN:=b (mz 3 23 3) (my 3 23 23)
abbrev mO:=O 3 aB d3
abbrev aF:=b (mz 3 9 3) (my 3 9 9)
abbrev mP:=c aF aF
abbrev b3:=a aE aE
abbrev mQ:=l (c mN mN) (a (m mO mP) (c b3 b3))
abbrev mR:=D 3 mQ mQ
lemma Do:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma Dp:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma Dq:M 2 1 2 0 0 2 0 1 24 0 0:=Q rfl
lemma Dr:M 2 1 2 0 0 2 0 1 24 1 0:=Q rfl
abbrev mS:=i Dq Dr
lemma Ds:M 2 1 2 0 0 2 0 1 26 0 0:=Q rfl
lemma Dt:M 2 1 2 0 0 2 0 1 26 1 0:=Q rfl
abbrev mT:=i Ds Dt
lemma Du:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma Dv:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
abbrev mU:=i Du Dv
lemma Dw:M 3 2 1 0 0 0 3 1 30 0 0:=R rfl
lemma Dx:M 3 2 1 0 0 0 3 1 30 0 1:=R rfl
lemma Dy:M 2 1 2 0 0 2 0 1 33 0 0:=Q rfl
lemma Dz:M 2 1 2 0 0 2 0 1 33 1 0:=Q rfl
lemma DA:M 3 2 1 0 0 0 3 1 35 0 0:=R rfl
lemma DB:M 3 2 1 0 0 0 3 1 35 0 1:=R rfl
lemma DC:M 2 2 1 0 0 0 2 1 38 0 0:=R rfl
lemma DD:M 2 2 1 0 0 0 2 1 38 0 1:=R rfl
lemma DE:M 2 1 2 0 0 2 0 1 40 0 0:=Q rfl
lemma DF:M 2 1 2 0 0 2 0 1 40 1 0:=Q rfl
abbrev mV:=i DE DF
lemma DG:M 2 2 1 0 0 0 2 1 42 0 0:=R rfl
lemma DH:M 2 2 1 0 0 0 2 1 42 0 1:=R rfl
abbrev mW:=n DG DH
lemma DI:M 2 1 2 0 0 2 0 1 44 0 0:=Q rfl
lemma DJ:M 2 1 2 0 0 2 0 1 44 1 0:=Q rfl
abbrev gO:=my 2 24 18
abbrev gP:=mr 2 6
abbrev b4:=mz 2 6 1
abbrev mX:=c gP b4
abbrev aV:=c b4 b4
abbrev a0:=s mX aV
abbrev d5:=Z 2 0 0 (U (V (U a8))) aI
abbrev mY:=mz 4 6 2
abbrev gQ:=b mY mY
abbrev a1:=c b4 bH
abbrev b5:=s bF bF
abbrev b6:=Y 3 0 0 b5 (U a1)
abbrev mZ:=e a1 b6
abbrev gR:=a mZ mZ
abbrev a2:=b dY lZ
abbrev bJ:=a a2 aE
abbrev gS:=d bJ bJ
abbrev m0:=b (my 4 9 9) (mz 4 9 4)
abbrev m1:=my 12 23 8
abbrev gT:=f (H 3 (f gS gS) (f (t c0 (m c1 m0)) (b (mz 7 12 7) (my 7 12 12)))) (b m1 m1)
abbrev d6:=mz 3 23 2
abbrev m2:=c d6 (e gJ d2)
abbrev d7:=G 3 aC (H 3 aA d3)
abbrev d8:=mz 3 3 2
abbrev m3:=X 3 0 0 d8 (V aB)
abbrev gU:=a m3 m3
abbrev gV:=mz 3 7 1
abbrev d9:=c gV (b gV gV)
abbrev m4:=a gU gU
abbrev m5:=q (my 6 47 29) (l (d m2 m2) (a (m (e d7 gU) (c d9 d9)) (d m4 m4)))
abbrev m6:=j m5 m5
lemma DR:M 3 2 1 0 0 0 3 1 46 0 0:=R rfl
lemma DS:M 3 2 1 0 0 0 3 1 46 0 1:=R rfl
lemma DT:M 2 1 2 0 0 2 0 1 49 0 0:=Q rfl
lemma DU:M 2 1 2 0 0 2 0 1 49 1 0:=Q rfl
abbrev m7:=i DT DU
lemma DV:M 2 1 2 0 0 2 0 1 51 0 0:=Q rfl
lemma DW:M 2 1 2 0 0 2 0 1 51 1 0:=Q rfl
abbrev m8:=i DV DW
lemma DX:M 3 2 1 0 0 0 3 1 53 0 0:=R rfl
lemma DY:M 3 2 1 0 0 0 3 1 53 0 1:=R rfl
lemma DZ:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma D0:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma D1:M 2 2 1 0 0 0 2 1 58 0 0:=R rfl
lemma D2:M 2 2 1 0 0 0 2 1 58 0 1:=R rfl
lemma D3:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma D4:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma D5:M 2 1 2 0 0 2 0 1 62 0 0:=Q rfl
lemma D6:M 2 1 2 0 0 2 0 1 62 1 0:=Q rfl
abbrev m9:=i D5 D6
lemma D7:M 2 2 1 0 0 0 2 1 64 0 0:=R rfl
lemma D8:M 2 2 1 0 0 0 2 1 64 0 1:=R rfl
lemma D9:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma Ea:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma Eb:M 3 2 1 0 0 0 3 1 68 0 0:=R rfl
lemma Ec:M 3 2 1 0 0 0 3 1 68 0 1:=R rfl
lemma Ed:M 2 2 1 0 0 0 2 1 71 0 0:=R rfl
lemma Ee:M 2 2 1 0 0 0 2 1 71 0 1:=R rfl
lemma Ef:M 2 1 2 0 0 2 0 1 73 0 0:=Q rfl
lemma Eg:M 2 1 2 0 0 2 0 1 73 1 0:=Q rfl
abbrev nA:=i Ef Eg
lemma Eh:M 2 2 1 0 0 0 2 1 75 0 0:=R rfl
lemma Ei:M 2 2 1 0 0 0 2 1 75 0 1:=R rfl
lemma Ej:M 2 1 2 0 0 2 0 1 77 0 0:=Q rfl
lemma Ek:M 2 1 2 0 0 2 0 1 77 1 0:=Q rfl
lemma El:M 2 1 2 0 0 2 0 1 79 0 0:=Q rfl
lemma Em:M 2 1 2 0 0 2 0 1 79 1 0:=Q rfl
lemma En:M 3 2 1 0 0 0 3 1 81 0 0:=R rfl
lemma Eo:M 3 2 1 0 0 0 3 1 81 0 1:=R rfl
lemma Ep:M 2 2 1 0 0 0 2 1 84 0 0:=R rfl
lemma Er:M 2 2 1 0 0 0 2 1 84 0 1:=R rfl
lemma Es:M 2 2 1 0 0 0 2 1 86 0 0:=R rfl
lemma Et:M 2 2 1 0 0 0 2 1 86 0 1:=R rfl
lemma Eu:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma Ev:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma Ew:M 3 1 2 0 0 3 0 1 90 0 0:=Q rfl
lemma Ex:M 3 1 2 0 0 3 0 1 90 1 0:=Q rfl
abbrev nB:=my 2 23 4
abbrev nC:=c nB nB
abbrev nD:=my 2 3 0
abbrev bK:=a aA (c nD nD)
abbrev eA:=a mC bK
abbrev nE:=my 2 12 0
abbrev bL:=mz 2 7 1
abbrev gW:=c b1 b1
abbrev c2:=a aA gW
abbrev gX:=d c2 (d c2 c2)
abbrev nF:=f gX gX
abbrev nG:=b (mz 3 7 3) (my 3 7 7)
abbrev gY:=m aA nG
abbrev eB:=m aA b3
abbrev nH:=a gY eB
abbrev gZ:=d nH nH
abbrev eC:=a a9 a9
abbrev eD:=d eC eC
abbrev aW:=mz 2 11 1
abbrev nI:=d aZ aZ
abbrev g0:=d aZ nI
abbrev g1:=f g0 g0
abbrev nJ:=my 11 12 5
abbrev nK:=my 2 12 4
abbrev aQ:=e aG aL
abbrev c3:=e aG aQ
abbrev nL:=w aG c3
abbrev eE:=k aG nL
abbrev g2:=f eE eE
abbrev b7:=s bF aU
abbrev nM:=my 2 6 6
abbrev c4:=e nM aE
abbrev eF:=a b6 c4
abbrev nN:=e b7 eF
abbrev nO:=my 11 47 18
abbrev eG:=k l7 bG
abbrev bM:=Z 2 0 0 aV (U aV)
abbrev c5:=d bM bM
abbrev nP:=o mF (e (g eG eG) c5)
abbrev nQ:=L 3 bH (t b4 (t b4 d4))
abbrev nR:=a (a nQ gN) (b (my 6 12 12) (mz 6 12 6))
abbrev nS:=C 10 (b nO nO) (A 6 (p nP nP) (j nR nR))
abbrev nT:=my 5 47 25
abbrev eH:=d aL aL
abbrev aR:=f aL eH
abbrev eI:=k aG aR
abbrev eJ:=f eH eH
abbrev nU:=a eJ eJ
abbrev c6:=my 2 8 4
abbrev g3:=mz 2 8 1
abbrev eK:=c g3 g3
abbrev c7:=mz 4 4 1
abbrev nV:=mz 4 8 3
abbrev nW:=b nV nV
abbrev nX:=c nW nW
abbrev nY:=Z 12 0 0 (U (V (U c7))) nX
abbrev g4:=my 3 4 1
abbrev g5:=b g4 g4
abbrev nZ:=c g4 g5
abbrev n0:=f nZ nZ
abbrev n1:=a n0 n0
abbrev b8:=b (mz 3 4 3) (my 3 4 4)
abbrev n2:=w bA (w b1 b8)
abbrev n3:=B 2 (mz 4 12 3) (g n2 n2)
abbrev n4:=my 3 23 12
abbrev aS:=a aO aO
abbrev aM:=m aA aS
abbrev g6:=a aM aM
abbrev g7:=m aA g6
abbrev b9:=c cZ b1
abbrev eL:=e aT b9
abbrev bN:=mz 3 3 1
abbrev bO:=mz 3 3 3
abbrev g8:=X 0 0 0 (V bO) bO
abbrev cA:=b bO g8
abbrev c8:=Z 6 0 0 (U (V (U bN))) cA
abbrev n5:=my 3 7 4
abbrev n6:=a (w eL c8) (e n5 (c n5 gM))
abbrev n7:=o (e n4 (c n4 (k aC g7))) (g n6 n6)
abbrev n8:=D 2 n7 n7
abbrev n9:=C 4 n8 n8
abbrev g9:=a c1 aS
abbrev hA:=b (mz 3 12 3) (my 3 12 12)
abbrev hB:=my 5 6 3
abbrev oA:=a aO aF
abbrev bB:=k aC aH
abbrev oB:=f bB bB
abbrev oC:=w bH oB
abbrev oD:=a oC oC
abbrev oE:=b (d (l (a bI b3) (a g9 hA)) (a (a g8 g6) (b (mz 3 24 3) (my 3 24 24)))) (a (a (f (b (mz 5 6 5) (my 5 6 6)) (b hB hB)) (d oA oA)) (a oD oD))
lemma Jh:M 93 93 4 105 27 0 2993 1 0 0 0:=I 53 (I 24 (I 24 C1 (J 12 (J 6 (K 6 (i (i (h (i C2 C3) (h (i C4 C5) (h (i C6 C7) (h (i C8 C9) (h (i Da Db) (i Dc Dd)))))) (N (U (V (U (e c0 (f mE mE))))))) (N (V (U (b (my 12 13 13) (mz 12 13 12)))))) (N (V (U (j mH mH))))) (N (V (U (j mM mM))))) (N (V (U (C 6 mR mR)))))) (J 12 (K 6 (J 3 (J 3 (i (i (h (h (h (n Do Dp) mS) (h mT (h mU (n Dw Dx)))) (h (h (i Dy Dz) (n DA DB)) (h (n DC DD) (h mV (h mW (i DI DJ)))))) (N (U (V gO)))) (N (U (V (U (b (my 8 24 12) (mz 8 24 4))))))) (N (U (V (U (d (j (Z 2 0 0 d0 (U d0)) (g (r a0 a0) (a (k aT (d d5 d5)) gQ))) (a gR gR))))))) (N (U (V (U gT))))) (N (V (U (F 3 gT gT))))) (N (V (U (C 6 m6 m6)))))) (J 27 (K 20 (J 3 (J 3 (i (i (h (h (h (n DR DS) (h m7 (h m8 (n DX DY)))) (h (h (n DZ D0) (n D1 D2)) (h (n D3 D4) (h m9 (h (n D7 D8) (i D9 Ea)))))) (h (h (n Eb Ec) (h (n Ed Ee) (h nA (h (n Eh Ei) (i Ej Ek))))) (h (h (i El Em) (n En Eo)) (h (n Ep Er) (h (n Es Et) (h (n Eu Ev) (i Ew Ex))))))) (N (U (V (a nC (a eA (c nE nE))))))) (N (U (V (U (a (a (k bL (w bL gX)) (b (mz 7 15 7) (my 7 15 15))) (a nF nF))))))) (N (U (V (U (l (d gZ gZ) (a (f (j eC (a d3 aF)) eD) (f eD eD)))))))) (N (U (V (U (j (a (m (e aW (e aW g0)) (b (mz 11 15 11) (my 11 15 15))) (a g1 g1)) (l (m (b nJ nJ) (e (c nK nK) (f g2 g2))) (a (d mG gR) (d nN nN))))))))) (N (U (V (U (C 10 nS nS)))))) (N (U (V (U (C 14 (C 8 (C 5 (b nT (b nT (a (k aG (a eI eI)) (a nU nU)))) (A 4 (a (e (e (ml 2 9 1 7 1 0) (k (my 2 3 2) (e c6 eK))) nY) (b (mz 6 14 6) (e eB (c eB eB)))) (D 4 (a n1 n1) (o n3 n3)))) n9) (C 8 (j oE oE) n9)))))))
lemma ES:M 2 2 1 0 0 0 1 0 0 0 0:=R rfl
lemma ET:M 2 2 1 0 0 0 1 0 0 0 1:=R rfl
lemma EU:M 2 1 2 0 0 2 0 0 2 0 0:=Q rfl
lemma EV:M 2 1 2 0 0 2 0 0 2 1 0:=Q rfl
lemma EW:M 2 1 2 0 0 2 0 0 4 0 0:=Q rfl
lemma EX:M 2 1 2 0 0 2 0 0 4 1 0:=Q rfl
lemma EY:M 2 2 1 0 0 0 2 0 6 0 0:=R rfl
lemma EZ:M 2 2 1 0 0 0 2 0 6 0 1:=R rfl
lemma E0:M 3 1 2 0 0 3 0 0 8 0 0:=Q rfl
lemma E1:M 3 1 2 0 0 3 0 0 8 1 0:=Q rfl
lemma E2:M 2 1 2 0 0 2 0 0 11 0 0:=Q rfl
lemma E3:M 2 1 2 0 0 2 0 0 11 1 0:=Q rfl
lemma E4:M 2 2 1 0 0 0 2 0 13 0 0:=R rfl
lemma E5:M 2 2 1 0 0 0 2 0 13 0 1:=R rfl
lemma E6:M 2 1 2 0 0 2 0 0 15 0 0:=Q rfl
lemma E7:M 2 1 2 0 0 2 0 0 15 1 0:=Q rfl
lemma E8:M 2 1 2 0 0 2 0 0 17 0 0:=Q rfl
lemma E9:M 2 1 2 0 0 2 0 0 17 1 0:=Q rfl
lemma Fa:M 2 2 1 0 0 0 2 0 19 0 0:=R rfl
lemma Fb:M 2 2 1 0 0 0 2 0 19 0 1:=R rfl
lemma Fc:M 2 1 2 0 0 2 0 0 21 0 0:=Q rfl
lemma Fd:M 2 1 2 0 0 2 0 0 21 1 0:=Q rfl
lemma Fe:M 2 1 2 0 0 2 0 0 23 0 0:=Q rfl
lemma Ff:M 2 1 2 0 0 2 0 0 23 1 0:=Q rfl
lemma Fg:M 2 2 1 0 0 0 2 0 25 0 0:=R rfl
lemma Fh:M 2 2 1 0 0 0 2 0 25 0 1:=R rfl
lemma Fi:M 2 1 2 0 0 2 0 0 27 0 0:=Q rfl
lemma Fj:M 2 1 2 0 0 2 0 0 27 1 0:=Q rfl
lemma Fk:M 2 1 2 0 0 2 0 0 29 0 0:=Q rfl
lemma Fl:M 2 1 2 0 0 2 0 0 29 1 0:=Q rfl
lemma Fm:M 2 2 1 0 0 0 2 0 31 0 0:=R rfl
lemma Fn:M 2 2 1 0 0 0 2 0 31 0 1:=R rfl
lemma Fo:M 2 1 2 0 0 2 0 0 33 0 0:=Q rfl
lemma Fp:M 2 1 2 0 0 2 0 0 33 1 0:=Q rfl
lemma Fq:M 2 1 2 0 0 2 0 0 35 0 0:=Q rfl
lemma Fr:M 2 1 2 0 0 2 0 0 35 1 0:=Q rfl
lemma Fs:M 2 2 1 0 0 0 2 0 37 0 0:=R rfl
lemma Ft:M 2 2 1 0 0 0 2 0 37 0 1:=R rfl
lemma Fu:M 2 1 2 0 0 2 0 0 39 0 0:=Q rfl
lemma Fv:M 2 1 2 0 0 2 0 0 39 1 0:=Q rfl
lemma Fw:M 2 1 2 0 0 2 0 0 41 0 0:=Q rfl
lemma Fx:M 2 1 2 0 0 2 0 0 41 1 0:=Q rfl
lemma Fy:M 2 2 1 0 0 0 2 0 43 0 0:=R rfl
lemma Fz:M 2 2 1 0 0 0 2 0 43 0 1:=R rfl
lemma FA:M 2 1 2 0 0 2 0 0 45 0 0:=Q rfl
lemma FB:M 2 1 2 0 0 2 0 0 45 1 0:=Q rfl
abbrev oF:=my 2 23 8
abbrev oG:=c oF oF
abbrev oH:=my 2 12 3
abbrev bP:=a bG aV
abbrev hC:=a b7 b7
abbrev oI:=a (a bP d0) hC
abbrev cB:=s d5 aV
abbrev oJ:=a cB bM
abbrev oK:=d oJ oJ
abbrev a3:=Z 2 0 0 (U (V (U a8))) a7
abbrev a4:=v a3 a3
abbrev hD:=b (my 4 6 6) (mz 4 6 4)
abbrev oL:=g oK (a (a (f eL a4) hD) c5)
abbrev oM:=my 2 47 41
abbrev oN:=mz 3 23 1
abbrev hE:=a a3 a3
abbrev hF:=a hE hE
abbrev oO:=a (a d5 aV) hF
abbrev oP:=c aP aC
abbrev oQ:=g oO (a (a eG aV) hF)
abbrev eM:=e aW aZ
abbrev oR:=d eM eM
abbrev c9:=d aZ (e aW oR)
abbrev hG:=mz 9 12 3
abbrev hH:=my 9 12 4
abbrev oS:=my 5 12 3
abbrev oT:=b oS oS
abbrev oU:=d (a b6 b6) oT
abbrev oV:=my 6 7 0
abbrev oW:=my 6 12 3
abbrev oX:=b oW oW
abbrev aX:=a gW aL
abbrev aJ:=e aK aX
abbrev oY:=d aJ aJ
abbrev oZ:=d aX oY
abbrev bQ:=f aJ oZ
abbrev cC:=e aK aJ
abbrev o0:=e aK cC
abbrev eN:=e aK oY
abbrev o1:=d (d (b (mr 3 23) (my 3 23 8)) (a (m c4 (b oV oV)) oX)) (a bQ (f o0 eN))
abbrev o2:=a b2 b2
abbrev hI:=c aH aH
abbrev o3:=v g5 g5
abbrev hJ:=v hI o3
abbrev hK:=a (b o2 o2) (a mK hJ)
abbrev eO:=my 3 4 2
abbrev o4:=f c1 (b eO eO)
abbrev eP:=mz 6 6 3
abbrev o5:=mz 6 12 3
abbrev cD:=c a1 bK
abbrev o6:=w a1 cD
abbrev o7:=f gN o6
abbrev o8:=l (B 1 o1 o1) (j (c hK hK) (t hK (b (a (a (j b5 o4) (b eP eP)) (b o5 o5)) (a o7 o7))))
abbrev o9:=my 11 17 6
abbrev pA:=my 2 11 2
abbrev pB:=a (c pA pA) eA
abbrev pC:=c pB pB
abbrev hL:=Z 1 0 1 aY (U mX)
abbrev hM:=X 6 0 0 (V bN) bN
abbrev hN:=b (mz 3 12 1) (my 3 12 4)
abbrev pD:=a (a hM (a a4 a4)) hN
abbrev dA:=mz 4 4 3
abbrev eQ:=Z 2 0 0 a7 (U a7)
abbrev eR:=d eQ eQ
abbrev pE:=b dA eR
abbrev hO:=v pE pE
abbrev hP:=c gP bH
abbrev pF:=d hP aV
abbrev hQ:=c (my 2 6 5) hE
abbrev pG:=my 3 17 9
abbrev dB:=k aC aO
abbrev pH:=c pG (a dB b3)
abbrev pI:=e pG pH
abbrev pJ:=d (g (v hO hO) (L 1 hO (c pF (c hQ hQ)))) (c pI pI)
abbrev pK:=my 2 17 5
abbrev pL:=my 2 9 3
abbrev pM:=c pL pL
abbrev pN:=a aX pM
abbrev bR:=a (c pK pK) pN
abbrev pO:=c g3 c6
abbrev dC:=mz 3 9 1
abbrev eS:=my 3 9 3
abbrev hR:=b dC eS
abbrev bS:=a aJ aJ
abbrev pP:=a (a (c (my 2 8 6) pO) hR) bS
abbrev eT:=s aI aY
abbrev pQ:=Z 2 0 0 eK (U eT)
abbrev pR:=s gK bF
abbrev dD:=Z 1 0 1 aI (U pR)
abbrev pS:=Z 1 0 1 eK (U dD)
abbrev dE:=s dD aU
abbrev pT:=l (p pQ (r pS pS)) (p dE (r dE dE))
abbrev pU:=my 11 35 10
abbrev hS:=my 2 35 25
abbrev dF:=Z 2 0 0 aI (U aI)
abbrev hT:=a dF (a eQ aY)
abbrev aD:=Z 2 0 0 aI (U bG)
abbrev aN:=s aD aD
abbrev dG:=a hT aN
abbrev pV:=d dG dG
abbrev eU:=k aP aB
abbrev pW:=a (a eU b8) aF
abbrev hU:=a aD aU
abbrev eV:=G 1 a8 gL
abbrev hV:=a eV aY
abbrev pX:=j hU (g (r hV hV) (a (e aT b8) gH))
abbrev pY:=my 6 35 15
abbrev pZ:=b pY pY
abbrev p0:=my 12 35 15
abbrev p1:=my 2 17 3
abbrev p2:=my 2 6 0
abbrev p3:=c p2 p2
abbrev cE:=a aA p3
abbrev cF:=a pM cE
abbrev p4:=e (a (c p1 p1) cF) (c dG dG)
abbrev p5:=d p4 p4
abbrev p6:=mz 4 11 1
abbrev cG:=my 2 4 3
abbrev p7:=c cG b9
abbrev p8:=f p7 p7
abbrev hW:=u cG eV
abbrev cH:=mz 4 6 1
abbrev eW:=b cH cH
abbrev p9:=mz 4 12 1
abbrev qA:=b p9 p9
abbrev hX:=b (mz 5 7 5) (my 5 7 7)
abbrev eX:=a aR aR
abbrev qB:=d (g (a (b p6 p6) (a p8 p8)) (a (a (f hW aH) eW) qA)) (a (a (m c3 hX) eX) (a eX eX))
abbrev qC:=r qB qB
abbrev qD:=my 5 9 3
abbrev qE:=b qD qD
abbrev eY:=e bH aV
abbrev qF:=k aC bB
abbrev qG:=d qF qF
abbrev qH:=f qE (m eY qG)
abbrev hY:=e cG eQ
abbrev qI:=f hY hY
abbrev hZ:=a gL bF
abbrev h0:=s hZ aV
abbrev qJ:=mz 3 12 2
abbrev qK:=r (a qI qI) (d h0 (b (my 3 12 8) qJ))
abbrev qL:=my 9 23 7
abbrev qM:=f qK (b hH hH)
abbrev qN:=o (d (g qH qK) (b qL qL)) (F 1 qM qM)
abbrev qO:=a dF aD
abbrev bT:=mr 2 5
abbrev qP:=c bT aG
abbrev eZ:=Z 1 0 1 aI (U qP)
abbrev dH:=a eZ aD
abbrev qQ:=g qO dH
abbrev cI:=a pQ aN
abbrev e0:=a qQ cI
abbrev h1:=E 2 e0 (u e0 e0)
abbrev h2:=my 6 70 49
abbrev qR:=m aA a2
abbrev qS:=b (mz 3 19 3) (my 3 19 19)
abbrev qT:=a (a qR aF) qS
abbrev qU:=c b8 b8
abbrev h3:=a aB a2
abbrev h4:=b (mz 3 10 3) (my 3 10 10)
abbrev h5:=a h3 h4
abbrev qV:=my 3 71 32
abbrev qW:=b qV qV
abbrev qX:=l (b h1 (b h2 h2)) (c (l (c qT qT) (a (a (l qU (L 3 aO mO)) mP) (c h5 h5))) (c qW qW))
abbrev qY:=a aS (a aO a2)
abbrev e1:=a eU bB
abbrev a5:=a aB aB
abbrev qZ:=k aC a5
abbrev bC:=m aA qZ
abbrev e2:=a e1 bC
abbrev h6:=m aA a5
abbrev cJ:=a bC bC
abbrev q0:=l h1 (d (o (g qY e2) (g e2 e2)) (a (a (a h6 aF) cJ) (a cJ cJ)))
abbrev e3:=Z 2 0 0 (U (V (U a8))) (V (U a8))
abbrev h7:=Z 1 0 0 (U (V e3)) b9
abbrev h8:=my 3 18 6
abbrev q1:=b (mz 3 18 1) h8
abbrev h9:=a (a (c (my 2 6 4) h7) eM) q1
abbrev q2:=Z 0 0 1 pO (U (s bA a1))
abbrev iA:=mz 2 18 1
abbrev cK:=my 2 18 9
abbrev e4:=c iA cK
abbrev iB:=g (a h9 h9) (g h9 (u (my 2 36 25) (a q2 e4)))
abbrev q3:=u iB iB
abbrev cL:=E 2 iB q3
abbrev q4:=E 15 qX (D 9 q0 (q q0 cL))
abbrev q5:=q cL cL
abbrev iC:=D 6 q5 q5
abbrev iD:=C 24 (C 12 q4 iC) (C 12 iC iC)
abbrev FU:=K 57 (J 20 (J 9 (J 5 (J 3 (J 2 (n (i (h (h (h (h (n ES ET) (i EU EV)) (h (i EW EX) (h (n EY EZ) (i E0 E1)))) (h (h (i E2 E3) (h (n E4 E5) (i E6 E7))) (h (i E8 E9) (h (n Fa Fb) (i Fc Fd))))) (h (h (h (i Fe Ff) (h (n Fg Fh) (i Fi Fj))) (h (i Fk Fl) (h (n Fm Fn) (i Fo Fp)))) (h (h (i Fq Fr) (h (n Fs Ft) (i Fu Fv))) (h (i Fw Fx) (h (n Fy Fz) (i FA FB)))))) (N (U (V (a oG (a eA (c oH oH))))))) (N (U (V (U (c oI oI)))))) (N (U (V (B 1 oL oL))))) (N (U (V (U (b (p (E 1 oM (g (b oN oN) (u gO (a a0 bM)))) (E 2 oM (u oQ oQ))) (a (a c9 (b hG hH)) (a oU oU)))))))) (N (U (V (U o8))))) (N (U (V (U (C 5 (o (B 2 (f (b o9 o9) (f (d c5 c5) (d c5 oT))) (p (d pC pC) (p oK (d (g hL a0) pD)))) (F 1 pJ pJ)) o8)))))) (N (V (U (F 10 (F 5 (b (C 5 (e bR (e bR (e bR (e bR pP)))) (d pT (e bR (c bR bR)))) (d (b pU pU) (d (e hS (e hS dG)) (d pV pV)))) (b (d (d (l (r pW pW) pX) pZ) (b p0 p0)) (d p5 p5))) (B 6 (p qC qC) (j qN qN))))))) (N (V (U iD)))
abbrev q6:=mz 4 17 1
abbrev e5:=b c7 c7
abbrev q7:=mz 4 9 1
abbrev e6:=b q7 q7
abbrev dI:=v aB aB
abbrev iE:=my 4 12 3
abbrev q8:=my 2 4 1
abbrev q9:=b (my 4 10 3) (a (v b9 (c q8 q8)) eW)
abbrev rA:=my 2 17 1
abbrev rB:=my 2 9 0
abbrev rC:=Z 2 0 0 (U (V (U a8))) bF
abbrev rD:=a (a rC rC) aU
abbrev e7:=a rD hU
abbrev rE:=mz 4 10 1
abbrev rF:=mz 4 19 1
abbrev rG:=g (a (B 1 (my 4 35 11) (g (b q6 q6) (a (g e5 (e bT aQ)) e6))) (a (k dI (b iE qA)) (a q9 q9))) (B 1 (my 4 71 21) (g (c (a (c rA rA) (a cE (c rB rB))) e7) (a (a (k eV cY) (b rE rE)) (b rF rF))))
abbrev rH:=D 2 rG rG
abbrev rI:=a aH aH
abbrev rJ:=a rI aF
abbrev iF:=mz 3 5 1
abbrev rK:=b iF iF
abbrev rL:=a (Z 3 0 0 (V (U aB)) (U (V (U aB)))) (c iF rK)
abbrev rM:=a (b (my 3 17 15) rJ) (a rL rL)
abbrev rN:=b (mz 3 17 3) (my 3 17 17)
abbrev rO:=a e1 aF
abbrev rP:=g rO rO
abbrev e8:=l (a rM rM) (q (my 3 71 61) (o (g rN e2) rP))
abbrev rQ:=g dF (g aI (s gK a3))
abbrev dJ:=a dD aD
abbrev rR:=g rQ dJ
abbrev rS:=b dA dA
abbrev rT:=c rS rS
abbrev rU:=Z 12 0 0 (U (V (U c7))) rT
abbrev rV:=a nX nY
abbrev dK:=X 12 0 0 (V c7) e5
abbrev cM:=v dK dK
abbrev rW:=k dK cM
abbrev rX:=g rQ dH
abbrev e9:=my 3 4 3
abbrev rY:=b e9 e9
abbrev rZ:=v rY rY
abbrev r0:=k rZ cM
abbrev r1:=e (p rX rX) (a rV (a r0 r0))
abbrev r2:=my 4 6 2
abbrev iG:=k b9 e5
abbrev r3:=c iG iG
abbrev r4:=f (c (mr 4 6) (b r2 iG)) (e r2 r3)
abbrev r5:=g r4 r4
abbrev r6:=D 16 (j e8 e8) (A 8 (A 4 (e (p rR rR) (a rV (a rW rW))) r1) (A 4 r1 (o r5 r5)))
abbrev fA:=mz 3 5 2
abbrev r7:=b fA fA
abbrev r8:=a (a c8 c8) (s c8 (c fA r7))
abbrev r9:=c bK bK
abbrev cN:=b cH r9
abbrev iH:=my 3 9 8
abbrev sA:=b bO bO
abbrev sB:=Z 0 0 0 (U (V (U bO))) (v sA sA)
abbrev iI:=my 2 12 9
abbrev sC:=e iI bM
abbrev iJ:=a h7 h7
abbrev fB:=my 9 12 5
abbrev iK:=l (d (c r8 r8) (a (f cN cN) (e iH (k (b (my 3 5 4) bB) (v sB sB))))) (f (j (c sC sC) (t (e (my 2 12 7) iJ) (D 3 (my 3 12 7) g9))) (b fB (b fB fB)))
abbrev cO:=s dD aD
abbrev sD:=c (mr 2 36) (my 2 36 18)
abbrev sE:=p (a cO aN) (u sD sD)
abbrev sF:=A 9 (l iK iK) (A 6 iK (B 6 (mz 12 36 7) (j sE sE)))
abbrev sG:=B 15 sF sF
abbrev sH:=D 3 e8 e8
abbrev sI:=C 6 sH sH
abbrev sJ:=C 12 sI sI
abbrev sK:=B 24 sJ sJ
abbrev sL:=my 23 70 32
abbrev iL:=my 11 35 13
abbrev sM:=b iL (b iL iL)
abbrev iM:=my 6 35 13
abbrev sN:=b iM (b iM iM)
abbrev iN:=my 11 71 28
abbrev sO:=b iN iN
abbrev sP:=a dF eT
abbrev sQ:=a sP aN
abbrev sR:=my 6 17 4
abbrev sS:=e cF (c cF cF)
abbrev iO:=my 4 18 9
abbrev sT:=mz 4 18 2
abbrev iP:=b iO sT
abbrev sU:=c e4 cF
abbrev iQ:=e e4 sU
abbrev sV:=d (e cO iP) iQ
abbrev iR:=my 12 71 35
abbrev sW:=my 6 17 6
abbrev fC:=a (b sW sW) sS
abbrev sX:=c fC (b fC fC)
abbrev iS:=my 6 35 11
abbrev sY:=b iS (b iS iS)
abbrev dL:=c eS (b eS eS)
abbrev sZ:=c dL dL
abbrev iT:=mz 3 6 3
abbrev s0:=b iT iT
abbrev s1:=c s0 s0
abbrev iU:=c aR (b aR aR)
abbrev iV:=my 3 18 5
abbrev s2:=b iV iV
abbrev s3:=c iV s2
abbrev s4:=c s3 s3
abbrev s5:=a (a sX sX) (a (c sY sY) (a (a (c sZ sZ) (v (c s1 s1) iU)) (c s4 s4)))
abbrev iW:=a (g qO cO) cI
abbrev iX:=my 6 35 16
abbrev s6:=b iX (b iX iX)
abbrev iY:=my 12 35 16
abbrev s7:=b iY (b iY iY)
abbrev iZ:=my 2 35 21
abbrev i0:=mz 2 10 1
abbrev bU:=a aD aD
abbrev fD:=a (a (a a3 aI) (c i0 i0)) bU
abbrev i1:=e iZ (e iZ (e iZ fD))
abbrev s8:=b (my 5 35 21) i1
abbrev i2:=e (my 2 4 4) aO
abbrev s9:=m (Z 1 0 0 (U (V e3)) (V e3)) i2
abbrev tA:=f s9 s9
abbrev fE:=my 2 10 5
abbrev i3:=a aX (c fE fE)
abbrev tB:=d s8 (b (my 7 35 18) (a (e (my 2 16 10) (a tA tA)) (e (mz 2 19 1) (d i3 (d i3 i3)))))
abbrev tC:=mz 4 6 3
abbrev i4:=d b5 b5
abbrev tD:=b tC i4
abbrev cP:=s cA cA
abbrev i5:=f tD (e eY cP)
abbrev i6:=my 3 9 4
abbrev fF:=c i6 (b i6 i6)
abbrev tE:=f i5 (d fF fF)
abbrev tF:=b hB aR
abbrev bD:=f tD tF
abbrev fG:=c fF fF
abbrev tG:=f bD fG
abbrev tH:=f tG tG
abbrev tI:=my 6 70 21
abbrev tJ:=my 6 36 11
abbrev i7:=a aS aF
abbrev bV:=w aP aA
abbrev fH:=a bV a5
abbrev tK:=a fH aF
abbrev tL:=g i7 tK
abbrev tM:=a (a qR h4) cJ
abbrev tN:=k aP aS
abbrev i8:=a tN aF
abbrev tO:=o (a tL tM) (g tL (a i8 (a bC aF)))
abbrev tP:=C 6 (a (b tI tI) (a fC (b tJ tJ))) (j tO tO)
abbrev tQ:=C 6 tP tP
abbrev tR:=B 12 tQ tQ
abbrev tS:=my 2 70 21
abbrev tT:=my 2 17 6
abbrev i9:=a (c tT tT) cF
abbrev tU:=my 2 36 11
abbrev tV:=E 2 (a (c tS tS) (a i9 (c tU tU))) (g e0 (g cI (a dE aN)))
abbrev tW:=my 4 35 16
abbrev tX:=b tW tW
abbrev tY:=a (f dK dK) (e dC dL)
abbrev fI:=d aX aX
abbrev a6:=d aX fI
abbrev jA:=my 2 9 6
abbrev jB:=my 3 9 6
abbrev tZ:=mz 3 9 2
abbrev t0:=b jB tZ
abbrev jC:=e jA t0
abbrev t1:=e jA jC
abbrev jD:=e jA t1
abbrev t2:=b a6 jD
abbrev t3:=E 1 cG eU
abbrev t4:=L 1 cG t3
abbrev t5:=H 1 eR t4
abbrev t6:=my 4 71 32
abbrev t7:=b t6 t6
abbrev t8:=g (a (c (Y 20 1 0 qQ (U i9)) (c tX tX)) (a (c tY tY) (a t2 t2))) (c (g (e i9 cI) (a (a t5 jC) iP)) (c t7 t7))
abbrev t9:=mz 2 35 1
abbrev dM:=a (c c6 c6) aX
abbrev uA:=c cK cK
abbrev fJ:=a dM uA
abbrev uB:=d fJ fJ
abbrev jE:=b iT (my 3 6 6)
abbrev jF:=e gP jE
abbrev uC:=a (a c1 a2) aF
abbrev uD:=b (mz 3 18 3) (my 3 18 18)
abbrev dN:=e t9 fJ
abbrev fK:=my 2 35 20
abbrev fL:=e fK e7
abbrev fM:=mz 2 17 1
abbrev fN:=e fM dM
abbrev uE:=e fM fN
abbrev uF:=b (mz 6 10 3) (my 6 10 5)
abbrev uG:=a (f i4 i4) uF
abbrev jG:=b (d (C 5 (e t9 uB) (l (a (F 1 jF jF) (b (my 6 9 9) (mz 6 9 6))) (d uC uD))) (d uB (d fJ (d dN dN)))) (d (d (e fK fL) (e fK (d fL fL))) (a (d (e fM uE) (e fM (d fN fN))) (d uG uG)))
abbrev jH:=my 6 18 9
abbrev jI:=b jH jH
abbrev uH:=my 12 18 9
abbrev uI:=f c9 c9
abbrev uJ:=e cE (c aD aD)
abbrev uK:=my 2 18 15
abbrev uL:=d (c uK bU) q1
abbrev dO:=e aK fI
abbrev jJ:=a dO dO
abbrev jK:=s qP aY
abbrev cQ:=c i0 fE
abbrev uM:=c bS bS
abbrev fO:=a bV g8
abbrev uN:=d bS bS
abbrev uO:=d (a (f fO eE) g2) uN
abbrev uP:=m aB (b (mz 3 6 1) (my 3 6 2))
abbrev jL:=c d8 aB
abbrev uQ:=Z 0 0 1 (V (U jL)) (U (B 1 (my 3 5 3) (e bT aL)))
abbrev jM:=c (my 3 9 5) (a hM a9)
abbrev uR:=a jM jM
abbrev uS:=a (b (my 6 8 5) (f b6 b6)) bD
abbrev uT:=a bD bD
abbrev uU:=a uS uT
abbrev uV:=d (E 1 (a fN (a uP uP)) (a (a uQ jM) uR)) uU
abbrev uW:=my 5 9 9
abbrev uX:=b (mz 5 9 5) uW
abbrev jN:=E 1 (my 2 5 3) pR
abbrev uY:=X 10 0 0 (V (mz 5 5 3)) (w aG eH)
abbrev uZ:=mz 3 6 2
abbrev u0:=c (my 3 6 4) (b uZ uZ)
abbrev fP:=b jB t0
abbrev u1:=a fP fP
abbrev u2:=a (a (L 1 u0 (c fO u0)) (d fP fP)) (d u1 u1)
abbrev u3:=F 3 (r uV uV) (p (d (g (b (my 5 17 13) (a eJ uX)) (a (m (c jN aQ) uY) (b uW uX))) uU) (r u2 u2))
abbrev fQ:=a bP bP
abbrev fR:=a aY b5
abbrev dP:=g fR h0
abbrev u4:=g fQ dP
abbrev u5:=mz 6 11 3
abbrev jO:=e u4 (a (a gS (b u5 u5)) gZ)
abbrev bW:=a bG b5
abbrev bX:=s bW bW
abbrev u6:=mz 2 22 1
abbrev jP:=my 2 22 11
abbrev u7:=e (mz 2 22 2) g7
abbrev u8:=f (e aT gW) a4
abbrev u9:=g (d bP bP) (a u8 hD)
abbrev vA:=my 4 45 39
abbrev vB:=Z 12 0 0 rU (U cM)
abbrev vC:=a aQ aQ
abbrev vD:=f (e fE vC) (f eI eI)
abbrev vE:=a bP bM
abbrev vF:=c vE vE
abbrev vG:=r jO (g (a vD vD) (e dP (d vF vF)))
abbrev vH:=B 2 vG vG
abbrev vI:=a fR fR
abbrev vJ:=a bP hF
abbrev vK:=a vI vJ
abbrev vL:=d vK vK
abbrev jQ:=b vL vL
abbrev jR:=a hL bW
abbrev dQ:=g bW a0
abbrev vM:=mz 4 45 3
abbrev cR:=m aA (a aS aS)
abbrev vN:=a qY cR
abbrev jS:=my 3 35 15
abbrev vO:=c jS (b jS jS)
abbrev vP:=d (e (my 3 35 20) (c vN vN)) (c vO vO)
abbrev vQ:=a (Z 4 0 0 (U (V (U dA))) (V rT)) r3
abbrev vR:=k aP aM
abbrev vS:=c cH cN
abbrev vT:=v cN cN
abbrev vU:=F 1 (c vQ vQ) (e (c vR (c (my 2 11 9) cB)) (m vS (k cH vT)))
abbrev vV:=my 2 18 12
abbrev jT:=s (Z 1 0 0 (U (V e3)) a1) cQ
abbrev jU:=e vV (c vV jT)
abbrev vW:=my 6 9 6
abbrev vX:=q d1 mJ
abbrev fS:=my 3 18 9
abbrev jV:=c fS cR
abbrev vY:=b fS fS
abbrev jW:=c fS vY
abbrev jX:=d jV jW
abbrev dR:=my 3 18 7
abbrev vZ:=c dR (b dR dR)
abbrev fT:=d vZ vZ
abbrev jY:=my 11 18 11
abbrev v0:=my 11 18 12
abbrev v1:=f bA b8
abbrev v2:=my 5 11 5
abbrev v3:=d (a v1 hD) (b v2 v2)
abbrev v4:=k aP aO
abbrev v5:=my 2 5 4
abbrev v6:=c v5 bG
abbrev jZ:=b iH gY
abbrev v7:=c iH jZ
abbrev v8:=c aJ dL
abbrev bE:=b (mz 6 9 3) a6
abbrev v9:=q (f (d (e dR (e dR (b (my 3 18 17) h5))) fT) (b jY (b jY jY))) (F 1 (B 2 (b v0 v0) (F 1 v3 v3)) (f (f (k (c v4 v6) (e cH vS)) (c v7 v7)) (b (my 9 11 5) (f v8 bE))))
abbrev j0:=my 5 71 35
abbrev wA:=b d8 d8
abbrev wB:=a (v wA wA) (c fA aQ)
abbrev wC:=a pH (a wB wB)
abbrev j1:=a dE bU
abbrev wD:=a hV aU
abbrev wE:=my 6 71 35
abbrev wF:=d (E 2 (my 2 71 36) (o (b (my 4 35 35) (mz 4 35 4)) (o (b (my 4 18 18) (mz 4 18 4)) (r wD wD)))) (b wE wE)
abbrev fU:=my 3 5 2
abbrev j2:=mz 5 5 4
abbrev wG:=f (c eY eY) (k fU (b j2 nL))
abbrev wH:=a uS (a wG wG)
abbrev wI:=a d7 a5
abbrev wJ:=D 3 qJ wI
abbrev wK:=d cP cP
abbrev wL:=c dN dN
abbrev wM:=c aJ aJ
abbrev wN:=g wL (a (a (m (L 1 eO (u eO hW)) (c aQ aQ)) wM) uM)
abbrev wO:=u wN wN
abbrev wP:=A 25 (B 15 (F 5 u3 u3) (F 7 (C 4 (p (B 1 jO jO) (e (o (c (Y 11 0 0 bX (U (c u6 jP))) u7) (B 1 u9 u9)) (e vA (a (a vB vB) (Z 12 0 0 (a rU cM) (U (a cM cM))))))) vH) (C 4 (j (c jQ jQ) (t jQ (D 3 vA (c (o (e jR bX) (r dQ dQ)) (b vM vM))))) vH))) (C 14 (A 6 (B 5 (d vP vP) (F 3 (F 1 vU vU) (F 3 (e jU (e jU (b (e cK jJ) (a (b vW vW) a6)))) (d (t jU (l (b (my 4 8 6) (f hI hI)) (G 3 (Y 4 0 0 (U (V dA)) (U o3)) (D 3 d1 vX)))) (b (my 6 18 12) jX))))) (F 3 v9 v9)) (C 7 (B 4 (j (b j0 (b j0 j0)) (l (d wC wC) (q (my 6 36 30) (p j1 (r j1 j1))))) (B 2 wF wF)) (B 4 (l (d wH wH) (a (f (e wJ (a wK wK)) (f bD bD)) (d jX jX))) (p wO wO))))
abbrev wQ:=mr 2 22
abbrev wR:=my 3 22 11
abbrev wS:=b wR wR
abbrev j3:=e aW eM
abbrev wT:=d (e wQ wS) (a j3 j3)
abbrev wU:=f (c aT cZ) a4
abbrev fV:=e bL c2
abbrev wV:=f (g eR wU) (f fV (e bL (e bL (e bL fV))))
abbrev wW:=d (e (mr 2 11) aZ) oR
abbrev wX:=f bA aI
abbrev wY:=a wX gH
abbrev wZ:=mz 4 9 2
abbrev j4:=m c2 (w bL (d fV fV))
abbrev w0:=c jP jP
abbrev w1:=e aW nI
abbrev j5:=d aN aN
abbrev w2:=mz 4 4 2
abbrev j6:=g (b w2 w2) v1
abbrev w3:=F 3 (r wT (d (d (c wQ u6) w0) (a w1 w1))) (F 3 (d aN (d j5 j5)) (d (j aN (g (r eZ eZ) j6)) (d aN j5)))
abbrev w4:=a eT aD
abbrev w5:=c w4 w4
abbrev w6:=F 1 mA (d hP jE)
abbrev w7:=a w6 (d bC bC)
abbrev w8:=F 2 (e dJ (d w5 w5)) (r w7 w7)
abbrev j7:=a eZ aU
abbrev w9:=g fH fH
abbrev xA:=a (k aP aE) (a dB dB)
abbrev xB:=a xA (a rI aM)
abbrev xC:=f aQ aQ
abbrev xD:=my 5 71 42
abbrev fW:=a dD aU
abbrev xE:=k aP aH
abbrev xF:=g aS (a xE dB)
abbrev xG:=g xF xF
abbrev fX:=k aG (e (my 2 10 10) (e (mz 2 10 2) aM))
abbrev xH:=k aG xC
abbrev xI:=m aL xH
abbrev j8:=a xI xI
abbrev xJ:=a (E 1 pP (a (a uQ (b jB aJ)) uR)) s8
abbrev xK:=B 1 xD (g i1 (a (d cO s2) (e cK (a cC cC))))
abbrev j9:=o (u xJ xJ) (u xK xK)
abbrev xL:=Z 6 0 0 (U (V (U bN))) c8
abbrev xM:=a xL cP
abbrev kA:=a cA cA
abbrev xN:=a xL kA
abbrev kB:=a (a xM xN) (a xN (a cP cP))
abbrev xO:=b (my 6 45 40) (d kB kB)
abbrev kC:=b (mz 3 8 3) (my 3 8 8)
abbrev xP:=b (my 4 8 7) (e c6 kC)
abbrev kD:=my 7 8 5
abbrev xQ:=e (my 3 11 10) (f xP (b kD (b kD kD)))
abbrev kE:=b xQ xQ
abbrev xR:=w aB cA
abbrev xS:=l (a kE kE) (l kE (f (c (f vX (v xR xR)) fG) (b i5 i5)))
abbrev xT:=j (c xO xO) xS
abbrev kF:=f cC eN
abbrev xU:=my 11 18 9
abbrev xV:=e v5 v6
abbrev xW:=Z 12 0 0 (U (V (U e5))) (V (U rZ))
abbrev xX:=e (mz 2 6 2) aE
abbrev kG:=b e9 aH
abbrev bY:=e nM c4
abbrev kH:=m c3 xH
abbrev xY:=mz 5 6 2
abbrev xZ:=a (X 5 0 0 j2 (V j2)) (b xY xY)
abbrev x0:=mz 10 22 6
abbrev x1:=B 2 (f (f kF kF) (b xU xU)) (r (a (e (c (a t3 c4) (a xV xV)) (a xW xW)) (c (c (c b7 b7) (a xX xX)) (a (v (c e9 kG) qU) (c gQ gQ)))) (b (a (d (m (w bT c3) bY) kH) (d xZ xZ)) (b x0 x0)))
abbrev x2:=b bQ (b bQ bQ)
abbrev x3:=m eR cY
abbrev dS:=mr 2 9
abbrev x4:=my 7 9 5
abbrev x5:=B 1 bQ (F 1 (c x3 x3) (b (e dS a6) (b x4 x4)))
abbrev x6:=b uT fT
abbrev x7:=my 3 45 40
abbrev x8:=a aB h6
abbrev cS:=a aH nG
abbrev kI:=a cS b3
abbrev x9:=d (c x7 kB) (c x7 (c (mz 3 45 2) (a (a x8 x8) kI)))
abbrev yA:=j (b x9 x9) xS
abbrev yB:=my 7 9 3
abbrev yC:=b yB yB
abbrev yD:=f t1 yC
abbrev yE:=b yD yD
abbrev yF:=b fB yE
abbrev kJ:=a (s bA b9) cQ
abbrev yG:=my 6 9 3
abbrev kK:=b yG yG
abbrev yH:=my 4 6 0
abbrev kL:=a a6 kK
abbrev yI:=d kL kL
abbrev yJ:=e dL v8
abbrev yK:=c yE (w (b eN eN) (b (mz 8 9 3) (b yJ yJ)))
abbrev yL:=my 5 12 9
abbrev yM:=b yL yL
abbrev fY:=w r9 (c eW eW)
abbrev yN:=a fY fY
abbrev yO:=a a5 a5
abbrev yP:=a bI yO
abbrev kM:=mz 5 5 5
abbrev yQ:=X 0 0 0 (V kM) kM
abbrev yR:=b (mz 5 5 2) (w (m (b dZ dZ) aA) (k a3 hM))
abbrev yS:=q (m (d (b yM yM) (f fY fY)) (d yN yN)) (d (q (my 6 23 19) (b (p dP (r dP dP)) (d yP yP))) (a (e (my 5 11 7) (a (b kM (b yQ yQ)) (v yR yR))) (a iU iU)))
abbrev yT:=k a1 o6
abbrev yU:=my 6 9 2
abbrev yV:=e cO sU
abbrev yW:=f cD cD
abbrev kN:=a bE bE
abbrev yX:=a (a (b (my 6 8 3) yW) bE) kN
abbrev kO:=my 3 17 8
abbrev yY:=c kO (b kO kO)
abbrev yZ:=c yY yY
abbrev y0:=c fG fG
abbrev y1:=a (c yZ yZ) (a (c a6 (b a6 a6)) y0)
abbrev kP:=b (b (o (F 1 (f yT yT) (f w6 (b yU yU))) (r yV yV)) (d yX yX)) (c y1 y1)
abbrev y2:=b (mz 6 17 3) (d dM (d dM dM))
abbrev y3:=c y2 y2
abbrev cT:=my 3 6 3
abbrev y4:=G 2 bV (O 1 bV bV)
abbrev y5:=f cN tF
abbrev y6:=c bE bE
abbrev y7:=l (d y3 y3) (f (f (O 3 vT (q qG (L 3 aE (t cT y4)))) (c y5 y5)) (f y6 y6))
abbrev y8:=c cT aE
abbrev y9:=f y8 y8
abbrev zA:=my 9 12 11
abbrev zB:=k aC aS
abbrev zC:=c aE aE
abbrev zD:=e aE zC
abbrev zE:=b (d (a (v t4 (c a2 a2)) (b hX hX)) (b (my 6 12 10) (a y9 y9))) (e (e iI (a cD cD)) (b zA (b zA (f (e (c (my 2 9 7) eT) (c zB zB)) (k aE (k cT zD))))))
abbrev fZ:=k (Z 6 0 0 (U (V (U bN))) (V (U (b bN bN)))) (Z 1 0 0 (V (U jL)) (U (V (U jL))))
abbrev zF:=c fZ fZ
abbrev zG:=f zF zF
abbrev zH:=d fZ fZ
abbrev zI:=f zH zH
abbrev zJ:=b zI zI
abbrev zK:=u (F 1 zE zE) (m (c (E 1 (a hJ hJ) (u (e c0 hA) (a (k hW (c aO aO)) (f dI dI)))) (b zG zG)) (c zJ zJ))
abbrev zL:=d aD qE
abbrev zM:=d (a (e cE hR) dO) (a zL zL)
abbrev zN:=a yW uF
abbrev zO:=mz 6 6 6
abbrev zP:=b zO zD
abbrev zQ:=c fU (b fU fU)
abbrev zR:=f zQ zQ
abbrev zS:=c (c kN (d jW jW)) (a y0 (v zP (c zR zR)))
abbrev zT:=a fH bC
abbrev zU:=my 3 36 8
abbrev zV:=my 2 18 6
abbrev zW:=a pN (c zV zV)
abbrev kQ:=e zW (Y 27 0 0 (s jT jT) (U zW))
abbrev zX:=d (D 3 (a jI kL) (b (d (g (g e1 e1) zT) (b zU zU)) (a (b (mz 6 18 3) jH) uL))) (c kQ (b kQ kQ))
abbrev zY:=A 30 (F 15 (C 9 (q xT xT) (A 5 (B 2 x1 x1) (L 3 (D 2 (f x2 x2) (F 1 x5 x5)) (b (b (q (my 12 18 11) (F 2 (f (f (c eG a1) cD) (f b2 b2)) (F 2 (e cQ (Y 5 0 0 (s aY aY) (U cQ))) (E 2 cQ (u jK jK))))) (d fT fT)) (d x6 x6))))) (C 9 (q yA yA) (A 6 (v (q (f yF yF) (b (d (E 2 kJ (u kJ kJ)) (a kK (f (b yH yH) aR))) (b yI yI))) (v yK yK)) (D 3 yS yS)))) (F 15 (F 9 (D 3 kP kP) (E 6 kP (q y7 y7))) (F 9 (F 3 zK zK) (E 6 (b (q (a zM zM) (a (f (q (mz 9 12 4) (j (b iE iE) (t iI (g (F 1 eL eL) u8)))) (f bE bE)) (b (my 12 18 8) (d zN zN)))) (a zS zS)) (q zX zX))))
abbrev He:=D 120 (B 105 (B 50 (C 21 (C 8 (p (D 2 tV tV) t8) (C 6 t8 qX)) (A 11 (A 5 jG jG) (A 6 jG (F 3 (b (f (d (j uA uC) jI) (b uH uH)) (f uI (d (a uJ uJ) uL))) (F 2 (r (b jJ jJ) (c (B 1 sT (g (a i2 i2) (c jK cQ))) uM)) (B 1 uO uO)))))) wP) (B 50 (C 22 (B 11 (A 11 (A 5 (F 3 (p wT (g wV wV)) (F 1 (F 1 wW wW) (d (a wY (b wZ wZ)) (a j4 j4)))) w3) (A 6 w3 (F 3 w8 w8))) (C 6 (j q3 cL) (j cL cL))) (C 8 (C 4 (A 5 (u (t (a (g (a dF aU) j7) fD) (g (o (a qZ aM) w9) xB)) (a (g (b (my 5 17 10) (a aR (m aQ (m aL xC)))) (a (m (c jN r7) uY) (b (my 5 9 5) (k aG eJ)))) (b (mz 5 35 3) i1))) (D 5 xD (b (t (g (g (a eK aD) fW) (a j7 hU)) (o xB xG)) (a (a (m aL fX) (e (my 2 22 22) u7)) (a j8 j8))))) j9) (C 4 j9 j9))) wP)) (B 60 zY zY)
lemma Ji:M 47 141 90 809 3150 0 2500 0 0 0 0:=K 310 (K 195 (K 208 FU (N (V (U (C 96 (D 60 (B 44 (C 4 rH rH) (D 22 r6 r6)) (D 30 sG sG)) (B 48 sK sK)))))) (N (V (U (B 114 (C 54 (B 21 (l (q (b sL sL) (j (a sM sM) (d (q h2 h1) (a sN sN)))) (j (b iN (b sO sO)) (b (o (d (e (g sP cO) (c sQ sQ)) (a (b sR sR) sS)) (g sV sV)) (b iR (b iR iR))))) (d q4 (c s5 s5))) (B 48 (l (d (d (q (my 6 70 55) (p iW (r iW iW))) (a s6 s6)) (a s7 s7)) (l (d tB tB) (f (d (q (mz 9 24 5) (j (a eF eF) (t hC (a g9 (a aH aS))))) (a tE tE)) (f tH tH)))) (B 24 tR tR))) (B 57 iD iD)))))) (N (V (U He)))
lemma Hf:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma Hg:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
lemma Hh:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma Hi:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma Hj:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma Hk:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
lemma Hl:M 3 2 1 0 0 0 3 1 10 0 0:=R rfl
lemma Hm:M 3 2 1 0 0 0 3 1 10 0 1:=R rfl
lemma Hn:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma Ho:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
lemma Hp:M 2 1 2 0 0 2 0 1 15 0 0:=Q rfl
lemma Hq:M 2 1 2 0 0 2 0 1 15 1 0:=Q rfl
lemma Hr:M 2 1 2 0 0 2 0 1 17 0 0:=Q rfl
lemma Hs:M 2 1 2 0 0 2 0 1 17 1 0:=Q rfl
lemma Ht:M 2 1 2 0 0 2 0 1 19 0 0:=Q rfl
lemma Hu:M 2 1 2 0 0 2 0 1 19 1 0:=Q rfl
lemma Hv:M 3 2 1 0 0 0 3 1 21 0 0:=R rfl
lemma Hw:M 3 2 1 0 0 0 3 1 21 0 1:=R rfl
lemma Hx:M 2 1 2 0 0 2 0 1 30 0 0:=Q rfl
lemma Hy:M 2 1 2 0 0 2 0 1 30 1 0:=Q rfl
lemma Hz:M 3 2 1 0 0 0 3 1 32 0 0:=R rfl
lemma HA:M 3 2 1 0 0 0 3 1 32 0 1:=R rfl
lemma HB:M 2 2 1 0 0 0 2 1 35 0 0:=R rfl
lemma HC:M 2 2 1 0 0 0 2 1 35 0 1:=R rfl
lemma HD:M 3 1 2 0 0 3 0 1 37 0 0:=Q rfl
lemma HF:M 3 1 2 0 0 3 0 1 37 1 0:=Q rfl
lemma HG:M 3 1 2 0 0 3 0 1 44 0 0:=Q rfl
lemma HH:M 3 1 2 0 0 3 0 1 44 1 0:=Q rfl
lemma HI:M 2 1 2 0 0 2 0 1 47 0 0:=Q rfl
lemma HJ:M 2 1 2 0 0 2 0 1 47 1 0:=Q rfl
lemma HK:M 2 1 2 0 0 2 0 1 53 0 0:=Q rfl
lemma HL:M 2 1 2 0 0 2 0 1 53 1 0:=Q rfl
lemma HN:M 3 2 1 0 0 0 3 1 55 0 0:=R rfl
lemma HO:M 3 2 1 0 0 0 3 1 55 0 1:=R rfl
lemma HQ:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma HR:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
lemma HS:M 2 1 2 0 0 2 0 1 60 0 0:=Q rfl
lemma HT:M 2 1 2 0 0 2 0 1 60 1 0:=Q rfl
lemma HU:M 2 1 2 0 0 2 0 1 64 0 0:=Q rfl
lemma HV:M 2 1 2 0 0 2 0 1 64 1 0:=Q rfl
lemma HW:M 3 2 1 0 0 0 3 1 66 0 0:=R rfl
lemma HX:M 3 2 1 0 0 0 3 1 66 0 1:=R rfl
lemma HY:M 2 1 2 0 0 2 0 1 69 0 0:=Q rfl
lemma HZ:M 2 1 2 0 0 2 0 1 69 1 0:=Q rfl
lemma H0:M 2 1 2 0 0 2 0 1 71 0 0:=Q rfl
lemma H1:M 2 1 2 0 0 2 0 1 71 1 0:=Q rfl
lemma H2:M 2 1 2 0 0 2 0 1 75 0 0:=Q rfl
lemma H3:M 2 1 2 0 0 2 0 1 75 1 0:=Q rfl
lemma H4:M 3 2 1 0 0 0 3 1 77 0 0:=R rfl
lemma H5:M 3 2 1 0 0 0 3 1 77 0 1:=R rfl
lemma H6:M 2 2 1 0 0 0 2 1 80 0 0:=R rfl
lemma H7:M 2 2 1 0 0 0 2 1 80 0 1:=R rfl
lemma H8:M 3 1 2 0 0 3 0 1 82 0 0:=Q rfl
lemma H9:M 3 1 2 0 0 3 0 1 82 1 0:=Q rfl
lemma Ia:M 2 1 2 0 0 2 0 1 85 0 0:=Q rfl
lemma Ib:M 2 1 2 0 0 2 0 1 85 1 0:=Q rfl
lemma Ic:M 2 2 1 0 0 0 2 1 87 0 0:=R rfl
lemma Ie:M 2 2 1 0 0 0 2 1 87 0 1:=R rfl
lemma If:M 3 1 2 0 0 3 0 1 89 0 0:=Q rfl
lemma Ig:M 3 1 2 0 0 3 0 1 89 1 0:=Q rfl
abbrev kR:=c aW aW
abbrev zZ:=a fR bM
abbrev z0:=a vI zZ
abbrev z1:=my 4 90 32
abbrev z2:=my 9 90 32
abbrev z3:=my 6 6 0
abbrev z4:=m aR (b z3 z3)
abbrev z5:=g (a c9 c9) (d (a (a v4 jE) yO) (a z4 oX))
abbrev z6:=f (c cE cE) j4
abbrev z7:=f z6 z6
abbrev z8:=my 9 12 3
abbrev z9:=my 17 45 16
abbrev Aa:=e aW (e aW j3)
abbrev Ab:=mz 9 11 2
abbrev Ac:=my 4 12 5
abbrev Ad:=g (d wS (a Aa Aa)) (g (b Ab Ab) (r (b Ac Ac) (d (s hP a1) (a aH kC))))
abbrev Ae:=p (b z9 z9) (r Ad Ad)
abbrev Af:=my 4 35 10
abbrev kS:=g kC tN
abbrev kT:=mz 5 9 1
abbrev Ag:=b kT (b kT kT)
abbrev Ah:=b tC (d bK bK)
abbrev Ai:=b (mz 6 9 5) (e aK o0)
abbrev Aj:=b cT cT
abbrev Ak:=A 4 (B 5 (mz 11 35 6) (C 5 (b Af Af) (E 5 hS (l (r kS kS) (p dH (r dH dH)))))) (j (g (a (e (my 3 8 3) xP) Ag) (a (B 1 (my 5 9 7) (e dS cC)) Ag)) (l (a (f Ah Ah) Ai) (a (F 3 (c Aj Aj) (t aE y4)) Ai)))
abbrev kU:=my 11 70 17
abbrev Al:=a (a i7 cJ) tM
abbrev kV:=my 6 70 17
abbrev Am:=j (C 9 Ak Ak) (j (b kU (b kU kU)) (d (t Al (c (g (g kS i8) (g i7 i8)) Al)) (b kV (b kV kV))))
abbrev dT:=my 2 45 35
abbrev kW:=a bX zZ
abbrev An:=c dT kW
abbrev Ao:=g bX (g cB h0)
abbrev Ap:=a xE a5
abbrev Aq:=f (d aD aD) yC
abbrev Ar:=f (f (d Ap z4) kF) (f Aq Aq)
abbrev As:=b (my 3 36 24) (mz 3 36 2)
abbrev kX:=a jD jD
abbrev At:=a kX kX
abbrev f0:=a w0 d2
abbrev kY:=e (mz 2 45 1) f0
abbrev kZ:=my 3 45 15
abbrev Au:=c kZ (b kZ kZ)
abbrev k0:=c kY Au
abbrev Av:=e kY k0
abbrev Aw:=e Au (b (mz 6 45 3) (d f0 (d f0 f0)))
abbrev k1:=u dS dS
abbrev Ax:=f (B 5 (my 5 9 8) (E 4 dS (p k1 k1))) (k a5 (d d9 d9))
abbrev Ay:=c d6 (b d6 d6)
abbrev Az:=C 15 Aw (A 5 (A 5 Ax Ax) (d (l (D 2 (mz 3 11 2) (o bB (g bV bV))) wJ) (d Ay Ay)))
abbrev AA:=my 3 45 30
abbrev AB:=b AA AA
abbrev AC:=B 30 (F 5 (j (d (p (e dT An) (u Ao Ao)) (e dT (e dT (e dT (a (d bX (d bX bX)) (d kI kI)))))) (d (j An (t kW (o (a (a (k aT (w b1 a4)) (f a4 a4)) (c bW bW)) (u dQ dQ)))) (b (my 9 45 20) (mz 9 45 4)))) (F 3 (F 1 Ar Ar) (p (d (e (s q2 e4) As) At) (p At (p As (E 2 (my 2 36 24) (g dJ dJ))))))) (F 15 (C 15 (d Av (d k0 k0)) Az) (d Az (d Aw (e AB Av))))
abbrev Iv:=J 80 (K 42 (J 4 (J 3 (i (i (J 1 (h (h (h (h (h (i Hf Hg) (i Hh Hi)) (h l3 (h (i Hj Hk) (n Hl Hm)))) (h (h (i Hn Ho) (i Hp Hq)) (h (i Hr Hs) (h (i Ht Hu) (n Hv Hw))))) (h (h (h mS mT) (h mU (h (i Hx Hy) (n Hz HA)))) (h (h (n HB HC) (i HD HF)) (h mV (h mW (i HG HH)))))) (h (h (h (h (i HI HJ) m7) (h m8 (h (i HK HL) (n HN HO)))) (h (h (i HQ HR) (i HS HT)) (h m9 (h (i HU HV) (n HW HX))))) (h (h (h (i HY HZ) (i H0 H1)) (h nA (h (i H2 H3) (n H4 H5)))) (h (h (n H6 H7) (i H8 H9)) (h (i Ia Ib) (h (n Ic Ie) (i If Ig))))))) (N (U (V (U (a u4 z0)))))) (N (U (V (U (b z1 z1)))))) (N (U (V (U (b z2 z2)))))) (N (U (V (U (g (r z5 z5) (g (f z7 z7) (F 1 uI (f (f (f pF oB) kK) (b z8 z8)))))))))) (N (U (V (U (o Ae Ae)))))) (N (U (V (U (F 21 Am Am)))))) (N (U (V (U (F 40 AC AC)))))
abbrev f1:=my 21 141 61
abbrev f2:=b f1 f1
abbrev AD:=c iA iA
abbrev f3:=a (a (a (s eV aI) aU) AD) fD
abbrev f4:=a eU a2
abbrev AE:=a aS gY
abbrev f5:=l (p f3 (r f3 f3)) (d (l (a (a h3 h3) qS) (g (g f4 f4) (a f4 aF))) (a (a AE uD) (b (mz 3 36 3) (my 3 36 36))))
abbrev dU:=o (a (a xA cR) (a AE cR)) (o (a (a bB aM) g6) xG)
abbrev AF:=E 6 dU (D 3 dU dU)
abbrev cU:=my 5 141 80
abbrev AG:=b cU (b cU cU)
abbrev k2:=c AG AG
abbrev k3:=my 2 45 40
abbrev dV:=a fQ vJ
abbrev AH:=c k3 dV
abbrev AI:=my 2 45 5
abbrev k4:=c dV dV
abbrev AJ:=mr 2 18
abbrev AK:=d (e AJ (b iO iO)) uN
abbrev AL:=d fI fI
abbrev AM:=k aK (f aX AL)
abbrev AN:=e aK a6
abbrev AO:=a AN AN
abbrev k5:=d (e cK bS) AO
abbrev AP:=e aT aI
abbrev AQ:=F 2 k5 (p jI (p bS (a (g AP AP) h4)))
abbrev AR:=my 8 35 15
abbrev AS:=d fL (b AR AR)
abbrev AT:=my 11 35 15
abbrev AU:=b AT AT
abbrev k6:=e k3 k4
abbrev k7:=f dO dO
abbrev AV:=m aX k7
abbrev AW:=my 11 18 6
abbrev AX:=a qH (b hG hG)
abbrev k8:=my 3 141 80
abbrev AY:=D 3 k8 dU
abbrev dW:=t k8 (t k8 AY)
abbrev k9:=my 6 141 61
abbrev AZ:=b k9 k9
abbrev A0:=d AF (b k9 AZ)
abbrev lA:=my 23 141 61
abbrev lB:=b lA lA
abbrev A1:=b lA lB
abbrev lC:=my 12 141 61
abbrev A2:=b lC lC
abbrev A3:=C 6 f2 (C 6 A2 (C 6 AZ f5))
abbrev A4:=f a3 a3
abbrev A5:=mz 4 5 2
abbrev A6:=b A5 A5
abbrev lD:=u (g (d hT hT) (a (a wX A6) m0)) (g (b (mz 4 17 3) uE) (g (k hY (c aE hQ)) (c (a jN rK) aM)))
abbrev A7:=a aN aN
abbrev A8:=A 5 (o lD lD) (l lD (b (t (a bU bU) (g w9 zT)) (e (my 2 36 27) (d A7 A7))))
abbrev A9:=a (a (a dI dI) (c dC (b dC dC))) (a jZ jZ)
abbrev cV:=l (a A9 A9) (q (my 3 71 63) (o (g rN tK) rP))
abbrev lE:=t (my 3 141 61) cV
abbrev lF:=D 3 lE lE
abbrev f6:=C 6 A8 lF
abbrev f7:=B 57 A3 (C 27 (C 15 f6 f6) (C 12 f6 (C 6 lF lF)))
abbrev Ba:=C 9 (b f1 f2) (d A0 (b lC A2))
abbrev Bb:=D 9 dW A8
abbrev Bc:=E 12 (D 5 cU (B 5 cU (B 5 cU (t (g f3 (g fD (a fW AD))) dU)))) Bb
abbrev Bd:=c (my 3 8 5) h6
abbrev Be:=c Bd Bd
abbrev Bf:=f Be Be
abbrev Bg:=f kG kG
abbrev Bh:=a Bg Bg
abbrev Bi:=g (r hZ hZ) gI
abbrev Bj:=F 3 (b Bf Bf) (D 3 (c Bh Bh) (q eD (q (mz 6 12 4) (t eA Bi))))
abbrev Bk:=e cT zC
abbrev f8:=c tZ aJ
abbrev Bl:=d f8 f8
abbrev Bm:=f Bl Bl
abbrev Bn:=f (Z 18 3 0 (V (v (q eP (X 15 0 3 eP (V (t bK o4)))) (c Bk Bk))) (V (U (b bD bD)))) (b Bm Bm)
abbrev Bo:=my 6 35 24
abbrev Bp:=mz 4 8 2
abbrev Bq:=a rJ cR
abbrev Br:=b (q Bo (t cI (o (g (b Bp Bp) wY) (g j6 j6)))) (b Bo (d Bq Bq))
abbrev Bs:=D 3 Br Br
abbrev Bt:=c (mz 3 35 2) dN
abbrev lG:=a j7 bU
abbrev Bu:=l (d Bt Bt) (q (my 6 36 23) (E 2 lG (u lG lG)))
abbrev Bv:=D 3 Bu Bu
abbrev Bw:=C 6 Bv Bv
abbrev cW:=my 9 141 61
abbrev lH:=my 6 141 80
abbrev f9:=my 4 141 61
abbrev Bx:=mz 4 8 1
abbrev By:=b Bx Bx
abbrev Bz:=g (a By jC) (a t5 e6)
abbrev BA:=my 2 35 28
abbrev BB:=g (e BA (c BA cI)) (a (a (m (w aT a4) cY) e6) iP)
abbrev BC:=B 4 (d cV (b lH (b lH lH))) (E 4 f9 (E 4 f9 (E 4 f9 (E 4 f9 (o (c (g Bz Bz) (a wL (a (a (b (my 4 8 2) By) wM) (b (my 4 18 6) (a (m (e cG aH) cY) e6))))) (E 2 (my 4 71 31) (u BB BB)))))))
abbrev BD:=E 14 (D 9 cW (B 9 cW (B 9 cW (B 9 cW (B 9 cW (B 9 cW (E 6 cV (D 3 cV cV)))))))) (D 7 BC BC)
abbrev BE:=C 23 (E 48 (B 17 Bc Bc) (A 24 (A 12 (A 6 (D 3 Bj Bj) (q Bn Bn)) (D 6 Bs Bs)) (B 12 Bw Bw))) (B 23 A1 BD)
abbrev lI:=my 8 141 61
abbrev BF:=d AY (b lI (b lI lI))
abbrev lJ:=B 6 f6 (q BF BF)
abbrev lK:=my 7 141 80
abbrev BG:=d cV (b lK (b lK lK))
abbrev BH:=q BG BG
abbrev BI:=C 33 (C 21 lJ lJ) (C 12 lJ (D 6 BH BH))
abbrev BJ:=my 2 6 1
abbrev BK:=my 2 11 0
abbrev BL:=c (c (a (a (a aL (c BJ BJ)) (c BK BK)) nC) z0) (c kY AB)
abbrev gA:=my 5 45 33
abbrev BM:=mz 3 21 1
abbrev lL:=my 3 45 18
abbrev BN:=b (mz 5 11 5) (my 5 11 11)
abbrev BO:=a (a kH kH) (a BN eX)
abbrev BP:=o bJ (g fO fO)
abbrev BQ:=my 2 11 3
abbrev BR:=c BQ BQ
abbrev BS:=a BR (a aL p3)
abbrev BT:=my 2 23 7
abbrev cX:=a BS (c BT BT)
abbrev BU:=k aC aM
abbrev BV:=a BU hA
abbrev BW:=u bT bT
abbrev BX:=E 4 bT (p BW BW)
abbrev BY:=D 5 BL (D 5 (e cX (a (a BU bI) BV)) (B 5 (my 5 45 26) (A 5 (a fX fX) (A 5 fX (a (G 5 aG BX) aR)))))
abbrev BZ:=a (a hR eC) (e (my 2 24 14) (a iJ iJ))
abbrev B0:=mz 11 14 3
abbrev B1:=my 14 23 9
abbrev B2:=my 2 23 9
abbrev bZ:=a (a aZ BR) (c B2 B2)
abbrev gB:=e bZ (e bZ (e bZ BZ))
abbrev B3:=a hL kR
abbrev lM:=g kR a0
abbrev lN:=g B3 lM
abbrev B4:=a cS cS
abbrev B5:=j lN (l B4 (l bI wI))
abbrev B6:=E 5 bZ (E 5 bZ B5)
abbrev B7:=my 2 23 16
abbrev lO:=g cB a0
abbrev lP:=g jR dQ
abbrev gC:=e cX (a (a aJ hN) (c gO (c (mz 2 24 1) (my 2 24 12))))
abbrev B8:=e cX (e cX gC)
abbrev B9:=o (a vR bI) BP
abbrev lQ:=C 5 (e cX kW) (j lP B9)
abbrev gD:=Z 1 0 1 kR (U a0)
abbrev Ca:=d (C 4 (Y 34 1 0 (g fQ gD) (U bZ)) (p lN lN)) gB
abbrev Cb:=d gB gB
abbrev Cc:=d Ca Cb
abbrev Cd:=g A6 jF
abbrev dX:=a BS oG
abbrev Ce:=e dX (a (a vC hN) pD)
abbrev Cf:=d (o (a Cd (d cB cB)) (r lO lO)) Ce
abbrev lR:=my 3 45 34
abbrev Cg:=b lR lR
abbrev lS:=j (c Cg Cg) (t lR (c B9 (a (a bJ bJ) BV)))
abbrev Ch:=mz 6 22 3
abbrev Ci:=B 129 BI (B 66 f7 (B 60 A3 (A 30 (F 15 (C 10 (C 5 (c BL (b gA (e (a (b BM BM) (c (my 2 24 21) hC)) (c lL (b lL lL))))) (D 5 (b gA (b gA BO)) (B 5 gA (b (t (g jR (Z 1 0 1 bW (U a0))) (o (a Ap bJ) BP)) BO)))) (C 5 BY BY)) (B 10 (C 5 (d BZ (a (f (m aZ g1) (b B0 B0)) (b B1 B1))) (C 5 gB B6)) (B 10 (mz 35 45 17) (C 5 (d (C 4 (g (b (my 4 22 11) (mz 4 22 2)) (E 1 B7 (E 1 B7 lO))) (p lP lP)) B8) (d lQ B8))))) (F 15 (B 10 Cc (B 10 (mz 35 45 18) (C 10 (d gC (e cX (d gC gC))) (C 5 lQ lQ)))) (B 9 (j (d Cf (e dX (e dX Ce))) (d Cf (e dX (e dX (b (mz 5 45 3) (my 5 45 27)))))) (j (j lS lS) (d lS (b (my 9 45 26) (a (d g7 (b Ch Ch)) (a k7 (m cC (w aK oZ))))))))))))
abbrev b0:=my 2 45 27
abbrev Cj:=b (my 4 11 11) (mz 4 11 4)
abbrev Ck:=my 5 45 18
abbrev lT:=d (o (a (a wU (f A4 A4)) Cj) (r lM lM)) (b Ck Ck)
abbrev Cl:=my 11 45 18
abbrev Cm:=my 17 45 18
abbrev Cn:=my 2 45 28
abbrev Cp:=E 2 Cn (E 2 Cn (g B3 gD))
abbrev Cq:=my 9 45 17
abbrev Cr:=my 5 45 17
abbrev Cs:=d (o (a Cd Cj) (r gD gD)) (b Cr Cr)
abbrev Ct:=my 23 35 15
abbrev Cu:=my 3 23 17
abbrev Cv:=b Cu Cu
abbrev Cw:=l (b (my 9 22 13) (a (w aK AL) (m aJ k7))) (j (c Cv Cv) (e (l bJ (a d4 a5)) (a xM (a kA kA))))
abbrev Cx:=e (my 3 36 27) (b (my 4 36 18) (a (e uK cJ) (a c4 eF)))
abbrev Cy:=e (q (my 3 18 12) (a (l aB d7) bC)) (a f8 f8)
abbrev Cz:=a Cy (c jV jV)
abbrev CA:=m bB bY
abbrev CB:=a CA CA
abbrev CC:=A 35 (B 20 (F 6 (d (j (E 6 b0 (E 6 b0 (l (d (a (l a2 d7) cS) B4) (l (d cS cS) (j b7 Bi))))) lT) (d (e b0 (e b0 (e b0 (e b0 (e b0 (a fQ oO)))))) (b Cl Cl))) (C 6 (b Cm Cm) (j lT lT))) (F 10 (B 10 (mz 35 45 19) (C 6 (d (p Cp Cp) (b Cq Cq)) (j Cs Cs))) (B 10 (my 35 45 24) (f (C 10 AU (E 10 fK (A 5 (d (A 5 (b (mz 5 8 5) (my 5 8 8)) (H 5 c3 BX)) (a eE BN)) (j (r fW fW) pX)))) (b Ct Ct))))) (B 20 (F 10 Cc (C 10 Cb (C 5 B6 (C 5 (e bZ dV) B5)))) (F 9 (C 6 (B 5 (mz 17 45 10) Ca) (j Cw Cw)) (F 6 (d (j Cx Cz) (d Cx (b (my 6 36 15) (e (my 2 36 30) (a CB CB))))) (j (j (b (my 5 36 21) (a (e (my 2 18 18) (e (mz 2 18 2) cR)) j8)) Cz) (a (d Cy kN) (b (mz 12 18 5) (d iQ iQ)))))))
abbrev CD:=B 70 CC CC
abbrev CE:=C 12 (D 3 dW dW) Bb
abbrev lU:=my 3 6 5
abbrev CF:=mz 6 10 6
abbrev CG:=b (mr 5 6) bY
abbrev CH:=b zO zP
abbrev CI:=o (a (L 3 bY (D 3 bY (t lU (D 3 lU (q lU d4))))) (b CF (b CF (e aM (c aM aM))))) (a (O 1 CG CG) (a CH CH))
abbrev lV:=mz 6 35 5
abbrev lW:=b bY bY
abbrev lX:=my 3 5 0
abbrev CJ:=Z 0 0 0 (U (V (U bO))) (c lX (b lX lX))
abbrev CK:=mz 5 18 4
abbrev CL:=b CK CK
abbrev CM:=B 6 f5 f5
abbrev lY:=my 9 141 80
abbrev CN:=d lE (b lY (b lY lY))
abbrev CO:=B 110 CD (C 23 (D 51 (B 18 CE CE) (B 6 (E 24 (A 11 (A 5 CI CI) (A 6 (b pT (b lV (b lV lV))) (l (l (v lW lW) (G 3 lW (b nQ (f CJ CJ)))) (c (j bU (g (a (F 1 oP oP) dB) f4)) (b CL CL))))) (D 12 CM CM)) (q CN CN))) (B 23 (b lB lB) BD))
lemma Jj:M 90 141 90 1710 2249 0 4378 1 2 0 0:=K 900 (K 454 (K 186 (K 40 Iv (N (V (U (C 25 (C 15 (b f1 (b f2 f2)) (d (d (B 9 f5 AF) k2) (d k2 k2))) (B 15 (A 5 (F 2 (j (d (d AH AH) (e (c AI AI) (e k3 (d k4 k4)))) (o (f AK (f AM AM)) AQ)) (F 2 (d AS AS) (p AU (p pZ (d (o rD (o aD k1)) (d e7 e7)))))) (F 3 (p (d k6 (e dV (d k6 k6))) (g (f (d (e AJ vY) AO) (f bQ bQ)) (f AK (f AV AV)))) (F 2 (f (f (d (d dJ (b h8 h8)) kX) (b AW AW)) (f k5 k5)) (F 2 (d AX AX) AQ)))) (d (C 9 (j dW dW) A0) A1))))))) (N (V (U (C 105 (B 18 f7 (B 9 Ba Ba)) BE))))) (N (V (U (C 250 Ci CO))))) (N (V (U (D 495 (D 204 (B 126 BI (B 63 f7 f7)) Ci) (D 250 (B 105 CD BE) CO)))))


theorem first0 : Masked.Aug Masked.firstMask 93 93 4 105 27 0 2993 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Jh

theorem second1 : Masked.Aug Masked.secondMask 47 141 90 809 3150 0 2500 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Ji

theorem square2 : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 90 141 90 1710 2249 0 4378 := by
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Jj

end CriticalTensor.GapTransfers.SeedsUpper44X53

/- # Upper unit start at deficit 44 and shift 53 -/

namespace CriticalTensor.GapTransfers

theorem upper_44_53 : Spans 141 230 368 16193 := by
  refine upper_cyclic29 (d:=44) (x:=53) (y:=142)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper44X53.second1
  refine upper_square29 (N:=93) (D:=90) (A:=141) (r:=1438) (s:=1710)
    (a:=811) (g:=5356) (w:=4378) (by decide) ?_ SeedsUpper44X53.square2
  exact upper_head29 (N:=93) (B:=93) (h:=4) (R:=105) (g:=27)
    (t:=4) (r:=31) (G:=3098) (p:=16) (X:=90) 43 0 48
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper44X53.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper50X53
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
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@I 0
abbrev d:=@D 0
abbrev e:=@E 0
abbrev f:=@J 0
abbrev g:=@C 0
abbrev h:=@K 0
abbrev i:=@A 1
abbrev j:=@G 0
abbrev k:=@F 0
abbrev l:=@L 0
abbrev m:=@C 3
abbrev n:=@H 0

lemma nL:M 2 5 1 0 0 0 4 1 0 0 0:=R rfl
lemma nM:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma nN:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma nO:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
lemma nP:M 2 2 1 0 0 0 2 1 0 3 1:=R rfl
abbrev aQ:=mz 2 2 1
lemma nQ:M 1 2 2 0 0 0 0 1 0 5 0:=P rfl
abbrev aV:=mz 2 2 2
lemma nR:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma nS:M 1 6 3 0 6 0 0 1 0 9 0:=P rfl
lemma nU:M 1 15 3 0 10 0 11 1 2 0 0:=P rfl
lemma nV:M 1 15 3 0 10 0 11 1 3 0 0:=P rfl
lemma nW:M 1 15 3 0 10 0 11 1 4 0 0:=P rfl
lemma nX:M 1 15 3 0 10 0 11 1 5 0 0:=P rfl
lemma nY:M 1 15 3 0 10 0 11 1 6 0 0:=P rfl
lemma nZ:M 1 15 3 0 10 0 11 1 7 0 0:=P rfl
lemma n0:M 8 15 1 0 5 0 78 1 0 0 3:=R rfl
lemma n1:M 1 18 2 0 0 0 0 1 0 15 0:=P rfl
abbrev bA:=my 2 18 9
abbrev bT:=my 2 4 2
abbrev cS:=e bT bT
abbrev aW:=X 0 0 0 aV (V aV)
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aM:=n aW aA
abbrev aD:=a cS aM
abbrev fL:=my 2 9 0
abbrev fM:=e fL fL
abbrev cT:=a aD fM
abbrev fN:=d cT (e cT cT)
lemma n3:M 1 34 2 0 0 0 0 1 0 33 0:=P rfl
abbrev cU:=my 2 34 17
abbrev cV:=e cU cU
abbrev cW:=my 2 8 4
abbrev cX:=a (e cW cW) aD
abbrev fO:=my 2 17 0
abbrev fP:=e fO fO
abbrev aX:=a cX fP
abbrev fQ:=d aX (e aX aX)
abbrev n5:=f (f (h (c (c (c (c (c (c (f (h nL (f nM (f (c nN nO) (h nP (N (U (V (U aQ)))))))) (f (h (c nQ (N aV)) (N (U (V (U aQ))))) (f (h (c nR (N aV)) (N (U (V (U aQ))))) (c nS (N (V (my 3 6 4))))))) nU) nV) nW) nX) nY) nZ) n0) (c (h (c n1 (N (V (my 2 18 18)))) (N (V (e bA bA)))) (N (V (U (b fN fN)))))) (c (h (c n3 (N (V (my 2 34 34)))) (N (V cV))) (N (V (U (b fQ fQ)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma n6:M 1 68 2 0 0 0 0 1 0 67 0:=P rfl
abbrev cY:=my 2 68 34
abbrev fR:=e cY cY
abbrev fS:=my 6 68 17
abbrev fT:=b fS fS
lemma n8:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma n9:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev fU:=mr 2 135
lemma oA:M 2 2 1 0 0 0 2 1 10 0 0:=R rfl
lemma oB:M 2 2 1 0 0 0 2 1 10 0 1:=R rfl
lemma oC:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma oD:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
lemma oE:M 3 2 1 0 0 0 3 1 14 0 0:=R rfl
lemma oF:M 3 2 1 0 0 0 3 1 14 0 1:=R rfl
abbrev fV:=my 3 7 1
abbrev aY:=my 2 10 5
abbrev aF:=mz 2 5 1
abbrev cZ:=d aF aM
abbrev bU:=a cZ cZ
abbrev aB:=mz 2 9 1
abbrev aJ:=d aB aD
abbrev fW:=a aJ aJ
abbrev bB:=mr 2 4
abbrev bV:=mz 2 4 1
abbrev bC:=e bV bV
abbrev aG:=e aB aB
abbrev fX:=j (j (e bB bV) bC) aG
abbrev bD:=mz 2 17 1
abbrev aK:=e bD bD
abbrev fY:=my 5 34 15
abbrev c0:=mz 2 34 1
abbrev fZ:=e c0 c0
abbrev f0:=my 5 68 28
abbrev aZ:=k aA aA
abbrev bW:=b (mz 3 9 3) (my 3 9 9)
abbrev a0:=a aZ aZ
abbrev bX:=a a0 a0
abbrev bE:=l aA bX
abbrev aC:=mz 2 3 1
abbrev aL:=mr 2 3
abbrev f1:=E 1 aL aL
abbrev c1:=D 2 aL f1
abbrev c2:=H 3 aC (L 3 aA c1)
abbrev bY:=l aA aZ
abbrev bZ:=a bY bY
abbrev f2:=l aA (a bX bX)
abbrev f3:=mz 2 33 1
abbrev b0:=mr 2 8
abbrev b1:=mz 2 8 1
abbrev b2:=j (e b0 b1) aG
abbrev bF:=mr 2 2
abbrev b3:=e bF aQ
abbrev b4:=mz 2 6 1
abbrev bG:=e b4 b4
abbrev b5:=j (j b3 bG) aG
abbrev f4:=i (i (e f3 f3) (j b2 aK)) (a (j b5 aK) fZ)
lemma oK:M 1 4 2 0 2 0 2 1 17 0 0:=P rfl
lemma oL:M 2 1 2 0 0 2 0 1 18 0 0:=Q rfl
lemma oM:M 2 1 2 0 0 2 0 1 18 1 0:=Q rfl
lemma oN:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma oO:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
abbrev f5:=f oN oO
lemma oP:M 3 1 2 0 0 3 0 1 22 0 0:=Q rfl
lemma oQ:M 3 1 2 0 0 3 0 1 22 1 0:=Q rfl
lemma oR:M 2 1 2 0 0 2 0 1 25 0 0:=Q rfl
lemma oS:M 2 1 2 0 0 2 0 1 25 1 0:=Q rfl
lemma oT:M 2 1 2 0 0 2 0 1 27 0 0:=Q rfl
lemma oU:M 2 1 2 0 0 2 0 1 27 1 0:=Q rfl
lemma oV:M 3 2 1 0 0 0 3 1 29 0 0:=R rfl
lemma oW:M 3 2 1 0 0 0 3 1 29 0 1:=R rfl
abbrev a1:=e aC aC
abbrev f6:=mz 2 7 1
abbrev c3:=e f6 f6
abbrev c4:=e b1 b1
abbrev f7:=my 2 6 0
abbrev b6:=a aA (e f7 f7)
abbrev aR:=mz 2 11 1
abbrev aS:=my 2 6 3
abbrev b7:=a aM (e aS aS)
abbrev f8:=my 3 18 0
abbrev f9:=mz 9 18 4
abbrev aN:=Z 3 0 0 (V (U aC)) (V aA)
abbrev aH:=n aC aN
abbrev b8:=k aH aH
abbrev c5:=k b8 b8
abbrev gA:=a c5 c5
abbrev gB:=mr 2 6
abbrev b9:=k aN aN
abbrev gC:=my 9 33 10
abbrev gD:=e bV bT
abbrev c6:=Z 2 0 0 aW (U aW)
abbrev c7:=g c6 c6
abbrev a2:=my 2 4 3
abbrev gE:=d a2 aH
abbrev c8:=a gE gE
abbrev gF:=a (Z 5 1 0 (V (U (e (d bB gD) aH))) (U (X 4 0 0 c7 (V c7)))) (e c8 c8)
abbrev gG:=my 9 15 8
abbrev gH:=mz 6 14 3
abbrev gI:=k (E 1 gF gF) (b gG (b gG (n aB (g (l aA bZ) (b gH gH)))))
abbrev cA:=j a1 a1
abbrev c9:=mz 2 10 1
abbrev aI:=e c9 c9
abbrev gJ:=my 5 68 19
abbrev dA:=n aC aH
abbrev gK:=my 2 6 6
abbrev gL:=d b6 (l dA (d gK (d gK bY)))
abbrev gM:=a (d (my 2 16 12) (b (mz 6 16 3) (my 6 16 8))) (a gL gL)
abbrev dB:=mz 4 8 2
abbrev dC:=b dB dB
abbrev dD:=mr 2 9
abbrev dE:=i dC (d dD bW)
abbrev cB:=Z 2 0 0 (U (V (U aQ))) aW
abbrev gN:=n bF cB
abbrev gO:=Z 2 0 0 (U (V (U aQ))) bG
abbrev gP:=e gO gO
abbrev a3:=e aF aF
abbrev dF:=j a3 a3
abbrev bH:=e c9 aY
abbrev gQ:=Y 5 0 0 dF (U bH)
abbrev gR:=i (b dE (d bD (d bD cX))) (a (e (L 1 aH (D 1 a2 (E 1 a2 gN))) gP) (e gQ gQ))
abbrev gS:=E 2 gR gR
lemma o2:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma o3:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
lemma o4:M 2 2 1 0 0 0 2 1 34 0 0:=R rfl
lemma o5:M 2 2 1 0 0 0 2 1 34 0 1:=R rfl
lemma o6:M 3 1 2 0 0 3 0 1 36 0 0:=Q rfl
lemma o7:M 3 1 2 0 0 3 0 1 36 1 0:=Q rfl
lemma o8:M 2 2 1 0 0 0 2 1 39 0 0:=R rfl
lemma o9:M 2 2 1 0 0 0 2 1 39 0 1:=R rfl
abbrev gT:=h o8 o9
lemma pA:M 2 1 2 0 0 2 0 1 41 0 0:=Q rfl
lemma pB:M 2 1 2 0 0 2 0 1 41 1 0:=Q rfl
abbrev gU:=f pA pB
lemma pC:M 2 1 2 0 0 2 0 1 43 0 0:=Q rfl
lemma pD:M 2 1 2 0 0 2 0 1 43 1 0:=Q rfl
lemma pE:M 3 2 1 0 0 0 3 1 45 0 0:=R rfl
lemma pF:M 3 2 1 0 0 0 3 1 45 0 1:=R rfl
lemma pG:M 2 2 1 0 0 0 2 1 48 0 0:=R rfl
lemma pH:M 2 2 1 0 0 0 2 1 48 0 1:=R rfl
lemma pI:M 2 1 2 0 0 2 0 1 50 0 0:=Q rfl
lemma pJ:M 2 1 2 0 0 2 0 1 50 1 0:=Q rfl
lemma pK:M 2 2 1 0 0 0 2 1 52 0 0:=R rfl
lemma pL:M 2 2 1 0 0 0 2 1 52 0 1:=R rfl
lemma pM:M 2 1 2 0 0 2 0 1 54 0 0:=Q rfl
lemma pN:M 2 1 2 0 0 2 0 1 54 1 0:=Q rfl
abbrev gV:=my 2 8 2
lemma pO:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma pP:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma pQ:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma pR:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
abbrev gW:=my 2 4 1
lemma pS:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma pT:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma pU:M 2 2 1 0 0 0 2 1 62 0 0:=R rfl
lemma pV:M 2 2 1 0 0 0 2 1 62 0 1:=R rfl
abbrev gX:=h pU pV
lemma pW:M 3 1 2 0 0 3 0 1 64 0 0:=Q rfl
lemma pX:M 3 1 2 0 0 3 0 1 64 1 0:=Q rfl
abbrev gY:=my 2 4 0
abbrev gZ:=my 2 35 27
abbrev dG:=mz 10 17 5
abbrev g0:=b dG dG
abbrev g1:=d aY (b (my 8 10 10) (mz 8 10 8))
abbrev g2:=mz 7 17 3
abbrev g3:=mz 6 6 6
abbrev g4:=k (D 1 (my 2 7 4) (j b3 a3)) (n aS (X 0 0 0 g3 (V g3)))
abbrev g5:=my 10 35 8
abbrev g6:=mz 7 7 3
abbrev g7:=mr 2 10
abbrev dH:=b (mz 5 10 5) (my 5 10 10)
abbrev g8:=my 7 10 5
abbrev g9:=mz 10 10 10
abbrev hA:=mz 17 18 5
abbrev hB:=l (g (i (b g6 g6) (d g7 (d aY dH))) (l (b g8 g8) (X 0 0 0 g9 (V g9)))) (b hA hA)
abbrev hC:=my 2 9 3
abbrev aO:=Z 0 0 0 fP (U (a aD (e hC hC)))
abbrev cC:=my 3 9 3
abbrev dI:=b (mz 3 9 1) cC
abbrev cD:=mz 3 3 1
abbrev hD:=X 6 0 0 (V cD) cD
abbrev dJ:=n cB hD
abbrev hE:=a dJ dJ
abbrev hF:=e aR aR
abbrev dK:=mz 2 18 1
abbrev aT:=j a1 bG
abbrev hG:=a (Z 1 0 1 (V (U aQ)) (U b3)) cA
abbrev hH:=A 2 (Z 2 0 0 c4 (U aT)) (i hG hG)
abbrev hI:=my 8 34 8
abbrev dL:=b (mz 3 6 3) (my 3 6 6)
abbrev dM:=a c1 dL
abbrev dN:=d aB aJ
abbrev hJ:=d aB dN
abbrev bI:=g aD aD
abbrev dO:=g aD bI
abbrev dP:=d aB (d aB dO)
abbrev bJ:=Z 9 0 0 (V (U aB)) (V dP)
abbrev hK:=d aB (g aJ aJ)
abbrev dQ:=k cB cB
abbrev hL:=k dQ dQ
abbrev hM:=mz 9 9 3
abbrev hN:=b hM hM
abbrev hO:=l (k (d b0 (e b1 cW)) (k hL hL)) hN
abbrev hP:=F 1 hO hO
abbrev hQ:=d aF cZ
abbrev hR:=mz 4 18 1
abbrev hS:=a (a (n a2 hQ) (d aR (d aR b7))) (b hR hR)
abbrev hT:=mz 9 17 3
abbrev hU:=my 3 18 8
abbrev hV:=H 3 aC (H 3 aC c1)
abbrev hW:=D 3 b4 (H 3 aC hV)
abbrev hX:=b (my 6 9 9) (mz 6 9 6)
abbrev hY:=m (g hS hS) (A 3 (b hT hT) (m (b hU hU) (a (k hW (k dA dA)) hX)))
abbrev hZ:=m hY hY
abbrev h0:=mz 4 5 1
abbrev h1:=l aH (b h0 h0)
abbrev h2:=a (a h1 h1) (b (my 4 18 9) (mz 4 18 2))
abbrev dR:=g h2 h2
abbrev h3:=my 3 68 15
abbrev aE:=l aA a0
abbrev h4:=a (d (mr 2 7) c3) aE
abbrev h5:=a aH aH
abbrev h6:=l aA (b (mz 3 15 3) (my 3 15 15))
abbrev dS:=j aW a1
abbrev h7:=j (a (n bF dS) hF) aK
abbrev h8:=my 2 3 0
abbrev h9:=a aA (e h8 h8)
abbrev iA:=C 2 dR (g (E 1 h7 h7) (a (l (e h9 h9) (b (mz 6 10 3) (my 6 10 5))) (b (mz 6 20 3) (my 6 20 10))))
abbrev qL:=J 19 (K 14 (J 2 (J 2 (f (f (f (c (f (c (c (h o2 o3) (c (h o4 o5) (f o6 o7))) (c gT (c gU (c (f pC pD) (h pE pF))))) (N (U (V (a (a aA cS) fM))))) (c (f (c (h pG pH) (c (f pI pJ) (c (h pK pL) (f pM pN)))) (N (U (V (e gV gV))))) (c (f (c (h pO pP) (f pQ pR)) (N (U (V (e gW gW))))) (f (c (h pS pT) (c gX (f pW pX))) (N (U (V (a aA (e gY gY))))))))) (N (U (V gZ)))) (N (U (V gZ)))) (N (U (V (U (a g0 (k g1 g1))))))) (N (U (V (U (g (A 2 (b g2 g2) (i g4 g4)) (b g5 g5))))))) (N (U (V (U (C 1 hB hB)))))) (N (V (U (F 7 (g (C 7 (d aO (d aO (a (a b9 dI) (a hE hE)))) (C 7 (j (a cA hF) (e dK dK)) (C 4 (A 3 (b (mz 3 17 3) (my 3 17 17)) (a c2 bZ)) (C 2 hH hH)))) (d aO (d aO (d aO (d aO (d aO (d aO (b (mz 5 35 3) (my 5 35 21))))))))) (F 4 (m (b hI hI) (a (l (g dM hJ) bJ) (l aJ (k hK hK)))) (F 2 hP hP))))))) (N (V (U (B 7 (F 6 hZ hZ) (C 4 (m (a dR dR) (m (b h3 h3) (g (i (i h4 h4) (i (a h5 h5) (a (d b0 c4) aE))) (a f2 (a h6 h6))))) (A 2 iA iA))))))
abbrev qM:=I 37 (I 17 (I 9 (I 2 (f n5 (c (h (c n6 (N (V (my 2 68 68)))) (N (V fR))) (N (V (U (b fT fT)))))) (K 2 (f (f (f (f (f (h n8 n9) (N (V aM))) (N (V aD))) (N (V cX))) (N (V cV))) (N (V fR))) (N (V (E 1 fU fU))))) (K 7 (J 1 (J 1 (f (f (f (c (h oA oB) (c (f oC oD) (h oE oF))) (N (U (V (U (b fV fV)))))) (N (V (U (d aY (g bU bU)))))) (N (V (U (d bA (g fW fW)))))) (N (V (U (g (a fX aK) (b fY fY)))))) (N (V (U (g (a (j fX aK) fZ) (b f0 f0)))))) (N (V (U (C 4 (A 3 (a (a (a aZ bW) bE) (a bE bE)) (a (a (A 3 a0 (H 3 aC (H 3 aC (H 3 aC c2)))) (a (b (mz 3 5 3) (my 3 5 5)) bZ)) f2)) (E 2 f4 f4))))))) (J 9 (J 4 (K 2 (f (f (J 2 (c (c oK (f (c (f oL oM) f5) (N (U (V (U bC)))))) (f (c (f oP oQ) (c (f oR oS) (c (f oT oU) (h oV oW)))) (N (U (V (U (j a1 c3))))))) (N (U (V (U (j (j f1 bC) c4)))))) (N (U (V (U (l (e b6 b6) (d aR (d aR (d aR (g b7 (g b7 b7))))))))))) (N (V (U (g (g bE (b f8 f8)) (b f9 f9)))))) (N (V (U (g (A 2 gA (A 2 (b (my 6 8 8) (mz 6 8 6)) (l (D 2 aS (E 1 gB gB)) (k b9 b9)))) (b gC gC)))))) (N (V (U (A 2 gI gI))))) (N (V (U (C 8 (b (g (a (j (a (n bF cA) aI) aK) (j aK aK)) (b gJ gJ)) (a gM gM)) (A 4 gS gS))))))) qL
lemma qN:M 2 1 2 0 0 2 0 1 67 0 0:=Q rfl
lemma qO:M 2 1 2 0 0 2 0 1 67 1 0:=Q rfl
lemma qP:M 2 1 2 0 0 2 0 1 69 0 0:=Q rfl
lemma qQ:M 2 1 2 0 0 2 0 1 69 1 0:=Q rfl
lemma qR:M 3 2 1 0 0 0 3 1 71 0 0:=R rfl
lemma qS:M 3 2 1 0 0 0 3 1 71 0 1:=R rfl
lemma qT:M 2 2 1 0 0 0 2 1 74 0 0:=R rfl
lemma qU:M 2 2 1 0 0 0 2 1 74 0 1:=R rfl
lemma qV:M 2 1 2 0 0 2 0 1 76 0 0:=Q rfl
lemma qW:M 2 1 2 0 0 2 0 1 76 1 0:=Q rfl
lemma qX:M 2 1 2 0 0 2 0 1 78 0 0:=Q rfl
lemma qY:M 2 1 2 0 0 2 0 1 78 1 0:=Q rfl
lemma qZ:M 3 2 1 0 0 0 3 1 80 0 0:=R rfl
lemma q0:M 3 2 1 0 0 0 3 1 80 0 1:=R rfl
lemma q1:M 2 2 1 0 0 0 2 1 83 0 0:=R rfl
lemma q2:M 2 2 1 0 0 0 2 1 83 0 1:=R rfl
lemma q3:M 2 1 2 0 0 2 0 1 85 0 0:=Q rfl
lemma q4:M 2 1 2 0 0 2 0 1 85 1 0:=Q rfl
lemma q5:M 2 2 1 0 0 0 2 1 87 0 0:=R rfl
lemma q6:M 2 2 1 0 0 0 2 1 87 0 1:=R rfl
lemma q7:M 2 1 2 0 0 2 0 1 89 0 0:=Q rfl
lemma q8:M 2 1 2 0 0 2 0 1 89 1 0:=Q rfl
lemma q9:M 3 1 2 0 0 3 0 1 91 0 0:=Q rfl
lemma rA:M 3 1 2 0 0 3 0 1 91 1 0:=Q rfl
lemma rB:M 2 2 1 0 0 0 2 1 94 0 0:=R rfl
lemma rC:M 2 2 1 0 0 0 2 1 94 0 1:=R rfl
lemma rD:M 2 1 2 0 0 2 0 1 96 0 0:=Q rfl
lemma rE:M 2 1 2 0 0 2 0 1 96 1 0:=Q rfl
lemma rF:M 3 2 1 0 0 0 3 1 98 0 0:=R rfl
lemma rG:M 3 2 1 0 0 0 3 1 98 0 1:=R rfl
lemma rH:M 2 1 2 0 0 2 0 1 101 0 0:=Q rfl
lemma rI:M 2 1 2 0 0 2 0 1 101 1 0:=Q rfl
lemma rJ:M 2 1 2 0 0 2 0 1 103 0 0:=Q rfl
lemma rK:M 2 1 2 0 0 2 0 1 103 1 0:=Q rfl
abbrev iB:=f rJ rK
lemma rL:M 3 2 1 0 0 0 3 1 105 0 0:=R rfl
lemma rM:M 3 2 1 0 0 0 3 1 105 0 1:=R rfl
lemma rN:M 2 2 1 0 0 0 2 1 108 0 0:=R rfl
lemma rO:M 2 2 1 0 0 0 2 1 108 0 1:=R rfl
lemma rP:M 2 1 2 0 0 2 0 1 110 0 0:=Q rfl
lemma rQ:M 2 1 2 0 0 2 0 1 110 1 0:=Q rfl
lemma rR:M 2 1 2 0 0 2 0 1 112 0 0:=Q rfl
lemma rS:M 2 1 2 0 0 2 0 1 112 1 0:=Q rfl
lemma rT:M 3 2 1 0 0 0 3 1 114 0 0:=R rfl
lemma rU:M 3 2 1 0 0 0 3 1 114 0 1:=R rfl
abbrev iC:=c (f rR rS) (h rT rU)
lemma rV:M 2 2 1 0 0 0 2 1 117 0 0:=R rfl
lemma rW:M 2 2 1 0 0 0 2 1 117 0 1:=R rfl
lemma rX:M 2 1 2 0 0 2 0 1 119 0 0:=Q rfl
lemma rY:M 2 1 2 0 0 2 0 1 119 1 0:=Q rfl
lemma rZ:M 2 2 1 0 0 0 2 1 121 0 0:=R rfl
lemma r0:M 2 2 1 0 0 0 2 1 121 0 1:=R rfl
lemma r1:M 2 1 2 0 0 2 0 1 123 0 0:=Q rfl
lemma r2:M 2 1 2 0 0 2 0 1 123 1 0:=Q rfl
abbrev iD:=c (h rV rW) (c (f rX rY) (c (h rZ r0) (f r1 r2)))
lemma r3:M 3 1 2 0 0 3 0 1 125 0 0:=Q rfl
lemma r4:M 3 1 2 0 0 3 0 1 125 1 0:=Q rfl
abbrev iE:=f r3 r4
lemma r5:M 2 2 1 0 0 0 2 1 128 0 0:=R rfl
lemma r6:M 2 2 1 0 0 0 2 1 128 0 1:=R rfl
abbrev iF:=h r5 r6
lemma r7:M 2 1 2 0 0 2 0 1 130 0 0:=Q rfl
lemma r8:M 2 1 2 0 0 2 0 1 130 1 0:=Q rfl
lemma r9:M 3 2 1 0 0 0 3 1 132 0 0:=R rfl
lemma sA:M 3 2 1 0 0 0 3 1 132 0 1:=R rfl
abbrev iG:=my 2 68 17
abbrev dT:=e (mr 2 68) cY
abbrev bK:=E 1 dT dT
abbrev iH:=a cV aX
abbrev iI:=mz 4 8 1
abbrev iJ:=mz 4 17 1
abbrev iK:=a (i (b iI iI) (d dD aJ)) (b iJ iJ)
abbrev a4:=e c0 cU
abbrev iL:=j a4 a4
abbrev iM:=mz 4 17 2
abbrev iN:=a dE (b iM iM)
abbrev iO:=E 2 (g iL iL) (i iN iN)
abbrev iP:=D 2 dT bK
abbrev iQ:=m bK iP
abbrev dU:=C 2 bK bK
abbrev dV:=e a4 aX
abbrev dW:=g dV dV
abbrev iR:=k (d a4 (d a4 (d aX dW))) (g dV (g dW dW))
abbrev iS:=j (e (mr 2 17) bD) aK
abbrev iT:=C 2 (b (my 4 34 17) (mz 4 34 2)) (E 1 iS iS)
abbrev iU:=my 8 18 7
abbrev iV:=b iU iU
abbrev iW:=j (e aL aC) bG
abbrev dX:=l aA (b (mz 3 7 3) (my 3 7 7))
abbrev iX:=g dX dX
abbrev iY:=C 5 (C 2 iT iT) (F 2 (m iV (a (g dM hX) (Z 9 0 0 (V (U aB)) (V (g dN dN))))) (C 2 iV (g (D 2 (my 2 18 11) (i iW iW)) (a iX iX))))
abbrev iZ:=C 18 (k iR iR) (A 9 iY iY)
abbrev sQ:=J 36 (J 17 (J 8 (J 4 (J 2 (K 2 (f (c (c (c (c (f qN qO) (c (f qP qQ) (h qR qS))) (c (h qT qU) (c (f qV qW) (c (f qX qY) (h qZ q0))))) (c (c (h q1 q2) (c (f q3 q4) (c (h q5 q6) (f q7 q8)))) (c (f q9 rA) (c (h rB rC) (c (f rD rE) (h rF rG)))))) (c (c (c (f rH rI) (c iB (h rL rM))) (c (h rN rO) (c (f rP rQ) iC))) (c iD (c iE (c iF (c (f r7 r8) (h r9 sA))))))) (N (U (V (e iG iG))))) (N (U (V (U bK))))) (N (U (V (E 2 (e iH iH) (i iK iK)))))) (N (U (V (U (E 2 iO iO)))))) (N (U (V (U (B 8 (g (d (my 2 68 51) (b (mz 6 68 3) (my 6 68 34))) (b (mz 10 68 5) (my 10 68 34))) (C 5 (D 3 (ml 2 68 0 35 51 0) iP) iQ))))))) (N (U (V (U (b (C 9 (C 4 dU dU) (C 5 dU iQ)) (b (mz 34 68 17) (my 34 68 34)))))))) (N (V (U (X 2260 18 18 (V iZ) iZ))))
lemma xJ:M 135 135 4 134 1 0 8944 1 0 0 0:=I 69 qM sQ
lemma sR:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma sS:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma sT:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma sU:M 2 2 1 0 0 0 2 0 3 0 0:=R rfl
lemma sV:M 2 2 1 0 0 0 2 0 3 0 1:=R rfl
lemma sW:M 2 1 2 0 0 2 0 0 5 0 0:=Q rfl
lemma sX:M 2 1 2 0 0 2 0 0 5 1 0:=Q rfl
lemma sY:M 2 2 1 0 0 0 2 0 7 0 0:=R rfl
lemma sZ:M 2 2 1 0 0 0 2 0 7 0 1:=R rfl
lemma s0:M 2 1 2 0 0 2 0 0 9 0 0:=Q rfl
lemma s1:M 2 1 2 0 0 2 0 0 9 1 0:=Q rfl
lemma s2:M 2 2 1 0 0 0 2 0 11 0 0:=R rfl
lemma s3:M 2 2 1 0 0 0 2 0 11 0 1:=R rfl
lemma s4:M 2 2 1 0 0 0 2 0 13 0 0:=R rfl
lemma s5:M 2 2 1 0 0 0 2 0 13 0 1:=R rfl
lemma s6:M 2 1 2 0 0 2 0 0 15 0 0:=Q rfl
lemma s7:M 2 1 2 0 0 2 0 0 15 1 0:=Q rfl
abbrev i0:=mz 7 8 2
abbrev i1:=my 8 10 3
abbrev i2:=g dS dS
abbrev i3:=a i2 i2
abbrev i4:=Z 1 0 1 (V (U a2)) (V (D 1 a2 (n aL aN)))
abbrev i5:=my 3 8 3
abbrev i6:=d aS dL
abbrev i7:=k (b (mr 3 5) (my 3 5 2)) (Z 5 0 0 (V (U aF)) (V hQ))
abbrev i8:=my 9 19 6
abbrev dY:=my 9 17 7
abbrev i9:=n aC bY
abbrev jA:=n aC i9
abbrev cE:=n aC jA
abbrev jB:=n aC cE
abbrev jC:=e jB jB
abbrev dZ:=mz 3 9 2
abbrev jD:=e dZ (b dZ dZ)
abbrev d0:=my 5 9 3
abbrev d1:=mz 17 19 7
abbrev aP:=mz 2 19 1
abbrev bL:=a aD (e aY aY)
abbrev jE:=d aP bL
abbrev jF:=d aP (d aP jE)
abbrev jG:=b jF jF
abbrev jH:=my 3 4 1
abbrev jI:=l (b jH jH) b8
abbrev jJ:=mz 6 18 3
abbrev jK:=m (e jG jG) (b (A 3 hN (F 3 jI (F 3 b8 (D 3 aS hW)))) (b (my 9 19 10) (n aB (g bE (b jJ jJ)))))
abbrev jL:=e aP aP
abbrev jM:=a gN bG
abbrev jN:=j jM aI
abbrev jO:=i (j (Z 1 0 1 aG (U (a (n bF c6) a3))) jL) (Z 1 0 1 jL (U jN))
abbrev jP:=E 2 jO jO
abbrev jQ:=i (b (my 4 9 9) (mz 4 9 4)) (l (d bB cS) gP)
abbrev jR:=mz 4 19 2
abbrev jS:=Z 2 0 0 aI (U aI)
abbrev jT:=e (mr 2 5) aF
abbrev d2:=j jT a3
abbrev d3:=j (j b3 a1) a3
abbrev jU:=j d3 aI
abbrev jV:=my 5 77 12
abbrev d4:=my 8 77 16
abbrev d5:=mz 3 3 3
abbrev a5:=b d5 (X 0 0 0 (V d5) d5)
abbrev d6:=mz 3 5 2
abbrev bM:=e d6 (b d6 d6)
abbrev jW:=j bM bM
abbrev jX:=a (j a5 (a a5 a5)) jW
abbrev d7:=mz 3 11 2
abbrev jY:=a (j a5 bM) (e d7 (b d7 d7))
abbrev d8:=a bM bM
abbrev jZ:=a (a jX jX) (a jY (Z 6 0 0 d8 (U d8)))
abbrev d9:=b (mz 3 10 3) (my 3 10 10)
abbrev j0:=n aL aZ
abbrev j1:=A 2 d9 (i j0 j0)
abbrev j2:=my 2 76 57
abbrev j3:=a dI bU
abbrev j4:=a j3 j3
abbrev eA:=i (e j2 (e (mz 2 76 1) (my 2 76 38))) (i j4 (i jE (b (mr 3 20) (my 3 20 7))))
abbrev cF:=E 1 eA eA
abbrev cG:=m cF (D 2 eA cF)
abbrev j5:=my 10 76 55
abbrev j6:=my 2 19 5
abbrev j7:=e j6 j6
abbrev j8:=my 2 10 0
abbrev a6:=a j7 (a aD (e j8 j8))
abbrev j9:=g a6 a6
abbrev eB:=g j9 j9
abbrev kA:=g a6 eB
abbrev kB:=my 10 39 24
abbrev kC:=a (b j5 j5) (a kA (b kB kB))
abbrev eC:=a (Z 1 0 1 aG (U jM)) (j (j aW c3) aI)
abbrev bN:=a (d dD aG) aE
abbrev eD:=Z 2 1 0 (V (U aL)) (V aA)
abbrev kD:=a (a eD dL) aE
abbrev kE:=i (i bN bN) (a kD (a dX aE))
abbrev bO:=g aM aM
abbrev kF:=n aF (n aF (n aF (k aM bO)))
abbrev kG:=d (my 2 10 10) (d (mz 2 10 2) aE)
abbrev kH:=a (a kF kF) (a kG dH)
abbrev kI:=g (D 3 (i eC eC) kE) (a kH kH)
abbrev cH:=j aG aI
abbrev bP:=j cH cH
abbrev eE:=j aT aI
abbrev cI:=i bP (i eE jU)
abbrev kJ:=E 1 cI cI
abbrev kK:=A 5 kI (m kJ (D 2 cI kJ))
abbrev eF:=C 5 (C 2 cF cF) cG
abbrev kL:=my 18 38 25
abbrev kM:=my 18 77 54
abbrev kN:=b kM kM
abbrev kO:=a (a (g a6 (g eB eB)) (b kL kL)) kN
abbrev bQ:=a (a cE cE) (a aE d9)
abbrev kP:=n aL aH
abbrev kQ:=m bQ (g (i (A 2 cE (i kP kP)) kD) bQ)
abbrev kR:=a bQ bQ
abbrev kS:=g bI bI
abbrev kT:=Z 9 0 0 (V (U aB)) (V kS)
abbrev eG:=d aB bI
abbrev kU:=mr 2 18
abbrev kV:=C 2 (a eG eG) (g (E 1 kU kU) (b (mz 3 18 3) (my 3 18 18)))
abbrev kW:=F 2 (k kT kT) kV
abbrev kX:=A 5 (A 2 kW kW) (A 3 (F 2 (d bA (a dP dP)) kV) (g (a (k (l hV (b (mz 5 6 5) (my 5 6 6))) eG) (n aB bJ)) (a (k aD kS) (b (mz 9 10 9) (my 9 10 10)))))
abbrev kY:=A 9 (m (A 3 kQ kQ) (m kR (g kE kR))) kX
abbrev kZ:=e (e (mz 2 38 1) (my 2 38 19)) a6
abbrev k0:=Z 5 0 0 (V (U aF)) (V bO)
abbrev k1:=k k0 k0
abbrev k2:=a (d b6 dI) k1
abbrev k3:=g bL bL
abbrev k4:=my 2 6 1
abbrev k5:=b (mz 3 6 1) (my 3 6 2)
abbrev eH:=d (e k4 k4) k5
abbrev k6:=a (Z 1 0 1 aG (U d3)) eE
abbrev k7:=a k6 bP
abbrev k8:=my 3 76 16
abbrev eI:=my 7 76 45
abbrev k9:=b eI eI
abbrev lA:=my 7 9 3
abbrev eJ:=mz 9 9 4
abbrev lB:=my 5 10 2
abbrev lC:=mz 5 5 1
abbrev bR:=mz 5 5 5
abbrev eK:=Z 20 0 0 (U (V (U lC))) (b bR (b bR (b bR (X 0 0 0 (V bR) bR))))
abbrev lD:=Z 20 0 0 (U (V (U lC))) eK
abbrev lE:=l (b (k aT (b lA lA)) (b eJ (b eJ eJ))) (d (b lB lB) (Z 2 0 0 (V (U lD)) (V (U lD))))
abbrev lF:=my 3 4 0
abbrev eL:=b (mz 5 5 2) (Z 3 0 0 (V (U (l (b aV aV) aA))) (V dJ))
abbrev lG:=Z 3 0 0 (V (U aN)) (V a5)
abbrev lH:=k eL eL
abbrev eM:=my 3 9 4
abbrev lI:=mz 5 5 3
abbrev lJ:=b lI lI
abbrev lK:=b lJ lJ
abbrev lL:=Z 1 0 0 (V (U eK)) (V (U eK))
abbrev eN:=D 2 (i (d j2 (a kZ kZ)) (i (a k2 k2) (i (d aP k3) (a (n jT eH) (a eH eH))))) (i (d (d k7 (b k8 k8)) (b eI (b k9 k9))) (i (a lE lE) (d (a (a (D 1 (my 3 8 6) (b (mr 4 8) (l (b lF lF) bO))) (l eL (Z 1 0 0 (V (U lG)) (V (U lG))))) (a lH lH)) (a (a (b dO (Y 12 0 0 (e (my 3 9 5) (a hD b9)) (U (e eM (b eM eM))))) (e k1 (k lK lK))) (a lL lL)))))
abbrev lM:=my 2 76 21
abbrev lN:=my 2 39 15
abbrev eO:=e (mz 2 20 1) (my 2 20 10)
abbrev lO:=j (e dK bA) eO
abbrev lP:=my 2 38 14
abbrev lQ:=my 3 77 38
abbrev eP:=E 1 (D 2 (a (e lM lM) (a a6 (e lN lN))) (i k7 cI)) (i (b (my 4 76 38) (Y 57 0 0 (j lO lO) (U (a (a bL j7) (e lP lP))))) (D 1 lQ (E 1 lQ (i j4 (a (a (l eD k5) bU) (e (my 2 20 15) eO))))))
abbrev lR:=my 2 38 25
abbrev lS:=a (D 1 lR (D 1 lR k6)) (b (my 4 38 19) (mz 4 38 2))
abbrev lT:=E 1 lS lS
abbrev lU:=my 10 38 25
abbrev eQ:=C 18 (C 6 eP (m eP eP)) (A 9 (C 5 (C 2 lT lT) (b kI (a kA (b lU lU)))) (b kX kN))
abbrev eR:=B 81 (C 6 eN (m eN eN)) (B 54 eQ (B 27 eQ eQ))
abbrev uF:=K 90 (K 63 (K 35 (J 14 (J 6 (K 3 (J 2 (J 2 (f (c (c sR (c (h sS sT) (c (h sU sV) (f sW sX)))) (c (c (h sY sZ) (f s0 s1)) (c (h s2 s3) (c (h s4 s5) (f s6 s7))))) (N (U (V (U (a (b i0 i0) (d (my 2 9 6) (b (my 6 9 6) (mz 6 9 4))))))))) (N (U (V (U (F 2 (b i1 i1) (C 2 i3 (D 2 (my 2 10 7) (i i4 i4))))))))) (N (V (U (g (A 2 (k (b i5 i5) (k i6 i6)) (F 1 i7 i7)) (b i8 i8)))))) (N (V (U (a (F 3 (b dY (b dY dY)) (F 3 (g jC jC) (k (d (A 3 aN c2) jD) (b d0 (b d0 d0))))) (b d1 (b d1 d1))))))) (N (V (U (A 3 jK jK))))) (N (V (U (B 3 (m (C 4 jP jP) (g (A 2 (a jQ (b jR jR)) (E 2 (a (a aT aI) jS) (i (Z 1 0 1 aG (U d2)) jU))) (b jV jV))) (m (b d4 (b d4 d4)) (m jZ (D 3 (my 3 77 61) (d (A 2 (a (a (n aL (a aN aN)) bZ) (b (mz 3 19 3) (my 3 19 19))) (A 2 (a jA (b (mz 3 11 3) (my 3 11 11))) j1)) jZ))))))))) (N (V (U (D 25 (B 5 cG cG) (E 25 kC (B 15 kK (B 15 kC (B 5 kK cG))))))))) (N (V (B 45 (B 9 eF eF) (B 45 kO (B 27 kY (B 27 kO (B 9 kY eF)))))))) (N (V eR))
lemma xK:M 17 153 132 395 6204 0 904 0 0 0 0:=K 180 uF (N (V (C 90 eR eR)))
lemma uG:M 2 2 1 0 0 0 2 1 2 0 0:=R rfl
lemma uH:M 2 2 1 0 0 0 2 1 2 0 1:=R rfl
lemma uI:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma uJ:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma uK:M 2 2 1 0 0 0 2 1 6 0 0:=R rfl
lemma uL:M 2 2 1 0 0 0 2 1 6 0 1:=R rfl
lemma uM:M 2 1 2 0 0 2 0 1 8 0 0:=Q rfl
lemma uN:M 2 1 2 0 0 2 0 1 8 1 0:=Q rfl
lemma uO:M 3 1 2 0 0 3 0 1 10 0 0:=Q rfl
lemma uP:M 3 1 2 0 0 3 0 1 10 1 0:=Q rfl
lemma uQ:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma uR:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
lemma uS:M 3 2 1 0 0 0 3 1 15 0 0:=R rfl
lemma uT:M 3 2 1 0 0 0 3 1 15 0 1:=R rfl
lemma uU:M 2 2 1 0 0 0 2 1 18 0 0:=R rfl
lemma uV:M 2 2 1 0 0 0 2 1 18 0 1:=R rfl
lemma uW:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma uX:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma uY:M 2 1 2 0 0 2 0 1 24 0 0:=Q rfl
lemma uZ:M 2 1 2 0 0 2 0 1 24 1 0:=Q rfl
lemma u0:M 3 1 2 0 0 3 0 1 26 0 0:=Q rfl
lemma u1:M 3 1 2 0 0 3 0 1 26 1 0:=Q rfl
lemma u2:M 2 2 1 0 0 0 2 1 29 0 0:=R rfl
lemma u3:M 2 2 1 0 0 0 2 1 29 0 1:=R rfl
lemma u4:M 2 2 1 0 0 0 2 1 31 0 0:=R rfl
lemma u5:M 2 2 1 0 0 0 2 1 31 0 1:=R rfl
lemma u6:M 2 1 2 0 0 2 0 1 33 0 0:=Q rfl
lemma u7:M 2 1 2 0 0 2 0 1 33 1 0:=Q rfl
lemma u8:M 2 2 1 0 0 0 2 1 35 0 0:=R rfl
lemma u9:M 2 2 1 0 0 0 2 1 35 0 1:=R rfl
lemma vA:M 2 1 2 0 0 2 0 1 37 0 0:=Q rfl
lemma vB:M 2 1 2 0 0 2 0 1 37 1 0:=Q rfl
lemma vC:M 3 1 2 0 0 3 0 1 43 0 0:=Q rfl
lemma vD:M 3 1 2 0 0 3 0 1 43 1 0:=Q rfl
lemma vE:M 2 1 2 0 0 2 0 1 46 0 0:=Q rfl
lemma vF:M 2 1 2 0 0 2 0 1 46 1 0:=Q rfl
lemma vG:M 3 2 1 0 0 0 3 1 48 0 0:=R rfl
lemma vH:M 3 2 1 0 0 0 3 1 48 0 1:=R rfl
lemma vI:M 2 2 1 0 0 0 2 1 51 0 0:=R rfl
lemma vJ:M 2 2 1 0 0 0 2 1 51 0 1:=R rfl
lemma vK:M 2 1 2 0 0 2 0 1 53 0 0:=Q rfl
lemma vL:M 2 1 2 0 0 2 0 1 53 1 0:=Q rfl
lemma vM:M 2 2 1 0 0 0 2 1 55 0 0:=R rfl
lemma vN:M 2 2 1 0 0 0 2 1 55 0 1:=R rfl
lemma vO:M 2 1 2 0 0 2 0 1 57 0 0:=Q rfl
lemma vP:M 2 1 2 0 0 2 0 1 57 1 0:=Q rfl
lemma vQ:M 3 1 2 0 0 3 0 1 59 0 0:=Q rfl
lemma vR:M 3 1 2 0 0 3 0 1 59 1 0:=Q rfl
lemma vS:M 2 2 1 0 0 0 2 1 64 0 0:=R rfl
lemma vT:M 2 2 1 0 0 0 2 1 64 0 1:=R rfl
lemma vU:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma vV:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma vW:M 2 2 1 0 0 0 2 1 68 0 0:=R rfl
lemma vX:M 2 2 1 0 0 0 2 1 68 0 1:=R rfl
lemma vY:M 2 1 2 0 0 2 0 1 70 0 0:=Q rfl
lemma vZ:M 2 1 2 0 0 2 0 1 70 1 0:=Q rfl
lemma v0:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma v1:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma v2:M 2 1 2 0 0 2 0 1 74 0 0:=Q rfl
lemma v3:M 2 1 2 0 0 2 0 1 74 1 0:=Q rfl
lemma v4:M 3 1 2 0 0 3 0 1 76 0 0:=Q rfl
lemma v5:M 3 1 2 0 0 3 0 1 76 1 0:=Q rfl
lemma v6:M 2 1 2 0 0 2 0 1 79 0 0:=Q rfl
lemma v7:M 2 1 2 0 0 2 0 1 79 1 0:=Q rfl
lemma v8:M 3 2 1 0 0 0 3 1 81 0 0:=R rfl
lemma v9:M 3 2 1 0 0 0 3 1 81 0 1:=R rfl
lemma wA:M 2 2 1 0 0 0 2 1 84 0 0:=R rfl
lemma wB:M 2 2 1 0 0 0 2 1 84 0 1:=R rfl
lemma wC:M 2 1 2 0 0 2 0 1 86 0 0:=Q rfl
lemma wD:M 2 1 2 0 0 2 0 1 86 1 0:=Q rfl
lemma wE:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma wF:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma wG:M 2 1 2 0 0 2 0 1 90 0 0:=Q rfl
lemma wH:M 2 1 2 0 0 2 0 1 90 1 0:=Q rfl
lemma wI:M 3 1 2 0 0 3 0 1 92 0 0:=Q rfl
lemma wJ:M 3 1 2 0 0 3 0 1 92 1 0:=Q rfl
lemma wK:M 2 2 1 0 0 0 2 1 95 0 0:=R rfl
lemma wL:M 2 2 1 0 0 0 2 1 95 0 1:=R rfl
lemma wM:M 2 2 1 0 0 0 2 1 97 0 0:=R rfl
lemma wN:M 2 2 1 0 0 0 2 1 97 0 1:=R rfl
lemma wO:M 2 1 2 0 0 2 0 1 99 0 0:=Q rfl
lemma wP:M 2 1 2 0 0 2 0 1 99 1 0:=Q rfl
lemma wQ:M 2 2 1 0 0 0 2 1 101 0 0:=R rfl
lemma wR:M 2 2 1 0 0 0 2 1 101 0 1:=R rfl
lemma wS:M 2 2 1 0 0 0 2 1 105 0 0:=R rfl
lemma wT:M 2 2 1 0 0 0 2 1 105 0 1:=R rfl
lemma wU:M 2 1 2 0 0 2 0 1 107 0 0:=Q rfl
lemma wV:M 2 1 2 0 0 2 0 1 107 1 0:=Q rfl
lemma wW:M 3 1 2 0 0 3 0 1 109 0 0:=Q rfl
lemma wX:M 3 1 2 0 0 3 0 1 109 1 0:=Q rfl
lemma wY:M 2 2 1 0 0 0 2 1 130 0 0:=R rfl
lemma wZ:M 2 2 1 0 0 0 2 1 130 0 1:=R rfl
lemma w0:M 2 1 2 0 0 2 0 1 132 0 0:=Q rfl
lemma w1:M 2 1 2 0 0 2 0 1 132 1 0:=Q rfl
abbrev cJ:=e b4 aS
abbrev lV:=a (a (e (mz 2 14 1) (my 2 14 7)) (a cJ (j cJ cJ))) a4
abbrev lW:=my 5 66 18
abbrev lX:=d lV (b lW lW)
abbrev cK:=Z 2 0 0 bC (U bC)
abbrev a7:=a cK cK
abbrev eS:=i a7 b2
abbrev cL:=my 2 33 24
abbrev a8:=a a7 (a cK aT)
abbrev lY:=d cL a8
abbrev lZ:=g eS lY
abbrev l0:=i lZ lZ
abbrev cM:=my 2 66 48
abbrev eT:=C 1 l0 (d (i (e (mz 2 32 1) (my 2 32 16)) (i (e (mz 2 16 1) (my 2 16 8)) (j (j (e bB bT) gD) bH))) (d cM (a a8 a8)))
abbrev eU:=d cL lY
abbrev l1:=i a7 b5
abbrev l2:=m (m (a eU eU) (D 3 cM (i (C 1 l1 l1) (i (g a7 a7) dE)))) eT
abbrev l3:=my 9 33 9
abbrev l4:=g a8 a8
abbrev l5:=C 1 b2 b2
abbrev l6:=my 5 33 9
abbrev eV:=d cL eU
abbrev l7:=C 2 eV (D 2 cL (C 1 eS eS))
abbrev eW:=C 2 (g l4 (b l6 l6)) l7
abbrev eX:=F 4 (F 2 (m (b l3 l3) (m l4 (m a8 (A 2 (a (d b0 (b (mz 3 8 3) (my 3 8 8))) dC) l5)))) eW) (F 2 eW eW)
abbrev l8:=d (my 2 8 6) c8
abbrev eY:=k l8 l8
abbrev l9:=my 3 10 3
abbrev mA:=i (k eY eY) (F 1 eY (C 1 i3 (g d2 (b l9 l9))))
abbrev mB:=a d2 dF
abbrev mC:=my 2 5 0
abbrev mD:=d bH (d bH (e bH (a aM (e mC mC))))
abbrev mE:=my 2 17 12
abbrev eZ:=d mE (a (b (my 4 8 4) dB) jI)
abbrev mF:=F 9 eX (C 5 (C 2 (C 2 (d cM (e cM lV)) l0) (i mA mA)) (A 2 (F 2 (g (g (e mB eO) (b (my 4 20 10) (mz 4 20 2))) (a mD mD)) (F 2 (g eZ eZ) (C 2 eZ (D 2 mE l5)))) (C 2 (g eV eV) l7)))
abbrev e0:=my 3 153 111
abbrev mG:=d bN jY
abbrev e1:=i mG mG
abbrev mH:=Z 6 0 0 (U (V (U cD))) (Z 6 0 0 (U (V (U cD))) a5)
abbrev mI:=A 5 (A 2 e1 e1) (A 3 e1 (d (A 2 bN j1) (a (a jD (a mH mH)) (a jW d8))))
abbrev mJ:=D 9 e0 (D 9 e0 mI)
abbrev e2:=my 8 153 42
abbrev mK:=b e2 e2
abbrev e3:=my 5 153 42
abbrev mL:=b e3 e3
abbrev e4:=C 18 (g (D 9 e0 mJ) (b e2 mK)) (C 9 mJ (g mI (b e3 mL)))
abbrev e5:=C 27 e4 e4
abbrev xE:=K 108 (J 36 (J 18 (J 12 (J 6 (f (c (c (c (c (c (c (h uG uH) (f uI uJ)) (c (h uK uL) (f uM uN))) (c (f uO uP) (c (f uQ uR) (h uS uT)))) (c (c (c (h uU uV) f5) (c (h uW uX) (f uY uZ))) (c (f u0 u1) (c (h u2 u3) (c (h u4 u5) (f u6 u7)))))) (c (c (c (c (h u8 u9) (f vA vB)) (c gT gU)) (c (f vC vD) (c (f vE vF) (h vG vH)))) (c (c (c (h vI vJ) (f vK vL)) (c (h vM vN) (f vO vP))) (c (f vQ vR) (c gX (c (h vS vT) (f vU vV))))))) (c (c (c (c (c (h vW vX) (f vY vZ)) (c (h v0 v1) (f v2 v3))) (c (f v4 v5) (c (f v6 v7) (h v8 v9)))) (c (c (c (h wA wB) (f wC wD)) (c (h wE wF) (f wG wH))) (c (f wI wJ) (c (h wK wL) (c (h wM wN) (f wO wP)))))) (c (c (c (c (h wQ wR) iB) (c (h wS wT) (f wU wV))) (c (f wW wX) iC)) (c iD (c iE (c iF (c (h wY wZ) (f w0 w1)))))))) (N (U (V (U (a lX lX)))))) (N (U (V (U (A 3 eT eT)))))) (N (U (V (U (A 6 l2 l2)))))) (N (U (V (U (A 9 eX eX)))))) (N (U (V (U (F 18 mF mF)))))) (N (V (U (C 54 e5 e5))))
abbrev cN:=g bL k3
abbrev mM:=d aP cN
abbrev mN:=l (d aP (g cN cN)) (k cN (g mM mM))
abbrev mO:=my 2 16 0
abbrev mP:=my 2 8 0
abbrev cO:=k bO bO
abbrev mQ:=b (mz 5 9 5) (my 5 9 9)
abbrev mR:=e cC (b cC cC)
abbrev e6:=e aJ mR
abbrev mS:=d aJ e6
abbrev e7:=mz 6 9 3
abbrev cP:=my 3 10 5
abbrev mT:=b cP cP
abbrev mU:=e mT mT
abbrev e8:=B 3 (k mN mN) (k (B 3 (mz 19 33 11) (m (a (l bI (l aD bJ)) (a bJ bJ)) (g (D 3 (a (e mO mO) (a (e mP mP) aD)) (A 3 bX (A 3 a0 dM))) (a (a cO cO) (a cO mQ))))) (g (a (l mS (Z 9 0 0 (V (U mR)) (V (b e7 dO)))) (l mS (k e6 e6))) (a (k (d cP (d cP (d aE (e aE aE)))) (g mU mU)) (b dG g0))))
abbrev mV:=F 3 e8 e8
abbrev mW:=a (d (my 2 4 4) aZ) (Y 3 0 0 cA (U cJ))
abbrev mX:=a (d aB (d aB (d aB hJ))) (g mW mW)
abbrev mY:=my 17 19 6
abbrev e9:=a a7 (a cK aG)
abbrev mZ:=my 4 33 6
abbrev fA:=my 33 39 21
abbrev m0:=A 3 e8 (b (F 3 (k (g mX mX) (b mY mY)) (g (m (e e9 e9) (D 3 e9 (A 2 (a (a (Z 3 1 0 (V (U bB)) (V dQ)) c7) dC) (E 1 b5 b5)))) (g (b mZ mZ) (a gA (a c5 (b e7 e7)))))) (b fA (b fA fA)))
abbrev a9:=A 12 (F 6 mV mV) (C 6 m0 m0)
abbrev m1:=my 2 153 111
abbrev fB:=i bW (a eD i9)
abbrev cQ:=a bW aE
abbrev m2:=i (i fB fB) (a fB cQ)
abbrev fC:=a (n aC a0) d9
abbrev fD:=a aT dF
abbrev m3:=i fD mB
abbrev m4:=m (a bP (a eE jS)) (A 2 (a jQ (e cH cH)) (C 1 m3 m3))
abbrev fE:=i bP (i fD jN)
abbrev cR:=i (a eC bP) fE
abbrev m5:=a (Z 1 0 1 aT (U d3)) fD
abbrev fF:=a (n aF cO) dH
abbrev fG:=C 12 (C 6 mK (D 6 m1 (D 6 m1 (A 3 (g m2 (a (a cQ fC) (a fC fC))) m4)))) (C 10 (g cR mL) (A 5 (g (m (i m5 m5) m2) (a (a (a mQ kG) fF) (a fF fF))) (m (C 1 fE fE) m4)))
abbrev m6:=B 27 fG e4
abbrev m7:=B 90 a9 (C 45 m6 m6)
abbrev m8:=B 48 (B 24 e5 a9) (B 24 a9 a9)
abbrev bS:=C 18 fG fG
abbrev m9:=B 24 bS a9
abbrev nA:=C 36 bS bS
abbrev nB:=B 72 nA nA
abbrev nC:=B 24 (B 36 bS bS) a9
abbrev nD:=C 96 nC nC
abbrev fH:=E 2 cR cR
abbrev fI:=C 4 fH fH
abbrev nE:=a bN cQ
abbrev fJ:=C 17 (C 8 fI fI) (C 9 fI (C 5 fH (D 3 cR (A 2 (a nE bQ) (i nE (i cQ (a (d g7 aI) aE)))))))
abbrev fK:=B 33 fJ fJ
abbrev aU:=my 33 153 111
abbrev nF:=b aU aU
abbrev nG:=B 33 aU (B 33 aU fJ)
abbrev nH:=B 33 aU (B 33 aU nG)
abbrev nI:=B 132 (B 33 (B 66 fK fK) (B 33 nF nH)) (B 33 (B 33 fK nG) (B 33 nF (B 33 aU nH)))
abbrev nJ:=C 297 nI nI
abbrev nK:=B 594 nJ nJ
lemma xL:M 132 153 132 3828 2771 0 5388 1 2 0 0:=K 2376 (K 792 (K 252 (K 228 xE (N (V (U (C 114 m7 m7))))) (N (V (U (C 126 m8 m8))))) (N (V (U (B 384 (B 288 (C 60 m9 m9) (B 144 nB nB)) (B 192 nD nD)))))) (N (V (U (E 1188 nK nK))))


theorem first0 : Masked.Aug Masked.firstMask 135 135 4 134 1 0 8944 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact xJ

theorem second1 : Masked.Aug Masked.secondMask 17 153 132 395 6204 0 904 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact xK

theorem square2 : Masked.Aug (fun i j k => Masked.firstMask (2+i) j k) 132 153 132 3828 2771 0 5388 := by
  have eq : region 1 2 0 0 = (fun i j k => Masked.firstMask (2+i) j k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact xL

end CriticalTensor.GapTransfers.SeedsUpper50X53

/- # Upper unit start at deficit 50 and shift 53 -/

namespace CriticalTensor.GapTransfers

theorem upper_50_53 : Spans 153 284 434 21701 := by
  refine upper_cyclic29 (d:=50) (x:=53) (y:=184)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper50X53.second1
  refine upper_square29 (N:=135) (D:=132) (A:=153) (r:=2374) (s:=3828)
    (a:=397) (g:=8810) (w:=5388) (by decide) ?_ SeedsUpper50X53.square2
  exact upper_head29 (N:=135) (B:=135) (h:=4) (R:=134) (g:=1)
    (t:=34) (r:=35) (G:=9078) (p:=18) (X:=132) 64 0 18
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper50X53.first0

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1.H2 := by
  intro d x y j kind a b c r fit
  rcases kind with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=38) (x:=44) (y:=127)
      (by decide) (by decide) (by decide) upper_38_44 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=39) (x:=43) (y:=137)
      (by decide) (by decide) (by decide) upper_39_43 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=44) (x:=53) (y:=142)
      (by decide) (by decide) (by decide) upper_44_53 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=50) (x:=53) (y:=184)
      (by decide) (by decide) (by decide) upper_50_53 j fit
