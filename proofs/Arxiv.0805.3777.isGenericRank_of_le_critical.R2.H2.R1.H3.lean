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

namespace CriticalTensor.GapTransfers.SeedsUpper42X64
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

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@E 0
abbrev d:=@C 0
abbrev e:=@J 0
abbrev f:=@D 0
abbrev g:=@I 0
abbrev h:=@A 1
abbrev i:=@F 0
abbrev j:=@K 0
abbrev k:=@G 0
abbrev l:=@H 0
abbrev m:=@C 3
abbrev n:=@A 2
abbrev o:=@A 3
abbrev p:=@L 0
abbrev q:=@D 3
abbrev r:=@B 3

lemma rX:M 2 11 1 0 0 0 10 1 0 0 0:=R rfl
lemma rY:M 2 11 1 0 0 0 10 1 0 0 1:=R rfl
lemma rZ:M 1 11 2 0 10 0 4 1 0 0 2:=P rfl
lemma r1:M 1 11 4 0 10 0 8 1 2 0 0:=P rfl
lemma r2:M 1 4 4 0 8 0 0 1 0 11 0:=P rfl
abbrev hC:=mz 4 4 2
abbrev hD:=b hC hC
lemma r3:M 1 2 4 0 4 0 0 1 0 15 0:=P rfl
abbrev cK:=mz 2 4 1
abbrev aI:=c cK cK
lemma r4:M 1 2 4 0 4 0 0 1 0 17 0:=P rfl
lemma r5:M 1 3 2 0 0 0 0 1 0 19 0:=P rfl
abbrev hE:=my 2 3 0
abbrev cL:=c hE hE
abbrev cM:=mz 3 3 1
abbrev eC:=b cM cM
lemma r6:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma r7:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev cN:=mz 2 2 2
abbrev a4:=X 0 0 0 cN (V cN)
abbrev bQ:=my 2 4 2
abbrev hF:=c cK bQ
abbrev aB:=mz 2 3 1
abbrev aP:=c aB aB
abbrev cO:=p aP aP
abbrev bA:=mz 2 6 1
abbrev aX:=my 2 6 3
abbrev aO:=c bA aX
abbrev bR:=Y 3 0 0 cO (U aO)
abbrev a5:=mz 2 2 1
abbrev bS:=Z 2 0 0 (U (V (U a5))) (V (U a5))
abbrev bT:=mr 2 4
abbrev cP:=c bT bQ
abbrev hG:=Z 0 0 1 (V bS) (U cP)
abbrev aQ:=Z 2 0 0 (U (V (U a5))) a4
abbrev hH:=a aQ aQ
lemma r8:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma r9:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
lemma sA:M 2 1 2 0 0 2 0 1 7 0 0:=Q rfl
lemma sB:M 2 1 2 0 0 2 0 1 7 1 0:=Q rfl
lemma sC:M 2 1 2 0 0 2 0 1 9 0 0:=Q rfl
lemma sD:M 2 1 2 0 0 2 0 1 9 1 0:=Q rfl
abbrev aD:=c bA bA
abbrev eD:=mz 6 7 3
abbrev hI:=b eD eD
abbrev cQ:=my 5 6 3
abbrev eE:=b cQ cQ
abbrev aE:=mr 2 3
abbrev hJ:=c aE aB
lemma aA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aG:=Z 3 0 0 (V (U aB)) (V aA)
abbrev aJ:=k aB aG
abbrev cR:=l hJ aJ
abbrev aR:=mz 2 11 1
abbrev aS:=k a4 aA
abbrev hK:=c aX aX
abbrev bU:=a aS hK
abbrev bV:=f aR bU
abbrev hL:=a bV bV
lemma sE:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma sF:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma sG:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma sH:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
lemma sI:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma sJ:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
lemma sK:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma sL:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
lemma sM:M 3 1 2 0 0 3 0 1 19 0 0:=Q rfl
lemma sN:M 3 1 2 0 0 3 0 1 19 1 0:=Q rfl
abbrev eF:=p a4 aP
abbrev eG:=mr 2 2
abbrev cS:=c eG a5
abbrev a6:=Z 1 0 1 (V (U a5)) (U cS)
abbrev eH:=mz 3 5 1
abbrev hM:=b eH eH
abbrev bB:=f aX aD
abbrev hN:=a hM bB
abbrev cT:=c hN hN
abbrev hO:=c cT cT
lemma sP:M 1 4 2 0 0 0 0 1 0 22 0:=P rfl
abbrev eI:=my 2 4 4
abbrev eJ:=c bQ bQ
lemma sR:M 1 2 4 0 4 0 0 1 0 26 0:=P rfl
lemma sS:M 1 2 4 0 4 0 0 1 0 28 0:=P rfl
lemma sT:M 1 3 2 0 0 0 0 1 0 30 0:=P rfl
lemma sU:M 1 4 4 0 8 0 0 1 0 33 0:=P rfl
lemma sV:M 1 2 4 0 4 0 0 1 0 37 0:=P rfl
lemma sW:M 1 2 4 0 4 0 0 1 0 39 0:=P rfl
lemma sX:M 1 3 2 0 0 0 0 1 0 41 0:=P rfl
abbrev aF:=mz 2 5 1
abbrev aK:=c aF aF
abbrev hP:=a aK cO
abbrev hQ:=c hP hP
abbrev bC:=my 3 6 3
abbrev hR:=mz 4 6 3
abbrev bD:=a aA cL
abbrev aT:=i aA aA
abbrev aH:=l aA aT
abbrev bW:=Z 2 1 0 (V (U aE)) (V aA)
abbrev hS:=G 2 bW (Z 2 1 1 (V (U bW)) (V (U bW)))
abbrev cU:=q aH hS
abbrev hT:=Z 6 0 3 (V (U bC)) (V cU)
abbrev eK:=b cQ eE
abbrev cV:=c bC aH
abbrev eL:=i cV cV
abbrev cW:=my 2 4 3
abbrev hU:=k aE aG
abbrev hV:=Z 1 0 1 (V (U cW)) (V (D 1 cW hU))
abbrev aU:=f aF aS
abbrev hW:=mz 5 6 1
abbrev hX:=b hW hW
abbrev cX:=b (mz 3 5 3) (my 3 5 5)
abbrev eM:=a cX aH
abbrev cY:=d eM eM
abbrev hY:=d (l (Z 9 1 0 (V (U hV)) (V (U (c aU aU)))) (b hX hX)) (b cY cY)
lemma s1:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma s2:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma s3:M 2 2 1 0 0 0 2 1 24 0 0:=R rfl
lemma s4:M 2 2 1 0 0 0 2 1 24 0 1:=R rfl
lemma s5:M 2 2 1 0 0 0 2 1 26 0 0:=R rfl
lemma s6:M 2 2 1 0 0 0 2 1 26 0 1:=R rfl
lemma s7:M 2 2 1 0 0 0 2 1 28 0 0:=R rfl
lemma s8:M 2 2 1 0 0 0 2 1 28 0 1:=R rfl
lemma s9:M 3 1 2 0 0 3 0 1 30 0 0:=Q rfl
lemma tA:M 3 1 2 0 0 3 0 1 30 1 0:=Q rfl
lemma tB:M 2 1 2 0 0 2 0 1 33 0 0:=Q rfl
lemma tC:M 2 1 2 0 0 2 0 1 33 1 0:=Q rfl
lemma tD:M 3 2 1 0 0 0 3 1 35 0 0:=R rfl
lemma tE:M 3 2 1 0 0 0 3 1 35 0 1:=R rfl
lemma tF:M 2 2 1 0 0 0 2 1 38 0 0:=R rfl
lemma tG:M 2 2 1 0 0 0 2 1 38 0 1:=R rfl
lemma tH:M 2 1 2 0 0 2 0 1 40 0 0:=Q rfl
lemma tI:M 2 1 2 0 0 2 0 1 40 1 0:=Q rfl
lemma tJ:M 3 2 1 0 0 0 3 1 42 0 0:=R rfl
lemma tK:M 3 2 1 0 0 0 3 1 42 0 1:=R rfl
abbrev cZ:=k aE aT
abbrev bE:=b (mz 3 6 3) (my 3 6 6)
abbrev hZ:=a cZ bE
abbrev aL:=a aH aH
abbrev c0:=b (mz 3 7 3) (my 3 7 7)
abbrev h0:=a aT c0
abbrev h1:=a h0 aL
abbrev h2:=d h1 h1
abbrev h3:=my 2 11 2
abbrev h4:=my 2 6 0
abbrev eN:=c h4 h4
abbrev aM:=mz 2 9 1
abbrev bX:=a eJ aS
abbrev h5:=d bX bX
abbrev h6:=f aM h5
abbrev eO:=f aM bX
abbrev h7:=f aM eO
abbrev h8:=d bX h5
abbrev c1:=d bU bU
abbrev h9:=f aR c1
abbrev c2:=f aR bV
abbrev iA:=l (d h9 h9) (i c2 (f aR (f aR (f aR (d bU c1)))))
abbrev bF:=k aB aT
abbrev c3:=i bF bF
abbrev eP:=i aG aG
abbrev bG:=mr 2 6
abbrev aY:=D 2 bG (E 1 bG bG)
abbrev eQ:=i aU aU
abbrev iB:=mz 6 6 1
abbrev iC:=b iB iB
abbrev iD:=H 3 (i bV (d c2 c2)) (i (H 3 c3 (F 3 eP aY)) (l eQ iC))
abbrev iE:=m iD iD
lemma tP:M 2 1 2 0 0 2 0 1 45 0 0:=Q rfl
lemma tQ:M 2 1 2 0 0 2 0 1 45 1 0:=Q rfl
lemma tR:M 2 1 2 0 0 2 0 1 47 0 0:=Q rfl
lemma tS:M 2 1 2 0 0 2 0 1 47 1 0:=Q rfl
lemma tT:M 2 1 2 0 0 2 0 1 49 0 0:=Q rfl
lemma tU:M 2 1 2 0 0 2 0 1 49 1 0:=Q rfl
lemma tV:M 2 2 1 0 0 0 2 1 51 0 0:=R rfl
lemma tW:M 2 2 1 0 0 0 2 1 51 0 1:=R rfl
lemma tX:M 2 1 2 0 0 2 0 1 53 0 0:=Q rfl
lemma tY:M 2 1 2 0 0 2 0 1 53 1 0:=Q rfl
abbrev bY:=Z 2 0 0 (U (V (U a5))) aI
abbrev iF:=a bY bY
lemma tZ:M 1 4 2 0 2 0 2 1 55 0 0:=P rfl
lemma t0:M 2 1 2 0 0 2 0 1 56 0 0:=Q rfl
lemma t1:M 2 1 2 0 0 2 0 1 56 1 0:=Q rfl
lemma t2:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma t3:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
lemma t4:M 3 1 2 0 0 3 0 1 60 0 0:=Q rfl
lemma t5:M 3 1 2 0 0 3 0 1 60 1 0:=Q rfl
lemma t6:M 2 2 1 0 0 0 2 1 63 0 0:=R rfl
lemma t7:M 2 2 1 0 0 0 2 1 63 0 1:=R rfl
lemma t8:M 3 1 2 0 0 3 0 1 65 0 0:=Q rfl
lemma t9:M 3 1 2 0 0 3 0 1 65 1 0:=Q rfl
abbrev iG:=Z 2 0 0 (U (V (U a5))) aP
abbrev iH:=a iG iG
lemma uA:M 2 1 2 0 0 2 0 1 68 0 0:=Q rfl
lemma uB:M 2 1 2 0 0 2 0 1 68 1 0:=Q rfl
lemma uC:M 2 1 2 0 0 2 0 1 70 0 0:=Q rfl
lemma uD:M 2 1 2 0 0 2 0 1 70 1 0:=Q rfl
lemma uE:M 2 1 2 0 0 2 0 1 72 0 0:=Q rfl
lemma uF:M 2 1 2 0 0 2 0 1 72 1 0:=Q rfl
lemma uG:M 2 2 1 0 0 0 2 1 74 0 0:=R rfl
lemma uH:M 2 2 1 0 0 0 2 1 74 0 1:=R rfl
lemma uI:M 2 1 2 0 0 2 0 1 76 0 0:=Q rfl
lemma uJ:M 2 1 2 0 0 2 0 1 76 1 0:=Q rfl
lemma uK:M 1 4 2 0 2 0 2 1 78 0 0:=P rfl
lemma uL:M 2 1 2 0 0 2 0 1 79 0 0:=Q rfl
lemma uM:M 2 1 2 0 0 2 0 1 79 1 0:=Q rfl
lemma uN:M 2 1 2 0 0 2 0 1 81 0 0:=Q rfl
lemma uO:M 2 1 2 0 0 2 0 1 81 1 0:=Q rfl
lemma uP:M 3 1 2 0 0 3 0 1 83 0 0:=Q rfl
lemma uQ:M 3 1 2 0 0 3 0 1 83 1 0:=Q rfl
lemma uR:M 2 2 1 0 0 0 2 1 86 0 0:=R rfl
lemma uS:M 2 2 1 0 0 0 2 1 86 0 1:=R rfl
lemma uT:M 3 1 2 0 0 3 0 1 88 0 0:=Q rfl
lemma uU:M 3 1 2 0 0 3 0 1 88 1 0:=Q rfl
abbrev iI:=my 2 46 28
abbrev bZ:=c aR aR
abbrev iJ:=p (c bG bA) aD
abbrev iK:=h bZ iJ
abbrev iL:=my 4 23 9
abbrev iM:=d iK (b iL iL)
abbrev iN:=my 5 46 18
abbrev eR:=p aK aD
abbrev eS:=mz 2 12 1
abbrev aV:=c eS eS
abbrev iO:=a eR aV
abbrev iP:=b (mz 3 8 3) (my 3 8 8)
abbrev iQ:=a aG iP
abbrev c4:=h cR cR
abbrev b0:=b (mz 3 12 3) (my 3 12 12)
abbrev b1:=d aS aS
abbrev iR:=my 4 6 2
abbrev iS:=my 4 11 0
abbrev c5:=k aB aJ
abbrev aZ:=k aB c5
abbrev iT:=a cY (l eE (d aZ aZ))
abbrev eT:=a a6 aP
abbrev iU:=p bY aD
abbrev eU:=a (O 1 aK eT) iU
abbrev c6:=p aK aK
abbrev b2:=mz 2 10 1
abbrev iV:=my 2 10 5
abbrev eV:=c b2 iV
abbrev c7:=Y 5 0 0 c6 (U eV)
abbrev iW:=d c6 c7
abbrev iX:=my 2 6 4
abbrev c8:=p hJ aP
abbrev eW:=D 1 iX c8
abbrev eX:=mz 3 6 1
abbrev bH:=a aG aG
abbrev b3:=a bH bH
abbrev iY:=h iW (d (a eW (b eX eX)) b3)
abbrev iZ:=my 5 6 1
abbrev i0:=mz 3 4 1
abbrev i1:=d (l a6 (b i0 i0)) bH
abbrev eY:=i aQ aQ
abbrev i2:=mz 3 7 1
abbrev i3:=a eY (b i2 i2)
abbrev i4:=d i3 i3
abbrev a7:=a aT aT
abbrev i5:=a aJ a7
abbrev i6:=my 2 6 6
abbrev bI:=f i6 aH
abbrev i7:=a bR bI
abbrev i8:=a i7 i7
abbrev c9:=O 0 aD aD
abbrev eZ:=a (O 1 bZ iJ) (a bZ c9)
abbrev i9:=D 2 eZ (E 1 eZ eZ)
abbrev jA:=mz 6 11 3
abbrev a8:=i aJ aJ
abbrev jB:=i aO a8
abbrev jC:=m (m (a (a c7 (f (my 2 12 11) i5)) i8) i9) (d i9 (a h2 (a (b jA jA) (a jB jB))))
lemma u0:M 3 1 3 0 1 4 0 1 0 44 0:=Q rfl
lemma u1:M 3 1 3 0 0 4 1 1 0 45 0:=Q rfl
lemma u2:M 3 1 3 0 1 4 0 1 0 46 0:=Q rfl
lemma u3:M 3 1 3 0 0 4 1 1 0 47 0:=Q rfl
lemma u4:M 3 1 3 0 1 4 0 1 0 48 0:=Q rfl
lemma u5:M 3 1 3 0 0 4 1 1 0 49 0:=Q rfl
lemma u6:M 3 1 3 0 1 4 0 1 0 50 0:=Q rfl
lemma u7:M 3 1 3 0 1 4 0 1 0 51 0:=Q rfl
lemma u8:M 3 1 3 0 0 4 1 1 0 52 0:=Q rfl
lemma u9:M 3 1 3 0 1 4 0 1 0 53 0:=Q rfl
lemma vA:M 3 1 3 0 0 4 1 1 0 54 0:=Q rfl
lemma vB:M 3 1 3 0 1 4 0 1 0 55 0:=Q rfl
lemma vC:M 3 1 3 0 0 4 1 1 0 56 0:=Q rfl
lemma vD:M 3 1 3 0 1 4 0 1 0 57 0:=Q rfl
lemma vE:M 3 1 3 0 0 4 1 1 0 58 0:=Q rfl
lemma vF:M 3 1 3 0 1 4 0 1 0 59 0:=Q rfl
lemma vG:M 3 1 3 0 0 4 1 1 0 60 0:=Q rfl
lemma vH:M 3 1 3 0 1 4 0 1 0 61 0:=Q rfl
lemma vI:M 3 1 3 0 1 4 0 1 0 62 0:=Q rfl
lemma vJ:M 3 1 3 0 0 4 1 1 0 63 0:=Q rfl
lemma vK:M 3 1 3 0 1 4 0 1 0 64 0:=Q rfl
lemma vL:M 3 1 3 0 0 4 1 1 0 65 0:=Q rfl
lemma vM:M 3 1 3 0 1 4 0 1 0 66 0:=Q rfl
lemma vN:M 3 1 3 0 0 4 1 1 0 67 0:=Q rfl
lemma vO:M 3 1 3 0 1 4 0 1 0 68 0:=Q rfl
lemma vP:M 3 1 3 0 0 4 1 1 0 69 0:=Q rfl
lemma vQ:M 3 1 3 0 1 4 0 1 0 70 0:=Q rfl
lemma vR:M 3 1 3 0 0 4 1 1 0 71 0:=Q rfl
lemma vS:M 3 1 3 0 1 4 0 1 0 72 0:=Q rfl
lemma vT:M 3 1 3 0 1 4 0 1 0 73 0:=Q rfl
lemma vU:M 3 1 3 0 0 4 1 1 0 74 0:=Q rfl
lemma vV:M 3 1 3 0 1 4 0 1 0 75 0:=Q rfl
lemma vW:M 3 1 3 0 0 4 1 1 0 76 0:=Q rfl
lemma vX:M 3 1 3 0 1 4 0 1 0 77 0:=Q rfl
lemma vY:M 3 1 3 0 0 4 1 1 0 78 0:=Q rfl
lemma vZ:M 3 1 3 0 0 4 1 1 0 79 0:=Q rfl
lemma v0:M 3 1 3 0 0 4 1 1 0 80 0:=Q rfl
lemma v1:M 1 2 3 0 2 0 0 1 0 81 0:=P rfl
abbrev e0:=my 2 3 2
lemma v3:M 3 1 3 0 1 4 0 1 0 83 0:=Q rfl
lemma v4:M 3 1 3 0 0 4 1 1 0 84 0:=Q rfl
lemma v5:M 3 1 3 0 1 4 0 1 0 85 0:=Q rfl
lemma v6:M 3 1 3 0 1 4 0 1 0 86 0:=Q rfl
lemma v7:M 3 1 3 0 1 4 0 1 0 87 0:=Q rfl
lemma v8:M 3 1 3 0 0 4 1 1 0 88 0:=Q rfl
abbrev e1:=my 2 45 27
abbrev b4:=O 0 a4 a4
abbrev aW:=mz 2 7 1
abbrev b5:=c aW aW
abbrev jD:=a b4 b5
abbrev e2:=a (a jD jD) iO
abbrev jE:=f e1 (f e1 e2)
abbrev e3:=mz 3 9 1
abbrev b6:=my 3 9 3
abbrev jF:=b e3 b6
abbrev b7:=my 2 12 6
abbrev jG:=c eS b7
abbrev dA:=k aE aJ
abbrev e4:=mz 3 3 3
abbrev dB:=X 0 0 0 (V e4) e4
abbrev aC:=l aA a7
abbrev jH:=my 6 45 23
abbrev jI:=b (m (a (a jF (c (my 2 12 9) jG)) (b (mz 3 24 1) (my 3 24 8))) (n (a (a dA bH) (a dB a7)) (n (k aB aC) c4))) (b jH jH)
abbrev dC:=Z 1 0 0 (V (U aQ)) (V (U aQ))
abbrev jJ:=mz 4 11 2
abbrev jK:=O 1 bZ (p eT aD)
abbrev jL:=n (a (a (i (c bT cK) dC) (i eY eY)) (b jJ jJ)) (E 1 jK jK)
abbrev jM:=b (mz 3 11 3) (my 3 11 11)
abbrev jN:=a (k aE aC) jM
abbrev jO:=mz 2 22 1
abbrev e5:=mz 2 8 1
abbrev dD:=c e5 e5
abbrev jP:=a (a aQ dD) c9
abbrev jQ:=c (n jN (n eM c4)) (f (my 2 45 26) (a (c jO jO) jP))
abbrev jR:=my 6 22 8
abbrev jS:=c b7 b7
abbrev dE:=a bU jS
abbrev dF:=my 2 45 33
abbrev jT:=p eR eR
abbrev jU:=b (a (b jR jR) (d dE (d dE dE))) (f dF (f dF (f dF (f dF (a jT (a iU c9))))))
abbrev jV:=my 2 22 11
abbrev e6:=my 3 45 15
abbrev jW:=b (mz 5 6 5) (my 5 6 6)
abbrev jX:=h iW (Z 4 1 0 (d eW aZ) (V (Z 6 0 0 (V (U aX)) (V jW))))
abbrev e7:=mz 4 6 2
abbrev dG:=k aE bF
abbrev jY:=h (b (mz 4 11 3) c2) (a (B 1 e7 (D 1 (my 2 6 5) dG)) (c aZ bB))
abbrev jZ:=my 3 45 27
abbrev j0:=a aC aC
abbrev e8:=l aA j0
abbrev j1:=f jZ (c jZ (a e8 (a iQ aL)))
abbrev e9:=n jN (n h0 c4)
abbrev j2:=my 2 11 3
abbrev j3:=my 2 23 8
abbrev j4:=a (a (c j2 j2) (a aS eN)) (c j3 j3)
abbrev j5:=a aU aU
abbrev j6:=b (mz 3 12 1) (my 3 12 4)
abbrev j7:=X 6 0 0 (V cM) cM
abbrev j8:=f j4 (a (a j5 j6) (a (a j7 (a dC dC)) j6))
abbrev j9:=my 2 45 18
abbrev kA:=d e2 e2
abbrev kB:=my 12 45 18
abbrev kC:=my 3 4 3
abbrev b8:=D 2 aE (E 1 aE aE)
abbrev fA:=E 3 kC (r kC (G 3 aB b8))
abbrev dH:=f (mz 2 6 2) aH
abbrev kD:=c dH dH
abbrev kE:=a dH dH
abbrev kF:=c kE kE
abbrev kG:=D 9 jE (A 6 (a (k fA kD) kF) (A 6 kF (A 6 kD (Z 4 3 3 (V (U fA)) (V (U fA))))))
abbrev wP:=I 30 (I 10 (I 6 (I 3 (g (j (J 1 (e (e (e u0 (e u1 (e u2 u3))) (e (e u4 u5) (e u6 (e u7 (e u8 (e u9 vA)))))) (e (e vB (e vC (e vD vE))) (e (e vF vG) (e vH (e vI (e vJ (e vK vL))))))) (J 1 (e (e vM (e vN (e vO vP))) (e (e vQ vR) (e vS (e vT (e vU (e vV vW)))))) (e (J 1 (e vX vY) (J 1 vZ (J 1 v0 (g (I 1 v1 (N (ml 2 3 1 1 1 0))) (N e0))))) (e (e v3 v4) (e v5 (e v6 (e v7 v8))))))) (N (V (U (my 3 45 38))))) (N (V jE))) (N (V (U jI)))) (N (V (U (d (E 3 jL jQ) jU))))) (N (V (U (C 6 (C 4 (b (my 5 45 18) (c (f (mz 2 45 1) (a (c jV jV) dE)) (c e6 (b e6 e6)))) (n (B 1 jX jX) (E 1 jY jY))) (m jI (c jQ j1))))))) (N (U (V (U (F 21 (b (d (C 6 (m (a jT jP) e9) (m e9 e9)) (f j4 (d j8 j8))) (d (f (c j9 j9) (f e1 (d kA kA))) (b kB kB))) (C 18 (d (c jL j1) jU) (C 9 kG kG)))))))
lemma Bo:M 91 89 4 98 25 0 2981 1 0 0 0:=J 50 (I 24 (I 13 (J 5 (I 3 (I 2 (I 1 (e (g (j rX (j rY (g rZ (N (V (my 2 11 6)))))) r1) (e (g r2 (N hD)) (e (g r3 (N (U aI))) (e (g r4 (N (U aI))) (j (g r5 (N (V cL))) (N (U (V (U eC))))))))) (J 1 (e (j (e (e r6 r7) (N a4)) (N (V (U hF)))) (N (V bR))) (N (V (f (a hG aO) (a hH hH)))))) (j (J 2 (e (e (g (e r8 r9) (g (e sA sB) (e sC sD))) (N (U (V (U aD))))) (N (V (U hI)))) (N (V (U (H 2 eE (C 1 cR cR)))))) (N (V (U (d hL hL)))))) (J 1 (e (e (K 2 (g (g (j sE sF) (e sG sH)) (g (j sI sJ) (g (j sK sL) (e sM sN)))) (N (U (V (U (n eF (h a6 a6))))))) (N (U (V cT)))) (N (U (V (U hO))))) (N (U (V (U (d (c (f (mr 2 11) bV) cT) hO))))))) (I 2 (I 3 (g (e (e (g (j (g sP (N (V eI))) (N (V eJ))) (N (mz 4 4 3))) (e (g sR (N (U aI))) (e (g sS (N (U aI))) (j (g sT (N (V cL))) (N (U (V (U eC)))))))) (e (g sU (N hD)) (e (g sV (N (U aI))) (e (g sW (N (U aI))) (j (g sX (N (V cL))) (N (U (V (U eC))))))))) (N (V (a hQ hQ)))) (N (V (U (r (my 6 22 16) (a (H 3 (f bC (b hR (d bD bD))) hT) (l eK eL))))))) (N (V (U (F 1 hY hY)))))) (K 12 (e (e (e (J 1 (g (g (g (j s1 s2) (j s3 s4)) (g (j s5 s6) (g (j s7 s8) (e s9 tA)))) (g (g (e tB tC) (j tD tE)) (g (j tF tG) (g (e tH tI) (j tJ tK))))) (N (U (V (U (a hZ aL)))))) (N (U (V (U h2))))) (N (U (V (U (f (a (c h3 h3) (a bD eN)) (a (i h6 h6) (l h7 (Z 9 0 0 (V (U aM)) (V (f aM (f aM h8)))))))))))) (N (U (V (U (d iA iA)))))) (N (V (U (F 6 iE iE)))))) (K 12 (J 6 (J 4 (J 2 (e (g (g (e (g (g (e tP tQ) (e tR tS)) (g (e tT tU) (g (j tV tW) (e tX tY)))) (N (U (V (U iF))))) (g (g tZ (e (g (e t0 t1) (e t2 t3)) (N (U (V (U aI)))))) (e (g (e t4 t5) (g (j t6 t7) (e t8 t9))) (N (U (V (U iH))))))) (g (e (g (g (e uA uB) (e uC uD)) (g (e uE uF) (g (j uG uH) (e uI uJ)))) (N (U (V (U iF))))) (g (g uK (e (g (e uL uM) (e uN uO)) (N (U (V (U aI)))))) (e (g (e uP uQ) (g (j uR uS) (e uT uU))) (N (U (V (U iH)))))))) (N (U (V iI)))) (N (U (V (U (h iM iM)))))) (N (U (V (U (C 4 (b iN iN) (m (D 1 iI (a iK iO)) (h (n iQ c4) (a hZ b0))))))))) (N (U (V (U (H 3 (m (d (a (a b1 (b iR iR)) (b iS iS)) iT) (d (D 2 eU (E 1 eU eU)) iT)) (F 1 (C 1 iY iY) (i (i (F 1 (b iZ iZ) i1) cY) (i i4 i4))))))))) (N (U (V (U (C 6 jC jC))))))) wP
lemma wQ:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma wR:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
lemma wS:M 2 2 1 0 0 0 2 0 2 0 0:=R rfl
lemma wT:M 2 2 1 0 0 0 2 0 2 0 1:=R rfl
lemma wU:M 2 2 1 0 0 0 2 0 4 0 0:=R rfl
lemma wV:M 2 2 1 0 0 0 2 0 4 0 1:=R rfl
lemma wW:M 2 2 1 0 0 0 2 0 6 0 0:=R rfl
lemma wX:M 2 2 1 0 0 0 2 0 6 0 1:=R rfl
lemma wY:M 3 1 2 0 0 3 0 0 8 0 0:=Q rfl
lemma wZ:M 3 1 2 0 0 3 0 0 8 1 0:=Q rfl
lemma w0:M 2 2 1 0 0 0 2 0 11 0 0:=R rfl
lemma w1:M 2 2 1 0 0 0 2 0 11 0 1:=R rfl
lemma w2:M 2 2 1 0 0 0 2 0 13 0 0:=R rfl
lemma w3:M 2 2 1 0 0 0 2 0 13 0 1:=R rfl
lemma w4:M 2 1 2 0 0 2 0 0 15 0 0:=Q rfl
lemma w5:M 2 1 2 0 0 2 0 0 15 1 0:=Q rfl
lemma w6:M 2 2 1 0 0 0 2 0 17 0 0:=R rfl
lemma w7:M 2 2 1 0 0 0 2 0 17 0 1:=R rfl
lemma w8:M 2 2 1 0 0 0 2 0 19 0 0:=R rfl
lemma w9:M 2 2 1 0 0 0 2 0 19 0 1:=R rfl
lemma xA:M 2 2 1 0 0 0 2 0 21 0 0:=R rfl
lemma xB:M 2 2 1 0 0 0 2 0 21 0 1:=R rfl
lemma xC:M 2 1 2 0 0 2 0 0 23 0 0:=Q rfl
lemma xD:M 2 1 2 0 0 2 0 0 23 1 0:=Q rfl
lemma xE:M 2 2 1 0 0 0 2 0 25 0 0:=R rfl
lemma xF:M 2 2 1 0 0 0 2 0 25 0 1:=R rfl
lemma xG:M 2 2 1 0 0 0 2 0 27 0 0:=R rfl
lemma xH:M 2 2 1 0 0 0 2 0 27 0 1:=R rfl
lemma xI:M 2 1 2 0 0 2 0 0 29 0 0:=Q rfl
lemma xJ:M 2 1 2 0 0 2 0 0 29 1 0:=Q rfl
lemma xK:M 2 1 2 0 0 2 0 0 31 0 0:=Q rfl
lemma xL:M 2 1 2 0 0 2 0 0 31 1 0:=Q rfl
lemma xM:M 3 2 1 0 0 0 3 0 33 0 0:=R rfl
lemma xN:M 3 2 1 0 0 0 3 0 33 0 1:=R rfl
lemma xO:M 2 2 1 0 0 0 2 0 36 0 0:=R rfl
lemma xP:M 2 2 1 0 0 0 2 0 36 0 1:=R rfl
lemma xQ:M 2 2 1 0 0 0 2 0 38 0 0:=R rfl
lemma xR:M 2 2 1 0 0 0 2 0 38 0 1:=R rfl
lemma xS:M 2 1 2 0 0 2 0 0 40 0 0:=Q rfl
lemma xT:M 2 1 2 0 0 2 0 0 40 1 0:=Q rfl
lemma xU:M 2 2 1 0 0 0 2 0 42 0 0:=R rfl
lemma xV:M 2 2 1 0 0 0 2 0 42 0 1:=R rfl
lemma xW:M 2 2 1 0 0 0 2 0 44 0 0:=R rfl
lemma xX:M 2 2 1 0 0 0 2 0 44 0 1:=R rfl
lemma xY:M 2 2 1 0 0 0 2 0 46 0 0:=R rfl
lemma xZ:M 2 2 1 0 0 0 2 0 46 0 1:=R rfl
lemma x0:M 2 1 2 0 0 2 0 0 48 0 0:=Q rfl
lemma x1:M 2 1 2 0 0 2 0 0 48 1 0:=Q rfl
lemma x2:M 2 2 1 0 0 0 2 0 50 0 0:=R rfl
lemma x3:M 2 2 1 0 0 0 2 0 50 0 1:=R rfl
lemma x4:M 2 2 1 0 0 0 2 0 52 0 0:=R rfl
lemma x5:M 2 2 1 0 0 0 2 0 52 0 1:=R rfl
lemma x6:M 2 1 2 0 0 2 0 0 54 0 0:=Q rfl
lemma x7:M 2 1 2 0 0 2 0 0 54 1 0:=Q rfl
lemma x8:M 2 1 2 0 0 2 0 0 56 0 0:=Q rfl
lemma x9:M 2 1 2 0 0 2 0 0 56 1 0:=Q rfl
lemma yA:M 3 2 1 0 0 0 3 0 58 0 0:=R rfl
lemma yB:M 3 2 1 0 0 0 3 0 58 0 1:=R rfl
lemma yC:M 2 2 1 0 0 0 2 0 61 0 0:=R rfl
lemma yD:M 2 2 1 0 0 0 2 0 61 0 1:=R rfl
lemma yE:M 2 2 1 0 0 0 2 0 63 0 0:=R rfl
lemma yF:M 2 2 1 0 0 0 2 0 63 0 1:=R rfl
lemma yG:M 2 1 2 0 0 2 0 0 65 0 0:=Q rfl
lemma yH:M 2 1 2 0 0 2 0 0 65 1 0:=Q rfl
lemma yI:M 2 2 1 0 0 0 2 0 67 0 0:=R rfl
lemma yJ:M 2 2 1 0 0 0 2 0 67 0 1:=R rfl
lemma yK:M 2 2 1 0 0 0 2 0 69 0 0:=R rfl
lemma yL:M 2 2 1 0 0 0 2 0 69 0 1:=R rfl
lemma yM:M 2 2 1 0 0 0 2 0 71 0 0:=R rfl
lemma yN:M 2 2 1 0 0 0 2 0 71 0 1:=R rfl
lemma yO:M 2 1 2 0 0 2 0 0 73 0 0:=Q rfl
lemma yP:M 2 1 2 0 0 2 0 0 73 1 0:=Q rfl
lemma yQ:M 2 2 1 0 0 0 2 0 75 0 0:=R rfl
lemma yR:M 2 2 1 0 0 0 2 0 75 0 1:=R rfl
lemma yS:M 2 2 1 0 0 0 2 0 77 0 0:=R rfl
lemma yT:M 2 2 1 0 0 0 2 0 77 0 1:=R rfl
lemma yU:M 2 2 1 0 0 0 2 0 79 0 0:=R rfl
lemma yV:M 2 2 1 0 0 0 2 0 79 0 1:=R rfl
lemma yW:M 2 2 1 0 0 0 2 0 81 0 0:=R rfl
lemma yX:M 2 2 1 0 0 0 2 0 81 0 1:=R rfl
lemma yY:M 3 1 2 0 0 3 0 0 83 0 0:=Q rfl
lemma yZ:M 3 1 2 0 0 3 0 0 83 1 0:=Q rfl
lemma y0:M 2 2 1 0 0 0 2 0 86 0 0:=R rfl
lemma y1:M 2 2 1 0 0 0 2 0 86 0 1:=R rfl
lemma y2:M 2 2 1 0 0 0 2 0 88 0 0:=R rfl
lemma y3:M 2 2 1 0 0 0 2 0 88 0 1:=R rfl
lemma y4:M 2 1 2 0 0 2 0 0 90 0 0:=Q rfl
lemma y5:M 2 1 2 0 0 2 0 0 90 1 0:=Q rfl
lemma y6:M 2 2 1 0 0 0 2 0 92 0 0:=R rfl
lemma y7:M 2 2 1 0 0 0 2 0 92 0 1:=R rfl
lemma y8:M 2 2 1 0 0 0 2 0 94 0 0:=R rfl
lemma y9:M 2 2 1 0 0 0 2 0 94 0 1:=R rfl
lemma zA:M 2 2 1 0 0 0 2 0 96 0 0:=R rfl
lemma zB:M 2 2 1 0 0 0 2 0 96 0 1:=R rfl
lemma zC:M 2 1 2 0 0 2 0 0 98 0 0:=Q rfl
lemma zD:M 2 1 2 0 0 2 0 0 98 1 0:=Q rfl
abbrev kH:=h dG dG
abbrev dI:=h aL (h bE (k aE aH))
abbrev kI:=h (a kH (a cX a7)) dI
abbrev fB:=l aA aL
abbrev aN:=mz 2 13 1
abbrev b9:=p (a b4 dD) (c aN aN)
abbrev bJ:=a aV (O 0 aD (p a4 aK))
abbrev bK:=O 1 aV (O 1 aD (p cS aK))
abbrev kJ:=mz 4 12 2
abbrev fC:=b kJ kJ
abbrev cA:=mr 2 7
abbrev kK:=q (a b9 bJ) (h (E 1 bK bK) (h fC (h (b e7 e7) (f cA c0))))
abbrev fD:=a eQ eQ
abbrev kL:=f aF aU
abbrev dJ:=Z 5 0 0 (V (U aF)) (V kL)
abbrev dK:=k aF dJ
abbrev kM:=my 2 14 14
abbrev kN:=f kM (f (mz 2 14 2) fB)
abbrev fE:=p c8 b5
abbrev kO:=a (O 1 aV fE) bJ
abbrev kP:=mz 4 12 1
abbrev cB:=b kP kP
abbrev bL:=a aA eJ
abbrev kQ:=f aW bL
abbrev dL:=f aW kQ
abbrev kR:=my 2 10 0
abbrev kS:=my 2 5 0
abbrev kT:=c kS kS
abbrev kU:=a (c kR kR) (a kT (a aS kT))
abbrev dM:=c kU bJ
abbrev kV:=a (h cB (a (D 1 iX eW) dL)) dM
abbrev kW:=my 3 4 1
abbrev fF:=h kV (a (h cB (a (i hU (b kW kW)) dL)) dM)
abbrev kX:=my 2 50 8
abbrev kY:=my 2 25 5
abbrev kZ:=c kY kY
abbrev k0:=a kZ kU
abbrev k1:=f aE aP
abbrev dN:=l aA cX
abbrev k2:=a (h k1 k1) dN
abbrev fG:=a bR bR
abbrev k3:=a fG fG
abbrev k4:=my 5 12 3
abbrev k5:=d fG (b k4 k4)
abbrev fH:=i k5 k5
abbrev fI:=k aB aH
abbrev dO:=k aB fI
abbrev cC:=k aB dO
abbrev fJ:=a cC cC
abbrev fK:=a fJ fJ
abbrev dP:=G 3 aB (H 3 aA b8)
abbrev k6:=o aG dP
abbrev k7:=m (a fH fH) (m (d fK fK) (m fK (q (my 2 36 30) (a (a k6 cC) (a aZ aL)))))
abbrev k8:=F 3 k7 k7
abbrev k9:=my 18 100 38
abbrev a0:=k eG aQ
abbrev lA:=mz 4 4 1
abbrev lB:=b lA lA
abbrev lC:=mz 4 5 1
abbrev fL:=h (a (h cB (a (k a0 lB) dL)) dM) (a (h cB (h a8 (k a0 (b lC lC)))) dM)
abbrev lD:=my 2 50 6
abbrev lE:=c cA aW
abbrev lF:=c (mz 2 14 1) (my 2 14 7)
abbrev lG:=i c5 c5
abbrev lH:=a lG lG
abbrev cD:=my 3 5 2
abbrev lI:=b (mr 3 5) cD
abbrev fM:=my 2 10 10
abbrev dQ:=f fM aC
abbrev lJ:=h lH (l lI (f fM dQ))
abbrev lK:=mz 10 12 3
abbrev fN:=c bG aX
abbrev fO:=my 3 6 2
abbrev lL:=f aW dL
abbrev lM:=h (C 1 lJ lJ) (h (b lK lK) (i (i (f fN (b fO fO)) dK) (i lL lL)))
abbrev lN:=mz 10 12 5
abbrev lO:=mr 2 10
abbrev lP:=mr 2 5
abbrev dR:=c lP aF
abbrev lQ:=C 1 dR dR
abbrev dS:=i aS b1
abbrev fP:=k aF dS
abbrev lR:=l aU (f (my 2 22 22) (f (mz 2 22 2) e8))
abbrev fQ:=mz 2 25 1
abbrev a1:=a hK bL
abbrev fR:=a jS a1
abbrev fS:=d fR fR
abbrev lS:=f fQ fS
abbrev lT:=c bD bD
abbrev bM:=d a1 a1
abbrev lU:=f aN bM
abbrev lV:=O 1 aD lE
abbrev lW:=h aV lV
abbrev lX:=a (k aF (a dJ dJ)) kN
abbrev cE:=a bK bJ
abbrev lY:=E 1 cE cE
abbrev lZ:=k aB bH
abbrev dT:=b (mz 3 13 3) (my 3 13 13)
abbrev l0:=a (a dA lZ) dT
abbrev l1:=b (mz 3 25 3) (my 3 25 25)
abbrev l2:=a (h b0 (k aE aL)) l1
abbrev l3:=my 5 100 38
abbrev l4:=c (mz 2 24 1) (my 2 24 12)
abbrev l5:=my 6 50 20
abbrev l6:=my 8 25 10
abbrev l7:=d bJ (b l6 l6)
abbrev dU:=my 2 25 15
abbrev l8:=d dN dN
abbrev l9:=my 10 25 10
abbrev mA:=d (d (n aV (O 2 aD (E 1 cA cA))) (f dU (a (l (f aX a8) l8) (b (my 6 13 13) (mz 6 13 6))))) (b l9 l9)
abbrev mB:=C 4 (d (d (O 1 l4 (a (p fN aO) lF)) (b l5 l5)) (a l7 l7)) (n mA mA)
abbrev mC:=my 4 100 40
abbrev cF:=O 1 aV (a c8 b5)
abbrev mD:=a cF (c fQ fQ)
abbrev mE:=a (a dG bE) dT
abbrev mF:=my 9 100 40
abbrev mG:=my 19 100 40
abbrev mH:=Z 1 0 0 (U (V bS)) eV
abbrev mI:=c (mz 2 26 1) (my 2 26 13)
abbrev mJ:=f cW aJ
abbrev mK:=my 4 100 41
abbrev mL:=mz 4 6 1
abbrev fT:=b mL mL
abbrev mM:=my 2 25 20
abbrev fU:=E 2 (h (D 2 (p (a mH mH) mI) (h (O 1 aV (p eT b5)) bK)) (h k3 (h (f b7 b0) (a (f bG bB) (a mJ mJ))))) (E 2 mK (B 2 mK (h (a (h cB (h fT (f cA kQ))) (f mM (c mM b9))) kV)))
abbrev fV:=C 10 fU (C 5 fU fU)
abbrev mN:=Z 1 0 0 (U (V bS)) hF
abbrev mO:=my 2 12 1
abbrev dV:=a (c mO mO) a1
abbrev dW:=my 3 15 5
abbrev bN:=a j5 (b (mz 3 15 1) dW)
abbrev fW:=f dV bN
abbrev dX:=a fW fW
abbrev mP:=a i5 dT
abbrev fX:=a dV kZ
abbrev dY:=h c9 lV
abbrev mQ:=p cS aP
abbrev fY:=O 1 aV (a mQ dD)
abbrev mR:=b (mz 6 20 3) (my 6 20 10)
abbrev cG:=c b2 b2
abbrev fZ:=O 0 cG cG
abbrev mS:=my 10 25 7
abbrev dZ:=mz 6 9 3
abbrev f0:=b dZ dZ
abbrev mT:=n (F 3 (b (my 12 20 10) (mz 12 20 6)) (m mR (d (a (o aT aY) (k aB cC)) (d fZ fZ)))) (C 2 (b mS mS) (d (C 1 fY fY) (a (b (my 6 12 12) (mz 6 12 6)) (l a8 f0))))
abbrev Aa:=B 65 (C 5 (A 5 mB mB) (d (d (C 5 (b mC mC) (m (h mD mD) (h (h mE mE) l2))) (b mF mF)) (b mG mG))) (C 35 (C 15 fV fV) (C 20 fV (B 10 (A 5 (C 2 (d (q (a (a (p aO aO) (a mN mN)) mI) (h (n b3 k2) (h b0 (a bW (a bF bF))))) dX) (C 2 dX (d (h cF cF) (a mP mP)))) (C 2 (m (c fX fX) (m (p b9 b9) (h (C 1 dY dY) (h fC (a (k bT (Z 4 0 0 (V (U bQ)) (V (b (mz 3 4 3) (my 3 4 4))))) (b (my 4 8 8) (mz 4 8 4))))))) (d (E 2 fX (h dY fY)) (b (mz 6 50 3) (my 6 50 25))))) (A 5 mT mT))))
abbrev Ab:=K 80 (J 35 (K 12 (J 9 (J 10 (J 6 (g (g (g (g (g (e wQ wR) (j wS wT)) (g (j wU wV) (g (j wW wX) (e wY wZ)))) (g (g (j w0 w1) (g (j w2 w3) (e w4 w5))) (g (j w6 w7) (g (j w8 w9) (g (j xA xB) (e xC xD)))))) (g (g (g (j xE xF) (j xG xH)) (g (e xI xJ) (g (e xK xL) (j xM xN)))) (g (g (j xO xP) (g (j xQ xR) (e xS xT))) (g (j xU xV) (g (j xW xX) (g (j xY xZ) (e x0 x1))))))) (g (g (g (g (j x2 x3) (j x4 x5)) (g (e x6 x7) (g (e x8 x9) (j yA yB)))) (g (g (j yC yD) (g (j yE yF) (e yG yH))) (g (j yI yJ) (g (j yK yL) (g (j yM yN) (e yO yP)))))) (g (g (g (j yQ yR) (j yS yT)) (g (j yU yV) (g (j yW yX) (e yY yZ)))) (g (g (j y0 y1) (g (j y2 y3) (e y4 y5))) (g (j y6 y7) (g (j y8 y9) (g (j zA zB) (e zC zD)))))))) (N (U (V (U (o (d kI (a (a b3 b3) (a (a aZ aZ) fB))) kK)))))) (N (U (V (U (A 5 (d (q (h bK bK) kI) (a (a fD fD) (a (a dK dK) kN))) (m (E 1 kO kO) kK))))))) (N (U (V (U (C 5 (C 2 fF fF) (m fF (q (a (c kX kX) k0) (h (D 2 (my 2 50 42) (n (a aC (a cX aC)) (n aL k2))) (h k3 (a (a (c c8 aO) bI) (f kM fB)))))))))))) (N (U (V (U (A 6 k8 k8)))))) (N (U (V (U (C 26 (B 9 k9 (B 9 k9 (C 5 (C 2 fL fL) (m fL (q (a k0 (c lD lD)) (h (D 2 (my 2 50 43) (h dI dI)) (h i8 (h (a bI bI) (c (p lE b5) lF))))))))) (C 15 (A 5 (r lM lM) (b (a (A 5 (b lN lN) (i (D 5 b2 (D 4 lO (n lQ lQ))) (i fP fP))) (d lR lR)) (a (d lS lS) (a (i (i c3 c3) (l cO (i lT lT))) (d lU lU))))) (B 5 (A 5 (d (q (h lW lW) (h (a kH (a dB aC)) dI)) (a lX lX)) (m lY (D 2 cE lY))) (d (m (h cE cE) (h (h l0 l0) l2)) (b l3 l3)))))))))) (N (U (V (U Aa))))
abbrev mU:=a a7 a7
abbrev a2:=l aA mU
abbrev d0:=b (mz 3 10 3) (my 3 10 10)
abbrev mV:=d (h (n fJ (n cC (h dA dA))) (h a2 (a (k aE dO) d0))) (a (a a2 (a dO jM)) (a a2 (a lZ b0)))
abbrev mW:=my 6 74 14
abbrev mX:=l aJ fT
abbrev cH:=p aP aD
abbrev mY:=c cH cH
abbrev mZ:=d mY mY
abbrev m0:=d b4 b4
abbrev m1:=b (my 4 7 7) (mz 4 7 4)
abbrev m2:=a (l cP m0) m1
abbrev m3:=my 10 13 5
abbrev m4:=n (d (f (my 2 18 15) (a mX mX)) (a mZ mZ)) (i (D 2 (my 2 13 8) (C 1 m2 m2)) (b m3 m3))
abbrev m5:=my 2 9 0
abbrev m6:=a bX (c m5 m5)
abbrev m7:=my 2 18 0
abbrev bO:=c aM aM
abbrev a3:=p bO bO
abbrev f1:=mz 2 18 1
abbrev f2:=my 2 18 9
abbrev a9:=Y 9 0 0 a3 (U (c f1 f2))
abbrev m8:=my 2 18 18
abbrev f3:=f m8 a2
abbrev f4:=mz 6 38 3
abbrev m9:=h a3 (a (O 1 aI dR) cG)
abbrev nA:=my 7 37 7
abbrev nB:=d (D 2 (a a3 (a bO c6)) (E 1 m9 m9)) (b nA nA)
abbrev nC:=C 7 (C 4 (d mV (b mW mW)) (n m4 m4)) (C 4 (d mV (a (f (a m6 (c m7 m7)) (a a9 f3)) (b f4 (my 6 38 19)))) (n nB nB))
abbrev nD:=B 14 nC nC
abbrev d1:=k aB a7
abbrev d2:=c (my 3 9 5) d1
abbrev nE:=c d2 d2
abbrev nF:=i nE nE
abbrev nG:=my 6 13 10
abbrev d3:=i eP eP
abbrev nH:=q aX aY
abbrev f5:=o d3 (F 3 bE nH)
abbrev nI:=b (mz 5 5 4) dJ
abbrev f6:=my 3 5 4
abbrev nJ:=b f6 f6
abbrev nK:=c nJ nJ
abbrev nL:=l nI (i nK nK)
abbrev nM:=o (b nF nF) (c (r nG (r nG f5)) (c nL nL))
abbrev bP:=my 6 50 36
abbrev nN:=my 3 50 24
abbrev nO:=my 3 12 5
abbrev f7:=mz 5 13 1
abbrev nP:=a (f nO (f nO (b (my 3 12 11) (l aA d0)))) (b f7 (b f7 f7))
abbrev f8:=c nP nP
abbrev nQ:=m (o nM nM) (c (r bP (r bP (d (a (a (a dP bE) dT) l1) (b nN nN)))) (a f8 f8))
abbrev f9:=a dY b9
abbrev gA:=my 6 25 18
abbrev nR:=a d3 d3
abbrev nS:=c (r gA (r gA (r gA (o nR f5)))) f8
abbrev gB:=my 9 25 7
abbrev nT:=k (mz 3 3 2) (Z 3 0 0 (V (U aG)) (U (V (U aG))))
abbrev nU:=i nT nT
abbrev nV:=a nU nU
abbrev gC:=mz 5 7 2
abbrev nW:=b gC (b gC gC)
abbrev nX:=m (b gB (b gB gB)) (o (d nV nV) (i (i cU (b (my 5 6 5) dK)) (i nW nW)))
abbrev nY:=r nX nX
abbrev At:=F 21 (C 12 nQ (C 6 (E 3 (r bP (r bP (D 2 f9 (E 1 f9 f9)))) (r bP (r bP (a (o (a eL eL) (a hT (b eD hI))) (f (my 3 25 20) (b (mz 5 25 4) (a (k aF (k aF (f fM (f (mz 2 10 2) aC)))) (b (mz 5 13 5) (my 5 13 13))))))))) (o nS nS))) (C 12 nQ (A 6 nY nY))
abbrev nZ:=mz 9 12 3
abbrev n0:=my 3 13 4
abbrev n1:=my 2 4 1
abbrev d4:=f aN a1
abbrev n2:=d fS fS
abbrev gD:=b (C 2 (r (my 9 25 12) (o (b nZ nZ) (m (b n0 n0) f5))) (d (a (B 2 (my 4 12 4) (a (Z 0 0 2 (V (U (c n1 n1))) (V (Z 1 1 1 (V (U cP)) (V (U cP))))) fT)) (c d4 d4)) (b (mz 5 25 3) (f dU (f dU (f dU bJ)))))) (b (mz 18 25 9) (d fR (d n2 n2)))
abbrev gE:=c (mz 3 9 2) eO
abbrev n3:=d gE gE
abbrev n4:=i n3 n3
abbrev n5:=b dZ h8
abbrev gF:=c b6 (b b6 b6)
abbrev n6:=H 3 (Z 3 0 0 (V (U aG)) (V (U aG))) (r hR nH)
abbrev n7:=o n4 (F 3 n5 (q gF n6))
abbrev n8:=o n4 (F 3 n5 (m gE n6))
abbrev n9:=my 5 25 10
abbrev gG:=l (b cN cN) aA
abbrev oA:=b (mz 5 5 2) (Z 3 0 0 (V (U gG)) (V (k aQ j7)))
abbrev d5:=my 2 8 4
abbrev oB:=c (b (o nR (o d3 (i aY a8))) (f bN (c bN bN))) (c (b n9 n9) (b (mz 5 25 2) (a (i oA oA) (c (f (mz 2 15 1) (a bL (c d5 d5))) (c dW (b dW dW))))))
abbrev oC:=c (my 2 9 7) (p aI aK)
abbrev oD:=f d1 (c oC oC)
abbrev oE:=b oD oD
abbrev gH:=my 9 13 5
abbrev oF:=c eO gF
abbrev oG:=my 10 12 5
abbrev oH:=d a1 (d bM bM)
abbrev oI:=a a8 a8
abbrev oJ:=mz 4 7 1
abbrev oK:=a (i (E 1 cW a0) aJ) (b oJ oJ)
abbrev oL:=Z 3 0 0 (V (U aO)) (V (c aO bD))
abbrev oM:=b oL oL
abbrev oN:=F 5 gD (C 5 (a (Z 9 0 0 (V (U oE)) (V (U oE))) (b gH (b gH (b gH (k gF (i oF oF)))))) (B 5 (a (b oG oG) oH) (q (n (b oI oI) (E 1 oK oK)) (o (a oM oM) (r (mz 6 13 3) (H 3 (c cV cV) (Z 0 3 0 (V (U aY)) (V (b cQ dS)))))))))
abbrev d6:=my 50 148 69
abbrev oO:=b d6 (b d6 d6)
abbrev oP:=b oO oO
abbrev oQ:=mz 6 18 3
abbrev gI:=mz 6 37 3
abbrev oR:=b gI gI
abbrev oS:=a (o (b oQ oQ) (o f0 (i (q bA (q bA aY)) c3))) oR
abbrev gJ:=i eK eK
abbrev d7:=b e4 dB
abbrev oT:=Z 0 0 0 (U (V (U d7))) (V (U d7))
abbrev oU:=l hS (i oT oT)
abbrev gK:=mz 6 19 3
abbrev oV:=b gK gK
abbrev oW:=b gK oV
abbrev oX:=b bC bC
abbrev cI:=my 3 148 79
abbrev gL:=a d1 d1
abbrev oY:=q cI (q cI (q cI (q cI (E 3 cI (a (a (o a2 (a k6 aC)) (a (a dB aL) e8)) (a (a gL gL) (l aA (a a2 a2))))))))
abbrev gM:=my 13 148 69
abbrev oZ:=b gM (b gM gM)
abbrev gN:=my 25 148 69
abbrev o0:=b gN (b gN gN)
abbrev o1:=d (d (D 6 (B 9 (o oS oS) (o (A 6 (a (a (f (my 3 7 6) (k cD (k cD nI))) gJ) (a gJ gJ)) (a (o oU oU) oW)) (a (a (a (F 3 (c oX oX) cU) (b dZ f0)) oW) (b gI oR)))) (r oY oY)) (b oZ oZ)) (b o0 o0)
abbrev d8:=a (h a3 (O 1 bO (a (k eG b4) aK))) (a a3 (p cH cG))
abbrev o2:=C 1 d8 d8
abbrev gO:=C 2 d8 o2
abbrev gP:=k aF (i b1 b1)
abbrev o3:=b (mz 3 9 3) (my 3 9 9)
abbrev o4:=o (a iP aC) (o o3 (a b8 fI))
abbrev cJ:=a gL (b (mz 3 19 3) (my 3 19 19))
abbrev o5:=m (a (a gP gP) (b (mz 5 19 5) (my 5 19 19))) (d o4 cJ)
abbrev o6:=O 1 bO (a a0 aD)
abbrev o7:=f aR (d c1 c1)
abbrev d9:=h (h (a (a (l a0 bI) c7) a9) (h a9 (a (a (d a0 (Z 1 0 0 (U (V bS)) (V bS))) bI) c7))) (h (a a9 a9) (h a9 (a (c (p dR aK) eV) dQ)))
abbrev o8:=E 3 d9 d9
abbrev gQ:=D 6 d9 o8
abbrev eA:=C 18 (C 9 o8 gQ) (C 9 gQ gQ)
abbrev o9:=B 33 (A 11 (C 6 (m o2 gO) (m gO gO)) (A 5 (m o5 o5) (d (d (m (h (p (c (mr 2 9) aM) bO) o6) o4) (d cJ cJ)) (a (i o7 o7) (b (mz 11 19 11) (my 11 19 19)))))) eA
abbrev pA:=c eH hM
abbrev gR:=mz 3 21 1
abbrev gS:=mz 3 41 1
abbrev pB:=a (h a2 (a (a bW bE) aC)) (a mU (a (l aA c0) aL))
abbrev pC:=mz 3 17 1
abbrev pD:=a (b pC pC) (f (my 2 20 15) fZ)
abbrev pE:=d pD pD
abbrev pF:=f i6 dS
abbrev pG:=a pF pF
abbrev pH:=a i1 pG
abbrev pI:=k eI b1
abbrev pJ:=l hG (i pI pI)
abbrev gT:=A 4 (E 2 (q (my 3 74 25) (a (a (k b8 (a pA pA)) (c gR (b gR gR))) (c gS (b gS gS)))) (E 1 pB pB)) (B 4 (a pE pE) (n (h pH pH) (n (a (d cO bR) pG) (h pJ pJ))))
abbrev pK:=b (mz 3 18 3) (my 3 18 18)
abbrev pL:=f f2 pK
abbrev pM:=b pL pL
abbrev gU:=mz 4 9 2
abbrev pN:=c dQ dQ
abbrev gV:=h pM (a (c (h lB (f lP aU)) (b gU gU)) pN)
abbrev pO:=Z 0 0 3 (V (U aG)) (V (U b8))
abbrev pP:=A 4 (h gV gV) (o gV (o pM (a (E 3 gU (k pO (c bB bB))) pN)))
abbrev pQ:=C 21 (C 9 gT gT) (C 12 gT (E 6 pP pP))
abbrev gW:=my 26 148 69
abbrev pR:=my 2 19 5
abbrev pS:=my 2 37 9
abbrev pT:=my 2 74 14
abbrev gX:=q (a (a (a m6 (c pR pR)) (c pS pS)) (c pT pT)) d9
abbrev gY:=m gX gX
abbrev pU:=mz 4 9 1
abbrev pV:=k e0 (f d5 dD)
abbrev pW:=mz 3 19 1
abbrev pX:=b pW pW
abbrev pY:=my 2 74 58
abbrev pZ:=h (a (h (b (my 4 18 9) (mz 4 18 2)) (h (b pU pU) (a hV kL))) (f (my 2 37 29) (a (a pV pV) pX))) (D 1 pY (E 1 pY d8))
abbrev p0:=C 7 gY (C 4 gX (C 2 pZ pZ))
abbrev p1:=B 13 gW p0
abbrev p2:=B 39 gW (B 39 gW pQ)
abbrev gZ:=h a3 o6
abbrev p3:=my 4 37 10
abbrev p4:=d gZ (b p3 p3)
abbrev p5:=my 7 37 10
abbrev p6:=C 2 (C 1 p4 p4) (d (C 2 (a a3 (a cH c6)) (C 1 gZ gZ)) (b p5 p5))
abbrev p7:=my 9 50 10
abbrev p8:=my 12 19 7
abbrev p9:=my 5 13 5
abbrev qA:=l aS (b (mz 5 7 5) (my 5 7 7))
abbrev qB:=F 2 (b p8 p8) (i (d (C 1 fE fE) (b p9 p9)) (i (f iV d0) (i qA qA)))
abbrev qC:=h l4 (O 1 jG (p fN (c e5 d5)))
abbrev qD:=a bN bN
abbrev g0:=f dV (f dV fW)
abbrev qE:=my 6 10 0
abbrev eB:=d a1 bM
abbrev qF:=a (k cH (d aC (b qE qE))) (f aN (f aN (f aN eB)))
abbrev qG:=c gG gG
abbrev qH:=h lH (a (C 1 eF lI) (i qG qG))
abbrev qI:=C 1 qH qH
abbrev qJ:=C 2 qF qI
abbrev qK:=n qJ qJ
abbrev qL:=my 6 50 15
abbrev qM:=B 10 (F 7 (F 4 p6 p6) (C 4 (d (d (h (E 1 cF cF) (h fC (a (k bT (c bY bY)) m1))) (b (my 5 50 20) (mz 5 50 2))) (b p7 p7)) (n qB qB))) (F 5 (C 4 (d (d (E 1 (my 2 50 35) qC) (d qD qD)) (a g0 g0)) qK) (C 4 (d (f qC (b qL qL)) (d dX dX)) qK))
abbrev g1:=A 25 qM qM
abbrev qN:=mz 7 18 2
abbrev g2:=d (f m8 f3) (b qN qN)
abbrev qO:=mr 2 13
abbrev qP:=a (i (d (E 1 qO qO) bM) (d eB eB)) (l bM (l a1 (Z 13 0 0 (V (U aN)) (V (f aN (f aN oH))))))
abbrev qQ:=a (a dN aC) j0
abbrev qR:=d qQ qQ
abbrev qS:=mz 9 18 1
abbrev qT:=a aA eN
abbrev qU:=c qT qT
abbrev qV:=l cZ (b (mz 5 10 1) (my 5 10 2))
abbrev qW:=C 2 (d qR qR) (n (d f3 (b qS qS)) (F 2 (i (k aF (k aF fP)) (d qU qU)) (C 1 qV qV)))
abbrev qX:=D 1 (my 2 19 10) (a (a a6 aK) bZ)
abbrev qY:=my 3 37 30
abbrev qZ:=b qY qY
abbrev q0:=b (my 6 9 2) (l (b eX fO) iC)
abbrev q1:=c b6 jF
abbrev g3:=mz 6 6 2
abbrev q2:=b g3 g3
abbrev q3:=h (f (h (f f2 (c f1 f1)) qX) (c qZ qZ)) (h (a q0 q0) (h (c q1 q1) (i (G 1 dC (b (mr 4 4) (f eI aT))) (X 24 0 0 (V g3) q2))))
abbrev q4:=my 4 6 3
abbrev q5:=mz 6 10 3
abbrev g4:=mz 7 9 3
abbrev q6:=b g4 (b g4 g4)
abbrev g5:=my 5 7 3
abbrev q7:=c aH aH
abbrev q8:=b (mz 6 9 5) (f aM (f aM h7))
abbrev g6:=mz 7 19 3
abbrev q9:=C 4 (C 2 q3 q3) (C 1 (r (my 6 74 38) (a (a (a (i aY (b q4 q4)) (b q5 q5)) oV) (b f4 f4))) (a (h (a q6 q6) (a (k (D 1 (my 2 7 5) (p cS eF)) (Z 9 0 0 (V (U fI)) (V (b g5 (b g5 g5))))) (f (my 3 10 5) (f aC (c aC aC))))) (a (f (my 3 18 11) (a (k bC (i q7 q7)) q8)) (b g6 (b g6 g6)))))
abbrev rA:=l aO l8
abbrev rB:=my 8 9 3
abbrev rC:=my 9 25 8
abbrev rD:=a a6 aD
abbrev rE:=my 8 9 4
abbrev rF:=my 10 25 8
abbrev rG:=F 2 (d (o (i rA rA) (i (q (my 2 9 6) (o m0 (G 2 bT (C 1 a0 a0)))) (b rB rB))) (b rC rC)) (d (n (f b7 (b (my 8 12 12) (mz 8 12 8))) (i (D 2 (my 2 9 5) (C 1 rD rD)) (b rE rE))) (b rF rF))
abbrev rH:=my 6 12 1
abbrev rI:=l aZ q2
abbrev rJ:=d bL (d bL bL)
abbrev rK:=my 9 12 2
abbrev g7:=b cD cD
abbrev rL:=mz 5 7 1
abbrev g8:=d d4 d4
abbrev rM:=a (a (a (D 1 e0 a6) bB) (b e3 e3)) pX
abbrev rN:=C 1 rM rM
abbrev rO:=f (my 3 9 7) (b (my 5 9 5) gP)
abbrev rP:=c aJ aJ
abbrev g9:=mz 4 11 1
abbrev rQ:=C 4 (B 4 (my 12 37 16) (C 2 rN rN)) (m (h (a rO rO) (f qX (a (i rP rP) (b g9 (b g9 g9))))) (q (my 3 37 29) (o (b (mz 6 18 4) (d a3 a9)) (o q8 (q (my 3 10 8) (H 3 (c g7 g7) (f dP (a d7 d7))))))))
abbrev hA:=my 9 12 5
abbrev rR:=b hA (b hA hA)
abbrev rS:=b f6 c5
abbrev rT:=o (i (i (G 3 aH (Z 6 0 3 (V (U aH)) (V (Z 3 0 3 (V (U bF)) (V (Z 3 0 3 (V (U aT)) (V pO))))))) (d d2 d2)) rR) (F 3 rR (d (a cU (i rS rS)) (b (my 5 12 9) (a dS jW))))
abbrev rU:=my 3 74 58
abbrev hB:=my 7 37 8
abbrev rV:=b hB (b hB hB)
abbrev rW:=C 13 (C 6 gY gY) p0
abbrev Bn:=B 150 (B 75 g1 (A 50 (B 16 (C 4 (C 4 (h (a g2 g2) (h g2 (d (f (p (c lO b2) cG) (b (my 4 20 10) (mz 4 20 2))) mR))) (n qP qP)) (n qW qW)) (C 8 q9 q9)) (B 31 (F 9 (F 5 rG rG) (F 4 (F 2 (d (d (o b3 (a dP c0)) (a (b rH rH) eB)) qF) (C 2 g0 qI)) (F 1 (F 3 fH (m (a rI rI) (a (i (G 3 aB aY) rJ) (k aW (k aW (Z 7 0 0 (V (U aW)) (V rJ))))))) (i (F 1 (b rK rK) (d (l (i mQ g7) (b rL rL)) fD)) (i (f aN g8) (d g8 g8)))))) (C 15 (A 8 rQ rQ) (m (A 6 rT rT) (d (q rU (q rU (c (h (n (a dO d0) (n o3 (h cZ cZ))) (h pK (a (k aE bH) aL))) (a cJ cJ)))) (a rV rV))))))) (B 100 (B 25 rW (B 25 d6 rW)) (B 50 g1 g1))
lemma Bp:M 100 148 44 967 880 0 6422 0 0 0 0:=K 627 (K 42 (J 146 Ab (N (U (V (U (B 90 (F 28 nD nD) (F 48 At (F 20 (C 18 (A 5 gD gD) (C 6 (A 6 (r n7 n7) (r n8 n8)) (o oB oB))) (F 10 oN oN))))))))) (N (V (U (C 42 (b oP oP) (B 21 o1 o1)))))) (N (V (U (C 275 (C 143 (E 99 (B 55 o9 o9) (B 66 eA (B 33 eA eA))) (B 78 (B 26 pQ (B 13 p1 p1)) (B 39 p2 p2))) Bn))))


theorem first0 : Masked.Aug Masked.firstMask 91 89 4 98 25 0 2981 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Bo

theorem second1 : Masked.Aug Masked.secondMask 100 148 44 967 880 0 6422 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Bp

end CriticalTensor.GapTransfers.SeedsUpper42X64

/- # Upper unit start at deficit 42 and shift 64 -/

namespace CriticalTensor.GapTransfers

theorem upper_42_64 : Spans 148 191 336 14113 := by
  refine upper_cyclic29 (d:=42) (x:=64) (y:=107)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper42X64.second1
  exact upper_head29 (N:=91) (B:=89) (h:=4) (R:=98) (g:=25)
    (t:=16) (r:=39) (G:=3079) (p:=20) (X:=44) 20 6 47
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper42X64.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper46X58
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
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g
abbrev a:=@B 0
abbrev b:=@A 0
abbrev c:=@I 0
abbrev d:=@J 0
abbrev e:=@D 0
abbrev f:=@C 0
abbrev g:=@E 0
abbrev h:=@F 0
abbrev i:=@K 0
abbrev j:=@G 0
abbrev k:=@A 1
abbrev l:=@H 0
abbrev m:=@A 3
abbrev n:=@E 3
abbrev o:=@L 0
abbrev p:=@C 3
abbrev q:=@A 2

lemma r3:M 3 1 3 0 0 4 0 1 0 0 0:=Q rfl
lemma r4:M 3 1 3 0 0 4 0 1 0 1 0:=Q rfl
lemma r5:M 3 1 3 0 1 4 0 1 0 2 0:=Q rfl
lemma r6:M 3 1 3 0 1 4 0 1 0 3 0:=Q rfl
lemma r7:M 3 1 3 0 1 4 0 1 0 4 0:=Q rfl
lemma r8:M 3 1 3 0 1 4 0 1 0 5 0:=Q rfl
lemma r9:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma sA:M 3 1 3 0 1 4 0 1 0 7 0:=Q rfl
lemma sB:M 3 1 3 0 1 4 0 1 0 8 0:=Q rfl
lemma sC:M 3 1 3 0 0 4 1 1 0 9 0:=Q rfl
lemma sD:M 1 4 3 0 4 0 0 1 0 10 0:=P rfl
abbrev gG:=mz 3 4 2
abbrev gH:=a gG gG
lemma sE:M 1 2 3 0 2 0 0 1 0 14 0:=P rfl
abbrev gI:=my 2 3 1
abbrev gJ:=e gI gI
lemma sF:M 3 1 3 0 1 4 0 1 0 16 0:=Q rfl
lemma sG:M 3 1 3 0 1 4 0 1 0 17 0:=Q rfl
lemma sH:M 3 1 3 0 1 4 0 1 0 18 0:=Q rfl
lemma sI:M 3 1 3 0 1 4 0 1 0 19 0:=Q rfl
lemma sJ:M 3 1 3 0 1 4 0 1 0 20 0:=Q rfl
lemma sK:M 3 1 3 0 1 4 0 1 0 21 0:=Q rfl
lemma sL:M 3 1 3 0 1 4 0 1 0 22 0:=Q rfl
lemma sM:M 3 1 3 0 1 4 0 1 0 23 0:=Q rfl
lemma sN:M 3 1 3 0 0 4 1 1 0 24 0:=Q rfl
lemma sO:M 3 1 3 0 1 4 0 1 0 25 0:=Q rfl
lemma sP:M 3 1 3 0 0 4 1 1 0 26 0:=Q rfl
lemma sQ:M 3 1 3 0 1 4 0 1 0 27 0:=Q rfl
lemma sR:M 3 1 3 0 1 4 0 1 0 28 0:=Q rfl
lemma sS:M 3 1 3 0 1 4 0 1 0 29 0:=Q rfl
lemma sT:M 3 1 3 0 1 4 0 1 0 30 0:=Q rfl
lemma sU:M 3 1 3 0 1 4 0 1 0 31 0:=Q rfl
lemma sV:M 3 1 3 0 1 4 0 1 0 32 0:=Q rfl
lemma sW:M 3 1 3 0 1 4 0 1 0 33 0:=Q rfl
lemma sX:M 3 1 3 0 1 4 0 1 0 34 0:=Q rfl
lemma sY:M 3 1 3 0 1 4 0 1 0 35 0:=Q rfl
lemma sZ:M 3 1 3 0 1 4 0 1 0 36 0:=Q rfl
lemma s0:M 3 1 3 0 1 4 0 1 0 37 0:=Q rfl
lemma s1:M 3 1 3 0 0 4 1 1 0 38 0:=Q rfl
lemma s2:M 3 1 3 0 1 4 0 1 0 39 0:=Q rfl
lemma s3:M 3 1 3 0 1 4 0 1 0 40 0:=Q rfl
lemma s4:M 3 1 3 0 1 4 0 1 0 41 0:=Q rfl
lemma s5:M 3 1 3 0 1 4 0 1 0 42 0:=Q rfl
lemma s6:M 3 1 3 0 0 4 1 1 0 43 0:=Q rfl
lemma s7:M 3 1 3 0 1 4 0 1 0 44 0:=Q rfl
lemma s8:M 3 1 3 0 1 4 0 1 0 45 0:=Q rfl
lemma s9:M 3 1 3 0 1 4 0 1 0 46 0:=Q rfl
lemma tA:M 3 1 3 0 1 4 0 1 0 47 0:=Q rfl
lemma tB:M 3 1 3 0 1 4 0 1 0 48 0:=Q rfl
lemma tC:M 3 1 3 0 1 4 0 1 0 49 0:=Q rfl
lemma tD:M 3 1 3 0 1 4 0 1 0 50 0:=Q rfl
lemma tE:M 3 1 3 0 1 4 0 1 0 51 0:=Q rfl
lemma tF:M 3 1 3 0 1 4 0 1 0 52 0:=Q rfl
lemma tG:M 3 1 3 0 1 4 0 1 0 53 0:=Q rfl
lemma tH:M 3 1 3 0 1 4 0 1 0 54 0:=Q rfl
lemma tI:M 3 1 3 0 1 4 0 1 0 55 0:=Q rfl
lemma tJ:M 3 1 3 0 1 4 0 1 0 56 0:=Q rfl
lemma tK:M 3 1 3 0 0 4 1 1 0 57 0:=Q rfl
abbrev tL:=d (d s2 (d s3 (d s4 (d s5 s6)))) (d s7 (d s8 (d s9 (d tA (d tB (d tC (d tD (d tE (d tF (d tG (d tH (d tI (d tJ tK)))))))))))))
abbrev tM:=d (d (d r3 (d r4 (d r5 (d r6 (d r7 (d r8 (d r9 (d sA (d sB sC))))))))) (d (c sD (N (V gH))) (d (c sE (N gJ)) (d sF (d sG (d sH (d sI (d sJ (d sK (d sL (d sM (d sN (d sO sP))))))))))))) (d (d sQ (d sR (d sS (d sT (d sU (d sV (d sW (d sX (d sY (d sZ (d s0 s1))))))))))) tL)
lemma tN:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma tO:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
lemma tP:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma tQ:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
lemma tR:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma tS:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev aI:=my 2 6 3
abbrev aT:=mz 2 6 1
abbrev bG:=e aT aT
abbrev gK:=g aI bG
abbrev b7:=e gK gK
abbrev dH:=j b7 b7
abbrev dI:=my 3 15 10
abbrev aB:=mz 2 3 1
abbrev aD:=mr 2 3
abbrev a3:=E 2 aD (D 1 aD aD)
abbrev b8:=F 3 aB a3
abbrev dJ:=F 3 aB b8
abbrev dK:=F 3 aB dJ
abbrev gL:=F 3 aB dK
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev bH:=j aC aC
abbrev aJ:=b bH bH
abbrev dL:=my 3 15 5
abbrev dM:=e dL (a dL dL)
abbrev bI:=mz 3 3 3
abbrev dN:=my 3 5 0
abbrev gM:=Z 3 0 0 (V (U (Z 0 0 0 (U (V (U bI))) (e dN (a dN dN))))) (V b7)
abbrev bJ:=my 2 4 2
abbrev dO:=e bJ bJ
abbrev a4:=b aC dO
abbrev b9:=my 2 8 4
abbrev gN:=e b9 b9
abbrev aP:=b a4 gN
abbrev bK:=f aP aP
lemma tU:M 2 2 1 0 0 0 2 1 9 0 0:=R rfl
lemma tV:M 2 2 1 0 0 0 2 1 9 0 1:=R rfl
lemma tW:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma tX:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma tY:M 2 2 1 0 0 0 2 1 13 0 0:=R rfl
lemma tZ:M 2 2 1 0 0 0 2 1 13 0 1:=R rfl
lemma t0:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma t1:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
lemma t2:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma t3:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
lemma t4:M 2 2 1 0 0 0 2 1 19 0 0:=R rfl
lemma t5:M 2 2 1 0 0 0 2 1 19 0 1:=R rfl
abbrev dP:=my 2 12 6
abbrev dQ:=mz 4 6 1
abbrev gO:=my 2 3 0
abbrev gP:=b aC (e gO gO)
abbrev gQ:=a dQ (e gP gP)
abbrev bL:=a (mz 3 7 3) (my 3 7 7)
abbrev gR:=f a4 a4
abbrev dR:=f a4 gR
abbrev dS:=my 3 6 5
abbrev gS:=a dS dS
abbrev gT:=e gS gS
abbrev gU:=j gT gT
abbrev bM:=my 2 14 7
abbrev a5:=b (e bM bM) aP
abbrev dT:=f a5 a5
abbrev gV:=f a5 dT
abbrev dU:=a (mz 6 29 3) gV
lemma uA:M 1 3 3 0 4 1 0 1 21 0 0:=P rfl
lemma uB:M 1 3 3 0 4 1 0 1 22 0 0:=P rfl
lemma uC:M 1 3 3 0 4 1 0 1 23 0 0:=P rfl
lemma uD:M 1 3 3 0 4 1 0 1 24 0 0:=P rfl
lemma uE:M 1 3 3 0 4 1 0 1 25 0 0:=P rfl
lemma uF:M 1 3 3 0 4 1 0 1 26 0 0:=P rfl
lemma uG:M 1 3 3 0 4 1 0 1 27 0 0:=P rfl
lemma uH:M 1 3 3 0 4 0 1 1 28 0 0:=P rfl
lemma uI:M 1 3 3 0 4 1 0 1 29 0 0:=P rfl
lemma uJ:M 1 3 3 0 4 1 0 1 30 0 0:=P rfl
lemma uK:M 1 3 3 0 4 1 0 1 31 0 0:=P rfl
lemma uL:M 1 3 3 0 4 0 1 1 32 0 0:=P rfl
lemma uM:M 1 3 3 0 4 1 0 1 33 0 0:=P rfl
lemma uN:M 1 3 3 0 4 1 0 1 34 0 0:=P rfl
lemma uO:M 1 3 3 0 4 1 0 1 35 0 0:=P rfl
lemma uP:M 1 3 3 0 4 1 0 1 36 0 0:=P rfl
lemma uQ:M 1 3 3 0 4 1 0 1 37 0 0:=P rfl
lemma uR:M 1 3 3 0 4 1 0 1 38 0 0:=P rfl
lemma uS:M 1 3 3 0 4 1 0 1 39 0 0:=P rfl
lemma uT:M 1 3 3 0 4 0 1 1 40 0 0:=P rfl
lemma uU:M 1 3 3 0 4 1 0 1 41 0 0:=P rfl
lemma uV:M 1 3 3 0 4 0 1 1 42 0 0:=P rfl
abbrev gW:=my 3 22 16
abbrev aK:=mz 2 9 1
abbrev dV:=mz 2 2 2
abbrev aU:=X 0 0 0 dV (V dV)
abbrev aV:=h aU aC
abbrev aW:=b dO aV
abbrev gX:=g aK aW
abbrev aA:=mz 2 7 1
abbrev dW:=Z 7 0 0 (V (U aA)) (V dR)
abbrev gY:=h aA (h aA dW)
abbrev gZ:=j (e gX gX) (a (my 7 9 6) gY)
abbrev a6:=Z 2 1 0 (V (U aD)) (V aC)
abbrev dX:=mz 3 9 2
abbrev dY:=a dX dX
abbrev cA:=e (my 3 9 6) dY
abbrev dZ:=my 3 11 3
abbrev g0:=e (Z 3 1 0 (U (V (U a6))) cA) (e dZ (a dZ dZ))
abbrev g1:=my 3 11 5
abbrev g2:=mz 4 8 3
abbrev g3:=my 3 7 3
abbrev g4:=n aT dK
abbrev g5:=n aT g4
abbrev g6:=F 3 aT (Z 3 0 3 (V (U aI)) (V g5))
abbrev d0:=mz 9 11 2
abbrev g7:=b (n g1 (G 3 (a (my 4 8 6) (a g2 g2)) (F 3 g3 (Z 9 0 3 (V (U g3)) (V (B 3 (my 6 7 6) g6)))))) (a d0 (a d0 d0))
abbrev u0:=J 5 (d (d (c (c uA (c uB (c uC (c uD (c uE (c uF (c uG uH))))))) (c (c uI (c uJ (c uK uL))) (c uM (c uN (c uO (c uP (c uQ (c uR (c uS (c uT (c uU uV))))))))))) (N (U (V (a gW gW))))) (N (U (V (U (b gZ gZ)))))) (N (U (V (U (p (k g0 g0) g7)))))
abbrev d1:=my 7 11 3
abbrev g8:=a d1 (a d1 d1)
abbrev g9:=my 3 15 6
abbrev cB:=mz 3 3 2
abbrev a7:=mz 3 9 1
abbrev aQ:=Z 3 0 0 (V (U aB)) (V aC)
abbrev d2:=mz 3 13 1
abbrev hA:=Z 3 0 0 (U (V (U aQ))) (e d2 (a d2 d2))
abbrev hB:=m (j g8 g8) (f (n g9 (n g9 (b (Z 0 0 3 (U (V (U cB))) (B 3 (my 3 5 4) dJ)) (e a7 (a a7 a7))))) (f hA hA))
lemma u2:M 1 3 3 0 4 1 0 1 43 0 0:=P rfl
lemma u3:M 1 3 3 0 4 1 0 1 44 0 0:=P rfl
lemma u4:M 1 3 3 0 4 1 0 1 45 0 0:=P rfl
lemma u5:M 1 3 3 0 4 1 0 1 46 0 0:=P rfl
lemma u6:M 1 3 3 0 4 0 1 1 47 0 0:=P rfl
lemma u7:M 1 3 3 0 4 1 0 1 48 0 0:=P rfl
lemma u8:M 1 3 3 0 4 1 0 1 49 0 0:=P rfl
lemma u9:M 1 3 3 0 4 1 0 1 50 0 0:=P rfl
lemma vA:M 1 3 3 0 4 1 0 1 51 0 0:=P rfl
lemma vB:M 1 3 3 0 4 1 0 1 52 0 0:=P rfl
lemma vC:M 1 3 3 0 4 1 0 1 53 0 0:=P rfl
lemma vD:M 1 3 3 0 4 1 0 1 54 0 0:=P rfl
lemma vE:M 1 3 3 0 4 1 0 1 55 0 0:=P rfl
lemma vF:M 1 3 3 0 4 1 0 1 56 0 0:=P rfl
lemma vG:M 1 3 3 0 4 1 0 1 57 0 0:=P rfl
lemma vH:M 1 3 3 0 4 1 0 1 58 0 0:=P rfl
lemma vI:M 1 3 3 0 4 1 0 1 59 0 0:=P rfl
lemma vJ:M 1 3 3 0 4 0 1 1 60 0 0:=P rfl
lemma vK:M 1 3 3 0 4 1 0 1 61 0 0:=P rfl
lemma vL:M 1 3 3 0 4 1 0 1 62 0 0:=P rfl
lemma vM:M 1 3 3 0 4 1 0 1 63 0 0:=P rfl
lemma vN:M 1 3 3 0 4 1 0 1 64 0 0:=P rfl
lemma vO:M 1 3 3 0 4 1 0 1 65 0 0:=P rfl
lemma vP:M 1 3 3 0 4 1 0 1 66 0 0:=P rfl
lemma vQ:M 1 3 3 0 4 1 0 1 67 0 0:=P rfl
lemma vR:M 1 3 3 0 4 0 1 1 68 0 0:=P rfl
lemma vS:M 2 1 2 0 0 2 0 1 69 0 0:=Q rfl
lemma vT:M 2 1 2 0 0 2 0 1 69 1 0:=Q rfl
abbrev hC:=my 2 3 2
lemma vU:M 1 3 3 0 4 1 0 1 71 0 0:=P rfl
lemma vV:M 1 3 3 0 4 1 0 1 72 0 0:=P rfl
lemma vW:M 1 3 3 0 4 1 0 1 73 0 0:=P rfl
lemma vX:M 1 3 3 0 4 1 0 1 74 0 0:=P rfl
lemma vY:M 1 3 3 0 4 1 0 1 75 0 0:=P rfl
lemma vZ:M 1 3 3 0 4 1 0 1 76 0 0:=P rfl
lemma v0:M 1 3 3 0 4 1 0 1 77 0 0:=P rfl
lemma v1:M 1 3 3 0 4 1 0 1 78 0 0:=P rfl
lemma v2:M 1 3 3 0 4 1 0 1 79 0 0:=P rfl
lemma v3:M 1 3 3 0 4 1 0 1 80 0 0:=P rfl
lemma v4:M 1 3 3 0 4 1 0 1 81 0 0:=P rfl
lemma v5:M 1 3 3 0 4 1 0 1 82 0 0:=P rfl
lemma v6:M 1 3 3 0 4 1 0 1 83 0 0:=P rfl
lemma v7:M 1 3 3 0 4 1 0 1 84 0 0:=P rfl
lemma v8:M 1 3 3 0 4 0 1 1 85 0 0:=P rfl
abbrev v9:=c vU (c vV (c vW (c vX (c vY (c vZ (c v0 (c v1 (c v2 (c v3 (c v4 (c v5 (c v6 (c v7 v8)))))))))))))
abbrev wA:=c (c (c u2 (c u3 (c u4 (c u5 u6)))) (c u7 (c u8 (c u9 (c vA (c vB (c vC (c vD (c vE (c vF (c vG (c vH (c vI vJ))))))))))))) (c (c vK (c vL (c vM (c vN (c vO (c vP (c vQ vR))))))) (c (d (i (d vS vT) (N (U (V (U dV))))) (N (U hC))) v9))
abbrev hD:=mz 3 3 1
abbrev cC:=a hD hD
abbrev hE:=Z 6 0 0 (V (U cC)) (V (U cC))
abbrev hF:=Z 6 0 0 (U (V (U cC))) (b hE hE)
abbrev d3:=mz 3 23 2
abbrev hG:=mz 4 21 2
abbrev aX:=mr 2 4
abbrev bN:=mz 2 4 1
abbrev bO:=e bN bJ
abbrev hH:=g aX bO
abbrev hI:=Z 2 0 0 aU (U aU)
abbrev bP:=f hI hI
abbrev hJ:=o hH (b bP bP)
abbrev hK:=q (a hG hG) (k hJ hJ)
abbrev d4:=mz 2 10 1
abbrev cD:=my 2 10 5
abbrev d5:=e d4 cD
abbrev hL:=mz 3 11 1
abbrev d6:=my 2 22 11
abbrev d7:=mz 2 22 1
abbrev hM:=g d6 (e d7 d7)
abbrev hN:=B 1 (my 3 43 30) (b (b (g (mr 2 10) d5) (a hL hL)) hM)
abbrev hO:=e cD cD
abbrev hP:=b aV (e aI aI)
abbrev hQ:=b hO hP
abbrev hR:=f hQ hQ
abbrev hS:=p (D 1 hN hN) (m (a (mz 9 21 5) (g (mz 2 21 1) (f hR hR))) g7)
abbrev d8:=mz 3 21 2
abbrev hT:=e d8 (a d8 d8)
abbrev hU:=a (mz 3 5 3) (my 3 5 5)
abbrev aL:=o aC bH
abbrev d9:=b hU aL
abbrev eA:=a (mz 3 4 3) (my 3 4 4)
abbrev cE:=L 3 aC a3
abbrev eB:=L 3 aC cE
abbrev hV:=Z 6 0 0 (U (V (U cC))) (e dX dY)
abbrev eC:=my 7 43 13
abbrev wL:=I 17 (I 11 (I 3 (I 3 tM (d (J 3 (d (d (i (c (i tN tO) (c (i tP tQ) (i tR tS))) (N (U (V (U aI))))) (N (U (V (U b7))))) (N (V (U dH)))) (N (V (U (e (B 3 dI (b gL aJ)) dM))))) (N (V (U (b (b gM gM) (a (mz 6 15 3) (f aP bK)))))))) (d (J 3 (d (d (i (c (i tU tV) (c (i tW tX) (c (i tY tZ) (c (i t0 t1) (c (i t2 t3) (i t4 t5)))))) (N (U (V (U dP))))) (N (U (V (U (b gQ gQ)))))) (N (U (V (U (j dH dH)))))) (N (V (U (j (B 3 (mz 7 12 5) (j (f gL bL) dR)) (j gU gU)))))) (N (V (U (f dU dU)))))) (J 6 u0 (N (V (U (p hB hB)))))) (J 8 (J 5 (J 4 (d wA (N (U (V (U (b (b hF hF) (e d3 (a d3 d3)))))))) (N (U (V (U (B 4 (my 8 43 27) (C 2 hK hK))))))) (N (U (V (U hS))))) (N (U (V (U (C 5 (f (m (g (my 3 21 14) (f hT hT)) (n (b d9 d9) (g (b (m eA eB) d9) (b hV hV)))) (a eC (a eC eC))) hS))))))
lemma wM:M 3 1 3 0 1 4 0 1 0 58 0:=Q rfl
lemma wN:M 3 1 3 0 1 4 0 1 0 59 0:=Q rfl
lemma wO:M 3 1 3 0 1 4 0 1 0 60 0:=Q rfl
lemma wP:M 3 1 3 0 1 4 0 1 0 61 0:=Q rfl
lemma wQ:M 3 1 3 0 1 4 0 1 0 62 0:=Q rfl
lemma wR:M 3 1 3 0 1 4 0 1 0 63 0:=Q rfl
lemma wS:M 3 1 3 0 1 4 0 1 0 64 0:=Q rfl
lemma wT:M 3 1 3 0 1 4 0 1 0 65 0:=Q rfl
lemma wU:M 3 1 3 0 1 4 0 1 0 66 0:=Q rfl
lemma wV:M 3 1 3 0 0 4 1 1 0 67 0:=Q rfl
lemma wW:M 1 3 3 0 3 0 0 1 0 68 0:=P rfl
abbrev hW:=a cB cB
lemma wX:M 3 1 3 0 1 4 0 1 0 71 0:=Q rfl
lemma wY:M 3 1 3 0 1 4 0 1 0 72 0:=Q rfl
lemma wZ:M 3 1 3 0 1 4 0 1 0 73 0:=Q rfl
lemma w0:M 3 1 3 0 1 4 0 1 0 74 0:=Q rfl
lemma w1:M 3 1 3 0 1 4 0 1 0 75 0:=Q rfl
lemma w2:M 3 1 3 0 1 4 0 1 0 76 0:=Q rfl
lemma w3:M 3 1 3 0 1 4 0 1 0 77 0:=Q rfl
lemma w4:M 3 1 3 0 1 4 0 1 0 78 0:=Q rfl
lemma w5:M 3 1 3 0 1 4 0 1 0 79 0:=Q rfl
lemma w6:M 3 1 3 0 1 4 0 1 0 80 0:=Q rfl
lemma w7:M 3 1 3 0 1 4 0 1 0 81 0:=Q rfl
lemma w8:M 3 1 3 0 1 4 0 1 0 82 0:=Q rfl
lemma w9:M 3 1 3 0 1 4 0 1 0 83 0:=Q rfl
lemma xA:M 3 1 3 0 1 4 0 1 0 84 0:=Q rfl
lemma xB:M 3 1 3 0 0 4 1 1 0 85 0:=Q rfl
abbrev xC:=d wX (d wY (d wZ (d w0 (d w1 (d w2 (d w3 (d w4 (d w5 (d w6 (d w7 (d w8 (d w9 (d xA xB)))))))))))))
lemma xD:M 3 1 3 0 1 4 0 1 0 86 0:=Q rfl
lemma xE:M 3 1 3 0 1 4 0 1 0 87 0:=Q rfl
lemma xF:M 3 1 3 0 1 4 0 1 0 88 0:=Q rfl
lemma xG:M 3 1 3 0 1 4 0 1 0 89 0:=Q rfl
lemma xH:M 3 1 3 0 1 4 0 1 0 90 0:=Q rfl
lemma xI:M 3 1 3 0 1 4 0 1 0 91 0:=Q rfl
lemma xJ:M 3 1 3 0 1 4 0 1 0 92 0:=Q rfl
lemma xK:M 3 1 3 0 1 4 0 1 0 93 0:=Q rfl
lemma xL:M 3 1 3 0 1 4 0 1 0 94 0:=Q rfl
lemma xM:M 3 1 3 0 1 4 0 1 0 95 0:=Q rfl
lemma xN:M 3 1 3 0 1 4 0 1 0 96 0:=Q rfl
lemma xO:M 3 1 3 0 1 4 0 1 0 97 0:=Q rfl
lemma xP:M 3 1 3 0 0 4 1 1 0 98 0:=Q rfl
lemma xQ:M 3 1 3 0 1 4 0 1 0 99 0:=Q rfl
lemma xR:M 3 1 3 0 1 4 0 1 0 100 0:=Q rfl
lemma xS:M 3 1 3 0 1 4 0 1 0 101 0:=Q rfl
lemma xT:M 3 1 3 0 1 4 0 1 0 102 0:=Q rfl
lemma xU:M 3 1 3 0 1 4 0 1 0 103 0:=Q rfl
lemma xV:M 3 1 3 0 0 4 1 1 0 104 0:=Q rfl
lemma xW:M 1 2 3 0 2 0 0 1 0 105 0:=P rfl
lemma xX:M 3 1 3 0 1 4 0 1 0 107 0:=Q rfl
lemma xY:M 3 1 3 0 1 4 0 1 0 108 0:=Q rfl
lemma xZ:M 3 1 3 0 1 4 0 1 0 109 0:=Q rfl
lemma x0:M 3 1 3 0 1 4 0 1 0 110 0:=Q rfl
lemma x1:M 3 1 3 0 1 4 0 1 0 111 0:=Q rfl
lemma x2:M 3 1 3 0 1 4 0 1 0 112 0:=Q rfl
lemma x3:M 3 1 3 0 0 4 1 1 0 113 0:=Q rfl
lemma x4:M 1 2 3 0 2 0 0 1 0 114 0:=P rfl
abbrev x6:=J 1 (d (d wM (d wN (d wO (d wP (d wQ (d wR (d wS (d wT (d wU wV))))))))) (d (c wW (N (V hW))) xC)) (J 1 (d xD (d xE (d xF (d xG (d xH (d xI (d xJ (d xK (d xL (d xM (d xN (d xO xP)))))))))))) (J 1 (d xQ (d xR (d xS (d xT (d xU xV))))) (J 1 (c xW (N gJ)) (J 1 xX (J 1 xY (J 1 xZ (J 1 x0 (J 1 x1 (J 1 x2 (J 1 x3 (c (I 1 x4 (N (ml 2 3 1 1 1 0))) (N hC))))))))))))
abbrev a8:=a (mz 3 11 3) (my 3 11 11)
abbrev cF:=b aJ aJ
abbrev cG:=b (o aC a8) cF
abbrev eD:=h aD (b aQ aQ)
abbrev hX:=b (k eD eD) (b bL aJ)
abbrev hY:=q cG hX
abbrev eE:=j aV (f aV aV)
abbrev hZ:=b eE (a (mz 5 8 5) (my 5 8 8))
abbrev cH:=b aL aL
abbrev aG:=o aC cH
abbrev h0:=b aG aG
abbrev h1:=o aC h0
abbrev h2:=a (my 5 58 37) (b (b hZ hZ) (g (my 2 30 30) (g (mz 2 30 2) h1)))
abbrev cI:=mz 3 7 2
abbrev h3:=e cI (a cI cI)
abbrev h4:=b h3 h3
abbrev bQ:=mz 3 5 2
abbrev eF:=e bQ (a bQ bQ)
abbrev cJ:=mz 3 15 2
abbrev h5:=a cJ cJ
abbrev h6:=mz 8 14 2
abbrev a9:=h aB aQ
abbrev cK:=my 2 4 3
abbrev cL:=mr 2 2
abbrev bR:=mz 2 2 1
abbrev eG:=Z 2 0 0 (U (V (U bR))) aU
abbrev h7:=b (L 1 a9 (E 1 cK (D 1 cK (h cL eG)))) (j bP bP)
abbrev h8:=q (a h6 h6) (C 1 h7 h7)
abbrev h9:=B 4 (my 8 58 27) (q h8 h8)
abbrev iA:=my 2 58 46
abbrev eH:=a (mz 3 12 3) (my 3 12 12)
abbrev iB:=my 3 58 13
abbrev iC:=B 3 (my 6 58 27) (f (k hX (k aG (b a6 eH))) (a iB iB))
abbrev iD:=p (B 2 (my 5 58 29) (E 2 iA (E 2 iA hY))) iC
abbrev cM:=mz 2 29 1
abbrev cN:=g cM a5
abbrev aR:=g aA a4
abbrev iE:=e cI aR
abbrev iF:=b iE iE
abbrev eI:=mz 3 5 1
abbrev eJ:=e eI (a eI eI)
abbrev aY:=mz 2 5 1
abbrev bS:=g aY aV
abbrev eK:=e bQ bS
abbrev iG:=mz 4 13 2
abbrev eL:=mz 2 8 1
abbrev bA:=e eL eL
abbrev iH:=Z 2 0 0 bA (U bA)
abbrev iI:=b (a iG iG) (f iH iH)
abbrev aE:=o aC aJ
abbrev eM:=mz 3 7 1
abbrev iJ:=e eM (a eM eM)
abbrev iK:=b (m iF (D 3 (my 3 15 9) (b dJ aE))) (Z 3 0 0 (b iJ iJ) (U (b eK (b eJ eJ))))
abbrev iL:=C 6 h2 (D 3 iK iK)
lemma yM:M 1 7 14 0 28 0 3 1 0 0 3:=P rfl
abbrev eN:=Z 7 0 0 (V (U aA)) (V (f aR aR))
abbrev iM:=b eN eN
abbrev eO:=mz 7 7 5
abbrev iN:=a eO (a eO (X 14 0 0 eO (V eN)))
abbrev bT:=e aY aY
abbrev eP:=l aU bT
abbrev iO:=my 5 8 3
abbrev iP:=g aA gR
abbrev iQ:=a iP iP
abbrev iR:=e (f (h cL eP) (a iO iO)) (Z 14 0 0 (V (U iQ)) (V (U iQ)))
abbrev aM:=mz 2 15 1
abbrev eQ:=f bK bK
abbrev eR:=g aM eQ
abbrev bU:=my 7 15 9
abbrev iS:=a bU (a bU (h aA (b dW dW)))
abbrev iT:=mr 2 8
abbrev cO:=h aB (h aB aL)
abbrev bB:=Z 1 0 0 (V (U eG)) (V (U eG))
abbrev iU:=Z 4 0 0 (V (U bB)) (V (U bB))
abbrev iV:=Z 8 0 0 (V (U iU)) (U (V (U iU)))
abbrev aZ:=j aQ aQ
abbrev iW:=g aI aZ
abbrev iX:=j iW iW
abbrev iY:=g (my 4 8 7) (a iX iX)
abbrev iZ:=h (e (g (g iT gN) (e cO cO)) (j iV iV)) (Z 25 0 0 (V (U iY)) (V (U iY)))
abbrev eS:=my 3 4 2
abbrev i0:=Z 0 0 3 (V (U aQ)) (V (U a3))
abbrev eT:=g (my 2 6 6) aL
abbrev i1:=b eT eT
abbrev i2:=my 9 15 9
abbrev i3:=a i2 i2
abbrev eU:=mz 4 7 3
abbrev i4:=a eU (a eU eU)
abbrev i5:=b i4 i4
abbrev i6:=my 9 14 7
abbrev i7:=mz 6 14 3
abbrev i8:=mz 6 14 1
abbrev eV:=g aM bK
abbrev i9:=my 6 29 17
abbrev eW:=mz 4 8 1
abbrev jA:=mz 4 16 1
abbrev jB:=b (b (b (g (mr 2 5) bS) (a eW eW)) (a jA jA)) (g cM cN)
abbrev jC:=D 1 jB jB
abbrev jD:=C 4 (a (b (k (a i8 i8) (g (mr 2 15) eV)) (f cN cN)) (b (a i9 i9) gV)) (C 2 jC jC)
abbrev cP:=e cL bR
abbrev eX:=mz 2 12 1
abbrev bV:=e aM aM
abbrev jE:=e cM cM
abbrev eY:=l (l (l cP (e eX eX)) bV) jE
abbrev jF:=my 3 14 0
abbrev jG:=f aG (a jF jF)
abbrev eZ:=mz 4 15 1
abbrev jH:=a eZ (a eZ eZ)
abbrev jI:=b (a jG jG) (e jH jH)
abbrev jJ:=mz 7 14 3
abbrev e0:=mz 7 7 3
abbrev jK:=a e0 e0
abbrev jL:=a e0 (a jK jK)
abbrev jM:=mz 7 9 3
abbrev jN:=a bU bU
abbrev jO:=m (e (a jJ jJ) (j jL jL)) (a (o g6 (a jM jM)) (a bU (a jN jN)))
abbrev jP:=D 6 (e (B 3 (my 6 58 37) (E 2 eY (D 1 eY eY))) (b jI jI)) (m jO jO)
abbrev jQ:=D 9 jP jP
abbrev cQ:=e aX bN
abbrev jR:=mz 2 17 1
abbrev bW:=l (b (l cQ bA) (e jR jR)) jE
abbrev jS:=a (mz 3 15 3) (my 3 15 15)
abbrev jT:=b (h aD (h aB cH)) jS
abbrev cR:=b aE aE
abbrev jU:=a (mz 3 29 3) (my 3 29 29)
abbrev jV:=C 1 bW bW
abbrev bX:=C 2 bW jV
abbrev jW:=my 11 116 33
abbrev e1:=f (C 6 (p (k bW bW) (k (k jT jT) (b (b (h aD cO) cR) jU))) (m bX bX)) (a jW jW)
abbrev jX:=my 22 29 18
abbrev jY:=f a5 (f dT dT)
abbrev jZ:=my 22 58 29
abbrev j0:=B 11 e1 (a e1 (b (b (a jX jX) (f a5 (f jY jY))) (a jZ jZ)))
abbrev j1:=mz 10 10 5
abbrev aF:=o aC cF
abbrev j2:=mz 7 18 1
abbrev j3:=my 2 6 0
abbrev j4:=my 2 15 0
abbrev j5:=e j4 j4
abbrev j6:=b (b (e j3 j3) aW) j5
abbrev aN:=e aK aK
abbrev j7:=my 2 14 14
abbrev j8:=g j7 aG
abbrev a0:=e aB aB
abbrev a1:=e aX bJ
abbrev j9:=F 2 a1 (Z 1 1 1 (V (U a1)) (V (U a1)))
abbrev kA:=g cK a9
abbrev bC:=e aA aA
abbrev kB:=o (a dQ dQ) dR
abbrev kC:=my 2 10 0
abbrev e2:=f aW aW
abbrev kD:=b (o (l (D 1 aX aX) bC) (j kB kB)) (g (b aV (e kC kC)) (h aK (h aK (h aK (h aK (h aK (j aW (f e2 e2))))))))
abbrev e3:=my 21 29 13
abbrev kE:=a e3 e3
abbrev kF:=a e3 (a kE kE)
abbrev kG:=a (C 4 (m (b (X 50 0 0 (V j1) j1) (f aF (a j2 j2))) (n j6 (n j6 (n (l (l bG aN) bV) (m j8 (b (L 3 (Z 2 0 0 (U (V (U bR))) a0) j9) (b kA kA))))))) (q kD kD)) (b kF kF)
abbrev kH:=g aX dO
abbrev cS:=mz 2 11 1
abbrev cT:=g cS hP
abbrev cU:=g cS cT
abbrev kI:=a cU cU
abbrev kJ:=j (D 2 (e a8 a8) (o (Z 3 1 1 (V (U kH)) (V (U kH))) (e aR aR))) (f kI kI)
abbrev cV:=a (mz 3 6 3) (my 3 6 6)
abbrev e4:=mz 4 11 1
abbrev kK:=g d6 (a (mz 3 22 3) (my 3 22 22))
abbrev kL:=b cU cU
abbrev kM:=mz 4 5 1
abbrev kN:=a kM kM
abbrev kO:=mr 2 6
abbrev kP:=k kN (g kO aZ)
abbrev kQ:=D 1 kP kP
abbrev kR:=G 7 (G 2 kJ kJ) (C 4 (g (b (n g1 (B 3 (my 3 11 9) (b cE cV))) (a e4 (a e4 e4))) (a kK kK)) (C 4 (a kL kL) (q kQ kQ)))
abbrev kS:=B 22 (B 11 (my 22 58 45) (C 6 (p jV bX) (p bX bX))) (A 11 kR kR)
abbrev kT:=C 66 (A 7 kG kG) (A 33 kS kS)
abbrev y4:=K 271 (J 36 wL (I 19 (I 10 (I 4 (c (I 2 x6 (N (V hY))) (N (V (U h2)))) (N (V (U (C 4 (b (b h4 h4) (b (l eF (b eF eF)) (e cJ h5))) h9))))) (N (V (U (C 5 iD iD))))) (N (V (U (C 12 (C 4 (n (b (e (mz 3 29 2) cN) (b iF (b eJ (b eK eK)))) iC) (C 4 (a (my 4 58 37) (b iI iI)) h9)) (C 6 iL iL))))))) (I 160 (I 55 (I 36 (J 10 (J 5 (J 3 (J 2 (c (c yM (N iM)) (N (b iN iN))) (N (U (G 1 iR iR)))) (N (V (a (f (D 3 bK (D 3 (my 3 15 12) (b (F 2 a6 (Z 2 1 1 (V (U a6)) (V (U a6)))) cA))) (a eR eR)) (f iS iS))))) (N (V (L 3 (D 1 iZ iZ) (a (f (n (my 4 15 6) (h (Z 3 0 3 (V (U eS)) (V i0)) (e i1 i1))) (a i3 i3)) (j (e i5 i5) (a i6 (a i6 (f aG (a i7 i7)))))))))) (N (V (B 5 jD jD)))) (N (V (A 18 jQ jQ)))) (N (V (U (B 44 e1 (B 22 j0 j0)))))) (N (V (U (B 80 kT kT)))))
lemma y5:M 2 2 1 0 0 0 2 1 86 0 0:=R rfl
lemma y6:M 2 2 1 0 0 0 2 1 86 0 1:=R rfl
lemma y7:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma y8:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma y9:M 2 2 1 0 0 0 2 1 90 0 0:=R rfl
lemma zA:M 2 2 1 0 0 0 2 1 90 0 1:=R rfl
lemma zB:M 2 1 2 0 0 2 0 1 92 0 0:=Q rfl
lemma zC:M 2 1 2 0 0 2 0 1 92 1 0:=Q rfl
lemma zD:M 3 2 1 0 0 0 3 1 94 0 0:=R rfl
lemma zE:M 3 2 1 0 0 0 3 1 94 0 1:=R rfl
lemma zF:M 2 2 1 0 0 0 2 1 97 0 0:=R rfl
lemma zG:M 2 2 1 0 0 0 2 1 97 0 1:=R rfl
lemma zH:M 2 1 2 0 0 2 0 1 99 0 0:=Q rfl
lemma zI:M 2 1 2 0 0 2 0 1 99 1 0:=Q rfl
lemma zJ:M 2 1 2 0 0 2 0 1 101 0 0:=Q rfl
lemma zK:M 2 1 2 0 0 2 0 1 101 1 0:=Q rfl
lemma zL:M 3 2 1 0 0 0 3 1 103 0 0:=R rfl
lemma zM:M 3 2 1 0 0 0 3 1 103 0 1:=R rfl
lemma zN:M 2 2 1 0 0 0 2 1 106 0 0:=R rfl
lemma zO:M 2 2 1 0 0 0 2 1 106 0 1:=R rfl
lemma zP:M 2 2 1 0 0 0 2 1 108 0 0:=R rfl
lemma zQ:M 2 2 1 0 0 0 2 1 108 0 1:=R rfl
lemma zR:M 2 2 1 0 0 0 2 1 110 0 0:=R rfl
lemma zS:M 2 2 1 0 0 0 2 1 110 0 1:=R rfl
lemma zT:M 3 1 2 0 0 3 0 1 112 0 0:=Q rfl
lemma zU:M 3 1 2 0 0 3 0 1 112 1 0:=Q rfl
lemma zV:M 3 2 1 0 0 0 3 1 115 0 0:=R rfl
lemma zW:M 3 2 1 0 0 0 3 1 115 0 1:=R rfl
lemma zX:M 2 2 1 0 0 0 2 1 118 0 0:=R rfl
lemma zY:M 2 2 1 0 0 0 2 1 118 0 1:=R rfl
lemma zZ:M 2 2 1 0 0 0 2 1 120 0 0:=R rfl
lemma z0:M 2 2 1 0 0 0 2 1 120 0 1:=R rfl
lemma z1:M 2 1 2 0 0 2 0 1 122 0 0:=Q rfl
lemma z2:M 2 1 2 0 0 2 0 1 122 1 0:=Q rfl
lemma z3:M 2 2 1 0 0 0 2 1 124 0 0:=R rfl
lemma z4:M 2 2 1 0 0 0 2 1 124 0 1:=R rfl
lemma z5:M 2 1 2 0 0 2 0 1 126 0 0:=Q rfl
lemma z6:M 2 1 2 0 0 2 0 1 126 1 0:=Q rfl
abbrev kU:=l bC bC
abbrev kV:=b aN (Z 2 0 0 bG (U bG))
lemma z7:M 2 2 1 0 0 0 2 1 128 0 0:=R rfl
lemma z8:M 2 2 1 0 0 0 2 1 128 0 1:=R rfl
lemma z9:M 2 2 1 0 0 0 2 1 130 0 0:=R rfl
lemma Aa:M 2 2 1 0 0 0 2 1 130 0 1:=R rfl
lemma Ab:M 2 2 1 0 0 0 2 1 132 0 0:=R rfl
lemma Ac:M 2 2 1 0 0 0 2 1 132 0 1:=R rfl
lemma Ad:M 2 1 2 0 0 2 0 1 134 0 0:=Q rfl
lemma Ae:M 2 1 2 0 0 2 0 1 134 1 0:=Q rfl
lemma Af:M 3 2 1 0 0 0 3 1 136 0 0:=R rfl
lemma Ag:M 3 2 1 0 0 0 3 1 136 0 1:=R rfl
lemma Ah:M 2 2 1 0 0 0 2 1 139 0 0:=R rfl
lemma Ai:M 2 2 1 0 0 0 2 1 139 0 1:=R rfl
lemma Aj:M 2 2 1 0 0 0 2 1 141 0 0:=R rfl
lemma Ak:M 2 2 1 0 0 0 2 1 141 0 1:=R rfl
lemma Al:M 2 1 2 0 0 2 0 1 143 0 0:=Q rfl
lemma Am:M 2 1 2 0 0 2 0 1 143 1 0:=Q rfl
lemma An:M 2 2 1 0 0 0 2 1 145 0 0:=R rfl
lemma Ao:M 2 2 1 0 0 0 2 1 145 0 1:=R rfl
lemma Ap:M 2 1 2 0 0 2 0 1 147 0 0:=Q rfl
lemma Aq:M 2 1 2 0 0 2 0 1 147 1 0:=Q rfl
lemma Ar:M 2 2 1 0 0 0 2 1 149 0 0:=R rfl
lemma As:M 2 2 1 0 0 0 2 1 149 0 1:=R rfl
lemma At:M 1 4 2 0 2 0 2 1 151 0 0:=P rfl
lemma Au:M 2 2 1 0 0 0 2 1 152 0 0:=R rfl
lemma Av:M 2 2 1 0 0 0 2 1 152 0 1:=R rfl
lemma Aw:M 2 2 1 0 0 0 2 1 154 0 0:=R rfl
lemma Ax:M 2 2 1 0 0 0 2 1 154 0 1:=R rfl
lemma Ay:M 3 1 2 0 0 3 0 1 156 0 0:=Q rfl
lemma Az:M 3 1 2 0 0 3 0 1 156 1 0:=Q rfl
abbrev bY:=e bN bN
lemma AA:M 2 2 1 0 0 0 2 1 159 0 0:=R rfl
lemma AB:M 2 2 1 0 0 0 2 1 159 0 1:=R rfl
lemma AC:M 2 2 1 0 0 0 2 1 161 0 0:=R rfl
lemma AD:M 2 2 1 0 0 0 2 1 161 0 1:=R rfl
lemma AE:M 2 2 1 0 0 0 2 1 163 0 0:=R rfl
lemma AF:M 2 2 1 0 0 0 2 1 163 0 1:=R rfl
lemma AG:M 2 2 1 0 0 0 2 1 165 0 0:=R rfl
lemma AH:M 2 2 1 0 0 0 2 1 165 0 1:=R rfl
lemma AI:M 2 1 2 0 0 2 0 1 167 0 0:=Q rfl
lemma AJ:M 2 1 2 0 0 2 0 1 167 1 0:=Q rfl
lemma AK:M 2 2 1 0 0 0 2 1 169 0 0:=R rfl
lemma AL:M 2 2 1 0 0 0 2 1 169 0 1:=R rfl
lemma AM:M 2 1 2 0 0 2 0 1 171 0 0:=Q rfl
lemma AN:M 2 1 2 0 0 2 0 1 171 1 0:=Q rfl
abbrev kW:=mz 9 43 4
abbrev e5:=e aT aI
abbrev kX:=e eX dP
abbrev kY:=mz 4 18 2
abbrev kZ:=a kY kY
abbrev k0:=mz 3 43 1
abbrev e6:=l a0 a0
abbrev e7:=mz 3 15 1
abbrev k1:=k (a k0 k0) (b (b (E 1 (my 2 7 5) (h cL e6)) (a e7 e7)) hM)
abbrev k2:=mz 9 43 3
abbrev k3:=my 3 44 13
abbrev bZ:=X 0 0 0 (V bI) bI
abbrev k4:=mr 2 7
abbrev cW:=e d4 d4
abbrev k5:=l bT cW
abbrev k6:=f k5 k5
abbrev k7:=my 11 29 12
abbrev k8:=my 22 29 12
abbrev e8:=g aA aR
abbrev k9:=h aA (h aA (h aA (Z 7 0 0 (V (U aA)) (V (g aA (g aA e8))))))
abbrev lA:=j k9 k9
abbrev lB:=e kO aT
abbrev lC:=l lB aN
abbrev lD:=a dI cJ
abbrev lE:=f lC lD
abbrev lF:=my 12 29 12
abbrev lG:=f (q lA (C 1 lE lE)) (a lF lF)
abbrev AW:=J 6 (J 5 (J 1 (d (c (d (c (c (c (i y5 y6) (c (i y7 y8) (c (i y9 zA) (d zB zC)))) (c (i zD zE) (c (i zF zG) (c (d zH zI) (c (d zJ zK) (i zL zM)))))) (c (c (i zN zO) (c (i zP zQ) (c (i zR zS) (d zT zU)))) (c (i zV zW) (c (i zX zY) (c (i zZ z0) (c (d z1 z2) (c (i z3 z4) (d z5 z6)))))))) (N (U (V (b (b bC kU) kV))))) (c (d (c (c (i z7 z8) (c (i z9 Aa) (c (i Ab Ac) (d Ad Ae)))) (c (i Af Ag) (c (i Ah Ai) (c (i Aj Ak) (c (d Al Am) (c (i An Ao) (d Ap Aq))))))) (N (U (V kV)))) (c (c (d (i Ar As) (N (U aU))) (c At (d (c (i Au Av) (c (i Aw Ax) (d Ay Az))) (N (U (V (l a0 bY))))))) (d (c (c (i AA AB) (i AC AD)) (c (i AE AF) (c (i AG AH) (c (d AI AJ) (c (i AK AL) (d AM AN)))))) (N (U (V (b eP eP)))))))) (N (U (V (my 2 87 74))))) (N (U (V (U (k (a kW kW) (g (b (l (l a1 e5) kX) (e d7 d6)) (b (o bL (f aF kZ)) (a (mz 7 23 7) (my 7 23 23)))))))))) (N (U (V (U (p (C 1 k1 k1) (m (a k2 k2) (p (a k3 k3) (f (b (b (b a3 aJ) a8) (b aE eH)) (b (b bZ aF) (a (mz 3 23 3) (my 3 23 23)))))))))))) (N (U (V (U (A 4 (j (f (q (a (my 10 14 14) (mz 10 14 10)) (f (l (D 1 k4 k4) bA) (f k6 k6))) (a k7 k7)) (a k8 k8)) (G 2 lG lG))))))
abbrev lH:=h aA (j e8 e8)
abbrev lI:=g bM (j lH lH)
abbrev lJ:=mz 14 23 7
abbrev lK:=a (my 6 10 10) (mz 6 10 6)
abbrev cX:=a (mz 3 10 3) (my 3 10 10)
abbrev lL:=my 3 10 5
abbrev lM:=my 11 15 6
abbrev lN:=mz 15 22 6
abbrev b0:=l cP a0
abbrev lO:=my 3 5 2
abbrev lP:=a (my 4 10 10) (mz 4 10 4)
abbrev lQ:=b (j b0 (a lO lO)) (g cD lP)
abbrev lR:=my 12 29 13
abbrev lS:=f (q lA (C 1 lQ lQ)) (a lR lR)
abbrev lT:=A 4 (p (b (j lI lI) (a lJ lJ)) (b (j (G 3 lK (p cX (f (b a3 bL) (a lL lL)))) (a lM lM)) (a lN lN))) (G 2 lS lS)
abbrev cY:=my 9 116 49
abbrev e9:=mz 2 14 1
abbrev lU:=e e9 bM
abbrev lV:=e eL b9
abbrev fA:=l (Z 0 0 1 (e (mz 2 28 1) (my 2 28 14)) (U (Z 0 0 1 lU (U (b (l a1 bO) lV))))) (e (mz 2 58 1) (my 2 58 29))
abbrev lW:=D 1 fA fA
abbrev fB:=E 2 fA lW
abbrev lX:=p fB fB
abbrev fC:=C 6 (p lW fB) lX
abbrev lY:=k (a (mz 3 14 3) (my 3 14 14)) (h aD aG)
abbrev lZ:=my 6 116 30
abbrev l0:=e dI h5
abbrev b1:=b (l (h a6 (Y 3 0 0 (U (V cB)) (U hW))) cA) l0
abbrev l1:=q (k b1 b1) (k b1 (b (l (D 1 bQ (E 1 (my 2 5 3) b0)) cA) l0))
abbrev l2:=C 4 l1 l1
abbrev l3:=C 16 (B 3 cY (f (k (k lY lY) (b (h aD h0) jU)) (a lZ lZ))) (C 8 l2 l2)
abbrev l4:=B 19 l3 l3
abbrev fD:=l lB bA
abbrev l5:=l fD bV
abbrev l6:=mz 3 29 1
abbrev l7:=D 1 (my 3 58 31) (b (k (g bM (e e9 e9)) (E 1 (my 2 15 10) lC)) (a l6 l6))
abbrev l8:=my 3 14 7
abbrev l9:=my 2 7 0
abbrev fE:=b a4 (e l9 l9)
abbrev fF:=a (my 5 6 3) eE
abbrev fG:=my 5 6 1
abbrev mA:=a fG (a fG fG)
abbrev mB:=f (D 1 (E 2 (my 2 58 37) (k l5 l5)) l7) (b dU (b (g l8 (g l8 (a (mz 4 14 3) (f fE fE)))) (o fF (j mA mA))))
abbrev mC:=mz 4 15 2
abbrev mD:=b (C 1 fD fD) (a mC mC)
abbrev mE:=C 2 mD mD
abbrev mF:=my 2 14 0
abbrev mG:=e (mz 2 16 1) (my 2 16 8)
abbrev mH:=g aY bS
abbrev mI:=b kN (b mH mH)
abbrev mJ:=b (g (b fE (e mF mF)) (b (Y 7 0 0 kU (U lU)) j8)) (g (l (l bO d5) mG) (b mI mI))
abbrev mK:=mz 5 5 4
abbrev mL:=a bI bZ
abbrev mM:=h bI (Z 0 0 0 (V (U mL)) (V (U mL)))
abbrev mN:=j (B 1 (mz 5 7 4) (o b0 (X 5 0 0 mK (V mK)))) (e mM mM)
abbrev mO:=mz 9 15 5
abbrev mP:=a mO eR
abbrev mQ:=b (G 1 mN mN) (g lD mP)
abbrev fH:=F 3 aB cE
abbrev cZ:=a (mz 3 9 3) (my 3 9 9)
abbrev fI:=my 7 29 9
abbrev mR:=a fI (a fI fI)
abbrev fJ:=my 11 29 9
abbrev mS:=C 1 b1 b1
abbrev mT:=C 4 (a fJ (a fJ fJ)) (C 2 mS mS)
abbrev mU:=A 15 (C 9 (p mB mB) (f (E 8 l7 (B 8 (my 8 58 37) (A 4 mE mE))) (a (my 12 58 28) (f mJ mJ)))) (C 8 (p (q mQ mQ) (f (e (b (m aG (b fH cZ)) cG) (b cG cG)) (b mR mR))) (A 4 mT mT))
abbrev mV:=C 60 (C 38 l4 l4) (B 30 mU mU)
lemma Du:M 173 116 17 678 1 0 7898 1 0 0 0:=I 337 y4 (K 272 (K 39 (J 14 AW (N (U (V (U (C 7 lT lT)))))) (N (V (U (C 22 (C 11 (C 6 (a cY (a cY cY)) (B 6 (my 12 116 68) lX)) (B 11 (my 22 116 68) fC)) (B 22 (my 44 116 68) (C 11 fC fC))))))) (N (V (U (B 136 mV mV)))))
lemma Bp:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma Bq:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma Br:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma Bs:M 2 1 2 0 0 2 0 0 3 0 0:=Q rfl
lemma Bt:M 2 1 2 0 0 2 0 0 3 1 0:=Q rfl
lemma Bu:M 2 1 2 0 0 2 0 0 5 0 0:=Q rfl
lemma Bv:M 2 1 2 0 0 2 0 0 5 1 0:=Q rfl
lemma Bw:M 2 1 2 0 0 2 0 0 7 0 0:=Q rfl
lemma Bx:M 2 1 2 0 0 2 0 0 7 1 0:=Q rfl
lemma By:M 2 1 2 0 0 2 0 0 9 0 0:=Q rfl
lemma Bz:M 2 1 2 0 0 2 0 0 9 1 0:=Q rfl
lemma BA:M 3 2 1 0 0 0 3 0 11 0 0:=R rfl
lemma BB:M 3 2 1 0 0 0 3 0 11 0 1:=R rfl
lemma BC:M 2 1 2 0 0 2 0 0 14 0 0:=Q rfl
lemma BD:M 2 1 2 0 0 2 0 0 14 1 0:=Q rfl
lemma BE:M 2 1 2 0 0 2 0 0 16 0 0:=Q rfl
lemma BF:M 2 1 2 0 0 2 0 0 16 1 0:=Q rfl
lemma BG:M 3 2 1 0 0 0 3 0 18 0 0:=R rfl
lemma BH:M 3 2 1 0 0 0 3 0 18 0 1:=R rfl
lemma BI:M 2 1 2 0 0 2 0 0 21 0 0:=Q rfl
lemma BJ:M 2 1 2 0 0 2 0 0 21 1 0:=Q rfl
lemma BK:M 2 1 2 0 0 2 0 0 23 0 0:=Q rfl
lemma BL:M 2 1 2 0 0 2 0 0 23 1 0:=Q rfl
lemma BM:M 2 1 2 0 0 2 0 0 25 0 0:=Q rfl
lemma BN:M 2 1 2 0 0 2 0 0 25 1 0:=Q rfl
lemma BO:M 3 2 1 0 0 0 3 0 27 0 0:=R rfl
lemma BP:M 3 2 1 0 0 0 3 0 27 0 1:=R rfl
lemma BQ:M 2 2 1 0 0 0 2 0 30 0 0:=R rfl
lemma BR:M 2 2 1 0 0 0 2 0 30 0 1:=R rfl
lemma BS:M 3 1 2 0 0 3 0 0 32 0 0:=Q rfl
lemma BT:M 3 1 2 0 0 3 0 0 32 1 0:=Q rfl
lemma BU:M 2 1 2 0 0 2 0 0 35 0 0:=Q rfl
lemma BV:M 2 1 2 0 0 2 0 0 35 1 0:=Q rfl
lemma BW:M 2 1 2 0 0 2 0 0 37 0 0:=Q rfl
lemma BX:M 2 1 2 0 0 2 0 0 37 1 0:=Q rfl
lemma BY:M 2 1 2 0 0 2 0 0 39 0 0:=Q rfl
lemma BZ:M 2 1 2 0 0 2 0 0 39 1 0:=Q rfl
lemma B0:M 3 2 1 0 0 0 3 0 41 0 0:=R rfl
lemma B1:M 3 2 1 0 0 0 3 0 41 0 1:=R rfl
lemma B2:M 2 1 2 0 0 2 0 0 44 0 0:=Q rfl
lemma B3:M 2 1 2 0 0 2 0 0 44 1 0:=Q rfl
lemma B4:M 2 1 2 0 0 2 0 0 46 0 0:=Q rfl
lemma B5:M 2 1 2 0 0 2 0 0 46 1 0:=Q rfl
lemma B6:M 3 2 1 0 0 0 3 0 48 0 0:=R rfl
lemma B7:M 3 2 1 0 0 0 3 0 48 0 1:=R rfl
lemma B8:M 3 1 2 0 0 3 0 0 51 0 0:=Q rfl
lemma B9:M 3 1 2 0 0 3 0 0 51 1 0:=Q rfl
lemma Ca:M 2 2 1 0 0 0 2 0 54 0 0:=R rfl
lemma Cb:M 2 2 1 0 0 0 2 0 54 0 1:=R rfl
lemma Cc:M 2 2 1 0 0 0 2 0 56 0 0:=R rfl
lemma Cd:M 2 2 1 0 0 0 2 0 56 0 1:=R rfl
lemma Ce:M 3 1 2 0 0 3 0 0 58 0 0:=Q rfl
lemma Cf:M 3 1 2 0 0 3 0 0 58 1 0:=Q rfl
abbrev b2:=h aB cO
abbrev mW:=k (a (mz 3 30 3) (my 3 30 30)) (b (b (h aD a9) (h aB b2)) cF)
abbrev fK:=b aP j5
abbrev mX:=e fK fK
abbrev mY:=my 10 31 11
abbrev mZ:=b (g fK (f mX mX)) (a mY mY)
abbrev m0:=my 6 6 0
abbrev m1:=b (a m0 m0) (f aW e2)
abbrev m2:=j (h aA (h aA (h aA (h aA (h aA (h aA gY)))))) (f m1 m1)
abbrev c0:=g aM aP
abbrev m3:=g aM (f c0 c0)
abbrev m4:=j b8 (a eS eS)
abbrev m5:=L 3 eA m4
abbrev m6:=mz 9 11 3
abbrev m7:=my 6 8 1
abbrev m8:=j (a eW (my 4 8 2)) (a m7 m7)
abbrev m9:=b bB bB
abbrev nA:=b aL cZ
abbrev nB:=b bZ cH
abbrev nC:=f (p (k (a (mz 3 30 1) (my 3 30 10)) (b (k aR (a (mr 3 8) (my 3 8 3))) (b m9 m9))) (f (m (b nA nA) (m jS (b fH aE))) (b (b nB nB) (a (mz 3 31 3) (my 3 31 31))))) mZ
abbrev nD:=my 4 75 25
abbrev nE:=l a0 bG
abbrev nF:=h aY (h aY (h aY eE))
abbrev nG:=l (l cQ bT) cW
abbrev b3:=mz 2 19 1
abbrev bD:=e b3 b3
abbrev fL:=l nG bD
abbrev nH:=C 1 fL fL
abbrev fM:=l aN aN
abbrev nI:=f fM fM
abbrev nJ:=f fM nI
abbrev nK:=g aD a0
abbrev fN:=a (mz 3 13 3) (my 3 13 13)
abbrev c1:=b aL fN
abbrev nL:=my 10 75 25
abbrev nM:=my 9 75 25
abbrev aS:=my 2 75 50
abbrev nN:=g aS (g aS (g aS (g aS (g aS (g aS (g aS (g aS (a (my 3 75 50) (mz 3 75 2)))))))))
abbrev nO:=my 2 37 13
abbrev bE:=b aW hO
abbrev nP:=my 2 19 0
abbrev b4:=b bE (e nP nP)
abbrev aO:=b (e nO nO) b4
abbrev nQ:=g aO (g aO (g aO (g aO (g aO (a (mz 5 75 3) (my 5 75 45))))))
abbrev c2:=h aB bH
abbrev nR:=b c2 c2
abbrev fO:=b (m b2 (b cE hU)) c1
abbrev nS:=m (b (a (mz 3 17 3) (my 3 17 17)) (b nR nR)) fO
abbrev nT:=g (mz 2 18 2) aF
abbrev nU:=mz 4 9 3
abbrev fP:=mz 4 10 3
abbrev fQ:=l bT bT
abbrev nV:=e fP (a fP (f fQ fQ))
abbrev nW:=my 3 4 3
abbrev nX:=g (mz 2 6 2) aL
abbrev nY:=b (h (D 3 nW (B 3 nW b8)) (e nX nX)) nV
abbrev nZ:=my 2 20 10
abbrev n0:=e (my 2 20 15) (e (mz 2 20 1) nZ)
abbrev fR:=b (b (b (a (mz 3 6 1) (my 3 6 2)) cT) n0) (b (e (my 2 18 12) (l e5 kX)) n0)
abbrev c3:=g aO (f fR fR)
abbrev fS:=mz 2 18 1
abbrev c4:=e fS fS
abbrev fT:=e cS cS
abbrev n1:=b (l cQ bY) fT
abbrev fU:=l n1 bD
abbrev n2:=j bB bB
abbrev n3:=mz 4 11 2
abbrev n4:=f (f (p (k (Z 1 0 1 c4 (U n1)) fU) (q (k (a (my 4 18 18) (mz 4 18 4)) (b (o cQ n2) (a n3 n3))) (C 1 fU fU))) (g aO (g aO (g aO fR)))) (f c3 c3)
abbrev n5:=my 15 18 9
abbrev fV:=my 2 15 9
abbrev n6:=b (F 3 aI (G 3 aZ dK)) (a (my 6 8 8) (mz 6 8 6))
abbrev n7:=my 10 15 6
abbrev n8:=g b3 (f bE (f bE bE))
abbrev n9:=m (a n5 (a n5 (o aP (j eQ eQ)))) (a (j (n fV (p (b e6 aN) n6)) (a n7 n7)) (g b3 (f n8 n8)))
abbrev oA:=p n9 n9
abbrev oB:=my 2 15 6
abbrev oC:=l bV bV
abbrev oD:=f oC oC
abbrev c5:=a (mz 5 15 2) (e c0 dM)
abbrev oE:=b c5 c5
abbrev oF:=mz 5 15 3
abbrev oG:=a oF (a oF eV)
abbrev oH:=mz 4 7 2
abbrev oI:=a (mz 3 8 3) (my 3 8 8)
abbrev oJ:=k (a oH oH) (g iT oI)
abbrev oK:=g e7 dM
abbrev oL:=D 2 (e oG oG) (a (C 1 oJ oJ) (f oK oK))
abbrev oM:=a mO mP
abbrev oN:=g aM c0
abbrev oO:=a (mz 4 15 3) oN
abbrev oP:=G 3 (a oM oM) (e (a (n fV (n fV n6)) (f oO oO)) (e c5 c5))
abbrev fW:=Z 2 0 0 (U (V (U bR))) bY
abbrev oQ:=mz 5 5 2
abbrev oR:=b aZ aZ
abbrev oS:=b bS bS
abbrev oT:=b oS oS
abbrev oU:=mz 7 38 1
abbrev oV:=my 6 37 23
abbrev oW:=b (a oV oV) (f b4 (f b4 b4))
abbrev fX:=my 3 9 3
abbrev oX:=g a7 (g a7 (g a7 (e fX (a fX fX))))
abbrev c6:=h aB a9
abbrev oY:=h aB c6
abbrev oZ:=e oY oY
abbrev c7:=a (mz 3 19 3) (my 3 19 19)
abbrev o0:=my 3 38 17
abbrev fY:=my 2 18 9
abbrev o1:=b (e fY fY) bE
abbrev o2:=my 2 38 13
abbrev o3:=b o1 (e o2 o2)
abbrev o4:=mz 4 4 1
abbrev o5:=mz 4 20 1
abbrev o6:=g b3 bE
abbrev o7:=b o6 o6
abbrev c8:=b (b (b (a (my 4 6 2) (h bO (a o4 o4))) (e cT cT)) (a (my 4 20 5) (a o5 o5))) (e o7 o7)
abbrev o8:=g (e o3 o3) (e c8 c8)
abbrev o9:=my 2 38 16
abbrev pA:=b o1 (e o9 o9)
abbrev pB:=f fW fW
abbrev pC:=b (Z 2 0 0 bY (U bY)) fT
abbrev pD:=n pA (n pA (m (a (my 4 37 37) (mz 4 37 4)) (b (b (o b8 (a (my 4 6 6) (mz 4 6 4))) (b pB pB)) (f pC pC))))
abbrev pE:=B 3 pD pD
abbrev pF:=B 6 pE pE
abbrev C5:=J 52 (K 25 (K 15 (J 8 (J 3 (d (J 2 (c (c (c (c Bp (c (i Bq Br) (d Bs Bt))) (c (d Bu Bv) (c (d Bw Bx) (c (d By Bz) (i BA BB))))) (c (c (d BC BD) (c (d BE BF) (i BG BH))) (c (d BI BJ) (c (d BK BL) (c (d BM BN) (i BO BP)))))) (c (c (c (i BQ BR) (d BS BT)) (c (d BU BV) (c (d BW BX) (c (d BY BZ) (i B0 B1))))) (c (c (d B2 B3) (c (d B4 B5) (i B6 B7))) (c (d B8 B9) (c (i Ca Cb) (c (i Cc Cd) (d Ce Cf))))))) (N (U (V (U (C 1 mW mW)))))) (N (U (V (U mZ))))) (N (U (V (U (m (j m2 m2) (G 3 (j eV (f m3 m3)) (j (o (n (my 2 9 6) m5) (a m6 m6)) (j m8 m8))))))))) (N (U (V (U (C 4 nC nC)))))) (N (V (U (f (C 5 (C 10 (a nD nD) (A 5 (f (p (q (b nE nE) (Z 0 0 2 aN (U (k b0 b0)))) (m (a (mz 3 18 3) (my 3 18 18)) (b (F 3 aB (F 3 aB (F 3 aB fH))) aE))) (b (b nF nF) (a (mz 5 19 5) (my 5 19 19)))) (p nH (C 2 fL nH)))) (f (m (q nJ (b (o (k nK nK) (j aZ aZ)) lK)) (f (b (b (L 3 aC eB) cX) c1) (b c1 c1))) (a nL nL))) (f (a nM nM) (f nN nN))))))) (N (V (U (C 10 (C 15 (a nQ nQ) (f (E 9 (D 3 nS nS) (A 6 (m (e nT nT) (b (D 3 nU (B 3 nU m5)) nV)) (m nY nY))) (a c3 c3))) (B 5 n4 n4)))))) (N (V (U (C 27 (A 13 (B 6 oA oA) (G 6 (C 4 (e (a (p (b (l e5 lV) mG) (n (b aP (e oB oB)) (b (b (F 3 bN m4) (a (my 4 8 8) (mz 4 8 4))) (a (my 4 15 15) (mz 4 15 4))))) (f oD oD)) (e oE oE)) (q oL oL)) (G 3 oP oP))) (C 24 (e (D 3 (b (b (o (o fW (a oQ oQ)) (g dP (f oR oR))) (g nZ (f oT oT))) (a oU oU)) (D 3 oW (B 3 oW (m (b (b oX oX) (b (h dS (j oZ oZ)) (j fF fF))) (B 3 (my 6 38 26) (f (b (b (F 3 aB (F 3 aB eB)) cX) c7) (a o0 o0))))))) (a o8 o8)) (D 12 pF pF))))))
abbrev c9:=g aM oN
abbrev pG:=g aM (f c9 c9)
abbrev pH:=f (g (my 2 30 15) (b c9 c9)) (b pG pG)
abbrev pI:=my 3 30 15
abbrev fZ:=e pI h1
abbrev pJ:=g pI (f fZ fZ)
abbrev pK:=my 7 17 12
abbrev pL:=a pK (o aR iM)
abbrev pM:=a pK (a pL pL)
abbrev dA:=mz 17 17 5
abbrev pN:=a dA (a dA dA)
abbrev dB:=my 19 61 19
abbrev pO:=a dB (a dB dB)
abbrev dC:=my 39 61 19
abbrev pP:=a dC (a dC dC)
abbrev pQ:=j (f (b (a pH (a pH (f pJ (f fZ pJ)))) (o (e pM pM) (a dA (a pN pN)))) (a dB (a pO pO))) (a dC (a pP pP))
abbrev pR:=my 5 75 24
abbrev f0:=Z 1 0 1 c4 (U nG)
abbrev pS:=l (l cP bC) cW
abbrev pT:=b (b (Z 1 0 1 (V (U bR)) (U cP)) e6) cW
abbrev f1:=l pT bD
abbrev f2:=k f0 f1
abbrev f3:=b bL cH
abbrev pU:=m (b (b bH fN) cR) (b (b (b a3 cV) aE) f3)
abbrev f4:=B 5 (my 5 75 51) (n f2 pU)
abbrev pV:=D 5 f4 f4
abbrev pW:=B 25 (C 10 (a pR pR) (A 5 (p (C 1 f0 f0) (m nJ (m (a (my 6 9 9) (mz 6 9 6)) (j g5 (j c2 c2))))) (f (p (k pS pS) fO) (b (o (a (my 4 5 5) (mz 4 5 4)) (g j7 (g (mz 2 14 2) aG))) (a (mz 5 20 5) (my 5 20 20)))))) (C 15 pV (E 10 f4 pV))
abbrev pX:=C 35 pW pW
abbrev f5:=C 4 pU (D 2 f2 f2)
abbrev dD:=my 13 75 24
abbrev pY:=a dD (a dD dD)
abbrev pZ:=B 7 f5 f5
abbrev p0:=D 14 pZ pZ
abbrev p1:=C 56 (g f5 (a dD (a pY pY))) (C 28 p0 p0)
abbrev p2:=mr 2 9
abbrev p3:=b (g p2 aN) aE
abbrev p4:=k (q (b (b aL a8) cR) (k p3 p3)) (b (k aF (b eD eH)) (b f3 f3))
abbrev p5:=l aU bC
abbrev dE:=k (l (b p5 p5) bD) f1
abbrev dF:=D 1 dE dE
abbrev p6:=C 2 dF dF
abbrev f6:=C 8 (C 4 p4 (q dF dF)) (A 4 p6 p6)
abbrev p7:=B 15 f6 f6
abbrev aH:=my 15 150 103
abbrev f7:=my 15 75 33
abbrev p8:=a f7 f7
abbrev p9:=a f7 (a p8 p8)
abbrev qA:=b p9 p9
abbrev qB:=a qA qA
abbrev f8:=my 31 75 33
abbrev qC:=a f8 f8
abbrev qD:=a f8 (a qC qC)
abbrev qE:=a qD qD
abbrev qF:=a qE qE
abbrev Df:=K 75 (K 266 C5 (N (V (U (A 266 (a pQ pQ) (C 126 (B 70 pX pX) (B 63 p1 p1))))))) (N (V (U (f (e (D 15 (B 30 p7 p7) (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH (B 15 aH f6))))))))))) (e qB qB)) (b qF qF)))))
abbrev qG:=my 3 150 47
abbrev f9:=a (mz 3 38 3) (my 3 38 38)
abbrev qH:=f (m (b (b bZ aG) (a (mz 3 20 3) (my 3 20 20))) fO) (b (b (b aJ cZ) cR) f9)
abbrev qI:=my 2 37 1
abbrev qJ:=my 2 75 0
abbrev qK:=g (my 2 10 10) aE
abbrev qL:=b (b (h a1 eT) (Y 5 0 0 fQ (U d5))) (b qK qK)
abbrev qM:=mz 6 37 3
abbrev qN:=a qM qM
abbrev qO:=mz 6 9 3
abbrev qP:=m (a qO qO) (j (n aI g4) (j c6 c6))
abbrev qQ:=j a9 a9
abbrev qR:=mz 6 11 3
abbrev qS:=b bZ cF
abbrev gA:=my 7 75 42
abbrev qT:=a gA (a gA gA)
abbrev qU:=a qT qT
abbrev qV:=e qU qU
abbrev qW:=my 10 150 84
abbrev qX:=k dE dE
abbrev qY:=b (h aD aJ) cX
abbrev qZ:=k qY qY
abbrev b5:=k (q (b (b b2 b2) c7) qZ) (k (a (mz 3 37 3) (my 3 37 37)) (k aF (k cZ (h aD aE))))
abbrev q0:=my 5 150 47
abbrev gB:=my 5 75 33
abbrev q1:=a gB gB
abbrev q2:=e gB (a q1 q1)
abbrev q3:=b q2 q2
abbrev q4:=e q3 q3
abbrev q5:=D 5 (E 9 (C 6 (a qG qG) (m qH qH)) (a (E 9 (b (b (e qI qI) b4) (e qJ qJ)) (C 6 (q (b (b (e (l (e p2 aK) aN) (e fS fY)) (g (my 2 18 18) aF)) (g (my 2 38 38) (o aC (b aF aF)))) (k qL qL)) (m (m qN (b qP (b (j qQ qQ) (a qR qR)))) (m qN (b qP (f qS qS)))))) (b qV qV))) (e (B 5 qW (B 5 qW (f (p qX b5) (a q0 q0)))) (e q4 q4))
abbrev gC:=my 5 150 29
abbrev gD:=D 3 b5 b5
abbrev gE:=my 3 150 29
abbrev q6:=E 9 (e gE (a gE gE)) (E 6 b5 gD)
abbrev q7:=my 5 150 103
abbrev q8:=my 10 75 33
abbrev q9:=a q8 q8
abbrev rA:=a q9 q9
abbrev dG:=my 4 75 42
abbrev rB:=mz 4 18 3
abbrev rC:=e c7 c7
abbrev rD:=my 11 75 33
abbrev rE:=a rD rD
abbrev rF:=f (n dG (n dG (n dG (D 3 dG (b (b (B 3 rB (m (g b9 oI) (L 3 (Z 4 0 0 (V (U bJ)) (V eA)) j9))) rC) (e f9 f9)))))) (a rE rE)
abbrev rG:=C 6 (f (B 5 q7 (B 5 q7 (n qX p4))) (b rA rA)) (m rF rF)
abbrev rH:=B 11 rG rG
abbrev b6:=q (k aF (b (h aD c6) fN)) qZ
abbrev bF:=my 3 75 56
abbrev rI:=b aJ a8
abbrev rJ:=n bF (m (b (e aF aF) rC) (b (b (o i0 (e cV cV)) (e aE aE)) (e rI rI)))
abbrev rK:=D 3 b6 b6
abbrev rL:=n bF (n bF rJ)
abbrev rM:=e b2 dY
abbrev rN:=e (h aD aQ) gH
abbrev rO:=h aX bP
abbrev rP:=q rM (B 2 fP (k rO rO))
abbrev rQ:=A 4 (q (a rB nI) (q rM (F 2 (e cK bO) (k rN rN)))) (q rP rP)
abbrev gF:=my 9 75 19
abbrev rR:=my 2 75 15
abbrev rS:=mz 4 10 2
abbrev rT:=b (o a1 (a (my 4 7 7) (mz 4 7 4))) (a rS rS)
abbrev rU:=q (k kZ (b (o hH n2) lP)) (k rT rT)
abbrev a2:=my 2 75 60
abbrev rV:=g a2 (a (my 5 75 30) (mz 5 75 2))
abbrev rW:=f (n (e rR rR) rU) (g a2 (g a2 (g a2 rV)))
abbrev rX:=k (Z 1 0 1 c4 (U pT)) f1
abbrev rY:=g a2 (e a2 (b (Z 2 0 0 c4 (U (l bA fT))) (l bD bD)))
abbrev rZ:=g rX rV
abbrev r0:=A 15 (C 18 (C 18 (f (n b6 (n bF (D 3 bF (B 3 bF b6)))) (f c8 c8)) (C 12 (n b6 rJ) (C 6 rK rK))) (p (C 12 rL (C 6 rQ rQ)) (f rL (a gF (a gF gF))))) (B 15 (mz 61 75 27) (C 9 (p rW rW) (C 4 (f (E 5 a2 (n rX rU)) (f rY rY)) (C 2 rZ rZ))))
abbrev r1:=B 57 r0 r0
abbrev r2:=B 114 r1 r1
lemma Dv:M 61 150 85 1019 2890 0 3550 0 0 0 0:=K 573 Df (N (V (U (B 456 (C 77 (D 20 q5 q5) (B 44 (C 18 (C 15 (a gC (a gC gC)) (E 12 b5 (C 6 gD gD))) (C 9 q6 q6)) (B 22 rH rH))) (B 228 r2 r2)))))


theorem first0 : Masked.Aug Masked.firstMask 173 116 17 678 1 0 7898 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Du

theorem second1 : Masked.Aug Masked.secondMask 61 150 85 1019 2890 0 3550 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact Dv

end CriticalTensor.GapTransfers.SeedsUpper46X58

/- # Upper unit start at deficit 46 and shift 58 -/

namespace CriticalTensor.GapTransfers

theorem upper_46_58 : Spans 150 234 381 17527 := by
  refine upper_cyclic29 (d:=46) (x:=58) (y:=142)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper46X58.second1
  exact upper_head29 (N:=173) (B:=116) (h:=17) (R:=678) (g:=1)
    (t:=26) (r:=65) (G:=8576) (p:=34) (X:=85) 34 2 30
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper46X58.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper50X92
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
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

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
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@I 0
abbrev e:=@E 0
abbrev f:=@D 0
abbrev g:=@F 0
abbrev h:=@K 0
abbrev i:=@J 0
abbrev j:=@A 1
abbrev k:=@G 0
abbrev l:=@A 3
abbrev m:=@L 0

lemma nN:M 1 2 3 0 0 0 0 1 0 0 0:=P rfl
lemma nO:M 2 2 1 0 0 0 2 1 1 0 0:=R rfl
lemma nP:M 2 2 1 0 0 0 2 1 1 0 1:=R rfl
lemma nQ:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma nR:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev aR:=my 2 4 3
lemma nS:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma nT:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
lemma nU:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma nV:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
lemma nW:M 2 2 1 0 0 0 2 1 9 0 0:=R rfl
lemma nX:M 2 2 1 0 0 0 2 1 9 0 1:=R rfl
lemma nY:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma nZ:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma n0:M 2 1 2 0 0 2 0 1 13 0 0:=Q rfl
lemma n1:M 2 1 2 0 0 2 0 1 13 1 0:=Q rfl
lemma n3:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma n4:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
lemma n5:M 2 1 2 0 0 2 0 1 17 0 0:=Q rfl
lemma n6:M 2 1 2 0 0 2 0 1 17 1 0:=Q rfl
lemma n7:M 3 2 1 0 0 0 3 1 19 0 0:=R rfl
lemma n8:M 3 2 1 0 0 0 3 1 19 0 1:=R rfl
lemma n9:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma oA:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma oB:M 2 2 1 0 0 0 2 1 24 0 0:=R rfl
lemma oC:M 2 2 1 0 0 0 2 1 24 0 1:=R rfl
lemma oD:M 2 2 1 0 0 0 2 1 26 0 0:=R rfl
lemma oE:M 2 2 1 0 0 0 2 1 26 0 1:=R rfl
lemma oF:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma oG:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
lemma oH:M 3 2 1 0 0 0 3 1 30 0 0:=R rfl
lemma oI:M 3 2 1 0 0 0 3 1 30 0 1:=R rfl
lemma oK:M 1 3 3 0 3 0 0 1 0 2 0:=P rfl
abbrev bP:=mz 3 3 2
abbrev aA:=mz 2 3 1
lemma aB:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aC:=Z 3 0 0 (V (U aA)) (V aB)
abbrev bE:=k bP (Z 3 0 0 (V (U aC)) (U (V (U aC))))
abbrev bF:=mz 3 9 2
abbrev cR:=mz 2 9 1
abbrev bQ:=my 2 4 2
abbrev fI:=c bQ bQ
abbrev cS:=mz 2 2 2
abbrev bG:=X 0 0 0 cS (V cS)
abbrev aL:=k bG aB
abbrev bR:=g cR (a fI aL)
abbrev aF:=mr 2 3
abbrev cT:=F 2 aF (C 1 aF aF)
abbrev fJ:=H 3 aB cT
abbrev cU:=G 3 aA fJ
abbrev aM:=e aB aB
abbrev fK:=a aM aM
abbrev aG:=H 0 aB fK
lemma oM:M 3 1 3 0 1 4 0 1 0 5 0:=Q rfl
lemma oN:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma oO:M 3 1 3 0 1 4 0 1 0 7 0:=Q rfl
lemma oP:M 3 1 3 0 1 4 0 1 0 8 0:=Q rfl
lemma oQ:M 3 1 3 0 1 4 0 1 0 9 0:=Q rfl
lemma oR:M 3 1 3 0 1 4 0 1 0 10 0:=Q rfl
lemma oS:M 3 1 3 0 1 4 0 1 0 11 0:=Q rfl
lemma oT:M 3 1 3 0 1 4 0 1 0 12 0:=Q rfl
lemma oU:M 3 1 3 0 1 4 0 1 0 13 0:=Q rfl
lemma oV:M 3 1 3 0 0 4 1 1 0 14 0:=Q rfl
abbrev cV:=my 3 10 7
abbrev aS:=H 0 aB aM
abbrev fL:=k aA aS
abbrev cW:=k aA fL
abbrev fM:=k aA cW
abbrev fN:=k aA fM
abbrev bS:=c aF aA
abbrev fO:=mz 4 7 2
abbrev fP:=B 2 (my 4 10 6) (H 0 (E 1 bS bS) (b fO fO))
abbrev bT:=mz 2 4 1
abbrev fQ:=c bT bQ
abbrev fR:=my 2 4 1
abbrev aT:=e aC aC
abbrev bU:=c aT aT
abbrev fS:=H 0 (b (mr 4 4) (Z 2 0 0 (V (U fQ)) (V (U (c fR fR))))) bU
abbrev cX:=my 5 9 3
lemma oY:M 1 16 3 0 17 0 0 1 0 15 0:=P rfl
abbrev cY:=mz 7 7 1
abbrev bV:=mz 3 6 1
abbrev cZ:=my 3 6 2
abbrev fT:=k (c bP aC) (c bV (b cZ cZ))
abbrev bW:=k aF aC
abbrev fU:=A 2 cW (j bW bW)
abbrev fV:=C 2 fU fU
abbrev fW:=j (b (mz 3 8 3) (my 3 8 8)) (k aF fK)
abbrev fX:=C 1 fW fW
abbrev c0:=mz 8 8 5
abbrev aN:=b (mz 3 6 3) (my 3 6 6)
abbrev fY:=b bV cZ
abbrev fZ:=mz 6 6 1
lemma vM:M 33 31 3 28 1 0 363 1 0 0 0:=J 16 (J 9 (J 3 (d (d (d nN (h (d (h nO nP) (i nQ nR)) (N (U (V (U aR)))))) (h (d (h nS nT) (d (h nU nV) (d (h nW nX) (d (h nY nZ) (i n0 n1))))) (N (U (V (U (my 2 10 6))))))) (h (d (d (h n3 n4) (d (i n5 n6) (h n7 n8))) (d (h n9 oA) (d (h oB oC) (d (h oD oE) (d (i oF oG) (h oH oI)))))) (N (U (V (U (my 2 18 11))))))) (I 3 (d (d oK (N (U (V (k bP bE))))) (N (U (V (c bF bR))))) (N (U (V (C 3 (my 3 17 10) (a (G 3 aA cU) aG))))))) (I 5 (I 4 (d (i oM (i oN (i oO (i oP (i oQ (i oR (i oS (i oT (i oU oV))))))))) (N (V (U (g cV (c cV (b cV fN))))))) (N (V (U (D 2 fP fP))))) (N (U (V (U (E 3 (D 1 fS fS) (e (g (G 3 aA (G 3 aA (H 3 aB fJ))) (c bF (b bF bF))) (b cX (b cX cX)))))))))) (I 7 (I 8 (I 1 oY (N (V (U (j (b cY (b cY cY)) (g (mr 3 9) (f fT fT))))))) (N (V (U (D 4 fV fV))))) (N (U (V (U (D 3 (D 2 fX fX) (H 3 (X 24 0 0 (V c0) (b c0 c0)) (g (a cT aN) (b (my 6 9 2) (H 0 fY (b fZ fZ)))))))))))
lemma o5:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma o6:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma o7:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma o8:M 2 1 2 0 0 2 0 0 3 0 0:=Q rfl
lemma o9:M 2 1 2 0 0 2 0 0 3 1 0:=Q rfl
lemma pA:M 2 1 2 0 0 2 0 0 5 0 0:=Q rfl
lemma pB:M 2 1 2 0 0 2 0 0 5 1 0:=Q rfl
lemma pC:M 3 2 1 0 0 0 3 0 7 0 0:=R rfl
lemma pD:M 3 2 1 0 0 0 3 0 7 0 1:=R rfl
lemma pE:M 2 1 2 0 0 2 0 0 10 0 0:=Q rfl
lemma pF:M 2 1 2 0 0 2 0 0 10 1 0:=Q rfl
lemma pG:M 3 2 1 0 0 0 3 0 12 0 0:=R rfl
lemma pH:M 3 2 1 0 0 0 3 0 12 0 1:=R rfl
lemma pI:M 3 1 2 0 0 3 0 0 15 0 0:=Q rfl
lemma pJ:M 3 1 2 0 0 3 0 0 15 1 0:=Q rfl
lemma pK:M 3 2 1 0 0 0 3 0 18 0 0:=R rfl
lemma pL:M 3 2 1 0 0 0 3 0 18 0 1:=R rfl
lemma pM:M 2 1 2 0 0 2 0 0 21 0 0:=Q rfl
lemma pN:M 2 1 2 0 0 2 0 0 21 1 0:=Q rfl
lemma pO:M 3 2 1 0 0 0 3 0 23 0 0:=R rfl
lemma pP:M 3 2 1 0 0 0 3 0 23 0 1:=R rfl
lemma pQ:M 3 1 2 0 0 3 0 0 26 0 0:=Q rfl
lemma pR:M 3 1 2 0 0 3 0 0 26 1 0:=Q rfl
lemma pS:M 3 2 1 0 0 0 3 0 29 0 0:=R rfl
lemma pT:M 3 2 1 0 0 0 3 0 29 0 1:=R rfl
lemma pU:M 2 1 2 0 0 2 0 0 32 0 0:=Q rfl
lemma pV:M 2 1 2 0 0 2 0 0 32 1 0:=Q rfl
lemma pW:M 3 2 1 0 0 0 3 0 34 0 0:=R rfl
lemma pX:M 3 2 1 0 0 0 3 0 34 0 1:=R rfl
lemma pY:M 2 2 1 0 0 0 2 0 37 0 0:=R rfl
lemma pZ:M 2 2 1 0 0 0 2 0 37 0 1:=R rfl
lemma p0:M 2 2 1 0 0 0 2 0 39 0 0:=R rfl
lemma p1:M 2 2 1 0 0 0 2 0 39 0 1:=R rfl
lemma p2:M 2 1 2 0 0 2 0 0 41 0 0:=Q rfl
lemma p3:M 2 1 2 0 0 2 0 0 41 1 0:=Q rfl
lemma p4:M 2 1 2 0 0 2 0 0 43 0 0:=Q rfl
lemma p5:M 2 1 2 0 0 2 0 0 43 1 0:=Q rfl
lemma p6:M 3 2 1 0 0 0 3 0 45 0 0:=R rfl
lemma p7:M 3 2 1 0 0 0 3 0 45 0 1:=R rfl
lemma p8:M 2 1 2 0 0 2 0 0 48 0 0:=Q rfl
lemma p9:M 2 1 2 0 0 2 0 0 48 1 0:=Q rfl
lemma qA:M 3 2 1 0 0 0 3 0 50 0 0:=R rfl
lemma qB:M 3 2 1 0 0 0 3 0 50 0 1:=R rfl
lemma qC:M 2 1 2 0 0 2 0 0 53 0 0:=Q rfl
lemma qD:M 2 1 2 0 0 2 0 0 53 1 0:=Q rfl
lemma qE:M 3 2 1 0 0 0 3 0 55 0 0:=R rfl
lemma qF:M 3 2 1 0 0 0 3 0 55 0 1:=R rfl
lemma qG:M 3 1 2 0 0 3 0 0 58 0 0:=Q rfl
lemma qH:M 3 1 2 0 0 3 0 0 58 1 0:=Q rfl
lemma qI:M 3 2 1 0 0 0 3 0 61 0 0:=R rfl
lemma qJ:M 3 2 1 0 0 0 3 0 61 0 1:=R rfl
lemma qK:M 2 1 2 0 0 2 0 0 64 0 0:=Q rfl
lemma qL:M 2 1 2 0 0 2 0 0 64 1 0:=Q rfl
lemma qM:M 3 2 1 0 0 0 3 0 66 0 0:=R rfl
lemma qN:M 3 2 1 0 0 0 3 0 66 0 1:=R rfl
lemma qO:M 3 1 2 0 0 3 0 0 69 0 0:=Q rfl
lemma qP:M 3 1 2 0 0 3 0 0 69 1 0:=Q rfl
lemma qQ:M 3 2 1 0 0 0 3 0 72 0 0:=R rfl
lemma qR:M 3 2 1 0 0 0 3 0 72 0 1:=R rfl
lemma qS:M 2 1 2 0 0 2 0 0 75 0 0:=Q rfl
lemma qT:M 2 1 2 0 0 2 0 0 75 1 0:=Q rfl
lemma qU:M 3 2 1 0 0 0 3 0 77 0 0:=R rfl
lemma qV:M 3 2 1 0 0 0 3 0 77 0 1:=R rfl
lemma qW:M 2 2 1 0 0 0 2 0 80 0 0:=R rfl
lemma qX:M 2 2 1 0 0 0 2 0 80 0 1:=R rfl
lemma qY:M 2 2 1 0 0 0 2 0 82 0 0:=R rfl
lemma qZ:M 2 2 1 0 0 0 2 0 82 0 1:=R rfl
lemma q0:M 2 1 2 0 0 2 0 0 84 0 0:=Q rfl
lemma q1:M 2 1 2 0 0 2 0 0 84 1 0:=Q rfl
lemma q2:M 2 1 2 0 0 2 0 0 86 0 0:=Q rfl
lemma q3:M 2 1 2 0 0 2 0 0 86 1 0:=Q rfl
lemma q4:M 3 2 1 0 0 0 3 0 88 0 0:=R rfl
lemma q5:M 3 2 1 0 0 0 3 0 88 0 1:=R rfl
lemma q6:M 2 1 2 0 0 2 0 0 91 0 0:=Q rfl
lemma q7:M 2 1 2 0 0 2 0 0 91 1 0:=Q rfl
lemma q8:M 3 2 1 0 0 0 3 0 93 0 0:=R rfl
lemma q9:M 3 2 1 0 0 0 3 0 93 0 1:=R rfl
lemma rA:M 2 1 2 0 0 2 0 0 96 0 0:=Q rfl
lemma rB:M 2 1 2 0 0 2 0 0 96 1 0:=Q rfl
lemma rC:M 3 2 1 0 0 0 3 0 98 0 0:=R rfl
lemma rD:M 3 2 1 0 0 0 3 0 98 0 1:=R rfl
lemma rE:M 3 1 2 0 0 3 0 0 101 0 0:=Q rfl
lemma rF:M 3 1 2 0 0 3 0 0 101 1 0:=Q rfl
lemma rG:M 3 2 1 0 0 0 3 0 104 0 0:=R rfl
lemma rH:M 3 2 1 0 0 0 3 0 104 0 1:=R rfl
lemma rI:M 2 1 2 0 0 2 0 0 107 0 0:=Q rfl
lemma rJ:M 2 1 2 0 0 2 0 0 107 1 0:=Q rfl
lemma rK:M 3 2 1 0 0 0 3 0 109 0 0:=R rfl
lemma rL:M 3 2 1 0 0 0 3 0 109 0 1:=R rfl
lemma rM:M 3 1 2 0 0 3 0 0 112 0 0:=Q rfl
lemma rN:M 3 1 2 0 0 3 0 0 112 1 0:=Q rfl
lemma rO:M 3 2 1 0 0 0 3 0 115 0 0:=R rfl
lemma rP:M 3 2 1 0 0 0 3 0 115 0 1:=R rfl
lemma rQ:M 2 1 2 0 0 2 0 0 118 0 0:=Q rfl
lemma rR:M 2 1 2 0 0 2 0 0 118 1 0:=Q rfl
lemma rS:M 3 2 1 0 0 0 3 0 120 0 0:=R rfl
lemma rT:M 3 2 1 0 0 0 3 0 120 0 1:=R rfl
lemma rU:M 2 2 1 0 0 0 2 0 123 0 0:=R rfl
lemma rV:M 2 2 1 0 0 0 2 0 123 0 1:=R rfl
lemma rW:M 2 2 1 0 0 0 2 0 125 0 0:=R rfl
lemma rX:M 2 2 1 0 0 0 2 0 125 0 1:=R rfl
lemma rY:M 2 1 2 0 0 2 0 0 127 0 0:=Q rfl
lemma rZ:M 2 1 2 0 0 2 0 0 127 1 0:=Q rfl
lemma r0:M 2 1 2 0 0 2 0 0 129 0 0:=Q rfl
lemma r1:M 2 1 2 0 0 2 0 0 129 1 0:=Q rfl
lemma r2:M 3 2 1 0 0 0 3 0 131 0 0:=R rfl
lemma r3:M 3 2 1 0 0 0 3 0 131 0 1:=R rfl
lemma r4:M 3 1 2 0 0 3 0 0 134 0 0:=Q rfl
lemma r5:M 3 1 2 0 0 3 0 0 134 1 0:=Q rfl
lemma r6:M 3 2 1 0 0 0 3 0 137 0 0:=R rfl
lemma r7:M 3 2 1 0 0 0 3 0 137 0 1:=R rfl
lemma r8:M 2 1 2 0 0 2 0 0 140 0 0:=Q rfl
lemma r9:M 2 1 2 0 0 2 0 0 140 1 0:=Q rfl
lemma sA:M 3 2 1 0 0 0 3 0 142 0 0:=R rfl
lemma sB:M 3 2 1 0 0 0 3 0 142 0 1:=R rfl
lemma sC:M 3 1 2 0 0 3 0 0 145 0 0:=Q rfl
lemma sD:M 3 1 2 0 0 3 0 0 145 1 0:=Q rfl
lemma sE:M 3 2 1 0 0 0 3 0 148 0 0:=R rfl
lemma sF:M 3 2 1 0 0 0 3 0 148 0 1:=R rfl
lemma sG:M 2 1 2 0 0 2 0 0 151 0 0:=Q rfl
lemma sH:M 2 1 2 0 0 2 0 0 151 1 0:=Q rfl
lemma sI:M 3 2 1 0 0 0 3 0 153 0 0:=R rfl
lemma sJ:M 3 2 1 0 0 0 3 0 153 0 1:=R rfl
lemma sK:M 3 1 2 0 0 3 0 0 156 0 0:=Q rfl
lemma sL:M 3 1 2 0 0 3 0 0 156 1 0:=Q rfl
lemma sM:M 3 2 1 0 0 0 3 0 159 0 0:=R rfl
lemma sN:M 3 2 1 0 0 0 3 0 159 0 1:=R rfl
lemma sO:M 2 1 2 0 0 2 0 0 162 0 0:=Q rfl
lemma sP:M 2 1 2 0 0 2 0 0 162 1 0:=Q rfl
lemma sQ:M 3 2 1 0 0 0 3 0 164 0 0:=R rfl
lemma sR:M 3 2 1 0 0 0 3 0 164 0 1:=R rfl
lemma sS:M 2 2 1 0 0 0 2 0 167 0 0:=R rfl
lemma sT:M 2 2 1 0 0 0 2 0 167 0 1:=R rfl
lemma sU:M 2 2 1 0 0 0 2 0 169 0 0:=R rfl
lemma sV:M 2 2 1 0 0 0 2 0 169 0 1:=R rfl
lemma sW:M 2 1 2 0 0 2 0 0 171 0 0:=Q rfl
lemma sX:M 2 1 2 0 0 2 0 0 171 1 0:=Q rfl
abbrev bX:=mz 2 5 1
abbrev a1:=c bX bX
abbrev bH:=m a1 a1
abbrev aU:=c aA aA
abbrev aO:=m aU aU
abbrev a2:=a a1 aO
abbrev a3:=m bG aU
abbrev a4:=a a3 aO
abbrev f0:=m a4 a4
abbrev f1:=a (a bH a2) f0
abbrev aH:=mz 2 2 1
abbrev c1:=c bT bT
abbrev c2:=Z 2 0 0 (U (V (U aH))) c1
abbrev bY:=mz 2 6 1
abbrev aI:=c bY bY
abbrev f2:=a bH (a c2 aI)
abbrev c3:=a a4 a4
abbrev f3:=a (a f1 f1) (a (a f2 c3) (a c3 c3))
abbrev f4:=my 2 5 0
abbrev c4:=a aL (c f4 f4)
abbrev f5:=my 2 11 5
abbrev f6:=my 2 22 9
abbrev f7:=my 2 43 16
abbrev f8:=my 2 87 33
abbrev f9:=a (a (a (a c4 (c f5 f5)) (c f6 f6)) (c f7 f7)) (c f8 f8)
abbrev gA:=my 2 11 1
abbrev gB:=a c4 (c gA gA)
abbrev c5:=a a3 aI
abbrev aV:=a bH c5
abbrev gC:=my 2 5 4
abbrev c6:=c gC a3
abbrev gD:=mz 4 6 1
abbrev bI:=b gD gD
abbrev gE:=a (g gC c6) bI
abbrev c7:=a gE gE
abbrev gF:=a (c gB aV) c7
abbrev bJ:=mz 3 21 1
abbrev gG:=b bJ bJ
abbrev c8:=mz 3 11 1
abbrev gH:=b c8 c8
abbrev gI:=my 2 3 2
abbrev bZ:=my 2 10 5
abbrev c9:=mz 2 10 1
abbrev gJ:=c c9 c9
abbrev dA:=Z 2 0 0 bG (U bG)
abbrev gK:=f dA dA
abbrev gL:=mz 4 5 1
abbrev gM:=my 4 6 3
abbrev dB:=mz 4 6 2
abbrev b0:=b gM dB
abbrev gN:=a (b gL gL) b0
abbrev gO:=j (a gF gF) (j (g (my 2 43 38) (a gG (a gH (k gI (g bZ gJ))))) (a (a (a (Z 1 0 1 (V (U aR)) (V (F 1 aR bW))) bI) (a (Z 2 0 0 (V (U aR)) (V gK)) bI)) (a gN gN)))
abbrev gP:=my 6 173 94
abbrev dC:=mz 2 22 1
abbrev dD:=c dC dC
abbrev gQ:=a (a gJ a2) dD
abbrev gR:=mz 2 11 1
abbrev dE:=c gR gR
abbrev aP:=mr 2 6
abbrev gS:=c aP bY
abbrev gT:=Z 1 0 1 a1 (U gS)
abbrev dF:=j (a gQ gQ) (j (a (a (a a3 a3) dE) dD) (a (a gT dE) dD))
abbrev aJ:=k aA aC
abbrev aW:=a aC aC
abbrev b1:=a (k aF aJ) aW
abbrev gU:=a aG aG
abbrev aX:=H 0 aB gU
abbrev a5:=a aS aS
abbrev gV:=a (a fM a5) aX
abbrev gW:=k aF aM
abbrev dG:=a gW aW
abbrev gX:=A 2 (a (a (j aG b1) aX) gV) (A 2 gV (A 2 aX (j dG dG)))
abbrev b2:=C 6 (B 3 gP (F 2 dF (C 1 dF dF))) (B 6 gP (D 3 gX gX))
abbrev bK:=c c9 bZ
abbrev dH:=m bK bK
abbrev gY:=b (mz 6 10 3) (my 6 10 5)
abbrev bL:=my 2 6 3
abbrev aD:=c bY bL
abbrev aK:=Y 3 0 0 aO (U aD)
abbrev gZ:=f aO aO
abbrev g0:=Z 2 0 0 (U (V (U aH))) (V (U aH))
abbrev g1:=Z 1 0 0 (U (V g0)) (V g0)
abbrev g2:=Z 1 0 0 bK (U (a g1 (c (mz 2 8 1) (my 2 8 4))))
abbrev dI:=m g2 g2
abbrev b3:=m bS aU
abbrev g3:=Z 1 0 1 a1 (U b3)
abbrev g4:=a g3 dE
abbrev g5:=j aV g4
abbrev dJ:=mr 2 4
abbrev g6:=c dJ bQ
abbrev a6:=Z 2 0 0 (U (V (U aH))) bG
abbrev g7:=e a6 a6
abbrev g8:=a (a bH a4) f0
abbrev dK:=c bJ gG
abbrev dL:=mz 3 5 1
abbrev g9:=c dL (b dL dL)
abbrev hA:=my 3 6 4
abbrev hB:=B 3 hA cU
abbrev hC:=X 3 0 0 bP (V aC)
abbrev dM:=a hC hC
abbrev dN:=c c8 gH
abbrev a7:=k aA aM
abbrev dO:=mz 3 3 3
abbrev hD:=X 0 0 0 (V dO) dO
abbrev aE:=b dO hD
abbrev hE:=e aE aE
abbrev aY:=a bE hE
abbrev a8:=Z 3 0 0 (V (U aC)) (V aE)
abbrev hF:=a dK (a aY (a a8 hE))
abbrev dP:=my 6 43 16
abbrev hG:=b dP (b dP dP)
abbrev hH:=C 3 (C 3 (a (a (f dH (f dH dH)) (a gY (H 0 aK (e gZ gZ)))) (f dI (f dI dI))) (c (j (D 1 g5 g5) (j (f aV aV) (a (a (e g6 (b (mz 3 4 3) (my 3 4 4))) (e g7 g7)) (b (my 4 11 11) (mz 4 11 4))))) (c (Y 43 0 0 (m g8 g8) (U (c (mz 2 86 1) (my 2 86 43)))) (g (mz 2 86 2) (a (a gU aX) (a aX aX)))))) (c (a (l (c dK dK) (a (H 3 (Z 0 0 0 (V (U g9)) (V (U g9))) (g hB dM)) (c dN dN))) (c hF hF)) (a hG hG))
abbrev hI:=H 0 aB a5
abbrev hJ:=a fL hI
abbrev dQ:=f hJ hJ
abbrev dR:=f dQ dQ
abbrev dS:=b (my 12 21 11) dR
abbrev hK:=Z 4 0 0 (V (U bE)) (V (U bE))
abbrev dT:=a hK hK
abbrev hL:=c bL bL
abbrev hM:=my 2 3 0
abbrev aZ:=a aB (c hM hM)
abbrev hN:=a hL aZ
abbrev hO:=c (mr 2 2) aH
abbrev dU:=Z 1 0 1 (V (U aH)) (U hO)
abbrev a9:=a dU aU
abbrev dV:=e (g dJ c1) (Z 1 0 0 (V (U a6)) (V (U a6)))
abbrev dW:=Z 0 0 0 (V (U aE)) (V (U aE))
abbrev hP:=a dW dW
abbrev hQ:=k aA aG
abbrev hR:=c (my 3 11 6) hQ
abbrev hS:=c hR hR
abbrev a0:=e hS hS
abbrev dX:=e (C 3 (c dT dT) (b (B 3 (mz 6 12 4) (F 3 hN (j (D 1 a9 a9) dV))) (f hP hP))) (b a0 a0)
abbrev bM:=a a7 aN
abbrev b4:=a aG bM
abbrev hT:=b (mz 3 7 3) (my 3 7 7)
abbrev dY:=a aJ hT
abbrev hU:=a b4 (a dY dY)
abbrev b5:=mz 3 5 2
abbrev dZ:=c b5 (b b5 b5)
abbrev hV:=mz 3 3 1
abbrev hW:=Z 6 0 0 (U (V (U hV))) aE
abbrev d0:=Z 6 0 0 (U (V (U hV))) hW
abbrev b6:=a aE aE
abbrev hX:=a d0 b6
abbrev b7:=m aE aE
abbrev hY:=a d0 b7
abbrev d1:=a (a (m dZ dZ) hX) (m hY (m d0 b6))
abbrev d2:=my 6 43 9
abbrev hZ:=my 2 6 6
abbrev d3:=mz 5 5 3
abbrev d4:=g (my 3 11 9) (a (b d3 (b d3 d3)) (e a8 a8))
abbrev d5:=my 3 5 0
abbrev h0:=a (c d5 (b d5 d5)) dW
abbrev d6:=e d4 (c h0 h0)
abbrev h1:=l (f (g (my 3 43 34) (g hU d1)) (b d2 (b d2 d2))) (a (e (D 3 (g (my 3 12 9) (b (my 4 12 6) (a aK (g hZ aS)))) (a (g hB b6) (b (mz 6 6 4) (f aO aK)))) d6) (e d6 d6))
abbrev d7:=j aV (a gT a4)
abbrev h2:=b (B 3 (my 6 43 34) (D 2 d7 (D 1 d7 d7))) (c d1 d1)
abbrev d8:=mz 3 21 2
abbrev bA:=b (mz 3 11 3) (my 3 11 11)
abbrev d9:=a hQ bA
abbrev eA:=a aW aW
abbrev eB:=b (mz 3 5 3) (my 3 5 5)
abbrev b8:=a eB aS
abbrev h3:=a b8 b8
abbrev h4:=a (a fN eA) h3
abbrev h5:=l (g (my 3 43 31) (a (g b4 (c d8 (b d8 d8))) (g d9 (a hY hX)))) (F 3 h4 (c (j (j b1 b1) (a b1 b8)) h4))
abbrev b9:=my 2 12 9
abbrev cA:=my 2 12 6
abbrev cB:=c (mz 2 12 1) cA
abbrev cC:=g bX aL
abbrev h6:=a cC fY
abbrev eC:=a (a (b (mz 3 9 1) (my 3 9 3)) (c b9 cB)) (a h6 h6)
abbrev h7:=j (a eC eC) (j eC (C 1 (my 2 44 32) (a (a (m g6 aD) cB) (c dC (my 2 22 11)))))
abbrev cD:=k aA aJ
abbrev cE:=b (my 3 21 19) (a (a cD cD) bA)
abbrev eD:=a (a (b (my 3 10 9) (a aJ aN)) aY) (a dN aY)
abbrev h8:=a (a cE (a aY aY)) eD
abbrev eE:=Z 1 0 0 (V (U a8)) (V (U a8))
abbrev h9:=my 3 4 2
abbrev bN:=c aY aY
abbrev iA:=C 3 (D 1 h7 h7) (B 3 (my 6 173 75) (l (c h8 h8) (l (c eD eD) (a (a (H 3 eE (X 15 0 3 (mz 6 6 3) (V (F 3 aZ (e (G 3 aA cT) (b h9 h9)))))) bN) (a bN bN)))))
abbrev bB:=c aD aZ
abbrev bC:=Z 3 0 0 (V (U aD)) (V bB)
abbrev iB:=H 0 b0 bC
abbrev iC:=my 5 12 3
abbrev iD:=b iC iC
abbrev iE:=b dB dB
abbrev eF:=D 1 iD (F 1 cB (a (g aP aN) iE))
abbrev iF:=a cE (c (my 3 22 11) aX)
abbrev iG:=c iF iF
abbrev iH:=b (B 3 (my 12 43 20) (A 2 (E 1 (e iB iB) eF) (E 1 eF eF))) (f iG iG)
abbrev iI:=c cE cE
abbrev iJ:=a bB bB
abbrev iK:=a cU aW
abbrev aQ:=a aO aO
abbrev eG:=e bB bB
abbrev iL:=k aD eG
abbrev cF:=a aL hL
abbrev iM:=f cF (f cF cF)
abbrev iN:=b (mz 6 11 3) iM
abbrev eH:=my 6 12 6
abbrev bO:=b (mz 6 12 3) eH
abbrev iO:=a (a (b (my 6 10 4) iL) iN) (b (my 6 22 10) (a iL bO))
abbrev iP:=mz 3 10 1
abbrev iQ:=f aG (b iP iP)
abbrev iR:=j iQ (f (a (F 1 (my 2 6 4) b3) (b bV bV)) eA)
abbrev eI:=g aD aK
abbrev eJ:=e b0 eI
abbrev iS:=a eJ bO
abbrev iT:=b iS iS
abbrev iU:=my 3 44 23
abbrev iV:=my 3 11 3
abbrev iW:=b iV iV
abbrev iX:=c iW iW
abbrev iY:=a iX iX
abbrev iZ:=A 6 (l iH iH) (l (b (l (f iI iI) (e (B 3 (my 11 12 6) (D 3 (g b9 iJ) (f iK (g b9 aQ)))) (e bN bN))) (f iO iO)) (b (D 1 (j iR iR) (g (a g4 (a c5 c5)) (a c7 c7))) (f (a iT iT) (c (g iU (c iU (a (a cW a5) (a a5 a5)))) (a iY iY)))))
abbrev t9:=J 55 (J 27 (J 18 (J 9 (J 2 (h (d (d (d (d (d (d o5 (d (h o6 o7) (i o8 o9))) (d (i pA pB) (h pC pD))) (d (d (i pE pF) (h pG pH)) (d (i pI pJ) (h pK pL)))) (d (d (d (i pM pN) (h pO pP)) (d (i pQ pR) (h pS pT))) (d (d (i pU pV) (h pW pX)) (d (h pY pZ) (d (h p0 p1) (i p2 p3)))))) (d (d (d (d (i p4 p5) (h p6 p7)) (d (i p8 p9) (h qA qB))) (d (d (i qC qD) (h qE qF)) (d (i qG qH) (h qI qJ)))) (d (d (d (i qK qL) (h qM qN)) (d (i qO qP) (h qQ qR))) (d (d (i qS qT) (h qU qV)) (d (h qW qX) (d (h qY qZ) (i q0 q1))))))) (d (d (d (d (d (i q2 q3) (h q4 q5)) (d (i q6 q7) (h q8 q9))) (d (d (i rA rB) (h rC rD)) (d (i rE rF) (h rG rH)))) (d (d (d (i rI rJ) (h rK rL)) (d (i rM rN) (h rO rP))) (d (d (i rQ rR) (h rS rT)) (d (h rU rV) (d (h rW rX) (i rY rZ)))))) (d (d (d (d (i r0 r1) (h r2 r3)) (d (i r4 r5) (h r6 r7))) (d (d (i r8 r9) (h sA sB)) (d (i sC sD) (h sE sF)))) (d (d (d (i sG sH) (h sI sJ)) (d (i sK sL) (h sM sN))) (d (d (i sO sP) (h sQ sR)) (d (h sS sT) (d (h sU sV) (i sW sX)))))))) (N (U (V (f f3 f3))))) (N (U (V (F 2 (c f9 f9) (C 1 gO gO)))))) (N (U (V b2)))) (N (U (V (U (C 9 b2 b2)))))) (N (U (V (U (A 15 (D 6 hH hH) (D 6 (A 6 (l (b dS dS) dX) (l dX dX)) (B 3 h1 h1)))))))) (N (U (V (U (D 24 (D 14 (C 5 (A 6 (l h2 h2) (B 3 h5 h5)) iA) (C 9 iA b2)) (D 12 iZ iZ))))))
abbrev i0:=e gY (g bK (c bK c4))
abbrev eK:=my 5 12 1
abbrev i1:=b (my 3 12 11) (a cD hT)
abbrev i2:=my 3 10 3
abbrev i3:=my 6 10 3
abbrev i4:=mz 6 6 2
abbrev i5:=b i4 i4
abbrev i6:=a (a (g b3 b0) i5) (a eI eI)
abbrev i7:=B 3 (my 22 24 12) (D 2 (a (e (f (a gW eB) (b i2 i2)) (b i3 i3)) (e eJ eJ)) (D 1 i6 i6))
abbrev i8:=E 3 (f (b (my 10 24 11) (a i0 i0)) (a (e d4 d4) (f (b eK (b eK eK)) (c i1 i1)))) i7
abbrev i9:=a a7 a7
abbrev jA:=a i9 bA
abbrev jB:=my 3 21 17
abbrev jC:=b jB jB
abbrev eL:=my 10 12 6
abbrev jD:=mz 6 10 2
abbrev jE:=a a9 aI
abbrev cG:=f aL aL
abbrev bD:=e aL cG
abbrev jF:=D 3 (a (b eL eL) (e iQ (b jD jD))) (f (F 3 (a (c cA cA) hN) (j (D 1 jE jE) (a dV (b (my 4 6 6) (mz 4 6 4))))) (a (b eH eH) (e (g hZ bD) i5)))
abbrev jG:=A 9 (l i8 i8) (A 6 (E 3 (e dS (f (b (my 6 21 11) dQ) (g jA (c jC jC)))) i7) (B 6 (my 24 44 23) (E 3 jF jF)))
abbrev jH:=D 15 jG jG
abbrev jI:=a eE eE
abbrev eM:=F 1 gI dU
abbrev jJ:=mz 3 6 2
abbrev jK:=c hA (b jJ jJ)
abbrev eN:=mz 3 12 2
abbrev jL:=c (my 3 12 8) (b eN eN)
abbrev eO:=a dM dM
abbrev eP:=E 3 (b (mz 21 24 11) (e dR dR)) (f (D 3 (a jI jI) (f (a (a (G 2 eM (Z 2 1 1 (V (U eM)) (V (U eM)))) jK) jL) (a eO eO))) (a a0 a0))
abbrev jM:=a (e (D 3 dT (f (C 3 eN iK) eO)) a0) (e a0 a0)
abbrev jN:=my 3 173 135
abbrev cH:=H 0 bS aM
abbrev jO:=j b4 (a (j eB cH) bA)
abbrev jP:=a b4 (a b8 bA)
abbrev eQ:=m c2 aI
abbrev jQ:=a eQ eQ
abbrev jR:=my 4 86 14
abbrev jS:=my 2 22 3
abbrev jT:=my 2 44 8
abbrev jU:=a (a gB (c jS jS)) (c jT jT)
abbrev jV:=D 2 (F 3 (b jN jN) (c (A 2 (a jO jP) (j jO (a (a dG bA) d9))) (a (a jP hU) (a (a jA (a bM bM)) (a h3 d9))))) (B 2 (my 6 173 57) (g (j (a (j aV (a (Z 1 0 1 a1 (U a9)) a2)) (a aV (a a2 a2))) (j (a f2 jQ) (a (a g3 a2) jQ))) (a (b jR jR) (c jU jU))))
abbrev jW:=D 10 (A 9 (l eP eP) (A 6 eP (D 3 jM jM))) (D 5 jV jV)
abbrev jX:=Z 1 0 0 (V (U (Z 2 0 0 (U (V (U aH))) aU))) (V (Z 3 0 0 (V g1) (V (U (k cS aB)))))
abbrev jY:=a jX jX
abbrev jZ:=k aH c2
abbrev eR:=a jZ jZ
abbrev j0:=g aP aI
abbrev j1:=m hW dZ
abbrev eS:=c j1 j1
abbrev j2:=mz 4 6 3
abbrev cI:=my 5 6 3
abbrev cJ:=b cI (b cI cI)
abbrev j3:=b bD bD
abbrev j4:=k cI (Z 15 0 0 (V (U j3)) (V (U j3)))
abbrev eT:=my 5 9 5
abbrev eU:=my 7 9 4
abbrev j5:=b eU eU
abbrev cK:=a aQ aQ
abbrev j6:=f cK cK
abbrev cL:=Z 2 1 0 (V (U aF)) (V aB)
abbrev cM:=a cL hD
abbrev eV:=a cH aW
abbrev eW:=a aS aN
abbrev j7:=a eW eW
abbrev j8:=a bD (b (mz 5 6 5) (my 5 6 6))
abbrev j9:=b (mz 5 12 5) (my 5 12 12)
abbrev kA:=e (e aT aT) bC
abbrev kB:=a (a bD bD) j8
abbrev kC:=e aD (e aJ aJ)
abbrev kD:=a kC kC
abbrev kE:=G 2 cL (Z 2 1 1 (V (U cL)) (V (U cL)))
abbrev kF:=g (my 3 5 3) bE
abbrev eX:=Z 7 0 0 (V (U kF)) (V (U kF))
abbrev eY:=a eX eX
abbrev kG:=G 1 aH dU
abbrev kH:=C 1 aR kG
abbrev kI:=b (my 3 4 3) aJ
abbrev kJ:=E 1 eX (c (k kH (c aJ aJ)) (e kI kI))
abbrev kK:=E 2 (f eY eY) (E 1 kJ kJ)
abbrev kL:=e a7 a7
abbrev kM:=my 6 21 8
abbrev kN:=f (j (b (my 6 10 10) (mz 6 10 6)) (H 1 kL (e (g aP aD) aN))) (b kM kM)
abbrev kO:=c b5 cC
abbrev kP:=a kO kO
abbrev kQ:=F 2 aP (C 1 aP aP)
abbrev kR:=g bL aI
abbrev kS:=a aG dY
abbrev kT:=b (my 6 21 15) (f kS kS)
abbrev kU:=e aK aK
abbrev kV:=a (b (my 6 10 6) (k aD kU)) iN
abbrev kW:=f kV kV
abbrev cN:=my 3 5 2
abbrev kX:=c cN (b cN cN)
abbrev kY:=m kX kX
abbrev kZ:=f kY kY
abbrev k0:=f aQ aQ
abbrev k1:=g b9 k0
abbrev eZ:=b (mz 3 12 3) (my 3 12 12)
abbrev k2:=Z 3 0 0 (V (U aC)) (V (U aC))
abbrev k3:=c j2 (c aK aK)
abbrev k4:=a (Z 11 1 0 (V (U (B 1 gM (F 1 (my 2 6 5) cH)))) (V (U bU))) (Z 12 0 0 (V (U bU)) (V (U bU)))
abbrev k5:=c aP bL
abbrev k6:=e c6 c6
abbrev k7:=a k6 k6
abbrev k8:=e cC cC
abbrev k9:=my 4 6 1
abbrev lA:=e (H 1 k8 (g a9 (b k9 k9))) (f bM bM)
abbrev lB:=my 3 21 13
abbrev lC:=B 6 (D 3 (a (b eL (e kZ kZ)) (f (b k1 k1) eY)) (D 2 (a (C 1 (g cA eZ) (a (k kH (c aM aM)) (e k2 k2))) (a k3 k3)) (j k4 k4))) (B 3 (D 2 (f (g (m (m k5 aD) cB) (b (my 3 24 16) (mz 3 24 2))) (a k7 k7)) (j lA lA)) (e (f (Y 21 3 0 (C 3 lB (l aG (l a7 kQ))) (U (b lB (g (my 2 21 15) (a bH eQ))))) kT) kW))
abbrev e0:=A 9 lC lC
abbrev lD:=my 22 192 78
abbrev lE:=my 3 4 1
abbrev lF:=c aR fQ
abbrev lG:=e lF lF
abbrev e1:=a lG lG
abbrev cO:=a e1 e1
abbrev lH:=a cO cO
abbrev e2:=mz 4 12 1
abbrev e3:=a b3 aI
abbrev lI:=a a6 a6
abbrev e4:=a lI lI
abbrev lJ:=a e4 e4
abbrev lK:=a (a e3 e4) lJ
abbrev lL:=b e2 (my 4 12 3)
abbrev lM:=a (a iJ lL) (b (mz 4 24 1) (my 4 24 6))
abbrev lN:=H 0 bB eG
abbrev lO:=a bC bC
abbrev lP:=a lO lO
abbrev e5:=j (g (j lK lK) (a lM lM)) (a (a (a (g e3 lL) bO) (a lN lN)) (a lP lP))
abbrev lQ:=D 3 (j (a (a (a (a (e bW (b lE lE)) bI) e1) cO) lH) (a (a (a (a (Z 1 1 0 (V (U kG)) (V gK)) bI) (b e2 e2)) cO) lH)) e5
abbrev lR:=mz 3 7 1
abbrev lS:=a (g aR dA) (b lR lR)
abbrev lT:=f lS lS
abbrev lU:=e lT lT
abbrev lV:=a lU lU
abbrev lW:=a lV lV
abbrev lX:=mz 4 48 1
abbrev e6:=my 3 6 1
abbrev lY:=c kR (c e6 (b e6 e6))
abbrev lZ:=a lY lY
abbrev l0:=a lZ lZ
abbrev l1:=a cM aN
abbrev l2:=a eW eZ
abbrev l3:=c (C 3 (mz 3 48 2) (j (j eV eV) (a l1 a5))) (b (my 3 48 42) (a l2 l2))
abbrev e7:=my 5 24 5
abbrev l4:=b e7 e7
abbrev l5:=c e7 (b l4 l4)
abbrev l6:=a l5 l5
abbrev l7:=a (m gS aI) aQ
abbrev l8:=a l7 lJ
abbrev l9:=a l1 eA
abbrev mA:=mz 3 12 1
abbrev mB:=c (a i9 hI) (a (b mA mA) (g (my 2 12 7) eR))
abbrev mC:=a mB mB
abbrev mD:=D 5 (B 6 (a lW lW) (D 6 (a (g (my 3 48 44) (b (my 4 48 12) (b lX lX))) (a l0 l0)) (l l3 l3))) (F 5 (a l6 l6) (c (B 5 (my 5 96 76) (D 3 (j l8 l8) (j (j l9 l9) (a (a (a cM aW) eZ) j7)))) (g (my 3 96 52) (a mC mC))))
abbrev mE:=D 33 (A 36 (A 18 (A 9 (D 6 (c (b (D 3 (a jY jY) (D 3 (a eR eR) (j (j j0 j0) (a cH aN)))) (a (e eS eS) (e eS (e (b j2 (f aZ aZ)) cJ)))) (a (e j4 j4) (e (c eT (b eT (b eT (k bX (e cG cG))))) (b eU (b j5 j5))))) (B 3 (b (D 3 (g (my 2 24 18) j6) (f (j (j cM cM) eV) j7)) (f (a j8 j9) (a kA kA))) (F 3 (c (my 5 24 15) (b kB kB)) (B 3 (a kD kD) (g (a (a kE jK) jL) (a (a b7 b7) (a b7 b6))))))) (B 5 (E 2 kK kK) (B 3 (E 1 kN kN) (e (f (l (f kP kP) (B 3 (my 6 11 8) (H 3 kL (e kQ kR)))) kT) kW)))) e0) (A 18 e0 e0)) (B 22 (B 11 lD (B 11 lD (D 6 lQ (D 3 e5 e5)))) (A 11 mD mD))
abbrev e8:=mz 6 21 3
abbrev e9:=a (c bZ bZ) cF
abbrev mF:=b e8 (b e8 (f e9 (f e9 e9)))
abbrev cP:=Z 2 0 0 c1 (U a3)
abbrev mG:=m hO aU
abbrev mH:=a (E 3 (g (my 2 9 6) (f cP cP)) (D 3 cP (A 2 (e (c dJ bT) fI) (D 1 mG mG)))) (e (b (my 3 9 6) bF) (f cP (b (my 6 9 6) (mz 6 9 4))))
abbrev fA:=my 9 11 8
abbrev mI:=b fA (e (g cR bR) (g cR (f bR bR)))
abbrev fB:=l (c mF (b e8 mF)) (b (B 3 (my 9 22 16) mH) (a mI mI))
abbrev fC:=C 3 fB fB
abbrev cQ:=D 6 fC fC
abbrev fD:=my 3 21 7
abbrev mJ:=g bJ (c fD (b fD fD))
abbrev mK:=f mJ (g bJ mJ)
abbrev mL:=b fA fA
abbrev mM:=b mL mL
abbrev mN:=k aZ eG
abbrev mO:=e mN mN
abbrev mP:=my 3 24 6
abbrev fE:=e bC bC
abbrev mQ:=mz 5 6 1
abbrev mR:=e (f (a (f k5 aT) (b mQ mQ)) fE) (f iD bO)
abbrev mS:=E 2 (D 1 (a mO mO) (f (g l7 (b mP mP)) (a fE fE))) (E 1 mR mR)
abbrev mT:=my 6 21 14
abbrev mU:=my 6 11 7
abbrev mV:=H 3 cJ (Z 6 0 3 (V (U aS)) (V (F 3 (my 3 6 3) kE)))
abbrev fF:=mz 5 7 3
abbrev fG:=my 5 43 29
abbrev mW:=b fG (b fG fG)
abbrev fH:=c mW mW
abbrev mX:=E 12 cQ (B 6 (B 3 mS mS) (f (f (B 6 (a (b mT mT) (a (b mU mU) iM)) (l (l (e cJ cJ) mV) (a mV (g (my 3 11 10) (H 0 (g cN a8) (b fF (b fF fF))))))) fH) (f fH fH)))
abbrev mY:=my 10 192 78
abbrev mZ:=my 4 48 34
abbrev m0:=k aA cD
abbrev m1:=g (my 2 12 8) (a m0 m0)
abbrev m2:=a m1 m1
abbrev m3:=a (a e3 aQ) cK
abbrev m4:=C 2 (b mZ (a m2 m2)) (B 2 mZ (C 1 m3 m3))
abbrev m5:=my 2 48 12
abbrev m6:=my 2 24 6
abbrev m7:=my 2 12 3
abbrev m8:=my 2 6 0
abbrev m9:=a (a (m a9 aI) aQ) cK
abbrev nA:=a (H 0 aK kU) bO
abbrev nB:=a nA nA
abbrev nC:=l (A 2 m4 m4) (b (F 3 (a (c m5 m5) (a (c m6 m6) (a (c m7 m7) (a aZ (c m8 m8))))) (j (C 1 m9 m9) (a (a (a dV iE) k0) j6))) (a nB nB))
abbrev nD:=D 14 (b lQ (b mY mY)) (D 7 nC nC)
abbrev nE:=my 5 24 19
abbrev nF:=a (H 0 cG (H 0 aL k8)) j9
abbrev nG:=a aT aT
abbrev nH:=B 1 nE (f (c (mr 2 24) (mz 2 24 1)) (a nG nG))
abbrev nI:=F 2 (b nE (b nF nF)) (C 1 nH nH)
abbrev nJ:=A 2 nI nI
abbrev nK:=A 4 nJ nJ
abbrev nL:=A 8 nK nK
abbrev nM:=D 16 nL nL
lemma vN:M 173 192 15 629 120 0 15958 0 0 0 0:=K 408 (J 110 t9 (N (U (V (U (B 50 (D 30 jH jH) (D 25 jW jW))))))) (N (V (U (D 207 (D 96 mE (A 48 (A 24 (E 12 cQ cQ) (E 12 cQ (D 6 fC (C 3 fB (l (b mK mK) (b mH (a mM mM))))))) (A 24 mX mX))) (D 102 mE (B 64 (D 19 nD nD) (D 32 nM nM)))))))


theorem first0 : Masked.Aug Masked.firstMask 33 31 3 28 1 0 363 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vM

theorem second1 : Masked.Aug Masked.secondMask 173 192 15 629 120 0 15958 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact vN

end CriticalTensor.GapTransfers.SeedsUpper50X92

/- # Upper unit start at deficit 50 and shift 92 -/

namespace CriticalTensor.GapTransfers

theorem upper_50_92 : Spans 192 206 395 19751 := by
  refine upper_cyclic29 (d:=50) (x:=92) (y:=106)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper50X92.second1
  exact upper_head29 (N:=33) (B:=31) (h:=3) (R:=28) (g:=1)
    (t:=6) (r:=15) (G:=391) (p:=8) (X:=15) 6 38 85
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper50X92.first0

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsUpper54X74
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
abbrev c:=@I 0
abbrev d:=@D 0
abbrev e:=@C 0
abbrev f:=@A 1
abbrev g:=@J 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@K 0
abbrev k:=@A 2
abbrev l:=@G 0
abbrev m:=@A 3
abbrev n:=@H 0
abbrev o:=@L 0
abbrev p:=@E 3
abbrev q:=@C 3
abbrev r:=@C 2
abbrev s:=@D 3

lemma wR:M 1 3 3 0 1 0 0 1 0 0 0:=P rfl
lemma wS:M 2 1 2 0 0 2 0 1 1 0 0:=Q rfl
lemma wT:M 2 1 2 0 0 2 0 1 1 1 0:=Q rfl
abbrev b1:=mz 2 2 2
abbrev eA:=my 2 3 1
lemma wU:M 1 2 3 0 2 0 0 1 0 3 0:=P rfl
abbrev eB:=d eA eA
lemma wV:M 3 1 3 0 1 4 0 1 0 5 0:=Q rfl
lemma wW:M 3 1 3 0 1 4 0 1 0 6 0:=Q rfl
lemma wX:M 3 1 3 0 1 4 0 1 0 7 0:=Q rfl
lemma wY:M 3 1 3 0 1 4 0 1 0 8 0:=Q rfl
lemma wZ:M 3 1 3 0 1 4 0 1 0 9 0:=Q rfl
lemma w0:M 3 1 3 0 1 4 0 1 0 10 0:=Q rfl
lemma w1:M 3 1 3 0 1 4 0 1 0 11 0:=Q rfl
lemma w2:M 3 1 3 0 1 4 0 1 0 12 0:=Q rfl
lemma w3:M 3 1 3 0 1 4 0 1 0 13 0:=Q rfl
lemma w4:M 3 1 3 0 1 4 0 1 0 14 0:=Q rfl
lemma w5:M 3 1 3 0 1 4 0 1 0 15 0:=Q rfl
lemma w6:M 3 1 3 0 0 4 1 1 0 16 0:=Q rfl
lemma w7:M 1 6 3 0 6 0 0 1 0 17 0:=P rfl
abbrev eC:=mz 3 6 2
lemma w8:M 1 3 3 0 3 0 0 1 0 23 0:=P rfl
abbrev bH:=mz 3 3 2
abbrev eD:=b bH bH
lemma w9:M 1 2 3 0 2 0 0 1 0 26 0:=P rfl
lemma xA:M 3 1 3 0 1 4 0 1 0 28 0:=Q rfl
lemma xB:M 3 1 3 0 1 4 0 1 0 29 0:=Q rfl
lemma xC:M 3 1 3 0 1 4 0 1 0 30 0:=Q rfl
lemma xD:M 3 1 3 0 1 4 0 1 0 31 0:=Q rfl
lemma xE:M 3 1 3 0 1 4 0 1 0 32 0:=Q rfl
lemma xF:M 3 1 3 0 1 4 0 1 0 33 0:=Q rfl
lemma xG:M 3 1 3 0 1 4 0 1 0 34 0:=Q rfl
lemma xH:M 3 1 3 0 1 4 0 1 0 35 0:=Q rfl
lemma xI:M 3 1 3 0 1 4 0 1 0 36 0:=Q rfl
lemma xJ:M 3 1 3 0 1 4 0 1 0 37 0:=Q rfl
lemma xK:M 3 1 3 0 1 4 0 1 0 38 0:=Q rfl
lemma xL:M 3 1 3 0 0 4 1 1 0 39 0:=Q rfl
abbrev xM:=g (c w7 (N (V (b eC eC)))) (g (c w8 (N (V eD))) (g (c w9 (N eB)) (g xA (g xB (g xC (g xD (g xE (g xF (g xG (g xH (g xI (g xJ (g xK xL)))))))))))))
abbrev xN:=g (g (c wR (g (j (g wS wT) (N (V (U b1)))) (N (U eA)))) (g (c wU (N eB)) (g wV (g wW (g wX (g wY (g wZ (g w0 (g w1 (g w2 (g w3 (g w4 (g w5 w6))))))))))))) xM
lemma xO:M 3 1 2 0 0 3 0 1 3 0 0:=Q rfl
lemma xP:M 3 1 2 0 0 3 0 1 3 1 0:=Q rfl
abbrev iA:=mz 2 3 2
lemma xQ:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma xR:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
abbrev eE:=my 3 6 4
abbrev cQ:=mz 3 5 2
abbrev aG:=mz 2 5 1
abbrev bI:=X 0 0 0 b1 (V b1)
lemma aB:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aM:=l bI aB
abbrev aV:=h aG aM
abbrev iB:=d cQ aV
abbrev aD:=mr 2 3
abbrev aA:=mz 2 3 1
abbrev a7:=i aB aB
abbrev aP:=n aB a7
abbrev iC:=l aA aP
abbrev eF:=l aA (l aA iC)
abbrev b2:=a aV aV
abbrev iD:=mz 5 5 5
abbrev b3:=e aM aM
abbrev iE:=i b3 b3
abbrev eG:=a (X 0 0 0 (V iD) iD) (a iE iE)
lemma xU:M 1 3 3 0 4 0 1 1 9 0 0:=P rfl
lemma xV:M 1 3 3 0 4 1 0 1 10 0 0:=P rfl
lemma xW:M 1 3 3 0 4 0 1 1 11 0 0:=P rfl
lemma xX:M 1 3 3 0 4 0 1 1 12 0 0:=P rfl
lemma xY:M 1 3 3 0 4 0 1 1 13 0 0:=P rfl
lemma xZ:M 1 3 3 0 4 0 1 1 14 0 0:=P rfl
lemma x0:M 1 3 3 0 4 0 1 1 15 0 0:=P rfl
lemma x1:M 1 3 3 0 4 1 0 1 16 0 0:=P rfl
lemma x2:M 1 3 3 0 4 0 1 1 17 0 0:=P rfl
lemma x3:M 1 3 3 0 4 1 0 1 18 0 0:=P rfl
lemma x4:M 1 3 3 0 4 0 1 1 19 0 0:=P rfl
abbrev cR:=mz 3 3 3
abbrev iF:=X 0 0 0 (V cR) cR
abbrev aQ:=b cR iF
abbrev a8:=mz 3 3 1
abbrev iG:=b a8 a8
abbrev iH:=Z 6 0 0 (V (U iG)) (V (U iG))
abbrev iI:=o aQ (a iH iH)
abbrev eH:=mz 11 11 1
abbrev cS:=mz 5 5 2
abbrev eI:=n (b b1 b1) aB
abbrev bJ:=mz 2 2 1
abbrev aR:=Z 2 0 0 (U (V (U bJ))) bI
abbrev eJ:=b cS (Z 3 0 0 (V (U eI)) (V (l aR (X 6 0 0 (V a8) a8))))
abbrev iJ:=i eJ eJ
abbrev iK:=a iJ iJ
abbrev bK:=mr 2 4
abbrev cT:=mz 2 4 1
abbrev b4:=d bK cT
abbrev b5:=my 2 4 2
abbrev cU:=d cT b5
abbrev iL:=my 2 4 1
abbrev iM:=Z 2 0 0 (V (U cU)) (V (U (d iL iL)))
abbrev iN:=E 1 b2 (B 1 (my 4 10 4) (l b4 (i iM iM)))
lemma x6:M 2 1 2 0 0 2 0 1 20 0 0:=Q rfl
lemma x7:M 2 1 2 0 0 2 0 1 20 1 0:=Q rfl
lemma x8:M 2 1 2 0 0 2 0 1 22 0 0:=Q rfl
lemma x9:M 2 1 2 0 0 2 0 1 22 1 0:=Q rfl
lemma yA:M 2 1 2 0 0 2 0 1 24 0 0:=Q rfl
lemma yB:M 2 1 2 0 0 2 0 1 24 1 0:=Q rfl
lemma yC:M 3 2 1 0 0 0 3 1 26 0 0:=R rfl
lemma yD:M 3 2 1 0 0 0 3 1 26 0 1:=R rfl
lemma yE:M 2 2 1 0 0 0 2 1 29 0 0:=R rfl
lemma yF:M 2 2 1 0 0 0 2 1 29 0 1:=R rfl
lemma yG:M 3 1 2 0 0 3 0 1 31 0 0:=Q rfl
lemma yH:M 3 1 2 0 0 3 0 1 31 1 0:=Q rfl
lemma yI:M 2 1 2 0 0 2 0 1 34 0 0:=Q rfl
lemma yJ:M 2 1 2 0 0 2 0 1 34 1 0:=Q rfl
lemma yK:M 2 1 2 0 0 2 0 1 36 0 0:=Q rfl
lemma yL:M 2 1 2 0 0 2 0 1 36 1 0:=Q rfl
lemma yM:M 3 2 1 0 0 0 3 1 38 0 0:=R rfl
lemma yN:M 3 2 1 0 0 0 3 1 38 0 1:=R rfl
abbrev eK:=mr 2 2
abbrev eL:=d eK bJ
abbrev eM:=mz 2 8 1
abbrev iO:=d eM eM
abbrev cV:=mz 2 11 1
abbrev bL:=d cV cV
abbrev iP:=D 1 aD aD
abbrev eN:=E 2 aD iP
abbrev cW:=G 3 aA (G 3 aA (G 3 aA eN))
abbrev eO:=mz 6 8 3
abbrev iQ:=n cW (b eO eO)
abbrev iR:=mz 10 10 1
abbrev aW:=my 2 6 3
abbrev cX:=d aW aW
abbrev bM:=a aM cX
abbrev iS:=e bM bM
abbrev eP:=mz 3 9 2
abbrev iT:=b eP eP
abbrev iU:=d (my 3 9 6) iT
abbrev iV:=my 2 3 2
abbrev eQ:=Z 1 0 1 (V (U bJ)) (U eL)
abbrev iW:=my 2 3 0
abbrev aS:=a aB (d iW iW)
abbrev iX:=my 6 8 4
abbrev cY:=l aS (b eO iX)
abbrev iY:=i cY cY
lemma yU:M 2 2 1 0 0 0 2 1 41 0 0:=R rfl
lemma yV:M 2 2 1 0 0 0 2 1 41 0 1:=R rfl
lemma yW:M 2 2 1 0 0 0 2 1 43 0 0:=R rfl
lemma yX:M 2 2 1 0 0 0 2 1 43 0 1:=R rfl
lemma yY:M 3 2 1 0 0 0 3 1 45 0 0:=R rfl
lemma yZ:M 3 2 1 0 0 0 3 1 45 0 1:=R rfl
lemma y0:M 2 2 1 0 0 0 2 1 48 0 0:=R rfl
lemma y1:M 2 2 1 0 0 0 2 1 48 0 1:=R rfl
lemma y2:M 2 2 1 0 0 0 2 1 50 0 0:=R rfl
lemma y3:M 2 2 1 0 0 0 2 1 50 0 1:=R rfl
lemma y4:M 2 2 1 0 0 0 2 1 52 0 0:=R rfl
lemma y5:M 2 2 1 0 0 0 2 1 52 0 1:=R rfl
lemma y6:M 2 1 2 0 0 2 0 1 54 0 0:=Q rfl
lemma y7:M 2 1 2 0 0 2 0 1 54 1 0:=Q rfl
lemma y8:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma y9:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma zA:M 2 1 2 0 0 2 0 1 58 0 0:=Q rfl
lemma zB:M 2 1 2 0 0 2 0 1 58 1 0:=Q rfl
lemma zC:M 2 2 1 0 0 0 2 1 60 0 0:=R rfl
lemma zD:M 2 2 1 0 0 0 2 1 60 0 1:=R rfl
lemma zE:M 2 2 1 0 0 0 2 1 62 0 0:=R rfl
lemma zF:M 2 2 1 0 0 0 2 1 62 0 1:=R rfl
lemma zG:M 2 1 2 0 0 2 0 1 64 0 0:=Q rfl
lemma zH:M 2 1 2 0 0 2 0 1 64 1 0:=Q rfl
lemma zI:M 3 2 1 0 0 0 3 1 66 0 0:=R rfl
lemma zJ:M 3 2 1 0 0 0 3 1 66 0 1:=R rfl
lemma zK:M 3 2 1 0 0 0 3 1 69 0 0:=R rfl
lemma zL:M 3 2 1 0 0 0 3 1 69 0 1:=R rfl
lemma zM:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma zN:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma zO:M 2 2 1 0 0 0 2 1 74 0 0:=R rfl
lemma zP:M 2 2 1 0 0 0 2 1 74 0 1:=R rfl
lemma zQ:M 2 2 1 0 0 0 2 1 76 0 0:=R rfl
lemma zR:M 2 2 1 0 0 0 2 1 76 0 1:=R rfl
lemma zS:M 2 2 1 0 0 0 2 1 78 0 0:=R rfl
lemma zT:M 2 2 1 0 0 0 2 1 78 0 1:=R rfl
lemma zU:M 2 1 2 0 0 2 0 1 80 0 0:=Q rfl
lemma zV:M 2 1 2 0 0 2 0 1 80 1 0:=Q rfl
abbrev iZ:=mz 2 20 1
abbrev i0:=d iZ iZ
abbrev eR:=mz 2 10 1
abbrev cZ:=d eR eR
abbrev b6:=mr 2 5
abbrev eS:=D 1 b6 b6
abbrev bN:=mz 2 6 1
abbrev aH:=d bN bN
abbrev eT:=d eP iT
abbrev i1:=Z 6 0 0 (U (V (U a8))) eT
abbrev c0:=d cQ (b cQ cQ)
abbrev i2:=a c0 c0
abbrev b7:=mz 3 21 2
abbrev i3:=d b7 (b b7 b7)
abbrev i4:=a (o i1 i2) i3
abbrev aX:=d aG aG
abbrev c1:=o (d b6 aG) aX
abbrev i5:=my 3 20 8
abbrev i6:=mz 5 21 1
abbrev i7:=b i6 i6
abbrev i8:=a (e (a c1 cZ) (b i5 i5)) i7
abbrev aF:=a a7 a7
abbrev eU:=b (mz 3 10 3) (my 3 10 10)
abbrev i9:=o aX aX
abbrev c2:=a i9 cZ
abbrev jA:=e c2 c2
abbrev eV:=my 10 20 5
abbrev jB:=b (mz 5 8 5) (my 5 8 8)
abbrev jC:=b (my 5 10 9) (n aM jB)
abbrev aE:=Z 3 0 0 (V (U aA)) (V aB)
abbrev aY:=l aA aE
abbrev c3:=l aD aY
abbrev bO:=my 2 4 3
abbrev eW:=d bO cU
abbrev jD:=Z 7 0 0 (V (U eW)) (V (Z 3 0 0 (V (U aE)) (V (U eD))))
abbrev jE:=l c3 (i jD jD)
abbrev eX:=mz 10 11 3
abbrev jF:=b eX (b eX eX)
abbrev z5:=I 7 (I 5 (I 2 (I 1 xN (g (J 1 (g (c (g (j (g xO xP) (N (U (V (U iA))))) (N (U bH))) (j (g (j xQ xR) (N (U (V iA)))) (N (V (U bH))))) (N (U (V (U (Z 6 0 0 (V (U eE)) (V (i iB iB)))))))) (N (V (U (h (l aD eF) (d b2 b2)))))) (N (V (U (h (my 3 21 15) (b (my 5 21 13) eG))))))) (J 2 (g (g (c (c xU (c xV xW)) (c xX (c xY (c xZ (c x0 (c x1 (c x2 (c x3 x4)))))))) (N (U (V (U (d iI iI)))))) (N (V (U (b eH (b eH eH)))))) (N (V (U (r iK (f iN iN))))))) (J 1 (j (g (J 3 (J 1 (c (c (g x6 x7) (c (g x8 x9) (c (g yA yB) (j yC yD)))) (c (c (j yE yF) (g yG yH)) (c (g yI yJ) (c (g yK yL) (j yM yN))))) (N (U (V (U (o (o eL iO) bL)))))) (N (U (V (U (m (b (my 6 10 10) (mz 6 10 6)) iQ)))))) (N (U (V (U (n (b iR iR) (e bM (e iS iS)))))))) (N (U (V (U (mz 20 21 11)))))) (N (U (V (U (i (e (Z 3 0 1 iU (U (l (E 1 iV eQ) iU))) (b (my 6 20 9) (a cY cY))) (b (my 12 20 9) (i iY iY))))))))) (J 3 (J 2 (g (j (J 2 (c (c (c (j yU yV) (c (j yW yX) (j yY yZ))) (c (c (j y0 y1) (j y2 y3)) (c (j y4 y5) (c (g y6 y7) (c (j y8 y9) (g zA zB)))))) (c (c (j zC zD) (c (j zE zF) (c (g zG zH) (j zI zJ)))) (c (j zK zL) (c (j zM zN) (c (j zO zP) (c (j zQ zR) (c (j zS zT) (g zU zV)))))))) (N (U (V (k i0 (Z 0 0 2 cZ (U (o eS aH)))))))) (N (U (V (U (my 4 41 24)))))) (N (U (V (U (e i4 i4)))))) (N (U (V (U (B 2 (my 10 41 16) (C 1 i8 i8))))))) (N (U (V (U (k (e (h (a (n (d aD (ml 2 3 0 3 2 0)) aF) eU) (b (mz 8 20 7) (e jA jA))) (b eV (b eV eV))) (i (k (i jC jC) (F 1 jE jE)) (i jF jF))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma z6:M 83 3 1 0 1 0 83 1 82 0 0:=R rfl
lemma z8:M 1 2 2 0 1 1 0 1 82 1 1:=P rfl
lemma z9:M 1 2 2 0 1 1 0 1 83 1 1:=P rfl
lemma Aa:M 1 2 2 0 1 1 0 1 84 1 1:=P rfl
lemma Ab:M 1 2 2 0 1 0 1 1 85 1 1:=P rfl
lemma Ac:M 1 2 2 0 1 1 0 1 86 1 1:=P rfl
lemma Ad:M 1 2 2 0 1 0 1 1 87 1 1:=P rfl
lemma Ae:M 1 2 2 0 1 1 0 1 88 1 1:=P rfl
lemma Af:M 1 2 2 0 1 0 1 1 89 1 1:=P rfl
lemma Ag:M 1 2 2 0 1 1 0 1 90 1 1:=P rfl
lemma Ah:M 1 2 2 0 1 1 0 1 91 1 1:=P rfl
lemma Ai:M 1 2 2 0 1 0 1 1 92 1 1:=P rfl
lemma Aj:M 1 2 2 0 1 1 0 1 93 1 1:=P rfl
lemma Ak:M 1 2 2 0 1 1 0 1 94 1 1:=P rfl
lemma Al:M 1 2 2 0 1 1 0 1 95 1 1:=P rfl
lemma Am:M 1 2 2 0 1 1 0 1 96 1 1:=P rfl
lemma An:M 1 2 2 0 1 1 0 1 97 1 1:=P rfl
lemma Ao:M 1 2 2 0 1 0 1 1 98 1 1:=P rfl
lemma Ap:M 1 2 2 0 1 1 0 1 99 1 1:=P rfl
lemma Aq:M 1 2 2 0 1 0 1 1 100 1 1:=P rfl
lemma Ar:M 1 2 2 0 1 1 0 1 101 1 1:=P rfl
lemma As:M 1 2 2 0 1 1 0 1 102 1 1:=P rfl
lemma At:M 1 2 2 0 1 0 1 1 103 1 1:=P rfl
lemma Au:M 1 2 2 0 1 1 0 1 104 1 1:=P rfl
lemma Av:M 1 2 2 0 1 1 0 1 105 1 1:=P rfl
lemma Aw:M 1 2 2 0 1 1 0 1 106 1 1:=P rfl
lemma Ax:M 1 2 2 0 1 1 0 1 107 1 1:=P rfl
lemma Ay:M 1 2 2 0 1 0 1 1 108 1 1:=P rfl
lemma Az:M 1 2 2 0 1 1 0 1 109 1 1:=P rfl
lemma AA:M 1 2 2 0 1 0 1 1 110 1 1:=P rfl
lemma AB:M 1 2 2 0 1 1 0 1 111 1 1:=P rfl
lemma AC:M 1 2 2 0 1 1 0 1 112 1 1:=P rfl
lemma AD:M 1 2 2 0 1 1 0 1 113 1 1:=P rfl
lemma AE:M 1 2 2 0 1 0 1 1 114 1 1:=P rfl
lemma AF:M 1 2 2 0 1 1 0 1 115 1 1:=P rfl
lemma AG:M 1 2 2 0 1 1 0 1 116 1 1:=P rfl
lemma AH:M 1 2 2 0 1 1 0 1 117 1 1:=P rfl
lemma AI:M 1 2 2 0 1 0 1 1 118 1 1:=P rfl
lemma AJ:M 1 2 2 0 1 1 0 1 119 1 1:=P rfl
lemma AK:M 1 2 2 0 1 0 1 1 120 1 1:=P rfl
lemma AL:M 1 2 2 0 1 1 0 1 121 1 1:=P rfl
lemma AM:M 1 2 2 0 1 0 1 1 122 1 1:=P rfl
lemma AN:M 1 2 2 0 1 1 0 1 123 1 1:=P rfl
lemma AO:M 1 2 2 0 1 0 1 1 124 1 1:=P rfl
lemma AP:M 1 2 2 0 1 1 0 1 125 1 1:=P rfl
lemma AQ:M 1 2 2 0 1 1 0 1 126 1 1:=P rfl
lemma AR:M 1 2 2 0 1 1 0 1 127 1 1:=P rfl
lemma AS:M 1 2 2 0 1 1 0 1 128 1 1:=P rfl
lemma AT:M 1 2 2 0 1 0 1 1 129 1 1:=P rfl
lemma AU:M 1 2 2 0 1 1 0 1 130 1 1:=P rfl
lemma AV:M 1 2 2 0 1 0 1 1 131 1 1:=P rfl
lemma AW:M 1 2 2 0 1 1 0 1 132 1 1:=P rfl
lemma AX:M 1 2 2 0 1 1 0 1 133 1 1:=P rfl
lemma AY:M 1 2 2 0 1 0 1 1 134 1 1:=P rfl
lemma AZ:M 1 2 2 0 1 1 0 1 135 1 1:=P rfl
lemma A0:M 1 2 2 0 1 0 1 1 136 1 1:=P rfl
lemma A1:M 1 2 2 0 1 1 0 1 137 1 1:=P rfl
lemma A2:M 1 2 2 0 1 1 0 1 138 1 1:=P rfl
lemma A3:M 1 2 2 0 1 0 1 1 139 1 1:=P rfl
lemma A4:M 1 2 2 0 1 1 0 1 140 1 1:=P rfl
lemma A5:M 1 2 2 0 1 0 1 1 141 1 1:=P rfl
lemma A6:M 2 1 2 0 0 2 0 1 142 1 1:=Q rfl
lemma A7:M 1 2 2 0 1 1 0 1 144 1 1:=P rfl
lemma A8:M 1 2 2 0 1 0 1 1 145 1 1:=P rfl
lemma A9:M 1 2 2 0 1 1 0 1 146 1 1:=P rfl
lemma Ba:M 1 2 2 0 1 1 0 1 147 1 1:=P rfl
lemma Bb:M 1 2 2 0 1 1 0 1 148 1 1:=P rfl
lemma Bc:M 1 2 2 0 1 1 0 1 149 1 1:=P rfl
lemma Bd:M 1 2 2 0 1 0 1 1 150 1 1:=P rfl
lemma Be:M 1 2 2 0 1 1 0 1 151 1 1:=P rfl
lemma Bf:M 1 2 2 0 1 0 1 1 152 1 1:=P rfl
lemma Bg:M 1 2 2 0 1 1 0 1 153 1 1:=P rfl
lemma Bh:M 1 2 2 0 1 1 0 1 154 1 1:=P rfl
lemma Bi:M 1 2 2 0 1 1 0 1 155 1 1:=P rfl
lemma Bj:M 1 2 2 0 1 0 1 1 156 1 1:=P rfl
lemma Bk:M 1 2 2 0 1 1 0 1 157 1 1:=P rfl
lemma Bl:M 1 2 2 0 1 1 0 1 158 1 1:=P rfl
lemma Bm:M 1 2 2 0 1 1 0 1 159 1 1:=P rfl
lemma Bn:M 1 2 2 0 1 0 1 1 160 1 1:=P rfl
lemma Bo:M 1 2 2 0 1 1 0 1 161 1 1:=P rfl
lemma Bp:M 1 2 2 0 1 0 1 1 162 1 1:=P rfl
lemma Bq:M 1 2 2 0 1 1 0 1 163 1 1:=P rfl
lemma Br:M 1 2 2 0 1 0 1 1 164 1 1:=P rfl
abbrev jG:=Z 1 1 0 (d (mr 3 4) eW) (U (b eC (b eE eE)))
abbrev bP:=my 3 21 7
abbrev eY:=mz 3 21 1
abbrev jH:=my 2 5 3
abbrev jI:=Z 2 0 0 (U (V (U bJ))) (d cT cT)
abbrev jJ:=h jH jI
abbrev jK:=a jJ jJ
abbrev c4:=my 2 22 11
abbrev eZ:=mz 2 22 1
abbrev jL:=d eZ eZ
abbrev c5:=mz 2 41 1
abbrev e0:=my 2 20 10
abbrev jM:=d e0 e0
abbrev b8:=my 2 10 5
abbrev bQ:=a (d b8 b8) bM
abbrev e1:=a jM bQ
abbrev jN:=h c5 e1
abbrev e2:=mz 4 6 2
abbrev e3:=b (my 4 6 3) e2
abbrev jO:=mz 4 12 1
abbrev jP:=mz 4 24 1
abbrev Bw:=J 2 (K 1 z6 (J 1 (N (U (V (my 2 83 55)))) (I 1 (c (c (c z8 (c z9 (c Aa (c Ab (c Ac (c Ad (c Ae Af))))))) (c (c Ag (c Ah Ai)) (c Aj (c Ak (c Al (c Am (c An (c Ao (c Ap Aq))))))))) (c (c (c Ar (c As At)) (c Au (c Av (c Aw (c Ax (c Ay (c Az AA))))))) (c (c AB (c AC (c AD AE))) (c AF (c AG (c AH (c AI (c AJ (c AK (c AL AM)))))))))) (c (I 1 (c (c AN AO) (c AP (c AQ (c AR (c AS (c AT (c AU AV))))))) (I 1 (c AW (c AX (c AY (c AZ A0)))) (I 1 A1 (I 1 A2 (I 1 A3 (I 1 A4 (I 1 A5 (J 1 A6 (N (U eK)))))))))) (c (c (c A7 A8) (c A9 (c Ba (c Bb (c Bc (c Bd (c Be Bf))))))) (c (c Bg (c Bh (c Bi Bj))) (c Bk (c Bl (c Bm (c Bn (c Bo (c Bp (c Bq Br))))))))))))) (N (U (V (U (h (a (a (f jG jG) (d bP (b eY eY))) (b (my 3 42 33) (a (a jK jK) (h c4 jL)))) (a (d jN jN) (b (my 4 42 12) (a (a e3 (b jO jO)) (b jP jP)))))))))
abbrev jQ:=b (mz 3 20 3) (my 3 20 20)
abbrev jR:=a aF aF
abbrev jS:=a c3 jR
abbrev e4:=b (mz 3 21 3) (my 3 21 21)
abbrev jT:=f (f jQ jS) (a jS e4)
abbrev e5:=mz 3 7 2
abbrev jU:=d e5 (b e5 e5)
abbrev jV:=a aQ aQ
abbrev jW:=Z 6 0 0 jV (U jV)
abbrev e6:=mz 3 11 2
abbrev e7:=d e6 (b e6 e6)
abbrev e8:=a (a jU jW) (a e7 e7)
abbrev jX:=o (o aQ jU) e7
abbrev jY:=o jX jX
abbrev jZ:=a e8 jY
abbrev e9:=my 2 10 10
abbrev aI:=n aB aF
abbrev c6:=h e9 aI
abbrev fA:=h e9 c6
abbrev bR:=mz 2 7 1
abbrev j0:=a aB (d b5 b5)
abbrev j1:=my 2 14 14
abbrev aC:=a aP aP
abbrev bS:=n aB aC
abbrev j2:=o (o b4 aH) bL
abbrev j3:=k (a (a fA fA) (a (h bR (h bR (h bR j0))) (h j1 (h j1 bS)))) (h (f j2 j2) (b (mz 3 42 1) (my 3 42 14)))
abbrev j4:=r j3 j3
lemma BE:M 3 1 3 0 1 4 0 1 0 40 0:=Q rfl
lemma BF:M 3 1 3 0 1 4 0 1 0 41 0:=Q rfl
lemma BG:M 3 1 3 0 1 4 0 1 0 42 0:=Q rfl
lemma BH:M 3 1 3 0 1 4 0 1 0 43 0:=Q rfl
lemma BI:M 3 1 3 0 1 4 0 1 0 44 0:=Q rfl
lemma BJ:M 3 1 3 0 1 4 0 1 0 45 0:=Q rfl
lemma BK:M 3 1 3 0 0 4 1 1 0 46 0:=Q rfl
lemma BL:M 3 1 3 0 1 4 0 1 0 47 0:=Q rfl
lemma BM:M 3 1 3 0 1 4 0 1 0 48 0:=Q rfl
lemma BN:M 3 1 3 0 0 4 1 1 0 49 0:=Q rfl
lemma BO:M 3 1 3 0 1 4 0 1 0 50 0:=Q rfl
lemma BP:M 3 1 3 0 1 4 0 1 0 51 0:=Q rfl
lemma BQ:M 3 1 3 0 1 4 0 1 0 52 0:=Q rfl
lemma BR:M 3 1 3 0 1 4 0 1 0 53 0:=Q rfl
lemma BS:M 3 1 3 0 1 4 0 1 0 54 0:=Q rfl
lemma BT:M 3 1 3 0 1 4 0 1 0 55 0:=Q rfl
lemma BU:M 3 1 3 0 1 4 0 1 0 56 0:=Q rfl
lemma BV:M 3 1 3 0 1 4 0 1 0 57 0:=Q rfl
lemma BW:M 3 1 3 0 0 4 1 1 0 58 0:=Q rfl
lemma BX:M 3 1 3 0 1 4 0 1 0 59 0:=Q rfl
lemma BY:M 3 1 3 0 1 4 0 1 0 60 0:=Q rfl
lemma BZ:M 3 1 3 0 1 4 0 1 0 61 0:=Q rfl
lemma B0:M 3 1 3 0 1 4 0 1 0 62 0:=Q rfl
lemma B1:M 3 1 3 0 1 4 0 1 0 63 0:=Q rfl
lemma B2:M 3 1 3 0 1 4 0 1 0 64 0:=Q rfl
lemma B3:M 3 1 3 0 1 4 0 1 0 65 0:=Q rfl
lemma B4:M 3 1 3 0 1 4 0 1 0 66 0:=Q rfl
lemma B5:M 3 1 3 0 0 4 1 1 0 67 0:=Q rfl
lemma B6:M 1 3 3 0 3 0 0 1 0 68 0:=P rfl
lemma B7:M 1 2 3 0 2 0 0 1 0 71 0:=P rfl
lemma B8:M 3 1 3 0 1 4 0 1 0 73 0:=Q rfl
lemma B9:M 3 1 3 0 1 4 0 1 0 74 0:=Q rfl
lemma Ca:M 3 1 3 0 1 4 0 1 0 75 0:=Q rfl
lemma Cb:M 3 1 3 0 1 4 0 1 0 76 0:=Q rfl
lemma Cc:M 3 1 3 0 1 4 0 1 0 77 0:=Q rfl
lemma Cd:M 3 1 3 0 0 4 1 1 0 78 0:=Q rfl
lemma Ce:M 3 1 3 0 1 4 0 1 0 79 0:=Q rfl
lemma Cf:M 3 1 3 0 0 4 1 1 0 80 0:=Q rfl
abbrev fB:=my 5 7 1
abbrev j5:=b fB (b fB fB)
abbrev j6:=i j5 j5
abbrev j7:=my 3 21 14
abbrev aJ:=mz 2 21 1
abbrev aN:=h aJ bQ
abbrev fC:=l aD aE
abbrev j8:=E 1 bO fC
abbrev bT:=i aY aY
abbrev j9:=h cV bM
abbrev kA:=l eK aR
abbrev kB:=my 3 4 1
abbrev kC:=b kB kB
abbrev c7:=h aG aV
abbrev c8:=a c7 c7
abbrev kD:=a (a (n (Z 1 1 0 (V (U kA)) (V kC)) (h aW bT)) (h b8 c8)) i7
abbrev fD:=C 1 kD kD
abbrev kE:=B 2 (my 10 41 17) fD
abbrev kF:=my 3 20 15
abbrev kG:=d eR b8
abbrev fE:=Y 5 0 0 i9 (U kG)
abbrev kH:=E 1 (my 3 5 4) (B 1 (mz 4 5 2) (Z 1 0 1 (V (U bO)) (V j8)))
abbrev bU:=my 3 11 7
abbrev fF:=mz 3 5 1
abbrev kI:=d fF (b fF fF)
abbrev kJ:=i aQ aQ
abbrev Cl:=I 4 (I 2 (I 1 (g (g (g BE (g BF (g BG (g BH (g BI (g BJ BK)))))) (g (g BL (g BM BN)) (g BO (g BP (g BQ (g BR (g BS (g BT (g BU (g BV BW)))))))))) (g (g BX (g BY (g BZ (g B0 (g B1 (g B2 (g B3 (g B4 B5)))))))) (g (c B6 (N (V eD))) (g (c B7 (N eB)) (g B8 (g B9 (g Ca (g Cb (g Cc (g Cd (g Ce Cf))))))))))) (N (V (U (f (a j6 j6) (C 1 (b j7 aN) (B 1 (my 4 21 15) (a (n j8 bT) (h cV j9))))))))) (N (V (U kE)))) (N (V (U (r kE (e (k (h kF (b (my 4 20 10) (a fE c6))) (a (F 1 kH kH) (h bU (h bU (o kI kJ))))) (e e8 e8))))))
abbrev kK:=e eG eG
abbrev fG:=my 10 21 5
abbrev kL:=b cS (b cS cS)
abbrev kM:=Z 0 0 3 (V (U aE)) (V (U eN))
abbrev kN:=a eT jW
abbrev fH:=d bR bR
abbrev fI:=mz 2 12 1
abbrev a9:=d fI fI
abbrev fJ:=o (o bI fH) a9
abbrev kO:=d b7 aN
abbrev aZ:=a aI aI
abbrev kP:=a aZ aZ
abbrev c9:=n aB kP
abbrev kQ:=d (E 2 (my 2 83 46) (k (d c5 c5) (k fJ (a (o (D 1 bK bK) aX) a9)))) (a (a (b kF (a aI eU)) kO) (d (my 3 42 21) c9))
abbrev kR:=r kQ kQ
abbrev a0:=d aA aA
abbrev kS:=n aB jR
abbrev kT:=a (n a0 kS) e4
abbrev dA:=b (mz 3 8 3) (my 3 8 8)
abbrev fK:=b (mz 3 13 3) (my 3 13 13)
abbrev kU:=a aF fK
abbrev fL:=my 6 83 19
abbrev kV:=b fL (b fL fL)
abbrev kW:=l aD (l aA aF)
abbrev a1:=b (mz 3 11 3) (my 3 11 11)
abbrev kX:=a kW a1
lemma Cy:M 1 4 4 0 4 0 1 1 0 0 3:=P rfl
abbrev dB:=Z 2 0 0 bI (U bI)
abbrev kY:=h bO dB
abbrev fM:=Z 5 0 0 (V (U kY)) (V (U kY))
abbrev kZ:=h aJ aN
abbrev dC:=my 5 6 3
abbrev bA:=i aM b3
abbrev fN:=b dC bA
abbrev dD:=i fN fN
abbrev k0:=H 3 aB eN
abbrev k1:=H 3 aB k0
abbrev k2:=H 3 aB (G 3 aA (G 3 aA k1))
abbrev k3:=my 5 20 0
abbrev k4:=b k3 k3
abbrev k5:=b k4 k4
abbrev fO:=e bQ bQ
abbrev dE:=e bQ (e fO fO)
abbrev k6:=Z 5 0 0 (V (U aG)) (V b3)
abbrev k7:=i k6 k6
abbrev k8:=a k7 k7
abbrev k9:=mr 2 20
abbrev lA:=l aG bA
abbrev lB:=i lA lA
abbrev lC:=mz 2 9 1
abbrev aT:=Z 2 0 0 aH (U aH)
abbrev fP:=a (d lC lC) aT
abbrev a2:=l aA a7
abbrev fQ:=i a2 a2
abbrev fR:=mz 6 11 3
abbrev fS:=b fR fR
abbrev lD:=Z 5 0 0 (V (U aG)) (V c7)
abbrev lE:=i lD lD
abbrev lF:=mz 10 11 5
abbrev lG:=mz 20 20 10
abbrev lH:=e bQ fO
abbrev lI:=my 5 10 5
abbrev dF:=h e9 (h (mz 2 10 2) aI)
abbrev fT:=b lI dF
abbrev lJ:=b lI fT
abbrev lK:=my 3 5 2
abbrev lL:=mz 5 5 1
abbrev lM:=b dC fN
abbrev lN:=f (a lJ lJ) (a (G 1 c7 (b (i (b (mr 3 5) lK) (d eI eI)) (l (o bI a0) (b lL lL)))) (a lM lM))
abbrev lO:=C 1 lN lN
abbrev lP:=r lO lO
abbrev fU:=my 2 42 30
abbrev aK:=d bN aW
abbrev fV:=d eZ c4
abbrev lQ:=mz 5 41 2
abbrev lR:=mz 5 21 2
abbrev lS:=B 2 (a (h c5 (e e1 e1)) (h fU (h fU (d fU (a (a (d eM (my 2 8 4)) (o aK aK)) fV))))) (k (b lQ lQ) (k (b lR lR) (E 2 (my 2 21 13) (a (D 1 c1 c1) (b (my 4 11 11) (mz 4 11 4))))))
abbrev lT:=r lS lS
abbrev lU:=C 4 lT lT
abbrev lV:=my 4 165 125
abbrev lW:=D 1 bO kA
abbrev lX:=b (mz 3 19 3) (my 3 19 19)
abbrev lY:=f (d aZ aZ) (l lW (d lX lX))
abbrev fW:=l aA aY
abbrev fX:=l aA fW
abbrev lZ:=l aD aI
abbrev l0:=f eU lZ
abbrev l1:=a a2 a2
abbrev l2:=b (mz 3 7 3) (my 3 7 7)
abbrev l3:=a l2 bS
abbrev l4:=B 5 lV (m (f lY lY) (d (k (f aZ (a (l aD fX) (b (mz 3 14 3) (my 3 14 14)))) (f l0 l0)) (a (a (a l1 l1) e4) (a l3 l3))))
abbrev l5:=D 5 lV l4
abbrev fY:=C 5 l5 l5
abbrev l6:=mz 6 20 3
abbrev b9:=mr 2 6
abbrev fZ:=d b9 bN
abbrev dG:=e fX fX
abbrev l7:=f (b l6 l6) (a (n fZ dG) (b (my 6 13 13) (mz 6 13 6)))
abbrev f0:=d aD aA
abbrev l8:=o f0 fH
abbrev l9:=o l8 bL
abbrev mA:=o l9 fJ
abbrev f1:=Z 1 0 1 (Z 2 0 0 c2 (U fP)) (U mA)
abbrev mB:=E 5 (my 2 165 125) (m (f l7 l7) (r f1 (C 1 f1 f1)))
abbrev CP:=J 45 (I 16 (I 8 (J 5 (g (J 3 (c (c (c (c Cy (N (V fM))) (N (U (V (b bT bT))))) (N (U (V (b c8 c8))))) (N (U (V (b kZ kZ))))) (N (U (V (U (B 3 (mz 6 41 3) (m (a dD dD) (m dD (p bU (p bU (p bU (s bU k2)))))))))))) (N (U (V (U (a (e k5 k5) (b dE dE))))))) (N (U (V (U (b (m (F 2 (e k8 k8) (e (E 2 e0 (D 1 k9 k9)) (a lB lB))) (e (q (d fP fP) (a (i (p bN (p bN cW)) fQ) fS)) (a (i lE lE) (b lF lF)))) (a (X 200 0 0 lG (V lG)) (e (h aJ (e aN aN)) (h aJ (h aJ (h aJ (h aJ (h aJ (h aJ (h aJ lH))))))))))))))) (N (U (V (U (C 4 lP lP)))))) (N (U (V (U (C 8 lU lU)))))) (N (U (V (U (C 25 (C 10 fY fY) (C 15 fY (E 10 l4 (B 5 mB mB))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma CQ:M 1 82 3 0 82 0 0 1 0 81 0:=P rfl
abbrev dH:=Z 1 0 1 i0 (U l9)
abbrev f2:=i fQ fQ
abbrev mC:=mz 6 10 3
abbrev f3:=p aW cW
abbrev f4:=m (a f2 f2) (m (b mC mC) (n f3 (b (my 6 7 7) (mz 6 7 6))))
abbrev f5:=d bP (b bP bP)
abbrev dI:=a iK (d aN f5)
abbrev mD:=a dI dI
abbrev mE:=d aV aV
abbrev mF:=i mE mE
abbrev mG:=a eJ (a mF mF)
abbrev mH:=e mG mG
abbrev mI:=d f5 f5
abbrev cA:=b (mz 3 6 3) (my 3 6 6)
abbrev mJ:=m aI (a k0 cA)
abbrev mK:=F 3 (e mH mH) (F 3 (h b7 (h aN mI)) (e (h (B 3 j7 mJ) kO) mI))
abbrev mL:=m mK mK
abbrev mM:=mz 3 10 2
abbrev mN:=E 1 jH (o eL a0)
abbrev mO:=a dF dF
abbrev mP:=l aG mO
abbrev mQ:=a (k (e fT fT) (i (D 2 (b mM mM) (f mN mN)) dD)) (b (my 10 21 11) (e mP mP))
abbrev mR:=e (s aN mJ) (b (mz 6 21 3) lH)
abbrev mS:=C 6 (r mQ mQ) (H 3 (e mR (b (mz 10 21 5) dE)) (i mR (b (mz 11 21 6) (h aJ dE))))
abbrev mT:=F 10 mS mS
abbrev mU:=q (D 1 dH dH) f4
abbrev mV:=h (mz 3 41 2) (e dI dI)
abbrev mW:=mz 4 20 2
abbrev f6:=i aR aR
abbrev f7:=i f6 f6
abbrev f8:=Z 2 0 0 c2 (U fJ)
abbrev mX:=f f8 mA
abbrev dJ:=b (mz 3 4 3) (my 3 4 4)
abbrev mY:=s (k (a (f (b mW mW) (a (n b4 f7) (b (my 4 13 13) (mz 4 13 4)))) (d f8 f8)) (D 1 mX mX)) (p (my 3 165 85) (m (d (my 3 82 41) (a kP c9)) (s (my 3 83 44) (a (m aZ (m aI (m dJ k1))) c9))))
abbrev mZ:=C 6 mY mY
abbrev m0:=my 5 165 85
abbrev m1:=l aG dF
abbrev f9:=h (my 2 42 42) (h (mz 2 42 2) c9)
abbrev m2:=B 5 m0 (B 5 m0 (a (a (a (a (G 5 aG (H 5 aM (E 4 b6 (r eS eS)))) m1) mO) f9) (a f9 f9)))
abbrev gA:=b eY bP
abbrev m3:=a (a b2 b2) gA
abbrev gB:=mz 3 6 1
abbrev m4:=b gB (my 3 6 2)
abbrev m5:=a eW m4
abbrev m6:=my 2 41 14
abbrev m7:=my 2 6 0
abbrev m8:=d m7 m7
abbrev m9:=my 2 12 2
abbrev nA:=my 2 83 28
abbrev nB:=a (a (d m6 m6) (a jM (a (a aB m8) (d m9 m9)))) (d nA nA)
abbrev nC:=d nB nB
abbrev nD:=C 10 (C 12 mZ mZ) (e (C 5 m2 m2) (b (h (my 2 165 132) (b (my 10 165 66) (mz 10 165 4))) (e (a (a m3 m3) (a (a (a m5 m5) gA) (a aN aN))) (e nC nC))))
lemma FQ:M 165 163 7 273 60 0 12399 1 0 0 0:=J 138 (K 77 (J 28 (I 15 z5 (J 8 (J 4 Bw (N (U (V (U (e (D 2 jT jT) (e jZ jZ))))))) (N (U (V (U (B 8 (my 20 83 35) (C 4 j4 j4)))))))) (I 14 (I 7 Cl (N (U (V (U (F 3 (B 4 (my 20 41 17) (r fD fD)) (H 3 (b (my 20 21 13) (e kK kK)) (q (b fG (b fG fG)) (e (m (a kL kL) (p (my 3 11 6) (n kM (d aF aF)))) (e kN kN)))))))))) (N (U (V (U (C 6 (C 4 kR kR) (q (e (m (d kT kT) (a (m (d aI aI) (n kM (d dA dA))) (d kU kU))) kV) (e (h (k (f jQ (l aD aZ)) (f kX kX)) (a (a (a (o c0 c0) i2) i3) jY)) kV))))))))) CP) (K 68 (I 36 (I 20 (I 6 (c (I 6 (I 2 CQ (N (V (U (D 2 (mz 3 82 2) (E 2 (my 2 82 54) (f dH dH))))))) (N (V (U (B 6 (my 6 82 54) (m f4 f4)))))) (N (V (U (e mD mD))))) (N (V (U mL)))) (N (V (U mT)))) (N (U (V (U (F 16 mT (C 6 (e (B 10 (my 10 82 54) (A 5 mU mU)) (a mV mV)) mL))))))) (N (U (V (U (C 34 nD nD))))))
lemma Dh:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma Di:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma Dj:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma Dk:M 2 1 2 0 0 2 0 0 3 0 0:=Q rfl
lemma Dl:M 2 1 2 0 0 2 0 0 3 1 0:=Q rfl
lemma Dm:M 2 1 2 0 0 2 0 0 5 0 0:=Q rfl
lemma Dn:M 2 1 2 0 0 2 0 0 5 1 0:=Q rfl
lemma Do:M 2 1 2 0 0 2 0 0 7 0 0:=Q rfl
lemma Dp:M 2 1 2 0 0 2 0 0 7 1 0:=Q rfl
lemma Dq:M 3 2 1 0 0 0 3 0 9 0 0:=R rfl
lemma Dr:M 3 2 1 0 0 0 3 0 9 0 1:=R rfl
lemma Ds:M 2 2 1 0 0 0 2 0 12 0 0:=R rfl
lemma Dt:M 2 2 1 0 0 0 2 0 12 0 1:=R rfl
lemma Du:M 3 1 2 0 0 3 0 0 14 0 0:=Q rfl
lemma Dv:M 3 1 2 0 0 3 0 0 14 1 0:=Q rfl
lemma Dw:M 2 1 2 0 0 2 0 0 17 0 0:=Q rfl
lemma Dx:M 2 1 2 0 0 2 0 0 17 1 0:=Q rfl
lemma Dy:M 2 2 1 0 0 0 2 0 19 0 0:=R rfl
lemma Dz:M 2 2 1 0 0 0 2 0 19 0 1:=R rfl
lemma DA:M 3 1 2 0 0 3 0 0 21 0 0:=Q rfl
lemma DB:M 3 1 2 0 0 3 0 0 21 1 0:=Q rfl
lemma DC:M 2 2 1 0 0 0 2 0 24 0 0:=R rfl
lemma DD:M 2 2 1 0 0 0 2 0 24 0 1:=R rfl
lemma DE:M 3 1 2 0 0 3 0 0 26 0 0:=Q rfl
lemma DF:M 3 1 2 0 0 3 0 0 26 1 0:=Q rfl
lemma DG:M 2 1 2 0 0 2 0 0 29 0 0:=Q rfl
lemma DH:M 2 1 2 0 0 2 0 0 29 1 0:=Q rfl
lemma DI:M 2 2 1 0 0 0 2 0 31 0 0:=R rfl
lemma DJ:M 2 2 1 0 0 0 2 0 31 0 1:=R rfl
lemma DK:M 3 1 2 0 0 3 0 0 33 0 0:=Q rfl
lemma DL:M 3 1 2 0 0 3 0 0 33 1 0:=Q rfl
lemma DM:M 2 2 1 0 0 0 2 0 36 0 0:=R rfl
lemma DN:M 2 2 1 0 0 0 2 0 36 0 1:=R rfl
lemma DO:M 3 1 2 0 0 3 0 0 38 0 0:=Q rfl
lemma DP:M 3 1 2 0 0 3 0 0 38 1 0:=Q rfl
lemma DQ:M 2 1 2 0 0 2 0 0 41 0 0:=Q rfl
lemma DR:M 2 1 2 0 0 2 0 0 41 1 0:=Q rfl
lemma DS:M 2 2 1 0 0 0 2 0 43 0 0:=R rfl
lemma DT:M 2 2 1 0 0 0 2 0 43 0 1:=R rfl
lemma DU:M 3 1 2 0 0 3 0 0 45 0 0:=Q rfl
lemma DV:M 3 1 2 0 0 3 0 0 45 1 0:=Q rfl
lemma DW:M 2 2 1 0 0 0 2 0 48 0 0:=R rfl
lemma DX:M 2 2 1 0 0 0 2 0 48 0 1:=R rfl
lemma DY:M 3 1 2 0 0 3 0 0 50 0 0:=Q rfl
lemma DZ:M 3 1 2 0 0 3 0 0 50 1 0:=Q rfl
lemma D0:M 2 1 2 0 0 2 0 0 53 0 0:=Q rfl
lemma D1:M 2 1 2 0 0 2 0 0 53 1 0:=Q rfl
lemma D2:M 2 1 2 0 0 2 0 0 55 0 0:=Q rfl
lemma D3:M 2 1 2 0 0 2 0 0 55 1 0:=Q rfl
lemma D4:M 3 2 1 0 0 0 3 0 57 0 0:=R rfl
lemma D5:M 3 2 1 0 0 0 3 0 57 0 1:=R rfl
lemma D6:M 2 2 1 0 0 0 2 0 60 0 0:=R rfl
lemma D7:M 2 2 1 0 0 0 2 0 60 0 1:=R rfl
lemma D8:M 3 1 2 0 0 3 0 0 62 0 0:=Q rfl
lemma D9:M 3 1 2 0 0 3 0 0 62 1 0:=Q rfl
lemma Ea:M 2 1 2 0 0 2 0 0 65 0 0:=Q rfl
lemma Eb:M 2 1 2 0 0 2 0 0 65 1 0:=Q rfl
lemma Ec:M 2 2 1 0 0 0 2 0 67 0 0:=R rfl
lemma Ed:M 2 2 1 0 0 0 2 0 67 0 1:=R rfl
lemma Ee:M 3 1 2 0 0 3 0 0 69 0 0:=Q rfl
lemma Ef:M 3 1 2 0 0 3 0 0 69 1 0:=Q rfl
lemma Eg:M 2 2 1 0 0 0 2 0 72 0 0:=R rfl
lemma Eh:M 2 2 1 0 0 0 2 0 72 0 1:=R rfl
lemma Ei:M 3 1 2 0 0 3 0 0 74 0 0:=Q rfl
lemma Ej:M 3 1 2 0 0 3 0 0 74 1 0:=Q rfl
lemma Ek:M 2 1 2 0 0 2 0 0 77 0 0:=Q rfl
lemma El:M 2 1 2 0 0 2 0 0 77 1 0:=Q rfl
lemma Em:M 2 2 1 0 0 0 2 0 79 0 0:=R rfl
lemma En:M 2 2 1 0 0 0 2 0 79 0 1:=R rfl
lemma Eo:M 3 1 2 0 0 3 0 0 81 0 0:=Q rfl
lemma Ep:M 3 1 2 0 0 3 0 0 81 1 0:=Q rfl
lemma Er:M 2 2 1 0 0 0 2 0 84 0 0:=R rfl
lemma Es:M 2 2 1 0 0 0 2 0 84 0 1:=R rfl
lemma Et:M 3 1 2 0 0 3 0 0 86 0 0:=Q rfl
lemma Eu:M 3 1 2 0 0 3 0 0 86 1 0:=Q rfl
lemma Ev:M 3 1 2 0 0 3 0 0 89 0 0:=Q rfl
lemma Ew:M 3 1 2 0 0 3 0 0 89 1 0:=Q rfl
lemma Ex:M 2 1 2 0 0 2 0 0 92 0 0:=Q rfl
lemma Ey:M 2 1 2 0 0 2 0 0 92 1 0:=Q rfl
lemma Ez:M 3 2 1 0 0 0 3 0 94 0 0:=R rfl
lemma EA:M 3 2 1 0 0 0 3 0 94 0 1:=R rfl
abbrev aL:=o fZ aH
abbrev nE:=a aT aT
abbrev nF:=f (a (o aL a9) nE) (f nE (f a9 (Z 1 0 1 aH (U (d (mr 2 7) bR)))))
abbrev nG:=my 2 48 36
abbrev bB:=i aE aE
abbrev nH:=a bB bB
abbrev gC:=mz 3 12 1
abbrev nI:=b gC (my 3 12 4)
abbrev nJ:=f (a nH nH) (f nI (f aV (b (mr 3 8) (my 3 8 3))))
abbrev nK:=f (d nG (d (mz 2 48 1) (my 2 48 24))) nJ
abbrev gD:=C 1 nK nK
abbrev gE:=n f0 aY
abbrev bV:=a aE aE
abbrev nL:=a gE bV
abbrev cB:=b (mz 3 12 3) (my 3 12 12)
abbrev gF:=a aP cA
abbrev nM:=a gF gF
abbrev nN:=l aD a7
abbrev nO:=a nN (l aA bV)
abbrev gG:=k (a (a nL cB) nM) (f (a nO cB) (f cB (a c3 aF)))
abbrev nP:=q gG gG
abbrev nQ:=my 6 48 16
abbrev nR:=my 6 24 7
abbrev nS:=a cX aS
abbrev nT:=my 2 13 3
abbrev gH:=a nS (d nT nT)
abbrev nU:=h gH (d gH gH)
abbrev nV:=a (b nQ nQ) (a (b nR nR) nU)
abbrev nW:=e nV nV
abbrev nX:=my 2 11 3
abbrev cC:=a (d nX nX) (a aM m8)
abbrev nY:=my 2 23 5
abbrev nZ:=a cC (d nY nY)
abbrev dK:=Z 1 0 0 (V (U aR)) (V (U aR))
abbrev a3:=o aX aH
abbrev n0:=d a3 a3
abbrev cD:=f a3 aL
abbrev dL:=my 2 12 6
abbrev n1:=d fI dL
abbrev n2:=d (my 2 12 9) n1
abbrev n3:=my 2 24 18
abbrev n4:=d n3 (d (mz 2 24 1) (my 2 24 12))
abbrev n5:=a (a (b (mz 3 9 1) (my 3 9 3)) n2) n4
abbrev n6:=e n5 n5
abbrev aO:=o a3 a3
abbrev n7:=mz 5 11 2
abbrev n8:=f (h fV (Y 11 0 0 aO (U fV))) (E 1 (my 2 23 18) (f (b n7 n7) (e (o (d b9 aW) aK) (a aY dA))))
abbrev dM:=C 1 n8 n8
abbrev n9:=r dM dM
abbrev gI:=o jI aH
abbrev gJ:=a gI aT
abbrev gK:=a c3 bV
abbrev oA:=b (mz 3 5 3) (my 3 5 5)
abbrev cE:=a oA aP
abbrev gL:=a iF aF
abbrev oB:=f gE gE
abbrev oC:=k gL oB
abbrev oD:=my 6 23 5
abbrev oE:=b oD oD
abbrev dN:=f gI aL
abbrev oF:=D 1 dN dN
abbrev gM:=e (f (e gL gL) (a (i (h b9 aK) bB) dG)) oE
abbrev oG:=mz 3 7 1
abbrev oH:=a f6 (b oG oG)
abbrev oI:=e oH oH
abbrev bC:=o a0 a0
abbrev cF:=Y 3 0 0 bC (U aK)
abbrev gN:=a cF cF
abbrev gO:=mz 6 12 3
abbrev bD:=b gO (my 6 12 6)
abbrev dO:=H 1 (i oI oI) (e (h aL gN) bD)
abbrev oJ:=F 1 dO dO
abbrev oK:=F 2 oJ oJ
abbrev oL:=d aS aS
abbrev dP:=n bC (i oL oL)
abbrev dQ:=b (mz 6 24 3) (my 6 24 12)
abbrev oM:=a aE dA
abbrev gP:=a oM aC
abbrev bW:=a a1 aC
abbrev oN:=a gP bW
abbrev dR:=a bV bV
abbrev dS:=a gK dR
abbrev oO:=A 9 (F 4 (r (f (r oE (E 2 gJ oF)) gM) (f dO dO)) oK) (F 5 oK (q (f gM gM) (q (a (a dP bD) dQ) (q oN (p (my 2 46 36) (f oC dS))))))
abbrev oP:=my 10 48 16
abbrev oQ:=my 10 24 6
abbrev oR:=mz 7 10 2
abbrev oS:=my 10 13 5
abbrev oT:=a (b oP oP) (a (b oQ oQ) (a (i fA (b oR oR)) (b oS oS)))
abbrev gQ:=o f0 a0
abbrev oU:=mz 6 6 2
abbrev oV:=b oU oU
abbrev oW:=n (e gQ f7) oV
abbrev oX:=mz 12 12 6
abbrev oY:=X 72 0 0 oX (V oX)
abbrev oZ:=n (e oW bD) oY
abbrev o0:=my 6 24 6
abbrev o1:=my 2 6 4
abbrev o2:=d o1 (Z 1 0 0 (U (V (Z 2 0 0 (U (V (U bJ))) (V (U bJ))))) cU)
abbrev o3:=a o2 o2
abbrev o4:=a o3 o3
abbrev o5:=f (a o4 o4) nJ
abbrev o6:=C 1 o5 o5
abbrev bX:=d aK aS
abbrev o7:=a bX bX
abbrev gR:=a o7 o7
abbrev o8:=d dL dL
abbrev o9:=a o8 (a cX j0)
abbrev pA:=e (C 6 (a (h nG (a gR gR)) (a (h n3 gR) (h (mz 2 25 1) (e o9 o9)))) nP) nW
abbrev gS:=i f2 dP
abbrev pB:=h bK cU
abbrev gT:=e bC cF
abbrev pC:=a (n (i pB dK) (i bC gT)) bD
abbrev pD:=d (my 2 6 5) (a aR aR)
abbrev pE:=e pD pD
abbrev pF:=i pE pE
abbrev pG:=a pF pF
abbrev pH:=mz 3 4 1
abbrev dT:=Z 3 0 0 (V (U aK)) (V bX)
abbrev pI:=i dT dT
abbrev pJ:=a (a (i (e (n eQ (b pH pH)) bV) (i bB bB)) pI) pG
abbrev pK:=C 1 pJ pJ
abbrev pL:=a eQ a0
abbrev pM:=o pL aH
abbrev cG:=f gI pM
abbrev cH:=a aX bC
abbrev bY:=a cH aT
abbrev gU:=d bY bY
abbrev pN:=my 6 11 0
abbrev pO:=my 2 6 6
abbrev gV:=a (b pN pN) (i (h pO bA) oV)
abbrev pP:=e (h cG gU) gV
abbrev pQ:=my 11 24 6
abbrev gW:=h aK cF
abbrev dU:=a gW gW
abbrev pR:=my 11 25 8
abbrev pS:=e dB dB
abbrev pT:=f dU (H 1 dG (e (Z 1 0 1 a0 (U b4)) (i kC pS)))
abbrev pU:=r (b pR pR) (C 1 pT pT)
abbrev pV:=A 7 (C 4 (q (a (a gS gS) (a gS (i dP dP))) (f (C 1 pC pC) (e (e (a (a (E 1 o1 gQ) (b gB gB)) (h dL a9)) (b (my 3 24 16) (mz 3 24 2))) pG))) (r pK pK)) (F 4 (F 1 (F 1 pP pP) (C 1 (b pQ pQ) (e (a oW dU) dQ))) (F 2 pU pU))
abbrev E0:=J 49 (J 36 (K 18 (J 11 (J 4 (J 2 (J 2 (c (c (c (c (c Dh (c (j Di Dj) (g Dk Dl))) (c (g Dm Dn) (c (g Do Dp) (j Dq Dr)))) (c (c (j Ds Dt) (g Du Dv)) (c (g Dw Dx) (c (j Dy Dz) (g DA DB))))) (c (c (c (j DC DD) (g DE DF)) (c (g DG DH) (c (j DI DJ) (g DK DL)))) (c (c (j DM DN) (g DO DP)) (c (g DQ DR) (c (j DS DT) (g DU DV)))))) (c (c (c (c (j DW DX) (g DY DZ)) (c (g D0 D1) (c (g D2 D3) (j D4 D5)))) (c (c (j D6 D7) (g D8 D9)) (c (g Ea Eb) (c (j Ec Ed) (g Ee Ef))))) (c (c (c (j Eg Eh) (g Ei Ej)) (c (g Ek El) (c (j Em En) (g Eo Ep)))) (c (c (j Er Es) (g Et Eu)) (c (g Ev Ew) (c (g Ex Ey) (j Ez EA))))))) (N (U (V (U nF))))) (N (U (V (U gD))))) (N (U (V (U (r gD gD)))))) (N (U (V (U (e (C 6 (q nF gG) nP) nW)))))) (N (U (V (U (A 9 (F 4 (r (e (p nZ (k (a (a (i b4 dK) (i dK dK)) n0) (D 1 cD cD))) n6) dM) n9) (F 5 n9 (q dM (q n6 (p nZ (p (a aO gJ) (k (a gK cE) oC)))))))))))) (N (U (V (U (B 18 oO oO)))))) (N (U (V (U (C 28 (C 12 (C 9 (b oT oT) (B 4 (m (f oZ oZ) (e (e (k (a (h (mr 2 12) a9) aC) (k gF (k cA (n iP a2)))) (a nM (a (a aY aF) fK))) (a (b o0 o0) nU))) (r o6 o6))) (B 6 pA pA)) (B 14 pV pV))))))
abbrev pW:=my 6 22 13
abbrev dV:=a bM o8
abbrev gX:=e dV (e dV dV)
abbrev pX:=my 6 46 26
abbrev pY:=l aA aI
abbrev dW:=a pY a1
abbrev cI:=f a1 nO
abbrev pZ:=f dW cI
abbrev p0:=a a7 l2
abbrev bZ:=a pY cB
abbrev bE:=a (a p0 p0) bZ
abbrev p1:=a a1 dR
abbrev p2:=my 3 91 28
abbrev p3:=b p2 p2
abbrev p4:=s (a (a (b pW pW) gX) (b pX pX)) (d (d (k pZ (f cI cI)) (a bE (a bZ p1))) (d p3 p3))
abbrev dX:=my 12 91 43
abbrev p5:=a dJ aP
abbrev p6:=a nN cA
abbrev a4:=a p6 dR
abbrev p7:=f (a p5 dR) a4
abbrev aU:=n aB aZ
abbrev dY:=a aU p1
abbrev p8:=my 6 45 9
abbrev p9:=my 2 23 6
abbrev qA:=my 2 11 1
abbrev bF:=a (d p9 p9) (a (d qA qA) nS)
abbrev qB:=h bF (d bF bF)
abbrev gY:=b dX dX
abbrev gZ:=b (B 3 dX (e (e (k p7 (f a4 a4)) (a dY (a bZ bZ))) (a (b p8 p8) qB))) (b dX gY)
abbrev qC:=C 6 (q (s p4 p4) gZ) (q gZ gZ)
abbrev qD:=my 5 12 3
abbrev qE:=a (l aK (i bX bX)) bD
abbrev cJ:=a a3 aT
abbrev qF:=my 6 6 0
abbrev qG:=my 6 12 3
abbrev qH:=e (h cD (d cJ cJ)) (a (n bA (b qF qF)) (b qG qG))
abbrev qI:=F 1 qH qH
abbrev b0:=f aO cG
abbrev dZ:=my 2 45 35
abbrev qJ:=a aO bY
abbrev g0:=d dZ qJ
abbrev qK:=h b0 (h dZ g0)
abbrev qL:=D 1 dZ b0
abbrev qM:=a (h b9 cA) (b e2 e2)
abbrev qN:=f (d cH cH) qM
abbrev qO:=a (l iV (h b8 cZ)) (b gC gC)
abbrev qP:=e qO qO
abbrev g1:=b dC dC
abbrev qQ:=i aK bT
abbrev qR:=a qQ qQ
abbrev qS:=my 5 23 5
abbrev qT:=F 2 (e qP qP) (r (a (n g1 dG) qR) (h (f (Z 1 0 1 aX (U pL)) pM) (b qS qS)))
abbrev qU:=a cD gJ
abbrev qV:=f (f aO dN) qU
abbrev qW:=my 2 91 70
abbrev g2:=a dB fH
abbrev qX:=a g2 aT
abbrev g3:=a (a aO qX) (o cJ cJ)
abbrev qY:=h qV (h qW (d qW g3))
abbrev qZ:=f n0 qM
abbrev q0:=my 6 91 21
abbrev d0:=my 2 45 36
abbrev d1:=my 5 45 18
abbrev q1:=h d0 (b d1 (mz 5 45 2))
abbrev g4:=a (a aR iO) aT
abbrev cK:=a aO g4
abbrev q2:=mz 4 11 2
abbrev g5:=d d0 cK
abbrev g6:=e g5 g5
abbrev q3:=b (mz 5 6 5) (my 5 6 6)
abbrev q4:=Z 3 0 0 (V (U aS)) (V bX)
abbrev q5:=e (a bA q3) (i q4 q4)
abbrev q6:=mz 6 6 6
abbrev q7:=my 5 23 6
abbrev q8:=F 2 (n q5 oY) (r (a (n g1 (X 0 0 0 q6 (V q6))) qR) (h (f (Z 1 0 1 aX (U fZ)) aL) (b q7 q7)))
abbrev q9:=a p6 aC
abbrev rA:=a q9 (a cE aC)
abbrev g7:=a (a fC iC) aC
abbrev a5:=a eF bS
abbrev rB:=a g7 a5
abbrev rC:=my 3 91 43
abbrev rD:=b rC rC
abbrev rE:=d rD rD
abbrev rF:=my 6 91 43
abbrev rG:=b rF rF
abbrev rH:=b rG rG
abbrev rI:=b gY gY
abbrev rJ:=my 2 23 8
abbrev rK:=my 2 46 34
abbrev g8:=a (Z 1 0 1 a3 (U aL)) cJ
abbrev rL:=f (h (a cC (d rJ rJ)) cK) (E 1 rK (E 1 rK g8))
abbrev rM:=my 7 91 43
abbrev rN:=b rM rM
abbrev rO:=my 14 91 43
abbrev rP:=b rO rO
abbrev rQ:=e (e (D 1 rL rL) (b rN rN)) (b rP rP)
abbrev E6:=K 65 E0 (N (V (U (C 35 (A 15 qC qC) (B 7 (A 14 (F 7 (F 4 (F 2 (i (i (e (h aL n2) pI) (e (b qD qD) dU)) (e qE qE)) qI) (r (C 1 qK qK) (e (C 1 qL qL) (h dZ (e g0 g0))))) (F 4 (F 1 qI (i (e qN (e gU gU)) (e gV gV))) (F 2 qT qT))) (C 7 (q (r qY qY) (e (p g3 (k (f (e aO aO) qN) (f qZ qZ))) (b q0 q0))) (A 4 (q (e q1 q1) (e (p cK (k (a (a (l bK (Z 4 0 0 (V (U b5)) (V dJ))) f7) (b q2 q2)) oF)) (h d0 g6))) (F 2 q8 q8)))) (C 4 (e (e (d (s (my 3 182 131) (s (my 3 182 111) (f (f (f aU dS) rA) (f dY rB)))) (a rE rE)) (a rH rH)) (a rI rI)) (k rQ rQ)))))))
abbrev g9:=b (mz 3 22 3) (my 3 22 22)
abbrev cL:=b (mz 3 23 3) (my 3 23 23)
abbrev rR:=a a4 cL
abbrev rS:=a dW cL
abbrev rT:=my 3 182 68
abbrev rU:=my 6 182 68
abbrev d2:=a (d c4 c4) dV
abbrev rV:=my 2 46 23
abbrev hA:=a d2 (d rV rV)
abbrev hB:=e hA (e hA hA)
abbrev rW:=my 12 91 45
abbrev rX:=my 6 91 45
abbrev rY:=my 3 182 113
abbrev rZ:=a (a gK aC) a5
abbrev r0:=my 3 91 34
abbrev r1:=b r0 r0
abbrev r2:=d r1 r1
abbrev r3:=s (a hB (b rX rX)) (d (p rY (s rY (f (f (f aU a4) rA) (f dY rZ)))) (a r2 r2))
abbrev r4:=B 6 (b (e (e (f (f (f g9 a4) rR) (f rS rR)) (b rT rT)) (b rU rU)) (a (e hB hB) (b rW rW))) (s r3 r3)
abbrev r5:=C 9 r4 r4
abbrev cM:=my 5 91 60
abbrev r6:=a cH cH
abbrev bG:=f a1 (a fC aF)
abbrev r7:=f dS dS
abbrev d3:=a r6 bY
abbrev r8:=h d3 dY
abbrev r9:=n b3 (b (mz 5 7 5) (my 5 7 7))
abbrev hC:=a bA bA
abbrev sA:=a r9 hC
abbrev sB:=b cM (b cM cM)
abbrev hD:=my 5 91 45
abbrev sC:=b hD (b hD hD)
abbrev sD:=d sC sC
abbrev sE:=b (e (d (B 5 cM (p (f (f r6 cG) (a cG g4)) (k (f aU bG) r7))) (b cM (a r8 (a sA sA)))) (d sB sB)) (e sD sD)
abbrev sF:=A 5 sE sE
abbrev d4:=my 5 182 105
abbrev hE:=a a3 a9
abbrev sG:=a (a g2 g2) hE
abbrev sH:=mz 2 23 1
abbrev sI:=a (f bL aL) (d sH sH)
abbrev sJ:=f sG sI
abbrev hF:=a aU gP
abbrev hG:=b d4 (b d4 d4)
abbrev sK:=d (B 5 d4 (p (f sJ sJ) (f (f (f aU q9) rZ) (f hF rB)))) hG
abbrev d5:=my 7 182 77
abbrev sL:=b d5 d5
abbrev sM:=C 5 (e sK (d hG hG)) (e sK (b d5 (b sL sL)))
abbrev sN:=my 6 46 25
abbrev sO:=a (e d2 (e d2 d2)) (b sN sN)
abbrev hH:=mz 6 45 3
abbrev d6:=b hH hH
abbrev sP:=b hH d6
abbrev a6:=my 3 6 3
abbrev hI:=Z 2 1 0 (V (U aD)) (V aB)
abbrev sQ:=G 2 hI (Z 2 1 1 (V (U hI)) (V (U hI)))
abbrev sR:=p a6 (p a6 sQ)
abbrev sS:=Z 0 0 0 (U (V (U aQ))) (V (U aQ))
abbrev d7:=i sS sS
abbrev sT:=a (n sR d7) (a d7 d7)
abbrev sU:=b fR fS
abbrev hJ:=mz 6 23 3
abbrev hK:=b hJ hJ
abbrev sV:=s (B 6 sO (A 6 sP (m sT sT))) (B 3 sO (m sP (a (m sU (a (Z 6 0 3 (V (U a6)) (V (p aP sQ))) d7)) (b hJ hK))))
abbrev hL:=f bG bG
abbrev sW:=my 6 45 12
abbrev sX:=b (my 3 45 38) (a g9 gP)
abbrev sY:=mz 6 6 3
abbrev sZ:=b sY sY
abbrev s0:=m (d sX sX) (B 3 (my 6 46 24) (a (a iQ (b gO gO)) hK))
abbrev s1:=f d3 (a cG qX)
abbrev s2:=B 2 (my 4 91 75) (C 1 s1 s1)
abbrev s3:=B 4 (my 6 91 46) (D 2 s2 s2)
abbrev s4:=C 17 (D 9 sV sV) (B 8 (B 6 (e (e (k (f (a cE cE) a4) hL) (a bE oN)) (a (b sW sW) qB)) (q s0 s0)) (C 4 s3 s3))
abbrev s5:=f dW bG
abbrev s6:=q qV (k s5 hL)
abbrev s7:=a (b (mz 5 11 5) (my 5 11 11)) hC
abbrev s8:=a m1 (b (mz 5 12 5) (my 5 12 12))
abbrev hM:=a (e cK bE) (a s7 s8)
abbrev hN:=e s6 hM
abbrev hO:=B 10 (my 10 182 141) (A 5 hN hN)
abbrev s9:=f (a jL hE) sI
abbrev tA:=a a7 oA
abbrev tB:=h b9 aH
abbrev hP:=my 5 182 111
abbrev tC:=my 10 45 35
abbrev tD:=C 1 b0 b0
abbrev tE:=r b0 tD
abbrev tF:=e qJ (a dW bZ)
abbrev tG:=b (my 5 11 9) r9
abbrev tH:=b (my 5 23 18) s8
abbrev hQ:=my 6 23 13
abbrev tI:=b (e (a (a (h b6 aM) m4) nI) bW) (b hQ (e a5 a5))
abbrev tJ:=my 10 45 36
abbrev tK:=e bF bF
abbrev tL:=a (b tJ tJ) (e bF (e tK tK))
abbrev hR:=b hN tL
abbrev tM:=D 5 (A 5 (b (B 5 tC (q tD tE)) (b tC (e tF tF))) (k (d (m (d tG tG) (B 3 dU (B 3 (my 6 12 7) (a (F 3 cX f3) sZ)))) (d tH tH)) (D 1 tI tI))) (B 5 tL hR)
abbrev tN:=C 30 (D 15 (B 10 hO hO) (B 5 hO (e (B 5 (my 5 182 171) (q (f s9 s9) (f (k (a (a tA cB) (b (mz 3 24 3) (my 3 24 24))) (k (a (a fW fW) fK) (k oM (f tB tB)))) (f (b (mz 3 45 3) (my 3 45 45)) (a bG cL))))) (b hP (b hP hP))))) (A 15 tM tM)
abbrev tO:=f s5 (a bG bZ)
abbrev tP:=my 3 182 50
abbrev hS:=m fS (a (F 3 bB cW) sZ)
abbrev cN:=a a2 kS
abbrev tQ:=m d6 (a hS (e cN cN))
abbrev tR:=B 6 (e (f tO (f bE (a a4 bW))) (b tP tP)) (B 6 (my 6 182 95) (m tQ tQ))
abbrev tS:=my 5 182 141
abbrev tT:=f cK g8
abbrev hT:=B 5 tS (q (f tT tT) (f tO (f bE (a bG bW))))
abbrev tU:=my 2 6 1
abbrev tV:=my 2 11 0
abbrev tW:=my 2 23 4
abbrev tX:=d (a (a (a aM (d tU tU)) (d tV tV)) (d tW tW)) d3
abbrev tY:=mz 4 6 1
abbrev tZ:=b tY tY
abbrev t0:=mz 3 11 1
abbrev t1:=a (f (a (Z 2 0 0 (V (U bO)) (V pS)) tZ) (a (i lW aY) tZ)) (h (my 2 23 19) (a (b t0 t0) (b (my 3 12 8) (mz 3 12 2))))
abbrev t2:=k (d tX tX) (D 1 t1 t1)
abbrev t3:=C 17 (C 9 tR tR) (C 7 (D 5 hT hT) (B 7 d5 (D 4 (p (my 3 182 77) (B 3 (my 3 182 165) (f (f (f g9 cI) (a cI cL)) (f rS (a (f a1 nL) cL))))) (k t2 t2))))
abbrev t4:=C 135 (C 65 (A 35 s4 s4) tN) (C 70 tN (B 35 t3 t3))
abbrev t5:=my 5 91 48
abbrev t6:=b t5 t5
abbrev t7:=b t6 t6
abbrev t8:=e (B 5 tS hT) (a t7 t7)
abbrev hU:=C 5 (A 5 hR hR) t8
abbrev hV:=f d3 qU
abbrev t9:=D 1 hV hV
abbrev uA:=E 2 hV t9
abbrev cO:=my 5 91 63
abbrev d8:=b cO (b cO cO)
abbrev uB:=b (B 5 (my 10 91 63) (q t9 uA)) (e d8 d8)
abbrev uC:=my 3 91 63
abbrev uD:=b uC uC
abbrev uE:=d uD uD
abbrev uF:=b uA (d uE uE)
abbrev uG:=D 11 (D 5 uB uB) (B 6 (e (d (B 5 cO (p (f (f aO (Z 1 0 1 bL (U aL))) (a dN bY)) (k p7 r7))) (b cO (a r8 (a (a (n aV jB) hC) s7)))) (d d8 d8)) (s uF uF))
abbrev uH:=C 42 (B 30 hU (B 15 hU hU)) (A 21 uG uG)
abbrev uI:=B 87 uH uH
abbrev uJ:=my 6 23 7
abbrev uK:=k (a lZ a1) (k cE oB)
abbrev uL:=d (my 3 45 27) hF
abbrev uM:=n e3 (Z 3 0 0 (V (U aK)) (V gW))
abbrev uN:=Z 6 0 0 (U (V (U a8))) (Z 6 0 0 (U (V (U a8))) aQ)
abbrev hW:=my 3 5 0
abbrev hX:=my 3 12 5
abbrev uO:=d hX (b hX hX)
abbrev uP:=e (a (Z 2 0 0 (V (U uN)) (V (U uN))) (d (h aW aH) (Z 0 0 0 (U (V (U cR))) (d hW (b hW hW))))) (d uO uO)
abbrev d9:=d a6 aP
abbrev uQ:=a (a (l bH (Z 3 0 0 (V (U aE)) (U (V (U aE))))) kJ) (a d9 d9)
abbrev uR:=mz 6 22 3
abbrev uS:=B 3 (my 6 45 24) (m (b uR uR) hS)
abbrev uT:=my 6 45 13
abbrev uU:=b (my 3 45 36) bE
abbrev uV:=d uU uU
abbrev uW:=C 9 (B 3 (b (C 6 (a (h cC (d cC cC)) (b uJ uJ)) (q uK uK)) (e (d uL uL) (h (h (my 2 45 27) sG) (d (my 3 45 33) (a (d bP gA) (d (my 3 24 10) n4)))))) (B 3 (a (b (my 12 22 11) (mz 12 22 6)) (i q5 (i uM uM))) (m (i uP uP) (e (m sU (a (Z 6 0 3 (V (U a6)) (V sR)) (i d9 d9))) (d uQ uQ))))) (B 3 (B 6 (e g6 g6) (q uS uS)) (b (e tE (b uT uT)) (e uV uV)))
abbrev uX:=a bL aT
abbrev uY:=h pO aP
abbrev uZ:=a uY uY
abbrev u0:=E 1 (a uX hE) (f (a fE uZ) (a (d aL n1) uZ))
abbrev u1:=e bC bC
abbrev u2:=a hS hK
abbrev u3:=p (B 1 u0 u0) (s (a (a (l aS (i u1 u1)) bD) dQ) (b u2 (a (b hQ hQ) gX)))
abbrev u4:=mz 4 5 1
abbrev u5:=a (b u4 u4) bT
abbrev u6:=X 3 0 0 bH (V aE)
abbrev u7:=a kI (a u6 u6)
abbrev u8:=e u7 u7
abbrev u9:=h (d (h (mr 2 11) j9) (d u5 u5)) (b u8 u8)
abbrev vA:=Z 22 1 1 (V (U u9)) (V (U u9))
abbrev vB:=b a6 a6
abbrev vC:=d vB vB
abbrev vD:=b dT dT
abbrev vE:=e (n (Z 4 0 0 (U (V (U fM))) (V (U fM))) (b iX (i vC vC))) (a vD vD)
abbrev vF:=h gQ e3
abbrev vG:=my 4 12 3
abbrev vH:=my 3 10 7
abbrev vI:=b vH p5
abbrev vJ:=h vH (l lK (h eF eT))
abbrev vK:=a (i (h (E 1 (my 2 10 6) l8) i1) (d vI vI)) (i vJ vJ)
abbrev vL:=B 1 vK vK
abbrev vM:=D 2 vL vL
abbrev vN:=mz 4 6 3
abbrev hY:=a (m (d a2 a2) (B 3 vN f3)) (d aC aC)
abbrev hZ:=a aC aC
abbrev vO:=a aU hZ
abbrev vP:=p (my 3 91 47) (a (m (d aU aU) hY) (d vO vO))
abbrev h0:=my 6 91 47
abbrev vQ:=s (s vP vP) (B 3 h0 (B 3 h0 (B 3 h0 (m d6 u2))))
abbrev cP:=my 5 91 71
abbrev vR:=q (f b0 (a cD bY)) (k pZ hL)
abbrev vS:=d (B 5 cP vR) (b cP hM)
abbrev vT:=D 5 (b cP (b cP cP)) (b vR hM)
abbrev vU:=C 38 (A 19 uW (C 9 (D 5 u3 u3) (A 4 (H 3 vA (B 3 vE (b (C 1 (f vF vF) (h aL (b vG vG))) vE))) vM))) (C 20 (D 9 vQ vQ) (D 10 (D 5 vS vS) (D 5 vT vT)))
abbrev vV:=E 1 (a g4 uX) (f (a c6 gN) (a (l (d bK b5) c6) gN))
abbrev vW:=e (a (a k2 aC) cN) (a a5 a5)
abbrev vX:=my 6 23 14
abbrev vY:=p (B 1 vV vV) (s (a (a (e kG c8) bD) dQ) (b vW (a (b vX vX) gX)))
abbrev vZ:=mz 6 6 4
abbrev v0:=d (h c1 fE) (l (h aW bB) (l cF (X 12 0 0 (V vZ) (b vZ gT))))
abbrev v1:=i q3 g1
abbrev v2:=h a6 (b vN (e aS aS))
abbrev v3:=Z 9 0 0 (V (U v2)) (V (U v2))
abbrev v4:=a (a aE bS) (a bS bS)
abbrev v5:=a hY (d cN cN)
abbrev v6:=p (my 3 91 48) (m (d v4 v4) v5)
abbrev h1:=my 6 91 48
abbrev v7:=s (s v6 v6) (B 3 h1 (B 3 h1 (B 3 h1 (m d6 vW))))
abbrev h2:=my 5 91 70
abbrev v8:=B 5 h2 s6
abbrev v9:=b h2 (e g3 (a bE (a bW bW)))
abbrev wA:=d v8 v9
abbrev wB:=d v8 (b h2 v9)
abbrev wC:=C 38 (A 19 uW (C 9 (D 5 vY vY) (A 4 (H 3 vA (D 1 (F 1 v0 v0) (Z 14 1 0 (V (U (b (n (i pB dJ) gT) (b v1 v1)))) (V (Z 18 0 0 (U (V (U v3))) (V (U v3))))))) vM))) (C 20 (D 9 v7 v7) (D 10 (D 5 wA wA) (D 5 wB wB)))
abbrev h3:=a (a tA aC) hZ
abbrev wD:=d h3 h3
abbrev wE:=p (my 3 91 50) (m wD v5)
abbrev h4:=my 5 46 23
abbrev h5:=my 6 91 41
abbrev wF:=p (my 3 91 51) (m wD (a hY (d a5 a5)))
abbrev h6:=my 5 91 40
abbrev h7:=my 6 91 40
abbrev wG:=A 6 (q (e wE (a (b d1 (b d1 d1)) (b h4 (b h4 h4)))) (e wE (b h5 (b h5 h5)))) (q (e wF (b h6 (b h6 h6))) (e wF (b h7 (b h7 h7))))
abbrev wH:=B 12 wG wG
abbrev h8:=B 24 wH wH
abbrev wI:=my 5 182 77
abbrev wJ:=my 3 182 141
abbrev wK:=s (b wI wI) (p wJ (s wJ (s (my 3 182 101) (f (k h3 (f g7 g7)) (f hF (a (a kW aC) hZ))))))
abbrev h9:=my 11 182 105
abbrev wL:=b h9 h9
abbrev wM:=f (h d0 g5) (d g8 bF)
abbrev wN:=my 7 91 48
abbrev wO:=b wN wN
abbrev wP:=e (D 1 wM wM) (b wO wO)
abbrev wQ:=C 4 t8 (k wP wP)
lemma FR:M 97 182 81 1619 2754 0 7198 0 0 0 0:=K 816 (K 540 (K 76 E6 (N (V (U (C 40 (C 18 r5 r5) (C 20 (C 10 sF sF) (B 10 sM sM))))))) (N (V (U (B 270 t4 t4))))) (N (V (U (C 468 (D 174 uI uI) (B 168 (A 150 (B 75 vU vU) (B 75 wC wC)) (C 72 (D 48 h8 h8) (D 24 h8 (B 18 (e (q wK wK) (b h9 (b wL wL))) (B 9 wQ wQ)))))))))


theorem first0 : Masked.Aug Masked.firstMask 165 163 7 273 60 0 12399 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact FQ

theorem second1 : Masked.Aug Masked.secondMask 97 182 81 1619 2754 0 7198 := by
  have eq : region 0 0 0 0 = Masked.secondMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact FR

end CriticalTensor.GapTransfers.SeedsUpper54X74

/- # Upper unit start at deficit 54 and shift 74 -/

namespace CriticalTensor.GapTransfers

theorem upper_54_74 : Spans 182 262 441 23815 := by
  refine upper_cyclic29 (d:=54) (x:=74) (y:=154)
    (by decide) (by decide) (by decide) (by decide) ?_ SeedsUpper54X74.second1
  exact upper_head29 (N:=165) (B:=163) (h:=7) (R:=273) (g:=60)
    (t:=56) (r:=67) (G:=12672) (p:=34) (X:=81) 37 1 17
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) SeedsUpper54X74.first0

end CriticalTensor.GapTransfers

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1.H3 := by
  intro d x y j kind a b c r fit
  rcases kind with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=42) (x:=64) (y:=107)
      (by decide) (by decide) (by decide) upper_42_64 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=46) (x:=58) (y:=142)
      (by decide) (by decide) (by decide) upper_46_58 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=50) (x:=92) (y:=106)
      (by decide) (by decide) (by decide) upper_50_92 j fit
  · exact CriticalTensor.Gap.shift_span (e:=1) (d:=54) (x:=74) (y:=154)
      (by decide) (by decide) (by decide) upper_54_74 j fit
