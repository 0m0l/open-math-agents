import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R3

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

/- # Three remaining starts through first dimension 63 -/

namespace Window63.Trees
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
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@E 0
abbrev f:=@F 0
abbrev g:=@A 1
abbrev h:=@A 2
abbrev i:=@H 0
abbrev j:=@G 0
abbrev k:=@C 3
abbrev l:=@A 3
abbrev m:=@C 2
abbrev n:=@D 1
abbrev o:=@C 1
abbrev p:=@B 3
abbrev q:=@E 3
abbrev r:=@S 0
abbrev s:=@L 0
abbrev t:=@O 0
abbrev u:=@B 2
abbrev v:=@A 4
abbrev w:=@C 4
abbrev x:=@B 1
abbrev y:=@B 5
abbrev z:=@D 3
abbrev W:=@D 2

abbrev aY:=mz 2 9 1
abbrev dD:=my 2 4 2
abbrev wT:=c dD dD
abbrev h0:=mz 2 2 2
abbrev eD:=X 0 0 0 h0 (V h0)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aZ:=i eD aD
abbrev dE:=a wT aZ
abbrev dF:=e aY dE
abbrev m1:=e aY dF
abbrev h1:=e aY m1
abbrev a0:=c aY aY
abbrev Le:=e aY h1
abbrev wU:=e aY Le
abbrev Lf:=e aY wU
abbrev wV:=f a0 Lf
abbrev m2:=my 3 10 5
abbrev aK:=f aD aD
abbrev aC:=a aK aK
abbrev aA:=j aD aC
abbrev h2:=c m2 aA
abbrev Lg:=my 5 9 9
abbrev Lh:=mz 5 9 5
abbrev h3:=b Lh Lg
abbrev wW:=my 5 9 6
abbrev wX:=f (b Lg h3) (b wW (b wW wW))
abbrev wY:=f wX wX
abbrev wZ:=mz 2 34 1
abbrev cM:=mz 2 17 1
abbrev eE:=c cM cM
abbrev b3:=my 2 8 4
abbrev m3:=c b3 b3
abbrev Li:=a m3 dE
abbrev Lj:=e cM (e cM (e cM (e cM (e cM (e cM Li)))))
abbrev Lk:=d eE (e cM Lj)
abbrev Ll:=my 2 35 20
abbrev aR:=mz 2 5 1
abbrev aI:=c aR aR
abbrev m4:=r eD aI
abbrev w0:=mz 2 10 1
abbrev a1:=c w0 w0
abbrev m5:=a m4 a1
abbrev aL:=mz 2 3 1
abbrev bE:=c aL aL
abbrev dG:=r bE bE
abbrev aG:=a bE dG
abbrev Lm:=mr 2 9
abbrev dH:=my 3 6 3
abbrev aH:=t aL aD
abbrev aN:=i aL aH
abbrev aS:=i aL aN
abbrev w1:=f aS aS
abbrev w2:=b (my 6 9 9) (mz 6 9 6)
abbrev Ln:=b (my 6 18 18) (mz 6 18 6)
abbrev m6:=mz 2 8 1
abbrev aE:=c m6 m6
abbrev fQ:=mz 2 4 1
abbrev aO:=c fQ fQ
abbrev h4:=r aO aI
abbrev fR:=T 0 aE h4
abbrev w3:=mz 2 18 1
abbrev eF:=c w3 w3
abbrev eG:=a fR eF
abbrev Lo:=e Ll (d eG eG)
abbrev Lp:=h (d (d (c wZ (my 2 34 17)) (b (my 6 34 34) (mz 6 34 6))) (a Lk Lk)) (d (d (E 2 Ll (h m5 (h aG (n Lm Lm)))) (a (a (f (b dH dH) w1) w2) Ln)) (d Lo Lo))
abbrev h5:=my 2 8 5
abbrev Lq:=mr 2 2
abbrev dI:=mz 2 2 1
abbrev aT:=Z 2 0 0 (U (V (U dI))) eD
abbrev bF:=i Lq aT
abbrev h6:=r bF aO
abbrev w4:=E 1 h5 h6
abbrev w5:=mz 3 8 2
abbrev w6:=b w5 w5
abbrev bG:=my 2 6 3
abbrev cN:=b (mz 3 6 3) (my 3 6 6)
abbrev b4:=e bG cN
abbrev w7:=f b4 b4
abbrev Lr:=mz 4 10 1
abbrev Ls:=b Lr Lr
abbrev m7:=d aA Ls
abbrev w8:=b m7 m7
abbrev m8:=c w8 w8
abbrev cO:=a aC aC
abbrev aF:=j aD cO
abbrev Lt:=mz 4 18 1
abbrev Lu:=b Lt Lt
abbrev m9:=d aF Lu
abbrev Lv:=b m9 m9
abbrev Lw:=a m9 m9
abbrev Lx:=b Lw Lw
abbrev w9:=c Lq dI
abbrev nA:=Z 1 0 1 (V (U dI)) (U w9)
abbrev xA:=a nA aO
abbrev Ly:=E 1 (my 2 7 4) xA
abbrev nB:=mz 3 3 3
abbrev nC:=X 0 0 0 (V nB) nB
abbrev dJ:=b nB nC
abbrev Lz:=i nB (s dJ dJ)
abbrev LA:=t Ly (c Lz Lz)
abbrev LB:=my 2 4 0
abbrev bR:=d aZ aZ
abbrev xB:=i (c LB LB) bR
abbrev nD:=f xB xB
abbrev LC:=a nD nD
abbrev LD:=b LC LC
abbrev xC:=my 5 11 10
abbrev fS:=mz 5 5 5
abbrev xD:=X 0 0 0 (V fS) fS
abbrev nE:=mz 5 5 1
abbrev LF:=b nE nE
abbrev xE:=b nE LF
abbrev aP:=j aD aK
abbrev h7:=a aP aP
abbrev a6:=j aD h7
abbrev LG:=mz 4 14 1
abbrev nF:=my 3 7 5
abbrev bH:=a aH aH
abbrev h8:=i aL bH
abbrev xF:=mz 7 9 2
abbrev xG:=my 6 14 14
abbrev xH:=c a6 a6
abbrev LH:=a (e (g LA LA) (c LD LD)) (i (e xC (c xC (r (b fS (b fS (b fS xD))) (s xE xE)))) (e (d a6 (b LG LG)) (c (j (e nF (c nF (b nF h8))) (b xF (b xF xF))) (c xG (b xG (b xG (b (mz 6 14 6) (e a6 xH))))))))
abbrev LI:=A 5 (B 4 (d (b (my 9 69 67) (a (a (j h1 wV) (b (mz 9 18 9) (my 9 18 18))) (b (mz 9 36 9) (my 9 36 36)))) (a (a (f (c h2 h2) wX) wY) (a wY wY))) (u Lp Lp)) (w (a (a (i (c (e w4 (c w6 w6)) (b w7 w7)) m8) (c Lv Lv)) (c Lx Lx)) (h LH LH))
abbrev LJ:=C 9 LI LI
abbrev xI:=my 9 34 27
abbrev b5:=my 2 4 3
abbrev nG:=e b5 aN
abbrev xJ:=a nG nG
abbrev bS:=mr 2 3
abbrev xK:=e bS bE
abbrev h9:=a xK aS
abbrev dK:=my 2 10 5
abbrev dL:=b (mz 3 10 3) (my 3 10 10)
abbrev fT:=e dK dL
abbrev aU:=e aR aZ
abbrev nH:=f aU aU
abbrev LK:=i aR nH
abbrev nI:=b (mz 5 17 5) (my 5 17 17)
abbrev LL:=d (g (a xJ xJ) (a (E 1 h5 h9) fT)) (a (a LK (j aU LK)) nI)
abbrev dM:=my 5 7 4
abbrev dN:=f aZ bR
abbrev nJ:=i aR dN
abbrev LM:=c dM (b dM (b dM nJ))
abbrev nK:=my 5 7 3
abbrev xL:=b nK nK
abbrev LN:=c nK (b xL xL)
abbrev LO:=s LN LN
abbrev xM:=mz 7 19 3
abbrev xN:=b xM xM
abbrev LP:=a (j LM LO) (b xM (b xN xN))
abbrev LQ:=d (u (b xI (b xI xI)) (x LL LL)) (c LP LP)
abbrev LR:=F 2 LQ LQ
abbrev iA:=a bF aI
abbrev LS:=my 5 17 5
abbrev xO:=mz 7 17 3
abbrev xP:=b xO (b xO xO)
abbrev eH:=mz 6 17 2
abbrev bI:=c fQ dD
abbrev nL:=mz 4 4 1
abbrev dO:=b nL nL
abbrev iB:=i bI dO
abbrev xQ:=c iB iB
abbrev LU:=s xQ xQ
abbrev fU:=mz 3 9 1
abbrev iC:=my 3 9 3
abbrev xR:=c iC (b iC iC)
abbrev nM:=e fU xR
abbrev LV:=f (c (d (T 1 aE iA) (b LS LS)) (b xP xP)) (b (mz 11 17 10) (e (b eH eH) (e eH (e eH (e eH (c eH (b eH (a LU (c nM nM)))))))))
abbrev LW:=g LV LV
abbrev fV:=s aH aH
abbrev iD:=X 12 0 0 (V nL) dO
abbrev nN:=mz 2 4 2
abbrev LX:=j (c nN nN) bR
abbrev LY:=f LX LX
abbrev LZ:=i (i fV iD) (b LY LY)
abbrev iE:=mz 4 10 3
abbrev xS:=d aA (b iE iE)
abbrev nO:=a xS xS
abbrev L0:=b nO nO
abbrev L1:=a nO nO
abbrev L2:=b L1 L1
abbrev xT:=my 5 10 9
abbrev cP:=mz 4 5 2
abbrev dP:=my 3 4 2
abbrev xU:=n bS bS
abbrev iF:=E 2 bS xU
abbrev xV:=L 3 aH iF
abbrev L3:=O 3 dP xV
abbrev L4:=O 5 cP (L 3 (n bF bF) L3)
abbrev L5:=H 5 cP L4
abbrev nP:=e dK a1
abbrev L6:=my 2 5 4
abbrev dQ:=r eD bE
abbrev nQ:=c L6 dQ
abbrev L7:=mz 5 7 1
abbrev xW:=mz 10 38 10
abbrev cQ:=a aA aA
abbrev a7:=a aF cQ
abbrev nR:=c a7 a7
abbrev pNY:=C 9 (v LR LR) (C 5 (h LW LW) (C 5 (a (a (i (b (ml 7 8 0 36 3 0) (b nD nD)) (c LZ LZ)) (c L0 L0)) (c L2 L2)) (a (a (G 5 m8 (O 5 w8 (D 5 m7 (D 5 (b xT xT) (y xT (H 5 cP (H 5 cP (H 5 cP (H 5 cP L5))))))))) (i (e nP (b (my 5 10 3) (j nQ (b L7 L7)))) (f m8 m8))) (b xW (b xW (b (my 10 38 38) (b xW (e a7 (d nR nR)))))))))
abbrev nS:=my 2 18 15
abbrev nT:=a aG aG
abbrev L8:=c nS nT
abbrev nU:=T 0 eD eD
abbrev fW:=e b5 nU
abbrev xX:=my 2 6 5
abbrev xY:=c xX (a aT aT)
abbrev xZ:=c aP xY
abbrev L9:=a (c aF L8) (a (i fW xZ) (a xZ xZ))
abbrev Ma:=d L9 L9
abbrev iG:=b fU fU
abbrev x0:=r w9 aT
abbrev Mb:=a x0 aI
abbrev nV:=c aP aP
abbrev nW:=e aP nV
abbrev nX:=i dH nW
abbrev eI:=c aA aA
abbrev Mc:=d eI eI
abbrev x1:=j h2 (f Mc Mc)
abbrev Md:=o (d Ma Ma) (j (d (e (g iG (E 1 (my 2 10 6) Mb)) (a nX (a nW nW))) x1) (f x1 x1))
abbrev nY:=n b5 bF
abbrev Me:=s nY aK
abbrev Mf:=c h7 h7
abbrev Mg:=a Me Mf
abbrev aB:=j aD cQ
abbrev nZ:=c aB aB
abbrev x2:=d nZ nZ
abbrev iH:=my 3 9 6
abbrev fX:=mz 3 9 2
abbrev x3:=b iH fX
abbrev x4:=b (mz 5 9 4) h1
abbrev Mh:=j (d (c x3 x3) (b Lh h3)) (f x4 x4)
abbrev x5:=c aF aF
abbrev Mi:=d x5 x5
abbrev Mj:=e aF x5
abbrev Mk:=d (d (a (o Mg Mg) x2) (a Mh Mh)) (j (d Mi (e L8 Mj)) (e aB (d x2 x2)))
abbrev Ml:=mz 70 76 66
abbrev Mm:=b (my 6 17 17) (mz 6 17 6)
abbrev eJ:=b (mz 3 17 3) (my 3 17 17)
abbrev iI:=t aY Lf
abbrev Mn:=my 2 4 1
abbrev Mo:=c Mn Mn
abbrev eK:=b (mz 3 4 3) (my 3 4 4)
abbrev n0:=G 3 aD iF
abbrev Mp:=l eK n0
abbrev Mq:=b (mz 5 7 5) (my 5 7 7)
abbrev x6:=j aZ Mq
abbrev x7:=b (mz 9 12 9) (my 9 12 12)
abbrev n1:=mz 2 19 1
abbrev Mr:=c dK dK
abbrev Ms:=a dE Mr
abbrev Mt:=f (F 3 (f Mm (d eJ (d eE Lj))) (d (G 3 iI (f (q (a Mo aZ) Mp) x6)) (j wU x7))) (j (d (e n1 (e n1 Ms)) (b (mz 11 19 11) (my 11 19 19))) (b (mz 19 20 19) (my 19 20 20)))
abbrev Mu:=F 3 Mt Mt
abbrev Mv:=my 3 139 104
abbrev n2:=a h8 aA
abbrev n3:=a aN aN
abbrev fY:=a eJ (a n3 aA)
abbrev Mw:=a fY fY
abbrev eL:=mz 4 6 2
abbrev a2:=mr 2 4
abbrev dR:=c a2 dD
abbrev Mx:=L 1 dR dR
abbrev My:=H 2 dR Mx
abbrev x8:=p eL My
abbrev x9:=z eL x8
abbrev cR:=b (mz 3 9 3) (my 3 9 9)
abbrev iJ:=c cR cR
abbrev Mz:=c iJ iJ
abbrev n4:=b (mz 3 18 3) (my 3 18 18)
abbrev MA:=c n4 n4
abbrev yA:=c MA MA
abbrev MB:=b (mz 3 36 3) (my 3 36 36)
abbrev MC:=c MB MB
abbrev MD:=b (mz 3 72 3) (my 3 72 72)
abbrev ME:=c MD MD
abbrev iK:=mz 4 4 2
abbrev MF:=b iK iK
abbrev n5:=i a2 MF
abbrev yB:=mz 4 9 2
abbrev cS:=b yB yB
abbrev iL:=mz 4 18 2
abbrev iM:=b iL iL
abbrev MG:=mz 4 37 2
abbrev iN:=Z 2 0 0 (U (V (U dI))) (V (U dI))
abbrev n6:=Z 1 0 0 (U (V iN)) (V iN)
abbrev MH:=i h0 aD
abbrev n7:=Z 3 0 0 (V n6) (V (U MH))
abbrev MI:=b iK n7
abbrev n8:=a MI MI
abbrev MJ:=a n8 n8
abbrev eM:=i aL aP
abbrev eN:=i aL eM
abbrev dS:=i aL eN
abbrev MK:=c fX dS
abbrev yC:=c (my 3 9 8) MK
abbrev yD:=a dS dS
abbrev yE:=my 2 6 6
abbrev bJ:=e yE aP
abbrev fZ:=mz 2 6 1
abbrev dT:=c fZ bG
abbrev b6:=Y 3 0 0 dG (U dT)
abbrev f0:=a b6 bJ
abbrev yF:=a bJ f0
abbrev ML:=my 2 8 7
abbrev yG:=e ML eN
abbrev MM:=a yG yG
abbrev yH:=my 2 4 4
abbrev f1:=e yH aK
abbrev f2:=a f1 f1
abbrev eO:=mr 2 5
abbrev MN:=c eO aR
abbrev yI:=r MN aI
abbrev eP:=c w0 dK
abbrev yJ:=g f2 (c yI eP)
abbrev MO:=b (mz 3 70 3) (my 3 70 70)
abbrev yK:=c MO MO
abbrev MP:=l (c (a (a (a n5 cS) iM) (b MG MG)) (a (a MJ (a n8 yC)) (b (mz 4 36 2) (a (e nS yD) yF)))) (c (h (g MM yJ) (g yJ yJ)) yK)
abbrev MQ:=C 8 (q (c Mv (b Mv (a (a (a n2 n2) fY) Mw))) (a (a (a (j x9 Mz) yA) (c MC MC)) (c ME ME))) (w MP MP)
abbrev f3:=e nN aK
abbrev eQ:=a f3 f3
abbrev dU:=c eQ eQ
abbrev yL:=d dU dU
abbrev yM:=my 4 8 3
abbrev dV:=i yM yL
abbrev yN:=a yL dV
abbrev MR:=e (a (c w4 w6) iJ) yN
abbrev dW:=mr 4 4
abbrev bT:=s bI Mo
abbrev iO:=c f3 f3
abbrev yO:=i bT iO
abbrev MS:=i dW yO
abbrev eR:=e (mz 2 10 2) aA
abbrev cT:=c eR eR
abbrev MT:=a MS cT
abbrev n9:=a eQ eQ
abbrev oA:=j aD cN
abbrev oB:=c oA oA
abbrev iP:=n dP nY
abbrev yP:=O 1 dP iP
abbrev yQ:=my 3 5 4
abbrev MU:=c yQ (b yQ aS)
abbrev bU:=i bS aH
abbrev cU:=E 1 b5 bU
abbrev iQ:=O 1 b5 cU
abbrev MV:=mz 4 5 1
abbrev iR:=b MV MV
abbrev MW:=a iQ iR
abbrev yR:=my 2 10 10
abbrev a8:=e yR aA
abbrev MX:=c a8 a8
abbrev MY:=e MW MX
abbrev cV:=e aR aU
abbrev MZ:=b cV cV
abbrev M0:=e a8 (e a8 (a MZ (c iR iR)))
abbrev M1:=t a8 M0
abbrev M2:=mz 10 18 10
abbrev M3:=b M2 (e aF Mi)
abbrev eS:=mz 4 4 3
abbrev yS:=b eS eS
abbrev oC:=c yS yS
abbrev oD:=j oC (Z 4 0 0 (U (V (U eS))) (V oC))
abbrev M4:=e L6 nQ
abbrev M5:=c M4 M4
abbrev M6:=a oD (a M5 M5)
abbrev yT:=a M6 M6
abbrev M7:=t yP iO
abbrev oE:=a bJ bJ
abbrev iS:=c oE oE
abbrev M8:=a M7 iS
abbrev M9:=my 4 38 15
abbrev b7:=b (mz 3 5 3) (my 3 5 5)
abbrev yU:=c b7 b7
abbrev Na:=G 1 dV (t (a Me yU) dV)
abbrev Nb:=o Na Na
abbrev Nc:=h Nb Nb
abbrev oF:=c aS aS
abbrev Nd:=my 3 4 1
abbrev Nf:=b Nd Nd
abbrev Ng:=s Nf Nf
abbrev Nh:=t bJ (s (c aN aN) Ng)
abbrev Ni:=a (t (j iP oF) (i bJ Nh)) M0
abbrev iT:=e oB dU
abbrev Nj:=j iT (d iS iS)
abbrev Nk:=w (d (g Ni Ni) (e M9 (a Nj Nj))) Nc
abbrev Nl:=B 24 (C 11 MQ MQ) (A 12 (F 6 (F 4 (m (a yN yN) (g MR MR)) (o (o (g MT MT) (g (c n9 (a oB oB)) (g (c eQ oB) (j (L 1 f3 yP) (s MU MU))))) (a (j MY M1) M3))) (w (m (d yT yT) (d (g M8 M8) (e M9 yT))) Nc)) (F 6 Nk Nk))
abbrev iU:=b (mz 9 11 9) (my 9 11 11)
abbrev Nm:=j Le iU
abbrev Nn:=b Nm Nm
abbrev No:=b Nn Nn
abbrev Np:=b (mz 9 17 9) (my 9 17 17)
abbrev Nq:=b Np Np
abbrev oG:=my 3 8 3
abbrev oH:=b oG oG
abbrev dX:=H 3 aL iF
abbrev yV:=b dP dP
abbrev iV:=f dX yV
abbrev oI:=my 4 6 3
abbrev Nr:=b oI eL
abbrev oJ:=d dE dE
abbrev Ns:=d oJ oJ
abbrev Nt:=b (F 3 oH (f iV Nr)) Ns
abbrev Nu:=b h1 h1
abbrev Nv:=b iI iI
abbrev a3:=c fZ fZ
abbrev iW:=Z 2 0 0 (U (V (U dI))) a3
abbrev Nw:=c iW iW
abbrev f4:=f Nw Nw
abbrev iX:=t b3 f4
abbrev Nx:=d (G 3 yV iV) (c aG aG)
abbrev yW:=a iW a1
abbrev yX:=c yW yW
abbrev yY:=j aD (a a6 a6)
abbrev a9:=a aK yY
abbrev Ny:=mz 5 34 3
abbrev Nz:=d a9 (b Ny Ny)
abbrev NA:=b Nz Nz
abbrev yZ:=mz 3 4 2
abbrev NB:=b yZ yZ
abbrev NC:=j NB bR
abbrev iY:=f NC NC
abbrev y0:=b iY iY
abbrev y1:=t iX (c y0 y0)
abbrev iZ:=mz 8 9 5
abbrev dY:=s aT aT
abbrev oK:=t a2 dY
abbrev ND:=j oK dO
abbrev NE:=b iZ (b iZ iZ)
abbrev eT:=Z 2 0 0 (U (V (U dI))) aO
abbrev i0:=c eT eT
abbrev bK:=f i0 i0
abbrev NF:=mz 3 4 1
abbrev f5:=j (b NF NF) bR
abbrev oL:=my 3 8 5
abbrev b8:=mr 2 8
abbrev y2:=n oL (x oL (e b8 m3))
abbrev NG:=n f5 y2
abbrev NH:=H 2 bK (L 1 NG NG)
abbrev NI:=C 8 (l (a No No) (l (b Nq Nq) (a (s Nt (c Nu Nu)) (b Nv Nv)))) (A 5 (e (a (l iX Nx) (d yX yX)) (c NA NA)) (v (F 1 y1 (s (x iZ (f ND (f cV cV))) (b iZ (b NE NE)))) (G 4 y1 (L 2 NH NH))))
abbrev i1:=my 2 18 9
abbrev NJ:=e i1 eF
abbrev oM:=a aK b7
abbrev y3:=e b3 aE
abbrev y4:=mz 4 8 2
abbrev b9:=b y4 y4
abbrev eU:=d dQ dQ
abbrev y5:=a oK eU
abbrev NK:=mz 4 17 2
abbrev f6:=b NK NK
abbrev y6:=r bF aI
abbrev oN:=r y6 a0
abbrev i2:=g eE oN
abbrev dZ:=t dD dY
abbrev eV:=a dZ dZ
abbrev oO:=c eK eK
abbrev oP:=my 3 4 3
abbrev y7:=b oP aN
abbrev i3:=s (c oP y7) oO
abbrev y8:=i oO i3
abbrev bV:=a yW nT
abbrev oQ:=c bV bV
abbrev NL:=a (a (a (c eV eV) y8) (c f6 f6)) (c oQ oQ)
abbrev NM:=e (h (a (g b9 y5) f6) (n i2 i2)) NL
abbrev NN:=k (q (a (a (b (my 4 16 10) n9) (c (a dS cR) NJ)) (a MJ (a (c oM (i (my 2 3 2) y3)) (i fW n8)))) NM) (k NL NM)
abbrev eW:=mr 2 7
abbrev f7:=b (mz 3 7 3) (my 3 7 7)
abbrev f8:=f aH aH
abbrev y9:=my 3 6 4
abbrev zA:=i yH bR
abbrev NO:=c zA zA
abbrev NP:=t (e eW f7) (t (c f8 (b y9 y9)) NO)
abbrev NQ:=mz 5 10 3
abbrev i4:=d aA (b NQ NQ)
abbrev NR:=a i4 i4
abbrev zB:=b NR NR
abbrev NS:=b nI nI
abbrev NT:=t aR bR
abbrev NU:=b NT NT
abbrev NV:=a (i (x cP iQ) NU) (b h3 h3)
abbrev NW:=t a2 yV
abbrev aM:=d nU nU
abbrev NX:=a NW aM
abbrev NY:=mz 8 9 4
abbrev zC:=b NY NY
abbrev i5:=r dR bI
abbrev i6:=n h5 i5
abbrev zD:=my 3 8 4
abbrev NZ:=b zD zD
abbrev zE:=c f5 f5
abbrev zF:=a aN cR
abbrev N0:=c zF zF
abbrev zG:=b i4 i4
abbrev N1:=c w3 i1
abbrev zH:=b (mz 7 18 7) (my 7 18 18)
abbrev N2:=t eQ iT
abbrev zI:=T 1 aO MN
abbrev N3:=g aE zI
abbrev eX:=j aD b7
abbrev zJ:=a eX aA
abbrev N4:=d zJ zJ
abbrev N5:=mz 8 17 4
abbrev zK:=b N5 N5
abbrev N6:=mz 5 14 3
abbrev zL:=d a6 (b N6 N6)
abbrev N7:=b zL zL
abbrev f9:=f f5 f5
abbrev zM:=b f9 f9
abbrev N8:=my 6 8 3
abbrev N9:=b N8 N8
abbrev Oa:=b (f (T 0 bI bI) N9) zM
abbrev oR:=s zM Oa
abbrev Ob:=a oR oR
abbrev zN:=b b4 b4
abbrev Oc:=j iO zN
abbrev Od:=c Oc Oc
abbrev Oe:=mz 7 9 7
abbrev Of:=my 7 9 9
abbrev Og:=b Oe Of
abbrev Oh:=f MK (b Oe Og)
abbrev i7:=mz 3 3 2
abbrev zO:=Z 3 0 0 (V (U aH)) (U (V (U aH)))
abbrev zP:=mz 5 7 2
abbrev zQ:=my 6 10 10
abbrev zR:=mz 6 10 6
abbrev oS:=e aA eI
abbrev zS:=b zR oS
abbrev Oi:=mz 5 18 3
abbrev zT:=d aF (b Oi Oi)
abbrev Oj:=b zT zT
abbrev oT:=c eQ eV
abbrev oU:=c dZ f3
abbrev zU:=Y 4 0 0 (U (V eS)) (U Ng)
abbrev zV:=a oU zU
abbrev oV:=E 1 b5 nY
abbrev bL:=r aI aI
abbrev d0:=a bL a1
abbrev zW:=a eR eR
abbrev zX:=a (g (a oT oT) (g zV (i oV zV))) (a (a (r zU oU) oT) (c (c d0 d0) zW))
abbrev i8:=r aG aG
abbrev oW:=a fR i8
abbrev cA:=r w9 bE
abbrev i9:=T 1 aO cA
abbrev Ok:=g fR (r i9 a0)
abbrev oX:=T 0 aE aG
abbrev jA:=a NW eU
abbrev zY:=b (my 4 9 9) (mz 4 9 4)
abbrev zZ:=i aL aS
abbrev aV:=b (mz 3 11 3) (my 3 11 11)
abbrev z0:=a zZ aV
abbrev oY:=d i8 i8
abbrev Ol:=d i8 oY
abbrev Om:=a (d z0 z0) Ol
abbrev On:=e MW (b zQ oS)
abbrev Oo:=j MY (i a8 M1)
abbrev Op:=g fR oN
abbrev oZ:=c fR fR
abbrev z1:=f aT aT
abbrev jB:=t a2 z1
abbrev z2:=a jB eU
abbrev Oq:=a z2 cS
abbrev z3:=s bT bT
abbrev o0:=c zW zW
abbrev Os:=mz 2 6 2
abbrev jC:=e Os aP
abbrev cW:=c jC jC
abbrev Ot:=mz 4 6 3
abbrev eY:=c Ot (b Ot (d dG dG))
abbrev z4:=a cW (a eY cW)
abbrev Ou:=a (a (a z3 cT) o0) (a z4 z4)
abbrev jD:=b (my 4 19 19) (mz 4 19 4)
abbrev eZ:=a aG a1
abbrev Ov:=a jD (d eZ eZ)
abbrev z5:=d Ov Ov
abbrev d1:=t dD eK
abbrev o1:=a d1 d1
abbrev Ow:=e h5 o1
abbrev bA:=mz 2 11 1
abbrev a4:=c bA bA
abbrev Ox:=c bG bG
abbrev d2:=a aZ Ox
abbrev z6:=e bA d2
abbrev o2:=e bA (e bA (e bA (e bA z6)))
abbrev o3:=e bA o2
abbrev z7:=d a4 o3
abbrev Oy:=my 2 5 3
abbrev z8:=b (my 4 6 6) (mz 4 6 4)
abbrev z9:=e bG z8
abbrev Oz:=j (E 1 Oy cA) z9
abbrev OA:=j aU Mq
abbrev OB:=d OA OA
abbrev OC:=mz 18 18 15
abbrev o4:=a aG a0
abbrev o5:=a o4 eF
abbrev OD:=a iA a0
abbrev jE:=b (my 4 5 5) (mz 4 5 4)
abbrev Aa:=a oK jE
abbrev OE:=b zQ zR
abbrev OF:=d eP OE
abbrev OG:=F 3 (m (d z5 z5) (m z5 (h (j (f Ow Ow) z7) (f (F 1 Oz Oz) OB)))) (F 3 (j (f (d N1 Ln) (f wV wV)) (X 54 0 0 (V OC) OC)) (d (k o5 (k o5 (k o5 (g (o OD OD) (a Aa zY))))) (a (j OF OB) (b (my 10 18 18) M2))))
abbrev OH:=B 10 (C 7 (w (o zX zX) (k zX (b (k (a oW bV) (g (o Ok Ok) (g (d oX oX) (a jA zY)))) (a Om Om)))) (k (h (a (F 1 On On) M3) (g Oo Oo)) (e (g (n Op Op) (g oZ Oq)) (d Ou Ou)))) (y OG OG)
abbrev pPF:=B 184 (A 35 (C 18 LJ LJ) (F 18 pNY (B 12 (w (g Md Md) (h Mk Mk)) (B 12 (b Ml Ml) (F 6 Mu Mu))))) (A 92 (C 46 Nl Nl) (F 46 (F 24 (C 11 NI NI) (C 12 (B 6 NN NN) (w (v (W (a (F 1 NP NP) zB) (h (c NS NS) (n NV NV))) (a (W (a (o NX NX) zC) (H 1 (c (c i6 NZ) zE) (x (d N0 N0) (i y2 zG)))) (b (b (j wU iU) (d N1 zH)) (j N2 (t (j nG iR) N2))))) (l (e (a (e N3 N4) zK) (a (c N7 N7) Ob)) (l (f (c Od Od) (b Oh (e (j (i i7 zO) (b zP (b zP zP))) (b zQ zS)))) (e (a Nx zC) (c Oj Oj))))))) (F 23 OH OH)))
abbrev cB:=a aD wT
abbrev aQ:=a cB m3
abbrev bW:=d aQ aQ
abbrev a5:=d aQ bW
abbrev bM:=mz 2 15 1
abbrev cX:=e bM aQ
abbrev d3:=d bW bW
abbrev gA:=f d3 d3
abbrev OI:=j a5 (j cX gA)
abbrev OJ:=mz 4 38 2
abbrev Ab:=b OJ OJ
abbrev e0:=d a7 Ab
abbrev OK:=mz 8 38 4
abbrev OL:=b OK OK
abbrev e1:=d e0 OL
abbrev OM:=a e1 e1
abbrev Ac:=a (a OI e1) OM
abbrev ON:=a n0 aC
abbrev OO:=a ON aF
abbrev o6:=a aF aF
abbrev Ad:=c wZ wZ
abbrev Ae:=T 2 eD xU
abbrev OP:=mz 2 70 1
abbrev OQ:=E 2 (my 2 139 70) (a (h Ad (a (h aE (h aO Ae)) eF)) (c OP OP))
abbrev Af:=W OQ OQ
abbrev OR:=c iG iG
abbrev OS:=e iG nM
abbrev Ag:=j (b Of Og) (f OR OS)
abbrev e2:=c fU iG
abbrev Ah:=f e2 OS
abbrev Ai:=mz 9 9 9
abbrev Aj:=b Ai (X 0 0 0 (V Ai) Ai)
abbrev OT:=a (j (d e2 (e fU nM)) Ah) (a Aj Aj)
abbrev Ak:=c a9 a9
abbrev cY:=t bS aD
abbrev OU:=L 1 cY cY
abbrev Al:=H 2 cY OU
abbrev OV:=q aP Al
abbrev e3:=a a9 o6
abbrev Am:=c e3 e3
abbrev o7:=e e3 Am
abbrev OW:=mz 5 34 2
abbrev OX:=d a9 (b OW OW)
abbrev gB:=s bT f1
abbrev An:=b (my 4 8 4) y4
abbrev OY:=mz 4 9 1
abbrev OZ:=b OY OY
abbrev O0:=a (a An OZ) Lu
abbrev Ao:=my 2 14 7
abbrev O1:=e Ao (b (my 4 14 14) (mz 4 14 4))
abbrev O2:=b O1 O1
abbrev O3:=e Oy eT
abbrev O4:=c O3 O3
abbrev o8:=a f9 f9
abbrev Ap:=my 4 8 5
abbrev o9:=my 5 8 3
abbrev pA:=b o9 o9
abbrev O5:=b o9 pA
abbrev Aq:=f O5 O5
abbrev O6:=b o8 (j (e oL (e oL (b Ap xJ))) Aq)
abbrev O7:=i bK O6
abbrev jF:=c eJ eJ
abbrev O8:=b fX fX
abbrev cZ:=c fX O8
abbrev pB:=b (mz 3 35 3) (my 3 35 35)
abbrev Ar:=c pB pB
abbrev O9:=c jF jF
abbrev pC:=Z 2 0 0 (U (V (U dI))) bE
abbrev pD:=s dR MH
abbrev gC:=b eL eL
abbrev bN:=i aL aK
abbrev As:=f bN bN
abbrev Pa:=g O9 (a (f (c (O 1 pC pD) gC) (b As As)) Mz)
abbrev pE:=c f2 f2
abbrev At:=i dZ pE
abbrev jG:=t aR cV
abbrev pF:=i aR jG
abbrev Pb:=i aR pF
abbrev pG:=i aR Pb
abbrev Pc:=f dU (b pG pG)
abbrev Pd:=a f2 f2
abbrev pH:=c Pd Pd
abbrev aJ:=mz 2 7 1
abbrev bX:=e aJ cB
abbrev Au:=e aJ bX
abbrev Pe:=e aJ (e aJ Au)
abbrev Pf:=t aJ Pe
abbrev pI:=i aJ Pf
abbrev Pg:=f dU (b pI pI)
abbrev Ph:=mz 3 69 1
abbrev Pj:=b Ph Ph
abbrev Pk:=my 7 69 69
abbrev Av:=i aH (f dJ dJ)
abbrev jH:=b (mz 3 12 3) (my 3 12 12)
abbrev jI:=a eX jH
abbrev Aw:=mz 3 35 1
abbrev Pl:=a (a (a Av Av) (b (my 3 19 18) jI)) (c Aw (b Aw Aw))
abbrev Pm:=g Ad i2
abbrev c0:=mz 2 35 1
abbrev pJ:=c c0 c0
abbrev Pn:=a i2 pJ
abbrev jJ:=a cY aS
abbrev Po:=a jJ cR
abbrev Pp:=a Po n4
abbrev Ax:=h (a (a Po eJ) pB) (g Pp Pp)
abbrev pK:=i aR nJ
abbrev Ay:=a pK h3
abbrev pL:=b (mz 5 35 5) (my 5 35 35)
abbrev Az:=b (mz 5 70 5) (my 5 70 70)
abbrev Pq:=a (a Ay nI) pL
abbrev Pr:=j aZ Pb
abbrev AA:=b (d (k (g Pm Pn) Ax) (a (a (a Ay Ay) pL) Az)) (a (d Pq Pq) (a (a (b (my 10 17 17) (mz 10 17 10)) (f (d nP (f pF pF)) (f Pr Pr))) (b (my 10 35 35) (mz 10 35 10))))
abbrev Ps:=mz 4 34 2
abbrev Pt:=b Ps Ps
abbrev Pu:=d a9 Pt
abbrev jK:=d bX bX
abbrev Pv:=t aJ jK
abbrev Pw:=d aF iM
abbrev Px:=mz 4 70 2
abbrev Py:=d e3 (b Px Px)
abbrev pM:=a (a Pu (a (a Pv (b (mz 7 10 7) (my 7 10 10))) Pw)) Py
abbrev gD:=a bU aS
abbrev AB:=g aC gD
abbrev AC:=a AB aF
abbrev Pz:=g a9 AC
abbrev AD:=r iA a0
abbrev PA:=g eE AD
abbrev PB:=a PA pJ
abbrev PC:=g Pm PB
abbrev PD:=mz 2 33 1
abbrev PE:=g (a (c PD PD) o5) Pn
abbrev PF:=n PE PE
abbrev PG:=c yF yF
abbrev bO:=b (mz 3 8 3) (my 3 8 8)
abbrev AE:=e b3 bO
abbrev pN:=e a2 bI
abbrev AF:=c bJ bJ
abbrev jL:=e (my 2 18 18) aF
abbrev AG:=a a8 a8
abbrev AH:=a AF (a zN AF)
abbrev PH:=my 6 69 65
abbrev AI:=g Ad PA
abbrev pO:=t dZ iO
abbrev AJ:=f pO pO
abbrev PI:=a AJ AJ
abbrev AK:=d h4 h4
abbrev jM:=a jC jC
abbrev jN:=c jM jM
abbrev AL:=a yO jN
abbrev PJ:=mz 6 7 5
abbrev PK:=mz 8 17 3
abbrev d4:=my 2 9 6
abbrev AM:=d aG aG
abbrev jO:=mz 8 9 3
abbrev PL:=b jO jO
abbrev PM:=mz 4 4 4
abbrev PN:=X 0 0 0 PM (V PM)
abbrev PO:=mz 5 10 2
abbrev PP:=b PO PO
abbrev jP:=d aA PP
abbrev PQ:=mz 5 18 2
abbrev PR:=d aF (b PQ PQ)
abbrev AN:=mz 3 6 2
abbrev pP:=b AN AN
abbrev jQ:=mz 5 5 2
abbrev PS:=b jQ jQ
abbrev c1:=mz 3 3 1
abbrev AO:=X 6 0 0 (V c1) c1
abbrev PT:=i aT AO
abbrev bY:=b jQ (t (j (b h0 h0) aD) PT)
abbrev AP:=b (mz 5 18 5) (my 5 18 18)
abbrev PU:=e i1 AP
abbrev PV:=b PU PU
abbrev PW:=A 18 (D 10 (y (l (d (c (my 3 69 23) Pj) (b Pk (b (mz 7 69 7) Pk))) (d (q (my 3 70 25) (a (p (my 3 35 33) (l eJ (a Mp cR))) (a (a Av e2) (a e2 e2)))) (d Pl Pl))) AA) (y AA AA)) (D 11 (D 7 (b pM pM) (B 7 pM (b (w (h Pz (g AC AC)) (W PC PC)) pM))) (D 6 (n (W PF PF) (a (g (a pH PG) (a (g (b AE AE) (i (c pN aN) AF)) (c jL jL))) (a (a (i dZ iS) (c AG AG)) (a AH AH)))) (l (c (p PH (p PH (m AI (o AI AI)))) (a (a PI (e (a AK cS) AL)) (a PI (a AJ (j pO (b PJ (b PJ Pe))))))) (g (x (g (b PK PK) (a (d (E 1 d4 i9) (e d4 AM)) PL)) (a (j (t (j pN PN) (s (s y7 y7) NO)) (b jP jP)) (b PR PR))) (a (j (s (i (mr 3 6) (e bH (c pP pP))) (t (e Os jC) (s PS (X 15 0 0 (V jQ) bY)))) (i (e b3 bK) Oa)) (c PV PV))))))
abbrev PX:=D 36 (A 12 (B 15 (b Ac Ac) (B 15 Ac (C 8 (E 4 (z (my 3 139 70) (a (a OO o6) (a o6 o6))) Af) (w Af Af)))) (D 6 (B 6 (a (a (a Ag Ag) OT) (a (a Ag (a Ah Ah)) OT)) (B 6 (my 9 139 130) (C 6 (b (my 3 139 115) (a (a (a (a eN cR) eJ) fY) Mw)) (a (A 6 (e a9 Ak) (a (A 6 (f nV nV) (G 3 Al (O 3 dH OV))) Mj)) o7)))) (l (c (l (b OX OX) (c (a (l (a gB gB) (i (z oP (p oP dX)) cW)) z4) (c O0 O0))) (a (a (c O2 O2) (i (f O4 O4) O6)) (a O7 O7))) (b (E 2 (a (g jF (a (j iP (f fV fV)) (e iH cZ))) Ar) (g Pa Pa)) (a (e (my 4 35 15) (a (j iT (d At At)) (a Pc Pc))) (e (my 4 35 14) (a (d pH pH) (j yL Pg)))))))) PW
abbrev PY:=C 63 PX PX
abbrev cC:=my 9 15 8
abbrev AQ:=b cC cC
abbrev PZ:=b AQ AQ
abbrev P0:=b PZ PZ
abbrev gE:=my 3 15 9
abbrev P1:=g (h (Y 3 0 0 (U (V i7)) (U (b i7 i7))) OU) (i cY (c y9 pP))
abbrev jR:=my 5 15 6
abbrev pQ:=b jR jR
abbrev P2:=b cC AQ
abbrev AR:=b P2 P2
abbrev P3:=b (d (q gE P1) (b jR pQ)) AR
abbrev AS:=my 6 9 3
abbrev P4:=b AS (mz 6 9 2)
abbrev P5:=d dE oJ
abbrev P6:=e aY (e aY P5)
abbrev P7:=t aY P6
abbrev AT:=f P4 P7
abbrev e4:=mr 3 5
abbrev P8:=x e4 e4
abbrev P9:=W P8 P8
abbrev AU:=e dF (c xR xR)
abbrev pR:=my 9 15 7
abbrev AV:=b pR pR
abbrev Qa:=b AV AV
abbrev Qb:=c pR (b Qa Qa)
abbrev Qc:=mz 8 34 4
abbrev Qd:=d Pu (b Qc Qc)
abbrev Qe:=z (my 3 15 12) P1
abbrev jS:=b a5 a5
abbrev gF:=e bM d3
abbrev gG:=j aQ gA
abbrev Qf:=b gG gG
abbrev AW:=mz 7 7 2
abbrev AX:=c b5 bI
abbrev Qg:=a AO AX
abbrev Qh:=my 2 3 0
abbrev cD:=a aD (c Qh Qh)
abbrev AY:=c cD cD
abbrev pS:=i yH AY
abbrev AZ:=i b5 bT
abbrev Qi:=b (mr 4 5) AZ
abbrev c2:=Z 6 0 0 (U (V (U c1))) dJ
abbrev pT:=s c2 c2
abbrev A0:=G 3 (X 35 0 0 (V AW) (b (f Qg pS) (b AW AW))) (n (F 1 Qi Qi) (i (e eO b7) (c (d cD cD) pT)))
abbrev Qj:=my 2 8 1
abbrev e5:=a cB (c Qj Qj)
abbrev pU:=a dX aN
abbrev d5:=d a5 a5
abbrev Qk:=my 6 15 9
abbrev Ql:=j pN aM
abbrev pV:=c a2 fQ
abbrev c3:=r pV aO
abbrev A1:=o c3 c3
abbrev Qm:=h Ql A1
abbrev Qn:=q e5 Qm
abbrev pW:=my 3 15 6
abbrev A2:=b pW pW
abbrev pX:=c pW A2
abbrev Qo:=A 6 (F 6 A0 (q (q e5 (l h8 pU)) A0)) (F 3 A0 (p d5 (d (p Qk Qn) (c pX pX))))
abbrev pQH:=A 33 (A 9 (A 6 (s P0 P0) (L 3 P3 P3)) (a (O 9 (b AT AR) (D 9 cC (B 9 cC (B 9 cC (B 9 cC (B 9 cC (B 9 cC (f (E 9 dF (H 8 e4 (F 4 P9 P9))) AU)))))))) (s Qb Qb))) (B 30 (l (b Qd Qd) (a (f (e Qe jS) (b gF gF)) Qf)) (A 15 Qo Qo))
abbrev Qp:=my 10 34 34
abbrev Qq:=mz 10 34 10
abbrev Qr:=b (mz 5 34 5) (my 5 34 34)
abbrev Qs:=b Qr Qr
abbrev Qt:=c Qs Qs
abbrev e6:=t bM (d aQ d5)
abbrev pY:=j aQ e6
abbrev Qu:=b pY pY
abbrev Qv:=b cC AR
abbrev pZ:=b Az Az
abbrev Qw:=c pZ pZ
abbrev A3:=c (b (e e3 (d Am Am)) (d pZ pZ)) (c Qw Qw)
abbrev e7:=my 3 15 8
abbrev p0:=my 11 15 7
abbrev A4:=b p0 p0
abbrev Qx:=f (q e7 (q e7 (q e7 (z e7 (a n0 aA))))) (b p0 A4)
abbrev Qy:=c dF (b iH iH)
abbrev A5:=a pT Qy
abbrev jT:=b pR AV
abbrev A6:=f (d A5 A5) jT
abbrev Qz:=f jT jT
abbrev QA:=a (l Qx Qx) (a A6 Qz)
abbrev A7:=H 3 dP L3
abbrev A8:=l (c aK aK) A7
abbrev A9:=mz 7 9 3
abbrev QB:=b A9 A9
abbrev Ba:=mz 7 35 3
abbrev Bb:=a aS dL
abbrev QC:=a Bb (b (mz 3 20 3) (my 3 20 20))
abbrev QD:=c QC QC
abbrev Bc:=A 6 QA (k (a (l xP (a (k (c fX dF) A8) (b A9 QB))) (b Ba (b Ba Ba))) (a (l (d jF jF) (a (f (q zD (p (my 3 8 6) pU)) (f oF oF)) (d iJ iJ))) (d QD QD)))
abbrev bB:=d aQ d3
abbrev e8:=e bM bW
abbrev QE:=j e8 gG
abbrev p1:=j bB QE
abbrev QF:=b p1 p1
abbrev e9:=b bB bB
abbrev Bd:=b e9 e9
abbrev QG:=i bB (s Bd Bd)
abbrev Be:=my 3 15 7
abbrev p2:=c Be (b Be Be)
abbrev QH:=d A5 (c p2 p2)
abbrev Bf:=b QH e9
abbrev fA:=a dJ dJ
abbrev QI:=Z 6 0 0 (U (V (U c1))) fA
abbrev Bg:=my 5 9 3
abbrev jU:=a gG gG
abbrev QJ:=b jU jU
abbrev jV:=c jS jS
abbrev p3:=e a5 jV
abbrev QK:=c bB Bd
abbrev p4:=f QK QK
abbrev QL:=mz 15 35 6
abbrev QM:=b QL QL
abbrev gH:=my 2 35 28
abbrev QN:=c gH oW
abbrev QO:=e gH QN
abbrev gI:=i aR pK
abbrev QP:=j aZ gI
abbrev p5:=a nH QP
abbrev QQ:=my 6 70 70
abbrev QR:=mz 6 70 6
abbrev QS:=c yK yK
abbrev Bh:=c QS QS
abbrev p6:=d (c QQ (b QR (b QQ (b QR o7)))) Bh
abbrev p7:=d e8 e8
abbrev QT:=d cX p7
abbrev Bi:=a (a (j d5 (f a5 QT)) jU) (a jU jU)
abbrev Bj:=b Bi Bi
abbrev Bk:=mz 6 17 3
abbrev p8:=b Bk (b Bk Bk)
abbrev jW:=O 3 aK xV
abbrev Bl:=mz 6 9 3
abbrev p9:=b Bl (b Bl Bl)
abbrev c4:=my 3 5 2
abbrev jX:=mz 5 5 4
abbrev Bm:=my 5 6 3
abbrev qA:=b Bm Bm
abbrev QU:=f (q dH Al) (b Bm qA)
abbrev QV:=A 6 (l (a p8 p8) (l p8 (a (F 3 (c xY xY) (O 3 bN jW)) p9))) (A 6 (a (a (e (my 3 8 7) (i c4 (i c4 (i c4 (b jX jG))))) p9) (a p9 p9)) (A 6 p8 (l QU QU)))
abbrev fB:=b (mz 5 6 5) (my 5 6 6)
abbrev qB:=t bG fB
abbrev gJ:=b (my 6 11 11) (mz 6 11 6)
abbrev Bn:=a qB gJ
abbrev d6:=mr 2 6
abbrev jY:=e bG a3
abbrev QW:=f (e d6 jY) fB
abbrev QX:=h (a Bn Bn) (h Bn (g QW QW))
abbrev qC:=j aD f7
abbrev QY:=d qC qC
abbrev QZ:=a zI a0
abbrev qD:=r aT a3
abbrev Q0:=d qD qD
abbrev Q1:=g Mm (d QZ (a Q0 Q0))
abbrev Q2:=k Ax Ax
abbrev pQX:=C 132 PY (C 48 (A 36 (c pQH (a (a (c (b Qp (b Qq (b Qp (b Qq (e a9 (d Ak Ak)))))) (c Qt Qt)) (a (b pY (b Qu Qu)) (b (b (mz 15 18 8) (f AT AT)) (f Qv Qv)))) A3)) (c (B 24 Bc (B 12 Bc Bc)) (a (a (b p1 (b QF QF)) (a QG QG)) A3))) (A 39 (a (D 6 (l (j Bf (i (j (c QI QI) (e dF (b Bg (b Bg Bg)))) (f Bf Bf))) (b (a (f (p (my 9 15 9) (d (l (b (my 4 7 7) (mz 4 7 4)) (a (O 3 dD dX) aM)) pQ)) jT) Qz) QJ)) (b QA (a (i (b QH p3) p4) (a p4 p4)))) (c (b (a QM (d QO (e gH (a (d p5 p5) (d i8 (d oY oY)))))) p6) (b p6 p6))) (c (B 39 Bj (C 21 (D 18 (my 6 139 132) (D 9 QV QV)) (D 12 (A 5 (u QX QX) (h (l O9 (b (k o4 (g (o iA iA) Aa)) (a QY QY))) (x Q1 Q1))) (B 6 Q2 Q2)))) (b Bi (b Bj Bj)))))
abbrev qE:=a aE aG
abbrev Q3:=a qE qE
abbrev Q4:=a Q3 (a eE nT)
abbrev Q5:=a bV bV
abbrev Q6:=g Q4 (a i2 bV)
abbrev Q7:=E 2 (my 2 139 126) (E 2 (a Q4 Q5) (n Q6 Q6))
abbrev gK:=i aL aC
abbrev Bo:=a cQ cQ
abbrev d7:=c bS aL
abbrev Bp:=j d7 bN
abbrev Q8:=a (a Bp aA) aF
abbrev Q9:=mz 4 69 2
abbrev Ra:=a eE o4
abbrev qF:=c Ra Ra
abbrev Rb:=a (b Q9 Q9) (a qF qF)
abbrev Rc:=a aC cR
abbrev Rd:=a a9 (a Rc aF)
abbrev gL:=Y 5 0 0 bL (U eP)
abbrev Re:=a (e (my 2 34 34) a9) (a (a yG gL) jL)
abbrev Rf:=a Q3 pJ
abbrev Bq:=a (a (a h6 a0) eF) bV
abbrev Rg:=g Rf Bq
abbrev Rh:=n Rg Rg
abbrev Ri:=w (a (e (my 2 138 129) (a Rd Rd)) (a Re Re)) (h Rh Rh)
abbrev Br:=a aC qC
abbrev Rj:=a Br aF
abbrev Rk:=a (a Br Rc) Rj
abbrev Bs:=a bU b7
abbrev qG:=a c2 c2
abbrev Bt:=a qG cZ
abbrev Bu:=b c1 c1
abbrev jZ:=s Bu Bu
abbrev qH:=r c2 jZ
abbrev Rl:=a cZ cZ
abbrev Bv:=a qH cZ
abbrev j0:=Z 6 0 0 (U (V (U c1))) c2
abbrev Rm:=a jZ j0
abbrev Rn:=a (a Bv (a Rm Rm)) (a Bt Rl)
abbrev Bw:=mz 3 35 2
abbrev Bx:=c iE (b iE (d bL bL))
abbrev By:=a (i AZ (b jG (b jX jX))) (e iE Bx)
abbrev gM:=T 0 aO aO
abbrev Bz:=a gM aG
abbrev qI:=g (c Bz Bz) (a z2 AK)
abbrev BA:=mz 4 35 3
abbrev BB:=b BA (b BA BA)
abbrev Ro:=c qI BB
abbrev Rp:=a gM h4
abbrev Rq:=r Rp Rp
abbrev BC:=mz 4 69 3
abbrev BD:=mz 4 18 3
abbrev Rr:=mz 3 10 1
abbrev Rs:=mz 3 20 1
abbrev Rt:=E 1 (my 2 139 131) (g Pj (a (a (a (j nA Bu) (b Rr Rr)) (b Rs Rs)) QN))
abbrev Ru:=n Rt Rt
abbrev Rv:=E 4 (my 4 278 85) (h Ru Ru)
abbrev cE:=d cB cB
abbrev c5:=d cB cE
abbrev j1:=t aJ c5
abbrev qJ:=mz 7 7 4
abbrev qK:=b qJ (b qJ qJ)
abbrev Rw:=i (f bN AZ) (b (a j1 j1) (a qK qK))
abbrev fC:=f aN aN
abbrev Rx:=n d6 d6
abbrev qL:=E 2 d6 Rx
abbrev gN:=q fZ qL
abbrev Ry:=q bG gN
abbrev Rz:=F 3 fC Ry
abbrev qM:=mz 7 9 4
abbrev RA:=b qM (b qM qM)
abbrev RB:=c qM (b RA RA)
abbrev j2:=i aJ j1
abbrev RC:=i aJ j2
abbrev BE:=j cB RC
abbrev RD:=j jK BE
abbrev BF:=mz 7 35 4
abbrev RE:=b (a RD Pw) (b BF (b BF BF))
abbrev BG:=E 1 h5 i6
abbrev BH:=i BG (b iX iY)
abbrev j3:=t aH dJ
abbrev BI:=mz 5 7 3
abbrev RF:=b Oh (e (j j3 (b BI (b BI BI))) (b zR zS))
abbrev RG:=f (n BH BH) RF
abbrev RH:=e i5 oH
abbrev RI:=D 6 (a (l (c Rw Rw) (e (p (mz 7 18 4) (a (q d4 Rz) QB)) (a RB RB))) (c RE RE)) (h (h RG RG) (h (f oR oR) (F 2 RF (t (F 1 RH RH) y1))))
abbrev qN:=my 5 15 8
abbrev RJ:=i aU bY
abbrev qO:=mz 3 5 2
abbrev qP:=mr 3 3
abbrev RK:=x qP qP
abbrev RL:=H 4 qP (L 2 RK RK)
abbrev RM:=c aU aU
abbrev RN:=D 5 qN (y qN (A 5 RJ (f (E 5 qO RL) RM)))
abbrev RO:=E 5 qN RN
abbrev j4:=b p0 (b A4 A4)
abbrev BJ:=mz 6 6 3
abbrev RP:=Z 1 0 0 (U (V iN)) bI
abbrev RQ:=b BJ (f RP zA)
abbrev RR:=my 3 9 5
abbrev RS:=c RR (a AO f8)
abbrev BK:=my 3 9 4
abbrev RT:=Y 12 0 0 RS (U (c BK (b BK BK)))
abbrev j5:=j RQ RT
abbrev BL:=d j5 j5
abbrev BM:=my 5 15 7
abbrev RU:=b BM BM
abbrev BN:=c BM (b RU RU)
abbrev qQ:=c BN BN
abbrev RV:=f qQ qQ
abbrev RW:=my 2 17 1
abbrev RX:=my 2 6 0
abbrev BO:=c RX RX
abbrev d8:=a aD BO
abbrev RY:=my 2 9 0
abbrev RZ:=c RY RY
abbrev R0:=a d8 RZ
abbrev R1:=a (c RW RW) R0
abbrev R2:=e R1 (a zJ aF)
abbrev R3:=a y5 cS
abbrev R4:=h zK (o R3 R3)
abbrev R5:=my 2 17 2
abbrev qR:=a (c R5 R5) R0
abbrev BP:=d d2 d2
abbrev R6:=e bA BP
abbrev BQ:=d R6 R6
abbrev BR:=d d2 BP
abbrev R7:=e bA BR
abbrev R8:=d z6 z6
abbrev BS:=mz 15 35 7
abbrev R9:=c (y (A 5 (a (f RO j4) (b gG (f j5 BL))) (a (f RN qQ) RV)) (b (w (e Bq (a R2 R2)) (h R4 R4)) (a (b (mz 15 35 8) (d (c qR bV) (a (j BP (f d2 BQ)) (j R7 (f R8 R8))))) (b BS (b BS BS))))) A3
abbrev BT:=mz 15 17 7
abbrev Sa:=b e7 e7
abbrev Sb:=l (a A6 A6) (l (b BT (b BT BT)) (f (k (c Sa Sa) (q e7 (a jW eI))) jT))
abbrev Sc:=B 6 (a (a (f (z bW Qe) e9) Qf) QJ) (p Sb Sb)
abbrev Sd:=C 132 PY (C 66 (D 36 (B 15 (C 8 (p (h Q7 Q7) (d (g (h (a (a gK cQ) Bo) (g Q8 Q8)) (a Pz e3)) (a Rb Rb))) (B 4 Ri Ri)) (C 8 (D 5 (e (g (g Rk (a (a (g aC Bs) yD) fY)) (g Rk (a (g Br (a gD dS)) fY))) (a (a (a (a Bt Bt) (a (r qH cZ) Rl)) Rn) (a (a (a Bv Bv) (c Bw (b Bw Bw))) Rn))) (h (h (g (a By By) Ro) (c (g qI qI) (a BB BB))) (g (c (g (d Rq Rq) qI) (b BC (b BC BC))) (a Ro (a By (e BD (c BD (b BD oY)))))))) (D 4 Rv Rv))) PW) (A 33 (A 15 (D 9 RI RI) R9) (A 15 (D 9 Sc Sc) R9)))
abbrev BU:=C 258 Sd Sd
abbrev bC:=a dY dY
abbrev gO:=e b3 bC
abbrev Se:=f (b gO (b Ap Ap)) zE
abbrev Sf:=mz 5 22 3
abbrev BV:=d aB (b Sf Sf)
abbrev j6:=a h8 h7
abbrev Sg:=e (a y6 a1) (d j6 j6)
abbrev Sh:=i a2 dZ
abbrev Si:=g zY (a Sh jE)
abbrev Sj:=x Si Si
abbrev Sk:=D 6 (a (a Se Se) (b BV BV)) (v (x Sg Sg) (W Sj Sj))
abbrev Sl:=D 6 Sk Sk
abbrev Sm:=mz 8 18 4
abbrev Sn:=b Sm Sm
abbrev So:=d zT Sn
abbrev Sp:=b So So
abbrev Sq:=b Sp Sp
abbrev Sr:=mz 4 5 3
abbrev qS:=b cP cP
abbrev Ss:=a (c Sr (b Sr cV)) (c qS qS)
abbrev BW:=mz 5 5 3
abbrev St:=b BW (b BW BW)
abbrev Su:=a St St
abbrev qT:=c oS (c Su Su)
abbrev Sv:=i (e fT (c fT Ss)) (s qT qT)
abbrev Sw:=mz 8 10 4
abbrev BX:=b Sw Sw
abbrev qU:=f i4 BX
abbrev qV:=b qU qU
abbrev BY:=b qV qV
abbrev Sx:=s (c Sv Sv) (s BY BY)
abbrev Sy:=mz 5 38 3
abbrev BZ:=d a7 (b Sy Sy)
abbrev Sz:=d BZ OL
abbrev SA:=b Sz Sz
abbrev SB:=b SA SA
abbrev SC:=mr 3 8
abbrev B0:=c oG oH
abbrev SD:=f iD iD
abbrev qW:=a (e SC B0) SD
abbrev SE:=t b4 (c b4 i3)
abbrev SF:=f (e qW (a SE (s eY eY))) qV
abbrev SG:=f qU qU
abbrev SH:=b SG SG
abbrev SI:=h SB (a (x SF SF) (b SH SH))
abbrev SJ:=v (a (D 12 Sl Sl) (a (c Sq Sq) Sx)) (W SI SI)
abbrev SK:=c b8 b3
abbrev B1:=my 7 8 5
abbrev SM:=b (d SK bK) (b B1 B1)
abbrev gP:=f pP dN
abbrev qX:=my 6 8 4
abbrev SN:=b qX qX
abbrev qY:=a gP SN
abbrev SO:=d qY qY
abbrev SP:=f (a SM (b f4 f4)) (b SO SO)
abbrev B2:=x SP SP
abbrev qZ:=a gL a8
abbrev SQ:=c (e d0 (e d0 qZ)) (a qT qT)
abbrev SR:=h SB (a B2 (c SQ SQ))
abbrev q0:=b fB fB
abbrev SS:=f (L 2 (b dV dV) (L 2 y0 (t (F 1 iQ iQ) (s q0 q0)))) BY
abbrev SU:=v (W SS SS) (W B2 B2)
abbrev SV:=c eZ eZ
abbrev q1:=c qO (b qO qO)
abbrev SW:=e yE bJ
abbrev B3:=O 1 (Z 6 0 0 (U (V (U c1))) q1) (b (mr 5 6) SW)
abbrev B4:=a c2 fA
abbrev SX:=d B4 B4
abbrev SY:=a i0 i0
abbrev B5:=e yR eR
abbrev SZ:=z (d SV SV) (a (O 2 B3 (n B3 B3)) (c SX (c (e (my 2 10 9) SY) (b B5 B5))))
abbrev S0:=z SZ SZ
abbrev S1:=i cU (b o1 AE)
abbrev B6:=f pV dY
abbrev S2:=g S1 (b (a B6 jE) fT)
abbrev S3:=W S2 S2
abbrev S4:=mz 16 20 9
abbrev S5:=b S4 S4
abbrev B7:=b S5 S5
abbrev S6:=b (mz 3 77 3) (my 3 77 77)
abbrev S7:=mz 2 38 1
abbrev gQ:=c S7 S7
abbrev B8:=a pC pC
abbrev j7:=a B8 a4
abbrev q2:=a gQ (a j7 d0)
abbrev S8:=a (e (mr 2 77) S6) (d q2 q2)
abbrev B9:=x S8 S8
abbrev q3:=e (mz 2 38 2) a7
abbrev q4:=c q3 q3
abbrev Ca:=b dW bT
abbrev S9:=i bT cW
abbrev j8:=e (mz 2 22 2) aB
abbrev gR:=c j8 j8
abbrev Cb:=a (a S9 S9) gR
abbrev Cc:=i dW gB
abbrev Ta:=g Cc Cc
abbrev Cd:=h (a MS jN) (h cT Ta)
abbrev Ce:=l Cb Cd
abbrev Tb:=C 6 (W B9 B9) (D 4 B9 (l (g q4 (a (a (i Ca cW) Bx) o0)) Ce))
abbrev Tc:=B 10 Tb Tb
abbrev Cf:=i bF dO
abbrev Cg:=s (c Cf bJ) (s iD iD)
abbrev Td:=mz 8 22 4
abbrev q5:=b Td Td
abbrev Te:=d BV q5
abbrev j9:=a dG a3
abbrev Tf:=a eF (a a0 j9)
abbrev q6:=c Tf Tf
abbrev Tg:=d q6 q6
abbrev Th:=l (a (f (g Cg Cg) qV) (b Te Te)) (d (c Cd (c q6 q6)) (b Tg Tg))
abbrev Ti:=y Th Th
abbrev Ch:=D 10 Ti Ti
abbrev Tj:=my 2 3 1
abbrev q7:=a m3 (a (c Tj Tj) aZ)
abbrev Tk:=d q7 q7
abbrev Tl:=d Tk Tk
abbrev Tm:=f Tl Tl
abbrev Tn:=b Tm Tm
abbrev To:=i (o qW qW) (b Tn Tn)
abbrev Tp:=A 32 (A 20 Ch Ch) (A 12 Ch (v SU (a (W To To) Sx)))
abbrev Tq:=a jI jI
abbrev gS:=b (mz 3 38 3) (my 3 38 38)
abbrev d9:=b (mz 3 19 3) (my 3 19 19)
abbrev Ci:=g gS (g d9 (a (a cY eM) dL))
abbrev Cj:=h (g (a Tq Tq) Ci) (g Ci Ci)
abbrev Ck:=b (mz 3 21 3) (my 3 21 21)
abbrev Tr:=a z0 Ck
abbrev Cl:=a aS aS
abbrev gT:=a gS (a d9 (a aA Cl))
abbrev Ts:=a (a Tr Tr) gT
abbrev Tt:=a Ts (a gT S6)
abbrev Tu:=d Cj Tt
abbrev kA:=a j7 j7
abbrev gU:=c n1 n1
abbrev Cm:=a yI a1
abbrev Tv:=g gU Cm
abbrev Tw:=g kA Tv
abbrev q8:=mz 2 12 1
abbrev Cn:=c q8 q8
abbrev q9:=a iW Cn
abbrev Tx:=a q9 q9
abbrev eA:=a h4 a1
abbrev Ty:=a eA d0
abbrev bZ:=a Tx Ty
abbrev Tz:=a q2 q2
abbrev TA:=a (a Tw bZ) Tz
abbrev Cp:=o TA TA
abbrev TB:=mz 2 20 1
abbrev TC:=c TB TB
abbrev Cq:=a (r aG a1) TC
abbrev TD:=d j7 j7
abbrev gV:=b (my 4 10 10) (mz 4 10 4)
abbrev TE:=g (a TD TD) (g jD (a (a n5 jE) gV))
abbrev TF:=i a2 d1
abbrev TG:=a TF qS
abbrev TH:=k Cp (k (a (a bZ (a Tx Cq)) Tz) (g (g TE TE) (a (g (b (my 4 38 38) (mz 4 38 4)) (g jD (a TG gV))) (d bZ bZ))))
abbrev TI:=A 9 (k (k Cj Tu) (k Tt Tu)) (C 5 (m Cp Cp) TH)
abbrev TJ:=C 18 TI TI
abbrev TK:=B 36 TJ TJ
abbrev TL:=B 72 TK TK
abbrev TM:=a kA kA
abbrev Cr:=r yI a1
abbrev Cs:=g gU Cr
abbrev TN:=g gQ Cs
abbrev TO:=b (mz 5 38 5) (my 5 38 38)
abbrev TP:=b (mz 5 20 5) (my 5 20 20)
abbrev Ct:=A 5 (d (k (g (g TM Tw) (a TN bZ)) Cj) (a (d (a TM (a kA Cq)) Ts) (a (a TO (a (a nJ (a nH nH)) TP)) (b (mz 5 77 5) (my 5 77 77))))) TH
abbrev Cu:=C 10 Ct Ct
abbrev TQ:=C 40 (C 20 (E 10 (my 2 615 340) Ct) Cu) (C 20 Cu Cu)
abbrev TR:=B 70 TQ TQ
abbrev TS:=B 140 TR TR
abbrev TT:=C 560 (C 288 (A 144 (A 72 (C 28 SJ SJ) (C 40 (A 28 (W SR SR) (A 20 SU (A 8 (D 6 S0 S0) (c (b (w S3 S3) B7) (b B7 B7))))) (D 20 Tc Tc))) (C 72 Tp Tp)) (B 144 TL TL)) (B 280 TS TS)
abbrev TU:=a cQ aB
abbrev TV:=mz 4 42 2
abbrev TW:=mz 8 42 4
abbrev TX:=mz 4 82 2
abbrev TY:=mz 8 82 4
abbrev TZ:=a (a (j d3 (j bW pY)) (d (d TU (b TV TV)) (b TW TW))) (d (d (a Bo TU) (b TX TX)) (b TY TY))
abbrev kB:=f bB bB
abbrev kC:=j aQ kB
abbrev Cv:=a kC kC
abbrev T0:=a p1 Cv
abbrev T1:=b T0 T0
abbrev T2:=b e1 e1
abbrev kD:=f cE cE
abbrev gW:=a kD kD
abbrev kE:=j bX gW
abbrev T3:=o cA cA
abbrev gX:=j cB kD
abbrev T4:=A 7 kE (a (w (a n0 b7) (h T3 T3)) gX)
abbrev Cw:=f Au Au
abbrev rA:=a gX gX
abbrev rB:=g gU (r Mb a1)
abbrev T5:=n rB rB
abbrev T6:=W T5 T5
abbrev rC:=A 15 (b TZ TZ) (A 15 T1 (A 15 T2 (C 8 (b T4 (a (a j2 (j bX Cw)) rA)) (D 4 T6 T6))))
abbrev T7:=B 15 rC rC
abbrev gY:=e bM a5
abbrev kF:=e bM gY
abbrev T8:=a a7 Bo
abbrev T9:=mz 4 154 2
abbrev Ua:=mz 8 154 4
abbrev Ub:=d (d (a (a a7 a7) T8) (b T9 T9)) (b Ua Ua)
abbrev Uc:=a (a OM (a e1 (a (f gY (d aQ (e bM kF))) (f kF QT)))) Ub
abbrev Cx:=my 2 307 271
abbrev fD:=a a0 bL
abbrev Ud:=a fD fD
abbrev Ue:=a Ud (a fD eA)
abbrev fE:=a eA eA
abbrev Cy:=g Ue (g fE (g eA Cm))
abbrev rD:=r cA aI
abbrev Uf:=c eA eA
abbrev Ug:=g fE (g fD Cr)
abbrev Cz:=g fE (g eA Cr)
abbrev Uh:=a gD aA
abbrev CA:=a bN bN
abbrev Ui:=a CA CA
abbrev Uj:=a (a Bs aA) Ui
abbrev Uk:=a eN h7
abbrev rE:=a a7 (a (a gK dL) cQ)
abbrev CB:=mz 4 22 2
abbrev kG:=b CB CB
abbrev kH:=d aB kG
abbrev Ul:=a kH kH
abbrev rF:=a (a (i aJ gX) kH) Ul
abbrev Um:=mz 2 76 1
abbrev c6:=mz 2 77 1
abbrev Un:=c c6 c6
abbrev Uo:=a TN Un
abbrev Up:=g (g (c Um Um) (g gQ Tv)) Uo
abbrev Uq:=W Up Up
abbrev kI:=a oM aA
abbrev Ur:=mz 6 19 3
abbrev kJ:=a aK f7
abbrev Us:=a aF (a aA kJ)
abbrev Ut:=a (a (d kI kI) (b Ur Ur)) (d Us Us)
abbrev rG:=mz 6 7 3
abbrev kK:=b c5 c5
abbrev Uu:=i c5 (s kK kK)
abbrev gZ:=my 6 22 22
abbrev CC:=mz 6 22 6
abbrev CD:=e aB nZ
abbrev rH:=b CC CD
abbrev Uv:=b gZ rH
abbrev CE:=c gZ (b CC Uv)
abbrev Uw:=a (a (i rG Uu) CE) (a CE CE)
abbrev Ux:=a aH cO
abbrev Uy:=c Ux Ux
abbrev Uz:=a jL qZ
abbrev UA:=mz 7 10 3
abbrev UB:=j cA (X 5 0 0 jX (V jX))
abbrev UC:=h xN (h (b UA UA) (F 1 UB UB))
abbrev rI:=b rF rF
abbrev UD:=c (v (c (a (a A8 eI) Uy) (c Uz Uz)) (u UC UC)) rI
abbrev CF:=e a7 nR
abbrev rJ:=c gK gK
abbrev UE:=H 3 aK jW
abbrev CG:=j h2 (e a6 (d xH xH))
abbrev CH:=my 2 38 19
abbrev UF:=d (e CH TO) (b (mz 11 38 11) (my 11 38 38))
abbrev UG:=m a3 (E 2 bG Rx)
abbrev CI:=e dK OE
abbrev rK:=b (mz 5 10 5) (my 5 10 10)
abbrev UH:=e dK rK
abbrev UI:=j UH (b (my 10 11 11) (mz 10 11 10))
abbrev UJ:=f UI UI
abbrev UK:=h UF (a (d (a (E 2 (my 2 9 5) (F 2 z8 UG)) CI) (j CI (b (my 10 12 12) (mz 10 12 10)))) UJ)
abbrev CJ:=B 4 (l (d nR (e (my 3 38 19) (d CF CF))) (a (f (G 3 (d rJ rJ) (k rJ (q RR (H 3 aK UE)))) CG) (f CG CG))) (u UK UK)
abbrev UM:=c Ab Ab
abbrev UN:=d UM UM
abbrev UO:=mz 4 19 2
abbrev UP:=b UO UO
abbrev UQ:=c UP UP
abbrev UR:=d UQ UQ
abbrev g0:=mz 4 10 2
abbrev US:=b g0 g0
abbrev CK:=c US US
abbrev CL:=d zZ zZ
abbrev UT:=d rD (j b4 CL)
abbrev UU:=h UN (h UR (h (d CK CK) (x UT UT)))
abbrev UV:=u UU UU
abbrev CM:=b (mz 5 8 5) (my 5 8 8)
abbrev rL:=j aU CM
abbrev UW:=h UF (a (d (a (E 2 d4 (F 2 fC UG)) CI) (j OF (d rL rL))) UJ)
abbrev UX:=u UW UW
abbrev UY:=C 8 (w UV UV) (B 4 UX UX)
abbrev UZ:=B 32 (C 14 (C 14 (c (e (my 2 154 142) (a Ut Ut)) (a Uw Uw)) (A 7 UD UD)) (A 7 CJ CJ)) (A 16 UY UY)
abbrev pR8:=A 120 (C 60 (D 27 T7 (B 12 rC (B 12 Uc (C 10 (E 2 Cx (E 2 Cx (W Cx (g Cy (a (g Ud (g fD (r rD a1))) (a fE Cq)))))) (A 5 (k (n Cy Cy) (q (a Ue (a fE Ty)) (h (a (a (g cS TG) (c fD fD)) (a Uf Uf)) (n Ug Ug)))) (d (q (g Cz Cz) (g (g (a Uh j6) Uj) (g (a yD Uk) (a Uh Ui)))) (a (e bZ rE) (a (a (a gI gI) (a gI QP)) (e (a eZ (a bL bL)) (a (a dS dL) cQ)))))))))) (D 30 T7 (B 15 rC (B 15 Uc (C 8 (B 7 (my 7 307 158) (a (A 7 (a e0 e0) (A 7 e0 T4)) (a rF rF))) (B 8 (my 8 307 158) (w Uq Uq))))))) (A 60 UZ UZ)
abbrev kL:=i bS aN
abbrev U0:=a kL b7
abbrev U1:=a U0 aA
abbrev U2:=a (g a7 (g (a qC aA) U1)) rE
abbrev CN:=h (g (a (a a7 (a j6 j6)) rE) (a (g (a kI kI) Uj) rE)) (g U2 U2)
abbrev U3:=z CN CN
abbrev U4:=C 6 U3 U3
abbrev CO:=C 15 U4 (E 12 CN U4)
abbrev rM:=g (a (a fE fE) bZ) (a (g kA rB) bZ)
abbrev rN:=o rM rM
abbrev rO:=g gS (g d9 U1)
abbrev U5:=g (g rO rO) (a rO gT)
abbrev U6:=a n3 aV
abbrev U7:=a (a gT gT) (a gT (a (a U6 U6) (b (mz 3 39 3) (my 3 39 39))))
abbrev U8:=d U5 U7
abbrev U9:=A 9 (C 5 (m rN rN) (k rN (m rM rN))) (k (k U5 U8) (k U7 U8))
abbrev Va:=my 18 76 69
abbrev Vb:=my 2 38 1
abbrev Vc:=my 2 19 2
abbrev Vd:=my 2 5 0
abbrev Ve:=c Vd Vd
abbrev Vf:=a aZ Ve
abbrev Vg:=my 2 10 0
abbrev CP:=a (c Vb Vb) (a (c Vc Vc) (a Vf (c Vg Vg)))
abbrev Vh:=d CP CP
abbrev Vi:=d Vh Vh
abbrev Vj:=my 18 154 141
abbrev Vk:=my 18 308 283
abbrev Vl:=B 63 (B 27 CO CO) (B 45 U9 (B 27 U9 (B 27 (a (a (a (b Va Va) (d CP (d Vi Vi))) (b Vj Vj)) (b Vk Vk)) CO)))
abbrev Vm:=d aQ p7
abbrev kM:=f bW Vm
abbrev Vn:=d gY gY
abbrev Vo:=mz 4 78 2
abbrev CQ:=d T8 (b Vo Vo)
abbrev Vp:=mz 8 78 4
abbrev rP:=a (a (a kM (f gY Vn)) e1) (d CQ (b Vp Vp))
abbrev CR:=my 6 38 38
abbrev CS:=mz 6 38 6
abbrev Vq:=c gS gS
abbrev Vr:=c Vq Vq
abbrev CT:=d (c CR (b CS (b CR (b CS CF)))) (c Vr Vr)
abbrev Vs:=m (a gU d0) (o Cs Cs)
abbrev CU:=u Vs Vs
abbrev Vt:=C 8 (D 4 (q (a kI cQ) (l Uy (a (a jW oF) eI))) CU) (D 4 CU CU)
abbrev Vu:=a (a (a RD rA) e0) CQ
abbrev CV:=c cE cE
abbrev Vv:=n cA cA
abbrev Vw:=O 4 A7 (W Vv Vv)
abbrev Vx:=O 7 cE Vw
abbrev Vy:=A 7 (f CV CV) (G 7 CV Vx)
abbrev Vz:=b e0 e0
abbrev VA:=mz 2 39 1
abbrev VB:=d (E 2 (my 2 153 79) (h (a (a m5 TC) (c VA VA)) (h gQ (h gU (h (a eT eT) (a Ae aI)))))) (a (a (a (a w2 (f fB qA)) (b (my 6 19 19) (mz 6 19 6))) (b CR CS)) (b (my 6 77 77) (mz 6 77 6)))
abbrev VC:=u VB VB
abbrev CW:=a eK aP
abbrev CX:=g (a (a (a gD CW) d9) gS) rO
abbrev rQ:=a (d bF n6) bJ
abbrev CY:=E 1 (my 2 38 34) (g jL (a rQ gL))
abbrev rR:=i aU RJ
abbrev rS:=b c4 c4
abbrev VD:=c e4 rS
abbrev VE:=L 1 aU VD
abbrev rT:=a bY bY
abbrev VF:=W CX CX
abbrev VG:=B 15 (b rP rP) (B 15 rP (C 8 (E 5 CX (l (u (mz 5 76 2) (g CY CY)) (h (x (mz 5 38 2) CY) (a (h rR (g VE VE)) (a rT rT))))) (w VF VF)))
abbrev VH:=a (t (x dM (e eW cE)) (e dM LM)) LO
abbrev rU:=f bR bR
abbrev CZ:=i aR rU
abbrev VI:=a (a CZ rK) TP
abbrev rV:=g a0 rD
abbrev C0:=g (g kL kL) U0
abbrev C1:=f c5 c5
abbrev VJ:=a (i aJ C1) (a C1 C1)
abbrev VK:=b VJ VJ
abbrev VL:=b gX gX
abbrev VM:=e (my 7 10 5) (c VL VL)
abbrev VN:=a VM VM
abbrev VO:=c q9 q9
abbrev VP:=c VO VO
abbrev kN:=c cS cS
abbrev C2:=a i3 (c gC gC)
abbrev kO:=a (a VP VP) (a (c iM iM) (a kN C2))
abbrev C3:=b (my 6 7 7) (mz 6 7 6)
abbrev C4:=j jY C3
abbrev VQ:=my 2 20 10
abbrev VR:=f iI iI
abbrev VS:=G 3 aD dX
abbrev VT:=my 9 19 19
abbrev kP:=b (mz 9 19 9) VT
abbrev VU:=b kP kP
abbrev VV:=mr 2 18
abbrev VW:=m (b (my 4 18 18) (mz 4 18 4)) (d (n VV VV) NJ)
abbrev VX:=b AP AP
abbrev VY:=b (mz 9 20 9) (my 9 20 20)
abbrev C5:=b VY VY
abbrev VZ:=b (mz 19 35 19) (my 19 35 35)
abbrev V0:=a Li (c i1 i1)
abbrev V1:=e (mr 2 35) V0
abbrev C6:=b pL pL
abbrev V2:=b (mz 11 35 11) (my 11 35 35)
abbrev V3:=e c0 (e c0 (e c0 (e c0 (e c0 V0))))
abbrev V4:=d V3 (d pB (e c0 (e c0 V3)))
abbrev pS1:=B 7 (C 7 (C 7 (d kO kO) (b (E 7 (my 2 77 42) (C 6 (g gQ rB) (l (m (a rV gU) (h jD (o rV rV))) (l (d jI jI) (a (f Ry fB) C4))))) (e c6 (e c6 (e c6 (e c6 (e c6 (e c6 (e c6 (a (c CH CH) (a Ms (c VQ VQ)))))))))))) (v (a (F 3 (b VR VR) (e (p iL (q nS (a (l aH VS) gK))) (b zH zH))) (d VU VU)) (a (f (u VW VW) (d VX VX)) (d C5 C5)))) (A 5 (F 2 (b VZ VZ) (d (e (n V1 V1) C6) (b V2 V2))) (F 5 (b V4 V4) (d (d (y (my 4 35 30) (l (n AB AB) (a A8 rJ))) (c Ar Ar)) (d C6 C6))))
abbrev kQ:=b (mz 5 11 5) (my 5 11 11)
abbrev C7:=b (mz 5 19 5) (my 5 19 19)
abbrev V5:=my 5 39 39
abbrev V6:=a (a pF kQ) (b (mz 5 21 5) (my 5 21 21))
abbrev C8:=b V6 V6
abbrev C9:=b C7 C7
abbrev Da:=b rK rK
abbrev Db:=b xD xD
abbrev Dc:=s Db Db
abbrev Dd:=f p3 p3
abbrev De:=i a5 Dd
abbrev V7:=a (j (e j5 jV) De) (a De De)
abbrev V8:=my 9 39 39
abbrev V9:=b (mz 9 39 9) V8
abbrev Wa:=my 3 12 4
abbrev Df:=mz 3 12 1
abbrev Wb:=c Wa (b Df Df)
abbrev rW:=my 3 7 3
abbrev Wc:=mz 3 5 1
abbrev Wd:=j nA (b Wc Wc)
abbrev Dg:=mz 3 19 1
abbrev We:=c Dg (b Dg Dg)
abbrev Wf:=a e2 h2
abbrev Wg:=my 7 39 39
abbrev Wh:=a CW dL
abbrev Wi:=d (l (b (mz 9 38 9) (my 9 38 38)) (l kP (k Wh (d C0 Wh)))) (a (a (j P6 iU) kP) V9)
abbrev Dh:=p Wi Wi
abbrev Wj:=A 65 (C 30 (D 15 (B 15 rP (A 15 (a CT CT) (A 15 CT Vt))) (D 8 (D 7 (b Vu Vu) (B 7 (my 7 153 79) (a (a (A 7 (b kE kE) Vy) Vz) rI))) (B 4 VC VC))) (D 15 VG VG)) (A 30 (B 21 (C 7 CJ (d (D 7 rI (A 5 (g VH VH) (D 5 (b (my 5 39 35) VI) (b (k (g rV (a rD a1)) (l d9 C0)) VI)))) (a (e (my 7 37 19) (c VK VK)) (a VN VN)))) pS1) (C 20 (c (C 5 (D 5 (a (b (my 5 38 35) (a (a pK kQ) C7)) (b V5 (b (mz 5 39 5) V5))) (A 5 C8 (A 5 C9 (a (a L4 (b jG jG)) Da)))) (A 5 (c C8 C8) (A 5 (c C9 C9) (a (f (D 5 rU (j RL bY)) Dc) (c Da Da))))) (b V7 V7)) (B 12 (B 6 (m (a (a (j Aj (e m2 (e m2 (e m2 oS)))) (b VT kP)) (b V8 V9)) (a (d (g (a (x nF Ly) Wb) (a (n rW Wd) Wb)) (a (d We We) (d Wf Wf))) (e (b (mz 3 39 1) (my 3 39 13)) (b Wg (b (mz 7 39 7) Wg))))) Dh) (B 6 Dh Dh))))
abbrev Wk:=n eW eW
abbrev Wl:=a (E 4 eW (m Wk Wk)) CM
abbrev Wm:=a kB kB
abbrev Wn:=a (a (f (C 5 aQ Wl) bB) kB) Wm
abbrev Di:=A 10 Ub (A 5 Wn Wn)
abbrev Wo:=i j5 (f jV jV)
abbrev Dj:=j d5 OI
abbrev Dk:=a (b Dj (b Dj Dj)) (a Dd Dd)
abbrev Dl:=e bM bB
abbrev Wp:=f (G 1 (b (mz 7 7 3) (d eM (i bI iR))) (e i6 (f yU yU))) BL
abbrev rX:=a Cl Cl
abbrev Wq:=c d9 d9
abbrev Dm:=y (a (a e6 (f Dl Dl)) Wm) (l (g Wp Wp) (k (e (a d9 rX) (a (a rR rR) (a rR (i aU rT)))) (l (d Wq Wq) (d (c C0 rX) (c rX rX)))))
abbrev Wr:=c i7 aH
abbrev Dn:=a (Z 1 0 0 (V (U Wr)) (U (V (U Wr)))) RS
abbrev Do:=f (b gF (d Dn (d Dn Dn))) qQ
abbrev Ws:=B 15 (B 10 Di Di) (A 5 (A 5 Dm Dm) (a Dm (a (a Do Do) (a Do RV))))
abbrev Wt:=L 1 cU cU
abbrev g1:=b e8 e8
abbrev rY:=my 2 77 63
abbrev Wu:=a aG bL
abbrev Dp:=a (a Wu Wu) (a (a qD bL) d0)
abbrev Wv:=e rY (c Dp Dp)
abbrev Dq:=t j3 bY
abbrev Ww:=f (j (t Wd (b dM (b dM dM))) (e bC Dq)) BL
abbrev Wx:=c iH O8
abbrev g2:=mz 4 9 3
abbrev Wy:=b g2 m1
abbrev Wz:=b nK xL
abbrev Dr:=f Wz Wz
abbrev Ds:=c cN cN
abbrev WA:=t (Z 6 0 0 (U (V (U c1))) jZ) bY
abbrev Dt:=f WA WA
abbrev WB:=y (d (e rY (e rY (c rY Dp))) (d Wv Wv)) (l (g Ww Ww) (k (a (a (d Wx Wy) Dr) (a Dr Dr)) (a (a (d (j xV Ds) yC) Dt) (a Dt Dt))))
abbrev WC:=a kE kE
abbrev WD:=a (a WC WC) CQ
abbrev WE:=a (a (d m5 m5) (b (my 4 20 20) (mz 4 20 4))) (b (my 4 40 40) (mz 4 40 4))
abbrev WF:=a (a (a Aa gV) jD) (b (my 4 39 39) (mz 4 39 4))
abbrev WG:=m (a WE WE) (E 2 (my 2 154 79) (g WF WF))
abbrev WH:=u WG WG
abbrev WI:=C 65 (D 35 (B 15 Di (a (a (A 15 (a Wo Wo) Vt) Dk) (a Dk Dk))) Ws) (D 30 Ws (A 15 (B 10 (a (A 5 T2 (a (f (d (v M7 (F 2 Wt Wt)) g1) e9) (f e9 e9))) T1) (A 5 WB WB)) (D 8 (D 7 (b WD WD) (B 7 (my 7 154 79) (A 7 rI (A 7 Vz (a Vy (b rA rA)))))) (B 4 WH WH))))
abbrev WJ:=C 500 (C 234 pR8 (C 117 Vl Vl)) (A 250 (C 125 Wj Wj) (C 125 WI WI))
abbrev WK:=my 8 615 357
abbrev WL:=a q3 q3
abbrev Du:=b dW f1
abbrev WM:=mz 4 20 2
abbrev rZ:=b WM WM
abbrev WN:=a yX rZ
abbrev WO:=mz 4 39 2
abbrev WP:=b WO WO
abbrev WQ:=i dW dU
abbrev WR:=v (c (l (c WL WL) (l q4 (h (a (i Du eY) cT) (h (i bT dU) Ta)))) (a (a (c WN WN) (c WP WP)) kO)) (D 4 (a kO kO) (l (g q4 (a (a WQ Bx) o0)) Ce))
abbrev WS:=g (a (a gQ (a eZ eZ)) Un) Uo
abbrev WT:=n WS WS
abbrev Dv:=a (a (c y5 (b g2 g2)) cT) o0
abbrev WU:=a jM jM
abbrev WV:=D 7 (W WT WT) (v (l (a Cb Cb) Ce) (l (g q4 Dv) (l (a (i bT jN) (c WU WU)) Cd)))
abbrev WW:=b BZ BZ
abbrev Dw:=c bN bN
abbrev WX:=i nY Dw
abbrev WY:=Z 12 0 0 (U (V (U nL))) oC
abbrev WZ:=Z 12 0 0 (U (V (U dO))) WY
abbrev W0:=mz 5 12 3
abbrev W1:=b W0 W0
abbrev W2:=e (a WX Mf) (a (e (my 4 7 6) WZ) (b W1 W1))
abbrev W3:=f z9 z9
abbrev W4:=d Cm (a W3 W3)
abbrev W5:=i dW cT
abbrev W6:=A 6 (h (c WW WW) (a (n W2 W2) (c zB zB))) (B 4 (h UN (h UR (x W4 W4))) (h (h (d AL AL) (h dV (o W5 W5))) (o Dv Dv)))
abbrev W7:=b o8 o8
abbrev g3:=c dT cD
abbrev W8:=b gP gP
abbrev W9:=s W8 W8
abbrev Xa:=a W9 W9
abbrev Xb:=f gP gP
abbrev Dx:=b Xb Xb
abbrev kR:=i (b (t (g iP iP) Dq) zM) (c Dx Dx)
abbrev Xc:=j SM Dx
abbrev Xd:=e eR (e eR Ss)
abbrev Xe:=a (n Xc Xc) (a (b Xd Xd) (c zG zG))
abbrev Xf:=h (h kR kR) (a kR Ob)
abbrev pTR:=A 20 (C 8 W6 W6) (A 12 (v (v (f (c W7 W7) (c (b o8 (j Dq (i bC (i w5 (b (mz 8 8 3) (e (a aT aI) (i cD (t cD g3)))))))) Xa)) (m kR kR)) (m Xe Xe)) (C 6 Xf Xf))
abbrev Dy:=A 36 (C 22 (D 7 WR WR) (D 11 WV WV)) pTR
abbrev Xg:=E 72 WK Dy
abbrev Dz:=C 72 Xg Xg
abbrev Xh:=g rM (a (a Cz bZ) (a bZ bZ))
abbrev Xi:=W Xh Xh
abbrev Xj:=w Xi Xi
abbrev Xk:=C 304 (C 144 Dz Dz) (C 160 Dz (C 88 Dy (E 72 (B 8 Xj (B 8 WK Xj)) Dy)))
abbrev Xl:=B 592 Xk Xk
abbrev Xm:=C 4310 (B 2240 (A 1032 (F 516 (C 258 pPF pQX) BU) (F 516 BU BU)) (C 1120 TT TT)) (B 2368 (C 971 WJ WJ) (C 1184 Xl Xl))
lemma p2K:Aug 62 556 615 17222 0 0 0:=B 8611 Xm Xm
abbrev c7:=my 17 62 31
abbrev Xn:=mr 2 62
abbrev DA:=E 2 (my 2 62 31) (n Xn Xn)
abbrev DB:=W DA DA
abbrev Xo:=w DB DB
abbrev g4:=a bH cR
abbrev DC:=e a2 aO
abbrev Xp:=h g4 (h eN (g DC DC))
abbrev fF:=b (mz 3 15 3) (my 3 15 15)
abbrev Xq:=a h9 aC
abbrev Xr:=g Xp (g fF Xq)
abbrev DD:=z DA (p (my 3 62 51) Xr)
abbrev DE:=C 5 DB DD
abbrev DF:=B 17 c7 (C 9 Xo DE)
abbrev DG:=B 17 c7 DF
abbrev DH:=b c7 c7
abbrev DI:=b DH DH
abbrev r0:=b c7 DI
abbrev Xs:=b DG (b r0 r0)
abbrev DJ:=C 17 Xs Xs
abbrev kS:=my 34 62 31
abbrev r1:=mz 3 15 1
abbrev g5:=mr 2 16
abbrev DK:=mz 2 16 1
abbrev fG:=my 2 16 8
abbrev fH:=c DK fG
abbrev r2:=g (b r1 r1) (e g5 fH)
abbrev aW:=r m4 aE
abbrev DL:=r h6 aE
abbrev DM:=T 1 aW DL
abbrev DN:=o DM DM
abbrev Xt:=m r2 (E 2 (my 2 31 23) DN)
abbrev Xu:=my 3 62 16
abbrev Xv:=b Xu Xu
abbrev kT:=c aJ aJ
abbrev DO:=a (e eW kT) aC
abbrev kU:=j d7 aP
abbrev fI:=a kU bO
abbrev Xw:=g DO fI
abbrev cF:=a eX aC
abbrev Xx:=d (g Xw (g cF fI)) Xv
abbrev Xy:=k Xv Xx
abbrev Xz:=my 2 6 1
abbrev XA:=c Xz Xz
abbrev g6:=a XA d8
abbrev b0:=f aM aM
abbrev DP:=a (j cU dO) b0
abbrev XB:=g (c g6 aW) DP
abbrev XC:=my 5 31 8
abbrev XD:=m (o XB XB) (d DN (b XC XC))
abbrev XE:=C 8 (k (l Xt Xt) Xy) (v XD XD)
abbrev XF:=d r0 r0
abbrev DQ:=c fG fG
abbrev cG:=a aQ DQ
abbrev g7:=d cG cG
abbrev b1:=d cG g7
abbrev cH:=b b1 b1
abbrev fJ:=c cH cH
abbrev XG:=g f7 kU
abbrev DR:=g jJ jJ
abbrev XH:=a cF (a eN bO)
abbrev XI:=my 3 31 23
abbrev XJ:=b XI XI
abbrev g8:=my 15 31 17
abbrev r3:=b g8 g8
abbrev r4:=b r3 r3
abbrev DS:=b g8 (b r4 r4)
abbrev r5:=my 9 31 16
abbrev XK:=b r5 (b r5 r5)
abbrev DT:=b XK XK
abbrev XL:=b r5 DT
abbrev XM:=b (my 6 9 6) (mz 6 9 4)
abbrev XN:=mz 9 9 3
abbrev DU:=o bF bF
abbrev XO:=l aM (H 2 a2 DU)
abbrev g9:=e d4 x3
abbrev DV:=d XO g9
abbrev XP:=l (j XM (b XN XN)) (f DV (d aG (b AS AS)))
abbrev XQ:=b (my 9 15 10) (mz 9 15 6)
abbrev DW:=my 9 31 11
abbrev DX:=b DW DW
abbrev DY:=d (l XQ (f (k aG Rz) (d g9 g9))) DX
abbrev XR:=my 18 31 16
abbrev DZ:=b XR XR
abbrev XS:=B 9 (d XL XL) (b (p (k XP XP) DY) (b DZ DZ))
abbrev XT:=F 9 (c (q fJ (c (d (c (h XG DR) XH) (c XJ XJ)) fJ)) DS) XS
abbrev XU:=B 12 XT XT
abbrev hA:=my 2 15 10
abbrev XV:=e hA (d aW (d aW aW))
abbrev XW:=my 8 15 5
abbrev XX:=b XW XW
abbrev XY:=f XV XX
abbrev hB:=r iW aE
abbrev r6:=b rG rG
abbrev XZ:=q hB (l r6 (f gN fC))
abbrev fK:=my 2 15 12
abbrev r7:=c fK hB
abbrev D0:=e fK r7
abbrev X0:=f XZ (d D0 D0)
abbrev D1:=G 3 XY X0
abbrev X1:=b D1 r3
abbrev X2:=c (p X1 X1) DS
abbrev X3:=D 6 X2 X2
abbrev r8:=my 9 62 31
abbrev D2:=b r8 r8
abbrev D3:=b D2 D2
abbrev r9:=b D3 D3
abbrev D4:=c (b DE D3) r9
abbrev X4:=D 9 D4 D4
abbrev D5:=my 18 62 31
abbrev sA:=m r2 (o r2 r2)
abbrev X5:=b D5 D5
abbrev D6:=b X5 X5
abbrev X6:=D 27 (A 12 X3 X3) (D 9 X4 (b (b (B 9 D5 (k (l sA sA) Xy)) D6) (b D6 D6)))
abbrev sB:=r (c b8 m6) aE
abbrev cI:=T 1 aW sB
abbrev X7:=my 5 31 7
abbrev X8:=n cI cI
abbrev sC:=y g8 (y g8 (w (e cI (b X7 X7)) (m X8 X8)))
abbrev X9:=c (b sC r4) DS
abbrev kV:=my 17 31 14
abbrev D7:=b kV kV
abbrev Ya:=b kV D7
abbrev sD:=my 7 31 17
abbrev Yb:=b sD sD
abbrev Yc:=b Yb Yb
abbrev sE:=my 9 31 14
abbrev sF:=b sE sE
abbrev Yd:=b sE sF
abbrev D8:=b sE (b Yd Yd)
abbrev fL:=e bM cX
abbrev Ye:=j cU (X 8 0 0 iK (V iK))
abbrev Yf:=a Ye b0
abbrev Yg:=g fL Yf
abbrev Yh:=my 18 31 14
abbrev Yi:=b Yh Yh
abbrev Yj:=f (d (o Yg Yg) sF) Yi
abbrev Yk:=u Yj Yj
abbrev Yl:=A 15 (F 5 X9 X9) (B 8 (F 7 (b kV (b Ya Ya)) (d (D 7 Yc (B 7 sD (a (G 7 kK (H 7 cE Vx)) (b gW gW)))) D8)) (B 4 Yk Yk))
abbrev Ym:=B 25 Yl Yl
abbrev hC:=my 35 62 31
abbrev D9:=b hC hC
abbrev Yn:=b hC D9
abbrev Ea:=b hC (b Yn Yn)
abbrev kW:=my 9 31 13
abbrev Eb:=mz 9 15 3
abbrev Yo:=my 8 9 3
abbrev Yp:=k (p sA sA) (p kW (p kW (l (b Eb Eb) (f DV (b Yo Yo)))))
abbrev sG:=b D9 D9
abbrev Ec:=b (C 18 DF (A 9 Yp Yp)) sG
abbrev kX:=B 35 Ea Ec
abbrev Ed:=my 35 62 33
abbrev Yq:=my 2 17 6
abbrev cJ:=a (c Yq Yq) (a dE RZ)
abbrev sH:=a f8 f8
abbrev Ee:=b (mz 3 18 1) (my 3 18 6)
abbrev Ef:=a (a PT sH) Ee
abbrev Eg:=e cJ Ef
abbrev Yr:=e cJ Eg
abbrev Ys:=h (g bO (a cY bH)) (g gD gD)
abbrev kY:=C 6 (g Bz AD) (k Ys Ys)
abbrev Yt:=C 7 Yr kY
abbrev Eh:=c cJ cJ
abbrev Yu:=d Yt (d Eh (e cJ (d Eg Eg)))
abbrev sI:=my 35 62 29
abbrev sJ:=my 2 15 9
abbrev kZ:=a a3 aG
abbrev sK:=e sJ kZ
abbrev Yv:=my 10 15 6
abbrev Yw:=b Yv Yv
abbrev Ei:=my 5 7 2
abbrev Yx:=b Ei Ei
abbrev Yy:=d oM oM
abbrev Yz:=d zI Yy
abbrev Ej:=l (f (e sJ (d sK sK)) Yw) (m (a (f Ql Yx) (e d4 XM)) (g Yz Yz))
abbrev YA:=g (T 1 aE y6) oN
abbrev YB:=my 6 35 7
abbrev YC:=e YA (b YB YB)
abbrev YD:=my 10 15 3
abbrev YE:=my 7 18 5
abbrev YF:=l (f (e fK (d r7 r7)) (b YD YD)) (k (b YE YE) (g (m g9 (o i9 i9)) (F 1 (b yM yM) (e i5 oA))))
abbrev sL:=g oX AD
abbrev YG:=m QO (n sL sL)
abbrev YH:=m YG YG
abbrev sM:=w YF YH
abbrev YI:=mz 62 70 31
abbrev YJ:=b YI YI
abbrev Ek:=b YJ YJ
abbrev El:=my 6 62 29
abbrev YK:=b El El
abbrev YL:=my 3 62 29
abbrev YM:=b YL YL
abbrev YN:=l fF (a pU bO)
abbrev k0:=my 15 62 35
abbrev Em:=b k0 k0
abbrev En:=b Em Em
abbrev YO:=D 9 (b (b (k YK (k YM (d (a YN (a zF n4)) YM))) Em) En) D4
abbrev cK:=my 7 62 35
abbrev YP:=mz 4 14 2
abbrev YQ:=i aJ kD
abbrev YR:=a YQ kH
abbrev YS:=B 7 cK (B 7 cK (B 7 cK (a (A 7 (i aJ (d a6 (b YP YP))) (a (E 6 b8 (F 3 gN gN)) kD)) YR)))
abbrev YT:=B 7 cK YS
abbrev sN:=my 11 62 27
abbrev YU:=b sN (b sN sN)
abbrev YV:=b sN (b YU YU)
abbrev k1:=c bM bM
abbrev Eo:=r c3 aE
abbrev YW:=g k1 Eo
abbrev Ep:=g YW YW
abbrev Er:=my 5 62 27
abbrev YX:=b Er Er
abbrev Es:=my 10 62 27
abbrev YY:=b Es Es
abbrev YZ:=d (d Ep YX) YY
abbrev Y0:=u YZ YZ
abbrev Y1:=D 7 cK YT
abbrev Y2:=b SC oG
abbrev Y3:=a Y2 bC
abbrev Y4:=j n6 f1
abbrev Y5:=f Y4 Y4
abbrev Y6:=my 9 16 6
abbrev Y7:=F 1 (f gF gF) (f (d Y3 (a Y5 Y5)) (b Y6 Y6))
abbrev Y8:=x Y7 Y7
abbrev Y9:=u Y8 Y8
abbrev Za:=B 8 (d Y1 YV) (v Y9 Y9)
abbrev k2:=d b1 b1
abbrev sO:=d cG k2
abbrev Zb:=d cG (d sO sO)
abbrev Zc:=f g7 Zb
abbrev Zd:=mz 31 34 13
abbrev Et:=f Zc (b Zd Zd)
abbrev Ze:=b Et Et
abbrev Eu:=i aL a6
abbrev Zf:=a (G 3 (s nC nC) jW) (c aC aC)
abbrev Zg:=my 3 31 18
abbrev Zh:=b Zg Zg
abbrev Zi:=b kW kW
abbrev Ev:=my 3 15 10
abbrev sP:=mz 3 15 2
abbrev Zj:=b Ev sP
abbrev c8:=e hA Zj
abbrev Zk:=g c8 DP
abbrev Ew:=o Zk Zk
abbrev Ex:=my 10 31 13
abbrev Zl:=b Ex Ex
abbrev Zm:=F 2 (d (d (l (c Eu Eu) Zf) (c Zh Zh)) (b kW Zi)) (d (u (my 8 31 18) Ew) (b Ex Zl))
abbrev sQ:=mz 2 31 1
abbrev k3:=a bF aO
abbrev Zn:=a (a iF bN) aC
abbrev Zo:=z (my 3 62 32) (l yY (a Zn cO))
abbrev Zp:=z (E 2 (my 2 62 32) (h (c sQ sQ) (h k1 (g k3 k3)))) Zo
abbrev hD:=my 5 31 16
abbrev Zq:=b hD hD
abbrev sR:=b Zq Zq
abbrev Ey:=my 9 31 15
abbrev Ez:=b Ey Ey
abbrev k4:=b Ey (b Ez Ez)
abbrev Zr:=d k4 k4
abbrev Zs:=y (F 5 Zm Zm) (d (d (c (y (my 5 62 32) Zp) (a sR sR)) (a k4 k4)) (a Zr Zr))
abbrev Zt:=F 15 (b Ze Ze) Zs
abbrev Zu:=my 17 62 28
abbrev Zv:=my 2 31 12
abbrev sS:=r (r bI eP) fH
abbrev sT:=c g5 fG
abbrev Zw:=r sT fH
abbrev k5:=T 1 sS Zw
abbrev Zx:=my 10 16 5
abbrev Zy:=my 10 31 12
abbrev EA:=a (a bB (b Zx Zx)) (b Zy Zy)
abbrev Zz:=b D7 D7
abbrev ZA:=b Zz Zz
abbrev sU:=b kV ZA
abbrev ZB:=c sU sU
abbrev sV:=a aS aA
abbrev ZC:=g (h sV DR) (g cF Xq)
abbrev ZD:=my 3 62 11
abbrev ZE:=d (c (B 9 (k ZC (d ZC (b ZD ZD))) (B 9 r8 (B 9 r8 DE))) r9) (c r9 r9)
abbrev ZF:=E 7 cK Y1
abbrev ZG:=mz 4 7 1
abbrev ZH:=b ZG ZG
abbrev EB:=g ZH (e b8 bC)
abbrev sW:=a bC bC
abbrev k6:=e fG sW
abbrev hE:=b k6 k6
abbrev ZI:=r (c EB bW) hE
abbrev ZJ:=n ZI ZI
abbrev ZK:=W ZJ ZJ
abbrev EC:=my 6 62 27
abbrev ZL:=b EC EC
abbrev ZM:=d (E 2 (my 2 62 35) Ep) ZL
abbrev ZN:=u ZM ZM
abbrev ED:=D 8 (E 7 cK ZF) (B 4 ZN ZN)
abbrev k7:=my 17 62 36
abbrev sX:=g k1 DL
abbrev ZO:=n sX sX
abbrev ZP:=m ZO ZO
abbrev ZQ:=mz 6 14 3
abbrev hF:=g (g bU bU) h9
abbrev ZR:=mz 6 22 3
abbrev ZS:=my 4 7 4
abbrev ZT:=b (G 1 aN oV) (b ZS ZS)
abbrev sY:=b gO gO
abbrev ZU:=r ZT sY
abbrev k8:=r ZU hE
abbrev ZV:=o k8 k8
abbrev sZ:=d g7 g7
abbrev s0:=d cG sZ
abbrev ZW:=a s0 Zl
abbrev ZX:=d (h ZV ZV) (b ZW ZW)
abbrev ZY:=C 8 (B 17 k7 (B 17 k7 (B 17 k7 (B 17 k7 (B 17 k7 (C 9 (B 8 (my 8 62 36) (v ZP ZP)) (B 9 (my 9 62 36) (a (A 9 (i aY (d a6 (b ZQ ZQ))) (C 5 (h A1 A1) (k (g c3 c3) hF))) (a (t aY Ns) (d aB (b ZR ZR))))))))))) (B 4 ZX ZX)
abbrev ZZ:=A 142 (B 30 (F 30 (C 12 YO YO) (C 15 (B 8 (e YT YV) (B 4 Y0 Y0)) Za)) (B 15 Zt Zt)) (F 110 (D 30 (e (b (u (b Zu Zu) (d (E 2 (ml 2 62 0 49 38 0) (E 2 (a (a e5 DQ) (c Zv Zv)) (o k5 k5))) EA)) (a sU sU)) (a ZB ZB)) (B 15 ZE ZE)) (B 50 (C 30 (D 15 (E 8 ZF (v ZK ZK)) ED) (D 15 ED ED)) (B 25 ZY ZY)))
abbrev s1:=my 2 7 5
abbrev EE:=e bG f8
abbrev s2:=r bE aO
abbrev EF:=d s2 s2
abbrev k9:=f EF EF
abbrev Z0:=my 8 31 15
abbrev EG:=d (a (j (E 2 s1 (f (g xK xK) EE)) k9) (a k9 k9)) (b Z0 Z0)
abbrev Z1:=my 16 31 15
abbrev Z2:=f EG (b Z1 Z1)
abbrev EH:=u Z2 Z2
abbrev s3:=my 15 31 15
abbrev EI:=b s3 s3
abbrev s4:=b EI EI
abbrev Z3:=b s3 s4
abbrev hG:=c DK DK
abbrev Z4:=a (a (r xU aO) aE) hG
abbrev Z5:=my 2 22 22
abbrev s5:=e Z5 j8
abbrev Z6:=a CZ s5
abbrev s6:=F 5 Z3 (d (c (y hD (z (E 2 (my 2 31 16) Z4) (z (my 3 31 16) OO))) (b hD (b hD Z6))) (c sR sR))
abbrev EJ:=y EH s6
abbrev EK:=B 9 (B 4 EH EH) EJ
abbrev Z7:=A 35 (L 17 EK EK) (L 18 EK (B 9 EJ EJ))
abbrev EL:=D 69 Z7 Z7
abbrev Z8:=a nA bE
abbrev Z9:=mz 6 6 1
abbrev paA:=b Z9 Z9
abbrev s7:=d bC bC
abbrev paB:=g (d cX cX) (a (i Z8 paA) s7)
abbrev paC:=my 3 62 25
abbrev paD:=b paC paC
abbrev lA:=g h9 h9
abbrev paE:=h Bb lA
abbrev EM:=k paD (d (g paE (g fF fI)) paD)
abbrev EN:=y k0 (y k0 (k (g paB paB) EM))
abbrev EO:=C 15 (D 5 (b EN En) (b EN (b k0 En))) Za
abbrev s8:=my 3 15 5
abbrev s9:=b r1 s8
abbrev paF:=e (a (g s9 (a i6 bC)) (e sQ cG)) (b EC ZL)
abbrev paG:=my 3 62 35
abbrev EP:=g kU kU
abbrev paH:=a (a (j d7 aS) aC) cO
abbrev tA:=k (o paF paF) (d (d (q paG (z paG (g (h Eu EP) paH))) (b Er YX)) (b Es YY))
abbrev tB:=my 10 62 33
abbrev paI:=g XG fI
abbrev EQ:=g cF (a jJ bO)
abbrev paJ:=g paI EQ
abbrev paK:=my 5 62 18
abbrev paL:=b tB tB
abbrev lB:=my 9 62 29
abbrev tC:=b lB lB
abbrev lC:=b lB (b tC tC)
abbrev ER:=d lC lC
abbrev ES:=y (y tA tA) (d (c (b (y tB (y tB (d (k (g cI cI) paJ) (b paK paK)))) (b paL paL)) (c lC lC)) (b ER ER))
abbrev lD:=B 15 EO ES
abbrev paM:=F 40 lD lD
abbrev lE:=my 7 62 33
abbrev paN:=a (l aH dX) aC
abbrev paO:=r d7 aO
abbrev paP:=a paO aE
abbrev paQ:=mz 4 16 2
abbrev paR:=b paQ paQ
abbrev paS:=a (n paP paP) paR
abbrev paT:=b lB tC
abbrev tD:=my 19 62 29
abbrev ET:=b tD tD
abbrev paU:=b tD ET
abbrev tE:=my 37 62 29
abbrev paV:=b tE (b tE tE)
abbrev paW:=T 1 bE pV
abbrev paX:=E 1 s1 paW
abbrev paY:=c (E 1 s1 paX) cE
abbrev paZ:=my 12 16 7
abbrev pa0:=a d5 (b paZ paZ)
abbrev pa1:=d (r (r paY sY) hE) (b pa0 pa0)
abbrev pa2:=x pa1 pa1
abbrev pa3:=b ET ET
abbrev tF:=d (h pa2 pa2) (b pa3 pa3)
abbrev pa4:=A 125 (D 138 EL EL) (D 45 paM (B 30 (B 8 (f (d (e (B 7 lE (B 7 lE (E 4 (z (my 3 62 33) (a (a paN cO) (a gK aB))) (B 4 (my 4 62 33) (h paS paS))))) (b lB (b paT paT))) (b tD (b paU paU))) (b tE (b paV paV))) (F 4 tF tF)) (F 15 ES ES)))
abbrev pUF:=E 802 (B 452 (A 205 (A 102 (F 48 (B 17 DJ (b (B 17 kS (B 17 kS (B 17 kS XE))) (b XF XF))) (F 24 XU XU)) (F 51 X6 X6)) (A 105 (C 50 Ym Ym) (B 35 (F 35 kX kX) (b (b (F 14 (B 21 Ed (F 7 (C 7 Yt (C 7 (e cJ (d Ef Ef)) kY)) Yu)) (B 14 sI (F 7 (w Ej (m YC YC)) sM))) Ek) (b Ek Ek))))) (A 226 ZZ ZZ)) (A 401 pa4 pa4)
abbrev tG:=mz 62 69 31
abbrev pa5:=b tG (b tG tG)
abbrev pa6:=b (mr 5 7) Ei
abbrev pa7:=d (g (f pS pS) (F 1 (c s2 s2) pa6)) (d oZ oZ)
abbrev pa8:=x pa7 pa7
abbrev pa9:=s (X 2 0 0 (V d1) d1) z3
abbrev pbA:=f pa9 pa9
abbrev pbB:=c Nt (c kN kN)
abbrev pbC:=s fW fW
abbrev pbD:=e (a (Z 3 1 0 (c bU dY) (V pbC)) OR) (b p5 p5)
abbrev hH:=e a2 wT
abbrev tH:=j hH i0
abbrev pbE:=my 4 8 1
abbrev pbF:=d eV eV
abbrev pbG:=f (d tH (b pbE pbE)) pbF
abbrev EU:=my 9 15 5
abbrev EV:=b EU EU
abbrev pbH:=c y8 y8
abbrev pbI:=d (h (u d3 (o EB EB)) (x pbG pbG)) (a (b Eb (b EU EV)) (f pbH pbH))
abbrev pbJ:=F 8 (F 5 (u pa8 pa8) (W (G 3 (c pbA pbA) pbB) (n pbD pbD))) (B 4 pbI pbI)
abbrev pbK:=F 17 pbJ pbJ
abbrev pbL:=a ND b0
abbrev pbM:=g c8 pbL
abbrev EW:=F 3 (d (o pbM pbM) DX) DY
abbrev pbN:=g c8 (a (Z 1 1 0 oV (V aM)) b0)
abbrev pbO:=my 9 31 12
abbrev pbP:=b pbO pbO
abbrev pbQ:=d AM AM
abbrev pbR:=F 5 EW (F 3 (d (o pbN pbN) pbP) (d (l XQ (f DV pbQ)) pbP))
abbrev EX:=my 8 62 23
abbrev pbS:=a jJ aC
abbrev tI:=g cF pbS
abbrev EY:=g (h cF EP) tI
abbrev EZ:=my 5 62 23
abbrev E0:=E 1 (my 2 31 22) cI
abbrev E1:=m E0 (o E0 E0)
abbrev pbT:=my 3 62 18
abbrev pbU:=b pbT pbT
abbrev pbV:=k pbU (d paJ pbU)
abbrev pbW:=my 2 62 38
abbrev c9:=c m6 b3
abbrev pbX:=T 1 sS (r (a i5 c9) fH)
abbrev pbY:=my 6 31 15
abbrev pbZ:=b pbY pbY
abbrev pb0:=e (E 1 pbW (E 1 pbW pbX)) (a (b pbZ pbZ) cH)
abbrev pb1:=my 3 62 23
abbrev pb2:=b pb1 pb1
abbrev E2:=e b8 aE
abbrev pb3:=g fF (a E2 aC)
abbrev pb4:=g (h g4 lA) pb3
abbrev tJ:=k pb2 (d pb4 pb2)
abbrev E3:=my 9 62 33
abbrev pb5:=b E3 (b E3 E3)
abbrev E4:=d sZ sZ
abbrev tK:=d cG E4
abbrev E5:=my 18 31 15
abbrev lF:=b E5 E5
abbrev lG:=a tK lF
abbrev tL:=b lG lG
abbrev pb6:=A 75 (B 69 (b tG (b pa5 pa5)) (F 35 pbK Ec)) (F 35 (y (B 25 pbR (B 15 pbR (C 9 (C 6 (b EX (b EX EX)) (d (z EY EY) (b EZ (b EZ EZ)))) (B 9 (my 18 62 33) (k (l E1 E1) pbV))))) (d (k (x pb0 pb0) (b tJ (b pb5 pb5))) (b tL tL))) kX)
abbrev pb7:=my 4 62 31
abbrev pb8:=b pb7 pb7
abbrev pb9:=c pb8 pb8
abbrev E6:=d pb9 pb9
abbrev tM:=my 5 62 31
abbrev E7:=b tM tM
abbrev tN:=b E7 E7
abbrev tO:=c tN tN
abbrev tP:=d (c DD tN) tO
abbrev pcA:=C 18 (D 10 (e (b Xo E6) (c E6 E6)) (y EN tP)) X4
abbrev pcB:=B 36 pcA pcA
abbrev pcC:=F 72 pcB pcB
abbrev pcD:=A 288 (B 144 pb6 pb6) (A 144 pcC pcC)
abbrev pcE:=e hA c8
abbrev E8:=e hA pcE
abbrev tQ:=E 1 xX (i bS bN)
abbrev pcF:=my 4 6 1
abbrev pcG:=g E8 (a (f tQ (b pcF pcF)) s7)
abbrev pcH:=my 3 62 21
abbrev pcI:=b pcH pcH
abbrev lH:=my 15 62 31
abbrev tR:=b lH lH
abbrev E9:=b tR tR
abbrev Fa:=b lH (b E9 E9)
abbrev pcJ:=b c7 DH
abbrev pcK:=b c7 (b pcJ pcJ)
abbrev tS:=b hC (b Ea Ea)
abbrev pcL:=e (n (my 2 62 39) pbX) (b El YK)
abbrev Fb:=my 16 31 16
abbrev pcM:=b Fb (b Fb Fb)
abbrev hI:=d fJ fJ
abbrev pcN:=a (b pcM pcM) hI
abbrev Fc:=c Fa Fa
abbrev pcO:=f (d (b (o pcL pcL) (b pcN pcN)) Fc) (d Fc Fc)
abbrev pcP:=mz 31 69 15
abbrev pcQ:=b pcP pcP
abbrev pcR:=b pcQ pcQ
abbrev pcS:=my 17 62 27
abbrev pcT:=g fL pbL
abbrev hJ:=b (mz 3 16 3) (my 3 16 16)
abbrev pcU:=a (a Bp bO) hJ
abbrev pcV:=g (h fF lA) pcU
abbrev pcW:=my 9 62 27
abbrev pcX:=b pcW pcW
abbrev tT:=mz 31 35 15
abbrev tU:=b tT tT
abbrev Fd:=b tU tU
abbrev pcY:=mz 31 70 16
abbrev pcZ:=mz 8 70 4
abbrev pc0:=mz 16 70 8
abbrev tV:=d (d Py (b pcZ pcZ)) (b pc0 pc0)
abbrev pc1:=d (b pcY pcY) tV
abbrev pc2:=my 2 15 6
abbrev pc3:=g (Y 27 0 0 (a (r dT c9) fH) (U (a aQ (c pc2 pc2)))) (a (a BG gO) k6)
abbrev Fe:=c (mz 2 30 1) (my 2 30 15)
abbrev tW:=r i5 c9
abbrev pc4:=r tW fH
abbrev tX:=g Fe pc4
abbrev pc5:=o tX tX
abbrev Ff:=m tX pc5
abbrev pc6:=my 18 31 13
abbrev pc7:=F 7 Et (d (C 5 (o pc3 pc3) (k pc5 Ff)) (a tK (b pc6 pc6)))
abbrev pc8:=A 14 (A 7 (d pcR pcR) (f (b (C 7 (b pcS pcS) (d (C 5 (g pcT pcT) (k Ep pcV)) pcX)) (b Ed Ed)) (f Fd Fd))) (B 14 (a pc1 pc1) (A 7 pc7 pc7))
abbrev pc9:=B 21 pc8 pc8
abbrev pdA:=mz 16 16 6
abbrev pdB:=my 8 16 6
abbrev Fg:=e sJ (e sJ sK)
abbrev lI:=e b3 b0
abbrev pdC:=c dQ dQ
abbrev pdD:=a pdC pdC
abbrev pdE:=g cY cY
abbrev pdF:=F 2 (f gA (b pdA pdA)) (m (a d3 (b pdB pdB)) (h (d Fg Fg) (F 2 (f lI lI) (m pdD (E 2 (my 2 10 8) (h aN pdE))))))
abbrev pdG:=u pdF pdF
abbrev pdH:=my 4 10 0
abbrev pdI:=c qE qE
abbrev Fh:=d pdI pdI
abbrev pdJ:=f (d (a (d Bp pS) (d aA (b pdH pdH))) Fh) (d Fh Fh)
abbrev pdK:=mz 16 17 6
abbrev pdL:=a (d (g dO (e eO aU)) AK) PL
abbrev pdM:=m (a e6 (f p7 p7)) (h (b pdK pdK) (o pdL pdL))
abbrev pdN:=v (F 3 (x pdJ pdJ) (b DY DZ)) (u pdM pdM)
abbrev pdO:=mz 7 69 2
abbrev Fi:=e qR oQ
abbrev pdP:=g Rf PB
abbrev pdQ:=n pdP pdP
abbrev pdR:=g (a Pt (c eG eG)) (a (a (a tH cS) iM) oQ)
abbrev pdS:=o pdR pdR
abbrev pdT:=w (w (a (b pdO pdO) (e (my 2 70 63) (a Fi Fi))) (m pdQ pdQ)) (m pdS pdS)
abbrev pdU:=B 8 pdT pdT
abbrev pdV:=B 32 (A 18 (A 7 (B 4 pdG pdG) (b (b sM tU) Fd)) (B 9 pdN pdN)) (B 16 pdU pdU)
abbrev pdW:=D 65 pdV pdV
abbrev pdX:=e YA (a N4 Ol)
abbrev pdY:=my 17 62 23
abbrev lJ:=g c8 Yf
abbrev pdZ:=a c3 aE
abbrev lK:=g aW pdZ
abbrev pd0:=my 9 62 23
abbrev Fj:=C 7 (b pdY pdY) (d (C 5 (g lJ lJ) (k (g lK lK) pb4)) (b pd0 pd0))
abbrev pd1:=mz 62 70 32
abbrev pd2:=b pd1 pd1
abbrev pd3:=mz 31 34 12
abbrev pd4:=f n7 n7
abbrev lL:=a pd4 pd4
abbrev pd5:=a (i pV g3) gO
abbrev pd6:=g (a (e Ao (a bX bX)) lL) (a pd5 k6)
abbrev Fk:=g Fe Zw
abbrev pd7:=o Fk Fk
abbrev pd8:=my 18 31 12
abbrev pd9:=F 7 (f Zc (b pd3 pd3)) (d (C 5 (o pd6 pd6) (k pd7 (m Fk pd7))) (a tK (b pd8 pd8)))
abbrev Fl:=A 14 (b (F 7 (F 7 (w YF (m pdX pdX)) (w Ej YH)) Fj) pd2) (B 7 pd9 pd9)
abbrev Fm:=B 35 Fl Fl
abbrev peA:=B 70 Fm Fm
abbrev pUQ:=A 1785 pUF (E 1116 (B 93 pcD (B 84 (v (a (f (d (c (b (b (k (g pcG pcG) (k pcI (d Xr pcI))) tR) E9) Fa) (b c7 (b pcK pcK))) tS) (f tS tS)) (h pcO pcO)) (B 42 pc9 pc9))) (D 540 pcD (A 280 (D 130 pdW pdW) (B 140 peA peA))))
abbrev peB:=B 34 XE (C 17 DG DG)
abbrev peC:=b kS kS
abbrev peD:=b peC peC
abbrev Fn:=b peD peD
abbrev Fo:=b c7 (b DI DI)
abbrev peE:=e (b DF Fo) (c Fo Fo)
abbrev lM:=D 17 peE peE
abbrev peF:=B 34 peB pbK
abbrev peG:=g paI (g fF pbS)
abbrev peH:=g aW sB
abbrev peI:=o peH peH
abbrev peJ:=my 7 62 19
abbrev peK:=d (w peG (h peI peI)) (b peJ peJ)
abbrev lN:=my 14 31 17
abbrev peL:=b lN (b lN lN)
abbrev peM:=b peL peL
abbrev peN:=g c8 (a Ye An)
abbrev Fp:=o peN peN
abbrev peO:=m Fp Fp
abbrev tY:=my 16 31 17
abbrev peP:=b tY (b tY tY)
abbrev peQ:=b peO (b peP peP)
abbrev lO:=b g8 r4
abbrev peR:=b sC lO
abbrev peS:=C 5 peR peR
abbrev peT:=b (my 6 15 10) (mz 6 15 4)
abbrev peU:=e hA peT
abbrev peV:=my 8 31 13
abbrev Fq:=b peV peV
abbrev peW:=u r3 (d (h peU (d (g E2 E2) k6)) Fq)
abbrev lP:=mz 4 7 2
abbrev Fr:=b lP lP
abbrev peX:=l Fr (a (q fQ dX) aM)
abbrev peY:=c hB hB
abbrev Fs:=d peY peY
abbrev peZ:=G 3 XY (f (d peX D0) Fs)
abbrev pe0:=my 8 31 12
abbrev Ft:=my 30 31 17
abbrev pe1:=b Ft Ft
abbrev lQ:=d lO lO
abbrev pe2:=B 6 (y (m peW peW) (b (m peZ (d (h peU (h k9 (m oH (g jB jB)))) (b pe0 pe0))) (b Ft pe1))) (b (B 6 pe1 (k D1 D1)) lQ)
abbrev pe3:=my 7 62 32
abbrev Fu:=a (a (F 1 hH hH) b9) f6
abbrev pe4:=B 4 (my 4 62 32) (h Fu Fu)
abbrev Fv:=my 7 31 16
abbrev pe5:=b Fv Fv
abbrev pe6:=b Fv (b pe5 pe5)
abbrev tZ:=c pe6 pe6
abbrev pe7:=d tZ tZ
abbrev pe8:=f cU aM
abbrev pe9:=mz 4 8 1
abbrev pfA:=g c8 (a pe8 (b pe9 pe9))
abbrev Fw:=my 8 31 16
abbrev pfB:=b Fw (b Fw Fw)
abbrev pfC:=c (o pfA pfA) (b pfB pfB)
abbrev pfD:=my 19 31 15
abbrev pfE:=b pfD pfD
abbrev pfF:=b pfE pfE
abbrev pfG:=f (m pfC pfC) (b pfF pfF)
abbrev pfH:=my 2 16 6
abbrev pfI:=a e5 (c pfH pfH)
abbrev pfJ:=c pfI pfI
abbrev pfK:=a pU oA
abbrev pfL:=k (d pfJ pfJ) (l (j Yy (d (c d8 d8) gI)) (k lL (k (T 0 c9 c9) pfK)))
abbrev pfM:=p pfL pfL
abbrev t0:=my 4 9 3
abbrev pfN:=e t0 (e t0 (e t0 (e t0 oD)))
abbrev pfO:=L 3 (b (d Wx x4) pfN) (b (d (z g2 (p g2 XO)) (c g2 Wy)) pfN)
abbrev pfP:=b aM aM
abbrev pfQ:=Y 12 1 0 WQ (U (Z 4 0 0 (U (V pfP)) MZ))
abbrev pfR:=x pfQ pfQ
abbrev pfS:=my 4 18 6
abbrev pfT:=a m1 m1
abbrev pfU:=b pfT pfT
abbrev pfV:=F 13 (B 6 pfM pfM) (F 7 (F 3 pfO pfO) (z (h pfR pfR) (c (b (d (q (my 2 18 12) (g (a (F 1 d7 d7) bN) Bs)) (b pfS pfS)) Sn) (c pfU pfU))))
abbrev t1:=B 65 (B 8 (d (e (B 7 pe3 (B 7 pe3 (E 4 Zo pe4))) (a tZ tZ)) (a pe7 pe7)) (F 4 pfG pfG)) (B 15 (F 25 pfV pfV) Zs)
abbrev pfW:=L 80 t1 t1
abbrev pfX:=my 30 31 16
abbrev Fx:=b pfX pfX
abbrev pfY:=my 7 15 3
abbrev pfZ:=G 3 (d (b pfY pfY) Fs) X0
abbrev Fy:=my 15 31 16
abbrev pf0:=b Fy Fy
abbrev pf1:=b pf0 pf0
abbrev pf2:=b Fy (b pf1 pf1)
abbrev pf3:=b s3 (b s4 s4)
abbrev pf4:=L 9 (b (B 6 (b Fx Fx) (B 6 Fx (k pfZ pfZ))) (d pf2 pf2)) (c XS (c pf3 pf3))
abbrev pf5:=b sD Yc
abbrev Fz:=d pf5 pf5
abbrev lR:=my 3 7 4
abbrev FA:=b lR lR
abbrev pf6:=c FA FA
abbrev pf7:=f pf6 pf6
abbrev FB:=my 3 15 13
abbrev FC:=n yZ bU
abbrev pf8:=c bC bC
abbrev pf9:=h (b B1 j2) (d (g FC FC) pf8)
abbrev pgA:=b (B 7 lN (B 7 lN (v (d (a (O 3 FA (q lR UE)) pf7) (e (b FB FB) (a bY (b (my 5 10 5) B5)))) (m pf9 pf9)))) Fz
abbrev pgB:=d D8 D8
abbrev pgC:=b pgB pgB
abbrev pgD:=my 9 31 19
abbrev pgE:=d (p pgD (p pgD E1)) (b sF sF)
abbrev pgF:=F 6 ZA (p pgE pgE)
abbrev pgG:=B 6 pgF pgF
abbrev pgH:=B 24 (d (D 14 (b peK (a Fz Fz)) (A 7 pgA pgA)) (a pgC pgC)) (F 12 pgG pgG)
abbrev pgI:=c sP (b sP sP)
abbrev pgJ:=my 3 31 20
abbrev pgK:=b pgJ pgJ
abbrev pgL:=d (d (l (e Ev pgI) Zf) (c pgK pgK)) (b DW DX)
abbrev FD:=my 18 62 32
abbrev pgM:=g Xw EQ
abbrev pgN:=my 3 62 17
abbrev pgO:=b pgN pgN
abbrev pgP:=d pgM pgO
abbrev pgQ:=C 9 (l pgL pgL) (B 9 FD (k (k pgM pgP) (k pgO pgP)))
abbrev FE:=my 12 31 14
abbrev pgR:=b FE FE
abbrev pgS:=d (g Fe (a (r SK c9) fH)) (a k2 pgR)
abbrev pgT:=my 20 31 14
abbrev pgU:=a (d s0 s0) (b pgT pgT)
abbrev pgV:=my 3 62 27
abbrev pgW:=b pgV pgV
abbrev pgX:=a tK Yi
abbrev FF:=b pgX pgX
abbrev pgY:=my 2 15 5
abbrev pgZ:=my 6 31 14
abbrev pg0:=b pgZ pgZ
abbrev pg1:=e (g (Y 25 0 0 sS (U (a aQ (c pgY pgY)))) (a pd5 lL)) (a (b pg0 pg0) cH)
abbrev pg2:=my 3 62 22
abbrev pg3:=b pg2 pg2
abbrev FG:=d (q (n pg1 pg1) (b (k pg3 (d (g Xp pb3) pg3)) (a DT DT))) (b FF FF)
abbrev pg4:=y EW EW
abbrev pg5:=B 10 pg4 pg4
abbrev pg6:=y (F 20 pg5 pg5) FG
abbrev t2:=mz 62 62 34
abbrev pg7:=my 5 31 9
abbrev FH:=o cI cI
abbrev pg8:=w (d cI (b pg7 pg7)) (m FH FH)
abbrev hK:=r k3 aE
abbrev FI:=g aW hK
abbrev pg9:=my 5 31 10
abbrev phA:=o FI FI
abbrev phB:=mz 4 6 1
abbrev phC:=b phB phB
abbrev phD:=f BG o1
abbrev phE:=g phD phD
abbrev phF:=h (G 1 pI (d (i bF phC) eV)) phE
abbrev phG:=my 2 16 5
abbrev phH:=a e5 (c phG phG)
abbrev phI:=c phH phH
abbrev phJ:=d phF (d phI phI)
abbrev phK:=my 3 4 0
abbrev phL:=d c3 (j (b phK phK) bR)
abbrev t3:=f AX AX
abbrev phM:=f t3 t3
abbrev phN:=g E8 (a phL phM)
abbrev phO:=my 3 62 19
abbrev phP:=b phO phO
abbrev phQ:=m phF Fp
abbrev lS:=mz 31 31 17
abbrev FJ:=b lS lS
abbrev FK:=b FJ FJ
abbrev phR:=b lS FK
abbrev phS:=a phR phR
abbrev phT:=b phS phS
abbrev phU:=b lS FJ
abbrev phV:=b lS (b phU phU)
abbrev lT:=my 31 62 34
abbrev FL:=a iF eK
abbrev phW:=mz 4 15 2
abbrev lU:=b phW phW
abbrev phX:=h lU (g tH tH)
abbrev FM:=m phX phX
abbrev phY:=B 4 (my 8 31 17) FM
abbrev phZ:=w phY phY
abbrev pUZ:=B 31 (f FK FK) (B 31 (b lT lT) (B 31 lT (B 31 lT (B 31 lT (C 16 (C 8 (B 7 (my 7 62 34) (A 7 YR (a (G 7 c5 (G 7 cB (E 6 eW (k FL FL)))) gW))) (B 8 (my 8 62 34) (v FM FM))) (A 8 phZ phZ))))))
abbrev ph0:=B 31 (f phV phV) pUZ
abbrev ph1:=B 62 (b (B 31 t2 (B 31 t2 (B 31 t2 (B 31 t2 (F 15 (C 6 (A 5 pg8 (w (d FI (b pg9 pg9)) (m phA phA))) (l phJ phJ)) (C 10 (k (g phN phN) (k phP (d peG phP))) (A 5 phQ phQ))))))) (d phT phT)) (F 31 ph0 ph0)
abbrev ph2:=O 186 (B 135 (F 45 pgH pgH) (B 90 (B 10 (y (F 15 pgQ pgQ) (F 3 (d (x pgS pgS) (b pgU pgU)) (d (b (d (k pgW (d pcV pgW)) pcX) (b FD FD)) FF))) (F 5 FG FG)) (F 45 pg6 pg6))) (L 93 ph1 ph1)
abbrev ph3:=b (my 3 15 14) Bb
abbrev ph4:=c ph3 ph3
abbrev FN:=q bG qL
abbrev ph5:=b oI oI
abbrev ph6:=p (my 6 8 5) (f FN ph5)
abbrev FO:=mz 6 31 3
abbrev ph7:=c b1 cH
abbrev ph8:=d ph7 ph7
abbrev FP:=e b1 ph8
abbrev ph9:=e FO FP
abbrev piA:=d (c (b (A 9 (d ph4 ph4) (F 6 (d (z sH (a VS bH)) (c sH sH)) (F 3 ph6 ph6))) (d cH cH)) (c fJ fJ)) (b ph9 ph9)
abbrev FQ:=my 12 62 31
abbrev FR:=T 1 sS pc4
abbrev piB:=my 6 31 12
abbrev FS:=b piB piB
abbrev piC:=my 6 8 2
abbrev piD:=b piC piC
abbrev piE:=a c5 piD
abbrev piF:=my 6 16 6
abbrev piG:=a piE (b piF piF)
abbrev FT:=my 6 62 31
abbrev FU:=b FT FT
abbrev hL:=b FU FU
abbrev piH:=d hL hL
abbrev piI:=my 6 31 8
abbrev piJ:=d (m DM DN) (b piI piI)
abbrev piK:=B 6 piH (B 6 (b FQ FQ) (l piJ piJ))
abbrev t4:=c hL hL
abbrev piL:=mz 6 15 3
abbrev FV:=my 6 16 8
abbrev piM:=E 2 sT (n sT sT)
abbrev piN:=b piL a5
abbrev piO:=b FO cH
abbrev piP:=l (f (d (D 6 (b FO b1) (l (p piL (l (b rG c5) (p qX (f iV g3)))) (p FV (p (mz 6 16 3) piM)))) fJ) hI) (f (e (l piN (p FV piM)) ph8) (e cH (e b1 (c piO piO))))
abbrev piQ:=B 9 piP piP
abbrev piR:=k (d (c (y FT (E 5 (my 2 62 56) (q (g sX sX) (g (h sV EP) paH)))) hL) t4) (d (c (b Xx FU) hL) t4)
abbrev piS:=B 8 piR piR
abbrev piT:=F 16 piS piS
abbrev piU:=A 64 (G 36 (C 15 (A 9 piA piA) (C 6 (D 6 (b (p FQ (d (m FR (o FR FR)) (a FS piG))) piH) piK) (D 6 (c t4 t4) piK))) (C 18 piQ piQ)) (A 32 piT piT)
abbrev piV:=d (a paA P4) (j oJ (j dE P7))
abbrev piW:=a f4 f4
abbrev FW:=e b8 y3
abbrev piX:=my 4 16 8
abbrev piY:=my 5 16 8
abbrev FX:=a aT a3
abbrev piZ:=c FX FX
abbrev FY:=d piZ piZ
abbrev FZ:=f FY FY
abbrev pi0:=F 3 (a piV piV) (F 1 (m piW (d (g FW FW) (b piX piX))) (d (e g5 (b piY piY)) FZ))
abbrev pi1:=my 15 31 18
abbrev pi2:=p (p pi0 pi0) (d (b peZ (b pi1 pi1)) s4)
abbrev lV:=my 15 62 33
abbrev pi3:=g E8 (a phL s7)
abbrev pi4:=d sW sW
abbrev pi5:=a (a (d paO xB) s7) pi4
abbrev pi6:=d (g pi5 pi5) tC
abbrev pi7:=n k8 k8
abbrev pi8:=W pi7 pi7
abbrev pi9:=w pi8 pi8
abbrev pjA:=my 4 31 13
abbrev pjB:=d tX (a g7 (b pjA pjA))
abbrev pjC:=my 6 31 13
abbrev pjD:=a b1 (b pjC pjC)
abbrev pjE:=k (o pjB pjB) (k pjD (d Ff pjD))
abbrev pjF:=my 2 6 4
abbrev F0:=c pjF RP
abbrev pjG:=e dH (c dH F0)
abbrev F1:=a bK bK
abbrev pjH:=c s8 (b s8 s8)
abbrev pjI:=e r1 pjH
abbrev F2:=g pjI (a y2 SD)
abbrev pjJ:=k (a (e c8 (a (c (i nN bR) pjG) (t WY (X 20 0 0 (V nE) xE)))) (e lL (b F1 F1))) (E 2 F2 (n F2 F2))
abbrev pjK:=F 3 pjJ pjJ
abbrev pjL:=F 12 (y pjE pjE) (F 6 pjK pjK)
abbrev F3:=a f7 aC
abbrev pjM:=a F3 cO
abbrev pjN:=a (a (b (mz 4 12 1) (my 4 12 3)) (e nS Ee)) (b (mz 4 32 1) (my 4 32 8))
abbrev t5:=c aW aW
abbrev pjO:=a oK aM
abbrev t6:=g t5 (a pjO b9)
abbrev pjP:=mz 8 15 4
abbrev F4:=f fC fC
abbrev pjQ:=g (o t6 t6) (g (b pjP pjP) (e sB (a F4 F4)))
abbrev pjR:=e bM d5
abbrev pjS:=a (j pjR (f e8 Vm)) (a gA gA)
abbrev pjT:=b (my 4 8 8) (mz 4 8 4)
abbrev t7:=a hB hG
abbrev pjU:=a (g (b (my 4 15 15) (mz 4 15 4)) (a pjO pjT)) (d t7 t7)
abbrev pjV:=my 2 30 25
abbrev hM:=s n7 MF
abbrev t8:=f hM hM
abbrev pjW:=a t8 t8
abbrev pjX:=n (x pjU pjU) (a (c (a (a (j hH aM) b9) lU) (e pjV (a cF cF))) (a pjW pjW))
abbrev pjY:=k pjX pjX
abbrev pjZ:=C 12 (b (C 6 (d (g (g tI tI) (a tI pjM)) (a pjN pjN)) (l pjQ pjQ)) (a pjS pjS)) (A 6 pjY pjY)
abbrev pj0:=B 21 pjZ pjZ
abbrev pj1:=A 84 (G 44 (C 25 (A 9 pi2 pi2) (C 16 (B 4 (y lV (y lV (k (g pi3 pi3) tJ))) (u pi6 pi6)) (A 8 pi9 pi9))) (B 22 pjL pjL)) (C 42 pj0 pj0)
abbrev pj2:=f lQ lQ
abbrev pj3:=my 3 62 31
abbrev pj4:=b pj3 pj3
abbrev t9:=a FL bO
abbrev pj5:=b (mz 3 31 3) (my 3 31 31)
abbrev F5:=my 18 31 18
abbrev pj6:=b F5 (b F5 F5)
abbrev uA:=a aW aW
abbrev pj7:=a uA t7
abbrev hN:=a B8 B8
abbrev F6:=a (a kT gM) hN
abbrev F7:=g pj7 (a (g aW Eo) F6)
abbrev lW:=my 2 123 106
abbrev pj8:=h (g (c uA uA) (g lU (a (a (e a2 eK) aM) b9))) (g t6 t6)
abbrev pj9:=k pj8 pj8
abbrev pkA:=a aW hN
abbrev pkB:=C 8 (C 6 (E 2 F7 (E 2 lW (E 2 lW (W lW (g (g uA (g k1 hK)) (a lK F6)))))) pj9) (m pj9 (m (e lW (c lW (a pj7 (a pkA pkA)))) (n F7 F7)))
abbrev pkC:=B 17 pkB pkB
abbrev pkD:=B 34 pkC pkC
abbrev F8:=my 16 31 18
abbrev F9:=b F8 (b F8 F8)
abbrev pkE:=F 4 Z3 (b (m Ew Ew) F9)
abbrev pkF:=v pkE pkE
abbrev pkG:=A 8 pkF pkF
abbrev pkH:=b e6 e6
abbrev Ga:=n eO eO
abbrev pkI:=A 5 dN (G 5 aZ (G 5 aZ (E 4 eO (m Ga Ga))))
abbrev Gb:=b kF kF
abbrev Gc:=mr 2 15
abbrev pkJ:=e Gc aQ
abbrev Gd:=b kM kM
abbrev pkK:=a (f (e (n pkJ pkJ) (c bW bW)) Gb) Gd
abbrev pkL:=my 4 5 1
abbrev pkM:=f Sh (b pkL pkL)
abbrev pkN:=a pkM lI
abbrev Ge:=my 5 16 7
abbrev uB:=b Ge (b Ge Ge)
abbrev pkO:=d uB uB
abbrev pkP:=b (my 5 15 14) (e cF pgI)
abbrev Gf:=my 5 8 5
abbrev pkQ:=b Gf pK
abbrev pkR:=c o9 (b pA pA)
abbrev Gg:=t eN (c B0 B0)
abbrev pkS:=T 0 bE dQ
abbrev pkT:=a (d (a pD nG) (c pkS pkS)) f9
abbrev pkU:=m (b (mz 8 16 4) (a Gg Gg)) (x pkT pkT)
abbrev pkV:=G 4 (b (d (x (my 5 16 9) pkN) pkO) (f (c pkP pkP) (i (b Gf (b Gf pkQ)) (s pkR pkR)))) (u pkU pkU)
abbrev pkW:=C 10 (v (A 5 (b pkH pkH) (f (c (C 5 s9 pkI) jV) (b Gb Gb))) (u pkK pkK)) (A 5 pkV pkV)
abbrev pkX:=C 19 pkW pkW
abbrev pkY:=my 6 31 11
abbrev lX:=my 12 31 15
abbrev Gh:=b lX lX
abbrev pkZ:=b lX Gh
abbrev Gi:=my 5 62 35
abbrev pk0:=b Gi (b Gi Gi)
abbrev pk1:=c pk0 pk0
abbrev pk2:=my 24 31 13
abbrev pk3:=a (d k2 k2) (b pk2 pk2)
abbrev pk4:=b pk3 pk3
abbrev Gj:=b pk4 pk4
abbrev Gk:=mz 31 32 18
abbrev pk5:=b Gk (b Gk Gk)
abbrev Gl:=f (b pk5 pk5) (f hI hI)
abbrev pk6:=b Gl Gl
abbrev pk7:=my 30 31 19
abbrev pk8:=a (b pk7 pk7) Zb
abbrev pk9:=my 6 62 30
abbrev plA:=my 3 62 30
abbrev plB:=b plA plA
abbrev plC:=my 15 62 36
abbrev plD:=b lV lV
abbrev Gm:=b plD plD
abbrev plE:=f (p pk8 (d (b (k (b pk9 pk9) (k plB (d (a YN pj5) plB))) (b plC plC)) Gm)) Gl
abbrev plF:=p plE plE
abbrev Gn:=mz 31 62 17
abbrev plG:=b Gn (b Gn Gn)
abbrev plH:=my 6 62 62
abbrev plI:=mz 6 62 6
abbrev plJ:=a cO cO
abbrev Go:=a yY plJ
abbrev plK:=b (mz 3 62 3) (my 3 62 62)
abbrev plL:=c plK plK
abbrev plM:=c plL plL
abbrev Gp:=mz 16 31 9
abbrev plN:=b Gp (b Gp Gp)
abbrev plO:=a plN plN
abbrev plP:=d (b plG plG) (d (d (c plH (b plI (b plH (b plI (e Go (c Go Go)))))) (c plM plM)) (b plO plO))
abbrev plQ:=b plP plP
abbrev plR:=e k8 (b Fq Fq)
abbrev plS:=my 12 31 13
abbrev plT:=a k2 (b plS plS)
abbrev plU:=b plT plT
abbrev plV:=a (b F9 F9) hI
abbrev Gq:=mz 31 34 18
abbrev plW:=b Gq (b Gq Gq)
abbrev plX:=t cH (e b1 (d FP FP))
abbrev plY:=f (b plW plW) plX
abbrev plZ:=f (d (c (g plR plR) (b plU plU)) (b plV plV)) (b plY plY)
abbrev pl0:=v (G 12 (d (c (b (d (b (d (E 2 k5 (n k5 k5)) (a piG (b pkY pkY))) (a pkZ pkZ)) (d pk1 pk1)) Gj) (b Gj Gj)) (b pk6 pk6)) (B 6 plF plF)) (v (b plQ plQ) (u plZ plZ))
abbrev pVJ:=D 152 (B 418 piU (B 247 pj1 (A 108 (B 136 (G 3 (f pj2 pj2) (F 3 (a lQ lQ) (k (a lO lO) (b (d (k pj4 (d (a (a t9 hJ) pj5) pj4)) D2) (a pj6 pj6))))) (C 68 pkD pkD)) (B 76 (C 16 pkG pkG) (A 38 pkX pkX))))) (B 19 piU pl0)
abbrev pl1:=mz 5 6 1
abbrev pl2:=x hD (g pcE (a (i cA (b pl1 pl1)) lI))
abbrev pl3:=d (n pl2 pl2) k4
abbrev pl4:=G 5 (m pl3 pl3) s6
abbrev pl5:=A 5 s6 s6
abbrev pl6:=G 20 (F 9 pl4 pl4) (C 10 pl5 pl5)
abbrev Gr:=a (j jK (j cB Pf)) gW
abbrev pl7:=b (mz 7 8 7) (my 7 8 8)
abbrev pl8:=a j1 pl7
abbrev pl9:=g lU (a (e b8 bO) b9)
abbrev Gs:=a jB PN
abbrev uC:=a kZ hN
abbrev pmA:=a F6 uC
abbrev pmB:=c pmA pmA
abbrev pmC:=c A2 A2
abbrev Gt:=d pmC pmC
abbrev Gu:=mz 15 31 9
abbrev pmD:=a (a (f (q pW (p (my 6 15 12) (k cX t9))) Gt) (f Gt Gt)) (b Gu (b Gu Gu))
abbrev Gv:=a r6 w7
abbrev pmE:=mz 8 16 3
abbrev pmF:=a (e fK (e fK Gv)) (b pmE pmE)
abbrev pmG:=d pmF pmF
abbrev Gw:=mz 16 31 7
abbrev hO:=my 3 16 9
abbrev pmH:=mz 3 8 1
abbrev pmI:=b pmH pmH
abbrev lY:=my 3 16 7
abbrev uD:=c lY (b lY lY)
abbrev pmJ:=e (a (e b8 c9) pmI) (c uD uD)
abbrev pmK:=y (a pmG pmG) (A 5 (b Gw (b Gw Gw)) (G 2 (d (q hO (q hO (z hO Zn))) pkO) (F 1 pmJ pmJ)))
abbrev pmL:=C 10 (B 6 (k (a (a Gr Gr) (a Gr (a pl8 gW))) (d (g (g pl9 pl9) (a (g lU (a Gs b9)) (c uC uC))) (a pmB pmB))) (l pmD pmD)) (A 5 pmK pmK)
abbrev pmM:=B 19 pmL pmL
abbrev pmN:=A 76 (B 38 pl6 pl6) (C 38 pmM pmM)
abbrev pmO:=B 152 pj1 pmN
abbrev pmP:=A 1520 (C 822 (D 575 (A 221 (G 119 (D 34 (B 34 (b peB Fn) DJ) lM) (L 34 (b peF (b Fn Fn)) lM)) (G 68 (D 34 (B 34 peF DJ) lM) (L 34 lM lM))) (A 270 (G 160 (D 80 (D 30 (B 20 (C 8 (b peK (a peM peM)) (v peQ peQ)) (A 10 peS peS)) (A 15 pe2 pe2)) t1) pfW) (G 160 (D 80 (F 15 pf4 pf4) t1) pfW))) (A 411 ph2 ph2)) (C 817 pVJ (D 646 (B 19 pmN pl0) (B 323 pmO pmO)))
abbrev pmQ:=my 6 16 5
abbrev pmR:=b pmQ pmQ
abbrev pmS:=a a5 pmR
abbrev pmT:=c e5 e5
abbrev pmU:=e (T 1 kT k3) (d F3 F3)
abbrev pmV:=m (k pmS (d (l fF hF) pmS)) (G 2 (f pl8 (d pmT pmT)) (F 1 pmU pmU))
abbrev pmW:=my 6 62 25
abbrev pmX:=my 6 8 1
abbrev pmY:=g kF (Z 1 1 0 (e k3 (b pmX pmX)) (V pbF))
abbrev pmZ:=o pmY pmY
abbrev pm0:=mz 15 15 5
abbrev pm1:=my 6 7 2
abbrev pm2:=T 1 kT h6
abbrev pm3:=a (a jB aM) b9
abbrev pm4:=g t5 pm3
abbrev pm5:=o pm4 pm4
abbrev Gx:=e aJ cE
abbrev pm6:=j bX Pv
abbrev Gy:=j Gx pm6
abbrev pm7:=d (E 1 ML kU) eV
abbrev Gz:=my 2 8 6
abbrev pm8:=C 5 (h (l (b pm0 pm0) (m (a (f paW (b pm1 pm1)) k9) phE)) (h (f peT EV) (F 2 XX (m c8 (o pm2 pm2))))) (o (h pm5 pm5) (g (e pjV (a Gy Gy)) (a (a pm7 (e Gz Cw)) (e (my 2 16 14) (a j2 j2)))))
abbrev GA:=G 20 (C 7 (A 5 pmV pmV) (w (k (b pmW pmW) EM) (h pmZ pmZ))) (C 10 pm8 pm8)
abbrev pm9:=b tM E7
abbrev GB:=my 9 62 35
abbrev pnA:=C 5 (k (c pm9 pm9) (b EM (b GB (b GB GB)))) (d (c (y tM DD) tN) tO)
abbrev uE:=G 16 (C 5 (C 5 tP tP) (d tP (d tO tO))) (F 8 pnA pnA)
abbrev pnB:=B 62 (B 31 GA uE) (B 31 uE uE)
abbrev pnC:=b sG sG
abbrev pnD:=b Ec pnC
abbrev pnE:=e cJ (e cJ (e cJ (e cJ Yr)))
abbrev pnF:=C 14 pnE (C 7 kY kY)
abbrev pnG:=B 35 (b (b (B 21 hC (F 7 pnF (C 7 pnE (d kY (d Eh Eh))))) sG) pnC) pnD
abbrev pnH:=b cK cK
abbrev pnI:=b cK (b pnH pnH)
abbrev pnJ:=b lH tR
abbrev pnK:=b lE lE
abbrev pnL:=b lE (b pnK pnK)
abbrev pnM:=c pnL pnL
abbrev pnN:=d pnM pnM
abbrev pnO:=G 80 (D 40 (B 8 (d (b (e YS (c pnI pnI)) (b lH (b pnJ pnJ))) (b pnN pnN)) (B 4 tF tF)) lD) (L 40 lD lD)
abbrev pnP:=my 60 62 33
abbrev GC:=b pnP pnP
abbrev pnQ:=my 30 62 30
abbrev pnR:=d (G 3 (d r7 (d Gv Gv)) (f XZ Fs)) EI
abbrev pnS:=b lV (b Gm Gm)
abbrev pnT:=d pnS pnS
abbrev pnU:=c (my 3 63 35) (a pjM plJ)
abbrev pnV:=my 3 63 49
abbrev GD:=my 3 63 14
abbrev pnW:=c pnV (c GD (b GD GD))
abbrev pnX:=h EQ (g fI fI)
abbrev pnY:=z pnX pnX
abbrev GF:=mz 3 7 2
abbrev GG:=T 0 jZ jZ
abbrev GH:=a qG qG
abbrev pnZ:=f j3 j3
abbrev pn0:=c rS rS
abbrev GI:=b e4 c4
abbrev pn1:=i GI pnZ
abbrev pn2:=C 9 (C 6 pnY pnY) (C 9 (a (a (T 0 (c GF (b GF GF)) qH) (a GG GG)) (a GH GH)) (A 5 (l (a (i e4 pnZ) (f pn0 pn0)) (e hF GH)) (h (e pfK (a GG qH)) (g pn1 pn1))))
abbrev pn3:=my 15 63 21
abbrev GJ:=mz 62 63 35
abbrev pn4:=b GJ GJ
abbrev pn5:=b pn4 pn4
abbrev pn6:=b GJ pn5
abbrev pn7:=B 31 (B 37 GA GA) uE
abbrev pn8:=B 210 (G 42 (b (B 6 (b GC GC) (B 6 GC (C 6 (b pnQ pnQ) (l pnR pnR)))) (d pnT pnT)) (b (b (C 21 (C 21 (d (e pnU (c pnV pnU)) (d pnW pnW)) pn2) (C 21 (b pn3 (b (mz 15 63 5) pn3)) pn2)) pn5) (b pn6 pn6))) (B 105 pn7 pn7)
abbrev pn9:=D 258 pn8 pn8
abbrev GK:=A 1032 (F 270 (D 217 (B 130 pnB pnB) (G 112 (D 35 (B 35 kX kX) (B 35 tS pnD)) (L 56 pnG pnG))) (D 135 pnO pnO)) (F 516 pn9 pn9)
abbrev GM:=u EG EG
abbrev GN:=my 15 31 19
abbrev GO:=y GM (b pg8 (b GN (b GN GN)))
abbrev GP:=D 9 (B 4 GM GM) GO
abbrev poA:=A 35 (F 17 GP GP) (F 18 GP (D 9 GO GO))
abbrev poB:=F 1 Cw (d (c c3 c9) An)
abbrev GQ:=my 9 15 6
abbrev uF:=b GQ GQ
abbrev poC:=f (x poB poB) (b uF uF)
abbrev poD:=s oU gB
abbrev poE:=f poD poD
abbrev poF:=a (e s1 EF) PP
abbrev poG:=e (a WX (a Dw Dw)) (b poF poF)
abbrev uG:=g pjI qW
abbrev poH:=my 5 31 20
abbrev poI:=a rU rU
abbrev poJ:=k (e uG (b poH (b poH (a (a nJ CM) poI)))) (E 2 uG (n uG uG))
abbrev poK:=F 8 (F 5 (u poC poC) (W (G 3 (c poE poE) pbB) (n poG poG))) (B 4 poJ poJ)
abbrev GR:=my 35 62 32
abbrev poL:=u (my 4 31 16) Fu
abbrev poM:=m poL poL
abbrev poN:=C 9 (v poM poM) (C 5 pe4 Zp)
abbrev GS:=l (c g4 g4) (c hF (a n3 n3))
abbrev GU:=my 5 31 6
abbrev poO:=k (k GS (q (my 3 31 25) GS)) (d GS (b GU (b GU GU)))
abbrev GV:=mz 31 35 16
abbrev poP:=b GV GV
abbrev GW:=b poP poP
abbrev poQ:=mz 31 69 16
abbrev poR:=b poQ poQ
abbrev poS:=b poR poR
abbrev poT:=b poS poS
abbrev lZ:=my 17 62 32
abbrev poU:=a ZU hE
abbrev poV:=n poU poU
abbrev poW:=d (h poV poV) (b EA EA)
abbrev poX:=C 8 (B 17 lZ (B 17 lZ (B 17 lZ (B 17 lZ (B 17 lZ poN))))) (B 4 poW poW)
abbrev uH:=my 5 62 33
abbrev poY:=b uH uH
abbrev poZ:=b sI sI
abbrev po0:=b poZ poZ
abbrev GX:=mz 31 34 15
abbrev po1:=b GX (b GX GX)
abbrev GY:=f plX (b po1 po1)
abbrev uI:=a iX iX
abbrev po2:=j f4 zC
abbrev po3:=d po2 po2
abbrev po4:=f (d (j paY (f kK kK)) (b (a iY iY) uI)) (b po3 po3)
abbrev po5:=x po4 po4
abbrev po6:=u po5 po5
abbrev po7:=b E5 lF
abbrev uJ:=a (e b1 hI) (b po7 po7)
abbrev po8:=my 9 62 28
abbrev po9:=B 9 lG (B 9 lG (k (p tJ tJ) (p po8 (p po8 pbV))))
abbrev ppA:=B 9 lG po9
abbrev GZ:=B 9 uJ ppA
abbrev ppB:=a (a (s (c bU NB) (b d1 d1)) sY) hE
abbrev ppC:=my 10 31 16
abbrev ppD:=a (b ppC ppC) s0
abbrev ppE:=d (g ppB ppB) (b ppD ppD)
abbrev ppF:=u ppE ppE
abbrev ppG:=C 9 (D 4 ppF ppF) (B 9 tL ppA)
abbrev ppH:=my 7 62 39
abbrev ppI:=n lK lK
abbrev G0:=e lJ (b FS FS)
abbrev ppJ:=n lJ lJ
abbrev ppK:=o (m ppJ ppJ) G0
abbrev ppL:=a (a ZT sY) hE
abbrev ppM:=n ppL ppL
abbrev ppN:=m ppM ppM
abbrev ppO:=F 18 (C 10 (m (B 7 ppH (B 7 ppH (w EY (h ppI ppI)))) (g G0 G0)) (A 5 ppK ppK)) (C 8 (A 5 sC sC) (v ppN ppN))
abbrev ppP:=my 14 31 13
abbrev ppQ:=my 2 31 13
abbrev ppR:=q (a cG (c ppQ ppQ)) Ff
abbrev ppS:=mz 31 32 16
abbrev ppT:=f (b ppS ppS) (f E4 E4)
abbrev ppU:=f (B 6 pk8 (C 6 (a sO (b ppP ppP)) (k ppR ppR))) (b ppT ppT)
abbrev ppV:=b (mz 7 70 7) (my 7 70 70)
abbrev uK:=b ppV ppV
abbrev ppW:=c uK uK
abbrev G1:=c ppW ppW
abbrev ppX:=b tT tU
abbrev ppY:=b tT (b ppX ppX)
abbrev ppZ:=a ppY ppY
abbrev pp0:=b GR GR
abbrev G2:=mz 31 70 15
abbrev pp1:=b G2 G2
abbrev pp2:=d tV pp1
abbrev uL:=b pp2 pp2
abbrev pp3:=b (F 14 (b (F 14 Yu pnF) pp0) (B 7 Fj Fj)) uL
abbrev pp4:=b uL uL
abbrev G3:=b pp3 pp4
abbrev pVV:=C 269 (A 195 (D 138 (B 69 (C 69 poA poA) (b (F 35 (F 17 poK poK) (b (B 35 GR (C 18 poN (A 9 poO poO))) (f GW GW))) (d poT poT))) EL) (D 80 (B 65 (F 25 EO EO) (B 15 (F 25 poX poX) (y (F 5 tA tA) (f (d (d (c (y uH (y uH (A 5 Z6 (a pkI poI)))) (b poY poY)) lC) ER) (b sI po0))))) paM)) (A 105 (L 113 (O 34 (B 17 (b GY GY) (E 9 (v po6 po6) GZ)) (D 17 ppG (B 17 GY ppG))) (B 27 (B 12 (B 37 ppO ppO) (B 12 (ml 62 62 0 1801 0 33) (B 6 ppU ppU))) (F 18 (E 9 (b uJ uJ) (D 9 uJ (B 9 tL po9))) (D 9 GZ GZ)))) (D 70 (B 35 (d (d (c (b (e e3 (d o7 o7)) (d uK uK)) G1) (c G1 G1)) (b ppZ ppZ)) G3) (B 35 G3 G3)))
abbrev pp5:=my 2 35 7
abbrev pp6:=c sL (c pp5 pp5)
abbrev pp7:=o pp6 pp6
abbrev pp8:=b (B 7 GV (w Ej (m pp7 pp7))) GW
abbrev pp9:=A 7 pp8 pp8
abbrev pqA:=B 14 pp9 pp9
abbrev pqB:=B 28 pqA pqA
abbrev pqC:=b G2 pp1
abbrev uM:=my 2 70 56
abbrev uN:=b fU iC
abbrev pqD:=q oW (h (g b9 z2) (g jA jA))
abbrev pqE:=E 6 (a sL oW) (l pqD pqD)
abbrev pqF:=e gH (e gH (e gH (b (my 5 35 14) (mz 5 35 2))))
abbrev pV0:=A 63 (C 56 pqB pqB) (B 28 (B 35 (d (d p6 (d Bh Bh)) (b pqC pqC)) pp3) (b (b (C 14 (C 7 (C 7 (e uM (e uM (e uM (e uM (a (a (a bX uN) Ee) (b (mz 3 36 1) (my 3 36 12))))))) pqE) (C 7 (a pqF pqF) pqE)) (A 7 sM sM)) uL) pp4))
abbrev G4:=a (a gM a0) nT
abbrev pqG:=e (g N3 QZ) (e G4 (c G4 G4))
abbrev pqH:=i bA (j d2 (f BR BR))
abbrev pqI:=d (c R1 eG) (a pqH (f BQ BQ))
abbrev pqJ:=mz 15 17 6
abbrev pqK:=h QM (h (b pqJ pqJ) (F 2 uF (f (d (E 2 d4 (T 2 aO Ga)) g9) pbQ)))
abbrev uO:=c (c j9 j9) jM
abbrev pqL:=a (i oV oU) uO
abbrev pqM:=c n2 n2
abbrev pqN:=c (h (c (a (g b9 jA) oZ) (e (mz 2 34 2) a9)) (g pqL pqL)) (a (b (my 4 34 31) (a pqM pqM)) (a PG AH))
abbrev pqO:=k pqN pqN
abbrev pqP:=my 4 6 0
abbrev G5:=f aP (b pqP pqP)
abbrev pqQ:=f G5 G5
abbrev pqR:=f (e b8 NZ) bK
abbrev pqS:=h zK (g pqR pqR)
abbrev pqT:=mz 15 18 5
abbrev pqU:=a (f (e hA XV) EV) (b pqT pqT)
abbrev pqV:=c cX pjH
abbrev pqW:=f c2 c2
abbrev pqX:=Z 1 0 0 (U (V iN)) dT
abbrev pqY:=d pqX f5
abbrev pqZ:=a (s pqW xQ) (b pqY pqY)
abbrev pq0:=f (n (e iC e2) (Z 9 1 0 (U (V (U Ca))) cW)) (c oD oD)
abbrev pq1:=h (f (b jR pqV) (d pqZ pqZ)) (F 1 pq0 pq0)
abbrev pq2:=a i9 a0
abbrev pq3:=a (g eE pq2) bV
abbrev G6:=a bV pJ
abbrev pq4:=a Q5 G6
abbrev pq5:=d (g (n pq3 pq3) (c Bq (a eG eG))) (c pq4 pq4)
abbrev pq6:=p pq5 pq5
abbrev pq7:=g fL DP
abbrev pq8:=d (o pq7 pq7) Zi
abbrev pq9:=my 3 62 26
abbrev prA:=b pq9 pq9
abbrev prB:=my 9 62 26
abbrev G7:=k (h pq8 pq8) (d (k prA (d (g paE pcU) prA)) (b prB prB))
abbrev prC:=B 21 (C 21 (C 12 (v (b (w (e (a (g oX oN) bV) (e (my 2 70 60) (a (a (e (my 2 14 11) (i aT (b Df Wa))) (b (mz 4 20 1) (my 4 20 5))) (b (mz 4 36 1) (my 4 36 9))))) (h pqG pqG)) (a pqI pqI)) (u pqK pqK)) (A 6 pqO pqO)) (C 12 (v (b (w (a (a (f pa6 G5) (a pqQ pqQ)) (e qR (e qR Rj))) (h pqS pqS)) (a pqU pqU)) (h pq1 pq1)) (C 6 pq6 pq6))) (A 7 (B 14 pd2 (F 7 G7 G7)) (f (b G7 pp0) po0))
abbrev prD:=a pe8 b0
abbrev prE:=f (d (h (d fL fL) (o prD prD)) Ez) lF
abbrev G8:=my 10 31 15
abbrev prF:=b G8 G8
abbrev uP:=b prF prF
abbrev prG:=my 20 31 15
abbrev prH:=b prG prG
abbrev prI:=d (a pm7 f9) uI
abbrev prJ:=mz 31 36 15
abbrev prK:=b prJ prJ
abbrev prL:=mz 6 35 2
abbrev prM:=a Fi (b prL prL)
abbrev prN:=g f6 (a jA cS)
abbrev prO:=mz 4 35 2
abbrev prP:=a G6 G6
abbrev prQ:=d qF qF
abbrev prR:=mz 16 17 8
abbrev prS:=n g5 g5
abbrev prT:=h (d prQ prQ) (h (b prR prR) (F 2 FZ (d (m DQ prS) F1)))
abbrev G9:=B 119 (B 63 prC prC) (B 49 Fm (B 14 Fl (C 7 (h (g (u prE prE) (f (d (g g1 (a (t (e e4 j3) NU) (b bK bK))) uP) (b prH prH))) (a (f (F 2 Gd (x prI prI)) (b lF lF)) (b prK prK))) (b (w (k (e (my 2 140 133) (a prM prM)) (d (g (g prN prN) (a (g f6 Oq) (b prO prO))) (c prP prP))) (h prT prT)) (a tV tV)))))
lemma p2L:Aug 62 557 616 17253 0 0 0:=F 13808 pUQ (F 7056 (C 3376 pmP pmP) (F 3498 (C 1779 GK GK) (C 1719 GK (A 910 pVV (E 490 (B 245 pV0 G9) (D 245 G9 G9))))))
abbrev prU:=T 0 a3 m4
abbrev prV:=d prU prU
abbrev prW:=my 13 15 6
abbrev prX:=b Ev Zj
abbrev prY:=b (f (f (d (T 1 a3 xA) (a LF lI)) (d prV prV)) (b prW prW)) (f (d (c prX prX) (b (mz 7 15 4) gY)) (b (mz 13 15 7) pjR))
abbrev prZ:=b (b BJ BJ) RQ
abbrev pr0:=b P5 RT
abbrev Ha:=my 7 15 10
abbrev Hb:=c gE sV
abbrev pr1:=b gE gE
abbrev Hc:=c pr1 pr1
abbrev Hd:=d Hb Hc
abbrev He:=my 7 15 6
abbrev pr2:=d (d Hb Hb) (b He (b He He))
abbrev Hf:=a As (e d8 uN)
abbrev Hg:=my 11 15 6
abbrev pr3:=b Hg Hg
abbrev pr4:=my 15 22 11
abbrev pr5:=b kC kC
abbrev pr6:=a BE BE
abbrev pr7:=n Gz c3
abbrev Hh:=E 1 c9 pr7
abbrev pr8:=mz 8 11 2
abbrev Hi:=b pr8 pr8
abbrev uQ:=o pr6 (a (f Hh (b (mz 6 8 3) qX)) Hi)
abbrev l0:=r aI a3
abbrev pr9:=d l0 l0
abbrev psA:=mz 15 22 6
abbrev Hj:=a (f (f (F 1 Yx (f (e d6 dT) fC)) (d pr9 pr9)) pr3) (b psA psA)
abbrev psB:=mz 15 44 7
abbrev psC:=b psB psB
abbrev psD:=b psC psC
abbrev psE:=a (e d6 Ox) uN
abbrev psF:=y (mz 15 22 7) (F 2 (k Hf Qn) (m Hf (o psE psE)))
abbrev hP:=my 13 15 8
abbrev Hk:=b hP hP
abbrev Hl:=b Hk Hk
abbrev psG:=b hP Hl
abbrev psH:=b hP (b psG psG)
abbrev psI:=s psH psH
abbrev Hm:=c (B 10 (b Hj psD) (b (A 5 psF psF) psD)) (a psI psI)
abbrev Hn:=A 11 Hm Hm
abbrev Ho:=A 22 Hn Hn
abbrev psJ:=A 88 (A 44 (A 22 (A 11 (F 5 (z (x prY prY) (p (f (d (j prZ pr0) (b Ha (b Ha (b Ha Gy)))) (e BN (j (i (f nQ nQ) prZ) (e (e d4 g9) pr0)))) (f (e (b (p Qk (l r6 (f gN ph5))) (d pX pX)) (b Hd Hd)) (b pr2 pr2)))) (L 2 (b (f (p (my 11 15 9) (k Hf (k hB Qm))) (b Hg pr3)) (i bB p4)) (u (b pr4 pr5) (u pr5 (x uQ uQ))))) Hm) Hn) Ho) (A 44 Ho Ho)
abbrev psK:=my 2 87 2
abbrev psL:=my 2 12 0
abbrev psM:=my 2 23 2
abbrev psN:=my 2 44 2
abbrev psO:=a (a (a d8 (c psL psL)) (c psM psM)) (c psN psN)
abbrev psP:=mz 2 43 1
abbrev psQ:=c psP psP
abbrev Hp:=T 1 aI Z8
abbrev psR:=r Hp a4
abbrev Hq:=mz 2 22 1
abbrev bP:=c Hq Hq
abbrev Hr:=a psR bP
abbrev psS:=T 1 aI (r d7 bE)
abbrev psT:=r psS a4
abbrev Hs:=a psT bP
abbrev Ht:=mz 2 44 1
abbrev fM:=c Ht Ht
abbrev Hu:=g (g psQ Hr) (a Hs fM)
abbrev psU:=i bS aK
abbrev psV:=a psU cN
abbrev cL:=a aB aB
abbrev Hv:=a psU h8
abbrev psW:=g aA Hv
abbrev psX:=a dQ dQ
abbrev psY:=r psX a4
abbrev Hw:=a Hp a4
abbrev uR:=a aT aE
abbrev psZ:=a uR uR
abbrev Hx:=a psZ psZ
abbrev uS:=r eT a3
abbrev uT:=a (a (r uS a4) bP) Hx
abbrev Hy:=my 2 87 81
abbrev ps0:=mz 2 21 1
abbrev ps1:=c d6 fZ
abbrev uU:=a (T 1 aI ps1) a4
abbrev ps2:=a uU bP
abbrev ps3:=a (a psX a4) bP
abbrev ps4:=a nU kT
abbrev Hz:=a ps4 ps4
abbrev uV:=a Hz Hz
abbrev HA:=a ps3 uV
abbrev HB:=c HA HA
abbrev ps5:=t BO dN
abbrev ps6:=mz 4 22 1
abbrev l1:=d aB (b ps6 ps6)
abbrev ps7:=a l1 l1
abbrev ps8:=i fQ qS
abbrev ps9:=mz 5 22 2
abbrev HC:=d aB (b ps9 ps9)
abbrev ptA:=a (g (d bL (d bL gL)) (d (E 1 (my 2 12 11) (a bU aC)) (a ps8 ps8))) HC
abbrev ptB:=m (a (a (a (f (f GI eU) ps5) o2) l1) ps7) (g ptA ptA)
abbrev ptC:=r q1 q1
abbrev ptD:=e dK gV
abbrev ptE:=b ptD ptD
abbrev HD:=f j4 j4
abbrev HF:=a HD HD
abbrev uW:=a aI dG
abbrev l2:=a uW uW
abbrev HG:=a b6 b6
abbrev ptF:=a (e yR a8) (e (my 2 12 9) HG)
abbrev ptG:=a (g jP (d (a (e d6 cN) gC) HG)) HC
abbrev ptH:=mz 8 11 3
abbrev ptI:=b ptH ptH
abbrev ptJ:=mz 8 22 3
abbrev HH:=b ptJ ptJ
abbrev ptK:=a (a (f (f iQ eU) N9) ptI) HH
abbrev HI:=m (a Ul (a kH pr6)) (g ptK ptK)
abbrev ptL:=d l1 q5
abbrev ptM:=a t3 t3
abbrev ptN:=my 7 8 4
abbrev ptO:=b ptN ptN
abbrev ptP:=f b0 ptO
abbrev ptQ:=d (g m7 (d Hv ptM)) (a ptP ptP)
abbrev HJ:=mz 15 23 7
abbrev ptR:=b HJ HJ
abbrev HK:=mz 15 45 7
abbrev ptS:=b HK HK
abbrev HL:=b HK (b ptS ptS)
abbrev HN:=y (A 5 (u (m (a (e (a uU l2) (a ptF ptF)) ps7) (g ptG ptG)) HI) (u ptB (h (a ptL ptL) (g ptQ ptQ)))) (a (a (a (f (E 5 qN RO) j4) (b HJ (b ptR ptR))) HL) (a HL HL))
abbrev l3:=A 30 (A 15 (b (y (C 5 (E 5 (a (c psK psK) psO) (q Hu (h (a (a (g aA psV) aB) cL) (h cL (g psW psW))))) (w (c (g (a (a psY bP) fM) (a (a Hw bP) Hx)) (a (a psQ Hx) uT)) (W Hu Hu))) (l (d (d (W Hy (g (g (c ps0 ps0) uU) ps2)) (e Hy (c Hy HA))) (d HB HB)) ptB)) (a (a (a (f (f (b xS (e nP (e nP ptC))) (c ptE ptE)) j4) HD) HF) (a HF HF))) HN) (A 15 HN HN)
abbrev ptT:=E 175 l3 psJ
abbrev ptU:=mz 7 22 2
abbrev ptV:=mz 7 44 2
abbrev ptW:=mz 4 21 2
abbrev ptX:=b ptW ptW
abbrev HO:=f dY dY
abbrev ptY:=mz 4 11 2
abbrev l4:=b ptY ptY
abbrev HQ:=mz 15 175 7
abbrev ptZ:=my 2 43 0
abbrev pt0:=my 2 11 0
abbrev pt1:=my 2 22 0
abbrev pt2:=e (a (c ptZ ptZ) (a (a (T 0 Ve cD) (c pt0 pt0)) (c pt1 pt1))) (a (a (a gI (a dN fB)) s5) (a s5 s5))
abbrev HR:=my 3 87 76
abbrev pt3:=a bU eM
abbrev pt4:=a pt3 aV
abbrev uX:=a kL bH
abbrev pt5:=a uX aV
abbrev uY:=a CW (a bH bH)
abbrev uZ:=a aH bO
abbrev pt6:=a uZ uZ
abbrev HS:=a pt6 pt6
abbrev pt7:=my 7 11 10
abbrev pt8:=b pt7 (b pt7 (j bX pl7))
abbrev pt9:=b (a (f (c paX eM) nX) (f nX nX)) (a pt8 pt8)
abbrev puA:=g pt9 pt9
abbrev puB:=a FX Cn
abbrev puC:=mz 2 45 1
abbrev dA:=mz 2 23 1
abbrev puD:=mz 2 88 1
abbrev puE:=c puD puD
abbrev puF:=a (a (a (a bL a4) bP) fM) puE
abbrev puG:=d (h (a (a puB puB) (c puC puC)) (h (a (a qD Cn) (c dA dA)) (a (a (a Ae a3) a4) bP))) (e (my 2 175 90) (d puF puF))
abbrev puH:=u puG puG
abbrev HT:=f qL jY
abbrev puI:=d kJ kJ
abbrev HU:=mz 7 11 3
abbrev l5:=b HU (b HU HU)
abbrev puJ:=a l5 l5
abbrev puK:=c rW (b rW rW)
abbrev HV:=c puK puK
abbrev HW:=f HV HV
abbrev puL:=a (a (t eM HV) HW) (a HW HW)
abbrev HX:=a ps2 fM
abbrev puM:=b (my 6 44 44) (mz 6 44 6)
abbrev puN:=a (j b4 (d eX eX)) gJ
abbrev HY:=mz 6 6 6
abbrev HZ:=b HY nW
abbrev puO:=a (a (i b6 (f i3 i3)) (f HZ HZ)) (b gZ CD)
abbrev puP:=d pqV piN
abbrev H0:=f puP puP
abbrev puQ:=B 4 (k (a (a (a (c (p (my 6 11 9) (G 3 w1 HT)) (b puI puI)) (b l5 l5)) (b puJ puJ)) (b puL puL)) (c (b (m HX (o HX HX)) (a puM (a puN puN))) (a puO puO))) (B 4 (a (a (b pr4 kC) H0) (a H0 H0)) (u HI HI))
abbrev puR:=j (e lR (c lR eM)) pf7
abbrev puS:=a qB qB
abbrev aX:=b (mz 3 22 3) (my 3 22 22)
abbrev H1:=c aX aX
abbrev u0:=c H1 H1
abbrev puT:=c u0 u0
abbrev puU:=o (a YQ (j bX (f Gx Gx))) (a (f pkM phM) Hi)
abbrev puV:=c jR (b pQ pQ)
abbrev puW:=e g1 (c e8 puV)
abbrev puX:=f puW puW
abbrev puY:=u (a (F 3 (f Uu (b Aq Aq)) (F 3 (b puR puR) (c (p (my 6 12 11) (G 3 (e dH nV) (O 3 aP OV))) (b puS puS)))) (d (c gZ (b gZ Uv)) puT)) (b (g puU puU) (a puX puX))
abbrev puZ:=b Cv Cv
abbrev pu0:=my 3 44 9
abbrev u1:=r l0 l0
abbrev pu1:=g (e eP (e eP gL)) (d (E 1 (my 2 12 10) Hv) ptM)
abbrev pu2:=p (b (g uQ uQ) puZ) (b (p (my 15 44 22) (m (o (b pu0 pu0) (a (a (a B6 (f z1 z1)) l4) (d u1 u1))) (g pu1 pu1))) puZ)
abbrev pu3:=A 10 (A 5 puY puY) (A 5 pu2 pu2)
abbrev pu4:=A 40 (A 20 (B 15 (b (h (p (mz 15 87 7) (k (a (a (b (my 7 21 12) (mz 7 21 4)) (b ptU ptU)) (b ptV ptV)) (d (h (g ptX (a (a B6 HO) l4)) (n Hr Hr)) HB))) (u (mz 15 88 7) (g Hj Hj))) (b HQ (b HQ HQ))) (E 8 (v (z pt2 (p pt2 (q (b HR HR) (q HR (c (h (g Ck pt4) (g pt5 pt5)) (a (a Ck uY) HS)))))) (h puA puA)) (D 4 puH puH))) (A 10 puQ puQ)) (A 20 pu3 pu3)
abbrev pu5:=E 140 l3 (D 80 l3 pu4)
abbrev l6:=my 3 703 605
abbrev pu6:=a aA uZ
abbrev pu7:=a kJ kJ
abbrev H2:=a pu7 pu7
abbrev pu8:=a uY aX
abbrev pu9:=a pu8 HS
abbrev pvA:=a (i bS aA) aV
abbrev H3:=a (a (a pvA aX) H2) pu9
abbrev l7:=h (g (a (a (a pu6 aX) H2) pu9) H3) (g H3 H3)
abbrev pvB:=z l7 l7
abbrev pvC:=C 12 (q l6 (q l6 (q l6 (z l6 (p l6 l7))))) (C 6 pvB pvB)
abbrev H4:=mz 3 21 1
abbrev pvD:=c H4 (b H4 H4)
abbrev pvE:=c AY AY
abbrev pvF:=i pT (s pvE pvE)
abbrev pvG:=f g3 g3
abbrev pvH:=my 3 14 0
abbrev pvI:=a pvG (d a6 (b pvH pvH))
abbrev pvJ:=b pvI pvI
abbrev hQ:=a nC aC
abbrev H5:=a hQ hQ
abbrev l8:=e psO (a (e (my 2 44 41) (a aB H5)) (a (e (my 2 20 19) Uk) (a f0 oE)))
abbrev pvK:=a (a (a (b (my 6 21 7) (c pvD pvD)) (a pvF pvF)) (a pvJ pvJ)) (b l8 l8)
abbrev H6:=i aL aA
abbrev pvL:=a H6 H6
abbrev H7:=a pvL pvL
abbrev pvM:=a (a pt3 hQ) aB
abbrev pvN:=a (a aA aV) aB
abbrev pvO:=a H7 H7
abbrev pvP:=my 3 175 10
abbrev pvQ:=b pvP pvP
abbrev H8:=a pvA aB
abbrev pvR:=a H8 cL
abbrev u2:=a pvR pvO
abbrev H9:=my 6 88 83
abbrev pvS:=b H9 (b H9 H9)
abbrev pvT:=b (E 2 u2 (n u2 u2)) (a pvS pvS)
abbrev hR:=a b7 aP
abbrev pvU:=a uX hR
abbrev pvV:=a pvU aB
abbrev Ia:=a pvV cL
abbrev pvW:=my 3 352 20
abbrev pvX:=d (g (g Ia Ia) u2) (b pvW pvW)
abbrev pvY:=my 3 6 0
abbrev pvZ:=b pvY pvY
abbrev pv0:=d aP pvZ
abbrev pv1:=my 3 22 0
abbrev pv2:=a (a (i dT pvG) (a pv0 pv0)) (d aB (b pv1 pv1))
abbrev pv3:=a (a l8 l8) (a l8 (a pv2 pv2))
abbrev pv4:=b pvX pv3
abbrev Ib:=mz 3 11 2
abbrev pv5:=b Ib Ib
abbrev l9:=c Ib pv5
abbrev u3:=a l9 l9
abbrev u4:=r j0 fA
abbrev Ic:=a u4 l9
abbrev Ie:=a Ic u3
abbrev If:=mz 5 87 3
abbrev Ig:=a kL cN
abbrev pv6:=h aX (g Ig Ig)
abbrev pv7:=a Ic Ic
abbrev dB:=b (mz 3 44 3) (my 3 44 44)
abbrev Ih:=a (a psV aV) aX
abbrev pv8:=g (h dB pv6) (a Ih dB)
abbrev Ii:=a (a (a H6 aV) aX) dB
abbrev hS:=b (mz 3 88 3) (my 3 88 88)
abbrev Ij:=a j0 fA
abbrev pv9:=a Ij Ij
abbrev pwA:=a B4 (a fA fA)
abbrev pwB:=a pwA pwA
abbrev Ik:=A 6 (q (a (a (a (r (a j0 j0) l9) u3) (a u3 u3)) (a Ie Ie)) (q (my 3 175 171) (l (b If (b If If)) (c (g pv6 (a (a Ig aV) aX)) (a pv7 pv7))))) (k (c pv8 (a Ii hS)) (c pv8 (a (a (a pv9 pv9) Ie) (a pwB pwB))))
abbrev pwC:=a CA aV
abbrev pwD:=b (my 3 11 10) uZ
abbrev pwE:=a (c (my 3 22 11) aB) (a pwD pwD)
abbrev pwF:=a (b (my 3 87 75) (a (a pwC aX) H2)) (a pwE pwE)
abbrev mA:=r q1 fA
abbrev pwG:=a mA mA
abbrev pwH:=a (r mA mA) (a u4 u4)
abbrev pwI:=my 3 11 8
abbrev pwJ:=e (a hR aV) (a (e pwI (e pwI (i c4 (i c4 (e dS cZ))))) l5)
abbrev pwK:=a pwJ pwJ
abbrev pwL:=a pwK pwK
abbrev Il:=X 0 0 0 HY (V HY)
abbrev hT:=b gZ CC
abbrev pwM:=a (a (j qA Il) gJ) hT
abbrev pwN:=b (d (g (g Ih Ih) (a (a pvU aX) dB)) (a Ii Ii)) (a (d uT (d uT uT)) (a pwM pwM))
abbrev Im:=H 3 aL dX
abbrev pwO:=O 3 rS (q c4 (p yQ Im))
abbrev Io:=mz 5 11 3
abbrev u5:=b Io (b Io Io)
abbrev u6:=a u5 u5
abbrev u7:=a u6 u6
abbrev pwP:=a u7 u7
abbrev u8:=b fS Db
abbrev u9:=a u8 u8
abbrev pwQ:=i bY u8
abbrev pwR:=a u9 (a u8 pwQ)
abbrev pwS:=a (a u9 (i bY pwQ)) pwR
abbrev Ip:=mz 5 45 3
abbrev pwT:=b Ip Ip
abbrev pwU:=B 9 (k pwN pwN) (d (a (a (a (a (G 6 (z (mz 5 6 2) (c FN pT)) (z pwO pwO)) (c u5 u5)) (c u6 u6)) (c u7 u7)) (c pwP pwP)) (e (my 5 176 107) (a (a pwS pwS) (a (a (a u9 u9) pwR) (c Ip (b pwT pwT))))))
abbrev pwV:=D 57 (A 9 (A 6 (q pvK (c (c (c (h (a (a (g aA uX) aB) H7) (g pvM pvM)) (a (a pvN cL) pvO)) (c pvQ pvQ)) pvK)) (k pvT pvT)) (k (z pvX pv4) (z pv3 pv4))) (A 30 (D 9 (B 9 Ik Ik) (b Ik (a (e pwF (c (a (a (a (a ptC Ij) (r mA u4)) (a pwG pwG)) (a pwH pwH)) pwF)) (a pwL pwL)))) (A 15 pwU pwU))
abbrev pwW:=D 75 pvC pwV
abbrev Iq:=a l0 a4
abbrev bD:=a l2 Iq
abbrev mB:=a bD bD
abbrev pwX:=a (a (a psY u1) bD) mB
abbrev pwY:=a uS uS
abbrev vA:=g pwX (a (a (a psR pwY) bD) mB)
abbrev pwZ:=my 5 351 49
abbrev pw0:=n vA vA
abbrev pw1:=a Qg s9
abbrev pw2:=a (t b5 aM) phC
abbrev pw3:=a pw2 pw2
abbrev pw4:=a pw3 pw3
abbrev pw5:=my 2 88 77
abbrev pw6:=my 2 22 3
abbrev pw7:=my 2 10 1
abbrev Ir:=a (c pw6 pw6) (a (c pw7 pw7) (a cD BO))
abbrev pw8:=a gL oE
abbrev eB:=a (a a8 HG) pw8
abbrev pw9:=e Ir eB
abbrev Is:=a pw9 pw9
abbrev It:=a eB eB
abbrev pxA:=a (a (a psT pwY) bD) mB
abbrev pxB:=m (a (a (e (my 2 44 36) (a uY uY)) eB) It) (n pxA pxA)
abbrev pxC:=D 60 l3 l3
abbrev pxD:=a Iq Iq
abbrev vB:=a uV uV
abbrev Iu:=g (g (a (a ps3 bD) (a pxD pxD)) (a (a Hs uV) vB)) (a (a (a (a Hw Hz) bD) vB) (a vB vB))
abbrev pxE:=W Iu Iu
abbrev pxF:=my 2 43 2
abbrev pxG:=my 2 88 10
abbrev pxH:=my 2 176 17
abbrev pxI:=my 3 352 33
abbrev mC:=a H5 H5
abbrev hU:=a (a aB (a hR hR)) mC
abbrev pxJ:=a pvR hU
abbrev Iv:=mz 4 12 2
abbrev vC:=b Iv Iv
abbrev hV:=c f0 vC
abbrev mD:=mz 4 44 2
abbrev vD:=b mD mD
abbrev hW:=c vD eB
abbrev pxK:=b (mz 9 44 9) (my 9 44 44)
abbrev pxL:=b pxK pxK
abbrev vE:=c hS hS
abbrev mE:=my 2 12 6
abbrev mF:=g a8 (c (r ps1 a3) (c q8 mE))
abbrev vF:=g mF mF
abbrev pxM:=u mD vF
abbrev pxN:=h pxM pxM
abbrev Iw:=D 4 vE pxN
abbrev pxO:=b (mz 7 88 7) (my 7 88 88)
abbrev pxP:=v (a (h (d (c qZ rZ) C5) (f (e (g (x eL tQ) (n (my 3 7 6) (i qP (c AN bH)))) (j t8 (d kN kN))) (f hV (b x7 x7)))) (d hW pxL)) (d Iw (b pxO pxO))
abbrev pxQ:=B 6 pxP pxP
abbrev Ix:=W vD vF
abbrev pxR:=b (mz 9 176 9) (my 9 176 176)
abbrev pxS:=d (v (h hW Ix) (h Ix Ix)) (b pxR pxR)
abbrev pxT:=B 6 pxS pxS
abbrev pxU:=E 1 (my 2 44 38) H8
abbrev Iy:=a pxU eB
abbrev pxV:=a Iy It
abbrev Iz:=i a2 gC
abbrev IA:=a (n Iz Iz) (c l4 l4)
abbrev pxW:=mz 4 23 2
abbrev pxX:=b pxW pxW
abbrev IB:=c pxX pxX
abbrev pxY:=mz 4 45 2
abbrev vG:=b pxY pxY
abbrev IC:=c vG vG
abbrev pxZ:=mz 4 90 2
abbrev ID:=b pxZ pxZ
abbrev IE:=c ID ID
abbrev px0:=E 2 pxV (a (a (a IA IB) IC) IE)
abbrev px1:=O 7 lP (E 7 lP Vw)
abbrev px2:=b (mz 7 11 7) (my 7 11 11)
abbrev IF:=b (mz 7 22 7) (my 7 22 22)
abbrev px3:=a (a px1 (b px2 px2)) (b IF IF)
abbrev px4:=b (mz 7 45 7) (my 7 45 45)
abbrev px5:=b (mz 7 89 7) (my 7 89 89)
abbrev px6:=b px5 px5
abbrev px7:=b (mz 7 178 7) (my 7 178 178)
abbrev px8:=b px7 px7
abbrev px9:=C 7 (l px0 px0) (a (a (a px3 (b px4 px4)) px6) px8)
abbrev pyA:=B 13 px9 px9
abbrev pyB:=B 100 (C 5 (w pxE pxE) (C 5 (a (c (ml 2 351 0 69 317 0) (a (a (a (c pxF pxF) Ir) (c pxG pxG)) (c pxH pxH))) (b pxI pxI)) (q Iu (h (g (a (a (a pwC aB) cL) hU) (a Ia hU)) (g pxJ pxJ))))) (A 52 (A 24 (D 12 pxQ pxQ) (D 12 pxT pxT)) (D 26 pyA pyA))
abbrev pyC:=mz 16 351 8
abbrev pyD:=a (a (a uX hQ) aX) dB
abbrev pyE:=h (g (a (b (mz 3 43 3) (my 3 43 43)) pu8) (a (a pt4 aX) HS)) (g pyD pyD)
abbrev IG:=z pyE pyE
abbrev pyF:=mz 4 16 1
abbrev pyG:=mz 4 24 1
abbrev pyH:=mz 4 44 1
abbrev pyI:=my 4 88 22
abbrev IH:=mz 4 88 1
abbrev pyJ:=mz 4 176 1
abbrev pyK:=B 18 (b pyC pyC) (C 6 (C 6 IG IG) (d IG (a (a (a (a (i fV (b (my 4 16 4) (b pyF pyF))) (b (my 4 24 6) (b pyG pyG))) (b (my 4 44 11) (b pyH pyH))) (b pyI (b IH IH))) (b (my 4 176 44) (b pyJ pyJ)))))
abbrev pyL:=a aH f7
abbrev pyM:=b C4 C4
abbrev II:=c pyM pyM
abbrev vH:=s (x (f bC ptO) (d (x g0 rQ) (c pyL pyL))) II
abbrev pyN:=L 1 vH vH
abbrev pyO:=f BX jP
abbrev pyP:=b pyO pyO
abbrev pyQ:=f II II
abbrev fN:=my 2 22 11
abbrev pyR:=d (e fN bP) IF
abbrev pyS:=b pyR pyR
abbrev pyT:=h (b pyS pyS) (g vH vH)
abbrev pyU:=v (g (F 2 pyN pyN) (t (c (f (f (E 1 Gz Y2) (f iB iB)) (f bK bK)) (b pyP pyP)) (c pyQ pyQ))) (W pyT pyT)
abbrev pyV:=A 9 pyU pyU
abbrev pyW:=b Iv f0
abbrev IJ:=mz 4 88 2
abbrev IK:=u IJ (g pxU (a mF pw8))
abbrev IL:=c aV aV
abbrev pyX:=a (H 3 dP (H 3 dP A7)) IL
abbrev pyY:=b (mz 3 23 3) (my 3 23 23)
abbrev IM:=c pyY pyY
abbrev pyZ:=b (mz 3 45 3) (my 3 45 45)
abbrev IN:=c pyZ pyZ
abbrev py0:=b (mz 3 90 3) (my 3 90 90)
abbrev IP:=c py0 py0
abbrev py1:=c IL IL
abbrev IQ:=c dB dB
abbrev mG:=b (mz 3 176 3) (my 3 176 176)
abbrev py2:=c mG mG
abbrev py3:=a (a (a (a (a (f (q eL (z oI x8)) q0) py1) u0) (c IQ IQ)) (c vE vE)) (c py2 py2)
abbrev py4:=mz 4 174 2
abbrev py5:=mz 4 87 2
abbrev py6:=a H8 mC
abbrev py7:=mz 4 176 2
abbrev py8:=D 4 (b py7 py7) (h IK IK)
abbrev IR:=b (mz 3 352 3) (my 3 352 352)
abbrev py9:=c IR IR
abbrev hX:=my 2 176 88
abbrev pzA:=mr 2 176
abbrev IT:=n pzA pzA
abbrev pzB:=m mG (E 2 hX IT)
abbrev IU:=a (a (a (a (a Im cN) aV) aX) dB) hS
abbrev pzC:=k (h pzB pzB) (d (a IU mG) IR)
abbrev pzD:=A 22 (C 9 (k (A 5 (z (a (a (a (a Iz l4) kG) vG) ID) (h (a (g (a yC pyW) (x CB mF)) (b mD eB)) IK)) (z (g Iy Iy) (a (a (a pyX IM) IN) IP))) py3) (k (q (l (b py4 py4) (l (b py5 py5) (a (l ptX (a (a iV gC) vC)) vG))) (p (my 4 351 306) (c (h (g (a (a pu6 aB) mC) (a pvV mC)) (g py6 py6)) (a (a (a pvN mC) hU) (a hU hU))))) py3)) (C 14 (d (v py8 py8) (c py9 py9)) (B 7 pzC pzC))
abbrev pzE:=B 43 pzD pzD
abbrev pzF:=b (mz 7 44 7) (my 7 44 44)
abbrev pzG:=b (mz 3 89 3) (my 3 89 89)
abbrev IV:=c pzG pzG
abbrev pzH:=b (mz 3 178 3) (my 3 178 178)
abbrev IW:=c pzH pzH
abbrev pzI:=z (my 4 351 176) (a (a (a (a pyX H1) IQ) IV) IW)
abbrev pzJ:=i aJ pI
abbrev pzK:=f dT w1
abbrev IX:=b (my 6 8 8) (mz 6 8 6)
abbrev IY:=a pzK IX
abbrev IZ:=d IY IY
abbrev pzL:=e dA (e dA (e dA (e dA (e dA (e dA (e dA (a d2 (c mE mE))))))))
abbrev I0:=b (mz 5 22 5) (my 5 22 22)
abbrev I1:=e fN I0
abbrev I2:=e bA o3
abbrev vI:=a I2 I2
abbrev I3:=d I1 vI
abbrev I4:=a I3 I3
abbrev vJ:=a (a (f (k kZ (k kZ (l C3 (f FN fC)))) IZ) I3) I4
abbrev pzM:=a o2 o2
abbrev pzN:=a pzM pzM
abbrev pzO:=a pzN pzN
abbrev pzP:=b (my 4 176 176) (mz 4 176 4)
abbrev pzQ:=l (l (a (a (f sK (f (e Ao (b (mz 5 14 5) (my 5 14 14))) (f pzJ pzJ))) (f IZ IZ)) (d (e (my 2 46 23) (b (mz 5 46 5) (my 5 46 46))) (a pzL pzL))) vJ) (k (a pzO pzO) (d (q hX IU) pzP))
abbrev pzR:=mr 2 88
abbrev vK:=b (mz 5 88 5) (my 5 88 88)
abbrev I5:=a o3 o3
abbrev pzS:=a I5 I5
abbrev I6:=a pzS pzS
abbrev pzT:=m vJ (d (d (n pzR pzR) vK) I6)
abbrev pzU:=A 5 pzT pzT
abbrev I7:=a pzK C3
abbrev I8:=d I1 I5
abbrev I9:=a I8 I8
abbrev pzV:=a (a (a (f (d (g b6 FW) I7) (d I7 I7)) I8) I9) (a I9 I9)
abbrev pzW:=f a4 I2
abbrev Ja:=j kQ pzW
abbrev vL:=f Ja Ja
abbrev Jb:=a vL vL
abbrev pzX:=j dT Il
abbrev pzY:=a I4 I4
abbrev pzZ:=b (mz 5 176 5) (my 5 176 176)
abbrev pz0:=b (mz 11 20 11) (my 11 20 20)
abbrev Jc:=c vC vC
abbrev pz1:=b (mz 11 12 11) (my 11 12 12)
abbrev vM:=b (mz 5 44 5) (my 5 44 44)
abbrev mH:=b vM vM
abbrev pz2:=b (mz 9 88 9) (my 9 88 88)
abbrev Jd:=b pz2 pz2
abbrev pz3:=b (mz 11 176 11) (my 11 176 176)
abbrev pz4:=a (t My q0) py1
abbrev Je:=c IN IN
abbrev pz5:=q pxV (a (a (a pz4 (c IM IM)) Je) (c IP IP))
abbrev vN:=L 1 hH hH
abbrev Jf:=b (mz 9 22 9) (my 9 22 22)
abbrev pz6:=a (j (E 9 yB (F 5 (L 2 vN vN) L5)) (b iU iU)) (b Jf Jf)
abbrev pz7:=b (mz 9 45 9) (my 9 45 45)
abbrev pz8:=b (mz 9 89 9) (my 9 89 89)
abbrev pz9:=b pz8 pz8
abbrev pAA:=b (mz 9 178 9) (my 9 178 178)
abbrev pAB:=b pAA pAA
abbrev Jg:=A 17 (A 8 (v (h (h (d (e qZ (c rZ rZ)) (b pz0 pz0)) (f (j (u xC (e (h aS pdE) l9)) (e pyW (d Jc Jc))) (f (e f0 Jc) (b pz1 pz1)))) (d (e vF mH) (d mH mH))) (d (e pxN (b vK vK)) Jd)) (d (v Iw Iw) (b pz3 pz3))) (C 9 (v pz5 pz5) (a (a (a pz6 (b pz7 pz7)) pz9) pAB))
abbrev pAC:=C 66 (A 25 (C 12 (C 6 (a (a (a px3 (b pzF pzF)) px6) px8) (k pzI pzI)) (B 6 pzQ pzQ)) (y (A 10 pzU pzU) (h (m pzV (h (a Jb Jb) (h Jb (h vL (F 2 Ja (d (E 2 (my 2 16 9) (g Gs Gs)) (a pzX pzX))))))) (m (a pzY pzY) (d (d IT pzZ) (a I6 I6)))))) (C 33 Jg Jg)
abbrev pAD:=B 116 pAC pAC
abbrev pAE:=b (mz 5 13 5) (my 5 13 13)
abbrev mI:=mz 4 13 2
abbrev pAF:=b (mz 13 22 13) (my 13 22 22)
abbrev pAG:=b (mz 13 44 13) (my 13 44 44)
abbrev pAH:=b (mz 13 89 13) (my 13 89 89)
abbrev pAI:=b (mz 13 178 13) (my 13 178 178)
abbrev pAJ:=b (my 6 88 88) (mz 6 88 6)
abbrev vO:=my 2 88 44
abbrev pAK:=d (A 6 (b (my 6 175 175) (mz 6 175 6)) (a (a (a (a (G 3 (q fZ gN) HT) gJ) hT) puM) pAJ)) (a (a (e (my 2 87 44) (a (a (a (i bG Il) gJ) (b (my 6 23 23) (mz 6 23 6))) (b (my 6 46 46) (mz 6 46 6)))) (e vO pAJ)) (e hX (b (my 6 176 176) (mz 6 176 6))))
abbrev pAL:=a pz4 u0
abbrev pAM:=c IV IV
abbrev pAN:=c IW IW
abbrev pAO:=b (mz 7 176 7) (my 7 176 176)
abbrev Jh:=mz 2 176 1
abbrev pAP:=m (c Jh hX) IT
abbrev pAQ:=m IU pAP
abbrev fO:=my 2 44 22
abbrev vP:=mr 2 44
abbrev pAR:=n vP vP
abbrev pAS:=E 2 fO pAR
abbrev pAT:=m hS (h (e fO fM) pAS)
abbrev pAU:=e fO vM
abbrev pZ5:=A 25 (C 12 (a (a (a (a (G 13 (b pAE pAE) (O 13 mI (E 13 mI (E 13 mI (E 13 mI (E 13 mI (F 7 (F 3 x9 x9) (H 7 lP px1)))))))) (b pAF pAF)) (b pAG pAG)) (b pAH pAH)) (b pAI pAI)) (B 6 pAK pAK)) (C 19 (a (a (a (k pAL pAL) (d Je Je)) (d pAM pAM)) (d pAN pAN)) (A 9 (C 10 (b pAO pAO) (y pAQ pAQ)) (w (x (h pAT pAT) (a (a (a (a (f (t dR d1) qB) (e mE (b (mz 5 12 5) (my 5 12 12)))) I1) pAU) (e vO vK))) (a (a (a (m IA IA) (d IB IB)) (d IC IC)) (d IE IE)))))
abbrev pAV:=i vN (c Fr Fr)
abbrev Ji:=c kG kG
abbrev Jj:=b IJ IJ
abbrev pAW:=c Jj Jj
abbrev pAX:=mz 4 177 2
abbrev pAY:=b pAX pAX
abbrev pAZ:=my 2 351 176
abbrev Jk:=a cA aI
abbrev pA0:=b (my 4 11 11) (mz 4 11 4)
abbrev pA1:=b (my 4 22 22) (mz 4 22 4)
abbrev pA2:=b (my 4 44 44) (mz 4 44 4)
abbrev pA3:=E 2 pAZ (a (a (a (a (a (o Jk Jk) pA0) pA1) pA2) (b (my 4 88 88) (mz 4 88 4))) pzP)
abbrev pA4:=w (a (a (a (a (h pAV pAV) Ji) (c vD vD)) pAW) (c pAY pAY)) (u pA3 pA3)
abbrev pA5:=n n5 n5
abbrev pA6:=l vN x8
abbrev pA7:=b (mz 9 24 9) (my 9 24 24)
abbrev pA8:=b pA7 pA7
abbrev pA9:=a (f (E 9 iL (E 9 iL (A 5 (F 2 pA5 pA5) (E 5 g0 (D 5 g0 pA6))))) (d yA yA)) (d pA8 pA8)
abbrev pBA:=b (mz 9 177 9) (my 9 177 177)
abbrev pBB:=b pBA pBA
abbrev pBC:=d (e fN hT) (b (mz 11 22 11) (my 11 22 22))
abbrev pBD:=f pBC pBC
abbrev pBE:=e eO aI
abbrev pBF:=F 2 (b (my 18 22 22) (mz 18 22 18)) (m vI (d (a (g pBE pBE) jH) hT))
abbrev pBG:=v (f pBD pBD) (F 2 pBF pBF)
abbrev pBH:=v pBG pBG
abbrev pBI:=h (a hW hW) (h hW (g (a (i cU t8) hV) (c mF kG)))
abbrev pBJ:=b kQ kQ
abbrev pBK:=b (mz 5 23 5) (my 5 23 23)
abbrev pBL:=b pBK pBK
abbrev pBM:=b (mz 5 45 5) (my 5 45 45)
abbrev pBN:=b pBM pBM
abbrev pBO:=b (mz 5 90 5) (my 5 90 90)
abbrev pBP:=b pBO pBO
abbrev pBQ:=C 5 (m pBI pBI) (a (a (a (j (e pA6 CK) (d pBJ pBJ)) (d pBL pBL)) (d pBN pBN)) (d pBP pBP))
abbrev pBR:=C 68 pZ5 (A 34 (C 18 (C 8 pA4 pA4) (a (a (A 9 pA9 pA9) (d Jd Jd)) (d pBB pBB))) (A 18 (B 8 pBH pBH) (C 9 pBQ pBQ)))
abbrev pBS:=b (mz 3 351 3) (my 3 351 351)
abbrev pBT:=c pBS pBS
abbrev pBU:=b (mz 3 175 3) (my 3 175 175)
abbrev pBV:=my 2 12 2
abbrev pBW:=mz 4 43 2
abbrev pBX:=b pBW pBW
abbrev pBY:=c vP fO
abbrev pBZ:=u mD (n pBY pBY)
abbrev pB0:=h pBZ pBZ
abbrev pB1:=w pAW (D 4 Jj pB0)
abbrev pB2:=mz 2 351 1
abbrev pB3:=k (d (a (a (a (a (a (a Im b7) aV) aX) dB) hS) mG) (e pB2 (e pB2 (a (a (a (a (a Mr d2) (c fN fN)) (c fO fO)) (c vO vO)) (c hX hX))))) (d (l (b (my 4 174 174) (mz 4 174 4)) (l (b (my 4 87 87) (mz 4 87 4)) (a (l (b (my 4 21 21) (mz 4 21 4)) (a (q q8 (a qL cN)) (b (my 4 12 12) (mz 4 12 4)))) (b (my 4 45 45) (mz 4 45 4))))) (b (my 4 351 351) (mz 4 351 4)))
abbrev pB4:=b (my 6 15 15) (mz 6 15 6)
abbrev pB5:=j pA0 pzW
abbrev pB6:=f pB5 pB5
abbrev pB7:=m (a pB6 pB6) (d (d pAS pA2) (b (my 8 44 44) (mz 8 44 8)))
abbrev vQ:=a kZ k1
abbrev pB8:=a xA aE
abbrev pB9:=k vQ (g (o pB8 pB8) (a (j DC aM) pjT))
abbrev pCA:=a IY pB4
abbrev pCB:=e fN pA1
abbrev pCC:=f (d pCB Jf) vL
abbrev Jl:=e mE jH
abbrev pCD:=m pzV (h (b (my 16 88 88) (mz 16 88 16)) (h (b (my 16 44 44) (mz 16 44 16)) (h (b (my 16 22 22) (mz 16 22 16)) (F 2 (b (mz 11 16 11) (my 11 16 16)) (d (d prS (e fG hG)) (b (my 6 16 16) (mz 6 16 6)))))))
abbrev Jm:=E 1 pAZ (a (a (a (a (a Jk a4) bP) fM) puE) (c Jh Jh))
abbrev pCE:=m Jm (o Jm Jm)
abbrev vR:=a vI vI
abbrev pCF:=g (m vR (d (m (c Ht fO) pAR) vM)) (d (d (e vP fM) pAU) vR)
abbrev pCG:=l pCF pCF
abbrev pCH:=a vR vR
abbrev pCI:=a (j jY CL) w2
abbrev Jn:=d (c Hq fN) hT
abbrev Jo:=d Jn (a z7 z7)
abbrev Jp:=a Jo Jo
abbrev pCJ:=C 63 (A 27 (C 12 (C 15 (c pBT pBT) (A 8 (E 7 (c pBU pBU) (v (h (e (g (c (a d8 (c pBV pBV)) (T 0 a1 uS)) (a (g cV Cf) (a cV Nr))) (c pBX pBX)) (e vF hW)) (D 4 vE pB0))) (v pB1 pB1))) (B 6 pB3 pB3)) (B 6 (A 10 (C 5 (l vJ vJ) (a (a (a (f (d Wl pB4) (b (mz 11 15 11) (my 11 15 15))) (b (mz 15 22 15) (my 15 22 22))) (b (mz 15 44 15) (my 15 44 44))) (b (mz 15 88 15) (my 15 88 88)))) (A 6 (h pB7 pB7) (l (f (d (k vQ (k vQ pB9)) (d pCA pCA)) pCC) (f (k (a (f UH (f x6 x6)) (b (my 10 15 15) (mz 10 15 10))) (d pB9 (d vQ (a Jl (a b4 (b (mz 4 12 3) (my 4 12 9))))))) pCC)))) (l pCD pCD))) (C 30 Jg (A 15 (C 6 (a (a (a pz6 pxL) pz9) pAB) (p pCE pCE)) (p (A 6 pCG pCG) (g (m (a pCH pCH) (d pAP pzZ)) (a (a (a (f (d pq2 (d o4 (b (mz 6 18 5) (my 6 18 15)))) (d pCI pCI)) Jo) Jp) (a Jp Jp))))))
abbrev pCK:=C 234 (B 118 pBR pBR) (B 117 pCJ pCJ)
abbrev pCL:=my 31 703 605
abbrev pCM:=a l2 l2
abbrev Jq:=a pCM pCM
abbrev vS:=g vA (a (a (a (a uU u1) bD) mB) (a Jq Jq))
abbrev mJ:=m vS vS
abbrev vT:=w l7 mJ
abbrev mK:=w mJ mJ
abbrev Jr:=C 8 mK mK
abbrev pCN:=B 31 pCL (B 31 pCL (C 16 (C 8 vT mK) Jr))
abbrev pCO:=a cL cL
abbrev mL:=e Z5 aB
abbrev mM:=a mL mL
abbrev pCP:=a (a (a (g a8 (a tQ b6)) mL) mM) (a mM mM)
abbrev pCQ:=h (x (my 4 175 173) (a (a (a (g eI (c (E 1 (my 2 11 7) psS) pv5)) nZ) (c cL cL)) (c pCO pCO))) (n pCP pCP)
abbrev pCR:=b Jl Jl
abbrev pCS:=c mL mL
abbrev pCT:=c mM mM
abbrev pCU:=a pO pH
abbrev pCV:=a pCU pCU
abbrev pCW:=a pCV pCV
abbrev pCX:=a (a (a (a At pCR) pCS) pCT) pCW
abbrev pCY:=j n6 f2
abbrev pCZ:=i dR f1
abbrev Js:=h pCT (h pCS (h (c pCY pCY) (h zN (n pCZ pCZ))))
abbrev vU:=A 6 (k pCQ pCQ) (C 6 (a pCX pCX) (v (h pCW Js) (h Js Js)))
abbrev Jt:=C 12 vU vU
abbrev vV:=C 24 Jt Jt
abbrev Ju:=C 48 vV vV
abbrev pC0:=my 7 703 605
abbrev pC1:=B 7 pC0 (B 7 pC0 vT)
abbrev pC2:=my 5 703 605
abbrev pC3:=my 2 703 605
abbrev pC4:=E 12 (E 2 pC3 (W pC3 vS)) vU
abbrev pC5:=C 96 (C 45 (C 24 (C 7 pC1 pC1) Jt) (C 28 (C 12 (y pC2 (y pC2 (k vS l7))) vU) (C 14 pC4 pC4))) Ju
abbrev pC6:=C 358 (C 192 (C 96 (B 31 pCN pCN) (B 48 vV vV)) (B 96 Ju Ju)) (B 179 pC5 pC5)
abbrev pC7:=C 7 vT vT
abbrev Jv:=a j8 j8
abbrev fP:=c Jv Jv
abbrev pC8:=a yO (c n9 n9)
abbrev pC9:=a pC8 pC8
abbrev vW:=a pC9 pC9
abbrev pDA:=a (i dW z3) cW
abbrev Jw:=h fP (h gR (g pDA pDA))
abbrev pDB:=v (a (a (a (g cT (a Cc eY)) gR) fP) vW) (h Jw Jw)
abbrev pDC:=h fP (h gR (h cT (h eY (L 1 Du Du))))
abbrev pDD:=h vW pDC
abbrev pDE:=my 5 8 7
abbrev pDF:=f (b pDE (b pDE pG)) (f cW cW)
abbrev pDG:=d jN jN
abbrev Jx:=i dW iO
abbrev pDH:=e (mz 2 18 2) aF
abbrev pDI:=c pDH pDH
abbrev pDJ:=h (a dV pDG) (j (F 1 Jx Jx) (d pDI pDI))
abbrev vX:=A 10 (C 5 pDB pDB) (A 6 (m pDD pDD) (v (h (d fP fP) (h (a pDF pDF) (a (F 2 pE (e (j Mx dO) pE)) pDG))) (h pDJ pDJ)))
abbrev Jy:=C 20 vX vX
abbrev vY:=C 40 Jy Jy
abbrev pDK:=C 80 (C 40 (B 14 pC7 pC7) Jy) vY
abbrev pDL:=B 148 pDK pDK
abbrev pDM:=a pwX (a mB Jq)
abbrev pDN:=c pDM pDM
abbrev pDO:=a (a (g cT (a Jx eY)) gR) fP
abbrev pDP:=h (a pDO vW) (h vW Jw)
abbrev pDQ:=i Ca dU
abbrev Jz:=h gR (g pDQ pDQ)
abbrev pDR:=A 6 (h pDO pDC) (v (h fP Jz) (h Jz Jz))
abbrev pDS:=mz 6 6 5
abbrev pDT:=k (a (a (a zV (r zU oT)) (a uO uO)) (c Jv (c bD bD))) (a (a (l zS (a (p pDS (X 3 0 3 pDS (V HT))) Nh)) rH) (a rH rH))
abbrev pDU:=k pDT pDT
abbrev pDV:=A 6 pDU pDU
abbrev pDW:=C 48 (C 20 (B 4 mJ mJ) vX) (A 24 (C 18 (E 6 pDN (k pDP pDP)) (C 9 pDR (E 9 pDN pDR))) (A 12 pDV pDV))
abbrev pDX:=B 76 pDW pDW
abbrev pDY:=B 152 pDX pDX
abbrev pDZ:=C 160 (C 80 (C 36 (B 16 Jr Jr) (C 20 (B 8 mK mK) vX)) vY) (C 80 vY vY)
abbrev pD0:=B 308 pDZ pDZ
abbrev p13:=B 3848 (B 1874 (C 800 (C 435 (C 235 psJ ptT) (C 235 pu5 ptT)) (C 415 (C 205 (C 90 pwW pwW) (E 120 (B 75 (A 5 (w (e vA (b pwZ pwZ)) (m pw0 pw0)) (w (a (a (d (a (b (mr 3 44) (my 3 44 15)) (a pw1 pw1)) (a pw4 pw4)) (e pw5 Is)) (e (my 2 176 154) (a Is Is))) (h pxB pxB))) pwV) pxC)) (C 215 pu5 (C 120 (D 80 pvC pu4) pxC)))) (C 940 (C 464 (C 244 (D 113 pyB pyB) (E 172 (A 36 (B 18 pyK pyK) (A 18 pyV pyV)) (B 86 pzE pzE))) (B 232 pAD pAD)) (B 470 pCK pCK))) (B 2432 (B 708 pC6 pC6) (C 1232 (C 608 (B 296 pDL pDL) (C 304 pDY pDY)) (B 616 pD0 pD0)))
abbrev vZ:=mz 63 87 32
abbrev JA:=b vZ vZ
abbrev pD1:=b vZ JA
abbrev v0:=my 43 63 32
abbrev bQ:=my 21 63 32
abbrev pD2:=my 2 63 32
abbrev pD3:=mz 2 32 1
abbrev mN:=c pD3 pD3
abbrev pD4:=a Z4 mN
abbrev v1:=E 2 pD2 pD4
abbrev mO:=my 3 63 32
abbrev v2:=a (a ON cO) a9
abbrev v3:=z mO v2
abbrev mP:=z v1 v3
abbrev v4:=C 6 mP (z v3 v3)
abbrev JB:=C 11 (C 5 mP mP) v4
abbrev pD5:=B 21 bQ JB
abbrev b2:=my 11 63 32
abbrev JC:=B 11 b2 v4
abbrev JD:=B 11 b2 (B 11 b2 JC)
abbrev v5:=B 11 b2 (B 11 b2 JD)
abbrev pD6:=C 11 v5 v5
abbrev pD7:=F 44 (B 43 (b v0 (b v0 v0)) (B 43 v0 (C 22 pD5 (C 11 JC JC)))) (C 22 pD6 pD6)
abbrev pD8:=b JA JA
abbrev JE:=b pD8 pD8
abbrev v6:=b pD7 JE
abbrev pD9:=b v6 (b JE JE)
abbrev JF:=B 87 v6 v6
abbrev pEA:=D 87 JF pD9
abbrev JG:=F 261 (D 87 (B 87 (B 87 (b vZ (b pD1 pD1)) pD7) v6) pD9) pEA
abbrev pEB:=C 11 v4 v4
abbrev v7:=B 11 b2 v5
abbrev pEC:=C 11 v7 v7
abbrev mQ:=b b2 b2
abbrev v8:=b mQ mQ
abbrev pED:=b b2 v8
abbrev pEE:=E 11 pED (D 11 mQ v7)
abbrev JH:=D 11 pEE pEE
abbrev pEF:=D 22 (B 22 (B 22 pEB pEB) pEC) JH
abbrev pEG:=B 11 mQ v5
abbrev JI:=b v8 v8
abbrev pEH:=b b2 JI
abbrev pEI:=d (D 11 v8 pEG) (c pEH pEH)
abbrev pEJ:=b b2 mQ
abbrev hY:=my 17 63 31
abbrev JJ:=b hY hY
abbrev v9:=b JJ JJ
abbrev pEK:=b hY v9
abbrev JK:=b hY (b pEK pEK)
abbrev pEL:=f (d (D 11 pEJ pEG) JK) (d JK JK)
abbrev pEM:=B 11 pEL pEL
abbrev JL:=A 22 (F 22 pEF (B 11 pEI pEI)) pEM
abbrev pEN:=c JI JI
abbrev pEO:=d pEN pEN
abbrev pEP:=b pEO pEO
abbrev pEQ:=E 11 pED (D 11 pEJ v7)
abbrev pER:=D 22 JH JH
abbrev pES:=A 286 (A 132 JL JL) (A 154 JL (A 88 (F 66 pEP (D 22 (B 22 (C 11 JD JD) pEC) (D 11 pEQ pEQ))) (F 44 pER pER)))
abbrev pET:=B 550 pES pES
abbrev JM:=mz 3 6 1
abbrev JN:=my 3 6 2
abbrev pEU:=f bT bT
abbrev pEV:=F 1 pG (f Cf HO)
abbrev pEW:=F 1 pEV pEV
abbrev pEX:=my 5 63 21
abbrev JO:=a pdZ (a gM gM)
abbrev pEY:=my 22 63 39
abbrev pEZ:=my 22 63 30
abbrev pE0:=b pEZ pEZ
abbrev pE1:=my 44 63 30
abbrev pE2:=b pE1 pE1
abbrev pE3:=mz 63 88 30
abbrev pE4:=b pE3 pE3
abbrev wA:=a Hw l2
abbrev JP:=n wA wA
abbrev pE5:=o (m (c Ir bD) JP) (e wA (e bD eB))
abbrev pE6:=c uW uW
abbrev pE7:=f (f Hh piD) (d pE6 pE6)
abbrev pE8:=f b6 b6
abbrev pE9:=my 11 16 6
abbrev JQ:=f (d (a Hh (f eU eU)) (a pE8 pE8)) (b pE9 pE9)
abbrev JR:=F 1 (F 1 pE7 pE7) JQ
abbrev pFA:=my 11 32 12
abbrev pFB:=e xX bH
abbrev pFC:=f pFB pFB
abbrev pFD:=d pkN (a pFC pFC)
abbrev pFE:=C 11 (C 6 (w (e (a wA bD) (e pw5 (b IH pyI))) (w It (h JP JP))) (l pE5 pE5)) (A 5 (F 3 JR JR) (F 2 JR (m (b pFA pFA) (g pFD pFD))))
abbrev pFF:=B 22 pFE pFE
abbrev pFG:=my 4 5 2
abbrev pFH:=f fW fW
abbrev JS:=d l1 HH
abbrev JT:=f (b JM JM) dN
abbrev pFI:=c uR uR
abbrev pFJ:=d pFI pFI
abbrev pFK:=d (a (d (a cU bJ) SY) (f JT JT)) (a pFJ pFJ)
abbrev pFL:=g pFK pFK
abbrev pFM:=c eX eX
abbrev pFN:=f pFM pFM
abbrev JU:=my 23 31 14
abbrev JV:=mz 31 46 14
abbrev pFO:=b rL rL
abbrev pFP:=c pFO pFO
abbrev pFQ:=f pFP pFP
abbrev pFR:=a Dc Dc
abbrev pFS:=a pFR pFR
abbrev JW:=my 6 16 11
abbrev pFT:=p JW (p JW (p JW (E 2 hK (n hK hK))))
abbrev pFU:=b I0 I0
abbrev pFV:=c pFU pFU
abbrev pFW:=d pFV pFV
abbrev pFX:=c mH mH
abbrev pFY:=d pFX pFX
abbrev wB:=C 6 (b (w (a (a (o (a pm6 (f jK jK)) (a (f (f TF (b pFG pFG)) (f pFH pFH)) Hi)) JS) (a JS JS)) (h pFL pFL)) (a (f (d (a Hd (a pFN pFN)) (b FE pgR)) (b JU (b JU JU))) (b JV (b JV JV)))) (a (f (C 6 (a pFQ pFQ) (C 6 pFS (l pFT pFT))) (f pFW pFW)) (d pFY pFY))
abbrev wC:=B 11 pFF wB
abbrev pFZ:=g (c cX cX) (E 1 lY (n lY (a pr7 pmI)))
abbrev JX:=my 7 31 14
abbrev JY:=b JX JX
abbrev pF0:=b JX JY
abbrev pF1:=e (n pFZ pFZ) (b pF0 pF0)
abbrev pF2:=W pF1 pF1
abbrev pF3:=my 6 16 4
abbrev JZ:=my 12 31 17
abbrev J0:=b JZ (b JZ JZ)
abbrev J1:=my 11 31 14
abbrev pF4:=b J1 (b J1 J1)
abbrev pF5:=b pF4 pF4
abbrev pF6:=F 3 (D 4 pF2 pF2) (c (b (b (d (d (h DO lA) (a sV hJ)) (a piE (b pF3 pF3))) J0) (b J0 J0)) (c pF5 pF5))
abbrev J2:=my 11 16 7
abbrev pF7:=b J2 (b J2 J2)
abbrev J3:=b pF7 pF7
abbrev pF8:=i b5 cV
abbrev pF9:=a (j (Z 0 0 1 (V iN) (U dR)) (e yE dN)) (f pF8 pF8)
abbrev pGA:=d uD uD
abbrev J4:=d pGA pGA
abbrev pGB:=L 2 (c J3 J3) (b (b (o pF9 pF9) J4) (b J4 J4))
abbrev pGC:=c hO (a bH aA)
abbrev pGD:=i (b gP SE) Xa
abbrev pGE:=a (f (q (c uB uB) (c (p (my 6 16 9) (E 2 tW (n tW tW))) (c pGC pGC))) J3) (d pGD pGD)
abbrev J5:=my 3 16 5
abbrev pGF:=b J5 J5
abbrev pGG:=b qY qY
abbrev pGH:=b jQ PS
abbrev pGI:=c SX (c (a pGH pGH) rT)
abbrev pGJ:=c C2 hV
abbrev wD:=c bO bO
abbrev pGK:=c wD wD
abbrev pGL:=j b4 IX
abbrev pGM:=d pGL pGL
abbrev pGN:=b pGM pGM
abbrev pGO:=s (c (e (d hF pGF) (c pGG pGG)) (f pGI pGI)) (Z 6 0 0 (U (V (U (e pGJ (s (b Gg (d wD wD)) (c pGK pGK)))))) (V (U (b pGN pGN))))
abbrev pGP:=l pGO pGO
abbrev wE:=B 44 wB (C 22 (A 11 pF6 pF6) (C 12 (A 6 (h pGB pGB) (p pGE pGE)) (A 6 pGP pGP)))
abbrev p17:=B 110 (B 110 (a (f (d (b (C 6 (v (k (a (a (i (ml 2 5 0 1 5 0) (e XA (b JM JN))) bK) (e (my 2 16 12) (a pEU pEU))) (m cI FH)) (h pEW pEW)) (C 6 (b pEX pEX) (l (d (l g4 hF) (a cF hJ)) (m JO (o JO JO))))) (b pEY pEY)) (b pE0 pE0)) (b pE2 pE2)) (b pE4 pE4)) (A 55 wC wC)) (A 55 wE wE)
abbrev pGQ:=B 11 wB wB
abbrev pGR:=B 22 pGQ pGQ
abbrev pGS:=B 44 (B 55 pFF wC) pGR
abbrev pGT:=a aU aU
abbrev J6:=c pGT pGT
abbrev pGU:=j x0 SW
abbrev pGV:=F 1 pGU pGU
abbrev J7:=my 5 31 15
abbrev pGW:=b J7 J7
abbrev J8:=b pGW pGW
abbrev pGX:=c J8 J8
abbrev pGY:=d pGX pGX
abbrev J9:=b Gh Gh
abbrev pGZ:=c (b (p lX (p lX (d (d (h DO DR) XH) (a (e g6 (c g6 g6)) pmR)))) J9) (b J9 J9)
abbrev pG0:=B 6 (f (c (b (y G8 (v (f (d (n (mz 3 10 2) (a bU bH)) J6) (d J6 J6)) (B 4 (mz 10 16 4) (F 2 pGV pGV)))) uP) (b uP uP)) (b pGY pGY)) (F 3 pGZ pGZ)
abbrev pG1:=L 11 pG0 pG0
abbrev Ka:=mz 9 9 4
abbrev pG2:=b Ka Ka
abbrev pG3:=e piW (t (t j1 (c qJ (b qK qK))) (b (b Ka pG2) (b (d (i bI ZH) CZ) pG2)))
abbrev pG4:=my 4 6 2
abbrev pG5:=f (E 1 pjF (j d7 aN)) (b pG4 pG4)
abbrev Kb:=c Ds Ds
abbrev Kc:=s Kb Kb
abbrev Kd:=a SN (f pvZ dN)
abbrev pG6:=d Kd Kd
abbrev pG7:=b hO hO
abbrev pG8:=c pG7 pG7
abbrev pG9:=d pG8 pG8
abbrev pHA:=f pG9 pG9
abbrev pHB:=W (f pG3 pG3) (i (e (u FV (g pG5 pG5)) (a Kc Kc)) (b (b (mz 16 16 7) (f (a gO (i pC g3)) pG6)) (b pHA pHA)))
abbrev pHC:=j bI z8
abbrev pHD:=d pHC pHC
abbrev pHE:=b pHD pHD
abbrev pHF:=i (E 1 qG (i VD bY)) (X 4 0 0 pHE (V pHE))
abbrev pHG:=a gV (d j9 j9)
abbrev Ke:=d pHG pHG
abbrev pHH:=s hM hM
abbrev pHI:=s pHH zE
abbrev pHJ:=f pHI pHI
abbrev pHK:=mz 8 14 4
abbrev pHL:=b pHK pHK
abbrev pHM:=f zL pHL
abbrev pHN:=b pHM pHM
abbrev Kf:=f (c pHJ pHJ) (b pHN pHN)
abbrev pHO:=z (F 2 pHB pHB) (f (c (n (g pHF pHF) (b (b (d (e (mr 2 22) bP) pCB) Ke) (b Ke Ke))) Kf) (c Kf Kf))
abbrev Kg:=Z 1 0 0 (U (V (U hM))) (V (U hM))
abbrev pHP:=a Kg pHH
abbrev pHQ:=d pHP pHP
abbrev pHR:=my 14 16 8
abbrev pHS:=mz 5 14 2
abbrev pHT:=a (b pHR pHR) (f pHL (d a6 (b pHS pHS)))
abbrev pHU:=d (a pHQ pHQ) (b pHT pHT)
abbrev pHV:=b pHU pHU
abbrev pHW:=c dL dL
abbrev pHX:=a (i dD jE) gV
abbrev pHY:=d pHX pHX
abbrev pHZ:=c hJ hJ
abbrev pH0:=e (j (e i6 (f oO oO)) (d pHW pHW)) (b (b pHY pHY) (e MM (c pHZ pHZ)))
abbrev pH1:=n pH0 pH0
abbrev pH2:=L 2 pH1 pH1
abbrev wF:=d q5 HC
abbrev pH3:=my 4 5 0
abbrev pH4:=j aK (b pH3 pH3)
abbrev pH5:=f pH4 pH4
abbrev pH6:=a oC WZ
abbrev pH7:=f (i (i pN pqW) (b pH5 pH5)) (c pH6 pH6)
abbrev pH8:=h (b wF wF) (F 1 pH7 pH7)
abbrev mR:=mz 8 11 5
abbrev Kh:=b mR mR
abbrev pH9:=b mR Kh
abbrev pIA:=mz 8 8 5
abbrev pIB:=b pIA pIA
abbrev pIC:=s (c (e (a x0 a3) (d hQ hQ)) (b pH9 pH9)) (s (b pIB pIB) (c iT iT))
abbrev pID:=F 1 pIC pIC
abbrev Ki:=b Jn Jn
abbrev pIE:=i yP pE
abbrev pIF:=j jY IX
abbrev pIG:=b pIF pIF
abbrev pIH:=c pIG pIG
abbrev pII:=n (u Ki (h Pg (o pIE pIE))) (c (g jP (f (f tQ HO) (f dG (d dG b6)))) (a pIH pIH))
abbrev pIJ:=c uO C2
abbrev pIK:=b fT fT
abbrev pIL:=a pIK iS
abbrev pIM:=f pD dZ
abbrev pIN:=l (d (a BH pIJ) (c pIL pIL)) (f (F 1 (b (o rQ rQ) BX) (i pIM (f Kg Kg))) (f pGJ (c hV hV)))
abbrev wG:=D 44 (A 22 pG1 pG1) (A 30 (L 7 pHO pHO) (D 22 (F 8 (b pHV pHV) (L 4 pH2 pH2)) (B 14 (w (u pH8 pH8) (h pID pID)) (C 8 (l pII pII) (B 4 pIN pIN)))))
abbrev pIO:=A 88 wG wG
abbrev Kj:=D 176 pIO pIO
abbrev pIP:=F 176 (D 110 (B 44 wC pGR) (B 55 wE wE)) (D 88 wG wG)
abbrev pIQ:=F 385 pIP pIP
abbrev Kk:=B 21 bQ (B 21 bQ (B 21 bQ (B 21 bQ (B 21 bQ pD5))))
abbrev mS:=b bQ bQ
abbrev Kl:=b mS mS
abbrev pIR:=b Kl Kl
abbrev pIS:=b pIR pIR
abbrev Km:=b bQ mS
abbrev wH:=b Km Km
abbrev pIT:=b bQ wH
abbrev pIU:=b mS (b bQ (b pIT pIT))
abbrev pIV:=A 21 (f (D 21 (B 21 (B 21 JB JB) Kk) (B 21 (b bQ Kl) (B 21 mS Kk))) (c pIS pIS)) (f (D 21 (b wH wH) (B 21 wH (B 21 Km Kk))) (c pIU pIU))
abbrev pIW:=B 105 pIV pIV
abbrev eC:=mz 63 63 31
abbrev wI:=b eC eC
abbrev Kn:=b eC wI
abbrev Ko:=my 6 63 31
abbrev Kp:=e v2 (b Ko (b Ko Ko))
abbrev Kq:=k Kp Kp
abbrev pIX:=q mO v3
abbrev pIY:=q mO pIX
abbrev wJ:=my 9 63 31
abbrev wK:=b wJ (b wJ wJ)
abbrev Kr:=my 18 63 31
abbrev Ks:=d (d pIY wK) (b Kr (b Kr Kr))
abbrev pIZ:=F 3 (C 6 Kq Kq) Ks
abbrev pI0:=A 15 Kn pIZ
abbrev pI1:=B 15 pI0 pI0
abbrev Kt:=b eC (b Kn Kn)
abbrev Ku:=my 7 63 32
abbrev pI2:=q mO (q mO pIY)
abbrev pI3:=my 5 63 31
abbrev pI4:=d pD4 (b pI3 pI3)
abbrev Kv:=E 7 Ku (B 4 pI2 (u pI4 pI4))
abbrev pI5:=C 7 Kv Kv
abbrev Kw:=b Ku Ku
abbrev pI6:=b wJ (b wK wK)
abbrev pI7:=A 35 Kt (F 7 (C 14 pI5 pI5) (d (E 7 (b Kw Kw) (E 7 Kw Kv)) (d pI6 pI6)))
abbrev pI8:=b hP Hk
abbrev pI9:=b hP (b Hl Hl)
abbrev Kx:=f pI9 pI9
abbrev hZ:=mz 15 15 7
abbrev pJA:=b hZ hZ
abbrev mT:=b pJA pJA
abbrev wL:=b hZ mT
abbrev mU:=mz 15 19 8
abbrev pJB:=b mU (b mU mU)
abbrev pJC:=b mU (b pJB pJB)
abbrev pJD:=a (s (b (d (a iB OZ) pqH) wL) (b hZ (b wL wL))) (c mU (b pJC pJC))
abbrev pJE:=d t9 bW
abbrev Ky:=b mT mT
abbrev pJF:=a (s (b (b hZ (b hZ (d (e g6 (e g6 s9)) (d t5 t5)))) mT) Ky) (s Ky Ky)
abbrev Kz:=mz 15 15 8
abbrev KA:=b Kz Kz
abbrev KB:=b Kz (b KA KA)
abbrev pJG:=s (b e6 KB) (b KB KB)
abbrev wM:=my 13 15 7
abbrev KC:=b wM wM
abbrev pJH:=b wM KC
abbrev pJI:=q gE (z gE paN)
abbrev pJJ:=b KC KC
abbrev pJK:=mz 4 63 2
abbrev pJL:=b pJK pJK
abbrev pJM:=c pJL pJL
abbrev pJN:=d pJM pJM
abbrev pJO:=d pJN pJN
abbrev pJP:=mz 4 32 2
abbrev KD:=b pJP pJP
abbrev KE:=c KD KD
abbrev KF:=d KE KE
abbrev KG:=d KF KF
abbrev pJQ:=a b0 b0
abbrev pJR:=e g5 sW
abbrev pJS:=h (b pJQ pJQ) (x pJR pJR)
abbrev pJT:=h (d pJO pJO) (h (d KG KG) (F 2 KG (m KF (m KE pJS))))
abbrev KH:=u pJT pJT
abbrev pJU:=B 4 KH KH
abbrev pJV:=B 8 (l (G 3 (t (b (b (j (d (n Gc Gc) d3) gA) (f pI8 pI8)) Kx) (c Kx Kx)) (k pJD (e (a (f pJE bB) kB) pJD))) (k (a pJF pJF) (l (i (i Dl (b wL (b (f Fg Yw) mT))) (t (f (c g1 g1) (c g1 puV)) pJG)) (G 3 pJG (z (i (a pjG Qy) (b e6 KA)) (s (p pJH (b (d pJI (b GQ uF)) pJH)) (b wM (b pJJ pJJ)))))))) pJU
abbrev pJW:=a Eo hN
abbrev pJX:=f EE EE
abbrev KI:=a pJX pJX
abbrev wN:=mz 8 63 5
abbrev pJY:=b wN wN
abbrev KJ:=b pJY pJY
abbrev pJZ:=mz 8 64 5
abbrev KK:=b pJZ pJZ
abbrev KL:=b KK KK
abbrev pJ0:=a hN hN
abbrev pJ1:=a pJW pJ0
abbrev pJ2:=n pJ1 pJ1
abbrev pJ3:=mz 8 127 5
abbrev pJ4:=b pJ3 pJ3
abbrev pJ5:=b pJ4 pJ4
abbrev pJ6:=c pJ5 pJ5
abbrev pJ7:=B 8 (B 4 (d (v (e (b (e (g uC pJW) (a (a (a r6 F4) KI) (a KI KI))) (b wN KJ)) (e wN (c KJ KJ))) (w (c KL KL) (D 4 KL (B 4 KK (m pJ2 pJ2))))) (d pJ6 pJ6)) KH) pJU
abbrev pJ8:=D 34 (A 16 pJV pJV) (A 17 pJ7 pJ7)
abbrev pJ9:=B 66 (B 70 (A 30 pI1 pI1) (A 35 pI7 pI7)) pJ8
abbrev pKA:=z v2 v2
abbrev pKB:=C 6 pKA pKA
abbrev KM:=my 16 63 31
abbrev pKC:=d (C 12 pI2 pKB) (b KM (b KM KM))
abbrev pKD:=B 15 pKC pKC
abbrev KN:=my 32 63 31
abbrev pKE:=b KN (b KN KN)
abbrev pKF:=b pKE pKE
abbrev KO:=mz 63 64 31
abbrev pKG:=b KO (b KO KO)
abbrev pKH:=b pKG pKG
abbrev pKI:=a (f (B 30 pKD pKD) (b pKF pKF)) (b pKH pKH)
abbrev pKJ:=A 22 (f pEF pEP) pEM
abbrev pKK:=B 110 pKJ pKJ
abbrev pKL:=D 220 pKK pKK
abbrev pKM:=F 440 pKL pKL
abbrev wO:=b wI wI
abbrev pKN:=b wO (b wI (b eC (b Kt Kt)))
abbrev KP:=b eC wO
abbrev KQ:=my 15 63 31
abbrev mV:=my 7 63 31
abbrev pKO:=a fV fV
abbrev KR:=h (h (b fL fL) (h (b b0 b0) (F 2 pfP (c DU yS)))) pJS
abbrev mW:=my 4 63 31
abbrev pKP:=E 4 mW (E 4 mW (E 4 mW (E 4 mW (E 4 mW KR))))
abbrev pKQ:=my 8 63 32
abbrev pKR:=b pKQ pKQ
abbrev pKS:=d KR (b pKR pKR)
abbrev pKT:=B 4 pKS pKS
abbrev KS:=D 8 pKT pKT
abbrev p2E:=F 32 (C 16 (B 15 (b KQ (b KQ KQ)) (D 8 (E 7 mV (E 7 mV (D 7 mV (B 7 mV (B 7 mV (D 4 (q (my 3 63 31) (l (a (b FB g4) (a pKO pKO)) (p (my 3 32 26) (g lA fI)))) KR)))))) (B 4 pKP pKP))) KS) (C 16 KS KS)
abbrev pKU:=b eC (b wO wO)
abbrev pKV:=mz 3 7 1
abbrev pKW:=a (b pKV pKV) y3
abbrev pKX:=a (c F0 F0) (c dF dF)
abbrev pKY:=d pKX pKX
abbrev KT:=f pKY pKY
abbrev pKZ:=b kM Gd
abbrev pK0:=q fK (q fK peX)
abbrev pK1:=e pK0 (c a5 jS)
abbrev pK2:=B 9 (p (a (a (f pJE gF) kM) (j d5 (f a5 Vn))) (a (a (f (d pJI (c pKW pKW)) (d Hc Hc)) KT) (a KT KT))) (l (A 6 pKZ (F 3 pK1 pK1)) (a (f (c pK0 jS) p3) pKZ))
abbrev pK3:=D 15 pK2 pK2
abbrev pK4:=C 30 pK3 pK3
abbrev pK5:=x JQ JQ
abbrev pK6:=u pK5 pK5
abbrev pK7:=c q7 q7
abbrev pK8:=d pK7 pK7
abbrev pK9:=e (a (i FC RM) pf8) (b pK8 pK8)
abbrev pLA:=x pK9 pK9
abbrev pLB:=mz 8 8 4
abbrev pLC:=i pIM (b (f pqX JT) (b pLB pLB))
abbrev pLD:=c jH jH
abbrev pLE:=e f0 (c pLD pLD)
abbrev pLF:=a (n pLC pLC) (b pLE pLE)
abbrev pLG:=D 8 (v pK6 pK6) (v (F 2 pLA pLA) (W pLF pLF))
abbrev pLH:=C 16 pLG pLG
abbrev pLI:=F 32 pLH pLH
abbrev pLJ:=mz 8 11 4
abbrev pLK:=a (e Hp (d hR hR)) (b pLJ pLJ)
abbrev pLL:=mz 8 10 5
abbrev KU:=c Ji Ji
abbrev pLM:=my 3 12 6
abbrev pLN:=g (c eP Vf) (e (mr 2 12) (b pLM pLM))
abbrev KV:=o pLN pLN
abbrev pLO:=mz 16 22 8
abbrev pLP:=F 4 (W (n (x pLK pLK) (a (b (d (a pD b6) pdD) (b pLL pLL)) pIJ)) (W KU (u q5 KV))) (B 4 (d KU KU) (B 4 (b pLO pLO) (m KV KV)))
abbrev pLQ:=c pCR (j (X 4 0 0 eS (V pbC)) (f gB gB))
abbrev pLR:=a (a (F 1 pA (d h6 o1)) ptI) HH
abbrev pLS:=d Hs (a (a gJ (j qA CL)) hT)
abbrev pLT:=x pLS pLS
abbrev pLU:=a S1 hV
abbrev pLV:=n pLU pLU
abbrev pLW:=v (b Ki Ki) (W pLV pLV)
abbrev pLX:=A 14 (F 9 pLP pLP) (C 8 (D 4 (W (a (c (a pIK MX) (c (a (b (my 4 10 5) g0) Ls) AG)) (a pLQ pLQ)) (x pLR pLR)) (u pLT pLT)) (D 4 pLW pLW))
abbrev pLY:=B 32 pLX pLX
abbrev pLZ:=D 64 pLY pLY
abbrev KW:=B 256 (B 128 (F 60 pK4 pK4) (F 64 pLI pLI)) (C 128 pLZ pLZ)
abbrev dC:=my 9 63 32
abbrev pL0:=my 8 63 31
abbrev pL1:=d (E 2 pD2 v1) (b pL0 pL0)
abbrev pL2:=my 10 16 7
abbrev pL3:=a bB (b pL2 pL2)
abbrev mX:=my 29 31 15
abbrev mY:=b mX mX
abbrev pL4:=b mY mY
abbrev pL5:=b mX mY
abbrev pL6:=b mX (b pL5 pL5)
abbrev pL7:=my 8 32 14
abbrev pL8:=my 16 32 14
abbrev mZ:=my 31 32 15
abbrev m0:=b mZ mZ
abbrev pL9:=b m0 m0
abbrev pMA:=b mZ m0
abbrev pMB:=b mZ (b pMA pMA)
abbrev KX:=d p2 p2
abbrev KY:=d KX KX
abbrev pMC:=a (f (e (a f8 uN) KX) KY) (f KY KY)
abbrev wP:=b (e dS (d cZ cZ)) dV
abbrev pMD:=t RC wP
abbrev pME:=b Kh Kh
abbrev KZ:=e mR (c pME pME)
abbrev pMF:=f (d (h (b (mz 4 8 3) (my 4 8 6)) (Z 1 0 2 (X 4 0 0 (V eS) eS) (V DU))) Kd) pG6
abbrev K0:=mz 5 11 2
abbrev pMG:=b K0 (b K0 K0)
abbrev pMH:=a pMG pMG
abbrev pMI:=d puT (c CD (c pMH pMH))
abbrev K1:=a wF wF
abbrev K2:=a zO zO
abbrev pMJ:=e w4 K2
abbrev pMK:=c J5 pGF
abbrev pML:=d (a pMJ pkQ) (c pMK pMK)
abbrev K3:=my 11 16 5
abbrev K4:=z (b (h pMF pMF) (a pMI pMI)) (p (b K1 K1) (p K1 (g (F 1 pML pML) (f (f (f pMJ (d K2 K2)) (b mR (e bA R7))) (b K3 (b K3 K3))))))
abbrev pMM:=F 14 (D 7 (z (b (a (f (d t9 a5) d5) QE) (b pMC pMC)) (z (a (a pMD pMD) (j wP (f wP wP))) (a (a (s (b (q d8 (G 3 (b JN JN) (q cD iV))) AU) (b jO (b jO (b jO AU)))) KZ) (a KZ KZ)))) K4) (D 7 K4 K4)
abbrev K5:=my 5 63 32
abbrev pMN:=a (c J7 J8) pFS
abbrev pMO:=d (E 5 K5 (D 5 K5 (y K5 mP))) (c pMN pMN)
abbrev pMP:=y pMO pMO
abbrev pMQ:=b JY JY
abbrev pMR:=c pMQ pMQ
abbrev K6:=d pMR pMR
abbrev pMS:=a Kc (s Kb HZ)
abbrev pMT:=mz 16 16 9
abbrev pMU:=b pMT pMT
abbrev pMV:=f (t (a Cg LU) (d pMS pMS)) (b (d uI uI) (b pMU pMU))
abbrev pMW:=x pMV pMV
abbrev pMX:=C 8 (D 10 pMP pMP) (v (c (b (B 4 tY peO) K6) (b K6 K6)) (W pMW pMW))
abbrev pMY:=B 28 pMX pMX
abbrev K7:=L 56 pMY pMY
abbrev pMZ:=A 112 (L 54 (E 6 (d (E 9 (b dC (b dC dC)) (D 9 dC (B 9 dC (B 9 dC (B 9 dC (B 9 dC (B 9 dC (C 5 (W v1 v1) mP)))))))) (b hY (b v9 v9))) (E 2 (d (u pL1 pL1) v9) (G 1 (L 1 (d sZ (d g7 (d cG (e sQ sO)))) (c (b (b (d (a (f (f (H 1 aT GI) ps5) FY) FZ) (d pL3 pL3)) mY) (b pL4 pL4)) (b mY (b mX (b pL6 pL6))))) (b (b (b (d (d (a (d Y3 lL) (e fG pi4)) (b pL7 pL7)) (b pL8 pL8)) m0) (b pL9 pL9)) (b m0 (b mZ (b pMB pMB))))))) (B 27 pMM pMM)) K7
abbrev pM0:=A 112 K7 K7
abbrev pM1:=A 448 (D 181 pMZ pMZ) (D 224 pM0 pM0)
abbrev pM2:=a m4 a0
abbrev pM3:=a pM2 pM2
abbrev wQ:=a pM3 pM3
abbrev pM4:=a wQ wQ
abbrev wR:=a (a (a t7 mN) wQ) pM4
abbrev K8:=a (a (a eT aE) eF) pJ0
abbrev pM5:=a (a sB hG) mN
abbrev K9:=h (g (c K8 K8) (a (a pm3 paR) KD)) (W pM4 (g pM5 pM5))
abbrev La:=d K9 (c wR wR)
abbrev Lb:=W wR (g (g K8 (a (a DL hG) mN)) (a (a (a hK hG) mN) wQ))
abbrev pM6:=C 5 (m Lb Lb) (k Lb K9)
abbrev wS:=C 15 (C 9 (k (k (c (my 2 255 240) wR) K9) La) pM6) (C 6 pM6 (k La La))
abbrev Lc:=my 31 63 31
abbrev Ld:=my 34 63 31
abbrev pM7:=B 135 wS (B 105 wS (B 60 (A 21 (l (F 21 (b Lc (b Lc Lc)) (C 6 (k pKB Kp) Kq)) (f (d (d pIX wK) (b hY JJ)) (b Ld (b Ld Ld)))) (A 6 pIZ (F 3 Ks Ks))) (B 30 wS wS)))
abbrev pM8:=B 165 pM7 pM7
abbrev pM9:=B 330 pM8 pM8
lemma p2M:Aug 63 703 763 22130 0 0 0:=F 14763 p13 (F 7273 (C 3115 (C 2200 (A 1131 (A 522 JG JG) (A 609 JG (F 261 (D 174 JF JF) pEA))) (D 1100 pET pET)) (A 1474 (F 770 (C 352 (D 286 p17 (A 143 pGS pGS)) Kj) pIQ) (F 704 pIQ (C 352 Kj Kj)))) (F 4515 (F 1760 (C 382 (D 196 (A 210 pIW pIW) pJ9) (D 196 (B 66 (A 60 pKI pKI) pJ8) pJ9)) (F 880 pKM pKM)) (F 2130 (C 810 (A 1008 (F 504 (L 63 (b pKN pKN) (b (B 63 (b eC (b KP KP)) p2E) (b KP (b pKU pKU)))) KW) (F 504 KW KW)) pM1) (C 1320 pM1 (D 660 pM9 pM9)))))

end Window63.Trees

namespace Window63

theorem span_62_556 : CriticalTensor.Spans 62 556 615 17222 := CriticalAugmented.zero_iff_spans.mp Trees.p2K
theorem span_62_557 : CriticalTensor.Spans 62 557 616 17253 := CriticalAugmented.zero_iff_spans.mp Trees.p2L
theorem span_63_703 : CriticalTensor.Spans 63 703 763 22130 := CriticalAugmented.zero_iff_spans.mp Trees.p2M

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (62,556,615,17222),
  (62,557,616,17253),
  (63,703,763,22130)]

theorem count : cases.length = 3 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_62_556,
      span_62_557,
      span_63_703,by simp⟩
  exact all _ mem

end Window63

/- # Three constant-deficit progressions through first side 63

Both parities of row 62 have deficit 28 between widths 556 and 1784.
On row 63 the odd widths from 703 to 3749 have deficit 29. Each interval
ends exactly where the deficit increases by two on that parity.
-/

namespace Window63Rows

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

theorem row62_iff {b : ℕ} (hb : 62≤b) :
    62*b-2*rank 62 b (62-3)=28 ↔ 556≤b ∧ b<1785 := by
  rw [DeficitCensus.criterion (by decide : 3≤28) (by decide) hb]
  omega

theorem row63_iff {b : ℕ} (hb : 63≤b) :
    63*b-2*rank 63 b (63-3)=29 ↔ 703≤b ∧ b<3751 ∧ b%2=1 := by
  rw [DeficitCensus.criterion (by decide : 3≤29) (by decide) hb]
  omega

theorem next_changes :
    62*1786-2*rank 62 1786 (62-3)=30 ∧
    62*1785-2*rank 62 1785 (62-3)=30 ∧
    63*3751-2*rank 63 3751 (63-3)=31 := by decide +kernel

theorem row62_556 {b : ℕ} (low : 556≤b) (hi : b<1785) (par : b%2=0) :
    Spans 62 b (b+(62-3)) (rank 62 b (62-3)) := by
  have level := (row62_iff (by omega : 62≤b)).mpr ⟨low,hi⟩
  exact extend (u:=556) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window63.span_62_556

theorem row62_557 {b : ℕ} (low : 557≤b) (hi : b<1785) (par : b%2=1) :
    Spans 62 b (b+(62-3)) (rank 62 b (62-3)) := by
  have level := (row62_iff (by omega : 62≤b)).mpr ⟨by omega,hi⟩
  exact extend (u:=557) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window63.span_62_557

theorem row63_703 {b : ℕ} (low : 703≤b) (hi : b<3751) (par : b%2=1) :
    Spans 63 b (b+(63-3)) (rank 63 b (63-3)) := by
  have level := (row63_iff (by omega : 63≤b)).mpr ⟨low,hi,par⟩
  exact extend (u:=703) (by decide) (by decide) low (by omega) (by decide)
    (by decide) level Window63.span_63_703

theorem intervals (a b : ℕ)
    (hit : (a=62 ∧ 556≤b ∧ b<1785) ∨ (a=63 ∧ 703≤b ∧ b<3751 ∧ b%2=1)) :
    let c:=b+(a-3)
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  rcases hit with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi,par⟩
  · rcases Nat.mod_two_eq_zero_or_one b with even|odd
    · exact row62_556 lo hi even
    exact row62_557 (by omega) hi odd
  exact row63_703 lo hi par

end Window63Rows

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R3.H1 := by
  exact Window63Rows.intervals
