import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3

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

/- # A double-width panel for odd shifted sides

At middle length a, the panel has width 2(a−2). A group of b rows
and r points uses (ab−3r)/2 third-axis fibers, with two fewer in the
first group because of the prescribed mask. Row pairs and triples
interpolate every odd sample rate compatible with the fiber count.
The elementary padding steps follow the even-shift construction.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace DoubleWide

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

private theorem fourSeed : Aug 3 4 3 3 1 0 3 := by
  have line : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
  have left : Aug 3 2 3 0 3 3 1 :=
    split_first (r₁:=0) (r₂:=0) (α:=3) line two_two_three
  have rev : Aug 3 2 3 0 1 3 3 :=
    swap_first_second (swap_last_two (swap_first_second left))
  exact split_second (β:=0) (r₁:=0) (r₂:=3) rev triple

def mass (a : ℕ) := a*(a-2)

def Block (a b r : ℕ) : Prop :=
  ∃ z : ℕ, 2*z+3*r=a*b ∧ Aug b a (2*(a-2)) r (mass a-r) 0 z

def Frame (u a b r : ℕ) : Prop :=
  ∃ z : ℕ, 2*z+3*r+4=a*b ∧
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      b a (2*(a-2)) r (mass a-r) 0 z

private theorem pairCore {a s z : ℕ} (hs : 1 ≤ s) (width : 3*s+z=a) :
    Aug 2 a (2*s) (2*s) (s*s) 0 z := by
  have seed : Aug 2 (2*s) (2*s) (2*s) 0 0 0 := by
    simpa using pencil (n:=2*s) (k:=2*s) (by omega) le_rfl
  have hit := pad seed (p:=s) (q:=1) (by omega) (by omega) s z
  simpa only [show 2*s+s+z=a by omega,Nat.zero_add,Nat.one_mul] using hit

private theorem pairCost {a s g : ℕ} (width : 2*g+3*s=a) (hs : 1 ≤ s) (hg : 1 ≤ g) :
    s*s+(g+2*s)*(2*(a-2)-2*s)=mass a-2*s := by
  subst a
  apply Nat.eq_sub_of_add_eq
  unfold mass
  have he : 2*g+3*s-2+2=2*g+3*s := by omega
  have hw : 2*(2*g+3*s-2)-2*s+2*s=2*(2*g+3*s-2) := by omega
  nlinarith only [congrArg (s*·) he,congrArg ((g+2*s)*·) hw]

theorem pair {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a) (parity : s%2=a%2) :
    Block a 2 (2*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have seed := pairCore (a:=a) (z:=2*g) hs (by omega)
  have hit := columns seed (p:=g+2*s) (by omega) (2*(a-2)-2*s)
  rw [pairCost width hs hg,Nat.add_sub_of_le (by omega : 2*s ≤ 2*(a-2))] at hit
  exact ⟨2*g,by omega,hit⟩

/-- Split each rank-three group down to one of two small seeds. -/
private theorem tripleCore {a x z : ℕ} (sum : x+z+4=2*a) (low : 2 ≤ z) :
    Aug 3 a 3 3 x 0 z := by
  by_cases even : x%2=0
  · have hit := pad threeSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
    rwa [show 3+x/2+(z-2)/2=a by omega,
      show 0+2*(x/2)=x by omega,show 2+2*((z-2)/2)=z by omega] at hit
  · have hit := pad fourSeed (p:=2) (q:=2) (by decide) (by decide) (x/2) ((z-2)/2)
    rwa [show 4+x/2+(z-2)/2=a by omega,
      show 1+2*(x/2)=x by omega,show 3+2*((z-2)/2)=z by omega] at hit

private theorem triples {a x z s : ℕ} (hs : 1 ≤ s)
    (total : x+z+3*s+1=2*a) (low : 2 ≤ z) :
    Aug 3 a (3*s) (3*s) (x*s) 0 z := by
  induction s,hs using Nat.le_induction generalizing z with
  | base => simpa using tripleCore (a:=a) (x:=x) (z:=z) (by omega) low
  | succ s hs ih =>
    have prev := ih (z:=z+3) (by omega) (by omega)
    have next := tripleCore (a:=a) (x:=x) (z:=z+3*s) (by omega) (by omega)
    rw [Nat.mul_succ 3 s,Nat.mul_succ x s]
    exact split_third (γ:=z) (r₁:=3*s) (r₂:=3) prev next

theorem trio {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a) (parity : s%2=a%2) :
    Block a 3 (3*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have seed := triples hs (a:=a) (x:=g+3*s-1) (z:=3*g) (by omega) (by omega)
  have hit := columns seed (p:=g+2*s) (by omega) (2*(a-2)-3*s)
  have cost : (g+3*s-1)*s+(g+2*s)*(2*(a-2)-3*s)=mass a-3*s := by
    apply Nat.eq_sub_of_add_eq
    unfold mass
    have ha : a-2+2=a := by omega
    have hw : 2*(a-2)-3*s+3*s=2*(a-2) := by omega
    have hz : g+3*s-1+1=g+3*s := by omega
    nlinarith only [congrArg (s*·) ha,congrArg ((g+2*s)*·) hw,
      congrArg (·*s) hz,congrArg (·*s) width,congrArg (·*(a-2)) width]
  rw [cost,Nat.add_sub_of_le (by omega : 3*s ≤ 2*(a-2))] at hit
  exact ⟨3*g,by omega,hit⟩

private def mark (u i j k : ℕ) := Masked.firstMask i j (u+k)

/-- The first two middle slices require no additional first or last
fibers. In either slice the mask supplies an entire row. -/
private theorem firstTwo (u s : ℕ) :
    Masked.Aug (mark u) 2 2 (2*s) 0 0 (2*s) 0 := by
  have row (j : ℕ) (hj : j < 2) :
      Masked.Aug (fun i t k => mark u i (j+t) k) 2 1 (2*s) 0 0 (2*s) 0 := by
    apply Masked.swap_first_second (s:=fun t i k => mark u i (j+t) k)
    apply Masked.matrix_leaf
    let T := {p : Fin (2-0-0) × Fin (2*s-0-0) // mark u p.1.val (j+0) p.2.val = false}
    let f : T → Fin (2*s) := fun z => z.val.2
    have nz (z : T) : z.val.1.val ≠ 0 := by
      intro e
      have he := z.property
      simp [mark,Masked.firstMask,e,hj] at he
    have inj : Function.Injective f := by
      intro p q e
      exact Subtype.ext (Prod.ext (Fin.ext (by have := nz p;have := nz q;omega)) e)
    change Fintype.card T ≤ 2*s
    exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le
  exact Masked.split_second (β:=2*s) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by have left := row 0 (by decide); simp only [Nat.zero_add] at left; exact left) (row 1 (by decide))

private theorem extra {a p : ℕ} (u t : ℕ) (room : p+2 ≤ a) :
    Masked.Aug (fun i j k => mark u i j (t+k)) 2 a 1 0 p 0 (2*(a-p)-2) := by
  apply Masked.swap_last_two (s:=fun i k j => mark u i j (t+k))
  apply Masked.swap_first_second (s:=fun k i j => mark u i j (t+k))
  apply Masked.matrix_leaf
  let T := {z : Fin (2-0-0) × Fin (a-0-p) // mark u z.1.val z.2.val (t+0) = false}
  have good (z : T) (h : z.val.1.val=0) : 2 ≤ z.val.2.val := by
    have he := z.property
    by_contra! low
    simp [mark,Masked.firstMask,h,low] at he
  let f : T → Fin (2*(a-p)-2) := fun z =>
    ⟨if z.val.1.val=0 then z.val.2.val-2 else a-p-2+z.val.2.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq := congrArg Fin.val he
    have hi := good i
    have hj := good j
    dsimp [f] at eq
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> split_ifs at eq <;> omega
  change Fintype.card T ≤ 2*(a-p)-2
  exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le

private theorem addMasked {u a r x z p : ℕ} (core : Masked.Aug (mark u) 2 a r r x 0 z)
    (room : p+2 ≤ a) (eq : z+r=2*(a-p)-2) (n : ℕ) :
    Masked.Aug (mark u) 2 a (r+n) r (x+p*n) 0 z := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.mul_succ p n,←Nat.add_assoc r n 1,←Nat.add_assoc x (p*n) p]
    exact Masked.split_third (γ:=z) (r₁:=r) (r₂:=0) (β₁:=0) (β₂:=0) ih
      (by rw [eq];exact extra u _ room)

theorem markedPair {a s : ℕ} (hs : 1 ≤ s) (fit : 3*s+2 ≤ a)
    (parity : s%2=a%2) (u : ℕ) : Frame u a 2 (2*s) := by
  let g := (a-3*s)/2
  have hg : 1 ≤ g := by dsimp [g];omega
  have width : 2*g+3*s=a := by dsimp [g];omega
  have base : Masked.Aug (mark u) 2 a (2*s) (2*s) (s*s) 0 (2*g-2) := by
    have rest := pairCore (a:=a-2) (z:=2*g-2) hs (by omega)
    have hit := Masked.split_second (β:=0) (r₁:=0) (r₂:=2*s) (s:=mark u)
      (a:=2) (b₁:=2) (b₂:=a-2) (c:=2*s) (α₁:=0) (γ₁:=0) (α₂:=s*s) (γ₂:=2*g-2)
      (by rw [Nat.zero_add];exact firstTwo u s) (Masked.ordinary rest)
    simpa only [Nat.zero_add,show 2+(a-2)=a by omega] using hit
  have hit := addMasked base (p:=g+2*s) (by omega) (by omega) (2*(a-2)-2*s)
  rw [pairCost width hs hg,Nat.add_sub_of_le (by omega : 2*s ≤ 2*(a-2))] at hit
  exact ⟨2*g-2,by omega,hit⟩

private theorem join {u a h r b s : ℕ} (start : Frame u a h r) (next : Block a b s)
    (cost : r+s ≤ mass a) : Frame u a (h+b) (r+s) := by
  obtain ⟨x,eq,first⟩ := start
  obtain ⟨y,ey,last⟩ := next
  rw [show mass a-r=mass a-(r+s)+s by omega] at first
  rw [show mass a-s=mass a-(r+s)+r by omega] at last
  exact ⟨x+y,by rw [Nat.mul_add a h b];omega,
    Masked.split_first (α:=mass a-(r+s)) (r₁:=r) (r₂:=s) first (Masked.ordinary last)⟩

/-- The first seven rows have rates x, x+2, x−2 on two, two and three
rows respectively. This gives exactly two fewer points than rate x. -/
private theorem seven {a x : ℕ} (hx : 3 ≤ x) (fit : 3*x+8 ≤ a) (parity : x%2=a%2)
    (u : ℕ) (budget : x*7-2 ≤ mass a) : Frame u a 7 (x*7-2) := by
  have first := markedPair (a:=a) (s:=x) (by omega) (by omega) parity u
  have next := pair (a:=a) (s:=x+2) (by omega) (by omega) (by omega)
  have last := trio (a:=a) (s:=x-2) (by omega) (by omega) (by omega)
  have result := join (join first next (by omega)) last (by omega)
  rwa [show 2*x+2*(x+2)+3*(x-2)=x*7-2 by omega] at result

theorem build {a x h : ℕ} (hx : 3 ≤ x) (fit : 3*x+8 ≤ a) (parity : x%2=a%2)
    (hh : h=7 ∨ 9 ≤ h) (u : ℕ) (cost : x*h-2 ≤ mass a) :
    Frame u a h (x*h-2) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have avail := Nat.mul_le_mul_left x (by omega : 7 ≤ h)
    have start := seven hx fit parity u (by omega)
    by_cases eq : h=7
    · subst h
      exact start
    by_cases ten : h=10
    · subst h
      have extra := trio (a:=a) (s:=x) (by omega) (by omega) parity
      have result := join start extra (by omega)
      rwa [show x*7-2+3*x=x*10-2 by omega] at result
    have sum : x*(h-2)-2+2*x=x*h-2 := by
      have eqh := congrArg (x*·) (show h-2+2=h by omega)
      rw [Nat.mul_add] at eqh
      have ample := Nat.mul_le_mul_right (h-2) hx
      omega
    have prev := ih (h-2) (by omega) (by omega) (by omega)
    have more := join prev (pair (a:=a) (s:=x) (by omega) (by omega) parity) (by omega)
    rwa [sum,show h-2+2=h by omega] at more

end DoubleWide

/-- A double-width panel at any affordable height from nine upwards. -/
theorem double_wide {d x h m : ℕ} (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x≤d)
    (hh : 9 ≤ h) (u : ℕ) (count : m+(x*h-2)=(2*d+x)*(2*d+x-2)) :
    Masked.Aug (fun i j k => Masked.firstMask i j (u+k))
      h (2*d+x) (2*(2*d+x-2)) (x*h-2) m 0 ((d-x)*h+1) := by
  obtain ⟨z,balance,result⟩ := DoubleWide.build (a:=2*d+x) hx (by omega) (by omega)
    (Or.inr hh) u (by unfold DoubleWide.mass;omega)
  have enough := Nat.mul_le_mul_right h hx
  have room := Nat.mul_le_mul_right h (by omega : x≤d)
  rw [Nat.add_mul,Nat.mul_assoc] at balance
  have eq : z=(d-x)*h+1 := by rw [Nat.sub_mul];omega
  rwa [eq,show DoubleWide.mass (2*d+x)-(x*h-2)=m by unfold DoubleWide.mass;omega] at result

end CriticalTensor.GapTransfers

/- # Wide cut for odd shifts at unit surplus

The cut costs d+3x first-axis fibers, so it fits the 2d budget if and
only if 3x ≤ d. The remaining third-axis width is h−3L+3.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def OddRest (d x y : ℕ) : Prop :=
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  Masked.Aug Masked.firstMask h (2*d+x) (h-3*L+3)
    ((d-x)*h+1) (d-3*x) 0 (x*h-2)

/-- The point count fixes both the price and the affordability criterion. -/
theorem double_wide_cost {d x y : ℕ} (hx : 3 ≤ x) (hd : 3 ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let h := 4*d+x+y-5
    d+3*x+(x*h-2)=(2*d+x)*(2*d+x-2) ∧ (d+3*x ≤ 2*d ↔ 3*x ≤ d) := by
  intro h
  have height : h+5=4*d+x+y := by dsimp [h];omega
  have pos : 2 ≤ x*h := by nlinarith only [hx,show 1 ≤ h by omega]
  have width := congrArg ((2*d+x)*·) (show 2*d+x-2+2=2*d+x by omega)
  refine ⟨?_,by omega⟩
  nlinarith only [area,width,congrArg (x*·) height,Nat.sub_add_cancel pos]

theorem odd_rest_implies_left {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddRest d x y) :
    let h := 4*d+x+y-5
    Masked.Aug Masked.firstMask h (2*d+x) (2*d+y) (x*y-3+d*(x+y)) (2*d) 0 0 := by
  intro h
  let w := h-3*(2*d+x-2)+3
  have height : h+5=4*d+x+y := by dsimp [h];omega
  have length : 3*d ≤ y := by
    by_contra! low
    nlinarith only [area,Nat.mul_le_mul_right d hd,Nat.mul_le_mul_left x low.le,
      Nat.mul_le_mul_right d (by omega : 9≤d)]
  have width : w+2*(2*d+x-2)=2*d+y := by dsimp [w];omega
  have cost : (d-x)*h+1+(x*h-2)=x*y-3+d*(x+y) := by
    have largest : 3 ≤ x*y := by nlinarith only [hx,show 1≤y by omega]
    have least : 2 ≤ x*h := by nlinarith only [hx,show 1≤h by omega]
    have eq := congrArg (·*h) (Nat.sub_add_cancel (by omega : x≤d))
    nlinarith only [eq,area,congrArg (d*·) height,Nat.sub_add_cancel largest,Nat.sub_add_cancel least]
  have count := (double_wide_cost hx (by omega) area).1
  have panel := double_wide hx odd hd (by omega : 9≤h) w count
  have hit := Masked.split_third (s:=Masked.firstMask) (a:=h) (b:=2*d+x)
    (γ:=0) (c₁:=w) (c₂:=2*(2*d+x-2)) (r₁:=(d-x)*h+1) (r₂:=x*h-2)
    (α₁:=d-3*x) (α₂:=d+3*x) (β₁:=0) (β₂:=0)
    (by rw [Nat.zero_add];exact core) (by rw [Nat.zero_add];exact panel)
  rwa [width,cost,show d-3*x+(d+3*x)=2*d by omega] at hit

end CriticalTensor.GapTransfers

/- # Recover tangent span from the double-width remainder -/

namespace CriticalTensor.GapTransfers

theorem of_odd_rest {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddRest d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have positive : 2 ≤ y := by
    by_contra! low
    have bound := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
    nlinarith only [area,bound,hd,Nat.mul_le_mul_right d (by omega : 9≤d)]
  apply of_left (by omega) (by omega : 2 ≤ x) positive area
  unfold Left
  dsimp only
  rw [show 2*d+y+(2*d+x-3)-2=4*d+x+y-5 by omega]
  exact odd_rest_implies_left hx odd hd area core

end CriticalTensor.GapTransfers

/- # Linear-size panel problem for an odd shift -/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

/-- For a fixed odd shift x and fixed p, the number of ordinary
points grows linearly with X. -/
def OddLinear (d x p X : ℕ) : Prop :=
  Masked.Aug Masked.firstMask X (2*d+x) (X+3) (p*X-2)
    (((2*d+x-2*p)*X+3*x+5*d)/2) 0 ((d-p)*X+1)

end CriticalTensor.GapTransfers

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

/- # Two-axis reduction for odd shifts

Let A=2d+x, L=A−2 and H=4d+x+y−5. Write d=zx+p and q=2z+1.
After the initial width-2L cut, remove q identical first-axis panels
of width L, and then z−1 more last-axis panels of width 2L.
The remaining dimensions are X, A and X+3 where X=H−qL. The ordinary
point count is pX−2. The construction works at both parities of d. -/

namespace CriticalTensor.GapTransfers.OddPanels

open CriticalAugmented

/-- Each repeated panel sees the same first-axis fiber count, including
the ordinary samples in all other summands. -/
private theorem attach {w A L X r α γ R U V q : ℕ} (hx : 0 < X)
    (core : Masked.Aug Masked.firstMask X A w r (α+q*R) 0 γ)
    (block : Masked.Aug diagonal L A w R U 0 V)
    (sum : U+R=α+q*R+r) :
    Masked.Aug Masked.firstMask (X+q*L) A w (r+q*R) α 0 (γ+q*V) := by
  induction q generalizing α with
  | zero => simpa using core
  | succ q ih =>
    rw [Nat.succ_mul q R] at core sum
    have eq : α+R+q*R=α+(q*R+R) := by omega
    have left := ih (α:=α+R) (by rwa [eq]) (by omega)
    have mask : (fun i j k => Masked.firstMask (X+q*L+i) j k) = diagonal := by
      funext i j k
      simp [Masked.firstMask,diagonal,show X ≠ 0 by omega]
    have e : U=α+(r+q*R) := by omega
    have result := Masked.split_first (s:=Masked.firstMask)
      (a₁:=X+q*L) (a₂:=L) (b:=A) (c:=w) (α:=α)
      (r₁:=r+q*R) (r₂:=R) (β₁:=0) (β₂:=0) (γ₁:=γ+q*V) (γ₂:=V)
      left (by rw [mask,← e];exact block)
    simpa only [Nat.succ_mul q,← Nat.add_assoc] using result

def Middle (d x y q X : ℕ) : Prop :=
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  let R := (d-x)*L+1
  Masked.Aug Masked.firstMask X (2*d+x) (h-3*L+3) ((d-x)*X+1-q)
    (d-3*x+q*R) 0 (x*X+q-2)

/-- Restore all q identical first-axis panels. -/
theorem of_middle {d x y q X : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (hq : 3 ≤ q)
    (cut : X+q*(2*d+x-2)=4*d+x+y-5) (big : 9 ≤ X)
    (fit : q ≤ (d-x)*X+1) (core : Middle d x y q X) : OddRest d x y := by
  let h := 4*d+x+y-5
  let w := h-3*(2*d+x-2)+3
  let L := 2*d+x-2
  let R := (d-x)*L+1
  let α := d-3*x
  let γ := x*X+q-2
  obtain ⟨u,v,head,tail,block⟩ := panel hx odd hd area
  change X+q*L=h at cut
  change u+2*R+2=(d+x)*w at head
  change v+R=d*L at tail
  have ample : 3*L ≤ h := by
    have h₁ := Nat.mul_le_mul_right L hq
    omega
  have width : w+3*L=h+3 := by dsimp only [w,L] at *; omega
  have dt : d-x+x=d := by omega
  have slots : (d-x)*X+1-q+q*R=(d-x)*h+1 := by
    rw [← cut]
    dsimp only [R]
    nlinarith only [Nat.sub_add_cancel fit]
  have count : γ+q*v=x*h-2 := by
    have lv : v+1=x*L := by
      dsimp only [R] at tail
      nlinarith only [tail, congrArg (·*L) dt]
    have g : γ+2=x*X+q := by dsimp only [γ];omega
    have whole : γ+q*v+2=x*h := by
      rw [← cut]
      nlinarith only [g,congrArg (q*·) lv]
    omega
  have price : u+R=α+q*R+((d-x)*X+1-q) := by
    rw [Nat.add_assoc,Nat.add_comm (q*R),slots]
    have c := (double_wide_cost hx (by omega) area).1
    change d+3*x+(x*h-2)=(2*d+x)*L at c
    have high : 2 ≤ x*h := by
      have := Nat.mul_le_mul hx (show 9 ≤ h by omega)
      omega
    have va : α+3*x=d := Nat.sub_add_cancel hd
    have eqR : R=(d-x)*L+1 := rfl
    nlinarith only [c,Nat.sub_add_cancel high,head,va,eqR,
      congrArg ((d+x)*·) width,congrArg (·*h) dt,congrArg (·*L) dt]
  have result := attach (q:=q) (r:=(d-x)*X+1-q) (α:=α) (γ:=γ)
    (w:=w) (A:=2*d+x) (L:=L) (R:=R) (by omega) core block price
  rw [cut,slots,count] at result
  exact result

end CriticalTensor.GapTransfers.OddPanels

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace OddPanels

private theorem repeat_last {d x X w r α γ m n : ℕ}
    (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d) (big : 9 ≤ X)
    (count : m+(x*X-2)=(2*d+x)*(2*d+x-2))
    (core : Masked.Aug Masked.firstMask X (2*d+x) w r α 0 (γ+n*(x*X-2)))
    (room : γ+(r+n*(x*X-2))=(d-x)*X+1+(x*X-2)) :
    Masked.Aug Masked.firstMask X (2*d+x) (w+n*(2*(2*d+x-2))) (r+n*(x*X-2))
      (α+n*m) 0 γ := by
  induction n generalizing γ with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n (x*X-2)] at core room
    have eq : γ+(x*X-2)+n*(x*X-2)=γ+(n*(x*X-2)+(x*X-2)) := by omega
    have left := ih (γ:=γ+(x*X-2)) (by rwa [eq]) (by omega)
    have right := double_wide hx odd hd big (w+n*(2*(2*d+x-2))) count
    rw [show (d-x)*X+1=γ+(r+n*(x*X-2)) by omega] at right
    have result := Masked.split_third (s:=Masked.firstMask) (γ:=γ)
      (r₁:=r+n*(x*X-2)) (r₂:=x*X-2) (β₁:=0) (β₂:=0) left right
    simpa only [Nat.succ_mul n,← Nat.add_assoc] using result

end OddPanels

/-- Write d=zx+p and q=2z+1. Remove q first-axis panels of width L
and z−1 last-axis panels of width 2L, where L=2d+x−2.
The remaining two outside widths differ by three. -/
theorem odd_linear_implies_rest {d x y z p X : ℕ}
    (hx : 3 ≤ x) (odd : x%2=1) (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2)
    (hz : 1 ≤ z) (hp : 1 ≤ p) (divide : d=z*x+p)
    (cut : X+(2*z+1)*(2*d+x-2)=4*d+x+y-5) (big : 9 ≤ X)
    (core : OddLinear d x p X) : OddRest d x y := by
  let h := 4*d+x+y-5
  let L := 2*d+x-2
  let R := (d-x)*L+1
  let q := 2*z+1
  let n := z-1
  let γ := x*X+q-2
  let m := d+3*x+x*(q*L)
  let num := (2*d+x-2*p)*X+3*x+5*d
  change X+q*L=h at cut
  have hpos : 2 ≤ x*h := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx (by omega))
  have xpos : 2 ≤ x*X := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx big)
  have qn : q=2*n+3 := by dsimp [q,n];omega
  have hq : 3 ≤ q := by omega
  have px : p+n*x=d-x := by
    have eq := congrArg (·*x) (show n+1=z by dsimp [n];omega)
    rw [Nat.add_mul,one_mul] at eq
    omega
  have count : m+(x*X-2)=(2*d+x)*L := by
    have e := (double_wide_cost hx (by omega) area).1
    change d+3*x+(x*h-2)=(2*d+x)*L at e
    dsimp only [m]
    nlinarith only [e,congrArg (x*·) cut,Nat.sub_add_cancel hpos,Nat.sub_add_cancel xpos]
  have width : X+3+n*(2*L)=h-3*L+3 := by
    have e := congrArg (·*L) qn
    have eq : X+3+n*(2*L)+3*L=h+3 := by nlinarith only [cut,e]
    omega
  have ps : 2 ≤ p*X := le_trans (by omega : 2 ≤ X) (Nat.le_mul_of_pos_left X hp)
  have pay : p*X-2+n*(x*X-2)+q=(d-x)*X+1 := by
    nlinarith only [congrArg (·*X) px,congrArg (n*·) (Nat.sub_add_cancel xpos),
      Nat.sub_add_cancel ps,qn]
  have fit : q ≤ (d-x)*X+1 := by omega
  have samples : p*X-2+n*(x*X-2)=(d-x)*X+1-q := by omega
  have gt : γ+2=x*X+q := by dsimp [γ];omega
  have extra : γ+n*(x*X-2)=(d-p)*X+1 := by
    have high : x ≤ d := by omega
    have pt : p ≤ d := by omega
    nlinarith only [gt,pay,Nat.sub_add_cancel ps,
      congrArg (·*X) (Nat.sub_add_cancel high),congrArg (·*X) (Nat.sub_add_cancel pt)]
  have price : num/2+n*m=d-3*x+q*R := by
    have qx : 2*d+x-2*p=q*x := by
      have eq : q*x=2*(z*x)+x := by dsimp [q];ring
      omega
    have block : m+x*X=2*R+3*x*L := by
      dsimp only [R]
      nlinarith only [count,Nat.sub_add_cancel xpos,
        congrArg (·*L) (show d-x+x=d by omega)]
    have eq : num+2*(n*m)=2*(d-3*x+q*R) := by
      have gm : m=d+3*x+x*(q*L) := rfl
      dsimp only [num]
      rw [qx]
      nlinarith only [gm,congrArg (q*·) block,congrArg (·*m) qn,Nat.sub_add_cancel hd]
    omega
  have result := OddPanels.repeat_last (n:=n) (w:=X+3) (r:=p*X-2)
    (γ:=γ) (m:=m) (α:=num/2) hx odd hd big count (by rw [extra];exact core) (by omega)
  change Masked.Aug Masked.firstMask X (2*d+x) (X+3+n*(2*L)) _ _ _ _ at result
  rw [width,samples,price] at result
  exact OddPanels.of_middle hx odd hd area hq cut big fit result

end CriticalTensor.GapTransfers

/- # Automatic choice of a linear-size core for odd shifts

For odd x≥3 satisfying the area equation, d modulo x is at least two.
Thus the canonical division d=zx+p with z=floor(d/x) always leaves
a positive height X, sufficient for the double-width construction.
The remaining three dimensions are less than 5d. -/

namespace CriticalTensor.GapTransfers

def oddHeight (d x y : ℕ) :=
  4*d+x+y-5-(2*(d/x)+1)*(2*d+x-2)

def OddCore (d x y : ℕ) := OddLinear d x (d%x) (oddHeight d x y)

private theorem no_small_remainder {x a b c : ℕ} (lo : 1 ≤ c) (hi : c < x)
    (eq : x*a=x*b+c) : False := by
  have less : b < a := by
    by_contra! rev
    have h := Nat.mul_le_mul_left x rev
    omega
  have next := Nat.mul_le_mul_left x less
  rw [Nat.mul_succ] at next
  omega

theorem odd_bounds {d x y : ℕ} (hx : 3 ≤ x) (hd : 3*x ≤ d)
    (area : x*y+5*d=4*d*d+2) :
    let h := 4*d+x+y-5
    let L := 2*d+x-2
    let z := d/x
    let p := d%x
    let X := oddHeight d x y
    3 ≤ z ∧ 2 ≤ p ∧ p < x ∧ d=z*x+p ∧ X+(2*z+1)*L=h ∧
      9 ≤ X ∧ X < 2*L ∧ X+3 < 5*d ∧
      x*X+d+3*x=2*p*L+2 := by
  intro h L z p X
  have pos : 0<x := by omega
  have reps : 3 ≤ z := (Nat.le_div_iff_mul_le pos).mpr hd
  have bound : p < x := Nat.mod_lt _ pos
  have divide : d=z*x+p := by rw [Nat.mul_comm z x]; exact (Nat.div_add_mod d x).symm
  have hp : 2 ≤ p := by
    by_contra! small
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · have eq : d=z*x := by omega
      apply no_small_remainder (x:=x) (a:=y+5*z) (b:=4*z*d) (c:=2) (by decide) (by omega)
      nlinarith only [area,eq,congrArg (·*d) eq]
    · have eq : d=z*x+1 := by omega
      apply no_small_remainder (x:=x) (a:=y+5*z) (b:=4*z*(d+1)) (c:=1) (by decide) (by omega)
      nlinarith only [area,eq,congrArg (·*d) eq]
  have high : 9 ≤ h := by dsimp [h];omega
  have size : L+2=2*d+x := by dsimp [L];omega
  have cost := (double_wide_cost hx (by omega) area).1
  change d+3*x+(x*h-2)=(2*d+x)*L at cost
  have hpos : 2 ≤ x*h := le_trans (by decide : 2 ≤ 3*9) (Nat.mul_le_mul hx high)
  have eq : 2*d+x=(2*z+1)*x+2*p := by nlinarith only [divide]
  have exactCost : x*h+d+3*x=x*((2*z+1)*L)+2*p*L+2 := by
    nlinarith only [cost,congrArg (·*L) eq,Nat.sub_add_cancel hpos]
  have room : 9+(2*z+1)*L ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have lower := Nat.mul_le_mul_right L hp
    nlinarith only [exactCost, lower, size, hd, hx]
  have cut : X+(2*z+1)*L=h := by
    change h-(2*z+1)*L+(2*z+1)*L=h
    omega
  have id : x*X+d+3*x=2*p*L+2 := by nlinarith only [exactCost,congrArg (x*·) cut]
  have upper : X < 2*L := by
    by_contra! large
    have lhs := Nat.mul_le_mul_left x large
    have rhs := Nat.mul_le_mul_right L bound.le
    nlinarith only [id,lhs,rhs,hx,Nat.zero_le d]
  exact ⟨reps,hp,bound,divide,cut,by omega,upper,by omega,id⟩

theorem odd_core_implies_rest {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddCore d x y) : OddRest d x y := by
  obtain ⟨reps,pos,_,divide,cut,big,_⟩ := odd_bounds hx hd area
  exact odd_linear_implies_rest hx odd hd area (by omega) (by omega) divide cut big core

theorem of_odd_core {d x y : ℕ} (hx : 3 ≤ x) (odd : x%2=1)
    (hd : 3*x ≤ d) (area : x*y+5*d=4*d*d+2) (core : OddCore d x y) :
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) :=
  of_odd_rest hx odd hd area (odd_core_implies_rest hx odd hd area core)

end CriticalTensor.GapTransfers

/- # Unit-surplus residues at shifted sides eleven and twenty-three

The shifted equation is x*y + 5*d = 4*d² + 2. For either odd side
there are two possible residues of d. Each residue gives one quadratic
width, and the parity refinements distinguish the even and odd levels.
-/

namespace CriticalTensor.GapTransfers

private theorem residue_law {d x y : ℕ} (area : x*y+5*d=4*d*d+2) :
    (5*(d%x))%x=(4*(d%x)*(d%x)+2)%x := by
  have e := congrArg (fun a => a%x) area
  change (x*y+5*d)%x=(4*d*d+2)%x at e
  rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at e
  have r : d%x ≡ d [MOD x] := Nat.mod_mod d x
  have step : 5*d ≡ 4*d*d+2 [MOD x] := e
  exact (r.mul_left 5).trans (step.trans (((r.mul_left 4).mul r).add_right 2).symm)

theorem shifted_eleven_iff {d y : ℕ} :
    11*y+5*d=4*d*d+2 ↔ ∃ l : ℕ,
      (d=11*l+5 ∧ y=44*l*l+35*l+7) ∨
      (d=11*l+10 ∧ y=44*l*l+75*l+32) := by
  constructor
  · intro area
    have check : ∀ r : Fin 11, (5*r.val)%11=(4*r.val*r.val+2)%11 → r.val=5 ∨ r.val=10 :=
      by decide +kernel
    have rem : d%11=5 ∨ d%11=10 :=
      check ⟨d%11,Nat.mod_lt _ (by decide)⟩ (residue_law area)
    refine ⟨d/11,?_⟩
    rcases rem with h|h
    · have eq : d=11*(d/11)+5 := by omega
      exact .inl ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
    · have eq : d=11*(d/11)+10 := by omega
      exact .inr ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
  rintro ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> ring

theorem shifted_twenty_three_iff {d y : ℕ} :
    23*y+5*d=4*d*d+2 ↔ ∃ l : ℕ,
      (d=23*l+3 ∧ y=92*l*l+19*l+1) ∨
      (d=23*l+4 ∧ y=92*l*l+27*l+2) := by
  constructor
  · intro area
    have check : ∀ r : Fin 23, (5*r.val)%23=(4*r.val*r.val+2)%23 → r.val=3 ∨ r.val=4 :=
      by decide +kernel
    have rem : d%23=3 ∨ d%23=4 :=
      check ⟨d%23,Nat.mod_lt _ (by decide)⟩ (residue_law area)
    refine ⟨d/23,?_⟩
    rcases rem with h|h
    · have eq : d=23*(d/23)+3 := by omega
      exact .inl ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
    · have eq : d=23*(d/23)+4 := by omega
      exact .inr ⟨eq,by nlinarith only [area,eq,congrArg (fun n : ℕ => n*n) eq]⟩
  rintro ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> ring

theorem eleven_exists (d : ℕ) :
    (∃ y : ℕ, 11*y+5*d=4*d*d+2) ↔ d%11=5 ∨ d%11=10 := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨l,h|h⟩ := shifted_eleven_iff.mp h <;> omega
  rintro (h|h)
  · exact ⟨_,shifted_eleven_iff.mpr ⟨d/11,.inl ⟨by omega,rfl⟩⟩⟩
  · exact ⟨_,shifted_eleven_iff.mpr ⟨d/11,.inr ⟨by omega,rfl⟩⟩⟩

theorem twenty_three_exists (d : ℕ) :
    (∃ y : ℕ, 23*y+5*d=4*d*d+2) ↔ d%23=3 ∨ d%23=4 := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨l,h|h⟩ := shifted_twenty_three_iff.mp h <;> omega
  rintro (h|h)
  · exact ⟨_,shifted_twenty_three_iff.mpr ⟨d/23,.inl ⟨by omega,rfl⟩⟩⟩
  · exact ⟨_,shifted_twenty_three_iff.mpr ⟨d/23,.inr ⟨by omega,rfl⟩⟩⟩

theorem eleven_parities (d : ℕ) :
    ((d%2=0 ∧ ∃ y : ℕ, 11*y+5*d=4*d*d+2) ↔ d%22=10 ∨ d%22=16) ∧
    ((d%2=1 ∧ ∃ y : ℕ, 11*y+5*d=4*d*d+2) ↔ d%22=5 ∨ d%22=21) := by
  rw [eleven_exists]
  omega

theorem twenty_three_parities (d : ℕ) :
    ((d%2=0 ∧ ∃ y : ℕ, 23*y+5*d=4*d*d+2) ↔ d%46=4 ∨ d%46=26) ∧
    ((d%2=1 ∧ ∃ y : ℕ, 23*y+5*d=4*d*d+2) ↔ d%46=3 ∨ d%46=27) := by
  rw [twenty_three_exists]
  omega

end CriticalTensor.GapTransfers

/- # Four linear families for odd shifts eleven and twenty-three

The selected residues are exactly the roots of the area congruence.
At each residue both the height and the ordinary count of the core
are linear functions of the quotient index. -/

namespace CriticalTensor.GapTransfers

theorem of_eleven_five {l y : ℕ} (hl : 3 ≤ l)
    (area : 11*y+5*(11*l+5)=4*(11*l+5)*(11*l+5)+2)
    (core : OddLinear (11*l+5) 11 5 (19*l+14)) :
    let d := 11*l+5
    let a := 2*d+11
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have cut : 19*l+14+(2*l+1)*(2*(11*l+5)+11-2)=4*(11*l+5)+11+y-5 := by
    rw [show 2*(11*l+5)+11-2=22*l+19 by omega]
    have eq : 19*l+14+(2*l+1)*(22*l+19)+5=4*(11*l+5)+11+y := by
      nlinarith only [area]
    omega
  have rest := odd_linear_implies_rest (d:=11*l+5) (x:=11) (y:=y) (z:=l)
    (p:=5) (X:=19*l+14) (by decide) (by decide) (by omega) area
    (by omega) (by decide) (by omega) cut (by omega) core
  exact of_odd_rest (by decide) (by decide) (by omega) area rest

theorem of_eleven_ten {l y : ℕ} (hl : 3 ≤ l)
    (area : 11*y+5*(11*l+10)=4*(11*l+10)*(11*l+10)+2)
    (core : OddLinear (11*l+10) 11 10 (39*l+49)) :
    let d := 11*l+10
    let a := 2*d+11
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have cut : 39*l+49+(2*l+1)*(2*(11*l+10)+11-2)=4*(11*l+10)+11+y-5 := by
    rw [show 2*(11*l+10)+11-2=22*l+29 by omega]
    have eq : 39*l+49+(2*l+1)*(22*l+29)+5=4*(11*l+10)+11+y := by
      nlinarith only [area]
    omega
  have rest := odd_linear_implies_rest (d:=11*l+10) (x:=11) (y:=y) (z:=l)
    (p:=10) (X:=39*l+49) (by decide) (by decide) (by omega) area
    (by omega) (by decide) (by omega) cut (by omega) core
  exact of_odd_rest (by decide) (by decide) (by omega) area rest

theorem of_twenty_three_three {l y : ℕ} (hl : 3 ≤ l)
    (area : 23*y+5*(23*l+3)=4*(23*l+3)*(23*l+3)+2)
    (core : OddLinear (23*l+3) 23 3 (11*l+4)) :
    let d := 23*l+3
    let a := 2*d+23
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have cut : 11*l+4+(2*l+1)*(2*(23*l+3)+23-2)=4*(23*l+3)+23+y-5 := by
    rw [show 2*(23*l+3)+23-2=46*l+27 by omega]
    have eq : 11*l+4+(2*l+1)*(46*l+27)+5=4*(23*l+3)+23+y := by
      nlinarith only [area]
    omega
  have rest := odd_linear_implies_rest (d:=23*l+3) (x:=23) (y:=y) (z:=l)
    (p:=3) (X:=11*l+4) (by decide) (by decide) (by omega) area
    (by omega) (by decide) (by omega) cut (by omega) core
  exact of_odd_rest (by decide) (by decide) (by omega) area rest

theorem of_twenty_three_four {l y : ℕ} (hl : 3 ≤ l)
    (area : 23*y+5*(23*l+4)=4*(23*l+4)*(23*l+4)+2)
    (core : OddLinear (23*l+4) 23 4 (15*l+7)) :
    let d := 23*l+4
    let a := 2*d+23
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  have cut : 15*l+7+(2*l+1)*(2*(23*l+4)+23-2)=4*(23*l+4)+23+y-5 := by
    rw [show 2*(23*l+4)+23-2=46*l+29 by omega]
    have eq : 15*l+7+(2*l+1)*(46*l+29)+5=4*(23*l+4)+23+y := by
      nlinarith only [area]
    omega
  have rest := odd_linear_implies_rest (d:=23*l+4) (x:=23) (y:=y) (z:=l)
    (p:=4) (X:=15*l+7) (by decide) (by decide) (by omega) area
    (by omega) (by decide) (by omega) cut (by omega) core
  exact of_odd_rest (by decide) (by decide) (by omega) area rest

/-- The two residues at shift 11 exhaust all indices above the panel cutoff. -/
theorem of_eleven_cores {d y : ℕ} (hd : 33 ≤ d) (area : 11*y+5*d=4*d*d+2)
    (first : ∀ l : ℕ, 3 ≤ l → OddLinear (11*l+5) 11 5 (19*l+14))
    (second : ∀ l : ℕ, 3 ≤ l → OddLinear (11*l+10) 11 10 (39*l+49)) :
    let a := 2*d+11
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  obtain ⟨l,⟨rfl,_⟩|⟨rfl,_⟩⟩ := shifted_eleven_iff.mp area
  · exact of_eleven_five (by omega) area (first l (by omega))
  · exact of_eleven_ten (by omega) area (second l (by omega))

/-- The two residues at shift 23 exhaust all indices above the panel cutoff. -/
theorem of_twenty_three_cores {d y : ℕ} (hd : 69 ≤ d) (area : 23*y+5*d=4*d*d+2)
    (first : ∀ l : ℕ, 3 ≤ l → OddLinear (23*l+3) 23 3 (11*l+4))
    (second : ∀ l : ℕ, 3 ≤ l → OddLinear (23*l+4) 23 4 (15*l+7)) :
    let a := 2*d+23
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+1) := by
  obtain ⟨l,⟨rfl,_⟩|⟨rfl,_⟩⟩ := shifted_twenty_three_iff.mp area
  · exact of_twenty_three_three (by omega) area (first l (by omega))
  · exact of_twenty_three_four (by omega) area (second l (by omega))

end CriticalTensor.GapTransfers

/- # Exact row intervals and four polynomial families of starting tensors

At shifted sides eleven and twenty-three, unit surplus gives the first
admissible width. The rank rises by the first dimension at each step
of two positions. The ceiling and the level change at the same step.
For each residue and level parameter it is therefore necessary and
sufficient to establish a single initial tangent span.
-/

namespace CriticalTensor.GapTransfers.OddUnits

open CriticalTensor.RectTail (rank)

def Side (x : ℕ) : Prop := x=11 ∨ x=23

def lastStep (d x y : ℕ) := (2*(4*d+y+(x-3))-1)/(x-4)

def Seed (d x y : ℕ) : Prop :=
  let a := 2*d+x
  let b := 2*d+y
  let c := b+(a-3)
  Spans a b c (c*d+1)

def Entire (d x : ℕ) : Prop :=
  let a := 2*d+x
  ∀ b, a≤b → a*b-2*rank a b (a-3)=d → Spans a b (b+(a-3)) (rank a b (a-3))

theorem ordered {d x y : ℕ} (hd : 26≤d) (hx : Side x)
    (area : x*y+5*d=4*d*d+2) : x≤y ∧ y%2=d%2 := by
  have large := Nat.mul_le_mul_right d (show 26≤4*d by omega)
  rw [Nat.mul_assoc 4 d d] at large area
  rcases hx with rfl|rfl <;> omega

private theorem fits {d x y j : ℕ} (hd : 26≤d) (hx : Side x) :
    1+x*j≤2*(2*d+y+2*j+(2*d+x-3)) ↔ j≤lastStep d x y := by
  have pos : 0<x-4 := by rcases hx with rfl|rfl <;> decide
  rw [lastStep,Nat.le_div_iff_mul_le pos]
  rcases hx with rfl|rfl <;> omega

/-- The same stopping index tests both the deficit and the formula for the rank. -/
theorem price {d x y : ℕ} (hd : 26≤d) (hx : Side x)
    (area : x*y+5*d=4*d*d+2) (j : ℕ) :
    let a := 2*d+x
    let b := 2*d+y+2*j
    let c := b+(a-3)
    let r := rank a b (a-3)
    (a*b-2*r=d ↔ j≤lastStep d x y) ∧
    (r=c*d+1+x*j ↔ j≤lastStep d x y) ∧
    (j≤lastStep d x y → r*(2*c+1)=a*b*c+(1+x*j)) := by
  intro a b c r
  have law := Gap.shift_price (d:=d) (x:=x) (y:=y) (e:=1) (by omega) area j
  have eq : a*b-2*r=d ↔ j≤lastStep d x y := law.1.trans (fits hd hx)
  have side : c=4*d+y+x+2*j-3 := by dsimp only [c,b,a]; omega
  have product : a*b=2*(c*d+1+x*j)+d := by
    have step : c+3=4*d+y+x+2*j := by omega
    dsimp only [a,b]
    nlinarith only [area,congrArg (·*d) step]
  refine ⟨eq,⟨fun h => eq.mp (by omega),fun fit => (law.2 ((fits hd hx).mpr fit)).1⟩,?_⟩
  exact fun fit => (law.2 ((fits hd hx).mpr fit)).2

/-- This describes every width at the given level, including its parity. -/
theorem widths_iff {d x y b : ℕ} (hd : 26≤d) (hx : Side x)
    (area : x*y+5*d=4*d*d+2) (ab : 2*d+x≤b) :
    (2*d+x)*b-2*rank (2*d+x) b (2*d+x-3)=d ↔
      ∃ j ≤ lastStep d x y, b=2*d+y+2*j := by
  constructor
  · intro hit
    obtain ⟨par,lo,_⟩ := (DeficitCensus.criterion (by omega : 3≤d) (by omega) ab).mp hit
    have odd : (2*d+x)%2=1 := by rcases hx with rfl|rfl <;> omega
    rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod] at par
    rw [Nat.add_sub_cancel_left, Nat.mul_sub, Nat.mul_comm d (4*d), Nat.mul_comm d 5] at lo
    have high : 2*d+y≤b := by rcases hx with rfl|rfl <;> omega
    have yp := (ordered hd hx area).2
    obtain ⟨j,rfl⟩ : ∃ j, b=2*d+y+2*j := ⟨(b-(2*d+y))/2,by omega⟩
    exact ⟨j,(price hd hx area j).1.mp hit,rfl⟩
  rintro ⟨j,fit,rfl⟩
  exact (price hd hx area j).1.mpr fit

theorem seed_rank {d x y : ℕ} (hd : 26≤d) (hx : Side x)
    (area : x*y+5*d=4*d*d+2) :
    rank (2*d+x) (2*d+y) (2*d+x-3) = ((2*d+y)+(2*d+x-3))*d+1 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using (price hd hx area 0).2.1.mpr (Nat.zero_le _)

theorem row_iff_seed {d x y : ℕ} (hd : 26≤d) (hx : Side x)
    (area : x*y+5*d=4*d*d+2) : Entire d x ↔ Seed d x y := by
  have xy := (ordered hd hx area).1
  constructor
  · intro all
    have hit := (widths_iff hd hx area (by omega : 2*d+x≤2*d+y)).mpr
      ⟨0,Nat.zero_le _,by simp⟩
    have h := all (2*d+y) (by omega) hit
    rw [seed_rank hd hx area] at h
    exact h
  intro seed b ab hit
  obtain ⟨j,fit,rfl⟩ := (widths_iff hd hx area ab).mp hit
  exact Gap.shift_span (d:=d) (x:=x) (y:=y) (e:=1) (by omega) xy area seed j
    ((fits hd hx).mpr fit)

/-- The four right-hand sides below are the geometric targets. The
parameter bounds can be chosen to omit any already completed levels. -/
theorem eleven_five (l : ℕ) :
    Seed (11*l+5) 11 (44*l*l+35*l+7) ↔
      Spans (22*l+21) (44*l*l+57*l+17) (44*l*l+79*l+35)
        (484*l*l*l+1089*l*l+780*l+176) := by
  unfold Seed
  dsimp only
  rw [show 2*(11*l+5)+11-3=22*l+18 by omega]
  ring_nf

theorem eleven_ten (l : ℕ) :
    Seed (11*l+10) 11 (44*l*l+75*l+32) ↔
      Spans (22*l+31) (44*l*l+97*l+52) (44*l*l+119*l+80)
        (484*l*l*l+1749*l*l+2070*l+801) := by
  unfold Seed
  dsimp only
  rw [show 2*(11*l+10)+11-3=22*l+28 by omega]
  ring_nf

theorem twenty_three_three (l : ℕ) :
    Seed (23*l+3) 23 (92*l*l+19*l+1) ↔
      Spans (46*l+29) (92*l*l+65*l+7) (92*l*l+111*l+33)
        (2116*l*l*l+2829*l*l+1092*l+100) := by
  unfold Seed
  dsimp only
  rw [show 2*(23*l+3)+23-3=46*l+26 by omega]
  ring_nf

theorem twenty_three_four (l : ℕ) :
    Seed (23*l+4) 23 (92*l*l+27*l+2) ↔
      Spans (46*l+31) (92*l*l+73*l+10) (92*l*l+119*l+38)
        (2116*l*l*l+3105*l*l+1350*l+153) := by
  unfold Seed
  dsimp only
  rw [show 2*(23*l+4)+23-3=46*l+28 by omega]
  ring_nf

def ElevenSeeds (D : ℕ) : Prop :=
  (∀ l, D≤11*l+5 → Spans (22*l+21) (44*l*l+57*l+17) (44*l*l+79*l+35)
      (484*l*l*l+1089*l*l+780*l+176)) ∧
  (∀ l, D≤11*l+10 → Spans (22*l+31) (44*l*l+97*l+52) (44*l*l+119*l+80)
      (484*l*l*l+1749*l*l+2070*l+801))

def TwentyThreeSeeds (D : ℕ) : Prop :=
  (∀ l, D≤23*l+3 → Spans (46*l+29) (92*l*l+65*l+7) (92*l*l+111*l+33)
      (2116*l*l*l+2829*l*l+1092*l+100)) ∧
  (∀ l, D≤23*l+4 → Spans (46*l+31) (92*l*l+73*l+10) (92*l*l+119*l+38)
      (2116*l*l*l+3105*l*l+1350*l+153))

theorem eleven_seeds_iff (D : ℕ) :
    (∀ d y, D≤d → 11*y+5*d=4*d*d+2 → Seed d 11 y) ↔ ElevenSeeds D := by
  constructor
  · intro all
    exact ⟨fun l h => (eleven_five l).mp (all _ _ h (shifted_eleven_iff.mpr ⟨l,.inl ⟨rfl,rfl⟩⟩)),
           fun l h => (eleven_ten l).mp (all _ _ h (shifted_eleven_iff.mpr ⟨l,.inr ⟨rfl,rfl⟩⟩))⟩
  intro both d y hd eq
  obtain ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := shifted_eleven_iff.mp eq
  · exact (eleven_five l).mpr (both.1 l hd)
  exact (eleven_ten l).mpr (both.2 l hd)

theorem twenty_three_seeds_iff (D : ℕ) :
    (∀ d y, D≤d → 23*y+5*d=4*d*d+2 → Seed d 23 y) ↔ TwentyThreeSeeds D := by
  constructor
  · intro all
    exact ⟨fun l h => (twenty_three_three l).mp
              (all _ _ h (shifted_twenty_three_iff.mpr ⟨l,.inl ⟨rfl,rfl⟩⟩)),
           fun l h => (twenty_three_four l).mp
              (all _ _ h (shifted_twenty_three_iff.mpr ⟨l,.inr ⟨rfl,rfl⟩⟩))⟩
  intro both d y hd eq
  obtain ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := shifted_twenty_three_iff.mp eq
  · exact (twenty_three_three l).mpr (both.1 l hd)
  exact (twenty_three_four l).mpr (both.2 l hd)

theorem eleven_rows_iff {D : ℕ} (hD : 26≤D) :
    (∀ d, D≤d → (d%11=5 ∨ d%11=10) → Entire d 11) ↔ ElevenSeeds D := by
  rw [← eleven_seeds_iff]
  constructor
  · exact fun all d y hd area => (row_iff_seed (by omega : 26≤d) (.inl rfl) area).mp
      (all d hd ((eleven_exists d).mp ⟨y,area⟩))
  intro all d hd rem
  obtain ⟨y,area⟩ := (eleven_exists d).mpr rem
  exact (row_iff_seed (by omega : 26≤d) (.inl rfl) area).mpr (all d y hd area)

theorem twenty_three_rows_iff {D : ℕ} (hD : 26≤D) :
    (∀ d, D≤d → (d%23=3 ∨ d%23=4) → Entire d 23) ↔ TwentyThreeSeeds D := by
  rw [← twenty_three_seeds_iff]
  constructor
  · exact fun all d y hd area => (row_iff_seed (by omega : 26≤d) (.inr rfl) area).mp
      (all d hd ((twenty_three_exists d).mp ⟨y,area⟩))
  intro all d hd rem
  obtain ⟨y,area⟩ := (twenty_three_exists d).mpr rem
  exact (row_iff_seed (by omega : 26≤d) (.inr rfl) area).mpr (all d y hd area)

end CriticalTensor.GapTransfers.OddUnits

/- # Two-position middle strips for a variable number of column pairs

Four masked columns require 2X−2 middle fibers. Each additional
two-column block uses X more. One first-axis fiber per remaining
column then completes the strip. The same construction works
at every middle offset, so it can be repeated.
-/

namespace CriticalTensor.GapTransfers.Middle27

open CriticalAugmented

private theorem pair : Aug 2 2 2 0 0 2 2 := by
  have one : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
  exact split_first (α:=0) (r₁:=0) (r₂:=0) one (swap_last_two one)

private theorem balanced {n : ℕ} (hn : 2≤n) : Aug n 2 2 0 0 n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : n=2
    · subst n
      exact pair
    by_cases three : n=3
    · subst n
      exact swap_first_second (swap_last_two two_two_three)
    have step := split_first (α:=0) (r₁:=0) (r₂:=0) (ih (n-2) (by omega) (by omega)) pair
    rwa [Nat.sub_add_cancel hn] at step

private theorem first (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 2 2 4 0 0 2 2 := by
  have a : Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) 1 2 4 0 0 2 0 := by
    apply Masked.matrix_leaf
    rw [Nat.le_zero,Fintype.card_subtype,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have low : p.2.val<2 := p.2.isLt
    simp [Masked.firstMask] at hp
    omega
  have b : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
  exact Masked.split_first (α:=0) (r₁:=0) (r₂:=0) a (Masked.ordinary b)

private theorem last {x : ℕ} (n : ℕ) (hn : 1≤n) : Aug x 2 n 0 n 0 x := by
  have leaf : Aug x 2 1 0 1 0 x :=
    swap_last_two (swap_first_second (matrix_leaf (by simp)))
  induction n,hn using Nat.le_induction with
  | base => exact leaf
  | succ n hn ih => exact split_third (γ:=x) (r₁:=0) (r₂:=0) ih leaf

private theorem paired {p X : ℕ} (hp : 2 ≤ p) (hx : 4 ≤ X) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k) X 2 (2*p) 0 0 (p*X-2) X := by
  induction p,hp using Nat.le_induction with
  | base =>
    have base := balanced (by omega : 2≤X-2)
    have rest := split_third (γ:=X-2) (r₁:=0) (r₂:=0) base base
    have head := Masked.split_first (α:=0) (r₁:=0) (r₂:=0) (first u) (Masked.ordinary rest)
    rw [show 2+(X-2)=X by omega,show 2+(X-2+(X-2))=2*X-2 by omega] at head
    exact head
  | succ p hp ih =>
    have block := balanced (by omega : 2 ≤ X)
    have step := Masked.split_third (γ:=X) (r₁:=0) (r₂:=0) ih (Masked.ordinary block)
    have enough := Nat.mul_le_mul_right X hp
    rw [Nat.mul_succ 2 p,Nat.succ_mul p X,show p*X+X-2=p*X-2+X by omega]
    exact step

/-- The middle strip at offset u, with p paired column groups. -/
theorem strip {p X : ℕ} (hp : 2 ≤ p) (hx : 2*p ≤ X) (u : ℕ) :
    Masked.Aug (fun i j k => Masked.firstMask i (u+j) k)
      X 2 (X+3) 0 (X+3-2*p) (p*X-2) X := by
  have head := paired hp (by omega : 4 ≤ X) u
  have step := Masked.split_third (γ:=X) (r₁:=0) (r₂:=0) head
    (Masked.ordinary (last (X+3-2*p) (by omega)))
  simpa only [Nat.zero_add,Nat.add_zero,show 2*p+(X+3-2*p)=X+3 by omega] using step

/-- Add j strips, preserving the complete samples and the first mask. -/
theorem extend {p X B α γ : ℕ} (hp : 2 ≤ p) (hx : 2*p ≤ X)
    (core : Masked.Aug Masked.firstMask X B (X+3) (p*X-2) α 0 γ) (j : ℕ) :
    Masked.Aug Masked.firstMask X (B+2*j) (X+3) (p*X-2)
      (α+j*(X+3-2*p)) 0 (γ+j*X) := by
  induction j with
  | zero => simpa using core
  | succ j ih =>
    have more := strip hp hx (B+2*j)
    have step := Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
      (b₂:=2) (α₂:=X+3-2*p) (γ₂:=X) ih (by rw [Nat.zero_add];exact more)
    rw [Nat.mul_succ 2 j,Nat.succ_mul j (X+3-2*p),Nat.succ_mul j X]
    simpa only [Nat.add_assoc,Nat.add_zero] using step

end CriticalTensor.GapTransfers.Middle27

/- # Fixed-height initial blocks for odd shifts

The middle and last dimensions are B and C. The quantity W counts
ordinary samples and first-axis fibers together. Each two-row block
outside the initial h rows has the same two marked diagonal cells.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def OddPair (x p X u : ℕ) : Prop :=
  let B := X+2+u
  let C := X+3
  let W := ((B+x)*C+4*p-2*p*B-6)/2
  Masked.Aug (fun _ j k => j < 2 && j == k) 2 B C (2*p-u)
    (W-(2*p-u)) 0 (B-x-2*p+2*u)

def OddHead (x p X u h : ℕ) : Prop :=
  let B := X+2+u
  let C := X+3
  let W := ((B+x)*C+4*p-2*p*B-6)/2
  let n := (X-h)/2
  let R := p*h-2+u*n
  Masked.Aug Masked.firstMask h B C R (W-R) 0 (((B-x-2*p)*h)/2+1-2*u*n)

end CriticalTensor.GapTransfers

/- # Two-row panels for odd shifted sides

Use the first r columns for the masked block. The first two middle
positions carry the diagonal mask, another r positions carry the full
pencil, and the rest use pure fibers or balanced pairs. Every further
pair of columns can then be filled independently.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace OddPairs

private theorem pencil {r : ℕ} (hr : 1 ≤ r) : Aug 2 r r r 0 0 0 := by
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

private theorem diagonal : Masked.Aug FourFive.diag 2 2 2 0 0 2 0 := by
  have row (i : ℕ) (hi : i < 2) :
      Masked.Aug (fun a j k => FourFive.diag a (i+j) k) 2 1 2 0 0 2 0 := by
    apply Masked.swap_first_second (s:=fun j a k => FourFive.diag a (i+j) k)
    apply Masked.matrix_leaf
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    · decide
    · decide
  exact Masked.split_second (β:=2) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using row 0 (by decide)) (row 1 (by decide))

private theorem square {r : ℕ} (hr : 2 ≤ r) : Aug 2 2 r 0 r r 0 :=
  swap_last_two (swap_first_second (FourFive.balanced hr))

private theorem front {r : ℕ} (hr : 4 ≤ r) :
    Masked.Aug FourFive.diag 2 (2+r) r r (r-2) 0 0 := by
  have left := Masked.split_third (γ:=0) (r₁:=0) (r₂:=0)
    diagonal (Masked.ordinary (square (by omega : 2 ≤ r-2)))
  rw [show 2+(r-2)=r by omega,Nat.zero_add (r-2)] at left
  have cut := Masked.split_second (s:=FourFive.diag) (β:=0) (r₁:=0) (r₂:=r)
    (a:=2) (b₁:=2) (c:=r) (α₁:=r-2) (γ₁:=0)
    (by rw [Nat.zero_add];exact left) (Masked.ordinary (pencil (by omega : 1 ≤ r)))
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

private theorem extendMiddle {b r a : ℕ} (core : Masked.Aug FourFive.diag 2 b r r a 0 0)
    (n : ℕ) : Masked.Aug FourFive.diag 2 (b+n) r r a 0 n := by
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
    (core : Masked.Aug FourFive.diag 2 B r r a 0 v)
    (n : ℕ) : Masked.Aug FourFive.diag 2 B (r+2*n) r (a+n*(B+t)) 0 v := by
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
    ∃ a, 2*a+B*r+4=(B+t)*C ∧ Masked.Aug FourFive.diag 2 B C r a 0 (B-t-r) := by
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

end OddPairs

/-- A diagonal two-row panel for either offset and any odd shifted side
meeting the displayed room conditions. -/
theorem odd_pair {B X x p u : ℕ} (hu : u=1 ∨ u=2) (hb : B=X+2+u)
    (bo : B%2=1) (xo : x%2=1) (hx : 4 ≤ x-u) (hr : 4 ≤ 2*p-u) (room : x+2*p ≤ B) :
    let W := ((B+x)*(X+3)+4*p-2*p*B-6)/2
    Masked.Aug (fun _ j k => j < 2 && j == k) 2 B (X+3) (2*p-u)
      (W-(2*p-u)) 0 (B-x-2*p+2*u) := by
  obtain ⟨a,cost,hit⟩ := OddPairs.panel (B:=B) (C:=X+3) hx hr
    (by omega) (by omega) (by omega) (by omega)
  have price : (B+x)*(X+3)+4*p=2*(a+(2*p-u))+2*p*B+6 := by
    have h₁ := congrArg (·*(X+3)) (show x-u+u=x by omega)
    have h₂ := congrArg (B*·) (show 2*p-u+u=2*p by omega)
    have h₃ : 2*p-u+u=2*p := by omega
    rcases hu with rfl|rfl <;> nlinarith only [cost,h₁,h₂,h₃,hb]
  dsimp only
  rw [show ((B+x)*(X+3)+4*p-2*p*B-6)/2-(2*p-u)=a by omega,
      show B-x-2*p+2*u=B-(x-u)-(2*p-u) by omega]
  exact hit

end CriticalTensor.GapTransfers

/- # Reducing the odd-shift panel to a fixed number of rows

The first h rows retain the first mask. Each of the n subsequent pairs
has only a diagonal mask. Their first-axis fiber and sample counts share
a common sum W. Once those pairs have been restored, two-column strips
fill out the middle dimension.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace OddPeel

/-- The parametrization supplies the only cost identity involving d. -/
theorem balance {d x p X z : ℕ}
    (params : (x=23 ∧ (p=3 ∨ p=4)) ∨ (x=11 ∧ p=5))
    (hz : d=x*z+p)
    (form : X=(4*p-1)*z+2*p+(4*p*p+2-5*p)/x-3) :
    x*X+3*x+4*p+d = 2*p*(2*d+x)+2 := by
  rcases params with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at form <;> omega

private theorem cost {B x p X d j : ℕ}
    (hp : 2≤p) (wide : 4*p≤B) (tall : 4*p≤X)
    (middle : B+2*j=2*d+x)
    (balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2) :
    let W := ((B+x)*(X+3)+4*p-2*p*B-6)/2
    p*X ≤ W ∧
    W-(p*X-2)+j*(X+3-2*p)=((2*d+x-2*p)*X+3*x+5*d)/2 := by
  let T := (B+x)*(X+3)+4*p-2*p*B-6
  have space : 2*p*B+6+2*(p*X) ≤ (B+x)*(X+3)+4*p := by
    nlinarith only [Nat.mul_le_mul_right B tall, Nat.mul_le_mul_right X wide,
      Nat.zero_le (x*(X+3)), show 6≤3*B+4*p by omega]
  have raw : T+2*p*B+6=(B+x)*(X+3)+4*p := by dsimp [T]; omega
  have slots : 2 ≤ p*X := by
    have := Nat.mul_le_mul_right X hp
    omega
  have joined : T+2*(j*(X+3-2*p)) =
      (2*d+x-2*p)*X+3*x+5*d+2*(p*X-2) := by
    have a := congrArg (·*X) (show 2*d+x-2*p+2*p=2*d+x by omega)
    have b := congrArg (j*·) (show X+3-2*p+2*p=X+3 by omega)
    have c := congrArg (·*(X+3)) middle
    have e := congrArg (p*·) middle
    nlinarith only [a,b,c,e,raw,balance,Nat.sub_add_cancel slots]
  change p*X ≤ T/2 ∧ T/2-(p*X-2)+j*(X+3-2*p)=_
  omega

private theorem last {B p x d u X h n j : ℕ}
    (fit : x+2*p≤B) (middle : B+2*j=2*d+x) (split : X=h+2*n)
    (room : 2*u*n ≤ ((B-x-2*p)*h)/2+1) :
    ((B-x-2*p)*h)/2+1-2*u*n + n*(B-x-2*p+2*u) + j*X = (d-p)*X+1 := by
  let K := B-x-2*p
  have amount : K+2*j=2*(d-p) := by dsimp [K]; omega
  have total : K*h+2*(n*K)+2*(j*X)=2*((d-p)*X) := by
    nlinarith only [congrArg (K*·) split,congrArg (·*X) amount]
  change 2*u*n ≤ K*h/2+1 at room
  change K*h/2+1-2*u*n+n*(K+2*u)+j*X=_
  rw [Nat.mul_add n K,Nat.mul_comm n (2*u)]
  omega

end OddPeel

/-- Reassemble the rows of the reduced panel, then add the middle strips. -/
theorem odd_peel {d x p X u h n : ℕ}
    (params : (x=23 ∧ (p=3 ∨ p=4)) ∨ (x=11 ∧ p=5))
    (hd : 3*x≤d) (large : 34≤X)
    (balance : x*X+3*x+4*p+d=2*p*(2*d+x)+2)
    (hu : u=1 ∨ u=2) (bo : (X+2+u)%2=1)
    (hh : 1≤h) (split : X=h+2*n)
    (room : 2*u*n ≤ ((X+2+u-x-2*p)*h)/2+1)
    (pair : OddPair x p X u) (head : OddHead x p X u h) :
    OddLinear d x p X := by
  let B := X+2+u
  let j := (2*d+x-B)/2
  let t := 2*p-u
  let R := p*h-2+u*n
  let W := ((B+x)*(X+3)+4*p-2*p*B-6)/2
  have data : 2≤p ∧ 4*p≤X ∧ x+2*p≤B ∧ B+2*j=2*d+x := by
    dsimp only [j,B]
    rcases params with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  obtain ⟨hp,tall,fit,middle⟩ := data
  have wide : 4*p≤B := by dsimp [B]; omega
  obtain ⟨ok,price⟩ := OddPeel.cost hp wide tall middle balance
  change p*X≤W at ok
  have paid : R+n*t=p*X-2 := by
    have fixed : 2≤p*h := by simpa using Nat.mul_le_mul hp hh
    have agree := congrArg (p*·) split
    have units := congrArg (n*·) (show t+u=2*p by dsimp [t]; omega)
    dsimp only [R]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel fixed,agree,units]
  have limit : t≤p*X := by
    have := Nat.mul_le_mul_left p (show 2≤X by omega)
    dsimp [t]
    omega
  have part : Masked.Aug FourFive.diag 2 B (X+3) t (W-t) 0 (B-x-2*p+2*u) := pair
  have core : Masked.Aug Masked.firstMask h B (X+3) R (W-R) 0
      (((B-x-2*p)*h)/2+1-2*u*n) := by
    unfold OddHead at head
    dsimp only at head
    rw [show (X-h)/2=n by omega] at head
    exact head
  let a := W-(p*X-2)
  rw [show W-R=a+n*t by dsimp only [a]; omega] at core
  have rows := FourFive.attach (a:=a) hh part n core (by dsimp only [a]; omega)
  rw [show h+n*2=X by omega,paid] at rows
  have full := Middle27.extend hp (by omega) rows j
  have rear := OddPeel.last fit middle split room
  change a+j*(X+3-2*p)=_ at price
  rw [middle,price,rear] at full
  exact full

/-- With the alternating pair construction the initial rows alone suffice. -/
theorem odd_peel_of_head {d x p X u h n z : ℕ}
    (params : (x=23 ∧ (p=3 ∨ p=4)) ∨ (x=11 ∧ p=5))
    (hd : 3*x≤d) (large : 34≤X)
    (hz : d=x*z+p)
    (form : X=(4*p-1)*z+2*p+(4*p*p+2-5*p)/x-3)
    (hu : u=1 ∨ u=2) (bo : (X+2+u)%2=1)
    (hh : 1≤h) (split : X=h+2*n)
    (room : 2*u*n ≤ ((X+2+u-x-2*p)*h)/2+1)
    (head : OddHead x p X u h) : OddLinear d x p X := by
  have data : x%2=1 ∧ 4≤x-u ∧ 4≤2*p-u ∧ x+2*p≤X+2+u := by
    rcases params with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  obtain ⟨xo,hx,hr,fit⟩ := data
  have pair : OddPair x p X u := odd_pair hu rfl bo xo hx hr fit
  exact odd_peel params hd large (OddPeel.balance params hz form)
    hu bo hh split room pair head

end CriticalTensor.GapTransfers

/- # Repeating strips in both directions of a masked block

The mask on a strip is unchanged once its offset reaches two.
First widen the initial block and the terminal strip in parallel.
Each new column group then turns R last-axis fibers into full points.
The matching budget is preserved at every step.
-/

namespace CriticalTensor.GapTransfers.HeadGrowth

open CriticalAugmented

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
    (fun i j k => Masked.firstMask i j (u+k)) =
      (fun i j k => Masked.firstMask i j (2+k)) := by
  funext i j k
  by_cases low : j<2
  · have l : (j == u+k) = false :=
      Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
    have s : (j == 2+k) = false :=
      Bool.eq_false_iff.mpr (by intro bad;have := beq_iff_eq.mp bad;omega)
    simp [Masked.firstMask,low,l,s]
  · simp [Masked.firstMask,low,show ¬u+k<2 by omega,show ¬2+k<2 by omega]

private theorem columns {h b c r A g w R a G : ℕ} (hc : 2 ≤ c)
    (head : Masked.Aug Masked.firstMask h b c r A 0 g)
    (strip : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) h b w R a 0 G)
    (balance : g+r=G+R) (m : ℕ) (fit : m*R ≤ g) :
    Masked.Aug Masked.firstMask h b (c+m*w) (r+m*R) (A+m*a) 0 (g-m*R) := by
  induction m with
  | zero => simpa using head
  | succ m ih =>
    have step : (m+1)*R=m*R+R := Nat.succ_mul m R
    let q := g-(m+1)*R
    have left := ih (by omega)
    rw [show g-m*R=q+R by dsimp only [q];omega] at left
    have right : Masked.Aug (fun i j k => Masked.firstMask i j (c+m*w+k))
        h b w R a 0 (q+(r+m*R)) := by
      rw [shift_last (by omega : 2 ≤ c+m*w),show q+(r+m*R)=G by dsimp only [q];omega]
      exact strip
    have link := Masked.split_third (γ:=q) (r₁:=r+m*R) (r₂:=R) left right
    rw [Nat.succ_mul m w,Nat.succ_mul m R,Nat.succ_mul m a]
    simpa only [q,step,Nat.add_assoc,Nat.add_zero] using link

/-- The interior tile can itself be a shifted masked certificate. -/
theorem grow_masked {h b c r A g K f z w R a f' : ℕ}
    (hb : 2 ≤ b) (hc : 2 ≤ c) (room : R ≤ g+r)
    (head : Masked.Aug Masked.firstMask h b c r A 0 g)
    (side : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) h K c 0 f r z)
    (strip : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) h b w R a 0 (g+r-R))
    (tile : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) h K w 0 f' R z)
    (n m : ℕ) (fit : m*R ≤ g+n*z) :
    Masked.Aug Masked.firstMask h (b+n*K) (c+m*w) (r+m*R)
      (A+n*f+m*(a+n*f')) 0 (g+n*z-m*R) := by
  have wide := middle (K:=K) (f:=f) (z:=z) hb head (fun u hu => by
    have eq : (fun i j k => Masked.firstMask i (u+j) k) =
        (fun i j k => Masked.firstMask i (2+j) k) := by
      funext i j k
      exact shift_middle hu i j k
    rw [eq]
    exact side) n
  have band := middle (K:=K) (f:=f') (z:=z) hb strip (fun u hu => by
    have eq : (fun i j k => Masked.firstMask i (u+j) (2+k)) =
        (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
      funext i j k
      exact shift_middle hu i j (2+k)
    rw [eq]
    exact tile) n
  exact columns hc wide band (by omega) m fit

/-- Extend a masked head by n middle strips and m column strips.
The tile in their intersection needs only an ordinary witness. -/
theorem grow {h b c r A g K f z w R a f' : ℕ}
    (hb : 2 ≤ b) (hc : 2 ≤ c) (room : R ≤ g+r)
    (head : Masked.Aug Masked.firstMask h b c r A 0 g)
    (side : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) h K c 0 f r z)
    (strip : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) h b w R a 0 (g+r-R))
    (tile : Aug h K w 0 f' R z)
    (n m : ℕ) (fit : m*R ≤ g+n*z) :
    Masked.Aug Masked.firstMask h (b+n*K) (c+m*w) (r+m*R)
      (A+n*f+m*(a+n*f')) 0 (g+n*z-m*R) :=
  grow_masked hb hc room head side strip (Masked.ordinary tile) n m fit

end CriticalTensor.GapTransfers.HeadGrowth

/- # A one-position middle extension for the linear cores

A new middle layer receives one middle-axis fiber per original point.
The first-axis fibers remove the last X+3−p columns. The remaining
rectangle has Xp entries, two of which are already in the mask.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

theorem single_middle_strip {X b p : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (_hb : 2 ≤ b) :
    Masked.Aug (fun i j k => Masked.firstMask i (b+j) k)
      X 1 (X+3) 0 (X+3-p) (p*X-2) 0 := by
  apply Masked.swap_first_second (s:=fun i j k => Masked.firstMask j (b+i) k)
  apply Masked.matrix_leaf
  rw [Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,show X+3-(X+3-p)=p by omega]
  let free (q : Fin X × Fin p) := Masked.firstMask q.1.val (b+0) q.2.val = false
  let pair : Fin 2 → {q // ¬ free q} := fun j =>
    ⟨(⟨0,by omega⟩,⟨j.val,by omega⟩),by simp [free,Masked.firstMask];omega⟩
  have inj : Function.Injective pair := by
    intro i j h
    exact Fin.ext (congrArg (fun q : {q // ¬ free q} => q.val.2.val) h)
  have count := Fintype.card_le_of_injective pair inj
  rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Nat.mul_comm X p] at count
  change Fintype.card {q // free q} ≤ _
  omega

/-- Increase the middle dimension by one while keeping the last-axis
fiber count fixed. -/
theorem single_middle {X b p a g : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (hb : 2 ≤ b)
    (core : Masked.Aug Masked.firstMask X b (X+3) (p*X-2) a 0 g) :
    Masked.Aug Masked.firstMask X (b+1) (X+3) (p*X-2) (a+(X+3-p)) 0 g := by
  have strip := single_middle_strip hx hp hb
  exact Masked.split_second (s:=Masked.firstMask) (β:=0) (r₁:=p*X-2) (r₂:=0)
    (b₂:=1) (α₂:=X+3-p) (γ₂:=0) core (by rw [Nat.zero_add];exact strip)

/-- Repeat the one-position extension a prescribed number of times. -/
theorem single_middle_many {X b p a g : ℕ} (hx : 2*p ≤ X) (hp : 2 ≤ p) (hb : 2 ≤ b)
    (core : Masked.Aug Masked.firstMask X b (X+3) (p*X-2) a 0 g) (n : ℕ) :
    Masked.Aug Masked.firstMask X (b+n) (X+3) (p*X-2) (a+n*(X+3-p)) 0 g := by
  induction n with
  | zero => simpa using core
  | succ n ih =>
    rw [Nat.succ_mul n,← Nat.add_assoc b,← Nat.add_assoc a]
    exact single_middle hx hp (by omega) ih

end CriticalTensor.GapTransfers

/- # Initial and repeating blocks for shift eleven and parameter ten

The effective shift x' is 10 for even B and 11 for odd B. The sum W
of ordinary samples and first-axis fibers is common to the initial
rows and each repeating pair. The first h rows retain the full mask,
while subsequent pairs see only the diagonal.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

def TenBlock (B X x' u m : ℕ) : Prop :=
  let C := X+3
  let W := ((B+x')*C+40-20*B-6)/2
  let t := 20-u
  Masked.Aug (fun _ j k => j < 2 && j == k)
    2 B C t (W-t) 0 (2*((B-x'-20)/2)+u+m)

def TenHead (B X x' u m h : ℕ) : Prop :=
  let C := X+3
  let W := ((B+x')*C+40-20*B-6)/2
  let n := (X-h)/2
  let R := 10*h-2+u*n
  Masked.Aug Masked.firstMask h B C R (W-R) 0 (h*((B-x'-20)/2)+1-(u+m)*n)

end CriticalTensor.GapTransfers

/- # Two-row panels for multiplicity ten at both middle parities

The shifted side x may equal ten or eleven. A final unpaired column
is needed only at the second offset, when the two relevant widths
have equal parity and a single matrix leaf suffices.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

private theorem panelWithLast {B C t r : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r)
    (room : t+r ≤ B) (size : r ≤ C) (even : r%2=0)
    (fit : (C-r)%2=0 ∨ B%2=t%2) :
    ∃ a, 2*a+B*r+4=(B+t)*C ∧ Masked.Aug FourFive.diag 2 B C r a 0 (B-t-r) := by
  by_cases parity : (C-r)%2=0
  · exact OddPairs.panel ht hr room size parity (Or.inr even)
  obtain ⟨a,cost,old⟩ := OddPairs.panel (C:=C-1) ht hr room
    (by omega) (by omega) (Or.inr even)
  let b := (B+t)/2
  have half : 2*b=B+t := by omega
  have one : Aug 2 B 1 0 b 0 (B-t) := by
    apply swap_last_two
    apply swap_first_second
    apply matrix_leaf
    simp
    omega
  rw [show B-t=B-t-r+r by omega] at one
  have cut := Masked.split_third (γ:=B-t-r) (r₁:=r) (r₂:=0) old (Masked.ordinary one)
  rw [show C-1+1=C by omega] at cut
  refine ⟨a+b,?_,cut⟩
  have h := congrArg ((B+t)*·) (show C-1+1=C by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- One pair at either of the two column lengths. The offset m
determines the number of last-axis fibers left in the panel. -/
theorem ten_more {B C x u m : ℕ} (hb : 85 ≤ B) (hx : x=10 ∨ x=11)
    (parity : B%2=x%2)
    (settings : (u=2 ∧ m=1 ∧ C=2*(B-2)+2) ∨ (u=4 ∧ m=2 ∧ C=2*(B-2)+1)) :
    let W := ((B+x)*C+40-20*B-6)/2
    Masked.Aug (fun _ j k => j < 2 && j == k) 2 B C (20-u)
      (W-(20-u)) 0 (B-x-20+u+m) := by
  have relation : u*(B-2)+2=m*C := by
    rcases settings with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;> omega
  obtain ⟨a,cost,hit⟩ := panelWithLast (B:=B) (C:=C) (t:=x-m) (r:=20-u)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have price : (B+x)*C+40=2*(a+(20-u))+20*B+6 := by
    have h₁ := congrArg (·*C) (show x-m+m=x by omega)
    have h₂ := congrArg (B*·) (show 20-u+u=20 by omega)
    have h₃ := congrArg (u*·) (show B-2+2=B by omega)
    nlinarith only [cost,h₁,h₂,h₃,relation,show 20-u+u=20 by omega]
  dsimp only
  rw [show ((B+x)*C+40-20*B-6)/2-(20-u)=a by omega,
    show B-x-20+u+m=B-(x-m)-(20-u) by omega]
  exact hit

end CriticalTensor.GapTransfers

/- # Reassembling the panel at shift eleven and parameter ten

Each pair past the initial h rows has the diagonal mask. Its samples
and first-axis fibers sum to W. Restoring these pairs and the middle
strips leaves one final middle position exactly when B is even.
-/

namespace CriticalTensor.GapTransfers

open CriticalAugmented

namespace TenPeel

private theorem attach {m b c a r t u v w s : ℕ} (hm : 1 ≤ m)
    (pair : Masked.Aug (fun _ j k => j < 2 && j == k) s b c t w 0 v) (n : ℕ)
    (core : Masked.Aug Masked.firstMask m b c r (a+n*t) 0 u)
    (cost : w+t=a+n*t+r) :
    Masked.Aug Masked.firstMask (m+n*s) b c (r+n*t) a 0 (u+n*v) := by
  induction n generalizing a with
  | zero => simpa using core
  | succ n ih =>
    have shift : a+t+n*t = a+(n+1)*t := by rw [Nat.succ_mul]; omega
    have first := ih (a:=a+t) (by rwa [shift]) (by rwa [shift])
    have mask : (fun i j k => Masked.firstMask (m+n*s+i) j k) =
        (fun _ j k => j < 2 && j == k) := by
      funext i j k
      simp [Masked.firstMask,show m ≠ 0 by omega]
    have price : w=a+(r+n*t) := by rw [Nat.succ_mul] at cost; omega
    rw [← mask,price] at pair
    have result := Masked.split_first (α:=a) (r₁:=r+n*t) (r₂:=t) first pair
    simpa only [Nat.succ_mul,Nat.add_assoc] using result

private theorem cost {B x' X d j : ℕ}
    (wide : 40 ≤ B) (tall : 40 ≤ X) (small : x' ≤ 11)
    (middle : B+2*j=2*d+x') (balance : 11*X=39*d+149) :
    let W := ((B+x')*(X+3)+40-20*B-6)/2
    10*X ≤ W ∧
    W-(10*X-2)+j*(X+3-2*10)+(11-x')*(X+3-10)=
      ((2*d+11-2*10)*X+3*11+5*d)/2 := by
  let T := (B+x')*(X+3)+40-20*B-6
  have space : 20*B+6+2*(10*X) ≤ (B+x')*(X+3)+40 := by
    nlinarith only [Nat.mul_le_mul_right B tall,Nat.mul_le_mul_right X wide,
      Nat.zero_le (x'*(X+3)),Nat.zero_le B]
  have raw : T+20*B+6=(B+x')*(X+3)+40 := by dsimp only [T];omega
  have joined : T+2*(j*(X+3-2*10))+2*((11-x')*(X+3-10)) =
      (2*d+11-2*10)*X+3*11+5*d+2*(10*X-2) := by
    have a := congrArg (·*X) (show 2*d+11-2*10+2*10=2*d+11 by omega)
    have b := congrArg (j*·) (show X+3-2*10+2*10=X+3 by omega)
    have c := congrArg ((11-x')*·) (show X+3-10+10=X+3 by omega)
    have e := Nat.sub_add_cancel small
    have f := congrArg (·*X) e
    have g := congrArg (·*X) middle
    have slots := Nat.sub_add_cancel (show 2 ≤ 10*X by omega)
    nlinarith only [a,b,c,e,f,g,raw,middle,balance,slots]
  change 10*X ≤ T/2 ∧ T/2-(10*X-2)+j*(X+3-2*10)+(11-x')*(X+3-10)=_
  omega

private theorem last {B d x' u m X h n j : ℕ}
    (wide : 40 ≤ B) (small : x' ≤ 11) (parity : B%2=x'%2)
    (middle : B+2*j=2*d+x') (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-x'-20)/2)+1) :
    h*((B-x'-20)/2)+1-(u+m)*n + n*(2*((B-x'-20)/2)+u+m) + j*X = (d-10)*X+1 := by
  let q := (B-x'-20)/2
  have amount : q+j=d-10 := by dsimp only [q];omega
  have total : h*q+n*(2*q)+j*X=(d-10)*X := by
    nlinarith only [congrArg (·*X) amount,congrArg (·*q) split]
  change (u+m)*n ≤ h*q+1 at room
  change h*q+1-(u+m)*n + n*(2*q+u+m) + j*X = _
  rw [show n*(2*q+u+m)=n*(2*q)+(u+m)*n by ring]
  omega

end TenPeel

/-- Restore the paired rows, add two-position middle strips and, for
even B, one final single position. -/
theorem ten_peel {d X z B x' u m h n : ℕ}
    (hz : 3 ≤ z) (level : d=11*z+10) (form : X=39*z+49)
    (wide : 40 ≤ B) (cap : B ≤ 2*d+11) (xp : x'=10 ∨ x'=11) (parity : B%2=x'%2)
    (hu : u ≤ 20) (hh : 1 ≤ h) (split : X=h+2*n)
    (room : (u+m)*n ≤ h*((B-x'-20)/2)+1)
    (block : TenBlock B X x' u m) (head : TenHead B X x' u m h) :
    OddLinear d 11 10 X := by
  let j := (2*d+x'-B)/2
  let t := 20-u
  let R := 10*h-2+u*n
  let W := ((B+x')*(X+3)+40-20*B-6)/2
  have middle : B+2*j=2*d+x' := by dsimp only [j];omega
  have balance : 11*X=39*d+149 := by omega
  have small : x' ≤ 11 := by omega
  obtain ⟨ok,price⟩ := TenPeel.cost wide (by omega) small middle balance
  change 10*X ≤ W at ok
  have paid : R+n*t=10*X-2 := by
    have fixed : 2 ≤ 10*h := by omega
    have units : t+u=20 := Nat.sub_add_cancel hu
    dsimp only [R]
    apply Nat.eq_sub_of_add_eq
    nlinarith only [Nat.sub_add_cancel fixed,split,congrArg (n*·) units]
  have limit : t ≤ 10*X := by dsimp only [t];omega
  have part : Masked.Aug (fun _ j k => j < 2 && j == k) 2 B (X+3) t (W-t)
      0 (2*((B-x'-20)/2)+u+m) := block
  have core : Masked.Aug Masked.firstMask h B (X+3) R (W-R) 0
      (h*((B-x'-20)/2)+1-(u+m)*n) := by
    unfold TenHead at head
    dsimp only at head
    rw [show (X-h)/2=n by omega] at head
    exact head
  let a := W-(10*X-2)
  rw [show W-R=a+n*t by dsimp only [a];omega] at core
  have rows := TenPeel.attach (a:=a) hh part n core (by dsimp only [a];omega)
  rw [show h+n*2=X by omega,paid] at rows
  have strips := Middle27.extend (by decide : 2 ≤ 10) (by omega) rows j
  have full := single_middle_many (by omega : 2*10 ≤ X) (by decide) (by omega) strips (11-x')
  have rear := TenPeel.last wide small parity middle split room
  change a+j*(X+3-2*10)+(11-x')*(X+3-10)=_ at price
  rw [show B+2*j+(11-x')=2*d+11 by omega,price,rear] at full
  exact full

/-- The two column shapes imply the size bounds on B. -/
theorem ten_peel_cases {d X z B x' u m h n : ℕ}
    (hz : 3 ≤ z) (level : d=11*z+10) (form : X=39*z+49)
    (cases : (u=2 ∧ m=1 ∧ X+3=2*(B-2)+2) ∨ (u=4 ∧ m=2 ∧ X+3=2*(B-2)+1))
    (xeq : x'=10+B%2)
    (hh : 1 ≤ h) (split : X=h+2*n) (room : (u+m)*n ≤ h*((B-x'-20)/2)+1)
    (block : TenBlock B X x' u m) (head : TenHead B X x' u m h) :
    OddLinear d 11 10 X :=
  ten_peel hz level form (by omega) (by omega) (by omega) (by omega) (by omega)
    hh split room block head

end CriticalTensor.GapTransfers

namespace CriticalTensor.GapTransfers.SeedsFive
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
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)
abbrev a:=@B 0
abbrev b:=@A 0
abbrev c:=@J 0
abbrev d:=@K 0
abbrev e:=@I 0
abbrev f:=@C 0
abbrev g:=@D 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma gK:M 1 37 3 0 35 0 0 1 0 0 0:=P rfl
lemma gL:M 3 1 2 0 0 3 0 1 1 0 0:=Q rfl
lemma gM:M 3 1 2 0 0 3 0 1 1 1 0:=Q rfl
abbrev aG:=mz 3 3 2
abbrev aD:=mz 2 5 1
abbrev aE:=mz 2 2 2
abbrev aM:=X 0 0 0 aE (V aE)
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aH:=g aM aC
abbrev aI:=E 0 aD aH
abbrev a9:=b (mz 3 5 2) aI
abbrev aJ:=mr 2 3
abbrev b8:=A 1 aJ aJ
abbrev aP:=E 2 aJ b8
abbrev b9:=a (mz 3 6 3) (my 3 6 6)
abbrev aQ:=G 0 aC aC
abbrev aY:=f aQ aQ
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma gS:M 1 37 8 0 144 0 17 1 0 0 3:=P rfl
abbrev aN:=mz 2 4 1
abbrev aR:=b aN aN
abbrev cA:=Z 0 2 0 (U b8) aR
abbrev cB:=mz 2 10 1
abbrev cC:=mz 2 20 1
abbrev cD:=E 2 (my 2 37 19) (f (f cA (b cB cB)) (b cC cC))
abbrev bA:=A 2 cD cD
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma gU:M 1 37 14 0 252 0 17 1 0 0 11:=P rfl
abbrev aK:=Z 3 0 0 (V aC) aQ
abbrev cE:=f aK aK
abbrev cF:=E 4 (A 3 (my 3 37 19) (f (f aP aY) (Z 3 0 0 (V aC) (f cE cE)))) bA
lemma gW:M 2 2 1 0 0 1 1 1 4 0 0:=R rfl
abbrev aA:=mz 2 2 1
lemma gX:M 2 1 2 0 0 2 0 1 4 1 1:=Q rfl
abbrev cG:=a (mz 3 10 3) (my 3 10 10)
abbrev aB:=mz 2 3 1
abbrev aL:=b aB aB
abbrev bB:=mz 2 6 1
abbrev bC:=b bB bB
abbrev cH:=Z 2 0 0 (U aL) bC
abbrev bD:=mr 2 4
abbrev aS:=b aD aD
abbrev cI:=C 2 (f cH cH) (f (Z 0 2 0 (U (A 1 bD bD)) aS) (Z 2 0 0 (U aS) aS))
abbrev cJ:=F 2 cI cI
abbrev cK:=my 13 37 12
lemma j5:M 6 37 25 36 395 0 27 1 0 0 0:=I 11 (K 14 (K 8 (I 3 gK (J 3 (c (c (c (d (c gL gM) (N (U (V (U (mz 2 3 2)))))) (N (U aG))) (N (V a9))) (N (V (f a9 a9)))) (N (V (B 3 (my 3 19 13) (f (f aP b9) (Z 3 0 0 (V aC) aY))))))) (I 8 gS (N (V (F 4 bA bA))))) (I 14 gU (N (V (F 7 cF cF))))) (d (K 8 (d (J 3 (c (c (d gW (c (N (U aA)) gX)) (N (V aK))) (N (V cG))) (N (V (f (Z 0 0 3 (V aC) (Z 0 0 3 (V aC) (Z 0 0 3 (V aC) aP))) cG)))) (N (V (U (my 2 37 25))))) (N (V (F 4 cJ cJ)))) (N (V (a cK cK))))
lemma g1:M 3 1 3 0 0 1 2 1 0 2 0:=Q rfl
lemma g2:M 1 3 3 0 3 0 0 1 0 3 0:=P rfl
abbrev aZ:=Z 3 0 0 (V (U aB)) (V aC)
abbrev bE:=my 3 4 3
abbrev cL:=g aB aZ
abbrev bF:=E 0 (my 2 8 4) (a (mz 5 8 5) (my 5 8 8))
abbrev aT:=mz 2 7 1
abbrev a0:=my 2 4 2
abbrev bG:=b a0 a0
abbrev a1:=f aC bG
abbrev cM:=E 0 aT a1
abbrev cN:=a (mz 4 7 3) (E 0 aT cM)
abbrev cO:=f cN cN
lemma j6:M 6 4 25 0 33 36 10 1 0 2 0:=d (d (e (c g1 (e g2 (N aZ))) (N (V (a bE cL)))) (N (U (a bF bF)))) (N (U (b cO cO)))
lemma g7:M 1 18 4 0 44 0 5 1 0 0 2:=P rfl
abbrev cP:=mz 4 4 1
abbrev cQ:=a bE bE
abbrev bH:=F 0 aH aH
abbrev cR:=Z 5 0 0 (V (U aD)) (V bH)
abbrev cS:=Z 2 0 0 (V (U (Z 12 0 0 (U (V (U (a cP cP)))) (V (U (Z 3 0 0 (V (U cQ)) (V (U cQ)))))))) (V (a cR cR))
abbrev bI:=mz 3 3 1
abbrev a2:=mz 3 3 3
abbrev cT:=my 4 6 2
abbrev bJ:=a cT cT
abbrev cU:=D 1 (Z 6 0 0 (U (V (U bI))) (a a2 (X 0 0 0 (V a2) a2))) (a (mr 4 6) bJ)
abbrev cV:=my 2 5 0
abbrev cW:=f aH (b cV cV)
abbrev cX:=a (mz 4 10 1) (b cW cW)
lemma j7:M 6 37 4 2 91 0 61 1 0 0 2:=J 2 (e g7 (N (V (U (f cS cS))))) (N (V (U (f (A 1 cU cU) (b cX cX)))))
abbrev cY:=mz 4 5 2
abbrev cZ:=g aN (a cY cY)
lemma j8:M 6 4 4 0 8 2 10 1 0 2 2:=(N (U (V (b cZ cZ))))
lemma hA:M 2 5 1 0 0 0 4 1 0 0 0:=R rfl
lemma hB:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma hC:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma hD:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
lemma hE:M 2 2 1 0 0 0 2 1 0 3 1:=R rfl
lemma hF:M 1 2 2 0 0 0 0 1 0 5 0:=P rfl
lemma hG:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma hH:M 1 3 3 0 3 0 0 1 0 9 0:=P rfl
lemma hI:M 1 15 3 0 15 0 0 1 0 12 0:=P rfl
abbrev bK:=my 3 15 10
lemma hJ:M 2 2 1 0 0 1 1 1 2 0 0:=R rfl
lemma hK:M 2 1 2 0 0 2 0 1 2 1 1:=Q rfl
lemma hL:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma hM:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
abbrev c0:=c hL hM
abbrev bL:=my 2 4 3
abbrev c1:=b aN a0
abbrev bM:=b bL c1
abbrev bN:=mr 3 4
abbrev c2:=mz 3 4 2
abbrev c3:=b (g aJ aZ) (a c2 c2)
abbrev c4:=Z 3 0 0 (V (U aZ)) (V (U (a aG aG)))
abbrev c5:=D 1 bN (g bN (Z 7 0 0 (V (U bM)) (V c4)))
lemma hN:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
lemma hO:M 1 3 6 0 6 0 0 1 0 0 5:=P rfl
abbrev a3:=my 3 6 4
abbrev c6:=my 2 8 5
abbrev bO:=my 2 6 4
abbrev a4:=g aB cL
abbrev c7:=E 1 bO (g aJ a4)
abbrev c8:=D 3 aB aP
abbrev c9:=D 3 aB c8
abbrev dA:=G 0 aI aI
abbrev dB:=F 0 (f c9 aY) (g aD (f dA dA))
abbrev dC:=my 3 8 6
abbrev dD:=my 3 4 2
abbrev aF:=my 2 6 3
abbrev a5:=D 3 aB c9
abbrev dE:=E 3 aF a5
abbrev dF:=my 4 8 5
abbrev bP:=mr 2 2
abbrev aU:=Z 2 0 0 (U (V (U aA))) aM
abbrev dG:=g bP aU
abbrev bQ:=Z 2 0 0 (U (V (U aA))) (V (U aA))
abbrev dH:=F 0 dG (Z 1 0 0 (U (V bQ)) (V bQ))
abbrev dI:=B 1 dH dH
abbrev dJ:=A 4 (E 3 dC (E 3 dC (D 3 dD (D 3 dD (B 3 (mz 4 6 3) dE))))) (E 4 (a dF dF) (Z 1 2 2 (V (U dI)) (V (U dI))))
lemma j9:M 6 27 11 29 64 0 9 1 0 0 0:=K 22 (I 7 (c (c (c (c (d hA (c hB (c (e hC hD) (d hE (N (U (V (U aA)))))))) (d (e hF (N aE)) (N (U (V (U aA)))))) (d (e hG (N aE)) (N (U (V (U aA)))))) (e hH (N aG))) (e hI (N (V bK)))) (J 4 (J 2 (J 1 (c (e (d hJ (c (N (U aA)) hK)) (d c0 (N (V (U aE))))) (N (U (V bM)))) (N (U (V bN)))) (N (V (U (C 1 c3 c3))))) (N (V (U (C 2 c5 c5)))))) (J 14 (I 6 (J 2 (c (d (c (e hN (N (V aE))) (N (U (V aA)))) (e hO (N a3))) (N (E 0 c6 (Z 2 0 0 (U aM) bC)))) (N (E 2 c6 (G 1 c7 c7)))) (N (V (B 3 dB dB)))) (N (V (G 7 dJ dJ))))
lemma hQ:M 1 4 2 0 0 0 0 1 0 2 0:=P rfl
abbrev dK:=b (b (my 2 9 7) (Z 2 0 0 (U aR) aS)) (g aB aY)
lemma kA:M 6 4 11 0 5 29 10 1 0 2 0:=d (e hQ (N (U (V (U bH))))) (N (U (b dK dK)))
lemma hS:M 1 4 4 0 8 0 0 1 0 0 2:=P rfl
abbrev dL:=my 2 4 1
abbrev dM:=b dL dL
abbrev bR:=my 2 4 4
abbrev dN:=g bR bH
abbrev dO:=a (mr 4 4) (E 0 bR aQ)
abbrev dP:=Z 0 0 1 (V (U c4)) (V dO)
abbrev dQ:=my 2 7 0
abbrev dR:=f a1 (b dQ dQ)
abbrev dS:=a (mz 4 14 1) (b dR dR)
lemma kB:M 6 27 4 2 71 0 36 1 0 0 2:=c (J 2 (e (c (e hS (N (V (mz 4 4 2)))) (N (U dM))) (N (V (U (b dN dN))))) (N (V (U (A 1 dP dP))))) (N (V (U (b dS dS))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma hW:M 1 39 3 0 37 0 0 1 0 0 0:=P rfl
lemma hX:M 4 2 1 0 0 1 3 1 1 0 0:=R rfl
lemma hY:M 2 1 2 0 0 2 0 1 1 1 1:=Q rfl
lemma hZ:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
abbrev bS:=Z 2 0 0 (U aL) aR
abbrev dT:=E 0 (my 2 7 5) bS
abbrev dU:=b aJ aB
abbrev dV:=mz 4 7 2
abbrev dW:=f aI aI
abbrev bT:=g aB (g aB (g aB aK))
abbrev dX:=g aJ bT
lemma h2:M 1 2 6 0 0 0 0 1 0 0 3:=P rfl
abbrev dY:=my 2 6 6
abbrev dZ:=mz 6 10 3
abbrev d0:=mz 6 21 3
abbrev d1:=my 2 10 5
abbrev bU:=f (f bG aH) (b d1 d1)
abbrev d2:=my 6 20 13
abbrev d3:=my 3 10 5
abbrev d4:=b bB aF
abbrev d5:=Z 2 0 0 (U aL) aL
abbrev bV:=Y 3 0 0 d5 (U d4)
lemma h6:M 1 2 11 0 0 0 0 1 0 0 9:=P rfl
abbrev d6:=mr 2 11
abbrev aV:=mz 2 11 1
abbrev bW:=f aH (b aF aF)
abbrev aW:=mz 3 9 1
abbrev aO:=my 3 9 3
abbrev bX:=b aO (a aO aO)
abbrev d7:=E 0 aO bX
abbrev a6:=Z 0 0 0 (V (a aE aE)) aC
abbrev bY:=a (mr 3 5) (my 3 5 2)
abbrev d8:=f (Z 2 0 1 (V (U a6)) (V bY)) (G 0 a4 a4)
abbrev d9:=A 2 (mz 5 11 3) (B 1 d8 d8)
abbrev eA:=Z 2 0 0 (V (U c1)) (V (U dM))
abbrev eB:=Z 0 1 0 (V (g aJ aQ)) (E 0 (my 2 8 6) (G 0 eA eA))
abbrev eC:=A 2 (mz 5 11 2) (B 1 eB eB)
abbrev eD:=A 2 eC eC
lemma iD:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma iE:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
abbrev eE:=my 2 3 0
abbrev eF:=b eE eE
abbrev eG:=my 2 14 0
abbrev eH:=b eG eG
abbrev eI:=my 2 20 10
abbrev eJ:=b eI eI
abbrev eK:=mz 2 8 1
abbrev aX:=mr 2 5
abbrev eL:=Z 1 1 0 (U (b aX aD)) aS
abbrev eM:=E 2 (my 2 39 28) (C 2 (Z 2 0 0 (U (b eK eK)) (b aV aV)) (Z 0 1 1 (U eL) eL))
abbrev a7:=F 2 eM eM
abbrev eN:=F 4 a7 a7
lemma iG:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma iH:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
lemma kC:M 9 39 20 51 285 0 48 1 0 0 0:=I 12 (I 12 (K 14 (K 9 (I 4 hW (J 2 (J 2 (c (d hX (e (c (N (U aA)) hY) (d hZ (N (V (U aA)))))) (N (V (U (b dT dT))))) (N (V (U (B 2 (my 4 10 6) (Z 2 2 0 (V (G 1 dU dU)) (a dV dV))))))) (N (V (U (A 2 (f dW dW) (C 1 dX dX))))))) (I 3 (c (c (J 6 (e h2 (N dY)) (N (F 3 a5 a5))) (N (V (a dZ dZ)))) (N (V (a d0 d0)))) (N (V (C 3 (a (mz 6 19 3) (F 0 bU (F 0 bU bU))) (B 3 d2 (f (F 0 (f aP (a (mz 3 7 3) (my 3 7 7))) (a d3 d3)) (g d4 (G 0 bV bV))))))))) (J 8 (J 4 (e (c (J 2 (e h6 (N (my 2 11 11))) (N (A 1 d6 d6))) (N (E 0 aV (F 0 bW bW)))) (N (G 0 (b aW (a aW aW)) (F 0 d7 d7)))) (N (A 2 d9 d9))) (N (V (G 4 eD eD))))) (K 8 (K 4 (c (c (c (d iD iE) (N (V (U eF)))) (N (V (U eH)))) (N (V eJ))) (N (V a7))) (N (V eN)))) (K 8 (K 4 (c (c (c (d iG iH) (N (V (U eF)))) (N (V (U eH)))) (N (V eJ))) (N (V a7))) (N (V eN)))
lemma iI:M 1 2 4 0 4 0 0 1 0 2 0:=P rfl
lemma iJ:M 1 4 2 0 0 0 0 1 0 4 0:=P rfl
abbrev eO:=mz 4 4 3
abbrev bZ:=my 5 6 3
abbrev eP:=a bZ (a bZ bZ)
abbrev eQ:=g aF (F 0 bT bT)
abbrev eR:=a d2 (f eQ eQ)
lemma kD:M 9 6 20 0 38 51 21 1 0 2 0:=e (d (d (c (e iI (N (U aR))) (e (d (e iJ (N (V bR))) (N (V bG))) (N eO))) (N (E 0 aK (b aK aK)))) (N (G 0 eP eP))) (N (b eR eR))
lemma iK:M 1 3 6 0 6 0 0 1 0 0 2:=P rfl
abbrev eS:=b bP aA
abbrev eT:=mz 3 4 1
abbrev eU:=Z 1 1 0 (V (Z 1 0 1 (V (U aA)) (U eS))) (a eT eT)
abbrev eV:=F 1 eU eU
abbrev eW:=mz 6 20 2
abbrev eX:=Z 2 0 0 (U (V (U aA))) bC
abbrev b0:=my 3 21 7
abbrev eY:=b b0 (a b0 b0)
abbrev eZ:=f (f (B 1 (my 7 9 4) (G 1 (b eX eX) (G 0 bY (b a6 a6)))) (E 0 aW (F 0 bX bX))) (E 0 (mz 3 21 1) (F 0 eY eY))
lemma kE:M 9 39 6 6 136 0 93 1 0 0 2:=I 2 (c (J 4 (c (e iK (N a3)) (N bJ)) (N (V (C 2 eV eV)))) (N (V (a eW eW)))) (N (V (U (B 1 eZ eZ))))
abbrev b1:=mz 6 7 3
abbrev e0:=g aK (a b1 (a b1 b1))
lemma kF:M 9 6 6 0 18 6 21 1 0 2 2:=(N (U (V (b e0 e0))))
lemma iN:M 1 3 3 0 1 0 0 1 0 0 0:=P rfl
lemma iO:M 2 1 3 0 1 2 0 1 1 0 0:=Q rfl
lemma iP:M 2 2 1 0 0 0 2 1 1 1 1:=R rfl
lemma iQ:M 1 3 7 0 7 0 0 1 0 0 3:=P rfl
abbrev e1:=E 2 (my 2 7 4) cA
lemma iS:M 1 3 3 0 3 0 0 1 0 0 10:=P rfl
abbrev e2:=X 3 0 0 aG (V aG)
lemma iT:M 1 2 3 0 0 0 0 1 0 0 13:=P rfl
lemma iU:M 1 3 3 0 3 0 0 1 0 0 16:=P rfl
lemma iV:M 1 2 3 0 0 0 0 1 0 0 19:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma iW:M 1 10 22 0 100 10 0 1 0 3 0:=P rfl
abbrev e3:=Z 1 1 0 (U eS) aL
abbrev e4:=mz 5 7 2
abbrev e5:=Z 2 2 0 (V (F 1 e3 e3)) (a e4 e4)
abbrev e6:=F 2 e5 e5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma iX:M 1 16 22 0 192 8 0 1 0 13 0:=P rfl
abbrev e7:=mz 4 6 1
abbrev e8:=f (E 0 aX aI) (a e7 e7)
abbrev e9:=F 1 e8 e8
abbrev fA:=G 2 e9 e9
lemma iY:M 1 4 2 0 2 0 2 1 3 0 0:=P rfl
lemma iZ:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma i0:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev fB:=Z 0 0 1 (V bQ) (U (b bD a0))
abbrev fC:=E 0 aD aI
abbrev b2:=g bL fC
abbrev fD:=my 6 14 10
abbrev fE:=my 2 15 5
abbrev fF:=Z 2 0 0 aM (U aM)
abbrev fG:=mz 4 8 1
abbrev fH:=f (G 0 (A 1 bL dG) (F 0 fF fF)) (a fG fG)
abbrev fI:=mz 3 7 2
abbrev fJ:=b fI cM
abbrev fK:=A 2 fI e1
abbrev fL:=my 3 15 12
abbrev fM:=Z 2 0 0 (U aM) aL
abbrev fN:=C 3 (F 4 (f fJ fJ) (C 2 fK fK)) (E 3 fL (E 3 fL (B 3 (mz 4 15 3) (C 3 (b bS bS) (Z 1 3 0 (V c8) (F 0 fM fM))))))
abbrev fO:=X 6 0 0 (V bI) bI
abbrev fP:=b (mr 3 7) (f fO bM)
abbrev fQ:=f (C 1 fP fP) (a bK (a bK (mz 3 15 2)))
abbrev fR:=A 2 fQ fQ
abbrev fS:=F 4 fR fR
lemma kG:M 9 29 22 53 257 0 11 1 0 0 0:=I 35 (J 8 (J 8 (d (K 2 (e iN (c iO (d (N (V (U aA))) (d iP (N (V (U aA))))))) (I 2 iQ (N e1))) (d (e iS (N e2)) (d (c (e iT (N aL)) (N (U (V aG)))) (d (e iU (N e2)) (c (e iV (N aL)) (N (U (V aG)))))))) (I 8 iW (N (C 4 e6 e6)))) (I 8 iX (N (G 4 fA fA)))) (K 16 (K 14 (J 3 (d (c (J 1 (I 1 iY (J 1 (c (e c0 (c iZ i0)) (N (U (V aD)))) (N (U (V aX))))) (N (U (V fB)))) (N (V (U (G 0 b2 b2))))) (N (V (U (a fD fD))))) (N (V (U (E 2 (b (b (ml 2 15 1 13 1 0) (my 2 15 8)) (b fE fE)) (A 1 fH fH)))))) (N (V (U (A 7 fN fN))))) (N (V (B 8 fS fS))))
lemma i6:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
lemma i7:M 1 4 4 0 4 1 0 1 0 4 0:=P rfl
abbrev fT:=F 0 d5 bV
abbrev fU:=E 0 aV bW
abbrev fV:=a (mz 7 11 5) (E 0 aV (F 0 fU fU))
abbrev fW:=f fV fV
lemma kH:M 9 6 22 0 44 53 21 1 0 2 0:=e (d (d (d (c (d (d (e i6 (N aE)) (N (U (V (U aA))))) (N (V (U aA)))) (e i7 (N eO))) (N (V (U (g aE aH))))) (N (V b2))) (N (f fT fT))) (N (U (a fW fW)))
lemma i9:M 1 6 6 0 24 0 0 1 0 0 2:=P rfl
abbrev fX:=mz 6 6 2
abbrev fY:=D 1 (Z 1 0 0 (V (U aU)) (V (U aU))) dO
abbrev fZ:=my 3 15 5
abbrev b3:=b fZ (a (mz 3 15 1) fZ)
abbrev f0:=f (f (B 1 (my 3 5 3) (E 0 aX aH)) (b aO (a aW aO))) b3
abbrev f1:=A 1 f0 f0
lemma kI:M 9 29 6 6 106 0 58 1 0 0 2:=I 4 (c (J 2 (e i9 (N (X 24 0 0 fX (V fX)))) (N (V (G 1 fY fY)))) (N (V (b b3 b3)))) (N (V (U (A 2 f1 f1))))
lemma jC:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma jD:M 2 1 3 0 0 0 1 1 0 0 1:=Q rfl
lemma jE:M 2 2 1 0 0 0 1 1 0 1 1:=R rfl
lemma jF:M 1 2 2 0 2 0 0 1 0 1 2:=P rfl
lemma jG:M 1 2 4 0 4 0 0 1 0 3 0:=P rfl
lemma jH:M 1 6 3 0 6 0 0 1 0 5 0:=P rfl
lemma jI:M 1 6 4 0 12 0 0 1 0 11 0:=P rfl
lemma jK:M 1 2 4 0 4 0 0 1 0 17 0:=P rfl
lemma jL:M 1 6 3 0 6 0 0 1 0 19 0:=P rfl
lemma jM:M 1 4 2 0 2 0 2 1 2 0 0:=P rfl
lemma jN:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma jO:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
lemma jP:M 3 1 2 0 0 3 0 1 5 0 0:=Q rfl
lemma jQ:M 3 1 2 0 0 3 0 1 5 1 0:=Q rfl
abbrev f2:=g bP (Z 2 0 0 (U (V (U aA))) aR)
abbrev f3:=g aB a4
lemma jW:M 1 25 4 0 42 0 14 1 8 0 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma jX:M 1 25 8 0 72 0 14 1 0 0 4:=P rfl
abbrev f4:=mz 2 12 1
abbrev f5:=mr 2 6
abbrev f6:=Z 0 0 2 (b f4 f4) (U (Z 0 2 0 (U (A 1 f5 f5)) (b aT aT)))
abbrev f7:=A 2 f6 f6
abbrev f8:=F 4 f7 f7
abbrev f9:=B 8 f8 f8
lemma kJ:M 9 25 12 43 71 0 7 1 0 0 0:=K 32 (e (I 11 (c (c (c (d jC (c jD (d jE (e jF (N aA))))) (e jG (N aN))) (d (e jH (N (V a3))) (N (V (U bO))))) (c (e jI (N (V (my 4 6 3)))) (c (e jK (N aN)) (d (e jL (N (V a3))) (N (V (U bO))))))) (K 6 (J 3 (c (J 1 (I 1 jM (J 1 (c (e (c jN jO) (c jP jQ)) (N (U (V aD)))) (N (U (V aX))))) (N (U (V fB)))) (N (U (V (U (Z 6 0 0 (V (U aF)) (V (a (mz 5 6 5) (my 5 6 6))))))))) (N (V (U (Z 2 3 0 (V (E 2 (ml 2 6 1 4 1 0) (F 1 f2 f2))) bF))))) (N (V (U (C 3 (f (F 0 a5 b9) (F 0 f3 f3)) (f (Z 3 0 3 (V (U aF)) (V (E 3 aF dE))) (a (my 6 7 7) (mz 6 7 6))))))))) jW) (I 32 jX (N (V (U (A 16 f9 f9)))))
lemma jY:M 1 6 2 0 0 0 0 1 0 2 0:=P rfl
abbrev gA:=my 3 6 5
abbrev gB:=mz 5 5 2
abbrev b4:=mz 5 5 4
abbrev a8:=my 7 9 5
abbrev gC:=F 0 a1 a1
lemma kK:M 9 6 12 0 14 43 21 1 0 2 0:=d (e (d (e (d (e jY (N (V dY))) (N (V (U aF)))) (N (V (a gA gA)))) (N (V (U bJ)))) (N (V (U (g gB (a b4 (a b4 (X 5 0 0 b4 (V (Z 5 0 0 (V (U aD)) (V fC))))))))))) (N (U (V (a a8 (a a8 (a a8 (a a8 (g aT (G 0 gC gC)))))))))
lemma jZ:M 2 4 1 0 0 1 2 1 0 0 2:=R rfl
lemma j0:M 2 4 1 0 2 0 2 1 0 0 3:=R rfl
lemma j1:M 2 4 1 0 2 0 2 1 0 0 4:=R rfl
lemma j2:M 2 4 1 0 2 0 2 1 0 0 5:=R rfl
lemma j3:M 2 4 1 0 0 1 2 1 0 0 6:=R rfl
lemma j4:M 2 4 1 0 2 0 2 1 0 0 7:=R rfl
abbrev gD:=mz 6 8 1
abbrev gE:=mz 6 6 1
abbrev b5:=a gE gE
abbrev gF:=D 1 aU bY
abbrev b6:=my 3 5 0
abbrev gG:=Z 0 0 0 (U (V (U a2))) (b b6 (a b6 b6))
abbrev gH:=Z 30 0 0 (U (V (U (Z 3 0 0 (V (U gG)) (V (U gG)))))) (V (U (a b5 b5)))
abbrev gI:=mr 3 8
abbrev b7:=my 5 8 5
abbrev gJ:=Z 0 0 2 (V (g aI (a gB (Z 3 0 0 (V (U a6)) (V (g aU fO)))))) (E 0 (B 1 gI gI) (a b7 (a b7 b7)))
lemma kL:M 9 25 6 6 94 0 44 1 0 0 2:=I 4 (J 2 (c (d jZ (d j0 (d j1 (d j2 (d j3 j4))))) (N (V (a gD gD)))) (N (V (C 2 b5 (F 1 gF gF))))) (N (V (U (C 4 (G 0 gH gH) (B 2 gJ gJ)))))


theorem initial0 : Masked.Aug Masked.firstMask 6 37 25 36 395 0 27 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j5

theorem side0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 25 0 33 36 10 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j6

theorem strip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 37 4 2 91 0 61 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j7

theorem tile0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 2 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j8

theorem initial1 : Masked.Aug Masked.firstMask 6 27 11 29 64 0 9 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j9

theorem side1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 6 4 11 0 5 29 10 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kA

theorem strip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 6 27 4 2 71 0 36 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kB

theorem tile1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 6 4 4 0 8 2 10 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact j8

theorem initial2 : Masked.Aug Masked.firstMask 9 39 20 51 285 0 48 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kC

theorem side2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 20 0 38 51 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kD

theorem strip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 39 6 6 136 0 93 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kE

theorem tile2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kF

theorem initial3 : Masked.Aug Masked.firstMask 9 29 22 53 257 0 11 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kG

theorem side3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 22 0 44 53 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kH

theorem strip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 29 6 6 106 0 58 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kI

theorem tile3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kF

theorem initial4 : Masked.Aug Masked.firstMask 9 25 12 43 71 0 7 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kJ

theorem side4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 12 0 14 43 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kK

theorem strip4 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 25 6 6 94 0 44 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kL

theorem tile4 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact kF

end CriticalTensor.GapTransfers.SeedsFive

namespace CriticalTensor.GapTransfers.SeedsTen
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
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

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
abbrev c:=@C 0
abbrev d:=@J 0
abbrev e:=@D 0
abbrev f:=@I 0
abbrev g:=@K 0
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@G 0
abbrev k:=@L 0
abbrev l:=@H 0

lemma l5:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma eJ:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma l6:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma l7:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
abbrev eK:=f l6 l7
abbrev eL:=g l5 (d eJ eK)
lemma l8:M 1 3 3 0 3 0 0 1 0 3 0:=P rfl
abbrev aG:=mz 3 3 2
lemma l9:M 1 2 2 0 0 0 0 1 0 6 0:=P rfl
abbrev aC:=mz 2 2 2
abbrev aD:=mz 2 2 1
lemma mA:M 1 2 2 0 0 0 0 1 0 8 0:=P rfl
lemma mB:M 1 14 2 0 0 0 0 1 0 10 0:=P rfl
abbrev eM:=my 2 14 7
lemma mD:M 1 26 2 0 0 0 0 1 0 24 0:=P rfl
lemma mG:M 2 1 2 0 0 2 0 1 2 0 0:=Q rfl
lemma mH:M 2 1 2 0 0 2 0 1 2 1 0:=Q rfl
abbrev eN:=d mG mH
lemma mI:M 2 1 2 0 0 2 0 1 4 0 0:=Q rfl
lemma mJ:M 2 1 2 0 0 2 0 1 4 1 0:=Q rfl
lemma mK:M 2 1 2 0 0 2 0 1 6 0 0:=Q rfl
lemma mL:M 2 1 2 0 0 2 0 1 6 1 0:=Q rfl
abbrev a9:=mr 2 6
abbrev aI:=my 2 6 3
abbrev bA:=mz 2 6 1
abbrev aT:=c bA bA
abbrev eO:=e aI aT
abbrev eP:=e a9 eO
abbrev eQ:=mr 3 6
abbrev eR:=A 1 eQ eQ
abbrev aA:=mz 2 3 1
lemma aE:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aF:=O 0 aA aE
abbrev bB:=mz 3 3 1
abbrev eS:=Z 6 0 0 (U (V (U bB))) (V (U (a bB bB)))
abbrev cF:=Z 1 0 0 (V (U (c aG aF))) (V (U eS))
abbrev cG:=i cF cF
abbrev cH:=mz 3 3 3
abbrev eT:=X 0 0 0 (V cH) cH
abbrev aU:=a cH eT
abbrev aY:=mz 3 5 2
abbrev aM:=mr 2 3
abbrev cI:=C 1 aM aM
abbrev eU:=Z 1 0 2 (V (Z 6 0 0 (U (V (U bB))) (Z 6 0 0 (U (V (U bB))) aU))) (V (U (C 2 aY (l cI aF))))
lemma mP:M 2 2 1 0 0 0 2 1 8 0 0:=R rfl
lemma mQ:M 2 2 1 0 0 0 2 1 8 0 1:=R rfl
abbrev eV:=mz 2 3 2
lemma mR:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma mS:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma mT:M 2 1 2 0 0 2 0 1 12 0 0:=Q rfl
lemma mU:M 2 1 2 0 0 2 0 1 12 1 0:=Q rfl
abbrev eW:=d mT mU
lemma mV:M 2 1 2 0 0 2 0 1 14 0 0:=Q rfl
lemma mW:M 2 1 2 0 0 2 0 1 14 1 0:=Q rfl
lemma mX:M 2 1 2 0 0 2 0 1 16 0 0:=Q rfl
lemma mY:M 2 1 2 0 0 2 0 1 16 1 0:=Q rfl
abbrev eX:=d mX mY
abbrev cJ:=mz 2 8 1
abbrev cK:=my 2 8 4
abbrev eY:=c cJ cK
abbrev cL:=my 3 4 1
abbrev bC:=i aF aF
abbrev bD:=my 3 10 5
abbrev aJ:=i aE aE
abbrev eZ:=j aM aJ
abbrev aN:=l aE aJ
abbrev bV:=O 0 aM aE
abbrev e0:=Z 2 1 1 (V (U bV)) (V (U bV))
abbrev cM:=G 2 bV e0
abbrev e1:=H 3 (C 1 eZ eZ) (D 3 aN cM)
abbrev e2:=D 5 bD e1
abbrev e3:=a bD bD
abbrev e4:=c e3 e3
abbrev bE:=mz 4 10 3
abbrev aK:=X 0 0 0 aC (V aC)
abbrev aL:=j aK aE
abbrev e5:=my 2 5 0
abbrev e6:=b aL (c e5 e5)
abbrev cN:=mz 10 13 5
lemma m1:M 1 2 16 0 0 0 0 1 0 0 3:=P rfl
abbrev e7:=my 2 16 8
abbrev e8:=Z 2 0 0 aK (U aK)
abbrev bW:=h e8 e8
abbrev e9:=i bW bW
abbrev fA:=b e9 e9
abbrev aH:=Z 2 0 0 (U (V (U aD))) aK
abbrev bF:=Z 1 0 0 (V (U aH)) (V (U aH))
abbrev fB:=b bF bF
abbrev fC:=e cK (h fB fB)
abbrev fD:=i fC fC
abbrev aZ:=mr 2 4
abbrev cO:=C 1 aZ aZ
abbrev aO:=mz 2 7 1
abbrev bX:=c aO aO
abbrev cP:=mz 2 14 1
abbrev fE:=b (k cO bX) (c cP cP)
abbrev fF:=E 2 fE fE
abbrev fG:=E 4 fF fF
abbrev fH:=mz 2 25 1
abbrev cQ:=mz 2 12 1
abbrev bY:=c cQ cQ
abbrev cR:=mr 2 7
abbrev fI:=Z 0 0 2 aT (U (C 1 cR cR))
abbrev bG:=my 2 12 6
abbrev bH:=my 2 4 2
abbrev cS:=c aZ bH
abbrev bI:=mz 4 6 3
abbrev aP:=c aA aA
abbrev bJ:=k aP aP
abbrev cT:=c bI (a bI (h bJ bJ))
abbrev cU:=mr 3 3
abbrev cV:=A 1 cU cU
abbrev fJ:=D 5 aY (G 4 cU (Z 1 2 2 (V (U cV)) (V (U cV))))
abbrev cW:=mz 4 4 3
abbrev fK:=a cW bW
abbrev fL:=Z 5 0 5 (b cT cT) (U (C 5 (mz 4 13 3) (b fJ (b fK fK))))
abbrev fM:=C 10 (E 1 (B 2 (c fH fH) (B 2 bY fI)) (B 1 (c (mz 2 24 1) (my 2 24 12)) (Z 0 0 1 (c cQ bG) (U (b (Z 0 0 1 (V (Z 2 0 0 (U (V (U aD))) (V (U aD)))) (U cS)) eY))))) (B 5 fL fL)
abbrev fN:=C 13 fM fM
abbrev aB:=mz 2 5 1
abbrev bK:=e aB aL
abbrev fO:=e aB bK
abbrev bL:=b aJ aJ
abbrev fP:=b (j aB (j aB (O 0 aB fO))) (e (my 2 18 18) (e (mz 2 18 2) (l aE (b bL bL))))
abbrev aQ:=my 2 10 5
abbrev a0:=h aL aL
abbrev fQ:=O 0 aB a0
abbrev fR:=e aQ (i fQ fQ)
abbrev bZ:=mr 2 10
abbrev bM:=mr 2 5
abbrev cX:=c bM aB
abbrev fS:=E 1 cX cX
abbrev fT:=D 4 bZ (B 2 fS fS)
abbrev cY:=mz 2 10 1
abbrev aR:=c cY cY
abbrev fU:=B 10 (h fP fP) (B 10 (i fR fR) (F 5 fT (E 5 aR (D 5 aQ fT))))
abbrev fV:=A 10 fU fU
abbrev fW:=A 20 fV fV
lemma rV:M 18 50 19 174 4 0 109 1 0 0 0:=K 148 (I 15 (I 11 (d (d (d (d (d eL (f l8 (N aG))) (g (f l9 (N aC)) (N (U (V (U aD)))))) (g (f mA (N aC)) (N (U (V (U aD)))))) (g (f mB (N (V (my 2 14 14)))) (N (V (U eM))))) (g (f mD (N (V (my 2 26 26)))) (N (V (U (my 2 26 13)))))) (J 4 (J 4 (J 2 (g (d (J 1 (f eN (f (d mI mJ) (d mK mL))) (N (U (V a9)))) (N (U (V aI)))) (N (U (V (U (my 4 6 5)))))) (N (V (U (A 2 (mz 6 8 5) (F 1 eP eP)))))) (N (V (U (l (C 2 eR eR) (l (a (my 3 6 5) eO) cG)))))) (N (V (U (B 4 (b cG cG) (H 4 cF (F 2 eU eU)))))))) (J 5 (J 5 (J 5 (d (f (d (g (g mP mQ) (N (U (V (U aD))))) (N (c eV eV))) (g (d (f (d mR mS) (f eW (f (d mV mW) eX))) (N (U (V (U eY))))) (N (U (V (U (my 4 8 7))))))) (N (U (V (b (a cL (ml 3 4 0 9 0 1)) bC))))) (N (U (V (U e2))))) (N (V (U (i e1 (h e4 e4)))))) (N (V (U (b (F 5 (e bD (a bE (h e6 e6))) (D 5 bD e2)) (a cN (a cN cN)))))))) (I 80 (I 52 (J 16 (d (d (d (f m1 (N (my 2 16 16))) (N (U e7))) (N (h fA fA))) (N (i fD fD))) (N (V (E 8 fG fG)))) (N (V (E 26 fN fN)))) (N (V (C 40 fW fW))))
lemma m8:M 1 3 3 0 3 0 0 1 0 2 0:=P rfl
lemma m9:M 1 3 2 0 0 0 0 1 0 5 0:=P rfl
abbrev aS:=my 3 6 3
abbrev cZ:=b aH aH
abbrev c0:=c (my 2 6 5) cZ
abbrev c1:=b aF aF
abbrev bN:=b bC bC
abbrev c2:=my 5 18 7
abbrev fX:=a c2 (a c2 c2)
abbrev c3:=a (mz 3 4 3) (my 3 4 4)
abbrev b0:=l aE (b aN aN)
abbrev c4:=my 9 18 7
abbrev fY:=e (b c3 b0) (a c4 (a c4 c4))
lemma rW:M 18 6 19 0 11 174 42 1 0 2 0:=g (g (f (f (d (f m8 (N (X 3 0 0 aG (V aG)))) (g (f m9 (N (V aP))) (N (U (V (U aG)))))) (N (V (c aS c0)))) (N (U (V (U (e (b c1 c1) (c bN bN))))))) (N (U (V (U (c fX fX)))))) (N (U (V (a fY fY))))
lemma nD:M 1 4 6 0 12 0 0 1 0 0 2:=P rfl
abbrev fZ:=my 6 8 2
abbrev c5:=c aI aI
abbrev f0:=c bH bH
abbrev bO:=b aE f0
abbrev bP:=b c5 bO
abbrev c6:=h bP bP
abbrev b1:=h bP c6
abbrev f1:=i aU aU
abbrev c7:=b f1 f1
abbrev f2:=c c7 c7
abbrev f3:=mz 6 13 3
abbrev f4:=mz 6 6 3
abbrev f5:=my 2 3 0
abbrev a1:=b aE (c f5 f5)
abbrev b2:=D 2 aM cI
abbrev f6:=G 3 aA b2
abbrev aV:=my 3 4 2
abbrev f7:=i f6 (a aV aV)
abbrev a2:=mz 6 7 3
abbrev a3:=G 3 aA (G 3 aA f6)
abbrev bQ:=my 5 6 3
abbrev b3:=i aL a0
abbrev b4:=a bQ b3
abbrev f8:=c aY (a aY aY)
abbrev f9:=b f8 f8
abbrev gA:=c f9 f9
abbrev gB:=c gA gA
abbrev gC:=a b1 b1
abbrev c8:=e aI (a (mz 3 6 3) (my 3 6 6))
abbrev gD:=i c8 c8
abbrev b5:=D 3 aI a3
abbrev b6:=j aA aF
abbrev b7:=j aA b6
abbrev c9:=i b7 b7
abbrev gE:=my 7 9 3
abbrev gF:=B 3 (e bG (i gD gD)) (i (i b5 c9) (a gE gE))
abbrev gG:=my 18 25 17
abbrev gH:=a gG gG
lemma rX:M 18 50 6 12 161 0 271 1 0 0 2:=J 6 (f (I 6 (d (d (f nD (N (mz 4 6 2))) (N (V (a fZ fZ)))) (N (V b1))) (N (V (U (B 6 (c f2 f2) (C 6 f3 (A 6 f3 (H 3 (X 15 0 3 f4 (V (X 15 0 3 f4 (V (D 3 a1 f7))))) (A 3 a2 (O 0 a3 b4)))))))))) (N (V (U (b (Z 0 0 0 (V (U gB)) (V (U gB))) (e b1 (c gC gC))))))) (N (V (U (a (E 3 gF gF) (a gH gH)))))
abbrev gI:=j aN (a a2 (a a2 a2))
abbrev dA:=c gI gI
lemma rY:M 18 6 6 0 18 12 42 1 0 2 2:=(N (U (V (b dA dA))))
lemma nH:M 2 5 1 0 0 0 4 1 0 0 0:=R rfl
lemma nI:M 2 2 1 0 0 0 2 1 0 3 1:=R rfl
lemma nJ:M 1 2 2 0 0 0 0 1 0 5 0:=P rfl
lemma nK:M 1 2 2 0 0 0 0 1 0 7 0:=P rfl
lemma nL:M 1 9 3 0 9 0 0 1 0 9 0:=P rfl
abbrev dB:=my 3 9 6
lemma nM:M 1 20 2 0 0 0 0 1 0 18 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma nP:M 1 39 3 0 39 0 0 1 0 38 0:=P rfl
abbrev gJ:=my 3 39 26
lemma nQ:M 1 2 2 0 0 0 0 1 0 0 3:=P rfl
lemma nR:M 1 3 3 0 3 0 0 1 0 0 5:=P rfl
abbrev bR:=mr 2 2
abbrev dC:=c bR aD
abbrev gK:=k dC aP
abbrev gL:=my 4 5 2
abbrev dD:=a gL gL
abbrev gM:=a (my 4 10 10) (mz 4 10 4)
abbrev gN:=mz 5 7 2
abbrev gO:=H 3 c3 f7
lemma nZ:M 1 2 2 0 0 0 0 1 0 0 8:=P rfl
abbrev gP:=f nZ (N (V aC))
abbrev aW:=c aB aB
abbrev aX:=k aW aW
abbrev gQ:=mz 2 20 1
abbrev dE:=mz 2 19 1
abbrev dF:=c dE dE
lemma n0:M 3 2 1 0 0 0 3 1 2 0 0:=R rfl
lemma n1:M 3 2 1 0 0 0 3 1 2 0 1:=R rfl
lemma n2:M 2 1 2 0 0 2 0 1 5 0 0:=Q rfl
lemma n3:M 2 1 2 0 0 2 0 1 5 1 0:=Q rfl
abbrev gR:=d n2 n3
lemma n4:M 2 1 2 0 0 2 0 1 7 0 0:=Q rfl
lemma n5:M 2 1 2 0 0 2 0 1 7 1 0:=Q rfl
abbrev gS:=d n4 n5
lemma n6:M 3 2 1 0 0 0 3 1 9 0 0:=R rfl
lemma n7:M 3 2 1 0 0 0 3 1 9 0 1:=R rfl
abbrev gT:=my 2 10 3
abbrev b8:=c bA aI
abbrev gU:=k cS b8
abbrev gV:=my 5 10 7
abbrev gW:=j aB (j aB (j aB (j aB b3)))
abbrev dG:=k cX aW
abbrev dH:=c cY aQ
abbrev bS:=Y 5 0 0 aX (U dH)
abbrev gX:=h aX bS
abbrev gY:=e dG (h aX gX)
abbrev gZ:=b b3 b3
abbrev g0:=b (a (mz 5 7 5) (my 5 7 7)) gZ
abbrev g1:=my 2 9 6
abbrev dI:=k aK aP
abbrev g2:=h dI dI
abbrev g3:=b (D 3 g1 gO) (e (my 2 10 7) (b g2 g2))
abbrev dJ:=D 3 bA a3
abbrev a4:=mz 2 9 1
abbrev g4:=b f0 aL
abbrev a5:=e a4 g4
abbrev g5:=e a4 (e a4 a5)
abbrev g6:=a (mz 6 9 5) (e a4 g5)
abbrev g7:=c bQ (a bQ b4)
abbrev g8:=b (a (i dJ c9) g6) (i g7 g7)
abbrev g9:=Z 0 0 3 (V (U aF)) (V (U b2))
abbrev dK:=my 5 10 5
abbrev hA:=a dK (a dK dK)
abbrev hB:=l (i (G 3 aV (G 3 aV (G 3 aJ (O 3 aJ g9)))) g6) (i hA hA)
abbrev hC:=my 3 10 8
abbrev b9:=H 3 aE b2
abbrev dL:=a (mz 3 5 3) (my 3 5 5)
abbrev hD:=mz 5 6 3
abbrev hE:=a hD hD
abbrev hF:=a hE hE
abbrev dM:=e (C 3 hC (A 3 hC (b b9 dL))) (i hF hF)
abbrev hG:=j bR aH
abbrev hH:=O 0 (O 0 hG (a cL cL)) (c dD dD)
abbrev hI:=F 1 hH hH
abbrev hJ:=A 13 (my 10 39 26) (B 7 (F 3 dM dM) (H 4 dM (F 2 hI hI)))
lemma oF:M 1 3 2 0 0 0 1 1 0 0 10:=P rfl
lemma oG:M 3 3 1 0 0 1 4 1 0 0 12:=R rfl
lemma oH:M 3 3 1 0 0 1 4 1 0 0 13:=R rfl
lemma oI:M 3 3 1 0 0 1 4 1 0 0 14:=R rfl
lemma oJ:M 3 3 1 0 0 1 4 1 0 0 15:=R rfl
lemma oK:M 3 3 1 0 0 1 4 1 0 0 16:=R rfl
lemma oL:M 3 3 1 0 0 1 4 1 0 0 17:=R rfl
lemma oM:M 3 3 1 0 0 1 4 1 0 0 18:=R rfl
lemma oN:M 3 3 1 0 0 1 4 1 0 0 19:=R rfl
lemma oO:M 3 3 1 0 0 1 4 1 0 0 20:=R rfl
lemma oP:M 3 3 1 0 0 1 4 1 0 0 21:=R rfl
lemma oQ:M 3 3 1 0 0 1 4 1 0 0 22:=R rfl
lemma oR:M 3 3 1 0 1 0 4 1 0 0 23:=R rfl
lemma oS:M 3 3 1 0 0 1 4 1 0 0 24:=R rfl
abbrev dN:=mz 3 7 1
abbrev hK:=a dN dN
abbrev hL:=c dN hK
abbrev dO:=a aG aG
abbrev hM:=Z 3 0 0 (V (U dO)) (V (U dO))
abbrev hN:=b hM hM
abbrev oT:=d (g (f oF (N (V aP))) (g oG (g oH (g oI (g oJ (g oK (g oL (g oM (g oN (g oO (g oP (g oQ (g oR oS))))))))))))) (N (b (h hL hL) (c hN hN)))
abbrev hO:=my 3 5 3
abbrev hP:=my 2 5 3
abbrev hQ:=b (F 2 (a (my 3 5 4) b7) (A 2 hO (D 2 hP (Z 0 0 2 (U (V (U aD))) cO)))) (a (mz 5 9 4) g5)
abbrev dP:=mz 7 7 3
abbrev hR:=c aS aN
abbrev hS:=j aS (i hR hR)
abbrev hT:=k (k dC bX) aR
abbrev hU:=C 1 hT hT
abbrev hV:=Y 3 0 0 (U (V aG)) (U dO)
abbrev hW:=Z 2 0 0 (U (V (U hV))) (Z 2 0 0 (V eS) (V (U hV)))
abbrev hX:=my 3 21 14
abbrev dQ:=c cJ cJ
abbrev hY:=mz 2 11 1
abbrev hZ:=c hY hY
abbrev h0:=B 2 (k dQ hZ) (L 1 dG dG)
abbrev h1:=mz 3 19 1
abbrev h2:=a h1 h1
abbrev h3:=mr 4 4
abbrev h4:=my 2 4 4
abbrev h5:=e bG bY
abbrev h6:=B 1 (c h2 h2) (b (b (a h3 (e h4 aJ)) (Z 4 0 0 (V (U bF)) (V (U bF)))) (c h5 h5))
abbrev h7:=mz 3 18 2
abbrev cA:=mz 3 9 2
abbrev cB:=c dB (a cA cA)
abbrev h8:=Z 3 1 0 (U (V (U bV))) cB
abbrev h9:=D 1 hP gK
abbrev iA:=C 1 aY h9
abbrev dR:=B 3 (Z 3 0 1 (c (my 3 18 12) (a h7 h7)) (U (B 1 cB h8))) (L 1 (Z 2 0 2 cB (U (B 1 iA iA))) (Z 3 0 1 cB (U h8)))
abbrev iB:=C 4 dR dR
abbrev iC:=E 12 iB (D 8 dR iB)
abbrev iD:=mz 3 19 2
abbrev bT:=e dE (b g4 (c aQ aQ))
abbrev iE:=c iD bT
abbrev iF:=b iE iE
abbrev a6:=l aE bL
abbrev dS:=B 3 iF (C 3 (my 3 39 22) (b (b (G 3 aA (G 3 aA (G 3 aA (G 3 aA b9)))) a6) (b a6 a6)))
abbrev iG:=E 3 dS dS
lemma o1:M 2 2 1 0 0 0 2 1 14 0 0:=R rfl
lemma o2:M 2 2 1 0 0 0 2 1 14 0 1:=R rfl
abbrev dT:=Z 1 0 1 (V (U aD)) (U dC)
abbrev iH:=Z 2 1 0 (V (U cS)) (V (U (j aC aE)))
abbrev iI:=mz 6 10 4
abbrev iJ:=a iI (a iI gX)
abbrev iK:=a (e a9 (a aS aS)) (j (mz 2 4 2) a0)
abbrev iL:=F 1 iK iK
abbrev iM:=mz 6 6 4
abbrev dU:=h bJ (Y 3 0 0 bJ (U b8))
abbrev iN:=a iM (a iM dU)
abbrev iO:=c bE (a bE (h aX aX))
abbrev iP:=j aZ bW
abbrev iQ:=k cO aW
abbrev dV:=C 2 iD (D 2 (my 2 19 12) (k iQ aR))
abbrev bU:=mz 2 4 1
abbrev iR:=c aZ bU
abbrev iS:=k iR aT
abbrev iT:=a gJ (mz 3 39 2)
abbrev dW:=B 3 (E 4 iF (B 2 dV dV)) (e (B 3 (b dL b0) (b (b b2 (a (mz 3 7 3) (my 3 7 7))) a6)) (c iT iT))
abbrev iU:=E 7 (B 3 (C 1 (mz 3 38 2) (D 1 (my 2 38 25) (k (k (k (c aM aA) aT) aR) dF))) (B 1 dV (C 1 (mz 3 20 2) (D 1 (my 2 20 13) (k iS aR))))) dW
abbrev iV:=A 7 dW dW
lemma rZ:M 18 77 25 186 308 0 277 1 0 0 0:=I 63 (K 69 (I 48 (K 2 (K 4 (d (d (d (d (g nH (d eJ (d eK (g nI (N (U (V (U aD)))))))) (g (f nJ (N aC)) (N (U (V (U aD)))))) (d (g (f nK (N aC)) (N (U (V (U aD))))) (f nL (N (V dB))))) (g (f nM (N (V (my 2 20 20)))) (N (V (U (my 2 20 10)))))) (f nP (N (V gJ)))) (J 3 (d (d (d (J 1 (g (d (f nQ (N (V aC))) (N (U (V aD)))) (f nR (N (V aG)))) (N gK)) (N dD)) (N (V (e aQ gM)))) (N (V (b (a gN gN) (e bG (a (my 4 12 12) (mz 4 12 4))))))) (N (V (D 3 (my 2 39 21) (b (b gO gM) (a (my 4 20 20) (mz 4 20 4)))))))) (J 2 (d (d (d gP (N (V cZ))) (N (V aX))) (N (V (c gQ gQ)))) (N (V (B 2 dF (Z 0 0 2 aR (U (C 1 bZ bZ)))))))) (J 26 (K 12 (J 6 (J 2 (d (J 2 (g (f (g n0 n1) (f gR (f gS (g n6 n7)))) (N (U (V (U (c gT gT)))))) (N (U (V (C 1 gU gU))))) (N (U (V (U (a gV (a gV gW))))))) (N (V (U (A 1 gY gY))))) (N (V (U (A 6 (h g0 g0) (E 3 g3 g3)))))) (N (V (U (B 6 (C 3 g8 g8) (A 3 hB hB)))))) (N (V (C 13 hJ hJ))))) (I 35 (I 20 (J 6 (J 4 (J 4 oT (N (E 2 hQ hQ))) (N (V (E 4 (b (X 28 0 0 (V dP) (a dP dP)) (i hS hS)) (A 4 (my 8 19 13) (E 2 hU hU)))))) (N (V (E 2 (E 4 (Z 2 0 0 (b hW hW) (U (a hX (a hX (mz 3 21 2))))) (A 4 (my 4 39 28) (C 2 h0 h0))) (E 1 h6 h6))))) (N (V iC))) (N (V (A 15 iC (E 12 dS (E 6 iG iG))))))) (K 28 (K 22 (J 7 (J 2 (d (J 2 (g (J 2 (f eW (f (g o1 o2) eX)) (N (U (V (B 1 dT dT))))) (N (U (V (U (h a1 a1)))))) (N (U (V (U (Z 0 0 2 (V (U (O 0 bH c3))) (V (U (Z 7 1 1 (V (U iH)) (V (U iH))))))))))) (N (V (U iJ)))) (N (V (U (b iL (b iN iN)))))) (N (V (U (B 5 (b (G 2 (ml 4 6 0 13 0 2) iL) iJ) (C 2 (b (B 3 (X 4 0 0 (V cW) cW) b5) (e aQ (a (mz 3 10 3) (my 3 10 10)))) (Z 8 0 2 iO (U (C 2 (a bE bE) (B 1 iP iP)))))))))) (N (V (A 11 iU iU)))) (N (V (E 14 iV iV))))
lemma pF:M 1 6 2 0 0 0 0 1 0 2 0:=P rfl
abbrev iW:=my 6 7 5
abbrev iX:=my 6 10 5
abbrev iY:=j (a bI bI) (a a2 (a a2 (h bO (h bO bO))))
abbrev dX:=j aA (j aA (j aA aN))
abbrev iZ:=b a5 a5
abbrev i0:=e (b dX dX) (c iZ iZ)
abbrev cC:=mz 9 13 5
abbrev a7:=mz 2 13 1
abbrev i1:=a cC (a cC (a cC (a cC (e a7 (h c6 c6)))))
lemma r0:M 18 6 25 0 29 186 42 1 0 2 0:=g (g (g (f (f pF (N (U (V (U (a iW iW)))))) (N (U (V (U (a iX iX)))))) (N (U (V (U (b iY iY)))))) (N (U (V (c i0 i0))))) (N (U (V (i i1 i1))))
lemma pG:M 1 3 6 0 6 0 0 1 0 0 2:=P rfl
abbrev i2:=my 3 6 4
abbrev i3:=my 2 6 4
abbrev i4:=j bR dI
abbrev dY:=D 1 i3 i4
abbrev i5:=mz 6 12 2
abbrev i6:=D 1 g1 (k iR aW)
abbrev i7:=mz 6 10 2
abbrev i8:=mz 6 13 1
abbrev i9:=a i8 i8
abbrev jA:=b (l (O 0 i4 (c a1 a1)) i9) (h bT bT)
abbrev dZ:=mz 3 9 1
abbrev jB:=a dZ (my 3 9 3)
abbrev jC:=b (a (mz 3 18 1) (my 3 18 6)) (b jB bN)
abbrev d0:=mz 3 5 1
abbrev jD:=c d0 (a d0 d0)
abbrev jE:=b jD jD
abbrev jF:=O 0 aF aU
abbrev jG:=Z 1 0 0 (V (U jF)) (V (U jF))
abbrev jH:=i jG jG
abbrev jI:=b bT bT
abbrev jJ:=a (mr 3 5) (my 3 5 2)
abbrev cD:=b bK bK
abbrev jK:=b (B 1 jB (b jJ bK)) (b cD cD)
abbrev jL:=B 2 (h jI jI) (E 1 jK jK)
abbrev jM:=my 12 77 47
abbrev jN:=a jM jM
lemma r1:M 18 77 6 12 245 0 451 1 0 0 2:=I 4 (J 3 (I 2 (J 2 (d (J 1 (f pG (N i2)) (N (D 1 i3 dY))) (N (V (a i5 i5)))) (N (V (b (E 1 i6 i6) (a i7 i7))))) (N (V (A 1 jA jA)))) (N (V (U (C 3 (h jC jC) (A 3 (my 6 39 17) (b (b (e (A 3 dB (G 3 aA (G 3 aA (H 3 aE b9)))) (c cA a5)) (c jE jE)) (b jH jH)))))))) (N (V (U (a (E 2 jL jL) (a jN jN)))))
lemma pN:M 1 2 2 0 0 0 0 1 0 3 0:=P rfl
lemma pO:M 1 6 3 0 6 0 0 1 0 5 0:=P rfl
lemma pP:M 2 11 1 0 6 0 8 1 0 0 3:=R rfl
lemma pQ:M 1 14 4 0 28 0 0 1 0 11 0:=P rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pS:M 1 26 4 0 52 0 0 1 0 25 0:=P rfl
lemma pU:M 2 51 1 0 36 0 28 1 0 0 4:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pV:M 1 51 3 0 108 0 13 1 0 0 5:=P rfl
abbrev d1:=c a7 a7
lemma pX:M 1 3 12 0 12 0 0 1 0 0 10:=P rfl
abbrev jO:=f pX (N (my 3 12 8))
abbrev jP:=j aA b7
abbrev d2:=h jP jP
abbrev jQ:=mz 6 7 2
abbrev jR:=l (O 0 a9 c9) (a jQ jQ)
abbrev jS:=mz 6 6 2
abbrev d3:=e aO bO
abbrev jT:=e aO (e aO d3)
abbrev jU:=B 1 (a jS jS) (e cR jT)
abbrev cE:=E 1 jU jU
lemma pZ:M 1 3 24 0 24 0 0 1 0 0 22:=P rfl
abbrev jV:=l aH hK
abbrev jW:=h jV jV
abbrev jX:=i jW jW
abbrev jY:=b h9 (e cK dQ)
abbrev jZ:=E 1 jY jY
abbrev j0:=E 2 jZ jZ
abbrev j1:=F 2 cE cE
lemma p1:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma p2:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
lemma p3:M 3 1 2 0 0 3 0 1 6 0 0:=Q rfl
lemma p4:M 3 1 2 0 0 3 0 1 6 1 0:=Q rfl
abbrev j2:=c bU bU
abbrev j3:=k aK aW
abbrev j4:=h j3 j3
abbrev j5:=X 3 0 0 aG (V aF)
abbrev j6:=j aG (b j5 j5)
abbrev j7:=h j6 j6
abbrev d4:=i j7 j7
abbrev j8:=e aQ aR
abbrev d5:=mz 3 15 1
abbrev j9:=b j8 (a d5 d5)
abbrev kA:=my 3 25 12
abbrev d6:=my 3 13 8
abbrev kB:=c d6 (b eT a6)
abbrev kC:=C 1 bM bM
abbrev d7:=D 4 bM (E 2 kC kC)
abbrev d8:=C 5 (h j9 j9) (C 5 (e kA (e kA (b c7 kB))) (A 5 (my 5 25 18) (B 5 gZ (b d7 (a (mz 5 8 5) (my 5 8 8))))))
abbrev d9:=my 11 25 10
abbrev kD:=mz 6 12 3
abbrev kE:=D 3 aI dJ
abbrev kF:=a (my 6 8 8) (mz 6 8 6)
abbrev kG:=mz 3 11 1
abbrev kH:=C 1 (my 3 25 15) (B 1 (a kG kG) (e (mr 2 14) (c cP eM)))
abbrev kI:=G 3 aV (A 3 bI b5)
abbrev kJ:=my 15 23 11
abbrev kK:=j aB gW
abbrev kL:=mz 5 5 5
abbrev eA:=b aL c5
abbrev kM:=h eA eA
abbrev kN:=my 10 12 2
abbrev kO:=b (O 3 aV g9) (c bL bL)
abbrev eB:=my 7 13 6
abbrev kP:=a eB (a eB eB)
abbrev kQ:=my 2 13 0
abbrev kR:=b bP (c kQ kQ)
abbrev kS:=j aA aJ
abbrev eC:=b aJ dL
abbrev kT:=b (j aM aF) eC
abbrev kU:=B 2 (k aT bX) fI
abbrev kV:=E 4 (k d1 d1) (C 2 kU kU)
abbrev kW:=mz 6 8 3
abbrev kX:=e d6 (e d6 kB)
abbrev kY:=c (l kE (a kW kW)) (c kX kX)
abbrev kZ:=C 3 kY kY
abbrev k0:=E 12 (A 13 (h (b kO (c b0 b0)) (b kP kP)) (E 8 (C 5 (h kR kR) (B 2 (B 3 (c kS kS) (G 3 aV kI)) (C 1 kT kT))) (A 4 kV kV))) (B 6 kZ kZ)
lemma r2:M 9 51 46 122 847 0 13 1 0 0 0:=I 96 (K 16 (K 8 (K 2 (g (g (d (d (g (d eL (d (g (f pN (N aC)) (N (U (V (U aD))))) (f pO (N (V i2))))) pP) (f pQ (N (V (my 4 14 7))))) (f pS (N (V (my 4 26 13))))) pU) (f pV (N (V (my 3 51 15))))) (J 1 (d (d (d (J 1 gP (N (U bR))) (N (V (U aH)))) (N (V bJ))) (N (V (k aW dQ)))) (N (V (k (b dT aR) d1))))) (J 4 (J 2 (d (J 2 jO (N (B 1 dY dY))) (N (b d2 d2))) (N (V (E 1 jR jR)))) (N (V (B 2 cE cE))))) (J 8 (J 8 (d (f pZ (N (my 3 24 16))) (N (b jX jX))) (N (F 4 j0 j0))) (N (V (F 4 j1 j1))))) (J 56 (K 20 (K 10 (K 5 (K 3 (J 1 (d (d (J 1 (f eN (f (g p1 p2) (d p3 p4))) (N (U (V (U (j bR cZ)))))) (N (U (V (ml 2 7 0 5 5 0))))) (N (U (V (U (O 0 aO (e aO jT))))))) (N (V (U (l (O 1 (Z 2 0 0 (U (V (U aD))) j2) (O 1 (l (a aC aC) aE) jJ)) (i j4 j4)))))) (N (V (U (B 3 d4 (l (i cM (c c0 c0)) (X 14 0 0 (mz 7 7 5) (V (O 0 aO (h d3 d3)))))))))) (N (V (U d8)))) (N (V (C 5 d8 d8)))) (N (V (A 15 (E 5 (a d9 (a d9 d9)) (E 2 (A 3 (my 6 25 18) (B 3 (a kD kD) (l kE kF))) (E 1 kH kH))) (F 5 (B 5 (A 5 (my 10 11 7) (i (D 5 (mz 3 10 2) (H 3 e0 kI)) (i b4 b4))) (a (i (i (G 5 aB d7) (a bQ bQ)) (e dH bS)) (i aX (e dH (h bS bS))))) (A 5 kJ (A 5 kJ (h (B 5 kK (B 5 (X 0 0 0 (V kL) kL) (H 5 aL d7))) (b (h eA (h kM kM)) (a kN kN)))))))))) (N (F 28 k0 k0)))
lemma qH:M 1 2 2 0 0 0 0 1 0 2 0:=P rfl
lemma qI:M 1 2 2 0 0 0 0 1 0 4 0:=P rfl
lemma qJ:M 1 2 4 0 4 0 0 1 0 6 0:=P rfl
abbrev k1:=b dU dU
abbrev k2:=a (my 5 9 5) (j aB (i a0 a0))
abbrev eD:=e a7 bP
abbrev k3:=a (mz 7 13 5) (e a7 (h eD eD))
abbrev k4:=b d4 d4
lemma r3:M 9 6 46 0 86 122 21 1 0 2 0:=f (g (g (g (g (d (g (f qH (N aC)) (N (U aK))) (d (g (f qI (N aC)) (N (U aK))) (f qJ (N bU)))) (N (V (U (j aC aL))))) (N (V (j (my 2 4 3) fO)))) (N (h (k aP (c a4 a4)) (a (mz 4 12 3) (my 4 12 9))))) (N (b k1 k1))) (N (U (b (b (c (h eC eC) (c k2 k2)) (a k3 k3)) (a k4 k4))))
lemma qP:M 2 4 1 0 0 1 2 1 0 0 2:=R rfl
lemma qQ:M 2 4 1 0 2 0 2 1 0 0 3:=R rfl
lemma qR:M 2 4 1 0 2 0 2 1 0 0 4:=R rfl
lemma qS:M 2 4 1 0 2 0 2 1 0 0 5:=R rfl
lemma qT:M 2 4 1 1 0 0 1 1 0 0 6:=R rfl
lemma qU:M 2 4 1 0 2 0 2 1 0 0 7:=R rfl
abbrev k5:=mz 6 8 1
abbrev k6:=my 3 6 1
abbrev k7:=mz 4 4 1
abbrev k8:=my 7 51 35
abbrev eE:=my 4 51 23
abbrev k9:=i b6 b6
abbrev lA:=b k9 k9
abbrev lB:=mz 4 9 1
abbrev lC:=l (O 0 aZ bF) (a lB lB)
abbrev lD:=e a7 eD
abbrev lE:=mz 4 8 1
abbrev lF:=b (e bM bK) (a lE lE)
lemma r4:M 9 51 6 6 176 0 129 1 0 0 2:=I 4 (J 1 (d (d (K 1 qP (K 1 qQ (K 1 qR (K 1 qS (g qT qU))))) (N (V (a k5 k5)))) (N (V (l (a k6 k6) (h cD cD))))) (N (V (b (l (j hG (a k7 k7)) (h a5 a5)) i9)))) (N (V (U (A 4 (a k8 k8) (D 4 eE (D 4 (a eE eE) (B 2 (B 2 (a lA lA) (C 1 lC lC)) (B 2 (a lD lD) (C 1 lF lF)))))))))
lemma r5:M 9 6 6 0 18 6 21 1 0 2 2:=(N (U (V dA)))
lemma qV:M 3 1 2 0 0 2 0 1 0 0 0:=Q rfl
lemma qW:M 3 1 2 0 0 2 0 1 0 1 0:=Q rfl
lemma qX:M 1 19 2 0 0 0 0 1 0 2 0:=P rfl
lemma qY:M 3 3 1 0 0 2 1 1 0 0 2:=R rfl
lemma qZ:M 3 3 1 0 0 2 1 1 0 0 3:=R rfl
lemma q0:M 3 3 1 0 0 2 1 1 0 0 4:=R rfl
lemma q1:M 1 3 2 0 2 0 0 1 0 0 5:=P rfl
lemma q2:M 3 3 1 0 0 2 1 1 0 0 7:=R rfl
abbrev eF:=mz 3 7 2
abbrev eG:=a eF eF
abbrev lG:=j cV (c cA dX)
lemma q4:M 1 21 8 0 21 5 0 1 0 21 0:=P rfl
lemma q9:M 1 42 2 0 30 0 25 1 0 0 8:=P rfl
abbrev lH:=k iS hZ
abbrev lI:=C 3 hO b9
abbrev lJ:=c (my 3 12 7) (l aP a6)
abbrev lK:=h lJ lJ
abbrev lL:=j aG (Z 3 0 0 (V (U aF)) (U (V (U aF))))
abbrev lM:=b (D 3 aS (D 3 aS cM)) (Z 4 0 0 (V (U lL)) (V (U lL)))
lemma rF:M 2 1 2 0 0 2 0 1 3 0 0:=Q rfl
lemma rG:M 2 1 2 0 0 2 0 1 3 1 0:=Q rfl
abbrev lN:=j aA c1
abbrev lO:=D 3 bA dJ
abbrev lP:=mz 6 10 3
abbrev eH:=a lP lP
abbrev a8:=B 3 (B 3 eH (l a3 kF)) (B 3 eH (l b5 (a (my 6 7 7) (mz 6 7 6))))
abbrev lQ:=B 2 (k (k aK bX) bY) (b iQ bY)
abbrev lR:=j aM b6
abbrev lS:=Z 5 0 5 iO (U (b (C 5 (mz 4 5 3) fJ) cT))
abbrev lT:=E 5 lS lS
lemma r6:M 9 42 22 98 111 0 10 1 0 0 0:=I 69 (K 15 (K 2 (J 6 (K 6 (d qV (d qW (f qX (N (V dF))))) (J 4 (J 2 (g (g qY (g qZ (g q0 (f q1 (N (V (U aH))))))) q2) (N (V (e (D 2 (my 2 7 4) (k cI j2)) (c eG eG))))) (N (V (E 2 lG lG))))) (I 6 q4 (N (V (E 6 (c (ml 2 21 0 20 1 1) (my 2 21 11)) (b (H 6 c8 (E 3 a3 a3)) (a (my 6 11 11) (mz 6 11 6)))))))) (I 2 q9 (N (V (U (B 1 lH lH)))))) (J 6 (J 6 (J 3 (f (d jO (N (U (my 2 12 8)))) (N (my 4 12 7))) (N (D 3 (e (my 2 12 9) (Z 2 0 0 aT (U aT))) kO))) (N (h (B 6 (e aS (c aN aN)) (F 3 lI lI)) lK))) (N (V (F 3 (h lM (a (my 5 12 9) (j aB kK))) (h lM lK)))))) (K 45 (K 18 (J 3 (J 3 (d (f (d rF rG) (f gR gS)) (N (V (U (j aI (h lN lN)))))) (N (V (U (l lO (i bC bC)))))) (N (V (U (B 3 eH (l lO d2)))))) (N (V (C 12 a8 (A 6 a8 a8))))) (N (V (D 39 a8 (D 33 a8 (D 27 a8 (A 20 (E 3 (E 2 lQ lQ) (B 2 (b (e bZ j8) bS) (D 2 (my 2 22 13) (b (B 1 lR lR) (a (mz 3 12 3) (my 3 12 12)))))) (B 10 lT lT))))))))
lemma rN:M 1 6 6 0 6 3 0 1 0 2 0:=P rfl
abbrev lU:=b aU aU
abbrev lV:=my 2 4 1
abbrev lW:=Z 2 0 0 (V (U (c bU bH))) (V (U (c lV lV)))
abbrev lX:=mz 4 18 1
abbrev lY:=e (k (k aU (c eF eG)) (b lU lU)) (a (my 4 22 6) (b lW (a lX lX)))
lemma r7:M 9 6 22 0 14 98 21 1 0 2 0:=f (g (f rN (N (mz 6 6 5))) (N (e e7 (a (mz 5 16 5) (my 5 16 16))))) (N (U (a lY lY)))
lemma rS:M 1 9 6 0 36 0 1 1 0 0 2:=P rfl
abbrev lZ:=O 0 b8 (c b8 a1)
abbrev l0:=b (e a9 c5) (a d5 (my 3 15 5))
abbrev eI:=my 5 9 6
abbrev l1:=e (a dZ dZ) (a eI (a eI eI))
abbrev l2:=j h4 a0
abbrev l3:=O 0 (O 1 (i aH aH) (a h3 lW)) (c l2 l2)
abbrev l4:=B 2 (a l1 l1) (A 2 (e bG (h bN bN)) (F 1 l3 l3))
lemma r8:M 9 42 6 6 146 0 102 1 0 0 2:=I 4 (J 2 (d (f rS (N (V (mz 6 9 2)))) (N (V (i lZ lZ)))) (N (V (E 1 l0 l0)))) (N (V (U (B 2 l4 l4))))


theorem initial0 : Masked.Aug Masked.firstMask 18 50 19 174 4 0 109 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rV

theorem side0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 19 0 11 174 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rW

theorem strip0 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 50 6 12 161 0 271 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rX

theorem tile0 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rY

theorem initial1 : Masked.Aug Masked.firstMask 18 77 25 186 308 0 277 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rZ

theorem side1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 18 6 25 0 29 186 42 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r0

theorem strip1 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 18 77 6 12 245 0 451 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r1

theorem tile1 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 18 6 6 0 18 12 42 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact rY

theorem initial2 : Masked.Aug Masked.firstMask 9 51 46 122 847 0 13 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r2

theorem side2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 46 0 86 122 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r3

theorem strip2 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 51 6 6 176 0 129 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r4

theorem tile2 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r5

theorem initial3 : Masked.Aug Masked.firstMask 9 42 22 98 111 0 10 := by
  have eq : region 1 0 0 0 = Masked.firstMask := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r6

theorem side3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) k) 9 6 22 0 14 98 21 := by
  have eq : region 1 0 2 0 = (fun i j k => Masked.firstMask i (2+j) k) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r7

theorem strip3 : Masked.Aug (fun i j k => Masked.firstMask i j (2+k)) 9 42 6 6 146 0 102 := by
  have eq : region 1 0 0 2 = (fun i j k => Masked.firstMask i j (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r8

theorem tile3 : Masked.Aug (fun i j k => Masked.firstMask i (2+j) (2+k)) 9 6 6 0 18 6 21 := by
  have eq : region 1 0 2 2 = (fun i j k => Masked.firstMask i (2+j) (2+k)) := by
    funext i j k
    simp [region]
  rw [←eq]
  exact r5

end CriticalTensor.GapTransfers.SeedsTen

/- # Closing the residue 5 modulo 11

The residue of the linear height selects a fixed set of four
tiles. Each branch checks its initial counts, both increments,
and the reattachment to the complete interpolation problem.
-/

namespace CriticalTensor.GapTransfers.CoreFive

open SeedsFive

private theorem branch0 (k : ℕ) : OddLinear (11*(4+4*k)+5) 11 5 (90+76*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial0 side0 strip0 tile0 (14+19*k) (17+19*k) (by omega)
  have start : OddHead 11 5 (90+76*k) 1 6 := by
    have cost : ((93+76*k)+11)*(93+76*k)+4*5 =
        2*((395+(14+19*k)*33+(17+19*k)*(91+(14+19*k)*8))+(36+(17+19*k)*2))+2*5*(93+76*k)+6 := by ring
    have fee : (((93+76*k)+11)*(93+76*k)+4*5-2*5*(93+76*k)-6)/2-(36+(17+19*k)*2)=(395+(14+19*k)*33+(17+19*k)*(91+(14+19*k)*8)) := by omega
    rw [show 37+(14+19*k)*4=(93+76*k) by omega,
        show 25+(17+19*k)*4=(93+76*k) by omega, ←fee,
        show (27+(14+19*k)*10-(17+19*k)*2)=6*(((93+76*k)-11-2*5)/2)+1-(1+1)*(42+38*k) by omega] at grown
    unfold OddHead
    dsimp only
    rw [show ((90+76*k)-6)/2=(42+38*k) by omega,
        show 5*6-2+1*(42+38*k)=(36+(17+19*k)*2) by omega,
        show (90+76*k)+3=(93+76*k) by omega,
        show (((93+76*k)-11-2*5)*6)/2=6*(((93+76*k)-11-2*5)/2) by omega]
    exact grown
  exact odd_peel_of_head (n:=(42+38*k)) (z:=(4+4*k)) (by decide) (by omega) (by omega) rfl
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) start

private theorem branch1 (k : ℕ) : OddLinear (11*(6+4*k)+5) 11 5 (128+76*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial1 side1 strip1 tile1 (26+19*k) (30+19*k) (by omega)
  have start : OddHead 11 5 (128+76*k) 1 6 := by
    have cost : ((131+76*k)+11)*(131+76*k)+4*5 =
        2*((64+(26+19*k)*5+(30+19*k)*(71+(26+19*k)*8))+(29+(30+19*k)*2))+2*5*(131+76*k)+6 := by ring
    have fee : (((131+76*k)+11)*(131+76*k)+4*5-2*5*(131+76*k)-6)/2-(29+(30+19*k)*2)=(64+(26+19*k)*5+(30+19*k)*(71+(26+19*k)*8)) := by omega
    rw [show 27+(26+19*k)*4=(131+76*k) by omega,
        show 11+(30+19*k)*4=(131+76*k) by omega, ←fee,
        show (9+(26+19*k)*10-(30+19*k)*2)=6*(((131+76*k)-11-2*5)/2)+1-(1+1)*(61+38*k) by omega] at grown
    unfold OddHead
    dsimp only
    rw [show ((128+76*k)-6)/2=(61+38*k) by omega,
        show 5*6-2+1*(61+38*k)=(29+(30+19*k)*2) by omega,
        show (128+76*k)+3=(131+76*k) by omega,
        show (((131+76*k)-11-2*5)*6)/2=6*(((131+76*k)-11-2*5)/2) by omega]
    exact grown
  exact odd_peel_of_head (n:=(61+38*k)) (z:=(6+4*k)) (by decide) (by omega) (by omega) rfl
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) start

private theorem branch2 (k : ℕ) : OddLinear (11*(3+6*k)+5) 11 5 (71+114*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial2 side2 strip2 tile2 (6+19*k) (9+19*k) (by omega)
  have start : OddHead 11 5 (71+114*k) 2 9 := by
    have cost : ((75+114*k)+11)*(74+114*k)+4*5 =
        2*((285+(6+19*k)*38+(9+19*k)*(136+(6+19*k)*18))+(51+(9+19*k)*6))+2*5*(75+114*k)+6 := by ring
    have fee : (((75+114*k)+11)*(74+114*k)+4*5-2*5*(75+114*k)-6)/2-(51+(9+19*k)*6)=(285+(6+19*k)*38+(9+19*k)*(136+(6+19*k)*18)) := by omega
    rw [show 39+(6+19*k)*6=(75+114*k) by omega,
        show 20+(9+19*k)*6=(74+114*k) by omega, ←fee,
        show (48+(6+19*k)*21-(9+19*k)*6)=9*(((75+114*k)-11-2*5)/2)+1-(2+2)*(31+57*k) by omega] at grown
    unfold OddHead
    dsimp only
    rw [show ((71+114*k)-9)/2=(31+57*k) by omega,
        show 5*9-2+2*(31+57*k)=(51+(9+19*k)*6) by omega,
        show (71+114*k)+3=(74+114*k) by omega, show (71+114*k)+2+2=(75+114*k) by omega,
        show (((75+114*k)-11-2*5)*9)/2=9*(((75+114*k)-11-2*5)/2) by omega]
    exact grown
  exact odd_peel_of_head (n:=(31+57*k)) (z:=(3+6*k)) (by decide) (by omega) (by omega) rfl
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) start

private theorem branch3 (k : ℕ) : OddLinear (11*(5+6*k)+5) 11 5 (109+114*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial3 side3 strip3 tile3 (14+19*k) (15+19*k) (by omega)
  have start : OddHead 11 5 (109+114*k) 2 9 := by
    have cost : ((113+114*k)+11)*(112+114*k)+4*5 =
        2*((257+(14+19*k)*44+(15+19*k)*(106+(14+19*k)*18))+(53+(15+19*k)*6))+2*5*(113+114*k)+6 := by ring
    have fee : (((113+114*k)+11)*(112+114*k)+4*5-2*5*(113+114*k)-6)/2-(53+(15+19*k)*6)=(257+(14+19*k)*44+(15+19*k)*(106+(14+19*k)*18)) := by omega
    rw [show 29+(14+19*k)*6=(113+114*k) by omega,
        show 22+(15+19*k)*6=(112+114*k) by omega, ←fee,
        show (11+(14+19*k)*21-(15+19*k)*6)=9*(((113+114*k)-11-2*5)/2)+1-(2+2)*(50+57*k) by omega] at grown
    unfold OddHead
    dsimp only
    rw [show ((109+114*k)-9)/2=(50+57*k) by omega,
        show 5*9-2+2*(50+57*k)=(53+(15+19*k)*6) by omega,
        show (109+114*k)+3=(112+114*k) by omega, show (109+114*k)+2+2=(113+114*k) by omega,
        show (((113+114*k)-11-2*5)*9)/2=9*(((113+114*k)-11-2*5)/2) by omega]
    exact grown
  exact odd_peel_of_head (n:=(50+57*k)) (z:=(5+6*k)) (by decide) (by omega) (by omega) rfl
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) start

private theorem branch4 (k : ℕ) : OddLinear (11*(7+6*k)+5) 11 5 (147+114*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial4 side4 strip4 tile4 (21+19*k) (23+19*k) (by omega)
  have start : OddHead 11 5 (147+114*k) 2 9 := by
    have cost : ((151+114*k)+11)*(150+114*k)+4*5 =
        2*((71+(21+19*k)*14+(23+19*k)*(94+(21+19*k)*18))+(43+(23+19*k)*6))+2*5*(151+114*k)+6 := by ring
    have fee : (((151+114*k)+11)*(150+114*k)+4*5-2*5*(151+114*k)-6)/2-(43+(23+19*k)*6)=(71+(21+19*k)*14+(23+19*k)*(94+(21+19*k)*18)) := by omega
    rw [show 25+(21+19*k)*6=(151+114*k) by omega,
        show 12+(23+19*k)*6=(150+114*k) by omega, ←fee,
        show (7+(21+19*k)*21-(23+19*k)*6)=9*(((151+114*k)-11-2*5)/2)+1-(2+2)*(69+57*k) by omega] at grown
    unfold OddHead
    dsimp only
    rw [show ((147+114*k)-9)/2=(69+57*k) by omega,
        show 5*9-2+2*(69+57*k)=(43+(23+19*k)*6) by omega,
        show (147+114*k)+3=(150+114*k) by omega, show (147+114*k)+2+2=(151+114*k) by omega,
        show (((151+114*k)-11-2*5)*9)/2=9*(((151+114*k)-11-2*5)/2) by omega]
    exact grown
  exact odd_peel_of_head (n:=(69+57*k)) (z:=(7+6*k)) (by decide) (by omega) (by omega) rfl
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) start

theorem all (l : ℕ) (hl : 3≤l) : OddLinear (11*l+5) 11 5 (19*l+14) := by
  by_cases c0 : l%4=0
  · let k := (l-4)/4
    have eq : l=4+4*k := by dsimp [k];omega
    have h := branch0 k
    rw [eq,show 19*(4+4*k)+14=90+76*k by omega]
    exact h
  by_cases c1 : l%4=2
  · let k := (l-6)/4
    have eq : l=6+4*k := by dsimp [k];omega
    have h := branch1 k
    rw [eq,show 19*(6+4*k)+14=128+76*k by omega]
    exact h
  by_cases c2 : l%6=3
  · let k := (l-3)/6
    have eq : l=3+6*k := by dsimp [k];omega
    have h := branch2 k
    rw [eq,show 19*(3+6*k)+14=71+114*k by omega]
    exact h
  by_cases c3 : l%6=5
  · let k := (l-5)/6
    have eq : l=5+6*k := by dsimp [k];omega
    have h := branch3 k
    rw [eq,show 19*(5+6*k)+14=109+114*k by omega]
    exact h
  by_cases c4 : l%6=1
  · let k := (l-7)/6
    have eq : l=7+6*k := by dsimp [k];omega
    have h := branch4 k
    rw [eq,show 19*(7+6*k)+14=147+114*k by omega]
    exact h
  omega

end CriticalTensor.GapTransfers.CoreFive

/- # Closing the residue 10 modulo 11

The residue of the linear height selects a fixed set of four
tiles. Each branch checks its initial counts, both increments,
and the reattachment to the complete interpolation problem.
-/

namespace CriticalTensor.GapTransfers.CoreTen

open SeedsTen

private theorem branch0 (k : ℕ) : OddLinear (11*(3+4*k)+10) 11 10 (166+156*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial0 side0 strip0 tile0 (6+13*k) (25+26*k) (by omega)
  have start : TenHead (86+78*k) (166+156*k) 10 4 2 18 := by
    have cost : ((86+78*k)+10)*(169+156*k)+4*10 =
        2*((4+(6+13*k)*11+(25+26*k)*(161+(6+13*k)*18))+(174+(25+26*k)*12))+2*10*(86+78*k)+6 := by ring
    have fee : (((86+78*k)+10)*(169+156*k)+4*10-2*10*(86+78*k)-6)/2-(174+(25+26*k)*12)=(4+(6+13*k)*11+(25+26*k)*(161+(6+13*k)*18)) := by omega
    rw [show 50+(6+13*k)*6=(86+78*k) by omega,
        show 19+(25+26*k)*6=(169+156*k) by omega, ←fee,
        show (109+(6+13*k)*42-(25+26*k)*12)=18*(((86+78*k)-10-2*10)/2)+1-(4+2)*(74+78*k) by omega] at grown
    unfold TenHead
    dsimp only
    rw [show ((166+156*k)-18)/2=(74+78*k) by omega,
        show 10*18-2+4*(74+78*k)=(174+(25+26*k)*12) by omega,
        show (166+156*k)+3=(169+156*k) by omega]
    exact grown
  have settings : (4=2 ∧ 2=1 ∧ (166+156*k)+3=2*((86+78*k)-2)+2) ∨
      (4=4 ∧ 2=2 ∧ (166+156*k)+3=2*((86+78*k)-2)+1) := by omega
  have pair : TenBlock (86+78*k) (166+156*k) 10 4 2 := by
    have result := ten_more (B:=(86+78*k)) (C:=(166+156*k)+3) (x:=10) (u:=4) (m:=2)
      (by omega) (by decide) (by omega) settings
    unfold TenBlock
    dsimp only
    rw [show 2*(((86+78*k)-10-20)/2)=(86+78*k)-10-20 by omega]
    exact result
  exact ten_peel_cases (n:=(74+78*k)) (z:=(3+4*k)) (by omega) rfl (by omega) settings
    (by omega) (by decide) (by omega) (by omega) pair start

private theorem branch1 (k : ℕ) : OddLinear (11*(5+4*k)+10) 11 10 (244+156*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial1 side1 strip1 tile1 (8+13*k) (37+26*k) (by omega)
  have start : TenHead (125+78*k) (244+156*k) 11 4 2 18 := by
    have cost : ((125+78*k)+11)*(247+156*k)+4*10 =
        2*((308+(8+13*k)*29+(37+26*k)*(245+(8+13*k)*18))+(186+(37+26*k)*12))+2*10*(125+78*k)+6 := by ring
    have fee : (((125+78*k)+11)*(247+156*k)+4*10-2*10*(125+78*k)-6)/2-(186+(37+26*k)*12)=(308+(8+13*k)*29+(37+26*k)*(245+(8+13*k)*18)) := by omega
    rw [show 77+(8+13*k)*6=(125+78*k) by omega,
        show 25+(37+26*k)*6=(247+156*k) by omega, ←fee,
        show (277+(8+13*k)*42-(37+26*k)*12)=18*(((125+78*k)-11-2*10)/2)+1-(4+2)*(113+78*k) by omega] at grown
    unfold TenHead
    dsimp only
    rw [show ((244+156*k)-18)/2=(113+78*k) by omega,
        show 10*18-2+4*(113+78*k)=(186+(37+26*k)*12) by omega,
        show (244+156*k)+3=(247+156*k) by omega]
    exact grown
  have settings : (4=2 ∧ 2=1 ∧ (244+156*k)+3=2*((125+78*k)-2)+2) ∨
      (4=4 ∧ 2=2 ∧ (244+156*k)+3=2*((125+78*k)-2)+1) := by omega
  have pair : TenBlock (125+78*k) (244+156*k) 11 4 2 := by
    have result := ten_more (B:=(125+78*k)) (C:=(244+156*k)+3) (x:=11) (u:=4) (m:=2)
      (by omega) (by decide) (by omega) settings
    unfold TenBlock
    dsimp only
    rw [show 2*(((125+78*k)-11-20)/2)=(125+78*k)-11-20 by omega]
    exact result
  exact ten_peel_cases (n:=(113+78*k)) (z:=(5+4*k)) (by omega) rfl (by omega) settings
    (by omega) (by decide) (by omega) (by omega) pair start

private theorem branch2 (k : ℕ) : OddLinear (11*(4+4*k)+10) 11 10 (205+156*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial2 side2 strip2 tile2 (9+13*k) (27+26*k) (by omega)
  have start : TenHead (105+78*k) (205+156*k) 11 2 1 9 := by
    have cost : ((105+78*k)+11)*(208+156*k)+4*10 =
        2*((847+(9+13*k)*86+(27+26*k)*(176+(9+13*k)*18))+(122+(27+26*k)*6))+2*10*(105+78*k)+6 := by ring
    have fee : (((105+78*k)+11)*(208+156*k)+4*10-2*10*(105+78*k)-6)/2-(122+(27+26*k)*6)=(847+(9+13*k)*86+(27+26*k)*(176+(9+13*k)*18)) := by omega
    rw [show 51+(9+13*k)*6=(105+78*k) by omega,
        show 46+(27+26*k)*6=(208+156*k) by omega, ←fee,
        show (13+(9+13*k)*21-(27+26*k)*6)=9*(((105+78*k)-11-2*10)/2)+1-(2+1)*(98+78*k) by omega] at grown
    unfold TenHead
    dsimp only
    rw [show ((205+156*k)-9)/2=(98+78*k) by omega,
        show 10*9-2+2*(98+78*k)=(122+(27+26*k)*6) by omega,
        show (205+156*k)+3=(208+156*k) by omega]
    exact grown
  have settings : (2=2 ∧ 1=1 ∧ (205+156*k)+3=2*((105+78*k)-2)+2) ∨
      (2=4 ∧ 1=2 ∧ (205+156*k)+3=2*((105+78*k)-2)+1) := by omega
  have pair : TenBlock (105+78*k) (205+156*k) 11 2 1 := by
    have result := ten_more (B:=(105+78*k)) (C:=(205+156*k)+3) (x:=11) (u:=2) (m:=1)
      (by omega) (by decide) (by omega) settings
    unfold TenBlock
    dsimp only
    rw [show 2*(((105+78*k)-11-20)/2)=(105+78*k)-11-20 by omega]
    exact result
  exact ten_peel_cases (n:=(98+78*k)) (z:=(4+4*k)) (by omega) rfl (by omega) settings
    (by omega) (by decide) (by omega) (by omega) pair start

private theorem branch3 (k : ℕ) : OddLinear (11*(6+4*k)+10) 11 10 (283+156*k) := by
  have grown := HeadGrowth.grow_masked (by decide) (by decide) (by decide)
    initial3 side3 strip3 tile3 (17+13*k) (44+26*k) (by omega)
  have start : TenHead (144+78*k) (283+156*k) 10 2 1 9 := by
    have cost : ((144+78*k)+10)*(286+156*k)+4*10 =
        2*((111+(17+13*k)*14+(44+26*k)*(146+(17+13*k)*18))+(98+(44+26*k)*6))+2*10*(144+78*k)+6 := by ring
    have fee : (((144+78*k)+10)*(286+156*k)+4*10-2*10*(144+78*k)-6)/2-(98+(44+26*k)*6)=(111+(17+13*k)*14+(44+26*k)*(146+(17+13*k)*18)) := by omega
    rw [show 42+(17+13*k)*6=(144+78*k) by omega,
        show 22+(44+26*k)*6=(286+156*k) by omega, ←fee,
        show (10+(17+13*k)*21-(44+26*k)*6)=9*(((144+78*k)-10-2*10)/2)+1-(2+1)*(137+78*k) by omega] at grown
    unfold TenHead
    dsimp only
    rw [show ((283+156*k)-9)/2=(137+78*k) by omega,
        show 10*9-2+2*(137+78*k)=(98+(44+26*k)*6) by omega,
        show (283+156*k)+3=(286+156*k) by omega]
    exact grown
  have settings : (2=2 ∧ 1=1 ∧ (283+156*k)+3=2*((144+78*k)-2)+2) ∨
      (2=4 ∧ 1=2 ∧ (283+156*k)+3=2*((144+78*k)-2)+1) := by omega
  have pair : TenBlock (144+78*k) (283+156*k) 10 2 1 := by
    have result := ten_more (B:=(144+78*k)) (C:=(283+156*k)+3) (x:=10) (u:=2) (m:=1)
      (by omega) (by decide) (by omega) settings
    unfold TenBlock
    dsimp only
    rw [show 2*(((144+78*k)-10-20)/2)=(144+78*k)-10-20 by omega]
    exact result
  exact ten_peel_cases (n:=(137+78*k)) (z:=(6+4*k)) (by omega) rfl (by omega) settings
    (by omega) (by decide) (by omega) (by omega) pair start

theorem all (l : ℕ) (hl : 3≤l) : OddLinear (11*l+10) 11 10 (39*l+49) := by
  by_cases c0 : l%4=3
  · let k := (l-3)/4
    have eq : l=3+4*k := by dsimp [k];omega
    have h := branch0 k
    rw [eq,show 39*(3+4*k)+49=166+156*k by omega]
    exact h
  by_cases c1 : l%4=1
  · let k := (l-5)/4
    have eq : l=5+4*k := by dsimp [k];omega
    have h := branch1 k
    rw [eq,show 39*(5+4*k)+49=244+156*k by omega]
    exact h
  by_cases c2 : l%4=0
  · let k := (l-4)/4
    have eq : l=4+4*k := by dsimp [k];omega
    have h := branch2 k
    rw [eq,show 39*(4+4*k)+49=205+156*k by omega]
    exact h
  by_cases c3 : l%4=2
  · let k := (l-6)/4
    have eq : l=6+4*k := by dsimp [k];omega
    have h := branch3 k
    rw [eq,show 39*(6+4*k)+49=283+156*k by omega]
    exact h
  omega

end CriticalTensor.GapTransfers.CoreTen

open CriticalTensor.GapTransfers in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3.H1 := by
  intro d y hd area a need
  apply (OddUnits.row_iff_seed (by omega : 26≤d) (by unfold OddUnits.Side; decide : OddUnits.Side 11) area).mpr
  by_cases hd3 : 33≤d
  · exact of_eleven_cores hd3 area CoreFive.all CoreTen.all
  exact need (by omega)
