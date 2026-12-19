import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

-- Credit: @mattdorman
/-! # Three slices with a difference of two in the long dimensions

For every b ≥ 4, the complex generic rank of 3 × b × (b+2) is the
dimension-count ceiling, equivalently floor((3b+3)/2). Even b uses a
mixed-point configuration with three points per middle block and one shared
point. Odd b follows by projecting the consecutive-side construction of
[PR 13485](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13485).
The parent supplies the trilinear duality and the generic-rank transfer from
[PR 3300](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3300).
The motivating prediction is [Friedland, Conjecture 5.1](https://arxiv.org/abs/0805.3777).
-/

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- A diagonal block with a regular coordinate part of length h and a base of length d. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/-- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor

/-- A tangent witness on the two width-h borders of a rectangular d-by-e base. -/
def RectBorder (a d e h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ,
    ∃ Y : Fin extra → (Fin h ⊕ Fin d) → ℂ, ∃ Z : Fin extra → (Fin h ⊕ Fin e) → ℂ,
    ∃ x : Fin base → Fin a → ℂ, ∃ y : Fin base → Fin d → ℂ, ∃ z : Fin base → Fin e → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin e) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ W : Fin extra → (Fin h ⊕ Fin e) → ℂ, ∃ v w : Fin base → Fin h → ℂ,
      ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

end CriticalTensor

namespace CriticalTensor.RectGrowth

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

end CriticalTensor.RectGrowth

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
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply cover_matrix _ (block p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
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
lemma grow_rect (a d e h base extra t : ℕ) (hb : Spans a d e base)
    (hr : RectBorder a d e h base extra) (hc : Cross a h extra) :
    Spans a (d+h*t) (e+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,d,e,h,base,extra⟩
  let G := Fin t
  let left : Fin (d+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (e+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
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

namespace CriticalTensor.ConsecutiveBase.Binary

def intBit (b : Bool) : ℤ := if b then 1 else 0
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma cast_intBit (b : Bool) : ((intBit b : ℤ) : ZMod 2) = fieldBit b := by cases b <;> rfl

lemma fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

lemma complex_surjectivity {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (hab : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

end CriticalTensor.ConsecutiveBase.Binary

namespace CriticalTensor.ConsecutiveBase

open Binary

private lemma lift_surj {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (A : Matrix I K ℤ)
    (h : Function.Surjective (A.map (Int.castRingHom (ZMod 2))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  obtain ⟨b,hb⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let B : Matrix K I ℤ := fun j i => (b j i).val
  have he : B.map (Int.castRingHom (ZMod 2)) = b := by
    ext i j
    change (((b i j).val : ℤ) : ZMod 2) = b i j
    simp
  apply complex_surjectivity A B
  rwa [he]

def fit (w i : ℕ) : Bool := w.testBit i && (w >>> (i+1) == 0)

private lemma off_bit {w i j : ℕ} (h : fit w i = true) (hj : i<j) : w.testBit j = false := by
  have he := congrArg (fun z : ℕ => z.testBit (j-(i+1))) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)
  simp only [Nat.testBit_shiftRight,Nat.zero_testBit] at he
  rwa [show i+1+(j-(i+1))=j by omega] at he

private abbrev R (d e a : ℕ) := Fin d × Fin e × Fin a
private abbrev C (d e a n : ℕ) := (Fin n × Fin d) ⊕ ((Fin n × Fin e) ⊕ (Fin n × Fin a))

def rowOrder (d e a : ℕ) : R d e a ≃ Fin (d*(e*a)) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def coordinate (data : Array ℕ) (t axis i : ℕ) := (data[t*3+axis]?.getD 0).testBit i

private def matrix {d e a n : ℕ} (data : Array ℕ) : Matrix (R d e a) (C d e a n) ℤ
  | (i,j,k),.inl (t,h) => if h=i then intBit (coordinate data t.val 1 j.val)*intBit (coordinate data t.val 2 k.val) else 0
  | (i,j,k),.inr (.inl (t,h)) => if h=j then intBit (coordinate data t.val 0 i.val)*intBit (coordinate data t.val 2 k.val) else 0
  | (i,j,k),.inr (.inr (t,h)) => if h=k then intBit (coordinate data t.val 0 i.val)*intBit (coordinate data t.val 1 j.val) else 0

private def index {d e a n : ℕ} : C d e a n → ℕ
  | .inl (t,h) => t.val*d+h.val
  | .inr (.inl (t,h)) => n*d+t.val*e+h.val
  | .inr (.inr (t,h)) => n*(d+e)+t.val*a+h.val

private lemma spans_of_rank {d e a n : ℕ} (data : Array ℕ)
    (h : Function.Surjective ((matrix (d:=d) (e:=e) (a:=a) (n:=n) data).map (Int.castRingHom ℂ)).mulVec) :
    CriticalTensor.Spans a d e n := by
  let x (t : Fin n) (i : Fin a) : ℂ := (intBit (coordinate data t.val 2 i.val) : ℤ)
  let y (t : Fin n) (j : Fin d) : ℂ := (intBit (coordinate data t.val 0 j.val) : ℤ)
  let z (t : Fin n) (k : Fin e) : ℂ := (intBit (coordinate data t.val 1 k.val) : ℤ)
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨v,hv⟩ := h (fun r => T r.2.2 r.1 r.2.1)
  refine ⟨fun t i => v (.inr (.inr (t,i))),fun t j => v (.inl (t,j)),fun t k => v (.inr (.inl (t,k))),?_⟩
  intro i j k
  refine (congrFun hv (j,k,i)).symm.trans ?_
  change (∑ p : C d e a n, ((matrix data (j,k,i) p : ℤ) : ℂ)*v p) = _
  simp [matrix,x,y,z,Fintype.sum_sum_type,Fintype.sum_prod_type,apply_ite,ite_mul,
    Finset.sum_ite_eq']
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private def addTerm (x y : Bool) (b z : ℕ) := if x && y then b ^^^ z else z

private lemma bit_addTerm (x y : Bool) (b z j : ℕ) :
    fieldBit ((addTerm x y b z).testBit j) = ((intBit x * intBit y : ℤ) : ZMod 2)*
      fieldBit (b.testBit j) + fieldBit (z.testBit j) := by
  cases x <;> cases y <;> simp [addTerm,intBit,Nat.testBit_xor,fieldBit_xor]

private def sweep (f : ℕ → ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => z
  | t+1 => f t (sweep f z t)

private def family (n : ℕ) (x y : ℕ → Bool) (b : ℕ → ℕ) (z : ℕ) :=
  sweep (fun t => addTerm (x t) (y t) (b t)) z n

private lemma bit_family (n : ℕ) (x y : ℕ → Bool) (b : ℕ → ℕ) (z j : ℕ) :
    fieldBit ((family n x y b z).testBit j) =
      (∑ t : Fin n, ((intBit (x t.val)*intBit (y t.val) : ℤ) : ZMod 2)*fieldBit ((b t.val).testBit j)) +
        fieldBit (z.testBit j) := by
  induction n with
  | zero => simp [family,sweep]
  | succ n ih =>
    change fieldBit ((addTerm (x n) (y n) (b n) (family n x y b z)).testBit j)=_
    rw [bit_addTerm,ih,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    abel

/-- Multiply one geometric row by all proposed triangular columns in parallel. -/
def rowProduct (d e a n : ℕ) (data : Array ℕ) (b : ℕ → ℕ) (i j k : ℕ) :=
  let u := family n (fun t => coordinate data t 1 j) (fun t => coordinate data t 2 k) (fun t => b (t*d+i)) 0
  let v := family n (fun t => coordinate data t 0 i) (fun t => coordinate data t 2 k) (fun t => b (n*d+t*e+j)) u
  family n (fun t => coordinate data t 0 i) (fun t => coordinate data t 1 j) (fun t => b (n*(d+e)+t*a+k)) v

private lemma row_product_entry {d e a : ℕ} (n : ℕ) (data : Array ℕ) (b : ℕ → ℕ)
    (i : Fin d) (j : Fin e) (k : Fin a) (h : ℕ) :
    fieldBit ((rowProduct d e a n data b i.val j.val k.val).testBit h) =
      ∑ t : C d e a n, ((matrix data (i,j,k) t : ℤ) : ZMod 2)*fieldBit ((b (index t)).testBit h) := by
  unfold rowProduct
  rw [bit_family,bit_family,bit_family]
  have hz : fieldBit ((0 : ℕ).testBit h) = 0 := by simp [fieldBit]
  rw [hz,add_zero]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,matrix,index,apply_ite,ite_mul]
  abel

lemma checked {d e a n : ℕ} (data : Array ℕ) (b : ℕ → ℕ)
    (h : ∀ q : Fin (d*(e*a)), let p := (rowOrder d e a).symm q
      fit (rowProduct d e a n data b p.1.val p.2.1.val p.2.2.val) q.val = true) :
    CriticalTensor.Spans a d e n := by
  let E := rowOrder d e a
  let M : Matrix (Fin (d*(e*a))) (C d e a n) ℤ := fun q t => matrix data (E.symm q) t
  let N := M.map (Int.castRingHom (ZMod 2))
  let B : Matrix (C d e a n) (Fin (d*(e*a))) (ZMod 2) := fun t q => fieldBit ((b (index t)).testBit q.val)
  let L := N*B
  let row (i : Fin (d*(e*a))) := rowProduct d e a n data b (E.symm i).1.val (E.symm i).2.1.val (E.symm i).2.2.val
  have read (i j : Fin (d*(e*a))) : L i j = fieldBit ((row i).testBit j.val) :=
    (row_product_entry n data b (E.symm i).1 (E.symm i).2.1 (E.symm i).2.2 j.val).symm
  have ht : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have hb : (row i).testBit j.val=false := off_bit (h i) hij
    rw [read,hb]
    rfl
  have hd : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hb : (row i).testBit i.val=true := (Bool.and_eq_true_iff.mp (h i)).1
    rw [read,hb]
    exact one_ne_zero
  have hl : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hn : Function.Surjective N.mulVec := by
    intro y
    obtain ⟨z,hz⟩ := hl y
    exact ⟨B.mulVec z,(Matrix.mulVec_mulVec _ _ _).trans hz⟩
  have hs := lift_surj M hn
  apply spans_of_rank data
  intro y
  obtain ⟨z,hz⟩ := hs (y ∘ E.symm)
  refine ⟨z,?_⟩
  funext i
  have h' := congrFun hz (E i)
  change (∑ t, ((M (E i) t : ℤ) : ℂ)*z t) = y (E.symm (E i)) at h'
  change (∑ t, ((matrix data i t : ℤ) : ℂ)*z t)=y i
  simpa only [M,Equiv.symm_apply_apply] using h'

end CriticalTensor.ConsecutiveBase

namespace CriticalTensor.ConsecutiveBase

private def three34Points : Array ℕ := #[
  0x1, 0x1, 0x1, 0x2, 0x2, 0x2, 0x4, 0x4, 0x4,
  0x6, 0x8, 0x5, 0x5, 0x1, 0x7]

private def three34Multiplier : Array ℕ := #[
  0x5, 0x5000, 0x5000000, 0x30, 0x10000, 0x10000000,
  0x100, 0x100000, 0x100000000, 0x800, 0xa00000, 0x200000000,
  0x4, 0x4004000, 0x0, 0x0, 0x28, 0xc0,
  0xe00, 0x4006000, 0x0, 0x80000, 0x400400000, 0x0,
  0x20000000, 0x0, 0x800000000, 0x4000000, 0x8000000, 0x40000,
  0x0, 0x0, 0x20, 0x80, 0x400, 0x0,
  0x2000006, 0x0, 0x8008000, 0x0, 0x8020000, 0x40000000,
  0x80000000, 0x0, 0x800000, 0x400000000, 0x0, 0x0,
  0x2000000, 0x0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem three34 : CriticalTensor.Spans 3 3 4 5 := by
  apply checked three34Points (fun j => three34Multiplier[j]?.getD 0)
  decide +kernel

end CriticalTensor.ConsecutiveBase

namespace CriticalTensor.ConsecutiveBase

private def three45Points : Array ℕ := #[
  0x1, 0x1, 0x1, 0x2, 0x2, 0x2, 0x4, 0x4, 0x4,
  0x8, 0x8, 0x3, 0x3, 0x10, 0x5, 0xc, 0x1f, 0x6]

private def three45Multiplier : Array ℕ := #[
  0x4020001, 0x4028000, 0x240000000, 0xc00e00000000000, 0x90, 0x0,
  0x4800400000000, 0xc06000000000000, 0x200100, 0x4800000, 0x0, 0xc20000000000000,
  0x400, 0x1000000, 0x8000000000, 0xc80000000000000, 0x4000, 0x20000000,
  0x40000000000, 0x800000000000000, 0x80, 0x4000000, 0xc00800000000000, 0x0,
  0x0, 0xa8, 0x200040, 0xe00, 0x28005000, 0x4010000,
  0x4080000, 0x4400000, 0x6000000, 0x10000000, 0xc00000100000000, 0xc04800800000000,
  0x10804000000000, 0xc00020000000000, 0xc00100000000000, 0xc00c00000000000, 0x1000000000000, 0x8000000000000,
  0x0, 0xa00000000000000, 0x4020000, 0xa0, 0x200000, 0x800,
  0x0, 0x800080000000, 0x4000000000000, 0xc10000000000000, 0x810000000000, 0x880000000000,
  0x0, 0x82, 0x4020084, 0x40000, 0x0, 0x4100000,
  0x1000000000, 0xc10802000000000, 0x0, 0xcc0000000000000, 0x0, 0x100000000000000,
  0x28000000, 0x2000, 0x0, 0x200000000, 0xc00000000000000, 0x0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem three45 : CriticalTensor.Spans 3 4 5 6 := by
  apply checked three45Points (fun j => three45Multiplier[j]?.getD 0)
  decide +kernel

end CriticalTensor.ConsecutiveBase

namespace CriticalTensor.ConsecutiveBorder.Binary

export CriticalTensor.ConsecutiveBase.Binary (intBit fieldBit cast_intBit fieldBit_xor complex_surjectivity)

/-- XOR of the columns whose index occurs in the mask. -/
def xorColumns (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => xorColumns cols mask m ^^^ (if mask.testBit m then cols m else 0)

lemma xorColumns_entry (cols : ℕ → ℕ) (mask row m : ℕ) :
    fieldBit ((xorColumns cols mask m).testBit row) =
      ∑ j ∈ Finset.range m, fieldBit ((cols j).testBit row) * fieldBit (mask.testBit j) := by
  induction m with
  | zero => simp [xorColumns, fieldBit]
  | succ m ih =>
    rw [xorColumns, Nat.testBit_xor, fieldBit_xor, ih, Finset.sum_range_succ]
    cases mask.testBit m <;> simp [fieldBit]

lemma surjective_of_certificate {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = intBit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ := fun j i => intBit ((masks i.val).testBit j.val)
  apply complex_surjectivity A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) * fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) * ((intBit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_intBit, cast_intBit]
    _ = ∑ k ∈ Finset.range m, fieldBit ((cols k).testBit i.val) * fieldBit ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k)) m
    _ = fieldBit ((xorColumns cols (masks j.val) m).testBit i.val) := (xorColumns_entry _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j; simp [fieldBit]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, fieldBit]

end CriticalTensor.ConsecutiveBorder.Binary

namespace CriticalTensor.ConsecutiveBorder

abbrev Side (d : ℕ) := Fin 2 ⊕ Fin d
abbrev Rows (a d e : ℕ) := (Fin 2 × Side e × Fin a) ⊕ (Fin d × Fin 2 × Fin a)
abbrev Cols (a d e r : ℕ) := (Fin a × (Side d ⊕ (Side e ⊕ Fin a))) ⊕ (Fin r × (Fin 2 ⊕ Fin 2))

def coords {a d e : ℕ} : Rows a d e → Side d × Side e × Fin a
  | .inl (j,k,i) => (.inl j,k,i)
  | .inr (j,k,i) => (.inr j,.inl k,i)

def matrix {a d e r : ℕ} {K : Type} [CommSemiring K]
    (X : Fin a → Fin a → K) (Y : Fin a → Side d → K) (Z : Fin a → Side e → K)
    (x : Fin r → Fin a → K) (y : Fin r → Fin d → K) (z : Fin r → Fin e → K) :
    Matrix (Rows a d e) (Cols a d e r) K := fun row col =>
  let (j,k,i) := coords row
  match col with
  | .inl (t,.inl h) => if h=j then X t i * Z t k else 0
  | .inl (t,.inr (.inl h)) => if h=k then X t i * Y t j else 0
  | .inl (t,.inr (.inr h)) => if h=i then Y t j * Z t k else 0
  | .inr (t,.inl h) => if Sum.inl h=j then x t i * k.elim (fun _ => 0) (z t) else 0
  | .inr (t,.inr h) => if Sum.inl h=k then x t i * j.elim (fun _ => 0) (y t) else 0

lemma cast_matrix {a d e r : ℕ} (X : Fin a → Fin a → ℤ) (Y : Fin a → Side d → ℤ)
    (Z : Fin a → Side e → ℤ) (x : Fin r → Fin a → ℤ) (y : Fin r → Fin d → ℤ) (z : Fin r → Fin e → ℤ) :
    (matrix X Y Z x y z).map (Int.castRingHom ℂ) = matrix (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
      (fun t k => (Z t k : ℂ)) (fun t i => (x t i : ℂ)) (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ)) := by
  have ec (P : Prop) [Decidable P] (v : ℤ) (w : ℂ) (hv : (v : ℂ)=w) :
      ((if P then v else 0 : ℤ) : ℂ) = (if P then w else 0) := by by_cases hp : P <;> simp [hp,hv]
  ext row col
  change ((matrix X Y Z x y z row col : ℤ) : ℂ) = _
  rcases row with ⟨j,k|k,i⟩|⟨j,k,i⟩ <;> rcases col with ⟨t,v|v|v⟩|⟨t,v|v⟩ <;>
    simp only [matrix,coords,Sum.elim_inl,Sum.elim_inr]
  all_goals apply ec
  all_goals simp

lemma from_rank {a d e r : ℕ} (X : Fin a → Fin a → ℤ) (Y : Fin a → Side d → ℤ)
    (Z : Fin a → Side e → ℤ) (x : Fin r → Fin a → ℤ) (y : Fin r → Fin d → ℤ) (z : Fin r → Fin e → ℤ)
    (hs : Function.Surjective ((matrix X Y Z x y z).map (Int.castRingHom ℂ)).mulVec) : RectBorder a d e 2 r a := by
  classical
  rw [cast_matrix] at hs
  refine ⟨fun t i => X t i,fun t j => Y t j,fun t k => Z t k,fun t i => x t i,fun t j => y t j,fun t k => z t k,?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs fun row => T (coords row).2.2 (coords row).1 (coords row).2.1
  refine ⟨fun t i => v (.inl (t,.inr (.inr i))),fun t j => v (.inl (t,.inl j)),
    fun t k => v (.inl (t,.inr (.inl k))),fun t h => v (.inr (t,.inl h)),fun t h => v (.inr (t,.inr h)),?_⟩
  intro i j k hij
  obtain ⟨u,hu⟩ : ∃ u : Rows a d e,coords u=(j,k,i) := by
    rcases j with j|j
    · exact ⟨.inl (j,k,i),rfl⟩
    · rcases k with k|k
      · exact ⟨.inr (j,k,i),rfl⟩
      · simp at hij
  have hh := (congrFun hv u).symm
  simp only [hu] at hh
  rw [hh]
  change (∑ q : Cols a d e r, matrix (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
    (fun t k => (Z t k : ℂ)) (fun t i => (x t i : ℂ)) (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ))
    u q*v q) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    rcases j with j|j <;> rcases k with k|k <;>
      simp [matrix,hu,ite_mul,Fintype.sum_sum_type,Finset.sum_ite_eq'] <;> ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases j with j|j <;> rcases k with k|k <;> simp [matrix,hu,ite_mul,Finset.sum_ite_eq'] <;> ring

def prodFin {I J : Type} {n k : ℕ} (ei : I ≃ Fin n) (ej : J ≃ Fin k) : I × J ≃ Fin (n*k) :=
  (ei.prodCongr ej).trans finProdFinEquiv

def sumFin {I J : Type} {n k : ℕ} (ei : I ≃ Fin n) (ej : J ≃ Fin k) : I ⊕ J ≃ Fin (n+k) :=
  (Equiv.sumCongr ei ej).trans finSumFinEquiv

def rows (a d e : ℕ) : Rows a d e ≃ Fin (2*((2+e)*a)+d*(2*a)) :=
  sumFin (prodFin (Equiv.refl _) (prodFin finSumFinEquiv (Equiv.refl _))) (prodFin (Equiv.refl _) finProdFinEquiv)

def cols (a d e r : ℕ) : Cols a d e r ≃ Fin (a*((2+d)+((2+e)+a))+r*(2+2)) :=
  sumFin (prodFin (Equiv.refl _) (sumFin finSumFinEquiv (sumFin finSumFinEquiv (Equiv.refl _))))
    (prodFin (Equiv.refl _) finSumFinEquiv)

def flags {n m : ℕ} (a : Array ℕ) (t : Fin n) (u : Fin m) : ℤ := Binary.intBit ((a[t.val]?.getD 0).testBit u.val)

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.ConsecutiveBorder

open Binary

lemma rank_of_binary {I J : Type} [Fintype J] [DecidableEq J] {n k : ℕ} (M : Matrix I J ℤ)
    (er : I ≃ Fin n) (ec : J ≃ Fin k) (cols masks : ℕ → ℕ)
    (he : ∀ (i : Fin n) (j : Fin k), M (er.symm i) (ec.symm j) = intBit ((cols j.val).testBit i.val))
    (hc : ∀ i : Fin n, xorColumns cols (masks i.val) k=2^i.val) :
    Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  let N := M.submatrix er.symm ec.symm
  have hs := surjective_of_certificate N cols masks he hc
  have hm : M.map (Int.castRingHom ℂ) = (N.map (Int.castRingHom ℂ)).submatrix er ec := by
    ext i j
    simp [N,Matrix.submatrix,Matrix.map_apply]
  rw [hm]
  intro T
  obtain ⟨v,hv⟩ := hs (T ∘ er.symm)
  refine ⟨v ∘ ec,?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  have hec : (v ∘ ec) ∘ ec.symm=v := by ext; simp
  rw [hec,hv]
  ext
  simp

def window (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => window f start n && f (start+n)

def Before (f : ℕ → Bool) (b : ℕ) := ∀ i < b, f i = true

lemma before_zero (f : ℕ → Bool) : Before f 0 := fun _ h => by omega

lemma extend {f : ℕ → Bool} {b n : ℕ} (earlier : Before f b) (h : window f b n = true) :
    Before f (b+n) := by
  induction n with
  | zero => simpa using earlier
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    by_cases h' : i < b+n
    · exact ih h₁ i h'
    · have he : i=b+n := by omega
      exact he ▸ h₂

structure RowWindow (f : ℕ → Bool) (n : ℕ) : Type where
  verified : Before f n

def start (f : ℕ → Bool) : RowWindow f 0 := ⟨before_zero f⟩

def nextWindow {f : ℕ → Bool} {b : ℕ} (prev : RowWindow f b) (n : ℕ)
    (h : window f b n = true) : RowWindow f (b+n) := ⟨extend prev.verified h⟩

def directCheck {I J : Type} {n k : ℕ} [NeZero n] (M : Matrix I J ℤ) (er : I ≃ Fin n)
    (ec : J ≃ Fin k) (a b : ℕ → ℕ) (i : ℕ) : Bool :=
  (List.finRange k).all (fun j => M (er.symm (Fin.ofNat n i)) (ec.symm j) == intBit ((a j.val).testBit i)) &&
    (xorColumns a (b i) k == 2^i)

lemma checked {I J : Type} [Fintype J] [DecidableEq J] {n k : ℕ} [NeZero n]
    (M : Matrix I J ℤ) (er : I ≃ Fin n) (ec : J ≃ Fin k) (a b : ℕ → ℕ)
    (h : Before (directCheck M er ec a b) n) : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary M er ec a b
  · intro i j
    have hv := (Bool.and_eq_true_iff.mp (h i.val i.isLt)).1
    have hj := List.all_eq_true.mp hv j (List.mem_finRange _)
    have he : Fin.ofNat n i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [beq_iff_eq,he] using hj
  · intro i
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i.val i.isLt)).2

end CriticalTensor.ConsecutiveBorder


namespace CriticalTensor.ConsecutiveBorder

/-- Each stored word contains eight fixed-width natural numbers. -/
def packedEntry (t : Array ℕ) (width i : ℕ) : ℕ := (t[i/8]?.getD 0 >>> (width*(i%8))) % 2^width

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.ConsecutiveBorder
namespace Case33

def X (t : Fin 3) (i : Fin 3) : ℤ := flags #[1,2,4] t i
def Y (t : Fin 3) (i : Side 3) : ℤ := flags #[11,2,9] t (finSumFinEquiv i)
def Z (t : Fin 3) (i : Side 4) : ℤ := flags #[46,25,19] t (finSumFinEquiv i)
def x (t : Fin 5) (i : Fin 3) : ℤ := flags #[6,5,6,7,5] t i
def y (t : Fin 5) (i : Fin 3) : ℤ := flags #[6,3,5,2,7] t i
def z (t : Fin 5) (i : Fin 4) : ℤ := flags #[12,3,8,11,15] t i

private def M := matrix X Y Z x y z

private def columns := packedEntry #[
    0x40001000200000200008001000001000048000000000000008000000000000008000000000000008248000000000000008248,
    0x2402000000000000002402020020920824800400412410490008008248209200000200008000000001000040000000008000200,
    0x2000000000000010000000000000080000000000000400000000000002000002000000000000002000000000000002000000000,
    0x24000000000000024000000000000004024000000000000004024000004804000000000090080000000001201000000000400000000,
    0x9000000040240000000020000000000000100000000000000800000000000004000800000000020004000000000124000000000000,
    0xb40000000000000000b40c30000000000006180000000000000036000000000000000036000024000000100900480000002012,
    0x38fc0000000000000038fc0c00c00000000006006000000000000030000000000000000030000028a00000000000145000000000,
    0xa28a0000000000514500000000000002db4000000000000002db400380000000000001c0000000000] 54
private def preimages := packedEntry #[
    0x10050005c940000888080026002e280084016001800422cad041811611d3022300600180072a0021003000600100333151a4448472e50210df90040019,
    0x22200000180072c0000006900000000010101a40000000488c046906001cb00000040000000000c8c140011251cb0223026009800b88000000800000000,
    0x230110040086000000000001000000223006001800608000c8442148a180000000000020000040000de900000290000010000000000004004000000000,
    0x1220000488c046906003cb00230110a40086000000000004000000223026009800f88008005c290020000000000000800000088808002600262,
    0x120001001c006001c00000000000400021011001c004001c00200000040000000000000010000000222000001800000008080000488000,
    0x8008400600180042202100180060018000000000000002200210010006001000000000000800021021001000400108000400600180072220300180060014,
    0x800800000000004220220000000001800000000000000420020001000000100000000000100003003000100000010] 62
private def test := directCheck M (rows 3 3 4) (cols 3 3 4 5) columns preimages

private def w5 : RowWindow test 5 := nextWindow (start test) 5 (by decide +kernel)
private def w10 : RowWindow test 10 := nextWindow w5 5 (by decide +kernel)
private def w15 : RowWindow test 15 := nextWindow w10 5 (by decide +kernel)
private def w20 : RowWindow test 20 := nextWindow w15 5 (by decide +kernel)
private def w25 : RowWindow test 25 := nextWindow w20 5 (by decide +kernel)
private def w30 : RowWindow test 30 := nextWindow w25 5 (by decide +kernel)
private def w35 : RowWindow test 35 := nextWindow w30 5 (by decide +kernel)
private def w40 : RowWindow test 40 := nextWindow w35 5 (by decide +kernel)
private def w45 : RowWindow test 45 := nextWindow w40 5 (by decide +kernel)
private def w50 : RowWindow test 50 := nextWindow w45 5 (by decide +kernel)
private def w54 : RowWindow test 54 := nextWindow w50 4 (by decide +kernel)

lemma spans : RectBorder 3 3 4 2 5 3 :=
  from_rank X Y Z x y z (checked M (rows 3 3 4) (cols 3 3 4 5) columns preimages w54.verified)

end Case33

lemma border_3_3 : RectBorder 3 3 4 2 5 3 := Case33.spans

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.ConsecutiveBorder
namespace Case34

def X (t : Fin 3) (i : Fin 3) : ℤ := flags #[1,2,4] t i
def Y (t : Fin 3) (i : Side 4) : ℤ := flags #[63,13,30] t (finSumFinEquiv i)
def Z (t : Fin 3) (i : Side 5) : ℤ := flags #[49,14,95] t (finSumFinEquiv i)
def x (t : Fin 6) (i : Fin 3) : ℤ := flags #[5,5,7,6,7,6] t i
def y (t : Fin 6) (i : Fin 4) : ℤ := flags #[3,14,15,7,5,12] t i
def z (t : Fin 6) (i : Fin 5) : ℤ := flags #[19,9,23,28,10,27] t i

private def M := matrix X Y Z x y z

private def columns := packedEntry #[
    0x208208000040000201041040000200001040000000000000000040000000000000000040000000000000000040000000000000000048008000000000000000009001,
    0x104104120020900102082082400412002041041048008240040000008000040000000000040000200000000000200001000000000001000008000000000008000040,
    0x410000000000400002080000000002400000000000000000400000000000000000400000000000000000400000000000000000002480000000000000000000490,
    0x820000000024800010400000000490000208000000009200000000000080000000000000000400000000000000002000000000000000010000000000000000080,
    0x20820000100000000104100000800000900000000000000000900000000000000000900000000000000000900000000000000000824920000000000000000104924,
    0x24924824920000000492490492400000009249209248000000000020000000000000000100000000000000000800000000000000004000000000000000020000000,
    0xa28a00000000000005145000000000000000000140a00000000000000000028140000a28000000000000005140000000000000000a05a00000000000000000140b40,
    0x30c30000000000000186180000000000000000db00000000000000000001b6000e38e380000000000071c71c0000000000000000e3fe000000000000000001c7fc0,
    0xc30000000000000006180000000000000000000d86c000000000000000001b0d800380380000000000001c01c00000000000000001c7000000000000000000038e00] 66
private def preimages := packedEntry #[
    0x10000001900b221bfb114819e9080040c6d18a1800c0000000000008c000091801c0c6db12c800c10100704d3848d130c40040400000040003099919324de39b504e0,
    0x19009228bfb11484e18090000c619c2c80000000000000040000008091010c6188a1800080803301bf802c967f0000000000018d00008880a22dde2038019e1000330dde188d167f,
    0x8000005c001c0000609303048f84d1c40099919324de39b5049c90800308bf98a1930000000000001000000091801208bf912c930010000304de188d1300000000000008000000,
    0xf3f333402c15ff47008880a22dde2038039e0000000100000000001333330cde198d07001900b221bfb114809e0080000080001c0000e0c0004cf20c7040001188180c61b1208080,
    0x91801208bf912c83000000000800000000006073034f4d84d3c40019009228bfb114809e000000040000000000c0e0004bf20c7240008091010c6188a18400000000020000000000,
    0x8000440034003000340000000000000400008008c40034000c0034800044003000300034c4444400300030001c00000000000000000400000007de00000000a0b3030f6188a18400,
    0x40c404001c001c00300000000000000000108000400038003000380000000000000800008008c80038000c003880004000300030003884404000300030002c000000000000000008,
    0x88808c000c0038000c808004002c002c000c80c404002c002c0030000000000000000020008004000c001c000c000000000000100000088884000c0034000c008004001c001c000c,
    0x808004000c002c000c000000000000200000] 72
private def test := directCheck M (rows 3 4 5) (cols 3 4 5 6) columns preimages

private def w5 : RowWindow test 5 := nextWindow (start test) 5 (by decide +kernel)
private def w10 : RowWindow test 10 := nextWindow w5 5 (by decide +kernel)
private def w15 : RowWindow test 15 := nextWindow w10 5 (by decide +kernel)
private def w20 : RowWindow test 20 := nextWindow w15 5 (by decide +kernel)
private def w25 : RowWindow test 25 := nextWindow w20 5 (by decide +kernel)
private def w30 : RowWindow test 30 := nextWindow w25 5 (by decide +kernel)
private def w35 : RowWindow test 35 := nextWindow w30 5 (by decide +kernel)
private def w40 : RowWindow test 40 := nextWindow w35 5 (by decide +kernel)
private def w45 : RowWindow test 45 := nextWindow w40 5 (by decide +kernel)
private def w50 : RowWindow test 50 := nextWindow w45 5 (by decide +kernel)
private def w55 : RowWindow test 55 := nextWindow w50 5 (by decide +kernel)
private def w60 : RowWindow test 60 := nextWindow w55 5 (by decide +kernel)
private def w65 : RowWindow test 65 := nextWindow w60 5 (by decide +kernel)
private def w66 : RowWindow test 66 := nextWindow w65 1 (by decide +kernel)

lemma spans : RectBorder 3 4 5 2 6 3 :=
  from_rank X Y Z x y z (checked M (rows 3 4 5) (cols 3 4 5 6) columns preimages w66.verified)

end Case34

lemma border_3_4 : RectBorder 3 4 5 2 6 3 := Case34.spans

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.ConsecutiveThree

/-- Cancellation of the common last dimension leaves the ceiling of 3b/2. -/
theorem rank_formula (b : ℕ) :
    3*b*(b+1) ⌈/⌉ (3+b+(b+1)-2) = (3*b+1)/2 := by
  have hd : 3+b+(b+1)-2 = (b+1)*2 := by omega
  have hc : 3*b*(b+1) ⌈/⌉ ((b+1)*2) = 3*b ⌈/⌉ 2 := by
    apply eq_of_forall_ge_iff
    intro u
    rw [ceilDiv_le_iff_le_mul (by positivity : 0<(b+1)*2),
      ceilDiv_le_iff_le_mul (by decide : 0<2),
      show 3*b*(b+1) = (b+1)*(3*b) by ring, Nat.mul_assoc (b+1) 2 u]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.succ_pos b), Nat.mul_le_mul_left _⟩
  rw [hd,hc,Nat.ceilDiv_eq_add_pred_div]
  omega

/-- Both parity classes are obtained by simultaneous width-two rectangular growth. -/
theorem all (b : ℕ) (hb : 3≤b) :
    Spans 3 b (b+1) (3*b*(b+1) ⌈/⌉ (3+b+(b+1)-2)) := by
  rw [rank_formula]
  by_cases he : b%2=0
  · obtain ⟨t,rfl⟩ : ∃ t, b=4+2*t := ⟨(b-4)/2,by omega⟩
    rw [show (3*(4+2*t)+1)/2 = 6+3*t by omega, show 4+2*t+1 = 5+2*t by omega]
    exact grow_rect 3 4 5 2 6 3 t ConsecutiveBase.three45 ConsecutiveBorder.border_3_4
      (cross_width_two 3 (by decide))
  · obtain ⟨t,rfl⟩ : ∃ t, b=3+2*t := ⟨(b-3)/2,by omega⟩
    rw [show (3*(3+2*t)+1)/2 = 5+3*t by omega, show 3+2*t+1 = 4+2*t by omega]
    exact grow_rect 3 3 4 2 5 3 t ConsecutiveBase.three34 ConsecutiveBorder.border_3_3
      (cross_width_two 3 (by decide))

end CriticalTensor.ConsecutiveThree

namespace CriticalHigher.GapTwo

open CriticalTensor Arxiv.«0805.3777»

/-- Restrict the middle factor of a spanning tangent along a coordinate
inclusion. Zero extension of the requested output verifies surjectivity. -/
theorem project_middle {a b B n r : ℕ} (hb : b≤B) (spans : Spans a B n r) : Spans a b n r := by
  obtain ⟨x,y,z,cover⟩ := spans
  refine ⟨x,fun t j => y t (Fin.castLE hb j),z,?_⟩
  intro T
  let extend (i : Fin a) (j : Fin B) (k : Fin n) := if h : j.val<b then T i ⟨j.val,h⟩ k else 0
  obtain ⟨u,v,w,repr⟩ := cover extend
  refine ⟨u,fun t j => v t (Fin.castLE hb j),w,?_⟩
  intro i j k
  simpa [extend,j.isLt] using repr i (Fin.castLE hb j) k

theorem count_odd (s : ℕ) (hs : 2 ≤ s) :
    3*(2*s+1)*(2*s+3) ⌈/⌉ (3+(2*s+1)+(2*s+3)-2) = 3*s+3 := by
  rw [show 3+(2*s+1)+(2*s+3)-2=4*s+5 by omega]
  have pos : 0<4*s+5 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul pos).mpr
    nlinarith
  · by_contra! lt
    have bound := (ceilDiv_le_iff_le_mul pos).mp
      (show 3*(2*s+1)*(2*s+3) ⌈/⌉ (4*s+5) ≤ 3*s+2 by omega)
    nlinarith

theorem spans_odd (s : ℕ) (hs : 2 ≤ s) : Spans 3 (2*s+1) (2*s+3) (3*s+3) := by
  have witness := ConsecutiveThree.all (2*s+2) (by omega)
  rw [ConsecutiveThree.rank_formula,show (3*(2*s+2)+1)/2=3*s+3 by omega] at witness
  exact project_middle (by omega : 2*s+1≤2*s+2) witness

/-- All odd widths b≥5 have the predicted generic complex CP rank when
the third side exceeds the middle side by two. -/
theorem generic_rank_odd (b : ℕ) (hb : 5≤b) (odd : Odd b) :
    IsGenericRank [3,b,b+2] (3*((b+1)/2)) := by
  obtain ⟨s,rfl⟩ := odd
  have hs : 2 ≤ s := by omega
  rw [show 3*((2*s+1+1)/2)=3*s+3 by omega, ←count_odd s hs]
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    3 (2*s+1) (2*s+3) (by decide) (by omega) (by omega)
    (CriticalReduction.bounded_of_witness (by rw [count_odd s hs]; exact spans_odd s hs))

end CriticalHigher.GapTwo

namespace CriticalHigher.GapTwo.Mixed

/-- The change-of-frame weights, with the foreign column indexed first. -/
def weights (s t : ℂ) : Fin 3 → Fin 3 → ℂ :=
  let a := 1+s^2+2*s*t
  let b := (t-s)*(1-s)
  let d := -(t-s)*(1+s)
  ![![a,d,b], ![b,a,d], ![d,b,a]]

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo.Mixed

abbrev Rows (m : ℕ) := Fin m × Fin 2
abbrev Cols (m : ℕ) := (Fin m × Fin 2) ⊕ Fin 2
abbrev Pts (m : ℕ) := (Fin m × Fin 3) ⊕ Unit
abbrev Vec (I : Type) := I → ℂ
abbrev Form (m : ℕ) := Vec (Fin 3) →ₗ[ℂ] Vec (Rows m) →ₗ[ℂ] Vec (Cols m) →ₗ[ℂ] ℂ

def unit {I : Type} [DecidableEq I] (i : I) : Vec I := Pi.single i 1

def frame (s : ℂ) : Fin 3 → Vec (Fin 3) := ![![1,-s,s],![s,1,-s],![-s,s,1]]
def xStar : Vec (Fin 3) := fun _ => 1
def cov : Fin 3 → Vec (Fin 2) := ![![0,1],![-1,0],![1,-1]]

def yLoc {m : ℕ} (i : Fin m) : Fin 3 → Vec (Rows m) :=
  ![unit (i,0),unit (i,1),unit (i,0)+unit (i,1)]
def yStar (m : ℕ) : Vec (Rows m) := ∑ i : Fin m, unit (i,0)

def zLoc {m : ℕ} (s : ℂ) (i : Fin m) : Fin 3 → Vec (Cols m) :=
  ![unit (.inl (i,0)),unit (.inl (i,1)),
    -unit (.inl (i,0))-unit (.inl (i,1))+unit (.inr 0)+s • unit (.inr 1)]
def zStar (m : ℕ) : Vec (Cols m) := unit (.inr 1)

def xPts {m : ℕ} (s : Fin m → ℝ) : Pts m → Vec (Fin 3) :=
  Sum.elim (fun q => frame (s q.1) q.2) (fun _ => xStar)
def yPts (m : ℕ) : Pts m → Vec (Rows m) := Sum.elim (fun q => yLoc q.1 q.2) (fun _ => yStar m)
def zPts {m : ℕ} (s : Fin m → ℝ) : Pts m → Vec (Cols m) :=
  Sum.elim (fun q => zLoc (s q.1) q.1 q.2) (fun _ => zStar m)

lemma sum_frame (s : ℂ) : ∑ r,frame s r = xStar := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three,frame,xStar]

lemma frame_transfer (s t : ℂ) (l : Fin 3) :
    ∑ r, weights s t l r • frame s r = (1+3*s^2) • frame t l := by
  funext a
  fin_cases l <;> fin_cases a <;> simp [weights,frame,Fin.sum_univ_three] <;> ring

/-- If three coefficients of the row covectors cancel in both coordinates,
all three coefficients are equal. -/
lemma cov_kernel (v : Fin 3 → ℂ)
    (h : ∀ k, ∑ r, v r*cov r k=0) : ∀ r, v r = v 0 := by
  have a := h 0
  have b := h 1
  simp [cov,Fin.sum_univ_three] at a b
  intro r
  fin_cases r
  · rfl
  · change v 1=v 0
    linear_combination -a-b
  · change v 2=v 0
    linear_combination -b

lemma frame_zero (a : Fin 3) : frame 0 a = unit a := by
  funext i
  fin_cases a <;> fin_cases i <;> simp [frame,unit]

/-- The fixed basis and covectors identify a normal at one row block with
three linear functionals of the long third coordinate. -/
def gamma {m : ℕ} (T : Form m) (s : Fin m → ℝ) (i : Fin m) :
    Fin 3 → (Vec (Cols m) →ₗ[ℂ] ℂ) :=
  ![T (frame (s i) 0) (unit (i,1)), -(T (frame (s i) 1) (unit (i,0))),
    T (frame (s i) 2) (unit (i,0))]

lemma read_gamma {m : ℕ} (T : Form m) (s : Fin m → ℝ)
    (third : ∀ (p : Pts m) w, T (xPts s p) (yPts m p) w=0)
    (i : Fin m) (l : Fin 3) (h : Fin 2) (z : Vec (Cols m)) :
    T (frame (s i) l) (unit (i,h)) z = gamma T s i l z * cov l h := by
  have a := third (.inl (i,0)) z
  have b := third (.inl (i,1)) z
  have c := third (.inl (i,2)) z
  change T (frame (s i) 0) (unit (i,0)) z=0 at a
  change T (frame (s i) 1) (unit (i,1)) z=0 at b
  change T (frame (s i) 2) (unit (i,0)+unit (i,1)) z=0 at c
  rw [map_add,LinearMap.add_apply] at c
  fin_cases l <;> fin_cases h <;> simp [gamma,cov,a,b]
  linear_combination c

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo.Mixed

variable {m : ℕ} (T : Form m) (s : Fin m → ℝ)

private lemma evaluate_y (third : ∀ p w, T (xPts s p) (yPts m p) w=0)
    (i : Fin m) (l t : Fin 3) (z : Vec (Cols m)) :
    T (frame (s i) l) (yLoc i t) z =
      gamma T s i l z * (![cov l 0,cov l 1,cov l 0+cov l 1] : Fin 3 → ℂ) t := by
  fin_cases t <;> simp [yLoc,read_gamma T s third,mul_add]

lemma local_vanish (first : ∀ p x, T x (yPts m p) (zPts s p)=0)
    (second : ∀ p y, T (xPts s p) y (zPts s p)=0) (third : ∀ p w, T (xPts s p) (yPts m p) w=0)
    (i : Fin m) (t r : Fin 3) : gamma T s i r (zLoc (s i) i t)=0 := by
  let z := zLoc (s i) i t
  by_cases eq : r=t
  · subst r
    have h (k : Fin 2) : gamma T s i t z*cov t k=0 := by
      rw [←read_gamma T s third]
      exact second (.inl (i,t)) (unit (i,k))
    fin_cases t
    · simpa [cov,z] using h 1
    · simpa [cov,z] using h 0
    · simpa [cov,z] using h 0
  · have h := first (.inl (i,t)) (frame (s i) r)
    change T (frame (s i) r) (yLoc i t) z=0 at h
    rw [evaluate_y T s third] at h
    have nz : (![cov r 0,cov r 1,cov r 0+cov r 1] : Fin 3 → ℂ) t≠0 := by
      fin_cases r <;> fin_cases t <;> norm_num [cov] at *
    exact (mul_eq_zero.mp h).resolve_right nz

lemma star_read (third : ∀ p w, T (xPts s p) (yPts m p) w=0)
    (i : Fin m) (h : Fin 2) (w : Vec (Cols m)) :
    T xStar (unit (i,h)) w = ∑ r, gamma T s i r w * cov r h := by
  rw [←sum_frame (s i), map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun r _ => read_gamma T s third i r h w)

def lam (i : Fin m) : ℂ := gamma T s i 0 (zStar m)
noncomputable def coeff (i : Fin m) : ℂ := lam T s i / (1+3*(s i : ℂ)^2)

lemma mixed_lambda (second : ∀ p y, T (xPts s p) y (zPts s p)=0)
    (third : ∀ p w, T (xPts s p) (yPts m p) w=0) (i : Fin m) (r : Fin 3) :
    gamma T s i r (zStar m) = lam T s i := by
  refine cov_kernel (fun l => gamma T s i l (zStar m)) ?_ r
  intro h
  rw [←star_read T s third]
  exact second (.inr ()) (unit (i,h))

private lemma sum_zLoc (u : ℂ) (i : Fin m) :
    ∑ l,zLoc u i l = unit (.inr 0) + u • unit (.inr 1) := by
  rw [Fin.sum_univ_three]
  let v : Vec (Cols m) := unit (.inl (i,0))
  let w : Vec (Cols m) := unit (.inl (i,1))
  let a : Vec (Cols m) := unit (.inr 0)
  let b : Vec (Cols m) := u • unit (.inr 1)
  change v+w+(-v-w+a+b)=a+b
  abel

lemma column_balance (first : ∀ p x, T x (yPts m p) (zPts s p)=0)
    (second : ∀ p y, T (xPts s p) y (zPts s p)=0) (third : ∀ p w, T (xPts s p) (yPts m p) w=0)
    (i j : Fin m) (r : Fin 3) :
    ∑ l,gamma T s i r (zLoc (s j) j l) = ((s j : ℂ)-(s i : ℂ))*lam T s i := by
  have at_self : (gamma T s i r) (unit (.inr 0) + (s i : ℂ) • unit (.inr 1)) = 0 := by
    rw [←sum_zLoc (s i) i,map_sum]
    exact Finset.sum_eq_zero (fun l _ => local_vanish T s first second third i l r)
  rw [←map_sum,sum_zLoc,map_add,map_smul,smul_eq_mul]
  rw [map_add,map_smul,smul_eq_mul] at at_self
  have h := mixed_lambda T s second third i r
  change gamma T s i r (unit (.inr 1))=lam T s i at h
  rw [h] at at_self ⊢
  linear_combination at_self

lemma foreign_constraints (second : ∀ p y, T (xPts s p) y (zPts s p)=0)
    (third : ∀ p w, T (xPts s p) (yPts m p) w=0) (i j : Fin m) (l : Fin 3) :
    ∃ d : ℂ, ∀ r, weights (s i) (s j) l r * gamma T s i r (zLoc (s j) j l)=d := by
  let z := zLoc (s j) j l
  let v (r : Fin 3) := weights (s i) (s j) l r * gamma T s i r z
  refine ⟨v 0,cov_kernel v ?_⟩
  intro h
  have zero := second (.inl (j,l)) (unit (i,h))
  change T (frame (s j) l) (unit (i,h)) z=0 at zero
  have eq := congrArg (fun b : Vec (Fin 3) => T b (unit (i,h)) z) (frame_transfer (s i) (s j) l)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,zero,mul_zero] at eq
  simp_rw [read_gamma T s third] at eq
  simpa only [v,mul_assoc] using eq

private lemma nonzero_den (i : Fin m) : (1+3*(s i : ℂ)^2) ≠ 0 := by
  exact_mod_cast (show (1+3*s i^2 : ℝ)≠0 by positivity)

private lemma mixed_read (second : ∀ p y, T (xPts s p) y (zPts s p)=0)
    (third : ∀ p w, T (xPts s p) (yPts m p) w=0) (i : Fin m) (a : Fin 3) :
    T (frame 0 a) (unit (i,0)) (zStar m) =
      coeff T s i * (weights (s i) 0 a 2 - weights (s i) 0 a 1) := by
  have eq := congrArg (fun b : Vec (Fin 3) => T b (unit (i,0)) (zStar m)) (frame_transfer (s i) 0 a)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at eq
  simp_rw [read_gamma T s third,mixed_lambda T s second third] at eq
  simp [Fin.sum_univ_three,cov] at eq
  simp [coeff]
  field_simp [nonzero_den s i]
  linear_combination -eq

lemma mixed_moments (first : ∀ p x, T x (yPts m p) (zPts s p)=0)
    (second : ∀ p y, T (xPts s p) y (zPts s p)=0) (third : ∀ p w, T (xPts s p) (yPts m p) w=0) :
    (∑ i, coeff T s i)=0 ∧ (∑ i, (s i : ℂ)*coeff T s i)=0 := by
  have zero (a : Fin 3) :
      (∑ i, coeff T s i*(weights (s i) 0 a 2-weights (s i) 0 a 1))=0 := by
    have q := first (.inr ()) (frame 0 a)
    change T (frame 0 a) (∑ i : Fin m, unit (i,0)) (zStar m)=0 at q
    rw [map_sum,LinearMap.sum_apply] at q
    simpa only [mixed_read T s second third] using q
  have eq0 (i : Fin m) : weights (s i) 0 0 2-weights (s i) 0 0 1 = -2*(s i : ℂ) := by
    simp [weights];ring
  have eq1 (i : Fin m) : weights (s i) 0 1 2-weights (s i) 0 1 1 = (s i : ℂ)-1 := by
    simp [weights];ring
  have h0 := zero 0
  have h1 := zero 1
  simp_rw [eq0,show ∀ i : Fin m,coeff T s i*(-2*(s i:ℂ)) = -2*((s i:ℂ)*coeff T s i) from fun i=>by ring] at h0
  rw [←Finset.mul_sum] at h0
  have moment := (mul_eq_zero.mp h0).resolve_left (by norm_num : (-2:ℂ)≠0)
  simp_rw [eq1, mul_sub, mul_one, mul_comm (coeff T s _) (s _ : ℂ)] at h1
  rw [Finset.sum_sub_distrib,moment,zero_sub,neg_eq_zero] at h1
  exact ⟨h1,moment⟩

lemma last_equation (third : ∀ p w, T (xPts s p) (yPts m p) w=0) (j : Fin m) :
    (∑ i,(gamma T s i 2 (unit (.inl (j,0)))-gamma T s i 1 (unit (.inl (j,0)))))=0 := by
  let z : Vec (Cols m) := unit (.inl (j,0))
  have h := third (.inr ()) z
  change T xStar (∑ i : Fin m,unit (i,0)) z=0 at h
  rw [map_sum,LinearMap.sum_apply] at h
  simp_rw [star_read T s third] at h
  simpa [Fin.sum_univ_three,cov,sub_eq_add_neg,add_comm,z] using h

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo.Mixed

/-- A real circulant with nonzero row sum and distinct off-diagonal entries
has no complex nonconstant solution to a constant right-hand side. -/
private lemma circulant_solution (x y z : ℝ) (hsum : x+y+z ≠ 0) (hyz : y ≠ z)
    (D : Fin 3 → ℂ) (m : ℂ)
    (rows : (!![(x:ℂ),(y:ℂ),(z:ℂ);(z:ℂ),(x:ℂ),(y:ℂ);(y:ℂ),(z:ℂ),(x:ℂ)]).mulVec D =
      fun _ => m) :
    ∀ r, D r = m / ((x+y+z : ℝ) : ℂ) := by
  let Q : Matrix (Fin 3) (Fin 3) ℂ := !![↑x,↑y,↑z;↑z,↑x,↑y;↑y,↑z,↑x]
  have factor : Q.det = ((x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x) : ℝ) := by
    simp [Q,Matrix.det_fin_three]
    ring
  have hpositive : 0 < x^2+y^2+z^2-x*y-y*z-z*x := by
    nlinarith [sq_nonneg (x-y),sq_pos_of_ne_zero (sub_ne_zero.mpr hyz),sq_nonneg (z-x)]
  have hn : Q.det ≠ 0 := by
    rw [factor]
    exact_mod_cast mul_ne_zero hsum (ne_of_gt hpositive)
  have cu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hn)
  have hc : (↑(x+y+z) : ℂ) ≠ 0 := by exact_mod_cast hsum
  have total (r : Fin 3) : ∑ i, Q r i = ((x+y+z : ℝ) : ℂ) := by
    fin_cases r <;> simp [Q,Fin.sum_univ_three] <;> ring
  have other : Q.mulVec (fun _ => m / ((x+y+z : ℝ) : ℂ)) = fun _ => m := by
    funext r
    change (∑ i, Q r i * (m / ((x+y+z : ℝ) : ℂ))) = m
    rw [←Finset.sum_mul,total]
    field_simp
  exact congrFun (Matrix.mulVec_injective_of_isUnit cu (rows.trans other.symm))

/-- Foreign block equations produce the stated first-column contrast. A zero
mixed parameter forces every entry in that foreign block to vanish. -/
theorem foreign_transfer {s t : ℝ} (hs : 1<s) (ht : 1<t) (st : s≠t)
    (v : Fin 3 → Fin 3 → ℂ) (lam : ℂ)
    (normal : ∀ l, ∃ d : ℂ, ∀ r, weights (s:ℂ) (t:ℂ) l r * v l r = d)
    (balance : ∀ r, ∑ l, v l r = ((t:ℂ)-(s:ℂ))*lam) :
    v 0 2-v 0 1 = 2*((t:ℂ)-(s:ℂ))*lam*(1+(s:ℂ)^2+2*(s:ℂ)*(t:ℂ)) /
        ((1+3*(s:ℂ)^2)*((t:ℂ)+(s:ℂ))) ∧
      (lam=0 → v=0) := by
  let a : ℝ := 1+s^2+2*s*t
  let b : ℝ := (t-s)*(1-s)
  let c : ℝ := -(t-s)*(1+s)
  let x := b*c
  let y := a*c
  let z := a*b
  let K := a*b*c
  let m := ((t:ℂ)-(s:ℂ))*lam
  have ha : a ≠ 0 := by
    dsimp [a]
    have sp : 0 < s := by linarith
    have tp : 0 < t := by linarith
    positivity
  have hts : t-s ≠ 0 := sub_ne_zero.mpr st.symm
  have hb : b ≠ 0 := mul_ne_zero hts (by linarith)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hts) (by linarith)
  have hK : (K:ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero (mul_ne_zero ha hb) hc
  have row_sum : x+y+z = -(t-s)*(1+3*s^2)*(t+s) := by dsimp [x,y,z,a,b,c]; ring
  have contrast : y-z = -2*(t-s)*a := by dsimp [y,z,b,c]; ring
  have hg : 0 < 1+3*s^2 := by positivity
  have hp : 0 < t+s := by linarith
  have nonzero : x+y+z ≠ 0 := by
    rw [row_sum]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hts) hg.ne') hp.ne'
  have distinct : y ≠ z := by
    apply sub_ne_zero.mp
    rw [contrast]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hts) ha
  let Q : Matrix (Fin 3) (Fin 3) ℂ := !![↑x,↑y,↑z;↑z,↑x,↑y;↑y,↑z,↑x]
  have weight_eq : weights (s:ℂ) (t:ℂ) =
      (![![(a:ℂ),(c:ℂ),(b:ℂ)],![(b:ℂ),(a:ℂ),(c:ℂ)],![(c:ℂ),(b:ℂ),(a:ℂ)]] :
        Fin 3 → Fin 3 → ℂ) := by
    simp [weights,a,b,c]
    ring
  have complement (l r : Fin 3) : Q r l * weights (s:ℂ) (t:ℂ) l r = (K:ℂ) := by
    rw [weight_eq]
    fin_cases l <;> fin_cases r <;> simp [Q,x,y,z,K] <;> ring
  choose D hD using normal
  have scaled (l r : Fin 3) : (K:ℂ)*v l r = Q r l*D l := by
    rw [←hD l r,←mul_assoc,complement]
  have rows : Q.mulVec D = fun _ => (K:ℂ)*m := by
    funext r
    change (∑ l, Q r l * D l) = (K:ℂ)*m
    simp_rw [←scaled]
    rw [←Finset.mul_sum,balance]
  have sol := circulant_solution x y z nonzero distinct D ((K:ℂ)*m) rows
  have nC : ((x+y+z : ℝ):ℂ) ≠ 0 := by exact_mod_cast nonzero
  have common : ((x+y+z : ℝ):ℂ)*D 0 = (K:ℂ)*m := by
    rw [sol]
    field_simp
  have left : (K:ℂ)*v 0 2 = (y:ℂ)*D 0 := scaled 0 2
  have right : (K:ℂ)*v 0 1 = (z:ℂ)*D 0 := scaled 0 1
  have product : ((x+y+z : ℝ):ℂ)*(v 0 2-v 0 1) = ((y-z:ℝ):ℂ)*m := by
    apply mul_left_cancel₀ hK
    calc
      _ = ((x+y+z:ℝ):ℂ)*((K:ℂ)*v 0 2-(K:ℂ)*v 0 1) := by ring
      _ = ((y:ℂ)-(z:ℂ))*(((x+y+z:ℝ):ℂ)*D 0) := by rw [left,right]; ring
      _ = _ := by rw [common]; push_cast; ring
  constructor
  · have den : (1+3*(s:ℂ)^2)*((t:ℂ)+(s:ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero hg.ne' hp.ne'
    have del : -((t:ℂ)-(s:ℂ)) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hts
    apply (eq_div_iff den).mpr
    apply mul_left_cancel₀ del
    rw [row_sum,contrast] at product
    dsimp [a,m] at product
    push_cast at product
    linear_combination product
  · intro h
    funext l r
    have zero : D l = 0 := by rw [sol]; simp [m,h]
    exact (mul_eq_zero.mp ((scaled l r).trans (by rw [zero,mul_zero]))).resolve_left hK

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo

open Polynomial

private lemma clear_cauchy {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (u x : I → K) (regular : ∀ i, x i ≠ 0) :
    (∑ i, u i/x i)*(∏ i, x i) = ∑ i, u i*∏ j ∈ Finset.univ.erase i, x j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let E := ∏ j ∈ Finset.univ.erase i, x j
  have product : E*x i = ∏ j, x j := Finset.prod_erase_mul Finset.univ x (Finset.mem_univ i)
  rw [← product]
  change u i/x i*(E*x i)=u i*E
  calc
    _ = (u i/x i*x i)*E := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (regular i)]

/-- A Cauchy sum taking the same value at every node has this explicit
cleared numerator at every argument, including at the reflected nodes. -/
theorem constant_cauchy_numerator {K : Type*} [Field K] {m : ℕ} (z w : Fin m → K)
    (distinct : Function.Injective z) (regular : ∀ j i, z j+z i≠0) (d : K)
    (samples : ∀ j, (∑ i, w i/(z j+z i))=d) (t : K) :
    (∑ i, w i*∏ j ∈ Finset.univ.erase i, (t+z j)) =
      d*((∏ i, (t+z i))-(∏ i, (t-z i))) := by
  classical
  by_cases empty : m=0
  · subst m; simp
  let L (i : Fin m) : K[X] := X-C (-z i)
  let D : K[X] := ∏ i, L i
  let P : K[X] := ∏ i, (X-C (z i))
  let E (i : Fin m) := ∏ j ∈ Finset.univ.erase i, L j
  let H : K[X] := ∑ i, C (w i)*E i
  have degree (S : Finset (Fin m)) : (∏ i ∈ S, L i).natDegree=S.card :=
    natDegree_finsetProd_X_sub_C_eq_card S (fun i => -z i)
  have degD : IsMonicOfDegree D m := ⟨(degree Finset.univ).trans (by simp),monic_prod_X_sub_C (fun i => -z i) _⟩
  have degP : IsMonicOfDegree P m := ⟨by simp [P],monic_prod_X_sub_C z _⟩
  have degH : H.natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    change (∏ j ∈ Finset.univ.erase i, L j).natDegree ≤ m-1
    rw [degree,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have lower : (C d*(D-P)).natDegree < m := (natDegree_C_mul_le _ _).trans_lt (degD.natDegree_sub_lt empty degP)
  have left (x : K) : D.eval x = ∏ i, (x+z i) := by
    simp only [D,L,eval_prod,eval_sub,eval_X,eval_C,sub_neg_eq_add]
  have right (x : K) : P.eval x = ∏ i, (x-z i) := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C]
  have numerator (x : K) : H.eval x = ∑ i, w i*∏ j ∈ Finset.univ.erase i, (x+z j) := by
    simp only [H,E,L,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,sub_neg_eq_add]
  have atNodes (j : Fin m) : H.eval (z j) = (C d*(D-P)).eval (z j) := by
    have root : P.eval (z j)=0 := (right _).trans (Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (z j)))
    rw [numerator,← clear_cauchy w (fun i => z j+z i) (regular j),samples j,eval_mul,eval_C,
      eval_sub,root,sub_zero,left]
  have identity : H = C d*(D-P) :=
    eq_of_natDegree_lt_card_of_eval_eq _ _ distinct atNodes (by rw [Fintype.card_fin]; omega)
  rw [← numerator,identity,eval_mul,eval_C,eval_sub,left,right]

/-- Evaluating the interpolant at zero fixes the reciprocal moment;
evaluating at every reflected node proves uniqueness when `d=0`. -/
theorem constant_cauchy {K : Type*} [Field K] {m : ℕ} (z w : Fin m → K)
    (distinct : Function.Injective z) (regular : ∀ j i, z j+z i≠0) (d : K)
    (samples : ∀ j, (∑ i, w i/(z j+z i))=d) :
    (∑ i, w i/z i) = d*(1-(-1 : K)^m) ∧ (d=0 → w=0) := by
  classical
  have identity := constant_cauchy_numerator z w distinct regular d samples
  have nz (i : Fin m) : z i≠0 := by
    intro zero
    exact regular i i (by rw [zero,zero_add])
  constructor
  · have zero := identity 0
    simp only [zero_add,zero_sub,Finset.prod_neg,Finset.card_univ,Fintype.card_fin] at zero
    apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => nz i) : (∏ i, z i)≠0)
    rw [clear_cauchy w z nz,zero]
    ring
  · intro vanishes
    funext i
    have pole := identity (-z i)
    rw [vanishes,zero_mul,Finset.sum_eq_single i] at pole
    · have others : (∏ j ∈ Finset.univ.erase i, (-z i+z j)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj eq
        exact Finset.ne_of_mem_erase hj (distinct (by linear_combination eq))
      exact (mul_eq_zero.mp pole).resolve_right others
    · intro j _ hji
      have mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero mem (neg_add_cancel (z i)),mul_zero]
    · simp

end CriticalHigher.GapTwo

namespace CriticalHigher.GapTwo

private lemma divide_kernel (s t c : ℂ) (regular : t+s≠0) :
    c*(t-s)*(1+s^2+2*s*t)/(t+s) = 2*t*(s*c)+c-3*(s^2*c) - (2*s*(1-s^2)*c)/(t+s) := by
  field_simp [regular]
  ring

/-- The two scalar moments and the rational equations at the marked nodes
force every coefficient of the gap-two construction to vanish. -/
theorem interpolation {m : ℕ} (s : Fin m → ℝ) (distinct : Function.Injective s)
    (above : ∀ i, 1<s i) (c : Fin m → ℂ) (sum0 : ∑ i, c i=0) (sum1 : ∑ i, (s i : ℂ)*c i=0)
    (at_nodes : ∀ j, ∑ i, c i*((s j : ℂ)-(s i : ℂ))*(1+(s i : ℂ)^2+2*(s i : ℂ)*(s j : ℂ)) /
      ((s j : ℂ)+(s i : ℂ))=0) : c=0 := by
  let z (i : Fin m) : ℂ := s i
  let U := ∑ i, z i^2*c i
  let w (i : Fin m) := 2*z i*(1-z i^2)*c i
  have inj : Function.Injective z := fun _ _ eq => distinct (Complex.ofReal_injective eq)
  have nz (i : Fin m) : z i≠0 := Complex.ofReal_ne_zero.mpr (by linarith [above i])
  have regular (j i : Fin m) : z j+z i≠0 := by
    change (s j : ℂ)+(s i : ℂ)≠0
    rw [← Complex.ofReal_add,Complex.ofReal_ne_zero]
    linarith [above j,above i]
  have square (i : Fin m) : 1-z i^2≠0 := by
    change (1 : ℂ)-(s i : ℂ)^2≠0
    have real : (1 : ℝ)-s i^2≠0 := by nlinarith [above i,sq_nonneg (s i-1)]
    exact_mod_cast real
  have samples (j : Fin m) : (∑ i, w i/(z j+z i))= -3*U := by
    have eq := (Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ =>
      divide_kernel (z i) (z j) (c i) (regular j i))).symm.trans (at_nodes j)
    change (∑ i, (2*z j*(z i*c i)+c i-3*(z i^2*c i)-w i/(z j+z i)))=0 at eq
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,sum0,show (∑ i,z i*c i)=0 from sum1] at eq
    dsimp only [U]
    linear_combination -eq
  have reciprocal : (∑ i, w i/z i)= -2*U := by
    calc
      _ = ∑ i, (2*c i-2*(z i^2*c i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [w]
        field_simp [nz i]
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum0]; dsimp only [U]; ring
  obtain ⟨balance,unique⟩ := constant_cauchy z w inj regular (-3*U) samples
  have eq := reciprocal.symm.trans balance
  have moment : U=0 := by
    rcases neg_one_pow_eq_or ℂ m with plus|minus
    · rw [plus] at eq
      linear_combination (-1/2 : ℂ)*eq
    · rw [minus] at eq
      linear_combination (1/4 : ℂ)*eq
  have weights := unique (by rw [moment,mul_zero])
  funext i
  have term := congrFun weights i
  change 2*z i*(1-z i^2)*c i=0 at term
  exact (mul_eq_zero.mp term).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero (nz i)) (square i))

end CriticalHigher.GapTwo

namespace CriticalHigher.GapTwo.Mixed

/-- Every trilinear normal to the three-per-block and one mixed tangent
directions vanishes on all coordinate triples. -/
theorem normal_vanish {m : ℕ} (T : Form m) (s : Fin m → ℝ) (distinct : Function.Injective s)
    (above : ∀ i, 1<s i)
    (first : ∀ p x, T x (yPts m p) (zPts s p)=0)
    (second : ∀ p y, T (xPts s p) y (zPts s p)=0)
    (third : ∀ p w, T (xPts s p) (yPts m p) w=0)
    (a : Fin 3) (i : Fin m) (h : Fin 2) (k : Cols m) : T (unit a) (unit (i,h)) (unit k)=0 := by
  classical
  let v (i j : Fin m) (l r : Fin 3) := gamma T s i r (zLoc (s j) j l)
  have transfer (i j : Fin m) (ij : i≠j) :=
    foreign_transfer (above i) (above j) (fun eq => ij (distinct eq)) (v i j) (lam T s i)
      (foreign_constraints T s second third i j) (column_balance T s first second third i j)
  have coefficient (i j : Fin m) :
      gamma T s i 2 (unit (.inl (j,0))) - gamma T s i 1 (unit (.inl (j,0))) =
        2*(coeff T s i*((s j : ℂ)-(s i : ℂ))*(1+(s i : ℂ)^2+2*(s i : ℂ)*(s j : ℂ))/
          ((s j : ℂ)+(s i : ℂ))) := by
    by_cases eq : i=j
    · subst j
      have h₁ := local_vanish T s first second third i 0 1
      have h₂ := local_vanish T s first second third i 0 2
      change gamma T s i 1 (unit (.inl (i,0)))=0 at h₁
      change gamma T s i 2 (unit (.inl (i,0)))=0 at h₂
      simp [h₁,h₂]
    · have given := (transfer i j eq).1
      change gamma T s i 2 (unit (.inl (j,0))) - gamma T s i 1 (unit (.inl (j,0))) = _ at given
      rw [given,coeff]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
  have nodes (j : Fin m) : (∑ i, coeff T s i*((s j : ℂ)-(s i : ℂ))*
      (1+(s i : ℂ)^2+2*(s i : ℂ)*(s j : ℂ))/((s j : ℂ)+(s i : ℂ)))=0 := by
    have eq := last_equation T s third j
    simp_rw [coefficient] at eq
    rw [←Finset.mul_sum] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  obtain ⟨m₀,m₁⟩ := mixed_moments T s first second third
  have vanish := CriticalHigher.GapTwo.interpolation s distinct above (coeff T s) m₀ m₁ nodes
  have lamzero (i : Fin m) : lam T s i=0 := by
    have eq := congrFun vanish i
    change lam T s i / (1+3*(s i : ℂ)^2)=0 at eq
    exact (div_eq_zero_iff.mp eq).resolve_right (nonzero_den s i)
  have on_points (i j : Fin m) (l r : Fin 3) : gamma T s i r (zLoc (s j) j l)=0 := by
    by_cases eq : i=j
    · subst j; exact local_vanish T s first second third i l r
    · exact congrFun (congrFun ((transfer i j eq).2 (lamzero i)) l) r
  have shared1 (i : Fin m) (r : Fin 3) : gamma T s i r (unit (.inr 1))=0 :=
    (mixed_lambda T s second third i r).trans (lamzero i)
  have shared0 (i : Fin m) (r : Fin 3) : gamma T s i r (unit (.inr 0))=0 := by
    have eq : (gamma T s i r) (unit (.inr 0)+(s i : ℂ) • unit (.inr 1))=0 := by
      rw [←sum_zLoc _ i,map_sum]
      exact Finset.sum_eq_zero (fun l _ => on_points i i l r)
    simpa only [map_add,map_smul,smul_eq_mul,shared1,mul_zero,add_zero] using eq
  have all_gamma (r : Fin 3) : gamma T s i r (unit k)=0 := by
    rcases k with ⟨j,u⟩|u
    · fin_cases u
      · exact on_points i j 0 r
      · exact on_points i j 1 r
    · fin_cases u
      · exact shared0 i r
      · exact shared1 i r
  have small (r : Fin 3) : T (frame (s i) r) (unit (i,h)) (unit k)=0 := by
    rw [read_gamma T s third,all_gamma,zero_mul]
  have eq := congrArg (fun b : Vec (Fin 3) => T b (unit (i,h)) (unit k)) (frame_transfer (s i) 0 a)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,small,mul_zero,
    Finset.sum_const_zero,frame_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (nonzero_den s i)

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo

/-- Finite trilinear forms and coordinate arrays give the same normal test:
vanishing of a trilinear normal at every triple of coordinate vectors implies
that the tangent map at the specified points is onto. -/
theorem tangent_of_basis_vanishing {I J K P : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (x : P → I → ℂ) (y : P → J → ℂ) (z : P → K → ℂ)
    (normal : ∀ F : (I → ℂ) →ₗ[ℂ] (J → ℂ) →ₗ[ℂ] (K → ℂ) →ₗ[ℂ] ℂ,
      (∀ p a, F a (y p) (z p)=0) → (∀ p b, F (x p) b (z p)=0) →
      (∀ p c, F (x p) (y p) c=0) →
      ∀ i j k, F (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)=0) :
    ∀ T : I → J → K → ℂ, ∃ u : P → I → ℂ, ∃ v : P → J → ℂ, ∃ w : P → K → ℂ,
      ∀ i j k, T i j k =
        ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  classical
  have detect (H : I → J → K → ℂ)
      (hx : ∀ t i, ∑ j,∑ k, (y t j*z t k)*H i j k=0)
      (hy : ∀ t j, ∑ i,∑ k, (x t i*z t k)*H i j k=0)
      (hz : ∀ t k, ∑ i,∑ j, (x t i*y t j)*H i j k=0) : H=0 := by
    let C (i : I) (j : J) : (K → ℂ) →ₗ[ℂ] ℂ := (Pi.basisFun ℂ K).constr ℂ (H i j)
    let B (i : I) := (Pi.basisFun ℂ J).constr ℂ (C i)
    let F := (Pi.basisFun ℂ I).constr ℂ B
    have expand (a : I → ℂ) (b : J → ℂ) (c : K → ℂ) :
        F a b c = ∑ i,∑ j,∑ k, (a i*b j*c k)*H i j k := by
      simp [F,B,C,LinearMap.sum_apply,LinearMap.smul_apply,Finset.mul_sum,mul_assoc]
    have left (t : P) (a : I → ℂ) : F a (y t) (z t)=0 := calc
      _ = ∑ i, a i*(∑ j,∑ k, (y t j*z t k)*H i j k) := by
        rw [expand]
        simp only [Finset.mul_sum,mul_assoc]
      _ = 0 := by simp [hx]
    have middle (t : P) (b : J → ℂ) : F (x t) b (z t)=0 := calc
      _ = ∑ i,∑ j, b j*(∑ k, (x t i*z t k)*H i j k) := by
        rw [expand]
        simp only [Finset.mul_sum,mul_assoc,mul_left_comm]
      _ = ∑ j, b j*(∑ i,∑ k, (x t i*z t k)*H i j k) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 0 := by simp [hy]
    have right (t : P) (c : K → ℂ) : F (x t) (y t) c=0 := calc
      _ = ∑ i,∑ j,∑ k, c k*((x t i*y t j)*H i j k) := by
        rw [expand]
        simp only [mul_assoc,mul_left_comm]
      _ = ∑ i,∑ k,∑ j, c k*((x t i*y t j)*H i j k) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ k, c k*(∑ i,∑ j,(x t i*y t j)*H i j k) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = 0 := by simp [hz]
    funext i j k
    change H i j k=0
    simpa only [← Pi.basisFun_apply,F,B,C,Module.Basis.constr_basis] using
      normal F left middle right i j k
  have onto := HigherPencil.augmented_span_of_annihilator x y z
    (fun q : Empty => q.elim) (fun q : Empty => q.elim) (fun H hx hy hz _ => detect H hx hy hz)
  intro T
  obtain ⟨u,v,w,_,hit⟩ := onto T
  exact ⟨u,v,w,fun i j k => by simpa using hit i j k⟩

end CriticalHigher.GapTwo

namespace CriticalHigher.GapTwo.Mixed

/-- Transfer the mixed construction's basis-coefficient vanishing to the
three finite axes and rank count of the catalogue tangent witness. -/
theorem spans_of_normal {m : ℕ} (s : Fin m → ℝ)
    (normal : ∀ T : Form m,
      (∀ p x, T x (yPts m p) (zPts s p)=0) →
      (∀ p y, T (xPts s p) y (zPts s p)=0) →
      (∀ p w, T (xPts s p) (yPts m p) w=0) →
      ∀ a i h k, T (unit a) (unit (i,h)) (unit k)=0) :
    CriticalTensor.Spans 3 (2*m) (2*m+2) (3*m+1) := by
  classical
  let er : Rows m ≃ Fin (2*m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  let ec : Cols m ≃ Fin (2*m+2) := (Equiv.sumCongr er (Equiv.refl _)).trans finSumFinEquiv
  let ep : Pts m ≃ Fin (3*m+1) := Fintype.equivOfCardEq (by simp [Pts,Nat.mul_comm])
  have spans := tangent_of_basis_vanishing (xPts s) (yPts m) (zPts s)
    (fun T hx hy hz a ⟨i,h⟩ k => normal T hx hy hz a i h k)
  refine ⟨fun t a => xPts s (ep.symm t) a,
    fun t j => yPts m (ep.symm t) (er.symm j),
    fun t k => zPts s (ep.symm t) (ec.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,hit⟩ := spans (fun a j k => T a (er j) (ec k))
  refine ⟨fun t a => u (ep.symm t) a,fun t j => v (ep.symm t) (er.symm j),
    fun t k => w (ep.symm t) (ec.symm k),?_⟩
  intro a j k
  let summand (p : Pts m) := u p a*(yPts m p (er.symm j)*zPts s p (ec.symm k))+
    xPts s p a*(v p (er.symm j)*zPts s p (ec.symm k))+
    xPts s p a*(yPts m p (er.symm j)*w p (ec.symm k))
  have eq : T a j k=∑ p,summand p := by
    simpa only [summand,Equiv.apply_symm_apply] using hit a (er.symm j) (ec.symm k)
  exact eq.trans (ep.symm.sum_comp summand).symm

/-- Distinct real nodes strictly above one can be chosen uniformly in m. -/
theorem spans_of_node_theorem {m : ℕ}
    (normal : ∀ (T : Form m) (s : Fin m → ℝ), Function.Injective s → (∀ i, 1 < s i) →
      (∀ p x, T x (yPts m p) (zPts s p)=0) →
      (∀ p y, T (xPts s p) y (zPts s p)=0) →
      (∀ p w, T (xPts s p) (yPts m p) w=0) →
      ∀ a i h k, T (unit a) (unit (i,h)) (unit k)=0) :
    CriticalTensor.Spans 3 (2*m) (2*m+2) (3*m+1) := by
  let s (i : Fin m) : ℝ := i.val+2
  have inj : Function.Injective s := by
    intro i j h
    change (i.val:ℝ)+2=(j.val:ℝ)+2 at h
    exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have above (i : Fin m) : 1 < s i := by
    have nonneg : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    dsimp [s]
    linarith
  exact spans_of_normal s (fun T => normal T s inj above)

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo.Mixed

/-- The 3m block points and one additional mixed point span the tangent
for the even-width format with a difference of two in the long sides. -/
theorem spans_even (m : ℕ) : CriticalTensor.Spans 3 (2*m) (2*m+2) (3*m+1) :=
  spans_of_node_theorem (normal_vanish (m:=m))

end CriticalHigher.GapTwo.Mixed

namespace CriticalHigher.GapTwo

open CriticalTensor Arxiv.«0805.3777»

theorem count_even (m : ℕ) (hm : 0 < m) :
    3*(2*m)*(2*m+2) ⌈/⌉ (3+(2*m)+(2*m+2)-2)=3*m+1 := by
  rw [show 3+(2*m)+(2*m+2)-2=4*m+3 by omega]
  have pos : 0<4*m+3 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul pos).mpr
    nlinarith
  · by_contra! lt
    have h := (ceilDiv_le_iff_le_mul pos).mp
      (show 3*(2*m)*(2*m+2) ⌈/⌉ (4*m+3) ≤ 3*m by omega)
    nlinarith

/-- Three slices and two more columns than rows, with even middle width. -/
theorem generic_rank_even (b : ℕ) (hb : 4≤b) (even : Even b) :
    IsGenericRank [3,b,b+2] (3*b/2+1) := by
  obtain ⟨m,hm⟩ := even
  have be : b=2*m := by omega
  rw [be,show 3*(2*m)/2+1=3*m+1 by omega,←count_even m (by omega)]
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    3 (2*m) (2*m+2) (by decide) (by omega) (by omega)
    (CriticalReduction.bounded_of_witness (by rw [count_even m (by omega)]; exact Mixed.spans_even m))

end CriticalHigher.GapTwo

namespace CriticalHigher.GapTwo

open CriticalTensor Arxiv.«0805.3777»

/-- At each middle width at least four, the complex generic rank has this
single explicit formula encompassing both parities. -/
theorem generic_rank_all (b : ℕ) (hb : 4≤b) : IsGenericRank [3,b,b+2] ((3*b+3)/2) := by
  by_cases h : Even b
  · obtain ⟨m,hm⟩ := h
    have e : (3*b+3)/2=3*b/2+1 := by omega
    rw [e]
    exact generic_rank_even b hb ⟨m,hm⟩
  · have odd := Nat.not_even_iff_odd.mp h
    obtain ⟨m,hm⟩ := odd
    have e : (3*b+3)/2=3*((b+1)/2) := by omega
    rw [e]
    exact generic_rank_odd b (by omega) ⟨m,hm⟩

end CriticalHigher.GapTwo

open CriticalHigher.GapTwo in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H1 := by
  intro b hb
  by_cases e : Even b
  · obtain ⟨m,hm⟩ := e
    have eq : b=2*m := by omega
    rw [eq,count_even m (by omega)]
    simpa only [eq,show (3*(2*m)+3)/2=3*m+1 by omega] using generic_rank_all b hb
  · obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp e
    rw [hm,count_odd m (by omega)]
    simpa only [hm,show (3*(2*m+1)+3)/2=3*m+3 by omega] using generic_rank_all b hb
