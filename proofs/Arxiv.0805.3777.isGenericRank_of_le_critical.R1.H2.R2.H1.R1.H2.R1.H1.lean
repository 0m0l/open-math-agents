import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1

/- The seven-slice square family in Friedland, arXiv 0805.3777, Conjecture 5.1.
Growth by two adds seven points. The dimension count starts a new run
only at widths 7, 8, 9, 10, 15, 28 and 85. Each of those seven seeds
has a verified augmented tangent decomposition. A common width-two
border handles the whole run from every seed. The simultaneous
specialization and growth argument reuse Matt Dorman's five- and
six-slice proofs. The grid bound is the one proved in reduction R1. -/

/- Uniform tangent spanning from finite base, border and cross configurations. -/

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

namespace CriticalTensor.Growth

open MvPolynomial

structure Dimensions where
  a : ℕ
  d : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (G : Type) := Fin p.d ⊕ (G × Fin p.h)
abbrev LocalAxis := Fin p.h ⊕ Fin p.d
abbrev Dir (I : Type) := Fin p.a ⊕ (I ⊕ I)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p))
abbrev RR (G : Type) := Fin p.a × Axis p G × Axis p G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.d) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p × LocalAxis p
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} (g : G) : LocalAxis p → Axis p G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.d
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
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

def tail (b : Fin p.base → Fin p.d → K) (B : G → Fin p.extra → LocalAxis p → K) : Pt p G → Axis p G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

lemma tail_loc (b : Fin p.base → Fin p.d → K) (H : G → Fin p.extra → LocalAxis p → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
lemma loc_eq (g : G) (j k : LocalAxis p) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] (φ : K →+* L) (b : Fin p.base → Fin p.d → K)
    (H : G → Fin p.extra → LocalAxis p → K) (t : Pt p G) (j : Axis p G) :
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

end CriticalTensor.Growth

namespace CriticalTensor.Growth

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b c : Fin p.base → Fin p.d → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B C : G → Fin p.extra → LocalAxis p → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma base_rank (hb : Spans p.a p.d p.d p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d), tangent p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p → LocalAxis p → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

lemma border_rank (g : G) (hr : Border p.a p.d p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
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

end CriticalTensor.Growth

namespace CriticalTensor.Growth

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

end CriticalTensor.Growth

namespace CriticalTensor.Growth

open MvPolynomial

variable (p : Dimensions) {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

lemma common (hb : Spans p.a p.d p.d p.base) (hr : Border p.a p.d p.h p.base p.extra)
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

lemma action (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j k : Axis p G) :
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

end CriticalTensor.Growth

namespace CriticalTensor

open Growth

/-- A base block, its border with one regular block, and an ordered pair of regular
blocks suffice for an arbitrary finite number of regular blocks along the two equal axes. -/
lemma grow (a d h base extra t : ℕ) (hb : Spans a d d base)
    (hr : Border a d h base extra) (hc : Cross a h extra) :
    Spans a (d+h*t) (d+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,d,h,base,extra⟩
  let G := Fin t
  let e : Fin (d+h*t) ≃ Axis p G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := common p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (e j),fun t k => Cc p x (f t) (e k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (e.symm r.2.1) (e.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (e j))),
    fun t k => z (f t,.inr (.inr (e k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,e j,e k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [action] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (e j)*Cc p x t (e k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (e j)))*Cc p x t (e k)) +
    A p x t i*(B p x t (e j)*z (t,Sum.inr (Sum.inr (e k)))))).symm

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

/- # Finite seed rule for all square formats -/

namespace CriticalTensor.SquareTail

/-- The dimension-count prediction for a square pair of tensor factors. -/
def rank (a m : ℕ) := a*m*m ⌈/⌉ (a+m+m-2)

/-- The least m for which the correction term a(a−2)² / (4(2m+a−2))
is at most one quarter. -/
def threshold (a : ℕ) := (a*(a-2)^2 - (a-2)) ⌈/⌉ 2

theorem threshold_le_iff {a m : ℕ} :
    threshold a ≤ m ↔ a*(a-2)^2 ≤ 2*m+(a-2) := by
  rw [threshold, ceilDiv_le_iff_le_mul (by decide : 0 < 2)]
  omega

theorem threshold_le_cube (a : ℕ) : threshold a ≤ a^3 := by
  apply threshold_le_iff.mpr
  have h := Nat.mul_le_mul_left a (Nat.mul_le_mul (Nat.sub_le a 2) (Nat.sub_le a 2))
  nlinarith only [h, Nat.zero_le (a-2), Nat.zero_le (a^3)]

private lemma bounds {a m : ℕ} (ha : 3 ≤ a) (hm : threshold a ≤ m) :
    a-2 ≤ 2*m ∧ a*(a-2)^2 ≤ 2*m+(a-2) := by
  have he := threshold_le_iff.mp hm
  have h₂ : 2 * (a-2) ≤ a*(a-2)^2 := calc
    2*(a-2) ≤ a*(a-2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ a*(a-2)*(a-2) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring
  omega

/-- Closed form for the predicted rank in the stable range. -/
theorem rank_eq {a m : ℕ} (ha : 3 ≤ a) (hm : threshold a ≤ m) :
    rank a m = a*(2*m-(a-2))/4 + 1 := by
  let h := a-2
  let D := 2*m+h
  let k := a*(2*m-h)
  let n := a*m*m
  let q := k/4
  obtain ⟨hsub, hrem⟩ := bounds ha hm
  change h ≤ 2*m at hsub
  change a*h^2 ≤ D at hrem
  have hh : 0 < h := by dsimp [h]; omega
  have hp : 0 < D := by dsimp [D]; omega
  have hz : 0 < a*h^2 := by positivity
  have hd : a+m+m-2 = D := by dsimp [D,h]; omega
  have id : D*k + a*h^2 = 4*n := by
    have hx := congrArg (fun x : ℕ => (2*m+h)*a*x) (Nat.sub_add_cancel hsub)
    dsimp only [D,k,n]
    nlinarith only [hx]
  have lq : 4*q ≤ k := by dsimp [q]; omega
  have uq : k+1 ≤ 4*(q+1) := by dsimp [q]; omega
  have lo : D*q < n := by nlinarith only [id, hz, Nat.mul_le_mul_left D lq]
  have hi : n ≤ D*(q+1) := by nlinarith only [id, hrem, Nat.mul_le_mul_left D uq]
  unfold rank
  rw [hd]
  refine le_antisymm ((ceilDiv_le_iff_le_mul hp).mpr hi) ?_
  by_contra! he
  exact (not_lt_of_ge ((ceilDiv_le_iff_le_mul hp).mp
    (show n ⌈/⌉ D ≤ q by change n ⌈/⌉ D < q+1 at he; omega))) lo

/-- Increasing the two equal dimensions by two adds exactly a to the rank prediction. -/
theorem rank_add_two {a m : ℕ} (ha : 3 ≤ a) (hm : threshold a ≤ m) :
    rank a (m+2) = rank a m + a := by
  rw [rank_eq ha (show threshold a ≤ m+2 by omega), rank_eq ha hm]
  have hb := (bounds ha hm).1
  have hstep : 2*(m+2)-(a-2) = (2*m-(a-2))+4 := by omega
  rw [hstep, Nat.mul_add, Nat.mul_comm a 4, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
  omega

/-- A seed is the first term of one parity or a failure of the two-step recurrence. -/
def Starts (a d : ℕ) : Prop :=
  d < a+2 ∨ rank a d ≠ rank a (d-2)+a

instance (a d : ℕ) : Decidable (Starts a d) := by unfold Starts; infer_instance

/-- Every width comes from a seed in a finite interval. The rank difference along
the entire run is exact, so a single border at its start suffices. -/
theorem origin {a : ℕ} (ha : 3 ≤ a) (m : ℕ) (hm : a ≤ m) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (threshold a)+1 ∧ Starts a d ∧
      m=d+2*t ∧ rank a m=rank a d + a*t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases start : Starts a m
    · have bound : m ≤ max a (threshold a)+1 := by
        by_contra! big
        rcases start with low|gap
        · omega
        · exact gap (by simpa only [Nat.sub_add_cancel (show 2 ≤ m by omega)]
            using rank_add_two ha (show threshold a ≤ m-2 by omega))
      exact ⟨m,0,hm,bound,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

theorem from_seeds {a : ℕ} (ha : 3 ≤ a)
    (seeds : ∀ d, a ≤ d → d ≤ max a (threshold a)+1 → Starts a d → Spans a d d (rank a d))
    (borders : ∀ d, a ≤ d → d ≤ max a (threshold a)+1 → Starts a d → Border a d 2 (rank a d) a)
    (m : ℕ) (hm : a ≤ m) : Spans a m m (rank a m) := by
  obtain ⟨d,t,hd,bound,first,eq,rk⟩ := origin ha m hm
  rw [rk,eq]
  exact grow a d 2 (rank a d) a t (seeds d hd bound first) (borders d hd bound first)
    (cross_width_two a (by omega))

end CriticalTensor.SquareTail

/- Seven square seed configurations.
Proofs use the three-factor augmented induction of Abo, Ottaviani and
Peterson, Theorem 3.5, https://arxiv.org/abs/math/0607191, as well as the
explicit 2 × 2 × 3 partial configuration. Each split is checked directly. -/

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

namespace SevenSeeds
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

/-- One numerical split or matrix leaf per node. Identical subproblems
are shared across formats. Parameters are dimensions, ordinary sample
count, then the three partial sample counts. -/
lemma t1 : Aug 1 7 7 3 16 0 0 := matrix_leaf (by decide)
lemma t2 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma t3 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V t2) t2
lemma t4 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma t5 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma t6 : Aug 2 2 4 1 2 3 0 := Y 3 0 1 (U t4) (U t5)
lemma t7 : Aug 2 3 4 1 4 3 0 := Y 3 0 1 (U t4) t6
lemma t8 : Aug 2 3 7 1 10 4 0 := Z 0 0 1 t3 t7
lemma t9 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma t10 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma t11 : Aug 2 2 2 1 0 1 1 := Y 1 0 1 (U t9) (U t10)
lemma t12 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U t9)) (U t11)
lemma t13 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U t9))) (V (U t9))
lemma t14 : Aug 2 2 4 1 1 2 1 := Z 1 0 1 t13 t11
lemma t15 : Aug 2 2 7 2 2 3 0 := Z 0 1 1 t12 t14
lemma t16 : Aug 2 4 7 4 4 1 0 := Y 1 2 2 t15 t15
lemma t17 : Aug 2 7 7 5 14 0 0 := Y 0 1 4 t8 t16
lemma t18 : Aug 3 7 7 8 11 0 0 := X 11 3 5 t1 t17
lemma t19 : Aug 2 7 7 6 13 0 0 := X 13 3 3 t1 t1
lemma t20 : Aug 4 7 7 11 8 0 0 := X 8 5 6 t17 t19
lemma t21 : Aug 7 7 7 19 0 0 0 := X 0 8 11 t18 t20
lemma t22 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
lemma t23 : Aug 2 2 8 2 2 4 0 := Z 0 1 1 t14 t14
lemma t24 : Aug 2 4 8 4 8 0 0 := Y 0 2 2 (U t23) (U t23)
lemma t25 : Aug 3 4 8 4 8 5 0 := X 8 0 4 t22 t24
lemma t26 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma t27 : Aug 2 3 8 2 7 4 0 := Y 4 0 2 (U t26) t23
lemma t28 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma t29 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma t30 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma t31 : Aug 2 2 3 1 0 2 1 := Y 2 0 1 (U t29) (U t30)
lemma t32 : Aug 2 3 4 1 3 1 2 := Z 2 0 1 (V t28) (V t31)
lemma t33 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U t30) (U t30)
lemma t34 : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V t28) (V t33)
lemma t35 : Aug 2 3 8 3 6 1 0 := Z 0 1 2 t32 t34
lemma t36 : Aug 3 4 8 5 5 4 0 := Y 4 2 3 (U t27) (U t35)
lemma t37 : Aug 3 8 8 9 13 0 0 := Y 0 4 5 t25 t36
lemma t38 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V t13)) (V t13)
lemma t39 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 t38 t6
lemma t40 : Aug 2 4 8 3 8 3 0 := Y 3 1 2 (U t39) t23
lemma t41 : Aug 2 8 8 6 16 0 0 := Y 0 3 3 t40 t40
lemma t42 : Aug 1 2 8 1 6 1 0 := matrix_leaf (by decide)
lemma t43 : Aug 1 2 8 1 6 2 0 := matrix_leaf (by decide)
lemma t44 : Aug 2 2 8 2 3 5 0 := Y 5 1 1 (U t42) (U t43)
lemma t45 : Aug 2 4 8 3 8 4 0 := Y 4 1 2 t39 t44
lemma t46 : Aug 1 2 8 1 5 2 0 := matrix_leaf (by decide)
lemma t47 : Aug 1 2 8 1 5 3 0 := matrix_leaf (by decide)
lemma t48 : Aug 2 2 8 2 4 5 0 := X 4 1 1 t46 t47
lemma t49 : Aug 2 4 8 4 7 3 0 := Y 3 2 2 t44 t48
lemma t50 : Aug 2 8 8 7 15 0 0 := Y 0 3 4 t45 t49
lemma t51 : Aug 4 8 8 13 9 0 0 := X 9 6 7 t41 t50
lemma t52 : Aug 7 8 8 22 0 0 0 := X 0 9 13 t37 t51
lemma t53 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma t54 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 t13 t12
lemma t55 : Aug 2 2 9 2 3 4 0 := Z 0 1 1 t14 t54
lemma t56 : Aug 2 3 9 2 9 4 0 := Y 4 0 2 (U t53) t55
lemma t57 : Aug 1 2 9 1 4 4 0 := matrix_leaf (by decide)
lemma t58 : Aug 2 3 9 3 8 2 0 := Y 2 1 2 (U t57) (U t55)
lemma t59 : Aug 3 4 9 5 6 6 0 := Y 6 2 3 (U t56) (U t58)
lemma t60 : Aug 1 3 9 2 6 1 0 := matrix_leaf (by decide)
lemma t61 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma t62 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma t63 : Aug 2 2 4 1 0 3 1 := Y 3 0 1 (U t62) (U t5)
lemma t64 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma t65 : Aug 2 2 2 0 0 2 2 := X 0 0 0 t64 (V t64)
lemma t66 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 t65 t12
lemma t67 : Aug 2 2 9 2 1 6 0 := Z 0 1 1 t63 t66
lemma t68 : Aug 2 3 9 2 6 6 0 := Y 6 0 2 (U t61) t67
lemma t69 : Aug 3 3 9 4 4 7 0 := X 4 2 2 t60 t68
lemma t70 : Aug 3 5 9 6 8 5 0 := Y 5 2 4 (U t56) t69
lemma t71 : Aug 3 9 9 11 14 0 0 := Y 0 5 6 t59 t70
lemma t72 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U t64)) t28
lemma t73 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma t74 : Aug 2 2 5 0 4 6 0 := X 4 0 0 t73 t73
lemma t75 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 t72 t74
lemma t76 : Aug 2 2 9 2 2 5 0 := Z 0 1 1 t14 t66
lemma t77 : Aug 2 4 9 2 13 5 0 := Y 5 0 2 (U t75) t76
lemma t78 : Aug 2 3 4 1 0 3 2 := Y 3 0 1 (U t62) t63
lemma t79 : Aug 2 3 3 2 0 1 1 := Y 1 1 1 (U t30) t31
lemma t80 : Aug 2 3 5 2 3 1 1 := Z 1 0 2 (V t28) t79
lemma t81 : Aug 2 3 9 3 3 4 0 := Z 0 1 2 t78 t80
lemma t82 : Aug 2 5 9 5 5 2 0 := Y 2 2 3 t76 t81
lemma t83 : Aug 2 9 9 7 18 0 0 := Y 0 2 5 t77 t82
lemma t84 : Aug 4 9 9 14 11 0 0 := X 11 7 7 t83 t83
lemma t85 : Aug 7 9 9 25 0 0 0 := X 0 11 14 t71 t84
lemma t86 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U t29)) (V t28)
lemma t87 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V t28) t86
lemma t88 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U t30) t33
lemma t89 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V t28) t88
lemma t90 : Aug 2 3 10 3 9 1 0 := Z 0 0 3 t87 t89
lemma t91 : Aug 1 3 10 0 12 6 0 := matrix_leaf (by decide)
lemma t92 : Aug 3 3 10 3 7 9 0 := Y 9 0 3 (U t91) (U t90)
lemma t93 : Aug 3 5 10 6 8 6 0 := Y 6 3 3 (U t90) t92
lemma t94 : Aug 3 10 10 12 16 0 0 := Y 0 6 6 t93 t93
lemma t95 : Aug 2 2 10 2 2 6 0 := Z 0 1 1 t66 t66
lemma t96 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma t97 : Aug 2 3 10 2 8 6 0 := Y 6 0 2 (U t96) t95
lemma t98 : Aug 2 5 10 4 10 4 0 := Y 4 2 2 t95 t97
lemma t99 : Aug 2 10 10 8 20 0 0 := Y 0 4 4 t98 t98
lemma t100 : Aug 4 10 10 16 12 0 0 := X 12 8 8 t99 t99
lemma t101 : Aug 7 10 10 28 0 0 0 := X 0 12 16 t94 t100
lemma t102 : Aug 1 7 15 0 21 12 0 := matrix_leaf (by decide)
lemma t103 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma t104 : Aug 2 3 3 0 0 3 3 := X 0 0 0 (V t103) t103
lemma t105 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 t104 t32
lemma t106 : Aug 2 3 8 2 3 4 1 := Z 1 1 1 t78 t32
lemma t107 : Aug 2 3 15 3 6 8 0 := Z 0 1 2 t105 t106
lemma t108 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U t9)) t13
lemma t109 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 t108 t14
lemma t110 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 t65 t13
lemma t111 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 t110 t14
lemma t112 : Aug 2 2 15 2 4 9 0 := Z 0 1 1 t109 t111
lemma t113 : Aug 2 4 15 4 8 7 0 := Y 7 2 2 t112 t112
lemma t114 : Aug 2 7 15 7 14 4 0 := Y 4 3 4 t107 t113
lemma t115 : Aug 3 7 15 7 14 16 0 := X 14 0 7 t102 t114
lemma t116 : Aug 4 7 15 14 7 8 0 := X 7 7 7 t114 t114
lemma t117 : Aug 7 7 15 21 0 24 0 := X 0 7 14 t115 t116
lemma t118 : Aug 1 8 15 0 24 12 0 := matrix_leaf (by decide)
lemma t119 : Aug 2 8 15 8 16 3 0 := Y 3 4 4 t113 t113
lemma t120 : Aug 3 8 15 8 16 15 0 := X 16 0 8 t118 t119
lemma t121 : Aug 4 8 15 16 8 6 0 := X 8 8 8 t119 t119
lemma t122 : Aug 7 8 15 24 0 21 0 := X 0 8 16 t120 t121
lemma t123 : Aug 7 15 15 45 0 0 0 := Y 0 21 24 t117 t122
lemma t124 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma t125 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U t124)) (V t28)
lemma t126 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V t28) (V t28)
lemma t127 : Aug 2 3 7 0 11 0 3 := Z 3 0 0 t125 t126
lemma t128 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U t30)) (V t28)
lemma t129 : Aug 2 3 7 1 9 0 2 := Z 2 1 0 t128 t126
lemma t130 : Aug 2 3 14 1 20 0 2 := Z 2 0 1 t127 t129
lemma t131 : Aug 2 3 14 2 18 0 1 := Z 1 1 1 t129 t129
lemma t132 : Aug 2 3 28 3 38 0 0 := Z 0 1 2 t130 t131
lemma t133 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V t28) t126
lemma t134 : Aug 2 3 8 0 12 0 3 := Z 3 0 0 t126 t126
lemma t135 : Aug 2 3 14 0 21 0 3 := Z 3 0 0 t133 t134
lemma t136 : Aug 1 2 14 0 6 11 0 := matrix_leaf (by decide)
lemma t137 : Aug 2 2 14 2 4 8 0 := Z 0 1 1 t109 t109
lemma t138 : Aug 2 3 14 2 19 4 0 := Y 4 0 2 (U t136) (U t137)
lemma t139 : Aug 3 4 14 2 4 19 3 := Y 19 0 2 (U t135) (U t138)
lemma t140 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 t13 t13
lemma t141 : Aug 2 2 7 0 3 4 2 := Z 2 0 0 t108 t140
lemma t142 : Aug 2 2 14 1 5 8 1 := Z 1 0 1 t141 t109
lemma t143 : Aug 2 3 14 1 19 5 1 := Y 5 0 1 (U t136) (U t142)
lemma t144 : Aug 3 4 14 3 5 17 2 := Y 17 1 2 (U t143) (U t131)
lemma t145 : Aug 3 4 28 5 9 36 0 := Z 0 2 3 t139 t144
lemma t146 : Aug 3 6 28 8 9 33 0 := Y 33 3 5 (U t132) t145
lemma t147 : Aug 3 8 28 10 18 31 0 := Y 31 5 5 t145 t145
lemma t148 : Aug 3 14 28 18 27 23 0 := Y 23 8 10 t146 t147
lemma t149 : Aug 1 2 28 0 12 22 0 := matrix_leaf (by decide)
lemma t150 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma t151 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma t152 : Aug 2 2 3 0 0 3 2 := X 0 0 0 t150 t151
lemma t153 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V t152) (V t28)
lemma t154 : Aug 2 3 7 0 6 3 3 := Z 3 0 0 t86 t153
lemma t155 : Aug 2 3 7 1 6 2 2 := Z 2 0 1 t86 t32
lemma t156 : Aug 2 3 14 1 12 5 2 := Z 2 0 1 t154 t155
lemma t157 : Aug 2 3 14 2 12 4 1 := Z 1 1 1 t155 t155
lemma t158 : Aug 2 3 28 3 24 9 0 := Z 0 1 2 t156 t157
lemma t159 : Aug 2 4 28 3 46 9 0 := Y 9 0 3 (U t149) t158
lemma t160 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 t152 t110
lemma t161 : Aug 2 2 14 0 2 12 2 := Z 2 0 0 t160 t160
lemma t162 : Aug 2 4 14 0 4 12 4 := Y 12 0 0 t161 t161
lemma t163 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma t164 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma t165 : Aug 2 2 7 1 0 6 1 := Y 6 0 1 (U t163) (U t164)
lemma t166 : Aug 2 2 14 1 1 12 1 := Z 1 0 1 t160 t165
lemma t167 : Aug 2 4 14 2 2 11 2 := Y 11 1 1 t166 t166
lemma t168 : Aug 4 4 14 2 2 23 6 := X 2 0 2 t162 t167
lemma t169 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 t152 t14
lemma t170 : Aug 2 2 14 1 2 11 1 := Z 1 0 1 t160 t169
lemma t171 : Aug 2 2 14 2 2 10 0 := Z 0 1 1 t169 t169
lemma t172 : Aug 2 4 14 3 4 9 1 := Y 9 1 2 t170 t171
lemma t173 : Aug 4 4 14 6 1 18 2 := X 1 3 3 t172 t172
lemma t174 : Aug 4 4 28 8 3 41 0 := Z 0 2 6 t168 t173
lemma t175 : Aug 4 6 28 11 12 38 0 := Y 38 3 8 (U t159) t174
lemma t176 : Aug 4 8 28 16 6 33 0 := Y 33 8 8 t174 t174
lemma t177 : Aug 4 14 28 27 18 22 0 := Y 22 11 16 t175 t176
lemma t178 : Aug 7 14 28 45 0 45 0 := X 0 18 27 t148 t177
lemma t179 : Aug 7 28 28 90 0 0 0 := Y 0 45 45 t178 t178
lemma t180 : Aug 3 4 4 0 0 6 6 := Z 6 0 0 (V (U t126)) (V (U t126))
lemma t181 : Aug 3 4 6 0 0 9 6 := Z 6 0 0 (V (U t126)) t180
lemma t182 : Aug 3 4 10 0 0 15 6 := Z 6 0 0 t180 t181
lemma t183 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U t64)) (V (U t65))
lemma t184 : Aug 2 3 4 1 5 1 1 := Z 1 0 1 (V (U t183)) (V t12)
lemma t185 : Aug 3 4 4 1 1 4 5 := Z 5 0 1 (V (U t126)) (V (U t184))
lemma t186 : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U t126)) t185
lemma t187 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma t188 : Aug 2 3 3 0 3 2 2 := Z 2 0 0 (V (U t187)) (V t108)
lemma t189 : Aug 2 3 3 0 6 0 2 := Z 2 0 0 (V (U t187)) (V (U t183))
lemma t190 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 t188 t189
lemma t191 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U t133) (U t190)
lemma t192 : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U t133)) (V t191)
lemma t193 : Aug 3 6 10 1 3 14 7 := Z 7 1 0 (V t186) (V t192)
lemma t194 : Aug 3 10 10 1 3 13 14 := Z 14 0 1 (V t182) (V t193)
lemma t195 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U t65)) (V (U t65))
lemma t196 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U t152)) (V (U t152))
lemma t197 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V t195) (V t196)
lemma t198 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (V (U t104)) (V (U t104))
lemma t199 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 (V (U t196)) (V t198)
lemma t200 : Aug 4 5 5 0 0 10 10 := Z 10 0 0 (V (U t197)) (V (U t199))
lemma t201 : Aug 4 5 10 0 0 20 10 := Z 10 0 0 t200 t200
lemma t202 : Aug 2 4 4 0 8 0 4 := Z 4 0 0 (V t195) (V t195)
lemma t203 : Aug 3 4 4 2 6 0 3 := Z 3 1 1 (V (U t7)) (V (U t7))
lemma t204 : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U t202)) (V (U t203))
lemma t205 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 (V t195) (V t7)
lemma t206 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma t207 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V t38) (V (U t72))
lemma t208 : Aug 3 4 4 0 8 1 5 := X 8 0 0 t206 t207
lemma t209 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U t202)) (V (U t208))
lemma t210 : Aug 4 5 6 1 1 11 8 := Z 8 1 0 (V (U t205)) (V t209)
lemma t211 : Aug 4 5 10 3 1 17 6 := Z 6 2 1 (V t204) t210
lemma t212 : Aug 4 10 10 3 1 16 17 := Z 17 0 3 (V t201) (V t211)
lemma t213 : Aug 7 10 10 4 0 30 30 := X 0 1 3 t194 (V t212)
lemma t214 : Aug 7 10 20 8 0 60 26 := Z 26 4 4 t213 t213
lemma t215 : Aug 7 20 20 16 0 52 52 := Z 52 8 8 (V t214) (V t214)
lemma t216 : Aug 7 20 40 32 0 104 36 := Z 36 16 16 t215 t215
lemma t217 : Aug 7 40 40 64 0 72 72 := Z 72 32 32 (V t216) (V t216)
lemma t218 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V t183) (V t183)
lemma t219 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma t220 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma t221 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U t220) (U t86)
lemma t222 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U t219)) t221
lemma t223 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U t218)) (V t222)
lemma t224 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma t225 : Aug 2 3 3 0 3 0 4 := Z 4 0 0 (V (U t224)) (V t183)
lemma t226 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U t225)) (V t221)
lemma t227 : Aug 3 5 6 0 2 6 9 := Z 9 0 0 (V t226) (V t226)
lemma t228 : Aug 3 5 10 1 3 9 8 := Z 8 1 0 (V t223) t227
lemma t229 : Aug 2 4 4 0 10 0 3 := Z 3 0 0 (V (U t72)) (V (U t72))
lemma t230 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma t231 : Aug 3 4 4 1 9 0 3 := X 9 1 0 t230 t229
lemma t232 : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U t229)) (V (U t231))
lemma t233 : Aug 2 3 4 1 2 3 1 := Z 1 0 1 (V t108) (V t12)
lemma t234 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V t195) (V t233)
lemma t235 : Aug 4 5 6 2 1 12 5 := Z 5 1 1 (V (U t234)) (V t232)
lemma t236 : Aug 4 5 10 3 1 21 4 := Z 4 1 2 (V t232) t235
lemma t237 : Aug 5 7 10 4 30 0 12 := Y 0 1 3 (U t228) (U t236)
lemma t238 : Aug 4 4 4 0 0 8 8 := Z 8 0 0 (V (U t202)) (V (U t202))
lemma t239 : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U t180)) (V (U t238))
lemma t240 : Aug 3 4 4 0 8 0 6 := Z 6 0 0 (V (U t196)) (V (U t196))
lemma t241 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U t240)) (V (U t240))
lemma t242 : Aug 4 6 7 0 21 14 0 := Z 0 0 0 (V (U t181)) (V (U t241))
lemma t243 : Aug 4 7 10 0 35 0 14 := Z 14 0 0 (V t239) (V t242)
lemma t244 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V t152) t104
lemma t245 : Aug 2 3 3 1 0 2 2 := Z 2 0 1 (V (U t29)) (V t31)
lemma t246 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V t152) t245
lemma t247 : Aug 2 5 6 1 0 5 4 := Z 4 0 1 (V t244) (V t246)
lemma t248 : Aug 2 6 10 2 0 8 4 := Z 4 1 1 (V t247) (V t247)
lemma t249 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 t65 t65
lemma t250 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U t249)) (V t126)
lemma t251 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U t65)) t28
lemma t252 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V t251) (V t250)
lemma t253 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V t250) t252
lemma t254 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V t108) t188
lemma t255 : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U t74)) (V t254)
lemma t256 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U t152)) (V t189)
lemma t257 : Aug 2 5 5 0 15 0 4 := Z 4 0 0 (V (U t74)) (V t256)
lemma t258 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 t255 t257
lemma t259 : Aug 4 5 10 0 25 2 9 := X 25 0 0 t253 t258
lemma t260 : Aug 5 6 10 0 2 25 14 := Y 25 0 0 (U t253) (U t259)
lemma t261 : Aug 6 7 10 2 33 0 18 := Y 0 2 0 (U t248) (U t260)
lemma t262 : Aug 7 10 10 2 0 32 33 := Z 33 0 2 (V (U t243)) (V (U t261))
lemma t263 : Aug 7 10 15 6 0 45 28 := Z 28 4 2 (V (U t237)) (V t262)
lemma t264 : Aug 7 15 20 12 0 56 39 := Z 39 6 6 (V t263) (V t263)
lemma t265 : Aug 7 20 25 20 0 65 48 := Z 48 8 12 (V t214) (V t264)
lemma t266 : Aug 7 25 40 40 0 96 45 := Z 45 20 20 (V t265) (V t265)
lemma t267 : Aug 7 40 45 72 0 81 64 := Z 64 32 40 (V t216) (V t266)
lemma t268 : Aug 7 40 85 136 0 153 0 := Z 0 64 72 t217 t267
lemma t269 : Aug 7 20 45 36 0 117 32 := Z 32 16 20 t215 t265
lemma t270 : Aug 2 2 5 0 0 5 2 := Z 2 0 0 t65 t152
lemma t271 : Aug 2 5 5 1 0 4 4 := Z 4 0 1 (V t270) (V t246)
lemma t272 : Aug 2 2 5 1 0 4 1 := Z 1 0 1 t65 t31
lemma t273 : Aug 2 5 5 2 0 3 3 := Z 3 1 1 (V t272) (V t246)
lemma t274 : Aug 2 5 10 3 0 7 2 := Z 2 1 2 t271 t273
lemma t275 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U t152)) (V t225)
lemma t276 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U t220) (U t188)
lemma t277 : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U t188)) (V t276)
lemma t278 : Aug 3 5 5 0 10 3 6 := Z 6 0 0 (V (U t275)) (V t277)
lemma t279 : Aug 3 3 3 0 0 3 6 := Z 6 0 0 (V (U t2)) (V (U t189))
lemma t280 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U t104)) (V (U t279))
lemma t281 : Aug 3 5 5 0 15 0 6 := Z 6 0 0 (V (U t275)) (V (U t280))
lemma t282 : Aug 3 5 10 0 25 3 6 := Z 6 0 0 t278 t281
lemma t283 : Aug 5 5 10 0 3 25 11 := Y 25 0 0 (U t253) (U t282)
lemma t284 : Aug 5 7 10 3 32 0 13 := Y 0 3 0 (U t274) (U t283)
lemma t285 : Aug 3 6 6 0 0 9 9 := Z 9 0 0 (V (U t133)) (V t181)
lemma t286 : Aug 3 4 6 0 12 0 6 := Z 6 0 0 (V t198) (V t198)
lemma t287 : Aug 4 6 6 0 0 12 12 := Z 12 0 0 (V (U t286)) (V (U t286))
lemma t288 : Aug 6 6 7 0 21 21 0 := Z 0 0 0 (V (U t285)) (V (U t287))
lemma t289 : Aug 6 7 10 0 35 0 21 := Z 21 0 0 (V (U t242)) (V t288)
lemma t290 : Aug 7 10 11 3 0 34 32 := Z 32 3 0 (V (U t284)) (V (U t289))
lemma t291 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U t225)) (V t279)
lemma t292 : Aug 3 5 6 0 0 6 10 := Z 10 0 0 (V t291) (V t291)
lemma t293 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V t279) (V t221)
lemma t294 : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U t187)) (V (U t33))
lemma t295 : Aug 3 3 3 3 0 0 2 := Z 2 1 2 (V (U t219)) (V (U t294))
lemma t296 : Aug 3 3 6 3 0 8 0 := Z 0 0 3 (V t279) (V t295)
lemma t297 : Aug 3 6 6 3 1 3 8 := Z 8 0 3 (V t293) (V t296)
lemma t298 : Aug 3 6 11 3 1 18 3 := Z 3 0 3 (V t292) (V t297)
lemma t299 : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V t72) (V t72)
lemma t300 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V t13) (V t13)
lemma t301 : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V t300) (V t195)
lemma t302 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U t299) (U t301)
lemma t303 : Aug 4 4 6 0 1 14 6 := Z 6 0 0 (V (U t299)) (V t302)
lemma t304 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U t108)) (V (U t108))
lemma t305 : Aug 3 4 6 1 13 1 3 := Z 3 0 1 (V (U t304)) t231
lemma t306 : Aug 4 6 7 1 2 9 13 := Z 13 1 0 (V (U t305)) (V t303)
lemma t307 : Aug 4 6 11 1 3 15 13 := Z 13 0 1 (V t303) t306
lemma t308 : Aug 6 7 11 4 33 0 16 := Y 0 3 1 (U t298) (U t307)
lemma t309 : Aug 7 11 12 8 0 32 29 := Z 29 4 4 (V (U t308)) (V (U t308))
lemma t310 : Aug 7 11 22 11 0 64 26 := Z 26 3 8 (V t290) t309
lemma t311 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V t249) (V t78)
lemma t312 : Aug 2 4 10 2 0 8 2 := Z 2 1 1 t311 t311
lemma t313 : Aug 4 7 10 2 33 0 11 := Y 0 2 0 (U t312) t259
lemma t314 : Aug 7 8 10 2 0 33 25 := Y 33 0 2 (U t243) (U t313)
lemma t315 : Aug 7 10 14 2 0 46 33 := Z 33 0 2 (V (U t289)) (V t314)
lemma t316 : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V t195) (V t6)
lemma t317 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U t202)) (V (U t207))
lemma t318 : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U t316)) (V t317)
lemma t319 : Aug 4 6 7 2 18 11 0 := Z 0 1 1 (V (U t186)) (V (U t318))
lemma t320 : Aug 4 7 12 4 36 0 9 := Z 9 2 2 (V t319) (V t319)
lemma t321 : Aug 7 10 12 4 0 36 31 := Z 31 2 2 (V (U t261)) (V (U t261))
lemma t322 : Aug 7 12 14 8 0 40 32 := Z 32 4 4 (V (U t320)) (V t321)
lemma t323 : Aug 7 14 22 10 0 65 38 := Z 38 2 8 (V t315) (V t322)
lemma t324 : Aug 7 22 25 21 0 64 54 := Z 54 11 10 (V t310) (V t323)
lemma t325 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U t86)) (V (U t86))
lemma t326 : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U t126)) (V t325)
lemma t327 : Aug 3 5 6 0 3 9 6 := Z 6 0 0 (V (U t87)) (V t326)
lemma t328 : Aug 4 5 6 3 0 9 6 := Z 6 1 2 (V (U t205)) (V t204)
lemma t329 : Aug 5 6 7 3 18 12 0 := Z 0 0 3 (V (U t327)) (V (U t328))
lemma t330 : Aug 6 7 11 3 33 0 18 := Z 18 3 0 (V (U t329)) (V t288)
lemma t331 : Aug 7 11 12 6 0 36 30 := Z 30 3 3 (V (U t330)) (V (U t330))
lemma t332 : Aug 6 7 12 0 42 0 21 := Z 21 0 0 (V t288) (V t288)
lemma t333 : Aug 7 12 12 0 0 42 42 := Z 42 0 0 (V (U t332)) (V (U t332))
lemma t334 : Aug 7 12 23 6 0 72 36 := Z 36 6 0 (V t331) t333
lemma t335 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U t128)) t276
lemma t336 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma t337 : Aug 3 3 5 2 1 3 3 := Z 3 2 0 (V (U t294)) t221
lemma t338 : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U t336) (U t337)
lemma t339 : Aug 3 5 7 3 12 6 0 := Z 0 1 2 (V (U t335)) (V t338)
lemma t340 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U t183)) t188
lemma t341 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V t28) t128
lemma t342 : Aug 3 4 5 1 2 6 4 := Y 6 0 1 (U t340) (U t341)
lemma t343 : Aug 2 3 4 2 2 2 0 := Z 0 1 1 (V t12) (V t12)
lemma t344 : Aug 3 4 4 2 6 1 2 := Z 2 0 2 (V (U t304)) (V (U t343))
lemma t345 : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U t202)) (V (U t344))
lemma t346 : Aug 4 5 7 3 12 10 0 := Z 0 1 2 (V (U t342)) (V (U t345))
lemma t347 : Aug 5 7 7 6 16 0 9 := Z 9 3 3 (V (U t339)) (V (U t346))
lemma t348 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma t349 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V t108) (V t108)
lemma t350 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V t108) t349
lemma t351 : Aug 3 3 6 0 3 11 2 := X 3 0 0 t348 t350
lemma t352 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U t86)) (V (U t88))
lemma t353 : Aug 3 4 6 3 7 0 3 := Z 3 0 3 (V t198) (V t352)
lemma t354 : Aug 3 6 7 3 18 5 0 := Z 0 0 3 (V (U t351)) (V t353)
lemma t355 : Aug 6 7 7 3 19 0 18 := Z 18 3 0 (V (U t354)) (V (U t242))
lemma t356 : Aug 7 7 11 9 0 27 13 := Z 13 6 3 (V (U t347)) (V (U t355))
lemma t357 : Aug 7 11 13 12 0 31 24 := Z 24 3 9 (V (U t330)) (V t356)
lemma t358 : Aug 7 7 12 6 0 36 16 := Z 16 3 3 (V (U t355)) (V (U t355))
lemma t359 : Aug 7 12 13 6 0 37 36 := Z 36 0 6 (V (U t332)) (V t358)
lemma t360 : Aug 7 13 23 18 0 60 25 := Z 25 12 6 (V t357) (V t359)
lemma t361 : Aug 7 23 25 24 0 61 54 := Z 54 6 18 (V t334) (V t360)
lemma t362 : Aug 7 25 45 45 0 108 40 := Z 40 21 24 (V t324) (V t361)
lemma t363 : Aug 7 45 45 81 0 72 72 := Z 72 36 45 (V t269) (V t362)
lemma t364 : Aug 7 45 85 153 0 136 0 := Z 0 72 81 (V t267) t363
lemma t365 : Aug 7 85 85 289 0 0 0 := Z 0 136 153 (V t268) (V t364)

theorem aug7 : Aug 7 7 7 19 0 0 0 := t21
theorem span7 : CriticalTensor.Spans 7 7 7 19 := zero_iff_spans.mp aug7
theorem aug8 : Aug 7 8 8 22 0 0 0 := t52
theorem span8 : CriticalTensor.Spans 7 8 8 22 := zero_iff_spans.mp aug8
theorem aug9 : Aug 7 9 9 25 0 0 0 := t85
theorem span9 : CriticalTensor.Spans 7 9 9 25 := zero_iff_spans.mp aug9
theorem aug10 : Aug 7 10 10 28 0 0 0 := t101
theorem span10 : CriticalTensor.Spans 7 10 10 28 := zero_iff_spans.mp aug10
theorem aug15 : Aug 7 15 15 45 0 0 0 := t123
theorem span15 : CriticalTensor.Spans 7 15 15 45 := zero_iff_spans.mp aug15
theorem aug28 : Aug 7 28 28 90 0 0 0 := t179
theorem span28 : CriticalTensor.Spans 7 28 28 90 := zero_iff_spans.mp aug28
theorem aug85 : Aug 7 85 85 289 0 0 0 := t365
theorem span85 : CriticalTensor.Spans 7 85 85 289 := zero_iff_spans.mp aug85

end SevenSeeds

/- # A width-two border for seven factors

A five-coordinate starting configuration uses nine incoming points.
Two further coordinates use seven points and a single extra coordinate
uses four. All three constructions use the same seven pairs of exterior
directions. The helper lemmas for transporting and combining blocks are
adapted from Matt Dorman's six-slice construction. Each small matrix is
checked by an explicit right inverse modulo two, then lifted to ℂ.
-/

namespace CriticalTensor.SevenBorder

def outsideOnly {D : Type} (f : Fin 2 → ℂ) : Fin 2 ⊕ D → ℂ := Sum.elim f (fun _ => 0)
def insideOnly {D : Type} (f : D → ℂ) : Fin 2 ⊕ D → ℂ := Sum.elim (fun _ => 0) f
def edge {D : Type} : (Fin 2 ⊕ D) → (Fin 2 ⊕ D) → Prop
  | Sum.inr _, Sum.inr _ => False
  | _, _ => True

def Holds {D W X N Q : Type} [Fintype X] [Fintype N] [Fintype Q]
    (a b : X → (Fin 2 ⊕ D) → ℂ) (c : X → W → ℂ)
    (ai bi : N → D → ℂ) (ci : N → W → ℂ)
    (aq bq : Q → (Fin 2 ⊕ D) → ℂ) : Prop :=
  ∀ T : (Fin 2 ⊕ D) → (Fin 2 ⊕ D) → W → ℂ,
    ∃ u v : X → (Fin 2 ⊕ D) → ℂ, ∃ w : X → W → ℂ,
      ∃ ui vi : N → Fin 2 → ℂ, ∃ wq : Q → W → ℂ, ∀ i j k, edge i j →
        T i j k =
          (∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) + a t i * (b t j * w t k))) +
          (∑ t, (outsideOnly (ui t) i * (insideOnly (bi t) j * ci t k) +
            insideOnly (ai t) i * (outsideOnly (vi t) j * ci t k))) +
          ∑ t, aq t i * (bq t j * wq t k)

/-- The exterior part of one group of slices. The points in X have three
free factors. Points in N lie in the inner block, and those in Q contribute
only their third-factor variations to this pencil. -/
def PencilFor (D W X N Q : Type) [Fintype X] [Fintype N] [Fintype Q] : Prop :=
  ∃ a b : X → (Fin 2 ⊕ D) → ℂ, ∃ c : X → W → ℂ,
    ∃ ai bi : N → D → ℂ, ∃ ci : N → W → ℂ,
    ∃ aq bq : Q → (Fin 2 ⊕ D) → ℂ, Holds a b c ai bi ci aq bq

end CriticalTensor.SevenBorder

namespace CriticalTensor.SevenBorder

lemma pencil_transport {D W X N Q E Y S R : Type} [Fintype X] [Fintype N] [Fintype Q]
    [Fintype Y] [Fintype S] [Fintype R] (ed : E ≃ D) (ex : Y ≃ X) (en : S ≃ N) (eq : R ≃ Q)
    (h : PencilFor D W X N Q) : PencilFor E W Y S R := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hs⟩ := h
  let ez := Equiv.sumCongr (Equiv.refl (Fin 2)) ed
  have ho (f : Fin 2 → ℂ) (i : Fin 2 ⊕ E) : outsideOnly f (ez i) = outsideOnly f i := by
    cases i <;> rfl
  have hi (f : D → ℂ) (i : Fin 2 ⊕ E) :
      insideOnly f (ez i) = insideOnly (fun s => f (ed s)) i := by cases i <;> rfl
  refine ⟨fun y i => a (ex y) (ez i),fun y i => b (ex y) (ez i),fun y => c (ex y),
    fun z i => ai (en z) (ed i),fun z i => bi (en z) (ed i),fun z => ci (en z),
    fun z i => aq (eq z) (ez i),fun z i => bq (eq z) (ez i),?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hT⟩ := hs fun i j k => T (ez.symm i) (ez.symm j) k
  refine ⟨fun t i => u (ex t) (ez i),fun t j => v (ex t) (ez j),fun t => w (ex t),
    fun t => ui (en t),fun t => vi (en t),fun t => wq (eq t),?_⟩
  intro i j k he
  have hh : edge (ez i) (ez j) := by cases i <;> cases j <;> exact he
  have hT := hT (ez i) (ez j) k hh
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hT
  rw [hT]
  congr 1
  · congr 1
    · exact (ex.sum_comp (fun z => u z (ez i) * (b z (ez j) * c z k) +
        a z (ez i) * (v z (ez j) * c z k) + a z (ez i) * (b z (ez j) * w z k))).symm
    · have hsum := en.sum_comp (fun z => outsideOnly (ui z) (ez i) * (insideOnly (bi z) (ez j) * ci z k) +
        insideOnly (ai z) (ez i) * (outsideOnly (vi z) (ez j) * ci z k))
      simpa only [ho,hi] using hsum.symm
  · exact (eq.sum_comp (fun z => aq z (ez i) * (bq z (ez j) * wq z k))).symm

end CriticalTensor.SevenBorder

namespace CriticalTensor.SevenBorder.Pencils

abbrev Coord (D : Type) := Fin 2 ⊕ D
abbrev Rows (D W : Type) := {z : Coord D × Coord D × W // edge z.1 z.2.1}
abbrev Cols (D W X N Q : Type) :=
  (X × (Coord D ⊕ (Coord D ⊕ W))) ⊕ ((N × (Fin 2 ⊕ Fin 2)) ⊕ (Q × W))

def matrix {D W X N Q K : Type} [CommRing K] [DecidableEq D] [DecidableEq W]
    (a b : X → Coord D → K) (c : X → W → K)
    (ai bi : N → D → K) (ci : N → W → K) (aq bq : Q → Coord D → K) :
    Matrix (Rows D W) (Cols D W X N Q) K
  | ⟨(i,j,k),_⟩, Sum.inl (t,Sum.inl h) => if h=i then b t j * c t k else 0
  | ⟨(i,j,k),_⟩, Sum.inl (t,Sum.inr (Sum.inl h)) => if h=j then a t i * c t k else 0
  | ⟨(i,j,k),_⟩, Sum.inl (t,Sum.inr (Sum.inr h)) => if h=k then a t i * b t j else 0
  | ⟨(i,j,k),_⟩, Sum.inr (Sum.inl (t,Sum.inl h)) =>
      if Sum.inl h=i then j.elim (fun _ => 0) (bi t) * ci t k else 0
  | ⟨(i,j,k),_⟩, Sum.inr (Sum.inl (t,Sum.inr h)) =>
      if Sum.inl h=j then i.elim (fun _ => 0) (ai t) * ci t k else 0
  | ⟨(i,j,k),_⟩, Sum.inr (Sum.inr (t,h)) => if h=k then aq t i * bq t j else 0

lemma action {D W X N Q : Type} [Fintype W] [Fintype D] [Fintype X] [Fintype N] [Fintype Q] [DecidableEq D] [DecidableEq W]
    (a b : X → Coord D → ℂ) (c : X → W → ℂ) (ai bi : N → D → ℂ) (ci : N → W → ℂ)
    (aq bq : Q → Coord D → ℂ) (y : Cols D W X N Q → ℂ) (i j : Coord D) (k : W) (e : edge i j) :
    (matrix a b c ai bi ci aq bq).mulVec y ⟨(i,j,k),e⟩ =
      (∑ t, (y (Sum.inl (t,Sum.inl i)) * (b t j * c t k) +
        a t i * (y (Sum.inl (t,Sum.inr (Sum.inl j))) * c t k) +
        a t i * (b t j * y (Sum.inl (t,Sum.inr (Sum.inr k)))))) +
      (∑ t, (outsideOnly (fun h => y (Sum.inr (Sum.inl (t,Sum.inl h)))) i * (insideOnly (bi t) j * ci t k) +
        insideOnly (ai t) i * (outsideOnly (fun h => y (Sum.inr (Sum.inl (t,Sum.inr h)))) j * ci t k))) +
      ∑ t, aq t i * (bq t j * y (Sum.inr (Sum.inr (t,k)))) := by
  change (∑ z : Cols D W X N Q, matrix a b c ai bi ci aq bq ⟨(i,j,k),e⟩ z * y z) = _
  cases i <;> cases j <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, matrix, outsideOnly, insideOnly, ite_mul,
      Finset.sum_ite_eq', Finset.sum_add_distrib, mul_assoc, mul_comm, mul_left_comm, add_assoc]

lemma holds_iff {D W X N Q : Type} [Fintype W] [Fintype D] [Fintype X] [Fintype N] [Fintype Q] [DecidableEq D] [DecidableEq W]
    (a b : X → Coord D → ℂ) (c : X → W → ℂ) (ai bi : N → D → ℂ) (ci : N → W → ℂ)
    (aq bq : Q → Coord D → ℂ) :
    Holds a b c ai bi ci aq bq ↔ Function.Surjective (matrix a b c ai bi ci aq bq).mulVec := by
  classical
  constructor
  · intro hh T
    let lift (i j : Coord D) (k : W) := if e : edge i j then T ⟨(i,j,k),e⟩ else 0
    obtain ⟨u,v,w,ui,vi,wq,hT⟩ := hh lift
    let y : Cols D W X N Q → ℂ := Sum.elim (fun z => z.2.elim (u z.1) (Sum.elim (v z.1) (w z.1)))
      (Sum.elim (fun z => z.2.elim (ui z.1) (vi z.1)) (fun z => wq z.1 z.2))
    refine ⟨y, ?_⟩
    funext z
    obtain ⟨⟨i,j,k⟩,e⟩ := z
    exact ((action a b c ai bi ci aq bq y i j k e).trans (hT i j k e).symm).trans (dif_pos e)
  · intro hh T
    obtain ⟨y,hy⟩ := hh fun z => T z.1.1 z.1.2.1 z.1.2.2
    refine ⟨fun t i => y (Sum.inl (t,Sum.inl i)),fun t j => y (Sum.inl (t,Sum.inr (Sum.inl j))),
      fun t k => y (Sum.inl (t,Sum.inr (Sum.inr k))),fun t i => y (Sum.inr (Sum.inl (t,Sum.inl i))),
      fun t j => y (Sum.inr (Sum.inl (t,Sum.inr j))),fun t k => y (Sum.inr (Sum.inr (t,k))),?_⟩
    intro i j k e
    exact (congrFun hy ⟨(i,j,k),e⟩).symm.trans (action a b c ai bi ci aq bq y i j k e)

end CriticalTensor.SevenBorder.Pencils


namespace CriticalTensor.SevenBorder.Tiles

/-- The exterior parts of the active points are prescribed so that the same
points can serve an arbitrarily large number of independent interior rows. -/
def Anchored {D Wh X N Q : Type} [Fintype X] [Fintype N] [Fintype Q]
    (A B : X → Fin 2 → ℂ) (C : X → Wh → ℂ) : Prop :=
  ∃ ax bx : X → D → ℂ, ∃ ai bi : N → D → ℂ, ∃ ci : N → Wh → ℂ,
    ∃ aq bq : Q → (Fin 2 ⊕ D) → ℂ,
      Holds (fun t => Sum.elim (A t) (ax t)) (fun t => Sum.elim (B t) (bx t)) C ai bi ci aq bq

def Limb {D Wh X N V : Type} [Fintype X] [Fintype N] [Fintype V] (O : X → Fin 2 → ℂ)
    (C : X → Wh → ℂ) (a : N → D → ℂ) (ci : N → Wh → ℂ) (b : V → D → ℂ) (f : V → Fin 2 → ℂ) : Prop :=
  ∀ T : D → Fin 2 → Wh → ℂ, ∃ u₀ : X → D → ℂ, ∃ u : N → Fin 2 → ℂ, ∃ v : V → Wh → ℂ,
    ∀ i j k, T i j k =
      (∑ t, u₀ t i * (O t j * C t k)) + (∑ t, a t i * (u t j * ci t k)) +
      ∑ t, b t i * (f t j * v t k)

def Paired {D Wh X N V : Type} [Fintype X] [Fintype N] [Fintype V] (A B : X → Fin 2 → ℂ)
    (C : X → Wh → ℂ) : Prop :=
  ∃ ai bi : N → D → ℂ, ∃ ci : N → Wh → ℂ, ∃ aq bq : V → D → ℂ, ∃ f g : V → Fin 2 → ℂ,
    Limb B C ai ci aq f ∧ Limb A C bi ci bq g

lemma to_pencil {D Wh X N Q : Type} [Fintype X] [Fintype N] [Fintype Q]
    {A B : X → Fin 2 → ℂ} {C : X → Wh → ℂ} (h : Anchored (D:=D) (N:=N) (Q:=Q) A B C) :
    PencilFor D Wh X N Q := by
  obtain ⟨ax,bx,ai,bi,ci,aq,bq,hs⟩ := h
  exact ⟨_,_,C,ai,bi,ci,aq,bq,hs⟩

lemma repeat_limb {D Wh X N V : Type} [Fintype X] [Fintype N] [Fintype V]
    {O : X → Fin 2 → ℂ} {C : X → Wh → ℂ} {a : N → D → ℂ} {ci : N → Wh → ℂ}
    {b : V → D → ℂ} {f : V → Fin 2 → ℂ} (L : Type) [Fintype L] [DecidableEq L] (h : Limb O C a ci b f) :
    Limb O C (fun (z : L×N) (i : L×D) => if z.1=i.1 then a z.2 i.2 else 0) (fun z => ci z.2)
      (fun (z : L×V) (i : L×D) => if z.1=i.1 then b z.2 i.2 else 0) (fun z => f z.2) := by
  classical
  intro T
  choose u₀ u v hv using fun l : L => h fun i j k => T (l,i) j k
  refine ⟨fun t i => u₀ i.1 t i.2,fun t => u t.1 t.2,fun t => v t.1 t.2,?_⟩
  rintro ⟨l,i⟩ j k
  simpa [Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel] using hv l i j k

lemma repeat_paired {D Wh X N V : Type} [Fintype X] [Fintype N] [Fintype V]
    {A B : X → Fin 2 → ℂ} {C : X → Wh → ℂ} (L : Type) [Fintype L] [DecidableEq L]
    (h : Paired (D:=D) (N:=N) (V:=V) A B C) : Paired (D:=L×D) (N:=L×N) (V:=L×V) A B C := by
  obtain ⟨ai,bi,ci,aq,bq,f,g,ha,hb⟩ := h
  exact ⟨_,_,_,_,_,_,_,repeat_limb L ha,repeat_limb L hb⟩

lemma append {D E Wh X N Q M V : Type} [Fintype X] [Fintype N] [Fintype Q] [Fintype M] [Fintype V]
    {A B : X → Fin 2 → ℂ} {C : X → Wh → ℂ}
    (base : Anchored (D:=D) (N:=N) (Q:=Q) A B C) (arms : Paired (D:=E) (N:=M) (V:=V) A B C) :
    Anchored (D:=D⊕E) (N:=N⊕M) (Q:=Q⊕(V⊕V)) A B C := by
  obtain ⟨ax,bx,ai,bi,ci,aq,bq,hs⟩ := base
  obtain ⟨al,bl,cl,rl,sl,f,g,hl,hr⟩ := arms
  let lower (z : Fin 2 ⊕ D) : Fin 2 ⊕ (D⊕E) := z.elim Sum.inl (fun i => Sum.inr (Sum.inl i))
  let extend (t : (Fin 2⊕D) → ℂ) : Fin 2 ⊕ (D⊕E) → ℂ :=
    Sum.elim (fun j => t (Sum.inl j)) (Sum.elim (fun j => t (Sum.inr j)) (fun _ => 0))
  let eg (v : E → ℂ) : Fin 2 ⊕ (D⊕E) → ℂ := insideOnly (Sum.elim (fun _ => 0) v)
  refine ⟨fun t => Sum.elim (ax t) (fun _ => 0),fun t => Sum.elim (bx t) (fun _ => 0),
    Sum.elim (fun t => Sum.elim (ai t) (fun _ => 0)) (fun t => Sum.elim (fun _ => 0) (al t)),
    Sum.elim (fun t => Sum.elim (bi t) (fun _ => 0)) (fun t => Sum.elim (fun _ => 0) (bl t)),Sum.elim ci cl,
    Sum.elim (fun t => extend (aq t)) (Sum.elim (fun t => eg (rl t)) (fun t => outsideOnly (g t))),
    Sum.elim (fun t => extend (bq t)) (Sum.elim (fun t => outsideOnly (f t)) (fun t => eg (sl t))),?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hb⟩ := hs fun i j k => T (lower i) (lower j) k
  obtain ⟨y,l,t,hy⟩ := hl fun i j k => T (Sum.inr (Sum.inr i)) (Sum.inl j) k
  obtain ⟨z,r,s,hz⟩ := hr fun j i k => T (Sum.inl i) (Sum.inr (Sum.inr j)) k
  let join (v : (Fin 2⊕D) → ℂ) (r : E → ℂ) : Fin 2 ⊕ (D⊕E) → ℂ :=
    Sum.elim (fun i => v (Sum.inl i)) (Sum.elim (fun i => v (Sum.inr i)) r)
  refine ⟨fun t => join (u t) (y t),fun t => join (v t) (z t),w,Sum.elim ui r,Sum.elim vi l,
    Sum.elim wq (Sum.elim t s),?_⟩
  rintro (i|i) (j|j) k he
  · simpa [lower,extend,eg,join,insideOnly,outsideOnly,Fintype.sum_sum_type] using (hb (Sum.inl i) (Sum.inl j) k (by trivial))
  · cases j with
    | inl j => simpa [lower,extend,eg,join,insideOnly,outsideOnly,Fintype.sum_sum_type] using (hb (Sum.inl i) (Sum.inr j) k (by trivial))
    | inr j => simpa [extend,eg,join,insideOnly,outsideOnly,Fintype.sum_sum_type,mul_comm,mul_assoc,mul_left_comm] using hz j i k
  · cases i with
    | inl i => simpa [lower,extend,eg,join,insideOnly,outsideOnly,Fintype.sum_sum_type] using (hb (Sum.inr i) (Sum.inl j) k (by trivial))
    | inr i => simpa [extend,eg,join,insideOnly,outsideOnly,Fintype.sum_sum_type] using hy i j k
  · exact False.elim he

end CriticalTensor.SevenBorder.Tiles


namespace CriticalTensor.SevenBorder.Binary

def intBit (b : Bool) : ℤ := if b then 1 else 0
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma cast_intBit (b : Bool) : ((intBit b : ℤ) : ZMod 2) = fieldBit b := by cases b <;> rfl

lemma fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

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

end CriticalTensor.SevenBorder.Binary

namespace CriticalTensor.SevenBorder.Cells

def prodFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A×B ≃ Fin (a*b) :=
  (ea.prodCongr eb).trans finProdFinEquiv
def sumFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A⊕B ≃ Fin (a+b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv

/-- Row order is the two outer rows followed by the two outer columns in
each interior row. The third index varies fastest. -/
def rowEquiv (d w : ℕ) : Pencils.Rows (Fin d) (Fin w) ≃ Fin (2*((2+d)*w)+d*(2*w)) :=
  let e : Pencils.Rows (Fin d) (Fin w) ≃ (Fin 2 × Pencils.Coord (Fin d) × Fin w) ⊕ (Fin d × Fin 2 × Fin w) :=
    { toFun := fun z => match z with
        | ⟨(Sum.inl i,j,k),_⟩ => Sum.inl (i,j,k)
        | ⟨(Sum.inr i,Sum.inl j,k),_⟩ => Sum.inr (i,j,k)
        | ⟨(Sum.inr _,Sum.inr _,_),h⟩ => False.elim h
      invFun := Sum.elim (fun z => ⟨(Sum.inl z.1,z.2.1,z.2.2),by cases z.2.1 <;> trivial⟩)
        (fun z => ⟨(Sum.inr z.1,Sum.inl z.2.1,z.2.2),by trivial⟩)
      left_inv := by rintro ⟨⟨i,j,k⟩,h⟩; cases i <;> cases j <;> first | rfl | exact False.elim h
      right_inv := by rintro (⟨i,j,k⟩|⟨i,j,k⟩) <;> rfl }
  e.trans (sumFin (prodFin (Equiv.refl _) (prodFin finSumFinEquiv (Equiv.refl _)))
    (prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))))

def colEquiv (d w x n q : ℕ) : Pencils.Cols (Fin d) (Fin w) (Fin x) (Fin n) (Fin q) ≃
    Fin (x*((2+d)+((2+d)+w))+(n*(2+2)+q*w)) :=
  sumFin (prodFin (Equiv.refl _) (sumFin finSumFinEquiv (sumFin finSumFinEquiv (Equiv.refl _))))
    (sumFin (prodFin (Equiv.refl _) finSumFinEquiv) (prodFin (Equiv.refl _) (Equiv.refl _)))

end CriticalTensor.SevenBorder.Cells


namespace CriticalTensor.SevenBorder.Cells

open CriticalTensor.SevenBorder.Pencils CriticalTensor.SevenBorder.Tiles

def mask {s d : ℕ} (data : Array ℕ) (t : Fin s) (k : Fin d) : ℤ :=
  Binary.intBit ((data[t.val]?.getD 0).testBit k.val)

def outA {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[2, 1, 3, 3, 2, 2, 1]
def outB {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[2, 1, 3, 2, 1, 3, 3]
def basisC {x w : ℕ} (t : Fin x) (k : Fin w) : ℤ := if t.val=k.val then 1 else 0

def Room (d w x n q : ℕ) : Prop :=
  Anchored (D:=Fin d) (N:=Fin n) (Q:=Fin q) (fun (t : Fin x) i => (outA t i : ℂ))
    (fun t j => (outB t j : ℂ)) (fun t (k : Fin w) => (basisC t k : ℂ))

def Wing (d w x n v : ℕ) : Prop :=
  Paired (D:=Fin d) (N:=Fin n) (V:=Fin v) (fun (t : Fin x) i => (outA t i : ℂ))
    (fun t j => (outB t j : ℂ)) (fun t (k : Fin w) => (basisC t k : ℂ))

lemma pencil_cast {D Wh X N Q : Type} [DecidableEq D] [DecidableEq Wh]
    (a b : X → Coord D → ℤ) (c : X → Wh → ℤ) (ai bi : N → D → ℤ) (ci : N → Wh → ℤ)
    (aq bq : Q → Coord D → ℤ) :
    (Pencils.matrix a b c ai bi ci aq bq).map (Int.castRingHom ℂ) =
      Pencils.matrix (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ))
        (fun t i => (ai t i : ℂ)) (fun t i => (bi t i : ℂ)) (fun t i => (ci t i : ℂ))
        (fun t i => (aq t i : ℂ)) (fun t i => (bq t i : ℂ)) := by
  ext ⟨⟨i,j,h⟩,hz⟩ z
  rcases z with ⟨t,e|e|e⟩ | ⟨t,e|e⟩ | ⟨t,e⟩ <;> cases i <;> cases j <;>
    simp only [Pencils.matrix, Matrix.map_apply, Sum.elim_inl,Sum.elim_inr] <;> split <;> simp

lemma certified_room {d w x n q : ℕ} (ax bx : Fin x → Fin d → ℤ)
    (ai bi : Fin n → Fin d → ℤ) (ci : Fin n → Fin w → ℤ) (aq bq : Fin q → Coord (Fin d) → ℤ)
    (h : Function.Surjective ((Pencils.matrix (fun t => Sum.elim (outA t) (ax t))
      (fun t => Sum.elim (outB t) (bx t)) basisC ai bi ci aq bq).map (Int.castRingHom ℂ)).mulVec) :
    Room d w x n q := by
  classical
  refine ⟨fun t i => ax t i,fun t i => bx t i,fun t i => ai t i,fun t i => bi t i,
    fun t k => ci t k,fun t i => aq t i,fun t i => bq t i,?_⟩
  apply (holds_iff _ _ _ _ _ _ _ _).mpr
  rw [pencil_cast] at h
  have he (a : Fin 2 → ℤ) (b : Fin d → ℤ) :
      (fun i => ((Sum.elim a b i : ℤ) : ℂ)) = Sum.elim (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
    funext i
    cases i <;> rfl
  have hOut (op : Fin x → Fin 2 → ℤ) (ip : Fin x → Fin d → ℤ) :
      (fun t i => ((Sum.elim (op t) (ip t) i : ℤ) : ℂ)) =
        (fun t => Sum.elim (fun i => (op t i : ℂ)) (fun i => (ip t i : ℂ))) := by
    funext t
    exact he (op t) (ip t)
  rw [hOut outA ax,hOut outB bx] at h
  exact h

abbrev ArmCols (D Wh X N V : Type) := (X × D) ⊕ ((N × Fin 2) ⊕ (V × Wh))
def armMatrix {D Wh X N V : Type} [DecidableEq D] [DecidableEq Wh] (O : X → Fin 2 → ℤ) (C : X → Wh → ℤ)
    (a : N → D → ℤ) (ci : N → Wh → ℤ) (b : V → D → ℤ) (f : V → Fin 2 → ℤ) :
    Matrix (D × Fin 2 × Wh) (ArmCols D Wh X N V) ℤ
  | (i,j,k),Sum.inl (t,h) => if h=i then O t j*C t k else 0
  | (i,j,k),Sum.inr (Sum.inl (t,h)) => if h=j then a t i*ci t k else 0
  | (i,j,k),Sum.inr (Sum.inr (t,h)) => if h=k then b t i*f t j else 0

lemma certified_limb {D Wh X N V : Type} [Fintype D] [Fintype Wh] [Fintype X] [Fintype N] [Fintype V]
    [DecidableEq D] [DecidableEq Wh] (O : X → Fin 2 → ℤ) (C : X → Wh → ℤ)
    (a : N → D → ℤ) (ci : N → Wh → ℤ) (b : V → D → ℤ) (f : V → Fin 2 → ℤ)
    (h : Function.Surjective ((armMatrix O C a ci b f).map (Int.castRingHom ℂ)).mulVec) :
    Limb (fun t i => (O t i : ℂ)) (fun t k => (C t k : ℂ)) (fun t i => (a t i : ℂ))
      (fun t k => (ci t k : ℂ)) (fun t i => (b t i : ℂ)) (fun t j => (f t j : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := h fun z => T z.1 z.2.1 z.2.2
  refine ⟨fun t i => y (Sum.inl (t,i)),fun t j => y (Sum.inr (Sum.inl (t,j))),
    fun t k => y (Sum.inr (Sum.inr (t,k))),?_⟩
  intro i j k
  refine (congrFun hy (i,j,k)).symm.trans ?_
  change (∑ z : ArmCols D Wh X N V, ((armMatrix O C a ci b f (i,j,k) z : ℤ) : ℂ) * y z) = _
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,armMatrix,apply_ite,Finset.sum_ite_eq',
    mul_comm,mul_assoc,add_assoc]

def armRows (d w : ℕ) : Fin d × Fin 2 × Fin w ≃ Fin (d*(2*w)) :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))
def armCols (d w x n v : ℕ) : ArmCols (Fin d) (Fin w) (Fin x) (Fin n) (Fin v) ≃ Fin (x*d+(n*2+v*w)) :=
  sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) (sumFin (prodFin (Equiv.refl _) (Equiv.refl _))
    (prodFin (Equiv.refl _) (Equiv.refl _)))

end CriticalTensor.SevenBorder.Cells

namespace CriticalTensor.SevenBorder.Cells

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

end CriticalTensor.SevenBorder.Cells
namespace CriticalTensor.SevenBorder.Cells

open Pencils Tiles Binary

private def y : Fin 7 → Fin 5 → ℤ := mask #[2, 0xe, 0x1e, 0x10, 7, 0xc, 2]
private def z : Fin 7 → Fin 5 → ℤ := mask #[0xc, 0x18, 0x1c, 0xd, 0x1b, 0x1f, 1]
private def aIn : Fin 9 → Fin 5 → ℤ := mask #[9, 0x1f, 0x18, 0x13, 0x10, 7, 0x18, 3, 0x10]
private def bIn : Fin 9 → Fin 5 → ℤ := mask #[0xf, 0x16, 6, 0xc, 4, 0xa, 0xe, 0x18, 7]
private def cIn : Fin 9 → Fin 7 → ℤ := mask #[0x49, 0x59, 0x5a, 0x2d, 0x51, 0x7d, 0x1e, 0x72, 0x25]

/-- The core has 168 entries and uses 183 tangent directions. -/
private def M : Matrix (Rows (Fin 5) (Fin 7)) (Cols (Fin 5) (Fin 7) (Fin 7) (Fin 9) (Fin 0)) ℤ :=
  Pencils.matrix (fun t => Sum.elim (outA t) (y t)) (fun t => Sum.elim (outB t) (z t)) basisC
    aIn bIn cIn 0 0

private def roomCols0 : Array ℕ := #[0x810000080, 0x1020000100000000000000, 0x200000000000000000000000000, 0x800000000000000000000000000000, 0x2000000000000000000000000000000000, 0x8000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000, 0x10000000000000002000000000000, 0x800000000000000100000000000000, 0x8000000000000000, 0x400000000000000000, 0x20000000000000000000, 0x1000000000000000000000, 0x80000000000000000000000, 0x800000001020000100000000000000, 0x1000000002040000200000000000000, 0x2000000004080000400000000000000, 0x4000000008100000800000000000000, 0x8000000010200001000000000000000, 0x10000000020400002000000000000000, 0x20000000040800004000000000000000, 0x81000000002, 0x102000000004000000000000, 0x8000000000000000000000000]
private def roomCols1 : Array ℕ := #[0x20000000000000000000000000000, 0x80000000000000000000000000000000, 0x200000000000000000000000000000000000, 0x800000000000000000000000000000000000000, 0x200080020000000000000000000000000002, 0x10004001000000000000000000000000000100, 0x8000, 0x400000, 0x20000000, 0x1000000000, 0x80000000000, 0x100040010000000000000000040800000001, 0x200080020000000000000000081000000002, 0x400100040000000000000000102000000004, 0x800200080000000000000000204000000008, 0x1000400100000000000000000408000000010, 0x2000800200000000000000000810000000020, 0x4001000400000000000000001020000000040, 0x102040000204, 0x204080000408000000000000, 0x810000000000000000000000000, 0x2040000000000000000000000000000, 0x8100000000000000000000000000000000, 0x20400000000000000000000000000000000000]
private def roomCols2 : Array ℕ := #[0x81000000000000000000000000000000000000000, 0x1000400100040000000000000008000000000004, 0x80020008002000000000000000400000000000200, 0x20000000000010000, 0x1000000000000800000, 0x80000000000040000000, 0x4000000000002000000000, 0x200000000000100000000000, 0x20408102040810000081020000102040810000081, 0x40810204081020000102040000204081020000102, 0x81020408102040000204080000408102040000204, 0x102040810204080000408100000810204080000408, 0x204081020408100000810200001020408100000810, 0x408102040810200001020400002040810200001020, 0x810204081020400002040800004081020400002040, 0x4080020400, 0x8100040800000000000000, 0x1000000000000000000000000000, 0x4000000000000000000000000000000, 0x10000000000000000000000000000000000, 0x40000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000, 0x2000000000000000000000000010000000000008, 0x100000000000000000000000000800000000000400]
private def roomCols3 : Array ℕ := #[0x40000000000020000, 0x2000000000001000000, 0x100000000000080000000, 0x8000000000004000000000, 0x400000000000200000000000, 0x20000000000000000001020008100000810004080, 0x40000000000000000002040010200001020008100, 0x80000000000000000004080020400002040010200, 0x100000000000000000008100040800004080020400, 0x200000000000000000010200081000008100040800, 0x400000000000000000020400102000010200081000, 0x800000000000000000040800204000020400102000, 0x408002040010, 0x810004080020000000000000, 0x40000000000000000000000000, 0x100000000000000000000000000000, 0x400000000000000000000000000000000, 0x1000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000, 0x400100040000000000020000000000000, 0x20008002000000000001000000000000000, 0x80000000000000000, 0x4000000000000000000, 0x200000000000000000000]
private def roomCols4 : Array ℕ := #[0x10000000000000000000000, 0x800000000000000000000000, 0x40010004081000408002000000000000, 0x80020008102000810004000000000000, 0x100040010204001020008000000000000, 0x200080020408002040010000000000000, 0x400100040810004080020000000000000, 0x800200081020008100040000000000000, 0x1000400102040010200080000000000000, 0x810204081020, 0x1020408102040000000000000, 0x4080000000000000000000000000, 0x10200000000000000000000000000000, 0x40800000000000000000000000000000000, 0x102000000000000000000000000000000000000, 0x408000000000000000000000000000000000000000, 0x2000800000000000000000040000000000000, 0x100040000000000000000002000000000000000, 0x100000000000000000, 0x8000000000000000000, 0x400000000000000000000, 0x20000000000000000000000, 0x1000000000000000000000000, 0x8102040000000081020408102000000000000]
private def roomCols5 : Array ℕ := #[0x10204080000000102040810204000000000000, 0x20408100000000204081020408000000000000, 0x40810200000000408102040810000000000000, 0x81020400000000810204081020000000000000, 0x102040800000001020408102040000000000000, 0x204081000000002040810204080000000000000, 0x102040, 0x204080000000000000, 0x8100000000000000000000000000, 0x20400000000000000000000000000000, 0x81000000000000000000000000000000000, 0x204000000000000000000000000000000000000, 0x810000000000000000000000000000000000000000, 0x400000000000000000000000000040, 0x20000000000000000000000000002000, 0x100000, 0x8000000, 0x400000000, 0x20000000000, 0x1000000000000, 0x810000000000000000000000004081, 0x1020000000000000000000000008102, 0x2040000000000000000000000010204, 0x4080000000000000000000000020408]
private def roomCols6 : Array ℕ := #[0x8100000000000000000000000040810, 0x10200000000000000000000000081020, 0x20400000000000000000000000102040, 0x24c99324000, 0x49932648000000000000000, 0x4900000000124000000000000000000000000, 0x248000000009200000000000000000000000000, 0x164059b200000, 0x2c80b36400000000000000000, 0x16405901640590164000000000000000000000000, 0xb202c80b202c80b200000000000000000000000000, 0x5ab400000, 0xb56800000000000000000, 0x16805a00000000000000000000000000000000000, 0xb402d0000000000000000000000000000000000000, 0x16ad0000000, 0x2d5a0000000000000000000, 0xb4000000002d00b4000000000000000000000000, 0x5a0000000016805a00000000000000000000000000, 0x510000000, 0xa20000000000000000000, 0x14400000000000000000000000000000000000000, 0xa20000000000000000000000000000000000000000, 0x3e80fa00000]
private def roomCols7 : Array ℕ := #[0x7d01f400000000000000000, 0x1f407d01f4000000000000000000000000, 0xfa03e80fa00000000000000000000000000, 0xf1e3c00000, 0x1e3c7800000000000000000, 0x7801e00000000000000000000000000000000000, 0x3c00f0000000000000000000000000000000000000, 0x1cb9000000000, 0x3972000000000000000000000, 0x7201c8000000000000000000000000, 0x3900e400000000000000000000000000, 0x254a94000, 0x4a9528000000000000000, 0x9400000000000000000000000000000000000000, 0x4a0000000000000000000000000000000000000000]
private def roomCols (i : ℕ) : ℕ := ((#[roomCols0, roomCols1, roomCols2, roomCols3, roomCols4, roomCols5, roomCols6, roomCols7][i/24]?).getD #[])[i%24]?.getD 0

private def roomInv0 : Array ℕ := #[0x70889180b2805e0e2c9324c49216c1d941ca4397340f31, 0x17000000, 0x60015909d9576b829881004aea92b381450ea18004296e, 0x1001100e7c8000000129e004d9480000400002230a, 0x6000180198101ec88080016ef214a1d10100800004250a, 0x60801801981c1ec8b2f0016d7214a1d1010100172c250a, 0x308b21808a980e0492e5b545cc02bc4035ed6b97280b31, 0x10093801308810ceb40124297a06c19970ca4b800409c2, 0x7090d1992b8912a7ac932c0aea27c1c931cac9b2a4808a, 0x10000000000000021c000000008000004c2c2000000e00, 0x6081d1893b8762849893244aea2760893102c99724048a, 0x708ef980d2924006acab25365227a04041bacb97300b4a, 0x1881b981da1d7b80b661006de832b3810803001728252d, 0x308b21808a986c0492e5b545cc02bc4035ed6b97280b31, 0x20000000000000000243, 0x40000000, 0x70015909d9176b808481004aea12b3810902818004276e, 0x1050000000000020000, 0x1088e1812b8250ceac1325c9e022601940ca4b973008ca, 0x7801a18040016548048101009a26125009020000040027, 0x6240000000000000000000000000000000, 0x10092801688d258eb40024a97a24725970c84b801404ae, 0x80000000, 0x70015909d9176b828481004aea12b38111ca818004276e]
private def roomInv1 : Array ℕ := #[0x6081c1896b853584989224caea25d3c93100c997340ba4, 0x1088e1812b8250ceac1325ca7022601940cacb973008ca, 0x7801a18040016548087701009a26127009020000040027, 0x10000000000000000000000000000000000, 0x10889180b2905e0e2c1324c49236c1d840ca4b97342dc0, 0x100000000, 0x10000000000000021c0000000000000020c80000000e00, 0x6081b980f2963b44189225c40831720831004817302eae, 0x10889980b2925e0e2c1324c49236c1d840ca4b97342dc0, 0x1881b981da1d7b8088e5006de832b3a10802001720252d, 0x20000000000000000000000000000000000, 0x81a98182184ec0981200ede830004130000017302403, 0x200000000, 0x7081d0893b876286b493244aea27c48971cac997260b80, 0x6809c91159c08001018ee217170100028180162a24, 0x1088e1812b8250c6ac13258ee222600940cacb973408ca, 0x8888000ea956b4e0ce424449235d3b818c84b97242de4, 0x40000000000000000000000000000000000, 0x70093801309810ce348124297a26c19871ca4b80040d80, 0x217200000, 0x10808980e2d009042c12240000357708582448172222ee, 0x7808d91f2540800100a70202b3c10002818014092e, 0x7088f980b3924e0e2c9324e39036c1d841cacb97302dc0, 0x68089801728975868c642529e021726919c84b800008ee]
private def roomInv2 : Array ℕ := #[0x80000000000000000000000000000000000, 0x6081a98182184ec0989200ede830004031000817300438, 0x6100300000084ec01fe400ede800004001000000500840, 0x22b8c2028482e02be6f81410cb7ff4842f903818b29b7, 0x780999930ec48000010ee206bc410000c18004250a, 0x9c000000000000000000000, 0x52a3f4a95b8b4b86276fa44feab68d0179dce996a72d5a, 0x508b1180ca9239e49264b5c1c402ae4034ef6b97380355, 0x108, 0x60004819993b4ca08080094aea52a183010083bab4ad4a, 0x722ad529f11f45823aee810be6a54cc94c3b82018f0ed9, 0x6081d1893b8762849893244aea27c0893102c99724048a, 0x6000060000e0080380011c01161880070000000268a, 0x52a3f4a95b8b4b86240fa44feab68d0179dce996a72d5a, 0x308b3180ca940b2492e4b5c5cc02ae4035ef6b97280315, 0x200, 0x100000800004000020000024ae08000, 0x70015909d9176b808481004aea12b3810102818004276e, 0x50000000000020000, 0x200000000000000000000000, 0x40000000000000000000000000000, 0x6000200000063240008000040800000001000000100040, 0x400, 0x1000000000040000200000249208000]
private def roomInv3 : Array ℕ := #[0x70015909d9176b828481004aea12b38101ca818004276e, 0x6081c1896b853584989224caea27d3c93100c997340ba4, 0x400000000000000000000000, 0x80000000000000000000000000000, 0x6000200000084260008000040800004001000000100040, 0x800, 0x60004819991b4ca18080014aea52a183010083c934ad4a, 0x10000000000000021c0000000000000000c80000000e00, 0x6081b980f2963b44189225c40835720831004817302eae, 0x800000000000000000000000, 0x100000000000000000000000000000, 0x100000000000000000800000000000000000000800, 0x90a, 0x7090d1992b8912a6ac93240aea27c1c931cac99724008a, 0x7081d0893b876286b493244aea27c48931cac997260b80, 0x6809c91159c08001018ee212b68100028180162a24, 0x1000000000000000000000000, 0x200000000000000000000000000000, 0x400c2720000100000000120000020000100024, 0x2000, 0x1190e1992b815c66b37724e70227c18930cac9973408ca, 0x10808980e2d009042c122400003577083fc848172222ee, 0x7808d91f2540800100a70212b3c10002818014092e, 0x169e000000000000000000000]
private def roomInv4 : Array ℕ := #[0x3f6400000000000000000000000000, 0x60003000400469e0008100840800124001020000000864, 0x300a8823288c40c40af7b1a9e423c18805ef638c182043, 0x800000, 0x30ab4fab638557c2127c80ccee814d497d19ca173c0ed3, 0x500a8e22080062448aee940004337a0005dd638c0a0577, 0x4000000000000000000000, 0x30a3baa2f2963b42940681c208b56e0879ec68173b28dc, 0x508b6f8b23855ec012fc90c8ee015f4935ddea173c0eb7, 4, 0x1696df96e2b8406bacaa0915e8357d483188486530a3ba, 0x30ab4fab638557c2127c80ccee814d497d09ca173c0ed3, 0x20000000000000000, 0x60000e0fa9115fcc8019248e0203dd09003281801005ba, 0x30a3baa2f2963b42940e81c208b56e0879ec68173b28dc, 0x508b6f8b23855fc012fc90c8ee015f4935ddea173c0eb7, 0x6081a98182184ec0989200ede8300040310008173004b8, 0x1000000, 0x12ab05a0ca982706927da5410c8288407d194b96a80b59, 0x6081c1882b091e04989325630a22b8c131028997242780, 0x8000000000000000000000, 0x52a3f4a95b8b4b86141fa44feab68d0179dce996af2d5a, 0x308b21808a982e0492e5b545cc02bc4035ed6b97280b31, 8]
private def roomInv5 : Array ℕ := #[0x7090d1992ba912a7ac932c0aea27c1c931cac9e4a4808a, 0x12ab05a0ca982706927da5410c8288407d394b96a80b59, 0x40000000000000000, 0x6000060000e0080380191c01161880070000004268a, 0x52a3f4a95b8b4b86140fa44feab68d0179dce996af2d5a, 0x308b21808a982c0492e5b545cc02bc4035ed6b97280b31, 0x300a8823288c40c40af7b5a9e423c18805ef638c180fc9, 0x2000000, 0x402a9f2258023546a6efb48604a689c04c3303801b0553, 0x500ae62bc1113b800aefb58ee630ad0905dfe20c1e2f53, 0x10000000000000000000000, 0x30a3baa2f2963b42b41201c208b56e0879ec68173328dc, 0x508b6f8b638977c012fc90c8ee014d4935dfea173c0e93, 0x10, 0x308d21c4aa940e0512ddbd440c13c1ca359f6abdc82de3, 0x402a9f2258023546a6efb48604a689c04c7303801b0553, 0x80000000000000000, 0x60000e0fa9115fcc8019251e0203dd09003281801405ba, 0x30a3baa2f2963b42b43201c208b56e0879ec68173328dc, 0x508b6f8b638973c012fc90c8ee014d4935dfea173c0e93, 0x508b21a2aa940e041265b5440c13c1c834ef6b9b282dc3, 0x4000000, 0x52819a82929a1240349211c708a401805dca4816b30e0a, 0x308b27a3ea182584927c90edec03684034dd6b9b3a08d3]
private def roomInv6 : Array ℕ := #[0x20000000000000000000000, 0x62004e0ba91d70c4927da58de203e30900308181940586, 0x508b6f8b638557c012fc90c8ee014d4935ddea173c0e93, 0x20, 0x308d21c4aab40e0512ddbd440c13c1ca359f6acbc82de3, 0x52819a82929a1240349211c708a401805d4a4816b30e0a, 0x100000000000000000, 0x60060e0fc91151c40021258ce212bc8100428180142330, 0x62004e0ba91d70c4923da58de203e30900308181940586, 0x508b6f8b63855fc012fc90c8ee014d4935ddea173c0e93, 0x6000000000000000008000000000000001000000000040, 0x8000000, 0x622ad529f11f458026ee810be6a54cc96917a2018f00d9, 0x6808899d7244800000270202250900008180060600, 0x40000000000000000000000, 0x222ad529f11f4580266e810be6a54cc96817a2018f0099, 0x6000200000000000008000040000000001000000000040, 0x40, 0x20000100000800000000020000015ce00000, 0x622ad529f11f458026ee810be6a54cc96817a2018f00d9, 0x200000000000000000, 0x6000600000001000008000040000000001000000000000, 0x222ad529f11f458026ee810be6a54cc96817a2018f0099, 0x6000200000001000008000040000000001000000000040]
private def roomInv (i : ℕ) : ℕ := ((#[roomInv0, roomInv1, roomInv2, roomInv3, roomInv4, roomInv5, roomInv6][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma room_rank : Function.Surjective ((M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (M) (rowEquiv 5 7) (colEquiv 5 7 7 9 0) roomCols roomInv
  · decide +kernel
  · decide +kernel
lemma initial : Room 5 7 7 9 0 := certified_room y z aIn bIn cIn 0 0 room_rank
private def X1 : Fin 4 → Fin 7 → ℤ := mask #[0x22, 0x7f, 0x68, 0x74]
private def Y1 : Fin 4 → Fin 1 → ℤ := mask #[1, 1, 1, 1]
private def Z1 : Fin 4 → Fin 1 → ℤ := mask #[1, 1, 1, 1]
private def left1M : Matrix (Fin 1 × Fin 2 × Fin 7) (ArmCols (Fin 1) (Fin 7) (Fin 7) (Fin 4) (Fin 0)) ℤ :=
  armMatrix outB basisC Y1 X1 0 0

private def left1Cols0 : Array ℕ := #[0x80, 2, 0x204, 0x400, 0x10, 0x1020, 0x2040, 0x22, 0x1100, 0x7f, 0x3f80, 0x68, 0x3400, 0x74, 0x3a00]
private def left1Cols (i : ℕ) : ℕ := ((#[left1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def left1Inv0 : Array ℕ := #[0x3a6a, 2, 0x3078, 0x1868, 0x10, 0x82, 0x10ea, 1, 0x1a2, 0x307c, 8, 0x25df, 0xa2, 0x10aa]
private def left1Inv (i : ℕ) : ℕ := ((#[left1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left1_rank : Function.Surjective ((left1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left1M) (armRows 1 7) (armCols 1 7 7 4 0) left1Cols left1Inv
  · decide +kernel
  · decide +kernel
private def right1M : Matrix (Fin 1 × Fin 2 × Fin 7) (ArmCols (Fin 1) (Fin 7) (Fin 7) (Fin 4) (Fin 0)) ℤ :=
  armMatrix outA basisC Z1 X1 0 0

private def right1Cols0 : Array ℕ := #[0x80, 2, 0x204, 0x408, 0x800, 0x1000, 0x40, 0x22, 0x1100, 0x7f, 0x3f80, 0x68, 0x3400, 0x74, 0x3a00]
private def right1Cols (i : ℕ) : ℕ := ((#[right1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def right1Inv0 : Array ℕ := #[0x2ac0, 2, 0x1535, 0x8c2, 0x35f7, 0x82, 0x40, 1, 0x120, 0x1531, 0x8ca, 0x10, 0x20, 0x18ea]
private def right1Inv (i : ℕ) : ℕ := ((#[right1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right1_rank : Function.Surjective ((right1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right1M) (armRows 1 7) (armCols 1 7 7 4 0) right1Cols right1Inv
  · decide +kernel
  · decide +kernel
lemma wing1 : Wing 1 7 7 4 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y1 X1 0 0 left1_rank,
    certified_limb outA basisC Z1 X1 0 0 right1_rank⟩

private def X2 : Fin 7 → Fin 7 → ℤ := mask #[0x2c, 0x23, 0x67, 0x78, 0x38, 0x5a, 0x7e]
private def Y2 : Fin 7 → Fin 2 → ℤ := mask #[1, 1, 2, 2, 3, 3, 2]
private def Z2 : Fin 7 → Fin 2 → ℤ := mask #[1, 2, 3, 1, 3, 3, 1]
private def left2M : Matrix (Fin 2 × Fin 2 × Fin 7) (ArmCols (Fin 2) (Fin 7) (Fin 7) (Fin 7) (Fin 0)) ℤ :=
  armMatrix outB basisC Y2 X2 0 0

private def left2Cols0 : Array ℕ := #[0x80, 0x200000, 2, 0x8000, 0x204, 0x810000, 0x400, 0x1000000, 0x10, 0x40000, 0x1020, 0x4080000, 0x2040, 0x8100000, 0x2c, 0x1600, 0x23, 0x1180, 0x19c000, 0xce00000, 0x1e0000, 0xf000000, 0xe0038, 0x7001c00]
private def left2Cols1 : Array ℕ := #[0x16805a, 0xb402d00, 0x1f8000, 0xfc00000]
private def left2Cols (i : ℕ) : ℕ := ((#[left2Cols0, left2Cols1][i/24]?).getD #[])[i%24]?.getD 0

private def left2Inv0 : Array ℕ := #[0xff33821, 4, 0xff2bc75, 0xc450, 0x100, 0xff23825, 0x69a102b, 1, 0xff03c24, 0xff2bc65, 0x40, 0xf0e110, 0xff23c25, 0x69a002b, 0xc3c2802, 8, 0x4100008, 0x8382a02, 0x200, 0x78ad577, 0xfa2fd75, 2, 0xc300028, 0x4100028]
private def left2Inv1 : Array ℕ := #[0x80, 0x8080082, 0x78add77, 0xfa2dd75]
private def left2Inv (i : ℕ) : ℕ := ((#[left2Inv0, left2Inv1][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left2_rank : Function.Surjective ((left2M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left2M) (armRows 2 7) (armCols 2 7 7 7 0) left2Cols left2Inv
  · decide +kernel
  · decide +kernel
private def right2M : Matrix (Fin 2 × Fin 2 × Fin 7) (ArmCols (Fin 2) (Fin 7) (Fin 7) (Fin 7) (Fin 0)) ℤ :=
  armMatrix outA basisC Z2 X2 0 0

private def right2Cols0 : Array ℕ := #[0x80, 0x200000, 2, 0x8000, 0x204, 0x810000, 0x408, 0x1020000, 0x800, 0x2000000, 0x1000, 0x4000000, 0x40, 0x100000, 0x2c, 0x1600, 0x8c000, 0x4600000, 0x19c067, 0xce03380, 0x78, 0x3c00, 0xe0038, 0x7001c00]
private def right2Cols1 : Array ℕ := #[0x16805a, 0xb402d00, 0x7e, 0x3f00]
private def right2Cols (i : ℕ) : ℕ := ((#[right2Cols0, right2Cols1][i/24]?).getD #[])[i%24]?.getD 0

private def right2Inv0 : Array ℕ := #[0x28df467, 4, 0x4100004, 0x4108454, 0x4005004, 0xc450, 0x1000, 1, 0xc300014, 0x4100014, 0x4108414, 0x100, 0x400, 0x4308114, 0x141f454, 8, 0x6980037, 0x4908b94, 0x5806fc8, 0x140f45c, 0x2000, 2, 0x20802, 0x6980017]
private def right2Inv1 : Array ℕ := #[0x4908b14, 0x200, 0x800, 0xa828502]
private def right2Inv (i : ℕ) : ℕ := ((#[right2Inv0, right2Inv1][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right2_rank : Function.Surjective ((right2M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right2M) (armRows 2 7) (armCols 2 7 7 7 0) right2Cols right2Inv
  · decide +kernel
  · decide +kernel
lemma wing2 : Wing 2 7 7 7 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y2 X2 0 0 left2_rank,
    certified_limb outA basisC Z2 X2 0 0 right2_rank⟩

end CriticalTensor.SevenBorder.Cells

namespace CriticalTensor.SevenBorder

open Cells Tiles

private lemma extend_odd (t : ℕ) :
    PencilFor (Fin (5+t*2)) (Fin 7) (Fin 7) (Fin (9+t*7)) (Fin 0) := by
  have raw := to_pencil (append initial (repeat_paired (Fin t) wing2))
  refine pencil_transport ?_ (Equiv.refl _) ?_ ?_ raw <;> apply Fintype.equivOfCardEq
  all_goals simp [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

private lemma extend_even (t : ℕ) :
    PencilFor (Fin (6+t*2)) (Fin 7) (Fin 7) (Fin (13+t*7)) (Fin 0) := by
  have raw := to_pencil (append (append initial wing1) (repeat_paired (Fin t) wing2))
  refine pencil_transport ?_ (Equiv.refl _) ?_ ?_ raw <;> apply Fintype.equivOfCardEq
  all_goals simp [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

private lemma pad_inner {D W X N Z Q : Type} [Fintype X] [Fintype N] [Fintype Z] [Fintype Q]
    (h : PencilFor D W X N Q) : PencilFor D W X (N⊕Z) Q := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hh⟩ := h
  refine ⟨a,b,c,Sum.elim ai 0,Sum.elim bi 0,Sum.elim ci 0,aq,bq,?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hs⟩ := hh T
  refine ⟨u,v,w,Sum.elim ui 0,Sum.elim vi 0,wq,?_⟩
  intro i j k he
  cases i <;> cases j <;> simpa [outsideOnly,insideOnly,Fintype.sum_sum_type] using hs _ _ k he

private lemma to_border {d n : ℕ} (h : PencilFor (Fin d) (Fin 7) (Fin 7) (Fin n) (Fin 0)) :
    CriticalTensor.Border 7 d 2 n 7 := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hh⟩ := h
  refine ⟨c,a,b,ci,ai,bi,?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hs⟩ := hh fun j k i => T i j k
  refine ⟨w,u,v,ui,vi,?_⟩
  intro i j k hleft
  have he : edge j k := by cases j <;> cases k <;> simp_all [edge]
  simpa [outsideOnly,insideOnly,mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hs j k i he

private lemma padded {d m n : ℕ}
    (h : PencilFor (Fin d) (Fin 7) (Fin 7) (Fin m) (Fin 0))
    (le : m ≤ n) : Border 7 d 2 n 7 := by
  apply to_border
  have more := pad_inner (Z:=Fin (n-m)) h
  refine pencil_transport (Equiv.refl _) (Equiv.refl _) ?_ (Equiv.refl _) more
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Match the anchors while extending the starting configuration by arbitrary many coordinates. -/
theorem border (d n : ℕ) (hd : 5 ≤ d) (hn : 7*d ≤ 2*n+17) : Border 7 d 2 n 7 := by
  let t := (d-5)/2
  have cases : d=5+t*2 ∨ d=6+t*2 := by dsimp [t]; omega
  rcases cases with eq|eq
  · rw [eq]; exact padded (extend_odd t) (by omega)
  · rw [eq]; exact padded (extend_even t) (by omega)

/-- The expected rank always meets the bound on the incoming points. -/
theorem border_rank (d : ℕ) (hd : 5 ≤ d) :
    Border 7 d 2 (7*d*d ⌈/⌉ (7+d+d-2)) 7 := by
  let n := 7*d*d ⌈/⌉ (7+d+d-2)
  have h : 7*d*d ≤ (7+d+d-2)*n :=
    (ceilDiv_le_iff_le_mul (by omega : 0<7+d+d-2)).mp le_rfl
  apply border d n hd
  by_contra! no
  have mul := Nat.mul_le_mul_left (7+d+d-2) (show 2*n+18 ≤ 7*d by omega)
  rw [show 7+d+d-2=2*d+5 by omega] at h mul
  nlinarith

end CriticalTensor.SevenBorder

namespace SquareWitnesses

open CriticalTensor CriticalTensor.SquareTail

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases7 (d : ℕ) (low : 7 ≤ d) (high : d ≤ max 7 (threshold 7)+1)
    (first : Starts 7 d) : Spans 7 d d (rank 7 d) := by
  have cover : ∀ i ∈ List.range (max 7 (threshold 7)+2), 7 ≤ i → Starts 7 i →
      i ∈ ([7, 8, 9, 10, 15, 28, 85] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SevenSeeds.span7
  · exact SevenSeeds.span8
  · exact SevenSeeds.span9
  · exact SevenSeeds.span10
  · exact SevenSeeds.span15
  · exact SevenSeeds.span28
  · exact SevenSeeds.span85

end SquareWitnesses

namespace SquareWitnesses

theorem family7 (m : ℕ) (hm : 7 ≤ m) :
    CriticalTensor.Spans 7 m m (7*m*m ⌈/⌉ (7+m+m-2)) :=
  CriticalTensor.SquareTail.from_seeds (by decide : 3 ≤ 7) bases7
    (fun d hd _ _ => CriticalTensor.SevenBorder.border_rank d (by omega)) m hm

end SquareWitnesses

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro m hm
  exact CriticalReduction.bounded_of_witness (SquareWitnesses.family7 m hm)
