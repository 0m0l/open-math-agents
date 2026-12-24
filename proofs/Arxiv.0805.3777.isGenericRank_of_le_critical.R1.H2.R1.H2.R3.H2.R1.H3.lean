import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1

/- Initial ranks in the square problem. The augmented induction uses
Abo, Ottaviani and Peterson, Theorem 3.5, arXiv math/0607191. In a coupled
split two special samples transfer two equations from one summand to
the other. Each resulting coordinate restriction is tracked to a matrix
leaf. All split parameters are verified by Lean.
-/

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

def Starts (a d : ℕ) : Prop := d<a+2 ∨ rank a d ≠ rank a (d-2)+a

instance (a d : ℕ) : Decidable (Starts a d) := by unfold Starts; infer_instance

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


/- Initial square spans for first dimensions eight, nine and ten.
A pair of fixed points transfers two scalar conditions between summands.
The masked induction below keeps track of the resulting zero entries. -/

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


/- Initial square spans for dimensions eleven and twelve. -/

namespace HigherSeeds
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

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

/-- Each line checks one split or one matrix leaf. A plain Aug node has
dimensions, point count and three partial counts. M adds a rectangular
mask restriction. I, J and K split the three axes of a restricted block. -/

lemma p1 : M 2 2 1 0 0 0 1 1 0 0 0 := R (by decide)
lemma p2 : M 2 2 1 0 0 0 1 1 0 0 1 := R (by decide)
lemma p3 : M 2 2 2 0 0 0 1 1 0 0 0 := K 1 0 0 p1 p2
lemma p4 : M 2 1 2 0 0 0 1 1 0 2 0 := Q (by decide)
lemma p5 : M 2 3 2 0 0 0 2 1 0 0 0 := J 0 0 0 p3 p4
lemma p6 : M 2 1 2 0 0 0 1 1 0 0 2 := Q (by decide)
lemma p7 : M 1 2 2 0 2 0 0 1 0 1 2 := P (by decide)
lemma p8 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma p9 : M 2 2 2 0 2 0 1 1 0 1 2 := I 2 0 0 p7 (N 1 1 1 2 p8)
lemma p10 : M 2 3 2 0 2 0 2 1 0 0 2 := J 0 0 0 p6 p9
lemma p11 : M 2 3 4 0 2 0 2 1 0 0 0 := K 2 0 0 p5 p10
lemma p12 : M 1 2 4 0 4 0 0 1 0 3 0 := P (by decide)
lemma p13 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma p14 : M 2 2 4 0 4 0 1 1 0 3 0 := I 4 0 0 p12 (N 1 1 3 0 p13)
lemma p15 : M 2 5 4 0 6 0 3 1 0 0 0 := J 0 0 0 p11 p14
lemma p16 : M 2 5 1 1 0 0 2 1 0 0 4 := R (by decide)
lemma p17 : M 2 5 5 1 6 0 2 1 0 0 0 := K 2 0 1 p15 p16
lemma p18 : M 2 1 3 0 1 2 0 1 0 0 5 := Q (by decide)
lemma p19 : M 2 2 1 0 0 1 1 1 0 1 5 := R (by decide)
lemma p20 : M 1 2 2 0 2 0 0 1 0 1 6 := P (by decide)
lemma p21 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma p22 : M 2 2 2 1 1 0 0 1 0 1 6 := I 1 0 1 p20 (N 1 1 1 6 p21)
lemma p23 : M 2 2 3 1 1 1 0 1 0 1 5 := K 0 0 1 p19 p22
lemma p24 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U p8))) (V (U p8))
lemma p25 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U p8)) p24
lemma p26 : M 2 4 3 1 2 1 2 1 0 1 5 := J 1 1 0 p23 (N 1 0 3 5 p25)
lemma p27 : M 2 5 3 1 3 1 2 1 0 0 5 := J 1 0 1 p18 p26
lemma p28 : M 2 2 1 0 0 1 0 1 0 0 8 := R (by decide)
lemma p29 : M 1 2 2 0 0 0 0 1 0 0 9 := P (by decide)
lemma p30 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma p31 : M 2 2 2 0 0 2 0 1 0 0 9 := I 0 0 0 p29 (N 1 1 0 9 (V p30))
lemma p32 : M 2 2 3 0 0 3 0 1 0 0 8 := K 0 0 0 p28 p31
lemma p33 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma p34 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U p21) (U p8)
lemma p35 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U p8)) p34
lemma p36 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U p33) p35
lemma p37 : M 2 5 3 1 0 2 2 1 0 0 8 := J 2 0 1 p32 (N 1 0 2 8 p36)
lemma p38 : M 2 5 6 2 3 3 1 1 0 0 5 := K 1 1 1 p27 p37
lemma p39 : M 2 5 11 3 9 3 0 1 0 0 0 := K 0 1 2 p17 p38
lemma p40 : M 1 3 3 0 3 0 0 1 0 5 0 := P (by decide)
lemma p41 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma p42 : M 2 3 3 0 3 0 2 1 0 5 0 := I 3 0 0 p40 (N 1 1 5 0 p41)
lemma p43 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U p8)) (U p34)
lemma p44 : M 2 3 5 1 4 1 1 1 0 5 0 := K 1 0 1 p42 (N 1 0 5 3 (V p43))
lemma p45 : M 2 3 1 0 0 1 1 1 0 8 0 := R (by decide)
lemma p46 : M 2 1 4 0 3 1 0 1 0 8 1 := Q (by decide)
lemma p47 : M 1 2 2 0 2 0 0 1 0 9 1 := P (by decide)
lemma p48 : M 2 2 2 0 2 0 1 1 0 9 1 := I 2 0 0 p47 (N 1 1 9 1 p8)
lemma p49 : M 2 2 4 0 4 1 1 1 0 9 1 := K 1 0 0 p48 (N 1 0 9 3 (U (V p24)))
lemma p50 : M 2 3 4 0 7 1 1 1 0 8 1 := J 1 0 0 p46 p49
lemma p51 : M 2 3 5 0 7 2 1 1 0 8 0 := K 1 0 0 p45 p50
lemma p52 : M 2 6 5 1 11 1 2 1 0 5 0 := J 1 1 0 p44 p51
lemma p53 : Aug 2 2 6 1 2 3 1 := Z 1 1 0 p43 p25
lemma p54 : Aug 2 2 2 0 0 2 2 := X 0 0 0 p30 (V p30)
lemma p55 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U p30)) (V (U p54))
lemma p56 : Aug 2 3 4 1 5 1 1 := Z 1 1 0 (V p43) (V (U p55))
lemma p57 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma p58 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V p24) (V p24)
lemma p59 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U p57) (U p58)
lemma p60 : Aug 2 4 6 1 12 2 1 := Z 1 1 0 (V p56) (V p59)
lemma p61 : Aug 2 6 6 2 15 1 2 := Y 1 1 1 (U p53) p60
lemma p62 : M 2 6 11 3 26 3 0 1 0 5 0 := K 0 1 2 p52 (N 1 0 5 5 (V p61))
lemma p63 : M 2 11 11 6 35 0 0 1 0 0 0 := J 0 3 3 p39 p62
lemma p64 : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma p65 : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma p66 : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 p64 p65
lemma p67 : M 2 2 1 0 0 0 2 0 2 0 0 := R (by decide)
lemma p68 : M 2 2 1 0 0 0 2 0 2 0 1 := R (by decide)
lemma p69 : M 2 2 2 0 0 0 2 0 2 0 0 := K 2 0 0 p67 p68
lemma p70 : M 4 2 2 0 0 1 2 0 0 0 0 := I 0 0 0 p66 p69
lemma p71 : M 4 2 5 1 1 6 1 0 0 0 0 := K 1 0 1 p70 (N 0 0 0 2 (U (V p56)))
lemma p72 : M 2 2 1 0 0 0 2 0 4 0 0 := R (by decide)
lemma p73 : M 2 2 1 0 0 0 2 0 4 0 1 := R (by decide)
lemma p74 : M 2 2 2 0 0 0 2 0 4 0 0 := K 2 0 0 p72 p73
lemma p75 : M 2 2 5 0 2 1 2 0 4 0 0 := K 2 0 0 p74 (N 0 4 0 2 (U p25))
lemma p76 : M 1 2 4 0 2 2 0 0 6 0 0 := P (by decide)
lemma p77 : M 2 2 1 0 0 0 2 0 7 0 0 := R (by decide)
lemma p78 : M 2 2 1 0 0 0 2 0 7 0 1 := R (by decide)
lemma p79 : M 2 2 2 0 0 0 2 0 7 0 0 := K 2 0 0 p77 p78
lemma p80 : M 2 2 4 1 1 0 1 0 7 0 0 := K 1 0 1 p79 (N 0 7 0 2 (U p34))
lemma p81 : M 3 2 4 1 1 2 1 0 6 0 0 := I 1 0 1 p76 p80
lemma p82 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma p83 : M 3 2 5 1 1 4 1 0 6 0 0 := K 1 1 0 p81 (N 0 6 0 4 (U (V (U p82))))
lemma p84 : M 5 2 5 1 1 5 3 0 4 0 0 := I 1 0 1 p75 p83
lemma p85 : M 9 2 5 2 0 11 4 0 0 0 0 := I 0 1 1 p71 p84
lemma p86 : Aug 2 2 4 1 1 2 1 := Z 1 1 0 (U p34) p54
lemma p87 : Aug 2 4 4 1 6 1 2 := Y 1 1 0 (U p86) (U p58)
lemma p88 : Aug 2 4 6 2 7 2 1 := Z 1 1 1 (V p86) p87
lemma p89 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma p90 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V p89) p89
lemma p91 : Aug 2 3 5 1 8 2 0 := Z 0 1 0 (V (U p35)) p90
lemma p92 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma p93 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V p92) p36
lemma p94 : Aug 2 5 6 2 11 2 1 := Z 1 1 1 (V p91) (V p93)
lemma p95 : Aug 2 6 9 4 18 2 0 := Z 0 2 2 (V p88) (V p94)
lemma p96 : M 9 2 11 6 0 29 0 0 0 0 0 := K 0 2 4 p85 (N 0 0 0 5 (U (V p95)))
lemma p97 : Aug 2 4 4 2 4 0 2 := Y 0 1 1 (U p86) (U p86)
lemma p98 : Aug 2 3 4 2 2 2 0 := Z 0 1 1 (V p43) (V p43)
lemma p99 : Aug 2 3 4 1 3 1 2 := Z 2 1 0 (V p35) (V p92)
lemma p100 : Aug 3 4 4 3 3 1 2 := Y 1 2 1 (U p98) (U p99)
lemma p101 : Aug 4 4 5 5 1 4 1 := Z 1 2 3 (V (U p97)) (V (U p100))
lemma p102 : Aug 2 3 4 1 2 3 1 := Z 1 1 0 (V p43) (V p25)
lemma p103 : Aug 2 4 5 1 4 2 3 := Z 3 0 1 (V p58) (V p102)
lemma p104 : Aug 2 3 4 0 5 2 2 := Z 2 0 0 (V (U p55)) (V p25)
lemma p105 : Aug 2 3 3 1 3 1 1 := Y 1 0 1 (U p82) p43
lemma p106 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma p107 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U p106)) (V p92)
lemma p108 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U p105)) (V (U p107))
lemma p109 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U p104)) (V p108)
lemma p110 : Aug 4 5 5 3 6 2 6 := Y 2 1 2 (U p103) (U p109)
lemma p111 : Aug 4 5 9 8 7 3 1 := Z 1 5 3 (V p101) p110
lemma p112 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 p24 p24
lemma p113 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U p8)) p54
lemma p114 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V p92) (V p113)
lemma p115 : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V p112) (V p114)
lemma p116 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma p117 : Aug 3 3 4 1 2 6 1 := X 2 0 1 p116 p102
lemma p118 : Aug 3 4 5 1 4 2 6 := Z 6 0 1 (V (U p59)) (V p117)
lemma p119 : Aug 4 5 5 1 7 4 8 := Y 4 0 1 (U p115) (U p118)
lemma p120 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 p24 p43
lemma p121 : Aug 2 3 3 2 0 1 1 := Y 1 1 1 (U p106) p35
lemma p122 : Aug 2 3 5 2 3 1 1 := Z 1 0 2 (V p92) p121
lemma p123 : Aug 2 5 5 3 5 0 2 := Y 0 1 2 p120 p122
lemma p124 : Aug 2 3 3 0 3 2 2 := Y 2 0 0 (U p82) p25
lemma p125 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U p41) (U p124)
lemma p126 : Aug 3 3 5 1 3 4 3 := Z 3 1 0 (V (U p105)) p125
lemma p127 : Aug 3 5 5 2 6 2 5 := Y 2 1 1 (U p93) (U p126)
lemma p128 : Aug 5 5 5 5 3 4 5 := X 3 3 2 (V p123) p127
lemma p129 : Aug 5 5 9 6 9 12 2 := Z 2 1 5 (V (U p119)) (U (V (U p128)))
lemma p130 : Aug 5 9 9 14 15 1 3 := Y 1 8 6 (U p111) (U p129)
lemma p131 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V p24)) (V p24)
lemma p132 : Aug 2 4 4 1 4 2 2 := Y 2 1 0 p86 p131
lemma p133 : Aug 2 4 4 1 4 1 3 := Y 1 1 0 (U p86) p112
lemma p134 : Aug 4 4 4 2 3 3 5 := X 3 1 1 p132 p133
lemma p135 : Aug 4 4 6 3 4 5 4 := Z 4 1 2 (V (U p87)) p134
lemma p136 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U p114)) (V (U p108))
lemma p137 : Aug 2 3 4 1 4 3 0 := Z 0 1 0 (V (U p35)) (V (U p25))
lemma p138 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p33)) (V p92)
lemma p139 : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U p124)) (V (U p138))
lemma p140 : Aug 3 4 5 1 6 3 4 := Z 4 1 0 (V (U p137)) (V p139)
lemma p141 : Aug 4 5 6 3 8 5 4 := Z 4 2 1 (V (U p136)) (V (U p140))
lemma p142 : Aug 4 6 9 6 12 8 2 := Z 2 3 3 (V p135) (V p141)
lemma p143 : Aug 3 4 5 3 6 3 0 := Z 0 1 2 (V (U p102)) (V (U p108))
lemma p144 : Aug 4 5 6 6 6 0 3 := Z 3 3 3 (V (U p143)) (V (U p143))
lemma p145 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 p54 p25
lemma p146 : Aug 2 3 5 1 4 3 1 := Z 1 0 1 (V p25) p105
lemma p147 : Aug 2 5 5 1 5 3 3 := Y 3 0 1 p145 p146
lemma p148 : Aug 2 4 5 1 7 3 1 := Z 1 0 1 (V (U p58)) (V p99)
lemma p149 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U p113)) (V (U p113))
lemma p150 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma p151 : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U p150) (U p56)
lemma p152 : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U p149)) (V p151)
lemma p153 : Aug 4 5 5 2 4 6 6 := Y 6 1 1 (U p148) (U p152)
lemma p154 : Aug 5 5 6 3 9 9 3 := Z 3 1 2 (V (U p147)) (V (U p153))
lemma p155 : Aug 5 6 9 9 9 6 3 := Z 3 6 3 (V (U p144)) (V p154)
lemma p156 : Aug 6 9 9 15 14 3 5 := Y 3 6 9 (U p142) (U p155)
lemma p157 : Aug 9 9 11 29 6 6 0 := Z 0 14 15 (U (V (U p130))) (V (U p156))
lemma p158 : M 9 11 11 35 6 0 0 0 0 0 0 := J 0 6 29 p96 (N 0 0 2 0 p157)
lemma p159 : Aug 11 11 11 43 0 0 0 := (combine (by decide) p63 p158)
lemma p160 : Aug 2 3 6 1 6 1 2 := Z 2 0 1 p138 p107
lemma p161 : Aug 2 3 6 2 3 2 1 := Z 1 1 1 p36 p107
lemma p162 : Aug 2 3 12 3 9 3 0 := Z 0 1 2 p160 p161
lemma p163 : Aug 1 3 12 0 12 8 0 := matrix_leaf (by decide)
lemma p164 : Aug 3 3 12 3 9 11 0 := X 9 0 3 p163 p162
lemma p165 : Aug 3 5 12 6 14 6 0 := Y 6 3 3 (U p162) (U p164)
lemma p166 : Aug 3 6 12 6 22 6 0 := Y 6 3 3 (U p164) (U p164)
lemma p167 : Aug 3 11 12 12 36 0 0 := Y 0 6 6 p165 p166
lemma p168 : Aug 6 11 12 24 24 0 0 := X 24 12 12 p167 p167
lemma p169 : Aug 11 12 12 48 0 0 0 := Y 0 24 24 (U p168) (U p168)
lemma p170 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma p171 : Aug 2 3 3 0 0 3 3 := X 0 0 0 (V p170) p170
lemma p172 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 p171 p99
lemma p173 : Aug 1 2 8 1 5 2 0 := matrix_leaf (by decide)
lemma p174 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 p54 p24
lemma p175 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 p174 p86
lemma p176 : Aug 2 3 8 2 4 4 1 := Y 4 1 1 (U p173) p175
lemma p177 : Aug 2 3 15 3 7 8 0 := Z 0 1 2 p172 p176
lemma p178 : Aug 1 2 7 0 6 1 1 := matrix_leaf (by decide)
lemma p179 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma p180 : Aug 2 2 7 0 5 6 1 := Y 6 0 0 (U p178) (U p179)
lemma p181 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma p182 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma p183 : Aug 2 2 4 1 2 3 0 := Y 3 0 1 (U p181) (U p182)
lemma p184 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 p131 p183
lemma p185 : Aug 2 2 15 1 10 12 0 := Z 0 0 1 p180 p184
lemma p186 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 p25 p86
lemma p187 : Aug 2 2 15 2 4 9 0 := Z 0 1 1 p186 p175
lemma p188 : Aug 2 4 15 3 16 8 0 := Y 8 1 2 (U p185) p187
lemma p189 : Aug 2 7 15 6 23 5 0 := Y 5 3 3 p177 p188
lemma p190 : Aug 1 3 15 0 18 9 0 := matrix_leaf (by decide)
lemma p191 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p92) (V p92)
lemma p192 : Aug 2 3 7 0 9 1 3 := Z 3 0 0 p138 p191
lemma p193 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U p106) (U p106)
lemma p194 : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V p92) (V p193)
lemma p195 : Aug 2 3 8 3 6 1 0 := Z 0 1 2 p99 p194
lemma p196 : Aug 2 3 15 3 15 2 0 := Z 0 0 3 p192 p195
lemma p197 : Aug 3 3 15 3 11 15 0 := Y 15 0 3 (U p190) (U p196)
lemma p198 : Aug 1 2 15 0 10 10 0 := matrix_leaf (by decide)
lemma p199 : Aug 1 2 4 0 3 1 1 := matrix_leaf (by decide)
lemma p200 : Aug 1 2 4 1 2 1 0 := matrix_leaf (by decide)
lemma p201 : Aug 2 2 4 1 2 2 1 := X 2 0 1 p199 p200
lemma p202 : Aug 2 2 7 1 3 4 1 := Z 1 0 1 p25 p201
lemma p203 : Aug 2 2 8 1 3 4 1 := Z 1 0 1 p112 p86
lemma p204 : Aug 2 2 15 2 6 8 0 := Z 0 1 1 p202 p203
lemma p205 : Aug 2 3 15 2 16 8 0 := Y 8 0 2 (U p198) p204
lemma p206 : Aug 3 4 15 5 10 13 0 := Y 13 2 3 (U p205) (U p196)
lemma p207 : Aug 3 7 15 8 21 10 0 := Y 10 3 5 p197 p206
lemma p208 : Aug 5 7 15 14 15 15 0 := X 15 6 8 p189 p207
lemma p209 : Aug 1 2 15 0 14 8 0 := matrix_leaf (by decide)
lemma p210 : Aug 1 2 15 1 13 1 0 := matrix_leaf (by decide)
lemma p211 : Aug 2 2 15 1 9 13 0 := Y 13 0 1 (U p209) (U p210)
lemma p212 : Aug 2 2 15 2 5 8 0 := Z 0 1 1 p186 p203
lemma p213 : Aug 2 4 15 3 18 7 0 := Y 7 1 2 (U p211) p212
lemma p214 : Aug 2 4 15 4 10 6 0 := Y 6 2 2 p212 p212
lemma p215 : Aug 2 8 15 7 28 3 0 := Y 3 3 4 p213 p214
lemma p216 : Aug 2 3 4 0 4 4 1 := Y 4 0 0 (U p181) p58
lemma p217 : Aug 2 3 7 0 10 5 1 := Z 1 0 0 p90 p216
lemma p218 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma p219 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma p220 : Aug 2 2 8 1 4 7 0 := Y 7 0 1 (U p218) (U p219)
lemma p221 : Aug 2 3 8 1 8 7 0 := Y 7 0 1 (U p218) p220
lemma p222 : Aug 2 3 15 1 18 12 0 := Z 0 0 1 p217 p221
lemma p223 : Aug 1 2 15 0 9 11 0 := matrix_leaf (by decide)
lemma p224 : Aug 2 2 7 1 3 3 1 := Z 1 0 1 p25 (U p86)
lemma p225 : Aug 2 2 15 2 6 7 0 := Z 0 1 1 p224 p203
lemma p226 : Aug 2 3 15 2 17 7 0 := Y 7 0 2 (U p223) p225
lemma p227 : Aug 3 4 15 3 19 16 0 := Y 16 1 2 (U p222) (U p226)
lemma p228 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma p229 : Aug 2 2 7 0 3 4 2 := Z 2 0 0 p25 p112
lemma p230 : Aug 2 3 7 0 8 4 2 := Y 4 0 0 (U p228) p229
lemma p231 : Aug 2 3 7 2 6 1 1 := Z 1 1 1 p107 p99
lemma p232 : Aug 3 4 7 2 5 6 3 := Y 6 0 2 (U p230) (U p231)
lemma p233 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
lemma p234 : Aug 2 3 8 1 10 3 1 := Y 3 0 1 (U p233) (U p203)
lemma p235 : Aug 2 3 8 2 9 0 1 := Z 1 0 2 p191 p194
lemma p236 : Aug 3 4 8 3 3 8 2 := Y 8 1 2 (U p234) (U p235)
lemma p237 : Aug 3 4 15 5 8 14 0 := Z 0 2 3 p232 p236
lemma p238 : Aug 3 8 15 8 27 11 0 := Y 11 3 5 p227 p237
lemma p239 : Aug 5 8 15 15 20 14 0 := X 20 7 8 p215 p238
lemma p240 : Aug 5 15 15 29 35 0 0 := Y 0 14 15 p208 p239
lemma p241 : Aug 1 2 15 1 11 3 0 := matrix_leaf (by decide)
lemma p242 : Aug 1 2 15 1 11 4 0 := matrix_leaf (by decide)
lemma p243 : Aug 2 2 15 2 7 10 0 := Y 10 1 1 (U p241) (U p242)
lemma p244 : Aug 2 3 15 3 10 9 0 := Y 9 1 2 (U p241) p243
lemma p245 : Aug 2 2 15 1 11 11 0 := Z 0 0 1 p180 (U p184)
lemma p246 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma p247 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma p248 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 p113 p86
lemma p249 : Aug 2 2 15 2 3 10 0 := Z 0 1 1 p248 p175
lemma p250 : Aug 2 4 15 3 14 9 0 := Y 9 1 2 p245 p249
lemma p251 : Aug 2 7 15 6 24 6 0 := Y 6 3 3 p244 p250
lemma p252 : Aug 2 8 15 6 28 6 0 := Y 6 3 3 p250 p250
lemma p253 : Aug 2 15 15 12 52 0 0 := Y 0 6 6 p251 p252
lemma p254 : Aug 2 3 15 0 18 18 0 := X 18 0 0 p190 p190
lemma p255 : Aug 3 4 15 3 20 15 0 := Y 15 0 3 (U p254) (U p196)
lemma p256 : Aug 2 2 7 0 2 5 2 := Z 2 0 0 p25 p174
lemma p257 : Aug 2 4 7 1 4 4 3 := Y 4 0 1 p256 p186
lemma p258 : Aug 2 2 7 2 1 4 0 := Z 0 1 1 p35 p86
lemma p259 : Aug 2 4 7 3 2 3 1 := Y 3 1 2 p248 p258
lemma p260 : Aug 4 4 7 4 1 7 4 := X 1 1 3 p257 p259
lemma p261 : Aug 2 4 8 2 4 4 2 := Y 4 1 1 p175 p175
lemma p262 : Aug 4 4 8 4 2 8 4 := X 2 2 2 p261 p261
lemma p263 : Aug 4 4 15 8 3 15 0 := Z 0 4 4 p260 p262
lemma p264 : Aug 4 7 15 11 18 12 0 := Y 12 3 8 (U p255) p263
lemma p265 : Aug 1 2 15 0 12 9 0 := matrix_leaf (by decide)
lemma p266 : Aug 2 2 15 0 12 18 0 := X 12 0 0 p265 p265
lemma p267 : Aug 2 4 15 2 21 10 0 := Y 10 0 2 (U p266) p249
lemma p268 : Aug 4 4 15 4 19 20 0 := X 19 2 2 p267 p267
lemma p269 : Aug 4 8 15 12 23 11 0 := Y 11 4 8 (U p268) p263
lemma p270 : Aug 4 15 15 23 41 0 0 := Y 0 11 12 p264 p269
lemma p271 : Aug 6 15 15 35 29 0 0 := X 29 12 23 p253 p270
lemma p272 : Aug 11 15 15 64 0 0 0 := X 0 29 35 p240 p271
lemma p273 : Aug 1 2 16 0 16 8 0 := matrix_leaf (by decide)
lemma p274 : Aug 1 2 16 1 15 0 0 := matrix_leaf (by decide)
lemma p275 : Aug 2 2 16 1 8 15 0 := Y 15 0 1 (U p273) (U p274)
lemma p276 : Aug 2 4 16 2 16 14 0 := Y 14 1 1 p275 p275
lemma p277 : Aug 2 8 16 4 32 12 0 := Y 12 2 2 p276 p276
lemma p278 : Aug 2 2 16 2 7 7 0 := Z 0 1 1 (U p203) p203
lemma p279 : Aug 2 4 16 4 14 5 0 := Y 5 2 2 p278 p278
lemma p280 : Aug 2 8 16 8 28 1 0 := Y 1 4 4 p279 p279
lemma p281 : Aug 4 8 16 12 24 13 0 := X 24 4 8 p277 p280
lemma p282 : Aug 2 2 8 0 5 7 1 := Z 1 0 0 p58 p131
lemma p283 : Aug 2 2 16 1 9 14 0 := Z 0 0 1 p282 p220
lemma p284 : Aug 2 4 16 2 18 13 0 := Y 13 1 1 p283 p283
lemma p285 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma p286 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma p287 : Aug 2 2 4 0 0 4 2 := X 0 0 0 p285 p286
lemma p288 : Aug 2 2 8 0 1 7 2 := Z 2 0 0 p287 p174
lemma p289 : Aug 2 2 8 2 0 6 0 := Y 6 1 1 (U p219) (U p219)
lemma p290 : Aug 2 2 16 2 1 13 0 := Z 0 0 2 p288 p289
lemma p291 : Aug 2 4 16 3 10 12 0 := Y 12 1 2 p283 p290
lemma p292 : Aug 2 8 16 5 28 10 0 := Y 10 2 3 p284 p291
lemma p293 : Aug 2 2 16 2 6 8 0 := Z 0 1 1 p203 p203
lemma p294 : Aug 2 4 16 4 12 6 0 := Y 6 2 2 p293 p293
lemma p295 : Aug 1 2 4 0 2 0 2 := matrix_leaf (by decide)
lemma p296 : Aug 2 2 4 0 2 3 2 := X 2 0 0 p295 p57
lemma p297 : Aug 2 2 8 1 3 5 1 := Z 1 0 1 p296 p86
lemma p298 : Aug 2 2 16 2 7 8 0 := Z 0 1 1 (U p203) p297
lemma p299 : Aug 2 4 16 4 13 6 0 := Y 6 2 2 p293 p298
lemma p300 : Aug 2 8 16 8 25 2 0 := Y 2 4 4 p294 p299
lemma p301 : Aug 4 8 16 13 20 12 0 := X 20 5 8 p292 p300
lemma p302 : Aug 4 16 16 25 44 0 0 := Y 0 12 13 p281 p301
lemma p303 : Aug 1 4 16 0 20 11 0 := matrix_leaf (by decide)
lemma p304 : Aug 2 4 16 4 16 4 0 := Y 4 2 2 (U p293) (U p293)
lemma p305 : Aug 3 4 16 4 16 15 0 := X 16 0 4 p303 p304
lemma p306 : Aug 1 2 16 0 10 11 0 := matrix_leaf (by decide)
lemma p307 : Aug 2 3 16 2 17 8 0 := Y 8 0 2 (U p306) p293
lemma p308 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma p309 : Aug 2 2 3 0 2 3 1 := X 2 0 0 p308 p82
lemma p310 : Aug 2 3 4 0 5 1 3 := Z 3 0 0 (V p309) (V p92)
lemma p311 : Aug 2 3 8 1 8 2 2 := Z 2 0 1 p310 p99
lemma p312 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma p313 : Aug 2 2 3 1 2 2 0 := X 2 0 1 p312 p106
lemma p314 : Aug 2 3 4 1 5 0 2 := Z 2 0 1 (V p92) (V p313)
lemma p315 : Aug 2 3 8 2 8 1 1 := Z 1 1 1 p99 p314
lemma p316 : Aug 2 3 16 3 16 3 0 := Z 0 1 2 p311 p315
lemma p317 : Aug 3 4 16 5 11 14 0 := Y 14 2 3 (U p307) (U p316)
lemma p318 : Aug 3 8 16 9 27 10 0 := Y 10 4 5 p305 p317
lemma p319 : Aug 1 2 8 1 3 4 0 := matrix_leaf (by decide)
lemma p320 : Aug 2 3 8 2 8 2 1 := Y 2 1 1 (U p319) (U p203)
lemma p321 : Aug 2 3 16 3 16 4 0 := Z 0 1 2 p311 p320
lemma p322 : Aug 3 4 16 5 12 14 0 := Y 14 2 3 (U p307) (U p321)
lemma p323 : Aug 3 8 16 10 23 9 0 := Y 9 5 5 p317 p322
lemma p324 : Aug 3 16 16 19 50 0 0 := Y 0 9 10 p318 p323
lemma p325 : Aug 7 16 16 44 25 0 0 := X 25 19 25 p324 p302
lemma p326 : Aug 11 16 16 69 0 0 0 := X 0 25 44 p302 p325
lemma p327 : M 1 2 2 0 0 0 0 1 0 2 0 := P (by decide)
lemma p328 : M 2 2 2 0 0 0 2 1 0 2 0 := I 0 0 0 p327 (N 1 1 2 0 p30)
lemma p329 : M 2 4 2 0 0 0 3 1 0 0 0 := J 0 0 0 p3 p328
lemma p330 : M 2 1 2 0 0 2 0 1 2 0 0 := Q (by decide)
lemma p331 : M 2 1 2 0 0 2 0 1 2 1 0 := Q (by decide)
lemma p332 : M 2 2 2 0 0 2 0 1 2 0 0 := J 2 0 0 p330 p331
lemma p333 : M 2 4 2 0 0 2 2 1 2 0 0 := J 2 0 0 p332 (N 1 2 2 0 p54)
lemma p334 : M 4 4 2 0 0 2 5 1 0 0 0 := I 0 0 0 p329 p333
lemma p335 : M 2 4 1 1 0 0 1 1 0 0 2 := R (by decide)
lemma p336 : M 2 4 1 0 2 0 2 1 0 0 3 := R (by decide)
lemma p337 : M 2 4 2 1 2 0 1 1 0 0 2 := K 1 1 0 p335 p336
lemma p338 : M 4 4 2 1 2 1 4 1 0 0 2 := I 2 1 0 p337 (N 1 2 0 2 (V p131))
lemma p339 : M 4 4 4 1 2 3 4 1 0 0 0 := K 4 0 1 p334 p338
lemma p340 : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma p341 : M 2 2 2 0 0 2 0 1 0 0 4 := I 0 0 0 p340 (N 1 1 0 4 (V p30))
lemma p342 : M 2 4 2 1 0 1 1 1 0 0 4 := J 1 0 1 p341 (N 1 0 2 4 p34)
lemma p343 : M 2 4 1 0 0 1 2 1 0 0 6 := R (by decide)
lemma p344 : M 2 4 1 0 2 0 2 1 0 0 7 := R (by decide)
lemma p345 : M 2 4 2 0 2 1 2 1 0 0 6 := K 2 0 0 p343 p344
lemma p346 : M 2 4 4 1 2 2 1 1 0 0 4 := K 1 1 0 p342 p345
lemma p347 : Aug 2 4 4 1 2 2 3 := Y 2 1 0 p86 p174
lemma p348 : M 4 4 4 2 1 5 3 1 0 0 4 := I 1 1 1 p346 (N 1 2 0 4 (V p347))
lemma p349 : M 4 4 8 3 3 8 2 1 0 0 0 := K 2 1 2 p339 p348
lemma p350 : M 1 2 2 0 0 0 0 1 0 4 0 := P (by decide)
lemma p351 : M 2 2 2 0 0 0 2 1 0 4 0 := I 0 0 0 p350 (N 1 1 4 0 p30)
lemma p352 : M 2 2 4 0 0 2 2 1 0 4 0 := K 2 0 0 p351 (N 1 0 4 2 p54)
lemma p353 : M 2 1 4 0 0 2 1 1 0 6 0 := Q (by decide)
lemma p354 : M 2 1 4 0 2 2 0 1 0 7 0 := Q (by decide)
lemma p355 : M 2 2 4 0 2 2 1 1 0 6 0 := J 2 0 0 p353 p354
lemma p356 : M 2 4 4 0 2 2 3 1 0 4 0 := J 2 0 0 p352 p355
lemma p357 : Aug 2 4 4 0 2 3 4 := Y 3 0 0 p174 p174
lemma p358 : M 4 4 4 0 2 5 7 1 0 4 0 := I 2 0 0 p356 (N 1 2 4 0 p357)
lemma p359 : Aug 2 4 4 0 4 2 4 := Y 2 0 0 p112 p112
lemma p360 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 p86 p86
lemma p361 : Aug 4 4 4 2 2 4 5 := X 2 0 2 p359 (V p360)
lemma p362 : M 4 4 8 2 4 9 5 1 0 4 0 := K 5 0 2 p358 (N 1 0 4 4 p361)
lemma p363 : M 4 8 8 5 7 6 7 1 0 0 0 := J 6 3 2 p349 p362
lemma p364 : M 1 4 4 0 4 0 1 1 0 0 8 := P (by decide)
lemma p365 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma p366 : M 2 4 4 0 4 3 1 1 0 0 8 := I 4 0 0 p364 (N 1 1 0 8 (V p365))
lemma p367 : M 4 4 4 0 4 5 5 1 0 0 8 := I 4 0 0 p366 (N 1 2 0 8 p359)
lemma p368 : M 4 8 4 2 7 3 10 1 0 0 8 := J 3 0 2 p367 (N 1 0 4 8 p134)
lemma p369 : M 1 2 2 0 0 0 0 1 0 0 12 := P (by decide)
lemma p370 : M 2 2 2 0 0 2 0 1 0 0 12 := I 0 0 0 p369 (N 1 1 0 12 (V p30))
lemma p371 : M 2 4 2 0 0 2 2 1 0 0 12 := J 2 0 0 p370 (N 1 0 2 12 p54)
lemma p372 : M 4 4 2 0 0 4 6 1 0 0 12 := I 0 0 0 p371 (N 1 2 0 12 (V p287))
lemma p373 : M 4 4 1 0 0 2 6 1 0 0 14 := R (by decide)
lemma p374 : M 1 2 2 0 0 0 0 1 0 0 15 := P (by decide)
lemma p375 : M 4 2 2 0 0 3 3 1 0 0 15 := I 0 0 0 p374 (N 1 1 0 15 (U (V p92)))
lemma p376 : M 4 4 2 0 1 3 6 1 0 0 15 := J 3 0 0 p375 (N 1 0 2 15 (U (V p131)))
lemma p377 : M 4 4 3 0 1 5 6 1 0 0 14 := K 6 0 0 p373 p376
lemma p378 : M 4 4 5 0 1 9 6 1 0 0 12 := K 6 0 0 p372 p377
lemma p379 : M 4 8 5 5 2 4 7 1 0 0 12 := J 4 0 5 p378 (N 1 0 4 12 p101)
lemma p380 : M 4 8 9 7 9 7 5 1 0 0 8 := K 5 2 5 p368 p379
lemma p381 : M 4 8 17 12 16 13 0 1 0 0 0 := K 0 5 7 p363 p380
lemma p382 : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
lemma p383 : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 p382 (N 1 1 8 0 p30)
lemma p384 : M 2 2 4 1 0 1 1 1 0 8 0 := K 1 0 1 p383 (N 1 0 8 2 p34)
lemma p385 : M 1 2 2 0 0 0 0 1 0 10 0 := P (by decide)
lemma p386 : M 2 2 2 0 0 2 0 1 0 10 0 := I 0 0 0 p385 (N 1 1 10 0 (V p30))
lemma p387 : Aug 2 2 2 0 0 0 4 := X 0 0 0 p30 p30
lemma p388 : M 2 2 4 0 4 2 0 1 0 10 0 := K 0 0 0 p386 (N 1 0 10 2 (U (V p387)))
lemma p389 : M 2 4 4 1 4 1 1 1 0 8 0 := J 1 1 0 p384 p388
lemma p390 : M 4 4 4 2 3 2 4 1 0 8 0 := I 3 1 1 p389 (N 1 2 8 0 p133)
lemma p391 : Aug 2 4 4 0 3 2 5 := Y 2 0 0 (U p295) p114
lemma p392 : Aug 4 4 4 1 2 5 7 := X 2 1 0 (V p347) p391
lemma p393 : M 4 4 8 3 5 9 3 1 0 8 0 := K 3 2 1 p390 (N 1 0 8 4 (V p392))
lemma p394 : M 1 2 2 0 0 0 0 1 0 12 0 := P (by decide)
lemma p395 : M 4 2 2 0 0 3 3 1 0 12 0 := I 0 0 0 p394 (N 1 1 12 0 (U (V p92)))
lemma p396 : M 4 2 4 0 1 6 3 1 0 12 0 := K 3 0 0 p395 (N 1 0 12 2 (U (V p131)))
lemma p397 : M 2 1 4 0 2 2 0 1 0 14 0 := Q (by decide)
lemma p398 : M 1 2 2 0 0 0 0 1 0 15 0 := P (by decide)
lemma p399 : M 2 2 2 0 0 0 2 1 0 15 0 := I 0 0 0 p398 (N 1 1 15 0 p30)
lemma p400 : M 2 2 4 1 0 1 1 1 0 15 0 := K 1 0 1 p399 (N 1 0 15 2 p34)
lemma p401 : M 2 3 4 1 2 1 1 1 0 14 0 := J 1 0 1 p397 p400
lemma p402 : M 4 3 4 2 1 4 2 1 0 14 0 := I 1 1 1 p401 (N 1 2 14 0 p102)
lemma p403 : M 4 5 4 2 2 4 5 1 0 12 0 := J 4 0 2 p396 p402
lemma p404 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 p112 (U p58)
lemma p405 : Aug 3 4 4 1 5 3 3 := Y 3 1 0 (U p99) (U p216)
lemma p406 : Aug 4 4 5 1 5 6 5 := Z 5 0 1 (V (U p404)) (V (U p405))
lemma p407 : M 4 5 8 3 7 9 4 1 0 12 0 := K 4 2 1 p403 (N 1 0 12 4 (V p406))
lemma p408 : M 4 9 8 6 12 6 7 1 0 8 0 := J 6 3 3 p393 p407
lemma p409 : Aug 2 4 4 0 4 3 3 := Y 3 0 0 p174 p131
lemma p410 : Aug 4 4 4 0 4 6 6 := X 4 0 0 p409 p409
lemma p411 : Aug 4 4 5 3 4 4 3 := Z 3 0 3 (V (U p404)) (U (V (U p100)))
lemma p412 : Aug 4 4 9 3 8 10 3 := Z 3 0 3 p410 p411
lemma p413 : Aug 3 4 4 2 2 3 3 := Y 3 0 2 (U p104) (U p194)
lemma p414 : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U p359)) (V (U p413))
lemma p415 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U p54)) (V (U p54))
lemma p416 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V p415) (V p102)
lemma p417 : Aug 4 5 5 2 4 5 7 := Y 5 1 1 (U p416) (U p140)
lemma p418 : Aug 4 5 9 4 11 9 3 := Z 3 2 2 (V (U p414)) (V p417)
lemma p419 : Aug 4 9 9 7 19 6 6 := Y 6 3 4 p412 p418
lemma p420 : M 4 9 17 13 31 12 0 1 0 8 0 := K 0 6 7 p408 (N 1 0 8 8 p419)
lemma p421 : M 4 17 17 25 47 0 0 1 0 0 0 := J 0 12 13 p381 p420
lemma p422 : M 1 2 2 0 0 0 0 0 0 0 0 := P (by decide)
lemma p423 : M 2 2 1 0 0 0 2 0 1 0 0 := R (by decide)
lemma p424 : M 2 2 1 0 0 0 2 0 1 0 1 := R (by decide)
lemma p425 : M 2 2 2 0 0 0 2 0 1 0 0 := K 2 0 0 p423 p424
lemma p426 : M 3 2 2 0 0 0 2 0 0 0 0 := I 0 0 0 p422 p425
lemma p427 : M 3 2 4 0 0 4 2 0 0 0 0 := K 2 0 0 p426 (N 0 0 0 2 (U (V (U p55))))
lemma p428 : M 3 4 4 0 4 4 3 0 0 0 0 := J 4 0 0 p427 (N 0 0 2 0 (U p216))
lemma p429 : M 2 1 2 0 0 2 0 0 3 0 0 := Q (by decide)
lemma p430 : M 2 1 2 0 0 2 0 0 3 1 0 := Q (by decide)
lemma p431 : M 2 2 2 0 0 2 0 0 3 0 0 := J 2 0 0 p429 p430
lemma p432 : M 2 2 4 0 2 4 0 0 3 0 0 := K 0 0 0 p431 (N 0 3 0 2 (V (U p54)))
lemma p433 : M 2 4 4 0 4 4 1 0 3 0 0 := J 4 0 0 p432 (N 0 3 2 0 p58)
lemma p434 : M 2 2 1 0 0 0 2 0 5 0 0 := R (by decide)
lemma p435 : M 2 2 1 0 0 0 2 0 5 0 1 := R (by decide)
lemma p436 : M 2 2 2 0 0 0 2 0 5 0 0 := K 2 0 0 p434 p435
lemma p437 : M 2 2 4 1 0 1 1 0 5 0 0 := K 1 0 1 p436 (N 0 5 0 2 p34)
lemma p438 : M 2 4 4 2 2 0 2 0 5 0 0 := J 0 1 1 p437 (N 0 5 2 0 (U p86))
lemma p439 : M 4 4 4 2 2 4 3 0 3 0 0 := I 2 0 2 p433 p438
lemma p440 : M 7 4 4 2 2 8 6 0 0 0 0 := I 2 0 2 p428 p439
lemma p441 : Aug 3 4 4 1 5 1 5 := Z 5 1 0 (V (U p56)) (V (U p149))
lemma p442 : Aug 2 4 4 2 4 1 1 := Y 1 1 1 p86 (U p183)
lemma p443 : Aug 4 4 4 4 2 2 2 := X 2 2 2 p442 p442
lemma p444 : Aug 4 4 7 5 3 7 1 := Z 1 1 4 (V (U p441)) p443
lemma p445 : M 7 4 8 7 3 15 1 0 0 0 0 := K 1 2 5 p440 (N 0 0 0 4 (U (V (U p444))))
lemma p446 : Aug 3 4 4 1 1 4 5 := Z 5 1 0 (V (U p56)) (V (U p191))
lemma p447 : Aug 4 4 4 0 2 6 8 := X 2 0 0 p357 p357
lemma p448 : Aug 4 4 7 1 10 13 1 := Z 1 1 0 (V (U p446)) (V (U p447))
lemma p449 : Aug 4 7 8 2 20 2 12 := Z 12 1 1 (V p448) (V p448)
lemma p450 : M 7 8 8 9 5 13 13 0 0 0 0 := J 13 7 2 p445 (N 0 0 4 0 (U p449))
lemma p451 : Aug 3 4 4 0 4 3 6 := Y 3 0 0 (U p114) (U p114)
lemma p452 : Aug 4 4 7 2 8 10 2 := Z 2 0 2 (V (U p451)) (U (V (U p361)))
lemma p453 : Aug 3 4 4 1 5 2 4 := Y 2 1 0 (U p102) (U p114)
lemma p454 : Aug 2 2 2 2 0 0 0 := X 0 1 1 p21 p21
lemma p455 : Aug 2 2 4 2 1 1 0 := Z 0 0 2 p24 p454
lemma p456 : Aug 2 4 4 3 2 0 1 := Y 0 1 2 p86 p455
lemma p457 : Aug 4 4 4 4 1 2 3 := X 1 1 3 p133 (V p456)
lemma p458 : Aug 4 4 7 5 5 5 1 := Z 1 1 4 (V (U p453)) (U (V p457))
lemma p459 : Aug 4 7 8 7 15 3 3 := Z 3 2 5 (V (U p452)) (V p458)
lemma p460 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V p55) (V p55)
lemma p461 : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U p460)) (V (U p151))
lemma p462 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma p463 : Aug 2 3 4 1 2 2 2 := Z 2 1 0 (V p35) (V p309)
lemma p464 : Aug 3 4 4 1 4 2 5 := Y 2 1 0 (U p463) (U p114)
lemma p465 : Aug 4 4 5 2 4 7 3 := Z 3 1 1 (V (U p132)) (V (U p464))
lemma p466 : Aug 4 5 7 3 12 6 3 := Z 3 1 2 (V (U p461)) (V (U p465))
lemma p467 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V p92) p107
lemma p468 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U p55)) p124
lemma p469 : Aug 3 4 5 1 2 6 4 := Y 6 1 0 (U p467) (U p468)
lemma p470 : Aug 2 4 4 0 8 0 4 := Y 0 0 0 (U p287) (U p287)
lemma p471 : Aug 3 4 4 2 6 1 2 := Y 1 1 1 (U p102) (U p102)
lemma p472 : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U p470)) (V (U p471))
lemma p473 : Aug 4 5 7 3 12 10 0 := Z 0 1 2 (V (U p469)) (V (U p472))
lemma p474 : Aug 5 7 8 6 16 3 9 := Z 9 3 3 (V (U p466)) (V (U p473))
lemma p475 : Aug 7 8 9 13 6 12 9 := Z 9 7 6 (V (U p459)) (V (U p474))
lemma p476 : M 7 8 17 22 11 25 0 0 0 0 0 := K 0 9 13 p450 (N 0 0 0 8 p475)
lemma p477 : Aug 3 4 4 0 4 4 5 := Y 4 0 0 (U p460) (U p216)
lemma p478 : Aug 4 4 7 2 9 9 2 := Z 2 0 2 (V (U p477)) (U (V (U p361)))
lemma p479 : Aug 4 4 7 5 4 6 1 := Z 1 1 4 (V (U p453)) p443
lemma p480 : Aug 4 7 8 7 13 3 4 := Z 4 2 5 (V p478) (V p479)
lemma p481 : Aug 3 4 5 2 4 2 4 := Z 4 1 1 (V (U p56)) (V p151)
lemma p482 : Aug 3 4 4 2 2 2 4 := Y 2 1 1 (U p99) (U p99)
lemma p483 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U p359)) (V (U p482))
lemma p484 : Aug 4 5 7 4 10 6 2 := Z 2 2 2 (V (U p481)) (V (U p483))
lemma p485 : Aug 5 7 8 8 12 4 6 := Z 6 4 4 (V (U p484)) (V (U p484))
lemma p486 : Aug 7 8 9 15 7 10 5 := Z 5 7 8 (V (U p480)) (V (U p485))
lemma p487 : Aug 3 4 4 0 0 6 6 := Y 6 0 0 (U p191) (U p191)
lemma p488 : Aug 2 4 4 0 0 4 4 := Y 4 0 0 p287 p287
lemma p489 : Aug 4 4 4 0 0 8 8 := X 0 0 0 p488 p488
lemma p490 : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U p487)) (V (U p489))
lemma p491 : Aug 3 3 4 0 4 4 3 := Z 3 0 0 (V (U p124)) (V (U p124))
lemma p492 : Aug 3 4 5 0 4 7 4 := Z 4 0 0 (V (U p460)) (V p491)
lemma p493 : Aug 2 2 4 0 2 6 0 := Z 0 0 0 (V p387) (V (U p54))
lemma p494 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U p58)) (V (U p493))
lemma p495 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma p496 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U p495)) p387
lemma p497 : Aug 2 3 4 0 3 6 0 := Z 0 0 0 (V (U p113)) (V p496)
lemma p498 : Aug 3 4 4 1 9 1 2 := Z 2 1 0 (V (U p102)) (V (U p497))
lemma p499 : Aug 4 4 5 1 3 3 9 := Z 9 0 1 (V (U p494)) (U (V (U p498)))
lemma p500 : Aug 4 5 7 1 10 13 3 := Z 3 0 1 (V (U p492)) (V p499)
lemma p501 : Aug 4 7 9 1 24 3 13 := Z 13 0 1 (V p490) (V p500)
lemma p502 : Aug 3 4 5 2 6 3 2 := Z 2 1 1 (V (U p99)) (V (U p151))
lemma p503 : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U p359)) (U (V (U p482)))
lemma p504 : Aug 4 5 7 4 9 4 4 := Z 4 2 2 (V (U p502)) (V p503)
lemma p505 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V p113) p138
lemma p506 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U p89)) (V (U p90))
lemma p507 : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U p90)) p506
lemma p508 : Aug 3 5 5 0 5 3 9 := Y 3 0 0 (U p505) p507
lemma p509 : Aug 2 4 5 2 6 0 2 := Z 2 1 1 (V p183) (V p137)
lemma p510 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U p106) p193
lemma p511 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U p138)) (V (U p510))
lemma p512 : Aug 3 4 5 3 5 0 3 := Z 3 0 3 (V (U p149)) (V p511)
lemma p513 : Aug 4 5 5 5 0 3 5 := Y 3 2 3 (U p509) (U p512)
lemma p514 : Aug 5 5 7 5 8 12 0 := Z 0 0 5 (V (U p508)) (U (V (U p513)))
lemma p515 : Aug 5 7 9 9 16 4 4 := Z 4 4 5 (V (U p504)) (V (U p514))
lemma p516 : Aug 7 9 9 10 7 15 17 := Y 15 1 9 (U p501) (U p515)
lemma p517 : Aug 7 9 17 25 14 22 0 := Z 0 15 10 (V p486) (V p516)
lemma p518 : M 7 17 17 47 25 0 0 0 0 0 0 := J 0 22 25 p476 (N 0 0 8 0 p517)
lemma p519 : Aug 11 17 17 74 0 0 0 := (combine (by decide) p421 p518)
lemma p520 : Aug 1 2 20 0 20 10 0 := matrix_leaf (by decide)
lemma p521 : Aug 1 2 20 1 19 0 0 := matrix_leaf (by decide)
lemma p522 : Aug 2 2 20 1 10 19 0 := Y 19 0 1 (U p520) (U p521)
lemma p523 : Aug 2 3 20 2 10 18 0 := Y 18 1 1 (U p521) p522
lemma p524 : Aug 2 5 20 3 20 17 0 := Y 17 1 2 p522 p523
lemma p525 : Aug 2 10 20 6 40 14 0 := Y 14 3 3 p524 p524
lemma p526 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V p92) p138
lemma p527 : Aug 2 3 10 1 9 3 2 := Z 2 0 1 p526 p93
lemma p528 : Aug 2 3 10 2 9 2 1 := Z 1 1 1 p93 p467
lemma p529 : Aug 2 3 20 3 18 5 0 := Z 0 1 2 p527 p528
lemma p530 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U p107)) p125
lemma p531 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma p532 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma p533 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 p54 p43
lemma p534 : Aug 3 3 10 2 5 9 2 := Z 2 1 1 p530 p126
lemma p535 : Aug 1 3 10 0 10 0 2 := matrix_leaf (by decide)
lemma p536 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma p537 : Aug 2 2 10 2 2 6 0 := Z 0 1 1 p533 p533
lemma p538 : Aug 2 3 10 2 8 6 0 := Y 6 0 2 (U p536) p537
lemma p539 : Aug 3 3 10 2 6 8 2 := Y 8 0 2 (U p535) (U p538)
lemma p540 : Aug 3 3 20 4 11 17 0 := Z 0 2 2 p534 p539
lemma p541 : Aug 3 5 20 7 16 14 0 := Y 14 3 4 (U p529) p540
lemma p542 : Aug 3 10 20 14 32 7 0 := Y 7 7 7 p541 p541
lemma p543 : Aug 5 10 20 20 26 21 0 := X 26 6 14 p525 p542
lemma p544 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma p545 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma p546 : Aug 2 2 5 1 0 4 1 := Y 4 0 1 (U p544) (U p545)
lemma p547 : Aug 2 2 10 1 1 8 1 := Z 1 0 1 p145 p546
lemma p548 : Aug 2 2 10 1 2 7 1 := Z 1 0 1 p145 p533
lemma p549 : Aug 2 2 20 2 3 15 0 := Z 0 1 1 p547 p548
lemma p550 : Aug 1 2 20 0 17 12 0 := matrix_leaf (by decide)
lemma p551 : Aug 2 3 20 2 15 15 0 := Y 15 0 2 (U p550) p549
lemma p552 : Aug 2 5 20 4 18 13 0 := Y 13 2 2 p549 p551
lemma p553 : Aug 2 10 20 8 36 9 0 := Y 9 4 4 p552 p552
lemma p554 : Aug 1 2 20 0 12 14 0 := matrix_leaf (by decide)
lemma p555 : Aug 2 2 5 0 2 3 2 := Z 2 0 0 p24 p25
lemma p556 : Aug 2 2 10 1 4 5 1 := Z 1 0 1 p555 p120
lemma p557 : Aug 2 2 20 2 8 10 0 := Z 0 1 1 p556 p556
lemma p558 : Aug 2 3 20 2 22 10 0 := Y 10 0 2 (U p554) p557
lemma p559 : Aug 3 3 10 2 4 10 2 := Z 2 1 1 p530 p530
lemma p560 : Aug 3 3 20 4 8 20 0 := Z 0 2 2 p559 p559
lemma p561 : Aug 3 5 20 6 18 18 0 := Y 18 2 4 (U p558) p560
lemma p562 : Aug 1 3 5 0 6 0 2 := matrix_leaf (by decide)
lemma p563 : Aug 1 3 5 0 6 2 1 := matrix_leaf (by decide)
lemma p564 : Aug 2 3 5 0 6 2 3 := X 6 0 0 p562 p563
lemma p565 : Aug 1 3 3 1 2 0 1 := matrix_leaf (by decide)
lemma p566 : Aug 2 3 3 1 2 1 2 := X 2 0 1 p41 (V p565)
lemma p567 : Aug 2 3 5 1 5 1 2 := Z 2 0 1 (V p92) p566
lemma p568 : Aug 2 3 10 1 11 3 2 := Z 2 0 1 p564 p567
lemma p569 : Aug 2 3 10 2 10 2 1 := Z 1 1 1 p567 p567
lemma p570 : Aug 2 3 20 3 21 5 0 := Z 0 1 2 p568 p569
lemma p571 : Aug 3 5 20 7 13 17 0 := Y 17 3 4 (U p570) p560
lemma p572 : Aug 3 10 20 13 31 11 0 := Y 11 6 7 p561 p571
lemma p573 : Aug 5 10 20 21 23 20 0 := X 23 8 13 p553 p572
lemma p574 : Aug 5 20 20 41 49 0 0 := Y 0 20 21 p543 p573
lemma p575 : Aug 1 3 10 0 15 5 0 := matrix_leaf (by decide)
lemma p576 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V p92) p191
lemma p577 : Aug 2 3 10 0 15 0 3 := Z 3 0 0 p191 p576
lemma p578 : Aug 3 3 10 0 5 15 3 := Y 15 0 0 (U p575) (U p577)
lemma p579 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma p580 : Aug 3 3 5 0 3 7 3 := X 3 0 0 p579 p505
lemma p581 : Aug 2 3 3 0 3 0 4 := X 3 0 0 p41 p41
lemma p582 : Aug 3 3 3 3 0 0 2 := X 0 0 3 p41 p510
lemma p583 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U p581)) (U (V p582))
lemma p584 : Aug 3 3 10 3 5 11 0 := Z 0 0 3 p580 p583
lemma p585 : Aug 3 3 20 3 10 26 0 := Z 0 0 3 p578 p584
lemma p586 : Aug 1 2 20 0 9 16 0 := matrix_leaf (by decide)
lemma p587 : Aug 2 2 10 1 3 6 1 := Z 1 0 1 p555 p533
lemma p588 : Aug 2 2 20 2 7 11 0 := Z 0 1 1 p587 p556
lemma p589 : Aug 2 3 20 2 27 7 0 := Y 7 0 2 (U p586) (U p588)
lemma p590 : Aug 3 5 20 5 17 24 0 := Y 24 2 3 (U p589) p585
lemma p591 : Aug 3 8 20 8 27 21 0 := Y 21 3 5 p585 p590
lemma p592 : Aug 3 3 10 1 3 9 4 := Y 9 0 1 (U p535) (U p527)
lemma p593 : Aug 3 3 5 2 1 3 3 := Y 3 0 2 (U p531) (U p122)
lemma p594 : Aug 3 3 10 4 2 6 1 := Z 1 2 2 p593 p593
lemma p595 : Aug 3 3 20 5 5 15 0 := Z 0 1 4 p592 p594
lemma p596 : Aug 2 3 10 2 8 3 1 := Z 1 1 1 p93 p567
lemma p597 : Aug 2 3 20 3 17 6 0 := Z 0 1 2 p527 p596
lemma p598 : Aug 3 3 20 4 12 16 0 := Z 0 2 2 p539 p539
lemma p599 : Aug 3 5 20 7 18 13 0 := Y 13 3 4 (U p597) p598
lemma p600 : Aug 3 8 20 12 23 8 0 := Y 8 5 7 p595 p599
lemma p601 : Aug 6 8 20 20 15 29 0 := X 15 8 12 p591 p600
lemma p602 : Aug 1 3 10 0 6 8 0 := matrix_leaf (by decide)
lemma p603 : Aug 2 3 10 0 6 6 3 := Z 3 0 0 p505 p505
lemma p604 : Aug 3 3 10 0 6 14 3 := X 6 0 0 p602 p603
lemma p605 : Aug 3 6 10 3 11 11 3 := Y 11 0 3 p604 p584
lemma p606 : Aug 3 6 10 4 10 7 4 := Y 7 2 2 p534 p534
lemma p607 : Aug 6 6 10 7 7 18 7 := X 7 3 4 p605 p606
lemma p608 : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V p24) p131
lemma p609 : Aug 2 2 10 0 6 9 1 := Z 1 0 0 p58 p608
lemma p610 : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V p24) (U p183)
lemma p611 : Aug 2 2 10 1 6 8 0 := Z 0 0 1 p58 p610
lemma p612 : Aug 2 4 10 1 12 8 1 := Y 8 0 1 p609 p611
lemma p613 : Aug 2 6 10 2 13 7 2 := Y 7 1 1 p547 p612
lemma p614 : Aug 2 3 10 1 6 5 2 := Z 2 0 1 p505 p93
lemma p615 : Aug 2 3 10 2 6 4 1 := Z 1 1 1 p93 p93
lemma p616 : Aug 2 6 10 3 12 3 3 := Y 3 1 2 p614 p615
lemma p617 : Aug 4 6 10 5 10 10 5 := X 10 2 3 p613 p616
lemma p618 : Aug 6 6 10 7 8 17 7 := X 8 2 5 p613 p617
lemma p619 : Aug 6 6 20 14 15 35 0 := Z 0 7 7 p607 p618
lemma p620 : Aug 2 3 10 1 12 1 2 := Z 2 0 1 p526 p467
lemma p621 : Aug 2 2 10 0 7 8 1 := Z 1 0 0 p131 p608
lemma p622 : Aug 2 3 10 0 13 8 1 := Y 8 0 0 (U p536) p621
lemma p623 : Aug 3 4 10 1 9 12 3 := Y 12 0 1 (U p622) (U p620)
lemma p624 : Aug 3 6 10 2 10 11 5 := Y 11 1 1 (U p620) p623
lemma p625 : Aug 3 4 5 2 0 5 4 := Y 5 1 1 (U p467) (U p467)
lemma p626 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V p92) p510
lemma p627 : Aug 3 4 5 3 1 3 3 := Y 3 0 3 (U p526) (U p626)
lemma p628 : Aug 3 4 10 5 1 8 1 := Z 1 2 3 p625 p627
lemma p629 : Aug 3 6 10 5 9 8 2 := Y 8 0 5 (U p622) p628
lemma p630 : Aug 3 6 20 7 19 19 0 := Z 0 2 5 p624 p629
lemma p631 : Aug 3 3 20 4 9 19 0 := Z 0 2 2 p559 p534
lemma p632 : Aug 3 6 20 8 18 15 0 := Y 15 4 4 p631 p631
lemma p633 : Aug 6 6 20 15 11 34 0 := X 11 7 8 p630 p632
lemma p634 : Aug 6 12 20 29 26 20 0 := Y 20 14 15 p619 p633
lemma p635 : Aug 6 20 20 49 41 0 0 := Y 0 20 29 p601 p634
lemma p636 : Aug 11 20 20 90 0 0 0 := X 0 41 49 p574 p635
lemma p637 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U p312)) (V p92)
lemma p638 : Aug 2 3 5 0 8 0 3 := Z 3 0 0 (V p92) p637
lemma p639 : Aug 2 3 11 1 14 1 2 := Z 2 0 1 p638 p160
lemma p640 : Aug 2 3 12 2 12 2 1 := Z 1 1 1 p160 p160
lemma p641 : Aug 2 3 23 3 26 3 0 := Z 0 1 2 p639 p640
lemma p642 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma p643 : Aug 3 3 5 0 4 6 3 := Y 6 0 0 (U p642) (U p526)
lemma p644 : Aug 3 3 6 0 4 8 3 := Z 3 0 0 (V p125) (V p125)
lemma p645 : Aug 3 3 11 0 8 14 3 := Z 3 0 0 p643 p644
lemma p646 : Aug 1 3 12 0 15 7 0 := matrix_leaf (by decide)
lemma p647 : Aug 2 3 6 2 6 0 1 := Z 1 1 1 p107 p107
lemma p648 : Aug 2 3 12 3 12 1 0 := Z 0 1 2 p160 p647
lemma p649 : Aug 3 3 12 3 8 12 0 := Y 12 0 3 (U p646) (U p648)
lemma p650 : Aug 3 3 23 3 16 26 0 := Z 0 0 3 p645 p649
lemma p651 : Aug 3 5 23 6 19 23 0 := Y 23 3 3 (U p641) p650
lemma p652 : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma p653 : Aug 3 3 3 1 0 3 4 := Y 3 0 1 (U p652) (U p107)
lemma p654 : Aug 3 3 6 1 2 7 3 := Z 3 0 1 p125 (V p653)
lemma p655 : Aug 3 3 11 2 4 12 2 := Z 2 1 1 p530 p654
lemma p656 : Aug 1 3 6 0 7 0 2 := matrix_leaf (by decide)
lemma p657 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma p658 : Aug 2 3 6 1 6 3 1 := Y 3 0 1 (U p657) p53
lemma p659 : Aug 3 3 6 1 3 6 3 := Y 6 0 1 (U p656) (U p658)
lemma p660 : Aug 3 3 12 2 5 13 2 := Z 2 1 1 p654 p659
lemma p661 : Aug 3 3 23 4 9 25 0 := Z 0 2 2 p655 p660
lemma p662 : Aug 3 6 23 8 18 21 0 := Y 21 4 4 p661 p661
lemma p663 : Aug 3 11 23 14 37 15 0 := Y 15 6 8 p651 p662
lemma p664 : Aug 1 3 11 0 15 6 0 := matrix_leaf (by decide)
lemma p665 : Aug 2 3 11 0 15 1 3 := Z 3 0 0 p526 p576
lemma p666 : Aug 3 3 11 0 7 15 3 := Y 15 0 0 (U p664) (U p665)
lemma p667 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U p107)) (V (U p107))
lemma p668 : Aug 3 3 6 3 0 6 1 := Z 1 1 2 (V (U p107)) p667
lemma p669 : Aug 3 3 11 4 2 11 0 := Z 0 1 3 p530 p668
lemma p670 : Aug 3 6 11 4 9 11 3 := Y 11 0 4 p666 p669
lemma p671 : Aug 3 3 3 0 3 3 3 := X 3 0 0 p41 (V p138)
lemma p672 : Aug 3 3 6 0 5 7 3 := Z 3 0 0 (V p125) p671
lemma p673 : Aug 3 3 12 0 10 14 3 := Z 3 0 0 p672 p672
lemma p674 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma p675 : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma p676 : Aug 2 3 6 0 6 4 2 := X 6 0 0 p674 p675
lemma p677 : Aug 3 3 6 0 4 6 4 := Y 6 0 0 (U p674) (U p676)
lemma p678 : Aug 3 3 6 3 1 5 1 := Z 1 1 2 (V (U p107)) p108
lemma p679 : Aug 3 3 12 3 5 11 1 := Z 1 0 3 p677 p678
lemma p680 : Aug 3 6 12 3 15 11 4 := Y 11 0 3 p673 p679
lemma p681 : Aug 3 6 23 7 24 22 0 := Z 0 4 3 p670 p680
lemma p682 : Aug 2 3 11 2 12 1 1 := Z 1 1 1 p467 p160
lemma p683 : Aug 1 2 11 0 6 8 0 := matrix_leaf (by decide)
lemma p684 : Aug 2 2 11 1 5 5 1 := Z 1 0 1 p555 (U p53)
lemma p685 : Aug 2 3 11 1 13 5 1 := Y 5 0 1 (U p683) p684
lemma p686 : Aug 3 4 11 3 6 11 2 := Y 11 1 2 (U p685) (U p682)
lemma p687 : Aug 3 6 11 5 7 9 3 := Y 9 2 3 (U p682) p686
lemma p688 : Aug 1 2 12 0 6 9 0 := matrix_leaf (by decide)
lemma p689 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U p25) p25
lemma p690 : Aug 2 2 12 0 6 6 2 := Z 2 0 0 p689 p689
lemma p691 : Aug 2 3 12 0 15 6 2 := Y 6 0 0 (U p688) p690
lemma p692 : Aug 2 3 6 0 6 2 3 := Z 3 0 0 p138 p138
lemma p693 : Aug 2 3 12 0 15 2 3 := Z 3 0 0 p692 p576
lemma p694 : Aug 3 4 12 3 3 12 3 := Y 12 0 3 (U p693) (U p648)
lemma p695 : Aug 3 6 12 3 9 12 5 := Y 12 0 3 (U p691) p694
lemma p696 : Aug 3 6 23 8 16 21 0 := Z 0 5 3 p687 p695
lemma p697 : Aug 3 12 23 15 40 14 0 := Y 14 7 8 p681 p696
lemma p698 : Aug 3 23 23 29 77 0 0 := Y 0 14 15 p663 p697
lemma p699 : Aug 2 4 4 0 10 0 3 := Y 0 0 0 (U p286) p191
lemma p700 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma p701 : Aug 3 4 4 1 9 0 3 := X 9 1 0 p700 p699
lemma p702 : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U p699)) (V (U p701))
lemma p703 : Aug 1 5 7 0 5 6 0 := matrix_leaf (by decide)
lemma p704 : Aug 3 3 7 2 2 7 2 := Z 2 0 2 p125 p667
lemma p705 : Aug 3 5 7 2 3 7 5 := Y 7 0 2 (U p192) p704
lemma p706 : Aug 4 5 7 2 3 13 5 := X 3 0 2 p703 p705
lemma p707 : Aug 4 5 11 3 3 22 4 := Z 4 1 2 (V p702) p706
lemma p708 : Aug 1 2 12 0 4 10 0 := matrix_leaf (by decide)
lemma p709 : Aug 2 4 12 2 22 2 1 := Y 2 0 2 (U p708) p640
lemma p710 : Aug 1 4 12 0 24 0 2 := matrix_leaf (by decide)
lemma p711 : Aug 1 2 12 0 12 6 0 := matrix_leaf (by decide)
lemma p712 : Aug 1 2 12 1 11 0 0 := matrix_leaf (by decide)
lemma p713 : Aug 2 2 12 1 6 11 0 := Y 11 0 1 (U p711) (U p712)
lemma p714 : Aug 2 4 12 2 22 5 0 := Y 5 1 1 (U p713) (U p713)
lemma p715 : Aug 3 4 12 2 22 5 2 := X 22 0 2 p710 p714
lemma p716 : Aug 4 5 12 4 7 20 3 := Y 20 2 2 (U p709) (U p715)
lemma p717 : Aug 4 5 23 7 10 42 0 := Z 0 3 4 p707 p716
lemma p718 : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma p719 : Aug 2 2 5 0 2 8 0 := X 2 0 0 p718 p718
lemma p720 : Aug 2 2 3 0 0 6 0 := X 0 0 0 p247 p247
lemma p721 : Aug 2 2 6 0 3 9 0 := Z 0 0 0 p720 p92
lemma p722 : Aug 2 2 11 0 5 17 0 := Z 0 0 0 p719 p721
lemma p723 : Aug 2 2 12 0 6 18 0 := X 6 0 0 p688 p688
lemma p724 : Aug 2 2 23 0 11 35 0 := Z 0 0 0 p722 p723
lemma p725 : Aug 2 4 23 0 22 35 0 := Y 35 0 0 p724 p724
lemma p726 : Aug 2 6 23 0 33 35 0 := Y 35 0 0 p724 p725
lemma p727 : Aug 2 2 11 1 4 6 1 := Z 1 0 1 p555 p53
lemma p728 : Aug 2 2 12 1 5 6 1 := Z 1 0 1 p689 p53
lemma p729 : Aug 2 2 23 2 9 12 0 := Z 0 1 1 p727 p728
lemma p730 : Aug 2 4 23 4 18 10 0 := Y 10 2 2 p729 p729
lemma p731 : Aug 2 6 23 6 27 8 0 := Y 8 2 4 p729 p730
lemma p732 : Aug 4 6 23 6 27 43 0 := X 27 0 6 p726 p731
lemma p733 : Aug 4 11 23 13 37 36 0 := Y 36 7 6 p717 p732
lemma p734 : Aug 4 4 23 8 14 20 0 := X 14 4 4 p730 p730
lemma p735 : Aug 1 7 11 0 11 0 6 := matrix_leaf (by decide)
lemma p736 : Aug 3 3 11 4 3 10 0 := Z 0 1 3 p530 p678
lemma p737 : Aug 3 4 5 0 2 6 6 := Y 6 0 0 (U p526) (U p526)
lemma p738 : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U p191)) p446
lemma p739 : Aug 3 4 11 1 3 13 5 := Z 5 0 1 p737 p738
lemma p740 : Aug 3 7 11 5 6 9 5 := Y 9 4 1 p736 p739
lemma p741 : Aug 4 7 11 5 6 9 11 := X 6 0 5 p735 p740
lemma p742 : Aug 2 3 6 1 3 3 2 := Z 2 0 1 p138 p36
lemma p743 : Aug 3 4 6 2 6 2 4 := Y 2 1 1 (U p742) (U p742)
lemma p744 : Aug 1 4 6 0 6 0 3 := matrix_leaf (by decide)
lemma p745 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma p746 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma p747 : Aug 2 2 6 1 3 5 0 := Y 5 0 1 (U p745) (U p746)
lemma p748 : Aug 2 2 6 2 0 4 0 := Y 4 1 1 (U p746) (U p746)
lemma p749 : Aug 2 4 6 3 3 3 0 := Y 3 1 2 p747 p748
lemma p750 : Aug 3 4 6 3 3 3 3 := X 3 0 3 p744 p749
lemma p751 : Aug 3 4 12 5 9 5 1 := Z 1 2 3 p743 p750
lemma p752 : Aug 4 4 6 2 1 5 8 := Z 8 1 1 (V (U p701)) (V (U p498))
lemma p753 : Aug 2 4 4 2 8 0 0 := X 8 1 1 p700 p700
lemma p754 : Aug 3 4 4 3 7 0 0 := X 7 1 2 p700 p753
lemma p755 : Aug 4 4 6 4 0 3 6 := Z 6 1 3 (V (U p701)) (V (U p754))
lemma p756 : Aug 4 4 12 6 1 8 4 := Z 4 2 4 p752 p755
lemma p757 : Aug 4 7 12 11 6 3 5 := Y 3 5 6 (U p751) p756
lemma p758 : Aug 4 7 23 16 12 12 0 := Z 0 5 11 p741 p757
lemma p759 : Aug 4 11 23 24 26 4 0 := Y 4 8 16 p734 p758
lemma p760 : Aug 8 11 23 37 13 40 0 := X 13 13 24 p733 p759
lemma p761 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U p25)) p90
lemma p762 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma p763 : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U p762) (U p745)
lemma p764 : Aug 2 3 6 0 6 6 1 := Y 6 0 0 (U p745) p763
lemma p765 : Aug 2 3 11 0 14 9 1 := Z 1 0 0 p761 p764
lemma p766 : Aug 2 3 12 1 12 11 0 := Y 11 0 1 (U p711) p713
lemma p767 : Aug 2 3 23 1 26 20 0 := Z 0 0 1 p765 p766
lemma p768 : Aug 1 2 11 0 11 0 1 := matrix_leaf (by decide)
lemma p769 : Aug 1 2 11 1 10 0 0 := matrix_leaf (by decide)
lemma p770 : Aug 2 2 11 1 0 10 1 := Y 10 0 1 (U p768) (U p769)
lemma p771 : Aug 2 3 11 1 0 10 2 := Y 10 0 1 (U p768) p770
lemma p772 : Aug 2 2 6 1 0 5 1 := Y 5 0 1 (U p762) (U p746)
lemma p773 : Aug 2 3 6 1 0 5 2 := Y 5 0 1 (U p762) p772
lemma p774 : Aug 2 3 12 2 3 8 1 := Z 1 1 1 p773 p742
lemma p775 : Aug 2 3 23 3 3 18 0 := Z 0 1 2 p771 p774
lemma p776 : Aug 2 6 23 4 29 17 0 := Y 17 1 3 p767 p775
lemma p777 : Aug 1 2 23 0 21 13 0 := matrix_leaf (by decide)
lemma p778 : Aug 1 2 5 0 0 0 2 := matrix_leaf (by decide)
lemma p779 : Aug 1 2 5 0 0 5 0 := matrix_leaf (by decide)
lemma p780 : Aug 2 2 5 0 0 5 2 := X 0 0 0 p778 p779
lemma p781 : Aug 2 2 6 1 1 4 1 := Z 1 0 1 p25 p35
lemma p782 : Aug 2 2 11 1 1 9 1 := Z 1 0 1 p780 p781
lemma p783 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 p113 p25
lemma p784 : Aug 2 2 12 1 1 10 1 := Z 1 0 1 p783 p772
lemma p785 : Aug 2 2 23 2 2 19 0 := Z 0 1 1 p782 p784
lemma p786 : Aug 2 3 23 2 15 19 0 := Y 19 0 2 (U p777) p785
lemma p787 : Aug 2 6 23 5 18 16 0 := Y 16 2 3 p786 p775
lemma p788 : Aug 2 12 23 9 47 12 0 := Y 12 4 5 p776 p787
lemma p789 : Aug 4 12 23 18 38 24 0 := X 38 9 9 p788 p788
lemma p790 : Aug 1 2 23 0 23 12 0 := matrix_leaf (by decide)
lemma p791 : Aug 1 2 23 1 22 0 0 := matrix_leaf (by decide)
lemma p792 : Aug 2 2 23 1 12 22 0 := Y 22 0 1 (U p790) (U p791)
lemma p793 : Aug 2 2 23 2 10 11 0 := Z 0 1 1 p684 p728
lemma p794 : Aug 2 4 23 3 32 10 0 := Y 10 1 2 (U p792) p793
lemma p795 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 p25 p25
lemma p796 : Aug 2 2 11 0 3 8 2 := Z 2 0 0 p145 p795
lemma p797 : Aug 2 2 11 1 3 7 1 := Z 1 0 1 p145 p53
lemma p798 : Aug 2 4 11 1 6 7 3 := Y 7 0 1 p796 p797
lemma p799 : Aug 2 2 11 1 2 8 1 := Z 1 0 1 p145 p781
lemma p800 : Aug 2 2 11 2 2 7 0 := Z 0 1 1 p533 p781
lemma p801 : Aug 2 4 11 3 4 6 1 := Y 6 1 2 p799 p800
lemma p802 : Aug 4 4 11 4 3 13 4 := X 3 1 3 p798 p801
lemma p803 : Aug 2 2 12 1 3 8 1 := Z 1 0 1 p795 p781
lemma p804 : Aug 2 4 12 2 6 7 2 := Y 7 1 1 p803 p803
lemma p805 : Aug 4 4 12 4 4 14 4 := X 4 2 2 p804 p804
lemma p806 : Aug 4 4 23 8 7 27 0 := Z 0 4 4 p802 p805
lemma p807 : Aug 4 6 23 11 17 24 0 := Y 24 3 8 (U p794) p806
lemma p808 : Aug 4 12 23 22 34 13 0 := Y 13 11 11 p807 p807
lemma p809 : Aug 8 12 23 40 16 37 0 := X 16 18 22 p789 p808
lemma p810 : Aug 8 23 23 77 29 0 0 := Y 0 37 40 p760 p809
lemma p811 : Aug 11 23 23 106 0 0 0 := X 0 29 77 p698 p810
lemma p812 : Aug 2 3 3 0 6 0 2 := Z 2 0 0 (V (U p82)) (V (U p55))
lemma p813 : Aug 3 3 3 0 0 3 6 := Z 6 0 0 (V (U p89)) (V (U p812))
lemma p814 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U p171)) (V (U p813))
lemma p815 : Aug 3 5 6 0 13 3 6 := Z 6 0 0 (V p643) (V (U p814))
lemma p816 : Aug 2 3 6 0 3 4 3 := Z 3 0 0 p171 p138
lemma p817 : Aug 3 5 6 3 10 0 4 := Y 0 0 3 (U p816) (U p668)
lemma p818 : Aug 5 6 6 3 3 10 10 := Z 10 0 3 (V (U p815)) (V (U p817))
lemma p819 : Aug 2 3 6 1 9 3 0 := Z 0 0 1 p90 (V p107)
lemma p820 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U p812)) (V (U p90))
lemma p821 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma p822 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U p581)) (V (U p138))
lemma p823 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U p820)) (V (U p822))
lemma p824 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U p138)) (V (U p138))
lemma p825 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma p826 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U p41) (U p138)
lemma p827 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U p825)) p826
lemma p828 : Aug 3 4 6 1 9 7 1 := Z 1 0 1 (V (U p824)) (V (U p827))
lemma p829 : Aug 4 6 6 1 16 2 9 := Z 9 0 1 (V (U p823)) (V (U p828))
lemma p830 : Aug 6 6 6 3 3 11 14 := Z 14 2 1 (V (U p61)) (V (U p829))
lemma p831 : Aug 6 6 11 6 21 24 0 := Z 0 3 3 (V (U p818)) (V (U p830))
lemma p832 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U p36)) (V (U p826))
lemma p833 : Aug 3 5 6 2 9 3 4 := Z 4 1 1 (V p530) (V (U p832))
lemma p834 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V p25) (V p25)
lemma p835 : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U p834)) (V (U p824))
lemma p836 : Aug 3 4 5 2 8 4 0 := Z 0 0 2 (V (U p834)) (V (U p667))
lemma p837 : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U p835)) (V (U p836))
lemma p838 : Aug 5 6 7 4 5 12 7 := Z 7 2 2 (V (U p833)) (V (U p837))
lemma p839 : Aug 3 3 6 0 6 10 1 := Z 1 0 0 (V (U p826)) (V (U p826))
lemma p840 : Aug 3 3 4 2 2 2 2 := Z 2 1 1 (V (U p105)) (V (U p105))
lemma p841 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U p105)) p840
lemma p842 : Aug 3 6 6 3 13 2 3 := Z 3 0 3 (V (U p839)) (V p841)
lemma p843 : Aug 4 6 6 2 14 2 8 := Z 8 1 1 (V (U p828)) (V (U p828))
lemma p844 : Aug 6 6 7 5 4 11 11 := Z 11 3 2 (V (U p842)) (V (U p843))
lemma p845 : Aug 6 7 11 9 23 18 0 := Z 0 4 5 (V (U p838)) (V (U p844))
lemma p846 : Aug 6 11 13 15 47 0 12 := Z 12 6 9 (V (U p831)) (V p845)
lemma p847 : Aug 2 4 5 2 7 2 0 := Z 0 1 1 (V (U p86)) (V p56)
lemma p848 : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U p357)) (U (V (U p446)))
lemma p849 : Aug 4 5 6 3 10 1 6 := Z 6 2 1 (V (U p847)) (V p848)
lemma p850 : Aug 5 6 7 3 4 12 10 := Z 10 0 3 (V (U p815)) (V (U p849))
lemma p851 : Aug 3 3 6 0 7 9 1 := Z 1 0 0 (V (U p506)) (U (V (U p826)))
lemma p852 : Aug 3 3 6 1 7 8 0 := Z 0 0 1 (V (U p826)) (U (V (U p653)))
lemma p853 : Aug 3 6 6 1 14 1 8 := Z 8 0 1 (V p851) (V p852)
lemma p854 : Aug 3 4 6 2 8 5 1 := Z 1 0 2 (V (U p139)) (V (U p108))
lemma p855 : Aug 4 6 6 3 12 2 7 := Z 7 1 2 (V (U p828)) (V (U p854))
lemma p856 : Aug 6 6 7 4 3 15 11 := Z 11 1 3 (V (U p853)) (V (U p855))
lemma p857 : Aug 6 7 11 7 27 21 0 := Z 0 3 4 (V (U p850)) (V (U p856))
lemma p858 : Aug 2 4 5 0 11 2 2 := Z 2 0 0 (V (U p58)) (V p59)
lemma p859 : Aug 2 5 7 0 18 4 2 := Z 2 0 0 (V p468) (V p858)
lemma p860 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma p861 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U p54)) p92
lemma p862 : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U p25)) (V p138)
lemma p863 : Aug 2 5 5 0 10 1 5 := Z 5 0 0 (V p861) (V p862)
lemma p864 : Aug 3 5 5 0 10 1 8 := X 10 0 0 p860 p863
lemma p865 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U p287)) (V p191)
lemma p866 : Aug 4 5 5 0 10 2 10 := Z 10 0 0 (V (U p865)) (V (U p835))
lemma p867 : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U p864)) (V (U p866))
lemma p868 : Aug 5 7 7 0 7 12 18 := Z 18 0 0 (V (U p859)) (V p867)
lemma p869 : Aug 3 3 7 0 5 9 3 := Z 3 0 0 (V p125) p139
lemma p870 : Aug 3 4 7 0 2 9 6 := Z 6 0 0 (V p824) p487
lemma p871 : Aug 3 7 7 0 7 9 9 := Z 9 0 0 (V p869) (V p870)
lemma p872 : Aug 3 3 4 3 0 4 0 := Z 0 0 3 (V (U p581)) (V (U p510))
lemma p873 : Aug 3 3 7 3 0 10 0 := Z 0 0 3 (V p813) p872
lemma p874 : Aug 3 3 4 0 0 4 6 := Z 6 0 0 (V (U p812)) (V (U p812))
lemma p875 : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U p55)) (V (U p193))
lemma p876 : Aug 3 4 4 4 0 0 3 := Z 3 2 2 (V (U p875)) (V (U p875))
lemma p877 : Aug 3 4 7 4 0 9 0 := Z 0 0 4 (V p874) (V p876)
lemma p878 : Aug 3 7 7 7 0 0 6 := Z 6 3 4 (V p873) (V p877)
lemma p879 : Aug 6 7 7 7 0 9 15 := X 0 0 7 p871 p878
lemma p880 : Aug 7 7 11 7 27 27 0 := Z 0 0 7 (V (U p868)) (U (V (U p879)))
lemma p881 : Aug 7 11 13 14 48 0 20 := Z 20 7 7 (V (U p857)) (V p880)
lemma p882 : Aug 11 13 13 29 0 32 33 := Z 33 15 14 (V (U p846)) (V (U p881))
lemma p883 : Aug 3 3 6 0 8 8 1 := Z 1 0 0 (V (U p826)) (U (V (U p826)))
lemma p884 : Aug 3 6 6 0 16 2 8 := Z 8 0 0 (V p883) (V p883)
lemma p885 : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U p82)) (V (U p193))
lemma p886 : Aug 3 3 6 3 4 4 0 := Z 0 0 3 (V p125) (U (V p582))
lemma p887 : Aug 3 6 6 3 13 1 4 := Z 4 0 3 (V (U p851)) (V p886)
lemma p888 : Aug 6 6 6 3 3 12 13 := Z 13 0 3 (V (U p884)) (V (U p887))
lemma p889 : Aug 6 6 11 6 22 23 0 := Z 0 3 3 (V (U p818)) (V (U p888))
lemma p890 : Aug 3 3 3 1 1 3 3 := Z 3 0 1 (V (U p652)) (V (U p105))
lemma p891 : Aug 3 3 6 1 6 7 1 := Z 1 0 1 (V (U p125)) (V (U p890))
lemma p892 : Aug 3 6 6 2 14 1 6 := Z 6 1 1 (V p891) (V (U p852))
lemma p893 : Aug 6 6 7 4 3 14 12 := Z 12 2 2 (V (U p892)) (V (U p843))
lemma p894 : Aug 6 7 11 7 26 22 0 := Z 0 3 4 (V (U p850)) (V (U p893))
lemma p895 : Aug 6 11 13 13 48 0 16 := Z 16 6 7 (V p889) (V p894)
lemma p896 : Aug 3 3 5 1 4 8 0 := Z 0 1 0 (V (U p36)) (V (U p506))
lemma p897 : Aug 3 5 6 2 8 0 7 := Z 7 1 1 (V p896) (V p896)
lemma p898 : Aug 4 5 6 3 7 7 3 := Z 3 1 2 (V (U p461)) (V (U p481))
lemma p899 : Aug 5 6 7 5 7 10 5 := Z 5 2 3 (V (U p897)) (V (U p898))
lemma p900 : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U p105)) p108
lemma p901 : Aug 3 6 6 3 11 2 4 := Z 4 0 3 (V (U p851)) (V p900)
lemma p902 : Aug 2 4 6 1 8 4 1 := Z 1 0 1 (V p104) (V p99)
lemma p903 : Aug 4 4 4 2 3 4 4 := Z 4 0 2 (V (U p404)) (V (U p442))
lemma p904 : Aug 4 4 6 3 6 6 2 := Z 2 1 2 (V (U p132)) (V (U p903))
lemma p905 : Aug 4 6 6 4 10 3 5 := Z 5 1 3 (V (U p902)) (V p904)
lemma p906 : Aug 6 6 7 7 5 9 7 := Z 7 3 4 (V (U p901)) (V (U p905))
lemma p907 : Aug 6 7 11 12 19 12 0 := Z 0 5 7 (V (U p899)) (V (U p906))
lemma p908 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V p25) p124
lemma p909 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma p910 : Aug 2 5 5 0 15 2 2 := Z 2 0 0 (V (U p719)) (V p468)
lemma p911 : Aug 3 5 5 0 15 2 4 := X 15 0 0 p909 p910
lemma p912 : Aug 3 5 7 0 19 4 4 := Z 4 0 0 (V (U p908)) p911
lemma p913 : Aug 2 4 5 0 7 4 2 := Z 2 0 0 (V p112) (V p104)
lemma p914 : Aug 2 2 5 0 4 6 0 := Z 0 0 0 (V (U p54)) p55
lemma p915 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U p113)) (V p812)
lemma p916 : Aug 2 5 5 0 15 0 4 := Z 4 0 0 (V (U p914)) (V p915)
lemma p917 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V p387) p92
lemma p918 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U p917)) (V p761)
lemma p919 : Aug 4 5 5 0 15 1 7 := X 15 0 0 p916 p918
lemma p920 : Aug 4 5 7 0 19 3 7 := Z 7 0 0 (V (U p913)) p919
lemma p921 : Aug 5 7 7 0 7 11 19 := Z 19 0 0 (V (U p912)) (V (U p920))
lemma p922 : Aug 3 3 6 3 3 5 0 := Z 0 0 3 (V p826) (U (V p582))
lemma p923 : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma p924 : Aug 3 4 6 3 9 3 0 := Z 0 1 2 (V (U p117)) (V (U p108))
lemma p925 : Aug 3 6 7 6 14 0 0 := Z 0 3 3 (V (U p922)) (V p924)
lemma p926 : Aug 3 3 4 0 0 8 3 := Z 3 0 0 (V (U p581)) (V (U p581))
lemma p927 : Aug 3 4 6 0 12 9 0 := Z 0 0 0 (V (U p874)) (V (U p926))
lemma p928 : Aug 2 2 4 1 0 3 1 := Z 1 0 1 p54 p34
lemma p929 : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V p287) (V p928)
lemma p930 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U p30)) p92
lemma p931 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V p131) (V (U p930))
lemma p932 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U p470)) (V (U p931))
lemma p933 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U p929)) (V (U p932))
lemma p934 : Aug 4 6 7 1 19 0 11 := Z 11 0 1 (V (U p927)) (V p933)
lemma p935 : Aug 6 7 7 7 0 11 13 := Z 13 6 1 (V (U p925)) (V (U p934))
lemma p936 : Aug 7 7 11 7 24 30 0 := Z 0 0 7 (V (U p921)) (U (V (U p935)))
lemma p937 : Aug 7 11 13 19 42 0 12 := Z 12 12 7 (V (U p907)) (V (U p936))
lemma p938 : Aug 11 13 13 32 0 28 29 := Z 29 13 19 (V (U p895)) (V (U p937))
lemma p939 : Aug 11 13 26 61 0 61 0 := Z 0 29 32 (V p882) p938
lemma p940 : Aug 11 26 26 122 0 0 0 := Z 0 61 61 (V p939) (V p939)
lemma p941 : Aug 2 3 7 0 3 5 3 := Z 3 0 0 p171 p114
lemma p942 : Aug 2 3 4 1 0 3 2 := Y 3 0 1 (U p13) p928
lemma p943 : Aug 2 3 8 1 3 5 2 := Z 2 0 1 p114 p942
lemma p944 : Aug 2 3 15 1 6 10 2 := Z 2 0 1 p941 p943
lemma p945 : Aug 3 3 7 0 2 12 3 := Z 3 0 0 (V p826) p822
lemma p946 : Aug 3 3 8 3 2 10 0 := Z 0 0 3 p822 p511
lemma p947 : Aug 3 3 15 3 4 22 0 := Z 0 0 3 p945 p946
lemma p948 : Aug 3 5 15 4 32 3 2 := Y 3 1 3 (U p944) (U p947)
lemma p949 : Aug 1 2 7 0 0 0 2 := matrix_leaf (by decide)
lemma p950 : Aug 1 2 7 0 0 7 0 := matrix_leaf (by decide)
lemma p951 : Aug 2 2 7 0 0 7 2 := X 0 0 0 p949 p950
lemma p952 : Aug 2 2 15 0 1 14 2 := Z 2 0 0 p951 p288
lemma p953 : Aug 2 3 7 1 9 0 2 := Z 2 1 0 p107 p191
lemma p954 : Aug 2 3 8 0 12 0 3 := Z 3 0 0 p191 p191
lemma p955 : Aug 2 3 15 1 21 0 2 := Z 2 1 0 p953 p954
lemma p956 : Aug 2 5 15 1 35 0 4 := Y 0 0 1 (U p952) p955
lemma p957 : Aug 4 5 15 2 34 0 8 := X 34 1 1 p956 p956
lemma p958 : Aug 5 7 15 6 3 30 10 := Y 30 4 2 (U p948) (U p957)
lemma p959 : Aug 2 3 16 2 8 14 0 := Y 14 1 1 (U p274) p275
lemma p960 : Aug 1 2 16 0 16 0 1 := matrix_leaf (by decide)
lemma p961 : Aug 2 2 16 1 0 15 1 := Y 15 0 1 (U p960) (U p274)
lemma p962 : Aug 2 2 16 2 0 14 0 := Y 14 1 1 (U p274) (U p274)
lemma p963 : Aug 2 4 16 3 0 13 1 := Y 13 1 2 p961 p962
lemma p964 : Aug 2 7 16 5 8 11 1 := Y 11 2 3 p959 p963
lemma p965 : Aug 2 3 8 0 9 2 3 := Z 3 0 0 p114 p191
lemma p966 : Aug 2 3 16 0 21 2 3 := Z 3 0 0 p965 p954
lemma p967 : Aug 3 5 8 2 4 8 5 := Z 5 1 1 (V p469) (V p469)
lemma p968 : Aug 3 5 8 3 2 8 4 := Z 4 1 2 (V p469) (V p625)
lemma p969 : Aug 3 5 16 5 6 16 2 := Z 2 2 3 p967 p968
lemma p970 : Aug 3 7 16 5 8 16 5 := Y 16 0 5 (U p966) p969
lemma p971 : Aug 5 7 16 10 3 27 6 := X 3 5 5 p964 p970
lemma p972 : Aug 5 7 31 16 6 57 0 := Z 0 6 10 p958 p971
lemma p973 : Aug 2 2 8 0 3 5 2 := Z 2 0 0 p174 p112
lemma p974 : Aug 2 2 15 0 6 9 2 := Z 2 0 0 p229 p973
lemma p975 : Aug 2 2 15 1 6 8 1 := Z 1 0 1 p229 p203
lemma p976 : Aug 2 4 15 1 12 8 3 := Y 8 0 1 p974 p975
lemma p977 : Aug 1 2 15 0 4 13 0 := matrix_leaf (by decide)
lemma p978 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 p113 p174
lemma p979 : Aug 2 2 15 1 3 11 1 := Z 1 0 1 p978 p175
lemma p980 : Aug 2 3 15 1 24 3 1 := Y 3 0 1 (U p977) (U p979)
lemma p981 : Aug 2 3 7 0 13 3 1 := Z 1 0 0 p90 p59
lemma p982 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma p983 : Aug 2 3 8 1 11 5 0 := Y 5 0 1 (U p982) (U p184)
lemma p984 : Aug 2 3 15 1 24 8 0 := Z 0 0 1 p981 p983
lemma p985 : Aug 3 4 15 2 11 23 1 := Y 23 1 1 (U p980) (U p984)
lemma p986 : Aug 4 5 15 3 31 10 4 := Y 10 1 2 (U p976) (U p985)
lemma p987 : Aug 2 2 8 0 2 6 2 := Z 2 0 0 p174 p174
lemma p988 : Aug 2 2 16 0 4 12 2 := Z 2 0 0 p987 p987
lemma p989 : Aug 1 2 16 0 4 14 0 := matrix_leaf (by decide)
lemma p990 : Aug 2 2 8 1 1 6 1 := Z 1 0 1 p174 p928
lemma p991 : Aug 2 2 16 1 3 12 1 := Z 1 0 1 p987 p990
lemma p992 : Aug 2 3 16 1 26 3 1 := Y 3 0 1 (U p989) (U p991)
lemma p993 : Aug 2 5 16 1 38 3 3 := Y 3 0 1 (U p988) p992
lemma p994 : Aug 1 2 16 0 8 12 0 := matrix_leaf (by decide)
lemma p995 : Aug 2 2 16 0 8 24 0 := X 8 0 0 p994 p994
lemma p996 : Aug 2 3 8 1 6 3 2 := Z 2 0 1 p114 p99
lemma p997 : Aug 2 3 8 2 6 2 1 := Z 1 1 1 p99 p99
lemma p998 : Aug 2 3 16 3 12 5 0 := Z 0 1 2 p996 p997
lemma p999 : Aug 2 5 16 3 36 5 0 := Y 5 0 3 (U p995) p998
lemma p1000 : Aug 4 5 16 4 35 8 3 := X 35 1 3 p993 p999
lemma p1001 : Aug 4 5 31 7 66 18 0 := Z 0 3 4 p986 p1000
lemma p1002 : Aug 5 8 31 14 36 59 0 := Y 59 7 7 (U p1001) (U p1001)
lemma p1003 : Aug 5 15 31 30 42 43 0 := Y 43 16 14 p972 p1002
lemma p1004 : Aug 2 3 8 1 9 1 2 := Z 2 0 1 p191 p99
lemma p1005 : Aug 2 3 15 1 18 2 2 := Z 2 0 1 p192 p1004
lemma p1006 : Aug 3 4 15 2 4 17 4 := Y 17 1 1 (U p1005) (U p1005)
lemma p1007 : Aug 3 6 15 3 6 16 6 := Y 16 1 2 (U p1005) p1006
lemma p1008 : Aug 2 3 16 1 18 3 2 := Z 2 0 1 p965 p1004
lemma p1009 : Aug 3 4 8 2 2 8 4 := Y 8 1 1 (U p1004) (U p1004)
lemma p1010 : Aug 3 4 8 3 3 6 3 := Y 6 0 3 (U p965) (U p195)
lemma p1011 : Aug 3 4 16 5 5 14 1 := Z 1 2 3 p1009 p1010
lemma p1012 : Aug 3 6 16 6 8 13 3 := Y 13 1 5 (U p1008) p1011
lemma p1013 : Aug 3 6 31 9 14 29 0 := Z 0 3 6 p1007 p1012
lemma p1014 : Aug 1 2 15 0 8 11 0 := matrix_leaf (by decide)
lemma p1015 : Aug 2 2 15 1 7 7 1 := Z 1 0 1 p229 (U p203)
lemma p1016 : Aug 2 3 15 1 18 7 1 := Y 7 0 1 (U p1014) p1015
lemma p1017 : Aug 3 4 15 2 9 17 3 := Y 17 1 1 (U p1005) (U p1016)
lemma p1018 : Aug 3 4 16 3 11 16 2 := Y 16 1 2 (U p1008) (U p307)
lemma p1019 : Aug 3 4 31 5 20 33 0 := Z 0 2 3 p1017 p1018
lemma p1020 : Aug 2 3 15 0 18 3 3 := Z 3 0 0 p192 p965
lemma p1021 : Aug 3 3 8 1 4 8 3 := Z 3 0 1 p125 p530
lemma p1022 : Aug 3 3 15 3 6 15 1 := Z 1 2 1 p704 p1021
lemma p1023 : Aug 3 5 15 3 9 15 4 := Y 15 0 3 (U p1020) p1022
lemma p1024 : Aug 3 5 16 4 8 16 3 := Z 3 2 2 p967 p967
lemma p1025 : Aug 3 5 31 7 17 31 0 := Z 0 3 4 p1023 p1024
lemma p1026 : Aug 3 9 31 12 37 26 0 := Y 26 5 7 p1019 p1025
lemma p1027 : Aug 3 15 31 21 51 17 0 := Y 17 9 12 p1013 p1026
lemma p1028 : Aug 6 15 31 42 30 34 0 := X 30 21 21 p1027 p1027
lemma p1029 : Aug 11 15 31 72 0 77 0 := X 0 30 42 p1003 p1028
lemma p1030 : Aug 2 2 7 0 6 8 0 := X 6 0 0 p179 p179
lemma p1031 : Aug 2 2 8 0 7 9 0 := Z 0 0 0 p930 p415
lemma p1032 : Aug 2 2 15 0 13 17 0 := Z 0 0 0 p1030 p1031
lemma p1033 : Aug 1 2 16 0 14 9 0 := matrix_leaf (by decide)
lemma p1034 : Aug 2 2 16 0 14 18 0 := X 14 0 0 p1033 p1033
lemma p1035 : Aug 2 2 31 0 27 35 0 := Z 0 0 0 p1032 p1034
lemma p1036 : Aug 2 2 15 1 2 12 1 := Z 1 0 1 p978 p990
lemma p1037 : Aug 2 2 16 1 2 13 1 := Z 1 0 1 p288 p990
lemma p1038 : Aug 2 2 31 2 4 25 0 := Z 0 1 1 p1036 p1037
lemma p1039 : Aug 2 4 31 2 39 25 0 := Y 25 0 2 (U p1035) p1038
lemma p1040 : Aug 2 4 31 4 8 23 0 := Y 23 2 2 p1038 p1038
lemma p1041 : Aug 2 8 31 6 47 21 0 := Y 21 2 4 p1039 p1040
lemma p1042 : Aug 2 8 31 8 16 19 0 := Y 19 4 4 p1040 p1040
lemma p1043 : Aug 2 16 31 14 63 13 0 := Y 13 6 8 p1041 p1042
lemma p1044 : Aug 2 3 16 1 21 1 2 := Z 2 0 1 p954 p1004
lemma p1045 : Aug 2 3 16 2 20 6 0 := Y 6 0 2 (U p994) (U p293)
lemma p1046 : Aug 3 4 16 3 7 19 2 := Y 19 1 2 (U p1044) (U p1045)
lemma p1047 : Aug 3 4 31 5 16 36 0 := Z 0 2 3 p1017 p1046
lemma p1048 : Aug 3 8 31 10 32 31 0 := Y 31 5 5 p1047 p1047
lemma p1049 : Aug 2 3 8 1 10 1 2 := Z 2 0 1 p310 p314
lemma p1050 : Aug 2 3 16 2 20 2 1 := Z 1 1 1 p1049 p1049
lemma p1051 : Aug 2 3 31 3 38 4 0 := Z 0 1 2 p1005 p1050
lemma p1052 : Aug 3 4 31 6 8 35 0 := Y 35 3 3 (U p1051) (U p1051)
lemma p1053 : Aug 3 8 31 11 24 30 0 := Y 30 5 6 p1047 p1052
lemma p1054 : Aug 3 16 31 21 56 20 0 := Y 20 10 11 p1048 p1053
lemma p1055 : Aug 5 16 31 35 42 33 0 := X 42 14 21 p1043 p1054
lemma p1056 : Aug 4 16 31 28 49 26 0 := X 49 14 14 p1043 p1043
lemma p1057 : Aug 6 16 31 42 35 39 0 := X 35 14 28 p1043 p1056
lemma p1058 : Aug 11 16 31 77 0 72 0 := X 0 35 42 p1055 p1057
lemma p1059 : Aug 11 31 31 149 0 0 0 := Y 0 72 77 p1029 p1058
lemma p1060 : Aug 2 2 9 0 1 8 2 := Z 2 0 0 p287 p145
lemma p1061 : Aug 2 2 9 1 1 7 1 := Z 1 0 1 p287 p533
lemma p1062 : Aug 2 2 18 1 2 15 1 := Z 1 0 1 p1060 p1061
lemma p1063 : Aug 2 2 36 2 4 30 0 := Z 0 1 1 p1062 p1062
lemma p1064 : Aug 2 4 36 4 8 28 0 := Y 28 2 2 p1063 p1063
lemma p1065 : Aug 1 2 36 0 32 20 0 := matrix_leaf (by decide)
lemma p1066 : Aug 2 3 36 2 24 30 0 := Y 30 0 2 (U p1065) p1063
lemma p1067 : Aug 2 5 36 4 28 28 0 := Y 28 2 2 p1063 p1066
lemma p1068 : Aug 2 9 36 8 36 24 0 := Y 24 4 4 p1064 p1067
lemma p1069 : Aug 2 18 36 16 72 16 0 := Y 16 8 8 p1068 p1068
lemma p1070 : Aug 2 36 36 32 144 0 0 := Y 0 16 16 p1069 p1069
lemma p1071 : Aug 2 3 9 0 12 1 3 := Z 3 0 0 p191 p526
lemma p1072 : Aug 2 3 9 1 12 0 2 := Z 2 0 1 p191 p467
lemma p1073 : Aug 2 3 18 1 24 1 2 := Z 2 0 1 p1071 p1072
lemma p1074 : Aug 2 3 9 1 9 2 2 := Z 2 0 1 p191 p93
lemma p1075 : Aug 2 3 18 2 21 2 1 := Z 1 1 1 p1074 p1072
lemma p1076 : Aug 2 3 36 3 45 3 0 := Z 0 1 2 p1073 p1075
lemma p1077 : Aug 3 4 36 6 6 42 0 := Y 42 3 3 (U p1076) (U p1076)
lemma p1078 : Aug 1 3 36 0 48 20 0 := matrix_leaf (by decide)
lemma p1079 : Aug 3 3 36 3 23 45 0 := Y 45 0 3 (U p1078) (U p1076)
lemma p1080 : Aug 3 5 36 6 26 42 0 := Y 42 3 3 (U p1076) p1079
lemma p1081 : Aug 3 9 36 12 32 36 0 := Y 36 6 6 p1077 p1080
lemma p1082 : Aug 3 18 36 24 64 24 0 := Y 24 12 12 p1081 p1081
lemma p1083 : Aug 3 36 36 48 128 0 0 := Y 0 24 24 p1082 p1082
lemma p1084 : Aug 5 36 36 80 96 0 0 := X 96 32 48 p1070 p1083
lemma p1085 : Aug 6 36 36 96 80 0 0 := X 80 48 48 p1083 p1083
lemma p1086 : Aug 11 36 36 176 0 0 0 := X 0 80 96 p1084 p1085
lemma p1087 : Aug 2 2 11 0 2 9 2 := Z 2 0 0 p145 p783
lemma p1088 : Aug 2 2 22 1 4 17 1 := Z 1 0 1 p1087 p799
lemma p1089 : Aug 2 2 12 1 2 9 1 := Z 1 0 1 p783 p781
lemma p1090 : Aug 2 2 23 1 4 18 1 := Z 1 0 1 p1087 p1089
lemma p1091 : Aug 2 2 45 2 8 35 0 := Z 0 1 1 p1088 p1090
lemma p1092 : Aug 1 3 5 0 0 0 3 := matrix_leaf (by decide)
lemma p1093 : Aug 1 3 5 0 0 5 0 := matrix_leaf (by decide)
lemma p1094 : Aug 2 3 5 0 0 5 3 := X 0 0 0 p1092 p1093
lemma p1095 : Aug 2 3 11 0 3 9 3 := Z 3 0 0 p1094 p816
lemma p1096 : Aug 2 3 11 1 3 8 2 := Z 2 0 1 p1094 p742
lemma p1097 : Aug 2 3 22 1 6 17 2 := Z 2 0 1 p1095 p1096
lemma p1098 : Aug 2 3 12 1 3 9 2 := Z 2 0 1 p816 p773
lemma p1099 : Aug 2 3 23 2 6 17 1 := Z 1 1 1 p1096 p1098
lemma p1100 : Aug 2 3 45 3 12 34 0 := Z 0 1 2 p1097 p1099
lemma p1101 : Aug 2 5 45 5 20 32 0 := Y 32 2 3 p1091 p1100
lemma p1102 : Aug 2 6 45 6 24 31 0 := Y 31 3 3 p1100 p1100
lemma p1103 : Aug 2 11 45 11 44 26 0 := Y 26 5 6 p1101 p1102
lemma p1104 : Aug 2 22 45 22 88 15 0 := Y 15 11 11 p1103 p1103
lemma p1105 : Aug 1 22 45 0 110 40 0 := matrix_leaf (by decide)
lemma p1106 : Aug 3 22 45 22 88 55 0 := X 88 0 22 p1105 p1104
lemma p1107 : Aug 5 22 45 44 66 70 0 := X 66 22 22 p1104 p1106
lemma p1108 : Aug 4 22 45 44 66 30 0 := X 66 22 22 p1104 p1104
lemma p1109 : Aug 6 22 45 66 44 45 0 := X 44 22 44 p1104 p1108
lemma p1110 : Aug 11 22 45 110 0 115 0 := X 0 44 66 p1107 p1109
lemma p1111 : Aug 2 12 45 12 48 25 0 := Y 25 6 6 p1102 p1102
lemma p1112 : Aug 2 23 45 23 92 14 0 := Y 14 11 12 p1103 p1111
lemma p1113 : Aug 1 23 45 0 115 40 0 := matrix_leaf (by decide)
lemma p1114 : Aug 3 23 45 23 92 54 0 := X 92 0 23 p1113 p1112
lemma p1115 : Aug 5 23 45 46 69 68 0 := X 69 23 23 p1112 p1114
lemma p1116 : Aug 4 23 45 46 69 28 0 := X 69 23 23 p1112 p1112
lemma p1117 : Aug 6 23 45 69 46 42 0 := X 46 23 46 p1112 p1116
lemma p1118 : Aug 11 23 45 115 0 110 0 := X 0 46 69 p1115 p1117
lemma p1119 : Aug 11 45 45 225 0 0 0 := Y 0 110 115 p1110 p1118
lemma p1120 : Aug 4 4 4 0 0 6 10 := Z 10 0 0 (V (U p699)) (V (U p699))
lemma p1121 : Aug 4 4 7 1 0 9 9 := Z 9 1 0 (V (U p701)) p1120
lemma p1122 : Aug 4 7 8 2 0 18 8 := Z 8 1 1 (V p1121) (V p1121)
lemma p1123 : Aug 2 3 7 0 12 6 0 := Z 0 0 0 (V p812) p149
lemma p1124 : Aug 2 4 7 0 16 6 0 := Z 0 0 0 (V p191) (V p699)
lemma p1125 : Aug 2 7 7 0 28 0 6 := Z 6 0 0 (V p1123) (V p1124)
lemma p1126 : Aug 2 3 4 0 8 0 2 := Z 2 0 0 (V (U p55)) (V (U p55))
lemma p1127 : Aug 2 4 7 0 18 5 0 := Z 0 0 0 (V p1126) (V p699)
lemma p1128 : Aug 2 7 7 0 28 1 5 := Z 5 0 0 (V p217) (V p1127)
lemma p1129 : Aug 4 7 7 0 28 1 11 := X 28 0 0 p1125 p1128
lemma p1130 : Aug 7 7 8 0 2 22 28 := Z 28 0 0 (V (U p1129)) (V (U p1129))
lemma p1131 : Aug 7 8 11 2 40 36 0 := Z 0 2 0 (V (U p1122)) (V (U p1130))
lemma p1132 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U p488)) (V (U p487))
lemma p1133 : Aug 4 5 8 0 20 0 10 := Z 10 0 0 (V p1132) (V p1132)
lemma p1134 : Aug 2 5 8 0 20 0 5 := Z 5 0 0 (V p865) (V p865)
lemma p1135 : Aug 2 4 5 0 12 4 0 := Z 0 0 0 (V (U p287)) (V p1126)
lemma p1136 : Aug 2 5 8 1 19 1 3 := Z 3 0 1 (V p1135) (V p148)
lemma p1137 : Aug 4 5 8 1 19 1 8 := X 19 0 1 p1134 p1136
lemma p1138 : Aug 5 8 8 1 1 18 19 := Z 19 0 1 (V (U p1133)) (V (U p1137))
lemma p1139 : Aug 4 4 6 0 12 12 0 := Z 0 0 0 (V (U p487)) (V (U p487))
lemma p1140 : Aug 4 6 8 0 24 0 12 := Z 12 0 0 (V p1139) (V p1139)
lemma p1141 : Aug 1 2 2 0 2 0 2 := matrix_leaf (by decide)
lemma p1142 : Aug 2 2 2 0 1 2 2 := Z 2 0 0 (U (V (U p8))) (V (U p1141))
lemma p1143 : Aug 2 2 4 0 1 4 2 := Z 2 0 0 p54 p1142
lemma p1144 : Aug 2 4 4 0 1 4 4 := Z 4 0 0 (V p287) (V p1143)
lemma p1145 : Aug 4 4 6 0 11 12 1 := Z 1 0 0 (V (U p1144)) (V (U p932))
lemma p1146 : Aug 4 6 8 1 23 1 10 := Z 10 0 1 (V (U p1145)) (V (U p933))
lemma p1147 : Aug 6 8 8 1 1 22 23 := Z 23 0 1 (V (U p1140)) (V (U p1146))
lemma p1148 : Aug 8 8 11 2 40 42 0 := Z 0 1 1 (V (U p1138)) (V (U p1147))
lemma p1149 : Aug 8 11 15 4 78 0 38 := Z 38 2 2 (V (U p1131)) (V (U p1148))
lemma p1150 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 (V p113) (V p113)
lemma p1151 : Aug 3 4 5 0 8 9 0 := Z 0 0 0 (V (U p1150)) (V (U p874))
lemma p1152 : Aug 4 4 5 1 7 9 1 := Z 1 0 1 (V (U p357)) (V (U p446))
lemma p1153 : Aug 4 5 7 1 18 1 7 := Z 7 0 1 (V (U p1151)) (V (U p1152))
lemma p1154 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U p113)) (V p581)
lemma p1155 : Aug 2 5 5 0 10 0 6 := Z 6 0 0 (V p914) (V p1154)
lemma p1156 : Aug 4 5 5 0 10 1 11 := X 10 0 0 p1155 p863
lemma p1157 : Aug 5 5 7 0 2 19 10 := Z 10 0 0 (V (U p864)) (V (U p1156))
lemma p1158 : Aug 5 7 9 1 3 17 18 := Z 18 1 0 (V (U p1153)) (V p1157)
lemma p1159 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma p1160 : Aug 3 4 4 0 8 1 5 := X 8 0 0 p1159 p931
lemma p1161 : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U p942)) (V p1160)
lemma p1162 : Aug 4 6 7 2 17 0 10 := Z 10 1 1 (V (U p1161)) (V p933)
lemma p1163 : Aug 3 3 5 0 0 5 6 := Z 6 0 0 (V (U p812)) p813
lemma p1164 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U p581)) (V p813)
lemma p1165 : Aug 3 5 6 0 15 9 0 := Z 0 0 0 (V (U p1163)) (V (U p1164))
lemma p1166 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U p460)) (V p827)
lemma p1167 : Aug 4 5 6 1 14 9 1 := Z 1 0 1 (V (U p737)) (V (U p1166))
lemma p1168 : Aug 5 6 7 1 18 1 14 := Z 14 0 1 (V (U p1165)) (V (U p1167))
lemma p1169 : Aug 6 7 9 3 1 24 16 := Z 16 2 1 (V (U p1162)) (V (U p1168))
lemma p1170 : Aug 7 9 11 4 41 34 0 := Z 0 1 3 (V (U p1158)) (V (U p1169))
lemma p1171 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U p942)) (V (U p822))
lemma p1172 : Aug 4 5 8 1 15 1 10 := Z 10 1 0 (V (U p1171)) p1156
lemma p1173 : Aug 3 5 5 1 13 0 5 := Z 5 0 1 (V (U p1154)) (V (U p832))
lemma p1174 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U p1155) (U p864)
lemma p1175 : Aug 5 5 8 1 1 15 13 := Z 13 1 0 (V (U p1173)) p1174
lemma p1176 : Aug 5 8 9 2 2 23 14 := Z 14 1 1 (V (U p1172)) (V p1175)
lemma p1177 : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U p1126)) (V (U p1126))
lemma p1178 : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U p1177)) (V (U p487))
lemma p1179 : Aug 4 6 8 0 28 0 10 := Z 10 0 0 (V (U p1178)) (V (U p1178))
lemma p1180 : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V p287) (V p834)
lemma p1181 : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U p699)) (V (U p498))
lemma p1182 : Aug 4 5 6 1 9 13 1 := Z 1 0 1 (V (U p1180)) (V (U p1181))
lemma p1183 : Aug 5 6 8 2 26 2 8 := Z 8 1 1 (V (U p1182)) (V (U p1182))
lemma p1184 : Aug 6 8 9 2 2 18 26 := Z 26 0 2 (V (U p1179)) (V (U p1183))
lemma p1185 : Aug 8 9 11 4 41 40 0 := Z 0 2 2 (V (U p1176)) (V (U p1184))
lemma p1186 : Aug 9 11 15 8 74 0 37 := Z 37 4 4 (V (U p1170)) (V (U p1185))
lemma p1187 : Aug 11 15 17 12 0 75 70 := Z 70 4 8 (V (U p1149)) (V (U p1186))
lemma p1188 : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U p409)) (V (U p477))
lemma p1189 : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U p488)) (V (U p1177))
lemma p1190 : Aug 4 5 8 0 19 4 8 := Z 8 0 0 (V p1188) (V (U p1189))
lemma p1191 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V p942) (V p942)
lemma p1192 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 p124 p812
lemma p1193 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U p576) (U p1192)
lemma p1194 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U p1191) (U p1193)
lemma p1195 : Aug 4 5 8 4 15 0 5 := Z 5 2 2 (V (U p847)) p1194
lemma p1196 : Aug 5 8 8 4 4 13 15 := Z 15 0 4 (V (U p1190)) (V (U p1195))
lemma p1197 : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V p58) (V p415)
lemma p1198 : Aug 4 4 4 0 3 6 7 := Y 6 0 0 (U p1197) (U p404)
lemma p1199 : Aug 4 4 6 1 9 9 2 := Z 2 1 0 (U (V (U p347))) (V (U p1198))
lemma p1200 : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V p930) (V p930)
lemma p1201 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U p1200) (U p1197)
lemma p1202 : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U p929)) (V (U p1201))
lemma p1203 : Aug 4 6 8 2 21 2 8 := Z 8 1 1 (V p1199) (V (U p1202))
lemma p1204 : Aug 6 8 8 4 4 16 19 := Z 19 2 2 (V (U p1203)) (V (U p1203))
lemma p1205 : Aug 8 8 11 8 29 34 0 := Z 0 4 4 (V (U p1196)) (V (U p1204))
lemma p1206 : Aug 8 11 15 10 65 0 32 := Z 32 2 8 (V (U p1131)) (V p1205)
lemma p1207 : Aug 2 4 7 0 0 7 4 := Z 4 0 0 (V p1150) p488
lemma p1208 : Aug 2 4 5 0 4 3 4 := Z 4 0 0 (V p58) (V p834)
lemma p1209 : Aug 2 5 7 0 7 7 3 := Z 3 0 0 (V p505) (V p1208)
lemma p1210 : Aug 2 7 9 0 7 7 7 := Z 7 0 0 (V p1207) (V p1209)
lemma p1211 : Aug 3 4 7 2 0 8 4 := Z 4 2 0 (V p667) p487
lemma p1212 : Aug 3 5 7 1 4 9 5 := Z 5 1 0 (V p530) (V p737)
lemma p1213 : Aug 3 7 9 3 4 9 7 := Z 7 2 1 (V p1211) (V p1212)
lemma p1214 : Aug 5 7 9 3 4 16 14 := X 4 0 3 p1210 p1213
lemma p1215 : Aug 4 4 6 2 8 10 0 := Z 0 1 1 (V (U p446)) (V (U p446))
lemma p1216 : Aug 4 6 7 3 15 0 9 := Z 9 1 2 (V (U p1161)) (V p1215)
lemma p1217 : Aug 3 5 6 0 14 6 3 := Z 3 0 0 (V (U p580)) (V (U p580))
lemma p1218 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V p287) (V p942)
lemma p1219 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U p470)) (V (U p1160))
lemma p1220 : Aug 4 5 6 1 13 11 0 := Z 0 1 0 (V (U p1218)) (V (U p1219))
lemma p1221 : Aug 5 6 7 1 17 3 13 := Z 13 0 1 (V (U p1217)) (V (U p1220))
lemma p1222 : Aug 6 7 9 4 3 22 14 := Z 14 3 1 (V (U p1216)) (V (U p1221))
lemma p1223 : Aug 7 9 11 7 38 28 0 := Z 0 3 4 (V (U p1214)) (V (U p1222))
lemma p1224 : Aug 4 5 8 2 14 2 8 := Z 8 1 1 (V p1152) (V p1152)
lemma p1225 : Aug 2 4 5 0 8 6 0 := Z 0 0 0 (V (U p287)) (V p460)
lemma p1226 : Aug 3 4 5 1 7 6 1 := Z 1 0 1 (V (U p834)) (V (U p827))
lemma p1227 : Aug 4 5 5 1 12 1 7 := Z 7 0 1 (V (U p1225)) (V (U p1226))
lemma p1228 : Aug 5 5 8 2 2 14 11 := Z 11 1 1 (V (U p1227)) (V (U p1227))
lemma p1229 : Aug 5 8 9 4 4 19 12 := Z 12 2 2 (V (U p1224)) (V p1228)
lemma p1230 : Aug 4 6 8 2 22 0 9 := Z 9 1 1 (V (U p933)) (V (U p933))
lemma p1231 : Aug 3 4 5 0 3 4 7 := Z 7 0 0 (V (U p59)) (V p822)
lemma p1232 : Aug 4 5 6 1 10 11 2 := Z 2 0 1 (V (U p1231)) (V (U p469))
lemma p1233 : Aug 5 6 8 2 22 4 9 := Z 9 1 1 (V (U p1232)) (V (U p1232))
lemma p1234 : Aug 6 8 9 4 4 18 20 := Z 20 2 2 (V (U p1230)) (V (U p1233))
lemma p1235 : Aug 8 9 11 8 37 32 0 := Z 0 4 4 (V (U p1229)) (V (U p1234))
lemma p1236 : Aug 9 11 15 15 60 0 30 := Z 30 7 8 (V (U p1223)) (V (U p1235))
lemma p1237 : Aug 11 15 17 25 0 62 50 := Z 50 10 15 (V (U p1206)) (V (U p1236))
lemma p1238 : Aug 11 17 30 37 0 120 50 := Z 50 12 25 (V p1187) (V p1237)
lemma p1239 : Aug 11 17 30 50 0 100 37 := Z 37 25 25 (V p1237) (V p1237)
lemma p1240 : Aug 11 17 60 87 0 220 0 := Z 0 37 50 p1238 p1239
lemma p1241 : Aug 3 5 5 0 10 0 9 := Z 9 0 0 (V (U p915)) (V p814)
lemma p1242 : Aug 3 4 5 0 12 6 0 := Z 0 0 0 (V (U p1150)) (V (U p926))
lemma p1243 : Aug 4 5 5 0 10 0 12 := Z 12 0 0 (V (U p1135)) (V (U p1242))
lemma p1244 : Aug 5 5 7 0 0 21 10 := Z 10 0 0 (V (U p1241)) (V (U p1243))
lemma p1245 : Aug 3 5 5 2 6 0 7 := Z 7 1 1 (V (U p91)) (V p896)
lemma p1246 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma p1247 : Aug 2 4 5 1 11 1 1 := Z 1 0 1 (V (U p493)) (V p56)
lemma p1248 : Aug 3 4 5 1 11 3 1 := X 11 0 1 p1246 p1247
lemma p1249 : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U p1135)) (V (U p1248))
lemma p1250 : Aug 5 5 7 3 1 18 5 := Z 5 2 1 (V (U p1245)) (V (U p1249))
lemma p1251 : Aug 5 7 10 3 1 15 18 := Z 18 0 3 (V p1244) (V p1250)
lemma p1252 : Aug 3 4 6 0 14 6 1 := Z 1 0 0 (V (U p822)) (V (U p822))
lemma p1253 : Aug 4 6 7 0 16 1 14 := Z 14 0 0 (V (U p1252)) (V p1178)
lemma p1254 : Aug 3 6 6 0 20 2 6 := Z 6 0 0 (V (U p839)) (V (U p839))
lemma p1255 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V p460) (V p191)
lemma p1256 : Aug 4 6 6 1 19 0 9 := Z 9 0 1 (V (U p1255)) (V (U p1202))
lemma p1257 : Aug 6 6 7 1 2 15 19 := Z 19 0 1 (V (U p1254)) (V (U p1256))
lemma p1258 : Aug 6 7 10 1 3 33 15 := Z 15 0 1 (V (U p1253)) (V p1257)
lemma p1259 : Aug 7 10 11 4 48 33 0 := Z 0 3 1 (V (U p1251)) (V (U p1258))
lemma p1260 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U p865)) (V p1152)
lemma p1261 : Aug 5 6 8 2 2 18 11 := Z 11 1 1 (V (U p1260)) (V (U p1260))
lemma p1262 : Aug 5 8 10 3 3 19 17 := Z 17 1 2 (V (U p1137)) (V p1261)
lemma p1263 : Aug 4 4 6 0 9 12 2 := Z 2 0 0 (V (U p357)) (V (U p447))
lemma p1264 : Aug 4 6 8 0 21 2 12 := Z 12 0 0 (V p1263) (V p1139)
lemma p1265 : Aug 2 3 6 0 9 6 0 := Z 0 0 0 (V p581) (V p812)
lemma p1266 : Aug 2 6 6 0 18 0 6 := Z 6 0 0 (V p1265) (V p1265)
lemma p1267 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 p55 p92
lemma p1268 : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U p174)) (V p931)
lemma p1269 : Aug 2 6 6 0 18 1 5 := Z 5 0 0 (V (U p1267)) (V p1268)
lemma p1270 : Aug 4 6 6 0 18 1 11 := X 18 0 0 p1266 p1269
lemma p1271 : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V p415) (V p183)
lemma p1272 : Aug 2 4 6 1 9 5 0 := Z 0 0 1 (V (U p174)) (V p1271)
lemma p1273 : Aug 4 6 6 3 15 0 7 := Z 7 1 2 (V (U p1272)) (V (U p1215))
lemma p1274 : Aug 6 6 8 3 1 18 15 := Z 15 0 3 (V (U p1270)) (V (U p1273))
lemma p1275 : Aug 6 8 10 3 3 27 18 := Z 18 0 3 (V (U p1264)) (V p1274)
lemma p1276 : Aug 8 10 11 6 46 35 0 := Z 0 3 3 (V (U p1262)) (V (U p1275))
lemma p1277 : Aug 10 11 15 10 68 0 42 := Z 42 4 6 (V (U p1259)) (V (U p1276))
lemma p1278 : Aug 3 5 5 2 11 1 3 := Z 3 1 1 (V (U p146)) (V (U p896))
lemma p1279 : Aug 3 4 5 1 6 8 0 := Z 0 1 0 (V (U p942)) (V (U p820))
lemma p1280 : Aug 4 5 5 1 12 2 6 := Z 6 0 1 (V (U p913)) (V (U p1279))
lemma p1281 : Aug 5 5 7 3 3 9 10 := Z 10 2 1 (V (U p1278)) (V (U p1280))
lemma p1282 : Aug 3 5 6 1 9 9 1 := Y 9 1 0 (U p819) p839
lemma p1283 : Aug 3 4 5 1 3 4 5 := Z 5 0 1 (V (U p191)) (V p151)
lemma p1284 : Aug 4 5 6 2 8 10 2 := Z 2 1 1 (V (U p1283)) (V (U p1283))
lemma p1285 : Aug 5 6 7 3 19 3 7 := Z 7 1 2 (V (U p1282)) (V (U p1284))
lemma p1286 : Aug 5 7 11 6 28 17 0 := Z 0 3 3 (V (U p1281)) (V p1285)
lemma p1287 : Aug 3 5 6 1 16 0 5 := Z 5 0 1 (V (U p814)) (V (U p832))
lemma p1288 : Aug 2 4 6 0 2 5 4 := Z 4 0 0 (V p1150) (V p834)
lemma p1289 : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V p820) (V p820)
lemma p1290 : Aug 4 5 6 0 17 2 7 := Y 2 0 0 (U p1288) (U p1289)
lemma p1291 : Aug 5 6 7 1 2 12 16 := Z 16 1 0 (V (U p1287)) (V (U p1290))
lemma p1292 : Aug 3 3 6 0 9 9 0 := Z 0 0 0 (U (V (U p813))) (V (U p813))
lemma p1293 : Aug 3 6 6 0 16 1 9 := Z 9 0 0 (V p851) (V p1292)
lemma p1294 : Aug 4 6 6 2 14 0 10 := Z 10 1 1 (V (U p1161)) (V (U p1161))
lemma p1295 : Aug 6 6 7 2 1 19 14 := Z 14 0 2 (V (U p1293)) (V (U p1294))
lemma p1296 : Aug 6 7 11 3 31 30 0 := Z 0 1 2 (V (U p1291)) (V (U p1295))
lemma p1297 : Aug 7 11 11 9 47 0 25 := Z 25 6 3 (V (U p1286)) (V (U p1296))
lemma p1298 : Aug 5 8 11 4 40 19 0 := Z 0 2 2 (V (U p1228)) (V p1183)
lemma p1299 : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U p865)) (V p1132)
lemma p1300 : Aug 5 6 8 0 0 20 15 := Z 15 0 0 (V (U p1299)) (V (U p1299))
lemma p1301 : Aug 4 6 6 0 18 0 12 := Z 12 0 0 (V (U p927)) (V (U p927))
lemma p1302 : Aug 6 6 8 0 0 24 18 := Z 18 0 0 (V (U p1301)) (V (U p1301))
lemma p1303 : Aug 6 8 11 0 44 33 0 := Z 0 0 0 (V (U p1300)) (V (U p1302))
lemma p1304 : Aug 8 11 11 4 52 0 40 := Z 40 4 0 (V (U p1298)) (V (U p1303))
lemma p1305 : Aug 11 11 15 13 0 65 43 := Z 43 9 4 (V (U p1297)) (V (U p1304))
lemma p1306 : Aug 11 15 21 23 0 85 55 := Z 55 10 13 (V (U p1277)) (V p1305)
lemma p1307 : Aug 11 21 30 46 0 110 62 := Z 62 23 23 (V p1306) (V p1306)
lemma p1308 : Aug 11 15 22 26 0 86 52 := Z 52 13 13 (V p1305) (V p1305)
lemma p1309 : Aug 11 22 30 52 0 104 60 := Z 60 26 26 (V p1308) (V p1308)
lemma p1310 : Aug 11 30 43 98 0 122 58 := Z 58 46 52 (V p1307) (V p1309)
lemma p1311 : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U p836)) (V p1132)
lemma p1312 : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U p25)) (V p107)
lemma p1313 : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V p1312) (V p865)
lemma p1314 : Aug 3 4 5 0 7 6 3 := Z 3 0 0 (V (U p114)) (V (U p139))
lemma p1315 : Aug 3 5 7 0 16 3 6 := Z 6 0 0 (V (U p814)) (V p1314)
lemma p1316 : Aug 5 5 7 1 3 15 10 := Y 15 1 0 (U p1313) (U p1315)
lemma p1317 : Aug 5 7 9 3 3 18 13 := Z 13 2 1 (V (U p1311)) (V p1316)
lemma p1318 : Aug 3 5 6 2 10 6 1 := Z 1 1 1 (V (U p530)) (V (U p530))
lemma p1319 : Aug 4 5 6 0 12 12 2 := Z 2 0 0 (V (U p737)) (V (U p737))
lemma p1320 : Aug 5 6 7 2 18 3 10 := Z 10 2 0 (V (U p1318)) (V (U p1319))
lemma p1321 : Aug 6 7 9 3 3 21 17 := Z 17 1 2 (V (U p934)) (V (U p1320))
lemma p1322 : Aug 7 9 11 6 39 30 0 := Z 0 3 3 (V (U p1317)) (V (U p1321))
lemma p1323 : Aug 3 4 5 1 8 4 2 := Z 2 0 1 (V (U p114)) (V (U p117))
lemma p1324 : Aug 3 5 8 1 18 4 4 := Z 4 0 1 (V p835) (V p1323)
lemma p1325 : Aug 5 6 8 2 0 17 13 := Z 13 0 2 (V (U p1299)) (V (U p1194))
lemma p1326 : Aug 5 8 9 3 4 17 16 := Z 16 1 2 (V (U p1324)) (V p1325)
lemma p1327 : Aug 4 6 8 2 20 0 10 := Z 10 1 1 (V p933) (V p933)
lemma p1328 : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U p114)) (V p820)
lemma p1329 : Aug 4 5 6 0 13 10 3 := Z 3 0 0 (V (U p1231)) (V (U p1328))
lemma p1330 : Aug 4 5 6 2 11 10 0 := Z 0 0 2 (V (U p737)) (V (U p625))
lemma p1331 : Aug 5 6 8 2 20 3 11 := Z 11 0 2 (V (U p1329)) (V (U p1330))
lemma p1332 : Aug 6 8 9 4 3 21 18 := Z 18 2 2 (V (U p1327)) (V (U p1331))
lemma p1333 : Aug 8 9 11 7 38 34 0 := Z 0 3 4 (V (U p1326)) (V (U p1332))
lemma p1334 : Aug 9 11 15 13 64 0 32 := Z 32 6 7 (V (U p1322)) (V (U p1333))
lemma p1335 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V p861) (V p865)
lemma p1336 : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U p1335)) (V (U p1194))
lemma p1337 : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
lemma p1338 : Aug 3 6 6 0 18 1 8 := X 18 0 0 p1337 p1269
lemma p1339 : Aug 6 6 6 0 2 16 18 := Z 18 0 0 (V (U p1338)) (V (U p1338))
lemma p1340 : Aug 6 6 11 2 29 30 0 := Z 0 2 0 (U (V (U p1336))) (V (U p1339))
lemma p1341 : Aug 6 11 12 4 58 0 28 := Z 28 2 2 (V p1340) (V p1340)
lemma p1342 : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U p761)) (V p832)
lemma p1343 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U p505) (U p530)
lemma p1344 : Aug 5 5 6 2 3 13 7 := Z 7 1 1 (V (U p1342)) (V (U p1343))
lemma p1345 : Aug 5 6 9 2 3 17 13 := Z 13 0 2 (V (U p1299)) (V p1344)
lemma p1346 : Aug 2 4 6 1 10 3 1 := Z 1 0 1 (V p104) (V p56)
lemma p1347 : Aug 4 6 6 2 14 1 9 := Z 9 1 1 (V (U p1346)) (V (U p933))
lemma p1348 : Aug 2 3 6 1 6 5 0 := Z 0 0 1 (V p138) (V p107)
lemma p1349 : Aug 3 5 6 1 14 6 1 := Y 6 1 0 (U p1348) (U p851)
lemma p1350 : Aug 5 6 6 1 15 1 14 := Z 14 0 1 (V (U p1165)) (V (U p1349))
lemma p1351 : Aug 6 6 9 3 2 23 13 := Z 13 2 1 (V (U p1347)) (V (U p1350))
lemma p1352 : Aug 6 9 11 5 40 26 0 := Z 0 2 3 (V (U p1345)) (V (U p1351))
lemma p1353 : Aug 9 11 12 10 52 0 35 := Z 35 5 5 (V (U p1352)) (V (U p1352))
lemma p1354 : Aug 11 12 15 14 0 63 48 := Z 48 4 10 (V (U p1341)) (V (U p1353))
lemma p1355 : Aug 11 15 21 27 0 80 50 := Z 50 13 14 (V (U p1334)) (V p1354)
lemma p1356 : Aug 4 5 5 2 9 0 8 := Z 8 0 2 (V (U p865)) (V (U p836))
lemma p1357 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V p287) (V p102)
lemma p1358 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U p1357) (U p469)
lemma p1359 : Aug 5 5 8 4 1 15 7 := Z 7 2 2 (V (U p1356)) (V (U p1358))
lemma p1360 : Aug 5 8 9 4 5 15 15 := Z 15 0 4 (V (U p1190)) (V p1359)
lemma p1361 : Aug 2 4 4 0 8 2 2 := Z 2 0 0 (V (U p58)) (V (U p58))
lemma p1362 : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U p931)) (V (U p1361))
lemma p1363 : Aug 4 4 6 1 7 11 2 := Z 2 1 0 (V (U p347)) (V (U p1362))
lemma p1364 : Aug 4 6 8 1 19 2 11 := Z 11 0 1 (V p1139) (V p1363)
lemma p1365 : Aug 4 5 6 2 12 8 1 := Z 1 1 1 (V (U p469)) (V (U p469))
lemma p1366 : Aug 5 6 8 4 16 2 10 := Z 10 2 2 (V (U p1365)) (V (U p1365))
lemma p1367 : Aug 6 8 9 5 4 21 15 := Z 15 1 4 (V (U p1364)) (V (U p1366))
lemma p1368 : Aug 8 9 11 9 36 30 0 := Z 0 4 5 (V (U p1360)) (V (U p1367))
lemma p1369 : Aug 9 11 15 16 58 0 29 := Z 29 7 9 (V (U p1223)) (V (U p1368))
lemma p1370 : Aug 4 5 6 1 14 3 6 := Z 6 0 1 (V (U p1314)) (V (U p1279))
lemma p1371 : Aug 5 6 6 1 3 11 14 := Z 14 0 1 (V (U p1335)) (V (U p1370))
lemma p1372 : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U p930)) (V (U p183))
lemma p1373 : Aug 2 4 6 1 11 4 0 := Z 0 0 1 (V (U p174)) (V p1372)
lemma p1374 : Aug 2 6 6 2 15 0 3 := Z 3 1 1 (V p610) (V p1373)
lemma p1375 : Aug 4 6 6 1 16 1 10 := Z 10 0 1 (V (U p1268)) (V (U p933))
lemma p1376 : Aug 6 6 6 3 1 13 14 := Z 14 2 1 (V (U p1374)) (V (U p1375))
lemma p1377 : Aug 6 6 11 4 25 27 0 := Z 0 1 3 (V (U p1371)) (U (V (U p1376)))
lemma p1378 : Aug 6 11 12 8 54 0 21 := Z 21 4 4 (V (U p1377)) (V (U p1377))
lemma p1379 : Aug 11 12 15 18 0 56 44 := Z 44 8 10 (V (U p1378)) (V (U p1353))
lemma p1380 : Aug 11 15 21 34 0 73 40 := Z 40 16 18 (V (U p1369)) (V p1379)
lemma p1381 : Aug 11 21 30 61 0 90 46 := Z 46 27 34 (V p1355) (V p1380)
lemma p1382 : Aug 4 5 8 1 17 1 9 := Z 9 0 1 (V p1132) (V p1152)
lemma p1383 : Aug 1 3 4 0 1 0 3 := matrix_leaf (by decide)
lemma p1384 : Aug 3 4 5 0 8 8 1 := Z 1 0 0 (V (U p1383)) (V p1160)
lemma p1385 : Aug 4 5 6 1 14 2 7 := Z 7 0 1 (V (U p1384)) (V (U p1226))
lemma p1386 : Aug 5 6 8 1 2 17 14 := Z 14 0 1 (V (U p1299)) (V (U p1385))
lemma p1387 : Aug 5 8 10 2 3 23 16 := Z 16 1 1 (V (U p1382)) (V p1386)
lemma p1388 : Aug 3 4 5 0 0 5 8 := Z 8 0 0 (V (U p1126)) (V p926)
lemma p1389 : Aug 3 4 5 0 0 10 4 := Z 4 0 0 (V (U p460)) (V p874)
lemma p1390 : Aug 4 5 6 0 15 12 0 := Z 0 0 0 (V (U p1388)) (V (U p1389))
lemma p1391 : Aug 5 6 8 0 24 0 15 := Z 15 0 0 (V (U p1390)) (V (U p1390))
lemma p1392 : Aug 3 4 5 2 1 3 5 := Z 5 2 0 (V (U p875)) (V p822)
lemma p1393 : Aug 4 5 6 3 9 9 0 := Z 0 1 2 (V (U p469)) (V (U p1392))
lemma p1394 : Aug 5 6 8 3 21 2 9 := Z 9 0 3 (V (U p1319)) (V (U p1393))
lemma p1395 : Aug 6 8 10 3 2 24 21 := Z 21 0 3 (V (U p1391)) (V (U p1394))
lemma p1396 : Aug 8 10 11 5 47 37 0 := Z 0 2 3 (V (U p1387)) (V (U p1395))
lemma p1397 : Aug 10 11 15 9 70 0 43 := Z 43 4 5 (V (U p1259)) (V (U p1396))
lemma p1398 : Aug 6 11 12 6 55 0 25 := Z 25 2 4 (V (U p1340)) (V p1377)
lemma p1399 : Aug 3 4 6 0 2 6 7 := Z 7 0 0 (V p822) (V p822)
lemma p1400 : Aug 4 5 6 0 11 2 11 := Y 2 0 0 (U p1288) (U p1399)
lemma p1401 : Aug 3 5 5 0 15 0 6 := Z 6 0 0 (V (U p1154)) (V (U p814))
lemma p1402 : Aug 3 5 5 0 15 1 5 := X 15 0 0 p909 p918
lemma p1403 : Aug 5 5 6 0 1 11 15 := Z 15 0 0 (V (U p1401)) (V (U p1402))
lemma p1404 : Aug 5 6 9 0 3 26 11 := Z 11 0 0 (V (U p1400)) (V p1403)
lemma p1405 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V p813) (V p826)
lemma p1406 : Aug 3 6 6 0 2 6 11 := Z 11 0 0 (V p1405) (V p1405)
lemma p1407 : Aug 3 6 9 0 3 9 11 := Z 11 0 0 (V p1405) p1406
lemma p1408 : Aug 3 4 6 0 0 9 6 := Z 6 0 0 (V (U p191)) p487
lemma p1409 : Aug 3 5 6 3 0 6 4 := Z 4 1 2 (V (U p467)) (V p625)
lemma p1410 : Aug 3 6 9 3 0 10 6 := Z 6 0 3 (V p1408) (V p1409)
lemma p1411 : Aug 6 6 9 3 0 19 17 := X 0 0 3 p1407 p1410
lemma p1412 : Aug 6 9 11 3 45 28 0 := Z 0 0 3 (V (U p1404)) (V (U p1411))
lemma p1413 : Aug 4 5 6 0 12 0 12 := Z 12 0 0 (V (U p1242)) (V (U p1242))
lemma p1414 : Aug 2 5 6 0 12 0 6 := Z 6 0 0 (V p1154) (V p1154)
lemma p1415 : Aug 3 5 6 1 11 3 5 := Z 5 0 1 (V p643) (V (U p832))
lemma p1416 : Aug 5 5 6 1 3 11 11 := Y 11 0 1 (U p1414) (U p1415)
lemma p1417 : Aug 5 6 9 1 3 23 11 := Z 11 0 1 (V (U p1413)) (V p1416)
lemma p1418 : Aug 2 5 6 0 12 6 1 := Z 1 0 0 (V p526) (V p526)
lemma p1419 : Aug 5 6 6 3 15 1 9 := Z 9 0 3 (V (U p1418)) (V (U p1393))
lemma p1420 : Aug 6 6 9 3 1 21 15 := Z 15 0 3 (V (U p1301)) (V (U p1419))
lemma p1421 : Aug 6 9 11 4 44 26 0 := Z 0 1 3 (V (U p1417)) (V (U p1420))
lemma p1422 : Aug 9 11 12 7 54 0 41 := Z 41 3 4 (V (U p1412)) (V (U p1421))
lemma p1423 : Aug 11 12 15 13 0 66 48 := Z 48 6 7 (V (U p1398)) (V (U p1422))
lemma p1424 : Aug 11 15 22 22 0 91 57 := Z 57 9 13 (V (U p1397)) (V p1423)
lemma p1425 : Aug 3 5 7 2 10 0 7 := Z 7 1 1 (V p896) (V p1279)
lemma p1426 : Aug 3 6 7 0 24 2 6 := Z 6 0 0 (V (U p839)) (V p1252)
lemma p1427 : Aug 3 7 11 2 34 13 0 := Z 0 2 0 (V p1425) (V p1426)
lemma p1428 : Aug 3 5 7 0 13 2 8 := Z 8 0 0 (V (U p761)) p864
lemma p1429 : Aug 5 5 7 0 1 13 15 := Z 15 0 0 (V (U p1401)) (V (U p919))
lemma p1430 : Aug 5 7 8 0 3 23 13 := Z 13 0 0 (V (U p1428)) (V p1429)
lemma p1431 : Aug 3 4 6 3 5 6 0 := Z 0 0 3 (V p820) (V (U p872))
lemma p1432 : Aug 3 6 8 3 17 0 6 := Z 6 0 3 (V p927) (V p1431)
lemma p1433 : Aug 4 6 8 0 20 0 14 := Z 14 0 0 (V p1178) (V p1178)
lemma p1434 : Aug 6 7 8 3 0 17 20 := Y 17 3 0 (U p1432) (U p1433)
lemma p1435 : Aug 7 8 11 3 40 33 0 := Z 0 0 3 (V (U p1430)) (V (U p1434))
lemma p1436 : Aug 7 11 11 5 53 0 31 := Z 31 2 3 (V (U p1427)) (V p1435)
lemma p1437 : Aug 5 6 8 2 18 2 13 := Z 13 1 1 (V (U p1167)) (V (U p1167))
lemma p1438 : Aug 5 8 11 4 32 24 0 := Z 0 2 2 (V (U p1228)) (V p1437)
lemma p1439 : Aug 4 5 6 2 12 2 6 := Z 6 1 1 (V (U p1226)) (V (U p1226))
lemma p1440 : Aug 5 6 8 4 4 12 10 := Z 10 2 2 (V (U p1439)) (V (U p1439))
lemma p1441 : Aug 6 6 8 4 4 16 12 := Z 12 2 2 (V (U p843)) (V (U p843))
lemma p1442 : Aug 6 8 11 8 28 22 0 := Z 0 4 4 (V (U p1440)) (V (U p1441))
lemma p1443 : Aug 8 11 11 12 46 0 24 := Z 24 4 8 (V (U p1438)) (V (U p1442))
lemma p1444 : Aug 11 11 15 17 0 55 41 := Z 41 5 12 (V (U p1436)) (V (U p1443))
lemma p1445 : Aug 2 3 5 2 4 2 0 := Z 0 1 1 (V p43) p105
lemma p1446 : Aug 2 5 5 2 10 0 2 := Z 2 0 2 (V (U p914)) (V p1445)
lemma p1447 : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U p914)) (V p908)
lemma p1448 : Aug 3 5 5 0 10 2 7 := X 10 0 0 p860 p1447
lemma p1449 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U p863) (U p1448)
lemma p1450 : Aug 5 5 7 2 3 12 10 := Z 10 2 0 (V (U p1446)) p1449
lemma p1451 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U p812)) p506
lemma p1452 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U p581)) (V p826)
lemma p1453 : Aug 3 5 6 0 13 9 1 := Z 1 0 0 (V (U p1451)) (V (U p1452))
lemma p1454 : Aug 3 4 5 2 2 6 2 := Z 2 1 1 (V (U p99)) (V p827)
lemma p1455 : Aug 4 5 6 3 10 7 1 := Z 1 1 2 (V (U p1283)) (V (U p1454))
lemma p1456 : Aug 5 6 7 3 16 2 10 := Z 10 0 3 (V (U p1453)) (V (U p1455))
lemma p1457 : Aug 5 7 11 5 28 20 0 := Z 0 2 3 (V (U p1450)) (V p1456)
lemma p1458 : Aug 4 5 6 2 10 0 9 := Z 9 1 1 (V (U p1171)) (V (U p1171))
lemma p1459 : Aug 5 6 7 3 3 14 9 := Z 9 1 2 (V (U p1415)) (V (U p1458))
lemma p1460 : Aug 3 4 6 0 8 12 0 := Z 0 0 0 (V (U p874)) (V (U p874))
lemma p1461 : Aug 3 3 4 3 2 2 0 := Z 0 0 3 (V (U p124)) (V (U p510))
lemma p1462 : Aug 3 4 6 3 5 3 2 := Z 2 0 3 (V p139) (V p1461)
lemma p1463 : Aug 4 6 6 3 15 2 5 := Z 5 0 3 (V (U p1460)) (V (U p1462))
lemma p1464 : Aug 6 6 7 3 3 13 15 := Z 15 0 3 (V (U p1338)) (V (U p1463))
lemma p1465 : Aug 6 7 11 6 27 24 0 := Z 0 3 3 (V (U p1459)) (V (U p1464))
lemma p1466 : Aug 7 11 11 11 44 0 22 := Z 22 5 6 (V (U p1457)) (V (U p1465))
lemma p1467 : Aug 5 5 8 2 3 13 11 := Z 11 1 1 (V (U p1227)) (V (U p1280))
lemma p1468 : Aug 5 8 11 5 34 20 0 := Z 0 2 3 (V (U p1467)) (V p1394)
lemma p1469 : Aug 5 6 8 3 3 13 12 := Z 12 1 2 (V (U p1370)) (V (U p1194))
lemma p1470 : Aug 3 4 6 0 12 6 2 := Z 2 0 0 (V (U p824)) (V (U p824))
lemma p1471 : Aug 4 6 6 0 15 2 12 := Z 12 0 0 (V (U p1470)) (V (U p927))
lemma p1472 : Aug 4 4 6 2 9 9 0 := Z 0 1 1 (U (V (U p446))) (V (U p446))
lemma p1473 : Aug 4 6 6 3 12 1 8 := Z 8 1 2 (V (U p1346)) (V p1472)
lemma p1474 : Aug 6 6 8 3 3 20 12 := Z 12 0 3 (V (U p1471)) (V (U p1473))
lemma p1475 : Aug 6 8 11 6 33 24 0 := Z 0 3 3 (V (U p1469)) (V (U p1474))
lemma p1476 : Aug 8 11 11 11 44 0 28 := Z 28 5 6 (V (U p1468)) (V (U p1475))
lemma p1477 : Aug 11 11 15 22 0 50 33 := Z 33 11 11 (V (U p1466)) (V (U p1476))
lemma p1478 : Aug 11 15 22 39 0 74 33 := Z 33 17 22 (V p1444) (V p1477)
lemma p1479 : Aug 11 22 30 61 0 90 52 := Z 52 22 39 (V p1424) (V p1478)
lemma p1480 : Aug 11 30 43 122 0 98 29 := Z 29 61 61 (V p1381) (V p1479)
lemma p1481 : Aug 11 43 60 220 0 87 0 := Z 0 98 122 (V p1310) (V p1480)
lemma p1482 : Aug 11 60 60 307 0 0 0 := Z 0 87 220 (V p1240) (V p1481)
lemma p1483 : M 3 2 1 0 0 0 3 1 2 0 0 := R (by decide)
lemma p1484 : M 3 2 1 0 0 0 3 1 2 0 1 := R (by decide)
lemma p1485 : M 3 2 2 0 0 0 3 1 2 0 0 := K 3 0 0 p1483 p1484
lemma p1486 : M 3 2 4 0 2 0 3 1 2 0 0 := K 3 0 0 p1485 (N 1 2 0 2 (U (V p113)))
lemma p1487 : M 3 5 4 0 6 0 9 1 2 0 0 := J 0 0 0 p1486 (N 1 2 2 0 (U p874))
lemma p1488 : M 5 5 4 0 6 0 12 1 0 0 0 := I 6 0 0 p15 p1487
lemma p1489 : M 2 2 2 0 0 0 2 1 0 0 4 := I 0 0 0 p340 (N 1 1 0 4 p30)
lemma p1490 : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma p1491 : M 2 2 2 0 0 0 2 1 0 0 6 := I 0 0 0 p1490 (N 1 1 0 6 p30)
lemma p1492 : M 2 2 4 0 0 0 2 1 0 0 4 := K 2 0 0 p1489 p1491
lemma p1493 : M 2 5 4 0 6 0 5 1 0 0 4 := J 0 0 0 p1492 (N 1 0 2 4 p191)
lemma p1494 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma p1495 : Aug 3 4 5 3 3 4 1 := Z 1 0 3 (V (U p1494)) (V p100)
lemma p1496 : M 5 5 4 3 3 1 9 1 0 0 4 := I 3 0 3 p1493 (N 1 2 0 4 (V p1495))
lemma p1497 : M 5 5 8 3 9 1 9 1 0 0 0 := K 9 0 3 p1488 p1496
lemma p1498 : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma p1499 : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma p1500 : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 p1498 p1499
lemma p1501 : M 2 2 4 0 2 0 2 1 5 0 0 := K 2 0 0 p1500 (N 1 5 0 2 (U p54))
lemma p1502 : M 2 5 4 0 6 0 6 1 5 0 0 := J 0 0 0 p1501 (N 1 5 2 0 p460)
lemma p1503 : M 3 2 1 0 0 0 3 1 7 0 0 := R (by decide)
lemma p1504 : M 3 2 1 0 0 0 3 1 7 0 1 := R (by decide)
lemma p1505 : M 3 2 2 0 0 0 3 1 7 0 0 := K 3 0 0 p1503 p1504
lemma p1506 : M 3 2 4 0 2 0 3 1 7 0 0 := K 3 0 0 p1505 (N 1 7 0 2 (U (V p113)))
lemma p1507 : M 3 5 4 0 6 0 9 1 7 0 0 := J 0 0 0 p1506 (N 1 7 2 0 (U p874))
lemma p1508 : M 5 5 4 0 6 0 15 1 5 0 0 := I 6 0 0 p1502 p1507
lemma p1509 : Aug 2 4 5 0 6 7 0 := Z 0 0 0 (V (U p285)) (V p1200)
lemma p1510 : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (U (V (U p89))) p506
lemma p1511 : Aug 3 4 5 0 6 8 2 := Z 2 0 0 (V (U p834)) (V p1510)
lemma p1512 : Aug 4 5 5 0 15 2 6 := Z 6 0 0 (V (U p1509)) (V (U p1511))
lemma p1513 : M 5 5 8 0 12 2 15 1 5 0 0 := K 15 0 0 p1508 (N 1 5 0 4 (U (V (U p1512))))
lemma p1514 : M 10 5 8 3 9 3 24 1 0 0 0 := I 9 3 0 p1497 p1513
lemma p1515 : M 1 2 4 0 4 0 0 1 0 5 0 := P (by decide)
lemma p1516 : M 2 2 4 0 4 0 1 1 0 5 0 := I 4 0 0 p1515 (N 1 1 5 0 p13)
lemma p1517 : M 4 2 4 0 4 0 3 1 0 5 0 := I 4 0 0 p1516 (N 1 2 5 0 (U p287))
lemma p1518 : M 1 2 4 0 4 0 0 1 0 7 0 := P (by decide)
lemma p1519 : M 2 2 4 0 4 0 1 1 0 7 0 := I 4 0 0 p1518 (N 1 1 7 0 p13)
lemma p1520 : M 1 2 4 0 4 0 0 1 0 9 0 := P (by decide)
lemma p1521 : M 2 2 4 0 4 0 1 1 0 9 0 := I 4 0 0 p1520 (N 1 1 9 0 p13)
lemma p1522 : M 2 4 4 0 8 0 2 1 0 7 0 := J 0 0 0 p1519 p1521
lemma p1523 : M 4 4 4 0 8 0 6 1 0 7 0 := I 8 0 0 p1522 (N 1 2 7 0 p470)
lemma p1524 : M 4 6 4 0 12 0 9 1 0 5 0 := J 0 0 0 p1517 p1523
lemma p1525 : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U p116)) (V (U p139))
lemma p1526 : Aug 4 4 6 1 8 10 2 := Z 2 1 0 (U (V (U p347))) (V (U p1362))
lemma p1527 : M 4 6 8 1 22 2 8 1 0 5 0 := K 8 0 1 p1524 (N 1 0 5 4 (V (U p1526)))
lemma p1528 : Aug 5 6 6 0 18 1 14 := X 18 0 0 p1337 p1270
lemma p1529 : Aug 6 6 6 0 1 17 18 := Z 18 0 0 (V (U p1337)) (V (U p1528))
lemma p1530 : Aug 6 6 8 2 1 21 15 := Z 15 2 0 (V (U p1374)) (V p1529)
lemma p1531 : M 10 6 8 3 20 3 23 1 0 5 0 := I 20 1 2 p1527 (N 1 4 5 0 (U p1530))
lemma p1532 : M 10 11 8 6 29 0 47 1 0 0 0 := J 0 3 3 p1514 p1531
lemma p1533 : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma p1534 : M 2 2 2 0 0 0 2 1 0 0 8 := I 0 0 0 p1533 (N 1 1 0 8 p30)
lemma p1535 : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma p1536 : M 2 2 2 0 0 0 2 1 0 0 10 := I 0 0 0 p1535 (N 1 1 0 10 p30)
lemma p1537 : M 2 2 4 0 0 0 2 1 0 0 8 := K 2 0 0 p1534 p1536
lemma p1538 : M 2 5 4 0 8 0 4 1 0 0 8 := J 0 0 0 p1537 (N 1 0 2 8 p1126)
lemma p1539 : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
lemma p1540 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (U (V (U p170))) (V (U p813))
lemma p1541 : Aug 3 4 4 0 8 0 6 := Z 6 0 0 (V (U p150)) (V p1540)
lemma p1542 : M 5 5 4 0 8 0 13 1 0 0 8 := I 8 0 0 p1538 (N 1 2 0 8 (V p1151))
lemma p1543 : M 2 2 2 0 0 0 2 1 0 0 12 := I 0 0 0 p369 (N 1 1 0 12 p30)
lemma p1544 : M 1 2 2 0 0 0 0 1 0 0 14 := P (by decide)
lemma p1545 : M 2 2 2 0 0 0 2 1 0 0 14 := I 0 0 0 p1544 (N 1 1 0 14 p30)
lemma p1546 : M 2 2 4 0 0 0 2 1 0 0 12 := K 2 0 0 p1543 p1545
lemma p1547 : M 2 5 4 0 8 0 4 1 0 0 12 := J 0 0 0 p1546 (N 1 0 2 12 p1126)
lemma p1548 : M 5 5 4 0 8 0 13 1 0 0 12 := I 8 0 0 p1547 (N 1 2 0 12 (V p1151))
lemma p1549 : M 5 5 8 0 16 0 13 1 0 0 8 := K 13 0 0 p1542 p1548
lemma p1550 : Aug 1 4 5 0 8 3 0 := matrix_leaf (by decide)
lemma p1551 : Aug 1 4 4 0 0 0 4 := matrix_leaf (by decide)
lemma p1552 : Aug 4 5 5 0 15 0 8 := Z 8 0 0 (V (U p1550)) (V (U p1189))
lemma p1553 : Aug 5 5 5 0 0 10 15 := Z 15 0 0 (V (U p909)) (V (U p1552))
lemma p1554 : Aug 5 5 6 0 0 12 15 := Z 15 0 0 (V (U p909)) p1553
lemma p1555 : Aug 5 5 7 0 0 14 15 := Z 15 0 0 (V (U p909)) p1554
lemma p1556 : Aug 5 5 8 0 0 16 15 := Z 15 0 0 (V (U p909)) p1555
lemma p1557 : M 10 5 8 0 16 0 28 1 0 0 8 := I 16 0 0 p1549 (N 1 5 0 8 (U p1556))
lemma p1558 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V (U p286)) p865
lemma p1559 : Aug 2 6 6 0 21 0 5 := Z 5 0 0 (V (U p1267)) (V p1558)
lemma p1560 : Aug 2 6 8 0 28 0 5 := Z 5 0 0 (V (U p1267)) p1559
lemma p1561 : Aug 2 6 6 0 15 0 7 := Z 7 0 0 (V p1267) (V p1255)
lemma p1562 : Aug 4 6 6 0 21 0 10 := Z 10 0 0 (V (U p1255)) (V (U p1178))
lemma p1563 : Aug 6 6 6 0 0 15 21 := Z 21 0 0 (V (U p1559)) (V (U p1562))
lemma p1564 : Aug 6 6 8 0 0 28 15 := Z 15 0 0 (V (U p1561)) (V p1563)
lemma p1565 : Aug 6 8 8 0 0 20 28 := Z 28 0 0 (V (U p1560)) (V p1564)
lemma p1566 : Aug 6 8 10 0 0 25 28 := Z 28 0 0 (V (U p1560)) p1565
lemma p1567 : M 10 11 8 0 44 0 53 1 0 0 8 := J 0 0 0 p1557 (N 1 0 5 8 (U (V p1566)))
lemma p1568 : M 10 11 16 6 73 0 47 1 0 0 0 := K 47 6 0 p1532 p1567
lemma p1569 : M 2 2 1 0 0 0 2 1 10 0 0 := R (by decide)
lemma p1570 : M 2 2 1 0 0 0 2 1 10 0 1 := R (by decide)
lemma p1571 : M 2 2 2 0 0 0 2 1 10 0 0 := K 2 0 0 p1569 p1570
lemma p1572 : M 2 2 4 0 2 0 2 1 10 0 0 := K 2 0 0 p1571 (N 1 10 0 2 (U p54))
lemma p1573 : M 2 5 4 0 8 0 5 1 10 0 0 := J 0 0 0 p1572 (N 1 10 2 0 p191)
lemma p1574 : M 1 2 4 0 2 2 0 1 12 0 0 := P (by decide)
lemma p1575 : M 3 2 1 0 0 0 3 1 13 0 0 := R (by decide)
lemma p1576 : M 3 2 1 0 0 0 3 1 13 0 1 := R (by decide)
lemma p1577 : M 3 2 2 0 0 0 3 1 13 0 0 := K 3 0 0 p1575 p1576
lemma p1578 : M 3 2 4 0 2 0 3 1 13 0 0 := K 3 0 0 p1577 (N 1 13 0 2 (U (V p113)))
lemma p1579 : M 4 2 4 0 2 2 3 1 12 0 0 := I 2 0 0 p1574 p1578
lemma p1580 : M 4 5 4 1 7 1 7 1 12 0 0 := J 1 0 1 p1579 (N 1 12 2 0 (U (V p446)))
lemma p1581 : M 6 5 4 1 7 1 12 1 10 0 0 := I 7 0 1 p1573 p1580
lemma p1582 : M 6 5 8 2 16 2 11 1 10 0 0 := K 11 1 1 p1581 (N 1 10 0 4 (U (V (U p1260))))
lemma p1583 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U p57)) (V p87)
lemma p1584 : Aug 6 6 8 2 2 20 15 := Z 15 2 0 (V (U p61)) (V p1529)
lemma p1585 : M 6 11 8 4 36 0 26 1 10 0 0 := J 0 2 2 p1582 (N 1 10 5 0 (U p1584))
lemma p1586 : Aug 1 6 8 0 6 7 0 := matrix_leaf (by decide)
lemma p1587 : Aug 1 6 8 0 30 3 0 := matrix_leaf (by decide)
lemma p1588 : Aug 2 5 6 2 3 4 2 := Z 2 1 1 (V p533) (V p1357)
lemma p1589 : Aug 2 6 6 3 3 2 3 := Z 3 1 2 (V (U p746)) (V p1588)
lemma p1590 : Aug 2 6 7 3 3 3 3 := Z 3 0 3 (V (U p762)) p1589
lemma p1591 : Aug 1 6 6 0 24 0 2 := matrix_leaf (by decide)
lemma p1592 : Aug 2 4 5 2 2 2 2 := Z 2 0 2 (V (U p13)) p360
lemma p1593 : Aug 2 5 6 3 3 3 1 := Z 1 1 2 (V p533) (V p1592)
lemma p1594 : Aug 1 4 6 0 18 0 1 := matrix_leaf (by decide)
lemma p1595 : Aug 4 4 5 0 6 14 0 := Z 0 0 0 (V (U p1551)) (V (U p1120))
lemma p1596 : Aug 4 4 6 0 6 18 0 := Z 0 0 0 (V (U p1551)) p1595
lemma p1597 : Aug 4 5 6 0 6 18 1 := Y 18 0 0 (U p1594) p1596
lemma p1598 : Aug 5 6 6 3 21 2 3 := Z 3 3 0 (V (U p1593)) (V (U p1597))
lemma p1599 : Aug 6 6 6 3 3 4 21 := Z 21 0 3 (V (U p1591)) (U (V (U p1598)))
lemma p1600 : Aug 6 6 7 3 3 6 21 := Z 21 0 3 (V (U p1591)) p1599
lemma p1601 : Aug 6 7 8 6 9 24 0 := Z 0 3 3 (V (U p1590)) (V (U p1600))
lemma p1602 : Aug 6 8 8 6 12 0 24 := Z 24 0 6 (V (U p1587)) (V p1601)
lemma p1603 : Aug 6 8 9 6 19 24 0 := Z 0 0 6 (V (U p1586)) (V p1602)
lemma p1604 : Aug 6 8 10 6 26 24 0 := Z 0 0 6 (V (U p1586)) p1603
lemma p1605 : M 6 11 16 10 69 0 20 1 10 0 0 := K 20 4 6 p1585 (N 1 10 0 8 (V p1475))
lemma p1606 : M 16 11 16 16 63 0 67 1 0 0 0 := I 63 6 10 p1568 p1605
lemma p1607 : M 2 2 1 0 0 0 2 1 16 0 0 := R (by decide)
lemma p1608 : M 2 2 1 0 0 0 2 1 16 0 1 := R (by decide)
lemma p1609 : M 2 2 2 1 0 0 1 1 16 0 1 := K 1 0 1 p1608 (N 1 16 0 2 (V (U p21)))
lemma p1610 : M 2 2 3 1 0 0 1 1 16 0 0 := K 1 0 1 p1607 p1609
lemma p1611 : M 2 2 1 0 0 0 2 1 18 0 0 := R (by decide)
lemma p1612 : M 2 1 2 0 1 0 0 1 18 1 1 := Q (by decide)
lemma p1613 : M 2 2 2 0 1 0 2 1 18 0 1 := J 0 0 0 (N 1 18 0 1 (U p30)) p1612
lemma p1614 : M 2 2 3 0 1 0 2 1 18 0 0 := K 2 0 0 p1611 p1613
lemma p1615 : M 4 2 3 1 0 0 3 1 16 0 0 := I 0 1 0 p1610 p1614
lemma p1616 : M 4 5 3 1 3 0 10 1 16 0 0 := J 0 1 0 p1615 (N 1 16 2 0 (U (V p822)))
lemma p1617 : M 4 5 6 2 8 0 9 1 16 0 0 := K 9 1 1 p1616 (N 1 16 0 3 (V (U p1171)))
lemma p1618 : M 2 2 1 0 0 0 2 1 20 0 0 := R (by decide)
lemma p1619 : M 2 2 1 0 0 0 2 1 20 0 1 := R (by decide)
lemma p1620 : M 2 2 2 0 0 0 2 1 20 0 0 := K 2 0 0 p1618 p1619
lemma p1621 : M 2 1 2 0 0 2 0 1 22 0 0 := Q (by decide)
lemma p1622 : M 2 1 2 0 0 2 0 1 22 1 0 := Q (by decide)
lemma p1623 : M 2 2 2 0 0 2 0 1 22 0 0 := J 2 0 0 p1621 p1622
lemma p1624 : M 4 2 2 0 0 2 2 1 20 0 0 := I 0 0 0 p1620 p1623
lemma p1625 : M 4 5 2 0 1 2 9 1 20 0 0 := J 2 0 0 p1624 (N 1 20 2 0 (U (V (U p59))))
lemma p1626 : M 4 5 6 1 9 3 8 1 20 0 0 := K 8 0 1 p1625 (N 1 20 0 2 (V p848))
lemma p1627 : M 8 5 6 3 7 3 17 1 16 0 0 := I 7 2 1 p1617 p1626
lemma p1628 : Aug 2 4 5 0 8 1 4 := Z 4 0 0 (V (U p181)) p1197
lemma p1629 : Aug 2 6 6 0 15 1 6 := Z 6 0 0 (V (U p745)) (V p1418)
lemma p1630 : Aug 6 6 6 3 2 12 14 := Z 14 2 1 (V (U p61)) (V (U p1375))
lemma p1631 : M 8 11 6 6 19 0 37 1 16 0 0 := J 0 3 3 p1627 (N 1 16 5 0 (U (V p1474)))
lemma p1632 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
lemma p1633 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma p1634 : Aug 2 4 4 2 0 2 2 := Z 2 1 1 (V (U p182)) (V p942)
lemma p1635 : Aug 2 4 5 2 0 3 2 := Z 2 0 2 (V (U p13)) p1634
lemma p1636 : Aug 2 5 5 2 0 3 3 := Z 3 0 2 (V (U p544)) (V p1635)
lemma p1637 : Aug 2 5 6 2 0 4 3 := Z 3 0 2 (V (U p544)) p1636
lemma p1638 : Aug 2 6 6 2 0 4 4 := Z 4 0 2 (V (U p762)) (V p1637)
lemma p1639 : Aug 2 6 7 2 0 5 4 := Z 4 0 2 (V (U p762)) p1638
lemma p1640 : Aug 2 7 7 2 0 5 5 := Z 5 0 2 (V (U p1633)) (V p1639)
lemma p1641 : Aug 2 7 8 2 0 6 5 := Z 5 0 2 (V (U p1633)) p1640
lemma p1642 : Aug 2 8 8 2 0 6 6 := Z 6 0 2 (V (U p1632)) (V p1641)
lemma p1643 : Aug 2 8 9 2 0 7 6 := Z 6 0 2 (V (U p1632)) p1642
lemma p1644 : Aug 2 8 10 2 0 8 6 := Z 6 0 2 (V (U p1632)) p1643
lemma p1645 : Aug 1 4 8 0 16 0 2 := matrix_leaf (by decide)
lemma p1646 : Aug 4 4 6 0 1 11 8 := Z 8 0 0 (V (U p1159)) p1219
lemma p1647 : Aug 4 4 7 0 1 13 8 := Z 8 0 0 (V (U p1159)) p1646
lemma p1648 : Aug 4 7 8 0 2 16 13 := Z 13 0 0 (V p1647) (V p1647)
lemma p1649 : Aug 4 8 8 0 2 15 16 := Z 16 0 0 (V (U p1645)) (V p1648)
lemma p1650 : Aug 4 8 9 0 2 17 16 := Z 16 0 0 (V (U p1645)) p1649
lemma p1651 : Aug 4 8 10 0 2 19 16 := Z 16 0 0 (V (U p1645)) p1650
lemma p1652 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V p861) p1134
lemma p1653 : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V (U p532)) p1447
lemma p1654 : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V (U p532)) p1653
lemma p1655 : Aug 2 5 8 0 19 2 4 := Z 4 0 0 (V (U p532)) p1654
lemma p1656 : Aug 2 5 9 0 22 2 4 := Z 4 0 0 (V (U p532)) p1655
lemma p1657 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 (V (U p532)) p1656
lemma p1658 : Aug 4 5 10 0 25 2 9 := X 25 0 0 p1652 p1657
lemma p1659 : Aug 5 6 10 0 2 25 14 := Y 25 0 0 (U p1652) (U p1658)
lemma p1660 : Aug 5 8 10 0 2 25 19 := Y 25 0 0 (U p1652) p1659
lemma p1661 : Aug 8 9 10 0 44 2 35 := Y 2 0 0 (U p1651) (U p1660)
lemma p1662 : Aug 8 10 11 2 52 41 0 := Z 0 2 0 (V (U p1644)) (V p1661)
lemma p1663 : M 8 11 16 8 71 0 35 1 16 0 0 := K 35 6 2 p1631 (N 1 16 0 6 (V p1662))
lemma p1664 : M 3 2 1 0 0 0 3 1 24 0 0 := R (by decide)
lemma p1665 : M 3 2 1 0 0 0 3 1 24 0 1 := R (by decide)
lemma p1666 : M 3 2 2 0 0 0 3 1 24 0 0 := K 3 0 0 p1664 p1665
lemma p1667 : M 3 2 4 0 0 3 3 1 24 0 0 := K 3 0 0 p1666 (N 1 24 0 2 (U (V p92)))
lemma p1668 : M 3 5 4 1 6 2 4 1 24 0 0 := J 2 0 1 p1667 (N 1 24 2 0 (U p117))
lemma p1669 : M 3 5 8 1 16 4 4 1 24 0 0 := K 4 1 0 p1668 (N 1 24 0 4 (V p835))
lemma p1670 : M 2 2 1 0 0 0 2 1 27 0 0 := R (by decide)
lemma p1671 : M 2 2 1 0 0 0 2 1 27 0 1 := R (by decide)
lemma p1672 : M 2 2 2 0 0 0 2 1 27 0 0 := K 2 0 0 p1670 p1671
lemma p1673 : M 2 2 4 0 2 0 2 1 27 0 0 := K 2 0 0 p1672 (N 1 27 0 2 (U p54))
lemma p1674 : M 2 5 4 0 8 0 5 1 27 0 0 := J 0 0 0 p1673 (N 1 27 2 0 p191)
lemma p1675 : M 2 2 1 0 0 0 2 1 29 0 0 := R (by decide)
lemma p1676 : M 2 2 1 0 0 0 2 1 29 0 1 := R (by decide)
lemma p1677 : M 2 2 2 0 0 0 2 1 29 0 0 := K 2 0 0 p1675 p1676
lemma p1678 : M 2 2 4 0 2 0 2 1 29 0 0 := K 2 0 0 p1677 (N 1 29 0 2 (U p54))
lemma p1679 : M 2 2 1 0 0 0 2 1 31 0 0 := R (by decide)
lemma p1680 : M 2 2 1 0 0 0 2 1 31 0 1 := R (by decide)
lemma p1681 : M 2 2 2 0 0 0 2 1 31 0 0 := K 2 0 0 p1679 p1680
lemma p1682 : M 2 2 4 0 2 0 2 1 31 0 0 := K 2 0 0 p1681 (N 1 31 0 2 (U p54))
lemma p1683 : M 4 2 4 0 2 0 4 1 29 0 0 := I 2 0 0 p1678 p1682
lemma p1684 : M 4 5 4 0 8 0 10 1 29 0 0 := J 0 0 0 p1683 (N 1 29 2 0 (U p487))
lemma p1685 : M 6 5 4 0 8 0 15 1 27 0 0 := I 8 0 0 p1674 p1684
lemma p1686 : M 6 5 8 2 15 0 13 1 27 0 0 := K 13 0 2 p1685 (N 1 27 0 4 (U (V (U p1194))))
lemma p1687 : M 9 5 8 3 14 4 17 1 24 0 0 := I 14 1 2 p1669 p1686
lemma p1688 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 (V (U p181)) p1271
lemma p1689 : Aug 2 5 6 1 12 5 0 := Z 0 0 1 (V (U p145)) (V p1688)
lemma p1690 : Aug 2 6 6 1 15 0 5 := Z 5 0 1 (V (U p745)) (V p1689)
lemma p1691 : Aug 2 6 7 1 18 0 5 := Z 5 0 1 (V (U p745)) p1690
lemma p1692 : Aug 2 6 8 1 21 0 5 := Z 5 0 1 (V (U p745)) p1691
lemma p1693 : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V p112) (V p99)
lemma p1694 : Aug 2 6 6 1 15 1 4 := Z 4 0 1 (V (U p1267)) (V p902)
lemma p1695 : Aug 2 5 6 0 14 4 2 := Z 2 0 0 (V (U p718)) (V p1447)
lemma p1696 : Aug 5 6 6 1 15 2 13 := Z 13 0 1 (V (U p1695)) (V (U p1220))
lemma p1697 : Aug 6 6 7 2 3 17 14 := Z 14 1 1 (V (U p1694)) (V (U p1696))
lemma p1698 : Aug 6 7 8 3 3 19 16 := Z 16 1 2 (V (U p1691)) (V p1697)
lemma p1699 : M 9 11 8 7 32 0 38 1 24 0 0 := J 0 3 4 p1687 (N 1 24 5 0 (U (V p1332)))
lemma p1700 : Aug 1 8 9 0 8 8 0 := matrix_leaf (by decide)
lemma p1701 : Aug 1 8 9 0 40 4 0 := matrix_leaf (by decide)
lemma p1702 : Aug 1 8 8 0 8 0 7 := matrix_leaf (by decide)
lemma p1703 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 (V (U p30)) (U p1267)
lemma p1704 : Aug 2 6 6 1 18 0 4 := Z 4 0 1 (V (U p1267)) (V p1373)
lemma p1705 : Aug 2 6 8 1 23 6 0 := Z 0 0 1 (V (U p783)) (V p1704)
lemma p1706 : Aug 2 8 8 1 32 0 6 := Z 6 0 1 (V (U p1031)) (V p1705)
lemma p1707 : Aug 1 6 8 0 18 5 0 := matrix_leaf (by decide)
lemma p1708 : Aug 1 6 7 0 7 0 5 := matrix_leaf (by decide)
lemma p1709 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
lemma p1710 : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
lemma p1711 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V (U p106)) p36
lemma p1712 : Aug 3 4 5 2 4 7 0 := Z 0 2 0 (V (U p1711)) (V p1510)
lemma p1713 : Aug 3 5 6 3 6 0 6 := Z 6 1 2 (V (U p1709)) p1245
lemma p1714 : Aug 3 6 7 3 10 9 0 := Z 0 0 3 (V (U p816)) (V p1713)
lemma p1715 : Aug 1 4 6 0 4 5 0 := matrix_leaf (by decide)
lemma p1716 : Aug 1 4 6 1 15 0 0 := matrix_leaf (by decide)
lemma p1717 : Aug 2 4 5 3 0 2 1 := Z 1 1 2 (V (U p182)) p1634
lemma p1718 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma p1719 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V p1718) p1718
lemma p1720 : Aug 3 4 4 0 12 1 2 := X 12 0 0 p1718 p1719
lemma p1721 : Aug 4 4 4 0 2 2 12 := Z 12 0 0 (U (V (U p1718))) (V (U p1720))
lemma p1722 : Aug 4 4 5 0 2 3 12 := Z 12 0 0 (V (U p1718)) p1721
lemma p1723 : Aug 4 5 6 3 4 13 0 := Z 0 3 0 (V (U p1717)) (V p1722)
lemma p1724 : Aug 4 6 6 4 4 0 12 := Z 12 1 3 (V (U p1716)) (V p1723)
lemma p1725 : Aug 4 6 7 4 9 12 0 := Z 0 0 4 (V (U p1715)) (V p1724)
lemma p1726 : Aug 6 7 7 7 21 0 6 := Z 6 3 4 (V (U p1714)) (V (U p1725))
lemma p1727 : Aug 6 7 8 7 21 11 0 := Z 0 0 7 (V (U p1708)) (V p1726)
lemma p1728 : Aug 6 8 8 7 26 0 11 := Z 11 0 7 (V (U p1707)) (V p1727)
lemma p1729 : Aug 8 8 8 8 0 17 25 := Z 25 1 7 (V (U p1706)) (V (U p1728))
lemma p1730 : Aug 8 8 9 8 17 32 0 := Z 0 0 8 (V (U p1702)) (V (U p1729))
lemma p1731 : Aug 8 9 9 8 21 0 32 := Z 32 0 8 (V (U p1701)) (V p1730)
lemma p1732 : Aug 8 9 10 8 29 32 0 := Z 0 0 8 (V (U p1700)) (V p1731)
lemma p1733 : M 9 11 16 15 64 0 30 1 24 0 0 := K 30 7 8 p1699 (N 1 24 0 8 (V (U p1235)))
lemma p1734 : M 17 11 16 23 56 0 65 1 16 0 0 := I 56 8 15 p1663 p1733
lemma p1735 : M 33 11 16 39 40 0 132 1 0 0 0 := I 40 16 23 p1606 p1734
lemma p1736 : M 1 2 2 0 0 0 0 1 0 0 16 := P (by decide)
lemma p1737 : M 3 2 2 0 0 0 4 1 0 0 16 := I 0 0 0 p1736 (N 1 1 0 16 p387)
lemma p1738 : M 3 5 2 0 4 0 7 1 0 0 16 := J 0 0 0 p1737 (N 1 0 2 16 (U (V (U p581))))
lemma p1739 : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma p1740 : M 3 2 2 0 0 0 4 1 0 0 18 := I 0 0 0 p1739 (N 1 1 0 18 p387)
lemma p1741 : M 1 2 2 0 0 0 0 1 0 0 20 := P (by decide)
lemma p1742 : M 3 2 2 0 0 0 4 1 0 0 20 := I 0 0 0 p1741 (N 1 1 0 20 p387)
lemma p1743 : M 3 2 4 0 0 0 4 1 0 0 18 := K 4 0 0 p1740 p1742
lemma p1744 : M 3 5 4 0 8 0 7 1 0 0 18 := J 0 0 0 p1743 (N 1 0 2 18 (U p926))
lemma p1745 : M 3 5 6 0 12 0 7 1 0 0 16 := K 7 0 0 p1738 p1744
lemma p1746 : Aug 3 5 6 2 10 0 6 := Z 6 1 1 (V p832) (V p832)
lemma p1747 : M 6 5 6 2 10 0 13 1 0 0 16 := I 10 0 2 p1745 (N 1 3 0 16 p1746)
lemma p1748 : Aug 4 6 6 0 15 1 13 := X 15 0 0 p1561 p1629
lemma p1749 : Aug 6 6 6 0 2 15 19 := Y 15 0 0 (U p1629) (U p1748)
lemma p1750 : M 6 11 6 2 29 0 28 1 0 0 16 := J 0 2 0 p1747 (N 1 0 5 16 (U (V p1749)))
lemma p1751 : Aug 2 5 6 0 3 6 4 := Z 4 0 0 (V p145) (V p1180)
lemma p1752 : Aug 2 6 6 0 3 5 6 := Z 6 0 0 (V (U p762)) (V p1751)
lemma p1753 : Aug 2 6 7 0 3 6 6 := Z 6 0 0 (V (U p762)) p1752
lemma p1754 : Aug 2 6 8 0 3 7 6 := Z 6 0 0 (V (U p762)) p1753
lemma p1755 : Aug 2 6 9 0 3 8 6 := Z 6 0 0 (V (U p762)) p1754
lemma p1756 : Aug 3 3 6 0 1 5 6 := Z 6 0 0 (V (U p89)) p1451
lemma p1757 : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
lemma p1758 : Aug 3 5 6 0 2 12 4 := Z 4 0 0 (V p1451) (V p1451)
lemma p1759 : Aug 3 6 6 0 2 5 12 := Z 12 0 0 (V (U p1757)) (V p1758)
lemma p1760 : Aug 3 6 9 0 3 18 5 := Z 5 0 0 (V p1756) (V p1759)
lemma p1761 : Aug 3 6 7 3 0 7 6 := Z 6 0 3 (V (U p576)) (V p1409)
lemma p1762 : Aug 6 9 9 3 37 0 22 := Y 0 0 3 (U p1760) (U p1411)
lemma p1763 : M 15 11 6 5 26 0 73 1 0 0 16 := I 26 2 3 p1750 (N 1 6 0 16 (V (U p1412)))
lemma p1764 : M 1 2 2 0 0 0 0 1 0 0 22 := P (by decide)
lemma p1765 : M 3 2 2 0 0 0 4 1 0 0 22 := I 0 0 0 p1764 (N 1 1 0 22 p387)
lemma p1766 : M 3 5 2 0 4 0 7 1 0 0 22 := J 0 0 0 p1765 (N 1 0 2 22 (U (V (U p581))))
lemma p1767 : M 1 2 2 0 0 0 0 1 0 0 24 := P (by decide)
lemma p1768 : M 3 2 2 0 0 0 4 1 0 0 24 := I 0 0 0 p1767 (N 1 1 0 24 p387)
lemma p1769 : M 1 2 2 0 0 0 0 1 0 0 26 := P (by decide)
lemma p1770 : M 3 2 2 0 0 0 4 1 0 0 26 := I 0 0 0 p1769 (N 1 1 0 26 p387)
lemma p1771 : M 3 2 4 0 0 0 4 1 0 0 24 := K 4 0 0 p1768 p1770
lemma p1772 : M 3 5 4 0 8 0 7 1 0 0 24 := J 0 0 0 p1771 (N 1 0 2 24 (U p926))
lemma p1773 : M 3 5 6 0 12 0 7 1 0 0 22 := K 7 0 0 p1766 p1772
lemma p1774 : M 6 5 6 2 10 0 13 1 0 0 22 := I 10 0 2 p1773 (N 1 3 0 22 p1746)
lemma p1775 : M 6 11 6 2 29 0 28 1 0 0 22 := J 0 2 0 p1774 (N 1 0 5 22 (U (V p1749)))
lemma p1776 : M 2 2 1 0 0 0 2 1 0 0 28 := R (by decide)
lemma p1777 : M 1 2 2 0 0 0 0 1 0 0 29 := P (by decide)
lemma p1778 : M 2 2 2 0 0 0 2 1 0 0 29 := I 0 0 0 p1777 (N 1 1 0 29 p30)
lemma p1779 : M 2 2 3 0 0 0 2 1 0 0 28 := K 2 0 0 p1776 p1778
lemma p1780 : M 2 5 3 0 6 0 4 1 0 0 28 := J 0 0 0 p1779 (N 1 0 2 28 p812)
lemma p1781 : M 2 2 1 0 0 0 2 1 0 0 31 := R (by decide)
lemma p1782 : M 1 2 2 0 0 0 0 1 0 0 32 := P (by decide)
lemma p1783 : M 2 2 2 0 0 0 2 1 0 0 32 := I 0 0 0 p1782 (N 1 1 0 32 p30)
lemma p1784 : M 2 2 3 0 0 0 2 1 0 0 31 := K 2 0 0 p1781 p1783
lemma p1785 : M 2 5 3 0 6 0 4 1 0 0 31 := J 0 0 0 p1784 (N 1 0 2 31 p812)
lemma p1786 : M 2 5 6 0 12 0 4 1 0 0 28 := K 4 0 0 p1780 p1785
lemma p1787 : M 6 5 6 2 10 0 13 1 0 0 28 := I 10 0 2 p1786 (N 1 2 0 28 p1458)
lemma p1788 : M 6 11 6 2 29 0 28 1 0 0 28 := J 0 2 0 p1787 (N 1 0 5 28 (U (V p1749)))
lemma p1789 : M 6 11 12 4 58 0 26 1 0 0 22 := K 26 2 2 p1775 p1788
lemma p1790 : Aug 2 3 5 2 0 3 1 := Z 1 0 2 (V (U p33)) p1711
lemma p1791 : Aug 2 3 6 2 0 4 1 := Z 1 0 2 (V (U p33)) p1790
lemma p1792 : Aug 2 3 7 2 0 5 1 := Z 1 0 2 (V (U p33)) p1791
lemma p1793 : Aug 2 3 8 2 0 6 1 := Z 1 0 2 (V (U p33)) p1792
lemma p1794 : Aug 2 3 9 2 0 7 1 := Z 1 0 2 (V (U p33)) p1793
lemma p1795 : Aug 1 3 9 0 12 5 0 := matrix_leaf (by decide)
lemma p1796 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U p41)) p824
lemma p1797 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V (U p41)) p1796
lemma p1798 : Aug 3 3 8 0 2 14 3 := Z 3 0 0 (V (U p41)) p945
lemma p1799 : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
lemma p1800 : Aug 3 5 6 0 11 9 2 := Z 2 0 0 (V (U p507)) (V (U p1796))
lemma p1801 : Aug 3 6 6 0 14 2 9 := Z 9 0 0 (V (U p1799)) (V p1800)
lemma p1802 : Aug 3 6 7 0 17 2 9 := Z 9 0 0 (V (U p1799)) p1801
lemma p1803 : Aug 3 6 8 0 20 2 9 := Z 9 0 0 (V (U p1799)) p1802
lemma p1804 : Aug 3 8 9 0 34 12 2 := Z 2 0 0 (V (U p1798)) (V p1803)
lemma p1805 : Aug 3 9 9 0 39 2 12 := Z 12 0 0 (V (U p1795)) (V p1804)
lemma p1806 : Aug 3 9 11 2 46 13 0 := Z 0 2 0 (V (U p1794)) (V p1805)
lemma p1807 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
lemma p1808 : Aug 2 6 6 3 0 3 3 := Z 3 1 2 (V (U p746)) (V p1637)
lemma p1809 : Aug 2 6 7 3 0 4 3 := Z 3 0 3 (V (U p762)) p1808
lemma p1810 : Aug 2 7 7 3 0 4 4 := Z 4 0 3 (V (U p1633)) (V p1809)
lemma p1811 : Aug 2 7 8 3 0 5 4 := Z 4 0 3 (V (U p1633)) p1810
lemma p1812 : Aug 2 8 8 4 0 4 4 := Z 4 1 3 (V (U p219)) (V p1811)
lemma p1813 : Aug 2 8 9 4 0 5 4 := Z 4 0 4 (V (U p1632)) p1812
lemma p1814 : Aug 2 9 9 4 0 5 5 := Z 5 0 4 (V (U p1807)) (V p1813)
lemma p1815 : Aug 3 3 9 0 11 13 1 := Z 1 0 0 (V (U p826)) p883
lemma p1816 : Aug 3 6 9 0 26 11 2 := Z 2 0 0 (V (U p1797)) (V p884)
lemma p1817 : Aug 3 9 9 0 39 3 11 := Z 11 0 0 (V (U p1815)) (V p1816)
lemma p1818 : Aug 1 2 6 0 0 6 0 := matrix_leaf (by decide)
lemma p1819 : Aug 2 4 6 0 6 9 0 := Z 0 0 0 (V (U p285)) p1509
lemma p1820 : Aug 2 6 6 0 9 0 9 := Z 9 0 0 (V p721) (V p1819)
lemma p1821 : Aug 2 6 7 0 15 9 0 := Z 0 0 0 (V (U p1818)) (V p1820)
lemma p1822 : Aug 2 6 8 0 21 9 0 := Z 0 0 0 (V (U p1818)) p1821
lemma p1823 : Aug 2 6 9 0 27 9 0 := Z 0 0 0 (V (U p1818)) p1822
lemma p1824 : Aug 3 6 9 0 27 12 1 := Z 1 0 0 (V (U p1405)) (V p1293)
lemma p1825 : Aug 5 6 9 0 27 21 1 := X 27 0 0 p1823 p1824
lemma p1826 : Aug 6 7 9 0 30 27 1 := Y 27 0 0 (U p1823) (U p1825)
lemma p1827 : Aug 6 9 9 0 39 1 27 := Z 27 0 0 (V (U p1823)) (V p1826)
lemma p1828 : Aug 9 9 9 0 4 38 39 := Z 39 0 0 (V (U p1817)) (V (U p1827))
lemma p1829 : Aug 9 9 11 4 43 44 0 := Z 0 4 0 (V (U p1814)) (V (U p1828))
lemma p1830 : Aug 9 11 12 6 56 0 42 := Z 42 2 4 (V (U p1806)) (V p1829)
lemma p1831 : M 15 11 12 10 52 0 68 1 0 0 22 := I 52 4 6 p1789 (N 1 6 0 22 p1830)
lemma p1832 : M 15 11 18 15 78 0 63 1 0 0 16 := K 63 5 10 p1763 p1831
lemma p1833 : Aug 1 5 6 1 20 0 0 := matrix_leaf (by decide)
lemma p1834 : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U p286)) (V p699)
lemma p1835 : Aug 2 5 6 0 21 0 3 := Z 3 0 0 (V (U p917)) (V p1834)
lemma p1836 : Aug 3 5 6 1 20 0 3 := X 20 1 0 p1833 p1835
lemma p1837 : Aug 3 6 8 1 25 9 0 := Z 0 0 1 (V (U p1756)) (V p1836)
lemma p1838 : Aug 3 6 11 1 30 15 0 := Z 0 0 1 (V (U p1756)) p1837
lemma p1839 : Aug 3 11 12 2 60 0 14 := Z 14 1 1 (V p1838) (V p1838)
lemma p1840 : Aug 3 11 18 3 90 0 13 := Z 13 1 2 (V p1838) p1839
lemma p1841 : Aug 3 3 11 1 13 15 0 := Z 0 1 0 (V (U p36)) p1815
lemma p1842 : Aug 2 3 9 1 3 6 2 := Z 2 0 1 (V (U p33)) p943
lemma p1843 : Aug 2 3 6 2 3 4 0 := Z 0 1 1 (V p43) p102
lemma p1844 : Aug 2 3 7 2 5 4 0 := Z 0 0 2 (V (U p82)) p1843
lemma p1845 : Aug 2 3 8 2 7 4 0 := Z 0 0 2 (V (U p82)) p1844
lemma p1846 : Aug 2 3 9 2 9 4 0 := Z 0 0 2 (V (U p82)) p1845
lemma p1847 : Aug 3 6 7 1 19 1 7 := Z 7 0 1 (V p883) (V p1161)
lemma p1848 : Aug 3 7 9 1 31 10 1 := Z 1 0 1 (V (U p945)) (V p1847)
lemma p1849 : Aug 3 9 9 3 35 1 8 := Z 8 2 1 (V (U p1846)) (V p1848)
lemma p1850 : Aug 3 9 11 4 41 10 0 := Z 0 1 3 (V (U p1842)) (V p1849)
lemma p1851 : Aug 3 11 12 5 56 0 9 := Z 9 1 4 (V (U p1841)) (V p1850)
lemma p1852 : Aug 3 11 15 6 71 0 8 := Z 8 1 5 (V (U p1841)) p1851
lemma p1853 : Aug 3 3 9 0 10 14 1 := Z 1 0 0 (V (U p826)) p851
lemma p1854 : Aug 3 3 11 1 12 16 0 := Z 0 1 0 (V (U p36)) p1853
lemma p1855 : Aug 3 3 6 0 7 7 2 := Z 2 0 0 (U (V (U p125))) (V (U p125))
lemma p1856 : Aug 3 3 9 0 10 11 2 := Z 2 0 0 (V (U p125)) p1855
lemma p1857 : Aug 3 3 11 2 11 12 0 := Z 0 2 0 (V (U p121)) p1856
lemma p1858 : Aug 2 3 7 1 7 6 0 := Z 0 0 1 (V (U p25)) p1312
lemma p1859 : Aug 2 3 9 1 9 8 0 := Z 0 0 1 (V (U p25)) p1858
lemma p1860 : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma p1861 : Aug 3 5 7 2 13 8 0 := Z 0 2 0 (V (U p1790)) (V p1448)
lemma p1862 : Aug 3 7 7 2 18 1 8 := Z 8 0 2 (V (U p217)) (V p1861)
lemma p1863 : Aug 3 7 8 2 24 8 1 := Z 1 0 2 (V (U p1860)) (V p1862)
lemma p1864 : Aug 3 7 9 2 30 8 1 := Z 1 0 2 (V (U p1860)) p1863
lemma p1865 : Aug 3 9 9 3 38 1 7 := Z 7 1 2 (V (U p1859)) (V p1864)
lemma p1866 : Aug 3 9 11 4 44 9 0 := Z 0 1 3 (V (U p1842)) (V p1865)
lemma p1867 : Aug 3 11 12 6 56 0 7 := Z 7 2 4 (V (U p1857)) (V p1866)
lemma p1868 : Aug 3 11 15 7 72 0 6 := Z 6 1 6 (V (U p1854)) p1867
lemma p1869 : Aug 1 3 9 0 3 8 0 := matrix_leaf (by decide)
lemma p1870 : Aug 2 3 6 2 6 2 0 := Z 0 0 2 (V (U p82)) p1445
lemma p1871 : Aug 2 3 7 2 8 2 0 := Z 0 0 2 (V (U p82)) p1870
lemma p1872 : Aug 2 3 8 2 10 2 0 := Z 0 0 2 (V (U p82)) p1871
lemma p1873 : Aug 2 3 9 2 12 2 0 := Z 0 0 2 (V (U p82)) p1872
lemma p1874 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V (U p33)) p942
lemma p1875 : Aug 2 3 7 1 0 6 2 := Z 2 0 1 (V (U p33)) p773
lemma p1876 : Aug 1 7 7 0 21 0 4 := matrix_leaf (by decide)
lemma p1877 : Aug 2 6 7 0 21 7 0 := Z 0 0 0 (V (U p1818)) (V p1561)
lemma p1878 : Aug 2 7 7 0 21 1 7 := Z 7 0 0 (V (U p1633)) (V p1877)
lemma p1879 : Aug 3 7 7 0 21 1 11 := X 21 0 0 p1876 p1878
lemma p1880 : Aug 3 7 9 1 27 13 0 := Z 0 1 0 (V (U p1875)) (V p1879)
lemma p1881 : Aug 3 9 9 3 29 0 11 := Z 11 2 1 (V (U p1873)) (V p1880)
lemma p1882 : Aug 3 9 10 3 37 11 0 := Z 0 0 3 (V (U p1869)) (V p1881)
lemma p1883 : Aug 3 9 11 3 45 11 0 := Z 0 0 3 (V (U p1869)) p1882
lemma p1884 : Aug 3 11 12 4 60 0 10 := Z 10 1 3 (V (U p1841)) (V p1883)
lemma p1885 : Aug 2 6 8 2 0 6 4 := Z 4 0 2 (V (U p762)) p1639
lemma p1886 : Aug 2 6 9 2 0 7 4 := Z 4 0 2 (V (U p762)) p1885
lemma p1887 : Aug 2 6 10 2 0 8 4 := Z 4 0 2 (V (U p762)) p1886
lemma p1888 : Aug 2 6 11 2 0 9 4 := Z 4 0 2 (V (U p762)) p1887
lemma p1889 : Aug 2 6 12 2 0 10 4 := Z 4 0 2 (V (U p762)) p1888
lemma p1890 : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U p576)) (V p1193)
lemma p1891 : Aug 3 6 8 0 2 11 9 := Z 9 0 0 (V (U p576)) p1890
lemma p1892 : Aug 3 6 10 0 2 14 9 := Z 9 0 0 (V (U p576)) p1891
lemma p1893 : Aug 3 6 12 0 2 17 9 := Z 9 0 0 (V (U p576)) p1892
lemma p1894 : Aug 6 6 12 0 2 36 17 := Z 17 0 0 (V p1529) (V p1529)
lemma p1895 : Aug 6 9 12 0 53 2 26 := Y 2 0 0 (U p1893) (U p1894)
lemma p1896 : Aug 6 11 12 2 63 0 30 := Y 0 2 0 (U p1889) p1895
lemma p1897 : Aug 11 12 12 4 0 60 61 := Z 61 2 2 (V (U p1896)) (V (U p1896))
lemma p1898 : Aug 11 12 15 8 0 71 56 := Z 56 4 4 (V (U p1884)) (V p1897)
lemma p1899 : Aug 11 15 15 15 0 62 64 := Z 64 7 8 (V (U p1868)) (V p1898)
lemma p1900 : Aug 11 15 18 21 0 72 56 := Z 56 6 15 (V (U p1852)) (V p1899)
lemma p1901 : Aug 11 18 18 24 0 69 69 := Z 69 3 21 (V (U p1840)) (V p1900)
lemma p1902 : M 33 11 18 39 54 0 132 1 0 0 16 := I 54 15 24 p1832 (N 1 15 0 16 (U p1901))
lemma p1903 : M 33 11 34 78 94 0 93 1 0 0 0 := K 93 39 39 p1735 p1902
lemma p1904 : M 2 2 1 0 0 0 2 1 33 0 0 := R (by decide)
lemma p1905 : M 2 2 1 0 0 0 2 1 33 0 1 := R (by decide)
lemma p1906 : M 2 2 2 0 0 0 2 1 33 0 0 := K 2 0 0 p1904 p1905
lemma p1907 : M 2 2 4 0 1 1 2 1 33 0 0 := K 2 0 0 p1906 (N 1 33 0 2 p24)
lemma p1908 : M 2 2 1 0 0 0 2 1 35 0 0 := R (by decide)
lemma p1909 : M 2 2 1 0 0 0 2 1 35 0 1 := R (by decide)
lemma p1910 : M 2 2 2 0 0 0 2 1 35 0 0 := K 2 0 0 p1908 p1909
lemma p1911 : M 2 2 4 0 1 1 2 1 35 0 0 := K 2 0 0 p1910 (N 1 35 0 2 p24)
lemma p1912 : M 4 2 4 0 1 2 4 1 33 0 0 := I 1 0 0 p1907 p1911
lemma p1913 : M 4 5 4 1 5 1 9 1 33 0 0 := J 1 0 1 p1912 (N 1 33 2 0 (U p446))
lemma p1914 : M 4 5 8 1 15 1 9 1 33 0 0 := K 9 1 0 p1913 (N 1 33 0 4 (V p1132))
lemma p1915 : M 2 1 2 0 0 2 0 1 37 0 0 := Q (by decide)
lemma p1916 : M 2 1 2 0 0 2 0 1 37 1 0 := Q (by decide)
lemma p1917 : M 2 2 2 0 0 2 0 1 37 0 0 := J 2 0 0 p1915 p1916
lemma p1918 : M 2 2 4 0 2 4 0 1 37 0 0 := K 0 0 0 p1917 (N 1 37 0 2 (V (U p54)))
lemma p1919 : M 2 2 1 0 0 0 2 1 39 0 0 := R (by decide)
lemma p1920 : M 2 2 1 0 0 0 2 1 39 0 1 := R (by decide)
lemma p1921 : M 2 2 2 0 0 0 2 1 39 0 0 := K 2 0 0 p1919 p1920
lemma p1922 : M 2 2 4 0 2 0 2 1 39 0 0 := K 2 0 0 p1921 (N 1 39 0 2 (U p54))
lemma p1923 : M 4 2 4 0 2 4 2 1 37 0 0 := I 2 0 0 p1918 p1922
lemma p1924 : M 4 5 4 2 4 2 6 1 37 0 0 := J 2 0 2 p1923 (N 1 37 2 0 (U p482))
lemma p1925 : M 4 5 8 3 13 3 5 1 37 0 0 := K 5 2 1 p1924 (N 1 37 0 4 (V (U p1152)))
lemma p1926 : M 8 5 8 4 12 4 14 1 33 0 0 := I 12 1 3 p1914 p1925
lemma p1927 : Aug 2 6 8 1 22 1 4 := Z 4 0 1 (V (U p1267)) p1694
lemma p1928 : M 8 11 8 8 28 0 33 1 33 0 0 := J 0 4 4 p1926 (N 1 33 5 0 (U p1204))
lemma p1929 : Aug 2 6 6 2 3 3 4 := Z 4 0 2 (V (U p762)) (V p1588)
lemma p1930 : Aug 2 6 7 2 3 4 4 := Z 4 0 2 (V (U p762)) p1929
lemma p1931 : Aug 2 7 8 3 4 5 3 := Z 3 1 2 (V p248) (V p1930)
lemma p1932 : Aug 2 8 8 3 4 4 5 := Z 5 0 3 (V (U p1632)) (V p1931)
lemma p1933 : Aug 2 8 9 3 4 5 5 := Z 5 0 3 (V (U p1632)) p1932
lemma p1934 : Aug 1 2 8 0 2 7 0 := matrix_leaf (by decide)
lemma p1935 : Aug 2 5 6 1 9 5 1 := Z 1 0 1 (V (U p555)) (V p416)
lemma p1936 : Aug 2 6 6 1 12 1 5 := Z 5 0 1 (V (U p745)) (V p1935)
lemma p1937 : Aug 2 6 7 1 15 1 5 := Z 5 0 1 (V (U p745)) p1936
lemma p1938 : Aug 2 7 8 2 20 6 0 := Z 0 1 1 (V (U p248)) (V p1937)
lemma p1939 : Aug 2 8 8 2 24 0 6 := Z 6 0 2 (V (U p218)) (V p1938)
lemma p1940 : Aug 2 8 9 2 31 6 0 := Z 0 0 2 (V (U p1934)) (V p1939)
lemma p1941 : Aug 2 5 6 1 3 5 3 := Z 3 0 1 (V p145) (V p1357)
lemma p1942 : Aug 2 6 6 1 3 4 5 := Z 5 0 1 (V (U p762)) (V p1941)
lemma p1943 : Aug 2 6 7 1 3 5 5 := Z 5 0 1 (V (U p762)) p1942
lemma p1944 : Aug 2 7 8 1 4 7 5 := Z 5 0 1 (V p978) (V p1943)
lemma p1945 : Aug 1 3 7 0 9 4 0 := matrix_leaf (by decide)
lemma p1946 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma p1947 : Aug 3 5 6 0 9 9 3 := Z 3 0 0 (V (U p579)) (V p508)
lemma p1948 : Aug 3 6 6 0 12 3 9 := Z 9 0 0 (V (U p1799)) (V p1947)
lemma p1949 : Aug 3 6 7 0 17 9 3 := Z 3 0 0 (V (U p1946)) (V p1948)
lemma p1950 : Aug 3 7 7 0 21 3 9 := Z 9 0 0 (V (U p1945)) (V p1949)
lemma p1951 : Aug 3 7 8 0 25 3 9 := Z 9 0 0 (V (U p1945)) p1950
lemma p1952 : Aug 2 4 7 0 14 7 0 := Z 0 0 0 (V (U p286)) p1255
lemma p1953 : Aug 4 6 7 1 17 13 1 := Z 1 0 1 (V (U p1288)) (V p1260)
lemma p1954 : Aug 4 7 8 1 24 1 13 := Z 13 0 1 (V (U p1952)) (V p1953)
lemma p1955 : Aug 7 7 8 1 4 24 22 := Y 24 0 1 (U p1951) (U p1954)
lemma p1956 : Aug 7 8 9 2 31 27 3 := Z 3 1 1 (V (U p1944)) (V (U p1955))
lemma p1957 : Aug 8 9 9 4 33 3 29 := Z 29 2 2 (V (U p1940)) (V (U p1956))
lemma p1958 : M 8 11 17 15 66 0 26 1 33 0 0 := K 26 8 7 p1928 (N 1 33 0 8 (V p1333))
lemma p1959 : M 1 2 4 0 2 2 0 1 41 0 0 := P (by decide)
lemma p1960 : M 3 2 1 0 0 0 3 1 42 0 0 := R (by decide)
lemma p1961 : M 3 2 1 0 0 0 3 1 42 0 1 := R (by decide)
lemma p1962 : M 3 2 2 0 0 0 3 1 42 0 0 := K 3 0 0 p1960 p1961
lemma p1963 : M 3 2 4 0 2 0 3 1 42 0 0 := K 3 0 0 p1962 (N 1 42 0 2 (U (V p113)))
lemma p1964 : M 4 2 4 0 2 2 3 1 41 0 0 := I 2 0 0 p1959 p1963
lemma p1965 : Aug 3 4 4 1 1 3 6 := Z 6 1 0 (V (U p923)) (V p822)
lemma p1966 : M 4 5 4 1 5 1 9 1 41 0 0 := J 1 0 1 p1964 (N 1 41 2 0 (U p1965))
lemma p1967 : M 4 5 8 2 12 2 8 1 41 0 0 := K 8 1 1 p1966 (N 1 41 0 4 (V p1152))
lemma p1968 : M 2 2 1 0 0 0 2 1 45 0 0 := R (by decide)
lemma p1969 : M 2 2 1 0 0 0 2 1 45 0 1 := R (by decide)
lemma p1970 : M 2 2 2 0 0 0 2 1 45 0 0 := K 2 0 0 p1968 p1969
lemma p1971 : M 2 2 4 0 0 2 2 1 45 0 0 := K 2 0 0 p1970 (N 1 45 0 2 p54)
lemma p1972 : M 2 5 4 1 5 1 3 1 45 0 0 := J 1 0 1 p1971 (N 1 45 2 0 p56)
lemma p1973 : M 3 2 1 0 0 0 3 1 47 0 0 := R (by decide)
lemma p1974 : M 3 2 1 0 0 0 3 1 47 0 1 := R (by decide)
lemma p1975 : M 3 2 2 0 0 0 3 1 47 0 0 := K 3 0 0 p1973 p1974
lemma p1976 : M 3 2 4 0 2 0 3 1 47 0 0 := K 3 0 0 p1975 (N 1 47 0 2 (U (V p113)))
lemma p1977 : M 3 5 4 0 6 0 9 1 47 0 0 := J 0 0 0 p1976 (N 1 47 2 0 (U p874))
lemma p1978 : M 5 5 4 1 5 1 12 1 45 0 0 := I 5 1 0 p1972 p1977
lemma p1979 : M 5 5 8 2 12 2 11 1 45 0 0 := K 11 1 1 p1978 (N 1 45 0 4 (U (V (U p1227))))
lemma p1980 : M 9 5 8 4 10 4 19 1 41 0 0 := I 10 2 2 p1967 p1979
lemma p1981 : Aug 1 6 8 0 24 0 3 := matrix_leaf (by decide)
lemma p1982 : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma p1983 : Aug 2 5 5 1 5 2 4 := Z 4 0 1 (V (U p544)) (V p1693)
lemma p1984 : Aug 5 5 6 3 7 11 3 := Z 3 1 2 (V (U p1983)) (V (U p417))
lemma p1985 : Aug 5 6 6 3 15 3 7 := Z 7 0 3 (V (U p1982)) (V (U p1984))
lemma p1986 : Aug 6 6 6 3 3 10 15 := Z 15 0 3 (V (U p1337)) (V (U p1985))
lemma p1987 : Aug 6 7 8 4 4 20 12 := Z 12 1 3 (V (U p1937)) (V p1464)
lemma p1988 : Aug 6 8 8 4 4 15 20 := Z 20 0 4 (V (U p1981)) (V p1987)
lemma p1989 : M 9 11 8 8 30 0 37 1 41 0 0 := J 0 4 4 p1980 (N 1 41 5 0 (U (V p1234)))
lemma p1990 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma p1991 : Aug 2 7 8 2 4 6 4 := Z 4 1 1 (V p248) (V p1943)
lemma p1992 : Aug 2 8 8 2 4 5 6 := Z 6 0 2 (V (U p1632)) (V p1991)
lemma p1993 : Aug 2 8 9 2 4 6 6 := Z 6 0 2 (V (U p1632)) p1992
lemma p1994 : Aug 2 9 9 2 9 6 6 := Z 6 0 2 (V (U p1990)) (V p1993)
lemma p1995 : Aug 1 2 9 1 8 0 0 := matrix_leaf (by decide)
lemma p1996 : Aug 1 2 8 0 0 8 0 := matrix_leaf (by decide)
lemma p1997 : Aug 2 8 8 0 28 0 9 := Z 9 0 0 (V p1031) (V p1822)
lemma p1998 : Aug 2 8 9 0 36 9 0 := Z 0 0 0 (V (U p1996)) (V p1997)
lemma p1999 : Aug 2 9 9 1 36 0 8 := Z 8 1 0 (V (U p1995)) (V p1998)
lemma p2000 : Aug 2 6 6 2 6 2 4 := Z 4 0 2 (V (U p745)) (V p1588)
lemma p2001 : Aug 2 6 7 2 10 4 2 := Z 2 0 2 (V (U p657)) (V p2000)
lemma p2002 : Aug 2 7 7 2 14 2 4 := Z 4 0 2 (V (U p179)) (V p2001)
lemma p2003 : Aug 2 7 8 2 19 4 2 := Z 2 0 2 (V (U p228)) (V p2002)
lemma p2004 : Aug 2 7 9 2 24 4 2 := Z 2 0 2 (V (U p228)) p2003
lemma p2005 : Aug 3 5 5 1 3 5 6 := Z 6 1 0 (V (U p467)) (V p580)
lemma p2006 : Aug 3 7 7 2 4 7 8 := Z 8 1 1 (V (U p953)) (V p1212)
lemma p2007 : Aug 1 6 7 0 21 0 3 := matrix_leaf (by decide)
lemma p2008 : Aug 2 6 6 2 12 1 3 := Z 3 1 1 (V p610) (V p902)
lemma p2009 : Aug 2 5 6 2 14 2 0 := Z 0 0 2 (V (U p718)) (V p1446)
lemma p2010 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U p1255) (U p823)
lemma p2011 : Aug 5 6 6 2 12 1 14 := Z 14 2 0 (V (U p2009)) (V (U p2010))
lemma p2012 : Aug 6 6 7 4 2 17 10 := Z 10 2 2 (V (U p2008)) (V (U p2011))
lemma p2013 : Aug 6 7 7 4 2 13 17 := Z 17 0 4 (V (U p2007)) (V p2012)
lemma p2014 : Aug 7 7 9 6 20 25 0 := Z 0 2 4 (V (U p2006)) (V (U p2013))
lemma p2015 : Aug 7 9 9 8 29 2 18 := Z 18 2 6 (V (U p2004)) (V (U p2014))
lemma p2016 : Aug 9 9 9 9 2 26 28 := Z 28 1 8 (V (U p1999)) (V (U p2015))
lemma p2017 : Aug 9 9 11 11 32 34 0 := Z 0 2 9 (V (U p1994)) (V (U p2016))
lemma p2018 : M 9 11 17 19 62 0 26 1 41 0 0 := K 26 8 11 p1989 (N 1 41 0 8 (V p2017))
lemma p2019 : M 17 11 17 34 47 0 52 1 33 0 0 := I 47 15 19 p1958 p2018
lemma p2020 : Aug 3 4 9 0 17 12 1 := Z 1 0 0 (V (U p822)) p823
lemma p2021 : Aug 3 4 11 1 20 14 0 := Z 0 1 0 (V (U p942)) p2020
lemma p2022 : Aug 4 4 6 0 0 9 10 := Z 10 0 0 (V (U p699)) p1120
lemma p2023 : Aug 1 7 7 0 28 0 3 := matrix_leaf (by decide)
lemma p2024 : Aug 2 2 7 0 5 9 0 := Z 0 0 0 (V (U p30)) p1267
lemma p2025 : Aug 2 5 7 0 19 5 1 := Z 1 0 0 (V (U p145)) (V p918)
lemma p2026 : Aug 3 7 7 0 28 1 8 := X 28 0 0 p2023 p1128
lemma p2027 : Aug 4 7 11 1 37 20 0 := Z 0 1 0 (V (U p1121)) (V p1129)
lemma p2028 : Aug 4 11 14 2 74 0 19 := Z 19 1 1 (V p2027) (V p2027)
lemma p2029 : Aug 4 11 17 3 88 0 18 := Z 18 1 2 (V (U p2021)) p2028
lemma p2030 : Aug 1 11 13 0 65 0 6 := matrix_leaf (by decide)
lemma p2031 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 (V (U p30)) (U p1031)
lemma p2032 : Aug 2 2 10 0 9 11 0 := Z 0 0 0 (V (U p30)) p2031
lemma p2033 : Aug 2 2 11 0 11 11 0 := Z 0 0 0 (V (U p30)) (U p2032)
lemma p2034 : Aug 1 2 10 0 0 10 0 := matrix_leaf (by decide)
lemma p2035 : Aug 2 2 8 0 5 11 0 := Z 0 0 0 (V (U p30)) p2024
lemma p2036 : Aug 1 2 6 0 0 0 2 := matrix_leaf (by decide)
lemma p2037 : Aug 2 6 7 0 9 11 0 := Z 0 0 0 (V (U p2036)) (V p1820)
lemma p2038 : Aug 2 6 8 0 15 11 0 := Z 0 0 0 (V (U p1818)) p2037
lemma p2039 : Aug 2 8 8 0 20 0 11 := Z 11 0 0 (V p2035) (V p2038)
lemma p2040 : Aug 2 8 9 0 28 11 0 := Z 0 0 0 (V (U p1996)) (V p2039)
lemma p2041 : Aug 2 8 10 0 36 11 0 := Z 0 0 0 (V (U p1996)) p2040
lemma p2042 : Aug 2 10 10 0 45 0 11 := Z 11 0 0 (V p2032) (V p2041)
lemma p2043 : Aug 2 10 11 0 55 11 0 := Z 0 0 0 (V (U p2034)) (V p2042)
lemma p2044 : Aug 2 11 12 0 66 0 11 := Z 11 0 0 (V p2033) (V p2043)
lemma p2045 : Aug 2 11 13 1 66 0 10 := Z 10 1 0 (V (U p769)) p2044
lemma p2046 : Aug 1 2 11 0 9 7 0 := matrix_leaf (by decide)
lemma p2047 : Aug 1 2 10 0 4 8 0 := matrix_leaf (by decide)
lemma p2048 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma p2049 : Aug 2 5 5 1 10 0 4 := Z 4 1 0 (V (U p545)) (V p865)
lemma p2050 : Aug 2 5 6 1 10 1 4 := Z 4 0 1 (V (U p544)) p2049
lemma p2051 : Aug 2 6 7 1 14 6 1 := Z 1 0 1 (V (U p795)) (V p2050)
lemma p2052 : Aug 2 6 8 1 19 6 1 := Z 1 0 1 (V (U p2048)) p2051
lemma p2053 : Aug 2 8 8 2 24 1 5 := Z 5 1 1 (V p184) (V p2052)
lemma p2054 : Aug 2 8 10 3 29 6 0 := Z 0 1 2 (V (U p175)) (V p2053)
lemma p2055 : Aug 2 10 10 4 35 0 5 := Z 5 1 3 (V p611) (V p2054)
lemma p2056 : Aug 2 10 11 4 43 5 0 := Z 0 0 4 (V (U p2047)) (V p2055)
lemma p2057 : Aug 2 11 11 4 50 0 5 := Z 5 0 4 (V (U p2046)) (V p2056)
lemma p2058 : Aug 2 2 11 0 9 13 0 := Z 0 0 0 (V (U p30)) p2032
lemma p2059 : Aug 2 2 9 1 2 6 1 := Z 1 0 1 (V (U p8)) p175
lemma p2060 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 (V (U p30)) p1031
lemma p2061 : Aug 2 2 7 0 3 11 0 := Z 0 0 0 (V (U p30)) p721
lemma p2062 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma p2063 : Aug 2 7 7 2 14 1 5 := Z 5 1 1 (V (U p2062)) (V p2051)
lemma p2064 : Aug 2 7 9 2 25 5 1 := Z 1 0 2 (V (U p2061)) (V p2063)
lemma p2065 : Aug 2 9 9 2 36 1 5 := Z 5 0 2 (V (U p2060)) (V p2064)
lemma p2066 : Aug 2 9 11 3 42 6 0 := Z 0 1 2 (V (U p2059)) (V p2065)
lemma p2067 : Aug 2 11 11 3 55 0 6 := Z 6 0 3 (V (U p2058)) (V p2066)
lemma p2068 : Aug 1 9 11 0 45 6 0 := matrix_leaf (by decide)
lemma p2069 : Aug 2 9 10 3 5 7 5 := Z 5 1 2 (V p1061) (V p1993)
lemma p2070 : Aug 2 7 8 1 20 7 1 := Z 1 0 1 (V (U p256)) (V p1937)
lemma p2071 : Aug 2 8 8 1 24 1 7 := Z 7 0 1 (V (U p218)) (V p2070)
lemma p2072 : Aug 2 8 9 1 31 7 1 := Z 1 0 1 (V (U p1934)) (V p2071)
lemma p2073 : Aug 2 9 9 1 36 1 7 := Z 7 0 1 (V (U p1990)) (V p2072)
lemma p2074 : Aug 2 6 8 1 3 6 5 := Z 5 0 1 (V (U p762)) p1943
lemma p2075 : Aug 2 5 6 2 9 4 0 := Z 0 1 1 (V (U p533)) (V p416)
lemma p2076 : Aug 2 6 6 2 12 0 4 := Z 4 0 2 (V (U p745)) (V p2075)
lemma p2077 : Aug 2 6 7 2 17 4 0 := Z 0 0 2 (V (U p2048)) (V p2076)
lemma p2078 : Aug 1 4 6 0 12 0 2 := matrix_leaf (by decide)
lemma p2079 : Aug 4 5 6 1 1 11 8 := Z 8 1 0 (V (U p1688)) (V p1219)
lemma p2080 : Aug 4 6 6 1 1 10 11 := Z 11 0 1 (V (U p2078)) (V p2079)
lemma p2081 : Aug 6 6 7 1 18 20 1 := Z 1 0 1 (V (U p1890)) (V (U p2080))
lemma p2082 : Aug 6 7 8 3 24 1 16 := Z 16 2 1 (V (U p2077)) (V (U p2081))
lemma p2083 : Aug 6 8 9 4 30 21 0 := Z 0 1 3 (V (U p2074)) (V p2082)
lemma p2084 : Aug 8 9 9 4 33 2 30 := Z 30 0 4 (V (U p1804)) (V (U p2083))
lemma p2085 : Aug 9 9 10 5 3 37 32 := Z 32 1 4 (V (U p2073)) (V (U p2084))
lemma p2086 : Aug 9 10 11 8 44 37 0 := Z 0 3 5 (V (U p2069)) (V (U p2085))
lemma p2087 : Aug 9 11 11 8 50 0 37 := Z 37 0 8 (V (U p2068)) (V p2086)
lemma p2088 : Aug 11 11 11 11 0 43 47 := Z 47 3 8 (V (U p2067)) (V (U p2087))
lemma p2089 : Aug 11 11 13 15 0 52 39 := Z 39 4 11 (V (U p2057)) (V p2088)
lemma p2090 : Aug 11 13 13 16 0 49 51 := Z 51 1 15 (V (U p2045)) (V p2089)
lemma p2091 : Aug 11 13 14 16 0 57 49 := Z 49 0 16 (V (U p2030)) (V p2090)
lemma p2092 : Aug 11 13 15 16 0 63 49 := Z 49 0 16 (V (U p2030)) p2091
lemma p2093 : Aug 11 13 16 16 0 69 49 := Z 49 0 16 (V (U p2030)) p2092
lemma p2094 : Aug 11 13 17 16 0 75 49 := Z 49 0 16 (V (U p2030)) p2093
lemma p2095 : Aug 11 17 17 19 0 67 72 := Z 72 3 16 (V (U p2029)) (V p2094)
lemma p2096 : M 17 11 34 53 119 0 33 1 33 0 0 := K 33 34 19 p2019 (N 1 33 0 17 (U (V p2095)))
lemma p2097 : M 2 2 1 0 0 0 2 1 50 0 0 := R (by decide)
lemma p2098 : M 2 2 1 0 0 0 2 1 50 0 1 := R (by decide)
lemma p2099 : M 2 2 2 0 0 0 2 1 50 0 0 := K 2 0 0 p2097 p2098
lemma p2100 : M 2 2 4 0 1 1 2 1 50 0 0 := K 2 0 0 p2099 (N 1 50 0 2 p24)
lemma p2101 : M 2 2 1 0 0 0 2 1 52 0 0 := R (by decide)
lemma p2102 : M 2 2 1 0 0 0 2 1 52 0 1 := R (by decide)
lemma p2103 : M 2 2 2 0 0 0 2 1 52 0 0 := K 2 0 0 p2101 p2102
lemma p2104 : M 2 2 4 0 1 1 2 1 52 0 0 := K 2 0 0 p2103 (N 1 52 0 2 p24)
lemma p2105 : M 4 2 4 0 1 2 4 1 50 0 0 := I 1 0 0 p2100 p2104
lemma p2106 : M 4 5 4 1 7 1 7 1 50 0 0 := J 1 0 1 p2105 (N 1 50 2 0 (U (V p1965)))
lemma p2107 : M 4 5 8 2 16 2 6 1 50 0 0 := K 6 1 1 p2106 (N 1 50 0 4 (V (U p1152)))
lemma p2108 : M 2 2 1 0 0 0 2 1 54 0 0 := R (by decide)
lemma p2109 : M 2 2 1 0 0 0 2 1 54 0 1 := R (by decide)
lemma p2110 : M 2 2 2 0 0 1 2 1 54 0 1 := K 2 0 0 p2109 (N 1 54 0 2 (V (U p8)))
lemma p2111 : M 2 2 3 0 0 1 2 1 54 0 0 := K 2 0 0 p2108 p2110
lemma p2112 : M 2 2 1 0 0 0 2 1 56 0 0 := R (by decide)
lemma p2113 : M 2 2 1 0 0 0 2 1 56 0 1 := R (by decide)
lemma p2114 : M 2 2 2 0 0 1 2 1 56 0 1 := K 2 0 0 p2113 (N 1 56 0 2 (V (U p8)))
lemma p2115 : M 2 2 3 0 0 1 2 1 56 0 0 := K 2 0 0 p2112 p2114
lemma p2116 : M 4 2 3 0 0 2 4 1 54 0 0 := I 0 0 0 p2111 p2115
lemma p2117 : M 4 5 3 1 4 1 7 1 54 0 0 := J 1 0 1 p2116 (N 1 54 2 0 (U (V p827)))
lemma p2118 : M 4 5 8 2 16 2 6 1 54 0 0 := K 6 1 1 p2117 (N 1 54 0 3 p1227)
lemma p2119 : M 8 5 8 4 14 4 12 1 50 0 0 := I 14 2 2 p2107 p2118
lemma p2120 : Aug 6 6 8 3 4 19 12 := Z 12 0 3 (V (U p1629)) (V p888)
lemma p2121 : Aug 6 8 8 4 4 17 18 := Z 18 1 3 (V (U p1692)) (V p2120)
lemma p2122 : M 8 11 8 8 32 0 29 1 50 0 0 := J 0 4 4 p2119 (N 1 50 5 0 (U (V p2121)))
lemma p2123 : Aug 1 8 8 0 16 0 6 := matrix_leaf (by decide)
lemma p2124 : Aug 2 6 7 2 14 5 0 := Z 0 1 1 (V (U p781)) (V p2050)
lemma p2125 : Aug 2 6 8 2 19 5 0 := Z 0 0 2 (V (U p2048)) p2124
lemma p2126 : Aug 2 8 8 3 24 0 4 := Z 4 1 2 (V p184) (V p2125)
lemma p2127 : Aug 2 5 6 2 6 4 1 := Z 1 1 1 (V p120) (V p103)
lemma p2128 : Aug 2 6 6 3 6 1 3 := Z 3 1 2 (V (U p746)) (V p2127)
lemma p2129 : Aug 2 6 7 3 10 3 1 := Z 1 0 3 (V (U p657)) (V p2128)
lemma p2130 : Aug 2 4 5 3 2 1 1 := Z 1 1 2 (V (U p182)) p360
lemma p2131 : Aug 2 5 5 3 5 1 1 := Z 1 0 3 (V (U p532)) (V p2130)
lemma p2132 : Aug 2 5 6 3 8 1 1 := Z 1 0 3 (V (U p532)) p2131
lemma p2133 : Aug 2 4 5 2 4 1 2 := Z 2 0 2 (V (U p181)) p360
lemma p2134 : Aug 4 4 5 3 3 5 3 := Z 3 0 3 (V (U p1197)) (U (V (U p100)))
lemma p2135 : Aug 4 5 6 5 6 5 1 := Z 1 2 3 (V (U p2133)) (V (U p2134))
lemma p2136 : Aug 5 6 6 8 6 2 3 := Z 3 3 5 (V (U p2132)) (V (U p2135))
lemma p2137 : Aug 6 6 7 10 3 6 4 := Z 4 2 8 (V (U p2008)) (V (U p2136))
lemma p2138 : Aug 6 7 8 13 9 5 0 := Z 0 3 10 (V (U p2129)) (V (U p2137))
lemma p2139 : Aug 6 8 8 13 14 0 5 := Z 5 0 13 (V (U p1707)) (V p2138)
lemma p2140 : Aug 8 8 8 16 0 9 11 := Z 11 3 13 (V (U p2126)) (V (U p2139))
lemma p2141 : Aug 8 8 9 16 11 15 0 := Z 0 0 16 (V (U p2123)) (U (V (U p2140)))
lemma p2142 : Aug 8 8 10 16 15 17 0 := Z 0 0 16 (V (U p2123)) (U p2141)
lemma p2143 : Aug 8 8 11 16 17 21 0 := Z 0 0 16 (V (U p2123)) (U p2142)
lemma p2144 : M 8 11 16 24 49 0 13 1 50 0 0 := K 13 8 16 p2122 (N 1 50 0 8 (V p2143))
lemma p2145 : M 2 2 1 0 0 0 2 1 58 0 0 := R (by decide)
lemma p2146 : M 2 2 1 0 0 0 2 1 58 0 1 := R (by decide)
lemma p2147 : M 2 2 2 1 0 0 1 1 58 0 1 := K 1 0 1 p2146 (N 1 58 0 2 (V (U p21)))
lemma p2148 : M 2 2 3 1 0 0 1 1 58 0 0 := K 1 0 1 p2145 p2147
lemma p2149 : M 2 2 1 0 0 0 2 1 60 0 0 := R (by decide)
lemma p2150 : M 2 1 2 0 1 0 0 1 60 1 1 := Q (by decide)
lemma p2151 : M 2 2 2 0 1 0 2 1 60 0 1 := J 0 0 0 (N 1 60 0 1 (U p30)) p2150
lemma p2152 : M 2 2 3 0 1 0 2 1 60 0 0 := K 2 0 0 p2149 p2151
lemma p2153 : M 4 2 3 1 0 0 3 1 58 0 0 := I 0 1 0 p2148 p2152
lemma p2154 : M 4 5 3 1 3 0 10 1 58 0 0 := J 0 1 0 p2153 (N 1 58 2 0 (U (V p822)))
lemma p2155 : M 4 5 8 1 13 1 10 1 58 0 0 := K 10 1 0 p2154 (N 1 58 0 3 p1156)
lemma p2156 : M 2 2 1 0 0 0 2 1 62 0 0 := R (by decide)
lemma p2157 : M 2 2 1 0 0 0 2 1 62 0 1 := R (by decide)
lemma p2158 : M 2 2 2 0 0 1 2 1 62 0 1 := K 2 0 0 p2157 (N 1 62 0 2 (V (U p8)))
lemma p2159 : M 2 2 3 0 0 1 2 1 62 0 0 := K 2 0 0 p2156 p2158
lemma p2160 : M 2 5 3 1 3 0 4 1 62 0 0 := J 0 0 1 p2159 (N 1 62 2 0 p107)
lemma p2161 : M 3 2 1 0 0 0 3 1 64 0 0 := R (by decide)
lemma p2162 : M 3 1 2 0 1 0 0 1 64 1 1 := Q (by decide)
lemma p2163 : M 3 2 2 0 1 0 3 1 64 0 1 := J 0 0 0 (N 1 64 0 1 (U (V p247))) p2162
lemma p2164 : M 3 2 3 0 1 0 3 1 64 0 0 := K 3 0 0 p2161 p2163
lemma p2165 : M 3 5 3 0 4 0 9 1 64 0 0 := J 0 0 0 p2164 (N 1 64 2 0 (U p813))
lemma p2166 : M 5 5 3 1 3 0 13 1 62 0 0 := I 3 1 0 p2160 p2165
lemma p2167 : M 5 5 8 1 13 1 13 1 62 0 0 := K 13 1 0 p2166 (N 1 62 0 3 (U p1174))
lemma p2168 : M 9 5 8 2 12 2 23 1 58 0 0 := I 12 1 1 p2155 p2167
lemma p2169 : Aug 2 6 8 0 20 0 7 := Z 7 0 0 (V p1267) p1561
lemma p2170 : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U p1200)) (V (U p441))
lemma p2171 : Aug 4 6 7 1 21 1 9 := Z 9 0 1 (V (U p1255)) (V p1167)
lemma p2172 : Aug 6 7 8 2 2 18 20 := Z 20 1 1 (V (U p2171)) (V (U p2171))
lemma p2173 : Aug 6 8 9 2 2 27 18 := Z 18 0 2 (V (U p2169)) (V p2172)
lemma p2174 : M 9 11 8 4 30 0 50 1 58 0 0 := J 0 2 2 p2168 (N 1 58 5 0 (U (V p2173)))
lemma p2175 : Aug 2 5 5 1 0 4 4 := Z 4 0 1 (V (U p544)) (V p1218)
lemma p2176 : Aug 2 5 6 1 0 5 4 := Z 4 0 1 (V (U p544)) p2175
lemma p2177 : Aug 2 6 6 1 0 5 5 := Z 5 0 1 (V (U p762)) (V p2176)
lemma p2178 : Aug 2 6 7 1 0 6 5 := Z 5 0 1 (V (U p762)) p2177
lemma p2179 : Aug 2 7 7 1 0 6 6 := Z 6 0 1 (V (U p1633)) (V p2178)
lemma p2180 : Aug 2 7 8 1 0 7 6 := Z 6 0 1 (V (U p1633)) p2179
lemma p2181 : Aug 2 8 8 1 0 7 7 := Z 7 0 1 (V (U p1632)) (V p2180)
lemma p2182 : Aug 2 8 9 1 0 8 7 := Z 7 0 1 (V (U p1632)) p2181
lemma p2183 : Aug 1 9 9 0 45 0 4 := matrix_leaf (by decide)
lemma p2184 : Aug 2 7 9 0 34 7 1 := Z 1 0 0 (V (U p978)) (V p1128)
lemma p2185 : Aug 2 9 9 0 45 1 7 := Z 7 0 0 (V (U p2060)) (V p2184)
lemma p2186 : Aug 3 9 9 0 45 1 11 := X 45 0 0 p2183 p2185
lemma p2187 : Aug 4 9 9 0 45 1 15 := X 45 0 0 p2183 p2186
lemma p2188 : Aug 5 9 9 0 45 1 19 := X 45 0 0 p2183 p2187
lemma p2189 : Aug 6 9 9 0 45 1 23 := X 45 0 0 p2183 p2188
lemma p2190 : Aug 7 9 9 0 45 1 27 := X 45 0 0 p2183 p2189
lemma p2191 : Aug 8 9 9 0 45 1 31 := X 45 0 0 p2183 p2190
lemma p2192 : Aug 8 9 11 1 53 38 0 := Z 0 1 0 (V (U p2182)) (V p2191)
lemma p2193 : M 9 11 16 5 68 0 49 1 58 0 0 := K 49 4 1 p2174 (N 1 58 0 8 (V (U p2192)))
lemma p2194 : M 17 11 16 29 44 0 62 1 50 0 0 := I 44 24 5 p2144 p2193
lemma p2195 : Aug 2 11 14 0 77 0 11 := Z 11 0 0 (V p2033) p2044
lemma p2196 : Aug 2 11 16 0 88 0 11 := Z 11 0 0 (V p2033) p2195
lemma p2197 : Aug 2 11 18 0 99 0 11 := Z 11 0 0 (V p2033) p2196
lemma p2198 : Aug 2 9 10 5 0 5 4 := Z 4 1 4 (V (U p1995)) p1814
lemma p2199 : Aug 2 9 11 5 0 6 4 := Z 4 0 5 (V (U p1807)) p2198
lemma p2200 : Aug 2 9 12 5 0 7 4 := Z 4 0 5 (V (U p1807)) p2199
lemma p2201 : Aug 2 9 13 5 0 8 4 := Z 4 0 5 (V (U p1807)) p2200
lemma p2202 : Aug 2 9 14 5 0 9 4 := Z 4 0 5 (V (U p1807)) p2201
lemma p2203 : Aug 2 9 15 5 0 10 4 := Z 4 0 5 (V (U p1807)) p2202
lemma p2204 : Aug 2 9 16 5 0 11 4 := Z 4 0 5 (V (U p1807)) p2203
lemma p2205 : Aug 2 9 17 5 0 12 4 := Z 4 0 5 (V (U p1807)) p2204
lemma p2206 : Aug 2 9 18 5 0 13 4 := Z 4 0 5 (V (U p1807)) p2205
lemma p2207 : Aug 2 9 10 0 45 0 9 := Z 9 0 0 (V p2031) (V p1998)
lemma p2208 : Aug 2 9 12 0 54 0 9 := Z 9 0 0 (V p2031) p2207
lemma p2209 : Aug 2 9 14 0 63 0 9 := Z 9 0 0 (V p2031) p2208
lemma p2210 : Aug 2 9 16 0 72 0 9 := Z 9 0 0 (V p2031) p2209
lemma p2211 : Aug 2 9 18 0 81 0 9 := Z 9 0 0 (V p2031) p2210
lemma p2212 : Aug 1 5 9 0 20 5 0 := matrix_leaf (by decide)
lemma p2213 : Aug 1 5 8 0 5 7 0 := matrix_leaf (by decide)
lemma p2214 : Aug 1 5 8 0 20 4 0 := matrix_leaf (by decide)
lemma p2215 : Aug 1 5 7 0 20 3 0 := matrix_leaf (by decide)
lemma p2216 : Aug 1 5 6 0 5 5 0 := matrix_leaf (by decide)
lemma p2217 : Aug 1 5 6 0 20 2 0 := matrix_leaf (by decide)
lemma p2218 : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma p2219 : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U p365) (U p451)
lemma p2220 : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U p365)) (V p2219)
lemma p2221 : Aug 4 5 5 0 5 4 12 := Z 12 0 0 (V (U p1246)) (V p2220)
lemma p2222 : Aug 5 5 5 0 4 5 16 := Y 5 0 0 (U p2218) (U p2221)
lemma p2223 : Aug 5 5 6 0 4 20 5 := Z 5 0 0 (V (U p2218)) (V p2222)
lemma p2224 : Aug 5 6 6 0 6 5 20 := Z 20 0 0 (V (U p2217)) (V p2223)
lemma p2225 : Aug 5 6 7 0 11 20 5 := Z 5 0 0 (V (U p2216)) (V p2224)
lemma p2226 : Aug 5 7 7 0 14 5 20 := Z 20 0 0 (V (U p2215)) (V p2225)
lemma p2227 : Aug 5 7 8 0 20 20 5 := Z 5 0 0 (V (U p703)) (V p2226)
lemma p2228 : Aug 5 8 8 0 24 5 20 := Z 20 0 0 (V (U p2214)) (V p2227)
lemma p2229 : Aug 5 8 9 0 31 20 5 := Z 5 0 0 (V (U p2213)) (V p2228)
lemma p2230 : Aug 5 9 9 0 36 5 20 := Z 20 0 0 (V (U p2212)) (V p2229)
lemma p2231 : Aug 5 9 10 0 41 5 20 := Z 20 0 0 (V (U p2212)) p2230
lemma p2232 : Aug 5 9 11 0 46 5 20 := Z 20 0 0 (V (U p2212)) p2231
lemma p2233 : Aug 5 9 12 0 51 5 20 := Z 20 0 0 (V (U p2212)) p2232
lemma p2234 : Aug 5 9 13 0 56 5 20 := Z 20 0 0 (V (U p2212)) p2233
lemma p2235 : Aug 5 9 14 0 61 5 20 := Z 20 0 0 (V (U p2212)) p2234
lemma p2236 : Aug 5 9 15 0 66 5 20 := Z 20 0 0 (V (U p2212)) p2235
lemma p2237 : Aug 5 9 16 0 71 5 20 := Z 20 0 0 (V (U p2212)) p2236
lemma p2238 : Aug 5 9 17 0 76 5 20 := Z 20 0 0 (V (U p2212)) p2237
lemma p2239 : Aug 5 9 18 0 81 5 20 := Z 20 0 0 (V (U p2212)) p2238
lemma p2240 : Aug 7 9 18 0 81 5 29 := X 81 0 0 p2211 p2239
lemma p2241 : Aug 9 9 18 0 5 81 38 := Y 81 0 0 (U p2211) (U p2240)
lemma p2242 : Aug 9 11 18 5 94 0 42 := Y 0 5 0 (U p2206) (U p2241)
lemma p2243 : Aug 11 11 18 5 0 94 53 := Y 94 0 5 (U p2197) (U p2242)
lemma p2244 : Aug 11 13 18 5 0 94 64 := Y 94 0 5 (U p2197) p2243
lemma p2245 : Aug 11 15 18 5 0 94 75 := Y 94 0 5 (U p2197) p2244
lemma p2246 : Aug 11 17 18 5 0 94 86 := Y 94 0 5 (U p2197) p2245
lemma p2247 : M 17 11 34 34 138 0 57 1 50 0 0 := K 57 29 5 p2194 (N 1 50 0 16 (U p2246))
lemma p2248 : M 34 11 34 87 85 0 90 1 33 0 0 := I 85 53 34 p2096 p2247
lemma p2249 : M 67 11 34 165 7 0 183 1 0 0 0 := I 7 78 87 p1903 p2248
lemma p2250 : M 1 2 2 0 0 0 0 1 0 0 34 := P (by decide)
lemma p2251 : M 3 2 2 0 0 0 4 1 0 0 34 := I 0 0 0 p2250 (N 1 1 0 34 p387)
lemma p2252 : M 3 5 2 0 4 0 7 1 0 0 34 := J 0 0 0 p2251 (N 1 0 2 34 (U (V (U p581))))
lemma p2253 : M 1 2 2 0 0 0 0 1 0 0 36 := P (by decide)
lemma p2254 : M 3 2 2 0 0 0 4 1 0 0 36 := I 0 0 0 p2253 (N 1 1 0 36 p387)
lemma p2255 : M 1 2 2 0 0 0 0 1 0 0 38 := P (by decide)
lemma p2256 : M 3 2 2 0 0 0 4 1 0 0 38 := I 0 0 0 p2255 (N 1 1 0 38 p387)
lemma p2257 : M 3 2 4 0 0 0 4 1 0 0 36 := K 4 0 0 p2254 p2256
lemma p2258 : M 3 5 4 0 8 0 7 1 0 0 36 := J 0 0 0 p2257 (N 1 0 2 36 (U p926))
lemma p2259 : M 3 5 6 0 12 0 7 1 0 0 34 := K 7 0 0 p2252 p2258
lemma p2260 : Aug 3 5 6 0 12 0 9 := Z 9 0 0 (V (U p1710)) p1241
lemma p2261 : M 6 5 6 0 12 0 16 1 0 0 34 := I 12 0 0 p2259 (N 1 3 0 34 p2260)
lemma p2262 : M 6 11 6 0 33 0 31 1 0 0 34 := J 0 0 0 p2261 (N 1 0 5 34 (U (V p1563)))
lemma p2263 : M 1 2 2 0 0 0 0 1 0 0 40 := P (by decide)
lemma p2264 : M 3 2 2 0 0 0 4 1 0 0 40 := I 0 0 0 p2263 (N 1 1 0 40 p387)
lemma p2265 : M 3 5 2 0 4 0 7 1 0 0 40 := J 0 0 0 p2264 (N 1 0 2 40 (U (V (U p581))))
lemma p2266 : M 1 2 2 0 0 0 0 1 0 0 42 := P (by decide)
lemma p2267 : M 3 2 2 0 0 0 4 1 0 0 42 := I 0 0 0 p2266 (N 1 1 0 42 p387)
lemma p2268 : M 1 2 2 0 0 0 0 1 0 0 44 := P (by decide)
lemma p2269 : M 3 2 2 0 0 0 4 1 0 0 44 := I 0 0 0 p2268 (N 1 1 0 44 p387)
lemma p2270 : M 3 2 4 0 0 0 4 1 0 0 42 := K 4 0 0 p2267 p2269
lemma p2271 : M 3 5 4 0 8 0 7 1 0 0 42 := J 0 0 0 p2270 (N 1 0 2 42 (U p926))
lemma p2272 : M 3 5 6 0 12 0 7 1 0 0 40 := K 7 0 0 p2265 p2271
lemma p2273 : M 6 5 6 0 12 0 16 1 0 0 40 := I 12 0 0 p2272 (N 1 3 0 40 p2260)
lemma p2274 : M 6 11 6 0 33 0 31 1 0 0 40 := J 0 0 0 p2273 (N 1 0 5 40 (U (V p1563)))
lemma p2275 : M 6 11 12 0 66 0 31 1 0 0 34 := K 31 0 0 p2262 p2274
lemma p2276 : Aug 2 8 8 1 4 6 7 := Z 7 0 1 (V (U p1632)) (V p1944)
lemma p2277 : Aug 2 8 9 1 4 7 7 := Z 7 0 1 (V (U p1632)) p2276
lemma p2278 : Aug 2 9 10 1 5 9 7 := Z 7 0 1 (V p1060) (V p2277)
lemma p2279 : Aug 1 3 8 0 3 7 0 := matrix_leaf (by decide)
lemma p2280 : Aug 2 3 7 1 8 3 1 := Z 1 0 1 (V (U p82)) p658
lemma p2281 : Aug 3 6 8 1 23 10 0 := Z 0 1 0 (V (U p773)) (V p1338)
lemma p2282 : Aug 3 8 8 2 26 1 9 := Z 9 1 1 (V (U p234)) (V p2281)
lemma p2283 : Aug 3 8 9 2 33 9 1 := Z 1 0 2 (V (U p2279)) (V p2282)
lemma p2284 : Aug 4 6 8 0 2 16 11 := Z 11 0 0 (V p1646) (V p1646)
lemma p2285 : Aug 6 7 8 0 27 2 20 := Y 2 0 0 (U p1891) (U p2284)
lemma p2286 : Aug 6 8 9 2 33 24 0 := Z 0 2 0 (V (U p1885)) (V p2285)
lemma p2287 : Aug 8 9 9 4 33 1 31 := Z 31 2 2 (V (U p2283)) (V (U p2286))
lemma p2288 : Aug 9 9 10 5 1 39 32 := Z 32 1 4 (V (U p1999)) (V (U p2287))
lemma p2289 : Aug 9 10 11 6 48 39 0 := Z 0 1 5 (V (U p2278)) (V (U p2288))
lemma p2290 : Aug 9 11 11 6 54 0 39 := Z 39 0 6 (V (U p2068)) (V p2289)
lemma p2291 : Aug 9 11 12 6 60 0 39 := Z 39 0 6 (V (U p2068)) p2290
lemma p2292 : M 15 11 12 6 60 0 70 1 0 0 34 := I 60 0 6 p2275 (N 1 6 0 34 p2291)
lemma p2293 : M 2 2 1 0 0 0 2 1 0 0 46 := R (by decide)
lemma p2294 : M 1 2 2 0 0 0 0 1 0 0 47 := P (by decide)
lemma p2295 : M 2 2 2 0 0 0 2 1 0 0 47 := I 0 0 0 p2294 (N 1 1 0 47 p30)
lemma p2296 : M 2 2 3 0 0 0 2 1 0 0 46 := K 2 0 0 p2293 p2295
lemma p2297 : M 4 2 3 0 0 0 6 1 0 0 46 := I 0 0 0 p2296 (N 1 2 0 46 p496)
lemma p2298 : M 4 5 3 0 6 0 10 1 0 0 46 := J 0 0 0 p2297 (N 1 0 2 46 (U (V p874)))
lemma p2299 : M 2 2 1 0 0 0 2 1 0 0 49 := R (by decide)
lemma p2300 : M 1 2 2 0 0 0 0 1 0 0 50 := P (by decide)
lemma p2301 : M 2 2 2 0 0 0 2 1 0 0 50 := I 0 0 0 p2300 (N 1 1 0 50 p30)
lemma p2302 : M 2 2 3 0 0 0 2 1 0 0 49 := K 2 0 0 p2299 p2301
lemma p2303 : M 4 2 3 0 0 0 6 1 0 0 49 := I 0 0 0 p2302 (N 1 2 0 49 p496)
lemma p2304 : M 4 5 3 0 6 0 10 1 0 0 49 := J 0 0 0 p2303 (N 1 0 2 49 (U (V p874)))
lemma p2305 : M 4 5 6 0 12 0 10 1 0 0 46 := K 10 0 0 p2298 p2304
lemma p2306 : M 8 5 6 0 12 0 22 1 0 0 46 := I 12 0 0 p2305 (N 1 4 0 46 p1413)
lemma p2307 : Aug 6 6 8 0 0 20 21 := Z 21 0 0 (V (U p1559)) p1563
lemma p2308 : M 8 11 6 0 33 0 42 1 0 0 46 := J 0 0 0 p2306 (N 1 0 5 46 (U (V p2307)))
lemma p2309 : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U p2049)) (V (U p1356))
lemma p2310 : Aug 5 6 7 3 18 12 0 := Z 0 0 3 (V (U p1751)) (V (U p2309))
lemma p2311 : Aug 6 7 7 3 19 0 18 := Z 18 0 3 (V (U p1877)) (V (U p2310))
lemma p2312 : Aug 6 7 9 3 25 24 0 := Z 0 0 3 (V (U p1753)) (V p2311)
lemma p2313 : M 15 11 6 3 30 0 73 1 0 0 46 := I 30 0 3 p2308 (N 1 8 0 46 (V (U p1296)))
lemma p2314 : M 1 2 2 0 0 0 0 1 0 0 52 := P (by decide)
lemma p2315 : M 2 2 2 0 0 0 2 1 0 0 52 := I 0 0 0 p2314 (N 1 1 0 52 p30)
lemma p2316 : M 4 2 2 0 0 0 6 1 0 0 52 := I 0 0 0 p2315 (N 1 2 0 52 p387)
lemma p2317 : M 2 2 1 0 0 0 2 1 0 0 54 := R (by decide)
lemma p2318 : M 1 2 2 0 0 0 0 1 0 0 55 := P (by decide)
lemma p2319 : M 2 2 2 0 0 0 2 1 0 0 55 := I 0 0 0 p2318 (N 1 1 0 55 p30)
lemma p2320 : M 2 2 3 0 0 0 2 1 0 0 54 := K 2 0 0 p2317 p2319
lemma p2321 : M 4 2 3 0 0 0 6 1 0 0 54 := I 0 0 0 p2320 (N 1 2 0 54 p496)
lemma p2322 : M 4 2 5 0 0 0 6 1 0 0 52 := K 6 0 0 p2316 p2321
lemma p2323 : Aug 1 3 4 0 8 0 1 := matrix_leaf (by decide)
lemma p2324 : M 4 5 5 0 10 0 10 1 0 0 52 := J 0 0 0 p2322 (N 1 0 2 52 (U p1389))
lemma p2325 : M 1 2 2 0 0 0 0 1 0 0 57 := P (by decide)
lemma p2326 : M 2 2 2 0 0 0 2 1 0 0 57 := I 0 0 0 p2325 (N 1 1 0 57 p30)
lemma p2327 : M 4 2 2 0 0 0 6 1 0 0 57 := I 0 0 0 p2326 (N 1 2 0 57 p387)
lemma p2328 : M 4 5 2 0 4 0 10 1 0 0 57 := J 0 0 0 p2327 (N 1 0 2 57 (U (V (U p460))))
lemma p2329 : M 4 5 7 0 14 0 10 1 0 0 52 := K 10 0 0 p2324 p2328
lemma p2330 : Aug 3 5 5 0 10 3 6 := Z 6 0 0 (V (U p642)) (V p1314)
lemma p2331 : Aug 4 5 5 0 10 3 9 := X 10 0 0 p860 p2330
lemma p2332 : M 9 5 7 2 12 3 20 1 0 0 52 := I 12 0 2 p2329 (N 1 4 0 52 (U p1450))
lemma p2333 : Aug 4 6 7 0 23 1 10 := Z 10 0 0 (V (U p1255)) (V p2010)
lemma p2334 : Aug 3 5 5 3 4 0 6 := Z 6 1 2 (V (U p1709)) (V p1712)
lemma p2335 : Aug 3 5 6 3 8 6 0 := Z 0 0 3 (V (U p579)) (V p2334)
lemma p2336 : Aug 4 5 6 0 11 14 1 := Y 14 0 0 (U p1558) (U p1252)
lemma p2337 : Aug 5 6 7 3 20 1 8 := Z 8 3 0 (V (U p2335)) (V (U p2336))
lemma p2338 : Aug 6 7 9 3 2 18 20 := Z 20 0 3 (V (U p2333)) (V (U p2337))
lemma p2339 : M 9 11 7 5 32 0 38 1 0 0 52 := J 0 2 3 p2332 (N 1 0 5 52 (U (V p2338)))
lemma p2340 : Aug 6 7 11 1 36 32 0 := Z 0 1 0 (V (U p2178)) p1826
lemma p2341 : M 15 11 7 6 31 0 70 1 0 0 52 := I 31 5 1 p2339 (N 1 9 0 52 (V p2340))
lemma p2342 : M 15 11 13 9 61 0 67 1 0 0 46 := K 67 3 6 p2313 p2341
lemma p2343 : M 15 11 25 15 121 0 61 1 0 0 34 := K 61 6 9 p2292 p2342
lemma p2344 : Aug 1 11 18 0 90 0 6 := matrix_leaf (by decide)
lemma p2345 : Aug 2 8 9 3 8 4 5 := Z 5 0 3 (V (U p218)) p1932
lemma p2346 : Aug 2 9 10 4 10 6 3 := Z 3 1 3 (V p2059) (V p2345)
lemma p2347 : Aug 2 6 6 1 12 2 4 := Z 4 0 1 (V p608) (V p902)
lemma p2348 : Aug 2 6 8 2 15 5 1 := Z 1 1 1 (V (U p53)) (V p2347)
lemma p2349 : Aug 2 8 8 3 20 1 4 := Z 4 1 2 (V p184) (V p2348)
lemma p2350 : Aug 2 8 9 3 26 4 1 := Z 1 0 3 (V (U p233)) (V p2349)
lemma p2351 : Aug 1 7 8 0 7 7 0 := matrix_leaf (by decide)
lemma p2352 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U p57)) p494
lemma p2353 : Aug 2 5 6 0 17 4 1 := Z 1 0 0 (V (U p145)) (V p2352)
lemma p2354 : Aug 2 6 6 0 21 1 4 := Z 4 0 0 (V (U p657)) (V p2353)
lemma p2355 : Aug 2 6 7 0 25 1 4 := Z 4 0 0 (V (U p657)) p2354
lemma p2356 : Aug 2 7 8 0 31 6 1 := Z 1 0 0 (V (U p978)) (V p2355)
lemma p2357 : Aug 1 6 7 0 6 6 0 := matrix_leaf (by decide)
lemma p2358 : Aug 3 5 5 1 13 1 4 := Z 4 0 1 (V (U p862)) (V (U p896))
lemma p2359 : Aug 5 5 6 2 2 8 12 := Z 12 1 1 (V (U p2358)) (V (U p2358))
lemma p2360 : Aug 5 6 7 3 13 15 1 := Z 1 1 2 (V (U p1941)) (V (U p2359))
lemma p2361 : Aug 6 7 7 5 20 1 11 := Z 11 2 3 (V (U p2124)) (V (U p2360))
lemma p2362 : Aug 6 7 8 5 26 11 1 := Z 1 0 5 (V (U p2357)) (V p2361)
lemma p2363 : Aug 7 8 8 5 17 2 26 := Z 26 0 5 (V (U p2356)) (V (U p2362))
lemma p2364 : Aug 7 8 9 5 24 26 2 := Z 2 0 5 (V (U p2351)) (V p2363)
lemma p2365 : Aug 8 9 9 8 30 3 21 := Z 21 3 5 (V (U p2350)) (V (U p2364))
lemma p2366 : Aug 9 9 10 10 4 26 28 := Z 28 2 8 (V (U p2065)) (V (U p2365))
lemma p2367 : Aug 9 10 11 14 32 31 0 := Z 0 4 10 (V (U p2346)) (V (U p2366))
lemma p2368 : Aug 9 11 11 14 38 0 31 := Z 31 0 14 (V (U p2068)) (V p2367)
lemma p2369 : Aug 9 11 12 14 44 0 31 := Z 31 0 14 (V (U p2068)) p2368
lemma p2370 : Aug 9 11 13 14 50 0 31 := Z 31 0 14 (V (U p2068)) p2369
lemma p2371 : Aug 9 11 14 14 56 0 31 := Z 31 0 14 (V (U p2068)) p2370
lemma p2372 : Aug 9 11 15 14 62 0 31 := Z 31 0 14 (V (U p2068)) p2371
lemma p2373 : Aug 9 11 16 14 68 0 31 := Z 31 0 14 (V (U p2068)) p2372
lemma p2374 : Aug 9 11 17 14 74 0 31 := Z 31 0 14 (V (U p2068)) p2373
lemma p2375 : Aug 9 11 18 14 80 0 31 := Z 31 0 14 (V (U p2068)) p2374
lemma p2376 : Aug 11 18 18 28 0 62 66 := Z 66 14 14 (V (U p2375)) (V (U p2375))
lemma p2377 : Aug 11 18 19 28 0 72 62 := Z 62 0 28 (V (U p2344)) (V p2376)
lemma p2378 : Aug 11 18 20 28 0 78 62 := Z 62 0 28 (V (U p2344)) p2377
lemma p2379 : Aug 11 18 21 28 0 84 62 := Z 62 0 28 (V (U p2344)) p2378
lemma p2380 : Aug 11 18 22 28 0 90 62 := Z 62 0 28 (V (U p2344)) p2379
lemma p2381 : Aug 11 18 23 28 0 96 62 := Z 62 0 28 (V (U p2344)) p2380
lemma p2382 : Aug 11 18 24 28 0 102 62 := Z 62 0 28 (V (U p2344)) p2381
lemma p2383 : Aug 11 18 25 28 0 108 62 := Z 62 0 28 (V (U p2344)) p2382
lemma p2384 : M 33 11 25 43 93 0 123 1 0 0 34 := I 93 15 28 p2343 (N 1 15 0 34 (U p2383))
lemma p2385 : M 2 2 1 0 0 0 2 1 0 0 59 := R (by decide)
lemma p2386 : M 1 2 2 0 0 0 0 1 0 0 60 := P (by decide)
lemma p2387 : M 2 2 2 0 0 0 2 1 0 0 60 := I 0 0 0 p2386 (N 1 1 0 60 p30)
lemma p2388 : M 2 2 3 0 0 0 2 1 0 0 59 := K 2 0 0 p2385 p2387
lemma p2389 : M 2 5 3 0 6 0 4 1 0 0 59 := J 0 0 0 p2388 (N 1 0 2 59 p812)
lemma p2390 : M 5 5 3 0 6 0 13 1 0 0 59 := I 6 0 0 p2389 (N 1 2 0 59 (V p814))
lemma p2391 : M 2 2 1 0 0 0 2 1 0 0 62 := R (by decide)
lemma p2392 : M 1 2 2 0 0 0 0 1 0 0 63 := P (by decide)
lemma p2393 : M 2 2 2 0 0 0 2 1 0 0 63 := I 0 0 0 p2392 (N 1 1 0 63 p30)
lemma p2394 : M 2 2 3 0 0 0 2 1 0 0 62 := K 2 0 0 p2391 p2393
lemma p2395 : M 2 5 3 0 6 0 4 1 0 0 62 := J 0 0 0 p2394 (N 1 0 2 62 p812)
lemma p2396 : M 5 5 3 0 6 0 13 1 0 0 62 := I 6 0 0 p2395 (N 1 2 0 62 (V p814))
lemma p2397 : M 5 5 6 0 12 0 13 1 0 0 59 := K 13 0 0 p2390 p2396
lemma p2398 : M 10 5 6 0 12 0 28 1 0 0 59 := I 12 0 0 p2397 (N 1 5 0 59 (U p1554))
lemma p2399 : Aug 6 6 10 0 0 25 21 := Z 21 0 0 (V (U p1559)) p2307
lemma p2400 : M 10 11 6 0 33 0 53 1 0 0 59 := J 0 0 0 p2398 (N 1 0 5 59 (U (V p2399)))
lemma p2401 : M 2 2 1 0 0 0 2 1 0 0 65 := R (by decide)
lemma p2402 : M 1 2 2 0 0 0 0 1 0 0 66 := P (by decide)
lemma p2403 : M 2 2 2 0 0 0 2 1 0 0 66 := I 0 0 0 p2402 (N 1 1 0 66 p30)
lemma p2404 : M 2 2 3 0 0 0 2 1 0 0 65 := K 2 0 0 p2401 p2403
lemma p2405 : M 2 5 3 0 6 0 4 1 0 0 65 := J 0 0 0 p2404 (N 1 0 2 65 p812)
lemma p2406 : M 5 5 3 0 6 0 13 1 0 0 65 := I 6 0 0 p2405 (N 1 2 0 65 (V p814))
lemma p2407 : M 1 2 2 0 0 0 0 1 0 0 68 := P (by decide)
lemma p2408 : M 2 2 2 0 0 0 2 1 0 0 68 := I 0 0 0 p2407 (N 1 1 0 68 p30)
lemma p2409 : M 1 2 2 0 0 0 0 1 0 0 70 := P (by decide)
lemma p2410 : M 2 2 2 0 0 0 2 1 0 0 70 := I 0 0 0 p2409 (N 1 1 0 70 p30)
lemma p2411 : M 2 2 4 0 0 0 2 1 0 0 68 := K 2 0 0 p2408 p2410
lemma p2412 : M 2 5 4 0 8 0 4 1 0 0 68 := J 0 0 0 p2411 (N 1 0 2 68 p1126)
lemma p2413 : M 5 5 4 0 8 0 13 1 0 0 68 := I 8 0 0 p2412 (N 1 2 0 68 (V p1151))
lemma p2414 : M 5 5 7 0 14 0 13 1 0 0 65 := K 13 0 0 p2406 p2413
lemma p2415 : M 10 5 7 2 12 3 23 1 0 0 65 := I 12 0 2 p2414 (N 1 5 0 65 (U p1450))
lemma p2416 : Aug 2 5 6 1 11 3 2 := Z 2 0 1 (V (U p917)) (V p103)
lemma p2417 : Aug 2 6 6 1 15 2 3 := Z 3 0 1 (V (U p657)) (V p2416)
lemma p2418 : Aug 2 6 7 1 19 2 3 := Z 3 0 1 (V (U p657)) p2417
lemma p2419 : Aug 1 4 6 0 12 3 0 := matrix_leaf (by decide)
lemma p2420 : Aug 4 6 6 1 16 0 11 := Z 11 0 1 (V (U p2419)) (V p1220)
lemma p2421 : Aug 6 7 8 2 0 22 18 := Z 18 1 1 (V (U p934)) (V (U p934))
lemma p2422 : Aug 6 7 10 3 2 25 17 := Z 17 1 2 (V (U p2418)) p2421
lemma p2423 : M 10 11 7 5 29 0 48 1 0 0 65 := J 0 2 3 p2415 (N 1 0 5 65 (U (V p2422)))
lemma p2424 : M 10 11 13 5 62 0 48 1 0 0 59 := K 48 0 5 p2400 p2423
lemma p2425 : Aug 2 6 9 0 21 11 0 := Z 0 0 0 (V (U p1818)) p2038
lemma p2426 : Aug 2 6 10 0 27 11 0 := Z 0 0 0 (V (U p1818)) p2425
lemma p2427 : Aug 2 6 11 0 33 11 0 := Z 0 0 0 (V (U p1818)) p2426
lemma p2428 : Aug 6 9 9 3 34 0 24 := Z 24 0 3 (V (U p1823)) (V p2312)
lemma p2429 : Aug 6 9 11 3 42 30 0 := Z 0 0 3 (V (U p1755)) (V p2428)
lemma p2430 : Aug 6 11 11 3 53 0 30 := Z 30 0 3 (V (U p2427)) (V p2429)
lemma p2431 : Aug 6 11 13 3 64 0 30 := Z 30 0 3 (V (U p2427)) p2430
lemma p2432 : M 16 11 13 8 59 0 78 1 0 0 59 := I 59 5 3 p2424 (N 1 10 0 59 p2431)
lemma p2433 : M 2 2 1 0 0 0 2 1 0 0 72 := R (by decide)
lemma p2434 : M 1 2 2 0 0 0 0 1 0 0 73 := P (by decide)
lemma p2435 : M 2 2 2 0 0 0 2 1 0 0 73 := I 0 0 0 p2434 (N 1 1 0 73 p30)
lemma p2436 : M 2 2 3 0 0 0 2 1 0 0 72 := K 2 0 0 p2433 p2435
lemma p2437 : M 2 5 3 0 6 0 4 1 0 0 72 := J 0 0 0 p2436 (N 1 0 2 72 p812)
lemma p2438 : M 5 5 3 0 6 0 13 1 0 0 72 := I 6 0 0 p2437 (N 1 2 0 72 (V p814))
lemma p2439 : M 2 2 1 0 0 0 2 1 0 0 75 := R (by decide)
lemma p2440 : M 1 2 2 0 0 0 0 1 0 0 76 := P (by decide)
lemma p2441 : M 2 2 2 0 0 0 2 1 0 0 76 := I 0 0 0 p2440 (N 1 1 0 76 p30)
lemma p2442 : M 2 2 3 0 0 0 2 1 0 0 75 := K 2 0 0 p2439 p2441
lemma p2443 : M 2 5 3 0 6 0 4 1 0 0 75 := J 0 0 0 p2442 (N 1 0 2 75 p812)
lemma p2444 : M 5 5 3 0 6 0 13 1 0 0 75 := I 6 0 0 p2443 (N 1 2 0 75 (V p814))
lemma p2445 : M 5 5 6 0 12 0 13 1 0 0 72 := K 13 0 0 p2438 p2444
lemma p2446 : M 10 5 6 0 12 0 28 1 0 0 72 := I 12 0 0 p2445 (N 1 5 0 72 (U p1554))
lemma p2447 : M 10 11 6 0 33 0 53 1 0 0 72 := J 0 0 0 p2446 (N 1 0 5 72 (U (V p2399)))
lemma p2448 : M 2 2 1 0 0 0 2 1 0 0 78 := R (by decide)
lemma p2449 : M 1 2 2 0 0 0 0 1 0 0 79 := P (by decide)
lemma p2450 : M 2 2 2 0 0 0 2 1 0 0 79 := I 0 0 0 p2449 (N 1 1 0 79 p30)
lemma p2451 : M 2 2 3 0 0 0 2 1 0 0 78 := K 2 0 0 p2448 p2450
lemma p2452 : M 2 5 3 0 6 0 4 1 0 0 78 := J 0 0 0 p2451 (N 1 0 2 78 p812)
lemma p2453 : M 5 5 3 0 6 0 13 1 0 0 78 := I 6 0 0 p2452 (N 1 2 0 78 (V p814))
lemma p2454 : M 1 2 2 0 0 0 0 1 0 0 81 := P (by decide)
lemma p2455 : M 2 2 2 0 0 0 2 1 0 0 81 := I 0 0 0 p2454 (N 1 1 0 81 p30)
lemma p2456 : M 1 2 2 0 0 0 0 1 0 0 83 := P (by decide)
lemma p2457 : M 2 2 2 0 0 0 2 1 0 0 83 := I 0 0 0 p2456 (N 1 1 0 83 p30)
lemma p2458 : M 2 2 4 0 0 0 2 1 0 0 81 := K 2 0 0 p2455 p2457
lemma p2459 : M 2 5 4 0 8 0 4 1 0 0 81 := J 0 0 0 p2458 (N 1 0 2 81 p1126)
lemma p2460 : M 5 5 4 0 8 0 13 1 0 0 81 := I 8 0 0 p2459 (N 1 2 0 81 (V p1151))
lemma p2461 : M 5 5 7 0 14 0 13 1 0 0 78 := K 13 0 0 p2453 p2460
lemma p2462 : M 10 5 7 2 12 3 23 1 0 0 78 := I 12 0 2 p2461 (N 1 5 0 78 (U p1450))
lemma p2463 : M 10 11 7 5 29 0 48 1 0 0 78 := J 0 2 3 p2462 (N 1 0 5 78 (U (V p2422)))
lemma p2464 : M 10 11 13 5 62 0 48 1 0 0 72 := K 48 0 5 p2447 p2463
lemma p2465 : M 16 11 13 8 59 0 78 1 0 0 72 := I 59 5 3 p2464 (N 1 10 0 72 p2431)
lemma p2466 : M 16 11 26 16 118 0 70 1 0 0 59 := K 70 8 8 p2432 p2465
lemma p2467 : Aug 2 11 15 1 77 0 10 := Z 10 1 0 (V (U p769)) p2195
lemma p2468 : Aug 2 11 16 2 77 0 9 := Z 9 1 1 (V (U p769)) p2467
lemma p2469 : Aug 2 11 17 3 77 0 8 := Z 8 1 2 (V (U p769)) p2468
lemma p2470 : Aug 2 11 14 2 66 0 9 := Z 9 1 1 (V (U p769)) p2045
lemma p2471 : Aug 2 11 15 3 66 0 8 := Z 8 1 2 (V (U p769)) p2470
lemma p2472 : Aug 2 11 11 1 55 0 10 := Z 10 1 0 (V (U p769)) (V p2043)
lemma p2473 : Aug 2 11 12 2 55 0 9 := Z 9 1 1 (V (U p769)) p2472
lemma p2474 : Aug 2 11 13 3 55 0 8 := Z 8 1 2 (V (U p769)) p2473
lemma p2475 : Aug 1 2 11 0 8 7 0 := matrix_leaf (by decide)
lemma p2476 : Aug 1 2 10 0 6 7 0 := matrix_leaf (by decide)
lemma p2477 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma p2478 : Aug 2 6 7 4 6 1 2 := Z 2 1 3 (V (U p746)) p2128
lemma p2479 : Aug 2 7 8 5 8 3 0 := Z 0 1 4 (V p186) (V p2478)
lemma p2480 : Aug 2 8 8 6 8 0 2 := Z 2 1 5 (V (U p219)) (V p2479)
lemma p2481 : Aug 2 8 9 6 13 2 0 := Z 0 0 6 (V (U p982)) (V p2480)
lemma p2482 : Aug 2 9 9 6 18 0 2 := Z 2 0 6 (V (U p1990)) (V p2481)
lemma p2483 : Aug 2 9 10 6 24 2 0 := Z 0 0 6 (V (U p2477)) (V p2482)
lemma p2484 : Aug 2 10 10 6 30 0 2 := Z 2 0 6 (V (U p536)) (V p2483)
lemma p2485 : Aug 2 10 11 6 37 2 0 := Z 0 0 6 (V (U p2476)) (V p2484)
lemma p2486 : Aug 2 11 11 6 44 0 2 := Z 2 0 6 (V (U p2475)) (V p2485)
lemma p2487 : Aug 2 11 12 6 51 0 2 := Z 2 0 6 (V (U p2475)) p2486
lemma p2488 : Aug 2 3 6 1 3 5 1 := Z 1 0 1 (V p25) p102
lemma p2489 : Aug 2 3 8 2 4 6 0 := Z 0 1 1 (V p43) p2488
lemma p2490 : Aug 2 3 10 2 5 8 0 := Z 0 0 2 (V p25) p2489
lemma p2491 : Aug 1 3 8 0 6 6 0 := matrix_leaf (by decide)
lemma p2492 : Aug 3 4 4 0 4 2 7 := Z 7 0 0 (V (U p59)) (V (U p59))
lemma p2493 : Aug 3 4 6 2 6 8 0 := Z 0 2 0 (V (U p1711)) (V p2492)
lemma p2494 : Aug 3 6 6 3 9 0 7 := Z 7 1 2 (V (U p819)) (V p2493)
lemma p2495 : Aug 3 6 7 3 14 7 0 := Z 0 0 3 (V (U p1946)) (V p2494)
lemma p2496 : Aug 3 6 8 3 19 7 0 := Z 0 0 3 (V (U p1946)) p2495
lemma p2497 : Aug 3 8 8 4 20 2 6 := Z 6 1 3 (V (U p1004)) (V p2496)
lemma p2498 : Aug 3 8 9 4 26 6 2 := Z 2 0 4 (V (U p2491)) (V p2497)
lemma p2499 : Aug 3 9 10 5 34 2 5 := Z 5 1 4 (V (U p1859)) (V p2498)
lemma p2500 : Aug 3 10 11 7 42 5 0 := Z 0 2 5 (V (U p2490)) (V p2499)
lemma p2501 : Aug 2 5 6 1 6 5 2 := Z 2 0 1 (V p555) (V p103)
lemma p2502 : Aug 2 6 6 1 6 3 5 := Z 5 0 1 (V (U p762)) (V p2501)
lemma p2503 : Aug 2 6 7 1 6 4 5 := Z 5 0 1 (V (U p762)) p2502
lemma p2504 : Aug 2 7 8 2 8 6 3 := Z 3 1 1 (V p186) (V p2503)
lemma p2505 : Aug 2 8 8 2 8 4 6 := Z 6 0 2 (V (U p1632)) (V p2504)
lemma p2506 : Aug 2 8 10 2 10 8 4 := Z 4 0 2 (V p987) (V p2505)
lemma p2507 : Aug 1 8 9 0 32 5 0 := matrix_leaf (by decide)
lemma p2508 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V (U p181)) p359
lemma p2509 : Aug 2 5 6 0 9 6 2 := Z 2 0 0 (V (U p555)) (V p2508)
lemma p2510 : Aug 2 6 6 0 9 3 6 := Z 6 0 0 (V (U p762)) (V p2509)
lemma p2511 : Aug 2 6 7 0 9 4 6 := Z 6 0 0 (V (U p762)) p2510
lemma p2512 : Aug 2 7 8 0 12 8 4 := Z 4 0 0 (V p229) (V p2511)
lemma p2513 : Aug 2 8 8 0 12 5 8 := Z 8 0 0 (V (U p1632)) (V p2512)
lemma p2514 : Aug 1 7 8 0 24 0 4 := matrix_leaf (by decide)
lemma p2515 : Aug 2 5 5 1 10 2 2 := Z 2 0 1 (V (U p917)) (V p93)
lemma p2516 : Aug 2 5 7 2 12 3 1 := Z 1 1 1 (V p120) p2515
lemma p2517 : Aug 3 5 5 4 7 1 1 := Z 1 1 3 (V (U p146)) (V (U p583))
lemma p2518 : Aug 5 5 5 5 1 5 6 := Z 6 1 4 (V (U p2049)) (V (U p2517))
lemma p2519 : Aug 5 5 7 6 8 9 0 := Z 0 1 5 (V (U p1983)) (U (V (U p2518)))
lemma p2520 : Aug 5 7 7 8 12 1 6 := Z 6 2 6 (V (U p2516)) (V (U p2519))
lemma p2521 : Aug 7 7 8 10 2 14 10 := Z 10 2 8 (V (U p1862)) (V (U p2520))
lemma p2522 : Aug 7 8 8 10 2 14 14 := Z 14 0 10 (V (U p2514)) (V p2521)
lemma p2523 : Aug 8 8 9 10 19 22 2 := Z 2 0 10 (V (U p2513)) (V (U p2522))
lemma p2524 : Aug 8 9 9 10 24 2 22 := Z 22 0 10 (V (U p2507)) (V p2523)
lemma p2525 : Aug 8 9 10 10 29 2 22 := Z 22 0 10 (V (U p2507)) p2524
lemma p2526 : Aug 8 10 11 12 37 26 0 := Z 0 2 10 (V (U p2506)) (V p2525)
lemma p2527 : Aug 10 11 11 19 31 0 30 := Z 30 7 12 (V (U p2500)) (V (U p2526))
lemma p2528 : Aug 11 11 12 25 0 32 25 := Z 25 6 19 (V (U p2486)) (V (U p2527))
lemma p2529 : Aug 11 12 13 31 0 27 26 := Z 26 6 25 (V (U p2487)) (V p2528)
lemma p2530 : Aug 11 13 14 34 0 34 24 := Z 24 3 31 (V (U p2474)) (V p2529)
lemma p2531 : Aug 11 14 15 36 0 33 32 := Z 32 2 34 (V (U p2470)) (V p2530)
lemma p2532 : Aug 11 15 16 39 0 40 30 := Z 30 3 36 (V (U p2471)) (V p2531)
lemma p2533 : Aug 11 16 17 41 0 39 38 := Z 38 2 39 (V (U p2468)) (V p2532)
lemma p2534 : Aug 11 17 18 44 0 46 36 := Z 36 3 41 (V (U p2469)) (V p2533)
lemma p2535 : Aug 11 17 20 47 0 54 33 := Z 33 3 44 (V (U p2469)) p2534
lemma p2536 : Aug 11 17 22 50 0 62 30 := Z 30 3 47 (V (U p2469)) p2535
lemma p2537 : Aug 11 17 24 53 0 70 27 := Z 27 3 50 (V (U p2469)) p2536
lemma p2538 : Aug 11 17 26 56 0 78 24 := Z 24 3 53 (V (U p2469)) p2537
lemma p2539 : M 33 11 26 72 62 0 94 1 0 0 59 := I 62 16 56 p2466 (N 1 16 0 59 (U p2538))
lemma p2540 : M 33 11 51 115 155 0 51 1 0 0 34 := K 51 43 72 p2384 p2539
lemma p2541 : Aug 2 4 7 2 7 5 0 := Z 0 1 1 (V (U p86)) p1693
lemma p2542 : Aug 2 4 8 2 10 5 0 := Z 0 0 2 (V (U p57)) p2541
lemma p2543 : Aug 2 4 9 2 13 5 0 := Z 0 0 2 (V (U p57)) p2542
lemma p2544 : Aug 2 4 10 2 16 5 0 := Z 0 0 2 (V (U p57)) p2543
lemma p2545 : Aug 2 4 11 2 19 5 0 := Z 0 0 2 (V (U p57)) p2544
lemma p2546 : Aug 2 4 7 2 0 5 2 := Z 2 0 2 (V (U p13)) p1191
lemma p2547 : Aug 2 4 8 2 0 6 2 := Z 2 0 2 (V (U p13)) p2546
lemma p2548 : Aug 2 4 9 2 0 7 2 := Z 2 0 2 (V (U p13)) p2547
lemma p2549 : Aug 2 4 10 2 0 8 2 := Z 2 0 2 (V (U p13)) p2548
lemma p2550 : Aug 2 4 11 2 0 9 2 := Z 2 0 2 (V (U p13)) p2549
lemma p2551 : Aug 2 4 12 2 0 10 2 := Z 2 0 2 (V (U p13)) p2550
lemma p2552 : Aug 2 4 13 2 0 11 2 := Z 2 0 2 (V (U p13)) p2551
lemma p2553 : Aug 2 4 14 2 0 12 2 := Z 2 0 2 (V (U p13)) p2552
lemma p2554 : Aug 2 4 15 2 0 13 2 := Z 2 0 2 (V (U p13)) p2553
lemma p2555 : Aug 2 4 16 2 0 14 2 := Z 2 0 2 (V (U p13)) p2554
lemma p2556 : Aug 2 4 17 2 0 15 2 := Z 2 0 2 (V (U p13)) p2555
lemma p2557 : Aug 2 4 18 2 0 16 2 := Z 2 0 2 (V (U p13)) p2556
lemma p2558 : Aug 2 6 6 0 12 2 6 := Z 6 0 0 (V (U p745)) (V p2509)
lemma p2559 : Aug 2 6 7 0 15 2 6 := Z 6 0 0 (V (U p745)) p2558
lemma p2560 : Aug 2 7 8 0 20 8 2 := Z 2 0 0 (V (U p256)) (V p2559)
lemma p2561 : Aug 2 8 8 0 24 2 8 := Z 8 0 0 (V (U p218)) (V p2560)
lemma p2562 : Aug 2 8 9 0 31 8 2 := Z 2 0 0 (V (U p1934)) (V p2561)
lemma p2563 : Aug 2 9 9 0 36 2 8 := Z 8 0 0 (V (U p1990)) (V p2562)
lemma p2564 : Aug 2 9 10 0 41 2 8 := Z 8 0 0 (V (U p1990)) p2563
lemma p2565 : Aug 2 9 11 0 46 2 8 := Z 8 0 0 (V (U p1990)) p2564
lemma p2566 : Aug 2 9 12 0 51 2 8 := Z 8 0 0 (V (U p1990)) p2565
lemma p2567 : Aug 2 9 13 0 56 2 8 := Z 8 0 0 (V (U p1990)) p2566
lemma p2568 : Aug 2 9 14 0 61 2 8 := Z 8 0 0 (V (U p1990)) p2567
lemma p2569 : Aug 2 9 15 0 66 2 8 := Z 8 0 0 (V (U p1990)) p2568
lemma p2570 : Aug 2 9 16 0 71 2 8 := Z 8 0 0 (V (U p1990)) p2569
lemma p2571 : Aug 2 9 17 0 76 2 8 := Z 8 0 0 (V (U p1990)) p2570
lemma p2572 : Aug 2 9 18 0 81 2 8 := Z 8 0 0 (V (U p1990)) p2571
lemma p2573 : Aug 4 9 18 0 81 2 17 := X 81 0 0 p2211 p2572
lemma p2574 : Aug 4 11 18 2 97 0 19 := Y 0 2 0 (U p2557) p2573
lemma p2575 : Aug 4 11 25 3 134 0 18 := Z 18 1 2 (V p2027) p2574
lemma p2576 : Aug 4 11 32 4 171 0 17 := Z 17 1 3 (V p2027) p2575
lemma p2577 : Aug 4 11 34 6 176 0 15 := Z 15 2 4 (V (U p2545)) p2576
lemma p2578 : Aug 2 3 7 1 6 2 2 := Z 2 0 1 (V (U p33)) p160
lemma p2579 : Aug 2 3 9 1 6 4 2 := Z 2 0 1 (V (U p33)) p996
lemma p2580 : Aug 3 5 6 4 3 3 3 := Z 3 1 3 (V (U p467)) (V p1495)
lemma p2581 : Aug 3 6 7 5 6 4 2 := Z 2 1 4 (V (U p658)) (V p2580)
lemma p2582 : Aug 3 7 7 5 10 2 4 := Z 4 0 5 (V (U p1945)) (V p2581)
lemma p2583 : Aug 3 7 8 5 14 2 4 := Z 4 0 5 (V (U p1945)) p2582
lemma p2584 : Aug 3 8 9 6 17 6 1 := Z 1 1 5 (V (U p996)) (V p2583)
lemma p2585 : Aug 3 9 9 6 22 1 6 := Z 6 0 6 (V (U p1795)) (V p2584)
lemma p2586 : Aug 3 9 10 6 27 1 6 := Z 6 0 6 (V (U p1795)) p2585
lemma p2587 : Aug 3 10 11 7 32 8 0 := Z 0 1 6 (V (U p614)) (V p2586)
lemma p2588 : Aug 3 11 11 7 38 0 8 := Z 8 0 7 (V (U p664)) (V p2587)
lemma p2589 : Aug 3 11 12 7 44 0 8 := Z 8 0 7 (V (U p664)) p2588
lemma p2590 : Aug 3 11 13 7 50 0 8 := Z 8 0 7 (V (U p664)) p2589
lemma p2591 : Aug 3 11 14 7 56 0 8 := Z 8 0 7 (V (U p664)) p2590
lemma p2592 : Aug 3 11 15 7 62 0 8 := Z 8 0 7 (V (U p664)) p2591
lemma p2593 : Aug 3 11 16 7 68 0 8 := Z 8 0 7 (V (U p664)) p2592
lemma p2594 : Aug 3 11 17 7 74 0 8 := Z 8 0 7 (V (U p664)) p2593
lemma p2595 : Aug 3 11 18 7 80 0 8 := Z 8 0 7 (V (U p664)) p2594
lemma p2596 : Aug 3 11 19 7 86 0 8 := Z 8 0 7 (V (U p664)) p2595
lemma p2597 : Aug 3 11 20 7 92 0 8 := Z 8 0 7 (V (U p664)) p2596
lemma p2598 : Aug 3 11 21 7 98 0 8 := Z 8 0 7 (V (U p664)) p2597
lemma p2599 : Aug 3 11 22 7 104 0 8 := Z 8 0 7 (V (U p664)) p2598
lemma p2600 : Aug 3 11 23 7 110 0 8 := Z 8 0 7 (V (U p664)) p2599
lemma p2601 : Aug 3 11 24 7 116 0 8 := Z 8 0 7 (V (U p664)) p2600
lemma p2602 : Aug 3 11 25 7 122 0 8 := Z 8 0 7 (V (U p664)) p2601
lemma p2603 : Aug 3 11 26 7 128 0 8 := Z 8 0 7 (V (U p664)) p2602
lemma p2604 : Aug 3 11 27 7 134 0 8 := Z 8 0 7 (V (U p664)) p2603
lemma p2605 : Aug 3 11 28 7 140 0 8 := Z 8 0 7 (V (U p664)) p2604
lemma p2606 : Aug 3 11 29 7 146 0 8 := Z 8 0 7 (V (U p664)) p2605
lemma p2607 : Aug 3 11 30 7 152 0 8 := Z 8 0 7 (V (U p664)) p2606
lemma p2608 : Aug 3 11 31 7 158 0 8 := Z 8 0 7 (V (U p664)) p2607
lemma p2609 : Aug 4 11 28 4 148 0 17 := Z 17 1 3 (V (U p2021)) p2575
lemma p2610 : Aug 4 11 31 5 162 0 16 := Z 16 1 4 (V (U p2021)) p2609
lemma p2611 : Aug 2 11 20 0 110 0 11 := Z 11 0 0 (V p2033) p2197
lemma p2612 : Aug 2 11 22 0 121 0 11 := Z 11 0 0 (V p2033) p2611
lemma p2613 : Aug 2 11 24 0 132 0 11 := Z 11 0 0 (V p2033) p2612
lemma p2614 : Aug 2 11 26 0 143 0 11 := Z 11 0 0 (V p2033) p2613
lemma p2615 : Aug 2 11 27 1 143 0 10 := Z 10 1 0 (V (U p769)) p2614
lemma p2616 : Aug 3 6 7 0 2 13 6 := Z 6 0 0 (V (U p674)) (V p1406)
lemma p2617 : Aug 3 6 8 0 2 15 6 := Z 6 0 0 (V (U p674)) p2616
lemma p2618 : Aug 3 6 9 0 2 17 6 := Z 6 0 0 (V (U p674)) p2617
lemma p2619 : Aug 6 6 6 0 1 15 20 := Y 15 0 0 (U p1561) (U p1748)
lemma p2620 : Aug 6 6 8 1 20 25 0 := Z 0 1 0 (V (U p2177)) (V (U p2619))
lemma p2621 : Aug 6 8 9 2 29 0 24 := Z 24 1 1 (V (U p1837)) (V p2620)
lemma p2622 : Aug 6 9 11 2 46 30 0 := Z 0 0 2 (V (U p2618)) (V p2621)
lemma p2623 : Aug 2 6 8 1 0 7 5 := Z 5 0 1 (V (U p762)) p2178
lemma p2624 : Aug 2 6 9 1 0 8 5 := Z 5 0 1 (V (U p762)) p2623
lemma p2625 : Aug 6 9 11 1 47 32 0 := Z 0 1 0 (V (U p2624)) (V p1827)
lemma p2626 : Aug 9 11 12 3 62 0 45 := Z 45 1 2 (V (U p2625)) (V (U p2622))
lemma p2627 : Aug 9 11 18 4 94 0 44 := Z 44 1 3 (V (U p2625)) p2626
lemma p2628 : Aug 9 11 24 6 124 0 42 := Z 42 2 4 (V (U p2622)) p2627
lemma p2629 : Aug 9 11 27 8 137 0 40 := Z 40 2 6 (V (U p1806)) p2628
lemma p2630 : Aug 2 3 10 1 3 7 2 := Z 2 0 1 (V (U p33)) p1842
lemma p2631 : Aug 3 5 5 1 8 3 5 := Z 5 0 1 (V (U p642)) (V p461)
lemma p2632 : Aug 3 6 7 2 14 7 2 := Z 2 1 1 (V (U p742)) (V p1415)
lemma p2633 : Aug 3 7 7 2 18 2 7 := Z 7 0 2 (V (U p1945)) (V p2632)
lemma p2634 : Aug 3 7 8 2 22 2 7 := Z 7 0 2 (V (U p1945)) p2633
lemma p2635 : Aug 3 8 9 3 27 9 1 := Z 1 1 2 (V (U p943)) (V p2634)
lemma p2636 : Aug 3 9 9 3 32 1 9 := Z 9 0 3 (V (U p1795)) (V p2635)
lemma p2637 : Aug 3 9 10 3 37 1 9 := Z 9 0 3 (V (U p1795)) p2636
lemma p2638 : Aug 3 10 11 4 44 11 0 := Z 0 1 3 (V (U p2630)) (V p2637)
lemma p2639 : Aug 3 11 11 4 50 0 11 := Z 11 0 4 (V (U p664)) (V p2638)
lemma p2640 : Aug 3 11 12 4 56 0 11 := Z 11 0 4 (V (U p664)) p2639
lemma p2641 : Aug 3 11 13 4 62 0 11 := Z 11 0 4 (V (U p664)) p2640
lemma p2642 : Aug 3 11 14 4 68 0 11 := Z 11 0 4 (V (U p664)) p2641
lemma p2643 : Aug 3 11 15 4 74 0 11 := Z 11 0 4 (V (U p664)) p2642
lemma p2644 : Aug 3 11 16 4 80 0 11 := Z 11 0 4 (V (U p664)) p2643
lemma p2645 : Aug 3 11 17 4 86 0 11 := Z 11 0 4 (V (U p664)) p2644
lemma p2646 : Aug 3 11 18 4 92 0 11 := Z 11 0 4 (V (U p664)) p2645
lemma p2647 : Aug 2 6 8 4 0 4 2 := Z 2 1 3 (V (U p746)) p1809
lemma p2648 : Aug 2 6 9 4 0 5 2 := Z 2 0 4 (V (U p762)) p2647
lemma p2649 : Aug 2 6 10 4 0 6 2 := Z 2 0 4 (V (U p762)) p2648
lemma p2650 : Aug 2 6 11 4 0 7 2 := Z 2 0 4 (V (U p762)) p2649
lemma p2651 : Aug 2 6 12 4 0 8 2 := Z 2 0 4 (V (U p762)) p2650
lemma p2652 : Aug 2 6 13 4 0 9 2 := Z 2 0 4 (V (U p762)) p2651
lemma p2653 : Aug 2 6 14 4 0 10 2 := Z 2 0 4 (V (U p762)) p2652
lemma p2654 : Aug 2 6 15 4 0 11 2 := Z 2 0 4 (V (U p762)) p2653
lemma p2655 : Aug 2 6 16 4 0 12 2 := Z 2 0 4 (V (U p762)) p2654
lemma p2656 : Aug 2 6 17 4 0 13 2 := Z 2 0 4 (V (U p762)) p2655
lemma p2657 : Aug 2 6 18 4 0 14 2 := Z 2 0 4 (V (U p762)) p2656
lemma p2658 : Aug 1 4 9 0 16 5 0 := matrix_leaf (by decide)
lemma p2659 : Aug 1 4 8 0 4 7 0 := matrix_leaf (by decide)
lemma p2660 : Aug 1 4 8 0 16 4 0 := matrix_leaf (by decide)
lemma p2661 : Aug 1 4 7 0 4 6 0 := matrix_leaf (by decide)
lemma p2662 : Aug 1 4 7 0 16 3 0 := matrix_leaf (by decide)
lemma p2663 : Aug 1 4 6 0 16 2 0 := matrix_leaf (by decide)
lemma p2664 : Aug 4 4 4 0 1 3 12 := Z 12 0 0 (V (U p1718)) (V (U p1720))
lemma p2665 : Aug 4 4 5 0 1 4 12 := Z 12 0 0 (V (U p1718)) p2664
lemma p2666 : Aug 4 5 6 0 4 16 4 := Z 4 0 0 (V (U p1208)) (V p2665)
lemma p2667 : Aug 4 6 6 0 6 4 16 := Z 16 0 0 (V (U p2663)) (V p2666)
lemma p2668 : Aug 4 6 7 0 11 16 4 := Z 4 0 0 (V (U p1715)) (V p2667)
lemma p2669 : Aug 4 7 7 0 14 4 16 := Z 16 0 0 (V (U p2662)) (V p2668)
lemma p2670 : Aug 4 7 8 0 20 16 4 := Z 4 0 0 (V (U p2661)) (V p2669)
lemma p2671 : Aug 4 8 8 0 24 4 16 := Z 16 0 0 (V (U p2660)) (V p2670)
lemma p2672 : Aug 4 8 9 0 31 16 4 := Z 4 0 0 (V (U p2659)) (V p2671)
lemma p2673 : Aug 4 9 9 0 36 4 16 := Z 16 0 0 (V (U p2658)) (V p2672)
lemma p2674 : Aug 4 9 10 0 41 4 16 := Z 16 0 0 (V (U p2658)) p2673
lemma p2675 : Aug 4 9 11 0 46 4 16 := Z 16 0 0 (V (U p2658)) p2674
lemma p2676 : Aug 4 9 12 0 51 4 16 := Z 16 0 0 (V (U p2658)) p2675
lemma p2677 : Aug 4 9 13 0 56 4 16 := Z 16 0 0 (V (U p2658)) p2676
lemma p2678 : Aug 4 9 14 0 61 4 16 := Z 16 0 0 (V (U p2658)) p2677
lemma p2679 : Aug 4 9 15 0 66 4 16 := Z 16 0 0 (V (U p2658)) p2678
lemma p2680 : Aug 4 9 16 0 71 4 16 := Z 16 0 0 (V (U p2658)) p2679
lemma p2681 : Aug 4 9 17 0 76 4 16 := Z 16 0 0 (V (U p2658)) p2680
lemma p2682 : Aug 4 9 18 0 81 4 16 := Z 16 0 0 (V (U p2658)) p2681
lemma p2683 : Aug 6 9 18 0 81 4 25 := X 81 0 0 p2211 p2682
lemma p2684 : Aug 6 11 18 4 95 0 27 := Y 0 4 0 (U p2657) p2683
lemma p2685 : Aug 6 11 21 5 110 0 26 := Z 26 1 4 (V (U p1838)) p2684
lemma p2686 : Aug 2 4 6 0 15 0 3 := Z 3 0 0 (V (U p930)) p699
lemma p2687 : Aug 2 4 8 0 20 0 3 := Z 3 0 0 (V (U p930)) p2686
lemma p2688 : Aug 2 4 10 0 25 0 3 := Z 3 0 0 (V (U p930)) p2687
lemma p2689 : Aug 2 4 12 0 30 0 3 := Z 3 0 0 (V (U p930)) p2688
lemma p2690 : Aug 4 4 8 0 0 12 10 := Z 10 0 0 (V (U p699)) p2022
lemma p2691 : Aug 4 4 10 0 0 15 10 := Z 10 0 0 (V (U p699)) p2690
lemma p2692 : Aug 4 4 11 1 0 15 9 := Z 9 1 0 (V (U p700)) p2691
lemma p2693 : Aug 4 8 9 2 0 11 18 := Z 18 0 2 (V (U p2687)) (V p1122)
lemma p2694 : Aug 4 8 11 2 0 14 18 := Z 18 0 2 (V (U p2687)) p2693
lemma p2695 : Aug 4 11 12 3 0 27 13 := Z 13 1 2 (V p2692) (V p2694)
lemma p2696 : Aug 4 12 13 3 0 16 27 := Z 27 0 3 (V (U p2689)) (V p2695)
lemma p2697 : Aug 4 12 15 3 0 19 27 := Z 27 0 3 (V (U p2689)) p2696
lemma p2698 : Aug 4 12 17 3 0 22 27 := Z 27 0 3 (V (U p2689)) p2697
lemma p2699 : Aug 4 12 19 3 0 25 27 := Z 27 0 3 (V (U p2689)) p2698
lemma p2700 : Aug 4 12 21 3 0 28 27 := Z 27 0 3 (V (U p2689)) p2699
lemma p2701 : Aug 5 7 7 0 28 1 14 := X 28 0 0 p2023 p1129
lemma p2702 : Aug 6 7 7 0 28 1 17 := X 28 0 0 p2023 p2701
lemma p2703 : Aug 7 7 7 0 1 20 28 := Z 28 0 0 (V (U p2023)) (V (U p2702))
lemma p2704 : Aug 7 7 8 0 1 23 28 := Z 28 0 0 (V (U p2023)) p2703
lemma p2705 : Aug 7 7 9 0 1 26 28 := Z 28 0 0 (V (U p2023)) p2704
lemma p2706 : Aug 7 7 10 0 1 29 28 := Z 28 0 0 (V (U p2023)) p2705
lemma p2707 : Aug 7 7 11 0 1 32 28 := Z 28 0 0 (V (U p2023)) p2706
lemma p2708 : Aug 7 7 12 0 1 35 28 := Z 28 0 0 (V (U p2023)) p2707
lemma p2709 : Aug 7 12 14 0 2 56 35 := Z 35 0 0 (V p2708) (V p2708)
lemma p2710 : Aug 7 12 21 0 3 84 35 := Z 35 0 0 (V p2708) p2709
lemma p2711 : Aug 11 12 21 3 0 112 62 := X 0 3 0 p2700 p2710
lemma p2712 : Aug 11 18 21 8 0 107 88 := Y 107 5 3 (U p2685) p2711
lemma p2713 : Aug 11 18 24 12 0 118 84 := Z 84 4 8 (V (U p2646)) p2712
lemma p2714 : Aug 11 18 27 16 0 129 80 := Z 80 4 12 (V (U p2646)) p2713
lemma p2715 : Aug 11 27 27 24 0 120 121 := Z 121 8 16 (V (U p2629)) (V p2714)
lemma p2716 : Aug 11 27 29 25 0 131 119 := Z 119 1 24 (V (U p2615)) (V p2715)
lemma p2717 : Aug 11 27 31 26 0 141 118 := Z 118 1 25 (V (U p2615)) p2716
lemma p2718 : Aug 11 31 31 31 0 134 136 := Z 136 5 26 (V (U p2610)) (V p2717)
lemma p2719 : Aug 11 31 34 38 0 144 127 := Z 127 7 31 (V (U p2608)) (V p2718)
lemma p2720 : Aug 11 34 35 44 0 142 138 := Z 138 6 38 (V (U p2577)) (V p2719)
lemma p2721 : Aug 11 34 39 50 0 157 132 := Z 132 6 44 (V (U p2577)) p2720
lemma p2722 : Aug 11 34 43 56 0 172 126 := Z 126 6 50 (V (U p2577)) p2721
lemma p2723 : Aug 11 34 47 62 0 187 120 := Z 120 6 56 (V (U p2577)) p2722
lemma p2724 : Aug 11 34 51 68 0 202 114 := Z 114 6 62 (V (U p2577)) p2723
lemma p2725 : M 67 11 51 183 87 0 165 1 0 0 34 := I 87 115 68 p2540 (N 1 33 0 34 (U p2724))
lemma p2726 : M 67 11 85 348 94 0 0 1 0 0 0 := K 0 165 183 p2249 p2725
lemma p2727 : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma p2728 : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma p2729 : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 p2727 p2728
lemma p2730 : M 2 3 2 0 0 0 3 0 0 0 0 := J 0 0 0 p2729 (N 0 0 2 0 (U p30))
lemma p2731 : M 2 3 4 0 3 0 3 0 0 0 0 := K 3 0 0 p2730 (N 0 0 0 2 (V p92))
lemma p2732 : M 2 1 2 0 1 0 0 0 2 0 0 := Q (by decide)
lemma p2733 : M 1 2 2 0 1 0 1 0 2 1 0 := P (by decide)
lemma p2734 : M 1 2 2 0 1 0 1 0 3 1 0 := P (by decide)
lemma p2735 : M 2 2 2 0 1 0 2 0 2 1 0 := I 1 0 0 p2733 p2734
lemma p2736 : M 2 3 2 0 2 0 2 0 2 0 0 := J 0 0 0 p2732 p2735
lemma p2737 : M 2 3 4 0 3 2 2 0 2 0 0 := K 2 0 0 p2736 (N 0 2 0 2 (V p25))
lemma p2738 : M 4 3 4 0 3 2 5 0 0 0 0 := I 3 0 0 p2731 p2737
lemma p2739 : M 4 5 4 0 7 2 8 0 0 0 0 := J 2 0 0 p2738 (N 0 0 3 0 (U (V p357)))
lemma p2740 : M 2 2 4 1 0 1 1 0 4 0 0 := K 1 0 1 p74 (N 0 4 0 2 p34)
lemma p2741 : M 2 5 4 2 5 0 2 0 4 0 0 := J 0 1 1 p2740 (N 0 4 2 0 p56)
lemma p2742 : M 3 2 1 0 0 0 3 0 6 0 0 := R (by decide)
lemma p2743 : M 3 2 1 0 0 0 3 0 6 0 1 := R (by decide)
lemma p2744 : M 3 2 2 0 0 0 3 0 6 0 0 := K 3 0 0 p2742 p2743
lemma p2745 : M 3 2 4 0 0 3 3 0 6 0 0 := K 3 0 0 p2744 (N 0 6 0 2 (U (V p92)))
lemma p2746 : M 3 5 4 1 6 2 4 0 6 0 0 := J 2 0 1 p2745 (N 0 6 2 0 (U p117))
lemma p2747 : M 5 5 4 3 4 2 6 0 4 0 0 := I 4 2 1 p2741 p2746
lemma p2748 : M 9 5 4 3 4 4 14 0 0 0 0 := I 4 0 3 p2739 p2747
lemma p2749 : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
lemma p2750 : Aug 4 5 5 2 9 3 5 := Z 5 1 1 (V (U p416)) (V (U p1279))
lemma p2751 : Aug 4 5 6 2 9 8 3 := Z 3 0 2 (V (U p2749)) (V p2750)
lemma p2752 : Aug 4 6 7 3 14 3 7 := Z 7 1 2 (V (U p1272)) (V p2751)
lemma p2753 : Aug 4 6 9 4 19 3 6 := Z 6 1 3 (V (U p1272)) p2752
lemma p2754 : M 9 11 4 7 10 0 33 0 0 0 0 := J 0 3 4 p2748 (N 0 0 5 0 (U (V (U p2753))))
lemma p2755 : Aug 2 5 5 2 5 1 3 := Z 3 1 1 (V (U p545)) (V p1693)
lemma p2756 : Aug 2 5 6 2 5 2 3 := Z 3 0 2 (V (U p544)) p2755
lemma p2757 : Aug 2 6 7 3 7 4 1 := Z 1 1 2 (V p53) (V p2756)
lemma p2758 : Aug 2 7 7 4 7 1 3 := Z 3 1 3 (V (U p2062)) (V p2757)
lemma p2759 : Aug 2 7 8 5 7 1 2 := Z 2 1 4 (V (U p2062)) p2758
lemma p2760 : Aug 2 8 9 6 9 3 0 := Z 0 1 5 (V p175) (V p2759)
lemma p2761 : Aug 2 9 9 7 9 0 2 := Z 2 1 6 (V (U p1995)) (V p2760)
lemma p2762 : Aug 1 9 9 0 36 0 5 := matrix_leaf (by decide)
lemma p2763 : Aug 2 6 6 4 3 1 2 := Z 2 1 3 (V (U p746)) (V p1593)
lemma p2764 : Aug 2 6 7 5 3 1 1 := Z 1 1 4 (V (U p746)) p2763
lemma p2765 : Aug 2 7 7 5 7 1 1 := Z 1 0 5 (V (U p179)) (V p2764)
lemma p2766 : Aug 2 7 8 5 11 1 1 := Z 1 0 5 (V (U p179)) p2765
lemma p2767 : Aug 2 8 8 5 16 1 1 := Z 1 0 5 (V (U p982)) (V p2766)
lemma p2768 : Aug 2 8 9 5 21 1 1 := Z 1 0 5 (V (U p982)) p2767
lemma p2769 : Aug 2 4 6 0 6 6 2 := Z 2 0 0 (V p112) (V p359)
lemma p2770 : Aug 2 4 7 0 9 6 2 := Z 2 0 0 (V (U p57)) p2769
lemma p2771 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U p116)) p1525
lemma p2772 : Aug 3 5 5 0 15 3 3 := Z 3 0 0 (V (U p579)) (V p2771)
lemma p2773 : Aug 4 5 5 0 15 3 5 := X 15 0 0 p909 p2772
lemma p2774 : Aug 4 5 7 1 18 8 2 := Z 2 1 0 (V (U p1357)) (V p2773)
lemma p2775 : Aug 4 7 7 1 24 4 8 := Z 8 0 1 (V (U p2770)) (V p2774)
lemma p2776 : Aug 7 7 8 2 8 16 23 := Z 23 1 1 (V (U p2775)) (V (U p2775))
lemma p2777 : Aug 7 8 9 4 22 26 6 := Z 6 2 2 (V (U p2504)) (V (U p2776))
lemma p2778 : Aug 8 9 9 9 27 7 17 := Z 17 5 4 (V (U p2768)) (V (U p2777))
lemma p2779 : Aug 9 9 9 9 7 22 27 := Z 27 0 9 (V (U p2762)) (V (U p2778))
lemma p2780 : Aug 9 9 11 16 24 27 0 := Z 0 7 9 (U (V (U p2761))) (V (U p2779))
lemma p2781 : M 9 11 13 23 37 0 17 0 0 0 0 := K 17 7 16 p2754 (N 0 0 0 4 (V (U p2780)))
lemma p2782 : M 2 2 1 0 0 0 2 0 9 0 0 := R (by decide)
lemma p2783 : M 2 2 1 0 0 0 2 0 9 0 1 := R (by decide)
lemma p2784 : M 2 2 2 0 0 0 2 0 9 0 0 := K 2 0 0 p2782 p2783
lemma p2785 : M 2 2 1 0 0 0 2 0 11 0 0 := R (by decide)
lemma p2786 : M 2 2 1 0 0 0 2 0 11 0 1 := R (by decide)
lemma p2787 : M 2 2 2 0 0 0 2 0 11 0 0 := K 2 0 0 p2785 p2786
lemma p2788 : M 4 2 2 0 0 0 4 0 9 0 0 := I 0 0 0 p2784 p2787
lemma p2789 : M 4 2 5 0 3 0 4 0 9 0 0 := K 4 0 0 p2788 (N 0 9 0 2 (U (V p1150)))
lemma p2790 : M 4 5 5 0 8 0 12 0 9 0 0 := J 0 0 0 p2789 (N 0 9 2 0 (U p1388))
lemma p2791 : M 2 2 1 0 0 0 2 0 13 0 0 := R (by decide)
lemma p2792 : M 2 2 1 0 0 0 2 0 13 0 1 := R (by decide)
lemma p2793 : M 2 2 2 0 0 0 2 0 13 0 0 := K 2 0 0 p2791 p2792
lemma p2794 : M 2 2 5 0 3 0 2 0 13 0 0 := K 2 0 0 p2793 (N 0 13 0 2 (U p113))
lemma p2795 : Aug 2 3 5 0 5 0 4 := Z 4 0 0 (V (U p821)) p460
lemma p2796 : M 2 5 5 0 8 0 6 0 13 0 0 := J 0 0 0 p2794 (N 0 13 2 0 p2795)
lemma p2797 : M 3 2 1 0 0 0 3 0 15 0 0 := R (by decide)
lemma p2798 : M 3 2 1 0 0 0 3 0 15 0 1 := R (by decide)
lemma p2799 : M 3 2 2 0 0 0 3 0 15 0 0 := K 3 0 0 p2797 p2798
lemma p2800 : M 3 2 5 0 3 0 3 0 15 0 0 := K 3 0 0 p2799 (N 0 15 0 2 (U p171))
lemma p2801 : M 3 5 5 0 8 0 9 0 15 0 0 := J 0 0 0 p2800 (N 0 15 2 0 (U p1163))
lemma p2802 : M 5 5 5 0 8 0 15 0 13 0 0 := I 8 0 0 p2796 p2801
lemma p2803 : M 9 5 5 0 8 0 27 0 9 0 0 := I 8 0 0 p2790 p2802
lemma p2804 : Aug 1 5 6 0 15 3 0 := matrix_leaf (by decide)
lemma p2805 : Aug 1 5 5 0 0 0 5 := matrix_leaf (by decide)
lemma p2806 : Aug 5 5 6 0 15 15 0 := Z 0 0 0 (U (V (U p2805))) (V (U p1553))
lemma p2807 : Aug 5 6 6 0 18 0 15 := Z 15 0 0 (V (U p2804)) (V p2806)
lemma p2808 : Aug 5 6 7 0 21 0 15 := Z 15 0 0 (V (U p2804)) p2807
lemma p2809 : Aug 5 6 9 0 27 0 15 := Z 15 0 0 (V (U p2804)) p1391
lemma p2810 : M 9 11 5 0 23 0 54 0 9 0 0 := J 0 0 0 p2803 (N 0 9 5 0 (U (V (U p2809))))
lemma p2811 : Aug 2 8 8 3 0 5 5 := Z 5 0 3 (V (U p1632)) (V p1811)
lemma p2812 : Aug 2 8 9 3 0 6 5 := Z 5 0 3 (V (U p1632)) p2811
lemma p2813 : Aug 3 3 7 0 1 6 6 := Z 6 0 0 (V (U p89)) p1756
lemma p2814 : Aug 3 3 8 0 1 7 6 := Z 6 0 0 (V (U p89)) p2813
lemma p2815 : Aug 3 6 7 0 19 1 9 := Z 9 0 0 (V (U p1799)) p1293
lemma p2816 : Aug 3 6 8 0 22 1 9 := Z 9 0 0 (V (U p1799)) p2815
lemma p2817 : Aug 3 8 9 0 29 15 1 := Z 1 0 0 (V (U p2814)) (V p2816)
lemma p2818 : Aug 4 6 6 0 21 1 9 := X 21 0 0 p1559 p2354
lemma p2819 : Aug 6 6 6 0 1 14 21 := Z 21 0 0 (V (U p1559)) (V (U p2818))
lemma p2820 : Aug 6 6 8 0 2 18 21 := Z 21 0 0 (V (U p2354)) p2819
lemma p2821 : Aug 6 8 9 0 29 30 2 := Z 2 0 0 (V (U p1891)) (V (U p2820))
lemma p2822 : Aug 8 9 9 0 45 3 29 := Z 29 0 0 (V (U p2817)) (V (U p2821))
lemma p2823 : Aug 8 9 11 3 51 34 0 := Z 0 3 0 (V (U p2812)) (V p2822)
lemma p2824 : M 9 11 13 3 57 0 51 0 9 0 0 := K 51 0 3 p2810 (N 0 9 0 5 (V (U p2823)))
lemma p2825 : M 18 11 13 26 34 0 68 0 0 0 0 := I 34 23 3 p2781 p2824
lemma p2826 : Aug 2 9 12 6 0 6 3 := Z 3 1 5 (V (U p1995)) p2199
lemma p2827 : Aug 2 9 13 6 0 7 3 := Z 3 0 6 (V (U p1807)) p2826
lemma p2828 : Aug 2 9 14 6 0 8 3 := Z 3 0 6 (V (U p1807)) p2827
lemma p2829 : Aug 2 9 15 6 0 9 3 := Z 3 0 6 (V (U p1807)) p2828
lemma p2830 : Aug 2 9 16 6 0 10 3 := Z 3 0 6 (V (U p1807)) p2829
lemma p2831 : Aug 2 9 17 6 0 11 3 := Z 3 0 6 (V (U p1807)) p2830
lemma p2832 : Aug 2 9 18 6 0 12 3 := Z 3 0 6 (V (U p1807)) p2831
lemma p2833 : Aug 3 3 7 0 1 13 3 := Z 3 0 0 (V (U p41)) p1405
lemma p2834 : Aug 3 3 8 0 1 15 3 := Z 3 0 0 (V (U p41)) p2833
lemma p2835 : Aug 3 3 9 0 1 17 3 := Z 3 0 0 (V (U p41)) p2834
lemma p2836 : Aug 3 9 9 0 3 9 17 := Z 17 0 0 (V p2835) (V p2618)
lemma p2837 : Aug 3 9 12 0 4 12 17 := Z 17 0 0 (V p2835) p2836
lemma p2838 : Aug 3 9 15 0 5 15 17 := Z 17 0 0 (V p2835) p2837
lemma p2839 : Aug 3 9 18 0 6 18 17 := Z 17 0 0 (V p2835) p2838
lemma p2840 : Aug 2 6 8 0 18 2 6 := Z 6 0 0 (V (U p745)) p2559
lemma p2841 : Aug 2 6 9 0 21 2 6 := Z 6 0 0 (V (U p745)) p2840
lemma p2842 : Aug 4 6 9 0 21 1 14 := Z 14 0 0 (V (U p1558)) p1253
lemma p2843 : Aug 6 7 8 0 2 28 16 := Z 16 0 0 (V (U p1253)) (V (U p1253))
lemma p2844 : Aug 6 8 9 0 2 21 28 := Z 28 0 0 (V (U p1560)) (V p2843)
lemma p2845 : Aug 6 9 12 0 3 42 21 := Z 21 0 0 (V (U p2842)) (V p2844)
lemma p2846 : Aug 6 9 16 0 4 56 21 := Z 21 0 0 (V (U p2842)) p2845
lemma p2847 : Aug 6 9 18 0 6 62 21 := Z 21 0 0 (V (U p2841)) p2846
lemma p2848 : Aug 9 9 18 0 6 80 38 := X 6 0 0 p2839 p2847
lemma p2849 : Aug 9 11 18 6 92 0 41 := Y 0 6 0 (U p2832) (U p2848)
lemma p2850 : Aug 11 18 18 12 0 82 86 := Z 86 6 6 (V (U p2849)) (V (U p2849))
lemma p2851 : M 18 11 31 38 120 0 56 0 0 0 0 := K 56 26 12 p2825 (N 0 0 0 13 (U (V p2850)))
lemma p2852 : Aug 1 3 9 1 16 0 0 := matrix_leaf (by decide)
lemma p2853 : Aug 1 3 8 0 8 0 2 := matrix_leaf (by decide)
lemma p2854 : Aug 1 3 8 1 14 0 0 := matrix_leaf (by decide)
lemma p2855 : Aug 1 3 7 0 7 0 2 := matrix_leaf (by decide)
lemma p2856 : Aug 1 3 7 1 12 0 0 := matrix_leaf (by decide)
lemma p2857 : Aug 3 7 7 1 2 6 12 := Z 12 1 0 (V (U p2856)) (V p2616)
lemma p2858 : Aug 3 7 8 1 2 14 6 := Z 6 0 1 (V (U p2855)) (V p2857)
lemma p2859 : Aug 3 8 8 2 2 6 13 := Z 13 1 1 (V (U p2854)) (V p2858)
lemma p2860 : Aug 3 8 9 2 2 15 6 := Z 6 0 2 (V (U p2853)) (V p2859)
lemma p2861 : Aug 3 9 9 3 2 6 14 := Z 14 1 2 (V (U p2852)) (V p2860)
lemma p2862 : Aug 3 3 8 1 9 11 0 := Z 0 1 0 (V (U p36)) p851
lemma p2863 : Aug 3 8 9 2 36 0 8 := Z 8 1 1 (V (U p2862)) (V p1837)
lemma p2864 : Aug 6 6 9 0 3 30 14 := Z 14 0 0 (V (U p1801)) (V p2819)
lemma p2865 : Aug 6 8 9 0 38 3 20 := Y 3 0 0 (U p1755) (U p2864)
lemma p2866 : Aug 8 9 9 2 3 28 36 := Z 36 2 0 (V (U p2863)) (V (U p2865))
lemma p2867 : Aug 9 9 11 5 42 42 0 := Z 0 3 2 (U (V (U p2861))) (V (U p2866))
lemma p2868 : Aug 9 11 18 9 86 0 38 := Z 38 4 5 (V (U p1829)) (V p2867)
lemma p2869 : Aug 11 18 18 18 0 76 77 := Z 77 9 9 (V (U p2868)) (V (U p2868))
lemma p2870 : M 18 11 49 56 197 0 38 0 0 0 0 := K 38 38 18 p2851 (N 0 0 0 31 (U (V p2869)))
lemma p2871 : Aug 9 11 18 10 84 0 37 := Z 37 5 5 (V p2867) (V p2867)
lemma p2872 : Aug 9 11 12 4 60 0 44 := Z 44 2 2 (V (U p2622)) (V (U p2622))
lemma p2873 : Aug 9 11 15 6 73 0 42 := Z 42 2 4 (V (U p1806)) p2872
lemma p2874 : Aug 9 11 18 8 86 0 40 := Z 40 2 6 (V (U p1806)) p2873
lemma p2875 : Aug 11 18 18 20 0 74 74 := Z 74 10 10 (V (U p2871)) (V (U p2871))
lemma p2876 : Aug 11 18 27 28 0 114 66 := Z 66 8 20 (V (U p2874)) p2875
lemma p2877 : Aug 11 18 36 38 0 151 56 := Z 56 10 28 (V (U p2871)) p2876
lemma p2878 : M 18 11 85 94 348 0 0 0 0 0 0 := K 0 56 38 p2870 (N 0 0 0 49 (U p2877))
lemma p2879 : Aug 11 85 85 444 0 0 0 := (U (combine (by decide) p2726 p2878))
lemma p2880 : Aug 2 4 9 1 0 8 3 := Z 3 0 1 p488 p1218
lemma p2881 : Aug 2 5 9 2 0 7 3 := Z 3 1 1 (V p1218) p2175
lemma p2882 : Aug 2 9 9 3 0 6 6 := Z 6 1 2 (V p2880) (V p2881)
lemma p2883 : Aug 3 5 9 0 22 12 1 := Z 1 0 0 (V (U p1452)) p1453
lemma p2884 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U p1541)) (V (U p1541))
lemma p2885 : Aug 4 6 9 0 27 18 0 := Z 0 0 0 (V (U p2884)) (V p1299)
lemma p2886 : Aug 2 4 6 0 12 0 4 := Z 4 0 0 (V p149) (V p149)
lemma p2887 : Aug 9 9 9 0 3 39 39 := Z 39 0 0 (V (U p1805)) (V (U p1827))
lemma p2888 : Aug 9 9 11 3 45 45 0 := Z 0 3 0 (V (U p2882)) (V (U p2887))
lemma p2889 : Aug 9 11 18 6 90 0 42 := Z 42 3 3 (V p2888) (V p2888)
lemma p2890 : Aug 11 18 18 12 0 84 84 := Z 84 6 6 (V (U p2889)) (V (U p2889))
lemma p2891 : Aug 11 18 36 24 0 168 72 := Z 72 12 12 p2890 p2890
lemma p2892 : Aug 11 36 36 48 0 144 144 := Z 144 24 24 (V p2891) (V p2891)
lemma p2893 : Aug 11 36 72 96 0 288 96 := Z 96 48 48 p2892 p2892
lemma p2894 : Aug 11 72 72 192 0 192 192 := Z 192 96 96 (V p2893) (V p2893)
lemma p2895 : Aug 11 72 144 384 0 384 0 := Z 0 192 192 p2894 p2894
lemma p2896 : Aug 11 144 144 768 0 0 0 := Z 0 384 384 (V p2895) (V p2895)
lemma p2897 : Aug 5 6 6 0 0 15 15 := Z 15 0 0 (V (U p1335)) (V (U p1299))
lemma p2898 : Aug 3 6 6 0 18 0 9 := Z 9 0 0 (V p1292) (V p1292)
lemma p2899 : Aug 6 6 6 0 0 18 18 := Z 18 0 0 (V (U p2898)) (V (U p2898))
lemma p2900 : Aug 6 6 11 0 33 33 0 := Z 0 0 0 (V (U p2897)) (V (U p2899))
lemma p2901 : Aug 6 11 12 0 66 0 33 := Z 33 0 0 (V p2900) (V p2900)
lemma p2902 : Aug 2 3 6 0 0 6 3 := Z 3 0 0 p171 p171
lemma p2903 : Aug 2 4 6 1 0 5 3 := Z 3 0 1 (V p1150) (V p942)
lemma p2904 : Aug 7 11 12 2 64 0 35 := Z 35 1 1 (V (U p2340)) (V (U p2340))
lemma p2905 : Aug 11 12 13 2 0 68 64 := Z 64 0 2 (V (U p2901)) (V (U p2904))
lemma p2906 : Aug 8 11 12 0 66 0 44 := Z 44 0 0 (V (U p1303)) (V (U p1303))
lemma p2907 : Aug 11 12 14 0 0 77 66 := Z 66 0 0 (V (U p2901)) (V (U p2906))
lemma p2908 : Aug 11 12 27 2 0 145 64 := Z 64 2 0 p2905 p2907
lemma p2909 : Aug 11 12 15 2 0 79 64 := Z 64 2 0 (V (U p2904)) (V (U p2906))
lemma p2910 : Aug 6 11 15 1 80 0 32 := Z 32 1 0 (V p2340) (V p1303)
lemma p2911 : Aug 2 4 6 0 0 6 4 := Z 4 0 0 (V p1150) (V p1150)
lemma p2912 : Aug 9 11 15 4 77 0 44 := Z 44 1 3 (V (U p2625)) (V p2888)
lemma p2913 : Aug 11 15 15 5 0 76 76 := Z 76 1 4 (V (U p2910)) (V (U p2912))
lemma p2914 : Aug 11 15 27 7 0 140 74 := Z 74 2 5 (V p2909) p2913
lemma p2915 : Aug 11 27 27 9 0 138 138 := Z 138 2 7 (V p2908) (V p2914)
lemma p2916 : Aug 11 27 54 18 0 276 129 := Z 129 9 9 p2915 p2915
lemma p2917 : Aug 11 54 54 36 0 258 258 := Z 258 18 18 (V p2916) (V p2916)
lemma p2918 : Aug 11 54 108 72 0 516 222 := Z 222 36 36 p2917 p2917
lemma p2919 : Aug 11 108 108 144 0 444 444 := Z 444 72 72 (V p2918) (V p2918)
lemma p2920 : Aug 11 108 216 288 0 888 300 := Z 300 144 144 p2919 p2919
lemma p2921 : Aug 3 4 6 0 0 6 8 := Z 8 0 0 (V p926) (V p926)
lemma p2922 : Aug 3 5 6 0 2 6 9 := Z 9 0 0 (V p1452) (V p1452)
lemma p2923 : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V p387) (V p387)
lemma p2924 : Aug 5 6 10 0 0 25 15 := Z 15 0 0 (V (U p1299)) p2897
lemma p2925 : Aug 6 6 10 0 0 30 18 := Z 18 0 0 (V (U p2807)) (V (U p2807))
lemma p2926 : Aug 6 10 11 0 55 33 0 := Z 0 0 0 (V (U p2924)) (V (U p2925))
lemma p2927 : Aug 6 11 18 0 99 0 33 := Z 33 0 0 (V p1303) (V p2926)
lemma p2928 : Aug 2 6 18 2 0 16 4 := Z 4 1 1 p2624 p2624
lemma p2929 : Aug 2 4 8 0 16 0 4 := Z 4 0 0 p470 p470
lemma p2930 : Aug 2 4 9 0 18 9 0 := Z 0 0 0 (V p470) p865
lemma p2931 : Aug 2 4 9 0 20 8 0 := Z 0 0 0 (V p470) p1135
lemma p2932 : Aug 2 5 9 0 16 8 2 := Z 2 0 0 (V p2508) (V p1447)
lemma p2933 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V p415) (V p149)
lemma p2934 : Aug 2 5 9 0 25 8 0 := Z 0 0 0 (V p2933) (V p916)
lemma p2935 : Aug 2 9 9 0 45 0 8 := Z 8 0 0 (V p2931) (V p2934)
lemma p2936 : Aug 6 9 18 0 81 2 26 := X 81 0 0 p2211 p2573
lemma p2937 : Aug 6 11 18 2 97 0 30 := Y 0 2 0 (U p2928) p2936
lemma p2938 : Aug 11 12 18 2 0 97 63 := Y 97 0 2 (U p2927) (U p2937)
lemma p2939 : Aug 11 12 27 5 0 142 60 := Z 60 3 2 (V (U p2626)) p2938
lemma p2940 : Aug 5 8 8 0 0 20 20 := Z 20 0 0 (V (U p1133)) (V (U p1133))
lemma p2941 : Aug 6 8 8 0 0 24 24 := Z 24 0 0 (V (U p1140)) (V (U p1140))
lemma p2942 : Aug 8 8 11 0 44 44 0 := Z 0 0 0 (V (U p2940)) (V (U p2941))
lemma p2943 : Aug 5 8 10 0 0 25 20 := Z 20 0 0 (V (U p1133)) (V p1300)
lemma p2944 : Aug 6 8 10 0 0 30 24 := Z 24 0 0 (V (U p1391)) (V (U p1391))
lemma p2945 : Aug 8 10 11 0 55 44 0 := Z 0 0 0 (V (U p2943)) (V (U p2944))
lemma p2946 : Aug 8 11 18 0 99 0 44 := Z 44 0 0 (V p2942) (V p2945)
lemma p2947 : Aug 2 4 5 0 0 5 4 := Z 4 0 0 (V p287) (V p1150)
lemma p2948 : Aug 2 5 5 0 0 5 5 := Z 5 0 0 (V p780) (V p1094)
lemma p2949 : Aug 2 5 9 0 0 9 5 := Z 5 0 0 (V p2947) p2948
lemma p2950 : Aug 2 5 9 1 0 8 4 := Z 4 0 1 (V p2947) p2175
lemma p2951 : Aug 2 9 10 1 0 9 8 := Z 8 0 1 (V p2949) (V p2950)
lemma p2952 : Aug 2 10 18 2 0 16 8 := Z 8 1 1 (V p2951) (V p2951)
lemma p2953 : Aug 4 4 8 0 0 16 8 := Z 8 0 0 p489 p489
lemma p2954 : Aug 4 8 9 0 36 18 0 := Z 0 0 0 (V (U p2953)) (V p1133)
lemma p2955 : Aug 4 4 9 0 18 18 0 := Z 0 0 0 (V (U p489)) p1132
lemma p2956 : Aug 4 9 10 0 45 0 18 := Z 18 0 0 (V p2955) (V p2885)
lemma p2957 : Aug 4 9 18 0 81 0 18 := Z 18 0 0 (V p2954) p2956
lemma p2958 : Aug 9 10 18 0 2 81 44 := Y 81 0 0 (U p2957) (U p2936)
lemma p2959 : Aug 10 11 18 2 97 0 52 := Y 0 2 0 (U p2952) (U p2958)
lemma p2960 : Aug 11 18 18 2 0 96 97 := Z 97 0 2 (V (U p2946)) (V (U p2959))
lemma p2961 : Aug 11 18 27 6 0 141 92 := Z 92 4 2 (V (U p2627)) (V p2960)
lemma p2962 : Aug 11 27 30 11 0 152 136 := Z 136 5 6 (V p2939) (V p2961)
lemma p2963 : Aug 11 30 54 22 0 272 141 := Z 141 11 11 (V p2962) (V p2962)
lemma p2964 : Aug 11 54 57 40 0 270 254 := Z 254 18 22 (V p2916) (V p2963)
lemma p2965 : Aug 11 57 108 80 0 508 230 := Z 230 40 40 (V p2964) (V p2964)
lemma p2966 : Aug 11 108 111 152 0 452 436 := Z 436 72 80 (V p2918) (V p2965)
lemma p2967 : Aug 11 111 216 304 0 872 300 := Z 300 152 152 (V p2966) (V p2966)
lemma p2968 : Aug 11 216 219 592 0 600 584 := Z 584 288 304 (V p2920) (V p2967)
lemma p2969 : Aug 11 27 30 8 0 156 139 := Z 139 2 6 (V p2908) (V p2961)
lemma p2970 : Aug 11 30 54 16 0 278 148 := Z 148 8 8 (V p2969) (V p2969)
lemma p2971 : Aug 11 54 57 34 0 277 260 := Z 260 18 16 (V p2916) (V p2970)
lemma p2972 : Aug 11 57 108 68 0 520 243 := Z 243 34 34 (V p2971) (V p2971)
lemma p2973 : Aug 11 108 111 140 0 465 448 := Z 448 72 68 (V p2918) (V p2972)
lemma p2974 : Aug 11 111 216 280 0 896 325 := Z 325 140 140 (V p2973) (V p2973)
lemma p2975 : Aug 11 216 222 584 0 625 592 := Z 592 280 304 (V p2974) (V p2967)
lemma p2976 : Aug 11 216 441 1176 0 1225 0 := Z 0 592 584 p2968 p2975
lemma p2977 : Aug 11 108 114 148 0 473 440 := Z 440 68 80 (V p2972) (V p2965)
lemma p2978 : Aug 11 114 216 296 0 880 325 := Z 325 148 148 (V p2977) (V p2977)
lemma p2979 : Aug 11 216 225 600 0 625 576 := Z 576 304 296 (V p2967) (V p2978)
lemma p2980 : Aug 11 108 225 300 0 925 288 := Z 288 152 148 p2966 p2977
lemma p2981 : Aug 11 54 60 38 0 289 256 := Z 256 16 22 (V p2970) (V p2963)
lemma p2982 : Aug 11 60 108 76 0 512 251 := Z 251 38 38 (V p2981) (V p2981)
lemma p2983 : Aug 11 108 117 156 0 481 432 := Z 432 80 76 (V p2965) (V p2982)
lemma p2984 : Aug 11 54 117 78 0 559 216 := Z 216 40 38 p2964 p2981
lemma p2985 : Aug 6 11 13 1 69 0 32 := Z 32 0 1 (V p2900) (V p2340)
lemma p2986 : Aug 11 13 18 3 0 96 67 := Z 67 1 2 (V (U p2985)) (V p2905)
lemma p2987 : Aug 8 11 14 0 77 0 44 := Z 44 0 0 (V (U p1303)) (V p2942)
lemma p2988 : Aug 10 11 14 0 77 0 55 := Z 55 0 0 (V (U p2926)) (V (U p2945))
lemma p2989 : Aug 11 14 18 0 0 99 77 := Z 77 0 0 (V (U p2987)) (V (U p2988))
lemma p2990 : Aug 11 18 27 3 0 144 96 := Z 96 3 0 (V p2986) (V p2989)
lemma p2991 : Aug 11 27 33 10 0 170 137 := Z 137 7 3 (V p2914) (V p2990)
lemma p2992 : Aug 11 33 54 20 0 274 160 := Z 160 10 10 (V p2991) (V p2991)
lemma p2993 : Aug 11 54 63 42 0 301 252 := Z 252 22 20 (V p2963) (V p2992)
lemma p2994 : Aug 11 27 63 21 0 322 126 := Z 126 11 10 p2962 p2991
lemma p2995 : Aug 11 27 36 12 0 184 135 := Z 135 6 6 (V p2961) (V p2961)
lemma p2996 : Aug 5 8 18 0 0 45 20 := Z 20 0 0 p2940 p2943
lemma p2997 : Aug 5 6 8 1 1 19 13 := Y 19 0 1 (U p1134) (U p1137)
lemma p2998 : Aug 5 8 10 1 1 23 19 := Z 19 0 1 (V (U p1133)) (V p2997)
lemma p2999 : Aug 4 5 10 0 25 0 10 := Z 10 0 0 (V p1132) p1299
lemma p3000 : Aug 5 10 10 0 2 24 25 := Z 25 0 0 (V (U p2999)) (V p1659)
lemma p3001 : Aug 5 10 18 1 3 44 23 := Z 23 1 0 (V p2998) (V p3000)
lemma p3002 : Aug 5 18 18 1 3 43 44 := Z 44 0 1 (V p2996) (V p3001)
lemma p3003 : Aug 4 6 9 0 27 0 12 := Z 12 0 0 (V p1139) (V p1390)
lemma p3004 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U p55)) p812
lemma p3005 : Aug 3 5 5 0 0 5 10 := Z 10 0 0 (V (U p3004)) (V p1164)
lemma p3006 : Aug 6 9 9 0 0 27 27 := Z 27 0 0 (V (U p3003)) (V (U p2809))
lemma p3007 : Aug 6 9 18 0 0 54 27 := Z 27 0 0 p3006 p3006
lemma p3008 : Aug 5 6 8 2 22 0 12 := Z 12 1 1 (V (U p1220)) (V (U p1220))
lemma p3009 : Aug 6 8 9 2 0 24 22 := Z 22 0 2 (V (U p1140)) (V (U p3008))
lemma p3010 : Aug 4 6 9 1 25 0 11 := Z 11 0 1 (V p1139) (V p1220)
lemma p3011 : Aug 6 6 9 0 1 26 18 := Z 18 0 0 (V (U p1301)) (V (U p1528))
lemma p3012 : Aug 6 9 10 1 1 29 25 := Z 25 1 0 (V (U p3010)) (V p3011)
lemma p3013 : Aug 6 9 18 3 1 51 23 := Z 23 2 1 (V p3009) p3012
lemma p3014 : Aug 6 18 18 3 1 50 51 := Z 51 0 3 (V p3007) (V p3013)
lemma p3015 : Aug 11 18 18 4 0 94 94 := X 0 1 3 p3002 (V p3014)
lemma p3016 : Aug 11 18 36 8 0 188 90 := Z 90 4 4 p3015 p3015
lemma p3017 : Aug 11 36 36 16 0 180 180 := Z 180 8 8 (V p3016) (V p3016)
lemma p3018 : Aug 11 36 63 28 0 315 168 := Z 168 12 16 (V p2995) p3017
lemma p3019 : Aug 11 63 63 49 0 294 294 := Z 294 21 28 (V p2994) (V p3018)
lemma p3020 : Aug 11 63 117 91 0 546 252 := Z 252 42 49 (V p2993) p3019
lemma p3021 : Aug 11 117 117 169 0 468 468 := Z 468 78 91 (V p2984) (V p3020)
lemma p3022 : Aug 11 117 225 325 0 900 312 := Z 312 156 169 (V p2983) p3021
lemma p3023 : Aug 11 225 225 625 0 600 600 := Z 600 300 325 (V p2980) (V p3022)
lemma p3024 : Aug 11 225 441 1225 0 1176 0 := Z 0 600 625 (V p2979) p3023
lemma p3025 : Aug 11 441 441 2401 0 0 0 := Z 0 1176 1225 (V p2976) (V p3024)
lemma p3026 : Aug 1 2 12 0 10 7 0 := matrix_leaf (by decide)
lemma p3027 : Aug 2 2 12 1 8 9 0 := Z 0 0 1 p608 p610
lemma p3028 : Aug 2 3 12 1 15 9 0 := Y 9 0 1 (U p3026) p3027
lemma p3029 : Aug 2 2 12 2 2 8 0 := Z 0 1 1 p781 p781
lemma p3030 : Aug 2 3 12 2 9 8 0 := Y 8 0 2 (U p3026) p3029
lemma p3031 : Aug 2 6 12 3 24 7 0 := Y 7 1 2 p3028 p3030
lemma p3032 : Aug 1 2 12 0 7 9 0 := matrix_leaf (by decide)
lemma p3033 : Aug 2 2 12 2 5 5 0 := Z 0 1 1 (U p53) p53
lemma p3034 : Aug 2 3 12 2 14 5 0 := Y 5 0 2 (U p3032) p3033
lemma p3035 : Aug 2 3 6 1 5 2 2 := Z 2 0 1 p138 p566
lemma p3036 : Aug 2 3 12 3 8 4 0 := Z 0 1 2 p3035 p161
lemma p3037 : Aug 2 6 12 5 22 2 0 := Y 2 2 3 p3034 p3036
lemma p3038 : Aug 4 6 12 8 19 9 0 := X 19 3 5 p3031 p3037
lemma p3039 : Aug 2 2 12 1 7 10 0 := Z 0 0 1 p608 p747
lemma p3040 : Aug 2 4 12 2 14 9 0 := Y 9 1 1 p3039 p3039
lemma p3041 : Aug 2 6 12 3 21 8 0 := Y 8 1 2 p3039 p3040
lemma p3042 : Aug 2 6 12 6 18 0 0 := Y 0 3 3 p162 p162
lemma p3043 : Aug 4 6 12 9 15 8 0 := X 15 3 6 p3041 p3042
lemma p3044 : Aug 4 12 12 17 34 0 0 := Y 0 8 9 p3038 p3043
lemma p3045 : Aug 8 12 12 34 17 0 0 := X 17 17 17 p3044 p3044
lemma p3046 : Aug 12 12 12 51 0 0 0 := X 0 17 34 p3044 p3045
lemma p3047 : Aug 2 3 7 3 6 0 0 := Z 0 1 2 p107 p194
lemma p3048 : Aug 3 3 7 3 4 6 0 := Y 6 0 3 (U p1945) (U p3047)
lemma p3049 : Aug 3 3 13 3 11 11 0 := Z 0 0 3 p672 (U p3048)
lemma p3050 : Aug 3 6 13 6 22 8 0 := Y 8 3 3 p3049 p3049
lemma p3051 : Aug 3 4 6 2 4 5 3 := Y 5 1 1 (U p160) (U p658)
lemma p3052 : Aug 3 4 7 3 6 4 2 := Y 4 1 2 (U p2578) (U p1844)
lemma p3053 : Aug 3 4 13 5 10 9 0 := Z 0 2 3 p3051 p3052
lemma p3054 : Aug 3 7 13 8 21 6 0 := Y 6 3 5 p3049 p3053
lemma p3055 : Aug 3 13 13 14 43 0 0 := Y 0 6 8 p3050 p3054
lemma p3056 : Aug 6 13 13 28 29 0 0 := X 29 14 14 p3055 p3055
lemma p3057 : Aug 1 6 13 1 25 7 0 := matrix_leaf (by decide)
lemma p3058 : Aug 2 3 7 2 5 2 1 := Z 1 1 1 p566 p99
lemma p3059 : Aug 2 3 13 3 10 4 0 := Z 0 1 2 p3035 p3058
lemma p3060 : Aug 2 6 13 6 20 1 0 := Y 1 3 3 p3059 p3059
lemma p3061 : Aug 3 6 13 7 19 8 0 := X 19 1 6 p3057 p3060
lemma p3062 : Aug 1 7 13 4 27 0 0 := matrix_leaf (by decide)
lemma p3063 : Aug 1 2 13 0 11 8 0 := matrix_leaf (by decide)
lemma p3064 : Aug 2 2 13 2 2 9 0 := Z 0 1 1 p781 p248
lemma p3065 : Aug 2 3 13 2 10 9 0 := Y 9 0 2 (U p3063) p3064
lemma p3066 : Aug 2 2 13 0 11 15 0 := Z 0 0 0 p1267 p1030
lemma p3067 : Aug 2 4 13 2 17 9 0 := Y 9 0 2 (U p3066) p3064
lemma p3068 : Aug 2 7 13 4 27 7 0 := Y 7 2 2 p3065 p3067
lemma p3069 : Aug 3 7 13 8 23 7 0 := X 23 4 4 p3062 p3068
lemma p3070 : Aug 3 13 13 15 42 0 0 := Y 0 7 8 p3061 p3069
lemma p3071 : Aug 6 13 13 29 28 0 0 := X 28 14 15 p3055 p3070
lemma p3072 : Aug 12 13 13 57 0 0 0 := X 0 28 29 p3056 p3071
lemma p3073 : Aug 1 3 14 0 12 10 0 := matrix_leaf (by decide)
lemma p3074 : Aug 2 3 7 2 3 3 1 := Z 1 1 1 p36 p99
lemma p3075 : Aug 2 3 14 3 9 5 0 := Z 0 1 2 p2578 p3074
lemma p3076 : Aug 3 3 14 3 9 15 0 := X 9 0 3 p3073 p3075
lemma p3077 : Aug 1 4 14 0 20 9 0 := matrix_leaf (by decide)
lemma p3078 : Aug 2 2 14 1 8 12 0 := Z 0 0 1 p763 p184
lemma p3079 : Aug 2 2 14 2 5 7 0 := Z 0 1 1 p186 p224
lemma p3080 : Aug 2 4 14 3 17 6 0 := Y 6 1 2 (U p3078) p3079
lemma p3081 : Aug 3 4 14 3 17 15 0 := X 17 0 3 p3077 p3080
lemma p3082 : Aug 3 7 14 6 26 12 0 := Y 12 3 3 p3076 p3081
lemma p3083 : Aug 3 3 7 2 4 5 2 := Y 5 0 2 (U p2855) (U p1844)
lemma p3084 : Aug 3 3 14 4 9 9 0 := Z 0 2 2 (U p3083) p3083
lemma p3085 : Aug 2 3 7 1 5 3 2 := Z 2 0 1 p138 p463
lemma p3086 : Aug 2 3 7 1 5 5 1 := Y 5 0 1 (U p179) p248
lemma p3087 : Aug 3 4 7 2 8 4 3 := Y 4 1 1 (U p3085) (U p3086)
lemma p3088 : Aug 3 4 14 5 14 8 0 := Z 0 2 3 p3087 p3052
lemma p3089 : Aug 3 7 14 9 23 4 0 := Y 4 4 5 p3084 p3088
lemma p3090 : Aug 6 7 14 15 17 16 0 := X 17 6 9 p3082 p3089
lemma p3091 : Aug 3 3 7 0 4 10 3 := Z 3 0 0 (V p125) p824
lemma p3092 : Aug 3 3 14 3 8 16 0 := Z 0 0 3 p3091 p3048
lemma p3093 : Aug 1 3 14 0 19 8 0 := matrix_leaf (by decide)
lemma p3094 : Aug 3 4 14 3 16 16 0 := Y 16 0 3 (U p3093) p3092
lemma p3095 : Aug 3 7 14 6 24 13 0 := Y 13 3 3 p3092 p3094
lemma p3096 : Aug 3 3 14 4 8 10 0 := Z 0 2 2 p3083 p3083
lemma p3097 : Aug 3 4 14 6 10 6 0 := Y 6 3 3 (U p3075) (U p3075)
lemma p3098 : Aug 3 7 14 10 20 2 0 := Y 2 4 6 (U p3096) p3097
lemma p3099 : Aug 6 7 14 16 14 15 0 := X 14 6 10 p3095 p3098
lemma p3100 : Aug 6 14 14 31 31 0 0 := Y 0 15 16 p3090 p3099
lemma p3101 : Aug 12 14 14 62 0 0 0 := X 0 31 31 p3100 p3100
lemma p3102 : Aug 1 3 15 0 15 10 0 := matrix_leaf (by decide)
lemma p3103 : Aug 2 3 15 3 12 4 0 := Z 0 1 2 p2578 p997
lemma p3104 : Aug 3 3 15 3 12 14 0 := X 12 0 3 p3102 p3103
lemma p3105 : Aug 2 3 15 2 15 8 0 := Y 8 0 2 (U p198) p212
lemma p3106 : Aug 1 3 4 0 5 0 2 := matrix_leaf (by decide)
lemma p3107 : Aug 1 3 4 1 4 1 0 := matrix_leaf (by decide)
lemma p3108 : Aug 2 3 4 1 4 1 2 := X 4 0 1 p3106 p3107
lemma p3109 : Aug 2 3 7 1 7 2 2 := Z 2 0 1 p138 p3108
lemma p3110 : Aug 2 3 8 2 7 2 1 := Z 1 1 1 p99 p3108
lemma p3111 : Aug 2 3 15 3 14 4 0 := Z 0 1 2 p3109 p3110
lemma p3112 : Aug 3 4 15 5 12 12 0 := Y 12 2 3 (U p3105) (U p3111)
lemma p3113 : Aug 3 7 15 8 24 9 0 := Y 9 3 5 p3104 p3112
lemma p3114 : Aug 1 4 15 0 20 10 0 := matrix_leaf (by decide)
lemma p3115 : Aug 2 4 15 4 16 3 0 := Y 3 2 2 (U p212) (U p212)
lemma p3116 : Aug 3 4 15 4 16 13 0 := X 16 0 4 p3114 p3115
lemma p3117 : Aug 2 3 7 1 8 1 2 := Z 2 0 1 p637 p99
lemma p3118 : Aug 2 3 15 3 14 3 0 := Z 0 1 2 p3117 p997
lemma p3119 : Aug 3 4 15 5 11 12 0 := Y 12 2 3 (U p3105) (U p3118)
lemma p3120 : Aug 3 8 15 9 27 8 0 := Y 8 4 5 p3116 p3119
lemma p3121 : Aug 3 15 15 17 51 0 0 := Y 0 8 9 p3113 p3120
lemma p3122 : Aug 6 15 15 34 34 0 0 := X 34 17 17 p3121 p3121
lemma p3123 : Aug 12 15 15 68 0 0 0 := X 0 34 34 p3122 p3122
lemma p3124 : Aug 2 2 8 0 6 6 1 := Z 1 0 0 p131 p131
lemma p3125 : Aug 1 2 9 1 7 1 0 := matrix_leaf (by decide)
lemma p3126 : Aug 2 2 9 1 6 7 0 := Y 7 0 1 (U p1990) (U p3125)
lemma p3127 : Aug 2 2 17 1 12 13 0 := Z 0 0 1 p3124 p3126
lemma p3128 : Aug 2 2 17 2 3 12 0 := Z 0 1 1 p990 p2059
lemma p3129 : Aug 2 4 17 3 15 11 0 := Y 11 1 2 p3127 p3128
lemma p3130 : Aug 2 8 17 6 30 8 0 := Y 8 3 3 p3129 p3129
lemma p3131 : Aug 2 2 8 2 2 4 0 := Z 0 1 1 p86 p86
lemma p3132 : Aug 3 4 8 2 6 7 3 := Y 7 0 2 (U p965) (U p1845)
lemma p3133 : Aug 2 2 9 1 3 5 1 := Z 1 0 1 p174 p120
lemma p3134 : Aug 2 3 9 1 9 5 1 := Y 5 0 1 (U p2477) p3133
lemma p3135 : Aug 2 3 9 2 8 2 1 := Z 1 1 1 p99 p567
lemma p3136 : Aug 3 4 9 3 7 7 2 := Y 7 1 2 (U p3134) (U p3135)
lemma p3137 : Aug 3 4 17 5 13 14 0 := Z 0 2 3 p3132 p3136
lemma p3138 : Aug 3 8 17 10 26 9 0 := Y 9 5 5 p3137 p3137
lemma p3139 : Aug 5 8 17 16 20 17 0 := X 20 6 10 p3130 p3138
lemma p3140 : Aug 2 2 17 2 4 11 0 := Z 0 1 1 p175 p2059
lemma p3141 : Aug 2 4 17 3 17 10 0 := Y 10 1 2 (U p3127) p3140
lemma p3142 : Aug 1 2 17 0 13 11 0 := matrix_leaf (by decide)
lemma p3143 : Aug 2 3 17 2 15 11 0 := Y 11 0 2 (U p3142) p3140
lemma p3144 : Aug 2 5 17 4 19 9 0 := Y 9 2 2 p3140 p3143
lemma p3145 : Aug 2 9 17 7 36 6 0 := Y 6 3 4 p3141 p3144
lemma p3146 : Aug 2 3 8 0 6 4 3 := Z 3 0 0 p114 p114
lemma p3147 : Aug 3 3 8 0 6 10 3 := X 6 0 0 p2491 p3146
lemma p3148 : Aug 3 3 9 3 7 7 0 := Z 0 0 3 p139 (U p583)
lemma p3149 : Aug 3 3 17 3 13 17 0 := Z 0 0 3 p3147 p3148
lemma p3150 : Aug 3 3 9 3 3 8 1 := Z 1 2 1 p108 p530
lemma p3151 : Aug 3 3 17 4 7 16 0 := Z 0 1 3 p1021 p3150
lemma p3152 : Aug 3 6 17 7 20 13 0 := Y 13 3 4 p3149 p3151
lemma p3153 : Aug 3 9 17 10 33 10 0 := Y 10 3 7 p3149 p3152
lemma p3154 : Aug 5 9 17 17 26 16 0 := X 26 7 10 p3145 p3153
lemma p3155 : Aug 5 17 17 33 46 0 0 := Y 0 16 17 p3139 p3154
lemma p3156 : Aug 1 8 17 0 32 13 0 := matrix_leaf (by decide)
lemma p3157 : Aug 2 2 17 2 6 9 0 := Z 0 1 1 p203 p3133
lemma p3158 : Aug 2 4 17 4 12 7 0 := Y 7 2 2 p3157 p3157
lemma p3159 : Aug 2 8 17 8 24 3 0 := Y 3 4 4 p3158 p3158
lemma p3160 : Aug 3 8 17 8 24 16 0 := X 24 0 8 p3156 p3159
lemma p3161 : Aug 4 8 17 16 16 6 0 := X 16 8 8 p3159 p3159
lemma p3162 : Aug 7 8 17 24 8 22 0 := X 8 8 16 p3160 p3161
lemma p3163 : Aug 3 3 8 0 5 11 3 := Z 3 0 0 p824 p139
lemma p3164 : Aug 1 3 9 0 9 6 0 := matrix_leaf (by decide)
lemma p3165 : Aug 2 3 9 3 6 2 0 := Z 0 1 2 p99 p122
lemma p3166 : Aug 3 3 9 3 6 8 0 := X 6 0 3 p3164 p3165
lemma p3167 : Aug 3 3 17 3 11 19 0 := Z 0 0 3 p3163 p3166
lemma p3168 : Aug 3 3 8 2 8 8 0 := Z 0 1 1 p151 (U p151)
lemma p3169 : Aug 1 3 9 0 9 0 2 := matrix_leaf (by decide)
lemma p3170 : Aug 2 3 9 0 9 6 2 := X 9 0 0 p3169 p3164
lemma p3171 : Aug 3 3 9 0 9 12 2 := X 9 0 0 p3164 p3170
lemma p3172 : Aug 3 3 17 2 17 20 0 := Z 0 2 0 p3168 p3171
lemma p3173 : Aug 3 6 17 5 28 17 0 := Y 17 2 3 p3172 p3167
lemma p3174 : Aug 3 9 17 8 39 14 0 := Y 14 3 5 p3167 p3173
lemma p3175 : Aug 2 2 17 1 11 14 0 := Z 0 0 1 p282 p3126
lemma p3176 : Aug 2 2 17 2 5 10 0 := Z 0 1 1 p175 p3133
lemma p3177 : Aug 2 4 17 3 19 9 0 := Y 9 1 2 (U p3175) p3176
lemma p3178 : Aug 1 2 17 0 12 11 0 := matrix_leaf (by decide)
lemma p3179 : Aug 2 3 17 2 16 10 0 := Y 10 0 2 (U p3178) p3176
lemma p3180 : Aug 2 5 17 4 21 8 0 := Y 8 2 2 p3176 p3179
lemma p3181 : Aug 2 9 17 7 40 5 0 := Y 5 3 4 p3177 p3180
lemma p3182 : Aug 4 9 17 14 33 10 0 := X 33 7 7 p3181 p3181
lemma p3183 : Aug 7 9 17 22 25 24 0 := X 25 8 14 p3174 p3182
lemma p3184 : Aug 7 17 17 46 33 0 0 := Y 0 24 22 p3162 p3183
lemma p3185 : Aug 12 17 17 79 0 0 0 := X 0 33 46 p3155 p3184
lemma p3186 : Aug 1 2 18 0 11 13 0 := matrix_leaf (by decide)
lemma p3187 : Aug 2 2 9 1 4 4 1 := Z 1 0 1 p112 p120
lemma p3188 : Aug 2 2 18 2 7 9 0 := Z 0 1 1 p3133 p3187
lemma p3189 : Aug 2 3 18 2 20 9 0 := Y 9 0 2 (U p3186) p3188
lemma p3190 : Aug 2 6 18 4 40 7 0 := Y 7 2 2 p3189 p3189
lemma p3191 : Aug 1 2 18 0 8 14 0 := matrix_leaf (by decide)
lemma p3192 : Aug 2 2 18 2 6 10 0 := Z 0 1 1 p3133 p3133
lemma p3193 : Aug 2 3 18 2 24 6 0 := Y 6 0 2 (U p3191) (U p3192)
lemma p3194 : Aug 2 3 9 2 6 3 1 := Z 1 1 1 p99 p93
lemma p3195 : Aug 2 3 18 3 15 5 0 := Z 0 1 2 p1074 p3194
lemma p3196 : Aug 2 6 18 5 39 3 0 := Y 3 2 3 p3193 p3195
lemma p3197 : Aug 4 6 18 9 35 10 0 := X 35 4 5 p3190 p3196
lemma p3198 : Aug 2 2 8 0 4 8 1 := Y 8 0 0 (U p1632) (U p218)
lemma p3199 : Aug 2 4 8 1 12 3 2 := Y 3 0 1 (U p3198) (U p203)
lemma p3200 : Aug 1 2 10 0 10 0 1 := matrix_leaf (by decide)
lemma p3201 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
lemma p3202 : Aug 2 2 10 0 5 10 1 := Y 10 0 0 (U p3200) (U p3201)
lemma p3203 : Aug 2 2 10 2 3 5 0 := Z 0 1 1 p533 p120
lemma p3204 : Aug 2 4 10 2 15 3 1 := Y 3 0 2 (U p3202) (U p3203)
lemma p3205 : Aug 2 4 18 3 27 6 0 := Z 0 1 2 p3199 p3204
lemma p3206 : Aug 2 6 18 5 36 4 0 := Y 4 2 3 (U p3188) p3205
lemma p3207 : Aug 1 2 18 0 10 13 0 := matrix_leaf (by decide)
lemma p3208 : Aug 2 2 18 2 8 8 0 := Z 0 1 1 p3187 p3187
lemma p3209 : Aug 2 3 18 2 21 8 0 := Y 8 0 2 (U p3207) p3208
lemma p3210 : Aug 1 3 9 1 8 4 0 := matrix_leaf (by decide)
lemma p3211 : Aug 2 3 9 1 8 4 2 := X 8 0 1 p3169 p3210
lemma p3212 : Aug 1 3 5 1 4 2 0 := matrix_leaf (by decide)
lemma p3213 : Aug 2 3 5 1 4 2 2 := X 4 0 1 p531 p3212
lemma p3214 : Aug 2 3 9 2 7 3 1 := Z 1 1 1 p99 p3213
lemma p3215 : Aug 2 3 18 3 15 7 0 := Z 0 1 2 p3211 p3214
lemma p3216 : Aug 2 6 18 5 36 5 0 := Y 5 2 3 p3209 p3215
lemma p3217 : Aug 4 6 18 10 31 9 0 := X 31 5 5 p3206 p3216
lemma p3218 : Aug 4 12 18 19 66 0 0 := Y 0 9 10 p3197 p3217
lemma p3219 : Aug 8 12 18 38 47 0 0 := X 47 19 19 p3218 p3218
lemma p3220 : Aug 2 2 18 1 10 16 0 := Z 0 0 1 p3198 p611
lemma p3221 : Aug 2 4 18 2 20 15 0 := Y 15 1 1 p3220 p3220
lemma p3222 : Aug 2 2 9 2 0 7 0 := Y 7 1 1 (U p1995) (U p1995)
lemma p3223 : Aug 2 2 18 2 1 15 0 := Z 0 0 2 p1060 p3222
lemma p3224 : Aug 2 4 18 3 11 14 0 := Y 14 1 2 p3220 p3223
lemma p3225 : Aug 2 6 18 4 21 13 0 := Y 13 1 3 p3220 p3224
lemma p3226 : Aug 2 10 18 6 41 11 0 := Y 11 2 4 p3221 p3225
lemma p3227 : Aug 2 2 10 1 7 7 0 := Z 0 0 1 p131 p610
lemma p3228 : Aug 2 2 18 1 12 14 0 := Z 0 0 1 p282 p3227
lemma p3229 : Aug 2 2 18 2 3 13 0 := Z 0 1 1 p1061 p2059
lemma p3230 : Aug 2 4 18 3 15 12 0 := Y 12 1 2 p3228 p3229
lemma p3231 : Aug 2 4 18 4 14 7 0 := Y 7 2 2 p3188 p3188
lemma p3232 : Aug 4 4 18 7 11 19 0 := X 11 3 4 p3230 p3231
lemma p3233 : Aug 2 2 18 2 5 11 0 := Z 0 1 1 p2059 p3133
lemma p3234 : Aug 2 4 18 3 19 10 0 := Y 10 1 2 (U p3228) p3233
lemma p3235 : Aug 2 6 18 5 24 8 0 := Y 8 2 3 p3233 p3234
lemma p3236 : Aug 4 6 18 10 19 16 0 := X 19 5 5 p3235 p3235
lemma p3237 : Aug 4 10 18 17 30 9 0 := Y 9 7 10 p3232 p3236
lemma p3238 : Aug 6 10 18 23 24 20 0 := X 24 6 17 p3226 p3237
lemma p3239 : Aug 2 3 9 2 9 1 1 := Z 1 0 2 p191 p122
lemma p3240 : Aug 2 3 18 3 18 3 0 := Z 0 1 2 p1074 p3239
lemma p3241 : Aug 1 3 18 0 21 11 0 := matrix_leaf (by decide)
lemma p3242 : Aug 3 3 18 3 14 18 0 := Y 18 0 3 (U p3241) (U p3240)
lemma p3243 : Aug 3 5 18 6 17 15 0 := Y 15 3 3 (U p3240) p3242
lemma p3244 : Aug 1 2 18 0 12 12 0 := matrix_leaf (by decide)
lemma p3245 : Aug 1 2 5 0 4 1 1 := matrix_leaf (by decide)
lemma p3246 : Aug 1 2 5 1 3 1 0 := matrix_leaf (by decide)
lemma p3247 : Aug 2 2 5 1 2 3 1 := Y 3 0 1 (U p3245) (U p3246)
lemma p3248 : Aug 2 2 9 1 4 5 1 := Z 1 0 1 p112 p3247
lemma p3249 : Aug 2 2 18 2 7 10 0 := Z 0 1 1 p3133 p3248
lemma p3250 : Aug 2 3 18 2 19 10 0 := Y 10 0 2 (U p3244) p3249
lemma p3251 : Aug 3 3 4 0 2 5 4 := Y 5 0 0 (U p3106) (U p104)
lemma p3252 : Aug 3 3 9 1 4 10 3 := Z 3 0 1 p3251 p530
lemma p3253 : Aug 3 3 9 3 4 7 1 := Z 1 2 1 p840 p530
lemma p3254 : Aug 3 3 18 4 8 17 0 := Z 0 1 3 p3252 p3253
lemma p3255 : Aug 3 5 18 6 18 15 0 := Y 15 2 4 (U p3250) p3254
lemma p3256 : Aug 3 10 18 12 35 9 0 := Y 9 6 6 p3243 p3255
lemma p3257 : Aug 6 10 18 24 23 18 0 := X 23 12 12 p3256 p3256
lemma p3258 : Aug 10 12 18 47 38 0 0 := Y 0 23 24 (U p3238) (U p3257)
lemma p3259 : Aug 12 18 18 85 0 0 0 := Y 0 38 47 (U p3219) (U p3258)
lemma p3260 : Aug 3 10 20 12 36 12 0 := Y 12 6 6 p561 p561
lemma p3261 : Aug 3 20 20 24 72 0 0 := Y 0 12 12 p3260 p3260
lemma p3262 : Aug 6 20 20 48 48 0 0 := X 48 24 24 p3261 p3261
lemma p3263 : Aug 12 20 20 96 0 0 0 := X 0 48 48 p3262 p3262
lemma p3264 : Aug 2 2 10 0 8 12 0 := X 8 0 0 p536 p536
lemma p3265 : Aug 2 2 21 0 17 25 0 := Z 0 0 0 p3264 p2058
lemma p3266 : Aug 2 3 11 2 3 7 1 := Z 1 1 1 p1874 p742
lemma p3267 : Aug 2 3 21 3 6 14 0 := Z 0 1 2 p2630 p3266
lemma p3268 : Aug 2 5 21 3 31 14 0 := Y 14 0 3 (U p3265) p3267
lemma p3269 : Aug 2 2 21 2 4 15 0 := Z 0 1 1 p548 p799
lemma p3270 : Aug 2 5 21 5 10 12 0 := Y 12 2 3 p3269 p3267
lemma p3271 : Aug 2 10 21 8 41 9 0 := Y 9 3 5 p3268 p3270
lemma p3272 : Aug 1 2 21 0 17 13 0 := matrix_leaf (by decide)
lemma p3273 : Aug 2 3 21 2 17 15 0 := Y 15 0 2 (U p3272) p3269
lemma p3274 : Aug 2 5 21 4 21 13 0 := Y 13 2 2 p3269 p3273
lemma p3275 : Aug 2 6 21 5 23 12 0 := Y 12 2 3 p3273 p3267
lemma p3276 : Aug 2 11 21 9 44 8 0 := Y 8 4 5 p3274 p3275
lemma p3277 : Aug 2 21 21 17 85 0 0 := Y 0 8 9 p3271 p3276
lemma p3278 : Aug 4 21 21 34 68 0 0 := X 68 17 17 p3277 p3277
lemma p3279 : Aug 6 21 21 51 51 0 0 := X 51 17 34 p3277 p3278
lemma p3280 : Aug 12 21 21 102 0 0 0 := X 0 51 51 p3279 p3279
lemma p3281 : Aug 1 12 25 0 60 20 0 := matrix_leaf (by decide)
lemma p3282 : Aug 2 3 12 1 6 7 2 := Z 2 0 1 p816 p742
lemma p3283 : Aug 2 3 13 2 6 7 1 := Z 1 1 1 p742 p172
lemma p3284 : Aug 2 3 25 3 12 14 0 := Z 0 1 2 p3282 p3283
lemma p3285 : Aug 2 6 25 6 24 11 0 := Y 11 3 3 p3284 p3284
lemma p3286 : Aug 2 12 25 12 48 5 0 := Y 5 6 6 p3285 p3285
lemma p3287 : Aug 3 12 25 12 48 25 0 := X 48 0 12 p3281 p3286
lemma p3288 : Aug 6 12 25 24 36 50 0 := X 36 12 12 p3287 p3287
lemma p3289 : Aug 4 12 25 24 36 10 0 := X 36 12 12 p3286 p3286
lemma p3290 : Aug 6 12 25 36 24 15 0 := X 24 12 24 p3286 p3289
lemma p3291 : Aug 12 12 25 60 0 65 0 := X 0 24 36 p3288 p3290
lemma p3292 : Aug 1 13 25 0 65 20 0 := matrix_leaf (by decide)
lemma p3293 : Aug 2 2 12 1 4 7 1 := Z 1 0 1 p795 p53
lemma p3294 : Aug 2 2 13 1 4 8 1 := Z 1 0 1 p795 p186
lemma p3295 : Aug 2 2 25 2 8 15 0 := Z 0 1 1 p3293 p3294
lemma p3296 : Aug 2 4 25 4 16 13 0 := Y 13 2 2 p3295 p3295
lemma p3297 : Aug 2 7 25 7 28 10 0 := Y 10 3 4 p3284 p3296
lemma p3298 : Aug 2 13 25 13 52 4 0 := Y 4 6 7 p3285 p3297
lemma p3299 : Aug 3 13 25 13 52 24 0 := X 52 0 13 p3292 p3298
lemma p3300 : Aug 6 13 25 26 39 48 0 := X 39 13 13 p3299 p3299
lemma p3301 : Aug 4 13 25 26 39 8 0 := X 39 13 13 p3298 p3298
lemma p3302 : Aug 6 13 25 39 26 12 0 := X 26 13 26 p3298 p3301
lemma p3303 : Aug 12 13 25 65 0 60 0 := X 0 26 39 p3300 p3302
lemma p3304 : Aug 12 25 25 125 0 0 0 := Y 0 60 65 p3291 p3303
lemma p3305 : Aug 1 2 26 0 22 15 0 := matrix_leaf (by decide)
lemma p3306 : Aug 2 2 13 1 2 10 1 := Z 1 0 1 p783 p248
lemma p3307 : Aug 2 2 26 2 4 20 0 := Z 0 1 1 p3306 p3306
lemma p3308 : Aug 2 3 26 2 19 20 0 := Y 20 0 2 (U p3305) p3307
lemma p3309 : Aug 1 3 6 0 0 0 3 := matrix_leaf (by decide)
lemma p3310 : Aug 1 3 6 0 0 6 0 := matrix_leaf (by decide)
lemma p3311 : Aug 2 3 13 1 3 10 2 := Z 2 0 1 p2902 p172
lemma p3312 : Aug 2 3 13 2 3 9 1 := Z 1 1 1 p773 p172
lemma p3313 : Aug 2 3 26 3 6 19 0 := Z 0 1 2 p3311 p3312
lemma p3314 : Aug 2 6 26 5 25 17 0 := Y 17 2 3 p3308 p3313
lemma p3315 : Aug 1 2 26 1 21 4 0 := matrix_leaf (by decide)
lemma p3316 : Aug 2 3 26 3 8 19 0 := Y 19 1 2 (U p3315) p3307
lemma p3317 : Aug 2 2 12 0 8 10 1 := Z 1 0 0 p608 p608
lemma p3318 : Aug 2 2 14 1 9 11 0 := Z 0 0 1 p608 p184
lemma p3319 : Aug 2 2 26 1 17 21 0 := Z 0 0 1 p3317 p3318
lemma p3320 : Aug 2 4 26 3 21 19 0 := Y 19 1 2 p3319 p3307
lemma p3321 : Aug 2 7 26 6 29 16 0 := Y 16 3 3 p3316 p3320
lemma p3322 : Aug 2 13 26 11 54 11 0 := Y 11 5 6 p3314 p3321
lemma p3323 : Aug 1 2 7 1 5 1 0 := matrix_leaf (by decide)
lemma p3324 : Aug 2 2 7 1 2 5 1 := Y 5 0 1 (U p178) (U p3323)
lemma p3325 : Aug 2 2 13 1 3 10 1 := Z 1 0 1 p783 p3324
lemma p3326 : Aug 2 2 26 2 5 20 0 := Z 0 1 1 p3306 p3325
lemma p3327 : Aug 2 3 26 3 9 19 0 := Y 19 1 2 (U p3315) p3326
lemma p3328 : Aug 2 7 26 6 30 16 0 := Y 16 3 3 p3327 p3320
lemma p3329 : Aug 2 13 26 11 55 11 0 := Y 11 5 6 p3314 p3328
lemma p3330 : Aug 2 26 26 22 109 0 0 := Y 0 11 11 p3322 p3329
lemma p3331 : Aug 2 2 12 0 7 11 1 := Z 1 0 0 p763 p608
lemma p3332 : Aug 2 2 26 1 16 22 0 := Z 0 0 1 p3331 p3318
lemma p3333 : Aug 2 2 6 0 0 6 2 := X 0 0 0 p2036 p1818
lemma p3334 : Aug 2 2 13 1 1 11 1 := Z 1 0 1 p3333 p248
lemma p3335 : Aug 2 2 26 2 3 21 0 := Z 0 1 1 p3334 p3306
lemma p3336 : Aug 2 4 26 3 19 20 0 := Y 20 1 2 p3332 p3335
lemma p3337 : Aug 2 6 26 4 35 19 0 := Y 19 1 3 p3332 p3336
lemma p3338 : Aug 2 6 26 5 22 18 0 := Y 18 2 3 p3335 p3336
lemma p3339 : Aug 2 12 26 9 57 14 0 := Y 14 4 5 p3337 p3338
lemma p3340 : Aug 2 2 13 1 3 9 1 := Z 1 0 1 p783 p186
lemma p3341 : Aug 2 2 26 2 5 19 0 := Z 0 1 1 p3306 p3340
lemma p3342 : Aug 2 2 14 1 10 10 0 := Z 0 0 1 p608 (U p184)
lemma p3343 : Aug 2 2 26 1 18 20 0 := Z 0 0 1 p3317 p3342
lemma p3344 : Aug 2 4 26 3 23 18 0 := Y 18 1 2 p3343 p3341
lemma p3345 : Aug 2 6 26 5 28 16 0 := Y 16 2 3 p3341 p3344
lemma p3346 : Aug 2 12 26 10 56 11 0 := Y 11 5 5 p3345 p3345
lemma p3347 : Aug 4 12 26 19 47 25 0 := X 47 9 10 p3339 p3346
lemma p3348 : Aug 6 12 26 29 37 36 0 := X 37 10 19 p3346 p3347
lemma p3349 : Aug 10 12 26 48 18 61 0 := X 18 19 29 p3347 p3348
lemma p3350 : Aug 4 6 26 10 17 36 0 := X 17 5 5 p3338 p3338
lemma p3351 : Aug 4 4 26 6 16 40 0 := X 16 3 3 p3336 p3336
lemma p3352 : Aug 1 2 26 0 26 13 0 := matrix_leaf (by decide)
lemma p3353 : Aug 1 2 26 1 25 0 0 := matrix_leaf (by decide)
lemma p3354 : Aug 2 2 26 1 13 25 0 := Y 25 0 1 (U p3352) (U p3353)
lemma p3355 : Aug 2 2 26 2 0 24 0 := Y 24 1 1 (U p3353) (U p3353)
lemma p3356 : Aug 2 4 26 3 13 23 0 := Y 23 1 2 p3354 p3355
lemma p3357 : Aug 2 2 26 2 6 18 0 := Z 0 1 1 p3340 p3340
lemma p3358 : Aug 2 4 26 4 12 16 0 := Y 16 2 2 p3357 p3357
lemma p3359 : Aug 4 4 26 7 9 39 0 := X 9 3 4 p3356 p3358
lemma p3360 : Aug 4 8 26 13 25 33 0 := Y 33 6 7 p3351 p3359
lemma p3361 : Aug 4 14 26 23 42 23 0 := Y 23 10 13 p3350 p3360
lemma p3362 : Aug 2 2 13 1 5 7 1 := Z 1 0 1 p795 p224
lemma p3363 : Aug 2 2 26 2 9 15 0 := Z 0 1 1 p3294 p3362
lemma p3364 : Aug 2 4 6 0 11 2 3 := Y 2 0 0 (U p2048) p692
lemma p3365 : Aug 2 4 6 1 9 2 2 := Y 2 0 1 (U p763) (U p53)
lemma p3366 : Aug 2 4 12 1 20 4 2 := Z 2 0 1 p3364 p3365
lemma p3367 : Aug 1 2 14 0 6 11 0 := matrix_leaf (by decide)
lemma p3368 : Aug 2 3 14 2 12 4 1 := Z 1 1 1 p2578 p2578
lemma p3369 : Aug 2 4 14 2 23 4 1 := Y 4 0 2 (U p3367) p3368
lemma p3370 : Aug 2 4 26 3 43 8 0 := Z 0 1 2 p3366 p3369
lemma p3371 : Aug 2 6 26 5 58 6 0 := Y 6 2 3 (U p3363) p3370
lemma p3372 : Aug 2 4 26 4 38 3 0 := Y 3 2 2 (U p3341) (U p3341)
lemma p3373 : Aug 2 6 26 6 57 1 0 := Y 1 2 4 (U p3341) p3372
lemma p3374 : Aug 4 6 26 11 52 7 0 := X 52 5 6 p3371 p3373
lemma p3375 : Aug 6 6 26 16 13 47 0 := Y 47 5 11 (U p3371) (U p3374)
lemma p3376 : Aug 2 4 26 4 8 18 0 := Y 18 2 2 p3307 p3307
lemma p3377 : Aug 2 8 26 7 29 15 0 := Y 15 3 4 p3320 p3376
lemma p3378 : Aug 2 2 26 2 7 17 0 := Z 0 1 1 p3340 p3294
lemma p3379 : Aug 2 4 26 4 14 15 0 := Y 15 2 2 p3378 p3378
lemma p3380 : Aug 2 8 26 8 28 11 0 := Y 11 4 4 p3379 p3379
lemma p3381 : Aug 4 8 26 15 21 26 0 := X 21 7 8 p3377 p3380
lemma p3382 : Aug 6 8 26 22 14 41 0 := X 14 7 15 p3377 p3381
lemma p3383 : Aug 6 14 26 38 27 25 0 := Y 25 16 22 p3375 p3382
lemma p3384 : Aug 10 14 26 61 4 48 0 := X 4 23 38 p3361 p3383
lemma p3385 : Aug 10 26 26 109 22 0 0 := Y 0 48 61 p3349 p3384
lemma p3386 : Aug 12 26 26 131 0 0 0 := X 0 22 109 p3330 p3385
lemma p3387 : Aug 2 2 8 0 4 4 2 := Z 2 0 0 p112 p112
lemma p3388 : Aug 2 2 16 0 8 8 2 := Z 2 0 0 p3387 p3387
lemma p3389 : Aug 2 3 16 0 20 8 2 := Y 8 0 0 (U p994) p3388
lemma p3390 : Aug 2 3 16 2 18 2 1 := Z 1 1 1 p1004 p1004
lemma p3391 : Aug 3 4 16 2 10 18 3 := Y 18 0 2 (U p3389) (U p3390)
lemma p3392 : Aug 1 2 17 0 8 13 0 := matrix_leaf (by decide)
lemma p3393 : Aug 2 2 17 1 7 9 1 := Z 1 0 1 p973 p3187
lemma p3394 : Aug 2 3 17 1 22 7 1 := Y 7 0 1 (U p3392) (U p3393)
lemma p3395 : Aug 2 3 17 2 21 1 1 := Z 1 0 2 p954 p3239
lemma p3396 : Aug 3 4 17 3 8 20 2 := Y 20 1 2 (U p3394) (U p3395)
lemma p3397 : Aug 3 4 33 5 18 38 0 := Z 0 2 3 p3391 p3396
lemma p3398 : Aug 3 8 33 10 36 33 0 := Y 33 5 5 p3397 p3397
lemma p3399 : Aug 2 3 16 3 18 1 0 := Z 0 1 2 p1004 p235
lemma p3400 : Aug 3 4 16 3 3 18 3 := Y 18 0 3 (U p966) (U p3399)
lemma p3401 : Aug 2 3 17 1 21 2 2 := Z 2 0 1 p954 p1074
lemma p3402 : Aug 2 3 9 1 11 1 2 := Z 2 0 1 p191 p567
lemma p3403 : Aug 2 3 17 2 20 2 1 := Z 1 1 1 p1004 p3402
lemma p3404 : Aug 3 4 17 3 4 19 3 := Y 19 1 2 (U p3401) (U p3403)
lemma p3405 : Aug 3 4 33 6 7 37 0 := Z 0 3 3 p3400 p3404
lemma p3406 : Aug 3 8 33 11 25 32 0 := Y 32 5 6 p3397 p3405
lemma p3407 : Aug 3 16 33 21 61 22 0 := Y 22 10 11 p3398 p3406
lemma p3408 : Aug 1 3 16 0 21 9 0 := matrix_leaf (by decide)
lemma p3409 : Aug 3 3 16 0 11 21 3 := Y 21 0 0 (U p3408) (U p966)
lemma p3410 : Aug 3 3 33 3 22 40 0 := Z 0 0 3 p3409 p3167
lemma p3411 : Aug 3 6 16 3 5 18 6 := Y 18 0 3 (U p966) p3400
lemma p3412 : Aug 3 4 8 1 1 10 5 := Z 5 0 1 p487 p446
lemma p3413 : Aug 3 4 9 4 2 7 2 := Y 7 2 2 (U p3239) (U p3239)
lemma p3414 : Aug 3 4 17 5 3 17 1 := Z 1 1 4 p3412 p3413
lemma p3415 : Aug 3 6 17 6 5 16 3 := Y 16 1 5 (U p3401) p3414
lemma p3416 : Aug 3 6 33 9 10 34 0 := Z 0 3 6 p3411 p3415
lemma p3417 : Aug 3 9 33 12 32 31 0 := Y 31 3 9 p3410 p3416
lemma p3418 : Aug 3 17 33 22 68 21 0 := Y 21 10 12 p3398 p3417
lemma p3419 : Aug 3 33 33 43 129 0 0 := Y 0 21 22 p3407 p3418
lemma p3420 : Aug 6 33 33 86 86 0 0 := X 86 43 43 p3419 p3419
lemma p3421 : Aug 12 33 33 172 0 0 0 := X 0 86 86 p3420 p3420
lemma p3422 : Aug 4 4 4 0 2 7 7 := X 2 0 0 (V p357) p357
lemma p3423 : Aug 4 4 6 0 10 11 2 := Z 2 0 0 (V (U p357)) (V (U p3422))
lemma p3424 : Aug 4 6 8 1 21 2 10 := Z 10 0 1 (V p3423) (V (U p933))
lemma p3425 : Aug 4 6 8 2 20 4 7 := Z 7 1 1 (V (U p1526)) (V (U p1526))
lemma p3426 : Aug 6 8 8 3 6 17 19 := Z 19 1 2 (V (U p3424)) (V (U p3425))
lemma p3427 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma p3428 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U p3427)) (V p24)
lemma p3429 : Aug 2 3 4 0 6 3 1 := Z 1 0 0 (V (U p25)) (V (U p3428))
lemma p3430 : Aug 3 4 4 0 3 4 6 := Z 6 0 0 (V (U p191)) (V (U p3429))
lemma p3431 : Aug 3 4 4 2 1 3 4 := Z 4 1 1 (V (U p314)) (V (U p56))
lemma p3432 : Aug 4 4 6 2 8 9 1 := Z 1 0 2 (V (U p3430)) (U (V (U p3431)))
lemma p3433 : Aug 4 4 4 2 1 5 5 := Z 5 1 1 (V (U p1271)) (V (U p87))
lemma p3434 : Aug 4 4 6 3 7 8 0 := Z 0 1 2 (V (U p347)) (V (U p3433))
lemma p3435 : Aug 4 6 8 5 17 1 5 := Z 5 2 3 (V (U p3432)) (V (U p3434))
lemma p3436 : Aug 6 8 8 6 3 15 16 := Z 16 1 5 (V (U p3424)) (V (U p3435))
lemma p3437 : Aug 8 8 12 9 33 34 0 := Z 0 3 6 (V (U p3426)) (U (V (U p3436)))
lemma p3438 : Aug 4 6 8 2 22 4 6 := Z 6 1 1 (V (U p1363)) (V (U p1363))
lemma p3439 : Aug 6 8 9 5 6 15 19 := Z 19 2 3 (V (U p3438)) (V (U p1394))
lemma p3440 : Aug 4 4 6 2 5 10 2 := Z 2 0 2 (V (U p451)) (V (U p482))
lemma p3441 : Aug 4 6 8 3 15 2 9 := Z 9 1 2 (V p933) (V p3440)
lemma p3442 : Aug 4 5 6 2 13 6 2 := Z 2 0 2 (V (U p492)) (V (U p1454))
lemma p3443 : Aug 5 6 8 3 15 3 12 := Z 12 1 2 (V (U p1167)) (V (U p3442))
lemma p3444 : Aug 6 8 9 6 5 21 12 := Z 12 3 3 (V (U p3441)) (V (U p3443))
lemma p3445 : Aug 8 9 12 11 36 31 0 := Z 0 5 6 (V (U p3439)) (V (U p3444))
lemma p3446 : Aug 8 12 17 20 70 0 22 := Z 22 9 11 (V (U p3437)) (V p3445)
lemma p3447 : Aug 4 5 6 1 11 9 3 := Z 3 0 1 (V (U p492)) (V (U p1283))
lemma p3448 : Aug 4 6 9 2 23 3 8 := Z 8 1 1 (V (U p1202)) (V p3447)
lemma p3449 : Aug 2 3 3 0 2 2 3 := Z 3 0 0 (V (U p33)) (V p309)
lemma p3450 : Aug 2 3 5 0 3 5 2 := Z 2 0 0 (V p25) (V p3449)
lemma p3451 : Aug 2 5 5 0 3 4 5 := Z 5 0 0 (V p780) (V p3450)
lemma p3452 : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U p216)) (V (U p151))
lemma p3453 : Aug 4 5 5 1 2 7 9 := Z 9 0 1 (V (U p2933)) (V (U p3452))
lemma p3454 : Aug 5 5 6 1 11 14 2 := Z 2 0 1 (V (U p3451)) (V (U p3453))
lemma p3455 : Aug 5 6 9 2 23 5 10 := Z 10 1 1 (V (U p3447)) (V (U p3454))
lemma p3456 : Aug 6 9 9 4 8 18 21 := Z 21 2 2 (V (U p3448)) (V (U p3455))
lemma p3457 : Aug 4 6 9 4 21 2 6 := Z 6 2 2 (V (U p3432)) (V p1365)
lemma p3458 : Aug 2 5 6 0 15 6 0 := Z 0 0 0 (V p2795) (V p3004)
lemma p3459 : Aug 5 5 6 1 12 14 1 := Y 14 0 1 (U p3458) (U p1349)
lemma p3460 : Aug 5 6 9 4 21 2 9 := Z 9 3 1 (V (U p1455)) (V (U p3459))
lemma p3461 : Aug 6 9 9 8 4 15 17 := Z 17 4 4 (V (U p3457)) (V (U p3460))
lemma p3462 : Aug 9 9 12 12 35 36 0 := Z 0 4 8 (V (U p3456)) (U (V (U p3461)))
lemma p3463 : Aug 9 12 17 23 67 0 24 := Z 24 11 12 (V (U p3445)) (V (U p3462))
lemma p3464 : Aug 12 17 17 43 0 46 47 := Z 47 20 23 (V (U p3446)) (V (U p3463))
lemma p3465 : Aug 6 8 8 4 8 14 18 := Z 18 2 2 (V (U p3425)) (V (U p3425))
lemma p3466 : Aug 4 4 6 2 7 8 2 := Z 2 0 2 (V (U p477)) (V (U p413))
lemma p3467 : Aug 4 6 8 3 19 2 7 := Z 7 1 2 (V (U p1202)) (V p3466)
lemma p3468 : Aug 4 4 6 2 7 11 0 := Z 0 1 1 (V (U p1965)) (V (U p446))
lemma p3469 : Aug 4 6 8 5 17 2 4 := Z 4 2 3 (V (U p3468)) (V p904)
lemma p3470 : Aug 6 8 8 8 4 11 14 := Z 14 3 5 (V (U p3467)) (V (U p3469))
lemma p3471 : Aug 8 8 12 12 28 29 0 := Z 0 4 8 (V (U p3465)) (U (V (U p3470)))
lemma p3472 : Aug 4 4 6 2 6 9 2 := Z 2 0 2 (V (U p451)) (V (U p413))
lemma p3473 : Aug 4 6 8 3 17 2 8 := Z 8 1 2 (V (U p933)) (V p3472)
lemma p3474 : Aug 3 4 5 0 5 5 5 := Z 5 0 0 (V (U p104)) (V p139)
lemma p3475 : Aug 3 4 5 1 4 7 2 := Z 2 1 0 (V (U p102)) (V p820)
lemma p3476 : Aug 4 5 6 1 12 7 4 := Z 4 0 1 (V (U p3474)) (V (U p3475))
lemma p3477 : Aug 5 6 8 3 17 4 10 := Z 10 1 2 (V (U p3476)) (V (U p1330))
lemma p3478 : Aug 6 8 9 6 6 18 14 := Z 14 3 3 (V (U p3473)) (V (U p3477))
lemma p3479 : Aug 8 9 12 12 36 28 0 := Z 0 6 6 (V (U p3478)) (V (U p3478))
lemma p3480 : Aug 8 12 17 24 65 0 16 := Z 16 12 12 (V (U p3471)) (V p3479)
lemma p3481 : Aug 4 6 9 1 25 3 9 := Z 9 0 1 (V (U p1178)) (V p3447)
lemma p3482 : Aug 5 5 6 2 10 12 2 := Z 2 1 1 (V (U p2005)) (V (U p2005))
lemma p3483 : Aug 5 6 9 2 24 4 10 := Z 10 0 2 (V (U p1319)) (V (U p3482))
lemma p3484 : Aug 6 9 9 3 7 19 23 := Z 23 1 2 (V (U p3481)) (V (U p3483))
lemma p3485 : Aug 3 4 5 1 1 7 4 := Z 4 0 1 (V (U p3106)) (V p446)
lemma p3486 : Aug 4 5 6 1 13 10 1 := Z 1 0 1 (V (U p737)) (V (U p3485))
lemma p3487 : Aug 4 6 9 2 24 1 9 := Z 9 1 1 (V (U p933)) (V p3486)
lemma p3488 : Aug 5 6 9 5 21 2 7 := Z 7 3 2 (V (U p1393)) (V (U p3482))
lemma p3489 : Aug 6 9 9 7 3 16 19 := Z 19 2 5 (V (U p3487)) (V (U p3488))
lemma p3490 : Aug 9 9 12 10 38 39 0 := Z 0 3 7 (V (U p3484)) (U (V (U p3489)))
lemma p3491 : Aug 9 12 17 22 67 0 26 := Z 26 12 10 (V (U p3479)) (V (U p3490))
lemma p3492 : Aug 12 17 17 46 0 42 43 := Z 43 24 22 (V (U p3480)) (V (U p3491))
lemma p3493 : Aug 12 17 34 89 0 89 0 := Z 0 43 46 (V p3464) p3492
lemma p3494 : Aug 12 34 34 178 0 0 0 := Z 0 89 89 (V p3493) (V p3493)
lemma p3495 : Aug 2 2 22 0 6 16 2 := Z 2 0 0 p796 p796
lemma p3496 : Aug 2 3 11 0 6 7 3 := Z 3 0 0 p505 p816
lemma p3497 : Aug 2 3 22 0 9 16 3 := Z 3 0 0 p1095 p3496
lemma p3498 : Aug 2 5 22 0 15 16 5 := Y 16 0 0 p3495 p3497
lemma p3499 : Aug 1 2 22 1 21 0 0 := matrix_leaf (by decide)
lemma p3500 : Aug 2 2 22 2 0 20 0 := Y 20 1 1 (U p3499) (U p3499)
lemma p3501 : Aug 1 2 22 0 22 11 0 := matrix_leaf (by decide)
lemma p3502 : Aug 2 2 22 1 11 21 0 := Y 21 0 1 (U p3501) (U p3499)
lemma p3503 : Aug 2 3 22 2 11 20 0 := Y 20 1 1 (U p3499) p3502
lemma p3504 : Aug 2 5 22 4 11 18 0 := Y 18 2 2 p3500 p3503
lemma p3505 : Aug 4 5 22 4 11 34 5 := X 11 0 4 p3498 p3504
lemma p3506 : Aug 2 2 11 0 1 10 2 := Z 2 0 0 p780 p783
lemma p3507 : Aug 2 2 23 1 2 20 1 := Z 1 0 1 p3506 p784
lemma p3508 : Aug 2 2 23 2 1 20 0 := Z 0 1 1 p770 p784
lemma p3509 : Aug 2 4 23 3 40 0 1 := Y 0 1 2 (U p3507) (U p3508)
lemma p3510 : Aug 1 3 23 0 9 20 0 := matrix_leaf (by decide)
lemma p3511 : Aug 1 3 23 0 23 0 2 := matrix_leaf (by decide)
lemma p3512 : Aug 2 3 11 1 12 2 2 := Z 2 0 1 p526 p160
lemma p3513 : Aug 2 3 12 1 9 5 2 := Z 2 0 1 p692 p742
lemma p3514 : Aug 2 3 23 2 21 7 1 := Z 1 1 1 p3512 p3513
lemma p3515 : Aug 3 3 23 2 7 21 3 := Y 21 0 2 (U p3511) (U p3514)
lemma p3516 : Aug 3 4 23 2 41 7 3 := Y 7 0 2 (U p3510) (U p3515)
lemma p3517 : Aug 4 5 23 5 7 38 4 := Y 38 3 2 (U p3509) (U p3516)
lemma p3518 : Aug 4 5 45 9 18 72 0 := Z 0 4 5 p3505 p3517
lemma p3519 : Aug 1 2 45 0 28 31 0 := matrix_leaf (by decide)
lemma p3520 : Aug 2 2 45 0 28 62 0 := X 28 0 0 p3519 p3519
lemma p3521 : Aug 2 2 11 0 4 7 2 := Z 2 0 0 p555 p795
lemma p3522 : Aug 2 2 22 1 8 13 1 := Z 1 0 1 p3521 p727
lemma p3523 : Aug 2 2 23 1 9 13 1 := Z 1 0 1 p3521 p728
lemma p3524 : Aug 2 2 45 2 17 26 0 := Z 0 1 1 p3522 p3523
lemma p3525 : Aug 2 4 45 2 79 26 0 := Y 26 0 2 (U p3520) p3524
lemma p3526 : Aug 2 2 22 1 2 19 1 := Z 1 0 1 p3506 p782
lemma p3527 : Aug 2 4 22 2 4 18 2 := Y 18 1 1 p3526 p3526
lemma p3528 : Aug 4 4 22 4 2 36 4 := X 2 2 2 p3527 p3527
lemma p3529 : Aug 2 2 12 0 2 10 2 := Z 2 0 0 p783 p783
lemma p3530 : Aug 2 2 23 0 3 20 2 := Z 2 0 0 p3506 p3529
lemma p3531 : Aug 2 2 23 1 3 19 1 := Z 1 0 1 p3506 p1089
lemma p3532 : Aug 2 4 23 1 6 19 3 := Y 19 0 1 p3530 p3531
lemma p3533 : Aug 2 4 23 3 4 18 1 := Y 18 1 2 p3507 p785
lemma p3534 : Aug 4 4 23 4 3 37 4 := X 3 1 3 p3532 p3533
lemma p3535 : Aug 4 4 45 8 5 73 0 := Z 0 4 4 p3528 p3534
lemma p3536 : Aug 4 6 45 10 31 71 0 := Y 71 2 8 (U p3525) p3535
lemma p3537 : Aug 4 11 45 19 49 62 0 := Y 62 9 10 p3518 p3536
lemma p3538 : Aug 4 22 45 38 98 43 0 := Y 43 19 19 p3537 p3537
lemma p3539 : Aug 4 8 45 16 10 65 0 := Y 65 8 8 p3535 p3535
lemma p3540 : Aug 4 12 45 24 15 57 0 := Y 57 8 16 p3535 p3539
lemma p3541 : Aug 4 23 45 43 64 38 0 := Y 38 19 24 p3537 p3540
lemma p3542 : Aug 4 45 45 81 162 0 0 := Y 0 38 43 p3538 p3541
lemma p3543 : Aug 8 45 45 162 81 0 0 := X 81 81 81 p3542 p3542
lemma p3544 : Aug 12 45 45 243 0 0 0 := X 0 81 162 p3542 p3543
lemma p3545 : Aug 1 4 46 0 24 40 0 := matrix_leaf (by decide)
lemma p3546 : Aug 2 3 6 0 6 0 4 := X 6 0 0 p674 p674
lemma p3547 : Aug 3 4 11 0 5 10 7 := Z 7 0 0 p1231 p1399
lemma p3548 : Aug 1 3 12 0 12 0 2 := matrix_leaf (by decide)
lemma p3549 : Aug 2 3 12 0 12 0 4 := X 12 0 0 p3548 p3548
lemma p3550 : Aug 3 4 12 3 3 9 4 := Y 9 0 3 (U p3549) (U p162)
lemma p3551 : Aug 3 4 23 3 8 19 4 := Z 4 0 3 p3547 p3550
lemma p3552 : Aug 1 3 11 0 11 0 2 := matrix_leaf (by decide)
lemma p3553 : Aug 2 3 11 0 11 0 4 := X 11 0 0 p3552 p3552
lemma p3554 : Aug 2 3 11 2 9 3 1 := Z 1 1 1 p467 p742
lemma p3555 : Aug 3 4 11 2 3 9 5 := Y 9 0 2 (U p3553) (U p3554)
lemma p3556 : Aug 3 4 6 1 3 4 6 := Z 6 0 1 (V p822) (V p117)
lemma p3557 : Aug 3 4 12 2 6 8 5 := Z 5 1 1 p3556 p3556
lemma p3558 : Aug 3 4 23 4 9 17 3 := Z 3 2 2 p3555 p3557
lemma p3559 : Aug 3 4 46 7 17 36 0 := Z 0 3 4 p3551 p3558
lemma p3560 : Aug 4 4 46 7 17 76 0 := X 17 0 7 p3545 p3559
lemma p3561 : Aug 1 3 11 0 0 0 3 := matrix_leaf (by decide)
lemma p3562 : Aug 1 3 11 0 0 11 0 := matrix_leaf (by decide)
lemma p3563 : Aug 2 3 11 0 0 11 3 := X 0 0 0 p3561 p3562
lemma p3564 : Aug 2 3 23 1 3 20 2 := Z 2 0 1 p3563 p1098
lemma p3565 : Aug 3 4 23 2 40 2 4 := Y 2 1 1 (U p3564) (U p3564)
lemma p3566 : Aug 1 2 11 0 10 1 1 := matrix_leaf (by decide)
lemma p3567 : Aug 2 3 11 0 2 10 3 := Y 10 0 0 (U p3566) p3506
lemma p3568 : Aug 2 3 23 1 5 19 2 := Z 2 0 1 p3567 p1098
lemma p3569 : Aug 3 4 23 4 37 2 2 := Y 2 1 3 (U p3568) (U p775)
lemma p3570 : Aug 3 4 46 6 77 4 0 := Z 0 2 4 p3565 p3569
lemma p3571 : Aug 4 7 46 13 21 70 0 := Y 70 6 7 (U p3570) p3560
lemma p3572 : Aug 4 11 46 20 38 63 0 := Y 63 7 13 p3560 p3571
lemma p3573 : Aug 1 12 46 0 72 40 0 := matrix_leaf (by decide)
lemma p3574 : Aug 3 5 23 4 14 19 4 := Y 19 2 2 (U p3514) p3515
lemma p3575 : Aug 1 5 23 0 23 0 4 := matrix_leaf (by decide)
lemma p3576 : Aug 2 2 23 2 3 18 0 := Z 0 1 1 p782 p1089
lemma p3577 : Aug 1 2 23 0 20 13 0 := matrix_leaf (by decide)
lemma p3578 : Aug 2 3 23 2 16 18 0 := Y 18 0 2 (U p3577) p3576
lemma p3579 : Aug 2 5 23 4 19 16 0 := Y 16 2 2 p3576 p3578
lemma p3580 : Aug 3 5 23 4 19 16 4 := X 19 0 4 p3575 p3579
lemma p3581 : Aug 3 5 46 8 33 35 0 := Z 0 4 4 p3574 p3580
lemma p3582 : Aug 3 3 11 0 0 11 6 := X 0 0 0 p3561 p3563
lemma p3583 : Aug 3 3 6 0 0 6 6 := X 0 0 0 p3309 p2902
lemma p3584 : Aug 3 3 12 0 1 11 6 := Z 6 0 0 p3583 p1756
lemma p3585 : Aug 3 3 23 0 1 22 6 := Z 6 0 0 p3582 p3584
lemma p3586 : Aug 2 3 6 3 3 1 0 := Z 0 0 3 p138 p510
lemma p3587 : Aug 3 4 6 3 1 3 4 := Y 3 0 3 (U p3546) (U p3586)
lemma p3588 : Aug 3 4 11 3 4 7 4 := Z 4 0 3 p1231 p3587
lemma p3589 : Aug 3 4 23 6 7 16 1 := Z 1 3 3 p3588 p3550
lemma p3590 : Aug 3 7 23 6 8 16 7 := Y 16 0 6 p3585 p3589
lemma p3591 : Aug 3 3 11 0 1 10 6 := Z 6 0 0 p1163 p1756
lemma p3592 : Aug 3 3 23 0 2 21 6 := Z 6 0 0 p3591 p3584
lemma p3593 : Aug 3 4 12 4 4 7 3 := Z 3 1 3 p3556 p3587
lemma p3594 : Aug 3 4 23 7 8 14 0 := Z 0 3 4 p3588 p3593
lemma p3595 : Aug 3 7 23 7 10 14 6 := Y 14 0 7 p3592 p3594
lemma p3596 : Aug 3 7 46 13 18 30 0 := Z 0 6 7 p3590 p3595
lemma p3597 : Aug 3 12 46 21 51 22 0 := Y 22 8 13 p3581 p3596
lemma p3598 : Aug 4 12 46 21 51 62 0 := X 51 0 21 p3573 p3597
lemma p3599 : Aug 4 23 46 41 89 42 0 := Y 42 20 21 p3572 p3598
lemma p3600 : Aug 2 2 12 0 1 11 2 := Z 2 0 0 p3333 p783
lemma p3601 : Aug 2 2 23 0 2 21 2 := Z 2 0 0 p3506 p3600
lemma p3602 : Aug 2 4 23 1 4 20 3 := Y 20 0 1 p3601 p3507
lemma p3603 : Aug 4 4 23 2 3 40 6 := X 3 1 1 p3602 p3602
lemma p3604 : Aug 2 4 23 2 6 18 2 := Y 18 1 1 p3531 p3531
lemma p3605 : Aug 2 4 23 4 4 17 0 := Y 17 2 2 p785 p785
lemma p3606 : Aug 4 4 23 6 2 35 2 := X 2 2 4 p3604 p3605
lemma p3607 : Aug 4 4 46 8 5 75 0 := Z 0 2 6 p3603 p3606
lemma p3608 : Aug 4 8 46 15 22 68 0 := Y 68 7 8 p3560 p3607
lemma p3609 : Aug 4 12 46 22 39 61 0 := Y 61 7 15 p3560 p3608
lemma p3610 : Aug 4 23 46 42 77 41 0 := Y 41 20 22 p3572 p3609
lemma p3611 : Aug 4 46 46 83 166 0 0 := Y 0 41 42 p3599 p3610
lemma p3612 : Aug 8 46 46 166 83 0 0 := X 83 83 83 p3611 p3611
lemma p3613 : Aug 12 46 46 249 0 0 0 := X 0 83 166 p3611 p3612
lemma p3614 : Aug 5 5 12 2 26 26 0 := Z 0 1 1 p3459 (U p3459)
lemma p3615 : Aug 5 6 10 2 26 2 12 := Z 12 1 1 (V (U p1220)) p1696
lemma p3616 : Aug 5 10 12 4 52 24 0 := Z 0 2 2 (V p3615) (V p3615)
lemma p3617 : Aug 5 12 15 6 78 0 22 := Z 22 2 4 (V p3614) (V p3616)
lemma p3618 : Aug 6 10 10 4 4 24 24 := Z 24 2 2 (V (U p3615)) (V (U p3615))
lemma p3619 : Aug 10 10 12 8 48 48 0 := Z 0 4 4 (V (U p3618)) (V (U p3618))
lemma p3620 : Aug 10 12 15 12 72 0 44 := Z 44 4 8 (V (U p3616)) (V p3619)
lemma p3621 : Aug 12 15 15 18 0 66 66 := Z 66 6 12 (V (U p3617)) (V (U p3620))
lemma p3622 : Aug 12 15 20 24 0 88 60 := Z 60 12 12 (V (U p3620)) (V (U p3620))
lemma p3623 : Aug 12 15 35 42 0 154 42 := Z 42 18 24 p3621 p3622
lemma p3624 : Aug 10 12 20 16 96 0 40 := Z 40 8 8 (V p3619) (V p3619)
lemma p3625 : Aug 12 20 20 32 0 80 80 := Z 80 16 16 (V (U p3624)) (V (U p3624))
lemma p3626 : Aug 12 20 35 56 0 140 56 := Z 56 24 32 (V p3622) p3625
lemma p3627 : Aug 12 35 35 98 0 98 98 := Z 98 42 56 (V p3623) (V p3626)
lemma p3628 : Aug 12 35 70 196 0 196 0 := Z 0 98 98 p3627 p3627
lemma p3629 : Aug 12 70 70 392 0 0 0 := Z 0 196 196 (V p3628) (V p3628)
lemma p3630 : Aug 4 6 8 0 24 4 9 := Z 9 0 0 (V (U p1263)) (V (U p1263))
lemma p3631 : Aug 6 8 8 0 4 21 24 := Z 24 0 0 (V (U p1140)) (V (U p3630))
lemma p3632 : Aug 6 8 8 4 0 18 20 := Z 20 2 2 (V (U p1230)) (V (U p1230))
lemma p3633 : Aug 8 8 12 4 41 42 0 := Z 0 0 4 (V (U p3631)) (U (V (U p3632)))
lemma p3634 : Aug 8 8 12 8 33 37 0 := Z 0 4 4 (V (U p1204)) (V (U p2121))
lemma p3635 : Aug 8 12 16 12 75 0 33 := Z 33 4 8 (V (U p3633)) (V p3634)
lemma p3636 : Aug 4 6 8 2 24 0 8 := Z 8 1 1 (V (U p1202)) (V (U p1202))
lemma p3637 : Aug 5 6 8 1 25 3 10 := Z 10 0 1 (V (U p2336)) (V (U p1232))
lemma p3638 : Aug 6 8 9 3 3 18 23 := Z 23 2 1 (V (U p3636)) (V (U p3637))
lemma p3639 : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U p699)) (V (U p494))
lemma p3640 : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U p929)) (V (U p3639))
lemma p3641 : Aug 4 6 8 2 16 0 12 := Z 12 1 1 (V p3640) (V p3640)
lemma p3642 : Aug 4 5 6 1 15 7 2 := Z 2 0 1 (V (U p1328)) (V (U p469))
lemma p3643 : Aug 5 6 8 1 17 3 15 := Z 15 0 1 (V (U p2010)) (V (U p3642))
lemma p3644 : Aug 6 8 9 3 3 27 15 := Z 15 2 1 (V (U p3641)) (V (U p3643))
lemma p3645 : Aug 8 9 12 6 45 38 0 := Z 0 3 3 (V (U p3638)) (V (U p3644))
lemma p3646 : Aug 5 6 8 3 18 2 11 := Z 11 1 2 (V (U p3486)) (V (U p1365))
lemma p3647 : Aug 6 8 9 3 4 23 18 := Z 18 0 3 (V (U p1264)) (V (U p3646))
lemma p3648 : Aug 8 9 12 7 44 36 0 := Z 0 3 4 (V (U p3647)) (V (U p1332))
lemma p3649 : Aug 9 12 16 13 74 0 38 := Z 38 6 7 (V (U p3645)) (V (U p3648))
lemma p3650 : Aug 12 16 17 25 0 71 62 := Z 62 12 13 (V (U p3635)) (V (U p3649))
lemma p3651 : Aug 4 6 8 0 25 2 10 := Z 10 0 0 (V (U p3423)) (V (U p1178))
lemma p3652 : Aug 6 8 8 0 4 20 25 := Z 25 0 0 (V (U p3651)) (V (U p3651))
lemma p3653 : Aug 8 8 12 4 40 43 0 := Z 0 0 4 (V (U p3652)) (U (V (U p3632)))
lemma p3654 : Aug 8 12 17 10 88 0 34 := Z 34 4 6 (V (U p3653)) (V p3645)
lemma p3655 : Aug 4 4 6 0 8 16 0 := Z 0 0 0 (V (U p1177)) (V (U p1177))
lemma p3656 : Aug 4 6 7 0 28 0 8 := Z 8 0 0 (V (U p1460)) (V (U p3655))
lemma p3657 : Aug 3 5 6 0 6 12 2 := Z 2 0 0 (V (U p507)) (V (U p507))
lemma p3658 : Aug 4 5 6 1 5 15 2 := Z 2 1 0 (V (U p1357)) (V p1722)
lemma p3659 : Aug 5 6 7 1 27 4 5 := Z 5 0 1 (V (U p3657)) (V (U p3658))
lemma p3660 : Aug 6 7 9 1 4 13 27 := Z 27 0 1 (V (U p3656)) (V (U p3659))
lemma p3661 : Aug 3 3 5 2 2 7 0 := Z 0 2 0 (V (U p121)) (V p506)
lemma p3662 : Aug 3 5 9 3 27 0 1 := Z 1 2 1 (V (U p3661)) p1836
lemma p3663 : Aug 3 6 9 3 35 0 1 := Y 0 0 3 (U p1869) p3662
lemma p3664 : Aug 2 3 4 0 12 0 0 := Z 0 0 0 (V (U p720)) (V (U p720))
lemma p3665 : Aug 3 4 4 0 0 0 12 := Z 12 0 0 (V (U p3664)) (V (U p3664))
lemma p3666 : Aug 2 3 4 0 0 0 6 := Z 6 0 0 (V p720) (V p720)
lemma p3667 : Aug 3 4 6 1 5 10 1 := Z 1 0 1 (V p1510) (V (U p827))
lemma p3668 : Aug 4 5 6 1 19 5 1 := Y 5 0 1 (U p1819) (U p3667)
lemma p3669 : Aug 4 6 9 1 37 1 5 := Z 5 0 1 (V (U p1596)) (V p3668)
lemma p3670 : Aug 6 7 9 4 1 34 6 := Y 34 3 1 (U p3663) (U p3669)
lemma p3671 : Aug 7 9 12 5 47 33 0 := Z 0 1 4 (V (U p3660)) (V (U p3670))
lemma p3672 : Aug 9 10 12 2 58 50 0 := Z 0 1 1 (V (U p3012)) (V (U p3012))
lemma p3673 : Aug 9 12 17 7 91 0 45 := Z 45 5 2 (V (U p3671)) (V p3672)
lemma p3674 : Aug 12 17 17 17 0 79 81 := Z 81 10 7 (V (U p3654)) (V (U p3673))
lemma p3675 : Aug 12 17 33 42 0 143 54 := Z 54 25 17 (V p3650) (V p3674)
lemma p3676 : Aug 5 6 8 1 21 1 14 := Z 14 0 1 (V (U p1390)) (V (U p1167))
lemma p3677 : Aug 6 8 9 2 3 24 20 := Z 20 1 1 (V (U p3424)) (V (U p3676))
lemma p3678 : Aug 6 8 9 3 2 21 21 := Z 21 0 3 (V (U p1140)) (V (U p1394))
lemma p3679 : Aug 8 9 12 5 45 41 0 := Z 0 2 3 (V (U p3677)) (V (U p3678))
lemma p3680 : Aug 4 6 8 1 18 0 13 := Z 13 0 1 (V p1178) (V p3640)
lemma p3681 : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma p3682 : Aug 3 3 4 0 3 4 4 := Z 4 0 0 (V (U p3681)) p125
lemma p3683 : Aug 3 4 5 0 3 8 4 := Z 4 0 0 (V (U p460)) (V p3682)
lemma p3684 : Aug 4 5 6 1 14 8 2 := Z 2 0 1 (V (U p3683)) (V (U p469))
lemma p3685 : Aug 5 6 8 2 17 3 13 := Z 13 1 1 (V (U p3684)) (V (U p1167))
lemma p3686 : Aug 6 8 9 3 3 26 16 := Z 16 1 2 (V (U p3680)) (V (U p3685))
lemma p3687 : Aug 8 9 12 6 44 39 0 := Z 0 3 3 (V (U p3638)) (V (U p3686))
lemma p3688 : Aug 9 12 16 11 80 0 39 := Z 39 5 6 (V (U p3679)) (V (U p3687))
lemma p3689 : Aug 12 16 18 22 0 78 69 := Z 69 11 11 (V (U p3688)) (V (U p3688))
lemma p3690 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U p1796)) (V (U p1796))
lemma p3691 : Aug 3 6 9 0 28 4 6 := Z 6 0 0 (V p1470) (V p3690)
lemma p3692 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V p25) p834
lemma p3693 : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U p930)) p931
lemma p3694 : Aug 4 4 6 0 2 13 6 := Z 6 0 0 (V (U p1197)) (V p1201)
lemma p3695 : Aug 4 6 6 0 3 9 13 := Z 13 0 0 (V (U p3693)) (V p3694)
lemma p3696 : Aug 6 6 6 0 3 14 19 := X 3 0 0 p1752 p3695
lemma p3697 : Aug 6 6 9 0 5 28 14 := Z 14 0 0 (V (U p1801)) (V p3696)
lemma p3698 : Aug 6 9 9 0 9 20 28 := Z 28 0 0 (V (U p3691)) (V p3697)
lemma p3699 : Aug 3 5 6 5 5 3 0 := Z 0 2 3 (V p593) (V (U p583))
lemma p3700 : Aug 3 6 9 6 16 0 2 := Z 2 1 5 (V p1161) (V p3699)
lemma p3701 : Aug 6 9 9 9 0 13 19 := Y 13 6 3 (U p3700) p1411
lemma p3702 : Aug 9 9 12 9 39 41 0 := Z 0 0 9 (V (U p3698)) (U (V (U p3701)))
lemma p3703 : Aug 9 12 17 14 80 0 36 := Z 36 5 9 (V (U p3679)) (V p3702)
lemma p3704 : Aug 12 17 18 28 0 72 66 := Z 66 14 14 (V (U p3703)) (V (U p3703))
lemma p3705 : Aug 12 18 33 50 0 135 50 := Z 50 22 28 (V p3689) (V p3704)
lemma p3706 : Aug 12 33 35 92 0 104 93 := Z 93 42 50 (V p3675) (V p3705)
lemma p3707 : Aug 6 6 9 3 3 22 13 := Z 13 2 1 (V (U p1347)) (V (U p1696))
lemma p3708 : Aug 2 4 6 0 13 4 1 := Z 1 0 0 (V (U p174)) (V p494)
lemma p3709 : Aug 4 6 6 1 13 1 12 := Z 12 0 1 (V (U p3708)) (V p1202)
lemma p3710 : Aug 5 6 6 2 12 2 13 := Z 13 1 1 (V (U p1349)) (V (U p1349))
lemma p3711 : Aug 6 6 9 3 3 25 11 := Z 11 1 2 (V (U p3709)) (V (U p3710))
lemma p3712 : Aug 6 9 12 6 47 24 0 := Z 0 3 3 (V (U p3707)) (V (U p3711))
lemma p3713 : Aug 4 5 10 0 25 20 0 := Z 0 0 0 (V p1243) (V p1552)
lemma p3714 : Aug 4 10 10 0 50 0 20 := Z 20 0 0 (V p3713) (V p3713)
lemma p3715 : Aug 2 5 10 0 25 10 0 := Z 0 0 0 (V p1155) (V p916)
lemma p3716 : Aug 2 10 10 0 50 0 10 := Z 10 0 0 (V p3715) (V p3715)
lemma p3717 : Aug 1 10 10 0 50 0 5 := matrix_leaf (by decide)
lemma p3718 : Aug 2 4 10 0 22 9 0 := Z 0 0 0 p865 p1135
lemma p3719 : Aug 2 4 6 0 10 1 4 := Z 4 0 0 (V p216) (V p149)
lemma p3720 : Aug 2 6 10 0 28 9 1 := Z 1 0 0 (V p3719) (V p1269)
lemma p3721 : Aug 2 10 10 0 50 1 9 := Z 9 0 0 (V p3718) (V p3720)
lemma p3722 : Aug 3 10 10 0 50 1 14 := X 50 0 0 p3717 p3721
lemma p3723 : Aug 5 10 10 0 50 1 24 := X 50 0 0 p3716 p3722
lemma p3724 : Aug 9 10 10 0 50 1 44 := X 50 0 0 p3714 p3723
lemma p3725 : Aug 9 10 12 1 59 52 0 := Z 0 1 0 (V (U p2951)) (V p3724)
lemma p3726 : Aug 9 12 16 7 83 0 46 := Z 46 6 1 (V (U p3712)) (V p3725)
lemma p3727 : Aug 12 16 18 14 0 92 76 := Z 76 7 7 (V (U p3726)) (V (U p3726))
lemma p3728 : Aug 4 6 7 1 16 2 11 := Z 11 0 1 (V (U p927)) (V p1363)
lemma p3729 : Aug 5 6 7 2 15 2 13 := Z 13 1 1 (V (U p1349)) (V (U p1167))
lemma p3730 : Aug 6 7 9 3 4 24 14 := Z 14 1 2 (V (U p3728)) (V (U p3729))
lemma p3731 : Aug 7 9 12 7 46 28 0 := Z 0 3 4 (V (U p3730)) (V (U p1222))
lemma p3732 : Aug 9 12 17 8 87 0 45 := Z 45 7 1 (V (U p3731)) (V p3725)
lemma p3733 : Aug 12 17 18 16 0 90 79 := Z 79 8 8 (V (U p3732)) (V (U p3732))
lemma p3734 : Aug 12 18 33 30 0 155 76 := Z 76 14 16 (V p3727) (V p3733)
lemma p3735 : Aug 6 6 8 0 2 22 18 := Z 18 0 0 (V (U p1270)) (V (U p1270))
lemma p3736 : Aug 6 8 9 0 3 27 22 := Z 22 0 0 (V (U p2816)) (V p3735)
lemma p3737 : Aug 2 5 8 3 0 5 2 := Z 2 1 2 (V p1218) (V p1635)
lemma p3738 : Aug 3 4 4 0 12 0 3 := Z 3 0 0 (V (U p497)) (V (U p497))
lemma p3739 : Aug 3 4 8 0 20 3 3 := Z 3 0 0 p1525 p3738
lemma p3740 : Aug 4 5 8 0 3 20 6 := Y 20 0 0 (U p2687) (U p3739)
lemma p3741 : Aug 5 6 8 3 25 0 8 := Y 0 3 0 (U p3737) (U p3740)
lemma p3742 : Aug 6 8 9 3 0 18 25 := Z 25 0 3 (V (U p1179)) (V (U p3741))
lemma p3743 : Aug 8 9 12 3 45 47 0 := Z 0 0 3 (V (U p3736)) (V (U p3742))
lemma p3744 : Aug 9 12 16 15 75 0 33 := Z 33 3 12 (V (U p3743)) (V (U p3479))
lemma p3745 : Aug 12 16 18 30 0 66 60 := Z 60 15 15 (V (U p3744)) (V (U p3744))
lemma p3746 : Aug 4 6 8 4 20 4 3 := Z 3 2 2 (V (U p3440)) (V (U p3440))
lemma p3747 : Aug 5 6 8 4 20 4 6 := Z 6 2 2 (V (U p1284)) (V (U p1284))
lemma p3748 : Aug 6 8 9 8 8 9 16 := Z 16 4 4 (V (U p3746)) (V (U p3747))
lemma p3749 : Aug 4 6 8 4 12 4 7 := Z 7 2 2 (V p3472) (V p3472)
lemma p3750 : Aug 5 6 8 4 12 4 11 := Z 11 2 2 (V (U p3442)) (V (U p3442))
lemma p3751 : Aug 6 8 9 8 8 18 8 := Z 8 4 4 (V (U p3749)) (V (U p3750))
lemma p3752 : Aug 8 9 12 16 27 24 0 := Z 0 8 8 (V (U p3748)) (V (U p3751))
lemma p3753 : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U p506)) (V (U p826))
lemma p3754 : Aug 3 3 6 0 5 9 2 := Z 2 0 0 (V p506) (U (V (U p125)))
lemma p3755 : Aug 3 6 6 0 20 3 5 := Z 5 0 0 (V (U p3754)) (V (U p3753))
lemma p3756 : Aug 3 6 9 0 31 4 5 := Z 5 0 0 (V (U p3753)) p3755
lemma p3757 : Aug 4 6 6 0 12 2 14 := Z 14 0 0 (V (U p1252)) (V (U p1252))
lemma p3758 : Aug 2 4 4 0 4 0 6 := Z 6 0 0 (V p493) (V p493)
lemma p3759 : Aug 4 4 5 0 2 13 4 := Z 4 0 0 (V (U p3758)) (V (U p2492))
lemma p3760 : Aug 4 5 6 0 17 8 2 := Z 2 0 0 (V (U p1180)) (V (U p3759))
lemma p3761 : Aug 5 6 6 0 12 3 17 := Z 17 0 0 (V (U p2353)) (V (U p3760))
lemma p3762 : Aug 6 6 9 0 5 31 12 := Z 12 0 0 (V (U p3757)) (V (U p3761))
lemma p3763 : Aug 6 9 9 0 9 17 31 := Z 31 0 0 (V (U p3756)) (V p3762)
lemma p3764 : Aug 2 3 5 2 7 0 0 := Z 0 0 2 (V (U p55)) p885
lemma p3765 : Aug 3 3 5 3 0 6 0 := Z 0 0 3 (V (U p581)) (V p582)
lemma p3766 : Aug 3 5 5 5 0 0 4 := Z 4 2 3 (V (U p3764)) (V p3765)
lemma p3767 : Aug 5 5 6 5 7 9 0 := Z 0 0 5 (V (U p508)) (U (V (U p3766)))
lemma p3768 : Aug 5 6 9 8 18 0 4 := Z 4 3 5 (V (U p1393)) (V (U p3767))
lemma p3769 : Aug 6 9 9 9 0 15 17 := Z 17 1 8 (V (U p3010)) (V (U p3768))
lemma p3770 : Aug 9 9 12 9 34 46 0 := Z 0 0 9 (V (U p3763)) (U (V (U p3769)))
lemma p3771 : Aug 9 12 17 25 70 0 18 := Z 18 16 9 (V (U p3752)) (V (U p3770))
lemma p3772 : Aug 12 17 18 33 0 63 62 := Z 62 8 25 (V (U p3732)) (V (U p3771))
lemma p3773 : Aug 12 18 33 63 0 122 33 := Z 33 30 33 (V p3745) (V p3772)
lemma p3774 : Aug 12 33 36 93 0 109 92 := Z 92 30 63 (V p3734) (V p3773)
lemma p3775 : Aug 12 33 71 185 0 213 0 := Z 0 92 93 p3706 p3774
lemma p3776 : Aug 3 5 10 0 25 3 6 := Z 6 0 0 p2330 p1401
lemma p3777 : Aug 5 5 10 0 3 25 11 := Y 25 0 0 (U p1652) (U p3776)
lemma p3778 : Aug 5 9 10 0 3 25 21 := Y 25 0 0 (U p2999) p3777
lemma p3779 : Aug 3 5 9 0 0 18 5 := Z 5 0 0 (V p1388) (V p3005)
lemma p3780 : Aug 3 5 9 0 3 18 4 := Z 4 0 0 (V p1451) p1758
lemma p3781 : Aug 3 9 10 0 3 9 18 := Z 18 0 0 (V p3779) (V p3780)
lemma p3782 : Aug 4 4 9 1 0 12 9 := Z 9 0 1 p1120 p702
lemma p3783 : Aug 4 4 6 0 0 15 6 := Z 6 0 0 (V (U p1200)) (V p1120)
lemma p3784 : Aug 1 2 3 0 1 0 2 := matrix_leaf (by decide)
lemma p3785 : Aug 2 3 4 1 3 4 0 := Z 0 0 1 (V (U p3784)) (V p107)
lemma p3786 : Aug 2 4 5 1 6 0 4 := Z 4 0 1 (V p930) (V p3785)
lemma p3787 : Aug 4 5 6 2 0 13 5 := Z 5 1 1 (V (U p3786)) (V p702)
lemma p3788 : Aug 4 6 9 2 0 11 13 := Z 13 0 2 (V p3783) (V p3787)
lemma p3789 : Aug 4 9 10 3 0 22 10 := Z 10 1 2 (V p3782) (V p3788)
lemma p3790 : Aug 7 9 10 3 0 31 28 := X 0 0 3 p3781 p3789
lemma p3791 : Aug 9 10 12 3 56 49 0 := Z 0 0 3 (V (U p3778)) (V (U p3790))
lemma p3792 : Aug 9 12 17 8 89 0 44 := Z 44 5 3 (V (U p3671)) (V p3791)
lemma p3793 : Aug 8 9 12 4 45 44 0 := Z 0 2 2 (V (U p1184)) (V (U p2173))
lemma p3794 : Aug 2 6 9 3 18 0 3 := Z 3 1 2 (V p1272) (V p2075)
lemma p3795 : Aug 2 4 7 3 0 4 1 := Z 1 1 2 (V p942) p1634
lemma p3796 : Aug 2 5 7 3 0 4 2 := Z 2 1 2 (V p1874) (V p1635)
lemma p3797 : Aug 2 7 9 6 0 3 1 := Z 1 3 3 (V p3795) (V p3796)
lemma p3798 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 p451 p1541
lemma p3799 : Aug 4 7 8 0 3 12 16 := Y 12 0 0 (U p3798) p2690
lemma p3800 : Aug 4 7 9 0 6 12 16 := Z 16 0 0 (V (U p2662)) p3799
lemma p3801 : Aug 6 7 9 6 0 15 17 := X 0 6 0 p3797 p3800
lemma p3802 : Aug 6 9 9 9 0 12 20 := Y 12 3 6 (U p3794) p3801
lemma p3803 : Aug 9 9 12 9 40 40 0 := Z 0 0 9 (V (U p3698)) (U (V (U p3802)))
lemma p3804 : Aug 9 12 17 13 84 0 36 := Z 36 4 9 (V (U p3793)) (V p3803)
lemma p3805 : Aug 12 17 18 21 0 80 76 := Z 76 8 13 (V (U p3792)) (V (U p3804))
lemma p3806 : Aug 6 8 10 3 4 25 19 := Z 19 1 2 (V (U p3676)) (V (U p1331))
lemma p3807 : Aug 4 6 8 1 22 0 11 := Z 11 0 1 (V p1139) (V p933)
lemma p3808 : Aug 6 8 10 4 3 23 19 := Z 19 1 3 (V (U p3807)) (V p1474)
lemma p3809 : Aug 8 10 12 7 48 38 0 := Z 0 3 4 (V (U p3806)) (V (U p3808))
lemma p3810 : Aug 8 12 18 11 90 0 34 := Z 34 4 7 (V (U p3633)) (V p3809)
lemma p3811 : Aug 5 6 10 1 29 1 13 := Z 13 1 0 (V (U p1220)) p1528
lemma p3812 : Aug 3 5 6 1 10 6 3 := Z 3 0 1 (V (U p643)) (V (U p126))
lemma p3813 : Aug 5 6 6 1 15 5 10 := Z 10 0 1 (V (U p1800)) (V (U p3812))
lemma p3814 : Aug 5 6 10 1 29 6 10 := Z 10 0 1 (V (U p2336)) p3813
lemma p3815 : Aug 6 10 10 2 7 23 28 := Z 28 1 1 (V (U p3811)) (V (U p3814))
lemma p3816 : Aug 5 6 10 6 24 1 6 := Z 6 3 3 (V (U p1393)) p1419
lemma p3817 : Aug 6 10 10 7 2 19 23 := Z 23 1 6 (V (U p3811)) (V (U p3816))
lemma p3818 : Aug 10 10 12 9 46 47 0 := Z 0 2 7 (V (U p3815)) (U (V (U p3817)))
lemma p3819 : Aug 10 12 18 16 85 0 39 := Z 39 7 9 (V (U p3809)) (V (U p3818))
lemma p3820 : Aug 12 18 18 27 0 73 74 := Z 74 11 16 (V (U p3810)) (V (U p3819))
lemma p3821 : Aug 12 18 35 48 0 149 53 := Z 53 21 27 (V p3805) p3820
lemma p3822 : Aug 5 6 6 0 18 3 12 := Z 12 0 0 (V (U p1418)) (V (U p1319))
lemma p3823 : Aug 5 6 10 0 30 5 12 := Z 12 0 0 (V (U p1319)) p3822
lemma p3824 : Aug 6 10 10 1 6 25 29 := Z 29 0 1 (V (U p3823)) (V (U p3811))
lemma p3825 : Aug 5 6 6 3 15 0 10 := Z 10 1 2 (V (U p1689)) (V (U p1330))
lemma p3826 : Aug 5 6 10 5 25 0 8 := Z 8 2 3 (V (U p1330)) p3825
lemma p3827 : Aug 6 10 10 6 1 21 24 := Z 24 1 5 (V (U p3811)) (V (U p3826))
lemma p3828 : Aug 10 10 12 7 49 50 0 := Z 0 1 6 (V (U p3824)) (U (V (U p3827)))
lemma p3829 : Aug 10 12 15 11 74 0 45 := Z 45 4 7 (V (U p3616)) (V (U p3828))
lemma p3830 : Aug 12 15 20 22 0 90 63 := Z 63 11 11 (V (U p3829)) (V (U p3829))
lemma p3831 : Aug 12 20 35 54 0 143 58 := Z 58 22 32 (V p3830) p3625
lemma p3832 : Aug 12 35 38 102 0 111 95 := Z 95 48 54 (V p3821) (V p3831)
lemma p3833 : Aug 6 8 9 0 0 27 24 := Z 24 0 0 (V (U p1140)) (V (U p1391))
lemma p3834 : Aug 8 9 12 0 54 48 0 := Z 0 0 0 (V (U p3833)) (V (U p3833))
lemma p3835 : Aug 8 12 18 4 99 0 44 := Z 44 0 4 (V p3834) (V p3793)
lemma p3836 : Aug 3 4 6 2 10 5 0 := Z 0 0 2 (V (U p824)) (V (U p667))
lemma p3837 : Aug 4 6 6 3 12 0 9 := Z 9 1 2 (V (U p1161)) (V (U p3836))
lemma p3838 : Aug 6 6 8 3 1 22 12 := Z 12 0 3 (V (U p1748)) (V (U p3837))
lemma p3839 : Aug 6 8 10 3 3 22 22 := Z 22 0 3 (V (U p3651)) (V p3838)
lemma p3840 : Aug 8 10 12 6 49 40 0 := Z 0 3 3 (V (U p3839)) (V (U p1275))
lemma p3841 : Aug 4 6 10 2 27 1 9 := Z 9 1 1 (V (U p933)) p1375
lemma p3842 : Aug 6 6 10 2 3 27 14 := Z 14 1 1 (V (U p1350)) (V (U p1696))
lemma p3843 : Aug 6 10 10 4 4 23 25 := Z 25 2 2 (V (U p3841)) (V p3842)
lemma p3844 : Aug 10 10 12 8 47 49 0 := Z 0 4 4 (V (U p3843)) (V (U p3618))
lemma p3845 : Aug 10 12 18 14 89 0 41 := Z 41 6 8 (V (U p3840)) (V (U p3844))
lemma p3846 : Aug 12 18 18 18 0 85 85 := Z 85 4 14 (V (U p3835)) (V (U p3845))
lemma p3847 : Aug 4 6 8 3 20 0 8 := Z 8 1 2 (V (U p933)) (V p1472)
lemma p3848 : Aug 6 8 8 4 0 19 19 := Z 19 1 3 (V (U p3807)) (V (U p3847))
lemma p3849 : Aug 8 8 12 4 39 44 0 := Z 0 0 4 (V (U p3652)) (V (U p3848))
lemma p3850 : Aug 4 6 8 2 19 2 9 := Z 9 1 1 (V p1526) (V (U p933))
lemma p3851 : Aug 6 6 8 2 3 19 15 := Z 15 1 1 (V (U p1375)) (V (U p829))
lemma p3852 : Aug 6 8 10 4 5 24 17 := Z 17 2 2 (V (U p3850)) (V p3851)
lemma p3853 : Aug 4 5 6 4 8 6 1 := Z 1 2 2 (V (U p109)) (V (U p109))
lemma p3854 : Aug 5 6 8 4 18 3 8 := Z 8 0 4 (V (U p1319)) (V (U p3853))
lemma p3855 : Aug 6 8 10 5 4 22 17 := Z 17 1 4 (V (U p3676)) (V (U p3854))
lemma p3856 : Aug 8 10 12 9 46 34 0 := Z 0 4 5 (V (U p3852)) (V (U p3855))
lemma p3857 : Aug 8 12 18 13 90 0 30 := Z 30 4 9 (V (U p3849)) (V p3856)
lemma p3858 : Aug 12 18 18 27 0 71 76 := Z 76 13 14 (V (U p3857)) (V (U p3845))
lemma p3859 : Aug 12 18 36 45 0 156 58 := Z 58 18 27 p3846 p3858
lemma p3860 : Aug 12 18 20 32 0 78 69 := Z 69 16 16 (V (U p3819)) (V (U p3819))
lemma p3861 : Aug 6 8 10 4 4 21 20 := Z 20 2 2 (V (U p3008)) (V (U p1233))
lemma p3862 : Aug 6 8 10 4 4 26 16 := Z 16 2 2 (V (U p1437)) (V (U p1437))
lemma p3863 : Aug 8 10 12 8 47 36 0 := Z 0 4 4 (V (U p3861)) (V (U p3862))
lemma p3864 : Aug 10 12 18 17 83 0 38 := Z 38 8 9 (V (U p3863)) (V (U p3818))
lemma p3865 : Aug 12 18 20 34 0 76 66 := Z 66 17 17 (V (U p3864)) (V (U p3864))
lemma p3866 : Aug 12 20 36 66 0 135 44 := Z 44 32 34 (V p3860) (V p3865)
lemma p3867 : Aug 12 36 38 111 0 102 90 := Z 90 45 66 (V p3859) (V p3866)
lemma p3868 : Aug 12 38 71 213 0 185 0 := Z 0 102 111 (V p3832) (V p3867)
lemma p3869 : Aug 12 71 71 398 0 0 0 := Z 0 185 213 (V p3775) (V p3868)
lemma p3870 : Aug 5 5 7 1 14 18 0 := Z 0 1 0 (V (U p2175)) (V (U p1174))
lemma p3871 : Aug 5 5 12 1 28 28 0 := Z 0 0 1 (V (U p1174)) (U p3870)
lemma p3872 : Aug 5 6 10 1 27 1 14 := Z 14 0 1 (V p2806) (V p3459)
lemma p3873 : Aug 5 10 12 2 56 27 0 := Z 0 1 1 (V p3872) (V p3811)
lemma p3874 : Aug 5 12 15 3 84 0 26 := Z 26 1 2 (V p3871) (V p3873)
lemma p3875 : Aug 4 6 10 1 28 0 11 := Z 11 0 1 (V p1390) (V p1220)
lemma p3876 : Aug 6 6 10 1 2 28 16 := Z 16 1 0 (V (U p1375)) (V p1529)
lemma p3877 : Aug 6 10 10 2 2 27 27 := Z 27 1 1 (V (U p3875)) (V p3876)
lemma p3878 : Aug 10 10 12 4 54 54 0 := Z 0 2 2 (V (U p3877)) (V (U p3877))
lemma p3879 : Aug 10 12 15 6 81 0 52 := Z 52 2 4 (V (U p3873)) (V p3878)
lemma p3880 : Aug 12 15 15 9 0 78 78 := Z 78 3 6 (V (U p3874)) (V (U p3879))
lemma p3881 : Aug 12 15 20 12 0 104 75 := Z 75 6 6 (V (U p3879)) (V (U p3879))
lemma p3882 : Aug 12 15 35 21 0 182 66 := Z 66 9 12 p3880 p3881
lemma p3883 : Aug 10 12 20 8 108 0 50 := Z 50 4 4 (V p3878) (V p3878)
lemma p3884 : Aug 12 20 20 16 0 100 100 := Z 100 8 8 (V (U p3883)) (V (U p3883))
lemma p3885 : Aug 12 20 35 28 0 175 88 := Z 88 12 16 (V p3881) p3884
lemma p3886 : Aug 12 35 35 49 0 154 154 := Z 154 21 28 (V p3882) (V p3885)
lemma p3887 : Aug 12 35 70 98 0 308 105 := Z 105 49 49 p3886 p3886
lemma p3888 : Aug 12 70 70 196 0 210 210 := Z 210 98 98 (V p3887) (V p3887)
lemma p3889 : Aug 12 35 40 56 0 176 147 := Z 147 28 28 (V p3885) (V p3885)
lemma p3890 : Aug 12 40 70 112 0 294 120 := Z 120 56 56 (V p3889) (V p3889)
lemma p3891 : Aug 12 70 75 210 0 225 196 := Z 196 98 112 (V p3887) (V p3890)
lemma p3892 : Aug 12 70 145 406 0 435 0 := Z 0 196 210 p3888 p3891
lemma p3893 : Aug 5 6 8 0 20 2 16 := Z 16 0 0 (V (U p2010)) (V (U p2010))
lemma p3894 : Aug 6 8 9 0 2 30 20 := Z 20 0 0 (V (U p1433)) (V (U p3893))
lemma p3895 : Aug 8 9 12 2 54 42 0 := Z 0 0 2 (V (U p3894)) (V (U p3009))
lemma p3896 : Aug 8 12 18 8 99 0 36 := Z 36 2 6 (V p3895) (V p3645)
lemma p3897 : Aug 6 9 10 0 0 30 27 := Z 27 0 0 (V (U p2809)) (V (U p2809))
lemma p3898 : Aug 9 10 12 0 60 54 0 := Z 0 0 0 (V (U p3897)) (V (U p3897))
lemma p3899 : Aug 10 12 18 1 106 0 59 := Z 59 0 1 (V (U p3898)) (V (U p3725))
lemma p3900 : Aug 12 18 18 9 0 95 98 := Z 98 8 1 (V (U p3896)) (V (U p3899))
lemma p3901 : Aug 12 18 36 18 0 196 86 := Z 86 9 9 (V p3900) (V p3900)
lemma p3902 : Aug 6 6 9 0 3 27 16 := Z 16 0 0 (V (U p1293)) (V p1339)
lemma p3903 : Aug 6 6 9 3 0 22 15 := Z 15 0 3 (V (U p1301)) (V (U p3825))
lemma p3904 : Aug 6 9 12 3 49 31 0 := Z 0 0 3 (V (U p3902)) (V (U p3903))
lemma p3905 : Aug 9 12 16 5 89 0 47 := Z 47 3 2 (V (U p3904)) (V p3672)
lemma p3906 : Aug 2 5 8 0 0 8 5 := Z 5 0 0 (V p2947) (V p2947)
lemma p3907 : Aug 2 5 8 1 0 7 4 := Z 4 0 1 (V p2947) (V p1218)
lemma p3908 : Aug 2 8 10 1 0 9 7 := Z 7 0 1 (V p3906) (V p3907)
lemma p3909 : Aug 4 10 10 0 50 1 19 := X 50 0 0 p3716 p3721
lemma p3910 : Aug 8 10 10 0 50 1 39 := X 50 0 0 p3714 p3909
lemma p3911 : Aug 8 10 12 1 59 46 0 := Z 0 1 0 (V (U p3908)) (V p3910)
lemma p3912 : Aug 10 12 16 2 92 0 58 := Z 58 1 1 (V (U p3911)) (V (U p3911))
lemma p3913 : Aug 12 16 19 7 0 105 87 := Z 87 5 2 (V (U p3905)) (V (U p3912))
lemma p3914 : Aug 2 5 10 0 0 10 5 := Z 5 0 0 p2948 p2948
lemma p3915 : Aug 2 5 10 1 0 9 4 := Z 4 0 1 p2948 p2175
lemma p3916 : Aug 2 10 10 1 0 9 9 := Z 9 0 1 (V p3914) (V p3915)
lemma p3917 : Aug 5 5 10 0 25 25 0 := Z 0 0 0 (U (V (U p1553))) (V (U p1553))
lemma p3918 : Aug 5 10 10 0 50 0 25 := Z 25 0 0 (V p3917) (V p3917)
lemma p3919 : Aug 10 10 10 0 1 49 50 := Z 50 0 0 (V (U p3918)) (V (U p3723))
lemma p3920 : Aug 10 10 12 1 58 59 0 := Z 0 1 0 (V (U p3916)) (V (U p3919))
lemma p3921 : Aug 10 12 19 2 110 0 58 := Z 58 1 1 (V (U p3725)) (V p3920)
lemma p3922 : Aug 12 19 20 4 0 116 108 := Z 108 2 2 (V (U p3921)) (V (U p3921))
lemma p3923 : Aug 12 19 36 11 0 203 101 := Z 101 7 4 (V p3913) p3922
lemma p3924 : Aug 12 36 37 29 0 187 185 := Z 185 18 11 (V p3901) (V p3923)
lemma p3925 : Aug 4 6 7 0 21 14 0 := Z 0 0 0 (V (U p1408)) (V (U p2884))
lemma p3926 : Aug 4 7 10 0 35 0 14 := Z 14 0 0 (V p490) (V p3925)
lemma p3927 : Aug 2 5 10 3 0 7 2 := Z 2 1 2 p2175 p1636
lemma p3928 : Aug 5 7 10 3 32 0 13 := Y 0 3 0 (U p3927) (U p3777)
lemma p3929 : Aug 7 9 10 3 0 32 27 := Y 32 0 3 (U p3926) (U p3928)
lemma p3930 : Aug 9 10 12 3 57 48 0 := Z 0 0 3 (V (U p3778)) (V (U p3929))
lemma p3931 : Aug 9 12 18 9 95 0 42 := Z 42 6 3 (V (U p3645)) (V p3930)
lemma p3932 : Aug 12 18 18 18 0 84 86 := Z 86 9 9 (V (U p3931)) (V (U p3931))
lemma p3933 : Aug 12 18 36 36 0 168 68 := Z 68 18 18 p3932 p3932
lemma p3934 : Aug 6 8 9 3 4 24 17 := Z 17 1 2 (V (U p1364)) (V (U p1437))
lemma p3935 : Aug 8 9 12 7 45 35 0 := Z 0 3 4 (V (U p3934)) (V (U p1332))
lemma p3936 : Aug 9 12 18 9 93 0 43 := Z 43 7 2 (V (U p3935)) (V p3672)
lemma p3937 : Aug 10 12 18 6 96 0 54 := Z 54 3 3 (V (U p3930)) (V (U p3930))
lemma p3938 : Aug 12 18 19 15 0 97 87 := Z 87 9 6 (V (U p3936)) (V (U p3937))
lemma p3939 : Aug 12 19 36 30 0 174 82 := Z 82 15 15 (V p3938) (V p3938)
lemma p3940 : Aug 12 36 37 66 0 150 138 := Z 138 36 30 (V p3933) (V p3939)
lemma p3941 : Aug 12 37 72 95 0 323 121 := Z 121 29 66 (V p3924) (V p3940)
lemma p3942 : Aug 12 18 36 27 0 182 77 := Z 77 9 18 (V p3900) p3932
lemma p3943 : Aug 10 12 18 3 102 0 57 := Z 57 1 2 (V (U p3725)) (V (U p3672))
lemma p3944 : Aug 6 6 8 1 3 22 15 := Z 15 0 1 (V (U p1293)) (V (U p1696))
lemma p3945 : Aug 6 8 10 2 3 26 21 := Z 21 1 1 (V (U p3807)) (V p3944)
lemma p3946 : Aug 8 10 12 5 50 42 0 := Z 0 2 3 (V (U p3945)) (V (U p1395))
lemma p3947 : Aug 4 6 10 1 30 2 9 := Z 9 0 1 (V p2010) (V p1167)
lemma p3948 : Aug 6 6 10 0 4 31 15 := Z 15 0 0 (V (U p1471)) (V p1749)
lemma p3949 : Aug 6 10 10 1 6 24 30 := Z 30 1 0 (V (U p3947)) (V p3948)
lemma p3950 : Aug 10 10 12 7 48 51 0 := Z 0 1 6 (V (U p3949)) (U (V (U p3827)))
lemma p3951 : Aug 10 12 18 12 93 0 43 := Z 43 5 7 (V (U p3946)) (V (U p3950))
lemma p3952 : Aug 12 18 20 15 0 100 90 := Z 90 3 12 (V (U p3943)) (V (U p3951))
lemma p3953 : Aug 10 12 18 4 100 0 56 := Z 56 2 2 (V (U p3672)) (V (U p3672))
lemma p3954 : Aug 10 12 18 13 91 0 42 := Z 42 6 7 (V (U p3840)) (V (U p3950))
lemma p3955 : Aug 12 18 20 17 0 98 87 := Z 87 4 13 (V (U p3953)) (V (U p3954))
lemma p3956 : Aug 12 20 36 32 0 177 83 := Z 83 15 17 (V p3952) (V p3955)
lemma p3957 : Aug 12 36 38 59 0 160 150 := Z 150 27 32 (V p3942) (V p3956)
lemma p3958 : Aug 12 38 72 118 0 300 101 := Z 101 59 59 (V p3957) (V p3957)
lemma p3959 : Aug 12 72 75 213 0 222 205 := Z 205 95 118 (V p3941) (V p3958)
lemma p3960 : Aug 9 9 12 0 54 54 0 := Z 0 0 0 (V (U p3006)) (V (U p3006))
lemma p3961 : Aug 9 12 18 0 108 0 54 := Z 54 0 0 (V p3960) (V p3960)
lemma p3962 : Aug 4 6 9 0 24 2 12 := Z 12 0 0 (V p1139) (V p1319)
lemma p3963 : Aug 5 6 6 0 18 2 13 := Z 13 0 0 (V (U p1453)) (V (U p1453))
lemma p3964 : Aug 6 6 9 0 3 24 18 := Z 18 0 0 (V (U p1270)) (V (U p3963))
lemma p3965 : Aug 6 9 10 0 5 30 24 := Z 24 0 0 (V (U p3962)) (V p3964)
lemma p3966 : Aug 4 6 9 2 23 0 10 := Z 10 1 1 (V p933) (V p1220)
lemma p3967 : Aug 6 9 10 5 0 25 20 := Z 20 2 3 (V (U p3966)) (V p3903)
lemma p3968 : Aug 9 10 12 5 55 44 0 := Z 0 0 5 (V (U p3965)) (V (U p3967))
lemma p3969 : Aug 9 12 18 9 99 0 40 := Z 40 4 5 (V (U p3793)) (V p3968)
lemma p3970 : Aug 12 18 18 9 0 94 99 := Z 99 0 9 (V (U p3961)) (V (U p3969))
lemma p3971 : Aug 12 18 36 18 0 188 90 := Z 90 9 9 p3970 p3970
lemma p3972 : Aug 6 6 8 0 2 26 15 := Z 15 0 0 (V (U p1748)) (V (U p1748))
lemma p3973 : Aug 6 8 10 2 2 23 24 := Z 24 2 0 (V (U p3636)) (V p3972)
lemma p3974 : Aug 6 8 10 2 2 28 20 := Z 20 1 1 (V (U p3676)) (V (U p3676))
lemma p3975 : Aug 8 10 12 4 51 44 0 := Z 0 2 2 (V (U p3973)) (V (U p3974))
lemma p3976 : Aug 4 6 10 0 32 2 10 := Z 10 0 0 (V p2010) (V p2010)
lemma p3977 : Aug 6 6 10 0 3 32 15 := Z 15 0 0 (V (U p1748)) (V p1749)
lemma p3978 : Aug 6 10 10 0 5 25 32 := Z 32 0 0 (V (U p3976)) (V p3977)
lemma p3979 : Aug 5 6 10 0 30 0 15 := Z 15 0 0 (V p2806) (V p2806)
lemma p3980 : Aug 6 10 10 5 0 23 25 := Z 25 0 5 (V (U p3979)) (V (U p3826))
lemma p3981 : Aug 10 10 12 5 50 55 0 := Z 0 0 5 (V (U p3978)) (U (V (U p3980)))
lemma p3982 : Aug 10 12 18 9 99 0 46 := Z 46 4 5 (V (U p3975)) (V (U p3981))
lemma p3983 : Aug 12 18 19 9 0 100 99 := Z 99 0 9 (V (U p3961)) (V (U p3982))
lemma p3984 : Aug 4 4 4 0 2 4 10 := Z 10 0 0 (V (U p494)) (V (U p494))
lemma p3985 : Aug 4 4 6 0 8 13 2 := Z 2 0 0 (U (V (U p357))) (V (U p3984))
lemma p3986 : Aug 4 6 9 0 30 4 8 := Z 8 0 0 (V (U p3985)) (V p3760)
lemma p3987 : Aug 4 5 6 0 10 16 0 := Z 0 0 0 (V (U p1388)) (V (U p1388))
lemma p3988 : Aug 3 5 5 0 5 5 7 := Z 7 0 0 (V (U p468)) (V p580)
lemma p3989 : Aug 5 5 6 0 10 14 5 := Z 5 0 0 (V (U p3988)) (V (U p3988))
lemma p3990 : Aug 5 6 9 0 30 5 10 := Z 10 0 0 (V (U p3987)) (V (U p3989))
lemma p3991 : Aug 6 9 9 0 9 18 30 := Z 30 0 0 (V (U p3986)) (V (U p3990))
lemma p3992 : Aug 9 9 12 9 35 45 0 := Z 0 0 9 (V (U p3991)) (U (V (U p3769)))
lemma p3993 : Aug 9 12 18 9 89 0 45 := Z 45 0 9 (V p3960) (V p3992)
lemma p3994 : Aug 2 4 6 0 9 6 1 := Z 1 0 0 (V (U p174)) (V p1197)
lemma p3995 : Aug 4 6 6 1 16 3 8 := Z 8 0 1 (V (U p3994)) (V (U p1526))
lemma p3996 : Aug 4 6 10 1 28 5 8 := Z 8 0 1 (V (U p1263)) p3995
lemma p3997 : Aug 6 10 10 3 8 22 26 := Z 26 1 2 (V (U p3996)) (V p3842)
lemma p3998 : Aug 3 6 6 3 15 0 4 := Z 4 1 2 (V (U p1348)) (V p3836)
lemma p3999 : Aug 6 6 6 3 1 12 15 := Z 15 0 3 (V (U p1338)) (V (U p3998))
lemma p4000 : Aug 6 6 10 6 2 23 9 := Z 9 3 3 (V (U p1473)) (V p3999)
lemma p4001 : Aug 6 10 10 8 3 18 21 := Z 21 2 6 (V (U p3841)) (V p4000)
lemma p4002 : Aug 10 10 12 11 43 44 0 := Z 0 3 8 (V (U p3997)) (U (V (U p4001)))
lemma p4003 : Aug 10 12 18 19 79 0 36 := Z 36 8 11 (V (U p3863)) (V p4002)
lemma p4004 : Aug 12 18 19 28 0 81 70 := Z 70 9 19 (V (U p3993)) (V (U p4003))
lemma p4005 : Aug 12 19 36 37 0 169 72 := Z 72 9 28 (V p3983) (V p4004)
lemma p4006 : Aug 12 36 37 55 0 162 151 := Z 151 18 37 (V p3971) (V p4005)
lemma p4007 : Aug 12 18 18 0 0 108 108 := Z 108 0 0 (V (U p3961)) (V (U p3961))
lemma p4008 : Aug 12 18 37 9 0 208 99 := Z 99 0 9 p4007 p3983
lemma p4009 : Aug 9 12 19 14 95 0 35 := Z 35 9 5 (V p3803) (V p3968)
lemma p4010 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 (V (U p149)) (V p1540)
lemma p4011 : Aug 4 5 5 0 0 10 10 := Z 10 0 0 (V (U p2933)) (V (U p4010))
lemma p4012 : Aug 4 5 10 0 0 20 10 := Z 10 0 0 p4011 p4011
lemma p4013 : Aug 4 5 10 1 2 19 8 := Z 8 0 1 (V p1219) p2079
lemma p4014 : Aug 4 10 10 1 2 18 19 := Z 19 0 1 (V p4012) (V p4013)
lemma p4015 : Aug 5 5 8 0 20 20 0 := Z 0 0 0 (V (U p4011)) (V (U p4011))
lemma p4016 : Aug 5 8 10 0 40 0 20 := Z 20 0 0 (V p4015) (V p4015)
lemma p4017 : Aug 4 5 8 0 18 16 1 := Z 1 0 0 (V (U p1219)) (V (U p1219))
lemma p4018 : Aug 5 6 8 2 22 16 0 := Z 0 1 1 (V (U p2079)) (V (U p2079))
lemma p4019 : Aug 5 8 10 2 38 1 16 := Z 16 0 2 (V (U p4017)) (V p4018)
lemma p4020 : Aug 8 10 10 2 1 36 38 := Z 38 0 2 (V (U p4016)) (V (U p4019))
lemma p4021 : Aug 10 10 12 3 54 57 0 := Z 0 1 2 (V (U p4014)) (V (U p4020))
lemma p4022 : Aug 10 12 19 5 104 0 55 := Z 55 2 3 (V (U p3672)) (V p4021)
lemma p4023 : Aug 12 19 19 19 0 90 90 := Z 90 14 5 (V (U p4009)) (V (U p4022))
lemma p4024 : Aug 12 19 37 28 0 189 81 := Z 81 9 19 (V p3983) p4023
lemma p4025 : Aug 12 37 37 37 0 180 180 := Z 180 9 28 (V p4008) (V p4024)
lemma p4026 : Aug 12 37 73 92 0 331 125 := Z 125 55 37 (V p4006) p4025
lemma p4027 : Aug 12 18 36 27 0 184 76 := Z 76 9 18 (V p3970) p3846
lemma p4028 : Aug 10 12 18 2 104 0 58 := Z 58 1 1 (V (U p3725)) (V (U p3725))
lemma p4029 : Aug 5 6 10 2 28 2 11 := Z 11 1 1 (V (U p3459)) (V (U p3459))
lemma p4030 : Aug 6 10 10 3 3 24 27 := Z 27 1 2 (V (U p3811)) (V (U p4029))
lemma p4031 : Aug 6 10 10 3 3 25 26 := Z 26 1 2 (V (U p3875)) (V p3842)
lemma p4032 : Aug 10 10 12 6 49 53 0 := Z 0 3 3 (V (U p4030)) (V (U p4031))
lemma p4033 : Aug 10 12 18 11 95 0 44 := Z 44 5 6 (V (U p3946)) (V (U p4032))
lemma p4034 : Aug 12 18 20 13 0 102 93 := Z 93 2 11 (V (U p4028)) (V (U p4033))
lemma p4035 : Aug 12 20 36 28 0 183 87 := Z 87 13 15 (V p4034) (V p3952)
lemma p4036 : Aug 12 36 38 55 0 163 156 := Z 156 27 28 (V p4027) (V p4035)
lemma p4037 : Aug 10 12 18 0 108 0 60 := Z 60 0 0 (V (U p3898)) (V (U p3898))
lemma p4038 : Aug 12 18 19 0 0 114 108 := Z 108 0 0 (V (U p3961)) (V (U p4037))
lemma p4039 : Aug 9 12 19 0 114 0 54 := Z 54 0 0 (V p3960) (V p3898)
lemma p4040 : Aug 3 5 9 0 3 9 9 := Z 9 0 0 (V p1452) p2922
lemma p4041 : Aug 3 5 5 2 1 3 7 := Z 7 2 0 (V (U p3764)) (V p1452)
lemma p4042 : Aug 3 5 9 2 1 15 3 := Z 3 0 2 (V p1388) (V p4041)
lemma p4043 : Aug 5 6 9 2 24 1 12 := Y 1 0 2 (U p4040) (U p4042)
lemma p4044 : Aug 6 9 10 4 5 22 22 := Z 22 2 2 (V (U p4043)) (V (U p3483))
lemma p4045 : Aug 4 6 9 2 26 1 8 := Z 8 1 1 (V (U p1202)) (V p1167)
lemma p4046 : Aug 6 9 10 5 4 19 23 := Z 23 2 3 (V (U p4045)) (V p3711)
lemma p4047 : Aug 9 10 12 9 41 45 0 := Z 0 4 5 (V (U p4044)) (V (U p4046))
lemma p4048 : Aug 5 6 10 3 27 3 9 := Z 9 0 3 (V (U p1319)) p1419
lemma p4049 : Aug 6 10 10 5 5 20 25 := Z 25 2 3 (V (U p4029)) (V (U p4048))
lemma p4050 : Aug 10 10 12 10 40 50 0 := Z 0 5 5 (V (U p4049)) (V (U p4049))
lemma p4051 : Aug 10 12 19 19 95 0 31 := Z 31 9 10 (V (U p4047)) (V (U p4050))
lemma p4052 : Aug 12 19 19 19 0 85 95 := Z 95 0 19 (V (U p4039)) (V (U p4051))
lemma p4053 : Aug 12 19 37 19 0 193 95 := Z 95 0 19 (V p4038) p4052
lemma p4054 : Aug 12 18 19 18 0 86 90 := Z 90 9 9 (V (U p3969)) (V (U p3982))
lemma p4055 : Aug 9 12 19 9 95 0 45 := Z 45 0 9 (V p3960) (V p4047)
lemma p4056 : Aug 2 3 5 1 7 1 1 := Z 1 0 1 (V (U p55)) p105
lemma p4057 : Aug 3 5 5 1 3 4 7 := Z 7 1 0 (V (U p4056)) (V p1796)
lemma p4058 : Aug 5 5 6 2 9 13 2 := Z 2 1 1 (V (U p4057)) (V (U p2005))
lemma p4059 : Aug 5 6 9 2 27 3 9 := Z 9 0 2 (V (U p2336)) (V (U p4058))
lemma p4060 : Aug 4 5 6 3 6 9 2 := Z 2 1 2 (V (U p118)) (V (U p109))
lemma p4061 : Aug 3 5 5 1 3 3 8 := Z 8 1 0 (V (U p91)) (V p1452)
lemma p4062 : Aug 5 5 6 2 7 15 2 := Z 2 1 1 (V (U p4061)) (V (U p4057))
lemma p4063 : Aug 5 6 9 5 24 4 4 := Z 4 3 2 (V (U p4060)) (V (U p4062))
lemma p4064 : Aug 6 9 10 7 7 13 22 := Z 22 2 5 (V (U p4059)) (V (U p4063))
lemma p4065 : Aug 5 5 6 2 8 14 2 := Z 2 1 1 (V (U p4057)) (V (U p4057))
lemma p4066 : Aug 5 6 9 2 18 3 14 := Z 14 0 2 (V (U p2010)) (V p4065)
lemma p4067 : Aug 4 5 6 3 11 5 2 := Z 2 1 2 (V (U p3475)) (V (U p109))
lemma p4068 : Aug 5 6 9 5 15 4 9 := Z 9 3 2 (V (U p4067)) (V p3482)
lemma p4069 : Aug 6 9 10 7 7 23 13 := Z 13 2 5 (V (U p4066)) (V (U p4068))
lemma p4070 : Aug 9 10 12 14 36 35 0 := Z 0 7 7 (V (U p4064)) (V (U p4069))
lemma p4071 : Aug 4 6 10 2 27 6 6 := Z 6 1 1 (V p3476) (V p3642)
lemma p4072 : Aug 6 6 10 3 4 26 12 := Z 12 0 3 (V (U p1471)) (V p1630)
lemma p4073 : Aug 6 10 10 5 10 18 24 := Z 24 2 3 (V (U p4071)) (V p4072)
lemma p4074 : Aug 4 6 10 5 22 2 5 := Z 5 2 3 (V p1365) (V p1455)
lemma p4075 : Aug 3 3 5 3 1 5 0 := Z 0 3 0 (V (U p510)) (V p826)
lemma p4076 : Aug 3 5 6 4 9 3 0 := Z 0 1 3 (V (U p126)) (V (U p4075))
lemma p4077 : Aug 5 6 6 4 12 1 9 := Z 9 0 4 (V (U p1453)) (V (U p4076))
lemma p4078 : Aug 6 6 10 5 3 22 11 := Z 11 1 4 (V (U p1696)) (V (U p4077))
lemma p4079 : Aug 6 10 10 10 5 16 17 := Z 17 5 5 (V (U p4074)) (V p4078)
lemma p4080 : Aug 10 10 12 15 35 40 0 := Z 0 5 10 (V (U p4073)) (U (V (U p4079)))
lemma p4081 : Aug 10 12 19 29 75 0 21 := Z 21 14 15 (V (U p4070)) (V (U p4080))
lemma p4082 : Aug 12 19 19 38 0 66 66 := Z 66 9 29 (V (U p4055)) (V (U p4081))
lemma p4083 : Aug 12 19 37 56 0 156 48 := Z 48 18 38 (V p4054) p4082
lemma p4084 : Aug 12 37 38 75 0 143 137 := Z 137 19 56 (V p4053) (V p4083)
lemma p4085 : Aug 12 38 73 130 0 293 88 := Z 88 55 75 (V p4036) (V p4084)
lemma p4086 : Aug 12 73 75 222 0 213 201 := Z 201 92 130 (V p4026) (V p4085)
lemma p4087 : Aug 12 75 145 435 0 406 0 := Z 0 213 222 (V p3959) (V p4086)
lemma p4088 : Aug 12 145 145 841 0 0 0 := Z 0 406 435 (V p3892) (V p4087)
lemma p4089 : M 2 3 1 0 0 0 2 1 0 0 0 := R (by decide)
lemma p4090 : M 2 1 2 0 0 0 1 1 0 0 1 := Q (by decide)
lemma p4091 : M 1 2 2 0 1 0 0 1 0 1 1 := P (by decide)
lemma p4092 : M 1 2 2 0 1 0 1 1 1 1 1 := P (by decide)
lemma p4093 : M 2 2 2 0 1 0 1 1 0 1 1 := I 1 0 0 p4091 p4092
lemma p4094 : M 2 3 2 0 1 0 2 1 0 0 1 := J 0 0 0 p4090 p4093
lemma p4095 : M 2 3 3 0 1 0 2 1 0 0 0 := K 2 0 0 p4089 p4094
lemma p4096 : M 2 1 3 0 0 0 1 1 0 0 3 := Q (by decide)
lemma p4097 : M 2 2 1 0 1 0 1 1 0 1 3 := R (by decide)
lemma p4098 : M 1 2 2 0 2 0 0 1 0 1 4 := P (by decide)
lemma p4099 : M 2 2 2 0 2 0 1 1 0 1 4 := I 2 0 0 p4098 (N 1 1 1 4 p8)
lemma p4100 : M 2 2 3 0 3 0 1 1 0 1 3 := K 1 0 0 p4097 p4099
lemma p4101 : M 2 3 3 0 3 0 2 1 0 0 3 := J 0 0 0 p4096 p4100
lemma p4102 : M 2 3 6 0 4 0 2 1 0 0 0 := K 2 0 0 p4095 p4101
lemma p4103 : M 1 3 6 0 12 0 0 1 0 3 0 := P (by decide)
lemma p4104 : M 2 3 6 0 12 0 1 1 0 3 0 := I 12 0 0 p4103 (N 1 1 3 0 p1757)
lemma p4105 : M 2 6 6 0 16 0 3 1 0 0 0 := J 0 0 0 p4102 p4104
lemma p4106 : M 2 2 1 0 0 0 2 1 2 0 0 := R (by decide)
lemma p4107 : M 2 2 1 0 0 0 2 1 2 0 1 := R (by decide)
lemma p4108 : M 2 2 2 0 0 1 2 1 2 0 1 := K 2 0 0 p4107 (N 1 2 0 2 (V (U p8)))
lemma p4109 : M 2 2 3 0 0 1 2 1 2 0 0 := K 2 0 0 p4106 p4108
lemma p4110 : M 2 2 6 0 3 1 2 1 2 0 0 := K 2 0 0 p4109 (N 1 2 0 3 (U p113))
lemma p4111 : M 2 6 6 0 16 1 5 1 2 0 0 := J 1 0 0 p4110 (N 1 2 2 0 p3693)
lemma p4112 : M 4 6 6 0 16 1 8 1 0 0 0 := I 16 0 0 p4105 p4111
lemma p4113 : M 2 1 3 0 2 0 0 1 4 0 0 := Q (by decide)
lemma p4114 : M 1 2 2 0 1 0 1 1 4 1 1 := P (by decide)
lemma p4115 : M 1 2 2 0 1 0 1 1 5 1 1 := P (by decide)
lemma p4116 : M 2 2 2 0 1 0 2 1 4 1 1 := I 1 0 0 p4114 p4115
lemma p4117 : M 2 2 3 0 2 0 2 1 4 1 0 := K 2 0 0 (N 1 4 1 0 (U (V (U p8)))) p4116
lemma p4118 : M 2 3 3 0 4 0 2 1 4 0 0 := J 0 0 0 p4113 p4117
lemma p4119 : M 2 1 3 0 2 0 0 1 6 0 0 := Q (by decide)
lemma p4120 : M 1 2 2 0 1 0 1 1 6 1 1 := P (by decide)
lemma p4121 : M 1 2 2 0 1 0 1 1 7 1 1 := P (by decide)
lemma p4122 : M 2 2 2 0 1 0 2 1 6 1 1 := I 1 0 0 p4120 p4121
lemma p4123 : M 2 2 3 0 2 0 2 1 6 1 0 := K 2 0 0 (N 1 6 1 0 (U (V (U p8)))) p4122
lemma p4124 : M 2 3 3 0 4 0 2 1 6 0 0 := J 0 0 0 p4119 p4123
lemma p4125 : M 4 3 3 0 4 0 4 1 4 0 0 := I 4 0 0 p4118 p4124
lemma p4126 : M 4 3 6 0 10 0 4 1 4 0 0 := K 4 0 0 p4125 (N 1 4 0 3 (U (V p874)))
lemma p4127 : M 4 6 6 0 16 0 12 1 4 0 0 := J 0 0 0 p4126 (N 1 4 3 0 (U p2921))
lemma p4128 : M 8 6 6 0 16 1 20 1 0 0 0 := I 16 0 0 p4112 p4127
lemma p4129 : M 2 1 3 0 0 0 1 1 0 0 6 := Q (by decide)
lemma p4130 : M 2 2 1 0 1 0 1 1 0 1 6 := R (by decide)
lemma p4131 : M 1 2 2 0 2 0 0 1 0 1 7 := P (by decide)
lemma p4132 : M 2 2 2 0 2 0 1 1 0 1 7 := I 2 0 0 p4131 (N 1 1 1 7 p8)
lemma p4133 : M 2 2 3 0 3 0 1 1 0 1 6 := K 1 0 0 p4130 p4132
lemma p4134 : M 2 3 3 0 3 0 2 1 0 0 6 := J 0 0 0 p4129 p4133
lemma p4135 : M 4 3 3 0 3 2 4 1 0 0 6 := I 3 0 0 p4134 (N 1 2 0 6 p124)
lemma p4136 : M 4 6 3 1 7 1 7 1 0 0 6 := J 1 0 1 p4135 (N 1 0 3 6 (U (V p827)))
lemma p4137 : M 8 6 3 2 6 1 18 1 0 0 6 := I 6 1 1 p4136 (N 1 4 0 6 (V (U p1161)))
lemma p4138 : M 8 6 9 2 22 2 18 1 0 0 0 := K 18 0 2 p4128 p4137
lemma p4139 : M 1 2 4 0 4 0 0 1 0 6 0 := P (by decide)
lemma p4140 : M 2 2 4 1 3 0 0 1 0 6 0 := I 3 0 1 p4139 (N 1 1 6 0 p182)
lemma p4141 : M 4 2 4 1 3 0 2 1 0 6 0 := I 3 1 0 p4140 (N 1 2 6 0 (U p287))
lemma p4142 : M 2 2 4 0 2 0 2 1 0 8 0 := K 2 0 0 p383 (N 1 0 8 2 (U p54))
lemma p4143 : M 1 2 4 0 4 0 0 1 0 10 0 := P (by decide)
lemma p4144 : M 2 2 4 0 4 0 1 1 0 10 0 := I 4 0 0 p4143 (N 1 1 10 0 p13)
lemma p4145 : M 2 4 4 0 6 0 3 1 0 8 0 := J 0 0 0 p4142 p4144
lemma p4146 : M 4 4 4 0 6 1 7 1 0 8 0 := I 6 0 0 p4145 (N 1 2 8 0 p1197)
lemma p4147 : M 4 6 4 1 9 0 9 1 0 6 0 := J 0 1 0 p4141 p4146
lemma p4148 : M 8 6 4 1 9 0 23 1 0 6 0 := I 9 1 0 p4147 (N 1 4 6 0 (V p1178))
lemma p4149 : Aug 5 6 8 1 23 2 12 := Z 12 0 1 (V (U p1453)) (V (U p3459))
lemma p4150 : M 8 6 9 2 21 2 22 1 0 6 0 := K 22 1 1 p4148 (N 1 0 6 4 (U (V (U p4149))))
lemma p4151 : M 8 12 9 4 43 0 40 1 0 0 0 := J 0 2 2 p4138 p4150
lemma p4152 : M 1 3 3 0 4 1 0 1 8 0 0 := P (by decide)
lemma p4153 : M 1 3 3 0 4 0 1 1 9 0 0 := P (by decide)
lemma p4154 : M 2 3 3 0 4 1 1 1 8 0 0 := I 4 0 0 p4152 p4153
lemma p4155 : M 2 1 3 0 1 2 0 1 10 0 0 := Q (by decide)
lemma p4156 : M 1 2 2 0 1 1 0 1 10 1 1 := P (by decide)
lemma p4157 : M 1 2 2 0 1 1 0 1 11 1 1 := P (by decide)
lemma p4158 : M 2 2 2 0 1 2 0 1 10 1 1 := I 1 0 0 p4156 p4157
lemma p4159 : M 2 2 3 0 3 2 0 1 10 1 0 := K 0 0 0 (N 1 10 1 0 (U (V (U p30)))) p4158
lemma p4160 : M 2 3 3 0 4 2 0 1 10 0 0 := J 2 0 0 p4155 p4159
lemma p4161 : M 4 3 3 0 4 3 1 1 8 0 0 := I 4 0 0 p4154 p4160
lemma p4162 : Aug 2 3 4 3 0 1 0 := Z 0 1 2 (V p35) (V p193)
lemma p4163 : M 4 5 3 3 4 0 2 1 8 0 0 := J 0 0 3 p4161 (N 1 8 3 0 (U (V p4162)))
lemma p4164 : Aug 2 3 5 0 12 2 0 := Z 0 0 0 (V (U p720)) (V p812)
lemma p4165 : Aug 2 5 6 2 19 0 0 := Z 0 0 2 (V p4164) (V p3764)
lemma p4166 : Aug 4 5 6 2 19 0 3 := X 19 0 2 p1835 p4165
lemma p4167 : M 4 5 9 5 23 0 0 1 8 0 0 := K 0 3 2 p4163 (N 1 8 0 3 p4166)
lemma p4168 : M 2 2 1 0 0 0 2 1 12 0 0 := R (by decide)
lemma p4169 : M 2 2 1 0 0 0 2 1 12 0 1 := R (by decide)
lemma p4170 : M 2 2 2 1 0 0 1 1 12 0 1 := K 1 0 1 p4169 (N 1 12 0 2 (V (U p21)))
lemma p4171 : M 2 2 3 1 0 0 1 1 12 0 0 := K 1 0 1 p4168 p4170
lemma p4172 : M 2 5 3 1 6 0 2 1 12 0 0 := J 0 1 0 p4171 (N 1 12 2 0 p90)
lemma p4173 : M 1 3 3 0 4 1 0 1 14 0 0 := P (by decide)
lemma p4174 : M 1 3 3 0 4 1 0 1 15 0 0 := P (by decide)
lemma p4175 : M 1 3 3 0 4 0 1 1 16 0 0 := P (by decide)
lemma p4176 : M 2 3 3 0 4 1 1 1 15 0 0 := I 4 0 0 p4174 p4175
lemma p4177 : M 3 3 3 0 4 2 1 1 14 0 0 := I 4 0 0 p4173 p4176
lemma p4178 : M 3 5 3 2 5 0 2 1 14 0 0 := J 0 0 2 p4177 (N 1 14 3 0 (U p121))
lemma p4179 : M 5 5 3 3 4 0 4 1 12 0 0 := I 4 1 2 p4172 p4178
lemma p4180 : Aug 5 5 6 1 0 20 6 := Y 20 0 1 (U p1835) (U p1836)
lemma p4181 : M 5 5 9 4 24 0 3 1 12 0 0 := K 3 3 1 p4179 (N 1 12 0 3 (U p4180))
lemma p4182 : M 9 5 9 9 19 0 3 1 8 0 0 := I 19 5 4 p4167 p4181
lemma p4183 : Aug 1 9 9 0 9 0 8 := matrix_leaf (by decide)
lemma p4184 : M 9 6 9 9 19 0 11 1 8 0 0 := J 0 9 0 p4182 (N 1 8 5 0 (U p4183))
lemma p4185 : Aug 3 4 6 0 8 9 2 := Z 2 0 0 (V p1510) (V (U p824))
lemma p4186 : Aug 3 6 9 0 19 4 9 := Z 9 0 0 (V p4185) (V p1800)
lemma p4187 : Aug 2 4 6 0 8 2 4 := Z 4 0 0 (V p216) (V p216)
lemma p4188 : Aug 4 4 6 0 1 8 10 := Z 10 0 0 (V (U p699)) p3639
lemma p4189 : Aug 4 6 6 0 3 8 14 := Y 8 0 0 (U p4187) p4188
lemma p4190 : Aug 6 6 6 0 3 13 20 := X 3 0 0 p1752 p4189
lemma p4191 : Aug 6 6 9 0 5 19 20 := Z 20 0 0 (V (U p1254)) p4190
lemma p4192 : Aug 6 9 9 0 9 19 29 := Y 19 0 0 (U p4186) p4191
lemma p4193 : M 9 12 9 9 38 0 40 1 8 0 0 := J 0 9 0 p4184 (N 1 8 6 0 (U p4192))
lemma p4194 : M 17 12 9 13 34 0 80 1 0 0 0 := I 34 4 9 p4151 p4193
lemma p4195 : M 1 4 4 0 8 0 0 1 0 0 9 := P (by decide)
lemma p4196 : M 3 4 4 0 8 1 3 1 0 0 9 := I 8 0 0 p4195 (N 1 1 0 9 p931)
lemma p4197 : M 3 6 4 1 11 0 5 1 0 0 9 := J 0 0 1 p4196 (N 1 0 4 9 (U p942))
lemma p4198 : M 7 6 4 3 9 0 13 1 0 0 9 := I 9 1 2 p4197 (N 1 3 0 9 (V (U p1215)))
lemma p4199 : M 3 3 1 0 1 0 4 1 0 0 13 := R (by decide)
lemma p4200 : M 3 3 1 0 0 1 4 1 0 0 14 := R (by decide)
lemma p4201 : M 3 3 2 0 1 1 4 1 0 0 13 := K 4 0 0 p4199 p4200
lemma p4202 : M 3 3 1 0 0 1 4 1 0 0 15 := R (by decide)
lemma p4203 : M 3 3 1 0 1 0 4 1 0 0 16 := R (by decide)
lemma p4204 : M 3 3 1 0 0 1 4 1 0 0 17 := R (by decide)
lemma p4205 : M 3 3 2 0 1 1 4 1 0 0 16 := K 4 0 0 p4203 p4204
lemma p4206 : M 3 3 3 0 1 2 4 1 0 0 15 := K 4 0 0 p4202 p4205
lemma p4207 : M 3 3 5 0 2 3 4 1 0 0 13 := K 4 0 0 p4201 p4206
lemma p4208 : Aug 2 3 3 0 0 0 6 := Y 0 0 0 (U p246) p496
lemma p4209 : Aug 3 3 5 0 3 12 0 := Z 0 0 0 (V (U p4208)) (V (U p813))
lemma p4210 : M 3 6 5 0 14 3 4 1 0 0 13 := J 3 0 0 p4207 (N 1 0 3 13 (U p4209))
lemma p4211 : M 7 6 5 1 13 3 15 1 0 0 13 := I 13 0 1 p4210 (N 1 3 0 13 (V p1220))
lemma p4212 : M 7 6 9 4 22 3 12 1 0 0 9 := K 12 3 1 p4198 p4211
lemma p4213 : M 7 12 9 7 46 0 26 1 0 0 9 := J 0 4 3 p4212 (N 1 0 6 9 (U p3730))
lemma p4214 : Aug 2 4 10 0 18 1 4 := Z 4 0 0 p1628 p2933
lemma p4215 : Aug 2 6 10 0 32 1 5 := Z 5 0 0 (V p1558) p1269
lemma p4216 : M 17 12 9 8 45 0 85 1 0 0 9 := I 45 7 1 p4213 (N 1 7 0 9 (V (U p3725)))
lemma p4217 : M 17 12 18 21 79 0 72 1 0 0 0 := K 72 13 8 p4194 p4216
lemma p4218 : M 3 2 1 0 0 0 3 1 17 0 0 := R (by decide)
lemma p4219 : M 3 2 1 0 0 0 3 1 17 0 1 := R (by decide)
lemma p4220 : M 3 2 2 0 0 0 3 1 17 0 0 := K 3 0 0 p4218 p4219
lemma p4221 : M 3 3 2 0 0 0 6 1 17 0 0 := J 0 0 0 p4220 (N 1 17 2 0 (U (V p247)))
lemma p4222 : M 3 3 4 0 2 0 6 1 17 0 0 := K 6 0 0 p4221 (N 1 17 0 2 (U (V (U p812))))
lemma p4223 : M 3 6 4 0 10 0 9 1 17 0 0 := J 0 0 0 p4222 (N 1 17 3 0 (U p926))
lemma p4224 : M 2 1 2 0 1 0 0 1 20 0 0 := Q (by decide)
lemma p4225 : M 1 2 2 0 1 0 1 1 20 1 0 := P (by decide)
lemma p4226 : M 1 2 2 0 1 0 1 1 21 1 0 := P (by decide)
lemma p4227 : M 2 2 2 0 1 0 2 1 20 1 0 := I 1 0 0 p4225 p4226
lemma p4228 : M 2 3 2 0 2 0 2 1 20 0 0 := J 0 0 0 p4224 p4227
lemma p4229 : M 2 3 4 0 6 0 2 1 20 0 0 := K 2 0 0 p4228 (N 1 20 0 2 (V (U p55)))
lemma p4230 : M 2 1 2 0 1 0 0 1 22 0 0 := Q (by decide)
lemma p4231 : M 1 2 2 0 1 0 1 1 22 1 0 := P (by decide)
lemma p4232 : M 1 2 2 0 1 0 1 1 23 1 0 := P (by decide)
lemma p4233 : M 2 2 2 0 1 0 2 1 22 1 0 := I 1 0 0 p4231 p4232
lemma p4234 : M 2 3 2 0 2 0 2 1 22 0 0 := J 0 0 0 p4230 p4233
lemma p4235 : M 2 3 4 0 6 0 2 1 22 0 0 := K 2 0 0 p4234 (N 1 22 0 2 (V (U p55)))
lemma p4236 : M 4 3 4 0 6 0 4 1 20 0 0 := I 6 0 0 p4229 p4235
lemma p4237 : M 4 6 4 0 10 0 12 1 20 0 0 := J 0 0 0 p4236 (N 1 20 3 0 (U p1177))
lemma p4238 : M 7 6 4 0 10 0 21 1 17 0 0 := I 10 0 0 p4223 p4237
lemma p4239 : Aug 5 6 7 2 19 1 11 := Z 11 0 2 (V (U p1453)) (V (U p1330))
lemma p4240 : M 7 6 9 2 21 1 19 1 17 0 0 := K 19 0 2 p4238 (N 1 17 0 4 (U (V (U p4239))))
lemma p4241 : Aug 3 3 6 0 0 12 3 := Z 3 0 0 (V p813) (V p813)
lemma p4242 : Aug 6 6 7 0 1 20 18 := Z 18 0 0 (V (U p2898)) (V (U p1270))
lemma p4243 : Aug 6 7 9 1 2 25 19 := Z 19 1 0 (V (U p1847)) (V p4242)
lemma p4244 : M 7 12 9 3 46 0 38 1 17 0 0 := J 0 2 1 p4240 (N 1 17 6 0 (U p4243))
lemma p4245 : M 2 2 1 0 0 0 2 1 24 0 0 := R (by decide)
lemma p4246 : M 2 2 1 0 0 0 2 1 24 0 1 := R (by decide)
lemma p4247 : M 2 2 2 0 0 0 2 1 24 0 0 := K 2 0 0 p4245 p4246
lemma p4248 : M 2 2 4 0 2 0 2 1 24 0 0 := K 2 0 0 p4247 (N 1 24 0 2 (U p54))
lemma p4249 : M 2 2 1 0 0 0 2 1 26 0 0 := R (by decide)
lemma p4250 : M 2 2 1 0 0 0 2 1 26 0 1 := R (by decide)
lemma p4251 : M 2 2 2 0 0 0 2 1 26 0 0 := K 2 0 0 p4249 p4250
lemma p4252 : M 2 2 4 0 2 0 2 1 26 0 0 := K 2 0 0 p4251 (N 1 26 0 2 (U p54))
lemma p4253 : M 4 2 4 0 2 0 4 1 24 0 0 := I 2 0 0 p4248 p4252
lemma p4254 : M 4 5 4 0 8 0 10 1 24 0 0 := J 0 0 0 p4253 (N 1 24 2 0 (U p487))
lemma p4255 : M 2 2 1 0 0 0 2 1 28 0 0 := R (by decide)
lemma p4256 : M 2 2 1 0 0 0 2 1 28 0 1 := R (by decide)
lemma p4257 : M 2 2 2 0 0 0 2 1 28 0 0 := K 2 0 0 p4255 p4256
lemma p4258 : M 2 2 4 0 2 0 2 1 28 0 0 := K 2 0 0 p4257 (N 1 28 0 2 (U p54))
lemma p4259 : M 2 5 4 0 8 0 5 1 28 0 0 := J 0 0 0 p4258 (N 1 28 2 0 p191)
lemma p4260 : M 2 2 1 0 0 0 2 1 30 0 0 := R (by decide)
lemma p4261 : M 2 2 1 0 0 0 2 1 30 0 1 := R (by decide)
lemma p4262 : M 2 2 2 0 0 0 2 1 30 0 0 := K 2 0 0 p4260 p4261
lemma p4263 : M 2 2 4 0 2 0 2 1 30 0 0 := K 2 0 0 p4262 (N 1 30 0 2 (U p54))
lemma p4264 : M 2 2 1 0 0 0 2 1 32 0 0 := R (by decide)
lemma p4265 : M 2 2 1 0 0 0 2 1 32 0 1 := R (by decide)
lemma p4266 : M 2 2 2 0 0 0 2 1 32 0 0 := K 2 0 0 p4264 p4265
lemma p4267 : M 2 2 4 0 2 0 2 1 32 0 0 := K 2 0 0 p4266 (N 1 32 0 2 (U p54))
lemma p4268 : M 4 2 4 0 2 0 4 1 30 0 0 := I 2 0 0 p4263 p4267
lemma p4269 : M 4 5 4 0 8 0 10 1 30 0 0 := J 0 0 0 p4268 (N 1 30 2 0 (U p487))
lemma p4270 : M 6 5 4 0 8 0 15 1 28 0 0 := I 8 0 0 p4259 p4269
lemma p4271 : M 10 5 4 0 8 0 25 1 24 0 0 := I 8 0 0 p4254 p4270
lemma p4272 : M 10 5 9 0 19 3 25 1 24 0 0 := K 25 0 0 p4271 (N 1 24 0 4 (U (V p3777)))
lemma p4273 : M 10 12 9 3 46 0 57 1 24 0 0 := J 0 0 3 p4272 (N 1 24 5 0 (U (V p3929)))
lemma p4274 : M 17 12 9 6 43 0 95 1 17 0 0 := I 43 3 3 p4244 p4273
lemma p4275 : Aug 4 6 7 0 21 0 12 := Z 12 0 0 (V (U p927)) (V p1139)
lemma p4276 : Aug 6 7 9 2 1 23 19 := Z 19 0 2 (V (U p4275)) (V (U p4239))
lemma p4277 : Aug 7 9 12 3 48 38 0 := Z 0 2 1 (V (U p4276)) (V (U p4243))
lemma p4278 : Aug 9 12 17 6 95 0 45 := Z 45 3 3 (V (U p4277)) (V p3930)
lemma p4279 : M 17 12 18 12 88 0 89 1 17 0 0 := K 89 6 6 p4274 (N 1 17 0 9 (U (V (U p4278))))
lemma p4280 : M 34 12 18 33 67 0 161 1 0 0 0 := I 67 21 12 p4217 p4279
lemma p4281 : M 1 3 2 0 2 0 0 1 0 0 18 := P (by decide)
lemma p4282 : M 3 3 2 0 2 0 4 1 0 0 18 := I 2 0 0 p4281 (N 1 1 0 18 (V p55))
lemma p4283 : M 1 3 2 0 2 0 0 1 0 0 20 := P (by decide)
lemma p4284 : M 3 3 2 0 2 0 4 1 0 0 20 := I 2 0 0 p4283 (N 1 1 0 20 (V p55))
lemma p4285 : M 3 3 4 0 4 0 4 1 0 0 18 := K 4 0 0 p4282 p4284
lemma p4286 : M 3 6 4 0 8 0 10 1 0 0 18 := J 0 0 0 p4285 (N 1 0 3 18 (U p874))
lemma p4287 : M 7 6 4 0 8 0 26 1 0 0 18 := I 8 0 0 p4286 (N 1 3 0 18 (V p3655))
lemma p4288 : M 3 3 1 0 1 0 4 1 0 0 22 := R (by decide)
lemma p4289 : M 3 3 1 0 0 1 4 1 0 0 23 := R (by decide)
lemma p4290 : M 3 3 2 0 1 1 4 1 0 0 22 := K 4 0 0 p4288 p4289
lemma p4291 : M 3 3 1 0 1 0 4 1 0 0 24 := R (by decide)
lemma p4292 : M 3 3 1 0 1 0 4 1 0 0 25 := R (by decide)
lemma p4293 : M 3 3 1 0 0 1 4 1 0 0 26 := R (by decide)
lemma p4294 : M 3 3 2 0 1 1 4 1 0 0 25 := K 4 0 0 p4292 p4293
lemma p4295 : M 3 3 3 0 2 1 4 1 0 0 24 := K 4 0 0 p4291 p4294
lemma p4296 : M 3 3 5 0 3 2 4 1 0 0 22 := K 4 0 0 p4290 p4295
lemma p4297 : M 3 6 5 0 6 2 10 1 0 0 22 := J 2 0 0 p4296 (N 1 0 3 22 (U p507))
lemma p4298 : M 7 6 5 1 5 4 25 1 0 0 22 := I 5 0 1 p4297 (N 1 3 0 22 (V p3658))
lemma p4299 : M 7 6 9 1 13 4 25 1 0 0 18 := K 25 0 1 p4287 p4298
lemma p4300 : M 7 12 9 5 47 0 31 1 0 0 18 := J 0 1 4 p4299 (N 1 0 6 18 (U p3670))
lemma p4301 : M 17 12 9 7 45 0 89 1 0 0 18 := I 45 5 2 p4300 (N 1 7 0 18 (V (U p3672)))
lemma p4302 : M 1 3 2 0 2 0 0 1 0 0 27 := P (by decide)
lemma p4303 : M 3 3 2 0 2 0 4 1 0 0 27 := I 2 0 0 p4302 (N 1 1 0 27 (V p55))
lemma p4304 : M 1 3 2 0 2 0 0 1 0 0 29 := P (by decide)
lemma p4305 : M 3 3 2 0 2 0 4 1 0 0 29 := I 2 0 0 p4304 (N 1 1 0 29 (V p55))
lemma p4306 : M 3 3 4 0 4 0 4 1 0 0 27 := K 4 0 0 p4303 p4305
lemma p4307 : M 3 6 4 0 8 0 10 1 0 0 27 := J 0 0 0 p4306 (N 1 0 3 27 (U p874))
lemma p4308 : M 7 6 4 0 8 0 26 1 0 0 27 := I 8 0 0 p4307 (N 1 3 0 27 (V p3655))
lemma p4309 : M 3 3 1 0 1 0 4 1 0 0 31 := R (by decide)
lemma p4310 : M 3 3 1 0 0 1 4 1 0 0 32 := R (by decide)
lemma p4311 : M 3 3 2 0 1 1 4 1 0 0 31 := K 4 0 0 p4309 p4310
lemma p4312 : M 3 3 1 0 1 0 4 1 0 0 33 := R (by decide)
lemma p4313 : M 3 3 1 0 1 0 4 1 0 0 34 := R (by decide)
lemma p4314 : M 3 3 1 0 0 1 4 1 0 0 35 := R (by decide)
lemma p4315 : M 3 3 2 0 1 1 4 1 0 0 34 := K 4 0 0 p4313 p4314
lemma p4316 : M 3 3 3 0 2 1 4 1 0 0 33 := K 4 0 0 p4312 p4315
lemma p4317 : M 3 3 5 0 3 2 4 1 0 0 31 := K 4 0 0 p4311 p4316
lemma p4318 : M 3 6 5 0 6 2 10 1 0 0 31 := J 2 0 0 p4317 (N 1 0 3 31 (U p507))
lemma p4319 : M 7 6 5 1 5 4 25 1 0 0 31 := I 5 0 1 p4318 (N 1 3 0 31 (V p3658))
lemma p4320 : M 7 6 9 1 13 4 25 1 0 0 27 := K 25 0 1 p4308 p4319
lemma p4321 : M 7 12 9 5 47 0 31 1 0 0 27 := J 0 1 4 p4320 (N 1 0 6 27 (U p3670))
lemma p4322 : M 17 12 9 7 45 0 89 1 0 0 27 := I 45 5 2 p4321 (N 1 7 0 27 (V (U p3672)))
lemma p4323 : M 17 12 18 14 90 0 82 1 0 0 18 := K 82 7 7 p4301 p4322
lemma p4324 : Aug 12 17 18 14 0 90 84 := Z 84 7 7 (V (U p3673)) (V (U p3673))
lemma p4325 : M 34 12 18 28 76 0 166 1 0 0 18 := I 76 14 14 p4323 (N 1 17 0 18 (U p4324))
lemma p4326 : M 34 12 36 61 143 0 133 1 0 0 0 := K 133 33 28 p4280 p4325
lemma p4327 : M 2 1 2 0 1 0 0 1 34 0 0 := Q (by decide)
lemma p4328 : M 1 2 2 0 1 0 1 1 34 1 0 := P (by decide)
lemma p4329 : M 1 2 2 0 1 0 1 1 35 1 0 := P (by decide)
lemma p4330 : M 2 2 2 0 1 0 2 1 34 1 0 := I 1 0 0 p4328 p4329
lemma p4331 : M 2 3 2 0 2 0 2 1 34 0 0 := J 0 0 0 p4327 p4330
lemma p4332 : M 2 3 4 0 6 0 2 1 34 0 0 := K 2 0 0 p4331 (N 1 34 0 2 (V (U p55)))
lemma p4333 : M 2 1 2 0 1 0 0 1 36 0 0 := Q (by decide)
lemma p4334 : M 1 2 2 0 1 0 1 1 36 1 0 := P (by decide)
lemma p4335 : M 1 2 2 0 1 0 1 1 37 1 0 := P (by decide)
lemma p4336 : M 2 2 2 0 1 0 2 1 36 1 0 := I 1 0 0 p4334 p4335
lemma p4337 : M 2 3 2 0 2 0 2 1 36 0 0 := J 0 0 0 p4333 p4336
lemma p4338 : M 2 3 4 0 6 0 2 1 36 0 0 := K 2 0 0 p4337 (N 1 36 0 2 (V (U p55)))
lemma p4339 : M 4 3 4 0 6 0 4 1 34 0 0 := I 6 0 0 p4332 p4338
lemma p4340 : M 4 6 4 0 10 0 12 1 34 0 0 := J 0 0 0 p4339 (N 1 34 3 0 (U p1177))
lemma p4341 : M 2 1 2 0 1 0 0 1 38 0 0 := Q (by decide)
lemma p4342 : M 1 2 2 0 1 0 1 1 38 1 0 := P (by decide)
lemma p4343 : M 1 2 2 0 1 0 1 1 39 1 0 := P (by decide)
lemma p4344 : M 2 2 2 0 1 0 2 1 38 1 0 := I 1 0 0 p4342 p4343
lemma p4345 : M 2 3 2 0 2 0 2 1 38 0 0 := J 0 0 0 p4341 p4344
lemma p4346 : M 2 3 4 0 6 0 2 1 38 0 0 := K 2 0 0 p4345 (N 1 38 0 2 (V (U p55)))
lemma p4347 : M 2 1 2 0 1 0 0 1 40 0 0 := Q (by decide)
lemma p4348 : M 1 2 2 0 1 0 1 1 40 1 0 := P (by decide)
lemma p4349 : M 1 2 2 0 1 0 1 1 41 1 0 := P (by decide)
lemma p4350 : M 2 2 2 0 1 0 2 1 40 1 0 := I 1 0 0 p4348 p4349
lemma p4351 : M 2 3 2 0 2 0 2 1 40 0 0 := J 0 0 0 p4347 p4350
lemma p4352 : M 2 3 4 0 6 0 2 1 40 0 0 := K 2 0 0 p4351 (N 1 40 0 2 (V (U p55)))
lemma p4353 : M 4 3 4 0 6 0 4 1 38 0 0 := I 6 0 0 p4346 p4352
lemma p4354 : M 4 6 4 0 10 0 12 1 38 0 0 := J 0 0 0 p4353 (N 1 38 3 0 (U p1177))
lemma p4355 : M 8 6 4 0 10 0 24 1 34 0 0 := I 10 0 0 p4340 p4354
lemma p4356 : M 8 6 9 0 25 0 24 1 34 0 0 := K 24 0 0 p4355 (N 1 34 0 4 (U (V (U p1391))))
lemma p4357 : M 8 12 9 0 52 0 48 1 34 0 0 := J 0 0 0 p4356 (N 1 34 6 0 (U p3833))
lemma p4358 : M 2 1 2 0 1 0 0 1 42 0 0 := Q (by decide)
lemma p4359 : M 1 2 2 0 1 0 1 1 42 1 0 := P (by decide)
lemma p4360 : M 1 2 2 0 1 0 1 1 43 1 0 := P (by decide)
lemma p4361 : M 2 2 2 0 1 0 2 1 42 1 0 := I 1 0 0 p4359 p4360
lemma p4362 : M 2 3 2 0 2 0 2 1 42 0 0 := J 0 0 0 p4358 p4361
lemma p4363 : M 2 3 4 0 6 0 2 1 42 0 0 := K 2 0 0 p4362 (N 1 42 0 2 (V (U p55)))
lemma p4364 : M 2 1 2 0 1 0 0 1 44 0 0 := Q (by decide)
lemma p4365 : M 1 2 2 0 1 0 1 1 44 1 0 := P (by decide)
lemma p4366 : M 1 2 2 0 1 0 1 1 45 1 0 := P (by decide)
lemma p4367 : M 2 2 2 0 1 0 2 1 44 1 0 := I 1 0 0 p4365 p4366
lemma p4368 : M 2 3 2 0 2 0 2 1 44 0 0 := J 0 0 0 p4364 p4367
lemma p4369 : M 2 3 4 0 6 0 2 1 44 0 0 := K 2 0 0 p4368 (N 1 44 0 2 (V (U p55)))
lemma p4370 : M 4 3 4 0 6 0 4 1 42 0 0 := I 6 0 0 p4363 p4369
lemma p4371 : M 4 6 4 0 10 0 12 1 42 0 0 := J 0 0 0 p4370 (N 1 42 3 0 (U p1177))
lemma p4372 : M 2 1 2 0 1 0 0 1 46 0 0 := Q (by decide)
lemma p4373 : M 1 2 2 0 1 0 1 1 46 1 0 := P (by decide)
lemma p4374 : M 1 2 2 0 1 0 1 1 47 1 0 := P (by decide)
lemma p4375 : M 2 2 2 0 1 0 2 1 46 1 0 := I 1 0 0 p4373 p4374
lemma p4376 : M 2 3 2 0 2 0 2 1 46 0 0 := J 0 0 0 p4372 p4375
lemma p4377 : M 2 3 4 0 6 0 2 1 46 0 0 := K 2 0 0 p4376 (N 1 46 0 2 (V (U p55)))
lemma p4378 : M 2 1 2 0 1 0 0 1 48 0 0 := Q (by decide)
lemma p4379 : M 1 2 2 0 1 0 1 1 48 1 0 := P (by decide)
lemma p4380 : M 1 2 2 0 1 0 1 1 49 1 0 := P (by decide)
lemma p4381 : M 2 2 2 0 1 0 2 1 48 1 0 := I 1 0 0 p4379 p4380
lemma p4382 : M 2 3 2 0 2 0 2 1 48 0 0 := J 0 0 0 p4378 p4381
lemma p4383 : M 2 3 4 0 6 0 2 1 48 0 0 := K 2 0 0 p4382 (N 1 48 0 2 (V (U p55)))
lemma p4384 : M 4 3 4 0 6 0 4 1 46 0 0 := I 6 0 0 p4377 p4383
lemma p4385 : M 4 6 4 0 10 0 12 1 46 0 0 := J 0 0 0 p4384 (N 1 46 3 0 (U p1177))
lemma p4386 : M 8 6 4 0 10 0 24 1 42 0 0 := I 10 0 0 p4371 p4385
lemma p4387 : M 8 6 9 0 25 0 24 1 42 0 0 := K 24 0 0 p4386 (N 1 42 0 4 (U (V (U p1391))))
lemma p4388 : M 8 12 9 0 52 0 48 1 42 0 0 := J 0 0 0 p4387 (N 1 42 6 0 (U p3833))
lemma p4389 : M 16 12 9 0 52 0 96 1 34 0 0 := I 52 0 0 p4357 p4388
lemma p4390 : Aug 9 12 16 8 88 0 41 := Z 41 4 4 (V (U p3793)) (V (U p3793))
lemma p4391 : M 16 12 18 8 93 0 88 1 34 0 0 := K 88 0 8 p4389 (N 1 34 0 9 (U (V (U p4390))))
lemma p4392 : M 2 1 2 0 1 0 0 1 50 0 0 := Q (by decide)
lemma p4393 : M 1 2 2 0 1 0 1 1 50 1 0 := P (by decide)
lemma p4394 : M 1 2 2 0 1 0 1 1 51 1 0 := P (by decide)
lemma p4395 : M 2 2 2 0 1 0 2 1 50 1 0 := I 1 0 0 p4393 p4394
lemma p4396 : M 2 3 2 0 2 0 2 1 50 0 0 := J 0 0 0 p4392 p4395
lemma p4397 : M 2 3 4 0 6 0 2 1 50 0 0 := K 2 0 0 p4396 (N 1 50 0 2 (V (U p55)))
lemma p4398 : M 2 1 2 0 1 0 0 1 52 0 0 := Q (by decide)
lemma p4399 : M 1 2 2 0 1 0 1 1 52 1 0 := P (by decide)
lemma p4400 : M 1 2 2 0 1 0 1 1 53 1 0 := P (by decide)
lemma p4401 : M 2 2 2 0 1 0 2 1 52 1 0 := I 1 0 0 p4399 p4400
lemma p4402 : M 2 3 2 0 2 0 2 1 52 0 0 := J 0 0 0 p4398 p4401
lemma p4403 : M 2 3 4 0 6 0 2 1 52 0 0 := K 2 0 0 p4402 (N 1 52 0 2 (V (U p55)))
lemma p4404 : M 4 3 4 0 6 0 4 1 50 0 0 := I 6 0 0 p4397 p4403
lemma p4405 : M 4 6 4 0 10 0 12 1 50 0 0 := J 0 0 0 p4404 (N 1 50 3 0 (U p1177))
lemma p4406 : M 2 1 2 0 1 0 0 1 54 0 0 := Q (by decide)
lemma p4407 : M 1 2 2 0 1 0 1 1 54 1 0 := P (by decide)
lemma p4408 : M 1 2 2 0 1 0 1 1 55 1 0 := P (by decide)
lemma p4409 : M 2 2 2 0 1 0 2 1 54 1 0 := I 1 0 0 p4407 p4408
lemma p4410 : M 2 3 2 0 2 0 2 1 54 0 0 := J 0 0 0 p4406 p4409
lemma p4411 : M 2 3 4 0 6 0 2 1 54 0 0 := K 2 0 0 p4410 (N 1 54 0 2 (V (U p55)))
lemma p4412 : M 2 1 2 0 1 0 0 1 56 0 0 := Q (by decide)
lemma p4413 : M 1 2 2 0 1 0 1 1 56 1 0 := P (by decide)
lemma p4414 : M 1 2 2 0 1 0 1 1 57 1 0 := P (by decide)
lemma p4415 : M 2 2 2 0 1 0 2 1 56 1 0 := I 1 0 0 p4413 p4414
lemma p4416 : M 2 3 2 0 2 0 2 1 56 0 0 := J 0 0 0 p4412 p4415
lemma p4417 : M 2 3 4 0 6 0 2 1 56 0 0 := K 2 0 0 p4416 (N 1 56 0 2 (V (U p55)))
lemma p4418 : M 4 3 4 0 6 0 4 1 54 0 0 := I 6 0 0 p4411 p4417
lemma p4419 : M 4 6 4 0 10 0 12 1 54 0 0 := J 0 0 0 p4418 (N 1 54 3 0 (U p1177))
lemma p4420 : M 8 6 4 0 10 0 24 1 50 0 0 := I 10 0 0 p4405 p4419
lemma p4421 : M 8 6 9 0 25 0 24 1 50 0 0 := K 24 0 0 p4420 (N 1 50 0 4 (U (V (U p1391))))
lemma p4422 : M 8 12 9 0 52 0 48 1 50 0 0 := J 0 0 0 p4421 (N 1 50 6 0 (U p3833))
lemma p4423 : M 8 12 18 4 97 0 44 1 50 0 0 := K 44 0 4 p4422 (N 1 50 0 9 (V p3793))
lemma p4424 : M 2 1 2 0 1 0 0 1 58 0 0 := Q (by decide)
lemma p4425 : M 1 2 2 0 1 0 1 1 58 1 0 := P (by decide)
lemma p4426 : M 1 2 2 0 1 0 1 1 59 1 0 := P (by decide)
lemma p4427 : M 2 2 2 0 1 0 2 1 58 1 0 := I 1 0 0 p4425 p4426
lemma p4428 : M 2 3 2 0 2 0 2 1 58 0 0 := J 0 0 0 p4424 p4427
lemma p4429 : M 2 3 4 0 6 0 2 1 58 0 0 := K 2 0 0 p4428 (N 1 58 0 2 (V (U p55)))
lemma p4430 : M 2 1 2 0 1 0 0 1 60 0 0 := Q (by decide)
lemma p4431 : M 1 2 2 0 1 0 1 1 60 1 0 := P (by decide)
lemma p4432 : M 1 2 2 0 1 0 1 1 61 1 0 := P (by decide)
lemma p4433 : M 2 2 2 0 1 0 2 1 60 1 0 := I 1 0 0 p4431 p4432
lemma p4434 : M 2 3 2 0 2 0 2 1 60 0 0 := J 0 0 0 p4430 p4433
lemma p4435 : M 2 3 4 0 6 0 2 1 60 0 0 := K 2 0 0 p4434 (N 1 60 0 2 (V (U p55)))
lemma p4436 : M 4 3 4 0 6 0 4 1 58 0 0 := I 6 0 0 p4429 p4435
lemma p4437 : M 4 6 4 0 12 0 10 1 58 0 0 := J 0 0 0 p4436 (N 1 58 3 0 (U p487))
lemma p4438 : M 4 6 8 0 23 2 10 1 58 0 0 := K 10 0 0 p4437 (N 1 58 0 4 (V (U p3423)))
lemma p4439 : M 2 1 2 0 1 0 0 1 62 0 0 := Q (by decide)
lemma p4440 : M 1 2 2 0 1 0 1 1 62 1 0 := P (by decide)
lemma p4441 : M 1 2 2 0 1 0 1 1 63 1 0 := P (by decide)
lemma p4442 : M 2 2 2 0 1 0 2 1 62 1 0 := I 1 0 0 p4440 p4441
lemma p4443 : M 2 3 2 0 2 0 2 1 62 0 0 := J 0 0 0 p4439 p4442
lemma p4444 : M 2 3 4 1 3 1 1 1 62 0 0 := K 1 0 1 p4443 (N 1 62 0 2 (V p43))
lemma p4445 : M 2 6 4 1 8 1 3 1 62 0 0 := J 1 1 0 p4444 (N 1 62 3 0 p104)
lemma p4446 : M 1 3 4 1 4 0 0 1 64 0 0 := P (by decide)
lemma p4447 : M 1 3 2 0 2 0 1 1 65 0 0 := P (by decide)
lemma p4448 : M 2 1 2 0 1 0 0 1 66 0 0 := Q (by decide)
lemma p4449 : M 1 2 2 0 1 0 1 1 66 1 0 := P (by decide)
lemma p4450 : M 1 2 2 0 1 0 1 1 67 1 0 := P (by decide)
lemma p4451 : M 2 2 2 0 1 0 2 1 66 1 0 := I 1 0 0 p4449 p4450
lemma p4452 : M 2 3 2 0 2 0 2 1 66 0 0 := J 0 0 0 p4448 p4451
lemma p4453 : M 3 3 2 0 2 0 3 1 65 0 0 := I 2 0 0 p4447 p4452
lemma p4454 : M 3 3 4 0 5 1 3 1 65 0 0 := K 3 0 0 p4453 (N 1 65 0 2 (U (V (U p138))))
lemma p4455 : M 4 3 4 1 4 1 3 1 64 0 0 := I 4 1 0 p4446 p4454
lemma p4456 : M 4 6 4 2 7 0 9 1 64 0 0 := J 0 1 1 p4455 (N 1 64 3 0 (U p1965))
lemma p4457 : M 6 6 4 3 6 1 12 1 62 0 0 := I 6 1 2 p4445 p4456
lemma p4458 : Aug 4 6 6 0 15 0 14 := Y 0 0 0 (U p1408) (U p2921)
lemma p4459 : M 6 6 8 3 20 1 12 1 62 0 0 := K 12 3 0 p4457 (N 1 62 0 4 (U (V (U p4458))))
lemma p4460 : M 10 6 8 3 20 3 22 1 58 0 0 := I 20 0 3 p4438 p4459
lemma p4461 : Aug 3 4 6 2 2 8 2 := Z 2 1 1 (V p827) (V p827)
lemma p4462 : Aug 3 4 6 1 3 7 4 := Z 4 0 1 (V (U p104)) (V p446)
lemma p4463 : Aug 4 6 6 3 15 1 6 := Y 1 2 1 (U p4461) (U p4462)
lemma p4464 : M 10 12 8 6 38 0 49 1 58 0 0 := J 0 3 3 p4460 (N 1 58 6 0 (U (V p1275)))
lemma p4465 : Aug 4 5 6 1 2 9 9 := Z 9 1 0 (V (U p3452)) (V (U p4010))
lemma p4466 : Aug 4 6 10 1 26 3 10 := Z 10 0 1 (V p3423) p1375
lemma p4467 : Aug 3 5 6 2 2 6 5 := Z 5 1 1 (V (U p467)) (V p469)
lemma p4468 : Aug 3 5 6 1 3 9 4 := Z 4 1 0 (V p126) (V p1163)
lemma p4469 : Aug 3 5 6 0 0 6 10 := Z 10 0 0 (V p1164) (V p1164)
lemma p4470 : Aug 3 5 6 0 0 12 5 := Z 5 0 0 (V p1163) (V p1163)
lemma p4471 : Aug 6 6 10 3 1 24 15 := Z 15 3 0 (V (U p1419)) (V (U p2807))
lemma p4472 : M 10 12 18 14 87 0 41 1 58 0 0 := K 41 6 8 p4464 (N 1 58 0 8 (V (U p3844)))
lemma p4473 : M 18 12 18 18 83 0 85 1 50 0 0 := I 83 4 14 p4423 p4472
lemma p4474 : M 34 12 18 26 75 0 173 1 34 0 0 := I 75 8 18 p4391 p4473
lemma p4475 : Aug 9 12 16 0 96 0 54 := Z 54 0 0 (V (U p3834)) (V (U p3834))
lemma p4476 : Aug 12 16 18 8 0 95 88 := Z 88 0 8 (V (U p4475)) (V (U p4390))
lemma p4477 : Aug 3 4 6 2 2 5 4 := Z 4 0 2 (V p824) (V p667)
lemma p4478 : Aug 12 18 34 26 0 173 77 := Z 77 8 18 (V p4476) p3846
lemma p4479 : M 34 12 36 52 152 0 147 1 34 0 0 := K 147 26 26 p4474 (N 1 34 0 18 (U (V p4478)))
lemma p4480 : M 68 12 36 113 91 0 280 1 0 0 0 := I 91 61 52 p4326 p4479
lemma p4481 : M 1 3 2 0 2 0 0 1 0 0 36 := P (by decide)
lemma p4482 : M 3 3 2 0 2 0 4 1 0 0 36 := I 2 0 0 p4481 (N 1 1 0 36 (V p55))
lemma p4483 : M 1 3 2 0 2 0 0 1 0 0 38 := P (by decide)
lemma p4484 : M 3 3 2 0 2 0 4 1 0 0 38 := I 2 0 0 p4483 (N 1 1 0 38 (V p55))
lemma p4485 : M 3 3 4 0 4 0 4 1 0 0 36 := K 4 0 0 p4482 p4484
lemma p4486 : M 3 6 4 0 8 0 10 1 0 0 36 := J 0 0 0 p4485 (N 1 0 3 36 (U p874))
lemma p4487 : M 7 6 4 0 8 0 26 1 0 0 36 := I 8 0 0 p4486 (N 1 3 0 36 (V p3655))
lemma p4488 : M 3 3 1 0 1 0 4 1 0 0 40 := R (by decide)
lemma p4489 : M 3 3 1 0 0 1 4 1 0 0 41 := R (by decide)
lemma p4490 : M 3 3 2 0 1 1 4 1 0 0 40 := K 4 0 0 p4488 p4489
lemma p4491 : M 3 3 1 0 1 0 4 1 0 0 42 := R (by decide)
lemma p4492 : M 3 3 1 0 1 0 4 1 0 0 43 := R (by decide)
lemma p4493 : M 3 3 1 0 0 1 4 1 0 0 44 := R (by decide)
lemma p4494 : M 3 3 2 0 1 1 4 1 0 0 43 := K 4 0 0 p4492 p4493
lemma p4495 : M 3 3 3 0 2 1 4 1 0 0 42 := K 4 0 0 p4491 p4494
lemma p4496 : M 3 3 5 0 3 2 4 1 0 0 40 := K 4 0 0 p4490 p4495
lemma p4497 : M 3 6 5 0 6 2 10 1 0 0 40 := J 2 0 0 p4496 (N 1 0 3 40 (U p507))
lemma p4498 : M 7 6 5 1 5 4 25 1 0 0 40 := I 5 0 1 p4497 (N 1 3 0 40 (V p3658))
lemma p4499 : M 7 6 9 1 13 4 25 1 0 0 36 := K 25 0 1 p4487 p4498
lemma p4500 : M 7 12 9 5 47 0 31 1 0 0 36 := J 0 1 4 p4499 (N 1 0 6 36 (U p3670))
lemma p4501 : M 17 12 9 7 45 0 89 1 0 0 36 := I 45 5 2 p4500 (N 1 7 0 36 (V (U p3672)))
lemma p4502 : M 1 3 2 0 2 0 0 1 0 0 45 := P (by decide)
lemma p4503 : M 3 3 2 0 2 0 4 1 0 0 45 := I 2 0 0 p4502 (N 1 1 0 45 (V p55))
lemma p4504 : M 1 3 2 0 2 0 0 1 0 0 47 := P (by decide)
lemma p4505 : M 3 3 2 0 2 0 4 1 0 0 47 := I 2 0 0 p4504 (N 1 1 0 47 (V p55))
lemma p4506 : M 3 3 4 0 4 0 4 1 0 0 45 := K 4 0 0 p4503 p4505
lemma p4507 : M 3 6 4 0 8 0 10 1 0 0 45 := J 0 0 0 p4506 (N 1 0 3 45 (U p874))
lemma p4508 : M 7 6 4 0 8 0 26 1 0 0 45 := I 8 0 0 p4507 (N 1 3 0 45 (V p3655))
lemma p4509 : M 3 3 1 0 1 0 4 1 0 0 49 := R (by decide)
lemma p4510 : M 3 3 1 0 0 1 4 1 0 0 50 := R (by decide)
lemma p4511 : M 3 3 2 0 1 1 4 1 0 0 49 := K 4 0 0 p4509 p4510
lemma p4512 : M 3 3 1 0 1 0 4 1 0 0 51 := R (by decide)
lemma p4513 : M 3 3 1 0 1 0 4 1 0 0 52 := R (by decide)
lemma p4514 : M 3 3 1 0 0 1 4 1 0 0 53 := R (by decide)
lemma p4515 : M 3 3 2 0 1 1 4 1 0 0 52 := K 4 0 0 p4513 p4514
lemma p4516 : M 3 3 3 0 2 1 4 1 0 0 51 := K 4 0 0 p4512 p4515
lemma p4517 : M 3 3 5 0 3 2 4 1 0 0 49 := K 4 0 0 p4511 p4516
lemma p4518 : M 3 6 5 0 6 2 10 1 0 0 49 := J 2 0 0 p4517 (N 1 0 3 49 (U p507))
lemma p4519 : M 7 6 5 1 5 4 25 1 0 0 49 := I 5 0 1 p4518 (N 1 3 0 49 (V p3658))
lemma p4520 : M 7 6 9 1 13 4 25 1 0 0 45 := K 25 0 1 p4508 p4519
lemma p4521 : M 7 12 9 5 47 0 31 1 0 0 45 := J 0 1 4 p4520 (N 1 0 6 45 (U p3670))
lemma p4522 : M 17 12 9 7 45 0 89 1 0 0 45 := I 45 5 2 p4521 (N 1 7 0 45 (V (U p3672)))
lemma p4523 : M 17 12 18 14 90 0 82 1 0 0 36 := K 82 7 7 p4501 p4522
lemma p4524 : M 34 12 18 28 76 0 166 1 0 0 36 := I 76 14 14 p4523 (N 1 17 0 36 (U p4324))
lemma p4525 : M 1 3 2 0 2 0 0 1 0 0 54 := P (by decide)
lemma p4526 : M 3 3 2 0 2 0 4 1 0 0 54 := I 2 0 0 p4525 (N 1 1 0 54 (V p55))
lemma p4527 : M 1 3 2 0 2 0 0 1 0 0 56 := P (by decide)
lemma p4528 : M 3 3 2 0 2 0 4 1 0 0 56 := I 2 0 0 p4527 (N 1 1 0 56 (V p55))
lemma p4529 : M 3 3 4 0 4 0 4 1 0 0 54 := K 4 0 0 p4526 p4528
lemma p4530 : M 3 6 4 0 8 0 10 1 0 0 54 := J 0 0 0 p4529 (N 1 0 3 54 (U p874))
lemma p4531 : M 7 6 4 0 8 0 26 1 0 0 54 := I 8 0 0 p4530 (N 1 3 0 54 (V p3655))
lemma p4532 : M 3 3 1 0 1 0 4 1 0 0 58 := R (by decide)
lemma p4533 : M 3 3 1 0 0 1 4 1 0 0 59 := R (by decide)
lemma p4534 : M 3 3 2 0 1 1 4 1 0 0 58 := K 4 0 0 p4532 p4533
lemma p4535 : M 3 3 1 0 1 0 4 1 0 0 60 := R (by decide)
lemma p4536 : M 3 3 1 0 1 0 4 1 0 0 61 := R (by decide)
lemma p4537 : M 3 3 1 0 0 1 4 1 0 0 62 := R (by decide)
lemma p4538 : M 3 3 2 0 1 1 4 1 0 0 61 := K 4 0 0 p4536 p4537
lemma p4539 : M 3 3 3 0 2 1 4 1 0 0 60 := K 4 0 0 p4535 p4538
lemma p4540 : M 3 3 5 0 3 2 4 1 0 0 58 := K 4 0 0 p4534 p4539
lemma p4541 : M 3 6 5 0 6 2 10 1 0 0 58 := J 2 0 0 p4540 (N 1 0 3 58 (U p507))
lemma p4542 : M 7 6 5 1 5 4 25 1 0 0 58 := I 5 0 1 p4541 (N 1 3 0 58 (V p3658))
lemma p4543 : M 7 6 9 1 13 4 25 1 0 0 54 := K 25 0 1 p4531 p4542
lemma p4544 : M 7 12 9 5 47 0 31 1 0 0 54 := J 0 1 4 p4543 (N 1 0 6 54 (U p3670))
lemma p4545 : M 17 12 9 7 45 0 89 1 0 0 54 := I 45 5 2 p4544 (N 1 7 0 54 (V (U p3672)))
lemma p4546 : M 1 2 2 0 0 0 0 1 0 0 65 := P (by decide)
lemma p4547 : M 2 2 2 0 0 0 2 1 0 0 65 := I 0 0 0 p4546 (N 1 1 0 65 p30)
lemma p4548 : M 2 2 4 0 0 0 2 1 0 0 63 := K 2 0 0 p2393 p4547
lemma p4549 : M 2 4 4 0 8 0 2 1 0 0 63 := J 0 0 0 p4548 (N 1 0 2 63 (U p2923))
lemma p4550 : M 4 4 4 0 8 1 5 1 0 0 63 := I 8 0 0 p4549 (N 1 2 0 63 p931)
lemma p4551 : M 4 6 4 1 11 0 8 1 0 0 63 := J 0 0 1 p4550 (N 1 0 4 63 (U p929))
lemma p4552 : M 8 6 4 1 11 0 20 1 0 0 63 := I 11 1 0 p4551 (N 1 4 0 63 (V p1139))
lemma p4553 : M 2 1 3 0 0 0 1 1 0 0 67 := Q (by decide)
lemma p4554 : M 2 2 1 0 1 0 1 1 0 1 67 := R (by decide)
lemma p4555 : M 1 2 2 0 2 0 0 1 0 1 68 := P (by decide)
lemma p4556 : M 2 2 2 0 2 0 1 1 0 1 68 := I 2 0 0 p4555 (N 1 1 1 68 p8)
lemma p4557 : M 2 2 3 0 3 0 1 1 0 1 67 := K 1 0 0 p4554 p4556
lemma p4558 : M 2 3 3 0 3 0 2 1 0 0 67 := J 0 0 0 p4553 p4557
lemma p4559 : M 2 1 3 0 0 0 1 1 0 0 70 := Q (by decide)
lemma p4560 : M 2 2 1 0 1 0 1 1 0 1 70 := R (by decide)
lemma p4561 : M 1 2 2 0 2 0 0 1 0 1 71 := P (by decide)
lemma p4562 : M 2 2 2 0 2 0 1 1 0 1 71 := I 2 0 0 p4561 (N 1 1 1 71 p8)
lemma p4563 : M 2 2 3 0 3 0 1 1 0 1 70 := K 1 0 0 p4560 p4562
lemma p4564 : M 2 3 3 0 3 0 2 1 0 0 70 := J 0 0 0 p4559 p4563
lemma p4565 : M 2 3 6 0 6 0 2 1 0 0 67 := K 2 0 0 p4558 p4564
lemma p4566 : Aug 2 3 6 0 12 0 2 := Z 2 0 0 p812 p812
lemma p4567 : M 2 6 6 0 18 0 4 1 0 0 67 := J 0 0 0 p4565 (N 1 0 3 67 p4566)
lemma p4568 : M 4 6 6 0 18 1 9 1 0 0 67 := I 18 0 0 p4567 (N 1 2 0 67 p1269)
lemma p4569 : M 8 6 6 0 18 1 21 1 0 0 67 := I 18 0 0 p4568 (N 1 4 0 67 p1301)
lemma p4570 : M 8 6 10 1 29 1 20 1 0 0 63 := K 20 1 0 p4552 p4569
lemma p4571 : Aug 6 6 8 0 1 23 18 := Z 18 0 0 (V (U p1270)) (V (U p1301))
lemma p4572 : Aug 6 8 10 1 1 29 22 := Z 22 1 0 (V (U p3807)) (V p4571)
lemma p4573 : M 8 12 10 2 58 0 42 1 0 0 63 := J 0 1 1 p4570 (N 1 0 6 63 (U p4572))
lemma p4574 : M 17 12 10 4 56 0 92 1 0 0 63 := I 56 2 2 p4573 (N 1 8 0 63 (V p3672))
lemma p4575 : M 17 12 19 11 101 0 85 1 0 0 54 := K 85 7 4 p4545 p4574
lemma p4576 : Aug 8 10 12 2 58 44 0 := Z 0 1 1 (V (U p4572)) (V (U p4572))
lemma p4577 : Aug 10 12 17 4 94 0 56 := Z 56 2 2 (V (U p4576)) (V (U p3672))
lemma p4578 : Aug 12 17 19 11 0 101 87 := Z 87 7 4 (V (U p3673)) (V (U p4577))
lemma p4579 : M 34 12 19 22 90 0 172 1 0 0 54 := I 90 11 11 p4575 (N 1 17 0 54 (U p4578))
lemma p4580 : M 34 12 37 50 166 0 144 1 0 0 36 := K 144 28 22 p4524 p4579
lemma p4581 : Aug 5 6 9 3 21 2 11 := Z 11 1 2 (V (U p1220)) (V p3482)
lemma p4582 : Aug 5 9 12 5 48 20 0 := Z 0 3 2 (V p4581) (V p4059)
lemma p4583 : Aug 9 12 15 6 79 0 47 := Z 47 5 1 (V (U p4582)) (V p3725)
lemma p4584 : Aug 6 7 10 1 1 29 19 := Z 19 1 0 (V (U p934)) (V p4242)
lemma p4585 : Aug 7 10 12 2 58 38 0 := Z 0 1 1 (V (U p4584)) (V (U p4584))
lemma p4586 : Aug 4 4 8 0 1 15 8 := Z 8 0 0 p932 p489
lemma p4587 : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U p1271)) (V p932)
lemma p4588 : Aug 4 6 8 1 1 14 11 := Z 11 1 0 (V p4587) (V p2884)
lemma p4589 : Aug 4 8 10 1 2 19 14 := Z 14 0 1 (V p4586) (V p4588)
lemma p4590 : Aug 4 8 8 0 30 1 16 := Y 1 0 0 (U p4586) (U p4586)
lemma p4591 : Aug 6 8 8 2 28 0 22 := Y 0 1 1 (U p4588) (U p4588)
lemma p4592 : Aug 8 8 10 2 1 38 28 := Z 28 0 2 (V (U p4590)) (V (U p4591))
lemma p4593 : Aug 8 10 12 3 57 42 0 := Z 0 1 2 (V (U p4589)) (V (U p4592))
lemma p4594 : Aug 10 12 15 5 80 0 55 := Z 55 2 3 (V (U p4585)) (V (U p4593))
lemma p4595 : Aug 12 15 19 11 0 102 74 := Z 74 6 5 (V (U p4583)) (V (U p4594))
lemma p4596 : Aug 1 3 3 0 1 0 3 := matrix_leaf (by decide)
lemma p4597 : Aug 3 3 3 1 0 2 5 := X 0 0 1 p4596 p36
lemma p4598 : Aug 3 3 5 1 0 4 5 := Z 5 0 1 (V (U p812)) p4597
lemma p4599 : Aug 3 5 5 1 0 4 9 := Y 4 0 1 (U p2795) p4598
lemma p4600 : Aug 3 5 9 1 0 17 4 := Z 4 0 1 (V p1388) (V p4599)
lemma p4601 : Aug 3 9 10 1 0 9 17 := Z 17 1 0 (V p4600) (V p3779)
lemma p4602 : Aug 2 4 9 0 18 0 4 := Z 4 0 0 p470 p2933
lemma p4603 : Aug 2 5 9 0 18 0 6 := Z 6 0 0 (V p1225) p1155
lemma p4604 : Aug 2 9 9 0 36 0 10 := Y 0 0 0 p4602 p4603
lemma p4605 : Aug 2 4 9 0 16 1 4 := Z 4 0 0 p470 p1628
lemma p4606 : Aug 2 5 9 0 20 1 5 := Z 5 0 0 (V p865) p863
lemma p4607 : Aug 2 9 9 0 36 1 9 := Y 1 0 0 p4605 p4606
lemma p4608 : Aug 3 9 9 0 36 1 14 := X 36 0 0 p2762 p4607
lemma p4609 : Aug 5 9 9 0 36 1 24 := X 36 0 0 p4604 p4608
lemma p4610 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U p470)) (V (U p1541))
lemma p4611 : Aug 4 5 9 0 0 18 10 := Z 10 0 0 (V p4610) p4011
lemma p4612 : Aug 5 5 9 0 0 18 15 := Z 15 0 0 (V (U p1552)) p1553
lemma p4613 : Aug 5 9 9 0 36 0 25 := Y 0 0 0 (U p4611) (U p4612)
lemma p4614 : Aug 9 9 10 0 1 49 36 := Z 36 0 0 (V (U p4609)) (V (U p4613))
lemma p4615 : Aug 9 10 12 1 58 53 0 := Z 0 1 0 (V (U p4601)) (V (U p4614))
lemma p4616 : Aug 9 12 19 1 112 0 53 := Z 53 0 1 (V p3960) (V p4615)
lemma p4617 : Aug 5 5 10 0 0 20 15 := Z 15 0 0 p1553 p1553
lemma p4618 : Aug 5 5 10 0 0 30 10 := Z 10 0 0 (V p1553) (V p1553)
lemma p4619 : Aug 10 12 19 1 112 0 59 := Z 59 0 1 (V (U p3898)) (V p3920)
lemma p4620 : Aug 12 19 19 2 0 111 112 := Y 111 1 1 (U p4616) (U p4619)
lemma p4621 : Aug 12 19 34 13 0 186 100 := Z 100 11 2 (V p4595) (V p4620)
lemma p4622 : Aug 12 34 37 39 0 177 160 := Z 160 26 13 (V p4478) (V p4621)
lemma p4623 : M 68 12 37 89 127 0 304 1 0 0 36 := I 127 50 39 p4580 (N 1 34 0 36 (U p4622))
lemma p4624 : M 68 12 73 202 218 0 191 1 0 0 0 := K 191 113 89 p4480 p4623
lemma p4625 : M 2 2 1 0 0 0 2 1 68 0 0 := R (by decide)
lemma p4626 : M 2 2 1 0 0 0 2 1 68 0 1 := R (by decide)
lemma p4627 : M 2 2 2 0 0 0 2 1 68 0 0 := K 2 0 0 p4625 p4626
lemma p4628 : M 2 2 4 1 1 0 1 1 68 0 0 := K 1 0 1 p4627 (N 1 68 0 2 (U p34))
lemma p4629 : M 2 2 1 0 0 0 2 1 70 0 0 := R (by decide)
lemma p4630 : M 2 2 1 0 0 0 2 1 70 0 1 := R (by decide)
lemma p4631 : M 2 2 2 0 0 0 2 1 70 0 0 := K 2 0 0 p4629 p4630
lemma p4632 : M 2 2 4 0 2 0 2 1 70 0 0 := K 2 0 0 p4631 (N 1 70 0 2 (U p54))
lemma p4633 : M 4 2 4 1 1 0 3 1 68 0 0 := I 1 1 0 p4628 p4632
lemma p4634 : M 4 6 4 1 8 0 11 1 68 0 0 := J 0 1 0 p4633 (N 1 68 2 0 (U p932))
lemma p4635 : M 4 6 8 2 18 0 10 1 68 0 0 := K 10 1 1 p4634 (N 1 68 0 4 (V p933))
lemma p4636 : M 1 2 4 0 2 2 0 1 72 0 0 := P (by decide)
lemma p4637 : M 3 2 1 0 0 0 3 1 73 0 0 := R (by decide)
lemma p4638 : M 3 2 1 0 0 0 3 1 73 0 1 := R (by decide)
lemma p4639 : M 3 2 2 0 0 0 3 1 73 0 0 := K 3 0 0 p4637 p4638
lemma p4640 : M 3 2 4 1 1 0 2 1 73 0 0 := K 2 0 1 p4639 (N 1 73 0 2 (U (V p35)))
lemma p4641 : M 4 2 4 1 1 2 2 1 72 0 0 := I 1 0 1 p4636 p4640
lemma p4642 : M 4 6 4 1 8 2 8 1 72 0 0 := J 2 1 0 p4641 (N 1 72 2 0 (U (V p1198)))
lemma p4643 : M 4 6 8 2 18 4 7 1 72 0 0 := K 7 1 1 p4642 (N 1 72 0 4 (V (U p1526)))
lemma p4644 : M 8 6 8 4 16 4 17 1 68 0 0 := I 16 2 2 p4635 p4643
lemma p4645 : Aug 4 6 8 2 18 0 11 := Z 11 1 1 (V p1202) (V p1202)
lemma p4646 : Aug 4 6 8 2 18 4 8 := Z 8 1 1 (V p1199) (V p1199)
lemma p4647 : M 8 12 8 8 32 0 36 1 68 0 0 := J 0 4 4 p4644 (N 1 68 6 0 (U p1204))
lemma p4648 : M 2 2 1 0 0 0 2 1 76 0 0 := R (by decide)
lemma p4649 : M 2 2 1 0 0 0 2 1 76 0 1 := R (by decide)
lemma p4650 : M 2 2 2 0 0 0 2 1 76 0 0 := K 2 0 0 p4648 p4649
lemma p4651 : M 2 2 4 1 1 0 1 1 76 0 0 := K 1 0 1 p4650 (N 1 76 0 2 (U p34))
lemma p4652 : M 2 2 1 0 0 0 2 1 78 0 0 := R (by decide)
lemma p4653 : M 2 2 1 0 0 0 2 1 78 0 1 := R (by decide)
lemma p4654 : M 2 2 2 0 0 0 2 1 78 0 0 := K 2 0 0 p4652 p4653
lemma p4655 : M 2 2 4 0 2 0 2 1 78 0 0 := K 2 0 0 p4654 (N 1 78 0 2 (U p54))
lemma p4656 : M 4 2 4 1 1 0 3 1 76 0 0 := I 1 1 0 p4651 p4655
lemma p4657 : M 4 6 4 1 8 0 11 1 76 0 0 := J 0 1 0 p4656 (N 1 76 2 0 (U p932))
lemma p4658 : M 4 6 8 2 18 0 10 1 76 0 0 := K 10 1 1 p4657 (N 1 76 0 4 (V p933))
lemma p4659 : M 2 1 4 0 2 2 0 1 80 0 0 := Q (by decide)
lemma p4660 : M 1 2 4 0 3 0 1 1 80 1 0 := P (by decide)
lemma p4661 : M 1 2 4 0 3 2 0 1 81 1 0 := P (by decide)
lemma p4662 : M 2 2 4 0 3 2 1 1 80 1 0 := I 3 0 0 p4660 p4661
lemma p4663 : M 2 3 4 0 5 2 1 1 80 0 0 := J 2 0 0 p4659 p4662
lemma p4664 : M 1 3 2 0 2 0 1 1 82 0 0 := P (by decide)
lemma p4665 : M 2 1 2 0 1 0 0 1 83 0 0 := Q (by decide)
lemma p4666 : M 1 2 2 0 1 0 1 1 83 1 0 := P (by decide)
lemma p4667 : M 1 2 2 0 1 0 1 1 84 1 0 := P (by decide)
lemma p4668 : M 2 2 2 0 1 0 2 1 83 1 0 := I 1 0 0 p4666 p4667
lemma p4669 : M 2 3 2 0 2 0 2 1 83 0 0 := J 0 0 0 p4665 p4668
lemma p4670 : M 3 3 2 0 2 0 3 1 82 0 0 := I 2 0 0 p4664 p4669
lemma p4671 : M 3 3 4 0 5 1 3 1 82 0 0 := K 3 0 0 p4670 (N 1 82 0 2 (U (V (U p138))))
lemma p4672 : M 5 3 4 0 5 3 4 1 80 0 0 := I 5 0 0 p4663 p4671
lemma p4673 : M 5 6 4 0 8 3 13 1 80 0 0 := J 3 0 0 p4672 (N 1 80 3 0 (U (V p1328)))
lemma p4674 : M 5 6 8 2 18 3 11 1 80 0 0 := K 11 0 2 p4673 (N 1 80 0 4 (V (U p1330)))
lemma p4675 : M 9 6 8 4 16 3 21 1 76 0 0 := I 16 2 2 p4658 p4674
lemma p4676 : M 9 12 8 7 33 0 45 1 76 0 0 := J 0 4 3 p4675 (N 1 76 6 0 (U (V p3934)))
lemma p4677 : M 17 12 8 15 25 0 81 1 68 0 0 := I 25 8 7 p4647 p4676
lemma p4678 : Aug 10 12 17 6 90 0 54 := Z 54 3 3 (V (U p4593)) (V (U p3930))
lemma p4679 : M 17 12 18 21 79 0 75 1 68 0 0 := K 75 15 6 p4677 (N 1 68 0 8 (U (V (U p4678))))
lemma p4680 : M 3 2 1 0 0 0 3 1 85 0 0 := R (by decide)
lemma p4681 : M 3 2 1 0 0 0 3 1 85 0 1 := R (by decide)
lemma p4682 : M 3 2 2 0 0 0 3 1 85 0 0 := K 3 0 0 p4680 p4681
lemma p4683 : M 3 3 2 0 0 0 6 1 85 0 0 := J 0 0 0 p4682 (N 1 85 2 0 (U (V p247)))
lemma p4684 : M 3 3 4 0 2 0 6 1 85 0 0 := K 6 0 0 p4683 (N 1 85 0 2 (U (V (U p812))))
lemma p4685 : M 3 6 4 0 10 0 9 1 85 0 0 := J 0 0 0 p4684 (N 1 85 3 0 (U p926))
lemma p4686 : M 2 1 2 0 1 0 0 1 88 0 0 := Q (by decide)
lemma p4687 : M 1 2 2 0 1 0 1 1 88 1 0 := P (by decide)
lemma p4688 : M 1 2 2 0 1 0 1 1 89 1 0 := P (by decide)
lemma p4689 : M 2 2 2 0 1 0 2 1 88 1 0 := I 1 0 0 p4687 p4688
lemma p4690 : M 2 3 2 0 2 0 2 1 88 0 0 := J 0 0 0 p4686 p4689
lemma p4691 : M 2 3 4 0 6 0 2 1 88 0 0 := K 2 0 0 p4690 (N 1 88 0 2 (V (U p55)))
lemma p4692 : M 2 1 2 0 1 0 0 1 90 0 0 := Q (by decide)
lemma p4693 : M 1 2 2 0 1 0 1 1 90 1 0 := P (by decide)
lemma p4694 : M 1 2 2 0 1 0 1 1 91 1 0 := P (by decide)
lemma p4695 : M 2 2 2 0 1 0 2 1 90 1 0 := I 1 0 0 p4693 p4694
lemma p4696 : M 2 3 2 0 2 0 2 1 90 0 0 := J 0 0 0 p4692 p4695
lemma p4697 : M 2 3 4 0 6 0 2 1 90 0 0 := K 2 0 0 p4696 (N 1 90 0 2 (V (U p55)))
lemma p4698 : M 4 3 4 0 6 0 4 1 88 0 0 := I 6 0 0 p4691 p4697
lemma p4699 : M 4 6 4 0 10 0 12 1 88 0 0 := J 0 0 0 p4698 (N 1 88 3 0 (U p1177))
lemma p4700 : M 7 6 4 0 10 0 21 1 85 0 0 := I 10 0 0 p4685 p4699
lemma p4701 : M 7 6 9 2 21 1 19 1 85 0 0 := K 19 0 2 p4700 (N 1 85 0 4 (U (V (U p4239))))
lemma p4702 : M 7 12 9 3 46 0 38 1 85 0 0 := J 0 2 1 p4701 (N 1 85 6 0 (U p4243))
lemma p4703 : M 2 2 1 0 0 0 2 1 92 0 0 := R (by decide)
lemma p4704 : M 2 2 1 0 0 0 2 1 92 0 1 := R (by decide)
lemma p4705 : M 2 2 2 0 0 0 2 1 92 0 0 := K 2 0 0 p4703 p4704
lemma p4706 : M 2 2 4 0 2 0 2 1 92 0 0 := K 2 0 0 p4705 (N 1 92 0 2 (U p54))
lemma p4707 : M 2 2 1 0 0 0 2 1 94 0 0 := R (by decide)
lemma p4708 : M 2 2 1 0 0 0 2 1 94 0 1 := R (by decide)
lemma p4709 : M 2 2 2 0 0 0 2 1 94 0 0 := K 2 0 0 p4707 p4708
lemma p4710 : M 2 2 4 0 2 0 2 1 94 0 0 := K 2 0 0 p4709 (N 1 94 0 2 (U p54))
lemma p4711 : M 4 2 4 0 2 0 4 1 92 0 0 := I 2 0 0 p4706 p4710
lemma p4712 : M 4 5 4 0 8 0 10 1 92 0 0 := J 0 0 0 p4711 (N 1 92 2 0 (U p487))
lemma p4713 : M 2 2 1 0 0 0 2 1 96 0 0 := R (by decide)
lemma p4714 : M 2 2 1 0 0 0 2 1 96 0 1 := R (by decide)
lemma p4715 : M 2 2 2 0 0 0 2 1 96 0 0 := K 2 0 0 p4713 p4714
lemma p4716 : M 2 2 4 0 2 0 2 1 96 0 0 := K 2 0 0 p4715 (N 1 96 0 2 (U p54))
lemma p4717 : M 2 5 4 0 8 0 5 1 96 0 0 := J 0 0 0 p4716 (N 1 96 2 0 p191)
lemma p4718 : M 2 2 1 0 0 0 2 1 98 0 0 := R (by decide)
lemma p4719 : M 2 2 1 0 0 0 2 1 98 0 1 := R (by decide)
lemma p4720 : M 2 2 2 0 0 0 2 1 98 0 0 := K 2 0 0 p4718 p4719
lemma p4721 : M 2 2 4 0 2 0 2 1 98 0 0 := K 2 0 0 p4720 (N 1 98 0 2 (U p54))
lemma p4722 : M 2 2 1 0 0 0 2 1 100 0 0 := R (by decide)
lemma p4723 : M 2 2 1 0 0 0 2 1 100 0 1 := R (by decide)
lemma p4724 : M 2 2 2 0 0 0 2 1 100 0 0 := K 2 0 0 p4722 p4723
lemma p4725 : M 2 2 4 0 2 0 2 1 100 0 0 := K 2 0 0 p4724 (N 1 100 0 2 (U p54))
lemma p4726 : M 4 2 4 0 2 0 4 1 98 0 0 := I 2 0 0 p4721 p4725
lemma p4727 : M 4 5 4 0 8 0 10 1 98 0 0 := J 0 0 0 p4726 (N 1 98 2 0 (U p487))
lemma p4728 : M 6 5 4 0 8 0 15 1 96 0 0 := I 8 0 0 p4717 p4727
lemma p4729 : M 10 5 4 0 8 0 25 1 92 0 0 := I 8 0 0 p4712 p4728
lemma p4730 : M 10 5 9 0 19 3 25 1 92 0 0 := K 25 0 0 p4729 (N 1 92 0 4 (U (V p3777)))
lemma p4731 : M 10 12 9 3 46 0 57 1 92 0 0 := J 0 0 3 p4730 (N 1 92 5 0 (U (V p3929)))
lemma p4732 : M 17 12 9 6 43 0 95 1 85 0 0 := I 43 3 3 p4702 p4731
lemma p4733 : M 17 12 18 12 88 0 89 1 85 0 0 := K 89 6 6 p4732 (N 1 85 0 9 (U (V (U p4278))))
lemma p4734 : M 34 12 18 33 67 0 164 1 68 0 0 := I 67 21 12 p4679 p4733
lemma p4735 : Aug 6 6 8 1 2 23 15 := Z 15 0 1 (V (U p1293)) (V (U p1350))
lemma p4736 : Aug 6 8 12 3 44 30 0 := Z 0 2 1 (V (U p1530)) (V (U p4735))
lemma p4737 : Aug 8 12 16 4 89 0 43 := Z 43 3 1 (V (U p4736)) (V p3911)
lemma p4738 : Aug 10 12 16 3 90 0 57 := Z 57 2 1 (V (U p4576)) (V (U p3911))
lemma p4739 : Aug 12 16 18 7 0 100 86 := Z 86 4 3 (V (U p4737)) (V (U p4738))
lemma p4740 : Aug 4 6 8 0 20 4 11 := Z 11 0 0 (V p3423) (V p3423)
lemma p4741 : Aug 8 12 18 5 99 0 42 := Z 42 4 1 (V p3653) (V p3911)
lemma p4742 : Aug 12 18 34 16 0 181 91 := Z 91 7 9 (V p4739) p3900
lemma p4743 : M 34 12 36 49 158 0 148 1 68 0 0 := K 148 33 16 p4734 (N 1 68 0 18 (U (V p4742)))
lemma p4744 : M 2 2 1 0 0 0 2 1 102 0 0 := R (by decide)
lemma p4745 : M 2 2 1 0 0 0 2 1 102 0 1 := R (by decide)
lemma p4746 : M 2 2 2 0 0 0 2 1 102 0 0 := K 2 0 0 p4744 p4745
lemma p4747 : M 2 2 4 1 1 0 1 1 102 0 0 := K 1 0 1 p4746 (N 1 102 0 2 (U p34))
lemma p4748 : M 2 2 1 0 0 0 2 1 104 0 0 := R (by decide)
lemma p4749 : M 2 2 1 0 0 0 2 1 104 0 1 := R (by decide)
lemma p4750 : M 2 2 2 0 0 0 2 1 104 0 0 := K 2 0 0 p4748 p4749
lemma p4751 : M 2 2 4 0 2 0 2 1 104 0 0 := K 2 0 0 p4750 (N 1 104 0 2 (U p54))
lemma p4752 : M 4 2 4 1 1 0 3 1 102 0 0 := I 1 1 0 p4747 p4751
lemma p4753 : M 4 6 4 1 8 0 11 1 102 0 0 := J 0 1 0 p4752 (N 1 102 2 0 (U p932))
lemma p4754 : M 4 6 8 2 18 0 10 1 102 0 0 := K 10 1 1 p4753 (N 1 102 0 4 (V p933))
lemma p4755 : M 1 2 4 0 2 2 0 1 106 0 0 := P (by decide)
lemma p4756 : M 3 2 1 0 0 0 3 1 107 0 0 := R (by decide)
lemma p4757 : M 3 2 1 0 0 0 3 1 107 0 1 := R (by decide)
lemma p4758 : M 3 2 2 0 0 0 3 1 107 0 0 := K 3 0 0 p4756 p4757
lemma p4759 : M 3 2 4 1 1 0 2 1 107 0 0 := K 2 0 1 p4758 (N 1 107 0 2 (U (V p35)))
lemma p4760 : M 4 2 4 1 1 2 2 1 106 0 0 := I 1 0 1 p4755 p4759
lemma p4761 : M 4 6 4 1 8 2 8 1 106 0 0 := J 2 1 0 p4760 (N 1 106 2 0 (U (V p1198)))
lemma p4762 : M 4 6 8 2 18 4 7 1 106 0 0 := K 7 1 1 p4761 (N 1 106 0 4 (V (U p1526)))
lemma p4763 : M 8 6 8 4 16 4 17 1 102 0 0 := I 16 2 2 p4754 p4762
lemma p4764 : M 8 12 8 8 32 0 36 1 102 0 0 := J 0 4 4 p4763 (N 1 102 6 0 (U p1204))
lemma p4765 : M 2 2 1 0 0 0 2 1 110 0 0 := R (by decide)
lemma p4766 : M 2 2 1 0 0 0 2 1 110 0 1 := R (by decide)
lemma p4767 : M 2 2 2 0 0 0 2 1 110 0 0 := K 2 0 0 p4765 p4766
lemma p4768 : M 2 2 4 1 1 0 1 1 110 0 0 := K 1 0 1 p4767 (N 1 110 0 2 (U p34))
lemma p4769 : M 2 2 1 0 0 0 2 1 112 0 0 := R (by decide)
lemma p4770 : M 2 2 1 0 0 0 2 1 112 0 1 := R (by decide)
lemma p4771 : M 2 2 2 0 0 0 2 1 112 0 0 := K 2 0 0 p4769 p4770
lemma p4772 : M 2 2 4 0 2 0 2 1 112 0 0 := K 2 0 0 p4771 (N 1 112 0 2 (U p54))
lemma p4773 : M 4 2 4 1 1 0 3 1 110 0 0 := I 1 1 0 p4768 p4772
lemma p4774 : M 4 6 4 1 8 0 11 1 110 0 0 := J 0 1 0 p4773 (N 1 110 2 0 (U p932))
lemma p4775 : M 4 6 8 2 18 0 10 1 110 0 0 := K 10 1 1 p4774 (N 1 110 0 4 (V p933))
lemma p4776 : M 2 1 4 0 2 2 0 1 114 0 0 := Q (by decide)
lemma p4777 : M 1 2 4 0 3 0 1 1 114 1 0 := P (by decide)
lemma p4778 : M 1 2 4 0 3 2 0 1 115 1 0 := P (by decide)
lemma p4779 : M 2 2 4 0 3 2 1 1 114 1 0 := I 3 0 0 p4777 p4778
lemma p4780 : M 2 3 4 0 5 2 1 1 114 0 0 := J 2 0 0 p4776 p4779
lemma p4781 : M 1 3 2 0 2 0 1 1 116 0 0 := P (by decide)
lemma p4782 : M 2 1 2 0 1 0 0 1 117 0 0 := Q (by decide)
lemma p4783 : M 1 2 2 0 1 0 1 1 117 1 0 := P (by decide)
lemma p4784 : M 1 2 2 0 1 0 1 1 118 1 0 := P (by decide)
lemma p4785 : M 2 2 2 0 1 0 2 1 117 1 0 := I 1 0 0 p4783 p4784
lemma p4786 : M 2 3 2 0 2 0 2 1 117 0 0 := J 0 0 0 p4782 p4785
lemma p4787 : M 3 3 2 0 2 0 3 1 116 0 0 := I 2 0 0 p4781 p4786
lemma p4788 : M 3 3 4 0 5 1 3 1 116 0 0 := K 3 0 0 p4787 (N 1 116 0 2 (U (V (U p138))))
lemma p4789 : M 5 3 4 0 5 3 4 1 114 0 0 := I 5 0 0 p4780 p4788
lemma p4790 : M 5 6 4 0 8 3 13 1 114 0 0 := J 3 0 0 p4789 (N 1 114 3 0 (U (V p1328)))
lemma p4791 : M 5 6 8 2 18 3 11 1 114 0 0 := K 11 0 2 p4790 (N 1 114 0 4 (V (U p1330)))
lemma p4792 : M 9 6 8 4 16 3 21 1 110 0 0 := I 16 2 2 p4775 p4791
lemma p4793 : M 9 12 8 7 33 0 45 1 110 0 0 := J 0 4 3 p4792 (N 1 110 6 0 (U (V p3934)))
lemma p4794 : M 17 12 8 15 25 0 81 1 102 0 0 := I 25 8 7 p4764 p4793
lemma p4795 : M 17 12 18 21 79 0 75 1 102 0 0 := K 75 15 6 p4794 (N 1 102 0 8 (U (V (U p4678))))
lemma p4796 : M 3 2 1 0 0 0 3 1 119 0 0 := R (by decide)
lemma p4797 : M 3 2 1 0 0 0 3 1 119 0 1 := R (by decide)
lemma p4798 : M 3 2 2 0 0 0 3 1 119 0 0 := K 3 0 0 p4796 p4797
lemma p4799 : M 3 3 2 0 0 0 6 1 119 0 0 := J 0 0 0 p4798 (N 1 119 2 0 (U (V p247)))
lemma p4800 : M 3 3 4 0 2 0 6 1 119 0 0 := K 6 0 0 p4799 (N 1 119 0 2 (U (V (U p812))))
lemma p4801 : M 3 6 4 0 10 0 9 1 119 0 0 := J 0 0 0 p4800 (N 1 119 3 0 (U p926))
lemma p4802 : M 2 1 2 0 1 0 0 1 122 0 0 := Q (by decide)
lemma p4803 : M 1 2 2 0 1 0 1 1 122 1 0 := P (by decide)
lemma p4804 : M 1 2 2 0 1 0 1 1 123 1 0 := P (by decide)
lemma p4805 : M 2 2 2 0 1 0 2 1 122 1 0 := I 1 0 0 p4803 p4804
lemma p4806 : M 2 3 2 0 2 0 2 1 122 0 0 := J 0 0 0 p4802 p4805
lemma p4807 : M 2 3 4 0 6 0 2 1 122 0 0 := K 2 0 0 p4806 (N 1 122 0 2 (V (U p55)))
lemma p4808 : M 2 1 2 0 1 0 0 1 124 0 0 := Q (by decide)
lemma p4809 : M 1 2 2 0 1 0 1 1 124 1 0 := P (by decide)
lemma p4810 : M 1 2 2 0 1 0 1 1 125 1 0 := P (by decide)
lemma p4811 : M 2 2 2 0 1 0 2 1 124 1 0 := I 1 0 0 p4809 p4810
lemma p4812 : M 2 3 2 0 2 0 2 1 124 0 0 := J 0 0 0 p4808 p4811
lemma p4813 : M 2 3 4 0 6 0 2 1 124 0 0 := K 2 0 0 p4812 (N 1 124 0 2 (V (U p55)))
lemma p4814 : M 4 3 4 0 6 0 4 1 122 0 0 := I 6 0 0 p4807 p4813
lemma p4815 : M 4 6 4 0 10 0 12 1 122 0 0 := J 0 0 0 p4814 (N 1 122 3 0 (U p1177))
lemma p4816 : M 7 6 4 0 10 0 21 1 119 0 0 := I 10 0 0 p4801 p4815
lemma p4817 : M 7 6 9 2 21 1 19 1 119 0 0 := K 19 0 2 p4816 (N 1 119 0 4 (U (V (U p4239))))
lemma p4818 : M 7 12 9 3 46 0 38 1 119 0 0 := J 0 2 1 p4817 (N 1 119 6 0 (U p4243))
lemma p4819 : M 2 2 1 0 0 0 2 1 126 0 0 := R (by decide)
lemma p4820 : M 2 2 1 0 0 0 2 1 126 0 1 := R (by decide)
lemma p4821 : M 2 2 2 0 0 0 2 1 126 0 0 := K 2 0 0 p4819 p4820
lemma p4822 : M 2 2 4 0 2 0 2 1 126 0 0 := K 2 0 0 p4821 (N 1 126 0 2 (U p54))
lemma p4823 : M 2 2 1 0 0 0 2 1 128 0 0 := R (by decide)
lemma p4824 : M 2 2 1 0 0 0 2 1 128 0 1 := R (by decide)
lemma p4825 : M 2 2 2 0 0 0 2 1 128 0 0 := K 2 0 0 p4823 p4824
lemma p4826 : M 2 2 4 0 2 0 2 1 128 0 0 := K 2 0 0 p4825 (N 1 128 0 2 (U p54))
lemma p4827 : M 4 2 4 0 2 0 4 1 126 0 0 := I 2 0 0 p4822 p4826
lemma p4828 : M 4 5 4 0 8 0 10 1 126 0 0 := J 0 0 0 p4827 (N 1 126 2 0 (U p487))
lemma p4829 : M 2 2 1 0 0 0 2 1 130 0 0 := R (by decide)
lemma p4830 : M 2 2 1 0 0 0 2 1 130 0 1 := R (by decide)
lemma p4831 : M 2 2 2 0 0 0 2 1 130 0 0 := K 2 0 0 p4829 p4830
lemma p4832 : M 2 2 4 0 2 0 2 1 130 0 0 := K 2 0 0 p4831 (N 1 130 0 2 (U p54))
lemma p4833 : M 2 5 4 0 8 0 5 1 130 0 0 := J 0 0 0 p4832 (N 1 130 2 0 p191)
lemma p4834 : M 2 2 1 0 0 0 2 1 132 0 0 := R (by decide)
lemma p4835 : M 2 2 1 0 0 0 2 1 132 0 1 := R (by decide)
lemma p4836 : M 2 2 2 0 0 0 2 1 132 0 0 := K 2 0 0 p4834 p4835
lemma p4837 : M 2 2 4 0 2 0 2 1 132 0 0 := K 2 0 0 p4836 (N 1 132 0 2 (U p54))
lemma p4838 : M 2 2 1 0 0 0 2 1 134 0 0 := R (by decide)
lemma p4839 : M 2 2 1 0 0 0 2 1 134 0 1 := R (by decide)
lemma p4840 : M 2 2 2 0 0 0 2 1 134 0 0 := K 2 0 0 p4838 p4839
lemma p4841 : M 2 2 4 0 2 0 2 1 134 0 0 := K 2 0 0 p4840 (N 1 134 0 2 (U p54))
lemma p4842 : M 4 2 4 0 2 0 4 1 132 0 0 := I 2 0 0 p4837 p4841
lemma p4843 : M 4 5 4 0 8 0 10 1 132 0 0 := J 0 0 0 p4842 (N 1 132 2 0 (U p487))
lemma p4844 : M 6 5 4 0 8 0 15 1 130 0 0 := I 8 0 0 p4833 p4843
lemma p4845 : M 10 5 4 0 8 0 25 1 126 0 0 := I 8 0 0 p4828 p4844
lemma p4846 : M 10 5 9 0 19 3 25 1 126 0 0 := K 25 0 0 p4845 (N 1 126 0 4 (U (V p3777)))
lemma p4847 : M 10 12 9 3 46 0 57 1 126 0 0 := J 0 0 3 p4846 (N 1 126 5 0 (U (V p3929)))
lemma p4848 : M 17 12 9 6 43 0 95 1 119 0 0 := I 43 3 3 p4818 p4847
lemma p4849 : M 17 12 18 12 88 0 89 1 119 0 0 := K 89 6 6 p4848 (N 1 119 0 9 (U (V (U p4278))))
lemma p4850 : M 34 12 18 33 67 0 164 1 102 0 0 := I 67 21 12 p4795 p4849
lemma p4851 : M 34 12 36 49 158 0 148 1 102 0 0 := K 148 33 16 p4850 (N 1 102 0 18 (U (V p4742)))
lemma p4852 : M 68 12 36 98 109 0 296 1 68 0 0 := I 109 49 49 p4743 p4851
lemma p4853 : Aug 8 8 12 8 34 36 0 := Z 0 4 4 (V (U p2121)) (V (U p2121))
lemma p4854 : Aug 8 12 17 15 81 0 27 := Z 27 8 7 (V (U p4853)) (V p3935)
lemma p4855 : Aug 12 17 18 21 0 81 75 := Z 75 15 6 (V (U p4854)) (V (U p4678))
lemma p4856 : Aug 12 18 34 42 0 150 60 := Z 60 21 21 (V p4855) (V p4855)
lemma p4857 : Aug 3 3 6 0 2 6 5 := Z 5 0 0 p826 p826
lemma p4858 : Aug 9 9 12 9 38 42 0 := Z 0 9 0 (U (V (U p3701))) (V (U p4192))
lemma p4859 : Aug 9 12 17 15 76 0 36 := Z 36 6 9 (V (U p3645)) (V p4858)
lemma p4860 : Aug 2 4 8 0 12 0 5 := Z 5 0 0 p1200 p1200
lemma p4861 : Aug 4 5 8 0 3 12 11 := Y 12 0 0 (U p4860) (U p3798)
lemma p4862 : Aug 5 6 8 3 17 0 13 := Y 0 3 0 (U p3737) (U p4861)
lemma p4863 : Aug 6 8 10 3 2 29 17 := Z 17 3 0 (V (U p4862)) (V (U p3893))
lemma p4864 : Aug 8 10 12 5 55 38 0 := Z 0 3 2 (V (U p4863)) (V (U p3945))
lemma p4865 : Aug 6 9 10 3 3 27 21 := Z 21 0 3 (V (U p3962)) (V p1420)
lemma p4866 : Aug 9 10 12 6 54 42 0 := Z 0 3 3 (V (U p4865)) (V (U p4865))
lemma p4867 : Aug 10 12 17 11 80 0 49 := Z 49 5 6 (V (U p4864)) (V (U p4866))
lemma p4868 : Aug 12 17 19 26 0 85 65 := Z 65 15 11 (V (U p4859)) (V (U p4867))
lemma p4869 : Aug 8 10 12 0 60 48 0 := Z 0 0 0 (V (U p2944)) (V (U p2944))
lemma p4870 : Aug 10 12 17 1 100 0 59 := Z 59 0 1 (V (U p4869)) (V (U p3725))
lemma p4871 : Aug 12 17 19 7 0 104 94 := Z 94 6 1 (V (U p4278)) (V (U p4870))
lemma p4872 : Aug 12 19 34 33 0 159 78 := Z 78 26 7 (V p4868) (V p4871)
lemma p4873 : Aug 12 34 37 75 0 138 117 := Z 117 42 33 (V p4856) (V p4872)
lemma p4874 : Aug 12 17 18 12 0 90 89 := Z 89 6 6 (V (U p4278)) (V (U p4278))
lemma p4875 : Aug 12 18 34 24 0 178 78 := Z 78 12 12 (V p4874) (V p4874)
lemma p4876 : Aug 12 19 34 14 0 188 97 := Z 97 7 7 (V p4871) (V p4871)
lemma p4877 : Aug 12 34 37 38 0 175 164 := Z 164 24 14 (V p4875) (V p4876)
lemma p4878 : Aug 12 37 68 113 0 281 100 := Z 100 75 38 (V p4873) (V p4877)
lemma p4879 : M 68 12 73 211 209 0 183 1 68 0 0 := K 183 98 113 p4852 (N 1 68 0 36 (U (V p4878)))
lemma p4880 : M 136 12 73 413 7 0 374 1 0 0 0 := I 7 202 211 p4624 p4879
lemma p4881 : M 1 4 2 0 4 0 0 1 0 0 73 := P (by decide)
lemma p4882 : M 2 4 2 0 4 1 0 1 0 0 73 := I 4 0 0 p4881 (N 1 1 0 73 (V p13))
lemma p4883 : M 2 6 2 0 5 1 2 1 0 0 73 := J 1 0 0 p4882 (N 1 0 4 73 p24)
lemma p4884 : M 4 6 2 0 5 1 9 1 0 0 73 := I 5 0 0 p4883 (N 1 2 0 73 (V p1267))
lemma p4885 : M 2 1 3 0 0 0 1 1 0 0 75 := Q (by decide)
lemma p4886 : M 2 2 1 0 1 0 1 1 0 1 75 := R (by decide)
lemma p4887 : M 1 2 2 0 2 0 0 1 0 1 76 := P (by decide)
lemma p4888 : M 2 2 2 0 2 0 1 1 0 1 76 := I 2 0 0 p4887 (N 1 1 1 76 p8)
lemma p4889 : M 2 2 3 0 3 0 1 1 0 1 75 := K 1 0 0 p4886 p4888
lemma p4890 : M 2 3 3 0 3 0 2 1 0 0 75 := J 0 0 0 p4885 p4889
lemma p4891 : M 2 1 3 0 0 0 1 1 0 0 78 := Q (by decide)
lemma p4892 : M 2 2 1 0 1 0 1 1 0 1 78 := R (by decide)
lemma p4893 : M 1 2 2 0 2 0 0 1 0 1 79 := P (by decide)
lemma p4894 : M 2 2 2 0 2 0 1 1 0 1 79 := I 2 0 0 p4893 (N 1 1 1 79 p8)
lemma p4895 : M 2 2 3 0 3 0 1 1 0 1 78 := K 1 0 0 p4892 p4894
lemma p4896 : M 2 3 3 0 3 0 2 1 0 0 78 := J 0 0 0 p4891 p4895
lemma p4897 : M 2 3 6 0 6 0 2 1 0 0 75 := K 2 0 0 p4890 p4896
lemma p4898 : M 2 6 6 0 18 0 4 1 0 0 75 := J 0 0 0 p4897 (N 1 0 3 75 p4566)
lemma p4899 : M 4 6 6 0 18 1 9 1 0 0 75 := I 18 0 0 p4898 (N 1 2 0 75 p1269)
lemma p4900 : M 4 6 8 0 23 2 9 1 0 0 73 := K 9 0 0 p4884 p4899
lemma p4901 : Aug 4 6 8 0 23 2 11 := Z 11 0 0 (V (U p1268)) p1270
lemma p4902 : M 8 6 8 0 23 4 20 1 0 0 73 := I 23 0 0 p4900 (N 1 4 0 73 p4901)
lemma p4903 : M 8 12 8 4 41 0 40 1 0 0 73 := J 0 0 4 p4902 (N 1 0 6 73 (U p3632))
lemma p4904 : M 16 12 8 8 37 0 82 1 0 0 73 := I 37 4 4 p4903 (N 1 8 0 73 (V p3633))
lemma p4905 : M 2 4 4 0 8 0 2 1 0 0 81 := J 0 0 0 p2458 (N 1 0 2 81 (U p2923))
lemma p4906 : M 4 4 4 0 8 1 5 1 0 0 81 := I 8 0 0 p4905 (N 1 2 0 81 p931)
lemma p4907 : M 4 6 4 1 11 0 8 1 0 0 81 := J 0 0 1 p4906 (N 1 0 4 81 (U p929))
lemma p4908 : M 8 6 4 1 11 0 20 1 0 0 81 := I 11 1 0 p4907 (N 1 4 0 81 (V p1139))
lemma p4909 : M 2 1 3 0 0 0 1 1 0 0 85 := Q (by decide)
lemma p4910 : M 2 2 1 0 1 0 1 1 0 1 85 := R (by decide)
lemma p4911 : M 1 2 2 0 2 0 0 1 0 1 86 := P (by decide)
lemma p4912 : M 2 2 2 0 2 0 1 1 0 1 86 := I 2 0 0 p4911 (N 1 1 1 86 p8)
lemma p4913 : M 2 2 3 0 3 0 1 1 0 1 85 := K 1 0 0 p4910 p4912
lemma p4914 : M 2 3 3 0 3 0 2 1 0 0 85 := J 0 0 0 p4909 p4913
lemma p4915 : M 2 1 3 0 0 0 1 1 0 0 88 := Q (by decide)
lemma p4916 : M 2 2 1 0 1 0 1 1 0 1 88 := R (by decide)
lemma p4917 : M 1 2 2 0 2 0 0 1 0 1 89 := P (by decide)
lemma p4918 : M 2 2 2 0 2 0 1 1 0 1 89 := I 2 0 0 p4917 (N 1 1 1 89 p8)
lemma p4919 : M 2 2 3 0 3 0 1 1 0 1 88 := K 1 0 0 p4916 p4918
lemma p4920 : M 2 3 3 0 3 0 2 1 0 0 88 := J 0 0 0 p4915 p4919
lemma p4921 : M 2 3 6 0 6 0 2 1 0 0 85 := K 2 0 0 p4914 p4920
lemma p4922 : M 2 6 6 0 18 0 4 1 0 0 85 := J 0 0 0 p4921 (N 1 0 3 85 p4566)
lemma p4923 : M 4 6 6 0 18 1 9 1 0 0 85 := I 18 0 0 p4922 (N 1 2 0 85 p1269)
lemma p4924 : M 8 6 6 0 18 1 21 1 0 0 85 := I 18 0 0 p4923 (N 1 4 0 85 p1301)
lemma p4925 : M 8 6 10 1 29 1 20 1 0 0 81 := K 20 1 0 p4908 p4924
lemma p4926 : M 8 12 10 2 58 0 42 1 0 0 81 := J 0 1 1 p4925 (N 1 0 6 81 (U p4572))
lemma p4927 : M 16 12 10 4 56 0 86 1 0 0 81 := I 56 2 2 p4926 (N 1 8 0 81 (V p4576))
lemma p4928 : M 16 12 18 12 93 0 78 1 0 0 73 := K 78 8 4 p4904 p4927
lemma p4929 : Aug 8 12 18 6 99 0 40 := Z 40 4 2 (V p3633) (V p4576)
lemma p4930 : Aug 12 18 18 9 0 96 97 := Y 96 6 3 (U p4929) (U p3943)
lemma p4931 : M 34 12 18 21 84 0 175 1 0 0 73 := I 84 12 9 p4928 (N 1 16 0 73 (U p4930))
lemma p4932 : M 1 4 2 0 4 0 0 1 0 0 91 := P (by decide)
lemma p4933 : M 2 4 2 0 4 1 0 1 0 0 91 := I 4 0 0 p4932 (N 1 1 0 91 (V p13))
lemma p4934 : M 2 6 2 0 5 1 2 1 0 0 91 := J 1 0 0 p4933 (N 1 0 4 91 p24)
lemma p4935 : M 4 6 2 0 5 1 9 1 0 0 91 := I 5 0 0 p4934 (N 1 2 0 91 (V p1267))
lemma p4936 : M 2 1 3 0 0 0 1 1 0 0 93 := Q (by decide)
lemma p4937 : M 2 2 1 0 1 0 1 1 0 1 93 := R (by decide)
lemma p4938 : M 1 2 2 0 2 0 0 1 0 1 94 := P (by decide)
lemma p4939 : M 2 2 2 0 2 0 1 1 0 1 94 := I 2 0 0 p4938 (N 1 1 1 94 p8)
lemma p4940 : M 2 2 3 0 3 0 1 1 0 1 93 := K 1 0 0 p4937 p4939
lemma p4941 : M 2 3 3 0 3 0 2 1 0 0 93 := J 0 0 0 p4936 p4940
lemma p4942 : M 2 1 3 0 0 0 1 1 0 0 96 := Q (by decide)
lemma p4943 : M 2 2 1 0 1 0 1 1 0 1 96 := R (by decide)
lemma p4944 : M 1 2 2 0 2 0 0 1 0 1 97 := P (by decide)
lemma p4945 : M 2 2 2 0 2 0 1 1 0 1 97 := I 2 0 0 p4944 (N 1 1 1 97 p8)
lemma p4946 : M 2 2 3 0 3 0 1 1 0 1 96 := K 1 0 0 p4943 p4945
lemma p4947 : M 2 3 3 0 3 0 2 1 0 0 96 := J 0 0 0 p4942 p4946
lemma p4948 : M 2 3 6 0 6 0 2 1 0 0 93 := K 2 0 0 p4941 p4947
lemma p4949 : M 2 6 6 0 18 0 4 1 0 0 93 := J 0 0 0 p4948 (N 1 0 3 93 p4566)
lemma p4950 : M 4 6 6 0 18 1 9 1 0 0 93 := I 18 0 0 p4949 (N 1 2 0 93 p1269)
lemma p4951 : M 4 6 8 0 23 2 9 1 0 0 91 := K 9 0 0 p4935 p4950
lemma p4952 : M 8 6 8 0 23 4 20 1 0 0 91 := I 23 0 0 p4951 (N 1 4 0 91 p4901)
lemma p4953 : M 8 12 8 4 41 0 40 1 0 0 91 := J 0 0 4 p4952 (N 1 0 6 91 (U p3632))
lemma p4954 : M 16 12 8 8 37 0 82 1 0 0 91 := I 37 4 4 p4953 (N 1 8 0 91 (V p3633))
lemma p4955 : M 1 2 2 0 0 0 0 1 0 0 99 := P (by decide)
lemma p4956 : M 2 2 2 0 0 0 2 1 0 0 99 := I 0 0 0 p4955 (N 1 1 0 99 p30)
lemma p4957 : M 1 2 2 0 0 0 0 1 0 0 101 := P (by decide)
lemma p4958 : M 2 2 2 0 0 0 2 1 0 0 101 := I 0 0 0 p4957 (N 1 1 0 101 p30)
lemma p4959 : M 2 2 4 0 0 0 2 1 0 0 99 := K 2 0 0 p4956 p4958
lemma p4960 : M 2 4 4 0 8 0 2 1 0 0 99 := J 0 0 0 p4959 (N 1 0 2 99 (U p2923))
lemma p4961 : M 4 4 4 0 8 1 5 1 0 0 99 := I 8 0 0 p4960 (N 1 2 0 99 p931)
lemma p4962 : M 4 6 4 1 11 0 8 1 0 0 99 := J 0 0 1 p4961 (N 1 0 4 99 (U p929))
lemma p4963 : M 8 6 4 1 11 0 20 1 0 0 99 := I 11 1 0 p4962 (N 1 4 0 99 (V p1139))
lemma p4964 : M 2 1 3 0 0 0 1 1 0 0 103 := Q (by decide)
lemma p4965 : M 2 2 1 0 1 0 1 1 0 1 103 := R (by decide)
lemma p4966 : M 1 2 2 0 2 0 0 1 0 1 104 := P (by decide)
lemma p4967 : M 2 2 2 0 2 0 1 1 0 1 104 := I 2 0 0 p4966 (N 1 1 1 104 p8)
lemma p4968 : M 2 2 3 0 3 0 1 1 0 1 103 := K 1 0 0 p4965 p4967
lemma p4969 : M 2 3 3 0 3 0 2 1 0 0 103 := J 0 0 0 p4964 p4968
lemma p4970 : M 2 1 3 0 0 0 1 1 0 0 106 := Q (by decide)
lemma p4971 : M 2 2 1 0 1 0 1 1 0 1 106 := R (by decide)
lemma p4972 : M 1 2 2 0 2 0 0 1 0 1 107 := P (by decide)
lemma p4973 : M 2 2 2 0 2 0 1 1 0 1 107 := I 2 0 0 p4972 (N 1 1 1 107 p8)
lemma p4974 : M 2 2 3 0 3 0 1 1 0 1 106 := K 1 0 0 p4971 p4973
lemma p4975 : M 2 3 3 0 3 0 2 1 0 0 106 := J 0 0 0 p4970 p4974
lemma p4976 : M 2 3 6 0 6 0 2 1 0 0 103 := K 2 0 0 p4969 p4975
lemma p4977 : M 2 6 6 0 18 0 4 1 0 0 103 := J 0 0 0 p4976 (N 1 0 3 103 p4566)
lemma p4978 : M 4 6 6 0 18 1 9 1 0 0 103 := I 18 0 0 p4977 (N 1 2 0 103 p1269)
lemma p4979 : M 8 6 6 0 18 1 21 1 0 0 103 := I 18 0 0 p4978 (N 1 4 0 103 p1301)
lemma p4980 : M 8 6 10 1 29 1 20 1 0 0 99 := K 20 1 0 p4963 p4979
lemma p4981 : M 8 12 10 2 58 0 42 1 0 0 99 := J 0 1 1 p4980 (N 1 0 6 99 (U p4572))
lemma p4982 : M 16 12 10 4 56 0 86 1 0 0 99 := I 56 2 2 p4981 (N 1 8 0 99 (V p4576))
lemma p4983 : M 16 12 18 12 93 0 78 1 0 0 91 := K 78 8 4 p4954 p4982
lemma p4984 : M 34 12 18 21 84 0 175 1 0 0 91 := I 84 12 9 p4983 (N 1 16 0 91 (U p4930))
lemma p4985 : M 34 12 36 42 168 0 154 1 0 0 73 := K 154 21 21 p4931 p4984
lemma p4986 : Aug 8 12 16 8 84 0 37 := Z 37 4 4 (V (U p3633)) (V (U p3633))
lemma p4987 : Aug 10 12 16 4 88 0 56 := Z 56 2 2 (V (U p4576)) (V (U p4576))
lemma p4988 : Aug 12 16 18 12 0 93 80 := Z 80 8 4 (V (U p4986)) (V (U p4987))
lemma p4989 : Aug 12 18 34 21 0 177 84 := Z 84 12 9 (V p4988) (V p4930)
lemma p4990 : Aug 12 34 36 42 0 168 156 := Z 156 21 21 (V p4989) (V p4989)
lemma p4991 : M 68 12 36 84 126 0 310 1 0 0 73 := I 126 42 42 p4985 (N 1 34 0 73 (U p4990))
lemma p4992 : M 1 4 2 0 4 0 0 1 0 0 109 := P (by decide)
lemma p4993 : M 2 4 2 0 4 1 0 1 0 0 109 := I 4 0 0 p4992 (N 1 1 0 109 (V p13))
lemma p4994 : M 2 6 2 0 5 1 2 1 0 0 109 := J 1 0 0 p4993 (N 1 0 4 109 p24)
lemma p4995 : M 4 6 2 0 5 1 9 1 0 0 109 := I 5 0 0 p4994 (N 1 2 0 109 (V p1267))
lemma p4996 : M 2 1 3 0 0 0 1 1 0 0 111 := Q (by decide)
lemma p4997 : M 2 2 1 0 1 0 1 1 0 1 111 := R (by decide)
lemma p4998 : M 1 2 2 0 2 0 0 1 0 1 112 := P (by decide)
lemma p4999 : M 2 2 2 0 2 0 1 1 0 1 112 := I 2 0 0 p4998 (N 1 1 1 112 p8)
lemma p5000 : M 2 2 3 0 3 0 1 1 0 1 111 := K 1 0 0 p4997 p4999
lemma p5001 : M 2 3 3 0 3 0 2 1 0 0 111 := J 0 0 0 p4996 p5000
lemma p5002 : M 2 1 3 0 0 0 1 1 0 0 114 := Q (by decide)
lemma p5003 : M 2 2 1 0 1 0 1 1 0 1 114 := R (by decide)
lemma p5004 : M 1 2 2 0 2 0 0 1 0 1 115 := P (by decide)
lemma p5005 : M 2 2 2 0 2 0 1 1 0 1 115 := I 2 0 0 p5004 (N 1 1 1 115 p8)
lemma p5006 : M 2 2 3 0 3 0 1 1 0 1 114 := K 1 0 0 p5003 p5005
lemma p5007 : M 2 3 3 0 3 0 2 1 0 0 114 := J 0 0 0 p5002 p5006
lemma p5008 : M 2 3 6 0 6 0 2 1 0 0 111 := K 2 0 0 p5001 p5007
lemma p5009 : M 2 6 6 0 18 0 4 1 0 0 111 := J 0 0 0 p5008 (N 1 0 3 111 p4566)
lemma p5010 : M 4 6 6 0 18 1 9 1 0 0 111 := I 18 0 0 p5009 (N 1 2 0 111 p1269)
lemma p5011 : M 4 6 8 0 23 2 9 1 0 0 109 := K 9 0 0 p4995 p5010
lemma p5012 : M 8 6 8 0 23 4 20 1 0 0 109 := I 23 0 0 p5011 (N 1 4 0 109 p4901)
lemma p5013 : M 8 12 8 4 41 0 40 1 0 0 109 := J 0 0 4 p5012 (N 1 0 6 109 (U p3632))
lemma p5014 : M 16 12 8 8 37 0 82 1 0 0 109 := I 37 4 4 p5013 (N 1 8 0 109 (V p3633))
lemma p5015 : M 1 2 2 0 0 0 0 1 0 0 117 := P (by decide)
lemma p5016 : M 2 2 2 0 0 0 2 1 0 0 117 := I 0 0 0 p5015 (N 1 1 0 117 p30)
lemma p5017 : M 1 2 2 0 0 0 0 1 0 0 119 := P (by decide)
lemma p5018 : M 2 2 2 0 0 0 2 1 0 0 119 := I 0 0 0 p5017 (N 1 1 0 119 p30)
lemma p5019 : M 2 2 4 0 0 0 2 1 0 0 117 := K 2 0 0 p5016 p5018
lemma p5020 : M 2 4 4 0 8 0 2 1 0 0 117 := J 0 0 0 p5019 (N 1 0 2 117 (U p2923))
lemma p5021 : M 4 4 4 0 8 1 5 1 0 0 117 := I 8 0 0 p5020 (N 1 2 0 117 p931)
lemma p5022 : M 4 6 4 1 11 0 8 1 0 0 117 := J 0 0 1 p5021 (N 1 0 4 117 (U p929))
lemma p5023 : M 8 6 4 1 11 0 20 1 0 0 117 := I 11 1 0 p5022 (N 1 4 0 117 (V p1139))
lemma p5024 : M 2 1 3 0 0 0 1 1 0 0 121 := Q (by decide)
lemma p5025 : M 2 2 1 0 1 0 1 1 0 1 121 := R (by decide)
lemma p5026 : M 1 2 2 0 2 0 0 1 0 1 122 := P (by decide)
lemma p5027 : M 2 2 2 0 2 0 1 1 0 1 122 := I 2 0 0 p5026 (N 1 1 1 122 p8)
lemma p5028 : M 2 2 3 0 3 0 1 1 0 1 121 := K 1 0 0 p5025 p5027
lemma p5029 : M 2 3 3 0 3 0 2 1 0 0 121 := J 0 0 0 p5024 p5028
lemma p5030 : M 2 1 3 0 0 0 1 1 0 0 124 := Q (by decide)
lemma p5031 : M 2 2 1 0 1 0 1 1 0 1 124 := R (by decide)
lemma p5032 : M 1 2 2 0 2 0 0 1 0 1 125 := P (by decide)
lemma p5033 : M 2 2 2 0 2 0 1 1 0 1 125 := I 2 0 0 p5032 (N 1 1 1 125 p8)
lemma p5034 : M 2 2 3 0 3 0 1 1 0 1 124 := K 1 0 0 p5031 p5033
lemma p5035 : M 2 3 3 0 3 0 2 1 0 0 124 := J 0 0 0 p5030 p5034
lemma p5036 : M 2 3 6 0 6 0 2 1 0 0 121 := K 2 0 0 p5029 p5035
lemma p5037 : M 2 6 6 0 18 0 4 1 0 0 121 := J 0 0 0 p5036 (N 1 0 3 121 p4566)
lemma p5038 : M 4 6 6 0 18 1 9 1 0 0 121 := I 18 0 0 p5037 (N 1 2 0 121 p1269)
lemma p5039 : M 8 6 6 0 18 1 21 1 0 0 121 := I 18 0 0 p5038 (N 1 4 0 121 p1301)
lemma p5040 : M 8 6 10 1 29 1 20 1 0 0 117 := K 20 1 0 p5023 p5039
lemma p5041 : M 8 12 10 2 58 0 42 1 0 0 117 := J 0 1 1 p5040 (N 1 0 6 117 (U p4572))
lemma p5042 : M 16 12 10 4 56 0 86 1 0 0 117 := I 56 2 2 p5041 (N 1 8 0 117 (V p4576))
lemma p5043 : M 16 12 18 12 93 0 78 1 0 0 109 := K 78 8 4 p5014 p5042
lemma p5044 : M 34 12 18 21 84 0 175 1 0 0 109 := I 84 12 9 p5043 (N 1 16 0 109 (U p4930))
lemma p5045 : M 2 1 2 0 0 0 1 1 0 0 127 := Q (by decide)
lemma p5046 : M 1 2 2 0 2 0 0 1 0 1 127 := P (by decide)
lemma p5047 : M 2 2 2 0 2 0 1 1 0 1 127 := I 2 0 0 p5046 (N 1 1 1 127 p8)
lemma p5048 : M 2 3 2 0 2 0 2 1 0 0 127 := J 0 0 0 p5045 p5047
lemma p5049 : M 2 1 2 0 0 0 1 1 0 0 129 := Q (by decide)
lemma p5050 : M 1 2 2 0 2 0 0 1 0 1 129 := P (by decide)
lemma p5051 : M 2 2 2 0 2 0 1 1 0 1 129 := I 2 0 0 p5050 (N 1 1 1 129 p8)
lemma p5052 : M 2 3 2 0 2 0 2 1 0 0 129 := J 0 0 0 p5049 p5051
lemma p5053 : M 2 3 4 0 4 0 2 1 0 0 127 := K 2 0 0 p5048 p5052
lemma p5054 : M 4 3 4 0 4 0 6 1 0 0 127 := I 4 0 0 p5053 (N 1 2 0 127 p460)
lemma p5055 : M 4 6 4 0 12 0 10 1 0 0 127 := J 0 0 0 p5054 (N 1 0 3 127 (U (V p1177)))
lemma p5056 : M 8 6 4 0 12 0 22 1 0 0 127 := I 12 0 0 p5055 (N 1 4 0 127 (V p1139))
lemma p5057 : M 2 1 2 0 0 0 1 1 0 0 131 := Q (by decide)
lemma p5058 : M 1 2 2 0 2 0 0 1 0 1 131 := P (by decide)
lemma p5059 : M 2 2 2 0 2 0 1 1 0 1 131 := I 2 0 0 p5058 (N 1 1 1 131 p8)
lemma p5060 : M 2 3 2 0 2 0 2 1 0 0 131 := J 0 0 0 p5057 p5059
lemma p5061 : M 4 3 2 2 0 0 3 1 0 0 131 := I 0 0 2 p5060 (N 1 2 0 131 (V p193))
lemma p5062 : M 2 1 3 0 0 0 1 1 0 0 133 := Q (by decide)
lemma p5063 : M 2 2 1 0 1 0 1 1 0 1 133 := R (by decide)
lemma p5064 : M 1 2 2 0 2 0 0 1 0 1 134 := P (by decide)
lemma p5065 : M 2 2 2 0 2 0 1 1 0 1 134 := I 2 0 0 p5064 (N 1 1 1 134 p8)
lemma p5066 : M 2 2 3 0 3 0 1 1 0 1 133 := K 1 0 0 p5063 p5065
lemma p5067 : M 2 3 3 0 3 0 2 1 0 0 133 := J 0 0 0 p5062 p5066
lemma p5068 : M 4 3 3 0 3 1 5 1 0 0 133 := I 3 0 0 p5067 (N 1 2 0 133 p138)
lemma p5069 : M 4 3 5 2 3 1 3 1 0 0 131 := K 3 2 0 p5061 p5068
lemma p5070 : M 4 6 5 3 9 0 7 1 0 0 131 := J 0 2 1 p5069 (N 1 0 3 131 (U p469))
lemma p5071 : M 8 6 5 3 9 2 19 1 0 0 131 := I 9 3 0 p5070 (N 1 4 0 131 (V p1319))
lemma p5072 : M 8 6 9 3 21 2 19 1 0 0 127 := K 19 0 3 p5056 p5071
lemma p5073 : M 8 12 9 5 45 0 39 1 0 0 127 := J 0 3 2 p5072 (N 1 0 6 127 (U p3677))
lemma p5074 : M 16 12 9 10 40 0 80 1 0 0 127 := I 40 5 5 p5073 (N 1 8 0 127 (V p3679))
lemma p5075 : M 1 2 2 0 0 0 0 1 0 0 136 := P (by decide)
lemma p5076 : M 2 2 2 0 0 0 2 1 0 0 136 := I 0 0 0 p5075 (N 1 1 0 136 p30)
lemma p5077 : M 1 2 2 0 0 0 0 1 0 0 138 := P (by decide)
lemma p5078 : M 2 2 2 0 0 0 2 1 0 0 138 := I 0 0 0 p5077 (N 1 1 0 138 p30)
lemma p5079 : M 2 2 4 0 0 0 2 1 0 0 136 := K 2 0 0 p5076 p5078
lemma p5080 : M 2 4 4 0 8 0 2 1 0 0 136 := J 0 0 0 p5079 (N 1 0 2 136 (U p2923))
lemma p5081 : M 4 4 4 0 8 1 5 1 0 0 136 := I 8 0 0 p5080 (N 1 2 0 136 p931)
lemma p5082 : M 4 6 4 1 11 0 8 1 0 0 136 := J 0 0 1 p5081 (N 1 0 4 136 (U p929))
lemma p5083 : M 8 6 4 1 11 0 20 1 0 0 136 := I 11 1 0 p5082 (N 1 4 0 136 (V p1139))
lemma p5084 : M 2 1 3 0 0 0 1 1 0 0 140 := Q (by decide)
lemma p5085 : M 2 2 1 0 1 0 1 1 0 1 140 := R (by decide)
lemma p5086 : M 1 2 2 0 2 0 0 1 0 1 141 := P (by decide)
lemma p5087 : M 2 2 2 0 2 0 1 1 0 1 141 := I 2 0 0 p5086 (N 1 1 1 141 p8)
lemma p5088 : M 2 2 3 0 3 0 1 1 0 1 140 := K 1 0 0 p5085 p5087
lemma p5089 : M 2 3 3 0 3 0 2 1 0 0 140 := J 0 0 0 p5084 p5088
lemma p5090 : M 2 1 3 0 0 0 1 1 0 0 143 := Q (by decide)
lemma p5091 : M 2 2 1 0 1 0 1 1 0 1 143 := R (by decide)
lemma p5092 : M 1 2 2 0 2 0 0 1 0 1 144 := P (by decide)
lemma p5093 : M 2 2 2 0 2 0 1 1 0 1 144 := I 2 0 0 p5092 (N 1 1 1 144 p8)
lemma p5094 : M 2 2 3 0 3 0 1 1 0 1 143 := K 1 0 0 p5091 p5093
lemma p5095 : M 2 3 3 0 3 0 2 1 0 0 143 := J 0 0 0 p5090 p5094
lemma p5096 : M 2 3 6 0 6 0 2 1 0 0 140 := K 2 0 0 p5089 p5095
lemma p5097 : M 2 6 6 0 18 0 4 1 0 0 140 := J 0 0 0 p5096 (N 1 0 3 140 p4566)
lemma p5098 : M 4 6 6 0 18 1 9 1 0 0 140 := I 18 0 0 p5097 (N 1 2 0 140 p1269)
lemma p5099 : M 8 6 6 0 18 1 21 1 0 0 140 := I 18 0 0 p5098 (N 1 4 0 140 p1301)
lemma p5100 : M 8 6 10 1 29 1 20 1 0 0 136 := K 20 1 0 p5083 p5099
lemma p5101 : M 8 12 10 2 58 0 42 1 0 0 136 := J 0 1 1 p5100 (N 1 0 6 136 (U p4572))
lemma p5102 : M 16 12 10 4 56 0 86 1 0 0 136 := I 56 2 2 p5101 (N 1 8 0 136 (V p4576))
lemma p5103 : M 16 12 19 14 96 0 76 1 0 0 127 := K 76 10 4 p5074 p5102
lemma p5104 : Aug 5 6 9 1 24 1 14 := Z 14 0 1 (V (U p1390)) (V p3459)
lemma p5105 : Aug 6 9 10 2 2 28 23 := Z 23 1 1 (V (U p5104)) (V (U p5104))
lemma p5106 : Aug 9 10 12 4 56 46 0 := Z 0 2 2 (V (U p5105)) (V (U p5105))
lemma p5107 : Aug 9 12 18 9 97 0 41 := Z 41 5 4 (V (U p3679)) (V p5106)
lemma p5108 : Aug 12 18 19 11 0 99 95 := Z 95 9 2 (V (U p5107)) (V (U p4028))
lemma p5109 : M 34 12 19 25 85 0 171 1 0 0 127 := I 85 14 11 p5103 (N 1 16 0 127 (U p5108))
lemma p5110 : M 34 12 37 46 169 0 150 1 0 0 109 := K 150 21 25 p5044 p5109
lemma p5111 : Aug 9 12 16 10 82 0 40 := Z 40 5 5 (V (U p3679)) (V (U p3679))
lemma p5112 : Aug 12 16 19 14 0 96 78 := Z 78 10 4 (V (U p5111)) (V (U p4987))
lemma p5113 : Aug 12 19 34 25 0 173 85 := Z 85 14 11 (V p5112) (V p5108)
lemma p5114 : Aug 12 34 37 46 0 169 152 := Z 152 21 25 (V p4989) (V p5113)
lemma p5115 : M 68 12 37 92 123 0 302 1 0 0 109 := I 123 46 46 p5110 (N 1 34 0 109 (U p5114))
lemma p5116 : M 68 12 73 176 249 0 218 1 0 0 73 := K 218 84 92 p4991 p5115
lemma p5117 : Aug 8 8 12 0 48 48 0 := Z 0 0 0 (V (U p2941)) (V (U p2941))
lemma p5118 : Aug 8 12 17 4 93 0 44 := Z 44 0 4 (V p5117) (V p3793)
lemma p5119 : Aug 10 12 17 5 92 0 55 := Z 55 2 3 (V (U p4576)) (V (U p3930))
lemma p5120 : Aug 12 17 18 9 0 99 88 := Z 88 4 5 (V (U p5118)) (V (U p5119))
lemma p5121 : Aug 9 12 17 0 102 0 54 := Z 54 0 0 (V (U p3834)) (V p3960)
lemma p5122 : Aug 12 17 18 0 0 108 102 := Z 102 0 0 (V (U p5121)) (V (U p5121))
lemma p5123 : Aug 12 18 34 9 0 190 99 := Z 99 9 0 (V p5120) (V p5122)
lemma p5124 : Aug 12 34 36 35 0 176 164 := Z 164 26 9 (V p4478) (V p5123)
lemma p5125 : Aug 8 12 16 4 87 0 44 := Z 44 0 4 (V p5117) (V p3849)
lemma p5126 : Aug 2 4 6 1 4 3 3 := Z 3 1 0 (V p942) (V p216)
lemma p5127 : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U p453)) (V (U p441))
lemma p5128 : Aug 10 12 16 13 78 0 42 := Z 42 7 6 (V (U p3809)) (V (U p3840))
lemma p5129 : Aug 12 16 18 17 0 86 74 := Z 74 4 13 (V (U p5125)) (V (U p5128))
lemma p5130 : Aug 12 18 34 35 0 159 68 := Z 68 17 18 (V p5129) p3846
lemma p5131 : Aug 12 18 34 18 0 176 90 := Z 90 9 9 (V p5120) (V p5120)
lemma p5132 : Aug 12 34 36 53 0 158 141 := Z 141 35 18 (V p5130) (V p5131)
lemma p5133 : Aug 12 36 68 88 0 305 123 := Z 123 35 53 (V p5124) (V p5132)
lemma p5134 : Aug 4 6 7 2 19 1 8 := Z 8 1 1 (V (U p828)) (V (U p1202))
lemma p5135 : Aug 6 7 8 2 1 20 19 := Z 19 2 0 (V (U p5134)) (V (U p4275))
lemma p5136 : Aug 6 7 8 1 2 23 18 := Z 18 0 1 (V (U p2815)) (V (U p1168))
lemma p5137 : Aug 7 8 12 3 43 37 0 := Z 0 2 1 (V (U p5135)) (V (U p5136))
lemma p5138 : Aug 8 12 17 5 95 0 41 := Z 41 3 2 (V (U p5137)) (V p4576)
lemma p5139 : Aug 10 12 17 2 98 0 58 := Z 58 1 1 (V (U p3911)) (V (U p3725))
lemma p5140 : Aug 12 17 18 7 0 99 93 := Z 93 5 2 (V (U p5138)) (V (U p5139))
lemma p5141 : Aug 12 18 34 14 0 186 92 := Z 92 7 7 (V p5140) (V p5140)
lemma p5142 : Aug 6 8 9 3 0 27 17 := Z 17 0 3 (V (U p1433)) (V (U p4862))
lemma p5143 : Aug 3 4 6 0 16 6 0 := Z 0 0 0 (V (U p926)) (V (U p926))
lemma p5144 : Aug 3 6 8 0 30 1 6 := Z 6 0 0 (V p1252) (V p5143)
lemma p5145 : Aug 4 6 6 0 12 0 16 := Y 0 0 0 (U p2921) (U p2921)
lemma p5146 : Aug 6 6 8 0 2 30 12 := Z 12 0 0 (V (U p5145)) (V (U p3757))
lemma p5147 : Aug 6 8 9 0 3 18 30 := Z 30 0 0 (V (U p5144)) (V p5146)
lemma p5148 : Aug 9 12 17 12 88 0 36 := Z 36 3 9 (V (U p3743)) (V (U p3702))
lemma p5149 : Aug 12 17 19 14 0 94 86 := Z 86 12 2 (V (U p5148)) (V (U p5139))
lemma p5150 : Aug 12 19 34 28 0 172 80 := Z 80 14 14 (V p5149) (V p5149)
lemma p5151 : Aug 12 34 37 42 0 172 158 := Z 158 14 28 (V p5141) (V p5150)
lemma p5152 : Aug 10 12 18 7 94 0 53 := Z 53 4 3 (V (U p5106)) (V (U p3930))
lemma p5153 : Aug 12 18 18 18 0 83 87 := Y 83 11 7 (U p3810) (U p5152)
lemma p5154 : Aug 12 18 34 30 0 163 75 := Z 75 12 18 (V p4988) p5153
lemma p5155 : Aug 3 3 6 0 6 8 2 := Z 2 0 0 (V (U p125)) (V (U p125))
lemma p5156 : Aug 3 3 6 0 3 11 2 := X 3 0 0 p1946 p3692
lemma p5157 : Aug 3 3 6 0 3 3 6 := Z 6 0 0 (U p506) p506
lemma p5158 : Aug 3 6 6 0 14 3 8 := Y 3 0 0 (U p5156) p5157
lemma p5159 : Aug 3 6 9 0 20 5 8 := Z 8 0 0 (V p5155) p5158
lemma p5160 : Aug 6 6 6 0 2 14 20 := X 2 0 0 p1406 p1890
lemma p5161 : Aug 6 6 9 0 4 20 20 := Z 20 0 0 (V (U p1254)) p5160
lemma p5162 : Aug 12 17 19 18 0 91 79 := Z 79 13 5 (V (U p3804)) (V (U p5119))
lemma p5163 : Aug 1 4 4 0 9 0 2 := matrix_leaf (by decide)
lemma p5164 : Aug 4 4 5 0 1 8 9 := Z 9 0 0 (V (U p5163)) p1201
lemma p5165 : Aug 4 5 6 1 12 12 0 := Z 0 1 0 (V (U p1218)) (V (U p5164))
lemma p5166 : Aug 5 6 8 1 22 3 12 := Z 12 1 0 (V (U p5165)) (V (U p1329))
lemma p5167 : Aug 6 8 9 2 3 23 21 := Z 21 1 1 (V (U p3807)) (V (U p5166))
lemma p5168 : Aug 8 9 12 5 44 42 0 := Z 0 3 2 (V (U p3678)) (V (U p5167))
lemma p5169 : Aug 9 12 17 14 82 0 35 := Z 35 5 9 (V (U p5168)) (V p3803)
lemma p5170 : Aug 12 17 19 20 0 89 76 := Z 76 14 6 (V (U p5169)) (V (U p4678))
lemma p5171 : Aug 12 19 34 38 0 155 71 := Z 71 18 20 (V p5162) (V p5170)
lemma p5172 : Aug 12 34 37 68 0 146 125 := Z 125 30 38 (V p5154) (V p5171)
lemma p5173 : Aug 12 37 68 110 0 283 104 := Z 104 42 68 (V p5151) (V p5172)
lemma p5174 : Aug 12 68 73 198 0 227 195 := Z 195 88 110 (V p5133) (V p5173)
lemma p5175 : M 136 12 73 374 51 0 413 1 0 0 73 := I 51 176 198 p5116 (N 1 68 0 73 (U p5174))
lemma p5176 : M 136 12 146 787 58 0 0 1 0 0 0 := K 0 413 374 p4880 p5175
lemma p5177 : M 2 3 1 0 0 0 3 0 0 0 0 := R (by decide)
lemma p5178 : M 2 1 2 0 0 1 1 0 0 0 1 := Q (by decide)
lemma p5179 : M 1 2 2 1 0 0 0 0 0 1 1 := P (by decide)
lemma p5180 : M 1 2 2 0 1 0 1 0 1 1 1 := P (by decide)
lemma p5181 : M 2 2 2 1 0 0 1 0 0 1 1 := I 0 1 0 p5179 p5180
lemma p5182 : M 2 3 2 1 0 0 2 0 0 0 1 := J 0 0 1 p5178 p5181
lemma p5183 : M 2 3 3 1 0 0 2 0 0 0 0 := K 2 0 1 p5177 p5182
lemma p5184 : M 3 2 1 0 0 0 3 0 2 0 0 := R (by decide)
lemma p5185 : M 3 1 2 0 1 0 0 0 2 1 1 := Q (by decide)
lemma p5186 : M 3 2 2 0 1 0 3 0 2 0 1 := J 0 0 0 (N 0 2 0 1 (U (V p247))) p5185
lemma p5187 : M 3 2 3 0 1 0 3 0 2 0 0 := K 3 0 0 p5184 p5186
lemma p5188 : M 3 3 3 0 1 0 6 0 2 0 0 := J 0 0 0 p5187 (N 0 2 2 0 (U p170))
lemma p5189 : M 5 3 3 1 0 0 8 0 0 0 0 := I 0 1 0 p5183 p5188
lemma p5190 : M 5 3 6 1 3 1 8 0 0 0 0 := K 8 1 0 p5189 (N 0 0 0 3 (U (V p1452)))
lemma p5191 : M 5 6 6 1 15 1 12 0 0 0 0 := J 1 1 0 p5190 (N 0 0 3 0 (U p1758))
lemma p5192 : M 2 1 2 0 1 0 0 0 5 1 1 := Q (by decide)
lemma p5193 : M 2 2 2 0 1 0 2 0 5 0 1 := J 0 0 0 (N 0 5 0 1 (U p30)) p5192
lemma p5194 : M 2 2 3 0 1 0 2 0 5 0 0 := K 2 0 0 p434 p5193
lemma p5195 : M 2 3 3 0 1 0 4 0 5 0 0 := J 0 0 0 p5194 (N 0 5 2 0 (U p246))
lemma p5196 : M 3 2 1 0 0 0 3 0 7 0 0 := R (by decide)
lemma p5197 : M 3 1 2 0 1 0 0 0 7 1 1 := Q (by decide)
lemma p5198 : M 3 2 2 0 1 0 3 0 7 0 1 := J 0 0 0 (N 0 7 0 1 (U (V p247))) p5197
lemma p5199 : M 3 2 3 0 1 0 3 0 7 0 0 := K 3 0 0 p5196 p5198
lemma p5200 : M 3 3 3 0 1 0 6 0 7 0 0 := J 0 0 0 p5199 (N 0 7 2 0 (U p170))
lemma p5201 : M 5 3 3 0 1 0 10 0 5 0 0 := I 1 0 0 p5195 p5200
lemma p5202 : M 5 3 6 0 4 0 10 0 5 0 0 := K 10 0 0 p5201 (N 0 5 0 3 (U (V p1164)))
lemma p5203 : M 5 6 6 0 16 0 15 0 5 0 0 := J 0 0 0 p5202 (N 0 5 3 0 (U p4470))
lemma p5204 : M 10 6 6 1 15 1 27 0 0 0 0 := I 15 1 0 p5191 p5203
lemma p5205 : Aug 6 6 10 1 1 29 16 := Z 16 1 0 (V (U p2420)) (V p1529)
lemma p5206 : M 10 12 6 2 31 0 56 0 0 0 0 := J 0 1 1 p5204 (N 0 0 6 0 (U (V p5205)))
lemma p5207 : M 10 12 16 6 85 0 52 0 0 0 0 := K 52 2 4 p5206 (N 0 0 0 6 (V p3878))
lemma p5208 : M 10 12 36 14 193 0 44 0 0 0 0 := K 44 6 8 p5207 (N 0 0 0 16 p3883)
lemma p5209 : Aug 10 12 35 14 189 0 44 := Z 44 6 8 p3879 p3883
lemma p5210 : M 10 12 71 28 382 0 30 0 0 0 0 := K 30 14 14 p5208 (N 0 0 0 36 p5209)
lemma p5211 : Aug 10 12 40 16 216 0 42 := Z 42 8 8 p3883 p3883
lemma p5212 : Aug 10 12 75 30 405 0 28 := Z 28 14 16 p5209 p5211
lemma p5213 : M 10 12 146 58 787 0 0 0 0 0 0 := K 0 28 30 p5210 (N 0 0 0 71 p5212)
lemma p5214 : Aug 12 146 146 847 0 0 0 := (U (combine (by decide) p5176 p5213))

end HigherSeeds

namespace ElevenSeeds

theorem span11 : CriticalTensor.Spans 11 11 11 43 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p159
theorem span12 : CriticalTensor.Spans 11 12 12 48 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p169
theorem span15 : CriticalTensor.Spans 11 15 15 64 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p272
theorem span16 : CriticalTensor.Spans 11 16 16 69 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p326
theorem span17 : CriticalTensor.Spans 11 17 17 74 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p519
theorem span20 : CriticalTensor.Spans 11 20 20 90 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p636
theorem span23 : CriticalTensor.Spans 11 23 23 106 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p811
theorem span26 : CriticalTensor.Spans 11 26 26 122 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p940
theorem span31 : CriticalTensor.Spans 11 31 31 149 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p1059
theorem span36 : CriticalTensor.Spans 11 36 36 176 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p1086
theorem span45 : CriticalTensor.Spans 11 45 45 225 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p1119
theorem span60 : CriticalTensor.Spans 11 60 60 307 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p1482
theorem span85 : CriticalTensor.Spans 11 85 85 444 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p2879
theorem span144 : CriticalTensor.Spans 11 144 144 768 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p2896
theorem span441 : CriticalTensor.Spans 11 441 441 2401 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3025

end ElevenSeeds

namespace TwelveSeeds

theorem span12 : CriticalTensor.Spans 12 12 12 51 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3046
theorem span13 : CriticalTensor.Spans 12 13 13 57 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3072
theorem span14 : CriticalTensor.Spans 12 14 14 62 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3101
theorem span15 : CriticalTensor.Spans 12 15 15 68 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3123
theorem span17 : CriticalTensor.Spans 12 17 17 79 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3185
theorem span18 : CriticalTensor.Spans 12 18 18 85 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3259
theorem span20 : CriticalTensor.Spans 12 20 20 96 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3263
theorem span21 : CriticalTensor.Spans 12 21 21 102 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3280
theorem span25 : CriticalTensor.Spans 12 25 25 125 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3304
theorem span26 : CriticalTensor.Spans 12 26 26 131 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3386
theorem span33 : CriticalTensor.Spans 12 33 33 172 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3421
theorem span34 : CriticalTensor.Spans 12 34 34 178 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3494
theorem span45 : CriticalTensor.Spans 12 45 45 243 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3544
theorem span46 : CriticalTensor.Spans 12 46 46 249 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3613
theorem span70 : CriticalTensor.Spans 12 70 70 392 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3629
theorem span71 : CriticalTensor.Spans 12 71 71 398 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p3869
theorem span145 : CriticalTensor.Spans 12 145 145 841 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p4088
theorem span146 : CriticalTensor.Spans 12 146 146 847 := CriticalAugmented.zero_iff_spans.mp HigherSeeds.p5214

end TwelveSeeds

namespace SquareWitnesses

open CriticalTensor CriticalTensor.SquareTail

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases11 (d : ℕ) (low : 11 ≤ d) (high : d ≤ max 11 (threshold 11)+1)
    (first : Starts 11 d) : Spans 11 d d (rank 11 d) := by
  have cover : ∀ i ∈ List.range (max 11 (threshold 11)+2), 11 ≤ i → Starts 11 i →
      i ∈ ([11, 12, 15, 16, 17, 20, 23, 26, 31, 36, 45, 60, 85, 144, 441] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ElevenSeeds.span11
  · exact ElevenSeeds.span12
  · exact ElevenSeeds.span15
  · exact ElevenSeeds.span16
  · exact ElevenSeeds.span17
  · exact ElevenSeeds.span20
  · exact ElevenSeeds.span23
  · exact ElevenSeeds.span26
  · exact ElevenSeeds.span31
  · exact ElevenSeeds.span36
  · exact ElevenSeeds.span45
  · exact ElevenSeeds.span60
  · exact ElevenSeeds.span85
  · exact ElevenSeeds.span144
  · exact ElevenSeeds.span441

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases12 (d : ℕ) (low : 12 ≤ d) (high : d ≤ max 12 (threshold 12)+1)
    (first : Starts 12 d) : Spans 12 d d (rank 12 d) := by
  have cover : ∀ i ∈ List.range (max 12 (threshold 12)+2), 12 ≤ i → Starts 12 i →
      i ∈ ([12, 13, 14, 15, 17, 18, 20, 21, 25, 26, 33, 34, 45, 46, 70, 71, 145, 146] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TwelveSeeds.span12
  · exact TwelveSeeds.span13
  · exact TwelveSeeds.span14
  · exact TwelveSeeds.span15
  · exact TwelveSeeds.span17
  · exact TwelveSeeds.span18
  · exact TwelveSeeds.span20
  · exact TwelveSeeds.span21
  · exact TwelveSeeds.span25
  · exact TwelveSeeds.span26
  · exact TwelveSeeds.span33
  · exact TwelveSeeds.span34
  · exact TwelveSeeds.span45
  · exact TwelveSeeds.span46
  · exact TwelveSeeds.span70
  · exact TwelveSeeds.span71
  · exact TwelveSeeds.span145
  · exact TwelveSeeds.span146

end SquareWitnesses

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro a d lo hi ad
  interval_cases a <;> intro rank N upper start
  · exact SquareWitnesses.bases11 d ad upper start
  · exact SquareWitnesses.bases12 d ad upper start
