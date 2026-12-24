import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1


/- Rectangular tangent growth including the one-coordinate strip.
The border uses sparse scalar controls, prescribed by Cauchy interpolation
on the support of each base point. The ordinary and augmented growth
lemmas reuse Matt Dorman's previous H4 constructions. Augmented split
induction follows Abo, Ottaviani and Peterson, arXiv math/0607191. -/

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

/- # Finite seed rule for rectangular pairs of even gap

Write a = 2k and gap = 2g. The predicted rank is a linear function of
the middle side plus the ceiling of k((k−1)²−g²)/(b+g+k−1). This
correction vanishes identically at the largest allowed gap.
-/

namespace CriticalTensor.RectTail

def rank (a b gap : ℕ) : ℕ := a*b*(b+gap) ⌈/⌉ (a+b+(b+gap)-2)

def correction (a gap : ℕ) : ℕ := (a/2)*((a/2-1)^2-(gap/2)^2)

def threshold (a gap : ℕ) : ℕ := correction a gap - (gap/2+(a/2-1))

def Starts (a gap b : ℕ) : Prop := b<a+2 ∨ rank a b gap ≠ rank a (b-2) gap + a

instance (a gap b : ℕ) : Decidable (Starts a gap b) := by unfold Starts; infer_instance

/-- The first dimension, positive gap, middle dimension and rank at
every required start in the five even families. -/
def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (4,2,4,8), (4,2,5,10), (6,2,6,16), (6,2,7,19),
  (6,4,6,18), (6,4,7,21), (8,2,8,27), (8,2,9,31),
  (8,2,12,42), (8,2,13,46), (8,2,28,105), (8,2,29,109),
  (8,4,8,30), (8,4,9,34), (8,4,15,57), (8,4,16,61),
  (8,6,8,32), (8,6,9,36), (10,2,10,40), (10,2,11,45),
  (10,2,14,59), (10,2,15,64), (10,2,20,88), (10,2,21,93),
  (10,2,33,152), (10,2,34,157), (10,2,70,336), (10,2,71,341),
  (10,4,10,44), (10,4,11,49), (10,4,14,63), (10,4,15,68),
  (10,4,24,112), (10,4,25,117), (10,4,54,261), (10,4,55,266),
  (10,6,10,48), (10,6,11,52), (10,6,12,57), (10,6,28,136),
  (10,6,29,141), (10,8,10,50), (10,8,11,55), (12,2,12,56),
  (12,2,13,62), (12,2,15,73), (12,2,16,79), (12,2,18,90),
  (12,2,19,96), (12,2,23,119), (12,2,24,125), (12,2,30,160),
  (12,2,31,166), (12,2,42,231), (12,2,43,237), (12,2,66,374),
  (12,2,67,380), (12,2,138,805), (12,2,139,811), (12,4,12,61),
  (12,4,13,67), (12,4,14,72), (12,4,15,78), (12,4,19,101),
  (12,4,20,107), (12,4,25,136), (12,4,26,142), (12,4,35,195),
  (12,4,36,201), (12,4,56,320), (12,4,57,326), (12,4,119,697),
  (12,4,120,703), (12,6,12,65), (12,6,13,71), (12,6,16,88),
  (12,6,17,94), (12,6,24,135), (12,6,25,141), (12,6,40,230),
  (12,6,41,236), (12,6,88,517), (12,6,89,523), (12,8,12,69),
  (12,8,13,75), (12,8,18,104), (12,8,19,110), (12,8,45,265),
  (12,8,46,271), (12,10,12,72), (12,10,13,78)
]

theorem distinct_count : cases.Nodup ∧ cases.length = 91 := by decide +kernel

private theorem affine {d n q r : ℕ} (hd : 0<d) (id : n=2*d*q+2*r) :
    n ⌈/⌉ (2*d) = q+(r ⌈/⌉ d) := by
  have dp : 0<2*d := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    have hi : r≤d*(r ⌈/⌉ d) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
    rw [id,Nat.mul_add,Nat.mul_assoc 2 d (r ⌈/⌉ d)]
    omega
  · let z := n ⌈/⌉ (2*d)
    have hi : n≤2*d*z := (ceilDiv_le_iff_le_mul dp).mp le_rfl
    have base : q≤z := Nat.le_of_mul_le_mul_left (by omega : 2*d*q≤2*d*z) dp
    have rest : r≤d*(z-q) := by
      rw [Nat.mul_sub]
      rw [Nat.mul_assoc] at hi id
      omega
    have h := (ceilDiv_le_iff_le_mul hd).mpr rest
    change q+(r ⌈/⌉ d)≤z
    omega

/-- Polynomial division separates the slope from a nonnegative correction.
This formula is exact before and after the stability threshold. -/
theorem rank_formula {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) :
    rank a b gap = (a/2)*(b+gap/2-(a/2-1)) +
      (correction a gap ⌈/⌉ (b+gap/2+(a/2-1))) := by
  let k := a/2
  let g := gap/2
  let h := k-1
  let D := b+g+h
  let q := k*(b+g-h)
  let R := k*(h^2-g^2)
  obtain ⟨x,hx⟩ := ea
  obtain ⟨y,hy⟩ := eg
  have ak : a=2*k := by dsimp [k];omega
  have gg : gap=2*g := by dsimp [g];omega
  have small : g≤h := by dsimp [h];omega
  have base : h≤b+g := by dsimp [h];omega
  have pos : 0<D := by dsimp [D];omega
  have den : a+b+(b+gap)-2=2*D := by dsimp [D,h];omega
  unfold rank
  rw [den]
  change a*b*(b+gap) ⌈/⌉ (2*D) = q+(R ⌈/⌉ D)
  apply affine pos
  have sq : g^2≤h^2 := by nlinarith
  have p := congrArg (fun z : ℕ => 2*(b+g+h)*k*z) (Nat.sub_add_cancel base)
  have s := congrArg (fun z : ℕ => 2*k*z) (Nat.sub_add_cancel sq)
  change a*b*(b+gap) = 2*(b+g+h)*(k*(b+g-h))+2*(k*(h^2-g^2))
  rw [ak,gg]
  nlinarith only [p,s]

theorem threshold_le_iff {a gap b : ℕ} :
    threshold a gap ≤ b ↔ correction a gap ≤ b+gap/2+(a/2-1) := by
  unfold threshold
  omega

private theorem small_ceil {d r : ℕ} (hd : 0<d) (small : r≤d) :
    r ⌈/⌉ d = if r=0 then 0 else 1 := by
  split
  · subst r
    simp
  · have hi : r ⌈/⌉ d ≤ 1 := (ceilDiv_le_iff_le_mul hd).mpr (by simpa using small)
    have pos : ¬r ⌈/⌉ d ≤ 0 := by
      intro bad
      have := (ceilDiv_le_iff_le_mul hd).mp bad
      omega
    omega

theorem rank_stable {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) (high : threshold a gap ≤ b) :
    rank a b gap = (a/2)*(b+gap/2-(a/2-1)) +
      (if correction a gap = 0 then 0 else 1) := by
  rw [rank_formula ha ea eg le hb,small_ceil (by omega) (threshold_le_iff.mp high)]

/-- At the maximal gap the correction is exactly zero for every b. -/
theorem rank_extreme {a b : ℕ} (ha : 4≤a) (ea : Even a) (hb : a≤b) :
    rank a b (a-2) = (a/2)*b := by
  have eg : Even (a-2) := by
    rw [Nat.even_iff]
    obtain ⟨x,hx⟩ := ea
    omega
  rw [rank_formula ha ea eg le_rfl hb]
  simp [correction,show (a-2)/2=a/2-1 by omega]

theorem rank_add_two {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) (high : threshold a gap ≤ b) :
    rank a (b+2) gap = rank a b gap + a := by
  rw [rank_stable ha ea eg le (by omega : a≤b+2) (by omega),rank_stable ha ea eg le hb high]
  have step : b+2+gap/2-(a/2-1) = b+gap/2-(a/2-1)+2 := by omega
  rw [step,Nat.mul_add]
  obtain ⟨x,hx⟩ := ea
  omega

/-- The seed interval is finite even for the vanishing correction. -/
theorem origin {a gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (m : ℕ) (hm : a≤ m) :
    ∃ d t : ℕ, a≤d ∧ d≤ max a (threshold a gap)+1 ∧ Starts a gap d ∧
      m=d+2*t ∧ rank a m gap=rank a d gap + a*t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases start : Starts a gap m
    · have bound : m ≤ max a (threshold a gap)+1 := by
        by_contra! big
        rcases start with low|bad
        · omega
        · exact bad (by simpa only [Nat.sub_add_cancel (show 2≤ m by omega)]
            using rank_add_two ha ea eg le (by omega : a≤ m-2) (by omega))
      exact ⟨m,0,hm,bound,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

def seedRow (a gap : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (max a (threshold a gap)+2)).filter fun d => decide (a≤d ∧ Starts a gap d)).map
    fun d => (a,gap,d,rank a d gap)

def seedBlock (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (a-1)).filter fun gap => decide (2≤gap ∧ gap%2=0)).flatMap (seedRow a)

def census : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 13).filter fun a => decide (4≤a ∧ a%2=0)).flatMap seedBlock

theorem enumeration : census = cases := by decide +kernel

/-- The table is exact, including both parity starts at every gap. -/
theorem mem_iff (a gap d r : ℕ) : (a,gap,d,r) ∈ cases ↔
    4≤a ∧ a≤12 ∧ Even a ∧ 2≤gap ∧ Even gap ∧ gap≤a-2 ∧
    a≤d ∧ d≤ max a (threshold a gap)+1 ∧ Starts a gap d ∧ r=rank a d gap := by
  rw [← enumeration]
  simp only [census,seedBlock,seedRow,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,decide_eq_true_iff,Prod.mk.injEq,Nat.even_iff]
  constructor
  · rintro ⟨u,⟨upper,lo,eu⟩,g,⟨gu,pos,eg⟩,b,⟨bound,hb,first⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨lo,by omega,eu,pos,eg,by omega,hb,by omega,first,rfl⟩
  rintro ⟨ha,hi,ea,pos,eg,le,hd,high,first,rfl⟩
  exact ⟨a,⟨by omega,ha,ea⟩,gap,⟨by omega,pos,eg⟩,d,⟨by omega,hd,first⟩,rfl,rfl,rfl,rfl⟩

end CriticalTensor.RectTail

/- Width-two borders for even first dimension.

Take the regular first factors to be the standard basis. On the two
exterior coordinates both other factors use (1,t), with distinct t.
After removing a row and a column in each slice, the interior strips
split into k-1 coordinates supplied directly and d+1-k coordinates
controlled in pairs by the base points. Two unused point indices
supply the required moments to cover the exterior corner. -/

namespace CriticalTensor.BorderConstruction

noncomputable section

def weight {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ)

theorem weight_injective {a : ℕ} : Function.Injective (weight (a := a)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℂ) = j.val from h)

private theorem interpolate {x y : ℂ} (h : x ≠ y) (u v : ℂ) :
    ∃ l : Fin 2 → ℂ, l 1 - x * l 0 = u ∧ l 1 - y * l 0 = v := by
  let q := (v-u)/(x-y)
  refine ⟨![q,u+x*q], ?_, ?_⟩
  · simp
  · change u+x*q-y*q=v
    have hq : (x-y)*q = v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
    linear_combination hq

/-- Two distinct slopes at the ends of each pair allow a single base point
to prescribe the same interior coordinate in both strips independently. -/
theorem base_pairs {k d b : ℕ} (hk : 2 ≤ k) (hr : k*(d+1-k) ≤ b) :
    ∃ x : Fin b → Fin (2*k) → ℂ, ∃ y : Fin b → Fin d → ℂ,
    ∀ T : Fin (2*k) → Fin d → ℂ, ∃ v : Fin b → Fin 2 → ℂ,
    ∀ i j, (∑ t, x t i * ((v t 1 - weight i * v t 0)*y t j)) =
      if j.val < k-1 then 0 else T i j := by
  have kp : 0 < k := by omega
  let lo (t : Fin b) : Fin (2*k) := ⟨t.val%k,by have := Nat.mod_lt t.val kp; omega⟩
  let hi (t : Fin b) : Fin (2*k) := ⟨t.val%k+k,by have := Nat.mod_lt t.val kp; omega⟩
  let x (t : Fin b) (i : Fin (2*k)) : ℂ := if i.val%k=t.val%k then 1 else 0
  let y (t : Fin b) (j : Fin d) : ℂ := if j.val=k-1+t.val/k then 1 else 0
  refine ⟨x,y,?_⟩
  intro T
  let val (t : Fin b) (i : Fin (2*k)) : ℂ :=
    if h : k-1+t.val/k<d then T i ⟨k-1+t.val/k,h⟩ else 0
  have distinct (t : Fin b) : weight (lo t) ≠ weight (hi t) := by
    intro h
    have eq := congrArg Fin.val (weight_injective h)
    dsimp [lo,hi] at eq
    omega
  choose v v₀ v₁ using fun t => interpolate (distinct t) (val t (lo t)) (val t (hi t))
  refine ⟨v,?_⟩
  intro i j
  by_cases cj : j.val < k-1
  · rw [if_pos cj]
    apply Finset.sum_eq_zero
    intro t _
    have ne : j.val ≠ k-1+t.val/k := ne_of_lt (cj.trans_le (Nat.le_add_right _ _))
    simp [y,ne]
  rw [if_neg cj]
  let z := j.val-(k-1)
  have hz : z < d+1-k := by dsimp [z]; omega
  have modlt := Nat.mod_lt i.val kp
  let p : Fin b := ⟨i.val%k + k*z, by
    calc
      _ < k+k*z := Nat.add_lt_add_right modlt _
      _ = k*(z+1) := by ring
      _ ≤ k*(d+1-k) := Nat.mul_le_mul_left k hz
      _ ≤ b := hr⟩
  have pm : p.val%k=i.val%k := by simp [p]
  have pd : p.val/k=z := by
    dsimp [p]
    rw [Nat.add_mul_div_left _ _ kp, Nat.div_eq_of_lt modlt, zero_add]
  have eqj : k-1+p.val/k=j.val := by rw [pd]; dsimp [z]; omega
  rw [Finset.sum_eq_single p]
  · have ep : v p 1 - weight i * v p 0 = val p i := by
      by_cases h : i.val<k
      · have e : i=lo p := Fin.ext (by dsimp [lo]; rw [pm, Nat.mod_eq_of_lt h])
        rw [e]
        exact v₀ p
      · have rem : i.val%k+k=i.val := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have e : i=hi p := Fin.ext (by dsimp [hi]; rw [pm,rem])
        rw [e]
        exact v₁ p
    rw [ep]
    simp [x,y,pm,eqj,val]
  · intro t _ ne
    by_cases hx : i.val%k=t.val%k
    · have hy : j.val ≠ k-1+t.val/k := by
        intro E
        have hdiv : t.val/k=p.val/k := by omega
        have hmod : t.val%k=p.val%k := hx.symm.trans pm.symm
        have ht := Nat.mod_add_div t.val k
        rw [hdiv,hmod,Nat.mod_add_div] at ht
        exact ne (Fin.ext ht.symm)
      simp [y,hy]
    · simp [x,hx]
  · simp

end
end CriticalTensor.BorderConstruction

namespace CriticalTensor.BorderConstruction

noncomputable section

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

def spike {k d : ℕ} (offset : ℕ) (t : Fin (2*k)) (j : Fin d) : ℂ :=
  if j.val < k-1 ∧ t.val=offset+j.val then 1 else 0

theorem spike_sum {k d : ℕ} (W : Fin (2*k) → ℂ) (j : Fin d) (offset : ℕ)
    (h : j.val < k-1) (v : Fin (2*k)) (hv : v.val=offset+j.val) :
    (∑ t, W t * spike offset t j) = W v := by
  simp [spike,h,← hv,Fin.val_inj,mul_ite]

/-- The first k-1 interior coordinates of the two strips use disjoint point
indices. The two spare indices control the exterior corner. -/
theorem weights {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) (i : Fin (2*k))
    (E : ℂ) (B C : Fin d → ℂ) :
    ∃ U : Fin (2*k) → ℂ,
      (∑ t, U t * (weight t - weight i) * (weight t - weight i)) = E ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (spike 0 t j - spike 0 i j)) =
        if j.val < k-1 then B j else 0) ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (spike (k-1) t j - spike (k-1) i j)) =
        if j.val < k-1 then C j else 0) := by
  let u : Fin (2*k) := ⟨2*k-2, by omega⟩
  let v : Fin (2*k) := ⟨2*k-1, by omega⟩
  let T (t : Fin (2*k)) : ℂ :=
    if h : t.val<k-1 then B ⟨t.val,by omega⟩
    else if g : t.val<2*k-2 then C ⟨t.val-(k-1),by omega⟩ else 0
  have ne : u≠v := by simp [Fin.ext_iff,u,v]; omega
  obtain ⟨W,fixed,zero,total⟩ := adjust u v ne T E
  obtain ⟨U,good⟩ := differences i W zero
  refine ⟨U,(good weight).trans total,?_,?_⟩
  · intro j
    rw [good (fun t => spike 0 t j)]
    split
    next h =>
      let t : Fin (2*k) := ⟨j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      rw [spike_sum W j 0 h t (by simp [t]),fixed t hu hv]
      simp [T,t,h]
    next h => simp [spike,h]
  · intro j
    rw [good (fun t => spike (k-1) t j)]
    split
    next h =>
      let t : Fin (2*k) := ⟨k-1+j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      have ht : ¬t.val<k-1 := by dsimp [t];omega
      have ht' : t.val<2*k-2 := by dsimp [t];omega
      rw [spike_sum W j (k-1) h t rfl,fixed t hu hv]
      dsimp only [T]
      rw [dif_neg ht,dif_pos ht']
      congr 1
      apply Fin.ext
      dsimp [t]
      omega
    next h => simp [spike,h]

end
end CriticalTensor.BorderConstruction

namespace CriticalTensor.BorderConstruction

noncomputable section

abbrev Side (d : ℕ) := Fin 2 ⊕ Fin d

def dir {k d : ℕ} (offset : ℕ) (i : Fin (2*k)) (u : Side d) : ℂ :=
  u.elim ![1,weight i] (spike offset i)

/-- Remove the row and column determined by the first exterior coordinate. -/
def residual {d : ℕ} (Y Z : Side d → ℂ) (A : Side d → Side d → ℂ) (u v : Side d) : ℂ :=
  A u v - (A u (.inl 0)*Z v + Y u*(A (.inl 0) v - A (.inl 0) (.inl 0)*Z v))

theorem residual_sub {d : ℕ} (Y Z : Side d → ℂ) (A B : Side d → Side d → ℂ) (u v : Side d) :
    residual Y Z (A-B) u v = residual Y Z A u v - residual Y Z B u v := by
  simp only [residual,Pi.sub_apply]
  ring

theorem recover {d : ℕ} {Y Z : Side d → ℂ} (A : Side d → Side d → ℂ)
    (hy : Y (.inl 0) = 1) (hz : Z (.inl 0) = 1)
    (h : residual Y Z A (.inl 1) (.inl 1) = 0)
    (l : ∀ j, residual Y Z A (.inl 1) (.inr j) = 0)
    (r : ∀ j, residual Y Z A (.inr j) (.inl 1) = 0) :
    ∃ V W : Side d → ℂ, ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A u v = V u * Z v + Y u * W v := by
  refine ⟨fun u => A u (.inl 0), fun v => A (.inl 0) v - A (.inl 0) (.inl 0)*Z v, ?_⟩
  intro u v border
  apply sub_eq_zero.mp
  change residual Y Z A u v = 0
  rcases u with i|i <;> rcases v with j|j
  · fin_cases i <;> fin_cases j
    · simp [residual,hy,hz]
    · simp [residual,hy]
    · simp [residual,hz]
    · exact h
  · fin_cases i
    · simp [residual,hy]
    · exact l _
  · fin_cases j
    · simp [residual,hz]
    · exact r _
  · simp at border

def regular {k d : ℕ} (U : Fin (2*k) → ℂ) (u v : Side d) : ℂ :=
  ∑ t, U t * (dir (k-1) t u * dir 0 t v)

theorem regular_formula {k d : ℕ} (i : Fin (2*k)) (U : Fin (2*k) → ℂ) (u v : Side d) :
    residual (dir (k-1) i) (dir 0 i) (regular U) u v =
      ∑ t, U t * (dir (k-1) t u - dir (k-1) i u) * (dir 0 t v - dir 0 i v) := by
  simp only [residual,regular,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hy : dir (d:=d) (k-1) t (.inl 0) = 1 := rfl
  have hz : dir (d:=d) 0 t (.inl 0) = 1 := rfl
  rw [hy,hz]
  ring

def arms {k d b : ℕ} (x : Fin b → Fin (2*k) → ℂ) (y : Fin b → Fin d → ℂ)
    (f g : Fin b → Fin 2 → ℂ) (i : Fin (2*k)) (u v : Side d) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (y t) +
    u.elim (fun _ => 0) (y t) * v.elim (g t) (fun _ => 0))

variable {k d b : ℕ} (x : Fin b → Fin (2*k) → ℂ) (y : Fin b → Fin d → ℂ)
    (f g : Fin b → Fin 2 → ℂ) (i : Fin (2*k))

theorem arms_corner :
    residual (dir (k-1) i) (dir 0 i) (arms x y f g i) (.inl 1) (.inl 1) = 0 := by
  simp [residual,arms]

theorem arms_left (j : Fin d) :
    residual (dir (k-1) i) (dir 0 i) (arms x y f g i) (.inl 1) (.inr j) =
      ∑ t, x t i * ((f t 1 - weight i * f t 0)*y t j) := by
  simp [residual,arms,dir,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem arms_right (j : Fin d) :
    residual (dir (k-1) i) (dir 0 i) (arms x y f g i) (.inr j) (.inl 1) =
      ∑ t, x t i * ((g t 1 - weight i * g t 0)*y t j) := by
  simp [residual,arms,dir,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end CriticalTensor.BorderConstruction

namespace CriticalTensor

open BorderConstruction

/-- A width-two border for every even first dimension at least four.
The construction uses two distinct slopes for each paired base point. -/
theorem even_border {k d base : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hr : k*(d+1-k) ≤ base) : Border (2*k) d 2 base (2*k) := by
  obtain ⟨x,y,pairs⟩ := base_pairs hk hr
  refine ⟨fun t i => if t=i then 1 else 0, dir (k-1), dir 0, x,y,y,?_⟩
  intro T
  let D (i : Fin (2*k)) := residual (dir (k-1) i) (dir 0 i) (T i)
  let E (i : Fin (2*k)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (2*k)) (j : Fin d) := D i (.inl 1) (.inr j)
  let C (i : Fin (2*k)) (j : Fin d) := D i (.inr j) (.inl 1)
  obtain ⟨f,hf⟩ := pairs B
  obtain ⟨g,hg⟩ := pairs C
  choose U corner first second using fun i => weights hk hd i (E i) (B i) (C i)
  let A (i : Fin (2*k)) := T i - regular (U i) - arms x y f g i
  have fill (i : Fin (2*k)) : ∃ V W : Side d → ℂ,
      ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A i u v = V u * dir 0 i v + dir (k-1) i u * W v := by
    refine recover (A i) rfl rfl ?_ ?_ ?_
    · dsimp only [A]
      rw [residual_sub,residual_sub,arms_corner,regular_formula]
      change E i - (∑ t, U i t * (weight t-weight i) * (weight t-weight i)) - 0 = 0
      rw [corner,sub_self,sub_zero]
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,arms_left,hf,regular_formula]
      change B i j - (∑ t, U i t * (weight t-weight i) * (spike 0 t j - spike 0 i j)) -
        (if j.val<k-1 then 0 else B i j) = 0
      rw [first]
      split <;> simp
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,arms_right,hg,regular_formula]
      change C i j - (∑ t, U i t * (spike (k-1) t j - spike (k-1) i j) * (weight t-weight i)) -
        (if j.val<k-1 then 0 else C i j) = 0
      have eq := second i j
      rw [Finset.sum_congr rfl (fun t _ =>
        mul_right_comm (U i t) (weight t-weight i) (spike (k-1) t j - spike (k-1) i j))] at eq
      rw [eq]
      split <;> simp
  choose V W good using fill
  refine ⟨fun t i => U i t,V,W,f,g,?_⟩
  intro i j l h
  have eq := good i j l h
  change T i j l - regular (U i) j l - arms x y f g i j l =
    V i j * dir 0 i l + dir (k-1) i j * W i l at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [← mul_add]
  change T i j l = regular (U i) j l + V i j * dir 0 i l + dir (k-1) i j * W i l +
    arms x y f g i j l
  linear_combination eq

end CriticalTensor

/- Scalar controls for the width-two odd border. -/

namespace CriticalTensor.Odd

noncomputable def slope {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ) + 1

noncomputable def denom (u : ℂ) : ℂ := (u+1)*(u+2)

def Controls (a m b : ℕ) : Prop :=
  ∃ x : Fin b → Fin a → ℂ, ∃ q : Fin b → ℂ, ∃ p : Fin b → Fin m → ℂ,
  ∀ E : Fin a → ℂ, ∀ B C : Fin a → Fin m → ℂ,
  ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, x t i * q t * (denom (slope i) * (f t 1 - slope i * f t 0) +
      (g t 1 - slope i ^ 2 * g t 0))) = E i) ∧
    (∀ i j, (∑ t, x t i * ((f t 1 - slope i * f t 0) * p t j)) = B i j) ∧
    (∀ i j, (∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0) * p t j)) = C i j)

end CriticalTensor.Odd

/- # Scalar interpolation for odd borders

A slot for the corner contributes a cubic in the slope and can therefore
serve four vertices. With an extra coordinate, ordinary pairs handle
the strip values away from the last vertex. One shared slot handles the
last vertex on both strips and the corner at the first two vertices.
-/

namespace CriticalTensor.Odd

noncomputable section

private def side (f : Fin 2 → ℂ) (x : ℂ) : ℂ := f 1 - x * f 0

private def corner (f g : Fin 2 → ℂ) (x : ℂ) : ℂ :=
  denom x * side f x + side g (x^2)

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
  simp only [Matrix.vandermonde_apply,corner,side,denom,Matrix.cons_val_zero,
    Matrix.cons_val_one,r]
  norm_num
  ring

private def group {a b : ℕ} (o : ℕ) (t : Fin b) (i : Fin a) : ℂ :=
  if o ≤ i.val ∧ (i.val-o)/4 = t.val then 1 else 0

/-- Arbitrary corner values starting at vertex o, zero before it. -/
private theorem groups {a b : ℕ} (o : ℕ) (capacity : a ≤ o+4*b) (E : Fin a → ℂ) :
    ∃ f g : Fin b → Fin 2 → ℂ, ∀ i : Fin a,
      (∑ t, group o t i * corner (f t) (g t) (slope i)) = if i.val < o then 0 else E i := by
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
  have weight : z t j = slope i := by simp [z,good,slope]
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

private def pair {k : ℕ} (t : Fin k) (i : Fin (2*k+1)) : ℂ :=
  if i.val/2 = t.val then 1 else 0

private theorem pairs {k : ℕ} (z : Fin (2*k+1) → ℂ) (hz : Function.Injective z)
    (B : Fin (2*k+1) → ℂ) : ∃ f : Fin k → Fin 2 → ℂ, ∀ i,
      (∑ t, pair t i * side (f t) (z i)) = if i.val < 2*k then B i else 0 := by
  let lo (t : Fin k) : Fin (2*k+1) := ⟨2*t.val,by omega⟩
  let hi (t : Fin k) : Fin (2*k+1) := ⟨2*t.val+1,by omega⟩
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

private theorem corner_only {a b : ℕ} (hb : a ≤ 4*b) : Controls a 0 b := by
  refine ⟨group 0,fun _ => 1,fun _ _ => 0,?_⟩
  intro E B C
  obtain ⟨f,g,hit⟩ := groups (b:=b) 0 (by omega) E
  refine ⟨f,g,?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  intro i
  simpa only [mul_one,corner,side,Nat.not_lt_zero,if_false] using hit i

/-- Index the base slots by any finite disjoint union of cardinality b. -/
private theorem one_reindex {a b : ℕ} {I : Type} [Fintype I]
    (count : Fintype.card I = b) (x : I → Fin a → ℂ) (q p : I → ℂ)
    (work : ∀ E B C : Fin a → ℂ, ∃ f g : I → Fin 2 → ℂ,
      (∀ i, ∑ t, x t i * q t * corner (f t) (g t) (slope i) = E i) ∧
      (∀ i, ∑ t, x t i * (side (f t) (slope i) * p t) = B i) ∧
      (∀ i, ∑ t, x t i * (side (g t) (slope i ^ 2) * p t) = C i)) :
    Controls a 1 b := by
  let e : Fin b ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans count.symm)
  refine ⟨fun t => x (e t),fun t => q (e t),fun t _ => p (e t),?_⟩
  intro E B C
  obtain ⟨f,g,hE,hB,hC⟩ := work E (fun i => B i 0) (fun i => C i 0)
  refine ⟨fun t => f (e t),fun t => g (e t),?_,?_,?_⟩
  · intro i
    exact (e.sum_comp (fun t => x t i * q t * corner (f t) (g t) (slope i))).trans (hE i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (f t) (slope i) * p t))).trans (hB i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (g t) (slope i ^ 2) * p t))).trans (hC i)

private theorem corner_and_strips {k b : ℕ} (hk : 2 ≤ k)
    (hb : (2*k+1)*3 ≤ 4*b) : Controls (2*k+1) 1 b := by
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
  intro E B C
  let i₀ : Fin (2*k+1) := ⟨0,by omega⟩
  let i₁ : Fin (2*k+1) := ⟨1,by omega⟩
  let last : Fin (2*k+1) := ⟨2*k,by omega⟩
  have sep : Function.Injective (slope (a:=2*k+1)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℂ)+1 = j.val+1 from h)
  have sep2 : Function.Injective (fun i : Fin (2*k+1) => slope i ^ 2) := by
    intro i j h
    simp only [slope] at h
    have hnat : (i.val+1)^2 = (j.val+1)^2 := by exact_mod_cast h
    exact Fin.ext (Nat.add_right_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hnat))
  have h₀ : slope i₀ = 1 := by simp [slope,i₀]
  have h₁ : slope i₁ = 2 := by norm_num [slope,i₁]
  have nz : slope last ≠ 0 := by
    unfold slope
    exact_mod_cast (by omega : last.val + 1 ≠ 0)
  have ne1 : slope last ≠ 1 := h₀ ▸ sep.ne (show last ≠ i₀ by simp [last,i₀,Fin.ext_iff]; omega)
  have ne2 : slope last ≠ 2 := h₁ ▸ sep.ne (show last ≠ i₁ by simp [last,i₁,Fin.ext_iff])
  obtain ⟨f,g,at₀,at₁,atB,atC⟩ :=
    shared (slope last) nz ne1 ne2 (E i₀) (E i₁) (B last) (C last)
  obtain ⟨F,G,hit⟩ := groups 2 capacity (fun i => E i - w i * corner f g (slope i))
  obtain ⟨u,hu⟩ := pairs slope sep (fun i => B i - w i * side f (slope i))
  obtain ⟨v,hv⟩ := pairs _ sep2 (fun i => C i - w i * side g (slope i ^ 2))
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

/-- Scalar controls at the sharp parameter count. -/
theorem controls {k m b : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1)
    (hb : (2*k+1)*(2*m+1) ≤ 4*b) : Controls (2*k+1) m b := by
  obtain rfl|rfl : m=0 ∨ m=1 := by omega
  · exact corner_only (by simpa using hb)
  exact corner_and_strips hk hb

end
end CriticalTensor.Odd

/- Width-two borders for odd first dimension.

For a = 2k+1 take standard basis first factors. The first two entries of
the other factors are (1,x) and (1,x²) at the distinct positive parameters
x = 1,...,a. In each normal slice the row and column elimination leaves
one scalar and two strips. Prescribe k entries in each strip using weights
with two specified moments. A shift supported at three indices changes
the remaining scalar by F + G/((x+1)(x+2)). After clearing the denominator,
the two independent base variations therefore interpolate a cubic. The
control theorem supplies these corrections simultaneously. -/

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k : ℕ}

def low (j : Fin k) : Fin (2*k+1) := ⟨j.val,by omega⟩
def high (j : Fin k) : Fin (2*k+1) := ⟨k-1+j.val,by omega⟩
def top (k : ℕ) : Fin (2*k+1) := ⟨2*k,by omega⟩
def pen (k : ℕ) : Fin (2*k+1) := ⟨2*k-1,by omega⟩
def oneIdx (k : ℕ) : Fin (2*k+1) := ⟨min 1 (2*k),by omega⟩
def mid (k : ℕ) : Fin (2*k+1) := ⟨k,by omega⟩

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

/-- The quadratic vanishing at the last two point parameters. -/
def coeff (t : Fin (2*k+1)) : ℂ :=
  (slope t - slope (pen k)) * (slope t - slope (top k))

theorem coeff_ne (t : Fin (2*k+1)) (ht : t.val < 2*k-1) : coeff t ≠ 0 := by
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
theorem moments (hk : 2 ≤ k) (T : Fin (2*k+1) → ℂ) (M : ℂ) :
    ∃ W : Fin (2*k+1) → ℂ,
      (∀ t, t.val < 2*k-1 → W t=T t) ∧
      (∑ t, W t)=0 ∧ (∑ t, W t * slope t)=M ∧
      (∑ t, W t * slope t ^ 2) =
        (∑ t, T t * coeff t) + (slope (pen k)+slope (top k))*M := by
  have ne : pen k ≠ top k := by simp [Fin.ext_iff,pen,top];omega
  obtain ⟨W,h,zero,first⟩ := adjust (pen k) (top k) ne T M
  have early (t : Fin (2*k+1)) (ht : t.val < 2*k-1) : W t = T t := by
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
    by_cases h₁ : t=pen k
    · simp [h₁,coeff]
    by_cases h₂ : t=top k
    · simp [h₂,coeff]
    rw [h t h₁ h₂]
  rw [replace,← moment]
  calc
    _ = ∑ t, (W t * coeff t + (slope (pen k)+slope (top k)) * (W t * slope t)
      - slope (pen k)*slope (top k)*W t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold coeff
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        zero,mul_zero,sub_zero]

def zCtrl (j : Fin k) : ℂ := if j.val=1 then 1 / coeff (mid k) else 0

def yCtrl (j : Fin k) : ℂ :=
  (if j.val=0 then 1 / coeff (k:=k) 0 else 0) -
  (if j.val=1 then 1 / coeff (oneIdx k) else 0)

def delta (i : Fin (2*k+1)) (F G : ℂ) (t : Fin (2*k+1)) : ℂ :=
  (if t=mid k then F / coeff (mid k) else 0) +
  (if t=0 then G / (slope (0 : Fin (2*k+1)) + slope i) / coeff (k:=k) 0 else 0) -
  (if t=oneIdx k then G / (slope (oneIdx k) + slope i) / coeff (oneIdx k) else 0)

theorem delta_sum (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) :
    (∑ t, delta i F G t * coeff t) = F + G / denom (slope i) := by
  have c₀ := coeff_ne (k:=k) 0 (by simp; omega)
  have c₁ := coeff_ne (oneIdx k) (by dsimp [oneIdx];omega)
  have cm := coeff_ne (mid k) (by dsimp [mid];omega)
  have z : slope (0 : Fin (2*k+1)) = 1 := by simp [slope]
  have o : slope (oneIdx k) = 2 := by
    simp [slope,oneIdx,min_eq_left (show 1 ≤ 2*k by omega)]
    norm_num
  simp only [delta,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [div_mul_cancel₀ _ cm,div_mul_cancel₀ _ c₀,div_mul_cancel₀ _ c₁,z,o]
  have h := slope_add_ne (0 : Fin (2*k+1)) i
  have g := slope_add_ne (oneIdx k) i
  rw [z,add_comm] at h
  rw [o,add_comm] at g
  unfold denom
  rw [add_comm 1 (slope i),add_comm 2 (slope i)]
  field_simp
  ring

theorem delta_low (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) (j : Fin k) :
    delta i F G (low j) * (slope (low j) + slope i) = G * yCtrl j := by
  have he : low j ≠ mid k := by simp [Fin.ext_iff,low,mid];omega
  have hz : low j=0 ↔ j.val=0 := by simp [Fin.ext_iff,low]
  have ho : low j=oneIdx k ↔ j.val=1 := by
    simp [Fin.ext_iff,low,oneIdx,min_eq_left (show 1 ≤ 2*k by omega)]
  unfold delta yCtrl
  simp only [if_neg he,zero_add,hz,ho]
  by_cases z : j.val=0
  · have h := hz.mpr z
    simp only [if_pos z,if_neg (show j.val≠1 by omega),h,sub_zero]
    have n := slope_add_ne (0 : Fin (2*k+1)) i
    rw [div_right_comm,div_mul_cancel₀ _ n]
    ring
  by_cases o : j.val=1
  · have h := ho.mpr o
    simp only [if_neg z,if_pos o,h]
    have n := slope_add_ne (oneIdx k) i
    rw [sub_mul,zero_mul,div_right_comm,div_mul_cancel₀ _ n]
    ring
  simp [z,o]

theorem delta_high (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) (j : Fin k) (hj : j.val ≠ 0) :
    delta i F G (high j) = F * zCtrl j := by
  have he : high j=mid k ↔ j.val=1 := by simp [Fin.ext_iff,high,mid];omega
  have hz : high j≠0 := by simp [Fin.ext_iff,high];omega
  have ho : high j≠oneIdx k := by simp [Fin.ext_iff,high,oneIdx];omega
  simp only [delta,zCtrl,he,if_neg hz,if_neg ho,add_zero,sub_zero]
  split <;> ring

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k : ℕ}

def z (t : Fin (2*k+1)) (j : Fin k) : ℂ :=
  if j.val=0 then slope t else if t=high j then 1 else 0

def y (t : Fin (2*k+1)) (j : Fin k) : ℂ :=
  if t=low j then 1 else 0

/-- Translate weights of zeroth moment zero to first-factor variations.
The two exterior slopes are x and x squared. -/
theorem variations (i : Fin (2*k+1)) (W : Fin (2*k+1) → ℂ)
    (h : (∑ t, W t) = 0) :
    ∃ U : Fin (2*k+1) → ℂ,
    (∀ g : Fin (2*k+1) → ℂ, (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t) ∧
    (∀ g : Fin (2*k+1) → ℂ,
      (∑ t, U t * (g t - g i) * (slope t ^ 2 - slope i ^ 2)) =
      (∑ t, W t * ((slope t + slope i) * g t)) - (∑ t, W t*slope t) * g i) := by
  obtain ⟨U,good⟩ := differences i W h
  have eq (g : Fin (2*k+1) → ℂ) :
      (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t := by
    simpa only [slope,weight,add_sub_add_right_eq_sub] using good g
  refine ⟨U,eq,?_⟩
  intro g
  rw [← eq (fun t => (slope t+slope i)*g t), ← eq slope, Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Assign the low and high point indices independently. They leave the
last two slots untouched, so both moments can be fixed afterwards. -/
theorem assign (i : Fin (2*k+1)) (B C : Fin k → ℂ) (M : ℂ) :
    ∃ T : Fin (2*k+1) → ℂ,
    (∀ j, T (low j)*(slope (low j) + slope i) = C j + M*y i j) ∧
    ∀ j, j.val ≠ 0 → T (high j)=B j := by
  let T (t : Fin (2*k+1)) : ℂ :=
    if h : t.val<k then
      (C ⟨t.val,h⟩ + M*y i ⟨t.val,h⟩)/(slope t + slope i)
    else if g : t.val<2*k-1 then B ⟨t.val-(k-1),by omega⟩ else 0
  refine ⟨T,?_,?_⟩
  · intro j
    have h : (low j).val < k := j.isLt
    dsimp only [T]
    rw [dif_pos h, div_mul_cancel₀ _ (slope_add_ne _ _)]
    rfl
  · intro j hj
    have h : ¬ (high j).val < k := by dsimp [high];omega
    have g : (high j).val < 2*k-1 := by dsimp [high];omega
    dsimp only [T]
    rw [dif_neg h,dif_pos g]
    congr 1
    apply Fin.ext
    dsimp [high]
    omega

/-- One scalar compatibility equation per vertex is all that remains
after the two short interior strips have been prescribed. -/
theorem local_weights (hk : 2 ≤ k) (i : Fin (2*k+1)) (B C : Fin k → ℂ) :
    ∃ K : ℂ, ∀ F G : ℂ, ∃ U : Fin (2*k+1) → ℂ,
    (∑ t, U t * (slope t-slope i) * (slope t^2-slope i^2)) =
       K - (F + G/denom (slope i)) ∧
    (∀ j, (∑ t, U t * (slope t-slope i) * (z t j-z i j)) = B j - F*zCtrl j) ∧
    ∀ j, (∑ t, U t * (y t j-y i j) * (slope t^2-slope i^2)) = C j - G*yCtrl j := by
  let j₀ : Fin k := ⟨0,by omega⟩
  let M := B j₀
  obtain ⟨T,lo,hi⟩ := assign i B C M
  refine ⟨(∑ t, T t * coeff t) + (slope (pen k)+slope (top k))*M, ?_⟩
  intro F G
  obtain ⟨W,early,zero,first,second⟩ := moments hk (fun t => T t - delta i F G t) M
  obtain ⟨U,w₁,w₂⟩ := variations i W zero
  refine ⟨U,?_,?_,?_⟩
  · rw [w₁ (fun t => slope t ^ 2),second]
    simp only [sub_mul,Finset.sum_sub_distrib,delta_sum hk]
    ring
  · intro j
    rw [w₁ (fun t => z t j)]
    by_cases hj : j.val=0
    · have eq : j=j₀ := Fin.ext hj
      rw [eq]
      simpa [z,zCtrl,j₀,M] using first
    · have sum : (∑ t, W t * z t j)=W (high j) := by simp [z,hj,mul_ite]
      rw [sum,early (high j) (by dsimp [high];omega),hi j hj,delta_high hk i F G j hj]
  · intro j
    rw [w₂ (fun t => y t j),first]
    have sum : (∑ t, W t * ((slope t + slope i) * y t j)) =
        W (low j) * (slope (low j)+slope i) := by
      simp [y,mul_ite]
    rw [sum,early (low j) (by dsimp [low];omega),sub_mul,lo,delta_low hk]
    ring

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

noncomputable section

variable {k m b : ℕ}

def rows (t : Fin (2*k+1)) : Fin (k+m) → ℂ :=
  Fin.append (y t) (fun _ => 0)

def cols (t : Fin (2*k+1)) : Fin (k+m) → ℂ :=
  Fin.append (z t) (fun _ => 0)

def extra (c : Fin k → ℂ) (q : ℂ) (p : Fin m → ℂ) : Fin (k+m) → ℂ :=
  Fin.append (fun j => q * c j) p

private theorem extra_sum {a : ℕ} (c : Fin k → ℂ) (q : Fin b → ℂ)
    (p : Fin b → Fin m → ℂ) (x : Fin b → Fin a → ℂ) (i : Fin a) (f : Fin b → ℂ) (j : Fin k) :
    (∑ t, x t i * (f t * extra c (q t) (p t) (Fin.castAdd m j))) =
      (∑ t, x t i * q t * f t) * c j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [extra,Fin.append_left]
  ring

/-- Solve the residual in every slice at once. The scalar controls handle
the final compatibility equation and any additional interior coordinates. -/
theorem solve (hk : 2 ≤ k) (ctrl : Controls (2*k+1) m b) :
    ∃ x : Fin b → Fin (2*k+1) → ℂ, ∃ l r : Fin b → Fin (k+m) → ℂ,
    ∀ E : Fin (2*k+1) → ℂ, ∀ B C : Fin (2*k+1) → Fin (k+m) → ℂ,
    ∃ U : Fin (2*k+1) → Fin (2*k+1) → ℂ, ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, U i t*(slope t-slope i)*(slope t ^ 2-slope i ^ 2)) = E i) ∧
    (∀ i j, (∑ t, U i t*(slope t-slope i)*(cols t j-cols i j)) +
      (∑ t, x t i*((f t 1-slope i*f t 0)*r t j)) = B i j) ∧
    ∀ i j, (∑ t, U i t*(rows t j-rows i j)*(slope t ^ 2-slope i ^ 2)) +
      (∑ t, x t i*((g t 1-slope i ^ 2*g t 0)*l t j)) = C i j := by
  obtain ⟨x,q,p,controls⟩ := ctrl
  refine ⟨x,fun t => extra yCtrl (q t) (p t),fun t => extra zCtrl (q t) (p t),?_⟩
  intro E B C
  choose K obtainU using fun i => local_weights hk i
    (fun j => B i (Fin.castAdd m j)) (fun j => C i (Fin.castAdd m j))
  obtain ⟨f,g,h₀,h₁,h₂⟩ := controls (fun i => denom (slope i) * (K i - E i))
    (fun i j => B i (Fin.natAdd k j)) (fun i j => C i (Fin.natAdd k j))
  let F (i : Fin (2*k+1)) := ∑ t, x t i * q t * (f t 1 - slope i * f t 0)
  let G (i : Fin (2*k+1)) := ∑ t, x t i * q t * (g t 1 - slope i ^ 2 * g t 0)
  choose U corner left right using fun i => obtainU i (F i) (G i)
  refine ⟨U,f,g,?_,?_,?_⟩
  · intro i
    have equation : denom (slope i) * F i + G i = denom (slope i) * (K i - E i) := by
      rw [← h₀ i]
      dsimp only [F,G]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [corner]
    apply mul_left_cancel₀ (denom_ne i)
    rw [mul_sub,mul_add,mul_div_cancel₀ _ (denom_ne i),equation]
    ring
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum zCtrl q p x i (fun t => f t 1 - slope i * f t 0)]
      simp only [cols,Fin.append_left]
      rw [left]
      exact sub_add_cancel _ _
    · simpa only [cols,extra,Fin.append_right,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using h₁ i t
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum yCtrl q p x i (fun t => g t 1 - slope i ^ 2 * g t 0)]
      simp only [rows,Fin.append_left]
      rw [right]
      exact sub_add_cancel _ _
    · simpa only [rows,extra,Fin.append_right,sub_self,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
        using h₂ i t

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k m b : ℕ}

def first (i : Fin (2*k+1)) (u : Side (k+m)) : ℂ :=
  u.elim ![1,slope i] (rows i)

def last (i : Fin (2*k+1)) (u : Side (k+m)) : ℂ :=
  u.elim ![1,slope i ^ 2] (cols i)

def patch (U : Fin (2*k+1) → ℂ) (u v : Side (k+m)) : ℂ :=
  ∑ t, U t * (first t u * last t v)

theorem patch_formula (i : Fin (2*k+1)) (U : Fin (2*k+1) → ℂ) (u v : Side (k+m)) :
    BorderConstruction.residual (first i) (last i) (patch U) u v =
      ∑ t, U t * (first t u - first i u) * (last t v - last i v) := by
  simp only [BorderConstruction.residual,patch,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hy : first (m:=m) t (.inl 0) = 1 := rfl
  have hz : last (m:=m) t (.inl 0) = 1 := rfl
  rw [hy,hz]
  ring

variable (x : Fin b → Fin (2*k+1) → ℂ) (l r : Fin b → Fin (k+m) → ℂ)
    (f g : Fin b → Fin 2 → ℂ) (i : Fin (2*k+1))

def strip (u v : Side (k+m)) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (r t) +
    u.elim (fun _ => 0) (l t) * v.elim (g t) (fun _ => 0))

theorem strip_corner :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inl 1) (.inl 1) = 0 := by
  simp [BorderConstruction.residual,strip]

theorem strip_left (j : Fin (k+m)) :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inl 1) (.inr j) =
      ∑ t, x t i * ((f t 1 - slope i * f t 0)*r t j) := by
  simp [BorderConstruction.residual,strip,first,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem strip_right (j : Fin (k+m)) :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inr j) (.inl 1) =
      ∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0)*l t j) := by
  simp [BorderConstruction.residual,strip,last,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end CriticalTensor.Odd

namespace CriticalTensor

open BorderConstruction _root_.CriticalTensor.Odd

/-- A width-two border for odd first dimensions. The two initial dimensions
k and k+1 cover the two residue classes modulo two. -/
theorem odd_border {k m base : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1)
    (hb : (2*k+1)*(2*m+1) ≤ 4*base) : Border (2*k+1) (k+m) 2 base (2*k+1) := by
  obtain ⟨x,l,r,prepare⟩ := Odd.solve hk (Odd.controls hk hm hb)
  refine ⟨fun t i => if t=i then 1 else 0, first, last, x,l,r,?_⟩
  intro T
  let D (i : Fin (2*k+1)) := BorderConstruction.residual (first i) (last i) (T i)
  let E (i : Fin (2*k+1)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (2*k+1)) (j : Fin (k+m)) := D i (.inl 1) (.inr j)
  let C (i : Fin (2*k+1)) (j : Fin (k+m)) := D i (.inr j) (.inl 1)
  obtain ⟨U,f,g,he,hl,hr⟩ := prepare E B C
  let A (i : Fin (2*k+1)) := T i - patch (U i) - strip x l r f g i
  have fill (i : Fin (2*k+1)) : ∃ V W : Side (k+m) → ℂ,
      ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A i u v = V u * last i v + first i u * W v := by
    refine recover (A i) rfl rfl ?_ ?_ ?_
    · dsimp only [A]
      rw [residual_sub,residual_sub,strip_corner,patch_formula]
      change E i - (∑ t, U i t * (slope t-slope i) * (slope t ^ 2-slope i ^ 2)) - 0 = 0
      rw [he,sub_self,sub_zero]
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,strip_left,patch_formula,sub_sub]
      exact sub_eq_zero.mpr (hl i j).symm
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,strip_right,patch_formula,sub_sub]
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

end CriticalTensor

/- # Scalar interpolation for even borders

Each of the two strips uses a linear interpolant on every pair. The
remaining slots supply a cubic interpolant on every group of four
vertices, with zero padding in the last group.
-/

namespace CriticalTensor.Odd

noncomputable section

private def block {a b : ℕ} (d : ℕ) (t : Fin b) (i : Fin a) : ℂ :=
  if i.val/d = t.val then 1 else 0

/-- One polynomial of degree below d per slot, evaluated on disjoint
consecutive blocks of d nodes. -/
private theorem interpolate_blocks {a b d : ℕ} (hd : 0 < d) (hb : a ≤ d*b)
    (z : ℕ → ℂ) (inj : Function.Injective z) (T : Fin a → ℂ) :
    ∃ c : Fin b → Fin d → ℂ, ∀ i : Fin a,
      (∑ t, block d t i * ∑ j, z i.val ^ j.val * c t j) = T i := by
  let pt (t : Fin b) (j : Fin d) := d*t.val+j.val
  let val (t : Fin b) (j : Fin d) := if h : pt t j < a then T ⟨pt t j,h⟩ else 0
  have solve (t : Fin b) :
      ∃ c : Fin d → ℂ, (Matrix.vandermonde (z ∘ pt t)).mulVec c = val t := by
    have distinct : Function.Injective (z ∘ pt t) :=
      fun _ _ h => Fin.ext (Nat.add_left_cancel (inj h))
    exact Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))) _
  choose c hit using solve
  refine ⟨c,?_⟩
  intro i
  let t : Fin b := ⟨i.val/d,(Nat.div_lt_iff_lt_mul hd).mpr
    (by rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt hb)⟩
  let j : Fin d := ⟨i.val%d,Nat.mod_lt _ hd⟩
  have eq : pt t j = i.val := Nat.div_add_mod _ _
  rw [Finset.sum_eq_single t]
  · have one : block d t i = 1 := if_pos rfl
    rw [one,one_mul]
    simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,
      Function.comp_apply,val,eq,dif_pos i.isLt,Fin.eta] using congrFun (hit t) j
  · intro u _ ne
    have h : i.val/d ≠ u.val := fun h => ne (Fin.ext h.symm)
    simp [block,h]
  · simp

private def node (n : ℕ) : ℂ := n+1

private theorem node_inj : Function.Injective node := by
  intro i j he
  exact_mod_cast add_right_cancel (show (i : ℂ)+1 = j+1 from he)

private theorem node_sq_inj : Function.Injective (fun n => node n ^ 2) := by
  intro i j h
  simp only [node] at h
  have hnat : (i+1)^2 = (j+1)^2 := by exact_mod_cast h
  exact Nat.add_right_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hnat)

private theorem four_slots {a b : ℕ} (hb : a ≤ 4*b) (E : Fin a → ℂ) :
    ∃ f g : Fin b → Fin 2 → ℂ, ∀ i,
      (∑ t, block 4 t i * (denom (slope i) * (f t 1 - slope i * f t 0) +
        (g t 1 - slope i ^ 2 * g t 0))) = E i := by
  obtain ⟨c,hit⟩ := interpolate_blocks (by decide) hb node node_inj E
  let r (t : Fin b) := (c t 1 - 2*c t 3)/3
  refine ⟨fun t => ![-c t 3,r t],fun t => ![r t+3*c t 3-c t 2,c t 0-2*r t],?_⟩
  intro i
  refine (Finset.sum_congr rfl ?_).trans (hit i)
  intro t _
  congr 1
  rw [Fin.sum_univ_four]
  simp only [denom,slope,node,r,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num
  ring

private theorem two_slots {k : ℕ} (z : ℕ → ℂ) (inj : Function.Injective z)
    (B : Fin (2*k) → ℂ) :
    ∃ f : Fin k → Fin 2 → ℂ, ∀ i : Fin (2*k),
      (∑ t, block 2 t i * (f t 1 - z i.val * f t 0)) = B i := by
  obtain ⟨c,hit⟩ := interpolate_blocks (by decide : 0 < 2) (le_refl (2*k)) z inj B
  refine ⟨fun t => ![-c t 1,c t 0],?_⟩
  intro i
  refine (Finset.sum_congr rfl ?_).trans (hit i)
  intro t _
  simp [Fin.sum_univ_two,sub_neg_eq_add]

private theorem even_strips {k n : ℕ} (hb : 2*k ≤ 4*n) : Controls (2*k) 1 (k+n) := by
  refine ⟨Fin.append (block 2) (block 4),
    Fin.append (fun _ : Fin k => 0) (fun _ : Fin n => 1),
    Fin.append (fun _ : Fin k => fun _ => 1) (fun _ : Fin n => fun _ => 0),?_⟩
  intro E B C
  obtain ⟨f,g,hit⟩ := four_slots hb E
  obtain ⟨u,hu⟩ := two_slots node node_inj (fun i => B i 0)
  obtain ⟨v,hv⟩ := two_slots _ node_sq_inj (fun i => C i 0)
  refine ⟨Fin.append u f,Fin.append v g,?_,?_,?_⟩
  · intro i
    rw [Fin.sum_univ_add]
    simpa only [Fin.append_left,Fin.append_right,mul_zero,zero_mul,Finset.sum_const_zero,
      zero_add,mul_one] using hit i
  · intro i j
    rw [Subsingleton.elim j 0,Fin.sum_univ_add]
    simpa only [node,slope,Fin.append_left,Fin.append_right,mul_one,mul_zero,
      Finset.sum_const_zero,add_zero] using hu i
  · intro i j
    rw [Subsingleton.elim j 0,Fin.sum_univ_add]
    simpa only [node,slope,Fin.append_left,Fin.append_right,mul_one,mul_zero,
      Finset.sum_const_zero,add_zero] using hv i

/-- The scalar control count suffices in even dimension as well. -/
theorem controls_even {k m b : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1)
    (hb : (2*k)*(2*m+1) ≤ 4*b) : Controls (2*k) m b := by
  obtain rfl|rfl : m = 0 ∨ m = 1 := by omega
  · refine ⟨block 4,fun _ => 1,fun _ _ => 0,?_⟩
    intro E B C
    obtain ⟨f,g,hit⟩ := four_slots (b:=b) (by simpa using hb) E
    refine ⟨f,g,?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
    simpa only [mul_one] using hit
  · change (2*k)*3 ≤ 4*b at hb
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ b)
    exact even_strips (by omega)

end
end CriticalTensor.Odd

/- # Rectangular width-two growth for matching parity

Write the first dimension as a and the gap between the other two as g.
If g ≤ a−2 and a−2−g is even, use p = (a−2+g)/2 free columns
and q = (a−2−g)/2 free rows. The remaining strip lengths both equal n.
Pair their entries in cyclic order and use a Vandermonde system to
interpolate n coordinates at each of the a vertices. The same base
points work on both strips. The dimension count supplies the required
ceiling of a·n/2 base points, even when a·n is odd. -/

namespace CriticalTensor.Rectangular

open BorderConstruction

noncomputable section

private theorem interpolate {x y : ℂ} (h : x ≠ y) (u v : ℂ) :
    ∃ l : Fin 2 → ℂ, l 1 - x * l 0 = u ∧ l 1 - y * l 0 = v := by
  let q := (v-u)/(x-y)
  refine ⟨![q,u+x*q], ?_, ?_⟩
  · simp
  · change u+x*q-y*q=v
    have hq : (x-y)*q = v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
    linear_combination hq

/-- Pair consecutive positions in the listing by layer and then label. When
the last position is alone, pair it with the first. Every pair uses two
different labels, and each label's layers occur at distinct primary samples. -/
theorem cyclic_schedule (m n : ℕ) (hm : 2≤ m) :
    let S := Fin ((n*m+1)/2)
    ∃ L R : S → Fin n × Fin m, ∃ sample : Fin m → Fin n → S,
      (∀ s,(L s).2 ≠ (R s).2) ∧ (∀ i,Function.Injective (sample i)) ∧
      ∀ i j,L (sample i j)=(j,i) ∨ R (sample i j)=(j,i) := by
  intro S
  let even (s : S) : Fin (n*m) := ⟨2*s.val,by have := s.isLt; omega⟩
  let next (s : S) : Fin (n*m) := if h : 2*s.val+1<n*m then ⟨2*s.val+1,h⟩
    else ⟨0,by have := s.isLt; omega⟩
  let sample (i : Fin m) (j : Fin n) : S :=
    ⟨(finProdFinEquiv (j,i)).val/2,by have := (finProdFinEquiv (j,i)).isLt; omega⟩
  have next_ne (q : ℕ) : q%m ≠ (q+1)%m := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1< m)]
    have bound := Nat.mod_lt q (by omega : 0< m)
    by_cases hs : q%m+1< m
    · rw [Nat.mod_eq_of_lt hs]; omega
    · rw [show q%m+1=m by omega,Nat.mod_self]; omega
  refine ⟨fun s => finProdFinEquiv.symm (even s),fun s => finProdFinEquiv.symm (next s),
    sample,?_,?_,?_⟩
  · intro s hg
    apply next_ne (2*s.val)
    have eq := congrArg Fin.val hg
    change (2*s.val)%m=(next s).val%m at eq
    by_cases h : 2*s.val+1<n*m
    · simpa only [next,dif_pos h] using eq
    · have last : 2*s.val+1=n*m := by have := (even s).isLt; change 2*s.val<n*m at this; omega
      simpa [next,h,last] using eq
  · intro i j k eq
    have strict : StrictMono (fun t : ℕ => (i.val+m*t)/2) := by
      apply strictMono_nat_of_lt_succ
      intro t
      have bound : i.val+m*t+2 ≤ i.val+m*(t+1) := by rw [Nat.mul_add]; omega
      omega
    exact Fin.ext (strict.injective (congrArg Fin.val eq))
  · intro i j
    let q := finProdFinEquiv (j,i)
    have hit : (sample i j).val=q.val/2 := rfl
    by_cases h : q.val%2=0
    · left
      have he : even (sample i j)=q := Fin.ext (by change 2*(sample i j).val=q.val; omega)
      exact (congrArg finProdFinEquiv.symm he).trans (finProdFinEquiv.symm_apply_apply _)
    · right
      have he : 2*(sample i j).val+1=q.val := by omega
      have bound : 2*(sample i j).val+1<n*m := he ▸ q.isLt
      have hn : next (sample i j)=q := Fin.ext (by simp only [next,dif_pos bound,he])
      exact (congrArg finProdFinEquiv.symm hn).trans (finProdFinEquiv.symm_apply_apply _)

/-- Interpolation coefficients at distinct points for one strip. -/
theorem vandermonde {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f)
    (T : Fin n → ℂ) : ∃ v : Fin n → ℂ, ∀ j,
    (∑ i, v i * (f i)^j.val) = T j := by
  have hd : (Matrix.vandermonde f).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hf
  have h : Function.Surjective (Matrix.vandermonde f).transpose.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨v,hv⟩ := h T
  refine ⟨v,?_⟩
  intro j
  convert congrFun hv j using 1
  exact Finset.sum_congr rfl fun i _ => by
    simp [Matrix.vandermonde_apply,mul_comm]

/-- Pair the list of all strip entries, ordered first by layer, then by
first-axis coordinate. The two independent directions at a base point
interpolate its two entries. Vandermonde interpolation converts the list
at each vertex back to the ordinary coordinate basis. -/
theorem base_pairs {a n b : ℕ} (ha : 2 ≤ a) (hr : a*n ≤ 2*b) :
    ∃ x : Fin b → Fin a → ℂ, ∀ d p : ℕ, d ≤ p+n →
    ∃ y : Fin b → Fin d → ℂ,
    ∀ T : Fin a → Fin d → ℂ, ∃ v : Fin b → Fin 2 → ℂ,
    ∀ i j, (∑ t, x t i * ((v t 1 - weight i * v t 0)*y t j)) =
      if j.val < p then 0 else T i j := by
  classical
  obtain ⟨L,R,slot,ne,inj,cover⟩ := cyclic_schedule a n ha
  have slots : (n*a+1)/2 ≤ b := by rw [Nat.mul_comm n a]; omega
  let sample (i : Fin a) (j : Fin n) : Fin b := Fin.castLE slots (slot i j)
  have distinct (i : Fin a) : Function.Injective (sample i) := by
    intro j l h
    exact inj i (Fin.ext (congrArg (Fin.val (n:=b)) h))
  let x (t : Fin b) (i : Fin a) : ℂ := if ∃ j, sample i j=t then 1 else 0
  refine ⟨x,?_⟩
  intro d p hd
  let y (t : Fin b) (j : Fin d) : ℂ := if j.val<p then 0 else weight t ^ (j.val-p)
  refine ⟨y,?_⟩
  intro T
  let target (i : Fin a) (j : Fin n) :=
    if h : p+j.val<d then T i ⟨p+j.val,h⟩ else 0
  choose V hv using fun i => vandermonde (fun j => weight (sample i j))
    (weight_injective.comp (distinct i)) (target i)
  have each (t : Fin b) : ∃ f : Fin 2 → ℂ, ∀ i j, sample i j=t → f 1-weight i*f 0=V i j := by
    by_cases lim : t.val < (n*a+1)/2
    · let s : Fin ((n*a+1)/2) := ⟨t.val,lim⟩
      obtain ⟨f,hl,hr'⟩ := interpolate (weight_injective.ne (ne s))
        (V (L s).2 (L s).1) (V (R s).2 (R s).1)
      refine ⟨f,?_⟩
      intro i j hit
      have eq : slot i j=s := Fin.ext (congrArg (Fin.val (n:=b)) hit)
      rcases cover i j with h|h
      · rw [eq] at h
        rwa [h] at hl
      · rw [eq] at h
        rwa [h] at hr'
    · refine ⟨0,?_⟩
      intro i j hit
      subst t
      exact (lim (slot i j).isLt).elim
  choose v ok using each
  refine ⟨v,?_⟩
  intro i j
  by_cases small : j.val<p
  · simp [y,small]
  rw [if_neg small]
  let z : Fin n := ⟨j.val-p,by omega⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (sample i))) ?_,
    Finset.sum_image (distinct i).injOn]
  · have eqj : p+z.val=j.val := by dsimp [z];omega
    have here : target i z=T i j := by simp [target,eqj]
    rw [← here,← hv]
    apply Finset.sum_congr rfl
    intro l _
    have hit : x (sample i l) i=1 := if_pos ⟨l,rfl⟩
    rw [hit,one_mul, ok _ i l rfl]
    simp [y,small,z]
  · intro t _ out
    have no : ¬ ∃ l, sample i l=t := by
      rintro ⟨l,rfl⟩
      exact out (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
    simp [x,no]

end
end CriticalTensor.Rectangular

namespace CriticalTensor.Rectangular

open BorderConstruction

noncomputable section

def mark {a d : ℕ} (length offset : ℕ) (t : Fin a) (j : Fin d) : ℂ :=
  if j.val < length ∧ t.val=offset+j.val then 1 else 0

theorem mark_sum {a d : ℕ} (W : Fin a → ℂ) (j : Fin d) (length offset : ℕ)
    (h : j.val < length) (v : Fin a) (hv : v.val=offset+j.val) :
    (∑ t, W t * mark length offset t j) = W v := by
  simp [mark,h,← hv,Fin.val_inj,mul_ite]

/-- The p free columns and q free rows use disjoint point indices.
Their total must leave two indices for the exterior moments. -/
theorem weights {a b c p q : ℕ} (ha : 2 ≤ a) (hp : p ≤ c) (hq : q ≤ b)
    (totalCount : p+q=a-2) (i : Fin a) (E : ℂ) (B : Fin c → ℂ) (C : Fin b → ℂ) :
    ∃ U : Fin a → ℂ,
      (∑ t, U t * (weight t - weight i) * (weight t - weight i)) = E ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (mark p 0 t j - mark p 0 i j)) =
        if j.val < p then B j else 0) ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (mark q p t j - mark q p i j)) =
        if j.val < q then C j else 0) := by
  let u : Fin a := ⟨a-2, by omega⟩
  let v : Fin a := ⟨a-1, by omega⟩
  let T (t : Fin a) : ℂ :=
    if h : t.val<p then B ⟨t.val,by omega⟩
    else if g : t.val<a-2 then C ⟨t.val-p,by omega⟩ else 0
  have ne : u≠v := by simp [Fin.ext_iff,u,v]; omega
  obtain ⟨W,fixed,zero,total⟩ := adjust u v ne T E
  obtain ⟨U,good⟩ := differences i W zero
  refine ⟨U,(good weight).trans total,?_,?_⟩
  · intro j
    rw [good (fun t => mark p 0 t j)]
    split
    next h =>
      let t : Fin a := ⟨j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      rw [mark_sum W j p 0 h t (by simp [t]),fixed t hu hv]
      simp [T,t,h]
    next h => simp [mark,h]
  · intro j
    rw [good (fun t => mark q p t j)]
    split
    next h =>
      let t : Fin a := ⟨p+j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      have ht : ¬t.val<p := by dsimp [t];omega
      have ht' : t.val<a-2 := by dsimp [t];omega
      rw [mark_sum W j q p h t rfl,fixed t hu hv]
      dsimp only [T]
      rw [dif_neg ht,dif_pos ht']
      congr 1
      apply Fin.ext
      dsimp [t]
      omega
    next h => simp [mark,h]

end
end CriticalTensor.Rectangular

namespace CriticalTensor.Rectangular

open BorderConstruction

noncomputable section

def point {a d : ℕ} (length offset : ℕ) (i : Fin a) (u : Side d) : ℂ :=
  u.elim ![1,weight i] (mark length offset i)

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

def regular {a b c : ℕ} (p q : ℕ) (U : Fin a → ℂ) (u : Side b) (v : Side c) : ℂ :=
  ∑ t, U t * (point q p t u * point p 0 t v)

theorem regular_formula {a b c : ℕ} (p q : ℕ) (i : Fin a) (U : Fin a → ℂ) (u : Side b) (v : Side c) :
    rectResidual (point q p i) (point p 0 i) (regular p q U) u v =
      ∑ t, U t * (point q p t u - point q p i u) * (point p 0 t v - point p 0 i v) := by
  simp only [rectResidual,regular,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hy : point (d:=b) q p t (.inl 0) = 1 := rfl
  have hz : point (d:=c) p 0 t (.inl 0) = 1 := rfl
  rw [hy,hz]
  ring

def arms {a b c n : ℕ} (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ) (z : Fin n → Fin c → ℂ)
    (f g : Fin n → Fin 2 → ℂ) (i : Fin a) (u : Side b) (v : Side c) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (z t) +
    u.elim (fun _ => 0) (y t) * v.elim (g t) (fun _ => 0))

variable {a b c n : ℕ} (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ) (z : Fin n → Fin c → ℂ)
    (f g : Fin n → Fin 2 → ℂ) (i : Fin a)

theorem arms_corner (p q : ℕ) :
    rectResidual (point q p i) (point p 0 i) (arms x y z f g i) (.inl 1) (.inl 1) = 0 := by
  simp [rectResidual,arms]

theorem arms_left (p q : ℕ) (j : Fin c) :
    rectResidual (point q p i) (point p 0 i) (arms x y z f g i) (.inl 1) (.inr j) =
      ∑ t, x t i * ((f t 1 - weight i * f t 0)*z t j) := by
  simp [rectResidual,arms,point,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem arms_right (p q : ℕ) (j : Fin b) :
    rectResidual (point q p i) (point p 0 i) (arms x y z f g i) (.inr j) (.inl 1) =
      ∑ t, x t i * ((g t 1 - weight i * g t 0)*y t j) := by
  simp [rectResidual,arms,point,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end CriticalTensor.Rectangular

namespace CriticalTensor.Rectangular

open BorderConstruction

/-- A width-two rectangular border. Allocate p regular columns and q
regular rows. The two strips share n base coordinates, paired at the
same vertices but with independent interpolation targets. -/
theorem border {a b c p q n base : ℕ} (ha : 2 ≤ a)
    (hp : p ≤ c) (hq : q ≤ b) (totalCount : p+q=a-2)
    (nr : c ≤ p+n) (nl : b ≤ q+n) (hr : a*n ≤ 2*base) :
    RectBorder a b c 2 base a := by
  obtain ⟨x,pairs⟩ := base_pairs ha hr
  obtain ⟨y,sy⟩ := pairs b q nl
  obtain ⟨z,sz⟩ := pairs c p nr
  refine ⟨fun t i => if t=i then 1 else 0, point q p, point p 0, x,y,z,?_⟩
  intro T
  let D (i : Fin a) := rectResidual (point q p i) (point p 0 i) (T i)
  let E (i : Fin a) := D i (.inl 1) (.inl 1)
  let B (i : Fin a) (j : Fin c) := D i (.inl 1) (.inr j)
  let C (i : Fin a) (j : Fin b) := D i (.inr j) (.inl 1)
  obtain ⟨f,hf⟩ := sz B
  obtain ⟨g,hg⟩ := sy C
  choose U corner first second using fun i => weights ha hp hq totalCount i (E i) (B i) (C i)
  let A (i : Fin a) := T i - regular p q (U i) - arms x y z f g i
  have fill (i : Fin a) : ∃ V : Side b → ℂ, ∃ W : Side c → ℂ,
      ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A i u v = V u * point p 0 i v + point q p i u * W v := by
    refine recover (A i) rfl rfl ?_ ?_ ?_
    · dsimp only [A]
      rw [rectResidual_sub,rectResidual_sub,arms_corner,regular_formula]
      change E i - (∑ t, U i t * (weight t-weight i) * (weight t-weight i)) - 0 = 0
      rw [corner,sub_self,sub_zero]
    · intro j
      dsimp only [A]
      rw [rectResidual_sub,rectResidual_sub,arms_left,hf,regular_formula]
      change B i j - (∑ t, U i t * (weight t-weight i) * (mark p 0 t j - mark p 0 i j)) -
        (if j.val<p then 0 else B i j) = 0
      rw [first]
      split <;> simp
    · intro j
      dsimp only [A]
      rw [rectResidual_sub,rectResidual_sub,arms_right,hg,regular_formula]
      change C i j - (∑ t, U i t * (mark q p t j - mark q p i j) * (weight t-weight i)) -
        (if j.val<q then 0 else C i j) = 0
      have eq := second i j
      rw [Finset.sum_congr rfl (fun t _ =>
        mul_right_comm (U i t) (weight t-weight i) (mark q p t j - mark q p i j))] at eq
      rw [eq]
      split <;> simp
  choose V W good using fill
  refine ⟨fun t i => U i t,V,W,f,g,?_⟩
  intro i j l h
  have eq := good i j l h
  change T i j l - regular p q (U i) j l - arms x y z f g i j l =
    V i j * point p 0 i l + point q p i j * W i l at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [← mul_add]
  change T i j l = regular p q (U i) j l + V i j * point p 0 i l + point q p i j * W i l +
    arms x y z f g i j l
  linear_combination eq

end CriticalTensor.Rectangular


namespace CriticalTensor.RectTail

/-- If the short strips have lengths p and q and the remaining lengths
are both n, the ambient count equals the border cost times the denominator
plus a nonnegative correction. -/
theorem matching_cost {a b gap p q n : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (split : p+q=a-2) (rows : b=q+n) (cols : b+gap=p+n) :
    a*n ≤ 2*rank a b gap := by
  let N := a+b+(b+gap)-2
  have pos : 0 < N := by dsimp [N];omega
  have cap : a*b*(b+gap) ≤ N*rank a b gap :=
    (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have identity : N*(a*n)+2*a*p*q = 2*(a*b*(b+gap)) := by
    rw [show N=2*(p+q+n) by dsimp [N];omega,cols,rows]
    ring
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ N*(a*n)+2*a*p*q := Nat.le_add_right _ _
    _ = _ := identity
    _ ≤ 2*(N*rank a b gap) := Nat.mul_le_mul_left _ cap
    _ = _ := by ring

/-- One rectangular border covers both parity cases. -/
theorem matching_expected {a b gap : ℕ} (ha : 2 ≤ a) (le : gap ≤ a-2)
    (hb : a ≤ b) (parity : Even (a-2-gap)) :
    RectBorder a b (b+gap) 2 (rank a b gap) a := by
  obtain ⟨q,hq⟩ := parity
  have room := matching_cost (p:=q+gap) (q:=q) (n:=b-q) (gap:=gap)
    ha hb (by omega) (by omega) (by omega)
  exact Rectangular.border (p:=q+gap) (q:=q) (n:=b-q)
    ha (by omega) (by omega) (by omega) (by omega) (by omega) room

theorem even_cost {k b g : ℕ} (hk : 2 ≤ k) (le : g ≤ k-1) (hb : 2*k ≤ b) :
    k*(b+g+1-k) ≤ rank (2*k) b (2*g) := by
  have bound := matching_cost (a:=2*k) (b:=b) (gap:=2*g) (p:=k-1+g) (q:=k-1-g)
    (n:=b+g+1-k) (by omega) hb (by omega) (by omega) (by omega)
  rw [Nat.mul_assoc] at bound
  omega

theorem even_expected {a b gap : ℕ} (ha : 4 ≤ a) (ea : Even a) (eg : Even gap)
    (le : gap ≤ a-2) (hb : a ≤ b) :
    RectBorder a b (b+gap) 2 (rank a b gap) a := by
  obtain ⟨k,hk⟩ := ea
  obtain ⟨g,hg⟩ := eg
  exact matching_expected (by omega) le hb ⟨k-1-g,by omega⟩

theorem odd_expected {a b gap : ℕ} (ha : 3 ≤ a) (ea : Odd a) (eg : Odd gap)
    (le : gap ≤ a-2) (hb : a ≤ b) :
    RectBorder a b (b+gap) 2 (rank a b gap) a := by
  obtain ⟨k,hk⟩ := ea
  obtain ⟨g,hg⟩ := eg
  exact matching_expected (by omega) le hb ⟨k-1-g,by omega⟩

/-- A tangent span propagates for every pair of matching parities. -/
theorem matching_grow {a b gap : ℕ} (ha : 2 ≤ a) (le : gap ≤ a-2) (hb : a ≤ b)
    (parity : Even (a-2-gap)) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rw [show b+2*t+gap=b+gap+2*t by omega]
  exact rect_grow a b (b+gap) 2 _ a t base (matching_expected ha le hb parity)
    (cross_width_two a ha)

theorem even_grow {a b gap : ℕ} (ha : 4 ≤ a) (ea : Even a) (eg : Even gap)
    (le : gap ≤ a-2) (hb : a ≤ b) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rw [show b+2*t+gap=b+gap+2*t by omega]
  exact rect_grow a b (b+gap) 2 _ a t base (even_expected ha ea eg le hb)
    (cross_width_two a (by omega))

theorem odd_grow {a b gap : ℕ} (ha : 3 ≤ a) (ea : Odd a) (eg : Odd gap)
    (le : gap ≤ a-2) (hb : a ≤ b) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rw [show b+2*t+gap=b+gap+2*t by omega]
  exact rect_grow a b (b+gap) 2 _ a t base (odd_expected ha ea eg le hb)
    (cross_width_two a (by omega))

end CriticalTensor.RectTail

/- # Propagation of square border configurations

An old border and the two ordered interactions with a new group can be
specialized simultaneously. Extending the old factors by zero makes the
three resulting sets of equations independent. The new group becomes
part of the larger base, so the next border has the same width.
-/

namespace CriticalTensor

/-- Additional base samples may be assigned zero factors. -/
theorem border_mono {a d b n : ℕ} (h : b ≤ n) (hb : Border a d 2 b a) :
    Border a d 2 n a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨X,Y,Z,x,y,z,hb⟩ := hb
  refine ⟨X,Y,Z,Fin.append x (0 : Fin m → _),Fin.append y (0 : Fin m → _),
    Fin.append z (0 : Fin m → _),?_⟩
  intro T
  obtain ⟨U,V,W,v,w,hv⟩ := hb T
  refine ⟨U,V,W,Fin.append v (0 : Fin m → _),Fin.append w (0 : Fin m → _),?_⟩
  intro i j k hit
  simpa [Fin.sum_univ_add] using hv i j k hit

namespace Growth

variable (p : Dimensions)

private theorem border_common (hb : Border p.a p.d p.h p.base p.extra)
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
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M each 1 one_ne_zero
  have hit (k) : Function.Surjective (block p x (s k)).mulVec := by
    simpa only [M,block_eval] using hx k
  exact ⟨x,hit none,fun q => hit (some q)⟩

private theorem recover_parameters (u : V p Bool → ℂ) :
    ∃ x : Fin p.base → Fin p.a → ℂ, ∃ y z : Fin p.base → Fin p.d → ℂ,
    ∃ X : Bool → Fin p.extra → Fin p.a → ℂ,
    ∃ Y Z : Bool → Fin p.extra → LocalAxis p → ℂ, u = param p x y z X Y Z := by
  refine ⟨fun t i => u (.inl (t,.inl i)),fun t j => u (.inl (t,.inr (.inl j))),
    fun t k => u (.inl (t,.inr (.inr k))),fun g t i => u (.inr (g,t,.inl i)),
    fun g t j => u (.inr (g,t,.inr (.inl j))),fun g t k => u (.inr (g,t,.inr (.inr k))),?_⟩
  funext s
  rcases s with ⟨t,i|j|k⟩ | ⟨g,t,i|j|k⟩ <;> rfl

variable (x : Fin p.base → Fin p.a → ℂ) (y z : Fin p.base → Fin p.d → ℂ)
  (X : Bool → Fin p.extra → Fin p.a → ℂ) (Y Z : Bool → Fin p.extra → LocalAxis p → ℂ)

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
    (T : Fin p.a → LocalAxis p → LocalAxis p → ℂ) :
    ∃ U : Fin p.extra → Fin p.a → ℂ, ∃ V W : Fin p.extra → LocalAxis p → ℂ,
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
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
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
theorem extend_border (hb : Border p.a p.d p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) :
    Border p.a (p.d+p.h) p.h (p.base+p.extra) p.extra := by
  obtain ⟨u,old,cross⟩ := border_common p hb hc
  obtain ⟨x,y,z,X,Y,Z,rfl⟩ := recover_parameters p u
  let extend (f : LocalAxis p → ℂ) (g : Fin p.h → ℂ) :
      (Fin p.h ⊕ Fin (p.d+p.h)) → ℂ :=
    Sum.elim (fun j => f (.inl j)) (Fin.append (fun j => f (.inr j)) g)
  let base (f : Fin p.base → Fin p.d → ℂ) (g : Fin p.extra → LocalAxis p → ℂ) :
      Fin (p.base+p.extra) → Fin (p.d+p.h) → ℂ :=
    Fin.append (fun t => Fin.append (f t) (0 : Fin p.h → ℂ))
      (fun t => Fin.append (0 : Fin p.d → ℂ) (fun j => g t (.inl j)))
  refine ⟨X false,fun t => extend (Y false t) 0,fun t => extend (Z false t) 0,
    Fin.append x (X true),base y (Y true),base z (Z true),?_⟩
  intro T
  let e : LocalAxis p → Fin p.h ⊕ Fin (p.d+p.h) := Sum.map id (Fin.castAdd p.h)
  obtain ⟨U,V,W,v,w,h₀⟩ := solve_border p x y z X Y Z old (fun i j k => T i (e j) (e k))
  let f : Pair Bool := ⟨(false,true),by decide⟩
  let g : Pair Bool := ⟨(true,false),by decide⟩
  obtain ⟨v₁,W₁,h₁⟩ := solve_cross p x y z X Y Z f (cross f)
    (fun i j k => T i (.inl j) (.inr (Fin.natAdd p.d k)))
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

end Growth

/-- Each pair of additional base coordinates costs a further a samples. -/
theorem border_step {a d b : ℕ} (ha : 2 ≤ a) (hb : Border a d 2 b a) :
    Border a (d+2) 2 (b+a) a :=
  Growth.extend_border ⟨a,d,2,b,a⟩ hb (cross_width_two a ha)

end CriticalTensor

/- # Propagation of rectangular border configurations

As in the square case, the two new strips are distinct ordered
interactions. Their variations extend the original border solution.
The embeddings into the larger axes use the two interior sizes separately.
-/

namespace CriticalTensor

/-- Additional base samples may be assigned zero factors. -/
theorem rect_border_mono {a b c m n : ℕ} (h : m ≤ n) (hb : RectBorder a b c 2 m a) :
    RectBorder a b c 2 n a := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨X,Y,Z,x,y,z,hb⟩ := hb
  refine ⟨X,Y,Z,Fin.append x (0 : Fin q → _),Fin.append y (0 : Fin q → _),
    Fin.append z (0 : Fin q → _),?_⟩
  intro T
  obtain ⟨U,V,W,v,w,hv⟩ := hb T
  refine ⟨U,V,W,Fin.append v (0 : Fin q → _),Fin.append w (0 : Fin q → _),?_⟩
  intro i j k hit
  simpa [Fin.sum_univ_add] using hv i j k hit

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

/- # Rectangular growth when the gap and first dimension have opposite parity

For two regular strip lengths s,l ≥ 2 use s+l+1 first coordinates.
Take the exterior slopes to be x and x squared at distinct positive x.
After two moment conditions are imposed, one scalar per vertex remains.
The correction changes that scalar by F + G/((x+1)(x+2)). Multiplying by
the denominator turns the correction into a cubic interpolation problem
on groups of at most four vertices. Propagating both interior dimensions
by two then handles all lengths of the common tail.

This generalizes the square odd-border construction to separate strip
lengths. Together with the matching-parity growth theorem, it applies
to every gap from zero to a−2 except a−3.
-/

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne Controls)

noncomputable section

variable {short long : ℕ}

def low (long : ℕ) (j : Fin short) : Fin (short+long+1) := ⟨j.val,by omega⟩
def high (short : ℕ) (j : Fin long) : Fin (short+long+1) := ⟨short-1+j.val,by omega⟩
def top (short long : ℕ) : Fin (short+long+1) := ⟨short+long,by omega⟩
def pen (short long : ℕ) : Fin (short+long+1) := ⟨short+long-1,by omega⟩
def oneIdx (short long : ℕ) : Fin (short+long+1) := ⟨min 1 (short+long),by omega⟩
def mid (short long : ℕ) : Fin (short+long+1) := ⟨short,by omega⟩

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

def zCtrl (short : ℕ) (j : Fin long) : ℂ := if j.val=1 then 1 / coeff (mid short long) else 0

def yCtrl (long : ℕ) (j : Fin short) : ℂ :=
  (if j.val=0 then 1 / coeff (short:=short) (long:=long) 0 else 0) -
  (if j.val=1 then 1 / coeff (oneIdx short long) else 0)

def delta (i : Fin (short+long+1)) (F G : ℂ) (t : Fin (short+long+1)) : ℂ :=
  (if t=mid short long then F / coeff (mid short long) else 0) +
  (if t=0 then G / (slope (0 : Fin (short+long+1)) + slope i) / coeff (short:=short) (long:=long) 0 else 0) -
  (if t=oneIdx short long then G / (slope (oneIdx short long) + slope i) / coeff (oneIdx short long) else 0)

theorem delta_sum (hk : 2 ≤ short) (hl : 2 ≤ long) (i : Fin (short+long+1)) (F G : ℂ) :
    (∑ t, delta i F G t * coeff t) = F + G / denom (slope i) := by
  have c₀ := coeff_ne (short:=short) (long:=long) 0 (by simp; omega)
  have c₁ := coeff_ne (oneIdx short long) (by dsimp [oneIdx];omega)
  have cm := coeff_ne (mid short long) (by dsimp [mid];omega)
  have z : slope (0 : Fin (short+long+1)) = 1 := by simp [Odd.slope]
  have o : slope (oneIdx short long) = 2 := by
    simp [Odd.slope,oneIdx,min_eq_left (show 1 ≤ short+long by omega)]
    norm_num
  simp only [delta,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [div_mul_cancel₀ _ cm,div_mul_cancel₀ _ c₀,div_mul_cancel₀ _ c₁,z,o]
  have h := slope_add_ne (0 : Fin (short+long+1)) i
  have g := slope_add_ne (oneIdx short long) i
  rw [z,add_comm] at h
  rw [o,add_comm] at g
  unfold denom
  rw [add_comm 1 (slope i),add_comm 2 (slope i)]
  field_simp
  ring

theorem delta_low (hk : 2 ≤ short) (i : Fin (short+long+1)) (F G : ℂ) (j : Fin short) :
    delta i F G (low long j) * (slope (low long j) + slope i) = G * yCtrl long j := by
  have he : low long j ≠ mid short long := by simp [Fin.ext_iff,low,mid];omega
  have hz : low long j=0 ↔ j.val=0 := by simp [Fin.ext_iff,low]
  have ho : low long j=oneIdx short long ↔ j.val=1 := by
    simp [Fin.ext_iff,low,oneIdx,min_eq_left (show 1 ≤ short+long by omega)]
  unfold delta yCtrl
  simp only [if_neg he,zero_add,hz,ho]
  by_cases z : j.val=0
  · have h := hz.mpr z
    simp only [if_pos z,if_neg (show j.val≠1 by omega),h,sub_zero]
    have n := slope_add_ne (0 : Fin (short+long+1)) i
    rw [div_right_comm,div_mul_cancel₀ _ n]
    ring
  by_cases o : j.val=1
  · have h := ho.mpr o
    simp only [if_neg z,if_pos o,h]
    have n := slope_add_ne (oneIdx short long) i
    rw [sub_mul,zero_mul,div_right_comm,div_mul_cancel₀ _ n]
    ring
  simp [z,o]

theorem delta_high (hk : 2 ≤ short) (i : Fin (short+long+1)) (F G : ℂ) (j : Fin long) (hj : j.val ≠ 0) :
    delta i F G (high short j) = F * zCtrl short j := by
  have he : high short j=mid short long ↔ j.val=1 := by simp [Fin.ext_iff,high,mid];omega
  have hz : high short j≠0 := by simp [Fin.ext_iff,high];omega
  have ho : high short j≠oneIdx short long := by simp [Fin.ext_iff,high,oneIdx];omega
  simp only [delta,zCtrl,he,if_neg hz,if_neg ho,add_zero,sub_zero]
  split <;> ring

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne Controls)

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

/-- One scalar compatibility equation per vertex is all that remains
after the two short interior strips have been prescribed. -/
theorem local_weights (hk : 2 ≤ short) (hl : 2 ≤ long) (i : Fin (short+long+1)) (B : Fin long → ℂ) (C : Fin short → ℂ) :
    ∃ K : ℂ, ∀ F G : ℂ, ∃ U : Fin (short+long+1) → ℂ,
    (∑ t, U t * (slope t-slope i) * (slope t^2-slope i^2)) =
       K - (F + G/denom (slope i)) ∧
    (∀ j, (∑ t, U t * (slope t-slope i) * (z t j-z i j)) = B j - F*zCtrl short j) ∧
    ∀ j, (∑ t, U t * (y t j-y i j) * (slope t^2-slope i^2)) = C j - G*yCtrl long j := by
  let j₀ : Fin long := ⟨0,by omega⟩
  let M := B j₀
  obtain ⟨T,lo,hi⟩ := assign hk i B C M
  refine ⟨(∑ t, T t * coeff t) + (slope (pen short long)+slope (top short long))*M, ?_⟩
  intro F G
  obtain ⟨W,early,zero,first,second⟩ := moments hk (fun t => T t - delta i F G t) M
  obtain ⟨U,w₁,w₂⟩ := variations i W zero
  refine ⟨U,?_,?_,?_⟩
  · rw [w₁ (fun t => slope t ^ 2),second]
    simp only [sub_mul,Finset.sum_sub_distrib,delta_sum hk hl]
    ring
  · intro j
    rw [w₁ (fun t => z t j)]
    by_cases hj : j.val=0
    · have eq : j=j₀ := Fin.ext hj
      rw [eq]
      simpa [z,zCtrl,j₀,M] using first
    · have sum : (∑ t, W t * z t j)=W (high short j) := by simp [z,hj,mul_ite]
      rw [sum,early (high short j) (by dsimp [high];omega),hi j hj,delta_high hk i F G j hj]
  · intro j
    rw [w₂ (fun t => y t j),first]
    have sum : (∑ t, W t * ((slope t + slope i) * y t j)) =
        W (low long j) * (slope (low long j)+slope i) := by
      simp [y,mul_ite]
    rw [sum,early (low long j) (by dsimp [low];omega),sub_mul,lo,delta_low hk]
    ring

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift
open _root_.CriticalTensor.Odd (slope denom denom_ne Controls)

noncomputable section

variable {short long m b : ℕ}

def rows (t : Fin (short+long+1)) : Fin (short+m) → ℂ :=
  Fin.append (y t) (fun _ => 0)

def cols (t : Fin (short+long+1)) : Fin (long+m) → ℂ :=
  Fin.append (z t) (fun _ => 0)

def extra (c : Fin short → ℂ) (q : ℂ) (p : Fin m → ℂ) : Fin (short+m) → ℂ :=
  Fin.append (fun j => q * c j) p

private theorem extra_sum {a : ℕ} (c : Fin short → ℂ) (q : Fin b → ℂ)
    (p : Fin b → Fin m → ℂ) (x : Fin b → Fin a → ℂ) (i : Fin a) (f : Fin b → ℂ) (j : Fin short) :
    (∑ t, x t i * (f t * extra c (q t) (p t) (Fin.castAdd m j))) =
      (∑ t, x t i * q t * f t) * c j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [extra,Fin.append_left]
  ring

/-- Solve the residual in every slice at once. The scalar controls handle
the final compatibility equation and any additional interior coordinates. -/
theorem solve (hk : 2 ≤ short) (hl : 2 ≤ long) (ctrl : Controls (short+long+1) m b) :
    ∃ x : Fin b → Fin (short+long+1) → ℂ, ∃ l : Fin b → Fin (short+m) → ℂ, ∃ r : Fin b → Fin (long+m) → ℂ,
    ∀ E : Fin (short+long+1) → ℂ, ∀ B : Fin (short+long+1) → Fin (long+m) → ℂ, ∀ C : Fin (short+long+1) → Fin (short+m) → ℂ,
    ∃ U : Fin (short+long+1) → Fin (short+long+1) → ℂ, ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, U i t*(slope t-slope i)*(slope t ^ 2-slope i ^ 2)) = E i) ∧
    (∀ i j, (∑ t, U i t*(slope t-slope i)*(cols t j-cols i j)) +
      (∑ t, x t i*((f t 1-slope i*f t 0)*r t j)) = B i j) ∧
    ∀ i j, (∑ t, U i t*(rows t j-rows i j)*(slope t ^ 2-slope i ^ 2)) +
      (∑ t, x t i*((g t 1-slope i ^ 2*g t 0)*l t j)) = C i j := by
  obtain ⟨x,q,p,controls⟩ := ctrl
  refine ⟨x,fun t => extra (yCtrl long) (q t) (p t),fun t => extra (zCtrl short) (q t) (p t),?_⟩
  intro E B C
  choose K obtainU using fun i => local_weights hk hl i
    (fun j => B i (Fin.castAdd m j)) (fun j => C i (Fin.castAdd m j))
  obtain ⟨f,g,h₀,h₁,h₂⟩ := controls (fun i => denom (slope i) * (K i - E i))
    (fun i j => B i (Fin.natAdd long j)) (fun i j => C i (Fin.natAdd short j))
  let F (i : Fin (short+long+1)) := ∑ t, x t i * q t * (f t 1 - slope i * f t 0)
  let G (i : Fin (short+long+1)) := ∑ t, x t i * q t * (g t 1 - slope i ^ 2 * g t 0)
  choose U corner left right using fun i => obtainU i (F i) (G i)
  refine ⟨U,f,g,?_,?_,?_⟩
  · intro i
    have equation : denom (slope i) * F i + G i = denom (slope i) * (K i - E i) := by
      rw [← h₀ i]
      dsimp only [F,G]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [corner]
    apply mul_left_cancel₀ (denom_ne i)
    rw [mul_sub,mul_add,mul_div_cancel₀ _ (denom_ne i),equation]
    ring
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum (zCtrl short) q p x i (fun t => f t 1 - slope i * f t 0)]
      simp only [cols,Fin.append_left]
      rw [left]
      exact sub_add_cancel _ _
    · simpa only [cols,extra,Fin.append_right,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using h₁ i t
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum (yCtrl long) q p x i (fun t => g t 1 - slope i ^ 2 * g t 0)]
      simp only [rows,Fin.append_left]
      rw [right]
      exact sub_add_cancel _ _
    · simpa only [rows,extra,Fin.append_right,sub_self,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
        using h₂ i t

end
end CriticalTensor.CubicLift

namespace CriticalTensor.CubicLift

open BorderConstruction
open _root_.CriticalTensor.Odd (slope slope_inj slope_add_ne denom denom_ne Controls)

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


namespace CriticalTensor

open BorderConstruction CubicLift
open _root_.CriticalTensor.Odd (slope Controls)

/-- Apply the scalar interpolation controls to two possibly unequal
interior strips. The controls are independent of the two regular lengths. -/
theorem opposite_initial {short long m base : ℕ} (hs : 2 ≤ short) (hlong : 2 ≤ long)
    (ctrl : Controls (short+long+1) m base) :
    RectBorder (short+long+1) (short+m) (long+m) 2 base (short+long+1) := by
  obtain ⟨x,l,r,prepare⟩ := CubicLift.solve hs hlong ctrl
  refine ⟨fun t i => if t=i then 1 else 0, first, last, x,l,r,?_⟩
  intro T
  let D (i : Fin (short+long+1)) := Rectangular.rectResidual (first i) (last i) (T i)
  let E (i : Fin (short+long+1)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (short+long+1)) (j : Fin (long+m)) := D i (.inl 1) (.inr j)
  let C (i : Fin (short+long+1)) (j : Fin (short+m)) := D i (.inr j) (.inl 1)
  obtain ⟨U,f,g,he,hl,hr⟩ := prepare E B C
  let A (i : Fin (short+long+1)) := T i - patch (U i) - strip x l r f g i
  have fill (i : Fin (short+long+1)) : ∃ V : Side (short+m) → ℂ, ∃ W : Side (long+m) → ℂ,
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

end CriticalTensor

namespace CriticalTensor.RectTail

/-- The difference between four times the ambient product and the
interpolation cost times the denominator is a·(2s−1)·(2l−1). -/
theorem opposite_cost {a b gap s l n : ℕ} (hs : 2 ≤ s) (hl : 2 ≤ l)
    (ha : a=s+l+1) (hb : b=s+n) (hc : b+gap=l+n) :
    a*(2*n+1) ≤ 4*rank a b gap := by
  let N := a+b+(b+gap)-2
  have pos : 0 < N := by dsimp [N];omega
  have cap : a*b*(b+gap) ≤ N*rank a b gap := (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have eq : (2*n+1)*N+(2*s-1)*(2*l-1) = 4*b*(b+gap) := by
    obtain ⟨d,sd⟩ : ∃ d, s=d+1 := ⟨s-1,by omega⟩
    obtain ⟨e,le⟩ : ∃ e, l=e+1 := ⟨l-1,by omega⟩
    rw [show N=2*d+2*e+2*n+3 by dsimp [N];omega, hc, hb,
      show 2*s-1=2*d+1 by omega,show 2*l-1=2*e+1 by omega,sd,le]
    ring
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = a*((2*n+1)*N) := by ring
    _ ≤ a*((2*n+1)*N+(2*s-1)*(2*l-1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = 4*(a*b*(b+gap)) := by rw [eq]; ring
    _ ≤ 4*(N*rank a b gap) := Nat.mul_le_mul_left _ cap
    _ = _ := by ring

private theorem add_pairs {a b c n : ℕ} (ha : 2 ≤ a) (h : RectBorder a b c 2 n a) (t : ℕ) :
    RectBorder a (b+2*t) (c+2*t) 2 (n+a*t) a := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    simpa only [Nat.mul_succ,← Nat.add_assoc] using rect_border_step ha ih

/-- Propagate the initial scalar controls to every length of the two tails. -/
theorem opposite_full {s l n r : ℕ} (hs : 2 ≤ s) (hl : 2 ≤ l)
    (cap : (s+l+1)*(2*n+1) ≤ 4*r) :
    RectBorder (s+l+1) (s+n) (l+n) 2 r (s+l+1) := by
  let a := s+l+1
  let m := n%2
  let t := n/2
  have decomp : n=m+2*t := by dsimp [m,t];omega
  have cost : (s+l+1)*(2*m+1) + 4*(a*t) ≤ 4*r := by
    rw [decomp] at cap
    refine le_trans (le_of_eq ?_) cap
    unfold a
    ring
  have enough : a*t ≤ r := by omega
  have bound : a*(2*m+1) ≤ 4*(r-a*t) := by dsimp [a] at *; omega
  have small : Odd.Controls a m (r-a*t) := by
    obtain ⟨k,h|h⟩ : ∃ k, a=2*k ∨ a=2*k+1 := ⟨a/2,by omega⟩
    · rw [h] at bound ⊢
      exact Odd.controls_even (by dsimp [a] at h;omega) (by dsimp [m];omega) bound
    · rw [h] at bound ⊢
      exact Odd.controls (by dsimp [a] at h;omega) (by dsimp [m];omega) bound
  have start := opposite_initial hs hl small
  have extended := add_pairs (by omega) start t
  rw [show s+m+2*t=s+n by omega,show l+m+2*t=l+n by omega] at extended
  have last : r-a*t+(s+l+1)*t=r := Nat.sub_add_cancel enough
  rwa [last] at extended

/-- For an opposite-parity gap the two initial strip lengths are
(a−1−gap)/2 and (a−1+gap)/2. Each must have length at least two. -/
theorem opposite_expected {a b gap : ℕ} (ha : 5 ≤ a) (le : gap ≤ a-5)
    (hb : a ≤ b) (parity : Odd (a-2-gap)) :
    RectBorder a b (b+gap) 2 (rank a b gap) a := by
  obtain ⟨v,hv⟩ := parity
  let s := v+1
  let l := s+gap
  let n := b-s
  have hs : 2 ≤ s := by dsimp [s];omega
  have hl : 2 ≤ l := by dsimp [l];omega
  have eq : a=s+l+1 := by dsimp [s,l];omega
  have e₁ : b=s+n := by dsimp [n];omega
  have e₂ : b+gap=l+n := by dsimp [l];omega
  have bound := opposite_cost hs hl eq e₁ e₂
  have h := opposite_full hs hl (eq ▸ bound : (s+l+1)*(2*n+1) ≤ 4*rank a b gap)
  rwa [← eq,← e₁,← e₂] at h

theorem opposite_grow {a b gap : ℕ} (ha : 5 ≤ a) (le : gap ≤ a-5)
    (hb : a ≤ b) (parity : Odd (a-2-gap)) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rw [show b+2*t+gap=b+gap+2*t by omega]
  exact rect_grow a b (b+gap) 2 _ a t base (opposite_expected ha le hb parity)
    (cross_width_two a (by omega))

/-- Combining the two parity constructions leaves only gap a−3 within
the interval from zero to a−2. -/
theorem near_grow {a b gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2)
    (hb : a ≤ b) (off : gap+3 ≠ a) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rcases Nat.even_or_odd (a-2-gap) with h|h
  · exact matching_grow (by omega) le hb h base t
  · obtain ⟨q,hq⟩ := h
    exact opposite_grow (by omega) (by omega) hb ⟨q,hq⟩ base t

end CriticalTensor.RectTail

/- # Finite reduction for a fixed gap

The arithmetic recurrence works for every gap between zero and a−2.
The geometric step excludes only the gap a−3. The zero correction at
gap a−2 is included.
-/

namespace CriticalTensor.RectTail

def nearThreshold (a gap : ℕ) : ℕ :=
  (a*((a-2)^2-gap^2) - (gap+(a-2))) ⌈/⌉ 2

theorem near_threshold_le_iff {a gap b : ℕ} :
    nearThreshold a gap ≤ b ↔ a*((a-2)^2-gap^2) ≤ 2*b+gap+(a-2) := by
  rw [nearThreshold,ceilDiv_le_iff_le_mul (by decide : 0<2)]
  omega

private theorem quarter_round {n d k r : ℕ} (pos : 0<d) (small : r≤d)
    (id : 4*n=d*k+r) : n ⌈/⌉ d = (k + if r=0 then 3 else 4)/4 := by
  have scale (q : ℕ) : n ≤ d*q ↔ 4*n ≤ d*(4*q) := by
    rw [Nat.mul_left_comm d 4 q]
    omega
  have criterion (q : ℕ) : n ⌈/⌉ d ≤ q ↔ (k + if r=0 then 3 else 4)/4 ≤ q := by
    rw [ceilDiv_le_iff_le_mul pos,scale,id]
    by_cases empty : r=0
    · rw [if_pos empty,empty,Nat.add_zero]
      constructor
      · intro h
        have := Nat.le_of_mul_le_mul_left h pos
        omega
      · intro h
        exact Nat.mul_le_mul_left _ (by omega)
    · rw [if_neg empty]
      constructor
      · intro h
        have := Nat.lt_of_mul_lt_mul_left (show d*k<d*(4*q) by omega)
        omega
      · intro h
        have fit := Nat.mul_le_mul_left d (show k+1≤4*q by omega)
        rw [Nat.mul_succ] at fit
        omega
  exact le_antisymm ((criterion _).mpr le_rfl) ((criterion _).mp le_rfl)

/-- Above the threshold the correction in the dimension count is at most
a quarter. Its sign determines the final rounding adjustment. -/
theorem near_rank_stable {a b gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2)
    (hb : a ≤ b) (high : nearThreshold a gap ≤ b) :
    rank a b gap =
      (a*(2*b+gap-(a-2)) + if a*((a-2)^2-gap^2)=0 then 3 else 4)/4 := by
  let h := a-2
  let s := 2*b+gap
  have den : a+b+(b+gap)-2 = s+h := by dsimp [s,h];omega
  have sub : h ≤ s := by dsimp [s,h];omega
  have sq : gap^2 ≤ h^2 := by
    change gap ≤ h at le
    nlinarith
  unfold rank
  rw [den]
  apply quarter_round (by omega) (near_threshold_le_iff.mp high)
  have hx := congrArg (fun x : ℕ => (s+h)*a*x) (Nat.sub_add_cancel sub)
  have hr := congrArg (fun z : ℕ => a*z) (Nat.sub_add_cancel sq)
  change 4*(a*b*(b+gap))=(s+h)*(a*(s-h))+a*(h^2-gap^2)
  dsimp only [s] at hx ⊢
  nlinarith only [hx,hr]

theorem near_rank_add_two {a b gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2)
    (hb : a ≤ b) (high : nearThreshold a gap ≤ b) :
    rank a (b+2) gap = rank a b gap + a := by
  rw [near_rank_stable ha le (by omega : a ≤ b+2) (by omega),near_rank_stable ha le hb high]
  have step : 2*(b+2)+gap-(a-2) = 2*b+gap-(a-2)+4 := by omega
  rw [step,Nat.mul_add]
  omega

theorem near_origin {a gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2) (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (nearThreshold a gap)+1 ∧ Starts a gap d ∧
      b=d+2*t ∧ rank a b gap=rank a d gap + a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a gap b
    · have bound : b ≤ max a (nearThreshold a gap)+1 := by
        by_contra! big
        rcases start with low|bad
        · omega
        · exact bad (by simpa only [Nat.sub_add_cancel (show 2 ≤ b by omega)]
            using near_rank_add_two ha le (by omega : a ≤ b-2) (by omega))
      exact ⟨b,0,hb,bound,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

theorem near_from_seeds {a gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2) (ne : gap+3 ≠ a)
    (seeds : ∀ d, a ≤ d → d ≤ max a (nearThreshold a gap)+1 → Starts a gap d →
      Spans a d (d+gap) (rank a d gap))
    (b : ℕ) (hb : a ≤ b) : Spans a b (b+gap) (rank a b gap) := by
  obtain ⟨d,t,hd,bound,first,eq,rk⟩ := near_origin ha le b hb
  rw [rk,eq]
  exact near_grow ha le hd ne (seeds d hd bound first) t

theorem near_finite_iff {a gap : ℕ} (ha : 3 ≤ a) (le : gap ≤ a-2) (ne : gap+3 ≠ a) :
    (∀ b, a ≤ b → Spans a b (b+gap) (rank a b gap)) ↔
    ∀ d, a ≤ d → d ≤ max a (nearThreshold a gap)+1 → Starts a gap d →
      Spans a d (d+gap) (rank a d gap) :=
  ⟨fun h d hd _ _ => h d hd,near_from_seeds ha le ne⟩

end CriticalTensor.RectTail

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

/- # Compact scalar controls in dimensions four and five

In dimension four use pairs throughout. In dimension five the corner
uses a triple and a pair. When both strips are present one point handles
the last strip values and the first two corner values simultaneously.
-/

namespace CriticalTensor.Gap

noncomputable section

open scoped Classical

/-- Parameters for the affine function taking values u,v at x,y. -/
private def through (x y u v : ℂ) : Fin 2 → ℂ :=
  let t := (v-u)/(x-y)
  ![t,u+x*t]

/-- Split the quadratic interpolant at z,z+1,z+2 between the two controls. -/
private def triple (z u v w : ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  let t := (w-2*v+u)/2
  let s := v-u-t
  let r := (s-2*z*t)/3
  (![0,r],![r-t,u-z*s+z^2*t-2*r])

theorem four_zero : CompactControls 4 0 2 := by
  refine ⟨![![1,1,0,0],![0,0,1,1]],fun _ => 1,fun _ _ => 0,?_,?_⟩
  · intro t
    fin_cases t <;> simp [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_succ]
  intro E B C
  refine ⟨fun _ _ => 0,![through 1 4 (E 0) (E 1),through 9 16 (E 2) (E 3)],
    ?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two,Odd.slope,through] <;> ring_nf <;> rfl

theorem four_one : CompactControls 4 1 4 := by
  refine ⟨![![1,1,0,0],![0,0,1,1],![1,1,0,0],![0,0,1,1]],
    ![0,0,1,1],![fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0],?_,?_⟩
  · intro t
    fin_cases t <;> simp [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_succ]
  intro E B C
  refine ⟨![through 1 2 (B 0 0) (B 1 0),through 3 4 (B 2 0) (B 3 0),0,0],
    ![through 1 4 (C 0 0) (C 1 0),through 9 16 (C 2 0) (C 3 0),
      through 1 4 (E 0) (E 1),through 9 16 (E 2) (E 3)],?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,through] <;> ring_nf <;> rfl
  · intro i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,through] <;> ring_nf <;> rfl
  · intro i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,through] <;> ring_nf <;> rfl

theorem five_zero : CompactControls 5 0 2 := by
  refine ⟨![![1,1,1,0,0],![0,0,0,1,1]],fun _ => 1,fun _ _ => 0,?_,?_⟩
  · intro t
    fin_cases t <;> simp [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_succ]
  intro E B C
  let h := triple 1 (E 0) (E 1) (E 2)
  refine ⟨![h.1,0],![h.2,through 16 25 (E 3) (E 4)],
    ?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two,Odd.slope,Odd.denom,through,h,triple] <;> ring_nf <;> rfl

set_option maxHeartbeats 800000 in
/-- A point at vertices 0,1,4 interpolates the two corner values and
the prescribed strip values at vertex 4. The remaining discrepancy
at vertex 4 is included in the final quadratic interpolation. -/
theorem five_one : CompactControls 5 1 4 := by
  refine ⟨![![1,1,0,0,0],![0,0,1,1,0],![1,1,0,0,1],![0,0,1,1,1]],
    ![0,0,1,1],![fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 0],?_,?_⟩
  · intro t
    fin_cases t <;> simp [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_succ]
  intro E B C
  let u := (E 0 - 6*B 4 0 - C 4 0)/4
  let v := (E 1 - 12*B 4 0 - C 4 0)/3
  let t := (2*u-v)/5
  let s := (u-6*t)/6
  let h := triple 3 (E 2) (E 3) (E 4 - 42*B 4 0 - C 4 0)
  refine ⟨![through 1 2 (B 0 0-B 4 0-4*s) (B 1 0-B 4 0-3*s),
    through 3 4 (B 2 0) (B 3 0),![s,B 4 0+5*s],h.1],
    ![through 1 4 (C 0 0-C 4 0-24*t) (C 1 0-C 4 0-21*t),
    through 9 16 (C 2 0) (C 3 0),![t,C 4 0+25*t],h.2],?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,Odd.denom,h,triple,s,t,u,v] <;> ring_nf <;> rfl
  · intro i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,through] <;> ring_nf <;> rfl
  · intro i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,Odd.slope,through] <;> ring_nf <;> rfl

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

Choose each base vector on the long strip by interpolation restricted
to its own support. There are at most a−2 active vertices, so this
recovers the cubic correction used by the other opposite-parity gaps.
Transposing back gives the rectangular border. From dimension five the
construction works at the count ceiling a(2b−1)/4. Dimension four uses
the rank ceiling 2b.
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

theorem four_capacity {b : ℕ} (hb : 1 ≤ b) : 2*b ≤ RectTail.rank 4 b 1 := by
  by_contra! low
  have pos : 0 < 4+b+(b+1)-2 := by omega
  have cap := (ceilDiv_le_iff_le_mul pos).mp
    (show 4*b*(b+1) ⌈/⌉ (4+b+(b+1)-2) ≤ 2*b-1 from Nat.le_sub_one_of_lt low)
  have bound : (4+b+(b+1)-2)*(2*b-1) + 3 = 4*b*(b+1) := by
    obtain ⟨x,hx⟩ : ∃ x, b=x+1 := ⟨b-1,by omega⟩
    rw [show 4+b+(b+1)-2=2*x+5 by omega,show 2*b-1=2*x+1 by omega,hx]
    ring
  omega

end CriticalTensor.Gap

namespace CriticalTensor.Gap

/-- Two starting widths suffice, with exact sample cost from five
dimensions onwards. At dimension five, at most three vertices use
any one base point. -/
theorem initial {a m r : ℕ} (ha : 5 ≤ a) (hm : m ≤ 1) (hr : a*(2*m+1) ≤ 4*r) :
    RectBorder a (1+m) (a-2+m) 2 r a := by
  by_cases h : a=5
  · subst a
    obtain rfl|rfl : m=0 ∨ m=1 := by omega
    · exact rect_border_mono (by omega : 2 ≤ r) (from_controls (n:=3) (by decide) five_zero)
    · exact rect_border_mono (by omega : 4 ≤ r) (from_controls (n:=3) (by decide) five_one)
  · exact border (by omega) hm hr

/-- A width-two border at the dimension bound for the gap c=b+a−3.
No divisibility assumptions on either side or on the budget are needed. -/
theorem sharp {a b r : ℕ} (ha : 5 ≤ a) (hb : 1 ≤ b) (hr : a*(2*b-1) ≤ 4*r) :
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
  have seed := initial (m:=m) ha (by dsimp [m];omega) room
  have result := extend (by omega) seed t
  rw [← split, show a-2+m+2*t=b+(a-3) by omega, Nat.sub_add_cancel enough] at result
  exact result

/-- When a=4, the small paired designs use two base points per column
of the shorter interior. This is covered by the critical rank ceiling. -/
theorem four {b r : ℕ} (hb : 1 ≤ b) (hr : 2*b ≤ r) : RectBorder 4 b (b+1) 2 r 4 := by
  obtain ⟨t,eq|eq⟩ : ∃ t, b=1+2*t ∨ b=2+2*t := ⟨(b-1)/2,by omega⟩
  · have start := from_controls (n:=2) (by decide) four_zero
    have step : RectBorder 4 (1+2*t) (2+2*t) 2 (2+4*t) 4 := extend (by decide) start t
    rw [← eq,show 2+2*t=b+1 by omega] at step
    exact rect_border_mono (by omega) step
  · have start := from_controls (n:=2) (by decide) four_one
    have step : RectBorder 4 (2+2*t) (3+2*t) 2 (4+4*t) 4 := extend (by decide) start t
    rw [← eq,show 3+2*t=b+1 by omega] at step
    exact rect_border_mono (by omega) step

theorem expected_all {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) :
    RectBorder a b (b+(a-3)) 2 (RectTail.rank a b (a-3)) a := by
  by_cases eq : a=4
  · subst a
    exact four hb (four_capacity hb)
  · exact sharp (by omega) hb (capacity ha hb)

theorem expected {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    RectBorder a b (b+(a-3)) 2 (RectTail.rank a b (a-3)) a :=
  expected_all ha (by omega)

/-- A seed tangent span propagates by adding two to each long dimension. -/
theorem grow {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b)
    (base : Spans a b (b+(a-3)) (RectTail.rank a b (a-3))) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+(a-3)) (RectTail.rank a b (a-3) + a*t) := by
  rw [show b+2*t+(a-3)=b+(a-3)+2*t by omega]
  exact rect_grow a b (b+(a-3)) 2 _ a t base (expected ha hb) (cross_width_two a (by omega))

end CriticalTensor.Gap

namespace CriticalTensor.RectTail

/-- Combine the terminal gap with the other two parity constructions. -/
theorem full_grow {a b gap : ℕ} (ha : 4 ≤ a) (le : gap ≤ a-2) (hb : a ≤ b)
    (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  by_cases eq : gap+3=a
  · rw [show gap = a-3 by omega] at base ⊢
    exact Gap.grow ha hb base t
  · exact near_grow (by omega) le hb eq base t

end CriticalTensor.RectTail

/- # The rank increments at gap a−3

Set H=2a−5 and D=2b+H. Four times the volume equals
D·a(2b−1)+aH. The integer part of (aH−1)/D therefore controls all
deviations from linear growth. It decreases by at most one when
the middle width increases by two.
-/

namespace CriticalTensor.RectTail

def gapQ (a b : ℕ) : ℕ := (a*(2*a-5)-1)/(2*b+(2*a-5))

private theorem gapQ_spec {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b * (2*b+(2*a-5)) < a*(2*a-5) ∧
      a*(2*a-5) ≤ (gapQ a b+1)*(2*b+(2*a-5)) := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  have den : 0 < 2*b+(2*a-5) := by omega
  have id := Nat.div_add_mod' (a*(2*a-5)-1) (2*b+(2*a-5))
  have rem := Nat.mod_lt (a*(2*a-5)-1) den
  unfold gapQ
  rw [Nat.add_mul,one_mul]
  omega

/-- Exact integer formula, including every width below the stable range. -/
theorem gap_rank {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a b (a-3) = (a*(2*b-1)+gapQ a b)/4+1 := by
  let D := 2*b+(2*a-5)
  let K := a*(2*b-1)
  let N := a*b*(b+(a-3))
  let u := K+gapQ a b
  have dp : 0<D := by dsimp [D];omega
  have id : 4*N=D*K+a*(2*a-5) := by
    have h₁ := congrArg (fun z : ℕ => 4*a*b*z) (Nat.sub_add_cancel (by omega : 3≤a))
    have h₂ := congrArg (fun z : ℕ => 2*a*b*z) (Nat.sub_add_cancel (by omega : 5≤2*a))
    have h₃ := congrArg (fun z : ℕ => D*a*z) (Nat.sub_add_cancel (by omega : 1≤2*b))
    dsimp only [N,D,K] at h₃ ⊢
    nlinarith only [h₁,h₂,h₃]
  obtain ⟨lo,hi⟩ := gapQ_spec ha hb
  change gapQ a b*D < a*(2*a-5) at lo
  change a*(2*a-5) ≤ (gapQ a b+1)*D at hi
  have left : D*u<4*N := by dsimp only [u];nlinarith only [id,lo]
  have right : 4*N≤D*(u+1) := by dsimp only [u];nlinarith only [id,hi]
  unfold rank
  rw [show a+b+(b+(a-3))-2=D by dsimp [D];omega]
  change N ⌈/⌉ D = u/4+1
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    nlinarith only [right,Nat.mul_le_mul_left D (show u+1≤4*(u/4+1) by omega)]
  · by_contra! bad
    have no := (ceilDiv_le_iff_le_mul dp).mp (show N ⌈/⌉ D ≤ u/4 by omega)
    nlinarith only [no,left,Nat.mul_le_mul_left D (show 4*(u/4)≤u by omega)]

theorem gapQ_initial {a : ℕ} (ha : 4 ≤ a) : gapQ a a = (a-2)/2 := by
  let t := (a-2)/2
  let h := 2*a-5
  have hEq : h+5=2*a := by dsimp [h];omega
  have den : 0<2*a+h := by omega
  have lo := Nat.mul_le_mul_right (2*a+h) (show 2*t+2≤a by dsimp [t];omega)
  have hi := Nat.mul_le_mul_right (2*a+h) (show a≤2*t+3 by dsimp [t];omega)
  have eq := congrArg (a*·) hEq
  have l : t*(2*a+h)<a*h := by nlinarith only [lo,eq,hEq,ha]
  have u : a*h≤(t+1)*(2*a+h) := by nlinarith only [hi,eq,hEq,ha]
  change (a*h-1)/(2*a+h)=t
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul den).mpr (show a*h-1<(t+1)*(2*a+h) by omega)
    omega
  · exact (Nat.le_div_iff_mul_le den).mpr (by omega)

theorem gapQ_bound {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b ≤ (a-2)/2 := by
  rw [← gapQ_initial ha]
  exact Nat.div_le_div_left (by omega : 2*a+(2*a-5) ≤ 2*b+(2*a-5)) (by omega)

theorem gapQ_step {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a (b+2) ≤ gapQ a b ∧ gapQ a b ≤ gapQ a (b+2)+1 := by
  refine ⟨Nat.div_le_div_left (by omega : 2*b+(2*a-5) ≤ 2*(b+2)+(2*a-5)) (by omega),?_⟩
  by_contra! bad
  let D := 2*b+(2*a-5)
  have lo := (gapQ_spec ha hb).1
  have hi := (gapQ_spec ha (show a≤b+2 by omega)).2
  have bound := gapQ_bound ha (show a≤b+2 by omega)
  have big := Nat.mul_le_mul_right D bad
  change gapQ a b*D < a*(2*a-5) at lo
  rw [show 2*(b+2)+(2*a-5)=D+4 by dsimp [D];omega,Nat.mul_add] at hi
  change (gapQ a (b+2)+1+1)*D ≤ gapQ a b*D at big
  rw [Nat.succ_mul] at big
  have lower : 2*a≤D := by dsimp [D];omega
  omega

/-- The increment is a−1 precisely when the quotient decreases at
a multiple of four. In every other step it equals a. -/
theorem gap_increment {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a (b+2) (a-3) = rank a b (a-3)+a -
      (if gapQ a (b+2)<gapQ a b ∧ (a*(2*b-1)+gapQ a b)%4=0 then 1 else 0) := by
  rw [gap_rank ha (by omega : a≤b+2),gap_rank ha hb,
    show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
  obtain ⟨lo,hi⟩ := gapQ_step ha hb
  split <;> omega

/-- The least width where the quotient falls below t. -/
def gapCut (a t : ℕ) : ℕ := ((a-t)*(2*a-5)) ⌈/⌉ (2*t)

theorem gapCut_le_iff {a b t : ℕ} (ha : 4 ≤ a) (ht : 0<t) :
    gapCut a t ≤ b ↔ gapQ a b < t := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  rw [gapCut,ceilDiv_le_iff_le_mul (by omega : 0<2*t),gapQ,
    Nat.div_lt_iff_lt_mul (by omega : 0<2*b+(2*a-5)),Nat.sub_mul,Nat.mul_add t,
    show t*(2*b)=2*t*b by ring]
  omega

private theorem gap_crossing {a b t : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (ht : 0<t) :
    (b+2=gapCut a t ∨ b+2=gapCut a t+1) ↔
    t=gapQ a b ∧ gapQ a (b+2)<gapQ a b := by
  have prev := gapCut_le_iff (b:=b) ha ht
  have curr := gapCut_le_iff (b:=b+2) ha ht
  have step := gapQ_step ha hb
  omega

/-- All starts arise from two initial widths and the level crossings.
At each positive level test just the first crossing width and its successor. -/
theorem gap_starts_iff {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) :
    Starts a (a-3) d ↔ d<a+2 ∨
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ (a-2)/2 ∧
        (d=gapCut a t ∨ d=gapCut a t+1) ∧ (a*(2*d-1)+t)%4=0 := by
  by_cases low : d<a+2
  · exact iff_of_true (Or.inl low) (Or.inl low)
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, d=b+2 := ⟨d-2,by omega⟩
  have hb : a≤b := by omega
  have step := gap_increment ha hb
  have div : ∀ t, (a*(2*(b+2)-1)+t)%4=(a*(2*b-1)+t)%4 := by
    intro t
    rw [show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
    omega
  rw [Starts,or_iff_right low,or_iff_right low,Nat.add_sub_cancel]
  constructor
  · intro bad
    split at step
    · rename_i hit
      exact ⟨gapQ a b,by omega,gapQ_bound ha hb,
        (gap_crossing ha hb (by omega)).mpr ⟨rfl,hit.1⟩,by rw [div];exact hit.2⟩
    · exact (bad step).elim
  · rintro ⟨t,pos,_,cross,mod⟩
    obtain ⟨rfl,drop⟩ := (gap_crossing ha hb pos).mp cross
    rw [div] at mod
    rw [if_pos ⟨drop,mod⟩] at step
    omega

/-- The smallest positive residue level that can trigger a start. -/
def gapLevel (a : ℕ) : ℕ := if a%2=1 then 1 else if a%4=2 then 2 else 4

def gapThreshold (a : ℕ) : ℕ := gapCut a (gapLevel a)

theorem gapLevel_pos (a : ℕ) : 0<gapLevel a := by
  unfold gapLevel
  split_ifs <;> omega

private theorem even_residue {a d t : ℕ} (ea : a%2=0) (hd : 1 ≤ d) :
    (a*(2*d-1)+t)%4=0 ↔ t%4=a%4 := by
  have step := congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ 2*d))
  have even := congrArg (·*d) (show a=2*(a/2) by omega)
  have eq : a*(2*d-1)+a=4*(a/2*d) := by nlinarith only [step,even]
  omega

theorem gapLevel_le {a d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hit : (a*(2*d-1)+t)%4=0) : gapLevel a ≤ t := by
  unfold gapLevel
  split
  · exact ht
  · have := (even_residue (by omega : a%2=0) hd).mp hit
    split <;> omega

/-- The threshold uses level 1 for odd a, level 2 when a is twice
an odd number, and level 4 when a is divisible by four. -/
theorem gap_start_bound {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (first : Starts a (a-3) d) :
    d ≤ max a (gapThreshold a)+1 := by
  rcases (gap_starts_iff ha hd).mp first with early|⟨t,ht,_,cross,hit⟩
  · omega
  have least := gapLevel_le (by omega : 1 ≤ d) ht hit
  have lim : gapQ a (gapThreshold a) < gapLevel a :=
    (gapCut_le_iff ha (gapLevel_pos a)).mp le_rfl
  have cut : gapCut a t ≤ gapThreshold a := (gapCut_le_iff ha ht).mpr (lim.trans_le least)
  omega

theorem gap_rank_add_two {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (high : gapThreshold a ≤ b) :
    rank a (b+2) (a-3)=rank a b (a-3)+a := by
  by_contra bad
  have start : Starts a (a-3) (b+2) := Or.inr (by simpa using bad)
  have := gap_start_bound ha (by omega : a≤b+2) start
  omega

/-- Only the starts are needed to propagate any given width. -/
theorem gap_origin {a : ℕ} (ha : 4 ≤ a) (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (gapThreshold a)+1 ∧ Starts a (a-3) d ∧
      b=d+2*t ∧ rank a b (a-3)=rank a d (a-3)+a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a (a-3) b
    · exact ⟨b,0,hb,gap_start_bound ha hb start,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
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

theorem all_gaps_from_seeds {a g : ℕ} (ha : 4 ≤ a) (le : g ≤ a-2)
    (seeds : ∀ d, a ≤ d → d ≤ max a (nearThreshold a g)+1 → Starts a g d →
      Spans a d (d+g) (rank a d g))
    (b : ℕ) (ab : a ≤ b) : Spans a b (b+g) (rank a b g) := by
  obtain ⟨d,t,hd,high,first,eq,count⟩ := near_origin (by omega) le b ab
  rw [count,eq]
  exact full_grow ha le hd (seeds d hd high first) t

theorem all_gaps_iff {a g : ℕ} (ha : 4 ≤ a) (le : g ≤ a-2) :
    (∀ b, a ≤ b → Spans a b (b+g) (rank a b g)) ↔
    ∀ d, a ≤ d → d ≤ max a (nearThreshold a g)+1 → Starts a g d →
      Spans a d (d+g) (rank a d g) :=
  ⟨fun h d hd _ _ => h d hd,all_gaps_from_seeds ha le⟩

def Test (a d : ℕ) : Prop :=
  a ≤ d ∧ d ≤ max a (gapThreshold a)+1 ∧ Starts a (a-3) d ∧
  (6 ≤ a → rank a d (a-3) ≠ rank a (d-2) (a-3)+a) ∧
  ¬ (d+(a-3)) ∣ rank a d (a-3)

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
    (Gap.expected_all (by omega) (by dsimp [b];omega)) (cross_width_two _ (by omega))
  rw [step]
  rw [show b+2*1=d by dsimp [b];omega,
      show b+(a-3)+2*1=d+(a-3) by dsimp [b];omega,Nat.mul_one] at grow
  exact grow

/-- Complete exceptional-gap propagation, including the turn across
the diagonal to an earlier value of the first dimension. -/
theorem gap_from_tests {a : ℕ} (ha : 4 ≤ a)
    (tests : ∀ u d, 4 ≤ u → u ≤ a → Test u d → Spans u d (d+(u-3)) (rank u d (u-3)))
    (b : ℕ) (ab : a ≤ b) : Spans a b (b+(a-3)) (rank a b (a-3)) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    obtain ⟨d,t,hd,high,first,eq,count⟩ := gap_origin ha b ab
    rw [count,eq]
    apply Gap.grow ha hd _ t
    by_cases multiple : (d+(a-3)) ∣ rank a d (a-3)
    · exact gap_multiple ha hd multiple
    by_cases need : 6 ≤ a → rank a d (a-3) ≠ rank a (d-2) (a-3)+a
    · exact tests a d ha le_rfl ⟨hd,high,first,need,multiple⟩
    push Not at need
    have early := first.resolve_right (not_not.mpr need.2)
    apply gap_swap_step need.1 hd early need.2
    apply ih (d-2) (by omega) (by omega) _ a (by omega)
    exact fun u j hu le => tests u j hu (by omega)

theorem gap_induction_iff {n : ℕ} :
    (∀ a b, 4 ≤ a → a ≤ n → a ≤ b → Spans a b (b+(a-3)) (rank a b (a-3))) ↔
    (∀ a b, 4 ≤ a → a ≤ n → Test a b → Spans a b (b+(a-3)) (rank a b (a-3))) := by
  constructor
  · exact fun h a b ha hi t => h a b ha hi t.1
  · intro h a b ha hi ab
    exact gap_from_tests ha (fun u d hu le => h u d hu (le.trans hi)) b ab

end CriticalTensor.RectTail

open CriticalTensor CriticalTensor.RectTail

namespace CriticalTensor.GapSplits

open RectTail

def Surplus (a b c r : ℕ) := r*(a+b+c-2)-a*b*c

theorem half_bound {a b c r : ℕ} (ha : 4≤a) (ab : a≤b) (side : c=a+b-3)
    (price : a*b*c ⌈/⌉ (a+b+c-2)=r) : 2*r≤a*b ∧ a≤r := by
  let N:=a+b+c-2
  have den : N=2*c+1 := by dsimp only [N];omega
  have pos : 0<N := by omega
  change a*b*c ⌈/⌉ N=r at price
  have large := Nat.mul_le_mul_right b ha
  have np : N≤a*b := by omega
  have cost := (ceilDiv_le_iff_le_mul pos).mp price.le
  have paid : a≤r := by
    have width : N≤b*c := by have := Nat.mul_le_mul_right c (show 4≤b by omega);omega
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [cost,Nat.mul_le_mul_left a width]
  refine ⟨?_,paid⟩
  by_contra! contrary
  have more := Nat.mul_le_mul_left N (show a*b≤2*(r-1)+1 by omega)
  have eq := congrArg (a*b*·) den
  have cover : a*b*c≤N*(r-1) := by nlinarith only [more,np,eq]
  have contradiction := (ceilDiv_le_iff_le_mul pos).mpr cover
  omega

/-- The two-step increment is not maximal exactly when the surplus
falls below a−2d, where d measures the distance from half rank.
The formula applies even to the first two widths of the rectangle. -/
theorem drop {a b : ℕ} (ha : 4≤a) (wide : a≤b) :
    let c:=b+(a-3)
    let r:=rank a b (a-3)
    let d:=a*b-2*r
    let L:=Surplus a b c r
    r=c*d+L ∧ (r≠rank a (b-2) (a-3)+a ↔ L+2*d<a) := by
  intro c r d L
  let N:=a+b+c-2
  let M:=a+(b-2)+(b-2+(a-3))-2
  let V:=a*(b-2)*(b-2+(a-3))
  let old:=rank a (b-2) (a-3)
  have side : c=a+b-3 := by dsimp only [c];omega
  have den : N=2*c+1 := by dsimp only [N];omega
  have rate : M+4=N := by dsimp only [N,M];omega
  have pos : 0<M := by omega
  have count : a*b*c ⌈/⌉ N=r := rfl
  have enough := (ceilDiv_le_iff_le_mul (by omega : 0<N)).mp count.le
  rw [Nat.mul_comm N r] at enough
  have funds : r*N=a*b*c+L := (Nat.add_sub_of_le enough).symm
  obtain ⟨half,paid⟩ := half_bound ha (by omega) side count
  have twice : d+2*r=a*b := Nat.sub_add_cancel half
  have balance : r=c*d+L := by nlinarith only [funds,congrArg (r*·) den,congrArg (·*c) twice]
  have bridge : V+a*M+a*(2*b-1)=a*b*c := by
    have cols : b-2+(a-3)+2=c := by omega
    have R := Nat.sub_add_cancel (by omega : 2≤b)
    have T := Nat.sub_add_cancel (by omega : 1≤2*b)
    have index : M+2=a+(b-2)+(b-2+(a-3)) := by dsimp only [M];omega
    dsimp only [V]
    nlinarith only [congrArg (a*(b-2)*·) cols,congrArg (a*c*·) R,
      congrArg (a*·) index,congrArg (a*·) side,congrArg (a*·) cols,congrArg (a*·) R,
      congrArg (a*·) T,congrArg (a*·) (show c+3=a+b by omega)]
  have cut : (old+a≤r) ↔ a≤L+2*d := by
    rw [show old+a≤r ↔ old≤r-a by omega]
    change (V ⌈/⌉ M ≤ r-a) ↔ _
    rw [ceilDiv_le_iff_le_mul pos]
    have prior := congrArg (M*·) (Nat.sub_add_cancel paid)
    have delta := congrArg (r*·) rate
    have scalar := congrArg (a*·) (Nat.sub_add_cancel (by omega : 1≤2*b))
    constructor <;> intro h <;> nlinarith only [h,prior,delta,scalar,bridge,twice,funds]
  have monotone : r≤old+a := by
    have left := (ceilDiv_le_iff_le_mul pos).mp (le_refl (V ⌈/⌉ M))
    change V≤M*old at left
    have base := CriticalTensor.Gap.capacity ha (by omega : 1≤b-2)
    change a*(2*(b-2)-1)≤4*old at base
    have scalar := congrArg (a*·) (show 2*(b-2)-1+4=2*b-1 by omega)
    rw [← count]
    apply (ceilDiv_le_iff_le_mul (by omega : 0<N)).mpr
    nlinarith only [base,left,bridge,scalar,congrArg (old*·) rate,congrArg (a*·) rate]
  refine ⟨balance,?_⟩
  change (r≠old+a) ↔ _
  omega

private theorem area_iff {a b c d x y e : ℕ} (side : c+3=a+b)
    (first : a=2*d+x) (second : b=2*d+y) :
    a*b=2*(c*d+e)+d ↔ x*y+5*d=4*d*d+2*e := by
  subst a b
  constructor <;> intro h <;> nlinarith only [h,congrArg (2*d*·) side]

/-- From a restart surviving the divisibility test, recover its unique
deficit, its shifted dimensions and its positive surplus. -/
theorem coordinates {a b : ℕ} (ha : 6≤a) (check : Test a b) :
    let c:=b+(a-3)
    let r:=rank a b (a-3)
    let d:=a*b-2*r
    let x:=a-2*d
    let y:=b-2*d
    let e:=Surplus a b c r
    a=2*d+x ∧ b=2*d+y ∧ x≤y ∧ 0<e ∧ e<x ∧ x*y+5*d=4*d*d+2*e ∧
    r=c*d+e ∧ r%c=e := by
  intro c r d x y e
  obtain ⟨ab,_,_,changeRank,nondiv⟩ := check
  have raw := drop (by omega : 4≤a) ab
  have balance : r=c*d+e := raw.1
  have low : e+2*d<a := raw.2.mp (changeRank ha)
  have pos : 0<e := by
    by_contra! neg
    exact nondiv ⟨d,by change r=c*d;omega⟩
  have xeq : a=2*d+x := by dsimp only [x];omega
  have yeq : b=2*d+y := by dsimp only [y];omega
  have bound : 2*r≤a*b := (half_bound (by omega : 4≤a) ab (by dsimp only [c];omega : c=a+b-3) rfl).1
  have mass : a*b=2*(c*d+e)+d := by rw [←balance];dsimp only [d];omega
  have side : c+3=a+b := by dsimp only [c];omega
  have eq := (area_iff side xeq yeq).mp mass
  have rem : r%c=e := by rw [balance,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : e<c)]
  exact ⟨xeq,yeq,by omega,pos,by omega,eq,balance,rem⟩

/-- Conversely a point on the shifted product equation realizes the
claimed dimension-count rank and passes every remaining-test filter. -/
theorem realize {a b d x y e : ℕ} (ha : 6≤a)
    (first : a=2*d+x) (second : b=2*d+y)
    (order : x≤y) (pos : 0<e) (small : e<x) (product : x*y+5*d=4*d*d+2*e) :
    let c:=b+(a-3)
    let r:=c*d+e
    rank a b (a-3)=r ∧ Test a b ∧ Surplus a b c r=e ∧ a*b-2*r=d := by
  intro c r
  have side : c+3=a+b := by dsimp only [c];omega
  have ab : a≤b := by omega
  have area : a*b=2*r+d := (area_iff side first second).mpr product
  have den : a+b+c-2=2*c+1 := by omega
  have paid : r*(a+b+c-2)=a*b*c+e := by
    rw [den,area]
    dsimp only [r];ring
  have count : a*b*c ⌈/⌉ (a+b+c-2)=r := by
    have dp : 0<a+b+c-2 := by omega
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul dp).mpr (by rw [Nat.mul_comm _ r];omega)
    · by_contra! bad
      have lower := (ceilDiv_le_iff_le_mul dp).mp
        (show a*b*c ⌈/⌉ (a+b+c-2)≤r-1 by omega)
      have grow := congrArg ((a+b+c-2)*·) (Nat.sub_add_cancel (show 1≤r by dsimp only [r];omega))
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ r] at grow
      omega
  have price : rank a b (a-3)=r := count
  have slack : Surplus a b c r=e := by unfold Surplus;omega
  have diff : a*b-2*r=d := by omega
  have inc := (drop (by omega : 4≤a) ab).2
  have changed : rank a b (a-3) ≠ rank a (b-2) (a-3)+a := by
    apply inc.mpr
    rw [price,diff]
    change Surplus a b c r+2*d<a
    rw [slack];omega
  have start : Starts a (a-3) b := Or.inr changed
  have notDiv : ¬c∣r := by
    have rem : r%c=e := by
      dsimp only [r]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : e<c)]
    intro divides
    rw [Nat.mod_eq_zero_of_dvd divides] at rem
    omega
  exact ⟨price,⟨ab,gap_start_bound (by omega) ab start,start,fun _ => changed,
    by rw [price];exact notDiv⟩,slack,diff⟩

theorem next_widths {d x y e : ℕ} (order : x≤y) (pos : 0<e) (small : e<x)
    (product : x*y+5*d=4*d*d+2*e) :
    let v:=4*d*d-5*d
    2≤d ∧ x≤2*d ∧ v<x*y ∧ x*y<v+2*x ∧
      (y=v/x+1 ∨ y=v/x+2) := by
  intro v
  have xp : 0<x := by omega
  have big := Nat.mul_le_mul_left x order
  have scale := Nat.mul_le_mul_left x (by omega : 2≤x)
  have dp : 2≤d := by
    by_contra! low
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> omega
  have high : 5*d≤4*d*d := Nat.mul_le_mul_right d (by omega)
  have wide : x≤2*d := by
    by_contra! beyond
    nlinarith only [big,product,small,beyond,dp]
  have eq : v+5*d=4*d*d := Nat.sub_add_cancel high
  have div : v<x*y := by omega
  have miss : x*y<v+2*x := by omega
  have under : v/x<y := (Nat.div_lt_iff_lt_mul xp).mpr (by rwa [Nat.mul_comm])
  have rem := Nat.mod_lt v xp
  have bound : y≤v/x+2 := by
    by_contra! tooLarge
    have cost := Nat.mul_le_mul_left x (show v/x+3≤y by omega)
    rw [Nat.mul_add] at cost
    have line := Nat.div_add_mod v x
    omega
  exact ⟨dp,wide,div,miss,by omega⟩

end CriticalTensor.GapSplits

namespace FriedlandGap

open CriticalTensor CriticalTensor.RectTail CriticalTensor.GapSplits

def deficit (a b : ℕ) := a*b-2*rank a b (a-3)

def Complete (d : ℕ) : Prop :=
  ∀ a b : ℕ, 4 ≤ a → a ≤ b → deficit a b = d →
    Spans a b (b+(a-3)) (rank a b (a-3))

def Shifted (d : ℕ) : Prop :=
  ∀ x y e : ℕ, 2 ≤ x → x ≤ 2*d → x ≤ y →
    let v := 4*d*d-5*d
    (y=v/x+1 ∨ y=v/x+2) → 0<e → e<x → x*y+5*d=4*d*d+2*e →
    let a := 2*d+x
    let b := 2*d+y
    let c := b+(a-3)
    Spans a b c (c*d+e)

theorem fixed_level_iff {d : ℕ} (hd : 3 ≤ d) : Complete d ↔ Shifted d := by
  constructor
  · intro all x y e left _ order _ _ pos small product a b c
    obtain ⟨price,_,_,which⟩ := realize (a:=a) (b:=b) (by dsimp only [a];omega)
      rfl rfl order pos small product
    rw [←price]
    apply all a b (by omega) (by omega)
    rw [deficit,price]
    exact which
  intro tests a b ha ab level
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have high : 6 ≤ a := by
      have cap := Gap.capacity ha (by omega : 1≤b)
      rw [Nat.mul_sub,Nat.mul_one,show a*(2*b)=2*(a*b) by ring] at cap
      unfold deficit at level
      omega
    obtain ⟨w,j,aw,bound,start,eq,price⟩ := gap_origin ha b ab
    have whereAt : deficit a w = d := by
      rw [←level,deficit,deficit,price,eq,Nat.mul_add,Nat.mul_add,
        show a*(2*j)=2*(a*j) by ring]
      omega
    rw [price,eq]
    apply Gap.grow ha aw _ j
    by_cases multiple : w+(a-3) ∣ rank a w (a-3)
    · exact gap_multiple ha aw multiple
    by_cases step : rank a w (a-3)=rank a (w-2) (a-3)+a
    · have early := start.resolve_right (not_not.mpr step)
      apply gap_swap_step (by omega) aw early step
      apply ih (w-2) (by omega) a (by omega) (by omega)
      have same : rank (w-2) a (w-2-3)=rank a (w-2) (a-3) := by
        unfold rank
        rw [Nat.mul_comm (w-2) a,Nat.add_comm (w-2) a,show a+(w-2-3)=w-2+(a-3) by omega]
      rw [←whereAt,deficit,deficit,same,step,Nat.mul_comm (w-2) a,Nat.mul_sub]
      omega
    have check : Test a w := ⟨aw,bound,start,fun _ => step,multiple⟩
    obtain ⟨first,second,order,pos,small,product,rk,_⟩ :=
      coordinates (by omega : 6 ≤ a) check
    unfold deficit at whereAt
    rw [whereAt] at first second order small product rk
    obtain ⟨_,upper,_,_,widths⟩ := next_widths order pos small product
    have hit := tests _ _ _ (by omega) upper order widths pos small product
    dsimp only at hit
    rw [←first,←second,←rk] at hit
    exact hit

end FriedlandGap

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d hd
  exact (FriedlandGap.fixed_level_iff hd).mpr
