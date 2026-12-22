import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R2

/- Even gaps in the rectangular rank problem. The proof combines
finite augmented tangent certificates with width-two growth.
The growth argument adapts Matt Dorman’s earlier rectangular proof.
The underlying augmented induction follows Abo, Ottaviani and Peterson,
Theorem 3.5, arXiv math/0607191. -/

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

def formalCases : List (ℕ × ℕ × ℕ × ℕ) := [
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
  (10,6,29,141), (10,8,10,50), (10,8,11,55)
]

theorem formal_mem {a gap d : ℕ} (ha : 4≤a) (hi : a≤10) (ea : Even a)
    (pos : 2≤gap) (eg : Even gap) (le : gap≤a-2)
    (hd : a≤d) (high : d≤ max a (threshold a gap)+1) (start : Starts a gap d) :
    (a,gap,d,rank a d gap) ∈ formalCases := by
  have cover : ∀ i ∈ List.range 11, 4 ≤ i → i%2=0 →
      ∀ j ∈ List.range (i-1), 2 ≤ j → j%2=0 →
      ∀ k ∈ List.range (max i (threshold i j)+2), i ≤ k → Starts i j k →
        (i,j,k,rank i k j) ∈ formalCases := by decide +kernel
  exact cover a (List.mem_range.mpr (by omega)) ha (Nat.even_iff.mp ea)
    gap (List.mem_range.mpr (by omega)) pos (Nat.even_iff.mp eg)
    d (List.mem_range.mpr (by omega)) hd start

end CriticalTensor.RectTail

/- # Rectangular width-two growth for even gaps

For a = 2k and gap = 2g, use k−1+g columns on the longer strip and
k−1−g rows on the shorter one. The lengths left over are then equal.
The same paired base points interpolate both strips with independent
coefficients. Two spare regular indices prescribe the exterior corner.
The dimension count covers the cost exactly at the boundary gap a−2.
-/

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

/-- A single pairing of point indices works for either strip length.
The offset records how many coordinates are supplied by the regular points. -/
theorem base_pairs {k n b : ℕ} (hk : 2 ≤ k) (hr : k*n ≤ b) :
    ∃ x : Fin b → Fin (2*k) → ℂ, ∀ d p : ℕ, d ≤ p+n →
    ∃ y : Fin b → Fin d → ℂ,
    ∀ T : Fin (2*k) → Fin d → ℂ, ∃ v : Fin b → Fin 2 → ℂ,
    ∀ i j, (∑ t, x t i * ((v t 1 - weight i * v t 0)*y t j)) =
      if j.val < p then 0 else T i j := by
  have kp : 0 < k := by omega
  let lo (t : Fin b) : Fin (2*k) := ⟨t.val%k,by have := Nat.mod_lt t.val kp; omega⟩
  let hi (t : Fin b) : Fin (2*k) := ⟨t.val%k+k,by have := Nat.mod_lt t.val kp; omega⟩
  let x (t : Fin b) (i : Fin (2*k)) : ℂ := if i.val%k=t.val%k then 1 else 0
  refine ⟨x,?_⟩
  intro d offset hd
  let y (t : Fin b) (j : Fin d) : ℂ := if j.val=offset+t.val/k then 1 else 0
  refine ⟨y,?_⟩
  intro T
  let val (t : Fin b) (i : Fin (2*k)) : ℂ :=
    if h : offset+t.val/k<d then T i ⟨offset+t.val/k,h⟩ else 0
  have distinct (t : Fin b) : weight (lo t) ≠ weight (hi t) := by
    intro h
    have eq := congrArg Fin.val (weight_injective h)
    dsimp [lo,hi] at eq
    omega
  choose v v₀ v₁ using fun t => interpolate (distinct t) (val t (lo t)) (val t (hi t))
  refine ⟨v,?_⟩
  intro i j
  by_cases cj : j.val < offset
  · rw [if_pos cj]
    apply Finset.sum_eq_zero
    intro t _
    have ne : j.val ≠ offset+t.val/k := ne_of_lt (cj.trans_le (Nat.le_add_right _ _))
    simp [y,ne]
  rw [if_neg cj]
  let z := j.val-(offset)
  have hz : z < n := by dsimp [z]; omega
  have modlt := Nat.mod_lt i.val kp
  let p : Fin b := ⟨i.val%k + k*z, by
    calc
      _ < k+k*z := Nat.add_lt_add_right modlt _
      _ = k*(z+1) := by ring
      _ ≤ k*n := Nat.mul_le_mul_left k hz
      _ ≤ b := hr⟩
  have pm : p.val%k=i.val%k := by simp [p]
  have pd : p.val/k=z := by
    dsimp [p]
    rw [Nat.add_mul_div_left _ _ kp, Nat.div_eq_of_lt modlt, zero_add]
  have eqj : offset+p.val/k=j.val := by rw [pd]; dsimp [z]; omega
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
    · have hy : j.val ≠ offset+t.val/k := by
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
end CriticalTensor.Rectangular

namespace CriticalTensor.Rectangular

open BorderConstruction

noncomputable section

def mark {k d : ℕ} (length offset : ℕ) (t : Fin (2*k)) (j : Fin d) : ℂ :=
  if j.val < length ∧ t.val=offset+j.val then 1 else 0

theorem mark_sum {k d : ℕ} (W : Fin (2*k) → ℂ) (j : Fin d) (length offset : ℕ)
    (h : j.val < length) (v : Fin (2*k)) (hv : v.val=offset+j.val) :
    (∑ t, W t * mark length offset t j) = W v := by
  simp [mark,h,← hv,Fin.val_inj,mul_ite]

/-- The p free columns and q free rows use disjoint point indices.
Their total must leave two indices for the exterior moments. -/
theorem weights {k b c p q : ℕ} (hk : 2 ≤ k) (hp : p ≤ c) (hq : q ≤ b)
    (totalCount : p+q=2*k-2) (i : Fin (2*k)) (E : ℂ) (B : Fin c → ℂ) (C : Fin b → ℂ) :
    ∃ U : Fin (2*k) → ℂ,
      (∑ t, U t * (weight t - weight i) * (weight t - weight i)) = E ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (mark p 0 t j - mark p 0 i j)) =
        if j.val < p then B j else 0) ∧
      (∀ j, (∑ t, U t * (weight t - weight i) * (mark q p t j - mark q p i j)) =
        if j.val < q then C j else 0) := by
  let u : Fin (2*k) := ⟨2*k-2, by omega⟩
  let v : Fin (2*k) := ⟨2*k-1, by omega⟩
  let T (t : Fin (2*k)) : ℂ :=
    if h : t.val<p then B ⟨t.val,by omega⟩
    else if g : t.val<2*k-2 then C ⟨t.val-p,by omega⟩ else 0
  have ne : u≠v := by simp [Fin.ext_iff,u,v]; omega
  obtain ⟨W,fixed,zero,total⟩ := adjust u v ne T E
  obtain ⟨U,good⟩ := differences i W zero
  refine ⟨U,(good weight).trans total,?_,?_⟩
  · intro j
    rw [good (fun t => mark p 0 t j)]
    split
    next h =>
      let t : Fin (2*k) := ⟨j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      rw [mark_sum W j p 0 h t (by simp [t]),fixed t hu hv]
      simp [T,t,h]
    next h => simp [mark,h]
  · intro j
    rw [good (fun t => mark q p t j)]
    split
    next h =>
      let t : Fin (2*k) := ⟨p+j.val,by omega⟩
      have hu : t≠u := by simp [Fin.ext_iff,t,u];omega
      have hv : t≠v := by simp [Fin.ext_iff,t,v];omega
      have ht : ¬t.val<p := by dsimp [t];omega
      have ht' : t.val<2*k-2 := by dsimp [t];omega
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

def point {k d : ℕ} (length offset : ℕ) (i : Fin (2*k)) (u : Side d) : ℂ :=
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

def regular {k b c : ℕ} (p q : ℕ) (U : Fin (2*k) → ℂ) (u : Side b) (v : Side c) : ℂ :=
  ∑ t, U t * (point q p t u * point p 0 t v)

theorem regular_formula {k b c : ℕ} (p q : ℕ) (i : Fin (2*k)) (U : Fin (2*k) → ℂ) (u : Side b) (v : Side c) :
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

def arms {k b c n : ℕ} (x : Fin n → Fin (2*k) → ℂ) (y : Fin n → Fin b → ℂ) (z : Fin n → Fin c → ℂ)
    (f g : Fin n → Fin 2 → ℂ) (i : Fin (2*k)) (u : Side b) (v : Side c) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (z t) +
    u.elim (fun _ => 0) (y t) * v.elim (g t) (fun _ => 0))

variable {k b c n : ℕ} (x : Fin n → Fin (2*k) → ℂ) (y : Fin n → Fin b → ℂ) (z : Fin n → Fin c → ℂ)
    (f g : Fin n → Fin 2 → ℂ) (i : Fin (2*k))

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
theorem border {k b c p q n base : ℕ} (hk : 2 ≤ k)
    (hp : p ≤ c) (hq : q ≤ b) (totalCount : p+q=2*k-2)
    (nr : c ≤ p+n) (nl : b ≤ q+n) (hr : k*n ≤ base) :
    RectBorder (2*k) b c 2 base (2*k) := by
  obtain ⟨x,pairs⟩ := base_pairs hk hr
  obtain ⟨y,sy⟩ := pairs b q nl
  obtain ⟨z,sz⟩ := pairs c p nr
  refine ⟨fun t i => if t=i then 1 else 0, point q p, point p 0, x,y,z,?_⟩
  intro T
  let D (i : Fin (2*k)) := rectResidual (point q p i) (point p 0 i) (T i)
  let E (i : Fin (2*k)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (2*k)) (j : Fin c) := D i (.inl 1) (.inr j)
  let C (i : Fin (2*k)) (j : Fin b) := D i (.inr j) (.inl 1)
  obtain ⟨f,hf⟩ := sz B
  obtain ⟨g,hg⟩ := sy C
  choose U corner first second using fun i => weights hk hp hq totalCount i (E i) (B i) (C i)
  let A (i : Fin (2*k)) := T i - regular p q (U i) - arms x y z f g i
  have fill (i : Fin (2*k)) : ∃ V : Side b → ℂ, ∃ W : Side c → ℂ,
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

/-- The surplus of the dimension count over the border cost, multiplied
by the denominator, is 2k·(k−1−g)·(k−1+g). -/
theorem even_cost {k b g : ℕ} (hk : 2 ≤ k) (le : g ≤ k-1) (hb : 2*k ≤ b) :
    k*(b+g+1-k) ≤ rank (2*k) b (2*g) := by
  let N := 2*k+b+(b+2*g)-2
  let q := k-1-g
  let n := b+g+1-k
  have pos : 0<N := by dsimp [N]; omega
  have cap : 2*k*b*(b+2*g) ≤ N*rank (2*k) b (2*g) :=
    (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have k_eq : k = g+q+1 := by dsimp [q];omega
  have b_eq : b = q+n := by dsimp [n,q];omega
  have N_eq : N = 2*(2*g+2*q+n) := by dsimp [N];omega
  have identity : N*(k*n)+2*k*q*(2*g+q) = 2*k*b*(b+2*g) := by
    rw [N_eq,k_eq,b_eq]
    ring
  apply Nat.le_of_mul_le_mul_left _ pos
  exact le_trans (Nat.le_add_right _ _) (le_trans (le_of_eq identity) cap)

theorem even_expected {a b gap : ℕ} (ha : 4 ≤ a) (ea : Even a) (eg : Even gap)
    (le : gap ≤ a-2) (hb : a ≤ b) :
    RectBorder a b (b+gap) 2 (rank a b gap) a := by
  obtain ⟨k,hk⟩ := ea
  obtain ⟨g,hg⟩ := eg
  have ea' : a=2*k := by omega
  have eg' : gap=2*g := by omega
  rw [ea',eg']
  exact Rectangular.border (k:=k) (p:=k-1+g) (q:=k-1-g) (n:=b+g+1-k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (even_cost (by omega) (by omega) (by omega))

/-- Step both long dimensions by two while retaining the original gap. -/
theorem even_grow {a b gap : ℕ} (ha : 4 ≤ a) (ea : Even a) (eg : Even gap)
    (le : gap ≤ a-2) (hb : a ≤ b) (base : Spans a b (b+gap) (rank a b gap)) (t : ℕ) :
    Spans a (b+2*t) ((b+2*t)+gap) (rank a b gap + a*t) := by
  rw [show b+2*t+gap=b+gap+2*t by omega]
  exact rect_grow a b (b+gap) 2 _ a t base (even_expected ha ea eg le hb)
    (cross_width_two a (by omega))

end CriticalTensor.RectTail

/- All 43 starting configurations for positive even gaps through first dimension ten. -/

namespace FriedlandRectangles.Trees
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

lemma p1 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma p2 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma p3 : Aug 2 2 2 1 0 1 1 := Z 1 0 1 (V (U p1)) (V (U p2))
lemma p4 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U p1)) (U p3)
lemma p5 : Aug 2 3 4 2 2 2 0 := Z 0 1 1 (V p4) (V p4)
lemma p6 : Aug 3 4 4 4 4 0 0 := Z 0 2 2 (V (U p5)) (V (U p5))
lemma p7 : Aug 4 4 6 8 0 0 0 := Z 0 4 4 (V (U p6)) (V (U p6))
lemma p8 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma p9 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma p10 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U p1))) (V (U p1))
lemma p11 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U p1)) p10
lemma p12 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U p1)) p3
lemma p13 : Aug 2 3 4 1 4 3 0 := Z 0 0 1 (V (U p11)) (V (U p12))
lemma p14 : Aug 2 4 4 2 4 0 2 := Z 2 1 1 (V (U p8)) (V p13)
lemma p15 : Aug 2 4 5 2 6 0 2 := Z 2 0 2 (V (U p9)) p14
lemma p16 : Aug 2 4 6 3 6 0 1 := Z 1 1 2 (V (U p8)) p15
lemma p17 : Aug 2 4 7 4 6 0 0 := Z 0 1 3 (V (U p8)) p16
lemma p18 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma p19 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma p20 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma p21 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U p19)) (V p20)
lemma p22 : Aug 2 3 4 2 3 0 1 := Z 1 1 1 (V (U p19)) p21
lemma p23 : Aug 2 3 5 3 3 0 0 := Z 0 1 2 (V (U p19)) p22
lemma p24 : Aug 3 4 5 6 0 0 0 := Y 0 3 3 (U p23) (U p23)
lemma p25 : Aug 3 4 6 6 2 0 0 := Z 0 0 6 (V (U p18)) p24
lemma p26 : Aug 3 4 7 6 4 0 0 := Z 0 0 6 (V (U p18)) p25
lemma p27 : Aug 4 5 7 10 0 0 0 := Y 0 4 6 (U p17) (U p26)
lemma p28 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma p29 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma p30 : Aug 2 4 4 3 2 0 1 := Z 1 1 2 (V (U p8)) (V p5)
lemma p31 : Aug 2 4 5 4 2 0 0 := Z 0 1 3 (V (U p8)) p30
lemma p32 : Aug 2 5 5 4 5 0 0 := Z 0 0 4 (V (U p29)) (V p31)
lemma p33 : Aug 2 5 6 4 8 0 0 := Z 0 0 4 (V (U p29)) p32
lemma p34 : Aug 2 6 6 4 12 0 0 := Z 0 0 4 (V (U p28)) (V p33)
lemma p35 : Aug 1 4 6 0 8 4 0 := matrix_leaf (by decide)
lemma p36 : Aug 1 4 5 0 8 3 0 := matrix_leaf (by decide)
lemma p37 : Aug 4 5 5 8 1 0 0 := X 1 4 4 p32 p32
lemma p38 : Aug 4 5 6 8 4 0 0 := Z 0 0 8 (V (U p36)) p37
lemma p39 : Aug 4 6 6 8 8 0 0 := Z 0 0 8 (V (U p35)) (V p38)
lemma p40 : Aug 6 6 6 12 0 0 4 := Z 4 4 8 (V (U p34)) (V (U p39))
lemma p41 : Aug 6 6 8 16 0 0 0 := Z 0 4 12 (V (U p34)) p40
lemma p42 : M 4 3 1 0 0 1 4 1 0 0 0 := R (by decide)
lemma p43 : M 1 2 2 0 0 0 0 1 0 0 1 := P (by decide)
lemma p44 : M 2 2 1 0 0 0 2 1 1 0 1 := R (by decide)
lemma p45 : M 2 2 2 0 0 1 2 1 1 0 1 := K 2 0 0 p44 (N 1 1 0 2 (V (U p1)))
lemma p46 : M 3 2 2 0 0 1 2 1 0 0 1 := I 0 0 0 p43 p45
lemma p47 : M 3 1 2 0 0 1 2 1 0 2 1 := Q (by decide)
lemma p48 : M 3 3 2 0 0 1 4 1 0 0 1 := J 1 0 0 p46 p47
lemma p49 : M 1 3 2 0 2 0 0 1 0 0 3 := P (by decide)
lemma p50 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma p51 : Aug 2 2 2 0 0 2 2 := Z 2 0 0 (V (U p1)) (V (U p1))
lemma p52 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U p50)) (V (U p51))
lemma p53 : M 3 3 2 0 2 0 4 1 0 0 3 := I 2 0 0 p49 (N 1 1 0 3 (V p52))
lemma p54 : M 3 3 4 0 2 1 4 1 0 0 1 := K 4 0 0 p48 p53
lemma p55 : M 1 3 4 0 2 3 0 1 3 0 1 := P (by decide)
lemma p56 : M 4 3 4 0 2 4 4 1 0 0 1 := I 2 0 0 p54 p55
lemma p57 : M 4 3 5 0 2 5 4 1 0 0 0 := K 4 0 0 p42 p56
lemma p58 : M 1 3 3 0 3 0 0 1 0 3 0 := P (by decide)
lemma p59 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma p60 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma p61 : Aug 2 2 3 2 0 1 0 := Z 0 1 1 (V (U p2)) p3
lemma p62 : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U p60)) (V (U p61))
lemma p63 : Aug 3 3 3 3 0 0 2 := Z 2 1 2 (V (U p59)) (V (U p62))
lemma p64 : M 4 3 3 3 0 0 2 1 0 3 0 := I 0 0 3 p58 (N 1 1 3 0 p63)
lemma p65 : M 4 3 5 5 1 0 0 1 0 3 0 := K 0 3 2 p64 (N 1 0 3 3 (U (V (U p22))))
lemma p66 : M 4 6 5 5 3 0 4 1 0 0 0 := J 0 0 5 p57 p65
lemma p67 : M 2 1 2 0 0 0 1 1 0 0 5 := Q (by decide)
lemma p68 : M 1 2 2 0 2 0 0 1 0 1 5 := P (by decide)
lemma p69 : M 2 2 2 0 2 0 1 1 0 1 5 := I 2 0 0 p68 (N 1 1 1 5 p1)
lemma p70 : M 2 3 2 0 2 0 2 1 0 0 5 := J 0 0 0 p67 p69
lemma p71 : M 2 1 2 0 0 0 1 1 0 0 7 := Q (by decide)
lemma p72 : M 1 2 2 0 2 0 0 1 0 1 7 := P (by decide)
lemma p73 : M 2 2 2 0 2 0 1 1 0 1 7 := I 2 0 0 p72 (N 1 1 1 7 p1)
lemma p74 : M 2 3 2 0 2 0 2 1 0 0 7 := J 0 0 0 p71 p73
lemma p75 : M 2 3 4 0 4 0 2 1 0 0 5 := K 2 0 0 p70 p74
lemma p76 : M 4 3 4 2 2 2 2 1 0 0 5 := I 2 0 2 p75 (N 1 2 0 5 p5)
lemma p77 : Aug 2 3 3 0 3 2 2 := Z 2 0 0 (V (U p60)) (V p11)
lemma p78 : Aug 2 3 4 0 5 2 2 := Z 2 0 0 (V (U p60)) p77
lemma p79 : Aug 3 4 4 2 2 3 3 := Z 3 0 2 (V (U p78)) (V (U p22))
lemma p80 : M 4 6 4 4 5 0 5 1 0 0 5 := J 0 2 2 p76 (N 1 0 3 5 (U p79))
lemma p81 : M 4 6 9 9 8 0 0 1 0 0 0 := K 0 5 4 p66 p80
lemma p82 : M 1 3 2 0 2 0 0 0 0 0 0 := P (by decide)
lemma p83 : M 2 1 2 0 1 0 0 0 1 0 0 := Q (by decide)
lemma p84 : M 1 2 2 0 1 0 1 0 1 1 0 := P (by decide)
lemma p85 : M 1 2 2 0 1 0 1 0 2 1 0 := P (by decide)
lemma p86 : M 2 2 2 0 1 0 2 0 1 1 0 := I 1 0 0 p84 p85
lemma p87 : M 2 3 2 0 2 0 2 0 1 0 0 := J 0 0 0 p83 p86
lemma p88 : M 3 3 2 0 2 0 2 0 0 0 0 := I 2 0 0 p82 p87
lemma p89 : Aug 2 3 3 2 0 1 1 := Z 1 1 1 (V (U p19)) (V p12)
lemma p90 : M 3 3 4 2 3 1 0 0 0 0 0 := K 0 0 2 p88 (N 0 0 0 2 (V (U p89)))
lemma p91 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma p92 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma p93 : Aug 2 2 3 1 1 3 0 := Z 0 0 1 (V (U p92)) (V (U p3))
lemma p94 : Aug 2 3 3 1 5 0 1 := Z 1 0 1 (V (U p60)) (V (U p93))
lemma p95 : Aug 3 3 3 1 1 1 5 := Z 5 0 1 (V (U p91)) (U (V (U p94)))
lemma p96 : Aug 3 3 4 1 1 2 5 := Z 5 0 1 (V (U p91)) p95
lemma p97 : M 3 6 4 3 4 0 5 0 0 0 0 := J 0 2 1 p90 (N 0 0 3 0 p96)
lemma p98 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma p99 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma p100 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma p101 : Aug 3 3 4 3 2 2 0 := Z 0 0 3 (V (U p100)) (U (V p63))
lemma p102 : Aug 3 4 5 5 2 1 0 := Z 0 2 3 (V (U p22)) (V p101)
lemma p103 : Aug 3 5 5 5 5 0 1 := Z 1 0 5 (V (U p99)) (V p102)
lemma p104 : Aug 3 5 6 5 5 3 0 := Z 0 0 5 (V (U p98)) (V p103)
lemma p105 : M 3 6 9 8 9 0 0 0 0 0 0 := K 0 3 5 p97 (N 0 0 0 4 (V p104))
lemma p106 : Aug 6 7 9 19 0 0 0 := (U (combine (by decide) p81 p105))
lemma p107 : Aug 2 2 4 1 1 2 1 := Z 1 0 1 (V (U p1)) p4
lemma p108 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 (V (U p1)) (U p107)
lemma p109 : Aug 2 3 4 1 2 3 1 := Z 1 0 1 (V p11) (V p4)
lemma p110 : Aug 2 4 4 2 2 1 2 := Z 2 1 1 (V (U p8)) (V p109)
lemma p111 : Aug 2 4 5 2 4 1 2 := Z 2 0 2 (V (U p9)) p110
lemma p112 : Aug 2 5 6 3 6 3 0 := Z 0 1 2 (V p108) (V p111)
lemma p113 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma p114 : Aug 4 4 4 4 0 2 4 := Z 4 0 4 (V (U p113)) (V (U p6))
lemma p115 : Aug 4 4 5 4 2 2 4 := Z 4 0 4 (V (U p113)) (U p114)
lemma p116 : Aug 4 5 6 6 3 6 0 := Z 0 2 4 (V (U p111)) (V p115)
lemma p117 : Aug 5 6 6 9 9 0 0 := Z 0 3 6 (V (U p112)) (V (U p116))
lemma p118 : Aug 6 6 10 18 0 0 0 := Z 0 9 9 (V (U p117)) (V (U p117))
lemma p119 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma p120 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma p121 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 (V (U p1)) p107
lemma p122 : Aug 2 4 4 1 4 1 3 := Z 3 0 1 (V (U p9)) (V p109)
lemma p123 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V (U p9)) p122
lemma p124 : Aug 2 5 6 2 9 4 0 := Z 0 1 1 (V (U p121)) (V p123)
lemma p125 : Aug 2 6 6 3 9 0 3 := Z 3 1 2 (V (U p119)) (V p124)
lemma p126 : Aug 2 6 7 3 12 0 3 := Z 3 0 3 (V (U p120)) p125
lemma p127 : Aug 2 6 8 4 12 0 2 := Z 2 1 3 (V (U p119)) p126
lemma p128 : Aug 2 6 9 4 15 0 2 := Z 2 0 4 (V (U p120)) p127
lemma p129 : Aug 2 6 10 5 15 0 1 := Z 1 1 4 (V (U p119)) p128
lemma p130 : Aug 2 6 11 6 15 0 0 := Z 0 1 5 (V (U p119)) p129
lemma p131 : Aug 1 5 6 0 15 3 0 := matrix_leaf (by decide)
lemma p132 : Aug 2 3 6 2 3 4 0 := Z 0 1 1 (V p4) p109
lemma p133 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U p100)) p101
lemma p134 : Aug 3 3 6 3 2 6 0 := Z 0 0 3 (V (U p100)) p133
lemma p135 : Aug 3 5 6 5 10 0 0 := Y 0 2 3 (U p132) (U p134)
lemma p136 : Aug 5 6 6 10 0 0 5 := Z 5 5 5 (V (U p135)) (V (U p135))
lemma p137 : Aug 5 6 9 15 0 0 0 := Z 0 5 10 (V (U p135)) p136
lemma p138 : Aug 5 6 10 15 3 0 0 := Z 0 0 15 (V (U p131)) p137
lemma p139 : Aug 5 6 11 15 6 0 0 := Z 0 0 15 (V (U p131)) p138
lemma p140 : Aug 6 7 11 21 0 0 0 := Y 0 6 15 (U p130) (U p139)
lemma p141 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma p142 : Aug 2 3 7 2 5 4 0 := Z 0 0 2 (V (U p60)) p132
lemma p143 : Aug 2 3 8 2 6 5 0 := Z 0 0 2 (V (U p141)) p142
lemma p144 : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma p145 : Aug 2 3 5 2 4 2 0 := Z 0 0 2 (V (U p60)) p5
lemma p146 : Aug 2 3 6 2 6 2 0 := Z 0 0 2 (V (U p60)) p145
lemma p147 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma p148 : Aug 3 4 5 4 4 2 0 := Z 0 0 4 (V (U p147)) p6
lemma p149 : Aug 3 4 6 4 4 4 0 := Z 0 0 4 (V (U p147)) p148
lemma p150 : Aug 3 6 6 6 6 0 2 := Z 2 2 4 (V (U p146)) (V p149)
lemma p151 : Aug 3 6 7 6 10 2 0 := Z 0 0 6 (V (U p144)) (V p150)
lemma p152 : Aug 3 6 8 6 14 2 0 := Z 0 0 6 (V (U p144)) p151
lemma p153 : Aug 3 8 8 8 19 0 0 := Z 0 2 6 (V (U p143)) (V p152)
lemma p154 : Aug 1 7 8 1 18 4 0 := matrix_leaf (by decide)
lemma p155 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma p156 : Aug 2 6 6 4 6 0 2 := Z 2 1 3 (V (U p119)) (V p112)
lemma p157 : Aug 2 6 7 4 10 2 0 := Z 0 0 4 (V (U p28)) (V p156)
lemma p158 : Aug 2 7 7 4 14 0 2 := Z 2 0 4 (V (U p155)) (V p157)
lemma p159 : Aug 1 6 7 1 15 3 0 := matrix_leaf (by decide)
lemma p160 : Aug 2 3 6 1 6 5 0 := Z 0 0 1 (V (U p11)) p13
lemma p161 : Aug 3 4 4 3 3 1 2 := Z 2 1 2 (V (U p13)) (V (U p22))
lemma p162 : Aug 3 4 6 5 3 2 0 := Z 0 2 3 (V (U p22)) p161
lemma p163 : Aug 3 6 6 6 8 0 1 := Z 1 1 5 (V (U p160)) (V p162)
lemma p164 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V p10)) (V p10)
lemma p165 : Aug 2 2 4 1 2 3 0 := Z 0 0 1 (V p10) (V (U p3))
lemma p166 : Aug 2 4 4 1 6 1 2 := Z 2 0 1 (V p164) (V (U p165))
lemma p167 : Aug 2 4 6 2 7 2 1 := Z 1 1 1 (V p107) p166
lemma p168 : Aug 2 2 4 2 1 1 0 := Z 0 1 1 (V (U p2)) p4
lemma p169 : Aug 2 4 4 3 4 0 0 := Z 0 1 2 (V (U p165)) (V p168)
lemma p170 : Aug 4 4 4 4 1 2 3 := Z 3 1 3 (V (U p166)) (V (U p169))
lemma p171 : Aug 4 4 6 5 4 5 0 := Z 0 1 4 (V (U p122)) (U (V (U p170)))
lemma p172 : Aug 4 6 6 7 7 1 2 := Z 2 2 5 (V (U p167)) (V (U p171))
lemma p173 : Aug 6 6 7 13 1 3 1 := Z 1 6 7 (V (U p163)) (V (U p172))
lemma p174 : Aug 6 7 7 14 4 1 2 := Z 2 1 13 (V (U p159)) (V p173)
lemma p175 : Aug 7 7 8 18 1 4 0 := Z 0 4 14 (V (U p158)) (V (U p174))
lemma p176 : Aug 7 8 8 19 8 0 0 := Z 0 1 18 (V (U p154)) (V (U p175))
lemma p177 : Aug 8 8 10 27 0 0 0 := Z 0 8 19 (V (U p153)) (V (U p176))
lemma p178 : Aug 1 2 8 1 5 3 0 := matrix_leaf (by decide)
lemma p179 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma p180 : Aug 2 7 8 4 19 2 0 := Z 0 0 4 (V (U p179)) (V p158)
lemma p181 : Aug 2 8 8 5 22 0 1 := Z 1 1 4 (V (U p178)) (V p180)
lemma p182 : Aug 2 8 9 6 25 0 0 := Z 0 1 5 (V (U p178)) p181
lemma p183 : Aug 2 4 8 3 8 3 0 := Z 0 1 2 (V p107) p167
lemma p184 : Aug 1 4 7 0 8 5 0 := matrix_leaf (by decide)
lemma p185 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma p186 : Aug 2 4 6 2 6 4 0 := Z 0 1 1 (V (U p107)) (V p122)
lemma p187 : Aug 2 4 7 2 9 4 0 := Z 0 0 2 (V (U p185)) p186
lemma p188 : Aug 1 4 5 0 6 0 3 := matrix_leaf (by decide)
lemma p189 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 (U (V (U p1))) p11
lemma p190 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma p191 : Aug 2 3 4 1 3 1 2 := Z 2 0 1 (V (U p190)) p21
lemma p192 : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V p189) (V p191)
lemma p193 : Aug 4 4 5 5 1 4 1 := Z 1 2 3 (V (U p14)) (V (U p161))
lemma p194 : Aug 4 5 6 6 8 2 0 := Z 0 1 5 (V (U p192)) (V (U p193))
lemma p195 : Aug 4 5 7 6 8 5 0 := Z 0 0 6 (V (U p188)) p194
lemma p196 : Aug 4 7 7 8 12 0 3 := Z 3 2 6 (V (U p187)) (V p195)
lemma p197 : Aug 4 7 8 8 17 3 0 := Z 0 0 8 (V (U p184)) (V p196)
lemma p198 : Aug 4 8 9 11 20 0 0 := Z 0 3 8 (V (U p183)) (V p197)
lemma p199 : Aug 1 5 8 1 13 4 0 := matrix_leaf (by decide)
lemma p200 : Aug 2 2 5 0 2 3 2 := Z 2 0 0 (V (U p1)) p189
lemma p201 : Aug 2 5 6 1 9 5 1 := Z 1 0 1 (V (U p200)) (V p123)
lemma p202 : Aug 2 5 8 2 12 6 0 := Z 0 1 1 (V (U p121)) p201
lemma p203 : Aug 2 4 5 3 2 1 1 := Z 1 1 2 (V (U p8)) p110
lemma p204 : Aug 2 5 5 3 5 1 1 := Z 1 0 3 (V (U p29)) (V p203)
lemma p205 : Aug 2 5 6 3 8 1 1 := Z 1 0 3 (V (U p29)) p204
lemma p206 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U p11)) (V (U p11))
lemma p207 : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V (U p9)) (V p206)
lemma p208 : Aug 4 4 5 3 3 5 3 := Z 3 0 3 (V (U p207)) (U (V (U p161)))
lemma p209 : Aug 4 5 6 5 6 5 1 := Z 1 2 3 (V (U p111)) (V (U p208))
lemma p210 : Aug 5 6 6 8 6 2 3 := Z 3 3 5 (V (U p205)) (V (U p209))
lemma p211 : Aug 5 6 8 11 7 3 0 := Z 0 3 8 (V (U p205)) p210
lemma p212 : Aug 5 8 8 13 13 0 1 := Z 1 2 11 (V (U p202)) (V p211)
lemma p213 : Aug 5 8 9 14 17 0 0 := Z 0 1 13 (V (U p199)) p212
lemma p214 : Aug 8 9 9 25 0 0 6 := Z 6 11 14 (V (U p198)) (V (U p213))
lemma p215 : Aug 8 9 11 31 0 0 0 := Z 0 6 25 (V (U p182)) p214
lemma p216 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma p217 : Aug 2 5 6 4 3 2 0 := Z 0 1 3 (V p121) (V p203)
lemma p218 : Aug 2 6 6 5 3 0 1 := Z 1 1 4 (V (U p119)) (V p217)
lemma p219 : Aug 2 6 7 6 3 0 0 := Z 0 1 5 (V (U p119)) p218
lemma p220 : Aug 2 7 7 6 7 0 0 := Z 0 0 6 (V (U p155)) (V p219)
lemma p221 : Aug 2 7 8 6 11 0 0 := Z 0 0 6 (V (U p155)) p220
lemma p222 : Aug 2 8 8 6 16 0 0 := Z 0 0 6 (V (U p216)) (V p221)
lemma p223 : Aug 2 8 9 6 21 0 0 := Z 0 0 6 (V (U p216)) p222
lemma p224 : Aug 2 8 10 6 26 0 0 := Z 0 0 6 (V (U p216)) p223
lemma p225 : Aug 2 8 11 6 31 0 0 := Z 0 0 6 (V (U p216)) p224
lemma p226 : Aug 2 8 12 6 36 0 0 := Z 0 0 6 (V (U p216)) p225
lemma p227 : Aug 1 8 10 0 30 0 5 := matrix_leaf (by decide)
lemma p228 : Aug 1 8 8 0 24 0 5 := matrix_leaf (by decide)
lemma p229 : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V p10) (U p165)
lemma p230 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 (V p10) p229
lemma p231 : Aug 2 2 6 1 2 3 1 := Z 1 0 1 (V (U p1)) p108
lemma p232 : Aug 2 4 6 1 8 4 1 := Z 1 0 1 (V (U p185)) p192
lemma p233 : Aug 2 6 6 2 12 1 3 := Z 3 1 1 (V p229) (V p232)
lemma p234 : Aug 2 6 8 3 15 4 0 := Z 0 1 2 (V (U p231)) (V p233)
lemma p235 : Aug 2 8 8 4 20 0 3 := Z 3 1 3 (V p230) (V p234)
lemma p236 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U p50)) p20
lemma p237 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U p50)) (U p236)
lemma p238 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 (V (U p50)) p237
lemma p239 : Aug 2 2 7 0 5 9 0 := Z 0 0 0 (V (U p50)) p238
lemma p240 : Aug 2 6 7 5 6 0 1 := Z 1 1 4 (V (U p119)) p156
lemma p241 : Aug 2 7 8 5 15 1 0 := Z 0 0 5 (V (U p239)) (V p240)
lemma p242 : Aug 2 2 6 1 1 4 1 := Z 1 0 1 (V (U p1)) p121
lemma p243 : Aug 2 6 6 2 9 2 3 := Z 3 1 1 (V p242) (V p232)
lemma p244 : Aug 2 6 7 2 13 3 2 := Z 2 0 2 (V (U p28)) (V p243)
lemma p245 : Aug 6 6 7 13 2 2 1 := Z 1 6 7 (U (V (U p163))) (V (U p172))
lemma p246 : Aug 6 7 8 15 5 3 0 := Z 0 2 13 (V (U p244)) (V p245)
lemma p247 : Aug 7 8 8 20 4 0 0 := Z 0 5 15 (V (U p241)) (V (U p246))
lemma p248 : Aug 8 8 9 24 0 3 0 := Z 0 4 20 (V (U p235)) (V (U p247))
lemma p249 : Aug 8 8 10 24 0 8 0 := Z 0 0 24 (V (U p228)) p248
lemma p250 : Aug 8 10 10 30 0 0 2 := Z 2 6 24 (V (U p224)) (V p249)
lemma p251 : Aug 8 10 11 30 0 7 0 := Z 0 0 30 (V (U p227)) (V p250)
lemma p252 : Aug 8 10 12 30 0 12 0 := Z 0 0 30 (V (U p227)) p251
lemma p253 : Aug 8 12 12 36 0 0 6 := Z 6 6 30 (V (U p226)) (V p252)
lemma p254 : Aug 8 12 14 42 0 0 0 := Z 0 6 36 (V (U p226)) p253
lemma p255 : Aug 2 4 7 2 7 5 0 := Z 0 1 1 (V (U p107)) p192
lemma p256 : Aug 2 4 9 2 9 7 0 := Z 0 0 2 (V p189) p255
lemma p257 : Aug 2 4 10 2 12 7 0 := Z 0 0 2 (V (U p185)) p256
lemma p258 : Aug 2 4 11 2 15 7 0 := Z 0 0 2 (V (U p185)) p257
lemma p259 : Aug 2 4 12 2 18 7 0 := Z 0 0 2 (V (U p185)) p258
lemma p260 : Aug 2 4 13 2 21 7 0 := Z 0 0 2 (V (U p185)) p259
lemma p261 : Aug 1 2 4 1 3 1 0 := matrix_leaf (by decide)
lemma p262 : Aug 2 4 7 3 8 0 1 := Z 1 0 3 (V (U p9)) p16
lemma p263 : Aug 2 4 8 4 9 0 0 := Z 0 1 3 (V (U p261)) p262
lemma p264 : Aug 2 4 9 4 11 0 0 := Z 0 0 4 (V (U p9)) p263
lemma p265 : Aug 2 4 10 4 13 0 0 := Z 0 0 4 (V (U p9)) p264
lemma p266 : Aug 2 4 11 4 15 0 0 := Z 0 0 4 (V (U p9)) p265
lemma p267 : Aug 2 4 12 4 17 0 0 := Z 0 0 4 (V (U p9)) p266
lemma p268 : Aug 2 4 13 4 19 0 0 := Z 0 0 4 (V (U p9)) p267
lemma p269 : Aug 2 4 6 3 4 1 1 := Z 1 1 2 (V (U p8)) p111
lemma p270 : Aug 2 4 7 3 6 1 1 := Z 1 0 3 (V (U p9)) p269
lemma p271 : Aug 2 4 8 3 8 1 1 := Z 1 0 3 (V (U p9)) p270
lemma p272 : Aug 2 4 9 3 10 1 1 := Z 1 0 3 (V (U p9)) p271
lemma p273 : Aug 2 4 10 3 12 1 1 := Z 1 0 3 (V (U p9)) p272
lemma p274 : Aug 2 4 11 3 14 1 1 := Z 1 0 3 (V (U p9)) p273
lemma p275 : Aug 2 4 8 3 10 0 1 := Z 1 0 3 (V (U p9)) p262
lemma p276 : Aug 2 4 9 3 12 0 1 := Z 1 0 3 (V (U p9)) p275
lemma p277 : Aug 2 4 10 3 14 0 1 := Z 1 0 3 (V (U p9)) p276
lemma p278 : Aug 2 4 11 3 16 0 1 := Z 1 0 3 (V (U p9)) p277
lemma p279 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma p280 : Aug 2 4 4 1 2 2 3 := Z 3 0 1 (V (U p279)) (V p109)
lemma p281 : Aug 2 4 5 1 4 2 3 := Z 3 0 1 (V (U p9)) p280
lemma p282 : Aug 2 4 6 1 6 2 3 := Z 3 0 1 (V (U p9)) p281
lemma p283 : Aug 2 4 7 1 8 2 3 := Z 3 0 1 (V (U p9)) p282
lemma p284 : Aug 2 4 6 1 8 1 3 := Z 3 0 1 (V (U p9)) p123
lemma p285 : Aug 2 4 7 1 10 1 3 := Z 3 0 1 (V (U p9)) p284
lemma p286 : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
lemma p287 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p190)) (V p20)
lemma p288 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V (U p190)) p287
lemma p289 : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V p189) (V p288)
lemma p290 : Aug 2 3 4 3 0 1 0 := Z 0 1 2 (V (U p19)) p89
lemma p291 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V p91) p91
lemma p292 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U p91)) (V (U p291))
lemma p293 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U p91)) p292
lemma p294 : Aug 3 4 5 3 2 6 0 := Z 0 3 0 (V (U p290)) (V p293)
lemma p295 : Aug 4 5 5 3 11 2 2 := Z 2 0 3 (V (U p289)) (V (U p294))
lemma p296 : Aug 4 5 6 3 11 5 2 := Z 2 0 3 (V (U p286)) p295
lemma p297 : Aug 4 5 7 3 11 8 2 := Z 2 0 3 (V (U p286)) p296
lemma p298 : Aug 4 7 7 4 12 5 7 := Z 7 1 3 (V (U p285)) (V p297)
lemma p299 : Aug 4 7 9 5 14 10 4 := Z 4 1 4 (V (U p283)) (V p298)
lemma p300 : Aug 4 9 9 8 14 5 7 := Z 7 3 5 (V (U p276)) (V p299)
lemma p301 : Aug 4 9 11 11 15 8 2 := Z 2 3 8 (V (U p272)) (V p300)
lemma p302 : Aug 4 11 11 14 15 3 5 := Z 5 3 11 (V (U p278)) (V p301)
lemma p303 : Aug 4 11 13 17 16 6 0 := Z 0 3 14 (V (U p274)) (V p302)
lemma p304 : Aug 4 13 13 21 16 0 2 := Z 2 4 17 (V (U p268)) (V p303)
lemma p305 : Aug 4 13 15 23 23 0 0 := Z 0 2 21 (V (U p260)) p304
lemma p306 : Aug 8 13 15 46 0 0 0 := X 0 23 23 p305 p305
lemma p307 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 (V (U p50)) (U p238)
lemma p308 : Aug 2 2 8 0 7 9 0 := Z 0 0 0 (V (U p50)) p307
lemma p309 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 (V (U p1)) p11
lemma p310 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 (V (U p1)) p309
lemma p311 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 (V (U p1)) p310
lemma p312 : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U p236)) (V (U p165))
lemma p313 : Aug 2 4 6 1 11 4 0 := Z 0 0 1 (V (U p309)) (V p312)
lemma p314 : Aug 2 6 6 1 18 0 4 := Z 4 0 1 (V (U p238)) (V p313)
lemma p315 : Aug 2 6 8 1 23 6 0 := Z 0 0 1 (V (U p311)) (V p314)
lemma p316 : Aug 2 8 8 2 28 0 5 := Z 5 1 1 (V p230) (V p315)
lemma p317 : Aug 2 8 10 2 37 0 5 := Z 5 0 2 (V (U p308)) p316
lemma p318 : Aug 2 8 12 3 42 0 4 := Z 4 1 2 (V p230) p317
lemma p319 : Aug 2 8 14 3 51 0 4 := Z 4 0 3 (V (U p308)) p318
lemma p320 : Aug 2 8 16 4 56 0 3 := Z 3 1 3 (V p230) p319
lemma p321 : Aug 2 8 18 4 65 0 3 := Z 3 0 4 (V (U p308)) p320
lemma p322 : Aug 2 8 20 5 70 0 2 := Z 2 1 4 (V p230) p321
lemma p323 : Aug 2 8 22 5 79 0 2 := Z 2 0 5 (V (U p308)) p322
lemma p324 : Aug 2 8 24 6 84 0 1 := Z 1 1 5 (V p230) p323
lemma p325 : Aug 2 8 26 6 93 0 1 := Z 1 0 6 (V (U p308)) p324
lemma p326 : Aug 2 8 28 7 98 0 0 := Z 0 1 6 (V p230) p325
lemma p327 : Aug 1 2 6 0 0 6 0 := matrix_leaf (by decide)
lemma p328 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V (U p50)) p236
lemma p329 : Aug 2 2 6 0 3 9 0 := Z 0 0 0 (V (U p50)) p328
lemma p330 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma p331 : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V p236) (V p236)
lemma p332 : Aug 2 4 5 0 6 7 0 := Z 0 0 0 (V (U p330)) (V p331)
lemma p333 : Aug 2 4 6 0 6 9 0 := Z 0 0 0 (V (U p330)) p332
lemma p334 : Aug 2 6 6 0 9 0 9 := Z 9 0 0 (V p329) (V p333)
lemma p335 : Aug 2 6 7 0 15 9 0 := Z 0 0 0 (V (U p327)) (V p334)
lemma p336 : Aug 2 6 8 0 21 9 0 := Z 0 0 0 (V (U p327)) p335
lemma p337 : Aug 2 8 8 0 28 0 9 := Z 9 0 0 (V p308) (V p336)
lemma p338 : Aug 2 8 10 0 35 0 9 := Z 9 0 0 (V p308) p337
lemma p339 : Aug 2 8 12 0 42 0 9 := Z 9 0 0 (V p308) p338
lemma p340 : Aug 2 8 14 0 49 0 9 := Z 9 0 0 (V p308) p339
lemma p341 : Aug 2 8 16 0 56 0 9 := Z 9 0 0 (V p308) p340
lemma p342 : Aug 2 8 18 0 63 0 9 := Z 9 0 0 (V p308) p341
lemma p343 : Aug 2 8 20 0 70 0 9 := Z 9 0 0 (V p308) p342
lemma p344 : Aug 2 8 22 0 77 0 9 := Z 9 0 0 (V p308) p343
lemma p345 : Aug 2 8 24 0 84 0 9 := Z 9 0 0 (V p308) p344
lemma p346 : Aug 2 8 26 0 91 0 9 := Z 9 0 0 (V p308) p345
lemma p347 : Aug 2 8 26 7 89 0 0 := Z 0 1 6 (V p230) p324
lemma p348 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma p349 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma p350 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 (V (U p1)) p231
lemma p351 : Aug 2 5 6 2 6 4 1 := Z 1 1 1 (V p108) (V p281)
lemma p352 : Aug 2 6 6 2 9 1 4 := Z 4 0 2 (V (U p120)) (V p351)
lemma p353 : Aug 2 6 7 2 12 1 4 := Z 4 0 2 (V (U p120)) p352
lemma p354 : Aug 2 7 8 3 16 5 0 := Z 0 1 2 (V (U p350)) (V p353)
lemma p355 : Aug 2 8 8 4 16 0 4 := Z 4 1 3 (V (U p349)) (V p354)
lemma p356 : Aug 2 8 9 4 20 0 4 := Z 4 0 4 (V (U p348)) p355
lemma p357 : Aug 2 8 10 4 24 0 4 := Z 4 0 4 (V (U p348)) p356
lemma p358 : Aug 2 8 11 4 28 0 4 := Z 4 0 4 (V (U p348)) p357
lemma p359 : Aug 2 8 12 4 32 0 4 := Z 4 0 4 (V (U p348)) p358
lemma p360 : Aug 2 8 13 4 36 0 4 := Z 4 0 4 (V (U p348)) p359
lemma p361 : Aug 2 8 14 4 40 0 4 := Z 4 0 4 (V (U p348)) p360
lemma p362 : Aug 2 8 15 4 44 0 4 := Z 4 0 4 (V (U p348)) p361
lemma p363 : Aug 2 8 16 4 48 0 4 := Z 4 0 4 (V (U p348)) p362
lemma p364 : Aug 2 8 17 4 52 0 4 := Z 4 0 4 (V (U p348)) p363
lemma p365 : Aug 2 8 18 4 56 0 4 := Z 4 0 4 (V (U p348)) p364
lemma p366 : Aug 2 8 19 4 60 0 4 := Z 4 0 4 (V (U p348)) p365
lemma p367 : Aug 2 8 20 4 64 0 4 := Z 4 0 4 (V (U p348)) p366
lemma p368 : Aug 2 8 21 4 68 0 4 := Z 4 0 4 (V (U p348)) p367
lemma p369 : Aug 2 8 22 4 72 0 4 := Z 4 0 4 (V (U p348)) p368
lemma p370 : Aug 2 8 23 4 76 0 4 := Z 4 0 4 (V (U p348)) p369
lemma p371 : Aug 2 8 24 4 80 0 4 := Z 4 0 4 (V (U p348)) p370
lemma p372 : Aug 2 3 3 1 0 2 2 := Z 2 0 1 (V (U p190)) (V p12)
lemma p373 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U p100) (U p287)
lemma p374 : Aug 3 3 6 0 8 8 1 := Z 1 0 0 (V (U p373)) (U (V (U p373)))
lemma p375 : Aug 3 3 8 1 10 10 0 := Z 0 1 0 (V (U p372)) p374
lemma p376 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V (U p19)) p372
lemma p377 : Aug 2 3 5 2 0 3 1 := Z 1 0 2 (V (U p190)) p376
lemma p378 : Aug 2 3 6 2 0 4 1 := Z 1 0 2 (V (U p190)) p377
lemma p379 : Aug 3 6 6 0 16 2 8 := Z 8 0 0 (V p374) (V p374)
lemma p380 : Aug 3 6 8 2 20 9 0 := Z 0 2 0 (V (U p378)) (V p379)
lemma p381 : Aug 3 8 9 3 30 0 8 := Z 8 1 2 (V p375) (V p380)
lemma p382 : Aug 3 8 12 4 40 0 7 := Z 7 1 3 (V p375) p381
lemma p383 : Aug 3 8 15 5 50 0 6 := Z 6 1 4 (V p375) p382
lemma p384 : Aug 3 8 18 6 60 0 5 := Z 5 1 5 (V p375) p383
lemma p385 : Aug 3 8 21 7 70 0 4 := Z 4 1 6 (V p375) p384
lemma p386 : Aug 3 8 24 8 80 0 3 := Z 3 1 7 (V p375) p385
lemma p387 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U p100) (U p77)
lemma p388 : Aug 3 3 6 0 6 8 2 := Z 2 0 0 (V (U p387)) (V (U p387))
lemma p389 : Aug 3 3 8 2 7 9 0 := Z 0 2 0 (V (U p89)) p388
lemma p390 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma p391 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V p11) (V p11)
lemma p392 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V p11) p391
lemma p393 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
lemma p394 : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
lemma p395 : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (U (V (U p91))) p292
lemma p396 : Aug 3 4 5 2 4 7 0 := Z 0 2 0 (V (U p376)) (V p395)
lemma p397 : Aug 3 5 5 2 6 0 7 := Z 7 0 2 (V (U p394)) (V p396)
lemma p398 : Aug 3 5 6 3 6 0 6 := Z 6 1 2 (V (U p393)) p397
lemma p399 : Aug 3 6 7 3 12 8 0 := Z 0 0 3 (V (U p392)) (V p398)
lemma p400 : Aug 3 6 8 3 17 8 0 := Z 0 0 3 (V (U p390)) p399
lemma p401 : Aug 3 8 9 4 27 0 7 := Z 7 1 3 (V p375) (V p400)
lemma p402 : Aug 3 8 12 6 34 0 5 := Z 5 2 4 (V p389) p401
lemma p403 : Aug 3 8 15 7 44 0 4 := Z 4 1 6 (V p375) p402
lemma p404 : Aug 3 8 18 8 54 0 3 := Z 3 1 7 (V p375) p403
lemma p405 : Aug 3 8 21 9 64 0 2 := Z 2 1 8 (V p375) p404
lemma p406 : Aug 2 8 18 5 61 0 2 := Z 2 1 4 (V p230) p320
lemma p407 : Aug 2 8 8 3 20 0 5 := Z 5 0 3 (V (U p348)) (V p354)
lemma p408 : Aug 2 8 9 3 24 0 5 := Z 5 0 3 (V (U p348)) p407
lemma p409 : Aug 2 8 10 3 28 0 5 := Z 5 0 3 (V (U p348)) p408
lemma p410 : Aug 2 8 11 3 32 0 5 := Z 5 0 3 (V (U p348)) p409
lemma p411 : Aug 2 8 12 3 36 0 5 := Z 5 0 3 (V (U p348)) p410
lemma p412 : Aug 2 8 13 3 40 0 5 := Z 5 0 3 (V (U p348)) p411
lemma p413 : Aug 2 8 14 3 44 0 5 := Z 5 0 3 (V (U p348)) p412
lemma p414 : Aug 2 8 15 3 48 0 5 := Z 5 0 3 (V (U p348)) p413
lemma p415 : Aug 2 8 16 3 52 0 5 := Z 5 0 3 (V (U p348)) p414
lemma p416 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 (V (U p1)) p242
lemma p417 : Aug 2 6 6 1 12 1 5 := Z 5 0 1 (V (U p120)) (V p201)
lemma p418 : Aug 2 6 7 1 15 1 5 := Z 5 0 1 (V (U p120)) p417
lemma p419 : Aug 2 7 8 2 20 6 0 := Z 0 1 1 (V (U p416)) (V p418)
lemma p420 : Aug 2 8 8 2 24 0 6 := Z 6 0 2 (V (U p348)) (V p419)
lemma p421 : Aug 2 8 9 2 28 0 6 := Z 6 0 2 (V (U p348)) p420
lemma p422 : Aug 2 8 10 2 32 0 6 := Z 6 0 2 (V (U p348)) p421
lemma p423 : Aug 2 8 11 2 36 0 6 := Z 6 0 2 (V (U p348)) p422
lemma p424 : Aug 2 8 12 2 40 0 6 := Z 6 0 2 (V (U p348)) p423
lemma p425 : Aug 2 8 13 2 44 0 6 := Z 6 0 2 (V (U p348)) p424
lemma p426 : Aug 2 8 14 2 48 0 6 := Z 6 0 2 (V (U p348)) p425
lemma p427 : Aug 2 8 15 2 52 0 6 := Z 6 0 2 (V (U p348)) p426
lemma p428 : Aug 2 8 16 2 56 0 6 := Z 6 0 2 (V (U p348)) p427
lemma p429 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma p430 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma p431 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma p432 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma p433 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U p432)) (V p331)
lemma p434 : Aug 2 5 5 1 10 0 4 := Z 4 1 0 (V (U p431)) (V p433)
lemma p435 : Aug 2 5 6 1 10 1 4 := Z 4 0 1 (V (U p430)) p434
lemma p436 : Aug 2 6 7 2 14 5 0 := Z 0 1 1 (V (U p242)) (V p435)
lemma p437 : Aug 2 6 8 2 19 5 0 := Z 0 0 2 (V (U p429)) p436
lemma p438 : Aug 2 8 8 3 24 0 4 := Z 4 1 2 (V p230) (V p437)
lemma p439 : Aug 2 8 10 4 29 0 3 := Z 3 1 3 (V p230) p438
lemma p440 : Aug 2 8 12 5 34 0 2 := Z 2 1 4 (V p230) p439
lemma p441 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma p442 : Aug 2 5 6 1 6 5 2 := Z 2 0 1 (V p200) (V p281)
lemma p443 : Aug 2 6 6 1 6 3 5 := Z 5 0 1 (V (U p441)) (V p442)
lemma p444 : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V (U p9)) (V p13)
lemma p445 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 (V (U p9)) p444
lemma p446 : Aug 2 5 6 1 12 5 0 := Z 0 0 1 (V (U p310)) (V p445)
lemma p447 : Aug 2 6 6 1 15 0 5 := Z 5 0 1 (V (U p120)) (V p446)
lemma p448 : Aug 3 4 4 2 6 1 2 := Z 2 0 2 (V (U p206)) (V (U p5))
lemma p449 : Aug 4 4 4 2 1 4 6 := Z 6 0 2 (V (U p113)) (V (U p448))
lemma p450 : Aug 4 4 6 3 6 9 0 := Z 0 1 2 (V (U p280)) (V (U p449))
lemma p451 : Aug 4 6 6 5 11 1 4 := Z 4 2 3 (V (U p167)) (V (U p450))
lemma p452 : Aug 6 6 6 6 1 9 10 := Z 10 1 5 (V (U p447)) (V (U p451))
lemma p453 : Aug 6 6 8 7 13 14 0 := Z 0 1 6 (V (U p443)) (U (V (U p452)))
lemma p454 : Aug 6 8 9 10 22 0 10 := Z 10 3 7 (V (U p400)) (V (U p453))
lemma p455 : Aug 6 8 12 13 30 0 7 := Z 7 3 10 (V (U p400)) p454
lemma p456 : Aug 6 6 8 7 12 15 0 := Z 0 1 6 (V (U p443)) (V (U p452))
lemma p457 : Aug 2 4 6 1 5 4 2 := Z 2 0 1 (V p164) (V p280)
lemma p458 : Aug 2 6 6 2 6 3 3 := Z 3 1 1 (V p242) (V p457)
lemma p459 : Aug 2 6 6 1 15 1 4 := Z 4 0 1 (V (U p238)) (V p232)
lemma p460 : Aug 6 6 6 6 2 8 10 := Z 10 1 5 (V (U p459)) (V (U p451))
lemma p461 : Aug 6 6 8 8 11 13 0 := Z 0 2 6 (V (U p458)) (V (U p460))
lemma p462 : Aug 6 8 12 15 28 0 4 := Z 4 7 8 (V (U p456)) (V (U p461))
lemma p463 : Aug 8 12 12 28 0 11 15 := Z 15 13 15 (V (U p455)) (V (U p462))
lemma p464 : Aug 8 12 14 33 0 17 6 := Z 6 5 28 (V (U p440)) (V p463)
lemma p465 : Aug 8 14 14 35 0 12 15 := Z 15 2 33 (V (U p426)) (V p464)
lemma p466 : Aug 8 14 16 38 0 20 9 := Z 9 3 35 (V (U p413)) (V p465)
lemma p467 : Aug 8 16 16 40 0 15 18 := Z 18 2 38 (V (U p428)) (V p466)
lemma p468 : Aug 8 16 18 43 0 23 12 := Z 12 3 40 (V (U p415)) (V p467)
lemma p469 : Aug 8 18 18 48 0 14 18 := Z 18 5 43 (V (U p406)) (V p468)
lemma p470 : Aug 8 18 21 56 0 21 6 := Z 6 8 48 (V (U p404)) (V p469)
lemma p471 : Aug 8 21 21 63 0 10 14 := Z 14 7 56 (V (U p385)) (V p470)
lemma p472 : Aug 8 21 24 72 0 16 1 := Z 1 9 63 (V (U p405)) (V p471)
lemma p473 : Aug 8 24 24 80 0 4 8 := Z 8 8 72 (V (U p386)) (V p472)
lemma p474 : Aug 8 24 26 84 0 12 0 := Z 0 4 80 (V (U p371)) (V p473)
lemma p475 : Aug 8 26 26 91 0 0 5 := Z 5 7 84 (V (U p347)) (V p474)
lemma p476 : Aug 8 26 28 91 0 14 0 := Z 0 0 91 (V (U p346)) (V p475)
lemma p477 : Aug 8 28 28 98 0 0 7 := Z 7 7 91 (V (U p326)) (V p476)
lemma p478 : Aug 8 28 30 105 0 0 0 := Z 0 7 98 (V (U p326)) p477
lemma p479 : M 1 4 4 0 4 0 0 1 0 0 0 := P (by decide)
lemma p480 : M 2 2 1 0 0 0 2 1 1 0 0 := R (by decide)
lemma p481 : M 2 2 2 0 0 0 2 1 1 0 0 := K 2 0 0 p480 p44
lemma p482 : M 2 2 4 0 0 2 2 1 1 0 0 := K 2 0 0 p481 (N 1 1 0 2 p51)
lemma p483 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V p10) (V p10)
lemma p484 : M 2 4 4 0 4 2 3 1 1 0 0 := J 2 0 0 p482 (N 1 1 2 0 (U p483))
lemma p485 : M 2 2 1 0 0 0 2 1 3 0 0 := R (by decide)
lemma p486 : M 2 2 1 0 0 0 2 1 3 0 1 := R (by decide)
lemma p487 : M 2 2 2 0 0 0 2 1 3 0 0 := K 2 0 0 p485 p486
lemma p488 : M 2 2 4 0 1 1 2 1 3 0 0 := K 2 0 0 p487 (N 1 3 0 2 p10)
lemma p489 : M 2 4 4 0 4 1 4 1 3 0 0 := J 1 0 0 p488 (N 1 3 2 0 (U p309))
lemma p490 : M 4 4 4 0 4 3 7 1 1 0 0 := I 4 0 0 p484 p489
lemma p491 : M 5 4 4 0 4 3 7 1 0 0 0 := I 4 0 0 p479 p490
lemma p492 : M 1 4 4 0 8 0 0 1 0 0 4 := P (by decide)
lemma p493 : Aug 3 4 4 2 6 0 3 := Z 3 1 1 (V (U p13)) (V (U p13))
lemma p494 : Aug 4 4 4 2 0 5 6 := Z 6 0 2 (V (U p113)) (V (U p493))
lemma p495 : M 5 4 4 2 6 0 5 1 0 0 4 := I 6 0 2 p492 (N 1 1 0 4 (U (V p494)))
lemma p496 : M 5 4 8 2 10 3 5 1 0 0 0 := K 5 0 2 p491 p495
lemma p497 : M 1 2 4 0 4 0 0 1 0 4 0 := P (by decide)
lemma p498 : M 2 2 4 0 4 0 1 1 0 4 0 := I 4 0 0 p497 (N 1 1 4 0 p279)
lemma p499 : M 1 2 4 0 4 0 0 1 0 6 0 := P (by decide)
lemma p500 : M 2 2 4 0 4 0 1 1 0 6 0 := I 4 0 0 p499 (N 1 1 6 0 p279)
lemma p501 : M 2 4 4 0 8 0 2 1 0 4 0 := J 0 0 0 p498 p500
lemma p502 : M 5 4 4 2 6 1 4 1 0 4 0 := I 6 0 2 p501 (N 1 2 4 0 p448)
lemma p503 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma p504 : Aug 2 4 4 0 10 0 3 := Z 3 0 0 (V (U p236)) (V (U p236))
lemma p505 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U p185) (U p483)
lemma p506 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U p185)) (V p505)
lemma p507 : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U p504)) (V (U p506))
lemma p508 : Aug 4 4 5 1 1 5 9 := Z 9 1 0 (V (U p503)) p507
lemma p509 : M 5 4 8 3 15 2 3 1 0 4 0 := K 3 2 1 p502 (N 1 0 4 4 (U (V p508)))
lemma p510 : M 5 8 8 5 25 0 8 1 0 0 0 := J 0 2 3 p496 p509
lemma p511 : M 3 2 1 0 0 0 3 1 5 0 0 := R (by decide)
lemma p512 : M 3 2 1 0 0 0 3 1 5 0 1 := R (by decide)
lemma p513 : M 3 2 2 0 0 0 3 1 5 0 0 := K 3 0 0 p511 p512
lemma p514 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U p1)) p51
lemma p515 : M 3 2 4 0 2 0 3 1 5 0 0 := K 3 0 0 p513 (N 1 5 0 2 (U (V p514)))
lemma p516 : Aug 2 3 3 0 0 3 3 := Z 3 0 0 (V (U p190)) (V p514)
lemma p517 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 (V (U p190)) p516
lemma p518 : M 3 4 4 0 6 0 6 1 5 0 0 := J 0 0 0 p515 (N 1 5 2 0 (U p517))
lemma p519 : M 3 2 1 0 0 0 3 1 8 0 0 := R (by decide)
lemma p520 : M 3 2 1 0 0 0 3 1 8 0 1 := R (by decide)
lemma p521 : M 3 2 2 0 0 0 3 1 8 0 0 := K 3 0 0 p519 p520
lemma p522 : M 3 2 4 0 2 0 3 1 8 0 0 := K 3 0 0 p521 (N 1 8 0 2 (U (V p514)))
lemma p523 : M 3 4 4 0 6 0 6 1 8 0 0 := J 0 0 0 p522 (N 1 8 2 0 (U p517))
lemma p524 : M 6 4 4 0 6 0 12 1 5 0 0 := I 6 0 0 p518 p523
lemma p525 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma p526 : Aug 2 3 3 0 6 0 2 := Z 2 0 0 (V (U p60)) (V (U p52))
lemma p527 : Aug 3 3 3 0 0 3 6 := Z 6 0 0 (V (U p91)) (V (U p526))
lemma p528 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (U (V (U p525))) (V (U p527))
lemma p529 : Aug 3 4 4 0 8 0 6 := Z 6 0 0 (V (U p18)) (V p528)
lemma p530 : Aug 4 4 4 0 0 8 8 := Z 8 0 0 (V (U p113)) (V (U p529))
lemma p531 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U p113)) p530
lemma p532 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U p113)) p531
lemma p533 : M 6 4 8 0 14 0 12 1 5 0 0 := K 12 0 0 p524 (N 1 5 0 4 (U (V p532)))
lemma p534 : Aug 1 4 6 0 12 0 2 := matrix_leaf (by decide)
lemma p535 : Aug 1 4 5 0 10 0 2 := matrix_leaf (by decide)
lemma p536 : Aug 4 5 5 0 0 10 10 := Z 10 0 0 (V (U p535)) (V p531)
lemma p537 : Aug 4 5 6 0 0 12 10 := Z 10 0 0 (V (U p535)) p536
lemma p538 : Aug 4 6 6 0 0 12 12 := Z 12 0 0 (V (U p534)) (V p537)
lemma p539 : Aug 4 6 7 0 0 14 12 := Z 12 0 0 (V (U p534)) p538
lemma p540 : Aug 4 6 8 0 0 16 12 := Z 12 0 0 (V (U p534)) p539
lemma p541 : M 6 8 8 0 30 0 24 1 5 0 0 := J 0 0 0 p533 (N 1 5 4 0 (U p540))
lemma p542 : M 11 8 8 5 25 0 32 1 0 0 0 := I 25 5 0 p510 p541
lemma p543 : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma p544 : M 2 2 2 0 0 0 2 1 0 0 8 := I 0 0 0 p543 (N 1 1 0 8 p50)
lemma p545 : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma p546 : M 2 2 2 0 0 0 2 1 0 0 10 := I 0 0 0 p545 (N 1 1 0 10 p50)
lemma p547 : M 2 2 4 0 0 0 2 1 0 0 8 := K 2 0 0 p544 p546
lemma p548 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma p549 : Aug 2 2 2 0 0 0 4 := Z 4 0 0 (V (U p548)) (V (U p548))
lemma p550 : Aug 2 2 3 0 0 6 0 := Z 0 0 0 (V (U p50)) (V p549)
lemma p551 : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V (U p50)) p550
lemma p552 : M 2 4 4 0 8 0 2 1 0 0 8 := J 0 0 0 p547 (N 1 0 2 8 (U p551))
lemma p553 : M 5 4 4 2 6 2 3 1 0 0 8 := I 6 0 2 p552 (N 1 2 0 8 (V p448))
lemma p554 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma p555 : Aug 2 3 3 1 3 1 1 := Z 1 0 1 (V (U p60)) (V p4)
lemma p556 : Aug 2 3 4 1 5 1 1 := Z 1 0 1 (V (U p60)) p555
lemma p557 : Aug 2 4 4 1 8 1 1 := Z 1 0 1 (V (U p185)) (V p556)
lemma p558 : Aug 4 4 4 2 2 2 7 := Z 7 1 1 (V (U p557)) (V (U p557))
lemma p559 : Aug 4 4 5 2 2 10 2 := Z 2 0 2 (V (U p554)) (V p558)
lemma p560 : M 5 8 4 4 8 0 13 1 0 0 8 := J 0 2 2 p553 (N 1 0 4 8 (U (V p559)))
lemma p561 : M 1 4 5 0 10 0 0 1 0 0 12 := P (by decide)
lemma p562 : Aug 2 3 3 3 0 0 0 := Z 0 1 2 (V (U p19)) (V p61)
lemma p563 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U p287)) (V (U p562))
lemma p564 : Aug 3 4 4 3 3 0 3 := Z 3 0 3 (V (U p18)) (V p563)
lemma p565 : Aug 4 4 5 5 0 5 1 := Z 1 2 3 (V (U p14)) (V (U p564))
lemma p566 : M 5 4 5 5 5 0 1 1 0 0 12 := I 5 0 5 p561 (N 1 1 0 12 (U p565))
lemma p567 : Aug 2 4 4 0 8 2 2 := Z 2 0 0 (V (U p185)) (V p78)
lemma p568 : Aug 2 4 5 0 11 2 2 := Z 2 0 0 (V (U p185)) p567
lemma p569 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma p570 : Aug 3 3 3 0 3 3 3 := Z 3 0 0 (V (U p100)) (U (V (U p287)))
lemma p571 : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U p100)) p570
lemma p572 : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U p569)) (V (U p571))
lemma p573 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U p569)) p572
lemma p574 : Aug 4 5 5 0 5 5 11 := Z 11 0 0 (V (U p568)) (V (U p573))
lemma p575 : M 5 8 5 5 10 0 12 1 0 0 12 := J 0 5 0 p566 (N 1 0 4 12 (U p574))
lemma p576 : M 5 8 9 9 18 0 8 1 0 0 8 := K 8 4 5 p560 p575
lemma p577 : Aug 2 3 5 2 3 1 1 := Z 1 1 1 (V (U p19)) p191
lemma p578 : Aug 2 3 6 2 3 2 1 := Z 1 0 2 (V (U p190)) p577
lemma p579 : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U p11)) (V p287)
lemma p580 : Aug 3 5 5 3 9 1 2 := Z 2 0 3 (V (U p579)) (V (U p133))
lemma p581 : Aug 3 5 6 3 9 3 2 := Z 2 0 3 (V (U p98)) p580
lemma p582 : Aug 3 6 6 3 13 2 3 := Z 3 0 3 (V (U p144)) (V p581)
lemma p583 : Aug 3 6 8 5 15 4 0 := Z 0 2 3 (V (U p578)) (V p582)
lemma p584 : Aug 2 4 5 3 4 0 1 := Z 1 1 2 (V (U p8)) p14
lemma p585 : Aug 4 4 4 2 2 4 5 := Z 5 1 1 (V (U p166)) (V (U p166))
lemma p586 : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U p554)) (U (V (U p585)))
lemma p587 : Aug 4 5 6 5 7 3 2 := Z 2 3 2 (V (U p584)) (V (U p586))
lemma p588 : Aug 4 6 6 5 11 2 3 := Z 3 0 5 (V (U p35)) (V p587)
lemma p589 : Aug 6 6 6 6 4 6 10 := Z 10 1 5 (V (U p459)) (U (V (U p588)))
lemma p590 : Aug 6 6 8 10 8 10 0 := Z 0 4 6 (U (V (U p156))) (V (U p589))
lemma p591 : Aug 6 8 9 15 12 0 5 := Z 5 5 10 (V (U p583)) (V p590)
lemma p592 : M 11 8 9 24 3 0 13 1 0 0 8 := I 3 9 15 p576 (N 1 5 0 8 p591)
lemma p593 : M 11 8 17 29 28 0 8 1 0 0 0 := K 8 5 24 p542 p592
lemma p594 : M 2 2 1 0 0 0 2 1 11 0 0 := R (by decide)
lemma p595 : M 2 2 1 0 0 0 2 1 11 0 1 := R (by decide)
lemma p596 : M 2 2 2 0 0 0 2 1 11 0 0 := K 2 0 0 p594 p595
lemma p597 : M 2 2 4 1 1 0 1 1 11 0 0 := K 1 0 1 p596 (N 1 11 0 2 (U p3))
lemma p598 : M 2 4 4 1 4 0 3 1 11 0 0 := J 0 1 0 p597 (N 1 11 2 0 (U p309))
lemma p599 : M 2 2 1 0 0 0 2 1 13 0 0 := R (by decide)
lemma p600 : M 2 2 1 0 0 0 2 1 13 0 1 := R (by decide)
lemma p601 : M 2 2 2 0 0 0 2 1 13 0 0 := K 2 0 0 p599 p600
lemma p602 : M 2 2 4 1 0 1 1 1 13 0 0 := K 1 0 1 p601 (N 1 13 0 2 p3)
lemma p603 : M 2 4 4 1 4 1 2 1 13 0 0 := J 1 1 0 p602 (N 1 13 2 0 (U p483))
lemma p604 : M 2 2 1 0 0 0 2 1 15 0 0 := R (by decide)
lemma p605 : M 2 2 1 0 0 0 2 1 15 0 1 := R (by decide)
lemma p606 : M 2 2 2 0 0 0 2 1 15 0 0 := K 2 0 0 p604 p605
lemma p607 : M 2 2 4 1 1 0 1 1 15 0 0 := K 1 0 1 p606 (N 1 15 0 2 (U p3))
lemma p608 : M 2 4 4 1 4 0 3 1 15 0 0 := J 0 1 0 p607 (N 1 15 2 0 (U p309))
lemma p609 : M 4 4 4 2 3 1 5 1 13 0 0 := I 3 1 1 p603 p608
lemma p610 : M 6 4 4 3 2 1 8 1 11 0 0 := I 2 1 2 p598 p609
lemma p611 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V p164) (V (U p236))
lemma p612 : Aug 3 4 4 0 8 1 5 := X 8 0 0 p113 p611
lemma p613 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U p113)) (V (U p612))
lemma p614 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U p113)) p613
lemma p615 : Aug 4 4 6 0 1 11 8 := Z 8 0 0 (V (U p113)) p614
lemma p616 : M 6 4 8 3 10 2 8 1 11 0 0 := K 8 3 0 p610 (N 1 11 0 4 (U (V p615)))
lemma p617 : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U p236)) p611
lemma p618 : Aug 4 4 6 2 1 11 4 := Z 4 0 2 (V (U p331)) (V p449)
lemma p619 : Aug 4 6 6 2 2 7 11 := Z 11 0 2 (V (U p617)) (V p618)
lemma p620 : Aug 4 6 8 2 3 10 11 := Z 11 0 2 (V (U p617)) p619
lemma p621 : M 6 8 8 5 20 0 19 1 11 0 0 := J 0 3 2 p616 (N 1 11 4 0 (U p620))
lemma p622 : M 2 2 1 0 0 0 2 1 17 0 0 := R (by decide)
lemma p623 : M 2 2 1 0 0 0 2 1 17 0 1 := R (by decide)
lemma p624 : M 2 2 2 0 0 0 2 1 17 0 0 := K 2 0 0 p622 p623
lemma p625 : M 2 2 4 1 0 1 1 1 17 0 0 := K 1 0 1 p624 (N 1 17 0 2 p3)
lemma p626 : M 2 4 4 1 2 1 3 1 17 0 0 := J 1 1 0 p625 (N 1 17 2 0 p189)
lemma p627 : M 2 4 8 2 8 1 2 1 17 0 0 := K 2 1 1 p626 (N 1 17 0 4 p444)
lemma p628 : Aug 2 4 6 1 11 1 2 := Z 2 0 1 (V (U p236)) p166
lemma p629 : Aug 2 4 8 1 14 2 2 := Z 2 0 1 (V p164) p628
lemma p630 : M 2 8 8 3 22 0 4 1 17 0 0 := J 0 2 1 p627 (N 1 17 4 0 p629)
lemma p631 : M 2 2 1 0 0 0 2 1 19 0 0 := R (by decide)
lemma p632 : M 2 2 1 0 0 0 2 1 19 0 1 := R (by decide)
lemma p633 : M 2 2 2 0 0 0 2 1 19 0 0 := K 2 0 0 p631 p632
lemma p634 : M 2 2 4 1 1 0 1 1 19 0 0 := K 1 0 1 p633 (N 1 19 0 2 (U p3))
lemma p635 : M 2 4 4 1 4 0 3 1 19 0 0 := J 0 1 0 p634 (N 1 19 2 0 (U p309))
lemma p636 : M 2 2 1 0 0 0 2 1 21 0 0 := R (by decide)
lemma p637 : M 2 2 1 0 0 0 2 1 21 0 1 := R (by decide)
lemma p638 : M 2 2 2 0 0 0 2 1 21 0 0 := K 2 0 0 p636 p637
lemma p639 : M 2 2 4 1 0 1 1 1 21 0 0 := K 1 0 1 p638 (N 1 21 0 2 p3)
lemma p640 : M 2 4 4 1 4 1 2 1 21 0 0 := J 1 1 0 p639 (N 1 21 2 0 (U p483))
lemma p641 : M 2 2 1 0 0 0 2 1 23 0 0 := R (by decide)
lemma p642 : M 2 2 1 0 0 0 2 1 23 0 1 := R (by decide)
lemma p643 : M 2 2 2 0 0 0 2 1 23 0 0 := K 2 0 0 p641 p642
lemma p644 : M 2 2 4 1 1 0 1 1 23 0 0 := K 1 0 1 p643 (N 1 23 0 2 (U p3))
lemma p645 : M 2 4 4 1 4 0 3 1 23 0 0 := J 0 1 0 p644 (N 1 23 2 0 (U p309))
lemma p646 : M 4 4 4 2 3 1 5 1 21 0 0 := I 3 1 1 p640 p645
lemma p647 : M 6 4 4 3 2 1 8 1 19 0 0 := I 2 1 2 p635 p646
lemma p648 : M 6 4 8 3 10 2 8 1 19 0 0 := K 8 3 0 p647 (N 1 19 0 4 (U (V p615)))
lemma p649 : M 6 8 8 5 20 0 19 1 19 0 0 := J 0 3 2 p648 (N 1 19 4 0 (U p620))
lemma p650 : M 8 8 8 8 17 0 23 1 17 0 0 := I 17 3 5 p630 p649
lemma p651 : M 14 8 8 13 12 0 42 1 11 0 0 := I 12 5 8 p621 p650
lemma p652 : Aug 1 2 8 0 7 5 0 := matrix_leaf (by decide)
lemma p653 : Aug 2 8 9 3 29 0 4 := Z 4 0 3 (V (U p652)) p438
lemma p654 : Aug 1 3 8 0 12 4 0 := matrix_leaf (by decide)
lemma p655 : Aug 2 3 7 2 0 5 1 := Z 1 0 2 (V (U p190)) p378
lemma p656 : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
lemma p657 : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U p91)) p395
lemma p658 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U p100)) (V p387)
lemma p659 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U p100)) p658
lemma p660 : Aug 3 5 6 0 11 9 2 := Z 2 0 0 (V (U p657)) (V (U p659))
lemma p661 : Aug 3 6 6 0 14 2 9 := Z 9 0 0 (V (U p656)) (V p660)
lemma p662 : Aug 3 6 7 0 17 2 9 := Z 9 0 0 (V (U p656)) p661
lemma p663 : Aug 3 7 8 2 22 10 0 := Z 0 2 0 (V (U p655)) (V p662)
lemma p664 : Aug 3 8 8 2 26 0 10 := Z 10 0 2 (V (U p654)) (V p663)
lemma p665 : Aug 3 8 9 2 30 0 10 := Z 10 0 2 (V (U p654)) p664
lemma p666 : Aug 1 8 9 0 36 0 4 := matrix_leaf (by decide)
lemma p667 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V (U p279)) p280
lemma p668 : Aug 2 4 6 1 2 4 3 := Z 3 0 1 (V (U p279)) p667
lemma p669 : Aug 2 4 7 1 2 5 3 := Z 3 0 1 (V (U p279)) p668
lemma p670 : Aug 2 4 6 1 9 5 0 := Z 0 0 1 (V (U p309)) (V p444)
lemma p671 : Aug 2 4 4 0 2 3 4 := Z 4 0 0 (V (U p279)) (V p391)
lemma p672 : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V (U p279)) p671
lemma p673 : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U p18) (U p556)
lemma p674 : Aug 3 4 4 1 5 1 5 := Z 5 0 1 (V (U p18)) (V p673)
lemma p675 : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U p331)) (V (U p674))
lemma p676 : Aug 4 5 6 1 14 9 1 := Z 1 0 1 (V (U p672)) (V (U p675))
lemma p677 : Aug 4 6 7 2 19 1 8 := Z 8 1 1 (V (U p670)) (V p676)
lemma p678 : Aug 4 7 8 3 24 11 0 := Z 0 1 2 (V (U p669)) (V p677)
lemma p679 : Aug 7 8 8 6 22 0 21 := Z 21 3 3 (V (U p678)) (V (U p678))
lemma p680 : Aug 8 8 9 6 0 30 22 := Z 22 0 6 (V (U p337)) (V (U p679))
lemma p681 : Aug 8 9 9 6 0 26 30 := Z 30 0 6 (V (U p666)) (V p680)
lemma p682 : Aug 8 9 12 8 0 40 24 := Z 24 2 6 (V (U p665)) (V p681)
lemma p683 : Aug 8 9 14 11 0 44 21 := Z 21 3 8 (V (U p653)) p682
lemma p684 : M 14 8 17 24 33 0 31 1 11 0 0 := K 31 13 11 p651 (N 1 11 0 8 (U (V p683)))
lemma p685 : M 25 8 17 53 4 0 39 1 0 0 0 := I 4 29 24 p593 p684
lemma p686 : M 1 2 3 0 0 0 0 1 0 0 17 := P (by decide)
lemma p687 : M 3 2 3 0 0 3 2 1 0 0 17 := I 0 0 0 p686 (N 1 1 0 17 p514)
lemma p688 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma p689 : Aug 2 3 3 0 3 0 4 := Z 4 0 0 (V (U p688)) (V p52)
lemma p690 : M 3 4 3 0 4 3 2 1 0 0 17 := J 3 0 0 p687 (N 1 0 2 17 (U (V p689)))
lemma p691 : M 5 4 3 2 2 3 4 1 0 0 17 := I 2 0 2 p690 (N 1 3 0 17 (V p5))
lemma p692 : M 1 2 2 0 0 0 0 1 0 0 20 := P (by decide)
lemma p693 : M 2 2 2 0 0 0 2 1 0 0 20 := I 0 0 0 p692 (N 1 1 0 20 p50)
lemma p694 : M 1 2 2 0 0 0 0 1 0 0 22 := P (by decide)
lemma p695 : M 2 2 2 0 0 0 2 1 0 0 22 := I 0 0 0 p694 (N 1 1 0 22 p50)
lemma p696 : M 2 2 4 0 0 0 2 1 0 0 20 := K 2 0 0 p693 p695
lemma p697 : M 2 4 4 0 8 0 2 1 0 0 20 := J 0 0 0 p696 (N 1 0 2 20 (U p551))
lemma p698 : M 5 4 4 2 6 1 4 1 0 0 20 := I 6 0 2 p697 (N 1 2 0 20 p448)
lemma p699 : M 5 4 7 4 8 4 2 1 0 0 17 := K 2 2 2 p691 p698
lemma p700 : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U p113)) p449
lemma p701 : Aug 4 5 6 4 1 8 4 := Z 4 2 2 (V (U p15)) (V p700)
lemma p702 : Aug 4 5 7 4 4 8 4 := Z 4 0 4 (V (U p36)) p701
lemma p703 : M 5 8 7 8 16 0 6 1 0 0 17 := J 0 4 4 p699 (N 1 0 4 17 (U p702))
lemma p704 : Aug 1 7 7 0 7 0 6 := matrix_leaf (by decide)
lemma p705 : Aug 2 5 5 2 10 1 1 := Z 1 0 2 (V (U p328)) (V p577)
lemma p706 : Aug 2 5 7 3 12 2 0 := Z 0 1 2 (V p108) p705
lemma p707 : Aug 2 7 7 3 21 0 2 := Z 2 0 3 (V (U p239)) (V p706)
lemma p708 : Aug 1 5 7 0 15 4 0 := matrix_leaf (by decide)
lemma p709 : Aug 2 5 6 1 3 5 3 := Z 3 0 1 (V p310) (V p667)
lemma p710 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U p60)) p78
lemma p711 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p20) (V p20)
lemma p712 : Aug 2 3 5 1 6 0 2 := Z 2 1 0 (V (U p19)) p711
lemma p713 : Aug 3 4 5 1 2 6 4 := Y 6 0 1 (U p710) (U p712)
lemma p714 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U p667) (U p713)
lemma p715 : Aug 5 5 6 3 1 11 8 := Z 8 1 2 (V (U p434)) (V (U p714))
lemma p716 : Aug 5 6 7 4 16 11 0 := Z 0 1 3 (V (U p709)) (V (U p715))
lemma p717 : Aug 5 7 7 4 20 0 11 := Z 11 0 4 (V (U p708)) (V p716)
lemma p718 : Aug 7 7 7 7 0 13 17 := Z 17 3 4 (V (U p707)) (V (U p717))
lemma p719 : Aug 7 7 8 7 17 19 0 := Z 0 0 7 (V (U p704)) (U (V (U p718)))
lemma p720 : M 12 8 7 15 9 0 25 1 0 0 17 := I 9 8 7 p703 (N 1 5 0 17 (V p719))
lemma p721 : M 2 2 1 0 0 0 2 1 0 0 24 := R (by decide)
lemma p722 : M 1 2 2 0 0 0 0 1 0 0 25 := P (by decide)
lemma p723 : M 2 2 2 0 0 0 2 1 0 0 25 := I 0 0 0 p722 (N 1 1 0 25 p50)
lemma p724 : M 2 2 3 0 0 0 2 1 0 0 24 := K 2 0 0 p721 p723
lemma p725 : M 2 4 3 0 6 0 2 1 0 0 24 := J 0 0 0 p724 (N 1 0 2 24 (U p550))
lemma p726 : M 5 4 3 1 5 1 5 1 0 0 24 := I 5 0 1 p725 (N 1 2 0 24 (V (U p673)))
lemma p727 : M 1 4 4 0 8 0 0 1 0 0 27 := P (by decide)
lemma p728 : Aug 3 4 4 0 8 2 4 := Z 4 0 0 (V (U p206)) (V (U p206))
lemma p729 : Aug 4 4 4 0 2 6 8 := Z 8 0 0 (V (U p113)) (V (U p728))
lemma p730 : M 5 4 4 0 8 2 6 1 0 0 27 := I 8 0 0 p727 (N 1 1 0 27 (U (V p729)))
lemma p731 : M 5 4 7 1 13 3 5 1 0 0 24 := K 5 1 0 p726 p730
lemma p732 : Aug 4 4 5 3 1 7 3 := Z 3 0 3 (V (U p331)) (V (U p161))
lemma p733 : Aug 4 5 5 3 1 5 7 := Z 7 0 3 (V (U p535)) (V p732)
lemma p734 : Aug 4 5 6 3 1 7 7 := Z 7 0 3 (V (U p535)) p733
lemma p735 : Aug 4 5 7 3 1 9 7 := Z 7 0 3 (V (U p535)) p734
lemma p736 : M 5 8 7 4 22 0 12 1 0 0 24 := J 0 1 3 p731 (N 1 0 4 24 (U p735))
lemma p737 : M 12 8 7 11 15 0 29 1 0 0 24 := I 15 4 7 p736 (N 1 5 0 24 (V (U p719)))
lemma p738 : M 12 8 14 26 24 0 14 1 0 0 17 := K 14 15 11 p720 p737
lemma p739 : Aug 1 8 13 0 52 0 4 := matrix_leaf (by decide)
lemma p740 : Aug 1 8 11 0 44 0 4 := matrix_leaf (by decide)
lemma p741 : Aug 1 7 8 0 28 4 0 := matrix_leaf (by decide)
lemma p742 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma p743 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V (U p432)) p332
lemma p744 : Aug 2 6 6 0 15 0 7 := Z 7 0 0 (V p238) (V p743)
lemma p745 : Aug 2 6 7 0 21 7 0 := Z 0 0 0 (V (U p327)) (V p744)
lemma p746 : Aug 2 7 7 1 21 0 6 := Z 6 1 0 (V (U p742)) (V p745)
lemma p747 : Aug 1 5 6 0 6 0 4 := matrix_leaf (by decide)
lemma p748 : Aug 1 4 5 0 4 4 0 := matrix_leaf (by decide)
lemma p749 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma p750 : Aug 3 4 4 4 0 1 2 := Y 1 2 2 (U p22) (U p22)
lemma p751 : Aug 4 4 4 4 0 1 5 := X 0 0 4 p554 p750
lemma p752 : Aug 4 4 5 4 1 8 0 := Z 0 0 4 (V (U p554)) (V (U p751))
lemma p753 : Aug 4 5 5 4 3 0 8 := Z 8 0 4 (V (U p749)) (V p752)
lemma p754 : Aug 4 5 6 4 7 8 0 := Z 0 0 4 (V (U p748)) (V p753)
lemma p755 : Aug 5 6 6 6 12 0 5 := Z 5 2 4 (V (U p124)) (V (U p754))
lemma p756 : Aug 5 6 7 6 12 9 0 := Z 0 0 6 (V (U p747)) (V p755)
lemma p757 : Aug 5 7 7 6 16 0 9 := Z 9 0 6 (V (U p708)) (V p756)
lemma p758 : Aug 7 7 7 7 0 15 15 := Z 15 1 6 (V (U p746)) (V (U p757))
lemma p759 : Aug 7 7 8 7 15 21 0 := Z 0 0 7 (V (U p704)) (V (U p758))
lemma p760 : Aug 7 8 8 7 19 0 21 := Z 21 0 7 (V (U p741)) (V p759)
lemma p761 : Aug 8 8 9 9 0 27 17 := Z 17 2 7 (V (U p420)) (V (U p760))
lemma p762 : Aug 8 9 9 9 0 21 27 := Z 27 0 9 (V (U p666)) (V p761)
lemma p763 : Aug 8 9 10 9 0 25 27 := Z 27 0 9 (V (U p666)) p762
lemma p764 : Aug 8 10 11 11 0 33 23 := Z 23 2 9 (V (U p422)) (V p763)
lemma p765 : Aug 8 11 11 11 0 27 33 := Z 33 0 11 (V (U p740)) (V p764)
lemma p766 : Aug 8 11 12 11 0 31 33 := Z 33 0 11 (V (U p740)) p765
lemma p767 : Aug 8 12 13 13 0 39 29 := Z 29 2 11 (V (U p424)) (V p766)
lemma p768 : Aug 8 13 13 13 0 33 39 := Z 39 0 13 (V (U p739)) (V p767)
lemma p769 : Aug 8 13 14 13 0 37 39 := Z 39 0 13 (V (U p739)) p768
lemma p770 : M 25 8 14 39 11 0 53 1 0 0 17 := I 11 26 13 p738 (N 1 12 0 17 (U p769))
lemma p771 : M 25 8 31 92 15 0 0 1 0 0 0 := K 0 53 39 p685 p770
lemma p772 : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma p773 : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma p774 : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 p772 p773
lemma p775 : M 2 2 3 0 2 1 0 0 0 0 0 := K 0 0 0 p774 (N 0 0 0 2 (U (V (U p50))))
lemma p776 : M 2 4 3 0 4 1 2 0 0 0 0 := J 1 0 0 p775 (N 0 0 2 0 (U p11))
lemma p777 : M 2 2 1 0 0 0 2 0 2 0 0 := R (by decide)
lemma p778 : M 2 1 2 0 1 0 0 0 2 1 1 := Q (by decide)
lemma p779 : M 2 2 2 0 1 0 2 0 2 0 1 := J 0 0 0 (N 0 2 0 1 (U p50)) p778
lemma p780 : M 2 2 3 0 1 0 2 0 2 0 0 := K 2 0 0 p777 p779
lemma p781 : M 2 4 3 0 4 0 4 0 2 0 0 := J 0 0 0 p780 (N 0 2 2 0 (U p514))
lemma p782 : M 4 4 3 0 4 1 6 0 0 0 0 := I 4 0 0 p776 p781
lemma p783 : Aug 4 4 4 2 0 4 7 := Z 7 1 1 (V (U p312)) (V (U p312))
lemma p784 : M 4 4 7 2 11 1 4 0 0 0 0 := K 4 0 2 p782 (N 0 0 0 3 (U (V p783)))
lemma p785 : Aug 1 4 4 0 9 0 2 := matrix_leaf (by decide)
lemma p786 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U p331) (U p207)
lemma p787 : Aug 4 4 6 1 2 7 8 := Z 8 1 0 (V (U p557)) p786
lemma p788 : Aug 4 4 7 1 2 9 8 := Z 8 0 1 (V (U p785)) p787
lemma p789 : M 4 8 7 3 20 0 12 0 0 0 0 := J 0 2 1 p784 (N 0 0 4 0 (U p788))
lemma p790 : Aug 2 4 8 1 14 6 0 := Z 0 0 1 (V (U p309)) p313
lemma p791 : Aug 2 4 5 1 7 3 1 := Z 1 0 1 (V (U p185)) (V p122)
lemma p792 : Aug 2 4 6 1 10 3 1 := Z 1 0 1 (V (U p185)) p791
lemma p793 : Aug 2 3 4 1 0 3 2 := Z 2 0 1 (V (U p190)) p372
lemma p794 : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V (U p279)) (V p793)
lemma p795 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U p794)) (V (U p613))
lemma p796 : Aug 4 6 6 2 14 1 9 := Z 9 1 1 (V (U p792)) (V (U p795))
lemma p797 : Aug 4 6 8 3 18 12 0 := Z 0 1 2 (V (U p668)) (V p796)
lemma p798 : Aug 4 8 8 4 24 0 11 := Z 11 1 3 (V (U p790)) (V p797)
lemma p799 : M 4 8 15 7 44 0 8 0 0 0 0 := K 8 3 4 p789 (N 0 0 0 7 p798)
lemma p800 : Aug 4 8 10 5 30 0 10 := Z 10 1 4 (V (U p790)) p798
lemma p801 : Aug 4 8 12 6 36 0 9 := Z 9 1 5 (V (U p790)) p800
lemma p802 : Aug 4 8 14 7 42 0 8 := Z 8 1 6 (V (U p790)) p801
lemma p803 : Aug 4 8 16 8 48 0 7 := Z 7 1 7 (V (U p790)) p802
lemma p804 : M 4 8 31 15 92 0 0 0 0 0 0 := K 0 7 8 p799 (N 0 0 0 15 p803)
lemma p805 : Aug 8 29 31 109 0 0 0 := (U (combine (by decide) p771 p804))
lemma p806 : Aug 1 8 8 3 27 0 0 := matrix_leaf (by decide)
lemma p807 : Aug 1 2 8 0 5 6 0 := matrix_leaf (by decide)
lemma p808 : Aug 1 2 7 0 5 5 0 := matrix_leaf (by decide)
lemma p809 : Aug 2 4 5 2 5 3 0 := Z 0 1 1 (V (U p107)) (V p191)
lemma p810 : Aug 2 5 5 3 5 0 2 := Z 2 1 2 (V (U p431)) (V p809)
lemma p811 : Aug 2 5 6 4 5 0 1 := Z 1 1 3 (V (U p431)) p810
lemma p812 : Aug 2 5 7 5 5 0 0 := Z 0 1 4 (V (U p431)) p811
lemma p813 : Aug 2 7 7 5 14 0 0 := Z 0 0 5 (V (U p239)) (V p812)
lemma p814 : Aug 2 7 8 5 19 0 0 := Z 0 0 5 (V (U p808)) p813
lemma p815 : Aug 2 8 8 5 25 0 0 := Z 0 0 5 (V (U p807)) (V p814)
lemma p816 : Aug 2 5 6 2 3 4 2 := Z 2 1 1 (V p121) (V p667)
lemma p817 : Aug 2 6 6 2 6 2 4 := Z 4 0 2 (V (U p120)) (V p816)
lemma p818 : Aug 2 6 7 2 9 2 4 := Z 4 0 2 (V (U p120)) p817
lemma p819 : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
lemma p820 : Aug 2 5 6 3 11 1 0 := Z 0 0 3 (V (U p328)) (V p584)
lemma p821 : Aug 2 6 6 3 15 0 1 := Z 1 0 3 (V (U p28)) (V p820)
lemma p822 : Aug 2 4 4 1 4 2 2 := Z 2 0 1 (V p164) (V p107)
lemma p823 : Aug 2 4 6 2 5 3 1 := Z 1 1 1 (V p107) p822
lemma p824 : Aug 4 4 4 4 0 3 3 := Z 3 1 3 (V (U p444)) (V (U p169))
lemma p825 : Aug 4 4 5 4 3 6 0 := Z 0 0 4 (V (U p554)) (V (U p824))
lemma p826 : Aug 4 4 6 4 3 9 0 := Z 0 0 4 (V (U p554)) p825
lemma p827 : Aug 4 6 6 6 12 1 1 := Z 1 2 4 (V (U p823)) (V (U p826))
lemma p828 : Aug 6 6 6 9 1 2 9 := Z 9 3 6 (V (U p821)) (V (U p827))
lemma p829 : Aug 6 6 7 9 2 4 9 := Z 9 0 9 (V (U p819)) (U p828)
lemma p830 : Aug 6 7 8 11 6 13 0 := Z 0 2 9 (V (U p818)) (V (U p829))
lemma p831 : Aug 7 8 8 17 13 0 0 := Z 0 6 11 (V (U p221)) (V (U p830))
lemma p832 : Aug 8 8 9 22 0 0 8 := Z 8 5 17 (V (U p815)) (V (U p831))
lemma p833 : Aug 8 8 11 27 0 0 3 := Z 3 5 22 (V (U p815)) p832
lemma p834 : Aug 8 8 12 30 0 0 0 := Z 0 3 27 (V (U p806)) p833
lemma p835 : Aug 1 8 9 3 31 0 0 := matrix_leaf (by decide)
lemma p836 : Aug 2 3 6 2 5 3 0 := Z 0 0 2 (V (U p141)) p145
lemma p837 : Aug 2 3 7 2 7 3 0 := Z 0 0 2 (V (U p60)) p836
lemma p838 : Aug 2 3 8 2 9 3 0 := Z 0 0 2 (V (U p60)) p837
lemma p839 : Aug 3 3 6 3 4 4 0 := Z 0 0 3 (V (U p100)) (U p133)
lemma p840 : Aug 3 3 7 3 4 6 0 := Z 0 0 3 (V (U p100)) p839
lemma p841 : Aug 3 3 8 3 4 8 0 := Z 0 0 3 (V (U p100)) p840
lemma p842 : Aug 2 3 6 2 6 0 1 := Z 1 1 1 (V (U p19)) p712
lemma p843 : Aug 3 4 6 1 9 7 1 := Z 1 0 1 (V (U p391)) (V p674)
lemma p844 : Aug 3 6 6 3 9 2 5 := Z 5 2 1 (V (U p842)) (V p843)
lemma p845 : Aug 3 6 8 5 11 6 0 := Z 0 2 3 (V (U p578)) (V p844)
lemma p846 : Aug 3 8 9 8 15 0 3 := Z 3 3 5 (V p841) (V p845)
lemma p847 : Aug 3 8 11 10 18 0 1 := Z 1 2 8 (V (U p838)) p846
lemma p848 : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma p849 : Aug 1 4 5 1 8 0 1 := matrix_leaf (by decide)
lemma p850 : Aug 4 5 5 3 5 3 6 := Z 6 1 2 (V (U p849)) (V p586)
lemma p851 : Aug 5 5 6 6 4 7 2 := Z 2 3 3 (V (U p204)) (V (U p850))
lemma p852 : Aug 5 6 6 6 11 2 4 := Z 4 0 6 (V (U p848)) (V (U p851))
lemma p853 : Aug 5 6 8 8 15 5 0 := Z 0 2 6 (V (U p351)) (V p852)
lemma p854 : Aug 2 4 5 2 2 2 2 := Z 2 0 2 (V (U p279)) p110
lemma p855 : Aug 2 4 6 3 2 2 1 := Z 1 1 2 (V (U p8)) p854
lemma p856 : Aug 2 6 6 4 6 1 1 := Z 1 1 3 (V p229) (V p855)
lemma p857 : Aug 2 5 5 2 5 1 3 := Z 3 1 1 (V (U p431)) (V p192)
lemma p858 : Aug 3 4 5 3 6 3 0 := Z 0 0 3 (V (U p569)) (V p564)
lemma p859 : Aug 4 5 5 4 3 3 5 := Z 5 1 3 (V (U p445)) (V (U p858))
lemma p860 : Aug 5 5 6 6 4 8 1 := Z 1 2 4 (V (U p857)) (V (U p859))
lemma p861 : Aug 5 6 6 6 12 1 4 := Z 4 0 6 (V (U p848)) (V (U p860))
lemma p862 : Aug 6 6 6 6 4 4 12 := Z 12 0 6 (V (U p819)) (U (V (U p861)))
lemma p863 : Aug 6 6 8 10 5 13 0 := Z 0 4 6 (V (U p856)) (V p862)
lemma p864 : Aug 6 8 11 18 10 0 5 := Z 5 8 10 (V (U p853)) (V p863)
lemma p865 : Aug 8 9 11 28 0 0 6 := Y 0 10 18 (U p847) (U p864)
lemma p866 : Aug 8 9 12 31 0 0 3 := Z 3 3 28 (V (U p835)) p865
lemma p867 : Aug 8 9 13 34 0 0 0 := Z 0 3 31 (V (U p835)) p866
lemma p868 : Aug 2 8 13 6 41 0 0 := Z 0 0 6 (V (U p216)) p226
lemma p869 : Aug 2 8 14 6 46 0 0 := Z 0 0 6 (V (U p216)) p868
lemma p870 : Aug 2 8 15 6 51 0 0 := Z 0 0 6 (V (U p216)) p869
lemma p871 : Aug 1 8 13 0 39 0 5 := matrix_leaf (by decide)
lemma p872 : Aug 1 8 11 0 33 0 5 := matrix_leaf (by decide)
lemma p873 : Aug 1 8 9 0 27 0 5 := matrix_leaf (by decide)
lemma p874 : Aug 1 7 8 0 21 5 0 := matrix_leaf (by decide)
lemma p875 : Aug 1 5 8 0 15 5 0 := matrix_leaf (by decide)
lemma p876 : Aug 2 5 7 4 11 0 0 := Z 0 0 4 (V (U p29)) p33
lemma p877 : Aug 2 5 5 1 10 1 3 := Z 3 0 1 (V (U p29)) (V p791)
lemma p878 : Aug 4 5 5 7 4 0 0 := Z 0 2 5 (V (U p809)) (V (U p102))
lemma p879 : Aug 5 5 6 8 1 3 3 := Z 3 1 7 (V (U p877)) (V (U p878))
lemma p880 : Aug 5 6 7 11 2 4 0 := Z 0 3 8 (V (U p205)) (V p879)
lemma p881 : Aug 5 7 8 15 2 0 0 := Z 0 4 11 (V (U p876)) (V p880)
lemma p882 : Aug 5 8 8 15 7 0 0 := Z 0 0 15 (V (U p875)) (V p881)
lemma p883 : Aug 7 8 8 21 1 0 0 := X 1 6 15 p222 p882
lemma p884 : Aug 7 8 9 21 6 0 0 := Z 0 0 21 (V (U p874)) p883
lemma p885 : Aug 8 9 9 27 0 0 0 := Z 0 6 21 (V (U p223)) (V (U p884))
lemma p886 : Aug 8 9 10 27 0 5 0 := Z 0 0 27 (V (U p873)) p885
lemma p887 : Aug 8 9 11 27 0 10 0 := Z 0 0 27 (V (U p873)) p886
lemma p888 : Aug 8 11 11 33 0 0 4 := Z 4 6 27 (V (U p225)) (V p887)
lemma p889 : Aug 8 11 12 33 0 9 0 := Z 0 0 33 (V (U p872)) (V p888)
lemma p890 : Aug 8 11 13 33 0 14 0 := Z 0 0 33 (V (U p872)) p889
lemma p891 : Aug 8 13 13 39 0 0 8 := Z 8 6 33 (V (U p868)) (V p890)
lemma p892 : Aug 8 13 14 39 0 13 0 := Z 0 0 39 (V (U p871)) (V p891)
lemma p893 : Aug 8 13 15 39 0 18 0 := Z 0 0 39 (V (U p871)) p892
lemma p894 : Aug 8 15 15 45 0 0 12 := Z 12 6 39 (V (U p870)) (V p893)
lemma p895 : Aug 8 15 17 51 0 0 6 := Z 6 6 45 (V (U p870)) p894
lemma p896 : Aug 8 15 19 57 0 0 0 := Z 0 6 51 (V (U p870)) p895
lemma p897 : M 2 1 2 0 0 1 0 1 0 0 0 := Q (by decide)
lemma p898 : M 2 1 2 0 0 1 0 1 0 1 0 := Q (by decide)
lemma p899 : M 2 2 2 0 0 1 0 1 0 0 0 := J 1 0 0 p897 p898
lemma p900 : M 2 2 1 0 0 1 0 1 0 0 2 := R (by decide)
lemma p901 : M 2 2 3 0 0 2 0 1 0 0 0 := K 0 0 0 p899 p900
lemma p902 : M 2 2 1 0 0 1 0 1 0 2 0 := R (by decide)
lemma p903 : M 1 2 2 0 2 0 0 1 0 2 1 := P (by decide)
lemma p904 : M 2 2 2 0 2 1 0 1 0 2 1 := I 2 0 0 p903 (N 1 1 2 1 (V p1))
lemma p905 : M 2 2 3 0 2 2 0 1 0 2 0 := K 0 0 0 p902 p904
lemma p906 : M 2 4 3 0 2 2 0 1 0 0 0 := J 2 0 0 p901 p905
lemma p907 : M 1 4 2 0 4 0 0 1 0 0 3 := P (by decide)
lemma p908 : M 2 4 2 0 4 1 0 1 0 0 3 := I 4 0 0 p907 (N 1 1 0 3 (V p279))
lemma p909 : M 2 4 5 0 6 3 0 1 0 0 0 := K 0 0 0 p906 p908
lemma p910 : M 3 2 1 0 0 0 3 1 2 0 0 := R (by decide)
lemma p911 : M 3 2 1 0 0 0 3 1 2 0 1 := R (by decide)
lemma p912 : M 3 2 2 0 0 0 3 1 2 0 0 := K 3 0 0 p910 p911
lemma p913 : M 3 4 2 0 2 0 6 1 2 0 0 := J 0 0 0 p912 (N 1 2 2 0 (U (V p514)))
lemma p914 : M 3 4 5 1 5 1 5 1 2 0 0 := K 5 0 1 p913 (N 1 2 0 2 (V p673))
lemma p915 : M 5 4 5 1 5 4 5 1 0 0 0 := I 5 0 1 p909 p914
lemma p916 : M 1 2 2 0 0 0 0 1 0 4 0 := P (by decide)
lemma p917 : M 2 2 2 0 0 0 2 1 0 4 0 := I 0 0 0 p916 (N 1 1 4 0 p50)
lemma p918 : M 1 2 2 0 0 0 0 1 0 6 0 := P (by decide)
lemma p919 : M 2 2 2 0 0 0 2 1 0 6 0 := I 0 0 0 p918 (N 1 1 6 0 p50)
lemma p920 : M 2 4 2 0 0 0 4 1 0 4 0 := J 0 0 0 p917 p919
lemma p921 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma p922 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U p921)) (V p689)
lemma p923 : M 2 4 5 0 6 0 4 1 0 4 0 := K 4 0 0 p920 (N 1 0 4 2 (V p922))
lemma p924 : Aug 3 4 5 4 2 1 2 := Z 2 0 4 (V (U p18)) p750
lemma p925 : M 5 4 5 4 2 1 6 1 0 4 0 := I 2 0 4 p923 (N 1 2 4 0 p924)
lemma p926 : M 5 8 5 5 7 0 11 1 0 0 0 := J 0 1 4 p915 p925
lemma p927 : M 1 4 5 0 10 0 0 1 0 0 5 := P (by decide)
lemma p928 : M 5 4 5 5 5 0 1 1 0 0 5 := I 5 0 5 p927 (N 1 1 0 5 (U p565))
lemma p929 : Aug 3 4 4 0 4 4 5 := Z 5 0 0 (V (U p78)) (V (U p78))
lemma p930 : Aug 4 4 4 0 4 5 7 := X 4 0 0 p554 (V p929)
lemma p931 : Aug 4 4 5 0 5 10 4 := Z 4 0 0 (V (U p554)) (V (U p930))
lemma p932 : Aug 4 5 5 0 5 6 10 := Z 10 0 0 (V (U p535)) (V p931)
lemma p933 : M 5 8 5 5 11 0 11 1 0 0 5 := J 0 5 0 p928 (N 1 0 4 5 (U p932))
lemma p934 : M 5 8 10 10 18 0 6 1 0 0 0 := K 6 5 5 p926 p933
lemma p935 : M 3 4 2 0 2 0 6 1 5 0 0 := J 0 0 0 p513 (N 1 5 2 0 (U (V p514)))
lemma p936 : M 3 4 5 1 5 1 5 1 5 0 0 := K 5 0 1 p935 (N 1 5 0 2 (V p673))
lemma p937 : M 3 4 2 0 2 0 6 1 8 0 0 := J 0 0 0 p521 (N 1 8 2 0 (U (V p514)))
lemma p938 : M 3 4 5 1 5 1 5 1 8 0 0 := K 5 0 1 p937 (N 1 8 0 2 (V p673))
lemma p939 : M 6 4 5 2 4 2 10 1 5 0 0 := I 4 1 1 p936 p938
lemma p940 : Aug 2 4 5 0 8 1 4 := Z 4 0 0 (V (U p9)) p207
lemma p941 : Aug 4 5 6 2 2 10 6 := Z 6 0 2 (V (U p940)) (V p700)
lemma p942 : M 6 8 5 4 10 0 20 1 5 0 0 := J 0 2 2 p939 (N 1 5 4 0 (U (V p941)))
lemma p943 : Aug 2 5 6 3 3 3 1 := Z 1 1 2 (V p121) (V p854)
lemma p944 : Aug 1 5 6 0 18 0 2 := matrix_leaf (by decide)
lemma p945 : Aug 3 4 5 3 3 4 1 := Z 1 0 3 (V (U p147)) (V p161)
lemma p946 : Aug 4 5 5 3 11 1 3 := Z 3 0 3 (V (U p332)) (V (U p945))
lemma p947 : Aug 4 5 6 3 15 3 1 := Z 1 0 3 (V (U p748)) (V p946)
lemma p948 : Aug 5 5 6 3 3 15 3 := Y 15 0 3 (U p944) (U p947)
lemma p949 : Aug 5 6 7 6 18 4 0 := Z 0 3 3 (V (U p943)) (V (U p948))
lemma p950 : Aug 5 6 8 6 18 8 0 := Z 0 0 6 (V (U p747)) p949
lemma p951 : M 6 8 10 10 18 0 14 1 5 0 0 := K 14 4 6 p942 (N 1 5 0 5 (V (U p950)))
lemma p952 : M 11 8 10 20 8 0 20 1 0 0 0 := I 8 10 10 p934 p951
lemma p953 : M 2 4 2 0 4 0 2 1 0 0 10 := J 0 0 0 p546 (N 1 0 2 10 (U (V p549)))
lemma p954 : M 2 2 1 0 0 1 0 1 0 0 12 := R (by decide)
lemma p955 : M 1 2 2 0 0 0 0 1 0 0 13 := P (by decide)
lemma p956 : M 2 2 2 0 0 2 0 1 0 0 13 := I 0 0 0 p955 (N 1 1 0 13 (V p50))
lemma p957 : M 2 2 3 0 0 3 0 1 0 0 12 := K 0 0 0 p954 p956
lemma p958 : M 2 4 3 2 0 1 0 1 0 0 12 := J 1 0 2 p957 (N 1 0 2 12 p61)
lemma p959 : M 2 4 5 2 4 1 0 1 0 0 10 := K 0 0 2 p953 p958
lemma p960 : Aug 3 4 4 0 4 3 6 := Z 6 0 0 (V (U p18)) (V p658)
lemma p961 : Aug 3 4 5 0 6 3 6 := Z 6 0 0 (V (U p18)) p960
lemma p962 : M 5 4 5 2 4 4 6 1 0 0 10 := I 4 2 0 p959 (N 1 2 0 10 p961)
lemma p963 : Aug 4 4 5 3 2 6 3 := Z 3 0 3 (V (U p207)) (V (U p161))
lemma p964 : Aug 4 5 5 4 2 4 5 := Z 5 1 3 (V (U p849)) (V p963)
lemma p965 : M 5 8 5 6 9 0 10 1 0 0 10 := J 0 2 4 p962 (N 1 0 4 10 (U (V p964)))
lemma p966 : M 1 4 5 0 10 0 0 1 0 0 15 := P (by decide)
lemma p967 : M 5 4 5 5 5 0 1 1 0 0 15 := I 5 0 5 p966 (N 1 1 0 15 (U p565))
lemma p968 : M 5 8 5 5 11 0 11 1 0 0 15 := J 0 5 0 p967 (N 1 0 4 15 (U p932))
lemma p969 : M 5 8 10 11 20 0 5 1 0 0 10 := K 5 6 5 p965 p968
lemma p970 : Aug 1 6 8 0 24 4 0 := matrix_leaf (by decide)
lemma p971 : Aug 2 5 5 1 5 2 4 := Z 4 0 1 (V (U p430)) (V p192)
lemma p972 : Aug 2 5 6 1 5 3 4 := Z 4 0 1 (V (U p430)) p971
lemma p973 : Aug 2 6 7 2 7 5 2 := Z 2 1 1 (V p231) (V p972)
lemma p974 : Aug 2 4 6 2 9 1 1 := Z 1 1 1 (V (U p165)) p166
lemma p975 : Aug 2 6 6 2 18 1 1 := Z 1 0 2 (V (U p329)) (V p974)
lemma p976 : Aug 4 4 4 0 2 4 10 := Z 10 0 0 (V (U p506)) (V (U p506))
lemma p977 : Aug 4 4 5 1 2 4 9 := Z 9 1 0 (V (U p503)) p976
lemma p978 : Aug 4 5 6 2 7 12 1 := Z 1 1 1 (V (U p667)) (V (U p977))
lemma p979 : Aug 5 6 6 5 15 1 4 := Z 4 3 2 (V (U p112)) (V (U p978))
lemma p980 : Aug 6 6 7 7 2 5 13 := Z 13 2 5 (V (U p975)) (V (U p979))
lemma p981 : Aug 6 7 8 9 10 15 0 := Z 0 2 7 (V (U p973)) (V (U p980))
lemma p982 : Aug 6 8 8 9 14 0 15 := Z 15 0 9 (V (U p970)) (V p981)
lemma p983 : Aug 6 8 9 9 18 0 15 := Z 15 0 9 (V (U p970)) p982
lemma p984 : Aug 6 8 10 9 22 0 15 := Z 15 0 9 (V (U p970)) p983
lemma p985 : M 11 8 10 20 11 0 20 1 0 0 10 := I 11 11 9 p969 (N 1 5 0 10 p984)
lemma p986 : M 11 8 20 40 19 0 0 1 0 0 0 := K 0 20 20 p952 p985
lemma p987 : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma p988 : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma p989 : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 p987 p988
lemma p990 : M 2 4 2 0 2 0 3 0 0 0 0 := J 0 0 0 p989 (N 0 0 2 0 (U p51))
lemma p991 : Aug 2 3 4 0 4 3 2 := Z 2 0 0 (V (U p141)) p77
lemma p992 : M 2 4 5 0 6 2 3 0 0 0 0 := K 3 0 0 p990 (N 0 0 0 2 (V p991))
lemma p993 : M 3 2 1 0 0 0 3 0 2 0 0 := R (by decide)
lemma p994 : M 3 2 1 0 0 0 3 0 2 0 1 := R (by decide)
lemma p995 : M 3 2 2 0 0 0 3 0 2 0 0 := K 3 0 0 p993 p994
lemma p996 : M 3 4 2 0 2 0 6 0 2 0 0 := J 0 0 0 p995 (N 0 2 2 0 (U (V p514)))
lemma p997 : M 3 4 5 1 5 1 5 0 2 0 0 := K 5 0 1 p996 (N 0 2 0 2 (V p673))
lemma p998 : M 5 4 5 1 5 3 8 0 0 0 0 := I 5 0 1 p992 p997
lemma p999 : M 5 8 5 4 10 0 15 0 0 0 0 := J 0 1 3 p998 (N 0 0 4 0 (U p733))
lemma p1000 : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma p1001 : Aug 3 5 5 4 7 0 2 := Z 2 0 4 (V (U p99)) (V p148)
lemma p1002 : Aug 5 5 5 5 0 6 6 := Z 6 1 4 (V (U p434)) (V (U p1001))
lemma p1003 : Aug 5 5 6 5 6 10 0 := Z 0 0 5 (V (U p1000)) (V (U p1002))
lemma p1004 : Aug 5 5 7 5 10 10 0 := Z 0 0 5 (V (U p1000)) (U p1003)
lemma p1005 : Aug 5 5 8 5 10 14 0 := Z 0 0 5 (V (U p1000)) p1004
lemma p1006 : M 5 8 10 9 20 0 10 0 0 0 0 := K 10 4 5 p999 (N 0 0 0 5 (V p1005))
lemma p1007 : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma p1008 : Aug 2 5 7 2 13 4 0 := Z 0 0 2 (V (U p1007)) p124
lemma p1009 : Aug 2 5 8 2 17 4 0 := Z 0 0 2 (V (U p1007)) p1008
lemma p1010 : Aug 5 6 8 6 12 13 0 := Z 0 0 6 (V (U p747)) p756
lemma p1011 : Aug 5 8 8 8 16 0 11 := Z 11 2 6 (V (U p1009)) (V p1010)
lemma p1012 : Aug 5 8 10 10 20 0 9 := Z 9 2 8 (V (U p1009)) p1011
lemma p1013 : M 5 8 20 19 40 0 0 0 0 0 0 := K 0 9 10 p1006 (N 0 0 0 10 p1012)
lemma p1014 : Aug 8 16 20 61 0 0 0 := (U (combine (by decide) p986 p1013))
lemma p1015 : Aug 2 2 7 1 3 3 1 := Z 1 0 1 (V (U p1)) (U p231)
lemma p1016 : Aug 2 6 6 3 6 1 3 := Z 3 1 2 (V (U p119)) (V p351)
lemma p1017 : Aug 2 6 7 3 9 1 3 := Z 3 0 3 (V (U p120)) p1016
lemma p1018 : Aug 2 7 8 4 12 4 0 := Z 0 1 3 (V p1015) (V p1017)
lemma p1019 : Aug 6 6 6 9 0 3 9 := Z 9 0 9 (V (U p819)) (V (U p117))
lemma p1020 : Aug 6 6 7 9 3 3 9 := Z 9 0 9 (V (U p819)) (U p1019)
lemma p1021 : Aug 6 7 8 12 4 12 0 := Z 0 3 9 (V (U p1017)) (V p1020)
lemma p1022 : Aug 7 8 8 16 16 0 0 := Z 0 4 12 (V (U p1018)) (V (U p1021))
lemma p1023 : Aug 8 8 14 32 0 0 0 := Z 0 16 16 (V (U p1022)) (V (U p1022))
lemma p1024 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V (U p190)) p191
lemma p1025 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U p21)) (V (U p21))
lemma p1026 : Aug 3 4 4 2 2 2 4 := Z 4 0 2 (V (U p18)) (V p1025)
lemma p1027 : Aug 3 4 5 2 4 2 4 := Z 4 0 2 (V (U p18)) p1026
lemma p1028 : Aug 3 5 6 3 6 6 1 := Z 1 1 2 (V (U p1024)) (V p1027)
lemma p1029 : Aug 3 5 8 4 8 8 0 := Z 0 1 3 (V (U p1024)) p1028
lemma p1030 : Aug 5 6 6 6 12 2 3 := Z 3 4 2 (V (U p811)) (V (U p978))
lemma p1031 : Aug 5 6 8 8 16 4 0 := Z 0 2 6 (V (U p351)) (V p1030)
lemma p1032 : Aug 5 8 9 12 24 0 0 := Z 0 4 8 (V (U p1029)) (V p1031)
lemma p1033 : Aug 8 9 10 24 0 0 12 := Z 12 12 12 (V (U p1032)) (V (U p1032))
lemma p1034 : Aug 8 9 15 36 0 0 0 := Z 0 12 24 (V (U p1032)) p1033
lemma p1035 : Aug 2 3 6 1 3 5 1 := Z 1 0 1 (V p11) p109
lemma p1036 : Aug 2 3 8 2 4 6 0 := Z 0 1 1 (V p4) p1035
lemma p1037 : Aug 2 3 9 2 6 6 0 := Z 0 0 2 (V (U p60)) p1036
lemma p1038 : Aug 2 3 10 2 8 6 0 := Z 0 0 2 (V (U p60)) p1037
lemma p1039 : Aug 1 3 8 0 8 0 2 := matrix_leaf (by decide)
lemma p1040 : Aug 3 3 5 3 3 3 0 := Z 0 0 3 (V (U p100)) (U p563)
lemma p1041 : Aug 3 3 6 3 3 5 0 := Z 0 0 3 (V (U p100)) p1040
lemma p1042 : Aug 3 3 7 3 5 5 0 := Z 0 0 3 (V (U p100)) (U p1041)
lemma p1043 : Aug 3 3 8 3 5 7 0 := Z 0 0 3 (V (U p100)) p1042
lemma p1044 : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma p1045 : Aug 3 3 4 1 2 6 1 := Y 6 1 0 (U p1044) (U p505)
lemma p1046 : Aug 3 4 4 1 9 1 2 := Z 2 0 1 (V (U p569)) (V (U p1045))
lemma p1047 : Aug 3 4 6 1 13 4 1 := Z 1 0 1 (V (U p391)) (V p1046)
lemma p1048 : Aug 3 6 6 3 15 2 2 := Z 2 2 1 (V (U p578)) (V p1047)
lemma p1049 : Aug 3 6 8 5 17 3 0 := Z 0 2 3 (V (U p578)) p1048
lemma p1050 : Aug 3 8 9 8 24 0 0 := Z 0 3 5 (V (U p1043)) (V p1049)
lemma p1051 : Aug 3 8 10 8 24 2 0 := Z 0 0 8 (V (U p1039)) p1050
lemma p1052 : Aug 3 10 10 10 30 0 0 := Z 0 2 8 (V (U p1038)) (V p1051)
lemma p1053 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma p1054 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma p1055 : Aug 2 6 7 4 6 1 2 := Z 2 1 3 (V (U p119)) p1016
lemma p1056 : Aug 2 7 8 5 8 3 0 := Z 0 1 4 (V p350) (V p1055)
lemma p1057 : Aug 2 8 8 6 8 0 2 := Z 2 1 5 (V (U p349)) (V p1056)
lemma p1058 : Aug 2 8 9 6 13 2 0 := Z 0 0 6 (V (U p216)) (V p1057)
lemma p1059 : Aug 2 9 9 6 18 0 2 := Z 2 0 6 (V (U p1054)) (V p1058)
lemma p1060 : Aug 2 9 10 6 24 2 0 := Z 0 0 6 (V (U p1053)) (V p1059)
lemma p1061 : Aug 1 8 9 0 24 6 0 := matrix_leaf (by decide)
lemma p1062 : Aug 2 6 6 3 12 1 1 := Z 1 0 3 (V (U p28)) (V p205)
lemma p1063 : Aug 4 4 5 4 4 5 0 := Z 0 0 4 (V (U p554)) (U (V (U p114)))
lemma p1064 : Aug 4 4 6 4 5 7 0 := Z 0 0 4 (V (U p554)) (U p1063)
lemma p1065 : Aug 4 6 6 6 9 1 3 := Z 3 2 4 (V (U p167)) (V (U p1064))
lemma p1066 : Aug 6 6 6 9 2 4 6 := Z 6 3 6 (V (U p1062)) (V (U p1065))
lemma p1067 : Aug 6 6 8 11 5 10 0 := Z 0 2 9 (V (U p352)) (V (U p1066))
lemma p1068 : Aug 6 8 9 16 16 0 0 := Z 0 5 11 (V (U p845)) (V (U p1067))
lemma p1069 : Aug 8 9 9 24 0 0 8 := Z 8 8 16 (V (U p1050)) (V (U p1068))
lemma p1070 : Aug 8 9 10 24 6 8 0 := Z 0 0 24 (V (U p1061)) (V p1069)
lemma p1071 : Aug 9 10 10 30 10 0 0 := Z 0 6 24 (V (U p1060)) (V (U p1070))
lemma p1072 : Aug 10 10 12 40 0 0 0 := Z 0 10 30 (V (U p1052)) (V (U p1071))
lemma p1073 : Aug 1 2 10 1 6 3 0 := matrix_leaf (by decide)
lemma p1074 : Aug 2 2 10 1 6 8 0 := Z 0 0 1 (V p10) p230
lemma p1075 : Aug 2 2 6 1 3 5 0 := Z 0 0 1 (V p10) p165
lemma p1076 : Aug 2 2 8 1 4 7 0 := Z 0 0 1 (V p10) p1075
lemma p1077 : Aug 2 6 6 3 9 1 2 := Z 2 1 2 (V p229) (V p823)
lemma p1078 : Aug 2 6 7 3 13 2 1 := Z 1 0 3 (V (U p28)) (V p1077)
lemma p1079 : Aug 2 7 8 4 15 2 1 := Z 1 1 3 (V p350) (V p1078)
lemma p1080 : Aug 2 8 8 4 20 1 2 := Z 2 0 4 (V (U p216)) (V p1079)
lemma p1081 : Aug 2 8 10 5 27 2 0 := Z 0 1 4 (V (U p1076)) (V p1080)
lemma p1082 : Aug 2 10 10 6 35 0 1 := Z 1 1 5 (V (U p1074)) (V p1081)
lemma p1083 : Aug 2 10 11 7 38 0 0 := Z 0 1 6 (V (U p1073)) p1082
lemma p1084 : Aug 1 2 9 1 7 1 0 := matrix_leaf (by decide)
lemma p1085 : Aug 2 8 8 5 12 0 3 := Z 3 1 4 (V (U p349)) (V p1018)
lemma p1086 : Aug 2 8 9 5 18 3 0 := Z 0 0 5 (V (U p807)) (V p1085)
lemma p1087 : Aug 2 9 9 6 19 0 2 := Z 2 1 5 (V (U p1084)) (V p1086)
lemma p1088 : Aug 2 9 10 6 25 2 0 := Z 0 0 6 (V (U p1053)) (V p1087)
lemma p1089 : Aug 1 2 9 1 6 2 0 := matrix_leaf (by decide)
lemma p1090 : Aug 2 6 6 3 6 2 2 := Z 2 1 2 (V p242) (V p823)
lemma p1091 : Aug 2 6 8 4 7 3 1 := Z 1 1 3 (V p242) p1090
lemma p1092 : Aug 2 8 8 5 12 1 2 := Z 2 1 4 (V p230) (V p1091)
lemma p1093 : Aug 2 8 9 5 17 2 1 := Z 1 0 5 (V (U p216)) (V p1092)
lemma p1094 : Aug 2 9 9 6 19 1 1 := Z 1 1 5 (V (U p1089)) (V p1093)
lemma p1095 : Aug 2 8 8 5 20 0 1 := Z 1 0 5 (V (U p216)) (V p241)
lemma p1096 : Aug 2 8 9 5 25 0 1 := Z 1 0 5 (V (U p216)) p1095
lemma p1097 : Aug 2 6 6 1 9 2 5 := Z 5 0 1 (V (U p120)) (V p442)
lemma p1098 : Aug 2 6 7 1 12 2 5 := Z 5 0 1 (V (U p120)) p1097
lemma p1099 : Aug 2 7 8 2 16 6 1 := Z 1 1 1 (V (U p350)) (V p1098)
lemma p1100 : Aug 2 5 5 1 10 2 2 := Z 2 0 1 (V (U p328)) (V p1024)
lemma p1101 : Aug 2 5 7 2 12 3 1 := Z 1 1 1 (V p108) p1100
lemma p1102 : Aug 2 7 7 3 14 2 2 := Z 2 1 2 (V p350) (V p1101)
lemma p1103 : Aug 2 4 4 2 4 1 1 := Z 1 1 1 (V p107) (V (U p165))
lemma p1104 : Aug 2 4 6 3 5 2 0 := Z 0 1 2 (V p107) p1103
lemma p1105 : Aug 2 6 6 4 9 0 1 := Z 1 1 3 (V p229) (V p1104)
lemma p1106 : Aug 2 6 7 4 13 1 0 := Z 0 0 4 (V (U p28)) (V p1105)
lemma p1107 : Aug 2 5 5 1 5 3 3 := Z 3 0 1 (V (U p29)) (V p667)
lemma p1108 : Aug 2 5 6 1 8 3 3 := Z 3 0 1 (V (U p29)) p1107
lemma p1109 : Aug 3 4 4 1 1 4 5 := Z 5 0 1 (V (U p711)) (V (U p556))
lemma p1110 : Aug 4 4 5 1 7 9 1 := Z 1 0 1 (V (U p671)) (V (U p1109))
lemma p1111 : Aug 4 5 5 1 7 3 9 := Z 9 0 1 (V (U p535)) (V p1110)
lemma p1112 : Aug 5 5 6 4 5 9 4 := Z 4 3 1 (U (V (U p810))) (V (U p1111))
lemma p1113 : Aug 5 6 7 5 12 7 4 := Z 4 1 4 (V (U p1108)) (V (U p1112))
lemma p1114 : Aug 6 7 7 9 8 4 8 := Z 8 4 5 (V (U p1106)) (V (U p1113))
lemma p1115 : Aug 7 7 8 12 6 10 5 := Z 5 3 9 (V (U p1102)) (V (U p1114))
lemma p1116 : Aug 7 8 9 14 16 6 4 := Z 4 2 12 (V (U p1099)) (V (U p1115))
lemma p1117 : Aug 8 9 9 19 6 5 11 := Z 11 5 14 (V (U p1096)) (V (U p1116))
lemma p1118 : Aug 9 9 10 25 6 12 0 := Z 0 6 19 (V (U p1094)) (V (U p1117))
lemma p1119 : Aug 9 10 11 31 14 0 0 := Z 0 6 25 (V (U p1088)) (V (U p1118))
lemma p1120 : Aug 10 11 11 38 0 0 7 := Z 7 7 31 (V (U p1083)) (V (U p1119))
lemma p1121 : Aug 10 11 13 45 0 0 0 := Z 0 7 38 (V (U p1083)) p1120
lemma p1122 : M 2 3 1 0 0 0 2 1 0 0 0 := R (by decide)
lemma p1123 : M 2 1 2 0 0 0 1 1 0 0 1 := Q (by decide)
lemma p1124 : M 1 2 2 0 1 0 0 1 0 1 1 := P (by decide)
lemma p1125 : M 1 2 2 0 1 0 1 1 1 1 1 := P (by decide)
lemma p1126 : M 2 2 2 0 1 0 1 1 0 1 1 := I 1 0 0 p1124 p1125
lemma p1127 : M 2 3 2 0 1 0 2 1 0 0 1 := J 0 0 0 p1123 p1126
lemma p1128 : M 2 3 3 0 1 0 2 1 0 0 0 := K 2 0 0 p1122 p1127
lemma p1129 : M 2 1 3 0 1 2 0 1 2 0 0 := Q (by decide)
lemma p1130 : M 2 2 1 0 0 0 2 1 2 1 1 := R (by decide)
lemma p1131 : M 2 2 2 0 0 1 2 1 2 1 1 := K 2 0 0 p1130 (N 1 2 1 2 (V (U p1)))
lemma p1132 : M 2 2 3 0 0 2 2 1 2 1 0 := K 2 0 0 (N 1 2 1 0 (V (U p1))) p1131
lemma p1133 : M 2 3 3 0 1 2 2 1 2 0 0 := J 2 0 0 p1129 p1132
lemma p1134 : M 4 3 3 0 1 2 4 1 0 0 0 := I 1 0 0 p1128 p1133
lemma p1135 : M 4 3 1 0 0 2 4 1 0 0 3 := R (by decide)
lemma p1136 : M 4 3 4 0 1 4 4 1 0 0 0 := K 4 0 0 p1134 p1135
lemma p1137 : M 1 2 2 0 0 0 0 1 0 3 0 := P (by decide)
lemma p1138 : M 2 2 2 0 0 0 2 1 0 3 0 := I 0 0 0 p1137 (N 1 1 3 0 p50)
lemma p1139 : M 2 2 4 1 1 0 1 1 0 3 0 := K 1 0 1 p1138 (N 1 0 3 2 (U p3))
lemma p1140 : M 4 2 4 2 0 2 2 1 0 3 0 := I 0 1 1 p1139 (N 1 2 3 0 p107)
lemma p1141 : M 4 5 4 2 1 2 6 1 0 0 0 := J 2 0 2 p1136 p1140
lemma p1142 : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma p1143 : M 2 2 2 0 0 0 2 1 0 0 4 := I 0 0 0 p1142 (N 1 1 0 4 p50)
lemma p1144 : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma p1145 : M 2 2 2 0 0 0 2 1 0 0 6 := I 0 0 0 p1144 (N 1 1 0 6 p50)
lemma p1146 : M 2 2 4 0 0 0 2 1 0 0 4 := K 2 0 0 p1143 p1145
lemma p1147 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 (V (U p1)) p514
lemma p1148 : M 4 2 4 0 0 4 4 1 0 0 4 := I 0 0 0 p1146 (N 1 2 0 4 p1147)
lemma p1149 : M 4 5 4 0 5 4 8 1 0 0 4 := J 4 0 0 p1148 (N 1 0 2 4 (U (V p929)))
lemma p1150 : M 4 5 8 2 6 6 6 1 0 0 0 := K 6 2 0 p1141 p1149
lemma p1151 : M 2 2 1 0 0 0 2 1 4 0 0 := R (by decide)
lemma p1152 : M 2 2 1 0 0 0 2 1 4 0 1 := R (by decide)
lemma p1153 : M 2 2 2 0 0 1 2 1 4 0 1 := K 2 0 0 p1152 (N 1 4 0 2 (V (U p1)))
lemma p1154 : M 2 2 3 0 0 1 2 1 4 0 0 := K 2 0 0 p1151 p1153
lemma p1155 : M 2 5 3 0 3 1 5 1 4 0 0 := J 1 0 0 p1154 (N 1 4 2 0 p287)
lemma p1156 : M 1 3 3 1 2 0 0 1 6 0 0 := P (by decide)
lemma p1157 : M 2 1 3 0 1 2 0 1 7 0 0 := Q (by decide)
lemma p1158 : M 1 2 2 1 0 0 0 1 7 1 1 := P (by decide)
lemma p1159 : M 1 2 2 0 1 0 1 1 8 1 1 := P (by decide)
lemma p1160 : M 2 2 2 1 0 0 1 1 7 1 1 := I 0 1 0 p1158 p1159
lemma p1161 : M 2 2 3 2 0 0 0 1 7 1 0 := K 0 1 1 (N 1 7 1 0 (V (U p2))) p1160
lemma p1162 : M 2 3 3 2 1 0 0 1 7 0 0 := J 0 0 2 p1157 p1161
lemma p1163 : M 3 3 3 3 0 0 0 1 6 0 0 := I 0 1 2 p1156 p1162
lemma p1164 : M 3 5 3 3 0 0 4 1 6 0 0 := J 0 3 0 p1163 (N 1 6 3 0 (U p689))
lemma p1165 : M 5 5 3 3 0 1 9 1 4 0 0 := I 0 0 3 p1155 p1164
lemma p1166 : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U p113)) p729
lemma p1167 : Aug 4 5 5 0 5 8 8 := Z 8 0 0 (V (U p36)) (V p1166)
lemma p1168 : Aug 5 5 5 0 5 8 12 := X 5 0 0 p1000 p1167
lemma p1169 : M 5 5 8 3 5 9 9 1 4 0 0 := K 9 3 0 p1165 (N 1 4 0 3 p1168)
lemma p1170 : M 9 5 8 5 3 15 15 1 0 0 0 := I 3 2 3 p1150 p1169
lemma p1171 : M 1 2 2 0 0 0 0 1 0 5 0 := P (by decide)
lemma p1172 : M 2 2 2 0 0 0 2 1 0 5 0 := I 0 0 0 p1171 (N 1 1 5 0 p50)
lemma p1173 : M 2 2 4 0 1 1 2 1 0 5 0 := K 2 0 0 p1172 (N 1 0 5 2 p10)
lemma p1174 : M 4 2 4 0 1 4 4 1 0 5 0 := I 1 0 0 p1173 (N 1 2 5 0 p309)
lemma p1175 : M 1 3 4 0 6 0 0 1 0 7 0 := P (by decide)
lemma p1176 : M 4 3 4 3 3 1 0 1 0 7 0 := I 3 0 3 p1175 (N 1 1 7 0 (U p563))
lemma p1177 : M 4 5 4 3 4 1 4 1 0 5 0 := J 1 0 3 p1174 p1176
lemma p1178 : M 4 5 8 7 10 1 0 1 0 5 0 := K 0 3 4 p1177 (N 1 0 5 4 (V (U p825)))
lemma p1179 : Aug 1 2 5 0 5 3 0 := matrix_leaf (by decide)
lemma p1180 : Aug 2 5 5 1 8 1 4 := Z 4 0 1 (V (U p1179)) (V p192)
lemma p1181 : Aug 4 5 5 3 6 3 5 := Z 5 0 3 (V (U p36)) (V p208)
lemma p1182 : Aug 5 5 6 7 3 5 2 := Z 2 4 3 (V (U p32)) (V (U p1181))
lemma p1183 : Aug 5 5 8 8 4 9 1 := Z 1 1 7 (V (U p1180)) p1182
lemma p1184 : M 9 5 8 15 2 5 1 1 0 5 0 := I 2 7 8 p1178 (N 1 4 5 0 (U p1183))
lemma p1185 : M 9 10 8 20 5 0 16 1 0 0 0 := J 0 5 15 p1170 p1184
lemma p1186 : M 4 2 4 0 0 4 4 1 0 0 8 := I 0 0 0 p547 (N 1 2 0 8 p1147)
lemma p1187 : M 4 5 4 2 2 2 8 1 0 0 8 := J 2 0 2 p1186 (N 1 0 2 8 (U p1026))
lemma p1188 : M 1 2 2 0 0 0 0 1 0 0 12 := P (by decide)
lemma p1189 : M 2 2 2 0 0 0 2 1 0 0 12 := I 0 0 0 p1188 (N 1 1 0 12 p50)
lemma p1190 : M 1 2 2 0 0 0 0 1 0 0 14 := P (by decide)
lemma p1191 : M 2 2 2 0 0 0 2 1 0 0 14 := I 0 0 0 p1190 (N 1 1 0 14 p50)
lemma p1192 : M 2 2 4 0 0 0 2 1 0 0 12 := K 2 0 0 p1189 p1191
lemma p1193 : M 4 2 4 0 0 4 4 1 0 0 12 := I 0 0 0 p1192 (N 1 2 0 12 p1147)
lemma p1194 : M 4 5 4 2 2 2 8 1 0 0 12 := J 2 0 2 p1193 (N 1 0 2 12 (U p1026))
lemma p1195 : M 4 5 8 4 4 4 6 1 0 0 8 := K 6 2 2 p1187 p1194
lemma p1196 : Aug 2 4 5 1 11 1 1 := Z 1 0 1 (V (U p185)) p557
lemma p1197 : Aug 2 5 5 1 15 1 1 := Z 1 0 1 (V (U p1007)) (V p1196)
lemma p1198 : Aug 4 5 5 2 14 2 2 := Z 2 0 2 (V (U p748)) (V (U p559))
lemma p1199 : Aug 5 5 6 3 3 3 13 := Z 13 1 2 (V (U p1197)) (V (U p1198))
lemma p1200 : Aug 5 5 8 4 4 4 12 := Z 12 1 3 (V (U p1197)) p1199
lemma p1201 : M 9 5 8 8 0 8 18 1 0 0 8 := I 0 4 4 p1195 (N 1 4 0 8 p1200)
lemma p1202 : Aug 1 5 8 0 24 0 2 := matrix_leaf (by decide)
lemma p1203 : Aug 2 4 5 2 7 2 0 := Z 0 0 2 (V (U p185)) (V p14)
lemma p1204 : Aug 2 5 5 2 10 0 2 := Z 2 0 2 (V (U p29)) (V p1203)
lemma p1205 : Aug 2 5 6 2 14 2 0 := Z 0 0 2 (V (U p1007)) (V p1204)
lemma p1206 : Aug 2 5 7 2 18 2 0 := Z 0 0 2 (V (U p1007)) p1205
lemma p1207 : Aug 2 5 8 2 22 2 0 := Z 0 0 2 (V (U p1007)) p1206
lemma p1208 : Aug 4 5 5 4 8 0 4 := Z 4 0 4 (V (U p36)) (V (U p1063))
lemma p1209 : Aug 4 5 6 4 12 4 0 := Z 0 0 4 (V (U p748)) (V p1208)
lemma p1210 : Aug 5 6 6 6 6 0 10 := Z 10 2 4 (V (U p1205)) (V (U p1209))
lemma p1211 : Aug 5 6 7 6 6 14 0 := Z 0 0 6 (V (U p747)) (V p1210)
lemma p1212 : Aug 5 6 8 6 6 18 0 := Z 0 0 6 (V (U p747)) p1211
lemma p1213 : Aug 5 8 8 8 8 0 16 := Z 16 2 6 (V (U p1207)) (V p1212)
lemma p1214 : Aug 5 8 9 8 8 2 16 := Z 16 0 8 (V (U p1202)) p1213
lemma p1215 : M 9 10 8 16 16 0 20 1 0 0 8 := J 0 8 8 p1201 (N 1 0 5 8 (U (V p1214)))
lemma p1216 : M 9 10 16 36 21 0 0 1 0 0 0 := K 0 20 16 p1185 p1215
lemma p1217 : M 2 2 4 0 1 2 1 0 0 0 0 := K 1 0 0 p989 (N 0 0 0 2 (V p10))
lemma p1218 : M 2 5 4 1 4 1 3 0 0 0 0 := J 1 0 1 p1217 (N 0 0 2 0 p191)
lemma p1219 : M 3 2 4 0 0 3 3 0 2 0 0 := K 3 0 0 p995 (N 0 2 0 2 (U (V p20)))
lemma p1220 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U p21)) (V (U p555))
lemma p1221 : M 3 5 4 2 3 1 5 0 2 0 0 := J 1 0 2 p1219 (N 0 2 2 0 (U p1220))
lemma p1222 : M 5 5 4 3 2 2 8 0 0 0 0 := I 2 1 2 p1218 p1221
lemma p1223 : Aug 3 4 5 1 6 8 0 := Z 0 1 0 (V (U p793)) (V (U p293))
lemma p1224 : Aug 4 5 5 2 9 3 5 := Z 5 1 1 (V (U p123)) (V (U p1223))
lemma p1225 : M 5 5 8 5 7 5 6 0 0 0 0 := K 6 3 2 p1222 (N 0 0 0 4 (U (V (U p1224))))
lemma p1226 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma p1227 : Aug 3 4 4 2 2 1 5 := Z 5 1 1 (V (U p1044)) (V p1045)
lemma p1228 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U p569)) (V p1227)
lemma p1229 : Aug 4 5 5 5 5 2 2 := Z 2 3 2 (V (U p584)) (V (U p1228))
lemma p1230 : Aug 5 5 5 5 2 5 5 := Z 5 0 5 (V (U p1226)) (V (U p1229))
lemma p1231 : Aug 5 5 6 5 5 5 5 := Z 5 0 5 (V (U p1226)) (U p1230)
lemma p1232 : Aug 5 5 7 5 5 8 5 := Z 5 0 5 (V (U p1226)) p1231
lemma p1233 : Aug 5 5 8 5 5 11 5 := Z 5 0 5 (V (U p1226)) p1232
lemma p1234 : M 5 10 8 10 18 0 11 0 0 0 0 := J 0 5 5 p1225 (N 0 0 5 0 (U p1233))
lemma p1235 : Aug 1 5 8 0 11 6 0 := matrix_leaf (by decide)
lemma p1236 : Aug 2 5 7 2 6 4 2 := Z 2 0 2 (V (U p29)) p816
lemma p1237 : Aug 2 5 8 2 9 4 2 := Z 2 0 2 (V (U p29)) p1236
lemma p1238 : Aug 3 4 6 3 9 0 2 := Z 2 1 2 (V (U p13)) p493
lemma p1239 : Aug 3 5 6 3 14 0 2 := Y 0 0 3 (U p390) p1238
lemma p1240 : Aug 3 5 7 3 14 2 2 := Z 2 0 3 (V (U p98)) p1239
lemma p1241 : Aug 5 5 5 5 1 4 7 := Z 7 2 3 (V (U p1204)) (V (U p580))
lemma p1242 : Aug 5 5 7 6 6 11 0 := Z 0 1 5 (V (U p971)) (V (U p1241))
lemma p1243 : Aug 5 7 8 9 8 2 8 := Z 8 3 6 (V (U p1240)) (V p1242)
lemma p1244 : Aug 5 8 9 11 12 10 0 := Z 0 2 9 (V (U p1237)) (V p1243)
lemma p1245 : Aug 5 8 10 11 18 10 0 := Z 0 0 11 (V (U p1235)) p1244
lemma p1246 : M 5 10 16 21 36 0 0 0 0 0 0 := K 0 10 11 p1234 (N 0 0 0 8 (V p1245))
lemma p1247 : Aug 10 14 16 59 0 0 0 := (U (combine (by decide) p1216 p1246))
lemma p1248 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U p92)) (V p10)
lemma p1249 : Aug 2 3 3 0 2 1 4 := Z 4 0 0 (V (U p688)) (V p1248)
lemma p1250 : Aug 2 3 4 0 3 1 4 := Z 4 0 0 (V (U p688)) p1249
lemma p1251 : Aug 3 4 7 3 3 10 0 := Z 0 0 3 (V (U p1250)) p294
lemma p1252 : Aug 3 4 8 3 6 10 0 := Z 0 0 3 (V (U p569)) p1251
lemma p1253 : Aug 3 4 9 3 9 10 0 := Z 0 0 3 (V (U p569)) p1252
lemma p1254 : Aug 3 4 10 3 12 10 0 := Z 0 0 3 (V (U p569)) p1253
lemma p1255 : Aug 4 4 7 4 7 8 0 := Z 0 0 4 (V (U p554)) (U p1064)
lemma p1256 : Aug 4 4 8 4 8 10 0 := Z 0 0 4 (V (U p554)) (U p1255)
lemma p1257 : Aug 4 4 9 4 10 11 0 := Z 0 0 4 (V (U p554)) (U p1256)
lemma p1258 : Aug 4 4 10 4 11 13 0 := Z 0 0 4 (V (U p554)) (U p1257)
lemma p1259 : Aug 1 4 8 0 8 6 0 := matrix_leaf (by decide)
lemma p1260 : Aug 1 4 6 0 12 3 0 := matrix_leaf (by decide)
lemma p1261 : Aug 2 4 4 2 6 0 1 := Z 1 1 1 (V (U p165)) (V (U p165))
lemma p1262 : Aug 4 4 4 4 1 1 4 := Z 4 2 2 (U (V (U p1261))) (V (U p1261))
lemma p1263 : Aug 4 4 5 4 1 3 4 := Z 4 0 4 (V (U p113)) p1262
lemma p1264 : Aug 4 5 6 5 2 7 2 := Z 2 1 4 (V (U p123)) (V p1263)
lemma p1265 : Aug 4 6 6 5 5 2 7 := Z 7 0 5 (V (U p1260)) (V p1264)
lemma p1266 : Aug 4 6 8 7 8 8 0 := Z 0 2 5 (V (U p823)) (V p1265)
lemma p1267 : Aug 4 8 8 8 14 0 7 := Z 7 1 7 (V (U p790)) (V p1266)
lemma p1268 : Aug 4 8 9 8 20 7 0 := Z 0 0 8 (V (U p1259)) (V p1267)
lemma p1269 : Aug 4 8 10 8 26 7 0 := Z 0 0 8 (V (U p1259)) p1268
lemma p1270 : Aug 4 10 12 12 39 0 3 := Z 3 4 8 (V (U p1258)) (V p1269)
lemma p1271 : Aug 4 10 15 15 49 0 0 := Z 0 3 12 (V (U p1254)) p1270
lemma p1272 : Aug 1 10 13 1 48 0 5 := matrix_leaf (by decide)
lemma p1273 : Aug 1 2 10 0 9 6 0 := matrix_leaf (by decide)
lemma p1274 : Aug 1 2 10 1 8 1 0 := matrix_leaf (by decide)
lemma p1275 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
lemma p1276 : Aug 2 2 8 1 3 4 1 := Z 1 0 1 (V (U p1)) p1015
lemma p1277 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 (V (U p1)) p200
lemma p1278 : Aug 2 6 7 1 14 6 1 := Z 1 0 1 (V (U p1277)) (V p435)
lemma p1279 : Aug 2 7 7 2 14 1 5 := Z 5 1 1 (V (U p742)) (V p1278)
lemma p1280 : Aug 2 7 8 3 14 1 4 := Z 4 1 2 (V (U p742)) p1279
lemma p1281 : Aug 2 8 9 4 18 5 0 := Z 0 1 3 (V (U p1276)) (V p1280)
lemma p1282 : Aug 2 8 10 4 24 5 0 := Z 0 0 4 (V (U p1275)) p1281
lemma p1283 : Aug 2 10 10 5 30 0 4 := Z 4 1 4 (V p1074) (V p1282)
lemma p1284 : Aug 2 10 11 5 36 0 4 := Z 4 0 5 (V (U p1273)) p1283
lemma p1285 : Aug 2 10 12 6 37 0 3 := Z 3 1 5 (V (U p1274)) p1284
lemma p1286 : Aug 2 10 13 6 43 0 3 := Z 3 0 6 (V (U p1273)) p1285
lemma p1287 : Aug 1 10 12 0 49 0 6 := matrix_leaf (by decide)
lemma p1288 : Aug 2 4 8 1 8 5 2 := Z 2 0 1 (V p164) p457
lemma p1289 : Aug 2 4 8 2 12 4 0 := Z 0 0 2 (V (U p185)) p187
lemma p1290 : Aug 4 4 4 2 3 3 5 := Z 5 1 1 (U (V (U p166))) (V (U p166))
lemma p1291 : Aug 4 4 6 3 4 8 2 := Z 2 1 2 (V (U p122)) (V p1290)
lemma p1292 : Aug 4 6 6 4 7 3 7 := Z 7 1 3 (V (U p792)) (V p1291)
lemma p1293 : Aug 4 6 8 6 10 8 1 := Z 1 2 4 (V (U p823)) (V p1292)
lemma p1294 : Aug 4 8 8 8 14 1 6 := Z 6 2 6 (V (U p1289)) (V p1293)
lemma p1295 : Aug 4 8 10 9 19 8 0 := Z 0 1 8 (V (U p1288)) (V p1294)
lemma p1296 : Aug 4 10 12 13 30 0 4 := Z 4 4 9 (V p1258) (V p1295)
lemma p1297 : Aug 1 8 10 0 32 6 0 := matrix_leaf (by decide)
lemma p1298 : Aug 2 6 8 4 13 1 1 := Z 1 1 3 (V p229) p1077
lemma p1299 : Aug 1 6 6 0 12 0 4 := matrix_leaf (by decide)
lemma p1300 : Aug 2 4 6 3 7 1 0 := Z 0 1 2 (V (U p165)) p1103
lemma p1301 : Aug 4 6 6 8 5 0 2 := Z 2 3 5 (V (U p1300)) (V p171)
lemma p1302 : Aug 6 6 6 12 0 1 3 := Y 1 4 8 (U p1105) (U p1301)
lemma p1303 : Aug 6 6 7 12 3 5 0 := Z 0 0 12 (V (U p1299)) (U (V (U p1302)))
lemma p1304 : Aug 6 6 8 12 5 7 0 := Z 0 0 12 (V (U p1299)) (U p1303)
lemma p1305 : Aug 6 8 8 16 8 1 1 := Z 1 4 12 (V (U p1298)) (V (U p1304))
lemma p1306 : Aug 8 8 8 20 2 3 4 := Z 4 4 16 (V (U p1080)) (V (U p1305))
lemma p1307 : Aug 8 8 10 23 2 9 0 := Z 0 3 20 (V (U p407)) (V p1306)
lemma p1308 : Aug 8 10 10 29 2 0 3 := Z 3 6 23 (V (U p224)) (V p1307)
lemma p1309 : Aug 8 10 11 29 8 0 3 := Z 3 0 29 (V (U p1297)) p1308
lemma p1310 : Aug 8 10 12 29 14 0 3 := Z 3 0 29 (V (U p1297)) p1309
lemma p1311 : Aug 10 12 12 42 0 1 7 := Y 1 13 29 (U p1296) (U p1310)
lemma p1312 : Aug 10 12 13 42 0 7 7 := Z 7 0 42 (V (U p1287)) p1311
lemma p1313 : Aug 10 13 14 48 0 10 1 := Z 1 6 42 (V (U p1286)) (V p1312)
lemma p1314 : Aug 10 13 15 49 0 15 0 := Z 0 1 48 (V (U p1272)) p1313
lemma p1315 : Aug 10 15 17 64 0 0 0 := Z 0 15 49 (V (U p1271)) (V p1314)
lemma p1316 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma p1317 : Aug 2 6 6 4 3 1 2 := Z 2 1 3 (V (U p119)) (V p943)
lemma p1318 : Aug 2 6 7 5 3 1 1 := Z 1 1 4 (V (U p119)) p1317
lemma p1319 : Aug 2 7 8 6 4 2 0 := Z 0 1 5 (V p416) (V p1318)
lemma p1320 : Aug 2 8 8 7 4 0 1 := Z 1 1 6 (V (U p349)) (V p1319)
lemma p1321 : Aug 2 8 9 8 4 0 0 := Z 0 1 7 (V (U p349)) p1320
lemma p1322 : Aug 2 9 9 8 9 0 0 := Z 0 0 8 (V (U p1054)) (V p1321)
lemma p1323 : Aug 2 9 10 8 14 0 0 := Z 0 0 8 (V (U p1054)) p1322
lemma p1324 : Aug 2 10 10 8 20 0 0 := Z 0 0 8 (V (U p1316)) (V p1323)
lemma p1325 : Aug 2 10 11 8 26 0 0 := Z 0 0 8 (V (U p1316)) p1324
lemma p1326 : Aug 2 10 12 8 32 0 0 := Z 0 0 8 (V (U p1316)) p1325
lemma p1327 : Aug 2 10 13 8 38 0 0 := Z 0 0 8 (V (U p1316)) p1326
lemma p1328 : Aug 2 10 14 8 44 0 0 := Z 0 0 8 (V (U p1316)) p1327
lemma p1329 : Aug 2 10 15 8 50 0 0 := Z 0 0 8 (V (U p1316)) p1328
lemma p1330 : Aug 2 10 16 8 56 0 0 := Z 0 0 8 (V (U p1316)) p1329
lemma p1331 : Aug 2 10 17 8 62 0 0 := Z 0 0 8 (V (U p1316)) p1330
lemma p1332 : Aug 2 10 18 8 68 0 0 := Z 0 0 8 (V (U p1316)) p1331
lemma p1333 : Aug 2 10 19 8 74 0 0 := Z 0 0 8 (V (U p1316)) p1332
lemma p1334 : Aug 2 10 20 8 80 0 0 := Z 0 0 8 (V (U p1316)) p1333
lemma p1335 : Aug 1 10 18 0 72 0 6 := matrix_leaf (by decide)
lemma p1336 : Aug 1 10 16 0 64 0 6 := matrix_leaf (by decide)
lemma p1337 : Aug 1 10 14 0 56 0 6 := matrix_leaf (by decide)
lemma p1338 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 (V (U p50)) p308
lemma p1339 : Aug 2 8 9 7 8 0 1 := Z 1 1 6 (V (U p349)) p1057
lemma p1340 : Aug 2 9 10 7 19 1 0 := Z 0 0 7 (V (U p1338)) (V p1339)
lemma p1341 : Aug 2 10 10 7 25 0 1 := Z 1 0 7 (V (U p1316)) (V p1340)
lemma p1342 : Aug 2 10 11 7 31 0 1 := Z 1 0 7 (V (U p1316)) p1341
lemma p1343 : Aug 2 10 12 7 37 0 1 := Z 1 0 7 (V (U p1316)) p1342
lemma p1344 : Aug 2 10 13 7 43 0 1 := Z 1 0 7 (V (U p1316)) p1343
lemma p1345 : Aug 2 10 14 7 49 0 1 := Z 1 0 7 (V (U p1316)) p1344
lemma p1346 : Aug 1 10 12 0 48 0 6 := matrix_leaf (by decide)
lemma p1347 : Aug 2 10 10 6 30 0 2 := Z 2 0 6 (V (U p1316)) (V p1060)
lemma p1348 : Aug 2 10 11 6 36 0 2 := Z 2 0 6 (V (U p1316)) p1347
lemma p1349 : Aug 2 10 12 6 42 0 2 := Z 2 0 6 (V (U p1316)) p1348
lemma p1350 : Aug 1 10 10 0 40 0 6 := matrix_leaf (by decide)
lemma p1351 : Aug 10 10 10 30 0 6 10 := Z 10 0 30 (V (U p1350)) (V (U p1071))
lemma p1352 : Aug 10 10 12 36 0 12 0 := Z 0 6 30 (V (U p1347)) (V p1351)
lemma p1353 : Aug 10 12 12 42 0 2 6 := Z 6 6 36 (V (U p1349)) (V p1352)
lemma p1354 : Aug 10 12 13 42 0 8 6 := Z 6 0 42 (V (U p1346)) p1353
lemma p1355 : Aug 10 13 14 49 0 7 1 := Z 1 7 42 (V (U p1344)) (V p1354)
lemma p1356 : Aug 10 14 15 56 0 2 0 := Z 0 7 49 (V (U p1345)) (V p1355)
lemma p1357 : Aug 10 14 16 56 0 8 0 := Z 0 0 56 (V (U p1337)) p1356
lemma p1358 : Aug 10 16 16 64 0 0 0 := Z 0 8 56 (V (U p1330)) (V p1357)
lemma p1359 : Aug 10 16 17 64 0 6 0 := Z 0 0 64 (V (U p1336)) p1358
lemma p1360 : Aug 10 16 18 64 0 12 0 := Z 0 0 64 (V (U p1336)) p1359
lemma p1361 : Aug 10 18 18 72 0 0 4 := Z 4 8 64 (V (U p1332)) (V p1360)
lemma p1362 : Aug 10 18 19 72 0 10 0 := Z 0 0 72 (V (U p1335)) (V p1361)
lemma p1363 : Aug 10 18 20 72 0 16 0 := Z 0 0 72 (V (U p1335)) p1362
lemma p1364 : Aug 10 20 20 80 0 0 8 := Z 8 8 72 (V (U p1334)) (V p1363)
lemma p1365 : Aug 10 20 22 88 0 0 0 := Z 0 8 80 (V (U p1334)) p1364
lemma p1366 : Aug 2 10 12 6 36 0 3 := Z 3 1 5 (V p1074) p1283
lemma p1367 : Aug 2 10 14 7 42 0 2 := Z 2 1 6 (V p1074) p1366
lemma p1368 : Aug 2 10 16 8 48 0 1 := Z 1 1 7 (V p1074) p1367
lemma p1369 : Aug 2 10 18 9 54 0 0 := Z 0 1 8 (V p1074) p1368
lemma p1370 : Aug 2 10 19 9 60 0 0 := Z 0 0 9 (V (U p1273)) p1369
lemma p1371 : Aug 2 10 20 9 66 0 0 := Z 0 0 9 (V (U p1273)) p1370
lemma p1372 : Aug 2 10 21 9 72 0 0 := Z 0 0 9 (V (U p1273)) p1371
lemma p1373 : Aug 2 10 22 9 78 0 0 := Z 0 0 9 (V (U p1273)) p1372
lemma p1374 : Aug 2 10 23 9 84 0 0 := Z 0 0 9 (V (U p1273)) p1373
lemma p1375 : Aug 1 3 10 0 13 6 0 := matrix_leaf (by decide)
lemma p1376 : Aug 2 3 8 2 7 4 0 := Z 0 0 2 (V (U p60)) p142
lemma p1377 : Aug 2 3 9 2 9 4 0 := Z 0 0 2 (V (U p60)) p1376
lemma p1378 : Aug 2 3 10 2 11 4 0 := Z 0 0 2 (V (U p60)) p1377
lemma p1379 : Aug 3 4 8 0 16 10 1 := Z 1 0 0 (V p612) (V p612)
lemma p1380 : Aug 3 4 10 1 19 12 0 := Z 0 1 0 (V (U p793)) p1379
lemma p1381 : Aug 2 3 8 2 0 6 1 := Z 1 0 2 (V (U p190)) p655
lemma p1382 : Aug 3 8 8 0 32 2 10 := Z 10 0 0 (V p1379) (V p1379)
lemma p1383 : Aug 3 8 10 2 38 11 0 := Z 0 2 0 (V (U p1381)) (V p1382)
lemma p1384 : Aug 3 10 12 3 57 0 10 := Z 10 1 2 (V p1380) (V p1383)
lemma p1385 : Aug 3 10 14 5 61 0 8 := Z 8 2 3 (V (U p1378)) p1384
lemma p1386 : Aug 3 10 16 7 65 0 6 := Z 6 2 5 (V (U p1378)) p1385
lemma p1387 : Aug 3 10 18 9 69 0 4 := Z 4 2 7 (V (U p1378)) p1386
lemma p1388 : Aug 3 10 19 9 75 0 4 := Z 4 0 9 (V (U p1375)) p1387
lemma p1389 : Aug 1 4 10 0 16 6 0 := matrix_leaf (by decide)
lemma p1390 : Aug 2 4 8 2 10 5 0 := Z 0 0 2 (V (U p185)) p255
lemma p1391 : Aug 2 4 9 2 13 5 0 := Z 0 0 2 (V (U p185)) p1390
lemma p1392 : Aug 2 4 6 1 10 0 3 := Z 3 0 1 (V (U p9)) p445
lemma p1393 : Aug 2 4 7 1 12 0 3 := Z 3 0 1 (V (U p9)) p1392
lemma p1394 : Aug 2 4 6 2 8 0 2 := Z 2 0 2 (V (U p9)) p15
lemma p1395 : Aug 3 4 5 4 5 0 1 := Z 1 1 3 (V (U p13)) (V p101)
lemma p1396 : Aug 4 5 6 8 0 2 1 := Z 1 4 4 (V (U p1395)) (V (U p1395))
lemma p1397 : Aug 4 6 7 10 0 3 0 := Z 0 2 8 (V (U p1394)) (V p1396)
lemma p1398 : Aug 4 7 8 11 0 3 2 := Z 2 1 10 (V (U p1393)) (V p1397)
lemma p1399 : Aug 4 8 9 13 4 2 1 := Z 1 2 11 (V (U p1289)) (V p1398)
lemma p1400 : Aug 4 9 10 15 9 1 0 := Z 0 2 13 (V (U p1391)) (V p1399)
lemma p1401 : Aug 4 10 10 15 15 0 1 := Z 1 0 15 (V (U p1389)) (V p1400)
lemma p1402 : Aug 4 10 11 15 21 0 1 := Z 1 0 15 (V (U p1389)) p1401
lemma p1403 : Aug 4 10 12 15 27 0 1 := Z 1 0 15 (V (U p1389)) p1402
lemma p1404 : Aug 4 10 13 15 33 0 1 := Z 1 0 15 (V (U p1389)) p1403
lemma p1405 : Aug 4 10 14 15 39 0 1 := Z 1 0 15 (V (U p1389)) p1404
lemma p1406 : Aug 4 10 15 15 45 0 1 := Z 1 0 15 (V (U p1389)) p1405
lemma p1407 : Aug 4 10 16 15 51 0 1 := Z 1 0 15 (V (U p1389)) p1406
lemma p1408 : Aug 4 10 17 15 57 0 1 := Z 1 0 15 (V (U p1389)) p1407
lemma p1409 : Aug 4 10 18 15 63 0 1 := Z 1 0 15 (V (U p1389)) p1408
lemma p1410 : Aug 4 10 19 15 69 0 1 := Z 1 0 15 (V (U p1389)) p1409
lemma p1411 : Aug 2 3 6 1 9 3 0 := Z 0 1 0 (V (U p12)) p505
lemma p1412 : Aug 2 3 8 1 11 5 0 := Z 0 0 1 (V (U p11)) p1411
lemma p1413 : Aug 2 3 10 1 13 7 0 := Z 0 0 1 (V (U p11)) p1412
lemma p1414 : Aug 1 3 9 0 6 7 0 := matrix_leaf (by decide)
lemma p1415 : Aug 2 3 7 2 8 2 0 := Z 0 0 2 (V (U p60)) p146
lemma p1416 : Aug 2 3 8 2 10 2 0 := Z 0 0 2 (V (U p60)) p1415
lemma p1417 : Aug 2 3 9 2 12 2 0 := Z 0 0 2 (V (U p60)) p1416
lemma p1418 : Aug 2 3 6 1 3 3 2 := Z 2 0 1 (V (U p190)) p1024
lemma p1419 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 (V (U p190)) p1418
lemma p1420 : Aug 2 3 5 1 8 2 0 := Z 0 1 0 (V (U p12)) p291
lemma p1421 : Aug 2 3 7 1 10 4 0 := Z 0 0 1 (V (U p11)) p1420
lemma p1422 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma p1423 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U p59)) p373
lemma p1424 : Aug 3 3 5 2 1 3 3 := Z 3 1 1 (V (U p59)) p1423
lemma p1425 : Aug 3 5 6 2 5 9 1 := Z 1 0 2 (V p657) (V (U p1424))
lemma p1426 : Aug 3 5 7 2 9 9 1 := Z 1 0 2 (V (U p1422)) p1425
lemma p1427 : Aug 3 7 7 3 13 1 8 := Z 8 1 2 (V (U p1421)) (V p1426)
lemma p1428 : Aug 3 7 9 4 17 10 0 := Z 0 1 3 (V (U p1419)) (V p1427)
lemma p1429 : Aug 3 9 9 6 19 0 8 := Z 8 2 4 (V (U p1417)) (V p1428)
lemma p1430 : Aug 3 9 10 6 26 8 0 := Z 0 0 6 (V (U p1414)) (V p1429)
lemma p1431 : Aug 3 10 11 7 33 0 7 := Z 7 1 6 (V (U p1413)) (V p1430)
lemma p1432 : Aug 2 2 9 1 4 4 1 := Z 1 0 1 (V (U p1)) (U p1276)
lemma p1433 : Aug 2 8 9 4 25 1 2 := Z 2 0 4 (V (U p216)) p1080
lemma p1434 : Aug 2 9 10 5 29 3 0 := Z 0 1 4 (V p1432) (V p1433)
lemma p1435 : Aug 1 9 9 0 27 0 6 := matrix_leaf (by decide)
lemma p1436 : Aug 4 7 7 6 11 3 5 := Z 5 3 3 (V (U p262)) (V p297)
lemma p1437 : Aug 4 7 9 9 12 6 0 := Z 0 3 6 (V (U p270)) (V p1436)
lemma p1438 : Aug 4 9 9 11 17 0 4 := Z 4 2 9 (V (U p1391)) (V p1437)
lemma p1439 : Aug 2 5 9 3 14 4 0 := Z 0 1 2 (V p108) p1101
lemma p1440 : Aug 2 5 5 2 5 2 2 := Z 2 0 2 (V (U p29)) (V p854)
lemma p1441 : Aug 2 5 6 2 8 2 2 := Z 2 0 2 (V (U p29)) p1440
lemma p1442 : Aug 2 5 7 2 11 2 2 := Z 2 0 2 (V (U p29)) p1441
lemma p1443 : Aug 3 4 4 1 5 2 4 := Z 4 0 1 (V (U p78)) (V (U p13))
lemma p1444 : Aug 3 4 5 1 8 4 2 := Z 2 0 1 (V (U p569)) (V p1443)
lemma p1445 : Aug 3 5 5 1 8 4 4 := Z 4 0 1 (V (U p98)) (V p1444)
lemma p1446 : Aug 5 5 5 5 4 4 4 := Z 4 4 1 (V (U p32)) (V (U p1445))
lemma p1447 : Aug 5 5 7 9 4 4 0 := Z 0 4 5 (V (U p32)) p1446
lemma p1448 : Aug 5 7 7 11 6 2 2 := Z 2 2 9 (V (U p1442)) (V p1447)
lemma p1449 : Aug 5 7 9 13 8 4 0 := Z 0 2 11 (V (U p1442)) p1448
lemma p1450 : Aug 5 9 9 16 12 0 1 := Z 1 3 13 (V (U p1439)) (V p1449)
lemma p1451 : Aug 9 9 9 27 0 1 5 := Y 1 11 16 (U p1438) (U p1450)
lemma p1452 : Aug 9 9 10 27 5 7 0 := Z 0 0 27 (V (U p1435)) (U (V (U p1451)))
lemma p1453 : Aug 9 10 11 32 8 0 2 := Z 2 5 27 (V (U p1434)) (V p1452)
lemma p1454 : Aug 10 11 12 39 0 9 1 := Z 1 7 32 (V (U p1431)) (V (U p1453))
lemma p1455 : Aug 10 12 13 45 0 3 3 := Z 3 6 39 (V (U p1349)) (V p1454)
lemma p1456 : Aug 10 12 14 45 0 9 3 := Z 3 0 45 (V (U p1346)) p1455
lemma p1457 : Aug 10 12 15 45 0 15 3 := Z 3 0 45 (V (U p1346)) p1456
lemma p1458 : Aug 10 12 16 45 0 21 3 := Z 3 0 45 (V (U p1346)) p1457
lemma p1459 : Aug 10 16 16 60 0 4 6 := Z 6 15 45 (V (U p1407)) (V p1458)
lemma p1460 : Aug 10 16 17 60 0 12 4 := Z 4 0 60 (V (U p1336)) (V p1459)
lemma p1461 : Aug 10 16 18 60 0 18 4 := Z 4 0 60 (V (U p1336)) p1460
lemma p1462 : Aug 10 16 19 60 0 24 4 := Z 4 0 60 (V (U p1336)) p1461
lemma p1463 : Aug 10 19 20 75 0 5 9 := Z 9 15 60 (V (U p1410)) (V p1462)
lemma p1464 : Aug 10 19 23 84 0 9 0 := Z 0 9 75 (V (U p1388)) p1463
lemma p1465 : Aug 10 21 23 93 0 0 0 := Y 0 9 84 (U p1374) p1464
lemma p1466 : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U p483)) (V p78)
lemma p1467 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U p483)) (V p556)
lemma p1468 : Aug 2 5 8 1 18 3 2 := Z 2 0 1 (V p1466) (V p1467)
lemma p1469 : Aug 2 4 4 0 0 4 4 := Z 4 0 0 (V p1147) (V p1147)
lemma p1470 : Aug 3 4 4 0 0 6 6 := Z 6 0 0 (V (U p711)) (V (U p711))
lemma p1471 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U p1469)) (V (U p1470))
lemma p1472 : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U p433)) (V p1471)
lemma p1473 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V p793) (V p793)
lemma p1474 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V p20) p711
lemma p1475 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 p77 p526
lemma p1476 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U p1474) (U p1475)
lemma p1477 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U p1473) (U p1476)
lemma p1478 : Aug 5 6 8 2 0 17 13 := Z 13 0 2 (V (U p1472)) (V (U p1477))
lemma p1479 : Aug 5 8 8 3 3 15 16 := Z 16 1 2 (V (U p1468)) (V p1478)
lemma p1480 : Aug 5 8 16 6 6 32 12 := Z 12 3 3 (V p1479) (V p1479)
lemma p1481 : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U p391)) (V (U p658))
lemma p1482 : Aug 3 5 8 1 18 4 4 := Z 4 0 1 (V p1481) (V p1444)
lemma p1483 : Aug 5 8 9 3 4 17 16 := Z 16 1 2 (V (U p1482)) (V p1478)
lemma p1484 : Aug 5 9 16 6 8 32 14 := Z 14 3 3 (V p1483) (V p1483)
lemma p1485 : Aug 5 16 17 12 14 26 26 := Z 26 6 6 (V p1480) (V p1484)
lemma p1486 : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U p671)) (U (V (U p1109)))
lemma p1487 : Aug 4 5 8 2 16 2 7 := Z 7 1 1 (V p1486) (V p1486)
lemma p1488 : Aug 5 8 8 4 4 14 14 := Z 14 2 2 (V (U p1487)) (V (U p1487))
lemma p1489 : Aug 5 5 8 4 2 14 7 := Z 7 2 2 (V (U p714)) (V (U p714))
lemma p1490 : Aug 5 8 9 6 4 14 12 := Z 12 2 4 (V (U p1487)) (V p1489)
lemma p1491 : Aug 5 8 17 10 8 28 8 := Z 8 4 6 p1488 p1490
lemma p1492 : Aug 4 4 5 5 2 3 1 := Z 1 2 3 (V (U p1103)) (V (U p161))
lemma p1493 : Aug 4 5 8 6 11 2 2 := Z 2 1 5 (V (U p1110)) (V p1492)
lemma p1494 : Aug 2 4 5 0 0 5 4 := Z 4 0 0 (V p1147) (V p517)
lemma p1495 : Aug 2 5 8 0 5 6 5 := Z 5 0 0 (V p1494) (V p289)
lemma p1496 : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U p711)) (V p1025)
lemma p1497 : Aug 3 5 8 3 2 8 4 := Z 4 1 2 (V p713) (V p1496)
lemma p1498 : Aug 5 5 8 3 2 14 9 := X 2 0 3 p1495 p1497
lemma p1499 : Aug 5 8 9 9 4 11 8 := Z 8 6 3 (V (U p1493)) (V p1498)
lemma p1500 : Aug 3 4 5 2 8 4 0 := Z 0 0 2 (V (U p391)) (V (U p1025))
lemma p1501 : Aug 4 5 5 2 9 0 8 := Z 8 0 2 (V (U p433)) (V (U p1500))
lemma p1502 : Aug 4 5 9 2 19 0 8 := Z 8 0 2 (V p1471) p1501
lemma p1503 : Aug 2 2 5 0 4 6 0 := Z 0 0 0 (V (U p51)) p52
lemma p1504 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U p514)) (V p689)
lemma p1505 : Aug 2 5 5 0 10 0 6 := Z 6 0 0 (V p1503) (V p1504)
lemma p1506 : Aug 2 5 5 0 10 1 5 := Z 5 0 0 (V p237) (V p579)
lemma p1507 : Aug 4 5 5 0 10 1 11 := X 10 0 0 p1505 p1506
lemma p1508 : Aug 5 5 9 5 3 16 5 := Z 5 0 5 (V (U p1507)) p1230
lemma p1509 : Aug 5 9 9 7 3 13 14 := Z 14 2 5 (V (U p1502)) (V p1508)
lemma p1510 : Aug 5 9 17 16 7 22 4 := Z 4 9 7 (V p1499) (V p1509)
lemma p1511 : Aug 5 17 17 26 15 12 12 := Z 12 10 16 (V p1491) (V p1510)
lemma p1512 : Aug 5 17 33 38 29 38 0 := Z 0 12 26 (V p1485) p1511
lemma p1513 : Aug 2 4 4 0 4 3 3 := Z 3 0 0 (V p309) (V p164)
lemma p1514 : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U p1513)) (V (U p929))
lemma p1515 : Aug 2 3 4 0 8 0 2 := Z 2 0 0 (V (U p52)) (V (U p52))
lemma p1516 : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U p1515)) (V (U p1515))
lemma p1517 : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U p1469)) (V (U p1516))
lemma p1518 : Aug 4 5 8 0 19 4 8 := Z 8 0 0 (V p1514) (V (U p1517))
lemma p1519 : Aug 5 5 8 4 1 15 7 := Z 7 2 2 (V (U p1501)) (V (U p714))
lemma p1520 : Aug 5 8 9 4 5 15 15 := Z 15 0 4 (V (U p1518)) (V p1519)
lemma p1521 : Aug 2 4 4 0 6 2 3 := Z 3 0 0 (V p164) (V p164)
lemma p1522 : Aug 3 4 4 1 5 3 3 := Z 3 0 1 (V (U p206)) (V (U p191))
lemma p1523 : Aug 4 4 5 1 5 6 5 := Z 5 0 1 (V (U p1521)) (V (U p1522))
lemma p1524 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U p689)) (V (U p287))
lemma p1525 : Aug 3 4 4 1 1 3 6 := Z 6 1 0 (V (U p1044)) (V p1524)
lemma p1526 : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U p671)) (V (U p1525))
lemma p1527 : Aug 4 5 8 2 15 6 5 := Z 5 1 1 (V p1523) (V (U p1526))
lemma p1528 : Aug 5 8 9 5 8 14 12 := Z 12 2 3 (V (U p1527)) (V p1498)
lemma p1529 : Aug 5 9 16 9 13 27 10 := Z 10 4 5 (V p1520) (V p1528)
lemma p1530 : Aug 5 16 18 18 26 20 18 := Z 18 9 9 (V p1529) (V p1529)
lemma p1531 : Aug 4 5 5 1 7 4 8 := Z 8 0 1 (V (U p1466)) (V (U p1444))
lemma p1532 : Aug 5 5 8 2 8 16 6 := Z 6 1 1 (V (U p1531)) (V (U p1531))
lemma p1533 : Aug 5 8 9 4 10 13 14 := Z 14 2 2 (V (U p1487)) (V p1532)
lemma p1534 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma p1535 : Aug 2 2 3 0 2 3 1 := Z 1 0 0 (V (U p1534)) (V p10)
lemma p1536 : Aug 2 3 4 0 5 1 3 := Z 3 0 0 (V p1535) (V p20)
lemma p1537 : Aug 2 4 5 0 8 5 1 := Z 1 0 0 (V (U p309)) (V p1536)
lemma p1538 : Aug 3 4 5 1 7 6 1 := Z 1 0 1 (V (U p391)) (V (U p1423))
lemma p1539 : Aug 4 5 5 1 11 2 7 := Z 7 0 1 (V (U p1537)) (V (U p1538))
lemma p1540 : Aug 4 5 9 2 20 3 6 := Z 6 1 1 (V (U p1110)) p1539
lemma p1541 : Aug 2 2 4 0 2 6 0 := Z 0 0 0 (V p549) (V (U p51))
lemma p1542 : Aug 2 4 5 2 9 1 0 := Z 0 0 2 (V (U p1541)) (V p22)
lemma p1543 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U p793)) (V (U p1524))
lemma p1544 : Aug 4 5 5 3 6 0 8 := Z 8 2 1 (V (U p1542)) (V (U p1543))
lemma p1545 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V p11) p77
lemma p1546 : Aug 2 5 5 0 5 4 4 := Z 4 0 0 (V p310) (V p1545)
lemma p1547 : Aug 3 3 5 0 3 7 3 := Z 3 0 0 (V (U p287)) (V p387)
lemma p1548 : Aug 3 5 5 0 5 5 7 := Z 7 0 0 (V (U p710)) (V p1547)
lemma p1549 : Aug 5 5 5 0 5 9 11 := X 5 0 0 p1546 p1548
lemma p1550 : Aug 5 5 9 3 5 19 6 := Z 6 3 0 (V (U p1544)) (V p1549)
lemma p1551 : Aug 5 9 9 5 8 12 17 := Z 17 2 3 (V (U p1540)) (V p1550)
lemma p1552 : Aug 5 9 17 9 18 31 8 := Z 8 4 5 (V p1533) (V p1551)
lemma p1553 : Aug 4 5 8 0 20 0 10 := Z 10 0 0 (V p1471) (V p1471)
lemma p1554 : Aug 5 5 8 4 0 16 7 := Z 7 2 2 (V (U p1501)) (V (U p1501))
lemma p1555 : Aug 5 8 9 4 0 17 16 := Z 16 0 4 (V (U p1553)) (V p1554)
lemma p1556 : Aug 5 9 17 11 3 29 10 := Z 10 4 7 (V p1555) p1509
lemma p1557 : Aug 5 17 18 20 21 18 20 := Z 20 9 11 (V p1552) (V p1556)
lemma p1558 : Aug 5 18 33 38 47 38 0 := Z 0 18 20 (V p1530) (V p1557)
lemma p1559 : Aug 5 33 35 76 76 0 0 := Z 0 38 38 (V p1512) (V p1558)
lemma p1560 : Aug 10 33 35 152 0 0 0 := X 0 76 76 p1559 p1559
lemma p1561 : Aug 1 8 10 0 35 6 0 := matrix_leaf (by decide)
lemma p1562 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
lemma p1563 : Aug 2 2 7 0 2 5 2 := Z 2 0 0 (V (U p1)) p1277
lemma p1564 : Aug 2 6 7 1 6 4 5 := Z 5 0 1 (V (U p441)) p443
lemma p1565 : Aug 2 7 8 1 8 7 4 := Z 4 0 1 (V p1563) (V p1564)
lemma p1566 : Aug 2 8 8 1 8 5 7 := Z 7 0 1 (V (U p1562)) (V p1565)
lemma p1567 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 (V (U p1)) p311
lemma p1568 : Aug 2 6 7 1 18 0 5 := Z 5 0 1 (V (U p120)) p447
lemma p1569 : Aug 2 7 8 1 24 7 0 := Z 0 0 1 (V (U p1567)) (V p1568)
lemma p1570 : Aug 2 8 8 1 28 0 7 := Z 7 0 1 (V (U p348)) (V p1569)
lemma p1571 : Aug 2 5 6 1 11 3 2 := Z 2 0 1 (V (U p328)) (V p281)
lemma p1572 : Aug 2 6 6 1 15 2 3 := Z 3 0 1 (V (U p28)) (V p1571)
lemma p1573 : Aug 2 6 8 2 18 4 1 := Z 1 1 1 (V (U p231)) (V p1572)
lemma p1574 : Aug 2 6 6 2 3 3 4 := Z 4 0 2 (V (U p441)) (V p816)
lemma p1575 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V (U p432)) p433
lemma p1576 : Aug 3 4 6 0 14 6 1 := Z 1 0 0 (V (U p1524)) (V (U p1524))
lemma p1577 : Aug 4 5 6 0 11 14 1 := Y 14 0 0 (U p1575) (U p1576)
lemma p1578 : Aug 5 6 6 3 15 2 8 := Z 8 3 0 (V (U p205)) (V (U p1577))
lemma p1579 : Aug 6 6 6 3 2 11 15 := Z 15 0 3 (V (U p819)) (V (U p1578))
lemma p1580 : Aug 6 6 8 5 15 18 0 := Z 0 2 3 (U (V (U p1574))) (V (U p1579))
lemma p1581 : Aug 6 8 8 7 22 1 13 := Z 13 2 5 (V (U p1573)) (V (U p1580))
lemma p1582 : Aug 8 8 8 8 1 20 21 := Z 21 1 7 (V (U p1570)) (V (U p1581))
lemma p1583 : Aug 8 8 10 9 26 27 0 := Z 0 1 8 (V (U p1566)) (U (V (U p1582)))
lemma p1584 : Aug 1 8 8 0 8 0 7 := matrix_leaf (by decide)
lemma p1585 : Aug 2 6 6 1 3 4 5 := Z 5 0 1 (V (U p441)) (V p709)
lemma p1586 : Aug 2 6 6 2 15 0 3 := Z 3 1 1 (V p229) (V p313)
lemma p1587 : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U p309)) (V p611)
lemma p1588 : Aug 4 6 6 1 16 1 10 := Z 10 0 1 (V (U p1587)) (V (U p795))
lemma p1589 : Aug 6 6 6 3 1 13 14 := Z 14 2 1 (V (U p1586)) (V (U p1588))
lemma p1590 : Aug 6 6 8 4 17 19 0 := Z 0 1 3 (V (U p1585)) (V (U p1589))
lemma p1591 : Aug 6 8 8 6 24 0 15 := Z 15 2 4 (V (U p437)) (V (U p1590))
lemma p1592 : Aug 8 8 8 8 0 20 22 := Z 22 2 6 (V (U p316)) (V (U p1591))
lemma p1593 : Aug 8 8 9 8 22 27 0 := Z 0 0 8 (V (U p1584)) (U (V (U p1592)))
lemma p1594 : Aug 8 8 10 8 27 29 0 := Z 0 0 8 (V (U p1584)) (U p1593)
lemma p1595 : Aug 8 10 16 17 56 0 18 := Z 18 8 9 (V (U p1594)) (V (U p1583))
lemma p1596 : Aug 8 10 24 26 83 0 9 := Z 9 9 17 (V (U p1583)) p1595
lemma p1597 : Aug 8 10 32 35 110 0 0 := Z 0 9 26 (V (U p1583)) p1596
lemma p1598 : Aug 8 10 33 35 116 0 0 := Z 0 0 35 (V (U p1561)) p1597
lemma p1599 : Aug 8 10 34 35 122 0 0 := Z 0 0 35 (V (U p1561)) p1598
lemma p1600 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 (V (U p50)) (U p308)
lemma p1601 : Aug 2 2 10 0 9 11 0 := Z 0 0 0 (V (U p50)) p1600
lemma p1602 : Aug 1 2 8 0 2 7 0 := matrix_leaf (by decide)
lemma p1603 : Aug 2 2 8 0 2 6 2 := Z 2 0 0 (V (U p1)) p1563
lemma p1604 : Aug 2 7 8 2 21 0 5 := Z 5 1 1 (V (U p742)) p746
lemma p1605 : Aug 2 8 9 2 27 7 0 := Z 0 0 2 (V (U p1603)) (V p1604)
lemma p1606 : Aug 2 8 10 2 34 7 0 := Z 0 0 2 (V (U p1602)) p1605
lemma p1607 : Aug 2 10 10 2 45 0 7 := Z 7 0 2 (V (U p1601)) (V p1606)
lemma p1608 : Aug 2 10 12 3 51 0 6 := Z 6 1 2 (V p1074) p1607
lemma p1609 : Aug 2 10 14 3 62 0 6 := Z 6 0 3 (V (U p1601)) p1608
lemma p1610 : Aug 2 10 16 4 68 0 5 := Z 5 1 3 (V p1074) p1609
lemma p1611 : Aug 2 10 18 4 79 0 5 := Z 5 0 4 (V (U p1601)) p1610
lemma p1612 : Aug 2 10 20 5 85 0 4 := Z 4 1 4 (V p1074) p1611
lemma p1613 : Aug 2 10 22 5 96 0 4 := Z 4 0 5 (V (U p1601)) p1612
lemma p1614 : Aug 2 10 24 6 102 0 3 := Z 3 1 5 (V p1074) p1613
lemma p1615 : Aug 2 10 26 7 108 0 2 := Z 2 1 6 (V p1074) p1614
lemma p1616 : Aug 2 10 28 8 114 0 1 := Z 1 1 7 (V p1074) p1615
lemma p1617 : Aug 2 10 26 6 113 0 3 := Z 3 0 6 (V (U p1601)) p1614
lemma p1618 : Aug 2 10 28 6 124 0 3 := Z 3 0 6 (V (U p1601)) p1617
lemma p1619 : Aug 2 4 10 1 17 8 0 := Z 0 0 1 (V (U p309)) p790
lemma p1620 : Aug 2 4 6 0 5 5 3 := Z 3 0 0 (V p309) p1513
lemma p1621 : Aug 2 4 8 0 6 7 3 := Z 3 0 0 (V p309) p1620
lemma p1622 : Aug 2 4 6 1 4 3 3 := Z 3 0 1 (V (U p279)) p281
lemma p1623 : Aug 4 4 4 2 1 5 5 := Z 5 1 1 (V (U p444)) (V (U p166))
lemma p1624 : Aug 4 4 6 3 7 8 0 := Z 0 1 2 (V (U p280)) (V (U p1623))
lemma p1625 : Aug 4 6 6 4 10 1 7 := Z 7 1 3 (V (U p792)) (V p1624)
lemma p1626 : Aug 4 6 8 5 13 10 0 := Z 0 1 4 (V (U p1622)) (V p1625)
lemma p1627 : Aug 4 8 8 6 19 0 9 := Z 9 1 5 (V (U p790)) (V p1626)
lemma p1628 : Aug 4 8 10 6 26 12 0 := Z 0 0 6 (V (U p1621)) (V p1627)
lemma p1629 : Aug 4 10 10 7 34 0 11 := Z 11 1 6 (V (U p1619)) (V p1628)
lemma p1630 : Aug 4 10 12 8 42 0 10 := Z 10 1 7 (V (U p1619)) p1629
lemma p1631 : Aug 4 10 14 9 50 0 9 := Z 9 1 8 (V (U p1619)) p1630
lemma p1632 : Aug 4 10 16 10 58 0 8 := Z 8 1 9 (V (U p1619)) p1631
lemma p1633 : Aug 4 10 18 11 66 0 7 := Z 7 1 10 (V (U p1619)) p1632
lemma p1634 : Aug 4 10 20 12 74 0 6 := Z 6 1 11 (V (U p1619)) p1633
lemma p1635 : Aug 4 10 22 13 82 0 5 := Z 5 1 12 (V (U p1619)) p1634
lemma p1636 : Aug 4 10 24 14 90 0 4 := Z 4 1 13 (V (U p1619)) p1635
lemma p1637 : Aug 4 10 26 15 98 0 3 := Z 3 1 14 (V (U p1619)) p1636
lemma p1638 : Aug 2 10 24 5 107 0 4 := Z 4 0 5 (V (U p1601)) p1613
lemma p1639 : Aug 2 10 20 4 90 0 5 := Z 5 0 4 (V (U p1601)) p1611
lemma p1640 : Aug 2 10 16 3 73 0 6 := Z 6 0 3 (V (U p1601)) p1609
lemma p1641 : Aug 2 10 12 2 56 0 7 := Z 7 0 2 (V (U p1601)) p1607
lemma p1642 : Aug 2 2 8 0 1 7 2 := Z 2 0 0 (V (U p1)) p1567
lemma p1643 : Aug 2 8 8 1 32 0 6 := Z 6 0 1 (V (U p308)) (V p315)
lemma p1644 : Aug 2 8 10 1 39 8 0 := Z 0 0 1 (V (U p1642)) (V p1643)
lemma p1645 : Aug 2 10 10 1 50 0 8 := Z 8 0 1 (V (U p1601)) (V p1644)
lemma p1646 : Aug 1 8 9 0 9 0 7 := matrix_leaf (by decide)
lemma p1647 : Aug 1 3 8 0 3 7 0 := matrix_leaf (by decide)
lemma p1648 : Aug 1 3 8 0 15 3 0 := matrix_leaf (by decide)
lemma p1649 : Aug 2 3 6 3 0 3 0 := Z 0 1 2 (V (U p19)) p377
lemma p1650 : Aug 2 3 7 3 0 4 0 := Z 0 0 3 (V (U p190)) p1649
lemma p1651 : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
lemma p1652 : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
lemma p1653 : Aug 3 5 6 0 6 12 2 := Z 2 0 0 (V (U p657)) (V (U p657))
lemma p1654 : Aug 3 6 6 0 6 3 12 := Z 12 0 0 (V (U p1652)) (V p1653)
lemma p1655 : Aug 3 6 7 0 8 3 12 := Z 12 0 0 (V (U p1651)) p1654
lemma p1656 : Aug 3 7 8 3 12 12 0 := Z 0 3 0 (V (U p1650)) (V p1655)
lemma p1657 : Aug 3 8 8 3 15 0 12 := Z 12 0 3 (V (U p1648)) (V p1656)
lemma p1658 : Aug 3 8 9 3 22 12 0 := Z 0 0 3 (V (U p1647)) (V p1657)
lemma p1659 : Aug 1 6 8 0 6 7 0 := matrix_leaf (by decide)
lemma p1660 : Aug 1 6 8 0 30 3 0 := matrix_leaf (by decide)
lemma p1661 : Aug 2 6 6 3 3 2 3 := Z 3 1 2 (V (U p119)) (V p816)
lemma p1662 : Aug 2 6 7 3 3 3 3 := Z 3 0 3 (V (U p441)) p1661
lemma p1663 : Aug 1 6 6 0 24 0 2 := matrix_leaf (by decide)
lemma p1664 : Aug 1 4 6 0 18 0 1 := matrix_leaf (by decide)
lemma p1665 : Aug 1 4 4 0 0 0 4 := matrix_leaf (by decide)
lemma p1666 : Aug 4 4 4 0 0 6 10 := Z 10 0 0 (V (U p504)) (V (U p504))
lemma p1667 : Aug 4 4 5 0 6 14 0 := Z 0 0 0 (V (U p1665)) (V (U p1666))
lemma p1668 : Aug 4 4 6 0 6 18 0 := Z 0 0 0 (V (U p1665)) p1667
lemma p1669 : Aug 4 5 6 0 6 18 1 := Y 18 0 0 (U p1664) p1668
lemma p1670 : Aug 5 6 6 3 21 2 3 := Z 3 3 0 (V (U p943)) (V (U p1669))
lemma p1671 : Aug 6 6 6 3 3 4 21 := Z 21 0 3 (V (U p1663)) (U (V (U p1670)))
lemma p1672 : Aug 6 6 7 3 3 6 21 := Z 21 0 3 (V (U p1663)) p1671
lemma p1673 : Aug 6 7 8 6 9 24 0 := Z 0 3 3 (V (U p1662)) (V (U p1672))
lemma p1674 : Aug 6 8 8 6 12 0 24 := Z 24 0 6 (V (U p1660)) (V p1673)
lemma p1675 : Aug 6 8 9 6 19 24 0 := Z 0 0 6 (V (U p1659)) (V p1674)
lemma p1676 : Aug 8 9 9 9 36 0 16 := Z 16 3 6 (V (U p1658)) (V (U p1675))
lemma p1677 : Aug 8 9 10 9 36 23 0 := Z 0 0 9 (V (U p1646)) (V p1676)
lemma p1678 : Aug 8 10 10 9 42 0 23 := Z 23 0 9 (V (U p1297)) (V p1677)
lemma p1679 : Aug 10 10 10 10 0 31 41 := Z 41 1 9 (V (U p1645)) (V (U p1678))
lemma p1680 : Aug 10 10 12 16 0 42 25 := Z 25 6 10 (V (U p1082)) (V p1679)
lemma p1681 : Aug 10 12 12 18 0 32 40 := Z 40 2 16 (V (U p1641)) (V p1680)
lemma p1682 : Aug 10 12 14 20 0 39 38 := Z 38 2 18 (V (U p1641)) p1681
lemma p1683 : Aug 10 14 16 29 0 47 30 := Z 30 9 20 (V (U p1631)) (V p1682)
lemma p1684 : Aug 10 16 16 32 0 36 44 := Z 44 3 29 (V (U p1640)) (V p1683)
lemma p1685 : Aug 10 16 18 35 0 42 41 := Z 41 3 32 (V (U p1640)) p1684
lemma p1686 : Aug 10 18 20 46 0 48 31 := Z 31 11 35 (V (U p1633)) (V p1685)
lemma p1687 : Aug 10 20 20 50 0 36 44 := Z 44 4 46 (V (U p1639)) (V p1686)
lemma p1688 : Aug 10 20 22 54 0 41 40 := Z 40 4 50 (V (U p1639)) p1687
lemma p1689 : Aug 10 22 24 67 0 45 28 := Z 28 13 54 (V (U p1635)) (V p1688)
lemma p1690 : Aug 10 24 24 72 0 32 40 := Z 40 5 67 (V (U p1638)) (V p1689)
lemma p1691 : Aug 10 24 26 77 0 36 35 := Z 35 5 72 (V (U p1638)) p1690
lemma p1692 : Aug 10 26 28 92 0 38 21 := Z 21 15 77 (V (U p1637)) (V p1691)
lemma p1693 : Aug 10 28 28 98 0 24 32 := Z 32 6 92 (V (U p1618)) (V p1692)
lemma p1694 : Aug 10 28 30 106 0 33 16 := Z 16 8 98 (V (U p1616)) (V p1693)
lemma p1695 : Aug 10 28 32 114 0 34 8 := Z 8 8 106 (V (U p1616)) p1694
lemma p1696 : Aug 10 28 34 122 0 35 0 := Z 0 8 114 (V (U p1616)) p1695
lemma p1697 : Aug 10 34 36 157 0 0 0 := Z 0 35 122 (V (U p1599)) (V p1696)
lemma p1698 : Aug 4 4 8 0 0 12 10 := Z 10 0 0 p1666 p1666
lemma p1699 : Aug 2 4 8 0 12 0 5 := Z 5 0 0 p331 p331
lemma p1700 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 p960 p529
lemma p1701 : Aug 4 5 8 0 3 12 11 := Y 12 0 0 (U p1699) (U p1700)
lemma p1702 : Aug 4 8 9 0 3 21 12 := Z 12 0 0 (V p1698) (V p1701)
lemma p1703 : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U p1516)) (V (U p1470))
lemma p1704 : Aug 4 6 8 0 28 0 10 := Z 10 0 0 (V (U p1703)) (V (U p1703))
lemma p1705 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V p1147) (V p793)
lemma p1706 : Aug 2 2 4 1 0 3 1 := Z 1 0 1 p51 p3
lemma p1707 : Aug 2 4 5 2 0 3 2 := Z 2 1 1 (V p1706) (V p793)
lemma p1708 : Aug 2 5 8 3 0 5 2 := Z 2 1 2 (V p1705) (V p1707)
lemma p1709 : Aug 2 4 8 0 20 0 3 := Z 3 0 0 p504 p504
lemma p1710 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U p548)) p549
lemma p1711 : Aug 2 3 4 0 3 6 0 := Z 0 0 0 (V p1710) (V (U p514))
lemma p1712 : Aug 3 4 4 0 12 0 3 := Z 3 0 0 (V (U p1711)) (V (U p1711))
lemma p1713 : Aug 3 4 8 0 20 3 3 := Z 3 0 0 p572 p1712
lemma p1714 : Aug 4 5 8 0 3 20 6 := Y 20 0 0 (U p1709) (U p1713)
lemma p1715 : Aug 5 6 8 3 25 0 8 := Y 0 3 0 (U p1708) (U p1714)
lemma p1716 : Aug 6 8 9 3 0 18 25 := Z 25 0 3 (V (U p1704)) (V (U p1715))
lemma p1717 : Aug 8 9 10 3 39 37 0 := Z 0 0 3 (V (U p1702)) (V (U p1716))
lemma p1718 : Aug 2 4 4 0 4 2 4 := Z 4 0 0 (V p483) (V p483)
lemma p1719 : Aug 4 4 5 0 6 9 4 := Z 4 0 0 (V (U p1718)) (V (U p929))
lemma p1720 : Aug 2 2 4 0 0 0 4 := Z 4 0 0 p549 p549
lemma p1721 : Aug 3 4 5 0 6 8 2 := Z 2 0 0 (V (U p391)) (V p395)
lemma p1722 : Aug 4 5 5 0 15 2 6 := Z 6 0 0 (V (U p332)) (V (U p1721))
lemma p1723 : Aug 4 5 9 0 24 6 6 := Z 6 0 0 (V (U p1719)) p1722
lemma p1724 : Aug 3 5 5 0 10 1 8 := X 10 0 0 p1226 p1506
lemma p1725 : Aug 5 5 5 0 2 10 13 := Y 10 0 0 (U p1506) (U p1724)
lemma p1726 : Aug 5 5 9 0 3 24 10 := Z 10 0 0 (V (U p1507)) (V p1725)
lemma p1727 : Aug 5 9 9 0 9 16 24 := Z 24 0 0 (V (U p1723)) (V p1726)
lemma p1728 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V p52) (V p52)
lemma p1729 : Aug 2 4 5 0 8 6 0 := Z 0 0 0 (V (U p1147)) (V p1728)
lemma p1730 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U p62)) (V (U p62))
lemma p1731 : Aug 4 5 9 4 20 0 4 := Z 4 0 4 (V (U p1517)) p1208
lemma p1732 : Aug 2 4 5 0 12 4 0 := Z 0 0 0 (V (U p1147)) (V p1515)
lemma p1733 : Aug 3 3 4 0 0 8 3 := Z 3 0 0 (V (U p689)) (V (U p689))
lemma p1734 : Aug 3 4 5 0 12 6 0 := Z 0 0 0 (V (U p517)) (V (U p1733))
lemma p1735 : Aug 4 5 5 0 10 0 12 := Z 12 0 0 (V (U p1732)) (V (U p1734))
lemma p1736 : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U p11)) (V p21)
lemma p1737 : Aug 3 3 5 2 4 5 0 := Z 0 2 0 (V (U p89)) (V (U p387))
lemma p1738 : Aug 3 5 5 3 9 0 3 := Z 3 1 2 (V (U p1736)) (V (U p1737))
lemma p1739 : Aug 5 5 5 5 0 5 7 := Z 7 2 3 (V (U p1204)) (V (U p1738))
lemma p1740 : Aug 5 5 9 5 0 19 5 := Z 5 0 5 (V (U p1735)) (V p1739)
lemma p1741 : Aug 5 9 9 9 0 9 15 := Z 15 4 5 (V (U p1731)) (V p1740)
lemma p1742 : Aug 9 9 10 9 31 33 0 := Z 0 0 9 (V (U p1727)) (U (V (U p1741)))
lemma p1743 : Aug 9 10 17 12 68 0 30 := Z 30 3 9 (V (U p1717)) (V p1742)
lemma p1744 : Aug 10 17 18 24 0 60 56 := Z 56 12 12 (V (U p1743)) (V (U p1743))
lemma p1745 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U p372)) (V (U p373))
lemma p1746 : Aug 3 5 5 1 13 0 5 := Z 5 0 1 (V (U p1504)) (V (U p1745))
lemma p1747 : Aug 5 5 6 2 0 10 12 := Z 12 1 1 (V (U p1746)) (V (U p1746))
lemma p1748 : Aug 5 5 9 3 0 15 11 := Z 11 1 2 (V (U p1746)) p1747
lemma p1749 : Aug 5 9 10 3 39 21 0 := Z 0 0 3 (V (U p1726)) (V (U p1748))
lemma p1750 : Aug 9 10 10 6 42 0 36 := Z 36 3 3 (V (U p1749)) (V (U p1749))
lemma p1751 : Aug 9 10 18 9 79 0 33 := Z 33 3 6 (V (U p1717)) p1750
lemma p1752 : Aug 10 18 18 18 0 66 70 := Z 70 9 9 (V (U p1751)) (V (U p1751))
lemma p1753 : Aug 10 18 35 42 0 126 42 := Z 42 24 18 (V p1744) (V p1752)
lemma p1754 : Aug 10 35 36 84 0 84 84 := Z 84 42 42 (V p1753) (V p1753)
lemma p1755 : Aug 10 36 70 168 0 168 0 := Z 0 84 84 (V p1754) (V p1754)
lemma p1756 : Aug 10 70 72 336 0 0 0 := Z 0 168 168 (V p1755) (V p1755)
lemma p1757 : M 1 5 3 0 3 0 0 1 0 0 0 := P (by decide)
lemma p1758 : M 4 1 3 0 1 4 0 1 1 0 0 := Q (by decide)
lemma p1759 : M 1 2 2 1 0 0 0 1 1 1 1 := P (by decide)
lemma p1760 : M 1 2 2 0 1 0 1 1 2 1 1 := P (by decide)
lemma p1761 : M 2 2 2 1 0 0 1 1 1 1 1 := I 0 1 0 p1759 p1760
lemma p1762 : M 2 2 3 1 0 1 1 1 1 1 0 := K 1 0 1 (N 1 1 1 0 (V (U p1))) p1761
lemma p1763 : M 2 4 3 1 1 1 3 1 1 1 0 := J 1 1 0 p1762 (N 1 1 3 0 p11)
lemma p1764 : M 1 2 2 1 0 0 0 1 3 1 1 := P (by decide)
lemma p1765 : M 1 2 2 0 1 0 1 1 4 1 1 := P (by decide)
lemma p1766 : M 2 2 2 1 0 0 1 1 3 1 1 := I 0 1 0 p1764 p1765
lemma p1767 : M 2 2 3 1 0 1 1 1 3 1 0 := K 1 0 1 (N 1 3 1 0 (V (U p1))) p1766
lemma p1768 : M 2 4 3 1 1 1 3 1 3 1 0 := J 1 1 0 p1767 (N 1 3 3 0 p11)
lemma p1769 : M 4 4 3 2 0 2 6 1 1 1 0 := I 0 1 1 p1763 p1768
lemma p1770 : M 4 5 3 2 1 2 6 1 1 0 0 := J 2 0 2 p1758 p1769
lemma p1771 : M 5 5 3 2 1 2 6 1 0 0 0 := I 1 0 2 p1757 p1770
lemma p1772 : M 2 2 1 0 0 0 2 1 0 0 3 := R (by decide)
lemma p1773 : M 2 2 3 0 0 0 2 1 0 0 3 := K 2 0 0 p1772 p1143
lemma p1774 : Aug 2 3 3 0 9 0 0 := Z 0 0 0 (V (U p921)) (V (U p550))
lemma p1775 : M 2 5 3 0 9 0 2 1 0 0 3 := J 0 0 0 p1773 (N 1 0 2 3 p1774)
lemma p1776 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U p525)) p528
lemma p1777 : M 5 5 3 0 9 0 8 1 0 0 3 := I 9 0 0 p1775 (N 1 2 0 3 (V (U p1776)))
lemma p1778 : M 2 2 1 0 0 0 2 1 0 0 6 := R (by decide)
lemma p1779 : M 1 2 2 0 0 0 0 1 0 0 7 := P (by decide)
lemma p1780 : M 2 2 2 0 0 0 2 1 0 0 7 := I 0 0 0 p1779 (N 1 1 0 7 p50)
lemma p1781 : M 2 2 3 0 0 0 2 1 0 0 6 := K 2 0 0 p1778 p1780
lemma p1782 : M 2 5 3 0 9 0 2 1 0 0 6 := J 0 0 0 p1781 (N 1 0 2 6 p1774)
lemma p1783 : M 5 5 3 0 9 0 8 1 0 0 6 := I 9 0 0 p1782 (N 1 2 0 6 (V (U p1776)))
lemma p1784 : M 5 5 6 0 18 0 8 1 0 0 3 := K 8 0 0 p1777 p1783
lemma p1785 : M 5 5 9 2 19 2 6 1 0 0 0 := K 6 2 0 p1771 p1784
lemma p1786 : M 1 5 4 0 10 0 0 1 0 5 0 := P (by decide)
lemma p1787 : M 5 5 4 0 10 0 10 1 0 5 0 := I 10 0 0 p1786 (N 1 1 5 0 (V p1471))
lemma p1788 : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma p1789 : Aug 3 3 4 0 2 5 4 := Z 4 0 0 (V (U p1788)) p387
lemma p1790 : Aug 3 4 5 0 9 6 2 := Z 2 0 0 (V (U p391)) (V (U p1789))
lemma p1791 : Aug 3 5 5 0 12 2 6 := Z 6 0 0 (V (U p99)) (V p1790)
lemma p1792 : Aug 5 5 5 2 2 8 10 := Z 10 2 0 (V (U p1204)) (V (U p1791))
lemma p1793 : M 5 5 9 2 20 2 8 1 0 5 0 := K 8 0 2 p1787 (N 1 0 5 4 (U (V p1792)))
lemma p1794 : M 5 10 9 4 39 0 14 1 0 0 0 := J 0 2 2 p1785 p1793
lemma p1795 : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma p1796 : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma p1797 : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 p1795 p1796
lemma p1798 : M 2 2 4 0 2 0 2 1 5 0 0 := K 2 0 0 p1797 (N 1 5 0 2 (U p51))
lemma p1799 : M 2 2 1 0 0 0 2 1 7 0 0 := R (by decide)
lemma p1800 : M 2 2 1 0 0 0 2 1 7 0 1 := R (by decide)
lemma p1801 : M 2 2 2 0 0 0 2 1 7 0 0 := K 2 0 0 p1799 p1800
lemma p1802 : M 2 2 4 0 2 0 2 1 7 0 0 := K 2 0 0 p1801 (N 1 7 0 2 (U p51))
lemma p1803 : M 4 2 4 0 2 0 4 1 5 0 0 := I 2 0 0 p1798 p1802
lemma p1804 : Aug 1 3 4 0 8 0 1 := matrix_leaf (by decide)
lemma p1805 : M 4 5 4 0 10 0 8 1 5 0 0 := J 0 0 0 p1803 (N 1 5 2 0 (U (V p1516)))
lemma p1806 : Aug 4 5 5 0 15 0 8 := Z 8 0 0 (V (U p36)) (V (U p1517))
lemma p1807 : M 4 5 9 0 25 0 8 1 5 0 0 := K 8 0 0 p1805 (N 1 5 0 4 p1806)
lemma p1808 : M 2 2 1 0 0 0 2 1 9 0 0 := R (by decide)
lemma p1809 : M 2 2 1 0 0 0 2 1 9 0 1 := R (by decide)
lemma p1810 : M 2 2 2 0 0 0 2 1 9 0 0 := K 2 0 0 p1808 p1809
lemma p1811 : M 2 2 4 0 2 0 2 1 9 0 0 := K 2 0 0 p1810 (N 1 9 0 2 (U p51))
lemma p1812 : M 2 5 4 0 10 0 4 1 9 0 0 := J 0 0 0 p1811 (N 1 9 2 0 p1515)
lemma p1813 : M 3 2 1 0 0 0 3 1 11 0 0 := R (by decide)
lemma p1814 : M 3 2 1 0 0 0 3 1 11 0 1 := R (by decide)
lemma p1815 : M 3 2 2 0 0 0 3 1 11 0 0 := K 3 0 0 p1813 p1814
lemma p1816 : M 3 2 4 0 2 0 3 1 11 0 0 := K 3 0 0 p1815 (N 1 11 0 2 (U (V p514)))
lemma p1817 : M 3 5 4 0 10 0 6 1 11 0 0 := J 0 0 0 p1816 (N 1 11 2 0 (U p1733))
lemma p1818 : M 5 5 4 0 10 0 10 1 9 0 0 := I 10 0 0 p1812 p1817
lemma p1819 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma p1820 : Aug 5 5 5 0 0 10 15 := Z 15 0 0 (V (U p1819)) (V (U p1806))
lemma p1821 : M 5 5 9 0 25 0 10 1 9 0 0 := K 10 0 0 p1818 (N 1 9 0 4 (U (V p1820)))
lemma p1822 : M 9 5 9 0 25 0 18 1 5 0 0 := I 25 0 0 p1807 p1821
lemma p1823 : Aug 1 5 9 0 27 0 2 := matrix_leaf (by decide)
lemma p1824 : Aug 1 5 8 0 16 0 3 := matrix_leaf (by decide)
lemma p1825 : Aug 1 5 7 0 14 0 3 := matrix_leaf (by decide)
lemma p1826 : Aug 1 5 7 0 21 0 2 := matrix_leaf (by decide)
lemma p1827 : Aug 1 5 6 0 12 0 3 := matrix_leaf (by decide)
lemma p1828 : Aug 5 5 6 0 0 18 10 := Z 10 0 0 (V (U p1226)) (V p1820)
lemma p1829 : Aug 5 6 6 0 0 12 18 := Z 18 0 0 (V (U p944)) (V p1828)
lemma p1830 : Aug 5 6 7 0 0 21 12 := Z 12 0 0 (V (U p1827)) (V p1829)
lemma p1831 : Aug 5 7 7 0 0 14 21 := Z 21 0 0 (V (U p1826)) (V p1830)
lemma p1832 : Aug 5 7 8 0 0 24 14 := Z 14 0 0 (V (U p1825)) (V p1831)
lemma p1833 : Aug 5 8 8 0 0 16 24 := Z 24 0 0 (V (U p1202)) (V p1832)
lemma p1834 : Aug 5 8 9 0 0 27 16 := Z 16 0 0 (V (U p1824)) (V p1833)
lemma p1835 : Aug 5 9 9 0 0 18 27 := Z 27 0 0 (V (U p1823)) (V p1834)
lemma p1836 : M 9 10 9 0 43 0 45 1 5 0 0 := J 0 0 0 p1822 (N 1 5 5 0 (U p1835))
lemma p1837 : M 14 10 9 4 39 0 59 1 0 0 0 := I 39 4 0 p1794 p1836
lemma p1838 : M 1 2 2 0 0 0 0 1 0 0 9 := P (by decide)
lemma p1839 : M 3 2 2 0 0 0 4 1 0 0 9 := I 0 0 0 p1838 (N 1 1 0 9 p549)
lemma p1840 : M 1 2 2 0 0 0 0 1 0 0 11 := P (by decide)
lemma p1841 : M 3 2 2 0 0 0 4 1 0 0 11 := I 0 0 0 p1840 (N 1 1 0 11 p549)
lemma p1842 : M 3 2 4 0 0 0 4 1 0 0 9 := K 4 0 0 p1839 p1841
lemma p1843 : M 3 5 4 0 8 0 7 1 0 0 9 := J 0 0 0 p1842 (N 1 0 2 9 (U p1733))
lemma p1844 : M 7 5 4 1 7 1 16 1 0 0 9 := I 7 0 1 p1843 (N 1 3 0 9 (V p1110))
lemma p1845 : M 3 2 2 0 0 0 4 1 0 0 13 := I 0 0 0 p955 (N 1 1 0 13 p549)
lemma p1846 : M 1 2 3 0 0 0 0 1 0 0 15 := P (by decide)
lemma p1847 : M 3 2 3 0 0 0 4 1 0 0 15 := I 0 0 0 p1846 (N 1 1 0 15 p1710)
lemma p1848 : M 3 2 5 0 0 0 4 1 0 0 13 := K 4 0 0 p1845 p1847
lemma p1849 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U p100)) p1733
lemma p1850 : M 3 5 5 0 10 0 7 1 0 0 13 := J 0 0 0 p1848 (N 1 0 2 13 (U p1849))
lemma p1851 : Aug 1 4 5 1 9 1 0 := matrix_leaf (by decide)
lemma p1852 : Aug 4 5 5 2 8 1 8 := Z 8 1 1 (V (U p1851)) (V p1110)
lemma p1853 : M 7 5 5 2 8 1 15 1 0 0 13 := I 8 0 2 p1850 (N 1 3 0 13 p1852)
lemma p1854 : M 7 5 9 3 15 2 14 1 0 0 9 := K 14 1 2 p1844 p1853
lemma p1855 : Aug 2 5 6 2 13 0 2 := Z 2 0 2 (V (U p29)) p1204
lemma p1856 : Aug 2 5 7 2 16 0 2 := Z 2 0 2 (V (U p29)) p1855
lemma p1857 : Aug 3 4 5 0 7 6 3 := Z 3 0 0 (V (U p569)) (V p960)
lemma p1858 : Aug 3 5 5 0 10 3 6 := Z 6 0 0 (V (U p99)) (V p1857)
lemma p1859 : Aug 4 5 5 0 10 3 9 := X 10 0 0 p1226 p1858
lemma p1860 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U p1226) (U p1859)
lemma p1861 : Aug 5 5 6 0 3 15 10 := Z 10 0 0 (V (U p1226)) (V p1860)
lemma p1862 : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U p1226)) p1861
lemma p1863 : Aug 5 7 7 2 3 12 16 := Z 16 2 0 (V (U p1856)) (V p1862)
lemma p1864 : Aug 5 7 8 2 3 19 12 := Z 12 0 2 (V (U p1825)) (V p1863)
lemma p1865 : Aug 5 7 9 2 3 22 12 := Z 12 0 2 (V (U p1825)) p1864
lemma p1866 : M 7 10 9 5 37 0 26 1 0 0 9 := J 0 3 2 p1854 (N 1 0 5 9 (U p1865))
lemma p1867 : Aug 2 4 4 2 0 2 2 := Z 2 1 1 (V (U p8)) (V p793)
lemma p1868 : Aug 2 5 5 2 0 3 3 := Z 3 0 2 (V (U p430)) (V p1707)
lemma p1869 : Aug 2 5 6 2 0 4 3 := Z 3 0 2 (V (U p430)) p1868
lemma p1870 : Aug 2 6 6 3 0 3 3 := Z 3 1 2 (V (U p119)) (V p1869)
lemma p1871 : Aug 2 6 7 3 0 4 3 := Z 3 0 3 (V (U p441)) p1870
lemma p1872 : Aug 2 7 7 4 0 3 3 := Z 3 1 3 (V (U p742)) (V p1871)
lemma p1873 : Aug 2 7 8 5 0 3 2 := Z 2 1 4 (V (U p742)) p1872
lemma p1874 : Aug 2 7 9 6 0 3 1 := Z 1 1 5 (V (U p742)) p1873
lemma p1875 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V (U p100)) p659
lemma p1876 : Aug 3 3 7 0 2 12 3 := Z 3 0 0 (V (U p100)) p1875
lemma p1877 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U p11)) p291
lemma p1878 : Aug 3 5 7 0 13 2 8 := Z 8 0 0 (V (U p1877)) p1724
lemma p1879 : Aug 3 7 8 0 25 11 2 := Z 2 0 0 (V (U p1876)) (V p1878)
lemma p1880 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma p1881 : Aug 3 6 6 0 4 6 10 := Z 10 0 0 (V p1875) (V p1875)
lemma p1882 : Aug 3 6 7 0 4 12 6 := Z 6 0 0 (V (U p1880)) (V p1881)
lemma p1883 : Aug 2 5 6 0 16 2 3 := Z 3 0 0 (V (U p328)) (V p1466)
lemma p1884 : Aug 4 5 5 0 10 2 10 := Z 10 0 0 (V (U p535)) (V p1471)
lemma p1885 : Aug 5 5 6 0 2 16 10 := Z 10 0 0 (V (U p1226)) (V p1725)
lemma p1886 : Aug 5 6 7 0 4 13 16 := Z 16 0 0 (V (U p1883)) (V p1885)
lemma p1887 : Aug 6 7 8 0 25 22 4 := Z 4 0 0 (V (U p1882)) (V (U p1886))
lemma p1888 : Aug 7 8 9 0 33 6 25 := Z 25 0 0 (V (U p1879)) (V (U p1887))
lemma p1889 : Aug 7 9 10 6 36 26 0 := Z 0 6 0 (V (U p1874)) (V p1888)
lemma p1890 : M 14 10 9 11 31 0 52 1 0 0 9 := I 31 5 6 p1866 (N 1 7 0 9 (V p1889))
lemma p1891 : M 14 10 18 15 70 0 48 1 0 0 0 := K 48 4 11 p1837 p1890
lemma p1892 : M 3 2 1 0 0 0 3 1 14 0 0 := R (by decide)
lemma p1893 : M 3 2 1 0 0 0 3 1 14 0 1 := R (by decide)
lemma p1894 : M 3 2 2 0 0 0 3 1 14 0 0 := K 3 0 0 p1892 p1893
lemma p1895 : M 3 2 4 1 1 0 2 1 14 0 0 := K 2 0 1 p1894 (N 1 14 0 2 (U (V p12)))
lemma p1896 : M 3 5 4 1 8 0 5 1 14 0 0 := J 0 1 0 p1895 (N 1 14 2 0 (U p1524))
lemma p1897 : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
lemma p1898 : M 3 5 8 1 20 0 5 1 14 0 0 := K 5 1 0 p1896 (N 1 14 0 4 (V p1734))
lemma p1899 : M 2 2 4 0 2 0 2 1 17 0 0 := K 2 0 0 p624 (N 1 17 0 2 (U p51))
lemma p1900 : M 2 5 4 0 10 0 4 1 17 0 0 := J 0 0 0 p1899 (N 1 17 2 0 p1515)
lemma p1901 : M 3 2 1 0 0 0 3 1 19 0 0 := R (by decide)
lemma p1902 : M 3 2 1 0 0 0 3 1 19 0 1 := R (by decide)
lemma p1903 : M 3 2 2 0 0 0 3 1 19 0 0 := K 3 0 0 p1901 p1902
lemma p1904 : M 3 2 4 0 2 0 3 1 19 0 0 := K 3 0 0 p1903 (N 1 19 0 2 (U (V p514)))
lemma p1905 : M 3 5 4 0 10 0 6 1 19 0 0 := J 0 0 0 p1904 (N 1 19 2 0 (U p1733))
lemma p1906 : M 5 5 4 0 10 0 10 1 17 0 0 := I 10 0 0 p1900 p1905
lemma p1907 : M 5 5 8 0 21 1 10 1 17 0 0 := K 10 0 0 p1906 (N 1 17 0 4 (U (V (U p1507))))
lemma p1908 : M 8 5 8 1 20 1 15 1 14 0 0 := I 20 1 0 p1898 p1907
lemma p1909 : Aug 3 5 6 1 16 0 5 := Z 5 0 1 (V (U p99)) p1746
lemma p1910 : Aug 3 5 7 1 19 0 5 := Z 5 0 1 (V (U p99)) p1909
lemma p1911 : Aug 3 5 8 1 22 0 5 := Z 5 0 1 (V (U p99)) p1910
lemma p1912 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U p1226) (U p1507)
lemma p1913 : Aug 5 5 6 0 1 17 10 := Z 10 0 0 (V (U p1226)) (V p1912)
lemma p1914 : Aug 5 5 7 0 1 20 10 := Z 10 0 0 (V (U p1226)) p1913
lemma p1915 : Aug 5 5 8 0 1 23 10 := Z 10 0 0 (V (U p1226)) p1914
lemma p1916 : Aug 5 8 8 1 1 15 22 := Z 22 1 0 (V (U p1911)) (V p1915)
lemma p1917 : M 8 10 8 2 35 0 37 1 14 0 0 := J 0 1 1 p1908 (N 1 14 5 0 (U p1916))
lemma p1918 : M 2 2 1 0 0 0 2 1 22 0 0 := R (by decide)
lemma p1919 : M 2 2 1 0 0 0 2 1 22 0 1 := R (by decide)
lemma p1920 : M 2 2 2 0 0 0 2 1 22 0 0 := K 2 0 0 p1918 p1919
lemma p1921 : M 2 2 4 0 2 0 2 1 22 0 0 := K 2 0 0 p1920 (N 1 22 0 2 (U p51))
lemma p1922 : M 2 2 1 0 0 0 2 1 24 0 0 := R (by decide)
lemma p1923 : M 2 2 1 0 0 0 2 1 24 0 1 := R (by decide)
lemma p1924 : M 2 2 2 0 0 0 2 1 24 0 0 := K 2 0 0 p1922 p1923
lemma p1925 : M 2 2 4 0 2 0 2 1 24 0 0 := K 2 0 0 p1924 (N 1 24 0 2 (U p51))
lemma p1926 : M 4 2 4 0 2 0 4 1 22 0 0 := I 2 0 0 p1921 p1925
lemma p1927 : M 4 5 4 0 8 0 10 1 22 0 0 := J 0 0 0 p1926 (N 1 22 2 0 (U p1470))
lemma p1928 : M 4 5 8 0 18 0 10 1 22 0 0 := K 10 0 0 p1927 (N 1 22 0 4 (V p1471))
lemma p1929 : M 2 2 1 0 0 0 2 1 26 0 0 := R (by decide)
lemma p1930 : M 2 2 1 0 0 0 2 1 26 0 1 := R (by decide)
lemma p1931 : M 2 2 2 0 0 1 2 1 26 0 1 := K 2 0 0 p1930 (N 1 26 0 2 (V (U p1)))
lemma p1932 : M 2 2 3 0 0 1 2 1 26 0 0 := K 2 0 0 p1929 p1931
lemma p1933 : M 2 2 1 0 0 0 2 1 28 0 0 := R (by decide)
lemma p1934 : M 2 2 1 0 0 0 2 1 28 0 1 := R (by decide)
lemma p1935 : M 2 2 2 0 0 1 2 1 28 0 1 := K 2 0 0 p1934 (N 1 28 0 2 (V (U p1)))
lemma p1936 : M 2 2 3 0 0 1 2 1 28 0 0 := K 2 0 0 p1933 p1935
lemma p1937 : M 4 2 3 0 0 2 4 1 26 0 0 := I 0 0 0 p1932 p1936
lemma p1938 : M 4 5 3 1 4 1 7 1 26 0 0 := J 1 0 1 p1937 (N 1 26 2 0 (U (V p1423)))
lemma p1939 : Aug 4 5 5 1 12 1 7 := Z 7 0 1 (V (U p36)) (V (U p1110))
lemma p1940 : M 4 5 8 2 16 2 6 1 26 0 0 := K 6 1 1 p1938 (N 1 26 0 3 p1939)
lemma p1941 : M 8 5 8 2 16 2 16 1 22 0 0 := I 16 0 2 p1928 p1940
lemma p1942 : Aug 2 4 5 0 7 4 2 := Z 2 0 0 (V (U p185)) (V p1718)
lemma p1943 : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U p29)) (V p1942)
lemma p1944 : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V (U p29)) p1943
lemma p1945 : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V (U p29)) p1944
lemma p1946 : Aug 2 5 8 0 19 2 4 := Z 4 0 0 (V (U p29)) p1945
lemma p1947 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V p237) (V p433)
lemma p1948 : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U p1947)) (V (U p1477))
lemma p1949 : Aug 5 8 8 2 2 17 17 := Z 17 0 2 (V (U p1946)) (V p1478)
lemma p1950 : M 8 10 8 4 33 0 33 1 22 0 0 := J 0 2 2 p1941 (N 1 22 5 0 (U p1949))
lemma p1951 : M 16 10 8 6 31 0 70 1 14 0 0 := I 31 2 4 p1917 p1950
lemma p1952 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 (V (U p1)) p350
lemma p1953 : Aug 2 2 9 1 2 6 1 := Z 1 0 1 (V (U p1)) p1952
lemma p1954 : Aug 2 6 7 1 19 2 3 := Z 3 0 1 (V (U p28)) p1572
lemma p1955 : Aug 2 7 8 2 23 4 1 := Z 1 1 1 (V (U p350)) (V p1954)
lemma p1956 : Aug 2 8 8 2 28 1 4 := Z 4 0 2 (V (U p216)) (V p1955)
lemma p1957 : Aug 2 8 9 2 33 1 4 := Z 4 0 2 (V (U p216)) p1956
lemma p1958 : Aug 2 9 10 3 39 5 0 := Z 0 1 2 (V (U p1953)) (V p1957)
lemma p1959 : Aug 2 10 10 3 45 0 5 := Z 5 0 3 (V (U p1316)) (V p1958)
lemma p1960 : Aug 1 4 10 0 20 5 0 := matrix_leaf (by decide)
lemma p1961 : Aug 2 4 6 1 0 5 3 := Z 3 0 1 (V (U p279)) p1705
lemma p1962 : Aug 2 4 7 1 0 6 3 := Z 3 0 1 (V (U p279)) p1961
lemma p1963 : Aug 2 4 8 1 0 7 3 := Z 3 0 1 (V (U p279)) p1962
lemma p1964 : Aug 2 4 9 1 0 8 3 := Z 3 0 1 (V (U p279)) p1963
lemma p1965 : Aug 1 4 8 0 16 4 0 := matrix_leaf (by decide)
lemma p1966 : Aug 4 4 7 0 1 13 8 := Z 8 0 0 (V (U p113)) p615
lemma p1967 : Aug 4 7 8 0 26 16 1 := Z 1 0 0 (V (U p1966)) (V (U p1966))
lemma p1968 : Aug 4 8 8 0 30 1 16 := Z 16 0 0 (V (U p1965)) (V p1967)
lemma p1969 : Aug 4 8 9 0 34 1 16 := Z 16 0 0 (V (U p1965)) p1968
lemma p1970 : Aug 4 9 10 1 42 19 0 := Z 0 1 0 (V (U p1964)) (V p1969)
lemma p1971 : Aug 4 10 10 1 47 0 19 := Z 19 0 1 (V (U p1960)) (V p1970)
lemma p1972 : Aug 1 8 10 0 40 5 0 := matrix_leaf (by decide)
lemma p1973 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma p1974 : Aug 2 6 6 2 0 4 4 := Z 4 0 2 (V (U p441)) (V p1869)
lemma p1975 : Aug 2 6 7 2 0 5 4 := Z 4 0 2 (V (U p441)) p1974
lemma p1976 : Aug 2 7 7 2 0 5 5 := Z 5 0 2 (V (U p1973)) (V p1975)
lemma p1977 : Aug 2 7 8 2 0 6 5 := Z 5 0 2 (V (U p1973)) p1976
lemma p1978 : Aug 2 8 8 2 0 6 6 := Z 6 0 2 (V (U p1562)) (V p1977)
lemma p1979 : Aug 2 8 9 2 0 7 6 := Z 6 0 2 (V (U p1562)) p1978
lemma p1980 : Aug 1 8 8 0 32 0 4 := matrix_leaf (by decide)
lemma p1981 : Aug 7 8 8 0 32 2 26 := Z 26 0 0 (V (U p1967)) (V (U p1967))
lemma p1982 : Aug 8 8 8 0 2 30 32 := Z 32 0 0 (V (U p1980)) (V (U p1981))
lemma p1983 : Aug 8 8 9 0 2 34 32 := Z 32 0 0 (V (U p1980)) p1982
lemma p1984 : Aug 8 9 10 2 41 38 0 := Z 0 2 0 (V (U p1979)) (V (U p1983))
lemma p1985 : Aug 8 10 10 2 46 0 38 := Z 38 0 2 (V (U p1972)) (V p1984)
lemma p1986 : Aug 10 10 12 3 0 57 45 := Z 45 1 2 (V (U p1971)) (V (U p1985))
lemma p1987 : Aug 10 10 14 6 0 62 42 := Z 42 3 3 (V (U p1959)) p1986
lemma p1988 : Aug 10 10 16 9 0 67 39 := Z 39 3 6 (V (U p1959)) p1987
lemma p1989 : M 16 10 18 15 70 0 61 1 14 0 0 := K 61 6 9 p1951 (N 1 14 0 8 (U (V p1988)))
lemma p1990 : M 30 10 18 30 55 0 109 1 0 0 0 := I 55 15 15 p1891 p1989
lemma p1991 : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma p1992 : M 3 2 2 0 0 0 4 1 0 0 18 := I 0 0 0 p1991 (N 1 1 0 18 p549)
lemma p1993 : M 3 2 2 0 0 0 4 1 0 0 20 := I 0 0 0 p692 (N 1 1 0 20 p549)
lemma p1994 : M 3 2 4 0 0 0 4 1 0 0 18 := K 4 0 0 p1992 p1993
lemma p1995 : M 3 5 4 0 8 0 7 1 0 0 18 := J 0 0 0 p1994 (N 1 0 2 18 (U p1733))
lemma p1996 : M 6 5 4 1 7 1 13 1 0 0 18 := I 7 0 1 p1995 (N 1 3 0 18 (V p1538))
lemma p1997 : M 3 2 2 0 0 0 4 1 0 0 22 := I 0 0 0 p694 (N 1 1 0 22 p549)
lemma p1998 : M 1 2 2 0 0 0 0 1 0 0 24 := P (by decide)
lemma p1999 : M 3 2 2 0 0 0 4 1 0 0 24 := I 0 0 0 p1998 (N 1 1 0 24 p549)
lemma p2000 : M 3 2 4 0 0 0 4 1 0 0 22 := K 4 0 0 p1997 p1999
lemma p2001 : M 3 5 4 0 8 0 7 1 0 0 22 := J 0 0 0 p2000 (N 1 0 2 22 (U p1733))
lemma p2002 : M 6 5 4 1 7 1 13 1 0 0 22 := I 7 0 1 p2001 (N 1 3 0 22 (V p1538))
lemma p2003 : M 6 5 8 2 14 2 12 1 0 0 18 := K 12 1 1 p1996 p2002
lemma p2004 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U p433)) (V p1110)
lemma p2005 : Aug 5 6 8 2 2 18 11 := Z 11 1 1 (V (U p2004)) (V (U p2004))
lemma p2006 : M 6 10 8 4 32 0 23 1 0 0 18 := J 0 2 2 p2003 (N 1 0 5 18 (U p2005))
lemma p2007 : Aug 2 5 6 2 11 2 1 := Z 1 1 1 (V p108) (V p1467)
lemma p2008 : Aug 2 6 6 2 15 1 2 := Z 2 0 2 (V (U p28)) (V p2007)
lemma p2009 : Aug 6 6 6 3 2 12 14 := Z 14 2 1 (V (U p2008)) (V (U p1588))
lemma p2010 : Aug 6 6 8 5 16 17 0 := Z 0 2 3 (U (V (U p1574))) (V (U p2009))
lemma p2011 : Aug 6 8 8 7 22 0 14 := Z 14 2 5 (V (U p437)) (V (U p2010))
lemma p2012 : Aug 8 8 8 8 0 21 21 := Z 21 1 7 (V (U p1570)) (V (U p2011))
lemma p2013 : Aug 8 8 9 8 21 28 0 := Z 0 0 8 (V (U p1584)) (V (U p2012))
lemma p2014 : Aug 8 8 10 8 28 28 0 := Z 0 0 8 (V (U p1584)) (U p2013)
lemma p2015 : M 14 10 8 12 24 0 51 1 0 0 18 := I 24 4 8 p2006 (N 1 6 0 18 (V p2014))
lemma p2016 : M 1 2 2 0 0 0 0 1 0 0 26 := P (by decide)
lemma p2017 : M 3 2 2 0 0 0 4 1 0 0 26 := I 0 0 0 p2016 (N 1 1 0 26 p549)
lemma p2018 : M 1 2 3 0 0 0 0 1 0 0 28 := P (by decide)
lemma p2019 : M 3 2 3 0 0 0 4 1 0 0 28 := I 0 0 0 p2018 (N 1 1 0 28 p1710)
lemma p2020 : M 3 2 5 0 0 0 4 1 0 0 26 := K 4 0 0 p2017 p2019
lemma p2021 : M 3 5 5 0 10 0 7 1 0 0 26 := J 0 0 0 p2020 (N 1 0 2 26 (U p1849))
lemma p2022 : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
lemma p2023 : Aug 3 4 5 0 8 9 0 := Z 0 0 0 (V (U p2022)) (V p529)
lemma p2024 : Aug 3 5 5 0 10 0 9 := Z 9 0 0 (V (U p394)) (V p2023)
lemma p2025 : M 6 5 5 0 10 0 16 1 0 0 26 := I 10 0 0 p2021 (N 1 3 0 26 p2024)
lemma p2026 : M 1 2 2 0 0 0 0 1 0 0 31 := P (by decide)
lemma p2027 : M 3 2 2 0 0 0 4 1 0 0 31 := I 0 0 0 p2026 (N 1 1 0 31 p549)
lemma p2028 : M 1 2 3 0 0 0 0 1 0 0 33 := P (by decide)
lemma p2029 : M 3 2 3 0 0 0 4 1 0 0 33 := I 0 0 0 p2028 (N 1 1 0 33 p1710)
lemma p2030 : M 3 2 5 0 0 0 4 1 0 0 31 := K 4 0 0 p2027 p2029
lemma p2031 : M 3 5 5 0 10 0 7 1 0 0 31 := J 0 0 0 p2030 (N 1 0 2 31 (U p1849))
lemma p2032 : M 6 5 5 0 10 0 16 1 0 0 31 := I 10 0 0 p2031 (N 1 3 0 31 p2024)
lemma p2033 : M 6 5 10 0 20 0 16 1 0 0 26 := K 16 0 0 p2025 p2032
lemma p2034 : Aug 5 6 6 0 0 15 15 := Z 15 0 0 (V (U p1947)) (V (U p1472))
lemma p2035 : Aug 5 6 8 0 0 20 15 := Z 15 0 0 (V (U p1947)) p2034
lemma p2036 : Aug 5 6 10 0 0 25 15 := Z 15 0 0 (V (U p1947)) p2035
lemma p2037 : M 6 10 10 0 45 0 31 1 0 0 26 := J 0 0 0 p2033 (N 1 0 5 26 (U p2036))
lemma p2038 : Aug 2 6 7 2 3 4 4 := Z 4 0 2 (V (U p441)) p1574
lemma p2039 : Aug 2 7 8 3 4 5 3 := Z 3 1 2 (V p416) (V p2038)
lemma p2040 : Aug 2 8 8 3 8 3 5 := Z 5 0 3 (V (U p348)) (V p2039)
lemma p2041 : Aug 2 8 9 3 12 3 5 := Z 5 0 3 (V (U p348)) p2040
lemma p2042 : Aug 2 6 8 3 17 2 1 := Z 1 0 3 (V (U p28)) p1078
lemma p2043 : Aug 2 8 8 4 24 1 1 := Z 1 1 3 (V (U p1076)) (V p2042)
lemma p2044 : Aug 2 6 8 2 17 3 2 := Z 2 0 2 (V (U p28)) p244
lemma p2045 : Aug 1 6 6 0 6 0 5 := matrix_leaf (by decide)
lemma p2046 : Aug 6 6 6 6 0 8 12 := Z 12 0 6 (V (U p819)) (V (U p755))
lemma p2047 : Aug 6 6 7 6 12 13 0 := Z 0 0 6 (V (U p2045)) (U (V (U p2046)))
lemma p2048 : Aug 6 6 8 6 13 17 0 := Z 0 0 6 (V (U p2045)) (U p2047)
lemma p2049 : Aug 6 8 8 8 20 2 11 := Z 11 2 6 (V (U p2044)) (V (U p2048))
lemma p2050 : Aug 8 8 8 12 3 12 16 := Z 16 4 8 (V (U p2043)) (V (U p2049))
lemma p2051 : Aug 8 8 9 12 3 21 12 := Z 12 0 12 (V (U p228)) (V p2050)
lemma p2052 : Aug 8 9 10 15 24 17 0 := Z 0 3 12 (V (U p2041)) (V (U p2051))
lemma p2053 : Aug 8 10 10 15 30 0 17 := Z 17 0 15 (V (U p1297)) (V p2052)
lemma p2054 : M 14 10 10 15 30 0 48 1 0 0 26 := I 30 0 15 p2037 (N 1 6 0 26 p2053)
lemma p2055 : M 14 10 18 27 54 0 36 1 0 0 18 := K 36 12 15 p2015 p2054
lemma p2056 : Aug 1 2 8 0 0 8 0 := matrix_leaf (by decide)
lemma p2057 : Aug 2 2 8 0 5 11 0 := Z 0 0 0 (V (U p50)) p239
lemma p2058 : Aug 1 2 6 0 0 0 2 := matrix_leaf (by decide)
lemma p2059 : Aug 2 6 7 0 9 11 0 := Z 0 0 0 (V (U p2058)) (V p334)
lemma p2060 : Aug 2 6 8 0 15 11 0 := Z 0 0 0 (V (U p327)) p2059
lemma p2061 : Aug 2 8 8 0 20 0 11 := Z 11 0 0 (V p2057) (V p2060)
lemma p2062 : Aug 2 8 9 0 28 11 0 := Z 0 0 0 (V (U p2056)) (V p2061)
lemma p2063 : Aug 2 8 10 0 36 11 0 := Z 0 0 0 (V (U p2056)) p2062
lemma p2064 : Aug 2 10 10 0 45 0 11 := Z 11 0 0 (V p1601) (V p2063)
lemma p2065 : Aug 2 10 12 0 54 0 11 := Z 11 0 0 (V p1601) p2064
lemma p2066 : Aug 2 10 14 0 63 0 11 := Z 11 0 0 (V p1601) p2065
lemma p2067 : Aug 1 2 9 0 4 7 0 := matrix_leaf (by decide)
lemma p2068 : Aug 2 8 9 4 22 4 0 := Z 0 0 4 (V (U p1275)) (V p355)
lemma p2069 : Aug 2 9 9 4 27 0 4 := Z 4 0 4 (V (U p1054)) (V p2068)
lemma p2070 : Aug 2 9 10 4 34 4 0 := Z 0 0 4 (V (U p2067)) (V p2069)
lemma p2071 : Aug 2 10 10 4 40 0 4 := Z 4 0 4 (V (U p1316)) (V p2070)
lemma p2072 : Aug 2 10 11 4 46 0 4 := Z 4 0 4 (V (U p1316)) p2071
lemma p2073 : Aug 2 10 12 4 52 0 4 := Z 4 0 4 (V (U p1316)) p2072
lemma p2074 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
lemma p2075 : Aug 2 2 9 0 1 8 2 := Z 2 0 0 (V (U p1)) p1642
lemma p2076 : Aug 2 8 9 1 32 0 7 := Z 7 0 1 (V (U p348)) p1570
lemma p2077 : Aug 2 9 10 1 40 9 0 := Z 0 0 1 (V (U p2075)) (V p2076)
lemma p2078 : Aug 2 10 10 1 45 0 9 := Z 9 0 1 (V (U p2074)) (V p2077)
lemma p2079 : Aug 2 8 8 3 4 4 5 := Z 5 0 3 (V (U p1562)) (V p2039)
lemma p2080 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V (U p9)) p1718
lemma p2081 : Aug 2 5 6 0 9 6 2 := Z 2 0 0 (V (U p200)) (V p2080)
lemma p2082 : Aug 2 6 6 0 12 2 6 := Z 6 0 0 (V (U p120)) (V p2081)
lemma p2083 : Aug 2 6 7 0 17 6 2 := Z 2 0 0 (V (U p429)) (V p2082)
lemma p2084 : Aug 2 6 8 0 22 6 2 := Z 2 0 0 (V (U p429)) p2083
lemma p2085 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U p91)) p293
lemma p2086 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U p100)) p1524
lemma p2087 : Aug 3 5 6 0 13 9 1 := Z 1 0 0 (V (U p2085)) (V (U p2086))
lemma p2088 : Aug 5 6 6 0 18 2 13 := Z 13 0 0 (V (U p2087)) (V (U p2087))
lemma p2089 : Aug 6 6 6 0 2 16 18 := Z 18 0 0 (V (U p819)) (V (U p2088))
lemma p2090 : Aug 6 6 8 2 20 22 0 := Z 0 2 0 (V (U p1974)) (V (U p2089))
lemma p2091 : Aug 6 8 8 2 28 2 20 := Z 20 0 2 (V (U p2084)) (V (U p2090))
lemma p2092 : Aug 8 8 8 4 3 24 26 := Z 26 2 2 (V (U p1956)) (V (U p2091))
lemma p2093 : Aug 8 8 10 7 29 30 0 := Z 0 3 4 (U (V (U p2079))) (V (U p2092))
lemma p2094 : Aug 8 10 10 9 37 0 27 := Z 27 2 7 (V (U p1606)) (V (U p2093))
lemma p2095 : Aug 10 10 10 10 0 36 36 := Z 36 1 9 (V (U p2078)) (V (U p2094))
lemma p2096 : Aug 10 10 12 11 0 45 35 := Z 35 1 10 (V (U p2078)) p2095
lemma p2097 : Aug 10 12 12 15 0 39 41 := Z 41 4 11 (V (U p2073)) (V p2096)
lemma p2098 : Aug 10 12 14 18 0 47 36 := Z 36 3 15 (V (U p1608)) (V p2097)
lemma p2099 : Aug 10 14 14 21 0 42 44 := Z 44 3 18 (V (U p1609)) (V p2098)
lemma p2100 : Aug 10 14 16 21 0 55 42 := Z 42 0 21 (V (U p2066)) (V p2099)
lemma p2101 : Aug 10 16 16 24 0 48 52 := Z 52 3 21 (V (U p1640)) (V p2100)
lemma p2102 : Aug 10 16 18 27 0 54 49 := Z 49 3 24 (V (U p1640)) p2101
lemma p2103 : M 30 10 18 54 27 0 85 1 0 0 18 := I 27 27 27 p2055 (N 1 14 0 18 (U p2102))
lemma p2104 : M 30 10 36 84 82 0 55 1 0 0 0 := K 55 30 54 p1990 p2103
lemma p2105 : M 3 2 1 0 0 0 3 1 30 0 0 := R (by decide)
lemma p2106 : M 3 2 1 0 0 0 3 1 30 0 1 := R (by decide)
lemma p2107 : M 3 2 2 0 0 0 3 1 30 0 0 := K 3 0 0 p2105 p2106
lemma p2108 : M 3 2 4 0 2 0 3 1 30 0 0 := K 3 0 0 p2107 (N 1 30 0 2 (U (V p514)))
lemma p2109 : M 3 5 4 0 10 0 6 1 30 0 0 := J 0 0 0 p2108 (N 1 30 2 0 (U p1733))
lemma p2110 : M 1 2 2 0 2 0 0 1 33 0 0 := P (by decide)
lemma p2111 : M 1 2 2 0 2 0 0 1 34 0 0 := P (by decide)
lemma p2112 : M 2 2 2 0 2 0 0 1 33 0 0 := I 2 0 0 p2110 p2111
lemma p2113 : M 2 2 4 0 4 2 0 1 33 0 0 := K 0 0 0 p2112 (N 1 33 0 2 (V (U p51)))
lemma p2114 : M 1 2 2 0 2 0 0 1 35 0 0 := P (by decide)
lemma p2115 : M 1 2 2 0 2 0 0 1 36 0 0 := P (by decide)
lemma p2116 : M 2 2 2 0 2 0 0 1 35 0 0 := I 2 0 0 p2114 p2115
lemma p2117 : M 2 2 4 0 4 2 0 1 35 0 0 := K 0 0 0 p2116 (N 1 35 0 2 (V (U p51)))
lemma p2118 : M 4 2 4 0 4 4 0 1 33 0 0 := I 4 0 0 p2113 p2117
lemma p2119 : M 4 5 4 2 8 2 2 1 33 0 0 := J 2 0 2 p2118 (N 1 33 2 0 (U (V p1026)))
lemma p2120 : M 7 5 4 2 8 2 8 1 30 0 0 := I 8 0 2 p2109 p2119
lemma p2121 : Aug 4 5 5 2 4 2 10 := Z 10 0 2 (V (U p749)) (V p559)
lemma p2122 : Aug 4 5 6 2 6 2 10 := Z 10 0 2 (V (U p749)) p2121
lemma p2123 : Aug 4 5 7 2 8 2 10 := Z 10 0 2 (V (U p749)) p2122
lemma p2124 : M 7 5 8 4 18 4 6 1 30 0 0 := K 6 2 2 p2120 (N 1 30 0 4 (U (V (U p2123))))
lemma p2125 : Aug 2 5 6 1 19 1 1 := Z 1 0 1 (V (U p1007)) p1197
lemma p2126 : Aug 2 5 7 1 23 1 1 := Z 1 0 1 (V (U p1007)) p2125
lemma p2127 : Aug 4 5 6 2 18 2 2 := Z 2 0 2 (V (U p748)) p1198
lemma p2128 : Aug 5 6 6 3 3 3 17 := Z 17 1 2 (V (U p2125)) (V (U p2127))
lemma p2129 : Aug 5 6 7 3 3 21 3 := Z 3 0 3 (V (U p747)) (V p2128)
lemma p2130 : Aug 5 7 8 4 4 4 20 := Z 20 1 3 (V (U p2126)) (V p2129)
lemma p2131 : M 7 10 8 8 22 0 26 1 30 0 0 := J 0 4 4 p2124 (N 1 30 5 0 (U p2130))
lemma p2132 : M 2 2 1 0 0 0 2 1 37 0 0 := R (by decide)
lemma p2133 : M 2 2 1 0 0 0 2 1 37 0 1 := R (by decide)
lemma p2134 : M 2 2 2 0 0 0 2 1 37 0 0 := K 2 0 0 p2132 p2133
lemma p2135 : M 2 2 4 0 1 1 2 1 37 0 0 := K 2 0 0 p2134 (N 1 37 0 2 p10)
lemma p2136 : M 2 2 1 0 0 0 2 1 39 0 0 := R (by decide)
lemma p2137 : M 2 2 1 0 0 0 2 1 39 0 1 := R (by decide)
lemma p2138 : M 2 2 2 0 0 0 2 1 39 0 0 := K 2 0 0 p2136 p2137
lemma p2139 : M 2 2 4 0 1 1 2 1 39 0 0 := K 2 0 0 p2138 (N 1 39 0 2 p10)
lemma p2140 : M 4 2 4 0 1 2 4 1 37 0 0 := I 1 0 0 p2135 p2139
lemma p2141 : M 4 5 4 1 7 1 7 1 37 0 0 := J 1 0 1 p2140 (N 1 37 2 0 (U (V p1525)))
lemma p2142 : M 4 5 8 1 14 5 7 1 37 0 0 := K 7 1 0 p2141 (N 1 37 0 4 (V p1514))
lemma p2143 : M 2 2 1 0 0 0 2 1 41 0 0 := R (by decide)
lemma p2144 : M 2 2 1 0 0 0 2 1 41 0 1 := R (by decide)
lemma p2145 : M 2 2 2 0 0 0 2 1 41 0 0 := K 2 0 0 p2143 p2144
lemma p2146 : M 2 2 4 0 2 0 2 1 41 0 0 := K 2 0 0 p2145 (N 1 41 0 2 (U p51))
lemma p2147 : M 2 2 1 0 0 0 2 1 43 0 0 := R (by decide)
lemma p2148 : M 2 2 1 0 0 0 2 1 43 0 1 := R (by decide)
lemma p2149 : M 2 2 2 0 0 0 2 1 43 0 0 := K 2 0 0 p2147 p2148
lemma p2150 : M 2 2 4 0 2 0 2 1 43 0 0 := K 2 0 0 p2149 (N 1 43 0 2 (U p51))
lemma p2151 : M 4 2 4 0 2 0 4 1 41 0 0 := I 2 0 0 p2146 p2150
lemma p2152 : M 4 5 4 0 8 0 10 1 41 0 0 := J 0 0 0 p2151 (N 1 41 2 0 (U p1470))
lemma p2153 : M 4 5 8 4 11 0 6 1 41 0 0 := K 6 0 4 p2152 (N 1 41 0 4 (V p825))
lemma p2154 : M 8 5 8 5 10 5 13 1 37 0 0 := I 10 1 4 p2142 p2153
lemma p2155 : Aug 1 5 8 0 20 4 0 := matrix_leaf (by decide)
lemma p2156 : Aug 2 5 7 0 15 1 5 := Z 5 0 0 (V (U p430)) p1947
lemma p2157 : Aug 5 5 6 5 0 10 5 := Z 5 0 5 (V (U p1226)) (V p1739)
lemma p2158 : Aug 5 6 7 5 0 10 10 := Z 10 0 5 (V (U p1947)) (V p2157)
lemma p2159 : Aug 5 7 8 5 1 15 10 := Z 10 0 5 (V (U p2156)) (V p2158)
lemma p2160 : Aug 5 8 8 5 5 10 15 := Z 15 0 5 (V (U p2155)) (V p2159)
lemma p2161 : M 8 10 8 10 20 0 28 1 37 0 0 := J 0 5 5 p2154 (N 1 37 5 0 (U p2160))
lemma p2162 : M 15 10 8 18 12 0 54 1 30 0 0 := I 12 8 10 p2131 p2161
lemma p2163 : Aug 2 5 6 3 0 3 2 := Z 2 1 2 (V (U p431)) p1868
lemma p2164 : Aug 2 5 7 3 0 4 2 := Z 2 0 3 (V (U p430)) p2163
lemma p2165 : Aug 2 5 9 3 0 6 2 := Z 2 0 3 (V (U p430)) p1708
lemma p2166 : Aug 3 5 8 0 19 11 1 := Z 1 0 0 (V (U p2086)) (V p1724)
lemma p2167 : Aug 3 5 6 0 2 6 9 := Z 9 0 0 (V p2086) (V p2086)
lemma p2168 : Aug 5 6 8 0 22 19 2 := Z 2 0 0 (V (U p2167)) (V (U p1885))
lemma p2169 : Aug 5 8 9 0 33 3 19 := Z 19 0 0 (V (U p2166)) (V p2168)
lemma p2170 : Aug 2 7 7 3 0 4 4 := Z 4 0 3 (V (U p1973)) (V p1871)
lemma p2171 : Aug 2 7 8 3 0 5 4 := Z 4 0 3 (V (U p1973)) p2170
lemma p2172 : Aug 2 8 8 3 0 5 5 := Z 5 0 3 (V (U p1562)) (V p2171)
lemma p2173 : Aug 2 8 9 3 0 6 5 := Z 5 0 3 (V (U p1562)) p2172
lemma p2174 : Aug 2 4 6 0 9 0 5 := Z 5 0 0 (V p236) p331
lemma p2175 : Aug 3 4 6 0 8 3 6 := Z 6 0 0 (V (U p18)) p961
lemma p2176 : Aug 3 4 7 0 10 3 6 := Z 6 0 0 (V (U p18)) p2175
lemma p2177 : Aug 4 7 8 0 3 12 16 := Y 12 0 0 (U p1699) p1701
lemma p2178 : Aug 1 4 8 0 20 3 0 := matrix_leaf (by decide)
lemma p2179 : Aug 2 4 6 0 15 0 3 := Z 3 0 0 (V (U p236)) p504
lemma p2180 : Aug 4 4 6 0 0 15 6 := Z 6 0 0 (V (U p331)) (V p1666)
lemma p2181 : Aug 4 6 6 0 0 9 15 := Z 15 0 0 (V (U p2179)) (V p2180)
lemma p2182 : Aug 4 6 8 0 0 20 9 := Z 9 0 0 (V (U p2174)) (V p2181)
lemma p2183 : Aug 4 7 8 0 3 20 9 := Y 20 0 0 (U p2178) p2182
lemma p2184 : Aug 7 8 8 0 32 3 25 := Y 3 0 0 (U p2177) (U p2183)
lemma p2185 : Aug 8 8 8 0 3 29 32 := Z 32 0 0 (V (U p1980)) (V (U p2184))
lemma p2186 : Aug 8 8 9 0 3 33 32 := Z 32 0 0 (V (U p1980)) p2185
lemma p2187 : Aug 9 10 13 6 58 0 36 := Z 36 3 3 (V (U p1749)) (V (U p1717))
lemma p2188 : Aug 9 10 15 9 63 0 33 := Z 33 3 6 (V (U p1958)) p2187
lemma p2189 : M 15 10 17 27 45 0 45 1 30 0 0 := K 45 18 9 p2162 (N 1 30 0 8 (U (V (U p2188))))
lemma p2190 : M 2 2 1 0 0 0 2 1 45 0 0 := R (by decide)
lemma p2191 : M 2 2 1 0 0 0 2 1 45 0 1 := R (by decide)
lemma p2192 : M 2 2 2 0 0 0 2 1 45 0 0 := K 2 0 0 p2190 p2191
lemma p2193 : M 2 2 4 0 2 0 2 1 45 0 0 := K 2 0 0 p2192 (N 1 45 0 2 (U p51))
lemma p2194 : M 2 5 4 0 10 0 4 1 45 0 0 := J 0 0 0 p2193 (N 1 45 2 0 p1515)
lemma p2195 : M 2 5 8 0 17 2 4 1 45 0 0 := K 4 0 0 p2194 (N 1 45 0 4 (V p1942))
lemma p2196 : M 2 2 1 0 0 0 2 1 47 0 0 := R (by decide)
lemma p2197 : M 2 2 1 0 0 0 2 1 47 0 1 := R (by decide)
lemma p2198 : M 2 2 2 0 0 0 2 1 47 0 0 := K 2 0 0 p2196 p2197
lemma p2199 : M 2 2 4 0 2 0 2 1 47 0 0 := K 2 0 0 p2198 (N 1 47 0 2 (U p51))
lemma p2200 : M 2 5 4 0 8 0 5 1 47 0 0 := J 0 0 0 p2199 (N 1 47 2 0 p711)
lemma p2201 : M 2 2 1 0 0 0 2 1 49 0 0 := R (by decide)
lemma p2202 : M 2 2 1 0 0 0 2 1 49 0 1 := R (by decide)
lemma p2203 : M 2 2 2 0 0 0 2 1 49 0 0 := K 2 0 0 p2201 p2202
lemma p2204 : M 2 2 4 0 2 0 2 1 49 0 0 := K 2 0 0 p2203 (N 1 49 0 2 (U p51))
lemma p2205 : M 2 2 1 0 0 0 2 1 51 0 0 := R (by decide)
lemma p2206 : M 2 2 1 0 0 0 2 1 51 0 1 := R (by decide)
lemma p2207 : M 2 2 2 0 0 0 2 1 51 0 0 := K 2 0 0 p2205 p2206
lemma p2208 : M 2 2 4 0 2 0 2 1 51 0 0 := K 2 0 0 p2207 (N 1 51 0 2 (U p51))
lemma p2209 : M 4 2 4 0 2 0 4 1 49 0 0 := I 2 0 0 p2204 p2208
lemma p2210 : M 4 5 4 0 8 0 10 1 49 0 0 := J 0 0 0 p2209 (N 1 49 2 0 (U p1470))
lemma p2211 : M 6 5 4 0 8 0 15 1 47 0 0 := I 8 0 0 p2200 p2210
lemma p2212 : M 6 5 8 2 15 0 13 1 47 0 0 := K 13 0 2 p2211 (N 1 47 0 4 (U (V (U p1477))))
lemma p2213 : M 8 5 8 2 15 2 17 1 45 0 0 := I 15 0 2 p2195 p2212
lemma p2214 : Aug 3 5 5 2 11 0 4 := Z 4 0 2 (V (U p99)) (V p1500)
lemma p2215 : Aug 3 5 6 2 14 0 4 := Z 4 0 2 (V (U p99)) p2214
lemma p2216 : Aug 3 5 7 2 17 0 4 := Z 4 0 2 (V (U p99)) p2215
lemma p2217 : Aug 3 5 8 2 20 0 4 := Z 4 0 2 (V (U p99)) p2216
lemma p2218 : Aug 5 5 7 0 2 19 10 := Z 10 0 0 (V (U p1226)) p1885
lemma p2219 : Aug 5 5 8 0 2 22 10 := Z 10 0 0 (V (U p1226)) p2218
lemma p2220 : Aug 5 8 8 2 2 14 20 := Z 20 2 0 (V (U p2217)) (V p2219)
lemma p2221 : M 8 10 8 4 29 0 37 1 45 0 0 := J 0 2 2 p2213 (N 1 45 5 0 (U p2220))
lemma p2222 : M 2 2 1 0 0 0 2 1 53 0 0 := R (by decide)
lemma p2223 : M 2 2 1 0 0 0 2 1 53 0 1 := R (by decide)
lemma p2224 : M 2 2 2 0 0 0 2 1 53 0 0 := K 2 0 0 p2222 p2223
lemma p2225 : M 2 2 4 0 1 1 2 1 53 0 0 := K 2 0 0 p2224 (N 1 53 0 2 p10)
lemma p2226 : M 2 2 1 0 0 0 2 1 55 0 0 := R (by decide)
lemma p2227 : M 2 2 1 0 0 0 2 1 55 0 1 := R (by decide)
lemma p2228 : M 2 2 2 0 0 0 2 1 55 0 0 := K 2 0 0 p2226 p2227
lemma p2229 : M 2 2 4 0 1 1 2 1 55 0 0 := K 2 0 0 p2228 (N 1 55 0 2 p10)
lemma p2230 : M 4 2 4 0 1 2 4 1 53 0 0 := I 1 0 0 p2225 p2229
lemma p2231 : M 4 5 4 1 6 1 8 1 53 0 0 := J 1 0 1 p2230 (N 1 53 2 0 (U (V p1109)))
lemma p2232 : M 4 5 8 2 14 2 7 1 53 0 0 := K 7 1 1 p2231 (N 1 53 0 4 (V p1486))
lemma p2233 : M 2 2 1 0 0 0 2 1 57 0 0 := R (by decide)
lemma p2234 : M 2 2 1 0 0 0 2 1 57 0 1 := R (by decide)
lemma p2235 : M 2 2 2 0 0 0 2 1 57 0 0 := K 2 0 0 p2233 p2234
lemma p2236 : M 2 2 4 0 2 0 2 1 57 0 0 := K 2 0 0 p2235 (N 1 57 0 2 (U p51))
lemma p2237 : M 2 2 1 0 0 0 2 1 59 0 0 := R (by decide)
lemma p2238 : M 2 2 1 0 0 0 2 1 59 0 1 := R (by decide)
lemma p2239 : M 2 2 2 0 0 0 2 1 59 0 0 := K 2 0 0 p2237 p2238
lemma p2240 : M 2 2 4 0 2 0 2 1 59 0 0 := K 2 0 0 p2239 (N 1 59 0 2 (U p51))
lemma p2241 : M 4 2 4 0 2 0 4 1 57 0 0 := I 2 0 0 p2236 p2240
lemma p2242 : M 4 5 4 0 8 0 10 1 57 0 0 := J 0 0 0 p2241 (N 1 57 2 0 (U p1470))
lemma p2243 : M 4 5 8 1 15 1 9 1 57 0 0 := K 9 0 1 p2242 (N 1 57 0 4 (V p1110))
lemma p2244 : M 8 5 8 3 13 3 16 1 53 0 0 := I 13 2 1 p2232 p2243
lemma p2245 : Aug 2 5 6 1 13 1 3 := Z 3 0 1 (V (U p29)) p877
lemma p2246 : Aug 2 5 7 1 16 1 3 := Z 3 0 1 (V (U p29)) p2245
lemma p2247 : Aug 2 5 8 1 19 1 3 := Z 3 0 1 (V (U p29)) p2246
lemma p2248 : Aug 5 8 8 3 3 14 17 := Z 17 1 2 (V (U p2247)) (V p2005)
lemma p2249 : M 8 10 8 6 27 0 33 1 53 0 0 := J 0 3 3 p2244 (N 1 53 5 0 (U p2248))
lemma p2250 : M 16 10 8 10 23 0 70 1 45 0 0 := I 23 4 6 p2221 p2249
lemma p2251 : Aug 2 9 9 6 27 0 0 := Z 0 0 6 (V (U p1053)) (V p223)
lemma p2252 : Aug 2 9 10 6 33 0 0 := Z 0 0 6 (V (U p1053)) p2251
lemma p2253 : Aug 2 4 8 1 2 6 3 := Z 3 0 1 (V (U p279)) p669
lemma p2254 : Aug 2 4 9 1 2 7 3 := Z 3 0 1 (V (U p279)) p2253
lemma p2255 : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U p113)) (V (U p572))
lemma p2256 : Aug 4 4 5 0 3 7 8 := Z 8 0 0 (V (U p113)) p2255
lemma p2257 : Aug 4 5 6 1 10 11 2 := Z 2 1 0 (V (U p667)) (V (U p2256))
lemma p2258 : Aug 4 6 6 1 13 2 11 := Z 11 0 1 (V (U p1260)) (V p2257)
lemma p2259 : Aug 4 6 7 1 16 2 11 := Z 11 0 1 (V (U p1260)) p2258
lemma p2260 : Aug 4 7 8 2 21 14 1 := Z 1 1 1 (V (U p669)) (V p2259)
lemma p2261 : Aug 4 8 8 2 25 1 14 := Z 14 0 2 (V (U p1965)) (V p2260)
lemma p2262 : Aug 4 8 9 2 29 1 14 := Z 14 0 2 (V (U p1965)) p2261
lemma p2263 : Aug 4 9 10 3 36 17 0 := Z 0 1 2 (V (U p2254)) (V p2262)
lemma p2264 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
lemma p2265 : Aug 2 9 9 3 0 6 6 := Z 6 0 3 (V (U p2264)) (V p2173)
lemma p2266 : Aug 2 9 10 3 0 7 6 := Z 6 0 3 (V (U p2264)) p2265
lemma p2267 : Aug 1 3 9 0 9 0 2 := matrix_leaf (by decide)
lemma p2268 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V (U p100)) p2086
lemma p2269 : Aug 3 3 7 0 1 13 3 := Z 3 0 0 (V (U p100)) p2268
lemma p2270 : Aug 3 3 8 0 1 15 3 := Z 3 0 0 (V (U p100)) p2269
lemma p2271 : Aug 3 3 9 0 1 17 3 := Z 3 0 0 (V (U p100)) p2270
lemma p2272 : Aug 3 6 6 0 2 6 11 := Z 11 0 0 (V p2268) (V p2268)
lemma p2273 : Aug 3 6 7 0 2 13 6 := Z 6 0 0 (V (U p1880)) (V p2272)
lemma p2274 : Aug 3 6 8 0 2 15 6 := Z 6 0 0 (V (U p1880)) p2273
lemma p2275 : Aug 3 6 9 0 2 17 6 := Z 6 0 0 (V (U p1880)) p2274
lemma p2276 : Aug 3 9 9 0 3 9 17 := Z 17 0 0 (V p2271) (V p2275)
lemma p2277 : Aug 3 9 10 0 3 19 9 := Z 9 0 0 (V (U p2267)) (V p2276)
lemma p2278 : Aug 2 5 8 0 20 0 5 := Z 5 0 0 (V p237) p1947
lemma p2279 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V p237) p2278
lemma p2280 : Aug 3 5 6 0 13 3 6 := Z 6 0 0 (V (U p99)) p1858
lemma p2281 : Aug 3 5 7 0 16 3 6 := Z 6 0 0 (V (U p99)) p2280
lemma p2282 : Aug 3 5 8 0 19 3 6 := Z 6 0 0 (V (U p99)) p2281
lemma p2283 : Aug 3 5 9 0 22 3 6 := Z 6 0 0 (V (U p99)) p2282
lemma p2284 : Aug 3 5 10 0 25 3 6 := Z 6 0 0 (V (U p99)) p2283
lemma p2285 : Aug 5 5 10 0 3 25 11 := Y 25 0 0 (U p2279) (U p2284)
lemma p2286 : Aug 5 7 10 0 3 25 16 := Y 25 0 0 (U p2279) p2285
lemma p2287 : Aug 5 9 10 0 3 25 21 := Y 25 0 0 (U p2279) p2286
lemma p2288 : Aug 8 9 10 0 3 44 30 := X 3 0 0 p2277 p2287
lemma p2289 : Aug 9 10 10 3 51 0 36 := Y 0 3 0 (U p2266) (U p2288)
lemma p2290 : Aug 9 10 14 6 68 0 33 := Z 33 3 3 (V (U p2263)) p2289
lemma p2291 : Aug 9 10 16 12 68 0 27 := Z 27 6 6 (V (U p2252)) p2290
lemma p2292 : M 16 10 17 22 50 0 58 1 45 0 0 := K 58 10 12 p2250 (N 1 45 0 8 (U (V (U p2291))))
lemma p2293 : M 31 10 17 49 23 0 103 1 30 0 0 := I 23 27 22 p2189 p2292
lemma p2294 : Aug 2 10 10 5 35 0 3 := Z 3 0 5 (V (U p1316)) (V p1434)
lemma p2295 : Aug 2 10 11 5 41 0 3 := Z 3 0 5 (V (U p1316)) p2294
lemma p2296 : Aug 2 10 12 5 47 0 3 := Z 3 0 5 (V (U p1316)) p2295
lemma p2297 : Aug 2 10 13 5 53 0 3 := Z 3 0 5 (V (U p1316)) p2296
lemma p2298 : Aug 2 10 14 5 59 0 3 := Z 3 0 5 (V (U p1316)) p2297
lemma p2299 : Aug 2 10 15 5 65 0 3 := Z 3 0 5 (V (U p1316)) p2298
lemma p2300 : Aug 2 10 16 5 71 0 3 := Z 3 0 5 (V (U p1316)) p2299
lemma p2301 : Aug 2 10 17 5 77 0 3 := Z 3 0 5 (V (U p1316)) p2300
lemma p2302 : Aug 2 10 18 5 83 0 3 := Z 3 0 5 (V (U p1316)) p2301
lemma p2303 : Aug 2 10 19 5 89 0 3 := Z 3 0 5 (V (U p1316)) p2302
lemma p2304 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V (U p190)) p793
lemma p2305 : Aug 3 5 10 1 23 13 0 := Z 0 1 0 (V (U p2304)) p2166
lemma p2306 : Aug 2 5 5 1 0 4 4 := Z 4 0 1 (V (U p430)) (V p1705)
lemma p2307 : Aug 2 5 6 1 0 5 4 := Z 4 0 1 (V (U p430)) p2306
lemma p2308 : Aug 2 5 7 1 0 6 4 := Z 4 0 1 (V (U p430)) p2307
lemma p2309 : Aug 2 5 8 1 0 7 4 := Z 4 0 1 (V (U p430)) p2308
lemma p2310 : Aug 2 6 6 0 18 1 5 := Z 5 0 0 (V (U p238)) (V p1587)
lemma p2311 : Aug 2 6 8 0 23 7 1 := Z 1 0 0 (V (U p311)) (V p2310)
lemma p2312 : Aug 2 8 8 0 32 1 7 := Z 7 0 0 (V (U p308)) (V p2311)
lemma p2313 : Aug 3 8 8 0 32 1 11 := X 32 0 0 p1980 p2312
lemma p2314 : Aug 4 8 8 0 32 1 15 := X 32 0 0 p1980 p2313
lemma p2315 : Aug 5 8 8 0 32 1 19 := X 32 0 0 p1980 p2314
lemma p2316 : Aug 5 8 10 1 39 23 0 := Z 0 1 0 (V (U p2309)) (V p2315)
lemma p2317 : Aug 5 10 16 2 78 0 22 := Z 22 1 1 (V p2316) (V p2316)
lemma p2318 : Aug 5 10 19 3 91 0 21 := Z 21 1 2 (V (U p2305)) p2317
lemma p2319 : Aug 2 6 6 1 0 5 5 := Z 5 0 1 (V (U p441)) (V p2307)
lemma p2320 : Aug 2 6 7 1 0 6 5 := Z 5 0 1 (V (U p441)) p2319
lemma p2321 : Aug 2 7 7 1 0 6 6 := Z 6 0 1 (V (U p1973)) (V p2320)
lemma p2322 : Aug 2 7 8 1 0 7 6 := Z 6 0 1 (V (U p1973)) p2321
lemma p2323 : Aug 2 8 8 1 0 7 7 := Z 7 0 1 (V (U p1562)) (V p2322)
lemma p2324 : Aug 2 8 9 1 0 8 7 := Z 7 0 1 (V (U p1562)) p2323
lemma p2325 : Aug 6 8 8 0 32 1 23 := X 32 0 0 p1980 p2315
lemma p2326 : Aug 7 8 8 0 32 1 27 := X 32 0 0 p1980 p2325
lemma p2327 : Aug 8 8 8 0 1 31 32 := Z 32 0 0 (V (U p1980)) (V (U p2326))
lemma p2328 : Aug 8 8 9 0 1 35 32 := Z 32 0 0 (V (U p1980)) p2327
lemma p2329 : Aug 8 9 10 1 43 39 0 := Z 0 1 0 (V (U p2324)) (V (U p2328))
lemma p2330 : Aug 8 10 10 1 48 0 39 := Z 39 0 1 (V (U p1972)) (V p2329)
lemma p2331 : Aug 8 10 11 1 53 0 39 := Z 39 0 1 (V (U p1972)) p2330
lemma p2332 : Aug 8 10 12 1 58 0 39 := Z 39 0 1 (V (U p1972)) p2331
lemma p2333 : Aug 8 10 13 1 63 0 39 := Z 39 0 1 (V (U p1972)) p2332
lemma p2334 : Aug 8 10 14 1 68 0 39 := Z 39 0 1 (V (U p1972)) p2333
lemma p2335 : Aug 8 10 15 1 73 0 39 := Z 39 0 1 (V (U p1972)) p2334
lemma p2336 : Aug 8 10 16 1 78 0 39 := Z 39 0 1 (V (U p1972)) p2335
lemma p2337 : Aug 8 10 17 1 83 0 39 := Z 39 0 1 (V (U p1972)) p2336
lemma p2338 : Aug 8 10 18 1 88 0 39 := Z 39 0 1 (V (U p1972)) p2337
lemma p2339 : Aug 8 10 19 1 93 0 39 := Z 39 0 1 (V (U p1972)) p2338
lemma p2340 : Aug 1 10 16 0 80 0 5 := matrix_leaf (by decide)
lemma p2341 : Aug 10 15 16 2 0 78 72 := Z 72 1 1 (V (U p2335)) (V (U p2335))
lemma p2342 : Aug 10 16 16 2 0 77 78 := Z 78 0 2 (V (U p2340)) (V p2341)
lemma p2343 : Aug 10 16 17 2 0 82 78 := Z 78 0 2 (V (U p2340)) p2342
lemma p2344 : Aug 10 16 18 2 0 87 78 := Z 78 0 2 (V (U p2340)) p2343
lemma p2345 : Aug 10 16 19 2 0 92 78 := Z 78 0 2 (V (U p2340)) p2344
lemma p2346 : Aug 10 19 24 3 0 117 91 := Z 91 1 2 (V (U p2339)) (V p2345)
lemma p2347 : Aug 10 19 29 6 0 138 88 := Z 88 3 3 (V (U p2318)) p2346
lemma p2348 : Aug 10 19 31 11 0 141 83 := Z 83 5 6 (V (U p2303)) p2347
lemma p2349 : M 31 10 36 60 106 0 92 1 30 0 0 := K 92 49 11 p2293 (N 1 30 0 17 (U (V p2348)))
lemma p2350 : M 61 10 36 144 22 0 147 1 0 0 0 := I 22 84 60 p2104 p2349
lemma p2351 : M 1 2 2 0 0 0 0 1 0 0 36 := P (by decide)
lemma p2352 : M 3 2 2 0 0 0 4 1 0 0 36 := I 0 0 0 p2351 (N 1 1 0 36 p549)
lemma p2353 : M 1 2 2 0 0 0 0 1 0 0 38 := P (by decide)
lemma p2354 : M 3 2 2 0 0 0 4 1 0 0 38 := I 0 0 0 p2353 (N 1 1 0 38 p549)
lemma p2355 : M 3 2 4 0 0 0 4 1 0 0 36 := K 4 0 0 p2352 p2354
lemma p2356 : M 3 5 4 0 8 0 7 1 0 0 36 := J 0 0 0 p2355 (N 1 0 2 36 (U p1733))
lemma p2357 : M 7 5 4 1 7 1 16 1 0 0 36 := I 7 0 1 p2356 (N 1 3 0 36 (V p1110))
lemma p2358 : M 1 2 2 0 0 0 0 1 0 0 40 := P (by decide)
lemma p2359 : M 3 2 2 0 0 0 4 1 0 0 40 := I 0 0 0 p2358 (N 1 1 0 40 p549)
lemma p2360 : M 1 2 3 0 0 0 0 1 0 0 42 := P (by decide)
lemma p2361 : M 3 2 3 0 0 0 4 1 0 0 42 := I 0 0 0 p2360 (N 1 1 0 42 p1710)
lemma p2362 : M 3 2 5 0 0 0 4 1 0 0 40 := K 4 0 0 p2359 p2361
lemma p2363 : M 3 5 5 0 10 0 7 1 0 0 40 := J 0 0 0 p2362 (N 1 0 2 40 (U p1849))
lemma p2364 : M 7 5 5 0 10 2 17 1 0 0 40 := I 10 0 0 p2363 (N 1 3 0 40 p1884)
lemma p2365 : M 7 5 9 1 17 3 16 1 0 0 36 := K 16 1 0 p2357 p2364
lemma p2366 : Aug 4 5 6 1 15 1 7 := Z 7 0 1 (V (U p36)) p1939
lemma p2367 : Aug 4 5 7 1 18 1 7 := Z 7 0 1 (V (U p36)) p2366
lemma p2368 : Aug 5 7 7 3 1 11 16 := Z 16 2 1 (V (U p2216)) (V (U p2367))
lemma p2369 : Aug 5 7 8 3 1 19 11 := Z 11 0 3 (V (U p1825)) (V p2368)
lemma p2370 : Aug 5 7 9 3 1 22 11 := Z 11 0 3 (V (U p1825)) p2369
lemma p2371 : M 7 10 9 4 39 0 27 1 0 0 36 := J 0 1 3 p2365 (N 1 0 5 36 (U p2370))
lemma p2372 : M 15 10 9 6 37 0 65 1 0 0 36 := I 37 4 2 p2371 (N 1 7 0 36 (V p1984))
lemma p2373 : M 1 2 2 0 0 0 0 1 0 0 45 := P (by decide)
lemma p2374 : M 3 2 2 0 0 0 4 1 0 0 45 := I 0 0 0 p2373 (N 1 1 0 45 p549)
lemma p2375 : M 1 2 2 0 0 0 0 1 0 0 47 := P (by decide)
lemma p2376 : M 3 2 2 0 0 0 4 1 0 0 47 := I 0 0 0 p2375 (N 1 1 0 47 p549)
lemma p2377 : M 3 2 4 0 0 0 4 1 0 0 45 := K 4 0 0 p2374 p2376
lemma p2378 : M 3 5 4 0 8 0 7 1 0 0 45 := J 0 0 0 p2377 (N 1 0 2 45 (U p1733))
lemma p2379 : M 7 5 4 1 7 1 16 1 0 0 45 := I 7 0 1 p2378 (N 1 3 0 45 (V p1110))
lemma p2380 : M 1 2 2 0 0 0 0 1 0 0 49 := P (by decide)
lemma p2381 : M 3 2 2 0 0 0 4 1 0 0 49 := I 0 0 0 p2380 (N 1 1 0 49 p549)
lemma p2382 : M 1 2 3 0 0 0 0 1 0 0 51 := P (by decide)
lemma p2383 : M 3 2 3 0 0 0 4 1 0 0 51 := I 0 0 0 p2382 (N 1 1 0 51 p1710)
lemma p2384 : M 3 2 5 0 0 0 4 1 0 0 49 := K 4 0 0 p2381 p2383
lemma p2385 : M 3 5 5 0 10 0 7 1 0 0 49 := J 0 0 0 p2384 (N 1 0 2 49 (U p1849))
lemma p2386 : M 7 5 5 0 10 2 17 1 0 0 49 := I 10 0 0 p2385 (N 1 3 0 49 p1884)
lemma p2387 : M 7 5 9 1 17 3 16 1 0 0 45 := K 16 1 0 p2379 p2386
lemma p2388 : M 7 10 9 4 39 0 27 1 0 0 45 := J 0 1 3 p2387 (N 1 0 5 45 (U p2370))
lemma p2389 : M 15 10 9 6 37 0 65 1 0 0 45 := I 37 4 2 p2388 (N 1 7 0 45 (V p1984))
lemma p2390 : M 15 10 18 12 74 0 59 1 0 0 36 := K 59 6 6 p2372 p2389
lemma p2391 : Aug 1 3 9 0 3 8 0 := matrix_leaf (by decide)
lemma p2392 : Aug 2 3 9 1 12 6 0 := Z 0 0 1 (V (U p11)) p1421
lemma p2393 : Aug 1 7 7 0 21 0 4 := matrix_leaf (by decide)
lemma p2394 : Aug 2 7 7 0 21 2 6 := Z 6 0 0 (V (U p155)) (V p2083)
lemma p2395 : Aug 3 7 7 0 21 2 10 := X 21 0 0 p2393 p2394
lemma p2396 : Aug 3 7 9 2 26 11 0 := Z 0 2 0 (V (U p655)) (V p2395)
lemma p2397 : Aug 3 9 9 3 32 0 10 := Z 10 1 2 (V (U p2392)) (V p2396)
lemma p2398 : Aug 3 9 10 3 40 10 0 := Z 0 0 3 (V (U p2391)) (V p2397)
lemma p2399 : Aug 3 10 13 4 59 0 9 := Z 9 1 3 (V p1380) (V p2398)
lemma p2400 : Aug 3 10 15 6 63 0 7 := Z 7 2 4 (V (U p1378)) p2399
lemma p2401 : Aug 4 10 11 1 52 0 19 := Z 19 0 1 (V (U p1960)) p1971
lemma p2402 : Aug 4 10 12 1 57 0 19 := Z 19 0 1 (V (U p1960)) p2401
lemma p2403 : Aug 4 10 13 1 62 0 19 := Z 19 0 1 (V (U p1960)) p2402
lemma p2404 : Aug 4 10 14 1 67 0 19 := Z 19 0 1 (V (U p1960)) p2403
lemma p2405 : Aug 4 10 15 1 72 0 19 := Z 19 0 1 (V (U p1960)) p2404
lemma p2406 : Aug 3 10 11 5 44 0 8 := Z 8 2 3 (V (U p1378)) (V p2398)
lemma p2407 : Aug 4 10 10 3 41 0 17 := Z 17 0 3 (V (U p1960)) (V p2263)
lemma p2408 : Aug 4 10 11 3 46 0 17 := Z 17 0 3 (V (U p1960)) p2407
lemma p2409 : Aug 2 6 7 1 3 5 5 := Z 5 0 1 (V (U p441)) p1585
lemma p2410 : Aug 2 7 8 2 4 6 4 := Z 4 1 1 (V p416) (V p2409)
lemma p2411 : Aug 2 8 8 2 4 5 6 := Z 6 0 2 (V (U p1562)) (V p2410)
lemma p2412 : Aug 2 8 9 2 4 6 6 := Z 6 0 2 (V (U p1562)) p2411
lemma p2413 : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma p2414 : Aug 2 3 7 0 11 2 2 := Z 2 0 0 (V (U p60)) p1475
lemma p2415 : Aug 3 5 7 1 14 10 0 := Z 0 1 0 (V (U p2304)) (V p1724)
lemma p2416 : Aug 3 7 7 1 16 2 10 := Z 10 0 1 (V (U p2414)) (V p2415)
lemma p2417 : Aug 3 7 8 1 22 10 2 := Z 2 0 1 (V (U p2413)) (V p2416)
lemma p2418 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U p659)) (V (U p659))
lemma p2419 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U p293)) (V (U p1524))
lemma p2420 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U p743) (U p2419)
lemma p2421 : Aug 5 6 7 0 16 3 16 := Z 16 0 0 (V (U p2418)) (V (U p2420))
lemma p2422 : Aug 5 7 8 3 20 18 0 := Z 0 3 0 (V (U p2164)) (V p2421)
lemma p2423 : Aug 7 8 8 4 28 2 19 := Z 19 1 3 (V (U p2417)) (V (U p2422))
lemma p2424 : Aug 8 8 8 4 2 23 28 := Z 28 0 4 (V (U p1980)) (V (U p2423))
lemma p2425 : Aug 8 8 9 4 2 27 28 := Z 28 0 4 (V (U p1980)) p2424
lemma p2426 : Aug 8 9 10 6 33 34 0 := Z 0 2 4 (V (U p2412)) (V (U p2425))
lemma p2427 : Aug 8 10 10 6 38 0 34 := Z 34 0 6 (V (U p1972)) (V p2426)
lemma p2428 : Aug 8 10 11 6 43 0 34 := Z 34 0 6 (V (U p1972)) p2427
lemma p2429 : Aug 10 11 12 9 0 51 40 := Z 40 3 6 (V (U p2408)) (V (U p2428))
lemma p2430 : Aug 10 11 15 14 0 59 35 := Z 35 5 9 (V (U p2406)) p2429
lemma p2431 : Aug 10 15 15 15 0 54 58 := Z 58 1 14 (V (U p2405)) (V p2430)
lemma p2432 : Aug 10 15 18 21 0 65 48 := Z 48 6 15 (V (U p2400)) (V p2431)
lemma p2433 : M 30 10 18 33 53 0 107 1 0 0 36 := I 53 12 21 p2390 (N 1 15 0 36 (U p2432))
lemma p2434 : M 1 2 2 0 0 0 0 1 0 0 54 := P (by decide)
lemma p2435 : M 3 2 2 0 0 0 4 1 0 0 54 := I 0 0 0 p2434 (N 1 1 0 54 p549)
lemma p2436 : M 1 2 2 0 0 0 0 1 0 0 56 := P (by decide)
lemma p2437 : M 3 2 2 0 0 0 4 1 0 0 56 := I 0 0 0 p2436 (N 1 1 0 56 p549)
lemma p2438 : M 3 2 4 0 0 0 4 1 0 0 54 := K 4 0 0 p2435 p2437
lemma p2439 : M 3 5 4 0 8 0 7 1 0 0 54 := J 0 0 0 p2438 (N 1 0 2 54 (U p1733))
lemma p2440 : M 7 5 4 0 8 0 19 1 0 0 54 := I 8 0 0 p2439 (N 1 3 0 54 (V p1517))
lemma p2441 : M 1 2 2 0 0 0 0 1 0 0 58 := P (by decide)
lemma p2442 : M 3 2 2 0 0 0 4 1 0 0 58 := I 0 0 0 p2441 (N 1 1 0 58 p549)
lemma p2443 : M 1 2 3 0 0 0 0 1 0 0 60 := P (by decide)
lemma p2444 : M 3 2 3 0 0 0 4 1 0 0 60 := I 0 0 0 p2443 (N 1 1 0 60 p1710)
lemma p2445 : M 3 2 5 0 0 0 4 1 0 0 58 := K 4 0 0 p2442 p2444
lemma p2446 : M 3 5 5 0 10 0 7 1 0 0 58 := J 0 0 0 p2445 (N 1 0 2 58 (U p1849))
lemma p2447 : M 7 5 5 0 10 0 19 1 0 0 58 := I 10 0 0 p2446 (N 1 3 0 58 p1735)
lemma p2448 : M 7 5 9 0 18 0 19 1 0 0 54 := K 19 0 0 p2440 p2447
lemma p2449 : Aug 5 7 9 0 0 27 14 := Z 14 0 0 (V (U p1825)) p1832
lemma p2450 : M 7 10 9 0 45 0 33 1 0 0 54 := J 0 0 0 p2448 (N 1 0 5 54 (U p2449))
lemma p2451 : M 15 10 9 9 36 0 56 1 0 0 54 := I 36 0 9 p2450 (N 1 7 0 54 (V p1677))
lemma p2452 : M 1 2 2 0 0 0 0 1 0 0 63 := P (by decide)
lemma p2453 : M 3 2 2 0 0 0 4 1 0 0 63 := I 0 0 0 p2452 (N 1 1 0 63 p549)
lemma p2454 : M 1 2 3 0 0 0 0 1 0 0 65 := P (by decide)
lemma p2455 : M 3 2 3 0 0 0 4 1 0 0 65 := I 0 0 0 p2454 (N 1 1 0 65 p1710)
lemma p2456 : M 3 2 5 0 0 0 4 1 0 0 63 := K 4 0 0 p2453 p2455
lemma p2457 : M 3 5 5 0 10 0 7 1 0 0 63 := J 0 0 0 p2456 (N 1 0 2 63 (U p1849))
lemma p2458 : Aug 4 5 5 5 5 1 3 := Z 3 0 5 (V (U p36)) (V p1492)
lemma p2459 : M 7 5 5 5 5 1 10 1 0 0 63 := I 5 0 5 p2457 (N 1 3 0 63 p2458)
lemma p2460 : M 1 2 2 0 0 0 0 1 0 0 68 := P (by decide)
lemma p2461 : M 3 2 2 0 0 2 2 1 0 0 68 := I 0 0 0 p2460 (N 1 1 0 68 p51)
lemma p2462 : M 1 2 3 0 0 0 0 1 0 0 70 := P (by decide)
lemma p2463 : M 3 2 3 0 0 3 2 1 0 0 70 := I 0 0 0 p2462 (N 1 1 0 70 p514)
lemma p2464 : M 3 2 5 0 0 5 2 1 0 0 68 := K 2 0 0 p2461 p2463
lemma p2465 : M 3 5 5 3 4 2 2 1 0 0 68 := J 2 0 3 p2464 (N 1 0 2 68 (U p133))
lemma p2466 : Aug 4 5 5 4 3 2 6 := Z 6 0 4 (V (U p535)) (V p825)
lemma p2467 : M 7 5 5 7 0 4 8 1 0 0 68 := I 0 3 4 p2465 (N 1 3 0 68 p2466)
lemma p2468 : M 7 5 10 12 5 5 3 1 0 0 63 := K 3 5 7 p2459 p2467
lemma p2469 : Aug 1 5 7 0 10 5 0 := matrix_leaf (by decide)
lemma p2470 : Aug 2 5 7 4 6 2 0 := Z 0 0 4 (V (U p29)) p217
lemma p2471 : Aug 1 5 6 1 20 0 0 := matrix_leaf (by decide)
lemma p2472 : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U p432)) (V p504)
lemma p2473 : Aug 2 5 6 0 21 0 3 := Z 3 0 0 (V (U p328)) (V p2472)
lemma p2474 : Aug 4 5 6 0 21 0 6 := Z 6 0 0 (V (U p332)) (V (U p1667))
lemma p2475 : Aug 5 6 6 0 0 9 21 := Z 21 0 0 (V (U p2473)) (V (U p2474))
lemma p2476 : Aug 5 6 7 1 0 9 20 := Z 20 1 0 (V (U p2471)) p2475
lemma p2477 : Aug 5 7 8 5 2 20 5 := Z 5 4 1 (V (U p2470)) (V p2476)
lemma p2478 : Aug 5 7 9 5 7 20 5 := Z 5 0 5 (V (U p2469)) p2477
lemma p2479 : Aug 5 7 10 5 12 20 5 := Z 5 0 5 (V (U p2469)) p2478
lemma p2480 : M 7 10 10 17 25 0 8 1 0 0 63 := J 0 12 5 p2468 (N 1 0 5 63 (U p2479))
lemma p2481 : Aug 1 8 9 0 8 8 0 := matrix_leaf (by decide)
lemma p2482 : Aug 1 8 9 0 40 4 0 := matrix_leaf (by decide)
lemma p2483 : Aug 1 6 8 0 18 5 0 := matrix_leaf (by decide)
lemma p2484 : Aug 1 6 7 0 7 0 5 := matrix_leaf (by decide)
lemma p2485 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V (U p190)) p288
lemma p2486 : Aug 2 3 6 0 3 4 3 := Z 3 0 0 (V (U p190)) p2485
lemma p2487 : Aug 3 6 7 3 10 9 0 := Z 0 0 3 (V (U p2486)) (V p398)
lemma p2488 : Aug 1 4 6 0 4 5 0 := matrix_leaf (by decide)
lemma p2489 : Aug 1 4 6 1 15 0 0 := matrix_leaf (by decide)
lemma p2490 : Aug 2 4 5 3 0 2 1 := Z 1 1 2 (V (U p8)) p1867
lemma p2491 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma p2492 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V p2491) p2491
lemma p2493 : Aug 3 4 4 0 12 1 2 := X 12 0 0 p2491 p2492
lemma p2494 : Aug 4 4 4 0 2 2 12 := Z 12 0 0 (U (V (U p2491))) (V (U p2493))
lemma p2495 : Aug 4 4 5 0 2 3 12 := Z 12 0 0 (V (U p2491)) p2494
lemma p2496 : Aug 4 5 6 3 4 13 0 := Z 0 3 0 (V (U p2490)) (V p2495)
lemma p2497 : Aug 4 6 6 4 4 0 12 := Z 12 1 3 (V (U p2489)) (V p2496)
lemma p2498 : Aug 4 6 7 4 9 12 0 := Z 0 0 4 (V (U p2488)) (V p2497)
lemma p2499 : Aug 6 7 7 7 21 0 6 := Z 6 3 4 (V (U p2487)) (V (U p2498))
lemma p2500 : Aug 6 7 8 7 21 11 0 := Z 0 0 7 (V (U p2484)) (V p2499)
lemma p2501 : Aug 6 8 8 7 26 0 11 := Z 11 0 7 (V (U p2483)) (V p2500)
lemma p2502 : Aug 8 8 8 8 0 17 25 := Z 25 1 7 (V (U p1643)) (V (U p2501))
lemma p2503 : Aug 8 8 9 8 17 32 0 := Z 0 0 8 (V (U p1584)) (V (U p2502))
lemma p2504 : Aug 8 9 9 8 21 0 32 := Z 32 0 8 (V (U p2482)) (V p2503)
lemma p2505 : Aug 8 9 10 8 29 32 0 := Z 0 0 8 (V (U p2481)) (V p2504)
lemma p2506 : Aug 8 10 10 8 34 0 32 := Z 32 0 8 (V (U p1972)) (V p2505)
lemma p2507 : M 15 10 10 25 17 0 40 1 0 0 63 := I 17 17 8 p2480 (N 1 7 0 63 p2506)
lemma p2508 : M 15 10 19 34 53 0 31 1 0 0 54 := K 31 9 25 p2451 p2507
lemma p2509 : Aug 1 10 15 0 75 0 5 := matrix_leaf (by decide)
lemma p2510 : Aug 2 2 9 0 2 7 2 := Z 2 0 0 (V (U p1)) p1603
lemma p2511 : Aug 2 9 10 2 35 8 0 := Z 0 0 2 (V (U p2510)) (V p421)
lemma p2512 : Aug 2 10 10 2 40 0 8 := Z 8 0 2 (V (U p2074)) (V p2511)
lemma p2513 : Aug 2 10 11 2 45 0 8 := Z 8 0 2 (V (U p2074)) p2512
lemma p2514 : Aug 2 10 12 2 50 0 8 := Z 8 0 2 (V (U p2074)) p2513
lemma p2515 : Aug 2 10 13 2 55 0 8 := Z 8 0 2 (V (U p2074)) p2514
lemma p2516 : Aug 2 10 14 2 60 0 8 := Z 8 0 2 (V (U p2074)) p2515
lemma p2517 : Aug 1 10 13 0 65 0 5 := matrix_leaf (by decide)
lemma p2518 : Aug 1 10 11 0 55 0 5 := matrix_leaf (by decide)
lemma p2519 : Aug 1 9 10 0 45 5 0 := matrix_leaf (by decide)
lemma p2520 : Aug 1 9 9 0 9 0 8 := matrix_leaf (by decide)
lemma p2521 : Aug 1 2 9 1 8 0 0 := matrix_leaf (by decide)
lemma p2522 : Aug 2 8 9 0 36 9 0 := Z 0 0 0 (V (U p2056)) (V p337)
lemma p2523 : Aug 2 9 9 1 36 0 8 := Z 8 1 0 (V (U p2521)) (V p2522)
lemma p2524 : Aug 1 7 9 0 28 5 0 := matrix_leaf (by decide)
lemma p2525 : Aug 1 7 8 0 8 0 6 := matrix_leaf (by decide)
lemma p2526 : Aug 1 6 7 0 6 6 0 := matrix_leaf (by decide)
lemma p2527 : Aug 1 6 7 0 24 3 0 := matrix_leaf (by decide)
lemma p2528 : Aug 4 4 4 2 2 3 6 := Z 6 0 2 (V (U p113)) (U (V (U p448)))
lemma p2529 : Aug 4 4 5 2 3 9 2 := Z 2 0 2 (V (U p554)) (V (U p2528))
lemma p2530 : Aug 4 5 6 5 10 3 0 := Z 0 3 2 (V (U p203)) (V (U p2529))
lemma p2531 : Aug 4 6 6 5 14 0 3 := Z 3 0 5 (V (U p35)) (V p2530)
lemma p2532 : Aug 6 6 6 6 0 7 13 := Z 13 1 5 (V (U p314)) (V (U p2531))
lemma p2533 : Aug 6 6 7 6 7 18 0 := Z 0 0 6 (V (U p2045)) (V (U p2532))
lemma p2534 : Aug 6 7 7 6 10 0 18 := Z 18 0 6 (V (U p2527)) (V p2533)
lemma p2535 : Aug 6 7 8 6 16 18 0 := Z 0 0 6 (V (U p2526)) (V p2534)
lemma p2536 : Aug 7 8 8 8 24 0 14 := Z 14 2 6 (V (U p419)) (V (U p2535))
lemma p2537 : Aug 7 8 9 8 24 20 0 := Z 0 0 8 (V (U p2525)) (V p2536)
lemma p2538 : Aug 7 9 9 8 29 0 20 := Z 20 0 8 (V (U p2524)) (V p2537)
lemma p2539 : Aug 9 9 9 9 0 28 28 := Z 28 1 8 (V (U p2523)) (V (U p2538))
lemma p2540 : Aug 9 9 10 9 28 36 0 := Z 0 0 9 (V (U p2520)) (V (U p2539))
lemma p2541 : Aug 9 10 10 9 33 0 36 := Z 36 0 9 (V (U p2519)) (V p2540)
lemma p2542 : Aug 10 10 11 11 0 44 31 := Z 31 2 9 (V (U p2512)) (V (U p2541))
lemma p2543 : Aug 10 11 11 11 0 36 44 := Z 44 0 11 (V (U p2518)) (V p2542)
lemma p2544 : Aug 10 11 12 11 0 41 44 := Z 44 0 11 (V (U p2518)) p2543
lemma p2545 : Aug 10 12 13 13 0 52 39 := Z 39 2 11 (V (U p2514)) (V p2544)
lemma p2546 : Aug 10 13 13 13 0 44 52 := Z 52 0 13 (V (U p2517)) (V p2545)
lemma p2547 : Aug 10 13 14 13 0 49 52 := Z 52 0 13 (V (U p2517)) p2546
lemma p2548 : Aug 10 14 15 15 0 60 47 := Z 47 2 13 (V (U p2516)) (V p2547)
lemma p2549 : Aug 10 15 15 15 0 52 60 := Z 60 0 15 (V (U p2509)) (V p2548)
lemma p2550 : Aug 10 15 16 15 0 57 60 := Z 60 0 15 (V (U p2509)) p2549
lemma p2551 : Aug 10 15 17 15 0 62 60 := Z 60 0 15 (V (U p2509)) p2550
lemma p2552 : Aug 10 15 18 15 0 67 60 := Z 60 0 15 (V (U p2509)) p2551
lemma p2553 : Aug 10 15 19 15 0 72 60 := Z 60 0 15 (V (U p2509)) p2552
lemma p2554 : M 30 10 19 49 38 0 91 1 0 0 54 := I 38 34 15 p2508 (N 1 15 0 54 (U p2553))
lemma p2555 : M 30 10 37 82 91 0 58 1 0 0 36 := K 58 33 49 p2433 p2554
lemma p2556 : Aug 2 10 11 1 50 0 9 := Z 9 0 1 (V (U p2074)) p2078
lemma p2557 : Aug 2 10 12 1 55 0 9 := Z 9 0 1 (V (U p2074)) p2556
lemma p2558 : Aug 2 10 13 1 60 0 9 := Z 9 0 1 (V (U p2074)) p2557
lemma p2559 : Aug 2 10 14 1 65 0 9 := Z 9 0 1 (V (U p2074)) p2558
lemma p2560 : Aug 2 10 15 1 70 0 9 := Z 9 0 1 (V (U p2074)) p2559
lemma p2561 : Aug 2 10 16 1 75 0 9 := Z 9 0 1 (V (U p2074)) p2560
lemma p2562 : Aug 2 10 17 1 80 0 9 := Z 9 0 1 (V (U p2074)) p2561
lemma p2563 : Aug 2 10 18 1 85 0 9 := Z 9 0 1 (V (U p2074)) p2562
lemma p2564 : Aug 2 10 19 1 90 0 9 := Z 9 0 1 (V (U p2074)) p2563
lemma p2565 : Aug 2 10 20 1 95 0 9 := Z 9 0 1 (V (U p2074)) p2564
lemma p2566 : Aug 2 10 21 1 100 0 9 := Z 9 0 1 (V (U p2074)) p2565
lemma p2567 : Aug 2 10 22 1 105 0 9 := Z 9 0 1 (V (U p2074)) p2566
lemma p2568 : Aug 2 10 23 1 110 0 9 := Z 9 0 1 (V (U p2074)) p2567
lemma p2569 : Aug 2 10 24 1 115 0 9 := Z 9 0 1 (V (U p2074)) p2568
lemma p2570 : Aug 2 10 25 1 120 0 9 := Z 9 0 1 (V (U p2074)) p2569
lemma p2571 : Aug 2 10 26 1 125 0 9 := Z 9 0 1 (V (U p2074)) p2570
lemma p2572 : Aug 2 10 27 1 130 0 9 := Z 9 0 1 (V (U p2074)) p2571
lemma p2573 : Aug 2 10 28 1 135 0 9 := Z 9 0 1 (V (U p2074)) p2572
lemma p2574 : Aug 2 10 29 1 140 0 9 := Z 9 0 1 (V (U p2074)) p2573
lemma p2575 : Aug 2 10 30 1 145 0 9 := Z 9 0 1 (V (U p2074)) p2574
lemma p2576 : Aug 2 10 31 1 150 0 9 := Z 9 0 1 (V (U p2074)) p2575
lemma p2577 : Aug 2 8 8 2 20 1 6 := Z 6 0 2 (V (U p348)) (V p1099)
lemma p2578 : Aug 2 8 9 2 24 1 6 := Z 6 0 2 (V (U p348)) p2577
lemma p2579 : Aug 2 9 10 3 30 7 0 := Z 0 1 2 (V (U p1953)) (V p2578)
lemma p2580 : Aug 2 10 10 3 35 0 7 := Z 7 0 3 (V (U p2074)) (V p2579)
lemma p2581 : Aug 2 10 11 3 40 0 7 := Z 7 0 3 (V (U p2074)) p2580
lemma p2582 : Aug 2 10 12 3 45 0 7 := Z 7 0 3 (V (U p2074)) p2581
lemma p2583 : Aug 2 10 13 3 50 0 7 := Z 7 0 3 (V (U p2074)) p2582
lemma p2584 : Aug 2 10 14 3 55 0 7 := Z 7 0 3 (V (U p2074)) p2583
lemma p2585 : Aug 2 10 15 3 60 0 7 := Z 7 0 3 (V (U p2074)) p2584
lemma p2586 : Aug 2 10 16 3 65 0 7 := Z 7 0 3 (V (U p2074)) p2585
lemma p2587 : Aug 2 10 17 3 70 0 7 := Z 7 0 3 (V (U p2074)) p2586
lemma p2588 : Aug 2 10 18 3 75 0 7 := Z 7 0 3 (V (U p2074)) p2587
lemma p2589 : Aug 2 10 19 3 80 0 7 := Z 7 0 3 (V (U p2074)) p2588
lemma p2590 : Aug 2 10 20 3 85 0 7 := Z 7 0 3 (V (U p2074)) p2589
lemma p2591 : Aug 2 10 21 3 90 0 7 := Z 7 0 3 (V (U p2074)) p2590
lemma p2592 : Aug 2 10 22 3 95 0 7 := Z 7 0 3 (V (U p2074)) p2591
lemma p2593 : Aug 2 10 23 3 100 0 7 := Z 7 0 3 (V (U p2074)) p2592
lemma p2594 : Aug 2 10 24 3 105 0 7 := Z 7 0 3 (V (U p2074)) p2593
lemma p2595 : Aug 2 10 25 3 110 0 7 := Z 7 0 3 (V (U p2074)) p2594
lemma p2596 : Aug 2 10 26 3 115 0 7 := Z 7 0 3 (V (U p2074)) p2595
lemma p2597 : Aug 2 10 27 3 120 0 7 := Z 7 0 3 (V (U p2074)) p2596
lemma p2598 : Aug 2 10 28 3 125 0 7 := Z 7 0 3 (V (U p2074)) p2597
lemma p2599 : Aug 2 10 29 3 130 0 7 := Z 7 0 3 (V (U p2074)) p2598
lemma p2600 : Aug 1 9 9 0 18 0 7 := matrix_leaf (by decide)
lemma p2601 : Aug 2 3 7 1 7 6 0 := Z 0 0 1 (V (U p11)) p1736
lemma p2602 : Aug 2 3 5 1 7 1 1 := Z 1 0 1 (V (U p60)) p556
lemma p2603 : Aug 3 5 5 2 6 1 6 := Z 6 1 1 (V (U p2602)) (V p1745)
lemma p2604 : Aug 3 5 6 2 10 6 1 := Z 1 0 2 (V (U p1422)) (V p2603)
lemma p2605 : Aug 3 5 7 2 14 6 1 := Z 1 0 2 (V (U p1422)) p2604
lemma p2606 : Aug 3 7 7 3 20 1 5 := Z 5 1 2 (V (U p2601)) (V p2605)
lemma p2607 : Aug 3 7 9 4 24 7 0 := Z 0 1 3 (V (U p1419)) (V p2606)
lemma p2608 : Aug 3 9 9 6 28 0 5 := Z 5 2 4 (V (U p1377)) (V p2607)
lemma p2609 : Aug 2 6 8 4 14 2 0 := Z 0 0 4 (V (U p28)) p157
lemma p2610 : Aug 2 6 9 4 18 2 0 := Z 0 0 4 (V (U p28)) p2609
lemma p2611 : Aug 2 6 7 2 6 3 4 := Z 4 0 2 (V (U p120)) p1574
lemma p2612 : Aug 3 3 5 1 4 8 0 := Z 0 1 0 (V (U p372)) (V (U p292))
lemma p2613 : Aug 3 5 5 1 13 1 4 := Z 4 0 1 (V (U p579)) (V (U p2612))
lemma p2614 : Aug 5 5 6 2 2 8 12 := Z 12 1 1 (V (U p2613)) (V (U p2613))
lemma p2615 : Aug 5 6 7 3 13 15 1 := Z 1 1 2 (V (U p709)) (V (U p2614))
lemma p2616 : Aug 6 7 7 6 17 2 10 := Z 10 3 3 (V (U p1078)) (V (U p2615))
lemma p2617 : Aug 6 7 9 8 20 14 0 := Z 0 2 6 (V (U p2611)) (V p2616)
lemma p2618 : Aug 6 9 9 12 22 0 10 := Z 10 4 8 (V (U p2610)) (V p2617)
lemma p2619 : Aug 9 9 9 18 0 15 16 := Z 16 6 12 (V (U p2608)) (V (U p2618))
lemma p2620 : Aug 9 9 10 18 15 23 0 := Z 0 0 18 (V (U p2600)) (V (U p2619))
lemma p2621 : Aug 9 10 11 21 30 0 12 := Z 12 3 18 (V (U p2579)) (V (U p2620))
lemma p2622 : Aug 10 11 11 22 0 21 29 := Z 29 1 21 (V (U p2556)) (V (U p2621))
lemma p2623 : Aug 10 11 13 25 0 36 18 := Z 18 3 22 (V (U p2581)) (V p2622)
lemma p2624 : Aug 10 13 13 26 0 27 35 := Z 35 1 25 (V (U p2558)) (V p2623)
lemma p2625 : Aug 10 13 15 29 0 42 24 := Z 24 3 26 (V (U p2583)) (V p2624)
lemma p2626 : Aug 10 15 15 30 0 33 41 := Z 41 1 29 (V (U p2560)) (V p2625)
lemma p2627 : Aug 10 15 17 33 0 48 30 := Z 30 3 30 (V (U p2585)) (V p2626)
lemma p2628 : Aug 10 17 17 34 0 39 47 := Z 47 1 33 (V (U p2562)) (V p2627)
lemma p2629 : Aug 10 17 19 37 0 54 36 := Z 36 3 34 (V (U p2587)) (V p2628)
lemma p2630 : Aug 10 19 19 38 0 45 53 := Z 53 1 37 (V (U p2564)) (V p2629)
lemma p2631 : Aug 10 19 21 41 0 60 42 := Z 42 3 38 (V (U p2589)) (V p2630)
lemma p2632 : Aug 10 21 21 42 0 51 59 := Z 59 1 41 (V (U p2566)) (V p2631)
lemma p2633 : Aug 10 21 23 45 0 66 48 := Z 48 3 42 (V (U p2591)) (V p2632)
lemma p2634 : Aug 10 23 23 46 0 57 65 := Z 65 1 45 (V (U p2568)) (V p2633)
lemma p2635 : Aug 10 23 25 49 0 72 54 := Z 54 3 46 (V (U p2593)) (V p2634)
lemma p2636 : Aug 10 25 25 50 0 63 71 := Z 71 1 49 (V (U p2570)) (V p2635)
lemma p2637 : Aug 10 25 27 53 0 78 60 := Z 60 3 50 (V (U p2595)) (V p2636)
lemma p2638 : Aug 10 27 27 54 0 69 77 := Z 77 1 53 (V (U p2572)) (V p2637)
lemma p2639 : Aug 10 27 29 57 0 84 66 := Z 66 3 54 (V (U p2597)) (V p2638)
lemma p2640 : Aug 10 29 29 58 0 75 83 := Z 83 1 57 (V (U p2574)) (V p2639)
lemma p2641 : Aug 10 29 31 61 0 90 72 := Z 72 3 58 (V (U p2599)) (V p2640)
lemma p2642 : Aug 10 31 31 62 0 81 89 := Z 89 1 61 (V (U p2576)) (V p2641)
lemma p2643 : Aug 10 31 33 63 0 90 88 := Z 88 1 62 (V (U p2576)) p2642
lemma p2644 : Aug 10 31 35 64 0 99 87 := Z 87 1 63 (V (U p2576)) p2643
lemma p2645 : Aug 10 31 37 65 0 108 86 := Z 86 1 64 (V (U p2576)) p2644
lemma p2646 : M 61 10 37 147 26 0 144 1 0 0 36 := I 26 82 65 p2555 (N 1 30 0 36 (U p2645))
lemma p2647 : M 61 10 73 291 48 0 0 1 0 0 0 := K 0 144 147 p2350 p2646
lemma p2648 : M 1 2 2 0 0 0 0 0 0 0 0 := P (by decide)
lemma p2649 : M 2 2 1 0 0 0 2 0 1 0 0 := R (by decide)
lemma p2650 : M 2 2 1 0 0 0 2 0 1 0 1 := R (by decide)
lemma p2651 : M 2 2 2 0 0 0 2 0 1 0 0 := K 2 0 0 p2649 p2650
lemma p2652 : M 3 2 2 0 0 0 2 0 0 0 0 := I 0 0 0 p2648 p2651
lemma p2653 : M 3 2 4 0 2 1 2 0 0 0 0 := K 2 0 0 p2652 (N 0 0 0 2 (U (V p11)))
lemma p2654 : M 3 5 4 0 5 1 8 0 0 0 0 := J 1 0 0 p2653 (N 0 0 2 0 (U p293))
lemma p2655 : M 3 2 1 0 0 0 3 0 3 0 0 := R (by decide)
lemma p2656 : M 3 2 1 0 0 0 3 0 3 0 1 := R (by decide)
lemma p2657 : M 3 2 2 0 0 0 3 0 3 0 0 := K 3 0 0 p2655 p2656
lemma p2658 : M 3 2 4 1 1 0 2 0 3 0 0 := K 2 0 1 p2657 (N 0 3 0 2 (U (V p12)))
lemma p2659 : M 3 5 4 1 4 0 8 0 3 0 0 := J 0 1 0 p2658 (N 0 3 2 0 (U p293))
lemma p2660 : M 6 5 4 1 4 1 16 0 0 0 0 := I 4 0 1 p2654 p2659
lemma p2661 : Aug 3 5 5 1 8 0 8 := Z 8 0 1 (V (U p394)) (V p1223)
lemma p2662 : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U p1877)) (V p1745)
lemma p2663 : Aug 5 5 6 2 1 15 7 := Z 7 1 1 (V (U p2661)) (V (U p2662))
lemma p2664 : M 6 5 9 3 11 2 14 0 0 0 0 := K 14 1 2 p2660 (N 0 0 0 4 (U (V p2663)))
lemma p2665 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U p328)) (V p1877)
lemma p2666 : Aug 3 5 5 0 15 1 5 := X 15 0 0 p1819 p2665
lemma p2667 : Aug 4 5 5 0 15 1 7 := X 15 0 0 p1819 p2666
lemma p2668 : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U p1819)) (V (U p2667))
lemma p2669 : Aug 5 5 6 0 1 11 15 := Z 15 0 0 (V (U p1819)) p2668
lemma p2670 : Aug 5 6 7 1 2 19 10 := Z 10 1 0 (V (U p435)) (V p2669)
lemma p2671 : Aug 5 6 9 2 3 23 9 := Z 9 1 1 (V (U p435)) p2670
lemma p2672 : M 6 10 9 5 34 0 23 0 0 0 0 := J 0 3 2 p2664 (N 0 0 5 0 (U p2671))
lemma p2673 : M 2 2 1 0 0 0 2 0 6 0 0 := R (by decide)
lemma p2674 : M 2 2 1 0 0 0 2 0 6 0 1 := R (by decide)
lemma p2675 : M 2 2 2 0 0 0 2 0 6 0 0 := K 2 0 0 p2673 p2674
lemma p2676 : M 2 2 4 0 2 0 2 0 6 0 0 := K 2 0 0 p2675 (N 0 6 0 2 (U p51))
lemma p2677 : M 2 2 1 0 0 0 2 0 8 0 0 := R (by decide)
lemma p2678 : M 2 2 1 0 0 0 2 0 8 0 1 := R (by decide)
lemma p2679 : M 2 2 2 0 0 0 2 0 8 0 0 := K 2 0 0 p2677 p2678
lemma p2680 : M 2 2 4 0 2 0 2 0 8 0 0 := K 2 0 0 p2679 (N 0 8 0 2 (U p51))
lemma p2681 : M 4 2 4 0 2 0 4 0 6 0 0 := I 2 0 0 p2676 p2680
lemma p2682 : M 4 5 4 0 6 0 12 0 6 0 0 := J 0 0 0 p2681 (N 0 6 2 0 (U p1516))
lemma p2683 : Aug 3 4 5 1 11 3 1 := X 11 0 1 p749 p1196
lemma p2684 : Aug 4 4 5 1 5 11 1 := Y 11 0 1 (U p749) (U p2683)
lemma p2685 : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U p749)) (V p2684)
lemma p2686 : M 4 5 9 1 13 1 11 0 6 0 0 := K 11 0 1 p2682 (N 0 6 0 4 p2685)
lemma p2687 : Aug 4 5 8 1 21 1 7 := Z 7 0 1 (V (U p36)) p2367
lemma p2688 : Aug 4 5 9 1 24 1 7 := Z 7 0 1 (V (U p36)) p2687
lemma p2689 : M 4 10 9 2 37 0 18 0 6 0 0 := J 0 1 1 p2686 (N 0 6 5 0 p2688)
lemma p2690 : M 10 10 9 7 32 0 41 0 0 0 0 := I 32 5 2 p2672 p2689
lemma p2691 : M 10 10 17 9 70 0 39 0 0 0 0 := K 39 7 2 p2690 (N 0 0 0 9 (U (V (U p1985))))
lemma p2692 : Aug 2 3 6 1 0 5 2 := Z 2 0 1 (V (U p190)) p2304
lemma p2693 : Aug 2 3 7 1 0 6 2 := Z 2 0 1 (V (U p190)) p2692
lemma p2694 : Aug 2 3 8 1 0 7 2 := Z 2 0 1 (V (U p190)) p2693
lemma p2695 : Aug 3 8 10 1 39 13 0 := Z 0 1 0 (V (U p2694)) (V p2313)
lemma p2696 : Aug 3 10 10 2 46 0 12 := Z 12 1 1 (V (U p1413)) (V p2695)
lemma p2697 : Aug 10 10 16 4 0 76 44 := Z 44 1 3 (V (U p1971)) p1986
lemma p2698 : Aug 10 10 19 6 0 88 42 := Z 42 2 4 (V (U p2696)) p2697
lemma p2699 : M 10 10 36 15 158 0 33 0 0 0 0 := K 33 9 6 p2691 (N 0 0 0 17 (U p2698))
lemma p2700 : Aug 10 10 21 9 0 93 39 := Z 39 3 6 (V (U p1959)) p2698
lemma p2701 : Aug 10 10 23 12 0 98 36 := Z 36 3 9 (V (U p1959)) p2700
lemma p2702 : Aug 10 10 25 15 0 103 33 := Z 33 3 12 (V (U p1959)) p2701
lemma p2703 : Aug 10 10 27 18 0 108 30 := Z 30 3 15 (V (U p1959)) p2702
lemma p2704 : Aug 10 10 29 21 0 113 27 := Z 27 3 18 (V (U p1959)) p2703
lemma p2705 : Aug 10 10 31 24 0 118 24 := Z 24 3 21 (V (U p1959)) p2704
lemma p2706 : Aug 10 10 33 27 0 123 21 := Z 21 3 24 (V (U p1959)) p2705
lemma p2707 : Aug 10 10 35 30 0 128 18 := Z 18 3 27 (V (U p1959)) p2706
lemma p2708 : Aug 10 10 37 33 0 133 15 := Z 15 3 30 (V (U p1959)) p2707
lemma p2709 : M 10 10 73 48 291 0 0 0 0 0 0 := K 0 15 33 p2699 (N 0 0 0 36 (U p2708))
lemma p2710 : Aug 10 71 73 341 0 0 0 := (U (combine (by decide) p2647 p2709))
lemma p2711 : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma p2712 : Aug 3 3 3 1 2 2 3 := Z 3 0 1 (V (U p2711)) (V (U p555))
lemma p2713 : Aug 3 3 5 1 4 5 2 := Z 2 0 1 (V (U p77)) (V p2712)
lemma p2714 : Aug 3 5 5 1 10 3 4 := Z 4 0 1 (V (U p579)) (V (U p2713))
lemma p2715 : Aug 2 3 4 1 4 2 1 := Z 1 0 1 (V (U p1535)) (V p4)
lemma p2716 : Aug 2 4 5 2 5 2 1 := Z 1 1 1 (V p107) (V p2715)
lemma p2717 : Aug 4 5 5 4 7 2 3 := Z 3 2 2 (V (U p2716)) (V (U p1228))
lemma p2718 : Aug 5 5 7 5 6 6 6 := Z 6 1 4 (V (U p2714)) (U (V (U p2717)))
lemma p2719 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U p51)) (V (U p51))
lemma p2720 : Aug 5 5 7 6 5 5 5 := Z 5 4 2 (U (V (U p1001))) (V (U p1224))
lemma p2721 : Aug 5 7 10 11 11 11 0 := Z 0 5 6 (V p2718) (V p2720)
lemma p2722 : Aug 7 10 10 22 22 0 0 := Z 0 11 11 (V (U p2721)) (V (U p2721))
lemma p2723 : Aug 10 10 14 44 0 0 0 := Z 0 22 22 (V (U p2722)) (V (U p2722))
lemma p2724 : Aug 2 3 5 1 4 3 1 := Z 1 0 1 (V p11) p555
lemma p2725 : Aug 2 3 3 0 2 2 3 := Z 3 0 0 (V (U p190)) (V p1535)
lemma p2726 : Aug 2 3 3 0 5 1 2 := Z 2 0 0 (V (U p60)) (V (U p1535))
lemma p2727 : Aug 3 3 3 1 1 2 4 := Z 4 1 0 (V (U p59)) (V (U p2726))
lemma p2728 : Aug 3 3 5 1 4 7 1 := Z 1 0 1 (V (U p2725)) (V (U p2727))
lemma p2729 : Aug 3 5 5 2 10 2 3 := Z 3 1 1 (V (U p2724)) (V (U p2728))
lemma p2730 : Aug 2 3 3 0 4 2 2 := Z 2 0 0 (V (U p141)) (V (U p1535))
lemma p2731 : Aug 3 3 4 1 3 3 3 := Z 3 0 1 (V (U p2730)) (V (U p555))
lemma p2732 : Aug 3 4 5 2 4 5 2 := Z 2 1 1 (V (U p191)) (V p2731)
lemma p2733 : Aug 4 5 5 3 9 3 3 := Z 3 1 2 (V (U p192)) (V (U p2732))
lemma p2734 : Aug 5 5 7 5 5 6 7 := Z 7 2 3 (V (U p2729)) (V (U p2733))
lemma p2735 : Aug 3 5 5 1 10 2 5 := Z 5 0 1 (V (U p1504)) (V p2713)
lemma p2736 : Aug 5 5 7 5 5 7 6 := Z 6 1 4 (V (U p2735)) (U (V (U p2717)))
lemma p2737 : Aug 5 7 10 10 13 13 0 := Z 0 5 5 (V (U p2734)) (V (U p2736))
lemma p2738 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U p21)) p387
lemma p2739 : Aug 3 5 6 1 12 6 2 := Z 2 0 1 (V (U p1547)) (V (U p2738))
lemma p2740 : Aug 4 5 6 5 8 1 3 := Z 3 1 4 (V (U p1538)) (V (U p148))
lemma p2741 : Aug 5 6 7 6 7 5 7 := Z 7 1 5 (V (U p2739)) (V (U p2740))
lemma p2742 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma p2743 : Aug 2 3 3 1 2 1 2 := Z 2 0 1 (V (U p2742)) (V p12)
lemma p2744 : Aug 3 3 5 2 3 5 1 := Z 1 1 1 (V (U p2743)) (V p2712)
lemma p2745 : Aug 3 5 6 3 10 3 2 := Z 2 1 2 (V (U p2713)) (V (U p2744))
lemma p2746 : Aug 3 3 4 1 3 4 2 := Z 2 0 1 (V (U p77)) (V (U p2743))
lemma p2747 : Aug 3 4 5 2 5 4 2 := Z 2 1 1 (V (U p191)) (V (U p2746))
lemma p2748 : Aug 4 5 6 4 9 3 3 := Z 3 2 2 (V (U p2747)) (V (U p1228))
lemma p2749 : Aug 5 6 7 7 6 5 6 := Z 6 3 4 (V (U p2745)) (V (U p2748))
lemma p2750 : Aug 6 7 10 13 10 13 0 := Z 0 6 7 (V (U p2741)) (V (U p2749))
lemma p2751 : Aug 7 10 11 23 26 0 0 := Z 0 10 13 (V (U p2737)) (V (U p2750))
lemma p2752 : Aug 5 5 8 6 6 7 5 := Z 5 2 4 (V (U p1224)) (U (V (U p2717)))
lemma p2753 : Aug 5 8 10 12 14 10 0 := Z 0 6 6 (V (U p2752)) (V (U p2752))
lemma p2754 : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U p1728)) (V (U p673))
lemma p2755 : Aug 3 4 5 2 4 6 1 := Z 1 1 1 (V (U p109)) (V p96)
lemma p2756 : Aug 4 5 6 3 11 4 3 := Z 3 1 2 (V (U p2754)) (V (U p2755))
lemma p2757 : Aug 5 6 8 6 8 6 8 := Z 8 3 3 (V (U p2756)) (V (U p2756))
lemma p2758 : Aug 5 6 8 8 6 6 5 := Z 5 4 4 (V (U p2748)) (V (U p2748))
lemma p2759 : Aug 6 8 10 14 12 13 0 := Z 0 6 8 (V (U p2757)) (V (U p2758))
lemma p2760 : Aug 8 10 11 26 23 0 0 := Z 0 12 14 (V (U p2753)) (V (U p2759))
lemma p2761 : Aug 10 11 15 49 0 0 0 := Z 0 23 26 (V (U p2751)) (V (U p2760))
lemma p2762 : Aug 4 5 6 3 12 3 3 := Z 3 1 2 (V (U p2754)) (V (U p396))
lemma p2763 : Aug 5 6 8 6 6 6 9 := Z 9 3 3 (V (U p2762)) (V (U p2762))
lemma p2764 : Aug 3 4 5 2 6 3 2 := Z 2 1 1 (V (U p191)) (V (U p673))
lemma p2765 : Aug 4 5 6 3 9 3 5 := Z 5 1 2 (V (U p1538)) (V (U p2764))
lemma p2766 : Aug 5 6 8 6 6 10 6 := Z 6 3 3 (V (U p2765)) (V (U p2765))
lemma p2767 : Aug 6 8 10 12 16 15 0 := Z 0 6 6 (V (U p2763)) (V (U p2766))
lemma p2768 : Aug 4 5 8 4 14 4 3 := Z 3 2 2 (V (U p586)) (V (U p586))
lemma p2769 : Aug 5 8 8 8 8 6 10 := Z 10 4 4 (V (U p2768)) (V (U p2768))
lemma p2770 : Aug 8 8 10 16 12 20 0 := Z 0 8 8 (V (U p2769)) (V (U p2769))
lemma p2771 : Aug 8 10 14 28 35 0 0 := Z 0 12 16 (V (U p2767)) (V (U p2770))
lemma p2772 : Aug 4 6 10 6 21 8 0 := Z 0 3 3 (V p2765) (V p2762)
lemma p2773 : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U p674)) (V (U p1443))
lemma p2774 : Aug 4 6 6 3 6 5 8 := Z 8 1 2 (V (U p792)) (V p2773)
lemma p2775 : Aug 3 3 6 0 7 9 1 := Z 1 0 0 (V (U p292)) (U (V (U p373)))
lemma p2776 : Aug 3 6 6 3 13 1 4 := Z 4 0 3 (V (U p2775)) (V p839)
lemma p2777 : Aug 3 3 6 0 6 10 1 := Z 1 0 0 (V (U p373)) (V (U p373))
lemma p2778 : Aug 3 3 4 2 2 2 2 := Z 2 1 1 (V (U p555)) (V (U p555))
lemma p2779 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U p555)) p2778
lemma p2780 : Aug 6 6 6 6 3 7 10 := Z 10 3 3 (V (U p2776)) (V (U p582))
lemma p2781 : Aug 6 6 10 9 12 18 0 := Z 0 3 6 (V (U p2774)) (V (U p2780))
lemma p2782 : Aug 6 10 10 15 20 0 12 := Z 12 6 9 (V (U p2772)) (V p2781)
lemma p2783 : Aug 4 8 10 8 28 6 0 := Z 0 4 4 (V p2768) (V p2768)
lemma p2784 : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U p206)) (V (U p673))
lemma p2785 : Aug 4 5 6 3 6 3 7 := Z 7 1 2 (V (U p2784)) (V (U p1500))
lemma p2786 : Aug 5 6 8 6 6 14 3 := Z 3 3 3 (V (U p2785)) (V (U p2785))
lemma p2787 : Aug 6 8 10 12 24 9 0 := Z 0 6 6 (V (U p2766)) (V (U p2786))
lemma p2788 : Aug 8 10 10 20 15 0 16 := Z 16 8 12 (V (U p2783)) (V (U p2787))
lemma p2789 : Aug 10 10 14 35 0 28 0 := Z 0 15 20 (V (U p2782)) (V (U p2788))
lemma p2790 : Aug 10 14 18 63 0 0 0 := Z 0 28 35 (V (U p2771)) (V p2789)
lemma p2791 : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U p1422) (U p1424)
lemma p2792 : Aug 3 5 7 3 12 6 0 := Z 0 1 2 (V (U p2738)) (V p2791)
lemma p2793 : Aug 4 5 7 4 11 1 5 := Z 5 3 1 (V (U p858)) (V p1486)
lemma p2794 : Aug 5 7 7 7 7 5 8 := Z 8 3 4 (V (U p2792)) (V (U p2793))
lemma p2795 : Aug 3 5 7 3 11 1 4 := Z 4 2 1 (V p1737) (V p1538)
lemma p2796 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U p1718)) (V (U p1026))
lemma p2797 : Aug 4 5 7 4 10 6 2 := Z 2 2 2 (V (U p1027)) (V (U p2796))
lemma p2798 : Aug 5 7 7 7 7 6 7 := Z 7 3 4 (V (U p2795)) (V (U p2797))
lemma p2799 : Aug 7 7 10 14 11 15 0 := Z 0 7 7 (V (U p2794)) (V (U p2798))
lemma p2800 : Aug 2 3 3 1 2 0 3 := Z 3 0 1 (V (U p688)) (V p93)
lemma p2801 : Aug 3 3 4 1 1 6 2 := Z 2 0 1 (V (U p287)) (V (U p2800))
lemma p2802 : Aug 3 4 5 1 10 4 1 := Z 1 0 1 (V (U p391)) (V (U p2801))
lemma p2803 : Aug 4 5 7 2 10 2 9 := Z 9 1 1 (V (U p2802)) (V p1526)
lemma p2804 : Aug 4 5 7 3 9 4 6 := Z 6 1 2 (V (U p1444)) (V p586)
lemma p2805 : Aug 5 7 8 5 6 15 7 := Z 7 2 3 (V (U p2803)) (V (U p2804))
lemma p2806 : Aug 4 5 7 1 12 3 9 := Z 9 0 1 (V (U p1481)) (V p1110)
lemma p2807 : Aug 4 5 7 5 8 2 4 := Z 4 4 1 (V (U p1395)) (V p1486)
lemma p2808 : Aug 5 7 8 6 5 13 7 := Z 7 1 5 (V (U p2806)) (V (U p2807))
lemma p2809 : Aug 7 8 10 11 28 14 0 := Z 0 5 6 (V (U p2805)) (V (U p2808))
lemma p2810 : Aug 7 10 15 25 43 0 0 := Z 0 14 11 (V (U p2799)) (V p2809)
lemma p2811 : Aug 3 5 6 2 9 3 4 := Z 4 1 1 (V p2738) (V (U p1745))
lemma p2812 : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U p1481)) (V (U p1500))
lemma p2813 : Aug 5 6 7 4 5 12 7 := Z 7 2 2 (V (U p2811)) (V (U p2812))
lemma p2814 : Aug 3 3 3 1 1 3 3 := Z 3 0 1 (V (U p1788)) (V (U p555))
lemma p2815 : Aug 3 3 5 1 5 6 1 := Z 1 0 1 (V (U p2725)) (V (U p2814))
lemma p2816 : Aug 3 5 6 2 10 2 5 := Z 5 1 1 (V p2815) (V p2815)
lemma p2817 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U p2742)) (V p20)
lemma p2818 : Aug 3 3 4 2 0 3 3 := Z 3 0 2 (V (U p2817)) (V (U p62))
lemma p2819 : Aug 3 4 5 2 7 5 0 := Z 0 0 2 (V (U p391)) (V (U p2818))
lemma p2820 : Aug 4 5 6 3 9 2 6 := Z 6 1 2 (V (U p1444)) (V (U p2819))
lemma p2821 : Aug 5 6 7 5 4 11 7 := Z 7 2 3 (V (U p2816)) (V (U p2820))
lemma p2822 : Aug 6 7 10 9 23 14 0 := Z 0 4 5 (V (U p2813)) (V (U p2821))
lemma p2823 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V p514) p516
lemma p2824 : Aug 2 5 6 0 5 4 5 := Z 5 0 0 (V p2823) (V p579)
lemma p2825 : Aug 2 2 5 0 2 8 0 := Z 0 0 0 (V p549) p52
lemma p2826 : Aug 2 5 5 0 15 2 2 := Z 2 0 0 (V (U p2825)) (V p710)
lemma p2827 : Aug 3 5 5 0 15 2 4 := X 15 0 0 p1819 p2826
lemma p2828 : Aug 2 3 5 0 3 8 0 := Z 0 0 0 (V p1710) (V p689)
lemma p2829 : Aug 3 5 5 0 15 3 3 := Z 3 0 0 (V (U p2828)) (V (U p1547))
lemma p2830 : Aug 5 5 6 0 5 7 15 := Z 15 0 0 (V (U p2827)) (V (U p2829))
lemma p2831 : Aug 5 6 7 0 11 20 5 := Z 5 0 0 (V (U p2824)) (V (U p2830))
lemma p2832 : Aug 4 5 6 6 9 0 1 := Z 1 1 5 (V (U p1223)) (V (U p102))
lemma p2833 : Aug 5 6 7 11 0 1 4 := Z 4 5 6 (V (U p135)) (V (U p2832))
lemma p2834 : Aug 6 7 10 11 21 9 0 := Z 0 0 11 (V (U p2831)) (V (U p2833))
lemma p2835 : Aug 7 10 12 20 23 0 12 := Z 12 9 11 (V (U p2822)) (V (U p2834))
lemma p2836 : Aug 4 4 6 2 2 7 6 := Z 6 0 2 (V (U p612)) (V (U p448))
lemma p2837 : Aug 4 4 6 2 5 7 4 := Z 4 1 1 (V (U p1443)) (V (U p1522))
lemma p2838 : Aug 4 6 8 4 7 10 5 := Z 5 2 2 (V p2836) (V p2837)
lemma p2839 : Aug 3 4 6 1 11 4 2 := Z 2 0 1 (V (U p571)) (V (U p1045))
lemma p2840 : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U p793)) (V p612)
lemma p2841 : Aug 4 6 6 2 11 2 10 := Z 10 1 1 (V (U p2839)) (V (U p2840))
lemma p2842 : Aug 3 4 6 2 8 5 1 := Z 1 0 2 (V (U p571)) (V (U p1220))
lemma p2843 : Aug 3 4 6 3 7 3 1 := Z 1 1 2 (V (U p673)) (V p2778)
lemma p2844 : Aug 4 6 6 5 8 2 5 := Z 5 2 3 (V (U p2842)) (V (U p2843))
lemma p2845 : Aug 6 6 8 7 4 15 6 := Z 6 2 5 (V (U p2841)) (V (U p2844))
lemma p2846 : Aug 6 8 10 11 25 11 0 := Z 0 4 7 (V (U p2838)) (V (U p2845))
lemma p2847 : Aug 8 10 12 23 20 0 13 := Z 13 11 12 (V (U p2846)) (V (U p2787))
lemma p2848 : Aug 10 12 15 43 0 25 0 := Z 0 20 23 (V (U p2835)) (V (U p2847))
lemma p2849 : Aug 10 15 19 68 0 0 0 := Z 0 25 43 (V (U p2810)) (V p2848)
lemma p2850 : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U p77)) (V p387)
lemma p2851 : Aug 4 5 6 3 10 1 6 := Z 6 2 1 (V (U p1203)) (V p1486)
lemma p2852 : Aug 5 6 7 3 4 12 10 := Z 10 0 3 (V (U p2280)) (V (U p2851))
lemma p2853 : Aug 3 5 6 3 12 0 3 := Z 3 1 2 (V (U p1745)) (V (U p1737))
lemma p2854 : Aug 4 5 6 1 14 3 6 := Z 6 0 1 (V (U p1857)) (V (U p1223))
lemma p2855 : Aug 5 6 7 4 3 9 11 := Z 11 3 1 (V (U p2853)) (V (U p2854))
lemma p2856 : Aug 6 7 10 7 21 21 0 := Z 0 3 4 (V (U p2852)) (V (U p2855))
lemma p2857 : Aug 7 10 12 14 42 0 14 := Z 14 7 7 (V (U p2856)) (V (U p2856))
lemma p2858 : Aug 10 12 14 28 0 28 28 := Z 28 14 14 (V (U p2857)) (V (U p2857))
lemma p2859 : Aug 10 14 24 56 0 56 0 := Z 0 28 28 (V p2858) (V p2858)
lemma p2860 : Aug 10 24 28 112 0 0 0 := Z 0 56 56 (V p2859) (V p2859)
lemma p2861 : M 2 2 1 0 0 0 1 1 0 0 0 := R (by decide)
lemma p2862 : M 2 2 1 0 0 0 1 1 0 0 1 := R (by decide)
lemma p2863 : M 2 2 2 0 0 0 1 1 0 0 0 := K 1 0 0 p2861 p2862
lemma p2864 : M 2 1 2 0 0 0 1 1 0 2 0 := Q (by decide)
lemma p2865 : M 2 3 2 0 0 0 2 1 0 0 0 := J 0 0 0 p2863 p2864
lemma p2866 : M 2 1 2 0 0 0 1 1 0 0 2 := Q (by decide)
lemma p2867 : M 1 2 2 0 2 0 0 1 0 1 2 := P (by decide)
lemma p2868 : M 2 2 2 0 2 0 1 1 0 1 2 := I 2 0 0 p2867 (N 1 1 1 2 p1)
lemma p2869 : M 2 3 2 0 2 0 2 1 0 0 2 := J 0 0 0 p2866 p2868
lemma p2870 : M 2 3 4 0 2 0 2 1 0 0 0 := K 2 0 0 p2865 p2869
lemma p2871 : M 1 2 4 0 4 0 0 1 0 3 0 := P (by decide)
lemma p2872 : M 2 2 4 0 4 0 1 1 0 3 0 := I 4 0 0 p2871 (N 1 1 3 0 p279)
lemma p2873 : M 2 5 4 0 6 0 3 1 0 0 0 := J 0 0 0 p2870 p2872
lemma p2874 : M 1 2 4 0 2 2 0 1 2 0 0 := P (by decide)
lemma p2875 : M 2 2 4 0 2 0 2 1 3 0 0 := K 2 0 0 p487 (N 1 3 0 2 (U p51))
lemma p2876 : M 3 2 4 0 2 2 2 1 2 0 0 := I 2 0 0 p2874 p2875
lemma p2877 : M 3 5 4 1 5 1 6 1 2 0 0 := J 1 0 1 p2876 (N 1 2 2 0 (U p1423))
lemma p2878 : M 5 5 4 1 5 1 9 1 0 0 0 := I 5 0 1 p2873 p2877
lemma p2879 : M 2 5 2 0 3 0 5 1 0 0 4 := J 0 0 0 p1143 (N 1 0 2 4 (V p20))
lemma p2880 : M 5 5 2 2 1 1 8 1 0 0 4 := I 1 0 2 p2879 (N 1 2 0 4 (V (U p577)))
lemma p2881 : M 5 5 6 3 6 2 7 1 0 0 0 := K 7 1 2 p2878 p2880
lemma p2882 : M 2 2 1 0 0 1 0 1 0 5 0 := R (by decide)
lemma p2883 : M 1 2 2 0 2 0 0 1 0 5 1 := P (by decide)
lemma p2884 : M 2 2 2 0 2 1 0 1 0 5 1 := I 2 0 0 p2883 (N 1 1 5 1 (V p1))
lemma p2885 : M 2 2 3 0 2 2 0 1 0 5 0 := K 0 0 0 p2882 p2884
lemma p2886 : M 2 1 3 0 1 2 0 1 0 7 0 := Q (by decide)
lemma p2887 : M 2 2 1 0 0 1 0 1 0 8 0 := R (by decide)
lemma p2888 : M 1 2 2 0 2 0 0 1 0 8 1 := P (by decide)
lemma p2889 : M 2 2 2 0 2 1 0 1 0 8 1 := I 2 0 0 p2888 (N 1 1 8 1 (V p1))
lemma p2890 : M 2 2 3 0 2 2 0 1 0 8 0 := K 0 0 0 p2887 p2889
lemma p2891 : M 2 3 3 0 3 2 0 1 0 7 0 := J 2 0 0 p2886 p2890
lemma p2892 : M 2 5 3 0 5 2 0 1 0 5 0 := J 2 0 0 p2885 p2891
lemma p2893 : M 5 5 3 1 4 2 8 1 0 5 0 := I 4 0 1 p2892 (N 1 2 5 0 (V p2612))
lemma p2894 : M 5 5 6 2 11 3 7 1 0 5 0 := K 7 1 1 p2893 (N 1 0 5 3 (U (V (U p2662))))
lemma p2895 : M 5 10 6 5 17 0 14 1 0 0 0 := J 0 3 2 p2881 p2894
lemma p2896 : M 2 2 2 0 0 1 2 1 5 0 1 := K 2 0 0 p1796 (N 1 5 0 2 (V (U p1)))
lemma p2897 : M 2 2 3 0 0 1 2 1 5 0 0 := K 2 0 0 p1795 p2896
lemma p2898 : M 2 4 3 0 2 1 4 1 5 0 0 := J 1 0 0 p2897 (N 1 5 2 0 (U p11))
lemma p2899 : M 2 4 6 0 8 1 4 1 5 0 0 := K 4 0 0 p2898 (N 1 5 0 3 (V p922))
lemma p2900 : M 2 1 2 0 1 0 0 1 7 1 1 := Q (by decide)
lemma p2901 : M 2 2 2 0 1 0 2 1 7 0 1 := J 0 0 0 (N 1 7 0 1 (U p50)) p2900
lemma p2902 : M 2 2 3 0 1 0 2 1 7 0 0 := K 2 0 0 p1799 p2901
lemma p2903 : M 2 4 3 0 4 0 4 1 7 0 0 := J 0 0 0 p2902 (N 1 7 2 0 (U p514))
lemma p2904 : M 2 1 2 0 1 0 0 1 9 1 1 := Q (by decide)
lemma p2905 : M 2 2 2 0 1 0 2 1 9 0 1 := J 0 0 0 (N 1 9 0 1 (U p50)) p2904
lemma p2906 : M 2 2 3 0 1 0 2 1 9 0 0 := K 2 0 0 p1808 p2905
lemma p2907 : M 2 4 3 0 4 0 4 1 9 0 0 := J 0 0 0 p2906 (N 1 9 2 0 (U p514))
lemma p2908 : M 4 4 3 0 4 0 8 1 7 0 0 := I 4 0 0 p2903 p2907
lemma p2909 : M 4 4 6 0 8 2 8 1 7 0 0 := K 8 0 0 p2908 (N 1 7 0 3 (U (V (U p728))))
lemma p2910 : M 6 4 6 0 8 3 12 1 5 0 0 := I 8 0 0 p2899 p2909
lemma p2911 : Aug 2 6 6 2 18 0 2 := Z 2 0 2 (V (U p28)) (V p1205)
lemma p2912 : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U p794)) (V (U p786))
lemma p2913 : Aug 4 6 6 1 19 0 9 := Z 9 0 1 (V (U p743)) (V (U p2912))
lemma p2914 : Aug 6 6 6 3 0 11 17 := Z 17 2 1 (V (U p2911)) (V (U p2913))
lemma p2915 : M 6 10 6 3 19 0 29 1 5 0 0 := J 0 0 3 p2910 (N 1 5 4 0 (U p2914))
lemma p2916 : M 11 10 6 8 14 0 43 1 0 0 0 := I 14 5 3 p2895 p2915
lemma p2917 : M 2 5 3 0 6 0 4 1 0 0 6 := J 0 0 0 p1781 (N 1 0 2 6 p526)
lemma p2918 : M 5 5 3 3 3 0 7 1 0 0 6 := I 3 0 3 p2917 (N 1 2 0 6 (V p1040))
lemma p2919 : M 2 2 2 0 0 0 2 1 0 0 9 := I 0 0 0 p1838 (N 1 1 0 9 p50)
lemma p2920 : M 2 2 1 0 0 0 2 1 0 0 11 := R (by decide)
lemma p2921 : M 2 2 3 0 0 0 2 1 0 0 11 := K 2 0 0 p2920 p1189
lemma p2922 : M 2 2 5 0 0 0 2 1 0 0 9 := K 2 0 0 p2919 p2921
lemma p2923 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U p60)) p1515
lemma p2924 : M 2 5 5 0 10 0 4 1 0 0 9 := J 0 0 0 p2922 (N 1 0 2 9 p2923)
lemma p2925 : M 5 5 5 0 10 3 10 1 0 0 9 := I 10 0 0 p2924 (N 1 2 0 9 p1858)
lemma p2926 : M 5 5 8 3 13 3 7 1 0 0 6 := K 7 3 0 p2918 p2925
lemma p2927 : Aug 4 5 6 1 11 3 8 := Z 8 0 1 (V (U p1466)) (V p1486)
lemma p2928 : Aug 5 5 6 1 3 11 11 := Y 11 0 1 (U p1827) (U p2927)
lemma p2929 : Aug 5 5 8 3 3 13 9 := Z 9 2 1 (V (U p1204)) p2928
lemma p2930 : M 5 10 8 6 26 0 16 1 0 0 6 := J 0 3 3 p2926 (N 1 0 5 6 (U p2929))
lemma p2931 : Aug 2 6 8 1 6 5 5 := Z 5 0 1 (V (U p441)) p1564
lemma p2932 : Aug 2 2 6 0 3 6 1 := Z 1 0 0 (V p10) p483
lemma p2933 : Aug 2 4 6 1 12 2 1 := Z 1 0 1 (V (U p185)) p1467
lemma p2934 : Aug 2 6 6 1 18 2 2 := Z 2 0 1 (V (U p2932)) (V p2933)
lemma p2935 : Aug 2 6 8 2 21 3 1 := Z 1 1 1 (V (U p231)) p2934
lemma p2936 : Aug 6 8 8 6 20 1 17 := Z 17 2 4 (V (U p2935)) (V p1590)
lemma p2937 : Aug 6 8 10 7 25 22 0 := Z 0 1 6 (V (U p2931)) (V p2936)
lemma p2938 : M 11 10 8 13 19 0 38 1 0 0 6 := I 19 6 7 p2930 (N 1 5 0 6 (V p2937))
lemma p2939 : M 11 10 14 21 33 0 30 1 0 0 0 := K 30 8 13 p2916 p2938
lemma p2940 : M 2 1 2 0 0 2 0 1 11 0 0 := Q (by decide)
lemma p2941 : M 2 1 2 0 0 2 0 1 11 1 0 := Q (by decide)
lemma p2942 : M 2 2 2 0 0 2 0 1 11 0 0 := J 2 0 0 p2940 p2941
lemma p2943 : M 2 5 2 1 1 1 1 1 11 0 0 := J 1 0 1 p2942 (N 1 11 2 0 (V p4))
lemma p2944 : M 3 2 1 0 0 0 3 1 13 0 0 := R (by decide)
lemma p2945 : M 3 2 1 0 0 0 3 1 13 0 1 := R (by decide)
lemma p2946 : M 3 2 2 0 0 0 3 1 13 0 0 := K 3 0 0 p2944 p2945
lemma p2947 : M 3 5 2 0 2 0 9 1 13 0 0 := J 0 0 0 p2946 (N 1 13 2 0 (U (V (U p526))))
lemma p2948 : M 5 5 2 1 1 1 10 1 11 0 0 := I 1 1 0 p2943 p2947
lemma p2949 : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U p554)) (U (V (U p2528)))
lemma p2950 : Aug 4 5 5 2 9 2 6 := Z 6 0 2 (V (U p36)) (V p2949)
lemma p2951 : M 5 5 6 3 7 3 8 1 11 0 0 := K 8 1 2 p2948 (N 1 11 0 2 (U (V (U p2950))))
lemma p2952 : Aug 5 5 6 3 3 9 8 := Z 8 1 2 (V (U p877)) (V (U p2950))
lemma p2953 : M 5 10 6 6 16 0 16 1 11 0 0 := J 0 3 3 p2951 (N 1 11 5 0 (U p2952))
lemma p2954 : M 1 2 3 0 2 1 0 1 16 0 0 := P (by decide)
lemma p2955 : M 2 2 1 0 1 0 0 1 17 0 0 := R (by decide)
lemma p2956 : M 1 2 2 0 1 1 0 1 17 0 1 := P (by decide)
lemma p2957 : M 1 2 2 0 1 1 0 1 18 0 1 := P (by decide)
lemma p2958 : M 2 2 2 0 1 2 0 1 17 0 1 := I 1 0 0 p2956 p2957
lemma p2959 : M 2 2 3 0 2 2 0 1 17 0 0 := K 0 0 0 p2955 p2958
lemma p2960 : M 3 2 3 0 2 3 0 1 16 0 0 := I 2 0 0 p2954 p2959
lemma p2961 : M 3 5 3 3 2 0 2 1 16 0 0 := J 0 0 3 p2960 (N 1 16 2 0 p63)
lemma p2962 : Aug 3 3 5 0 5 5 3 := Z 3 0 0 (V (U p100)) (U p571)
lemma p2963 : M 3 5 6 3 7 3 2 1 16 0 0 := K 2 3 0 p2961 (N 1 16 0 3 (V p2962))
lemma p2964 : M 3 1 2 0 1 0 0 1 19 1 1 := Q (by decide)
lemma p2965 : M 3 2 2 0 1 0 3 1 19 0 1 := J 0 0 0 (N 1 19 0 1 (U (V p921))) p2964
lemma p2966 : M 3 2 3 0 1 0 3 1 19 0 0 := K 3 0 0 p1901 p2965
lemma p2967 : M 3 5 3 0 4 0 9 1 19 0 0 := J 0 0 0 p2966 (N 1 19 2 0 (U p527))
lemma p2968 : M 3 5 6 0 10 0 9 1 19 0 0 := K 9 0 0 p2967 (N 1 19 0 3 (V p1776))
lemma p2969 : M 6 5 6 3 7 3 11 1 16 0 0 := I 7 3 0 p2963 p2968
lemma p2970 : Aug 4 5 6 2 12 2 6 := Z 6 0 2 (V (U p36)) p2950
lemma p2971 : Aug 5 6 6 3 3 9 11 := Z 11 1 2 (V (U p2245)) (V (U p2970))
lemma p2972 : M 6 10 6 6 16 0 22 1 16 0 0 := J 0 3 3 p2969 (N 1 16 5 0 (U p2971))
lemma p2973 : M 11 10 6 12 10 0 38 1 11 0 0 := I 10 6 6 p2953 p2972
lemma p2974 : Aug 1 8 9 0 16 7 0 := matrix_leaf (by decide)
lemma p2975 : Aug 1 8 9 0 32 5 0 := matrix_leaf (by decide)
lemma p2976 : Aug 1 8 8 0 16 0 6 := matrix_leaf (by decide)
lemma p2977 : Aug 1 6 7 0 14 0 4 := matrix_leaf (by decide)
lemma p2978 : Aug 5 6 7 10 4 5 0 := Z 0 0 10 (V (U p848)) (V p136)
lemma p2979 : Aug 6 7 7 14 7 0 0 := Z 0 4 10 (V (U p157)) (V (U p2978))
lemma p2980 : Aug 6 7 8 14 7 4 0 := Z 0 0 14 (V (U p2977)) p2979
lemma p2981 : Aug 6 8 8 14 12 0 4 := Z 4 0 14 (V (U p2483)) (V p2980)
lemma p2982 : Aug 8 8 8 16 0 10 10 := Z 10 2 14 (V (U p420)) (V (U p2981))
lemma p2983 : Aug 8 8 9 16 10 16 0 := Z 0 0 16 (V (U p2976)) (V (U p2982))
lemma p2984 : Aug 8 9 9 16 15 0 16 := Z 16 0 16 (V (U p2975)) (V p2983)
lemma p2985 : Aug 8 9 10 16 22 16 0 := Z 0 0 16 (V (U p2974)) (V p2984)
lemma p2986 : Aug 8 10 10 16 28 0 16 := Z 16 0 16 (V (U p1297)) (V p2985)
lemma p2987 : Aug 8 10 11 16 34 0 16 := Z 16 0 16 (V (U p1297)) p2986
lemma p2988 : M 11 10 14 28 26 0 22 1 11 0 0 := K 22 12 16 p2973 (N 1 11 0 6 (U (V (U p2987))))
lemma p2989 : M 22 10 14 49 5 0 52 1 0 0 0 := I 5 21 28 p2939 p2988
lemma p2990 : M 2 2 1 0 0 1 0 1 0 0 14 := R (by decide)
lemma p2991 : M 1 2 2 0 0 0 0 1 0 0 15 := P (by decide)
lemma p2992 : M 2 2 2 0 0 2 0 1 0 0 15 := I 0 0 0 p2991 (N 1 1 0 15 (V p50))
lemma p2993 : M 2 2 3 0 0 3 0 1 0 0 14 := K 0 0 0 p2990 p2992
lemma p2994 : M 2 5 3 1 3 2 0 1 0 0 14 := J 2 0 1 p2993 (N 1 0 2 14 (V p21))
lemma p2995 : Aug 3 3 5 3 1 5 0 := Z 0 0 3 (V (U p100)) p563
lemma p2996 : M 5 5 3 4 0 2 5 1 0 0 14 := I 0 1 3 p2994 (N 1 2 0 14 (V p2995))
lemma p2997 : M 1 2 2 0 0 0 0 1 0 0 17 := P (by decide)
lemma p2998 : M 2 2 2 0 0 0 2 1 0 0 17 := I 0 0 0 p2997 (N 1 1 0 17 p50)
lemma p2999 : M 1 2 2 0 0 0 0 1 0 0 19 := P (by decide)
lemma p3000 : M 2 2 2 0 0 0 2 1 0 0 19 := I 0 0 0 p2999 (N 1 1 0 19 p50)
lemma p3001 : M 2 2 4 0 0 0 2 1 0 0 17 := K 2 0 0 p2998 p3000
lemma p3002 : M 2 5 4 0 8 0 4 1 0 0 17 := J 0 0 0 p3001 (N 1 0 2 17 p1515)
lemma p3003 : M 5 5 4 2 6 2 7 1 0 0 17 := I 6 0 2 p3002 (N 1 2 0 17 (V p2764))
lemma p3004 : M 5 5 7 6 6 4 3 1 0 0 14 := K 3 4 2 p2996 p3003
lemma p3005 : Aug 1 5 5 1 12 0 1 := matrix_leaf (by decide)
lemma p3006 : Aug 4 5 5 1 12 3 5 := Z 5 0 1 (V (U p332)) (V (U p2754))
lemma p3007 : Aug 5 5 5 2 4 5 11 := Z 11 1 1 (U (V (U p3005))) (V (U p3006))
lemma p3008 : Aug 5 5 7 4 6 13 3 := Z 3 2 2 (V (U p1440)) (V p3007)
lemma p3009 : M 5 10 7 10 19 0 6 1 0 0 14 := J 0 6 4 p3004 (N 1 0 5 14 (U p3008))
lemma p3010 : Aug 3 5 6 0 2 12 4 := Z 4 0 0 (V p2085) (V p2085)
lemma p3011 : Aug 3 6 6 0 2 5 12 := Z 12 0 0 (V (U p1652)) (V p3010)
lemma p3012 : Aug 3 6 7 0 2 6 12 := Z 12 0 0 (V (U p1652)) p3011
lemma p3013 : Aug 3 5 6 0 15 2 6 := Z 6 0 0 (V (U p99)) p1791
lemma p3014 : Aug 5 5 6 0 2 15 11 := Y 15 0 0 (U p1947) (U p3013)
lemma p3015 : Aug 5 6 7 0 2 16 15 := Z 15 0 0 (V (U p1947)) (V p3014)
lemma p3016 : Aug 6 7 8 0 22 27 2 := Z 2 0 0 (V (U p3012)) (V (U p3015))
lemma p3017 : Aug 6 7 10 2 27 31 0 := Z 0 2 0 (V (U p1975)) p3016
lemma p3018 : M 11 10 7 12 17 0 37 1 0 0 14 := I 17 10 2 p3009 (N 1 5 0 14 (V p3017))
lemma p3019 : M 2 2 1 0 0 0 2 1 0 0 21 := R (by decide)
lemma p3020 : M 2 2 3 0 0 0 2 1 0 0 21 := K 2 0 0 p3019 p695
lemma p3021 : M 2 5 3 0 6 0 4 1 0 0 21 := J 0 0 0 p3020 (N 1 0 2 21 p526)
lemma p3022 : M 5 5 3 3 3 0 7 1 0 0 21 := I 3 0 3 p3021 (N 1 2 0 21 (V p1040))
lemma p3023 : M 2 2 2 0 0 0 2 1 0 0 24 := I 0 0 0 p1998 (N 1 1 0 24 p50)
lemma p3024 : M 2 2 1 0 0 0 2 1 0 0 26 := R (by decide)
lemma p3025 : M 1 2 2 0 0 0 0 1 0 0 27 := P (by decide)
lemma p3026 : M 2 2 2 0 0 0 2 1 0 0 27 := I 0 0 0 p3025 (N 1 1 0 27 p50)
lemma p3027 : M 2 2 3 0 0 0 2 1 0 0 26 := K 2 0 0 p3024 p3026
lemma p3028 : M 2 2 5 0 0 0 2 1 0 0 24 := K 2 0 0 p3023 p3027
lemma p3029 : M 2 5 5 0 10 0 4 1 0 0 24 := J 0 0 0 p3028 (N 1 0 2 24 p2923)
lemma p3030 : M 5 5 5 0 10 3 10 1 0 0 24 := I 10 0 0 p3029 (N 1 2 0 24 p1858)
lemma p3031 : M 5 5 8 3 13 3 7 1 0 0 21 := K 7 3 0 p3022 p3030
lemma p3032 : M 5 10 8 6 26 0 16 1 0 0 21 := J 0 3 3 p3031 (N 1 0 5 21 (U p2929))
lemma p3033 : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V p10) p164
lemma p3034 : Aug 2 6 6 1 6 4 4 := Z 4 0 1 (V p3033) (V p668)
lemma p3035 : Aug 2 6 8 2 7 5 3 := Z 3 1 1 (V p242) p3034
lemma p3036 : Aug 2 6 6 2 12 2 2 := Z 2 0 2 (V (U p28)) (V p1441)
lemma p3037 : Aug 2 6 7 2 16 2 2 := Z 2 0 2 (V (U p28)) p3036
lemma p3038 : Aug 2 6 8 2 20 2 2 := Z 2 0 2 (V (U p28)) p3037
lemma p3039 : Aug 6 8 8 7 18 2 15 := Z 15 2 5 (V (U p3038)) (V p2010)
lemma p3040 : Aug 6 8 10 9 23 18 0 := Z 0 2 7 (V (U p3035)) (V p3039)
lemma p3041 : M 11 10 8 15 17 0 34 1 0 0 21 := I 17 6 9 p3032 (N 1 5 0 21 (V p3040))
lemma p3042 : M 11 10 15 27 34 0 22 1 0 0 14 := K 22 12 15 p3018 p3041
lemma p3043 : Aug 1 2 10 0 7 7 0 := matrix_leaf (by decide)
lemma p3044 : Aug 2 8 9 4 26 3 0 := Z 0 0 4 (V (U p1275)) (V p235)
lemma p3045 : Aug 2 8 10 4 32 3 0 := Z 0 0 4 (V (U p1275)) p3044
lemma p3046 : Aug 2 10 10 5 40 0 2 := Z 2 1 4 (V (U p1074)) (V p3045)
lemma p3047 : Aug 2 10 11 5 47 0 2 := Z 2 0 5 (V (U p3043)) p3046
lemma p3048 : Aug 2 3 9 1 9 8 0 := Z 0 0 1 (V (U p11)) p2601
lemma p3049 : Aug 2 3 7 0 5 6 2 := Z 2 0 0 (V (U p60)) p392
lemma p3050 : Aug 3 5 7 4 11 4 0 := Z 0 1 3 (V (U p1024)) (V p580)
lemma p3051 : Aug 3 7 7 5 17 0 3 := Z 3 1 4 (V (U p2601)) (V p3050)
lemma p3052 : Aug 3 7 9 5 23 5 0 := Z 0 0 5 (V (U p3049)) (V p3051)
lemma p3053 : Aug 3 9 9 6 31 0 4 := Z 4 1 5 (V (U p3048)) (V p3052)
lemma p3054 : Aug 3 9 10 6 38 4 0 := Z 0 0 6 (V (U p1414)) (V p3053)
lemma p3055 : Aug 3 10 11 8 44 0 2 := Z 2 2 6 (V (U p1038)) (V p3054)
lemma p3056 : Aug 2 4 7 1 4 4 3 := Z 3 0 1 (V (U p279)) p1622
lemma p3057 : Aug 2 4 8 1 4 5 3 := Z 3 0 1 (V (U p279)) p3056
lemma p3058 : Aug 2 4 9 1 4 6 3 := Z 3 0 1 (V (U p279)) p3057
lemma p3059 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
lemma p3060 : Aug 4 6 6 3 15 2 5 := Z 5 0 3 (V (U p35)) (V p296)
lemma p3061 : Aug 4 6 7 3 19 2 5 := Z 5 0 3 (V (U p35)) p3060
lemma p3062 : Aug 4 7 8 4 23 8 1 := Z 1 1 3 (V (U p3056)) (V p3061)
lemma p3063 : Aug 4 8 8 4 28 1 8 := Z 8 0 4 (V (U p3059)) (V p3062)
lemma p3064 : Aug 4 8 9 4 33 1 8 := Z 8 0 4 (V (U p3059)) p3063
lemma p3065 : Aug 4 9 10 5 39 11 0 := Z 0 1 4 (V (U p3058)) (V p3064)
lemma p3066 : Aug 2 5 6 0 3 6 4 := Z 4 0 0 (V p310) (V p672)
lemma p3067 : Aug 2 6 6 0 3 5 6 := Z 6 0 0 (V (U p441)) (V p3066)
lemma p3068 : Aug 2 6 7 0 3 6 6 := Z 6 0 0 (V (U p441)) p3067
lemma p3069 : Aug 2 6 8 0 3 7 6 := Z 6 0 0 (V (U p441)) p3068
lemma p3070 : Aug 2 6 9 0 3 8 6 := Z 6 0 0 (V (U p441)) p3069
lemma p3071 : Aug 3 6 6 0 16 1 9 := Z 9 0 0 (V (U p656)) (V p2087)
lemma p3072 : Aug 3 6 8 1 21 11 0 := Z 0 1 0 (V (U p2692)) (V p3071)
lemma p3073 : Aug 6 8 9 3 33 0 19 := Z 19 1 2 (V (U p3072)) (V (U p2090))
lemma p3074 : Aug 6 9 10 3 41 25 0 := Z 0 0 3 (V (U p3070)) (V p3073)
lemma p3075 : Aug 9 10 10 8 36 0 36 := Z 36 5 3 (V (U p3065)) (V (U p3074))
lemma p3076 : Aug 10 10 11 12 0 40 32 := Z 32 4 8 (V (U p2071)) (V (U p3075))
lemma p3077 : Aug 10 11 13 20 0 34 32 := Z 32 8 12 (V (U p3055)) (V p3076)
lemma p3078 : Aug 10 11 15 25 0 36 27 := Z 27 5 20 (V (U p3047)) p3077
lemma p3079 : M 22 10 15 52 9 0 49 1 0 0 14 := I 9 27 25 p3042 (N 1 11 0 14 (U p3078))
lemma p3080 : M 22 10 29 101 14 0 0 1 0 0 0 := K 0 49 52 p2989 p3079
lemma p3081 : M 1 3 3 0 2 1 0 0 0 0 0 := P (by decide)
lemma p3082 : M 2 1 3 0 1 2 0 0 1 0 0 := Q (by decide)
lemma p3083 : M 1 2 2 1 0 0 0 0 1 1 1 := P (by decide)
lemma p3084 : M 1 2 2 0 1 0 1 0 2 1 1 := P (by decide)
lemma p3085 : M 2 2 2 1 0 0 1 0 1 1 1 := I 0 1 0 p3083 p3084
lemma p3086 : M 2 2 3 1 0 1 1 0 1 1 0 := K 1 0 1 (N 0 1 1 0 (V (U p1))) p3085
lemma p3087 : M 2 3 3 1 1 1 1 0 1 0 0 := J 1 0 1 p3082 p3086
lemma p3088 : M 3 3 3 1 1 2 1 0 0 0 0 := I 1 0 1 p3081 p3087
lemma p3089 : M 3 5 3 1 1 2 5 0 0 0 0 := J 2 1 0 p3088 (N 0 0 3 0 (U p689))
lemma p3090 : M 3 5 7 2 11 2 4 0 0 0 0 := K 4 1 1 p3089 (N 0 0 0 3 (V p1543))
lemma p3091 : Aug 3 5 7 2 9 2 6 := Z 6 1 1 (V (U p2602)) p2662
lemma p3092 : M 3 10 7 4 20 0 10 0 0 0 0 := J 0 2 2 p3090 (N 0 0 5 0 p3091)
lemma p3093 : Aug 3 7 10 2 30 12 0 := Z 0 2 0 (V (U p655)) p1879
lemma p3094 : M 3 10 14 6 50 0 8 0 0 0 0 := K 8 4 2 p3092 (N 0 0 0 7 (V p3093))
lemma p3095 : Aug 2 3 8 0 4 8 2 := Z 2 0 0 (V p11) p392
lemma p3096 : Aug 2 3 9 0 5 9 2 := Z 2 0 0 (V (U p141)) p3095
lemma p3097 : Aug 3 4 5 3 2 1 4 := Z 4 1 2 (V (U p1044)) p1227
lemma p3098 : Aug 3 5 6 4 4 6 0 := Z 0 1 3 (V (U p1024)) (V p3097)
lemma p3099 : Aug 3 6 7 5 7 0 5 := Z 5 1 4 (V (U p1411)) (V p3098)
lemma p3100 : Aug 3 7 8 5 13 7 0 := Z 0 0 5 (V (U p3049)) (V p3099)
lemma p3101 : Aug 3 8 8 5 17 0 7 := Z 7 0 5 (V (U p654)) (V p3100)
lemma p3102 : Aug 3 8 9 5 21 0 7 := Z 7 0 5 (V (U p654)) p3101
lemma p3103 : Aug 3 9 10 5 30 9 0 := Z 0 0 5 (V (U p3096)) (V p3102)
lemma p3104 : Aug 3 10 11 6 37 0 8 := Z 8 1 5 (V (U p1413)) (V p3103)
lemma p3105 : Aug 3 10 13 7 44 0 7 := Z 7 1 6 (V (U p1413)) p3104
lemma p3106 : Aug 3 10 15 8 51 0 6 := Z 6 1 7 (V (U p1413)) p3105
lemma p3107 : M 3 10 29 14 101 0 0 0 0 0 0 := K 0 6 8 p3094 (N 0 0 0 14 p3106)
lemma p3108 : Aug 10 25 29 117 0 0 0 := (U (combine (by decide) p3080 p3107))
lemma p3109 : Aug 2 10 28 7 119 0 2 := Z 2 1 6 (V p1074) p1617
lemma p3110 : Aug 2 10 30 7 130 0 2 := Z 2 0 7 (V (U p1601)) p3109
lemma p3111 : Aug 2 10 32 8 136 0 1 := Z 1 1 7 (V p1074) p3110
lemma p3112 : Aug 2 10 34 8 147 0 1 := Z 1 0 8 (V (U p1601)) p3111
lemma p3113 : Aug 2 10 36 9 153 0 0 := Z 0 1 8 (V p1074) p3112
lemma p3114 : Aug 2 10 38 9 164 0 0 := Z 0 0 9 (V (U p1601)) p3113
lemma p3115 : Aug 2 10 40 9 175 0 0 := Z 0 0 9 (V (U p1601)) p3114
lemma p3116 : Aug 2 10 42 9 186 0 0 := Z 0 0 9 (V (U p1601)) p3115
lemma p3117 : Aug 2 10 44 9 197 0 0 := Z 0 0 9 (V (U p1601)) p3116
lemma p3118 : Aug 2 10 46 9 208 0 0 := Z 0 0 9 (V (U p1601)) p3117
lemma p3119 : Aug 2 10 48 9 219 0 0 := Z 0 0 9 (V (U p1601)) p3118
lemma p3120 : Aug 2 10 50 9 230 0 0 := Z 0 0 9 (V (U p1601)) p3119
lemma p3121 : Aug 2 10 52 9 241 0 0 := Z 0 0 9 (V (U p1601)) p3120
lemma p3122 : Aug 2 10 54 9 252 0 0 := Z 0 0 9 (V (U p1601)) p3121
lemma p3123 : Aug 2 10 16 0 72 0 11 := Z 11 0 0 (V p1601) p2066
lemma p3124 : Aug 2 10 18 0 81 0 11 := Z 11 0 0 (V p1601) p3123
lemma p3125 : Aug 2 10 20 0 90 0 11 := Z 11 0 0 (V p1601) p3124
lemma p3126 : Aug 2 10 22 0 99 0 11 := Z 11 0 0 (V p1601) p3125
lemma p3127 : Aug 2 10 24 0 108 0 11 := Z 11 0 0 (V p1601) p3126
lemma p3128 : Aug 2 10 26 0 117 0 11 := Z 11 0 0 (V p1601) p3127
lemma p3129 : Aug 2 10 28 0 126 0 11 := Z 11 0 0 (V p1601) p3128
lemma p3130 : Aug 2 10 30 0 135 0 11 := Z 11 0 0 (V p1601) p3129
lemma p3131 : Aug 2 10 32 0 144 0 11 := Z 11 0 0 (V p1601) p3130
lemma p3132 : Aug 2 10 34 0 153 0 11 := Z 11 0 0 (V p1601) p3131
lemma p3133 : Aug 2 10 36 0 162 0 11 := Z 11 0 0 (V p1601) p3132
lemma p3134 : Aug 2 10 38 0 171 0 11 := Z 11 0 0 (V p1601) p3133
lemma p3135 : Aug 2 10 40 0 180 0 11 := Z 11 0 0 (V p1601) p3134
lemma p3136 : Aug 2 10 42 0 189 0 11 := Z 11 0 0 (V p1601) p3135
lemma p3137 : Aug 2 10 44 0 198 0 11 := Z 11 0 0 (V p1601) p3136
lemma p3138 : Aug 2 10 46 0 207 0 11 := Z 11 0 0 (V p1601) p3137
lemma p3139 : Aug 2 10 48 0 216 0 11 := Z 11 0 0 (V p1601) p3138
lemma p3140 : Aug 2 10 50 0 225 0 11 := Z 11 0 0 (V p1601) p3139
lemma p3141 : Aug 2 10 52 0 234 0 11 := Z 11 0 0 (V p1601) p3140
lemma p3142 : Aug 1 2 10 1 9 0 0 := matrix_leaf (by decide)
lemma p3143 : Aug 2 2 9 1 3 5 1 := Z 1 0 1 (V (U p1)) p1276
lemma p3144 : Aug 2 7 8 3 12 5 1 := Z 1 1 2 (V p1015) (V p818)
lemma p3145 : Aug 2 8 8 3 16 1 5 := Z 5 0 3 (V (U p348)) (V p3144)
lemma p3146 : Aug 2 8 9 3 20 1 5 := Z 5 0 3 (V (U p348)) p3145
lemma p3147 : Aug 2 9 10 4 25 6 0 := Z 0 1 3 (V (U p3143)) (V p3146)
lemma p3148 : Aug 2 10 10 5 25 0 5 := Z 5 1 4 (V (U p3142)) (V p3147)
lemma p3149 : Aug 2 10 11 5 30 0 5 := Z 5 0 5 (V (U p2074)) p3148
lemma p3150 : Aug 2 10 12 6 30 0 4 := Z 4 1 5 (V (U p3142)) p3149
lemma p3151 : Aug 2 10 13 6 35 0 4 := Z 4 0 6 (V (U p2074)) p3150
lemma p3152 : Aug 2 10 14 6 40 0 4 := Z 4 0 6 (V (U p2074)) p3151
lemma p3153 : Aug 2 10 15 6 45 0 4 := Z 4 0 6 (V (U p2074)) p3152
lemma p3154 : Aug 2 10 16 6 50 0 4 := Z 4 0 6 (V (U p2074)) p3153
lemma p3155 : Aug 2 10 17 6 55 0 4 := Z 4 0 6 (V (U p2074)) p3154
lemma p3156 : Aug 2 10 18 6 60 0 4 := Z 4 0 6 (V (U p2074)) p3155
lemma p3157 : Aug 2 10 19 6 65 0 4 := Z 4 0 6 (V (U p2074)) p3156
lemma p3158 : Aug 2 10 20 6 70 0 4 := Z 4 0 6 (V (U p2074)) p3157
lemma p3159 : Aug 2 10 21 6 75 0 4 := Z 4 0 6 (V (U p2074)) p3158
lemma p3160 : Aug 2 10 22 6 80 0 4 := Z 4 0 6 (V (U p2074)) p3159
lemma p3161 : Aug 2 10 23 6 85 0 4 := Z 4 0 6 (V (U p2074)) p3160
lemma p3162 : Aug 2 10 24 6 90 0 4 := Z 4 0 6 (V (U p2074)) p3161
lemma p3163 : Aug 2 10 25 6 95 0 4 := Z 4 0 6 (V (U p2074)) p3162
lemma p3164 : Aug 2 10 26 6 100 0 4 := Z 4 0 6 (V (U p2074)) p3163
lemma p3165 : Aug 2 10 27 6 105 0 4 := Z 4 0 6 (V (U p2074)) p3164
lemma p3166 : Aug 2 10 28 6 110 0 4 := Z 4 0 6 (V (U p2074)) p3165
lemma p3167 : Aug 2 10 29 6 115 0 4 := Z 4 0 6 (V (U p2074)) p3166
lemma p3168 : Aug 2 10 30 6 120 0 4 := Z 4 0 6 (V (U p2074)) p3167
lemma p3169 : Aug 2 10 31 6 125 0 4 := Z 4 0 6 (V (U p2074)) p3168
lemma p3170 : Aug 2 10 32 6 130 0 4 := Z 4 0 6 (V (U p2074)) p3169
lemma p3171 : Aug 2 10 33 6 135 0 4 := Z 4 0 6 (V (U p2074)) p3170
lemma p3172 : Aug 2 10 34 6 140 0 4 := Z 4 0 6 (V (U p2074)) p3171
lemma p3173 : Aug 2 10 35 6 145 0 4 := Z 4 0 6 (V (U p2074)) p3172
lemma p3174 : Aug 2 10 36 6 150 0 4 := Z 4 0 6 (V (U p2074)) p3173
lemma p3175 : Aug 2 10 37 6 155 0 4 := Z 4 0 6 (V (U p2074)) p3174
lemma p3176 : Aug 2 10 38 6 160 0 4 := Z 4 0 6 (V (U p2074)) p3175
lemma p3177 : Aug 2 10 39 6 165 0 4 := Z 4 0 6 (V (U p2074)) p3176
lemma p3178 : Aug 2 10 40 6 170 0 4 := Z 4 0 6 (V (U p2074)) p3177
lemma p3179 : Aug 2 10 41 6 175 0 4 := Z 4 0 6 (V (U p2074)) p3178
lemma p3180 : Aug 2 10 42 6 180 0 4 := Z 4 0 6 (V (U p2074)) p3179
lemma p3181 : Aug 2 10 43 6 185 0 4 := Z 4 0 6 (V (U p2074)) p3180
lemma p3182 : Aug 2 10 44 6 190 0 4 := Z 4 0 6 (V (U p2074)) p3181
lemma p3183 : Aug 2 10 45 6 195 0 4 := Z 4 0 6 (V (U p2074)) p3182
lemma p3184 : Aug 2 10 46 6 200 0 4 := Z 4 0 6 (V (U p2074)) p3183
lemma p3185 : Aug 2 10 47 6 205 0 4 := Z 4 0 6 (V (U p2074)) p3184
lemma p3186 : Aug 2 10 48 6 210 0 4 := Z 4 0 6 (V (U p2074)) p3185
lemma p3187 : Aug 2 8 10 1 35 9 0 := Z 0 0 1 (V (U p1642)) (V p1570)
lemma p3188 : Aug 2 8 8 3 28 1 2 := Z 2 1 2 (V (U p1076)) (V p2935)
lemma p3189 : Aug 3 6 6 0 18 1 8 := X 18 0 0 p819 p2310
lemma p3190 : Aug 4 6 6 0 18 1 11 := X 18 0 0 p819 p3189
lemma p3191 : Aug 5 6 6 0 18 1 14 := X 18 0 0 p819 p3190
lemma p3192 : Aug 6 6 6 0 1 17 18 := Z 18 0 0 (V (U p819)) (V (U p3191))
lemma p3193 : Aug 6 6 8 1 22 23 0 := Z 0 1 0 (V (U p2319)) (V (U p3192))
lemma p3194 : Aug 6 8 8 1 30 1 22 := Z 22 0 1 (V (U p2311)) (V (U p3193))
lemma p3195 : Aug 8 8 8 4 2 24 27 := Z 27 3 1 (V (U p3188)) (V (U p3194))
lemma p3196 : Aug 8 8 10 6 30 32 0 := Z 0 2 4 (U (V (U p2411))) (V (U p3195))
lemma p3197 : Aug 8 10 10 7 41 0 29 := Z 29 1 6 (V (U p3187)) (V (U p3196))
lemma p3198 : Aug 8 10 12 9 48 0 27 := Z 27 2 7 (V (U p1606)) p3197
lemma p3199 : Aug 8 10 14 10 57 0 26 := Z 26 1 9 (V (U p3187)) p3198
lemma p3200 : Aug 8 10 16 12 64 0 24 := Z 24 2 10 (V (U p1606)) p3199
lemma p3201 : Aug 8 10 18 13 73 0 23 := Z 23 1 12 (V (U p3187)) p3200
lemma p3202 : Aug 8 10 20 15 80 0 21 := Z 21 2 13 (V (U p1606)) p3201
lemma p3203 : Aug 8 10 22 16 89 0 20 := Z 20 1 15 (V (U p3187)) p3202
lemma p3204 : Aug 8 10 24 18 96 0 18 := Z 18 2 16 (V (U p1606)) p3203
lemma p3205 : Aug 8 10 26 19 105 0 17 := Z 17 1 18 (V (U p3187)) p3204
lemma p3206 : Aug 8 10 28 21 112 0 15 := Z 15 2 19 (V (U p1606)) p3205
lemma p3207 : Aug 8 10 30 22 121 0 14 := Z 14 1 21 (V (U p3187)) p3206
lemma p3208 : Aug 8 10 32 24 128 0 12 := Z 12 2 22 (V (U p1606)) p3207
lemma p3209 : Aug 8 10 34 25 137 0 11 := Z 11 1 24 (V (U p3187)) p3208
lemma p3210 : Aug 8 10 36 27 144 0 9 := Z 9 2 25 (V (U p1606)) p3209
lemma p3211 : Aug 8 10 38 28 153 0 8 := Z 8 1 27 (V (U p3187)) p3210
lemma p3212 : Aug 8 10 40 30 160 0 6 := Z 6 2 28 (V (U p1606)) p3211
lemma p3213 : Aug 8 10 42 31 169 0 5 := Z 5 1 30 (V (U p3187)) p3212
lemma p3214 : Aug 8 10 44 33 176 0 3 := Z 3 2 31 (V (U p1606)) p3213
lemma p3215 : Aug 8 10 46 34 185 0 2 := Z 2 1 33 (V (U p3187)) p3214
lemma p3216 : Aug 8 10 48 35 194 0 1 := Z 1 1 34 (V (U p3187)) p3215
lemma p3217 : Aug 2 10 12 5 35 0 5 := Z 5 0 5 (V (U p2074)) p3149
lemma p3218 : Aug 2 10 13 5 40 0 5 := Z 5 0 5 (V (U p2074)) p3217
lemma p3219 : Aug 2 10 14 5 45 0 5 := Z 5 0 5 (V (U p2074)) p3218
lemma p3220 : Aug 2 10 15 5 50 0 5 := Z 5 0 5 (V (U p2074)) p3219
lemma p3221 : Aug 2 10 16 5 55 0 5 := Z 5 0 5 (V (U p2074)) p3220
lemma p3222 : Aug 2 10 17 5 60 0 5 := Z 5 0 5 (V (U p2074)) p3221
lemma p3223 : Aug 2 10 18 5 65 0 5 := Z 5 0 5 (V (U p2074)) p3222
lemma p3224 : Aug 2 10 19 5 70 0 5 := Z 5 0 5 (V (U p2074)) p3223
lemma p3225 : Aug 2 10 20 5 75 0 5 := Z 5 0 5 (V (U p2074)) p3224
lemma p3226 : Aug 2 10 21 5 80 0 5 := Z 5 0 5 (V (U p2074)) p3225
lemma p3227 : Aug 2 10 22 5 85 0 5 := Z 5 0 5 (V (U p2074)) p3226
lemma p3228 : Aug 2 10 23 5 90 0 5 := Z 5 0 5 (V (U p2074)) p3227
lemma p3229 : Aug 2 10 24 5 95 0 5 := Z 5 0 5 (V (U p2074)) p3228
lemma p3230 : Aug 2 10 25 5 100 0 5 := Z 5 0 5 (V (U p2074)) p3229
lemma p3231 : Aug 2 10 26 5 105 0 5 := Z 5 0 5 (V (U p2074)) p3230
lemma p3232 : Aug 2 10 27 5 110 0 5 := Z 5 0 5 (V (U p2074)) p3231
lemma p3233 : Aug 2 10 28 5 115 0 5 := Z 5 0 5 (V (U p2074)) p3232
lemma p3234 : Aug 2 10 29 5 120 0 5 := Z 5 0 5 (V (U p2074)) p3233
lemma p3235 : Aug 2 10 30 5 125 0 5 := Z 5 0 5 (V (U p2074)) p3234
lemma p3236 : Aug 2 10 31 5 130 0 5 := Z 5 0 5 (V (U p2074)) p3235
lemma p3237 : Aug 2 10 32 5 135 0 5 := Z 5 0 5 (V (U p2074)) p3236
lemma p3238 : Aug 2 10 33 5 140 0 5 := Z 5 0 5 (V (U p2074)) p3237
lemma p3239 : Aug 2 10 34 5 145 0 5 := Z 5 0 5 (V (U p2074)) p3238
lemma p3240 : Aug 2 10 35 5 150 0 5 := Z 5 0 5 (V (U p2074)) p3239
lemma p3241 : Aug 2 10 36 5 155 0 5 := Z 5 0 5 (V (U p2074)) p3240
lemma p3242 : Aug 2 10 37 5 160 0 5 := Z 5 0 5 (V (U p2074)) p3241
lemma p3243 : Aug 2 10 38 5 165 0 5 := Z 5 0 5 (V (U p2074)) p3242
lemma p3244 : Aug 2 10 39 5 170 0 5 := Z 5 0 5 (V (U p2074)) p3243
lemma p3245 : Aug 2 10 40 5 175 0 5 := Z 5 0 5 (V (U p2074)) p3244
lemma p3246 : Aug 8 10 38 29 151 0 7 := Z 7 2 27 (V (U p1606)) p3210
lemma p3247 : Aug 8 10 40 31 158 0 5 := Z 5 2 29 (V (U p1606)) p3246
lemma p3248 : Aug 2 10 10 4 30 0 6 := Z 6 0 4 (V (U p2074)) (V p3147)
lemma p3249 : Aug 2 10 11 4 35 0 6 := Z 6 0 4 (V (U p2074)) p3248
lemma p3250 : Aug 2 10 12 4 40 0 6 := Z 6 0 4 (V (U p2074)) p3249
lemma p3251 : Aug 2 10 13 4 45 0 6 := Z 6 0 4 (V (U p2074)) p3250
lemma p3252 : Aug 2 10 14 4 50 0 6 := Z 6 0 4 (V (U p2074)) p3251
lemma p3253 : Aug 2 10 15 4 55 0 6 := Z 6 0 4 (V (U p2074)) p3252
lemma p3254 : Aug 2 10 16 4 60 0 6 := Z 6 0 4 (V (U p2074)) p3253
lemma p3255 : Aug 2 10 17 4 65 0 6 := Z 6 0 4 (V (U p2074)) p3254
lemma p3256 : Aug 2 10 18 4 70 0 6 := Z 6 0 4 (V (U p2074)) p3255
lemma p3257 : Aug 2 10 19 4 75 0 6 := Z 6 0 4 (V (U p2074)) p3256
lemma p3258 : Aug 2 10 20 4 80 0 6 := Z 6 0 4 (V (U p2074)) p3257
lemma p3259 : Aug 2 10 21 4 85 0 6 := Z 6 0 4 (V (U p2074)) p3258
lemma p3260 : Aug 2 10 22 4 90 0 6 := Z 6 0 4 (V (U p2074)) p3259
lemma p3261 : Aug 2 10 23 4 95 0 6 := Z 6 0 4 (V (U p2074)) p3260
lemma p3262 : Aug 2 10 24 4 100 0 6 := Z 6 0 4 (V (U p2074)) p3261
lemma p3263 : Aug 2 10 25 4 105 0 6 := Z 6 0 4 (V (U p2074)) p3262
lemma p3264 : Aug 2 10 26 4 110 0 6 := Z 6 0 4 (V (U p2074)) p3263
lemma p3265 : Aug 2 10 27 4 115 0 6 := Z 6 0 4 (V (U p2074)) p3264
lemma p3266 : Aug 2 10 28 4 120 0 6 := Z 6 0 4 (V (U p2074)) p3265
lemma p3267 : Aug 2 10 29 4 125 0 6 := Z 6 0 4 (V (U p2074)) p3266
lemma p3268 : Aug 2 10 30 4 130 0 6 := Z 6 0 4 (V (U p2074)) p3267
lemma p3269 : Aug 2 10 31 4 135 0 6 := Z 6 0 4 (V (U p2074)) p3268
lemma p3270 : Aug 2 10 32 4 140 0 6 := Z 6 0 4 (V (U p2074)) p3269
lemma p3271 : Aug 2 10 30 6 135 0 3 := Z 3 0 6 (V (U p1601)) p1618
lemma p3272 : Aug 2 10 32 6 146 0 3 := Z 3 0 6 (V (U p1601)) p3271
lemma p3273 : Aug 2 10 15 2 65 0 8 := Z 8 0 2 (V (U p2074)) p2516
lemma p3274 : Aug 2 10 16 2 70 0 8 := Z 8 0 2 (V (U p2074)) p3273
lemma p3275 : Aug 2 10 17 2 75 0 8 := Z 8 0 2 (V (U p2074)) p3274
lemma p3276 : Aug 2 10 18 2 80 0 8 := Z 8 0 2 (V (U p2074)) p3275
lemma p3277 : Aug 2 10 19 2 85 0 8 := Z 8 0 2 (V (U p2074)) p3276
lemma p3278 : Aug 2 10 20 2 90 0 8 := Z 8 0 2 (V (U p2074)) p3277
lemma p3279 : Aug 2 10 21 2 95 0 8 := Z 8 0 2 (V (U p2074)) p3278
lemma p3280 : Aug 2 10 22 2 100 0 8 := Z 8 0 2 (V (U p2074)) p3279
lemma p3281 : Aug 2 10 23 2 105 0 8 := Z 8 0 2 (V (U p2074)) p3280
lemma p3282 : Aug 2 10 24 2 110 0 8 := Z 8 0 2 (V (U p2074)) p3281
lemma p3283 : Aug 2 10 25 2 115 0 8 := Z 8 0 2 (V (U p2074)) p3282
lemma p3284 : Aug 2 10 26 2 120 0 8 := Z 8 0 2 (V (U p2074)) p3283
lemma p3285 : Aug 2 10 27 2 125 0 8 := Z 8 0 2 (V (U p2074)) p3284
lemma p3286 : Aug 2 10 28 2 130 0 8 := Z 8 0 2 (V (U p2074)) p3285
lemma p3287 : Aug 2 4 7 1 6 3 3 := Z 3 0 1 (V (U p9)) p1622
lemma p3288 : Aug 2 4 8 1 6 4 3 := Z 3 0 1 (V (U p279)) p3287
lemma p3289 : Aug 2 4 9 1 6 5 3 := Z 3 0 1 (V (U p279)) p3288
lemma p3290 : Aug 1 4 7 0 7 0 3 := matrix_leaf (by decide)
lemma p3291 : Aug 2 4 6 2 8 3 0 := Z 0 0 2 (V (U p185)) p809
lemma p3292 : Aug 2 4 7 2 11 3 0 := Z 0 0 2 (V (U p185)) p3291
lemma p3293 : Aug 4 5 5 4 8 1 3 := Z 3 2 2 (V (U p809)) (V (U p1228))
lemma p3294 : Aug 4 5 6 4 8 6 1 := Z 1 0 4 (V (U p286)) (V p3293)
lemma p3295 : Aug 4 5 7 4 8 9 1 := Z 1 0 4 (V (U p286)) p3294
lemma p3296 : Aug 4 7 7 6 11 1 7 := Z 7 2 4 (V (U p3292)) (V p3295)
lemma p3297 : Aug 4 7 8 6 11 10 1 := Z 1 0 6 (V (U p3290)) (V p3296)
lemma p3298 : Aug 4 8 8 6 15 1 10 := Z 10 0 6 (V (U p1965)) (V p3297)
lemma p3299 : Aug 4 8 9 6 19 1 10 := Z 10 0 6 (V (U p1965)) p3298
lemma p3300 : Aug 4 9 10 7 24 13 0 := Z 0 1 6 (V (U p3289)) (V p3299)
lemma p3301 : Aug 4 10 10 7 29 0 13 := Z 13 0 7 (V (U p1960)) (V p3300)
lemma p3302 : Aug 4 10 11 7 34 0 13 := Z 13 0 7 (V (U p1960)) p3301
lemma p3303 : Aug 4 10 12 7 39 0 13 := Z 13 0 7 (V (U p1960)) p3302
lemma p3304 : Aug 4 10 13 7 44 0 13 := Z 13 0 7 (V (U p1960)) p3303
lemma p3305 : Aug 4 10 14 7 49 0 13 := Z 13 0 7 (V (U p1960)) p3304
lemma p3306 : Aug 4 10 15 7 54 0 13 := Z 13 0 7 (V (U p1960)) p3305
lemma p3307 : Aug 4 10 16 7 59 0 13 := Z 13 0 7 (V (U p1960)) p3306
lemma p3308 : Aug 4 10 17 7 64 0 13 := Z 13 0 7 (V (U p1960)) p3307
lemma p3309 : Aug 4 10 18 7 69 0 13 := Z 13 0 7 (V (U p1960)) p3308
lemma p3310 : Aug 4 10 19 7 74 0 13 := Z 13 0 7 (V (U p1960)) p3309
lemma p3311 : Aug 4 10 20 7 79 0 13 := Z 13 0 7 (V (U p1960)) p3310
lemma p3312 : Aug 4 10 21 7 84 0 13 := Z 13 0 7 (V (U p1960)) p3311
lemma p3313 : Aug 4 10 22 7 89 0 13 := Z 13 0 7 (V (U p1960)) p3312
lemma p3314 : Aug 4 10 23 7 94 0 13 := Z 13 0 7 (V (U p1960)) p3313
lemma p3315 : Aug 4 10 24 7 99 0 13 := Z 13 0 7 (V (U p1960)) p3314
lemma p3316 : Aug 4 10 25 7 104 0 13 := Z 13 0 7 (V (U p1960)) p3315
lemma p3317 : Aug 4 10 26 7 109 0 13 := Z 13 0 7 (V (U p1960)) p3316
lemma p3318 : Aug 2 10 15 7 55 0 1 := Z 1 0 7 (V (U p1316)) p1345
lemma p3319 : Aug 2 10 16 7 61 0 1 := Z 1 0 7 (V (U p1316)) p3318
lemma p3320 : Aug 2 10 17 7 67 0 1 := Z 1 0 7 (V (U p1316)) p3319
lemma p3321 : Aug 2 10 18 7 73 0 1 := Z 1 0 7 (V (U p1316)) p3320
lemma p3322 : Aug 2 10 19 7 79 0 1 := Z 1 0 7 (V (U p1316)) p3321
lemma p3323 : Aug 2 10 20 7 85 0 1 := Z 1 0 7 (V (U p1316)) p3322
lemma p3324 : Aug 2 10 13 6 48 0 2 := Z 2 0 6 (V (U p1316)) p1349
lemma p3325 : Aug 2 10 14 6 54 0 2 := Z 2 0 6 (V (U p1316)) p3324
lemma p3326 : Aug 2 10 15 6 60 0 2 := Z 2 0 6 (V (U p1316)) p3325
lemma p3327 : Aug 2 10 16 6 66 0 2 := Z 2 0 6 (V (U p1316)) p3326
lemma p3328 : Aug 2 10 17 6 72 0 2 := Z 2 0 6 (V (U p1316)) p3327
lemma p3329 : Aug 2 10 18 6 78 0 2 := Z 2 0 6 (V (U p1316)) p3328
lemma p3330 : Aug 2 4 7 0 10 9 0 := Z 0 0 0 (V (U p432)) p333
lemma p3331 : Aug 2 4 8 0 14 9 0 := Z 0 0 0 (V (U p432)) p3330
lemma p3332 : Aug 4 4 4 0 3 6 7 := Y 6 0 0 (U p207) (U p1521)
lemma p3333 : Aug 4 4 6 1 9 9 2 := Z 2 1 0 (U (V (U p280))) (V (U p3332))
lemma p3334 : Aug 4 6 6 1 16 2 9 := Z 9 0 1 (V (U p743)) (V p3333)
lemma p3335 : Aug 4 6 8 2 20 12 1 := Z 1 1 1 (V (U p668)) (V p3334)
lemma p3336 : Aug 4 8 8 2 29 1 12 := Z 12 0 2 (V (U p3331)) (V p3335)
lemma p3337 : Aug 4 8 10 3 35 15 0 := Z 0 1 2 (V (U p2253)) (V p3336)
lemma p3338 : Aug 4 10 10 4 43 0 14 := Z 14 1 3 (V (U p1619)) (V p3337)
lemma p3339 : Aug 4 10 12 5 51 0 13 := Z 13 1 4 (V (U p1619)) p3338
lemma p3340 : Aug 4 10 14 6 59 0 12 := Z 12 1 5 (V (U p1619)) p3339
lemma p3341 : Aug 4 10 16 7 67 0 11 := Z 11 1 6 (V (U p1619)) p3340
lemma p3342 : Aug 10 12 16 21 0 53 33 := Z 33 3 18 (V (U p1608)) p2098
lemma p3343 : Aug 10 16 16 28 0 44 46 := Z 46 7 21 (V (U p3341)) (V p3342)
lemma p3344 : Aug 10 16 18 30 0 54 42 := Z 42 2 28 (V (U p3274)) (V p3343)
lemma p3345 : Aug 10 18 18 36 0 44 48 := Z 48 6 30 (V (U p3329)) (V p3344)
lemma p3346 : Aug 10 18 20 43 0 49 37 := Z 37 7 36 (V (U p3321)) (V p3345)
lemma p3347 : Aug 10 20 20 50 0 38 42 := Z 42 7 43 (V (U p3323)) (V p3346)
lemma p3348 : Aug 10 20 22 53 0 49 35 := Z 35 3 50 (V (U p2590)) (V p3347)
lemma p3349 : Aug 10 22 22 55 0 43 47 := Z 47 2 53 (V (U p3280)) (V p3348)
lemma p3350 : Aug 10 22 24 58 0 54 40 := Z 40 3 55 (V (U p2592)) (V p3349)
lemma p3351 : Aug 10 24 24 63 0 44 49 := Z 49 5 58 (V (U p1638)) (V p3350)
lemma p3352 : Aug 10 24 26 68 0 48 44 := Z 44 5 63 (V (U p1638)) p3351
lemma p3353 : Aug 10 26 28 75 0 57 41 := Z 41 7 68 (V (U p3317)) (V p3352)
lemma p3354 : Aug 10 28 28 77 0 49 55 := Z 55 2 75 (V (U p3286)) (V p3353)
lemma p3355 : Aug 10 28 30 84 0 57 42 := Z 42 7 77 (V (U p3109)) (V p3354)
lemma p3356 : Aug 10 30 30 90 0 45 51 := Z 51 6 84 (V (U p3271)) (V p3355)
lemma p3357 : Aug 10 30 32 90 0 62 45 := Z 45 0 90 (V (U p3130)) (V p3356)
lemma p3358 : Aug 10 32 32 96 0 48 56 := Z 56 6 90 (V (U p3272)) (V p3357)
lemma p3359 : Aug 10 32 34 104 0 57 40 := Z 40 8 96 (V (U p3111)) (V p3358)
lemma p3360 : Aug 10 32 36 108 0 63 36 := Z 36 4 104 (V (U p3270)) p3359
lemma p3361 : Aug 10 32 38 116 0 64 28 := Z 28 8 108 (V (U p3111)) p3360
lemma p3362 : Aug 10 32 40 124 0 65 20 := Z 20 8 116 (V (U p3111)) p3361
lemma p3363 : Aug 10 40 40 155 0 25 34 := Z 34 31 124 (V (U p3247)) (V p3362)
lemma p3364 : Aug 10 40 42 160 0 39 20 := Z 20 5 155 (V (U p3245)) (V p3363)
lemma p3365 : Aug 10 40 44 165 0 44 15 := Z 15 5 160 (V (U p3245)) p3364
lemma p3366 : Aug 10 40 46 170 0 49 10 := Z 10 5 165 (V (U p3245)) p3365
lemma p3367 : Aug 10 40 48 175 0 54 5 := Z 5 5 170 (V (U p3245)) p3366
lemma p3368 : Aug 10 48 48 210 0 6 19 := Z 19 35 175 (V (U p3216)) (V p3367)
lemma p3369 : Aug 10 48 50 216 0 23 0 := Z 0 6 210 (V (U p3186)) (V p3368)
lemma p3370 : Aug 10 50 50 225 0 0 14 := Z 14 9 216 (V (U p3120)) (V p3369)
lemma p3371 : Aug 10 50 52 225 0 25 0 := Z 0 0 225 (V (U p3140)) (V p3370)
lemma p3372 : Aug 10 52 52 234 0 0 16 := Z 16 9 225 (V (U p3121)) (V p3371)
lemma p3373 : Aug 10 52 54 234 0 27 0 := Z 0 0 234 (V (U p3141)) (V p3372)
lemma p3374 : Aug 10 54 54 243 0 0 18 := Z 18 9 234 (V (U p3122)) (V p3373)
lemma p3375 : Aug 10 54 56 252 0 0 9 := Z 9 9 243 (V (U p3122)) p3374
lemma p3376 : Aug 10 54 58 261 0 0 0 := Z 0 9 252 (V (U p3122)) p3375
lemma p3377 : Aug 5 6 7 3 0 13 12 := Z 12 3 0 (V (U p2853)) (V (U p1472))
lemma p3378 : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U p1500)) (V p1471)
lemma p3379 : Aug 5 7 7 2 3 14 14 := Z 14 0 2 (V (U p2281)) (V (U p3378))
lemma p3380 : Aug 5 7 13 5 3 26 11 := Z 11 3 2 (V p3377) p3379
lemma p3381 : Aug 5 13 14 10 6 22 21 := Z 21 5 5 (V p3380) (V p3380)
lemma p3382 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U p514)) (V p526)
lemma p3383 : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V p1736) (V p433)
lemma p3384 : Aug 4 5 7 1 15 2 8 := X 15 0 1 p1945 p3383
lemma p3385 : Aug 3 5 5 0 15 0 6 := Z 6 0 0 (V (U p1504)) (V (U p1776))
lemma p3386 : Aug 4 5 10 0 25 0 10 := Z 10 0 0 (V p1471) p1472
lemma p3387 : Aug 5 7 14 1 5 33 15 := Z 15 1 0 (V (U p3384)) p2286
lemma p3388 : Aug 5 7 8 3 2 16 13 := Z 13 1 2 (V (U p3384)) (V (U p3378))
lemma p3389 : Aug 5 7 14 6 2 28 10 := Z 10 3 3 (V p3377) p3388
lemma p3390 : Aug 5 14 14 7 7 25 27 := Z 27 1 6 (V p3387) (V p3389)
lemma p3391 : Aug 5 14 27 17 13 48 15 := Z 15 10 7 (V p3381) (V p3390)
lemma p3392 : Aug 5 6 8 4 0 14 11 := Z 11 2 2 (V (U p1477)) (V (U p1477))
lemma p3393 : Aug 5 7 8 2 4 16 14 := Z 14 1 1 (V (U p3384)) (V (U p3384))
lemma p3394 : Aug 5 8 13 6 4 25 12 := Z 12 4 2 (V p3392) (V p3393)
lemma p3395 : Aug 5 13 15 11 7 23 20 := Z 20 5 6 (V p3380) (V p3394)
lemma p3396 : Aug 3 5 6 0 15 3 5 := Z 5 0 0 (V (U p579)) (V p1481)
lemma p3397 : Aug 5 6 7 0 3 15 15 := Z 15 0 0 (V (U p3396)) (V (U p1472))
lemma p3398 : Aug 4 5 7 0 15 2 10 := Z 10 0 0 (V (U p1481)) (V p1471)
lemma p3399 : Aug 5 7 8 4 3 15 11 := Z 11 0 4 (V (U p3398)) (V (U p2793))
lemma p3400 : Aug 5 7 14 4 6 30 11 := Z 11 0 4 (V p3397) p3399
lemma p3401 : Aug 5 6 8 3 1 16 11 := Z 11 1 2 (V (U p2245)) (V p1948)
lemma p3402 : Aug 4 5 8 1 19 1 8 := X 19 0 1 p2278 p2247
lemma p3403 : Aug 5 8 8 1 1 18 19 := Z 19 0 1 (V (U p1553)) (V (U p3402))
lemma p3404 : Aug 5 8 14 4 2 30 15 := Z 15 3 1 (V p3401) (V p3403)
lemma p3405 : Aug 5 14 15 8 8 26 26 := Z 26 4 4 (V p3400) (V p3404)
lemma p3406 : Aug 5 15 27 19 15 46 15 := Z 15 11 8 (V p3395) (V p3405)
lemma p3407 : Aug 5 27 29 36 28 30 29 := Z 29 17 19 (V p3391) (V p3406)
lemma p3408 : Aug 5 14 28 14 14 54 18 := Z 18 7 7 (V p3390) (V p3390)
lemma p3409 : Aug 5 15 28 16 16 52 18 := Z 18 8 8 (V p3405) (V p3405)
lemma p3410 : Aug 5 28 29 30 30 36 38 := Z 38 14 16 (V p3408) (V p3409)
lemma p3411 : Aug 5 29 55 66 58 67 0 := Z 0 36 30 (V p3407) (V p3410)
lemma p3412 : Aug 5 7 8 4 0 16 12 := Z 12 2 2 (V (U p3378)) (V (U p3378))
lemma p3413 : Aug 5 8 13 4 0 27 16 := Z 16 0 4 (V p2035) (V p3412)
lemma p3414 : Aug 5 13 15 9 3 27 22 := Z 22 5 4 (V p3380) (V p3413)
lemma p3415 : Aug 5 6 7 2 2 14 12 := Y 14 1 1 (U p3383) (U p3384)
lemma p3416 : Aug 5 7 14 5 4 28 11 := Z 11 2 3 (V p3415) p3388
lemma p3417 : Aug 5 6 8 1 1 19 13 := Y 19 0 1 (U p2278) (U p3402)
lemma p3418 : Aug 5 8 14 2 2 31 18 := Z 18 1 1 (V p3417) p3403
lemma p3419 : Aug 5 14 15 7 6 29 26 := Z 26 5 2 (V p3416) (V p3418)
lemma p3420 : Aug 5 15 27 16 9 48 20 := Z 20 9 7 (V p3414) (V p3419)
lemma p3421 : Aug 3 5 6 1 15 3 3 := Z 3 0 1 (V (U p1545)) (V p2683)
lemma p3422 : Aug 3 3 4 0 0 4 6 := Z 6 0 0 (V (U p526)) (V (U p526))
lemma p3423 : Aug 5 6 7 2 4 10 14 := Z 14 1 1 (V (U p3421)) (V (U p2366))
lemma p3424 : Aug 3 5 7 1 14 3 5 := Z 5 0 1 (V (U p1776)) (V p2754)
lemma p3425 : Aug 4 5 7 1 14 7 5 := Z 5 0 1 (V (U p1721)) (V (U p1523))
lemma p3426 : Aug 5 7 7 2 10 10 13 := Z 13 1 1 (V (U p3424)) (V (U p3425))
lemma p3427 : Aug 5 7 13 4 14 27 8 := Z 8 2 2 (V p3423) (V p3426)
lemma p3428 : Aug 5 8 13 5 2 26 14 := Z 14 2 3 (V p1478) (V p3388)
lemma p3429 : Aug 5 13 15 9 16 22 22 := Z 22 4 5 (V p3427) (V p3428)
lemma p3430 : Aug 4 5 7 3 12 3 5 := Z 5 1 2 (V (U p1538)) (V p2949)
lemma p3431 : Aug 5 7 8 3 5 15 12 := Z 12 0 3 (V (U p3398)) (V (U p3430))
lemma p3432 : Aug 5 7 14 3 8 30 12 := Z 12 0 3 (V p3397) p3431
lemma p3433 : Aug 5 7 8 2 2 14 17 := Z 17 1 1 (V (U p2367)) (V (U p2367))
lemma p3434 : Aug 4 4 5 1 4 7 5 := Z 5 0 1 (V (U p1521)) (V (U p1443))
lemma p3435 : Aug 4 5 7 1 13 5 7 := Z 7 0 1 (V (U p2023)) (V p3434)
lemma p3436 : Aug 5 7 8 2 10 14 12 := Z 12 1 1 (V (U p3435)) (V (U p3435))
lemma p3437 : Aug 5 8 14 4 12 29 12 := Z 12 2 2 (V p3433) (V p3436)
lemma p3438 : Aug 5 14 15 7 20 24 26 := Z 26 3 4 (V p3432) (V p3437)
lemma p3439 : Aug 5 15 27 16 36 48 15 := Z 15 9 7 (V p3429) (V p3438)
lemma p3440 : Aug 5 27 30 32 45 35 32 := Z 32 16 16 (V p3420) (V p3439)
lemma p3441 : Aug 5 7 14 2 3 33 14 := Z 14 2 0 (V (U p3378)) p2286
lemma p3442 : Aug 1 3 4 0 1 0 3 := matrix_leaf (by decide)
lemma p3443 : Aug 3 4 5 0 8 8 1 := Z 1 0 0 (V (U p3442)) (V p612)
lemma p3444 : Aug 4 5 6 1 14 2 7 := Z 7 0 1 (V (U p3443)) (V (U p1538))
lemma p3445 : Aug 5 6 8 1 2 17 14 := Z 14 0 1 (V (U p1472)) (V (U p3444))
lemma p3446 : Aug 5 8 8 2 2 16 18 := Z 18 1 1 (V (U p3402)) (V (U p3402))
lemma p3447 : Aug 5 8 14 3 4 32 15 := Z 15 1 2 (V p3445) (V p3446)
lemma p3448 : Aug 5 14 15 5 7 29 30 := Z 30 2 3 (V p3441) (V p3447)
lemma p3449 : Aug 5 15 28 13 15 56 21 := Z 21 5 8 (V p3448) (V p3405)
lemma p3450 : Aug 3 5 5 0 10 2 7 := X 10 0 0 p1226 p1943
lemma p3451 : Aug 5 5 7 0 4 17 10 := Z 10 0 0 (V (U p3450)) (V (U p1884))
lemma p3452 : Aug 5 7 7 1 5 13 16 := Z 16 1 0 (V (U p2246)) (V p3451)
lemma p3453 : Aug 5 7 14 3 8 32 11 := Z 11 1 2 (V p3452) (V p1863)
lemma p3454 : Aug 5 8 14 3 1 32 16 := Z 16 2 1 (V p1478) (V p3403)
lemma p3455 : Aug 5 14 15 6 9 27 29 := Z 29 3 3 (V p3453) (V p3454)
lemma p3456 : Aug 5 7 14 9 3 25 6 := Z 6 5 4 (V p2158) p3399
lemma p3457 : Aug 3 4 6 3 1 6 2 := Z 2 2 1 (V (U p22)) (V p1109)
lemma p3458 : Aug 3 6 6 3 1 5 6 := Z 6 0 3 (V (U p1474)) (V p3457)
lemma p3459 : Aug 5 6 6 4 0 10 10 := X 0 1 3 p1585 (V p3458)
lemma p3460 : Aug 5 6 8 5 1 13 9 := Z 9 1 4 (V (U p2245)) p3459
lemma p3461 : Aug 5 8 14 7 3 27 11 := Z 11 5 2 (V p3460) (V p3446)
lemma p3462 : Aug 5 14 15 16 6 17 18 := Z 18 9 7 (V p3456) (V p3461)
lemma p3463 : Aug 5 15 28 22 15 47 11 := Z 11 6 16 (V p3455) (V p3462)
lemma p3464 : Aug 5 28 30 35 30 32 34 := Z 34 13 22 (V p3449) (V p3463)
lemma p3465 : Aug 5 30 55 67 75 66 0 := Z 0 32 35 (V p3440) (V p3464)
lemma p3466 : Aug 5 55 59 133 133 0 0 := Z 0 66 67 (V p3411) (V p3465)
lemma p3467 : Aug 10 55 59 266 0 0 0 := X 0 133 133 p3466 p3466
lemma p3468 : Aug 5 5 8 6 6 6 6 := Z 6 3 3 (V (U p2733)) (V (U p2733))
lemma p3469 : Aug 5 8 10 12 12 12 0 := Z 0 6 6 (V p3468) (V p3468)
lemma p3470 : Aug 8 10 10 24 24 0 0 := Z 0 12 12 (V (U p3469)) (V (U p3469))
lemma p3471 : Aug 10 10 16 48 0 0 0 := Z 0 24 24 (V (U p3470)) (V (U p3470))
lemma p3472 : Aug 2 3 4 0 2 3 3 := Z 3 0 0 (V p514) (V p1535)
lemma p3473 : Aug 3 4 5 1 6 7 1 := Z 1 0 1 (V (U p3472)) (V (U p1423))
lemma p3474 : Aug 4 5 5 1 11 3 6 := Z 6 0 1 (V (U p1942)) (V (U p3473))
lemma p3475 : Aug 5 5 8 5 6 7 7 := Z 7 1 4 (V (U p3474)) (U (V (U p3293)))
lemma p3476 : Aug 3 4 5 1 4 7 2 := Z 2 1 0 (V (U p109)) (V p293)
lemma p3477 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U p78)) (V p1220)
lemma p3478 : Aug 4 5 6 4 10 2 3 := Z 3 2 2 (V (U p1228)) (V (U p1228))
lemma p3479 : Aug 5 6 8 7 7 5 7 := Z 7 3 4 (V (U p296)) (V (U p3478))
lemma p3480 : Aug 5 8 11 12 13 14 0 := Z 0 5 7 (V p3475) (V p3479)
lemma p3481 : Aug 3 3 4 0 4 4 3 := Z 3 0 0 (V (U p77)) (V (U p77))
lemma p3482 : Aug 3 4 5 0 8 4 4 := Z 4 0 0 (V (U p206)) (V p3481)
lemma p3483 : Aug 4 5 5 0 10 4 8 := Z 8 0 0 (V (U p1729)) (V (U p3482))
lemma p3484 : Aug 5 5 9 5 9 10 5 := Z 5 0 5 (V (U p3483)) (U p1230)
lemma p3485 : Aug 4 5 6 5 11 1 1 := Z 1 2 3 (V (U p396)) (V (U p945))
lemma p3486 : Aug 5 5 6 4 2 12 4 := Z 4 2 2 (V (U p2603)) (V (U p2603))
lemma p3487 : Aug 5 6 9 9 3 5 7 := Z 7 5 4 (V (U p3485)) (V p3486)
lemma p3488 : Aug 5 9 11 14 13 12 0 := Z 0 5 9 (V (U p3484)) (V p3487)
lemma p3489 : Aug 5 11 17 26 26 0 0 := Z 0 12 14 (V p3480) (V p3488)
lemma p3490 : Aug 10 11 17 52 0 0 0 := X 0 26 26 p3489 p3489
lemma p3491 : Aug 3 4 6 2 10 2 2 := Z 2 1 1 (V (U p673)) (V (U p673))
lemma p3492 : Aug 4 6 6 3 6 4 9 := Z 9 1 2 (V (U p2839)) (V (U p3491))
lemma p3493 : Aug 2 3 6 1 6 3 1 := Z 1 0 1 p77 p555
lemma p3494 : Aug 3 4 6 0 8 12 0 := Z 0 0 0 (V (U p3422)) (V (U p3422))
lemma p3495 : Aug 3 4 6 4 4 1 2 := Z 2 1 3 (V p673) (V p563)
lemma p3496 : Aug 4 6 6 4 13 2 4 := Z 4 0 4 (V (U p3494)) (V (U p3495))
lemma p3497 : Aug 6 6 6 6 3 6 11 := Z 11 2 4 (V (U p2008)) (V (U p3496))
lemma p3498 : Aug 6 6 10 9 10 20 0 := Z 0 3 6 (V (U p3492)) (V (U p3497))
lemma p3499 : Aug 3 5 6 1 13 3 4 := Z 4 0 1 (V p2962) (V (U p2612))
lemma p3500 : Aug 3 3 5 1 3 4 3 := Z 3 1 0 (V (U p555)) p387
lemma p3501 : Aug 3 3 5 2 2 7 0 := Z 0 2 0 (V (U p89)) (V p292)
lemma p3502 : Aug 3 5 6 3 11 3 1 := Z 1 1 2 (V (U p3500)) (V (U p3501))
lemma p3503 : Aug 5 6 6 4 6 5 10 := Z 10 1 3 (V (U p3499)) (V (U p3502))
lemma p3504 : Aug 3 3 5 2 3 3 2 := Z 2 1 1 (V (U p555)) p2712
lemma p3505 : Aug 3 5 6 3 11 2 2 := Z 2 1 2 (V (U p2612)) (V p3504)
lemma p3506 : Aug 5 6 6 6 4 4 8 := Z 8 3 3 (V (U p3505)) (V (U p3505))
lemma p3507 : Aug 6 6 10 10 9 18 0 := Z 0 4 6 (V (U p3503)) (V (U p3506))
lemma p3508 : Aug 6 10 12 19 38 0 0 := Z 0 9 10 (V (U p3498)) (V (U p3507))
lemma p3509 : Aug 10 12 12 38 0 0 19 := Z 19 19 19 (V (U p3508)) (V (U p3508))
lemma p3510 : Aug 10 12 18 57 0 0 0 := Z 0 19 38 (V (U p3508)) p3509
lemma p3511 : Aug 4 5 7 2 15 2 6 := Z 6 1 1 (V (U p1538)) (V (U p1110))
lemma p3512 : Aug 5 7 8 4 4 12 13 := Z 13 2 2 (V (U p3511)) (V (U p3511))
lemma p3513 : Aug 7 8 10 8 24 26 0 := Z 0 4 4 (V (U p3512)) (V (U p3512))
lemma p3514 : Aug 8 10 14 16 52 0 16 := Z 16 8 8 (V (U p3513)) (V (U p3513))
lemma p3515 : Aug 4 5 7 2 18 1 5 := Z 5 1 1 (V (U p1223)) (V (U p1526))
lemma p3516 : Aug 5 5 5 0 3 7 15 := Z 15 0 0 (V (U p2665)) (V (U p2827))
lemma p3517 : Aug 5 5 7 2 4 18 5 := Z 5 2 0 (V (U p857)) (V p3516)
lemma p3518 : Aug 5 7 9 4 5 10 16 := Z 16 2 2 (V (U p3515)) (V p3517)
lemma p3519 : Aug 4 5 7 3 11 1 7 := Z 7 2 1 (V (U p1500)) (V p1110)
lemma p3520 : Aug 5 5 7 2 3 12 10 := Z 10 2 0 (V (U p1204)) p1860
lemma p3521 : Aug 5 7 9 5 4 17 9 := Z 9 3 2 (V (U p3519)) (V p3520)
lemma p3522 : Aug 7 9 10 9 27 25 0 := Z 0 4 5 (V (U p3518)) (V (U p3521))
lemma p3523 : Aug 9 10 14 18 50 0 18 := Z 18 9 9 (V (U p3522)) (V (U p3522))
lemma p3524 : Aug 10 14 17 34 0 34 34 := Z 34 16 18 (V (U p3514)) (V (U p3523))
lemma p3525 : Aug 10 17 28 68 0 68 0 := Z 0 34 34 (V p3524) (V p3524)
lemma p3526 : Aug 10 28 34 136 0 0 0 := Z 0 68 68 (V p3525) (V p3525)
lemma p3527 : M 1 3 3 0 1 0 0 1 0 0 0 := P (by decide)
lemma p3528 : M 2 1 3 0 1 2 0 1 1 0 0 := Q (by decide)
lemma p3529 : M 2 2 1 0 0 0 2 1 1 1 1 := R (by decide)
lemma p3530 : M 2 2 2 0 0 1 2 1 1 1 1 := K 2 0 0 p3529 (N 1 1 1 2 (V (U p1)))
lemma p3531 : M 2 2 3 0 0 2 2 1 1 1 0 := K 2 0 0 (N 1 1 1 0 (V (U p1))) p3530
lemma p3532 : M 2 3 3 0 1 2 2 1 1 0 0 := J 2 0 0 p3528 p3531
lemma p3533 : M 3 3 3 0 1 2 2 1 0 0 0 := I 1 0 0 p3527 p3532
lemma p3534 : M 1 2 3 0 2 0 0 1 0 3 0 := P (by decide)
lemma p3535 : M 3 2 3 1 1 1 1 1 0 3 0 := I 1 0 1 p3534 (N 1 1 3 0 p4)
lemma p3536 : M 3 5 3 1 2 1 3 1 0 0 0 := J 1 0 1 p3533 p3535
lemma p3537 : M 1 2 2 0 0 0 0 1 0 0 3 := P (by decide)
lemma p3538 : M 3 2 2 0 0 0 4 1 0 0 3 := I 0 0 0 p3537 (N 1 1 0 3 p549)
lemma p3539 : M 1 2 3 0 0 0 0 1 0 0 5 := P (by decide)
lemma p3540 : M 3 2 3 0 0 0 4 1 0 0 5 := I 0 0 0 p3539 (N 1 1 0 5 p1710)
lemma p3541 : M 3 2 5 0 0 0 4 1 0 0 3 := K 4 0 0 p3538 p3540
lemma p3542 : Aug 1 3 3 0 9 0 0 := matrix_leaf (by decide)
lemma p3543 : Aug 3 3 3 0 0 0 9 := Z 9 0 0 (V (U p3542)) (V (U p1774))
lemma p3544 : Aug 3 3 4 0 0 12 0 := Z 0 0 0 (V (U p525)) (V p3543)
lemma p3545 : Aug 3 3 5 0 0 15 0 := Z 0 0 0 (V (U p525)) p3544
lemma p3546 : M 3 5 5 0 15 0 4 1 0 0 3 := J 0 0 0 p3541 (N 1 0 2 3 (U p3545))
lemma p3547 : M 3 5 8 1 17 1 3 1 0 0 0 := K 3 1 0 p3536 p3546
lemma p3548 : M 1 2 4 0 4 0 0 1 0 5 0 := P (by decide)
lemma p3549 : M 3 2 4 1 3 0 1 1 0 5 0 := I 3 0 1 p3548 (N 1 1 5 0 (U p1706))
lemma p3550 : M 1 3 2 0 0 0 0 1 0 7 0 := P (by decide)
lemma p3551 : M 3 3 2 0 0 0 6 1 0 7 0 := I 0 0 0 p3550 (N 1 1 7 0 (V p550))
lemma p3552 : M 3 3 4 0 1 1 6 1 0 7 0 := K 6 0 0 p3551 (N 1 0 7 2 (V (U p291)))
lemma p3553 : M 3 5 4 1 4 0 7 1 0 5 0 := J 0 1 0 p3549 p3552
lemma p3554 : M 3 5 8 1 12 1 7 1 0 5 0 := K 7 1 0 p3553 (N 1 0 5 4 (V p3443))
lemma p3555 : M 3 10 8 2 29 0 10 1 0 0 0 := J 0 1 1 p3547 p3554
lemma p3556 : M 1 2 4 0 2 2 0 1 3 0 0 := P (by decide)
lemma p3557 : M 3 2 1 0 0 0 3 1 4 0 0 := R (by decide)
lemma p3558 : M 3 2 1 0 0 0 3 1 4 0 1 := R (by decide)
lemma p3559 : M 3 2 2 0 0 0 3 1 4 0 0 := K 3 0 0 p3557 p3558
lemma p3560 : M 3 2 4 0 2 0 3 1 4 0 0 := K 3 0 0 p3559 (N 1 4 0 2 (U (V p514)))
lemma p3561 : M 4 2 4 0 2 2 3 1 3 0 0 := I 2 0 0 p3556 p3560
lemma p3562 : M 4 5 4 1 6 1 8 1 3 0 0 := J 1 0 1 p3561 (N 1 3 2 0 (U p1109))
lemma p3563 : M 4 5 8 2 14 2 7 1 3 0 0 := K 7 1 1 p3562 (N 1 3 0 4 (V p1486))
lemma p3564 : M 4 2 4 0 2 0 4 1 7 0 0 := I 2 0 0 p1802 p1811
lemma p3565 : M 4 5 4 0 8 0 10 1 7 0 0 := J 0 0 0 p3564 (N 1 7 2 0 (U p1470))
lemma p3566 : M 4 5 8 1 15 1 9 1 7 0 0 := K 9 0 1 p3565 (N 1 7 0 4 (V p1110))
lemma p3567 : M 8 5 8 3 13 3 16 1 3 0 0 := I 13 2 1 p3563 p3566
lemma p3568 : Aug 3 4 4 0 4 2 7 := Z 7 0 0 (V (U p505)) (V (U p505))
lemma p3569 : Aug 3 4 5 1 4 2 6 := Z 6 1 0 (V (U p1044)) p3568
lemma p3570 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U p1422) p3569
lemma p3571 : Aug 5 5 8 1 3 21 8 := Z 8 1 0 (V (U p3570)) (V p2668)
lemma p3572 : Aug 5 8 8 3 3 12 19 := Z 19 2 1 (V (U p2217)) (V p3571)
lemma p3573 : M 8 10 8 6 25 0 35 1 3 0 0 := J 0 3 3 p3567 (N 1 3 5 0 (U p3572))
lemma p3574 : M 11 10 8 8 23 0 45 1 0 0 0 := I 23 2 6 p3555 p3573
lemma p3575 : M 2 5 4 0 6 0 5 1 0 0 8 := J 0 0 0 p547 (N 1 0 2 8 p711)
lemma p3576 : M 5 5 4 3 3 1 9 1 0 0 8 := I 3 0 3 p3575 (N 1 2 0 8 (V p945))
lemma p3577 : M 2 2 1 0 0 0 2 1 0 0 14 := R (by decide)
lemma p3578 : M 2 2 2 0 0 0 2 1 0 0 15 := I 0 0 0 p2991 (N 1 1 0 15 p50)
lemma p3579 : M 2 2 3 0 0 0 2 1 0 0 14 := K 2 0 0 p3577 p3578
lemma p3580 : M 2 2 5 0 0 0 2 1 0 0 12 := K 2 0 0 p1189 p3579
lemma p3581 : M 2 5 5 0 10 0 4 1 0 0 12 := J 0 0 0 p3580 (N 1 0 2 12 p2923)
lemma p3582 : M 5 5 5 0 10 1 12 1 0 0 12 := I 10 0 0 p3581 (N 1 2 0 12 p1724)
lemma p3583 : M 5 5 9 3 13 2 9 1 0 0 8 := K 9 3 0 p3576 p3582
lemma p3584 : Aug 5 5 7 1 3 15 10 := Y 15 1 0 (U p3383) (U p2281)
lemma p3585 : Aug 5 5 9 2 3 19 9 := Z 9 1 1 (V (U p434)) p3584
lemma p3586 : M 5 10 9 5 32 0 18 1 0 0 8 := J 0 3 2 p3583 (N 1 0 5 8 (U p3585))
lemma p3587 : Aug 1 6 9 0 6 8 0 := matrix_leaf (by decide)
lemma p3588 : Aug 1 6 9 0 30 4 0 := matrix_leaf (by decide)
lemma p3589 : Aug 6 9 9 6 23 0 24 := Z 24 0 6 (V (U p3588)) (V p1675)
lemma p3590 : Aug 6 9 10 6 31 24 0 := Z 0 0 6 (V (U p3587)) (V p3589)
lemma p3591 : M 11 10 9 11 26 0 42 1 0 0 8 := I 26 5 6 p3586 (N 1 5 0 8 (V p3590))
lemma p3592 : M 11 10 17 19 49 0 34 1 0 0 0 := K 34 8 11 p3574 p3591
lemma p3593 : M 2 1 2 0 1 0 0 1 11 1 1 := Q (by decide)
lemma p3594 : M 2 2 2 0 1 0 2 1 11 0 1 := J 0 0 0 (N 1 11 0 1 (U p50)) p3593
lemma p3595 : M 2 2 3 0 1 0 2 1 11 0 0 := K 2 0 0 p594 p3594
lemma p3596 : M 2 5 3 0 7 0 4 1 11 0 0 := J 0 0 0 p3595 (N 1 11 2 0 p526)
lemma p3597 : M 1 2 3 0 2 1 0 1 13 0 0 := P (by decide)
lemma p3598 : M 2 2 1 0 1 0 0 1 14 0 0 := R (by decide)
lemma p3599 : M 1 2 2 0 1 1 0 1 14 0 1 := P (by decide)
lemma p3600 : M 1 2 2 0 1 1 0 1 15 0 1 := P (by decide)
lemma p3601 : M 2 2 2 0 1 2 0 1 14 0 1 := I 1 0 0 p3599 p3600
lemma p3602 : M 2 2 3 0 2 2 0 1 14 0 0 := K 0 0 0 p3598 p3601
lemma p3603 : M 3 2 3 0 2 3 0 1 13 0 0 := I 2 0 0 p3597 p3602
lemma p3604 : M 3 5 3 3 4 0 0 1 13 0 0 := J 0 0 3 p3603 (N 1 13 2 0 (U (V p63)))
lemma p3605 : M 5 5 3 3 4 0 4 1 11 0 0 := I 4 0 3 p3596 p3604
lemma p3606 : Aug 4 5 5 0 15 3 5 := X 15 0 0 p1819 p2829
lemma p3607 : M 5 5 8 3 19 3 4 1 11 0 0 := K 4 3 0 p3605 (N 1 11 0 3 (U (V p3516)))
lemma p3608 : Aug 1 5 5 1 16 0 0 := matrix_leaf (by decide)
lemma p3609 : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U p288)) (V p293)
lemma p3610 : Aug 3 5 5 0 5 3 9 := Z 9 0 0 (V (U p394)) (V p3609)
lemma p3611 : Aug 4 5 5 0 5 3 13 := X 5 0 0 p1000 p3610
lemma p3612 : Aug 5 5 5 0 3 5 17 := Y 5 0 0 (U p1000) (U p3611)
lemma p3613 : Aug 5 5 6 1 3 5 16 := Z 16 1 0 (V (U p3608)) p3612
lemma p3614 : Aug 5 5 7 2 3 5 15 := Z 15 1 1 (V (U p3608)) p3613
lemma p3615 : Aug 5 5 8 3 3 5 14 := Z 14 1 2 (V (U p3608)) p3614
lemma p3616 : M 5 10 8 6 24 0 18 1 11 0 0 := J 0 3 3 p3607 (N 1 11 5 0 (U p3615))
lemma p3617 : M 3 2 1 0 0 0 3 1 16 0 0 := R (by decide)
lemma p3618 : M 3 2 1 0 0 0 3 1 16 0 1 := R (by decide)
lemma p3619 : M 3 2 2 0 0 0 3 1 16 0 0 := K 3 0 0 p3617 p3618
lemma p3620 : M 3 2 4 2 0 0 1 1 16 0 0 := K 1 0 2 p3619 (N 1 16 0 2 (U (V p61)))
lemma p3621 : M 3 5 4 2 2 0 7 1 16 0 0 := J 0 2 0 p3620 (N 1 16 2 0 p395)
lemma p3622 : M 1 2 4 0 2 2 0 1 19 0 0 := P (by decide)
lemma p3623 : M 2 2 1 0 0 0 2 1 20 0 0 := R (by decide)
lemma p3624 : M 2 2 1 0 0 0 2 1 20 0 1 := R (by decide)
lemma p3625 : M 2 2 2 0 0 0 2 1 20 0 0 := K 2 0 0 p3623 p3624
lemma p3626 : M 2 2 4 0 2 0 2 1 20 0 0 := K 2 0 0 p3625 (N 1 20 0 2 (U p51))
lemma p3627 : M 3 2 4 0 2 2 2 1 19 0 0 := I 2 0 0 p3622 p3626
lemma p3628 : M 3 5 4 0 4 2 8 1 19 0 0 := J 2 0 0 p3627 (N 1 19 2 0 p395)
lemma p3629 : M 6 5 4 2 2 2 15 1 16 0 0 := I 2 2 0 p3621 p3628
lemma p3630 : Aug 4 5 6 2 15 2 4 := Z 4 1 1 (V (U p192)) (V (U p2684))
lemma p3631 : M 6 5 8 4 6 4 13 1 16 0 0 := K 13 2 2 p3629 (N 1 16 0 4 (U (V (U p3630))))
lemma p3632 : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U p434)) (V (U p1501))
lemma p3633 : Aug 5 6 6 3 3 8 12 := Z 12 0 3 (V (U p131)) (V p3632)
lemma p3634 : Aug 5 6 8 4 4 16 7 := Z 7 1 3 (V (U p435)) (V p3633)
lemma p3635 : M 6 10 8 8 22 0 20 1 16 0 0 := J 0 4 4 p3631 (N 1 16 5 0 (U p3634))
lemma p3636 : M 11 10 8 14 16 0 38 1 11 0 0 := I 16 6 8 p3616 p3635
lemma p3637 : Aug 2 8 9 2 31 6 0 := Z 0 0 2 (V (U p1602)) (V p420)
lemma p3638 : Aug 2 9 9 2 36 0 6 := Z 6 0 2 (V (U p1054)) (V p3637)
lemma p3639 : Aug 1 7 8 0 7 7 0 := matrix_leaf (by decide)
lemma p3640 : Aug 7 8 9 7 26 21 0 := Z 0 0 7 (V (U p3639)) (V p760)
lemma p3641 : Aug 7 9 9 7 31 0 21 := Z 21 0 7 (V (U p2524)) (V p3640)
lemma p3642 : Aug 9 9 9 9 0 27 29 := Z 29 2 7 (V (U p3638)) (V (U p3641))
lemma p3643 : Aug 9 9 10 9 29 35 0 := Z 0 0 9 (V (U p2520)) (U (V (U p3642)))
lemma p3644 : Aug 9 10 11 13 39 0 25 := Z 25 4 9 (V (U p2070)) (V (U p3643))
lemma p3645 : M 11 10 17 27 41 0 25 1 11 0 0 := K 25 14 13 p3636 (N 1 11 0 8 (U (V (U p3644))))
lemma p3646 : M 22 10 17 46 22 0 59 1 0 0 0 := I 22 19 27 p3592 p3645
lemma p3647 : M 2 4 4 0 4 0 4 1 0 0 17 := J 0 0 0 p3001 (N 1 0 2 17 (U p1147))
lemma p3648 : M 4 4 4 0 4 2 8 1 0 0 17 := I 4 0 0 p3647 (N 1 2 0 17 p1718)
lemma p3649 : M 1 2 2 0 0 0 0 1 0 0 21 := P (by decide)
lemma p3650 : M 2 2 2 0 0 0 2 1 0 0 21 := I 0 0 0 p3649 (N 1 1 0 21 p50)
lemma p3651 : M 1 2 2 0 0 0 0 1 0 0 23 := P (by decide)
lemma p3652 : M 2 2 2 0 0 0 2 1 0 0 23 := I 0 0 0 p3651 (N 1 1 0 23 p50)
lemma p3653 : M 2 2 4 0 0 0 2 1 0 0 21 := K 2 0 0 p3650 p3652
lemma p3654 : M 2 4 4 0 4 0 4 1 0 0 21 := J 0 0 0 p3653 (N 1 0 2 21 (U p1147))
lemma p3655 : M 4 4 4 2 2 1 6 1 0 0 21 := I 2 0 2 p3654 (N 1 2 0 21 p110)
lemma p3656 : M 4 4 8 2 6 3 6 1 0 0 17 := K 6 0 2 p3648 p3655
lemma p3657 : Aug 4 6 8 3 17 2 8 := Z 8 1 2 (V (U p792)) p796
lemma p3658 : M 4 10 8 5 23 0 14 1 0 0 17 := J 0 2 3 p3656 (N 1 0 4 17 p3657)
lemma p3659 : Aug 2 6 6 1 21 1 2 := Z 2 0 1 (V (U p329)) (V p2933)
lemma p3660 : Aug 2 6 8 2 24 2 1 := Z 1 1 1 (V (U p231)) p3659
lemma p3661 : Aug 2 4 6 0 9 6 1 := Z 1 0 0 (V (U p309)) (V p207)
lemma p3662 : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U p794)) (V (U p507))
lemma p3663 : Aug 4 6 6 1 19 1 8 := Z 8 0 1 (V (U p3661)) (V (U p3662))
lemma p3664 : Aug 6 6 6 3 1 10 17 := Z 17 2 1 (V (U p2911)) (V (U p3663))
lemma p3665 : Aug 6 6 8 4 14 22 0 := Z 0 1 3 (V (U p1585)) (V (U p3664))
lemma p3666 : Aug 6 8 8 6 16 1 20 := Z 20 2 4 (V (U p3660)) (V p3665)
lemma p3667 : Aug 6 8 10 7 21 25 0 := Z 0 1 6 (V (U p2931)) (V p3666)
lemma p3668 : M 10 10 8 12 16 0 39 1 0 0 17 := I 16 5 7 p3658 (N 1 4 0 17 (V p3667))
lemma p3669 : M 2 4 1 1 0 0 1 1 0 0 25 := R (by decide)
lemma p3670 : M 2 2 2 0 0 0 2 1 0 0 26 := I 0 0 0 p2016 (N 1 1 0 26 p50)
lemma p3671 : M 1 2 2 0 0 0 0 1 0 0 28 := P (by decide)
lemma p3672 : M 2 2 2 0 0 0 2 1 0 0 28 := I 0 0 0 p3671 (N 1 1 0 28 p50)
lemma p3673 : M 2 2 4 0 0 0 2 1 0 0 26 := K 2 0 0 p3670 p3672
lemma p3674 : M 2 4 4 0 8 0 2 1 0 0 26 := J 0 0 0 p3673 (N 1 0 2 26 (U p551))
lemma p3675 : M 2 4 5 1 8 0 1 1 0 0 25 := K 1 1 0 p3669 p3674
lemma p3676 : M 1 2 2 0 0 0 0 1 0 0 30 := P (by decide)
lemma p3677 : M 2 2 2 0 0 2 0 1 0 0 30 := I 0 0 0 p3676 (N 1 1 0 30 (V p50))
lemma p3678 : M 2 4 2 0 0 2 2 1 0 0 30 := J 2 0 0 p3677 (N 1 0 2 30 p51)
lemma p3679 : M 2 2 1 0 0 0 2 1 0 0 32 := R (by decide)
lemma p3680 : M 1 2 2 0 0 0 0 1 0 0 33 := P (by decide)
lemma p3681 : M 2 2 2 0 0 0 2 1 0 0 33 := I 0 0 0 p3680 (N 1 1 0 33 p50)
lemma p3682 : M 2 2 3 0 0 0 2 1 0 0 32 := K 2 0 0 p3679 p3681
lemma p3683 : M 2 4 3 0 6 0 2 1 0 0 32 := J 0 0 0 p3682 (N 1 0 2 32 (U p550))
lemma p3684 : M 2 4 5 0 6 2 2 1 0 0 30 := K 2 0 0 p3678 p3683
lemma p3685 : M 2 4 10 1 14 2 1 1 0 0 25 := K 1 1 0 p3675 p3684
lemma p3686 : Aug 2 6 8 2 19 1 3 := Z 3 1 1 (V p229) p459
lemma p3687 : Aug 2 6 10 2 26 1 3 := Z 3 0 2 (V (U p238)) p3686
lemma p3688 : M 2 10 10 3 40 0 4 1 0 0 25 := J 0 1 2 p3685 (N 1 0 4 25 p3687)
lemma p3689 : Aug 2 8 10 0 44 9 0 := Z 0 0 0 (V (U p2056)) p2522
lemma p3690 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U p185)) p506
lemma p3691 : Aug 2 5 6 0 17 4 1 := Z 1 0 0 (V (U p310)) (V p3690)
lemma p3692 : Aug 2 6 6 0 21 1 4 := Z 4 0 0 (V (U p28)) (V p3691)
lemma p3693 : Aug 2 6 7 0 25 1 4 := Z 4 0 0 (V (U p28)) p3692
lemma p3694 : Aug 2 7 8 0 31 6 1 := Z 1 0 0 (V (U p1567)) (V p3693)
lemma p3695 : Aug 2 8 8 0 36 1 6 := Z 6 0 0 (V (U p216)) (V p3694)
lemma p3696 : Aug 2 6 8 0 27 7 0 := Z 0 0 0 (V (U p327)) p745
lemma p3697 : Aug 2 8 8 0 36 0 7 := Z 7 0 0 (V (U p308)) (V p3696)
lemma p3698 : Aug 4 8 8 0 36 1 13 := X 36 0 0 p3697 p3695
lemma p3699 : Aug 6 8 8 0 36 1 20 := X 36 0 0 p3697 p3698
lemma p3700 : Aug 8 8 8 0 2 26 36 := Z 36 0 0 (V (U p3695)) (V (U p3699))
lemma p3701 : Aug 8 8 10 2 32 42 0 := Z 0 2 0 (V (U p1978)) (V (U p3700))
lemma p3702 : Aug 8 10 10 2 41 0 42 := Z 42 0 2 (V (U p3689)) (V p3701)
lemma p3703 : M 10 10 10 5 38 0 46 1 0 0 25 := I 38 3 2 p3688 (N 1 2 0 25 p3702)
lemma p3704 : M 10 10 18 17 54 0 34 1 0 0 17 := K 34 12 5 p3668 p3703
lemma p3705 : Aug 2 10 12 6 48 0 1 := Z 1 1 5 (V (U p1074)) p3046
lemma p3706 : Aug 2 6 8 1 19 6 1 := Z 1 0 1 (V (U p429)) p1278
lemma p3707 : Aug 2 8 8 2 24 1 5 := Z 5 1 1 (V p230) (V p3706)
lemma p3708 : Aug 2 8 10 3 29 6 0 := Z 0 1 2 (V (U p1952)) (V p3707)
lemma p3709 : Aug 2 10 10 4 35 0 5 := Z 5 1 3 (V p1074) (V p3708)
lemma p3710 : Aug 10 10 10 20 0 19 25 := Z 25 5 15 (V (U p3046)) (V (U p2053))
lemma p3711 : Aug 10 10 12 24 0 30 15 := Z 15 4 20 (V (U p3709)) (V p3710)
lemma p3712 : Aug 10 12 12 27 0 21 27 := Z 27 3 24 (V (U p1608)) (V p3711)
lemma p3713 : Aug 10 12 14 33 0 22 21 := Z 21 6 27 (V (U p3705)) p3712
lemma p3714 : Aug 10 12 16 36 0 28 18 := Z 18 3 33 (V (U p1608)) p3713
lemma p3715 : Aug 10 12 18 42 0 29 12 := Z 12 6 36 (V (U p3705)) p3714
lemma p3716 : M 22 10 18 59 12 0 46 1 0 0 17 := I 12 17 42 p3704 (N 1 10 0 17 (U p3715))
lemma p3717 : M 22 10 35 105 34 0 0 1 0 0 0 := K 0 46 59 p3646 p3716
lemma p3718 : M 1 3 4 0 4 0 1 0 0 0 0 := P (by decide)
lemma p3719 : M 2 1 2 0 0 2 0 0 1 0 0 := Q (by decide)
lemma p3720 : M 2 1 2 0 0 2 0 0 1 1 0 := Q (by decide)
lemma p3721 : M 2 2 2 0 1 2 0 0 1 1 0 := J 2 0 0 p3720 (N 0 1 2 0 (U (V p1)))
lemma p3722 : M 2 3 2 0 1 2 0 0 1 0 0 := J 2 0 0 p3719 p3721
lemma p3723 : M 2 3 4 0 4 4 0 0 1 0 0 := K 0 0 0 p3722 (N 0 1 0 2 (V (U p514)))
lemma p3724 : M 3 3 4 0 4 4 1 0 0 0 0 := I 4 0 0 p3718 p3723
lemma p3725 : M 3 5 4 2 6 2 1 0 0 0 0 := J 2 0 2 p3724 (N 0 0 3 0 (U p5))
lemma p3726 : M 2 2 1 0 0 0 2 0 3 0 0 := R (by decide)
lemma p3727 : M 2 2 1 0 0 0 2 0 3 0 1 := R (by decide)
lemma p3728 : M 2 2 2 0 0 0 2 0 3 0 0 := K 2 0 0 p3726 p3727
lemma p3729 : M 2 2 4 0 2 0 2 0 3 0 0 := K 2 0 0 p3728 (N 0 3 0 2 (U p51))
lemma p3730 : M 2 2 1 0 0 0 2 0 5 0 0 := R (by decide)
lemma p3731 : M 2 2 1 0 0 0 2 0 5 0 1 := R (by decide)
lemma p3732 : M 2 2 2 0 0 0 2 0 5 0 0 := K 2 0 0 p3730 p3731
lemma p3733 : M 2 2 4 0 2 0 2 0 5 0 0 := K 2 0 0 p3732 (N 0 5 0 2 (U p51))
lemma p3734 : M 4 2 4 0 2 0 4 0 3 0 0 := I 2 0 0 p3729 p3733
lemma p3735 : M 4 5 4 0 8 0 10 0 3 0 0 := J 0 0 0 p3734 (N 0 3 2 0 (U p1470))
lemma p3736 : M 7 5 4 2 6 2 11 0 0 0 0 := I 6 2 0 p3725 p3735
lemma p3737 : Aug 4 5 7 2 11 1 9 := Z 9 2 0 (V (U p1542)) p1507
lemma p3738 : M 7 5 8 4 15 3 9 0 0 0 0 := K 9 2 2 p3736 (N 0 0 0 4 (U (V (U p3737))))
lemma p3739 : Aug 2 5 5 0 8 2 5 := Z 5 0 0 (V (U p1179)) (V p289)
lemma p3740 : Aug 2 5 6 0 8 3 5 := Z 5 0 0 (V (U p430)) p3739
lemma p3741 : Aug 2 5 5 1 15 0 2 := Z 2 0 1 (V (U p328)) (V p1420)
lemma p3742 : Aug 4 5 5 2 14 1 3 := X 14 1 1 p3741 p1197
lemma p3743 : Aug 5 5 6 3 1 5 13 := Z 13 1 2 (V (U p3741)) (V (U p3742))
lemma p3744 : Aug 5 6 7 3 4 18 5 := Z 5 0 3 (V (U p3740)) (V p3743)
lemma p3745 : Aug 5 7 7 3 4 7 18 := Z 18 0 3 (V (U p1826)) (V p3744)
lemma p3746 : Aug 5 7 8 3 4 9 18 := Z 18 0 3 (V (U p1826)) p3745
lemma p3747 : M 7 10 8 7 24 0 27 0 0 0 0 := J 0 4 3 p3738 (N 0 0 5 0 (U p3746))
lemma p3748 : Aug 1 7 9 0 9 0 6 := matrix_leaf (by decide)
lemma p3749 : Aug 2 7 7 2 7 3 5 := Z 5 0 2 (V (U p1973)) (V p973)
lemma p3750 : Aug 2 7 8 2 7 4 5 := Z 5 0 2 (V (U p1973)) p3749
lemma p3751 : Aug 1 5 6 0 5 5 0 := matrix_leaf (by decide)
lemma p3752 : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U p554) (U p960)
lemma p3753 : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U p554)) (V p3752)
lemma p3754 : Aug 4 5 6 1 15 7 2 := Z 2 1 0 (V (U p667)) (V (U p3753))
lemma p3755 : Aug 5 6 6 3 9 2 13 := Z 13 2 1 (V (U p1205)) (V (U p3754))
lemma p3756 : Aug 5 6 7 3 14 13 2 := Z 2 0 3 (V (U p3751)) (V p3755)
lemma p3757 : Aug 6 7 7 7 14 2 10 := Z 10 4 3 (V (U p1106)) (V (U p3756))
lemma p3758 : Aug 7 7 7 7 2 14 14 := Z 14 0 7 (V (U p2393)) (V (U p3757))
lemma p3759 : Aug 7 7 8 7 2 18 14 := Z 14 0 7 (V (U p2393)) p3758
lemma p3760 : Aug 7 8 9 9 22 19 0 := Z 0 2 7 (V (U p3750)) (V (U p3759))
lemma p3761 : Aug 7 9 9 9 27 0 19 := Z 19 0 9 (V (U p2524)) (V p3760)
lemma p3762 : M 7 10 17 16 51 0 18 0 0 0 0 := K 18 7 9 p3747 (N 0 0 0 8 (V p3522))
lemma p3763 : Aug 1 2 7 0 2 6 0 := matrix_leaf (by decide)
lemma p3764 : Aug 2 7 9 2 26 6 0 := Z 0 0 2 (V (U p3763)) p419
lemma p3765 : Aug 2 7 10 2 32 6 0 := Z 0 0 2 (V (U p3763)) p3764
lemma p3766 : Aug 7 10 10 10 30 0 24 := Z 24 2 8 (V (U p3765)) (V p3513)
lemma p3767 : Aug 7 10 12 12 36 0 22 := Z 22 2 10 (V (U p3765)) p3766
lemma p3768 : Aug 7 10 14 14 42 0 20 := Z 20 2 12 (V (U p3765)) p3767
lemma p3769 : Aug 7 10 16 16 48 0 18 := Z 18 2 14 (V (U p3765)) p3768
lemma p3770 : Aug 7 10 18 18 54 0 16 := Z 16 2 16 (V (U p3765)) p3769
lemma p3771 : M 7 10 35 34 105 0 0 0 0 0 0 := K 0 16 18 p3762 (N 0 0 0 17 p3770)
lemma p3772 : Aug 10 29 35 141 0 0 0 := (U (combine (by decide) p3717 p3771))
lemma p3773 : Aug 4 5 5 3 11 0 4 := Z 4 2 1 (V (U p809)) (V (U p1223))
lemma p3774 : Aug 2 5 5 0 5 3 5 := Z 5 0 0 (V p237) (V p2823)
lemma p3775 : Aug 5 5 5 0 5 6 14 := X 5 0 0 p3774 p3610
lemma p3776 : Aug 5 5 9 3 5 10 11 := Z 11 3 0 (V (U p3773)) p3775
lemma p3777 : Aug 2 5 6 0 6 0 8 := Z 8 0 0 (V p2828) (V p2828)
lemma p3778 : Aug 3 4 5 4 1 3 1 := Z 1 2 2 (V (U p22)) (V p1220)
lemma p3779 : Aug 3 5 6 5 1 3 2 := Z 2 1 4 (V (U p712)) (V p3778)
lemma p3780 : Aug 5 5 6 5 1 3 10 := X 1 0 5 p3777 p3779
lemma p3781 : Aug 5 5 9 5 3 7 10 := Z 10 0 5 (V (U p3385)) (U p3780)
lemma p3782 : Aug 5 9 10 8 17 21 0 := Z 0 3 5 (V (U p3776)) (V (U p3781))
lemma p3783 : Aug 2 2 5 2 1 2 0 := Z 0 1 1 p3 p4
lemma p3784 : Aug 5 5 9 8 7 9 1 := Z 1 3 5 (V (U p1181)) p1446
lemma p3785 : Aug 5 5 9 9 1 8 3 := Z 3 4 5 (V (U p1208)) p1241
lemma p3786 : Aug 5 9 10 17 8 4 0 := Z 0 8 9 (V p3784) (V p3785)
lemma p3787 : Aug 9 10 10 25 25 0 0 := Z 0 8 17 (V (U p3782)) (V (U p3786))
lemma p3788 : Aug 10 10 18 50 0 0 0 := Z 0 25 25 (V (U p3787)) (V (U p3787))
lemma p3789 : Aug 5 5 9 5 5 5 10 := Z 10 0 5 (V (U p2827)) (U p3780)
lemma p3790 : Aug 5 5 5 5 3 4 5 := Z 5 0 5 (V (U p1943)) (U (V (U p103)))
lemma p3791 : Aug 5 5 9 5 5 14 5 := Z 5 0 5 (V (U p1884)) p3790
lemma p3792 : Aug 5 9 10 10 19 15 0 := Z 0 5 5 (V p3789) (V (U p3791))
lemma p3793 : Aug 4 5 10 5 20 7 0 := Z 0 2 3 (V p1224) p295
lemma p3794 : Aug 3 5 5 2 11 1 3 := Z 3 1 1 (V (U p2724)) (V (U p2612))
lemma p3795 : Aug 5 5 6 4 2 6 9 := Z 9 2 2 (V (U p3794)) (V (U p3794))
lemma p3796 : Aug 5 5 6 6 2 4 6 := Z 6 3 3 (V (U p580)) (V (U p580))
lemma p3797 : Aug 5 6 10 10 4 15 0 := Z 0 4 6 (V p3795) (V p3796)
lemma p3798 : Aug 5 10 10 15 11 0 10 := Z 10 5 10 (V (U p3793)) (V p3797)
lemma p3799 : Aug 5 10 19 25 30 0 0 := Z 0 10 15 (V p3792) p3798
lemma p3800 : Aug 2 3 4 0 0 0 6 := Z 6 0 0 (V p550) (V p550)
lemma p3801 : Aug 3 4 5 0 4 12 0 := Z 0 0 0 (V (U p3800)) (V (U p3422))
lemma p3802 : Aug 3 4 5 1 3 4 5 := Z 5 0 1 (V (U p711)) (V p673)
lemma p3803 : Aug 4 5 6 1 16 5 3 := Z 3 0 1 (V (U p3801)) (V (U p3802))
lemma p3804 : Aug 3 5 5 1 3 3 8 := Z 8 1 0 (V (U p1420)) (V p2086)
lemma p3805 : Aug 3 5 5 1 3 4 7 := Z 7 1 0 (V (U p2602)) (V p659)
lemma p3806 : Aug 5 5 6 2 7 15 2 := Z 2 1 1 (V (U p3804)) (V (U p3805))
lemma p3807 : Aug 5 6 9 3 12 5 14 := Z 14 1 2 (V (U p3803)) (V p3806)
lemma p3808 : Aug 3 5 5 6 3 0 0 := Z 0 3 3 (V (U p23)) (V p1040)
lemma p3809 : Aug 5 5 6 7 2 6 2 := Z 2 1 6 (V (U p3570)) (V (U p3808))
lemma p3810 : Aug 5 6 9 12 3 5 1 := Z 1 5 7 (V (U p2740)) (V p3809)
lemma p3811 : Aug 6 9 10 15 10 15 0 := Z 0 3 12 (V (U p3807)) (V (U p3810))
lemma p3812 : Aug 2 2 5 1 0 4 1 := Z 1 0 1 p51 p12
lemma p3813 : Aug 2 5 6 1 17 3 0 := Z 0 1 0 (V (U p3812)) (V p3690)
lemma p3814 : Aug 3 5 6 2 16 0 3 := Z 3 1 1 (V (U p2612)) (V (U p2612))
lemma p3815 : Aug 5 6 10 6 24 11 0 := Z 0 3 3 (V (U p2952)) (V (U p948))
lemma p3816 : Aug 5 6 10 9 21 4 0 := Z 0 2 7 (V (U p3806)) (V (U p3809))
lemma p3817 : Aug 6 10 10 15 15 0 15 := Z 15 6 9 (V (U p3815)) (V (U p3816))
lemma p3818 : Aug 6 10 19 30 25 0 0 := Z 0 15 15 (V p3811) p3817
lemma p3819 : Aug 10 11 19 55 0 0 0 := Y 0 25 30 (U p3799) (U p3818)

end FriedlandRectangles.Trees

namespace FriedlandRectangles

theorem seed_4_2_4 : CriticalTensor.Spans 4 4 6 8 := CriticalAugmented.zero_iff_spans.mp Trees.p7
theorem seed_4_2_5 : CriticalTensor.Spans 4 5 7 10 := CriticalAugmented.zero_iff_spans.mp Trees.p27
theorem seed_6_2_6 : CriticalTensor.Spans 6 6 8 16 := CriticalAugmented.zero_iff_spans.mp Trees.p41
theorem seed_6_2_7 : CriticalTensor.Spans 6 7 9 19 := CriticalAugmented.zero_iff_spans.mp Trees.p106
theorem seed_6_4_6 : CriticalTensor.Spans 6 6 10 18 := CriticalAugmented.zero_iff_spans.mp Trees.p118
theorem seed_6_4_7 : CriticalTensor.Spans 6 7 11 21 := CriticalAugmented.zero_iff_spans.mp Trees.p140
theorem seed_8_2_8 : CriticalTensor.Spans 8 8 10 27 := CriticalAugmented.zero_iff_spans.mp Trees.p177
theorem seed_8_2_9 : CriticalTensor.Spans 8 9 11 31 := CriticalAugmented.zero_iff_spans.mp Trees.p215
theorem seed_8_2_12 : CriticalTensor.Spans 8 12 14 42 := CriticalAugmented.zero_iff_spans.mp Trees.p254
theorem seed_8_2_13 : CriticalTensor.Spans 8 13 15 46 := CriticalAugmented.zero_iff_spans.mp Trees.p306
theorem seed_8_2_28 : CriticalTensor.Spans 8 28 30 105 := CriticalAugmented.zero_iff_spans.mp Trees.p478
theorem seed_8_2_29 : CriticalTensor.Spans 8 29 31 109 := CriticalAugmented.zero_iff_spans.mp Trees.p805
theorem seed_8_4_8 : CriticalTensor.Spans 8 8 12 30 := CriticalAugmented.zero_iff_spans.mp Trees.p834
theorem seed_8_4_9 : CriticalTensor.Spans 8 9 13 34 := CriticalAugmented.zero_iff_spans.mp Trees.p867
theorem seed_8_4_15 : CriticalTensor.Spans 8 15 19 57 := CriticalAugmented.zero_iff_spans.mp Trees.p896
theorem seed_8_4_16 : CriticalTensor.Spans 8 16 20 61 := CriticalAugmented.zero_iff_spans.mp Trees.p1014
theorem seed_8_6_8 : CriticalTensor.Spans 8 8 14 32 := CriticalAugmented.zero_iff_spans.mp Trees.p1023
theorem seed_8_6_9 : CriticalTensor.Spans 8 9 15 36 := CriticalAugmented.zero_iff_spans.mp Trees.p1034
theorem seed_10_2_10 : CriticalTensor.Spans 10 10 12 40 := CriticalAugmented.zero_iff_spans.mp Trees.p1072
theorem seed_10_2_11 : CriticalTensor.Spans 10 11 13 45 := CriticalAugmented.zero_iff_spans.mp Trees.p1121
theorem seed_10_2_14 : CriticalTensor.Spans 10 14 16 59 := CriticalAugmented.zero_iff_spans.mp Trees.p1247
theorem seed_10_2_15 : CriticalTensor.Spans 10 15 17 64 := CriticalAugmented.zero_iff_spans.mp Trees.p1315
theorem seed_10_2_20 : CriticalTensor.Spans 10 20 22 88 := CriticalAugmented.zero_iff_spans.mp Trees.p1365
theorem seed_10_2_21 : CriticalTensor.Spans 10 21 23 93 := CriticalAugmented.zero_iff_spans.mp Trees.p1465
theorem seed_10_2_33 : CriticalTensor.Spans 10 33 35 152 := CriticalAugmented.zero_iff_spans.mp Trees.p1560
theorem seed_10_2_34 : CriticalTensor.Spans 10 34 36 157 := CriticalAugmented.zero_iff_spans.mp Trees.p1697
theorem seed_10_2_70 : CriticalTensor.Spans 10 70 72 336 := CriticalAugmented.zero_iff_spans.mp Trees.p1756
theorem seed_10_2_71 : CriticalTensor.Spans 10 71 73 341 := CriticalAugmented.zero_iff_spans.mp Trees.p2710
theorem seed_10_4_10 : CriticalTensor.Spans 10 10 14 44 := CriticalAugmented.zero_iff_spans.mp Trees.p2723
theorem seed_10_4_11 : CriticalTensor.Spans 10 11 15 49 := CriticalAugmented.zero_iff_spans.mp Trees.p2761
theorem seed_10_4_14 : CriticalTensor.Spans 10 14 18 63 := CriticalAugmented.zero_iff_spans.mp Trees.p2790
theorem seed_10_4_15 : CriticalTensor.Spans 10 15 19 68 := CriticalAugmented.zero_iff_spans.mp Trees.p2849
theorem seed_10_4_24 : CriticalTensor.Spans 10 24 28 112 := CriticalAugmented.zero_iff_spans.mp Trees.p2860
theorem seed_10_4_25 : CriticalTensor.Spans 10 25 29 117 := CriticalAugmented.zero_iff_spans.mp Trees.p3108
theorem seed_10_4_54 : CriticalTensor.Spans 10 54 58 261 := CriticalAugmented.zero_iff_spans.mp Trees.p3376
theorem seed_10_4_55 : CriticalTensor.Spans 10 55 59 266 := CriticalAugmented.zero_iff_spans.mp Trees.p3467
theorem seed_10_6_10 : CriticalTensor.Spans 10 10 16 48 := CriticalAugmented.zero_iff_spans.mp Trees.p3471
theorem seed_10_6_11 : CriticalTensor.Spans 10 11 17 52 := CriticalAugmented.zero_iff_spans.mp Trees.p3490
theorem seed_10_6_12 : CriticalTensor.Spans 10 12 18 57 := CriticalAugmented.zero_iff_spans.mp Trees.p3510
theorem seed_10_6_28 : CriticalTensor.Spans 10 28 34 136 := CriticalAugmented.zero_iff_spans.mp Trees.p3526
theorem seed_10_6_29 : CriticalTensor.Spans 10 29 35 141 := CriticalAugmented.zero_iff_spans.mp Trees.p3772
theorem seed_10_8_10 : CriticalTensor.Spans 10 10 18 50 := CriticalAugmented.zero_iff_spans.mp Trees.p3788
theorem seed_10_8_11 : CriticalTensor.Spans 10 11 19 55 := CriticalAugmented.zero_iff_spans.mp Trees.p3819

end FriedlandRectangles

namespace FriedlandRectangles

private structure Entry where
  a : ℕ
  gap : ℕ
  b : ℕ
  r : ℕ
  span : CriticalTensor.Spans a b (b+gap) r

private def entries : List Entry := [
  ⟨4,2,4,8,seed_4_2_4⟩,
  ⟨4,2,5,10,seed_4_2_5⟩,
  ⟨6,2,6,16,seed_6_2_6⟩,
  ⟨6,2,7,19,seed_6_2_7⟩,
  ⟨6,4,6,18,seed_6_4_6⟩,
  ⟨6,4,7,21,seed_6_4_7⟩,
  ⟨8,2,8,27,seed_8_2_8⟩,
  ⟨8,2,9,31,seed_8_2_9⟩,
  ⟨8,2,12,42,seed_8_2_12⟩,
  ⟨8,2,13,46,seed_8_2_13⟩,
  ⟨8,2,28,105,seed_8_2_28⟩,
  ⟨8,2,29,109,seed_8_2_29⟩,
  ⟨8,4,8,30,seed_8_4_8⟩,
  ⟨8,4,9,34,seed_8_4_9⟩,
  ⟨8,4,15,57,seed_8_4_15⟩,
  ⟨8,4,16,61,seed_8_4_16⟩,
  ⟨8,6,8,32,seed_8_6_8⟩,
  ⟨8,6,9,36,seed_8_6_9⟩,
  ⟨10,2,10,40,seed_10_2_10⟩,
  ⟨10,2,11,45,seed_10_2_11⟩,
  ⟨10,2,14,59,seed_10_2_14⟩,
  ⟨10,2,15,64,seed_10_2_15⟩,
  ⟨10,2,20,88,seed_10_2_20⟩,
  ⟨10,2,21,93,seed_10_2_21⟩,
  ⟨10,2,33,152,seed_10_2_33⟩,
  ⟨10,2,34,157,seed_10_2_34⟩,
  ⟨10,2,70,336,seed_10_2_70⟩,
  ⟨10,2,71,341,seed_10_2_71⟩,
  ⟨10,4,10,44,seed_10_4_10⟩,
  ⟨10,4,11,49,seed_10_4_11⟩,
  ⟨10,4,14,63,seed_10_4_14⟩,
  ⟨10,4,15,68,seed_10_4_15⟩,
  ⟨10,4,24,112,seed_10_4_24⟩,
  ⟨10,4,25,117,seed_10_4_25⟩,
  ⟨10,4,54,261,seed_10_4_54⟩,
  ⟨10,4,55,266,seed_10_4_55⟩,
  ⟨10,6,10,48,seed_10_6_10⟩,
  ⟨10,6,11,52,seed_10_6_11⟩,
  ⟨10,6,12,57,seed_10_6_12⟩,
  ⟨10,6,28,136,seed_10_6_28⟩,
  ⟨10,6,29,141,seed_10_6_29⟩,
  ⟨10,8,10,50,seed_10_8_10⟩,
  ⟨10,8,11,55,seed_10_8_11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem listed : (entries.map fun e => (e.a,e.gap,e.b,e.r)) =
    CriticalTensor.RectTail.formalCases := by rfl

theorem spans_all (a gap b r : ℕ)
    (h : (a,gap,b,r) ∈ CriticalTensor.RectTail.formalCases) : CriticalTensor.Spans a b (b+gap) r := by
  rw [← listed] at h
  obtain ⟨⟨a',g',b',r',s⟩,_,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact s

end FriedlandRectangles

/- # Positive even gaps through first dimension ten -/

namespace FriedlandRectangles

open CriticalTensor CriticalTensor.RectTail

theorem positive (a b gap : ℕ) (ha : 4 ≤ a) (hi : a ≤ 10) (ea : Even a)
    (pos : 2 ≤ gap) (eg : Even gap) (le : gap ≤ a-2) (hb : a ≤ b) :
    Spans a b (b+gap) (a*b*(b+gap) ⌈/⌉ (a+b+(b+gap)-2)) := by
  obtain ⟨d,t,hd,bound,first,eq,rk⟩ := origin ha ea eg le b hb
  change Spans a b (b+gap) (rank a b gap)
  rw [rk,eq]
  exact even_grow ha ea eg le hd
    (spans_all _ _ _ _ (formal_mem ha hi ea pos eg le hd bound first)) t

theorem positive_of_sub {a b c : ℕ} (ha : 4 ≤ a) (hi : a ≤ 10) (ab : a ≤ b)
    (ea : Even a) (pos : 2 ≤ c-b) (eg : Even (c-b)) (le : c-b ≤ a-2) :
    Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  simpa only [Nat.add_sub_of_le (by omega : b≤c)] using positive a b (c-b) ha hi ea pos eg le ab

end FriedlandRectangles

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R2.H3 := by
  rintro a b c ha ab ⟨hi,ea,gt,eg,gap⟩
  have pos : 2 ≤ c-b := by
    obtain ⟨k,hk⟩ := eg
    omega
  exact FriedlandRectangles.positive_of_sub ha hi ab ea pos eg gap
