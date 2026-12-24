import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1

/- Growth for the square step of Friedland’s critical tensor rank problem.
The common specialization and crossed-block construction adapt Matt
Dorman’s previous five- and six-slice proofs. The even construction
interpolates paired strips at distinct slopes. The odd construction
uses a cubic control for four slices, followed by a width-two extension.
The bound needed for each border follows from the dimension count.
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

/- # Width-two growth from the dimension count for every even first factor -/

namespace CriticalTensor

theorem even_expected {k d : ℕ} (hk : 2 ≤ k) (hd : 2*k ≤ d) :
    Border (2*k) d 2 (SquareTail.rank (2*k) d) (2*k) := by
  apply even_border hk (by omega)
  let den := 2*k+d+d-2
  have pos : 0 < den := by dsimp [den]; omega
  have cap := (ceilDiv_le_iff_le_mul pos).mp
    (le_refl ((2*k)*d*d ⌈/⌉ den))
  apply Nat.le_of_mul_le_mul_left _ pos
  refine le_trans ?_ cap
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, d=s+j := ⟨d-j,by omega⟩
  dsimp only [den]
  rw [show 2*(j+1)+(s+j)+(s+j)-2 = 4*j+2*s by omega, show s+j+1-(j+1)=s by omega]
  nlinarith only [show 0 ≤ 2*(j+1)*j^2 by positivity]

/-- For even first factors, any one full tangent propagates to every width
of that parity up to the next change in the rank increment. -/
theorem even_grow {k d : ℕ} (hk : 2 ≤ k) (hd : 2*k ≤ d)
    (base : Spans (2*k) d d (SquareTail.rank (2*k) d)) (t : ℕ) :
    Spans (2*k) (d+2*t) (d+2*t) (SquareTail.rank (2*k) d + 2*k*t) :=
  grow (2*k) d 2 _ (2*k) t base (even_expected hk hd) (cross_width_two _ (by omega))

end CriticalTensor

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

/- # The expected border count for odd first dimension

Starting from either parity of the base size, each pair of added
coordinates requires a further full group. A difference of squares
bounds the total cost by the dimension-count ceiling.
-/

namespace CriticalTensor

private theorem border_steps {a d b : ℕ} (ha : 2 ≤ a) (hb : Border a d 2 b a)
    (t : ℕ) : Border a (d+2*t) 2 (b+a*t) a := by
  induction t with
  | zero => simpa using hb
  | succ t ih =>
    simpa only [Nat.mul_succ,← Nat.add_assoc] using border_step ha ih

private theorem odd_room {a k d m t r : ℕ} (hk : 2 ≤ k) (ha : a = 2*k+1)
    (split : d = k+m+2*t) (count : a*d*d ≤ (a+d+d-2)*r) :
    a*(2*m+1) + 4*(a*t) ≤ 4*r := by
  let u := 2*m+1+4*t
  let v := 2*k-1
  let n := a+d+d-2
  have hn : 0 < n := by omega
  have first : 2*d = u+v := by omega
  have second : n = u+2*v := by omega
  have identity : u*n + v^2 = 4*d*d := by
    rw [show 4*d*d = (2*d)^2 by ring,first,second]
    ring
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = a*(u*n) := by dsimp [u]; ring
    _ ≤ a*(u*n+v^2) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = 4*(a*d*d) := by rw [identity]; ring
    _ ≤ 4*(n*r) := Nat.mul_le_mul_left _ count
    _ = 4*r*n := by ring

/-- The two initial borders suffice at every square size at least the
odd first dimension. -/
theorem odd_expected
    (initial : ∀ k m base : ℕ, 2 ≤ k → m ≤ 1 → (2*k+1)*(2*m+1) ≤ 4*base →
      Border (2*k+1) (k+m) 2 base (2*k+1))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 2*k+1 ≤ d) :
    Border (2*k+1) d 2 ((2*k+1)*d*d ⌈/⌉ ((2*k+1)+d+d-2)) (2*k+1) := by
  let a := 2*k+1
  let m := (d-k)%2
  let t := (d-k)/2
  let r := a*d*d ⌈/⌉ (a+d+d-2)
  have split : d = k+m+2*t := by omega
  have pos : 0 < a+d+d-2 := by omega
  have count : a*d*d ≤ (a+d+d-2)*r := (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have room := odd_room hk rfl split count
  have cost : (2*k+1)*t ≤ r := by omega
  have small := initial k m (r-(2*k+1)*t) hk (by omega) (by omega)
  have result := border_steps (by omega) small t
  rw [← split,Nat.sub_add_cancel cost] at result
  exact result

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

/- # Propagation for every square tensor with at least four slices -/

namespace CriticalTensor

theorem expected_border {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) :
    Border a d 2 (SquareTail.rank a d) a := by
  obtain ⟨k,eq|eq⟩ : ∃ k : ℕ, a=2*k ∨ a=2*k+1 := ⟨a/2, by omega⟩
  · subst a
    exact even_expected (by omega) hd
  · subst a
    exact odd_expected @odd_border (by omega) hd

theorem propagate {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (t : ℕ)
    (base : Spans a d d (SquareTail.rank a d)) :
    Spans a (d+2*t) (d+2*t) (SquareTail.rank a d+a*t) :=
  grow a d 2 _ a t base (expected_border ha hd) (cross_width_two _ (by omega))

theorem all_of_starts {a : ℕ} (ha : 4 ≤ a)
    (seeds : ∀ d, a ≤ d → d ≤ max a (SquareTail.threshold a)+1 → SquareTail.Starts a d →
      Spans a d d (SquareTail.rank a d))
    (m : ℕ) (hm : a ≤ m) : Spans a m m (SquareTail.rank a m) :=
  SquareTail.from_seeds (by omega) seeds (fun _ h _ _ => expected_border ha h) m hm

end CriticalTensor

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro a d t ha hd r first
  exact CriticalTensor.propagate (by omega) hd t first
