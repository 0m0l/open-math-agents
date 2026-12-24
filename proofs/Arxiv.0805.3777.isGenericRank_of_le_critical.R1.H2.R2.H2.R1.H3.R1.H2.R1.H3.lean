import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

/- Odd positive gaps in dimensions 5, 7, 9 and 11.
The finite arithmetic enumeration is checked separately from the proof
trees. Ordinary augmented splits follow Abo, Ottaviani and Peterson,
arXiv math/0607191, Theorem 3.5. A two-point coupling supplies the
extra equations when the two initial blocks are not both large enough. -/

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

/- # Rank recurrence for a matching odd gap

Put x=(a−2−gap)/2 and y=(a−2+gap)/2. For matching parity,
the numerator is (b+y)·a(b−x)+axy and the denominator is 2(b+y).
Once b+y reaches axy the correction contributes either zero or
one before division by two and rounding up.
-/

namespace CriticalTensor.RectTail

def oddThreshold (a gap : ℕ) : ℕ :=
  let x := (a-2-gap)/2
  let y := (a-2+gap)/2
  a*x*y-y

/-- Coordinates a, gap, middle width and predicted rank. -/
def oddCases : List (ℕ × ℕ × ℕ × ℕ) := [
  (5,1,5,11), (5,1,6,14), (5,1,8,18), (5,3,5,13),
  (5,3,6,15), (7,1,7,20), (7,1,8,23), (7,1,11,33),
  (7,1,18,57), (7,1,39,130), (7,3,7,23), (7,3,8,26),
  (7,3,11,36), (7,3,24,81), (7,5,7,25), (7,5,8,28),
  (9,1,9,32), (9,1,10,36), (9,1,11,40), (9,1,12,44),
  (9,1,15,57), (9,1,18,70), (9,1,23,92), (9,1,32,132),
  (9,1,51,217), (9,1,104,455), (9,3,9,35), (9,3,10,39),
  (9,3,13,52), (9,3,18,74), (9,3,25,105), (9,3,40,172),
  (9,3,85,374), (9,5,9,38), (9,5,10,43), (9,5,12,51),
  (9,5,21,91), (9,5,48,212), (9,7,9,41), (9,7,10,45),
  (11,1,11,46), (11,1,12,51), (11,1,13,56), (11,1,14,61),
  (11,1,15,66), (11,1,18,82), (11,1,21,98), (11,1,24,114),
  (11,1,27,130), (11,1,32,157), (11,1,39,195), (11,1,50,255),
  (11,1,69,359), (11,1,106,562), (11,1,215,1161), (11,3,11,50),
  (11,3,12,55), (11,3,15,71), (11,3,16,76), (11,3,19,92),
  (11,3,24,119), (11,3,27,135), (11,3,34,173), (11,3,45,233),
  (11,3,60,315), (11,3,93,496), (11,3,192,1040), (11,5,11,54),
  (11,5,12,60), (11,5,14,70), (11,5,15,75), (11,5,20,102),
  (11,5,25,129), (11,5,32,167), (11,5,45,238), (11,5,70,375),
  (11,5,147,798), (11,7,11,58), (11,7,12,63), (11,7,15,79),
  (11,7,22,117), (11,7,37,199), (11,7,80,435), (11,9,11,61),
  (11,9,12,66)
]

theorem odd_distinct_count : oddCases.Nodup ∧ oddCases.length = 85 := by decide +kernel

private theorem round {n d k r : ℕ} (pos : 0<d) (small : r≤d) (id : n=d*k+r) :
    n ⌈/⌉ (2*d) = (k + if r=0 then 1 else 2)/2 := by
  have criterion (q : ℕ) :
      n ⌈/⌉ (2*d) ≤ q ↔ (k + if r=0 then 1 else 2)/2 ≤ q := by
    rw [ceilDiv_le_iff_le_mul (by omega : 0<2*d),Nat.mul_right_comm 2 d q,
      Nat.mul_comm (2*q) d,id]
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
        have := Nat.lt_of_mul_lt_mul_left (show d*k<d*(2*q) by omega)
        omega
      · intro h
        have fit := Nat.mul_le_mul_left d (show k+1≤2*q by omega)
        rw [Nat.mul_succ] at fit
        omega
  exact le_antisymm ((criterion _).mpr le_rfl) ((criterion _).mp le_rfl)

/-- The same formula works in either matching parity, including x=0. -/
theorem matching_stable {a b gap : ℕ} (ha : 3 ≤ a) (par : a%2=gap%2)
    (le : gap ≤ a-2) (hb : a ≤ b) (high : oddThreshold a gap ≤ b) :
    let x := (a-2-gap)/2
    let y := (a-2+gap)/2
    rank a b gap = (a*(b-x) + if a*x*y=0 then 1 else 2)/2 := by
  intro x y
  have width : x+gap=y := by dsimp only [x,y];omega
  have base : x≤b := by dsimp only [x];omega
  have den : a+b+(b+gap)-2=2*(b+y) := by dsimp only [y];omega
  change a*x*y-y≤b at high
  unfold rank
  rw [den]
  apply round (by omega) (by omega)
  have sub := congrArg (fun z : ℕ => (b+y)*a*z) (Nat.sub_add_cancel base)
  have gapId := congrArg (fun z : ℕ => a*b*z) width
  nlinarith only [sub,gapId]

theorem matching_add_two {a b gap : ℕ} (ha : 3 ≤ a) (par : a%2=gap%2)
    (le : gap ≤ a-2) (hb : a ≤ b) (high : oddThreshold a gap ≤ b) :
    rank a (b+2) gap = rank a b gap + a := by
  rw [matching_stable ha par le (by omega : a ≤ b+2) (by omega),matching_stable ha par le hb high]
  have step : b+2-(a-2-gap)/2=b-(a-2-gap)/2+2 := by omega
  rw [step,Nat.mul_add]
  omega

/-- Every width is reached from a bounded seed of the same parity. -/
theorem matching_origin {a gap : ℕ} (ha : 3 ≤ a) (par : a%2=gap%2)
    (le : gap ≤ a-2) (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (oddThreshold a gap)+1 ∧ Starts a gap d ∧
      b=d+2*t ∧ rank a b gap=rank a d gap + a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a gap b
    · have bound : b ≤ max a (oddThreshold a gap)+1 := by
        by_contra! big
        rcases start with low|bad
        · omega
        · exact bad (by simpa only [Nat.sub_add_cancel (show 2 ≤ b by omega)]
            using matching_add_two ha par le (by omega : a ≤ b-2) (by omega))
      exact ⟨b,0,hb,bound,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

def oddSeedRow (a gap : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (max a (oddThreshold a gap)+2)).filter fun d => decide (a≤d ∧ Starts a gap d)).map
    fun d => (a,gap,d,rank a d gap)

def oddSeedBlock (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (a-1)).filter fun gap => decide (gap%2=1)).flatMap (oddSeedRow a)

def oddCensus : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 12).filter fun a => decide (5≤a ∧ a%2=1)).flatMap oddSeedBlock

theorem odd_enumeration : oddCensus = oddCases := by decide +kernel

theorem odd_mem_iff (a gap d r : ℕ) : (a,gap,d,r) ∈ oddCases ↔
    5≤a ∧ a≤11 ∧ Odd a ∧ Odd gap ∧ gap≤a-2 ∧
    a≤d ∧ d ≤ max a (oddThreshold a gap)+1 ∧ Starts a gap d ∧ r=rank a d gap := by
  rw [← odd_enumeration]
  simp only [oddCensus,oddSeedBlock,oddSeedRow,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,decide_eq_true_iff,Prod.mk.injEq,Nat.odd_iff]
  constructor
  · rintro ⟨u,⟨upper,lo,eu⟩,g,⟨gu,eg⟩,b,⟨bound,hb,first⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨lo,by omega,eu,eg,by omega,hb,by omega,first,rfl⟩
  rintro ⟨ha,hi,ea,eg,le,hd,high,first,rfl⟩
  exact ⟨a,⟨by omega,ha,ea⟩,gap,⟨by omega,eg⟩,d,⟨by omega,hd,first⟩,rfl,rfl,rfl,rfl⟩

end CriticalTensor.RectTail

/- Ordinary and coupled augmented splits for positive odd gaps through first dimension 7. -/

namespace FriedlandOddRectangles.Trees
open CriticalAugmented

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := split_first f g

theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := split_second f g

theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := split_third f g

/-- Adjacent transpositions. -/
theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b a c r y x z :=
  swap_first_second p

theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug a c b r x z y :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

theorem N {a b c r l m n : ℕ} (e x y z : ℕ) (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

theorem I {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem J {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem K {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    M a b (c+d) (r+s) (m+u) (n+v) k e x y z := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem P {b c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf h

theorem Q {a c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) h)

theorem R {a b r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) h))

theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

/-- Each line checks one split or one matrix leaf. A plain Aug node has
dimensions, point count and three partial counts. M adds a rectangular
mask restriction. I, J and K split the three axes of a restricted block. -/

lemma p1 : Aug 1 5 5 2 9 0 0 := matrix_leaf (by decide)
lemma p2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma p3 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma p4 : Aug 2 2 2 1 0 1 1 := Z 1 0 1 (V (U p2)) (V (U p3))
lemma p5 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U p2)) (U p4)
lemma p6 : Aug 2 2 4 1 1 2 1 := Z 1 0 1 (V (U p2)) p5
lemma p7 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma p8 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma p9 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma p10 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U p8)) (V p9)
lemma p11 : Aug 2 3 4 1 3 1 2 := Z 2 0 1 (V (U p7)) p10
lemma p12 : Aug 2 4 5 2 5 3 0 := Z 0 1 1 (V (U p6)) (V p11)
lemma p13 : Aug 2 3 4 2 3 0 1 := Z 1 1 1 (V (U p8)) p10
lemma p14 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma p15 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma p16 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma p17 : Aug 2 2 3 2 0 1 0 := Z 0 1 1 (V (U p3)) p4
lemma p18 : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U p16)) (V (U p17))
lemma p19 : Aug 3 3 3 3 0 0 2 := Z 2 1 2 (V (U p15)) (V (U p18))
lemma p20 : Aug 3 3 4 3 2 2 0 := Z 0 0 3 (V (U p14)) (U (V p19))
lemma p21 : Aug 3 4 5 5 2 1 0 := Z 0 2 3 (V (U p13)) (V p20)
lemma p22 : Aug 4 5 5 7 4 0 0 := Z 0 2 5 (V (U p12)) (V (U p21))
lemma p23 : Aug 5 5 5 9 0 0 2 := Z 2 2 7 (V (U p1)) (V (U p22))
lemma p24 : Aug 5 5 6 11 0 0 0 := Z 0 2 9 (V (U p1)) p23
lemma p25 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma p26 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U p2)) p4
lemma p27 : Aug 2 3 3 1 2 1 2 := Z 2 0 1 (V (U p25)) (V p26)
lemma p28 : Aug 1 3 3 1 3 0 1 := matrix_leaf (by decide)
lemma p29 : Aug 2 3 3 1 3 1 1 := Z 1 0 1 (V (U p16)) (V p5)
lemma p30 : Aug 3 3 3 2 1 2 2 := Z 2 1 1 (V (U p28)) (V (U p29))
lemma p31 : Aug 3 3 5 3 3 4 0 := Z 0 1 2 (V (U p27)) (V (U p30))
lemma p32 : Aug 3 5 6 6 8 0 0 := Z 0 3 3 (V (U p31)) (V (U p31))
lemma p33 : Aug 1 2 2 0 2 1 1 := matrix_leaf (by decide)
lemma p34 : Aug 2 2 2 1 1 1 1 := Z 1 0 1 (V (U p33)) (V (U p3))
lemma p35 : Aug 2 2 3 1 1 2 1 := Z 1 0 1 (V (U p2)) p34
lemma p36 : Aug 2 3 4 2 2 2 1 := Z 1 1 1 (V p35) (V p35)
lemma p37 : Aug 3 3 4 2 2 2 2 := Z 2 1 1 (V (U p29)) (V (U p29))
lemma p38 : Aug 3 4 5 4 4 3 0 := Z 0 2 2 (V (U p36)) (V p37)
lemma p39 : Aug 4 5 6 8 6 0 0 := Z 0 4 4 (V (U p38)) (V (U p38))
lemma p40 : Aug 5 6 7 14 0 0 0 := Z 0 6 8 (V (U p32)) (V (U p39))
lemma p41 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma p42 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma p43 : Aug 2 3 4 2 2 2 0 := Z 0 1 1 (V p5) (V p5)
lemma p44 : Aug 2 4 4 3 2 0 1 := Z 1 1 2 (V (U p42)) (V p43)
lemma p45 : Aug 2 4 5 4 2 0 0 := Z 0 1 3 (V (U p42)) p44
lemma p46 : Aug 2 5 5 4 5 0 0 := Z 0 0 4 (V (U p41)) (V p45)
lemma p47 : Aug 2 5 6 4 8 0 0 := Z 0 0 4 (V (U p41)) p46
lemma p48 : Aug 2 5 7 4 11 0 0 := Z 0 0 4 (V (U p41)) p47
lemma p49 : Aug 2 5 8 4 14 0 0 := Z 0 0 4 (V (U p41)) p48
lemma p50 : Aug 1 5 7 0 14 0 3 := matrix_leaf (by decide)
lemma p51 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma p52 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma p53 : Aug 3 5 5 5 5 0 1 := Z 1 0 5 (V (U p52)) (V p21)
lemma p54 : Aug 5 5 6 10 0 2 0 := Z 0 5 5 (V (U p53)) (V (U p53))
lemma p55 : Aug 5 5 7 10 0 5 0 := Z 0 0 10 (V (U p51)) p54
lemma p56 : Aug 5 7 7 14 0 0 1 := Z 1 4 10 (V (U p48)) (V p55)
lemma p57 : Aug 5 7 8 14 0 4 0 := Z 0 0 14 (V (U p50)) (V p56)
lemma p58 : Aug 5 8 9 18 0 0 0 := Z 0 4 14 (V (U p49)) (V p57)
lemma p59 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma p60 : Aug 2 2 2 0 0 0 4 := Z 4 0 0 (V (U p59)) (V (U p59))
lemma p61 : Aug 2 2 4 0 0 0 4 := Z 4 0 0 p60 p60
lemma p62 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p9) (V p9)
lemma p63 : Aug 2 4 5 0 6 7 0 := Z 0 0 0 (V p61) (V p62)
lemma p64 : Aug 2 3 3 3 0 0 0 := Z 0 1 2 (V (U p8)) (V p17)
lemma p65 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V p9) p64
lemma p66 : Aug 3 4 5 6 0 0 0 := Y 0 3 3 (U p65) (U p65)
lemma p67 : Aug 4 5 5 6 7 0 0 := Z 0 0 6 (V (U p63)) (V (U p66))
lemma p68 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U p2))) (V (U p2))
lemma p69 : Aug 2 2 4 1 2 2 1 := Z 1 0 1 p68 p34
lemma p70 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma p71 : Aug 2 2 3 1 2 2 0 := Z 0 0 1 (V (U p70)) (V (U p4))
lemma p72 : Aug 2 3 4 2 2 1 1 := Z 1 1 1 (V p26) (V p71)
lemma p73 : Aug 2 4 5 3 4 2 0 := Z 0 1 2 (V p69) (V p72)
lemma p74 : Aug 1 2 2 0 3 0 1 := matrix_leaf (by decide)
lemma p75 : Aug 1 2 2 1 2 0 0 := matrix_leaf (by decide)
lemma p76 : Aug 2 2 2 1 0 1 2 := Z 2 0 1 (V (U p74)) (V (U p75))
lemma p77 : Aug 2 2 3 1 0 3 1 := Z 1 0 1 (V (U p2)) (V p76)
lemma p78 : Aug 2 2 3 1 2 3 0 := Z 0 0 1 (V (U p70)) (V (U p76))
lemma p79 : Aug 2 3 4 2 2 1 2 := Z 2 1 1 (V p77) (V p78)
lemma p80 : Aug 3 4 5 4 3 4 0 := Z 0 2 2 (V (U p79)) (V p37)
lemma p81 : Aug 4 5 5 7 6 0 0 := Z 0 3 4 (V (U p73)) (V (U p80))
lemma p82 : Aug 5 5 8 13 0 0 0 := Z 0 6 7 (V (U p67)) (V (U p81))
lemma p83 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U p2)) p68
lemma p84 : Aug 2 3 4 1 2 3 1 := Z 1 0 1 (V p83) (V p5)
lemma p85 : Aug 2 3 6 2 3 4 0 := Z 0 1 1 (V p5) p84
lemma p86 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U p14)) p20
lemma p87 : Aug 3 3 6 3 2 6 0 := Z 0 0 3 (V (U p14)) p86
lemma p88 : Aug 3 5 6 5 10 0 0 := Y 0 2 3 (U p85) (U p87)
lemma p89 : Aug 5 6 6 10 0 0 5 := Z 5 5 5 (V (U p88)) (V (U p88))
lemma p90 : Aug 5 6 9 15 0 0 0 := Z 0 5 10 (V (U p88)) p89
lemma p91 : Aug 2 2 3 0 2 3 1 := Z 1 0 0 (V (U p70)) (V p68)
lemma p92 : Aug 2 3 4 1 4 2 1 := Z 1 0 1 (V (U p91)) (V p5)
lemma p93 : Aug 3 4 4 2 4 2 3 := Z 3 1 1 (V (U p92)) (V (U p92))
lemma p94 : Aug 3 4 7 4 6 5 0 := Z 0 2 2 (V p37) (V p93)
lemma p95 : Aug 2 3 4 1 4 3 0 := Z 0 0 1 (V (U p83)) (V (U p26))
lemma p96 : Aug 3 4 4 3 3 1 2 := Z 2 1 2 (V (U p95)) (V (U p13))
lemma p97 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V p68)) (V p68)
lemma p98 : Aug 2 2 4 1 2 3 0 := Z 0 0 1 (V p68) (V (U p4))
lemma p99 : Aug 2 4 4 1 6 1 2 := Z 2 0 1 (V p97) (V (U p98))
lemma p100 : Aug 2 4 4 2 5 1 1 := Z 1 1 1 (V p69) (V (U p98))
lemma p101 : Aug 4 4 4 3 2 3 4 := Z 4 1 2 (V (U p99)) (V (U p100))
lemma p102 : Aug 4 4 7 6 4 5 0 := Z 0 3 3 (U (V (U p96))) (V p101)
lemma p103 : Aug 4 7 7 10 10 0 0 := Z 0 4 6 (V (U p94)) (V (U p102))
lemma p104 : Aug 7 7 8 20 0 0 0 := Z 0 10 10 (V (U p103)) (V (U p103))
lemma p105 : M 3 1 3 0 0 2 1 1 0 0 0 := Q (by decide)
lemma p106 : M 3 3 1 0 0 1 3 1 0 1 0 := R (by decide)
lemma p107 : M 2 1 2 0 0 1 0 1 0 1 1 := Q (by decide)
lemma p108 : M 2 1 2 0 1 1 0 1 0 2 1 := Q (by decide)
lemma p109 : M 2 1 2 0 0 1 1 1 0 3 1 := Q (by decide)
lemma p110 : M 2 2 2 0 1 1 1 1 0 2 1 := J 1 0 0 p108 p109
lemma p111 : M 2 3 2 0 1 1 1 1 0 1 1 := J 1 0 0 p107 p110
lemma p112 : M 1 3 2 0 1 0 2 1 2 1 1 := P (by decide)
lemma p113 : M 3 3 2 0 1 1 3 1 0 1 1 := I 1 0 0 p111 p112
lemma p114 : M 3 3 3 0 1 2 3 1 0 1 0 := K 3 0 0 p106 p113
lemma p115 : M 3 4 3 0 1 2 4 1 0 0 0 := J 2 0 0 p105 p114
lemma p116 : M 1 2 3 0 2 0 0 1 0 4 0 := P (by decide)
lemma p117 : M 3 2 3 1 1 1 1 1 0 4 0 := I 1 0 1 p116 (N 1 1 4 0 p5)
lemma p118 : M 1 2 3 0 2 0 0 1 0 6 0 := P (by decide)
lemma p119 : M 3 2 3 1 1 1 1 1 0 6 0 := I 1 0 1 p118 (N 1 1 6 0 p5)
lemma p120 : M 3 4 3 2 2 0 2 1 0 4 0 := J 0 1 1 p117 p119
lemma p121 : M 3 8 3 2 3 0 6 1 0 0 0 := J 0 0 2 p115 p120
lemma p122 : M 3 1 3 0 0 3 1 1 0 0 3 := Q (by decide)
lemma p123 : M 1 2 3 0 3 0 0 1 0 1 3 := P (by decide)
lemma p124 : M 3 2 3 0 3 3 0 1 0 1 3 := I 3 0 0 p123 (N 1 1 1 3 p9)
lemma p125 : M 3 3 3 0 5 3 0 1 0 1 3 := J 3 0 0 p124 (N 1 0 3 3 (U (V p14)))
lemma p126 : M 3 4 3 0 5 3 1 1 0 0 3 := J 3 0 0 p122 p125
lemma p127 : M 3 1 3 0 0 3 1 1 0 0 6 := Q (by decide)
lemma p128 : M 1 2 3 0 3 0 0 1 0 1 6 := P (by decide)
lemma p129 : M 3 2 3 0 3 3 0 1 0 1 6 := I 3 0 0 p128 (N 1 1 1 6 p9)
lemma p130 : M 3 3 3 0 5 3 0 1 0 1 6 := J 3 0 0 p129 (N 1 0 3 6 (U (V p14)))
lemma p131 : M 3 4 3 0 5 3 1 1 0 0 6 := J 3 0 0 p127 p130
lemma p132 : M 3 4 6 0 10 6 1 1 0 0 3 := K 1 0 0 p126 p131
lemma p133 : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma p134 : Aug 3 3 4 3 0 4 0 := Z 0 0 3 (V (U p14)) (V p19)
lemma p135 : Aug 3 4 4 4 0 0 3 := Z 3 1 3 (V (U p133)) (V p134)
lemma p136 : Aug 3 4 5 5 0 0 2 := Z 2 1 4 (V (U p133)) p135
lemma p137 : Aug 3 4 6 6 0 0 1 := Z 1 1 5 (V (U p133)) p136
lemma p138 : M 3 8 6 6 10 0 2 1 0 0 3 := J 0 0 6 p132 (N 1 0 4 3 p137)
lemma p139 : M 3 8 9 8 13 0 0 1 0 0 0 := K 0 2 6 p121 p138
lemma p140 : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma p141 : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma p142 : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 p140 p141
lemma p143 : Aug 2 2 2 0 0 2 2 := Z 2 0 0 (V (U p2)) (V (U p2))
lemma p144 : M 2 2 4 0 2 3 0 0 0 0 0 := K 0 0 0 p142 (N 0 0 0 2 (V (U p143)))
lemma p145 : Aug 2 2 4 2 1 1 0 := Z 0 1 1 (V (U p3)) p5
lemma p146 : M 2 4 4 2 3 1 0 0 0 0 0 := J 1 0 2 p144 (N 0 0 2 0 p145)
lemma p147 : M 2 2 1 0 0 0 2 0 2 0 0 := R (by decide)
lemma p148 : M 2 2 1 0 0 0 2 0 2 0 1 := R (by decide)
lemma p149 : M 2 2 2 0 0 0 2 0 2 0 0 := K 2 0 0 p147 p148
lemma p150 : M 2 2 4 1 0 1 1 0 2 0 0 := K 1 0 1 p149 (N 0 2 0 2 p4)
lemma p151 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V p68) (V p68)
lemma p152 : M 2 4 4 1 4 1 2 0 2 0 0 := J 1 1 0 p150 (N 0 2 2 0 (U p151))
lemma p153 : M 4 4 4 3 2 2 2 0 0 0 0 := I 2 2 1 p146 p152
lemma p154 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma p155 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U p83)) (V (U p83))
lemma p156 : Aug 3 4 4 2 6 1 2 := Z 2 0 2 (V (U p155)) (V (U p43))
lemma p157 : Aug 4 4 4 2 2 3 6 := Z 6 0 2 (V (U p154)) (U (V (U p156)))
lemma p158 : M 4 8 4 5 4 0 8 0 0 0 0 := J 0 3 2 p153 (N 0 0 4 0 p157)
lemma p159 : Aug 1 4 5 0 8 3 0 := matrix_leaf (by decide)
lemma p160 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma p161 : Aug 2 4 4 2 4 0 2 := Z 2 1 1 (V (U p42)) (V p95)
lemma p162 : Aug 2 4 5 2 6 0 2 := Z 2 0 2 (V (U p160)) p161
lemma p163 : Aug 1 4 5 1 8 0 1 := matrix_leaf (by decide)
lemma p164 : Aug 4 4 5 5 1 4 1 := Z 1 2 3 (V (U p161)) (V (U p96))
lemma p165 : Aug 4 5 5 6 1 2 3 := Z 3 1 5 (V (U p163)) (V p164)
lemma p166 : Aug 4 5 7 8 1 5 0 := Z 0 2 6 (V (U p162)) (V p165)
lemma p167 : Aug 4 5 8 8 4 5 0 := Z 0 0 8 (V (U p159)) p166
lemma p168 : M 4 8 9 13 8 0 0 0 0 0 0 := K 0 5 8 p158 (N 0 0 0 4 (V p167))
lemma p169 : Aug 7 8 9 23 0 0 0 := (combine (by decide) p139 p168)
lemma p170 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma p171 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U p170)) (V (U p143))
lemma p172 : Aug 2 3 4 0 5 2 2 := Z 2 0 0 (V p83) (V (U p171))
lemma p173 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U p10)) (V (U p29))
lemma p174 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U p172)) (V p173)
lemma p175 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U p143)) (V (U p143))
lemma p176 : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V p151) (V p175)
lemma p177 : Aug 4 4 5 3 2 6 3 := Z 3 0 3 (V (U p176)) (V (U p96))
lemma p178 : Aug 4 5 7 5 10 6 0 := Z 0 2 3 (V (U p174)) (V (U p177))
lemma p179 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p7)) (V p9)
lemma p180 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U p14) (U p179)
lemma p181 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U p15)) p180
lemma p182 : Aug 3 4 6 3 3 6 1 := Z 1 1 2 (V p181) (V p37)
lemma p183 : Aug 4 4 4 2 2 4 5 := Z 5 1 1 (V (U p99)) (V (U p99))
lemma p184 : Aug 4 4 6 3 3 6 4 := Z 4 1 2 (V (U p99)) p183
lemma p185 : Aug 4 6 7 6 12 5 0 := Z 0 3 3 (V (U p182)) (V (U p184))
lemma p186 : Aug 4 7 11 11 22 0 0 := Z 0 5 6 (V p178) (V p185)
lemma p187 : Aug 5 7 8 10 12 0 5 := Z 5 5 5 (V (U p178)) (V (U p178))
lemma p188 : Aug 6 7 8 12 10 0 6 := Z 6 6 6 (V (U p185)) (V (U p185))
lemma p189 : Aug 7 8 11 22 0 11 0 := Z 0 10 12 (V (U p187)) (V (U p188))
lemma p190 : Aug 7 11 12 33 0 0 0 := Z 0 11 22 (V (U p186)) (V p189)
lemma p191 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma p192 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma p193 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 (V (U p2)) p6
lemma p194 : Aug 2 4 4 2 2 1 2 := Z 2 1 1 (V (U p42)) (V p84)
lemma p195 : Aug 2 4 5 3 2 1 1 := Z 1 1 2 (V (U p42)) p194
lemma p196 : Aug 2 5 6 4 3 2 0 := Z 0 1 3 (V p193) (V p195)
lemma p197 : Aug 2 6 6 5 3 0 1 := Z 1 1 4 (V (U p192)) (V p196)
lemma p198 : Aug 2 6 7 6 3 0 0 := Z 0 1 5 (V (U p192)) p197
lemma p199 : Aug 2 7 7 6 7 0 0 := Z 0 0 6 (V (U p191)) (V p198)
lemma p200 : Aug 2 7 8 6 11 0 0 := Z 0 0 6 (V (U p191)) p199
lemma p201 : Aug 2 7 9 6 15 0 0 := Z 0 0 6 (V (U p191)) p200
lemma p202 : Aug 2 7 10 6 19 0 0 := Z 0 0 6 (V (U p191)) p201
lemma p203 : Aug 2 7 11 6 23 0 0 := Z 0 0 6 (V (U p191)) p202
lemma p204 : Aug 2 7 12 6 27 0 0 := Z 0 0 6 (V (U p191)) p203
lemma p205 : Aug 2 7 13 6 31 0 0 := Z 0 0 6 (V (U p191)) p204
lemma p206 : Aug 2 7 14 6 35 0 0 := Z 0 0 6 (V (U p191)) p205
lemma p207 : Aug 2 7 15 6 39 0 0 := Z 0 0 6 (V (U p191)) p206
lemma p208 : Aug 2 7 16 6 43 0 0 := Z 0 0 6 (V (U p191)) p207
lemma p209 : Aug 2 7 17 6 47 0 0 := Z 0 0 6 (V (U p191)) p208
lemma p210 : Aug 2 7 18 6 51 0 0 := Z 0 0 6 (V (U p191)) p209
lemma p211 : Aug 1 7 17 0 51 0 4 := matrix_leaf (by decide)
lemma p212 : Aug 1 7 15 0 45 0 4 := matrix_leaf (by decide)
lemma p213 : Aug 1 7 13 0 39 0 4 := matrix_leaf (by decide)
lemma p214 : Aug 1 5 7 0 15 4 0 := matrix_leaf (by decide)
lemma p215 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma p216 : Aug 2 4 4 1 4 1 3 := Z 3 0 1 (V (U p160)) (V p84)
lemma p217 : Aug 2 4 5 1 7 3 1 := Z 1 0 1 (V (U p215)) (V p216)
lemma p218 : Aug 2 5 5 1 10 1 3 := Z 3 0 1 (V (U p41)) (V p217)
lemma p219 : Aug 2 3 5 1 4 3 1 := Z 1 0 1 (V (U p16)) p84
lemma p220 : Aug 3 5 5 4 7 1 1 := Z 1 1 3 (V (U p219)) (V (U p86))
lemma p221 : Aug 5 5 5 5 2 4 6 := Z 6 1 4 (V (U p218)) (V (U p220))
lemma p222 : Aug 5 5 7 9 2 6 0 := Z 0 4 5 (V (U p46)) (V p221)
lemma p223 : Aug 5 7 7 13 2 0 2 := Z 2 4 9 (V (U p48)) (V p222)
lemma p224 : Aug 5 7 8 13 6 0 2 := Z 2 0 13 (V (U p214)) p223
lemma p225 : Aug 5 7 9 13 10 0 2 := Z 2 0 13 (V (U p214)) p224
lemma p226 : Aug 5 7 10 13 14 0 2 := Z 2 0 13 (V (U p214)) p225
lemma p227 : Aug 5 7 11 13 18 0 2 := Z 2 0 13 (V (U p214)) p226
lemma p228 : Aug 5 7 12 13 22 0 2 := Z 2 0 13 (V (U p214)) p227
lemma p229 : Aug 5 7 13 13 26 0 2 := Z 2 0 13 (V (U p214)) p228
lemma p230 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma p231 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 (V (U p2)) (U p6)
lemma p232 : Aug 2 4 5 2 4 1 2 := Z 2 0 2 (V (U p160)) p194
lemma p233 : Aug 2 5 6 3 6 3 0 := Z 0 1 2 (V p231) (V p232)
lemma p234 : Aug 2 6 6 4 6 0 2 := Z 2 1 3 (V (U p192)) (V p233)
lemma p235 : Aug 2 6 7 4 10 2 0 := Z 0 0 4 (V (U p230)) (V p234)
lemma p236 : Aug 2 7 7 4 14 0 2 := Z 2 0 4 (V (U p191)) (V p235)
lemma p237 : Aug 2 7 8 4 18 0 2 := Z 2 0 4 (V (U p191)) p236
lemma p238 : Aug 2 7 9 4 22 0 2 := Z 2 0 4 (V (U p191)) p237
lemma p239 : Aug 1 7 9 0 27 0 4 := matrix_leaf (by decide)
lemma p240 : Aug 1 7 7 0 21 0 4 := matrix_leaf (by decide)
lemma p241 : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma p242 : Aug 5 6 7 10 4 5 0 := Z 0 0 10 (V (U p241)) (V p89)
lemma p243 : Aug 6 7 7 14 7 0 0 := Z 0 4 10 (V (U p235)) (V (U p242))
lemma p244 : Aug 7 7 7 14 0 4 7 := Z 7 0 14 (V (U p240)) (V (U p243))
lemma p245 : Aug 7 7 8 14 0 8 7 := Z 7 0 14 (V (U p240)) p244
lemma p246 : Aug 7 8 9 18 0 9 4 := Z 4 4 14 (V (U p237)) (V p245)
lemma p247 : Aug 7 9 9 18 0 8 9 := Z 9 0 18 (V (U p239)) (V p246)
lemma p248 : Aug 7 9 11 22 0 11 4 := Z 4 4 18 (V (U p238)) (V p247)
lemma p249 : Aug 7 9 13 26 0 13 0 := Z 0 4 22 (V (U p238)) p248
lemma p250 : Aug 7 13 14 39 0 2 0 := Z 0 13 26 (V (U p229)) (V p249)
lemma p251 : Aug 7 13 15 39 0 6 0 := Z 0 0 39 (V (U p213)) p250
lemma p252 : Aug 7 15 15 45 0 0 0 := Z 0 6 39 (V (U p207)) (V p251)
lemma p253 : Aug 7 15 16 45 0 4 0 := Z 0 0 45 (V (U p212)) p252
lemma p254 : Aug 7 15 17 45 0 8 0 := Z 0 0 45 (V (U p212)) p253
lemma p255 : Aug 7 17 17 51 0 0 2 := Z 2 6 45 (V (U p209)) (V p254)
lemma p256 : Aug 7 17 18 51 0 6 0 := Z 0 0 51 (V (U p211)) (V p255)
lemma p257 : Aug 7 18 19 57 0 0 0 := Z 0 6 51 (V (U p210)) (V p256)
lemma p258 : Aug 3 4 4 0 0 6 6 := Z 6 0 0 (V (U p62)) (V (U p62))
lemma p259 : Aug 2 4 4 0 8 0 4 := Z 4 0 0 (V p175) (V p175)
lemma p260 : Aug 4 4 4 0 0 8 8 := Z 8 0 0 (V (U p259)) (V (U p259))
lemma p261 : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U p258)) (V (U p260))
lemma p262 : Aug 3 4 6 0 0 9 6 := Z 6 0 0 (V (U p62)) p258
lemma p263 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U p2)) p143
lemma p264 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U p263)) (V (U p263))
lemma p265 : Aug 3 4 4 0 8 0 6 := Z 6 0 0 (V (U p264)) (V (U p264))
lemma p266 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U p265)) (V (U p265))
lemma p267 : Aug 4 6 7 0 21 14 0 := Z 0 0 0 (V (U p262)) (V (U p266))
lemma p268 : Aug 4 7 10 0 35 0 14 := Z 14 0 0 (V p261) (V p267)
lemma p269 : Aug 2 2 5 0 0 5 2 := Z 2 0 0 p143 p263
lemma p270 : Aug 2 3 3 1 0 2 2 := Z 2 0 1 (V (U p7)) (V p26)
lemma p271 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V p263) p270
lemma p272 : Aug 2 5 5 1 0 4 4 := Z 4 0 1 (V p269) (V p271)
lemma p273 : Aug 2 2 5 1 0 4 1 := Z 1 0 1 p143 p26
lemma p274 : Aug 2 5 5 2 0 3 3 := Z 3 1 1 (V p273) (V p271)
lemma p275 : Aug 2 5 10 3 0 7 2 := Z 2 1 2 p272 p274
lemma p276 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 p143 p143
lemma p277 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U p276)) (V p62)
lemma p278 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U p143)) p9
lemma p279 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V p278) (V p277)
lemma p280 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V p277) p279
lemma p281 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma p282 : Aug 2 3 3 0 3 0 4 := Z 4 0 0 (V (U p281)) (V p171)
lemma p283 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U p263)) (V p282)
lemma p284 : Aug 2 3 3 0 3 2 2 := Z 2 0 0 (V (U p16)) (V p83)
lemma p285 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U p14) (U p284)
lemma p286 : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U p284)) (V p285)
lemma p287 : Aug 3 5 5 0 10 3 6 := Z 6 0 0 (V (U p283)) (V p286)
lemma p288 : Aug 2 3 3 0 0 3 3 := Z 3 0 0 (V (U p7)) (V p263)
lemma p289 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma p290 : Aug 2 3 3 0 6 0 2 := Z 2 0 0 (V (U p16)) (V (U p171))
lemma p291 : Aug 3 3 3 0 0 3 6 := Z 6 0 0 (V (U p289)) (V (U p290))
lemma p292 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U p288)) (V (U p291))
lemma p293 : Aug 3 5 5 0 15 0 6 := Z 6 0 0 (V (U p283)) (V (U p292))
lemma p294 : Aug 3 5 10 0 25 3 6 := Z 6 0 0 p287 p293
lemma p295 : Aug 5 5 10 0 3 25 11 := Y 25 0 0 (U p280) (U p294)
lemma p296 : Aug 5 7 10 3 32 0 13 := Y 0 3 0 (U p275) (U p295)
lemma p297 : Aug 7 9 10 3 0 32 27 := Y 32 0 3 (U p268) (U p296)
lemma p298 : Aug 2 3 4 1 0 3 2 := Z 2 0 1 (V p263) (V p26)
lemma p299 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V p276) (V p298)
lemma p300 : Aug 2 4 10 2 0 8 2 := Z 2 1 1 p299 p299
lemma p301 : Aug 2 2 5 0 4 6 0 := Z 0 0 0 (V (U p143)) p171
lemma p302 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V p83) p284
lemma p303 : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U p301)) (V p302)
lemma p304 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U p263)) (V p290)
lemma p305 : Aug 2 5 5 0 15 0 4 := Z 4 0 0 (V (U p301)) (V p304)
lemma p306 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 p303 p305
lemma p307 : Aug 4 5 10 0 25 2 9 := X 25 0 0 p280 p306
lemma p308 : Aug 4 7 10 2 33 0 11 := Y 0 2 0 (U p300) p307
lemma p309 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V p263) p288
lemma p310 : Aug 2 5 6 1 0 5 4 := Z 4 0 1 (V p309) (V p271)
lemma p311 : Aug 2 6 10 2 0 8 4 := Z 4 1 1 (V p310) (V p310)
lemma p312 : Aug 5 6 10 0 2 25 14 := Y 25 0 0 (U p280) (U p307)
lemma p313 : Aug 6 7 10 2 33 0 18 := Y 0 2 0 (U p311) (U p312)
lemma p314 : Aug 7 10 10 4 0 29 31 := Z 31 2 2 (V (U p308)) (V (U p313))
lemma p315 : Aug 7 10 19 7 0 56 28 := Z 28 3 4 (V p297) p314
lemma p316 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U p171)) p284
lemma p317 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V p9) p10
lemma p318 : Aug 3 4 5 1 2 6 4 := Y 6 0 1 (U p316) (U p317)
lemma p319 : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U p259)) (V (U p156))
lemma p320 : Aug 4 5 7 3 12 10 0 := Z 0 1 2 (V (U p318)) (V (U p319))
lemma p321 : Aug 2 3 5 2 7 0 0 := Z 0 0 2 (V (U p171)) p18
lemma p322 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U p282)) (V p180)
lemma p323 : Aug 3 5 5 2 1 3 7 := Z 7 2 0 (V (U p321)) (V p322)
lemma p324 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V p175) (V p264)
lemma p325 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma p326 : Aug 2 3 4 1 5 1 1 := Z 1 0 1 (V (U p171)) (V p5)
lemma p327 : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U p325) (U p326)
lemma p328 : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U p155)) (V (U p327))
lemma p329 : Aug 4 5 5 1 2 7 9 := Z 9 0 1 (V (U p324)) (V (U p328))
lemma p330 : Aug 5 5 7 3 12 14 0 := Z 0 2 1 (V (U p323)) (U (V (U p329)))
lemma p331 : Aug 5 7 9 6 24 0 9 := Z 9 3 3 (V (U p320)) (V (U p330))
lemma p332 : Aug 7 9 10 12 0 18 18 := Z 18 6 6 (V (U p331)) (V (U p331))
lemma p333 : Aug 3 3 5 0 3 7 3 := Z 3 0 0 (V (U p179)) (V p285)
lemma p334 : Aug 3 5 5 1 3 5 6 := Z 6 1 0 (V (U p317)) (V p333)
lemma p335 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 (V p175) (V p95)
lemma p336 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma p337 : Aug 3 3 5 2 1 3 3 := Z 3 2 0 (V (U p18)) p180
lemma p338 : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U p336) (U p337)
lemma p339 : Aug 4 5 5 3 1 6 6 := Z 6 1 2 (V (U p335)) (V (U p338))
lemma p340 : Aug 5 5 7 4 11 12 0 := Z 0 1 3 (V (U p334)) (V (U p339))
lemma p341 : Aug 5 7 10 7 26 0 8 := Z 8 3 4 (V (U p330)) (V (U p340))
lemma p342 : Aug 7 10 10 14 0 16 19 := Z 19 7 7 (V (U p341)) (V (U p341))
lemma p343 : Aug 7 10 19 26 0 37 4 := Z 4 12 14 (V p332) (V p342)
lemma p344 : Aug 7 19 20 33 0 32 30 := Z 30 7 26 (V p315) (V p343)
lemma p345 : Aug 3 4 10 0 0 15 6 := Z 6 0 0 p258 p262
lemma p346 : Aug 3 4 4 1 1 4 5 := Z 5 0 1 (V (U p62)) (V (U p326))
lemma p347 : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U p62)) p346
lemma p348 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V p9) p62
lemma p349 : Aug 3 4 6 3 1 6 2 := Z 2 2 1 (V (U p13)) (V p346)
lemma p350 : Aug 3 6 6 3 1 5 6 := Z 6 0 3 (V (U p348)) (V p349)
lemma p351 : Aug 3 6 10 4 2 11 4 := Z 4 1 3 (V p347) (V p350)
lemma p352 : Aug 3 10 10 4 2 10 11 := Z 11 0 4 (V p345) (V p351)
lemma p353 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U p170)) p9
lemma p354 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V p97) (V (U p353))
lemma p355 : Aug 3 4 4 0 8 1 5 := X 8 0 0 p154 p354
lemma p356 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U p259)) (V (U p355))
lemma p357 : Aug 4 5 6 1 1 11 8 := Z 8 1 0 (V (U p335)) (V p356)
lemma p358 : Aug 4 5 10 1 2 19 8 := Z 8 0 1 (V p356) p357
lemma p359 : Aug 4 10 10 2 4 16 18 := Z 18 1 1 (V p358) (V p358)
lemma p360 : Aug 7 10 10 6 0 27 28 := X 0 4 2 (V p352) p359
lemma p361 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 p284 p290
lemma p362 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U p348) (U p361)
lemma p363 : Aug 3 4 10 1 3 14 4 := Z 4 1 0 (V p346) p362
lemma p364 : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U p348)) (V p362)
lemma p365 : Aug 3 6 10 1 3 14 7 := Z 7 1 0 (V p347) (V p364)
lemma p366 : Aug 3 10 10 2 6 11 13 := Z 13 1 1 (V p363) (V p365)
lemma p367 : Aug 3 4 4 2 6 0 3 := Z 3 1 1 (V (U p95)) (V (U p95))
lemma p368 : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U p259)) (V (U p367))
lemma p369 : Aug 4 5 10 3 1 17 6 := Z 6 2 1 (V p368) p357
lemma p370 : Aug 4 10 10 6 2 12 14 := Z 14 3 3 (V p369) (V p369)
lemma p371 : Aug 7 10 10 8 0 25 25 := X 0 2 6 p366 (V p370)
lemma p372 : Aug 7 10 20 14 0 53 19 := Z 19 6 8 (V p360) p371
lemma p373 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V p171) (V p171)
lemma p374 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U p373)) (V p181)
lemma p375 : Aug 3 5 6 0 2 6 9 := Z 9 0 0 (V p322) (V p322)
lemma p376 : Aug 3 5 10 1 3 9 8 := Z 8 1 0 (V p374) p375
lemma p377 : Aug 2 4 4 0 10 0 3 := Z 3 0 0 (V (U p353)) (V (U p353))
lemma p378 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma p379 : Aug 3 4 4 1 9 0 3 := X 9 1 0 p378 p377
lemma p380 : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U p377)) (V (U p379))
lemma p381 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V p175) (V p84)
lemma p382 : Aug 4 5 6 2 1 12 5 := Z 5 1 1 (V (U p381)) (V p380)
lemma p383 : Aug 4 5 10 3 1 21 4 := Z 4 1 2 (V p380) p382
lemma p384 : Aug 5 7 10 4 30 0 12 := Y 0 1 3 (U p376) (U p383)
lemma p385 : Aug 7 10 10 8 0 24 26 := Z 26 4 4 (V (U p384)) (V (U p384))
lemma p386 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U p179)) (V (U p179))
lemma p387 : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U p62)) (V p386)
lemma p388 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V p9) p179
lemma p389 : Aug 3 5 6 0 3 9 6 := Z 6 0 0 (V (U p388)) (V p387)
lemma p390 : Aug 3 5 10 0 5 15 6 := Z 6 0 0 (V p387) p389
lemma p391 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (V (U p288)) (V (U p288))
lemma p392 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 (V (U p264)) (V p391)
lemma p393 : Aug 4 5 5 0 0 10 10 := Z 10 0 0 (V (U p324)) (V (U p392))
lemma p394 : Aug 1 4 5 0 10 0 2 := matrix_leaf (by decide)
lemma p395 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U p179)) (V (U p64))
lemma p396 : Aug 3 4 4 3 3 0 3 := Z 3 0 3 (V (U p325)) (V p395)
lemma p397 : Aug 4 4 5 5 0 5 1 := Z 1 2 3 (V (U p161)) (V (U p396))
lemma p398 : Aug 4 5 5 5 0 3 5 := Z 5 0 5 (V (U p394)) (V p397)
lemma p399 : Aug 4 5 10 5 0 13 5 := Z 5 0 5 p393 p398
lemma p400 : Aug 5 7 10 5 28 0 11 := Y 0 0 5 (U p390) (U p399)
lemma p401 : Aug 7 10 10 10 0 22 23 := Z 23 5 5 (V (U p400)) (V (U p400))
lemma p402 : Aug 7 10 20 18 0 49 14 := Z 14 8 10 (V p385) (V p401)
lemma p403 : Aug 7 20 20 32 0 33 35 := Z 35 14 18 (V p372) (V p402)
lemma p404 : Aug 7 20 39 65 0 65 0 := Z 0 33 32 (V p344) (V p403)
lemma p405 : Aug 7 39 40 130 0 0 0 := Z 0 65 65 (V p404) (V p404)
lemma p406 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V p9) p270
lemma p407 : Aug 2 2 3 0 2 2 2 := Z 2 0 0 (V (U p33)) p68
lemma p408 : Aug 2 3 4 1 3 3 1 := Z 1 0 1 (V p407) (V p5)
lemma p409 : Aug 2 4 5 2 5 1 2 := Z 2 1 1 (V p98) (V p408)
lemma p410 : Aug 2 5 7 3 8 4 0 := Z 0 1 2 (V p406) (V p409)
lemma p411 : Aug 2 3 5 1 7 1 1 := Z 1 0 1 (V (U p171)) p29
lemma p412 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U p270)) (V (U p180))
lemma p413 : Aug 3 5 5 2 6 1 6 := Z 6 1 1 (V (U p411)) (V p412)
lemma p414 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U p18)) (V (U p18))
lemma p415 : Aug 3 4 5 4 4 2 0 := Z 0 0 4 (V (U p155)) (V p414)
lemma p416 : Aug 4 5 5 6 2 2 2 := Z 2 2 4 (V (U p162)) (V (U p415))
lemma p417 : Aug 5 5 7 8 3 8 0 := Z 0 2 6 (V (U p413)) (V (U p416))
lemma p418 : Aug 5 7 7 11 12 0 0 := Z 0 3 8 (V (U p410)) (V (U p417))
lemma p419 : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma p420 : Aug 3 3 3 1 2 2 3 := Z 3 0 1 (V (U p419)) (V (U p29))
lemma p421 : Aug 3 3 5 2 3 3 2 := Z 2 1 1 (V (U p29)) p420
lemma p422 : Aug 2 3 4 1 5 2 1 := Z 1 0 1 (V (U p91)) (V (U p35))
lemma p423 : Aug 3 3 4 2 2 4 1 := Z 1 1 1 (V (U p27)) (V (U p27))
lemma p424 : Aug 3 4 5 3 4 2 3 := Z 3 1 2 (V (U p422)) (V p423)
lemma p425 : Aug 3 5 7 5 7 5 0 := Z 0 2 3 (V p421) (V p424)
lemma p426 : Aug 1 2 3 0 1 0 2 := matrix_leaf (by decide)
lemma p427 : Aug 2 3 4 1 3 4 0 := Z 0 0 1 (V (U p426)) (V p10)
lemma p428 : Aug 3 4 4 2 5 2 2 := Z 2 1 1 (V (U p11)) (V (U p427))
lemma p429 : Aug 4 4 5 4 3 3 3 := Z 3 2 2 (V (U p100)) (V (U p428))
lemma p430 : Aug 4 5 7 7 5 6 0 := Z 0 3 4 (V (U p424)) (V p429)
lemma p431 : Aug 5 7 7 12 11 0 0 := Z 0 5 7 (V (U p425)) (V (U p430))
lemma p432 : Aug 7 7 10 23 0 0 0 := Z 0 11 12 (V (U p418)) (V (U p431))
lemma p433 : Aug 1 2 7 1 4 3 0 := matrix_leaf (by decide)
lemma p434 : Aug 1 2 7 0 5 5 0 := matrix_leaf (by decide)
lemma p435 : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V p68) (U p98)
lemma p436 : Aug 2 4 4 2 4 1 1 := Z 1 1 1 (V p6) (V (U p98))
lemma p437 : Aug 2 4 6 3 5 2 0 := Z 0 1 2 (V p6) p436
lemma p438 : Aug 2 6 6 4 9 0 1 := Z 1 1 3 (V p435) (V p437)
lemma p439 : Aug 2 6 7 4 13 1 0 := Z 0 0 4 (V (U p230)) (V p438)
lemma p440 : Aug 2 7 7 4 18 0 1 := Z 1 0 4 (V (U p434)) (V p439)
lemma p441 : Aug 2 7 8 5 21 0 0 := Z 0 1 4 (V (U p433)) p440
lemma p442 : Aug 1 3 7 0 7 5 0 := matrix_leaf (by decide)
lemma p443 : Aug 2 3 7 2 5 4 0 := Z 0 0 2 (V (U p16)) p85
lemma p444 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma p445 : Aug 3 5 7 5 10 2 0 := Z 0 0 5 (V (U p444)) p88
lemma p446 : Aug 3 7 7 7 14 0 0 := Z 0 2 5 (V (U p443)) (V p445)
lemma p447 : Aug 3 7 8 7 19 0 0 := Z 0 0 7 (V (U p442)) p446
lemma p448 : Aug 1 6 7 0 14 5 0 := matrix_leaf (by decide)
lemma p449 : Aug 6 7 8 14 12 0 0 := Z 0 0 14 (V (U p448)) p243
lemma p450 : Aug 7 8 9 21 0 0 5 := Z 5 7 14 (V (U p447)) (V (U p449))
lemma p451 : Aug 7 8 11 26 0 0 0 := Z 0 5 21 (V (U p441)) p450
lemma p452 : Aug 2 4 5 1 9 1 2 := Z 2 0 1 (V (U p353)) (V p92)
lemma p453 : Aug 2 5 7 2 16 3 0 := Z 0 1 1 (V p411) (V p452)
lemma p454 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U p179)) (V p180)
lemma p455 : Aug 3 5 5 1 3 4 7 := Z 7 1 0 (V (U p411)) (V p454)
lemma p456 : Aug 3 4 5 3 7 1 1 := Z 1 2 1 (V (U p43)) (V (U p327))
lemma p457 : Aug 4 5 5 3 1 5 7 := Z 7 0 3 (V (U p324)) (V (U p456))
lemma p458 : Aug 5 5 7 4 9 14 0 := Z 0 1 3 (V (U p455)) (V (U p457))
lemma p459 : Aug 5 7 7 6 12 0 12 := Z 12 2 4 (V (U p453)) (V p458)
lemma p460 : Aug 3 3 6 3 3 5 0 := Z 0 0 3 (V p180) (U (V p19))
lemma p461 : Aug 3 4 6 3 7 3 1 := Z 1 1 2 (V (U p327)) (V p37)
lemma p462 : Aug 3 6 7 6 12 1 0 := Z 0 3 3 (V (U p460)) (V p461)
lemma p463 : Aug 6 7 7 12 6 0 6 := Z 6 6 6 (V (U p462)) (V (U p185))
lemma p464 : Aug 7 7 11 18 0 18 0 := Z 0 6 12 (V (U p459)) (V (U p463))
lemma p465 : Aug 7 11 14 36 0 0 0 := Z 0 18 18 (V p464) (V p464)
lemma p466 : Aug 2 7 19 6 55 0 0 := Z 0 0 6 (V (U p191)) p210
lemma p467 : Aug 2 7 20 6 59 0 0 := Z 0 0 6 (V (U p191)) p466
lemma p468 : Aug 2 7 21 6 63 0 0 := Z 0 0 6 (V (U p191)) p467
lemma p469 : Aug 2 7 22 6 67 0 0 := Z 0 0 6 (V (U p191)) p468
lemma p470 : Aug 2 7 23 6 71 0 0 := Z 0 0 6 (V (U p191)) p469
lemma p471 : Aug 2 7 24 6 75 0 0 := Z 0 0 6 (V (U p191)) p470
lemma p472 : Aug 1 7 23 0 69 0 4 := matrix_leaf (by decide)
lemma p473 : Aug 1 7 21 0 63 0 4 := matrix_leaf (by decide)
lemma p474 : Aug 1 7 19 0 57 0 4 := matrix_leaf (by decide)
lemma p475 : Aug 7 17 19 51 0 10 0 := Z 0 0 51 (V (U p211)) p256
lemma p476 : Aug 7 19 19 57 0 0 4 := Z 4 6 51 (V (U p466)) (V p475)
lemma p477 : Aug 7 19 20 57 0 8 0 := Z 0 0 57 (V (U p474)) (V p476)
lemma p478 : Aug 7 19 21 57 0 12 0 := Z 0 0 57 (V (U p474)) p477
lemma p479 : Aug 7 21 21 63 0 0 6 := Z 6 6 57 (V (U p468)) (V p478)
lemma p480 : Aug 7 21 22 63 0 10 0 := Z 0 0 63 (V (U p473)) (V p479)
lemma p481 : Aug 7 21 23 63 0 14 0 := Z 0 0 63 (V (U p473)) p480
lemma p482 : Aug 7 23 23 69 0 0 8 := Z 8 6 63 (V (U p470)) (V p481)
lemma p483 : Aug 7 23 24 69 0 12 0 := Z 0 0 69 (V (U p472)) (V p482)
lemma p484 : Aug 7 24 25 75 0 0 6 := Z 6 6 69 (V (U p471)) (V p483)
lemma p485 : Aug 7 24 27 81 0 0 0 := Z 0 6 75 (V (U p471)) p484
lemma p486 : Aug 3 3 6 3 1 3 2 := Z 2 0 3 p180 p19
lemma p487 : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U p179)) (V (U p284))
lemma p488 : Aug 3 4 6 3 5 3 2 := Z 2 0 3 (V p487) (V p20)
lemma p489 : Aug 3 6 7 6 6 4 0 := Z 0 3 3 (V p486) (V p488)
lemma p490 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U p10)) (V (U p10))
lemma p491 : Aug 3 4 6 3 3 3 3 := Z 3 1 2 (V p327) (V p490)
lemma p492 : Aug 2 2 4 0 2 6 0 := Z 0 0 0 (V p60) (V (U p143))
lemma p493 : Aug 2 4 4 1 8 1 1 := Z 1 0 1 (V (U p492)) (V (U p6))
lemma p494 : Aug 4 4 4 2 2 2 7 := Z 7 1 1 (V (U p493)) (V (U p493))
lemma p495 : Aug 4 4 6 3 3 3 6 := Z 6 1 2 (V (U p493)) p494
lemma p496 : Aug 4 6 7 6 6 9 0 := Z 0 3 3 (V (U p491)) (V p495)
lemma p497 : Aug 6 7 7 12 13 0 0 := Z 0 6 6 (V (U p489)) (V (U p496))
lemma p498 : Aug 1 3 3 0 5 1 1 := matrix_leaf (by decide)
lemma p499 : Aug 2 3 3 1 4 1 1 := Z 1 0 1 (V (U p16)) (V (U p35))
lemma p500 : Aug 3 3 3 1 2 2 4 := Z 4 0 1 (V (U p498)) (V (U p499))
lemma p501 : Aug 3 3 3 2 1 1 3 := Z 3 1 1 (V (U p15)) (V (U p499))
lemma p502 : Aug 3 3 6 3 3 3 2 := Z 2 1 2 p500 p501
lemma p503 : Aug 3 3 4 1 2 5 2 := Z 2 0 1 (V (U p179)) (V (U p27))
lemma p504 : Aug 3 4 6 3 4 3 3 := Z 3 1 2 (V p503) (V p423)
lemma p505 : Aug 3 6 7 6 7 5 0 := Z 0 3 3 (V p502) (V p504)
lemma p506 : Aug 4 4 6 4 3 3 4 := Z 4 2 2 (U (V (U p156))) (V (U p156))
lemma p507 : Aug 4 6 7 7 6 7 0 := Z 0 3 4 (V (U p504)) (V p506)
lemma p508 : Aug 6 7 7 13 12 0 0 := Z 0 6 7 (V (U p505)) (V (U p507))
lemma p509 : Aug 7 7 12 25 0 0 0 := Z 0 12 13 (V (U p497)) (V (U p508))
lemma p510 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma p511 : Aug 1 2 6 0 0 6 0 := matrix_leaf (by decide)
lemma p512 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 (V (U p170)) p278
lemma p513 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma p514 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma p515 : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V p353) (V p353)
lemma p516 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V (U p513)) p63
lemma p517 : Aug 2 6 6 0 15 0 7 := Z 7 0 0 (V p512) (V p516)
lemma p518 : Aug 2 6 7 0 21 7 0 := Z 0 0 0 (V (U p511)) (V p517)
lemma p519 : Aug 2 7 7 1 21 0 6 := Z 6 1 0 (V (U p510)) (V p518)
lemma p520 : Aug 2 7 8 2 21 0 5 := Z 5 1 1 (V (U p510)) p519
lemma p521 : Aug 2 7 9 3 21 0 4 := Z 4 1 2 (V (U p510)) p520
lemma p522 : Aug 2 7 10 4 21 0 3 := Z 3 1 3 (V (U p510)) p521
lemma p523 : Aug 2 7 11 5 21 0 2 := Z 2 1 4 (V (U p510)) p522
lemma p524 : Aug 2 7 12 6 21 0 1 := Z 1 1 5 (V (U p510)) p523
lemma p525 : Aug 2 7 13 7 21 0 0 := Z 0 1 6 (V (U p510)) p524
lemma p526 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma p527 : Aug 2 5 6 2 9 4 0 := Z 0 1 1 (V (U p193)) (V p381)
lemma p528 : Aug 2 6 6 3 9 0 3 := Z 3 1 2 (V (U p192)) (V p527)
lemma p529 : Aug 2 6 7 3 12 0 3 := Z 3 0 3 (V (U p526)) p528
lemma p530 : Aug 2 6 8 4 12 0 2 := Z 2 1 3 (V (U p192)) p529
lemma p531 : Aug 2 6 9 4 15 0 2 := Z 2 0 4 (V (U p526)) p530
lemma p532 : Aug 2 6 10 5 15 0 1 := Z 1 1 4 (V (U p192)) p531
lemma p533 : Aug 2 6 11 6 15 0 0 := Z 0 1 5 (V (U p192)) p532
lemma p534 : Aug 1 5 6 0 15 3 0 := matrix_leaf (by decide)
lemma p535 : Aug 5 6 10 15 3 0 0 := Z 0 0 15 (V (U p534)) p90
lemma p536 : Aug 5 6 11 15 6 0 0 := Z 0 0 15 (V (U p534)) p535
lemma p537 : Aug 6 7 11 21 0 0 0 := Y 0 6 15 (U p533) (U p536)
lemma p538 : Aug 6 7 13 21 7 0 0 := Z 0 0 21 (V (U p518)) p537
lemma p539 : Aug 7 8 13 28 0 0 0 := Y 0 7 21 (U p525) (U p538)

end FriedlandOddRectangles.Trees

namespace FriedlandOddRectangles

theorem seed_5_1_5 : CriticalTensor.Spans 5 5 6 11 := CriticalAugmented.zero_iff_spans.mp Trees.p24
theorem seed_5_1_6 : CriticalTensor.Spans 5 6 7 14 := CriticalAugmented.zero_iff_spans.mp Trees.p40
theorem seed_5_1_8 : CriticalTensor.Spans 5 8 9 18 := CriticalAugmented.zero_iff_spans.mp Trees.p58
theorem seed_5_3_5 : CriticalTensor.Spans 5 5 8 13 := CriticalAugmented.zero_iff_spans.mp Trees.p82
theorem seed_5_3_6 : CriticalTensor.Spans 5 6 9 15 := CriticalAugmented.zero_iff_spans.mp Trees.p90
theorem seed_7_1_7 : CriticalTensor.Spans 7 7 8 20 := CriticalAugmented.zero_iff_spans.mp Trees.p104
theorem seed_7_1_8 : CriticalTensor.Spans 7 8 9 23 := CriticalAugmented.zero_iff_spans.mp Trees.p169
theorem seed_7_1_11 : CriticalTensor.Spans 7 11 12 33 := CriticalAugmented.zero_iff_spans.mp Trees.p190
theorem seed_7_1_18 : CriticalTensor.Spans 7 18 19 57 := CriticalAugmented.zero_iff_spans.mp Trees.p257
theorem seed_7_1_39 : CriticalTensor.Spans 7 39 40 130 := CriticalAugmented.zero_iff_spans.mp Trees.p405
theorem seed_7_3_7 : CriticalTensor.Spans 7 7 10 23 := CriticalAugmented.zero_iff_spans.mp Trees.p432
theorem seed_7_3_8 : CriticalTensor.Spans 7 8 11 26 := CriticalAugmented.zero_iff_spans.mp Trees.p451
theorem seed_7_3_11 : CriticalTensor.Spans 7 11 14 36 := CriticalAugmented.zero_iff_spans.mp Trees.p465
theorem seed_7_3_24 : CriticalTensor.Spans 7 24 27 81 := CriticalAugmented.zero_iff_spans.mp Trees.p485
theorem seed_7_5_7 : CriticalTensor.Spans 7 7 12 25 := CriticalAugmented.zero_iff_spans.mp Trees.p509
theorem seed_7_5_8 : CriticalTensor.Spans 7 8 13 28 := CriticalAugmented.zero_iff_spans.mp Trees.p539

end FriedlandOddRectangles

/- Ordinary and coupled augmented splits for positive odd gaps through first dimension 9. -/

namespace FriedlandOddRectangles.Trees
open CriticalAugmented

lemma p540 : Aug 2 4 4 0 6 2 3 := Z 3 0 0 (V p97) (V p97)
lemma p541 : Aug 4 4 5 3 4 4 3 := Z 3 0 3 (V (U p540)) (U (V (U p96)))
lemma p542 : Aug 2 4 5 2 6 2 1 := Z 1 1 1 (V p69) (V p92)
lemma p543 : Aug 3 4 5 2 6 3 2 := Z 2 1 1 (V (U p11)) (V (U p327))
lemma p544 : Aug 4 5 5 4 5 3 4 := Z 4 2 2 (V (U p542)) (V (U p543))
lemma p545 : Aug 4 5 9 7 9 7 0 := Z 0 3 4 (V p541) (V p544)
lemma p546 : Aug 2 2 5 1 3 4 0 := Z 0 0 1 (V p68) p71
lemma p547 : Aug 2 5 5 2 8 1 2 := Z 2 1 1 (V (U p546)) (V p219)
lemma p548 : Aug 2 3 5 1 5 3 1 := Z 1 0 1 (V (U p91)) (V p27)
lemma p549 : Aug 3 3 5 2 4 4 1 := Z 1 1 1 (U (V (U p27))) (V p420)
lemma p550 : Aug 3 5 5 3 7 2 3 := Z 3 1 2 (V (U p548)) (V p549)
lemma p551 : Aug 5 5 5 5 4 4 5 := Z 5 2 3 (U (V (U p547))) (V (U p550))
lemma p552 : Aug 5 5 9 9 7 9 0 := Z 0 4 5 (V (U p544)) (V p551)
lemma p553 : Aug 5 9 9 16 16 0 0 := Z 0 7 9 (V (U p545)) (V (U p552))
lemma p554 : Aug 9 9 10 32 0 0 0 := Z 0 16 16 (V (U p553)) (V (U p553))
lemma p555 : Aug 1 9 10 4 32 0 0 := matrix_leaf (by decide)
lemma p556 : Aug 1 5 9 0 16 6 0 := matrix_leaf (by decide)
lemma p557 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U p215)) (V p99)
lemma p558 : Aug 2 5 6 2 11 2 1 := Z 1 1 1 (V p231) (V p557)
lemma p559 : Aug 2 5 8 3 13 3 0 := Z 0 1 2 (V p231) p558
lemma p560 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma p561 : Aug 2 5 5 1 10 0 4 := Z 4 1 0 (V (U p560)) (V p277)
lemma p562 : Aug 2 5 6 2 10 0 3 := Z 3 1 1 (V (U p560)) p561
lemma p563 : Aug 2 5 7 3 10 0 2 := Z 2 1 2 (V (U p560)) p562
lemma p564 : Aug 2 5 5 3 5 1 1 := Z 1 0 3 (V (U p41)) (V p195)
lemma p565 : Aug 2 5 6 3 8 1 1 := Z 1 0 3 (V (U p41)) p564
lemma p566 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma p567 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U p215) (U p151)
lemma p568 : Aug 3 3 4 1 2 6 1 := Y 6 1 0 (U p133) (U p567)
lemma p569 : Aug 3 4 4 2 2 1 5 := Z 5 1 1 (V (U p133)) (V p568)
lemma p570 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U p566)) (V p569)
lemma p571 : Aug 4 5 5 3 6 4 4 := Z 4 1 2 (V (U p381)) (V (U p570))
lemma p572 : Aug 5 5 6 7 4 4 2 := Z 2 4 3 (V (U p46)) (V (U p571))
lemma p573 : Aug 5 6 7 10 5 3 1 := Z 1 3 7 (V (U p565)) (V p572)
lemma p574 : Aug 5 7 8 13 5 3 0 := Z 0 3 10 (V (U p563)) (V p573)
lemma p575 : Aug 5 8 9 16 8 0 0 := Z 0 3 13 (V (U p559)) (V p574)
lemma p576 : Aug 5 9 9 16 14 0 0 := Z 0 0 16 (V (U p556)) (V p575)
lemma p577 : Aug 5 9 10 16 20 0 0 := Z 0 0 16 (V (U p556)) p576
lemma p578 : Aug 9 10 10 32 0 0 4 := Z 4 16 16 (V (U p577)) (V (U p577))
lemma p579 : Aug 9 10 11 36 0 0 0 := Z 0 4 32 (V (U p555)) p578
lemma p580 : Aug 3 3 4 1 3 4 2 := Z 2 0 1 (V (U p284)) (V (U p27))
lemma p581 : Aug 3 4 5 2 6 2 3 := Z 3 1 1 (V (U p95)) (V p580)
lemma p582 : Aug 4 5 6 4 5 5 4 := Z 4 2 2 (V (U p581)) (V (U p543))
lemma p583 : Aug 2 3 5 2 4 2 0 := Z 0 1 1 (V p5) p29
lemma p584 : Aug 3 3 5 3 3 3 0 := Z 0 0 3 (V (U p179)) (U (V p19))
lemma p585 : Aug 5 5 6 5 4 6 5 := Z 5 0 5 (V (U p287)) (U (V (U p53)))
lemma p586 : Aug 5 6 9 9 11 9 0 := Z 0 4 5 (V (U p582)) (V (U p585))
lemma p587 : Aug 3 4 6 2 8 4 2 := Z 2 1 1 (V (U p580)) (V (U p580))
lemma p588 : Aug 1 3 3 0 1 0 3 := matrix_leaf (by decide)
lemma p589 : Aug 3 3 4 0 5 6 1 := Z 1 0 0 (V (U p588)) (U (V (U p180)))
lemma p590 : Aug 2 3 3 2 2 0 1 := Z 1 1 1 (V (U p8)) (V p71)
lemma p591 : Aug 3 3 4 3 1 2 1 := Z 1 1 2 (V (U p29)) (V (U p590))
lemma p592 : Aug 3 4 6 3 7 2 2 := Z 2 0 3 (V (U p589)) (V p591)
lemma p593 : Aug 4 6 6 5 6 4 5 := Z 5 2 3 (V (U p587)) (V (U p592))
lemma p594 : Aug 3 5 6 1 11 3 5 := Z 5 0 1 (V p286) (V (U p412))
lemma p595 : Aug 3 5 6 5 7 2 0 := Z 0 2 3 (V p421) (V (U p86))
lemma p596 : Aug 5 6 6 6 5 5 6 := Z 6 1 5 (V (U p594)) (V (U p595))
lemma p597 : Aug 6 6 9 11 9 11 0 := Z 0 5 6 (V (U p593)) (V (U p596))
lemma p598 : Aug 6 9 11 20 20 0 0 := Z 0 9 11 (V (U p586)) (V (U p597))
lemma p599 : Aug 9 11 12 40 0 0 0 := Z 0 20 20 (V (U p598)) (V (U p598))
lemma p600 : Aug 1 5 9 0 17 6 0 := matrix_leaf (by decide)
lemma p601 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V (U p170)) p353
lemma p602 : Aug 2 5 5 1 10 2 2 := Z 2 0 1 (V (U p601)) (V p406)
lemma p603 : Aug 2 5 7 2 12 3 1 := Z 1 1 1 (V p231) p602
lemma p604 : Aug 2 5 9 3 14 4 0 := Z 0 1 2 (V p231) p603
lemma p605 : Aug 1 5 7 0 11 5 0 := matrix_leaf (by decide)
lemma p606 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma p607 : Aug 2 5 6 1 10 1 4 := Z 4 0 1 (V (U p606)) p561
lemma p608 : Aug 2 5 7 1 10 2 4 := Z 4 0 1 (V (U p606)) p607
lemma p609 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma p610 : Aug 2 4 5 2 2 2 2 := Z 2 0 2 (V (U p609)) p194
lemma p611 : Aug 2 5 5 2 5 2 2 := Z 2 0 2 (V (U p41)) (V p610)
lemma p612 : Aug 3 4 4 4 4 0 0 := Z 0 2 2 (V (U p43)) (V (U p43))
lemma p613 : Aug 4 4 4 4 0 2 4 := Z 4 0 4 (V (U p154)) (V (U p612))
lemma p614 : Aug 4 4 5 4 0 4 4 := Z 4 0 4 (V (U p154)) p613
lemma p615 : Aug 4 5 5 4 3 4 4 := Z 4 0 4 (V (U p159)) (V p614)
lemma p616 : Aug 5 5 6 6 6 6 1 := Z 1 2 4 (V (U p611)) (V (U p615))
lemma p617 : Aug 5 6 7 10 6 1 2 := Z 2 4 6 (V (U p47)) (V p616)
lemma p618 : Aug 5 7 8 11 8 6 0 := Z 0 1 10 (V (U p608)) (V p617)
lemma p619 : Aug 5 7 9 11 13 6 0 := Z 0 0 11 (V (U p605)) p618
lemma p620 : Aug 5 9 9 14 17 0 3 := Z 3 3 11 (V (U p604)) (V p619)
lemma p621 : Aug 5 9 11 17 21 0 0 := Z 0 3 14 (V (U p604)) p620
lemma p622 : Aug 5 9 12 17 27 0 0 := Z 0 0 17 (V (U p600)) p621
lemma p623 : Aug 1 2 8 0 5 6 0 := matrix_leaf (by decide)
lemma p624 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 (V p68) p435
lemma p625 : Aug 2 2 6 1 2 3 1 := Z 1 0 1 (V (U p2)) p231
lemma p626 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 (U (V (U p2))) p83
lemma p627 : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V p626) (V p11)
lemma p628 : Aug 2 5 5 2 5 1 3 := Z 3 1 1 (V (U p560)) (V p627)
lemma p629 : Aug 2 5 6 3 5 1 2 := Z 2 1 2 (V (U p560)) p628
lemma p630 : Aug 2 6 7 4 7 3 0 := Z 0 1 3 (V p625) (V p629)
lemma p631 : Aug 2 6 8 4 11 3 0 := Z 0 0 4 (V (U p230)) p630
lemma p632 : Aug 2 8 8 5 16 0 2 := Z 2 1 4 (V p624) (V p631)
lemma p633 : Aug 2 8 9 5 22 2 0 := Z 0 0 5 (V (U p623)) (V p632)
lemma p634 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma p635 : Aug 2 8 8 6 16 0 0 := Z 0 0 6 (V (U p634)) (V p200)
lemma p636 : Aug 2 8 9 6 21 0 0 := Z 0 0 6 (V (U p634)) p635
lemma p637 : Aug 1 8 8 0 16 0 6 := matrix_leaf (by decide)
lemma p638 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma p639 : Aug 2 2 6 1 1 4 1 := Z 1 0 1 (V (U p2)) p193
lemma p640 : Aug 2 6 7 2 14 5 0 := Z 0 1 1 (V (U p639)) (V p607)
lemma p641 : Aug 2 6 8 2 19 5 0 := Z 0 0 2 (V (U p638)) p640
lemma p642 : Aug 2 8 8 3 24 0 4 := Z 4 1 2 (V p624) (V p641)
lemma p643 : Aug 1 6 8 0 18 5 0 := matrix_leaf (by decide)
lemma p644 : Aug 2 4 4 1 2 2 3 := Z 3 0 1 (V (U p609)) (V p84)
lemma p645 : Aug 2 4 5 1 4 2 3 := Z 3 0 1 (V (U p160)) p644
lemma p646 : Aug 2 5 6 2 6 4 1 := Z 1 1 1 (V p231) (V p645)
lemma p647 : Aug 2 6 6 3 6 1 3 := Z 3 1 2 (V (U p192)) (V p646)
lemma p648 : Aug 2 6 7 3 10 3 1 := Z 1 0 3 (V (U p230)) (V p647)
lemma p649 : Aug 2 4 6 1 8 4 1 := Z 1 0 1 (V (U p215)) p627
lemma p650 : Aug 2 6 6 2 12 1 3 := Z 3 1 1 (V p435) (V p649)
lemma p651 : Aug 4 4 5 3 3 5 3 := Z 3 0 3 (V (U p176)) (U (V (U p96)))
lemma p652 : Aug 4 5 6 5 6 5 1 := Z 1 2 3 (V (U p232)) (V (U p651))
lemma p653 : Aug 5 6 6 8 6 2 3 := Z 3 3 5 (V (U p565)) (V (U p652))
lemma p654 : Aug 6 6 7 10 3 6 4 := Z 4 2 8 (V (U p650)) (V (U p653))
lemma p655 : Aug 6 7 8 13 9 5 0 := Z 0 3 10 (V (U p648)) (V (U p654))
lemma p656 : Aug 6 8 8 13 14 0 5 := Z 5 0 13 (V (U p643)) (V p655)
lemma p657 : Aug 8 8 8 16 0 9 11 := Z 11 3 13 (V (U p642)) (V (U p656))
lemma p658 : Aug 8 8 9 16 11 15 0 := Z 0 0 16 (V (U p637)) (U (V (U p657)))
lemma p659 : Aug 8 9 10 22 15 0 5 := Z 5 6 16 (V (U p636)) (V (U p658))
lemma p660 : Aug 8 9 12 27 17 0 0 := Z 0 5 22 (V (U p633)) p659
lemma p661 : Aug 9 12 13 44 0 0 0 := Z 0 17 27 (V (U p622)) (V (U p660))
lemma p662 : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma p663 : Aug 3 3 7 1 2 6 4 := Z 4 0 1 p180 p181
lemma p664 : Aug 3 4 7 1 12 2 4 := Y 2 0 1 (U p662) (U p663)
lemma p665 : Aug 3 4 4 0 4 3 6 := Z 6 0 0 (V (U p62)) (V (U p264))
lemma p666 : Aug 4 4 7 2 7 11 2 := Z 2 0 2 (V (U p665)) (V (U p183))
lemma p667 : Aug 4 7 7 3 9 6 10 := Z 10 1 2 (V (U p664)) (V p666)
lemma p668 : Aug 2 3 3 2 0 1 1 := Z 1 1 1 (V (U p8)) (V p26)
lemma p669 : Aug 3 3 5 2 4 5 0 := Z 0 2 0 (V (U p668)) (V (U p285))
lemma p670 : Aug 3 4 5 3 6 3 0 := Z 0 1 2 (V (U p84)) (V (U p173))
lemma p671 : Aug 3 5 7 5 11 0 1 := Z 1 2 3 (V (U p669)) (V p670)
lemma p672 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V p263) (V p9)
lemma p673 : Aug 2 4 4 0 4 2 4 := Z 4 0 0 (V p151) (V p151)
lemma p674 : Aug 3 4 4 2 2 3 3 := Z 3 0 2 (V (U p172)) (V (U p13))
lemma p675 : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U p673)) (V (U p674))
lemma p676 : Aug 4 5 7 4 12 3 3 := Z 3 2 2 (V (U p570)) (V (U p675))
lemma p677 : Aug 5 7 7 9 3 4 7 := Z 7 5 4 (V (U p671)) (V (U p676))
lemma p678 : Aug 7 7 9 12 13 14 0 := Z 0 3 9 (V (U p667)) (U (V (U p677)))
lemma p679 : Aug 1 2 2 0 2 0 2 := matrix_leaf (by decide)
lemma p680 : Aug 2 2 2 0 1 2 2 := Z 2 0 0 (U (V (U p2))) (V (U p679))
lemma p681 : Aug 2 2 3 0 1 3 2 := Z 2 0 0 (V (U p2)) p680
lemma p682 : Aug 2 3 4 0 5 4 1 := Z 1 0 0 (V (U p83)) (V (U p681))
lemma p683 : Aug 3 4 4 1 7 1 4 := Z 4 0 1 (V (U p682)) (V (U p95))
lemma p684 : Aug 2 4 4 2 6 0 1 := Z 1 1 1 (V (U p98)) (V (U p98))
lemma p685 : Aug 4 4 4 2 1 4 6 := Z 6 0 2 (V (U p354)) (V (U p684))
lemma p686 : Aug 4 4 7 3 2 8 5 := Z 5 1 2 (V (U p683)) p685
lemma p687 : Aug 3 4 4 1 5 2 4 := Z 4 0 1 (V (U p172)) (V (U p95))
lemma p688 : Aug 4 4 4 2 3 4 4 := Z 4 0 2 (V (U p540)) (V (U p436))
lemma p689 : Aug 4 4 7 3 5 8 3 := Z 3 1 2 (V (U p687)) p688
lemma p690 : Aug 4 7 8 6 7 8 5 := Z 5 3 3 (V p686) (V p689)
lemma p691 : Aug 3 4 5 1 8 4 2 := Z 2 0 1 (V (U p672)) (V (U p568))
lemma p692 : Aug 2 4 4 0 2 3 4 := Z 4 0 0 (V p276) (V p151)
lemma p693 : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U p692)) (U (V (U p346)))
lemma p694 : Aug 4 5 7 2 12 3 7 := Z 7 1 1 (V (U p691)) (V p693)
lemma p695 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V p83) (V p83)
lemma p696 : Aug 3 4 5 1 7 6 1 := Z 1 0 1 (V (U p695)) (V (U p181))
lemma p697 : Aug 4 4 5 4 3 4 2 := Z 2 2 2 (V (U p436)) (V (U p93))
lemma p698 : Aug 4 5 7 5 9 3 3 := Z 3 1 4 (V (U p696)) (V p697)
lemma p699 : Aug 5 7 8 7 6 10 7 := Z 7 2 5 (V (U p694)) (V (U p698))
lemma p700 : Aug 7 8 9 13 18 12 0 := Z 0 6 7 (V (U p690)) (V (U p699))
lemma p701 : Aug 7 9 15 25 32 0 0 := Z 0 12 13 (V (U p678)) (V p700)
lemma p702 : Aug 3 4 4 1 5 1 5 := Z 5 0 1 (V (U p264)) (V (U p326))
lemma p703 : Aug 4 4 7 3 3 10 3 := Z 3 1 2 (V (U p702)) (V p183)
lemma p704 : Aug 3 4 4 2 2 2 4 := Z 4 1 1 (V (U p326)) (V (U p326))
lemma p705 : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U p673)) (U (V (U p704)))
lemma p706 : Aug 4 5 7 3 12 3 5 := Z 5 1 2 (V (U p696)) (V p705)
lemma p707 : Aug 4 7 9 6 22 8 0 := Z 0 3 3 (V (U p703)) (V p706)
lemma p708 : Aug 4 5 7 3 4 8 6 := Z 6 1 2 (V (U p691)) (V p368)
lemma p709 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V p289) p289
lemma p710 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U p83)) p709
lemma p711 : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U p710)) (V p412)
lemma p712 : Aug 2 4 5 2 7 2 0 := Z 0 1 1 (V (U p6)) (V p326)
lemma p713 : Aug 4 5 5 3 6 2 6 := Z 6 2 1 (V (U p712)) (V (U p691))
lemma p714 : Aug 5 5 7 4 3 13 5 := Z 5 1 3 (V (U p711)) (V (U p713))
lemma p715 : Aug 5 7 9 7 21 11 0 := Z 0 3 4 (V (U p708)) (V (U p714))
lemma p716 : Aug 7 9 9 13 19 0 15 := Z 15 6 7 (V (U p707)) (V (U p715))
lemma p717 : Aug 4 4 4 2 3 3 5 := Z 5 1 1 (U (V (U p99))) (V (U p99))
lemma p718 : Aug 4 4 8 4 6 10 1 := Z 1 2 2 (V p717) (V p717)
lemma p719 : Aug 4 5 8 6 9 4 2 := Z 2 2 4 (V p705) (V p697)
lemma p720 : Aug 4 8 9 10 19 3 0 := Z 0 4 6 (V (U p718)) (V p719)
lemma p721 : Aug 4 5 8 4 5 8 5 := Z 5 2 2 (V p368) (V p675)
lemma p722 : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U p695)) (V (U p386))
lemma p723 : Aug 4 5 5 0 10 2 10 := Z 10 0 0 (V (U p277)) (V (U p722))
lemma p724 : Aug 2 4 5 3 4 0 1 := Z 1 1 2 (V p98) (V p43)
lemma p725 : Aug 4 5 5 5 5 2 2 := Z 2 3 2 (V (U p724)) (V (U p570))
lemma p726 : Aug 5 5 8 5 4 12 5 := Z 5 0 5 (V (U p723)) (V (U p725))
lemma p727 : Aug 5 8 9 9 20 10 0 := Z 0 4 5 (V (U p721)) (V (U p726))
lemma p728 : Aug 8 9 9 19 13 0 10 := Z 10 10 9 (V (U p720)) (V (U p727))
lemma p729 : Aug 9 9 15 32 0 25 0 := Z 0 13 19 (V (U p716)) (V (U p728))
lemma p730 : Aug 9 15 16 57 0 0 0 := Z 0 25 32 (V (U p701)) (V p729)
lemma p731 : Aug 4 4 9 4 10 11 0 := Z 0 2 2 (V (U p183)) p705
lemma p732 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 (V (U p176)) (V (U p702))
lemma p733 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V p276) (V p84)
lemma p734 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U p733) (U p318)
lemma p735 : Aug 4 5 9 3 18 12 0 := Z 0 1 2 (V (U p732)) (V p734)
lemma p736 : Aug 4 9 9 7 28 0 8 := Z 8 4 3 (V p731) (V p735)
lemma p737 : Aug 4 5 5 3 6 3 5 := Z 5 1 2 (V (U p217)) (V (U p543))
lemma p738 : Aug 4 5 9 6 11 8 0 := Z 0 3 3 (V (U p651)) (V p737)
lemma p739 : Aug 2 4 5 0 11 2 2 := Z 2 0 0 (V (U p151)) (V p567)
lemma p740 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U p59)) p60
lemma p741 : Aug 2 3 4 0 3 6 0 := Z 0 0 0 (V p740) (V (U p263))
lemma p742 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U p741)) (V (U p487))
lemma p743 : Aug 4 5 5 0 5 5 11 := Z 11 0 0 (V (U p739)) (V (U p742))
lemma p744 : Aug 2 5 5 2 10 0 2 := Z 2 0 2 (V (U p301)) (V p583)
lemma p745 : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U p83)) (V p10)
lemma p746 : Aug 3 5 5 3 9 0 3 := Z 3 1 2 (V (U p745)) (V (U p669))
lemma p747 : Aug 5 5 5 5 0 5 7 := Z 7 2 3 (V (U p744)) (V (U p746))
lemma p748 : Aug 5 5 9 5 12 16 0 := Z 0 0 5 (V (U p743)) (U (V (U p747)))
lemma p749 : Aug 5 9 9 11 24 0 6 := Z 6 6 5 (V (U p738)) (V (U p748))
lemma p750 : Aug 9 9 9 18 0 14 17 := Z 17 7 11 (V (U p736)) (V (U p749))
lemma p751 : Aug 1 3 5 0 7 3 0 := matrix_leaf (by decide)
lemma p752 : Aug 3 5 5 1 10 1 6 := Z 6 0 1 (V (U p751)) (V p696)
lemma p753 : Aug 5 5 5 2 1 9 10 := Y 9 1 1 (U p561) (U p752)
lemma p754 : Aug 5 5 9 3 17 18 0 := Z 0 1 2 (V (U p329)) (U (V (U p753)))
lemma p755 : Aug 5 9 9 6 29 0 15 := Z 15 3 3 (V (U p735)) (V p754)
lemma p756 : Aug 9 9 10 17 0 21 18 := Z 18 6 11 (V (U p755)) (V (U p749))
lemma p757 : Aug 9 9 19 35 0 35 0 := Z 0 18 17 p750 p756
lemma p758 : Aug 9 18 19 70 0 0 0 := Y 0 35 35 p757 p757
lemma p759 : Aug 4 4 5 1 3 8 5 := Z 5 0 1 (V (U p176)) (V (U p687))
lemma p760 : Aug 4 5 6 2 3 8 7 := Z 7 1 1 (V (U p335)) (V p759)
lemma p761 : Aug 5 5 6 3 2 10 8 := Z 8 1 2 (V (U p218)) (V (U p734))
lemma p762 : Aug 5 6 9 5 18 15 0 := Z 0 2 3 (V (U p760)) (V (U p761))
lemma p763 : Aug 2 4 6 1 10 0 3 := Z 3 0 1 (V p264) (V p95)
lemma p764 : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U p702)) (V (U p687))
lemma p765 : Aug 4 6 6 3 3 7 8 := Z 8 1 2 (V (U p763)) (V p764)
lemma p766 : Aug 2 5 6 1 13 1 3 := Z 3 0 1 (V p304) (V p219)
lemma p767 : Aug 4 5 6 2 12 2 6 := Z 6 1 1 (V (U p696)) (V (U p696))
lemma p768 : Aug 5 6 6 3 3 9 11 := Z 11 1 2 (V (U p766)) (V (U p767))
lemma p769 : Aug 6 6 9 6 17 18 0 := Z 0 3 3 (U (V (U p765))) (V (U p768))
lemma p770 : Aug 6 9 11 11 33 0 12 := Z 12 5 6 (V (U p762)) (V (U p769))
lemma p771 : Aug 9 11 12 22 0 24 22 := Z 22 11 11 (V (U p770)) (V (U p770))
lemma p772 : Aug 6 9 12 12 36 0 11 := Z 11 6 6 (V (U p769)) (V (U p769))
lemma p773 : Aug 9 12 12 24 0 22 24 := Z 24 12 12 (V (U p772)) (V (U p772))
lemma p774 : Aug 9 12 23 46 0 46 0 := Z 0 22 24 (V p771) (V p773)
lemma p775 : Aug 9 23 24 92 0 0 0 := Z 0 46 46 (V p774) (V p774)
lemma p776 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U p259)) (V (U p354))
lemma p777 : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V p175) (V p98)
lemma p778 : Aug 4 4 4 2 1 5 5 := Z 5 1 1 (V (U p777)) (V (U p99))
lemma p779 : Aug 4 4 8 2 2 13 5 := Z 5 0 2 (V p776) p778
lemma p780 : Aug 4 8 8 4 4 10 11 := Z 11 2 2 (V p779) (V p779)
lemma p781 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 p143 p68
lemma p782 : Aug 2 4 4 0 4 3 3 := Z 3 0 0 (V p781) (V p97)
lemma p783 : Aug 3 4 4 0 4 4 5 := Z 5 0 0 (V (U p172)) (V (U p172))
lemma p784 : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U p782)) (V (U p783))
lemma p785 : Aug 2 4 4 0 0 4 4 := Z 4 0 0 (V p276) (V p276)
lemma p786 : Aug 2 3 4 0 8 0 2 := Z 2 0 0 (V (U p171)) (V (U p171))
lemma p787 : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U p786)) (V (U p786))
lemma p788 : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U p785)) (V (U p787))
lemma p789 : Aug 4 5 8 0 19 4 8 := Z 8 0 0 (V p784) (V (U p788))
lemma p790 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V p298) (V p298)
lemma p791 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U p790) (U p362)
lemma p792 : Aug 4 5 8 4 15 0 5 := Z 5 2 2 (V (U p712)) p791
lemma p793 : Aug 5 8 8 4 4 13 15 := Z 15 0 4 (V (U p789)) (V (U p792))
lemma p794 : Aug 8 8 9 8 24 25 0 := Z 0 4 4 (U (V (U p780))) (V (U p793))
lemma p795 : Aug 8 9 16 16 50 0 16 := Z 16 8 8 (V (U p794)) (V (U p794))
lemma p796 : Aug 9 16 16 32 0 32 34 := Z 34 16 16 (V (U p795)) (V (U p795))
lemma p797 : Aug 9 16 32 64 0 68 0 := Z 0 32 32 (V p796) (V p796)
lemma p798 : Aug 4 5 8 2 16 2 7 := Z 7 1 1 (V p693) (V p693)
lemma p799 : Aug 4 8 9 4 29 12 0 := Z 0 2 2 (V (U p779)) (V p798)
lemma p800 : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U p354)) (V (U p355))
lemma p801 : Aug 4 5 8 2 3 14 6 := Z 6 0 2 (V p800) (V p319)
lemma p802 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 (V p263) (V p263)
lemma p803 : Aug 2 4 5 0 0 5 4 := Z 4 0 0 (V p276) (V p802)
lemma p804 : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V p626) (V p672)
lemma p805 : Aug 2 5 8 0 5 6 5 := Z 5 0 0 (V p803) (V p804)
lemma p806 : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U p62)) (V p490)
lemma p807 : Aug 3 5 8 3 2 8 4 := Z 4 1 2 (V p318) (V p806)
lemma p808 : Aug 5 5 8 3 2 14 9 := X 2 0 3 p805 p807
lemma p809 : Aug 5 8 9 5 28 15 0 := Z 0 2 3 (V (U p801)) (V (U p808))
lemma p810 : Aug 8 9 9 9 27 0 24 := Z 24 4 5 (V (U p799)) (V (U p809))
lemma p811 : Aug 9 9 16 18 0 48 18 := Z 18 9 9 (V (U p810)) (V (U p810))
lemma p812 : Aug 9 16 17 34 0 34 32 := Z 32 16 18 (V (U p795)) (V p811)
lemma p813 : Aug 9 17 32 68 0 64 0 := Z 0 34 34 (V p812) (V p812)
lemma p814 : Aug 9 32 33 132 0 0 0 := Z 0 64 68 (V p797) (V p813)
lemma p815 : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U p777)) (V p776)
lemma p816 : Aug 4 4 5 1 7 9 1 := Z 1 0 1 (V (U p692)) (V (U p346))
lemma p817 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U p277)) (V p816)
lemma p818 : Aug 4 6 9 2 23 15 0 := Z 0 1 1 (V (U p815)) (V p817)
lemma p819 : Aug 3 4 6 0 8 3 6 := Z 6 0 0 (V p386) (V p391)
lemma p820 : Aug 4 4 6 2 0 6 8 := Z 8 1 1 (V (U p379)) (V (U p379))
lemma p821 : Aug 4 6 7 2 3 14 6 := Z 6 0 2 (V (U p819)) (V p820)
lemma p822 : Aug 3 5 6 1 16 0 5 := Z 5 0 1 (V (U p292)) (V (U p412))
lemma p823 : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (V (U p709)) (V (U p709))
lemma p824 : Aug 3 4 5 0 6 8 2 := Z 2 0 0 (V (U p695)) (V p823)
lemma p825 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V p26) (V p26)
lemma p826 : Aug 3 4 5 2 4 7 0 := Z 0 2 0 (V (U p825)) (V p823)
lemma p827 : Aug 4 5 6 2 15 2 4 := Z 4 0 2 (V (U p824)) (V (U p826))
lemma p828 : Aug 5 6 7 3 2 9 14 := Z 14 1 2 (V (U p822)) (V (U p827))
lemma p829 : Aug 6 7 9 5 23 20 0 := Z 0 2 3 (V (U p821)) (V (U p828))
lemma p830 : Aug 6 9 11 7 38 0 18 := Z 18 2 5 (V (U p818)) (V p829)
lemma p831 : Aug 9 11 12 14 0 36 31 := Z 31 7 7 (V (U p830)) (V (U p830))
lemma p832 : Aug 4 6 8 2 2 12 10 := Z 10 1 1 (V p815) (V p815)
lemma p833 : Aug 5 6 8 2 2 18 11 := Z 11 1 1 (V (U p817)) (V (U p817))
lemma p834 : Aug 6 8 9 4 30 21 0 := Z 0 2 2 (V (U p832)) (V (U p833))
lemma p835 : Aug 6 9 12 6 45 0 19 := Z 19 2 4 (V (U p818)) (V p834)
lemma p836 : Aug 9 12 12 12 0 38 39 := Z 39 6 6 (V (U p835)) (V (U p835))
lemma p837 : Aug 9 12 23 26 0 70 24 := Z 24 14 12 (V p831) (V p836)
lemma p838 : Aug 4 5 6 1 2 9 9 := Z 9 0 1 (V (U p392)) (V (U p328))
lemma p839 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U p289)) (V (U p709))
lemma p840 : Aug 3 3 5 1 4 8 0 := Z 0 1 0 (V (U p270)) (V (U p839))
lemma p841 : Aug 3 5 5 1 8 0 8 := Z 8 0 1 (V (U p304)) (V p840)
lemma p842 : Aug 5 5 6 2 1 15 7 := Z 7 1 1 (V (U p841)) (V (U p711))
lemma p843 : Aug 5 6 9 3 24 16 0 := Z 0 1 2 (V (U p838)) (V (U p842))
lemma p844 : Aug 3 4 6 0 12 0 6 := Z 6 0 0 (V p391) (V p391)
lemma p845 : Aug 4 6 6 0 0 12 12 := Z 12 0 0 (V (U p844)) (V (U p844))
lemma p846 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U p785)) (V (U p258))
lemma p847 : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U p277)) (V p846)
lemma p848 : Aug 5 6 6 0 0 15 15 := Z 15 0 0 (V (U p279)) (V (U p847))
lemma p849 : Aug 6 6 9 0 27 27 0 := Z 0 0 0 (V (U p845)) (V (U p848))
lemma p850 : Aug 6 9 11 3 43 0 24 := Z 24 3 0 (V (U p843)) (V p849)
lemma p851 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma p852 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U p25)) (V p9)
lemma p853 : Aug 2 3 4 0 5 5 0 := Z 0 0 0 (V (U p851)) (V p852)
lemma p854 : Aug 3 4 4 1 8 0 4 := Z 4 0 1 (V (U p853)) (V (U p95))
lemma p855 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U p515) (U p176)
lemma p856 : Aug 4 4 7 1 1 10 8 := Z 8 1 0 (V (U p854)) p855
lemma p857 : Aug 3 3 4 0 0 4 6 := Z 6 0 0 (V (U p290)) (V (U p290))
lemma p858 : Aug 3 4 5 0 8 9 0 := Z 0 0 0 (V (U p802)) (V (U p857))
lemma p859 : Aug 4 5 7 1 18 1 7 := Z 7 0 1 (V (U p858)) (V (U p816))
lemma p860 : Aug 4 7 9 2 28 15 0 := Z 0 1 1 (V (U p856)) (V p859)
lemma p861 : Aug 3 4 7 0 10 3 6 := Z 6 0 0 (V p391) p665
lemma p862 : Aug 4 4 4 0 0 6 10 := Z 10 0 0 (V (U p377)) (V (U p377))
lemma p863 : Aug 4 4 7 1 0 9 9 := Z 9 1 0 (V (U p379)) p862
lemma p864 : Aug 4 7 7 1 3 9 15 := Y 9 0 1 (U p861) p863
lemma p865 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U p282)) (V (U p179))
lemma p866 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U p298)) (V (U p865))
lemma p867 : Aug 3 5 7 2 17 0 4 := Z 4 1 1 (V (U p412)) (V p866)
lemma p868 : Aug 5 7 7 3 1 11 16 := Z 16 2 1 (V (U p867)) (V (U p859))
lemma p869 : Aug 7 7 9 4 25 26 0 := Z 0 1 3 (V (U p864)) (U (V (U p868)))
lemma p870 : Aug 7 9 11 6 40 0 24 := Z 24 2 4 (V (U p860)) (V p869)
lemma p871 : Aug 9 11 13 9 0 48 37 := Z 37 3 6 (V (U p850)) (V (U p870))
lemma p872 : Aug 4 9 12 4 46 0 13 := Z 13 2 2 (V p818) (V p818)
lemma p873 : Aug 3 3 6 0 1 5 6 := Z 6 0 0 p291 p839
lemma p874 : Aug 3 3 6 0 0 12 3 := Z 3 0 0 (V p291) (V p291)
lemma p875 : Aug 3 3 6 0 2 12 2 := Z 2 0 0 (V p839) (V p839)
lemma p876 : Aug 3 6 6 0 2 5 12 := Z 12 0 0 (V p874) (V p875)
lemma p877 : Aug 3 6 9 0 3 18 5 := Z 5 0 0 (V p873) (V p876)
lemma p878 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V p291) (V p180)
lemma p879 : Aug 3 6 6 0 2 6 11 := Z 11 0 0 (V p878) (V p878)
lemma p880 : Aug 3 6 9 0 3 9 11 := Z 11 0 0 (V p878) p879
lemma p881 : Aug 3 5 6 3 0 6 4 := Z 4 1 2 (V (U p317)) (V p806)
lemma p882 : Aug 3 6 9 3 0 10 6 := Z 6 0 3 (V p262) (V p881)
lemma p883 : Aug 6 6 9 3 0 19 17 := X 0 0 3 p880 p882
lemma p884 : Aug 6 9 9 3 37 0 22 := Y 0 0 3 (U p877) (U p883)
lemma p885 : Aug 9 9 12 6 0 44 34 := Z 34 3 3 (V (U p884)) (V (U p884))
lemma p886 : Aug 9 12 13 10 0 47 40 := Z 40 4 6 (V (U p872)) (V p885)
lemma p887 : Aug 9 13 23 19 0 77 38 := Z 38 9 10 (V p871) (V p886)
lemma p888 : Aug 9 23 25 45 0 62 51 := Z 51 26 19 (V p837) (V p887)
lemma p889 : Aug 3 4 5 1 6 3 4 := Z 4 1 0 (V (U p95)) (V p487)
lemma p890 : Aug 4 5 7 2 3 13 5 := Z 5 1 1 (V (U p889)) (V p380)
lemma p891 : Aug 3 5 5 2 11 1 3 := Z 3 1 1 (V (U p219)) (V (U p840))
lemma p892 : Aug 2 4 5 0 8 6 0 := Z 0 0 0 (V (U p276)) (V p373)
lemma p893 : Aug 4 5 5 1 12 1 7 := Z 7 0 1 (V (U p892)) (V (U p696))
lemma p894 : Aug 5 5 7 3 2 10 10 := Z 10 2 1 (V (U p891)) (V (U p893))
lemma p895 : Aug 5 7 9 5 23 15 0 := Z 0 2 3 (V (U p890)) (V (U p894))
lemma p896 : Aug 7 9 11 10 35 0 18 := Z 18 5 5 (V (U p895)) (V (U p829))
lemma p897 : Aug 9 11 13 17 0 36 28 := Z 28 7 10 (V (U p830)) (V (U p896))
lemma p898 : Aug 3 4 6 1 11 1 4 := Z 4 1 0 (V (U p95)) p355
lemma p899 : Aug 4 6 7 2 2 10 10 := Z 10 1 1 (V (U p898)) (V p815)
lemma p900 : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V p745) (V p277)
lemma p901 : Aug 2 4 5 0 7 4 2 := Z 2 0 0 (V p626) (V p172)
lemma p902 : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V p304) (V p901)
lemma p903 : Aug 4 5 7 1 15 2 8 := X 15 0 1 p902 p900
lemma p904 : Aug 5 6 7 2 2 14 12 := Y 14 1 1 (U p900) (U p903)
lemma p905 : Aug 6 7 9 4 24 22 0 := Z 0 2 2 (V (U p899)) (V (U p904))
lemma p906 : Aug 7 9 12 9 42 0 19 := Z 19 4 5 (V (U p905)) (V (U p829))
lemma p907 : Aug 9 12 13 15 0 38 36 := Z 36 6 9 (V (U p835)) (V (U p906))
lemma p908 : Aug 9 13 23 32 0 64 21 := Z 21 17 15 (V p897) (V p907)
lemma p909 : Aug 9 23 26 51 0 59 45 := Z 45 19 32 (V p887) (V p908)
lemma p910 : Aug 9 23 51 96 0 121 0 := Z 0 45 51 p888 p909
lemma p911 : Aug 9 12 14 18 0 38 33 := Z 33 9 9 (V (U p906)) (V (U p906))
lemma p912 : Aug 3 4 7 0 14 0 6 := Z 6 0 0 (V p391) p265
lemma p913 : Aug 4 4 7 5 1 9 1 := Z 1 3 2 (V (U p396)) (V p685)
lemma p914 : Aug 4 7 7 5 1 7 9 := Z 9 0 5 (V (U p912)) (V p913)
lemma p915 : Aug 2 5 7 1 16 1 3 := Z 3 0 1 (V p304) (V p217)
lemma p916 : Aug 3 5 5 0 10 2 7 := X 10 0 0 p51 p303
lemma p917 : Aug 5 5 7 0 4 17 10 := Z 10 0 0 (V (U p916)) (V (U p723))
lemma p918 : Aug 5 7 7 1 5 13 16 := Z 16 1 0 (V (U p915)) (V p917)
lemma p919 : Aug 7 7 9 6 22 23 0 := Z 0 5 1 (U (V (U p914))) (V (U p918))
lemma p920 : Aug 7 9 13 11 43 0 17 := Z 17 5 6 (V (U p829)) (V (U p919))
lemma p921 : Aug 9 13 14 22 0 34 32 := Z 32 11 11 (V (U p920)) (V (U p920))
lemma p922 : Aug 9 14 25 40 0 65 16 := Z 16 18 22 (V p911) (V p921)
lemma p923 : Aug 4 4 6 2 2 10 4 := Z 4 1 1 (V (U p702)) (V (U p702))
lemma p924 : Aug 4 6 9 4 22 10 0 := Z 0 2 2 (V (U p923)) (V p767)
lemma p925 : Aug 4 6 8 1 1 14 11 := Z 11 0 1 (V p266) (V p815)
lemma p926 : Aug 2 5 8 0 20 0 5 := Z 5 0 0 (V p277) (V p277)
lemma p927 : Aug 2 4 5 0 12 4 0 := Z 0 0 0 (V (U p276)) (V p786)
lemma p928 : Aug 2 5 8 1 19 1 3 := Z 3 0 1 (V p927) (V p217)
lemma p929 : Aug 4 5 8 1 19 1 8 := X 19 0 1 p926 p928
lemma p930 : Aug 5 6 8 1 1 19 13 := Y 19 0 1 (U p926) (U p929)
lemma p931 : Aug 6 8 9 2 33 24 0 := Z 0 1 1 (V (U p925)) (V (U p930))
lemma p932 : Aug 6 9 12 6 43 0 20 := Z 20 4 2 (V (U p924)) (V p931)
lemma p933 : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U p515)) (V (U p702))
lemma p934 : Aug 4 5 9 2 22 12 0 := Z 0 1 1 (V (U p933)) (V p893)
lemma p935 : Aug 4 9 9 6 33 0 8 := Z 8 4 2 (V (U p731)) (V p934)
lemma p936 : Aug 4 4 8 0 0 12 10 := Z 10 0 0 p862 p862
lemma p937 : Aug 2 4 8 0 12 0 5 := Z 5 0 0 p515 p515
lemma p938 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 p665 p265
lemma p939 : Aug 4 5 8 0 3 12 11 := Y 12 0 0 (U p937) (U p938)
lemma p940 : Aug 4 8 9 0 3 21 12 := Z 12 0 0 (V p936) (V p939)
lemma p941 : Aug 3 3 4 0 0 8 3 := Z 3 0 0 (V (U p282)) (V (U p282))
lemma p942 : Aug 3 4 5 0 12 6 0 := Z 0 0 0 (V (U p802)) (V (U p941))
lemma p943 : Aug 3 5 8 1 22 0 5 := Z 5 0 1 (V p942) (V p866)
lemma p944 : Aug 4 5 6 0 12 0 12 := Z 12 0 0 (V (U p942)) (V (U p942))
lemma p945 : Aug 4 5 6 2 10 0 9 := Z 9 1 1 (V (U p866)) (V (U p866))
lemma p946 : Aug 5 6 8 2 0 21 10 := Z 10 0 2 (V (U p944)) (V (U p945))
lemma p947 : Aug 5 8 9 3 0 15 20 := Z 20 1 2 (V (U p943)) (V p946)
lemma p948 : Aug 8 9 9 3 36 0 32 := Y 0 0 3 (U p940) (U p947)
lemma p949 : Aug 9 9 12 9 0 40 30 := Z 30 6 3 (V (U p935)) (V (U p948))
lemma p950 : Aug 9 12 15 15 0 50 34 := Z 34 6 9 (V (U p932)) (V p949)
lemma p951 : Aug 3 3 6 0 0 6 6 := Z 6 0 0 p291 p291
lemma p952 : Aug 3 4 6 0 2 6 7 := Z 7 0 0 (V p865) (V p865)
lemma p953 : Aug 3 6 7 0 2 13 6 := Z 6 0 0 (V p951) (V p952)
lemma p954 : Aug 3 6 13 0 4 24 6 := Z 6 0 0 (V p879) p953
lemma p955 : Aug 2 2 4 1 0 3 1 := Z 1 0 1 p143 p4
lemma p956 : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V p276) (V p955)
lemma p957 : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U p956)) (V (U p855))
lemma p958 : Aug 4 6 6 1 19 0 9 := Z 9 0 1 (V (U p516)) (V (U p957))
lemma p959 : Aug 6 6 13 4 0 28 16 := Z 16 1 3 (V (U p958)) p883
lemma p960 : Aug 6 9 13 4 52 0 22 := Y 0 0 4 (U p954) (U p959)
lemma p961 : Aug 2 2 3 0 0 6 0 := Z 0 0 0 (V (U p170)) (V p60)
lemma p962 : Aug 2 3 4 0 9 2 0 := Z 0 0 0 (V (U p263)) (V (U p961))
lemma p963 : Aug 3 4 4 0 4 0 9 := Z 9 0 0 (V (U p962)) (V (U p962))
lemma p964 : Aug 4 4 6 0 0 18 4 := Z 4 0 0 (V (U p963)) (V (U p963))
lemma p965 : Aug 1 2 3 0 6 0 0 := matrix_leaf (by decide)
lemma p966 : Aug 2 3 3 0 0 0 6 := Z 6 0 0 (V (U p965)) (V p961)
lemma p967 : Aug 3 3 4 0 3 9 0 := Z 0 0 0 (V (U p966)) (V (U p288))
lemma p968 : Aug 3 4 5 0 5 0 9 := Z 9 0 0 (V (U p962)) (V p967)
lemma p969 : Aug 4 5 6 0 0 18 5 := Z 5 0 0 (V (U p968)) (V (U p968))
lemma p970 : Aug 4 6 9 0 0 9 18 := Z 18 0 0 (V p964) (V p969)
lemma p971 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U p151)) (V (U p492))
lemma p972 : Aug 4 4 4 0 2 4 10 := Z 10 0 0 (V (U p971)) (V (U p971))
lemma p973 : Aug 4 4 7 0 2 19 4 := Z 4 0 0 (V (U p963)) (V p972)
lemma p974 : Aug 2 2 4 2 0 2 0 := Z 0 1 1 p4 p4
lemma p975 : Aug 2 4 4 2 8 0 0 := Z 0 0 2 (V (U p492)) (V (U p974))
lemma p976 : Aug 3 4 4 1 9 1 2 := Z 2 0 1 (V (U p741)) (V (U p84))
lemma p977 : Aug 4 4 5 3 1 2 7 := Z 7 2 1 (V (U p975)) (V (U p976))
lemma p978 : Aug 4 5 7 3 1 16 2 := Z 2 0 3 (V (U p968)) (V p977)
lemma p979 : Aug 4 7 9 3 3 6 16 := Z 16 0 3 (V p973) (V p978)
lemma p980 : Aug 4 9 13 3 3 34 6 := Z 6 0 3 (V p970) (V p979)
lemma p981 : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V p60) (V p60)
lemma p982 : Aug 2 4 4 0 0 0 8 := Z 8 0 0 (V p981) (V p981)
lemma p983 : Aug 4 4 5 0 6 14 0 := Z 0 0 0 (V (U p982)) (V (U p258))
lemma p984 : Aug 4 5 5 2 14 0 4 := Z 4 0 2 (V (U p63)) (V (U p826))
lemma p985 : Aug 4 5 9 2 28 0 4 := Z 4 0 2 (V (U p983)) p984
lemma p986 : Aug 3 5 5 0 5 3 9 := Z 9 0 0 (V (U p304)) (V p322)
lemma p987 : Aug 3 5 9 0 13 3 9 := Z 9 0 0 (V p858) p986
lemma p988 : Aug 4 5 6 0 21 0 6 := Z 6 0 0 (V (U p63)) (V (U p983))
lemma p989 : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U p981)) (V p62)
lemma p990 : Aug 2 5 6 0 21 0 3 := Z 3 0 0 (V (U p601)) (V p989)
lemma p991 : Aug 1 5 6 1 20 0 0 := matrix_leaf (by decide)
lemma p992 : Aug 3 5 6 1 20 0 3 := X 20 1 0 p991 p990
lemma p993 : Aug 5 5 6 1 0 20 6 := Y 20 0 1 (U p990) (U p992)
lemma p994 : Aug 5 6 9 1 0 12 20 := Z 20 0 1 (V (U p988)) (V p993)
lemma p995 : Aug 5 9 9 1 3 12 29 := Y 12 0 1 (U p987) p994
lemma p996 : Aug 5 9 13 3 3 16 27 := Z 27 2 1 (V (U p985)) p995
lemma p997 : Aug 9 9 13 6 0 50 33 := X 0 3 3 p980 p996
lemma p998 : Aug 9 13 15 10 0 55 46 := Z 46 4 6 (V (U p960)) (V p997)
lemma p999 : Aug 9 15 25 25 0 80 40 := Z 40 15 10 (V p950) (V p998)
lemma p1000 : Aug 9 25 29 65 0 56 40 := Z 40 40 25 (V p922) (V p999)
lemma p1001 : Aug 4 4 7 3 2 11 3 := Z 3 1 2 (V (U p702)) (V p685)
lemma p1002 : Aug 4 7 7 3 2 9 11 := Z 11 0 3 (V (U p912)) (V p1001)
lemma p1003 : Aug 3 4 5 0 7 6 3 := Z 3 0 0 (V (U p672)) (V (U p487))
lemma p1004 : Aug 3 5 7 0 16 3 6 := Z 6 0 0 (V (U p292)) (V p1003)
lemma p1005 : Aug 3 4 5 2 8 4 0 := Z 0 0 2 (V (U p695)) (V (U p490))
lemma p1006 : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U p1005)) (V p846)
lemma p1007 : Aug 5 7 7 2 3 14 14 := Z 14 0 2 (V (U p1004)) (V (U p1006))
lemma p1008 : Aug 7 7 9 5 23 25 0 := Z 0 3 2 (V (U p1002)) (V (U p1007))
lemma p1009 : Aug 7 9 13 9 47 0 19 := Z 19 4 5 (V (U p905)) (V (U p1008))
lemma p1010 : Aug 9 13 14 18 0 38 38 := Z 38 9 9 (V (U p1009)) (V (U p1009))
lemma p1011 : Aug 9 14 26 36 0 76 20 := Z 20 18 18 (V p1010) (V p1010)
lemma p1012 : Aug 9 15 26 20 0 92 45 := Z 45 10 10 (V p998) (V p998)
lemma p1013 : Aug 9 26 29 56 0 65 56 := Z 56 36 20 (V p1011) (V p1012)
lemma p1014 : Aug 9 29 51 121 0 96 0 := Z 0 65 56 (V p1000) (V p1013)
lemma p1015 : Aug 9 51 52 217 0 0 0 := Z 0 96 121 (V p910) (V p1014)
lemma p1016 : Aug 8 9 12 4 48 0 31 := Z 31 2 2 (V (U p931)) (V (U p931))
lemma p1017 : Aug 2 4 7 0 0 7 4 := Z 4 0 0 (V p802) p785
lemma p1018 : Aug 2 4 7 1 0 6 3 := Z 3 0 1 (V p802) p956
lemma p1019 : Aug 2 7 8 1 0 7 6 := Z 6 0 1 (V p1017) (V p1018)
lemma p1020 : Aug 2 8 14 2 0 12 6 := Z 6 1 1 (V p1019) (V p1019)
lemma p1021 : Aug 4 7 8 0 28 0 14 := Z 14 0 0 (V p261) (V p261)
lemma p1022 : Aug 4 7 14 0 49 0 14 := Z 14 0 0 (V p267) p1021
lemma p1023 : Aug 2 4 6 0 12 0 4 := Z 4 0 0 (V p264) (V p264)
lemma p1024 : Aug 2 4 7 0 14 7 0 := Z 0 0 0 (V p62) (V p259)
lemma p1025 : Aug 2 7 8 0 28 0 7 := Z 7 0 0 (V p1024) (V p1024)
lemma p1026 : Aug 2 7 14 0 49 0 7 := Z 7 0 0 (V p518) p1025
lemma p1027 : Aug 2 3 7 0 12 6 0 := Z 0 0 0 (V p290) p264
lemma p1028 : Aug 2 4 7 0 9 6 2 := Z 2 0 0 (V p672) (V p540)
lemma p1029 : Aug 2 7 7 0 21 2 6 := Z 6 0 0 (V p1027) (V p1028)
lemma p1030 : Aug 2 4 7 0 16 6 0 := Z 0 0 0 (V p62) (V p377)
lemma p1031 : Aug 2 7 7 0 28 0 6 := Z 6 0 0 (V p1027) (V p1030)
lemma p1032 : Aug 2 7 14 0 49 2 6 := Z 6 0 0 p1029 p1031
lemma p1033 : Aug 4 7 14 0 49 2 13 := X 49 0 0 p1026 p1032
lemma p1034 : Aug 7 8 14 0 2 49 27 := Y 49 0 0 (U p1022) (U p1033)
lemma p1035 : Aug 8 9 14 2 61 0 33 := Y 0 2 0 (U p1020) (U p1034)
lemma p1036 : Aug 8 9 26 6 109 0 29 := Z 29 4 2 p1016 p1035
lemma p1037 : Aug 4 4 7 0 2 12 8 := Z 8 0 0 (V (U p355)) p776
lemma p1038 : Aug 4 4 7 2 1 10 6 := Z 6 0 2 (V (U p265)) p685
lemma p1039 : Aug 4 7 8 2 3 14 10 := Z 10 0 2 (V p1037) (V p1038)
lemma p1040 : Aug 5 7 8 3 2 16 13 := Z 13 1 2 (V (U p903)) (V (U p1006))
lemma p1041 : Aug 7 8 9 5 30 23 0 := Z 0 2 3 (V (U p1039)) (V (U p1040))
lemma p1042 : Aug 8 9 13 7 47 0 28 := Z 28 2 5 (V (U p931)) (V (U p1041))
lemma p1043 : Aug 8 9 26 14 94 0 21 := Z 21 7 7 p1042 p1042
lemma p1044 : Aug 8 9 52 20 203 0 15 := Z 15 6 14 p1036 p1043
lemma p1045 : Aug 8 9 27 9 108 0 26 := Z 26 7 2 p1042 p1035
lemma p1046 : Aug 8 9 53 15 217 0 20 := Z 20 6 9 p1036 p1045
lemma p1047 : Aug 8 9 105 35 420 0 0 := Z 0 20 15 p1044 p1046
lemma p1048 : Aug 9 16 105 70 0 385 0 := Y 385 35 35 (U p1047) (U p1047)
lemma p1049 : Aug 9 24 105 105 0 350 0 := Y 350 35 70 (U p1047) p1048
lemma p1050 : Aug 9 48 105 210 0 245 0 := Y 245 105 105 p1049 p1049
lemma p1051 : Aug 9 32 105 140 0 315 0 := Y 315 70 70 p1048 p1048
lemma p1052 : Aug 9 56 105 245 0 210 0 := Y 210 105 140 p1049 p1051
lemma p1053 : Aug 9 104 105 455 0 0 0 := Y 0 210 245 p1050 p1052
lemma p1054 : Aug 2 4 4 1 4 2 2 := Z 2 0 1 (V p97) (V p6)
lemma p1055 : Aug 3 4 4 2 3 2 4 := Z 4 1 1 (V (U p326)) (V (U p422))
lemma p1056 : Aug 4 4 5 3 4 6 2 := Z 2 1 2 (V (U p1054)) (V (U p1055))
lemma p1057 : Aug 4 4 9 5 7 11 0 := Z 0 2 3 (V p717) p1056
lemma p1058 : Aug 2 4 5 2 5 2 1 := Z 1 1 1 (V p6) (V p92)
lemma p1059 : Aug 3 4 5 2 5 4 2 := Z 2 1 1 (V (U p11)) (V (U p580))
lemma p1060 : Aug 4 5 5 4 6 3 3 := Z 3 2 2 (V (U p1058)) (V (U p1059))
lemma p1061 : Aug 4 5 9 7 12 5 0 := Z 0 3 4 (V (U p1056)) p1060
lemma p1062 : Aug 4 9 9 12 23 0 0 := Z 0 5 7 (V (U p1057)) (V p1061)
lemma p1063 : Aug 2 2 2 2 0 0 0 := Z 0 1 1 (V (U p3)) (V (U p3))
lemma p1064 : Aug 2 4 4 3 4 0 0 := Z 0 1 2 (V (U p98)) (V p145)
lemma p1065 : Aug 4 4 4 4 1 2 3 := Z 3 1 3 (V (U p99)) (V (U p1064))
lemma p1066 : Aug 4 4 8 6 3 6 1 := Z 1 2 4 p183 p1065
lemma p1067 : Aug 4 5 8 6 8 6 1 := Z 1 3 3 (V p541) (V p541)
lemma p1068 : Aug 4 8 9 12 11 2 0 := Z 0 6 6 (V p1066) (V p1067)
lemma p1069 : Aug 4 5 8 4 7 8 4 := Z 4 2 2 (V p319) (V p705)
lemma p1070 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U p290)) (V (U p709))
lemma p1071 : Aug 3 4 5 1 4 7 2 := Z 2 1 0 (V (U p84)) (V p1070)
lemma p1072 : Aug 4 5 5 1 12 4 4 := Z 4 0 1 (V (U p804)) (V (U p1071))
lemma p1073 : Aug 5 5 8 7 4 4 6 := Z 6 1 6 (V (U p1072)) (V (U p67))
lemma p1074 : Aug 5 8 9 11 12 10 0 := Z 0 4 7 (V (U p1069)) (V p1073)
lemma p1075 : Aug 8 9 9 23 12 0 0 := Z 0 12 11 (V (U p1068)) (V (U p1074))
lemma p1076 : Aug 9 9 12 35 0 0 0 := Z 0 12 23 (V (U p1062)) (V (U p1075))
lemma p1077 : Aug 2 4 5 1 11 1 1 := Z 1 0 1 (V (U p492)) (V p326)
lemma p1078 : Aug 2 4 4 0 4 0 6 := Z 6 0 0 (V p492) (V p492)
lemma p1079 : Aug 4 4 5 2 2 10 2 := Z 2 0 2 (V (U p1078)) (V (U p704))
lemma p1080 : Aug 4 5 6 3 3 3 9 := Z 9 1 2 (V (U p1077)) (V p1079)
lemma p1081 : Aug 4 5 5 2 9 2 6 := Z 6 1 1 (V (U p217)) (V (U p696))
lemma p1082 : Aug 5 5 6 3 3 9 8 := Z 8 1 2 (V (U p218)) (V (U p1081))
lemma p1083 : Aug 5 6 9 6 12 17 0 := Z 0 3 3 (V (U p1080)) (V (U p1082))
lemma p1084 : Aug 3 4 5 3 4 2 2 := Z 2 1 2 (V (U p95)) (V p173)
lemma p1085 : Aug 4 5 6 5 7 3 2 := Z 2 2 3 (V (U p570)) (V (U p1084))
lemma p1086 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U p10)) p285
lemma p1087 : Aug 3 5 5 1 8 3 5 := Z 5 0 1 (V (U p283)) (V p1086)
lemma p1088 : Aug 3 5 5 6 3 0 0 := Z 0 3 3 (V (U p65)) (V p584)
lemma p1089 : Aug 5 5 6 7 3 5 2 := Z 2 1 6 (V (U p1087)) (V (U p1088))
lemma p1090 : Aug 5 6 9 12 6 4 0 := Z 0 5 7 (V (U p1085)) (V p1089)
lemma p1091 : Aug 6 9 10 18 21 0 0 := Z 0 6 12 (V (U p1083)) (V (U p1090))
lemma p1092 : Aug 4 5 7 4 6 5 5 := Z 5 2 2 (V (U p338)) (V p675)
lemma p1093 : Aug 3 5 5 4 7 0 2 := Z 2 2 2 (V (U p583)) (V (U p669))
lemma p1094 : Aug 5 5 7 6 4 6 5 := Z 5 4 2 (U (V (U p1093))) (V (U p1081))
lemma p1095 : Aug 5 7 9 10 11 10 0 := Z 0 4 6 (V (U p1092)) (V (U p1094))
lemma p1096 : Aug 3 4 5 4 5 0 1 := Z 1 1 3 (V (U p95)) (V p20)
lemma p1097 : Aug 4 5 7 6 5 3 3 := Z 3 4 2 (V (U p1096)) (V p675)
lemma p1098 : Aug 4 5 5 5 5 1 3 := Z 3 1 4 (V (U p217)) (V (U p415))
lemma p1099 : Aug 5 5 7 5 6 7 5 := Z 5 0 5 (V (U p287)) (U (V (U p1098)))
lemma p1100 : Aug 5 7 9 11 10 8 0 := Z 0 6 5 (V (U p1097)) (V (U p1099))
lemma p1101 : Aug 7 9 10 21 18 0 0 := Z 0 10 11 (V (U p1095)) (V (U p1100))
lemma p1102 : Aug 9 10 13 39 0 0 0 := Z 0 18 21 (V (U p1091)) (V (U p1101))
lemma p1103 : Aug 4 4 6 2 6 9 2 := Z 2 0 2 (V (U p665)) (V (U p674))
lemma p1104 : Aug 4 4 6 3 1 8 4 := Z 4 1 2 (V (U p777)) p778
lemma p1105 : Aug 4 6 8 5 7 6 6 := Z 6 2 3 (V p1103) (V p1104)
lemma p1106 : Aug 3 4 5 1 6 8 0 := Z 0 1 0 (V (U p298)) (V (U p1070))
lemma p1107 : Aug 4 5 6 2 11 4 5 := Z 5 1 1 (V (U p889)) (V (U p1106))
lemma p1108 : Aug 4 5 6 5 8 1 3 := Z 3 1 4 (V (U p696)) (V (U p415))
lemma p1109 : Aug 5 6 8 7 5 8 6 := Z 6 2 5 (V (U p1107)) (V (U p1108))
lemma p1110 : Aug 6 8 9 12 14 12 0 := Z 0 5 7 (V (U p1105)) (V (U p1109))
lemma p1111 : Aug 4 4 7 4 1 7 4 := Z 4 2 2 (V (U p367)) p685
lemma p1112 : Aug 4 4 4 4 2 2 2 := Z 2 2 2 (V (U p436)) (V (U p436))
lemma p1113 : Aug 4 4 7 5 4 6 1 := Z 1 1 4 (V (U p687)) p1112
lemma p1114 : Aug 4 7 8 9 5 5 2 := Z 2 4 5 (V p1111) (V p1113)
lemma p1115 : Aug 4 5 7 2 15 2 6 := Z 6 1 1 (V (U p696)) (V (U p816))
lemma p1116 : Aug 3 4 5 1 3 4 5 := Z 5 0 1 (V (U p62)) (V p327)
lemma p1117 : Aug 4 5 7 3 14 7 1 := Z 1 1 2 (V (U p1116)) (V (U p1079))
lemma p1118 : Aug 5 7 8 5 9 7 12 := Z 12 2 3 (V (U p1115)) (V (U p1117))
lemma p1119 : Aug 7 8 9 14 12 14 0 := Z 0 9 5 (V (U p1114)) (V (U p1118))
lemma p1120 : Aug 8 9 13 26 26 0 0 := Z 0 12 14 (V (U p1110)) (V (U p1119))
lemma p1121 : Aug 9 13 16 52 0 0 0 := Z 0 26 26 (V (U p1120)) (V (U p1120))
lemma p1122 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma p1123 : Aug 3 4 5 1 11 3 1 := X 11 0 1 p1122 p1077
lemma p1124 : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U p927)) (V (U p1123))
lemma p1125 : Aug 4 5 9 2 17 16 0 := Z 0 1 1 (V (U p933)) (V p1124)
lemma p1126 : Aug 4 5 5 0 5 6 10 := Z 10 0 0 (V (U p324)) (V (U p722))
lemma p1127 : Aug 2 5 5 3 10 0 0 := Z 0 0 3 (V (U p601)) (V p65)
lemma p1128 : Aug 3 5 5 2 11 0 4 := Z 4 1 1 (V (U p745)) (V (U p412))
lemma p1129 : Aug 5 5 5 5 0 4 8 := Z 8 3 2 (V (U p1127)) (V (U p1128))
lemma p1130 : Aug 5 5 9 5 14 14 0 := Z 0 0 5 (V (U p1126)) (U (V (U p1129)))
lemma p1131 : Aug 5 9 9 7 30 0 12 := Z 12 2 5 (V (U p1125)) (V p1130)
lemma p1132 : Aug 4 4 5 3 3 4 4 := Z 4 1 2 (V (U p99)) (V (U p428))
lemma p1133 : Aug 4 5 9 6 10 9 0 := Z 0 3 3 (V (U p1132)) (V p737)
lemma p1134 : Aug 5 5 5 5 0 6 6 := Z 6 1 4 (V (U p561)) (V (U p1093))
lemma p1135 : Aug 5 5 9 5 11 17 0 := Z 0 0 5 (V (U p743)) (V (U p1134))
lemma p1136 : Aug 5 9 9 11 26 0 5 := Z 5 6 5 (V (U p1133)) (V (U p1135))
lemma p1137 : Aug 9 9 10 18 0 17 19 := Z 19 7 11 (V (U p1131)) (V (U p1136))
lemma p1138 : Aug 4 4 6 2 2 7 6 := Z 6 0 2 (V (U p355)) (V (U p156))
lemma p1139 : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U p722)) (V (U p1005))
lemma p1140 : Aug 4 6 9 4 16 14 0 := Z 0 2 2 (V (U p1138)) (V p1139)
lemma p1141 : Aug 3 4 5 2 9 2 1 := Z 1 1 1 (V (U p84)) (V (U p568))
lemma p1142 : Aug 4 5 6 4 4 2 7 := Z 7 2 2 (V (U p1141)) (V (U p1141))
lemma p1143 : Aug 3 5 5 2 6 2 5 := Z 5 0 2 (V (U p316)) (V p669)
lemma p1144 : Aug 5 5 6 4 4 10 4 := Z 4 2 2 (V (U p1143)) (V (U p1143))
lemma p1145 : Aug 5 6 9 8 12 11 0 := Z 0 4 4 (V (U p1142)) (V (U p1144))
lemma p1146 : Aug 6 9 9 12 25 0 8 := Z 8 4 8 (V (U p1140)) (V (U p1145))
lemma p1147 : Aug 9 9 11 19 0 20 18 := Z 18 7 12 (V (U p1131)) (V (U p1146))
lemma p1148 : Aug 9 9 21 37 0 37 0 := Z 0 18 19 p1137 p1147
lemma p1149 : Aug 9 18 21 74 0 0 0 := Y 0 37 37 p1148 p1148
lemma p1150 : Aug 3 4 6 2 10 2 2 := Z 2 1 1 (V (U p327)) (V (U p327))
lemma p1151 : Aug 4 6 6 3 3 6 9 := Z 9 1 2 (V (U p898)) (V (U p1150))
lemma p1152 : Aug 3 5 6 1 15 3 3 := Z 3 0 1 (V (U p302)) (V p1123)
lemma p1153 : Aug 3 5 6 2 14 0 4 := Z 4 1 1 (V (U p412)) (V (U p412))
lemma p1154 : Aug 5 6 6 3 3 7 13 := Z 13 1 2 (V (U p1152)) (V (U p1153))
lemma p1155 : Aug 6 6 9 6 13 22 0 := Z 0 3 3 (V (U p1151)) (V (U p1154))
lemma p1156 : Aug 2 4 6 2 7 2 1 := Z 1 1 1 (V p6) p99
lemma p1157 : Aug 4 4 6 4 4 5 2 := Z 2 1 3 (V (U p687)) (U (V (U p96)))
lemma p1158 : Aug 4 6 6 6 6 3 3 := Z 3 2 4 (V (U p1156)) (V p1157)
lemma p1159 : Aug 3 5 6 3 9 3 2 := Z 2 1 2 (V (U p840)) (V p337)
lemma p1160 : Aug 5 6 6 6 6 4 6 := Z 6 3 3 (V (U p1159)) (V (U p1159))
lemma p1161 : Aug 6 6 9 12 7 9 0 := Z 0 6 6 (V (U p1158)) (V (U p1160))
lemma p1162 : Aug 6 9 12 18 31 0 1 := Z 1 6 12 (V (U p1155)) (V (U p1161))
lemma p1163 : Aug 9 12 12 24 0 21 25 := Z 25 6 18 (V (U p932)) (V (U p1162))
lemma p1164 : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U p264)) (V p327)
lemma p1165 : Aug 4 5 6 2 2 10 6 := Z 6 1 1 (V (U p1164)) (V (U p1164))
lemma p1166 : Aug 5 5 6 2 2 14 7 := Z 7 1 1 (V (U p711)) (V (U p711))
lemma p1167 : Aug 5 6 9 4 24 13 0 := Z 0 2 2 (V (U p1165)) (V (U p1166))
lemma p1168 : Aug 2 3 6 1 0 5 2 := Z 2 0 1 p288 p270
lemma p1169 : Aug 2 4 6 1 0 5 3 := Z 3 0 1 (V p802) (V p298)
lemma p1170 : Aug 2 6 7 2 0 5 4 := Z 4 1 1 (V p1168) (V p1169)
lemma p1171 : Aug 2 3 7 0 7 7 1 := Z 1 0 0 (V p179) p155
lemma p1172 : Aug 2 7 7 0 21 1 7 := Z 7 0 0 (V p1171) (V p1024)
lemma p1173 : Aug 3 7 7 0 21 1 11 := X 21 0 0 p240 p1172
lemma p1174 : Aug 6 7 7 0 21 2 22 := X 21 0 0 p1173 p1173
lemma p1175 : Aug 6 7 9 2 26 26 0 := Z 0 2 0 (V (U p1170)) (V p1174)
lemma p1176 : Aug 6 9 12 6 39 0 22 := Z 22 4 2 (V (U p1167)) (V p1175)
lemma p1177 : Aug 3 4 6 1 7 4 4 := Z 4 0 1 (V (U p172)) p687
lemma p1178 : Aug 4 6 7 3 4 12 5 := Z 5 1 2 (V (U p1177)) (V p820)
lemma p1179 : Aug 3 5 6 3 12 0 3 := Z 3 1 2 (V (U p412)) (V (U p669))
lemma p1180 : Aug 4 5 6 1 14 3 6 := Z 6 0 1 (V (U p1003)) (V (U p1106))
lemma p1181 : Aug 5 6 7 4 3 9 11 := Z 11 3 1 (V (U p1179)) (V (U p1180))
lemma p1182 : Aug 6 7 9 7 21 16 0 := Z 0 3 4 (V (U p1178)) (V (U p1181))
lemma p1183 : Aug 4 6 7 4 4 6 8 := Z 8 2 2 (V (U p1150)) (V p923)
lemma p1184 : Aug 3 5 6 2 8 0 7 := Z 7 1 1 (V p840) (V p840)
lemma p1185 : Aug 4 5 6 2 8 4 7 := Z 7 1 1 (V (U p691)) (V (U p691))
lemma p1186 : Aug 5 6 7 4 4 14 6 := Z 6 2 2 (V (U p1184)) (V (U p1185))
lemma p1187 : Aug 6 7 9 8 20 14 0 := Z 0 4 4 (V (U p1183)) (V (U p1186))
lemma p1188 : Aug 7 9 12 15 30 0 13 := Z 13 7 8 (V (U p1182)) (V (U p1187))
lemma p1189 : Aug 9 12 13 21 0 35 24 := Z 24 6 15 (V (U p1176)) (V (U p1188))
lemma p1190 : Aug 9 12 25 45 0 60 0 := Z 0 24 21 (V p1163) p1189
lemma p1191 : Aug 4 5 6 1 15 1 7 := Z 7 0 1 (V (U p858)) (V (U p696))
lemma p1192 : Aug 5 6 8 2 2 14 14 := Z 14 1 1 (V (U p1191)) (V (U p1191))
lemma p1193 : Aug 6 8 9 4 26 24 0 := Z 0 2 2 (V (U p832)) (V (U p1192))
lemma p1194 : Aug 3 4 4 0 8 2 4 := Z 4 0 0 (V (U p155)) (V (U p155))
lemma p1195 : Aug 4 4 6 2 3 6 6 := Z 6 0 2 (V (U p1194)) (V (U p156))
lemma p1196 : Aug 4 4 6 3 4 5 4 := Z 4 1 2 (V (U p99)) p717
lemma p1197 : Aug 4 6 8 5 7 10 3 := Z 3 2 3 (V p1195) (V p1196)
lemma p1198 : Aug 6 8 9 12 18 9 0 := Z 0 5 7 (V (U p1197)) (V (U p1109))
lemma p1199 : Aug 8 9 12 16 33 0 14 := Z 14 4 12 (V (U p1193)) (V (U p1198))
lemma p1200 : Aug 9 12 16 32 0 28 17 := Z 17 16 16 (V (U p1199)) (V (U p1199))
lemma p1201 : Aug 4 4 7 2 3 8 6 := Z 6 0 2 (V (U p355)) p157
lemma p1202 : Aug 4 7 8 4 6 12 6 := Z 6 2 2 (V p1201) (V p1201)
lemma p1203 : Aug 3 4 4 1 1 3 6 := Z 6 1 0 (V (U p133)) (V p865)
lemma p1204 : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U p692)) (V (U p1203))
lemma p1205 : Aug 4 5 7 3 15 2 4 := Z 4 2 1 (V (U p570)) (V (U p1204))
lemma p1206 : Aug 5 7 8 6 4 8 12 := Z 12 3 3 (V (U p1205)) (V (U p1205))
lemma p1207 : Aug 7 8 9 10 20 18 0 := Z 0 4 6 (V (U p1202)) (V (U p1206))
lemma p1208 : Aug 8 9 13 14 42 0 16 := Z 16 4 10 (V (U p1193)) (V (U p1207))
lemma p1209 : Aug 9 13 16 28 0 32 28 := Z 28 14 14 (V (U p1208)) (V (U p1208))
lemma p1210 : Aug 9 16 25 60 0 45 0 := Z 0 32 28 (V p1200) (V p1209)
lemma p1211 : Aug 9 25 28 105 0 0 0 := Z 0 45 60 (V p1190) (V p1210)
lemma p1212 : Aug 5 5 5 0 0 10 15 := Z 15 0 0 (V (U p305)) (V (U p293))
lemma p1213 : Aug 5 5 9 0 20 25 0 := Z 0 0 0 (V (U p393)) (V (U p1212))
lemma p1214 : Aug 5 5 9 5 13 15 0 := Z 0 0 5 (V (U p1126)) (U (V (U p747)))
lemma p1215 : Aug 5 9 10 5 38 0 15 := Z 15 0 5 (V (U p1213)) (V p1214)
lemma p1216 : Aug 9 10 10 10 0 30 33 := Z 33 5 5 (V (U p1215)) (V (U p1215))
lemma p1217 : Aug 9 10 20 20 0 66 20 := Z 20 10 10 (V p1216) (V p1216)
lemma p1218 : Aug 4 5 6 0 0 12 10 := Z 10 0 0 (V (U p392)) (V (U p392))
lemma p1219 : Aug 5 5 6 0 0 12 15 := Z 15 0 0 (V (U p293)) (V (U p293))
lemma p1220 : Aug 5 6 9 0 24 25 0 := Z 0 0 0 (V (U p1218)) (V (U p1219))
lemma p1221 : Aug 4 4 5 2 2 5 6 := Z 6 0 2 (V (U p354)) (V (U p156))
lemma p1222 : Aug 4 5 6 3 3 9 4 := Z 4 1 2 (V (U p381)) (V p1221)
lemma p1223 : Aug 5 6 9 6 18 12 0 := Z 0 3 3 (V (U p1222)) (V (U p1082))
lemma p1224 : Aug 6 9 10 6 37 0 18 := Z 18 0 6 (V (U p1220)) (V (U p1223))
lemma p1225 : Aug 9 10 11 11 0 33 32 := Z 32 5 6 (V (U p1215)) (V (U p1224))
lemma p1226 : Aug 9 11 20 22 0 64 22 := Z 22 11 11 (V p1225) (V p1225)
lemma p1227 : Aug 9 20 21 42 0 42 44 := Z 44 20 22 (V p1217) (V p1226)
lemma p1228 : Aug 9 21 40 84 0 88 0 := Z 0 42 42 (V p1227) (V p1227)
lemma p1229 : Aug 9 20 22 44 0 44 42 := Z 42 22 22 (V p1226) (V p1226)
lemma p1230 : Aug 9 22 40 88 0 84 0 := Z 0 44 44 (V p1229) (V p1229)
lemma p1231 : Aug 9 40 43 172 0 0 0 := Z 0 84 88 (V p1228) (V p1230)
lemma p1232 : Aug 4 5 8 2 0 18 5 := Z 5 1 1 (V p380) (V p380)
lemma p1233 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U p601)) (V p710)
lemma p1234 : Aug 4 5 5 0 15 1 7 := X 15 0 0 p305 p1233
lemma p1235 : Aug 5 5 8 0 2 14 15 := Z 15 0 0 (V (U p1234)) (V (U p1234))
lemma p1236 : Aug 5 8 9 2 32 20 0 := Z 0 2 0 (V (U p1232)) (V (U p1235))
lemma p1237 : Aug 4 5 9 1 21 16 0 := Z 0 1 0 (V (U p380)) (V p1234)
lemma p1238 : Aug 5 9 12 3 48 0 19 := Z 19 1 2 (V (U p1237)) (V p1236)
lemma p1239 : Aug 5 9 20 5 80 0 17 := Z 17 2 3 (V p1236) p1238
lemma p1240 : Aug 5 9 24 6 96 0 16 := Z 16 3 3 p1238 p1238
lemma p1241 : Aug 5 9 44 11 176 0 11 := Z 11 5 6 p1239 p1240
lemma p1242 : Aug 5 9 88 22 352 0 0 := Z 0 11 11 p1241 p1241
lemma p1243 : Aug 9 10 88 44 0 330 0 := Y 330 22 22 (U p1242) (U p1242)
lemma p1244 : Aug 9 20 88 88 0 286 0 := Y 286 44 44 p1243 p1243
lemma p1245 : Aug 9 40 88 176 0 198 0 := Y 198 88 88 p1244 p1244
lemma p1246 : Aug 9 15 88 66 0 308 0 := Y 308 22 44 (U p1242) p1243
lemma p1247 : Aug 9 25 88 110 0 264 0 := Y 264 44 66 p1243 p1246
lemma p1248 : Aug 9 45 88 198 0 176 0 := Y 176 88 110 p1244 p1247
lemma p1249 : Aug 9 85 88 374 0 0 0 := Y 0 176 198 p1245 p1248
lemma p1250 : Aug 3 4 7 3 5 3 3 := Z 3 1 2 (V p327) p704
lemma p1251 : Aug 3 3 5 1 3 6 2 := Z 2 0 1 (V (U p179)) (V p420)
lemma p1252 : Aug 3 5 7 3 8 3 4 := Z 4 1 2 (V p1251) (V p570)
lemma p1253 : Aug 3 7 9 6 13 7 0 := Z 0 3 3 (V p1250) (V p1252)
lemma p1254 : Aug 4 4 6 4 3 6 2 := Z 2 1 3 (V (U p687)) (V (U p96))
lemma p1255 : Aug 4 6 7 7 6 3 3 := Z 3 3 4 (V (U p461)) (V p1254)
lemma p1256 : Aug 2 3 3 0 2 2 3 := Z 3 0 0 (V (U p7)) (V p91)
lemma p1257 : Aug 2 3 3 0 5 1 2 := Z 2 0 0 (V (U p16)) (V (U p91))
lemma p1258 : Aug 3 3 3 1 1 2 4 := Z 4 1 0 (V (U p15)) (V (U p1257))
lemma p1259 : Aug 3 3 5 1 4 7 1 := Z 1 0 1 (V (U p1256)) (V (U p1258))
lemma p1260 : Aug 3 5 6 4 11 1 1 := Z 1 1 3 (V (U p1259)) (V (U p86))
lemma p1261 : Aug 3 3 4 0 4 4 3 := Z 3 0 0 (V (U p284)) (V (U p284))
lemma p1262 : Aug 3 4 5 0 4 7 4 := Z 4 0 0 (V (U p373)) (V p1261)
lemma p1263 : Aug 3 4 5 2 2 6 2 := Z 2 1 1 (V (U p11)) (V p181)
lemma p1264 : Aug 4 5 6 2 13 6 2 := Z 2 0 2 (V (U p1262)) (V (U p1263))
lemma p1265 : Aug 5 6 7 6 7 3 9 := Z 9 4 2 (V (U p1260)) (V (U p1264))
lemma p1266 : Aug 6 7 9 13 6 12 0 := Z 0 7 6 (V (U p1255)) (V (U p1265))
lemma p1267 : Aug 7 9 9 19 19 0 0 := Z 0 6 13 (V (U p1253)) (V (U p1266))
lemma p1268 : Aug 9 9 14 38 0 0 0 := Z 0 19 19 (V (U p1267)) (V (U p1267))
lemma p1269 : Aug 3 4 5 2 8 2 2 := Z 2 1 1 (V (U p408)) (V (U p327))
lemma p1270 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U p673)) (V (U p704))
lemma p1271 : Aug 4 5 7 4 6 4 6 := Z 6 2 2 (V (U p1269)) (V p1270)
lemma p1272 : Aug 5 7 9 10 10 11 0 := Z 0 4 6 (V (U p1271)) (V (U p1094))
lemma p1273 : Aug 2 3 5 1 4 4 1 := Z 1 0 1 (V p407) (V p27)
lemma p1274 : Aug 3 3 5 2 3 5 1 := Z 1 1 1 (V (U p27)) (V p420)
lemma p1275 : Aug 3 5 5 3 9 2 2 := Z 2 1 2 (V (U p1273)) (V (U p1274))
lemma p1276 : Aug 2 3 4 1 4 1 2 := Z 2 0 1 (V p91) (V p71)
lemma p1277 : Aug 2 4 5 1 6 4 1 := Z 1 0 1 (V p626) (V p1276)
lemma p1278 : Aug 4 5 5 3 9 2 4 := Z 4 1 2 (V (U p1277)) (V (U p570))
lemma p1279 : Aug 5 5 7 6 4 6 6 := Z 6 3 3 (V (U p1275)) (V (U p1278))
lemma p1280 : Aug 5 7 9 10 10 12 0 := Z 0 4 6 (V (U p1271)) (V (U p1279))
lemma p1281 : Aug 7 9 10 20 23 0 0 := Z 0 10 10 (V (U p1272)) (V (U p1280))
lemma p1282 : Aug 4 5 8 5 7 5 4 := Z 4 2 3 (V p675) (V p177)
lemma p1283 : Aug 2 3 4 1 3 2 2 := Z 2 0 1 (V p91) (V p35)
lemma p1284 : Aug 3 3 4 1 2 3 4 := Z 4 0 1 (V (U p1257)) (V (U p499))
lemma p1285 : Aug 3 4 5 2 4 6 2 := Z 2 1 1 (V (U p1283)) (V p1284)
lemma p1286 : Aug 4 5 5 3 10 3 3 := Z 3 1 2 (V (U p627)) (V (U p1285))
lemma p1287 : Aug 2 2 2 0 1 1 3 := Z 3 0 0 (U (V (U p74))) (V (U p74))
lemma p1288 : Aug 1 2 2 0 3 1 1 := matrix_leaf (by decide)
lemma p1289 : Aug 2 2 2 1 1 1 2 := Z 2 0 1 (V (U p1288)) (V (U p75))
lemma p1290 : Aug 2 2 4 1 2 2 2 := Z 2 0 1 p1287 p1289
lemma p1291 : Aug 2 4 5 2 5 4 1 := Z 1 1 1 (V p1290) (V p1283)
lemma p1292 : Aug 4 5 5 4 9 2 3 := Z 3 2 2 (V (U p1291)) (V (U p570))
lemma p1293 : Aug 5 5 8 7 5 6 6 := Z 6 3 4 (V (U p1286)) (V (U p1292))
lemma p1294 : Aug 5 8 9 12 11 10 0 := Z 0 5 7 (V (U p1282)) (V (U p1293))
lemma p1295 : Aug 8 9 10 23 20 0 0 := Z 0 11 12 (V (U p1074)) (V (U p1294))
lemma p1296 : Aug 9 10 15 43 0 0 0 := Z 0 20 23 (V (U p1281)) (V (U p1295))
lemma p1297 : Aug 4 6 8 4 4 8 8 := Z 8 2 2 (V p923) (V p923)
lemma p1298 : Aug 5 6 8 4 4 8 13 := Z 13 2 2 (V (U p827)) (V (U p827))
lemma p1299 : Aug 6 8 9 8 16 21 0 := Z 0 4 4 (V (U p1297)) (V (U p1298))
lemma p1300 : Aug 4 4 6 3 5 7 2 := Z 2 1 2 (V (U p1054)) (V p717)
lemma p1301 : Aug 4 6 8 6 10 4 4 := Z 4 3 3 (V p1300) (V p1300)
lemma p1302 : Aug 5 6 8 10 6 4 2 := Z 2 5 5 (V (U p1085)) (V (U p1085))
lemma p1303 : Aug 6 8 9 16 8 6 0 := Z 0 6 10 (V (U p1301)) (V (U p1302))
lemma p1304 : Aug 8 9 12 24 27 0 0 := Z 0 8 16 (V (U p1299)) (V (U p1303))
lemma p1305 : Aug 4 6 9 4 25 8 0 := Z 0 2 2 (V (U p923)) (V p827)
lemma p1306 : Aug 2 4 4 0 12 0 2 := Z 2 0 0 (V (U p492)) (V (U p492))
lemma p1307 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma p1308 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V p1307) p1307
lemma p1309 : Aug 3 4 4 0 12 1 2 := X 12 0 0 p1307 p1308
lemma p1310 : Aug 4 4 5 0 1 4 12 := Z 12 0 0 (V (U p1306)) (V (U p1309))
lemma p1311 : Aug 4 5 6 2 3 14 2 := Z 2 2 0 (V (U p610)) (V p1310)
lemma p1312 : Aug 5 6 9 5 24 10 0 := Z 0 2 3 (V (U p1311)) (V (U p761))
lemma p1313 : Aug 6 9 9 9 18 0 20 := Z 20 4 5 (V (U p1305)) (V (U p1312))
lemma p1314 : Aug 3 4 5 2 4 2 4 := Z 4 1 1 (V (U p326)) (V p327)
lemma p1315 : Aug 4 5 6 4 9 4 2 := Z 2 2 2 (V (U p1314)) (V (U p826))
lemma p1316 : Aug 4 6 9 8 14 4 0 := Z 0 4 4 (V (U p1157)) (V p1315)
lemma p1317 : Aug 4 5 6 2 8 10 2 := Z 2 1 1 (V (U p1116)) (V (U p1116))
lemma p1318 : Aug 5 5 6 8 2 2 3 := Z 3 4 4 (V (U p220)) (V (U p220))
lemma p1319 : Aug 5 6 9 10 12 5 0 := Z 0 2 8 (V (U p1317)) (V p1318)
lemma p1320 : Aug 6 9 9 18 9 0 4 := Z 4 8 10 (V (U p1316)) (V (U p1319))
lemma p1321 : Aug 9 9 12 27 0 24 0 := Z 0 9 18 (V (U p1313)) (V (U p1320))
lemma p1322 : Aug 9 12 17 51 0 0 0 := Z 0 24 27 (V (U p1304)) (V p1321)
lemma p1323 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 (V (U p170)) (U p512)
lemma p1324 : Aug 2 2 8 0 7 9 0 := Z 0 0 0 (V (U p170)) p1323
lemma p1325 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 (V (U p170)) p1324
lemma p1326 : Aug 2 2 5 2 1 2 0 := Z 0 0 2 (V (U p2)) p145
lemma p1327 : Aug 2 2 6 2 2 2 0 := Z 0 0 2 (V (U p2)) (U p1326)
lemma p1328 : Aug 2 2 7 2 2 3 0 := Z 0 0 2 (V (U p2)) p1327
lemma p1329 : Aug 2 2 8 2 2 4 0 := Z 0 0 2 (V (U p2)) p1328
lemma p1330 : Aug 2 2 9 2 2 5 0 := Z 0 0 2 (V (U p2)) p1329
lemma p1331 : Aug 2 2 7 0 5 9 0 := Z 0 0 0 (V (U p170)) p512
lemma p1332 : Aug 2 7 7 5 7 0 2 := Z 2 1 4 (V (U p510)) (V p630)
lemma p1333 : Aug 2 7 9 5 16 2 0 := Z 0 0 5 (V (U p1331)) (V p1332)
lemma p1334 : Aug 2 9 9 7 18 0 0 := Z 0 2 5 (V p1330) (V p1333)
lemma p1335 : Aug 2 9 11 7 29 0 0 := Z 0 0 7 (V (U p1325)) p1334
lemma p1336 : Aug 2 9 13 7 40 0 0 := Z 0 0 7 (V (U p1325)) p1335
lemma p1337 : Aug 2 9 15 7 51 0 0 := Z 0 0 7 (V (U p1325)) p1336
lemma p1338 : Aug 2 9 17 7 62 0 0 := Z 0 0 7 (V (U p1325)) p1337
lemma p1339 : Aug 2 9 19 7 73 0 0 := Z 0 0 7 (V (U p1325)) p1338
lemma p1340 : Aug 2 9 21 7 84 0 0 := Z 0 0 7 (V (U p1325)) p1339
lemma p1341 : Aug 1 2 8 0 0 8 0 := matrix_leaf (by decide)
lemma p1342 : Aug 2 2 8 0 5 11 0 := Z 0 0 0 (V (U p170)) p1331
lemma p1343 : Aug 1 2 6 0 0 0 2 := matrix_leaf (by decide)
lemma p1344 : Aug 2 2 6 0 3 9 0 := Z 0 0 0 (V (U p170)) p601
lemma p1345 : Aug 2 4 6 0 6 9 0 := Z 0 0 0 (V (U p514)) p63
lemma p1346 : Aug 2 6 6 0 9 0 9 := Z 9 0 0 (V p1344) (V p1345)
lemma p1347 : Aug 2 6 7 0 9 11 0 := Z 0 0 0 (V (U p1343)) (V p1346)
lemma p1348 : Aug 2 6 8 0 15 11 0 := Z 0 0 0 (V (U p511)) p1347
lemma p1349 : Aug 2 8 8 0 20 0 11 := Z 11 0 0 (V p1342) (V p1348)
lemma p1350 : Aug 2 8 9 0 28 11 0 := Z 0 0 0 (V (U p1341)) (V p1349)
lemma p1351 : Aug 2 9 10 0 35 0 11 := Z 11 0 0 (V p1325) (V p1350)
lemma p1352 : Aug 2 9 12 0 42 0 11 := Z 11 0 0 (V p1325) p1351
lemma p1353 : Aug 2 9 14 0 49 0 11 := Z 11 0 0 (V p1325) p1352
lemma p1354 : Aug 2 9 16 0 56 0 11 := Z 11 0 0 (V p1325) p1353
lemma p1355 : Aug 2 9 18 0 63 0 11 := Z 11 0 0 (V p1325) p1354
lemma p1356 : Aug 2 9 20 0 70 0 11 := Z 11 0 0 (V p1325) p1355
lemma p1357 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma p1358 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma p1359 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 (V (U p2)) p625
lemma p1360 : Aug 2 6 7 4 6 1 2 := Z 2 1 3 (V (U p192)) p647
lemma p1361 : Aug 2 7 8 5 8 3 0 := Z 0 1 4 (V p1359) (V p1360)
lemma p1362 : Aug 2 8 8 6 8 0 2 := Z 2 1 5 (V (U p1358)) (V p1361)
lemma p1363 : Aug 2 8 9 6 13 2 0 := Z 0 0 6 (V (U p634)) (V p1362)
lemma p1364 : Aug 2 9 9 6 18 0 2 := Z 2 0 6 (V (U p1357)) (V p1363)
lemma p1365 : Aug 2 9 10 6 23 0 2 := Z 2 0 6 (V (U p1357)) p1364
lemma p1366 : Aug 2 9 11 6 28 0 2 := Z 2 0 6 (V (U p1357)) p1365
lemma p1367 : Aug 2 9 12 6 33 0 2 := Z 2 0 6 (V (U p1357)) p1366
lemma p1368 : Aug 2 9 13 6 38 0 2 := Z 2 0 6 (V (U p1357)) p1367
lemma p1369 : Aug 2 9 14 6 43 0 2 := Z 2 0 6 (V (U p1357)) p1368
lemma p1370 : Aug 2 3 5 1 8 2 0 := Z 0 1 0 (V (U p26)) p709
lemma p1371 : Aug 2 3 7 1 10 4 0 := Z 0 0 1 (V (U p83)) p1370
lemma p1372 : Aug 2 3 9 1 12 6 0 := Z 0 0 1 (V (U p83)) p1371
lemma p1373 : Aug 2 3 5 2 0 3 1 := Z 1 0 2 (V (U p7)) p825
lemma p1374 : Aug 2 3 6 2 0 4 1 := Z 1 0 2 (V (U p7)) p1373
lemma p1375 : Aug 2 3 7 2 0 5 1 := Z 1 0 2 (V (U p7)) p1374
lemma p1376 : Aug 2 2 5 0 2 3 2 := Z 2 0 0 (V (U p2)) p626
lemma p1377 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V (U p160)) p673
lemma p1378 : Aug 2 5 6 0 9 6 2 := Z 2 0 0 (V (U p1376)) (V p1377)
lemma p1379 : Aug 2 6 6 0 12 2 6 := Z 6 0 0 (V (U p526)) (V p1378)
lemma p1380 : Aug 2 6 7 0 17 6 2 := Z 2 0 0 (V (U p638)) (V p1379)
lemma p1381 : Aug 3 7 7 0 21 2 10 := X 21 0 0 p240 p1029
lemma p1382 : Aug 3 7 9 2 26 11 0 := Z 0 2 0 (V (U p1375)) (V p1381)
lemma p1383 : Aug 3 9 9 3 32 0 10 := Z 10 1 2 (V (U p1372)) (V p1382)
lemma p1384 : Aug 3 9 11 4 38 0 9 := Z 9 1 3 (V (U p1372)) p1383
lemma p1385 : Aug 2 5 6 2 3 4 2 := Z 2 1 1 (V p193) (V p733)
lemma p1386 : Aug 2 5 7 2 6 4 2 := Z 2 0 2 (V (U p41)) p1385
lemma p1387 : Aug 2 5 6 2 8 2 2 := Z 2 0 2 (V (U p41)) p611
lemma p1388 : Aug 2 5 7 2 11 2 2 := Z 2 0 2 (V (U p41)) p1387
lemma p1389 : Aug 4 4 5 3 1 7 3 := Z 3 0 3 (V (U p515)) (V (U p96))
lemma p1390 : Aug 5 7 7 6 16 2 7 := Z 7 2 4 (V (U p1388)) (V (U p458))
lemma p1391 : Aug 5 7 9 8 20 9 0 := Z 0 2 6 (V (U p1386)) (V p1390)
lemma p1392 : Aug 5 9 11 14 28 0 3 := Z 3 3 11 (V (U p604)) p749
lemma p1393 : Aug 2 6 9 4 15 3 0 := Z 0 0 4 (V (U p230)) p631
lemma p1394 : Aug 2 6 7 5 6 0 1 := Z 1 1 4 (V (U p192)) p234
lemma p1395 : Aug 2 5 6 1 6 5 2 := Z 2 0 1 (V p1376) (V p645)
lemma p1396 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma p1397 : Aug 3 5 5 1 13 2 3 := Y 2 0 1 (U p336) p328
lemma p1398 : Aug 5 5 6 2 5 5 12 := Z 12 1 1 (U (V (U p1397))) (V (U p1397))
lemma p1399 : Aug 5 6 7 3 10 14 4 := Z 4 1 2 (V (U p1395)) (V p1398)
lemma p1400 : Aug 6 7 7 6 17 5 7 := Z 7 3 3 (V (U p648)) (V (U p1399))
lemma p1401 : Aug 6 7 9 11 17 8 0 := Z 0 5 6 (V (U p1394)) (V p1400)
lemma p1402 : Aug 6 9 9 15 20 0 4 := Z 4 4 11 (V (U p1393)) (V p1401)
lemma p1403 : Aug 6 9 11 19 23 0 0 := Z 0 4 15 (V (U p1393)) p1402
lemma p1404 : Aug 9 11 11 33 0 3 9 := Z 9 14 19 (V (U p1392)) (V (U p1403))
lemma p1405 : Aug 9 11 14 37 0 12 5 := Z 5 4 33 (V (U p1384)) p1404
lemma p1406 : Aug 9 13 14 43 0 6 7 := Y 6 6 37 (U p1369) p1405
lemma p1407 : Aug 9 14 15 49 0 9 0 := Z 0 6 43 (V (U p1369)) (V p1406)
lemma p1408 : Aug 9 15 16 56 0 0 2 := Z 2 7 49 (V (U p1337)) (V p1407)
lemma p1409 : Aug 9 16 17 56 0 13 0 := Z 0 0 56 (V (U p1354)) (V p1408)
lemma p1410 : Aug 9 17 18 63 0 0 6 := Z 6 7 56 (V (U p1338)) (V p1409)
lemma p1411 : Aug 9 18 19 63 0 17 0 := Z 0 0 63 (V (U p1355)) (V p1410)
lemma p1412 : Aug 9 19 20 70 0 0 10 := Z 10 7 63 (V (U p1339)) (V p1411)
lemma p1413 : Aug 9 20 21 70 0 21 0 := Z 0 0 70 (V (U p1356)) (V p1412)
lemma p1414 : Aug 9 21 22 77 0 0 14 := Z 14 7 70 (V (U p1340)) (V p1413)
lemma p1415 : Aug 9 21 24 84 0 0 7 := Z 7 7 77 (V (U p1340)) p1414
lemma p1416 : Aug 9 21 26 91 0 0 0 := Z 0 7 84 (V (U p1340)) p1415
lemma p1417 : Aug 3 5 6 0 18 0 6 := Z 6 0 0 (V (U p292)) (V (U p292))
lemma p1418 : Aug 5 6 6 0 0 12 18 := Z 18 0 0 (V (U p1417)) (V (U p1417))
lemma p1419 : Aug 6 6 9 0 24 30 0 := Z 0 0 0 (V (U p845)) (V (U p1418))
lemma p1420 : Aug 6 9 12 6 47 0 18 := Z 18 0 6 (V (U p1419)) (V p769)
lemma p1421 : Aug 4 4 4 0 2 6 8 := Z 8 0 0 (V (U p354)) (V (U p354))
lemma p1422 : Aug 4 4 6 0 3 12 6 := Z 6 0 0 (V (U p176)) (V p1421)
lemma p1423 : Aug 4 6 7 0 3 12 12 := Z 12 0 0 (V (U p844)) (V p1422)
lemma p1424 : Aug 5 6 7 3 0 13 12 := Z 12 3 0 (V (U p1179)) (V (U p847))
lemma p1425 : Aug 6 7 9 3 25 24 0 := Z 0 0 3 (V (U p1423)) (V (U p1424))
lemma p1426 : Aug 7 9 12 7 46 0 21 := Z 21 3 4 (V (U p1425)) (V (U p905))
lemma p1427 : Aug 9 12 13 13 0 39 40 := Z 40 6 7 (V (U p1420)) (V (U p1426))
lemma p1428 : Aug 9 13 24 26 0 80 26 := Z 26 13 13 (V p1427) (V p1427)
lemma p1429 : Aug 9 24 26 52 0 52 54 := Z 54 26 26 (V p1428) (V p1428)
lemma p1430 : Aug 9 26 48 104 0 108 0 := Z 0 52 52 (V p1429) (V p1429)
lemma p1431 : Aug 9 12 14 14 0 42 39 := Z 39 7 7 (V (U p1426)) (V (U p1426))
lemma p1432 : Aug 9 14 24 28 0 78 28 := Z 28 14 14 (V p1431) (V p1431)
lemma p1433 : Aug 9 24 27 54 0 54 52 := Z 52 26 28 (V p1428) (V p1432)
lemma p1434 : Aug 9 27 48 108 0 104 0 := Z 0 54 54 (V p1433) (V p1433)
lemma p1435 : Aug 9 48 53 212 0 0 0 := Z 0 104 108 (V p1430) (V p1434)
lemma p1436 : Aug 4 4 8 4 4 4 5 := Z 5 2 2 p494 p494
lemma p1437 : Aug 4 5 8 4 8 4 6 := Z 6 2 2 (V p1270) (V p1270)
lemma p1438 : Aug 4 8 9 8 12 11 0 := Z 0 4 4 (V p1436) (V p1437)
lemma p1439 : Aug 3 4 5 3 3 4 1 := Z 1 1 2 (V (U p11)) (V p37)
lemma p1440 : Aug 4 5 5 4 8 2 2 := Z 2 1 3 (V (U p627)) (V (U p1439))
lemma p1441 : Aug 5 5 8 8 4 4 4 := Z 4 4 4 (V (U p1440)) (V (U p1440))
lemma p1442 : Aug 5 8 9 12 8 10 0 := Z 0 4 8 (V (U p1437)) (V p1441)
lemma p1443 : Aug 8 9 9 20 21 0 0 := Z 0 8 12 (V (U p1438)) (V (U p1442))
lemma p1444 : Aug 4 4 8 4 5 5 4 := Z 4 2 2 (U p157) p157
lemma p1445 : Aug 4 4 5 3 3 7 2 := Z 2 1 2 (V (U p216)) (V (U p1055))
lemma p1446 : Aug 4 5 8 5 7 4 5 := Z 5 2 3 (V p1270) (V p1445)
lemma p1447 : Aug 4 8 9 9 12 9 0 := Z 0 4 5 (V p1444) (V p1446)
lemma p1448 : Aug 2 3 4 1 2 2 2 := Z 2 0 1 (V p263) (V p71)
lemma p1449 : Aug 2 4 5 2 4 3 1 := Z 1 1 1 (V p69) (V p1448)
lemma p1450 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma p1451 : Aug 2 2 3 1 1 3 0 := Z 0 0 1 (V (U p1450)) (V (U p4))
lemma p1452 : Aug 2 3 3 1 5 0 1 := Z 1 0 1 (V (U p16)) (V (U p1451))
lemma p1453 : Aug 3 3 4 1 1 2 5 := Z 5 0 1 (V (U p709)) (V (U p1452))
lemma p1454 : Aug 3 4 5 2 4 6 1 := Z 1 1 1 (V (U p84)) (V p1453)
lemma p1455 : Aug 4 5 5 4 9 2 2 := Z 2 2 2 (V (U p1449)) (V (U p1454))
lemma p1456 : Aug 5 5 8 7 5 5 6 := Z 6 3 4 (V (U p1286)) (V (U p1455))
lemma p1457 : Aug 5 8 9 12 9 11 0 := Z 0 5 7 (V (U p1446)) (V p1456)
lemma p1458 : Aug 8 9 9 21 20 0 0 := Z 0 9 12 (V (U p1447)) (V (U p1457))
lemma p1459 : Aug 9 9 16 41 0 0 0 := Z 0 20 21 (V (U p1443)) (V (U p1458))
lemma p1460 : Aug 1 2 9 1 8 0 0 := matrix_leaf (by decide)
lemma p1461 : Aug 2 6 7 0 15 9 0 := Z 0 0 0 (V (U p511)) (V p1346)
lemma p1462 : Aug 2 6 8 0 21 9 0 := Z 0 0 0 (V (U p511)) p1461
lemma p1463 : Aug 2 8 8 0 28 0 9 := Z 9 0 0 (V p1324) (V p1462)
lemma p1464 : Aug 2 8 9 0 36 9 0 := Z 0 0 0 (V (U p1341)) (V p1463)
lemma p1465 : Aug 2 9 9 1 36 0 8 := Z 8 1 0 (V (U p1460)) (V p1464)
lemma p1466 : Aug 2 9 10 2 36 0 7 := Z 7 1 1 (V (U p1460)) p1465
lemma p1467 : Aug 2 9 11 3 36 0 6 := Z 6 1 2 (V (U p1460)) p1466
lemma p1468 : Aug 2 9 12 4 36 0 5 := Z 5 1 3 (V (U p1460)) p1467
lemma p1469 : Aug 2 9 13 5 36 0 4 := Z 4 1 4 (V (U p1460)) p1468
lemma p1470 : Aug 2 9 14 6 36 0 3 := Z 3 1 5 (V (U p1460)) p1469
lemma p1471 : Aug 2 9 15 7 36 0 2 := Z 2 1 6 (V (U p1460)) p1470
lemma p1472 : Aug 2 9 16 8 36 0 1 := Z 1 1 7 (V (U p1460)) p1471
lemma p1473 : Aug 2 9 17 9 36 0 0 := Z 0 1 8 (V (U p1460)) p1472
lemma p1474 : Aug 3 5 6 3 6 6 1 := Z 1 1 2 (V (U p406)) (V p1314)
lemma p1475 : Aug 3 5 8 4 8 8 0 := Z 0 1 3 (V (U p406)) p1474
lemma p1476 : Aug 2 5 5 3 5 0 2 := Z 2 1 2 (V (U p560)) (V p12)
lemma p1477 : Aug 2 5 6 4 5 0 1 := Z 1 1 3 (V (U p560)) p1476
lemma p1478 : Aug 4 4 5 1 2 4 9 := Z 9 1 0 (V (U p378)) p972
lemma p1479 : Aug 4 5 6 2 7 12 1 := Z 1 1 1 (V (U p733)) (V (U p1478))
lemma p1480 : Aug 5 6 6 6 12 2 3 := Z 3 4 2 (V (U p1477)) (V (U p1479))
lemma p1481 : Aug 5 6 8 8 16 4 0 := Z 0 2 6 (V (U p646)) (V p1480)
lemma p1482 : Aug 5 8 9 12 24 0 0 := Z 0 4 8 (V (U p1475)) (V p1481)
lemma p1483 : Aug 8 9 10 24 0 0 12 := Z 12 12 12 (V (U p1482)) (V (U p1482))
lemma p1484 : Aug 8 9 15 36 0 0 0 := Z 0 12 24 (V (U p1482)) p1483
lemma p1485 : Aug 8 9 17 36 9 0 0 := Z 0 0 36 (V (U p1464)) p1484
lemma p1486 : Aug 9 10 17 45 0 0 0 := Y 0 9 36 (U p1473) (U p1485)

end FriedlandOddRectangles.Trees

namespace FriedlandOddRectangles

theorem seed_9_1_9 : CriticalTensor.Spans 9 9 10 32 := CriticalAugmented.zero_iff_spans.mp Trees.p554
theorem seed_9_1_10 : CriticalTensor.Spans 9 10 11 36 := CriticalAugmented.zero_iff_spans.mp Trees.p579
theorem seed_9_1_11 : CriticalTensor.Spans 9 11 12 40 := CriticalAugmented.zero_iff_spans.mp Trees.p599
theorem seed_9_1_12 : CriticalTensor.Spans 9 12 13 44 := CriticalAugmented.zero_iff_spans.mp Trees.p661
theorem seed_9_1_15 : CriticalTensor.Spans 9 15 16 57 := CriticalAugmented.zero_iff_spans.mp Trees.p730
theorem seed_9_1_18 : CriticalTensor.Spans 9 18 19 70 := CriticalAugmented.zero_iff_spans.mp Trees.p758
theorem seed_9_1_23 : CriticalTensor.Spans 9 23 24 92 := CriticalAugmented.zero_iff_spans.mp Trees.p775
theorem seed_9_1_32 : CriticalTensor.Spans 9 32 33 132 := CriticalAugmented.zero_iff_spans.mp Trees.p814
theorem seed_9_1_51 : CriticalTensor.Spans 9 51 52 217 := CriticalAugmented.zero_iff_spans.mp Trees.p1015
theorem seed_9_1_104 : CriticalTensor.Spans 9 104 105 455 := CriticalAugmented.zero_iff_spans.mp Trees.p1053
theorem seed_9_3_9 : CriticalTensor.Spans 9 9 12 35 := CriticalAugmented.zero_iff_spans.mp Trees.p1076
theorem seed_9_3_10 : CriticalTensor.Spans 9 10 13 39 := CriticalAugmented.zero_iff_spans.mp Trees.p1102
theorem seed_9_3_13 : CriticalTensor.Spans 9 13 16 52 := CriticalAugmented.zero_iff_spans.mp Trees.p1121
theorem seed_9_3_18 : CriticalTensor.Spans 9 18 21 74 := CriticalAugmented.zero_iff_spans.mp Trees.p1149
theorem seed_9_3_25 : CriticalTensor.Spans 9 25 28 105 := CriticalAugmented.zero_iff_spans.mp Trees.p1211
theorem seed_9_3_40 : CriticalTensor.Spans 9 40 43 172 := CriticalAugmented.zero_iff_spans.mp Trees.p1231
theorem seed_9_3_85 : CriticalTensor.Spans 9 85 88 374 := CriticalAugmented.zero_iff_spans.mp Trees.p1249
theorem seed_9_5_9 : CriticalTensor.Spans 9 9 14 38 := CriticalAugmented.zero_iff_spans.mp Trees.p1268
theorem seed_9_5_10 : CriticalTensor.Spans 9 10 15 43 := CriticalAugmented.zero_iff_spans.mp Trees.p1296
theorem seed_9_5_12 : CriticalTensor.Spans 9 12 17 51 := CriticalAugmented.zero_iff_spans.mp Trees.p1322
theorem seed_9_5_21 : CriticalTensor.Spans 9 21 26 91 := CriticalAugmented.zero_iff_spans.mp Trees.p1416
theorem seed_9_5_48 : CriticalTensor.Spans 9 48 53 212 := CriticalAugmented.zero_iff_spans.mp Trees.p1435
theorem seed_9_7_9 : CriticalTensor.Spans 9 9 16 41 := CriticalAugmented.zero_iff_spans.mp Trees.p1459
theorem seed_9_7_10 : CriticalTensor.Spans 9 10 17 45 := CriticalAugmented.zero_iff_spans.mp Trees.p1486

end FriedlandOddRectangles

/- Ordinary and coupled augmented splits for positive odd gaps through first dimension 11. -/

namespace FriedlandOddRectangles.Trees
open CriticalAugmented

lemma p1487 : Aug 1 2 11 1 7 3 0 := matrix_leaf (by decide)
lemma p1488 : Aug 1 2 10 1 6 3 0 := matrix_leaf (by decide)
lemma p1489 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma p1490 : Aug 1 2 9 0 7 6 0 := matrix_leaf (by decide)
lemma p1491 : Aug 2 4 6 2 5 3 1 := Z 1 1 1 (V p6) p1054
lemma p1492 : Aug 2 6 6 3 6 2 2 := Z 2 1 2 (V p639) (V p1491)
lemma p1493 : Aug 2 6 8 4 7 3 1 := Z 1 1 3 (V p639) p1492
lemma p1494 : Aug 2 8 8 5 12 1 2 := Z 2 1 4 (V p624) (V p1493)
lemma p1495 : Aug 2 8 9 5 17 2 1 := Z 1 0 5 (V (U p634)) (V p1494)
lemma p1496 : Aug 2 9 9 5 23 1 2 := Z 2 0 5 (V (U p1490)) (V p1495)
lemma p1497 : Aug 2 9 10 5 29 2 1 := Z 1 0 5 (V (U p1489)) (V p1496)
lemma p1498 : Aug 2 10 10 6 32 1 1 := Z 1 1 5 (V (U p1488)) (V p1497)
lemma p1499 : Aug 2 10 11 7 35 1 0 := Z 0 1 6 (V (U p1488)) p1498
lemma p1500 : Aug 2 11 11 8 38 0 0 := Z 0 1 7 (V (U p1487)) (V p1499)
lemma p1501 : Aug 1 10 11 1 37 6 0 := matrix_leaf (by decide)
lemma p1502 : Aug 2 2 10 1 6 8 0 := Z 0 0 1 (V p68) p624
lemma p1503 : Aug 2 2 6 2 1 3 0 := Z 0 0 2 (V (U p2)) p1326
lemma p1504 : Aug 2 2 7 2 1 4 0 := Z 0 0 2 (V (U p2)) p1503
lemma p1505 : Aug 2 2 8 2 1 5 0 := Z 0 0 2 (V (U p2)) p1504
lemma p1506 : Aug 2 8 8 6 12 0 1 := Z 1 2 4 (V p1505) (V p631)
lemma p1507 : Aug 2 8 9 6 17 1 0 := Z 0 0 6 (V (U p634)) (V p1506)
lemma p1508 : Aug 2 8 10 6 22 1 0 := Z 0 0 6 (V (U p634)) p1507
lemma p1509 : Aug 2 10 10 7 30 0 0 := Z 0 1 6 (V (U p1502)) (V p1508)
lemma p1510 : Aug 1 2 9 1 6 2 0 := matrix_leaf (by decide)
lemma p1511 : Aug 2 9 9 6 23 0 1 := Z 1 0 6 (V (U p1490)) (V p1507)
lemma p1512 : Aug 2 9 10 7 25 0 0 := Z 0 1 6 (V (U p1510)) p1511
lemma p1513 : Aug 1 8 9 0 24 6 0 := matrix_leaf (by decide)
lemma p1514 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
lemma p1515 : Aug 2 6 8 3 15 4 0 := Z 0 1 2 (V (U p625)) (V p650)
lemma p1516 : Aug 2 8 8 4 20 0 3 := Z 3 1 3 (V p624) (V p1515)
lemma p1517 : Aug 2 8 9 4 26 3 0 := Z 0 0 4 (V (U p1514)) (V p1516)
lemma p1518 : Aug 2 7 8 5 15 1 0 := Z 0 0 5 (V (U p1331)) (V p1394)
lemma p1519 : Aug 1 7 7 0 14 0 5 := matrix_leaf (by decide)
lemma p1520 : Aug 2 5 7 5 5 0 0 := Z 0 1 4 (V (U p560)) p1477
lemma p1521 : Aug 2 7 7 5 14 0 0 := Z 0 0 5 (V (U p1331)) (V p1520)
lemma p1522 : Aug 2 5 5 1 5 3 3 := Z 3 0 1 (V (U p41)) (V p733)
lemma p1523 : Aug 2 5 6 1 8 3 3 := Z 3 0 1 (V (U p41)) p1522
lemma p1524 : Aug 5 5 6 8 1 3 3 := Z 3 1 7 (V (U p218)) (V (U p22))
lemma p1525 : Aug 5 6 7 9 6 6 0 := Z 0 1 8 (V (U p1523)) (V (U p1524))
lemma p1526 : Aug 5 7 7 9 10 0 6 := Z 6 0 9 (V (U p214)) (V p1525)
lemma p1527 : Aug 7 7 7 14 0 5 6 := Y 5 5 9 (U p1521) (U p1526)
lemma p1528 : Aug 7 7 8 14 6 10 0 := Z 0 0 14 (V (U p1519)) (U (V (U p1527)))
lemma p1529 : Aug 7 8 9 19 11 0 1 := Z 1 5 14 (V (U p1518)) (V (U p1528))
lemma p1530 : Aug 8 9 9 23 3 1 7 := Z 7 4 19 (V (U p1517)) (V (U p1529))
lemma p1531 : Aug 8 9 10 23 9 7 1 := Z 1 0 23 (V (U p1513)) (V p1530)
lemma p1532 : Aug 9 10 10 30 7 1 2 := Z 2 7 23 (V (U p1512)) (V (U p1531))
lemma p1533 : Aug 10 10 11 37 1 2 0 := Z 0 7 30 (V (U p1509)) (V (U p1532))
lemma p1534 : Aug 10 11 11 38 8 0 0 := Z 0 1 37 (V (U p1501)) (V (U p1533))
lemma p1535 : Aug 11 11 12 46 0 0 0 := Z 0 8 38 (V (U p1500)) (V (U p1534))
lemma p1536 : Aug 1 2 11 1 7 4 0 := matrix_leaf (by decide)
lemma p1537 : Aug 1 2 11 0 8 7 0 := matrix_leaf (by decide)
lemma p1538 : Aug 1 2 10 0 7 7 0 := matrix_leaf (by decide)
lemma p1539 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma p1540 : Aug 2 8 9 7 8 0 1 := Z 1 1 6 (V (U p1358)) p1362
lemma p1541 : Aug 2 9 10 7 19 1 0 := Z 0 0 7 (V (U p1325)) (V p1540)
lemma p1542 : Aug 2 10 10 7 25 0 1 := Z 1 0 7 (V (U p1539)) (V p1541)
lemma p1543 : Aug 2 10 11 7 32 1 0 := Z 0 0 7 (V (U p1538)) (V p1542)
lemma p1544 : Aug 2 11 11 7 39 0 1 := Z 1 0 7 (V (U p1537)) (V p1543)
lemma p1545 : Aug 2 11 12 8 43 0 0 := Z 0 1 7 (V (U p1536)) p1544
lemma p1546 : Aug 1 11 11 1 42 0 6 := matrix_leaf (by decide)
lemma p1547 : Aug 1 3 11 0 12 7 0 := matrix_leaf (by decide)
lemma p1548 : Aug 2 3 6 1 6 5 0 := Z 0 0 1 (V (U p83)) p95
lemma p1549 : Aug 2 3 8 1 8 7 0 := Z 0 0 1 (V (U p83)) p1548
lemma p1550 : Aug 2 3 10 1 10 9 0 := Z 0 0 1 (V (U p83)) p1549
lemma p1551 : Aug 2 3 8 2 7 4 0 := Z 0 0 2 (V (U p16)) p443
lemma p1552 : Aug 2 3 9 2 9 4 0 := Z 0 0 2 (V (U p16)) p1551
lemma p1553 : Aug 1 3 8 0 9 5 0 := matrix_leaf (by decide)
lemma p1554 : Aug 2 3 7 1 9 0 2 := Z 2 1 0 (V (U p8)) p348
lemma p1555 : Aug 2 3 8 2 9 0 1 := Z 1 1 1 (V (U p8)) p1554
lemma p1556 : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma p1557 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma p1558 : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
lemma p1559 : Aug 3 4 5 3 1 3 3 := Z 3 0 3 (V (U p62)) (V p395)
lemma p1560 : Aug 3 5 6 6 1 3 0 := Z 0 3 3 (V (U p65)) (V p1559)
lemma p1561 : Aug 3 6 6 6 4 0 3 := Z 3 0 6 (V (U p1558)) (V p1560)
lemma p1562 : Aug 3 6 7 6 4 5 0 := Z 0 0 6 (V (U p1557)) (V p1561)
lemma p1563 : Aug 3 6 8 6 8 5 0 := Z 0 0 6 (V (U p1556)) p1562
lemma p1564 : Aug 3 8 8 8 8 1 3 := Z 3 2 6 (V (U p1555)) (V p1563)
lemma p1565 : Aug 3 8 9 8 13 3 1 := Z 1 0 8 (V (U p1553)) (V p1564)
lemma p1566 : Aug 3 9 10 10 17 1 1 := Z 1 2 8 (V (U p1552)) (V p1565)
lemma p1567 : Aug 3 10 11 11 26 1 0 := Z 0 1 10 (V (U p1550)) (V p1566)
lemma p1568 : Aug 3 11 11 11 33 0 1 := Z 1 0 11 (V (U p1547)) (V p1567)
lemma p1569 : Aug 1 2 8 1 5 2 0 := matrix_leaf (by decide)
lemma p1570 : Aug 2 6 6 3 3 2 3 := Z 3 1 2 (V (U p192)) (V p1385)
lemma p1571 : Aug 2 6 7 4 3 2 2 := Z 2 1 3 (V (U p192)) p1570
lemma p1572 : Aug 2 7 7 4 7 2 2 := Z 2 0 4 (V (U p191)) (V p1571)
lemma p1573 : Aug 2 7 8 4 11 2 2 := Z 2 0 4 (V (U p191)) p1572
lemma p1574 : Aug 2 8 8 4 16 2 2 := Z 2 0 4 (V (U p634)) (V p1573)
lemma p1575 : Aug 2 8 9 4 21 2 2 := Z 2 0 4 (V (U p634)) p1574
lemma p1576 : Aug 2 8 10 5 23 2 1 := Z 1 1 4 (V (U p1569)) p1575
lemma p1577 : Aug 2 8 11 6 25 2 0 := Z 0 1 5 (V (U p1569)) p1576
lemma p1578 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma p1579 : Aug 2 2 7 1 3 3 1 := Z 1 0 1 (V (U p2)) (U p625)
lemma p1580 : Aug 2 6 6 2 6 2 4 := Z 4 0 2 (V (U p526)) (V p1385)
lemma p1581 : Aug 2 6 7 2 9 2 4 := Z 4 0 2 (V (U p526)) p1580
lemma p1582 : Aug 2 7 8 3 12 5 1 := Z 1 1 2 (V p1579) (V p1581)
lemma p1583 : Aug 2 8 8 3 16 1 5 := Z 5 0 3 (V (U p1578)) (V p1582)
lemma p1584 : Aug 2 8 9 3 22 5 1 := Z 1 0 3 (V (U p1514)) (V p1583)
lemma p1585 : Aug 2 6 6 3 9 1 2 := Z 2 1 2 (V p435) (V p1491)
lemma p1586 : Aug 2 6 7 3 13 2 1 := Z 1 0 3 (V (U p230)) (V p1585)
lemma p1587 : Aug 2 7 8 4 15 2 1 := Z 1 1 3 (V p1359) (V p1586)
lemma p1588 : Aug 2 7 7 3 14 2 2 := Z 2 1 2 (V p1359) (V p603)
lemma p1589 : Aug 1 5 6 0 12 0 3 := matrix_leaf (by decide)
lemma p1590 : Aug 5 6 7 6 10 6 4 := Z 4 0 6 (V (U p241)) (V p1160)
lemma p1591 : Aug 6 7 7 9 8 5 7 := Z 7 3 6 (V (U p1586)) (V (U p1590))
lemma p1592 : Aug 7 7 8 12 7 9 5 := Z 5 3 9 (V (U p1588)) (V (U p1591))
lemma p1593 : Aug 7 8 9 16 11 6 3 := Z 3 4 12 (V (U p1587)) (V (U p1592))
lemma p1594 : Aug 8 9 9 22 6 3 5 := Z 5 6 16 (V (U p636)) (V (U p1593))
lemma p1595 : Aug 8 9 11 25 11 6 0 := Z 0 3 22 (V (U p1584)) (V p1594)
lemma p1596 : Aug 8 11 11 31 13 0 0 := Z 0 6 25 (V (U p1577)) (V p1595)
lemma p1597 : Aug 11 11 11 42 0 1 2 := Z 2 11 31 (V (U p1568)) (V (U p1596))
lemma p1598 : Aug 11 11 12 43 0 8 0 := Z 0 1 42 (V (U p1546)) (V p1597)
lemma p1599 : Aug 11 12 13 51 0 0 0 := Z 0 8 43 (V (U p1545)) (V p1598)
lemma p1600 : Aug 1 2 10 1 7 2 0 := matrix_leaf (by decide)
lemma p1601 : Aug 2 10 11 8 27 0 0 := Z 0 1 7 (V (U p1600)) p1542
lemma p1602 : Aug 2 11 11 8 34 0 0 := Z 0 0 8 (V (U p1537)) (V p1601)
lemma p1603 : Aug 2 11 12 8 41 0 0 := Z 0 0 8 (V (U p1537)) p1602
lemma p1604 : Aug 2 11 13 8 48 0 0 := Z 0 0 8 (V (U p1537)) p1603
lemma p1605 : Aug 1 11 12 1 47 0 6 := matrix_leaf (by decide)
lemma p1606 : Aug 1 10 11 0 40 7 0 := matrix_leaf (by decide)
lemma p1607 : Aug 1 3 10 0 10 0 2 := matrix_leaf (by decide)
lemma p1608 : Aug 2 3 6 1 3 5 1 := Z 1 0 1 (V p83) p84
lemma p1609 : Aug 2 3 8 2 4 6 0 := Z 0 1 1 (V p5) p1608
lemma p1610 : Aug 2 3 9 2 6 6 0 := Z 0 0 2 (V (U p16)) p1609
lemma p1611 : Aug 2 3 10 2 8 6 0 := Z 0 0 2 (V (U p16)) p1610
lemma p1612 : Aug 1 3 8 0 8 0 2 := matrix_leaf (by decide)
lemma p1613 : Aug 3 3 7 3 5 5 0 := Z 0 0 3 (V (U p14)) (U p460)
lemma p1614 : Aug 3 3 8 3 5 7 0 := Z 0 0 3 (V (U p14)) p1613
lemma p1615 : Aug 2 3 5 2 3 1 1 := Z 1 1 1 (V (U p8)) p11
lemma p1616 : Aug 2 3 6 2 3 2 1 := Z 1 0 2 (V (U p7)) p1615
lemma p1617 : Aug 3 4 6 1 13 4 1 := Z 1 0 1 (V (U p695)) (V p976)
lemma p1618 : Aug 3 6 6 3 15 2 2 := Z 2 2 1 (V (U p1616)) (V p1617)
lemma p1619 : Aug 3 6 8 5 17 3 0 := Z 0 2 3 (V (U p1616)) p1618
lemma p1620 : Aug 3 8 9 8 24 0 0 := Z 0 3 5 (V (U p1614)) (V p1619)
lemma p1621 : Aug 3 8 10 8 24 2 0 := Z 0 0 8 (V (U p1612)) p1620
lemma p1622 : Aug 3 10 10 10 30 0 0 := Z 0 2 8 (V (U p1611)) (V p1621)
lemma p1623 : Aug 3 10 11 10 30 2 0 := Z 0 0 10 (V (U p1607)) p1622
lemma p1624 : Aug 1 3 8 0 10 5 0 := matrix_leaf (by decide)
lemma p1625 : Aug 1 3 7 0 9 4 0 := matrix_leaf (by decide)
lemma p1626 : Aug 2 3 6 2 6 0 1 := Z 1 1 1 (V (U p8)) p317
lemma p1627 : Aug 2 3 7 3 6 0 0 := Z 0 1 2 (V (U p8)) p1626
lemma p1628 : Aug 3 5 5 4 2 2 3 := Z 3 1 3 (V (U p317)) (V p86)
lemma p1629 : Aug 3 5 7 5 2 4 2 := Z 2 1 4 (V (U p317)) p1628
lemma p1630 : Aug 3 7 7 8 2 1 2 := Y 1 3 5 (U p1627) p1629
lemma p1631 : Aug 3 7 8 8 6 2 1 := Z 1 0 8 (V (U p1625)) (V p1630)
lemma p1632 : Aug 3 8 8 8 11 1 2 := Z 2 0 8 (V (U p1624)) (V p1631)
lemma p1633 : Aug 3 8 9 8 16 2 1 := Z 1 0 8 (V (U p1553)) (V p1632)
lemma p1634 : Aug 3 8 10 8 21 2 1 := Z 1 0 8 (V (U p1553)) p1633
lemma p1635 : Aug 2 8 8 5 20 0 1 := Z 1 0 5 (V (U p634)) (V p1518)
lemma p1636 : Aug 2 6 8 3 14 3 1 := Z 1 0 3 (V (U p230)) p648
lemma p1637 : Aug 2 6 6 2 9 2 3 := Z 3 1 1 (V p639) (V p649)
lemma p1638 : Aug 2 6 6 2 12 2 2 := Z 2 0 2 (V (U p230)) (V p1387)
lemma p1639 : Aug 4 4 6 3 6 6 2 := Z 2 1 2 (V (U p1054)) (V (U p688))
lemma p1640 : Aug 4 6 6 4 10 3 5 := Z 5 1 3 (V (U p649)) (V p1639)
lemma p1641 : Aug 6 6 6 6 5 7 8 := Z 8 2 4 (V (U p1638)) (V (U p1640))
lemma p1642 : Aug 6 6 8 8 9 11 3 := Z 3 2 6 (V (U p1637)) (V (U p1641))
lemma p1643 : Aug 6 8 8 11 14 4 6 := Z 6 3 8 (V (U p1636)) (V (U p1642))
lemma p1644 : Aug 8 8 8 16 5 6 9 := Z 9 5 11 (U (V (U p1635))) (V (U p1643))
lemma p1645 : Aug 8 8 10 21 8 9 0 := Z 0 5 16 (U (V (U p632))) (V (U p1644))
lemma p1646 : Aug 8 10 11 29 11 1 0 := Z 0 8 21 (V (U p1634)) (V (U p1645))
lemma p1647 : Aug 10 11 11 39 3 0 1 := Z 1 10 29 (V (U p1623)) (V (U p1646))
lemma p1648 : Aug 10 11 12 39 10 0 1 := Z 1 0 39 (V (U p1606)) p1647
lemma p1649 : Aug 11 12 12 47 0 1 2 := Z 2 8 39 (V (U p1603)) (V (U p1648))
lemma p1650 : Aug 11 12 13 48 0 8 0 := Z 0 1 47 (V (U p1605)) (V p1649)
lemma p1651 : Aug 11 13 14 56 0 0 0 := Z 0 8 48 (V (U p1604)) (V p1650)
lemma p1652 : Aug 1 2 11 1 8 3 0 := matrix_leaf (by decide)
lemma p1653 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 (V (U p170)) (U p1324)
lemma p1654 : Aug 2 2 10 0 9 11 0 := Z 0 0 0 (V (U p170)) p1653
lemma p1655 : Aug 2 2 11 0 9 13 0 := Z 0 0 0 (V (U p170)) p1654
lemma p1656 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 (V (U p2)) p1359
lemma p1657 : Aug 2 5 6 2 5 2 3 := Z 3 0 2 (V (U p606)) p628
lemma p1658 : Aug 2 6 7 3 7 4 1 := Z 1 1 2 (V p625) (V p1657)
lemma p1659 : Aug 2 7 7 4 7 1 3 := Z 3 1 3 (V (U p510)) (V p1658)
lemma p1660 : Aug 2 7 8 5 7 1 2 := Z 2 1 4 (V (U p510)) p1659
lemma p1661 : Aug 2 8 9 6 9 3 0 := Z 0 1 5 (V p1656) (V p1660)
lemma p1662 : Aug 2 9 9 7 9 0 2 := Z 2 1 6 (V (U p1460)) (V p1661)
lemma p1663 : Aug 2 9 11 7 20 2 0 := Z 0 0 7 (V (U p1325)) (V p1662)
lemma p1664 : Aug 2 11 11 7 33 0 2 := Z 2 0 7 (V (U p1655)) (V p1663)
lemma p1665 : Aug 2 11 13 7 46 0 2 := Z 2 0 7 (V (U p1655)) p1664
lemma p1666 : Aug 2 11 14 8 49 0 1 := Z 1 1 7 (V (U p1652)) p1665
lemma p1667 : Aug 2 11 15 9 52 0 0 := Z 0 1 8 (V (U p1652)) p1666
lemma p1668 : Aug 3 3 6 0 7 7 2 := Z 2 0 0 (U (V (U p285))) (V (U p285))
lemma p1669 : Aug 3 3 9 0 10 11 2 := Z 2 0 0 (V (U p285)) p1668
lemma p1670 : Aug 3 3 11 2 11 12 0 := Z 0 2 0 (V (U p668)) p1669
lemma p1671 : Aug 1 3 9 0 6 7 0 := matrix_leaf (by decide)
lemma p1672 : Aug 2 3 6 2 6 2 0 := Z 0 0 2 (V (U p16)) p583
lemma p1673 : Aug 2 3 7 2 8 2 0 := Z 0 0 2 (V (U p16)) p1672
lemma p1674 : Aug 2 3 8 2 10 2 0 := Z 0 0 2 (V (U p16)) p1673
lemma p1675 : Aug 2 3 9 2 12 2 0 := Z 0 0 2 (V (U p16)) p1674
lemma p1676 : Aug 2 3 6 1 3 3 2 := Z 2 0 1 (V (U p7)) p406
lemma p1677 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 (V (U p7)) p1676
lemma p1678 : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U p289)) p823
lemma p1679 : Aug 3 5 6 2 5 9 1 := Z 1 0 2 (V p1678) (V (U p337))
lemma p1680 : Aug 3 5 7 2 9 9 1 := Z 1 0 2 (V (U p336)) p1679
lemma p1681 : Aug 3 7 7 3 13 1 8 := Z 8 1 2 (V (U p1371)) (V p1680)
lemma p1682 : Aug 3 7 9 4 17 10 0 := Z 0 1 3 (V (U p1677)) (V p1681)
lemma p1683 : Aug 3 9 9 6 19 0 8 := Z 8 2 4 (V (U p1675)) (V p1682)
lemma p1684 : Aug 3 9 10 6 26 8 0 := Z 0 0 6 (V (U p1671)) (V p1683)
lemma p1685 : Aug 3 9 11 6 33 8 0 := Z 0 0 6 (V (U p1671)) p1684
lemma p1686 : Aug 3 11 12 8 44 0 6 := Z 6 2 6 (V p1670) (V p1685)
lemma p1687 : Aug 3 3 6 3 4 4 0 := Z 0 0 3 (V (U p14)) (U p86)
lemma p1688 : Aug 3 3 7 3 4 6 0 := Z 0 0 3 (V (U p14)) p1687
lemma p1689 : Aug 3 3 8 3 6 6 0 := Z 0 0 3 (V (U p14)) (U p1688)
lemma p1690 : Aug 3 3 9 3 6 8 0 := Z 0 0 3 (V (U p14)) p1689
lemma p1691 : Aug 3 3 10 3 8 8 0 := Z 0 0 3 (V (U p14)) (U p1690)
lemma p1692 : Aug 3 3 11 3 8 10 0 := Z 0 0 3 (V (U p14)) p1691
lemma p1693 : Aug 2 3 6 1 6 1 2 := Z 2 0 1 (V (U p7)) p317
lemma p1694 : Aug 2 3 7 2 6 1 1 := Z 1 1 1 (V (U p8)) p1693
lemma p1695 : Aug 2 3 8 2 6 2 1 := Z 1 0 2 (V (U p7)) p1694
lemma p1696 : Aug 2 3 9 2 6 3 1 := Z 1 0 2 (V (U p7)) p1695
lemma p1697 : Aug 2 3 7 1 7 6 0 := Z 0 0 1 (V (U p83)) p745
lemma p1698 : Aug 2 3 9 1 9 8 0 := Z 0 0 1 (V (U p83)) p1697
lemma p1699 : Aug 1 3 7 0 7 0 2 := matrix_leaf (by decide)
lemma p1700 : Aug 3 3 5 2 2 7 0 := Z 0 2 0 (V (U p668)) (V p839)
lemma p1701 : Aug 3 5 5 2 11 2 2 := Z 2 0 2 (V (U p302)) (V (U p1700))
lemma p1702 : Aug 3 5 7 3 13 4 1 := Z 1 1 2 (V (U p406)) p1701
lemma p1703 : Aug 3 7 7 5 17 1 2 := Z 2 2 3 (V (U p443)) (V p1702)
lemma p1704 : Aug 3 7 8 5 17 3 2 := Z 2 0 5 (V (U p1699)) p1703
lemma p1705 : Aug 3 7 9 5 17 5 2 := Z 2 0 5 (V (U p1699)) p1704
lemma p1706 : Aug 3 9 9 6 25 2 4 := Z 4 1 5 (V (U p1698)) (V p1705)
lemma p1707 : Aug 3 9 11 8 28 5 0 := Z 0 2 6 (V (U p1696)) (V p1706)
lemma p1708 : Aug 3 11 12 11 36 0 2 := Z 2 3 8 (V p1692) (V p1707)
lemma p1709 : Aug 1 3 9 0 9 6 0 := matrix_leaf (by decide)
lemma p1710 : Aug 3 5 6 3 11 3 1 := Z 1 1 2 (V (U p406)) (V p1141)
lemma p1711 : Aug 3 6 6 3 15 1 3 := Z 3 0 3 (V (U p1556)) (V p1710)
lemma p1712 : Aug 3 6 8 4 20 4 0 := Z 0 1 3 (V (U p1608)) (V p1711)
lemma p1713 : Aug 3 8 8 6 22 1 2 := Z 2 2 4 (V (U p1695)) (V p1712)
lemma p1714 : Aug 3 8 9 6 22 3 2 := Z 2 0 6 (V (U p1612)) p1713
lemma p1715 : Aug 3 9 9 6 28 2 3 := Z 3 0 6 (V (U p1709)) (V p1714)
lemma p1716 : Aug 3 9 11 8 31 4 0 := Z 0 2 6 (V (U p1696)) (V p1715)
lemma p1717 : Aug 2 9 9 5 27 0 2 := Z 2 0 5 (V (U p1325)) (V p1333)
lemma p1718 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma p1719 : Aug 2 7 8 1 21 1 6 := Z 6 0 1 (V (U p1718)) p519
lemma p1720 : Aug 2 7 9 2 21 1 5 := Z 5 1 1 (V (U p510)) p1719
lemma p1721 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma p1722 : Aug 2 6 6 3 12 1 1 := Z 1 0 3 (V (U p230)) (V p565)
lemma p1723 : Aug 2 6 7 3 16 1 1 := Z 1 0 3 (V (U p230)) p1722
lemma p1724 : Aug 2 7 7 3 21 1 1 := Z 1 0 3 (V (U p1721)) (V p1723)
lemma p1725 : Aug 2 5 7 1 11 3 3 := Z 3 0 1 (V (U p41)) p1523
lemma p1726 : Aug 2 4 4 2 0 2 2 := Z 2 1 1 (V (U p42)) (V p298)
lemma p1727 : Aug 2 4 5 2 0 3 2 := Z 2 0 2 (V (U p609)) p1726
lemma p1728 : Aug 2 5 5 3 0 2 2 := Z 2 1 2 (V (U p560)) (V p1727)
lemma p1729 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma p1730 : Aug 3 3 3 0 3 3 3 := Z 3 0 0 (V (U p14)) (U (V (U p179)))
lemma p1731 : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U p566)) (V (U p487))
lemma p1732 : Aug 3 5 5 0 15 3 3 := Z 3 0 0 (V (U p336)) (V p742)
lemma p1733 : Aug 4 5 5 0 15 3 5 := X 15 0 0 p1729 p1732
lemma p1734 : Aug 5 5 5 0 3 7 15 := Z 15 0 0 (V (U p1729)) (V (U p1733))
lemma p1735 : Aug 5 5 7 3 9 17 0 := Z 0 3 0 (V (U p1728)) (V (U p1734))
lemma p1736 : Aug 5 7 7 4 20 3 8 := Z 8 1 3 (V (U p1725)) (V (U p1735))
lemma p1737 : Aug 7 7 7 7 4 9 17 := Z 17 3 4 (V (U p1724)) (V (U p1736))
lemma p1738 : Aug 7 7 9 11 12 18 0 := Z 0 4 7 (U (V (U p1659))) (V (U p1737))
lemma p1739 : Aug 7 9 9 13 19 5 10 := Z 10 2 11 (V (U p1720)) (V (U p1738))
lemma p1740 : Aug 9 9 9 18 7 10 14 := Z 14 5 13 (U (V (U p1717))) (V (U p1739))
lemma p1741 : Aug 9 9 11 25 10 14 0 := Z 0 7 18 (V (U p1334)) (V (U p1740))
lemma p1742 : Aug 9 11 12 33 14 0 6 := Z 6 8 25 (V (U p1716)) (V p1741)
lemma p1743 : Aug 11 12 12 44 0 3 8 := Y 3 11 33 (U p1708) (U p1742)
lemma p1744 : Aug 11 12 15 52 0 9 0 := Z 0 8 44 (V (U p1686)) p1743
lemma p1745 : Aug 11 14 15 61 0 0 0 := Y 0 9 52 (U p1667) p1744
lemma p1746 : Aug 2 8 11 6 27 1 0 := Z 0 0 6 (V (U p634)) p1508
lemma p1747 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 (V (U p2)) p639
lemma p1748 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma p1749 : Aug 2 6 6 2 3 3 4 := Z 4 0 2 (V (U p1748)) (V p1385)
lemma p1750 : Aug 2 6 7 2 3 4 4 := Z 4 0 2 (V (U p1748)) p1749
lemma p1751 : Aug 2 7 8 3 4 5 3 := Z 3 1 2 (V p1747) (V p1750)
lemma p1752 : Aug 2 8 8 3 8 3 5 := Z 5 0 3 (V (U p1578)) (V p1751)
lemma p1753 : Aug 2 8 9 3 12 3 5 := Z 5 0 3 (V (U p1578)) p1752
lemma p1754 : Aug 2 6 7 2 6 3 4 := Z 4 0 2 (V (U p526)) p1749
lemma p1755 : Aug 2 7 8 3 8 5 2 := Z 2 1 2 (V p1359) (V p1754)
lemma p1756 : Aug 1 3 7 0 6 5 0 := matrix_leaf (by decide)
lemma p1757 : Aug 3 5 6 2 15 3 1 := Z 1 0 2 (V (U p336)) (V p891)
lemma p1758 : Aug 3 6 7 4 17 2 1 := Z 1 2 2 (V (U p1616)) (V p1757)
lemma p1759 : Aug 3 7 7 4 22 1 2 := Z 2 0 4 (V (U p1756)) (V p1758)
lemma p1760 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V (U p7)) p672
lemma p1761 : Aug 3 4 4 0 4 2 7 := Z 7 0 0 (V (U p567)) (V (U p567))
lemma p1762 : Aug 3 4 5 1 4 2 6 := Z 6 1 0 (V (U p133)) p1761
lemma p1763 : Aug 3 5 6 1 7 9 2 := Z 2 0 1 (V (U p1760)) (V p1762)
lemma p1764 : Aug 3 5 7 1 11 9 2 := Z 2 0 1 (V (U p336)) p1763
lemma p1765 : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V (U p609)) p692
lemma p1766 : Aug 4 4 5 1 5 11 1 := Y 11 0 1 (U p1122) (U p1123)
lemma p1767 : Aug 4 5 7 1 11 15 1 := Z 1 0 1 (V (U p1765)) (V p1124)
lemma p1768 : Aug 5 7 7 2 24 3 10 := Z 10 1 1 (V (U p1764)) (V (U p1767))
lemma p1769 : Aug 7 7 8 6 5 11 20 := Z 20 4 2 (U (V (U p1759))) (V (U p1768))
lemma p1770 : Aug 7 8 9 9 16 22 2 := Z 2 3 6 (V (U p1755)) (V (U p1769))
lemma p1771 : Aug 8 9 9 12 27 3 13 := Z 13 3 9 (V (U p1584)) (V (U p1770))
lemma p1772 : Aug 8 9 11 15 30 18 0 := Z 0 3 12 (V (U p1753)) (V p1771)
lemma p1773 : Aug 8 11 11 21 31 0 12 := Z 12 6 15 (V (U p1746)) (V p1772)
lemma p1774 : Aug 8 11 13 27 32 0 6 := Z 6 6 21 (V (U p1746)) p1773
lemma p1775 : Aug 8 11 15 33 33 0 0 := Z 0 6 27 (V (U p1746)) p1774
lemma p1776 : Aug 11 15 16 66 0 0 0 := Z 0 33 33 (V (U p1775)) (V (U p1775))
lemma p1777 : Aug 1 3 11 0 13 7 0 := matrix_leaf (by decide)
lemma p1778 : Aug 2 3 8 1 4 7 1 := Z 1 0 1 (V p83) p1608
lemma p1779 : Aug 2 3 9 1 6 7 1 := Z 1 0 1 (V (U p16)) p1778
lemma p1780 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V p83) p695
lemma p1781 : Aug 2 3 7 0 5 6 2 := Z 2 0 0 (V (U p16)) p1780
lemma p1782 : Aug 3 5 5 2 6 3 4 := Z 4 0 2 (V (U p52)) (V p174)
lemma p1783 : Aug 3 5 6 2 9 3 4 := Z 4 0 2 (V (U p52)) p1782
lemma p1784 : Aug 3 6 7 4 11 5 1 := Z 1 2 2 (V (U p1616)) (V p1783)
lemma p1785 : Aug 3 7 7 4 15 1 5 := Z 5 0 4 (V (U p1625)) (V p1784)
lemma p1786 : Aug 3 7 9 4 21 7 1 := Z 1 0 4 (V (U p1781)) (V p1785)
lemma p1787 : Aug 3 9 9 6 25 1 5 := Z 5 2 4 (V (U p1552)) (V p1786)
lemma p1788 : Aug 3 9 11 7 32 6 0 := Z 0 1 6 (V (U p1779)) (V p1787)
lemma p1789 : Aug 3 11 12 10 40 0 3 := Z 3 3 7 (V p1692) (V p1788)
lemma p1790 : Aug 3 11 15 13 48 0 0 := Z 0 3 10 (V p1692) p1789
lemma p1791 : Aug 3 11 16 13 55 0 0 := Z 0 0 13 (V (U p1777)) p1790
lemma p1792 : Aug 3 11 17 13 62 0 0 := Z 0 0 13 (V (U p1777)) p1791
lemma p1793 : Aug 3 11 18 13 69 0 0 := Z 0 0 13 (V (U p1777)) p1792
lemma p1794 : Aug 1 11 16 0 69 0 7 := matrix_leaf (by decide)
lemma p1795 : Aug 1 2 11 1 8 2 0 := matrix_leaf (by decide)
lemma p1796 : Aug 2 11 15 7 59 0 2 := Z 2 0 7 (V (U p1655)) p1665
lemma p1797 : Aug 2 11 16 8 61 0 1 := Z 1 1 7 (V (U p1795)) p1796
lemma p1798 : Aug 1 3 11 0 15 6 0 := matrix_leaf (by decide)
lemma p1799 : Aug 2 3 10 2 6 4 1 := Z 1 0 2 (V (U p7)) p1696
lemma p1800 : Aug 1 3 9 0 12 5 0 := matrix_leaf (by decide)
lemma p1801 : Aug 2 3 8 1 9 1 2 := Z 2 0 1 (V (U p7)) p1554
lemma p1802 : Aug 2 3 6 1 6 3 1 := Z 1 0 1 (V (U p16)) p219
lemma p1803 : Aug 3 4 6 2 8 5 1 := Z 1 0 2 (V (U p566)) p570
lemma p1804 : Aug 3 6 6 3 11 2 4 := Z 4 1 2 (V (U p1802)) (V p1803)
lemma p1805 : Aug 3 6 8 5 13 5 0 := Z 0 2 3 (V (U p1616)) (V p1804)
lemma p1806 : Aug 3 8 8 6 14 2 4 := Z 4 1 5 (V (U p1801)) (V p1805)
lemma p1807 : Aug 3 8 9 6 14 6 2 := Z 2 0 6 (V (U p1612)) (V p1806)
lemma p1808 : Aug 3 9 9 6 19 2 6 := Z 6 0 6 (V (U p1800)) (V p1807)
lemma p1809 : Aug 3 9 10 6 24 2 6 := Z 6 0 6 (V (U p1800)) p1808
lemma p1810 : Aug 3 10 11 8 28 7 0 := Z 0 2 6 (V (U p1799)) (V p1809)
lemma p1811 : Aug 3 11 11 8 34 0 7 := Z 7 0 8 (V (U p1798)) (V p1810)
lemma p1812 : Aug 3 11 12 8 40 0 7 := Z 7 0 8 (V (U p1798)) p1811
lemma p1813 : Aug 3 11 13 8 46 0 7 := Z 7 0 8 (V (U p1798)) p1812
lemma p1814 : Aug 3 11 14 8 52 0 7 := Z 7 0 8 (V (U p1798)) p1813
lemma p1815 : Aug 1 2 10 0 6 7 0 := matrix_leaf (by decide)
lemma p1816 : Aug 2 2 8 1 3 4 1 := Z 1 0 1 (V (U p2)) p1579
lemma p1817 : Aug 2 6 8 3 11 4 1 := Z 1 0 3 (V (U p230)) p1658
lemma p1818 : Aug 2 8 8 4 16 1 3 := Z 3 1 3 (V p624) (V p1817)
lemma p1819 : Aug 2 8 10 5 19 4 0 := Z 0 1 4 (V p1816) (V p1818)
lemma p1820 : Aug 2 10 10 6 25 0 3 := Z 3 1 5 (V p1502) (V p1819)
lemma p1821 : Aug 2 10 11 6 32 3 0 := Z 0 0 6 (V (U p1815)) (V p1820)
lemma p1822 : Aug 2 11 12 6 45 0 3 := Z 3 0 6 (V (U p1655)) (V p1821)
lemma p1823 : Aug 1 2 10 0 4 8 0 := matrix_leaf (by decide)
lemma p1824 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
lemma p1825 : Aug 2 2 9 1 3 5 1 := Z 1 0 1 (V (U p2)) p1816
lemma p1826 : Aug 2 8 9 3 20 1 5 := Z 5 0 3 (V (U p1578)) p1583
lemma p1827 : Aug 2 9 10 4 25 6 0 := Z 0 1 3 (V (U p1825)) (V p1826)
lemma p1828 : Aug 2 10 10 4 30 0 6 := Z 6 0 4 (V (U p1824)) (V p1827)
lemma p1829 : Aug 2 10 11 4 38 6 0 := Z 0 0 4 (V (U p1823)) (V p1828)
lemma p1830 : Aug 1 10 10 0 30 0 7 := matrix_leaf (by decide)
lemma p1831 : Aug 2 2 6 1 3 5 0 := Z 0 0 1 (V p68) p98
lemma p1832 : Aug 2 2 8 1 4 7 0 := Z 0 0 1 (V p68) p1831
lemma p1833 : Aug 2 8 8 4 20 1 2 := Z 2 0 4 (V (U p634)) (V p1587)
lemma p1834 : Aug 2 8 10 5 27 2 0 := Z 0 1 4 (V (U p1832)) (V p1833)
lemma p1835 : Aug 2 10 10 6 35 0 1 := Z 1 1 5 (V (U p1502)) (V p1834)
lemma p1836 : Aug 2 8 10 5 23 3 0 := Z 0 1 4 (V p1816) (V p1833)
lemma p1837 : Aug 2 2 8 1 1 6 1 := Z 1 0 1 (V (U p2)) p1747
lemma p1838 : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V p68) p97
lemma p1839 : Aug 2 6 6 1 12 2 4 := Z 4 0 1 (V p1838) (V p649)
lemma p1840 : Aug 2 6 8 2 15 5 1 := Z 1 1 1 (V (U p625)) (V p1839)
lemma p1841 : Aug 2 8 8 3 16 2 4 := Z 4 1 2 (V p1837) (V p1840)
lemma p1842 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 (V (U p2)) p1376
lemma p1843 : Aug 2 6 7 1 14 6 1 := Z 1 0 1 (V (U p1842)) (V p607)
lemma p1844 : Aug 2 6 8 1 19 6 1 := Z 1 0 1 (V (U p638)) p1843
lemma p1845 : Aug 2 8 8 2 24 1 5 := Z 5 1 1 (V p624) (V p1844)
lemma p1846 : Aug 2 6 8 3 13 2 2 := Z 2 1 2 (V p639) p650
lemma p1847 : Aug 2 6 6 2 9 1 4 := Z 4 0 2 (V (U p526)) (V p646)
lemma p1848 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma p1849 : Aug 4 4 5 4 4 5 0 := Z 0 0 4 (V (U p1848)) (U (V (U p613)))
lemma p1850 : Aug 4 4 6 4 5 7 0 := Z 0 0 4 (V (U p1848)) (U p1849)
lemma p1851 : Aug 4 6 6 6 9 1 3 := Z 3 2 4 (V (U p1156)) (V (U p1850))
lemma p1852 : Aug 6 6 6 9 2 4 6 := Z 6 3 6 (V (U p1722)) (V (U p1851))
lemma p1853 : Aug 6 6 8 11 5 10 0 := Z 0 2 9 (V (U p1847)) (V (U p1852))
lemma p1854 : Aug 6 8 8 14 12 2 2 := Z 2 3 11 (V (U p1846)) (V (U p1853))
lemma p1855 : Aug 8 8 8 16 3 7 10 := Z 10 2 14 (V (U p1845)) (V (U p1854))
lemma p1856 : Aug 8 8 10 19 9 14 0 := Z 0 3 16 (V (U p1841)) (V (U p1855))
lemma p1857 : Aug 8 10 10 24 17 0 4 := Z 4 5 19 (V (U p1836)) (V (U p1856))
lemma p1858 : Aug 10 10 10 30 0 5 11 := Z 11 6 24 (V (U p1835)) (V (U p1857))
lemma p1859 : Aug 10 10 11 30 11 12 0 := Z 0 0 30 (V (U p1830)) (U (V (U p1858)))
lemma p1860 : Aug 10 11 12 34 17 0 8 := Z 8 4 30 (V (U p1829)) (V p1859)
lemma p1861 : Aug 11 12 12 40 0 11 11 := Z 11 6 34 (V (U p1822)) (V (U p1860))
lemma p1862 : Aug 11 12 14 46 0 14 5 := Z 5 6 40 (V (U p1822)) p1861
lemma p1863 : Aug 11 14 15 54 0 12 6 := Z 6 8 46 (V (U p1814)) (V p1862)
lemma p1864 : Aug 11 15 16 61 0 8 5 := Z 5 7 54 (V (U p1796)) (V p1863)
lemma p1865 : Aug 11 16 17 69 0 6 0 := Z 0 8 61 (V (U p1797)) (V p1864)
lemma p1866 : Aug 11 16 18 69 0 13 0 := Z 0 0 69 (V (U p1794)) p1865
lemma p1867 : Aug 11 18 19 82 0 0 0 := Z 0 13 69 (V (U p1793)) (V p1866)
lemma p1868 : Aug 1 2 11 0 9 7 0 := matrix_leaf (by decide)
lemma p1869 : Aug 2 2 10 2 2 6 0 := Z 0 0 2 (V (U p2)) p1330
lemma p1870 : Aug 2 2 11 2 2 7 0 := Z 0 0 2 (V (U p2)) p1869
lemma p1871 : Aug 2 11 11 9 22 0 0 := Z 0 2 7 (V p1870) (V p1663)
lemma p1872 : Aug 2 11 13 9 35 0 0 := Z 0 0 9 (V (U p1655)) p1871
lemma p1873 : Aug 2 11 15 9 48 0 0 := Z 0 0 9 (V (U p1655)) p1872
lemma p1874 : Aug 2 11 17 9 61 0 0 := Z 0 0 9 (V (U p1655)) p1873
lemma p1875 : Aug 2 11 18 9 68 0 0 := Z 0 0 9 (V (U p1868)) p1874
lemma p1876 : Aug 2 11 19 9 75 0 0 := Z 0 0 9 (V (U p1868)) p1875
lemma p1877 : Aug 2 11 20 9 82 0 0 := Z 0 0 9 (V (U p1868)) p1876
lemma p1878 : Aug 2 11 21 9 89 0 0 := Z 0 0 9 (V (U p1868)) p1877
lemma p1879 : Aug 1 11 20 0 89 0 7 := matrix_leaf (by decide)
lemma p1880 : Aug 1 2 9 0 4 7 0 := matrix_leaf (by decide)
lemma p1881 : Aug 1 2 9 0 9 5 0 := matrix_leaf (by decide)
lemma p1882 : Aug 2 7 7 2 14 1 5 := Z 5 1 1 (V (U p510)) (V p1843)
lemma p1883 : Aug 2 7 8 3 14 1 4 := Z 4 1 2 (V (U p510)) p1882
lemma p1884 : Aug 2 8 9 4 18 5 0 := Z 0 1 3 (V (U p1816)) (V p1883)
lemma p1885 : Aug 2 9 9 4 23 0 5 := Z 5 0 4 (V (U p1881)) (V p1884)
lemma p1886 : Aug 2 9 10 4 30 5 0 := Z 0 0 4 (V (U p1880)) (V p1885)
lemma p1887 : Aug 2 9 11 4 37 5 0 := Z 0 0 4 (V (U p1880)) p1886
lemma p1888 : Aug 1 9 9 0 18 0 7 := matrix_leaf (by decide)
lemma p1889 : Aug 3 5 6 2 10 6 1 := Z 1 0 2 (V (U p336)) (V p413)
lemma p1890 : Aug 3 5 7 2 14 6 1 := Z 1 0 2 (V (U p336)) p1889
lemma p1891 : Aug 3 7 7 3 20 1 5 := Z 5 1 2 (V (U p1697)) (V p1890)
lemma p1892 : Aug 3 7 9 4 24 7 0 := Z 0 1 3 (V (U p1677)) (V p1891)
lemma p1893 : Aug 3 9 9 6 28 0 5 := Z 5 2 4 (V (U p1552)) (V p1892)
lemma p1894 : Aug 2 6 8 4 14 2 0 := Z 0 0 4 (V (U p230)) p235
lemma p1895 : Aug 2 6 9 4 18 2 0 := Z 0 0 4 (V (U p230)) p1894
lemma p1896 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 (V (U p2)) p781
lemma p1897 : Aug 2 5 6 1 3 5 3 := Z 3 0 1 (V p1896) (V p733)
lemma p1898 : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U p83)) (V p179)
lemma p1899 : Aug 3 5 5 1 13 1 4 := Z 4 0 1 (V (U p1898)) (V (U p840))
lemma p1900 : Aug 5 5 6 2 2 8 12 := Z 12 1 1 (V (U p1899)) (V (U p1899))
lemma p1901 : Aug 5 6 7 3 13 15 1 := Z 1 1 2 (V (U p1897)) (V (U p1900))
lemma p1902 : Aug 6 7 7 6 17 2 10 := Z 10 3 3 (V (U p1586)) (V (U p1901))
lemma p1903 : Aug 6 9 9 12 22 0 10 := Z 10 4 8 (V (U p1895)) (V p1187)
lemma p1904 : Aug 9 9 9 18 0 15 16 := Z 16 6 12 (V (U p1893)) (V (U p1903))
lemma p1905 : Aug 9 9 10 18 16 22 0 := Z 0 0 18 (V (U p1888)) (U (V (U p1904)))
lemma p1906 : Aug 9 9 11 18 22 23 0 := Z 0 0 18 (V (U p1888)) (U p1905)
lemma p1907 : Aug 9 11 18 36 44 0 5 := Z 5 18 18 (V p1906) (V p1906)
lemma p1908 : Aug 9 11 20 40 49 0 1 := Z 1 4 36 (V (U p1887)) p1907
lemma p1909 : Aug 2 9 10 6 24 2 0 := Z 0 0 6 (V (U p1489)) (V p1364)
lemma p1910 : Aug 2 10 10 6 30 0 2 := Z 2 0 6 (V (U p1539)) (V p1909)
lemma p1911 : Aug 2 10 11 6 37 2 0 := Z 0 0 6 (V (U p1815)) (V p1910)
lemma p1912 : Aug 2 11 11 6 44 0 2 := Z 2 0 6 (V (U p1537)) (V p1911)
lemma p1913 : Aug 2 3 10 2 5 8 0 := Z 0 0 2 (V p83) p1609
lemma p1914 : Aug 1 3 8 0 6 6 0 := matrix_leaf (by decide)
lemma p1915 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma p1916 : Aug 2 3 6 1 9 3 0 := Z 0 1 0 (V (U p26)) p567
lemma p1917 : Aug 3 4 6 2 6 8 0 := Z 0 2 0 (V (U p825)) (V p1761)
lemma p1918 : Aug 3 6 6 3 9 0 7 := Z 7 1 2 (V (U p1916)) (V p1917)
lemma p1919 : Aug 3 6 7 3 14 7 0 := Z 0 0 3 (V (U p1915)) (V p1918)
lemma p1920 : Aug 3 6 8 3 19 7 0 := Z 0 0 3 (V (U p1915)) p1919
lemma p1921 : Aug 3 8 8 4 20 2 6 := Z 6 1 3 (V (U p1801)) (V p1920)
lemma p1922 : Aug 3 8 9 4 26 6 2 := Z 2 0 4 (V (U p1914)) (V p1921)
lemma p1923 : Aug 3 9 10 5 34 2 5 := Z 5 1 4 (V (U p1698)) (V p1922)
lemma p1924 : Aug 3 10 11 7 42 5 0 := Z 0 2 5 (V (U p1913)) (V p1923)
lemma p1925 : Aug 2 2 7 0 2 5 2 := Z 2 0 0 (V (U p2)) p1842
lemma p1926 : Aug 2 2 8 0 2 6 2 := Z 2 0 0 (V (U p2)) p1925
lemma p1927 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
lemma p1928 : Aug 2 6 6 1 6 3 5 := Z 5 0 1 (V (U p1748)) (V p1395)
lemma p1929 : Aug 2 6 7 1 6 4 5 := Z 5 0 1 (V (U p1748)) p1928
lemma p1930 : Aug 2 7 8 2 8 6 3 := Z 3 1 1 (V p1359) (V p1929)
lemma p1931 : Aug 2 8 8 2 8 4 6 := Z 6 0 2 (V (U p1927)) (V p1930)
lemma p1932 : Aug 2 8 10 2 10 8 4 := Z 4 0 2 (V p1926) (V p1931)
lemma p1933 : Aug 1 8 9 0 32 5 0 := matrix_leaf (by decide)
lemma p1934 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U (V (U p2))) p1376
lemma p1935 : Aug 2 2 7 0 3 4 2 := Z 2 0 0 (V (U p2)) p1934
lemma p1936 : Aug 2 6 6 0 9 3 6 := Z 6 0 0 (V (U p1748)) (V p1378)
lemma p1937 : Aug 2 6 7 0 9 4 6 := Z 6 0 0 (V (U p1748)) p1936
lemma p1938 : Aug 2 7 8 0 12 8 4 := Z 4 0 0 (V p1935) (V p1937)
lemma p1939 : Aug 2 8 8 0 12 5 8 := Z 8 0 0 (V (U p1927)) (V p1938)
lemma p1940 : Aug 1 7 8 0 24 0 4 := matrix_leaf (by decide)
lemma p1941 : Aug 2 3 7 0 10 5 1 := Z 1 0 0 (V (U p83)) p710
lemma p1942 : Aug 3 5 7 2 13 8 0 := Z 0 2 0 (V (U p1373)) (V p916)
lemma p1943 : Aug 3 7 7 2 18 1 8 := Z 8 0 2 (V (U p1941)) (V p1942)
lemma p1944 : Aug 2 5 5 1 5 2 4 := Z 4 0 1 (V (U p606)) (V p627)
lemma p1945 : Aug 5 5 5 5 1 5 6 := Z 6 1 4 (V (U p561)) (V (U p220))
lemma p1946 : Aug 5 5 7 6 8 9 0 := Z 0 1 5 (V (U p1944)) (U (V (U p1945)))
lemma p1947 : Aug 5 7 7 8 12 1 6 := Z 6 2 6 (V (U p603)) (V (U p1946))
lemma p1948 : Aug 7 7 8 10 2 14 10 := Z 10 2 8 (V (U p1943)) (V (U p1947))
lemma p1949 : Aug 7 8 8 10 2 14 14 := Z 14 0 10 (V (U p1940)) (V p1948)
lemma p1950 : Aug 8 8 9 10 19 22 2 := Z 2 0 10 (V (U p1939)) (V (U p1949))
lemma p1951 : Aug 8 9 9 10 24 2 22 := Z 22 0 10 (V (U p1933)) (V p1950)
lemma p1952 : Aug 8 9 10 10 29 2 22 := Z 22 0 10 (V (U p1933)) p1951
lemma p1953 : Aug 8 10 11 12 37 26 0 := Z 0 2 10 (V (U p1932)) (V p1952)
lemma p1954 : Aug 10 11 11 19 31 0 30 := Z 30 7 12 (V (U p1924)) (V (U p1953))
lemma p1955 : Aug 11 11 12 25 0 32 25 := Z 25 6 19 (V (U p1912)) (V (U p1954))
lemma p1956 : Aug 11 11 14 31 0 34 19 := Z 19 6 25 (V (U p1912)) p1955
lemma p1957 : Aug 11 11 16 37 0 36 13 := Z 13 6 31 (V (U p1912)) p1956
lemma p1958 : Aug 11 11 18 43 0 38 7 := Z 7 6 37 (V (U p1912)) p1957
lemma p1959 : Aug 11 11 20 49 0 40 1 := Z 1 6 43 (V (U p1912)) p1958
lemma p1960 : Aug 11 20 20 89 0 0 2 := Y 0 40 49 (U p1908) p1959
lemma p1961 : Aug 11 20 21 89 0 9 0 := Z 0 0 89 (V (U p1879)) (V p1960)
lemma p1962 : Aug 11 21 22 98 0 0 0 := Z 0 9 89 (V (U p1878)) (V p1961)
lemma p1963 : Aug 1 3 11 1 13 4 0 := matrix_leaf (by decide)
lemma p1964 : Aug 1 3 11 0 14 7 0 := matrix_leaf (by decide)
lemma p1965 : Aug 2 3 8 1 3 5 2 := Z 2 0 1 (V (U p7)) p1677
lemma p1966 : Aug 2 3 9 1 3 6 2 := Z 2 0 1 (V (U p7)) p1965
lemma p1967 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V (U p14)) p454
lemma p1968 : Aug 3 3 7 0 2 12 3 := Z 3 0 0 (V (U p14)) p1967
lemma p1969 : Aug 3 3 6 0 8 8 1 := Z 1 0 0 (V (U p180)) (U (V (U p180)))
lemma p1970 : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U p298)) (V p355)
lemma p1971 : Aug 3 6 7 1 19 1 7 := Z 7 0 1 (V p1969) (V p1970)
lemma p1972 : Aug 3 7 9 1 31 10 1 := Z 1 0 1 (V (U p1968)) (V p1971)
lemma p1973 : Aug 3 9 9 3 35 1 8 := Z 8 2 1 (V (U p1552)) (V p1972)
lemma p1974 : Aug 3 9 11 4 41 10 0 := Z 0 1 3 (V (U p1966)) (V p1973)
lemma p1975 : Aug 3 11 12 6 52 0 8 := Z 8 2 4 (V p1670) (V p1974)
lemma p1976 : Aug 3 11 15 8 63 0 6 := Z 6 2 6 (V p1670) p1975
lemma p1977 : Aug 3 11 18 10 74 0 4 := Z 4 2 8 (V p1670) p1976
lemma p1978 : Aug 3 11 21 12 85 0 2 := Z 2 2 10 (V p1670) p1977
lemma p1979 : Aug 3 11 22 12 92 0 2 := Z 2 0 12 (V (U p1964)) p1978
lemma p1980 : Aug 3 11 23 13 96 0 1 := Z 1 1 12 (V (U p1963)) p1979
lemma p1981 : Aug 3 11 24 14 100 0 0 := Z 0 1 13 (V (U p1963)) p1980
lemma p1982 : Aug 1 9 11 0 45 6 0 := matrix_leaf (by decide)
lemma p1983 : Aug 2 9 9 6 27 0 0 := Z 0 0 6 (V (U p1489)) (V p636)
lemma p1984 : Aug 2 9 10 6 33 0 0 := Z 0 0 6 (V (U p1489)) p1983
lemma p1985 : Aug 2 9 11 6 39 0 0 := Z 0 0 6 (V (U p1489)) p1984
lemma p1986 : Aug 1 3 9 0 15 4 0 := matrix_leaf (by decide)
lemma p1987 : Aug 1 3 7 0 12 3 0 := matrix_leaf (by decide)
lemma p1988 : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
lemma p1989 : Aug 3 5 5 1 3 3 8 := Z 8 0 1 (V (U p1988)) (V p374)
lemma p1990 : Aug 3 5 6 1 5 3 8 := Z 8 0 1 (V (U p1988)) p1989
lemma p1991 : Aug 3 6 7 2 8 10 2 := Z 2 1 1 (V (U p1676)) (V p1990)
lemma p1992 : Aug 3 7 7 2 11 2 10 := Z 10 0 2 (V (U p1987)) (V p1991)
lemma p1993 : Aug 3 7 8 2 14 2 10 := Z 10 0 2 (V (U p1987)) p1992
lemma p1994 : Aug 3 8 9 3 19 12 1 := Z 1 1 2 (V (U p1965)) (V p1993)
lemma p1995 : Aug 3 9 9 3 23 1 12 := Z 12 0 3 (V (U p1986)) (V p1994)
lemma p1996 : Aug 9 9 11 26 2 19 0 := Z 0 3 23 (V (U p1995)) (V (U p1530))
lemma p1997 : Aug 9 11 11 32 2 0 13 := Z 13 6 26 (V (U p1985)) (V p1996)
lemma p1998 : Aug 9 11 12 32 8 0 13 := Z 13 0 32 (V (U p1982)) p1997
lemma p1999 : Aug 9 11 13 32 14 0 13 := Z 13 0 32 (V (U p1982)) p1998
lemma p2000 : Aug 9 11 14 32 20 0 13 := Z 13 0 32 (V (U p1982)) p1999
lemma p2001 : Aug 9 11 15 32 26 0 13 := Z 13 0 32 (V (U p1982)) p2000
lemma p2002 : Aug 9 11 16 32 32 0 13 := Z 13 0 32 (V (U p1982)) p2001
lemma p2003 : Aug 9 11 17 32 38 0 13 := Z 13 0 32 (V (U p1982)) p2002
lemma p2004 : Aug 9 11 18 32 44 0 13 := Z 13 0 32 (V (U p1982)) p2003
lemma p2005 : Aug 9 11 19 32 50 0 13 := Z 13 0 32 (V (U p1982)) p2004
lemma p2006 : Aug 9 11 20 32 56 0 13 := Z 13 0 32 (V (U p1982)) p2005
lemma p2007 : Aug 9 11 21 32 62 0 13 := Z 13 0 32 (V (U p1982)) p2006
lemma p2008 : Aug 9 11 22 32 68 0 13 := Z 13 0 32 (V (U p1982)) p2007
lemma p2009 : Aug 2 5 6 3 3 3 1 := Z 1 1 2 (V p193) (V p610)
lemma p2010 : Aug 2 6 6 4 3 1 2 := Z 2 1 3 (V (U p192)) (V p2009)
lemma p2011 : Aug 2 6 7 5 3 1 1 := Z 1 1 4 (V (U p192)) p2010
lemma p2012 : Aug 2 7 8 6 4 2 0 := Z 0 1 5 (V p1747) (V p2011)
lemma p2013 : Aug 2 8 8 7 4 0 1 := Z 1 1 6 (V (U p1358)) (V p2012)
lemma p2014 : Aug 2 8 9 8 4 0 0 := Z 0 1 7 (V (U p1358)) p2013
lemma p2015 : Aug 2 9 9 8 9 0 0 := Z 0 0 8 (V (U p1357)) (V p2014)
lemma p2016 : Aug 2 9 10 8 14 0 0 := Z 0 0 8 (V (U p1357)) p2015
lemma p2017 : Aug 2 10 10 8 20 0 0 := Z 0 0 8 (V (U p1539)) (V p2016)
lemma p2018 : Aug 2 10 11 8 26 0 0 := Z 0 0 8 (V (U p1539)) p2017
lemma p2019 : Aug 2 11 11 8 33 0 0 := Z 0 0 8 (V (U p1537)) (V p2018)
lemma p2020 : Aug 2 11 12 8 40 0 0 := Z 0 0 8 (V (U p1537)) p2019
lemma p2021 : Aug 2 11 13 8 47 0 0 := Z 0 0 8 (V (U p1537)) p2020
lemma p2022 : Aug 2 11 14 8 54 0 0 := Z 0 0 8 (V (U p1537)) p2021
lemma p2023 : Aug 2 11 15 8 61 0 0 := Z 0 0 8 (V (U p1537)) p2022
lemma p2024 : Aug 1 2 11 1 10 0 0 := matrix_leaf (by decide)
lemma p2025 : Aug 2 2 11 0 11 11 0 := Z 0 0 0 (V (U p170)) (U p1654)
lemma p2026 : Aug 1 2 10 0 0 10 0 := matrix_leaf (by decide)
lemma p2027 : Aug 2 8 10 0 36 11 0 := Z 0 0 0 (V (U p1341)) p1350
lemma p2028 : Aug 2 10 10 0 45 0 11 := Z 11 0 0 (V p1654) (V p2027)
lemma p2029 : Aug 2 10 11 0 55 11 0 := Z 0 0 0 (V (U p2026)) (V p2028)
lemma p2030 : Aug 2 11 12 0 66 0 11 := Z 11 0 0 (V p2025) (V p2029)
lemma p2031 : Aug 2 11 13 1 66 0 10 := Z 10 1 0 (V (U p2024)) p2030
lemma p2032 : Aug 2 11 14 2 66 0 9 := Z 9 1 1 (V (U p2024)) p2031
lemma p2033 : Aug 2 11 11 1 55 0 10 := Z 10 1 0 (V (U p2024)) (V p2029)
lemma p2034 : Aug 2 11 12 2 55 0 9 := Z 9 1 1 (V (U p2024)) p2033
lemma p2035 : Aug 2 11 13 3 55 0 8 := Z 8 1 2 (V (U p2024)) p2034
lemma p2036 : Aug 2 11 12 6 51 0 2 := Z 2 0 6 (V (U p1537)) p1912
lemma p2037 : Aug 11 12 13 31 0 27 26 := Z 26 6 25 (V (U p2036)) (V p1955)
lemma p2038 : Aug 11 13 14 34 0 34 24 := Z 24 3 31 (V (U p2035)) (V p2037)
lemma p2039 : Aug 11 14 15 36 0 33 32 := Z 32 2 34 (V (U p2032)) (V p2038)
lemma p2040 : Aug 11 15 16 44 0 32 25 := Z 25 8 36 (V (U p2023)) (V p2039)
lemma p2041 : Aug 11 15 18 52 0 32 17 := Z 17 8 44 (V (U p2023)) p2040
lemma p2042 : Aug 11 15 20 60 0 32 9 := Z 9 8 52 (V (U p2023)) p2041
lemma p2043 : Aug 11 15 22 68 0 32 1 := Z 1 8 60 (V (U p2023)) p2042
lemma p2044 : Aug 11 22 24 100 0 14 0 := Z 0 32 68 (V (U p2008)) (V p2043)
lemma p2045 : Aug 11 24 25 114 0 0 0 := Z 0 14 100 (V (U p1981)) (V p2044)
lemma p2046 : Aug 1 2 3 0 1 3 0 := matrix_leaf (by decide)
lemma p2047 : Aug 2 3 11 1 13 9 0 := Z 0 0 1 (V (U p2046)) p1550
lemma p2048 : Aug 3 3 9 0 11 13 1 := Z 1 0 0 (V (U p180)) p1969
lemma p2049 : Aug 3 3 11 1 13 15 0 := Z 0 1 0 (V (U p270)) p2048
lemma p2050 : Aug 3 11 15 7 67 0 7 := Z 7 1 6 (V (U p2049)) p1975
lemma p2051 : Aug 3 11 18 9 78 0 5 := Z 5 2 7 (V p1670) p2050
lemma p2052 : Aug 3 11 21 11 89 0 3 := Z 3 2 9 (V p1670) p2051
lemma p2053 : Aug 3 11 24 13 100 0 1 := Z 1 2 11 (V p1670) p2052
lemma p2054 : Aug 3 11 26 14 109 0 0 := Z 0 1 13 (V (U p2047)) p2053
lemma p2055 : Aug 3 11 27 14 116 0 0 := Z 0 0 14 (V (U p1964)) p2054
lemma p2056 : Aug 2 4 6 1 6 5 1 := Z 1 0 1 (V p626) (V p216)
lemma p2057 : Aug 2 4 8 2 8 6 0 := Z 0 1 1 (V (U p6)) p2056
lemma p2058 : Aug 2 4 9 2 11 6 0 := Z 0 0 2 (V (U p215)) p2057
lemma p2059 : Aug 2 4 10 2 14 6 0 := Z 0 0 2 (V (U p215)) p2058
lemma p2060 : Aug 2 4 11 2 17 6 0 := Z 0 0 2 (V (U p215)) p2059
lemma p2061 : Aug 2 4 6 0 2 5 4 := Z 4 0 0 (V (U p609)) p1765
lemma p2062 : Aug 2 4 7 0 2 6 4 := Z 4 0 0 (V (U p609)) p2061
lemma p2063 : Aug 2 4 8 0 2 7 4 := Z 4 0 0 (V (U p609)) p2062
lemma p2064 : Aug 2 4 9 0 2 8 4 := Z 4 0 0 (V (U p609)) p2063
lemma p2065 : Aug 1 2 4 0 1 0 2 := matrix_leaf (by decide)
lemma p2066 : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U p353)) (V (U p98))
lemma p2067 : Aug 2 4 6 1 11 4 0 := Z 0 0 1 (V (U p781)) (V p2066)
lemma p2068 : Aug 2 4 8 1 14 6 0 := Z 0 0 1 (V (U p781)) p2067
lemma p2069 : Aug 2 4 9 1 14 8 0 := Z 0 0 1 (V (U p2065)) p2068
lemma p2070 : Aug 1 7 7 0 28 0 3 := matrix_leaf (by decide)
lemma p2071 : Aug 2 5 7 0 19 5 1 := Z 1 0 0 (V (U p1896)) (V p1233)
lemma p2072 : Aug 2 7 7 0 28 1 5 := Z 5 0 0 (V (U p1331)) (V p2071)
lemma p2073 : Aug 3 7 7 0 28 1 8 := X 28 0 0 p2070 p2072
lemma p2074 : Aug 4 7 7 0 28 1 11 := X 28 0 0 p2070 p2073
lemma p2075 : Aug 4 7 9 1 34 14 0 := Z 0 1 0 (V (U p1018)) (V p2074)
lemma p2076 : Aug 4 9 9 2 42 0 13 := Z 13 1 1 (V (U p2069)) (V p2075)
lemma p2077 : Aug 4 9 11 2 50 17 0 := Z 0 0 2 (V (U p2064)) (V p2076)
lemma p2078 : Aug 4 11 11 4 56 0 15 := Z 15 2 2 (V (U p2060)) (V p2077)
lemma p2079 : Aug 4 11 13 6 62 0 13 := Z 13 2 4 (V (U p2060)) p2078
lemma p2080 : Aug 4 11 15 8 68 0 11 := Z 11 2 6 (V (U p2060)) p2079
lemma p2081 : Aug 4 11 17 10 74 0 9 := Z 9 2 8 (V (U p2060)) p2080
lemma p2082 : Aug 4 11 19 12 80 0 7 := Z 7 2 10 (V (U p2060)) p2081
lemma p2083 : Aug 4 11 21 14 86 0 5 := Z 5 2 12 (V (U p2060)) p2082
lemma p2084 : Aug 4 11 23 16 92 0 3 := Z 3 2 14 (V (U p2060)) p2083
lemma p2085 : Aug 4 11 25 18 98 0 1 := Z 1 2 16 (V (U p2060)) p2084
lemma p2086 : Aug 1 2 11 0 10 6 0 := matrix_leaf (by decide)
lemma p2087 : Aug 1 2 10 1 9 0 0 := matrix_leaf (by decide)
lemma p2088 : Aug 2 2 9 1 4 4 1 := Z 1 0 1 (V (U p2)) (U p1816)
lemma p2089 : Aug 2 8 8 4 12 1 4 := Z 4 1 3 (V (U p1358)) (V p1582)
lemma p2090 : Aug 2 8 9 4 16 1 4 := Z 4 0 4 (V (U p1578)) p2089
lemma p2091 : Aug 2 9 10 5 20 5 0 := Z 0 1 4 (V p2088) (V p2090)
lemma p2092 : Aug 2 10 10 6 20 0 4 := Z 4 1 5 (V (U p2087)) (V p2091)
lemma p2093 : Aug 2 10 11 6 27 4 0 := Z 0 0 6 (V (U p1815)) (V p2092)
lemma p2094 : Aug 2 11 11 6 33 0 4 := Z 4 0 6 (V (U p2086)) (V p2093)
lemma p2095 : Aug 2 11 12 6 39 0 4 := Z 4 0 6 (V (U p2086)) p2094
lemma p2096 : Aug 2 11 13 6 45 0 4 := Z 4 0 6 (V (U p2086)) p2095
lemma p2097 : Aug 2 11 14 6 51 0 4 := Z 4 0 6 (V (U p2086)) p2096
lemma p2098 : Aug 2 11 15 6 57 0 4 := Z 4 0 6 (V (U p2086)) p2097
lemma p2099 : Aug 2 11 16 6 63 0 4 := Z 4 0 6 (V (U p2086)) p2098
lemma p2100 : Aug 2 11 17 6 69 0 4 := Z 4 0 6 (V (U p2086)) p2099
lemma p2101 : Aug 2 11 18 6 75 0 4 := Z 4 0 6 (V (U p2086)) p2100
lemma p2102 : Aug 2 11 19 6 81 0 4 := Z 4 0 6 (V (U p2086)) p2101
lemma p2103 : Aug 2 11 20 6 87 0 4 := Z 4 0 6 (V (U p2086)) p2102
lemma p2104 : Aug 2 11 21 6 93 0 4 := Z 4 0 6 (V (U p2086)) p2103
lemma p2105 : Aug 2 11 22 6 99 0 4 := Z 4 0 6 (V (U p2086)) p2104
lemma p2106 : Aug 2 11 23 6 105 0 4 := Z 4 0 6 (V (U p2086)) p2105
lemma p2107 : Aug 2 11 19 9 74 0 0 := Z 0 0 9 (V (U p1655)) p1874
lemma p2108 : Aug 2 11 21 9 87 0 0 := Z 0 0 9 (V (U p1655)) p2107
lemma p2109 : Aug 2 11 14 0 77 0 11 := Z 11 0 0 (V p2025) p2030
lemma p2110 : Aug 2 11 16 0 88 0 11 := Z 11 0 0 (V p2025) p2109
lemma p2111 : Aug 2 11 18 0 99 0 11 := Z 11 0 0 (V p2025) p2110
lemma p2112 : Aug 2 11 19 1 99 0 10 := Z 10 1 0 (V (U p2024)) p2111
lemma p2113 : Aug 2 11 20 2 99 0 9 := Z 9 1 1 (V (U p2024)) p2112
lemma p2114 : Aug 2 11 21 3 99 0 8 := Z 8 1 2 (V (U p2024)) p2113
lemma p2115 : Aug 2 4 6 1 4 3 3 := Z 3 0 1 (V (U p609)) p645
lemma p2116 : Aug 2 4 7 1 4 4 3 := Z 3 0 1 (V (U p609)) p2115
lemma p2117 : Aug 2 4 8 1 4 5 3 := Z 3 0 1 (V (U p609)) p2116
lemma p2118 : Aug 2 4 9 1 4 6 3 := Z 3 0 1 (V (U p609)) p2117
lemma p2119 : Aug 2 4 7 2 7 5 0 := Z 0 1 1 (V (U p6)) p627
lemma p2120 : Aug 2 4 8 2 10 5 0 := Z 0 0 2 (V (U p215)) p2119
lemma p2121 : Aug 2 4 9 2 13 5 0 := Z 0 0 2 (V (U p215)) p2120
lemma p2122 : Aug 2 4 6 1 2 4 3 := Z 3 0 1 (V (U p609)) p733
lemma p2123 : Aug 2 4 7 1 2 5 3 := Z 3 0 1 (V (U p609)) p2122
lemma p2124 : Aug 2 4 6 0 8 5 2 := Z 2 0 0 (V (U p215)) p804
lemma p2125 : Aug 2 4 7 0 11 5 2 := Z 2 0 0 (V (U p215)) p2124
lemma p2126 : Aug 3 5 5 0 15 1 5 := X 15 0 0 p1729 p1233
lemma p2127 : Aug 4 5 7 1 19 10 0 := Z 0 1 0 (V (U p299)) (V p1234)
lemma p2128 : Aug 4 7 7 1 24 2 10 := Z 10 0 1 (V (U p2125)) (V p2127)
lemma p2129 : Aug 4 7 9 2 29 13 1 := Z 1 1 1 (V (U p2123)) (V p2128)
lemma p2130 : Aug 4 9 9 4 34 1 11 := Z 11 2 2 (V (U p2121)) (V p2129)
lemma p2131 : Aug 4 9 11 5 40 14 0 := Z 0 1 4 (V (U p2118)) (V p2130)
lemma p2132 : Aug 4 11 11 7 46 0 12 := Z 12 2 5 (V (U p2060)) (V p2131)
lemma p2133 : Aug 4 11 13 9 52 0 10 := Z 10 2 7 (V (U p2060)) p2132
lemma p2134 : Aug 4 11 15 11 58 0 8 := Z 8 2 9 (V (U p2060)) p2133
lemma p2135 : Aug 4 11 17 13 64 0 6 := Z 6 2 11 (V (U p2060)) p2134
lemma p2136 : Aug 4 11 19 15 70 0 4 := Z 4 2 13 (V (U p2060)) p2135
lemma p2137 : Aug 2 11 16 8 68 0 0 := Z 0 0 8 (V (U p1537)) p2023
lemma p2138 : Aug 2 11 17 8 75 0 0 := Z 0 0 8 (V (U p1537)) p2137
lemma p2139 : Aug 2 11 15 3 66 0 8 := Z 8 1 2 (V (U p2024)) p2032
lemma p2140 : Aug 2 11 11 4 44 0 6 := Z 6 0 4 (V (U p2086)) (V p1829)
lemma p2141 : Aug 2 11 12 4 50 0 6 := Z 6 0 4 (V (U p2086)) p2140
lemma p2142 : Aug 2 11 13 4 56 0 6 := Z 6 0 4 (V (U p2086)) p2141
lemma p2143 : Aug 2 11 14 4 62 0 6 := Z 6 0 4 (V (U p2086)) p2142
lemma p2144 : Aug 2 11 15 4 68 0 6 := Z 6 0 4 (V (U p2086)) p2143
lemma p2145 : Aug 1 3 11 0 18 5 0 := matrix_leaf (by decide)
lemma p2146 : Aug 2 3 8 2 0 6 1 := Z 1 0 2 (V (U p7)) p1375
lemma p2147 : Aug 2 3 9 2 0 7 1 := Z 1 0 2 (V (U p7)) p2146
lemma p2148 : Aug 2 3 10 2 0 8 1 := Z 1 0 2 (V (U p7)) p2147
lemma p2149 : Aug 3 3 6 0 2 4 6 := Z 6 0 0 (V (U p289)) p1678
lemma p2150 : Aug 3 3 7 0 2 5 6 := Z 6 0 0 (V (U p289)) p2149
lemma p2151 : Aug 3 3 8 0 2 6 6 := Z 6 0 0 (V (U p289)) p2150
lemma p2152 : Aug 3 5 6 0 11 9 2 := Z 2 0 0 (V (U p1678)) (V (U p454))
lemma p2153 : Aug 3 6 6 0 14 2 9 := Z 9 0 0 (V (U p1558)) (V p2152)
lemma p2154 : Aug 3 6 7 0 17 2 9 := Z 9 0 0 (V (U p1558)) p2153
lemma p2155 : Aug 3 6 8 0 20 2 9 := Z 9 0 0 (V (U p1558)) p2154
lemma p2156 : Aug 3 8 9 0 26 15 2 := Z 2 0 0 (V (U p2151)) (V p2155)
lemma p2157 : Aug 3 9 9 0 30 2 15 := Z 15 0 0 (V (U p1986)) (V p2156)
lemma p2158 : Aug 3 9 10 0 34 2 15 := Z 15 0 0 (V (U p1986)) p2157
lemma p2159 : Aug 3 10 11 2 42 16 0 := Z 0 2 0 (V (U p2148)) (V p2158)
lemma p2160 : Aug 3 11 11 2 47 0 16 := Z 16 0 2 (V (U p2145)) (V p2159)
lemma p2161 : Aug 3 11 12 2 52 0 16 := Z 16 0 2 (V (U p2145)) p2160
lemma p2162 : Aug 3 11 13 2 57 0 16 := Z 16 0 2 (V (U p2145)) p2161
lemma p2163 : Aug 2 7 9 4 16 3 1 := Z 1 1 3 (V p1359) p1588
lemma p2164 : Aug 2 9 9 4 27 1 3 := Z 3 0 4 (V (U p1325)) (V p2163)
lemma p2165 : Aug 2 9 11 5 31 4 0 := Z 0 1 4 (V p2088) (V p2164)
lemma p2166 : Aug 2 11 11 5 44 0 4 := Z 4 0 5 (V (U p1655)) (V p2165)
lemma p2167 : Aug 2 2 10 0 7 13 0 := Z 0 0 0 (V (U p170)) p1325
lemma p2168 : Aug 2 2 7 0 3 11 0 := Z 0 0 0 (V (U p170)) p1344
lemma p2169 : Aug 2 2 8 0 3 13 0 := Z 0 0 0 (V (U p170)) p2168
lemma p2170 : Aug 2 6 8 0 9 13 0 := Z 0 0 0 (V (U p1343)) p1347
lemma p2171 : Aug 2 8 8 0 12 0 13 := Z 13 0 0 (V p2169) (V p2170)
lemma p2172 : Aug 2 8 9 0 20 13 0 := Z 0 0 0 (V (U p1341)) (V p2171)
lemma p2173 : Aug 2 8 10 0 28 13 0 := Z 0 0 0 (V (U p1341)) p2172
lemma p2174 : Aug 2 10 10 0 35 0 13 := Z 13 0 0 (V p2167) (V p2173)
lemma p2175 : Aug 2 10 11 0 45 13 0 := Z 0 0 0 (V (U p2026)) (V p2174)
lemma p2176 : Aug 2 6 7 3 6 2 3 := Z 3 0 3 (V (U p526)) p1570
lemma p2177 : Aug 2 7 8 4 8 4 1 := Z 1 1 3 (V p1359) (V p2176)
lemma p2178 : Aug 2 8 8 5 8 1 3 := Z 3 1 4 (V (U p1358)) (V p2177)
lemma p2179 : Aug 2 8 9 6 8 1 2 := Z 2 1 5 (V (U p1358)) p2178
lemma p2180 : Aug 2 9 10 6 19 2 1 := Z 1 0 6 (V (U p1325)) (V p2179)
lemma p2181 : Aug 2 8 9 1 27 8 1 := Z 1 0 1 (V (U p1926)) (V p1719)
lemma p2182 : Aug 2 9 9 2 27 1 7 := Z 7 1 1 (V (U p1460)) (V p2181)
lemma p2183 : Aug 2 7 7 1 14 2 6 := Z 6 0 1 (V (U p1718)) (V p1843)
lemma p2184 : Aug 4 5 5 2 4 5 7 := Z 7 1 1 (V (U p335)) (V (U p691))
lemma p2185 : Aug 5 5 6 3 8 10 3 := Z 3 1 2 (V (U p1522)) (V (U p2184))
lemma p2186 : Aug 5 6 7 6 11 4 5 := Z 5 3 3 (V (U p565)) (V (U p2185))
lemma p2187 : Aug 6 7 7 10 5 5 7 := Z 7 4 6 (V (U p439)) (V (U p2186))
lemma p2188 : Aug 7 7 8 11 9 11 4 := Z 4 1 10 (V (U p2183)) (U (V (U p2187)))
lemma p2189 : Aug 7 8 9 16 12 4 4 := Z 4 5 11 (V (U p1518)) (V (U p2188))
lemma p2190 : Aug 8 9 9 17 12 5 11 := Z 11 1 16 (V (U p2181)) (V (U p2189))
lemma p2191 : Aug 9 9 10 19 6 18 10 := Z 10 2 17 (V (U p2182)) (V (U p2190))
lemma p2192 : Aug 9 10 11 25 20 11 0 := Z 0 6 19 (V (U p2180)) (V (U p2191))
lemma p2193 : Aug 10 11 11 25 24 0 20 := Z 20 0 25 (V (U p2175)) (V (U p2192))
lemma p2194 : Aug 11 11 12 30 0 24 19 := Z 19 5 25 (V (U p2166)) (V (U p2193))
lemma p2195 : Aug 11 12 13 34 0 25 20 := Z 20 4 30 (V (U p2141)) (V p2194)
lemma p2196 : Aug 11 13 15 36 0 36 23 := Z 23 2 34 (V (U p2162)) (V p2195)
lemma p2197 : Aug 11 15 15 40 0 29 32 := Z 32 4 36 (V (U p2144)) (V p2196)
lemma p2198 : Aug 11 15 17 43 0 40 26 := Z 26 3 40 (V (U p2139)) (V p2197)
lemma p2199 : Aug 11 17 17 51 0 26 32 := Z 32 8 43 (V (U p2138)) (V p2198)
lemma p2200 : Aug 11 17 19 59 0 26 24 := Z 24 8 51 (V (U p2138)) p2199
lemma p2201 : Aug 11 19 21 74 0 28 11 := Z 11 15 59 (V (U p2136)) (V p2200)
lemma p2202 : Aug 11 21 21 77 0 19 25 := Z 25 3 74 (V (U p2114)) (V p2201)
lemma p2203 : Aug 11 21 23 86 0 25 10 := Z 10 9 77 (V (U p2108)) (V p2202)
lemma p2204 : Aug 11 23 23 92 0 14 19 := Z 19 6 86 (V (U p2106)) (V p2203)
lemma p2205 : Aug 11 23 25 98 0 18 13 := Z 13 6 92 (V (U p2106)) p2204
lemma p2206 : Aug 11 25 27 116 0 14 0 := Z 0 18 98 (V (U p2085)) (V p2205)
lemma p2207 : Aug 11 27 28 130 0 0 0 := Z 0 14 116 (V (U p2055)) (V p2206)
lemma p2208 : Aug 2 8 10 3 29 6 0 := Z 0 1 2 (V (U p1656)) (V p1845)
lemma p2209 : Aug 2 10 10 4 35 0 5 := Z 5 1 3 (V p1502) (V p2208)
lemma p2210 : Aug 2 10 11 4 43 5 0 := Z 0 0 4 (V (U p1823)) (V p2209)
lemma p2211 : Aug 2 11 11 4 50 0 5 := Z 5 0 4 (V (U p1868)) (V p2210)
lemma p2212 : Aug 2 3 10 1 3 7 2 := Z 2 0 1 (V (U p7)) p1966
lemma p2213 : Aug 3 4 4 1 5 3 3 := Z 3 0 1 (V (U p1396)) (V (U p327))
lemma p2214 : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U p1396)) p2213
lemma p2215 : Aug 3 6 7 2 14 7 2 := Z 2 1 1 (V (U p1676)) (V p594)
lemma p2216 : Aug 3 7 7 2 18 2 7 := Z 7 0 2 (V (U p1625)) (V p2215)
lemma p2217 : Aug 3 7 8 2 22 2 7 := Z 7 0 2 (V (U p1625)) p2216
lemma p2218 : Aug 3 8 9 3 27 9 1 := Z 1 1 2 (V (U p1965)) (V p2217)
lemma p2219 : Aug 3 9 9 3 32 1 9 := Z 9 0 3 (V (U p1800)) (V p2218)
lemma p2220 : Aug 3 9 10 3 37 1 9 := Z 9 0 3 (V (U p1800)) p2219
lemma p2221 : Aug 3 10 11 4 44 11 0 := Z 0 1 3 (V (U p2212)) (V p2220)
lemma p2222 : Aug 3 11 11 4 50 0 11 := Z 11 0 4 (V (U p1798)) (V p2221)
lemma p2223 : Aug 2 8 10 4 24 5 0 := Z 0 0 4 (V (U p1514)) p1884
lemma p2224 : Aug 2 8 11 4 30 5 0 := Z 0 0 4 (V (U p1514)) p2223
lemma p2225 : Aug 2 8 9 2 12 4 6 := Z 6 0 2 (V (U p1578)) p1931
lemma p2226 : Aug 2 6 7 2 12 1 4 := Z 4 0 2 (V (U p526)) p1847
lemma p2227 : Aug 2 7 8 3 16 5 0 := Z 0 1 2 (V (U p1359)) (V p2226)
lemma p2228 : Aug 2 8 8 4 16 0 4 := Z 4 1 3 (V (U p1358)) (V p2227)
lemma p2229 : Aug 2 8 9 4 22 4 0 := Z 0 0 4 (V (U p1514)) (V p2228)
lemma p2230 : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma p2231 : Aug 2 5 7 0 13 6 2 := Z 2 0 0 (V (U p2230)) p1378
lemma p2232 : Aug 4 5 5 0 15 2 6 := Z 6 0 0 (V (U p63)) (V (U p824))
lemma p2233 : Aug 5 5 5 0 2 8 15 := Z 15 0 0 (V (U p1729)) (V (U p2232))
lemma p2234 : Aug 5 5 7 2 11 18 0 := Z 0 2 0 (V (U p274)) (V (U p2233))
lemma p2235 : Aug 5 7 7 2 24 2 11 := Z 11 0 2 (V (U p2231)) (V (U p2234))
lemma p2236 : Aug 7 7 8 6 4 12 20 := Z 20 4 2 (U (V (U p1759))) (V (U p2235))
lemma p2237 : Aug 7 8 9 8 18 23 2 := Z 2 2 6 (V (U p1930)) (V (U p2236))
lemma p2238 : Aug 8 9 9 12 27 2 14 := Z 14 4 8 (V (U p2229)) (V (U p2237))
lemma p2239 : Aug 8 9 11 14 31 20 0 := Z 0 2 12 (V (U p2225)) (V p2238)
lemma p2240 : Aug 8 11 11 18 36 0 16 := Z 16 4 14 (V (U p2224)) (V p2239)
lemma p2241 : Aug 11 11 11 22 0 27 32 := Z 32 4 18 (V (U p2222)) (V (U p2240))
lemma p2242 : Aug 11 11 14 26 0 38 28 := Z 28 4 22 (V (U p2222)) p2241
lemma p2243 : Aug 11 11 17 30 0 49 24 := Z 24 4 26 (V (U p2222)) p2242
lemma p2244 : Aug 11 11 20 34 0 60 20 := Z 20 4 30 (V (U p2222)) p2243
lemma p2245 : Aug 11 11 23 38 0 71 16 := Z 16 4 34 (V (U p2222)) p2244
lemma p2246 : Aug 11 11 26 42 0 82 12 := Z 12 4 38 (V (U p2222)) p2245
lemma p2247 : Aug 11 11 29 46 0 93 8 := Z 8 4 42 (V (U p2222)) p2246
lemma p2248 : Aug 11 11 31 50 0 98 4 := Z 4 4 46 (V (U p2211)) p2247
lemma p2249 : Aug 11 11 33 54 0 103 0 := Z 0 4 50 (V (U p2211)) p2248
lemma p2250 : Aug 3 11 21 10 93 0 4 := Z 4 1 9 (V (U p2049)) p2051
lemma p2251 : Aug 2 3 7 1 6 2 2 := Z 2 0 1 (V (U p7)) p1693
lemma p2252 : Aug 2 3 8 1 6 3 2 := Z 2 0 1 (V (U p7)) p2251
lemma p2253 : Aug 2 3 9 1 6 4 2 := Z 2 0 1 (V (U p7)) p2252
lemma p2254 : Aug 2 3 10 1 6 5 2 := Z 2 0 1 (V (U p7)) p2253
lemma p2255 : Aug 3 5 6 4 3 3 3 := Z 3 1 3 (V (U p317)) (V p1439)
lemma p2256 : Aug 3 6 7 5 6 4 2 := Z 2 1 4 (V (U p1802)) (V p2255)
lemma p2257 : Aug 3 7 7 5 10 2 4 := Z 4 0 5 (V (U p1625)) (V p2256)
lemma p2258 : Aug 3 7 8 5 14 2 4 := Z 4 0 5 (V (U p1625)) p2257
lemma p2259 : Aug 3 8 9 6 17 6 1 := Z 1 1 5 (V (U p2252)) (V p2258)
lemma p2260 : Aug 3 9 9 6 22 1 6 := Z 6 0 6 (V (U p1800)) (V p2259)
lemma p2261 : Aug 3 9 10 6 27 1 6 := Z 6 0 6 (V (U p1800)) p2260
lemma p2262 : Aug 3 10 11 7 32 8 0 := Z 0 1 6 (V (U p2254)) (V p2261)
lemma p2263 : Aug 3 11 11 7 38 0 8 := Z 8 0 7 (V (U p1798)) (V p2262)
lemma p2264 : Aug 3 11 12 7 44 0 8 := Z 8 0 7 (V (U p1798)) p2263
lemma p2265 : Aug 3 11 13 7 50 0 8 := Z 8 0 7 (V (U p1798)) p2264
lemma p2266 : Aug 3 11 14 7 56 0 8 := Z 8 0 7 (V (U p1798)) p2265
lemma p2267 : Aug 3 11 15 7 62 0 8 := Z 8 0 7 (V (U p1798)) p2266
lemma p2268 : Aug 3 11 16 7 68 0 8 := Z 8 0 7 (V (U p1798)) p2267
lemma p2269 : Aug 3 11 17 7 74 0 8 := Z 8 0 7 (V (U p1798)) p2268
lemma p2270 : Aug 3 11 18 7 80 0 8 := Z 8 0 7 (V (U p1798)) p2269
lemma p2271 : Aug 2 6 6 1 3 4 5 := Z 5 0 1 (V (U p1748)) (V p1897)
lemma p2272 : Aug 2 6 7 1 3 5 5 := Z 5 0 1 (V (U p1748)) p2271
lemma p2273 : Aug 2 7 8 2 4 6 4 := Z 4 1 1 (V p1747) (V p2272)
lemma p2274 : Aug 2 8 8 2 4 5 6 := Z 6 0 2 (V (U p1927)) (V p2273)
lemma p2275 : Aug 2 8 9 2 4 6 6 := Z 6 0 2 (V (U p1927)) p2274
lemma p2276 : Aug 2 9 9 2 9 6 6 := Z 6 0 2 (V (U p1357)) (V p2275)
lemma p2277 : Aug 1 9 9 0 36 0 5 := matrix_leaf (by decide)
lemma p2278 : Aug 1 2 8 0 2 7 0 := matrix_leaf (by decide)
lemma p2279 : Aug 2 6 7 0 15 2 6 := Z 6 0 0 (V (U p526)) p1379
lemma p2280 : Aug 2 7 8 0 20 8 2 := Z 2 0 0 (V (U p1925)) (V p2279)
lemma p2281 : Aug 2 8 8 0 24 2 8 := Z 8 0 0 (V (U p1578)) (V p2280)
lemma p2282 : Aug 2 8 9 0 31 8 2 := Z 2 0 0 (V (U p2278)) (V p2281)
lemma p2283 : Aug 2 5 6 1 5 3 4 := Z 4 0 1 (V (U p606)) p1944
lemma p2284 : Aug 2 6 7 2 7 5 2 := Z 2 1 1 (V p625) (V p2283)
lemma p2285 : Aug 2 7 7 2 7 3 5 := Z 5 0 2 (V (U p1718)) (V p2284)
lemma p2286 : Aug 2 7 8 2 7 4 5 := Z 5 0 2 (V (U p1718)) p2285
lemma p2287 : Aug 1 5 6 0 5 5 0 := matrix_leaf (by decide)
lemma p2288 : Aug 2 5 6 2 14 2 0 := Z 0 0 2 (V (U p2230)) (V p744)
lemma p2289 : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U p1848) (U p665)
lemma p2290 : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U p1848)) (V p2289)
lemma p2291 : Aug 4 5 6 1 15 7 2 := Z 2 1 0 (V (U p733)) (V (U p2290))
lemma p2292 : Aug 5 6 6 3 9 2 13 := Z 13 2 1 (V (U p2288)) (V (U p2291))
lemma p2293 : Aug 5 6 7 3 14 13 2 := Z 2 0 3 (V (U p2287)) (V p2292)
lemma p2294 : Aug 6 7 7 7 14 2 10 := Z 10 4 3 (V (U p439)) (V (U p2293))
lemma p2295 : Aug 7 7 7 7 2 14 14 := Z 14 0 7 (V (U p240)) (V (U p2294))
lemma p2296 : Aug 7 7 8 7 2 18 14 := Z 14 0 7 (V (U p240)) p2295
lemma p2297 : Aug 7 8 9 9 22 19 0 := Z 0 2 7 (V (U p2286)) (V (U p2296))
lemma p2298 : Aug 8 9 9 9 27 2 22 := Z 22 0 9 (V (U p2282)) (V (U p2297))
lemma p2299 : Aug 9 9 9 9 2 27 27 := Z 27 0 9 (V (U p2277)) (V (U p2298))
lemma p2300 : Aug 9 9 11 11 33 33 0 := Z 0 2 9 (V (U p2276)) (V (U p2299))
lemma p2301 : Aug 9 11 18 22 66 0 22 := Z 22 11 11 (V p2300) (V p2300)
lemma p2302 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
lemma p2303 : Aug 2 8 9 3 9 6 3 := Z 3 1 2 (V p1656) (V p2286)
lemma p2304 : Aug 2 9 9 3 9 4 6 := Z 6 0 3 (V (U p2302)) (V p2303)
lemma p2305 : Aug 2 5 6 1 9 5 1 := Z 1 0 1 (V (U p1376)) (V p381)
lemma p2306 : Aug 2 6 6 1 12 1 5 := Z 5 0 1 (V (U p526)) (V p2305)
lemma p2307 : Aug 2 6 7 1 15 1 5 := Z 5 0 1 (V (U p526)) p2306
lemma p2308 : Aug 2 7 8 1 20 7 1 := Z 1 0 1 (V (U p1925)) (V p2307)
lemma p2309 : Aug 2 8 8 1 24 1 7 := Z 7 0 1 (V (U p1578)) (V p2308)
lemma p2310 : Aug 2 8 9 1 31 7 1 := Z 1 0 1 (V (U p2278)) (V p2309)
lemma p2311 : Aug 2 9 9 1 36 1 7 := Z 7 0 1 (V (U p1357)) (V p2310)
lemma p2312 : Aug 2 6 7 2 10 4 2 := Z 2 0 2 (V (U p230)) (V p1580)
lemma p2313 : Aug 2 7 7 2 14 2 4 := Z 4 0 2 (V (U p191)) (V p2312)
lemma p2314 : Aug 2 7 8 2 19 4 2 := Z 2 0 2 (V (U p1721)) (V p2313)
lemma p2315 : Aug 2 7 9 2 24 4 2 := Z 2 0 2 (V (U p1721)) p2314
lemma p2316 : Aug 3 5 7 1 4 9 5 := Z 5 0 1 (V (U p388)) (V p334)
lemma p2317 : Aug 3 7 7 2 4 7 8 := Z 8 1 1 (V (U p1554)) (V p2316)
lemma p2318 : Aug 1 6 7 0 21 0 3 := matrix_leaf (by decide)
lemma p2319 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U p1070)) (V (U p865))
lemma p2320 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U p516) (U p2319)
lemma p2321 : Aug 5 6 6 2 12 1 14 := Z 14 2 0 (V (U p2288)) (V (U p2320))
lemma p2322 : Aug 6 6 7 4 2 17 10 := Z 10 2 2 (V (U p650)) (V (U p2321))
lemma p2323 : Aug 6 7 7 4 2 13 17 := Z 17 0 4 (V (U p2318)) (V p2322)
lemma p2324 : Aug 7 7 9 6 20 25 0 := Z 0 2 4 (V (U p2317)) (V (U p2323))
lemma p2325 : Aug 7 9 9 8 29 2 18 := Z 18 2 6 (V (U p2315)) (V (U p2324))
lemma p2326 : Aug 9 9 9 9 3 25 28 := Z 28 1 8 (V (U p2311)) (V (U p2325))
lemma p2327 : Aug 9 9 11 12 31 32 0 := Z 0 3 9 (U (V (U p2304))) (V (U p2326))
lemma p2328 : Aug 9 11 18 24 64 0 19 := Z 19 12 12 (V (U p2327)) (V (U p2327))
lemma p2329 : Aug 11 18 18 46 0 41 42 := Z 42 22 24 (V (U p2301)) (V (U p2328))
lemma p2330 : Aug 11 18 21 53 0 50 34 := Z 34 7 46 (V (U p2270)) (V p2329)
lemma p2331 : Aug 11 21 21 63 0 38 40 := Z 40 10 53 (V (U p2250)) (V p2330)
lemma p2332 : Aug 11 21 24 73 0 42 30 := Z 30 10 63 (V (U p2250)) p2331
lemma p2333 : Aug 11 21 27 83 0 46 20 := Z 20 10 73 (V (U p2250)) p2332
lemma p2334 : Aug 11 21 30 93 0 50 10 := Z 10 10 83 (V (U p2250)) p2333
lemma p2335 : Aug 11 21 33 103 0 54 0 := Z 0 10 93 (V (U p2250)) p2334
lemma p2336 : Aug 11 32 33 157 0 0 0 := Y 0 54 103 p2249 p2335
lemma p2337 : Aug 2 7 8 2 20 6 0 := Z 0 1 1 (V (U p1747)) (V p2307)
lemma p2338 : Aug 2 8 8 2 24 0 6 := Z 6 0 2 (V (U p1578)) (V p2337)
lemma p2339 : Aug 2 8 10 2 30 8 0 := Z 0 0 2 (V (U p1926)) (V p2338)
lemma p2340 : Aug 2 8 11 2 37 8 0 := Z 0 0 2 (V (U p2278)) p2339
lemma p2341 : Aug 1 8 9 0 9 0 7 := matrix_leaf (by decide)
lemma p2342 : Aug 1 3 8 0 3 7 0 := matrix_leaf (by decide)
lemma p2343 : Aug 1 3 8 0 15 3 0 := matrix_leaf (by decide)
lemma p2344 : Aug 2 3 6 3 0 3 0 := Z 0 1 2 (V (U p8)) p1373
lemma p2345 : Aug 2 3 7 3 0 4 0 := Z 0 0 3 (V (U p7)) p2344
lemma p2346 : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
lemma p2347 : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
lemma p2348 : Aug 3 5 6 0 6 12 2 := Z 2 0 0 (V (U p1678)) (V (U p1678))
lemma p2349 : Aug 3 6 6 0 6 3 12 := Z 12 0 0 (V (U p2347)) (V p2348)
lemma p2350 : Aug 3 6 7 0 8 3 12 := Z 12 0 0 (V (U p2346)) p2349
lemma p2351 : Aug 3 7 8 3 12 12 0 := Z 0 3 0 (V (U p2345)) (V p2350)
lemma p2352 : Aug 3 8 8 3 15 0 12 := Z 12 0 3 (V (U p2343)) (V p2351)
lemma p2353 : Aug 3 8 9 3 22 12 0 := Z 0 0 3 (V (U p2342)) (V p2352)
lemma p2354 : Aug 1 6 8 0 6 7 0 := matrix_leaf (by decide)
lemma p2355 : Aug 1 6 8 0 30 3 0 := matrix_leaf (by decide)
lemma p2356 : Aug 2 6 7 3 3 3 3 := Z 3 0 3 (V (U p1748)) p1570
lemma p2357 : Aug 1 6 6 0 24 0 2 := matrix_leaf (by decide)
lemma p2358 : Aug 1 4 6 0 18 0 1 := matrix_leaf (by decide)
lemma p2359 : Aug 1 4 4 0 0 0 4 := matrix_leaf (by decide)
lemma p2360 : Aug 4 4 6 0 6 18 0 := Z 0 0 0 (V (U p2359)) p983
lemma p2361 : Aug 4 5 6 0 6 18 1 := Y 18 0 0 (U p2358) p2360
lemma p2362 : Aug 5 6 6 3 21 2 3 := Z 3 3 0 (V (U p2009)) (V (U p2361))
lemma p2363 : Aug 6 6 6 3 3 4 21 := Z 21 0 3 (V (U p2357)) (U (V (U p2362)))
lemma p2364 : Aug 6 6 7 3 3 6 21 := Z 21 0 3 (V (U p2357)) p2363
lemma p2365 : Aug 6 7 8 6 9 24 0 := Z 0 3 3 (V (U p2356)) (V (U p2364))
lemma p2366 : Aug 6 8 8 6 12 0 24 := Z 24 0 6 (V (U p2355)) (V p2365)
lemma p2367 : Aug 6 8 9 6 19 24 0 := Z 0 0 6 (V (U p2354)) (V p2366)
lemma p2368 : Aug 8 9 9 9 36 0 16 := Z 16 3 6 (V (U p2353)) (V (U p2367))
lemma p2369 : Aug 8 9 10 9 36 23 0 := Z 0 0 9 (V (U p2341)) (V p2368)
lemma p2370 : Aug 8 9 11 9 36 30 0 := Z 0 0 9 (V (U p2341)) p2369
lemma p2371 : Aug 8 11 11 11 44 0 28 := Z 28 2 9 (V (U p2340)) (V p2370)
lemma p2372 : Aug 8 11 13 13 52 0 26 := Z 26 2 11 (V (U p2340)) p2371
lemma p2373 : Aug 8 11 15 15 60 0 24 := Z 24 2 13 (V (U p2340)) p2372
lemma p2374 : Aug 8 11 17 17 68 0 22 := Z 22 2 15 (V (U p2340)) p2373
lemma p2375 : Aug 8 11 19 19 76 0 20 := Z 20 2 17 (V (U p2340)) p2374
lemma p2376 : Aug 8 11 21 21 84 0 18 := Z 18 2 19 (V (U p2340)) p2375
lemma p2377 : Aug 8 11 23 23 92 0 16 := Z 16 2 21 (V (U p2340)) p2376
lemma p2378 : Aug 8 11 25 25 100 0 14 := Z 14 2 23 (V (U p2340)) p2377
lemma p2379 : Aug 8 11 27 27 108 0 12 := Z 12 2 25 (V (U p2340)) p2378
lemma p2380 : Aug 8 11 29 29 116 0 10 := Z 10 2 27 (V (U p2340)) p2379
lemma p2381 : Aug 8 11 31 31 124 0 8 := Z 8 2 29 (V (U p2340)) p2380
lemma p2382 : Aug 8 11 33 33 132 0 6 := Z 6 2 31 (V (U p2340)) p2381
lemma p2383 : Aug 8 11 35 35 140 0 4 := Z 4 2 33 (V (U p2340)) p2382
lemma p2384 : Aug 8 11 37 37 148 0 2 := Z 2 2 35 (V (U p2340)) p2383
lemma p2385 : Aug 8 11 39 39 156 0 0 := Z 0 2 37 (V (U p2340)) p2384
lemma p2386 : Aug 2 2 9 1 2 6 1 := Z 1 0 1 (V (U p2)) p1656
lemma p2387 : Aug 2 9 10 7 10 3 0 := Z 0 1 6 (V p2386) (V p2179)
lemma p2388 : Aug 2 10 10 8 10 0 2 := Z 2 1 7 (V (U p2087)) (V p2387)
lemma p2389 : Aug 2 10 11 8 16 2 0 := Z 0 0 8 (V (U p1539)) (V p2388)
lemma p2390 : Aug 2 11 11 8 22 0 2 := Z 2 0 8 (V (U p2086)) (V p2389)
lemma p2391 : Aug 2 11 12 8 28 0 2 := Z 2 0 8 (V (U p2086)) p2390
lemma p2392 : Aug 2 11 13 8 34 0 2 := Z 2 0 8 (V (U p2086)) p2391
lemma p2393 : Aug 2 11 14 8 40 0 2 := Z 2 0 8 (V (U p2086)) p2392
lemma p2394 : Aug 2 11 15 8 46 0 2 := Z 2 0 8 (V (U p2086)) p2393
lemma p2395 : Aug 2 11 16 8 52 0 2 := Z 2 0 8 (V (U p2086)) p2394
lemma p2396 : Aug 2 11 17 8 58 0 2 := Z 2 0 8 (V (U p2086)) p2395
lemma p2397 : Aug 2 11 18 8 64 0 2 := Z 2 0 8 (V (U p2086)) p2396
lemma p2398 : Aug 2 11 19 8 70 0 2 := Z 2 0 8 (V (U p2086)) p2397
lemma p2399 : Aug 2 11 20 8 76 0 2 := Z 2 0 8 (V (U p2086)) p2398
lemma p2400 : Aug 2 11 21 8 82 0 2 := Z 2 0 8 (V (U p2086)) p2399
lemma p2401 : Aug 2 11 22 8 88 0 2 := Z 2 0 8 (V (U p2086)) p2400
lemma p2402 : Aug 2 11 23 8 94 0 2 := Z 2 0 8 (V (U p2086)) p2401
lemma p2403 : Aug 2 11 24 8 100 0 2 := Z 2 0 8 (V (U p2086)) p2402
lemma p2404 : Aug 2 11 25 8 106 0 2 := Z 2 0 8 (V (U p2086)) p2403
lemma p2405 : Aug 2 11 26 8 112 0 2 := Z 2 0 8 (V (U p2086)) p2404
lemma p2406 : Aug 2 11 27 8 118 0 2 := Z 2 0 8 (V (U p2086)) p2405
lemma p2407 : Aug 2 11 28 8 124 0 2 := Z 2 0 8 (V (U p2086)) p2406
lemma p2408 : Aug 2 11 29 8 130 0 2 := Z 2 0 8 (V (U p2086)) p2407
lemma p2409 : Aug 2 11 30 8 136 0 2 := Z 2 0 8 (V (U p2086)) p2408
lemma p2410 : Aug 2 11 31 8 142 0 2 := Z 2 0 8 (V (U p2086)) p2409
lemma p2411 : Aug 2 11 32 8 148 0 2 := Z 2 0 8 (V (U p2086)) p2410
lemma p2412 : Aug 1 11 31 0 155 0 6 := matrix_leaf (by decide)
lemma p2413 : Aug 1 11 29 0 145 0 6 := matrix_leaf (by decide)
lemma p2414 : Aug 1 11 27 0 135 0 6 := matrix_leaf (by decide)
lemma p2415 : Aug 1 11 25 0 125 0 6 := matrix_leaf (by decide)
lemma p2416 : Aug 1 11 23 0 115 0 6 := matrix_leaf (by decide)
lemma p2417 : Aug 1 11 21 0 105 0 6 := matrix_leaf (by decide)
lemma p2418 : Aug 1 11 19 0 95 0 6 := matrix_leaf (by decide)
lemma p2419 : Aug 2 5 8 2 12 6 0 := Z 0 1 1 (V (U p193)) p2305
lemma p2420 : Aug 2 5 10 2 15 8 0 := Z 0 0 2 (V (U p1376)) p2419
lemma p2421 : Aug 2 5 11 2 19 8 0 := Z 0 0 2 (V (U p2230)) p2420
lemma p2422 : Aug 1 5 9 0 9 0 4 := matrix_leaf (by decide)
lemma p2423 : Aug 2 3 5 3 0 2 0 := Z 0 1 2 (V (U p8)) p825
lemma p2424 : Aug 3 5 6 0 4 12 3 := Z 3 0 0 (V p1678) (V p1678)
lemma p2425 : Aug 3 5 8 3 6 12 0 := Z 0 3 0 (V (U p2423)) p2424
lemma p2426 : Aug 3 5 9 3 10 12 0 := Z 0 0 3 (V (U p336)) p2425
lemma p2427 : Aug 1 5 6 0 6 0 4 := matrix_leaf (by decide)
lemma p2428 : Aug 5 6 8 6 24 3 0 := Z 0 3 3 (V (U p2009)) p2362
lemma p2429 : Aug 5 6 9 6 24 7 0 := Z 0 0 6 (V (U p2427)) p2428
lemma p2430 : Aug 5 9 9 9 36 0 4 := Z 4 3 6 (V (U p2426)) (V p2429)
lemma p2431 : Aug 5 9 10 9 36 8 0 := Z 0 0 9 (V (U p2422)) (V p2430)
lemma p2432 : Aug 5 9 11 9 36 12 0 := Z 0 0 9 (V (U p2422)) p2431
lemma p2433 : Aug 5 11 11 11 44 0 10 := Z 10 2 9 (V (U p2421)) (V p2432)
lemma p2434 : Aug 5 11 13 13 52 0 8 := Z 8 2 11 (V (U p2421)) p2433
lemma p2435 : Aug 5 11 15 15 60 0 6 := Z 6 2 13 (V (U p2421)) p2434
lemma p2436 : Aug 5 11 17 17 68 0 4 := Z 4 2 15 (V (U p2421)) p2435
lemma p2437 : Aug 5 11 19 19 76 0 2 := Z 2 2 17 (V (U p2421)) p2436
lemma p2438 : Aug 1 11 13 0 65 0 6 := matrix_leaf (by decide)
lemma p2439 : Aug 1 11 11 0 55 0 6 := matrix_leaf (by decide)
lemma p2440 : Aug 2 8 8 4 8 2 4 := Z 4 1 3 (V (U p1358)) (V p1755)
lemma p2441 : Aug 2 8 9 4 13 4 2 := Z 2 0 4 (V (U p634)) (V p2440)
lemma p2442 : Aug 2 9 9 4 18 2 4 := Z 4 0 4 (V (U p1357)) (V p2441)
lemma p2443 : Aug 2 9 10 4 23 2 4 := Z 4 0 4 (V (U p1357)) p2442
lemma p2444 : Aug 2 2 9 0 5 13 0 := Z 0 0 0 (V (U p170)) p1342
lemma p2445 : Aug 2 5 7 1 5 4 4 := Z 4 0 1 (V (U p606)) p2283
lemma p2446 : Aug 2 7 7 1 14 4 4 := Z 4 0 1 (V (U p1331)) (V p2445)
lemma p2447 : Aug 2 7 9 1 23 4 4 := Z 4 0 1 (V (U p1331)) p2446
lemma p2448 : Aug 2 9 9 1 36 4 4 := Z 4 0 1 (V (U p2444)) (V p2447)
lemma p2449 : Aug 2 7 7 3 14 0 4 := Z 4 1 2 (V (U p510)) (V p640)
lemma p2450 : Aug 2 7 8 4 14 0 3 := Z 3 1 3 (V (U p510)) p2449
lemma p2451 : Aug 7 7 8 14 4 4 7 := Z 7 0 14 (V (U p240)) (U p244)
lemma p2452 : Aug 7 8 9 18 4 10 0 := Z 0 4 14 (V (U p2450)) (V p2451)
lemma p2453 : Aug 8 9 9 22 15 0 0 := Z 0 4 18 (V (U p1884)) (V (U p2452))
lemma p2454 : Aug 9 9 10 23 4 4 14 := Z 14 1 22 (V (U p2448)) (V (U p2453))
lemma p2455 : Aug 9 10 11 27 6 18 0 := Z 0 4 23 (V (U p2443)) (V p2454)
lemma p2456 : Aug 10 11 11 33 22 0 0 := Z 0 6 27 (V (U p2093)) (V (U p2455))
lemma p2457 : Aug 11 11 11 33 0 6 22 := Z 22 0 33 (V (U p2439)) (V (U p2456))
lemma p2458 : Aug 11 11 12 33 0 12 22 := Z 22 0 33 (V (U p2439)) p2457
lemma p2459 : Aug 11 12 13 39 0 26 6 := Z 6 6 33 (V (U p2095)) (V p2458)
lemma p2460 : Aug 11 13 13 39 0 12 26 := Z 26 0 39 (V (U p2438)) (V p2459)
lemma p2461 : Aug 11 13 14 39 0 18 26 := Z 26 0 39 (V (U p2438)) p2460
lemma p2462 : Aug 11 14 15 45 0 30 12 := Z 12 6 39 (V (U p2097)) (V p2461)
lemma p2463 : Aug 11 14 17 51 0 34 6 := Z 6 6 45 (V (U p2097)) p2462
lemma p2464 : Aug 11 14 19 57 0 38 0 := Z 0 6 51 (V (U p2097)) p2463
lemma p2465 : Aug 11 19 19 76 0 2 19 := Z 19 19 57 (V (U p2437)) (V p2464)
lemma p2466 : Aug 11 19 20 76 0 8 19 := Z 19 0 76 (V (U p2418)) p2465
lemma p2467 : Aug 11 20 21 84 0 21 0 := Z 0 8 76 (V (U p2399)) (V p2466)
lemma p2468 : Aug 11 21 21 84 0 6 21 := Z 21 0 84 (V (U p2417)) (V p2467)
lemma p2469 : Aug 11 21 22 84 0 12 21 := Z 21 0 84 (V (U p2417)) p2468
lemma p2470 : Aug 11 22 23 92 0 23 4 := Z 4 8 84 (V (U p2401)) (V p2469)
lemma p2471 : Aug 11 23 23 92 0 10 23 := Z 23 0 92 (V (U p2416)) (V p2470)
lemma p2472 : Aug 11 23 24 92 0 16 23 := Z 23 0 92 (V (U p2416)) p2471
lemma p2473 : Aug 11 24 25 100 0 25 8 := Z 8 8 92 (V (U p2403)) (V p2472)
lemma p2474 : Aug 11 25 25 100 0 14 25 := Z 25 0 100 (V (U p2415)) (V p2473)
lemma p2475 : Aug 11 25 26 100 0 20 25 := Z 25 0 100 (V (U p2415)) p2474
lemma p2476 : Aug 11 26 27 108 0 27 12 := Z 12 8 100 (V (U p2405)) (V p2475)
lemma p2477 : Aug 11 27 27 108 0 18 27 := Z 27 0 108 (V (U p2414)) (V p2476)
lemma p2478 : Aug 11 27 28 108 0 24 27 := Z 27 0 108 (V (U p2414)) p2477
lemma p2479 : Aug 11 28 29 116 0 29 16 := Z 16 8 108 (V (U p2407)) (V p2478)
lemma p2480 : Aug 11 29 29 116 0 22 29 := Z 29 0 116 (V (U p2413)) (V p2479)
lemma p2481 : Aug 11 29 30 116 0 28 29 := Z 29 0 116 (V (U p2413)) p2480
lemma p2482 : Aug 11 30 31 124 0 31 20 := Z 20 8 116 (V (U p2409)) (V p2481)
lemma p2483 : Aug 11 31 31 124 0 26 31 := Z 31 0 124 (V (U p2412)) (V p2482)
lemma p2484 : Aug 11 31 32 124 0 32 31 := Z 31 0 124 (V (U p2412)) p2483
lemma p2485 : Aug 11 32 33 132 0 33 24 := Z 24 8 124 (V (U p2411)) (V p2484)
lemma p2486 : Aug 11 32 35 140 0 35 16 := Z 16 8 132 (V (U p2411)) p2485
lemma p2487 : Aug 11 32 37 148 0 37 8 := Z 8 8 140 (V (U p2411)) p2486
lemma p2488 : Aug 11 32 39 156 0 39 0 := Z 0 8 148 (V (U p2411)) p2487
lemma p2489 : Aug 11 39 40 195 0 0 0 := Z 0 39 156 (V (U p2385)) (V p2488)
lemma p2490 : Aug 2 2 9 2 1 6 0 := Z 0 0 2 (V (U p2)) p1505
lemma p2491 : Aug 2 7 8 4 4 4 2 := Z 2 1 3 (V p1747) (V p2356)
lemma p2492 : Aug 2 8 8 5 4 2 3 := Z 3 1 4 (V (U p1358)) (V p2491)
lemma p2493 : Aug 2 8 9 6 4 2 2 := Z 2 1 5 (V (U p1358)) p2492
lemma p2494 : Aug 2 9 10 8 5 2 0 := Z 0 2 6 (V p2490) (V p2493)
lemma p2495 : Aug 2 10 10 9 5 0 1 := Z 1 1 8 (V (U p2087)) (V p2494)
lemma p2496 : Aug 2 10 11 10 5 0 0 := Z 0 1 9 (V (U p2087)) p2495
lemma p2497 : Aug 2 11 11 10 11 0 0 := Z 0 0 10 (V (U p2086)) (V p2496)
lemma p2498 : Aug 2 11 12 10 17 0 0 := Z 0 0 10 (V (U p2086)) p2497
lemma p2499 : Aug 2 11 13 10 23 0 0 := Z 0 0 10 (V (U p2086)) p2498
lemma p2500 : Aug 2 11 14 10 29 0 0 := Z 0 0 10 (V (U p2086)) p2499
lemma p2501 : Aug 2 11 15 10 35 0 0 := Z 0 0 10 (V (U p2086)) p2500
lemma p2502 : Aug 2 11 16 10 41 0 0 := Z 0 0 10 (V (U p2086)) p2501
lemma p2503 : Aug 2 11 17 10 47 0 0 := Z 0 0 10 (V (U p2086)) p2502
lemma p2504 : Aug 2 11 18 10 53 0 0 := Z 0 0 10 (V (U p2086)) p2503
lemma p2505 : Aug 2 11 19 10 59 0 0 := Z 0 0 10 (V (U p2086)) p2504
lemma p2506 : Aug 2 11 20 10 65 0 0 := Z 0 0 10 (V (U p2086)) p2505
lemma p2507 : Aug 2 11 21 10 71 0 0 := Z 0 0 10 (V (U p2086)) p2506
lemma p2508 : Aug 2 11 22 10 77 0 0 := Z 0 0 10 (V (U p2086)) p2507
lemma p2509 : Aug 2 11 23 10 83 0 0 := Z 0 0 10 (V (U p2086)) p2508
lemma p2510 : Aug 2 11 24 10 89 0 0 := Z 0 0 10 (V (U p2086)) p2509
lemma p2511 : Aug 2 11 25 10 95 0 0 := Z 0 0 10 (V (U p2086)) p2510
lemma p2512 : Aug 2 11 26 10 101 0 0 := Z 0 0 10 (V (U p2086)) p2511
lemma p2513 : Aug 2 11 27 10 107 0 0 := Z 0 0 10 (V (U p2086)) p2512
lemma p2514 : Aug 2 11 28 10 113 0 0 := Z 0 0 10 (V (U p2086)) p2513
lemma p2515 : Aug 2 11 29 10 119 0 0 := Z 0 0 10 (V (U p2086)) p2514
lemma p2516 : Aug 2 11 30 10 125 0 0 := Z 0 0 10 (V (U p2086)) p2515
lemma p2517 : Aug 2 11 31 10 131 0 0 := Z 0 0 10 (V (U p2086)) p2516
lemma p2518 : Aug 2 11 32 10 137 0 0 := Z 0 0 10 (V (U p2086)) p2517
lemma p2519 : Aug 2 11 33 10 143 0 0 := Z 0 0 10 (V (U p2086)) p2518
lemma p2520 : Aug 2 11 34 10 149 0 0 := Z 0 0 10 (V (U p2086)) p2519
lemma p2521 : Aug 2 11 35 10 155 0 0 := Z 0 0 10 (V (U p2086)) p2520
lemma p2522 : Aug 2 11 36 10 161 0 0 := Z 0 0 10 (V (U p2086)) p2521
lemma p2523 : Aug 2 11 37 10 167 0 0 := Z 0 0 10 (V (U p2086)) p2522
lemma p2524 : Aug 2 11 38 10 173 0 0 := Z 0 0 10 (V (U p2086)) p2523
lemma p2525 : Aug 2 11 39 10 179 0 0 := Z 0 0 10 (V (U p2086)) p2524
lemma p2526 : Aug 2 11 40 10 185 0 0 := Z 0 0 10 (V (U p2086)) p2525
lemma p2527 : Aug 2 11 41 10 191 0 0 := Z 0 0 10 (V (U p2086)) p2526
lemma p2528 : Aug 2 11 42 10 197 0 0 := Z 0 0 10 (V (U p2086)) p2527
lemma p2529 : Aug 2 11 43 10 203 0 0 := Z 0 0 10 (V (U p2086)) p2528
lemma p2530 : Aug 2 11 44 10 209 0 0 := Z 0 0 10 (V (U p2086)) p2529
lemma p2531 : Aug 2 11 45 10 215 0 0 := Z 0 0 10 (V (U p2086)) p2530
lemma p2532 : Aug 2 11 46 10 221 0 0 := Z 0 0 10 (V (U p2086)) p2531
lemma p2533 : Aug 2 11 47 10 227 0 0 := Z 0 0 10 (V (U p2086)) p2532
lemma p2534 : Aug 2 11 48 10 233 0 0 := Z 0 0 10 (V (U p2086)) p2533
lemma p2535 : Aug 2 11 49 10 239 0 0 := Z 0 0 10 (V (U p2086)) p2534
lemma p2536 : Aug 2 11 50 10 245 0 0 := Z 0 0 10 (V (U p2086)) p2535
lemma p2537 : Aug 1 11 49 0 245 0 6 := matrix_leaf (by decide)
lemma p2538 : Aug 1 11 47 0 235 0 6 := matrix_leaf (by decide)
lemma p2539 : Aug 1 11 45 0 225 0 6 := matrix_leaf (by decide)
lemma p2540 : Aug 1 11 43 0 215 0 6 := matrix_leaf (by decide)
lemma p2541 : Aug 2 7 9 2 25 5 1 := Z 1 0 2 (V (U p2168)) (V p1882)
lemma p2542 : Aug 2 9 9 2 36 1 5 := Z 5 0 2 (V (U p1325)) (V p2541)
lemma p2543 : Aug 2 7 9 4 15 2 2 := Z 2 0 4 (V (U p191)) p1573
lemma p2544 : Aug 3 6 7 2 20 4 2 := Z 2 1 1 (V (U p1608)) (V p1152)
lemma p2545 : Aug 3 7 7 2 25 2 4 := Z 4 0 2 (V (U p1756)) (V p2544)
lemma p2546 : Aug 1 4 7 0 8 5 0 := matrix_leaf (by decide)
lemma p2547 : Aug 1 4 6 0 6 0 3 := matrix_leaf (by decide)
lemma p2548 : Aug 2 4 6 3 3 3 0 := Z 0 1 2 (V p6) (V p194)
lemma p2549 : Aug 4 4 4 0 2 2 12 := Z 12 0 0 (U (V (U p1307))) (V (U p1309))
lemma p2550 : Aug 4 4 6 2 4 14 0 := Z 0 2 0 (V (U p1726)) (V p2549)
lemma p2551 : Aug 4 6 6 5 17 0 1 := Z 1 3 2 (V (U p2548)) (V (U p2550))
lemma p2552 : Aug 4 6 7 5 17 3 1 := Z 1 0 5 (V (U p2547)) p2551
lemma p2553 : Aug 4 7 7 5 22 1 3 := Z 3 0 5 (V (U p2546)) (V p2552)
lemma p2554 : Aug 7 7 7 7 5 5 20 := Z 20 2 5 (V (U p2545)) (U (V (U p2553)))
lemma p2555 : Aug 7 7 9 12 7 20 0 := Z 0 5 7 (U (V (U p1332))) (V p2554)
lemma p2556 : Aug 7 9 9 16 22 2 3 := Z 3 4 12 (V (U p2543)) (V (U p2555))
lemma p2557 : Aug 9 9 9 18 4 7 20 := Z 20 2 16 (V (U p2542)) (U (V (U p2556)))
lemma p2558 : Aug 9 9 11 25 4 20 0 := Z 0 7 18 (V (U p1334)) (V p2557)
lemma p2559 : Aug 9 11 11 31 4 0 14 := Z 14 6 25 (V (U p1985)) (V p2558)
lemma p2560 : Aug 9 11 13 37 4 0 8 := Z 8 6 31 (V (U p1985)) p2559
lemma p2561 : Aug 9 11 15 43 4 0 2 := Z 2 6 37 (V (U p1985)) p2560
lemma p2562 : Aug 9 11 16 43 10 0 2 := Z 2 0 43 (V (U p1982)) p2561
lemma p2563 : Aug 9 11 17 43 16 0 2 := Z 2 0 43 (V (U p1982)) p2562
lemma p2564 : Aug 9 11 18 43 22 0 2 := Z 2 0 43 (V (U p1982)) p2563
lemma p2565 : Aug 9 11 19 43 28 0 2 := Z 2 0 43 (V (U p1982)) p2564
lemma p2566 : Aug 9 11 20 43 34 0 2 := Z 2 0 43 (V (U p1982)) p2565
lemma p2567 : Aug 9 11 21 43 40 0 2 := Z 2 0 43 (V (U p1982)) p2566
lemma p2568 : Aug 9 11 22 43 46 0 2 := Z 2 0 43 (V (U p1982)) p2567
lemma p2569 : Aug 9 11 23 43 52 0 2 := Z 2 0 43 (V (U p1982)) p2568
lemma p2570 : Aug 9 11 24 43 58 0 2 := Z 2 0 43 (V (U p1982)) p2569
lemma p2571 : Aug 9 11 25 43 64 0 2 := Z 2 0 43 (V (U p1982)) p2570
lemma p2572 : Aug 9 11 26 43 70 0 2 := Z 2 0 43 (V (U p1982)) p2571
lemma p2573 : Aug 9 11 27 43 76 0 2 := Z 2 0 43 (V (U p1982)) p2572
lemma p2574 : Aug 9 11 28 43 82 0 2 := Z 2 0 43 (V (U p1982)) p2573
lemma p2575 : Aug 9 11 29 43 88 0 2 := Z 2 0 43 (V (U p1982)) p2574
lemma p2576 : Aug 9 11 30 43 94 0 2 := Z 2 0 43 (V (U p1982)) p2575
lemma p2577 : Aug 9 11 31 43 100 0 2 := Z 2 0 43 (V (U p1982)) p2576
lemma p2578 : Aug 9 11 32 43 106 0 2 := Z 2 0 43 (V (U p1982)) p2577
lemma p2579 : Aug 9 11 33 43 112 0 2 := Z 2 0 43 (V (U p1982)) p2578
lemma p2580 : Aug 9 11 34 43 118 0 2 := Z 2 0 43 (V (U p1982)) p2579
lemma p2581 : Aug 9 11 35 43 124 0 2 := Z 2 0 43 (V (U p1982)) p2580
lemma p2582 : Aug 9 11 36 43 130 0 2 := Z 2 0 43 (V (U p1982)) p2581
lemma p2583 : Aug 9 11 37 43 136 0 2 := Z 2 0 43 (V (U p1982)) p2582
lemma p2584 : Aug 9 11 38 43 142 0 2 := Z 2 0 43 (V (U p1982)) p2583
lemma p2585 : Aug 9 11 39 43 148 0 2 := Z 2 0 43 (V (U p1982)) p2584
lemma p2586 : Aug 9 11 40 43 154 0 2 := Z 2 0 43 (V (U p1982)) p2585
lemma p2587 : Aug 9 11 41 43 160 0 2 := Z 2 0 43 (V (U p1982)) p2586
lemma p2588 : Aug 9 11 42 43 166 0 2 := Z 2 0 43 (V (U p1982)) p2587
lemma p2589 : Aug 9 11 43 43 172 0 2 := Z 2 0 43 (V (U p1982)) p2588
lemma p2590 : Aug 2 11 33 8 154 0 2 := Z 2 0 8 (V (U p2086)) p2411
lemma p2591 : Aug 2 11 34 8 160 0 2 := Z 2 0 8 (V (U p2086)) p2590
lemma p2592 : Aug 2 11 35 8 166 0 2 := Z 2 0 8 (V (U p2086)) p2591
lemma p2593 : Aug 1 11 35 0 175 0 6 := matrix_leaf (by decide)
lemma p2594 : Aug 1 11 33 0 165 0 6 := matrix_leaf (by decide)
lemma p2595 : Aug 11 33 33 132 0 30 33 := Z 33 0 132 (V (U p2594)) (V p2485)
lemma p2596 : Aug 11 33 34 132 0 36 33 := Z 33 0 132 (V (U p2594)) p2595
lemma p2597 : Aug 11 34 35 140 0 35 28 := Z 28 8 132 (V (U p2591)) (V p2596)
lemma p2598 : Aug 11 35 35 140 0 34 35 := Z 35 0 140 (V (U p2593)) (V p2597)
lemma p2599 : Aug 11 35 37 148 0 37 26 := Z 26 8 140 (V (U p2592)) (V p2598)
lemma p2600 : Aug 11 35 39 156 0 39 18 := Z 18 8 148 (V (U p2592)) p2599
lemma p2601 : Aug 11 35 41 164 0 41 10 := Z 10 8 156 (V (U p2592)) p2600
lemma p2602 : Aug 11 35 43 172 0 43 2 := Z 2 8 164 (V (U p2592)) p2601
lemma p2603 : Aug 11 43 44 215 0 4 0 := Z 0 43 172 (V (U p2589)) (V p2602)
lemma p2604 : Aug 11 43 45 215 0 10 0 := Z 0 0 215 (V (U p2540)) p2603
lemma p2605 : Aug 11 45 45 225 0 0 0 := Z 0 10 215 (V (U p2531)) (V p2604)
lemma p2606 : Aug 11 45 46 225 0 6 0 := Z 0 0 225 (V (U p2539)) p2605
lemma p2607 : Aug 11 45 47 225 0 12 0 := Z 0 0 225 (V (U p2539)) p2606
lemma p2608 : Aug 11 47 47 235 0 0 2 := Z 2 10 225 (V (U p2533)) (V p2607)
lemma p2609 : Aug 11 47 48 235 0 8 0 := Z 0 0 235 (V (U p2538)) (V p2608)
lemma p2610 : Aug 11 47 49 235 0 14 0 := Z 0 0 235 (V (U p2538)) p2609
lemma p2611 : Aug 11 49 49 245 0 0 4 := Z 4 10 235 (V (U p2535)) (V p2610)
lemma p2612 : Aug 11 49 50 245 0 10 0 := Z 0 0 245 (V (U p2537)) (V p2611)
lemma p2613 : Aug 11 50 51 255 0 0 0 := Z 0 10 245 (V (U p2536)) (V p2612)
lemma p2614 : Aug 5 7 8 2 2 14 17 := Z 17 1 1 (V (U p859)) (V (U p859))
lemma p2615 : Aug 3 4 6 0 14 6 1 := Z 1 0 0 (V (U p865)) (V (U p865))
lemma p2616 : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U p377)) (V (U p971))
lemma p2617 : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U p956)) (V (U p2616))
lemma p2618 : Aug 4 6 7 1 14 1 13 := Z 13 0 1 (V (U p2615)) (V p2617)
lemma p2619 : Aug 6 7 8 2 2 26 13 := Z 13 1 1 (V (U p2618)) (V (U p2618))
lemma p2620 : Aug 7 8 11 4 40 30 0 := Z 0 2 2 (V (U p2614)) (V (U p2619))
lemma p2621 : Aug 3 4 8 0 0 12 6 := Z 6 0 0 p258 p258
lemma p2622 : Aug 2 3 4 1 5 0 2 := Z 2 0 1 (V p9) (V p71)
lemma p2623 : Aug 3 4 4 1 0 5 5 := Z 5 0 1 (V (U p62)) (V (U p2622))
lemma p2624 : Aug 3 4 8 1 0 11 5 := Z 5 0 1 p258 p2623
lemma p2625 : Aug 3 8 8 1 0 11 11 := Z 11 0 1 (V p2621) (V p2624)
lemma p2626 : Aug 4 4 8 0 16 16 0 := Z 0 0 0 (V (U p260)) (V (U p260))
lemma p2627 : Aug 4 8 8 0 32 0 16 := Z 16 0 0 (V p2626) (V p2626)
lemma p2628 : Aug 2 4 8 0 16 8 0 := Z 0 0 0 (V p259) (V p259)
lemma p2629 : Aug 2 8 8 0 32 0 8 := Z 8 0 0 (V p2628) (V p2628)
lemma p2630 : Aug 2 4 8 0 14 7 1 := Z 1 0 0 (V p176) (V p354)
lemma p2631 : Aug 2 4 8 0 18 7 0 := Z 0 0 0 (V p259) (V p377)
lemma p2632 : Aug 2 8 8 0 32 1 7 := Z 7 0 0 (V p2630) (V p2631)
lemma p2633 : Aug 4 8 8 0 32 1 15 := X 32 0 0 p2629 p2632
lemma p2634 : Aug 8 8 8 0 1 31 32 := Z 32 0 0 (V (U p2627)) (V (U p2633))
lemma p2635 : Aug 8 8 11 1 42 43 0 := Z 0 1 0 (V (U p2625)) (V (U p2634))
lemma p2636 : Aug 8 11 15 5 72 0 39 := Z 39 4 1 (V (U p2620)) (V p2635)
lemma p2637 : Aug 4 5 6 0 11 2 11 := Y 2 0 0 (U p2061) (U p952)
lemma p2638 : Aug 5 5 6 0 1 11 15 := Z 15 0 0 (V (U p293)) (V (U p2126))
lemma p2639 : Aug 5 6 9 0 3 26 11 := Z 11 0 0 (V (U p2637)) (V p2638)
lemma p2640 : Aug 6 9 11 3 45 28 0 := Z 0 0 3 (V (U p2639)) (V (U p883))
lemma p2641 : Aug 3 4 9 1 1 16 3 := Z 3 0 1 (V p787) p374
lemma p2642 : Aug 3 4 5 0 0 5 8 := Z 8 0 0 (V (U p786)) (V p941)
lemma p2643 : Aug 3 5 9 2 1 15 3 := Z 3 0 2 (V p2642) (V p323)
lemma p2644 : Aug 3 9 9 3 2 6 14 := Z 14 1 2 (V p2641) (V p2643)
lemma p2645 : Aug 4 4 8 0 14 18 0 := Z 0 0 0 (V (U p862)) (V (U p260))
lemma p2646 : Aug 4 5 8 1 20 13 0 := Z 0 1 0 (V (U p299)) p2320
lemma p2647 : Aug 4 8 9 1 38 0 13 := Z 13 0 1 (V (U p2645)) (V p2646)
lemma p2648 : Aug 3 4 4 0 12 0 3 := Z 3 0 0 (V (U p741)) (V (U p741))
lemma p2649 : Aug 4 4 5 0 0 5 12 := Z 12 0 0 (V (U p1306)) (V (U p2648))
lemma p2650 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U p259)) (V (U p265))
lemma p2651 : Aug 4 5 8 0 15 20 0 := Z 0 0 0 (V (U p2649)) (V (U p2650))
lemma p2652 : Aug 5 5 5 0 4 10 11 := Y 10 0 0 (U p303) (U p916)
lemma p2653 : Aug 5 5 8 1 14 18 3 := Z 3 1 0 (V (U p455)) (V (U p2652))
lemma p2654 : Aug 5 8 9 1 38 3 14 := Z 14 0 1 (V (U p2651)) (V (U p2653))
lemma p2655 : Aug 8 9 9 2 3 27 37 := Z 37 1 1 (V (U p2647)) (V (U p2654))
lemma p2656 : Aug 9 9 11 5 41 43 0 := Z 0 3 2 (U (V (U p2644))) (V (U p2655))
lemma p2657 : Aug 9 11 15 8 69 0 40 := Z 40 3 5 (V (U p2640)) (V p2656)
lemma p2658 : Aug 11 15 17 13 0 79 64 := Z 64 5 8 (V (U p2636)) (V (U p2657))
lemma p2659 : Aug 5 6 8 2 0 17 13 := Z 13 0 2 (V (U p847)) (V (U p791))
lemma p2660 : Aug 2 3 6 0 9 6 0 := Z 0 0 0 (V p282) (V p290)
lemma p2661 : Aug 2 6 6 0 18 0 6 := Z 6 0 0 (V p2660) (V p2660)
lemma p2662 : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U p781)) (V p354)
lemma p2663 : Aug 2 6 6 0 18 1 5 := Z 5 0 0 (V (U p512)) (V p2662)
lemma p2664 : Aug 4 6 6 0 18 1 11 := X 18 0 0 p2661 p2663
lemma p2665 : Aug 6 6 8 0 2 22 18 := Z 18 0 0 (V (U p2664)) (V (U p2664))
lemma p2666 : Aug 6 8 11 2 39 31 0 := Z 0 2 0 (V (U p2659)) (V (U p2665))
lemma p2667 : Aug 6 11 16 4 78 0 29 := Z 29 2 2 (V p2666) (V p2666)
lemma p2668 : Aug 2 5 5 0 10 0 6 := Z 6 0 0 (V p301) (V p283)
lemma p2669 : Aug 2 5 5 0 10 1 5 := Z 5 0 0 (V p278) (V p1898)
lemma p2670 : Aug 4 5 5 0 10 1 11 := X 10 0 0 p2668 p2669
lemma p2671 : Aug 5 5 8 0 3 21 10 := Z 10 0 0 (V (U p2670)) (V (U p723))
lemma p2672 : Aug 2 5 8 3 0 5 2 := Z 2 1 2 (V p299) (V p1727)
lemma p2673 : Aug 5 6 8 3 17 0 13 := Y 0 3 0 (U p2672) (U p939)
lemma p2674 : Aug 5 8 11 3 38 23 0 := Z 0 0 3 (V (U p2671)) (V p2673)
lemma p2675 : Aug 8 11 11 5 54 0 36 := Z 36 3 2 (V (U p2674)) (V (U p2666))
lemma p2676 : Aug 11 11 16 10 0 72 49 := Z 49 5 5 (V (U p2675)) (V (U p2675))
lemma p2677 : Aug 11 16 17 14 0 78 68 := Z 68 4 10 (V (U p2667)) (V p2676)
lemma p2678 : Aug 11 17 31 27 0 132 65 := Z 65 13 14 (V p2658) (V p2677)
lemma p2679 : Aug 4 5 7 0 21 0 8 := Z 8 0 0 (V (U p858)) (V (U p788))
lemma p2680 : Aug 5 7 8 0 0 16 21 := Z 21 0 0 (V (U p2679)) (V (U p2679))
lemma p2681 : Aug 3 4 6 0 12 9 0 := Z 0 0 0 (V (U p857)) (V (U p941))
lemma p2682 : Aug 4 4 6 0 12 12 0 := Z 0 0 0 (V (U p258)) (V (U p258))
lemma p2683 : Aug 4 6 7 0 21 0 12 := Z 12 0 0 (V (U p2681)) (V p2682)
lemma p2684 : Aug 6 7 8 0 0 24 21 := Z 21 0 0 (V (U p2683)) (V (U p2683))
lemma p2685 : Aug 7 8 11 0 40 42 0 := Z 0 0 0 (V (U p2680)) (V (U p2684))
lemma p2686 : Aug 5 8 8 4 4 14 14 := Z 14 2 2 (V (U p798)) (V (U p798))
lemma p2687 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U p956)) (V (U p776))
lemma p2688 : Aug 4 6 8 2 20 0 10 := Z 10 1 1 (V p2687) (V p2687)
lemma p2689 : Aug 2 4 4 0 8 2 2 := Z 2 0 0 (V (U p151)) (V (U p151))
lemma p2690 : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U p354)) (V (U p2689))
lemma p2691 : Aug 4 4 6 1 8 10 2 := Z 2 1 0 (U (V (U p644))) (V (U p2690))
lemma p2692 : Aug 4 6 8 2 20 4 7 := Z 7 1 1 (V (U p2691)) (V (U p2691))
lemma p2693 : Aug 6 8 8 4 4 17 18 := Z 18 2 2 (V (U p2688)) (V (U p2692))
lemma p2694 : Aug 8 8 11 8 31 32 0 := Z 0 4 4 (V (U p2686)) (V (U p2693))
lemma p2695 : Aug 8 11 15 8 73 0 32 := Z 32 0 8 (V (U p2685)) (V p2694)
lemma p2696 : Aug 3 5 5 0 10 1 8 := X 10 0 0 p51 p2669
lemma p2697 : Aug 5 5 7 0 2 19 10 := Z 10 0 0 (V (U p2696)) (V (U p2670))
lemma p2698 : Aug 5 7 9 1 3 17 18 := Z 18 1 0 (V (U p859)) (V p2697)
lemma p2699 : Aug 4 6 7 2 17 0 10 := Z 10 1 1 (V (U p1970)) (V p2687)
lemma p2700 : Aug 3 3 5 0 0 5 6 := Z 6 0 0 (V (U p290)) p291
lemma p2701 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U p282)) (V p291)
lemma p2702 : Aug 3 5 6 0 15 9 0 := Z 0 0 0 (V (U p2700)) (V (U p2701))
lemma p2703 : Aug 4 5 6 1 14 9 1 := Z 1 0 1 (V (U p387)) (V (U p374))
lemma p2704 : Aug 5 6 7 1 18 1 14 := Z 14 0 1 (V (U p2702)) (V (U p2703))
lemma p2705 : Aug 6 7 9 3 1 24 16 := Z 16 2 1 (V (U p2699)) (V (U p2704))
lemma p2706 : Aug 7 9 11 4 41 34 0 := Z 0 1 3 (V (U p2698)) (V (U p2705))
lemma p2707 : Aug 3 5 8 0 19 3 6 := Z 6 0 0 (V p1003) (V p942)
lemma p2708 : Aug 5 8 9 2 3 19 17 := Z 17 0 2 (V (U p2707)) (V p2659)
lemma p2709 : Aug 4 6 8 0 24 0 12 := Z 12 0 0 (V p2682) (V p2682)
lemma p2710 : Aug 4 5 6 0 12 12 2 := Z 2 0 0 (V (U p387)) (V (U p387))
lemma p2711 : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U p171)) (V (U p17))
lemma p2712 : Aug 3 4 5 2 1 3 5 := Z 5 2 0 (V (U p2711)) (V p865)
lemma p2713 : Aug 4 5 6 3 9 9 0 := Z 0 1 2 (V (U p318)) (V (U p2712))
lemma p2714 : Aug 5 6 8 3 21 2 9 := Z 9 0 3 (V (U p2710)) (V (U p2713))
lemma p2715 : Aug 6 8 9 3 2 21 21 := Z 21 0 3 (V (U p2709)) (V (U p2714))
lemma p2716 : Aug 8 9 11 5 40 38 0 := Z 0 2 3 (V (U p2708)) (V (U p2715))
lemma p2717 : Aug 9 11 15 9 72 0 36 := Z 36 4 5 (V (U p2706)) (V (U p2716))
lemma p2718 : Aug 11 15 17 17 0 68 64 := Z 64 8 9 (V (U p2695)) (V (U p2717))
lemma p2719 : Aug 8 11 16 16 62 0 24 := Z 24 8 8 (V p2694) (V p2694)
lemma p2720 : Aug 4 5 5 2 9 0 8 := Z 8 0 2 (V (U p277)) (V (U p1005))
lemma p2721 : Aug 5 5 8 4 1 15 7 := Z 7 2 2 (V (U p2720)) (V (U p734))
lemma p2722 : Aug 5 8 9 4 5 15 15 := Z 15 0 4 (V (U p789)) (V p2721)
lemma p2723 : Aug 4 4 6 1 7 11 2 := Z 2 1 0 (V (U p644)) (V (U p2690))
lemma p2724 : Aug 4 6 8 1 19 2 11 := Z 11 0 1 (V p2682) (V p2723)
lemma p2725 : Aug 4 5 6 2 12 8 1 := Z 1 1 1 (V (U p318)) (V (U p318))
lemma p2726 : Aug 5 6 8 4 16 2 10 := Z 10 2 2 (V (U p2725)) (V (U p2725))
lemma p2727 : Aug 6 8 9 5 4 21 15 := Z 15 1 4 (V (U p2724)) (V (U p2726))
lemma p2728 : Aug 9 11 16 18 60 0 27 := Z 27 9 9 (V (U p2370)) (V (U p2370))
lemma p2729 : Aug 11 16 17 34 0 51 44 := Z 44 16 18 (V (U p2719)) (V (U p2728))
lemma p2730 : Aug 11 17 31 51 0 108 34 := Z 34 17 34 (V p2718) (V p2729)
lemma p2731 : Aug 11 31 34 78 0 99 81 := Z 81 27 51 (V p2678) (V p2730)
lemma p2732 : Aug 5 5 7 1 3 15 10 := Y 15 1 0 (U p900) (U p1004)
lemma p2733 : Aug 5 7 9 3 3 18 13 := Z 13 2 1 (V (U p1006)) (V p2732)
lemma p2734 : Aug 4 6 7 1 19 0 11 := Z 11 0 1 (V (U p2681)) (V p2687)
lemma p2735 : Aug 5 6 7 2 18 3 10 := Z 10 2 0 (V (U p1889)) (V (U p2710))
lemma p2736 : Aug 6 7 9 3 3 21 17 := Z 17 1 2 (V (U p2734)) (V (U p2735))
lemma p2737 : Aug 7 9 11 6 39 30 0 := Z 0 3 3 (V (U p2733)) (V (U p2736))
lemma p2738 : Aug 3 5 8 1 18 4 4 := Z 4 0 1 (V p722) (V p691)
lemma p2739 : Aug 5 8 9 3 4 17 16 := Z 16 1 2 (V (U p2738)) (V p2659)
lemma p2740 : Aug 3 4 5 0 3 4 7 := Z 7 0 0 (V (U p567)) (V p865)
lemma p2741 : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U p672)) (V p1070)
lemma p2742 : Aug 4 5 6 0 13 10 3 := Z 3 0 0 (V (U p2740)) (V (U p2741))
lemma p2743 : Aug 4 5 6 2 11 10 0 := Z 0 0 2 (V (U p387)) (V (U p806))
lemma p2744 : Aug 5 6 8 2 20 3 11 := Z 11 0 2 (V (U p2742)) (V (U p2743))
lemma p2745 : Aug 6 8 9 4 3 21 18 := Z 18 2 2 (V (U p2688)) (V (U p2744))
lemma p2746 : Aug 8 9 11 7 38 34 0 := Z 0 3 4 (V (U p2739)) (V (U p2745))
lemma p2747 : Aug 9 11 15 13 64 0 32 := Z 32 6 7 (V (U p2737)) (V (U p2746))
lemma p2748 : Aug 11 15 18 26 0 64 51 := Z 51 13 13 (V (U p2747)) (V (U p2747))
lemma p2749 : Aug 9 11 16 14 68 0 31 := Z 31 7 7 (V (U p2746)) (V (U p2746))
lemma p2750 : Aug 11 16 18 28 0 62 54 := Z 54 14 14 (V (U p2749)) (V (U p2749))
lemma p2751 : Aug 11 18 31 54 0 105 36 := Z 36 26 28 (V p2748) (V p2750)
lemma p2752 : Aug 11 31 35 81 0 101 78 := Z 78 27 54 (V p2678) (V p2751)
lemma p2753 : Aug 11 31 69 159 0 200 0 := Z 0 78 81 p2731 p2752
lemma p2754 : Aug 3 4 6 0 0 6 8 := Z 8 0 0 (V p941) (V p941)
lemma p2755 : Aug 3 6 9 0 2 17 6 := Z 6 0 0 (V p2754) (V p375)
lemma p2756 : Aug 3 6 8 1 25 9 0 := Z 0 0 1 (V (U p873)) (V p992)
lemma p2757 : Aug 2 3 6 0 0 6 3 := Z 3 0 0 p288 p288
lemma p2758 : Aug 2 6 6 1 0 5 5 := Z 5 0 1 (V p2757) (V p1168)
lemma p2759 : Aug 2 3 6 0 6 6 1 := Z 1 0 0 (V p179) (V p179)
lemma p2760 : Aug 2 6 6 0 15 1 6 := Z 6 0 0 (V p2759) (V p2660)
lemma p2761 : Aug 4 6 6 0 15 1 13 := X 15 0 0 p517 p2760
lemma p2762 : Aug 6 6 6 0 1 15 20 := Y 15 0 0 (U p517) (U p2761)
lemma p2763 : Aug 6 6 8 1 20 25 0 := Z 0 1 0 (V (U p2758)) (V (U p2762))
lemma p2764 : Aug 6 8 9 2 29 0 24 := Z 24 1 1 (V (U p2756)) (V p2763)
lemma p2765 : Aug 6 9 11 2 46 30 0 := Z 0 0 2 (V (U p2755)) (V p2764)
lemma p2766 : Aug 4 4 6 0 8 16 0 := Z 0 0 0 (V (U p787)) (V (U p787))
lemma p2767 : Aug 4 5 6 2 16 6 0 := Z 0 1 1 (V (U p374)) (V (U p374))
lemma p2768 : Aug 4 6 9 2 32 0 6 := Z 6 0 2 (V (U p2766)) (V p2767)
lemma p2769 : Aug 4 5 6 0 10 16 0 := Z 0 0 0 (V (U p2642)) (V (U p2642))
lemma p2770 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U p492)) (V p567)
lemma p2771 : Aug 2 5 6 1 17 3 0 := Z 0 1 0 (V (U p273)) (V p2770)
lemma p2772 : Aug 3 5 6 0 18 6 1 := Z 1 0 0 (V (U p322)) (V (U p322))
lemma p2773 : Aug 5 5 6 1 9 17 1 := Y 17 1 0 (U p2771) (U p2772)
lemma p2774 : Aug 5 6 9 1 33 1 9 := Z 9 0 1 (V (U p2769)) (V (U p2773))
lemma p2775 : Aug 6 9 9 3 1 15 31 := Z 31 2 1 (V (U p2768)) (V (U p2774))
lemma p2776 : Aug 9 9 11 4 43 44 0 := Z 0 1 3 (V (U p995)) (U (V (U p2775)))
lemma p2777 : Aug 9 11 15 6 73 0 42 := Z 42 2 4 (V (U p2765)) (V p2776)
lemma p2778 : Aug 4 5 7 0 14 0 12 := Z 12 0 0 (V (U p942)) (V p788)
lemma p2779 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U p2669) (U p916)
lemma p2780 : Aug 5 5 7 2 3 12 10 := Z 10 2 0 (V (U p744)) p2779
lemma p2781 : Aug 5 7 9 2 3 22 12 := Z 12 0 2 (V (U p2778)) (V p2780)
lemma p2782 : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U p787)) (V (U p258))
lemma p2783 : Aug 4 6 7 0 23 1 10 := Z 10 0 0 (V (U p2319)) (V (U p2782))
lemma p2784 : Aug 3 5 6 3 8 6 0 := Z 0 1 2 (V (U p1086)) (V (U p337))
lemma p2785 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V p62) (V p786)
lemma p2786 : Aug 4 5 6 0 11 14 1 := Y 14 0 0 (U p2785) (U p2615)
lemma p2787 : Aug 5 6 7 3 20 1 8 := Z 8 3 0 (V (U p2784)) (V (U p2786))
lemma p2788 : Aug 6 7 9 3 2 18 20 := Z 20 0 3 (V (U p2783)) (V (U p2787))
lemma p2789 : Aug 7 9 11 5 40 32 0 := Z 0 2 3 (V (U p2781)) (V (U p2788))
lemma p2790 : Aug 4 5 8 1 15 1 10 := Z 10 1 0 (V (U p866)) p2670
lemma p2791 : Aug 5 5 8 2 2 14 11 := Z 11 1 1 (V (U p893)) (V (U p893))
lemma p2792 : Aug 5 8 9 3 3 21 13 := Z 13 1 2 (V (U p2790)) (V p2791)
lemma p2793 : Aug 4 6 8 2 24 0 8 := Z 8 1 1 (V (U p957)) (V (U p957))
lemma p2794 : Aug 4 5 6 1 10 11 2 := Z 2 0 1 (V (U p2740)) (V (U p318))
lemma p2795 : Aug 5 6 8 1 25 3 10 := Z 10 0 1 (V (U p2786)) (V (U p2794))
lemma p2796 : Aug 6 8 9 3 3 18 23 := Z 23 2 1 (V (U p2793)) (V (U p2795))
lemma p2797 : Aug 8 9 11 6 39 36 0 := Z 0 3 3 (V (U p2792)) (V (U p2796))
lemma p2798 : Aug 9 11 15 11 68 0 34 := Z 34 5 6 (V (U p2789)) (V (U p2797))
lemma p2799 : Aug 11 15 18 17 0 76 62 := Z 62 6 11 (V (U p2777)) (V (U p2798))
lemma p2800 : Aug 3 3 8 1 9 11 0 := Z 0 0 1 (V (U p839)) (U p412)
lemma p2801 : Aug 3 8 9 2 36 0 8 := Z 8 1 1 (V (U p2800)) (V p2756)
lemma p2802 : Aug 3 6 9 0 3 12 9 := Z 9 0 0 (V p262) (V p389)
lemma p2803 : Aug 6 8 9 0 38 3 20 := Y 3 0 0 (U p2802) (U p2639)
lemma p2804 : Aug 8 9 9 2 3 28 36 := Z 36 2 0 (V (U p2801)) (V (U p2803))
lemma p2805 : Aug 9 9 11 5 42 42 0 := Z 0 3 2 (U (V (U p2644))) (V (U p2804))
lemma p2806 : Aug 9 11 18 10 84 0 37 := Z 37 5 5 (V p2805) (V p2805)
lemma p2807 : Aug 3 5 5 1 13 0 5 := Z 5 0 1 (V (U p283)) (V (U p412))
lemma p2808 : Aug 3 5 9 2 23 0 4 := Z 4 1 1 (V p866) p2807
lemma p2809 : Aug 5 5 6 2 0 10 12 := Z 12 1 1 (V (U p2807)) (V (U p2807))
lemma p2810 : Aug 5 6 9 4 0 21 8 := Z 8 2 2 (V (U p945)) (V p2809)
lemma p2811 : Aug 5 9 9 6 0 12 19 := Z 19 2 4 (V (U p2808)) (V p2810)
lemma p2812 : Aug 4 6 9 0 21 1 14 := Z 14 0 0 (V p2782) (V p2786)
lemma p2813 : Aug 3 4 5 0 0 10 4 := Z 4 0 0 (V (U p373)) (V p857)
lemma p2814 : Aug 4 5 6 0 15 12 0 := Z 0 0 0 (V (U p2642)) (V (U p2813))
lemma p2815 : Aug 3 5 5 0 5 4 8 := Z 8 0 0 (V (U p710)) (V p454)
lemma p2816 : Aug 3 5 5 0 5 5 7 := Z 7 0 0 (V (U p316)) (V p333)
lemma p2817 : Aug 5 5 6 0 9 15 5 := Z 5 0 0 (V (U p2815)) (V (U p2816))
lemma p2818 : Aug 5 6 9 0 21 5 15 := Z 15 0 0 (V (U p2814)) (V p2817)
lemma p2819 : Aug 6 9 9 0 6 21 29 := Y 21 0 0 (U p2812) (U p2818)
lemma p2820 : Aug 9 9 11 6 40 41 0 := Z 0 6 0 (U (V (U p2811))) (V (U p2819))
lemma p2821 : Aug 9 11 18 12 82 0 34 := Z 34 6 6 (V (U p2820)) (V (U p2820))
lemma p2822 : Aug 11 18 18 22 0 71 72 := Z 72 10 12 (V (U p2806)) (V (U p2821))
lemma p2823 : Aug 11 18 33 39 0 134 54 := Z 54 17 22 (V p2799) (V p2822)
lemma p2824 : Aug 9 11 15 10 70 0 35 := Z 35 5 5 (V (U p2789)) (V (U p2716))
lemma p2825 : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U p279)) (V (U p791))
lemma p2826 : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
lemma p2827 : Aug 3 6 6 0 18 1 8 := X 18 0 0 p2826 p2663
lemma p2828 : Aug 6 6 6 0 2 16 18 := Z 18 0 0 (V (U p2827)) (V (U p2827))
lemma p2829 : Aug 6 6 11 2 29 30 0 := Z 0 2 0 (U (V (U p2825))) (V (U p2828))
lemma p2830 : Aug 6 11 12 4 58 0 28 := Z 28 2 2 (V p2829) (V p2829)
lemma p2831 : Aug 9 11 12 6 56 0 42 := Z 42 3 3 (V (U p2640)) (V (U p2640))
lemma p2832 : Aug 11 12 15 10 0 70 52 := Z 52 4 6 (V (U p2830)) (V (U p2831))
lemma p2833 : Aug 11 15 21 20 0 87 60 := Z 60 10 10 (V (U p2824)) (V p2832)
lemma p2834 : Aug 4 5 9 2 19 0 8 := Z 8 0 2 (V p846) p2720
lemma p2835 : Aug 5 5 9 2 3 19 9 := Z 9 1 1 (V (U p561)) p2732
lemma p2836 : Aug 5 9 9 4 3 17 17 := Z 17 2 2 (V (U p2834)) (V p2835)
lemma p2837 : Aug 4 5 6 1 11 9 3 := Z 3 0 1 (V (U p1262)) (V (U p1116))
lemma p2838 : Aug 4 6 9 2 23 3 8 := Z 8 1 1 (V (U p957)) (V p2837)
lemma p2839 : Aug 2 3 5 0 5 0 4 := Z 4 0 0 (V p171) p282
lemma p2840 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U p171)) p290
lemma p2841 : Aug 2 5 6 0 15 6 0 := Z 0 0 0 (V p2839) (V p2840)
lemma p2842 : Aug 3 3 6 0 7 9 1 := Z 1 0 0 (V (U p839)) (U (V (U p180)))
lemma p2843 : Aug 3 5 6 1 14 6 1 := Y 6 1 0 (U p1548) (U p2842)
lemma p2844 : Aug 5 5 6 1 12 14 1 := Y 14 0 1 (U p2841) (U p2843)
lemma p2845 : Aug 5 6 9 1 24 1 14 := Z 14 0 1 (V (U p2814)) (V p2844)
lemma p2846 : Aug 6 9 9 3 4 22 22 := Z 22 2 1 (V (U p2838)) (V (U p2845))
lemma p2847 : Aug 9 9 11 7 39 39 0 := Z 0 4 3 (V (U p2836)) (V (U p2846))
lemma p2848 : Aug 9 11 18 13 80 0 33 := Z 33 6 7 (V (U p2820)) (V p2847)
lemma p2849 : Aug 2 5 6 0 12 0 6 := Z 6 0 0 (V p283) (V p283)
lemma p2850 : Aug 5 5 6 1 3 11 11 := Y 11 0 1 (U p2849) (U p594)
lemma p2851 : Aug 5 6 9 1 3 23 11 := Z 11 0 1 (V (U p944)) (V p2850)
lemma p2852 : Aug 4 6 6 0 18 0 12 := Z 12 0 0 (V (U p2681)) (V (U p2681))
lemma p2853 : Aug 2 5 6 0 12 6 1 := Z 1 0 0 (V p388) (V p388)
lemma p2854 : Aug 5 6 6 3 15 1 9 := Z 9 0 3 (V (U p2853)) (V (U p2713))
lemma p2855 : Aug 6 6 9 3 1 21 15 := Z 15 0 3 (V (U p2852)) (V (U p2854))
lemma p2856 : Aug 6 9 11 4 44 26 0 := Z 0 1 3 (V (U p2851)) (V (U p2855))
lemma p2857 : Aug 9 11 12 7 54 0 41 := Z 41 3 4 (V (U p2640)) (V (U p2856))
lemma p2858 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U p1760) (U p1086)
lemma p2859 : Aug 5 5 6 2 3 13 7 := Z 7 1 1 (V (U p711)) (V (U p2858))
lemma p2860 : Aug 5 6 9 2 3 17 13 := Z 13 0 2 (V (U p847)) (V p2859)
lemma p2861 : Aug 2 4 6 1 10 3 1 := Z 1 0 1 (V p172) (V p326)
lemma p2862 : Aug 4 6 6 2 14 1 9 := Z 9 1 1 (V (U p2861)) (V (U p2687))
lemma p2863 : Aug 5 6 6 1 15 1 14 := Z 14 0 1 (V (U p2702)) (V (U p2843))
lemma p2864 : Aug 6 6 9 3 2 23 13 := Z 13 2 1 (V (U p2862)) (V (U p2863))
lemma p2865 : Aug 6 9 11 5 40 26 0 := Z 0 2 3 (V (U p2860)) (V (U p2864))
lemma p2866 : Aug 4 5 6 0 14 2 9 := Y 2 0 0 (U p2061) (U p362)
lemma p2867 : Aug 5 5 6 3 1 11 8 := Z 8 1 2 (V (U p561)) (V (U p734))
lemma p2868 : Aug 5 6 9 3 3 17 11 := Z 11 0 3 (V (U p2866)) (V p2867)
lemma p2869 : Aug 2 5 6 0 14 4 2 := Z 2 0 0 (V p316) (V p316)
lemma p2870 : Aug 4 5 6 1 13 11 0 := Z 0 1 0 (V (U p299)) (V (U p356))
lemma p2871 : Aug 5 6 6 1 15 2 13 := Z 13 0 1 (V (U p2869)) (V (U p2870))
lemma p2872 : Aug 6 6 9 3 3 22 13 := Z 13 2 1 (V (U p2862)) (V (U p2871))
lemma p2873 : Aug 6 9 11 6 39 24 0 := Z 0 3 3 (V (U p2868)) (V (U p2872))
lemma p2874 : Aug 9 11 12 11 50 0 34 := Z 34 5 6 (V (U p2865)) (V (U p2873))
lemma p2875 : Aug 11 12 18 18 0 75 43 := Z 43 7 11 (V (U p2857)) (V (U p2874))
lemma p2876 : Aug 11 18 21 31 0 76 62 := Z 62 13 18 (V (U p2848)) (V p2875)
lemma p2877 : Aug 11 21 33 51 0 122 56 := Z 56 20 31 (V p2833) (V p2876)
lemma p2878 : Aug 11 33 39 90 0 110 83 := Z 83 39 51 (V p2823) (V p2877)
lemma p2879 : Aug 11 18 18 26 0 66 67 := Z 67 13 13 (V (U p2848)) (V (U p2848))
lemma p2880 : Aug 11 18 36 52 0 134 40 := Z 40 26 26 (V p2879) (V p2879)
lemma p2881 : Aug 9 11 18 11 82 0 36 := Z 36 5 6 (V p2805) (V p2820)
lemma p2882 : Aug 11 18 21 29 0 79 64 := Z 64 11 18 (V (U p2881)) (V p2875)
lemma p2883 : Aug 11 21 36 58 0 128 50 := Z 50 29 29 (V p2882) (V p2882)
lemma p2884 : Aug 11 36 39 110 0 90 76 := Z 76 52 58 (V p2880) (V p2883)
lemma p2885 : Aug 11 39 69 200 0 159 0 := Z 0 90 110 (V p2878) (V p2884)
lemma p2886 : Aug 11 69 70 359 0 0 0 := Z 0 159 200 (V p2753) (V p2885)
lemma p2887 : Aug 1 2 6 0 1 6 0 := matrix_leaf (by decide)
lemma p2888 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 (V (U p2)) p1896
lemma p2889 : Aug 2 5 6 1 12 5 0 := Z 0 0 1 (V (U p1896)) (V p335)
lemma p2890 : Aug 2 6 6 1 15 0 5 := Z 5 0 1 (V (U p526)) (V p2889)
lemma p2891 : Aug 2 6 8 1 20 7 0 := Z 0 0 1 (V (U p2888)) (V p2890)
lemma p2892 : Aug 2 6 10 1 25 9 0 := Z 0 0 1 (V (U p2888)) p2891
lemma p2893 : Aug 2 6 11 1 31 9 0 := Z 0 0 1 (V (U p2887)) p2892
lemma p2894 : Aug 3 6 6 0 16 2 8 := Z 8 0 0 (V p1969) (V p1969)
lemma p2895 : Aug 3 6 9 0 26 11 2 := Z 2 0 0 (V (U p1967)) (V p2894)
lemma p2896 : Aug 3 6 11 2 30 12 0 := Z 0 2 0 (V (U p1374)) p2895
lemma p2897 : Aug 2 5 6 2 0 4 3 := Z 3 0 2 (V (U p606)) p274
lemma p2898 : Aug 2 6 6 2 0 4 4 := Z 4 0 2 (V (U p1748)) (V p2897)
lemma p2899 : Aug 6 6 6 0 2 17 17 := X 2 0 0 (V p364) p364
lemma p2900 : Aug 6 6 9 0 25 26 2 := Z 2 0 0 (V (U p364)) (V (U p2899))
lemma p2901 : Aug 2 6 8 2 0 6 4 := Z 4 0 2 (V (U p1748)) p1170
lemma p2902 : Aug 2 6 9 2 0 7 4 := Z 4 0 2 (V (U p1748)) p2901
lemma p2903 : Aug 2 6 11 2 0 9 4 := Z 4 0 2 (V (U p1748)) p311
lemma p2904 : Aug 2 6 12 2 0 10 4 := Z 4 0 2 (V (U p1748)) p2903
lemma p2905 : Aug 2 6 13 2 0 11 4 := Z 4 0 2 (V (U p1748)) p2904
lemma p2906 : Aug 2 6 14 2 0 12 4 := Z 4 0 2 (V (U p1748)) p2905
lemma p2907 : Aug 2 6 15 2 0 13 4 := Z 4 0 2 (V (U p1748)) p2906
lemma p2908 : Aug 2 6 16 2 0 14 4 := Z 4 0 2 (V (U p1748)) p2907
lemma p2909 : Aug 2 6 17 2 0 15 4 := Z 4 0 2 (V (U p1748)) p2908
lemma p2910 : Aug 2 6 18 2 0 16 4 := Z 4 0 2 (V (U p1748)) p2909
lemma p2911 : Aug 2 9 10 0 45 0 9 := Z 9 0 0 (V p1653) (V p1464)
lemma p2912 : Aug 2 9 12 0 54 0 9 := Z 9 0 0 (V p1653) p2911
lemma p2913 : Aug 2 9 14 0 63 0 9 := Z 9 0 0 (V p1653) p2912
lemma p2914 : Aug 2 9 16 0 72 0 9 := Z 9 0 0 (V p1653) p2913
lemma p2915 : Aug 2 9 18 0 81 0 9 := Z 9 0 0 (V p1653) p2914
lemma p2916 : Aug 2 9 9 0 36 2 8 := Z 8 0 0 (V (U p1357)) (V p2282)
lemma p2917 : Aug 2 9 10 0 41 2 8 := Z 8 0 0 (V (U p1357)) p2916
lemma p2918 : Aug 2 9 11 0 46 2 8 := Z 8 0 0 (V (U p1357)) p2917
lemma p2919 : Aug 2 9 12 0 51 2 8 := Z 8 0 0 (V (U p1357)) p2918
lemma p2920 : Aug 2 9 13 0 56 2 8 := Z 8 0 0 (V (U p1357)) p2919
lemma p2921 : Aug 2 9 14 0 61 2 8 := Z 8 0 0 (V (U p1357)) p2920
lemma p2922 : Aug 2 9 15 0 66 2 8 := Z 8 0 0 (V (U p1357)) p2921
lemma p2923 : Aug 2 9 16 0 71 2 8 := Z 8 0 0 (V (U p1357)) p2922
lemma p2924 : Aug 2 9 17 0 76 2 8 := Z 8 0 0 (V (U p1357)) p2923
lemma p2925 : Aug 2 9 18 0 81 2 8 := Z 8 0 0 (V (U p1357)) p2924
lemma p2926 : Aug 4 9 18 0 81 2 17 := X 81 0 0 p2915 p2925
lemma p2927 : Aug 6 9 18 0 81 2 26 := X 81 0 0 p2915 p2926
lemma p2928 : Aug 6 11 18 2 97 0 30 := Y 0 2 0 (U p2910) p2927
lemma p2929 : Aug 6 11 36 4 194 0 28 := Z 28 2 2 p2928 p2928
lemma p2930 : Aug 6 11 42 6 223 0 26 := Z 26 2 4 (V p2829) p2929
lemma p2931 : Aug 6 11 45 8 235 0 24 := Z 24 2 6 (V (U p2896)) p2930
lemma p2932 : Aug 6 11 48 10 247 0 22 := Z 22 2 8 (V (U p2896)) p2931
lemma p2933 : Aug 6 11 51 12 259 0 20 := Z 20 2 10 (V (U p2896)) p2932
lemma p2934 : Aug 6 11 53 13 268 0 19 := Z 19 1 12 (V (U p2893)) p2933
lemma p2935 : Aug 2 6 9 0 21 11 0 := Z 0 0 0 (V (U p511)) p1348
lemma p2936 : Aug 2 6 10 0 27 11 0 := Z 0 0 0 (V (U p511)) p2935
lemma p2937 : Aug 2 6 11 0 33 11 0 := Z 0 0 0 (V (U p511)) p2936
lemma p2938 : Aug 2 6 8 1 6 5 5 := Z 5 0 1 (V (U p1748)) p1929
lemma p2939 : Aug 2 6 9 1 6 6 5 := Z 5 0 1 (V (U p1748)) p2938
lemma p2940 : Aug 2 6 9 0 27 9 0 := Z 0 0 0 (V (U p511)) p1462
lemma p2941 : Aug 1 6 7 0 7 0 5 := matrix_leaf (by decide)
lemma p2942 : Aug 2 5 6 0 3 6 4 := Z 4 0 0 (V p1896) (V p1765)
lemma p2943 : Aug 5 5 6 2 1 9 12 := Z 12 1 1 (V (U p2807)) (V (U p1899))
lemma p2944 : Aug 5 6 7 2 15 16 1 := Z 1 0 2 (V (U p2942)) (V (U p2943))
lemma p2945 : Aug 6 7 7 6 17 1 11 := Z 11 4 2 (V (U p439)) (V (U p2944))
lemma p2946 : Aug 6 7 8 6 17 16 1 := Z 1 0 6 (V (U p2941)) (V p2945)
lemma p2947 : Aug 6 7 9 6 17 21 1 := Z 1 0 6 (V (U p2941)) p2946
lemma p2948 : Aug 6 9 9 6 26 1 21 := Z 21 0 6 (V (U p2940)) (V p2947)
lemma p2949 : Aug 6 9 11 7 32 26 0 := Z 0 1 6 (V (U p2939)) (V p2948)
lemma p2950 : Aug 6 11 11 7 43 0 26 := Z 26 0 7 (V (U p2937)) (V p2949)
lemma p2951 : Aug 6 11 13 7 54 0 26 := Z 26 0 7 (V (U p2937)) p2950
lemma p2952 : Aug 6 11 15 7 65 0 26 := Z 26 0 7 (V (U p2937)) p2951
lemma p2953 : Aug 6 11 17 7 76 0 26 := Z 26 0 7 (V (U p2937)) p2952
lemma p2954 : Aug 6 11 19 7 87 0 26 := Z 26 0 7 (V (U p2937)) p2953
lemma p2955 : Aug 6 11 21 7 98 0 26 := Z 26 0 7 (V (U p2937)) p2954
lemma p2956 : Aug 6 11 23 7 109 0 26 := Z 26 0 7 (V (U p2937)) p2955
lemma p2957 : Aug 6 11 25 7 120 0 26 := Z 26 0 7 (V (U p2937)) p2956
lemma p2958 : Aug 6 11 27 7 131 0 26 := Z 26 0 7 (V (U p2937)) p2957
lemma p2959 : Aug 6 11 29 7 142 0 26 := Z 26 0 7 (V (U p2937)) p2958
lemma p2960 : Aug 6 11 31 7 153 0 26 := Z 26 0 7 (V (U p2937)) p2959
lemma p2961 : Aug 6 11 33 7 164 0 26 := Z 26 0 7 (V (U p2937)) p2960
lemma p2962 : Aug 6 11 35 7 175 0 26 := Z 26 0 7 (V (U p2937)) p2961
lemma p2963 : Aug 6 11 37 7 186 0 26 := Z 26 0 7 (V (U p2937)) p2962
lemma p2964 : Aug 6 11 39 7 197 0 26 := Z 26 0 7 (V (U p2937)) p2963
lemma p2965 : Aug 6 11 41 7 208 0 26 := Z 26 0 7 (V (U p2937)) p2964
lemma p2966 : Aug 6 11 43 7 219 0 26 := Z 26 0 7 (V (U p2937)) p2965
lemma p2967 : Aug 6 11 45 7 230 0 26 := Z 26 0 7 (V (U p2937)) p2966
lemma p2968 : Aug 6 11 47 7 241 0 26 := Z 26 0 7 (V (U p2937)) p2967
lemma p2969 : Aug 6 11 49 7 252 0 26 := Z 26 0 7 (V (U p2937)) p2968
lemma p2970 : Aug 6 11 51 7 263 0 26 := Z 26 0 7 (V (U p2937)) p2969
lemma p2971 : Aug 6 11 53 7 274 0 26 := Z 26 0 7 (V (U p2937)) p2970
lemma p2972 : Aug 2 5 9 2 16 6 0 := Z 0 0 2 (V (U p2230)) p2419
lemma p2973 : Aug 2 5 10 2 20 6 0 := Z 0 0 2 (V (U p2230)) p2972
lemma p2974 : Aug 2 5 11 2 24 6 0 := Z 0 0 2 (V (U p2230)) p2973
lemma p2975 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
lemma p2976 : Aug 3 5 5 3 4 0 6 := Z 6 1 2 (V (U p2975)) (V p826)
lemma p2977 : Aug 3 5 7 3 7 9 0 := Z 0 0 3 (V (U p1760)) (V p2976)
lemma p2978 : Aug 3 5 8 3 11 9 0 := Z 0 0 3 (V (U p336)) p2977
lemma p2979 : Aug 3 5 9 3 15 9 0 := Z 0 0 3 (V (U p336)) p2978
lemma p2980 : Aug 3 5 10 3 19 9 0 := Z 0 0 3 (V (U p336)) p2979
lemma p2981 : Aug 3 5 11 3 23 9 0 := Z 0 0 3 (V (U p336)) p2980
lemma p2982 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U p289)) p1070
lemma p2983 : Aug 3 5 6 0 13 9 1 := Z 1 0 0 (V (U p2982)) (V (U p322))
lemma p2984 : Aug 3 6 6 0 16 1 9 := Z 9 0 0 (V (U p1558)) (V p2983)
lemma p2985 : Aug 3 6 9 0 27 12 1 := Z 1 0 0 (V (U p878)) (V p2984)
lemma p2986 : Aug 5 6 9 0 27 21 1 := X 27 0 0 p2940 p2985
lemma p2987 : Aug 5 6 11 1 32 25 0 := Z 0 1 0 (V (U p310)) p2986
lemma p2988 : Aug 5 11 12 2 64 0 24 := Z 24 1 1 (V p2987) (V p2987)
lemma p2989 : Aug 5 11 18 3 96 0 23 := Z 23 1 2 (V p2987) p2988
lemma p2990 : Aug 5 11 24 4 128 0 22 := Z 22 1 3 (V p2987) p2989
lemma p2991 : Aug 5 11 30 5 160 0 21 := Z 21 1 4 (V p2987) p2990
lemma p2992 : Aug 5 11 33 8 169 0 18 := Z 18 3 5 (V (U p2981)) p2991
lemma p2993 : Aug 5 11 35 10 175 0 16 := Z 16 2 8 (V (U p2974)) p2992
lemma p2994 : Aug 5 11 37 12 181 0 14 := Z 14 2 10 (V (U p2974)) p2993
lemma p2995 : Aug 5 11 39 14 187 0 12 := Z 12 2 12 (V (U p2974)) p2994
lemma p2996 : Aug 5 11 41 16 193 0 10 := Z 10 2 14 (V (U p2974)) p2995
lemma p2997 : Aug 5 11 43 18 199 0 8 := Z 8 2 16 (V (U p2974)) p2996
lemma p2998 : Aug 5 11 45 20 205 0 6 := Z 6 2 18 (V (U p2974)) p2997
lemma p2999 : Aug 5 11 47 22 211 0 4 := Z 4 2 20 (V (U p2974)) p2998
lemma p3000 : Aug 2 6 8 2 3 5 4 := Z 4 0 2 (V (U p1748)) p1750
lemma p3001 : Aug 2 6 9 2 3 6 4 := Z 4 0 2 (V (U p1748)) p3000
lemma p3002 : Aug 1 4 6 0 12 0 2 := matrix_leaf (by decide)
lemma p3003 : Aug 4 6 6 1 1 10 11 := Z 11 0 1 (V (U p3002)) (V p357)
lemma p3004 : Aug 6 6 7 1 18 20 1 := Z 1 0 1 (V (U p364)) (V (U p3003))
lemma p3005 : Aug 6 7 7 1 18 4 20 := Z 20 0 1 (V (U p2318)) (V p3004)
lemma p3006 : Aug 6 7 9 3 22 24 2 := Z 2 2 1 (V (U p1750)) (V p3005)
lemma p3007 : Aug 6 9 9 3 31 2 24 := Z 24 0 3 (V (U p2940)) (V p3006)
lemma p3008 : Aug 6 9 11 5 37 28 0 := Z 0 2 3 (V (U p3001)) (V p3007)
lemma p3009 : Aug 6 11 11 5 48 0 28 := Z 28 0 5 (V (U p2937)) (V p3008)
lemma p3010 : Aug 6 11 13 5 59 0 28 := Z 28 0 5 (V (U p2937)) p3009
lemma p3011 : Aug 6 11 15 5 70 0 28 := Z 28 0 5 (V (U p2937)) p3010
lemma p3012 : Aug 6 11 17 5 81 0 28 := Z 28 0 5 (V (U p2937)) p3011
lemma p3013 : Aug 6 11 19 5 92 0 28 := Z 28 0 5 (V (U p2937)) p3012
lemma p3014 : Aug 6 11 21 5 103 0 28 := Z 28 0 5 (V (U p2937)) p3013
lemma p3015 : Aug 6 11 23 5 114 0 28 := Z 28 0 5 (V (U p2937)) p3014
lemma p3016 : Aug 6 11 25 5 125 0 28 := Z 28 0 5 (V (U p2937)) p3015
lemma p3017 : Aug 6 11 27 5 136 0 28 := Z 28 0 5 (V (U p2937)) p3016
lemma p3018 : Aug 6 11 29 5 147 0 28 := Z 28 0 5 (V (U p2937)) p3017
lemma p3019 : Aug 6 11 31 5 158 0 28 := Z 28 0 5 (V (U p2937)) p3018
lemma p3020 : Aug 6 11 33 5 169 0 28 := Z 28 0 5 (V (U p2937)) p3019
lemma p3021 : Aug 6 11 35 5 180 0 28 := Z 28 0 5 (V (U p2937)) p3020
lemma p3022 : Aug 6 11 37 5 191 0 28 := Z 28 0 5 (V (U p2937)) p3021
lemma p3023 : Aug 6 11 39 5 202 0 28 := Z 28 0 5 (V (U p2937)) p3022
lemma p3024 : Aug 6 11 41 5 213 0 28 := Z 28 0 5 (V (U p2937)) p3023
lemma p3025 : Aug 6 11 43 5 224 0 28 := Z 28 0 5 (V (U p2937)) p3024
lemma p3026 : Aug 5 11 27 7 137 0 19 := Z 19 3 4 (V (U p2981)) p2990
lemma p3027 : Aug 5 11 29 9 143 0 17 := Z 17 2 7 (V (U p2974)) p3026
lemma p3028 : Aug 5 11 31 11 149 0 15 := Z 15 2 9 (V (U p2974)) p3027
lemma p3029 : Aug 5 11 33 13 155 0 13 := Z 13 2 11 (V (U p2974)) p3028
lemma p3030 : Aug 5 11 35 15 161 0 11 := Z 11 2 13 (V (U p2974)) p3029
lemma p3031 : Aug 5 11 37 17 167 0 9 := Z 9 2 15 (V (U p2974)) p3030
lemma p3032 : Aug 5 11 39 19 173 0 7 := Z 7 2 17 (V (U p2974)) p3031
lemma p3033 : Aug 5 11 41 21 179 0 5 := Z 5 2 19 (V (U p2974)) p3032
lemma p3034 : Aug 2 6 8 1 3 6 5 := Z 5 0 1 (V (U p1748)) p2272
lemma p3035 : Aug 2 6 9 1 3 7 5 := Z 5 0 1 (V (U p1748)) p3034
lemma p3036 : Aug 2 6 10 1 3 8 5 := Z 5 0 1 (V (U p1748)) p3035
lemma p3037 : Aug 2 6 6 1 15 1 4 := Z 4 0 1 (V (U p512)) (V p649)
lemma p3038 : Aug 2 6 7 1 20 4 1 := Z 1 0 1 (V (U p638)) (V p3037)
lemma p3039 : Aug 6 7 8 2 22 2 19 := Z 19 1 1 (V (U p3038)) (V p3004)
lemma p3040 : Aug 6 8 9 3 28 24 1 := Z 1 1 2 (V (U p3034)) (V p3039)
lemma p3041 : Aug 6 9 10 3 37 1 24 := Z 24 0 3 (V (U p2940)) (V p3040)
lemma p3042 : Aug 6 10 11 4 45 29 0 := Z 0 1 3 (V (U p3036)) (V p3041)
lemma p3043 : Aug 6 11 12 4 56 0 29 := Z 29 0 4 (V (U p2937)) (V p3042)
lemma p3044 : Aug 6 11 14 4 67 0 29 := Z 29 0 4 (V (U p2937)) p3043
lemma p3045 : Aug 6 11 18 4 89 0 29 := Z 29 0 4 (V (U p2937)) p2667
lemma p3046 : Aug 6 11 20 4 100 0 29 := Z 29 0 4 (V (U p2937)) p3045
lemma p3047 : Aug 6 11 22 4 111 0 29 := Z 29 0 4 (V (U p2937)) p3046
lemma p3048 : Aug 6 11 24 4 122 0 29 := Z 29 0 4 (V (U p2937)) p3047
lemma p3049 : Aug 6 11 26 4 133 0 29 := Z 29 0 4 (V (U p2937)) p3048
lemma p3050 : Aug 6 11 28 4 144 0 29 := Z 29 0 4 (V (U p2937)) p3049
lemma p3051 : Aug 6 11 30 4 155 0 29 := Z 29 0 4 (V (U p2937)) p3050
lemma p3052 : Aug 6 11 32 4 166 0 29 := Z 29 0 4 (V (U p2937)) p3051
lemma p3053 : Aug 6 11 34 4 177 0 29 := Z 29 0 4 (V (U p2937)) p3052
lemma p3054 : Aug 6 11 36 4 188 0 29 := Z 29 0 4 (V (U p2937)) p3053
lemma p3055 : Aug 6 11 38 4 199 0 29 := Z 29 0 4 (V (U p2937)) p3054
lemma p3056 : Aug 5 11 21 6 105 0 20 := Z 20 3 3 (V (U p2981)) p2989
lemma p3057 : Aug 5 11 23 8 111 0 18 := Z 18 2 6 (V (U p2974)) p3056
lemma p3058 : Aug 5 11 25 10 117 0 16 := Z 16 2 8 (V (U p2974)) p3057
lemma p3059 : Aug 5 11 27 12 123 0 14 := Z 14 2 10 (V (U p2974)) p3058
lemma p3060 : Aug 5 11 29 14 129 0 12 := Z 12 2 12 (V (U p2974)) p3059
lemma p3061 : Aug 5 11 31 16 135 0 10 := Z 10 2 14 (V (U p2974)) p3060
lemma p3062 : Aug 5 11 33 18 141 0 8 := Z 8 2 16 (V (U p2974)) p3061
lemma p3063 : Aug 5 11 35 20 147 0 6 := Z 6 2 18 (V (U p2974)) p3062
lemma p3064 : Aug 2 11 20 0 110 0 11 := Z 11 0 0 (V p2025) p2111
lemma p3065 : Aug 2 11 22 0 121 0 11 := Z 11 0 0 (V p2025) p3064
lemma p3066 : Aug 2 11 24 0 132 0 11 := Z 11 0 0 (V p2025) p3065
lemma p3067 : Aug 2 11 26 0 143 0 11 := Z 11 0 0 (V p2025) p3066
lemma p3068 : Aug 2 11 28 0 154 0 11 := Z 11 0 0 (V p2025) p3067
lemma p3069 : Aug 2 11 30 0 165 0 11 := Z 11 0 0 (V p2025) p3068
lemma p3070 : Aug 2 11 32 0 176 0 11 := Z 11 0 0 (V p2025) p3069
lemma p3071 : Aug 2 11 33 1 176 0 10 := Z 10 1 0 (V (U p2024)) p3070
lemma p3072 : Aug 2 5 5 2 10 1 1 := Z 1 0 2 (V (U p601)) (V p1615)
lemma p3073 : Aug 2 5 7 3 12 2 0 := Z 0 1 2 (V p231) p3072
lemma p3074 : Aug 2 5 9 3 19 2 0 := Z 0 0 3 (V (U p601)) p3073
lemma p3075 : Aug 2 5 11 3 26 2 0 := Z 0 0 3 (V (U p601)) p3074
lemma p3076 : Aug 2 5 7 1 0 6 4 := Z 4 0 1 (V (U p606)) p310
lemma p3077 : Aug 2 5 8 1 0 7 4 := Z 4 0 1 (V (U p606)) p3076
lemma p3078 : Aug 2 5 9 1 0 8 4 := Z 4 0 1 (V (U p606)) p3077
lemma p3079 : Aug 2 9 9 0 36 1 9 := Z 9 0 0 (V (U p2302)) (V p1464)
lemma p3080 : Aug 3 9 9 0 36 1 14 := X 36 0 0 p2277 p3079
lemma p3081 : Aug 4 9 9 0 36 1 19 := X 36 0 0 p2277 p3080
lemma p3082 : Aug 5 9 9 0 36 1 24 := X 36 0 0 p2277 p3081
lemma p3083 : Aug 5 9 11 1 44 28 0 := Z 0 1 0 (V (U p3078)) (V p3082)
lemma p3084 : Aug 5 11 18 2 88 0 27 := Z 27 1 1 (V p3083) (V p3083)
lemma p3085 : Aug 5 11 27 3 132 0 26 := Z 26 1 2 (V p3083) p3084
lemma p3086 : Aug 5 11 29 6 134 0 23 := Z 23 3 3 (V (U p3075)) p3085
lemma p3087 : Aug 5 11 31 9 136 0 20 := Z 20 3 6 (V (U p3075)) p3086
lemma p3088 : Aug 2 4 8 1 0 7 3 := Z 3 0 1 (V (U p609)) p1018
lemma p3089 : Aug 2 4 9 1 0 8 3 := Z 3 0 1 (V (U p609)) p3088
lemma p3090 : Aug 1 9 9 0 45 0 4 := matrix_leaf (by decide)
lemma p3091 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 (V (U p2)) p2888
lemma p3092 : Aug 2 7 9 0 34 7 1 := Z 1 0 0 (V (U p3091)) (V p2072)
lemma p3093 : Aug 2 9 9 0 45 1 7 := Z 7 0 0 (V (U p1325)) (V p3092)
lemma p3094 : Aug 3 9 9 0 45 1 11 := X 45 0 0 p3090 p3093
lemma p3095 : Aug 4 9 9 0 45 1 15 := X 45 0 0 p3090 p3094
lemma p3096 : Aug 4 9 11 1 53 18 0 := Z 0 1 0 (V (U p3089)) (V p3095)
lemma p3097 : Aug 4 11 18 2 106 0 17 := Z 17 1 1 (V p3096) (V p3096)
lemma p3098 : Aug 4 11 20 4 112 0 15 := Z 15 2 2 (V (U p2060)) p3097
lemma p3099 : Aug 4 11 22 6 118 0 13 := Z 13 2 4 (V (U p2060)) p3098
lemma p3100 : Aug 4 11 24 8 124 0 11 := Z 11 2 6 (V (U p2060)) p3099
lemma p3101 : Aug 4 11 26 10 130 0 9 := Z 9 2 8 (V (U p2060)) p3100
lemma p3102 : Aug 4 11 28 12 136 0 7 := Z 7 2 10 (V (U p2060)) p3101
lemma p3103 : Aug 2 11 16 4 74 0 6 := Z 6 0 4 (V (U p2086)) p2144
lemma p3104 : Aug 2 11 17 4 80 0 6 := Z 6 0 4 (V (U p2086)) p3103
lemma p3105 : Aug 2 11 18 4 86 0 6 := Z 6 0 4 (V (U p2086)) p3104
lemma p3106 : Aug 2 11 19 4 92 0 6 := Z 6 0 4 (V (U p2086)) p3105
lemma p3107 : Aug 2 11 20 4 98 0 6 := Z 6 0 4 (V (U p2086)) p3106
lemma p3108 : Aug 2 11 21 4 104 0 6 := Z 6 0 4 (V (U p2086)) p3107
lemma p3109 : Aug 2 11 22 4 110 0 6 := Z 6 0 4 (V (U p2086)) p3108
lemma p3110 : Aug 2 11 23 4 116 0 6 := Z 6 0 4 (V (U p2086)) p3109
lemma p3111 : Aug 2 11 24 4 122 0 6 := Z 6 0 4 (V (U p2086)) p3110
lemma p3112 : Aug 2 11 25 4 128 0 6 := Z 6 0 4 (V (U p2086)) p3111
lemma p3113 : Aug 2 11 26 4 134 0 6 := Z 6 0 4 (V (U p2086)) p3112
lemma p3114 : Aug 1 3 10 0 3 9 0 := matrix_leaf (by decide)
lemma p3115 : Aug 1 3 10 0 18 4 0 := matrix_leaf (by decide)
lemma p3116 : Aug 2 3 6 0 3 4 3 := Z 3 0 0 (V (U p7)) p1760
lemma p3117 : Aug 2 3 7 0 3 5 3 := Z 3 0 0 (V (U p7)) p3116
lemma p3118 : Aug 2 3 8 0 3 6 3 := Z 3 0 0 (V (U p7)) p3117
lemma p3119 : Aug 2 3 9 0 3 7 3 := Z 3 0 0 (V (U p7)) p3118
lemma p3120 : Aug 3 8 9 3 18 0 12 := Z 12 0 3 (V (U p2343)) p2352
lemma p3121 : Aug 3 9 10 3 25 15 0 := Z 0 0 3 (V (U p3119)) (V p3120)
lemma p3122 : Aug 3 10 10 3 29 0 15 := Z 15 0 3 (V (U p3115)) (V p3121)
lemma p3123 : Aug 3 10 11 3 38 15 0 := Z 0 0 3 (V (U p3114)) (V p3122)
lemma p3124 : Aug 3 11 11 3 43 0 15 := Z 15 0 3 (V (U p2145)) (V p3123)
lemma p3125 : Aug 3 11 12 3 48 0 15 := Z 15 0 3 (V (U p2145)) p3124
lemma p3126 : Aug 3 11 13 3 53 0 15 := Z 15 0 3 (V (U p2145)) p3125
lemma p3127 : Aug 3 11 14 3 58 0 15 := Z 15 0 3 (V (U p2145)) p3126
lemma p3128 : Aug 3 11 15 3 63 0 15 := Z 15 0 3 (V (U p2145)) p3127
lemma p3129 : Aug 3 11 16 3 68 0 15 := Z 15 0 3 (V (U p2145)) p3128
lemma p3130 : Aug 3 11 17 3 73 0 15 := Z 15 0 3 (V (U p2145)) p3129
lemma p3131 : Aug 3 11 18 3 78 0 15 := Z 15 0 3 (V (U p2145)) p3130
lemma p3132 : Aug 3 11 19 3 83 0 15 := Z 15 0 3 (V (U p2145)) p3131
lemma p3133 : Aug 3 11 20 3 88 0 15 := Z 15 0 3 (V (U p2145)) p3132
lemma p3134 : Aug 3 11 21 3 93 0 15 := Z 15 0 3 (V (U p2145)) p3133
lemma p3135 : Aug 3 11 22 3 98 0 15 := Z 15 0 3 (V (U p2145)) p3134
lemma p3136 : Aug 3 11 23 3 103 0 15 := Z 15 0 3 (V (U p2145)) p3135
lemma p3137 : Aug 3 11 24 3 108 0 15 := Z 15 0 3 (V (U p2145)) p3136
lemma p3138 : Aug 3 11 25 3 113 0 15 := Z 15 0 3 (V (U p2145)) p3137
lemma p3139 : Aug 2 11 18 8 82 0 0 := Z 0 0 8 (V (U p1537)) p2138
lemma p3140 : Aug 2 11 19 8 89 0 0 := Z 0 0 8 (V (U p1537)) p3139
lemma p3141 : Aug 2 11 20 8 96 0 0 := Z 0 0 8 (V (U p1537)) p3140
lemma p3142 : Aug 2 11 21 8 103 0 0 := Z 0 0 8 (V (U p1537)) p3141
lemma p3143 : Aug 4 5 9 0 24 15 1 := Z 1 0 0 (V (U p356)) (V p1234)
lemma p3144 : Aug 4 5 11 1 28 18 0 := Z 0 1 0 (V (U p299)) p3143
lemma p3145 : Aug 5 11 13 2 62 0 27 := Z 27 1 1 (V (U p3144)) (V p3083)
lemma p3146 : Aug 5 11 17 3 80 0 26 := Z 26 1 2 (V (U p3144)) p3145
lemma p3147 : Aug 5 11 19 6 82 0 23 := Z 23 3 3 (V (U p3075)) p3146
lemma p3148 : Aug 3 11 11 10 37 0 2 := Z 2 0 10 (V (U p1547)) (V p1623)
lemma p3149 : Aug 3 11 12 10 44 0 2 := Z 2 0 10 (V (U p1547)) p3148
lemma p3150 : Aug 3 11 13 10 51 0 2 := Z 2 0 10 (V (U p1547)) p3149
lemma p3151 : Aug 3 11 14 10 58 0 2 := Z 2 0 10 (V (U p1547)) p3150
lemma p3152 : Aug 3 11 15 10 65 0 2 := Z 2 0 10 (V (U p1547)) p3151
lemma p3153 : Aug 3 11 16 10 72 0 2 := Z 2 0 10 (V (U p1547)) p3152
lemma p3154 : Aug 2 11 13 6 58 0 2 := Z 2 0 6 (V (U p1537)) p2036
lemma p3155 : Aug 3 9 10 6 34 2 3 := Z 3 0 6 (V (U p1709)) p1715
lemma p3156 : Aug 3 10 11 8 38 4 0 := Z 0 2 6 (V (U p1799)) (V p3155)
lemma p3157 : Aug 3 11 11 8 45 0 4 := Z 4 0 8 (V (U p1547)) (V p3156)
lemma p3158 : Aug 1 9 11 0 54 5 0 := matrix_leaf (by decide)
lemma p3159 : Aug 2 7 7 2 0 5 5 := Z 5 0 2 (V (U p1718)) (V p1170)
lemma p3160 : Aug 2 7 8 2 0 6 5 := Z 5 0 2 (V (U p1718)) p3159
lemma p3161 : Aug 2 8 8 2 0 6 6 := Z 6 0 2 (V (U p1927)) (V p3160)
lemma p3162 : Aug 2 8 9 2 0 7 6 := Z 6 0 2 (V (U p1927)) p3161
lemma p3163 : Aug 2 9 9 2 0 7 7 := Z 7 0 2 (V (U p2302)) (V p3162)
lemma p3164 : Aug 2 9 10 2 0 8 7 := Z 7 0 2 (V (U p2302)) p3163
lemma p3165 : Aug 2 4 7 0 10 9 0 := Z 0 0 0 (V (U p513)) p1345
lemma p3166 : Aug 2 4 8 0 10 11 0 := Z 0 0 0 (V (U p514)) p3165
lemma p3167 : Aug 2 4 9 0 14 11 0 := Z 0 0 0 (V (U p513)) p3166
lemma p3168 : Aug 4 5 7 0 19 10 2 := Z 2 0 0 (V (U p1765)) (V p2232)
lemma p3169 : Aug 4 7 7 0 28 2 10 := Z 10 0 0 (V (U p3165)) (V p3168)
lemma p3170 : Aug 4 7 9 0 34 14 2 := Z 2 0 0 (V (U p2062)) (V p3169)
lemma p3171 : Aug 4 9 9 0 45 2 14 := Z 14 0 0 (V (U p3167)) (V p3170)
lemma p3172 : Aug 5 9 9 0 45 2 18 := X 45 0 0 p3090 p3171
lemma p3173 : Aug 6 9 9 0 45 2 22 := X 45 0 0 p3090 p3172
lemma p3174 : Aug 7 9 9 0 45 2 26 := X 45 0 0 p3090 p3173
lemma p3175 : Aug 8 9 9 0 45 2 30 := X 45 0 0 p3090 p3174
lemma p3176 : Aug 9 9 9 0 2 34 45 := Z 45 0 0 (V (U p3090)) (V (U p3175))
lemma p3177 : Aug 9 9 10 0 2 38 45 := Z 45 0 0 (V (U p3090)) p3176
lemma p3178 : Aug 9 10 11 2 46 52 0 := Z 0 2 0 (V (U p3164)) (V (U p3177))
lemma p3179 : Aug 9 11 11 2 51 0 52 := Z 52 0 2 (V (U p3158)) (V p3178)
lemma p3180 : Aug 11 11 12 10 0 56 43 := Z 43 8 2 (V (U p3157)) (V (U p3179))
lemma p3181 : Aug 11 12 13 10 0 54 56 := Z 56 0 10 (V (U p2030)) (V p3180)
lemma p3182 : Aug 11 13 14 16 0 58 48 := Z 48 6 10 (V (U p3154)) (V p3181)
lemma p3183 : Aug 11 13 16 22 0 60 42 := Z 42 6 16 (V (U p3154)) p3182
lemma p3184 : Aug 11 16 16 32 0 44 50 := Z 50 10 22 (V (U p3153)) (V p3183)
lemma p3185 : Aug 11 16 19 42 0 46 40 := Z 40 10 32 (V (U p3153)) p3184
lemma p3186 : Aug 11 19 21 48 0 63 40 := Z 40 6 42 (V (U p3147)) (V p3185)
lemma p3187 : Aug 11 21 21 56 0 40 55 := Z 55 8 48 (V (U p3142)) (V p3186)
lemma p3188 : Aug 11 21 23 65 0 55 31 := Z 31 9 56 (V (U p2108)) (V p3187)
lemma p3189 : Aug 11 23 23 69 0 37 51 := Z 51 4 65 (V (U p3110)) (V p3188)
lemma p3190 : Aug 11 23 25 73 0 43 47 := Z 47 4 69 (V (U p3110)) p3189
lemma p3191 : Aug 11 25 26 76 0 62 40 := Z 40 3 73 (V (U p3138)) (V p3190)
lemma p3192 : Aug 11 26 27 80 0 46 58 := Z 58 4 76 (V (U p3113)) (V p3191)
lemma p3193 : Aug 11 27 28 88 0 60 38 := Z 38 8 80 (V (U p2406)) (V p3192)
lemma p3194 : Aug 11 28 31 100 0 45 48 := Z 48 12 88 (V (U p3102)) (V p3193)
lemma p3195 : Aug 11 31 33 109 0 68 36 := Z 36 9 100 (V (U p3087)) (V p3194)
lemma p3196 : Aug 11 33 33 110 0 46 67 := Z 67 1 109 (V (U p3071)) (V p3195)
lemma p3197 : Aug 11 33 35 111 0 56 66 := Z 66 1 110 (V (U p3071)) p3196
lemma p3198 : Aug 11 35 38 131 0 72 36 := Z 36 20 111 (V (U p3063)) (V p3197)
lemma p3199 : Aug 11 38 41 135 0 65 68 := Z 68 4 131 (V (U p3055)) (V p3198)
lemma p3200 : Aug 11 41 43 156 0 73 44 := Z 44 21 135 (V (U p3033)) (V p3199)
lemma p3201 : Aug 11 43 47 161 0 72 68 := Z 68 5 156 (V (U p3025)) (V p3200)
lemma p3202 : Aug 11 47 48 183 0 72 50 := Z 50 22 161 (V (U p2999)) (V p3201)
lemma p3203 : Aug 11 47 53 205 0 76 28 := Z 28 22 183 (V (U p2999)) p3202
lemma p3204 : Aug 11 53 53 212 0 54 69 := Z 69 7 205 (V (U p2971)) (V p3203)
lemma p3205 : Aug 11 53 59 219 0 80 62 := Z 62 7 212 (V (U p2971)) p3204
lemma p3206 : Aug 11 53 65 226 0 106 55 := Z 55 7 219 (V (U p2971)) p3205
lemma p3207 : Aug 11 53 71 233 0 132 48 := Z 48 7 226 (V (U p2971)) p3206
lemma p3208 : Aug 11 53 77 240 0 158 41 := Z 41 7 233 (V (U p2971)) p3207
lemma p3209 : Aug 11 53 83 247 0 184 34 := Z 34 7 240 (V (U p2971)) p3208
lemma p3210 : Aug 11 53 89 254 0 210 27 := Z 27 7 247 (V (U p2971)) p3209
lemma p3211 : Aug 11 53 95 261 0 236 20 := Z 20 7 254 (V (U p2971)) p3210
lemma p3212 : Aug 11 53 101 268 0 262 13 := Z 13 7 261 (V (U p2971)) p3211
lemma p3213 : Aug 11 53 107 281 0 281 0 := Z 0 13 268 (V (U p2934)) p3212
lemma p3214 : Aug 11 106 107 562 0 0 0 := Y 0 281 281 p3213 p3213
lemma p3215 : Aug 4 5 8 0 20 0 10 := Z 10 0 0 (V p846) (V p846)
lemma p3216 : Aug 5 8 10 1 1 23 19 := Z 19 0 1 (V (U p3215)) (V p930)
lemma p3217 : Aug 4 6 8 1 22 0 11 := Z 11 0 1 (V p2682) (V p2687)
lemma p3218 : Aug 6 6 8 0 1 23 18 := Z 18 0 0 (V (U p2852)) (V (U p2664))
lemma p3219 : Aug 6 8 10 1 1 29 22 := Z 22 1 0 (V (U p3217)) (V p3218)
lemma p3220 : Aug 8 10 11 2 52 41 0 := Z 0 1 1 (V (U p3216)) (V (U p3219))
lemma p3221 : Aug 2 4 5 0 4 8 0 := Z 0 0 0 (V p61) (V p373)
lemma p3222 : Aug 2 3 4 0 0 0 6 := Z 6 0 0 (V p961) (V p961)
lemma p3223 : Aug 3 4 5 0 4 12 0 := Z 0 0 0 (V (U p3222)) (V (U p857))
lemma p3224 : Aug 4 5 5 0 20 0 4 := Z 4 0 0 (V (U p3221)) (V (U p3223))
lemma p3225 : Aug 2 2 5 0 2 8 0 := Z 0 0 0 (V p60) p171
lemma p3226 : Aug 2 3 5 0 12 2 0 := Z 0 0 0 (V (U p961)) (V p290)
lemma p3227 : Aug 2 5 5 0 20 0 2 := Z 2 0 0 (V (U p3225)) (V p3226)
lemma p3228 : Aug 1 5 5 0 20 0 1 := matrix_leaf (by decide)
lemma p3229 : Aug 2 5 5 0 20 1 1 := X 20 0 0 (V p3228) p3228
lemma p3230 : Aug 4 5 5 0 20 1 3 := X 20 0 0 p3227 p3229
lemma p3231 : Aug 5 5 8 0 1 7 20 := Z 20 0 0 (V (U p3224)) (V (U p3230))
lemma p3232 : Aug 2 3 4 0 12 0 0 := Z 0 0 0 (V (U p961)) (V (U p961))
lemma p3233 : Aug 2 4 6 0 18 3 0 := Z 0 0 0 (V p62) (V p3232)
lemma p3234 : Aug 2 6 8 0 36 0 3 := Z 3 0 0 (V p3233) (V p3233)
lemma p3235 : Aug 1 6 8 1 35 0 0 := matrix_leaf (by decide)
lemma p3236 : Aug 3 6 8 1 35 0 3 := X 35 1 0 p3235 p3234
lemma p3237 : Aug 5 6 8 1 35 0 6 := X 35 0 1 p3234 p3236
lemma p3238 : Aug 5 8 11 1 42 26 0 := Z 0 0 1 (V (U p3231)) (V p3237)
lemma p3239 : Aug 8 11 15 3 78 0 40 := Z 40 1 2 (V (U p3238)) (V p3220)
lemma p3240 : Aug 8 11 25 5 130 0 38 := Z 38 2 3 (V p3220) p3239
lemma p3241 : Aug 2 4 8 0 0 8 4 := Z 4 0 0 p785 p785
lemma p3242 : Aug 2 8 9 1 0 8 7 := Z 7 0 1 (V p3241) (V p3077)
lemma p3243 : Aug 2 8 18 2 0 16 6 := Z 6 1 1 p3242 p3242
lemma p3244 : Aug 4 4 8 0 0 16 8 := Z 8 0 0 p260 p260
lemma p3245 : Aug 4 8 9 0 36 18 0 := Z 0 0 0 (V (U p3244)) (V p3215)
lemma p3246 : Aug 4 4 9 0 18 18 0 := Z 0 0 0 (V (U p260)) p846
lemma p3247 : Aug 4 6 9 0 27 18 0 := Z 0 0 0 (V (U p266)) (V p847)
lemma p3248 : Aug 4 9 10 0 45 0 18 := Z 18 0 0 (V p3246) (V p3247)
lemma p3249 : Aug 4 9 18 0 81 0 18 := Z 18 0 0 (V p3245) p3248
lemma p3250 : Aug 2 4 8 0 16 0 4 := Z 4 0 0 p259 p259
lemma p3251 : Aug 2 4 9 0 18 9 0 := Z 0 0 0 (V p259) p277
lemma p3252 : Aug 2 4 9 0 20 8 0 := Z 0 0 0 (V p259) p927
lemma p3253 : Aug 2 5 9 0 16 8 2 := Z 2 0 0 (V p1377) (V p303)
lemma p3254 : Aug 2 5 9 0 25 8 0 := Z 0 0 0 (V p324) (V p305)
lemma p3255 : Aug 2 9 9 0 45 0 8 := Z 8 0 0 (V p3252) (V p3254)
lemma p3256 : Aug 8 9 18 0 81 2 35 := X 81 0 0 p3249 p2926
lemma p3257 : Aug 8 11 18 2 97 0 41 := Y 0 2 0 (U p3243) p3256
lemma p3258 : Aug 8 11 28 4 149 0 39 := Z 39 2 2 (V p3220) p3257
lemma p3259 : Aug 8 11 53 9 279 0 34 := Z 34 5 4 p3240 p3258
lemma p3260 : Aug 3 5 7 0 13 2 8 := Z 8 0 0 (V (U p710)) p2696
lemma p3261 : Aug 5 5 7 0 1 13 15 := Z 15 0 0 (V (U p293)) (V (U p1234))
lemma p3262 : Aug 5 7 8 0 3 23 13 := Z 13 0 0 (V (U p3260)) (V p3261)
lemma p3263 : Aug 3 4 6 3 5 6 0 := Z 0 0 3 (V p1070) (V (U p134))
lemma p3264 : Aug 3 6 8 3 17 0 6 := Z 6 0 3 (V p2681) (V p3263)
lemma p3265 : Aug 4 6 8 0 20 0 14 := Z 14 0 0 (V p2782) (V p2782)
lemma p3266 : Aug 6 7 8 3 0 17 20 := Y 17 3 0 (U p3264) (U p3265)
lemma p3267 : Aug 7 8 11 3 40 33 0 := Z 0 0 3 (V (U p3262)) (V (U p3266))
lemma p3268 : Aug 8 11 12 4 59 0 39 := Z 39 1 3 (V (U p3238)) (V (U p3267))
lemma p3269 : Aug 8 11 27 7 137 0 36 := Z 36 4 3 p3268 p3239
lemma p3270 : Aug 8 11 54 14 274 0 29 := Z 29 7 7 p3269 p3269
lemma p3271 : Aug 8 11 107 23 553 0 20 := Z 20 9 14 p3259 p3270
lemma p3272 : Aug 8 11 36 4 194 0 39 := Z 39 2 2 p3257 p3257
lemma p3273 : Aug 8 11 54 6 291 0 37 := Z 37 2 4 p3257 p3272
lemma p3274 : Aug 8 11 108 20 565 0 23 := Z 23 6 14 p3273 p3270
lemma p3275 : Aug 8 11 215 43 1118 0 0 := Z 0 23 20 p3271 p3274
lemma p3276 : Aug 11 16 215 86 0 1075 0 := Y 1075 43 43 (U p3275) (U p3275)
lemma p3277 : Aug 11 24 215 129 0 1032 0 := Y 1032 43 86 (U p3275) p3276
lemma p3278 : Aug 11 48 215 258 0 903 0 := Y 903 129 129 p3277 p3277
lemma p3279 : Aug 11 32 215 172 0 989 0 := Y 989 86 86 p3276 p3276
lemma p3280 : Aug 11 56 215 301 0 860 0 := Y 860 129 172 p3277 p3279
lemma p3281 : Aug 11 104 215 559 0 602 0 := Y 602 258 301 p3278 p3280
lemma p3282 : Aug 11 112 215 602 0 559 0 := Y 559 301 301 p3280 p3280
lemma p3283 : Aug 11 215 216 1161 0 0 0 := Z 0 559 602 (V p3281) (V p3282)
lemma p3284 : Aug 1 5 11 0 18 8 0 := matrix_leaf (by decide)
lemma p3285 : Aug 2 5 6 1 11 3 2 := Z 2 0 1 (V (U p601)) (V p645)
lemma p3286 : Aug 2 5 8 2 13 4 1 := Z 1 1 1 (V p231) p3285
lemma p3287 : Aug 2 5 10 3 15 5 0 := Z 0 1 2 (V p231) p3286
lemma p3288 : Aug 1 5 9 0 15 6 0 := matrix_leaf (by decide)
lemma p3289 : Aug 1 2 5 0 3 4 0 := matrix_leaf (by decide)
lemma p3290 : Aug 2 5 7 3 7 4 0 := Z 0 1 2 (V p231) (V p628)
lemma p3291 : Aug 2 5 8 3 11 4 0 := Z 0 0 3 (V (U p3289)) p3290
lemma p3292 : Aug 2 5 9 3 15 4 0 := Z 0 0 3 (V (U p3289)) p3291
lemma p3293 : Aug 2 5 7 2 10 1 3 := Z 3 1 1 (V (U p560)) p607
lemma p3294 : Aug 4 4 5 5 2 3 1 := Z 1 2 3 (V (U p436)) (V (U p96))
lemma p3295 : Aug 5 5 5 5 3 4 5 := Z 5 0 5 (V (U p51)) (U (V (U p1098)))
lemma p3296 : Aug 5 5 7 8 5 6 0 := Z 0 3 5 (V (U p564)) (V (U p3295))
lemma p3297 : Aug 5 7 7 10 8 2 3 := Z 3 2 8 (V (U p1388)) (V (U p3296))
lemma p3298 : Aug 5 7 9 12 9 6 0 := Z 0 2 10 (V (U p3293)) (V p3297)
lemma p3299 : Aug 5 9 9 15 13 0 3 := Z 3 3 12 (V (U p3292)) (V p3298)
lemma p3300 : Aug 5 9 10 15 19 3 0 := Z 0 0 15 (V (U p3288)) (V p3299)
lemma p3301 : Aug 5 10 11 18 24 0 0 := Z 0 3 15 (V (U p3287)) (V p3300)
lemma p3302 : Aug 5 11 11 18 32 0 0 := Z 0 0 18 (V (U p3284)) (V p3301)
lemma p3303 : Aug 1 2 7 0 7 4 0 := matrix_leaf (by decide)
lemma p3304 : Aug 2 7 7 3 11 1 4 := Z 4 0 3 (V (U p3303)) (V p1658)
lemma p3305 : Aug 2 7 8 4 11 1 3 := Z 3 1 3 (V (U p510)) p3304
lemma p3306 : Aug 2 8 9 5 14 4 0 := Z 0 1 4 (V p1816) (V p3305)
lemma p3307 : Aug 2 9 9 6 14 0 3 := Z 3 1 5 (V (U p1460)) (V p3306)
lemma p3308 : Aug 2 9 10 6 20 3 0 := Z 0 0 6 (V (U p1489)) (V p3307)
lemma p3309 : Aug 2 9 11 6 26 3 0 := Z 0 0 6 (V (U p1489)) p3308
lemma p3310 : Aug 1 3 6 1 10 0 0 := matrix_leaf (by decide)
lemma p3311 : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U p839)) (V (U p180))
lemma p3312 : Aug 3 6 6 0 10 2 11 := Z 11 0 0 (V p3311) (V p3311)
lemma p3313 : Aug 3 6 7 1 10 2 10 := Z 10 1 0 (V (U p3310)) p3312
lemma p3314 : Aug 3 7 8 1 15 13 2 := Z 2 0 1 (V (U p3117)) (V p3313)
lemma p3315 : Aug 3 7 9 1 21 13 2 := Z 2 0 1 (V (U p662)) p3314
lemma p3316 : Aug 3 9 9 3 23 2 11 := Z 11 2 1 (V (U p1675)) (V p3315)
lemma p3317 : Aug 1 7 8 0 21 5 0 := matrix_leaf (by decide)
lemma p3318 : Aug 2 5 7 3 11 1 1 := Z 1 0 3 (V (U p41)) p565
lemma p3319 : Aug 5 7 7 11 6 1 3 := Z 3 3 8 (V (U p3318)) (V p3296)
lemma p3320 : Aug 5 7 8 11 6 4 3 := Z 3 0 11 (V (U p50)) p3319
lemma p3321 : Aug 7 7 8 17 0 4 3 := X 0 6 11 p200 p3320
lemma p3322 : Aug 7 8 8 17 5 3 4 := Z 4 0 17 (V (U p3317)) (V p3321)
lemma p3323 : Aug 7 8 9 17 10 3 4 := Z 4 0 17 (V (U p3317)) p3322
lemma p3324 : Aug 8 9 9 23 3 4 4 := Z 4 6 17 (V (U p636)) (V (U p3323))
lemma p3325 : Aug 9 9 11 26 6 15 0 := Z 0 3 23 (V (U p3316)) (V (U p3324))
lemma p3326 : Aug 9 11 11 32 18 0 0 := Z 0 6 26 (V (U p3309)) (V (U p3325))
lemma p3327 : Aug 11 11 14 50 0 0 0 := Z 0 18 32 (V (U p3302)) (V (U p3326))
lemma p3328 : Aug 3 7 7 4 15 2 4 := Z 4 2 2 (V (U p1694)) (V p1890)
lemma p3329 : Aug 3 7 8 4 20 4 2 := Z 2 0 4 (V (U p1756)) (V p3328)
lemma p3330 : Aug 3 7 9 4 25 4 2 := Z 2 0 4 (V (U p1756)) p3329
lemma p3331 : Aug 3 9 9 6 31 2 2 := Z 2 2 4 (V (U p1610)) (V p3330)
lemma p3332 : Aug 3 9 11 8 34 3 0 := Z 0 2 6 (V (U p1696)) p3331
lemma p3333 : Aug 3 11 12 11 44 0 0 := Z 0 3 8 (V (U p1692)) (V p3332)
lemma p3334 : Aug 3 5 5 3 4 2 4 := Z 4 1 2 (V (U p317)) (V p669)
lemma p3335 : Aug 3 5 6 3 4 6 2 := Z 2 0 3 (V (U p444)) (V p3334)
lemma p3336 : Aug 3 5 7 3 4 8 2 := Z 2 0 3 (V (U p444)) p3335
lemma p3337 : Aug 3 7 7 4 8 2 7 := Z 7 1 3 (V (U p1371)) (V p3336)
lemma p3338 : Aug 3 7 8 4 13 7 2 := Z 2 0 4 (V (U p1756)) (V p3337)
lemma p3339 : Aug 3 7 9 4 18 7 2 := Z 2 0 4 (V (U p1756)) p3338
lemma p3340 : Aug 3 9 9 6 22 2 5 := Z 5 2 4 (V (U p1552)) (V p3339)
lemma p3341 : Aug 3 9 11 8 25 6 0 := Z 0 2 6 (V (U p1696)) (V p3340)
lemma p3342 : Aug 2 6 9 5 12 0 1 := Z 1 1 4 (V (U p192)) p530
lemma p3343 : Aug 2 6 7 1 10 5 3 := Z 3 0 1 (V (U p230)) (V p1928)
lemma p3344 : Aug 2 5 5 1 15 1 1 := Z 1 0 1 (V (U p2230)) (V p1077)
lemma p3345 : Aug 2 5 5 1 15 0 2 := Z 2 0 1 (V (U p601)) (V p1370)
lemma p3346 : Aug 4 5 5 2 14 1 3 := X 14 1 1 p3345 p3344
lemma p3347 : Aug 5 5 6 3 2 4 13 := Z 13 1 2 (V (U p3344)) (V (U p3346))
lemma p3348 : Aug 5 6 7 4 7 15 3 := Z 3 1 3 (V (U p1395)) (V p3347)
lemma p3349 : Aug 6 7 7 5 20 6 6 := Z 6 1 4 (V (U p3343)) (V (U p3348))
lemma p3350 : Aug 6 7 9 7 22 10 4 := Z 4 2 5 (V (U p1581)) p3349
lemma p3351 : Aug 6 9 9 12 22 5 5 := Z 5 5 7 (V (U p3342)) (V p3350)
lemma p3352 : Aug 9 9 9 18 7 8 16 := Z 16 6 12 (V (U p1715)) (V (U p3351))
lemma p3353 : Aug 9 9 11 25 8 16 0 := Z 0 7 18 (V (U p1334)) (V (U p3352))
lemma p3354 : Aug 9 11 12 33 22 0 0 := Z 0 8 25 (V (U p3341)) (V (U p3353))
lemma p3355 : Aug 11 12 12 44 0 0 11 := Z 11 11 33 (V (U p3333)) (V (U p3354))
lemma p3356 : Aug 11 12 15 55 0 0 0 := Z 0 11 44 (V (U p3333)) p3355
lemma p3357 : Aug 2 11 12 7 46 0 1 := Z 1 0 7 (V (U p1537)) p1544
lemma p3358 : Aug 2 11 13 7 53 0 1 := Z 1 0 7 (V (U p1537)) p3357
lemma p3359 : Aug 2 11 14 7 60 0 1 := Z 1 0 7 (V (U p1537)) p3358
lemma p3360 : Aug 2 11 15 8 63 0 0 := Z 0 1 7 (V (U p1487)) p3359
lemma p3361 : Aug 2 2 10 2 1 7 0 := Z 0 0 2 (V (U p2)) p2490
lemma p3362 : Aug 2 8 10 6 14 3 0 := Z 0 0 6 (V (U p634)) p1661
lemma p3363 : Aug 2 10 10 8 15 0 1 := Z 1 2 6 (V p3361) (V p3362)
lemma p3364 : Aug 2 10 11 8 21 1 0 := Z 0 0 8 (V (U p1539)) (V p3363)
lemma p3365 : Aug 2 11 12 8 34 0 1 := Z 1 0 8 (V (U p1655)) (V p3364)
lemma p3366 : Aug 2 11 14 8 47 0 1 := Z 1 0 8 (V (U p1655)) p3365
lemma p3367 : Aug 2 11 13 5 57 0 4 := Z 4 0 5 (V (U p1655)) p2166
lemma p3368 : Aug 1 2 11 1 9 1 0 := matrix_leaf (by decide)
lemma p3369 : Aug 1 2 10 0 5 8 0 := matrix_leaf (by decide)
lemma p3370 : Aug 2 10 10 5 25 0 5 := Z 5 1 4 (V (U p2087)) (V p1827)
lemma p3371 : Aug 2 10 11 5 33 5 0 := Z 0 0 5 (V (U p3369)) (V p3370)
lemma p3372 : Aug 2 11 11 5 39 0 5 := Z 5 0 5 (V (U p2086)) (V p3371)
lemma p3373 : Aug 2 11 12 6 40 0 4 := Z 4 1 5 (V (U p3368)) p3372
lemma p3374 : Aug 1 2 11 0 7 8 0 := matrix_leaf (by decide)
lemma p3375 : Aug 2 10 11 7 37 0 0 := Z 0 0 7 (V (U p1538)) p1509
lemma p3376 : Aug 2 11 11 7 45 0 0 := Z 0 0 7 (V (U p3374)) (V p3375)
lemma p3377 : Aug 2 8 8 4 12 2 3 := Z 3 1 3 (V p1837) (V p1817)
lemma p3378 : Aug 2 8 10 5 17 2 2 := Z 2 1 4 (V p624) p3377
lemma p3379 : Aug 2 8 9 5 25 0 1 := Z 1 0 5 (V (U p634)) p1635
lemma p3380 : Aug 2 7 7 3 14 1 3 := Z 3 0 3 (V (U p191)) (V p648)
lemma p3381 : Aug 2 7 8 3 19 3 1 := Z 1 0 3 (V (U p1721)) (V p3380)
lemma p3382 : Aug 2 8 8 3 24 1 3 := Z 3 0 3 (V (U p634)) (V p3381)
lemma p3383 : Aug 1 6 7 0 12 5 0 := matrix_leaf (by decide)
lemma p3384 : Aug 1 6 7 0 18 4 0 := matrix_leaf (by decide)
lemma p3385 : Aug 1 6 6 0 12 0 4 := matrix_leaf (by decide)
lemma p3386 : Aug 4 4 6 5 4 5 0 := Z 0 1 4 (V (U p216)) (U (V (U p1065)))
lemma p3387 : Aug 4 6 6 7 7 1 2 := Z 2 2 5 (V (U p1156)) (V (U p3386))
lemma p3388 : Aug 6 6 6 9 3 4 5 := Z 5 2 7 (V (U p650)) (U (V (U p3387)))
lemma p3389 : Aug 6 6 7 9 4 9 3 := Z 3 0 9 (V (U p3385)) (V (U p3388))
lemma p3390 : Aug 6 7 7 9 8 3 9 := Z 9 0 9 (V (U p3384)) (V p3389)
lemma p3391 : Aug 6 7 8 9 13 9 3 := Z 3 0 9 (V (U p3383)) (V p3390)
lemma p3392 : Aug 6 8 8 9 18 3 9 := Z 9 0 9 (V (U p643)) (V p3391)
lemma p3393 : Aug 8 8 8 12 4 12 15 := Z 15 3 9 (V (U p3382)) (V (U p3392))
lemma p3394 : Aug 8 8 9 12 15 18 4 := Z 4 0 12 (V (U p637)) (U (V (U p3393)))
lemma p3395 : Aug 8 9 10 17 15 5 13 := Z 13 5 12 (V (U p3379)) (V p3394)
lemma p3396 : Aug 8 10 11 22 17 15 0 := Z 0 5 17 (V (U p3378)) (V p3395)
lemma p3397 : Aug 10 11 11 29 23 0 10 := Z 10 7 22 (V (U p2262)) (V (U p3396))
lemma p3398 : Aug 11 11 12 36 0 10 16 := Z 16 7 29 (V (U p3376)) (V (U p3397))
lemma p3399 : Aug 11 12 13 42 0 20 4 := Z 4 6 36 (V (U p3373)) (V p3398)
lemma p3400 : Aug 11 13 14 47 0 8 15 := Z 15 5 42 (V (U p3367)) (V p3399)
lemma p3401 : Aug 11 14 15 55 0 16 0 := Z 0 8 47 (V (U p3366)) (V p3400)
lemma p3402 : Aug 11 15 16 63 0 0 8 := Z 8 8 55 (V (U p3360)) (V p3401)
lemma p3403 : Aug 11 15 18 71 0 0 0 := Z 0 8 63 (V (U p3360)) p3402
lemma p3404 : Aug 1 11 15 0 60 0 7 := matrix_leaf (by decide)
lemma p3405 : Aug 1 11 13 0 52 0 7 := matrix_leaf (by decide)
lemma p3406 : Aug 1 11 11 0 44 0 7 := matrix_leaf (by decide)
lemma p3407 : Aug 1 9 11 0 36 7 0 := matrix_leaf (by decide)
lemma p3408 : Aug 2 6 7 2 13 3 2 := Z 2 0 2 (V (U p230)) (V p1637)
lemma p3409 : Aug 2 7 8 3 15 3 2 := Z 2 1 2 (V p1359) (V p3408)
lemma p3410 : Aug 2 8 8 3 20 2 3 := Z 3 0 3 (V (U p634)) (V p3409)
lemma p3411 : Aug 2 8 9 3 25 2 3 := Z 3 0 3 (V (U p634)) p3410
lemma p3412 : Aug 2 9 10 4 29 4 1 := Z 1 1 3 (V p2088) (V p3411)
lemma p3413 : Aug 2 9 9 4 27 0 4 := Z 4 0 4 (V (U p1357)) (V p2229)
lemma p3414 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
lemma p3415 : Aug 2 4 6 2 9 1 1 := Z 1 1 1 (V (U p98)) p99
lemma p3416 : Aug 2 4 8 3 10 2 0 := Z 0 1 2 (V p6) p3415
lemma p3417 : Aug 2 4 6 3 7 1 0 := Z 0 1 2 (V (U p98)) p436
lemma p3418 : Aug 4 6 6 7 4 2 3 := Z 3 3 4 (V (U p3417)) (V p1254)
lemma p3419 : Aug 4 6 8 9 6 4 0 := Z 0 2 7 (V (U p1156)) (V p3418)
lemma p3420 : Aug 4 8 8 12 8 0 1 := Z 1 3 9 (V (U p3416)) (V p3419)
lemma p3421 : Aug 4 8 9 12 13 1 0 := Z 0 0 12 (V (U p3414)) (V p3420)
lemma p3422 : Aug 2 5 8 1 12 7 1 := Z 1 0 1 (V (U p1376)) p2305
lemma p3423 : Aug 3 5 6 4 12 0 1 := Z 1 1 3 (V (U p840)) (V (U p86))
lemma p3424 : Aug 3 5 7 4 12 2 1 := Z 1 0 4 (V (U p444)) p3423
lemma p3425 : Aug 3 5 5 3 9 1 2 := Z 2 0 3 (V (U p1898)) (V (U p86))
lemma p3426 : Aug 5 5 5 5 2 3 7 := Z 7 2 3 (V (U p3072)) (V (U p3425))
lemma p3427 : Aug 5 7 8 12 5 1 4 := Z 4 4 8 (V (U p3424)) (V p417)
lemma p3428 : Aug 5 8 9 13 12 5 0 := Z 0 1 12 (V (U p3422)) (V p3427)
lemma p3429 : Aug 8 9 9 25 6 0 0 := Z 0 12 13 (V (U p3421)) (V (U p3428))
lemma p3430 : Aug 9 9 10 29 0 4 2 := Z 2 4 25 (V (U p3413)) (V (U p3429))
lemma p3431 : Aug 9 10 11 33 4 3 0 := Z 0 4 29 (V (U p3412)) (V p3430)
lemma p3432 : Aug 9 11 11 33 11 0 3 := Z 3 0 33 (V (U p3407)) (V p3431)
lemma p3433 : Aug 11 11 12 44 0 4 0 := Z 0 11 33 (V (U p1568)) (V (U p3432))
lemma p3434 : Aug 11 11 13 44 0 11 0 := Z 0 0 44 (V (U p3406)) p3433
lemma p3435 : Aug 11 13 13 52 0 0 3 := Z 3 8 44 (V (U p2021)) (V p3434)
lemma p3436 : Aug 11 13 14 52 0 10 0 := Z 0 0 52 (V (U p3405)) (V p3435)
lemma p3437 : Aug 11 13 15 52 0 17 0 := Z 0 0 52 (V (U p3405)) p3436
lemma p3438 : Aug 11 15 15 60 0 0 9 := Z 9 8 52 (V (U p2023)) (V p3437)
lemma p3439 : Aug 11 15 16 60 0 16 0 := Z 0 0 60 (V (U p3404)) (V p3438)
lemma p3440 : Aug 11 16 17 68 0 0 8 := Z 8 8 60 (V (U p2137)) (V p3439)
lemma p3441 : Aug 11 16 19 76 0 0 0 := Z 0 8 68 (V (U p2137)) p3440
lemma p3442 : Aug 2 8 9 5 13 3 1 := Z 1 0 5 (V (U p634)) (V p2178)
lemma p3443 : Aug 2 9 9 5 18 1 3 := Z 3 0 5 (V (U p1357)) (V p3442)
lemma p3444 : Aug 2 9 10 5 24 3 1 := Z 1 0 5 (V (U p1489)) (V p3443)
lemma p3445 : Aug 2 9 9 3 27 1 5 := Z 5 0 3 (V (U p1357)) (V p1584)
lemma p3446 : Aug 3 4 6 5 3 2 0 := Z 0 2 3 (V (U p13)) p96
lemma p3447 : Aug 3 6 6 6 8 0 1 := Z 1 1 5 (V (U p1548)) (V p3446)
lemma p3448 : Aug 6 6 7 13 2 2 1 := Z 1 6 7 (U (V (U p3447))) (V (U p3387))
lemma p3449 : Aug 6 7 8 14 8 2 1 := Z 1 1 13 (V (U p1843)) (V p3448)
lemma p3450 : Aug 7 8 8 18 2 3 4 := Z 4 4 14 (V (U p237)) (V (U p3449))
lemma p3451 : Aug 7 8 9 18 7 4 3 := Z 3 0 18 (V (U p3317)) (V p3450)
lemma p3452 : Aug 8 9 9 21 9 4 4 := Z 4 3 18 (V (U p1584)) (V (U p3451))
lemma p3453 : Aug 9 9 10 24 5 9 6 := Z 6 3 21 (V (U p3445)) (V (U p3452))
lemma p3454 : Aug 9 10 11 29 12 7 0 := Z 0 5 24 (V (U p3444)) (V (U p3453))
lemma p3455 : Aug 9 11 11 29 19 0 7 := Z 7 0 29 (V (U p3407)) (V p3454)
lemma p3456 : Aug 11 11 11 33 0 13 15 := Z 15 4 29 (V (U p2140)) (V (U p3455))
lemma p3457 : Aug 11 11 14 36 0 30 10 := Z 10 3 33 (V (U p3124)) (V p3456)
lemma p3458 : Aug 11 11 17 39 0 45 7 := Z 7 3 36 (V (U p3124)) p3457
lemma p3459 : Aug 11 11 19 46 0 46 0 := Z 0 7 39 (V (U p1544)) p3458
lemma p3460 : Aug 11 19 22 92 0 0 0 := Z 0 46 46 (V p3459) (V p3459)
lemma p3461 : Aug 2 11 22 9 96 0 0 := Z 0 0 9 (V (U p1868)) p1878
lemma p3462 : Aug 2 11 23 9 103 0 0 := Z 0 0 9 (V (U p1868)) p3461
lemma p3463 : Aug 2 11 24 9 110 0 0 := Z 0 0 9 (V (U p1868)) p3462
lemma p3464 : Aug 2 5 11 3 19 5 0 := Z 0 0 3 (V (U p3289)) p3287
lemma p3465 : Aug 2 5 7 4 6 2 0 := Z 0 0 4 (V (U p41)) p196
lemma p3466 : Aug 2 5 8 4 9 2 0 := Z 0 0 4 (V (U p41)) p3465
lemma p3467 : Aug 2 5 9 4 12 2 0 := Z 0 0 4 (V (U p41)) p3466
lemma p3468 : Aug 2 5 10 4 15 2 0 := Z 0 0 4 (V (U p41)) p3467
lemma p3469 : Aug 2 5 11 4 18 2 0 := Z 0 0 4 (V (U p41)) p3468
lemma p3470 : Aug 3 5 9 0 17 15 1 := Z 1 0 0 (V (U p2982)) p2983
lemma p3471 : Aug 3 5 11 1 21 17 0 := Z 0 1 0 (V (U p271)) p3470
lemma p3472 : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U p1729)) (V (U p1234))
lemma p3473 : Aug 5 5 8 0 1 15 15 := Z 15 0 0 (V (U p1729)) p3261
lemma p3474 : Aug 4 6 6 0 27 0 6 := Z 6 0 0 (V (U p1345)) (V (U p2360))
lemma p3475 : Aug 4 6 8 0 36 0 6 := Z 6 0 0 (V (U p1345)) p3474
lemma p3476 : Aug 5 8 11 1 50 21 0 := Z 0 0 1 (V (U p3473)) (V p3237)
lemma p3477 : Aug 5 11 11 2 67 0 20 := Z 20 1 1 (V (U p3471)) (V p3476)
lemma p3478 : Aug 5 11 14 3 84 0 19 := Z 19 1 2 (V (U p3471)) p3477
lemma p3479 : Aug 5 11 16 7 86 0 15 := Z 15 4 3 (V (U p3469)) p3478
lemma p3480 : Aug 5 11 18 11 88 0 11 := Z 11 4 7 (V (U p3469)) p3479
lemma p3481 : Aug 5 11 20 15 90 0 7 := Z 7 4 11 (V (U p3469)) p3480
lemma p3482 : Aug 5 11 22 19 92 0 3 := Z 3 4 15 (V (U p3469)) p3481
lemma p3483 : Aug 5 11 24 22 97 0 0 := Z 0 3 19 (V (U p3464)) p3482
lemma p3484 : Aug 1 2 11 0 11 6 0 := matrix_leaf (by decide)
lemma p3485 : Aug 2 11 15 1 77 0 10 := Z 10 1 0 (V (U p2024)) p2109
lemma p3486 : Aug 2 11 16 2 77 0 9 := Z 9 1 1 (V (U p2024)) p3485
lemma p3487 : Aug 2 11 17 3 77 0 8 := Z 8 1 2 (V (U p2024)) p3486
lemma p3488 : Aug 2 11 18 4 77 0 7 := Z 7 1 3 (V (U p2024)) p3487
lemma p3489 : Aug 2 11 19 5 77 0 6 := Z 6 1 4 (V (U p2024)) p3488
lemma p3490 : Aug 2 11 20 5 83 0 6 := Z 6 0 5 (V (U p3484)) p3489
lemma p3491 : Aug 2 11 17 1 88 0 10 := Z 10 1 0 (V (U p2024)) p2110
lemma p3492 : Aug 2 11 18 2 88 0 9 := Z 9 1 1 (V (U p2024)) p3491
lemma p3493 : Aug 2 11 19 3 88 0 8 := Z 8 1 2 (V (U p2024)) p3492
lemma p3494 : Aug 2 11 20 3 94 0 8 := Z 8 0 3 (V (U p3484)) p3493
lemma p3495 : Aug 2 11 14 7 46 0 3 := Z 3 1 6 (V (U p3368)) p2096
lemma p3496 : Aug 2 11 15 7 52 0 3 := Z 3 0 7 (V (U p2086)) p3495
lemma p3497 : Aug 2 11 16 7 58 0 3 := Z 3 0 7 (V (U p2086)) p3496
lemma p3498 : Aug 2 11 17 7 64 0 3 := Z 3 0 7 (V (U p2086)) p3497
lemma p3499 : Aug 2 11 18 7 70 0 3 := Z 3 0 7 (V (U p2086)) p3498
lemma p3500 : Aug 2 3 7 2 3 3 1 := Z 1 0 2 (V (U p7)) p1616
lemma p3501 : Aug 2 3 8 2 3 4 1 := Z 1 0 2 (V (U p7)) p3500
lemma p3502 : Aug 2 3 9 2 3 5 1 := Z 1 0 2 (V (U p7)) p3501
lemma p3503 : Aug 3 4 6 1 13 1 3 := Z 3 0 1 (V (U p155)) p379
lemma p3504 : Aug 3 6 7 1 23 6 1 := Z 1 0 1 (V (U p1967)) (V p3503)
lemma p3505 : Aug 3 7 7 1 23 3 6 := Z 6 0 1 (V (U p1699)) (V p3504)
lemma p3506 : Aug 3 7 9 2 27 8 2 := Z 2 1 1 (V (U p1677)) (V p3505)
lemma p3507 : Aug 3 9 9 3 35 2 7 := Z 7 1 2 (V (U p1698)) (V p3506)
lemma p3508 : Aug 3 9 11 5 40 8 0 := Z 0 2 3 (V (U p3502)) (V p3507)
lemma p3509 : Aug 3 11 12 7 52 0 6 := Z 6 2 5 (V (U p1670)) (V p3508)
lemma p3510 : Aug 3 11 15 9 64 0 4 := Z 4 2 7 (V (U p1670)) p3509
lemma p3511 : Aug 3 11 18 11 76 0 2 := Z 2 2 9 (V (U p1670)) p3510
lemma p3512 : Aug 3 11 15 12 52 0 1 := Z 1 2 10 (V (U p1670)) p1789
lemma p3513 : Aug 3 3 6 0 5 9 2 := Z 2 0 0 (V p839) (U (V (U p285)))
lemma p3514 : Aug 3 3 9 0 8 13 2 := Z 2 0 0 (V (U p285)) p3513
lemma p3515 : Aug 3 3 11 2 9 14 0 := Z 0 2 0 (V (U p668)) p3514
lemma p3516 : Aug 3 3 6 0 6 10 1 := Z 1 0 0 (V (U p180)) (V (U p180))
lemma p3517 : Aug 3 5 6 1 9 9 1 := Y 9 1 0 (U p1916) p3516
lemma p3518 : Aug 3 6 7 2 12 1 8 := Z 8 1 1 (V (U p1916)) (V p3517)
lemma p3519 : Aug 3 7 8 2 17 11 1 := Z 1 0 2 (V (U p3117)) (V p3518)
lemma p3520 : Aug 3 7 9 2 23 11 1 := Z 1 0 2 (V (U p662)) p3519
lemma p3521 : Aug 3 9 9 3 29 1 10 := Z 10 1 2 (V (U p1372)) (V p3520)
lemma p3522 : Aug 3 9 11 4 35 12 0 := Z 0 1 3 (V (U p1966)) (V p3521)
lemma p3523 : Aug 3 11 12 6 44 0 10 := Z 10 2 4 (V p3515) (V p3522)
lemma p3524 : Aug 2 2 8 0 4 4 2 := Z 2 0 0 (U (V (U p2))) p1935
lemma p3525 : Aug 2 2 9 0 4 5 2 := Z 2 0 0 (V (U p2)) p3524
lemma p3526 : Aug 2 6 7 1 9 3 5 := Z 5 0 1 (V (U p526)) p1928
lemma p3527 : Aug 2 7 8 1 12 7 3 := Z 3 0 1 (V p1935) (V p3526)
lemma p3528 : Aug 2 8 8 1 16 3 7 := Z 7 0 1 (V (U p1578)) (V p3527)
lemma p3529 : Aug 2 8 9 1 20 3 7 := Z 7 0 1 (V (U p1578)) p3528
lemma p3530 : Aug 2 9 10 1 25 9 3 := Z 3 0 1 (V (U p3525)) (V p3529)
lemma p3531 : Aug 5 5 5 5 1 4 7 := Z 7 2 3 (V (U p744)) (V (U p3425))
lemma p3532 : Aug 5 5 7 6 6 11 0 := Z 0 1 5 (V (U p1944)) (V (U p3531))
lemma p3533 : Aug 5 7 7 8 12 3 4 := Z 4 2 6 (V (U p3293)) (V (U p3532))
lemma p3534 : Aug 7 7 8 10 5 11 10 := Z 10 2 8 (V (U p2216)) (V (U p3533))
lemma p3535 : Aug 7 8 9 14 13 12 1 := Z 1 4 10 (V (U p1573)) (V (U p3534))
lemma p3536 : Aug 8 9 9 20 12 1 7 := Z 7 6 14 (V (U p636)) (V (U p3535))
lemma p3537 : Aug 9 9 10 25 1 9 7 := Z 7 5 20 (V (U p1717)) (V (U p3536))
lemma p3538 : Aug 9 10 11 26 18 10 0 := Z 0 1 25 (V (U p3530)) (V (U p3537))
lemma p3539 : Aug 9 11 11 26 25 0 10 := Z 10 0 26 (V (U p3407)) (V p3538)
lemma p3540 : Aug 9 11 12 26 32 0 10 := Z 10 0 26 (V (U p3407)) p3539
lemma p3541 : Aug 11 12 12 32 0 18 26 := Z 26 6 26 (V (U p1975)) (V (U p3540))
lemma p3542 : Aug 11 12 15 38 0 36 12 := Z 12 6 32 (V (U p3523)) (V p3541)
lemma p3543 : Aug 11 15 15 45 0 19 29 := Z 29 7 38 (V (U p2050)) (V p3542)
lemma p3544 : Aug 11 15 18 57 0 30 7 := Z 7 12 45 (V (U p3512)) (V p3543)
lemma p3545 : Aug 11 18 18 68 0 9 19 := Z 19 11 57 (V (U p3511)) (V p3544)
lemma p3546 : Aug 11 18 20 75 0 22 2 := Z 2 7 68 (V (U p3499)) (V p3545)
lemma p3547 : Aug 11 20 20 78 0 10 19 := Z 19 3 75 (V (U p3494)) (V p3546)
lemma p3548 : Aug 11 20 22 83 0 25 5 := Z 5 5 78 (V (U p3490)) (V p3547)
lemma p3549 : Aug 11 20 24 88 0 31 0 := Z 0 5 83 (V (U p3490)) p3548
lemma p3550 : Aug 11 24 25 110 0 0 9 := Z 9 22 88 (V (U p3483)) (V p3549)
lemma p3551 : Aug 11 24 27 119 0 0 0 := Z 0 9 110 (V (U p3463)) p3550
lemma p3552 : Aug 2 11 23 9 100 0 0 := Z 0 0 9 (V (U p1655)) p2108
lemma p3553 : Aug 2 11 25 9 113 0 0 := Z 0 0 9 (V (U p1655)) p3552
lemma p3554 : Aug 2 11 27 9 126 0 0 := Z 0 0 9 (V (U p1655)) p3553
lemma p3555 : Aug 2 11 12 0 54 0 13 := Z 13 0 0 (V p1655) (V p2175)
lemma p3556 : Aug 2 11 14 0 63 0 13 := Z 13 0 0 (V p1655) p3555
lemma p3557 : Aug 2 11 16 0 72 0 13 := Z 13 0 0 (V p1655) p3556
lemma p3558 : Aug 2 11 18 0 81 0 13 := Z 13 0 0 (V p1655) p3557
lemma p3559 : Aug 2 11 20 0 90 0 13 := Z 13 0 0 (V p1655) p3558
lemma p3560 : Aug 2 11 22 0 99 0 13 := Z 13 0 0 (V p1655) p3559
lemma p3561 : Aug 2 11 24 0 108 0 13 := Z 13 0 0 (V p1655) p3560
lemma p3562 : Aug 2 11 26 0 117 0 13 := Z 13 0 0 (V p1655) p3561
lemma p3563 : Aug 2 5 9 2 19 3 1 := Z 1 0 2 (V (U p601)) p603
lemma p3564 : Aug 2 5 11 3 21 4 0 := Z 0 1 2 (V p231) p3563
lemma p3565 : Aug 4 5 9 0 19 19 1 := Z 1 0 0 (V (U p356)) (V p2670)
lemma p3566 : Aug 4 5 11 1 23 22 0 := Z 0 1 0 (V (U p299)) p3565
lemma p3567 : Aug 5 9 9 0 45 1 19 := X 45 0 0 p3090 p3095
lemma p3568 : Aug 5 9 11 1 53 23 0 := Z 0 1 0 (V (U p3078)) (V p3567)
lemma p3569 : Aug 5 11 13 2 75 0 22 := Z 22 1 1 (V (U p3566)) (V p3568)
lemma p3570 : Aug 5 11 15 5 79 0 19 := Z 19 3 2 (V (U p3564)) p3569
lemma p3571 : Aug 5 11 17 8 83 0 16 := Z 16 3 5 (V (U p3564)) p3570
lemma p3572 : Aug 5 11 19 11 87 0 13 := Z 13 3 8 (V (U p3564)) p3571
lemma p3573 : Aug 5 11 21 14 91 0 10 := Z 10 3 11 (V (U p3564)) p3572
lemma p3574 : Aug 5 11 23 17 95 0 7 := Z 7 3 14 (V (U p3564)) p3573
lemma p3575 : Aug 2 3 10 2 11 4 0 := Z 0 0 2 (V (U p16)) p1552
lemma p3576 : Aug 3 5 6 5 3 3 1 := Z 1 0 5 (V (U p388)) (V p21)
lemma p3577 : Aug 3 6 7 7 5 1 1 := Z 1 2 5 (V (U p1672)) (V p3576)
lemma p3578 : Aug 3 7 8 8 11 1 0 := Z 0 1 7 (V (U p1697)) (V p3577)
lemma p3579 : Aug 3 8 8 8 16 0 1 := Z 1 0 8 (V (U p1553)) (V p3578)
lemma p3580 : Aug 3 8 9 8 16 3 0 := Z 0 0 8 (V (U p1612)) (V p3579)
lemma p3581 : Aug 3 8 10 8 16 5 0 := Z 0 0 8 (V (U p1612)) p3580
lemma p3582 : Aug 3 10 10 10 20 0 3 := Z 3 2 8 (V (U p3575)) (V p3581)
lemma p3583 : Aug 3 10 11 10 20 5 0 := Z 0 0 10 (V (U p1607)) (V p3582)
lemma p3584 : Aug 3 11 11 10 26 0 5 := Z 5 0 10 (V (U p1798)) (V p3583)
lemma p3585 : Aug 3 11 12 10 32 0 5 := Z 5 0 10 (V (U p1798)) p3584
lemma p3586 : Aug 3 11 13 10 38 0 5 := Z 5 0 10 (V (U p1798)) p3585
lemma p3587 : Aug 3 11 14 10 44 0 5 := Z 5 0 10 (V (U p1798)) p3586
lemma p3588 : Aug 3 11 15 10 50 0 5 := Z 5 0 10 (V (U p1798)) p3587
lemma p3589 : Aug 3 11 16 10 56 0 5 := Z 5 0 10 (V (U p1798)) p3588
lemma p3590 : Aug 3 11 17 10 62 0 5 := Z 5 0 10 (V (U p1798)) p3589
lemma p3591 : Aug 3 11 18 10 68 0 5 := Z 5 0 10 (V (U p1798)) p3590
lemma p3592 : Aug 3 11 19 10 74 0 5 := Z 5 0 10 (V (U p1798)) p3591
lemma p3593 : Aug 2 3 7 1 0 6 2 := Z 2 0 1 (V (U p7)) p1168
lemma p3594 : Aug 2 3 8 1 0 7 2 := Z 2 0 1 (V (U p7)) p3593
lemma p3595 : Aug 2 3 9 1 0 8 2 := Z 2 0 1 (V (U p7)) p3594
lemma p3596 : Aug 2 3 10 1 0 9 2 := Z 2 0 1 (V (U p7)) p3595
lemma p3597 : Aug 3 3 7 0 1 6 6 := Z 6 0 0 (V (U p289)) p873
lemma p3598 : Aug 3 3 8 0 1 7 6 := Z 6 0 0 (V (U p289)) p3597
lemma p3599 : Aug 3 6 7 0 19 1 9 := Z 9 0 0 (V (U p1558)) p2984
lemma p3600 : Aug 3 6 8 0 22 1 9 := Z 9 0 0 (V (U p1558)) p3599
lemma p3601 : Aug 3 8 9 0 29 15 1 := Z 1 0 0 (V (U p3598)) (V p3600)
lemma p3602 : Aug 3 9 9 0 33 1 15 := Z 15 0 0 (V (U p1986)) (V p3601)
lemma p3603 : Aug 3 9 10 0 37 1 15 := Z 15 0 0 (V (U p1986)) p3602
lemma p3604 : Aug 3 10 11 1 46 17 0 := Z 0 1 0 (V (U p3596)) (V p3603)
lemma p3605 : Aug 3 11 11 1 51 0 17 := Z 17 0 1 (V (U p2145)) (V p3604)
lemma p3606 : Aug 3 11 12 1 56 0 17 := Z 17 0 1 (V (U p2145)) p3605
lemma p3607 : Aug 3 11 13 1 61 0 17 := Z 17 0 1 (V (U p2145)) p3606
lemma p3608 : Aug 3 11 14 1 66 0 17 := Z 17 0 1 (V (U p2145)) p3607
lemma p3609 : Aug 3 11 15 1 71 0 17 := Z 17 0 1 (V (U p2145)) p3608
lemma p3610 : Aug 3 11 16 1 76 0 17 := Z 17 0 1 (V (U p2145)) p3609
lemma p3611 : Aug 3 11 17 1 81 0 17 := Z 17 0 1 (V (U p2145)) p3610
lemma p3612 : Aug 1 5 10 0 5 9 0 := matrix_leaf (by decide)
lemma p3613 : Aug 2 5 9 4 17 0 0 := Z 0 0 4 (V (U p41)) p49
lemma p3614 : Aug 2 5 10 4 20 0 0 := Z 0 0 4 (V (U p41)) p3613
lemma p3615 : Aug 1 8 8 0 32 0 4 := matrix_leaf (by decide)
lemma p3616 : Aug 2 6 8 0 23 7 1 := Z 1 0 0 (V (U p2888)) (V p2663)
lemma p3617 : Aug 3 8 8 0 32 1 11 := X 32 0 0 p3615 p2632
lemma p3618 : Aug 5 8 8 0 32 1 19 := X 32 0 0 p3615 p2633
lemma p3619 : Aug 5 8 10 1 39 23 0 := Z 0 1 0 (V (U p3077)) (V p3618)
lemma p3620 : Aug 5 10 10 5 39 0 19 := Z 19 4 1 (V (U p3614)) (V p3619)
lemma p3621 : Aug 5 10 11 5 48 19 0 := Z 0 0 5 (V (U p3612)) (V p3620)
lemma p3622 : Aug 5 11 12 8 52 0 16 := Z 16 3 5 (V (U p3564)) (V p3621)
lemma p3623 : Aug 5 11 14 11 56 0 13 := Z 13 3 8 (V (U p3564)) p3622
lemma p3624 : Aug 2 8 10 6 26 0 0 := Z 0 0 6 (V (U p634)) p636
lemma p3625 : Aug 2 8 11 6 31 0 0 := Z 0 0 6 (V (U p634)) p3624
lemma p3626 : Aug 2 8 8 3 12 2 5 := Z 5 0 3 (V (U p1578)) (V p1755)
lemma p3627 : Aug 2 8 9 3 16 2 5 := Z 5 0 3 (V (U p1578)) p3626
lemma p3628 : Aug 2 8 8 3 20 1 4 := Z 4 1 2 (V p624) (V p1840)
lemma p3629 : Aug 2 8 9 3 26 4 1 := Z 1 0 3 (V (U p1514)) (V p3628)
lemma p3630 : Aug 5 6 6 2 12 3 12 := Z 12 1 1 (V (U p766)) (V (U p2870))
lemma p3631 : Aug 5 6 7 2 17 12 3 := Z 3 0 2 (V (U p2287)) (V p3630)
lemma p3632 : Aug 6 7 7 5 13 4 14 := Z 14 3 2 (V (U p1723)) (V (U p3631))
lemma p3633 : Aug 7 7 8 9 6 14 9 := Z 9 4 5 (U (V (U p236))) (V (U p3632))
lemma p3634 : Aug 7 8 9 13 16 11 2 := Z 2 4 9 (V (U p1573)) (V (U p3633))
lemma p3635 : Aug 8 9 9 16 15 3 13 := Z 13 3 13 (V (U p3629)) (V (U p3634))
lemma p3636 : Aug 8 9 11 19 17 18 0 := Z 0 3 16 (V (U p3627)) (V p3635)
lemma p3637 : Aug 8 11 11 25 17 0 12 := Z 12 6 19 (V (U p3625)) (V p3636)
lemma p3638 : Aug 11 11 11 33 0 9 19 := Y 9 8 25 (U p1811) (U p3637)
lemma p3639 : Aug 11 11 14 41 0 26 1 := Z 1 8 33 (V (U p1811)) (V p3638)
lemma p3640 : Aug 11 14 16 52 0 14 15 := Z 15 11 41 (V (U p3623)) (V p3639)
lemma p3641 : Aug 11 16 17 62 0 20 4 := Z 4 10 52 (V (U p3589)) (V p3640)
lemma p3642 : Aug 11 17 19 63 0 21 19 := Z 19 1 62 (V (U p3611)) (V p3641)
lemma p3643 : Aug 11 19 20 73 0 24 11 := Z 11 10 63 (V (U p3592)) (V p3642)
lemma p3644 : Aug 11 19 23 83 0 29 1 := Z 1 10 73 (V (U p3592)) p3643
lemma p3645 : Aug 11 23 24 100 0 8 12 := Z 12 17 83 (V (U p3574)) (V p3644)
lemma p3646 : Aug 11 24 25 108 0 14 0 := Z 0 8 100 (V (U p2403)) (V p3645)
lemma p3647 : Aug 11 25 26 117 0 0 5 := Z 5 9 108 (V (U p3553)) (V p3646)
lemma p3648 : Aug 11 26 27 117 0 18 0 := Z 0 0 117 (V (U p3562)) (V p3647)
lemma p3649 : Aug 11 27 28 126 0 0 9 := Z 9 9 117 (V (U p3554)) (V p3648)
lemma p3650 : Aug 11 27 30 135 0 0 0 := Z 0 9 126 (V (U p3554)) p3649
lemma p3651 : Aug 1 11 11 0 56 0 6 := matrix_leaf (by decide)
lemma p3652 : Aug 3 11 11 7 49 0 5 := Z 5 0 7 (V (U p1547)) (V p1924)
lemma p3653 : Aug 2 4 9 2 9 7 0 := Z 0 0 2 (V p626) p2119
lemma p3654 : Aug 2 4 11 2 11 9 0 := Z 0 0 2 (V p626) p3653
lemma p3655 : Aug 2 4 6 3 4 1 1 := Z 1 1 2 (V (U p42)) p232
lemma p3656 : Aug 2 4 7 3 6 1 1 := Z 1 0 3 (V (U p160)) p3655
lemma p3657 : Aug 4 5 7 1 18 8 2 := Z 2 1 0 (V (U p733)) (V p1733)
lemma p3658 : Aug 4 7 7 4 19 3 5 := Z 5 3 1 (V (U p3656)) (V p3657)
lemma p3659 : Aug 4 7 9 7 20 4 2 := Z 2 3 4 (V (U p3656)) p3658
lemma p3660 : Aug 4 9 9 9 27 2 2 := Z 2 2 7 (V (U p3653)) (V p3659)
lemma p3661 : Aug 4 9 11 11 34 2 0 := Z 0 2 9 (V (U p3653)) p3660
lemma p3662 : Aug 4 11 11 13 43 0 0 := Z 0 2 11 (V (U p3654)) (V p3661)
lemma p3663 : Aug 2 7 8 2 14 2 5 := Z 5 0 2 (V (U p1718)) p1882
lemma p3664 : Aug 2 8 9 3 18 6 1 := Z 1 1 2 (V (U p1816)) (V p3663)
lemma p3665 : Aug 2 8 11 4 22 7 0 := Z 0 1 3 (V (U p1816)) p3664
lemma p3666 : Aug 1 7 8 0 14 6 0 := matrix_leaf (by decide)
lemma p3667 : Aug 2 6 6 1 15 2 3 := Z 3 0 1 (V (U p230)) (V p3285)
lemma p3668 : Aug 2 6 7 1 19 2 3 := Z 3 0 1 (V (U p230)) p3667
lemma p3669 : Aug 2 7 8 1 30 3 2 := Z 2 0 1 (V (U p2168)) (V p3668)
lemma p3670 : Aug 2 5 5 0 15 2 2 := Z 2 0 0 (V (U p2230)) (V p739)
lemma p3671 : Aug 2 5 6 0 19 2 2 := Z 2 0 0 (V (U p2230)) p3670
lemma p3672 : Aug 3 4 6 2 4 8 1 := Z 1 0 2 (V (U p672)) (V p569)
lemma p3673 : Aug 4 5 6 2 17 4 1 := Y 4 0 2 (U p1345) (U p3672)
lemma p3674 : Aug 5 6 6 2 6 3 17 := Z 17 0 2 (V (U p3671)) (V (U p3673))
lemma p3675 : Aug 6 6 7 7 4 17 1 := Z 1 5 2 (U (V (U p197))) (V (U p3674))
lemma p3676 : Aug 6 7 8 11 20 1 0 := Z 0 4 7 (V (U p630)) (V (U p3675))
lemma p3677 : Aug 7 8 8 12 4 2 19 := Z 19 1 11 (V (U p3669)) (V (U p3676))
lemma p3678 : Aug 7 8 9 12 10 19 2 := Z 2 0 12 (V (U p3666)) (V p3677)
lemma p3679 : Aug 8 9 9 17 21 3 5 := Z 5 5 12 (V (U p1495)) (V (U p3678))
lemma p3680 : Aug 8 9 11 22 23 4 0 := Z 0 5 17 (V (U p1495)) p3679
lemma p3681 : Aug 8 11 11 26 30 0 0 := Z 0 4 22 (V (U p3665)) (V p3680)
lemma p3682 : Aug 11 11 12 39 0 0 17 := Z 17 13 26 (V (U p3662)) (V (U p3681))
lemma p3683 : Aug 11 11 15 46 0 5 10 := Z 10 7 39 (V (U p3652)) p3682
lemma p3684 : Aug 11 11 17 47 0 15 9 := Z 9 1 46 (V (U p2033)) p3683
lemma p3685 : Aug 11 11 19 48 0 25 8 := Z 8 1 47 (V (U p2033)) p3684
lemma p3686 : Aug 11 11 21 49 0 35 7 := Z 7 1 48 (V (U p2033)) p3685
lemma p3687 : Aug 11 11 23 50 0 45 6 := Z 6 1 49 (V (U p2033)) p3686
lemma p3688 : Aug 11 11 25 51 0 55 5 := Z 5 1 50 (V (U p2033)) p3687
lemma p3689 : Aug 11 11 27 52 0 65 4 := Z 4 1 51 (V (U p2033)) p3688
lemma p3690 : Aug 11 11 29 53 0 75 3 := Z 3 1 52 (V (U p2033)) p3689
lemma p3691 : Aug 11 11 31 54 0 85 2 := Z 2 1 53 (V (U p2033)) p3690
lemma p3692 : Aug 11 11 33 55 0 95 1 := Z 1 1 54 (V (U p2033)) p3691
lemma p3693 : Aug 11 11 35 56 0 105 0 := Z 0 1 55 (V (U p2033)) p3692
lemma p3694 : Aug 11 11 36 56 0 111 0 := Z 0 0 56 (V (U p3651)) p3693
lemma p3695 : Aug 11 11 37 56 0 117 0 := Z 0 0 56 (V (U p3651)) p3694
lemma p3696 : Aug 3 11 19 7 86 0 8 := Z 8 0 7 (V (U p1798)) p2270
lemma p3697 : Aug 3 11 20 7 92 0 8 := Z 8 0 7 (V (U p1798)) p3696
lemma p3698 : Aug 3 11 21 7 98 0 8 := Z 8 0 7 (V (U p1798)) p3697
lemma p3699 : Aug 3 11 22 7 104 0 8 := Z 8 0 7 (V (U p1798)) p3698
lemma p3700 : Aug 3 11 23 7 110 0 8 := Z 8 0 7 (V (U p1798)) p3699
lemma p3701 : Aug 3 9 10 3 27 1 12 := Z 12 0 3 (V (U p1986)) p1995
lemma p3702 : Aug 3 10 11 4 34 14 0 := Z 0 1 3 (V (U p2212)) (V p3701)
lemma p3703 : Aug 3 11 11 4 39 0 14 := Z 14 0 4 (V (U p2145)) (V p3702)
lemma p3704 : Aug 3 11 12 4 44 0 14 := Z 14 0 4 (V (U p2145)) p3703
lemma p3705 : Aug 3 11 13 4 49 0 14 := Z 14 0 4 (V (U p2145)) p3704
lemma p3706 : Aug 3 11 14 4 54 0 14 := Z 14 0 4 (V (U p2145)) p3705
lemma p3707 : Aug 3 11 15 4 59 0 14 := Z 14 0 4 (V (U p2145)) p3706
lemma p3708 : Aug 3 11 16 4 64 0 14 := Z 14 0 4 (V (U p2145)) p3707
lemma p3709 : Aug 3 11 17 4 69 0 14 := Z 14 0 4 (V (U p2145)) p3708
lemma p3710 : Aug 3 11 18 4 74 0 14 := Z 14 0 4 (V (U p2145)) p3709
lemma p3711 : Aug 3 11 19 4 79 0 14 := Z 14 0 4 (V (U p2145)) p3710
lemma p3712 : Aug 3 11 20 4 84 0 14 := Z 14 0 4 (V (U p2145)) p3711
lemma p3713 : Aug 3 11 21 4 89 0 14 := Z 14 0 4 (V (U p2145)) p3712
lemma p3714 : Aug 3 11 22 4 94 0 14 := Z 14 0 4 (V (U p2145)) p3713
lemma p3715 : Aug 1 11 18 0 90 0 6 := matrix_leaf (by decide)
lemma p3716 : Aug 2 11 16 4 66 0 7 := Z 7 1 3 (V (U p2024)) p2139
lemma p3717 : Aug 2 11 17 5 66 0 6 := Z 6 1 4 (V (U p2024)) p3716
lemma p3718 : Aug 3 11 12 11 40 0 1 := Z 1 0 11 (V (U p1547)) p1568
lemma p3719 : Aug 3 11 13 11 47 0 1 := Z 1 0 11 (V (U p1547)) p3718
lemma p3720 : Aug 3 11 14 11 54 0 1 := Z 1 0 11 (V (U p1547)) p3719
lemma p3721 : Aug 3 11 15 11 61 0 1 := Z 1 0 11 (V (U p1547)) p3720
lemma p3722 : Aug 1 11 12 0 48 0 7 := matrix_leaf (by decide)
lemma p3723 : Aug 2 8 8 2 12 3 6 := Z 6 0 2 (V (U p1578)) (V p1930)
lemma p3724 : Aug 2 8 9 2 16 3 6 := Z 6 0 2 (V (U p1578)) p3723
lemma p3725 : Aug 2 9 10 2 29 6 3 := Z 3 0 2 (V (U p2444)) (V p3724)
lemma p3726 : Aug 2 9 9 4 27 2 2 := Z 2 0 4 (V (U p1489)) (V p1575)
lemma p3727 : Aug 9 9 10 29 2 2 2 := Z 2 4 25 (V (U p3726)) (V (U p3429))
lemma p3728 : Aug 9 10 11 31 8 5 0 := Z 0 2 29 (V (U p3725)) (V p3727)
lemma p3729 : Aug 10 11 12 38 13 0 1 := Z 1 7 31 (V (U p2262)) (V (U p3728))
lemma p3730 : Aug 11 12 12 44 0 4 7 := Z 7 6 38 (V (U p1822)) (V (U p3729))
lemma p3731 : Aug 11 12 13 44 0 14 4 := Z 4 0 44 (V (U p3722)) (V p3730)
lemma p3732 : Aug 11 12 14 44 0 21 4 := Z 4 0 44 (V (U p3722)) p3731
lemma p3733 : Aug 11 12 15 44 0 28 4 := Z 4 0 44 (V (U p3722)) p3732
lemma p3734 : Aug 11 15 15 55 0 5 17 := Z 17 11 44 (V (U p3721)) (V p3733)
lemma p3735 : Aug 11 15 16 55 0 24 5 := Z 5 0 55 (V (U p3404)) (V p3734)
lemma p3736 : Aug 11 16 17 57 0 14 22 := Z 22 2 55 (V (U p3486)) (V p3735)
lemma p3737 : Aug 11 17 18 62 0 28 9 := Z 9 5 57 (V (U p3717)) (V p3736)
lemma p3738 : Aug 11 18 18 62 0 15 28 := Z 28 0 62 (V (U p3715)) (V p3737)
lemma p3739 : Aug 11 18 19 62 0 21 28 := Z 28 0 62 (V (U p3715)) p3738
lemma p3740 : Aug 11 19 20 71 0 28 12 := Z 12 9 62 (V (U p2107)) (V p3739)
lemma p3741 : Aug 11 20 22 78 0 20 21 := Z 21 7 71 (V (U p3697)) (V p3740)
lemma p3742 : Aug 11 22 23 82 0 35 16 := Z 16 4 78 (V (U p3714)) (V p3741)
lemma p3743 : Aug 11 23 25 89 0 24 28 := Z 28 7 82 (V (U p3700)) (V p3742)
lemma p3744 : Aug 11 23 28 96 0 32 21 := Z 21 7 89 (V (U p3700)) p3743
lemma p3745 : Aug 11 23 31 103 0 40 14 := Z 14 7 96 (V (U p3700)) p3744
lemma p3746 : Aug 11 23 34 110 0 48 7 := Z 7 7 103 (V (U p3700)) p3745
lemma p3747 : Aug 11 23 37 117 0 56 0 := Z 0 7 110 (V (U p3700)) p3746
lemma p3748 : Aug 11 34 37 173 0 0 0 := Y 0 56 117 p3695 p3747
lemma p3749 : Aug 5 5 10 0 0 20 15 := Z 15 0 0 p1212 p1212
lemma p3750 : Aug 3 5 5 0 0 5 10 := Z 10 0 0 (V (U p2840)) (V p2701)
lemma p3751 : Aug 5 5 6 0 15 15 0 := Z 0 0 0 (U (V (U p3750))) (V (U p3750))
lemma p3752 : Aug 5 6 10 0 30 0 15 := Z 15 0 0 (V p3751) (V p3751)
lemma p3753 : Aug 5 10 11 0 50 30 0 := Z 0 0 0 (V (U p3749)) (V p3752)
lemma p3754 : Aug 5 5 6 2 4 12 7 := Z 7 1 1 (V (U p2858)) (V (U p2858))
lemma p3755 : Aug 5 6 10 5 5 15 9 := Z 9 2 3 (V p3754) (V p2867)
lemma p3756 : Aug 3 4 6 1 11 4 2 := Z 2 0 1 (V (U p487)) (V (U p568))
lemma p3757 : Aug 4 6 6 2 11 2 10 := Z 10 1 1 (V (U p3756)) (V (U p1970))
lemma p3758 : Aug 3 6 6 0 18 2 7 := Z 7 0 0 (V (U p2842)) (V (U p2842))
lemma p3759 : Aug 6 6 6 3 3 10 15 := Z 15 0 3 (V (U p3758)) (V (U p1711))
lemma p3760 : Aug 6 6 10 5 5 25 8 := Z 8 2 3 (V (U p3757)) (V p3759)
lemma p3761 : Aug 6 10 11 10 40 17 0 := Z 0 5 5 (V (U p3755)) (V (U p3760))
lemma p3762 : Aug 10 11 11 10 47 0 40 := Z 40 0 10 (V (U p3753)) (V (U p3761))
lemma p3763 : Aug 5 5 11 0 25 30 0 := Z 0 0 0 (V (U p1212)) p3751
lemma p3764 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U p454)) (V (U p454))
lemma p3765 : Aug 3 3 5 3 0 6 0 := Z 0 0 3 (V (U p282)) (V p19)
lemma p3766 : Aug 3 5 6 3 13 3 0 := Z 0 0 3 (V (U p333)) (V (U p3765))
lemma p3767 : Aug 5 6 11 5 22 20 0 := Z 0 2 3 (V (U p2859)) (V p2292)
lemma p3768 : Aug 5 11 11 5 52 0 20 := Z 20 0 5 (V (U p3763)) (V p3767)
lemma p3769 : Aug 3 3 5 0 6 6 2 := Z 2 0 0 (V (U p1256)) (U (V (U p285)))
lemma p3770 : Aug 3 5 6 0 15 2 6 := Z 6 0 0 (V p3769) (V (U p292))
lemma p3771 : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma p3772 : Aug 3 3 3 1 1 3 3 := Z 3 0 1 (V (U p3771)) (V (U p29))
lemma p3773 : Aug 3 3 5 1 5 6 1 := Z 1 0 1 (V (U p1256)) (V (U p3772))
lemma p3774 : Aug 3 5 6 2 13 1 4 := Z 4 1 1 (V (U p3773)) (V (U p412))
lemma p3775 : Aug 5 6 6 2 3 10 13 := Z 13 0 2 (V (U p3770)) (V (U p3774))
lemma p3776 : Aug 2 6 6 2 15 1 2 := Z 2 1 1 (V p1802) (V p1916)
lemma p3777 : Aug 4 6 6 1 16 1 10 := Z 10 0 1 (V (U p2662)) (V (U p2687))
lemma p3778 : Aug 6 6 6 3 2 12 14 := Z 14 2 1 (V (U p3776)) (V (U p3777))
lemma p3779 : Aug 6 6 11 5 22 27 0 := Z 0 2 3 (V (U p3775)) (V (U p3778))
lemma p3780 : Aug 6 11 11 10 47 0 17 := Z 17 5 5 (V (U p3767)) (V (U p3779))
lemma p3781 : Aug 11 11 11 15 0 37 42 := Z 42 5 10 (V (U p3768)) (V (U p3780))
lemma p3782 : Aug 11 11 21 25 0 77 32 := Z 32 10 15 (V (U p3762)) p3781
lemma p3783 : Aug 11 21 22 50 0 64 52 := Z 52 25 25 (V p3782) (V p3782)
lemma p3784 : Aug 5 5 10 5 5 15 6 := Z 6 0 5 p2652 p1945
lemma p3785 : Aug 5 5 6 2 10 12 2 := Z 2 1 1 (V (U p334)) (V (U p334))
lemma p3786 : Aug 4 5 5 2 4 6 6 := Z 6 1 1 (V (U p217)) (V (U p1164))
lemma p3787 : Aug 5 5 6 3 9 9 3 := Z 3 1 2 (V (U p1522)) (V (U p3786))
lemma p3788 : Aug 5 6 10 5 21 5 7 := Z 7 2 3 (V (U p3785)) (V p3787)
lemma p3789 : Aug 5 10 11 10 36 13 0 := Z 0 5 5 (V (U p3784)) (V p3788)
lemma p3790 : Aug 5 5 6 0 3 15 10 := Z 10 0 0 (V (U p2696)) (V (U p916))
lemma p3791 : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U p561)) (V (U p2720))
lemma p3792 : Aug 5 6 10 3 3 18 12 := Z 12 0 3 (V p3790) (V p3791)
lemma p3793 : Aug 5 6 6 0 18 2 13 := Z 13 0 0 (V (U p2983)) (V (U p2983))
lemma p3794 : Aug 6 6 10 3 3 22 15 := Z 15 0 3 (V (U p3793)) (V (U p2854))
lemma p3795 : Aug 6 10 11 6 40 27 0 := Z 0 3 3 (V (U p3792)) (V (U p3794))
lemma p3796 : Aug 10 11 11 16 40 0 30 := Z 30 10 6 (V (U p3789)) (V (U p3795))
lemma p3797 : Aug 2 5 5 0 5 3 5 := Z 5 0 0 (V p278) (V p309)
lemma p3798 : Aug 5 5 5 0 5 8 12 := X 5 0 0 p3797 p2816
lemma p3799 : Aug 3 5 5 0 5 6 6 := Z 6 0 0 (V (U p388)) (V p286)
lemma p3800 : Aug 3 5 5 5 0 0 4 := Z 4 2 3 (V (U p321)) (V p3765)
lemma p3801 : Aug 5 5 6 5 6 10 0 := Z 0 0 5 (V (U p3799)) (V (U p3800))
lemma p3802 : Aug 5 5 11 5 18 18 0 := Z 0 0 5 (V (U p3798)) (U p3801)
lemma p3803 : Aug 5 6 6 3 15 0 10 := Z 10 1 2 (V (U p2889)) (V (U p2743))
lemma p3804 : Aug 5 6 11 3 30 20 0 := Z 0 0 3 (V (U p3790)) (V p3803)
lemma p3805 : Aug 5 11 11 8 48 0 15 := Z 15 5 3 (V p3802) (V p3804)
lemma p3806 : Aug 3 3 6 0 9 9 0 := Z 0 0 0 (U (V (U p291))) (V (U p291))
lemma p3807 : Aug 6 6 6 0 2 15 19 := Y 15 0 0 (U p2760) (U p2761)
lemma p3808 : Aug 6 6 11 2 28 31 0 := Z 0 2 0 (U (V (U p2825))) (V (U p3807))
lemma p3809 : Aug 6 11 11 3 53 0 30 := Z 30 1 2 (V (U p2987)) (V p3808)
lemma p3810 : Aug 11 11 11 11 0 45 45 := Z 45 8 3 (V (U p3805)) (V (U p3809))
lemma p3811 : Aug 11 11 21 27 0 75 29 := Z 29 16 11 (V (U p3796)) p3810
lemma p3812 : Aug 5 6 10 0 0 25 15 := Z 15 0 0 (V (U p847)) p848
lemma p3813 : Aug 4 6 6 0 21 0 10 := Z 10 0 0 (V (U p516)) (V (U p2782))
lemma p3814 : Aug 2 6 6 0 21 0 5 := Z 5 0 0 (V (U p512)) (V p2785)
lemma p3815 : Aug 6 6 6 0 0 15 21 := Z 21 0 0 (V (U p3814)) (V (U p3813))
lemma p3816 : Aug 6 6 10 0 0 25 21 := Z 21 0 0 (V (U p3813)) p3815
lemma p3817 : Aug 6 10 11 0 50 36 0 := Z 0 0 0 (V (U p3812)) (V (U p3816))
lemma p3818 : Aug 10 11 12 10 53 0 40 := Z 40 0 10 (V (U p3817)) (V (U p3761))
lemma p3819 : Aug 3 5 5 0 10 0 9 := Z 9 0 0 (V (U p304)) (V p292)
lemma p3820 : Aug 5 5 6 0 0 18 10 := Z 10 0 0 (V (U p3819)) (V (U p3819))
lemma p3821 : Aug 5 6 6 0 18 0 15 := Z 15 0 0 (V (U p2702)) (V (U p2702))
lemma p3822 : Aug 5 6 11 0 36 25 0 := Z 0 0 0 (V (U p3820)) (V p3821)
lemma p3823 : Aug 5 6 6 2 0 10 15 := Z 15 1 1 (V (U p822)) (V (U p822))
lemma p3824 : Aug 6 6 11 2 25 34 0 := Z 0 2 0 (V (U p3823)) (V (U p3807))
lemma p3825 : Aug 6 11 11 2 50 0 34 := Z 34 0 2 (V (U p3822)) (V p3824)
lemma p3826 : Aug 3 3 5 0 5 5 3 := Z 3 0 0 (V (U p284)) p1730
lemma p3827 : Aug 3 5 6 1 13 3 4 := Z 4 0 1 (V p3826) (V (U p840))
lemma p3828 : Aug 3 5 6 4 10 0 2 := Z 2 2 2 (V (U p669)) (V (U p669))
lemma p3829 : Aug 5 6 6 5 3 6 9 := Z 9 1 4 (V (U p3827)) (V (U p3828))
lemma p3830 : Aug 3 6 6 0 16 3 7 := Z 7 0 0 (V p1668) (V (U p2842))
lemma p3831 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U p29)) p37
lemma p3832 : Aug 3 6 6 3 13 2 3 := Z 3 0 3 (V (U p3516)) (V p3831)
lemma p3833 : Aug 6 6 6 3 5 10 13 := Z 13 0 3 (V (U p3830)) (V (U p3832))
lemma p3834 : Aug 6 6 11 8 19 19 0 := Z 0 5 3 (U (V (U p3829))) (V (U p3833))
lemma p3835 : Aug 6 11 11 13 39 0 14 := Z 14 5 8 (V (U p3767)) (V p3834)
lemma p3836 : Aug 11 11 12 15 0 48 37 := Z 37 2 13 (V (U p3825)) (V (U p3835))
lemma p3837 : Aug 11 12 21 25 0 77 38 := Z 38 10 15 (V (U p3818)) (V p3836)
lemma p3838 : Aug 11 21 23 52 0 67 50 := Z 50 27 25 (V p3811) (V p3837)
lemma p3839 : Aug 11 21 45 102 0 131 0 := Z 0 50 52 p3783 p3838
lemma p3840 : Aug 5 6 9 2 3 23 9 := Z 9 0 2 (V (U p2637)) (V p2943)
lemma p3841 : Aug 6 6 9 3 2 20 15 := Z 15 0 3 (V (U p2664)) (V (U p2854))
lemma p3842 : Aug 6 9 11 5 43 24 0 := Z 0 2 3 (V (U p3840)) (V (U p3841))
lemma p3843 : Aug 9 11 12 10 48 0 38 := Z 38 5 5 (V (U p3842)) (V (U p3842))
lemma p3844 : Aug 5 6 9 4 3 17 9 := Z 9 1 3 (V (U p817)) (V p761)
lemma p3845 : Aug 3 4 6 1 9 7 1 := Z 1 0 1 (V (U p386)) (V (U p181))
lemma p3846 : Aug 4 6 6 2 14 2 8 := Z 8 1 1 (V (U p3845)) (V (U p3845))
lemma p3847 : Aug 6 6 9 3 4 21 13 := Z 13 2 1 (V (U p3846)) (V (U p2871))
lemma p3848 : Aug 6 9 11 7 38 22 0 := Z 0 4 3 (V (U p3844)) (V (U p3847))
lemma p3849 : Aug 9 11 12 14 44 0 31 := Z 31 7 7 (V (U p3848)) (V (U p3848))
lemma p3850 : Aug 11 12 18 24 0 69 34 := Z 34 10 14 (V (U p3843)) (V (U p3849))
lemma p3851 : Aug 4 6 9 0 27 3 10 := Z 10 0 0 (V (U p2782)) (V p2742)
lemma p3852 : Aug 5 6 9 3 24 1 10 := Z 10 2 1 (V (U p2743)) (V (U p2844))
lemma p3853 : Aug 6 9 9 3 4 20 24 := Z 24 0 3 (V (U p3851)) (V (U p3852))
lemma p3854 : Aug 9 9 11 7 37 41 0 := Z 0 4 3 (V (U p2836)) (V (U p3853))
lemma p3855 : Aug 9 11 15 12 61 0 36 := Z 36 5 7 (V (U p3842)) (V p3854)
lemma p3856 : Aug 4 5 5 1 7 2 10 := Z 10 0 1 (V (U p739)) (V (U p866))
lemma p3857 : Aug 5 5 7 3 3 16 5 := Z 5 2 1 (V (U p413)) (V (U p3856))
lemma p3858 : Aug 5 7 9 4 4 12 15 := Z 15 1 3 (V (U p859)) (V p3857)
lemma p3859 : Aug 5 6 7 3 12 3 12 := Z 12 1 2 (V (U p2843)) (V (U p1264))
lemma p3860 : Aug 6 7 9 4 4 25 11 := Z 11 1 3 (V (U p2618)) (V (U p3859))
lemma p3861 : Aug 7 9 11 8 37 26 0 := Z 0 4 4 (V (U p3858)) (V (U p3860))
lemma p3862 : Aug 9 11 15 17 56 0 28 := Z 28 8 9 (V (U p3861)) (V (U p2370))
lemma p3863 : Aug 11 15 18 29 0 64 44 := Z 44 12 17 (V (U p3855)) (V (U p3862))
lemma p3864 : Aug 11 18 27 53 0 78 40 := Z 40 24 29 (V p3850) (V p3863)
lemma p3865 : Aug 4 5 9 2 21 2 6 := Z 6 1 1 (V (U p816)) p893
lemma p3866 : Aug 5 5 5 0 2 10 13 := Y 10 0 0 (U p2669) (U p2696)
lemma p3867 : Aug 5 5 9 0 4 23 10 := Z 10 0 0 (V (U p723)) (V p3866)
lemma p3868 : Aug 5 9 9 2 6 16 21 := Z 21 2 0 (V (U p3865)) (V p3867)
lemma p3869 : Aug 4 4 6 2 8 10 0 := Z 0 1 1 (V (U p346)) (V (U p346))
lemma p3870 : Aug 4 6 9 4 22 1 6 := Z 6 2 2 (V (U p3869)) (V p2725)
lemma p3871 : Aug 3 5 9 0 3 9 9 := Z 9 0 0 (V p322) p375
lemma p3872 : Aug 5 6 9 2 24 1 12 := Y 1 0 2 (U p3871) (U p2643)
lemma p3873 : Aug 6 9 9 6 2 18 20 := Z 20 4 2 (V (U p3870)) (V (U p3872))
lemma p3874 : Aug 9 9 11 8 36 39 0 := Z 0 2 6 (V (U p3868)) (U (V (U p3873)))
lemma p3875 : Aug 4 4 5 0 6 9 4 := Z 4 0 0 (V (U p673)) (V (U p783))
lemma p3876 : Aug 4 5 9 0 24 6 6 := Z 6 0 0 (V (U p3875)) p2232
lemma p3877 : Aug 5 5 9 0 3 24 10 := Z 10 0 0 (V (U p2670)) (V p3866)
lemma p3878 : Aug 5 9 9 0 9 16 24 := Z 24 0 0 (V (U p3876)) (V p3877)
lemma p3879 : Aug 3 5 6 5 5 3 0 := Z 0 2 3 (V p337) (V (U p86))
lemma p3880 : Aug 3 6 9 6 16 0 2 := Z 2 1 5 (V p1970) (V p3879)
lemma p3881 : Aug 6 9 9 9 0 13 19 := Y 13 6 3 (U p3880) p883
lemma p3882 : Aug 9 9 11 9 35 37 0 := Z 0 0 9 (V (U p3878)) (U (V (U p3881)))
lemma p3883 : Aug 9 11 18 17 76 0 27 := Z 27 8 9 (V (U p3874)) (V (U p3882))
lemma p3884 : Aug 9 11 27 25 115 0 19 := Z 19 8 17 (V (U p3874)) p3883
lemma p3885 : Aug 9 11 12 10 52 0 35 := Z 35 5 5 (V (U p2865)) (V (U p2865))
lemma p3886 : Aug 5 6 9 4 3 14 11 := Z 11 2 2 (V (U p791)) (V p2859)
lemma p3887 : Aug 6 9 11 7 35 24 0 := Z 0 4 3 (V (U p3886)) (V (U p3847))
lemma p3888 : Aug 9 11 12 14 48 0 28 := Z 28 7 7 (V (U p3887)) (V (U p3887))
lemma p3889 : Aug 11 12 18 24 0 63 38 := Z 38 10 14 (V (U p3885)) (V (U p3888))
lemma p3890 : Aug 9 11 15 12 66 0 33 := Z 33 6 6 (V (U p2737)) (V (U p2797))
lemma p3891 : Aug 3 5 9 0 22 3 6 := Z 6 0 0 (V p942) p287
lemma p3892 : Aug 3 3 6 3 0 6 1 := Z 1 1 2 (V (U p10)) p490
lemma p3893 : Aug 3 5 6 3 10 0 4 := Y 0 0 3 (U p3116) (U p3892)
lemma p3894 : Aug 4 5 6 4 11 0 4 := Z 4 0 4 (V (U p858)) (V (U p415))
lemma p3895 : Aug 5 6 6 4 0 9 11 := Z 11 0 4 (V (U p279)) (V (U p3894))
lemma p3896 : Aug 5 6 9 7 0 15 6 := Z 6 3 4 (V (U p3893)) (V p3895)
lemma p3897 : Aug 5 9 9 7 3 12 15 := Z 15 0 7 (V (U p3891)) (V p3896)
lemma p3898 : Aug 4 6 9 2 26 1 8 := Z 8 1 1 (V (U p957)) (V p2703)
lemma p3899 : Aug 3 4 5 0 5 5 5 := Z 5 0 0 (V (U p172)) (V p487)
lemma p3900 : Aug 4 5 6 0 10 10 5 := Z 5 0 0 (V (U p3899)) (V (U p3899))
lemma p3901 : Aug 5 6 9 1 27 6 9 := Z 9 0 1 (V (U p3900)) (V (U p2773))
lemma p3902 : Aug 6 9 9 3 7 17 25 := Z 25 2 1 (V (U p3898)) (V (U p3901))
lemma p3903 : Aug 9 9 11 10 32 37 0 := Z 0 7 3 (U (V (U p3897))) (V (U p3902))
lemma p3904 : Aug 9 11 15 17 61 0 25 := Z 25 7 10 (V (U p3887)) (V (U p3903))
lemma p3905 : Aug 11 15 18 29 0 58 49 := Z 49 12 17 (V (U p3890)) (V (U p3904))
lemma p3906 : Aug 11 18 27 53 0 87 34 := Z 34 24 29 (V p3889) (V p3905)
lemma p3907 : Aug 11 27 27 78 0 53 62 := Z 62 25 53 (V (U p3884)) (V p3906)
lemma p3908 : Aug 11 27 45 131 0 102 0 := Z 0 53 78 (V p3864) (V p3907)
lemma p3909 : Aug 11 45 48 233 0 0 0 := Z 0 102 131 (V p3839) (V p3908)
lemma p3910 : Aug 2 11 51 10 251 0 0 := Z 0 0 10 (V (U p2086)) p2536
lemma p3911 : Aug 2 11 52 10 257 0 0 := Z 0 0 10 (V (U p2086)) p3910
lemma p3912 : Aug 2 11 53 10 263 0 0 := Z 0 0 10 (V (U p2086)) p3911
lemma p3913 : Aug 2 11 54 10 269 0 0 := Z 0 0 10 (V (U p2086)) p3912
lemma p3914 : Aug 2 11 55 10 275 0 0 := Z 0 0 10 (V (U p2086)) p3913
lemma p3915 : Aug 2 11 56 10 281 0 0 := Z 0 0 10 (V (U p2086)) p3914
lemma p3916 : Aug 2 11 57 10 287 0 0 := Z 0 0 10 (V (U p2086)) p3915
lemma p3917 : Aug 2 11 58 10 293 0 0 := Z 0 0 10 (V (U p2086)) p3916
lemma p3918 : Aug 2 11 59 10 299 0 0 := Z 0 0 10 (V (U p2086)) p3917
lemma p3919 : Aug 2 11 60 10 305 0 0 := Z 0 0 10 (V (U p2086)) p3918
lemma p3920 : Aug 1 11 59 0 295 0 6 := matrix_leaf (by decide)
lemma p3921 : Aug 1 11 57 0 285 0 6 := matrix_leaf (by decide)
lemma p3922 : Aug 1 11 55 0 275 0 6 := matrix_leaf (by decide)
lemma p3923 : Aug 1 11 53 0 265 0 6 := matrix_leaf (by decide)
lemma p3924 : Aug 1 11 51 0 255 0 6 := matrix_leaf (by decide)
lemma p3925 : Aug 11 49 51 245 0 16 0 := Z 0 0 245 (V (U p2537)) p2612
lemma p3926 : Aug 11 51 51 255 0 0 6 := Z 6 10 245 (V (U p3910)) (V p3925)
lemma p3927 : Aug 11 51 52 255 0 12 0 := Z 0 0 255 (V (U p3924)) (V p3926)
lemma p3928 : Aug 11 51 53 255 0 18 0 := Z 0 0 255 (V (U p3924)) p3927
lemma p3929 : Aug 11 53 53 265 0 0 8 := Z 8 10 255 (V (U p3912)) (V p3928)
lemma p3930 : Aug 11 53 54 265 0 14 0 := Z 0 0 265 (V (U p3923)) (V p3929)
lemma p3931 : Aug 11 53 55 265 0 20 0 := Z 0 0 265 (V (U p3923)) p3930
lemma p3932 : Aug 11 55 55 275 0 0 10 := Z 10 10 265 (V (U p3914)) (V p3931)
lemma p3933 : Aug 11 55 56 275 0 16 0 := Z 0 0 275 (V (U p3922)) (V p3932)
lemma p3934 : Aug 11 55 57 275 0 22 0 := Z 0 0 275 (V (U p3922)) p3933
lemma p3935 : Aug 11 57 57 285 0 0 12 := Z 12 10 275 (V (U p3916)) (V p3934)
lemma p3936 : Aug 11 57 58 285 0 18 0 := Z 0 0 285 (V (U p3921)) (V p3935)
lemma p3937 : Aug 11 57 59 285 0 24 0 := Z 0 0 285 (V (U p3921)) p3936
lemma p3938 : Aug 11 59 59 295 0 0 14 := Z 14 10 285 (V (U p3918)) (V p3937)
lemma p3939 : Aug 11 59 60 295 0 20 0 := Z 0 0 295 (V (U p3920)) (V p3938)
lemma p3940 : Aug 11 60 61 305 0 0 10 := Z 10 10 295 (V (U p3919)) (V p3939)
lemma p3941 : Aug 11 60 63 315 0 0 0 := Z 0 10 305 (V (U p3919)) p3940
lemma p3942 : Aug 6 11 12 4 60 0 27 := Z 27 2 2 (V (U p2829)) (V (U p2829))
lemma p3943 : Aug 11 12 12 8 0 54 56 := Z 56 4 4 (V (U p3942)) (V (U p3942))
lemma p3944 : Aug 11 12 21 14 0 98 48 := Z 48 6 8 (V (U p2831)) (V p3943)
lemma p3945 : Aug 11 21 24 28 0 96 84 := Z 84 14 14 (V p3944) (V p3944)
lemma p3946 : Aug 11 12 24 16 0 112 46 := Z 46 8 8 (V p3943) (V p3943)
lemma p3947 : Aug 11 24 24 32 0 92 96 := Z 96 16 16 (V p3946) (V p3946)
lemma p3948 : Aug 11 24 45 60 0 180 64 := Z 64 28 32 (V p3945) (V p3947)
lemma p3949 : Aug 11 45 48 120 0 128 120 := Z 120 60 60 (V p3948) (V p3948)
lemma p3950 : Aug 11 24 48 64 0 192 60 := Z 60 32 32 (V p3947) (V p3947)
lemma p3951 : Aug 11 48 48 128 0 120 128 := Z 128 64 64 (V p3950) (V p3950)
lemma p3952 : Aug 11 48 93 248 0 248 0 := Z 0 120 128 (V p3949) (V p3951)
lemma p3953 : Aug 11 93 96 496 0 0 0 := Z 0 248 248 (V p3952) (V p3952)
lemma p3954 : Aug 5 6 12 2 0 27 13 := Z 13 0 2 p848 p2825
lemma p3955 : Aug 3 6 6 0 18 0 9 := Z 9 0 0 (V p3806) (V p3806)
lemma p3956 : Aug 6 6 6 0 1 17 18 := Z 18 0 0 (V (U p3955)) (V (U p2827))
lemma p3957 : Aug 6 6 12 0 2 36 17 := Z 17 0 0 (V p3956) (V p3956)
lemma p3958 : Aug 6 11 12 2 63 0 30 := Y 0 2 0 (U p3954) (U p3957)
lemma p3959 : Aug 11 12 12 4 0 60 61 := Z 61 2 2 (V (U p3958)) (V (U p3958))
lemma p3960 : Aug 11 12 24 8 0 122 56 := Z 56 4 4 (V p3959) (V p3959)
lemma p3961 : Aug 11 24 24 16 0 112 114 := Z 114 8 8 (V p3960) (V p3960)
lemma p3962 : Aug 11 24 48 32 0 228 96 := Z 96 16 16 (V p3961) (V p3961)
lemma p3963 : Aug 11 48 48 64 0 192 196 := Z 196 32 32 (V p3962) (V p3962)
lemma p3964 : Aug 11 48 96 128 0 392 128 := Z 128 64 64 (V p3963) (V p3963)
lemma p3965 : Aug 11 96 96 256 0 256 264 := Z 264 128 128 (V p3964) (V p3964)
lemma p3966 : Aug 11 96 192 512 0 528 0 := Z 0 256 256 (V p3965) (V p3965)
lemma p3967 : Aug 2 4 6 0 0 6 4 := Z 4 0 0 (V p802) (V p802)
lemma p3968 : Aug 2 6 9 1 0 8 5 := Z 5 0 1 (V p3967) (V p310)
lemma p3969 : Aug 6 9 9 0 39 1 27 := Z 27 0 0 (V (U p3247)) (V (U p2986))
lemma p3970 : Aug 6 9 11 1 47 32 0 := Z 0 1 0 (V (U p3968)) (V p3969)
lemma p3971 : Aug 9 11 12 3 62 0 45 := Z 45 1 2 (V (U p3970)) (V (U p2765))
lemma p3972 : Aug 11 12 15 5 0 75 60 := Z 60 2 3 (V (U p3958)) (V (U p3971))
lemma p3973 : Aug 11 15 24 10 0 120 70 := Z 70 5 5 (V p3972) (V p3972)
lemma p3974 : Aug 11 24 27 18 0 126 112 := Z 112 8 10 (V p3960) (V p3973)
lemma p3975 : Aug 11 27 48 36 0 224 108 := Z 108 18 18 (V p3974) (V p3974)
lemma p3976 : Aug 11 48 51 68 0 204 192 := Z 192 32 36 (V p3962) (V p3975)
lemma p3977 : Aug 11 51 96 136 0 384 136 := Z 136 68 68 (V p3976) (V p3976)
lemma p3978 : Aug 11 96 99 264 0 264 256 := Z 256 128 136 (V p3964) (V p3977)
lemma p3979 : Aug 11 99 192 528 0 512 0 := Z 0 264 264 (V p3978) (V p3978)
lemma p3980 : Aug 11 192 195 1040 0 0 0 := Z 0 512 528 (V p3966) (V p3979)
lemma p3981 : Aug 1 2 11 1 6 4 0 := matrix_leaf (by decide)
lemma p3982 : Aug 2 9 10 6 29 1 0 := Z 0 0 6 (V (U p1489)) (V p1511)
lemma p3983 : Aug 2 10 10 6 36 0 1 := Z 1 0 6 (V (U p1538)) (V p3982)
lemma p3984 : Aug 2 10 11 6 43 1 0 := Z 0 0 6 (V (U p1815)) (V p3983)
lemma p3985 : Aug 2 11 11 7 47 0 0 := Z 0 1 6 (V (U p3981)) (V p3984)
lemma p3986 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma p3987 : Aug 2 3 10 2 10 5 0 := Z 0 0 2 (V (U p3986)) p1552
lemma p3988 : Aug 2 3 11 2 12 5 0 := Z 0 0 2 (V (U p16)) p3987
lemma p3989 : Aug 3 3 9 3 7 7 0 := Z 0 0 3 (V (U p14)) (U p1614)
lemma p3990 : Aug 3 3 10 3 7 9 0 := Z 0 0 3 (V (U p14)) p3989
lemma p3991 : Aug 3 3 11 3 7 11 0 := Z 0 0 3 (V (U p14)) p3990
lemma p3992 : Aug 3 5 7 5 5 5 0 := Z 0 0 5 (V (U p444)) p3879
lemma p3993 : Aug 3 7 7 7 7 0 3 := Z 3 2 5 (V (U p1673)) (V p3992)
lemma p3994 : Aug 3 7 8 7 7 5 0 := Z 0 0 7 (V (U p1699)) (V p3993)
lemma p3995 : Aug 3 7 9 7 7 7 0 := Z 0 0 7 (V (U p1699)) p3994
lemma p3996 : Aug 3 9 9 9 9 0 5 := Z 5 2 7 (V (U p1675)) (V p3995)
lemma p3997 : Aug 3 9 10 9 15 5 0 := Z 0 0 9 (V (U p1709)) (V p3996)
lemma p3998 : Aug 3 9 11 9 21 5 0 := Z 0 0 9 (V (U p1709)) p3997
lemma p3999 : Aug 3 11 12 12 28 0 2 := Z 2 3 9 (V p3991) (V p3998)
lemma p4000 : Aug 3 11 14 14 33 0 0 := Z 0 2 12 (V (U p3988)) p3999
lemma p4001 : Aug 1 8 11 0 40 6 0 := matrix_leaf (by decide)
lemma p4002 : Aug 2 3 7 1 5 5 1 := Z 1 0 1 (V (U p16)) p1608
lemma p4003 : Aug 2 3 8 1 7 5 1 := Z 1 0 1 (V (U p16)) p4002
lemma p4004 : Aug 3 3 8 2 6 10 0 := Z 0 2 0 (V (U p668)) p3513
lemma p4005 : Aug 3 8 9 7 27 0 1 := Z 1 2 5 (V (U p4004)) (V p1619)
lemma p4006 : Aug 3 8 11 8 32 1 0 := Z 0 1 7 (V (U p4003)) p4005
lemma p4007 : Aug 1 2 8 0 7 5 0 := matrix_leaf (by decide)
lemma p4008 : Aug 2 8 9 4 21 1 3 := Z 3 0 4 (V (U p4007)) p1818
lemma p4009 : Aug 2 7 8 4 19 2 0 := Z 0 0 4 (V (U p1721)) (V p236)
lemma p4010 : Aug 2 8 8 4 24 0 2 := Z 2 0 4 (V (U p634)) (V p4009)
lemma p4011 : Aug 2 8 9 4 29 0 2 := Z 2 0 4 (V (U p634)) p4010
lemma p4012 : Aug 7 7 8 14 5 11 0 := Z 0 0 14 (V (U p1519)) (V (U p1527))
lemma p4013 : Aug 7 8 9 17 16 0 2 := Z 2 3 14 (V (U p2227)) (V (U p4012))
lemma p4014 : Aug 8 9 9 21 0 4 12 := Z 12 4 17 (V (U p4011)) (V (U p4013))
lemma p4015 : Aug 8 9 11 25 1 15 0 := Z 0 4 21 (V (U p4008)) (V p4014)
lemma p4016 : Aug 8 11 12 33 2 0 7 := Z 7 8 25 (V (U p4006)) (V p4015)
lemma p4017 : Aug 8 11 13 33 8 0 7 := Z 7 0 33 (V (U p4001)) p4016
lemma p4018 : Aug 8 11 14 33 14 0 7 := Z 7 0 33 (V (U p4001)) p4017
lemma p4019 : Aug 11 11 14 47 0 0 7 := Y 0 14 33 (U p4000) (U p4018)
lemma p4020 : Aug 11 11 16 54 0 0 0 := Z 0 7 47 (V (U p3985)) p4019
lemma p4021 : Aug 1 11 12 4 56 0 0 := matrix_leaf (by decide)
lemma p4022 : Aug 2 7 10 4 15 6 0 := Z 0 1 3 (V p1579) p1582
lemma p4023 : Aug 2 7 11 4 20 6 0 := Z 0 0 4 (V (U p1721)) p4022
lemma p4024 : Aug 2 7 9 5 14 0 2 := Z 2 1 4 (V (U p510)) p2450
lemma p4025 : Aug 2 7 10 6 14 0 1 := Z 1 1 5 (V (U p510)) p4024
lemma p4026 : Aug 2 7 9 3 14 2 4 := Z 4 1 2 (V (U p510)) p3663
lemma p4027 : Aug 2 7 8 6 7 0 1 := Z 1 1 5 (V (U p510)) p1332
lemma p4028 : Aug 2 7 7 3 7 2 4 := Z 4 1 2 (V (U p510)) (V p2284)
lemma p4029 : Aug 2 6 6 1 21 0 3 := Z 3 0 1 (V (U p230)) (V p2771)
lemma p4030 : Aug 2 6 7 1 25 0 3 := Z 3 0 1 (V (U p230)) p4029
lemma p4031 : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma p4032 : Aug 4 5 5 0 5 4 12 := Z 12 0 0 (V (U p1122)) (V p2290)
lemma p4033 : Aug 5 5 5 0 4 5 16 := Y 5 0 0 (U p4031) (U p4032)
lemma p4034 : Aug 5 5 6 0 4 20 5 := Z 5 0 0 (V (U p4031)) (V p4033)
lemma p4035 : Aug 5 6 7 1 25 8 3 := Z 3 1 0 (V (U p1897)) (V (U p4034))
lemma p4036 : Aug 6 7 7 2 8 6 24 := Z 24 1 1 (V (U p4030)) (V (U p4035))
lemma p4037 : Aug 7 7 8 5 8 28 5 := Z 5 3 2 (V (U p4028)) (V (U p4036))
lemma p4038 : Aug 7 8 9 11 28 6 2 := Z 2 6 5 (V (U p4027)) (V (U p4037))
lemma p4039 : Aug 7 9 10 14 30 6 3 := Z 3 3 11 (V (U p4026)) (V p4038)
lemma p4040 : Aug 7 10 11 20 30 4 0 := Z 0 6 14 (V (U p4025)) (V p4039)
lemma p4041 : Aug 7 11 12 24 36 0 0 := Z 0 4 20 (V (U p4023)) (V p4040)
lemma p4042 : Aug 11 12 14 48 0 0 12 := Z 12 24 24 (V (U p4041)) (V (U p4041))
lemma p4043 : Aug 11 12 15 52 0 0 8 := Z 8 4 48 (V (U p4021)) p4042
lemma p4044 : Aug 11 12 16 56 0 0 4 := Z 4 4 52 (V (U p4021)) p4043
lemma p4045 : Aug 11 12 17 60 0 0 0 := Z 0 4 56 (V (U p4021)) p4044
lemma p4046 : Aug 2 3 11 2 9 7 0 := Z 0 0 2 (V (U p3986)) p1611
lemma p4047 : Aug 3 7 8 5 22 2 1 := Z 1 0 5 (V (U p1756)) (V p1703)
lemma p4048 : Aug 3 8 9 6 25 3 1 := Z 1 1 5 (V (U p2252)) (V p4047)
lemma p4049 : Aug 3 9 9 6 31 1 3 := Z 3 0 6 (V (U p1709)) (V p4048)
lemma p4050 : Aug 3 9 11 7 38 4 0 := Z 0 1 6 (V (U p1779)) (V p4049)
lemma p4051 : Aug 3 11 12 9 52 0 2 := Z 2 2 7 (V (U p3515)) (V p4050)
lemma p4052 : Aug 3 11 14 11 59 0 0 := Z 0 2 9 (V (U p4046)) p4051
lemma p4053 : Aug 1 11 13 0 48 0 8 := matrix_leaf (by decide)
lemma p4054 : Aug 1 2 11 1 9 2 0 := matrix_leaf (by decide)
lemma p4055 : Aug 2 11 13 7 41 0 3 := Z 3 1 6 (V (U p4054)) p2095
lemma p4056 : Aug 8 11 13 31 17 0 6 := Z 6 6 25 (V (U p3625)) p3637
lemma p4057 : Aug 11 11 13 41 0 7 11 := Y 7 10 31 (U p3586) (U p4056)
lemma p4058 : Aug 11 13 13 48 0 0 14 := Y 0 7 41 (U p4055) p4057
lemma p4059 : Aug 11 13 14 48 0 22 0 := Z 0 0 48 (V (U p4053)) (V p4058)
lemma p4060 : Aug 11 14 16 59 0 0 11 := Z 11 11 48 (V (U p4052)) (V p4059)
lemma p4061 : Aug 11 14 19 70 0 0 0 := Z 0 11 59 (V (U p4052)) p4060
lemma p4062 : Aug 2 4 10 2 10 8 0 := Z 0 0 2 (V p626) p2057
lemma p4063 : Aug 2 4 11 2 13 8 0 := Z 0 0 2 (V (U p215)) p4062
lemma p4064 : Aug 1 4 9 0 9 0 3 := matrix_leaf (by decide)
lemma p4065 : Aug 2 3 4 3 0 1 0 := Z 0 1 2 (V (U p8)) p668
lemma p4066 : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V p1070) (V p1070)
lemma p4067 : Aug 3 4 8 3 3 12 0 := Z 0 3 0 (V (U p4065)) p4066
lemma p4068 : Aug 3 4 9 3 6 12 0 := Z 0 0 3 (V (U p566)) p4067
lemma p4069 : Aug 4 4 6 3 3 12 0 := X 3 0 3 p1345 p2548
lemma p4070 : Aug 4 6 6 3 21 0 3 := Z 3 0 3 (V (U p1345)) (V (U p4069))
lemma p4071 : Aug 4 6 8 6 24 0 0 := Z 0 3 3 (V (U p2548)) p4070
lemma p4072 : Aug 4 6 9 6 24 3 0 := Z 0 0 6 (V (U p2547)) p4071
lemma p4073 : Aug 4 9 9 9 36 0 0 := Z 0 3 6 (V (U p4068)) (V p4072)
lemma p4074 : Aug 4 9 10 9 36 3 0 := Z 0 0 9 (V (U p4064)) p4073
lemma p4075 : Aug 4 9 11 9 36 6 0 := Z 0 0 9 (V (U p4064)) p4074
lemma p4076 : Aug 4 11 11 11 44 0 4 := Z 4 2 9 (V (U p4063)) (V p4075)
lemma p4077 : Aug 4 11 13 13 52 0 2 := Z 2 2 11 (V (U p4063)) p4076
lemma p4078 : Aug 4 11 15 15 60 0 0 := Z 0 2 13 (V (U p4063)) p4077
lemma p4079 : Aug 11 12 15 45 0 30 0 := Z 0 6 39 (V (U p2095)) p2459
lemma p4080 : Aug 11 15 16 60 0 0 15 := Z 15 15 45 (V (U p4078)) (V p4079)
lemma p4081 : Aug 11 15 20 75 0 0 0 := Z 0 15 60 (V (U p4078)) p4080
lemma p4082 : Aug 1 11 11 0 45 0 7 := matrix_leaf (by decide)
lemma p4083 : Aug 2 4 6 1 5 4 2 := Z 2 0 1 (V p97) (V p644)
lemma p4084 : Aug 2 6 6 1 9 3 4 := Z 4 0 1 (V p1838) (V p4083)
lemma p4085 : Aug 2 6 7 1 13 4 3 := Z 3 0 1 (V (U p230)) (V p4084)
lemma p4086 : Aug 2 7 8 2 15 4 3 := Z 3 1 1 (V p1359) (V p4085)
lemma p4087 : Aug 2 8 8 2 20 3 4 := Z 4 0 2 (V (U p634)) (V p4086)
lemma p4088 : Aug 2 8 9 2 25 3 4 := Z 4 0 2 (V (U p634)) p4087
lemma p4089 : Aug 2 9 10 3 29 5 2 := Z 2 1 2 (V p2088) (V p4088)
lemma p4090 : Aug 9 9 10 29 1 3 2 := Z 2 4 25 (V (U p2164)) (V (U p3429))
lemma p4091 : Aug 9 10 11 32 6 4 0 := Z 0 3 29 (V (U p4089)) (V p4090)
lemma p4092 : Aug 10 11 11 38 7 0 0 := Z 0 6 32 (V (U p1821)) (V (U p4091))
lemma p4093 : Aug 11 11 13 45 0 8 0 := Z 0 7 38 (V (U p2263)) (V (U p4092))
lemma p4094 : Aug 11 11 14 45 0 15 0 := Z 0 0 45 (V (U p4082)) p4093
lemma p4095 : Aug 11 11 15 45 0 22 0 := Z 0 0 45 (V (U p4082)) p4094
lemma p4096 : Aug 11 11 16 45 0 29 0 := Z 0 0 45 (V (U p4082)) p4095
lemma p4097 : Aug 11 11 17 45 0 36 0 := Z 0 0 45 (V (U p4082)) p4096
lemma p4098 : Aug 11 11 18 45 0 43 0 := Z 0 0 45 (V (U p4082)) p4097
lemma p4099 : Aug 11 11 19 45 0 50 0 := Z 0 0 45 (V (U p4082)) p4098
lemma p4100 : Aug 11 11 20 45 0 57 0 := Z 0 0 45 (V (U p4082)) p4099
lemma p4101 : Aug 1 11 14 0 57 0 7 := matrix_leaf (by decide)
lemma p4102 : Aug 11 14 20 57 0 45 0 := Z 0 0 57 (V (U p4101)) p2464
lemma p4103 : Aug 11 20 25 102 0 0 0 := Z 0 45 57 (V p4100) (V p4102)
lemma p4104 : Aug 4 6 6 1 16 2 9 := Z 9 0 1 (V (U p2319)) (V (U p3845))
lemma p4105 : Aug 6 6 6 3 3 11 14 := Z 14 2 1 (V (U p3776)) (V (U p4104))
lemma p4106 : Aug 6 6 11 6 20 25 0 := Z 0 3 3 (V (U p768)) (V (U p4105))
lemma p4107 : Aug 6 11 12 12 50 0 14 := Z 14 6 6 (V (U p4106)) (V (U p4106))
lemma p4108 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U p1450)) (V p68)
lemma p4109 : Aug 2 3 3 0 2 1 4 := Z 4 0 0 (V (U p281)) (V p4108)
lemma p4110 : Aug 3 3 5 0 4 8 2 := Z 2 0 0 (V (U p4109)) (V (U p285))
lemma p4111 : Aug 3 5 6 1 14 4 3 := Z 3 0 1 (V (U p4110)) (V (U p1251))
lemma p4112 : Aug 5 6 7 3 4 10 12 := Z 12 1 2 (V (U p4111)) (V (U p791))
lemma p4113 : Aug 3 3 3 1 0 3 4 := Z 4 1 0 (V (U p15)) (V (U p852))
lemma p4114 : Aug 3 3 6 1 7 8 0 := Z 0 0 1 (V (U p180)) (U (V (U p4113)))
lemma p4115 : Aug 3 6 6 1 16 1 7 := Z 7 0 1 (V p1969) (V (U p4114))
lemma p4116 : Aug 3 3 4 0 2 5 4 := Z 4 0 0 (V (U p3771)) p285
lemma p4117 : Aug 3 4 6 1 8 8 1 := Z 1 0 1 (V (U p4116)) (V (U p181))
lemma p4118 : Aug 3 4 6 2 7 6 1 := Z 1 1 1 (V p1453) (V (U p568))
lemma p4119 : Aug 4 6 6 3 14 2 6 := Z 6 1 2 (V (U p4117)) (V (U p4118))
lemma p4120 : Aug 6 6 7 4 3 13 13 := Z 13 1 3 (V (U p4115)) (V (U p4119))
lemma p4121 : Aug 6 7 11 7 23 25 0 := Z 0 3 4 (V (U p4112)) (V (U p4120))
lemma p4122 : Aug 4 5 6 2 14 4 3 := Z 3 1 1 (V (U p1071)) (V (U p1071))
lemma p4123 : Aug 5 6 7 4 4 7 12 := Z 12 2 2 (V (U p1153)) (V (U p4122))
lemma p4124 : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U p29)) p173
lemma p4125 : Aug 4 6 6 1 13 2 11 := Z 11 0 1 (V (U p2681)) (V (U p3756))
lemma p4126 : Aug 6 6 7 4 4 15 10 := Z 10 3 1 (V (U p1804)) (V (U p4125))
lemma p4127 : Aug 6 7 11 8 22 22 0 := Z 0 4 4 (V (U p4123)) (V (U p4126))
lemma p4128 : Aug 7 11 12 15 47 0 15 := Z 15 7 8 (V (U p4121)) (V (U p4127))
lemma p4129 : Aug 11 12 13 27 0 29 35 := Z 35 12 15 (V (U p4107)) (V (U p4128))
lemma p4130 : Aug 3 5 6 0 15 3 5 := Z 5 0 0 (V (U p1898)) (V p722)
lemma p4131 : Aug 5 6 6 3 3 8 12 := Z 12 0 3 (V (U p4130)) (V (U p1179))
lemma p4132 : Aug 6 6 11 6 18 27 0 := Z 0 3 3 (V (U p4131)) (V (U p3759))
lemma p4133 : Aug 3 5 6 1 7 3 7 := Z 7 0 1 (V p454) (V p412)
lemma p4134 : Aug 5 6 7 5 5 14 3 := Z 3 1 4 (V (U p4133)) (V (U p1142))
lemma p4135 : Aug 4 6 6 2 14 3 7 := Z 7 1 1 (V (U p649)) (V (U p2691))
lemma p4136 : Aug 6 6 7 5 5 10 11 := Z 11 3 2 (V (U p3832)) (V (U p4135))
lemma p4137 : Aug 6 7 11 10 24 14 0 := Z 0 5 5 (V (U p4134)) (V (U p4136))
lemma p4138 : Aug 6 11 13 16 51 0 8 := Z 8 6 10 (V (U p4132)) (V p4137)
lemma p4139 : Aug 3 5 6 0 13 2 7 := Z 7 0 0 (V (U p751)) p916
lemma p4140 : Aug 4 5 6 3 10 1 6 := Z 6 2 1 (V (U p712)) (V p693)
lemma p4141 : Aug 5 6 7 3 3 13 10 := Z 10 0 3 (V (U p4139)) (V (U p4140))
lemma p4142 : Aug 3 4 6 0 8 12 0 := Z 0 0 0 (V (U p857)) (V (U p857))
lemma p4143 : Aug 4 6 6 3 15 2 5 := Z 5 0 3 (V (U p4142)) (V (U p488))
lemma p4144 : Aug 6 6 7 3 3 13 15 := Z 15 0 3 (V (U p2827)) (V (U p4143))
lemma p4145 : Aug 6 7 11 6 26 25 0 := Z 0 3 3 (V (U p4141)) (V (U p4144))
lemma p4146 : Aug 3 5 5 0 15 2 4 := X 15 0 0 p1729 p3670
lemma p4147 : Aug 3 5 7 0 19 4 4 := Z 4 0 0 (V (U p302)) p4146
lemma p4148 : Aug 4 5 7 0 19 3 7 := Z 7 0 0 (V (U p901)) p1234
lemma p4149 : Aug 5 7 7 0 7 11 19 := Z 19 0 0 (V (U p4147)) (V (U p4148))
lemma p4150 : Aug 3 6 7 0 21 0 9 := Z 9 0 0 (V p3806) (V p2681)
lemma p4151 : Aug 4 4 6 4 4 8 0 := Z 0 2 2 (V (U p704)) (V (U p704))
lemma p4152 : Aug 4 6 7 7 14 0 1 := Z 1 3 4 (V (U p3263)) (V (U p4151))
lemma p4153 : Aug 6 7 7 7 0 10 14 := Z 14 0 7 (V (U p4150)) (V (U p4152))
lemma p4154 : Aug 7 7 11 7 25 29 0 := Z 0 0 7 (V (U p4149)) (U (V (U p4153)))
lemma p4155 : Aug 7 11 13 13 54 0 19 := Z 19 6 7 (V (U p4145)) (V (U p4154))
lemma p4156 : Aug 11 13 13 29 0 27 38 := Z 38 16 13 (V (U p4138)) (V (U p4155))
lemma p4157 : Aug 11 13 25 56 0 73 0 := Z 0 27 29 (V p4129) (V p4156)
lemma p4158 : Aug 2 4 6 0 9 6 1 := Z 1 0 0 (V (U p781)) (V p176)
lemma p4159 : Aug 4 6 6 1 19 1 8 := Z 8 0 1 (V (U p4158)) (V (U p2617))
lemma p4160 : Aug 6 6 8 2 2 16 18 := Z 18 1 1 (V (U p4159)) (V (U p4159))
lemma p4161 : Aug 6 8 11 4 30 32 0 := Z 0 2 2 (V (U p1192)) (V (U p4160))
lemma p4162 : Aug 4 5 6 3 8 5 4 := Z 4 1 2 (V (U p889)) (V (U p570))
lemma p4163 : Aug 5 6 8 5 7 12 6 := Z 6 2 3 (V (U p1139)) (V (U p4162))
lemma p4164 : Aug 4 6 6 5 11 2 3 := Z 3 2 3 (V (U p1917)) (V (U p488))
lemma p4165 : Aug 6 6 8 7 5 10 9 := Z 9 2 5 (V (U p4135)) (V (U p4164))
lemma p4166 : Aug 6 8 11 12 22 15 0 := Z 0 5 7 (V (U p4163)) (V (U p4165))
lemma p4167 : Aug 8 11 12 16 47 0 18 := Z 18 4 12 (V (U p4161)) (V (U p4166))
lemma p4168 : Aug 5 5 6 4 2 12 4 := Z 4 2 2 (V (U p413)) (V (U p413))
lemma p4169 : Aug 5 6 9 5 3 11 11 := Z 11 1 4 (V (U p1191)) (V p4168)
lemma p4170 : Aug 3 5 6 1 12 6 2 := Z 2 0 1 (V (U p333)) (V (U p1086))
lemma p4171 : Aug 5 6 6 1 15 3 12 := Z 12 0 1 (V (U p2983)) (V (U p4170))
lemma p4172 : Aug 6 6 9 3 5 20 13 := Z 13 2 1 (V (U p3846)) (V (U p4171))
lemma p4173 : Aug 6 9 11 8 31 24 0 := Z 0 5 3 (V (U p4169)) (V (U p4172))
lemma p4174 : Aug 5 5 6 2 5 11 7 := Z 7 1 1 (V (U p2858)) (V (U p1087))
lemma p4175 : Aug 5 6 9 3 6 16 10 := Z 10 1 2 (V (U p817)) (V p4174)
lemma p4176 : Aug 4 4 6 2 7 11 0 := Z 0 1 1 (V (U p1203)) (V (U p346))
lemma p4177 : Aug 4 6 6 3 15 1 6 := Z 6 1 2 (V (U p649)) (V (U p4176))
lemma p4178 : Aug 5 6 6 3 15 2 8 := Z 8 0 3 (V (U p2152)) (V (U p2784))
lemma p4179 : Aug 6 6 9 6 3 14 12 := Z 12 3 3 (V (U p4177)) (V (U p4178))
lemma p4180 : Aug 6 9 11 9 30 22 0 := Z 0 3 6 (V (U p4175)) (V (U p4179))
lemma p4181 : Aug 9 11 12 17 46 0 22 := Z 22 8 9 (V (U p4173)) (V (U p4180))
lemma p4182 : Aug 11 12 17 33 0 40 30 := Z 30 16 17 (V (U p4167)) (V (U p4181))
lemma p4183 : Aug 5 6 8 5 5 11 8 := Z 8 2 3 (V (U p1107)) (V (U p4140))
lemma p4184 : Aug 4 6 6 1 13 3 10 := Z 10 0 1 (V (U p2662)) (V p2691)
lemma p4185 : Aug 4 6 6 4 10 2 6 := Z 6 2 2 (V (U p1803)) (V (U p1803))
lemma p4186 : Aug 6 6 8 5 5 16 9 := Z 9 1 4 (V (U p4184)) (V (U p4185))
lemma p4187 : Aug 6 8 11 10 27 17 0 := Z 0 5 5 (V (U p4183)) (V (U p4186))
lemma p4188 : Aug 4 5 7 2 19 3 3 := Z 3 0 2 (V (U p804)) p3346
lemma p4189 : Aug 5 7 8 2 3 11 19 := Z 19 0 2 (V (U p2679)) (V (U p4188))
lemma p4190 : Aug 4 4 6 0 9 12 2 := Z 2 0 0 (V (U p692)) (V (U p1421))
lemma p4191 : Aug 4 6 7 0 18 2 12 := Z 12 0 0 (V (U p2681)) (V p4190)
lemma p4192 : Aug 4 6 7 3 15 0 9 := Z 9 1 2 (V (U p1970)) (V p3869)
lemma p4193 : Aug 6 7 8 3 2 21 15 := Z 15 0 3 (V (U p4191)) (V (U p4192))
lemma p4194 : Aug 7 8 11 5 32 34 0 := Z 0 2 3 (V (U p4189)) (V (U p4193))
lemma p4195 : Aug 8 11 13 15 51 0 22 := Z 22 10 5 (V (U p4187)) (V (U p4194))
lemma p4196 : Aug 4 5 6 3 11 5 2 := Z 2 1 2 (V (U p1071)) (V (U p174))
lemma p4197 : Aug 5 6 9 6 6 10 8 := Z 8 3 3 (V (U p4196)) (V p2867)
lemma p4198 : Aug 3 3 5 1 3 4 3 := Z 3 1 0 (V (U p29)) p285
lemma p4199 : Aug 3 5 6 4 7 3 1 := Z 1 1 3 (V p4198) (V (U p86))
lemma p4200 : Aug 5 6 6 4 12 3 7 := Z 7 0 4 (V (U p2152)) (V (U p4199))
lemma p4201 : Aug 6 6 9 6 6 14 10 := Z 10 2 4 (V (U p4135)) (V (U p4200))
lemma p4202 : Aug 6 9 11 12 24 18 0 := Z 0 6 6 (V (U p4197)) (V (U p4201))
lemma p4203 : Aug 4 4 5 2 3 9 2 := Z 2 0 2 (V (U p1078)) (V (U p674))
lemma p4204 : Aug 4 5 7 3 16 4 2 := Z 2 1 2 (V (U p1071)) (V (U p4203))
lemma p4205 : Aug 5 7 9 6 7 7 13 := Z 13 3 3 (V (U p4204)) (V p3857)
lemma p4206 : Aug 4 4 6 2 7 8 2 := Z 2 0 2 (V (U p783)) (V (U p674))
lemma p4207 : Aug 4 6 7 3 14 3 7 := Z 7 1 2 (V (U p3845)) (V p4206)
lemma p4208 : Aug 5 6 7 4 13 3 9 := Z 9 0 4 (V (U p2983)) (V (U p1315))
lemma p4209 : Aug 6 7 9 7 6 16 10 := Z 10 3 4 (V (U p4207)) (V (U p4208))
lemma p4210 : Aug 7 9 11 13 23 23 0 := Z 0 6 7 (V (U p4205)) (V (U p4209))
lemma p4211 : Aug 9 11 13 25 41 0 11 := Z 11 12 13 (V (U p4202)) (V (U p4210))
lemma p4212 : Aug 11 13 17 40 0 33 26 := Z 26 15 25 (V (U p4195)) (V (U p4211))
lemma p4213 : Aug 11 17 25 73 0 56 0 := Z 0 33 40 (V p4182) (V p4212)
lemma p4214 : Aug 11 25 30 129 0 0 0 := Z 0 56 73 (V p4157) (V p4213)
lemma p4215 : Aug 1 9 11 0 47 6 0 := matrix_leaf (by decide)
lemma p4216 : Aug 2 8 8 3 4 4 5 := Z 5 0 3 (V (U p1927)) (V p1751)
lemma p4217 : Aug 2 8 9 3 4 5 5 := Z 5 0 3 (V (U p1927)) p4216
lemma p4218 : Aug 2 9 9 3 9 5 5 := Z 5 0 3 (V (U p1357)) (V p4217)
lemma p4219 : Aug 2 8 9 3 30 3 1 := Z 1 0 3 (V (U p1514)) (V p3382)
lemma p4220 : Aug 2 9 9 3 36 1 3 := Z 3 0 3 (V (U p1489)) (V p4219)
lemma p4221 : Aug 2 7 9 1 25 6 2 := Z 2 0 1 (V (U p2168)) (V p2183)
lemma p4222 : Aug 1 3 7 1 12 0 0 := matrix_leaf (by decide)
lemma p4223 : Aug 3 5 6 2 1 9 3 := Z 3 0 2 (V (U p444)) (V p323)
lemma p4224 : Aug 3 6 6 3 1 3 8 := Z 8 1 2 (V (U p3310)) (V p4223)
lemma p4225 : Aug 3 6 7 3 1 10 3 := Z 3 0 3 (V (U p1557)) (V p4224)
lemma p4226 : Aug 3 7 7 4 1 3 9 := Z 9 1 3 (V (U p4222)) (V p4225)
lemma p4227 : Aug 2 5 6 0 17 4 1 := Z 1 0 0 (V (U p1896)) (V p2770)
lemma p4228 : Aug 2 6 6 0 21 1 4 := Z 4 0 0 (V (U p230)) (V p4227)
lemma p4229 : Aug 2 6 7 0 25 1 4 := Z 4 0 0 (V (U p230)) p4228
lemma p4230 : Aug 3 5 6 0 9 9 3 := Z 3 0 0 (V (U p336)) (V p986)
lemma p4231 : Aug 4 4 4 0 1 3 12 := Z 12 0 0 (V (U p1307)) (V (U p1309))
lemma p4232 : Aug 4 5 6 1 8 15 0 := Z 0 1 0 (V (U p299)) (V (U p1310))
lemma p4233 : Aug 5 6 7 1 24 3 8 := Z 8 0 1 (V (U p4230)) (V (U p4232))
lemma p4234 : Aug 6 7 7 1 4 12 24 := Z 24 0 1 (V (U p4229)) (V (U p4233))
lemma p4235 : Aug 7 7 9 5 21 27 0 := Z 0 4 1 (U (V (U p4226))) (V (U p4234))
lemma p4236 : Aug 7 9 9 6 33 2 20 := Z 20 1 5 (V (U p4221)) (V (U p4235))
lemma p4237 : Aug 9 9 9 9 3 23 30 := Z 30 3 6 (V (U p4220)) (V (U p4236))
lemma p4238 : Aug 9 9 11 12 28 35 0 := Z 0 3 9 (V (U p4218)) (V (U p4237))
lemma p4239 : Aug 2 8 9 2 9 7 4 := Z 4 0 2 (V p1926) (V p2286)
lemma p4240 : Aug 2 9 9 2 9 5 7 := Z 7 0 2 (V (U p2302)) (V p4239)
lemma p4241 : Aug 2 8 9 2 31 6 0 := Z 0 0 2 (V (U p2278)) (V p2338)
lemma p4242 : Aug 2 9 9 2 36 0 6 := Z 6 0 2 (V (U p1357)) (V p4241)
lemma p4243 : Aug 7 9 9 7 31 2 19 := Z 19 2 5 (V (U p2315)) (V (U p4235))
lemma p4244 : Aug 9 9 9 9 2 25 29 := Z 29 2 7 (V (U p4242)) (V (U p4243))
lemma p4245 : Aug 9 9 11 11 30 36 0 := Z 0 2 9 (V (U p4240)) (V (U p4244))
lemma p4246 : Aug 9 11 18 23 58 0 24 := Z 24 11 12 (V p4245) (V p4238)
lemma p4247 : Aug 9 11 27 35 86 0 12 := Z 12 12 23 (V p4238) p4246
lemma p4248 : Aug 9 11 36 47 114 0 0 := Z 0 12 35 (V p4238) p4247
lemma p4249 : Aug 9 11 37 47 120 0 0 := Z 0 0 47 (V (U p4215)) p4248
lemma p4250 : Aug 11 11 20 42 0 60 4 := Z 4 3 39 (V (U p3124)) p3458
lemma p4251 : Aug 11 11 23 45 0 75 1 := Z 1 3 42 (V (U p3124)) p4250
lemma p4252 : Aug 1 11 11 0 66 0 5 := matrix_leaf (by decide)
lemma p4253 : Aug 1 8 10 0 8 9 0 := matrix_leaf (by decide)
lemma p4254 : Aug 1 8 10 0 48 4 0 := matrix_leaf (by decide)
lemma p4255 : Aug 1 8 9 0 8 8 0 := matrix_leaf (by decide)
lemma p4256 : Aug 1 8 9 0 48 3 0 := matrix_leaf (by decide)
lemma p4257 : Aug 1 8 8 0 8 0 7 := matrix_leaf (by decide)
lemma p4258 : Aug 2 4 6 1 15 2 0 := Z 0 1 0 (V (U p955)) p1308
lemma p4259 : Aug 2 6 6 1 24 0 2 := Z 2 0 1 (V (U p1344)) (V p4258)
lemma p4260 : Aug 2 6 8 1 29 4 0 := Z 0 0 1 (V (U p2888)) (V p4259)
lemma p4261 : Aug 2 8 8 1 40 0 4 := Z 4 0 1 (V (U p1342)) (V p4260)
lemma p4262 : Aug 1 6 8 0 12 6 0 := matrix_leaf (by decide)
lemma p4263 : Aug 1 6 6 0 6 0 5 := matrix_leaf (by decide)
lemma p4264 : Aug 6 6 7 3 4 26 3 := Z 3 0 3 (V (U p4263)) (V (U p2363))
lemma p4265 : Aug 6 7 8 7 28 5 0 := Z 0 4 3 (V (U p1571)) (V (U p4264))
lemma p4266 : Aug 6 8 8 7 34 0 5 := Z 5 0 7 (V (U p4262)) (V p4265)
lemma p4267 : Aug 8 8 8 8 0 9 33 := Z 33 1 7 (V (U p4261)) (V (U p4266))
lemma p4268 : Aug 8 8 9 8 9 40 0 := Z 0 0 8 (V (U p4257)) (V (U p4267))
lemma p4269 : Aug 8 9 9 8 12 0 40 := Z 40 0 8 (V (U p4256)) (V p4268)
lemma p4270 : Aug 8 9 10 8 20 40 0 := Z 0 0 8 (V (U p4255)) (V p4269)
lemma p4271 : Aug 8 10 10 8 24 0 40 := Z 40 0 8 (V (U p4254)) (V p4270)
lemma p4272 : Aug 8 10 11 8 33 40 0 := Z 0 0 8 (V (U p4253)) (V p4271)
lemma p4273 : Aug 10 11 11 11 55 0 30 := Z 30 3 8 (V (U p3123)) (V (U p4272))
lemma p4274 : Aug 11 11 11 11 0 35 55 := Z 55 0 11 (V (U p4252)) (V (U p4273))
lemma p4275 : Aug 11 11 12 11 0 40 55 := Z 55 0 11 (V (U p4252)) p4274
lemma p4276 : Aug 11 12 13 17 0 58 34 := Z 34 6 11 (V (U p1822)) (V p4275)
lemma p4277 : Aug 11 12 15 23 0 61 28 := Z 28 6 17 (V (U p1822)) p4276
lemma p4278 : Aug 11 12 17 29 0 64 22 := Z 22 6 23 (V (U p1822)) p4277
lemma p4279 : Aug 11 12 19 35 0 67 16 := Z 16 6 29 (V (U p1822)) p4278
lemma p4280 : Aug 11 12 21 41 0 70 10 := Z 10 6 35 (V (U p1822)) p4279
lemma p4281 : Aug 11 12 23 47 0 73 4 := Z 4 6 41 (V (U p1822)) p4280
lemma p4282 : Aug 11 23 23 92 0 5 28 := Z 28 45 47 (V p4251) (V p4281)
lemma p4283 : Aug 11 23 25 96 0 11 24 := Z 24 4 92 (V (U p3110)) p4282
lemma p4284 : Aug 11 23 27 100 0 17 20 := Z 20 4 96 (V (U p3110)) p4283
lemma p4285 : Aug 11 23 29 104 0 23 16 := Z 16 4 100 (V (U p3110)) p4284
lemma p4286 : Aug 11 23 31 108 0 29 12 := Z 12 4 104 (V (U p3110)) p4285
lemma p4287 : Aug 11 23 33 112 0 35 8 := Z 8 4 108 (V (U p3110)) p4286
lemma p4288 : Aug 11 23 35 116 0 41 4 := Z 4 4 112 (V (U p3110)) p4287
lemma p4289 : Aug 11 23 37 120 0 47 0 := Z 0 4 116 (V (U p3110)) p4288
lemma p4290 : Aug 11 32 37 167 0 0 0 := Y 0 47 120 (U p4249) p4289
lemma p4291 : Aug 6 6 6 0 0 18 18 := Z 18 0 0 (V (U p3955)) (V (U p3955))
lemma p4292 : Aug 6 6 11 0 33 33 0 := Z 0 0 0 (V (U p848)) (V (U p4291))
lemma p4293 : Aug 6 11 11 1 58 0 32 := Z 32 1 0 (V (U p2987)) (V p4292)
lemma p4294 : Aug 5 6 6 2 12 2 13 := Z 13 1 1 (V (U p2843)) (V (U p2843))
lemma p4295 : Aug 5 6 11 4 20 25 0 := Z 0 2 2 (V (U p1900)) (V p4294)
lemma p4296 : Aug 3 5 6 2 11 3 3 := Z 3 1 1 (V p4198) (V (U p840))
lemma p4297 : Aug 5 6 6 5 3 7 8 := Z 8 2 3 (V (U p4296)) (V (U p3893))
lemma p4298 : Aug 4 6 6 1 16 3 8 := Z 8 0 1 (V (U p4158)) (V (U p2691))
lemma p4299 : Aug 6 6 6 3 5 9 14 := Z 14 2 1 (U (V (U p3776))) (V (U p4298))
lemma p4300 : Aug 6 6 11 8 16 22 0 := Z 0 5 3 (V (U p4297)) (V (U p4299))
lemma p4301 : Aug 6 11 11 12 47 0 12 := Z 12 4 8 (V (U p4295)) (V (U p4300))
lemma p4302 : Aug 11 11 12 13 0 44 46 := Z 46 1 12 (V (U p4293)) (V (U p4301))
lemma p4303 : Aug 3 5 6 2 13 3 2 := Z 2 0 2 (V (U p286)) (V (U p1700))
lemma p4304 : Aug 5 6 6 3 9 3 12 := Z 12 1 2 (V (U p2843)) (V (U p4303))
lemma p4305 : Aug 5 6 11 6 18 20 0 := Z 0 3 3 (V (U p1082)) (V p4304)
lemma p4306 : Aug 6 11 11 14 42 0 10 := Z 10 6 8 (V (U p4305)) (V (U p4300))
lemma p4307 : Aug 11 11 12 17 0 40 39 := Z 39 3 14 (V (U p3809)) (V (U p4306))
lemma p4308 : Aug 11 12 22 30 0 85 27 := Z 27 13 17 (V p4302) (V p4307)
lemma p4309 : Aug 5 5 6 0 3 9 15 := Z 15 0 0 (V (U p2126)) (V (U p4146))
lemma p4310 : Aug 5 6 11 3 24 25 0 := Z 0 0 3 (V (U p4309)) (V p3803)
lemma p4311 : Aug 2 5 6 0 16 2 3 := Z 3 0 0 (V p710) (V p710)
lemma p4312 : Aug 5 6 6 1 3 10 15 := Z 15 0 1 (V (U p4311)) (V (U p1191))
lemma p4313 : Aug 2 6 6 2 15 0 3 := Z 3 1 1 (V p435) (V p2067)
lemma p4314 : Aug 6 6 6 3 1 13 14 := Z 14 2 1 (V (U p4313)) (V (U p3777))
lemma p4315 : Aug 6 6 11 4 23 29 0 := Z 0 1 3 (V (U p4312)) (V (U p4314))
lemma p4316 : Aug 6 11 11 7 54 0 20 := Z 20 3 4 (V (U p4310)) (V (U p4315))
lemma p4317 : Aug 4 5 5 0 15 0 8 := Z 8 0 0 (V (U p892)) (V (U p858))
lemma p4318 : Aug 5 5 7 0 0 14 15 := Z 15 0 0 (V (U p293)) (V (U p4317))
lemma p4319 : Aug 5 6 7 0 21 0 15 := Z 15 0 0 (V (U p2702)) (V (U p2814))
lemma p4320 : Aug 5 7 11 0 35 30 0 := Z 0 0 0 (V (U p4318)) (V p4319)
lemma p4321 : Aug 6 6 7 2 2 17 15 := Z 15 1 1 (V (U p4115)) (V (U p3777))
lemma p4322 : Aug 6 7 11 4 31 27 0 := Z 0 2 2 (V (U p904)) (V (U p4321))
lemma p4323 : Aug 7 11 11 4 57 0 31 := Z 31 0 4 (V (U p4320)) (V (U p4322))
lemma p4324 : Aug 11 11 13 11 0 51 50 := Z 50 7 4 (V (U p4316)) (V (U p4323))
lemma p4325 : Aug 5 6 11 4 26 20 0 := Z 0 2 2 (V (U p1166)) (V p4294)
lemma p4326 : Aug 5 6 6 1 3 12 13 := Z 13 1 0 (V (U p766)) (V (U p2866))
lemma p4327 : Aug 6 6 11 4 26 26 0 := Z 0 1 3 (V (U p4326)) (U (V (U p4314)))
lemma p4328 : Aug 6 11 11 8 46 0 22 := Z 22 4 4 (V (U p4325)) (V p4327)
lemma p4329 : Aug 2 5 7 0 22 1 3 := Z 3 0 0 (V p710) (V p989)
lemma p4330 : Aug 3 4 7 2 14 1 2 := Z 2 1 1 (V (U p327)) p379
lemma p4331 : Aug 3 5 7 2 20 1 2 := Y 1 0 2 (U p662) p4330
lemma p4332 : Aug 5 5 7 2 2 20 5 := Y 20 0 2 (U p4329) (U p4331)
lemma p4333 : Aug 1 5 6 0 20 2 0 := matrix_leaf (by decide)
lemma p4334 : Aug 2 5 6 1 19 1 1 := Z 1 0 1 (V p3226) (V p411)
lemma p4335 : Aug 3 5 6 1 19 3 1 := X 19 0 1 p4333 p4334
lemma p4336 : Aug 3 4 6 1 5 10 1 := Z 1 0 1 (V p823) (V (U p181))
lemma p4337 : Aug 4 5 6 1 19 5 1 := Y 5 0 1 (U p1345) (U p4336)
lemma p4338 : Aug 5 6 7 2 8 2 18 := Z 18 1 1 (V (U p4335)) (V (U p4337))
lemma p4339 : Aug 5 7 11 4 28 23 0 := Z 0 2 2 (V (U p4332)) (V p4338)
lemma p4340 : Aug 5 6 7 4 5 12 7 := Z 7 2 2 (V (U p1783)) (V (U p1139))
lemma p4341 : Aug 6 6 7 5 4 11 11 := Z 11 3 2 (V (U p3832)) (V (U p3846))
lemma p4342 : Aug 6 7 11 9 23 18 0 := Z 0 4 5 (V (U p4340)) (V (U p4341))
lemma p4343 : Aug 7 11 11 13 41 0 19 := Z 19 4 9 (V (U p4339)) (V (U p4342))
lemma p4344 : Aug 11 11 13 21 0 41 33 := Z 33 8 13 (V (U p4328)) (V (U p4343))
lemma p4345 : Aug 11 13 22 32 0 83 30 := Z 30 11 21 (V p4324) (V p4344)
lemma p4346 : Aug 11 22 25 62 0 57 53 := Z 53 30 32 (V p4308) (V p4345)
lemma p4347 : Aug 5 6 11 2 28 25 0 := Z 0 2 0 (V (U p2809)) (V p3793)
lemma p4348 : Aug 6 11 11 4 56 0 26 := Z 26 2 2 (V (U p4347)) (V (U p3808))
lemma p4349 : Aug 11 11 12 8 0 52 52 := Z 52 4 4 (V (U p4348)) (V (U p4348))
lemma p4350 : Aug 6 11 12 6 57 0 24 := Z 24 2 4 (V (U p3808)) (V p4327)
lemma p4351 : Aug 11 12 12 12 0 48 51 := Z 51 6 6 (V (U p4350)) (V (U p4350))
lemma p4352 : Aug 11 12 23 20 0 103 40 := Z 40 8 12 (V p4349) (V p4351)
lemma p4353 : Aug 5 5 7 4 4 12 5 := Z 5 1 3 (V (U p2858)) (V (U p713))
lemma p4354 : Aug 5 6 7 4 9 4 11 := Z 11 2 2 (V (U p4303)) (V (U p1264))
lemma p4355 : Aug 5 7 11 8 21 16 0 := Z 0 4 4 (V (U p4353)) (V p4354)
lemma p4356 : Aug 3 3 6 0 6 12 0 := Z 0 0 0 (V (U p291)) (V (U p291))
lemma p4357 : Aug 3 6 6 0 22 1 6 := Z 6 0 0 (V (U p3516)) (V (U p4356))
lemma p4358 : Aug 4 4 6 1 6 15 0 := Z 0 1 0 (V (U p956)) (V (U p4231))
lemma p4359 : Aug 4 6 6 2 20 1 5 := Z 5 1 1 (V (U p2056)) (V (U p4358))
lemma p4360 : Aug 6 6 7 2 2 11 20 := Z 20 0 2 (V (U p4357)) (V (U p4359))
lemma p4361 : Aug 6 7 11 4 25 32 0 := Z 0 2 2 (V (U p904)) (V (U p4360))
lemma p4362 : Aug 7 11 11 12 48 0 17 := Z 17 8 4 (V (U p4355)) (V (U p4361))
lemma p4363 : Aug 11 11 13 16 0 43 44 := Z 44 4 12 (V (U p4348)) (V (U p4362))
lemma p4364 : Aug 3 5 6 0 13 3 6 := Z 6 0 0 (V p286) (V (U p292))
lemma p4365 : Aug 5 6 6 3 3 10 10 := Z 10 0 3 (V (U p4364)) (V (U p3893))
lemma p4366 : Aug 6 6 11 6 21 24 0 := Z 0 3 3 (V (U p4365)) (V (U p4105))
lemma p4367 : Aug 6 11 12 10 53 0 17 := Z 17 4 6 (V (U p4315)) (V (U p4366))
lemma p4368 : Aug 4 5 6 2 16 0 5 := Z 5 1 1 (V (U p1106)) (V (U p1106))
lemma p4369 : Aug 5 6 7 2 0 11 16 := Z 16 0 2 (V (U p1417)) (V (U p4368))
lemma p4370 : Aug 6 6 7 0 2 19 18 := Z 18 0 0 (V (U p2827)) (V (U p2664))
lemma p4371 : Aug 6 7 11 2 30 34 0 := Z 0 2 0 (V (U p4369)) (V (U p4370))
lemma p4372 : Aug 7 11 12 11 52 0 21 := Z 21 2 9 (V (U p4371)) (V (U p4342))
lemma p4373 : Aug 11 12 13 21 0 38 42 := Z 42 10 11 (V (U p4367)) (V (U p4372))
lemma p4374 : Aug 11 13 23 37 0 86 22 := Z 22 16 21 (V p4363) (V p4373)
lemma p4375 : Aug 11 23 25 57 0 62 66 := Z 66 20 37 (V p4352) (V p4374)
lemma p4376 : Aug 11 25 45 119 0 119 0 := Z 0 62 57 (V p4346) (V p4375)
lemma p4377 : Aug 11 45 50 238 0 0 0 := Z 0 119 119 (V p4376) (V p4376)
lemma p4378 : Aug 2 11 61 10 311 0 0 := Z 0 0 10 (V (U p2086)) p3919
lemma p4379 : Aug 2 11 62 10 317 0 0 := Z 0 0 10 (V (U p2086)) p4378
lemma p4380 : Aug 2 11 63 10 323 0 0 := Z 0 0 10 (V (U p2086)) p4379
lemma p4381 : Aug 2 11 64 10 329 0 0 := Z 0 0 10 (V (U p2086)) p4380
lemma p4382 : Aug 2 11 65 10 335 0 0 := Z 0 0 10 (V (U p2086)) p4381
lemma p4383 : Aug 2 11 66 10 341 0 0 := Z 0 0 10 (V (U p2086)) p4382
lemma p4384 : Aug 2 11 67 10 347 0 0 := Z 0 0 10 (V (U p2086)) p4383
lemma p4385 : Aug 2 11 68 10 353 0 0 := Z 0 0 10 (V (U p2086)) p4384
lemma p4386 : Aug 2 11 69 10 359 0 0 := Z 0 0 10 (V (U p2086)) p4385
lemma p4387 : Aug 2 11 70 10 365 0 0 := Z 0 0 10 (V (U p2086)) p4386
lemma p4388 : Aug 1 11 69 0 345 0 6 := matrix_leaf (by decide)
lemma p4389 : Aug 1 11 67 0 335 0 6 := matrix_leaf (by decide)
lemma p4390 : Aug 1 11 65 0 325 0 6 := matrix_leaf (by decide)
lemma p4391 : Aug 1 11 63 0 315 0 6 := matrix_leaf (by decide)
lemma p4392 : Aug 1 11 61 0 305 0 6 := matrix_leaf (by decide)
lemma p4393 : Aug 11 59 61 295 0 26 0 := Z 0 0 295 (V (U p3920)) p3939
lemma p4394 : Aug 11 61 61 305 0 0 16 := Z 16 10 295 (V (U p4378)) (V p4393)
lemma p4395 : Aug 11 61 62 305 0 22 0 := Z 0 0 305 (V (U p4392)) (V p4394)
lemma p4396 : Aug 11 61 63 305 0 28 0 := Z 0 0 305 (V (U p4392)) p4395
lemma p4397 : Aug 11 63 63 315 0 0 18 := Z 18 10 305 (V (U p4380)) (V p4396)
lemma p4398 : Aug 11 63 64 315 0 24 0 := Z 0 0 315 (V (U p4391)) (V p4397)
lemma p4399 : Aug 11 63 65 315 0 30 0 := Z 0 0 315 (V (U p4391)) p4398
lemma p4400 : Aug 11 65 65 325 0 0 20 := Z 20 10 315 (V (U p4382)) (V p4399)
lemma p4401 : Aug 11 65 66 325 0 26 0 := Z 0 0 325 (V (U p4390)) (V p4400)
lemma p4402 : Aug 11 65 67 325 0 32 0 := Z 0 0 325 (V (U p4390)) p4401
lemma p4403 : Aug 11 67 67 335 0 0 22 := Z 22 10 325 (V (U p4384)) (V p4402)
lemma p4404 : Aug 11 67 68 335 0 28 0 := Z 0 0 335 (V (U p4389)) (V p4403)
lemma p4405 : Aug 11 67 69 335 0 34 0 := Z 0 0 335 (V (U p4389)) p4404
lemma p4406 : Aug 11 69 69 345 0 0 24 := Z 24 10 335 (V (U p4386)) (V p4405)
lemma p4407 : Aug 11 69 70 345 0 30 0 := Z 0 0 345 (V (U p4388)) (V p4406)
lemma p4408 : Aug 11 70 71 355 0 0 20 := Z 20 10 345 (V (U p4387)) (V p4407)
lemma p4409 : Aug 11 70 73 365 0 0 10 := Z 10 10 355 (V (U p4387)) p4408
lemma p4410 : Aug 11 70 75 375 0 0 0 := Z 0 10 365 (V (U p4387)) p4409
lemma p4411 : Aug 2 4 18 2 0 16 2 := Z 2 1 1 p3089 p3089
lemma p4412 : Aug 4 11 18 2 97 0 19 := Y 0 2 0 (U p4411) p2926
lemma p4413 : Aug 4 11 36 4 194 0 17 := Z 17 2 2 p4412 p4412
lemma p4414 : Aug 4 5 9 1 25 2 6 := Z 6 1 0 (V (U p1204)) p1234
lemma p4415 : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U p377)) (V (U p976))
lemma p4416 : Aug 4 5 6 1 9 13 1 := Z 1 0 1 (V (U p1765)) (V (U p4415))
lemma p4417 : Aug 4 6 9 2 17 1 12 := Z 12 1 1 (V p2617) (V p4416)
lemma p4418 : Aug 4 9 11 3 42 18 0 := Z 0 1 2 (V p4414) (V p4417)
lemma p4419 : Aug 4 5 10 1 22 1 9 := Z 9 0 1 (V p846) p817
lemma p4420 : Aug 4 6 10 1 29 1 10 := Z 10 1 0 (V (U p2687)) p2664
lemma p4421 : Aug 4 10 11 2 51 19 0 := Z 0 1 1 (V p4419) (V p4420)
lemma p4422 : Aug 4 11 19 5 93 0 16 := Z 16 3 2 (V p4418) (V p4421)
lemma p4423 : Aug 4 11 37 7 190 0 14 := Z 14 2 5 p4412 p4422
lemma p4424 : Aug 4 11 73 11 384 0 10 := Z 10 4 7 p4413 p4423
lemma p4425 : Aug 4 11 20 4 102 0 17 := Z 17 2 2 (V p4421) (V p4421)
lemma p4426 : Aug 4 11 38 6 199 0 15 := Z 15 2 4 p4412 p4425
lemma p4427 : Aug 4 11 74 10 393 0 11 := Z 11 4 6 p4413 p4426
lemma p4428 : Aug 4 11 147 21 777 0 0 := Z 0 11 10 p4424 p4427
lemma p4429 : Aug 8 11 147 42 756 0 0 := X 756 21 21 p4428 p4428
lemma p4430 : Aug 11 16 147 84 0 714 0 := Y 714 42 42 (U p4429) (U p4429)
lemma p4431 : Aug 11 12 147 63 0 735 0 := Y 735 21 42 (U p4428) (U p4429)
lemma p4432 : Aug 11 20 147 105 0 693 0 := Y 693 42 63 (U p4429) p4431
lemma p4433 : Aug 11 36 147 189 0 609 0 := Y 609 84 105 p4430 p4432
lemma p4434 : Aug 11 40 147 210 0 588 0 := Y 588 105 105 p4432 p4432
lemma p4435 : Aug 11 76 147 399 0 399 0 := Y 399 189 210 p4433 p4434
lemma p4436 : Aug 11 147 152 798 0 0 0 := Z 0 399 399 (V p4435) (V p4435)
lemma p4437 : Aug 4 5 5 4 8 1 3 := Z 3 2 2 (V (U p12)) (V (U p570))
lemma p4438 : Aug 3 5 5 0 12 2 6 := Z 6 0 0 (V (U p283)) (V p3769)
lemma p4439 : Aug 5 5 5 2 4 6 10 := Z 10 2 0 (U (V (U p744))) (V (U p4438))
lemma p4440 : Aug 5 5 9 6 7 7 6 := Z 6 4 2 (U (V (U p4437))) p4439
lemma p4441 : Aug 4 5 6 4 10 2 3 := Z 3 2 2 (V (U p570)) (V (U p570))
lemma p4442 : Aug 5 5 6 3 7 11 3 := Z 3 1 2 (V (U p1944)) (V (U p2184))
lemma p4443 : Aug 5 6 9 7 9 6 7 := Z 7 4 3 (V (U p4441)) (V p4442)
lemma p4444 : Aug 5 9 11 13 16 13 0 := Z 0 6 7 (V p4440) (V p4443)
lemma p4445 : Aug 3 4 6 2 5 6 2 := Z 2 1 1 (V p181) (V (U p580))
lemma p4446 : Aug 2 3 3 0 4 1 3 := Z 3 0 0 (V (U p25)) (V p91)
lemma p4447 : Aug 3 3 4 1 2 4 3 := Z 3 0 1 (V (U p4446)) (V (U p29))
lemma p4448 : Aug 3 4 6 2 5 8 1 := Z 1 1 1 (V p1453) (V (U p4447))
lemma p4449 : Aug 4 6 6 4 14 3 3 := Z 3 2 2 (V (U p4445)) (V (U p4448))
lemma p4450 : Aug 3 3 5 1 3 3 4 := Z 4 0 1 (V (U p1257)) (U p1258)
lemma p4451 : Aug 3 5 6 2 7 7 2 := Z 2 1 1 (V p4450) (V (U p4198))
lemma p4452 : Aug 3 3 5 2 3 3 3 := Z 3 1 1 (V (U p499)) p500
lemma p4453 : Aug 3 5 6 3 6 6 2 := Z 2 1 2 (V p4198) (V p4452)
lemma p4454 : Aug 5 6 6 5 13 4 4 := Z 4 2 3 (V (U p4451)) (V (U p4453))
lemma p4455 : Aug 6 6 9 9 7 7 9 := Z 9 4 5 (V (U p4449)) (V (U p4454))
lemma p4456 : Aug 6 9 11 16 13 16 0 := Z 0 7 9 (V (U p4443)) (V p4455)
lemma p4457 : Aug 9 11 11 29 29 0 0 := Z 0 13 16 (V (U p4444)) (V (U p4456))
lemma p4458 : Aug 11 11 18 58 0 0 0 := Z 0 29 29 (V (U p4457)) (V (U p4457))
lemma p4459 : Aug 4 5 6 3 12 3 3 := Z 3 1 2 (V (U p2214)) (V (U p826))
lemma p4460 : Aug 4 5 5 2 4 4 8 := Z 8 1 1 (V (U p557)) (V (U p328))
lemma p4461 : Aug 5 5 6 3 6 12 3 := Z 3 1 2 (V (U p1944)) (V (U p4460))
lemma p4462 : Aug 5 6 9 6 9 6 9 := Z 9 3 3 (V (U p4459)) (V p4461)
lemma p4463 : Aug 6 6 9 9 6 9 7 := Z 7 5 4 (U (V (U p4164))) (V (U p4200))
lemma p4464 : Aug 6 9 11 15 15 16 0 := Z 0 6 9 (V (U p4462)) (V (U p4463))
lemma p4465 : Aug 4 5 6 3 11 4 3 := Z 3 1 2 (V (U p2214)) (V (U p1454))
lemma p4466 : Aug 5 6 9 7 8 7 7 := Z 7 3 4 (V (U p4465)) (V p1144)
lemma p4467 : Aug 5 6 6 4 14 4 5 := Z 5 2 2 (V (U p4451)) (V (U p4451))
lemma p4468 : Aug 6 6 9 8 7 8 10 := Z 10 4 4 (V (U p4449)) (V (U p4467))
lemma p4469 : Aug 6 9 11 15 15 17 0 := Z 0 7 8 (V (U p4466)) (V (U p4468))
lemma p4470 : Aug 9 11 12 30 33 0 0 := Z 0 15 15 (V (U p4464)) (V (U p4469))
lemma p4471 : Aug 2 3 5 0 7 4 1 := Z 1 0 0 (V (U p83)) (V p1257)
lemma p4472 : Aug 3 5 5 1 7 3 6 := Z 6 0 1 (V (U p4471)) (V p1251)
lemma p4473 : Aug 5 5 6 3 5 11 5 := Z 5 1 2 (V (U p4472)) (V (U p1143))
lemma p4474 : Aug 5 6 10 7 9 9 7 := Z 7 3 4 (V p4473) (V p1144)
lemma p4475 : Aug 3 3 5 3 1 5 0 := Z 0 3 0 (V (U p64)) (V p180)
lemma p4476 : Aug 5 6 6 3 15 4 6 := Z 6 0 3 (V (U p4230)) (V (U p1474))
lemma p4477 : Aug 6 6 10 9 7 8 9 := Z 9 3 6 (V (U p4476)) (U (V (U p1480)))
lemma p4478 : Aug 6 10 11 16 17 16 0 := Z 0 7 9 (V (U p4474)) (V (U p4477))
lemma p4479 : Aug 2 3 5 2 5 0 1 := Z 1 1 1 (V p71) p10
lemma p4480 : Aug 3 5 5 4 4 1 3 := Z 3 2 2 (V (U p4479)) (V p669)
lemma p4481 : Aug 5 5 6 6 2 9 2 := Z 2 2 4 (V (U p413)) (V (U p4480))
lemma p4482 : Aug 5 6 10 9 8 5 6 := Z 6 3 6 (V p4461) (V p4481)
lemma p4483 : Aug 3 5 6 2 8 6 2 := Z 2 1 1 (V (U p4198)) (V (U p4198))
lemma p4484 : Aug 5 6 6 4 12 4 6 := Z 6 2 2 (V (U p4483)) (V (U p4483))
lemma p4485 : Aug 3 5 6 1 8 6 4 := Z 4 0 1 (V p3826) (V p4198)
lemma p4486 : Aug 5 6 6 4 12 5 5 := Z 5 1 3 (V (U p4485)) (V (U p1474))
lemma p4487 : Aug 6 6 10 8 9 11 8 := Z 8 4 4 (V (U p4484)) (V (U p4486))
lemma p4488 : Aug 6 10 11 17 16 14 0 := Z 0 9 8 (V (U p4482)) (V (U p4487))
lemma p4489 : Aug 10 11 12 33 30 0 0 := Z 0 16 17 (V (U p4478)) (V (U p4488))
lemma p4490 : Aug 11 12 19 63 0 0 0 := Z 0 30 33 (V (U p4470)) (V (U p4489))
lemma p4491 : Aug 2 3 4 0 3 4 2 := Z 2 0 0 (V p83) (V p407)
lemma p4492 : Aug 3 4 5 1 9 4 2 := Z 2 0 1 (V (U p4491)) (V (U p503))
lemma p4493 : Aug 4 5 5 2 6 3 8 := Z 8 1 1 (V (U p557)) (V (U p4492))
lemma p4494 : Aug 5 5 7 4 6 12 4 := Z 4 2 2 (V (U p1782)) (V (U p4493))
lemma p4495 : Aug 5 7 10 8 10 9 8 := Z 8 4 4 (V p4353) (V p4494)
lemma p4496 : Aug 5 6 7 4 16 4 6 := Z 6 2 2 (V (U p4483)) (V (U p1317))
lemma p4497 : Aug 3 5 6 3 6 5 2 := Z 2 1 2 (V p4198) (V p421)
lemma p4498 : Aug 4 5 6 3 6 9 2 := Z 2 1 2 (V (U p1762)) (V (U p174))
lemma p4499 : Aug 5 6 7 6 14 4 3 := Z 3 3 3 (V (U p4497)) (V (U p4498))
lemma p4500 : Aug 6 7 10 10 8 9 10 := Z 10 4 6 (V (U p4496)) (V (U p4499))
lemma p4501 : Aug 7 10 11 18 18 18 0 := Z 0 8 10 (V (U p4495)) (V (U p4500))
lemma p4502 : Aug 5 5 8 4 9 15 2 := Z 2 2 2 (V (U p4460)) (V (U p2184))
lemma p4503 : Aug 5 8 10 8 10 9 11 := Z 11 4 4 (V p2721) (V p4502)
lemma p4504 : Aug 5 6 8 4 20 4 6 := Z 6 2 2 (V (U p1317)) (V (U p1317))
lemma p4505 : Aug 5 6 8 6 18 4 3 := Z 3 3 3 (V (U p4498)) (V (U p4498))
lemma p4506 : Aug 6 8 10 10 8 9 14 := Z 14 4 6 (V (U p4504)) (V (U p4505))
lemma p4507 : Aug 8 10 11 18 18 25 0 := Z 0 8 10 (V (U p4503)) (V (U p4506))
lemma p4508 : Aug 10 11 15 36 43 0 0 := Z 0 18 18 (V (U p4501)) (V (U p4507))
lemma p4509 : Aug 3 3 6 0 6 8 2 := Z 2 0 0 (V (U p285)) (V (U p285))
lemma p4510 : Aug 3 6 6 0 18 3 6 := Z 6 0 0 (V (U p4509)) (V (U p3516))
lemma p4511 : Aug 6 6 6 3 5 8 15 := Z 15 0 3 (V (U p4510)) (V (U p1618))
lemma p4512 : Aug 6 6 11 8 15 23 0 := Z 0 5 3 (V (U p4297)) (V (U p4511))
lemma p4513 : Aug 5 6 6 4 6 5 10 := Z 10 1 3 (V (U p3827)) (V (U p1710))
lemma p4514 : Aug 4 4 6 3 4 8 2 := Z 2 1 2 (V (U p216)) (V p717)
lemma p4515 : Aug 4 6 6 4 13 3 3 := Z 3 1 3 (V (U p2056)) (V (U p4514))
lemma p4516 : Aug 6 6 6 6 4 5 11 := Z 11 2 4 (V (U p3776)) (V (U p4515))
lemma p4517 : Aug 6 6 11 10 10 21 0 := Z 0 4 6 (V (U p4513)) (V (U p4516))
lemma p4518 : Aug 6 11 12 18 25 0 13 := Z 13 8 10 (V p4512) (V p4517)
lemma p4519 : Aug 4 5 6 1 7 5 9 := Z 9 0 1 (V (U p722)) (V (U p328))
lemma p4520 : Aug 2 3 5 0 3 8 0 := Z 0 0 0 (V p740) (V p282)
lemma p4521 : Aug 5 5 6 2 4 6 12 := Z 12 1 1 (V (U p1397)) (V (U p1397))
lemma p4522 : Aug 5 6 9 3 9 21 5 := Z 5 1 2 (V (U p4519)) (V p4521)
lemma p4523 : Aug 4 4 6 3 7 8 0 := Z 0 1 2 (V (U p644)) (V (U p778))
lemma p4524 : Aug 4 6 6 4 10 1 7 := Z 7 1 3 (V (U p2861)) (V p4523)
lemma p4525 : Aug 3 5 6 5 8 0 1 := Z 1 2 3 (V (U p669)) (V p584)
lemma p4526 : Aug 5 6 6 5 9 2 8 := Z 8 0 5 (V (U p2983)) (V (U p4525))
lemma p4527 : Aug 6 6 9 9 3 15 5 := Z 5 4 5 (V (U p4524)) (V (U p4526))
lemma p4528 : Aug 6 9 11 12 36 10 0 := Z 0 3 9 (V (U p4522)) (V (U p4527))
lemma p4529 : Aug 5 6 9 7 6 13 4 := Z 4 2 5 (V (U p1139)) (V p585)
lemma p4530 : Aug 2 4 6 1 12 2 1 := Z 1 0 1 (V p567) (V p326)
lemma p4531 : Aug 4 4 6 1 6 12 2 := Z 2 1 0 (V (U p644)) (V (U p2289))
lemma p4532 : Aug 4 6 6 2 8 3 11 := Z 11 1 1 (V (U p4530)) (V p4531)
lemma p4533 : Aug 5 6 6 4 6 4 11 := Z 11 2 2 (V (U p4303)) (V (U p4303))
lemma p4534 : Aug 6 6 9 6 7 22 4 := Z 4 2 4 (V (U p4532)) (V (U p4533))
lemma p4535 : Aug 6 9 11 13 35 8 0 := Z 0 7 6 (V (U p4529)) (V (U p4534))
lemma p4536 : Aug 9 11 12 25 18 0 23 := Z 23 12 13 (V (U p4528)) (V (U p4535))
lemma p4537 : Aug 11 12 15 43 0 36 0 := Z 0 18 25 (V (U p4518)) (V (U p4536))
lemma p4538 : Aug 11 15 22 79 0 0 0 := Z 0 36 43 (V (U p4508)) (V p4537)
lemma p4539 : Aug 3 4 5 1 7 5 2 := Z 2 0 1 (V (U p672)) (V (U p503))
lemma p4540 : Aug 3 5 7 2 14 2 4 := Z 4 1 1 (V (U p412)) (V p4539)
lemma p4541 : Aug 3 6 7 2 10 2 8 := Z 8 0 2 (V p3516) (V p3672)
lemma p4542 : Aug 3 7 11 4 24 12 0 := Z 0 2 2 (V p4540) (V p4541)
lemma p4543 : Aug 3 11 14 8 48 0 8 := Z 8 4 4 (V p4542) (V p4542)
lemma p4544 : Aug 3 6 11 3 22 13 0 := Z 0 0 3 (V p4364) (V p1918)
lemma p4545 : Aug 3 5 9 2 15 3 5 := Z 5 1 1 (V p696) p2858
lemma p4546 : Aug 3 6 9 3 16 2 6 := Z 6 0 3 (V p2319) (V p1474)
lemma p4547 : Aug 3 9 11 5 31 11 0 := Z 0 2 3 (V p4545) (V p4546)
lemma p4548 : Aug 3 11 15 8 53 0 8 := Z 8 3 5 (V p4544) (V p4547)
lemma p4549 : Aug 3 11 29 16 101 0 0 := Z 0 8 8 p4543 p4548
lemma p4550 : Aug 5 5 7 4 5 11 5 := Z 5 1 3 (V (U p2858)) (V (U p737))
lemma p4551 : Aug 5 7 9 7 8 10 8 := Z 8 3 4 (V (U p706)) (V p4550)
lemma p4552 : Aug 4 4 4 0 3 3 10 := Z 10 0 0 (U (V (U p971))) (V (U p971))
lemma p4553 : Aug 4 4 6 1 5 13 2 := Z 2 1 0 (V (U p644)) (V p4552)
lemma p4554 : Aug 4 6 7 1 11 3 13 := Z 13 0 1 (V (U p2615)) (V p4553)
lemma p4555 : Aug 5 6 7 7 5 4 7 := Z 7 4 3 (V (U p3828)) (V (U p4196))
lemma p4556 : Aug 6 7 9 8 7 20 4 := Z 4 1 7 (V (U p4554)) (V (U p4555))
lemma p4557 : Aug 7 9 11 15 30 12 0 := Z 0 7 8 (V (U p4551)) (V (U p4556))
lemma p4558 : Aug 9 11 14 30 24 0 15 := Z 15 15 15 (V (U p4557)) (V (U p4557))
lemma p4559 : Aug 5 5 7 0 5 9 15 := Z 15 0 0 (V (U p4146)) (V (U p1733))
lemma p4560 : Aug 2 5 7 0 7 0 8 := Z 8 0 0 (V p4520) (V p3221)
lemma p4561 : Aug 5 5 7 5 2 4 10 := X 2 0 5 p4560 p1629
lemma p4562 : Aug 5 7 10 5 7 25 4 := Z 4 0 5 (V p4559) (V p4561)
lemma p4563 : Aug 3 5 6 0 14 6 3 := Z 3 0 0 (V (U p333)) (V (U p333))
lemma p4564 : Aug 5 6 7 1 17 3 13 := Z 13 0 1 (V (U p4563)) (V (U p2870))
lemma p4565 : Aug 4 5 6 4 8 6 1 := Z 1 2 2 (V (U p174)) (V (U p174))
lemma p4566 : Aug 5 6 7 6 12 2 6 := Z 6 2 4 (V (U p1889)) (V (U p4565))
lemma p4567 : Aug 6 7 10 7 5 19 11 := Z 11 1 6 (V (U p4564)) (V (U p4566))
lemma p4568 : Aug 7 10 11 12 44 15 0 := Z 0 5 7 (V (U p4562)) (V (U p4567))
lemma p4569 : Aug 10 11 14 24 30 0 32 := Z 32 12 12 (V (U p4568)) (V (U p4568))
lemma p4570 : Aug 11 14 19 54 0 47 0 := Z 0 30 24 (V (U p4558)) (V (U p4569))
lemma p4571 : Aug 4 5 6 1 8 3 10 := Z 10 0 1 (V (U p742)) (V (U p866))
lemma p4572 : Aug 5 5 6 2 3 7 12 := Z 12 1 1 (V (U p1899)) (V (U p1397))
lemma p4573 : Aug 5 6 9 3 6 22 6 := Z 6 1 2 (V (U p4571)) (V p4572)
lemma p4574 : Aug 5 6 6 4 12 2 8 := Z 8 2 2 (V (U p1889)) (V (U p1889))
lemma p4575 : Aug 6 6 9 6 3 17 10 := Z 10 2 4 (V (U p2862)) (V (U p4574))
lemma p4576 : Aug 6 9 11 9 39 16 0 := Z 0 3 6 (V (U p4573)) (V (U p4575))
lemma p4577 : Aug 4 5 9 5 16 0 4 := Z 4 3 2 (V (U p670)) p791
lemma p4578 : Aug 5 5 5 5 2 5 5 := Z 5 0 5 (V (U p2669)) (U (V (U p53)))
lemma p4579 : Aug 5 5 9 5 3 16 5 := Z 5 0 5 (V (U p2670)) p4578
lemma p4580 : Aug 5 9 9 10 3 9 11 := Z 11 5 5 (V (U p4577)) (V p4579)
lemma p4581 : Aug 4 4 6 0 8 13 2 := Z 2 0 0 (U (V (U p692))) (V (U p972))
lemma p4582 : Aug 4 6 9 1 28 4 7 := Z 7 0 1 (V (U p4581)) (V p2291)
lemma p4583 : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V p302) (V p304)
lemma p4584 : Aug 5 5 6 1 8 12 6 := Y 12 0 1 (U p4583) (U p4170)
lemma p4585 : Aug 5 6 9 2 27 6 7 := Z 7 1 1 (V (U p4232)) (V (U p4584))
lemma p4586 : Aug 6 9 9 3 10 14 26 := Z 26 1 2 (V (U p4582)) (V (U p4585))
lemma p4587 : Aug 9 9 11 13 25 35 0 := Z 0 10 3 (U (V (U p4580))) (V (U p4586))
lemma p4588 : Aug 9 11 15 22 41 0 26 := Z 26 9 13 (V (U p4576)) (V p4587)
lemma p4589 : Aug 5 5 7 2 4 11 10 := Z 10 2 0 (V (U p3072)) p2779
lemma p4590 : Aug 5 7 10 5 6 20 8 := Z 8 2 3 (V p4589) (V p894)
lemma p4591 : Aug 5 6 7 2 15 2 13 := Z 13 1 1 (V (U p2843)) (V (U p2703))
lemma p4592 : Aug 6 7 10 6 5 22 11 := Z 11 2 4 (V (U p4591)) (V (U p4208))
lemma p4593 : Aug 7 10 11 11 42 19 0 := Z 0 5 6 (V (U p4590)) (V (U p4592))
lemma p4594 : Aug 5 5 8 3 4 12 9 := Z 9 3 0 (V (U p3425)) p2779
lemma p4595 : Aug 5 8 10 6 8 18 9 := Z 9 3 3 (V p4594) (V p4594)
lemma p4596 : Aug 5 6 8 3 15 3 12 := Z 12 1 2 (V (U p2703)) (V (U p1264))
lemma p4597 : Aug 5 6 8 5 13 3 9 := Z 9 2 3 (V (U p2725)) (V (U p4196))
lemma p4598 : Aug 6 8 10 8 6 21 10 := Z 10 3 5 (V (U p4596)) (V (U p4597))
lemma p4599 : Aug 8 10 11 14 39 19 0 := Z 0 6 8 (V (U p4595)) (V (U p4598))
lemma p4600 : Aug 10 11 15 25 38 0 28 := Z 28 11 14 (V (U p4593)) (V (U p4599))
lemma p4601 : Aug 11 15 19 47 0 54 16 := Z 16 22 25 (V (U p4588)) (V (U p4600))
lemma p4602 : Aug 11 19 29 101 0 16 0 := Z 0 54 47 (V p4570) (V p4601)
lemma p4603 : Aug 11 22 29 117 0 0 0 := Y 0 16 101 (U p4549) p4602
lemma p4604 : Aug 5 9 9 7 3 13 14 := Z 14 2 5 (V (U p2834)) (V p4579)
lemma p4605 : Aug 9 9 11 10 31 38 0 := Z 0 7 3 (U (V (U p4604))) (V (U p3902))
lemma p4606 : Aug 9 11 18 20 76 0 21 := Z 21 10 10 (V (U p4605)) (V (U p4605))
lemma p4607 : Aug 6 6 9 3 4 24 11 := Z 11 1 2 (V (U p4125)) (V (U p4294))
lemma p4608 : Aug 6 9 11 7 41 20 0 := Z 0 4 3 (V (U p3844)) (V (U p4607))
lemma p4609 : Aug 9 11 12 14 40 0 34 := Z 34 7 7 (V (U p4608)) (V (U p4608))
lemma p4610 : Aug 11 12 18 28 0 68 26 := Z 26 14 14 (V (U p4609)) (V (U p4609))
lemma p4611 : Aug 11 18 21 48 0 47 48 := Z 48 20 28 (V (U p4606)) (V p4610)
lemma p4612 : Aug 1 3 4 0 6 1 1 := matrix_leaf (by decide)
lemma p4613 : Aug 3 3 4 0 1 6 4 := Y 6 0 0 (U p4612) (U p62)
lemma p4614 : Aug 3 4 5 1 9 6 0 := Z 0 1 0 (V (U p298)) (V (U p4613))
lemma p4615 : Aug 4 5 5 1 11 0 9 := Z 9 0 1 (V (U p277)) (V (U p4614))
lemma p4616 : Aug 5 5 9 3 1 18 9 := Z 9 1 2 (V (U p4615)) p753
lemma p4617 : Aug 4 5 5 3 6 1 7 := Z 7 0 3 (V (U p277)) (V (U p456))
lemma p4618 : Aug 2 5 5 0 5 4 4 := Z 4 0 0 (V p1896) (V p302)
lemma p4619 : Aug 5 5 5 0 5 9 11 := X 5 0 0 p4618 p2816
lemma p4620 : Aug 5 5 9 3 6 18 6 := Z 6 3 0 (V (U p4617)) (V p4619)
lemma p4621 : Aug 5 9 10 6 7 15 15 := Z 15 3 3 (V p4616) (V p4620)
lemma p4622 : Aug 5 6 9 2 24 4 10 := Z 10 0 2 (V (U p2710)) (V (U p3785))
lemma p4623 : Aug 5 6 9 5 21 2 7 := Z 7 3 2 (V (U p2713)) (V (U p3785))
lemma p4624 : Aug 6 9 10 7 6 17 19 := Z 19 2 5 (V (U p4622)) (V (U p4623))
lemma p4625 : Aug 9 10 11 13 32 34 0 := Z 0 6 7 (V (U p4621)) (V (U p4624))
lemma p4626 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U p2668) (U p2696)
lemma p4627 : Aug 5 5 10 5 2 20 5 := Z 5 0 5 (V p4626) (V p1945)
lemma p4628 : Aug 5 10 10 5 5 16 20 := Z 20 0 5 (V p295) (V p4627)
lemma p4629 : Aug 4 6 10 2 29 3 7 := Z 7 1 1 (V (U p2617)) p4298
lemma p4630 : Aug 3 4 6 2 10 5 0 := Z 0 0 2 (V (U p386)) (V (U p490))
lemma p4631 : Aug 3 6 6 3 15 0 4 := Z 4 1 2 (V (U p1548)) (V p4630)
lemma p4632 : Aug 6 6 6 3 1 12 15 := Z 15 0 3 (V (U p2827)) (V (U p4631))
lemma p4633 : Aug 6 6 10 3 2 28 12 := Z 12 0 3 (V (U p2761)) (V p4632)
lemma p4634 : Aug 6 10 10 5 5 19 26 := Z 26 2 3 (V (U p4629)) (V p4633)
lemma p4635 : Aug 10 10 11 10 35 46 0 := Z 0 5 5 (V (U p4628)) (V (U p4634))
lemma p4636 : Aug 10 11 19 23 80 0 22 := Z 22 13 10 (V (U p4625)) (V (U p4635))
lemma p4637 : Aug 5 5 9 3 4 20 6 := Z 6 3 0 (V (U p737)) (V p3472)
lemma p4638 : Aug 5 6 9 4 18 3 10 := Z 10 2 2 (V (U p2725)) (V p3785)
lemma p4639 : Aug 5 9 11 7 38 16 0 := Z 0 3 4 (V (U p4637)) (V p4638)
lemma p4640 : Aug 3 4 5 0 8 4 4 := Z 4 0 0 (V (U p155)) (V p1261)
lemma p4641 : Aug 4 5 6 1 10 5 7 := Z 7 0 1 (V (U p4640)) (V (U p696))
lemma p4642 : Aug 5 6 9 3 6 19 8 := Z 8 1 2 (V (U p4641)) (V p2943)
lemma p4643 : Aug 6 9 11 9 36 18 0 := Z 0 3 6 (V (U p4642)) (V (U p4575))
lemma p4644 : Aug 9 11 11 16 34 0 29 := Z 29 7 9 (V (U p4639)) (V (U p4643))
lemma p4645 : Aug 4 5 10 1 27 1 7 := Z 7 0 1 p4317 p893
lemma p4646 : Aug 4 10 11 2 56 17 0 := Z 0 1 1 (V p4645) (V p4420)
lemma p4647 : Aug 5 7 10 3 3 25 10 := Z 10 0 3 (V p3261) (V p894)
lemma p4648 : Aug 6 6 7 3 1 15 15 := Z 15 0 3 (V (U p3955)) (V (U p4177))
lemma p4649 : Aug 6 7 10 3 3 27 15 := Z 15 0 3 (V (U p4191)) (V p4648)
lemma p4650 : Aug 7 10 11 6 52 25 0 := Z 0 3 3 (V (U p4647)) (V (U p4649))
lemma p4651 : Aug 10 11 11 8 42 0 50 := Z 50 2 6 (V (U p4646)) (V (U p4650))
lemma p4652 : Aug 11 11 19 24 0 79 26 := Z 26 16 8 (V (U p4644)) (V (U p4651))
lemma p4653 : Aug 11 19 21 47 0 48 56 := Z 56 23 24 (V (U p4636)) (V p4652)
lemma p4654 : Aug 11 21 37 95 0 104 0 := Z 0 48 47 (V p4611) (V p4653)
lemma p4655 : Aug 2 5 9 2 0 7 3 := Z 3 1 1 (V p299) p272
lemma p4656 : Aug 2 4 9 0 22 7 0 := Z 0 0 0 (V p377) p927
lemma p4657 : Aug 2 5 9 0 23 7 1 := Z 1 0 0 (V p2770) (V p2669)
lemma p4658 : Aug 5 9 11 2 52 21 0 := Z 0 2 0 (V (U p4655)) (V p3172)
lemma p4659 : Aug 4 5 6 0 9 0 14 := Z 14 0 0 (V (U p989)) (V p983)
lemma p4660 : Aug 5 6 9 0 3 29 9 := Z 9 0 0 (V (U p4659)) (V p4309)
lemma p4661 : Aug 6 6 9 3 0 22 15 := Z 15 0 3 (V (U p2852)) (V (U p3803))
lemma p4662 : Aug 6 9 11 3 51 24 0 := Z 0 0 3 (V (U p4660)) (V (U p4661))
lemma p4663 : Aug 9 11 11 5 45 0 49 := Z 49 2 3 (V (U p4658)) (V (U p4662))
lemma p4664 : Aug 11 11 18 21 0 78 29 := Z 29 5 16 (V (U p4663)) (V (U p4644))
lemma p4665 : Aug 6 9 11 5 46 22 0 := Z 0 2 3 (V (U p3840)) (V (U p2864))
lemma p4666 : Aug 9 11 12 10 44 0 41 := Z 41 5 5 (V (U p4665)) (V (U p4665))
lemma p4667 : Aug 11 12 18 24 0 75 30 := Z 30 10 14 (V (U p4666)) (V (U p4609))
lemma p4668 : Aug 11 18 23 45 0 59 54 := Z 54 21 24 (V p4664) (V p4667)
lemma p4669 : Aug 4 5 5 4 3 2 6 := Z 6 1 3 (V (U p557)) (V (U p456))
lemma p4670 : Aug 5 5 9 4 5 21 3 := Z 3 4 0 (V (U p4669)) (V p1734)
lemma p4671 : Aug 5 6 9 5 15 4 9 := Z 9 3 2 (V (U p4196)) (V p3785)
lemma p4672 : Aug 5 6 9 4 6 19 6 := Z 6 2 2 (V (U p1185)) (V p1900)
lemma p4673 : Aug 6 6 9 6 4 16 10 := Z 10 2 4 (V (U p3846)) (V (U p4574))
lemma p4674 : Aug 6 9 11 10 35 16 0 := Z 0 4 6 (V (U p4672)) (V (U p4673))
lemma p4675 : Aug 9 11 11 19 28 0 26 := Z 26 9 10 (V (U p2432)) (V (U p4674))
lemma p4676 : Aug 2 5 10 0 5 10 4 := Z 4 0 0 (V p1765) p2942
lemma p4677 : Aug 3 5 6 0 2 12 4 := Z 4 0 0 (V p2982) (V p2982)
lemma p4678 : Aug 3 5 10 0 5 19 4 := Z 4 0 0 (V p2740) p4677
lemma p4679 : Aug 5 5 10 0 5 29 8 := X 5 0 0 p4676 p4678
lemma p4680 : Aug 5 6 10 5 21 0 10 := Z 10 0 5 (V p3751) (V p3801)
lemma p4681 : Aug 5 10 11 5 50 18 0 := Z 0 0 5 (V (U p4679)) (V p4680)
lemma p4682 : Aug 4 5 5 2 9 3 5 := Z 5 1 1 (V (U p381)) (V (U p1106))
lemma p4683 : Aug 5 5 6 3 4 8 8 := Z 8 1 2 (V (U p218)) (V (U p4682))
lemma p4684 : Aug 5 6 10 5 5 20 6 := Z 6 2 3 (V p2943) (V p4683)
lemma p4685 : Aug 6 10 11 10 45 14 0 := Z 0 5 5 (V (U p4684)) (V (U p3760))
lemma p4686 : Aug 10 11 11 15 32 0 40 := Z 40 5 10 (V (U p4681)) (V (U p4685))
lemma p4687 : Aug 11 11 19 34 0 66 13 := Z 13 19 15 (V (U p4675)) (V (U p4686))
lemma p4688 : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U p151)) (V p172)
lemma p4689 : Aug 4 5 6 1 11 3 8 := Z 8 0 1 (V (U p4688)) (V p693)
lemma p4690 : Aug 5 6 9 3 3 20 9 := Z 9 1 2 (V (U p4689)) (V p2809)
lemma p4691 : Aug 6 9 11 6 42 22 0 := Z 0 3 3 (V (U p4690)) (V (U p2872))
lemma p4692 : Aug 9 11 12 11 46 0 37 := Z 37 5 6 (V (U p3842)) (V (U p4691))
lemma p4693 : Aug 5 6 10 2 0 22 13 := Z 13 0 2 (V (U p847)) p2825
lemma p4694 : Aug 5 6 6 0 18 1 14 := X 18 0 0 p2661 p2827
lemma p4695 : Aug 6 6 10 0 2 28 18 := Z 18 0 0 (V (U p4694)) (V (U p4694))
lemma p4696 : Aug 6 10 11 2 50 31 0 := Z 0 2 0 (V (U p4693)) (V (U p4695))
lemma p4697 : Aug 5 5 6 3 5 7 8 := Z 8 1 2 (V (U p602)) (V (U p4682))
lemma p4698 : Aug 5 6 10 5 7 20 5 := Z 5 2 3 (V p1900) (V p4697)
lemma p4699 : Aug 6 6 10 7 5 20 7 := Z 7 2 5 (V (U p3630)) (V (U p4526))
lemma p4700 : Aug 6 10 11 12 40 12 0 := Z 0 5 7 (V (U p4698)) (V (U p4699))
lemma p4701 : Aug 10 11 12 14 43 0 38 := Z 38 2 12 (V (U p4696)) (V (U p4700))
lemma p4702 : Aug 11 12 19 25 0 75 32 := Z 32 11 14 (V (U p4692)) (V (U p4701))
lemma p4703 : Aug 11 19 23 59 0 45 41 := Z 41 34 25 (V p4687) (V p4702)
lemma p4704 : Aug 11 23 37 104 0 95 0 := Z 0 45 59 (V p4668) (V p4703)
lemma p4705 : Aug 11 37 44 199 0 0 0 := Z 0 95 104 (V p4654) (V p4704)
lemma p4706 : Aug 2 11 71 10 371 0 0 := Z 0 0 10 (V (U p2086)) p4387
lemma p4707 : Aug 2 11 72 10 377 0 0 := Z 0 0 10 (V (U p2086)) p4706
lemma p4708 : Aug 2 11 73 10 383 0 0 := Z 0 0 10 (V (U p2086)) p4707
lemma p4709 : Aug 2 11 74 10 389 0 0 := Z 0 0 10 (V (U p2086)) p4708
lemma p4710 : Aug 2 11 75 10 395 0 0 := Z 0 0 10 (V (U p2086)) p4709
lemma p4711 : Aug 2 11 76 10 401 0 0 := Z 0 0 10 (V (U p2086)) p4710
lemma p4712 : Aug 2 11 77 10 407 0 0 := Z 0 0 10 (V (U p2086)) p4711
lemma p4713 : Aug 2 11 78 10 413 0 0 := Z 0 0 10 (V (U p2086)) p4712
lemma p4714 : Aug 2 11 79 10 419 0 0 := Z 0 0 10 (V (U p2086)) p4713
lemma p4715 : Aug 2 11 80 10 425 0 0 := Z 0 0 10 (V (U p2086)) p4714
lemma p4716 : Aug 1 11 79 0 395 0 6 := matrix_leaf (by decide)
lemma p4717 : Aug 1 11 77 0 385 0 6 := matrix_leaf (by decide)
lemma p4718 : Aug 1 11 75 0 375 0 6 := matrix_leaf (by decide)
lemma p4719 : Aug 1 11 73 0 365 0 6 := matrix_leaf (by decide)
lemma p4720 : Aug 1 11 71 0 355 0 6 := matrix_leaf (by decide)
lemma p4721 : Aug 11 69 71 345 0 36 0 := Z 0 0 345 (V (U p4388)) p4407
lemma p4722 : Aug 11 71 71 355 0 0 26 := Z 26 10 345 (V (U p4706)) (V p4721)
lemma p4723 : Aug 11 71 72 355 0 32 0 := Z 0 0 355 (V (U p4720)) (V p4722)
lemma p4724 : Aug 11 71 73 355 0 38 0 := Z 0 0 355 (V (U p4720)) p4723
lemma p4725 : Aug 11 73 73 365 0 0 28 := Z 28 10 355 (V (U p4708)) (V p4724)
lemma p4726 : Aug 11 73 74 365 0 34 0 := Z 0 0 365 (V (U p4719)) (V p4725)
lemma p4727 : Aug 11 73 75 365 0 40 0 := Z 0 0 365 (V (U p4719)) p4726
lemma p4728 : Aug 11 75 75 375 0 0 30 := Z 30 10 365 (V (U p4710)) (V p4727)
lemma p4729 : Aug 11 75 76 375 0 36 0 := Z 0 0 375 (V (U p4718)) (V p4728)
lemma p4730 : Aug 11 75 77 375 0 42 0 := Z 0 0 375 (V (U p4718)) p4729
lemma p4731 : Aug 11 77 77 385 0 0 32 := Z 32 10 375 (V (U p4712)) (V p4730)
lemma p4732 : Aug 11 77 78 385 0 38 0 := Z 0 0 385 (V (U p4717)) (V p4731)
lemma p4733 : Aug 11 77 79 385 0 44 0 := Z 0 0 385 (V (U p4717)) p4732
lemma p4734 : Aug 11 79 79 395 0 0 34 := Z 34 10 385 (V (U p4714)) (V p4733)
lemma p4735 : Aug 11 79 80 395 0 40 0 := Z 0 0 395 (V (U p4716)) (V p4734)
lemma p4736 : Aug 11 80 81 405 0 0 30 := Z 30 10 395 (V (U p4715)) (V p4735)
lemma p4737 : Aug 11 80 83 415 0 0 20 := Z 20 10 405 (V (U p4715)) p4736
lemma p4738 : Aug 11 80 85 425 0 0 10 := Z 10 10 415 (V (U p4715)) p4737
lemma p4739 : Aug 11 80 87 435 0 0 0 := Z 0 10 425 (V (U p4715)) p4738
lemma p4740 : Aug 5 5 5 0 5 6 14 := X 5 0 0 p3797 p986
lemma p4741 : Aug 3 5 5 2 6 0 7 := Z 7 1 1 (V (U p1370)) (V p840)
lemma p4742 : Aug 5 5 5 5 0 3 9 := Y 3 3 2 (U p1476) (U p4741)
lemma p4743 : Aug 5 5 10 5 5 9 9 := Z 9 0 5 p4740 p4742
lemma p4744 : Aug 5 5 6 2 7 15 2 := Z 2 1 1 (V (U p1989)) (V (U p455))
lemma p4745 : Aug 4 5 5 2 4 2 10 := Z 10 1 1 (V (U p1077)) (V (U p1123))
lemma p4746 : Aug 5 5 6 3 4 14 3 := Z 3 1 2 (V (U p1944)) (V (U p4745))
lemma p4747 : Aug 5 6 10 5 11 5 12 := Z 12 2 3 (V p4744) (V p4746)
lemma p4748 : Aug 5 10 11 10 20 21 0 := Z 0 5 5 (V (U p4743)) (V p4747)
lemma p4749 : Aug 5 5 6 7 2 6 2 := Z 2 1 6 (V (U p2858)) (V (U p1088))
lemma p4750 : Aug 5 6 10 10 10 5 3 := Z 3 3 7 (V p2185) (V p4749)
lemma p4751 : Aug 3 4 6 4 4 1 2 := Z 2 1 3 (V p327) (V p395)
lemma p4752 : Aug 4 6 6 4 13 2 4 := Z 4 0 4 (V (U p4142)) (V (U p4751))
lemma p4753 : Aug 6 6 6 6 3 6 11 := Z 11 2 4 (V (U p3776)) (V (U p4752))
lemma p4754 : Aug 6 6 10 10 5 10 7 := Z 7 4 6 (V (U p4752)) p4753
lemma p4755 : Aug 6 10 11 20 10 10 0 := Z 0 10 10 (V (U p4750)) (V p4754)
lemma p4756 : Aug 10 11 11 30 31 0 0 := Z 0 10 20 (V (U p4748)) (V (U p4755))
lemma p4757 : Aug 3 5 5 2 10 2 3 := Z 3 1 1 (V (U p219)) (V (U p1259))
lemma p4758 : Aug 5 5 5 4 3 4 8 := Z 8 2 2 (V (U p3072)) (V (U p4757))
lemma p4759 : Aug 5 5 10 6 8 9 6 := Z 6 2 4 p4439 (U p4758)
lemma p4760 : Aug 3 5 5 2 5 2 6 := Z 6 1 1 (V (U p411)) (V p1259)
lemma p4761 : Aug 5 5 6 4 4 12 3 := Z 3 2 2 (V (U p4760)) (V (U p4760))
lemma p4762 : Aug 5 6 10 8 8 6 8 := Z 8 4 4 (V p4761) (V p4761)
lemma p4763 : Aug 5 10 11 14 17 14 0 := Z 0 6 8 (V (U p4759)) (V p4762)
lemma p4764 : Aug 2 3 5 1 7 3 0 := Z 0 0 1 (V (U p4108)) (V p10)
lemma p4765 : Aug 3 3 5 2 2 6 1 := Z 1 1 1 (V (U p27)) (V p1258)
lemma p4766 : Aug 3 5 5 3 5 1 5 := Z 5 1 2 (V (U p4764)) (V p4765)
lemma p4767 : Aug 5 5 6 5 3 10 3 := Z 3 2 3 (V (U p1143)) (V (U p4766))
lemma p4768 : Aug 5 6 10 8 9 6 7 := Z 7 3 5 (V p4461) (V p4767)
lemma p4769 : Aug 5 6 6 5 13 3 4 := Z 4 2 3 (V (U p4451)) (V (U p1474))
lemma p4770 : Aug 6 6 10 9 8 8 9 := Z 9 4 5 (V (U p4467)) (U (V (U p4769)))
lemma p4771 : Aug 6 10 11 17 14 16 0 := Z 0 8 9 (V (U p4768)) (V p4770)
lemma p4772 : Aug 10 11 11 31 30 0 0 := Z 0 14 17 (V (U p4763)) (V (U p4771))
lemma p4773 : Aug 11 11 20 61 0 0 0 := Z 0 30 31 (V (U p4756)) (V (U p4772))
lemma p4774 : Aug 5 6 7 5 6 5 10 := Z 10 2 3 (V (U p4303)) (V (U p4459))
lemma p4775 : Aug 4 4 6 2 5 10 2 := Z 2 0 2 (V (U p665)) (V (U p704))
lemma p4776 : Aug 4 6 6 3 15 3 4 := Z 4 1 2 (V (U p2056)) (V (U p4775))
lemma p4777 : Aug 6 6 7 6 5 6 12 := Z 12 3 3 (V (U p1618)) (V (U p4776))
lemma p4778 : Aug 6 7 11 11 11 22 0 := Z 0 5 6 (V (U p4774)) (V (U p4777))
lemma p4779 : Aug 7 11 12 22 44 0 0 := Z 0 11 11 (V (U p4778)) (V (U p4778))
lemma p4780 : Aug 11 12 14 44 0 0 22 := Z 22 22 22 (V (U p4779)) (V (U p4779))
lemma p4781 : Aug 11 12 21 66 0 0 0 := Z 0 22 44 (V (U p4779)) p4780

end FriedlandOddRectangles.Trees

namespace FriedlandOddRectangles

theorem seed_11_1_11 : CriticalTensor.Spans 11 11 12 46 := CriticalAugmented.zero_iff_spans.mp Trees.p1535
theorem seed_11_1_12 : CriticalTensor.Spans 11 12 13 51 := CriticalAugmented.zero_iff_spans.mp Trees.p1599
theorem seed_11_1_13 : CriticalTensor.Spans 11 13 14 56 := CriticalAugmented.zero_iff_spans.mp Trees.p1651
theorem seed_11_1_14 : CriticalTensor.Spans 11 14 15 61 := CriticalAugmented.zero_iff_spans.mp Trees.p1745
theorem seed_11_1_15 : CriticalTensor.Spans 11 15 16 66 := CriticalAugmented.zero_iff_spans.mp Trees.p1776
theorem seed_11_1_18 : CriticalTensor.Spans 11 18 19 82 := CriticalAugmented.zero_iff_spans.mp Trees.p1867
theorem seed_11_1_21 : CriticalTensor.Spans 11 21 22 98 := CriticalAugmented.zero_iff_spans.mp Trees.p1962
theorem seed_11_1_24 : CriticalTensor.Spans 11 24 25 114 := CriticalAugmented.zero_iff_spans.mp Trees.p2045
theorem seed_11_1_27 : CriticalTensor.Spans 11 27 28 130 := CriticalAugmented.zero_iff_spans.mp Trees.p2207
theorem seed_11_1_32 : CriticalTensor.Spans 11 32 33 157 := CriticalAugmented.zero_iff_spans.mp Trees.p2336
theorem seed_11_1_39 : CriticalTensor.Spans 11 39 40 195 := CriticalAugmented.zero_iff_spans.mp Trees.p2489
theorem seed_11_1_50 : CriticalTensor.Spans 11 50 51 255 := CriticalAugmented.zero_iff_spans.mp Trees.p2613
theorem seed_11_1_69 : CriticalTensor.Spans 11 69 70 359 := CriticalAugmented.zero_iff_spans.mp Trees.p2886
theorem seed_11_1_106 : CriticalTensor.Spans 11 106 107 562 := CriticalAugmented.zero_iff_spans.mp Trees.p3214
theorem seed_11_1_215 : CriticalTensor.Spans 11 215 216 1161 := CriticalAugmented.zero_iff_spans.mp Trees.p3283
theorem seed_11_3_11 : CriticalTensor.Spans 11 11 14 50 := CriticalAugmented.zero_iff_spans.mp Trees.p3327
theorem seed_11_3_12 : CriticalTensor.Spans 11 12 15 55 := CriticalAugmented.zero_iff_spans.mp Trees.p3356
theorem seed_11_3_15 : CriticalTensor.Spans 11 15 18 71 := CriticalAugmented.zero_iff_spans.mp Trees.p3403
theorem seed_11_3_16 : CriticalTensor.Spans 11 16 19 76 := CriticalAugmented.zero_iff_spans.mp Trees.p3441
theorem seed_11_3_19 : CriticalTensor.Spans 11 19 22 92 := CriticalAugmented.zero_iff_spans.mp Trees.p3460
theorem seed_11_3_24 : CriticalTensor.Spans 11 24 27 119 := CriticalAugmented.zero_iff_spans.mp Trees.p3551
theorem seed_11_3_27 : CriticalTensor.Spans 11 27 30 135 := CriticalAugmented.zero_iff_spans.mp Trees.p3650
theorem seed_11_3_34 : CriticalTensor.Spans 11 34 37 173 := CriticalAugmented.zero_iff_spans.mp Trees.p3748
theorem seed_11_3_45 : CriticalTensor.Spans 11 45 48 233 := CriticalAugmented.zero_iff_spans.mp Trees.p3909
theorem seed_11_3_60 : CriticalTensor.Spans 11 60 63 315 := CriticalAugmented.zero_iff_spans.mp Trees.p3941
theorem seed_11_3_93 : CriticalTensor.Spans 11 93 96 496 := CriticalAugmented.zero_iff_spans.mp Trees.p3953
theorem seed_11_3_192 : CriticalTensor.Spans 11 192 195 1040 := CriticalAugmented.zero_iff_spans.mp Trees.p3980
theorem seed_11_5_11 : CriticalTensor.Spans 11 11 16 54 := CriticalAugmented.zero_iff_spans.mp Trees.p4020
theorem seed_11_5_12 : CriticalTensor.Spans 11 12 17 60 := CriticalAugmented.zero_iff_spans.mp Trees.p4045
theorem seed_11_5_14 : CriticalTensor.Spans 11 14 19 70 := CriticalAugmented.zero_iff_spans.mp Trees.p4061
theorem seed_11_5_15 : CriticalTensor.Spans 11 15 20 75 := CriticalAugmented.zero_iff_spans.mp Trees.p4081
theorem seed_11_5_20 : CriticalTensor.Spans 11 20 25 102 := CriticalAugmented.zero_iff_spans.mp Trees.p4103
theorem seed_11_5_25 : CriticalTensor.Spans 11 25 30 129 := CriticalAugmented.zero_iff_spans.mp Trees.p4214
theorem seed_11_5_32 : CriticalTensor.Spans 11 32 37 167 := CriticalAugmented.zero_iff_spans.mp Trees.p4290
theorem seed_11_5_45 : CriticalTensor.Spans 11 45 50 238 := CriticalAugmented.zero_iff_spans.mp Trees.p4377
theorem seed_11_5_70 : CriticalTensor.Spans 11 70 75 375 := CriticalAugmented.zero_iff_spans.mp Trees.p4410
theorem seed_11_5_147 : CriticalTensor.Spans 11 147 152 798 := CriticalAugmented.zero_iff_spans.mp Trees.p4436
theorem seed_11_7_11 : CriticalTensor.Spans 11 11 18 58 := CriticalAugmented.zero_iff_spans.mp Trees.p4458
theorem seed_11_7_12 : CriticalTensor.Spans 11 12 19 63 := CriticalAugmented.zero_iff_spans.mp Trees.p4490
theorem seed_11_7_15 : CriticalTensor.Spans 11 15 22 79 := CriticalAugmented.zero_iff_spans.mp Trees.p4538
theorem seed_11_7_22 : CriticalTensor.Spans 11 22 29 117 := CriticalAugmented.zero_iff_spans.mp Trees.p4603
theorem seed_11_7_37 : CriticalTensor.Spans 11 37 44 199 := CriticalAugmented.zero_iff_spans.mp Trees.p4705
theorem seed_11_7_80 : CriticalTensor.Spans 11 80 87 435 := CriticalAugmented.zero_iff_spans.mp Trees.p4739
theorem seed_11_9_11 : CriticalTensor.Spans 11 11 20 61 := CriticalAugmented.zero_iff_spans.mp Trees.p4773
theorem seed_11_9_12 : CriticalTensor.Spans 11 12 21 66 := CriticalAugmented.zero_iff_spans.mp Trees.p4781

end FriedlandOddRectangles

/- All 85 positive odd-gap starting configurations. -/

namespace FriedlandOddRectangles

private structure Entry where
  a : ℕ
  gap : ℕ
  b : ℕ
  r : ℕ
  span : CriticalTensor.Spans a b (b+gap) r

private def entries : List Entry := [
  ⟨5,1,5,11,seed_5_1_5⟩,
  ⟨5,1,6,14,seed_5_1_6⟩,
  ⟨5,1,8,18,seed_5_1_8⟩,
  ⟨5,3,5,13,seed_5_3_5⟩,
  ⟨5,3,6,15,seed_5_3_6⟩,
  ⟨7,1,7,20,seed_7_1_7⟩,
  ⟨7,1,8,23,seed_7_1_8⟩,
  ⟨7,1,11,33,seed_7_1_11⟩,
  ⟨7,1,18,57,seed_7_1_18⟩,
  ⟨7,1,39,130,seed_7_1_39⟩,
  ⟨7,3,7,23,seed_7_3_7⟩,
  ⟨7,3,8,26,seed_7_3_8⟩,
  ⟨7,3,11,36,seed_7_3_11⟩,
  ⟨7,3,24,81,seed_7_3_24⟩,
  ⟨7,5,7,25,seed_7_5_7⟩,
  ⟨7,5,8,28,seed_7_5_8⟩,
  ⟨9,1,9,32,seed_9_1_9⟩,
  ⟨9,1,10,36,seed_9_1_10⟩,
  ⟨9,1,11,40,seed_9_1_11⟩,
  ⟨9,1,12,44,seed_9_1_12⟩,
  ⟨9,1,15,57,seed_9_1_15⟩,
  ⟨9,1,18,70,seed_9_1_18⟩,
  ⟨9,1,23,92,seed_9_1_23⟩,
  ⟨9,1,32,132,seed_9_1_32⟩,
  ⟨9,1,51,217,seed_9_1_51⟩,
  ⟨9,1,104,455,seed_9_1_104⟩,
  ⟨9,3,9,35,seed_9_3_9⟩,
  ⟨9,3,10,39,seed_9_3_10⟩,
  ⟨9,3,13,52,seed_9_3_13⟩,
  ⟨9,3,18,74,seed_9_3_18⟩,
  ⟨9,3,25,105,seed_9_3_25⟩,
  ⟨9,3,40,172,seed_9_3_40⟩,
  ⟨9,3,85,374,seed_9_3_85⟩,
  ⟨9,5,9,38,seed_9_5_9⟩,
  ⟨9,5,10,43,seed_9_5_10⟩,
  ⟨9,5,12,51,seed_9_5_12⟩,
  ⟨9,5,21,91,seed_9_5_21⟩,
  ⟨9,5,48,212,seed_9_5_48⟩,
  ⟨9,7,9,41,seed_9_7_9⟩,
  ⟨9,7,10,45,seed_9_7_10⟩,
  ⟨11,1,11,46,seed_11_1_11⟩,
  ⟨11,1,12,51,seed_11_1_12⟩,
  ⟨11,1,13,56,seed_11_1_13⟩,
  ⟨11,1,14,61,seed_11_1_14⟩,
  ⟨11,1,15,66,seed_11_1_15⟩,
  ⟨11,1,18,82,seed_11_1_18⟩,
  ⟨11,1,21,98,seed_11_1_21⟩,
  ⟨11,1,24,114,seed_11_1_24⟩,
  ⟨11,1,27,130,seed_11_1_27⟩,
  ⟨11,1,32,157,seed_11_1_32⟩,
  ⟨11,1,39,195,seed_11_1_39⟩,
  ⟨11,1,50,255,seed_11_1_50⟩,
  ⟨11,1,69,359,seed_11_1_69⟩,
  ⟨11,1,106,562,seed_11_1_106⟩,
  ⟨11,1,215,1161,seed_11_1_215⟩,
  ⟨11,3,11,50,seed_11_3_11⟩,
  ⟨11,3,12,55,seed_11_3_12⟩,
  ⟨11,3,15,71,seed_11_3_15⟩,
  ⟨11,3,16,76,seed_11_3_16⟩,
  ⟨11,3,19,92,seed_11_3_19⟩,
  ⟨11,3,24,119,seed_11_3_24⟩,
  ⟨11,3,27,135,seed_11_3_27⟩,
  ⟨11,3,34,173,seed_11_3_34⟩,
  ⟨11,3,45,233,seed_11_3_45⟩,
  ⟨11,3,60,315,seed_11_3_60⟩,
  ⟨11,3,93,496,seed_11_3_93⟩,
  ⟨11,3,192,1040,seed_11_3_192⟩,
  ⟨11,5,11,54,seed_11_5_11⟩,
  ⟨11,5,12,60,seed_11_5_12⟩,
  ⟨11,5,14,70,seed_11_5_14⟩,
  ⟨11,5,15,75,seed_11_5_15⟩,
  ⟨11,5,20,102,seed_11_5_20⟩,
  ⟨11,5,25,129,seed_11_5_25⟩,
  ⟨11,5,32,167,seed_11_5_32⟩,
  ⟨11,5,45,238,seed_11_5_45⟩,
  ⟨11,5,70,375,seed_11_5_70⟩,
  ⟨11,5,147,798,seed_11_5_147⟩,
  ⟨11,7,11,58,seed_11_7_11⟩,
  ⟨11,7,12,63,seed_11_7_12⟩,
  ⟨11,7,15,79,seed_11_7_15⟩,
  ⟨11,7,22,117,seed_11_7_22⟩,
  ⟨11,7,37,199,seed_11_7_37⟩,
  ⟨11,7,80,435,seed_11_7_80⟩,
  ⟨11,9,11,61,seed_11_9_11⟩,
  ⟨11,9,12,66,seed_11_9_12⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem listed : (entries.map fun e => (e.a,e.gap,e.b,e.r)) =
    CriticalTensor.RectTail.oddCases := by rfl

theorem spans_all (a gap b r : ℕ)
    (h : (a,gap,b,r) ∈ CriticalTensor.RectTail.oddCases) : CriticalTensor.Spans a b (b+gap) r := by
  rw [← listed] at h
  obtain ⟨⟨a',g',b',r',s⟩,_,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact s

end FriedlandOddRectangles

open CriticalTensor.RectTail

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1.H3 := by
  intro a g d ha hi ea eg le ad R initial
  have small : d ≤ max a (oddThreshold a g)+1 := by
    by_contra! outside
    rcases initial with low|gap
    · omega
    · apply gap
      have par : a%2=g%2 := (Nat.odd_iff.mp ea).trans (Nat.odd_iff.mp eg).symm
      have step : R (d-2+2)=R (d-2)+a :=
        matching_add_two (by omega : 3≤a) par le (by omega : a ≤ d-2) (by omega)
      rwa [Nat.sub_add_cancel (show 2 ≤ d by omega)] at step
  exact FriedlandOddRectangles.spans_all a g d _
    ((odd_mem_iff _ _ _ _).mpr ⟨ha,hi,ea,eg,le,ad,small,initial,rfl⟩)
