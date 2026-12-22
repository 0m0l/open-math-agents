import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R2

/- Full tangent spanning at the dimension count for 7, 8, 9 and 10 slices.
Ordinary and coupled augmented splits prove the finite seeds.
Width-two growth preserves the ceiling on each run between seeds.
The binary matrices are certificates for the borders, independent
of the induction trees. The growth argument is adapted from
Matt Dorman’s earlier five- and six-slice constructions. -/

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

namespace ExtendedSeeds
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
lemma p2 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U p1))) (V (U p1))
lemma p3 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V p2)) (V p2)
lemma p4 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma p5 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma p6 : Aug 2 2 4 1 2 3 0 := Y 3 0 1 (U p4) (U p5)
lemma p7 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 p3 p6
lemma p8 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma p9 : Aug 2 2 2 1 0 1 1 := Y 1 0 1 (U p1) (U p8)
lemma p10 : Aug 2 2 4 1 1 2 1 := Z 1 0 1 p2 p9
lemma p11 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma p12 : Aug 1 2 4 1 1 0 1 := matrix_leaf (by decide)
lemma p13 : Aug 2 2 4 1 1 3 1 := X 1 0 1 p11 p12
lemma p14 : Aug 2 2 8 2 3 4 0 := Z 0 1 1 (U p10) p13
lemma p15 : Aug 2 4 8 3 9 3 0 := Y 3 1 2 (U p7) p14
lemma p16 : Aug 2 8 8 6 18 0 0 := Y 0 3 3 p15 p15
lemma p17 : Aug 4 8 8 12 12 0 0 := X 12 6 6 p16 p16
lemma p18 : Aug 8 8 8 24 0 0 0 := X 0 12 12 p17 p17
lemma p19 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma p20 : Aug 2 2 9 0 6 12 0 := X 6 0 0 p19 p19
lemma p21 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U p1)) (U p9)
lemma p22 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 p2 p21
lemma p23 : Aug 2 2 9 2 3 4 0 := Z 0 1 1 p10 p22
lemma p24 : Aug 2 4 9 2 15 4 0 := Y 4 0 2 (U p20) p23
lemma p25 : Aug 2 4 9 4 6 2 0 := Y 2 2 2 p23 p23
lemma p26 : Aug 2 8 9 6 21 0 0 := Y 0 2 4 p24 p25
lemma p27 : Aug 4 8 9 12 15 0 0 := X 15 6 6 p26 p26
lemma p28 : Aug 1 3 9 0 9 6 0 := matrix_leaf (by decide)
lemma p29 : Aug 2 3 9 0 9 12 0 := X 9 0 0 p28 p28
lemma p30 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma p31 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma p32 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma p33 : Aug 2 2 3 1 0 2 1 := Y 2 0 1 (U p31) (U p32)
lemma p34 : Aug 2 3 4 1 3 1 2 := Z 2 0 1 (V p30) (V p33)
lemma p35 : Aug 2 3 3 2 0 1 1 := Y 1 1 1 (U p32) p33
lemma p36 : Aug 2 3 5 2 3 1 1 := Z 1 0 2 (V p30) p35
lemma p37 : Aug 2 3 9 3 6 2 0 := Z 0 1 2 p34 p36
lemma p38 : Aug 3 4 9 3 14 6 0 := Y 6 0 3 (U p29) (U p37)
lemma p39 : Aug 3 4 9 6 4 3 0 := Y 3 3 3 (U p37) (U p37)
lemma p40 : Aug 3 8 9 9 18 0 0 := Y 0 3 6 p38 p39
lemma p41 : Aug 5 8 9 15 12 0 0 := X 12 6 9 p26 p40
lemma p42 : Aug 8 9 9 27 0 0 0 := Y 0 12 15 (U p27) (U p41)
lemma p43 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma p44 : Aug 2 2 2 0 0 2 2 := X 0 0 0 p43 (V p43)
lemma p45 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 p44 p21
lemma p46 : Aug 1 2 5 0 4 1 1 := matrix_leaf (by decide)
lemma p47 : Aug 1 2 5 1 3 1 0 := matrix_leaf (by decide)
lemma p48 : Aug 2 2 5 1 2 3 1 := Y 3 0 1 (U p46) (U p47)
lemma p49 : Aug 2 2 10 2 3 6 0 := Z 0 1 1 p45 p48
lemma p50 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma p51 : Aug 2 2 10 2 2 6 0 := Z 0 1 1 p45 p45
lemma p52 : Aug 2 3 10 2 8 6 0 := Y 6 0 2 (U p50) p51
lemma p53 : Aug 2 5 10 4 11 4 0 := Y 4 2 2 p49 p52
lemma p54 : Aug 1 2 10 1 7 2 0 := matrix_leaf (by decide)
lemma p55 : Aug 2 2 10 2 4 6 0 := Y 6 1 1 (U p54) (U p54)
lemma p56 : Aug 2 5 10 4 12 4 0 := Y 4 2 2 p55 p52
lemma p57 : Aug 2 10 10 8 23 0 0 := Y 0 4 4 p53 p56
lemma p58 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma p59 : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U p58) (U p4)
lemma p60 : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V p2) (U p6)
lemma p61 : Aug 2 2 10 1 6 8 0 := Z 0 0 1 p59 p60
lemma p62 : Aug 2 2 10 2 3 5 0 := Z 0 1 1 p45 p22
lemma p63 : Aug 2 4 10 3 11 4 0 := Y 4 1 2 (U p61) p62
lemma p64 : Aug 2 6 10 4 19 3 0 := Y 3 1 3 (U p61) p63
lemma p65 : Aug 4 6 10 8 15 6 0 := X 15 4 4 p64 p64
lemma p66 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U p1)) p2
lemma p67 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 p44 p66
lemma p68 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma p69 : Aug 2 2 5 2 0 3 0 := Y 3 1 1 (U p68) (U p68)
lemma p70 : Aug 2 2 10 2 1 7 0 := Z 0 0 2 p67 p69
lemma p71 : Aug 2 4 10 3 7 6 0 := Y 6 1 2 p61 p70
lemma p72 : Aug 2 6 10 4 13 5 0 := Y 5 1 3 p61 p71
lemma p73 : Aug 2 4 10 4 10 1 0 := Y 1 2 2 (U p62) (U p62)
lemma p74 : Aug 2 2 10 1 7 7 0 := Z 0 0 1 p3 p60
lemma p75 : Aug 2 4 10 3 9 5 0 := Y 5 1 2 p74 p51
lemma p76 : Aug 2 2 10 2 4 4 0 := Z 0 1 1 p22 p22
lemma p77 : Aug 2 4 10 4 8 2 0 := Y 2 2 2 p76 p76
lemma p78 : Aug 4 4 10 7 5 7 0 := X 5 3 4 p75 p77
lemma p79 : Aug 4 6 10 11 6 3 0 := Y 3 4 7 (U p73) p78
lemma p80 : Aug 6 6 10 15 2 8 0 := X 2 4 11 p72 p79
lemma p81 : Aug 6 10 10 23 8 0 0 := Y 0 8 15 (U p65) p80
lemma p82 : Aug 8 10 10 31 0 0 0 := X 0 8 23 p57 p81
lemma p83 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma p84 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma p85 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma p86 : Aug 2 2 3 0 0 3 2 := X 0 0 0 p84 p85
lemma p87 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 p44 p2
lemma p88 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 p86 p87
lemma p89 : Aug 2 3 7 0 5 6 2 := Y 6 0 0 (U p83) p88
lemma p90 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U p31) p33
lemma p91 : Aug 2 3 7 2 3 3 1 := Z 1 1 1 p90 p34
lemma p92 : Aug 3 4 7 2 9 3 3 := Y 3 0 2 (U p89) (U p91)
lemma p93 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma p94 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
lemma p95 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma p96 : Aug 2 2 8 1 0 7 1 := Y 7 0 1 (U p94) (U p95)
lemma p97 : Aug 2 3 8 1 4 7 1 := Y 7 0 1 (U p93) p96
lemma p98 : Aug 2 2 4 1 0 3 1 := Y 3 0 1 (U p58) (U p5)
lemma p99 : Aug 2 3 4 1 0 3 2 := Y 3 0 1 (U p58) p98
lemma p100 : Aug 2 3 8 2 3 4 1 := Z 1 1 1 p99 p34
lemma p101 : Aug 3 4 8 3 11 2 2 := Y 2 1 2 (U p97) (U p100)
lemma p102 : Aug 3 4 15 5 20 5 0 := Z 0 2 3 p92 p101
lemma p103 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 p86 p10
lemma p104 : Aug 2 4 7 2 2 4 2 := Y 4 1 1 p103 p103
lemma p105 : Aug 4 4 7 4 0 8 4 := X 0 2 2 p104 p104
lemma p106 : Aug 2 2 8 0 2 6 2 := Z 2 0 0 p87 p87
lemma p107 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 p87 p10
lemma p108 : Aug 2 4 8 1 4 5 3 := Y 5 0 1 p106 p107
lemma p109 : Aug 2 2 8 1 1 6 1 := Z 1 0 1 p87 p98
lemma p110 : Aug 2 2 4 2 0 2 0 := Y 2 1 1 (U p5) (U p5)
lemma p111 : Aug 2 2 8 2 1 5 0 := Z 0 0 2 p87 p110
lemma p112 : Aug 2 4 8 3 2 4 1 := Y 4 1 2 p109 p111
lemma p113 : Aug 4 4 8 4 1 9 4 := X 1 1 3 p108 p112
lemma p114 : Aug 4 4 15 8 1 17 0 := Z 0 4 4 p105 p113
lemma p115 : Aug 4 7 15 13 6 12 0 := Y 12 5 8 (U p102) p114
lemma p116 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma p117 : Aug 2 2 3 0 2 4 0 := X 2 0 0 p116 p116
lemma p118 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U p43)) p30
lemma p119 : Aug 2 2 7 0 5 9 0 := Z 0 0 0 p117 p118
lemma p120 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma p121 : Aug 2 2 8 0 6 10 0 := X 6 0 0 p120 p120
lemma p122 : Aug 2 2 15 0 11 19 0 := Z 0 0 0 p119 p121
lemma p123 : Aug 2 4 15 0 22 19 0 := Y 19 0 0 p122 p122
lemma p124 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 p66 p10
lemma p125 : Aug 2 2 15 2 4 9 0 := Z 0 1 1 p124 p107
lemma p126 : Aug 2 4 15 4 18 2 0 := Y 2 2 2 (U p125) (U p125)
lemma p127 : Aug 4 4 15 4 18 21 0 := X 18 0 4 p123 p126
lemma p128 : Aug 4 8 15 12 19 13 0 := Y 13 4 8 p127 p114
lemma p129 : Aug 4 15 15 25 25 0 0 := Y 0 13 12 p115 p128
lemma p130 : Aug 8 15 15 50 0 0 0 := X 0 25 25 p129 p129
lemma p131 : Aug 1 2 16 0 16 8 0 := matrix_leaf (by decide)
lemma p132 : Aug 1 2 16 1 15 0 0 := matrix_leaf (by decide)
lemma p133 : Aug 2 2 16 1 8 15 0 := Y 15 0 1 (U p131) (U p132)
lemma p134 : Aug 2 4 16 2 16 14 0 := Y 14 1 1 p133 p133
lemma p135 : Aug 2 2 16 2 0 14 0 := Y 14 1 1 (U p132) (U p132)
lemma p136 : Aug 2 4 16 3 8 13 0 := Y 13 1 2 p133 p135
lemma p137 : Aug 2 8 16 5 24 11 0 := Y 11 2 3 p134 p136
lemma p138 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 p2 p2
lemma p139 : Aug 2 2 8 1 3 4 1 := Z 1 0 1 p138 p10
lemma p140 : Aug 2 2 16 2 5 9 0 := Z 0 1 1 p107 p139
lemma p141 : Aug 2 4 16 4 10 7 0 := Y 7 2 2 p140 p140
lemma p142 : Aug 1 2 4 0 2 0 2 := matrix_leaf (by decide)
lemma p143 : Aug 2 2 4 0 2 3 2 := X 2 0 0 p142 p11
lemma p144 : Aug 2 2 8 1 3 5 1 := Z 1 0 1 p143 p10
lemma p145 : Aug 2 2 16 2 6 9 0 := Z 0 1 1 p139 p144
lemma p146 : Aug 2 4 16 4 11 7 0 := Y 7 2 2 p140 p145
lemma p147 : Aug 2 8 16 8 21 3 0 := Y 3 4 4 p141 p146
lemma p148 : Aug 4 8 16 13 16 14 0 := X 16 5 8 p137 p147
lemma p149 : Aug 1 4 16 0 16 12 0 := matrix_leaf (by decide)
lemma p150 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V p86) (V p30)
lemma p151 : Aug 2 3 8 1 6 3 2 := Z 2 0 1 p150 p34
lemma p152 : Aug 2 3 8 2 6 2 1 := Z 1 1 1 p34 p34
lemma p153 : Aug 2 3 16 3 12 5 0 := Z 0 1 2 p151 p152
lemma p154 : Aug 3 4 16 6 10 9 0 := Y 9 3 3 (U p153) (U p153)
lemma p155 : Aug 4 4 16 6 10 21 0 := X 10 0 6 p149 p154
lemma p156 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma p157 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma p158 : Aug 2 2 4 0 0 4 2 := X 0 0 0 p156 p157
lemma p159 : Aug 2 2 8 0 1 7 2 := Z 2 0 0 p158 p87
lemma p160 : Aug 2 4 8 1 2 6 3 := Y 6 0 1 p159 p109
lemma p161 : Aug 4 4 8 2 1 12 6 := X 1 1 1 p160 p160
lemma p162 : Aug 2 4 8 2 4 4 2 := Y 4 1 1 p107 p107
lemma p163 : Aug 2 4 8 4 2 3 0 := Y 3 2 2 p111 p111
lemma p164 : Aug 4 4 8 6 0 7 2 := X 0 2 4 p162 p163
lemma p165 : Aug 4 4 16 8 1 19 0 := Z 0 2 6 p161 p164
lemma p166 : Aug 4 8 16 14 11 13 0 := Y 13 6 8 p155 p165
lemma p167 : Aug 4 16 16 27 27 0 0 := Y 0 13 14 p148 p166
lemma p168 : Aug 8 16 16 54 0 0 0 := X 0 27 27 p167 p167
lemma p169 : Aug 1 4 33 0 76 14 0 := matrix_leaf (by decide)
lemma p170 : Aug 1 6 16 0 12 14 0 := matrix_leaf (by decide)
lemma p171 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p30) (V p30)
lemma p172 : Aug 2 3 8 0 12 0 3 := Z 3 0 0 p171 p171
lemma p173 : Aug 2 3 8 1 9 1 2 := Z 2 0 1 p171 p34
lemma p174 : Aug 2 3 16 1 21 1 2 := Z 2 0 1 p172 p173
lemma p175 : Aug 1 2 16 0 8 12 0 := matrix_leaf (by decide)
lemma p176 : Aug 2 2 16 2 6 8 0 := Z 0 1 1 p139 p139
lemma p177 : Aug 2 3 16 2 20 6 0 := Y 6 0 2 (U p175) (U p176)
lemma p178 : Aug 3 4 16 3 7 19 2 := Y 19 1 2 (U p174) (U p177)
lemma p179 : Aug 3 6 16 4 8 18 4 := Y 18 1 3 (U p174) p178
lemma p180 : Aug 4 6 16 4 8 32 4 := X 8 0 4 p170 p179
lemma p181 : Aug 1 2 17 0 6 14 0 := matrix_leaf (by decide)
lemma p182 : Aug 2 2 17 0 6 28 0 := X 6 0 0 p181 p181
lemma p183 : Aug 2 2 9 1 3 5 1 := Z 1 0 1 p87 p22
lemma p184 : Aug 2 2 17 1 5 11 1 := Z 1 0 1 p106 p183
lemma p185 : Aug 2 4 17 1 39 5 1 := Y 5 0 1 (U p182) (U p184)
lemma p186 : Aug 1 4 17 0 4 16 0 := matrix_leaf (by decide)
lemma p187 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p31)) (V p30)
lemma p188 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V p30) p187
lemma p189 : Aug 2 3 9 0 12 1 3 := Z 3 0 0 p171 p188
lemma p190 : Aug 2 3 17 0 24 1 3 := Z 3 0 0 p172 p189
lemma p191 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U p32) (U p32)
lemma p192 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U p32) p191
lemma p193 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V p30) p192
lemma p194 : Aug 2 3 9 3 9 0 0 := Z 0 0 3 p171 p193
lemma p195 : Aug 2 3 17 3 21 0 0 := Z 0 0 3 p172 p194
lemma p196 : Aug 3 4 17 3 1 21 3 := Y 21 0 3 (U p190) (U p195)
lemma p197 : Aug 4 4 17 3 1 37 3 := X 1 0 3 p186 p196
lemma p198 : Aug 4 6 17 4 6 36 4 := Y 36 1 3 (U p185) p197
lemma p199 : Aug 4 6 33 8 14 68 0 := Z 0 4 4 p180 p198
lemma p200 : Aug 4 7 33 8 28 68 0 := Y 68 0 8 (U p169) p199
lemma p201 : Aug 1 4 16 0 4 15 0 := matrix_leaf (by decide)
lemma p202 : Aug 3 4 16 2 2 20 4 := Y 20 1 1 (U p174) (U p174)
lemma p203 : Aug 4 4 16 2 2 35 4 := X 2 0 2 p201 p202
lemma p204 : Aug 1 2 16 0 2 15 0 := matrix_leaf (by decide)
lemma p205 : Aug 2 4 16 1 36 1 2 := Y 1 0 1 (U p204) p174
lemma p206 : Aug 2 4 4 0 10 0 3 := Y 0 0 0 (U p157) p171
lemma p207 : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U p118)) (V (U p6))
lemma p208 : Aug 2 4 8 1 18 0 2 := Z 2 0 1 p206 p207
lemma p209 : Aug 1 2 8 0 2 7 0 := matrix_leaf (by decide)
lemma p210 : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V p30) (V p191)
lemma p211 : Aug 2 3 8 2 9 0 1 := Z 1 0 2 p171 p210
lemma p212 : Aug 2 4 8 2 16 0 1 := Y 0 0 2 (U p209) p211
lemma p213 : Aug 2 4 16 3 34 0 0 := Z 0 1 2 p208 p212
lemma p214 : Aug 4 4 16 4 1 33 2 := Y 33 1 3 (U p205) (U p213)
lemma p215 : Aug 4 8 16 6 3 31 6 := Y 31 2 4 p203 p214
lemma p216 : Aug 1 4 4 0 0 0 4 := matrix_leaf (by decide)
lemma p217 : Aug 3 4 4 0 0 6 6 := Y 6 0 0 (U p171) (U p171)
lemma p218 : Aug 4 4 4 0 0 6 10 := X 0 0 0 p216 p217
lemma p219 : Aug 2 4 4 0 6 0 5 := Y 0 0 0 (U p156) p171
lemma p220 : Aug 2 4 4 0 6 1 4 := Y 1 0 0 (U p87) (U p87)
lemma p221 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U p219) (U p220)
lemma p222 : Aug 4 4 8 0 1 19 6 := Z 6 0 0 (V p218) (V p221)
lemma p223 : Aug 1 4 9 0 4 8 0 := matrix_leaf (by decide)
lemma p224 : Aug 3 4 9 3 1 9 3 := Y 9 0 3 (U p189) (U p194)
lemma p225 : Aug 4 4 9 3 1 17 3 := X 1 0 3 p223 p224
lemma p226 : Aug 4 4 17 3 2 36 3 := Z 3 0 3 p222 p225
lemma p227 : Aug 4 8 17 6 4 33 6 := Y 33 3 3 p226 p226
lemma p228 : Aug 4 8 33 12 7 64 0 := Z 0 6 6 p215 p227
lemma p229 : Aug 4 15 33 20 35 56 0 := Y 56 8 12 p200 p228
lemma p230 : Aug 2 4 16 4 18 3 0 := Y 3 2 2 (U p140) (U p140)
lemma p231 : Aug 2 2 4 0 2 6 0 := X 2 0 0 p11 p11
lemma p232 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U p59)) (V (U p231))
lemma p233 : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U p206)) (V (U p232))
lemma p234 : Aug 4 4 8 0 1 11 10 := Z 10 0 0 p218 p233
lemma p235 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma p236 : Aug 2 4 4 2 8 0 0 := X 8 1 1 p235 p235
lemma p237 : Aug 4 4 4 2 0 3 8 := Z 8 0 2 (V (U p206)) (V (U p236))
lemma p238 : Aug 4 4 8 2 0 9 8 := Z 8 0 2 p218 p237
lemma p239 : Aug 4 4 16 2 1 20 8 := Z 8 0 2 p234 p238
lemma p240 : Aug 4 6 16 6 4 16 8 := Y 16 4 2 (U p230) p239
lemma p241 : Aug 2 2 8 0 3 5 2 := Z 2 0 0 p87 p138
lemma p242 : Aug 2 2 17 1 6 10 1 := Z 1 0 1 p241 p183
lemma p243 : Aug 2 2 17 2 5 10 0 := Z 0 1 1 p107 p183
lemma p244 : Aug 2 4 17 3 20 4 1 := Y 4 1 2 (U p242) (U p243)
lemma p245 : Aug 3 4 4 3 7 0 0 := X 7 1 2 p235 p236
lemma p246 : Aug 4 4 5 3 0 3 7 := Z 7 0 3 (V (U p206)) (V (U p245))
lemma p247 : Aug 4 4 9 3 0 9 7 := Z 7 0 3 p218 p246
lemma p248 : Aug 4 4 17 5 0 18 5 := Z 5 2 3 p238 p247
lemma p249 : Aug 4 6 17 8 4 15 6 := Y 15 3 5 (U p244) p248
lemma p250 : Aug 4 6 33 14 8 31 0 := Z 0 6 8 p240 p249
lemma p251 : Aug 4 4 16 0 2 22 10 := Z 10 0 0 p234 p234
lemma p252 : Aug 1 2 8 0 0 0 2 := matrix_leaf (by decide)
lemma p253 : Aug 2 4 8 0 12 0 5 := Y 0 0 0 (U p252) p172
lemma p254 : Aug 2 3 8 1 3 5 2 := Z 2 0 1 p150 p99
lemma p255 : Aug 3 4 8 2 10 2 4 := Y 2 1 1 (U p254) (U p254)
lemma p256 : Aug 4 5 8 2 2 10 9 := Y 10 0 2 (U p253) (U p255)
lemma p257 : Aug 2 3 4 3 0 1 0 := Y 1 1 2 (U p5) p110
lemma p258 : Aug 3 4 4 3 3 0 3 := Y 0 0 3 (U p150) (U p257)
lemma p259 : Aug 4 4 5 3 0 8 3 := Z 3 0 3 (V (U p219)) (V (U p258))
lemma p260 : Aug 2 2 2 0 0 0 4 := X 0 0 0 p43 p43
lemma p261 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V p260) p30
lemma p262 : Aug 2 4 5 0 6 7 0 := Y 7 0 0 p261 p261
lemma p263 : Aug 2 2 5 2 1 2 0 := Z 0 1 1 p9 p21
lemma p264 : Aug 2 4 5 4 2 0 0 := Y 0 2 2 p263 p263
lemma p265 : Aug 4 4 5 4 2 7 0 := X 2 0 4 p262 p264
lemma p266 : Aug 4 5 8 7 2 3 4 := Z 4 3 4 (V p259) (V p265)
lemma p267 : Aug 4 5 16 9 4 13 2 := Z 2 2 7 p256 p266
lemma p268 : Aug 4 9 16 9 6 13 12 := Y 13 0 9 p251 p267
lemma p269 : Aug 3 4 4 1 9 1 2 := X 9 1 0 p235 p232
lemma p270 : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U p206)) (V (U p269))
lemma p271 : Aug 4 4 9 1 1 11 9 := Z 9 0 1 p218 p270
lemma p272 : Aug 4 4 17 1 2 22 9 := Z 9 0 1 p234 p271
lemma p273 : Aug 3 4 8 4 8 1 2 := Y 1 2 2 (U p100) (U p100)
lemma p274 : Aug 4 5 8 4 1 8 7 := Y 8 0 4 (U p253) (U p273)
lemma p275 : Aug 2 4 5 3 2 1 1 := Y 1 1 2 p45 p263
lemma p276 : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
lemma p277 : Aug 2 2 5 0 2 3 2 := Z 2 0 0 p2 p66
lemma p278 : Aug 2 4 5 1 4 2 3 := Y 2 0 1 p277 p22
lemma p279 : Aug 3 4 5 1 4 2 6 := X 4 0 1 p276 p278
lemma p280 : Aug 4 5 5 4 3 1 7 := Y 1 3 1 (U p275) (U p279)
lemma p281 : Aug 4 5 9 7 3 4 4 := Z 4 3 4 (V p259) p280
lemma p282 : Aug 4 5 17 11 4 12 0 := Z 0 4 7 p274 p281
lemma p283 : Aug 4 9 17 12 6 11 9 := Y 11 1 11 p272 p282
lemma p284 : Aug 4 9 33 21 12 24 0 := Z 0 9 12 p268 p283
lemma p285 : Aug 4 15 33 35 20 10 0 := Y 10 14 21 p250 p284
lemma p286 : Aug 8 15 33 55 0 66 0 := X 0 20 35 p229 p285
lemma p287 : Aug 4 9 33 12 21 64 0 := Y 64 0 12 (U p169) p228
lemma p288 : Aug 4 18 33 24 42 52 0 := Y 52 12 12 p287 p287
lemma p289 : Aug 4 18 33 42 24 3 0 := Y 3 21 21 p284 p284
lemma p290 : Aug 8 18 33 66 0 55 0 := X 0 24 42 p288 p289
lemma p291 : Aug 8 33 33 121 0 0 0 := Y 0 55 66 p286 p290
lemma p292 : M 1 2 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma p293 : M 2 2 1 0 0 0 2 1 1 0 0 := R (by decide)
lemma p294 : M 2 2 1 0 0 0 2 1 1 0 1 := R (by decide)
lemma p295 : M 2 2 2 0 0 0 2 1 1 0 0 := K 2 0 0 p293 p294
lemma p296 : M 3 2 2 0 0 0 2 1 0 0 0 := I 0 0 0 p292 p295
lemma p297 : M 1 2 2 0 0 0 0 1 0 2 0 := P (by decide)
lemma p298 : M 3 2 2 0 0 0 4 1 0 2 0 := I 0 0 0 p297 (N 1 1 2 0 p260)
lemma p299 : M 3 4 2 0 0 0 6 1 0 0 0 := J 0 0 0 p296 p298
lemma p300 : M 3 1 2 0 0 0 2 1 0 0 2 := Q (by decide)
lemma p301 : M 1 3 2 0 3 0 1 1 0 1 2 := P (by decide)
lemma p302 : M 3 3 2 0 3 0 4 1 0 1 2 := I 3 0 0 p301 (N 1 1 1 2 (V p30))
lemma p303 : M 3 4 2 0 3 0 6 1 0 0 2 := J 0 0 0 p300 p302
lemma p304 : M 3 4 4 0 3 0 6 1 0 0 0 := K 6 0 0 p299 p303
lemma p305 : M 2 2 1 0 0 0 2 1 3 0 0 := R (by decide)
lemma p306 : M 2 2 1 0 0 0 2 1 3 0 1 := R (by decide)
lemma p307 : M 2 2 2 0 0 0 2 1 3 0 0 := K 2 0 0 p305 p306
lemma p308 : M 2 2 4 1 0 1 1 1 3 0 0 := K 1 0 1 p307 (N 1 3 0 2 p9)
lemma p309 : M 2 4 4 1 2 1 3 1 3 0 0 := J 1 1 0 p308 (N 1 3 2 0 p138)
lemma p310 : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma p311 : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma p312 : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 p310 p311
lemma p313 : M 2 2 4 1 0 1 1 1 5 0 0 := K 1 0 1 p312 (N 1 5 0 2 p9)
lemma p314 : M 2 4 4 1 2 1 3 1 5 0 0 := J 1 1 0 p313 (N 1 5 2 0 p138)
lemma p315 : M 4 4 4 2 1 2 6 1 3 0 0 := I 1 1 1 p309 p314
lemma p316 : M 7 4 4 2 1 2 12 1 0 0 0 := I 1 0 2 p304 p315
lemma p317 : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma p318 : M 3 2 2 0 0 2 2 1 0 0 4 := I 0 0 0 p317 (N 1 1 0 4 p44)
lemma p319 : M 3 4 2 1 1 1 3 1 0 0 4 := J 1 0 1 p318 (N 1 0 2 4 (U (V p21)))
lemma p320 : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma p321 : M 3 2 2 0 0 0 4 1 0 0 6 := I 0 0 0 p320 (N 1 1 0 6 p260)
lemma p322 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma p323 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U p322)) p260
lemma p324 : M 3 4 2 0 4 0 4 1 0 0 6 := J 0 0 0 p321 (N 1 0 2 6 (U (V p323)))
lemma p325 : M 3 4 4 1 5 1 3 1 0 0 4 := K 3 1 0 p319 p324
lemma p326 : M 7 4 4 1 5 1 13 1 0 0 4 := I 5 1 0 p325 (N 1 3 0 4 (U p218))
lemma p327 : M 7 4 8 3 6 3 11 1 0 0 0 := K 11 2 1 p316 p326
lemma p328 : M 1 4 4 0 8 0 0 1 0 4 0 := P (by decide)
lemma p329 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V p3) (V (U p118))
lemma p330 : M 3 4 4 0 8 1 3 1 0 4 0 := I 8 0 0 p328 (N 1 1 4 0 p329)
lemma p331 : Aug 2 4 4 1 2 2 3 := Y 2 1 0 p10 p87
lemma p332 : Aug 4 4 4 2 1 4 6 := X 1 1 1 p331 p331
lemma p333 : M 7 4 4 2 6 2 7 1 0 4 0 := I 6 0 2 p330 (N 1 3 4 0 (U (V p332)))
lemma p334 : Aug 3 4 4 1 9 0 3 := X 9 1 0 p235 p206
lemma p335 : Aug 4 4 7 1 1 8 9 := Z 9 1 0 (V (U p334)) p233
lemma p336 : M 7 4 8 3 15 3 6 1 0 4 0 := K 6 2 1 p333 (N 1 0 4 4 (U (V p335)))
lemma p337 : M 7 8 8 6 21 0 17 1 0 0 0 := J 0 3 3 p327 p336
lemma p338 : M 2 2 1 0 0 0 2 1 7 0 0 := R (by decide)
lemma p339 : M 2 2 1 0 0 0 2 1 7 0 1 := R (by decide)
lemma p340 : M 2 2 2 0 0 0 2 1 7 0 0 := K 2 0 0 p338 p339
lemma p341 : M 2 2 4 0 2 0 2 1 7 0 0 := K 2 0 0 p340 (N 1 7 0 2 (U p44))
lemma p342 : M 2 4 4 0 6 0 4 1 7 0 0 := J 0 0 0 p341 (N 1 7 2 0 (U p158))
lemma p343 : M 1 2 2 0 2 0 0 1 9 0 0 := P (by decide)
lemma p344 : M 1 2 2 0 2 0 0 1 10 0 0 := P (by decide)
lemma p345 : M 2 2 2 0 2 0 0 1 9 0 0 := I 2 0 0 p343 p344
lemma p346 : M 2 2 4 0 4 2 0 1 9 0 0 := K 0 0 0 p345 (N 1 9 0 2 (V (U p44)))
lemma p347 : M 2 4 4 0 6 2 2 1 9 0 0 := J 2 0 0 p346 (N 1 9 2 0 p138)
lemma p348 : M 4 4 4 0 6 2 6 1 7 0 0 := I 6 0 0 p342 p347
lemma p349 : M 4 4 8 0 16 2 6 1 7 0 0 := K 6 0 0 p348 (N 1 7 0 4 (U (V p218)))
lemma p350 : M 4 8 8 2 25 0 14 1 7 0 0 := J 0 0 2 p349 (N 1 7 4 0 (U p238))
lemma p351 : M 2 2 1 0 0 0 2 1 11 0 0 := R (by decide)
lemma p352 : M 2 2 1 0 0 0 2 1 11 0 1 := R (by decide)
lemma p353 : M 2 2 2 0 0 0 2 1 11 0 0 := K 2 0 0 p351 p352
lemma p354 : M 2 2 4 0 2 0 2 1 11 0 0 := K 2 0 0 p353 (N 1 11 0 2 (U p44))
lemma p355 : M 2 4 4 0 6 0 4 1 11 0 0 := J 0 0 0 p354 (N 1 11 2 0 (U p158))
lemma p356 : M 1 2 2 0 2 0 0 1 13 0 0 := P (by decide)
lemma p357 : M 1 2 2 0 2 0 0 1 14 0 0 := P (by decide)
lemma p358 : M 2 2 2 0 2 0 0 1 13 0 0 := I 2 0 0 p356 p357
lemma p359 : M 2 2 4 0 4 2 0 1 13 0 0 := K 0 0 0 p358 (N 1 13 0 2 (V (U p44)))
lemma p360 : M 2 4 4 0 6 2 2 1 13 0 0 := J 2 0 0 p359 (N 1 13 2 0 p138)
lemma p361 : M 4 4 4 0 6 2 6 1 11 0 0 := I 6 0 0 p355 p360
lemma p362 : Aug 2 4 4 0 4 2 4 := Y 2 0 0 p138 p138
lemma p363 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 p10 p10
lemma p364 : Aug 4 4 4 2 2 4 5 := X 2 0 2 p362 (V p363)
lemma p365 : M 4 4 8 2 11 4 4 1 11 0 0 := K 4 0 2 p361 (N 1 11 0 4 (U (V p364)))
lemma p366 : Aug 4 4 4 2 1 5 5 := X 1 1 1 (V p331) p331
lemma p367 : Aug 4 4 8 4 2 10 3 := Z 3 2 2 p366 p366
lemma p368 : M 4 8 8 6 21 0 7 1 11 0 0 := J 0 2 4 p365 (N 1 11 4 0 (U p367))
lemma p369 : M 8 8 8 8 19 0 21 1 7 0 0 := I 19 2 6 p350 p368
lemma p370 : M 15 8 8 14 13 0 38 1 0 0 0 := I 13 6 8 p337 p369
lemma p371 : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma p372 : M 3 2 2 0 0 0 4 1 0 0 8 := I 0 0 0 p371 (N 1 1 0 8 p260)
lemma p373 : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma p374 : M 3 2 2 0 0 0 4 1 0 0 10 := I 0 0 0 p373 (N 1 1 0 10 p260)
lemma p375 : M 3 2 4 0 0 0 4 1 0 0 8 := K 4 0 0 p372 p374
lemma p376 : Aug 2 3 4 0 0 8 0 := Z 0 0 0 (V p323) (V p323)
lemma p377 : M 3 4 4 0 8 0 4 1 0 0 8 := J 0 0 0 p375 (N 1 0 2 8 (U p376))
lemma p378 : Aug 2 4 4 0 0 4 4 := Y 4 0 0 p158 p158
lemma p379 : Aug 4 4 4 0 0 8 8 := X 0 0 0 p378 p378
lemma p380 : M 7 4 4 0 8 0 12 1 0 0 8 := I 8 0 0 p377 (N 1 3 0 8 (U p379))
lemma p381 : M 1 2 2 0 0 0 0 1 0 0 12 := P (by decide)
lemma p382 : M 3 2 2 0 0 2 2 1 0 0 12 := I 0 0 0 p381 (N 1 1 0 12 p44)
lemma p383 : M 3 4 2 1 1 1 3 1 0 0 12 := J 1 0 1 p382 (N 1 0 2 12 (U (V p21)))
lemma p384 : M 1 2 2 0 0 0 0 1 0 0 14 := P (by decide)
lemma p385 : M 3 2 2 0 0 0 4 1 0 0 14 := I 0 0 0 p384 (N 1 1 0 14 p260)
lemma p386 : M 3 4 2 0 4 0 4 1 0 0 14 := J 0 0 0 p385 (N 1 0 2 14 (U (V p323)))
lemma p387 : M 3 4 4 1 5 1 3 1 0 0 12 := K 3 1 0 p383 p386
lemma p388 : M 7 4 4 3 3 2 9 1 0 0 12 := I 3 1 2 p387 (N 1 3 0 12 (U p332))
lemma p389 : M 7 4 8 3 11 2 9 1 0 0 8 := K 9 0 3 p380 p388
lemma p390 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma p391 : Aug 3 4 4 0 8 1 5 := X 8 0 0 p390 p329
lemma p392 : Aug 2 4 4 0 8 0 4 := Y 0 0 0 (U p158) (U p158)
lemma p393 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U p329)) (V (U p392))
lemma p394 : Aug 4 4 7 0 2 12 8 := Z 8 0 0 (V (U p391)) p393
lemma p395 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 (V p86) (V p86)
lemma p396 : Aug 3 4 4 0 8 0 6 := Y 0 0 0 (U p395) (U p395)
lemma p397 : Aug 4 4 7 2 1 10 6 := Z 6 0 2 (V (U p396)) p332
lemma p398 : Aug 4 7 8 2 3 14 10 := Z 10 0 2 (V p394) (V p397)
lemma p399 : M 7 8 8 5 25 0 19 1 0 0 8 := J 0 3 2 p389 (N 1 0 4 8 (U p398))
lemma p400 : Aug 2 4 4 0 2 3 4 := Y 3 0 0 p87 p87
lemma p401 : Aug 2 4 4 2 0 2 2 := Y 2 1 1 p98 p98
lemma p402 : Aug 4 4 4 2 0 5 6 := X 0 0 2 p400 p401
lemma p403 : Aug 4 4 4 0 2 7 7 := X 2 0 0 (V p400) p400
lemma p404 : Aug 4 4 8 2 3 12 5 := Z 5 0 2 p403 p366
lemma p405 : Aug 4 8 8 4 4 10 11 := Y 10 2 2 p161 p404
lemma p406 : Aug 8 8 8 8 0 20 22 := X 0 4 4 p405 p405
lemma p407 : M 15 8 8 13 17 0 39 1 0 0 8 := I 17 5 8 p399 (N 1 7 0 8 (U (V p406)))
lemma p408 : M 15 8 16 27 30 0 25 1 0 0 0 := K 25 14 13 p370 p407
lemma p409 : M 2 2 1 0 0 0 2 1 15 0 0 := R (by decide)
lemma p410 : M 2 2 1 0 0 0 2 1 15 0 1 := R (by decide)
lemma p411 : M 2 2 2 0 0 0 2 1 15 0 0 := K 2 0 0 p409 p410
lemma p412 : M 2 2 4 0 2 0 2 1 15 0 0 := K 2 0 0 p411 (N 1 15 0 2 (U p44))
lemma p413 : M 2 4 4 0 6 0 4 1 15 0 0 := J 0 0 0 p412 (N 1 15 2 0 (U p158))
lemma p414 : M 2 4 8 0 14 0 4 1 15 0 0 := K 4 0 0 p413 (N 1 15 0 4 p392)
lemma p415 : M 2 2 1 0 0 0 2 1 17 0 0 := R (by decide)
lemma p416 : M 2 2 1 0 0 0 2 1 17 0 1 := R (by decide)
lemma p417 : M 2 2 2 0 0 0 2 1 17 0 0 := K 2 0 0 p415 p416
lemma p418 : M 2 2 4 0 0 2 2 1 17 0 0 := K 2 0 0 p417 (N 1 17 0 2 p44)
lemma p419 : M 2 4 4 0 4 2 3 1 17 0 0 := J 2 0 0 p418 (N 1 17 2 0 (U p59))
lemma p420 : M 2 4 8 0 14 2 3 1 17 0 0 := K 3 0 0 p419 (N 1 17 0 4 p206)
lemma p421 : M 4 4 8 0 14 2 7 1 15 0 0 := I 14 0 0 p414 p420
lemma p422 : Aug 4 4 8 2 0 13 6 := Z 6 0 2 p379 p402
lemma p423 : M 4 8 8 2 27 0 13 1 15 0 0 := J 0 0 2 p421 (N 1 15 4 0 (U p422))
lemma p424 : M 2 2 1 0 0 0 2 1 19 0 0 := R (by decide)
lemma p425 : M 2 2 1 0 0 0 2 1 19 0 1 := R (by decide)
lemma p426 : M 2 2 2 0 0 0 2 1 19 0 0 := K 2 0 0 p424 p425
lemma p427 : M 2 2 4 0 2 0 2 1 19 0 0 := K 2 0 0 p426 (N 1 19 0 2 (U p44))
lemma p428 : M 2 4 4 0 6 0 4 1 19 0 0 := J 0 0 0 p427 (N 1 19 2 0 (U p158))
lemma p429 : M 2 4 8 0 14 0 4 1 19 0 0 := K 4 0 0 p428 (N 1 19 0 4 p392)
lemma p430 : M 2 2 1 0 0 0 2 1 21 0 0 := R (by decide)
lemma p431 : M 2 2 1 0 0 0 2 1 21 0 1 := R (by decide)
lemma p432 : M 2 2 2 0 0 0 2 1 21 0 0 := K 2 0 0 p430 p431
lemma p433 : M 2 2 4 0 0 2 2 1 21 0 0 := K 2 0 0 p432 (N 1 21 0 2 p44)
lemma p434 : M 2 4 4 0 4 2 3 1 21 0 0 := J 2 0 0 p433 (N 1 21 2 0 (U p59))
lemma p435 : M 2 4 8 0 14 2 3 1 21 0 0 := K 3 0 0 p434 (N 1 21 0 4 p206)
lemma p436 : M 4 4 8 0 14 2 7 1 19 0 0 := I 14 0 0 p429 p435
lemma p437 : M 4 8 8 2 27 0 13 1 19 0 0 := J 0 0 2 p436 (N 1 19 4 0 (U p422))
lemma p438 : M 8 8 8 4 25 0 26 1 15 0 0 := I 25 2 2 p423 p437
lemma p439 : M 8 8 16 12 45 0 18 1 15 0 0 := K 18 4 8 p438 (N 1 15 0 8 (U p406))
lemma p440 : M 2 2 1 0 0 0 2 1 23 0 0 := R (by decide)
lemma p441 : M 2 2 1 0 0 0 2 1 23 0 1 := R (by decide)
lemma p442 : M 2 2 2 0 0 0 2 1 23 0 0 := K 2 0 0 p440 p441
lemma p443 : M 2 2 4 0 2 0 2 1 23 0 0 := K 2 0 0 p442 (N 1 23 0 2 (U p44))
lemma p444 : M 2 4 4 0 6 0 4 1 23 0 0 := J 0 0 0 p443 (N 1 23 2 0 (U p158))
lemma p445 : M 2 4 8 0 14 0 4 1 23 0 0 := K 4 0 0 p444 (N 1 23 0 4 p392)
lemma p446 : M 2 2 1 0 0 0 2 1 25 0 0 := R (by decide)
lemma p447 : M 2 2 1 0 0 0 2 1 25 0 1 := R (by decide)
lemma p448 : M 2 2 2 0 0 0 2 1 25 0 0 := K 2 0 0 p446 p447
lemma p449 : M 2 2 4 0 0 2 2 1 25 0 0 := K 2 0 0 p448 (N 1 25 0 2 p44)
lemma p450 : M 2 4 4 0 4 2 3 1 25 0 0 := J 2 0 0 p449 (N 1 25 2 0 (U p59))
lemma p451 : M 2 4 8 0 14 2 3 1 25 0 0 := K 3 0 0 p450 (N 1 25 0 4 p206)
lemma p452 : M 4 4 8 0 14 2 7 1 23 0 0 := I 14 0 0 p445 p451
lemma p453 : M 4 8 8 2 27 0 13 1 23 0 0 := J 0 0 2 p452 (N 1 23 4 0 (U p422))
lemma p454 : M 2 2 1 0 0 0 2 1 27 0 0 := R (by decide)
lemma p455 : M 2 2 1 0 0 0 2 1 27 0 1 := R (by decide)
lemma p456 : M 2 2 2 0 0 0 2 1 27 0 0 := K 2 0 0 p454 p455
lemma p457 : M 2 2 4 0 2 0 2 1 27 0 0 := K 2 0 0 p456 (N 1 27 0 2 (U p44))
lemma p458 : M 2 4 4 0 6 0 4 1 27 0 0 := J 0 0 0 p457 (N 1 27 2 0 (U p158))
lemma p459 : M 2 4 8 0 14 0 4 1 27 0 0 := K 4 0 0 p458 (N 1 27 0 4 p392)
lemma p460 : M 2 2 1 0 0 0 2 1 29 0 0 := R (by decide)
lemma p461 : M 2 2 1 0 0 0 2 1 29 0 1 := R (by decide)
lemma p462 : M 2 2 2 0 0 0 2 1 29 0 0 := K 2 0 0 p460 p461
lemma p463 : M 2 2 4 0 0 2 2 1 29 0 0 := K 2 0 0 p462 (N 1 29 0 2 p44)
lemma p464 : M 2 4 4 0 4 2 3 1 29 0 0 := J 2 0 0 p463 (N 1 29 2 0 (U p59))
lemma p465 : M 2 4 8 0 14 2 3 1 29 0 0 := K 3 0 0 p464 (N 1 29 0 4 p206)
lemma p466 : M 4 4 8 0 14 2 7 1 27 0 0 := I 14 0 0 p459 p465
lemma p467 : M 4 8 8 2 27 0 13 1 27 0 0 := J 0 0 2 p466 (N 1 27 4 0 (U p422))
lemma p468 : M 8 8 8 4 25 0 26 1 23 0 0 := I 25 2 2 p453 p467
lemma p469 : M 8 8 16 12 45 0 18 1 23 0 0 := K 18 4 8 p468 (N 1 23 0 8 (U p406))
lemma p470 : M 16 8 16 24 33 0 36 1 15 0 0 := I 33 12 12 p439 p469
lemma p471 : M 31 8 16 51 6 0 61 1 0 0 0 := I 6 27 24 p408 p470
lemma p472 : M 1 2 2 0 0 0 0 1 0 0 16 := P (by decide)
lemma p473 : M 3 2 2 0 0 2 2 1 0 0 16 := I 0 0 0 p472 (N 1 1 0 16 p44)
lemma p474 : M 3 4 2 1 1 1 3 1 0 0 16 := J 1 0 1 p473 (N 1 0 2 16 (U (V p21)))
lemma p475 : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma p476 : M 3 2 2 0 0 0 4 1 0 0 18 := I 0 0 0 p475 (N 1 1 0 18 p260)
lemma p477 : M 3 4 2 0 4 0 4 1 0 0 18 := J 0 0 0 p476 (N 1 0 2 18 (U (V p323)))
lemma p478 : M 3 4 4 1 5 1 3 1 0 0 16 := K 3 1 0 p474 p477
lemma p479 : M 7 4 4 1 5 1 13 1 0 0 16 := I 5 1 0 p478 (N 1 3 0 16 (U p218))
lemma p480 : M 7 8 4 2 14 0 21 1 0 0 16 := J 0 1 1 p479 (N 1 0 4 16 (U (V p335)))
lemma p481 : M 1 2 2 0 0 0 0 1 0 0 20 := P (by decide)
lemma p482 : M 3 2 2 0 0 0 4 1 0 0 20 := I 0 0 0 p481 (N 1 1 0 20 p260)
lemma p483 : M 3 4 2 0 4 0 4 1 0 0 20 := J 0 0 0 p482 (N 1 0 2 20 (U (V p323)))
lemma p484 : M 1 2 3 0 0 0 0 1 0 0 22 := P (by decide)
lemma p485 : M 3 2 3 0 0 3 2 1 0 0 22 := I 0 0 0 p484 (N 1 1 0 22 p86)
lemma p486 : Aug 2 3 3 0 3 2 2 := Y 2 0 0 (U p116) p66
lemma p487 : M 3 4 3 0 2 3 4 1 0 0 22 := J 3 0 0 p485 (N 1 0 2 22 (U p486))
lemma p488 : M 3 4 5 0 6 3 4 1 0 0 20 := K 4 0 0 p483 p487
lemma p489 : Aug 2 3 4 0 3 6 0 := Z 0 0 0 (V (U p86)) (V p323)
lemma p490 : M 7 4 5 3 3 3 11 1 0 0 20 := I 3 0 3 p488 (N 1 3 0 20 (U p246))
lemma p491 : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U p486)) (V (U p187))
lemma p492 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U p489)) (V (U p491))
lemma p493 : Aug 4 5 7 3 3 6 8 := Z 8 0 3 (V (U p492)) (V p259)
lemma p494 : M 7 8 5 6 11 0 17 1 0 0 20 := J 0 3 3 p490 (N 1 0 4 20 (U (V p493)))
lemma p495 : M 7 8 9 8 25 0 15 1 0 0 16 := K 15 2 6 p480 p494
lemma p496 : Aug 4 4 8 2 2 13 5 := Z 5 0 2 (V p393) p366
lemma p497 : Aug 4 8 8 4 26 0 10 := Y 0 2 2 (U p496) (U p496)
lemma p498 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U p392)) (V (U p391))
lemma p499 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V p66) (V p66)
lemma p500 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V p33) (V p33)
lemma p501 : Aug 3 4 4 2 6 0 3 := Y 0 0 2 (U p499) (U p500)
lemma p502 : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U p392)) (V (U p501))
lemma p503 : Aug 4 5 8 2 1 14 7 := Z 7 0 2 (V p498) (V p502)
lemma p504 : Aug 2 3 4 1 5 1 1 := Z 1 1 0 (V p21) (V (U p117))
lemma p505 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U p86)) (V (U p86))
lemma p506 : Aug 3 4 4 1 5 1 5 := Z 5 1 0 (V (U p504)) (V (U p505))
lemma p507 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 (V (U p220)) (V (U p506))
lemma p508 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U p392)) (V (U p396))
lemma p509 : Aug 4 5 8 1 2 13 9 := Z 9 1 0 (V p507) (V p508)
lemma p510 : Aug 5 8 8 3 27 0 16 := Y 0 2 1 (U p503) (U p509)
lemma p511 : Aug 8 8 9 7 0 26 23 := Z 23 4 3 (V (U p497)) (V (U p510))
lemma p512 : M 15 8 9 15 18 0 38 1 0 0 16 := I 18 8 7 p495 (N 1 7 0 16 (U p511))
lemma p513 : M 1 2 2 0 0 0 0 1 0 0 25 := P (by decide)
lemma p514 : M 3 2 2 0 0 2 2 1 0 0 25 := I 0 0 0 p513 (N 1 1 0 25 p44)
lemma p515 : M 3 4 2 1 1 1 3 1 0 0 25 := J 1 0 1 p514 (N 1 0 2 25 (U (V p21)))
lemma p516 : M 1 2 2 0 0 0 0 1 0 0 27 := P (by decide)
lemma p517 : M 3 2 2 0 0 0 4 1 0 0 27 := I 0 0 0 p516 (N 1 1 0 27 p260)
lemma p518 : M 3 4 2 0 4 0 4 1 0 0 27 := J 0 0 0 p517 (N 1 0 2 27 (U (V p323)))
lemma p519 : M 3 4 4 1 5 1 3 1 0 0 25 := K 3 1 0 p515 p518
lemma p520 : M 7 4 4 1 5 1 13 1 0 0 25 := I 5 1 0 p519 (N 1 3 0 25 (U p218))
lemma p521 : M 7 8 4 2 14 0 21 1 0 0 25 := J 0 1 1 p520 (N 1 0 4 25 (U (V p335)))
lemma p522 : M 1 2 2 0 0 0 0 1 0 0 29 := P (by decide)
lemma p523 : M 3 2 2 0 0 0 4 1 0 0 29 := I 0 0 0 p522 (N 1 1 0 29 p260)
lemma p524 : M 3 4 2 0 4 0 4 1 0 0 29 := J 0 0 0 p523 (N 1 0 2 29 (U (V p323)))
lemma p525 : M 1 2 3 0 0 0 0 1 0 0 31 := P (by decide)
lemma p526 : M 3 2 3 0 0 3 2 1 0 0 31 := I 0 0 0 p525 (N 1 1 0 31 p86)
lemma p527 : M 3 4 3 0 2 3 4 1 0 0 31 := J 3 0 0 p526 (N 1 0 2 31 (U p486))
lemma p528 : M 3 4 5 0 6 3 4 1 0 0 29 := K 4 0 0 p524 p527
lemma p529 : M 7 4 5 3 3 3 11 1 0 0 29 := I 3 0 3 p528 (N 1 3 0 29 (U p246))
lemma p530 : M 7 8 5 6 11 0 17 1 0 0 29 := J 0 3 3 p529 (N 1 0 4 29 (U (V p493)))
lemma p531 : M 7 8 9 8 25 0 15 1 0 0 25 := K 15 2 6 p521 p530
lemma p532 : M 15 8 9 15 18 0 38 1 0 0 25 := I 18 8 7 p531 (N 1 7 0 25 (U p511))
lemma p533 : M 15 8 18 30 36 0 23 1 0 0 16 := K 23 15 15 p512 p532
lemma p534 : Aug 4 4 8 0 2 14 8 := Z 8 0 0 p393 p393
lemma p535 : Aug 4 8 8 0 4 14 16 := Y 14 0 0 p534 p534
lemma p536 : Aug 4 8 8 4 0 11 12 := Y 11 2 2 p422 p422
lemma p537 : Aug 8 8 8 4 0 26 27 := X 0 0 4 p535 (V p536)
lemma p538 : Aug 8 8 16 12 0 47 18 := Z 18 4 8 (V p537) p406
lemma p539 : Aug 2 3 4 1 2 3 1 := Z 1 1 0 (V p21) (V p66)
lemma p540 : Aug 3 4 4 1 5 2 4 := Y 2 1 0 (U p539) (U p150)
lemma p541 : Aug 4 4 5 1 3 8 5 := Z 5 0 1 (V (U p220)) (V (U p540))
lemma p542 : Aug 4 5 8 3 3 11 6 := Z 6 2 1 (V p502) (V p541)
lemma p543 : Aug 5 8 8 6 22 0 12 := Y 0 3 3 (U p542) (U p542)
lemma p544 : Aug 8 8 10 12 0 24 16 := Z 16 6 6 (V (U p543)) (V (U p543))
lemma p545 : Aug 4 4 8 0 2 16 7 := Z 7 0 0 (V p393) (V p393)
lemma p546 : Aug 4 8 8 2 29 0 13 := Y 0 0 2 (U p545) (U p422)
lemma p547 : Aug 2 4 4 1 6 0 3 := Y 0 1 0 (U p98) (U p87)
lemma p548 : Aug 4 4 6 3 1 8 4 := Z 4 1 2 (V (U p547)) p366
lemma p549 : Aug 4 4 6 0 1 11 8 := Z 8 0 0 (V (U p391)) (V (U p396))
lemma p550 : Aug 4 6 8 3 2 12 8 := Z 8 3 0 (V p548) (V p549)
lemma p551 : Aug 4 4 6 0 2 10 8 := Z 8 0 0 (V (U p391)) (V (U p391))
lemma p552 : Aug 4 4 6 2 1 8 6 := Z 6 0 2 (V (U p391)) (V (U p501))
lemma p553 : Aug 4 6 8 2 3 14 8 := Z 8 0 2 (V p551) (V p552)
lemma p554 : Aug 6 8 8 5 26 0 16 := Y 0 3 2 (U p550) (U p553)
lemma p555 : Aug 8 8 10 7 0 29 24 := Z 24 2 5 (V (U p546)) (V (U p554))
lemma p556 : Aug 8 10 16 19 0 40 17 := Z 17 12 7 (V p544) (V p555)
lemma p557 : Aug 8 16 18 31 0 35 28 := Z 28 12 19 (V p538) (V p556)
lemma p558 : M 31 8 18 61 5 0 51 1 0 0 16 := I 5 30 31 p533 (N 1 15 0 16 (U p557))
lemma p559 : M 31 8 34 112 11 0 0 1 0 0 0 := K 0 51 61 p471 p558
lemma p560 : M 1 4 3 0 2 0 2 0 0 0 0 := P (by decide)
lemma p561 : M 2 2 1 0 0 0 2 0 1 0 0 := R (by decide)
lemma p562 : M 2 2 1 0 0 0 2 0 1 0 1 := R (by decide)
lemma p563 : M 2 2 2 0 0 1 2 0 1 0 1 := K 2 0 0 p562 (N 0 1 0 2 (V (U p1)))
lemma p564 : M 2 2 3 0 0 1 2 0 1 0 0 := K 2 0 0 p561 p563
lemma p565 : M 2 4 3 0 2 1 4 0 1 0 0 := J 1 0 0 p564 (N 0 1 2 0 (U p66))
lemma p566 : M 3 4 3 0 2 1 6 0 0 0 0 := I 2 0 0 p560 p565
lemma p567 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma p568 : M 3 4 4 0 4 1 6 0 0 0 0 := K 6 0 0 p566 (N 0 0 0 3 (V (U p567)))
lemma p569 : M 3 4 8 1 9 2 5 0 0 0 0 := K 5 0 1 p568 (N 0 0 0 4 p506)
lemma p570 : Aug 3 4 8 2 14 1 3 := Z 3 0 2 p391 p501
lemma p571 : M 3 8 8 3 23 0 8 0 0 0 0 := J 0 1 2 p569 (N 0 0 4 0 p570)
lemma p572 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma p573 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U p572) (U p187)
lemma p574 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U p90)) (V (U p573))
lemma p575 : Aug 3 3 8 1 10 10 0 := Z 0 0 1 (V (U p573)) (U p574)
lemma p576 : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U p567) (U p504)
lemma p577 : Aug 2 3 3 0 0 3 3 := Y 3 0 0 (U p31) p86
lemma p578 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (V (U p577)) (V (U p577))
lemma p579 : Aug 3 4 6 1 9 1 5 := Z 5 1 0 (V p576) (V p578)
lemma p580 : Aug 2 3 4 1 4 3 0 := Z 0 1 0 (V (U p33)) (V (U p66))
lemma p581 : Aug 3 4 6 1 11 1 4 := Z 4 1 0 (V (U p580)) p391
lemma p582 : Aug 3 6 8 2 20 9 0 := Z 0 1 1 (V p579) (V p581)
lemma p583 : Aug 3 8 9 3 30 0 8 := Z 8 1 2 (V p575) (V p582)
lemma p584 : M 3 8 17 6 53 0 5 0 0 0 0 := K 5 3 3 p571 (N 0 0 0 8 p583)
lemma p585 : Aug 3 4 8 1 13 1 5 := Z 5 1 0 p506 p396
lemma p586 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma p587 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U p586)) (V p30)
lemma p588 : Aug 2 3 4 0 5 5 0 := Z 0 0 0 (V (U p84)) (V p587)
lemma p589 : Aug 3 4 4 1 8 0 4 := Z 4 1 0 (V (U p580)) (V (U p588))
lemma p590 : Aug 3 4 8 1 16 1 4 := Z 4 1 0 p589 p391
lemma p591 : Aug 3 8 8 2 29 0 9 := Y 0 1 1 p585 p590
lemma p592 : Aug 3 8 17 5 59 0 6 := Z 6 2 3 p591 p583
lemma p593 : M 3 8 34 11 112 0 0 0 0 0 0 := K 0 6 5 p584 (N 0 0 0 17 p592)
lemma p594 : Aug 8 34 34 125 0 0 0 := (U (combine (by decide) p559 p593))
lemma p595 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma p596 : Aug 2 2 9 0 8 10 0 := X 8 0 0 p595 p595
lemma p597 : Aug 2 2 9 2 1 6 0 := Z 0 1 1 p98 p45
lemma p598 : Aug 2 4 9 2 11 6 0 := Y 6 0 2 (U p596) p597
lemma p599 : Aug 2 2 9 2 3 5 0 := Z 0 1 1 p10 p48
lemma p600 : Aug 2 4 9 4 9 1 0 := Y 1 2 2 (U p23) (U p599)
lemma p601 : Aug 4 4 9 6 7 7 0 := X 7 2 4 p598 p600
lemma p602 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma p603 : Aug 2 2 5 0 4 6 0 := X 4 0 0 p602 p602
lemma p604 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 p118 p603
lemma p605 : Aug 2 3 9 3 3 4 0 := Z 0 1 2 p99 p36
lemma p606 : Aug 2 5 9 3 14 4 0 := Y 4 0 3 (U p604) p605
lemma p607 : Aug 1 2 4 0 3 1 1 := matrix_leaf (by decide)
lemma p608 : Aug 1 2 4 1 2 1 0 := matrix_leaf (by decide)
lemma p609 : Aug 2 2 4 1 2 2 1 := X 2 0 1 p607 p608
lemma p610 : Aug 2 2 9 2 4 4 0 := Z 0 1 1 p609 p22
lemma p611 : Aug 2 3 9 2 9 4 0 := Y 4 0 2 (U p19) p23
lemma p612 : Aug 2 5 9 4 13 2 0 := Y 2 2 2 p610 p611
lemma p613 : Aug 4 5 9 7 10 6 0 := X 10 3 4 p606 p612
lemma p614 : Aug 4 9 9 13 17 0 0 := Y 0 6 7 p601 p613
lemma p615 : Aug 1 2 9 1 7 1 0 := matrix_leaf (by decide)
lemma p616 : Aug 2 2 9 1 6 7 0 := Y 7 0 1 (U p595) (U p615)
lemma p617 : Aug 2 4 9 3 10 4 0 := Y 4 1 2 (U p616) p599
lemma p618 : Aug 1 2 9 1 6 2 0 := matrix_leaf (by decide)
lemma p619 : Aug 1 2 9 1 6 3 0 := matrix_leaf (by decide)
lemma p620 : Aug 2 2 9 2 5 5 0 := X 5 1 1 p618 p619
lemma p621 : Aug 1 2 9 0 7 6 0 := matrix_leaf (by decide)
lemma p622 : Aug 2 2 9 2 2 5 0 := Z 0 1 1 p10 p45
lemma p623 : Aug 2 3 9 2 8 5 0 := Y 5 0 2 (U p621) p622
lemma p624 : Aug 2 5 9 4 13 3 0 := Y 3 2 2 p620 p623
lemma p625 : Aug 2 9 9 7 23 0 0 := Y 0 3 4 p617 p624
lemma p626 : Aug 1 4 9 0 14 6 0 := matrix_leaf (by decide)
lemma p627 : Aug 2 4 9 4 10 0 0 := Y 0 2 2 (U p622) (U p622)
lemma p628 : Aug 3 4 9 4 10 6 0 := X 10 0 4 p626 p627
lemma p629 : Aug 1 3 9 1 8 4 0 := matrix_leaf (by decide)
lemma p630 : Aug 3 3 9 4 5 6 0 := X 5 1 3 p629 p37
lemma p631 : Aug 3 5 9 6 10 4 0 := Y 4 2 4 (U p623) p630
lemma p632 : Aug 3 9 9 10 20 0 0 := Y 0 4 6 p628 p631
lemma p633 : Aug 5 9 9 17 13 0 0 := X 13 7 10 p625 p632
lemma p634 : Aug 9 9 9 30 0 0 0 := X 0 13 17 p614 p633
lemma p635 : Aug 2 5 10 3 15 5 0 := Y 5 1 2 p74 p52
lemma p636 : Aug 2 2 10 2 4 5 0 := Z 0 1 1 p22 p48
lemma p637 : Aug 1 2 10 0 7 7 0 := matrix_leaf (by decide)
lemma p638 : Aug 2 3 10 2 10 5 0 := Y 5 0 2 (U p637) p62
lemma p639 : Aug 2 5 10 4 14 3 0 := Y 3 2 2 p636 p638
lemma p640 : Aug 4 5 10 7 11 8 0 := X 11 3 4 p635 p639
lemma p641 : Aug 1 2 10 1 8 1 0 := matrix_leaf (by decide)
lemma p642 : Aug 2 3 10 2 7 7 0 := Y 7 1 1 (U p641) p61
lemma p643 : Aug 2 5 10 3 13 6 0 := Y 6 1 2 p61 p642
lemma p644 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma p645 : Aug 1 3 5 1 4 2 0 := matrix_leaf (by decide)
lemma p646 : Aug 2 3 5 1 4 2 2 := X 4 0 1 p644 p645
lemma p647 : Aug 2 3 10 3 7 3 0 := Z 0 1 2 p646 p36
lemma p648 : Aug 2 5 10 5 11 1 0 := Y 1 2 3 p76 p647
lemma p649 : Aug 4 5 10 8 8 7 0 := X 8 3 5 p643 p648
lemma p650 : Aug 4 10 10 15 19 0 0 := Y 0 7 8 p640 p649
lemma p651 : Aug 1 2 10 1 6 3 0 := matrix_leaf (by decide)
lemma p652 : Aug 2 2 10 2 5 6 0 := X 5 1 1 p651 p651
lemma p653 : Aug 2 5 10 4 13 4 0 := Y 4 2 2 p652 p52
lemma p654 : Aug 2 10 10 8 26 0 0 := Y 0 4 4 p653 p653
lemma p655 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
lemma p656 : Aug 1 2 10 1 9 0 0 := matrix_leaf (by decide)
lemma p657 : Aug 2 2 10 1 5 9 0 := Y 9 0 1 (U p655) (U p656)
lemma p658 : Aug 2 3 10 1 10 9 0 := Y 9 0 1 (U p655) p657
lemma p659 : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma p660 : Aug 3 3 5 0 4 6 3 := Y 6 0 0 (U p659) (U p188)
lemma p661 : Aug 2 3 3 0 3 0 4 := X 3 0 0 p572 p572
lemma p662 : Aug 3 3 3 3 0 0 2 := X 0 0 3 p572 p192
lemma p663 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U p661)) (U (V p662))
lemma p664 : Aug 3 3 10 3 8 8 0 := Z 0 0 3 p660 (U p663)
lemma p665 : Aug 3 5 10 4 17 7 0 := Y 7 1 3 (U p658) p664
lemma p666 : Aug 2 3 5 1 4 3 1 := Y 3 0 1 (U p602) p45
lemma p667 : Aug 3 3 5 2 1 3 3 := Y 3 0 2 (U p644) (U p36)
lemma p668 : Aug 3 5 5 3 4 2 4 := Y 2 1 2 (U p666) p667
lemma p669 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U p32)) (V p30)
lemma p670 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U p572) (U p486)
lemma p671 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U p669)) p670
lemma p672 : Aug 3 5 5 4 2 2 3 := Y 2 3 1 (U p193) p671
lemma p673 : Aug 3 5 10 7 6 4 0 := Z 0 3 4 p668 p672
lemma p674 : Aug 3 10 10 11 23 0 0 := Y 0 4 7 p665 p673
lemma p675 : Aug 5 10 10 19 15 0 0 := X 15 8 11 p654 p674
lemma p676 : Aug 9 10 10 34 0 0 0 := X 0 15 19 p650 p675
lemma p677 : Aug 2 2 6 1 2 3 1 := Z 1 0 1 p66 p21
lemma p678 : Aug 2 2 11 2 3 6 0 := Z 0 1 1 p45 p677
lemma p679 : Aug 1 2 11 0 8 7 0 := matrix_leaf (by decide)
lemma p680 : Aug 2 3 11 2 10 6 0 := Y 6 0 2 (U p679) p678
lemma p681 : Aug 2 5 11 4 13 4 0 := Y 4 2 2 p678 p680
lemma p682 : Aug 1 2 11 1 8 2 0 := matrix_leaf (by decide)
lemma p683 : Aug 2 2 11 2 4 7 0 := Y 7 1 1 (U p682) (U p682)
lemma p684 : Aug 1 2 11 0 9 7 0 := matrix_leaf (by decide)
lemma p685 : Aug 2 2 6 1 1 4 1 := Z 1 0 1 p66 p33
lemma p686 : Aug 2 2 11 2 2 7 0 := Z 0 1 1 p45 p685
lemma p687 : Aug 2 3 11 2 9 7 0 := Y 7 0 2 (U p684) p686
lemma p688 : Aug 2 5 11 4 13 5 0 := Y 5 2 2 p683 p687
lemma p689 : Aug 4 5 11 8 9 9 0 := X 9 4 4 p681 p688
lemma p690 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma p691 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V p690) p690
lemma p692 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U p66)) p691
lemma p693 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma p694 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma p695 : Aug 2 2 6 1 3 5 0 := Y 5 0 1 (U p693) (U p694)
lemma p696 : Aug 2 3 6 1 6 5 0 := Y 5 0 1 (U p693) p695
lemma p697 : Aug 2 3 11 1 14 8 0 := Z 0 0 1 p692 p696
lemma p698 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma p699 : Aug 2 2 5 1 0 4 1 := Y 4 0 1 (U p698) (U p68)
lemma p700 : Aug 2 3 5 1 0 4 2 := Y 4 0 1 (U p698) p699
lemma p701 : Aug 2 3 6 2 3 2 1 := Z 1 1 1 p90 p669
lemma p702 : Aug 2 3 11 3 3 6 0 := Z 0 1 2 p700 p701
lemma p703 : Aug 2 6 11 4 17 5 0 := Y 5 1 3 p697 p702
lemma p704 : Aug 1 2 11 1 7 3 0 := matrix_leaf (by decide)
lemma p705 : Aug 2 3 11 3 6 5 0 := Y 5 1 2 (U p704) p678
lemma p706 : Aug 2 6 11 5 16 3 0 := Y 3 2 3 p680 p705
lemma p707 : Aug 4 6 11 9 12 8 0 := X 12 4 5 p703 p706
lemma p708 : Aug 4 11 11 17 21 0 0 := Y 0 8 9 p689 p707
lemma p709 : Aug 2 2 11 2 4 6 0 := Z 0 1 1 p48 p677
lemma p710 : Aug 2 3 11 2 11 6 0 := Y 6 0 2 (U p679) p709
lemma p711 : Aug 1 3 5 0 6 0 2 := matrix_leaf (by decide)
lemma p712 : Aug 2 3 5 2 4 2 0 := Y 2 0 2 (U p602) p263
lemma p713 : Aug 3 3 5 2 2 4 2 := Y 4 0 2 (U p711) (U p712)
lemma p714 : Aug 1 3 6 0 5 1 2 := matrix_leaf (by decide)
lemma p715 : Aug 2 3 6 2 3 4 0 := Y 4 1 1 (U p694) p695
lemma p716 : Aug 3 3 6 2 3 5 2 := X 3 0 2 p714 p715
lemma p717 : Aug 3 3 11 4 5 9 0 := Z 0 2 2 p713 p716
lemma p718 : Aug 3 5 11 6 11 7 0 := Y 7 2 4 (U p710) p717
lemma p719 : Aug 5 5 11 10 7 11 0 := X 7 4 6 p681 p718
lemma p720 : Aug 1 3 11 0 12 7 0 := matrix_leaf (by decide)
lemma p721 : Aug 2 3 6 3 3 1 0 := Z 0 0 3 p187 p192
lemma p722 : Aug 2 3 11 3 9 2 0 := Z 0 0 3 p188 p721
lemma p723 : Aug 3 3 11 3 9 9 0 := X 9 0 3 p720 p722
lemma p724 : Aug 2 3 3 1 3 1 1 := Y 1 0 1 (U p116) p21
lemma p725 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma p726 : Aug 2 3 4 2 2 2 0 := Y 2 1 1 (U p5) p6
lemma p727 : Aug 3 3 4 2 2 2 2 := X 2 0 2 p725 p726
lemma p728 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U p724)) p727
lemma p729 : Aug 3 3 11 4 5 8 0 := Z 0 1 3 p671 p728
lemma p730 : Aug 3 6 11 7 14 5 0 := Y 5 3 4 p723 p729
lemma p731 : Aug 5 6 11 11 10 10 0 := X 10 4 7 p703 p730
lemma p732 : Aug 5 11 11 21 17 0 0 := Y 0 10 11 p719 p731
lemma p733 : Aug 9 11 11 38 0 0 0 := X 0 17 21 p708 p732
lemma p734 : Aug 1 3 12 0 12 8 0 := matrix_leaf (by decide)
lemma p735 : Aug 2 3 6 1 6 1 2 := Z 2 0 1 p187 p669
lemma p736 : Aug 2 3 12 3 9 3 0 := Z 0 1 2 p735 p701
lemma p737 : Aug 3 3 12 3 9 11 0 := X 9 0 3 p734 p736
lemma p738 : Aug 1 3 6 0 7 0 2 := matrix_leaf (by decide)
lemma p739 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma p740 : Aug 2 3 6 1 6 3 1 := Y 3 0 1 (U p739) p677
lemma p741 : Aug 3 3 6 1 3 6 3 := Y 6 0 1 (U p738) (U p740)
lemma p742 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U p669)) (V (U p724))
lemma p743 : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U p724)) p742
lemma p744 : Aug 3 3 12 4 5 10 0 := Z 0 1 3 p741 p743
lemma p745 : Aug 3 6 12 7 14 7 0 := Y 7 3 4 p737 p744
lemma p746 : Aug 3 12 12 14 28 0 0 := Y 0 7 7 p745 p745
lemma p747 : Aug 6 12 12 28 14 0 0 := X 14 14 14 p746 p746
lemma p748 : Aug 9 12 12 42 0 0 0 := X 0 14 28 p746 p747
lemma p749 : Aug 1 2 15 0 14 8 0 := matrix_leaf (by decide)
lemma p750 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma p751 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma p752 : Aug 2 2 7 1 0 6 1 := Y 6 0 1 (U p750) (U p751)
lemma p753 : Aug 2 2 15 2 1 12 0 := Z 0 1 1 p752 p109
lemma p754 : Aug 2 3 15 2 9 12 0 := Y 12 0 2 (U p749) p753
lemma p755 : Aug 2 3 4 1 2 2 2 := Y 2 0 1 (U p607) p10
lemma p756 : Aug 2 3 7 1 5 3 2 := Z 2 0 1 p187 p755
lemma p757 : Aug 2 3 15 3 8 7 0 := Z 0 1 2 p756 p100
lemma p758 : Aug 3 4 15 5 19 6 0 := Y 6 2 3 (U p754) (U p757)
lemma p759 : Aug 3 3 7 2 3 6 2 := Z 2 0 2 p670 p742
lemma p760 : Aug 1 3 8 0 9 0 2 := matrix_leaf (by decide)
lemma p761 : Aug 2 2 8 2 2 4 0 := Z 0 1 1 p10 p10
lemma p762 : Aug 2 3 8 2 7 4 0 := Y 4 0 2 (U p120) p761
lemma p763 : Aug 3 3 8 2 4 7 2 := Y 7 0 2 (U p760) (U p762)
lemma p764 : Aug 3 3 15 4 7 13 0 := Z 0 2 2 p759 p763
lemma p765 : Aug 3 5 15 6 25 5 0 := Y 5 2 4 (U p754) (U p764)
lemma p766 : Aug 3 9 15 11 44 0 0 := Y 0 5 6 p758 p765
lemma p767 : Aug 6 9 15 22 33 0 0 := X 33 11 11 p766 p766
lemma p768 : Aug 2 2 15 0 14 16 0 := X 14 0 0 p749 p749
lemma p769 : Aug 2 4 15 2 17 12 0 := Y 12 0 2 (U p768) p753
lemma p770 : Aug 2 5 15 4 10 10 0 := Y 10 2 2 p753 p754
lemma p771 : Aug 2 9 15 6 27 8 0 := Y 8 2 4 p769 p770
lemma p772 : Aug 2 2 15 2 5 8 0 := Z 0 1 1 p124 p139
lemma p773 : Aug 2 2 7 1 3 4 1 := Z 1 0 1 p66 p609
lemma p774 : Aug 2 2 15 2 6 8 0 := Z 0 1 1 p773 p139
lemma p775 : Aug 2 4 15 4 11 6 0 := Y 6 2 2 p772 p774
lemma p776 : Aug 2 5 15 5 13 5 0 := Y 5 2 3 p772 p757
lemma p777 : Aug 2 9 15 9 24 1 0 := Y 1 4 5 p775 p776
lemma p778 : Aug 4 9 15 15 18 9 0 := X 18 6 9 p771 p777
lemma p779 : Aug 1 2 15 0 10 10 0 := matrix_leaf (by decide)
lemma p780 : Aug 2 3 15 2 15 8 0 := Y 8 0 2 (U p779) p772
lemma p781 : Aug 2 3 7 1 8 1 2 := Z 2 0 1 p587 p34
lemma p782 : Aug 2 3 15 3 14 3 0 := Z 0 1 2 p781 p152
lemma p783 : Aug 3 4 15 5 11 12 0 := Y 12 2 3 (U p780) (U p782)
lemma p784 : Aug 3 5 15 7 10 10 0 := Y 10 3 4 (U p782) p764
lemma p785 : Aug 3 9 15 12 21 5 0 := Y 5 5 7 p783 p784
lemma p786 : Aug 5 9 15 18 15 13 0 := X 15 6 12 p771 p785
lemma p787 : Aug 9 9 15 33 0 22 0 := X 0 15 18 p778 p786
lemma p788 : Aug 9 15 15 55 0 0 0 := Y 0 22 33 (U p767) p787
lemma p789 : Aug 2 2 8 0 5 7 1 := Z 1 0 0 p59 p3
lemma p790 : Aug 2 2 18 1 11 15 0 := Z 0 0 1 p789 p61
lemma p791 : Aug 2 2 9 1 1 7 1 := Z 1 0 1 p158 p45
lemma p792 : Aug 2 2 18 2 2 14 0 := Z 0 1 1 p791 p791
lemma p793 : Aug 2 4 18 3 13 13 0 := Y 13 1 2 p790 p792
lemma p794 : Aug 1 2 18 0 16 10 0 := matrix_leaf (by decide)
lemma p795 : Aug 2 3 18 2 12 14 0 := Y 14 0 2 (U p794) p792
lemma p796 : Aug 2 5 18 4 14 12 0 := Y 12 2 2 p792 p795
lemma p797 : Aug 2 9 18 7 27 9 0 := Y 9 3 4 p793 p796
lemma p798 : Aug 4 9 18 14 20 18 0 := X 20 7 7 p797 p797
lemma p799 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V p30) p90
lemma p800 : Aug 2 3 9 1 9 2 2 := Z 2 0 1 p171 p799
lemma p801 : Aug 1 3 3 1 2 0 1 := matrix_leaf (by decide)
lemma p802 : Aug 2 3 3 1 2 1 2 := X 2 0 1 p572 (V p801)
lemma p803 : Aug 2 3 5 1 5 1 2 := Z 2 0 1 (V p30) p802
lemma p804 : Aug 2 3 9 2 8 2 1 := Z 1 1 1 p34 p803
lemma p805 : Aug 2 3 18 3 17 4 0 := Z 0 1 2 p800 p804
lemma p806 : Aug 3 4 18 6 8 14 0 := Y 14 3 3 (U p805) (U p805)
lemma p807 : Aug 1 3 9 0 10 0 2 := matrix_leaf (by decide)
lemma p808 : Aug 2 3 9 1 9 5 1 := Y 5 0 1 (U p19) p183
lemma p809 : Aug 3 3 9 1 5 9 3 := Y 9 0 1 (U p807) (U p808)
lemma p810 : Aug 3 3 9 3 4 7 1 := Z 1 2 1 p727 p671
lemma p811 : Aug 3 3 18 4 9 16 0 := Z 0 1 3 p809 p810
lemma p812 : Aug 3 5 18 7 13 13 0 := Y 13 3 4 (U p805) p811
lemma p813 : Aug 3 9 18 13 21 7 0 := Y 7 6 7 p806 p812
lemma p814 : Aug 5 9 18 20 14 16 0 := X 14 7 13 p797 p813
lemma p815 : Aug 9 9 18 34 0 34 0 := X 0 14 20 p798 p814
lemma p816 : Aug 9 18 18 68 0 0 0 := Y 0 34 34 p815 p815
lemma p817 : Aug 2 2 10 1 1 8 1 := Z 1 0 1 p67 p699
lemma p818 : Aug 2 2 11 1 2 8 1 := Z 1 0 1 p67 p685
lemma p819 : Aug 2 2 21 2 3 16 0 := Z 0 1 1 p817 p818
lemma p820 : Aug 1 2 21 0 18 12 0 := matrix_leaf (by decide)
lemma p821 : Aug 2 3 21 2 15 16 0 := Y 16 0 2 (U p820) p819
lemma p822 : Aug 2 5 21 4 18 14 0 := Y 14 2 2 p819 p821
lemma p823 : Aug 2 10 21 8 36 10 0 := Y 10 4 4 p822 p822
lemma p824 : Aug 2 4 21 4 6 14 0 := Y 14 2 2 p819 p819
lemma p825 : Aug 2 6 21 6 9 12 0 := Y 12 2 4 p819 p824
lemma p826 : Aug 2 11 21 10 27 8 0 := Y 8 4 6 p822 p825
lemma p827 : Aug 2 21 21 18 63 0 0 := Y 0 8 10 p823 p826
lemma p828 : Aug 4 21 21 36 45 0 0 := X 45 18 18 p827 p827
lemma p829 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V p30) p669
lemma p830 : Aug 2 3 10 1 12 1 2 := Z 2 0 1 p188 p829
lemma p831 : Aug 2 3 11 2 12 1 1 := Z 1 1 1 p829 p735
lemma p832 : Aug 2 3 21 3 24 2 0 := Z 0 1 2 p830 p831
lemma p833 : Aug 1 3 21 0 27 12 0 := matrix_leaf (by decide)
lemma p834 : Aug 3 3 21 3 14 24 0 := Y 24 0 3 (U p833) (U p832)
lemma p835 : Aug 3 5 21 6 16 21 0 := Y 21 3 3 (U p832) p834
lemma p836 : Aug 3 10 21 12 32 15 0 := Y 15 6 6 p835 p835
lemma p837 : Aug 3 4 21 6 4 21 0 := Y 21 3 3 (U p832) (U p832)
lemma p838 : Aug 3 6 21 9 6 18 0 := Y 18 3 6 (U p832) p837
lemma p839 : Aug 3 11 21 15 22 12 0 := Y 12 6 9 p835 p838
lemma p840 : Aug 3 21 21 27 54 0 0 := Y 0 12 15 p836 p839
lemma p841 : Aug 5 21 21 45 36 0 0 := X 36 18 27 p827 p840
lemma p842 : Aug 9 21 21 81 0 0 0 := X 0 36 45 p828 p841
lemma p843 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma p844 : Aug 2 3 7 0 3 5 3 := Z 3 0 0 p577 p150
lemma p845 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 p577 p34
lemma p846 : Aug 2 3 14 1 6 9 2 := Z 2 0 1 p844 p845
lemma p847 : Aug 2 3 7 1 0 6 2 := Y 6 0 1 (U p750) p752
lemma p848 : Aug 2 3 14 2 3 10 1 := Z 1 1 1 p847 p845
lemma p849 : Aug 2 3 28 3 9 19 0 := Z 0 1 2 p846 p848
lemma p850 : Aug 2 2 7 0 2 5 2 := Z 2 0 0 p66 p87
lemma p851 : Aug 2 2 14 1 3 10 1 := Z 1 0 1 p850 p103
lemma p852 : Aug 2 2 28 2 6 20 0 := Z 0 1 1 p851 p851
lemma p853 : Aug 2 4 28 4 12 18 0 := Y 18 2 2 p852 p852
lemma p854 : Aug 2 7 28 7 21 15 0 := Y 15 3 4 p849 p853
lemma p855 : Aug 2 14 28 14 42 8 0 := Y 8 7 7 p854 p854
lemma p856 : Aug 4 14 28 28 28 16 0 := X 28 14 14 p855 p855
lemma p857 : Aug 1 14 28 0 56 24 0 := matrix_leaf (by decide)
lemma p858 : Aug 3 14 28 14 42 32 0 := X 42 0 14 p857 p855
lemma p859 : Aug 5 14 28 28 28 40 0 := X 28 14 14 p855 p858
lemma p860 : Aug 9 14 28 56 0 56 0 := X 0 28 28 p856 p859
lemma p861 : Aug 9 28 28 112 0 0 0 := Y 0 56 56 p860 p860
lemma p862 : M 1 3 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma p863 : M 2 3 2 0 0 0 4 1 1 0 0 := J 0 0 0 p295 (N 1 1 2 0 (U p43))
lemma p864 : M 3 3 2 0 0 0 4 1 0 0 0 := I 0 0 0 p862 p863
lemma p865 : M 1 3 2 0 2 0 0 1 0 0 2 := P (by decide)
lemma p866 : M 3 3 2 0 2 0 4 1 0 0 2 := I 2 0 0 p865 (N 1 1 0 2 (V p117))
lemma p867 : M 3 3 4 0 2 0 4 1 0 0 0 := K 4 0 0 p864 p866
lemma p868 : M 3 2 1 0 0 0 3 1 3 0 0 := R (by decide)
lemma p869 : M 3 2 1 0 0 0 3 1 3 0 1 := R (by decide)
lemma p870 : M 3 2 2 0 0 0 3 1 3 0 0 := K 3 0 0 p868 p869
lemma p871 : M 3 3 2 0 0 0 6 1 3 0 0 := J 0 0 0 p870 (N 1 3 2 0 (U (V p85)))
lemma p872 : Aug 2 3 3 0 6 0 2 := Y 0 0 0 (U p85) (U p86)
lemma p873 : M 3 3 4 0 2 0 6 1 3 0 0 := K 6 0 0 p871 (N 1 3 0 2 (U (V (U p872))))
lemma p874 : M 6 3 4 0 2 0 10 1 0 0 0 := I 2 0 0 p867 p873
lemma p875 : M 1 3 4 0 6 0 0 1 0 3 0 := P (by decide)
lemma p876 : M 3 3 4 0 6 0 3 1 0 3 0 := I 6 0 0 p875 (N 1 1 3 0 p171)
lemma p877 : M 1 3 4 0 6 0 0 1 0 6 0 := P (by decide)
lemma p878 : M 3 3 4 0 6 0 3 1 0 6 0 := I 6 0 0 p877 (N 1 1 6 0 p171)
lemma p879 : M 3 6 4 0 12 0 6 1 0 3 0 := J 0 0 0 p876 p878
lemma p880 : Aug 3 3 4 0 0 4 6 := Z 6 0 0 (V (U p872)) (V (U p872))
lemma p881 : Aug 3 3 4 0 0 8 3 := Z 3 0 0 (V (U p661)) (V (U p661))
lemma p882 : Aug 3 4 6 0 12 9 0 := Z 0 0 0 (V (U p880)) (V (U p881))
lemma p883 : M 6 6 4 0 12 0 15 1 0 3 0 := I 12 0 0 p879 (N 1 3 3 0 (V p882))
lemma p884 : M 6 9 4 0 14 0 25 1 0 0 0 := J 0 0 0 p874 p883
lemma p885 : M 1 2 3 0 0 0 0 1 0 0 4 := P (by decide)
lemma p886 : M 3 2 3 0 0 0 4 1 0 0 4 := I 0 0 0 p885 (N 1 1 0 4 p323)
lemma p887 : Aug 2 3 3 0 0 0 6 := Y 0 0 0 (U p84) p323
lemma p888 : M 3 4 3 0 6 0 4 1 0 0 4 := J 0 0 0 p886 (N 1 0 2 4 (U (V p887)))
lemma p889 : M 1 2 3 0 0 0 0 1 0 0 7 := P (by decide)
lemma p890 : M 3 2 3 0 0 0 4 1 0 0 7 := I 0 0 0 p889 (N 1 1 0 7 p323)
lemma p891 : M 3 4 3 0 6 0 4 1 0 0 7 := J 0 0 0 p890 (N 1 0 2 7 (U (V p887)))
lemma p892 : M 3 4 6 0 12 0 4 1 0 0 4 := K 4 0 0 p888 p891
lemma p893 : Aug 3 4 6 0 12 0 6 := Z 6 0 0 (V p578) (V p578)
lemma p894 : M 6 4 6 0 12 0 10 1 0 0 4 := I 12 0 0 p892 (N 1 3 0 4 p893)
lemma p895 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U p44)) p30
lemma p896 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U p158)) (V p171)
lemma p897 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V p895) (V p896)
lemma p898 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U p378)) (V (U p217))
lemma p899 : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U p896)) (V p898)
lemma p900 : Aug 5 6 6 0 0 15 15 := Y 15 0 0 (U p897) (U p899)
lemma p901 : M 6 9 6 0 27 0 25 1 0 0 4 := J 0 0 0 p894 (N 1 0 4 4 (U p900))
lemma p902 : M 6 9 10 0 41 0 25 1 0 0 0 := K 25 0 0 p884 p901
lemma p903 : M 2 2 1 0 0 0 2 1 6 0 0 := R (by decide)
lemma p904 : M 2 2 1 0 0 0 2 1 6 0 1 := R (by decide)
lemma p905 : M 2 2 2 0 0 0 2 1 6 0 0 := K 2 0 0 p903 p904
lemma p906 : M 2 4 2 0 2 0 4 1 6 0 0 := J 0 0 0 p905 (N 1 6 2 0 (U p44))
lemma p907 : M 2 2 1 0 0 0 2 1 8 0 0 := R (by decide)
lemma p908 : M 2 2 1 0 0 0 2 1 8 0 1 := R (by decide)
lemma p909 : M 2 2 2 0 0 0 2 1 8 0 0 := K 2 0 0 p907 p908
lemma p910 : M 2 4 2 0 2 0 4 1 8 0 0 := J 0 0 0 p909 (N 1 8 2 0 (U p44))
lemma p911 : M 4 4 2 0 2 0 8 1 6 0 0 := I 2 0 0 p906 p910
lemma p912 : M 4 4 5 0 8 0 8 1 6 0 0 := K 8 0 0 p911 (N 1 6 0 2 (U (V (U p396))))
lemma p913 : Aug 2 4 5 0 0 5 4 := Z 4 0 0 (V p158) (V p395)
lemma p914 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V p117) (V p117)
lemma p915 : Aug 3 4 5 0 0 10 4 := Z 4 0 0 (V (U p914)) (V p880)
lemma p916 : Aug 4 5 5 0 15 0 8 := Y 0 0 0 (U p913) (U p915)
lemma p917 : M 4 9 5 0 23 0 16 1 6 0 0 := J 0 0 0 p912 (N 1 6 4 0 p916)
lemma p918 : Aug 3 4 4 2 6 1 2 := Y 1 1 1 (U p539) (U p539)
lemma p919 : Aug 4 4 5 2 2 5 6 := Z 6 0 2 (V (U p329)) (V (U p918))
lemma p920 : Aug 2 4 5 0 4 3 4 := Z 4 0 0 (V p59) (V p499)
lemma p921 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma p922 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U p921)) p573
lemma p923 : Aug 3 4 5 2 2 6 2 := Z 2 1 1 (V (U p34)) (V p922)
lemma p924 : Aug 4 5 5 2 9 2 6 := Y 2 0 2 (U p920) (U p923)
lemma p925 : Aug 4 5 9 4 14 12 0 := Z 0 2 2 (V (U p919)) (V p924)
lemma p926 : M 4 9 10 4 37 0 12 1 6 0 0 := K 12 0 4 p917 (N 1 6 0 5 (V p925))
lemma p927 : M 10 9 10 4 37 0 37 1 0 0 0 := I 37 0 4 p902 p926
lemma p928 : M 2 2 1 0 0 0 2 1 10 0 0 := R (by decide)
lemma p929 : M 2 2 1 0 0 0 2 1 10 0 1 := R (by decide)
lemma p930 : M 2 2 2 0 0 0 2 1 10 0 0 := K 2 0 0 p928 p929
lemma p931 : M 2 2 5 0 2 1 2 1 10 0 0 := K 2 0 0 p930 (N 1 10 0 2 (U p66))
lemma p932 : M 1 2 4 0 2 2 0 1 12 0 0 := P (by decide)
lemma p933 : M 2 2 1 0 0 0 2 1 13 0 0 := R (by decide)
lemma p934 : M 2 2 1 0 0 0 2 1 13 0 1 := R (by decide)
lemma p935 : M 2 2 2 0 0 0 2 1 13 0 0 := K 2 0 0 p933 p934
lemma p936 : M 2 2 4 0 2 0 2 1 13 0 0 := K 2 0 0 p935 (N 1 13 0 2 (U p44))
lemma p937 : M 3 2 4 0 2 2 2 1 12 0 0 := I 2 0 0 p932 p936
lemma p938 : M 3 2 5 0 2 4 2 1 12 0 0 := K 2 0 0 p937 (N 1 12 0 4 (U (V (U p116))))
lemma p939 : M 5 2 5 0 2 5 4 1 10 0 0 := I 2 0 0 p931 p938
lemma p940 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V p86) p187
lemma p941 : Aug 2 5 5 0 5 3 5 := Y 3 0 0 p277 p940
lemma p942 : M 5 4 5 0 5 5 9 1 10 0 0 := J 5 0 0 p939 (N 1 10 2 0 (U p941))
lemma p943 : Aug 2 3 5 3 0 2 0 := Z 0 1 2 (V p33) p35
lemma p944 : Aug 2 5 5 5 0 0 0 := Y 0 2 3 p69 p943
lemma p945 : Aug 3 5 5 0 5 6 6 := Y 6 0 0 (U p188) p660
lemma p946 : Aug 5 5 5 5 0 6 6 := X 0 5 0 p944 p945
lemma p947 : M 5 9 5 5 11 0 15 1 10 0 0 := J 0 0 5 p942 (N 1 10 4 0 (U p946))
lemma p948 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U p44)) (V (U p44))
lemma p949 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V p948) (V p505)
lemma p950 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 (V (U p505)) (V p578)
lemma p951 : Aug 4 5 5 0 0 10 10 := Y 10 0 0 (U p949) (U p950)
lemma p952 : Aug 2 2 5 0 0 5 2 := Z 2 0 0 p44 p86
lemma p953 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V p86) p577
lemma p954 : Aug 2 5 5 0 0 5 5 := Y 5 0 0 p952 p953
lemma p955 : Aug 2 3 5 0 5 0 4 := Z 4 0 0 (V p117) p661
lemma p956 : Aug 3 3 3 0 0 3 6 := X 0 0 0 p843 p577
lemma p957 : Aug 3 3 5 0 0 5 6 := Z 6 0 0 (V (U p872)) p956
lemma p958 : Aug 3 5 5 0 0 5 10 := Y 5 0 0 (U p955) p957
lemma p959 : Aug 5 5 5 0 0 10 15 := X 0 0 0 p954 p958
lemma p960 : Aug 5 5 9 0 20 25 0 := Z 0 0 0 (V (U p951)) (V (U p959))
lemma p961 : M 5 9 10 5 36 0 15 1 10 0 0 := K 15 5 0 p947 (N 1 10 0 5 (V (U p960)))
lemma p962 : M 2 2 5 0 2 1 2 1 15 0 0 := K 2 0 0 p411 (N 1 15 0 2 (U p66))
lemma p963 : M 1 2 4 0 2 2 0 1 17 0 0 := P (by decide)
lemma p964 : M 2 2 1 0 0 0 2 1 18 0 0 := R (by decide)
lemma p965 : M 2 2 1 0 0 0 2 1 18 0 1 := R (by decide)
lemma p966 : M 2 2 2 0 0 0 2 1 18 0 0 := K 2 0 0 p964 p965
lemma p967 : M 2 2 4 0 2 0 2 1 18 0 0 := K 2 0 0 p966 (N 1 18 0 2 (U p44))
lemma p968 : M 3 2 4 0 2 2 2 1 17 0 0 := I 2 0 0 p963 p967
lemma p969 : M 3 2 5 0 2 4 2 1 17 0 0 := K 2 0 0 p968 (N 1 17 0 4 (U (V (U p116))))
lemma p970 : M 5 2 5 0 2 5 4 1 15 0 0 := I 2 0 0 p962 p969
lemma p971 : M 5 4 5 0 5 5 9 1 15 0 0 := J 5 0 0 p970 (N 1 15 2 0 (U p941))
lemma p972 : M 5 9 5 5 11 0 15 1 15 0 0 := J 0 0 5 p971 (N 1 15 4 0 (U p946))
lemma p973 : M 5 9 10 5 36 0 15 1 15 0 0 := K 15 5 0 p972 (N 1 15 0 5 (V (U p960)))
lemma p974 : M 10 9 10 10 31 0 30 1 10 0 0 := I 31 5 5 p961 p973
lemma p975 : M 20 9 10 14 27 0 67 1 0 0 0 := I 27 4 10 p927 p974
lemma p976 : M 5 1 5 0 0 5 3 1 0 0 10 := Q (by decide)
lemma p977 : M 1 2 2 0 2 0 0 1 0 1 10 := P (by decide)
lemma p978 : M 2 2 2 0 2 0 1 1 0 1 10 := I 2 0 0 p977 (N 1 1 1 10 p1)
lemma p979 : M 2 2 1 0 1 0 1 1 0 1 12 := R (by decide)
lemma p980 : M 1 2 2 0 2 0 0 1 0 1 13 := P (by decide)
lemma p981 : M 2 2 2 0 2 0 1 1 0 1 13 := I 2 0 0 p980 (N 1 1 1 13 p1)
lemma p982 : M 2 2 3 0 3 0 1 1 0 1 12 := K 1 0 0 p979 p981
lemma p983 : M 2 2 5 0 5 0 1 1 0 1 10 := K 1 0 0 p978 p982
lemma p984 : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U p66)) (V p187)
lemma p985 : M 5 2 5 0 5 5 2 1 0 1 10 := I 5 0 0 p983 (N 1 2 1 10 (U p984))
lemma p986 : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma p987 : M 5 3 5 0 9 5 2 1 0 1 10 := J 5 0 0 p985 (N 1 0 3 10 (U (V p986)))
lemma p988 : M 5 4 5 0 9 5 5 1 0 0 10 := J 5 0 0 p976 p987
lemma p989 : Aug 2 3 3 2 3 0 0 := Y 0 0 2 (U p116) (U p191)
lemma p990 : Aug 3 3 5 5 0 0 0 := Z 0 2 3 (V (U p989)) p662
lemma p991 : Aug 3 5 5 5 0 0 4 := Y 0 0 5 (U p955) p990
lemma p992 : Aug 5 5 5 5 0 5 7 := X 0 0 5 (V p941) p991
lemma p993 : M 5 9 5 5 14 0 12 1 0 0 10 := J 0 0 5 p988 (N 1 0 4 10 (U p992))
lemma p994 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U p66)) (V (U p66))
lemma p995 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V p59) (V p994)
lemma p996 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U p187)) (V (U p187))
lemma p997 : Aug 3 4 5 0 6 3 6 := Z 6 0 0 (V (U p505)) (V p996)
lemma p998 : Aug 4 5 5 0 5 6 10 := Y 6 0 0 (U p995) (U p997)
lemma p999 : Aug 2 2 5 0 0 0 4 := Z 4 0 0 p260 p323
lemma p1000 : Aug 2 5 5 0 5 0 8 := Y 0 0 0 p999 p955
lemma p1001 : Aug 5 5 5 5 0 4 8 := X 0 0 5 p1000 (V p991)
lemma p1002 : Aug 5 5 9 5 14 14 0 := Z 0 0 5 (V (U p998)) (U (V (U p1001)))
lemma p1003 : M 10 9 5 10 9 0 26 1 0 0 10 := I 9 5 5 p993 (N 1 5 0 10 (V p1002))
lemma p1004 : M 2 4 1 0 2 0 2 1 0 0 15 := R (by decide)
lemma p1005 : M 2 4 1 0 0 1 2 1 0 0 16 := R (by decide)
lemma p1006 : M 2 4 1 0 2 0 2 1 0 0 17 := R (by decide)
lemma p1007 : M 2 4 2 0 2 1 2 1 0 0 16 := K 2 0 0 p1005 p1006
lemma p1008 : M 2 4 3 0 4 1 2 1 0 0 15 := K 2 0 0 p1004 p1007
lemma p1009 : M 5 4 3 1 3 2 7 1 0 0 15 := I 3 0 1 p1008 (N 1 2 0 15 (V p576))
lemma p1010 : M 2 2 1 0 0 0 2 1 0 0 18 := R (by decide)
lemma p1011 : M 1 2 2 0 0 0 0 1 0 0 19 := P (by decide)
lemma p1012 : M 2 2 2 0 0 0 2 1 0 0 19 := I 0 0 0 p1011 (N 1 1 0 19 p43)
lemma p1013 : M 2 2 3 0 0 0 2 1 0 0 18 := K 2 0 0 p1010 p1012
lemma p1014 : Aug 2 2 3 0 0 6 0 := Z 0 0 0 (V (U p43)) (V p260)
lemma p1015 : M 2 4 3 0 6 0 2 1 0 0 18 := J 0 0 0 p1013 (N 1 0 2 18 (U p1014))
lemma p1016 : M 5 4 3 0 6 0 8 1 0 0 18 := I 6 0 0 p1015 (N 1 2 0 18 (V p578))
lemma p1017 : M 5 4 6 1 9 2 7 1 0 0 15 := K 7 1 0 p1009 p1016
lemma p1018 : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U p692)) (V p574)
lemma p1019 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U p690)) (V (U p691))
lemma p1020 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U p872)) p1019
lemma p1021 : Aug 3 5 5 1 8 0 8 := Y 0 1 0 (U p700) (U p1020)
lemma p1022 : Aug 5 5 6 2 1 15 7 := Z 7 1 1 (V (U p1018)) (V (U p1021))
lemma p1023 : M 5 9 6 3 24 0 14 1 0 0 15 := J 0 1 2 p1017 (N 1 0 4 15 (U p1022))
lemma p1024 : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U p994)) (V (U p576))
lemma p1025 : Aug 4 5 6 1 2 9 9 := Z 9 1 0 (V (U p1024)) (V (U p950))
lemma p1026 : Aug 5 6 9 3 24 16 0 := Z 0 1 2 (V (U p1025)) (V (U p1022))
lemma p1027 : M 10 9 6 6 21 0 30 1 0 0 15 := I 21 3 3 p1023 (N 1 5 0 15 (V p1026))
lemma p1028 : M 10 9 11 16 30 0 20 1 0 0 10 := K 20 10 6 p1003 p1027
lemma p1029 : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U p219)) (V (U p506))
lemma p1030 : Aug 2 3 4 0 8 0 2 := Z 2 0 0 (V (U p117)) (V (U p117))
lemma p1031 : Aug 2 4 5 0 12 4 0 := Z 0 0 0 (V (U p158)) (V p1030)
lemma p1032 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma p1033 : Aug 2 4 5 1 11 1 1 := Z 1 0 1 (V (U p231)) (V p504)
lemma p1034 : Aug 3 4 5 1 11 3 1 := X 11 0 1 p1032 p1033
lemma p1035 : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U p1031)) (V (U p1034))
lemma p1036 : Aug 4 5 9 2 17 16 0 := Z 0 1 1 (V (U p1029)) (V p1035)
lemma p1037 : Aug 5 9 10 5 40 0 14 := Z 14 2 3 (V (U p1036)) (V p1026)
lemma p1038 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U p396)) (V (U p396))
lemma p1039 : Aug 4 6 9 0 27 18 0 := Z 0 0 0 (V (U p1038)) (V p899)
lemma p1040 : Aug 4 6 6 0 0 12 12 := Y 12 0 0 (U p893) (U p893)
lemma p1041 : Aug 6 6 9 0 27 27 0 := Z 0 0 0 (V (U p1040)) (V (U p900))
lemma p1042 : Aug 6 9 10 0 45 0 27 := Z 27 0 0 (V (U p1039)) (V p1041)
lemma p1043 : Aug 9 10 11 5 0 41 40 := Z 40 5 0 (V (U p1037)) (V (U p1042))
lemma p1044 : M 20 9 11 21 25 0 60 1 0 0 10 := I 25 16 5 p1028 (N 1 10 0 10 (U p1043))
lemma p1045 : M 20 9 21 35 52 0 46 1 0 0 0 := K 46 14 21 p975 p1044
lemma p1046 : M 3 2 1 0 0 0 3 1 20 0 0 := R (by decide)
lemma p1047 : M 3 1 2 0 1 0 0 1 20 1 1 := Q (by decide)
lemma p1048 : M 3 2 2 0 1 0 3 1 20 0 1 := J 0 0 0 (N 1 20 0 1 (U (V p85))) p1047
lemma p1049 : M 3 2 3 0 1 0 3 1 20 0 0 := K 3 0 0 p1046 p1048
lemma p1050 : M 3 4 3 0 4 0 6 1 20 0 0 := J 0 0 0 p1049 (N 1 20 2 0 (U p577))
lemma p1051 : M 1 4 3 0 4 0 2 1 23 0 0 := P (by decide)
lemma p1052 : M 1 2 3 0 2 1 0 1 24 0 0 := P (by decide)
lemma p1053 : M 2 2 1 0 1 0 0 1 25 0 0 := R (by decide)
lemma p1054 : M 1 2 2 0 1 1 0 1 25 0 1 := P (by decide)
lemma p1055 : M 1 2 2 0 1 1 0 1 26 0 1 := P (by decide)
lemma p1056 : M 2 2 2 0 1 2 0 1 25 0 1 := I 1 0 0 p1054 p1055
lemma p1057 : M 2 2 3 0 2 2 0 1 25 0 0 := K 0 0 0 p1053 p1056
lemma p1058 : M 3 2 3 0 2 3 0 1 24 0 0 := I 2 0 0 p1052 p1057
lemma p1059 : M 3 4 3 0 4 3 2 1 24 0 0 := J 3 0 0 p1058 (N 1 24 2 0 (U p486))
lemma p1060 : M 4 4 3 0 4 3 4 1 23 0 0 := I 4 0 0 p1051 p1059
lemma p1061 : M 7 4 3 0 4 3 10 1 20 0 0 := I 4 0 0 p1050 p1060
lemma p1062 : Aug 4 4 7 1 0 9 9 := Z 9 1 0 (V (U p334)) p218
lemma p1063 : M 7 4 7 1 13 3 9 1 20 0 0 := K 9 0 1 p1061 (N 1 20 0 3 (U (V p1062)))
lemma p1064 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U p577)) (V (U p956))
lemma p1065 : Aug 3 4 5 0 8 9 0 := Z 0 0 0 (V (U p395)) (V (U p880))
lemma p1066 : Aug 3 5 7 0 14 0 9 := Z 9 0 0 (V p1064) (V p1065)
lemma p1067 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U p669)) (V (U p669))
lemma p1068 : Aug 3 4 5 2 8 4 0 := Z 0 0 2 (V (U p499)) (V (U p1067))
lemma p1069 : Aug 3 4 4 1 1 4 5 := Z 5 1 0 (V (U p504)) (V (U p171))
lemma p1070 : Aug 4 4 5 1 7 9 1 := Z 1 0 1 (V (U p400)) (V (U p1069))
lemma p1071 : Aug 4 5 7 3 11 1 7 := Z 7 2 1 (V (U p1068)) (V p1070)
lemma p1072 : Aug 5 7 7 3 1 11 16 := Y 11 0 3 (U p1066) (U p1071)
lemma p1073 : M 7 9 7 4 24 0 25 1 20 0 0 := J 0 1 3 p1063 (N 1 20 4 0 (U p1072))
lemma p1074 : M 3 2 1 0 0 0 3 1 27 0 0 := R (by decide)
lemma p1075 : M 3 1 2 0 1 0 0 1 27 1 1 := Q (by decide)
lemma p1076 : M 3 2 2 0 1 0 3 1 27 0 1 := J 0 0 0 (N 1 27 0 1 (U (V p85))) p1075
lemma p1077 : M 3 2 3 0 1 0 3 1 27 0 0 := K 3 0 0 p1074 p1076
lemma p1078 : M 3 4 3 0 4 0 6 1 27 0 0 := J 0 0 0 p1077 (N 1 27 2 0 (U p577))
lemma p1079 : M 1 4 3 0 4 0 2 1 30 0 0 := P (by decide)
lemma p1080 : M 1 2 3 0 2 1 0 1 31 0 0 := P (by decide)
lemma p1081 : M 2 2 1 0 1 0 0 1 32 0 0 := R (by decide)
lemma p1082 : M 1 2 2 0 1 1 0 1 32 0 1 := P (by decide)
lemma p1083 : M 1 2 2 0 1 1 0 1 33 0 1 := P (by decide)
lemma p1084 : M 2 2 2 0 1 2 0 1 32 0 1 := I 1 0 0 p1082 p1083
lemma p1085 : M 2 2 3 0 2 2 0 1 32 0 0 := K 0 0 0 p1081 p1084
lemma p1086 : M 3 2 3 0 2 3 0 1 31 0 0 := I 2 0 0 p1080 p1085
lemma p1087 : M 3 4 3 0 4 3 2 1 31 0 0 := J 3 0 0 p1086 (N 1 31 2 0 (U p486))
lemma p1088 : M 4 4 3 0 4 3 4 1 30 0 0 := I 4 0 0 p1079 p1087
lemma p1089 : M 7 4 3 0 4 3 10 1 27 0 0 := I 4 0 0 p1078 p1088
lemma p1090 : M 7 4 7 1 13 3 9 1 27 0 0 := K 9 0 1 p1089 (N 1 27 0 3 (U (V p1062)))
lemma p1091 : M 7 9 7 4 24 0 25 1 27 0 0 := J 0 1 3 p1090 (N 1 27 4 0 (U p1072))
lemma p1092 : M 14 9 7 8 20 0 50 1 20 0 0 := I 20 4 4 p1073 p1091
lemma p1093 : Aug 3 4 4 0 4 3 6 := Y 3 0 0 (U p150) (U p150)
lemma p1094 : Aug 3 4 7 0 10 3 6 := Z 6 0 0 (V p578) p1093
lemma p1095 : Aug 4 7 7 1 3 9 15 := Y 9 0 1 (U p1094) p1062
lemma p1096 : Aug 7 7 9 4 25 26 0 := Z 0 1 3 (V (U p1095)) (U (V (U p1072)))
lemma p1097 : Aug 7 9 14 8 50 0 22 := Z 22 4 4 (V p1096) (V p1096)
lemma p1098 : Aug 3 3 4 3 2 2 0 := Z 0 3 0 (V (U p192)) (V (U p486))
lemma p1099 : Aug 3 4 7 3 10 1 2 := Z 2 3 0 (V p1098) p391
lemma p1100 : Aug 4 4 7 0 1 13 8 := Z 8 0 0 (V (U p396)) p393
lemma p1101 : Aug 4 7 7 3 2 10 10 := Y 10 3 0 (U p1099) p1100
lemma p1102 : Aug 3 4 5 0 7 6 3 := Z 3 0 0 (V (U p150)) (V (U p491))
lemma p1103 : Aug 3 5 7 0 16 3 6 := Z 6 0 0 (V (U p1064)) (V p1102)
lemma p1104 : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U p1068)) (V p898)
lemma p1105 : Aug 5 7 7 2 3 14 14 := Y 14 0 2 (U p1103) (U p1104)
lemma p1106 : Aug 7 7 9 5 24 24 0 := Z 0 3 2 (V (U p1101)) (V (U p1105))
lemma p1107 : Aug 7 9 14 10 48 0 19 := Z 19 5 5 (V p1106) (V p1106)
lemma p1108 : Aug 9 14 14 18 0 40 41 := Y 40 8 10 (U p1097) (U p1107)
lemma p1109 : M 14 9 21 26 61 0 32 1 20 0 0 := K 32 8 18 p1092 (N 1 20 0 7 (U (V p1108)))
lemma p1110 : M 34 9 21 61 26 0 78 1 0 0 0 := I 26 35 26 p1045 p1109
lemma p1111 : M 1 2 2 0 0 0 0 1 0 0 21 := P (by decide)
lemma p1112 : M 2 2 2 0 0 0 2 1 0 0 21 := I 0 0 0 p1111 (N 1 1 0 21 p43)
lemma p1113 : M 2 2 1 0 0 0 2 1 0 0 23 := R (by decide)
lemma p1114 : M 1 2 2 0 0 0 0 1 0 0 24 := P (by decide)
lemma p1115 : M 2 2 2 0 0 0 2 1 0 0 24 := I 0 0 0 p1114 (N 1 1 0 24 p43)
lemma p1116 : M 2 2 3 0 0 0 2 1 0 0 23 := K 2 0 0 p1113 p1115
lemma p1117 : M 2 2 5 0 0 0 2 1 0 0 21 := K 2 0 0 p1112 p1116
lemma p1118 : Aug 2 3 3 0 9 0 0 := Y 0 0 0 (U p85) (U p1014)
lemma p1119 : Aug 2 3 5 0 15 0 0 := Z 0 0 0 (V (U p1014)) p1118
lemma p1120 : M 2 5 5 0 15 0 2 1 0 0 21 := J 0 0 0 p1117 (N 1 0 2 21 p1119)
lemma p1121 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U p261)) (V p692)
lemma p1122 : M 4 5 5 0 15 1 5 1 0 0 21 := I 15 0 0 p1120 (N 1 2 0 21 p1121)
lemma p1123 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U p117)) p872
lemma p1124 : Aug 2 5 5 0 15 0 4 := Y 0 0 0 (U p952) p1123
lemma p1125 : Aug 4 5 5 0 15 1 7 := X 15 0 0 p1121 p1124
lemma p1126 : M 8 5 5 0 15 2 12 1 0 0 21 := I 15 0 0 p1122 (N 1 4 0 21 p1125)
lemma p1127 : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U p206)) (V (U p334))
lemma p1128 : Aug 4 5 8 2 0 18 5 := Z 5 1 1 (V p1127) (V p1127)
lemma p1129 : M 8 9 5 2 20 0 30 1 0 0 21 := J 0 0 2 p1126 (N 1 0 5 21 (U (V p1128)))
lemma p1130 : M 1 2 2 0 0 0 0 1 0 0 26 := P (by decide)
lemma p1131 : M 2 2 2 0 0 0 2 1 0 0 26 := I 0 0 0 p1130 (N 1 1 0 26 p43)
lemma p1132 : M 2 4 2 0 4 0 2 1 0 0 26 := J 0 0 0 p1131 (N 1 0 2 26 (U (V p260)))
lemma p1133 : M 4 4 2 0 4 0 6 1 0 0 26 := I 4 0 0 p1132 (N 1 2 0 26 (V p948))
lemma p1134 : M 2 4 1 0 0 1 2 1 0 0 28 := R (by decide)
lemma p1135 : M 2 4 1 0 0 1 2 1 0 0 29 := R (by decide)
lemma p1136 : M 2 4 1 0 2 0 2 1 0 0 30 := R (by decide)
lemma p1137 : M 2 4 2 0 2 1 2 1 0 0 29 := K 2 0 0 p1135 p1136
lemma p1138 : M 2 4 3 0 2 2 2 1 0 0 28 := K 2 0 0 p1134 p1137
lemma p1139 : M 4 4 3 2 0 3 4 1 0 0 28 := I 0 0 2 p1138 (N 1 2 0 28 (V p500))
lemma p1140 : M 4 4 5 2 4 3 4 1 0 0 26 := K 4 0 2 p1133 p1139
lemma p1141 : Aug 4 4 5 2 3 4 6 := Z 6 0 2 (V (U p329)) (U (V (U p918)))
lemma p1142 : M 8 4 5 4 2 6 10 1 0 0 26 := I 2 2 2 p1140 (N 1 4 0 26 (U p1141))
lemma p1143 : Aug 2 3 4 0 5 2 2 := Z 2 0 0 (V (U p117)) (V p66)
lemma p1144 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U p1143)) (V p742)
lemma p1145 : Aug 4 5 5 3 6 2 6 := Y 2 1 2 (U p278) (U p1144)
lemma p1146 : Aug 5 5 8 6 4 12 3 := Z 3 3 3 (V (U p1145)) (V (U p1145))
lemma p1147 : M 8 9 5 10 5 0 22 1 0 0 26 := J 0 4 6 p1142 (N 1 0 4 26 (U (V p1146)))
lemma p1148 : M 8 9 10 12 25 0 20 1 0 0 21 := K 20 2 10 p1129 p1147
lemma p1149 : Aug 2 4 4 0 4 3 3 := Y 3 0 0 p87 p3
lemma p1150 : Aug 2 2 4 0 0 0 4 := Z 4 0 0 p260 p260
lemma p1151 : Aug 2 4 4 0 4 0 6 := Y 0 0 0 p1150 (U p158)
lemma p1152 : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U p1149) (U p1151)
lemma p1153 : Aug 3 4 4 2 2 3 3 := Y 3 0 2 (U p1143) (U p210)
lemma p1154 : Aug 4 4 5 2 3 9 2 := Z 2 0 2 (V (U p1151)) (V (U p1153))
lemma p1155 : Aug 4 4 9 2 6 18 2 := Z 2 0 2 (V p1152) p1154
lemma p1156 : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V p138) (V p34)
lemma p1157 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U p187)) (V (U p192))
lemma p1158 : Aug 3 4 5 4 2 1 2 := Z 2 1 3 (V (U p504)) (V p1157)
lemma p1159 : Aug 4 5 5 5 5 1 3 := Y 1 1 4 (U p1156) (U p1158)
lemma p1160 : Aug 4 5 9 6 14 2 2 := Z 2 1 5 (V (U p1070)) p1159
lemma p1161 : Aug 4 9 9 8 32 0 4 := Y 0 2 6 (U p1155) p1160
lemma p1162 : Aug 3 3 6 0 1 5 6 := Z 6 0 0 p1019 p956
lemma p1163 : Aug 3 6 6 0 2 5 12 := Y 5 0 0 p1162 p1162
lemma p1164 : Aug 3 6 9 0 3 18 5 := Z 5 0 0 (V p1162) (V p1163)
lemma p1165 : Aug 3 4 6 0 0 9 6 := Z 6 0 0 (V (U p171)) p217
lemma p1166 : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U p171)) (V p1067)
lemma p1167 : Aug 3 5 6 3 0 6 4 := Z 4 1 2 (V (U p829)) (V p1166)
lemma p1168 : Aug 3 6 9 3 0 10 6 := Z 6 0 3 (V p1165) (V p1167)
lemma p1169 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V p573) (V p956)
lemma p1170 : Aug 3 3 6 0 0 6 6 := Z 6 0 0 p956 p956
lemma p1171 : Aug 3 3 6 0 2 6 5 := Z 5 0 0 p573 p573
lemma p1172 : Aug 3 6 6 0 2 6 11 := Y 6 0 0 p1170 p1171
lemma p1173 : Aug 3 6 9 0 3 9 11 := Z 11 0 0 (V p1169) p1172
lemma p1174 : Aug 6 6 9 3 0 19 17 := X 0 3 0 p1168 p1173
lemma p1175 : Aug 6 9 9 3 37 0 22 := Y 0 0 3 (U p1164) (U p1174)
lemma p1176 : Aug 9 9 10 11 0 26 29 := Z 29 8 3 (V (U p1161)) (V (U p1175))
lemma p1177 : M 17 9 10 23 14 0 49 1 0 0 21 := I 14 12 11 p1148 (N 1 8 0 21 (U p1176))
lemma p1178 : M 1 2 2 0 0 0 0 1 0 0 31 := P (by decide)
lemma p1179 : M 3 2 2 0 0 0 4 1 0 0 31 := I 0 0 0 p1178 (N 1 1 0 31 p260)
lemma p1180 : M 3 4 2 0 4 0 4 1 0 0 31 := J 0 0 0 p1179 (N 1 0 2 31 (U (V p323)))
lemma p1181 : M 3 4 1 0 2 0 4 1 0 0 33 := R (by decide)
lemma p1182 : M 1 2 2 0 0 0 0 1 0 0 34 := P (by decide)
lemma p1183 : M 3 2 2 0 0 2 2 1 0 0 34 := I 0 0 0 p1182 (N 1 1 0 34 p44)
lemma p1184 : M 3 4 2 1 1 1 3 1 0 0 34 := J 1 0 1 p1183 (N 1 0 2 34 (U (V p21)))
lemma p1185 : M 3 4 3 1 3 1 3 1 0 0 33 := K 3 0 1 p1181 p1184
lemma p1186 : M 3 4 5 1 7 1 3 1 0 0 31 := K 3 0 1 p1180 p1185
lemma p1187 : Aug 3 3 5 1 4 8 0 := Z 0 1 0 (V (U p90)) (V (U p1019))
lemma p1188 : Aug 3 5 5 1 13 1 4 := Z 4 0 1 (V (U p984)) (V (U p1187))
lemma p1189 : M 3 9 5 2 20 0 7 1 0 0 31 := J 0 1 1 p1186 (N 1 0 4 31 p1188)
lemma p1190 : M 1 2 2 0 0 0 0 1 0 0 36 := P (by decide)
lemma p1191 : M 3 2 2 0 0 0 4 1 0 0 36 := I 0 0 0 p1190 (N 1 1 0 36 p260)
lemma p1192 : M 3 4 2 0 4 0 4 1 0 0 36 := J 0 0 0 p1191 (N 1 0 2 36 (U (V p323)))
lemma p1193 : M 3 4 1 0 2 0 4 1 0 0 38 := R (by decide)
lemma p1194 : M 1 2 2 0 0 0 0 1 0 0 39 := P (by decide)
lemma p1195 : M 3 2 2 0 0 2 2 1 0 0 39 := I 0 0 0 p1194 (N 1 1 0 39 p44)
lemma p1196 : M 3 4 2 1 1 1 3 1 0 0 39 := J 1 0 1 p1195 (N 1 0 2 39 (U (V p21)))
lemma p1197 : M 3 4 3 1 3 1 3 1 0 0 38 := K 3 0 1 p1193 p1196
lemma p1198 : M 3 4 5 1 7 1 3 1 0 0 36 := K 3 0 1 p1192 p1197
lemma p1199 : M 3 9 5 2 20 0 7 1 0 0 36 := J 0 1 1 p1198 (N 1 0 4 36 p1188)
lemma p1200 : M 3 9 10 4 40 0 5 1 0 0 31 := K 5 2 2 p1189 p1199
lemma p1201 : Aug 4 4 8 0 0 16 8 := Z 8 0 0 p379 p379
lemma p1202 : Aug 4 5 8 0 20 0 10 := Z 10 0 0 (V p898) (V p898)
lemma p1203 : Aug 4 8 9 0 36 18 0 := Z 0 0 0 (V (U p1201)) (V p1202)
lemma p1204 : Aug 4 9 14 0 63 0 18 := Z 18 0 0 (V p1039) (V p1203)
lemma p1205 : Aug 2 3 6 0 0 6 3 := Z 3 0 0 p577 p577
lemma p1206 : Aug 2 4 6 1 0 5 3 := Z 3 1 0 (V p99) (V p395)
lemma p1207 : Aug 2 6 7 1 0 6 5 := Z 5 0 1 (V p1205) (V p1206)
lemma p1208 : Aug 2 6 14 2 0 12 4 := Z 4 1 1 p1207 p1207
lemma p1209 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V p30) p171
lemma p1210 : Aug 2 4 6 0 12 0 4 := Z 4 0 0 (V p505) (V p505)
lemma p1211 : Aug 2 6 7 0 21 7 0 := Z 0 0 0 (V p1209) (V p1210)
lemma p1212 : Aug 2 4 7 0 14 7 0 := Z 0 0 0 (V p171) (V p392)
lemma p1213 : Aug 2 7 8 0 28 0 7 := Z 7 0 0 (V p1212) (V p1212)
lemma p1214 : Aug 2 7 14 0 49 0 7 := Z 7 0 0 (V p1211) p1213
lemma p1215 : Aug 2 3 7 0 14 0 2 := Z 2 0 0 p872 p1030
lemma p1216 : Aug 2 4 7 0 14 0 4 := Z 4 0 0 (V p505) p392
lemma p1217 : Aug 2 7 7 0 28 0 6 := Y 0 0 0 p1215 p1216
lemma p1218 : Aug 2 3 7 0 11 2 2 := Z 2 0 0 p872 p1143
lemma p1219 : Aug 2 4 7 0 10 2 4 := Z 4 0 0 (V p994) p220
lemma p1220 : Aug 2 7 7 0 21 2 6 := Y 2 0 0 p1218 p1219
lemma p1221 : Aug 2 7 14 0 49 2 6 := Z 6 0 0 p1217 p1220
lemma p1222 : Aug 4 7 14 0 49 2 13 := X 49 0 0 p1214 p1221
lemma p1223 : Aug 6 7 14 0 49 2 20 := X 49 0 0 p1214 p1222
lemma p1224 : Aug 6 9 14 2 61 0 24 := Y 0 2 0 (U p1208) p1223
lemma p1225 : Aug 9 10 14 2 0 61 42 := Y 61 0 2 (U p1204) (U p1224)
lemma p1226 : M 17 9 10 6 38 0 66 1 0 0 31 := I 38 4 2 p1200 (N 1 3 0 31 (U (V p1225)))
lemma p1227 : M 17 9 20 29 52 0 43 1 0 0 21 := K 43 23 6 p1177 p1226
lemma p1228 : Aug 5 5 8 0 2 14 15 := Z 15 0 0 (V (U p1125)) (V (U p1125))
lemma p1229 : Aug 5 8 9 2 32 20 0 := Z 0 2 0 (V (U p1128)) (V (U p1228))
lemma p1230 : Aug 4 5 8 4 6 12 2 := Z 2 2 2 (V p1141) (V p1141)
lemma p1231 : Aug 5 8 9 10 24 5 0 := Z 0 4 6 (V (U p1230)) (V (U p1146))
lemma p1232 : Aug 8 9 10 12 25 0 22 := Z 22 2 10 (V (U p1229)) (V (U p1231))
lemma p1233 : Aug 4 5 9 5 10 12 0 := Z 0 2 3 (V (U p1141)) (V p1145)
lemma p1234 : Aug 2 4 5 3 4 0 1 := Z 1 1 2 (V p6) (V p726)
lemma p1235 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U p150)) (V (U p742))
lemma p1236 : Aug 4 5 5 5 5 2 2 := Y 2 3 2 (U p1234) (U p1235)
lemma p1237 : Aug 2 5 5 3 5 0 2 := Y 0 1 2 p22 p36
lemma p1238 : Aug 3 3 5 1 3 4 3 := Z 3 1 0 (V (U p724)) p670
lemma p1239 : Aug 3 5 5 2 6 2 5 := Y 2 1 1 (U p799) (U p1238)
lemma p1240 : Aug 5 5 5 5 3 4 5 := X 3 3 2 (V p1237) p1239
lemma p1241 : Aug 5 5 9 10 5 6 0 := Z 0 5 5 (V (U p1236)) p1240
lemma p1242 : Aug 5 9 9 15 18 0 0 := Y 0 5 10 (U p1233) (U p1241)
lemma p1243 : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U p329)) (V (U p391))
lemma p1244 : Aug 2 4 5 2 6 0 2 := Z 2 1 1 (V p6) (V p580)
lemma p1245 : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U p505)) (V p576)
lemma p1246 : Aug 4 5 5 3 1 5 7 := Y 5 2 1 (U p1244) (U p1245)
lemma p1247 : Aug 4 5 9 3 3 15 5 := Z 5 0 3 (V p1243) (V p1246)
lemma p1248 : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V p138) (V p150)
lemma p1249 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U p691)) (V (U p872))
lemma p1250 : Aug 3 4 5 3 2 6 0 := Z 0 3 0 (V (U p257)) (V p1249)
lemma p1251 : Aug 4 5 5 3 11 2 2 := Y 2 0 3 (U p1248) (U p1250)
lemma p1252 : Aug 2 5 5 0 10 0 6 := Y 0 0 0 (U p952) p955
lemma p1253 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma p1254 : Aug 2 5 5 0 10 1 5 := Y 1 0 0 (U p67) p188
lemma p1255 : Aug 3 5 5 0 10 1 8 := X 10 0 0 p1253 p1254
lemma p1256 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U p1252) (U p1255)
lemma p1257 : Aug 5 5 9 3 3 12 11 := Z 11 3 0 (V (U p1251)) p1256
lemma p1258 : Aug 5 9 9 6 27 0 16 := Y 0 3 3 (U p1247) (U p1257)
lemma p1259 : Aug 9 9 10 21 0 16 12 := Z 12 15 6 (V (U p1242)) (V (U p1258))
lemma p1260 : Aug 9 10 17 33 0 34 4 := Z 4 12 21 (V (U p1232)) (V p1259)
lemma p1261 : Aug 8 9 10 4 40 0 30 := Z 30 2 2 (V (U p1229)) (V (U p1229))
lemma p1262 : Aug 9 9 10 12 0 32 21 := Z 21 6 6 (V (U p1258)) (V (U p1258))
lemma p1263 : Aug 9 10 17 16 0 51 28 := Z 28 4 12 (V (U p1261)) (V p1262)
lemma p1264 : Aug 9 17 20 49 0 32 18 := Z 18 33 16 (V p1260) (V p1263)
lemma p1265 : M 34 9 20 78 3 0 61 1 0 0 21 := I 3 29 49 p1227 (N 1 17 0 21 (U p1264))
lemma p1266 : M 34 9 41 139 29 0 0 1 0 0 0 := K 0 61 78 p1110 p1265
lemma p1267 : M 1 3 2 0 0 0 1 0 0 0 0 := P (by decide)
lemma p1268 : M 2 2 2 0 0 0 2 0 1 0 0 := K 2 0 0 p561 p562
lemma p1269 : M 2 3 2 0 0 0 4 0 1 0 0 := J 0 0 0 p1268 (N 0 1 2 0 (U p43))
lemma p1270 : M 3 3 2 0 0 0 5 0 0 0 0 := I 0 0 0 p1267 p1269
lemma p1271 : M 3 3 5 3 0 0 2 0 0 0 0 := K 2 0 3 p1270 (N 0 0 0 2 p662)
lemma p1272 : M 2 2 1 0 0 0 2 0 3 0 0 := R (by decide)
lemma p1273 : M 2 2 1 0 0 0 2 0 3 0 1 := R (by decide)
lemma p1274 : M 2 2 2 0 0 0 2 0 3 0 0 := K 2 0 0 p1272 p1273
lemma p1275 : M 2 3 2 0 0 0 4 0 3 0 0 := J 0 0 0 p1274 (N 0 3 2 0 (U p43))
lemma p1276 : M 2 2 1 0 0 0 2 0 5 0 0 := R (by decide)
lemma p1277 : M 2 2 1 0 0 0 2 0 5 0 1 := R (by decide)
lemma p1278 : M 2 2 2 0 0 0 2 0 5 0 0 := K 2 0 0 p1276 p1277
lemma p1279 : M 2 3 2 0 0 0 4 0 5 0 0 := J 0 0 0 p1278 (N 0 5 2 0 (U p43))
lemma p1280 : M 4 3 2 0 0 0 8 0 3 0 0 := I 0 0 0 p1275 p1279
lemma p1281 : M 4 3 5 0 3 0 8 0 3 0 0 := K 8 0 0 p1280 (N 0 3 0 2 (U (V p881)))
lemma p1282 : M 7 3 5 3 0 0 10 0 0 0 0 := I 0 3 0 p1271 p1281
lemma p1283 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U p187)) (V p573)
lemma p1284 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U p1283)) (V (U p1283))
lemma p1285 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V p914) (V p171)
lemma p1286 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U p187)) (V (U p661))
lemma p1287 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U p1249)) (V (U p1286))
lemma p1288 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U p1285) (U p1287)
lemma p1289 : Aug 5 6 7 0 16 3 16 := Z 16 0 0 (V (U p1284)) (V (U p1288))
lemma p1290 : M 7 9 5 3 16 0 26 0 0 0 0 := J 0 3 0 p1282 (N 0 0 3 0 (U (V (U p1289))))
lemma p1291 : M 7 9 12 8 40 0 21 0 0 0 0 := K 21 3 5 p1290 (N 0 0 0 5 (V p1106))
lemma p1292 : Aug 4 4 7 2 2 9 6 := Z 6 0 2 (V (U p391)) p332
lemma p1293 : Aug 4 4 7 1 1 10 8 := Z 8 1 0 (V (U p589)) p221
lemma p1294 : Aug 4 7 8 3 3 14 8 := Z 8 2 1 (V p1292) (V p1293)
lemma p1295 : Aug 3 5 7 3 15 0 3 := Z 3 1 2 (V (U p574)) (V p1068)
lemma p1296 : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V p158) (V p499)
lemma p1297 : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U p171)) (V p996)
lemma p1298 : Aug 4 5 5 0 10 2 10 := Y 2 0 0 (U p1296) (U p1297)
lemma p1299 : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U p1255)) (V (U p1298))
lemma p1300 : Aug 5 7 8 3 3 13 15 := Z 15 3 0 (V (U p1295)) (V p1299)
lemma p1301 : Aug 7 8 9 6 27 23 0 := Z 0 3 3 (V (U p1294)) (V (U p1300))
lemma p1302 : M 7 9 20 14 67 0 15 0 0 0 0 := K 15 8 6 p1291 (N 0 0 0 12 (V p1301))
lemma p1303 : Aug 7 9 21 15 72 0 14 := Z 14 5 10 (V p1106) p1107
lemma p1304 : M 7 9 41 29 139 0 0 0 0 0 0 := K 0 14 15 p1302 (N 0 0 0 20 p1303)
lemma p1305 : Aug 9 41 41 170 0 0 0 := (U (combine (by decide) p1266 p1304))
lemma p1306 : Aug 3 4 7 0 14 0 6 := Z 6 0 0 (V p578) p396
lemma p1307 : Aug 4 4 7 0 0 14 8 := Z 8 0 0 (V (U p396)) p379
lemma p1308 : Aug 4 7 7 0 0 14 14 := Z 14 0 0 (V (U p1306)) (V p1307)
lemma p1309 : Aug 2 4 4 2 6 0 1 := Z 1 1 1 (V (U p6)) (V (U p6))
lemma p1310 : Aug 4 4 7 5 1 9 1 := Z 1 3 2 (V (U p258)) (V p332)
lemma p1311 : Aug 4 7 7 5 1 7 9 := Z 9 0 5 (V (U p1306)) (V p1310)
lemma p1312 : Aug 4 7 14 5 1 21 9 := Z 9 0 5 p1308 p1311
lemma p1313 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U p86)) (V p872)
lemma p1314 : Aug 2 4 5 0 7 4 2 := Z 2 0 0 (V p138) (V p1143)
lemma p1315 : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V p1313) (V p1314)
lemma p1316 : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U p66)) (V p669)
lemma p1317 : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V p1316) (V p896)
lemma p1318 : Aug 4 5 7 1 15 2 8 := X 15 0 1 p1315 p1317
lemma p1319 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma p1320 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U p86)) (V p661)
lemma p1321 : Aug 3 5 5 0 10 3 6 := Z 6 0 0 (V (U p1320)) (V p660)
lemma p1322 : Aug 3 5 5 0 15 0 6 := Z 6 0 0 (V (U p1320)) (V (U p1064))
lemma p1323 : Aug 3 5 10 0 25 3 6 := Z 6 0 0 p1321 p1322
lemma p1324 : Aug 4 5 10 0 25 0 10 := Z 10 0 0 (V p898) p899
lemma p1325 : Aug 5 7 10 0 3 25 16 := Y 25 0 0 (U p1323) (U p1324)
lemma p1326 : Aug 5 7 14 1 5 33 15 := Z 15 1 0 (V (U p1318)) p1325
lemma p1327 : Aug 7 9 14 6 54 0 24 := Y 0 5 1 (U p1312) (U p1326)
lemma p1328 : Aug 9 14 14 12 0 48 48 := Z 48 6 6 (V (U p1327)) (V (U p1327))
lemma p1329 : Aug 9 14 21 18 0 72 42 := Z 42 6 12 (V (U p1327)) p1328
lemma p1330 : Aug 9 14 35 30 0 120 30 := Z 30 12 18 p1328 p1329
lemma p1331 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U p99)) (V (U p1286))
lemma p1332 : Aug 3 5 7 2 17 0 4 := Z 4 1 1 (V (U p574)) (V p1331)
lemma p1333 : Aug 4 5 7 1 18 1 7 := Z 7 0 1 (V (U p1065)) (V (U p1070))
lemma p1334 : Aug 4 4 7 3 2 11 3 := Z 3 1 2 (V (U p506)) (V p332)
lemma p1335 : Aug 4 7 7 3 2 9 11 := Z 11 0 3 (V (U p1306)) (V p1334)
lemma p1336 : Aug 4 7 14 3 2 23 11 := Z 11 0 3 p1308 p1335
lemma p1337 : Aug 5 7 14 2 3 33 14 := Z 14 2 0 (V (U p1104)) p1325
lemma p1338 : Aug 7 9 14 5 56 0 25 := Y 0 3 2 (U p1336) (U p1337)
lemma p1339 : Aug 7 9 21 9 81 0 21 := Z 21 4 5 (V p1096) p1338
lemma p1340 : Aug 9 21 21 27 0 63 63 := Z 63 9 18 (V (U p1339)) (V p1329)
lemma p1341 : Aug 9 21 35 45 0 105 45 := Z 45 18 27 (V p1329) p1340
lemma p1342 : Aug 9 35 35 75 0 75 75 := Z 75 30 45 (V p1330) (V p1341)
lemma p1343 : Aug 9 35 70 150 0 150 0 := Z 0 75 75 p1342 p1342
lemma p1344 : Aug 9 70 70 300 0 0 0 := Z 0 150 150 (V p1343) (V p1343)
lemma p1345 : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U p547)) (V p393)
lemma p1346 : Aug 4 6 8 1 1 14 11 := Z 11 0 1 (V p1038) (V p1345)
lemma p1347 : Aug 2 5 8 0 20 0 5 := Z 5 0 0 (V p896) (V p896)
lemma p1348 : Aug 2 4 5 1 7 3 1 := Z 1 0 1 (V (U p59)) (V p34)
lemma p1349 : Aug 2 5 8 1 19 1 3 := Z 3 0 1 (V p1031) (V p1348)
lemma p1350 : Aug 4 5 8 1 19 1 8 := X 19 0 1 p1347 p1349
lemma p1351 : Aug 5 6 8 1 1 19 13 := Y 19 0 1 (U p1347) (U p1350)
lemma p1352 : Aug 6 8 9 2 33 24 0 := Z 0 1 1 (V (U p1346)) (V (U p1351))
lemma p1353 : Aug 8 9 12 4 48 0 31 := Z 31 2 2 (V (U p1352)) (V (U p1352))
lemma p1354 : Aug 2 3 7 0 12 6 0 := Z 0 0 0 (V p872) p505
lemma p1355 : Aug 2 4 4 0 6 2 3 := Z 3 0 0 (V p3) (V p3)
lemma p1356 : Aug 2 4 7 0 9 6 2 := Z 2 0 0 (V p150) (V p1355)
lemma p1357 : Aug 2 4 7 0 16 6 0 := Z 0 0 0 (V p171) (V p206)
lemma p1358 : Aug 9 12 14 4 0 59 48 := Y 59 2 2 (U p1224) (U p1224)
lemma p1359 : Aug 9 12 22 8 0 90 44 := Z 44 4 4 (V (U p1353)) p1358
lemma p1360 : Aug 4 6 8 0 0 16 12 := Z 12 0 0 (V p1038) (V p1038)
lemma p1361 : Aug 5 6 8 0 0 20 15 := Z 15 0 0 (V (U p899)) (V (U p899))
lemma p1362 : Aug 6 8 9 0 36 27 0 := Z 0 0 0 (V (U p1360)) (V (U p1361))
lemma p1363 : Aug 8 9 10 0 45 0 36 := Z 36 0 0 (V (U p1203)) (V (U p1362))
lemma p1364 : Aug 9 10 14 0 0 63 45 := Z 45 0 0 (V (U p1042)) (V (U p1363))
lemma p1365 : Aug 6 9 14 0 63 0 27 := Z 27 0 0 (V p1041) (V p1362)
lemma p1366 : Aug 9 12 14 2 0 61 51 := Y 61 0 2 (U p1365) (U p1224)
lemma p1367 : Aug 9 14 22 2 0 96 61 := Z 61 0 2 (V p1364) (V p1366)
lemma p1368 : Aug 9 22 26 10 0 105 88 := Z 88 8 2 (V p1359) (V p1367)
lemma p1369 : Aug 4 5 6 0 0 12 10 := Z 10 0 0 (V (U p950)) (V (U p950))
lemma p1370 : Aug 3 4 5 3 7 1 1 := Z 1 2 1 (V (U p726)) (V (U p576))
lemma p1371 : Aug 4 5 6 3 1 7 7 := Z 7 0 3 (V (U p950)) (V (U p1370))
lemma p1372 : Aug 4 5 12 3 1 19 7 := Z 7 0 3 p1369 p1371
lemma p1373 : Aug 2 5 5 1 10 0 4 := Z 4 0 1 (V p895) (V p1316)
lemma p1374 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V p896) p897
lemma p1375 : Aug 5 5 10 0 3 25 11 := Y 25 0 0 (U p1374) (U p1323)
lemma p1376 : Aug 5 5 12 1 3 29 10 := Z 10 1 0 (V (U p1373)) p1375
lemma p1377 : Aug 5 9 12 4 48 0 17 := Y 0 3 1 (U p1372) (U p1376)
lemma p1378 : Aug 9 12 13 8 0 48 44 := Z 44 4 4 (V (U p1377)) (V (U p1353))
lemma p1379 : Aug 2 3 7 0 0 7 3 := Z 3 0 0 p577 p395
lemma p1380 : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V p158) (V p98)
lemma p1381 : Aug 2 4 7 1 0 6 3 := Z 3 0 1 (V p395) p1380
lemma p1382 : Aug 2 7 7 1 0 6 6 := Z 6 0 1 (V p1379) (V p1381)
lemma p1383 : Aug 2 7 7 2 0 5 5 := Z 5 1 1 (V p847) (V p1381)
lemma p1384 : Aug 2 7 14 3 0 11 4 := Z 4 1 2 p1382 p1383
lemma p1385 : Aug 3 3 7 0 9 12 0 := Z 0 0 0 (V (U p956)) p578
lemma p1386 : Aug 3 4 7 0 9 9 3 := Z 3 0 0 (V (U p491)) (V p1093)
lemma p1387 : Aug 3 7 7 0 21 3 9 := Z 9 0 0 (V (U p1385)) (V p1386)
lemma p1388 : Aug 3 4 7 0 16 9 0 := Z 0 0 0 (V (U p881)) (V p396)
lemma p1389 : Aug 3 7 7 0 28 0 9 := Z 9 0 0 (V (U p1385)) (V p1388)
lemma p1390 : Aug 3 7 14 0 49 3 9 := Z 9 0 0 p1387 p1389
lemma p1391 : Aug 4 6 7 0 21 14 0 := Z 0 0 0 (V (U p1165)) (V (U p1038))
lemma p1392 : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U p217)) (V (U p379))
lemma p1393 : Aug 4 7 8 0 28 0 14 := Z 14 0 0 (V p1392) (V p1392)
lemma p1394 : Aug 4 7 14 0 49 0 14 := Z 14 0 0 (V p1391) p1393
lemma p1395 : Aug 7 7 14 0 3 49 23 := Y 49 0 0 (U p1390) (U p1394)
lemma p1396 : Aug 7 9 14 3 60 0 27 := Y 0 3 0 (U p1384) (U p1395)
lemma p1397 : Aug 9 13 14 5 0 58 51 := Y 58 2 3 (U p1224) (U p1396)
lemma p1398 : Aug 9 13 26 13 0 102 43 := Z 43 8 5 (V p1378) p1397
lemma p1399 : Aug 2 4 7 0 0 7 4 := Z 4 0 0 (V p395) p378
lemma p1400 : Aug 2 7 8 1 0 7 6 := Z 6 0 1 (V p1399) (V p1381)
lemma p1401 : Aug 2 8 14 2 0 12 6 := Z 6 1 1 (V p1400) (V p1400)
lemma p1402 : Aug 7 8 14 0 2 49 27 := Y 49 0 0 (U p1394) (U p1222)
lemma p1403 : Aug 8 9 14 2 61 0 33 := Y 0 2 0 (U p1401) (U p1402)
lemma p1404 : Aug 9 14 14 2 0 60 61 := Z 61 0 2 (V (U p1365)) (V (U p1403))
lemma p1405 : Aug 9 14 26 4 0 111 59 := Z 59 2 2 (V p1366) p1404
lemma p1406 : Aug 9 26 27 17 0 102 98 := Z 98 13 4 (V p1398) (V p1405)
lemma p1407 : Aug 9 26 49 27 0 190 88 := Z 88 10 17 (V p1368) p1406
lemma p1408 : Aug 9 49 52 54 0 176 163 := Z 163 27 27 (V p1407) (V p1407)
lemma p1409 : Aug 3 3 6 0 0 12 3 := Z 3 0 0 (V p956) (V p956)
lemma p1410 : Aug 3 6 6 0 0 6 12 := Z 12 0 0 (V p1409) (V p1409)
lemma p1411 : Aug 3 6 12 0 0 24 6 := Z 6 0 0 (V p1410) (V p1410)
lemma p1412 : Aug 3 4 6 0 0 12 4 := Z 4 0 0 (V p880) (V p880)
lemma p1413 : Aug 3 6 7 0 0 7 12 := Z 12 0 0 (V p1409) (V p1412)
lemma p1414 : Aug 3 7 12 0 0 24 7 := Z 7 0 0 (V p1413) (V p1413)
lemma p1415 : Aug 3 12 13 0 0 13 24 := Z 24 0 0 (V p1411) (V p1414)
lemma p1416 : Aug 3 3 6 3 0 8 0 := Z 0 0 3 (V p956) (V p662)
lemma p1417 : Aug 3 6 6 3 1 3 8 := Z 8 0 3 (V p1169) (V p1416)
lemma p1418 : Aug 3 6 12 3 1 20 3 := Z 3 0 3 (V p1410) (V p1417)
lemma p1419 : Aug 3 4 6 1 1 10 3 := Z 3 0 1 (V p880) (V p922)
lemma p1420 : Aug 3 6 7 1 2 6 10 := Z 10 0 1 (V p1169) (V p1419)
lemma p1421 : Aug 3 7 12 1 2 22 6 := Z 6 0 1 (V p1413) (V p1420)
lemma p1422 : Aug 3 12 13 4 3 9 19 := Z 19 3 1 (V p1418) (V p1421)
lemma p1423 : Aug 3 13 24 4 3 43 9 := Z 9 0 4 (V p1415) (V p1422)
lemma p1424 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 p117 p30
lemma p1425 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V p171) (V p1030)
lemma p1426 : Aug 2 6 6 0 21 0 5 := Z 5 0 0 (V (U p1424)) (V p1425)
lemma p1427 : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U p1030)) (V (U p1030))
lemma p1428 : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U p1427)) (V (U p217))
lemma p1429 : Aug 4 6 6 0 21 0 10 := Z 10 0 0 (V (U p1285)) (V (U p1428))
lemma p1430 : Aug 6 6 6 0 0 15 21 := Z 21 0 0 (V (U p1426)) (V (U p1429))
lemma p1431 : Aug 6 6 12 0 0 30 21 := Z 21 0 0 p1430 p1430
lemma p1432 : Aug 4 6 7 0 23 1 10 := Z 10 0 0 (V (U p1287)) (V (U p1428))
lemma p1433 : Aug 6 7 8 0 2 20 23 := Z 23 0 0 (V (U p1432)) (V (U p1432))
lemma p1434 : Aug 6 7 12 0 3 30 23 := Z 23 0 0 (V (U p1432)) p1433
lemma p1435 : Aug 6 12 13 0 3 44 30 := Z 30 0 0 (V p1431) (V p1434)
lemma p1436 : Aug 3 3 4 3 0 4 0 := Z 0 0 3 (V (U p661)) (V (U p192))
lemma p1437 : Aug 3 4 6 3 5 6 0 := Z 0 0 3 (V p1249) (V (U p1436))
lemma p1438 : Aug 3 6 8 3 17 0 6 := Z 6 0 3 (V p882) (V p1437)
lemma p1439 : Aug 4 6 8 0 20 0 14 := Z 14 0 0 (V p1428) (V p1428)
lemma p1440 : Aug 6 7 8 3 0 17 20 := Y 17 3 0 (U p1438) (U p1439)
lemma p1441 : Aug 6 7 12 3 1 27 20 := Z 20 0 3 (V (U p1432)) p1440
lemma p1442 : Aug 6 12 13 3 1 41 27 := Z 27 0 3 (V p1431) (V p1441)
lemma p1443 : Aug 6 13 24 3 4 57 41 := Z 41 0 3 (V p1435) (V p1442)
lemma p1444 : Aug 9 13 24 7 0 100 50 := X 0 4 3 p1423 p1443
lemma p1445 : Aug 6 9 12 0 54 0 27 := Z 27 0 0 (V p1041) (V p1041)
lemma p1446 : Aug 8 9 12 0 54 0 36 := Z 36 0 0 (V (U p1362)) (V (U p1362))
lemma p1447 : Aug 9 12 14 0 0 63 54 := Z 54 0 0 (V (U p1445)) (V (U p1446))
lemma p1448 : Aug 9 14 24 2 0 105 61 := Z 61 0 2 (V p1447) (V p1366)
lemma p1449 : Aug 9 24 27 9 0 111 98 := Z 98 7 2 (V p1444) (V p1448)
lemma p1450 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U p661)) (V p956)
lemma p1451 : Aug 3 5 6 0 0 6 10 := Z 10 0 0 (V p1450) (V p1450)
lemma p1452 : Aug 3 6 11 3 1 18 3 := Z 3 0 3 (V p1451) (V p1417)
lemma p1453 : Aug 3 5 7 0 0 7 10 := Z 10 0 0 (V p1450) (V p915)
lemma p1454 : Aug 3 7 11 1 2 20 6 := Z 6 0 1 (V p1453) (V p1420)
lemma p1455 : Aug 3 11 13 4 3 9 17 := Z 17 3 1 (V p1452) (V p1454)
lemma p1456 : Aug 5 6 11 0 26 4 16 := Z 16 0 0 (V (U p1288)) p1289
lemma p1457 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V p158) (V p99)
lemma p1458 : Aug 2 4 5 2 0 3 2 := Z 2 1 1 (V p98) (V p99)
lemma p1459 : Aug 2 5 8 3 0 5 2 := Z 2 1 2 (V p1457) (V p1458)
lemma p1460 : Aug 2 4 8 0 20 0 3 := Z 3 0 0 p206 p206
lemma p1461 : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U p150)) (V (U p489))
lemma p1462 : Aug 3 4 4 0 12 0 3 := Z 3 0 0 (V (U p489)) (V (U p489))
lemma p1463 : Aug 3 4 8 0 20 3 3 := Z 3 0 0 p1461 p1462
lemma p1464 : Aug 4 5 8 0 3 20 6 := Y 20 0 0 (U p1460) (U p1463)
lemma p1465 : Aug 5 6 8 3 25 0 8 := Y 0 3 0 (U p1459) (U p1464)
lemma p1466 : Aug 4 6 6 0 15 0 14 := Z 14 0 0 (V (U p1425)) (V p1428)
lemma p1467 : Aug 6 6 8 0 0 28 15 := Z 15 0 0 (V (U p1466)) (V (U p1466))
lemma p1468 : Aug 6 8 11 3 0 23 25 := Z 25 3 0 (V (U p1465)) (V p1467)
lemma p1469 : Aug 6 11 13 3 4 41 23 := Z 23 0 3 (V (U p1456)) (V p1468)
lemma p1470 : Aug 9 11 13 7 0 50 40 := X 0 4 3 p1455 p1469
lemma p1471 : Aug 9 13 14 3 0 60 54 := Y 60 0 3 (U p1365) (U p1396)
lemma p1472 : Aug 9 13 25 10 0 100 47 := Z 47 7 3 (V p1470) p1471
lemma p1473 : Aug 9 14 25 5 0 105 58 := Z 58 2 3 (V p1366) (V p1471)
lemma p1474 : Aug 9 25 27 15 0 105 95 := Z 95 10 5 (V p1472) (V p1473)
lemma p1475 : Aug 9 27 49 24 0 193 96 := Z 96 9 15 (V p1449) (V p1474)
lemma p1476 : Aug 9 49 53 51 0 184 166 := Z 166 27 24 (V p1407) (V p1475)
lemma p1477 : Aug 9 49 105 105 0 360 112 := Z 112 54 51 p1408 p1476
lemma p1478 : Aug 2 5 7 1 0 6 4 := Z 4 0 1 (V p953) (V p1457)
lemma p1479 : Aug 2 5 7 2 0 5 3 := Z 3 1 1 (V p700) (V p1457)
lemma p1480 : Aug 2 5 14 3 0 11 2 := Z 2 1 2 p1478 p1479
lemma p1481 : Aug 5 7 14 0 49 3 16 := X 49 0 0 p1214 p1390
lemma p1482 : Aug 5 9 14 3 60 0 18 := Y 0 3 0 (U p1480) p1481
lemma p1483 : Aug 9 11 14 3 0 60 45 := Y 60 3 0 (U p1482) (U p1365)
lemma p1484 : Aug 9 14 21 3 0 90 60 := Z 60 0 3 (V p1364) (V p1483)
lemma p1485 : Aug 9 14 14 4 0 57 59 := Z 59 2 2 (V (U p1224)) (V (U p1403))
lemma p1486 : Aug 9 14 21 9 0 84 52 := Z 52 5 4 (V (U p1338)) (V p1485)
lemma p1487 : Aug 9 21 28 12 0 112 81 := Z 81 3 9 (V p1484) (V p1486)
lemma p1488 : Aug 4 7 14 0 0 28 14 := Z 14 0 0 p1308 p1308
lemma p1489 : Aug 4 6 7 1 1 12 11 := Z 11 0 1 (V (U p893)) (V p1345)
lemma p1490 : Aug 4 7 8 0 2 16 13 := Z 13 0 0 (V p1100) (V p1100)
lemma p1491 : Aug 4 7 14 1 3 27 12 := Z 12 1 0 (V p1489) p1490
lemma p1492 : Aug 4 14 14 1 3 26 27 := Z 27 0 1 (V p1488) (V p1491)
lemma p1493 : Aug 5 6 14 0 0 35 15 := Z 15 0 0 p900 p1361
lemma p1494 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V p99) (V p99)
lemma p1495 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 p486 p872
lemma p1496 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U p1209) (U p1495)
lemma p1497 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U p1494) (U p1496)
lemma p1498 : Aug 5 6 8 2 0 17 13 := Z 13 0 2 (V (U p899)) (V (U p1497))
lemma p1499 : Aug 5 8 8 1 1 18 19 := Z 19 0 1 (V (U p1202)) (V (U p1350))
lemma p1500 : Aug 5 8 14 3 1 32 16 := Z 16 2 1 (V p1498) (V p1499)
lemma p1501 : Aug 5 14 14 3 1 31 32 := Z 32 0 3 (V p1493) (V p1500)
lemma p1502 : Aug 9 14 14 4 0 58 58 := X 0 1 3 p1492 (V p1501)
lemma p1503 : Aug 9 14 28 8 0 116 54 := Z 54 4 4 p1502 p1502
lemma p1504 : Aug 9 28 28 16 0 108 108 := Z 108 8 8 (V p1503) (V p1503)
lemma p1505 : Aug 9 28 49 28 0 189 96 := Z 96 12 16 (V p1487) p1504
lemma p1506 : Aug 9 49 56 56 0 192 161 := Z 161 28 28 (V p1505) (V p1505)
lemma p1507 : Aug 9 28 56 32 0 216 92 := Z 92 16 16 p1504 p1504
lemma p1508 : Aug 9 56 56 64 0 184 184 := Z 184 32 32 (V p1507) (V p1507)
lemma p1509 : Aug 9 56 105 120 0 345 128 := Z 128 56 64 (V p1506) p1508
lemma p1510 : Aug 9 105 105 225 0 240 240 := Z 240 105 120 (V p1477) (V p1509)
lemma p1511 : Aug 9 105 112 240 0 256 225 := Z 225 120 120 (V p1509) (V p1509)
lemma p1512 : Aug 9 105 217 465 0 496 0 := Z 0 225 240 p1510 p1511
lemma p1513 : Aug 9 56 112 128 0 368 120 := Z 120 64 64 p1508 p1508
lemma p1514 : Aug 9 112 112 256 0 240 240 := Z 240 128 128 (V p1513) (V p1513)
lemma p1515 : Aug 9 112 217 496 0 465 0 := Z 0 240 256 (V p1511) p1514
lemma p1516 : Aug 9 217 217 961 0 0 0 := Z 0 465 496 (V p1512) (V p1515)
lemma p1517 : Aug 1 3 10 2 8 0 0 := matrix_leaf (by decide)
lemma p1518 : Aug 3 3 10 4 6 6 0 := X 6 2 2 p1517 p52
lemma p1519 : Aug 3 5 10 6 12 4 0 := Y 4 2 4 (U p52) p1518
lemma p1520 : Aug 5 5 10 9 9 9 0 := X 9 3 6 p635 p1519
lemma p1521 : Aug 5 10 10 18 18 0 0 := Y 0 9 9 p1520 p1520
lemma p1522 : Aug 10 10 10 36 0 0 0 := X 0 18 18 p1521 p1521
lemma p1523 : Aug 2 6 11 4 20 4 0 := Y 4 2 2 p680 p680
lemma p1524 : Aug 2 11 11 8 33 0 0 := Y 0 4 4 p681 p1523
lemma p1525 : Aug 1 5 11 0 20 7 0 := matrix_leaf (by decide)
lemma p1526 : Aug 2 5 11 5 15 0 0 := Y 0 2 3 (U p678) p722
lemma p1527 : Aug 3 5 11 5 15 7 0 := X 15 0 5 p1525 p1526
lemma p1528 : Aug 3 11 11 12 29 0 0 := Y 0 5 7 p1527 p730
lemma p1529 : Aug 5 11 11 20 21 0 0 := X 21 8 12 p1524 p1528
lemma p1530 : Aug 1 11 11 5 36 0 0 := matrix_leaf (by decide)
lemma p1531 : Aug 3 11 11 13 28 0 0 := X 28 5 8 p1530 p1524
lemma p1532 : Aug 5 11 11 21 20 0 0 := X 20 8 13 p1524 p1531
lemma p1533 : Aug 10 11 11 41 0 0 0 := X 0 20 21 p1529 p1532
lemma p1534 : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V p2) p3
lemma p1535 : Aug 2 2 12 1 8 9 0 := Z 0 0 1 p1534 p60
lemma p1536 : Aug 2 2 12 2 3 7 0 := Z 0 1 1 p685 p677
lemma p1537 : Aug 2 4 12 3 12 6 0 := Y 6 1 2 (U p1535) p1536
lemma p1538 : Aug 2 6 12 4 21 5 0 := Y 5 1 3 (U p1535) p1537
lemma p1539 : Aug 2 6 12 5 15 4 0 := Y 4 2 3 p1536 p1537
lemma p1540 : Aug 2 12 12 9 36 0 0 := Y 0 4 5 p1538 p1539
lemma p1541 : Aug 4 12 12 18 27 0 0 := X 27 9 9 p1540 p1540
lemma p1542 : Aug 6 12 12 27 18 0 0 := X 18 9 18 p1540 p1541
lemma p1543 : Aug 10 12 12 45 0 0 0 := X 0 18 27 p1541 p1542
lemma p1544 : Aug 1 2 13 0 10 8 0 := matrix_leaf (by decide)
lemma p1545 : Aug 2 2 13 2 3 8 0 := Z 0 1 1 p685 p124
lemma p1546 : Aug 2 3 13 2 11 8 0 := Y 8 0 2 (U p1544) p1545
lemma p1547 : Aug 1 2 6 0 5 1 1 := matrix_leaf (by decide)
lemma p1548 : Aug 2 3 6 1 2 4 2 := Y 4 0 1 (U p1547) p685
lemma p1549 : Aug 2 3 13 3 5 7 0 := Z 0 1 2 p1548 p91
lemma p1550 : Aug 2 6 13 5 16 5 0 := Y 5 2 3 p1546 p1549
lemma p1551 : Aug 1 2 7 1 5 1 0 := matrix_leaf (by decide)
lemma p1552 : Aug 2 2 7 1 5 5 0 := X 5 0 1 p83 p1551
lemma p1553 : Aug 2 2 13 1 9 10 0 := Z 0 0 1 p1534 p1552
lemma p1554 : Aug 2 4 13 3 13 7 0 := Y 7 1 2 (U p1553) p1545
lemma p1555 : Aug 2 7 13 5 24 5 0 := Y 5 2 3 p1546 p1554
lemma p1556 : Aug 2 13 13 10 40 0 0 := Y 0 5 5 p1550 p1555
lemma p1557 : Aug 1 3 13 0 15 8 0 := matrix_leaf (by decide)
lemma p1558 : Aug 2 3 7 2 6 1 1 := Z 1 1 1 p669 p34
lemma p1559 : Aug 2 3 13 3 12 2 0 := Z 0 1 2 p735 p1558
lemma p1560 : Aug 3 3 13 3 10 12 0 := Y 12 0 3 (U p1557) (U p1559)
lemma p1561 : Aug 3 3 13 4 6 11 0 := Z 0 2 2 p716 p759
lemma p1562 : Aug 3 6 13 7 16 8 0 := Y 8 3 4 p1560 p1561
lemma p1563 : Aug 1 2 13 0 9 9 0 := matrix_leaf (by decide)
lemma p1564 : Aug 2 2 13 2 4 7 0 := Z 0 1 1 p677 p124
lemma p1565 : Aug 2 3 13 2 13 7 0 := Y 7 0 2 (U p1563) p1564
lemma p1566 : Aug 3 4 13 5 9 10 0 := Y 10 2 3 (U p1565) (U p1559)
lemma p1567 : Aug 3 7 13 8 19 7 0 := Y 7 3 5 p1560 p1566
lemma p1568 : Aug 3 13 13 15 35 0 0 := Y 0 7 8 p1562 p1567
lemma p1569 : Aug 5 13 13 25 25 0 0 := X 25 10 15 p1556 p1568
lemma p1570 : Aug 10 13 13 50 0 0 0 := X 0 25 25 p1569 p1569
lemma p1571 : Aug 2 4 16 4 12 6 0 := Y 6 2 2 p176 p176
lemma p1572 : Aug 2 8 16 8 24 2 0 := Y 2 4 4 p1571 p1571
lemma p1573 : Aug 1 8 16 0 32 12 0 := matrix_leaf (by decide)
lemma p1574 : Aug 3 8 16 8 24 14 0 := X 24 0 8 p1573 p1572
lemma p1575 : Aug 5 8 16 16 16 16 0 := X 16 8 8 p1572 p1574
lemma p1576 : Aug 5 16 16 32 32 0 0 := Y 0 16 16 p1575 p1575
lemma p1577 : Aug 10 16 16 64 0 0 0 := X 0 32 32 p1576 p1576
lemma p1578 : Aug 2 2 8 0 6 6 1 := Z 1 0 0 p3 p3
lemma p1579 : Aug 2 2 17 1 12 13 0 := Z 0 0 1 p1578 p616
lemma p1580 : Aug 2 2 9 1 2 6 1 := Z 1 0 1 p87 p45
lemma p1581 : Aug 2 2 17 2 3 12 0 := Z 0 1 1 p109 p1580
lemma p1582 : Aug 2 4 17 3 15 11 0 := Y 11 1 2 p1579 p1581
lemma p1583 : Aug 1 2 8 0 7 1 1 := matrix_leaf (by decide)
lemma p1584 : Aug 1 2 8 1 6 1 0 := matrix_leaf (by decide)
lemma p1585 : Aug 2 2 8 1 2 6 1 := Y 6 0 1 (U p1583) (U p1584)
lemma p1586 : Aug 2 2 17 2 4 12 0 := Z 0 1 1 p1585 p1580
lemma p1587 : Aug 2 2 9 1 3 6 1 := Z 1 0 1 p87 p48
lemma p1588 : Aug 2 2 17 2 5 12 0 := Z 0 1 1 p1585 p1587
lemma p1589 : Aug 2 4 17 4 9 10 0 := Y 10 2 2 p1586 p1588
lemma p1590 : Aug 2 8 17 7 24 7 0 := Y 7 3 4 p1582 p1589
lemma p1591 : Aug 1 2 17 0 14 10 0 := matrix_leaf (by decide)
lemma p1592 : Aug 2 3 17 2 13 12 0 := Y 12 0 2 (U p1591) p1581
lemma p1593 : Aug 2 5 17 4 16 10 0 := Y 10 2 2 p1581 p1592
lemma p1594 : Aug 2 9 17 7 31 7 0 := Y 7 3 4 p1582 p1593
lemma p1595 : Aug 2 17 17 14 55 0 0 := Y 0 7 7 p1590 p1594
lemma p1596 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
lemma p1597 : Aug 2 2 8 0 4 12 0 := X 4 0 0 p1596 p1596
lemma p1598 : Aug 2 2 9 0 5 13 0 := Z 0 0 0 p231 p261
lemma p1599 : Aug 2 2 17 0 9 25 0 := Z 0 0 0 p1597 p1598
lemma p1600 : Aug 2 4 17 0 18 25 0 := Y 25 0 0 p1599 p1599
lemma p1601 : Aug 2 8 17 0 36 25 0 := Y 25 0 0 p1600 p1600
lemma p1602 : Aug 2 2 9 1 4 4 1 := Z 1 0 1 p138 p22
lemma p1603 : Aug 2 2 17 2 7 8 0 := Z 0 1 1 p139 p1602
lemma p1604 : Aug 2 4 17 4 14 6 0 := Y 6 2 2 p1603 p1603
lemma p1605 : Aug 2 8 17 8 28 2 0 := Y 2 4 4 p1604 p1604
lemma p1606 : Aug 4 8 17 8 28 27 0 := X 28 0 8 p1601 p1605
lemma p1607 : Aug 4 8 17 16 20 4 0 := X 20 8 8 p1605 p1605
lemma p1608 : Aug 8 8 17 24 12 31 0 := X 12 8 16 p1606 p1607
lemma p1609 : Aug 2 2 8 0 7 9 0 := Z 0 0 0 p118 p948
lemma p1610 : Aug 2 2 17 0 15 19 0 := Z 0 0 0 p1609 p596
lemma p1611 : Aug 2 2 17 2 2 13 0 := Z 0 1 1 p109 p791
lemma p1612 : Aug 2 4 17 2 21 13 0 := Y 13 0 2 (U p1610) p1611
lemma p1613 : Aug 2 3 8 1 0 7 2 := Y 7 0 1 (U p94) p96
lemma p1614 : Aug 2 3 9 2 3 5 1 := Z 1 1 1 p99 p799
lemma p1615 : Aug 2 3 17 3 3 12 0 := Z 0 1 2 p1613 p1614
lemma p1616 : Aug 2 5 17 5 5 10 0 := Y 10 2 3 p1611 p1615
lemma p1617 : Aug 2 9 17 7 26 8 0 := Y 8 2 5 p1612 p1616
lemma p1618 : Aug 4 9 17 14 19 16 0 := X 19 7 7 p1617 p1617
lemma p1619 : Aug 4 4 8 4 2 8 4 := X 2 2 2 p162 p162
lemma p1620 : Aug 2 2 9 0 3 6 2 := Z 2 0 0 p87 p277
lemma p1621 : Aug 2 4 9 1 6 5 3 := Y 5 0 1 p1620 p183
lemma p1622 : Aug 2 4 9 3 4 4 1 := Y 4 1 2 p1580 p622
lemma p1623 : Aug 4 4 9 4 3 9 4 := X 3 1 3 p1621 p1622
lemma p1624 : Aug 4 4 17 8 5 17 0 := Z 0 4 4 p1619 p1623
lemma p1625 : Aug 2 2 17 2 6 9 0 := Z 0 1 1 p139 p183
lemma p1626 : Aug 2 3 17 3 9 8 0 := Z 0 1 2 p151 p1614
lemma p1627 : Aug 2 5 17 5 15 6 0 := Y 6 2 3 p1625 p1626
lemma p1628 : Aug 4 5 17 9 11 16 0 := X 11 4 5 p1593 p1627
lemma p1629 : Aug 4 9 17 17 16 8 0 := Y 8 8 9 p1624 p1628
lemma p1630 : Aug 8 9 17 31 2 24 0 := X 2 14 17 p1618 p1629
lemma p1631 : Aug 8 17 17 55 14 0 0 := Y 0 24 31 p1608 p1630
lemma p1632 : Aug 10 17 17 69 0 0 0 := X 0 14 55 p1595 p1631
lemma p1633 : Aug 2 2 6 0 6 6 0 := X 6 0 0 p693 p693
lemma p1634 : Aug 2 2 11 0 11 11 0 := Z 0 0 0 p895 p1633
lemma p1635 : Aug 1 2 12 0 12 6 0 := matrix_leaf (by decide)
lemma p1636 : Aug 2 2 12 0 12 12 0 := X 12 0 0 p1635 p1635
lemma p1637 : Aug 2 2 23 0 23 23 0 := Z 0 0 0 p1634 p1636
lemma p1638 : Aug 1 2 23 1 22 0 0 := matrix_leaf (by decide)
lemma p1639 : Aug 2 2 23 2 0 21 0 := Y 21 1 1 (U p1638) (U p1638)
lemma p1640 : Aug 2 3 23 3 0 20 0 := Y 20 1 2 (U p1638) p1639
lemma p1641 : Aug 2 5 23 3 23 20 0 := Y 20 0 3 p1637 p1640
lemma p1642 : Aug 2 3 23 1 23 22 0 := Y 22 1 0 (U p1638) p1637
lemma p1643 : Aug 2 6 23 4 23 19 0 := Y 19 1 3 p1642 p1640
lemma p1644 : Aug 2 11 23 7 46 16 0 := Y 16 3 4 p1641 p1643
lemma p1645 : Aug 2 3 11 1 12 2 2 := Z 2 0 1 p188 p735
lemma p1646 : Aug 2 3 6 1 5 2 2 := Z 2 0 1 p187 p802
lemma p1647 : Aug 2 3 12 2 11 3 1 := Z 1 1 1 p1646 p735
lemma p1648 : Aug 2 3 23 3 23 5 0 := Z 0 1 2 p1645 p1647
lemma p1649 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma p1650 : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma p1651 : Aug 2 3 6 0 6 4 2 := X 6 0 0 p1649 p1650
lemma p1652 : Aug 3 3 6 0 4 6 4 := Y 6 0 0 (U p1649) (U p1651)
lemma p1653 : Aug 3 3 11 1 6 11 3 := Z 3 1 0 p671 p1652
lemma p1654 : Aug 3 3 6 3 1 5 1 := Z 1 1 2 (V (U p669)) p742
lemma p1655 : Aug 3 3 12 3 5 11 1 := Z 1 0 3 p1652 p1654
lemma p1656 : Aug 3 3 23 4 11 22 0 := Z 0 1 3 p1653 p1655
lemma p1657 : Aug 3 5 23 7 16 19 0 := Y 19 3 4 (U p1648) p1656
lemma p1658 : Aug 3 6 23 8 22 18 0 := Y 18 4 4 p1656 p1656
lemma p1659 : Aug 3 11 23 15 38 11 0 := Y 11 7 8 p1657 p1658
lemma p1660 : Aug 5 11 23 22 31 27 0 := X 31 7 15 p1644 p1659
lemma p1661 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma p1662 : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U p1661) (U p693)
lemma p1663 : Aug 2 3 6 0 6 6 1 := Y 6 0 0 (U p693) p1662
lemma p1664 : Aug 2 3 11 0 14 9 1 := Z 1 0 0 p692 p1663
lemma p1665 : Aug 1 2 12 1 11 0 0 := matrix_leaf (by decide)
lemma p1666 : Aug 2 2 12 1 6 11 0 := Y 11 0 1 (U p1635) (U p1665)
lemma p1667 : Aug 2 3 12 1 12 11 0 := Y 11 0 1 (U p1635) p1666
lemma p1668 : Aug 2 3 23 1 26 20 0 := Z 0 0 1 p1664 p1667
lemma p1669 : Aug 1 2 11 0 11 0 1 := matrix_leaf (by decide)
lemma p1670 : Aug 1 2 11 1 10 0 0 := matrix_leaf (by decide)
lemma p1671 : Aug 2 2 11 1 0 10 1 := Y 10 0 1 (U p1669) (U p1670)
lemma p1672 : Aug 2 3 11 1 0 10 2 := Y 10 0 1 (U p1669) p1671
lemma p1673 : Aug 2 2 6 1 0 5 1 := Y 5 0 1 (U p1661) (U p694)
lemma p1674 : Aug 2 3 6 1 0 5 2 := Y 5 0 1 (U p1661) p1673
lemma p1675 : Aug 2 3 6 1 3 3 2 := Z 2 0 1 p187 p90
lemma p1676 : Aug 2 3 12 2 3 8 1 := Z 1 1 1 p1674 p1675
lemma p1677 : Aug 2 3 23 3 3 18 0 := Z 0 1 2 p1672 p1676
lemma p1678 : Aug 2 6 23 4 29 17 0 := Y 17 1 3 p1668 p1677
lemma p1679 : Aug 2 6 23 6 6 15 0 := Y 15 3 3 p1677 p1677
lemma p1680 : Aug 2 12 23 10 35 11 0 := Y 11 4 6 p1678 p1679
lemma p1681 : Aug 3 4 6 2 4 5 3 := Y 5 1 1 (U p735) (U p740)
lemma p1682 : Aug 3 4 11 4 7 9 1 := Z 1 2 2 p1144 p1681
lemma p1683 : Aug 3 6 11 5 9 8 3 := Y 8 1 4 (U p1645) p1682
lemma p1684 : Aug 1 2 12 0 6 9 0 := matrix_leaf (by decide)
lemma p1685 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U p66) p66
lemma p1686 : Aug 2 2 12 0 6 6 2 := Z 2 0 0 p1685 p1685
lemma p1687 : Aug 2 3 12 0 15 6 2 := Y 6 0 0 (U p1684) p1686
lemma p1688 : Aug 2 3 6 0 6 2 3 := Z 3 0 0 p187 p187
lemma p1689 : Aug 2 3 12 0 15 2 3 := Z 3 0 0 p1688 p1209
lemma p1690 : Aug 2 3 6 2 6 0 1 := Z 1 1 1 p669 p669
lemma p1691 : Aug 2 3 12 3 12 1 0 := Z 0 1 2 p735 p1690
lemma p1692 : Aug 3 4 12 3 3 12 3 := Y 12 0 3 (U p1689) (U p1691)
lemma p1693 : Aug 3 6 12 3 9 12 5 := Y 12 0 3 (U p1687) p1692
lemma p1694 : Aug 3 6 23 8 18 20 0 := Z 0 5 3 p1683 p1693
lemma p1695 : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U p171)) p1069
lemma p1696 : Aug 3 4 11 1 3 13 5 := Z 5 0 1 p1297 p1695
lemma p1697 : Aug 3 6 11 3 4 11 6 := Y 11 2 1 (U p831) p1696
lemma p1698 : Aug 2 3 12 2 12 2 1 := Z 1 1 1 p735 p735
lemma p1699 : Aug 3 4 12 4 4 10 2 := Y 10 2 2 (U p1698) (U p1698)
lemma p1700 : Aug 3 6 12 6 6 8 3 := Y 8 2 4 (U p1698) p1699
lemma p1701 : Aug 3 6 23 9 10 19 0 := Z 0 3 6 p1697 p1700
lemma p1702 : Aug 3 12 23 17 28 11 0 := Y 11 8 9 p1694 p1701
lemma p1703 : Aug 5 12 23 27 18 22 0 := X 18 10 17 p1680 p1702
lemma p1704 : Aug 5 23 23 49 49 0 0 := Y 0 22 27 p1660 p1703
lemma p1705 : Aug 10 23 23 98 0 0 0 := X 0 49 49 p1704 p1704
lemma p1706 : Aug 3 3 6 0 4 8 3 := Z 3 0 0 (V p670) (V p670)
lemma p1707 : Aug 3 3 12 0 8 16 3 := Z 3 0 0 p1706 p1706
lemma p1708 : Aug 1 3 12 0 15 7 0 := matrix_leaf (by decide)
lemma p1709 : Aug 3 3 12 3 8 12 0 := Y 12 0 3 (U p1708) (U p1691)
lemma p1710 : Aug 3 3 24 3 16 28 0 := Z 0 0 3 p1707 p1709
lemma p1711 : Aug 3 6 24 6 32 25 0 := Y 25 3 3 p1710 p1710
lemma p1712 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma p1713 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 p66 p66
lemma p1714 : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U p1209)) (V p1496)
lemma p1715 : Aug 3 6 12 0 4 16 9 := Z 9 0 0 p1714 p1714
lemma p1716 : Aug 3 4 12 6 2 9 0 := Y 9 3 3 (U p1691) (U p1691)
lemma p1717 : Aug 3 6 12 9 3 6 0 := Y 6 3 6 (U p1691) p1716
lemma p1718 : Aug 3 6 24 9 7 22 0 := Z 0 0 9 p1715 p1717
lemma p1719 : Aug 3 12 24 15 39 16 0 := Y 16 6 9 p1711 p1718
lemma p1720 : Aug 2 3 6 0 8 1 3 := Z 3 0 0 p187 p587
lemma p1721 : Aug 2 3 12 1 14 2 2 := Z 2 0 1 p1720 p735
lemma p1722 : Aug 2 3 6 1 8 0 2 := Z 2 0 1 p587 p669
lemma p1723 : Aug 2 3 12 2 14 1 1 := Z 1 1 1 p735 p1722
lemma p1724 : Aug 2 3 24 3 28 3 0 := Z 0 1 2 p1721 p1723
lemma p1725 : Aug 2 3 12 1 15 1 2 := Z 2 0 1 p1209 p735
lemma p1726 : Aug 2 2 12 1 5 6 1 := Z 1 0 1 p1685 p677
lemma p1727 : Aug 2 3 12 1 15 5 1 := Y 5 0 1 (U p1684) (U p1726)
lemma p1728 : Aug 3 4 12 2 6 14 3 := Y 14 1 1 (U p1725) (U p1727)
lemma p1729 : Aug 3 4 12 3 7 12 2 := Y 12 0 3 (U p1687) (U p1691)
lemma p1730 : Aug 3 4 24 5 13 26 0 := Z 0 2 3 p1728 p1729
lemma p1731 : Aug 3 6 24 8 16 23 0 := Y 23 3 5 (U p1724) p1730
lemma p1732 : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma p1733 : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma p1734 : Aug 2 3 3 0 4 1 3 := X 4 0 0 p1732 p1733
lemma p1735 : Aug 2 3 6 1 7 1 2 := Z 2 0 1 p1734 p669
lemma p1736 : Aug 2 3 12 2 14 2 1 := Z 1 1 1 p1735 p1735
lemma p1737 : Aug 2 3 24 3 28 4 0 := Z 0 1 2 p1721 p1736
lemma p1738 : Aug 3 6 24 8 17 23 0 := Y 23 3 5 (U p1737) p1730
lemma p1739 : Aug 3 12 24 16 33 15 0 := Y 15 8 8 p1731 p1738
lemma p1740 : Aug 3 24 24 31 72 0 0 := Y 0 15 16 p1719 p1739
lemma p1741 : Aug 1 3 24 0 33 13 0 := matrix_leaf (by decide)
lemma p1742 : Aug 2 3 12 2 15 0 1 := Z 1 0 2 p1209 p1690
lemma p1743 : Aug 2 3 24 3 30 1 0 := Z 0 1 2 p1725 p1742
lemma p1744 : Aug 3 3 24 3 14 30 0 := Y 30 0 3 (U p1741) (U p1743)
lemma p1745 : Aug 3 6 24 6 28 27 0 := Y 27 3 3 p1744 p1744
lemma p1746 : Aug 1 2 24 0 19 15 0 := matrix_leaf (by decide)
lemma p1747 : Aug 2 2 12 0 9 9 1 := Z 1 0 0 (U p1534) p1534
lemma p1748 : Aug 2 2 24 1 17 18 0 := Z 0 0 1 p1747 p1535
lemma p1749 : Aug 2 3 24 1 32 18 0 := Y 18 0 1 (U p1746) p1748
lemma p1750 : Aug 3 4 24 6 2 27 0 := Y 27 3 3 (U p1743) (U p1743)
lemma p1751 : Aug 3 6 24 7 20 26 0 := Y 26 1 6 (U p1749) p1750
lemma p1752 : Aug 3 12 24 13 48 20 0 := Y 20 6 7 p1745 p1751
lemma p1753 : Aug 1 6 24 0 36 18 0 := matrix_leaf (by decide)
lemma p1754 : Aug 2 3 12 1 9 5 2 := Z 2 0 1 p1688 p1675
lemma p1755 : Aug 2 3 12 2 9 4 1 := Z 1 1 1 p1675 p735
lemma p1756 : Aug 2 3 24 3 18 9 0 := Z 0 1 2 p1754 p1755
lemma p1757 : Aug 3 4 24 6 18 15 0 := Y 15 3 3 (U p1756) (U p1756)
lemma p1758 : Aug 3 6 24 9 27 12 0 := Y 12 3 6 (U p1756) p1757
lemma p1759 : Aug 4 6 24 9 27 30 0 := X 27 0 9 p1753 p1758
lemma p1760 : Aug 1 2 24 0 12 18 0 := matrix_leaf (by decide)
lemma p1761 : Aug 2 4 24 3 36 9 0 := Y 9 0 3 (U p1760) p1756
lemma p1762 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 p86 p66
lemma p1763 : Aug 2 2 12 0 2 10 2 := Z 2 0 0 p1762 p1762
lemma p1764 : Aug 2 2 12 1 2 9 1 := Z 1 0 1 p1762 p685
lemma p1765 : Aug 2 4 12 1 4 9 3 := Y 9 0 1 p1763 p1764
lemma p1766 : Aug 4 4 12 2 3 18 6 := X 3 1 1 p1765 p1765
lemma p1767 : Aug 2 2 12 1 3 8 1 := Z 1 0 1 p1713 p685
lemma p1768 : Aug 2 4 12 2 6 7 2 := Y 7 1 1 p1767 p1767
lemma p1769 : Aug 2 2 12 2 2 8 0 := Z 0 1 1 p685 p685
lemma p1770 : Aug 2 4 12 4 4 6 0 := Y 6 2 2 p1769 p1769
lemma p1771 : Aug 4 4 12 6 2 13 2 := X 2 2 4 p1768 p1770
lemma p1772 : Aug 4 4 24 8 5 31 0 := Z 0 2 6 p1766 p1771
lemma p1773 : Aug 4 6 24 11 14 28 0 := Y 28 3 8 (U p1761) p1772
lemma p1774 : Aug 4 12 24 20 41 19 0 := Y 19 9 11 p1759 p1773
lemma p1775 : Aug 7 12 24 33 28 39 0 := X 28 13 20 p1752 p1774
lemma p1776 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma p1777 : Aug 2 3 6 0 3 4 3 := Z 3 0 0 p577 p187
lemma p1778 : Aug 3 3 6 0 3 9 3 := X 3 0 0 p1776 p1777
lemma p1779 : Aug 3 3 12 0 7 17 3 := Z 3 0 0 p1778 p1706
lemma p1780 : Aug 1 3 12 0 9 9 0 := matrix_leaf (by decide)
lemma p1781 : Aug 2 3 12 3 6 5 0 := Z 0 1 2 p1675 p701
lemma p1782 : Aug 3 3 12 3 6 14 0 := X 6 0 3 p1780 p1781
lemma p1783 : Aug 3 3 24 3 13 31 0 := Z 0 0 3 p1779 p1782
lemma p1784 : Aug 3 6 24 6 26 28 0 := Y 28 3 3 p1783 p1783
lemma p1785 : Aug 3 4 12 1 1 16 5 := Z 5 0 1 p1165 p1695
lemma p1786 : Aug 3 6 12 3 1 14 6 := Y 14 2 1 (U p1742) p1785
lemma p1787 : Aug 3 4 12 4 0 13 2 := Y 13 2 2 (U p1742) (U p1742)
lemma p1788 : Aug 3 6 12 6 0 11 3 := Y 11 2 4 (U p1742) p1787
lemma p1789 : Aug 3 6 24 9 1 25 0 := Z 0 3 6 p1786 p1788
lemma p1790 : Aug 3 12 24 15 27 19 0 := Y 19 6 9 p1784 p1789
lemma p1791 : Aug 2 2 24 2 5 17 0 := Z 0 1 1 p1764 p1767
lemma p1792 : Aug 2 4 24 4 10 15 0 := Y 15 2 2 p1791 p1791
lemma p1793 : Aug 2 6 24 6 15 13 0 := Y 13 2 4 p1791 p1792
lemma p1794 : Aug 2 12 24 12 30 7 0 := Y 7 6 6 p1793 p1793
lemma p1795 : Aug 4 12 24 24 18 14 0 := X 18 12 12 p1794 p1794
lemma p1796 : Aug 7 12 24 39 3 33 0 := X 3 15 24 p1790 p1795
lemma p1797 : Aug 7 24 24 72 31 0 0 := Y 0 33 39 p1775 p1796
lemma p1798 : Aug 10 24 24 103 0 0 0 := X 0 31 72 p1740 p1797
lemma p1799 : Aug 2 2 9 0 2 7 2 := Z 2 0 0 p87 p67
lemma p1800 : Aug 2 2 18 1 3 14 1 := Z 1 0 1 p1799 p791
lemma p1801 : Aug 2 2 18 1 4 13 1 := Z 1 0 1 p1799 p1580
lemma p1802 : Aug 2 2 36 2 7 27 0 := Z 0 1 1 p1800 p1801
lemma p1803 : Aug 2 4 36 4 14 25 0 := Y 25 2 2 p1802 p1802
lemma p1804 : Aug 2 8 36 8 28 21 0 := Y 21 4 4 p1803 p1803
lemma p1805 : Aug 2 2 10 0 7 8 1 := Z 1 0 0 p3 p1534
lemma p1806 : Aug 2 2 18 0 13 14 1 := Z 1 0 0 p1578 p1805
lemma p1807 : Aug 2 2 18 1 12 14 0 := Z 0 0 1 p789 p74
lemma p1808 : Aug 2 2 36 1 25 28 0 := Z 0 0 1 p1806 p1807
lemma p1809 : Aug 2 4 36 3 32 26 0 := Y 26 1 2 p1808 p1802
lemma p1810 : Aug 2 6 36 5 39 24 0 := Y 24 2 3 p1802 p1809
lemma p1811 : Aug 2 10 36 9 53 20 0 := Y 20 4 5 p1803 p1810
lemma p1812 : Aug 2 18 36 17 81 12 0 := Y 12 8 9 p1804 p1811
lemma p1813 : Aug 2 3 9 1 12 0 2 := Z 2 0 1 p171 p829
lemma p1814 : Aug 2 3 18 1 24 1 2 := Z 2 0 1 p189 p1813
lemma p1815 : Aug 1 2 18 0 8 14 0 := matrix_leaf (by decide)
lemma p1816 : Aug 2 2 9 0 4 5 2 := Z 2 0 0 p138 p277
lemma p1817 : Aug 2 2 18 1 7 10 1 := Z 1 0 1 p1816 p183
lemma p1818 : Aug 2 3 18 1 24 7 1 := Y 7 0 1 (U p1815) (U p1817)
lemma p1819 : Aug 3 4 18 2 8 23 3 := Y 23 1 1 (U p1814) (U p1818)
lemma p1820 : Aug 2 3 8 2 10 2 0 := Y 2 0 2 (U p1596) (U p761)
lemma p1821 : Aug 3 4 8 2 2 10 3 := Y 10 0 2 (U p172) (U p1820)
lemma p1822 : Aug 2 3 10 0 15 0 3 := Z 3 0 0 p171 p1209
lemma p1823 : Aug 1 2 10 0 4 8 0 := matrix_leaf (by decide)
lemma p1824 : Aug 2 2 10 1 3 6 1 := Z 1 0 1 p277 p45
lemma p1825 : Aug 2 3 10 1 14 3 1 := Y 3 0 1 (U p1823) (U p1824)
lemma p1826 : Aug 3 4 10 1 3 14 4 := Y 14 0 1 (U p1822) (U p1825)
lemma p1827 : Aug 3 4 18 3 5 24 2 := Z 2 2 1 p1821 p1826
lemma p1828 : Aug 3 4 36 5 13 47 0 := Z 0 2 3 p1819 p1827
lemma p1829 : Aug 1 2 36 0 26 23 0 := matrix_leaf (by decide)
lemma p1830 : Aug 2 3 36 1 51 25 0 := Y 25 0 1 (U p1829) (U p1808)
lemma p1831 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma p1832 : Aug 3 3 5 0 3 7 3 := X 3 0 0 p1831 p940
lemma p1833 : Aug 3 3 9 0 5 13 3 := Z 3 0 0 p996 p1832
lemma p1834 : Aug 3 3 18 0 10 26 3 := Z 3 0 0 p1833 p1833
lemma p1835 : Aug 1 3 18 0 12 14 0 := matrix_leaf (by decide)
lemma p1836 : Aug 2 3 9 1 6 4 2 := Z 2 0 1 p150 p799
lemma p1837 : Aug 2 3 18 3 9 9 0 := Z 0 1 2 p1836 p1614
lemma p1838 : Aug 3 3 18 3 9 23 0 := X 9 0 3 p1835 p1837
lemma p1839 : Aug 3 3 36 3 19 49 0 := Z 0 0 3 p1834 p1838
lemma p1840 : Aug 3 5 36 4 44 48 0 := Y 48 1 3 (U p1830) p1839
lemma p1841 : Aug 3 9 36 9 57 43 0 := Y 43 5 4 p1828 p1840
lemma p1842 : Aug 2 3 18 2 24 0 1 := Z 1 1 1 p1813 p1813
lemma p1843 : Aug 3 4 8 0 0 12 6 := Y 12 0 0 (U p172) (U p172)
lemma p1844 : Aug 3 4 10 1 1 13 5 := Z 5 0 1 p217 p1695
lemma p1845 : Aug 3 4 18 1 1 25 5 := Z 5 0 1 p1843 p1844
lemma p1846 : Aug 3 6 18 3 1 23 6 := Y 23 2 1 (U p1842) p1845
lemma p1847 : Aug 3 4 18 4 0 22 2 := Y 22 2 2 (U p1842) (U p1842)
lemma p1848 : Aug 3 6 18 6 0 20 3 := Y 20 2 4 (U p1842) p1847
lemma p1849 : Aug 3 6 36 9 1 43 0 := Z 0 3 6 p1846 p1848
lemma p1850 : Aug 3 9 36 12 20 40 0 := Y 40 3 9 p1839 p1849
lemma p1851 : Aug 3 18 36 21 77 31 0 := Y 31 9 12 p1841 p1850
lemma p1852 : Aug 5 18 36 38 60 43 0 := X 60 17 21 p1812 p1851
lemma p1853 : Aug 3 8 36 10 26 42 0 := Y 42 5 5 p1828 p1828
lemma p1854 : Aug 5 8 36 18 18 63 0 := X 18 8 10 p1804 p1853
lemma p1855 : Aug 2 2 9 0 1 8 2 := Z 2 0 0 p158 p67
lemma p1856 : Aug 2 2 18 0 2 16 2 := Z 2 0 0 p1855 p1855
lemma p1857 : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
lemma p1858 : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
lemma p1859 : Aug 2 3 9 0 3 7 3 := Z 3 0 0 p395 p940
lemma p1860 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
lemma p1861 : Aug 1 2 9 1 8 0 0 := matrix_leaf (by decide)
lemma p1862 : Aug 2 2 9 1 0 8 1 := Y 8 0 1 (U p1860) (U p1861)
lemma p1863 : Aug 2 3 9 1 0 8 2 := Y 8 0 1 (U p1860) p1862
lemma p1864 : Aug 2 3 18 1 3 15 2 := Z 2 0 1 p1859 p1863
lemma p1865 : Aug 2 5 18 1 5 15 4 := Y 15 0 1 p1856 p1864
lemma p1866 : Aug 2 10 18 2 10 14 8 := Y 14 1 1 p1865 p1865
lemma p1867 : Aug 3 4 18 2 2 23 4 := Y 23 1 1 (U p1814) (U p1814)
lemma p1868 : Aug 3 4 9 2 0 11 4 := Y 11 1 1 (U p1813) (U p1813)
lemma p1869 : Aug 3 4 18 5 1 20 1 := Z 1 2 3 p1868 p224
lemma p1870 : Aug 3 6 18 6 2 19 3 := Y 19 1 5 (U p1814) p1869
lemma p1871 : Aug 3 10 18 8 4 17 7 := Y 17 2 6 p1867 p1870
lemma p1872 : Aug 5 10 18 10 2 31 15 := X 2 2 8 p1866 p1871
lemma p1873 : Aug 2 2 18 1 2 15 1 := Z 1 0 1 p1855 p791
lemma p1874 : Aug 2 3 9 1 3 6 2 := Z 2 0 1 p395 p799
lemma p1875 : Aug 2 3 18 2 3 14 1 := Z 1 1 1 p1863 p1874
lemma p1876 : Aug 2 5 18 3 5 13 2 := Y 13 1 2 p1873 p1875
lemma p1877 : Aug 2 10 18 6 10 10 4 := Y 10 3 3 p1876 p1876
lemma p1878 : Aug 2 3 18 0 24 2 3 := Z 3 0 0 p189 p189
lemma p1879 : Aug 2 3 18 3 21 1 0 := Z 0 0 3 p189 p194
lemma p1880 : Aug 3 4 18 3 3 21 3 := Y 21 0 3 (U p1878) (U p1879)
lemma p1881 : Aug 3 6 18 6 4 18 3 := Y 18 3 3 (U p1879) p1880
lemma p1882 : Aug 3 10 18 9 7 15 6 := Y 15 3 6 p1880 p1881
lemma p1883 : Aug 5 10 18 15 1 25 10 := X 1 6 9 p1877 p1882
lemma p1884 : Aug 5 10 36 25 3 56 0 := Z 0 10 15 p1872 p1883
lemma p1885 : Aug 5 18 36 43 21 38 0 := Y 38 18 25 p1854 p1884
lemma p1886 : Aug 5 36 36 81 81 0 0 := Y 0 38 43 p1852 p1885
lemma p1887 : Aug 10 36 36 162 0 0 0 := X 0 81 81 p1886 p1886
lemma p1888 : M 1 5 5 0 9 0 0 1 0 0 0 := P (by decide)
lemma p1889 : M 2 2 5 0 2 1 2 1 1 0 0 := K 2 0 0 p295 (N 1 1 0 2 (U p66))
lemma p1890 : M 2 5 5 1 8 0 4 1 1 0 0 := J 0 0 1 p1889 (N 1 1 2 0 p829)
lemma p1891 : M 3 5 5 1 8 0 4 1 0 0 0 := I 8 0 1 p1888 p1890
lemma p1892 : M 2 5 2 0 2 0 6 1 3 0 0 := J 0 0 0 p307 (N 1 3 2 0 (V p117))
lemma p1893 : M 1 4 2 0 2 0 2 1 5 0 0 := P (by decide)
lemma p1894 : M 2 1 2 0 0 2 0 1 6 0 0 := Q (by decide)
lemma p1895 : M 2 1 2 0 0 2 0 1 6 1 0 := Q (by decide)
lemma p1896 : M 2 2 2 0 0 2 0 1 6 0 0 := J 2 0 0 p1894 p1895
lemma p1897 : M 2 4 2 0 2 2 0 1 6 0 0 := J 2 0 0 p1896 (N 1 6 2 0 (V (U p44)))
lemma p1898 : M 3 4 2 0 2 2 2 1 5 0 0 := I 2 0 0 p1893 p1897
lemma p1899 : M 3 5 2 0 2 2 4 1 5 0 0 := J 2 0 0 p1898 (N 1 5 4 0 (U (V p116)))
lemma p1900 : M 5 5 2 0 2 2 10 1 3 0 0 := I 2 0 0 p1892 p1899
lemma p1901 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U p117)) p486
lemma p1902 : Aug 2 5 5 0 10 2 4 := Y 2 0 0 (U p277) p1901
lemma p1903 : Aug 3 5 5 0 10 2 7 := X 10 0 0 p1253 p1902
lemma p1904 : M 5 5 5 0 9 4 10 1 3 0 0 := K 10 0 0 p1900 (N 1 3 0 2 (U (V (U p1903))))
lemma p1905 : M 8 5 5 1 8 4 14 1 0 0 0 := I 8 1 0 p1891 p1904
lemma p1906 : M 1 3 4 0 4 0 0 1 0 0 5 := P (by decide)
lemma p1907 : Aug 3 3 4 4 0 0 1 := Z 1 2 2 (V (U p989)) (V (U p989))
lemma p1908 : M 4 3 4 4 0 0 1 1 0 0 5 := I 0 0 4 p1906 (N 1 1 0 5 p1907)
lemma p1909 : M 4 5 4 4 6 0 1 1 0 0 5 := J 0 4 0 p1908 (N 1 0 3 5 (U (V p1151)))
lemma p1910 : M 8 5 4 4 6 0 11 1 0 0 5 := I 6 4 0 p1909 (N 1 4 0 5 (V p898))
lemma p1911 : M 8 5 9 5 14 4 10 1 0 0 0 := K 10 1 4 p1905 p1910
lemma p1912 : M 1 2 4 0 4 0 0 1 0 5 0 := P (by decide)
lemma p1913 : M 2 2 4 0 4 0 1 1 0 5 0 := I 4 0 0 p1912 (N 1 1 5 0 p58)
lemma p1914 : M 4 2 4 0 4 4 1 1 0 5 0 := I 4 0 0 p1913 (N 1 2 5 0 p948)
lemma p1915 : M 2 1 4 0 2 2 0 1 0 7 0 := Q (by decide)
lemma p1916 : M 2 1 4 0 0 2 1 1 0 8 0 := Q (by decide)
lemma p1917 : M 2 1 4 0 2 2 0 1 0 9 0 := Q (by decide)
lemma p1918 : M 2 2 4 0 2 2 1 1 0 8 0 := J 2 0 0 p1916 p1917
lemma p1919 : M 2 3 4 0 4 2 1 1 0 7 0 := J 2 0 0 p1915 p1918
lemma p1920 : M 4 3 4 1 3 3 3 1 0 7 0 := I 3 0 1 p1919 (N 1 2 7 0 p34)
lemma p1921 : M 4 5 4 1 7 3 4 1 0 5 0 := J 3 0 1 p1914 p1920
lemma p1922 : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U p378)) (V (U p1427))
lemma p1923 : M 8 5 4 1 7 3 16 1 0 5 0 := I 7 1 0 p1921 (N 1 4 5 0 (V p1922))
lemma p1924 : Aug 2 5 8 0 5 6 5 := Z 5 0 0 (V p1248) (V p913)
lemma p1925 : Aug 3 4 5 1 2 6 4 := Y 6 1 0 (U p829) (U p1901)
lemma p1926 : Aug 3 5 8 3 2 8 4 := Z 4 2 1 (V p1166) (V p1925)
lemma p1927 : Aug 5 5 8 3 2 14 9 := X 2 0 3 p1924 p1926
lemma p1928 : M 8 5 9 4 16 5 13 1 0 5 0 := K 13 1 3 p1923 (N 1 0 5 4 (U (V p1927)))
lemma p1929 : M 8 10 9 9 30 0 23 1 0 0 0 := J 0 5 4 p1911 p1928
lemma p1930 : M 3 2 1 0 0 0 3 1 8 0 0 := R (by decide)
lemma p1931 : M 3 2 1 0 0 0 3 1 8 0 1 := R (by decide)
lemma p1932 : M 3 2 2 1 0 0 2 1 8 0 1 := K 2 0 1 p1931 (N 1 8 0 2 (U (V (U p32))))
lemma p1933 : M 3 2 3 1 0 0 2 1 8 0 0 := K 2 0 1 p1930 p1932
lemma p1934 : M 3 5 3 1 6 0 4 1 8 0 0 := J 0 1 0 p1933 (N 1 8 2 0 (U (V p1019)))
lemma p1935 : Aug 2 3 6 3 0 3 0 := Z 0 2 1 p35 p90
lemma p1936 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V p66) p499
lemma p1937 : Aug 3 3 6 0 3 11 2 := X 3 0 0 p1776 p1936
lemma p1938 : Aug 3 5 6 3 14 0 2 := Y 0 3 0 (U p1935) (U p1937)
lemma p1939 : M 3 5 9 4 20 0 1 1 8 0 0 := K 1 1 3 p1934 (N 1 8 0 3 p1938)
lemma p1940 : M 3 2 1 0 0 0 3 1 11 0 0 := R (by decide)
lemma p1941 : M 3 2 1 0 0 0 3 1 11 0 1 := R (by decide)
lemma p1942 : M 3 2 2 1 0 0 2 1 11 0 1 := K 2 0 1 p1941 (N 1 11 0 2 (U (V (U p32))))
lemma p1943 : M 3 2 3 1 0 0 2 1 11 0 0 := K 2 0 1 p1940 p1942
lemma p1944 : M 3 5 3 1 6 0 4 1 11 0 0 := J 0 1 0 p1943 (N 1 11 2 0 (U (V p1019)))
lemma p1945 : M 3 2 1 0 0 0 3 1 14 0 0 := R (by decide)
lemma p1946 : M 3 1 2 0 1 0 0 1 14 1 1 := Q (by decide)
lemma p1947 : M 3 2 2 0 1 0 3 1 14 0 1 := J 0 0 0 (N 1 14 0 1 (U (V p85))) p1946
lemma p1948 : M 3 2 3 0 1 0 3 1 14 0 0 := K 3 0 0 p1945 p1947
lemma p1949 : M 3 5 3 0 7 0 6 1 14 0 0 := J 0 0 0 p1948 (N 1 14 2 0 (U (V p956)))
lemma p1950 : M 6 5 3 1 6 0 10 1 11 0 0 := I 6 1 0 p1944 p1949
lemma p1951 : Aug 3 5 6 1 16 0 5 := Z 5 1 0 (V (U p574)) (V (U p1064))
lemma p1952 : Aug 5 6 6 4 0 7 13 := Z 13 1 3 (V (U p1951)) (V (U p1938))
lemma p1953 : M 6 5 9 5 19 0 6 1 11 0 0 := K 6 1 4 p1950 (N 1 11 0 3 (U (V p1952)))
lemma p1954 : M 9 5 9 9 15 0 7 1 8 0 0 := I 15 4 5 p1939 p1953
lemma p1955 : Aug 4 4 5 0 5 10 4 := Z 4 0 0 (V (U p362)) (V (U p1093))
lemma p1956 : Aug 4 5 9 0 15 6 10 := Z 10 0 0 (V p1955) p1298
lemma p1957 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma p1958 : Aug 3 5 5 0 15 1 5 := X 15 0 0 p1957 p1121
lemma p1959 : Aug 5 5 5 0 2 8 15 := Z 15 0 0 (V (U p1121)) (V (U p1958))
lemma p1960 : Aug 5 5 9 0 3 15 15 := Z 15 0 0 (V (U p1125)) p1959
lemma p1961 : Aug 5 9 9 0 9 15 25 := Y 15 0 0 (U p1956) p1960
lemma p1962 : M 9 10 9 9 30 0 32 1 8 0 0 := J 0 9 0 p1954 (N 1 8 5 0 (U p1961))
lemma p1963 : M 17 10 9 18 21 0 55 1 0 0 0 := I 21 9 9 p1929 p1962
lemma p1964 : M 1 2 2 0 0 0 0 1 0 0 9 := P (by decide)
lemma p1965 : M 2 2 2 0 0 0 2 1 0 0 9 := I 0 0 0 p1964 (N 1 1 0 9 p43)
lemma p1966 : M 1 2 2 0 0 0 0 1 0 0 11 := P (by decide)
lemma p1967 : M 2 2 2 0 0 0 2 1 0 0 11 := I 0 0 0 p1966 (N 1 1 0 11 p43)
lemma p1968 : M 2 2 4 0 0 0 2 1 0 0 9 := K 2 0 0 p1965 p1967
lemma p1969 : M 2 5 4 0 6 0 5 1 0 0 9 := J 0 0 0 p1968 (N 1 0 2 9 p171)
lemma p1970 : M 4 5 4 1 5 1 9 1 0 0 9 := I 5 0 1 p1969 (N 1 2 0 9 (V p1156))
lemma p1971 : Aug 2 4 4 2 4 0 2 := Y 0 1 1 (U p10) (U p10)
lemma p1972 : Aug 3 4 4 3 3 1 2 := Y 1 2 1 (U p726) (U p34)
lemma p1973 : Aug 4 4 5 5 1 4 1 := Z 1 2 3 (V (U p1971)) (V (U p1972))
lemma p1974 : M 8 5 4 6 0 2 13 1 0 0 9 := I 0 1 5 p1970 (N 1 4 0 9 (V p1973))
lemma p1975 : M 1 3 2 0 2 0 0 1 0 0 13 := P (by decide)
lemma p1976 : M 3 3 2 1 1 1 1 1 0 0 13 := I 1 0 1 p1975 (N 1 1 0 13 (V p21))
lemma p1977 : M 1 3 3 0 3 0 0 1 0 0 15 := P (by decide)
lemma p1978 : M 3 3 3 0 3 2 2 1 0 0 15 := I 3 0 0 p1977 (N 1 1 0 15 p486)
lemma p1979 : M 3 3 5 1 4 3 1 1 0 0 13 := K 1 1 0 p1976 p1978
lemma p1980 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V p66) p486
lemma p1981 : M 3 5 5 1 8 3 3 1 0 0 13 := J 3 1 0 p1979 (N 1 0 3 13 (U p1980))
lemma p1982 : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U p1124)) (V (U p1958))
lemma p1983 : M 8 5 5 1 8 4 18 1 0 0 13 := I 8 1 0 p1981 (N 1 3 0 13 (U p1982))
lemma p1984 : M 8 5 9 7 8 6 12 1 0 0 9 := K 12 6 1 p1974 p1983
lemma p1985 : Aug 3 4 4 1 1 3 6 := Y 3 1 0 (U p34) (U p914)
lemma p1986 : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U p400)) (V (U p1985))
lemma p1987 : Aug 4 5 8 3 9 3 8 := Z 8 2 1 (V p1154) (V p1986)
lemma p1988 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma p1989 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U p1988)) (V p2)
lemma p1990 : Aug 2 3 4 0 3 1 4 := Z 4 0 0 (V p1989) (V p117)
lemma p1991 : Aug 3 4 5 0 2 10 3 := Z 3 0 0 (V (U p1990)) (V p1249)
lemma p1992 : Aug 4 5 5 0 14 2 7 := Y 2 0 0 (U p1296) (U p1991)
lemma p1993 : Aug 5 5 8 3 4 9 11 := Z 11 3 0 (V (U p1251)) (V (U p1992))
lemma p1994 : Aug 5 8 9 6 7 19 6 := Z 6 3 3 (V (U p1987)) (V p1993)
lemma p1995 : M 8 10 9 13 27 0 18 1 0 0 9 := J 0 7 6 p1984 (N 1 0 5 9 (U p1994))
lemma p1996 : Aug 3 5 9 1 16 0 8 := Z 8 0 1 (V p1065) p1021
lemma p1997 : Aug 3 5 6 2 14 0 4 := Z 4 1 1 (V (U p574)) (V (U p574))
lemma p1998 : Aug 3 5 6 1 10 0 8 := Z 8 1 0 (V p1187) (V p1064)
lemma p1999 : Aug 3 3 5 2 4 5 0 := Z 0 2 0 (V (U p35)) (V (U p670))
lemma p2000 : Aug 3 5 6 5 6 0 2 := Z 2 3 2 (V p663) (V p1999)
lemma p2001 : Aug 5 6 6 6 0 5 10 := Y 5 1 5 (U p1998) (U p2000)
lemma p2002 : Aug 5 6 9 8 0 9 8 := Z 8 2 6 (V (U p1997)) p2001
lemma p2003 : Aug 5 9 9 9 0 8 16 := Y 8 1 8 (U p1996) p2002
lemma p2004 : Aug 9 9 10 9 31 33 0 := Z 0 9 0 (U (V (U p2003))) (V (U p1961))
lemma p2005 : M 17 10 9 22 18 0 51 1 0 0 9 := I 18 13 9 p1995 (N 1 8 0 9 (V p2004))
lemma p2006 : M 17 10 18 40 39 0 33 1 0 0 0 := K 33 18 22 p1963 p2005
lemma p2007 : M 2 2 4 0 2 0 2 1 17 0 0 := K 2 0 0 p417 (N 1 17 0 2 (U p44))
lemma p2008 : M 4 2 4 0 2 0 4 1 17 0 0 := I 2 0 0 p2007 p427
lemma p2009 : M 4 5 4 0 10 0 8 1 17 0 0 := J 0 0 0 p2008 (N 1 17 2 0 (U (V p1427)))
lemma p2010 : Aug 3 4 4 0 4 4 5 := Y 4 0 0 (U p914) (U p994)
lemma p2011 : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U p1149)) (V (U p2010))
lemma p2012 : M 4 5 8 0 17 4 8 1 17 0 0 := K 8 0 0 p2009 (N 1 17 0 4 (V p2011))
lemma p2013 : M 2 1 2 0 0 2 0 1 23 0 0 := Q (by decide)
lemma p2014 : M 2 1 2 0 0 2 0 1 23 1 0 := Q (by decide)
lemma p2015 : M 2 2 2 0 0 2 0 1 23 0 0 := J 2 0 0 p2013 p2014
lemma p2016 : M 4 2 2 0 0 2 2 1 21 0 0 := I 0 0 0 p432 p2015
lemma p2017 : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U p117)) (V (U p191))
lemma p2018 : M 4 5 2 2 0 0 7 1 21 0 0 := J 0 0 2 p2016 (N 1 21 2 0 (U (V (U p2017))))
lemma p2019 : M 4 5 8 4 13 0 5 1 21 0 0 := K 5 2 2 p2018 (N 1 21 0 2 p1497)
lemma p2020 : M 8 5 8 4 13 4 13 1 17 0 0 := I 13 0 4 p2012 p2019
lemma p2021 : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U p59)) (V p1143)
lemma p2022 : Aug 2 4 6 0 2 5 4 := Z 4 0 0 (V p395) (V p499)
lemma p2023 : Aug 4 5 6 0 14 2 9 := Y 2 0 0 (U p2022) (U p1496)
lemma p2024 : Aug 4 5 8 0 17 4 9 := Z 9 0 0 (V (U p2021)) p2023
lemma p2025 : Aug 3 4 4 2 2 2 4 := Y 2 1 1 (U p34) (U p34)
lemma p2026 : Aug 4 4 5 4 3 6 0 := Z 0 2 2 (V (U p363)) (V (U p2025))
lemma p2027 : Aug 4 5 8 4 13 0 6 := Z 6 0 4 (V p898) (V p2026)
lemma p2028 : Aug 5 8 8 4 4 13 15 := Y 13 0 4 (U p2024) (U p2027)
lemma p2029 : M 8 10 8 8 26 0 28 1 17 0 0 := J 0 4 4 p2020 (N 1 17 5 0 (U p2028))
lemma p2030 : Aug 3 3 5 3 0 6 0 := Z 0 0 3 (V (U p661)) (V p662)
lemma p2031 : Aug 3 5 5 3 9 0 3 := Y 0 0 3 (U p940) (U p2030)
lemma p2032 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U p1254) (U p1903)
lemma p2033 : Aug 5 5 8 3 3 13 9 := Z 9 3 0 (V (U p2031)) p2032
lemma p2034 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U p914)) (V p922)
lemma p2035 : Aug 4 5 5 1 12 1 7 := Y 1 0 1 (U p1296) (U p2034)
lemma p2036 : Aug 5 5 8 2 2 14 11 := Z 11 1 1 (V (U p2035)) (V (U p2035))
lemma p2037 : Aug 5 8 10 5 5 20 11 := Z 11 3 2 (V p2033) (V p2036)
lemma p2038 : Aug 4 5 5 2 9 0 8 := Y 0 0 2 (U p1296) (U p1166)
lemma p2039 : Aug 5 5 8 4 0 16 7 := Z 7 2 2 (V (U p2038)) (V (U p2038))
lemma p2040 : Aug 2 5 5 0 5 4 4 := Y 4 0 0 p67 p1980
lemma p2041 : Aug 3 3 3 0 3 3 3 := X 3 0 0 p572 (V p187)
lemma p2042 : Aug 3 3 5 0 5 5 3 := Z 3 0 0 (V (U p486)) p2041
lemma p2043 : Aug 3 5 5 0 5 5 7 := Y 5 0 0 (U p955) p2042
lemma p2044 : Aug 5 5 5 0 5 9 11 := X 5 0 0 p2040 p2043
lemma p2045 : Aug 5 5 8 1 5 19 8 := Z 8 1 0 (V (U p1021)) (V p2044)
lemma p2046 : Aug 5 8 10 5 5 15 15 := Z 15 4 1 (V p2039) (V p2045)
lemma p2047 : Aug 8 10 10 10 35 0 26 := Y 0 5 5 (U p2037) (U p2046)
lemma p2048 : M 8 10 18 18 61 0 18 1 17 0 0 := K 18 8 10 p2029 (N 1 17 0 8 p2047)
lemma p2049 : M 2 2 4 0 2 0 2 1 25 0 0 := K 2 0 0 p448 (N 1 25 0 2 (U p44))
lemma p2050 : M 2 4 4 0 6 0 4 1 25 0 0 := J 0 0 0 p2049 (N 1 25 2 0 (U p158))
lemma p2051 : M 1 2 2 0 2 0 0 1 27 0 0 := P (by decide)
lemma p2052 : M 1 2 2 0 2 0 0 1 28 0 0 := P (by decide)
lemma p2053 : M 2 2 2 0 2 0 0 1 27 0 0 := I 2 0 0 p2051 p2052
lemma p2054 : M 2 2 4 0 4 2 0 1 27 0 0 := K 0 0 0 p2053 (N 1 27 0 2 (V (U p44)))
lemma p2055 : M 2 4 4 0 6 2 2 1 27 0 0 := J 2 0 0 p2054 (N 1 27 2 0 p138)
lemma p2056 : M 4 4 4 0 6 2 6 1 25 0 0 := I 6 0 0 p2050 p2055
lemma p2057 : M 4 4 8 0 15 3 6 1 25 0 0 := K 6 0 0 p2056 (N 1 25 0 4 (U (V p221)))
lemma p2058 : Aug 4 4 6 2 7 11 0 := Z 0 1 1 (V (U p1069)) (V (U p1985))
lemma p2059 : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U p1380)) (V (U p221))
lemma p2060 : Aug 4 6 8 3 16 0 10 := Z 10 2 1 (V p2058) (V p2059)
lemma p2061 : M 4 10 8 3 31 0 16 1 25 0 0 := J 0 0 3 p2057 (N 1 25 4 0 p2060)
lemma p2062 : M 3 2 1 0 0 0 3 1 29 0 0 := R (by decide)
lemma p2063 : M 3 2 1 0 0 0 3 1 29 0 1 := R (by decide)
lemma p2064 : M 3 2 2 0 0 0 3 1 29 0 0 := K 3 0 0 p2062 p2063
lemma p2065 : M 3 2 4 0 2 0 3 1 29 0 0 := K 3 0 0 p2064 (N 1 29 0 2 (U (V p86)))
lemma p2066 : M 3 4 4 0 6 0 6 1 29 0 0 := J 0 0 0 p2065 (N 1 29 2 0 (U p395))
lemma p2067 : M 1 2 4 0 2 2 0 1 32 0 0 := P (by decide)
lemma p2068 : M 2 2 1 0 0 0 2 1 33 0 0 := R (by decide)
lemma p2069 : M 2 2 1 0 0 0 2 1 33 0 1 := R (by decide)
lemma p2070 : M 2 2 2 0 0 0 2 1 33 0 0 := K 2 0 0 p2068 p2069
lemma p2071 : M 2 2 4 0 2 0 2 1 33 0 0 := K 2 0 0 p2070 (N 1 33 0 2 (U p44))
lemma p2072 : M 3 2 4 0 2 2 2 1 32 0 0 := I 2 0 0 p2067 p2071
lemma p2073 : M 3 4 4 0 6 2 4 1 32 0 0 := J 2 0 0 p2072 (N 1 32 2 0 (U p499))
lemma p2074 : M 6 4 4 0 6 2 10 1 29 0 0 := I 6 0 0 p2066 p2073
lemma p2075 : M 6 4 8 2 12 3 8 1 29 0 0 := K 8 0 2 p2074 (N 1 29 0 4 (U (V p552)))
lemma p2076 : Aug 3 4 6 2 2 8 2 := Z 2 1 1 (V p922) (V p922)
lemma p2077 : Aug 3 4 6 1 3 7 4 := Z 4 0 1 (V (U p1143)) (V p1069)
lemma p2078 : Aug 4 6 6 3 15 1 6 := Y 1 2 1 (U p2076) (U p2077)
lemma p2079 : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U p118)) p329
lemma p2080 : Aug 2 6 6 0 18 1 5 := Y 1 0 0 (U p1762) p2079
lemma p2081 : Aug 2 6 6 0 18 0 6 := Y 0 0 0 p1209 p1209
lemma p2082 : Aug 4 6 6 0 18 1 11 := X 18 0 0 p2080 p2081
lemma p2083 : Aug 6 6 8 3 2 17 15 := Z 15 3 0 (V (U p2078)) (V (U p2082))
lemma p2084 : M 6 10 8 5 29 0 23 1 29 0 0 := J 0 2 3 p2075 (N 1 29 4 0 (U p2083))
lemma p2085 : M 10 10 8 8 26 0 39 1 25 0 0 := I 26 3 5 p2061 p2084
lemma p2086 : Aug 2 5 10 0 5 8 5 := Z 5 0 0 p941 p954
lemma p2087 : Aug 3 5 10 5 0 10 2 := Z 2 2 3 (V p1166) p1167
lemma p2088 : Aug 5 5 10 5 0 18 7 := X 0 0 5 p2086 p2087
lemma p2089 : Aug 3 5 6 0 3 9 6 := Z 6 0 0 (V (U p188)) (V p1297)
lemma p2090 : Aug 3 5 10 0 5 15 6 := Z 6 0 0 (V p1297) p2089
lemma p2091 : Aug 5 5 10 0 5 23 11 := X 5 0 0 p2086 p2090
lemma p2092 : Aug 5 10 10 5 5 18 18 := Y 18 5 0 p2088 p2091
lemma p2093 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V p158) (V p539)
lemma p2094 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U p2093) (U p1925)
lemma p2095 : Aug 4 5 10 4 18 2 5 := Z 5 2 2 p2094 p2094
lemma p2096 : Aug 3 5 6 1 11 3 5 := Z 5 1 0 (V p671) (V (U p1064))
lemma p2097 : Aug 3 5 6 0 12 0 9 := Z 9 0 0 (V p1064) (V p1064)
lemma p2098 : Aug 5 6 6 1 3 11 14 := Y 11 1 0 (U p2096) (U p2097)
lemma p2099 : Aug 5 6 10 1 3 21 14 := Z 14 0 1 (V (U p899)) p2098
lemma p2100 : Aug 5 10 10 5 5 17 19 := Y 17 4 1 (U p2095) p2099
lemma p2101 : Aug 10 10 10 10 0 35 37 := X 0 5 5 p2092 p2100
lemma p2102 : M 10 10 18 18 61 0 29 1 25 0 0 := K 29 8 10 p2085 (N 1 25 0 8 (U p2101))
lemma p2103 : M 18 10 18 36 43 0 47 1 17 0 0 := I 43 18 18 p2048 p2102
lemma p2104 : M 35 10 18 76 3 0 80 1 0 0 0 := I 3 40 36 p2006 p2103
lemma p2105 : M 4 1 4 0 0 4 2 1 0 0 18 := Q (by decide)
lemma p2106 : M 2 2 1 0 1 0 1 1 0 1 18 := R (by decide)
lemma p2107 : M 2 2 1 0 0 1 1 1 0 1 19 := R (by decide)
lemma p2108 : M 2 2 2 0 1 1 1 1 0 1 18 := K 1 0 0 p2106 p2107
lemma p2109 : M 2 2 1 0 1 0 1 1 0 1 20 := R (by decide)
lemma p2110 : M 2 2 1 0 0 1 1 1 0 1 21 := R (by decide)
lemma p2111 : M 2 2 2 0 1 1 1 1 0 1 20 := K 1 0 0 p2109 p2110
lemma p2112 : M 2 2 4 0 2 2 1 1 0 1 18 := K 1 0 0 p2108 p2111
lemma p2113 : M 2 4 4 0 8 2 1 1 0 1 18 := J 2 0 0 p2112 (N 1 0 3 18 (U p231))
lemma p2114 : M 4 4 4 2 6 2 2 1 0 1 18 := I 6 0 2 p2113 (N 1 2 1 18 p1309)
lemma p2115 : M 4 5 4 2 6 2 4 1 0 0 18 := J 2 0 2 p2105 p2114
lemma p2116 : M 8 5 4 3 5 3 13 1 0 0 18 := I 5 2 1 p2115 (N 1 4 0 18 (V p1070))
lemma p2117 : M 2 1 2 0 0 0 1 1 0 0 22 := Q (by decide)
lemma p2118 : M 1 2 2 0 2 0 0 1 0 1 22 := P (by decide)
lemma p2119 : M 2 2 2 0 2 0 1 1 0 1 22 := I 2 0 0 p2118 (N 1 1 1 22 p1)
lemma p2120 : M 2 3 2 0 2 0 2 1 0 0 22 := J 0 0 0 p2117 p2119
lemma p2121 : M 4 3 2 1 1 1 3 1 0 0 22 := I 1 0 1 p2120 (N 1 2 0 22 (V p21))
lemma p2122 : M 2 1 3 0 0 0 1 1 0 0 24 := Q (by decide)
lemma p2123 : M 2 2 1 0 1 0 1 1 0 1 24 := R (by decide)
lemma p2124 : M 1 2 2 0 2 0 0 1 0 1 25 := P (by decide)
lemma p2125 : M 2 2 2 0 2 0 1 1 0 1 25 := I 2 0 0 p2124 (N 1 1 1 25 p1)
lemma p2126 : M 2 2 3 0 3 0 1 1 0 1 24 := K 1 0 0 p2123 p2125
lemma p2127 : M 2 3 3 0 3 0 2 1 0 0 24 := J 0 0 0 p2122 p2126
lemma p2128 : M 4 3 3 0 3 2 4 1 0 0 24 := I 3 0 0 p2127 (N 1 2 0 24 p486)
lemma p2129 : M 4 3 5 1 4 3 3 1 0 0 22 := K 3 1 0 p2121 p2128
lemma p2130 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma p2131 : Aug 2 2 3 0 2 3 1 := Z 1 0 0 (V (U p2130)) (V p2)
lemma p2132 : Aug 2 4 5 1 3 4 2 := Z 2 0 1 (V p87) (V p755)
lemma p2133 : M 4 5 5 2 8 2 5 1 0 0 22 := J 2 1 1 p2129 (N 1 0 3 22 (U p2132))
lemma p2134 : Aug 3 4 5 1 3 4 5 := Z 5 0 1 (V (U p171)) (V p576)
lemma p2135 : Aug 4 5 5 2 8 2 7 := Y 2 1 1 (U p2132) (U p2134)
lemma p2136 : M 8 5 5 4 6 4 12 1 0 0 22 := I 6 2 2 p2133 (N 1 4 0 22 p2135)
lemma p2137 : M 8 5 9 7 11 7 9 1 0 0 18 := K 9 3 4 p2116 p2136
lemma p2138 : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U p362)) (V (U p1153))
lemma p2139 : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U p400)) (U (V (U p1069)))
lemma p2140 : Aug 4 5 8 3 13 3 6 := Z 6 2 1 (V p2138) (V p2139)
lemma p2141 : Aug 5 5 8 4 4 12 7 := Z 7 2 2 (V (U p924)) (V (U p924))
lemma p2142 : Aug 5 8 9 7 7 13 9 := Z 9 3 4 (V (U p2140)) (V p2141)
lemma p2143 : M 8 10 9 14 24 0 18 1 0 0 18 := J 0 7 7 p2137 (N 1 0 5 18 (U p2142))
lemma p2144 : Aug 4 5 6 2 10 0 9 := Z 9 1 1 (V (U p1331)) (V (U p1331))
lemma p2145 : Aug 4 5 9 3 15 0 8 := Z 8 1 2 (V (U p1331)) p2144
lemma p2146 : Aug 2 3 5 2 0 3 1 := Z 1 1 1 (V p33) p90
lemma p2147 : Aug 3 5 5 2 11 0 4 := Y 0 2 0 (U p2146) (U p1283)
lemma p2148 : Aug 5 5 6 4 0 8 9 := Z 9 2 2 (V (U p2147)) (V (U p2147))
lemma p2149 : Aug 5 5 9 6 0 12 7 := Z 7 2 4 (V (U p2147)) p2148
lemma p2150 : Aug 5 9 9 9 0 9 15 := Y 9 3 6 (U p2145) p2149
lemma p2151 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U p11) (U p59)
lemma p2152 : Aug 3 4 4 0 4 2 7 := Z 7 0 0 (V (U p2151)) (V (U p2151))
lemma p2153 : Aug 4 4 5 0 4 11 4 := Z 4 0 0 (V (U p362)) (V (U p2152))
lemma p2154 : Aug 4 5 5 0 10 1 11 := X 10 0 0 p1254 p1252
lemma p2155 : Aug 4 5 9 0 14 5 11 := Z 11 0 0 (V p2153) p2154
lemma p2156 : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (V (U p691)) (V (U p691))
lemma p2157 : Aug 3 4 5 0 6 8 2 := Z 2 0 0 (V (U p499)) (V p2156)
lemma p2158 : Aug 4 5 5 0 15 2 6 := Z 6 0 0 (V (U p262)) (V (U p2157))
lemma p2159 : Aug 5 5 9 0 4 14 15 := Z 15 0 0 (V (U p2158)) p1959
lemma p2160 : Aug 5 9 9 0 9 14 26 := Y 14 0 0 (U p2155) p2159
lemma p2161 : Aug 9 9 10 9 29 35 0 := Z 0 9 0 (U (V (U p2150))) (V (U p2160))
lemma p2162 : M 17 10 9 23 15 0 53 1 0 0 18 := I 15 14 9 p2143 (N 1 8 0 18 (V p2161))
lemma p2163 : M 2 2 2 0 0 0 2 1 0 0 27 := I 0 0 0 p516 (N 1 1 0 27 p43)
lemma p2164 : M 2 4 2 0 4 0 2 1 0 0 27 := J 0 0 0 p2163 (N 1 0 2 27 (U (V p260)))
lemma p2165 : M 4 4 2 0 4 0 6 1 0 0 27 := I 4 0 0 p2164 (N 1 2 0 27 (V p948))
lemma p2166 : M 2 4 1 0 2 0 2 1 0 0 29 := R (by decide)
lemma p2167 : M 2 4 1 0 0 1 2 1 0 0 30 := R (by decide)
lemma p2168 : M 2 4 1 0 2 0 2 1 0 0 31 := R (by decide)
lemma p2169 : M 2 4 2 0 2 1 2 1 0 0 30 := K 2 0 0 p2167 p2168
lemma p2170 : M 2 4 3 0 4 1 2 1 0 0 29 := K 2 0 0 p2166 p2169
lemma p2171 : M 4 4 3 0 4 2 6 1 0 0 29 := I 4 0 0 p2170 (N 1 2 0 29 (V p994))
lemma p2172 : M 4 4 5 0 8 2 6 1 0 0 27 := K 6 0 0 p2165 p2171
lemma p2173 : M 8 4 5 0 8 4 14 1 0 0 27 := I 8 0 0 p2172 (N 1 4 0 27 (U p1243))
lemma p2174 : M 1 2 2 0 0 0 0 1 0 0 32 := P (by decide)
lemma p2175 : M 2 2 2 0 0 0 2 1 0 0 32 := I 0 0 0 p2174 (N 1 1 0 32 p43)
lemma p2176 : M 2 4 2 0 4 0 2 1 0 0 32 := J 0 0 0 p2175 (N 1 0 2 32 (U (V p260)))
lemma p2177 : M 4 4 2 0 4 0 6 1 0 0 32 := I 4 0 0 p2176 (N 1 2 0 32 (V p948))
lemma p2178 : M 2 4 1 0 2 0 2 1 0 0 34 := R (by decide)
lemma p2179 : M 2 4 1 1 0 0 1 1 0 0 35 := R (by decide)
lemma p2180 : M 2 4 1 0 2 0 2 1 0 0 36 := R (by decide)
lemma p2181 : M 2 4 2 1 2 0 1 1 0 0 35 := K 1 1 0 p2179 p2180
lemma p2182 : M 2 4 3 1 4 0 1 1 0 0 34 := K 1 0 1 p2178 p2181
lemma p2183 : M 4 4 3 2 3 0 4 1 0 0 34 := I 3 1 1 p2182 (N 1 2 0 34 (V p580))
lemma p2184 : M 4 4 5 2 7 0 4 1 0 0 32 := K 4 0 2 p2177 p2183
lemma p2185 : M 8 4 5 2 7 1 12 1 0 0 32 := I 7 2 0 p2184 (N 1 4 0 32 (U p498))
lemma p2186 : M 8 4 10 2 15 5 12 1 0 0 27 := K 12 0 2 p2173 p2185
lemma p2187 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 p1093 p396
lemma p2188 : Aug 4 5 8 0 3 12 11 := Y 12 0 0 (U p253) (U p2187)
lemma p2189 : Aug 5 6 8 3 17 0 13 := Y 0 3 0 (U p1459) (U p2188)
lemma p2190 : Aug 4 5 6 1 14 9 1 := Z 1 1 0 (V (U p2034)) (V (U p1297))
lemma p2191 : Aug 5 6 8 2 18 2 13 := Z 13 1 1 (V (U p2190)) (V (U p2190))
lemma p2192 : Aug 6 8 10 5 2 26 15 := Z 15 3 2 (V (U p2189)) (V (U p2191))
lemma p2193 : M 8 10 10 7 41 0 27 1 0 0 27 := J 0 2 5 p2186 (N 1 0 4 27 (U p2192))
lemma p2194 : Aug 2 5 9 1 20 0 4 := Z 4 0 1 (V p896) p1373
lemma p2195 : Aug 3 4 5 0 12 6 0 := Z 0 0 0 (V (U p395)) (V (U p881))
lemma p2196 : Aug 3 5 8 0 19 3 6 := Z 6 0 0 (V p1102) (V p2195)
lemma p2197 : Aug 5 8 9 2 3 19 17 := Z 17 0 2 (V (U p2196)) (V p1498)
lemma p2198 : Aug 5 9 10 3 3 21 18 := Z 18 1 2 (V (U p2194)) (V p2197)
lemma p2199 : Aug 9 10 10 6 42 0 36 := Y 0 3 3 (U p2198) (U p2198)
lemma p2200 : M 17 10 10 13 35 0 63 1 0 0 27 := I 35 7 6 p2193 (N 1 8 0 27 p2199)
lemma p2201 : M 17 10 19 36 50 0 40 1 0 0 18 := K 40 23 13 p2162 p2200
lemma p2202 : Aug 9 10 18 18 62 0 24 := Z 24 9 9 (V p2004) (V p2004)
lemma p2203 : Aug 2 5 5 2 5 2 2 := Y 2 1 1 p45 p666
lemma p2204 : Aug 3 3 5 3 3 3 0 := Z 0 0 3 (V (U p187)) (U (V p662))
lemma p2205 : Aug 3 5 5 3 4 3 3 := Y 3 0 3 (U p188) p2204
lemma p2206 : Aug 5 5 5 5 2 5 5 := X 2 2 3 p2203 p2205
lemma p2207 : Aug 5 5 9 5 3 16 5 := Z 5 0 5 (V (U p2154)) p2206
lemma p2208 : Aug 5 5 7 1 3 15 10 := Y 15 1 0 (U p1317) (U p1103)
lemma p2209 : Aug 5 5 9 2 3 19 9 := Z 9 1 1 (V (U p1373)) p2208
lemma p2210 : Aug 5 9 10 7 6 14 14 := Z 14 5 2 (V p2207) (V p2209)
lemma p2211 : Aug 5 5 5 0 4 10 11 := Y 10 0 0 (U p1902) (U p1903)
lemma p2212 : Aug 5 5 9 2 5 17 9 := Z 9 2 0 (V (U p2094)) p2211
lemma p2213 : Aug 2 5 5 1 5 2 4 := Y 2 0 1 p277 p799
lemma p2214 : Aug 2 5 9 1 5 6 4 := Z 4 0 1 (V p913) p2213
lemma p2215 : Aug 3 5 5 1 3 5 6 := Y 5 0 1 (U p188) p671
lemma p2216 : Aug 3 5 9 3 3 9 4 := Z 4 2 1 (V p1166) p2215
lemma p2217 : Aug 5 5 9 4 2 15 8 := X 2 1 3 p2214 p2216
lemma p2218 : Aug 5 9 10 6 7 17 13 := Z 13 2 4 (V p2212) (V p2217)
lemma p2219 : Aug 9 10 10 13 31 0 27 := Y 0 7 6 (U p2210) (U p2218)
lemma p2220 : Aug 10 10 18 26 0 54 18 := Z 18 13 13 (V (U p2219)) (V (U p2219))
lemma p2221 : Aug 10 18 19 44 0 42 36 := Z 36 18 26 (V (U p2202)) (V p2220)
lemma p2222 : M 35 10 19 80 6 0 76 1 0 0 18 := I 6 36 44 p2201 (N 1 17 0 18 (U p2221))
lemma p2223 : M 35 10 37 156 9 0 0 1 0 0 0 := K 0 76 80 p2104 p2222
lemma p2224 : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma p2225 : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma p2226 : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 p2224 p2225
lemma p2227 : M 2 3 2 0 0 0 3 0 0 0 0 := J 0 0 0 p2226 (N 0 0 2 0 (U p43))
lemma p2228 : M 2 3 4 1 0 1 2 0 0 0 0 := K 2 0 1 p2227 (N 0 0 0 2 (V p33))
lemma p2229 : M 2 5 4 1 2 1 4 0 0 0 0 := J 1 1 0 p2228 (N 0 0 3 0 p138)
lemma p2230 : M 2 5 8 1 12 1 4 0 0 0 0 := K 4 1 0 p2229 (N 0 0 0 4 (V p896))
lemma p2231 : M 2 10 8 2 31 0 7 0 0 0 0 := J 0 1 1 p2230 (N 0 0 5 0 p1349)
lemma p2232 : Aug 2 5 10 1 20 1 4 := Z 4 1 0 p1373 p1254
lemma p2233 : Aug 2 3 5 1 7 1 1 := Z 1 0 1 (V (U p117)) p724
lemma p2234 : Aug 2 5 5 1 10 1 3 := Y 1 0 1 (U p277) p2233
lemma p2235 : Aug 2 5 10 1 25 1 3 := Z 3 1 0 p2234 p1124
lemma p2236 : Aug 2 10 10 2 45 0 7 := Y 0 1 1 p2232 p2235
lemma p2237 : M 2 10 18 4 76 0 5 0 0 0 0 := K 5 2 2 p2231 (N 0 0 0 8 p2236)
lemma p2238 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma p2239 : Aug 2 5 5 1 8 1 4 := Y 1 0 1 (U p277) p803
lemma p2240 : Aug 2 5 9 1 18 1 4 := Z 4 0 1 (V p896) p2239
lemma p2241 : Aug 2 5 9 1 22 1 3 := Z 3 0 1 (V p1031) p2234
lemma p2242 : Aug 2 9 10 2 40 7 0 := Z 0 1 1 (V p2240) (V p2241)
lemma p2243 : Aug 2 4 4 1 6 1 2 := Y 1 1 0 (U p10) (U p59)
lemma p2244 : Aug 2 4 6 1 11 1 2 := Z 2 0 1 (V (U p118)) p2243
lemma p2245 : Aug 2 4 10 1 19 2 2 := Z 2 0 1 p329 p2244
lemma p2246 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V p948) (V p539)
lemma p2247 : Aug 2 5 6 1 9 5 1 := Z 1 0 1 (V (U p277)) (V p2246)
lemma p2248 : Aug 2 5 6 1 12 5 0 := Z 0 1 0 (V p829) (V p188)
lemma p2249 : Aug 2 6 10 2 21 1 4 := Z 4 1 1 (V p2247) (V p2248)
lemma p2250 : Aug 2 10 10 3 40 0 6 := Y 0 1 2 p2245 p2249
lemma p2251 : Aug 2 10 19 5 80 0 4 := Z 4 2 3 (V p2242) p2250
lemma p2252 : M 2 10 37 9 156 0 0 0 0 0 0 := K 0 4 5 p2237 (N 0 0 0 18 p2251)
lemma p2253 : Aug 10 37 37 167 0 0 0 := (U (combine (by decide) p2223 p2252))
lemma p2254 : Aug 2 5 8 0 19 2 4 := Z 4 0 0 (V p1314) (V p1031)
lemma p2255 : Aug 5 8 8 2 2 17 17 := Z 17 0 2 (V (U p2254)) (V p1498)
lemma p2256 : Aug 8 8 10 4 34 34 0 := Z 0 2 2 (V (U p2255)) (V (U p2255))
lemma p2257 : Aug 8 10 16 8 68 0 30 := Z 30 4 4 (V p2256) (V p2256)
lemma p2258 : Aug 2 5 8 1 0 7 4 := Z 4 0 1 (V p913) (V p1457)
lemma p2259 : Aug 2 4 8 0 16 8 0 := Z 0 0 0 (V p392) (V p392)
lemma p2260 : Aug 2 8 8 0 32 0 8 := Z 8 0 0 (V p2259) (V p2259)
lemma p2261 : Aug 1 8 8 0 32 0 4 := matrix_leaf (by decide)
lemma p2262 : Aug 2 4 8 0 14 7 1 := Z 1 0 0 (V p220) (V p329)
lemma p2263 : Aug 2 4 8 0 18 7 0 := Z 0 0 0 (V p392) (V p206)
lemma p2264 : Aug 2 8 8 0 32 1 7 := Z 7 0 0 (V p2262) (V p2263)
lemma p2265 : Aug 3 8 8 0 32 1 11 := X 32 0 0 p2261 p2264
lemma p2266 : Aug 5 8 8 0 32 1 19 := X 32 0 0 p2260 p2265
lemma p2267 : Aug 5 8 10 1 39 23 0 := Z 0 1 0 (V (U p2258)) (V p2266)
lemma p2268 : Aug 8 10 10 2 46 0 38 := Z 38 1 1 (V (U p2267)) (V (U p2267))
lemma p2269 : Aug 4 4 4 0 2 6 8 := Z 8 0 0 (V (U p329)) (V (U p329))
lemma p2270 : Aug 4 4 8 0 3 17 6 := Z 6 0 0 (V p221) (V p2269)
lemma p2271 : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma p2272 : Aug 4 8 10 3 33 16 0 := Z 0 0 3 (V (U p2270)) (V p2060)
lemma p2273 : Aug 3 4 5 1 7 6 1 := Z 1 0 1 (V (U p499)) (V (U p922))
lemma p2274 : Aug 4 5 6 1 15 1 7 := Z 7 0 1 (V (U p1065)) (V (U p2273))
lemma p2275 : Aug 5 6 8 2 2 14 14 := Z 14 1 1 (V (U p2274)) (V (U p2274))
lemma p2276 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U p896)) (V p1070)
lemma p2277 : Aug 5 6 8 2 2 18 11 := Z 11 1 1 (V (U p2276)) (V (U p2276))
lemma p2278 : Aug 6 8 10 4 32 25 0 := Z 0 2 2 (V (U p2275)) (V (U p2277))
lemma p2279 : Aug 8 10 10 7 41 0 29 := Z 29 3 4 (V (U p2272)) (V (U p2278))
lemma p2280 : Aug 10 10 16 9 0 67 39 := Z 39 2 7 (V (U p2268)) (V (U p2279))
lemma p2281 : Aug 10 16 18 17 0 69 59 := Z 59 8 9 (V (U p2257)) (V p2280)
lemma p2282 : Aug 3 5 5 1 13 0 5 := Z 5 0 1 (V (U p1320)) (V (U p574))
lemma p2283 : Aug 5 5 8 1 1 15 13 := Z 13 1 0 (V (U p2282)) p1256
lemma p2284 : Aug 5 5 8 1 1 23 8 := Z 8 1 0 (V (U p1021)) (V p1982)
lemma p2285 : Aug 5 8 10 2 38 21 0 := Z 0 1 1 (V (U p2283)) (V (U p2284))
lemma p2286 : Aug 8 10 10 3 44 0 37 := Z 37 1 2 (V (U p2267)) (V (U p2285))
lemma p2287 : Aug 2 3 6 0 9 6 0 := Z 0 0 0 (V p661) (V p872)
lemma p2288 : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U p87)) (V p329)
lemma p2289 : Aug 2 4 6 1 8 4 1 := Z 1 0 1 (V p1143) (V p34)
lemma p2290 : Aug 6 8 10 5 31 23 0 := Z 0 2 3 (V (U p553)) (V (U p2083))
lemma p2291 : Aug 8 10 10 8 39 0 28 := Z 28 3 5 (V (U p2272)) (V (U p2290))
lemma p2292 : Aug 10 10 16 11 0 65 36 := Z 36 3 8 (V (U p2286)) (V (U p2291))
lemma p2293 : Aug 10 16 18 19 0 66 57 := Z 57 8 11 (V (U p2257)) (V p2292)
lemma p2294 : Aug 10 16 36 36 0 135 40 := Z 40 17 19 p2281 p2293
lemma p2295 : Aug 10 16 20 20 0 75 56 := Z 56 9 11 (V p2280) (V p2292)
lemma p2296 : Aug 4 5 8 1 17 1 9 := Z 9 0 1 (V p898) (V p1070)
lemma p2297 : Aug 4 8 10 2 36 17 0 := Z 0 1 1 (V p2296) (V p1350)
lemma p2298 : Aug 8 10 12 6 51 0 32 := Z 32 2 4 (V (U p2297)) (V p2256)
lemma p2299 : Aug 8 10 20 10 85 0 28 := Z 28 4 6 (V p2256) p2298
lemma p2300 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U p1380)) (V (U p393))
lemma p2301 : Aug 4 4 10 1 18 18 0 := Z 0 0 1 (V (U p393)) (U p2300)
lemma p2302 : Aug 4 10 12 3 54 0 16 := Z 16 1 2 (V p2301) (V p2297)
lemma p2303 : Aug 10 12 12 9 0 48 48 := Z 48 3 6 (V (U p2302)) (V (U p2298))
lemma p2304 : Aug 10 12 20 15 0 80 42 := Z 42 6 9 (V (U p2298)) p2303
lemma p2305 : Aug 10 20 20 25 0 70 70 := Z 70 10 15 (V (U p2299)) (V p2304)
lemma p2306 : Aug 10 20 36 45 0 126 50 := Z 50 20 25 (V p2295) p2305
lemma p2307 : Aug 10 36 36 81 0 90 90 := Z 90 36 45 (V p2294) (V p2306)
lemma p2308 : Aug 10 36 40 90 0 100 81 := Z 81 45 45 (V p2306) (V p2306)
lemma p2309 : Aug 10 36 76 171 0 190 0 := Z 0 81 90 p2307 p2308
lemma p2310 : Aug 10 20 40 50 0 140 45 := Z 45 25 25 p2305 p2305
lemma p2311 : Aug 10 40 40 100 0 90 90 := Z 90 50 50 (V p2310) (V p2310)
lemma p2312 : Aug 10 40 76 190 0 171 0 := Z 0 90 100 (V p2308) p2311
lemma p2313 : Aug 10 76 76 361 0 0 0 := Z 0 171 190 (V p2309) (V p2312)
lemma p2314 : Aug 2 4 9 0 0 9 4 := Z 4 0 0 p378 p913
lemma p2315 : Aug 2 5 9 0 0 9 5 := Z 5 0 0 (V p913) p954
lemma p2316 : Aug 2 9 9 0 0 9 9 := Z 9 0 0 (V p2314) (V p2315)
lemma p2317 : Aug 2 4 9 0 9 9 2 := Z 2 0 0 (V p362) p1248
lemma p2318 : Aug 2 9 9 0 9 7 9 := Z 9 0 0 (V p2317) (V p2315)
lemma p2319 : Aug 2 9 18 0 9 16 9 := Z 9 0 0 p2316 p2318
lemma p2320 : Aug 3 5 8 0 4 12 6 := Z 6 0 0 (V p1297) (V p1297)
lemma p2321 : Aug 3 8 9 0 4 12 12 := Z 12 0 0 (V p1843) (V p2320)
lemma p2322 : Aug 3 4 9 0 2 12 6 := Z 6 0 0 p217 p1297
lemma p2323 : Aug 3 6 9 0 3 12 9 := Z 9 0 0 (V p1165) (V p2089)
lemma p2324 : Aug 3 9 10 0 5 15 12 := Z 12 0 0 (V p2322) (V p2323)
lemma p2325 : Aug 3 9 18 0 9 27 12 := Z 12 0 0 (V p2321) p2324
lemma p2326 : Aug 5 9 18 0 9 43 21 := X 9 0 0 p2319 p2325
lemma p2327 : Aug 5 8 10 0 0 25 20 := Z 20 0 0 (V (U p1202)) (V p1361)
lemma p2328 : Aug 3 4 5 4 4 2 0 := Z 0 0 4 (V (U p994)) (V p1907)
lemma p2329 : Aug 4 5 6 4 11 0 4 := Z 4 0 4 (V (U p1065)) (V (U p2328))
lemma p2330 : Aug 5 6 6 4 0 9 11 := Z 11 0 4 (V (U p897)) (V (U p2329))
lemma p2331 : Aug 5 6 10 5 1 20 8 := Z 8 1 4 (V (U p2276)) (V p2330)
lemma p2332 : Aug 5 10 10 5 1 18 20 := Z 20 0 5 (V (U p1324)) (V p2331)
lemma p2333 : Aug 5 10 18 5 1 38 20 := Z 20 0 5 (V p2327) p2332
lemma p2334 : Aug 5 18 19 5 10 41 38 := Z 38 0 5 (V p2326) (V p2333)
lemma p2335 : Aug 4 5 9 2 19 0 8 := Z 8 0 2 (V p898) p2038
lemma p2336 : Aug 4 5 5 0 10 3 9 := X 10 0 0 p1254 p1902
lemma p2337 : Aug 5 5 9 0 6 21 10 := Z 10 0 0 (V (U p2336)) (V p2032)
lemma p2338 : Aug 5 9 9 2 6 18 19 := Z 19 2 0 (V (U p2335)) (V p2337)
lemma p2339 : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U p499)) (V (U p996))
lemma p2340 : Aug 4 5 9 0 20 2 10 := Z 10 0 0 (V p898) p1298
lemma p2341 : Aug 5 5 6 0 3 15 10 := Z 10 0 0 (V (U p1255)) (V (U p1903))
lemma p2342 : Aug 5 6 9 0 3 20 15 := Z 15 0 0 (V (U p899)) (V p2341)
lemma p2343 : Aug 5 9 10 0 5 25 20 := Z 20 0 0 (V (U p2340)) (V p2342)
lemma p2344 : Aug 5 9 19 2 11 44 18 := Z 18 2 0 (V p2338) p2343
lemma p2345 : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U p1373)) (V (U p2038))
lemma p2346 : Aug 5 6 9 3 0 18 12 := Z 12 0 3 (V (U p899)) (V p2345)
lemma p2347 : Aug 5 9 10 5 0 20 16 := Z 16 2 3 (V (U p2335)) (V p2346)
lemma p2348 : Aug 5 6 10 0 0 25 15 := Z 15 0 0 (V (U p899)) p900
lemma p2349 : Aug 5 10 10 0 0 25 25 := Z 25 0 0 (V (U p1324)) (V p2348)
lemma p2350 : Aug 5 10 19 5 0 41 20 := Z 20 5 0 (V p2347) p2349
lemma p2351 : Aug 5 19 19 7 11 38 39 := Z 39 2 5 (V p2344) (V p2350)
lemma p2352 : Aug 5 19 37 12 21 76 34 := Z 34 5 7 (V p2334) p2351
lemma p2353 : Aug 5 5 8 0 4 20 10 := Z 10 0 0 (V (U p1298)) (V (U p1298))
lemma p2354 : Aug 5 8 9 0 4 20 20 := Z 20 0 0 (V (U p1202)) (V p2353)
lemma p2355 : Aug 5 5 6 3 1 11 8 := Z 8 1 2 (V (U p1373)) (V (U p2094))
lemma p2356 : Aug 5 6 9 3 3 17 11 := Z 11 0 3 (V (U p2023)) (V p2355)
lemma p2357 : Aug 5 9 10 3 5 21 17 := Z 17 0 3 (V (U p2340)) (V p2356)
lemma p2358 : Aug 5 9 18 3 9 41 17 := Z 17 0 3 (V p2354) p2357
lemma p2359 : Aug 5 8 10 1 1 23 19 := Z 19 0 1 (V (U p1202)) (V p1351)
lemma p2360 : Aug 4 5 10 3 21 1 6 := Z 6 1 2 (V p2139) p1497
lemma p2361 : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U p897)) (V (U p1497))
lemma p2362 : Aug 5 6 10 2 0 22 13 := Z 13 0 2 (V (U p899)) p2361
lemma p2363 : Aug 5 10 10 5 1 19 19 := Z 19 3 2 (V (U p2360)) (V p2362)
lemma p2364 : Aug 5 10 18 6 2 38 18 := Z 18 1 5 (V p2359) p2363
lemma p2365 : Aug 5 18 19 9 11 35 35 := Z 35 3 6 (V p2358) (V p2364)
lemma p2366 : Aug 4 5 9 3 17 2 6 := Z 6 1 2 (V p2139) p2094
lemma p2367 : Aug 3 5 5 4 7 1 1 := Z 1 1 3 (V (U p666)) (V (U p663))
lemma p2368 : Aug 5 5 5 5 1 5 6 := Z 6 1 4 (V (U p1373)) (V (U p2367))
lemma p2369 : Aug 5 5 9 7 1 13 4 := Z 4 2 5 (V (U p2038)) p2368
lemma p2370 : Aug 5 9 9 10 3 10 10 := Z 10 3 7 (V (U p2366)) (V p2369)
lemma p2371 : Aug 5 6 9 5 0 15 10 := Z 10 2 3 (V (U p1497)) (V p2345)
lemma p2372 : Aug 5 9 10 8 2 16 12 := Z 12 3 5 (V (U p2366)) (V p2371)
lemma p2373 : Aug 5 9 19 18 5 26 2 := Z 2 10 8 p2370 p2372
lemma p2374 : Aug 5 6 10 2 2 22 12 := Z 12 0 2 (V (U p2023)) (V p2361)
lemma p2375 : Aug 5 10 10 5 3 18 19 := Z 19 3 2 (V (U p2360)) (V p2374)
lemma p2376 : Aug 5 10 19 8 6 36 16 := Z 16 3 5 (V p2198) p2375
lemma p2377 : Aug 5 19 19 26 11 18 18 := Z 18 18 8 (V p2373) (V p2376)
lemma p2378 : Aug 5 19 37 35 22 53 9 := Z 9 9 26 (V p2365) p2377
lemma p2379 : Aug 5 37 38 47 43 43 41 := Z 41 12 35 (V p2352) (V p2378)
lemma p2380 : Aug 3 5 9 0 7 12 6 := Z 6 0 0 (V p1297) p945
lemma p2381 : Aug 3 9 9 0 9 12 12 := Z 12 0 0 (V p2322) (V p2380)
lemma p2382 : Aug 5 9 9 0 9 19 21 := X 9 0 0 p2318 p2381
lemma p2383 : Aug 4 5 5 3 6 1 7 := Z 7 0 3 (V (U p896)) (V (U p1370))
lemma p2384 : Aug 5 5 9 3 6 18 6 := Z 6 3 0 (V (U p2383)) (V p2044)
lemma p2385 : Aug 5 9 9 5 6 14 16 := Z 16 2 3 (V (U p2335)) (V p2384)
lemma p2386 : Aug 5 9 18 5 15 37 14 := Z 14 0 5 (V p2382) (V p2385)
lemma p2387 : Aug 5 9 10 0 3 25 21 := Y 25 0 0 (U p1324) p1375
lemma p2388 : Aug 5 10 18 5 3 37 20 := Z 20 0 5 (V p2387) (V p2347)
lemma p2389 : Aug 5 18 19 10 18 34 32 := Z 32 5 5 (V p2386) (V p2388)
lemma p2390 : Aug 4 5 9 3 16 1 7 := Z 7 0 3 (V p898) p2383
lemma p2391 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U p940) (U p671)
lemma p2392 : Aug 5 5 6 2 3 13 7 := Z 7 1 1 (V (U p1018)) (V (U p2391))
lemma p2393 : Aug 5 6 9 2 3 17 13 := Z 13 0 2 (V (U p899)) (V p2392)
lemma p2394 : Aug 5 9 10 5 4 20 14 := Z 14 3 2 (V (U p2390)) (V p2393)
lemma p2395 : Aug 5 9 19 5 13 41 14 := Z 14 0 5 (V p2382) p2394
lemma p2396 : Aug 5 19 19 10 13 34 36 := Z 36 5 5 (V p2395) (V p2350)
lemma p2397 : Aug 5 19 37 20 31 68 24 := Z 24 10 10 (V p2389) (V p2396)
lemma p2398 : Aug 3 5 6 4 10 0 2 := Z 2 2 2 (V (U p1999)) (V (U p1999))
lemma p2399 : Aug 5 6 9 6 0 15 8 := Z 8 4 2 (V (U p2398)) (V p2361)
lemma p2400 : Aug 5 9 10 8 0 16 13 := Z 13 2 6 (V (U p2335)) (V p2399)
lemma p2401 : Aug 5 10 18 11 3 31 13 := Z 13 3 8 (V p2198) (V p2400)
lemma p2402 : Aug 5 18 20 16 6 33 26 := Z 26 5 11 (V p2388) (V p2401)
lemma p2403 : Aug 2 3 3 0 2 2 3 := Z 3 0 0 (V (U p31)) (V p2131)
lemma p2404 : Aug 3 3 5 0 6 6 2 := Z 2 0 0 (V (U p2403)) (U (V (U p670)))
lemma p2405 : Aug 3 5 6 0 15 2 6 := Z 6 0 0 (V p2404) (V (U p1064))
lemma p2406 : Aug 5 5 6 0 2 15 11 := Y 15 0 0 (U p897) (U p2405)
lemma p2407 : Aug 5 6 9 0 2 21 15 := Z 15 0 0 (V (U p899)) (V p2406)
lemma p2408 : Aug 5 9 10 2 2 23 19 := Z 19 2 0 (V (U p2335)) (V p2407)
lemma p2409 : Aug 5 10 19 2 2 44 23 := Z 23 2 0 (V p2408) p2349
lemma p2410 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 p1902 p1124
lemma p2411 : Aug 4 5 10 0 25 2 9 := X 25 0 0 p1374 p2410
lemma p2412 : Aug 5 6 10 0 2 25 14 := Y 25 0 0 (U p1374) (U p2411)
lemma p2413 : Aug 5 10 10 0 2 24 25 := Z 25 0 0 (V (U p1324)) (V p2412)
lemma p2414 : Aug 5 10 19 3 5 43 21 := Z 21 3 0 (V p2198) (V p2413)
lemma p2415 : Aug 5 19 20 5 7 44 41 := Z 41 2 3 (V p2409) (V p2414)
lemma p2416 : Aug 5 20 37 21 13 67 28 := Z 28 16 5 (V p2402) (V p2415)
lemma p2417 : Aug 5 37 39 41 44 52 47 := Z 47 20 21 (V p2397) (V p2416)
lemma p2418 : Aug 5 37 77 88 87 95 0 := Z 0 47 41 p2379 p2417
lemma p2419 : Aug 5 9 10 5 2 20 15 := Z 15 0 5 (V (U p2340)) (V p2371)
lemma p2420 : Aug 5 10 19 5 4 39 20 := Z 20 5 0 (V p2419) p2413
lemma p2421 : Aug 4 5 10 1 22 1 9 := Z 9 0 1 (V p898) p2276
lemma p2422 : Aug 5 9 10 1 6 22 20 := Y 22 1 0 (U p2421) p2091
lemma p2423 : Aug 5 10 19 6 11 38 17 := Z 17 1 5 (V p2422) p2092
lemma p2424 : Aug 5 19 20 11 15 37 33 := Z 33 5 6 (V p2420) (V p2423)
lemma p2425 : Aug 5 20 38 22 30 66 26 := Z 26 11 11 (V p2424) (V p2424)
lemma p2426 : Aug 5 9 10 4 6 18 17 := Z 17 2 2 (V p2209) (V p2209)
lemma p2427 : Aug 5 10 10 0 10 22 23 := Z 23 0 0 (V p2091) (V p2091)
lemma p2428 : Aug 5 10 19 4 16 40 18 := Z 18 4 0 (V p2426) (V p2427)
lemma p2429 : Aug 5 19 20 9 20 38 35 := Z 35 4 5 (V p2428) (V p2420)
lemma p2430 : Aug 5 19 20 14 17 33 30 := Z 30 6 8 (V p2423) (V p2376)
lemma p2431 : Aug 5 20 38 23 37 65 24 := Z 24 9 14 (V p2429) (V p2430)
lemma p2432 : Aug 5 38 40 45 67 50 43 := Z 43 22 23 (V p2425) (V p2431)
lemma p2433 : Aug 5 19 20 6 10 42 40 := Z 40 3 3 (V p2414) (V p2414)
lemma p2434 : Aug 5 10 20 5 3 44 19 := Z 19 0 5 (V p2413) p2363
lemma p2435 : Aug 5 20 20 10 6 38 39 := Z 39 5 5 (V p2434) (V p2434)
lemma p2436 : Aug 5 20 39 16 16 79 32 := Z 32 6 10 (V p2433) (V p2435)
lemma p2437 : Aug 5 10 19 0 3 46 25 := Z 25 0 0 (V p2387) p2349
lemma p2438 : Aug 4 5 10 4 18 0 6 := Z 6 2 2 p2038 p2038
lemma p2439 : Aug 2 5 5 1 0 4 4 := Z 4 0 1 (V p952) (V p700)
lemma p2440 : Aug 2 5 10 1 5 7 4 := Z 4 0 1 p941 p2439
lemma p2441 : Aug 3 5 6 2 2 6 5 := Z 5 1 1 (V (U p829)) (V p1925)
lemma p2442 : Aug 3 5 10 4 2 10 3 := Z 3 2 2 (V p1166) p2441
lemma p2443 : Aug 5 5 10 5 1 17 7 := X 1 1 4 p2440 p2442
lemma p2444 : Aug 5 9 10 9 1 13 13 := Y 13 4 5 (U p2438) p2443
lemma p2445 : Aug 5 5 10 5 1 19 6 := Z 6 2 3 (V (U p2038)) p2355
lemma p2446 : Aug 5 10 10 10 2 12 14 := Z 14 5 5 (V p2445) (V p2445)
lemma p2447 : Aug 5 10 19 19 3 27 3 := Z 3 9 10 (V p2444) (V p2446)
lemma p2448 : Aug 5 19 20 19 6 28 27 := Z 27 0 19 (V p2437) (V p2447)
lemma p2449 : Aug 5 10 20 10 4 39 13 := Z 13 5 5 (V p2332) (V p2375)
lemma p2450 : Aug 5 20 20 15 7 32 34 := Z 34 5 10 (V p2434) (V p2449)
lemma p2451 : Aug 5 20 39 34 13 61 13 := Z 13 19 15 (V p2448) (V p2450)
lemma p2452 : Aug 5 39 40 50 29 45 45 := Z 45 16 34 (V p2436) (V p2451)
lemma p2453 : Aug 5 40 77 95 96 88 0 := Z 0 45 50 (V p2432) (V p2452)
lemma p2454 : Aug 5 77 77 183 183 0 0 := Z 0 88 95 (V p2418) (V p2453)
lemma p2455 : Aug 10 77 77 366 0 0 0 := X 0 183 183 p2454 p2454

end ExtendedSeeds

namespace EightSeeds

theorem span8 : CriticalTensor.Spans 8 8 8 24 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p18
theorem span9 : CriticalTensor.Spans 8 9 9 27 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p42
theorem span10 : CriticalTensor.Spans 8 10 10 31 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p82
theorem span15 : CriticalTensor.Spans 8 15 15 50 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p130
theorem span16 : CriticalTensor.Spans 8 16 16 54 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p168
theorem span33 : CriticalTensor.Spans 8 33 33 121 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p291
theorem span34 : CriticalTensor.Spans 8 34 34 125 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p594

end EightSeeds

namespace NineSeeds

theorem span9 : CriticalTensor.Spans 9 9 9 30 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p634
theorem span10 : CriticalTensor.Spans 9 10 10 34 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p676
theorem span11 : CriticalTensor.Spans 9 11 11 38 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p733
theorem span12 : CriticalTensor.Spans 9 12 12 42 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p748
theorem span15 : CriticalTensor.Spans 9 15 15 55 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p788
theorem span18 : CriticalTensor.Spans 9 18 18 68 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p816
theorem span21 : CriticalTensor.Spans 9 21 21 81 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p842
theorem span28 : CriticalTensor.Spans 9 28 28 112 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p861
theorem span41 : CriticalTensor.Spans 9 41 41 170 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1305
theorem span70 : CriticalTensor.Spans 9 70 70 300 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1344
theorem span217 : CriticalTensor.Spans 9 217 217 961 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1516

end NineSeeds

namespace TenSeeds

theorem span10 : CriticalTensor.Spans 10 10 10 36 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1522
theorem span11 : CriticalTensor.Spans 10 11 11 41 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1533
theorem span12 : CriticalTensor.Spans 10 12 12 45 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1543
theorem span13 : CriticalTensor.Spans 10 13 13 50 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1570
theorem span16 : CriticalTensor.Spans 10 16 16 64 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1577
theorem span17 : CriticalTensor.Spans 10 17 17 69 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1632
theorem span23 : CriticalTensor.Spans 10 23 23 98 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1705
theorem span24 : CriticalTensor.Spans 10 24 24 103 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1798
theorem span36 : CriticalTensor.Spans 10 36 36 162 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p1887
theorem span37 : CriticalTensor.Spans 10 37 37 167 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p2253
theorem span76 : CriticalTensor.Spans 10 76 76 361 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p2313
theorem span77 : CriticalTensor.Spans 10 77 77 366 := CriticalAugmented.zero_iff_spans.mp ExtendedSeeds.p2455

end TenSeeds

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

/- # Width-two borders for 8, 9, 10 slices

A binary right inverse certifies each starting configuration and the
blocks extending it. Every extension retains both exterior directions
on each anchored point. The helper lemmas for assembling blocks are
adapted from Matt Dorman's six-slice construction.
-/

namespace CriticalTensor.ExtendedBorderSupport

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

end CriticalTensor.ExtendedBorderSupport

namespace CriticalTensor.ExtendedBorderSupport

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

end CriticalTensor.ExtendedBorderSupport

namespace CriticalTensor.ExtendedBorderSupport.Pencils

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

end CriticalTensor.ExtendedBorderSupport.Pencils


namespace CriticalTensor.ExtendedBorderSupport.Tiles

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

end CriticalTensor.ExtendedBorderSupport.Tiles


namespace CriticalTensor.ExtendedBorderSupport.Binary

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

end CriticalTensor.ExtendedBorderSupport.Binary

namespace CriticalTensor.ExtendedBorderSupport.Cells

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

end CriticalTensor.ExtendedBorderSupport.Cells


namespace CriticalTensor.ExtendedBorderSupport.Cells

open CriticalTensor.ExtendedBorderSupport.Pencils CriticalTensor.ExtendedBorderSupport.Tiles

def mask {s d : ℕ} (data : Array ℕ) (t : Fin s) (k : Fin d) : ℤ :=
  Binary.intBit ((data[t.val]?.getD 0).testBit k.val)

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

end CriticalTensor.ExtendedBorderSupport.Cells

namespace CriticalTensor.ExtendedBorderSupport.Cells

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

end CriticalTensor.ExtendedBorderSupport.Cells

namespace CriticalTensor.ExtendedBorderSupport.Cells

/-- Split the finite matrix test by rows to keep kernel reduction bounded. -/
def Segment {n : ℕ} (P : Fin n → Prop) (lo hi : ℕ) : Prop :=
  ∀ i : Fin n, lo ≤ i.val → i.val < hi → P i

lemma Segment.check {n lo hi : ℕ} {P : Fin n → Prop} (hn : 0 < n)
    (h : ∀ i : Fin (hi-lo), P ⟨(lo+i.val)%n,Nat.mod_lt _ hn⟩) : Segment P lo hi := by
  intro i hl hh
  let j : Fin (hi-lo) := ⟨i.val-lo, by omega⟩
  have eq : (⟨(lo+j.val)%n,Nat.mod_lt _ hn⟩ : Fin n) = i := by
    apply Fin.ext
    change (lo+(i.val-lo))%n = i.val
    rw [Nat.add_sub_of_le hl,Nat.mod_eq_of_lt i.isLt]
  exact eq ▸ h j

lemma Segment.append {n lo mid hi : ℕ} {P : Fin n → Prop}
    (a : Segment P lo mid) (b : Segment P mid hi) : Segment P lo hi := by
  intro i hl hh
  rcases lt_or_ge i.val mid with e|e
  · exact a i hl e
  · exact b i e hh

lemma Segment.done {n : ℕ} {P : Fin n → Prop} (h : Segment P 0 n) (i : Fin n) : P i :=
  h i (Nat.zero_le _) i.isLt

end CriticalTensor.ExtendedBorderSupport.Cells

namespace CriticalTensor.EightBorder.Cells

open CriticalTensor.ExtendedBorderSupport CriticalTensor.ExtendedBorderSupport.Cells
open Pencils Tiles Binary

def outA {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[3, 2, 3, 2, 2, 1, 3, 1]
def outB {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[2, 1, 1, 2, 3, 3, 3, 1]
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

private def y : Fin 8 → Fin 5 → ℤ := mask #[0x1b, 0xa, 3, 0x13, 3, 0x1a, 0x14, 0x17]
private def z : Fin 8 → Fin 5 → ℤ := mask #[0x11, 0x1e, 6, 0x14, 0x19, 0x1c, 0, 0xc]
private def aIn : Fin 9 → Fin 5 → ℤ := mask #[0xa, 0x11, 0x1b, 0xf, 0x1f, 0x10, 0x1c, 8, 8]
private def bIn : Fin 9 → Fin 5 → ℤ := mask #[0x15, 6, 8, 0xc, 0x1b, 1, 3, 0x10, 1]
private def cIn : Fin 9 → Fin 8 → ℤ := mask #[0xc7, 0xcc, 0x1d, 0xe0, 0xd1, 0xfe, 0x63, 0x41, 0x98]

/-- The core has 192 entries and uses 212 tangent directions. -/
private def M : Matrix (Rows (Fin 5) (Fin 8))
    (Cols (Fin 5) (Fin 8) (Fin 8) (Fin 9) (Fin 0)) ℤ :=
  Pencils.matrix (fun t => Sum.elim (outA t) (y t)) (fun t => Sum.elim (outB t) (z t)) basisC
    aIn bIn cIn 0 0

private def roomCols0 : Array ℕ := #[0x1000000010100, 0x100000001010000000000000000, 0x1000000000000000000000000000000, 0x10000000000000000000000000000000000, 0x100000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000, 0x100010000000100010000000000000100000000000001, 0x10001000000010001000000000000010000000000000100, 0x1000000000000010000, 0x100000000000001000000, 0x10000000000000100000000, 0x1000000000000010000000000, 0x100000000000001000000000000, 0x10001000000010001000100000001010001000000010100, 0x20002000000020002000200000002020002000000020200, 0x40004000000040004000400000004040004000000040400, 0x80008000000080008000800000008080008000000080800, 0x100010000000100010001000000010100010000000101000, 0x200020000000200020002000000020200020000000202000, 0x400040000000400040004000000040400040000000404000, 0x800080000000800080008000000080800080000000808000, 0x2020202000002, 0x202020200000200000000000000]
private def roomCols1 : Array ℕ := #[0x20000000000000000000000000000, 0x200000000000000000000000000000000, 0x2000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000, 0x20000000200000000000000000200000000000000, 0x2000000020000000000000000020000000000000000, 0x2000000000000000000, 0x200000000000000000000, 0x20000000000000000000000, 0x2000000000000000000000000, 0x200000000000000000000000000, 0x10000000100000101010100000100000000000000, 0x20000000200000202020200000200000000000000, 0x40000000400000404040400000400000000000000, 0x80000000800000808080800000800000000000000, 0x100000001000001010101000001000000000000000, 0x200000002000002020202000002000000000000000, 0x400000004000004040404000004000000000000000, 0x800000008000008080808000008000000000000000, 0x404000004, 0x40400000400000000000000, 0x40000000000000000000000000000, 0x400000000000000000000000000000000]
private def roomCols2 : Array ℕ := #[0x4000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000, 0x400040000000000000400000000000004, 0x40004000000000000040000000000000400, 0x4000000000000040000, 0x400000000000004000000, 0x40000000000000400000000, 0x4000000000000040000000000, 0x400000000000004000000000000, 0x100010000010100000100000101000001, 0x200020000020200000200000202000002, 0x400040000040400000400000404000004, 0x800080000080800000800000808000008, 0x1000100000101000001000001010000010, 0x2000200000202000002000002020000020, 0x4000400000404000004000004040000040, 0x8000800000808000008000008080000080, 0x8000800000800, 0x800080000080000000000000000, 0x8000000000000000000000000000000, 0x80000000000000000000000000000000000, 0x800000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000]
private def roomCols3 : Array ℕ := #[0x80000000000000000000000000000000000000000000000, 0x800000000000800080000000000000800000000000000, 0x80000000000080008000000000000080000000000000000, 0x8000000000000000000, 0x800000000000000000000, 0x80000000000000000000000, 0x8000000000000000000000000, 0x800000000000000000000000000, 0x10000000000010001000100010000010000000000000000, 0x20000000000020002000200020000020000000000000000, 0x40000000000040004000400040000040000000000000000, 0x80000000000080008000800080000080000000000000000, 0x100000000000100010001000100000100000000000000000, 0x200000000000200020002000200000200000000000000000, 0x400000000000400040004000400000400000000000000000, 0x800000000000800080008000800000800000000000000000, 0x10100000101010, 0x1010000010101000000000000000, 0x10100000000000000000000000000000, 0x101000000000000000000000000000000000, 0x1010000000000000000000000000000000000000, 0x10100000000000000000000000000000000000000000, 0x101000000000000000000000000000000000000000000000, 0x1000100000000000001000000000000000]
private def roomCols4 : Array ℕ := #[0x100010000000000000100000000000000000, 0x10000000000000000000, 0x1000000000000000000000, 0x100000000000000000000000, 0x10000000000000000000000000, 0x1000000000000000000000000000, 0x10101010101000001010100000000000000, 0x20202020202000002020200000000000000, 0x40404040404000004040400000000000000, 0x80808080808000008080800000000000000, 0x101010101010000010101000000000000000, 0x202020202020000020202000000000000000, 0x404040404040000040404000000000000000, 0x808080808080000080808000000000000000, 0x20202000002020, 0x2020200000202000000000000000, 0x20200000000000000000000000000000, 0x202000000000000000000000000000000000, 0x2020000000000000000000000000000000000000, 0x20200000000000000000000000000000000000000000, 0x202000000000000000000000000000000000000000000000, 0x2000200000002000000000000000000000000000000020, 0x200020000000200000000000000000000000000000002000, 0x200000]
private def roomCols5 : Array ℕ := #[0x20000000, 0x2000000000, 0x200000000000, 0x20000000000000, 0x10101010000010100000000000000000001010100000101, 0x20202020000020200000000000000000002020200000202, 0x40404040000040400000000000000000004040400000404, 0x80808080000080800000000000000000008080800000808, 0x101010100000101000000000000000000010101000001010, 0x202020200000202000000000000000000020202000002020, 0x404040400000404000000000000000000040404000004040, 0x808080800000808000000000000000000080808000008080, 0x4040, 0x404000000000000000, 0x40400000000000000000000000000000, 0x404000000000000000000000000000000000, 0x4040000000000000000000000000000000000000, 0x40400000000000000000000000000000000000000000, 0x404000000000000000000000000000000000000000000000, 0x4000000040000000000000000000004000000000000040, 0x400000004000000000000000000000400000000000004000, 0x40000000000000400000, 0x4000000000000040000000, 0x400000000000004000000000]
private def roomCols6 : Array ℕ := #[0x40000000000000400000000000, 0x4000000000000040000000000000, 0x10100000101000000000000000000010100000000000101, 0x20200000202000000000000000000020200000000000202, 0x40400000404000000000000000000040400000000000404, 0x80800000808000000000000000000080800000000000808, 0x101000001010000000000000000000101000000000001010, 0x202000002020000000000000000000202000000000002020, 0x404000004040000000000000000000404000000000004040, 0x808000008080000000000000000000808000000000008080, 0x808000000080, 0x80800000008000000000000000, 0x800000000000000000000000000000, 0x8000000000000000000000000000000000, 0x80000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000, 0x8000000080008000800000000000000000000000000080, 0x800000008000800080000000000000000000000000008000, 0x800000, 0x80000000, 0x8000000000, 0x800000000000, 0x80000000000000]
private def roomCols7 : Array ℕ := #[0x100000001000100010000000000000000010100000001, 0x200000002000200020000000000000000020200000002, 0x400000004000400040000000000000000040400000004, 0x800000008000800080000000000000000080800000008, 0x1000000010001000100000000000000000101000000010, 0x2000000020002000200000000000000000202000000020, 0x4000000040004000400000000000000000404000000040, 0x8000000080008000800000000000000000808000000080, 0xc700c700c70000, 0xc700c700c7000000000000000000, 0xc7000000c700000000000000000000000000000000, 0xc7000000c70000000000000000000000000000000000, 0xcccc000000, 0xcccc00000000000000000000, 0xcc00000000000000cc0000000000000000000000000000, 0xcc00000000000000cc000000000000000000000000000000, 0x1d0000000000, 0x1d000000000000000000000000, 0x1d001d0000001d001d0000000000000000000000000000, 0x1d001d0000001d001d000000000000000000000000000000, 0xe0e000000000, 0xe0e00000000000000000000000, 0xe000e000e000e00000000000000000000000000000, 0xe000e000e000e0000000000000000000000000000000]
private def roomCols8 : Array ℕ := #[0xd1d100d1d10000, 0xd1d100d1d1000000000000000000, 0xd100d100d100d100d10000000000000000000000000000, 0xd100d100d100d100d1000000000000000000000000000000, 0xfe0000, 0xfe000000000000000000, 0xfe00000000000000000000000000000000000000000000, 0xfe0000000000000000000000000000000000000000000000, 0x63630000, 0x6363000000000000000000, 0x6300630063000000000000000000000000000000000000, 0x630063006300000000000000000000000000000000000000, 0x41000000000000, 0x4100000000000000000000000000, 0x410000000000000000000000000000000000000000, 0x41000000000000000000000000000000000000000000, 0x980000, 0x98000000000000000000, 0x980000000000000000000000000000000000000000, 0x98000000000000000000000000000000000000000000]
private def roomCols (i : ℕ) : ℕ := ((#[roomCols0, roomCols1, roomCols2, roomCols3, roomCols4, roomCols5, roomCols6, roomCols7, roomCols8][i/24]?).getD #[])[i%24]?.getD 0

private def roomInv0 : Array ℕ := #[0xd0d1c024d4418be0a0acc411c10105c8617bb0c5fdcd1c110834b, 0xc0962124a260cd2892d88445ac20d603775818211aac7d3e88616, 0xd1932524b40a52289890c44510817ae461fb98912ca84fdb08c58, 0xd09f252794094b288cb7844413997eec11cb9a91492c7ee308f79, 0xd09b9124970a1d6cb6cb844caf18fae611ebbc9186ac7fe1c9a6a, 0xd1ffea24d60a0f409a588429b6bd792007481891eecd678288c2a, 0x100040037400c80006000000000000010000000000000000, 0x37000000000000000000000000000000000000000, 0x1000100001037404069406000040000100000000000000001b7d, 0xd119e826c240f5e05081c7194d94f5c7126b906356480106812ae, 0xd19f2524b4491f8898d0c44410a97eec07483884952c244b08c58, 0x81971c12b689f88eba62d42d5c01ffb26174cc81a6e04ed9e8937, 0xd09b9124970a1d68b6cb844caf18e72611ebbc9186ac7fe1c9a6a, 0xd1ffea24d60a0f409a58842e16bd792007481891eecd678288c2a, 0x100040037400c81006000000000000010000000000000000, 0xc108090622033ae00cd540694f99aae7766bb000604c303880321, 0x1000004000000000040000100000000000000001b7c, 0x10090400064352a0386f0001bd99a8ef6010201653806a9180000, 0xc000000434da0004000010038040866b3a01613806b9000000, 0x100488000303cda0004010084ca10faa06a3a00040800100c007c, 0x4880003034da0004010084ca10faa06a3a00040800100c007c, 0x800000000000000000000000000000, 0x4040006001f00382f0008bda1ace706a380004000010180000, 0x80000000000000000000000000000000000000000]
private def roomInv1 : Array ℕ := #[0x46cc0266535d287a2f003c9c218b2b1523a8141f6552c981d0e, 0x1153c8004000168824000024238427cc108008022861096000553, 0xd0d1c004d4018be0a0acc411c10405c8657bb095a0cd1c1108f45, 0xc09bad27970a86888cf7944c5f1871461070789109ac7fe3e8f05, 0xd09f1924940950ccb68b8444e3b93bdc17481891c62c7ee109a16, 0x1000000000000000000000000000000, 0x1080402260006001e6f0009bf99a8ef731000002484303980321, 0x100000000000000000000000000000000000000000, 0x1000004000000000040000000000000000000001132, 0xd1c5e924e260dba0b6d884618fa4f1cf67d810a332cd46ce88345, 0x142e520600bd9c8383c0054d1857f2c048028048d6553ca0031d, 0x100488000303cda0004010084ca10faa0438600040800100e007c, 0x4880003034da0004000084ca1093a06a3a00040800100c007c, 0x2000000000000000000000000000000, 0x4040006001f000a484008bca1ace706a380004000010180000, 0x200000000000000000000000000000000000000000, 0xd0d1c024d4418be0a0acc411c10505c8617bb085fdcd1c1109f45, 0x1153c8004020168824000024238427cc1080088228613a8000553, 0xd0d1c004d4418be0a0acc411c10405c8657bb095fdcd1c1108f45, 0x91939412b50a352cba22c4251080f01863882c81e6604fd90894b, 0x91939422b50a352cba22c4251081f01867882c91e6604fd90994b, 0x4000000000000000000000000000000, 0x40500060028400a484068bca1ace706a380004000010180000, 0x237400000000000000000000000000000000000000]
private def roomInv2 : Array ℕ := #[0x1000100000037400069406000000000000000000000000000000, 0x1153c8004020168824000024238427cc108008022861081400553, 0xd0d1c004d4418be0a0acc411c10405c8657bb0a5d7c91c1108f45, 0x91939412b58a352eba22c42510a0f018654cec81e6604fd90894b, 0x91971c22b6097888ba62d42d5c20e262612b8c91a6e04ed9c9937, 0x67a4000000000000000000000000000, 0x100000037400069406000000000000000000000000000000, 0x800000000000000000000000000000000000000000, 0xd197c126b201ac28daaa854dad24892b645838d1e2294ed889bff, 0x2a000000, 0xd1932524b40a52289890c44510817ae461fb9891a0a84fdb08c58, 0x410cb13521037e043695486103398ef471a9f610af44313a00632, 0x4ab077474351cc4c93093d6f1da6f674aa7e04dca063f381e06, 0xd09f2624940948e098b78411c3b97eee17483091c60c7ee308f79, 0x108c802660341a0624641094f9daf27631020400c443099814c8, 0xd09f252494097f2880b7844413b97eec17483891c62c7ee308f79, 0x1000100001037404069406000040000100000000000000001a11, 0xc04a20268240e3687481c53d6e18d20b22eb98617e296752817fd, 0x90dd90d5d10a6604d8aa8d10c02cd2d4059ad6a22940778019113, 0x5300000000000000000, 0x4ab077474351cc4c93093d6f1dbe3674aa7e04dca063f381e06, 0xd09f2624940948e898b7841723b97eee17483091c60c7ee308f79, 0x108c802660341a0624441094f9daf27631020400c443099814c8, 0x91977cffb30a85ecf460092d5d20051f221bceb468614eda8920e]
private def roomInv3 : Array ℕ := #[0x100000400000000004000010000000000000000197c, 0x80000000, 0xc000000434da0004000010038040866b3a01413806b9000000, 0x8000000000000000000, 0x2000000000000000000000000, 0xa040006400c803a6f0009bf9988ef609000145300629180000, 0x4040006001f003a2f0008bda1ace706a380004000010180000, 0x35e200000000002000000000020000080000000000, 0x46cc0266535d287a2f003c9c218b2b1523a8141f6552c98190e, 0x100000000, 0xd0d1c004d4018be0a0acc411c10405c8657bb091a0cd1c1108f45, 0x10000000000000000000, 0x4000000000000000000000000, 0x160c800400348a820000034218407cc1000280028e1196000353, 0x1080402260006001a6f0009bf99a8ef731000002484303980321, 0xd09f2924940287a8808b8444e1b97eec17481891c62c7ee108f79, 0x1000004000000000040000000000000000000001932, 0x200000000, 0x142e520600bd9c8383c0054d1857f2c04802800026553ca0031d, 0x20000000000000000000, 0x8000000000000000000000000, 0xa040006400c803a6f0009871988ef609000145300629180000, 0x4040006001f0002484008bca1ace706a380004000010180000, 0xc000008cc80003c0000f2000000000000000000000200000]
private def roomInv4 : Array ℕ := #[0xd0d1c024d4418be0a0acc411c10505c8617bb085fdcd1c1108f45, 0x400000000, 0xd0d1c004d4418be0a0acc411c10405c8657bb085fdcd1c1108f45, 0x40000000000000000000, 0x10000000000000000000000000, 0xd095222492494468a2d8842d94a0f60377d83885952c1c7288f79, 0x40500060028401a484068bca1ace706a380004000010180000, 0xd09f29249401b328808b8444e1b97eec17483891c62c7ee108f79, 0x100010000003740006940600000000000000000000000000036f, 0x72a800000, 0xd0d1c004d4418be0a0acc411c10405c8657bb085d7c91c1108f45, 0x25380000000000000000, 0x138e0000000000000000000000, 0xd09f2624940948e098b78422fbb97eec17483891c62c7ee308f79, 0x100000037402069406000000000000000000000000000000, 0xd09f292494028d28808b8444e1b97eec17481891c6ac7ee108f79, 0x1460102664027c87a06405c6c218ce3152388541fe452c980e1d, 0x1000000, 0x400000000000, 0x1080506220020400ce94069bfb9a8ef75b3900060c4303880321, 0x41080506220028400ce94069bf99580f7663900060dc303880321, 0xa040006400c883a6f0057d39988ed609008145320629100000, 0x10c010220002e402e0640610338040c75b3900064c4313900321, 0x1000000000000000000000000000000000000000]
private def roomInv5 : Array ℕ := #[4, 0xd04324268423b1c84ceec73cd3817ae442fbb8772da977bb097fd, 0x400c50d1050bede478064d010128d71c60e16625ca896b9101e56, 0x100000000000000000, 0x41080506220028400ce94069bf99584f7663900060dc303880321, 0xa040006400c883a6f0057c39988ed609008145320629100000, 0x10c010220002e402e0240610338040c75b3900064c4313900321, 0x410855db270bcca474eb0d69be997bf33553f625ae4d303981d77, 0x10000040000100000000000000001aa9, 0x2000000, 0x800000000000, 0x4004b43303035e443a7c0808bca0261b0299e610cf80010280513, 0x4142b5716543798c407a4954d084f6f902c9ee04bc7c53cb01d27, 0x40002000f0022ef006200000000000000000000000100000, 0x4c800420358a04cc001084ca5ab2b16a3b040688001a0817e9, 0x2000000000000000000000000000000000000000, 8, 0x10090400066352a0386f0201bd91a8ef60102016538028d188000, 0x14ee52060489468387c0455d1ad7b246233880276e5385a1031d, 0x200000000000000000, 0x4142b5716543798c407a4954d084f67902c9ee04bc7c53cb01d27, 0x40002000f0022ef006220000000000000000000000100000, 0x4c800420358a04cc801084ca5ab2b16a3b040688001a0817e9, 0xc0000085540003c8000f0000000000000000000000000000]
private def roomInv6 : Array ℕ := #[0x146cd0266436a687a46415c9c258b2b0523a8141f6452c981848, 0x4000000, 0x1000000000000, 0x100488000383cda0004018084c810faa07f2200040880100e007c, 0x41463d716740342c403a495c9c2401d3046a4e04fcec52cb81d5b, 0xd1f5ee24d24a03c8a0378474d9a4f1cf67d81085bded051308c2a, 0x10ccd02600369e04ca94161f33c03c465b3b0404c443198014c8, 0x4000000000000000000000000000000000000000, 0x10, 0xd1c5e924e260dba036d886618fa4f1cf67d8102332cd721a88345, 0x414eb5f16540342d403a4955d0ada83024614e2620ec385b11d4b, 0x400000000000000000, 0x41463d716740342c403a495c9c2400d3046a4e04fcec52cb81d5b, 0xd1f5ee24d24a03c8a037847499a4f1cf67d81085bded051308c2a, 0x10ccd02600369e04cb94161f33c03c465b3b0404c443198014c8, 0x800050dd0503bea47802cd000100d11c43386625ce81000101e56, 0xcc0000034da040400000f00007c8000020400080000000d40, 0x8000000, 0x2000000000000, 0x1080506220020400ce94069bf99a8ef7663900060cc303880321, 0x41080506220028400ce94069bf99a8ef7663900060cc303880321, 0xd1ffea24d60a0f409a5884410a3d792207481891eecd678208c2a, 0x4040002001f000c800008bca1ace306a390004000010080000, 0x8000000000000000000000000000000000000000]
private def roomInv7 : Array ℕ := #[0x20, 0xd04324268423b1c84ceec73cd3897ae442fbb8772da94b83097fd, 0xc000000034da0004000010028040826b3a02340806b9010000, 0x800000000000000000, 0x41080506220028400ce94069bf99aaef7663900060cc303880321, 0xd1ffea24d60a0f409a5884418a3d792207481891eecd678208c2a, 0x4040002001f000ca00008bca1ace306a390004000010080000, 0xc1080506220028400ce94069bf99aaef766b900060cc303880321, 0xcc0000034da040400000f00007c80000200000800000001c0, 0x10000000, 0x4000000000000, 0x20000006a380000000000000000, 0x1ace1000000000000000000000, 0x40002000f0022ef0008bc800002000000000000000180000, 0x4040002001f0022ef0008bca1ace306a380004000010180000, 0x10000000000000000000000000000000000000000, 0x40, 0x800002000000000006a9000000, 0xc000000034da0004000010028040826b3a00040806b9000000, 0x1000000000000000000, 0x1a8e1000000000000000000000, 0x40002000f0022ef0009bc800002000000000000000180000, 0x4040002001f0022af0008bca1ace306a380004000010180000, 0x35da00000000000000008000020000080000000000]
private def roomInv (i : ℕ) : ℕ := ((#[roomInv0, roomInv1, roomInv2, roomInv3, roomInv4, roomInv5, roomInv6, roomInv7][i/24]?).getD #[])[i%24]?.getD 0

private def goodRow (i : Fin 192) : Prop :=
  (∀ j : Fin 212, M ((rowEquiv 5 8).symm i) ((colEquiv 5 8 8 9 0).symm j) =
    intBit ((roomCols j.val).testBit i.val)) ∧ xorColumns roomCols (roomInv i.val) 212 = 2^i.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk0 : Segment goodRow 0 32 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk32 : Segment goodRow 32 64 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk64 : Segment goodRow 64 96 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk96 : Segment goodRow 96 128 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk128 : Segment goodRow 128 160 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk160 : Segment goodRow 160 192 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

private lemma all_rows : ∀ i, goodRow i :=
  (((((chunk0.append chunk32).append chunk64).append chunk96).append chunk128).append chunk160).done

private lemma room_rank : Function.Surjective ((M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (M) (rowEquiv 5 8) (colEquiv 5 8 8 9 0) roomCols roomInv
  · exact fun i => (all_rows i).1
  · exact fun i => (all_rows i).2
lemma initial : Room 5 8 8 9 0 := certified_room y z aIn bIn cIn 0 0 room_rank
private def X1 : Fin 4 → Fin 8 → ℤ := mask #[0x71, 0xb, 0x2e, 0xbc]
private def Y1 : Fin 4 → Fin 1 → ℤ := mask #[1, 1, 1, 1]
private def Z1 : Fin 4 → Fin 1 → ℤ := mask #[1, 1, 1, 1]
private def left1M : Matrix (Fin 1 × Fin 2 × Fin 8)
    (ArmCols (Fin 1) (Fin 8) (Fin 8) (Fin 4) (Fin 0)) ℤ :=
  armMatrix outB basisC Y1 X1 0 0

private def left1Cols0 : Array ℕ := #[0x100, 2, 4, 0x800, 0x1010, 0x2020, 0x4040, 0x80, 0x71, 0x7100, 0xb, 0xb00, 0x2e, 0x2e00, 0xbc, 0xbc00]
private def left1Cols (i : ℕ) : ℕ := ((#[left1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def left1Inv0 : Array ℕ := #[0x371, 2, 4, 0x773, 0x5082, 0x1775, 0x4586, 0x80, 1, 0x809, 0x3f54, 8, 0x5092, 0x1755, 0x45c6, 0xf89b]
private def left1Inv (i : ℕ) : ℕ := ((#[left1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left1_rank : Function.Surjective ((left1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left1M) (armRows 1 8) (armCols 1 8 8 4 0) left1Cols left1Inv
  · decide +kernel
  · decide +kernel
private def right1M : Matrix (Fin 1 × Fin 2 × Fin 8)
    (ArmCols (Fin 1) (Fin 8) (Fin 8) (Fin 4) (Fin 0)) ℤ :=
  armMatrix outA basisC Z1 X1 0 0

private def right1Cols0 : Array ℕ := #[0x101, 0x200, 0x404, 0x800, 0x1000, 0x20, 0x4040, 0x80, 0x71, 0x7100, 0xb, 0xb00, 0x2e, 0x2e00, 0xbc, 0xbc00]
private def right1Cols (i : ℕ) : ℕ := ((#[right1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def right1Inv0 : Array ℕ := #[0x80b, 0x6fd4, 0x1c2b, 0x63df, 0x3f54, 0x20, 0x367f, 0x80, 0x80a, 2, 0x1c2f, 8, 0x10, 0x3c25, 0x363f, 0xa012]
private def right1Inv (i : ℕ) : ℕ := ((#[right1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right1_rank : Function.Surjective ((right1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right1M) (armRows 1 8) (armCols 1 8 8 4 0) right1Cols right1Inv
  · decide +kernel
  · decide +kernel
lemma wing1 : Wing 1 8 8 4 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y1 X1 0 0 left1_rank,
    certified_limb outA basisC Z1 X1 0 0 right1_rank⟩

end CriticalTensor.EightBorder.Cells

namespace CriticalTensor.EightBorder

open CriticalTensor.ExtendedBorderSupport CriticalTensor.EightBorder.Cells
open Tiles

private lemma extend (t : ℕ) :
    PencilFor (Fin (5+t*1)) (Fin 8) (Fin 8) (Fin (9+t*4)) (Fin 0) := by
  have raw := to_pencil (append initial (repeat_paired (Fin t) wing1))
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

private lemma to_border {d n : ℕ} (h : PencilFor (Fin d) (Fin 8) (Fin 8) (Fin n) (Fin 0)) :
    CriticalTensor.Border 8 d 2 n 8 := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hh⟩ := h
  refine ⟨c,a,b,ci,ai,bi,?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hs⟩ := hh fun j k i => T i j k
  refine ⟨w,u,v,ui,vi,?_⟩
  intro i j k hleft
  have he : edge j k := by cases j <;> cases k <;> simp_all [edge]
  simpa [outsideOnly,insideOnly,mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hs j k i he

private lemma padded {d m n : ℕ}
    (h : PencilFor (Fin d) (Fin 8) (Fin 8) (Fin m) (Fin 0))
    (le : m ≤ n) : Border 8 d 2 n 8 := by
  apply to_border
  have more := pad_inner (Z:=Fin (n-m)) h
  refine pencil_transport (Equiv.refl _) (Equiv.refl _) ?_ (Equiv.refl _) more
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Match the anchors while extending the starting configuration by arbitrary many coordinates. -/
theorem border (d n : ℕ) (hd : 5 ≤ d) (hn : 8*d ≤ 2*n+23) : Border 8 d 2 n 8 := by
  let t := d-5
  have eq : d=5+t*1 := by dsimp [t]; omega
  rw [eq]
  exact padded (extend t) (by omega)

/-- The expected rank always meets the bound on the incoming points. -/
theorem border_rank (d : ℕ) (hd : 5 ≤ d) :
    Border 8 d 2 (8*d*d ⌈/⌉ (8+d+d-2)) 8 := by
  let n := 8*d*d ⌈/⌉ (8+d+d-2)
  have h : 8*d*d ≤ (8+d+d-2)*n :=
    (ceilDiv_le_iff_le_mul (by omega : 0<8+d+d-2)).mp le_rfl
  apply border d n hd
  by_contra! no
  have mul := Nat.mul_le_mul_left (8+d+d-2) (show 2*n+24 ≤ 8*d by omega)
  rw [show 8+d+d-2=2*d+6 by omega] at h mul
  nlinarith

end CriticalTensor.EightBorder
namespace CriticalTensor.NineBorder.Cells

open CriticalTensor.ExtendedBorderSupport CriticalTensor.ExtendedBorderSupport.Cells
open Pencils Tiles Binary

def outA {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[3, 2, 3, 1, 3, 2, 1, 2, 1]
def outB {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[3, 3, 2, 2, 1, 2, 3, 1, 1]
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

private def y : Fin 9 → Fin 7 → ℤ := mask #[0x26, 0x74, 0x31, 0x1a, 3, 0x38, 0x69, 0x20, 0x36]
private def z : Fin 9 → Fin 7 → ℤ := mask #[0x3d, 0x1d, 0x66, 0xc, 0x59, 0x5d, 0x66, 0x44, 0x7a]
private def aIn : Fin 16 → Fin 7 → ℤ := mask #[0x1a, 0x61, 0x40, 3, 0x26, 0x5a, 0x43, 0x23, 0x6b, 0x76, 0x12, 0x4d, 0xa, 0x7f, 0xc, 0x4b]
private def bIn : Fin 16 → Fin 7 → ℤ := mask #[6, 0x7f, 0x1a, 0xe, 0x38, 0x77, 0x49, 0xe, 0x73, 0x57, 0xf, 0x54, 0x44, 0x29, 0x5c, 0x11]
private def cIn : Fin 16 → Fin 9 → ℤ := mask #[0x66, 0x8b, 0xdf, 0x1b2, 0x19, 0x1b4, 0x59, 0xab, 0x1f8, 0xed, 0x8d, 0x12e, 0xa9, 0x1e5, 0xc7, 0x199]

/-- The core has 288 entries and uses 307 tangent directions. -/
private def M : Matrix (Rows (Fin 7) (Fin 9))
    (Cols (Fin 7) (Fin 9) (Fin 9) (Fin 16) (Fin 0)) ℤ :=
  Pencils.matrix (fun t => Sum.elim (outA t) (y t)) (fun t => Sum.elim (outB t) (z t)) basisC
    aIn bIn cIn 0 0

private def roomCols0 : Array ℕ := #[0x8040201000040201, 0x1008040200008040200000000000000000000, 0x8040000000000000000000000000000000000000000, 0x201000000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000000, 0x201000000000000000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000000000000000, 0x201000000000000000000000000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000000000000000000000000, 0x1000000000000040001000000000000000000000000200000000000000000001, 0x200000000000008000200000000000000000000000040000000000000000000200, 0x8000000000000000000040000, 0x1000000000000000000008000000, 0x200000000000000000001000000000, 0x40000000000000000000200000000000, 0x8000000000000000000040000000000000, 0x1000000000000000000008000000000000000, 0x200000000000000000001000000000000000000, 0x201000000000008040201000000001008040200008040200008040201000040201, 0x402000000000010080402000000002010080400010080400010080402000080402, 0x804000000000020100804000000004020100800020100800020100804000100804, 0x1008000000000040201008000000008040201000040201000040201008000201008, 0x2010000000000080402010000000010080402000080402000080402010000402010, 0x4020000000000100804020000000020100804000100804000100804020000804020]
private def roomCols1 : Array ℕ := #[0x8040000000000201008040000000040201008000201008000201008040001008040, 0x10080000000000402010080000000080402010000402010000402010080002010080, 0x20100000000000804020100000000100804020000804020000804020100004020100, 0x80402000080402, 0x10080400010080400000000000000000000, 0x10080000000000000000000000000000000000000000, 0x402000000000000000000000000000000000000000000000, 0x10080000000000000000000000000000000000000000000000000, 0x402000000000000000000000000000000000000000000000000000000, 0x10080000000000000000000000000000000000000000000000000000000000, 0x402000000000000000000000000000000000000000000000000000000000000000, 0x10080000000000000000000000000000000000000000000000000000000000000000000, 0x80002000080000000080000000000000000000000000000400000000000000000000, 0x10000400010000000010000000000000000000000000000080000000000000000000000, 0x10000000000000000000000000, 0x2000000000000000000000000000, 0x400000000000000000000000000000, 0x80000000000000000000000000000000, 0x10000000000000000000000000000000000, 0x2000000000000000000000000000000000000, 0x400000000000000000000000000000000000000, 0x8040201008040000008040000000000000008040200008040200000000000000000000, 0x10080402010080000010080000000000000010080400010080400000000000000000000, 0x20100804020100000020100000000000000020100800020100800000000000000000000]
private def roomCols2 : Array ℕ := #[0x40201008040200000040200000000000000040201000040201000000000000000000000, 0x80402010080400000080400000000000000080402000080402000000000000000000000, 0x100804020100800000100800000000000000100804000100804000000000000000000000, 0x201008040201000000201000000000000000201008000201008000000000000000000000, 0x402010080402000000402000000000000000402010000402010000000000000000000000, 0x804020100804000000804000000000000000804020000804020000000000000000000000, 0x4020000004020000800, 0x804000000804000100000000000000000000000, 0x20000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000000, 0x4000100000000000000000100000000000000000000800000000000000000004, 0x800020000000000000000020000000000000000000100000000000000000000800, 0x20000000000000000000100000, 0x4000000000000000000020000000, 0x800000000000000000004000000000, 0x100000000000000000000800000000000, 0x20000000000000000000100000000000000, 0x4000000000000000000020000000000000000, 0x800000000000000000004000000000000000000]
private def roomCols3 : Array ℕ := #[0x200008000000000000000008000201000000201000040001008000001008000200, 0x400010000000000000000010000402000000402000080002010000002010000400, 0x800020000000000000000020000804000000804000100004020000004020000800, 0x1000040000000000000000040001008000001008000200008040000008040001000, 0x2000080000000000000000080002010000002010000400010080000010080002000, 0x4000100000000000000000100004020000004020000800020100000020100004000, 0x8000200000000000000000200008040000008040001000040200000040200008000, 0x10000400000000000000000400010080000010080002000080400000080400010000, 0x20000800000000000000000800020100000020100004000100800000100800020000, 0x1008000001000, 0x201000000200000000000000000000000, 0x40000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000000000000000000000, 0x200008000000008000000000000000000000000000000000000000000008, 0x40001000000001000000000000000000000000000000000000000000001000, 0x200000, 0x40000000, 0x8000000000, 0x1000000000000]
private def roomCols4 : Array ℕ := #[0x200000000000000, 0x40000000000000000, 0x8000000000000000000, 0x8000200000000200000000000000000000000000000000000201000000200, 0x10000400000000400000000000000000000000000000000000402000000400, 0x20000800000000800000000000000000000000000000000000804000000800, 0x40001000000001000000000000000000000000000000000001008000001000, 0x80002000000002000000000000000000000000000000000002010000002000, 0x100004000000004000000000000000000000000000000000004020000004000, 0x200008000000008000000000000000000000000000000000008040000008000, 0x400010000000010000000000000000000000000000000000010080000010000, 0x800020000000020000000000000000000000000000000000020100000020000, 0x10000402000000400010, 0x2000080400000080002000000000000000000000, 0x400000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000000000, 0x10000400000000000000000002000000000000000000010, 0x2000080000000000000000000400000000000000000002000, 0x80000000000000000000400000]
private def roomCols5 : Array ℕ := #[0x10000000000000000000080000000, 0x2000000000000000000010000000000, 0x400000000000000000002000000000000, 0x80000000000000000000400000000000000, 0x10000000000000000000080000000000000000, 0x2000000000000000000010000000000000000000, 0x1000040200008040000008000201000040200000040001, 0x2000080400010080000010000402000080400000080002, 0x4000100800020100000020000804000100800000100004, 0x8000201000040200000040001008000201000000200008, 0x10000402000080400000080002010000402000000400010, 0x20000804000100800000100004020000804000000800020, 0x40001008000201000000200008040001008000001000040, 0x80002010000402000000400010080002010000002000080, 0x100004020000804000000800020100004020000004000100, 0x20000804020000804000, 0x4000100804000100800000000000000000000000, 0x100000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000000000]
private def roomCols6 : Array ℕ := #[0x20000800020000000000000000000000000000000004000000000000000000000, 0x4000100004000000000000000000000000000000000800000000000000000000000, 0x100000000000000000000000000, 0x20000000000000000000000000000, 0x4000000000000000000000000000000, 0x800000000000000000000000000000000, 0x100000000000000000000000000000000000, 0x20000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000, 0x200008000200000000000000000200008040200008040000000000000000000000, 0x400010000400000000000000000400010080400010080000000000000000000000, 0x800020000800000000000000000800020100800020100000000000000000000000, 0x1000040001000000000000000001000040201000040200000000000000000000000, 0x2000080002000000000000000002000080402000080400000000000000000000000, 0x4000100004000000000000000004000100804000100800000000000000000000000, 0x8000200008000000000000000008000201008000201000000000000000000000000, 0x10000400010000000000000000010000402010000402000000000000000000000000, 0x20000800020000000000000000020000804020000804000000000000000000000000, 0x40200000040200008040, 0x8040000008040001008000000000000000000000, 0x201000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000, 0x201000000000000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000000000000]
private def roomCols7 : Array ℕ := #[0x201000000000000000000000000000000000000000000000000000000000000, 0x8040000000000000000000000000000000000000000000000000000000000000000, 0x201000000000000000000000000000000000000000000000000000000000000000000000, 0x1000040000000040000000000001000000000000000000000000000000000000000040, 0x200008000000008000000000000200000000000000000000000000000000000000008000, 0x1000000, 0x200000000, 0x40000000000, 0x8000000000000, 0x1000000000000000, 0x200000000000000000, 0x40000000000000000000, 0x8040201000000201000000000008040000000000000000000001008000001008000201, 0x10080402000000402000000000010080000000000000000000002010000002010000402, 0x20100804000000804000000000020100000000000000000000004020000004020000804, 0x40201008000001008000000000040200000000000000000000008040000008040001008, 0x80402010000002010000000000080400000000000000000000010080000010080002010, 0x100804020000004020000000000100800000000000000000000020100000020100004020, 0x201008040000008040000000000201000000000000000000000040200000040200008040, 0x402010080000010080000000000402000000000000000000000080400000080400010080, 0x804020100000020100000000000804000000000000000000000100800000100800020100, 0x80000000080000000080, 0x10000000010000000010000000000000000000000, 0x2000000000000000000000000000000000000000000]
private def roomCols8 : Array ℕ := #[0x80000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000010000000000000000000000, 0x10000000000000000000000000000000000000000002000000000000000000000000, 0x400000000000000000000000000, 0x80000000000000000000000000000, 0x10000000000000000000000000000000, 0x2000000000000000000000000000000000, 0x400000000000000000000000000000000000, 0x80000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000, 0x1000000000000000000000000200000000200000000200000000000000000000, 0x2000000000000000000000000400000000400000000400000000000000000000, 0x4000000000000000000000000800000000800000000800000000000000000000, 0x8000000000000000000000001000000001000000001000000000000000000000, 0x10000000000000000000000002000000002000000002000000000000000000000, 0x20000000000000000000000004000000004000000004000000000000000000000, 0x40000000000000000000000008000000008000000008000000000000000000000, 0x80000000000000000000000010000000010000000010000000000000000000000, 0x100000000000000000000000020000000020000000020000000000000000000000]
private def roomCols9 : Array ℕ := #[0x100804020000800000100, 0x20100804000100000020000000000000000000000, 0x4000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000000, 0x100004000000004000100000000000000000000000000000000000000000000100, 0x20000800000000800020000000000000000000000000000000000000000000020000, 0x4000000, 0x800000000, 0x100000000000, 0x20000000000000, 0x4000000000000000, 0x800000000000000000, 0x100000000000000000000, 0x1000040000000040001000000000000000000000000001008040200008000001, 0x2000080000000080002000000000000000000000000002010080400010000002, 0x4000100000000100004000000000000000000000000004020100800020000004, 0x8000200000000200008000000000000000000000000008040201000040000008, 0x10000400000000400010000000000000000000000000010080402000080000010, 0x20000800000000800020000000000000000000000000020100804000100000020]
private def roomCols10 : Array ℕ := #[0x40001000000001000040000000000000000000000000040201008000200000040, 0x80002000000002000080000000000000000000000000080402010000400000080, 0x100004000000004000100000000000000000000000000100804020000800000100, 0x66330000000, 0xcc66000000000000000000000000000, 0x1980066000000066000000000000000000000000000000000000000000000, 0x33000cc0000000cc00000000000000000000000000000000000000000000000, 0x8b45a2d168b45a2c0000, 0x1168b45a2d168b458000000000000000000000000, 0x22c008b0000000000000000000022c0000000000000000000000000000000000000000, 0x458011600000000000000000000458000000000000000000000000000000000000000000, 0x37dbe006f8000000, 0x6fb7c00df000000000000000000000000000, 0x37c0000000000000000000000000000000000000000000000000000000000000000000, 0x6f8000000000000000000000000000000000000000000000000000000000000000000000, 0x365b2d90000000, 0x6cb65b2000000000000000000000000000, 0x1b2006c80000000000000000000000000000000000000000, 0x36400d90000000000000000000000000000000000000000000, 0xc8643200000000000, 0x190c8640000000000000000000000000000000, 0x19000000000000640019000000000000000000000000000000000000000000000, 0x32000000000000c8003200000000000000000000000000000000000000000000000, 0x1b4da6d001b4da6d00000]
private def roomCols11 : Array ℕ := #[0x369b4da00369b4da0000000000000000000000000, 0x6d00000006d001b40000001b4000000000000000000000000000000000000000000000, 0xda0000000da0036800000036800000000000000000000000000000000000000000000000, 0x5900000b200001640000, 0xb2000016400002c8000000000000000000000000, 0x1640000000000000000000059001640000000000000000000000000000000000000000, 0x2c800000000000000000000b2002c8000000000000000000000000000000000000000000, 0x156ab558000000, 0x2ad56ab000000000000000000000000000, 0xab0000000000000000ab002ac0000000000000000000000000000000000000000, 0x15600000000000000015600558000000000000000000000000000000000000000000, 0x1f8fc7e00000fc7e00000, 0x3f1f8fc00001f8fc0000000000000000000000000, 0x7e001f80000001f80000001f8007e00000000000000000000000000000000000000000, 0xfc003f00000003f00000003f000fc0000000000000000000000000000000000000000000, 0xed003b400ed76bb40000, 0x1da0076801daed768000000000000000000000000, 0x3b400ed003b40000003b400ed000000000000000000000000000000000000000000000, 0x76801da0076800000076801da00000000000000000000000000000000000000000000000, 0x11a8d46a340000, 0x2351a8d468000000000000000000000000, 0x234000000000008d000000000000000000000000000000000000000000000, 0x468000000000011a00000000000000000000000000000000000000000000000, 0x12e004b8012e000000000]
private def roomCols12 : Array ℕ := #[0x25c00970025c00000000000000000000000000000, 0x4b8000000000012e004b80000004b80000000000000000000000000000000000000000, 0x970000000000025c00970000000970000000000000000000000000000000000000000000, 0xa90000000a9000000000, 0x15200000015200000000000000000000000000000, 0xa90000000a9000000000000000000000000000000000000000000000, 0x15200000015200000000000000000000000000000000000000000000000, 0xf2803ca00007940000, 0x1e5007940000f28000000000000000000000000, 0x79401e50079401e50079401e5007940000000000000000000000000000000000000000, 0xf2803ca00f2803ca00f2803ca00f28000000000000000000000000000000000000000000, 0xc70031d8ec7000000000, 0x18e0063b1d8e00000000000000000000000000000, 0xc70031c0000000000000000000000000000000000000000000000000, 0x18e00638000000000000000000000000000000000000000000000000000, 0x6640000006640000, 0xcc8000000cc8000000000000000000000000, 0x6640000000000199000000199006640000000000000000000000000000000000000000, 0xcc8000000000033200000033200cc8000000000000000000000000000000000000000000]
private def roomCols (i : ℕ) : ℕ := ((#[roomCols0, roomCols1, roomCols2, roomCols3, roomCols4, roomCols5, roomCols6, roomCols7, roomCols8, roomCols9, roomCols10, roomCols11, roomCols12][i/24]?).getD #[])[i%24]?.getD 0

private def roomInv0 : Array ℕ := #[0x31abe7689ce6bb6a1dc7a40a5a32b41914898349995198e17e7ad135fa960bb12a1ac053087c2, 0x33b5c9a1545502a639d621fadb819eb565f10a69d4770948d97bd2c63491a7e0e2bde052a330b, 0x100fd020a6571a8c1bd62cf8995f6e396daa134d2994246a6e7b26a7b0046175210f02e226e82, 0x374806cefa2b7f060a411fdbcae9163c1e92c28fce8131d91e4851e6b31735987b18ec762f0c5, 0x106125dc2f25739a10909b5a93f478b16eed0b68b022b4b59c49e6de330369b0b3bc43c000104, 0x4298c5e1ce76d3f61f0fe1b00368f99c18c89be60e163d481b33d1fd0e12935991bf80850e4f7, 0x660623c4fe445e832801a02416a5e2828cd496a26f28442f021e5322b05715dd31e2ca40e909, 0x327795e7660f637631563b0889c402bd20dc8a44d4228514ed3a100c9501d43db1b22e62077e6, 0x2d8000000000000000000000000000000000000000000000000000000, 0x7188469feb41e172d06bbe18b1eb00c458a40034c96b557ab5043c30a90c7d80094ea072137e, 0x530e1f08c2b1d32232c84dbb0bc19fae7826c0e2ce57bd9a2249f592f212b0682814d7d62318c, 0x26be3521c4afbf972d518802c9a12685635a9000b1718935100325d14006a9180181deb701576, 0x8d000000000000000000000, 0x106521dc27a5fb9a10979b5a9a697ca031045948b162b5937e49955f1303689093bc43c40ceb8, 0x4210cf93bd7ef22bbacafbb1db15c735035acbe966253df2e322b74de01323a0d91a041608119, 0x660623c4fe445e832801a02416a5e282924496a26f28442f021e5322b05715dd31e2ca40e909, 0x21ac8da8762627cb80c3b6d01036c40c658dc98b3b30913e487390ab8491acbcd829308f0e352, 0x3562639b0a10b3aa179e8a8119807dac08d1e8e9aa439408596326f63206d62a1330c7c3292fc, 0x144cb21cd9b35f462916293ac8d1ec1545e75a2591f6a0289e5a14697b9116bca3382e4420d25, 0x721098c9502269442d4ef2d9900b21836378980ef572b4e3cd5af7d01e93ca40fa91296587125, 0x565d49465fe447432172421105502217b18d9cc318791e16b324594c9122281d3bb2c3701280, 0x100000000000000000000000, 0x765167752d548c5516085ab919f6a1003df498687af5313a2808151cd10047cdb1836c5105e19, 0x103cfba94c4d212989958ddb807598b0390c83a47eb31ceaf658e26d10958fdc38323553255e7]
private def roomInv1 : Array ℕ := #[0x20000000000000000000000000000000000000000000, 0x30580a870c9f431bb584096b502610152502c2cb4e958c8fb92805a89b844880728e9e790e21f, 0x800000000000000000000000000000000000000000000000000000000, 0x36b667016252a56d30c11febdb0100155103d26cb3972db6d52af4737086cd492905c35428376, 0x73b1ac614a9268840bdf682b5bfe45271a37190b57e721a9fd1b0402bc97f9a0a0167b75017c9, 0x21988289c8b238292d86a9e1882b628c300011a7b894acb88b120296e2805dc9503546210426e, 0x200000000000000000000000, 0x44cf93b4b1100df41f48f73213ff31b018144a6f8ee608f97c31325d6994f4a889892b8102869, 0x4298c5e1ce76d3f61f0fe1b00368f9bc18c89bef3e66bd481b33d1fd0e129359d1bf808d0e4f7, 0x40000000000000000000000000000000000000000000, 0x43dd134fa42eb22e1e98d6d343e8a9b54b931b49acd13914b7207169e71180edd80bac362c54d, 0x1000000000000000000000000000000000000000000000000000000000, 0x404000000000000000000099d040000001020014000000000000c000001200200000002150, 0x512785a8f2007108241a695bc1c3e1a64ca6c126d41911c0124ac7e2f2960b346b1892df0485e, 0x54ccc3fcf7e5977e2dcee0db88822f81303b192b2aa0ac92e21ae32cd390931ca8865b63247fe, 0x400000000000000000000000, 0x663446a90af177cf029fc1e3839fddb00cf0c320cb97858f6c418043c2032f5d023f2f91090a1, 0x155aad5d49b3652db082a9fa99fc103042624b4e2fac8d0b9d6af3a77103af18e20274652bef0, 0x80000000000000000000000000000000000000000000, 0x530c1ec89890516d80c85b3811bd470d497899894fee185b4658a1c7dc1396a9a824f0440121b, 0x2000000000000000000000000000000000000000000000000000000000, 0x1351327527074141045092db49e25819006d0b20bb30117f350ab12ff191d044a2272d4321a0f, 0x449f89c7f55e7c624523ee28b68202005a448ae3ffc2818c003d7422b81cba1901269ad290db, 0x7272f6dd334a28e9009f68d9412309045361892b9bd125a7f21bc6fd93963ba4a90785d425288]
private def roomInv2 : Array ℕ := #[0x48d200000000000000000000, 0x7188469f6b496172941bbe10b1eb00c458a40234c96b1bff050f5c30a80c7d80294ea07000e1, 0x574a62cef4cd97060a48524b42e9d705413880a74ac9b0f97e5844ea91108cb83b18707323fe9, 0x100000000000000000000000000000000000000000000, 0x136587d4c524d8f8049325480003089c1b228b290dd9854dc60be561119483a5aab4b6f90c5dd, 0x4000000000000000000000000000000000000000000000000000000000, 0x31aae7689ce6bb7a1d87a40a5982b4191489826ffe419ce17e7a37bc7a060bb12b91295324d8e, 0x47c533544b932e0e2618c9210ae0e11e37addb0d04b739e9e421c02401071d5dcb32e5132ab27, 0x3b91489fa8bb86c2d919f02d22aae293441182b2b23080bcc42c166e6079d719a23593023bbc, 0x1000000000000000000000000, 0x177da5b5d1116d8d3dd620bb1177ccbc748e1b6bfdf405e23619609c1983af48b128a9c70ce59, 0x3714471363f1276208411f299a608c3c5bb25388e02514f5861823437417f5d96a098654065d6, 0x200000000000000000000000000000000000000000000, 0x7031939b512bca8e31df771b404841847758d06b0ca01199397b410e56035d8c701ed8c4035d9, 0x8000000000000000000000000000000000000000000000000000000000, 0x20000000ef49, 0x804d8080000, 0x5536b449648decd8329f7a1b0b77c7802c3859eb39e110f5de7940995e04ba15b0aab6f2039da, 0x2000000000000000000000000, 0x329ef4c19c4481a10d40ad8b0a0990b025e0d207f41339c38d392741b894b365380a47d007670, 0x32fa1b95150742bb949321095b943a353b4ecb6a2c0105ae152b5439f98065e4b89c43f90eb2f, 0x400000000000000000000000000000000000000000000, 0x738519c8a8b1f1358b1cdfb8121f15a06e91d982e246b59b0e0874c17c95c86daa85324f22752, 0x10000000000000000000000000000000000000000000000000000000000]
private def roomInv3 : Array ℕ := #[0x10000000000100000000003b0000100000106671000000000668980800000038be9000d877, 0x422dff602e76c80824db6d314a7da5984b4612a699de84bb1463e4b48882e51c012741ae05d10, 0x6dcc01d9f75fc181f86bb23c27fac084f59c1671aa499eaa77284f22f12dddc499875072293c, 0x4000000000000000000000000, 0x7655637525d40455120f5ab9906ba501621dc8487bb531d27308669df10046edb1836c51091a5, 0x2728bcba2fbc064b81d492f21a15148c62bed02c9dde081f7050c12e64827a05523bb30723031, 0x4de940000000000000000000000000000000000000000, 0x617b8b2ffe9f321bb19e6030987947b069a413cd9bcc9d4fab62b1cb491242941996de26065fd, 0x1d2d9000000000000000000000000000000000000000000000000000000, 0x10b6540176c6836e34d09e580867101013cd8ae77d023dc2350831d694871308f313b24126757, 0x53d2c10f227b88c4054efaebca97c78826550803f1471d7e4d5b57c5df0258bcb81458f527154, 0x2221967a39bba18823972ce32ab4a285083a08273ca434e17c534010aa82ba6c910034a005ad7, 0x536e46ced2e9b1300848488b08835324585e8188b7812116826854b0b38773e53a93357723cad, 0x106125dc2f25739a10909b5a93f478b16eed0b68b022b4b79049e6de330369b0b3bc43c000104, 0x60403e006078616220000010b692a81006300211250302e00401416c806191d518b452428e88, 0x1a331301311821e26918c7181f6b00d71a8484e8dd738d8570002c3c400a07cd9804510201a5, 0x50000000000000000000000000000000000000000000000000, 0x136844fc8b5b4a721b467dd89323b32c3e928841bc5521ae19e0e0d25313554bd29c2f302940f, 0x2605370014942613041181b3d94b140542ce49ada8c51074e022a3206481df61d99d98150f573, 0x53d2c10f227b88c4054efaebca97c78826550803f1471d7e4d5b57c5df0258bcb817b0f527154, 0x26be3521c4afbf972d518802c9a12685635a9000b1718935100325d14006ba080181deb701576, 0x33ec8154f504f8a02f47a1c80280f6313ccbca22a073294d8e5b61ee71933d61a81574f22a60f, 0x317892b5cd81c39e3980a108c83cd8a9364050e65531115aa13b75af7d1270294ab531d222cb5, 0x2700000000000000000000000000000000000]
private def roomInv4 : Array ℕ := #[0x22dae465b2d1fbf22d06ac239317ea2c01a908ca4e3718577873070c0104cc795296f2a22d03a, 0x429ac061a85155803f0ff730080a033d18d19bc8c2261d677373b330e41377d8803459a126aff, 0x7063f3071fd86f66071e51b988ebd8ac245f60a1cd2690ed9258225a1101e453b300ea1701868, 0x144cb21cd9b35f462916293ac8d1ec1545e75a2591f6a0289e5a14697b9116bca3382e4420525, 0x4000000000, 0x565d49465fe447432172421105502217b18d9cc318791e16b324594c9120281d3bb2c3701280, 0x160fd020a0509c8c1bd62cf8991eaa3d6da5024d299414446e7b76ba1004214c210f9ae5240bd, 0x765167752d548c5516085ab919f6a1003df498687af531322808151cd10047cdb1836c5105e19, 0x4000000000000000000000000000000000000, 0x757171dd25e7ae9e06d9d3c8c29585a8775259a8b1e39560594961e9b3136f09a3abebc204cc0, 0x100000000000000000000000000000000000000000000000000, 0x66ae000000100000000000000000000800000100000020000000000000, 0x36b667016252a56d30c11febdb0100155103d26cb3972db6d52af4737086cd492905c35429376, 0x8000000000, 0x21988289c8b238292d86a9e1882b628c300011a7b894acb88b120296e2801dc9503546210426e, 0x160fd020a0511c8c1bd62cf8991eaa3d6da5034d299415846e7b24beb084214c210f9ae526e26, 0x44cf93b4b1100df41f48f73213ff31b018144a6f8ee608e97c31325d6994f4a889892b8102869, 0x8000000000000000000000000000000000000, 0x6339f4d1ff4753ca399e6981929e81b174b513e648d005900413d33ec8123325482fb4852e552, 0x200000000000000000000000000000000000000000000000000, 0x11f560dd63f0ebc6344712e802d5d4a0599c00c074a1bd05b163806ea795aa6c110b80900df31, 0x404000000000000000000099d040000001020014000000000000c000001200200000000150, 0x10000000000, 0x54ccc3fcf7e5977e2dcee0db88822f81303b192b2aa0ac92e21ae32cd390131ca8865b63247fe]
private def roomInv5 : Array ℕ := #[0x60d8a21d97b5121e1f8fe0320ba1bd1d10e682c614b48925af72f77f0f1642e9119845062e6d4, 0x663446a90af177cf029fc1e3839fddb00cf0c320cb9785af6c418043c2032f5d023f2f91090a1, 0x10000000000000000000000000000000000000, 0x166db5a4c010fc9c39d620bb9237ccbc748e1b6b5ae405ba6d1b3284f9023df0b084a9c70e0c2, 0x400000000000000000000000000000000000000000000000000, 0x730586494b9bd0e82698649ac1c26f846e18c02a29e13473a57bf1425a912638bb3f5fe603c99, 0x1351327527074141045092db49e25819006d0b20bb30117f350ab12ff191d044a2272d4325a0f, 0x20000000000, 0x7272f6dd334a28e9009f68d9412309045361892b9bd125a7f21bc6fd93973ba4a90785d425288, 0x5334234962b1eabe30c841fa09214b2c2c2d48e4b4c7a068212996913e857f88b98d31f4040db, 0x7188469f6b496172941bbe10b1eb00c458a40234c96b1fff050f5c30a80c7d80294ea07000e1, 0x20000000000000000000000000000000000000, 0x6bbb089efa41c1839973790416bce89725408eee890884ef012b1c0c61010d4d88746352ef5a, 0x800000000000000000000000000000000000000000000000000, 0x4713b7e0653ec7022649fb425889e72866ea0985d4a7b5cff43836f15c139079232e316105b81, 0x31aae7689ce6bb7a1d87a40a5982b4191489826ffe419ce17e7a37bc7a060bb12b9129532cd8e, 0x37e90000000, 0x3b91489fa8bb86c2d919f02d22aae293441182b2b23080bcc42c166e6059d719a23593023bbc, 0x76d3763d37e58e820459ccca989717217d4390ab3c609d61c109e75cdf926285311c36e327f4e, 0x177da5b5d1116d8d3dd620bb1177ccbc748e1b6bfdf405623619609c1983af48b128a9c70ce59, 0x40000000000000000000000000000000000000, 0x46dea1a5ab9337f60d0fe4b10328ddbc01fd0aa9c077381beb33e76249052e28c0beb382292c7, 0x1000000000000000000000000000000000000000000000000000, 0x341631a92ea517ea00c67de0994b89ac08f2c9affd4281bc51c3c7b31682b64398116e8706718]
private def roomInv6 : Array ℕ := #[0x2000000001d2, 0x80000000000, 0x5536b449648decd8329f7a1b0b77c7802c3859eb39e110f5de7940995e00ba15b0aab6f2039da, 0x25e755745555e43c34918d3091b65c0d516ed84f88a73cc9e0204540c1171d0d889107172110e, 0x329ef4c19c4481a10d40ad8b0a0990b025e0d207f41338c38d392741b894b365380a47d007670, 0x80000000000000000000000000000000000000, 0x7bbb00000000000000000000000000008000001000000, 0x2000000000000000000000000000000000000000000000000000, 0x11f560dd63f0ebc63450f8f802d5d5a0599c00c074a5bd05b1e3806eb795aa6e110b80900df31, 0x10000000000100000000003b0000100000106671000000000668980800000038be9002d877, 0x100000000000, 0x6dcc01d9f75fc181f86bb23c27fac084f59c1671aa499eaa77284f22f160ec0499875072293c, 0x60dca61d97b5120e1f8fe0320189bd1c10e693e615f48925af7291fa8f9643c91013ac0603ff3, 0x7655637525d40455120f5ab9906ba501621dc8487bb531187c08669df10046edb1836c51091a5, 0x76710000000000000000000000000000000000, 0x562d94209e97d6ba0bdf69681248172c0b81c809d1d420a5467be475f41462d0f3bdaae02d40f, 0x450400000000000000000000000000000000000000000000000, 0x606dc2b5c0c09a9a3dde114a52e1dca8508a486b95b415ddbc9b11900982737369a370d62a896, 0x35540575339367520041136898a94c1c42a342ad13f5050bd528920f95100f2579bab556000bc, 0x15b6c6f37358a70a05c7a9381b82423068b7524b5765b9dd993a64337c0176012822dc760bc9f, 0x638751320df7680e2698c4e10b3ce11c2eb3db0d0e172df89b00c00f0000e360cb3241170612b, 0x41c511747d972a1a3698da6019f4191c17a28a68f0e72c067c007143e1075a50d891371400441, 0x4000000000000000000000000000, 0x6bca07bff159c181f86bb22c3e268044f3bd1e61e9488146072e2322e11fe680198af0722994]
private def roomInv7 : Array ℕ := #[0x74f770452c462d4826d9c549815ffd006c0a88c39fe238f23e28e379f510aea9a12b584200435, 0x800000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000, 0x35540575339367520041136898a94c1c42a342ad13f5050bd528920f95100f2579bab556000b8, 0x15b6c6f37358a70a05c7a9381b82423068b7524b5765b9dd993a64337c0176012822de760bc9f, 0x100000000000000, 0x800000000000000000000, 0x735fe1b5ffd5a3ab39df77eb993589bd3201494c85b4153dd9311309b893e815f12899c22da82, 0x20000000000000000000000000000000000, 0x74f770452c462d4826d9c549815ffd006c0b88c39fe238f23e28e379f510aea9a12b584200435, 0x52f5527d41e22a861459d24bc077e7284449d1eec3d0ad4fe1090658df159ab93334ade70ecc0, 0x66b300ba38c377e2235fd8aada402db406afb22177248dae3c419557a69054eb921c689008006, 0x1449b61cd9b35f562956293acafce81545e74b03f7a6a4289e5a72ecfb01179ca0b3c74402829, 0x660623c4fe445ec32801a02516a5e283124492a25b28442f001e5322b0570fdd30e69a40e909, 0x51a91768921bd30a1ed9c4fab8d72da04b23c0671b272d738928a6b81a81cb657b3d77552557e, 0x76d7723d37e40e920459cccad2bf17287d43808b3d20bca1c109b715bf1263a52097dfe1088f2, 0x8000000000000000000000000000, 0x156a04b4c3a95efe28c108d8890a6c1c16a8ca876c43b58b054963337915f894fab41ad527c02, 0x100dd7988ff4b9740b563abbd35d929445fc5a017c1681f89d1ad7b6d2074cade39a8563009cb, 0x1000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000, 0x1449b61cd9b35f562956293acafce81545e74b03f7a6a4289e5a72ecfb01179ca0b3c74402821, 0x660623c4fe445ec32801a02516a5e283124492a25b28442f001e5322b0570fdd30e6da40e909, 0x200000000000000]
private def roomInv8 : Array ℕ := #[0x1000000000000000000000, 0x524252dc15f19baf10c84db9cb602db4354540e261e7b1f00643f3f9d682f0ac2821ebd40388f, 0x40000000000000000000000000000000000, 0x100dd7988ff4b9740b563abbd35d929445fe5a017c1681f89d1ad7b6d2074cade39a8563009cb, 0x61c514b42b92ae5e0498c8a000158f9d37d7cb2b79070c28c860d40d4916b9b0dab9763203494, 0x674851d5842b69d82dce4b29029ffd102be6ba2b5b17b59ba36126f3098669a759b472812efc9, 0x25e755744555e42c34918d3092e3580d516ed96c08a73cc9e020c55c81171d0d8b22ee17274cc, 0x3214fd094ee503661fc7bb081074fa131cbe8b6c76e29402e93a211496b59400b8324ec2a55e7, 0x13b6c4a95cdca2e03747b3fa4b75c01059eb0b6602b73c61a23be7c1560406bcbb2c5bd20553e, 0x4a0839a0f2f87b62506be13c241e0042259198d6fb23894901365c3e20409d9c286718428fed, 0x10000000000000000000000000000, 0x4220667a3764c9f822895a92cbe3bb3957904a2ed75285727b0127d9ea05742c81ac6aa6043eb, 0x655996edb0a316221b1e7383d3f4df9961861a8c6e2381d2f432360ce71742789b31983120c5b, 0x2000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000, 0x25e755744555e42c34918d3092e3580d516ed96c08a73cc9e020c55c81171d0d8b22ee17274dc, 0x3214fd094ee503661fc7bb081074fa131cbe8b6c76e29402e93a211496b59400b83246c2a55e7, 0x400000000000000, 0x2000000000000000000000, 0x1779a1b5d991e58d39d120bb98eac8bd2b67494bfcb404c2f611131d3983ae68b128a9c3001e5, 0x80000000000000000000000000000000000, 0x655996edb0a316221b1e7383d3f4df9961821a8c6e2381d2f432360ce71742789b31983120c5b, 0x19b1533930a1bd63e119ac089f4728c1c1751667451ad996321206b2413095c19a75ab028772, 0x62f0e694286b3b2e12d0306ac317ba243784e0ea5d4489761418712ced048c56aa34df360e3a8]
private def roomInv9 : Array ℕ := #[0x4fee21daf75dc281d86b762c12bf804562ac0c2edb49deaab5225b3ef160494522b9c05086fe, 0x26030f52270da5ac3c1188c2c003dc870d4658628312b0954041b6f548b0d1e1ca041524a8f94, 0x655b912f92829416391e7fc2c9434d1061ea1aea14b3a4123c7244fd2f16a5988aaa341124817, 0x57cac154ddc636962f4ef69880eab3217a078925d9731982127b213bf1037b1cf99eadf326a67, 0x20000000000000000000000000000, 0x24c2e3dc5f4de5843706acd2d0888804022148e89202296ae333a2422313f325d125338603040, 0x24ba8659fd35be1a1f86b623d27db4044f3bc1a068c49c158872e23e2e01bd240188de0623933, 0x4000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000, 0x4fee21daf75dc281d86b762c12bf804562ac0c2edb49deaab5225b3ef160494522b9c05086de, 0x26030f52270da5ac3c1188c2c003dc870d4658628312b0954041b6f548b0d1e1ca040524a8f94, 0x800000000000000, 0x4000000000000000000000, 0x156fa31cfda45c643b47b6081337501c6118da4c4f63904c5670e0cb5b90c668d317b6572859f, 0x100000000000000000000000000000000000, 0x24ba8659fd35be1a1f86b623d27db4044f33c1a068c49c158872e23e2e01bd240188de0623933, 0x717640b55d542d20304856f80bc29f8c241a40ea625535eafd6883575d01aab828212d7309a6b, 0x20d4e568794814a0125179e902023e9c6066bae2f4862dd5c0d942e3ce07a4fb3a13f0b522e63, 0x4fae61daf75dc281d86b762c0b6fc04562ad0c2ecf49deaab5225bfef1605b4522b9c050869e, 0x26030f52270da5ac3c1188c2d003dc870d4658228312b0954041b6f548b0d1e1ca146424a8f94, 0x219882f3c33019e40f06b3e1f89e0cac3c7b100c17873ceab01381764c8297c90b236d912616b, 0x1655b5a7100947022156258998bcb23519d6cb212ad294facd3ac788fd062d21a2119e6401250, 0x40000000000000000000000000000, 0x24c2e3dc5f4de5843706acd3d0888804022148eee512296ae333a2422313f325d125338603040]
private def roomInv10 : Array ℕ := #[0x32d733fd3d2542862650969a404a78b83bf9d2cb322099afe569d0bad70380d4310c77c12d9f1, 0x8000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000000, 0x4fae61daf75dc281d86b762c0b6fc04562ad0c2ecf49deaab5225bfef1605b4522b9c05086de, 0x26030f52270da5ac3c1188c2d003dc870d4658228312b0954041b6f548b0d1e1ca144424a8f94, 0x1000000000000000, 0x8000000000000000000000, 0x366412dc33b5dd8910c61ae9cabf6cb42c2340e518e7a01fb263f3ed5692b6d16821dbd12e3e8, 0x200000000000000000000000000000000000, 0x32d733fd3d2542862650969a404a78b83be9d2cb322099afe569d0bad70380d4310c77c12d9f1, 0x717640b55d542d20304856f80a5f9b8c241a50ea625535eafd6883575d01aab828212d7309a6b, 0x72fed726f773ced22807b841191dbe204351e82005d20c463a5b42e6f5871b76709745f725356, 0x10b3500176c6837e34d09e580a4a141113cd9bc11b523dc23508575314071228f2985b410be70, 0x53d2c10f227b88c4054efaebda97c78826550803f1471d7e4d5b57c5df0258bcb90458f527154, 0x7031959b512bcaee11df771b4049210c7758d06b0ca00199393b27ce5604a7b0701e1ac403415, 0x536a42ced2e9b1200848488b42ab5325585e90a8b6c1211682683235330772c53b18dc770e58a, 0x80000000000000000000000000000, 0x60403e006078616220000000b692a81006300277540302e00401416c806191d518b452428e88, 0x41e310b44d96a8381498c5a001896b9d0ea79b2c06e71dc77c60d432c916ff5c9ab9463703568, 0x10000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000, 0x10b3500176c6837e34d09e580a4a141113cd9bc11b523dc23508575314071228f2985b410bef0, 0x53d2c10f227b88c4054efaebda97c78826550803f1471d7e4d5b57c5df0258bcb90418f527154, 0x2000000000000000]
private def roomInv11 : Array ℕ := #[0x10000000000000000000000, 0x6426400026444626000e575001df41001966000779001011bb2000148110467d400030052db67, 0x400000000000000000000000000000000000, 0x41e310b44d96a8381498c5a001896b9d0e879b2c06e71dc77c60d432c916ff5c9ab9463703568, 0x429ac061a85155803f0ff7300802033d18d19bc8c2261d677373b330e41377d8803459a126aff, 0x422403fc51232f8e00870983c11584b857e25a08a9c2a4a3d44133cf230328ad90272f832cdcb, 0x171667495a73249832c1046ac98156346ae11bc04c8790a69109772f3e0538d5ebb501f7233d6, 0x1417f25b69e8a6ca23d633cad077269411f8d34ef5f02497a97b97e1de0545e173372ae60da73, 0x66e285a668092c7a158fe0c01b69e33d55ab02c13f90ac19f032859bc91686a910896d20073ab, 0x722d94208893d2aa1bdf7ba8115cef2c2b69516a51d4254bf25b551210146611610faae607b69, 0x100000000000000000000000000000, 0x66e285a668292c7c158ff6401b6b333d55b102c13cd0ac189832859bc916870910895920073ab, 0x17ce8494d3017e821f47acc813c17cb105db9b25d7333d623a1b304739029d8ce904ecd72e167, 0x20000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000, 0x171667495a73249832c1046ac98156346ae11bc04c8790a69109772f3e0538d5ebb501f7232d6, 0x1417f25b69e8a6ca23d633cad077269411f8d34ef5f02497a97b97e1de0545e17337aae60da73, 0x4000000000000000, 0x20000000000000000000000, 0x642244002ec4ce260009575088424511468f5227784011209c207395a010475d40003005214db, 0x800000000000000000000000000000000000, 0x17ce8494d3017e821f47acc813c17cb1059b9b25d7333d623a1b304739029d8ce904ecd72e167, 0x70ed5586ce5e36f60e59cc3882754900380d018c160498739e49a33c7912a3e5318677c321d19, 0x312185b51ab8ff662619381100d7eb3c39faba22802390d071bac28d79920e972b1870652f152]
private def roomInv (i : ℕ) : ℕ := ((#[roomInv0, roomInv1, roomInv2, roomInv3, roomInv4, roomInv5, roomInv6, roomInv7, roomInv8, roomInv9, roomInv10, roomInv11][i/24]?).getD #[])[i%24]?.getD 0

private def goodRow (i : Fin 288) : Prop :=
  (∀ j : Fin 307, M ((rowEquiv 7 9).symm i) ((colEquiv 7 9 9 16 0).symm j) =
    intBit ((roomCols j.val).testBit i.val)) ∧ xorColumns roomCols (roomInv i.val) 307 = 2^i.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk0 : Segment goodRow 0 32 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk32 : Segment goodRow 32 64 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk64 : Segment goodRow 64 96 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk96 : Segment goodRow 96 128 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk128 : Segment goodRow 128 160 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk160 : Segment goodRow 160 192 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk192 : Segment goodRow 192 224 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk224 : Segment goodRow 224 256 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk256 : Segment goodRow 256 288 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

private lemma all_rows : ∀ i, goodRow i :=
  ((((((((chunk0.append chunk32).append chunk64).append chunk96).append chunk128).append chunk160).append chunk192).append chunk224).append chunk256).done

private lemma room_rank : Function.Surjective ((M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (M) (rowEquiv 7 9) (colEquiv 7 9 9 16 0) roomCols roomInv
  · exact fun i => (all_rows i).1
  · exact fun i => (all_rows i).2
lemma initial : Room 7 9 9 16 0 := certified_room y z aIn bIn cIn 0 0 room_rank
private def X1 : Fin 5 → Fin 9 → ℤ := mask #[0x172, 0x142, 0x9f, 0xce, 0xf7]
private def Y1 : Fin 5 → Fin 1 → ℤ := mask #[1, 1, 1, 1, 1]
private def Z1 : Fin 5 → Fin 1 → ℤ := mask #[1, 1, 1, 1, 1]
private def left1M : Matrix (Fin 1 × Fin 2 × Fin 9)
    (ArmCols (Fin 1) (Fin 9) (Fin 9) (Fin 5) (Fin 0)) ℤ :=
  armMatrix outB basisC Y1 X1 0 0

private def left1Cols0 : Array ℕ := #[0x201, 0x402, 0x800, 0x1000, 0x10, 0x4000, 0x8040, 0x80, 0x100, 0x172, 0x2e400, 0x142, 0x28400, 0x9f, 0x13e00, 0xce, 0x19c00, 0xf7, 0x1ee00]
private def left1Cols (i : ℕ) : ℕ := ((#[left1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def left1Inv0 : Array ℕ := #[0x4e078, 0x44968, 0x6e3f8, 0x66a78, 0x10, 0xa10, 0x44068, 0x80, 0x100, 0x4e079, 0x4496a, 4, 8, 0x1420, 0x20, 0x44028, 0xfd3f, 0x1942]
private def left1Inv (i : ℕ) : ℕ := ((#[left1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left1_rank : Function.Surjective ((left1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left1M) (armRows 1 9) (armCols 1 9 9 5 0) left1Cols left1Inv
  · decide +kernel
  · decide +kernel
private def right1M : Matrix (Fin 1 × Fin 2 × Fin 9)
    (ArmCols (Fin 1) (Fin 9) (Fin 9) (Fin 5) (Fin 0)) ℤ :=
  armMatrix outA basisC Z1 X1 0 0

private def right1Cols0 : Array ℕ := #[0x201, 0x400, 0x804, 8, 0x2010, 0x4000, 0x40, 0x10000, 0x100, 0x172, 0x2e400, 0x142, 0x28400, 0x9f, 0x13e00, 0xce, 0x19c00, 0xf7, 0x1ee00]
private def right1Cols (i : ℕ) : ℕ := ((#[right1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def right1Inv0 : Array ℕ := #[0xb470, 0x940, 0x540a6, 8, 0x1430, 0x1e30, 0x40, 0x5c9ae, 0x100, 0xb471, 2, 0x540a2, 0x5a071, 0x1420, 0x20, 0x1e051, 0x80, 0x1f053]
private def right1Inv (i : ℕ) : ℕ := ((#[right1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right1_rank : Function.Surjective ((right1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right1M) (armRows 1 9) (armCols 1 9 9 5 0) right1Cols right1Inv
  · decide +kernel
  · decide +kernel
lemma wing1 : Wing 1 9 9 5 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y1 X1 0 0 left1_rank,
    certified_limb outA basisC Z1 X1 0 0 right1_rank⟩

private def X2 : Fin 9 → Fin 9 → ℤ := mask #[0x118, 0x23, 0x1e3, 0x13a, 0x70, 0xca, 0x164, 0x3d, 0x1db]
private def Y2 : Fin 9 → Fin 2 → ℤ := mask #[3, 1, 3, 2, 2, 3, 3, 2, 2]
private def Z2 : Fin 9 → Fin 2 → ℤ := mask #[1, 2, 2, 3, 1, 3, 3, 1, 3]
private def left2M : Matrix (Fin 2 × Fin 2 × Fin 9)
    (ArmCols (Fin 2) (Fin 9) (Fin 9) (Fin 9) (Fin 0)) ℤ :=
  armMatrix outB basisC Y2 X2 0 0

private def left2Cols0 : Array ℕ := #[0x201, 0x8040000, 0x402, 0x10080000, 0x800, 0x20000000, 0x1000, 0x40000000, 0x10, 0x400000, 0x4000, 0x100000000, 0x8040, 0x201000000, 0x80, 0x2000000, 0x100, 0x4000000, 0x4600118, 0x8c0023000, 0x23, 0x4600, 0x78c01e3, 0xf1803c600]
private def left2Cols1 : Array ℕ := #[0x4e80000, 0x9d0000000, 0x1c00000, 0x380000000, 0x32800ca, 0x650019400, 0x5900164, 0xb2002c800, 0xf40000, 0x1e8000000, 0x76c0000, 0xed8000000]
private def left2Cols (i : ℕ) : ℕ := ((#[left2Cols0, left2Cols1][i/24]?).getD #[])[i%24]?.getD 0

private def left2Inv0 : Array ℕ := #[0x21c7425a7, 0x21c5421a2, 0x14162c405, 0x2bda2d454, 0x100, 0x300405, 0xb4f435f6, 0x4000, 0x10000, 0x21c7425a6, 0x21c5421a6, 0x10, 0x40, 0x3cfc2106, 0x400, 0xb4f425f6, 0xa3a07fb6c, 0x48b535cb8, 0x405008200, 0x4b5a775f6, 0x1b1a5f7f6, 0x2bda5d754, 0x200, 0x60900a0a2]
private def left2Inv1 : Array ℕ := #[0x60d00a2a2, 0x8000, 0x20000, 0x405008202, 0x4b5a775fe, 0x20, 0x80, 0x605008aa2, 0x800, 0x60d0082a2, 0xa0a0008a0, 0x2b2a7f7dc]
private def left2Inv (i : ℕ) : ℕ := ((#[left2Inv0, left2Inv1][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left2_rank : Function.Surjective ((left2M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left2M) (armRows 2 9) (armCols 2 9 9 9 0) left2Cols left2Inv
  · decide +kernel
  · decide +kernel
private def right2M : Matrix (Fin 2 × Fin 2 × Fin 9)
    (ArmCols (Fin 2) (Fin 9) (Fin 9) (Fin 9) (Fin 0)) ℤ :=
  armMatrix outA basisC Z2 X2 0 0

private def right2Cols0 : Array ℕ := #[0x201, 0x8040000, 0x400, 0x10000000, 0x804, 0x20100000, 8, 0x200000, 0x2010, 0x80400000, 0x4000, 0x100000000, 0x40, 0x1000000, 0x10000, 0x400000000, 0x100, 0x4000000, 0x118, 0x23000, 0x8c0000, 0x118000000, 0x78c0000, 0xf18000000]
private def right2Cols1 : Array ℕ := #[0x4e8013a, 0x9d0027400, 0x70, 0xe000, 0x32800ca, 0x650019400, 0x5900164, 0xb2002c800, 0x3d, 0x7a00, 0x76c01db, 0xed803b600]
private def right2Cols (i : ℕ) : ℕ := ((#[right2Cols0, right2Cols1][i/24]?).getD #[])[i%24]?.getD 0

private def right2Inv0 : Array ℕ := #[0x73e8e561b, 0x32b9b469b, 0x63a8e465b, 0x40, 0x50040, 0x4051040, 0x1000, 0xf352e330, 0x10000, 0x73e8e561a, 4, 0x63a8e464b, 0x304051511, 0x50140, 0x400, 0x8050540, 0x4000, 0x304081451, 0x20080a, 0x3c89bb56b, 0x5b623db7a, 0x80, 0x32ea85e51, 0x3c8abbd61]
private def right2Inv1 : Array ℕ := #[0x2000, 0x522000, 0x20000, 0x200808, 8, 0x5b623db5a, 0xc18ab470f, 0x32ea85c51, 0x800, 0xf34ab9752, 0x8000, 0xf340b1752]
private def right2Inv (i : ℕ) : ℕ := ((#[right2Inv0, right2Inv1][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right2_rank : Function.Surjective ((right2M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right2M) (armRows 2 9) (armCols 2 9 9 9 0) right2Cols right2Inv
  · decide +kernel
  · decide +kernel
lemma wing2 : Wing 2 9 9 9 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y2 X2 0 0 left2_rank,
    certified_limb outA basisC Z2 X2 0 0 right2_rank⟩

end CriticalTensor.NineBorder.Cells

namespace CriticalTensor.NineBorder

open CriticalTensor.ExtendedBorderSupport CriticalTensor.NineBorder.Cells
open Tiles

private lemma extend_odd (t : ℕ) :
    PencilFor (Fin (7+t*2)) (Fin 9) (Fin 9) (Fin (16+t*9)) (Fin 0) := by
  have raw := to_pencil (append initial (repeat_paired (Fin t) wing2))
  refine pencil_transport ?_ (Equiv.refl _) ?_ ?_ raw <;> apply Fintype.equivOfCardEq
  all_goals simp [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

private lemma extend_even (t : ℕ) :
    PencilFor (Fin (8+t*2)) (Fin 9) (Fin 9) (Fin (21+t*9)) (Fin 0) := by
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

private lemma to_border {d n : ℕ} (h : PencilFor (Fin d) (Fin 9) (Fin 9) (Fin n) (Fin 0)) :
    CriticalTensor.Border 9 d 2 n 9 := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hh⟩ := h
  refine ⟨c,a,b,ci,ai,bi,?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hs⟩ := hh fun j k i => T i j k
  refine ⟨w,u,v,ui,vi,?_⟩
  intro i j k hleft
  have he : edge j k := by cases j <;> cases k <;> simp_all [edge]
  simpa [outsideOnly,insideOnly,mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hs j k i he

private lemma padded {d m n : ℕ}
    (h : PencilFor (Fin d) (Fin 9) (Fin 9) (Fin m) (Fin 0))
    (le : m ≤ n) : Border 9 d 2 n 9 := by
  apply to_border
  have more := pad_inner (Z:=Fin (n-m)) h
  refine pencil_transport (Equiv.refl _) (Equiv.refl _) ?_ (Equiv.refl _) more
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Match the anchors while extending the starting configuration by arbitrary many coordinates. -/
theorem border (d n : ℕ) (hd : 7 ≤ d) (hn : 9*d ≤ 2*n+31) : Border 9 d 2 n 9 := by
  let t := (d-7)/2
  have cases : d=7+t*2 ∨ d=8+t*2 := by dsimp [t]; omega
  rcases cases with eq|eq
  · rw [eq]; exact padded (extend_odd t) (by omega)
  · rw [eq]; exact padded (extend_even t) (by omega)

/-- The expected rank always meets the bound on the incoming points. -/
theorem border_rank (d : ℕ) (hd : 7 ≤ d) :
    Border 9 d 2 (9*d*d ⌈/⌉ (9+d+d-2)) 9 := by
  let n := 9*d*d ⌈/⌉ (9+d+d-2)
  have h : 9*d*d ≤ (9+d+d-2)*n :=
    (ceilDiv_le_iff_le_mul (by omega : 0<9+d+d-2)).mp le_rfl
  apply border d n hd
  by_contra! no
  have mul := Nat.mul_le_mul_left (9+d+d-2) (show 2*n+32 ≤ 9*d by omega)
  rw [show 9+d+d-2=2*d+7 by omega] at h mul
  nlinarith

end CriticalTensor.NineBorder
namespace CriticalTensor.TenBorder.Cells

open CriticalTensor.ExtendedBorderSupport CriticalTensor.ExtendedBorderSupport.Cells
open Pencils Tiles Binary

def outA {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[1, 1, 2, 3, 2, 1, 3, 2, 3, 3]
def outB {x : ℕ} : Fin x → Fin 2 → ℤ := mask #[1, 2, 2, 3, 3, 3, 1, 1, 2, 1]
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

private def y : Fin 10 → Fin 6 → ℤ := mask #[0x30, 0x21, 0x3d, 0xc, 0x28, 0x2e, 0x2f, 0x1e, 0x3d, 9]
private def z : Fin 10 → Fin 6 → ℤ := mask #[0x1d, 0x11, 0x2a, 0x1f, 0x2e, 0x1b, 0x16, 0x2b, 0x15, 0x1e]
private def aIn : Fin 11 → Fin 6 → ℤ := mask #[0x17, 0x20, 0x1b, 0xc, 0x3f, 0x20, 0x15, 0x20, 0x39, 0x3e, 1]
private def bIn : Fin 11 → Fin 6 → ℤ := mask #[0x2e, 0x13, 9, 0x29, 0x1b, 0x3f, 0x24, 0x36, 0x10, 0x34, 0x34]
private def cIn : Fin 11 → Fin 10 → ℤ := mask #[0x3be, 0xc8, 0x1bd, 0x1ff, 0x21c, 0x39f, 0x352, 0x23a, 0x1c9, 0x119, 0x29b]

/-- The core has 280 entries and uses 304 tangent directions. -/
private def M : Matrix (Rows (Fin 6) (Fin 10))
    (Cols (Fin 6) (Fin 10) (Fin 10) (Fin 11) (Fin 0)) ℤ :=
  Pencils.matrix (fun t => Sum.elim (outA t) (y t)) (fun t => Sum.elim (outB t) (z t)) basisC
    aIn bIn cIn 0 0

private def roomCols0 : Array ℕ := #[0x1004010000100001, 0x100401000010000100000000000000000000, 0x10000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000, 0x100001000000000000000000000000000000000000000000000000000000000001, 0x40000400000000000000000000000000000000000000000000000000000000000400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100001000000000000000000000000000000000000000000001004010000100001, 0x200002000000000000000000000000000000000000000000002008020000200002, 0x400004000000000000000000000000000000000000000000004010040000400004, 0x800008000000000000000000000000000000000000000000008020080000800008, 0x1000010000000000000000000000000000000000000000000010040100001000010, 0x2000020000000000000000000000000000000000000000000020080200002000020, 0x4000040000000000000000000000000000000000000000000040100400004000040, 0x8000080000000000000000000000000000000000000000000080200800008000080]
private def roomCols1 : Array ℕ := #[0x10000100000000000000000000000000000000000000000000100401000010000100, 0x20000200000000000000000000000000000000000000000000200802000020000200, 0x2000000000200800, 0x200000000020080000000000000000000000, 0x8000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000000000, 0x200000000000000000000000020000000000000000000000000000000000000002, 0x80000000000000000000000008000000000000000000000000000000000000000800, 0x200000, 0x80000000, 0x20000000000, 0x8000000000000, 0x2000000000000000, 0x800000000000000000, 0x40000000000000000000000004000000000000000000000000001000000000100400, 0x80000000000000000000000008000000000000000000000000002000000000200800, 0x100000000000000000000000010000000000000000000000000004000000000401000, 0x200000000000000000000000020000000000000000000000000008000000000802000, 0x400000000000000000000000040000000000000000000000000010000000001004000, 0x800000000000000000000000080000000000000000000000000020000000002008000]
private def roomCols2 : Array ℕ := #[0x1000000000000000000000000100000000000000000000000000040000000004010000, 0x2000000000000000000000000200000000000000000000000000080000000008020000, 0x4000000000000000000000000400000000000000000000000000100000000010040000, 0x8000000000000000000000000800000000000000000000000000200000000020080000, 0x1000010000100001000, 0x100001000010000100000000000000000000000, 0x10000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000000, 0x400004000040000400000000040000000000000000000400000000000000000000, 0x100001000010000100000000010000000000000000000100000000000000000000000, 0x40000000000000000000000000, 0x10000000000000000000000000000, 0x4000000000000000000000000000000, 0x1000000000000000000000000000000000, 0x400000000000000000000000000000000000, 0x100000000000000000000000000000000000000, 0x40000400004000040000000004000040000400004000040000000000000000000000, 0x80000800008000080000000008000080000800008000080000000000000000000000, 0x100001000010000100000000010000100001000010000100000000000000000000000, 0x200002000020000200000000020000200002000020000200000000000000000000000]
private def roomCols3 : Array ℕ := #[0x400004000040000400000000040000400004000040000400000000000000000000000, 0x800008000080000800000000080000800008000080000800000000000000000000000, 0x1000010000100001000000000100001000010000100001000000000000000000000000, 0x2000020000200002000000000200002000020000200002000000000000000000000000, 0x4000040000400004000000000400004000040000400004000000000000000000000000, 0x8000080000800008000000000800008000080000800008000000000000000000000000, 0x8020080200802008, 0x802008020080200800000000000000000000, 0x20080000000000000000000000000000000000000000, 0x2008000000000000000000000000000000000000000000000, 0x200800000000000000000000000000000000000000000000000000, 0x20080000000000000000000000000000000000000000000000000000000, 0x2008000000000000000000000000000000000000000000000000000000000000, 0x200800000000000000000000000000000000000000000000000000000000000000000, 0x80000800000000000000000000000000000800000000000000000008, 0x20000200000000000000000000000000000200000000000000000002000, 0x80000000000000000000800000, 0x20000000000000000000200000000, 0x8000000000000000000080000000000, 0x2000000000000000000020000000000000, 0x800000000000000000008000000000000000, 0x200000000000000000002000000000000000000, 0x4010040100000000000000100401004010040100001004010040100401, 0x8020080200000000000000200802008020080200002008020080200802]
private def roomCols4 : Array ℕ := #[0x10040100400000000000000401004010040100400004010040100401004, 0x20080200800000000000000802008020080200800008020080200802008, 0x40100401000000000000001004010040100401000010040100401004010, 0x80200802000000000000002008020080200802000020080200802008020, 0x100401004000000000000004010040100401004000040100401004010040, 0x200802008000000000000008020080200802008000080200802008020080, 0x401004010000000000000010040100401004010000100401004010040100, 0x802008020000000000000020080200802008020000200802008020080200, 0x4000040100400004010, 0x400004010040000401000000000000000000000, 0x40100000000000000000000000000000000000000000, 0x4010000000000000000000000000000000000000000000000, 0x401000000000000000000000000000000000000000000000000000, 0x40100000000000000000000000000000000000000000000000000000000, 0x4010000000000000000000000000000000000000000000000000000000000000, 0x401000000000000000000000000000000000000000000000000000000000000000000, 0x1000000000100000000000000000000000000000000001000000000000000000000, 0x400000000040000000000000000000000000000000000400000000000000000000000, 0x100000000000000000000000000, 0x40000000000000000000000000000, 0x10000000000000000000000000000000, 0x4000000000000000000000000000000000, 0x1000000000000000000000000000000000000, 0x400000000000000000000000000000000000000]
private def roomCols5 : Array ℕ := #[0x40100000004010000000000000000040000401004000040100000000000000000000, 0x80200000008020000000000000000080000802008000080200000000000000000000, 0x100400000010040000000000000000100001004010000100400000000000000000000, 0x200800000020080000000000000000200002008020000200800000000000000000000, 0x401000000040100000000000000000400004010040000401000000000000000000000, 0x802000000080200000000000000000800008020080000802000000000000000000000, 0x1004000000100400000000000000001000010040100001004000000000000000000000, 0x2008000000200800000000000000002000020080200002008000000000000000000000, 0x4010000000401000000000000000004000040100400004010000000000000000000000, 0x8020000000802000000000000000008000080200800008020000000000000000000000, 0x20080000802008020, 0x2008000080200802000000000000000000000, 0x80200000000000000000000000000000000000000000, 0x8020000000000000000000000000000000000000000000000, 0x802000000000000000000000000000000000000000000000000000, 0x80200000000000000000000000000000000000000000000000000000000, 0x8020000000000000000000000000000000000000000000000000000000000000, 0x802000000000000000000000000000000000000000000000000000000000000000000, 0x2000000000200002000020000000000000000000000000000000000000000000020, 0x800000000080000800008000000000000000000000000000000000000000000008000, 0x2000000, 0x800000000, 0x200000000000, 0x80000000000000]
private def roomCols6 : Array ℕ := #[0x20000000000000000, 0x8000000000000000000, 0x40100000004010040100401000000000000000000000000000001004000040100401, 0x80200000008020080200802000000000000000000000000000002008000080200802, 0x100400000010040100401004000000000000000000000000000004010000100401004, 0x200800000020080200802008000000000000000000000000000008020000200802008, 0x401000000040100401004010000000000000000000000000000010040000401004010, 0x802000000080200802008020000000000000000000000000000020080000802008020, 0x1004000000100401004010040000000000000000000000000000040100001004010040, 0x2008000000200802008020080000000000000000000000000000080200002008020080, 0x4010000000401004010040100000000000000000000000000000100400004010040100, 0x8020000000802008020080200000000000000000000000000000200800008020080200, 0x40000401000000040, 0x4000040100000004000000000000000000000, 0x400000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000, 0x4000000000400004000040000400000000000000000004000000000000000000040, 0x1000000000100001000010000100000000000000000001000000000000000000010000, 0x400000000000000000004000000, 0x100000000000000000001000000000]
private def roomCols7 : Array ℕ := #[0x40000000000000000000400000000000, 0x10000000000000000000100000000000000, 0x4000000000000000000040000000000000000, 0x1000000000000000000010000000000000000000, 0x100000000010000100001000010000100001004000000100001000010040000001, 0x200000000020000200002000020000200002008000000200002000020080000002, 0x400000000040000400004000040000400004010000000400004000040100000004, 0x800000000080000800008000080000800008020000000800008000080200000008, 0x1000000000100001000010000100001000010040000001000010000100400000010, 0x2000000000200002000020000200002000020080000002000020000200800000020, 0x4000000000400004000040000400004000040100000004000040000401000000040, 0x8000000000800008000080000800008000080200000008000080000802000000080, 0x10000000001000010000100001000010000100400000010000100001004000000100, 0x20000000002000020000200002000020000200800000020000200002008000000200, 0x20000200002008000080, 0x2000020000200800008000000000000000000000, 0x800000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000, 0x800000000000000000000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000000000000000000, 0x8000000000000000000000000000000000000000000000000000000000000000000, 0x80000800008000080000000000000000000000008000000000000000000000, 0x20000200002000020000000000000000000000002000000000000000000000000]
private def roomCols8 : Array ℕ := #[0x800000000000000000000000000, 0x200000000000000000000000000000, 0x80000000000000000000000000000000, 0x20000000000000000000000000000000000, 0x8000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000, 0x1000010000100001000000040000400004010000100000000000000000000, 0x2000020000200002000000080000800008020000200000000000000000000, 0x4000040000400004000000100001000010040000400000000000000000000, 0x8000080000800008000000200002000020080000800000000000000000000, 0x10000100001000010000000400004000040100001000000000000000000000, 0x20000200002000020000000800008000080200002000000000000000000000, 0x40000400004000040000001000010000100400004000000000000000000000, 0x80000800008000080000002000020000200800008000000000000000000000, 0x100001000010000100000004000040000401000010000000000000000000000, 0x200002000020000200000008000080000802000020000000000000000000000, 0x100001000010040000, 0x10000100001004000000000000000000000000, 0x400000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000000000000000000000, 0x4000000000000000000000000000000000000000000000000000000000000000000000]
private def roomCols9 : Array ℕ := #[0x10000100001000010000000001000000000000000000010000000000000000000100, 0x4000040000400004000000000400000000000000000004000000000000000000040000, 0x1000000000000000000010000000, 0x400000000000000000004000000000, 0x100000000000000000001000000000000, 0x40000000000000000000400000000000000, 0x10000000000000000000100000000000000000, 0x4000000000000000000040000000000000000000, 0x40000400004000040000000004000000100001000010040000001000010000100400, 0x80000800008000080000000008000000200002000020080000002000020000200800, 0x100001000010000100000000010000000400004000040100000004000040000401000, 0x200002000020000200000000020000000800008000080200000008000080000802000, 0x400004000040000400000000040000001000010000100400000010000100001004000, 0x800008000080000800000000080000002000020000200800000020000200002008000, 0x1000010000100001000000000100000004000040000401000000040000400004010000, 0x2000020000200002000000000200000008000080000802000000080000800008020000, 0x4000040000400004000000000400000010000100001004000000100001000010040000, 0x8000080000800008000000000800000020000200002008000000200002000020080000, 0x200802008000000200, 0x20080200800000020000000000000000000000, 0x2000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000, 0x2000000000000000000000000000000000000000000000000000000000]
private def roomCols10 : Array ℕ := #[0x200000000000000000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000000000000000000000, 0x2000000000000002000000000000000000020000000000000000000200, 0x800000000000000800000000000000000008000000000000000000080000, 0x2000000000000000000020000000, 0x800000000000000000008000000000, 0x200000000000000000002000000000000, 0x80000000000000000000800000000000000, 0x20000000000000000000200000000000000000, 0x8000000000000000000080000000000000000000, 0x10000000000000010000100401004000000100001004010040000001, 0x20000000000000020000200802008000000200002008020080000002, 0x40000000000000040000401004010000000400004010040100000004, 0x80000000000000080000802008020000000800008020080200000008, 0x100000000000000100001004010040000001000010040100400000010, 0x200000000000000200002008020080000002000020080200800000020, 0x400000000000000400004010040100000004000040100401000000040, 0x800000000000000800008020080200000008000080200802000000080, 0x1000000000000001000010040100400000010000100401004000000100, 0x2000000000000002000020080200800000020000200802008000000200, 0xef800efbbeef80000000, 0xef800efbbeef8000000000000000000000000000, 0x3be00000003be003be003be0000000000000000000000000000000000000000, 0xef80000000ef800ef800ef8000000000000000000000000000000000000000000]
private def roomCols11 : Array ℕ := #[0xc800000320c800000, 0xc800000320c80000000000000000000000000, 0xc800000000000000000000000000000000000000000000000000000000000000000, 0x3200000000000000000000000000000000000000000000000000000000000000000000, 0x6f400001bd00000, 0x6f400001bd0000000000000000000000000, 0x1bd001bd00000001bd001bd0000000000000000000000000000000000000000, 0x6f4006f400000006f4006f4000000000000000000000000000000000000000000, 0x7fc007fc00001ff00000, 0x7fc007fc00001ff0000000000000000000000000, 0x1ff001ff00000000000000000000000000000000000000000000000000, 0x7fc007fc0000000000000000000000000000000000000000000000000000, 0x21c870008721c00000, 0x21c870008721c0000000000000000000000000, 0x21c0021c0021c0021c0021c0021c0000000000000000000000000000000000000000, 0x8700087000870008700087000870000000000000000000000000000000000000000000, 0xe7f9fe7f9fe7f9f00000, 0xe7f9fe7f9fe7f9f0000000000000000000000000, 0x39f00000000000000000000000000000000000000000000000000000000000000000, 0xe7c0000000000000000000000000000000000000000000000000000000000000000000, 0xd4800003520000000000, 0xd480000352000000000000000000000000000000, 0x352000000035200000003520000000000000000000000000000000000000000, 0xd480000000d480000000d48000000000000000000000000000000000000000000]
private def roomCols12 : Array ℕ := #[0x8ea3a0023a8e80000000, 0x8ea3a0023a8e8000000000000000000000000000, 0x23a00000000000000000000000000000000000000000000000000000000000000000, 0x8e80000000000000000000000000000000000000000000000000000000000000000000, 0x1c9000000000000000, 0x1c900000000000000000000000000000000000, 0x1c9001c9001c90000000000001c90000000000000000000000000000000000000000, 0x7240072400724000000000000724000000000000000000000000000000000000000000, 0x46519001190000000000, 0x4651900119000000000000000000000000000000, 0x11900119001190011900119000000000000000000000000000000000000000000000, 0x4640046400464004640046400000000000000000000000000000000000000000000000, 0xa6e9b0029b0000000000, 0xa6e9b0029b000000000000000000000000000000, 0x29b0000000000000000000000000000000000000000, 0xa6c000000000000000000000000000000000000000000]
private def roomCols (i : ℕ) : ℕ := ((#[roomCols0, roomCols1, roomCols2, roomCols3, roomCols4, roomCols5, roomCols6, roomCols7, roomCols8, roomCols9, roomCols10, roomCols11, roomCols12][i/24]?).getD #[])[i%24]?.getD 0

private def roomInv0 : Array ℕ := #[0x1c0, 0xae33e6c780741c19061f2a6350185330191c2a6aed11e354058861147db65e22721528c49841, 0x8e02aa636302a40f7e8687799f1053ebc9da600639f14c7cad086dc6ce909d5242d09fe0b839, 0x8000000000000000000200000080000000e0680800000000000000000, 0x270c07d07334f8632412b6c40e4224ab815bf84299b42a7fa3c42c0a22819fc000b754a4086e, 0xa5f3193f78400e3a129403c4d442508a801720682bbbe160c94cca06b6a10c22303320f29f4d, 0x23e1d13a7f30f454403f1ca70cc06b98ba8f0030500b837c6509cb8a6b304c8414e9c7c432fb, 0x80303084f470e05ca6141a9b890e57ca4890fa4e9a06a35c6c85a9650a341d12542d7c323847, 0x83f1f80f2f70fe2832a207e3ccdd2aa0a380003a50098317c749444682a3ecc660e3eb063218, 0xa1f1580b6f30f65252a230001cc27410a14290325009c32dc709c446b7a3ecca609093443244, 0xa5cd567bab36a67d4e28202919886031e0d1621653bb424fbf4ccf52e715c60210d097501ff0, 0xa10000000, 0x80ccc44bcc061c3cc23baddf00ca74fbba43024686e8206f534ceade00077ab202b49024b7a1, 0xaa0208072456fe6d8a8000f2881e02821a4b045cd9f2004fa24dc87e2b32c0a22003e3b69422, 0xa6cd567bab36e67d4e39a6de19886031f0d1621653bb421a3a4ce49e2605c60250d09750b74f, 0xa5f3193f78400e3a129403c4d442508a80172068255be160c94cca06b6a10c22303320f29f4d, 0xe1611e3970be1650770a049ecc1518334990385009cb2c710d6f4f0ab68c8476dabfce9766, 0x80303084f472e05ca6941a9b89121f424890fa4e9a06a35c6c85a96502341d12542d7cb23847, 0x10d95c017140041bc14174097054109ca926830ace74066cbc4048014808b24403353d00880, 0x28f360080b26424c522a260596c32832320a946689fbc34fd340a489fc912c6802a158f003fb, 0x400, 0x1000000000, 0x4030404033010669c38b7f7010003dba158f0586938046fec0088f10007d1b000a628200048, 0xaa0208072456fe6d8a8800f28a1e02829a4b047cd9f2084fa24dce056b32c0a22003e3b69422]
private def roomInv1 : Array ℕ := #[0xa6cd567bab36a67d4e29a6de19886031f0d1625653bb4224a44ce49e2705c60210d09750b74f, 0x100000000000000000000000000000000000, 0x2300b02446404a42100816a3820c7e8089412008000248501404a4c56586c0006233780aa59d, 0x82c152abd8005c0af62d3c1a17d60c52618a9a14ca0f684f358cc39404a456b212cdd374bf9e, 0x82fc6dcf3864fe698eb631671bd86bb96912680afceec3710ccd40c6862367e220d0b8d63a98, 0x890238036416b43d128816050a015c0293480454d9f20062144960cf6b32c0a26231cbb431bf, 0x800, 0x2000000000, 0x85c2559fdb320e2c6a13a7ed17ca474190d26a4ca3376c66cd8944a9c487531240c1ebd4bf69, 0xae3e0477e450ae3ae609102d8d4068035bd0f658da42816a7808c918ab3185027003e3aa9857, 0xa2f05a0b6b30f41eaea8b6019ed60a90314a90108eefc301c709cd49e70683a242aa814cbb3a, 0x200000000000000000000000000000000000, 0xa4dd445ba834e43d4e2b20df099159b1eb5ad21653bb42620948e79e3726696252d09390ae31, 0x82c152abd8025c0af62d3c1a17c86b52618a9a14ca0f684f358cc39404a456b212cdd3f4bf9e, 0x2cf3c33c3c56b226343c3bf30e9e5218319bf43c124ea1292b452ac9fb94e3e052677506ae88, 0x890238036416b43e168816050a015c0293480454d9f20062144960cf6b32c0a26231c9b431bf, 0x1000, 0x4000000000, 0x400000000000000000000000000000000000000056840100000000000, 0x20000000000000002e40000000000000000000, 0x400000007f2804000000000000000000000000, 0x400000000000000000000000000000000000, 0xe1611e3f70be16503f0a048edf3518329dc0385009cb2c710d69df4eb68c8456dabfc69766, 0x2f1622f2f70bc56503926819edd2a902841905a5009cb135909663dce904ba046e0af4687d9]
private def roomInv2 : Array ℕ := #[0x850000000000000000000000000000000000000004000000000000, 0x82f1682f2f70bc5652a226f79edd2a902841903a5009cb6c710d6613b7252cca22a2bb4697d9, 0x2000, 0x8000000000, 0x84cfc04fcf360c5a5e031a2800ca77205b1bf21eefd02400bf4d622f0002b8220212b804b7e9, 0xaa0208072056fe6d8a8000f2881e22821a43045cd9f2084fa24dcc0a2bb2c0a20003e3be9422, 0x85fc5ddb18040c7d8aaa00c590942e3bb0116852175be94656c9e143c4871c62421dd5e8b354, 0x800000000000000000000000000000000000, 0x87ddf47fee74ae7f5e23367c8b9d27316217e21e53b90a321d4c435b52a0a96230e3ebda0bac, 0x20000000000000008260800000000000000000000000000000000000000000000, 0xa3c0f08f8b52145f7e2b06b986d05b123213fa7c64e9203398896e5e218082a24264b93612bc, 0x28f360080b264237202a260596c32812320a946689f9c34fd340a489dc912c6002a15af003fb, 0x35c1, 0x1a14000000, 0x84cfc04fcf360c5a5e031a2801ca77201b1bf21eefd02400bf4c622f0000a3421212b804b7e9, 0x43c0c70c40650576c8910df075e4a81c193f22403b08925da450d41400345a0700000140c75, 0x4000000000000000000000000000000000061404000000000000400000000000, 0xbee400000000000000000000000000000000, 0x87ddf47fe874ae7f5e2b367c8b8e07316348021e53b90a321d4c45cb12a0a96210e3eb920bac, 0x302000000000000000d6700015bf0000000000000000cccc0000000000000800000, 0x83f1f80f2f70fe2832a226a38cdd2ab0a380003a50098317c709444692a3ecc260e3eb063218, 0x82f1682f2f70bc0d32a226f71edd2a902841903a500bcb6c710d6613b7252cc222a2bb4697d9, 0x8000, 0x20000000000]
private def roomInv3 : Array ℕ := #[0x81c1519bd8021e4af62b101a17ca449a718a9a14ca0f68092188cc58c48291924067c3f4bf21, 0xae3e0477e050ae3ae601102d8d4048035bd8f658da42896a7808eda06b3185025003e3a29857, 0xa6cd567bab36e67d4e29a6de19886031f0d1625653bb425d214ce49e2705c60250d09750b74f, 0x2000000000000000000000000000000000000, 0x23e1d13a7f30f454403f1ca71cc06b98b05f5030500b837c6509cb8a6b304c8414e9c78432fb, 0x80303084f470e05ca6141a9b891816824890fa4e9a06a35c6c85a9650a341d12542d7cb23847, 0x8e3ea673a010a638f603800a1f4b4803c91a6670da40c17c78084017de94ea6650309fe0b4b4, 0x890238036416b651fa8816050a015c2293480454d9f00062144960cf6b32c0aa6231cbb431bf, 0x26fe65c81c360404043f0ab29186693be3596852251dc355f4c0cbfb2d11a74004d35b608e28, 0x44040080170000000008000000003000000000000000080000020000000190000005c, 0x50e91d417341210a82c0a32160033ba2a91681a25df4c099ec5ae77c485250052757bf408c8, 0x8bec7cc587628061434237941cd703be19db85e251e8b28ae800e7dd834c82020e0272282bd, 0x24ca5d43374d06134181900de491daa1397286a99b76a3126848fc99724f0a0608428f68150, 0x2ac52efc8b441a20b8932f63d30c42a143972a2a52f9600f8d89a91dbeb62600b24afaee2395, 0x23e1d13a7f30f454403f1ca70cc06b98ba94c030500b837c6509cb8a6b304c8414e9c7c432fb, 0x5e0000000000000000000000000000000000000000000000, 0xae0faef304324c4fba8a0ca9554639a158899836eea0625827886a0f6db7840672b7ccd09410, 0xa1f1580b6f30f656c2a230001cc27410a14290325009c32dc709c446b7a3ecca609093443244, 0xbdc1d61d20410576c8415214750c309c22cc14203b14837bc156ff854062de7023a149c9380, 0xa6cd667feb76e43c3e2b36de19886031f9d2621e53bb4009ab48649e2705c602525df752b713, 0x2f40000000000000, 0xa2bccfcb7c20d66b9ebc238bc9d372b9fbd6bc22fcec83670ccdc8c97386088200e3c494169f, 0x24ca5d43374d06134181900de491daa1397286a99b76a3286848fc99724f0a0608428f68150, 0x8d05dd637706fe5cd2ae1c78dd843d1970d72024af25480f4f05cd055d148442a064526c9c06]
private def roomInv4 : Array ℕ := #[0x2f3c34d488461a5434d1065017413401c838db4803b0895ce6c5a94f2585826152302856b351, 0x2f3c34d484461a5434110650074be801c890f84803b0895ce6e5a96f2185826252302816b351, 0x10d95c017140041bc1415b497054109ca926830ace74066cbc4048014808b24403353d00880, 0xa23f45d4b3d2b2642ea23f4dcc88dd98a0c6464c104e294007402faaa3b5dcc826258086b16a, 0xa5cd567bab36a27d4e29202919c86031f0d1621653bb424fbf4ccf52e705c60210d097501ed3, 0xa6cd667bab36ec3d4e2b36de19886031f9d1621653bb4009ab48e49e2705c602522fd750b74f, 0x4000000000000000, 0xaa0208072456fe6d8a8800f28a1e02829a4b047cd9f2084fa24dcf056b32c0a22003e3b69422, 0x40000000000000000000000000000, 0x8d05dd637706fe5cd2ae1c78d5843d1970d72024878d680f4f0dcd055d148442a064524c9c06, 0x2300b02446404a42100816a3820c7e8089012008000248501404a4c56586c0006233780aa59d, 0x1000000000000000000000000000000000000000000000000, 0x82fc6dcf3864fe698eb635671bd86bb96912680afceec3710ccd40c6862367e220d0b8d63a98, 0x890238036416b42d128816050a015c0293480454d9f20062144960cf6b32c0a26231cbb431bf, 0xa5cd567bab36a67d4e29202919c86031f0d1621653bb424fbf4ccf52e705c60210d0975012f4, 0x83f1b80b6f30fe2812a01632cc5d2aa08386403250088306314944469383ecc260b50b043244, 0x8000000000000000, 0xae3e0477e450ae3ae609102d8d4068035bd0f658da42816a7808cb18ab3185027003e3aa9857, 0x80000000000000000000000000000, 0xac070f673346bc2d7ea62c4b870f1d09cb18f00c85060846ad49edc6e991eb22c233e4061524, 0xa4dd445ba834e43d4e2b20df099159b1ebdad21653bb42620948e79e3726696252d09390ae31, 0x2000000000000000000000000000000000000000000000000, 0x2cf3c33c3c56b226343c33f30e9e5218319bf43c124ea1292b452ac9fb94e3e052677506ae88, 0x890238036416b41e168816050a015c0293480454d9f20062144960cf6b32c0a26231c9b431bf]
private def roomInv5 : Array ℕ := #[0x830333b3b402a2794a163c6c88536e0a03480a4476a6811a4b8c07a9ca1461421403ccb085a0, 0x2000000000000000000000000000000000000000000000043dc000000, 0x10000000000000000, 0x20000000000000042e40000000000000000000, 0x100000000000000000000000000000, 0x40cc00000008000000000000000000000000, 0xe1611e3f70be16503f0a048edf3518339dc0385009cb2c710d69df4eb68c8456dabfc69766, 0x4000000000000000000000000000000000000000000000000, 0x10850000000000000000000000000000000000000004000000000000, 0x82f1682f2f70bc1652a226f79edd2a902841903a5009cb6c710d6613b7252cca22a2bb4697d9, 0x400000000000000000010000000000000000000000000000000000000002098, 0x83f1b80f2f70fe2962a01632cc5d2aa08385403a500881063149c44693a3ecc2603867063218, 0x20000000000000000, 0xaa0208072056fe6d8a8000f2881e22821a43045cd9f2084fa24dc40a2bb2c0a20003e3be9422, 0x200000000000000000000000000000, 0x9f416584b06b2176c122f8f534d4d834b0fd0644c31c926640527c05d30e700f200c4f48a69, 0x87ddf47fee74ae7f5e23367c8b9d27316017e21e53b90a321d4c435b52a0a96230e3ebda0bac, 0x8000000000000000000000000000000000000000000000000, 0xa3c0f08f8b52145f7e2b26b986d05b123213fa7c64e9203398896e5e218082a24264b93612bc, 0x28f360080b264235dc2a260596c32832320a946689f9c34fd340a489dc912c6002a15af003fb, 0x30000003020000000016f7001d670000c000000000000000000300000000000000008035c1, 0x44040080170000000000000000003000800000000000080000000000000722802005c, 0x40000000000000000, 0x43c0c70c40650576c8910df075e4a81c193f22403b08925da45028d800345a0700000140c75]
private def roomInv6 : Array ℕ := #[0x400000000000000000000000000000, 0x8f3637c3f304141aaa272ca70f4e122bc3800a42b36e816f44cd631b0a172a228279da3cbcd8, 0x87ddf47fe874ae7f5e2b367c8b8e073162d3f21e53b90a321d4c45cb12a0a96210e3eb920bac, 0x10000000000000000000000000000000000000000000000000, 0x83f1f80f2f70fe2832a230548cdd2ab0a380003a50098317c709444692a3ecc260e3eb063218, 0x82f1682f2f70bc6b52a226f71edd2ab02841903a500bcb6c710d6613b7252cc222a2bb4697d9, 0x26fe65c81c360404043f0ab291c6693bf3596852251dc355f4c0cbfb2d11a74004d35b60a2ef, 0xa6cd667bab36e43d4e2b36de19886031f9d1621653bb4209ab48e49e2705c60252d34b50b74f, 0x2af60000000000000, 0xae3e0477e050ae3ae601102d8d4048035bd8f658da42896a7808cda06b3185025003e3a29857, 0x3ba200000000000000000000000000, 0x233eaa08402ea46788930dfdaca2f32b3572a6676a7c9600bc8ae1e5703ae60221d887020de, 0x23e1d13a7f30f454403f1ca71cc06b98b85f5030500b837c6509cb8a6b304c8414e9c78432fb, 0xb5e8000000000000000000000000000000000000000000000, 0x8e3ea673a010a638f603000a1f4b4803c91a6670da40c17c78084017de94ea6650309fe0b4b4, 0x890238036416b451fa8816050a015c2293480454d9f00062144960cf6b32c0aa6231cbb431bf, 4, 0x83f1b80b6f30fe2812a21632ccdd2aa0a3864032500883063149444693a3ecc260450f063244, 0x50e91d417341210a8280a32170033ba2a91680a25df4c099ec4ae77c487d5e042757bf408c8, 0x43c0c70c00650576c8110df055e6a81419bf20403b08125da450b1b000345a0500000140c75, 0x81c151abd8025e1e6a2b101a13ca449b718a9a14ca0f682c978cc894048459c21067c3e4bf21, 0x9f416584b06b2176c122f8f5b4d4d814b0fd064feb9e926640527c05d30e700f200c4d48a69, 0x4000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000000]
private def roomInv7 : Array ℕ := #[0x213c9d40b336ea36f09d3f28dd0830bb5b0192769807e34294442e98b7a3e54062b400e02824, 0x100000000000000000000000000000000000000000000000000000000000, 0x26fe65c81c360004043f0ab291c6693be3596852251dc355f4c08bfb2d01a74004d35b608844, 0x10000000, 0x40000000000000, 0x43c0c70c00650576c8110df055e6a81419bf20403b08125da450b1a000345a0500000140c75, 0x81c151abd8025e1e6a2b101a13ca449b718a9a14ca0f682c938cc894048459c21067c3e4bf21, 0x9f416584b06b2176c122f8f5b4d4d814b0fd064fea9e926640527c05d30e700f200c4d48a69, 0x8b0011911f02407f2ac52c8b900f58a811d84866000200129e80270e5c156787563a04408a06, 0x2dcd56fbab36a602642820d199886011e0d16a1253b9424fbfcccf52e715c9c214d087503488, 0x40000000000000000000000000000000000000000000000000000, 0xece6ee8af04a84f66bd2aa61eda273033996a50bf1b681302c58727ce9372e050640fc00f98, 8, 0x2dc25eccef44ea3114bf3c519c457990ba9a6a58bd19625234c1a552ee15b2e012c1bfc0aa05, 0xbc0fffcb830ba231491209488da14aa19080a4a9ac6241a6080296f0a164820021174340750, 0x43c0c70c40650576c8110df055e4a81c193f20403b08125da450297c00345a0500000140c75, 0x10000004000000000000400000003f5a04000000000000400000000000, 0x8f3637c3f304141aaa072ca7074e122bc3800a42f02ea16f44cd631b0a172a220279da3cbcd8, 0x8000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000, 0x83f1f80f2f74fe2832a21f01ccdd2ab0a380003a50088317c709444692a3ecc260e3eb063218, 0x200000000000000000000000000000000000000000000000000000000000, 0x2d2278a9ce32105368ba1f93d6d6aa323175a91426ac8b6248d5a40379178aa702e94ffc378b, 0x20000000]
private def roomInv8 : Array ℕ := #[0x80000000000000, 0x43c0c70c40650576c8110df055e4a81c193f20403b08125da450295c00345a0500000140c75, 0x10000004000000000000400000003f5204000000000000400000000000, 0x8f3637c3f304141aaa072ca7074e122bc3800a42f00ea16f44cd631b0a172a220279da3cbcd8, 0xa43c254597445a2b1e542adb974e6ca9db23822e03b2894e78558e417d90e5e7040a2c563957, 0x2f1622f2f70bc5650b926819ec8aa902841905a5009cb135909663dce904ba246e0af4687d9, 0x80000000000000000000000000000000000000000000000000000, 0x84024b3417f0582e523533eec491d29aa155b07a26ac821cd6450c0491b7824074e0d7b6bd09, 0x10, 0x83f1b80f2f70fe2962a21632ccdd2aa0a385403a500883063149444693a3ecc2602dff043218, 0x81c1519bd8020e4af62b101a16ca449a318a9a14ca0f68092189cc58c48712a24067c3f0bf21, 0x43c0c70c00670576c8110df055e6a81419bf20403b08125da450a97c00345a0500000140c75, 0x43d0c70c0061263e08110df875e6aa1c19bf246dd54814d954529d7c10345a0527a160c0c75, 0x2ac52efc8b449a20b8932f63db0c42a143972a2a4b09600f8d81a91dbcb62600b24afaee2395, 0x10000000000000000000000000000000000000000, 0x40000000000000000000000000000000000000000000000, 0x213c9d40b332ea36f09d39ecdd0830bb5b0192769807e34294042e98b7a3e54062b400e02824, 0x400000000000000000000000000000000000000000000000000000000000, 0xa5fd567ba834a67d4e2936de19d50731e011621653bb434fbf4ccc52e715c60214d097d038e9, 0x40000000, 0x100000000000000, 0x43c0c70c00670576c8110df055e6a81419bf20403b08125da450a93c00345a0500000140c75, 0x43d0c70c0061263e08110df875e6aa1c19bf246dd54814d854529d7c10345a0527a160c0c75, 0x2ac52efc8b449a20b8932f63db0c42a143972a2a4b49600f8d81a91dbcb62600b24afaee2395]
private def roomInv9 : Array ℕ := #[0xc3c84f0c806501624d110f3855e6a8143033a4003b2810cf2d10b1a000342601003501416cc, 0x2dcd56fba836a602642820d199812a91e18a9a1253b9c24fbfecc39e2715c9c014d087d03488, 0x100000000000000000000000000000000000000000000000000000, 0xece6ee8af04a857aabd2aa61eda273033996a50bf1b681302458727ce9372e050640fc00f98, 0x20, 0x2dc25ec8af04ea3064bf3c519c457990ba996a58bd19625234c1a552ee15b2e0120fabc2aa59, 0xbc0fffcb830ba231495209488da14aa19080a5a9ac6201a6081296f0a15cd80121174340750, 0xc82cbbc9870585178bd33a644931abaa0064a7a26ae020d74c50aac98b78d8070e027368ec8, 0x838df47feb768e7f5e23091acd835931621db23e53b80224bf0c475d92a0a96230e3eb123e71, 0xac070f6733463c2d7e862c4b870f1d0bcb18f00ce38a2846ad49edc6eb91eb22c233e4061524, 0x20000000000000000000000000000000000000000, 0x80000000000000000000000000000000000000000000000, 0xcc2cbbc9870585178b51a95449323baa0080a7a26ae020d748500d158b78d8070e027368e2c, 0x800000000000000000000000000000000000000000000000000000000000, 0xae214b1a7a30b62a22ac23ff5ec5c438323da354500a0b780359e3aab303ebe516ea834cae5e, 0x80000000, 0x200000000000000, 0xc82cbbc9870585178bd33a644931abaa0064a7a26ae020d74c50aa498b78d8070e027368ec8, 0x838df47feb768e7f5e23091acd835931621db23e53b802249f0c475d92a0a96230e3eb123e71, 0xac070f6733463c2d7e862c4b870f1d0bcb18f00ce30a2846ad49edc6eb91eb22c233e4061524, 0x23e1d13a7930f45440771ca70cd34b98ba314130500bc37c6509cd1a2f304c8534e9c78c32fb, 0x800000000fd48000000200000080000020000000000002000000000000, 0x200000000000000000000000000000000000000000000000000000, 0x84024b3417f0586f1a3533ee4491d29aa155b87a26ae821cd6c50c0491b7824074e0d7b6bd09]
private def roomInv10 : Array ℕ := #[0x40, 0x83f1b80b6f30fe2812a21632ccdd2aa0a3864032500883063149444693a3ecc2608b1b043244, 0x84cfc04fcf361c5a5e031a2801ca77201b1bf21eefd02000bf4d622f0001dd620212b804b7e9, 0x43c0c70c40650576c8910df055e4a814193f20403b08125da450166c00345a0500000140c75, 0x85fc5ddb18044c7d8aaa00c594942e3ab0116852175be970f4c9e143c4871c62421dd5e8b354, 0x9f416584b06b2176c122f8f5b4d4d814b0fd0643249e926640527c05d30e7007200c4f48a69, 0x40000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000, 0x83f1f80f2f74fe2832a210f6ccdd2aa0a380003a50088317c709444692a3ecc260e3eb063218, 0x1000000000000000000000000000000000000000000000000000000000000, 0x26fe65c81c360004043f0ab291c6693be3596852251dc355f4c08bfb2d01a74000d35b60bb85, 0x100000000, 0x400000000000000, 0x43c0c70c40650576c8910df055e4a814193f20403b08125da450176c00345a0500000140c75, 0x85fc5ddb18044c7d8aaa00c594942e3ab0116852175be970b4c9e143c4871c62421dd5e8b354, 0x9f416584b06b2176c122f8f5b4d4d814b0fd0643349e926640527c05d30e7007200c4f48a69, 0xa43c254597445a2b1e142adb974e6ca9dbd8722e03b2894e78558e417d90e5e7040a2c563957, 0x300000000000000000d3c80015bf0000000000000200cccc8000002000000800000, 0x400000000000000000000000000000000000000000000000000000, 0x2300302440404a5adc0016f7821f5e808903000800020841b684a2552086c00042322802a59d, 0x80, 0x2dc25eccef44e23114bd3c519cc57990ba9a6a58bd19605234c12552ee15b2e0125427c2aa05, 0xece6e28af04a833bcb92aa69eda271033996240bf196813fe448718ce91e2a040640fc00f98, 0x4000000000000000000200000080000000000000000000000000000000000000000]
private def roomInv11 : Array ℕ := #[0x81c151abd8025e1e6a3b101a13ca449b718a9a54ca0f68149988c894058459c25067c3e4bf21, 0xac070f673346bc2d7e862c4b8f0f1d0bcb18f00c77160846ad49edc6eb91eb224233e4261524, 0x80000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000000, 0xa2cd654f9c42141ec23f06ed11d51a1bf881924cc80f6055530d6ade250009820257ebe61a3c, 0x2000000000000000000000000000000000000000000000000000000000000, 0x833333b3b700a6794a172a9b884e090a03880a4476a6811a4b8c44a9ca1461421003cc30a675, 0x200000000, 0x800000000000000, 0x4000000000000000000200000080000000000000000002000000000000000000000, 0x81c151abd8025e1e6a3b101a13ca449b718a9a54ca0f68141988c894058459c25067c3e4bf21, 0xac070f673346bc2d7e862c4b8f0f1d0bcb18f00c75160846ad49edc6eb91eb224233e4261524, 0x2f3c34d488461a543491065007413401c898fa4803b0895ce6c5a94f2185826052302816b351, 0x2f3c34d484461a543491065007411401c890fa4803b0895ce6c5a96f2185826052302816b351, 0x800000000000000000000000000000000000000000000000000000, 0x2dce5eccef44e23314bd3c519cc57990ba9a6a58bf196052b4c12572ee15b2e0125627c2aa05]
private def roomInv (i : ℕ) : ℕ := ((#[roomInv0, roomInv1, roomInv2, roomInv3, roomInv4, roomInv5, roomInv6, roomInv7, roomInv8, roomInv9, roomInv10, roomInv11][i/24]?).getD #[])[i%24]?.getD 0

private def goodRow (i : Fin 280) : Prop :=
  (∀ j : Fin 304, M ((rowEquiv 6 10).symm i) ((colEquiv 6 10 10 11 0).symm j) =
    intBit ((roomCols j.val).testBit i.val)) ∧ xorColumns roomCols (roomInv i.val) 304 = 2^i.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk0 : Segment goodRow 0 32 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk32 : Segment goodRow 32 64 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk64 : Segment goodRow 64 96 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk96 : Segment goodRow 96 128 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk128 : Segment goodRow 128 160 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk160 : Segment goodRow 160 192 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk192 : Segment goodRow 192 224 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk224 : Segment goodRow 224 256 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma chunk256 : Segment goodRow 256 280 := by
  refine Segment.check (by decide) ?_
  unfold goodRow
  decide +kernel

private lemma all_rows : ∀ i, goodRow i :=
  ((((((((chunk0.append chunk32).append chunk64).append chunk96).append chunk128).append chunk160).append chunk192).append chunk224).append chunk256).done

private lemma room_rank : Function.Surjective ((M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (M) (rowEquiv 6 10) (colEquiv 6 10 10 11 0) roomCols roomInv
  · exact fun i => (all_rows i).1
  · exact fun i => (all_rows i).2
lemma initial : Room 6 10 10 11 0 := certified_room y z aIn bIn cIn 0 0 room_rank
private def X1 : Fin 5 → Fin 10 → ℤ := mask #[0x1f7, 0xcc, 0x111, 0x37d, 0x97]
private def Y1 : Fin 5 → Fin 1 → ℤ := mask #[1, 1, 1, 1, 1]
private def Z1 : Fin 5 → Fin 1 → ℤ := mask #[1, 1, 1, 1, 1]
private def left1M : Matrix (Fin 1 × Fin 2 × Fin 10)
    (ArmCols (Fin 1) (Fin 10) (Fin 10) (Fin 5) (Fin 0)) ℤ :=
  armMatrix outB basisC Y1 X1 0 0

private def left1Cols0 : Array ℕ := #[1, 0x800, 0x1000, 0x2008, 0x4010, 0x8020, 0x40, 0x80, 0x40000, 0x200, 0x1f7, 0x7dc00, 0xcc, 0x33000, 0x111, 0x44400, 0x37d, 0xdf400, 0x97, 0x25c00]
private def left1Cols (i : ℕ) : ℕ := ((#[left1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def left1Inv0 : Array ℕ := #[1, 0xfc2a, 0x1ea6a, 0x1faaa, 0x516c1, 0x15280, 0x40, 0x80, 0x556c0, 0x200, 0x597d1, 2, 4, 0x1faa2, 0x516d1, 0x152a0, 0x95ba0, 0x88106, 0x100, 0xb73a6]
private def left1Inv (i : ℕ) : ℕ := ((#[left1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma left1_rank : Function.Surjective ((left1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (left1M) (armRows 1 10) (armCols 1 10 10 5 0) left1Cols left1Inv
  · decide +kernel
  · decide +kernel
private def right1M : Matrix (Fin 1 × Fin 2 × Fin 10)
    (ArmCols (Fin 1) (Fin 10) (Fin 10) (Fin 5) (Fin 0)) ℤ :=
  armMatrix outA basisC Z1 X1 0 0

private def right1Cols0 : Array ℕ := #[1, 2, 0x1000, 0x2008, 0x4000, 0x20, 0x10040, 0x20000, 0x40100, 0x80200, 0x1f7, 0x7dc00, 0xcc, 0x33000, 0x111, 0x44400, 0x37d, 0xdf400, 0x97, 0x25c00]
private def right1Cols (i : ℕ) : ℕ := ((#[right1Cols0][i/24]?).getD #[])[i%24]?.getD 0

private def right1Inv0 : Array ℕ := #[1, 2, 0xfcf0c, 0x5422, 0x430cf, 0x20, 0x74ee, 0xfffc0, 0x470ce, 0xeafe0, 0x4f1de, 0xcf14a, 4, 0x542a, 0x10, 0xc0d60, 0x74ae, 0x80, 0x471ce, 0xeade0]
private def right1Inv (i : ℕ) : ℕ := ((#[right1Inv0][i/24]?).getD #[])[i%24]?.getD 0

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private lemma right1_rank : Function.Surjective ((right1M).map (Int.castRingHom ℂ)).mulVec := by
  apply rank_of_binary (right1M) (armRows 1 10) (armCols 1 10 10 5 0) right1Cols right1Inv
  · decide +kernel
  · decide +kernel
lemma wing1 : Wing 1 10 10 5 0 :=
  ⟨_,_,_,_,_,_,_,certified_limb outB basisC Y1 X1 0 0 left1_rank,
    certified_limb outA basisC Z1 X1 0 0 right1_rank⟩

end CriticalTensor.TenBorder.Cells

namespace CriticalTensor.TenBorder

open CriticalTensor.ExtendedBorderSupport CriticalTensor.TenBorder.Cells
open Tiles

private lemma extend (t : ℕ) :
    PencilFor (Fin (6+t*1)) (Fin 10) (Fin 10) (Fin (11+t*5)) (Fin 0) := by
  have raw := to_pencil (append initial (repeat_paired (Fin t) wing1))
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

private lemma to_border {d n : ℕ} (h : PencilFor (Fin d) (Fin 10) (Fin 10) (Fin n) (Fin 0)) :
    CriticalTensor.Border 10 d 2 n 10 := by
  obtain ⟨a,b,c,ai,bi,ci,aq,bq,hh⟩ := h
  refine ⟨c,a,b,ci,ai,bi,?_⟩
  intro T
  obtain ⟨u,v,w,ui,vi,wq,hs⟩ := hh fun j k i => T i j k
  refine ⟨w,u,v,ui,vi,?_⟩
  intro i j k hleft
  have he : edge j k := by cases j <;> cases k <;> simp_all [edge]
  simpa [outsideOnly,insideOnly,mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hs j k i he

private lemma padded {d m n : ℕ}
    (h : PencilFor (Fin d) (Fin 10) (Fin 10) (Fin m) (Fin 0))
    (le : m ≤ n) : Border 10 d 2 n 10 := by
  apply to_border
  have more := pad_inner (Z:=Fin (n-m)) h
  refine pencil_transport (Equiv.refl _) (Equiv.refl _) ?_ (Equiv.refl _) more
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Match the anchors while extending the starting configuration by arbitrary many coordinates. -/
theorem border (d n : ℕ) (hd : 6 ≤ d) (hn : 10*d ≤ 2*n+39) : Border 10 d 2 n 10 := by
  let t := d-6
  have eq : d=6+t*1 := by dsimp [t]; omega
  rw [eq]
  exact padded (extend t) (by omega)

/-- The expected rank always meets the bound on the incoming points. -/
theorem border_rank (d : ℕ) (hd : 6 ≤ d) :
    Border 10 d 2 (10*d*d ⌈/⌉ (10+d+d-2)) 10 := by
  let n := 10*d*d ⌈/⌉ (10+d+d-2)
  have h : 10*d*d ≤ (10+d+d-2)*n :=
    (ceilDiv_le_iff_le_mul (by omega : 0<10+d+d-2)).mp le_rfl
  apply border d n hd
  by_contra! no
  have mul := Nat.mul_le_mul_left (10+d+d-2) (show 2*n+40 ≤ 10*d by omega)
  rw [show 10+d+d-2=2*d+8 by omega] at h mul
  nlinarith

end CriticalTensor.TenBorder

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases8 (d : ℕ) (low : 8 ≤ d) (high : d ≤ max 8 (threshold 8)+1)
    (first : Starts 8 d) : Spans 8 d d (rank 8 d) := by
  have cover : ∀ i ∈ List.range (max 8 (threshold 8)+2), 8 ≤ i → Starts 8 i →
      i ∈ ([8, 9, 10, 15, 16, 33, 34] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact EightSeeds.span8
  · exact EightSeeds.span9
  · exact EightSeeds.span10
  · exact EightSeeds.span15
  · exact EightSeeds.span16
  · exact EightSeeds.span33
  · exact EightSeeds.span34

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases9 (d : ℕ) (low : 9 ≤ d) (high : d ≤ max 9 (threshold 9)+1)
    (first : Starts 9 d) : Spans 9 d d (rank 9 d) := by
  have cover : ∀ i ∈ List.range (max 9 (threshold 9)+2), 9 ≤ i → Starts 9 i →
      i ∈ ([9, 10, 11, 12, 15, 18, 21, 28, 41, 70, 217] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NineSeeds.span9
  · exact NineSeeds.span10
  · exact NineSeeds.span11
  · exact NineSeeds.span12
  · exact NineSeeds.span15
  · exact NineSeeds.span18
  · exact NineSeeds.span21
  · exact NineSeeds.span28
  · exact NineSeeds.span41
  · exact NineSeeds.span70
  · exact NineSeeds.span217

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem bases10 (d : ℕ) (low : 10 ≤ d) (high : d ≤ max 10 (threshold 10)+1)
    (first : Starts 10 d) : Spans 10 d d (rank 10 d) := by
  have cover : ∀ i ∈ List.range (max 10 (threshold 10)+2), 10 ≤ i → Starts 10 i →
      i ∈ ([10, 11, 12, 13, 16, 17, 23, 24, 36, 37, 76, 77] : List ℕ) := by decide +kernel
  have good := cover d (List.mem_range.mpr (by omega)) low first
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TenSeeds.span10
  · exact TenSeeds.span11
  · exact TenSeeds.span12
  · exact TenSeeds.span13
  · exact TenSeeds.span16
  · exact TenSeeds.span17
  · exact TenSeeds.span23
  · exact TenSeeds.span24
  · exact TenSeeds.span36
  · exact TenSeeds.span37
  · exact TenSeeds.span76
  · exact TenSeeds.span77

end SquareWitnesses

namespace SquareWitnesses

theorem family7 (m : ℕ) (hm : 7 ≤ m) :
    CriticalTensor.Spans 7 m m (7*m*m ⌈/⌉ (7+m+m-2)) :=
  CriticalTensor.SquareTail.from_seeds (by decide : 3 ≤ 7) bases7
    (fun d hd _ _ => CriticalTensor.SevenBorder.border_rank d (by omega)) m hm

theorem family8 (m : ℕ) (hm : 8 ≤ m) :
    CriticalTensor.Spans 8 m m (8*m*m ⌈/⌉ (8+m+m-2)) :=
  CriticalTensor.SquareTail.from_seeds (by decide : 3 ≤ 8) bases8
    (fun d hd _ _ => CriticalTensor.EightBorder.border_rank d (by omega)) m hm

theorem family9 (m : ℕ) (hm : 9 ≤ m) :
    CriticalTensor.Spans 9 m m (9*m*m ⌈/⌉ (9+m+m-2)) :=
  CriticalTensor.SquareTail.from_seeds (by decide : 3 ≤ 9) bases9
    (fun d hd _ _ => CriticalTensor.NineBorder.border_rank d (by omega)) m hm

theorem family10 (m : ℕ) (hm : 10 ≤ m) :
    CriticalTensor.Spans 10 m m (10*m*m ⌈/⌉ (10+m+m-2)) :=
  CriticalTensor.SquareTail.from_seeds (by decide : 3 ≤ 10) bases10
    (fun d hd _ _ => CriticalTensor.TenBorder.border_rank d (by omega)) m hm

end SquareWitnesses

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R2.H2 := by
  intro a b lo hi ab
  interval_cases a
  · exact SquareWitnesses.family7 b ab
  · exact SquareWitnesses.family8 b ab
  · exact SquareWitnesses.family9 b ab
  · exact SquareWitnesses.family10 b ab
