import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2

/- Friedland, Conjecture 5.1. In the exceptional gap, shifted short
side 23 has two families of starts with surplus one. At d≥69 a
uniform interpolation proof applies. Below this bound it suffices
to check the displayed finite initial data. Step sizes are two.
The reduction keeps all other endpoints of the parent. -/

/- Transfer from a full tangent to the weighted equations.
Adapted from the rectangular interpolation argument for R3.H3.R2.H2.R2. -/

namespace GapWeighted

open MvPolynomial

/-- The global parameter count has the same surplus on all three axes. -/
theorem axis_budget {a b c r : ℕ} (order : 2≤a+b) (rank : r≤a*b) :
    r*(a+b+c-2)+c*(a*b-r)=a*b*c+r*(a+b-2) := by
  rw [show a+b+c-2=(a+b-2)+c by omega]
  have price := congrArg (c*·) (Nat.sub_add_cancel rank)
  nlinarith only [price]
theorem critical_bounds {a b c r : ℕ} (ha : 4≤a) (ab : a≤b) (bc : b≤c)
    (low : r<(a-1)*(b-1)) (count : a*b*c ⌈/⌉ (a+b+c-2)=r) :
    c≤r ∧ r<a*b ∧ a*b*c≤r*(a+b+c-2) := by
  have den : 0<a+b+c-2 := by omega
  have full := (ceilDiv_le_iff_le_mul den).mp count.le
  rw [Nat.mul_comm _ r] at full
  have bounds := Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)
  have sm := low.trans_le bounds
  have id : (a-1)*(b-1)+a+b=a*b+1 := by
    have ax := Nat.sub_add_cancel (by omega : 1≤a)
    have bx := Nat.sub_add_cancel (by omega : 1≤b)
    have prod := congrArg₂ (fun x y : ℕ => x*y) ax bx
    nlinarith only [ax,bx,prod]
  have dx : 0<a*b-r := by omega
  have d := axis_budget (a:=a) (b:=b) (c:=c) (r:=r) (by omega) sm.le
  have h4 := Nat.mul_le_mul_left r (show a+b-2≤a*b-r by omega)
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : c*(a*b-r)≤r*(a*b-r)) dx,sm,full⟩

/-- Fixed factors and unrestricted variations in a three-factor tangent space,
encoded as a single finite matrix over the same field. -/
theorem tangent_iff_matrix {K A B C P : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → K) (y : P → B → K) (z : P → C → K)
    (M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) K)
    (entry : ∀ i j k t s, M ((i,j),k) (t,s) =
      s.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    Function.Surjective M.mulVec := by
  have action (q : P × (A ⊕ (B ⊕ C)) → K) (i : A) (j : B) (k : C) :
      M.mulVec q ((i,j),k) = ∑ t, (q (t,.inl i)*(y t j*z t k) +
        x t i*(q (t,.inr (.inl j))*z t k) + x t i*(y t j*q (t,.inr (.inr k)))) := by
    change (∑ s, M ((i,j),k) s*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
    ring
  constructor
  · intro spanning T
    obtain ⟨u,v,w,hit⟩ := spanning (fun i j k => T ((i,j),k))
    let q : P × (A ⊕ (B ⊕ C)) → K := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    exact (action q i j k).trans (hit i j k).symm
  · intro onto T
    obtain ⟨q,hit⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hit ((i,j),k)).symm.trans (action q i j k)

private theorem common_two {V I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix I J (MvPolynomial V ℂ)) (B : Matrix K L (MvPolynomial V ℂ))
    (ha : ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec)
    (hb : ∃ p : V → ℂ, Function.Surjective (B.map (eval p)).mulVec) :
    ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec ∧
      Function.Surjective (B.map (eval p)).mulVec := by
  let U : Bool → Type | false => I | true => K
  let W : Bool → Type | false => J | true => L
  let fu (g : Bool) : Fintype (U g) := by cases g <;> dsimp only [U] <;> infer_instance
  let fw (g : Bool) : Fintype (W g) := by cases g <;> dsimp only [W] <;> infer_instance
  let M : ∀ g, Matrix (U g) (W g) (MvPolynomial V ℂ) | false => A | true => B
  have each (g : Bool) : ∃ p : V → ℂ,
      Function.Surjective ((M g).map (eval p)).mulVec := by
    cases g
    · exact ha
    · exact hb
  obtain ⟨p,hp⟩ := CriticalHigher.Blocks.common_surjective M each
  exact ⟨p,hp false,hp true⟩

/-- A basis of the relation space gives all the required independent rows. -/
private theorem convert_weights {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (hz : Function.Surjective (fun (v : Fin r → ℂ) (k : Fin c) => ∑ t, v t*z t k))
    (kill : ∀ F : Fin r → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij = 0) →
      (∀ t i, ∑ j, y t j*F t (i,j) = 0) →
      (∀ t j, ∑ i, x t i*F t (i,j) = 0) →
      (∀ v : Fin r → ℂ, (∀ k, ∑ t, v t*z t k = 0) → ∑ t, v t • F t = 0) →
      F = 0) : (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ A : Matrix (Fin (r-c)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
      ∀ F : Fin r → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y t j*F t (i,j)=0) →
        (∀ t j, ∑ i, x t i*F t (i,j)=0) →
        (∀ g, ∑ t, A g t • F t=0) → F=0) := by
  classical
  let Z := Fintype.linearCombination ℂ z
  have full : Function.Surjective Z := by
    intro w
    obtain ⟨v,hv⟩ := hz w
    exact ⟨v,by funext k;simpa [Z,Fintype.linearCombination_apply,Finset.sum_apply] using congrFun hv k⟩
  let N := LinearMap.ker Z
  have dim : Module.finrank ℂ N = r-c := by
    have h := Z.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr full,finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    change c+Module.finrank ℂ N=r at h
    omega
  let basis:=Module.finBasisOfFinrankEq ℂ N dim
  let A : Matrix (Fin (r-c)) (Fin r) ℂ := fun g => (basis g).val
  have lin : LinearIndependent ℂ A.row := basis.linearIndependent.map' N.subtype N.ker_subtype
  have onto : Function.Surjective A.mulVec := by
    change Function.Surjective A.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change A.rank = _
    rw [lin.rank_matrix, Module.finrank_fintype_fun_eq_card]
  refine ⟨x,y,A,onto,?_⟩
  intro F outer row col equations
  apply kill F outer row col
  intro v relation
  have member : v∈N := by
    apply LinearMap.mem_ker.mpr
    funext k
    simpa [Z,Fintype.linearCombination_apply,Finset.sum_apply] using relation k
  let f := (Fintype.linearCombination ℂ F).comp N.subtype
  have zero : f=0 := by
    apply basis.ext
    intro g
    simpa only [f,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      LinearMap.zero_apply,A] using equations g
  have finish := LinearMap.congr_fun zero (⟨v,member⟩ : N)
  simpa only [f,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
    LinearMap.zero_apply] using finish

/-- A spanning tangent and independent third-coordinate rows can be specialized
simultaneously. This supplies the reverse direction of the normal criterion. -/
theorem weighted_of_spans {a b c r : ℕ} (cr : c≤r) (spans : (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)))) :
    (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ A : Matrix (Fin (r-c)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
      ∀ F : Fin r → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y t j*F t (i,j)=0) →
        (∀ t j, ∑ i, x t i*F t (i,j)=0) →
        (∀ g, ∑ t, A g t • F t=0) → F=0) := by
  let V := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)
  let x (p : V → ℂ) (t : Fin r) (i : Fin a) := p (t,.inl i)
  let y (p : V → ℂ) (t : Fin r) (j : Fin b) := p (t,.inr (.inl j))
  let z (p : V → ℂ) (t : Fin r) (k : Fin c) := p (t,.inr (.inr k))
  let A : Matrix ((Fin a × Fin b) × Fin c) V (MvPolynomial V ℂ) :=
    fun ijk ts => ts.2.elim
      (fun i => if i=ijk.1.1 then X (ts.1,.inr (.inl ijk.1.2))*X (ts.1,.inr (.inr ijk.2)) else 0)
      (Sum.elim
        (fun j => if j=ijk.1.2 then X (ts.1,.inl ijk.1.1)*X (ts.1,.inr (.inr ijk.2)) else 0)
        (fun k => if k=ijk.2 then X (ts.1,.inl ijk.1.1)*X (ts.1,.inr (.inl ijk.1.2)) else 0))
  let B : Matrix (Fin c) (Fin r) (MvPolynomial V ℂ) := fun k t => X (t,.inr (.inr k))
  have entry (p : V → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) (t : Fin r)
      (s : Fin a ⊕ Fin b ⊕ Fin c) :
      (A.map (eval p)) ((i,j),k) (t,s) =
        s.elim (fun u => if u=i then y p t j*z p t k else 0)
          (Sum.elim (fun v => if v=j then x p t i*z p t k else 0)
            (fun w => if w=k then x p t i*y p t j else 0)) := by
    rw [Matrix.map_apply]
    rcases s with _ | (_ | _) <;> simp [A,x,y,z,apply_ite (eval p)]
  have linear (p : V → ℂ) : (B.map (eval p)).mulVec =
      (fun (v : Fin r → ℂ) (k : Fin c) => ∑ t, v t*z p t k) := by
    funext v k
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply]
    simp [B,z,mul_comm]
  have ha : ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec := by
    obtain ⟨f,g,h,hspan⟩ := spans
    let p : V → ℂ := fun ts => ts.2.elim (f ts.1) (Sum.elim (g ts.1) (h ts.1))
    exact ⟨p,(tangent_iff_matrix (x p) (y p) (z p) _ (entry p)).mp hspan⟩
  have hb : ∃ p : V → ℂ, Function.Surjective (B.map (eval p)).mulVec := by
    let e : Fin c ↪ Fin r := Fin.castLEEmb cr
    let p : V → ℂ := fun ts => ts.2.elim 0 (Sum.elim 0 (fun k => if ts.1=e k then 1 else 0))
    refine ⟨p,?_⟩
    rw [linear]
    intro w
    obtain ⟨v,hv⟩ := e.injective.surjective_comp_right w
    refine ⟨v,?_⟩
    funext k
    simpa [z,p,mul_ite,Finset.sum_ite_eq'] using congrFun hv k
  obtain ⟨p,span,indep⟩ := common_two A B ha hb
  rw [linear] at indep
  have top := (FriedlandWeightedEndpoint.LastSliceRelation.span_iff_surjective (z p)).mpr indep
  exact convert_weights (x p) (y p) (z p) indep
    ((FriedlandWeightedEndpoint.LastSliceRelation.tangent_iff_normal_relations
      (x p) (y p) (z p) top _ (entry p)).mp span)


/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let N:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h:=(a-1)*(b-1)+1-r
    b ≤ N → a*b*N ⌈/⌉ (a+b+N-2)=r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-N)*(1+S/h)) →
    ¬ P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ A : Matrix (Fin (r-N)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
        ∀ F : Fin r → Fin a × Fin b → ℂ,
          (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
          (∀ t i, ∑ j, y t j*F t (i,j)=0) →
          (∀ t j, ∑ i, x t i*F t (i,j)=0) →
          (∀ g, ∑ t, A g t • F t=0) → F=0) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2.H2 := by
  classical
  intro a b r ha ab pos top S N h bN count pencil off ordinary
  by_cases hit : P a b N r
  · exact weighted_of_spans (critical_bounds ha ab bN top count).1 (rows a b N r hit)
  exact rest a b r ha ab pos top bN count off ordinary hit

end GapWeighted

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3

/-- The complete width progression, given only seeds below the panel threshold. -/
def H1 : Prop :=
  ∀ d y : ℕ, 28≤d → 23*y+5*d=4*d*d+2 →
    let a:=2*d+23
    (69>d →
      let b:=2*d+y
      let c:=b+(a-3)
      let r:=c*d+1
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
    ∀ b : ℕ, a≤b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=d →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The initial width at deficit 49. -/
def H2 : Prop :=
  ∃ X : Fin 30528 → Fin 121 → ℂ, ∃ Y : Fin 30528 → Fin 505 → ℂ, ∃ Z : Fin 30528 → Fin 623 → ℂ,
      ∀ T : Fin 121 → Fin 505 → Fin 623 → ℂ, ∃ U : Fin 30528 → Fin 121 → ℂ,
      ∃ V : Fin 30528 → Fin 505 → ℂ, ∃ W : Fin 30528 → Fin 623 → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The initial width at deficit 50. -/
def H3 : Prop :=
  ∃ X : Fin 32201 → Fin 123 → ℂ, ∃ Y : Fin 32201 → Fin 524 → ℂ, ∃ Z : Fin 32201 → Fin 644 → ℂ,
      ∀ T : Fin 123 → Fin 524 → Fin 644 → ℂ, ∃ U : Fin 32201 → Fin 123 → ℂ,
      ∃ V : Fin 32201 → Fin 524 → ℂ, ∃ W : Fin 32201 → Fin 644 → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Every complementary endpoint, with the original exclusions. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let N:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h:=(a-1)*(b-1)+1-r
    b ≤ N → a*b*N ⌈/⌉ (a+b+N-2)=r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-N)*(1+S/h)) →
    ¬ (∃ d y : ℕ, 28≤d ∧ 23*y+5*d=4*d*d+2 ∧ a=2*d+23 ∧ a≤b ∧ N=b+(a-3) ∧ r=a*b*N ⌈/⌉ (a+b+N-2) ∧ a*b-2*r=d) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ A : Matrix (Fin (r-N)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
        ∀ F : Fin r → Fin a × Fin b → ℂ,
          (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
          (∀ t i, ∑ j, y t j*F t (i,j)=0) →
          (∀ t j, ∑ i, x t i*F t (i,j)=0) →
          (∀ g, ∑ t, A g t • F t=0) → F=0

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2.H2 := by
  intro law q0 q1 rest
  refine GapWeighted.split_at (fun a b N r => ∃ d y : ℕ, 28≤d ∧ 23*y+5*d=4*d*d+2 ∧ a=2*d+23 ∧ a≤b ∧ N=b+(a-3) ∧ r=a*b*N ⌈/⌉ (a+b+N-2) ∧ a*b-2*r=d) ?_ rest
  rintro a b N r ⟨d,y,hd,area,rfl,ab,rfl,rfl,level⟩
  refine law d y hd area ?_ b ab level
  intro small
  have choices : (d=49 ∧ y=407) ∨ (d=50 ∧ y=424) := by
    interval_cases d <;> norm_num at area ⊢ <;> omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q0
  · exact q1

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3
