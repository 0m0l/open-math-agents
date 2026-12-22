import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R2

/-!
# The odd paired marking for complex tensor rank (hypothesis H2)

The `CriticalExtreme` completion below is retained verbatim from the accepted
sibling step proof `proofs/...R1.H2.R1.H3.R1.H2.R1.H1.R2.H1.lean` (mattdorman's
completion, PR #22605, Git blob 37250556f254f7b2cfe1e87e3203990bfee4546f),
which compiles against this exact registered parent (PR #22377).

The `CriticalDoubleTilt` and `CriticalDoubleTiltCompletion` namespaces are then
retained verbatim from the same accepted proof (lines 7593-8903), where they
discharge this very hypothesis as `complete_paired`; only the statement name of
`complete_paired` is restated to the registered `H2` def of the parent module,
whose body is syntactically identical. No new mathematical assumption is used.
Credit: @mattdorman.
-/

namespace CriticalExtreme

open MvPolynomial

/-- A left inverse at one point gives a polynomial sufficient for injectivity at other points. -/
private lemma rank_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

/-- Independence of the old normal spaces holds off a polynomial
hypersurface in the shared factor coordinates. -/
private lemma old_polynomial {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    (e : Q ↪ P) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : Q → A×B → ℂ,
        (∀ t s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H t ij)=0) →
        (∀ t i, (∑ j, p (e t,.inr j)*H t (i,j))=0) →
        (∀ t j, (∑ i, p (e t,.inl i)*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := (Q × (P ⊕ (A ⊕ B))) ⊕ (A × B)
  let Col := Q × (A × B)
  let M : Matrix Row Col (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)
  let D (x : P → A → ℂ) (y : P → B → ℂ) : Prop := ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔
      D (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j)) := by
    apply LastSliceBatch.stack_injective_iff e (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

/-- The single marked normal becomes zero after pinning one entry exactly
when the sampled products, marked arms and pinned entry separate forms. -/
private lemma pin_polynomial {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    (s₀ : P) (pin : A×B) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : A×B → ℂ,
      (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
      (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) → H pin=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
        (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) →
        (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := P ⊕ (A ⊕ (B ⊕ Unit))
  let M : Matrix Row (A×B) (MvPolynomial V ℂ) := fun r ij => r.elim
    (fun s => X (s,.inl ij.1)*X (s,.inr ij.2))
    (Sum.elim (fun i => if ij.1=i then X (s₀,.inr ij.2) else 0)
      (Sum.elim (fun j => if ij.2=j then X (s₀,.inl ij.1) else 0)
        (fun _ => if ij=pin then 1 else 0)))
  let null (p : V → ℂ) := ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
    (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) → (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔ null p := by
    let N := M.map (eval p)
    have outer (s : P) (H : A×B → ℂ) :
        N.mulVec H (.inl s)=(∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij) := by
      apply Finset.sum_congr rfl
      intro ij _
      change (eval p (M (.inl s) ij))*H ij=_
      rw [show M (.inl s) ij=X (s,.inl ij.1)*X (s,.inr ij.2) from rfl,map_mul,eval_X,eval_X]
    have row (i : A) (H : A×B → ℂ) : N.mulVec H (.inr (.inl i))=(∑ j, p (s₀,.inr j)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.1=i then X (s₀,.inr ij.2) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul,Finset.sum_ite_irrel]
    have col (j : B) (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inl j)))=(∑ i, p (s₀,.inl i)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.2=j then X (s₀,.inl ij.1) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul]
    have entry (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inr ())))=H pin := by
      change (∑ ij, eval p (if ij=pin then 1 else 0)*H ij)=_
      simp [apply_ite,ite_mul]
    change Function.Injective N.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    constructor
    · intro drop H pr le ri val
      apply drop H
      funext r
      rcases r with s|i|j|⟨⟩
      · exact (outer s H).trans (pr s)
      · exact (row i H).trans (le i)
      · exact (col j H).trans (ri j)
      · exact (entry H).trans val
    · intro cert H vanish
      exact cert H (fun s => (outer s H).symm.trans (congrFun vanish _))
        (fun i => (row i H).symm.trans (congrFun vanish _))
        (fun j => (col j H).symm.trans (congrFun vanish _)) ((entry H).symm.trans (congrFun vanish _))
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

/-- Put the distinguished product at the last row and column and place the
other products in every old coordinate except one. A normal left after both
marked arms is completely determined by that missing coordinate. -/
private lemma one_coordinate_free (d e : ℕ) (s₀ : Fin (d*e)) :
    ∃ pin : Fin (d+1) × Fin (e+1),
    ∃ x : Fin (d*e) → Fin (d+1) → ℂ, ∃ y : Fin (d*e) → Fin (e+1) → ℂ,
      ∀ H : Fin (d+1) × Fin (e+1) → ℂ, (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
        (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) →
        H pin=0 → H=0 := by
  classical
  let pos : Fin (d*e) ≃ Fin d × Fin e := finProdFinEquiv.symm
  let a (s : Fin (d*e)) := if s=s₀ then Fin.last d else (pos s).1.castSucc
  let b (s : Fin (d*e)) := if s=s₀ then Fin.last e else (pos s).2.castSucc
  let x (s : Fin (d*e)) : Fin (d+1) → ℂ := Pi.single (a s) 1
  let y (s : Fin (d*e)) : Fin (e+1) → ℂ := Pi.single (b s) 1
  refine ⟨((pos s₀).1.castSucc,(pos s₀).2.castSucc),x,y,?_⟩
  intro H products rows cols pinned
  have val (s : Fin (d*e)) : H (a s,b s)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_irrel] using products s
  have lastRow (j : Fin (e+1)) : H (Fin.last d,j)=0 := by
    simpa [x,a,Pi.single_apply,ite_mul] using cols j
  have lastCol (i : Fin (d+1)) : H (i,Fin.last e)=0 := by
    simpa [y,b,Pi.single_apply,ite_mul] using rows i
  have old (i : Fin d) (j : Fin e) : H (i.castSucc,j.castSucc)=0 := by
    let s := pos.symm (i,j)
    have loc : pos s=(i,j) := pos.apply_symm_apply _
    by_cases h : s=s₀
    · rwa [← h,loc] at pinned
    · simpa only [a,b,if_neg h,loc] using val s
  funext ⟨i,j⟩
  exact Fin.lastCases (lastRow j) (fun i => Fin.lastCases (lastCol i.castSucc) (old i) j) i

/-- A nonzero coordinate in every vector and nonzero two-coordinate minors
keep all the corresponding projective directions distinct. -/
private lemma projective_polynomial {P I V : Type*} [Fintype P] (coord : P → I → V)
    (i₀ i₁ : I) (p₀ : V → ℂ) (one : ∀ t, p₀ (coord t i₀)=1)
    (different : Function.Injective (fun t => p₀ (coord t i₁))) :
    ∃ C : MvPolynomial V ℂ, C≠0 ∧ ∀ p : V → ℂ, eval p C≠0 →
      (∀ t, (fun i => p (coord t i))≠0) ∧
      ∀ t s, t≠s → ∀ c : ℂ, (fun i => p (coord t i))≠c • (fun i => p (coord s i)) := by
  classical
  let U := {ts : P×P // ts.1≠ts.2}
  let delta (z : U) : MvPolynomial V ℂ :=
    X (coord z.val.1 i₀)*X (coord z.val.2 i₁)-X (coord z.val.1 i₁)*X (coord z.val.2 i₀)
  let C : MvPolynomial V ℂ := (∏ t : P, X (coord t i₀))*(∏ z : U, delta z)
  have goodDelta (z : U) : eval p₀ (delta z) ≠ 0 := by
    simp only [delta,map_sub,map_mul,eval_X,one,one_mul,mul_one]
    exact sub_ne_zero.mpr (different.ne (Ne.symm z.property))
  have nonzero : eval p₀ C≠0 := by
    simp only [C,map_mul,map_prod,eval_X,one,Finset.prod_const_one,one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => goodDelta z
  refine ⟨C,fun h => nonzero (by rw [h,map_zero]),?_⟩
  intro p hp
  simp only [C,map_mul,map_prod,eval_X] at hp
  obtain ⟨lead,pairs⟩ := mul_ne_zero_iff.mp hp
  refine ⟨fun t ht => Finset.prod_ne_zero_iff.mp lead t (Finset.mem_univ _) (congrFun ht i₀),?_⟩
  intro t s hts c eq
  apply Finset.prod_ne_zero_iff.mp pairs (⟨(t,s),hts⟩ : U) (Finset.mem_univ _)
  have h₀ : p (coord t i₀)=c*p (coord s i₀) := congrFun eq i₀
  have h₁ : p (coord t i₁)=c*p (coord s i₁) := congrFun eq i₁
  simp only [delta,map_sub,map_mul,eval_X,h₀,h₁]
  ring

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

/-- A direct family may be extended by one marked point at the cost of
pinning a single coefficient of its normal. All marked vectors can be
chosen projectively distinct on both axes. -/
private lemma prepare_one_more {d e m : ℕ} (hd : 0<d) (he : 0<e) (room : m<d*e)
    (old : ∃ mark : Fin m ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
      ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∀ H : Fin m → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (mark t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (mark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) :
    ∃ first : Fin (m+1) ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
    ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∃ t₀ : Fin (m+1), ∃ ij₀ : Fin (d+1) × Fin (e+1),
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin (m+1) → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  classical
  obtain ⟨mark,initial⟩ := old
  obtain ⟨s₀,unused⟩ : ∃ s : Fin (d*e), s ∉ Set.range mark := by
    by_contra! all
    have onto : Function.Surjective mark := all
    have bad := Fintype.card_le_of_surjective mark onto
    simp only [Fintype.card_fin] at bad
    omega
  let first : Fin (m+1) ↪ Fin (d*e) := Fin.Embedding.cons mark unused
  have newLabel : first 0=s₀ := rfl
  have oldLabel (i : Fin m) : first i.succ=mark i := rfl
  obtain ⟨P,Pnz,oldGood⟩ := old_polynomial mark initial
  obtain ⟨ij₀,extra⟩ := one_coordinate_free d e s₀
  obtain ⟨Q,Qnz,pinGood⟩ := pin_polynomial s₀ ij₀ extra
  let V := Fin (d*e) × (Fin (d+1) ⊕ Fin (e+1))
  let xi (s : Fin (d*e)) (i : Fin (d+1)) : V := (s,.inl i)
  let yi (s : Fin (d*e)) (j : Fin (e+1)) : V := (s,.inr j)
  let i₁ : Fin (d+1) := ⟨1,by omega⟩
  let j₁ : Fin (e+1) := ⟨1,by omega⟩
  let test (q : V) : ℂ := q.2.elim (fun i => if i.val=0 then 1 else (q.1.val : ℂ))
    (fun j => if j.val=0 then 1 else (q.1.val : ℂ))
  have inj : Function.Injective (fun (s : Fin (d*e)) => (s.val : ℂ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨S,Snz,xGood⟩ := projective_polynomial xi 0 i₁ test (fun _ => by simp [test,xi]) (by
    simpa [test,xi,i₁] using inj)
  obtain ⟨T,Tnz,yGood⟩ := projective_polynomial yi 0 j₁ test (fun _ => by simp [test,yi]) (by
    simpa [test,yi,j₁] using inj)
  obtain ⟨p,hp⟩ : ∃ p : V → ℂ, eval p (P*Q*S*T)≠0 := by
    by_contra! vanish
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero Pnz Qnz) Snz) Tnz)
      (MvPolynomial.funext fun p => by rw [vanish p,map_zero])
  simp only [map_mul,mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨pP,pQ⟩,pS⟩,pT⟩ := hp
  obtain ⟨xn,xd⟩ := xGood p pS
  obtain ⟨yn,yd⟩ := yGood p pT
  let x (s : Fin (d*e)) (i : Fin (d+1)) := p (xi s i)
  let y (s : Fin (d*e)) (j : Fin (e+1)) := p (yi s j)
  refine ⟨first,x,y,0,ij₀,fun t => xn (first t),
    fun t s h => xd (first t) (first s) (fun z => h (first.injective z)),
    fun t => yn (first t),fun t s h => yd (first t) (first s) (fun z => h (first.injective z)),?_⟩
  intro H products rows cols total pinned
  have zero₀ := pinGood p pQ (H 0) (products 0)
    (fun i => by simpa only [newLabel,y,yi] using rows 0 i)
    (fun j => by simpa only [newLabel,x,xi] using cols 0 j) pinned
  have sumOld : (∑ t : Fin m, H t.succ)=0 := by
    rwa [Fin.sum_univ_succ,zero₀,zero_add] at total
  have zeroOld := oldGood p pP (fun t : Fin m => H t.succ) (fun t => products t.succ)
    (fun t i => by simpa only [oldLabel,y,yi] using rows t.succ i)
    (fun t j => by simpa only [oldLabel,x,xi] using cols t.succ j) sumOld
  funext t
  change H t=0
  exact Fin.cases zero₀ (fun j => congrFun zeroOld j) t

/-- On the short rectangular core, the ordinary relation space for all
`2a-1` selected points is detected by one prescribed scalar entry. -/
lemma pinned_core (a : ℕ) (ha : 5 ≤ a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∃ first : Fin m ↪ Fin p, ∃ x : Fin p → Fin (a-1) → ℂ, ∃ y : Fin p → Fin a → ℂ,
    ∃ t₀ : Fin m, ∃ ij₀ : Fin (a-1) × Fin a,
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin m → Fin (a-1) × Fin a → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+5 := ⟨a-5,by omega⟩
  dsimp only
  rw [show 2*(k+5)-1=2*(k+4)+1 by omega]
  apply prepare_one_more (d:=k+3) (e:=k+4) (m:=2*(k+4)) (by omega) (by omega)
    (by nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)])
  obtain ⟨mark,x,y,direct,_,_⟩ := LastSliceTwo.exists_finite_batch_separated
    (a:=k+4) (b:=k+5) (m:=2*(k+4)) (by omega) (by omega) (by omega) (by omega)
  exact ⟨mark,x,y,direct⟩

end CriticalExtreme

namespace CriticalLastSlice.TwoPlanes

/-- Restriction to a basis of a hyperplane, together with one transverse
value, determines a linear form on the enlarged row. -/
theorem tilted_row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h ell g : V →ₗ[K] K) (B : Module.Basis J K h.ker) (y : V) (hy : h y ≠ 0) (c : K) :
    (g y = 0 ∧ ∀ j, g (B j : V) = -c*ell (B j : V)) ↔
      g = (-c) • ell + (c*ell y / h y) • h := by
  constructor
  · rintro ⟨gy,gb⟩
    let L : h.ker →ₗ[K] K := (g + c • ell).comp h.ker.subtype
    have hz : L = 0 := B.ext fun j => by
      change g (B j : V) + c*ell (B j : V) = 0
      rw [gb]
      ring
    ext p
    let q := p - (h p / h y) • y
    have hq : q ∈ h.ker := by
      change h (p - (h p/h y) • y) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
    have eq : g q + c*ell q = 0 := LinearMap.congr_fun hz ⟨q,hq⟩
    simp only [q,map_sub,map_smul,smul_eq_mul,gy,mul_zero,sub_zero,div_eq_mul_inv] at eq
    change g p = -c*ell p + (c*ell y / h y)*h p
    rw [div_eq_mul_inv]
    linear_combination eq
  · rintro rfl
    constructor
    · change -c*ell y + (c*ell y / h y)*h y = 0
      rw [div_mul_cancel₀ _ hy]
      ring
    · intro j
      have hb := (B j).property
      change h (B j : V) = 0 at hb
      change -c*ell (B j : V) + (c*ell y / h y)*h (B j : V) = _
      rw [hb,mul_zero,add_zero]

/-- Every bilinear form on the extended first factor has this unique
decomposition into its old rows and its last row. -/
theorem tilted_form_decompose {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (x : U) (a : K) :
    H (x,a) = H (x,0) + a • H (0,1) := by
  have split : (x,a) = (x,0) + a • ((0,1) : U × K) := by ext <;> simp
  rw [split,map_add,map_smul]

/-- Conversely all pairs of old rows and a last row admit a linear lift. -/
theorem tilted_form_exists {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    ∃ H : (U × K) →ₗ[K] (V →ₗ[K] K), ∀ p, H p = F p.1 + p.2 • g := by
  refine ⟨F.comp (LinearMap.fst K U K) + (LinearMap.snd K U K).smulRight g,?_⟩
  intro p
  rfl

/-- After extending the first factor by one coordinate, sample a basis of
the right hyperplane against the new row. Tilt just its distinguished
basis product by u. At each old marked point the normal has a unique
possible last row, recovered by a divided evaluation. -/
theorem tilted_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    let b := fun (p : U × K) (v : V) => F p.1 v + p.2*g v
    ((∀ i, b (X i) (Y i) = 0) ∧ (∀ p, b p (y t) = 0) ∧ (∀ v, b (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  intro X Y b
  let c := F u (B j₀ : V)
  have split (j : J) :
      b (X (.inr j)) (Y (.inr j))=0 ↔ g (B j : V) = -c*ell (B j : V) := by
    by_cases atZero : j=j₀
    · subst j
      simp [X,Y,b,dual,c]
      constructor <;> intro eq <;> linear_combination eq
    · simp [X,Y,b,atZero,dual]
  constructor
  · rintro ⟨points,atY,atX⟩
    refine ⟨fun i => by simpa [X,Y,b] using points (.inl i),
      fun p => by simpa [b] using atY (p,0), fun v => by simpa [b] using atX v,?_⟩
    apply (tilted_row_iff h ell g B (y t) hy c).mp
    exact ⟨by simpa [b] using atY (0,1),fun j => (split j).mp (points (.inr j))⟩
  · rintro ⟨points,atY,atX,row⟩
    obtain ⟨gy,gb⟩ := (tilted_row_iff h ell g B (y t) hy c).mpr row
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa only [X,Y,b,Sum.elim_inl,zero_mul,add_zero] using points i
      · exact (split j).mpr (gb j)
    · intro p
      simp [b,atY,gy]
    · intro v
      simp [b,atX]

/-- On an old relation, the entire sum of new rows is a scalar multiple
of h. Its coefficient is the divided evaluation of the tilted sample. -/
theorem tilted_bottom_sum {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (u : U) (z : V)
    (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h)
    (old : ∑ t, w t • F t = 0) :
    (∑ t, w t • g t) = (∑ t, w t * (F t u z*ell (y t)/h (y t))) • h := by
  have cancel : ∑ t, w t * F t u z = 0 := by
    have he := LinearMap.congr_fun (LinearMap.congr_fun old u) z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using he
  calc
    _ = ∑ t, ((-(w t*F t u z)) • ell + (w t*(F t u z*ell (y t)/h (y t))) • h) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [row t,smul_add,smul_smul,smul_smul,mul_neg]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_smul,Finset.sum_neg_distrib,cancel,
        neg_zero,zero_smul,zero_add]

/-- Restoring the last row imposes precisely one extra scalar equation on
a weighted relation between the marked old normals. -/
theorem tilted_relations_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0) ↔
      ((∑ t, w t • F t) = 0 ∧ ∑ t, w t * (F t u z*ell (y t)/h (y t)) = 0) := by
  constructor
  · rintro ⟨old,bot⟩
    rw [tilted_bottom_sum h ell u z y F g w row old] at bot
    exact ⟨old,(smul_eq_zero.mp bot).resolve_right hh⟩
  · rintro ⟨old,value⟩
    exact ⟨old,(tilted_bottom_sum h ell u z y F g w row old).trans (by rw [value,zero_smul])⟩

theorem tilted_unweighted_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, F t) = 0 ∧ (∑ t, g t) = 0) ↔
      ((∑ t, F t) = 0 ∧ ∑ t, F t u z*ell (y t)/h (y t) = 0) := by
  simpa only [one_smul,one_mul] using tilted_relations_iff h ell hh u z y F g (fun _ => 1) row

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A prescribed z in the hyperplane and a linear form taking value one
there extend to a basis of the hyperplane with exactly the required
Kronecker evaluations. The number of new samples is dim(V) minus one. -/
theorem tilted_adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (z : V) (hz : h z = 0) (unit : ell z = 1) :
    ∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker) (j₀ : Fin (Module.finrank K V - 1)),
      (B j₀ : V) = z ∧ (∀ j, ell (B j : V) = if j=j₀ then 1 else 0) := by
  classical
  let z₀ : h.ker := ⟨z,hz⟩
  let l := ell.comp h.ker.subtype
  have lz : l z₀=1 := unit
  have nonzero : l≠0 := by
    intro eq
    rw [eq,LinearMap.zero_apply] at lz
    exact zero_ne_one lz
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight z₀ +
      l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p = p.1 • z₀ + (p.2 : h.ker) := rfl
  have left (p : K × l.ker) : l (lift p) = p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,lz,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have inj : Function.Injective lift := by
    intro p q eq
    have h1 := (left p).symm.trans ((congrArg l eq).trans (left q))
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [act,act,h1] at eq
    exact add_left_cancel eq
  have sur : Function.Surjective lift := by
    intro w
    have hk : w - l w • z₀ ∈ l.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,lz,mul_one,sub_self]
    exact ⟨(l w, ⟨_,hk⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inj,sur⟩
  let bp := Module.Basis.singleton Unit K
  let bq := Module.finBasis K l.ker
  let b₀ := (bp.prod bq).map E
  let j₁ : Unit ⊕ Fin (Module.finrank K l.ker) := .inl ()
  have zval : b₀ j₁ = z₀ := by
    rw [show b₀ j₁ = lift ((bp.prod bq) (.inl ())) from rfl,act]
    simp [bp]
  have dval (j : Unit ⊕ Fin (Module.finrank K l.ker)) :
      l (b₀ j) = if j=j₁ then 1 else 0 := by
    change l (lift ((bp.prod bq) j)) = _
    rw [left]
    rcases j with a|b <;> simp [bp,j₁]
  have dim1 := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  have dim2 := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let ids : (Unit ⊕ Fin (Module.finrank K l.ker)) ≃ Fin (Module.finrank K V - 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  refine ⟨b₀.reindex ids,ids j₁,?_ ,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,zval]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (b₀ i) = _
    simpa only [Equiv.apply_eq_iff_eq] using dval i

/-- A nonzero restriction of a scalar test cuts the relation space by
exactly one dimension. -/
theorem tilted_cut_dimension {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (R : Submodule K W) [FiniteDimensional K R] (f : W →ₗ[K] K)
    (nonzero : ∃ w ∈ R, f w ≠ 0) :
    Module.finrank K (R ⊓ f.ker : Submodule K W) + 1 = Module.finrank K R := by
  let g := f.comp R.subtype
  have hg : g≠0 := by
    rintro eq
    obtain ⟨w,hw,hn⟩ := nonzero
    exact hn (LinearMap.congr_fun eq ⟨w,hw⟩)
  let incl : g.ker →ₗ[K] (R ⊓ f.ker : Submodule K W) :=
    (R.subtype.comp g.ker.subtype).codRestrict _ (fun x => ⟨x.val.property,x.property⟩)
  have inj : Function.Injective incl := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : (R ⊓ f.ker : Submodule K W) => (q : W)) eq
  have sur : Function.Surjective incl := fun w => ⟨⟨⟨w.val,w.property.1⟩,w.property.2⟩,Subtype.ext rfl⟩
  have dims := (LinearEquiv.ofBijective incl ⟨inj,sur⟩).finrank_eq
  rw [← dims]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hg

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A surviving relation is exactly in the kernel of the divided-evaluation
functional on the original relation space. One nonzero witness therefore
certifies a drop of exactly one dimension. -/
theorem tilted_relation_rank_step {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [Fintype T] (h ell : V →ₗ[K] K) (hh : h≠0) (u : U) (z : V) (y : T → V)
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (witness : ∃ v, ∑ t, F v t u z*ell (y t)/h (y t) ≠ 0) :
    let row (v : D) (t : T) :=
      (-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h
    ∃ R : Submodule K D, (∀ v, v∈R ↔ ∑ t, row v t=0) ∧
      Module.finrank K R + 1 = Module.finrank K D := by
  intro row
  let L : D →ₗ[K] K := {
    toFun := fun v => ∑ t, F v t u z*ell (y t)/h (y t)
    map_add' := by
      intro v w
      simp only [map_add,Pi.add_apply,LinearMap.add_apply,add_mul,add_div,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
        ← Finset.mul_sum,div_eq_mul_inv,mul_assoc] }
  have hL : L≠0 := by
    intro zero
    obtain ⟨v,hv⟩ := witness
    exact hv (LinearMap.congr_fun zero v)
  refine ⟨L.ker,?_,Module.Dual.finrank_ker_add_one_of_ne_zero hL⟩
  intro v
  have eq := tilted_unweighted_iff h ell hh u z y (F v) (row v) (fun _ => rfl)
  constructor
  · intro hv
    exact (eq.mpr ⟨old v,LinearMap.mem_ker.mp hv⟩).2
  · intro hv
    exact LinearMap.mem_ker.mpr (eq.mp ⟨old v,hv⟩).2

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- Vanishing on both summands is equivalent to vanishing of a weighted
sum of the enlarged bilinear forms themselves. -/
theorem tilted_sum_forms {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (F : T → U →ₗ[K] (V →ₗ[K] K))
    (g : T → V →ₗ[K] K) (w : T → K) (split : ∀ t p, H t p = F t p.1 + p.2 • g t) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0 := by
  have parts (p : U × K) : (∑ t, w t • H t) p = (∑ t, w t • F t) p.1 + p.2 • ∑ t, w t • g t := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,split,smul_add,Finset.sum_add_distrib,
      Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  constructor
  · intro zero
    refine ⟨LinearMap.ext fun u => ?_,?_⟩
    · simpa only [zero,LinearMap.zero_apply,zero_smul,add_zero] using (parts (u,0)).symm
    · simpa only [zero,LinearMap.zero_apply,map_zero,one_smul,zero_add] using (parts (0,1)).symm
  · rintro ⟨old,last⟩
    exact LinearMap.ext fun p => by simp [parts,old,last]

/-- A linear relation among the enlarged normals is exactly an old
relation satisfying the one divided-evaluation equation. -/
theorem tilted_lifted_relation_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h≠0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K)
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (w : T → K)
    (split : ∀ t p, H t p=F t p.1 + p.2 • g t)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t)=0 ∧
      ∑ t, w t*(F t u z*ell (y t)/h (y t))=0 :=
  (tilted_sum_forms H F g w split).trans (tilted_relations_iff h ell hh u z y F g w row)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.Poles

open Polynomial

/-- A pole appearing in exactly one term prevents a reciprocal combination
from vanishing at every common regular evaluation point. -/
theorem reciprocal_polynomials {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (d : I → K[X]) (v : I → K) (p : I) (t₀ : K) (vp : v p ≠ 0)
    (regular : ∀ i, d i ≠ 0) (pole : (d p).eval t₀=0)
    (other : ∀ i, i ≠ p → (d i).eval t₀ ≠ 0) :
    ∃ t : K, (∀ i, (d i).eval t ≠ 0) ∧ (∑ i, v i/(d i).eval t) ≠ 0 := by
  classical
  let N : K[X] := ∑ i, C (v i) * ∏ j ∈ Finset.univ.erase i, d j
  have evalN (t : K) : N.eval t = ∑ i, v i * ∏ j ∈ Finset.univ.erase i, (d j).eval t := by
    simp only [N,eval_finsetSum,eval_mul,eval_C,eval_prod]
  have atPole : N.eval t₀ = v p * ∏ j ∈ Finset.univ.erase p, (d j).eval t₀ := by
    rw [evalN, Finset.sum_eq_single p]
    · intro i _ hi
      have mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ p⟩
      rw [Finset.prod_eq_zero mem pole,mul_zero]
    · simp
  have survives : N.eval t₀ ≠ 0 := by
    rw [atPole]
    exact mul_ne_zero vp (Finset.prod_ne_zero_iff.mpr fun j hj => other j (Finset.ne_of_mem_erase hj))
  have num : N ≠ 0 := fun zero => survives (by rw [zero,eval_zero])
  have joint : N*(∏ i,d i) ≠ 0 := mul_ne_zero num (Finset.prod_ne_zero_iff.mpr fun i _ => regular i)
  obtain ⟨t,ht⟩ : ∃ t : K, (N*(∏ i,d i)).eval t ≠ 0 := by
    by_contra! vanishes
    exact joint (Polynomial.funext fun u => by rw [vanishes u,eval_zero])
  rw [eval_mul,eval_prod] at ht
  have nz (i : I) : (d i).eval t ≠ 0 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2 i (Finset.mem_univ i)
  refine ⟨t,nz,?_⟩
  have clear : N.eval t = (∑ i, v i/(d i).eval t) * (∏ j, (d j).eval t) := by
    rw [evalN,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let E := ∏ j ∈ Finset.univ.erase i, (d j).eval t
    have product : E*(d i).eval t = ∏ j, (d j).eval t :=
      Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
    rw [← product]
    change v i*E = v i/(d i).eval t*(E*(d i).eval t)
    calc
      _ = (v i/(d i).eval t*(d i).eval t)*E := by rw [div_mul_cancel₀ _ (nz i)]
      _ = _ := by ring
  intro zero
  exact (mul_ne_zero_iff.mp ht).1 (by rw [clear,zero,zero_mul])

/-- Along `a+t*b`, only the slope of the marked denominator must be nonzero. -/
theorem reciprocal_on_line {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (a b v : I → K) (p : I) (vp : v p ≠ 0) (pole : a p=0)
    (other : ∀ i, i≠p → a i≠0) (slope : b p≠0) :
    ∃ t : K, (∀ i, a i+t*b i≠0) ∧ (∑ i, v i/(a i+t*b i))≠0 := by
  let d (i : I) : K[X] := C (a i)+X*C (b i)
  have ev (i : I) (t : K) : (d i).eval t = a i+t*b i := by
    simp only [d,eval_add,eval_mul,eval_X,eval_C]
  have regular (i : I) : d i ≠ 0 := by
    intro zero
    by_cases eq : i=p
    · subst i
      apply slope
      have atOne := ev p 1
      simpa only [zero,eval_zero,pole,one_mul,zero_add] using atOne.symm
    · apply other i eq
      have atZero := ev i 0
      simpa only [zero,eval_zero,zero_mul,add_zero] using atZero.symm
  obtain ⟨t,ht,nonzero⟩ := reciprocal_polynomials d v p 0 vp regular
    (by simpa only [ev,zero_mul,add_zero] using pole)
    (fun i hi => by simpa only [ev,zero_mul,add_zero] using other i hi)
  exact ⟨t,fun i => by simpa only [ev] using ht i, by simpa only [ev] using nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

private lemma quotient_form {K E J : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Finite J] (W : Submodule K E) (y : J → E) (off : ∀ j, y j ∉ W) :
    ∃ f : Dual K E, W ≤ f.ker ∧ ∀ j, f (y j) ≠ 0 := by
  have nz (j : J) : W.mkQ (y j) ≠ 0 := fun h => off j ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun j => W.mkQ (y j)) nz
  refine ⟨g.comp W.mkQ,?_,hg⟩
  intro w hw
  change g (W.mkQ w)=0
  rw [show W.mkQ w=0 from (Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]

/-- In the annihilator of `W`, the reciprocal sum has a nonzero value
if the marked line at `p` is distinct from all the others in the quotient. -/
theorem reciprocal_on_annihilator {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (W : Submodule K E) (y : I → E) (v : I → K) (p : I)
    (vp : v p ≠ 0) (off : ∀ i, y i ∉ W)
    (apart : ∀ i, i≠p → y i ∉ W ⊔ Submodule.span K {y p}) :
    ∃ f : Dual K E, W ≤ f.ker ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  classical
  let U := W ⊔ Submodule.span K {y p}
  obtain ⟨f₀,ker₀,off₀⟩ := quotient_form U (fun i : {i : I // i≠p} => y i.val)
    (fun i => apart i.val i.property)
  obtain ⟨f₁,ker₁,off₁⟩ := quotient_form W y off
  have pole : f₀ (y p)=0 := ker₀ ((show Submodule.span K {y p} ≤ U from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨t,regular,nonzero⟩ := reciprocal_on_line (fun i => f₀ (y i)) (fun i => f₁ (y i)) v p vp
    pole (fun i hi => off₀ ⟨i,hi⟩) (off₁ p)
  refine ⟨f₀+t • f₁,?_,regular,nonzero⟩
  intro w hw
  change f₀ w+t*f₁ w=0
  rw [show f₀ w=0 from ker₀ ((show W ≤ U from le_sup_left) hw),show f₁ w=0 from ker₁ hw,mul_zero,add_zero]

/-- A reciprocal witness annihilating the given vector `z`. -/
theorem reciprocal_at_z {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (v : I → K) (p : I) (vp : v p ≠ 0)
    (off : ∀ i, y i ∉ Submodule.span K {z})
    (apart : ∀ i, i≠p → y i ∉ Submodule.span K {z,y p}) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  have sep (i : I) (hi : i≠p) : y i ∉ Submodule.span K {z} ⊔ Submodule.span K {y p} := by
    rw [← Submodule.span_insert]
    exact apart i hi
  obtain ⟨f,hf,regular,nonzero⟩ := reciprocal_on_annihilator (Submodule.span K {z}) y v p vp off sep
  exact ⟨f,hf (Submodule.subset_span (Set.mem_singleton _)),regular,nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

/-- In dimension at least three, a single vector avoids an additional
proper subspace and every plane spanned by two marked vectors. -/
theorem exists_outside_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Finite I] (dim : 3 ≤ finrank K E)
    (y : I → E) (bad : Submodule K E) (proper : bad≠⊤) :
    ∃ z : E, z ∉ bad ∧ ∀ i j, z ∉ Submodule.span K {y i,y j} := by
  classical
  let avoid : Unit ⊕ (I × I) → Submodule K E := Sum.elim (fun _ => bad)
    (fun t => Submodule.span K {y t.1,y t.2})
  have small (t : Unit ⊕ (I × I)) : avoid t ≠ ⊤ := by
    rcases t with u | ⟨i,j⟩
    · exact proper
    · apply (span_lt_top_of_card_lt_finrank (s:={y i,y j}) ?_).ne
      have two : ({y i,y j} : Set E).toFinset.card ≤ 2 := by
        rw [Set.toFinset_insert,Set.toFinset_singleton]
        exact Finset.card_le_two
      omega
  obtain ⟨z,away⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid small
  exact ⟨z,away (.inl ()),fun i j => away (.inr (i,j))⟩

/-- Avoiding the spans of pairs preserves all the distinct nonzero marked
lines after projection modulo the prescribed vector `z`. -/
theorem projected_lines {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) :
    (∀ i, y i ∉ Submodule.span K {z}) ∧ (∀ i p, i≠p → y i ∉ Submodule.span K {z,y p}) := by
  have off (i : I) : y i ∉ Submodule.span K {z} := by
    intro mem
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp mem
    by_cases zero : a=0
    · exact nonzero i (by simpa only [zero,zero_smul] using eq.symm)
    · apply planes i i
      apply (Submodule.smul_mem_iff _ zero).mp
      rw [eq]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have apart (i p : I) (hi : i≠p) : y i ∉ Submodule.span K {z,y p} := by
    intro mem
    obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp mem
    by_cases zero : a=0
    · apply distinct i p hi
      exact Submodule.mem_span_singleton.mpr ⟨b,by simpa only [zero,zero_smul,zero_add] using eq⟩
    · let W := Submodule.span K {y i,y p}
      have first : y i ∈ W := Submodule.subset_span (Set.mem_insert _ _)
      have last : y p ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have az : a • z = y i-b • y p := eq_sub_of_add_eq eq
      have inside : a • z ∈ W := az ▸ W.sub_mem first (W.smul_mem b last)
      exact planes i p ((W.smul_mem_iff zero).mp inside)
  exact ⟨off,apart⟩

/-- Every nonzero array can be detected with a functional annihilating a
previously chosen `z` outside the pair spans. -/
theorem reciprocal_of_avoids_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) (v : I → K) (hv : v≠0) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  obtain ⟨off,apart⟩ := projected_lines z y nonzero distinct planes
  obtain ⟨p,vp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! all
    exact hv (funext all)
  exact reciprocal_at_z z y v p vp off (fun i hi => apart i p hi)

/-- The same `z` works for every nonzero coefficient array. The annihilating
functional may depend on that array. -/
theorem exists_z_reciprocal {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype I] (dim : 3 ≤ finrank K E)
    (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j}) (bad : Submodule K E) (proper : bad≠⊤) :
    ∃ z : E, z ∉ bad ∧ (∀ i j, z ∉ Submodule.span K {y i,y j}) ∧
      ∀ v : I → K, v≠0 → ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  obtain ⟨z,safe,planes⟩ := exists_outside_pairs dim y bad proper
  exact ⟨z,safe,planes,reciprocal_of_avoids_pairs z y nonzero distinct planes⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.TwoPlanes

/-- A nonzero tuple of bilinear forms is detected by a one-row tilt that
is transverse to every old marked right line. -/
theorem exists_tilt_detecting {K U V T : Type*} [Field K] [Infinite K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (nonzero : F≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧ (∑ t, F t u z * ell (y t)/h (y t))≠0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, F p ≠ 0 := by
    by_contra! none
    exact nonzero (funext none)
  obtain ⟨u,hu⟩ : ∃ u, F p u ≠ 0 := by
    by_contra! none
    exact hp (LinearMap.ext fun u => none u)
  have proper : (F p u).ker≠⊤ := fun eq => hu (LinearMap.ker_eq_top.mp eq)
  obtain ⟨z,hz,planes⟩ := CriticalLastSlice.Poles.exists_outside_pairs dim y (F p u).ker proper
  have value : F p u z≠0 := fun eq => hz (LinearMap.mem_ker.mpr eq)
  have zne : z≠0 := fun eq => value (by rw [eq,map_zero])
  let two : Fin 2 → V := ![z,y p]
  have exclude (i : Fin 2) : two i ≠ 0 := by
    fin_cases i
    · exact zne
    · exact nz p
  obtain ⟨w,hw⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) two exclude
  have wz : w z≠0 := hw 0
  have wp : w (y p)≠0 := hw 1
  let ell := (w z)⁻¹ • w
  have unit : ell z=1 := inv_mul_cancel₀ wz
  have ellp : ell (y p)≠0 := mul_ne_zero (inv_ne_zero wz) wp
  let coeff (t : T) := F t u z * ell (y t)
  have not_all : coeff≠0 := fun eq => mul_ne_zero value ellp (congrFun eq p)
  obtain ⟨h,ker,transverse,detected⟩ :=
    CriticalLastSlice.Poles.reciprocal_of_avoids_pairs z y nz apart planes coeff not_all
  have hn : h≠0 := fun eq => transverse p (by rw [eq,LinearMap.zero_apply])
  exact ⟨u,z,h,ell,hn,ker,unit,transverse,detected⟩

/-- Select the tilt, construct its dim(V)−1 new right basis vectors, and
identify the surviving parameters of the old relation space. -/
theorem exists_tilt_decreasing {K U V T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (active : ∃ v, F v≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧
      (∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker)
         (j₀ : Fin (Module.finrank K V - 1)),
         (B j₀ : V)=z ∧ ∀ j, ell (B j : V)=if j=j₀ then 1 else 0) ∧
      ∃ R : Submodule K D, (∀ v, v ∈ R ↔
        (∑ t, ((-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h))=0) ∧
        Module.finrank K R + 1 = Module.finrank K D := by
  obtain ⟨v,hv⟩ := active
  obtain ⟨u,z,h,ell,hh,hz,unit,transverse,witness⟩ := exists_tilt_detecting dim y nz apart (F v) hv
  obtain ⟨B,j₀,first,other⟩ := tilted_adapted_basis h ell hh z hz unit
  obtain ⟨R,survives,count⟩ := tilted_relation_rank_step h ell hh u z y F old ⟨v,witness⟩
  exact ⟨u,z,h,ell,hh,hz,unit,transverse,⟨B,j₀,first,other⟩,R,survives,count⟩

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- Varying the old normal tuple linearly varies its canonical tilted
extension. Restriction to the old coordinates recovers the original map. -/
theorem tilted_linear_lift {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (h ell : V →ₗ[K] K) (u : U) (z : V) (y : T → V) :
    let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y t)/h (y t)) • h
    ∃ H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)), Function.Injective H ∧
      ∀ d t p, H d t p = F d t p.1 + p.2 • row d t := by
  intro row
  choose L act using fun (d : D) (t : T) => tilted_form_exists (F d t) (row d t)
  let H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)) := {
    toFun := L
    map_add' := by
      intro a b
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (a+b) t p v = L a t p v + L b t p v
      rw [act,act,act]
      simp only [row,map_add,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring
    map_smul' := by
      intro c a
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (c • a) t p v = c * L a t p v
      rw [act,act]
      simp only [row,map_smul,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring }
  refine ⟨H,?_,act⟩
  intro a b eq
  apply inj
  funext t
  apply LinearMap.ext
  intro x
  have result := congrArg (fun W : T → (U × K) →ₗ[K] (V →ₗ[K] K) => W t (x,0)) eq
  change L a t (x,0) = L b t (x,0) at result
  simpa only [act,zero_smul,add_zero] using result

/-- A convenient version of the normal test for the genuine enlarged
bilinear form rather than its two coordinate evaluations. -/
theorem tilted_actual_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
    (L : (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ p, L p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    ((∀ i, L (X i) (Y i) = 0) ∧ (∀ p, L p (y t) = 0) ∧ (∀ v, L (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  simpa only [split,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using
    tilted_normal_iff x y t h ell B j₀ dual hy u F g

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- The row lift with the exact new sample set. The range of the
returned injective map is precisely the new space of relations. -/
theorem tilted_iterable_step {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f)
    (active : ∃ d, F d≠0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R + 1 = Module.finrank K D ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  have old d := (complete (F d)).mpr ⟨d,rfl⟩
  obtain ⟨u,z,h,ell,_,_,_,hy,⟨B,j₀,hz,dual⟩,R,survives,count⟩ :=
    exists_tilt_decreasing dim (fun t => y (mark t)) nz apart F (fun d => (old d).2.2.2) active
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K :=
    Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y (mark t))/h (y (mark t))) • h
  obtain ⟨H,hH,lift⟩ := tilted_linear_lift F inj h ell u z (fun t => y (mark t))
  have lift' (d : D) (t : T) (p : U × K) : H d t p = F d t p.1 + p.2 • row d t := lift d t p
  have norms (t : T) (f : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
      (G : (U × K) →ₗ[K] (V →ₗ[K] K)) (sp : ∀ p, G p=f p.1+p.2 • g) :
      ((∀ i, G (X i) (Y i)=0) ∧ (∀ p, G p (y (mark t))=0) ∧ (∀ v, G (x (mark t),0) v=0)) ↔
        (∀ i, f (x i) (y i)=0) ∧ (∀ p, f p (y (mark t))=0) ∧ (∀ v, f (x (mark t)) v=0) ∧
        g=(-(f u z)) • ell + (f u z*ell (y (mark t))/h (y (mark t))) • h := by
    simpa only [X,Y,hz] using tilted_actual_normal_iff x y (mark t) h ell B j₀ dual (hy t) u f g G sp
  refine ⟨X,Y,R,H.comp R.subtype,fun _ => rfl,fun _ => rfl,count,hH.comp Subtype.val_injective,?_⟩
  intro G
  constructor
  · rintro ⟨points,left,right,total⟩
    let f (t : T) := (G t).comp (LinearMap.inl K U K)
    let g (t : T) := G t (0,1)
    have sp (t : T) (p : U × K) : G t p = f t p.1+p.2 • g t :=
      tilted_form_decompose (G t) p.1 p.2
    have facts (t : T) := (norms t (f t) (g t) (G t) (sp t)).mp ⟨points t,left t,right t⟩
    have splitSum : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
      simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
    obtain ⟨d,hd⟩ := (complete f).mp
      ⟨fun t => (facts t).1,fun t => (facts t).2.1,fun t => (facts t).2.2.1,splitSum.1⟩
    have hg (t : T) : g t=row d t := by
      dsimp only [row]
      rw [hd]
      exact (facts t).2.2.2
    have hr : d ∈ R := (survives d).mpr (by simpa only [← show (fun t => row d t) = g from funext (fun t => (hg t).symm)] using splitSum.2)
    refine ⟨⟨d,hr⟩,?_⟩
    funext t
    apply LinearMap.ext
    intro p
    change H d t p=G t p
    rw [lift',sp,hd,hg]
  · rintro ⟨d,rfl⟩
    have good := old d.val
    have fs (t : T) := (norms t (F d.val t) (row d.val t) (H d.val t) (lift' d.val t)).mpr
      ⟨good.1 t,good.2.1 t,good.2.2.1 t,rfl⟩
    refine ⟨fun t => (fs t).1,fun t => (fs t).2.1,fun t => (fs t).2.2,?_⟩
    change (∑ t, H d.val t)=0
    have both : (∑ t, F d.val t)=0 ∧ (∑ t, row d.val t)=0 := ⟨good.2.2.2,(survives d.val).mp d.property⟩
    simpa only [one_smul] using (tilted_sum_forms (H d.val) (F d.val) (row d.val) (fun _ => 1) (lift' d.val)).mpr
      (by simpa only [one_smul] using both)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A direct collection of marked normals stays direct after adjoining one
un-tilted row and a basis of a hyperplane transverse to every marked right
vector. This allows padding after the relation dimension reaches zero. -/
theorem tilted_padding_zero {K U V I T : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I) (nz : ∀ t, y (mark t)≠0)
    (direct : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      (∀ t i, f t (x i) (y i)=0) → (∀ t p, f t p (y (mark t))=0) →
      (∀ t v, f t (x (mark t)) v=0) → (∑ t, f t)=0 → f=0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        (∀ t i, G t (X i) (Y i)=0) → (∀ t p, G t p (Y (.inl (mark t)))=0) →
        (∀ t v, G t (X (.inl (mark t))) v=0) → (∑ t, G t)=0 → G=0 := by
  classical
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨p,hp⟩ := exists_ne (0 : V)
  let pts : Option T → V := fun j => j.elim p (fun t => y (mark t))
  have unique (j : Option T) : pts j ≠ 0 := by cases j with | none => exact hp | some t => exact nz t
  obtain ⟨h,all⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) pts unique
  have hh : h ≠ 0 := fun zero => all .none (by rw [zero,LinearMap.zero_apply])
  have regular (t : T) : h (y (mark t))≠0 := all (.some t)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let B := (Module.finBasis K h.ker).reindex (finCongr (show Module.finrank K h.ker = Module.finrank K V-1 by omega))
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K := Sum.elim (fun i => (x i,0)) (fun _ => (0,1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  refine ⟨X,Y,fun _ => rfl,fun _ => rfl,?_⟩
  intro G products left right total
  let f (t : T) := (G t).comp (LinearMap.inl K U K)
  let g (t : T) := G t (0,1)
  have sp (t : T) (p : U × K) : G t p = f t p.1 + p.2 • g t := tilted_form_decompose (G t) p.1 p.2
  have both : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
    simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
  have hf := direct f (fun t i => products t (.inl i)) (fun t p => left t (p,0))
    (fun t v => right t v) both.1
  have hg (t : T) : g t=0 := by
    have eq := (tilted_row_iff h h (g t) B (y (mark t)) (regular t) 0).mp
      ⟨left t (0,1),fun j => by simpa only [neg_zero,zero_mul,g,X,Y,Sum.elim_inr] using products t (.inr j)⟩
    simpa only [neg_zero,zero_smul,zero_mul,zero_div,add_zero] using eq
  funext t
  apply LinearMap.ext
  intro p
  rw [sp,hg,hf]
  simp

/-- A row may always be added. At positive relation dimension it removes
one dimension; at zero it preserves directness. -/
theorem tilted_iterable_step_any {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R = Module.finrank K D - 1 ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  by_cases active : ∃ d, F d≠0
  · obtain ⟨X,Y,R,H,hx,hy,rank,inj',complete'⟩ := tilted_iterable_step dim x y mark nz apart F inj complete active
    exact ⟨X,Y,R,H,hx,hy,by omega,inj',complete'⟩
  push Not at active
  have : Subsingleton D := ⟨fun i j => inj ((active i).trans (active j).symm)⟩
  have oldzero (f : T → U →ₗ[K] (V →ₗ[K] K)) (points : ∀ t i, f t (x i) (y i)=0)
      (left : ∀ t p, f t p (y (mark t))=0) (right : ∀ t v, f t (x (mark t)) v=0)
      (sum : (∑ t, f t)=0) : f=0 := by
    obtain ⟨d,hd⟩ := (complete f).mp ⟨points,left,right,sum⟩
    exact hd.symm.trans (active d)
  obtain ⟨X,Y,hx,hy,none⟩ := tilted_padding_zero dim x y mark nz oldzero
  refine ⟨X,Y,⊥,0,hx,hy,?_,fun a b _ => Subsingleton.elim a b,?_⟩
  · simp only [Module.finrank_zero_of_subsingleton,Nat.zero_sub]
  · intro G
    constructor
    · rintro ⟨pts,lr,rr,ss⟩
      exact ⟨0,(none G pts lr rr ss).symm⟩
    · rintro ⟨d,rfl⟩
      simp

end CriticalLastSlice.TwoPlanes

namespace CriticalExtreme

/-- The coordinate array of a bilinear form and the form evaluate identically
on arbitrary vectors in the two finite coordinate spaces. -/
theorem coordinate_form {A B : Type*} [Fintype A] [Fintype B] :
    ∃ E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)),
      ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij := by
  classical
  let curry : (A×B→ℂ) ≃ₗ[ℂ] Matrix A B ℂ :=
    { toFun := fun H => Matrix.of fun i j => H (i,j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun H => funext (fun ⟨_,_⟩ => rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E := curry.trans (Matrix.toLinearMap₂' ℂ (S₁:=ℂ) (S₂:=ℂ))
  refine ⟨E,?_⟩
  intro H x y
  change Matrix.toLinearMap₂' ℂ (curry H) x y=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [smul_eq_mul,mul_assoc]
  rfl

/-- The raw sample, left, right and total constraints are exactly the
four bilinear-form relations used in the iterable tilt. -/
theorem coordinate_relations {A B T I : Type*} [Fintype A] [Fintype B] [Fintype T]
    (E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)))
    (eval : ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij)
    (x : I→A→ℂ) (y : I→B→ℂ) (first : T→I) (H : T→A×B→ℂ) :
    ((∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) ∧
     (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) ∧
     (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) ∧ (∑ t,H t)=0) ↔
    ((∀ t s,E (H t) (x s) (y s)=0) ∧
     (∀ t p,E (H t) p (y (first t))=0) ∧
     (∀ t v,E (H t) (x (first t)) v=0) ∧ (∑ t,E (H t))=0) := by
  classical
  have rowEval (t : T) (p : A→ℂ) :
      E (H t) p (y (first t))=∑ i,p i*(∑ j,y (first t) j*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have colEval (t : T) (v : B→ℂ) :
      E (H t) (x (first t)) v=∑ j,v j*(∑ i,x (first t) i*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc,mul_left_comm]
  constructor
  · rintro ⟨prod,row,col,tot⟩
    exact ⟨fun t s => (eval _ _ _).trans (prod t s),
      (fun t p => by rw [rowEval];simp [row]),(fun t v => by rw [colEval];simp [col]),
      (by rw [← map_sum,tot,map_zero])⟩
  · rintro ⟨prod,row,col,tot⟩
    refine ⟨fun t s => (eval _ _ _).symm.trans (prod t s),?_,?_,?_⟩
    · intro t i
      have z := row t (Pi.single i 1)
      rw [rowEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · intro t j
      have z := col t (Pi.single j 1)
      rw [colEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · apply E.injective
      simpa only [map_sum,map_zero] using tot

end CriticalExtreme

namespace CriticalExtreme

/-- A space of old relations of dimension at most one has an independent
tilted marking after the dimension drop. -/
private theorem tilt_small_space {U V I T D : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] [Fintype T] (dim : 3≤Module.finrank ℂ V)
    (x : I→U) (y : I→V) (first : T→I) (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))) (inj : Function.Injective F)
    (rank : Module.finrank ℂ D≤1)
    (complete : ∀ f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
       (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d,F d=f) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  obtain ⟨X,Y,R,H,hx,hy,count,_,exactR⟩ := CriticalLastSlice.TwoPlanes.tilted_iterable_step_any
    dim x y first nz apart F inj complete
  have r0 : Module.finrank ℂ R=0 := by omega
  have trivialR : Subsingleton R := (Module.finrank_zero_iff (R:=ℂ) (M:=↥R)).mp r0
  refine ⟨X,Y,hx,hy,?_⟩
  intro G p l r s
  obtain ⟨d,e⟩ := (exactR G).mp ⟨p,l,r,s⟩
  rw [← e,show d=0 from @Subsingleton.elim R trivialR d 0,map_zero]

/-- A scalar observation that detects all old relations bounds their
dimension by one. The iterable tilt therefore gives directness after one
row increase, including when the old family was already direct. -/
theorem tilt_of_pinned_relation {U V I T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Fintype T]
    (dim : 3 ≤ Module.finrank ℂ V) (x : I→U) (y : I→V) (first : T→I)
    (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (pin : (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ)
    (detect : ∀ F : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      (∀ t i,F t (x i) (y i)=0) → (∀ t p,F t p (y (first t))=0) →
      (∀ t v,F t (x (first t)) v=0) → (∑ t,F t)=0 → pin F=0 → F=0) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  classical
  let D : Submodule ℂ (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) :=
    { carrier := {F | (∀ t i,F t (x i) (y i)=0) ∧ (∀ t p,F t p (y (first t))=0) ∧
          (∀ t v,F t (x (first t)) v=0) ∧ (∑ t,F t)=0}
      zero_mem' := by simp
      add_mem' := by
        rintro f g ⟨fp,fl,fr,fs⟩ ⟨gp,gl,gr,gs⟩
        exact ⟨(fun t i => by change f t (x i) (y i)+g t (x i) (y i)=0; rw [fp,gp,add_zero]),
          (fun t p => by change f t p (y (first t))+g t p (y (first t))=0;rw [fl,gl,add_zero]),
          (fun t v => by change f t (x (first t)) v+g t (x (first t)) v=0;rw [fr,gr,add_zero]),
          (by change (∑ t,(f t+g t))=0; rw [Finset.sum_add_distrib,fs,gs,add_zero])⟩
      smul_mem' := by
        rintro c f ⟨fp,fl,fr,fs⟩
        exact ⟨(fun t i => by change c*(f t (x i) (y i))=0;rw [fp,mul_zero]),
          (fun t p => by change c*(f t p (y (first t)))=0;rw [fl,mul_zero]),
          (fun t v => by change c*(f t (x (first t)) v)=0;rw [fr,mul_zero]),
          (by change (∑ t,c • f t)=0; rw [← Finset.smul_sum,fs,smul_zero])⟩ }
  have inj : Function.Injective (pin.comp D.subtype) := by
    intro f g eq
    change pin f.val=pin g.val at eq
    have z : pin (f-g).val=0 := by change pin (f.val-g.val)=0;rw [map_sub,eq,sub_self]
    obtain ⟨p,l,r,s⟩ := (f-g).property
    have dz : f-g=0 := Subtype.ext (detect (f-g).val p l r s z)
    exact sub_eq_zero.mp dz
  have small : Module.finrank ℂ D ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective inj
  have complete (f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) : ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
      (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d : D,D.subtype d=f :=
    ⟨fun hf => ⟨⟨f,hf⟩,rfl⟩,fun ⟨d,e⟩ => e ▸ d.property⟩
  have into : Function.Injective D.subtype := fun _ _ e => Subtype.ext e
  exact tilt_small_space (D:=↥D) dim x y first nz apart D.subtype into small complete

end CriticalExtreme

namespace CriticalExtreme

/-- A scalar pin on the old (a−1)-by-a coordinates gives a square batch
of 2a−1 marks on (a−1)² samples. The marked first factors stay separated. -/
theorem square_of_pinned (a : ℕ) (ha : 5≤a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∀ first : Fin m ↪ Fin p, ∀ x : Fin p→Fin (a-1)→ℂ, ∀ y : Fin p→Fin a→ℂ,
    ∀ t₀ : Fin m, ∀ ij₀ : Fin (a-1) × Fin a,
      (∀ t,x (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) →
      (∀ t,y (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,y (first t)≠c • y (first s)) →
      (∀ H : Fin m→Fin (a-1) × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H t₀ ij₀=0 → H=0) →
      ∃ newMark : Fin m ↪ Fin ((a-1)*(a-1)), ∃ X : Fin ((a-1)*(a-1))→Fin a→ℂ,
      ∃ Y : Fin ((a-1)*(a-1))→Fin a→ℂ,
        (∀ H : Fin m→Fin a × Fin a→ℂ,
          (∀ t s,(∑ ij,(X s ij.1*Y s ij.2)*H t ij)=0) →
          (∀ t i,(∑ j,Y (newMark t) j*H t (i,j))=0) →
          (∀ t j,(∑ i,X (newMark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
        (∀ t,X (newMark t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,X (newMark t)≠c • X (newMark s)) := by
  classical
  intro p m first x y t₀ ij₀ xnz xsep ynz ysep pinned
  let U := Fin (a-1)→ℂ
  let V := Fin a→ℂ
  obtain ⟨E,ev⟩ := coordinate_form (A:=Fin (a-1)) (B:=Fin a)
  let pin : (Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ :=
    (LinearMap.proj ij₀).comp (E.symm.toLinearMap.comp (LinearMap.proj t₀))
  have detects (f : Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) (pts : ∀ t i,f t (x i) (y i)=0)
      (lr : ∀ t p,f t p (y (first t))=0) (rr : ∀ t v,f t (x (first t)) v=0)
      (total : (∑ t,f t)=0) (zero : pin f=0) : f=0 := by
    let H (t : Fin m) := E.symm (f t)
    obtain ⟨outer,row,col,sum⟩ := (coordinate_relations E ev x y first H).mpr (by
      simpa only [H,E.apply_symm_apply] using And.intro pts (And.intro lr (And.intro rr total)))
    have all := pinned H outer row col sum zero
    funext t
    change f t=0
    have hv := congrFun all t
    change E.symm (f t)=0 at hv
    exact E.symm.injective (hv.trans (map_zero _).symm)
  have rankV : Module.finrank ℂ V=a := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have apart (t s : Fin m) (ne : t≠s) : y (first t)∉Submodule.span ℂ {y (first s)} := by
    intro member
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp member
    exact ysep t s ne c e.symm
  obtain ⟨X,Y,hx,_,direct⟩ := tilt_of_pinned_relation
    (by rw [rankV];omega) x y first ynz apart pin detects
  let S := Fin p ⊕ Fin (Module.finrank ℂ V-1)
  have size : p+(Module.finrank ℂ V-1)=(a-1)*(a-1) := by
    rw [rankV]
    dsimp only [p]
    have id := congrArg (fun t : ℕ => t*(a-1)) (show a-2+1=a-1 by omega)
    nlinarith only [id]
  let ep : S ≃ Fin ((a-1)*(a-1)) := finSumFinEquiv.trans (finCongr size)
  have dim : Module.finrank ℂ (U × ℂ)=a := by
    simp only [U,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
    omega
  let coord := ((Module.finBasis ℂ (U × ℂ)).reindex (finCongr dim)).equivFun
  let tag : Fin m ↪ Fin ((a-1)*(a-1)) := (first.trans Function.Embedding.inl).trans ep.toEmbedding
  let XX (s : Fin ((a-1)*(a-1))) := coord (X (ep.symm s))
  let YY (s : Fin ((a-1)*(a-1))) := Y (ep.symm s)
  have back (t : Fin m) : ep.symm (tag t)=Sum.inl (first t) := ep.symm_apply_apply _
  refine ⟨tag,XX,YY,?_,?_,?_⟩
  · intro H outer row col sum
    obtain ⟨N,evN⟩ := coordinate_form (A:=Fin a) (B:=Fin a)
    let f (t : Fin m) := N (H t)
    obtain ⟨fpt,fl,fr,ft⟩ := (coordinate_relations N evN XX YY tag H).mp ⟨outer,row,col,sum⟩
    let G (t : Fin m) := (f t).comp coord.toLinearMap
    have zero : G=0 := direct G (by
      intro t i
      simpa only [G,f,XX,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,ep.symm_apply_apply] using fpt t (ep i))
      (by
        intro t q
        simpa only [G,f,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fl t (coord q))
      (by
        intro t v
        simpa only [G,f,XX,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fr t v)
      (by
        apply LinearMap.ext
        intro q
        have z := congrArg (fun L : (Fin a→ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) => L (coord q)) ft
        simpa only [G,f,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.zero_apply] using z)
    funext t
    change H t=0
    apply N.injective
    rw [map_zero]
    apply LinearMap.ext
    intro p
    have v := congrArg (fun fs : Fin m → (U × ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) =>
      fs t (coord.symm p)) zero
    simpa only [G,f,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,
      Pi.zero_apply,LinearMap.zero_apply] using v
  · intro t h
    have pre : X (.inl (first t))=0 := coord.injective ((by simpa only [XX,back] using h : coord (X (.inl (first t)))=0).trans (map_zero _).symm)
    have hfst := congrArg Prod.fst pre
    exact xnz t (by simpa only [hx,Prod.fst_zero] using hfst)
  · intro t s ne c eq
    have pre : coord (X (.inl (first t)))=coord (c • X (.inl (first s))) := by
      simpa only [XX,back,map_smul] using eq
    have hpre := coord.injective pre
    rw [hx,hx] at hpre
    exact xsep t s ne c (congrArg Prod.fst hpre)

end CriticalExtreme

namespace CriticalExtreme

/-- Square batches of size 2a−1 with pairwise distinct marked row lines.
At a=4 use the explicit square witness; larger squares use a pinned tilt. -/
theorem separated_square (a : ℕ) (ha : 4≤a) :
    let m := 2*a-1
    let r := (a-1)*(a-1)
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin a→ℂ,
      (∀ H : Fin m→Fin a × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
      (∀ t,x (first t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) := by
  by_cases four : a=4
  · subst a
    exact four_square_marked
  have large : 5≤a := by omega
  obtain ⟨first,x,y,t₀,ij₀,xnz,xsep,ynz,ysep,pinned⟩ := pinned_core a large
  exact square_of_pinned a large first x y t₀ ij₀ xnz xsep ynz ysep pinned

/-- The extreme rectangle b=3a−2 attains the optimal batch size
(a+b)/2=2a−1 throughout the second normal level. -/
theorem extreme_marked_batch (a : ℕ) (ha : 4≤a) :
    let b := 3*a-2
    let m := 2*a-1
    let r := (a-1)*(b-1)-1
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ,
    ∀ H : Fin m→Fin a × Fin b→ℂ,
      (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
      (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨mark,x,y,old,nz,apart⟩ := separated_square a ha
  have noSpan (i j : Fin (2*a-1)) (ne : i≠j) : x (mark i)∉Submodule.span ℂ {x (mark j)} := by
    intro h
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
    exact apart i j ne c e.symm
  have done := CriticalLastSlice.TwoPlanes.Cross.split_marked (a:=a) (b:=a) (w:=2*a-2) (m:=2*a-1)
    (by omega) (by omega) (by omega) (by omega) mark x y old nz noSpan
  rwa [show a+(2*a-2)=3*a-2 by omega] at done

end CriticalExtreme

namespace CriticalDoubleTilt

/-- The sampled-product and two marked contraction equations for a normal matrix. -/
def Normal {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (H : Fin a × Fin b → ℂ) : Prop :=
  (∀ t, ∑ ij : Fin a × Fin b,(x t ij.1*y t ij.2)*H ij=0) ∧
    (∀ i, ∑ j,y s j*H (i,j)=0) ∧ (∀ j, ∑ i,x s i*H (i,j)=0)

/-- The normal matrices at the specified ordered marking sum directly. -/
def Direct {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (e : Fin k → Fin r) : Prop :=
  ∀ F : Fin k → Fin a × Fin b → ℂ, (∀ i, Normal x y (e i) (F i)) → (∑ i,F i)=0 → F=0

/-- The shared normal is determined by its two prescribed coordinate entries. -/
def Detect {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (uv : Fin 2 → Fin a × Fin b) : Prop :=
  ∀ H, Normal x y s H → (∀ i,H (uv i)=0) → H=0

/-- For paired relations a vanishing shared normal kills both direct batches.
This bounds the entire relation space by two and makes each exclusive
batch separately determine the relation. -/
theorem paired_relation_bounds {a b r k : ℕ} {D : Type*} [AddCommGroup D] [Module ℂ D]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) (uv : Fin 2 → Fin a × Fin b)
    (da : Direct x y (fun i => mark (.inl i))) (db : Direct x y (fun i => mark (.inr (.inl i))))
    (shared : Detect x y (mark (.inr (.inr ()))) uv)
    (F : D →ₗ[ℂ] ((Fin k ⊕ (Fin k ⊕ Unit)) → Fin a × Fin b → ℂ)) (inj : Function.Injective F)
    (normal : ∀ d t, Normal x y (mark t) (F d t))
    (left : ∀ d,(∑ i : Fin k,F d (.inl i))+F d (.inr (.inr ()))=0)
    (right : ∀ d,(∑ i : Fin k,F d (.inr (.inl i)))+F d (.inr (.inr ()))=0) :
    Module.finrank ℂ D≤2 ∧ (∀ d,(∀ i : Fin k,F d (.inl i)=0) → d=0) ∧
      (∀ d,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) := by
  classical
  have vanish (d : D) (zero : F d (.inr (.inr ()))=0) : d=0 := by
    have l := da (fun i => F d (.inl i)) (fun i => normal _ _) (by simpa only [zero,add_zero] using left d)
    have r := db (fun i => F d (.inr (.inl i))) (fun i => normal _ _) (by simpa only [zero,add_zero] using right d)
    apply inj
    rw [map_zero]
    funext t
    rcases t with i|i|u
    · exact congrFun l i
    · exact congrFun r i
    · cases u
      exact zero
  let readout : D →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi fun i =>
      (LinearMap.proj (uv i)).comp ((LinearMap.proj (.inr (.inr ()))).comp F)
  have hi : Function.Injective readout := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro d eq
    exact vanish d (shared _ (normal _ _) (fun i => congrFun eq i))
  refine ⟨by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi,?_,?_⟩
  · intro d l
    exact vanish d (by simpa only [l,Finset.sum_const_zero,zero_add] using left d)
  · intro d r
    exact vanish d (by simpa only [r,Finset.sum_const_zero,zero_add] using right d)

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- At one selected point, two fixed coordinate readings complete the
normal equations. Mark the top-left coordinate product and sample every
remaining interior cell except the two readout cells. -/
theorem grid_shared_specimen {a b r : ℕ} (s : Fin r) (level : r+1=a*b) :
    ∃ uv : Fin 2 → Fin (a+1) × Fin (b+1),
    ∃ x : Fin r → Fin (a+1) → ℂ, ∃ y : Fin r → Fin (b+1) → ℂ, Detect x y s uv := by
  classical
  let P := {t : Fin r // t≠s}
  have cP : Fintype.card P=r-1 := by
    change Fintype.card {t : Fin r // ¬ t=s}=r-1
    rw [Fintype.card_subtype_compl]
    simp
  have c : Fintype.card (P ⊕ Fin 2)=Fintype.card (Fin a × Fin b) := by
    rw [Fintype.card_sum,Fintype.card_prod,cP,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have := s.isLt
    omega
  let E : (P ⊕ Fin 2) ≃ (Fin a × Fin b) := Fintype.equivOfCardEq c
  let cell (u : P ⊕ Fin 2) := ((E u).1.succ,(E u).2.succ)
  let ij (t : Fin r) : Fin (a+1) × Fin (b+1) := if h : t=s then (0,0) else cell (.inl ⟨t,h⟩)
  let x (t : Fin r) : Fin (a+1) → ℂ := Pi.single (ij t).1 1
  let y (t : Fin r) : Fin (b+1) → ℂ := Pi.single (ij t).2 1
  refine ⟨fun q => cell (.inr q),x,y,?_⟩
  intro H normal missing
  have sampled (t : Fin r) : H (ij t)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite] using normal.1 t
  have top (j : Fin (b+1)) : H (0,j)=0 := by
    simpa [x,ij,Pi.single_apply,ite_mul] using normal.2.2 j
  have side (i : Fin (a+1)) : H (i,0)=0 := by
    simpa [y,ij,Pi.single_apply,ite_mul] using normal.2.1 i
  funext z
  obtain ⟨i,j⟩ := z
  change H (i,j)=0
  refine Fin.cases (top j) (fun i => ?_) i
  refine Fin.cases (side i.succ) (fun j => ?_) j
  obtain ⟨u,hu⟩ := E.surjective (i,j)
  cases u with
  | inl t =>
    have ht : ij t.val=cell (.inl t) := dif_neg t.property
    simpa only [ht,cell,hu] using sampled t.val
  | inr q => simpa only [cell,hu] using missing q

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open MvPolynomial

private abbrev Vars (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)
private abbrev XY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (i : Fin a) : ℂ := p (s,.inl i)
private abbrev YY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (j : Fin b) : ℂ := p (s,.inr j)
private abbrev DR (a b r k : ℕ) := (Fin k × (Fin r ⊕ (Fin a ⊕ Fin b))) ⊕ (Fin a × Fin b)
private abbrev DC (a b k : ℕ) := Fin k × (Fin a × Fin b)
private abbrev SR (a b r : ℕ) := Fin r ⊕ (Fin a ⊕ (Fin b ⊕ Fin 2))

private noncomputable def dm {a b r k : ℕ} (e : Fin k ↪ Fin r) :
    Matrix (DR a b r k) (DC a b k) (MvPolynomial (Vars a b r) ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)

private theorem dm_action {a b r k : ℕ} (e : Fin k ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((dm e).map (eval p)).mulVec) ↔ Direct (XY p) (YY p) e := by
  classical
  have h := LastSliceBatch.stack_injective_iff e (XY p) (YY p) ((dm e).map (eval p)) (by
    intro row col
    change eval p (dm e row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [dm,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [dm,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [dm,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [dm,he])
  rw [h]
  constructor
  · intro good F normals
    exact good F (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  · intro good F pr rows cols
    exact good F fun t => ⟨pr t,rows t,cols t⟩

private noncomputable def sm {a b r : ℕ} (s : Fin r) (uv : Fin 2 → Fin a × Fin b) :
    Matrix (SR a b r) (Fin a × Fin b) (MvPolynomial (Vars a b r) ℂ) := fun row ij =>
    row.elim (fun t => X (t,.inl ij.1)*X (t,.inr ij.2))
      (Sum.elim (fun i => if ij.1=i then X (s,.inr ij.2) else 0)
        (Sum.elim (fun j => if ij.2=j then X (s,.inl ij.1) else 0)
          (fun c => if ij=uv c then 1 else 0)))

private theorem sm_action {a b r : ℕ} (s : Fin r) (uv : Fin 2 → Fin a × Fin b) (p : Vars a b r → ℂ) :
    Function.Injective (((sm s uv).map (eval p)).mulVec) ↔ Detect (XY p) (YY p) s uv := by
  classical
  let M := (sm s uv).map (eval p)
  have pr (H : Fin a × Fin b → ℂ) (t : Fin r) :
      M.mulVec H (.inl t)=∑ ij : Fin a × Fin b,(XY p t ij.1*YY p t ij.2)*H ij := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply]
  have rows (H : Fin a × Fin b → ℂ) (i : Fin a) :
      M.mulVec H (.inr (.inl i))=∑ j,YY p s j*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have cols (H : Fin a × Fin b → ℂ) (j : Fin b) :
      M.mulVec H (.inr (.inr (.inl j)))=∑ i,XY p s i*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have pin (H : Fin a × Fin b → ℂ) (c : Fin 2) :
      M.mulVec H (.inr (.inr (.inr c)))=H (uv c) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,apply_ite,ite_mul,Finset.sum_ite_eq']
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro detect H normal readout
    apply detect
    funext row
    rcases row with t|i|j|c
    · exact (pr H t).trans (normal.1 t)
    · exact (rows H i).trans (normal.2.1 i)
    · exact (cols H j).trans (normal.2.2 j)
    · exact (pin H c).trans (readout c)
  · intro detect H eq
    exact detect H ⟨fun t => (pr H t).symm.trans (congrFun eq _),
      fun i => (rows H i).symm.trans (congrFun eq _),
      fun j => (cols H j).symm.trans (congrFun eq _)⟩ (fun c => (pin H c).symm.trans (congrFun eq _))

private noncomputable def tm {a b r : ℕ} (e : Fin 3 ↪ Fin r) :
    Matrix (Fin b) (Fin 3) (MvPolynomial (Vars a b r) ℂ) := fun j i => X (e i,.inr j)

private theorem tm_action {a b r : ℕ} (e : Fin 3 ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((tm e).map (eval p)).mulVec) ↔ LinearIndependent ℂ (fun i => YY p (e i)) := by
  classical
  let M := (tm e).map (eval p)
  have action (u : Fin 3 → ℂ) : M.mulVec u=∑ i,u i • YY p (e i) := by
    funext j
    simp [M,tm,Matrix.map_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot',Fintype.linearIndependent_iff]
  constructor
  · intro ker u h i
    exact congrFun (ker u ((action u).trans h)) i
  · intro independent u zero
    exact funext fun i => independent u ((action u).symm.trans zero) i

private theorem tm_realized {a b r : ℕ} (hb : 3≤b) (e : Fin 3 ↪ Fin r) :
    ∃ p : Vars a b r → ℂ, Function.Injective (((tm e).map (eval p)).mulVec) := by
  classical
  let axis : Fin 3 ↪ Fin b := Fin.castLEEmb hb
  let w (s : Fin r) (j : Fin b) : ℂ := if ∃ i, e i=s ∧ axis i=j then 1 else 0
  let p (z : Vars a b r) : ℂ := z.2.elim (fun _ => 0) (w z.1)
  have atMark (j i : Fin 3) : YY p (e i) (axis j)=if i=j then 1 else 0 := by
    change w (e i) (axis j) = _
    simp [w]
  refine ⟨p,(tm_action e p).mpr ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro u zero j
  have eq := congrFun zero (axis j)
  simpa [Finset.sum_apply,atMark,mul_ite,Finset.sum_ite_eq'] using eq

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open MvPolynomial

/-- A single complex specialization enforces all ordered direct batches,
the two coordinates detecting the shared normal, and independence of
every ordered triple of second-factor vectors. -/
theorem common_at_coordinates {a b r k : ℕ} (hb : 3≤b) (s : Fin r) (uv : Fin 2 → Fin a × Fin b)
    (first : Fin k ↪ Fin r) (one : ∃ x y, Direct (a:=a) (b:=b) x y first)
    (pin : ∃ x y, Detect x y s uv) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r,Direct x y e) ∧ Detect x y s uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) := by
  classical
  let G := (Fin k ↪ Fin r) ⊕ (Unit ⊕ (Fin 3 ↪ Fin r))
  let U : G → Type := Sum.elim (fun _ => DR a b r k) (Sum.elim (fun _ => SR a b r) (fun _ => Fin b))
  let W : G → Type := Sum.elim (fun _ => DC a b k) (Sum.elim (fun _ => Fin a × Fin b) (fun _ => Fin 3))
  let _ (g : G) : Fintype (U g) := by rcases g with e|u|e <;> dsimp only [U,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let _ (g : G) : Fintype (W g) := by rcases g with e|u|e <;> dsimp only [W,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let M (g : G) : Matrix (U g) (W g) (MvPolynomial (Vars a b r) ℂ) := by
    rcases g with e|u|e
    · exact dm e
    · exact sm s uv
    · exact tm e
  have all (g : G) : ∃ p : Vars a b r → ℂ, Function.Injective (((M g).map (eval p)).mulVec) := by
    rcases g with e|u|e
    · obtain ⟨x₀,y₀,direct⟩ := one
      obtain ⟨σ,hσ⟩ := LastSliceBatch.permutation_of_markings e first
      let p (z : Vars a b r) : ℂ := z.2.elim (x₀ (σ z.1)) (y₀ (σ z.1))
      refine ⟨p,(dm_action e p).mpr ?_⟩
      intro F normals
      apply direct F
      intro i
      refine ⟨fun t => ?_,?_,?_⟩
      · obtain ⟨v,rfl⟩ := σ.surjective t
        exact (normals i).1 v
      · simpa only [YY,p,Sum.elim_inr,hσ] using (normals i).2.1
      · simpa only [XY,p,Sum.elim_inl,hσ] using (normals i).2.2
    · obtain ⟨x,y,detect⟩ := pin
      let p (z : Vars a b r) : ℂ := z.2.elim (x z.1) (y z.1)
      exact ⟨p,(sm_action s uv p).mpr detect⟩
    · exact tm_realized hb e
  obtain ⟨p,allgood⟩ := LastSliceBatch.common_injective (U:=U) (W:=W) M all
  exact ⟨XY p,YY p,fun e => (dm_action e p).mp (allgood (.inl e)),
    (sm_action s uv p).mp (allgood (.inr (.inl ()))),
    fun e => (tm_action e p).mp (allgood (.inr (.inr e)))⟩

/-- On the two-normal level every single ordinary specimen gives common
old sampling data for the paired row construction, at any shared point. -/
theorem common_preparation {a b r k : ℕ} (ha : 0<a) (hb : 3≤b) (level : r+1=(a-1)*(b-1))
    (s : Fin r) (first : Fin k ↪ Fin r) (one : ∃ x y, Direct (a:=a) (b:=b) x y first) :
    ∃ uv : Fin 2 → Fin a × Fin b, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r, Direct x y e) ∧ Detect x y s uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ,a=u+1 := ⟨a-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℕ,b=v+1 := ⟨b-1,by omega⟩
  obtain ⟨uv,x,y,detect⟩ := grid_shared_specimen s (by simpa only [Nat.add_sub_cancel] using level)
  exact ⟨uv,common_at_coordinates hb s uv first one ⟨x,y,detect⟩⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

private theorem normal_zero {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) :
    Normal x y s 0 := by simp [Normal]

private theorem normal_add {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F G : Fin a × Fin b → ℂ} (f : Normal x y s F) (g : Normal x y s G) : Normal x y s (F+G) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.1,g.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.1,g.2.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.2,g.2.2,zero_add]

private theorem normal_smul {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F : Fin a × Fin b → ℂ} (z : ℂ) (f : Normal x y s F) : Normal x y s (z • F) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.2,mul_zero]

/-- The old paired relations as an actual finite-dimensional linear subspace.
A member assigns one normal matrix to each marked point. Both exclusive
batch sums equal the negative of its assigned shared matrix. -/
def pairedSpace {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (m : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) :
    Submodule ℂ ((Fin k ⊕ (Fin k ⊕ Unit)) → Fin a × Fin b → ℂ) where
  carrier := {F | (∀ t, Normal x y (m t) (F t)) ∧
    (∑ i : Fin k,F (.inl i))+F (.inr (.inr ()))=0 ∧
    (∑ i : Fin k,F (.inr (.inl i)))+F (.inr (.inr ()))=0}
  zero_mem' := ⟨fun t => normal_zero x y (m t),by simp,by simp⟩
  add_mem' := by
    intro F G f g
    refine ⟨fun t => normal_add (f.1 t) (g.1 t),?_,?_⟩
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      rw [add_add_add_comm,f.2.1,g.2.1,zero_add]
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      rw [add_add_add_comm,f.2.2,g.2.2,zero_add]
  smul_mem' := by
    intro z F f
    refine ⟨fun t => normal_smul z (f.1 t),?_,?_⟩
    · simp only [Pi.smul_apply,← Finset.smul_sum,← smul_add,f.2.1,smul_zero]
    · simp only [Pi.smul_apply,← Finset.smul_sum,← smul_add,f.2.2,smul_zero]

/-- The simultaneously prepared old data, with disjoint exclusive mark sets,
one additional shared mark, and an explicit relation submodule of rank ≤2. -/
theorem exists_prepared_marking {a b r k : ℕ} (ha : 0<a) (hb : 3≤b) (level : r+1=(a-1)*(b-1))
    (room : 2*k+1≤r)
    (one : ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin k → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ m : (Fin k ⊕ (Fin k ⊕ Unit)) ↪ Fin r, ∃ uv : Fin 2 → Fin a × Fin b,
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r, Direct x y e) ∧ Detect x y (m (.inr (.inr ()))) uv ∧
      (∀ e : Fin 3 ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) ∧
      Module.finrank ℂ (pairedSpace x y m)≤2 ∧
      (∀ d : pairedSpace x y m, (∀ i : Fin k,d.val (.inl i)=0) → d=0) ∧
      (∀ d : pairedSpace x y m, (∀ i : Fin k,d.val (.inr (.inl i))=0) → d=0) := by
  classical
  obtain ⟨first,x₀,y₀,specimen⟩ := one
  have direct : Direct x₀ y₀ first := fun H normals =>
    specimen H (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  have size : Fintype.card (Fin k ⊕ (Fin k ⊕ Unit)) ≤ Fintype.card (Fin r) := by simp; omega
  obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨uv,x,y,all,shared,triples⟩ := common_preparation ha hb level (m (.inr (.inr ()))) first ⟨x₀,y₀,direct⟩
  let eA : Fin k ↪ Fin r := Function.Embedding.inl.trans m
  let eB : Fin k ↪ Fin r := (Function.Embedding.inl.trans Function.Embedding.inr).trans m
  exact ⟨m,uv,x,y,all,shared,triples,paired_relation_bounds x y m uv (all eA) (all eB) shared
    (pairedSpace x y m).subtype (Submodule.subtype_injective _) (fun d => d.property.1)
    (fun d => d.property.2.1) (fun d => d.property.2.2)⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- Adapt a basis of `ker h` to two prescribed dual coordinates. Only
the two distinguished basis vectors survive their respective evaluations. -/
theorem adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h A B : V →ₗ[K] K) (hh : h≠0) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : A zA=1) (ab : A zB=0) (ba : B zA=0) (bb : B zB=1) :
    ∃ β : Module.Basis (Fin (Module.finrank K V-1)) K h.ker,
    ∃ jA jB : Fin (Module.finrank K V-1), jA≠jB ∧ (β jA : V)=zA ∧ (β jB : V)=zB ∧
      (∀ j,A (β j : V)=if j=jA then 1 else 0) ∧ (∀ j,B (β j : V)=if j=jB then 1 else 0) := by
  classical
  let za : h.ker := ⟨zA,hzA⟩
  let zb : h.ker := ⟨zB,hzB⟩
  let l := A.comp h.ker.subtype
  let b := B.comp h.ker.subtype
  have la : l za=1 := aa
  have bz : b za=0 := ba
  have ln : l≠0 := fun e => zero_ne_one (by simpa only [e,LinearMap.zero_apply] using la)
  obtain ⟨γ,j₀,jpoint,jdual⟩ := CriticalLastSlice.TwoPlanes.tilted_adapted_basis l b ln zb ab bb
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight za +
    l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p=p.1 • za+(p.2 : h.ker) := rfl
  have first (p : K × l.ker) : l (lift p)=p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,la,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have second (p : K × l.ker) : b (lift p)=b (p.2 : h.ker) := by
    rw [act,map_add,map_smul,smul_eq_mul,bz,mul_zero,zero_add]
  have inject : Function.Injective lift := by
    intro p q eq
    have e := (first p).symm.trans ((congrArg l eq).trans (first q))
    refine Prod.ext e (Subtype.ext ?_)
    rw [act,act,e] at eq
    exact add_left_cancel eq
  have onto : Function.Surjective lift := by
    intro v
    have rem : v-l v • za∈l.ker := by rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,la,mul_one,sub_self]
    exact ⟨(l v,⟨_,rem⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inject,onto⟩
  let line := Module.Basis.singleton Unit K
  let base := (line.prod γ).map E
  let iA : Unit ⊕ Fin (Module.finrank K h.ker-1) := .inl ()
  let iB : Unit ⊕ Fin (Module.finrank K h.ker-1) := .inr j₀
  have atA : base iA=za := by
    rw [show base iA=lift ((line.prod γ) (.inl ())) from rfl,act]
    simp [line]
  have atB : base iB=zb := by
    rw [show base iB=lift ((line.prod γ) (.inr j₀)) from rfl,act]
    simpa only [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,zero_smul,zero_add] using jpoint
  have eA (j : Unit ⊕ Fin (Module.finrank K h.ker-1)) : l (base j)=if j=iA then 1 else 0 := by
    change l (lift ((line.prod γ) j))=_
    rw [first]
    rcases j with a | t <;> simp [line,iA]
  have eB (j : Unit ⊕ Fin (Module.finrank K h.ker-1)) : b (base j)=if j=iB then 1 else 0 := by
    change b (lift ((line.prod γ) j))=_
    rw [second]
    rcases j with a | t
    · simp [iB]
    · simpa [iB] using jdual t
  have dh := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  have dl := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  let ids : (Unit ⊕ Fin (Module.finrank K h.ker-1)) ≃ Fin (Module.finrank K V-1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]; omega)
  refine ⟨base.reindex ids,ids iA,ids iB,ids.injective.ne (by simp [iA,iB]),?_,?_,?_,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,atA]
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,atB]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (base i)=_
    simpa only [Equiv.apply_eq_iff_eq] using eA i
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change b (base i)=_
    simpa only [Equiv.apply_eq_iff_eq] using eB i

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

private theorem row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h lA lB g : V →ₗ[K] K) (β : Module.Basis J K h.ker) (y : V) (hy : h y≠0) (a b : K) :
    (g y=0 ∧ ∀ j,g (β j : V)= -(a*lA (β j : V)+b*lB (β j : V))) ↔
    g=(-a) • lA+(-b) • lB+((a*lA y+b*lB y)/h y) • h := by
  let e := a • lA+b • lB
  have neg : (-1 : K) • e=(-a) • lA+(-b) • lB := by
    ext v
    change -1*(a*lA v+b*lB v)= -a*lA v+ -b*lB v
    ring
  have ev (v : V) : e v=a*lA v+b*lB v := rfl
  simpa only [neg,ev,one_mul,neg_one_mul] using tilted_row_iff h e g β y hy 1

/-- The two marked additions prescribe the restriction of the last row
to `ker h`; normality at the old tag then fixes that row uniquely. -/
theorem normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h lA lB : V →ₗ[K] K)
    (β : Module.Basis J K h.ker) (jA jB : J) (ne : jA≠jB)
    (dualA : ∀ j,lA (β j : V)=if j=jA then 1 else 0) (dualB : ∀ j,lB (β j : V)=if j=jB then 1 else 0)
    (hy : h (y t)≠0) (uA uB : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
    (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ p,H p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0))
      (fun j => ((if j=jA then uA else if j=jB then uB else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (β j : V))
    let a := F uA (β jA : V)
    let b := F uB (β jB : V)
    ((∀ i,H (X i) (Y i)=0) ∧ (∀ p,H p (y t)=0) ∧ ∀ v,H (x t,0) v=0) ↔
      (∀ i,F (x i) (y i)=0) ∧ (∀ p,F p (y t)=0) ∧ (∀ v,F (x t) v=0) ∧
        g=(-a) • lA+(-b) • lB+((a*lA (y t)+b*lB (y t))/h (y t)) • h := by
  intro X Y a b
  have evaluated (j : J) : H (X (.inr j)) (Y (.inr j)) =
      (a*lA (β j : V)+b*lB (β j : V))+g (β j : V) := by
    by_cases ha : j=jA
    · subst j
      simp [X,Y,split,dualA,dualB,ne,a]
    · by_cases hb : j=jB
      · subst j
        simp [X,Y,split,dualA,dualB,ha,b]
      · simp [X,Y,split,dualA,dualB,ha,hb]
  have points (j : J) : H (X (.inr j)) (Y (.inr j))=0 ↔
      g (β j : V)= -(a*lA (β j : V)+b*lB (β j : V)) := by
    rw [evaluated]
    constructor <;> intro eq <;> linear_combination eq
  constructor
  · rintro ⟨all,left,right⟩
    refine ⟨fun i => by simpa [X,Y,split] using all (.inl i),
      fun p => by simpa [split] using left (p,0), fun v => by simpa [split] using right v,?_⟩
    apply (row_iff h lA lB g β (y t) hy a b).mp
    exact ⟨by simpa [split] using left (0,1),fun j => (points j).mp (all (.inr j))⟩
  · rintro ⟨old,left,right,row⟩
    obtain ⟨atY,atB⟩ := (row_iff h lA lB g β (y t) hy a b).mpr row
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa [X,Y,split] using old i
      · exact (points j).mpr (atB j)
    · intro p
      simp [split,left,atY]
    · intro v
      simp [split,right]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

/-- On each old linear relation, the only contribution from the last row
is its divided-evaluation scalar times `h`. -/
theorem weighted_row_sum {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (h lA lB : V →ₗ[K] K) (uA uB : U) (zA zB : V) (y : T → V)
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (rows : ∀ t,g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
      ((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)) • h)
    (old : (∑ t,w t • F t)=0) :
    (∑ t,w t • g t) = (∑ t,w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t))) • h := by
  have cancels (u : U) (z : V) : (∑ t,w t*F t u z)=0 := by
    have eq := LinearMap.congr_fun (LinearMap.congr_fun old u) z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using eq
  calc
    _ = ∑ t, ((-(w t*F t uA zA)) • lA+(-(w t*F t uB zB)) • lB+
          (w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t))) • h) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [rows t,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_neg,mul_neg]
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.sum_smul,Finset.sum_neg_distrib,cancels,neg_zero,zero_smul,zero_add]

/-- A relation on the enlarged forms is equivalent to the old relation
and one scalar cut with the same weights. -/
theorem relation_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (uA uB : U) (zA zB : V) (y : T → V)
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ t p,H t p=F t p.1+p.2 • g t)
    (rows : ∀ t,g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
      ((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)) • h) :
    (∑ t,w t • H t)=0 ↔ (∑ t,w t • F t)=0 ∧
      (∑ t,w t*((F t uA zA*lA (y t)+F t uB zB*lB (y t))/h (y t)))=0 := by
  apply (tilted_sum_forms H F g w split).trans
  constructor
  · rintro ⟨old,last⟩
    rw [weighted_row_sum h lA lB uA uB zA zB y F g w rows old] at last
    exact ⟨old,(smul_eq_zero.mp last).resolve_right hh⟩
  · rintro ⟨old,cut⟩
    exact ⟨old,(weighted_row_sum h lA lB uA uB zA zB y F g w rows old).trans (by rw [cut,zero_smul])⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open CriticalLastSlice.TwoPlanes

/-- Add exactly `dim V−1` samples. The old labels and both weighted
relations are preserved, and the two prescribed scalar cuts detect the
entire enlarged compatible normal family. -/
theorem paired_lift {K U V I T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (x : I → U) (y : I → V) (mark : T → I) (w : Fin 2 → T → K)
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (hy : ∀ t,h (y (mark t))≠0)
    (uA uB : U) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : lA zA=1) (ab : lA zB=0) (ba : lB zA=0) (bb : lB zB=1)
    (detect : ∀ F : T → U →ₗ[K] (V →ₗ[K] K), (∀ t i,F t (x i) (y i)=0) →
      (∀ t p,F t p (y (mark t))=0) → (∀ t v,F t (x (mark t)) v=0) →
      (∀ c,(∑ t,w c t • F t)=0) → (∀ c,(∑ t,w c t*((F t uA zA*lA (y (mark t))+
        F t uB zB*lB (y (mark t)))/h (y (mark t))))=0) → F=0) :
    ∃ X : I ⊕ Fin (Module.finrank K V-1) → U × K, ∃ Y : I ⊕ Fin (Module.finrank K V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ H : T → (U × K) →ₗ[K] (V →ₗ[K] K), (∀ t i,H t (X i) (Y i)=0) →
        (∀ t p,H t p (Y (.inl (mark t)))=0) → (∀ t v,H t (X (.inl (mark t))) v=0) →
        (∀ c,(∑ t,w c t • H t)=0) → H=0 := by
  classical
  obtain ⟨β,jA,jB,ne,atA,atB,dualA,dualB⟩ := adapted_basis h lA lB hh zA zB hzA hzB aa ab ba bb
  let J := Fin (Module.finrank K V-1)
  let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0))
    (fun j => ((if j=jA then uA else if j=jB then uB else 0),1))
  let Y : I ⊕ J → V := Sum.elim y (fun j => (β j : V))
  refine ⟨X,Y,fun i => rfl,fun i => rfl,?_⟩
  intro H samples left right relations
  let F (t : T) := (H t).comp (LinearMap.inl K U K)
  let g (t : T) := H t (0,1)
  have split (t : T) (p : U × K) : H t p=F t p.1+p.2 • g t := tilted_form_decompose (H t) p.1 p.2
  have facts (t : T) : (∀ i,F t (x i) (y i)=0) ∧ (∀ p,F t p (y (mark t))=0) ∧
      (∀ v,F t (x (mark t)) v=0) ∧ g t= (-(F t uA zA)) • lA+(-(F t uB zB)) • lB+
        ((F t uA zA*lA (y (mark t))+F t uB zB*lB (y (mark t)))/h (y (mark t))) • h := by
    have normal := (normal_iff x y (mark t) h lA lB β jA jB ne dualA dualB (hy t) uA uB
      (F t) (g t) (H t) (split t)).mp ⟨samples t,left t,right t⟩
    simpa only [atA,atB] using normal
  have conditions (c : Fin 2) := (relation_iff h lA lB hh uA uB zA zB (fun t => y (mark t)) F g (w c) H
    split (fun t => (facts t).2.2.2)).mp (relations c)
  have old := detect F (fun t => (facts t).1) (fun t => (facts t).2.1) (fun t => (facts t).2.2.1)
    (fun c => (conditions c).1) (fun c => (conditions c).2)
  have bottom (t : T) : g t=0 := by
    rw [(facts t).2.2.2,old]
    simp
  funext t
  apply LinearMap.ext
  intro p
  rw [split,old,bottom]
  simp

/-- A parametrization of the old compatible relations is sufficient. The
two scalar cuts need only detect its parameters. -/
theorem paired_lift_of_family {K U V I T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T] [AddCommGroup D] [Module K D]
    (x : I → U) (y : I → V) (mark : T → I) (w : Fin 2 → T → K)
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K)))
    (complete : ∀ G : T → U →ₗ[K] (V →ₗ[K] K), (∀ t i,G t (x i) (y i)=0) →
      (∀ t p,G t p (y (mark t))=0) → (∀ t v,G t (x (mark t)) v=0) →
      (∀ c,(∑ t,w c t • G t)=0) → ∃ d,F d=G)
    (h lA lB : V →ₗ[K] K) (hh : h≠0) (hy : ∀ t,h (y (mark t))≠0)
    (uA uB : U) (zA zB : V) (hzA : h zA=0) (hzB : h zB=0)
    (aa : lA zA=1) (ab : lA zB=0) (ba : lB zA=0) (bb : lB zB=1)
    (detect : ∀ d : D, (∀ c,(∑ t,w c t*((F d t uA zA*lA (y (mark t))+
      F d t uB zB*lB (y (mark t)))/h (y (mark t))))=0) → d=0) :
    ∃ X : I ⊕ Fin (Module.finrank K V-1) → U × K, ∃ Y : I ⊕ Fin (Module.finrank K V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ H : T → (U × K) →ₗ[K] (V →ₗ[K] K), (∀ t i,H t (X i) (Y i)=0) →
        (∀ t p,H t p (Y (.inl (mark t)))=0) → (∀ t v,H t (X (.inl (mark t))) v=0) →
        (∀ c,(∑ t,w c t • H t)=0) → H=0 := by
  apply paired_lift x y mark w h lA lB hh hy uA uB zA zB hzA hzB aa ab ba bb
  intro G samples left right relations cuts
  obtain ⟨d,rfl⟩ := complete G samples left right relations
  rw [detect d cuts,map_zero]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

private theorem onto_of_dual_hit {D : Type*} [AddCommGroup D] [Module ℂ D]
    (f : D →ₗ[ℂ] ℂ) {x : D} (hx : f x≠0) : Function.Surjective f := by
  intro y
  refine ⟨(y/f x) • x,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

/-- Two separately detecting families on a space of dimension at most two
have a jointly detecting pair with one member from each family. -/
theorem choose_two_functionals {D A B : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [Nonempty A] [Nonempty B] (dimension : Module.finrank ℂ D≤2)
    (left : A → D →ₗ[ℂ] ℂ) (right : B → D →ₗ[ℂ] ℂ)
    (hl : ∀ d : D,(∀ a,left a d=0) → d=0) (hr : ∀ d : D,(∀ b,right b d=0) → d=0) :
    ∃ a b,∀ d : D,left a d=0 → right b d=0 → d=0 := by
  classical
  by_cases trivial : ∀ d : D,d=0
  · exact ⟨Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty B›,fun d _ _ => trivial d⟩
  push Not at trivial
  obtain ⟨v,hv⟩ := trivial
  obtain ⟨a,ha⟩ : ∃ a,left a v≠0 := by by_contra! bad; exact hv (hl _ bad)
  let N := (left a).ker
  have dimN : Module.finrank ℂ N≤1 := by
    have e := (left a).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto_of_dual_hit _ ha),finrank_top,Module.finrank_self] at e
    change Module.finrank ℂ (left a).ker≤1
    omega
  by_cases all : ∀ x : N,x=0
  · refine ⟨a,Classical.choice ‹Nonempty B›,?_⟩
    intro d ed _
    exact congrArg Subtype.val (all ⟨d,ed⟩)
  push Not at all
  obtain ⟨w,hw⟩ := all
  have nonzero : (w:D)≠0 := fun eq => hw (Subtype.ext eq)
  obtain ⟨b,hb⟩ : ∃ b,right b (w:D)≠0 := by by_contra! bad; exact nonzero (hr _ bad)
  let g := (right b).domRestrict N
  have inj : Function.Injective g := by
    have hit : g w≠0 := hb
    have e := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto_of_dual_hit g hit),finrank_top,Module.finrank_self] at e
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨a,b,?_⟩
  intro d da db
  have eq : (⟨d,da⟩:N)=0 := inj (by rw [map_zero]; exact db)
  exact congrArg Subtype.val eq

/-- Move one test vector off finitely many proper subspaces while preserving
separation together with a fixed scalar functional. -/
theorem avoid_preserving_pair {D V I : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Finite I] (avoid : I→Submodule ℂ V)
    (proper : ∀ i,avoid i≠⊤) (E : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (l : D →ₗ[ℂ] ℂ) (x₀ : V)
    (separates : ∀ d,E x₀ d=0 → l d=0 → d=0) :
    ∃ x : V,(∀ i,x∉avoid i) ∧ ∀ d,E x d=0 → l d=0 → d=0 := by
  classical
  by_cases alone : ∀ d,l d=0 → d=0
  · obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid proper
    exact ⟨x,hx,fun d _ h => alone d h⟩
  push Not at alone
  obtain ⟨v,lv,hv⟩ := alone
  let m := E.flip v
  have nz : m x₀≠0 := fun eq => hv (separates v eq lv)
  have pk : m.ker≠⊤ := by
    intro h
    have mem : x₀∈m.ker := h ▸ Submodule.mem_top
    exact nz (LinearMap.mem_ker.mp mem)
  let family : Option I → Submodule ℂ V := Option.elim' m.ker avoid
  have pf (i : Option I) : family i≠⊤ := by cases i with
    | none => exact pk
    | some i => exact proper i
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top family pf
  have good : E x v≠0 := hx none
  refine ⟨x,fun i => hx (some i),?_⟩
  intro d ed ld
  let z := (E x₀ v) • d - (E x₀ d) • v
  have e₀ : E x₀ z=0 := by simp only [z,map_sub,map_smul,smul_eq_mul]; ring
  have l₀ : l z=0 := by simp [z,ld,lv]
  have relation := congrArg (E x) (separates z e₀ l₀)
  have van : E x₀ d*E x v=0 := by
    simpa only [z,map_sub,map_smul,smul_eq_mul,ed,mul_zero,zero_sub,map_zero,neg_eq_zero] using relation
  exact separates d ((mul_eq_zero.mp van).resolve_right good) ld

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- The two scalar tests may be made jointly separating while enlarging
each of the finitely many independent triples to an independent five-tuple. -/
theorem choose_transverse_vectors {D V I : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Finite I] (dimension : 5≤Module.finrank ℂ V)
    (triples : I → Fin 3 → V) (ind : ∀ i,LinearIndependent ℂ (triples i))
    (E F : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ)) (u₀ v₀ : V)
    (separates : ∀ d,E u₀ d=0 → F v₀ d=0 → d=0) :
    ∃ u v : V,(∀ d,E u d=0 → F v d=0 → d=0) ∧
      ∀ i,LinearIndependent ℂ (Fin.cons v (Fin.cons u (triples i))) := by
  classical
  let P (i : I) := Submodule.span ℂ (Set.range (triples i))
  have proper (i : I) : P i≠⊤ := by
    intro eq
    have h := finrank_le_of_span_eq_top eq
    change Module.finrank ℂ V≤Fintype.card (Fin 3) at h
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨u,avoid,first⟩ := avoid_preserving_pair P proper E (F v₀) u₀ separates
  let Q (i : I) := Submodule.span ℂ (Set.range (Fin.cons u (triples i)))
  have ok (i : I) : Q i≠⊤ := by
    intro eq
    have h := finrank_le_of_span_eq_top eq
    change Module.finrank ℂ V≤Fintype.card (Fin 4) at h
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨v,skip,second⟩ := avoid_preserving_pair Q ok F (E u) v₀ (fun d b a => first d a b)
  exact ⟨u,v,fun d a b => second d b a,fun i => ((ind i).finCons (avoid i)).finCons (skip i)⟩

/-- Interpolate any scalar values on an independent finite family by a
linear functional on the entire ambient space. -/
theorem dual_interpolates {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I→V) (ind : LinearIndependent ℂ v) (value : I→ℂ) :
    ∃ phi : V →ₗ[ℂ] ℂ,∀ i,phi (v i)=value i := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let basis := Module.Basis.span ind
  let psi := basis.constr ℂ value
  obtain ⟨phi,extend⟩ := psi.exists_extend
  refine ⟨phi,?_⟩
  intro i
  have point : ((basis i:W):V)=v i := congrArg Subtype.val (Module.Basis.span_apply ind i)
  calc
    _ = (phi.comp W.subtype) (basis i) := by rw [LinearMap.comp_apply]; exact congrArg phi point.symm
    _ = psi (basis i) := congrArg (fun f : W →ₗ[ℂ] ℂ => f (basis i)) extend
    _ = _ := basis.constr_basis ℂ value i

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- Prescribed values on the four selected vectors, with a simultaneous
nonzero value on every other mark for the first deformation covector. -/
theorem conditioning_forms {V I : Type*} [AddCommGroup V] [Module ℂ V] [Finite I]
    (p q zA zB : V) (other : I→V) (first : I)
    (ind : ∀ i,LinearIndependent ℂ (Fin.cons zB (Fin.cons zA ![p,q,other i]))) :
    ∃ h₀ h₁ ellA ellB : V →ₗ[ℂ] ℂ,
      (h₀ zA=0 ∧ h₀ zB=0 ∧ h₀ p=0 ∧ h₀ q=0 ∧ ∀ i,h₀ (other i)≠0) ∧
      (h₁ zA=0 ∧ h₁ zB=0 ∧ h₁ p=1 ∧ h₁ q=1) ∧
      (ellA zA=1 ∧ ellA zB=0 ∧ ellA p=1 ∧ ellA q=0) ∧
      (ellB zA=0 ∧ ellB zB=1 ∧ ellB p=0 ∧ ellB q=1) := by
  classical
  let dual := Module.Dual.eval ℂ V
  let Z := ((dual zA).ker ⊓ (dual zB).ker) ⊓ ((dual p).ker ⊓ (dual q).ker)
  have avoid (i : I) : ∃ f∈Z,dual (other i) f≠0 := by
    obtain ⟨f,vals⟩ := dual_interpolates _ (ind i) (![0,0,0,0,1] : Fin 5→ℂ)
    refine ⟨f,⟨⟨vals 1,vals 0⟩,⟨vals 2,vals 3⟩⟩,?_⟩
    change f (other i)≠0
    rw [show f (other i)=1 from vals 4]
    exact one_ne_zero
  obtain ⟨h₀,van,nonzero⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists Z
    (fun i => dual (other i)) avoid
  obtain ⟨h₁,hval⟩ := dual_interpolates _ (ind first) (![0,0,1,1,0] : Fin 5→ℂ)
  obtain ⟨ellA,aval⟩ := dual_interpolates _ (ind first) (![0,1,1,0,0] : Fin 5→ℂ)
  obtain ⟨ellB,bval⟩ := dual_interpolates _ (ind first) (![1,0,0,1,0] : Fin 5→ℂ)
  exact ⟨h₀,h₁,ellA,ellB,⟨van.1.1,van.1.2,van.2.1,van.2.2,nonzero⟩,
    ⟨hval 1,hval 0,hval 2,hval 3⟩,⟨aval 1,aval 0,aval 2,aval 3⟩,
    ⟨bval 1,bval 0,bval 2,bval 3⟩⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

open Filter Topology

/-- The two simple poles control the leading linear map. If their combined
residue is injective, some common nonzero complex displacement preserves
injectivity while avoiding every denominator. -/
theorem exists_two_pole_injective {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (β : Fin 2 → T → ℂ) (N : T → D →ₗ[ℂ] ℂ)
    (p q : T) (pq : p ≠ q) (a b : T → ℂ)
    (ap : a p = 0) (aq : a q = 0) (bp : b p = 1) (bq : b q = 1)
    (away : ∀ t, t≠p → t≠q → a t≠0)
    (indep : Function.Injective (fun w : D => fun i : Fin 2 =>
      β i p*N p w + β i q*N q w)) :
    ∃ ε : ℂ, ε≠0 ∧ (∀ t, a t+ε*b t≠0) ∧
      ∀ w : D, (∀ i : Fin 2, (∑ t, β i t*(N t w/(a t+ε*b t)))=0) → w=0 := by
  classical
  let E := Fin (Module.finrank ℂ D) → ℂ
  let e : D ≃ₗ[ℂ] E := (Module.finBasis ℂ D).equivFun
  let L (t : T) : E →L[ℂ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi (fun i : Fin 2 => β i t • ((N t).comp e.symm.toLinearMap)))
  let c (t : T) (z : ℂ) : ℂ := if t=p ∨ t=q then 1 else z/(a t+z*b t)
  let G (z : ℂ) : E →L[ℂ] (Fin 2 → ℂ) := ∑ t, c t z • L t
  have read (z : ℂ) (u : E) (i : Fin 2) :
      G z u i = ∑ t, c t z * (β i t * N t (e.symm u)) := by
    simp only [G,sum_apply,Finset.sum_apply,smul_apply,
      Pi.smul_apply,smul_eq_mul]
    rfl
  have at_zero (t : T) : c t 0 = (if t=p then 1 else 0)+(if t=q then 1 else 0) := by
    by_cases h : t=p
    · subst t
      simp [c,pq]
    · by_cases h' : t=q
      · subst t
        simp [c,pq.symm]
      · simp [c,h,h']
  have read_zero (u : E) (i : Fin 2) :
      G 0 u i = β i p*N p (e.symm u) + β i q*N q (e.symm u) := by
    rw [read]
    simp_rw [at_zero,add_mul,ite_mul,zero_mul,one_mul,Finset.sum_add_distrib]
    simp
  have inject_zero : Function.Injective (G 0) := by
    intro x y eq
    apply e.symm.injective
    apply indep
    funext i
    exact (read_zero x i).symm.trans ((congrFun eq i).trans (read_zero y i))
  have continuous_weight (t : T) : ContinuousAt (c t) 0 := by
    by_cases h : t=p ∨ t=q
    · simpa only [c,if_pos h] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (1:ℂ)) 0)
    · have h₀ := away t (fun x => h (.inl x)) (fun x => h (.inr x))
      simp only [c,if_neg h]
      apply ContinuousAt.div continuousAt_id
      · fun_prop
      · simpa using h₀
  have cont : ContinuousAt G 0 := by
    have partial_sum (U : Finset T) : ContinuousAt (fun z => ∑ t ∈ U, c t z • L t) 0 := by
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : E →L[ℂ] (Fin 2 → ℂ))) 0)
      | insert t U ht ih =>
        simp only [Finset.sum_insert ht]
        exact ((continuous_weight t).smul continuousAt_const).add ih
    exact partial_sum Finset.univ
  have opened : ∀ᶠ z : ℂ in 𝓝 0, Function.Injective (G z) :=
    cont.tendsto.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem inject_zero)
  have near_ne : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have near_den (t : T) : ∀ᶠ z : ℂ in 𝓝[≠] 0, a t+z*b t ≠ 0 := by
    by_cases pin : t=p
    · subst t
      simpa only [ap,bp,mul_one,zero_add] using near_ne
    by_cases qin : t=q
    · subst t
      simpa only [aq,bq,mul_one,zero_add] using near_ne
    have hc : ContinuousAt (fun z : ℂ => a t+z*b t) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using away t pin qin)).filter_mono nhdsWithin_le_nhds
  have all_den : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ t, a t+z*b t ≠ 0 := eventually_all.mpr near_den
  obtain ⟨ε,nonzero,den,good⟩ :=
    (near_ne.and (all_den.and (opened.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ε,nonzero,den,?_⟩
  have ratio (t : T) : c t ε = ε/(a t+ε*b t) := by
    by_cases pin : t=p
    · subst t
      simp [c,ap,bp,nonzero]
    by_cases qin : t=q
    · subst t
      simp [c,aq,bq,nonzero]
    simp [c,pin,qin]
  intro w zero
  have kill : G ε (e w)=0 := by
    funext i
    rw [read]
    simp only [e.symm_apply_apply,ratio]
    calc
      _ = ε * ∑ t, β i t*(N t w/(a t+ε*b t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [zero,mul_zero]
  apply e.injective
  rw [map_zero]
  apply good
  simpa only [map_zero] using kill

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- A residue matrix normalized to the two coordinate tests is injective
exactly when the two original pole forms have no common nonzero vector. -/
theorem exists_normalized_two_poles {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (β : Fin 2 → T → ℂ) (N : T → D →ₗ[ℂ] ℂ)
    (p q : T) (pq : p ≠ q) (a b : T → ℂ)
    (ap : a p = 0) (aq : a q = 0) (bp : b p = 1) (bq : b q = 1)
    (away : ∀ t, t≠p → t≠q → a t≠0)
    (pp : β 0 p=1) (pq₀ : β 0 q=0) (qp : β 1 p=0) (qq : β 1 q=1)
    (separate : ∀ w : D, N p w=0 → N q w=0 → w=0) :
    ∃ ε : ℂ, ε≠0 ∧ (∀ t, a t+ε*b t≠0) ∧
      ∀ w : D, (∀ i : Fin 2, (∑ t, β i t*(N t w/(a t+ε*b t)))=0) → w=0 := by
  apply exists_two_pole_injective β N p q pq a b ap aq bp bq away
  intro x y equal
  apply sub_eq_zero.mp
  apply separate
  · have atP := congrFun equal 0
    simp only [pp,pq₀,one_mul,zero_mul,add_zero] at atP
    rw [map_sub,atP,sub_self]
  · have atQ := congrFun equal 1
    simp only [qp,qq,zero_mul,one_mul,zero_add] at atQ
    rw [map_sub,atQ,sub_self]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- For two individually detecting exclusive batches, two tilted scalar
rows still detect their joint defect. Their additional shared-row weights
are unrestricted. The two tilt vectors lie in the common kernel of h. -/
theorem two_pole_cut_weighted {D U V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0<k) (hd : Module.finrank ℂ D≤2) (hv : 5≤Module.finrank ℂ V) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    ∀ (y : T→V) (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))) (β : Fin 2→T→ℂ),
      (∀ e : Fin 3 ↪ T,LinearIndependent ℂ (fun i => y (e i))) →
      (∀ d : D,(∀ i : Fin k,F d (.inl i)=0) → d=0) →
      (∀ d : D,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) →
      (∀ i : Fin k,β 0 (.inl i)=1 ∧ β 1 (.inl i)=0) →
      (∀ i : Fin k,β 0 (.inr (.inl i))=0 ∧ β 1 (.inr (.inl i))=1) →
      ∃ uA uB : U,∃ zA zB : V,∃ h ellA ellB : V →ₗ[ℂ] ℂ,
        h zA=0 ∧ h zB=0 ∧ (∀ t,h (y t)≠0) ∧
        ellA zA=1 ∧ ellA zB=0 ∧ ellB zA=0 ∧ ellB zB=1 ∧
        ∀ d : D,(∀ i : Fin 2,(∑ t,β i t*((F d t uA zA*ellA (y t)+F d t uB zB*ellB (y t))/h (y t)))=0) → d=0 := by
  classical
  intro T y F β triples left right wl wr
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let probe (t : T) (x : U) : V →ₗ[ℂ] (D →ₗ[ℂ] ℂ) := (((LinearMap.proj t).comp F).flip x).flip
  let A (x : Fin k × U × V) := probe (.inl x.1) x.2.1 x.2.2
  let B (x : Fin k × U × V) := probe (.inr (.inl x.1)) x.2.1 x.2.2
  have sa (d : D) (zero : ∀ x,A x d=0) : d=0 := by
    apply left d
    intro i
    exact LinearMap.ext (fun u => LinearMap.ext (fun v => zero (i,u,v)))
  have sb (d : D) (zero : ∀ x,B x d=0) : d=0 := by
    apply right d
    intro i
    exact LinearMap.ext (fun u => LinearMap.ext (fun v => zero (i,u,v)))
  obtain ⟨xa,xb,measured⟩ := choose_two_functionals hd A B sa sb
  let p : T := .inl xa.1
  let q : T := .inr (.inl xb.1)
  have pq : p≠q := by simp [p,q]
  let R := {s : T // s≠p ∧ s≠q}
  let other : R := ⟨.inr (.inr ()),by
    let tag : T→ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
    constructor
    · intro e; have invalid : (2:ℕ)=0 := congrArg tag e; omega
    · intro e; have invalid : (2:ℕ)=1 := congrArg tag e; omega⟩
  let tr (s : R) : Fin 3→V := ![y p,y q,y s.val]
  have independent (s : R) : LinearIndependent ℂ (tr s) := by
    let tag : Fin 3→T := ![p,q,s.val]
    have inj : Function.Injective tag := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [tag] at eq ⊢
      all_goals first | exact pq eq | exact pq eq.symm | exact s.property.1 eq |
        exact s.property.1 eq.symm | exact s.property.2 eq | exact s.property.2 eq.symm
    have lin := triples ⟨tag,inj⟩
    have agree : (fun i => y (tag i))=tr s := by funext i; fin_cases i <;> rfl
    exact agree ▸ lin
  obtain ⟨zA,zB,tests,flags⟩ := choose_transverse_vectors hv tr independent
    (probe p xa.2.1) (probe q xb.2.1) xa.2.2 xb.2.2 measured
  obtain ⟨h₀,h₁,ellA,ellB,⟨hA₀,hB₀,hp₀,hq₀,away⟩,⟨hA₁,hB₁,hp₁,hq₁⟩,
    ⟨azA,azB,ap,aq⟩,⟨bzA,bzB,bp,bq⟩⟩ :=
    conditioning_forms (y p) (y q) zA zB (fun s : R => y s.val) other flags
  let N (t : T) : D →ₗ[ℂ] ℂ := ellA (y t) • probe t xa.2.1 zA + ellB (y t) • probe t xb.2.1 zB
  have normP (d : D) : N p d=probe p xa.2.1 zA d := by simp [N,ap,bp]
  have normQ (d : D) : N q d=probe q xb.2.1 zB d := by simp [N,aq,bq]
  obtain ⟨ε,_,denom,cut⟩ := exists_normalized_two_poles β N p q pq
    (fun s => h₀ (y s)) (fun s => h₁ (y s)) hp₀ hq₀ hp₁ hq₁
    (fun t a b => away ⟨t,a,b⟩) (wl xa.1).1 (wr xb.1).1 (wl xa.1).2 (wr xb.1).2
    (fun d x z => tests d ((normP d).symm.trans x) ((normQ d).symm.trans z))
  let h := h₀+ε • h₁
  refine ⟨xa.2.1,xb.2.1,zA,zB,h,ellA,ellB,?_,?_,denom,azA,azB,bzA,bzB,?_⟩
  · simp [h,hA₀,hA₁]
  · simp [h,hB₀,hB₁]
  · intro d zero
    apply cut d
    intro i
    convert zero i using 1
    apply Finset.sum_congr rfl
    intro t _
    change β i t*((ellA (y t)*F d t xa.2.1 zA+ellB (y t)*F d t xb.2.1 zB)/h (y t))=_
    ring

/-- The ordinary paired sector has one row on each exclusive batch and
unit weight on the shared point in both rows. -/
theorem two_pole_cut {D U V : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0<k) (hd : Module.finrank ℂ D≤2) (hv : 5≤Module.finrank ℂ V) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    ∀ (y : T→V) (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))),
      (∀ e : Fin 3 ↪ T,LinearIndependent ℂ (fun i => y (e i))) →
      (∀ d : D,(∀ i : Fin k,F d (.inl i)=0) → d=0) →
      (∀ d : D,(∀ i : Fin k,F d (.inr (.inl i))=0) → d=0) →
      let β (i : Fin 2) (s : T) : ℂ := s.elim (fun _ => if i=0 then 1 else 0)
        (Sum.elim (fun _ => if i=1 then 1 else 0) (fun _ => 1))
      ∃ uA uB : U,∃ zA zB : V,∃ h ellA ellB : V →ₗ[ℂ] ℂ,
        h zA=0 ∧ h zB=0 ∧ (∀ t,h (y t)≠0) ∧
        ellA zA=1 ∧ ellA zB=0 ∧ ellB zA=0 ∧ ellB zB=1 ∧
        ∀ d : D,(∀ i : Fin 2,(∑ t,β i t*((F d t uA zA*ellA (y t)+F d t uB zB*ellB (y t))/h (y t)))=0) → d=0 := by
  intro T y F triples left right β
  apply two_pole_cut_weighted k hk hd hv y F β triples left right
  · intro i
    simp [β]
  · intro i
    simp [β]

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- The canonical finite-coordinate matrix-to-bilinear equivalence, with
the unconjugated pairing used in the registered normal equations. -/
theorem bilinear_coordinates (a b : ℕ) :
    ∃ E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)),
      ∀ M u v, E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij := by
  let E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)) :=
    (LinearEquiv.curry ℂ ℂ (Fin a) (Fin b)).trans (Matrix.toLinearMap₂' ℂ)
  refine ⟨E,?_⟩
  intro M u v
  change Matrix.toLinearMap₂' ℂ (Matrix.of (fun i j => M (i,j))) u v=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [Matrix.of_apply,smul_eq_mul,mul_assoc]

theorem normal_iff_bilinear {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r)
    (E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)))
    (action : ∀ M u v,E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij) (M : Fin a × Fin b → ℂ) :
    Normal x y s M ↔ (∀ t,E M (x t) (y t)=0) ∧ (∀ u,E M u (y s)=0) ∧ ∀ v,E M (x s) v=0 := by
  have first (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ i,u i*(∑ j,v j*M (i,j)) := by
    rw [action,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have second (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ j,v j*(∑ i,u i*M (i,j)) := by
    rw [first]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  constructor
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).trans (outer t),?_,?_⟩
    · intro u
      simp only [first,left,mul_zero,Finset.sum_const_zero]
    · intro v
      simp only [second,right,mul_zero,Finset.sum_const_zero]
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).symm.trans (outer t),?_,?_⟩
    · intro i
      have eq := left (Pi.single i 1)
      rw [first] at eq
      simpa [Pi.single_apply,ite_mul] using eq
    · intro j
      have eq := right (Pi.single j 1)
      rw [second] at eq
      simpa [Pi.single_apply,ite_mul] using eq

/-- The two weight rows are the two exclusive sums, each together with
the distinguished shared mark. -/
theorem paired_sum_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (k : ℕ) (G : (Fin k ⊕ (Fin k ⊕ Unit)) → E) :
    let w (c : Fin 2) (t : Fin k ⊕ (Fin k ⊕ Unit)) : K := t.elim (fun _ => if c=0 then 1 else 0)
      (Sum.elim (fun _ => if c=1 then 1 else 0) (fun _ => 1))
    (∀ c,(∑ t,w c t • G t)=0) ↔
      (∑ i : Fin k,G (.inl i))+G (.inr (.inr ()))=0 ∧ (∑ i : Fin k,G (.inr (.inl i)))+G (.inr (.inr ()))=0 := by
  intro w
  have left : (∑ t,w 0 t • G t)=(∑ i : Fin k,G (.inl i))+G (.inr (.inr ())) := by simp [w,Fintype.sum_sum_type]
  have right : (∑ t,w 1 t • G t)=(∑ i : Fin k,G (.inr (.inl i)))+G (.inr (.inr ())) := by simp [w,Fintype.sum_sum_type]
  constructor
  · intro all
    exact ⟨left.symm.trans (all 0),right.symm.trans (all 1)⟩
  · rintro ⟨a,b⟩ c
    fin_cases c
    · exact left.trans a
    · exact right.trans b

/-- The concrete paired subspace is precisely the space of the curried
old compatible tuples. Zero at any tag is preserved in both directions. -/
theorem prepared_bilinear_family {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Fin k ⊕ (Fin k ⊕ Unit) → Fin r) :
    let T := Fin k ⊕ (Fin k ⊕ Unit)
    let D := pairedSpace x y mark
    let w (c : Fin 2) (t : T) : ℂ := t.elim (fun _ => if c=0 then 1 else 0)
      (Sum.elim (fun _ => if c=1 then 1 else 0) (fun _ => 1))
    ∃ F : D →ₗ[ℂ] (T → (Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)), Function.Injective F ∧
      (∀ (d : D) t,F d t=0 ↔ d.val t=0) ∧
      ∀ G : T → (Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ), (∃ d,F d=G) ↔
        (∀ t i,G t (x i) (y i)=0) ∧ (∀ t u,G t u (y (mark t))=0) ∧ (∀ t v,G t (x (mark t)) v=0) ∧
        (∀ c,(∑ t,w c t • G t)=0) := by
  intro T D w
  obtain ⟨E,action⟩ := bilinear_coordinates a b
  let all := LinearEquiv.piCongrRight (fun _ : T => E)
  let F := all.toLinearMap.comp D.subtype
  have value (d : D) (t : T) : F d t=E (d.val t) := rfl
  have compatible (M : T → Fin a × Fin b → ℂ) : M∈D ↔
      (∀ t i,E (M t) (x i) (y i)=0) ∧ (∀ t u,E (M t) u (y (mark t))=0) ∧
      (∀ t v,E (M t) (x (mark t)) v=0) ∧ (∀ c,(∑ t,w c t • E (M t))=0) := by
    constructor
    · intro member
      have normals (t : T) := (normal_iff_bilinear x y (mark t) E action (M t)).mp (member.1 t)
      have raw := (paired_sum_iff (K:=ℂ) k M).mpr ⟨member.2.1,member.2.2⟩
      refine ⟨fun t => (normals t).1,fun t => (normals t).2.1,fun t => (normals t).2.2,?_⟩
      intro c
      have eq := congrArg E (raw c)
      simpa only [map_sum,map_smul,map_zero] using eq
    · rintro ⟨sample,left,right,relation⟩
      have weights (c : Fin 2) : (∑ t,w c t • M t)=0 := by
        apply E.injective
        simpa only [map_sum,map_smul,map_zero] using relation c
      have both := (paired_sum_iff (K:=ℂ) k M).mp weights
      exact ⟨fun t => (normal_iff_bilinear x y (mark t) E action (M t)).mpr ⟨sample t,left t,right t⟩,both⟩
  refine ⟨F,all.injective.comp (Submodule.subtype_injective _),?_,?_⟩
  · intro d t
    rw [value]
    exact ⟨fun eq => E.injective (eq.trans E.map_zero.symm),fun eq => by rw [eq,map_zero]⟩
  · intro G
    constructor
    · rintro ⟨d,rfl⟩
      exact (compatible d.val).mp d.property
    · intro conditions
      let M (t : T) := E.symm (G t)
      have read (t : T) : E (M t)=G t := E.apply_symm_apply _
      have belongs : M∈D := (compatible M).mpr (by simpa only [read] using conditions)
      exact ⟨⟨M,belongs⟩,funext read⟩

end CriticalDoubleTilt

namespace CriticalDoubleTilt

/-- A direct old `k`-mark specimen yields two direct relations sharing one
point after increasing the first dimension by one. Exactly `b-1` unmarked
samples are added. -/
theorem fin_paired_lift {a b r k : ℕ} (ha : 0<a) (hb : 5≤b) (hk : 0<k)
    (level : r+1=(a-1)*(b-1)) (room : 2*k+1≤r)
    (one : ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin k → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ mark : (Fin k ⊕ (Fin k ⊕ Unit)) ↪ Fin (r+(b-1)),
    ∃ x : Fin (r+(b-1)) → Fin (a+1) → ℂ, ∃ y : Fin (r+(b-1)) → Fin b → ℂ,
      ∀ M : (Fin k ⊕ (Fin k ⊕ Unit)) → Fin (a+1) × Fin b → ℂ, (∀ t,Normal x y (mark t) (M t)) →
        (∑ i : Fin k,M (.inl i))+M (.inr (.inr ()))=0 →
        (∑ i : Fin k,M (.inr (.inl i)))+M (.inr (.inr ()))=0 → M=0 := by
  classical
  let T := Fin k ⊕ (Fin k ⊕ Unit)
  let U := Fin a → ℂ
  let V := Fin b → ℂ
  obtain ⟨m,_,x,y,_,_,triples,dimension,oldA,oldB⟩ :=
    exists_prepared_marking ha (by omega : 3≤b) level room one
  let D := pairedSpace x y m
  let β (i : Fin 2) (s : T) : ℂ := s.elim (fun _ => if i=0 then 1 else 0)
    (Sum.elim (fun _ => if i=1 then 1 else 0) (fun _ => 1))
  obtain ⟨F,_,tag,complete⟩ := prepared_bilinear_family x y m
  have tested (e : Fin 3 ↪ T) : LinearIndependent ℂ (fun i => y (m (e i))) := triples (e.trans m)
  have testA (d : D) (h : ∀ i : Fin k,F d (.inl i)=0) : d=0 :=
    oldA d (fun i => (tag d (.inl i)).mp (h i))
  have testB (d : D) (h : ∀ i : Fin k,F d (.inr (.inl i))=0) : d=0 :=
    oldB d (fun i => (tag d (.inr (.inl i))).mp (h i))
  have rankV : Module.finrank ℂ V=b := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨uA,uB,zA,zB,h,lA,lB,hzA,hzB,hy,aa,ab,ba,bb,detect⟩ :=
    two_pole_cut (D:=D) (U:=U) (V:=V) k hk dimension (by rw [rankV]; exact hb)
      (fun t : T => y (m t)) F tested testA testB
  have hh : h≠0 := fun eq => hy (.inr (.inr ())) (by rw [eq]; rfl)
  obtain ⟨X,Y,_,_,kills⟩ := paired_lift_of_family x y (fun t : T => m t) β F
    (fun G sample left right weights => (complete G).mpr ⟨sample,left,right,weights⟩)
    h lA lB hh hy uA uB zA zB hzA hzB aa ab ba bb detect
  let S := Fin r ⊕ Fin (Module.finrank ℂ V-1)
  let ids : S ≃ Fin (r+(b-1)) := finSumFinEquiv.trans (finCongr (by rw [rankV]))
  have rankU : Module.finrank ℂ (U × ℂ)=a+1 := by
    simp only [U,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
  let coord := ((Module.finBasis ℂ (U × ℂ)).reindex (finCongr rankU)).equivFun
  let mark : T ↪ Fin (r+(b-1)) := (m.trans Function.Embedding.inl).trans ids.toEmbedding
  let xx (i : Fin (r+(b-1))) := coord (X (ids.symm i))
  let yy (i : Fin (r+(b-1))) := Y (ids.symm i)
  have back (t : T) : ids.symm (mark t)=Sum.inl (m t) := ids.symm_apply_apply _
  refine ⟨mark,xx,yy,?_⟩
  intro M normal left right
  obtain ⟨E,action⟩ := bilinear_coordinates (a+1) b
  let G (t : T) := (E (M t)).comp coord.toLinearMap
  have all (t : T) := (normal_iff_bilinear xx yy (mark t) E action (M t)).mp (normal t)
  have point (t : T) (i : S) : G t (X i) (Y i)=0 := by
    simpa only [G,xx,yy,LinearMap.comp_apply,LinearEquiv.coe_coe,ids.symm_apply_apply] using (all t).1 (ids i)
  have atY (t : T) (u : U × ℂ) : G t u (Y (.inl (m t)))=0 := by
    simpa only [G,yy,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using (all t).2.1 (coord u)
  have atX (t : T) (v : V) : G t (X (.inl (m t))) v=0 := by
    simpa only [G,xx,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using (all t).2.2 v
  have weights := (paired_sum_iff (K:=ℂ) k M).mpr ⟨left,right⟩
  have lifted (c : Fin 2) : (∑ t,β c t • G t)=0 := by
    have raw := congrArg E (weights c)
    have forms : (∑ t : T,β c t • E (M t))=0 := by simpa only [map_sum,map_smul,map_zero] using raw
    apply LinearMap.ext
    intro p
    have eq := LinearMap.congr_fun forms (coord p)
    simpa only [G,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.zero_apply] using eq
  have zero := kills G point atY atX lifted
  funext t
  change M t=0
  apply E.injective
  rw [map_zero]
  apply LinearMap.ext
  intro p
  have eq := congrArg (fun B : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => B t (coord.symm p)) zero
  simpa only [G,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,Pi.zero_apply,
    LinearMap.zero_apply] using eq

end CriticalDoubleTilt

namespace CriticalDoubleTiltCompletion

abbrev Ordinary (a b r k : ℕ) : Prop :=
  ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ,
  ∀ F : Fin k→Fin a × Fin b→ℂ,
    (∀ t s, (∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij)=0) →
    (∀ t i,(∑ j,y (mark t) j*F t (i,j))=0) →
    (∀ t j,(∑ i,x (mark t) i*F t (i,j))=0) → (∑ t,F t)=0 → F=0

/-- There are enough old samples to select two disjoint batches and a
shared point, even at the smallest relevant dimensions. -/
theorem old_counts {a b : ℕ} (four : 4≤a) (wide : a+3≤b) (odd : Odd (a+b)) :
    let k := (a+b)/2
    let r₀ := (a-2)*(b-1)-1
    0<k ∧ 2*k+1≤r₀ ∧ r₀+1=(a-1-1)*(b-1) ∧ (a-1+b)/2=k ∧
      r₀+(b-1)=(a-1)*(b-1)-1 := by
  intro k r₀
  obtain ⟨i,ai⟩ : ∃ i,a=i+4 := ⟨a-4,by omega⟩
  obtain ⟨j,bj⟩ : ∃ j,b=i+7+j := ⟨b-(i+7),by omega⟩
  obtain ⟨l,eq⟩ := odd
  have parity : 2*k+1=a+b := by dsimp only [k]; omega
  have p : (a-2)*(b-1)=i^2+i*j+8*i+2*j+12 := by
    rw [ai,bj,show i+4-2=i+2 by omega,show i+7+j-1=i+6+j by omega]
    ring
  have big : (a-1)*(b-1)=(a-2)*(b-1)+(b-1) := by
    rw [show a-1=(a-2)+1 by omega,Nat.add_mul,Nat.one_mul]
  dsimp only [r₀]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [p,parity]
    omega
  · rw [show a-1-1=a-2 by omega,p]
    omega
  · dsimp only [k]
    omega
  · rw [big,p]
    omega

/-- At the potentially overflowing odd levels, the old right dimension
is large enough for two independent choices of poles. -/
theorem right_large {a b : ℕ} (four : 4≤a) (wide : a+3≤b)
    (deficit : (2*((a-1)*(b-1)-1) ⌈/⌉ (a+b))*((a+b)/2)<(a-1)*(b-1)-1) :
    8≤b := by
  by_contra! small
  obtain ⟨rfl,rfl⟩ : a=4 ∧ b=7 := by omega
  exact (by decide : ¬(2*((4-1)*(7-1)-1) ⌈/⌉ (4+7))*((4+7)/2)<(4-1)*(7-1)-1) deficit

/-- Only the already isolated extreme ordinary marking can occur as an
exception when applying the existing large-rectangle construction to
the old core. -/
theorem old_marking {a b : ℕ} (four : 4≤a) (wide : a+3≤b) (odd : Odd (a+b))
    (deficit : (2*((a-1)*(b-1)-1) ⌈/⌉ (a+b))*((a+b)/2)<(a-1)*(b-1)-1)
    (exceptional : ∀ u : ℕ, 4≤u → Ordinary u (3*u-2) ((u-1)*(3*u-2-1)-1) ((u+(3*u-2))/2)) :
    Ordinary (a-1) b ((a-2)*(b-1)-1) ((a+b)/2) := by
  have large := right_large four wide deficit
  have marks := (old_counts four wide odd).2.2.2.1
  rw [←marks,show a-2=a-1-1 by omega]
  by_cases hit : b+2=3*(a-1)
  · have da : 4≤a-1 := by omega
    have dim : 3*(a-1)-2=b := by omega
    simpa only [dim] using exceptional (a-1) da
  exact CriticalLastSlice.TwoPlanes.Cross.half_batch (by omega) (by omega) (Or.inr large) hit

end CriticalDoubleTiltCompletion

namespace CriticalDoubleTiltCompletion

/-- Both normal directions are independent on the previously exceptional
rectangle. The core supplies a separated family and the appended columns
supply the transverse directions. -/
theorem ordinary_extreme (a : ℕ) (ha : 4≤a) :
    Ordinary a (3*a-2) ((a-1)*(3*a-2-1)-1) ((a+(3*a-2))/2) := by
  rw [show (a+(3*a-2))/2=2*a-1 by omega]
  exact CriticalExtreme.extreme_marked_batch a ha

/-- The two exclusive sums and their shared normal are separated by the
two poles after extending the first axis of an ordinary core. -/
theorem complete_paired :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R2.H2 := by
  intro a b ha gap _ odd r k deficit
  let r₀ := (a-2)*(b-1)-1
  have dims := old_counts ha gap odd
  change 0<k ∧ 2*k+1≤r₀ ∧ r₀+1=(a-1-1)*(b-1) ∧ (a-1+b)/2=k ∧ r₀+(b-1)=r at dims
  have right := right_large ha gap deficit
  have old := old_marking ha gap odd deficit ordinary_extreme
  have lifted := CriticalDoubleTilt.fin_paired_lift (a:=a-1) (b:=b) (r:=r₀) (k:=k)
    (by omega) (by omega) dims.1 dims.2.2.1 dims.2.1 old
  rw [Nat.sub_add_cancel (by omega : 1≤a),dims.2.2.2.2] at lifted
  obtain ⟨mark,x,y,detect⟩ := lifted
  refine ⟨mark,x,y,?_⟩
  intro F outer rows cols first second
  exact detect F (fun t => ⟨outer t,rows t,cols t⟩) first second

end CriticalDoubleTiltCompletion

/-- The registered hypothesis H2: the double-tilt completion of the ordinary old core, assembled from the
merged CriticalExtreme machinery (PR #22605, retained verbatim via the sibling step proof #22377 chain). -/
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R2.H2 :=
  CriticalDoubleTiltCompletion.complete_paired
