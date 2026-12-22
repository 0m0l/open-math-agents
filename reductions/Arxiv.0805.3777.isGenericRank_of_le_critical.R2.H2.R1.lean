import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2

/- Friedland, Conjecture 5.1. The bounded grid question at c=b+a−3.
The twelve starts have unit surplus with d<x<2d. Their progressions
end exactly at 1+xj≤2c. Polynomial interpolation transfers each
complex spanning witness to the prescribed finite grid. This is an
independent reduction of the bounded grid question. -/

/- The determinant and finite-grid argument below is adapted from
Arxiv.0805.3777.isGenericRank_of_le_critical.R1, lines 546–690.
The grid size here uses the multiplication order of R2.H2. -/

namespace Grid29.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end Grid29.Grid

namespace Grid29

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*a*b*c+1), ∃ y : Fin r → Fin b → Fin (2*a*b*c+1),
      ∃ z : Fin r → Fin c → Fin (2*a*b*c+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*a*b*c+1) := Fin.cast (by rw [hcard];simp only [Nat.mul_assoc]) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end Grid29

namespace Grid29

/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a s m : ℕ, 3 ≤ a → (a,s) ≠ (5,1) → a ≤ m →
    let N := a+s+3+(a-2)+a*(a-2)^2+a*s^2
    m ≤ N+1 → m+s ≤ (a-1)*(m-1) → (∀ p : ℕ, (a,m,m+s) ≠ (3,2*p+1,2*p+1)) →
    let r := a*m*(m+s) ⌈/⌉ (a+m+(m+s)-2)
    ¬ P a m (m+s) r →
    let D := 2*a*m*(m+s)+1
    let val (u : Fin D) : ℂ := u.val
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin (m+s) → Fin D,
      ∀ T : Fin a → Fin m → Fin (m+s) → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+s) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(val (y t j)*val (z t k)) + val (x t i)*(v t j*val (z t k)) +
            val (x t i)*(val (y t j)*w t k))) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H2 := by
  classical
  intro a s m ha exc am N width crit odd r
  by_cases hit : P a m (m+s) r
  · exact bounded_of_witness (rows a m (m+s) r hit)
  exact rest a s m ha exc am width crit odd hit

end Grid29

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1

/-- Odd shifts 67 and 71. -/
def H1 : Prop :=
  ∀ d x y j : ℕ, ((d=37 ∧ x=67 ∧ y=79) ∨
     (d=48 ∧ x=67 ∧ y=134) ∨
     (d=44 ∧ x=71 ∧ y=106) ∨
     (d=46 ∧ x=71 ∧ y=116)) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    1+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Four starts using a square block on the left. -/
def H2 : Prop :=
  ∀ d x y j : ℕ, ((d=38 ∧ x=44 ∧ y=127) ∨
     (d=39 ∧ x=43 ∧ y=137) ∨
     (d=44 ∧ x=53 ∧ y=142) ∨
     (d=50 ∧ x=53 ∧ y=184)) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    1+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Four even shifts with the original middle block. -/
def H3 : Prop :=
  ∀ d x y j : ℕ, ((d=42 ∧ x=64 ∧ y=107) ∨
     (d=46 ∧ x=58 ∧ y=142) ∨
     (d=50 ∧ x=92 ∧ y=106) ∨
     (d=54 ∧ x=74 ∧ y=154)) →
    let a:=2*d+x
    let b:=2*d+y+2*j
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    1+x*j≤2*c →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining grids under the same bound. -/
def H4 : Prop :=
  ∀ a s m : ℕ, 3 ≤ a → (a,s) ≠ (5,1) → a ≤ m →
    let N := a+s+3+(a-2)+a*(a-2)^2+a*s^2
    m ≤ N+1 → m+s ≤ (a-1)*(m-1) → (∀ p : ℕ, (a,m,m+s) ≠ (3,2*p+1,2*p+1)) →
    let r := a*m*(m+s) ⌈/⌉ (a+m+(m+s)-2)
    ¬ (∃ d x y j : ℕ, (((d=37 ∧ x=67 ∧ y=79) ∨
     (d=48 ∧ x=67 ∧ y=134) ∨
     (d=44 ∧ x=71 ∧ y=106) ∨
     (d=46 ∧ x=71 ∧ y=116)) ∨
    ((d=38 ∧ x=44 ∧ y=127) ∨
     (d=39 ∧ x=43 ∧ y=137) ∨
     (d=44 ∧ x=53 ∧ y=142) ∨
     (d=50 ∧ x=53 ∧ y=184)) ∨
    ((d=42 ∧ x=64 ∧ y=107) ∨
     (d=46 ∧ x=58 ∧ y=142) ∨
     (d=50 ∧ x=92 ∧ y=106) ∨
     (d=54 ∧ x=74 ∧ y=154))) ∧
    a=2*d+x ∧ m=2*d+y+2*j ∧ (m+s)=m+(a-3) ∧
    1+x*j≤2*(m+s) ∧ r=a*m*(m+s) ⌈/⌉ (a+m+(m+s)-2)) →
    let D := 2*a*m*(m+s)+1
    let val (u : Fin D) : ℂ := u.val
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin (m+s) → Fin D,
      ∀ T : Fin a → Fin m → Fin (m+s) → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+s) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(val (y t j)*val (z t k)) + val (x t i)*(v t j*val (z t k)) +
            val (x t i)*(val (y t j)*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H2 := by
  intro odd square even rest
  refine Grid29.split_at (fun a m M r => ∃ d x y j : ℕ, (((d=37 ∧ x=67 ∧ y=79) ∨
     (d=48 ∧ x=67 ∧ y=134) ∨
     (d=44 ∧ x=71 ∧ y=106) ∨
     (d=46 ∧ x=71 ∧ y=116)) ∨
    ((d=38 ∧ x=44 ∧ y=127) ∨
     (d=39 ∧ x=43 ∧ y=137) ∨
     (d=44 ∧ x=53 ∧ y=142) ∨
     (d=50 ∧ x=53 ∧ y=184)) ∨
    ((d=42 ∧ x=64 ∧ y=107) ∨
     (d=46 ∧ x=58 ∧ y=142) ∨
     (d=50 ∧ x=92 ∧ y=106) ∨
     (d=54 ∧ x=74 ∧ y=154))) ∧
    a=2*d+x ∧ m=2*d+y+2*j ∧ M=m+(a-3) ∧
    1+x*j≤2*M ∧ r=a*m*M ⌈/⌉ (a+m+M-2)) ?_ rest
  rintro a m M r ⟨d,x,y,j,kind,rfl,rfl,rfl,fit,rfl⟩
  rcases kind with first|second|third
  · exact odd d x y j first fit
  · exact square d x y j second fit
  exact even d x y j third fit

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R1
