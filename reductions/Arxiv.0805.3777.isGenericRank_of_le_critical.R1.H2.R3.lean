import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1

/-! Tangent witnesses on the critical boundary and three-slice even square formats.

This reduction splits the remaining critical-format witness check into the
four-slice square family (4, m, m) for 4 <= m and the strict-interior formats
outside the three-slice and four-slice families. The critical boundary
c = (a - 1)(b - 1) and the three-slice even square family (3, 2p, 2p) are
discharged directly inside this reduction via polynomial nonvanishing and
the bounded integer-grid theorem of the parent reduction.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3

section CriticalBoundary

open MvPolynomial

private lemma slice_witness (p q : ℕ) (t : Fin (p*q+1)) :
    ∃ x : Fin (p*q+1) → Fin (p+1) → ℂ, ∃ y : Fin (p*q+1) → Fin (q+1) → ℂ,
      ∀ M : Fin (p+1) → Fin (q+1) → ℂ, ∃ u : Fin (p+1) → ℂ, ∃ v : Fin (q+1) → ℂ,
        ∃ w : Fin (p*q+1) → ℂ, ∀ i j,
          M i j = u i * y t j + x t i * v j + ∑ s, w s * (x s i * y s j) := by
  let e : Fin (p*q+1) ≃ Option (Fin p × Fin q) :=
    (finSuccEquiv' t).trans (Equiv.optionCongr finProdFinEquiv.symm)
  have ht : e t = none := by simp [e]
  let X : Option (Fin p × Fin q) → Fin (p+1) → ℂ
    | none, i => if i = 0 then 1 else 0
    | some z, i => if z.1.succ = i then 1 else 0
  let Y : Option (Fin p × Fin q) → Fin (q+1) → ℂ
    | none, j => if j = 0 then 1 else 0
    | some z, j => if z.2.succ = j then 1 else 0
  refine ⟨fun s => X (e s), fun s => Y (e s), ?_⟩
  intro M
  let W : Option (Fin p × Fin q) → ℂ
    | none => 0
    | some z => M z.1.succ z.2.succ
  refine ⟨fun i => M i 0, fun j => if j = 0 then 0 else M 0 j, fun s => W (e s), ?_⟩
  intro i j
  dsimp only
  rw [ht, e.sum_comp (fun z => W z * (X z i * Y z j))]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [X, Y, W, Fintype.sum_option, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq']

private lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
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

private lemma shared_slices (p q : ℕ) :
    ∃ x : Fin (p*q+1) → Fin (p+1) → ℂ, ∃ y : Fin (p*q+1) → Fin (q+1) → ℂ,
      ∀ t : Fin (p*q+1), ∀ M : Fin (p+1) → Fin (q+1) → ℂ,
        ∃ u : Fin (p+1) → ℂ, ∃ v : Fin (q+1) → ℂ, ∃ w : Fin (p*q+1) → ℂ,
          ∀ i j, M i j = u i * y t j + x t i * v j + ∑ s, w s * (x s i * y s j) := by
  classical
  let a := p+1
  let b := q+1
  let r := p*q+1
  let V := Fin r × (Fin a ⊕ Fin b)
  let I := Fin a × Fin b
  let J := Fin a ⊕ (Fin b ⊕ Fin r)
  let A (t : Fin r) : Matrix I J (MvPolynomial V ℂ) := fun (i,j) k =>
    match k with
    | .inl v => if v=i then X (t,.inr j) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i) else 0
    | .inr (.inr s) => X (s,.inl i) * X (s,.inr j)
  have action (t : Fin r) (p : V → ℂ) (q : J → ℂ) (i : Fin a) (j : Fin b) :
      ((A t).map (eval p)).mulVec q (i,j) =
        q (.inl i) * p (t,.inr j) + p (t,.inl i) * q (.inr (.inl j)) +
          ∑ s, q (.inr (.inr s)) * (p (s,.inl i) * p (s,.inr j)) := by
    change (∑ k : J, eval p (A t (i,j) k) * q k) = _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [A,apply_ite,ite_mul,Finset.sum_ite_eq',mul_comm,mul_assoc,add_assoc]
  have span_iff (t : Fin r) (p : V → ℂ) :
      (∀ M : Fin a → Fin b → ℂ, ∃ u : Fin a → ℂ, ∃ v : Fin b → ℂ, ∃ w : Fin r → ℂ,
        ∀ i j, M i j = u i * p (t,.inr j) + p (t,.inl i) * v j +
          ∑ s, w s * (p (s,.inl i) * p (s,.inr j))) ↔
        Function.Surjective ((A t).map (eval p)).mulVec := by
    constructor
    · intro hs T
      obtain ⟨u,v,w,hw⟩ := hs fun i j => T (i,j)
      refine ⟨Sum.elim u (Sum.elim v w),?_⟩
      funext ⟨i,j⟩
      rw [action]
      exact (hw i j).symm
    · intro hA T
      obtain ⟨q,hq⟩ := hA fun ij => T ij.1 ij.2
      refine ⟨fun i => q (.inl i),fun j => q (.inr (.inl j)),fun s => q (.inr (.inr s)),?_⟩
      intro i j
      exact (congrFun hq (i,j)).symm.trans (action t p q i j)
  have each (t : Fin r) : ∃ p : V → ℂ, Function.Surjective ((A t).map (eval p)).mulVec := by
    obtain ⟨x,y,ht⟩ := slice_witness p q t
    let p (z : V) := z.2.elim (x z.1) (y z.1)
    exact ⟨p,(span_iff t p).mp ht⟩
  choose u hu using each
  choose Q hQ hgood using fun t => surjectivity_polynomial (A t) (u t) (hu t)
  have hprod : (∏ t, Q t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hQ t
  obtain ⟨s,hs⟩ := CriticalReduction.Grid.nonvanishing (∏ t, Q t) _ hprod le_rfl
  let v (k : V) : ℂ := ((s k).val : ℂ)
  have hvals : (∏ t, eval v (Q t)) ≠ 0 := by simpa only [v,map_prod] using hs
  exact ⟨fun t i => v (t,.inl i),fun t j => v (t,.inr j),
    fun t => (span_iff t v).mpr (hgood t v (Finset.prod_ne_zero_iff.mp hvals t (Finset.mem_univ t)))⟩

private lemma boundary_witness {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : c = (a-1)*(b-1)) :
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  subst c
  dsimp only
  rw [Arxiv.«0805.3777».critical_ceilDiv ha hb]
  obtain _ | p := a
  · omega
  obtain _ | q := b
  · omega
  let c := p*q
  obtain ⟨x,y,hxy⟩ := shared_slices p q
  apply CriticalReduction.bounded_of_witness (a:=p+1) (b:=q+1) (c:=c) (r:=c+1)
  let z : Fin (c+1) → Fin c → ℂ := fun t k => if t = k.succ then 1 else 0
  refine ⟨x,y,z,?_⟩
  intro T
  choose u v w hw using fun k : Fin c => hxy k.succ (fun i j => T i j k)
  let U : Fin (c+1) → Fin (p+1) → ℂ := Fin.cases 0 u
  let V : Fin (c+1) → Fin (q+1) → ℂ := Fin.cases 0 v
  refine ⟨U,V,fun t k => w k t,?_⟩
  intro i j k
  have hU : (∑ t, U t i * (y t j * z t k)) = u k i * y k.succ j := by
    simp [z, U, mul_ite, Finset.sum_ite_eq']
  have hV : (∑ t, x t i * (V t j * z t k)) = x k.succ i * v k j := by
    simp [z, V, mul_ite, Finset.sum_ite_eq']
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hU, hV, hw k i j]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  ring

end CriticalBoundary

section ThreeEvenSection

open MvPolynomial

private lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

private lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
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

private lemma vec_two {α : Type} (a : α) (f : Fin 2 → α) :
    Matrix.vecCons a f (2 : Fin 3) = f 1 := rfl

private lemma diagonal_cell :
    ∃ a : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
          a t i * (b t j * w t k)) := by
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let dir : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨delta, dir, dir, ?_⟩
  intro T
  let u : Fin 3 → Fin 3 → ℂ :=
    ![![T 0 0 0, T 1 0 0, T 2 0 0 - T 2 0 1], ![T 0 1 1, T 1 1 1, T 2 1 1 - T 2 1 0], ![0, 0, 0]]
  let v : Fin 3 → Fin 2 → ℂ := ![![0, T 0 1 0], ![T 1 0 1, 0], ![T 2 0 1, T 2 1 0]]
  let w : Fin 3 → Fin 2 → ℂ := ![![0, T 0 0 1], ![T 1 1 0, 0], ![0, 0]]
  refine ⟨u, v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) [Fin.sum_univ_three, u, v, w, delta, dir, vec_two]

private lemma off_diagonal_cell :
    ∃ a₁ a₂ : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * 0 + a₂ t i * (v t j * c t k) +
          a₁ t i * (b t j * w t k)) := by
  let A : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![1,1,0],![1,1,1]]
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let B : Fin 3 → Fin 2 → ℂ := ![![0,1],![1,0],![1,1]]
  let dir : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨A, delta, B, dir, ?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 1 0 0, T 0 1 0 - T 0 1 1 - T 2 1 0 + T 2 1 1],
    ![-T 0 0 1 + T 1 0 1, -T 1 1 0 + T 1 1 1 + T 2 0 0 - T 2 0 1],
    ![-T 1 1 0 + T 2 0 0, -T 0 1 1 + T 2 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 1 - T 1 1 0 + T 2 1 0 - T 2 1 1, T 0 1 1 - T 1 1 0 + T 2 0 0 - T 2 0 1],
    ![T 1 0 0 - T 1 1 0, T 0 0 1 - T 1 1 0 + T 2 0 0 - T 2 0 1],
    ![T 1 1 0, T 1 1 0 - T 2 0 0 + T 2 0 1]]
  refine ⟨0, v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) [Fin.sum_univ_three, A, delta, B, dir, v, w, vec_two] <;> ring

private lemma three_even_common (G : Type) [Fintype G] [DecidableEq G] :
    ∃ a : G → Fin 3 → Fin 3 → ℂ, ∃ b c : G → Fin 3 → Fin 2 → ℂ,
      ∀ g h : G, ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ,
        ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (if g = h then b g t j * c h t k else 0) +
            a h t i * (v t j * c h t k) + a g t i * (b g t j * w t k)) := by
  classical
  let Param := (G × Fin 3) × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let Row := Fin 3 × Fin 2 × Fin 2
  let Col := Fin 3 × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let a (z : Param → ℂ) (g : G) (t i : Fin 3) := z ((g,t),Sum.inl i)
  let b (z : Param → ℂ) (g : G) (t : Fin 3) (j : Fin 2) := z ((g,t),Sum.inr (Sum.inl j))
  let c (z : Param → ℂ) (g : G) (t : Fin 3) (k : Fin 2) := z ((g,t),Sum.inr (Sum.inr k))
  let matP (g h : G) : Matrix Row Col (MvPolynomial Param ℂ) := fun (i,j,k) (t,u) =>
    u.elim
      (fun v => if v = i then (if g = h then X ((g,t),Sum.inr (Sum.inl j)) * X ((h,t),Sum.inr (Sum.inr k)) else 0) else 0)
      (Sum.elim
        (fun v => if v = j then X ((h,t),Sum.inl i) * X ((h,t),Sum.inr (Sum.inr k)) else 0)
        (fun v => if v = k then X ((g,t),Sum.inl i) * X ((g,t),Sum.inr (Sum.inl j)) else 0))
  have action (z : Param → ℂ) (g h : G) (y : Col → ℂ) (i : Fin 3) (j k : Fin 2) :
      ((matP g h).map (eval z)).mulVec y (i,j,k) =
        ∑ t, (y (t,Sum.inl i) * (if g = h then b z g t j * c z h t k else 0) +
          a z h t i * (y (t,Sum.inr (Sum.inl j)) * c z h t k) +
          a z g t i * (b z g t j * y (t,Sum.inr (Sum.inr k)))) := by
    change (∑ q : Col, eval z (matP g h (i,j,k) q) * y q) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases he : g = h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [matP, he, a, b, c, apply_ite] <;> ring
  have cell_iff (z : Param → ℂ) (g h : G) :
      (∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (if g = h then b z g t j * c z h t k else 0) +
          a z h t i * (v t j * c z h t k) + a z g t i * (b z g t j * w t k))) ↔
        Function.Surjective ((matP g h).map (eval z)).mulVec := by
    constructor
    · intro hs T
      obtain ⟨u,v,w,ht⟩ := hs fun i j k => T (i,j,k)
      let y : Col → ℂ := fun q => q.2.elim (u q.1) (Sum.elim (v q.1) (w q.1))
      refine ⟨y, ?_⟩
      funext r
      obtain ⟨i,j,k⟩ := r
      exact (action z g h y i j k).trans (ht i j k).symm
    · intro hs T
      obtain ⟨y,hy⟩ := hs fun r => T r.1 r.2.1 r.2.2
      refine ⟨fun t i => y (t,Sum.inl i), fun t j => y (t,Sum.inr (Sum.inl j)),
        fun t k => y (t,Sum.inr (Sum.inr k)), ?_⟩
      intro i j k
      exact (congrFun hy (i,j,k)).symm.trans (action z g h y i j k)
  have separate (r : G × G) :
      ∃ z : Param → ℂ, Function.Surjective ((matP r.1 r.2).map (eval z)).mulVec := by
    obtain ⟨g,h⟩ := r
    by_cases he : g = h
    · subst h
      obtain ⟨aa,bb,cc,hh⟩ := diagonal_cell
      let z : Param → ℂ := fun t => t.2.elim (aa t.1.2) (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, (cell_iff z g g).mp ?_⟩
      have haa : a z g = aa := by funext t i; rfl
      have hbb : b z g = bb := by funext t j; rfl
      have hcc : c z g = cc := by funext t k; rfl
      simp only [haa, hbb, hcc]
      exact hh
    · obtain ⟨a₁,a₂,bb,cc,hh⟩ := off_diagonal_cell
      let z : Param → ℂ := fun t =>
        t.2.elim (fun i => if t.1.1 = g then a₁ t.1.2 i else a₂ t.1.2 i)
          (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, (cell_iff z g h).mp ?_⟩
      have ha1 : a z g = a₁ := by funext t i; simp [a, z]
      have ha2 : a z h = a₂ := by funext t i; simp [a, z, Ne.symm he]
      have hbb : b z g = bb := by funext t j; rfl
      have hcc : c z h = cc := by funext t k; rfl
      simp only [if_neg he, ha1, ha2, hbb, hcc]
      exact hh
  obtain ⟨z, _, hz⟩ := simultaneous_surjectivity (fun r : G × G => matP r.1 r.2) separate 1 one_ne_zero
  exact ⟨a z, b z, c z, fun g h => (cell_iff z g h).mpr (hz (g,h))⟩

private lemma three_even_spans (p : ℕ) :
    ∃ a : Fin (3*p) → Fin 3 → ℂ, ∃ b c : Fin (3*p) → Fin (2*p) → ℂ,
      ∀ T : Fin 3 → Fin (2*p) → Fin (2*p) → ℂ, ∃ u : Fin (3*p) → Fin 3 → ℂ,
        ∃ v w : Fin (3*p) → Fin (2*p) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
            a t i * (b t j * w t k)) := by
  classical
  obtain ⟨a, b, c, hc⟩ := three_even_common (Fin p)
  let pad (g : Fin p) (f : Fin 2 → ℂ) (i : Fin p × Fin 2) : ℂ := if g = i.1 then f i.2 else 0
  let er : Fin (3*p) ≃ Fin p × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let ei : Fin (2*p) ≃ Fin p × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let a₀ (t : Fin (3*p)) := a (er t).1 (er t).2
  let b₀ (t : Fin (3*p)) (j : Fin (2*p)) := pad (er t).1 (b (er t).1 (er t).2) (ei j)
  let c₀ (t : Fin (3*p)) (k : Fin (2*p)) := pad (er t).1 (c (er t).1 (er t).2) (ei k)
  refine ⟨a₀, b₀, c₀, ?_⟩
  intro T
  let T' : Fin 3 → (Fin p × Fin 2) → (Fin p × Fin 2) → ℂ := fun i j k => T i (ei.symm j) (ei.symm k)
  choose U V W hh using fun g h => hc g h (fun i j k => T' i (g,j) (h,k))
  let u : Fin p × Fin 3 → Fin 3 → ℂ := fun t => U t.1 t.1 t.2
  let v : Fin p × Fin 3 → (Fin p × Fin 2) → ℂ := fun t j => V j.1 t.1 t.2 j.2
  let w : Fin p × Fin 3 → (Fin p × Fin 2) → ℂ := fun t k => W t.1 k.1 t.2 k.2
  have hu : ∀ i (j k : Fin p × Fin 2),
      T' i j k = ∑ t : Fin p × Fin 3, (u t i * (pad t.1 (b t.1 t.2) j * pad t.1 (c t.1 t.2) k) +
        a t.1 t.2 i * (v t j * pad t.1 (c t.1 t.2) k) +
        a t.1 t.2 i * (pad t.1 (b t.1 t.2) j * w t k)) := by
    rintro i ⟨g,j⟩ ⟨h,k⟩
    rw [hh g h i j k]
    by_cases he : g = h
    · subst h
      simp [Fintype.sum_prod_type, pad, u, v, w, Finset.sum_add_distrib, ite_mul, mul_ite,
        Finset.sum_ite_irrel]
    · simp [Fintype.sum_prod_type, pad, u, v, w, he, Ne.symm he, Finset.sum_add_distrib,
        ite_mul, mul_ite, Finset.sum_ite_irrel]
  refine ⟨fun t => u (er t), fun t j => v (er t) (ei j), fun t k => w (er t) (ei k), ?_⟩
  intro i j k
  have h := hu i (ei j) (ei k)
  simp only [T', Equiv.symm_apply_apply] at h
  exact h.trans ((er.sum_comp fun t => u t i * (pad t.1 (b t.1 t.2) (ei j) * pad t.1 (c t.1 t.2) (ei k)) +
    a t.1 t.2 i * (v t (ei j) * pad t.1 (c t.1 t.2) (ei k)) +
    a t.1 t.2 i * (pad t.1 (b t.1 t.2) (ei j) * w t (ei k))).symm)

private lemma three_even_ceil (p : ℕ) (hp : 1 ≤ p) :
    (3*(2*p)*(2*p)) ⌈/⌉ (3+2*p+2*p-2) = 3*p := by
  have h1 : 3*(2*p)*(2*p) = 12*p^2 := by ring
  have h2 : 3+2*p+2*p-2 = 4*p+1 := by omega
  rw [h1, h2]
  have hd : 0 < 4*p+1 := by omega
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr (by nlinarith))
  by_contra! h
  have hle : 12*p^2 ⌈/⌉ (4*p+1) ≤ 3*p-1 := by omega
  have hbad := (ceilDiv_le_iff_le_mul hd).mp hle
  have hp' : 3*p-1+1 = 3*p := by omega
  nlinarith [congrArg (fun k : ℕ => (4*p+1)*k) hp']

private lemma three_even_witness (p : ℕ) (hp : 2 ≤ p) :
    let r := 3*(2*p)*(2*p) ⌈/⌉ (3+2*p+2*p-2)
    let D := 2*(3*(2*p)*(2*p))+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin (2*p) → Fin D, ∃ z : Fin r → Fin (2*p) → Fin D,
      ∀ T : Fin 3 → Fin (2*p) → Fin (2*p) → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin (2*p) → ℂ,
        ∃ w : Fin r → Fin (2*p) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  dsimp only
  rw [three_even_ceil p (by omega)]
  exact CriticalReduction.bounded_of_witness (a := 3) (b := 2*p) (c := 2*p) (r := 3*p)
    (three_even_spans p)

end ThreeEvenSection

section FourSquare

/-- The square-ended four-slice family: bounded integer factor vectors at the
predicted rank whose tangent spaces span all tensor coordinates. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let r := 4*m*m ⌈/⌉ (4+m+m-2)
    let D := 2*(4*m*m)+1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

end FourSquare

section StrictInteriorRemainder

/-- The remaining strict-interior formats outside the excluded odd three-slice
squares, the even three-slice squares, the four-slice squares, and the five-slice squares. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a-1)*(b-1) →
    (b = c → 6 ≤ a) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

end StrictInteriorRemainder

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.H2 := by
  intro h1 h2 a b c ha hab hbc hcrit hexc hnot5sq
  by_cases hedge : c = (a - 1) * (b - 1)
  · exact boundary_witness ha (by omega) hedge
  have hlt : c < (a - 1) * (b - 1) := lt_of_le_of_ne hcrit hedge
  by_cases hsq : b = c
  · subst c
    by_cases ha3 : a = 3
    · subst a
      have heven : b % 2 = 0 := by
        by_contra hodd
        have hbad : (3, b, b) = (3, 2 * (b / 2) + 1, 2 * (b / 2) + 1) := by
          simp only [Prod.mk.injEq, true_and]
          exact ⟨by omega, by omega⟩
        exact hexc (b / 2) hbad
      obtain ⟨p, hp⟩ : ∃ p, b = 2 * p := ⟨b / 2, by omega⟩
      subst b
      exact three_even_witness p (by omega)
    · by_cases ha4 : a = 4
      · subst a
        exact h1 b hab
      · by_cases ha5 : a = 5
        · subst a
          rcases hnot5sq with h5 | hneq
          · exact absurd rfl h5
          · exact absurd rfl hneq
        · exact h2 a b b ha hab le_rfl hlt (fun _ => by omega)
  · exact h2 a b c ha hab hbc hlt (fun h => absurd h hsq)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3
