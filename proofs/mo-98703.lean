import OMAStatements.S_mo_98703

/-!
# Optimal emission probabilities under two normalization constraints
Credit: @Oceanswave

Row and column prices are obtained by maximizing the product of their sums,
raised to the observed counts, over a single simplex. The one-sided
derivatives toward its vertices give the marginal constraints. Any deficits
are filled only where both prices vanish. The scalar exponential tangent
inequality then characterizes all maximizers, including boundary points.
-/

namespace EmissionProof
open Finset BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private def L (c x : Matrix I I ℝ) : ℝ := ∏ p : I×I, (x p.1 p.2) ^ (c p.1 p.2)
private def mass (c : Matrix I I ℝ) := ∑ p : I×I, c p.1 p.2
private def certificate (c x : Matrix I I ℝ) (a b : I → ℝ) : Prop :=
  ∀ i j, 0 ≤ a i+b j ∧ c i j = x i j*(a i+b j)

private lemma scalar {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    y^(x*w) ≤ x^(x*w)*Real.exp (w*(y-x)) ∧
    (y*w ≠ x*w → y^(x*w) < x^(x*w)*Real.exp (w*(y-x))) := by
  rcases hw.eq_or_lt with rfl | wp
  · simp
  by_cases eq : y=x
  · subst y; simp
  suffices H : y^(x*w) < x^(x*w)*Real.exp (w*(y-x)) from ⟨H.le,fun _ => H⟩
  rcases hx.eq_or_lt with rfl | xp
  · have yp : 0 < y := lt_of_le_of_ne hy (Ne.symm eq)
    simp [Real.one_lt_exp_iff,wp,yp]
  rcases hy.eq_or_lt with rfl | yp
  · rw [Real.zero_rpow (mul_pos xp wp).ne']
    positivity
  have hlog := Real.log_lt_sub_one_of_pos (div_pos yp xp) (by
    intro e; exact eq ((div_eq_one_iff_eq xp.ne').mp e))
  rw [Real.log_div yp.ne' xp.ne'] at hlog
  have arg := mul_lt_mul_of_pos_right hlog (mul_pos xp wp)
  rw [Real.rpow_def_of_pos yp,Real.rpow_def_of_pos xp,← Real.exp_add,Real.exp_lt_exp]
  calc
    _ < Real.log x*(x*w)+(y/x-1)*(x*w) := by linarith
    _ = _ := by field_simp

private lemma balance (a b : I → ℝ) {x : Matrix I I ℝ} (hx : x ∈ doublyStochastic ℝ I) :
    ∑ p : I×I, (a p.1+b p.2)*x p.1 p.2 = ∑ i, a i + ∑ j, b j := by
  simp only [Fintype.sum_prod_type,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.mul_sum,sum_row_of_mem_doublyStochastic hx,mul_one]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,sum_col_of_mem_doublyStochastic hx,mul_one]

private lemma basepos {x w : ℝ} (hx : 0 ≤ x) : 0 < x^(x*w) := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact Real.rpow_pos_of_pos h _

private lemma comparison {c x y : Matrix I I ℝ} {a b : I → ℝ}
    (hx : x ∈ doublyStochastic ℝ I) (hy : y ∈ doublyStochastic ℝ I) (cert : certificate c x a b) :
    L c y ≤ L c x ∧ (L c x ≤ L c y → certificate c y a b) := by
  let w := fun p : I×I => a p.1+b p.2
  let U := fun p : I×I => (x p.1 p.2)^(c p.1 p.2)*Real.exp (w p*(y p.1 p.2-x p.1 p.2))
  let Y := fun p : I×I => (y p.1 p.2)^(c p.1 p.2)
  have gap : ∑ p, w p*(y p.1 p.2-x p.1 p.2) = 0 := by
    simp only [w,mul_sub,Finset.sum_sub_distrib,balance a b hx,balance a b hy,sub_self]
  have product : ∏ p, U p = L c x := by
    simp only [U,Finset.prod_mul_distrib,← Real.exp_sum,gap,Real.exp_zero,mul_one,L]
  have H (p : I×I) : Y p ≤ U p ∧ (c p.1 p.2 ≠ y p.1 p.2*w p → Y p < U p) := by
    obtain ⟨hw,hc⟩ := cert p.1 p.2
    obtain ⟨leq,strict⟩ := scalar (hx.1 p.1 p.2) (hy.1 p.1 p.2) hw
    dsimp [Y,U,w]; rw [hc]
    exact ⟨leq,fun h => strict (Ne.symm h)⟩
  have Yn (p : I×I) : 0 ≤ Y p := Real.rpow_nonneg (hy.1 _ _) _
  have Xp : 0 < L c x := by
    apply Finset.prod_pos
    intro p _
    rw [(cert p.1 p.2).2]
    exact basepos (hx.1 _ _)
  constructor
  · rw [← product]
    exact Finset.prod_le_prod (fun p _ => Yn p) (fun p _ => (H p).1)
  · intro ge i j
    refine ⟨(cert i j).1,?_⟩
    by_contra bad
    have Yp (p : I×I) : 0 < Y p := by
      by_contra! h
      have z := le_antisymm h (Yn p)
      have zy : L c y = 0 := Finset.prod_eq_zero (Finset.mem_univ p) z
      linarith
    have lt := Finset.prod_lt_prod (fun p (_ : p ∈ Finset.univ) => Yp p)
      (fun p _ => (H p).1) ⟨(i,j),Finset.mem_univ _,(H (i,j)).2 bad⟩
    exact (not_lt_of_ge ge) (lt.trans_eq product)

open Filter Set
open scoped Topology

private abbrev Prices (I : Type*) := (I ⊕ I) → ℝ
private def price (q : Prices I) (p : I×I) := q (.inl p.1)+q (.inr p.2)
private def D (c : Matrix I I ℝ) (q : Prices I) := ∏ p : I×I, (price q p)^(c p.1 p.2)
private def rate (c : Matrix I I ℝ) (q : Prices I) (p : I×I) := c p.1 p.2 / price q p

private lemma factor_deriv {w z c : ℝ} (hc : 0 ≤ c) (wp : 0<c → 0<w) :
    HasDerivAt (fun t : ℝ => (w+t*(z-w))^c) (w^c*(c/w*(z-w))) 0 := by
  rcases hc.eq_or_lt with rfl | cp
  · simpa using (hasDerivAt_const (0:ℝ) (1:ℝ))
  have h := (hasDerivAt_const (0:ℝ) w).add ((hasDerivAt_id (0:ℝ)).mul_const (z-w))
  have H := h.rpow_const (p:=c) (Or.inl (by simpa using (wp cp).ne'))
  convert H using 1 <;> simp [Real.rpow_sub (wp cp)] <;> ring

private lemma prod_deriv {J : Type*} (s : Finset J) (f : J → ℝ → ℝ) (v : J → ℝ)
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f j 0*v j) 0) :
    HasDerivAt (fun t => ∏ j ∈ s, f j t) ((∏ j ∈ s, f j 0)*(∑ j ∈ s, v j)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    rw [show (f a 0 * ∏ j ∈ s, f j 0) * (v a + ∑ j ∈ s, v j) =
        (f a 0*v a)*(∏ j ∈ s, f j 0) + f a 0*((∏ j ∈ s, f j 0)*(∑ j ∈ s, v j)) by ring]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))


private lemma right_max {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt f v 0)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ f 0) : v ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,h₁] with t ht hlt
  have hp : 0<t := ht
  simp only [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr (hm t ⟨hp.le,hlt.le⟩))

private lemma direction {c : Matrix I I ℝ} (hc : ∀ i j, 0 ≤ c i j) {q : Prices I}
    (hq : q ∈ stdSimplex ℝ (I⊕I)) (hqmax : IsMaxOn (D c) (stdSimplex ℝ (I⊕I)) q)
    (dp : 0 < D c q) (z : Prices I) (hz : z ∈ stdSimplex ℝ (I⊕I)) :
    (∑ p, rate c q p * price z p) ≤ mass c := by
  have wn (p : I×I) : 0 ≤ price q p := add_nonneg (hq.1 _) (hq.1 _)
  have wp (p : I×I) (cp : 0<c p.1 p.2) : 0<price q p := by
    by_contra! h
    have hzero := le_antisymm h (wn p)
    have : D c q = 0 := Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hzero, Real.zero_rpow cp.ne'])
    linarith
  let f := fun (p : I×I) (t : ℝ) => (price q p+t*(price z p-price q p))^(c p.1 p.2)
  let v := fun p => rate c q p*(price z p-price q p)
  have hd := prod_deriv Finset.univ f v (by
    intro p _
    simpa only [f,v,rate,zero_mul,add_zero] using factor_deriv (z:=price z p) (hc _ _) (wp p))
  have f0 : (∏ p, f p 0) = D c q := by simp [f,D]
  have hm (t : ℝ) (ht : t ∈ Set.Icc 0 1) : (∏ p, f p t) ≤ ∏ p, f p 0 := by
    let u : Prices I := (1-t) • q + t • z
    have hu : u ∈ stdSimplex ℝ (I⊕I) := convex_stdSimplex ℝ (I⊕I) hq hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [f0]
    apply le_trans _ (hqmax hu)
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro p _
    change (price q p+t*(price z p-price q p))^_ = (price u p)^_
    congr 1
    simp [u,price]; ring
  have out := right_max hd hm
  rw [f0] at out
  have hsum := nonpos_of_mul_nonpos_right out dp
  have fit (p : I×I) : rate c q p*price q p = c p.1 p.2 := by
    rcases (hc p.1 p.2).eq_or_lt with e | pos
    · simp [rate,←e]
    · exact div_mul_cancel₀ _ (wp p pos).ne'
  simpa only [v,mul_sub,fit,Finset.sum_sub_distrib,sub_nonpos,mass] using hsum

private lemma optimizer [Nonempty I] {c : Matrix I I ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    ∃ q ∈ stdSimplex ℝ (I⊕I), IsMaxOn (D c) (stdSimplex ℝ (I⊕I)) q ∧ 0 < D c q := by
  let q₀ : Prices I := fun _ => (Fintype.card (I⊕I):ℝ)⁻¹
  have cardpos : (0:ℝ)<Fintype.card (I⊕I) := by exact_mod_cast Fintype.card_pos
  have hq₀ : q₀ ∈ stdSimplex ℝ (I⊕I) := by
    refine ⟨fun _ => (inv_pos.mpr cardpos).le,?_⟩
    simp [q₀,nsmul_eq_mul,cardpos.ne']
  have W : Continuous (D c) := by
    apply continuous_finsetProd
    intro p _
    exact (Real.continuous_rpow_const (hc _ _)).comp ((continuous_apply _).add (continuous_apply _))
  obtain ⟨q,hq,h⟩ := (isCompact_stdSimplex ℝ (I⊕I)).exists_isMaxOn ⟨_,hq₀⟩ W.continuousOn
  refine ⟨q,hq,h,lt_of_lt_of_le ?_ (h hq₀)⟩
  apply Finset.prod_pos
  intro p _
  apply Real.rpow_pos_of_pos
  exact add_pos (inv_pos.mpr cardpos) (inv_pos.mpr cardpos)

private lemma fill {c x : Matrix I I ℝ} {a b : I → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (row : ∀ i, ∑ j, x i j ≤ 1) (col : ∀ j, ∑ i, x i j ≤ 1)
    (fit : ∀ i j, x i j*(a i+b j)=c i j) (budget : (∑ i, a i)+(∑ j, b j)=mass c) :
    ∃ y ∈ doublyStochastic ℝ I, certificate c y a b := by
  let r := fun i => 1-∑ j, x i j
  let s := fun j => 1-∑ i, x i j
  have rn (i) : 0 ≤ r i := sub_nonneg.mpr (row i)
  have sn (j) : 0 ≤ s j := sub_nonneg.mpr (col j)
  have total : (∑ i, r i) = ∑ j, s j := by
    simp only [r,s,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=fun i j => x i j)]
  have split : (∑ i, a i*(∑ j, x i j)) + ∑ j, b j*(∑ i, x i j) = mass c := by
    unfold mass
    simp only [← fit,Fintype.sum_prod_type,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have slack : (∑ i, a i*r i) + ∑ j, b j*s j = 0 := by
    simp only [r,s,mul_sub,mul_one,Finset.sum_sub_distrib]; linarith
  have ar (i) : a i*r i=0 := by
    have := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => a k*r k)
      (fun k _ => mul_nonneg (ha k) (rn k)) (Finset.mem_univ i)
    have := Finset.sum_nonneg (s:=Finset.univ) (f:=fun k => b k*s k) (fun k _ => mul_nonneg (hb k) (sn k))
    linarith [mul_nonneg (ha i) (rn i)]
  have bs (j) : b j*s j=0 := by
    have := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => b k*s k)
      (fun k _ => mul_nonneg (hb k) (sn k)) (Finset.mem_univ j)
    have := Finset.sum_nonneg (s:=Finset.univ) (f:=fun k => a k*r k) (fun k _ => mul_nonneg (ha k) (rn k))
    linarith [mul_nonneg (hb j) (sn j)]
  let m := ∑ i, r i
  have mn : 0 ≤ m := Finset.sum_nonneg (fun i _ => rn i)
  by_cases hm : m=0
  · have rz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => rn i)).mp hm
    have sz := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sn j)).mp (total.symm.trans hm)
    exact ⟨x,mem_doublyStochastic_iff_sum.2 ⟨hx,fun i => by have := rz i (Finset.mem_univ i); dsimp [r] at this; linarith,
      fun j => by have := sz j (Finset.mem_univ j); dsimp [s] at this; linarith⟩,
      fun i j => ⟨add_nonneg (ha i) (hb j),(fit i j).symm⟩⟩
  · let y : Matrix I I ℝ := fun i j => x i j + r i*s j/m
    refine ⟨y,mem_doublyStochastic_iff_sum.2 ⟨fun i j => add_nonneg (hx i j)
      (div_nonneg (mul_nonneg (rn i) (sn j)) mn),?_,?_⟩,?_⟩
    · intro i
      simp only [y,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
      rw [←total]; change (∑ j, x i j) + r i*m/m = 1
      rw [mul_div_cancel_right₀ _ hm]; dsimp [r]; ring
    · intro j
      simp only [y,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
      change (∑ i, x i j)+m*s j/m=1
      rw [mul_comm m,mul_div_cancel_right₀ _ hm]; dsimp [s]; ring
    · intro i j
      refine ⟨add_nonneg (ha i) (hb j),?_⟩
      change _ = (x i j+r i*s j/m)*(a i+b j)
      rw [add_mul,fit,eq_comm,add_eq_left]
      have z : r i*s j*(a i+b j)=0 := by linear_combination s j*ar i + r i*bs j
      linear_combination z / m

private lemma get_certificate {c : Matrix I I ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    ∃ x ∈ doublyStochastic ℝ I, ∃ a b, certificate c x a b := by
  classical
  have nT : 0 ≤ mass c := Finset.sum_nonneg (fun p _ => hc p.1 p.2)
  rcases nT.eq_or_lt with zero | pos
  · have h := (Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ (Finset.univ : Finset (I×I))) => hc p.1 p.2)).1 zero.symm
    refine ⟨1,(doublyStochastic ℝ I).one_mem,0,0,?_⟩
    intro i j
    simpa using h (i,j) (Finset.mem_univ _)
  · cases isEmpty_or_nonempty I with
    | inl emp =>
      exfalso; simpa [mass] using pos
    | inr ne =>
      obtain ⟨q,hq,hm,dp⟩ := optimizer hc
      let T := mass c
      let x : Matrix I I ℝ := fun i j => rate c q (i,j)/T
      let a := fun i => T*q (.inl i)
      let b := fun j => T*q (.inr j)
      have wn (p : I×I) : 0 ≤ price q p := add_nonneg (hq.1 _) (hq.1 _)
      have fit (i j) : x i j*(a i+b j)=c i j := by
        have F : rate c q (i,j)*price q (i,j)=c i j := by
          by_cases w : price q (i,j)=0
          · by_cases v : c i j=0
            · simp [rate,w,v]
            · have zz : D c q = 0 := Finset.prod_eq_zero (Finset.mem_univ (i,j)) (by
                change (price q (i,j))^(c i j)=0
                rw [w,Real.zero_rpow v])
              linarith
          · exact div_mul_cancel₀ _ w
        change (rate c q (i,j)/T)*(T*q (.inl i)+T*q (.inr j))=_
        rw [←mul_add]
        change _ / T * (T * price q (i,j)) = _
        rw [←mul_assoc,div_mul_cancel₀ _ pos.ne',F]
      have rows (i : I) : ∑ j, x i j ≤ 1 := by
        have H := direction hc hq hm dp _ (single_mem_stdSimplex ℝ (Sum.inl i : I⊕I))
        simp [price,Pi.single_apply,Fintype.sum_prod_type,Finset.sum_ite_irrel,eq_comm] at H
        change (∑ j, rate c q (i,j)/T) ≤ 1
        rw [← Finset.sum_div,div_le_iff₀ pos,one_mul]
        rw [Finset.sum_comm] at H
        simpa using H
      have cols (j : I) : ∑ i, x i j ≤ 1 := by
        have H := direction hc hq hm dp _ (single_mem_stdSimplex ℝ (Sum.inr j : I⊕I))
        simp [price,Pi.single_apply,Fintype.sum_prod_type,Finset.sum_ite_irrel,eq_comm] at H
        change (∑ i, rate c q (i,j)/T) ≤ 1
        rw [← Finset.sum_div,div_le_iff₀ pos,one_mul]
        exact H
      have budget : (∑ i, a i)+(∑ j,b j)=T := by
        simp only [a,b,← Finset.mul_sum,←mul_add,← Fintype.sum_sum_type,hq.2,mul_one]
      obtain ⟨y,hy,hcert⟩ := fill (fun i j => div_nonneg (div_nonneg (hc i j) (wn (i,j))) pos.le)
        (fun i => mul_nonneg pos.le (hq.1 (.inl i))) (fun j => mul_nonneg pos.le (hq.1 (.inr j))) rows cols fit budget
      exact ⟨y,hy,a,b,hcert⟩

end
end EmissionProof

open OMA.S_mo_98703 EmissionProof

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n c hc
  obtain ⟨x,hx,a,b,cert⟩ := get_certificate hc
  have eqL (y : Matrix (Fin n) (Fin n) ℝ) : emissionLikelihood c y = L c y := by
    simp [emissionLikelihood,L,Fintype.prod_prod_type]
  constructor
  · refine ⟨x,hx,fun y hy => ?_⟩
    simpa only [eqL] using (comparison hx hy cert).1
  · intro y hy
    constructor
    · intro upper
      exact ⟨a,b,(comparison hx hy cert).2 (by simpa only [eqL] using upper x hx)⟩
    · rintro ⟨a',b',cert'⟩ z hz
      simpa only [eqL] using (comparison hy hz (a:=a') (b:=b') cert').1
