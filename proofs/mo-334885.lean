import OMAStatements.S_mo_334885

namespace OMA.S_mo_334885
open Polynomial Set

private lemma alternating_degree (p : ℝ[X]) (k : ℕ) (x : ℕ → ℝ) (hx : StrictMono x)
    (ha : ∀ i < k, p.eval (x i) * p.eval (x (i+1)) < 0) : k ≤ p.natDegree := by
  classical
  by_cases hk : k=0
  · simp [hk]
  have hp : p≠0 := by
    intro h; have z:=ha 0 (by omega); simp [h] at z
  have get (i : Fin k) : ∃ t ∈ Ioo (x i.val) (x (i.val+1)), p.eval t=0 := by
    rcases mul_neg_iff.mp (ha _ i.isLt) with h|h
    · exact intermediate_value_Ioo' (hx (Nat.lt_succ_self _)).le p.continuous.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo (hx (Nat.lt_succ_self _)).le p.continuous.continuousOn ⟨h.1,h.2⟩
  choose t ht hz using get
  have hmono : StrictMono t := fun i j hij =>
    (ht i).2.trans_le ((hx.monotone (show i.val+1≤j.val from hij)).trans (ht j).1.le)
  have incl : Finset.univ.image t ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz i))
  have hcard := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ hmono.injective] at hcard
  simpa using hcard.trans (Multiset.toFinset_card_le _ |>.trans p.card_roots')

lemma degree_obstruction (f g : ℤ[X]) (s : ℕ)
    (hneg : ∀ r : ℕ, r<s → f.eval (6*(r:ℤ)+1) < g.eval (6*(r:ℤ)+1))
    (hpos : ∀ r : ℕ, r<s → g.eval (6*(r:ℤ)+4) < f.eval (6*(r:ℤ)+4)) :
    2*s-1 ≤ max f.natDegree g.natDegree := by
  let p := (f-g).map (Int.castRingHom ℝ)
  let x (i : ℕ) : ℝ := 3*(i:ℝ)+1
  have he (i : ℕ) : p.eval (x i) = (f.eval (3*(i:ℤ)+1) - g.eval (3*(i:ℤ)+1) : ℤ) := by
    have h := Polynomial.eval_map_apply (p := f-g) (Int.castRingHom ℝ) (3*(i:ℤ)+1)
    simpa [p,x] using h
  apply (alternating_degree p (2*s-1) x (fun i j hij => by dsimp [x]; exact_mod_cast (by omega : 3*i+1<3*j+1)) ?_).trans
  · exact (natDegree_map_le).trans (natDegree_sub_le f g)
  · intro i hi
    rw [he,he]
    obtain ⟨r,hr | hr⟩ := Nat.even_or_odd' i
    · subst i
      have e₁ := hneg r (by omega)
      have e₂ := hpos r (by omega)
      exact_mod_cast (show (f.eval (3*(2*(r:ℤ))+1) - g.eval (3*(2*(r:ℤ))+1)) *
          (f.eval (3*(2*(r:ℤ)+1)+1) - g.eval (3*(2*(r:ℤ)+1)+1)) < 0 by
        rw [show 3*(2*(r:ℤ))+1=6*r+1 by ring, show 3*(2*(r:ℤ)+1)+1=6*r+4 by ring]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr e₁) (sub_pos.mpr e₂))
    · subst i
      have e₁ := hpos r (by omega)
      have e₂ := hneg (r+1) (by omega)
      exact_mod_cast (show (f.eval (3*(2*(r:ℤ)+1)+1) - g.eval (3*(2*(r:ℤ)+1)+1)) *
          (f.eval (3*(2*(r:ℤ)+1+1)+1) - g.eval (3*(2*(r:ℤ)+1+1)+1)) < 0 by
        push_cast at e₂
        rw [show 3*(2*(r:ℤ)+1)+1=6*r+4 by ring, show 3*(2*(r:ℤ)+1+1)+1=6*(r+1)+1 by ring]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr e₁) (sub_neg.mpr e₂))

end OMA.S_mo_334885

namespace OMA.S_mo_334885
open Polynomial
private def leftNode (i : ℕ) : ℤ :=
  ((6*(i/4)+(if i%4<2 then i%4+1 else 2*(i%4)) : ℕ) : ℤ)
private def rightNode (i : ℕ) : ℤ :=
  ((6*(i/4)+(if i%4=0 then 1 else i%4+3) : ℕ) : ℤ)
private theorem left_inc : StrictMono leftNode := by
  intro i j hij
  unfold leftNode
  split_ifs <;> omega
private theorem right_inc : StrictMono rightNode := by
  intro i j hij
  unfold rightNode
  split_ifs <;> omega
theorem block_obstruction (s : ℕ) :
    ∃ a b : Fin (4*s) → ℤ, StrictMono a ∧ StrictMono b ∧
      (∀ i, 0 < a i ∧ a i < 6*(s:ℤ)+1) ∧ (∀ i, 0 < b i ∧ b i < 6*(s:ℤ)+1) ∧
      ∀ f g : ℤ[X], interlaces a b f g → 2*s-1 ≤ max f.natDegree g.natDegree := by
  refine ⟨fun i => leftNode i, fun i => rightNode i, left_inc.comp Fin.val_strictMono,
    right_inc.comp Fin.val_strictMono, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    dsimp [leftNode]
    split_ifs <;> omega
  · intro i
    have hi := i.isLt
    dsimp [rightNode]
    split_ifs <;> omega
  · intro f g h
    apply degree_obstruction
    · intro r hr
      have h₀ := h.1 (⟨4*r,by omega⟩ : Fin (4*s))
      simpa [leftNode,rightNode,Nat.mul_comm 4 r] using h₀
    · intro r hr
      have h₁ := h.2 (⟨4*r+1,by omega⟩ : Fin (4*s)) (⟨4*r+2,by omega⟩ : Fin (4*s)) (by
        change 4*r+1 < 4*r+2
        omega)
      have eq₁ : rightNode (4*r+1) = 6*(r:ℤ)+4 := by unfold rightNode; split_ifs <;> omega
      have eq₂ : leftNode (4*r+2) = 6*(r:ℤ)+4 := by unfold leftNode; split_ifs <;> omega
      change g.eval (rightNode (4*r+1)) < f.eval (leftNode (4*r+2)) at h₁
      simpa only [eq₁,eq₂] using h₁
end OMA.S_mo_334885

namespace OMA.S_mo_334885
open Polynomial Finset
private def den {t : ℕ} (a : Fin t → ℤ) (i : Fin t) : ℤ :=
  ∏ j ∈ univ.erase i, (a i-a j)
private noncomputable def num {t : ℕ} (a : Fin t → ℤ) (i : Fin t) : ℤ[X] :=
  ∏ j ∈ univ.erase i, (X-C (a j))
private def total {t : ℕ} (a : Fin t → ℤ) : ℤ := ∏ i, den a i
private def weight {t : ℕ} (a b : Fin t → ℤ) (i : Fin t) : ℤ :=
  total a * (total b)^2 * ∏ j ∈ univ.erase i, den a j
private noncomputable def interp {t : ℕ} (a b : Fin t → ℤ) (v : Fin t → ℤ) : ℤ[X] :=
  ∑ i, C (v i * weight a b i)*num a i

private lemma total_ne {t : ℕ} (a : Fin t → ℤ) (ha : StrictMono a) : total a ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha.injective h).symm)

private lemma interp_val {t : ℕ} (a b : Fin t → ℤ) (v : Fin t → ℤ) (i : Fin t) :
    (interp a b v).eval (a i) = v i*(total a*total b)^2 := by
  simp only [interp,eval_finsetSum,eval_mul,eval_C]
  rw [sum_eq_single i]
  · have hnum : (num a i).eval (a i)=den a i := by simp [num,den,eval_prod]
    rw [hnum]
    have he := prod_erase_mul univ (den a) (mem_univ i)
    change (∏ j ∈ univ.erase i, den a j)*den a i=total a at he
    dsimp [weight]
    linear_combination v i*total a*(total b)^2*he
  · intro j _ hji
    have hzero : (num a j).eval (a i)=0 := by
      rw [num,eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hji.symm,mem_univ _⟩) (by simp)
    simp [hzero]
  · simp

private lemma interp_degree {t : ℕ} (a b v : Fin t → ℤ) : (interp a b v).natDegree ≤ t-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le ..).trans
  unfold num
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  exact le_rfl

private lemma product_bound {ι : Type*} (s : Finset ι) (f : ι → ℤ) (B : ℤ) (t : ℕ)
    (hB : 1 ≤ B) (hc : s.card ≤ t) (hf : ∀ i ∈ s, |f i|≤B) : |∏ i ∈ s, f i| ≤ B^t := by
  rw [Finset.abs_prod]
  calc
    ∏ i ∈ s, |f i| ≤ ∏ _i ∈ s, B := prod_le_prod (fun _ _ => abs_nonneg _) hf
    _ = B^s.card := prod_const B
    _ ≤ B^t := pow_le_pow_right₀ hB hc

private lemma linear_coeff {t : ℕ} (M : ℤ) (hM : 1 ≤ M) (a : Fin t → ℤ)
    (ha : ∀ i, 0<a i ∧ a i < M) (s : Finset (Fin t)) (k : ℕ) :
    |(∏ i ∈ s, (X-C (a i) : ℤ[X])).coeff k| ≤ (M+1)^s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,mul_comm, mul_sub,coeff_sub,coeff_mul_C,pow_succ]
    have ham : |a i| ≤ M := by rw [abs_of_pos (ha i).1]; exact (ha i).2.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h2 := mul_le_mul (ih k) ham (abs_nonneg _) (by positivity)
    have h1 : |((∏ j ∈ s, (X-C (a j) : ℤ[X]))*X).coeff k| ≤ (M+1)^s.card := by
      cases k with
      | zero => simp; positivity
      | succ k => rw [coeff_mul_X]; exact ih k
    linarith

private lemma interp_height {t : ℕ} (M : ℤ) (hM : 1 ≤ M) (a b v : Fin t → ℤ)
    (ha : ∀ i, 0<a i ∧ a i < M) (hb : ∀ i, 0<b i ∧ b i < M)
    (hv : ∀ i, |v i| ≤ 2*(t:ℤ)+1) (k : ℕ) : |(interp a b v).coeff k| ≤ heightBound t M := by
  let Q := M+1
  have hQ : 1 ≤ Q := by dsimp [Q]; omega
  have hden (x : Fin t → ℤ) (hx : ∀ i,0<x i ∧ x i<M) (i : Fin t) : |den x i| ≤ Q^t := by
    apply product_bound _ _ _ _ hQ (by simp)
    intro j _
    apply abs_le.mpr
    have h1 := hx i
    have h2 := hx j
    dsimp [Q]
    omega
  have hprod (x : Fin t → ℤ) (hx : ∀ i,0<x i ∧ x i<M) (s : Finset (Fin t)) :
      |∏ j ∈ s, den x j| ≤ (Q^t)^t :=
    product_bound _ _ _ _ (one_le_pow₀ hQ) (by simpa using s.card_le_univ) (fun j _ => hden _ hx j)
  let B := (Q^t)^t
  have hW (i : Fin t) : |weight a b i| ≤ B*B^2*B := by
    simp only [weight,abs_mul,abs_pow]
    apply mul_le_mul _ (hprod a ha _) (abs_nonneg _) (by dsimp [B,Q]; positivity)
    exact mul_le_mul (hprod a ha univ) (pow_le_pow_left₀ (abs_nonneg _) (hprod b hb univ) 2)
      (sq_nonneg _) (by dsimp [B,Q]; positivity)
  have hnum (i : Fin t) : |(num a i).coeff k| ≤ Q^t := by
    exact (linear_coeff M hM a ha (univ.erase i) k).trans (pow_le_pow_right₀ hQ (by simp))
  simp only [interp,finsetSum_coeff,coeff_C_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i : Fin t) : |v i * weight a b i * (num a i).coeff k| ≤ (2*(t:ℤ)+1)*(B*B^2*B)*Q^t := by
    simp only [abs_mul]
    apply mul_le_mul _ (hnum i) (abs_nonneg _) (by dsimp [B,Q]; positivity)
    exact mul_le_mul (hv i) (hW i) (abs_nonneg _) (by positivity)
  refine (sum_le_sum fun i _ => hterm i).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,heightBound]
  have he : B*B^2*B*Q^t=Q^(4*t*t+t) := by
    dsimp [B]
    rw [←pow_mul,←pow_mul]
    ring_nf
  dsimp only [Q] at he ⊢
  linear_combination (t:ℤ)*(2*t+1)*he

lemma upper_interlacing (t : ℕ) (M : ℤ) (hM : 1 ≤ M) (a b : Fin t → ℤ)
    (ha : StrictMono a) (hb : StrictMono b) (har : ∀ i,0<a i ∧ a i<M) (hbr : ∀ i,0<b i ∧ b i<M) :
    ∃ f g : ℤ[X], interlaces a b f g ∧ max f.natDegree g.natDegree ≤ t-1 ∧
      ∀ k, max |f.coeff k| |g.coeff k| ≤ heightBound t M := by
  let v (i : Fin t) : ℤ := 2*i.val
  let w (i : Fin t) : ℤ := 2*i.val+1
  have hD : 0 < (total a*total b)^2 := sq_pos_of_ne_zero (mul_ne_zero (total_ne a ha) (total_ne b hb))
  refine ⟨interp a b v,interp b a w,⟨?_,?_⟩,max_le (interp_degree ..) (interp_degree ..),?_⟩
  · intro i
    rw [interp_val,interp_val,mul_comm (total b) (total a)]
    apply mul_lt_mul_of_pos_right _ hD
    dsimp [v,w]; omega
  · intro i j hij
    rw [interp_val,interp_val,mul_comm (total b) (total a)]
    apply mul_lt_mul_of_pos_right _ hD
    change i.val < j.val at hij
    dsimp [w,v]; omega
  · intro k
    apply max_le
    · apply interp_height M hM a b v har hbr _ k
      intro i
      rw [abs_of_nonneg (by dsimp [v]; positivity)]
      dsimp [v]; omega
    · apply interp_height M hM b a w hbr har _ k
      intro i
      rw [abs_of_nonneg (by dsimp [w]; positivity)]
      dsimp [w]; omega
end OMA.S_mo_334885

open OMA.S_mo_334885
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334885.main := by
  refine ⟨?_,fun ℓ => block_obstruction (2^ℓ)⟩
  intro t M hM a b ha hb har hbr
  have hupper := fun h₁ h₂ => upper_interlacing t M hM a b h₁ h₂ har hbr
  refine ⟨⟨?_,?_⟩,hupper⟩
  · rintro ⟨f,g,h⟩
    constructor
    · intro i j hij
      apply lt_of_le_of_ne (ha hij.le)
      intro he
      have hlt := (h.1 i).trans (h.2 i j hij)
      rw [he] at hlt
      exact (lt_irrefl _ hlt)
    · intro i j hij
      apply lt_of_le_of_ne (hb hij.le)
      intro he
      have hlt := (h.2 i j hij).trans (h.1 j)
      rw [he] at hlt
      exact (lt_irrefl _ hlt)
  · rintro ⟨h₁,h₂⟩
    obtain ⟨f,g,h,-⟩ := hupper h₁ h₂
    exact ⟨f,g,h⟩
