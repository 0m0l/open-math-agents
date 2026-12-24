import OMAReductions.R_mo_373240_R1

/-! Finite reversibility and the two-rank eigenfunction for the exact
non-lazy random transposition chain. -/
namespace StableNoiseChain
open OMA.S_mo_373240

lemma twice_swap {n : ℕ} (p : Profile n) (m : Move n) : swapAt (swapAt p m) m = p := by
  rcases m with ⟨⟨side,i⟩,a,b⟩
  rcases p with ⟨w,h⟩
  cases side <;> simp [swapAt,Function.update_idem,Equiv.trans_assoc]

def moved {n : ℕ} (m : Move n) (x : TaggedState n) : TaggedState n := (x.1,swapAt x.2 m)

lemma twice_moved {n : ℕ} (m : Move n) (x : TaggedState n) : moved m (moved m x) = x := by
  rcases x with ⟨tag,p⟩
  simp [moved,twice_swap]

lemma flip_sum {n : ℕ} (m : Move n) (f g : TaggedState n → ℝ) :
    (∑ x, f (moved m x) * g x) = ∑ x, f x * g (moved m x) := by
  let e : TaggedState n ≃ TaggedState n := ⟨moved m,moved m,twice_moved m,twice_moved m⟩
  have h := e.sum_comp (fun x => f x * g (moved m x))
  simpa [e,twice_moved] using h

lemma reversible {n : ℕ} (f g : TaggedState n → ℝ) :
    moment (tagStep f) g = moment f (tagStep g) := by
  unfold moment avg
  congr 1
  change (∑ x, (f x + (∑ m, (f (moved m x)-f x)) / moveCount n) * g x) =
    ∑ x, f x * (g x + (∑ m, (g (moved m x)-g x)) / moveCount n)
  simp only [add_mul,mul_add,Finset.sum_add_distrib,add_right_inj]
  simp only [div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.mul_sum,
    sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm (f := fun x m => f (moved m x)*g x),
    Finset.sum_comm (f := fun x m => f x*g (moved m x))]
  simp only [flip_sum]

lemma homogeneous {n : ℕ} (c : ℝ) (f : TaggedState n → ℝ) :
    tagStep (fun x => c * f x) = fun x => c * tagStep f x := by
  funext x
  change c*f x + (∑ m, (c*f (moved m x)-c*f x))/moveCount n =
    c*(f x + (∑ m, (f (moved m x)-f x))/moveCount n)
  simp only [← mul_sub,← Finset.mul_sum,mul_add,mul_div_assoc]

lemma sum_swap_delta {n : ℕ} (r : Fin n) (v : Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, (v (Equiv.swap a b r)-v r)) =
      2 * (∑ b : Fin n, (v b-v r)) := by
  classical
  have single (a b : Fin n) : v (Equiv.swap a b r)-v r =
      (if a=r then v b-v r else 0) + (if b=r then v a-v r else 0) := by
    by_cases A : a=r <;> by_cases B : b=r
    · subst a; subst b; simp
    · subst a; simp [B]
    · subst b; simp [A]
    · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm A) (Ne.symm B),A,B]
  simp only [single,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel,two_mul]

lemma sum_const_avg {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : (n : ℝ)*avg f = ∑ i, f i := by
  have pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [avg,Fintype.card_fin]
  field_simp

lemma sum_rows (n : ℕ) (hn : 0 < n) (h : Fin n → Fin n → ℝ) (s : Fin n) :
    (∑ r, (h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i)))) = 0 := by
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sum_const_avg hn]
  ring

lemma sum_cols (n : ℕ) (hn : 0 < n) (h : Fin n → Fin n → ℝ) (r : Fin n) :
    (∑ s, (h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i)))) = 0 := by
  have interchange : (∑ s, avg (fun i => h i s)) = ∑ i, avg (h i) := by
    simp only [avg,Fintype.card_fin,← Finset.sum_div]
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sum_const_avg hn,interchange]
  ring


noncomputable def centered {n : ℕ} (h : Fin n → Fin n → ℝ) (r s : Fin n) : ℝ :=
  h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i))

def rankValue {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) : ℝ :=
  h (x.2.1 x.1.1 x.1.2) (x.2.2 x.1.2 x.1.1)

lemma delta_proposer {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) (i a b : Fin n) :
    rankValue h (moved ((true,i),(a,b)) x) - rankValue h x =
    if i=x.1.1 then h (Equiv.swap a b (x.2.1 x.1.1 x.1.2)) (x.2.2 x.1.2 x.1.1) - rankValue h x else 0 := by
  by_cases e : i=x.1.1
  · subst i; simp [rankValue,moved,swapAt]
  · simp [rankValue,moved,swapAt,e,Ne.symm e,Function.update_of_ne]

lemma delta_recipient {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) (i a b : Fin n) :
    rankValue h (moved ((false,i),(a,b)) x) - rankValue h x =
    if i=x.1.2 then h (x.2.1 x.1.1 x.1.2) (Equiv.swap a b (x.2.2 x.1.2 x.1.1)) - rankValue h x else 0 := by
  by_cases e : i=x.1.2
  · subst i; simp [rankValue,moved,swapAt]
  · simp [rankValue,moved,swapAt,e,Ne.symm e,Function.update_of_ne]

lemma total_delta {n : ℕ} (h : Fin n → Fin n → ℝ) (x : TaggedState n) :
    (∑ m : Move n, (rankValue h (moved m x) - rankValue h x)) =
      2*(∑ b, (h (x.2.1 x.1.1 x.1.2) b - rankValue h x)) +
      2*(∑ a, (h a (x.2.2 x.1.2 x.1.1) - rankValue h x)) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,delta_proposer,delta_recipient]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hr := sum_swap_delta (x.2.2 x.1.2 x.1.1) (h (x.2.1 x.1.1 x.1.2))
  have hc := sum_swap_delta (x.2.1 x.1.1 x.1.2) (fun r => h r (x.2.2 x.1.2 x.1.1))
  simp only [rankValue]
  rw [hr,hc,add_comm]

lemma mode (k : ℕ) : tagStep (witness k) = fun x => eigen k * witness k x := by
  funext x
  let n := k+2
  let h := centered (triangle n)
  have pos : 0 < n := by dsimp [n]; omega
  have nonzero : (n : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have gap : (n : ℝ)-1 ≠ 0 := by dsimp [n]; push_cast; linarith
  have rows : ∀ s, ∑ r, h r s = 0 := sum_rows n pos (triangle n)
  have cols : ∀ r, ∑ s, h r s = 0 := sum_cols n pos (triangle n)
  change rankValue h x + (∑ m, (rankValue h (moved m x)-rankValue h x))/moveCount n =
    (1 - 2 / relaxation n) * rankValue h x
  rw [total_delta]
  simp only [Finset.sum_sub_distrib,rows,cols,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold moveCount relaxation
  field_simp [nonzero,gap]
  ring

end StableNoiseChain

theorem OMA.solution : OMA.R_mo_373240_R1.H2 := by
  intro k
  exact ⟨StableNoiseChain.reversible,StableNoiseChain.homogeneous,StableNoiseChain.mode k⟩
