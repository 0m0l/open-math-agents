import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3

-- Reduction ComplexityTheory.P_eq_BPP.R3.H2.R1 of step ComplexityTheory.P_eq_BPP.R3.H2
-- Credit: @bravehon8690

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1

open Finset Real

/-- A one-step bound with slack for both signs of a centered bit. -/
theorem exp_step (d : ℝ) (h : |d| ≤ 1) :
    exp (d / 24 - 1 / 288) ≤ 1 + d / 24 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have pos : 0 < 1 + d / 24 := by linarith
  have b : d / 24 - 1 / 288 ≤ 1 - (1 + d / 24)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + d by linarith)]
  exact (Real.exp_le_exp.mpr (b.trans (Real.one_sub_inv_le_log_of_pos pos))).trans_eq
    (Real.exp_log pos)

theorem choose_column {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (D : A → B → ℝ) (mean : ∀ a, ∑ b, D a b = 0) (w : A → ℝ) :
    ∃ b, (∑ a, w a * D a b) ≤ 0 := by
  by_contra! h
  have pos := sum_pos (s := univ) (fun b _ => h b) univ_nonempty
  rw [sum_comm] at pos
  simp only [← mul_sum,mean,mul_zero,sum_const_zero,lt_self_iff_false] at pos

/-- For each finite length a greedy table exists, without any running time bound. -/
theorem greedy {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (D : A → B → ℝ) (mean : ∀ a, ∑ b, D a b = 0) (q : ℕ) :
    ∃ g : ℕ → B, ∀ i < q,
      (∑ a, exp ((∑ j ∈ range i, D a (g j)) / 24 - (i:ℝ) / 288) * D a (g i)) ≤ 0 := by
  induction q with
  | zero => exact ⟨fun _ => Classical.arbitrary B, by simp⟩
  | succ q ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨b,hb⟩ := choose_column D mean
      (fun a => exp ((∑ j ∈ range q, D a (g j)) / 24 - (q:ℝ) / 288))
    refine ⟨Function.update g q b,?_⟩
    intro i hi
    have eq (a : A) :
        (∑ j ∈ range i, D a (Function.update g q b j)) = ∑ j ∈ range i, D a (g j) := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ q by have := mem_range.mp hj; omega)]
    simp only [eq]
    by_cases h : i = q
    · subst i
      rw [Function.update_self]
      exact hb
    rw [Function.update_of_ne h]
    exact hg i (by omega)

theorem potential {A B : Type} [Fintype A] (D : A → B → ℝ)
    (bd : ∀ a b, |D a b| ≤ 1) (g : ℕ → B) (q : ℕ)
    (step : ∀ i < q,
      (∑ a, exp ((∑ j ∈ range i, D a (g j)) / 24 - (i:ℝ) / 288) * D a (g i)) ≤ 0) :
    (∑ a, exp ((∑ j ∈ range q, D a (g j)) / 24 - (q:ℝ) / 288)) ≤ Fintype.card A := by
  induction q with
  | zero => simp
  | succ q ih =>
    specialize ih (fun i hi => step i (by omega))
    let w (a : A) := exp ((∑ j ∈ range q, D a (g j)) / 24 - (q:ℝ) / 288)
    calc
      _ ≤ ∑ a, (w a + w a * D a (g q) / 24) := by
        apply sum_le_sum
        intro a _
        rw [sum_range_succ,Nat.cast_succ]
        have e := mul_le_mul_of_nonneg_left (exp_step _ (bd a (g q)))
          (show 0 ≤ w a by unfold w; positivity)
        unfold w at *
        rw [← Real.exp_add] at e
        convert e using 1 <;> ring_nf
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_div]
        exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
          (step q (by omega)) (by norm_num))).trans ih

theorem centered {n m : ℕ} (T : (Fin n → Bool) → (Fin m → Bool) → Bool) :
    let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
      (if a.2 then (1:ℝ) else -1) * ((if T a.1 r then (1:ℝ) else 0) -
        ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m)
    (∀ a, ∑ r, D a r = 0) ∧ (∀ a r, |D a r| ≤ 1) := by
  have card : Fintype.card (Fin m → Bool) = 2^m := by simp
  dsimp only
  constructor
  · intro a
    rw [← mul_sum,sum_sub_distrib,sum_boole,sum_const,card_univ,card,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · intro a r
    have hc := (card_filter_le univ (fun b => T a.1 b = true)).trans_eq
      ((card_univ).trans card)
    have low : 0 ≤ ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m := by positivity
    have high : ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^m),one_mul]
      exact_mod_cast hc
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

theorem accuracy {n m q : ℕ} (T : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (g : ℕ → Fin m → Bool) (large : 576 * (n+1) ≤ q) :
    let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
      (if a.2 then (1:ℝ) else -1) * ((if T a.1 r then (1:ℝ) else 0) -
        ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m)
    (∀ i < q, (∑ a, exp ((∑ j ∈ range i, D a (g j)) / 24 - (i:ℝ) / 288) *
      D a (g i)) ≤ 0) →
    ∀ x, 6 * |(2^m : ℤ) * (((range q).filter fun i => T x (g i) = true).card : ℤ) -
        (q:ℤ) * ((univ.filter fun r => T x r = true).card : ℤ)| < (q:ℤ) * 2^m := by
  intro D step x
  have h := potential D (centered T).2 g q step
  have size : Fintype.card ((Fin n → Bool) × Bool) = 2^(n+1) := by
    simp [pow_succ]
  rw [size,Nat.cast_pow,Nat.cast_ofNat] at h
  have bound (a : (Fin n → Bool) × Bool) :
      (∑ j ∈ range q, D a (g j)) < (q:ℝ) / 6 := by
    have e := (single_le_sum (s := univ)
      (f := fun a => exp ((∑ j ∈ range q, D a (g j)) / 24 - (q:ℝ) / 288))
      (fun _ _ => (exp_pos _).le) (mem_univ a)).trans h
    have e' : (2:ℝ)^(n+1) ≤ exp (((n+1:ℕ):ℝ)*1) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    have raw := Real.exp_le_exp.mp (e.trans e')
    have l : (576:ℝ) * (n+1) ≤ q := by exact_mod_cast large
    push_cast at raw
    linarith
  have up := bound (x,true)
  have down := bound (x,false)
  simp only [D,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul,sum_neg_distrib,
    sum_sub_distrib,sum_boole,sum_const,card_range,nsmul_eq_mul] at up down
  have re : 6 * |(2:ℝ)^m * (((range q).filter fun i => T x (g i) = true).card : ℝ) -
      (q:ℝ) * ((univ.filter fun r => T x r = true).card : ℝ)| < (q:ℝ) * 2^m := by
    have hp : (0:ℝ) < 2^m := by positivity
    field_simp at up down
    rw [← abs_of_pos (show (0:ℝ) < 6 by norm_num),← abs_mul,abs_lt]
    constructor <;> linarith
  exact_mod_cast re

theorem finite_sampler {n m q : ℕ} (T : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (large : 576 * (n+1) ≤ q) :
    ∃ g : ℕ → Fin m → Bool, ∀ x, 6 * |(2^m : ℤ) * (((range q).filter fun i => T x (g i) = true).card : ℤ) -
        (q:ℤ) * ((univ.filter fun r => T x r = true).card : ℤ)| < (q:ℤ) * 2^m := by
  let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
      (if a.2 then (1:ℝ) else -1) * ((if T a.1 r then (1:ℝ) else 0) -
        ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m)
  obtain ⟨g,hg⟩ := greedy D (centered T).1 q
  exact ⟨g,accuracy T g large hg⟩

open ComplexityTheory

/-- Efficient online choice on the realized histories only. The existence of
some admissible column without the efficiency constraint is choose_column. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V →
    ∃ (q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
      (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool), IsPolyTime F ∧
      (∀ n i, i < q.eval n →
        F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
          List.ofFn (s n i)) ∧
      ∀ n : ℕ, 576 * (n+1) ≤ q.eval n ∧
        let m := p.eval n
        let T := fun (x : Fin n → Bool) (r : Fin m → Bool) => V (List.ofFn x, List.ofFn r)
        let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
          (if a.2 then (1:ℝ) else -1) * ((if T a.1 r then (1:ℝ) else 0) -
            ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2^m)
        ∀ i < q.eval n,
          (∑ a, exp ((∑ j ∈ range i, D a (s n j)) / 24 - (i:ℝ) / 288) * D a (s n i)) ≤ 0

/-- Machine-model closure under a polynomial number of fixed-width appends.
The index need only be simulated inside the polynomial cutoff. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
    (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool), IsPolyTime F →
    (∀ n i, i < q.eval n →
      F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
        List.ofFn (s n i)) →
    ∃ G : List Bool × ℕ → List Bool, IsPolyTime G ∧
      ∀ n i, i < q.eval n → G (List.replicate n true, i) = List.ofFn (s n i)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3.H2 := by
  intro online compile p V hV
  obtain ⟨q,F,s,hF,hist,good⟩ := online p V hV
  obtain ⟨G,hG,run⟩ := compile p q F s hF hist
  refine ⟨q,G,hG,?_⟩
  intro x
  obtain ⟨large,h⟩ := good x.length
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    rw [run _ _ hi,List.length_ofFn]
  let T := fun (u : Fin x.length → Bool) (r : Fin (p.eval x.length) → Bool) =>
    V (List.ofFn u,List.ofFn r)
  have b := accuracy T (s x.length) large h x.get
  have e : ((range (q.eval x.length)).filter fun i =>
        V (x,G (List.replicate x.length true,i)) = true) =
      ((range (q.eval x.length)).filter fun i =>
        V (x,List.ofFn (s x.length i)) = true) := by
    apply filter_congr
    intro i hi
    rw [run _ _ (mem_range.mp hi)]
  rw [e]
  simpa only [T,List.ofFn_get] using b

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1
