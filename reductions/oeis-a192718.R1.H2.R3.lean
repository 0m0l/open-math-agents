import OMAReductions.R_oeis_a192718_R1

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
A one-sided Kátai criterion on the surviving progression.
The dilation pairs are fixed before taking the limit. Signs off
the progression are set to zero, so different prime residue classes
have zero correlation automatically.
-/
namespace OMA.R_oeis_a192718_R1_H2_R3
open Finset Filter PowerSeries

private lemma change_index (p X : ℕ) (hp : 0 < p) (a : ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, a n * (if p ∣ n then (1:ℝ) else 0)) =
    ∑ m ∈ Icc 1 (X/p), a (p*m) := by
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  symm
  apply sum_bij (fun m _ => p*m)
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl,
      (Nat.le_div_iff_mul_le hp).mp hu |>.trans_eq' (Nat.mul_comm m p)⟩,dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
  · intros; rfl

private lemma cutoff (a : ℕ → ℝ) (p q X : ℕ) :
    (∑ m ∈ Icc 1 X, (if m ≤ X/p then a (p*m) else 0) *
      (if m ≤ X/q then a (q*m) else 0)) =
      ∑ m ∈ Icc 1 (min (X/p) (X/q)), a (p*m) * a (q*m) := by
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,← sum_filter]
  congr 1
  ext m
  simp only [mem_filter,mem_Icc,le_min_iff]
  have := Nat.div_le_self X p
  omega

private lemma weighted (a : ℕ → ℝ) (ha : ∀ n, a n * a n ≤ 1)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hc : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (∑ m ∈ Icc 1 N, a (p*m) * a (q*m)) ≤ ε*N) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ Icc 1 X, a n * (∑ p ∈ P, if p ∣ n then (1:ℝ) else 0))^2
      ≤ (X:ℝ)^2 * ((∑ p ∈ P, 1/(p:ℝ))+1) := by
  let c := 1/((P.card:ℝ)^2+1)
  have cp : 0 < c := by unfold c; positivity
  let b := fun X p m : ℕ => if m ≤ X/p then a (p*m) else 0
  have H : ∀ᶠ X : ℕ in atTop, ∀ p ∈ P, ∀ q ∈ P,
      (∑ m ∈ Icc 1 X, b X p m * b X q m) ≤
        (if p=q then (X:ℝ)*(1/p) else 0) + c*X := by
    simp only [eventually_all_finset]
    intro p h q k
    simp only [b,cutoff]
    by_cases he : p=q
    · subst q
      filter_upwards with X
      rw [min_self,if_pos rfl,mul_one_div]
      refine le_trans (sum_le_sum (fun m _ => ha (p*m))) ?_
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.cast_div_le.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hc p q (hp p h) (hp q k) he c cp)
    filter_upwards [eventually_ge_atTop (K*p),eventually_ge_atTop (K*q)] with X hx hy
    rw [if_neg he,zero_add]
    refine (hK _ (le_min ((Nat.le_div_iff_mul_le (hp p h).pos).mpr hx)
      ((Nat.le_div_iff_mul_le (hp q k).pos).mpr hy))).trans ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((min_le_left _ _).trans
      (Nat.div_le_self X p))) cp.le
  filter_upwards [H] with X h
  have eq : (∑ n ∈ Icc 1 X, a n * (∑ p ∈ P, if p ∣ n then (1:ℝ) else 0)) =
      ∑ m ∈ Icc 1 X, ∑ p ∈ P, b X p m := by
    simp only [mul_sum]
    rw [sum_comm,sum_comm (s := Icc 1 X) (t := P) (f := fun m p => b X p m)]
    apply sum_congr rfl
    intro p hp'
    rw [change_index p X (hp p hp').pos]
    simp only [b,← sum_filter]
    congr 1
    ext m
    simp only [mem_filter,mem_Icc]
    have := Nat.div_le_self X p
    omega
  have e : (∑ m ∈ Icc 1 X, (∑ p ∈ P, b X p m)^2) ≤
      X*((∑ p ∈ P, 1/(p:ℝ))+1) := by
    have E : (∑ m ∈ Icc 1 X, (∑ p ∈ P, b X p m)^2) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ Icc 1 X, b X p m * b X q m := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun m _ => mul_comm _ _
    rw [E]
    apply le_trans (sum_le_sum fun p hp' => sum_le_sum (h p hp'))
    simp only [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul]
    simp only [← sum_filter,filter_mem_eq_inter,inter_self]
    have hl : (P.card:ℝ)^2*c ≤ 1 := by
      unfold c
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) X)]
  rw [eq]
  have cs := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun _ => (1:ℝ)) (fun m => ∑ p ∈ P, b X p m)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq (by ring)))

private lemma progression (g : PowerSeries (ZMod 2)) (M : ℕ) :
    (∑ n ∈ Icc 1 (16*M), if n%16=7 then (if coeff n g = 0 then (-1:ℝ) else 1) else 0) =
      2 * (Set.ncard {m : ℕ | m < M ∧ coeff (16*m+7) g ≠ 0} : ℝ) - M := by
  rw [← sum_filter]
  have h : {m : ℕ | m < M ∧ coeff (16*m+7) g ≠ 0} =
       ↑((range M).filter (fun m => coeff (16*m+7) g ≠ 0)) := by ext; simp
  rw [h,Set.ncard_coe_finset]
  have e : (∑ m ∈ range M, if coeff (16*m+7) g = 0 then (-1:ℝ) else 1) =
      2*((((range M).filter fun m => coeff (16*m+7) g ≠ 0).card):ℝ) - M := by
    have f (m : ℕ) : (if coeff (16*m+7) g = 0 then (-1:ℝ) else 1) =
        2*(if coeff (16*m+7) g ≠ 0 then (1:ℝ) else 0)-1 := by
      by_cases h : coeff (16*m+7) g = 0 <;> norm_num [h]
    simp_rw [f]
    rw [sum_sub_distrib,← mul_sum,sum_boole]
    simp
  rw [← e]
  symm
  apply sum_bij (fun m _ => 16*m+7)
  · intro m hm
    simp only [mem_filter,mem_Icc,mem_range] at *
    omega
  · intros; omega
  · intro n hn
    simp only [mem_filter,mem_Icc] at hn
    exact ⟨n/16,mem_range.mpr (by omega),by omega⟩
  · intros; rfl

private lemma compare (X : ℕ) (H : ℝ) (hH : 1 < H) (a w : ℕ → ℝ)
    (ha : ∀ n, a n * a n ≤ 1)
    (hv : (∑ n ∈ Icc 1 X, (w n - H)^2) ≤ 2*X*H)
    (hw : (∑ n ∈ Icc 1 X, a n * w n)^2 ≤ (X:ℝ)^2 * (H+1)) :
    (∑ n ∈ Icc 1 X, a n)^2 * H ≤ 8*(X:ℝ)^2 := by
  have hs : (∑ n ∈ Icc 1 X, (a n)^2) ≤ (X:ℝ) := by
    simp only [sq]
    simpa using (sum_le_sum (s := Icc 1 X) (fun n _ => ha n))
  have h := (sum_mul_sq_le_sq_mul_sq (Icc 1 X) a (fun n => w n - H)).trans
    (mul_le_mul hs hv (by positivity) (by positivity))
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  apply le_of_mul_le_mul_right _ (show 0 < H by linarith)
  linarith only [h,hw,mul_le_mul_of_nonneg_left hH.le (sq_nonneg (X:ℝ)),
    sq_nonneg (2*(∑ n ∈ Icc 1 X, a n*w n) - (∑ n ∈ Icc 1 X, a n)*H)]

/-- Mean square estimate for the number of selected prime divisors. -/
def H1 : Prop :=
  ∀ L : ℝ, ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
    (let H := ∑ p ∈ P, 1/(p:ℝ)
     L < H ∧ ∀ᶠ X : ℕ in atTop,
       (∑ n ∈ Icc 1 X, ((∑ p ∈ P, if p ∣ n then (1:ℝ) else 0) - H)^2) ≤ 2*X*H)

/-- No positive limiting upper correlation between distinct fixed prime dilates. -/
def H2 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
    let a := fun n : ℕ => if n%16=7 then (if coeff n g = 0 then (-1:ℝ) else 1) else 0
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (∑ m ∈ Icc 1 N, a (p*m) * a (q*m)) ≤ ε*N

theorem main : H1 → H2 → OMA.R_oeis_a192718_R1.H2 := by
  intro h₁ h₂ g hg
  let a := fun n : ℕ => if n%16=7 then (if coeff n g = 0 then (-1:ℝ) else 1) else 0
  have ha (n : ℕ) : a n * a n ≤ 1 := by
    unfold a
    split_ifs <;> norm_num
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨P,hp,hH,hv⟩ := h₁ (1+512/ε^2)
  let H := ∑ p ∈ P, 1/(p:ℝ)
  change 1+512/ε^2 < H at hH
  have h1 : 1 < H := by linarith [show 0 < 512/ε^2 by positivity]
  have hl : 512 < H*ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (by linarith)
  have ht : Tendsto (fun M : ℕ => 16*M) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 16*m; omega) tendsto_id
  filter_upwards [ht.eventually hv,ht.eventually (weighted a ha P hp (h₂ g hg)),
    eventually_gt_atTop 0] with M hv' hw hm
  have h := compare (16*M) H h1 a
    (fun n => ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0) ha hv' hw
  dsimp only [a] at h
  rw [progression] at h
  push_cast at h
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  rw [Real.dist_eq]
  rw [show ∀ x : ℝ, x/M - 1/2 = (2*x-M)/(2*M) by intro x; field_simp,
    abs_div,abs_of_pos (by positivity : 0 < 2*(M:ℝ)),div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ H)
  linarith only [h,mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < (M:ℝ)^2)]

end OMA.R_oeis_a192718_R1_H2_R3
