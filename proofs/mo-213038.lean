import OMAStatements.S_mo_213038

/-!
Warning's second theorem. A quantitative finite-grid argument is also given
by Pete L. Clark, Aden Forrow and John R. Schmitt in Warning's Second Theorem
With Restricted Variables, 
https://cat.middlebury.edu/~jschmitt/papers/Clark-Forrow-Schmitt_March_3_2015.pdf

Here a direct separator construction picks a smallest nonempty coordinate
fiber at every step. A product of linear factors then vanishes on the other
fibers. The degree cost to isolate one zero is bounded by log concavity.
Apply the finite-field polynomial sum identity to the product of this
separator and the indicator polynomial of the common zero set.
-/

namespace OMA.S_mo_213038
open Finset MvPolynomial
private lemma branch_price (q t : ℕ) (hq : 1 < q) (ht : 1 ≤ t) (htq : t ≤ q) :
    q^(t-1) ≤ t^(q-1) := by
  have hQ : 1 < (q:ℝ) := by exact_mod_cast hq
  have hT : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hTQ : (t:ℝ) ≤ q := by exact_mod_cast htq
  let a : ℝ := (q-t)/(q-1)
  let b : ℝ := (t-1)/(q-1)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hab : a+b=1 := by dsimp [a,b]; field_simp [ne_of_gt (sub_pos.mpr hQ)]; ring
  have hab' : a*1+b*q=t := by dsimp [a,b]; field_simp [ne_of_gt (sub_pos.mpr hQ)]; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ)∈Set.Ioi 0 by simp)
    (show (q:ℝ)∈Set.Ioi 0 by exact zero_lt_one.trans hQ) ha hb hab
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add,hab'] at h
  have hh : ((t:ℝ)-1)*Real.log q ≤ ((q:ℝ)-1)*Real.log t := by
    have := (div_le_iff₀ (show 0<(q:ℝ)-1 by linarith)).mp
      (show (((t:ℝ)-1)*Real.log q)/((q:ℝ)-1) ≤ Real.log t by simpa [b,div_mul_eq_mul_div] using h)
    linarith
  have hh' : Real.log ((q:ℝ)^(t-1)) ≤ Real.log ((t:ℝ)^(q-1)) := by
    simpa [Real.log_pow,Nat.cast_sub ht,Nat.cast_sub hq.le] using hh
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hh'

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
private lemma separator (s : Finset (Fin n → K)) (hs : s.Nonempty) :
    ∃ x ∈ s, ∃ h : MvPolynomial (Fin n) K, eval x h ≠ 0 ∧
      (∀ y ∈ s, y ≠ x → eval y h = 0) ∧
      Fintype.card K ^ h.totalDegree ≤ s.card ^ (Fintype.card K-1) := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  by_cases hs1 : s.card ≤ 1
  · obtain ⟨x,hx⟩ := hs
    refine ⟨x,hx,1, by simp, ?_, ?_⟩
    · intro y hy hne
      exact (hne ((card_le_one.mp hs1) y hy x hx)).elim
    · simp [show s.card=1 by have := card_pos.mpr ⟨x,hx⟩; omega]
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (Nat.lt_of_not_ge hs1)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp huv
  let g (v : Fin n → K) := v i
  let A := s.image g
  let fiber (a : K) := s.filter (fun v => g v=a)
  have hA : 1 < A.card := one_lt_card.mpr
    ⟨g u,mem_image_of_mem g hu,g v,mem_image_of_mem g hv,hi⟩
  obtain ⟨a,ha,hmin⟩ := A.exists_min_image (fun b => (fiber b).card) (card_pos.mp (by omega))
  have hf : (fiber a).Nonempty := by
    obtain ⟨y,hy,hya⟩ := mem_image.mp ha
    exact ⟨y,mem_filter.mpr ⟨hy,hya⟩⟩
  have hcount : A.card * (fiber a).card ≤ s.card := calc
    _ = ∑ _b ∈ A, (fiber a).card := by simp
    _ ≤ ∑ b ∈ A, (fiber b).card := sum_le_sum hmin
    _ = s.card := (card_eq_sum_card_image g s).symm
  have hf_lt : (fiber a).card < s.card := by
    have hfp := card_pos.mpr hf
    nlinarith
  obtain ⟨x,hx,H,hHx,hHy,hdeg⟩ := separator (fiber a) hf
  let B : MvPolynomial (Fin n) K := ∏ b ∈ A.erase a, (X i - C b)
  have hBx : eval x B ≠ 0 := by
    have he := (mem_filter.mp hx).2
    simp only [B,map_prod,map_sub,eval_X,eval_C,Finset.prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr (by rw [show x i=a from he]; exact (ne_of_mem_erase hb).symm)
  refine ⟨x,(mem_filter.mp hx).1,H*B,by simpa using mul_ne_zero hHx hBx,?_,?_⟩
  · intro y hy hyx
    by_cases he : g y=a
    · simp [hHy y (mem_filter.mpr ⟨hy,he⟩) hyx]
    · have hb : g y ∈ A.erase a := mem_erase.mpr ⟨he,mem_image_of_mem g hy⟩
      rw [map_mul]
      apply mul_eq_zero_of_right
      simp only [B,map_prod,map_sub,eval_X,eval_C]
      exact Finset.prod_eq_zero hb (sub_self _)
  · have hBdeg : B.totalDegree ≤ A.card-1 := calc
      _ ≤ ∑ b ∈ A.erase a, (X i - C b : MvPolynomial (Fin n) K).totalDegree :=
        totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ A.erase a, 1 := sum_le_sum fun b _ =>
        (totalDegree_sub_C_le _ _).trans (by simp)
      _ = _ := by simp [card_erase_of_mem ha]
    change q^_ ≤ s.card^(q-1)
    calc
      _ ≤ q^(H.totalDegree+(A.card-1)) := Nat.pow_le_pow_right (by omega)
        ((totalDegree_mul ..).trans (Nat.add_le_add_left hBdeg _))
      _ = q^H.totalDegree * q^(A.card-1) := pow_add .. 
      _ ≤ (fiber a).card^(q-1) * A.card^(q-1) := Nat.mul_le_mul hdeg
        (branch_price q A.card hq (by omega) (Finset.card_le_univ _))
      _ = (A.card * (fiber a).card)^(q-1) := by rw [mul_comm A.card, mul_pow]
      _ ≤ s.card^(q-1) := Nat.pow_le_pow_left hcount _
termination_by s.card

private lemma warning_bound {K : Type*} [Field K] [Fintype K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K)
    (hasZero : ∃ x, ∀ i, eval x (f i)=0) :
    Fintype.card K^(n-∑ i, (f i).totalDegree) ≤
      Nat.card {x : Fin n → K // ∀ i, eval x (f i)=0} := by
  classical
  let q := Fintype.card K
  let D := ∑ i, (f i).totalDegree
  let Z := Finset.univ.filter (fun x : Fin n → K => ∀ i, eval x (f i)=0)
  have hz (x : Fin n → K) : x ∈ Z ↔ ∀ i, eval x (f i)=0 := by simp [Z]
  have hnon : Z.Nonempty := hasZero.imp (fun x h => (hz x).mpr h)
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Z hz]
  change q^(n-D) ≤ Z.card
  have hq : 1 < q := Fintype.one_lt_card
  by_cases hdn : D ≤ n
  case neg =>
    rw [Nat.sub_eq_zero_of_le (by omega : n≤D),pow_zero]
    exact card_pos.mpr hnon
  obtain ⟨a,ha,H,hHa,hother,hdegree⟩ := separator Z hnon
  let P : MvPolynomial (Fin n) K := ∏ i, (1-(f i)^(q-1))
  have hp (x : Fin n → K) : eval x P = if x∈Z then 1 else 0 := by
    simp only [P,map_prod,map_sub,map_pow,map_one]
    split_ifs with hx
    · apply prod_eq_one
      intro i _
      simp [(hz x).1 hx i,zero_pow (by omega : q-1≠0)]
    · obtain ⟨i,hi⟩ : ∃ i, eval x (f i)≠0 := by simpa [hz] using hx
      apply Finset.prod_eq_zero (mem_univ i)
      rw [FiniteField.pow_card_sub_one_eq_one _ hi,sub_self]
  have hpdeg : P.totalDegree ≤ (q-1)*D := calc
    _ ≤ ∑ i, (1-(f i)^(q-1)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, (q-1)*(f i).totalDegree := sum_le_sum fun i _ =>
      (totalDegree_sub _ _).trans (by
        simp only [totalDegree_one,zero_le, max_eq_right]
        exact totalDegree_pow _ _)
    _ = _ := (mul_sum ..).symm
  have hmult : (q-1)*n ≤ (P*H).totalDegree := by
    by_contra! hsmall
    have hsum := (P*H).sum_eval_eq_zero (by simpa [q] using hsmall)
    rw [sum_eq_single a] at hsum
    · simp [hp,ha,hHa] at hsum
    · intro y _ hya
      by_cases hy : y∈Z
      · simp [hother y hy hya]
      · simp [hp,hy]
    · simp
  have hdegree' : (q-1)*(n-D) ≤ H.totalDegree := by
    have hh := hmult.trans ((totalDegree_mul ..).trans (Nat.add_le_add_right hpdeg _))
    rw [Nat.mul_sub] 
    omega
  exact (Nat.pow_le_pow_iff_left (by omega : q-1 ≠ 0)).mp <| calc
    (q^(n-D))^(q-1) = q^((q-1)*(n-D)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ q^H.totalDegree := Nat.pow_le_pow_right (by omega) hdegree'
    _ ≤ Z.card^(q-1) := hdegree

end OMA.S_mo_213038

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_213038.main := by
  intro K instK instF n m d hd f hf
  classical
  have origin : ∀ i, eval (0 : Fin n → K) (f i) = 0 := by
    intro i
    rw [eval_zero]
    change coeff 0 (f i)=0
    by_contra hc
    have := hf i hc
    exact hd.ne' (by simpa using this.symm)
  have degrees : (∑ i, (f i).totalDegree) ≤ m*d := calc
    _ ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => (hf i).totalDegree_le
    _ = _ := by simp
  exact (Nat.pow_le_pow_right (by exact Fintype.card_pos)
    (Nat.sub_le_sub_left degrees n)).trans (OMA.S_mo_213038.warning_bound f ⟨0,origin⟩)
