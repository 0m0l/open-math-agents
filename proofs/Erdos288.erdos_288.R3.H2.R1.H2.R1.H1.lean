import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1

/-! A prime in the last third via a comparison of binomial coefficients. -/
open Nat Finset

private theorem combine (a b : ℕ) :
    (3*a).choose a * (3*b).choose b ≤ (3*(a+b)).choose (a+b) := by
  rw [mul_add, Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ =>
    (3*a).choose ij.1 * (3*b).choose ij.2) (fun _ _ => Nat.zero_le _)
    (show (a,b) ∈ HasAntidiagonal.antidiagonal (a+b) by simp)

private theorem growth (k : ℕ) : 6^k ≤ 6^20 * (3*k).choose k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 20
    · exact (Nat.pow_le_pow_right (by decide : 0 < 6) h.le).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_add]
    calc
      _ ≤ (3*20).choose 20 * (6^20 * (3*j).choose j) :=
        Nat.mul_le_mul (by simp [Nat.choose]) (ih j (by omega))
      _ = 6^20 * ((3*20).choose 20 * (3*j).choose j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (combine 20 j)

private theorem valChoose {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n) (hs : n < p^2) :
    (n.choose k).factorization p + k/p + (n-k)/p = n/p := by
  have aux (x : ℕ) (hx : x ≤ n) : (x.factorial).factorization p = x/p := by
    by_cases h : x = 0
    · simp [h]
    rw [Nat.factorization_factorial hp ((Nat.log_lt_iff_lt_pow hp.one_lt h).mpr
      (hx.trans_lt hs)), show Ico 1 2 = ({1} : Finset ℕ) by decide]
    simp
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_ne_zero hk)
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, aux k hk, aux (n-k) (Nat.sub_le _ _), aux n le_rfl] at h
  exact h

private theorem compareVal {k p : ℕ} (hp : p.Prime) (hs : 6*k < p^2)
    (hk : k < p) (hu : p ≤ 4*k) :
    ((6*k).choose (2*k)).factorization p ≤ ((3*k).choose k).factorization p := by
  have a := valChoose (n := 6*k) (k := 2*k) hp (by omega) hs
  have b := valChoose (n := 3*k) (k := k) hp (by omega) (by omega : 3*k < p^2)
  rw [show 6*k-2*k = 4*k by omega] at a
  rw [show 3*k-k = 2*k by omega, Nat.div_eq_of_lt hk] at b
  have c : ((6*k).choose (2*k)).factorization p ≤ 1 := Nat.factorization_choose_le_one hs
  by_cases h : 2*p ≤ 3*k
  · rw [show 2*k/p = 1 by apply Nat.div_eq_of_lt_le <;> omega,
        show 3*k/p = 2 by apply Nat.div_eq_of_lt_le <;> omega] at b
    omega
  by_cases i : p ≤ 2*k
  · rw [show 2*k/p = 1 by apply Nat.div_eq_of_lt_le <;> omega,
        show 4*k/p = 2 by apply Nat.div_eq_of_lt_le <;> omega,
        show 6*k/p = 3 by apply Nat.div_eq_of_lt_le <;> omega] at a
    omega
  by_cases j : p ≤ 3*k
  · rw [Nat.div_eq_of_lt (by omega : 2*k < p),
        show 3*k/p = 1 by apply Nat.div_eq_of_lt_le <;> omega] at b
    omega
  rw [Nat.div_eq_of_lt (by omega : 2*k < p),
      show 4*k/p = 1 by apply Nat.div_eq_of_lt_le <;> omega,
      show 6*k/p = 1 by apply Nat.div_eq_of_lt_le <;> omega] at a
  omega

private theorem upperBound (k : ℕ) (hk : 0 < k)
    (no : ∀ p : ℕ, p.Prime → p ≤ 6*k → p ≤ 4*k+3) :
    (6*k).choose (2*k) ≤ (6*k)^(Nat.sqrt (6*k)+4) * 4^k * (3*k).choose k := by
  let R := range (6*k+1)
  let s := Nat.sqrt (6*k)
  let E (p : ℕ) := p ≤ s ∨ 4*k < p ∧ p ≤ 4*k+3
  let T (p : ℕ) := p ≤ k ∧ p.Prime
  classical
  have he : (∏ _p ∈ R with E _p, 6*k) ≤ (6*k)^(s+4) := by
    rw [prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have sub : R.filter E ⊆ range (s+1) ∪ Icc (4*k+1) (4*k+3) := by
      intro p h
      simp only [mem_union, mem_range, mem_Icc]
      have := (mem_filter.mp h).2
      unfold E at this
      omega
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_range, Nat.card_Icc]
    omega
  have ht : (∏ p ∈ R with T p, p) ≤ 4^k := by
    apply le_trans _ (primorial_le_four_pow k)
    unfold primorial
    have eq : R.filter T = (range (k+1)).filter Nat.Prime := by
      ext p
      simp only [R,T,mem_filter,mem_range]
      grind
    rw [eq]
  have eq : (∏ p ∈ R, p ^ ((3*k).choose k).factorization p) = (3*k).choose k := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_choose (3*k) k (by omega))
    symm
    apply Finset.prod_subset (range_mono (by omega : 3*k+1 ≤ 6*k+1))
    intro p _ h
    rw [mem_range] at h
    rw [Nat.factorization_choose_eq_zero_of_lt (by omega), pow_zero]
  have goal := Nat.mul_le_mul (Nat.mul_le_mul he ht) eq.le
  apply le_trans _ goal
  rw [← Nat.prod_pow_factorization_choose (6*k) (2*k) (by omega),
    prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p h
  have hu : p ≤ 6*k := by simpa using h
  have one : 1 ≤ p ^ ((3*k).choose k).factorization p := by
    by_cases hp : p.Prime
    · exact Nat.one_le_pow _ _ hp.pos
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t : 1 ≤ if T p then p else 1 := by
    split
    · exact (by assumption : T p).2.pos
    · exact le_rfl
  by_cases e : E p
  · rw [if_pos e]
    exact (Nat.pow_factorization_choose_le (by omega)).trans
      ((Nat.le_mul_of_pos_right _ t).trans (Nat.le_mul_of_pos_right _ one))
  rw [if_neg e, one_mul]
  by_cases hp : p.Prime
  · have u := no p hp hu
    unfold E at e
    have hs : 6*k < p^2 := Nat.sqrt_lt'.mp (show s < p by omega)
    by_cases l : p ≤ k
    · rw [if_pos (show T p from ⟨l,hp⟩)]
      exact (Nat.pow_le_pow_right hp.pos (Nat.factorization_choose_le_one hs)).trans
        ((pow_one p).le.trans (Nat.le_mul_of_pos_right _ one))
    exact (Nat.pow_le_pow_right hp.pos (compareVal hp hs (by omega) (by omega))).trans
      (Nat.le_mul_of_pos_left _ t)
  rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  exact Nat.mul_le_mul t one |>.trans' (by simp)

private theorem smallPower (m : ℕ) (hm : 16 ≤ m) : 32*(m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private theorem estimate (k : ℕ) (hk : 262144 ≤ 6*k) :
    6^20 * ((6*k)^(Nat.sqrt (6*k)+4) * 4^k) < 6^k := by
  let s := Nat.sqrt (6*k)
  let m := s/32
  have h : 512 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hm : 16 ≤ m := by unfold m; omega
  have bound : 6*k ≤ 2^(2*m) := by
    rw [mul_comm 2 m, pow_mul, sq]
    have t : s+1 ≤ 2^m := le_trans (by unfold m; omega : s+1 ≤ 32*(m+1)) (smallPower m hm)
    exact (Nat.lt_succ_sqrt _).le.trans (Nat.mul_le_mul t t)
  let e := 60+2*m*(s+4)
  have he : e*2 ≤ k := by
    have a : s*s ≤ 6*k := Nat.sqrt_le _
    have b : 32*m ≤ s := by unfold m; omega
    unfold e
    nlinarith [Nat.mul_le_mul_right (s+4) b, Nat.mul_le_mul h h,
      Nat.mul_le_mul_right s h]
  calc
    _ ≤ 2^60 * ((2^(2*m))^(s+4) * 4^k) :=
      Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _))
    _ = 2^e * 4^k := by unfold e; rw [pow_add (2 : ℕ) 60, pow_mul (2 : ℕ) (2*m), mul_assoc]
    _ < 6^k := by
      apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
      rw [mul_pow, ← pow_mul, pow_right_comm (4 : ℕ), pow_right_comm (6 : ℕ)]
      calc
        _ ≤ 2^k * (4^2)^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
        _ < _ := by
          rw [← mul_pow]
          exact Nat.pow_lt_pow_left (by decide) (by omega)

private theorem finiteStep {b : ℕ} (p : ℕ) (hp : p.Prime) (hu : 2*b < 3*p)
    (prev : b < p → ∃ q : ℕ, q.Prime ∧ 2*b < 3*q ∧ q ≤ b) :
    ∃ q : ℕ, q.Prime ∧ 2*b < 3*q ∧ q ≤ b := by
  exact (lt_or_ge b p).elim prev fun h => ⟨p,hp,hu,h⟩

set_option maxHeartbeats 2000000 in
private theorem finiteRange (b : ℕ) (hb : 50 ≤ b) (hu : b < 262150) :
    ∃ p : ℕ, p.Prime ∧ 2*b < 3*p ∧ p ≤ b := by
  refine finiteStep 174767 (by norm_num) (by omega) (fun h174767 => ?_)
  refine finiteStep 116531 (by norm_num) (by omega) (fun h116531 => ?_)
  refine finiteStep 77687 (by norm_num) (by omega) (fun h77687 => ?_)
  refine finiteStep 51797 (by norm_num) (by omega) (fun h51797 => ?_)
  refine finiteStep 34537 (by norm_num) (by omega) (fun h34537 => ?_)
  refine finiteStep 23027 (by norm_num) (by omega) (fun h23027 => ?_)
  refine finiteStep 15359 (by norm_num) (by omega) (fun h15359 => ?_)
  refine finiteStep 10243 (by norm_num) (by omega) (fun h10243 => ?_)
  refine finiteStep 6829 (by norm_num) (by omega) (fun h6829 => ?_)
  refine finiteStep 4561 (by norm_num) (by omega) (fun h4561 => ?_)
  refine finiteStep 3041 (by norm_num) (by omega) (fun h3041 => ?_)
  refine finiteStep 2027 (by norm_num) (by omega) (fun h2027 => ?_)
  refine finiteStep 1361 (by norm_num) (by omega) (fun h1361 => ?_)
  refine finiteStep 907 (by norm_num) (by omega) (fun h907 => ?_)
  refine finiteStep 607 (by norm_num) (by omega) (fun h607 => ?_)
  refine finiteStep 409 (by norm_num) (by omega) (fun h409 => ?_)
  refine finiteStep 277 (by norm_num) (by omega) (fun h277 => ?_)
  refine finiteStep 191 (by norm_num) (by omega) (fun h191 => ?_)
  refine finiteStep 127 (by norm_num) (by omega) (fun h127 => ?_)
  refine finiteStep 89 (by norm_num) (by omega) (fun h89 => ?_)
  refine finiteStep 59 (by norm_num) (by omega) (fun h59 => ?_)
  refine finiteStep 41 (by norm_num) (by omega) (fun h41 => ?_)
  omega

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H1 := by
  intro b hb
  by_cases h : b < 262150
  · exact finiteRange b hb h
  let k := b/6
  have hk : 262144 ≤ 6*k := by unfold k; omega
  by_contra! no
  have u := upperBound k (by omega) (by
    intro p hp hle
    have := no p hp
    unfold k at *
    omega)
  have v := combine k k
  rw [show 3*(k+k) = 6*k by ring, ← two_mul k] at v
  have w := Nat.le_of_mul_le_mul_right (v.trans u)
    (Nat.choose_pos (by omega : k ≤ 3*k))
  exact (estimate k hk).not_ge ((growth k).trans (Nat.mul_le_mul_left _ w))
