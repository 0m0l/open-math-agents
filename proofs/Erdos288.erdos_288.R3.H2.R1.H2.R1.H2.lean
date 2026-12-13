import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1

/-! A binomial coefficient supported on small prime powers is too small for a long block. -/

namespace OMA.WideBlock
open Finset

private lemma carry (n q : ℕ) (h : n < q) (u : q ≤ 6*n) :
    q ≤ 3*n % q + 3*n % q ∨ q ≤ n % q + 2*n % q := by
  rw [Nat.mod_eq_of_lt h]
  by_cases a : 3*n < q
  · left
    rw [Nat.mod_eq_of_lt a]
    omega
  by_cases b : 2*n < q
  · right
    rw [Nat.mod_eq_of_lt b]
    omega
  by_cases c : 3*n < 2*q
  · left
    rw [Nat.mod_eq_sub_mod (show 3*n ≥ q by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  right
  rw [Nat.mod_eq_sub_mod (show 2*n ≥ q by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def block (n : ℕ) := (6*n).choose (3*n) * (3*n).choose n

private lemma block_pos (n : ℕ) : 0 < block n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma cover (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    Nat.log p (6*n) ≤ Nat.log p n + (block n).factorization p := by
  let B := Nat.log p (6*n) + 1
  have hB : Nat.log p (6*n) < B := by unfold B; omega
  have hC : Nat.log p (3*n) < B := (Nat.log_mono_right (by omega)).trans_lt hB
  unfold block
  rw [Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply, Nat.factorization_choose hp (by omega) hB,
    Nat.factorization_choose hp (by omega) hC, show 6*n-3*n = 3*n by omega,
    show 3*n-n = 2*n by omega]
  rw [add_comm (Nat.log p n)]
  apply Nat.le_add_of_sub_le
  rw [show Nat.log p (6*n) - Nat.log p n = (Ico (Nat.log p n + 1) B).card by
    rw [Nat.card_Ico]; unfold B; omega]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have hq := (Nat.log_lt_iff_lt_pow hp.one_lt hn.ne').mp (show Nat.log p n < i by omega)
  have hq' := Nat.pow_le_of_le_log (show 6*n ≠ 0 by omega) (show i ≤ Nat.log p (6*n) by unfold B at hu; omega)
  have hi' : i ∈ Ico 1 B := mem_Ico.mpr ⟨by omega,hu⟩
  simp only [mem_union, mem_filter, hi', true_and]
  exact carry n _ hq hq'

private lemma block_bound (n : ℕ) : block n ≤ 432^n := by
  have h : 2^(2*n) * (3*n).choose n ≤ 3^(3*n) := by
    have t := add_pow (1 : ℕ) 2 (3*n)
    have s := Finset.single_le_sum (f := fun m => (1 : ℕ)^m * 2^(3*n-m) * ((3*n).choose m : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show n < 3*n+1 by omega))
    simp only [Nat.cast_id, one_pow, one_mul] at t
    simpa [show 3*n-n = 2*n by omega, ← t] using s
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*n) by positivity)
  unfold block
  rw [mul_left_comm]
  refine (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) h).trans ?_
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact le_rfl

private def checks (x : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (x % (k+1) == 0) && checks x k

private lemma checked (x k : ℕ) (h : checks x k = true) (i : ℕ) (hi : 0 < i)
    (hik : i ≤ k) : i ∣ x := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checks, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hik with rfl | lt
    · exact Nat.dvd_iff_mod_eq_zero.mpr h.1
    exact ih h.2 (by omega)

private def Good (n : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ 4*x ≤ 1700^n ∧ ∀ p : ℕ, p.Prime → Nat.log p (6*(n+1)) ≤ x.factorization p

private lemma witness (n a k x : ℕ) (lo : a ≤ n) (hi : 6*(n+1) ≤ k)
    (hx : 0 < x) (small : 4*x ≤ 1700^a) (test : checks x k = true) : Good n := by
  refine ⟨x,hx,small.trans (Nat.pow_le_pow_right (by decide) lo),fun p hp => ?_⟩
  have h := checked x k test _ (pow_pos hp.pos _) ((Nat.pow_log_le_self p (by omega : 6*(n+1) ≠ 0)).trans hi)
  have t := (Nat.factorization_le_iff_dvd (pow_pos hp.pos _).ne' hx.ne').mpr h p
  rw [hp.factorization_pow, Finsupp.single_eq_same] at t
  exact t

set_option maxRecDepth 4096 in
private lemma initial (n : ℕ) (hn : 8 ≤ n) (hu : n < 48) : Good n := by
  by_cases h9 : n ≤ 9
  · exact witness n 8 60 9690712164777231700912800
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h11 : n ≤ 11
  · exact witness n 10 72 5624043567677125526551547131200
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h13 : n ≤ 13
  · exact witness n 12 84 8076030954443701744994070304101969600
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h16 : n ≤ 16
  · exact witness n 14 102 7041757898200960193617914702466542659236800
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h20 : n ≤ 20
  · exact witness n 17 126 52573842877942565273243107104095419458814459401768000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h25 : n ≤ 25
  · exact witness n 21 156 749502901196827228266820481792118993292919127408542808267329424000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h31 : n ≤ 31
  · exact witness n 26 192 44579118314928349519548211428098833959967690796788872458455849632586543096677648000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h38 : n ≤ 38
  · exact witness n 32 234 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  by_cases h46 : n ≤ 46
  · exact witness n 39 282 6395126098821874092100918879690085820931575235350519492919256178982134691058264897404024765592370871907386399350135464928000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)
  exact witness n 47 288 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000
      (by omega) (by omega) (by decide) (by decide) (by decide +kernel)

private lemma growth (n : ℕ) (hn : 48 ≤ n) :
    432^(n+1) * 1700^(n/6) ≤ 1700^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 54
    · interval_cases n <;> decide
    have t := ih (n-6) (by omega) (by omega)
    calc
      _ = (432^(n-6+1) * 1700^((n-6)/6)) * (432^6 * 1700^1) := by
        rw [mul_mul_mul_comm, ← pow_add, ← pow_add, show n-6+1+6=n+1 by omega,
          show (n-6)/6+1=n/6 by omega]
      _ ≤ 1700^(n-6) * 1700^6 := Nat.mul_le_mul t (by decide)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private lemma upper (n : ℕ) (hn : 8 ≤ n) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 48
    · exact initial n hn h
    obtain ⟨x,hx,hs,hp⟩ := ih (n/6) (by omega) (by omega)
    refine ⟨block (n+1)*x,Nat.mul_pos (block_pos _) hx,?_,fun p pr => ?_⟩
    · rw [mul_left_comm]
      exact (Nat.mul_le_mul (block_bound _) hs).trans (growth n (by omega))
    rw [Nat.factorization_mul (block_pos _).ne' hx.ne', Finsupp.add_apply, add_comm ((block (n+1)).factorization p)]
    exact (cover (n+1) p (by omega) pr).trans
      (Nat.add_le_add_right ((Nat.log_mono_right (by omega)).trans (hp p pr)) _)

private def T (k : ℕ) := (3*k).choose k

private lemma step (k : ℕ) (hk : 32 ≤ k) : 13*T k ≤ 2*T (k+1) := by
  have a := Nat.choose_mul_succ_eq (3*k) k
  have b := Nat.choose_mul_succ_eq (3*k+1) k
  have c := Nat.add_one_mul_choose_eq (3*k+2) k
  rw [show 3*k+1-k=2*k+1 by omega] at a
  rw [show 3*k+1+1-k=2*k+2 by omega] at b
  have ratio : 13*((2*k+1)*(2*k+2)*(k+1)) ≤ 2*((3*k+1)*(3*k+2)*(3*k+3)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  unfold T
  rw [show 3*(k+1)=3*k+3 by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*k+1)*(2*k+2)*(k+1) by positivity)
  calc
    _ = (3*k).choose k * (13*((2*k+1)*(2*k+2)*(k+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ratio
    _ = _ := by
      linear_combination 2*(3*k+2)*(3*k+3)*a + 2*(2*k+1)*(3*k+3)*b +
        2*(2*k+1)*(2*k+2)*c

private lemma lower (n : ℕ) (hn : 8 ≤ n) : 1700^n < 4*T (4*n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold T
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide
  | succ n hn ih =>
    have a := step (4*n) (by omega)
    have b := step (4*n+1) (by omega)
    have c := step (4*n+2) (by omega)
    have d := step (4*n+3) (by omega)
    rw [pow_succ, show 4*(n+1)=4*n+4 by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at a b c d
    omega

private lemma smooth_bound (b c d k p : ℕ) (hp : p.Prime) (hk : k ≤ d-c)
    (hc : 0 < c) (hd : c ≤ d)
    (hs : ∀ z ∈ Icc c d, p ^ padicValNat p z ≤ b) :
    (d.choose k).factorization p ≤ Nat.log p b := by
  rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  have size : (Ico 1 (Nat.log p b + 1)).card = Nat.log p b := by rw [Nat.card_Ico]; omega
  refine le_trans (card_le_card ?_) size.le
  intro i hi
  obtain ⟨hi,carry'⟩ := mem_filter.mp hi
  refine mem_Ico.mpr ⟨(mem_Ico.mp hi).1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt ?_)⟩
  let q := p^i
  let z := q*((d-k)/q+1)
  have e : z = q*((d-k)/q)+q := by unfold z; rw [Nat.mul_add, mul_one]
  change q ≤ k % q + (d-k) % q at carry'
  have dq := Nat.div_add_mod (d-k) q
  have mq := Nat.mod_lt (d-k) (show 0 < q from pow_pos hp.pos _)
  have mk := Nat.mod_le k q
  have hz : z ∈ Icc c d := mem_Icc.mpr ⟨by omega, by omega⟩
  have dz : p^i ∣ z := ⟨_,rfl⟩
  have v := (Nat.factorization_le_iff_dvd (pow_pos hp.pos i).ne' (show z ≠ 0 by omega)).mpr dz p
  rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_def _ hp] at v
  exact (Nat.pow_le_pow_right hp.pos v).trans (hs z hz)

theorem result : OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2 := by
  intro a b c d _ hb hbc hd hw _ _
  by_contra! hs
  let n := (b-1)/6
  have hn : 8 ≤ n := by unfold n; omega
  have hnb : b ≤ 6*(n+1) := by unfold n; omega
  have hbn : 6*n < b := by unfold n; omega
  obtain ⟨x,hx,small,fac⟩ := upper n hn
  have div : d.choose (4*n) ∣ x := by
    apply (Nat.factorization_le_iff_dvd (Nat.choose_pos (by omega)).ne' hx.ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (smooth_bound b c d (4*n) p hp (by omega) (by omega) (by omega)
        (fun z hz => hs z hz p hp)).trans ((Nat.log_mono_right hnb).trans (fac p hp))
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  have big := lower n hn
  have bound : T (4*n) ≤ x :=
    (Nat.choose_le_choose (4*n) (show 3*(4*n) ≤ d by omega)).trans (Nat.le_of_dvd hx div)
  omega

end OMA.WideBlock

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2 := by
  exact OMA.WideBlock.result
