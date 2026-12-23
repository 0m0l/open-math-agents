import OMAReductions.R_Erdos396_erdos_396_R44_H2_R1

/-! Small prime carry deficits have density zero. -/
open Finset
open scoped Classical
namespace SmallCarry

def hits (p d n : ℕ) := (Ico 1 (d+1)).filter fun i => p^i ≤ n % p^i + n % p^i

def w (p d n : ℕ) : ℕ := 2 ^ (d - (hits p d n).card)

lemma step (p d j n : ℕ) (hp : 1 < p) (hn : n < p^d) (_hj : j < p) :
    w p (d+1) (j*p^d+n) ≤ (if j+1 = p then 1 else 2) * w p d n := by
  have sub : hits p d n ⊆ hits p (d+1) (j*p^d+n) := by
    intro i hi
    simp only [hits, mem_filter, mem_Ico] at *
    have hd : p^i ∣ j*p^d := dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : i ≤ d)) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
  unfold w
  split
  next he =>
    have hlt : j*p^d+n < p^(d+1) := by
      rw [pow_succ', show p*p^d = j*p^d+p^d by rw [← he, add_mul, one_mul]]
      omega
    have hmem : d+1 ∈ hits p (d+1) (j*p^d+n) := by
      simp only [hits, mem_filter, mem_Ico, Nat.mod_eq_of_lt hlt]
      have h := Nat.mul_le_mul_right (p^d) (show 1 ≤ j by omega)
      rw [pow_succ', show p*p^d = j*p^d+p^d by rw [← he, add_mul, one_mul]]
      simp only [one_mul] at h
      omega
    have hc := card_le_card (insert_subset hmem sub)
    rw [card_insert_of_notMem (by simp [hits])] at hc
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  next =>
    have hc := card_le_card sub
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma mass (p d : ℕ) (hp : 1 < p) :
    ∑ n ∈ range (p^d), w p d n ≤ (2*p-1)^d := by
  induction d with
  | zero => simp [w]
  | succ d ih =>
    have blocks (j : ℕ) (hj : j ≤ p-1) :
        ∑ n ∈ range (j*p^d), w p (d+1) n ≤ j * (2 * (2*p-1)^d) := by
      induction j with
      | zero => simp
      | succ j hij =>
        rw [Nat.succ_mul, sum_range_add, Nat.succ_mul]
        apply Nat.add_le_add (hij (by omega))
        refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
        rw [mul_sum]
        exact sum_le_sum fun n hn => by
          simpa [show j+1 ≠ p by omega] using step p d j n hp (mem_range.mp hn) (by omega)
    rw [show p^(d+1) = (p-1)*p^d+p^d by
      rw [pow_succ', ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)] , sum_range_add]
    have last : ∑ n ∈ range (p^d), w p (d+1) ((p-1)*p^d+n) ≤ (2*p-1)^d := by
      refine le_trans (sum_le_sum fun n hn => ?_) ih
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
        step p d (p-1) n hp (mem_range.mp hn) (by omega)
    refine le_trans (Nat.add_le_add (blocks _ le_rfl) last) ?_
    rw [pow_succ', ← mul_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, show (p-1)*2+1 = 2*p-1 by omega]

lemma valSum (p k X : ℕ) (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ n ∈ s, k ≤ n ∧ n ≤ X) :
    ∑ n ∈ s, (n.descFactorial k).factorization p ≤ k * X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h (n : ℕ) (hn : n ∈ s) :
        (n.descFactorial (k+1)).factorization p =
        (n-k).factorization p + (n.descFactorial k).factorization p := by
      have := hs n hn
      rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega : n-k ≠ 0)
        (Nat.descFactorial_pos.mpr (by omega : k ≤ n)).ne', Finsupp.add_apply]
    rw [sum_congr rfl h, sum_add_distrib, Nat.succ_mul, add_comm (k*X)]
    refine Nat.add_le_add ?_ (ih fun n hn => ⟨by have := hs n hn; omega, (hs n hn).2⟩)
    have hf : ∑ i ∈ range X, (i+1).factorization p ≤ X := by
      have hh := (Nat.factorization_factorial_le_div_pred hp X).trans (Nat.div_le_self _ _)
      rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod (by simp),
        Finsupp.finsetSum_apply] at hh
      exact hh
    let f := fun n : ℕ => n-k-1
    have sub : s.image f ⊆ range X := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      have := hs n hn
      simp only [mem_range, f]
      omega
    have hh := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hf
    rw [sum_image] at hh
    · refine le_trans (sum_le_sum fun n hn => ?_) hh
      rw [show f n + 1 = n-k by have := hs n hn; unfold f; omega]
    · intro a ha b hb hab
      have := hs a ha
      have := hs b hb
      unfold f at hab
      omega

lemma growth (a d : ℕ) : (a+d)*a^d ≤ a*(a+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    nlinarith [Nat.zero_le (d*a^d)]

lemma few (p t A X : ℕ) (hp : 1 < p)
    (hx : p^(A*2^t*(2*p-1)*p) ≤ X)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ X ∧ (hits p (Nat.log p (2*n)) n).card ≤ t) :
    A*s.card ≤ X := by
  let d := Nat.log p X + 1
  let a := 2*p-1
  have hd : A*2^t*a*p ≤ d := Nat.le_succ_of_le (Nat.le_log_of_pow_le hp hx)
  have sub : s ⊆ range (p^d) := fun n hn =>
    mem_range.mpr (lt_of_le_of_lt (hs n hn).1 (Nat.lt_pow_succ_log_self hp X))
  have hw : s.card * 2^d ≤ 2^t * a^d := by
    calc
      _ = ∑ _n ∈ s, 2^d := by simp
      _ ≤ ∑ n ∈ s, 2^t * w p d n := by
        apply sum_le_sum
        intro n hn
        have hsub : hits p d n ⊆ hits p (Nat.log p (2*n)) n := by
          intro i hi
          obtain ⟨hi, hc⟩ := mem_filter.mp hi
          have hl := Nat.le_log_of_pow_le hp (show p^i ≤ 2*n by
            have := Nat.mod_le n (p^i)
            omega)
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1, by omega⟩, hc⟩
        have := (card_le_card hsub).trans (hs n hn).2
        unfold w
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ => Nat.zero_le _)).trans (mass p d hp))
  have hx0 : X ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega : 0 < p) _) hx).ne'
  have hpx : p^d ≤ p*X := by
    unfold d
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx0)
  have ha : 0 < a := by unfold a; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a*p*2^d by positivity)
  calc
    _ = A*a*p*(s.card*2^d) := by ring
    _ ≤ A*a*p*(2^t*a^d) := Nat.mul_le_mul_left _ hw
    _ = A*2^t*a*p*a^d := by ring
    _ ≤ (a+d)*a^d := Nat.mul_le_mul_right _ (by omega)
    _ ≤ a*(a+1)^d := growth a d
    _ = a*2^d*p^d := by rw [show a+1 = 2*p by unfold a; omega, mul_pow, mul_assoc]
    _ ≤ a*2^d*(p*X) := Nat.mul_le_mul_left _ hpx
    _ = _ := by ring

def bad (p k X : ℕ) := (Ioc k X).filter fun n =>
  (hits p (Nat.log p (2*n)) n).card < (n.descFactorial (k+1)).factorization p

lemma single (p k A X : ℕ) (hp : p.Prime)
    (hx : p^(2*A*2^(2*A*(k+1))*(2*p-1)*p) ≤ X) :
    A*(bad p k X).card ≤ X := by
  let t := 2*A*(k+1)
  let P := fun n : ℕ => (hits p (Nat.log p (2*n)) n).card ≤ t
  let s := bad p k X
  have lo : 2*A*(s.filter P).card ≤ X := by
    refine few p t _ _ hp.one_lt hx _ ?_
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    exact ⟨(mem_Ioc.mp (mem_filter.mp hn).1).2,h⟩
  let u := s.filter fun n => ¬ P n
  have hi : 2*A*u.card ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    calc
      _ = ∑ _n ∈ u, t := by simp [t]; ring
      _ ≤ ∑ n ∈ u, (n.descFactorial (k+1)).factorization p := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn,h⟩ := mem_filter.mp hn
        exact (lt_trans (lt_of_not_ge h) (mem_filter.mp hn).2).le
      _ ≤ _ := by
        apply valSum p _ _ hp
        intro n hn
        exact mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
  have he : (s.filter P).card + u.card = s.card := card_filter_add_card_filter_not ..
  change A*s.card ≤ X
  rw [← he, mul_add]
  rw [mul_assoc] at lo hi
  omega

end SmallCarry

open SmallCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44_H2_R1.H1 := by
  classical
  intro k C
  let S := (range (k+2)).filter Nat.Prime
  let A := (S.card+1)*C
  let B := fun p : ℕ => p^(2*A*2^(2*A*(k+1))*(2*p-1)*p)
  refine ⟨(∑ p ∈ S, B p) + 1, ?_⟩
  intro X hX
  let U := S.biUnion fun p => bad p k X
  have hu : A*U.card ≤ S.card*X := by
    refine le_trans (Nat.mul_le_mul_left A card_biUnion_le) ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ S, X := by
        apply sum_le_sum
        intro p hp
        exact single p k A X (mem_filter.mp hp).2
          ((single_le_sum (f := B) (fun _ _ => Nat.zero_le _) hp).trans (by omega))
      _ = _ := by simp
  have hlt : C*U.card < X := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (S.card+1) h
    rw [← mul_assoc, add_mul S.card 1 X, one_mul] at hh
    change S.card*X + X ≤ A*U.card at hh
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_)) hlt
  intro n hn
  obtain ⟨hn,p,hp,hpk,h⟩ := mem_filter.mp hn
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
    mem_filter.mpr ⟨hn,?_⟩⟩
  have hk := (mem_Ioc.mp hn).1
  have he : n.descFactorial (k+1) = n * (k.factorial * (n-1).choose k) := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.succ_sub_one]
  have hf := (Nat.factorial_pos k).ne'
  have hb := (Nat.choose_pos (by omega : k ≤ n-1)).ne'
  rw [he, Nat.factorization_mul (by omega : n ≠ 0) (mul_ne_zero hf hb),
    Nat.factorization_mul hf hb, Finsupp.add_apply, Finsupp.add_apply]
  exact h
