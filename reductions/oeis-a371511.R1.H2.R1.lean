import OMAReductions.R_oeis_a371511_R1
import Mathlib

/-!
A371511. Replace ordering against every competing prime by one explicit
upper bound on a witness. In base n the exclusive cutoff starts with
102 or, for n = 3 mod 4, 1023, followed by zeroes to length n.
For a smaller n-digit integer, at least one of the first three or four
digits repeats and that repeated digit is at most 1 or 2 respectively.
This forces the digit sum as soon as all required digits occur.
The exceptional bases 4,5,6 precede the uniform prefix observed in
Chai Wah Wu's table (https://oeis.org/A371511). The uniform prime
existence hypothesis is stronger than the original conjecture.
-/
namespace OMA.R_oeis_a371511_R1_H2_R1

private theorem full {n : ℕ} (hn : 3 < n) (l : List ℕ)
    (len : l.length ≤ n-1) (all : ∀ d < n-1, d ∈ l) :
    l.sum = (n-2)*(n-1)/2 := by
  have sub : Finset.range (n-1) ⊆ l.toFinset := fun d hd =>
    List.mem_toFinset.mpr (all d (Finset.mem_range.mp hd))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_range]
    exact l.toFinset_card_le.trans len)
  have h : (l : Multiset ℕ).dedup = (l : Multiset ℕ) := by
    apply Multiset.eq_of_le_of_card_le (Multiset.dedup_le _)
    change l.length ≤ l.toFinset.card
    rw [← eq, Finset.card_range]
    exact len
  have nodup : l.Nodup := Multiset.dedup_eq_self.mp h
  have hs := List.sum_toFinset (fun i : ℕ => i) nodup
  rw [← eq, Finset.sum_range_id, show n-1-1 = n-2 by omega, mul_comm] at hs
  simpa using hs.symm

private theorem leading {n q m : ℕ} (hn : 3 < n) (pos : 0 < q / n^m) :
    ∃ l : List ℕ, l.length = m ∧ Nat.digits n q = l ++ Nat.digits n (q / n^m) := by
  let a := Nat.digits n (q % n^m)
  have ha : a.length ≤ m := (Nat.digits_length_le_iff (by omega : 1 < n) _).mpr
    (Nat.mod_lt _ (pow_pos (by omega : 0 < n) _))
  refine ⟨a ++ List.replicate (m-a.length) 0, by simp; omega, ?_⟩
  have h := Nat.digits_append_zeroes_append_digits (n := q % n^m) (k := m-a.length)
    (by omega : 1 < n) pos
  rw [show (Nat.digits n (q%n^m)).length + (m-a.length) = m from Nat.add_sub_of_le ha,
    Nat.mod_add_div] at h
  exact h.symm

private theorem three (n q : ℕ) (hn : 3 < n) (all : ∀ d < n-1, d ∈ Nat.digits n q)
    (cut : q < (n^2+2)*n^(n-3)) :
    (Nat.digits n q).sum ≤ (n-2)*(n-1)/2 + 1 := by
  by_cases small : q < n^(n-1)
  · rw [full hn _ ((Nat.digits_length_le_iff (by omega : 1 < n) _).mpr small) all]
    omega
  have pos : 0 < n := by omega
  have low : n^2 ≤ q / n^(n-3) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_add, show 2+(n-3) = n-1 by omega]
    omega
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^(n-3))).mpr cut
  let x := q / n^(n-3) - n^2
  have hx : x ≤ 1 := by unfold x; omega
  obtain ⟨l,len,h⟩ := leading hn (show 0 < q / n^(n-3) by have := pow_pos pos 2; omega)
  rw [show q/n^(n-3) = x + n*(0+n*1) by simp [x,sq] at *; omega,
    Nat.digits_add n (by omega) _ _ (by omega) (.inr (by positivity)),
    Nat.digits_add n (by omega) _ _ (by omega) (.inr (by decide)),
    Nat.digits_of_lt n 1 (by decide) (by omega)] at h
  rw [h] at all ⊢
  have e := full hn (l ++ [0,1]) (by simp; omega) (by
    intro d hd
    have := all d hd
    simp at this ⊢
    rcases this with h|h|h|h
    · exact .inl h
    all_goals omega)
  simp at e ⊢
  omega

private theorem four (n q : ℕ) (hn : 3 < n) (all : ∀ d < n-1, d ∈ Nat.digits n q)
    (cut : q < ((n^2+2)*n+3)*n^(n-4)) :
    (Nat.digits n q).sum ≤ (n-2)*(n-1)/2 + 2 := by
  by_cases small : q < (n^2+2)*n^(n-3)
  · have := three n q hn all small
    omega
  have pos : 0 < n := by omega
  have low : (n^2+2)*n ≤ q / n^(n-4) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_assoc, ← pow_succ', show n-4+1 = n-3 by omega]
    omega
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^(n-4))).mpr cut
  let x := q / n^(n-4) - (n^2+2)*n
  have hx : x ≤ 2 := by unfold x; omega
  have pp : 0 < (n^2+2)*n := by positivity
  obtain ⟨l,len,h⟩ := leading hn (pp.trans_le low)
  rw [show q/n^(n-4) = x + n*(2+n*(0+n*1)) by
        rw [show n*(2+n*(0+n*1)) = (n^2+2)*n by ring]; exact (Nat.sub_add_cancel low).symm,
    Nat.digits_add n (by omega) _ _ (by omega) (.inr (by positivity)),
    Nat.digits_add n (by omega) _ _ (by omega) (.inl (by decide)),
    Nat.digits_add n (by omega) _ _ (by omega) (.inr (by decide)),
    Nat.digits_of_lt n 1 (by decide) (by omega)] at h
  rw [h] at all ⊢
  have e := full hn (l ++ [2,0,1]) (by simp; omega) (by
    intro d hd
    have := all d hd
    simp at this ⊢
    rcases this with h|h|h|h|h
    · exact .inl h
    all_goals omega)
  simp at e ⊢
  omega

private def ds (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t+1, q => if q = 0 then [] else q%n :: ds n t (q/n)

private theorem read_digits (n t q : ℕ) (hn : 1 < n) (hq : q < n^t) :
    Nat.digits n q = ds n t q := by
  induction t generalizing q with
  | zero =>
    rw [pow_zero] at hq
    simp [show q = 0 by omega, ds]
  | succ t ih =>
    by_cases h : q = 0
    · simp [h,ds]
    rw [pow_succ] at hq
    rw [Nat.digits_eq_cons_digits_div hn h, ds, if_neg h,
      ih _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hq)]

private def good (n q : ℕ) := q.Prime ∧ (∀ d < n-1, d ∈ Nat.digits n q) ∧
  n-1 ∉ Nat.digits n q

private theorem early (n p : ℕ) (hn : 3 < n) (hp : p.Prime)
    (bound : p < n^n) (pr : (∀ d : Fin (n-1), d.val ∈ ds n n p) ∧ n-1 ∉ ds n n p)
    (check : ∀ i : Fin (p+1-(n^2+2)*n^(n-3)),
      let q := i.val+(n^2+2)*n^(n-3)
      (n = 6 → ¬ 2 ∣ q ∧ ¬ 3 ∣ q) →
      (∀ d : Fin (n-1), d.val ∈ ds n n q) →
      n-1 ∉ ds n n q → (ds n n q).sum ≤ (n-2)*(n-1)/2+1) :
    good n p ∧ ∀ q ≤ p, good n q → (Nat.digits n q).sum ≤ (n-2)*(n-1)/2+1 := by
  constructor
  · unfold good
    rw [read_digits n n p (by omega) bound]
    exact ⟨hp, fun d hd => pr.1 ⟨d,hd⟩,pr.2⟩
  rintro q hq ⟨prime,all,no⟩
  by_cases small : q < (n^2+2)*n^(n-3)
  · exact three n q hn all small
  have hh := check ⟨q-(n^2+2)*n^(n-3), by omega⟩
  simp only [Nat.sub_add_cancel (le_of_not_gt small)] at hh
  rw [← read_digits n n q (by omega) (by omega)] at hh
  apply hh _ (fun d => all d.val d.isLt) no
  intro eq
  subst n
  norm_num at small
  exact ⟨fun h => by have := (prime.dvd_iff_eq (by decide : 2 ≠ 1)).mp h; omega,
    fun h => by have := (prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h; omega⟩

set_option maxRecDepth 4096 in
private theorem small_cases (n : ℕ) (hn : 3 < n) (hi : n < 7) :
    ∃ p, good n p ∧ ∀ q ≤ p, good n q → (Nat.digits n q).sum ≤ (n-2)*(n-1)/2+1 := by
  interval_cases n
  · exact ⟨73,early 4 73 hn (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨683,early 5 683 hn (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨8521,early 6 8521 hn (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)⟩

private theorem admissible (n s : ℕ) (hn : 3 < n) (hb : (n-2)*(n-1)/2 ≤ s)
    (hc : s.Coprime (n-1)) :
    (n-2)*(n-1)/2 + (if n%4 = 3 then 2 else 1) ≤ s := by
  let B := (n-2)*(n-1)/2
  have twice : B*2 = (n-2)*(n-1) := by
    have h := Finset.sum_range_id_mul_two (n-1)
    rw [Finset.sum_range_id, show n-1-1 = n-2 by omega, mul_comm (n-1)] at h
    exact h
  have ne : s ≠ B := by
    rintro rfl
    have div : n-1 ∣ B*2 := twice.symm ▸ dvd_mul_left _ _
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.symm.dvd_of_dvd_mul_left div)
    omega
  change B + _ ≤ s
  change B ≤ s at hb
  split
  · next h =>
      have hm := congrArg (fun x : ℕ => x%4) twice
      change B*2%4 = (n-2)*(n-1)%4 at hm
      rw [Nat.mul_mod (n-2), show (n-2)%4 = 1 by omega, show (n-1)%4 = 2 by omega] at hm
      by_contra! hlt
      have h2 : 2 ∣ Nat.gcd s (n-1) := Nat.dvd_gcd (by omega) (by omega)
      rw [hc.gcd_eq_one] at h2
      omega
  · omega

/-- A prime below the exclusive prefix 102 followed by zeroes. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n % 4 ≠ 3 →
  ∃ p : ℕ, p.Prime ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧ n-1 ∉ Nat.digits n p ∧
    p < (n^2+2)*n^(n-3)

/-- A prime below the exclusive prefix 1023 followed by zeroes. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n % 4 = 3 →
  ∃ p : ℕ, p.Prime ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧ n-1 ∉ Nat.digits n p ∧
    p < ((n^2+2)*n+3)*n^(n-4)

theorem main : H1 → H2 → OMA.R_oeis_a371511_R1.H2 := by
  intro h1 h2 n hn P
  have witness : ∃ p, good n p ∧ ∀ q ≤ p, good n q →
      (Nat.digits n q).sum ≤ (n-2)*(n-1)/2 + (if n%4 = 3 then 2 else 1) := by
    by_cases small : n < 7
    · rw [if_neg (by omega : n%4 ≠ 3)]
      exact small_cases n hn small
    split
    · next h =>
        obtain ⟨p,hp,all,no,cut⟩ := h2 n (by omega) h
        exact ⟨p,⟨hp,all,no⟩,fun q hq hgood => four n q hn hgood.2.1 (hq.trans_lt cut)⟩
    · next h =>
        obtain ⟨p,hp,all,no,cut⟩ := h1 n (by omega) h
        exact ⟨p,⟨hp,all,no⟩,fun q hq hgood => three n q hn hgood.2.1 (hq.trans_lt cut)⟩
  obtain ⟨p,hp,bound⟩ := witness
  refine ⟨p,hp,?_⟩
  intro q hq s low co lt
  exact lt_of_not_ge fun le => lt.not_ge ((bound q le hq).trans (admissible n s hn low co))

end OMA.R_oeis_a371511_R1_H2_R1
