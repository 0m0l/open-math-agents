import OMAReductions.R_Erdos317_erdos_317_R1

namespace OMA.R_Erdos317_erdos_317_R1_H1_R1

open Finset

/-- Minimum spacing problem for the distinct ordinary subset sums on a finite grid. -/
def H1 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N,
    let L := Nat.lcmUpto n
    let P := L / Nat.lcmUpto n.sqrt
    let r := fun s : Finset (Fin n) => (∑ i ∈ s, L / (i.val + 1)) % P
    ∃ s t : Finset (Fin n), r s < r t ∧ 2^n * (r t - r s) ≤ C * L

/-- A missing primary factor forces a large prime power into the denominator.
This is a valuation comparison using the defining divisibilities of lcmUpto. -/
def H2 : Prop :=
  ∀ n k p : ℕ, 0 < k → k ≤ n → p.Prime →
    ¬ p ^ ((Nat.lcmUpto n / Nat.lcmUpto n.sqrt : ℕ)).factorization p ∣ Nat.lcmUpto n / k →
    ∃ j : ℕ, n.sqrt < p ^ j ∧ p ^ j ∣ k

lemma isolate (h : H2) (n : ℕ) (i : Fin n) (p : ℕ) (hp : p.Prime)
    (hm : ¬ p ^ ((Nat.lcmUpto n / Nat.lcmUpto n.sqrt : ℕ)).factorization p ∣ (Nat.lcmUpto n / (i.val + 1) : ℕ)) :
    ¬ (i.val+1) ∣ Nat.lcmUpto n.sqrt ∧
    ∀ q ∈ ((Nat.lcmUpto n / Nat.lcmUpto n.sqrt : ℕ)).primeFactors, q ≠ p →
      q ^ ((Nat.lcmUpto n / Nat.lcmUpto n.sqrt : ℕ)).factorization q ∣ (Nat.lcmUpto n / (i.val + 1) : ℕ) := by
  have hi : i.val + 1 ≤ n := i.isLt
  constructor
  · intro hd
    apply hm
    apply (Nat.ordProj_dvd ((Nat.lcmUpto n / Nat.lcmUpto n.sqrt : ℕ)) p).trans
    apply (Nat.dvd_div_iff_mul_dvd (show i.val+1 ∣ Nat.lcmUpto n from
      Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega,hi⟩))).mpr
    have hBL : Nat.lcmUpto n.sqrt ∣ Nat.lcmUpto n :=
      Finset.lcm_mono (f := id) (show Icc 1 n.sqrt ⊆ Icc 1 n from
        fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.sqrt_le_self n)⟩)
    rw [Nat.mul_comm]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq (Nat.div_mul_cancel hBL))
  · intro q hq hne
    by_contra hq'
    have hprime := (Nat.mem_primeFactors.mp hq).1
    obtain ⟨a,ha,da⟩ := h n _ p (Nat.succ_pos i.val) hi hp hm
    obtain ⟨b,hb,db⟩ := h n _ q (Nat.succ_pos i.val) hi hprime hq'
    have hc := (Nat.coprime_primes hp hprime).mpr (Ne.symm hne)
    have hd := (hc.pow a b).mul_dvd_of_dvd_of_dvd da db
    exact (Nat.lt_succ_sqrt n).not_ge
      ((Nat.mul_le_mul ha hb).trans ((Nat.le_of_dvd (Nat.succ_pos _) hd).trans hi))

lemma lift_sum (n P : ℕ) (w : Fin n → ℕ) (s : Finset (Fin n)) :
    (P : ℤ) ∣ (((∑ i ∈ s, w i) % P : ℕ) : ℤ) - ∑ i, (if i ∈ s then (1 : ℤ) else 0) * (w i : ℤ) := by
  have he : ∑ i, (if i ∈ s then (1 : ℤ) else 0) * (w i : ℤ) = ((∑ i ∈ s, w i : ℕ) : ℤ) := by
    simp [ite_mul, ← Finset.sum_filter]
  rw [he]
  let x := ∑ i ∈ s, w i
  have hx : (((∑ i ∈ s, w i) % P : ℕ) : ℤ) + (P : ℤ) * (x / P : ℕ) = (x : ℤ) := by
    exact_mod_cast Nat.mod_add_div x (P)
  refine ⟨-((x / P : ℕ) : ℤ), ?_⟩
  change _ - (x : ℤ) = _
  linarith

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_R1.H1 := by
  rintro ⟨C,N,h⟩ h₂
  refine ⟨C,N,fun n hn => ?_⟩
  obtain ⟨s,t,lt,bound⟩ := h n hn
  let P := Nat.lcmUpto n / Nat.lcmUpto n.sqrt
  let w := fun i : Fin n => Nat.lcmUpto n / (i.val + 1)
  let r := fun u : Finset (Fin n) => (∑ i ∈ u, w i) % P
  have hm : 0 < P := by
    have hd : Nat.lcmUpto n.sqrt ∣ Nat.lcmUpto n :=
      Finset.lcm_mono (f := id) (show Icc 1 n.sqrt ⊆ Icc 1 n from
        fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.sqrt_le_self n)⟩)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) hd) (Nat.lcmUpto_pos _)
  have ht : r t < P := Nat.mod_lt _ hm
  refine ⟨r t - r s, Nat.sub_pos_of_lt lt,
    (Nat.sub_le _ _).trans (ht.le.trans (Nat.div_le_self _ _)), bound, ?_⟩
  intro p hp
  let Q := p ^ P.factorization p
  let e := fun i : Fin n => (if i ∈ t then (1 : ℤ) else 0) - (if i ∈ s then (1 : ℤ) else 0)
  let d := fun i : Fin n => if Q ∣ w i then (0 : ℤ) else e i
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i
    simp only [d,e]
    split_ifs <;> norm_num
  · intro i hi
    have hx : ¬ Q ∣ w i := fun hd => hi (if_pos hd)
    have hu := isolate h₂ n i p (Nat.mem_primeFactors.mp hp).1 hx
    exact ⟨hu.1,hx,hu.2⟩
  · have hg := dvd_sub (lift_sum n P w t) (lift_sum n P w s)
    have hq : (Q : ℤ) ∣ (P : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd _ _)
    have hr : (Q : ℤ) ∣ ∑ i, (e i - d i) * (w i : ℤ) := by
      apply dvd_sum
      intro i _
      by_cases hd : Q ∣ w i
      · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
      · simp [d,hd]
    change (Q : ℤ) ∣ ((r t - r s : ℕ) : ℤ) - ∑ i, d i * (w i : ℤ)
    rw [Int.natCast_sub lt.le]
    simp only [e, sub_mul, sum_sub_distrib] at hr
    apply (dvd_add (hq.trans hg) hr).trans
    apply dvd_of_eq
    dsimp only [r,w,P]
    ring

end OMA.R_Erdos317_erdos_317_R1_H1_R1
