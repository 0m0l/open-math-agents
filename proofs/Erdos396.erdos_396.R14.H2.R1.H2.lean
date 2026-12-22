import OMAReductions.R_Erdos396_erdos_396_R14_H2_R1

/-! Counting carry-free residues and charging their contributions to a factorial. -/
open Finset
namespace CarryCount

def residues (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => ((residues p n) ×ˢ range ((p+1)/2)).image fun z => z.1 + p^n*z.2

lemma size (p n : ℕ) : (residues p n).card ≤ ((p+1)/2)^n := by
  induction n with
  | zero => simp [residues]
  | succ n ih =>
    rw [residues, pow_succ]
    apply card_image_le.trans
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ ih

lemma belongs (p y : ℕ) (h : ∀ a : ℕ, 2*(y % p^a) < p^a)
    (n : ℕ) : y % p^n ∈ residues p n := by
  induction n with
  | zero => simp [residues, Nat.mod_one]
  | succ n ih =>
    let r := y % p^(n+1)
    have hr : 2*r < p^n*p := by simpa [r, pow_succ] using h (n+1)
    have hd : 2*(r / p^n) < p := by
      apply Nat.lt_of_mul_lt_mul_left (a := p^n)
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le r _)).trans_lt hr
    rw [residues]
    refine mem_image.mpr ⟨(y % p^n, r / p^n), mem_product.mpr ⟨ih, mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    change y % p^n + p^n*(r / p^n) = r
    have hm : r % p^n = y % p^n := Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))
    rw [← hm, add_comm, Nat.div_add_mod]

lemma decay (p b : ℕ) (hb : 3*b ≤ 2*p) (n : ℕ) :
    (n+6)^2*b^n ≤ 36*p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1+6)^2 ≤ 3*(n+6)^2 := by
      apply (Nat.le_add_right _ (n^2 + 8*n + 10)).trans
      exact le_of_eq (by ring)
    rw [pow_succ b, pow_succ p]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    calc
      _ = (n+1+6)^2*b^n*(3*b) := by ring
      _ ≤ (n+1+6)^2*b^n*(2*p) := Nat.mul_le_mul_left _ hb
      _ = 2*(n+1+6)^2*(b^n*p) := by ring
      _ ≤ 3*(n+6)^2*(b^n*p) := Nat.mul_le_mul_right _ h
      _ = 3*((n+6)^2*b^n)*p := by ring
      _ ≤ 3*(36*p^n)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = _ := by ring

lemma budget (T L : ℕ) (ht : 1 < T) (P : Finset ℕ) (E : ℕ → Finset ℕ)
    (h : ∀ p ∈ P, p.Prime ∧ T^(L*(E p).card) ≤ p^(T/p)) :
    L*(P.biUnion E).card ≤ T := by
  apply (Nat.mul_le_mul_left L card_biUnion_le).trans
  rw [mul_sum]
  apply (Nat.pow_le_pow_iff_right ht).mp
  rw [← Finset.prod_pow_eq_pow_sum]
  apply (Finset.prod_le_prod' (g := fun p => p^(T/p)) (fun p hp => (h p hp).2)).trans
  apply le_trans _ (Nat.factorial_le_pow T)
  apply Nat.le_of_dvd (Nat.factorial_pos T)
  have primes : ∀ p ∈ P, Nat.Prime p := fun p hp => (h p hp).1
  clear h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    rw [prod_insert hn]
    have hp := primes p (by simp)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (primes q (by simp [hq]))).mpr
        (by rintro rfl; contradiction)).pow _ _
    · rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos T).ne',
        Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.le_succ (Nat.log p T)))]
      simpa using single_le_sum (f := fun i => T / p^i) (s := Ico 1 (Nat.log p T + 1 + 1))
        (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p T + 1 + 1) by simp)
    · exact ih (fun q hq => primes q (by simp [hq]))

open scoped Classical
noncomputable def bad (T M c p : ℕ) : Finset ℕ :=
  (range T).filter fun t =>
    let x := M*(t+1)-c
    p ∣ x ∧ ∀ a : ℕ, 2*((x/p) % p^a) < p^a

lemma count (T M c p n : ℕ) (hc : c ≤ M) (hp : 0 < p) (hm : p.Coprime M) :
    (bad T M c p).card ≤ (T / p^(n+1)+1)*((p+1)/2)^n := by
  let D := p^(n+1)
  let x := fun t => M*(t+1)-c
  have hx (t : ℕ) : x t + c = M*(t+1) := by
    unfold x
    rw [mul_add, mul_one]
    omega
  let F := fun t => (t / D, (x t / p) % p^n)
  have he : (bad T M c p).card ≤ ((range (T/D+1)) ×ˢ residues p n).card := by
    apply card_le_card_of_injOn F
    · intro t ht
      obtain ⟨ht', _, h⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp ht').le)), belongs p (x t / p) h n⟩
    · intro t ht u hu eq
      have hq : t / D = u / D := congrArg Prod.fst eq
      have hr : x t / p ≡ x u / p [MOD p^n] := congrArg Prod.snd eq
      have hh : x t ≡ x u [MOD D] := by
        have ha := hr.mul_left' p
        rw [Nat.mul_div_cancel' (show p ∣ x t from (mem_filter.mp ht).2.1),
          Nat.mul_div_cancel' (show p ∣ x u from (mem_filter.mp hu).2.1)] at ha
        simpa [D, pow_succ'] using ha
      have hg := hh.add_right c
      rw [hx, hx] at hg
      have hj : t ≡ u [MOD D] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        (Nat.ModEq.cancel_left_of_coprime (hm.pow_left (n+1)) hg)
      change t % D = u % D at hj
      have ha := Nat.div_add_mod t D
      rw [hq, hj, Nat.div_add_mod] at ha
      exact ha.symm
  rw [card_product, card_range] at he
  exact he.trans (Nat.mul_le_mul_left _ (size p n))

lemma charge (T L M c p : ℕ) (ht : 1 < T) (hc : c ≤ M) (hp : 3 ≤ p)
    (hm : p.Coprime M) (hs : p^(72*L+2) ≤ T) :
    T^(L*(bad T M c p).card) ≤ p^(T/p) := by
  have hl := Nat.le_log_of_pow_le (by omega : 1 < p) hs
  let n := Nat.log p T - 1
  have hn : Nat.log p T = n+1 := by unfold n; omega
  have hd := Nat.pow_log_le_self p (by omega : T ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by omega : 1 < p) T
  rw [hn] at hd hu
  let b := (p+1)/2
  have hsmall : (n+2)*L*2*b^n ≤ p^n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 36)
    rw [← mul_assoc]
    apply le_trans _ (decay p b (by unfold b; omega) n)
    apply Nat.mul_le_mul_right
    have h : 72*L ≤ n := by omega
    nlinarith [Nat.mul_le_mul_left (n+2) h, Nat.zero_le n]
  let q := T / p^(n+1)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  apply (Nat.pow_le_pow_left hu.le _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  calc
    _ ≤ (n+2)*(L*((q+1)*b^n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count T M c p n hc (by omega) hm))
    _ ≤ (n+2)*(L*((2*q)*b^n)) := by gcongr; omega
    _ = q*((n+2)*L*2*b^n) := by ring
    _ ≤ q*p^n := Nat.mul_le_mul_left _ hsmall
    _ ≤ T/p := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_assoc, ← pow_succ]
      exact Nat.div_mul_le_self _ _

end CarryCount
open CarryCount

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14_H2_R1.H2 := by
  classical
  intro k B L hb _
  refine ⟨72*L+2, 2, by omega, ?_⟩
  intro T ht i hi
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k+1)
  let P := (range (T+1)).filter fun p => Nat.Prime p ∧ B < p ∧ p^(72*L+2) ≤ T
  have hM : 0 < M := prod_pos fun q hq => pow_pos (mem_filter.mp hq).2.pos _
  have hc : i+1 ≤ M := by
    have h2 : 2 ∈ (Icc 1 B).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr (by omega), Nat.prime_two⟩
    have hd : 2^(k+1) ∣ M := dvd_prod_of_mem (fun q => q^(k+1)) h2
    have := Nat.le_of_dvd hM hd
    have := Nat.lt_two_pow_self (n := k+1)
    omega
  refine ⟨P.biUnion (bad T M (i+1)), budget T L ht P _ ?_, ?_⟩
  · intro p hp
    obtain ⟨_, hp', hbp, hs⟩ := mem_filter.mp hp
    refine ⟨hp', charge T L M _ p ht hc (by omega) ?_ hs⟩
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hq', hq''⟩ := mem_filter.mp hq
    have := (mem_Icc.mp hq').2
    exact ((Nat.coprime_primes hp' hq'').mpr (by omega)).pow_right _
  · intro t ht' hout p hp hbp hs
    dsimp only
    rw [Nat.sub_sub, add_comm 1 i]
    intro hd
    by_contra! h
    have hpt : p ≤ T := (Nat.le_self_pow (by omega : 72*L+2 ≠ 0) p).trans hs
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hbp, hs⟩
    exact hout (mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨ht', hd, h⟩⟩)
