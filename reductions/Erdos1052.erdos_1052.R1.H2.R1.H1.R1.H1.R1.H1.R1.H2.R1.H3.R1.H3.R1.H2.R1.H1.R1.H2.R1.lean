import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! A finite-cutoff reduction using a weighted estimate for the prime successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

open Finset

private theorem filter_parts (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Disjoint (S.filter P) (S.filter fun p => ¬ P p) ∧
      S.filter P ∪ (S.filter fun p => ¬ P p) = S := by
  constructor
  · exact disjoint_left.mpr (by
      intro p hp hn
      exact (mem_filter.mp hn).2 (mem_filter.mp hp).2)
  · ext p
    by_cases h : P p <;> simp [h]

private theorem product_subset_dvd {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p) ∣ ∏ p ∈ T, f p := by
  have hd : Disjoint S (T \ S) := disjoint_left.mpr (by
    intro p hp hn
    exact (mem_sdiff.mp hn).2 hp)
  have hu : S ∪ (T \ S) = T := by
    ext p
    by_cases hp : p ∈ S
    · simp [hp, h hp]
    · simp [hp]
  refine ⟨∏ p ∈ T \ S, f p, ?_⟩
  rw [← prod_union hd, hu]

private theorem product_erase {S : Finset ℕ} {p : ℕ} (h : p ∈ S) (f : ℕ → ℕ) :
    (∏ q ∈ S, f q) = f p * (∏ q ∈ S.erase p, f q) := by
  calc
    _ = ∏ q ∈ insert p (S.erase p), f q := by rw [insert_erase h]
    _ = _ := prod_insert (by simp)

private theorem prime_product {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ (∏ p ∈ S, f p) ↔ ∃ p ∈ S, q ∣ f p := by
  induction S using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert p S hp ih =>
    rw [prod_insert hp, hq.dvd_mul, ih]
    constructor
    · rintro (h | ⟨a, ha, hd⟩)
      · exact ⟨p, mem_insert_self .., h⟩
      · exact ⟨a, mem_insert_of_mem ha, hd⟩
    · rintro ⟨a, ha, hd⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact Or.inl hd
      · exact Or.inr ⟨a, ha, hd⟩

private theorem prime_base {p a n : ℕ} (hp : p.Prime) (h : p ∣ a^n) : p ∣ a := by
  induction n with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ n ih =>
    rw [pow_succ, hp.dvd_mul] at h
    exact h.elim ih id

private theorem cancel_dvd {a b c : ℕ} (ha : a ≠ 0) (h : a*b ∣ a*c) : b ∣ c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, mul_left_cancel₀ ha (by simpa only [mul_assoc] using hk)⟩

private theorem prime_gt_three {p : ℕ} (h : p.Prime ∧ p ≠ 2 ∧ p ≠ 3) : 3 < p := by
  have hp := h.1.two_le
  have h2 := h.2.1
  have h3 := h.2.2
  omega

private theorem edge_bound {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq3 : 3 < q) (h : q ∣ p+1) : 2*q ≤ p+1 := by
  have odd_mod {a : ℕ} (ha : a.Prime) (ha2 : a ≠ 2) : a % 2 = 1 := by
    have hn : ¬ 2 ∣ a := fun d =>
      ha2 (((Nat.dvd_prime ha).mp d).resolve_left (by decide)).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  have hpmod := odd_mod hp hp2
  have hqmod := odd_mod hq (by omega)
  obtain ⟨k, hk⟩ := h
  have hm := congrArg (fun a : ℕ => a % 2) hk
  change (p+1)%2 = (q*k)%2 at hm
  have hpm : (p+1)%2 = 0 := by omega
  rw [hpm, Nat.mul_mod, hqmod, one_mul, Nat.mod_mod] at hm
  have hk0 : k ≠ 0 := by
    intro e
    simp [e] at hk
  calc
    2*q = q*2 := Nat.mul_comm _ _
    _ ≤ q*k := Nat.mul_le_mul_left q (by omega)
    _ = p+1 := hk.symm

private theorem successor_facts {t : ℕ} {Q : Finset ℕ}
    (qp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^(2^t)+1)*256*(∏ p ∈ Q, (p+1)) =
      2^(2^t+1)*243*(∏ p ∈ Q, p)) :
    (∀ p ∈ Q, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ Q) ∧
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ Q, (p+1)) ∧
    (¬ (3:ℕ)^6 ∣ ∏ p ∈ Q, (p+1)) := by
  let A := ∏ p ∈ Q, (p+1)
  have transfer {d : ℕ} (h : d ∣ A) :
      d ∣ 2^(2^t+1)*243*(∏ p ∈ Q, p) := by
    rw [← E]
    exact dvd_mul_of_dvd_right h _
  have off_constants {q : ℕ} (hq : q.Prime) (hb : 3 < q) :
      ¬ q ∣ (2:ℕ)^(2^t+1)*243 := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · have h' := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) (prime_base hq h)
      omega
    · change q ∣ (3:ℕ)^5 at h
      have h' := Nat.le_of_dvd (by decide : 0 < (3:ℕ)) (prime_base hq h)
      omega
  have member {q : ℕ} (hq : q.Prime) (hb : 3 < q) (h : q ∣ A) : q ∈ Q := by
    have d := (hq.dvd_mul.mp (transfer h)).resolve_left (off_constants hq hb)
    obtain ⟨p, hp, hd⟩ := (prime_product hq Q id).mp d
    change q ∣ p at hd
    have e := ((Nat.dvd_prime (qp p hp).1).mp hd).resolve_left hq.ne_one
    simpa only [e] using hp
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hb hd
    apply member hq hb
    apply hd.trans
    change p+1 ∣ ∏ a ∈ Q, (a+1)
    rw [product_erase hp (fun a => a+1)]
    exact ⟨_, rfl⟩
  · intro q hq hb hd
    have hqQ := member hq hb ((show q ∣ q*q from ⟨q, rfl⟩).trans hd)
    have h := transfer hd
    have hprod : (∏ p ∈ Q, p) = q * (∏ p ∈ Q.erase q, p) :=
      product_erase hqQ id
    have hreorder :
        2^(2^t+1)*243*(q*(∏ p ∈ Q.erase q, p)) =
          q*(2^(2^t+1)*243*(∏ p ∈ Q.erase q, p)) := by ac_rfl
    rw [hprod, hreorder] at h
    have d := (hq.dvd_mul.mp (cancel_dvd hq.ne_zero h)).resolve_left
      (off_constants hq hb)
    obtain ⟨p, hp, hqp⟩ := (prime_product hq (Q.erase q) id).mp d
    change q ∣ p at hqp
    have e := ((Nat.dvd_prime (qp p (mem_erase.mp hp).2).1).mp hqp).resolve_left
      hq.ne_one
    exact (mem_erase.mp hp).1 e.symm
  · intro hd
    have h := transfer hd
    change 243*3 ∣ _ at h
    have hreorder : 2^(2^t+1)*243*(∏ p ∈ Q, p) =
        243*(2^(2^t+1)*(∏ p ∈ Q, p)) := by ac_rfl
    rw [hreorder] at h
    rcases Nat.prime_three.dvd_mul.mp
        (cancel_dvd (by decide : (243:ℕ) ≠ 0) h) with h2 | hQ
    · have h32 := prime_base Nat.prime_three h2
      norm_num at h32
    · obtain ⟨p, hp, h3p⟩ := (prime_product Nat.prime_three Q id).mp hQ
      change 3 ∣ p at h3p
      have e := ((Nat.dvd_prime (qp p hp).1).mp h3p).resolve_left (by decide)
      exact (qp p hp).2.2 e.symm

private theorem two_power {n : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q = 2) : ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
    have d : 2 ∣ n := by simpa only [h q hq hd] using hd
    obtain ⟨a, ha⟩ := d
    have ha0 : a ≠ 0 := by
      intro e
      exact hn (by simp [ha, e])
    have han : a < n := by omega
    obtain ⟨k, hk⟩ := ih a han ha0 (fun p hp hp' =>
      h p hp (hp'.trans ⟨2, by simpa [mul_comm] using ha⟩))
    exact ⟨k+1, by rw [ha, hk, pow_succ']⟩

private theorem power_dvd_product {S : Finset ℕ} {a : ℕ} (f : ℕ → ℕ)
    (h : ∀ p ∈ S, a ∣ f p) : a^S.card ∣ ∏ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [card_insert_of_notMem hp, pow_succ', prod_insert hp]
    exact mul_dvd_mul (h p (mem_insert_self ..))
      (ih (fun q hq => h q (mem_insert_of_mem hq)))

set_option maxHeartbeats 1500000 in
private theorem tail_sum {Q : Finset ℕ}
    (qp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (close : ∀ p ∈ Q, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ Q)
    (noSq : ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ Q, (p+1))
    (noSix : ¬ (3:ℕ)^6 ∣ ∏ p ∈ Q, (p+1))
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ p ∈ Q.filter (fun p => 2^(m+1) < p), (1/(p:ℝ))) ≤
      ((m:ℝ)+6)/(2:ℝ)^m := by
  classical
  let Y : ℝ := (2:ℝ)^m
  let w (p : ℕ) : ℝ := min 1 (Y/((p:ℝ)-1))
  let z (p : ℕ) : ℝ := if 2^(m+1) < p then Y/(p:ℝ) else 0
  let v (p : ℕ) : ℝ := w p + z p
  let C (p q : ℕ) : Prop := q.Prime ∧ 3 < q ∧ q ∣ p+1
  let N := Q.filter (fun p => ∃ q, C p q)
  let L := Q.filter (fun p => ¬ ∃ q, C p q)
  let f (p : ℕ) : ℕ := if h : ∃ q, C p q then Classical.choose h else 0
  have Ypos : 0 < Y := by dsimp [Y]; positivity
  have ppos {p : ℕ} (hp : p ∈ Q) : 0 < (p:ℝ)-1 := by
    have h : (3:ℝ) < (p:ℝ) := by exact_mod_cast prime_gt_three (qp p hp)
    linarith
  have wn {p : ℕ} (hp : p ∈ Q) : 0 ≤ w p :=
    le_min (by norm_num) (div_nonneg Ypos.le (ppos hp).le)
  have wone (p : ℕ) : w p ≤ 1 := min_le_left _ _
  have wratio (p : ℕ) : w p ≤ Y/((p:ℝ)-1) := min_le_right _ _
  have high {p : ℕ} (hp : 2^(m+1) < p) : 2*Y ≤ (p:ℝ)-1 := by
    have h : (2:ℝ)^(m+1)+1 ≤ (p:ℝ) := by
      exact_mod_cast (show (2:ℕ)^(m+1)+1 ≤ p by omega)
    rw [pow_succ] at h
    dsimp [Y]
    linarith
  have recip {p : ℕ} (hp : p ∈ Q) : Y/(p:ℝ) ≤ Y/((p:ℝ)-1) :=
    div_le_div_of_nonneg_left Ypos.le (ppos hp) (by linarith)
  have half {p : ℕ} (hp : p ∈ Q) (h : 2^(m+1) < p) :
      Y/((p:ℝ)-1) ≤ 1/2 :=
    (div_le_iff₀ (ppos hp)).2 (by linarith only [high h])
  have vone {p : ℕ} (hp : p ∈ Q) : v p ≤ 1 := by
    by_cases h : 2^(m+1) < p
    · simp only [v, z, if_pos h]
      linarith only [wratio p, recip hp, half hp h]
    · simpa only [v, z, if_neg h, add_zero] using wone p
  have vratio {p : ℕ} (hp : p ∈ Q) : v p ≤ (2*Y)/((p:ℝ)-1) := by
    rw [mul_div_assoc]
    by_cases h : 2^(m+1) < p
    · simp only [v, z, if_pos h]
      linarith only [wratio p, recip hp]
    · simp only [v, z, if_neg h, add_zero]
      have hnonneg : 0 ≤ Y/((p:ℝ)-1) := div_nonneg Ypos.le (ppos hp).le
      linarith only [wratio p, hnonneg]
  have fspec {p : ℕ} (hp : p ∈ N) : C p (f p) := by
    have h : ∃ q, C p q := (mem_filter.mp hp).2
    simpa only [f, dif_pos h] using Classical.choose_spec h
  have finj : Set.InjOn f (↑N : Set ℕ) := by
    intro p hp q hq e
    change p ∈ N at hp
    change q ∈ N at hq
    by_contra hn
    have hpQ : p ∈ Q := (mem_filter.mp hp).1
    have hqQ : q ∈ Q := (mem_filter.mp hq).1
    have hd : f p ∣ q+1 := by rw [e]; exact (fspec hq).2.2
    have hsub : insert p ({q}:Finset ℕ) ⊆ Q := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hpQ
      · exact hqQ
    have hd' : (p+1)*(q+1) ∣ ∏ a ∈ Q, (a+1) := by
      have hnp : p ∉ ({q}:Finset ℕ) := by simpa using hn
      simpa only [prod_insert hnp, prod_singleton] using
        product_subset_dvd hsub (fun a => a+1)
    exact noSq (f p) (fspec hp).1 (fspec hp).2.1
      ((mul_dvd_mul (fspec hp).2.2 hd).trans hd')
  have edge {p q : ℕ} (hp : p ∈ Q) (hc : C p q) : z p + w p ≤ w q := by
    have hq := close p hp q hc.1 hc.2.1 hc.2.2
    have hd : 2*(q:ℝ) ≤ (p:ℝ)+1 := by
      exact_mod_cast edge_bound (qp p hp).1 (qp p hp).2.1 hc.1 hc.2.1 hc.2.2
    have hq' := ppos hq
    by_cases h : 2^(m+1) < p
    · have dbl : Y/((p:ℝ)-1) ≤ (Y/((q:ℝ)-1))/2 := by
        calc
          _ ≤ Y/(2*((q:ℝ)-1)) :=
            div_le_div_of_nonneg_left Ypos.le (by linarith) (by linarith)
          _ = _ := by field_simp [hq'.ne'] <;> ring
      rw [show z p = Y/(p:ℝ) by simp [z, h]]
      change Y/(p:ℝ) + w p ≤ min 1 (Y/((q:ℝ)-1))
      exact le_min (by linarith only [recip hp, wratio p, half hp h])
        (by linarith only [recip hp, wratio p, dbl])
    · rw [show z p = 0 by simp [z, h], zero_add]
      change w p ≤ min 1 (Y/((q:ℝ)-1))
      exact le_min (wone p) ((wratio p).trans
        (div_le_div_of_nonneg_left Ypos.le hq' (by linarith)))
  have image_sum : (∑ p ∈ N, w (f p)) ≤ ∑ p ∈ Q, w p := by
    calc
      _ = ∑ p ∈ N.image f, w p := by
        symm
        exact sum_image (fun a ha b hb e => finj ha hb e)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact close p (mem_filter.mp hp).1 (f p) (fspec hp).1
            (fspec hp).2.1 (fspec hp).2.2
        · intro q hq _
          exact wn hq
  have nsum : (∑ p ∈ N, z p) + (∑ p ∈ N, w p) ≤ ∑ p ∈ Q, w p := by
    rw [← sum_add_distrib]
    exact (sum_le_sum (fun p hp => edge (mem_filter.mp hp).1 (fspec hp))).trans
      image_sum
  have parts := filter_parts Q (fun p => ∃ q, C p q)
  have ws : (∑ p ∈ N, w p) + (∑ p ∈ L, w p) = ∑ p ∈ Q, w p := by
    rw [← sum_union parts.1, parts.2]
  have zs : (∑ p ∈ N, z p) + (∑ p ∈ L, z p) = ∑ p ∈ Q, z p := by
    rw [← sum_union parts.1, parts.2]
  have leaf_bound : (∑ p ∈ Q, z p) ≤ ∑ p ∈ L, v p := by
    have hn : (∑ p ∈ N, z p) ≤ ∑ p ∈ L, w p := by
      rw [← ws] at nsum
      linarith only [nsum]
    have hl : (∑ p ∈ L, v p) = (∑ p ∈ L, w p) + (∑ p ∈ L, z p) := by
      simp only [v, sum_add_distrib]
    rw [← zs, hl]
    exact add_le_add hn le_rfl
  let D := L.filter (fun p => 3 ∣ p+1)
  let U := L.filter (fun p => ¬ 3 ∣ p+1)
  have paid : (∑ p ∈ D, v p) ≤ 5 := by
    have hsub : D ⊆ Q := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
    have hd : (3:ℕ)^D.card ∣ ∏ p ∈ Q, (p+1) :=
      (power_dvd_product (fun p => p+1) (fun p hp => (mem_filter.mp hp).2)).trans
        (product_subset_dvd hsub (fun p => p+1))
    have hcard : D.card ≤ 5 := by
      by_contra h
      exact noSix ((pow_dvd_pow 3 (show 6 ≤ D.card by omega)).trans hd)
    calc
      _ ≤ ∑ _ ∈ D, (1:ℝ) := sum_le_sum (fun p hp => vone (hsub hp))
      _ ≤ 5 := by
        have hcast : (D.card:ℝ) ≤ 5 := by exact_mod_cast hcard
        simpa [nsmul_eq_mul] using hcast
  have free_power {p : ℕ} (hp : p ∈ U) : ∃ k : ℕ, p+1 = 2^(k+3) := by
    have hpower : ∃ k : ℕ, p+1 = 2^k := by
      apply two_power (by omega)
      intro q hq hd
      by_contra h2
      by_cases h3 : q = 3
      · exact (mem_filter.mp hp).2 (by simpa [h3] using hd)
      · have hq2 := hq.two_le
        exact (mem_filter.mp (mem_filter.mp hp).1).2 ⟨q, hq, by omega, hd⟩
    obtain ⟨k, hk⟩ := hpower
    have hpQ : p ∈ Q := (mem_filter.mp (mem_filter.mp hp).1).1
    have hp3 := prime_gt_three (qp p hpQ)
    have hk3 : 3 ≤ k := by
      by_contra h
      have hpow : (2:ℕ)^k ≤ 2^2 :=
        pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by omega)
      norm_num at hpow
      omega
    refine ⟨k-3, ?_⟩
    rwa [show k-3+3 = k by omega]
  let e (p : ℕ) : ℕ :=
    if h : ∃ k : ℕ, p+1 = 2^(k+3) then Classical.choose h else 0
  have epow {p : ℕ} (hp : p ∈ U) : p+1 = 2^(e p+3) := by
    simpa only [e, dif_pos (free_power hp)] using Classical.choose_spec (free_power hp)
  have einj : Set.InjOn e (↑U : Set ℕ) := by
    intro p hp q hq h
    have h₁ := epow (show p ∈ U from hp)
    have h₂ := epow (show q ∈ U from hq)
    rw [h] at h₁
    omega
  let M := m-1
  have hM : M+1 = m := by dsimp [M]; omega
  let g (k : ℕ) : ℝ := ((M-k : ℕ):ℝ) + 2*(1/2:ℝ)^(k-M)
  have step (k : ℕ) : g k - g (k+1) =
      if k < M then 1 else (1/2:ℝ)^(k-M) := by
    by_cases h : k < M
    · have h₁ : M-k = (M-(k+1))+1 := by omega
      have h₂ : k-M = 0 := by omega
      have h₃ : k+1-M = 0 := by omega
      simp only [g, if_pos h, h₁, h₂, h₃, Nat.cast_add, Nat.cast_one, pow_zero]
      ring
    · have h₁ : M-k = 0 := by omega
      have h₂ : M-(k+1) = 0 := by omega
      have h₃ : k+1-M = (k-M)+1 := by omega
      simp only [g, if_neg h, h₁, h₂, h₃, Nat.cast_zero, pow_succ]
      ring
  have free_point {p : ℕ} (hp : p ∈ U) : v p ≤ g (e p) - g (e p+1) := by
    have hpQ : p ∈ Q := (mem_filter.mp (mem_filter.mp hp).1).1
    rw [step]
    split_ifs with h
    · exact vone hpQ
    · have hpk := prime_gt_three (qp p hpQ)
      have hpow : p+1 = 2^(e p+2)*2 := by
        rw [← pow_succ]
        exact epow hp
      have hb : (2:ℕ)^(e p+2) ≤ p-1 := by omega
      have hbR : (2:ℝ)^(e p+2) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast hb
      have hexp : e p+2 = m+1+(e p-M) := by omega
      have hbase : (2:ℝ)^(m+1) = 2*Y := by
        rw [pow_succ]
        dsimp [Y]
        ring
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, hexp, pow_add, hbase] at hbR
      have invpow : (1/2:ℝ)^(e p-M) * (2:ℝ)^(e p-M) = 1 := by
        rw [← mul_pow]
        norm_num
      apply (vratio hpQ).trans
      apply (div_le_iff₀ (ppos hpQ)).2
      calc
        2*Y = (1/2:ℝ)^(e p-M) * ((2*Y) * (2:ℝ)^(e p-M)) := by
          rw [mul_left_comm, invpow, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hbR (by positivity)
  have telescopes (n : ℕ) :
      (∑ k ∈ range n, (g k - g (k+1))) = g 0 - g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      ring
  have free : (∑ p ∈ U, v p) ≤ (m:ℝ)+1 := by
    let I := U.image e
    let K := I.sup id + 1
    have hIK : I ⊆ range K := by
      intro k hk
      have hle : id k ≤ I.sup id := Finset.le_sup (f := id) hk
      exact mem_range.mpr (Nat.lt_succ_of_le hle)
    calc
      _ ≤ ∑ p ∈ U, (g (e p) - g (e p+1)) := sum_le_sum (fun _ hp => free_point hp)
      _ = ∑ k ∈ I, (g k - g (k+1)) := by
        symm
        exact sum_image (fun a ha b hb h => einj ha hb h)
      _ ≤ ∑ k ∈ range K, (g k - g (k+1)) := by
        apply sum_le_sum_of_subset_of_nonneg hIK
        intro k _ _
        rw [step]
        split_ifs <;> positivity
      _ = g 0 - g K := telescopes K
      _ ≤ (m:ℝ)+1 := by
        have hcast : (M:ℝ)+1 = (m:ℝ) := by exact_mod_cast hM
        have h0 : g 0 = (m:ℝ)+1 := by
          simp only [g, Nat.sub_zero, Nat.zero_sub, pow_zero, mul_one]
          linarith only [hcast]
        have hK : 0 ≤ g K := by dsimp [g]; positivity
        linarith only [h0, hK]
  have lp := filter_parts L (fun p => 3 ∣ p+1)
  have ls : (∑ p ∈ D, v p) + (∑ p ∈ U, v p) = ∑ p ∈ L, v p := by
    rw [← sum_union lp.1, lp.2]
  have bound : (∑ p ∈ Q, z p) ≤ (m:ℝ)+6 := by
    apply leaf_bound.trans
    rw [← ls]
    linarith only [add_le_add paid free]
  have zsum :
      (∑ p ∈ Q, z p) = Y * ∑ p ∈ Q.filter (fun p => 2^(m+1) < p), (1/(p:ℝ)) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : 2^(m+1) < p <;> simp [z, h, div_eq_mul_inv]
  rw [zsum] at bound
  exact (le_div_iff₀ Ypos).2 (by simpa only [mul_comm] using bound)

private theorem tail_product (S : Finset ℕ) (z : ℕ → ℝ)
    (hz : ∀ p ∈ S, 0 ≤ z p) :
    (∏ p ∈ S, (1+z p)) * (1-∑ p ∈ S, z p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hzS : ∀ q ∈ S, 0 ≤ z q := fun q hq => hz q (mem_insert_of_mem hq)
    have ha := hz p (mem_insert_self ..)
    have hs : 0 ≤ ∑ q ∈ S, z q := sum_nonneg hzS
    have hP : 0 ≤ ∏ q ∈ S, (1+z q) :=
      prod_nonneg (fun q hq => by linarith [hzS q hq])
    rw [prod_insert hp, sum_insert hp]
    calc
      _ = (∏ q ∈ S, (1+z q))*(1-∑ q ∈ S, z q) -
          (∏ q ∈ S, (1+z q))*(z p*(z p+∑ q ∈ S, z q)) := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg hP (mul_nonneg ha (add_nonneg ha hs)))
      _ ≤ 1 := ih hzS

private theorem le_two_pow (n : ℕ) : n+1 ≤ (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem error_lt_one {m : ℕ} (hm : 6 ≤ m) :
    ((m:ℝ)+6)/(2:ℝ)^m < 1 := by
  have h (n : ℕ) : (6+n)+6 < (2:ℕ)^(6+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 6+Nat.succ n = (6+n)+1 by omega, pow_succ]
      omega
  have hn := h (m-6)
  rw [show 6+(m-6) = m by omega] at hn
  apply (div_lt_iff₀ (show 0 < (2:ℝ)^m by positivity)).2
  rw [one_mul]
  exact_mod_cast hn

private theorem normalized_product {t : ℕ} {Q : Finset ℕ}
    (qp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^(2^t)+1)*256*(∏ p ∈ Q, (p+1)) =
      2^(2^t+1)*243*(∏ p ∈ Q, p)) :
    (∏ p ∈ Q, (1+1/(p:ℝ))) = (243:ℝ)/128 / (1+1/(2:ℝ)^(2^t)) := by
  let a : ℝ := (2:ℝ)^(2^t)
  let P := ∏ p ∈ Q, (p:ℝ)
  let N := ∏ p ∈ Q, ((p:ℝ)+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hP : 0 < P := prod_pos (fun p hp => by exact_mod_cast (qp p hp).1.pos)
  have er : (a+1)*256*N = a*2*243*P := by
    have e := congrArg (fun n : ℕ => (n : ℝ)) E
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at e
    simpa only [a, N, P, pow_succ] using e
  have hp : (∏ p ∈ Q, (1+1/(p:ℝ))) = N/P := by
    dsimp [N, P]
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (qp p hp).1.ne_zero
    field_simp [hn] <;> ring
  rw [hp]
  change N/P = (243:ℝ)/128 / (1+1/a)
  apply (div_eq_div_iff hP.ne' (show 1+1/a ≠ 0 by positivity)).2
  have core : (a+1)*N = a*((243:ℝ)/128)*P := by
    linear_combination (1/256:ℝ) * er
  have he : (1+1/a)*a = a+1 := by field_simp [ha.ne'] <;> ring
  apply mul_right_cancel₀ ha.ne'
  calc
    N*(1+1/a)*a = (a+1)*N := by rw [mul_assoc, he]; ring
    _ = a*((243:ℝ)/128)*P := core
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private theorem cutoff_facts {t m : ℕ} {Q : Finset ℕ} {r : ℕ}
    (hm : 6 ≤ m) (hmt : 2^(m+1) ≤ t)
    (qp : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (no23 : 23 ∉ Q) (no137 : 137 ∉ Q) (no547 : 547 ∉ Q)
    (E : (2^(2^t)+1)*256*(∏ p ∈ Q, (p+1)) =
      2^(2^t+1)*243*(∏ p ∈ Q, p))
    (hr : r ∈ Q) (hrLarge : t < r) (hr3 : r%3=2) :
    let S := Q.filter (fun p => p ≤ 2^(m+1))
    (∀ p ∈ S, p ≤ 2^(m+1) ∧ p.Prime ∧ 3 < p ∧ p ≠ 23 ∧ p ≠ 137 ∧ p ≠ 547) ∧
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ S) ∧
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ S, (p+1)) ∧
    (¬ (3:ℕ)^5 ∣ ∏ p ∈ S, (p+1)) ∧
    ((243:ℝ)/128 * (1-((m:ℝ)+6)/(2:ℝ)^m) / (1+1/(2:ℝ)^(m+1))
      ≤ ∏ p ∈ S, (1+1/(p:ℝ))) ∧
    ((∏ p ∈ S, (1+1/(p:ℝ))) ≤ (243:ℝ)/128) := by
  let S := Q.filter (fun p => p ≤ 2^(m+1))
  let T := Q.filter (fun p => ¬ p ≤ 2^(m+1))
  let d : ℝ := ((m:ℝ)+6)/(2:ℝ)^m
  let g (p : ℕ) : ℝ := 1+1/(p:ℝ)
  have ⟨close, noSq, noSix⟩ := successor_facts (t := t) qp E
  have full : (∏ p ∈ Q, g p) = (243:ℝ)/128 / (1+1/(2:ℝ)^(2^t)) :=
    normalized_product (t := t) qp E
  have full_hi : (∏ p ∈ Q, g p) ≤ (243:ℝ)/128 := by
    rw [full]
    simpa only [div_one] using
      (div_le_div_of_nonneg_left (show 0 ≤ (243:ℝ)/128 by norm_num)
        (show (0:ℝ) < 1 by norm_num)
        (show 1 ≤ 1+1/(2:ℝ)^(2^t) by
          have h : 0 ≤ 1/(2:ℝ)^(2^t) := by positivity
          linarith))
  have hsub : S ⊆ Q := fun _ hp => (mem_filter.mp hp).1
  have hspl := filter_parts Q (fun p => p ≤ 2^(m+1))
  have split_prod : (∏ p ∈ S, g p) * (∏ p ∈ T, g p) = ∏ p ∈ Q, g p := by
    rw [← prod_union hspl.1, hspl.2]
  have zr (p : ℕ) : 0 ≤ 1/(p:ℝ) := by positivity
  have posS : 0 ≤ ∏ p ∈ S, g p := prod_nonneg (fun p _ => by dsimp [g]; positivity)
  have oneT : 1 ≤ ∏ p ∈ T, g p := by
    have h : (∏ _ ∈ T, (1:ℝ)) ≤ ∏ p ∈ T, g p :=
      prod_le_prod (fun _ _ => by norm_num) (fun p _ => by dsimp [g]; linarith [zr p])
    simpa using h
  have posT : 0 ≤ ∏ p ∈ T, g p := by linarith
  have sumT : (∑ p ∈ T, (1/(p:ℝ))) ≤ d := by
    simpa only [T, d, not_le] using tail_sum qp close noSq noSix m (by omega)
  have prodT : (∏ p ∈ T, g p)*(1-d) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (show 1-d ≤ 1-∑ p ∈ T, (1/(p:ℝ)) by linarith) posT).trans
      (tail_product T (fun p => 1/(p:ℝ)) (fun p _ => zr p))
  have base : (2:ℝ)^(m+1) ≤ (2:ℝ)^(2^t) := by
    have h₁ := le_two_pow (m+1)
    have h₂ := le_two_pow t
    exact pow_le_pow_right₀ (by norm_num) (show m+1 ≤ 2^t by omega)
  have full_lo : (243:ℝ)/128/(1+1/(2:ℝ)^(m+1)) ≤ ∏ p ∈ Q, g p := by
    rw [full]
    have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
      (show 0 < (2:ℝ)^(m+1) by positivity) base
    have hden : 1+1/(2:ℝ)^(2^t) ≤ 1+1/(2:ℝ)^(m+1) := by linarith only [h]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  change
    (∀ p ∈ S, p ≤ 2^(m+1) ∧ p.Prime ∧ 3 < p ∧ p ≠ 23 ∧ p ≠ 137 ∧ p ≠ 547) ∧
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ S) ∧
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ S, (p+1)) ∧
    (¬ (3:ℕ)^5 ∣ ∏ p ∈ S, (p+1)) ∧
    ((243:ℝ)/128 * (1-d)/(1+1/(2:ℝ)^(m+1)) ≤ ∏ p ∈ S, g p) ∧
    ((∏ p ∈ S, g p) ≤ (243:ℝ)/128)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpQ := hsub hp
    exact ⟨(mem_filter.mp hp).2, (qp p hpQ).1, prime_gt_three (qp p hpQ),
      fun e => no23 (e ▸ hpQ), fun e => no137 (e ▸ hpQ), fun e => no547 (e ▸ hpQ)⟩
  · intro p hp q hq hq3 hd
    have hpQ := hsub hp
    have hqp := edge_bound (qp p hpQ).1 (qp p hpQ).2.1 hq hq3 hd
    exact mem_filter.mpr ⟨close p hpQ q hq hq3 hd,
      (show q ≤ p by omega).trans (mem_filter.mp hp).2⟩
  · intro q hq hq3 hd
    exact noSq q hq hq3 (hd.trans (product_subset_dvd hsub (fun p => p+1)))
  · intro h5
    have hrS : r ∉ S := fun h => (not_le_of_gt (lt_of_le_of_lt hmt hrLarge))
      (mem_filter.mp h).2
    have hsub' : insert r S ⊆ Q := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hr
      · exact hsub hp
    have hD : (r+1)*(∏ p ∈ S, (p+1)) ∣ ∏ p ∈ Q, (p+1) := by
      simpa only [prod_insert hrS] using product_subset_dvd hsub' (fun p => p+1)
    have h3 : 3 ∣ r+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    apply noSix
    apply dvd_trans _ hD
    rw [show (3:ℕ)^6 = 3 * 3^5 by decide]
    exact mul_dvd_mul h3 h5
  · calc
      _ = ((243:ℝ)/128/(1+1/(2:ℝ)^(m+1)))*(1-d) := by ring
      _ ≤ (∏ p ∈ Q, g p)*(1-d) :=
        mul_le_mul_of_nonneg_right full_lo (sub_nonneg.mpr (error_lt_one hm).le)
      _ = (∏ p ∈ S, g p)*((∏ p ∈ T, g p)*(1-d)) := by rw [← split_prod, mul_assoc]
      _ ≤ (∏ p ∈ S, g p)*1 := mul_le_mul_of_nonneg_left prodT posS
      _ = _ := mul_one _
  · calc
      _ = (∏ p ∈ S, g p)*1 := (mul_one _).symm
      _ ≤ (∏ p ∈ S, g p)*(∏ p ∈ T, g p) := mul_le_mul_of_nonneg_left oneT posS
      _ = _ := split_prod
      _ ≤ _ := full_hi

def H1 : Prop :=
  ∃ m : ℕ, 6 ≤ m ∧ ∀ S : Finset ℕ,
    (∀ p ∈ S, p ≤ 2^(m+1) ∧ p.Prime ∧ 3 < p ∧ p ≠ 23 ∧ p ≠ 137 ∧ p ≠ 547) →
    5 ∈ S →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ S) →
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ S, (p+1)) →
    (¬ (3:ℕ)^5 ∣ ∏ p ∈ S, (p+1)) →
    (243:ℝ)/128 * (1-((m:ℝ)+6)/(2:ℝ)^m) / (1+1/(2:ℝ)^(m+1))
      ≤ (∏ p ∈ S, (1+1/(p:ℝ))) →
    (∏ p ∈ S, (1+1/(p:ℝ))) ≤ (243:ℝ)/128 → False

def H2 : Prop :=
  ∃ m : ℕ, 6 ≤ m ∧ ∀ S : Finset ℕ,
    (∀ p ∈ S, p ≤ 2^(m+1) ∧ p.Prime ∧ 3 < p ∧ p ≠ 23 ∧ p ≠ 137 ∧ p ≠ 547) →
    5 ∉ S →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ S) →
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ ∏ p ∈ S, (p+1)) →
    (¬ (3:ℕ)^5 ∣ ∏ p ∈ S, (p+1)) →
    (243:ℝ)/128 * (1-((m:ℝ)+6)/(2:ℝ)^m) / (1+1/(2:ℝ)^(m+1))
      ≤ (∏ p ∈ S, (1+1/(p:ℝ))) →
    (∏ p ∈ S, (1+1/(p:ℝ))) ≤ (243:ℝ)/128 → False

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨m₁, hm₁, test₁⟩ ⟨m₂, hm₂, test₂⟩
  refine ⟨max (2^(m₁+1)) (2^(m₂+1)), ?_⟩
  intro t Q _ qp no23 no137 no547 F E _ _ roots
  obtain ⟨r, hr, _, _, _, _, _, hrPow, _, hr3⟩ := roots
  have hrLarge : t < r := by
    have h := prime_gt_three (qp r hr)
    have hd := Nat.le_of_dvd (show 0 < r-1 by omega) hrPow
    have hb := le_two_pow (t+2)
    omega
  by_contra bad
  have ht : max ((2:ℕ)^(m₁+1)) (2^(m₂+1)) < t := lt_of_not_ge bad
  by_cases h5 : 5 ∈ Q
  · have hmt : (2:ℕ)^(m₁+1) ≤ t := (le_max_left _ _).trans ht.le
    obtain ⟨hS, hc, hsq, hcost, hlo, hhi⟩ :=
      cutoff_facts hm₁ hmt qp no23 no137 no547 E hr hrLarge hr3
    have hb := le_two_pow (m₁+1)
    exact test₁ _ hS (mem_filter.mpr ⟨h5, by omega⟩) hc hsq hcost hlo hhi
  · have hmt : (2:ℕ)^(m₂+1) ≤ t := (le_max_right _ _).trans ht.le
    obtain ⟨hS, hc, hsq, hcost, hlo, hhi⟩ :=
      cutoff_facts hm₂ hmt qp no23 no137 no547 E hr hrLarge hr3
    exact test₂ _ hS (fun h => h5 (mem_filter.mp h).1) hc hsq hcost hlo hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
