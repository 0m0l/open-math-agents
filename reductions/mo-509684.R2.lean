import OMAStatements.S_mo_509684
import Mathlib

namespace OMA.R_mo_509684_R2

open OMA.S_mo_509684 (divisibleCount)

/- Reduction credited to @bigdegenenergy. The seed record at 514 is stated
   in certificate form, so that the same arithmetic test can be iterated. -/

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → j < 4 →
    ∃ s : Finset ℕ, 4 - j ≤ s.card ∧
      ∀ q ∈ s, 1 < q ∧ q < 514 - j ∧ q ∣ 514 - j ∧
        ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e

def H2 : Prop :=
  ∀ p : ℕ, 257 ≤ p → p.Prime →
    (∀ j : ℕ, 0 < j → j < 2 ^ (Nat.digits 2 p).sum →
      ∃ s : Finset ℕ, 2 ^ (Nat.digits 2 p).sum - j ≤ s.card ∧
        ∀ q ∈ s, 1 < q ∧ q < 2 * p - j ∧ q ∣ 2 * p - j ∧
          ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e) →
    ∃ P : ℕ, p < P ∧ P.Prime ∧
      ∀ j : ℕ, 0 < j → j < 2 ^ (Nat.digits 2 P).sum →
        ∃ s : Finset ℕ, 2 ^ (Nat.digits 2 P).sum - j ≤ s.card ∧
          ∀ q ∈ s, 1 < q ∧ q < 2 * P - j ∧ q ∣ 2 * P - j ∧
            ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e

lemma seed_certificate : H1 := by
  intro j hj hj'
  interval_cases j
  · refine ⟨{3, 9, 19}, by decide, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by decide, by decide, by decide, 3, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, 2, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 19, 1, by decide, by decide, by decide⟩
  · refine ⟨{2, 4}, by decide, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨by decide, by decide, by decide, 2, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 2, 2, by decide, by decide, by decide⟩
  · refine ⟨{7}, by decide, ?_⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst q
    exact ⟨by decide, by decide, by decide, 7, 1, by decide, by decide, by decide⟩

private lemma binary_step (n k : ℕ) :
    (¬ 2 ∣ n.choose k) ↔ k % 2 ≤ n % 2 ∧ ¬ 2 ∣ (n / 2).choose (k / 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k)
    (p := 2)).dvd_iff (dvd_refl 2)
  by_cases hl : k % 2 ≤ n % 2
  · have hsmall : (n % 2).choose (k % 2) = 1 := by
      have hc : k % 2 = 0 ∨ k % 2 = n % 2 := by omega
      rcases hc with hc | hc <;> rw [hc] <;> simp
    simpa [hsmall, hl] using not_congr h
  · have hz : (n % 2).choose (k % 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h, hz, hl]

private lemma odd_count (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => ¬ 2 ∣ n.choose k)).card =
      2 ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    let s := (Finset.range (n / 2 + 1)).filter (fun k => ¬ 2 ∣ (n / 2).choose k)
    have hcard : ((Finset.range (n + 1)).filter (fun k => ¬ 2 ∣ n.choose k)).card =
        (s ×ˢ Finset.range (n % 2 + 1)).card := by
      apply Finset.card_bij (fun k _ => (k / 2, k % 2))
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk, ho⟩
        have hkn := Finset.mem_range.mp hk
        obtain ⟨hrem, hd⟩ := (binary_step n k).mp ho
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hd⟩, Finset.mem_range.mpr (by omega)⟩
      · intro a _ b _ hab
        have h₁ := congrArg Prod.fst hab
        have h₂ := congrArg Prod.snd hab
        change a / 2 = b / 2 at h₁
        change a % 2 = b % 2 at h₂
        omega
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        have div : (2 * a + b) / 2 = a := by omega
        have rem : (2 * a + b) % 2 = b := by omega
        refine ⟨2 * a + b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · apply (binary_step _ _).mpr
          rw [rem, div]
          exact ⟨by omega, hd⟩
        · simp [div, rem]
    rw [hcard, Finset.card_product, Finset.card_range]
    change (((Finset.range (n / 2 + 1)).filter (fun k => ¬ 2 ∣ (n / 2).choose k)).card) *
      (n % 2 + 1) = 2 ^ (Nat.digits 2 n).sum
    rw [ih (n / 2) (by omega), Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn,
      List.sum_cons, pow_add, Nat.mul_comm]
    have hd : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hd with hd | hd <;> simp [hd]

private lemma block_mod (p : ℕ) (hp : p.Prime) (e a : ℕ) :
    ((a + 1) * p ^ e - 1).choose (p ^ e - 1) ≡ 1 [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have hrem : p - 1 < p := by have := hp.pos; omega
    have split (b : ℕ) (hb : 0 < b) : b * p - 1 = (b - 1) * p + (p - 1) := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      rw [Nat.succ_sub_one, Nat.succ_mul]
      have := hp.pos
      omega
    have hm (b : ℕ) : (b * p + (p - 1)) % p = p - 1 := by
      rw [Nat.mul_comm b p, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hd (b : ℕ) : (b * p + (p - 1)) / p = b := by
      rw [Nat.mul_comm b p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrem]
      omega
    rw [pow_succ, ← Nat.mul_assoc,
      split ((a + 1) * p ^ e) (Nat.mul_pos (by omega) (pow_pos hp.pos _)),
      split (p ^ e) (pow_pos hp.pos _)]
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)).trans ?_
    rw [hm, hm, hd, hd, Nat.choose_self, one_mul]
    exact ih

private lemma pow_bad {t p e : ℕ} (ht : 0 < t) (hp : p.Prime) (he : 0 < e)
    (hdiv : p ^ e ∣ t) : ¬ t ∣ t.choose (p ^ e) := by
  obtain ⟨a, ha⟩ := hdiv
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
  have ht' : t = (a + 1) * p ^ e := by simpa [Nat.mul_comm] using ha
  have hq : 0 < p ^ e := pow_pos hp.pos _
  have hbin := Nat.add_one_mul_choose_eq (t - 1) (p ^ e - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel (by omega : 1 ≤ p ^ e)] at hbin
  rintro ⟨b, hb⟩
  have hc : (t - 1).choose (p ^ e - 1) = b * p ^ e := by
    apply Nat.eq_of_mul_eq_mul_left ht
    simpa [hb, Nat.mul_assoc] using hbin
  have hpd : p ∣ (t - 1).choose (p ^ e - 1) := by
    rw [hc]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) b
  have hm := (block_mod p hp e a).dvd_iff (dvd_refl p)
  rw [← ht'] at hm
  exact hp.not_dvd_one (hm.mp hpd)

private lemma twice_prime_count {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    divisibleCount (2 * p) + 2 ^ (Nat.digits 2 p).sum = 2 * p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => (by omega : (2 : ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h))
  have hmid : ¬ p ∣ (2 * p).choose p := by
    have h := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2) (b := 1)
    rw [mul_one, Nat.mul_comm p 2, Nat.choose_one_right] at h
    exact fun hd => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) ((h.dvd_iff (dvd_refl p)).mp hd))
  let odd := (Finset.range (2 * p + 1)).filter (fun k => ¬ 2 ∣ (2 * p).choose k)
  have hpnot : p ∉ odd := by
    intro hm
    have hh := (binary_step (2 * p) p).mp (Finset.mem_filter.mp hm).2
    have hd : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) hd
  have hbad : (Finset.range (2 * p + 1)).filter (fun k => ¬ 2 * p ∣ (2 * p).choose k) =
      insert p odd := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, odd]
    constructor
    · rintro ⟨hk, hnd⟩
      by_cases e : k = p
      · exact Or.inl e
      by_cases hv : 2 ∣ (2 * p).choose k
      · exfalso
        apply hnd (hcop.mul_dvd_of_dvd_of_dvd hv ?_)
        have hn0 : k ≠ 0 := by rintro rfl; simp at hv
        have hn1 : k ≠ 2 * p := by intro h; rw [h, Nat.choose_self] at hv; omega
        have hn : ¬ p ∣ k := by
          rintro ⟨a, ha⟩
          have hle : p * a ≤ p * 2 := by rw [← ha, Nat.mul_comm p 2]; omega
          have hle' : a ≤ 2 := Nat.le_of_mul_le_mul_left hle hp.pos
          interval_cases a
          · simp at ha; contradiction
          · simp at ha; contradiction
          · rw [Nat.mul_comm p 2] at ha; contradiction
        have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
          (n := 2 * p) (k := k)).dvd_iff (dvd_refl p)
        have hz : (2 * p) % p = 0 := Nat.mul_mod_left 2 p
        have hkpos : 0 < k % p := by
          have := mt Nat.dvd_iff_mod_eq_zero.mpr hn
          omega
        rw [hz, Nat.choose_eq_zero_of_lt hkpos, zero_mul] at h
        exact h.mpr (dvd_zero p)
      · exact Or.inr ⟨hk, hv⟩
    · rintro (he | ⟨hk, hnd⟩)
      · subst k
        exact ⟨by omega, fun h => hmid ((dvd_mul_left p 2).trans h)⟩
      · exact ⟨hk, fun h => hnd ((dvd_mul_right 2 p).trans h)⟩
  have hodd : odd.card = 2 ^ (Nat.digits 2 p).sum := by
    change ((Finset.range (2 * p + 1)).filter (fun k => ¬ 2 ∣ (2 * p).choose k)).card = _
    rw [odd_count, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : 2 * p ≠ 0)]
    congr 1
    have hd : (2 * p) / 2 = p := by omega
    have hm : (2 * p) % 2 = 0 := by omega
    simp [hd, hm]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * p + 1))
    (fun k => 2 * p ∣ (2 * p).choose k)
  rw [hbad, Finset.card_insert_of_notMem hpnot, hodd, Finset.card_range] at h
  change divisibleCount (2 * p) + (2 ^ (Nat.digits 2 p).sum + 1) = 2 * p + 1 at h
  omega

private lemma count_le_of_witnesses {t : ℕ} (ht : 1 < t) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q < t ∧ ¬ t ∣ t.choose q) :
    divisibleCount t + s.card + 1 ≤ t := by
  have h0 : 0 ∉ s := fun h => (Nat.lt_irrefl 0) (hs 0 h).1
  have ht' : t ∉ insert 0 s := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, fun h => (Nat.lt_irrefl t) (hs t h).2.1⟩
  have hsub : insert t (insert 0 s) ⊆
      (Finset.range (t + 1)).filter (fun k => ¬ t ∣ t.choose k) := by
    intro q hq
    simp only [Finset.mem_insert] at hq
    refine Finset.mem_filter.mpr ?_
    rcases hq with rfl | rfl | hq
    · exact ⟨Finset.mem_range.mpr (by omega), by simp [Nat.ne_of_gt ht]⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by simp [Nat.ne_of_gt ht]⟩
    · exact ⟨Finset.mem_range.mpr (by have := (hs q hq).2.1; omega), (hs q hq).2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem ht', Finset.card_insert_of_notMem h0] at hcard
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (t + 1)) (fun k => t ∣ t.choose k)
  rw [Finset.card_range] at h
  change divisibleCount t + _ = t + 1 at h
  omega

private lemma record_of_certificate {p : ℕ} (hp : p.Prime) (hp0 : 257 ≤ p)
    (hc : ∀ j : ℕ, 0 < j → j < 2 ^ (Nat.digits 2 p).sum →
      ∃ s : Finset ℕ, 2 ^ (Nat.digits 2 p).sum - j ≤ s.card ∧
        ∀ q ∈ s, 1 < q ∧ q < 2 * p - j ∧ q ∣ 2 * p - j ∧
          ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e) :
    1 < 2 * p ∧ ¬ (2 * p).Prime ∧
      ∀ t : ℕ, 0 < t → t < 2 * p → divisibleCount t < divisibleCount (2 * p) := by
  have hf := twice_prime_count hp (by omega)
  have hD := Finset.card_filter_le (Finset.range (p + 1)) (fun k => ¬ 2 ∣ p.choose k)
  rw [odd_count, Finset.card_range] at hD
  refine ⟨by omega, ?_, ?_⟩
  · intro hn
    have h := (hn.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp (dvd_mul_right 2 p)
    omega
  · intro t ht htp
    by_cases ht1 : t = 1
    · subst t
      have h : divisibleCount 1 = 2 := by decide
      omega
    have ht' : 1 < t := by omega
    by_cases hfar : t ≤ divisibleCount (2 * p)
    · have hb := count_le_of_witnesses ht' ∅ (by simp)
      simp only [Finset.card_empty, add_zero] at hb
      omega
    · obtain ⟨s, hs, hq⟩ := hc (2 * p - t) (by omega) (by omega)
      have heq : 2 * p - (2 * p - t) = t := by omega
      rw [heq] at hq
      have hb := count_le_of_witnesses ht' s (by
        intro q hmem
        obtain ⟨hq0, hqt, hd, r, e, hr, he, rfl⟩ := hq q hmem
        exact ⟨by omega, hqt, pow_bad ht hr he hd⟩)
      omega

private lemma seed_record (h : H1) : divisibleCount 514 = 510 ∧
    ∀ t : ℕ, 0 < t → t < 514 → divisibleCount t < divisibleCount 514 := by
  have hp : Nat.Prime 257 := by norm_num
  have hD : 2 ^ (Nat.digits 2 257).sum = 4 := by decide
  have hf := twice_prime_count hp (by decide)
  rw [hD] at hf
  have hr := record_of_certificate hp (by decide) (by rw [hD]; exact h)
  exact ⟨by change divisibleCount 514 + 4 = 514 at hf; omega, hr.2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_509684.main := by
  intro hseed hnext
  have grow (B : ℕ) : ∃ p : ℕ, B < p ∧ 257 ≤ p ∧ p.Prime ∧
      ∀ j : ℕ, 0 < j → j < 2 ^ (Nat.digits 2 p).sum →
        ∃ s : Finset ℕ, 2 ^ (Nat.digits 2 p).sum - j ≤ s.card ∧
          ∀ q ∈ s, 1 < q ∧ q < 2 * p - j ∧ q ∣ 2 * p - j ∧
            ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e := by
    induction B with
    | zero =>
      refine ⟨257, by decide, le_rfl, by norm_num, ?_⟩
      have hd : 2 ^ (Nat.digits 2 257).sum = 4 := by decide
      rw [hd]
      exact hseed
    | succ B ih =>
      obtain ⟨p, hpB, hp0, hp, hc⟩ := ih
      obtain ⟨P, hPp, hP, hPc⟩ := hnext p hp0 hp hc
      exact ⟨P, by omega, by omega, hP, hPc⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp0, hp, hc⟩ := grow B
  exact ⟨2 * p, record_of_certificate hp hp0 hc, by omega⟩

end OMA.R_mo_509684_R2
