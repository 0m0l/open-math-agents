import OMAReductions.R_oeis_a373545_R1

-- Reduction oeis-a373545.R1.H2.R1 of step oeis-a373545.R1.H2
-- Credit: @survexman

/-! The index-parity statement is reduced to a local one-step property of the sequence:
after an odd composite term the next term is even. An odd term always follows an even one
(it must be coprime to it), and an odd prime `p` is always followed by `2p` (lemmas copied
from `oeis-a373545.R1`). By induction the sequence alternates in parity, so an odd prime
sits at an odd index. The two remaining hypotheses cover odd composite terms that are prime
powers and those with at least two distinct prime factors. -/

namespace OMA.R_oeis_a373545_R1_H2_R1
open OMA.S_oeis_a373545

private noncomputable def b (t : ℕ) : ℕ := (pre t).getLastD 0

private lemma b_zero : b 0 = 2 := rfl

private lemma b_succ (t : ℕ) : b (t + 1) = next (pre t) := by
  simp [b, pre]

private lemma pre_len (t : ℕ) : (pre t).length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pre, ih]

private lemma pre_prefix (t : ℕ) : pre t = 1 :: ((List.range (t + 1)).map b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pre, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, b_succ]
    rw [ih]
    rfl

private lemma mem_pre {t m : ℕ} : m ∈ pre t ↔ m = 1 ∨ ∃ s ≤ t, b s = m := by
  simp [pre_prefix, eq_comm]

private lemma b_mem (t : ℕ) : b t ∈ pre t := mem_pre.mpr (Or.inr ⟨t, le_rfl, rfl⟩)

private lemma sum_bound {L : List ℕ} {m : ℕ} (h : m ∈ L) : m ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private lemma next_spec (t : ℕ) (ht : 1 < b t) :
    (0 < b (t+1) ∧ b (t+1) ∉ pre t) ∧
    (Odd (b t) → 1 < (b (t+1)).gcd (b t)) ∧
    (¬ Odd (b t) → (b (t+1)).Coprime (b t)) ∧
    (∀ m : ℕ, 0 < m → m ∉ pre t → (Odd (b t) → 1 < m.gcd (b t)) →
      (¬ Odd (b t) → m.Coprime (b t)) → b (t+1) ≤ m) := by
  rw [b_succ t]
  have fold_b : (pre t).getLastD 0 = b t := rfl
  simp only [next, fold_b]
  by_cases ho : Odd (b t)
  · rw [if_pos ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ 1 < m.gcd (b t)}
    let w := ((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · have hd : b t ∣ w := dvd_mul_left _ _
        have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right w (by omega)) (Nat.dvd_gcd hd dvd_rfl)
        omega
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun _ => hg, fun h => (h ho).elim,
      fun m hm hn hh _ => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩
  · rw [if_neg ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ m.Coprime (b t)}
    let w := 1+((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · exact (Nat.coprime_add_mul_right_left ..).2 (Nat.coprime_one_left _)
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun h => (ho h).elim, fun _ => hg,
      fun m hm hn _ hh => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩

private lemma b_gt_one (t : ℕ) : 1 < b t := by
  induction t with
  | zero => rw [b_zero]; decide
  | succ t ih =>
    have hs := (next_spec t ih).1
    by_contra! h
    have he : b (t+1) = 1 := by omega
    exact hs.2 (mem_pre.mpr (Or.inl he))

private lemma b_fresh (t : ℕ) : b (t+1) ∉ pre t := (next_spec t (b_gt_one t)).1.2

private lemma b_inj : Function.Injective b := by
  intro s t h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hs | ht
  · obtain ⟨t,rfl⟩ : ∃ i, t = i+1 := ⟨t-1,by omega⟩
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨s, by omega, h⟩))
  · obtain ⟨s,rfl⟩ : ∃ i, s = i+1 := ⟨s-1,by omega⟩
    exact b_fresh s (mem_pre.mpr (Or.inr ⟨t, by omega, h.symm⟩))

private lemma eventually_large (K : ℕ) : ∃ T : ℕ, ∀ t ≥ T, K < b t := by
  have hfin := (Set.finite_Iic K).preimage b_inj.injOn
  obtain ⟨U, hU⟩ := hfin.bddAbove
  refine ⟨U + 1, fun t ht => ?_⟩
  by_contra! h
  have : t ≤ U := hU (show t ∈ b ⁻¹' Set.Iic K from h)
  omega

private lemma odd_upper (t m : ℕ) (ho : Odd (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    {q : ℕ} (hq : q.Prime) (hqb : q ∣ b t) (hqm : q ∣ m) : b (t+1) ≤ m := by
  have hh : q ≤ m.gcd (b t) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hqm hqb)
  have hq1 := hq.one_lt
  exact (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun _ => by omega) (fun h => (h ho).elim)

private lemma even_upper (t m : ℕ) (he : Even (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    (hc : m.Coprime (b t)) : b (t+1) ≤ m :=
  (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun h => (Nat.not_odd_iff_even.mpr he h).elim) (fun _ => hc)

private lemma gcd_prime (t : ℕ) (ho : Odd (b t)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b t ∧ q ∣ b (t+1) := by
  have hh := (next_spec t (b_gt_one t)).2.1 ho
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : (b (t+1)).gcd (b t) ≠ 1)
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_right _ _), hd.trans (Nat.gcd_dvd_left _ _)⟩

/-- Every prime term whose double is unused is followed by that double. -/
private lemma after_prime (t p : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b t = p)
    (hn : 2*p ∉ pre t) : b (t+1) = 2*p := by
  have up := odd_upper t (2*p) (hb ▸ ho) (Nat.mul_pos (by decide) hp.pos) hn hp (hb ▸ dvd_rfl) (dvd_mul_left _ _)
  obtain ⟨q, hq, hqp, hqn⟩ := gcd_prime t (hb ▸ ho)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hb ▸ hqp)
  have hd : p ∣ b (t+1) := he ▸ hqn
  obtain ⟨j,hj⟩ := hd
  have hs := b_gt_one (t+1)
  have hle : j ≤ 2 := by
    rw [hj, mul_comm 2 p] at up
    exact Nat.le_of_mul_le_mul_left up hp.pos
  have hj1 : j ≠ 1 := by
    rintro rfl
    rw [mul_one] at hj
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨t, le_rfl, hb.trans hj.symm⟩))
  have hj0 : 0 < j := by by_contra! h; interval_cases j; simp_all
  have : j=2 := by omega
  simpa [this, mul_comm] using hj

private lemma b_eq_a (t : ℕ) : a (t + 2) = b t := by
  unfold a
  rw [if_neg (by omega), show t+2-1=t+1 by omega]
  rw [pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega),
    pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega)]
  cases t with
  | zero => rfl
  | succ t =>
    rw [pre, List.getD_append_right _ _ _ _ (by rw [pre_len]),pre_len]
    have hh : t+1+1-(t+2)=0 := by omega
    rw [hh]
    simpa using (b_succ t).symm

private lemma even_succ_odd (t : ℕ) (he : Even (b t)) : Odd (b (t+1)) := by
  by_contra hh
  have hc := (next_spec t (b_gt_one t)).2.2.1 (Nat.not_odd_iff_even.mpr he)
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh))
    (even_iff_two_dvd.mp he)
  change Nat.gcd _ _ = 1 at hc
  rw [hc] at hd
  norm_num at hd

private lemma prime_two_ne_of_odd {q m : ℕ} (h : Odd m) (hd : q ∣ m) : q ≠ 2 := by
  rintro rfl
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd) h

private lemma double_unused (t p : ℕ) (hp : p.Prime) (hb : b t = p) :
    2*p ∉ pre t := by
  intro hf
  have hp1 := hp.one_lt
  rcases mem_pre.mp hf with h | ⟨s, hs, he⟩
  · omega
  cases s with
  | zero => rw [b_zero] at he; omega
  | succ s =>
    have hn : p ∉ pre s := by
      intro hh
      rcases mem_pre.mp hh with h | ⟨v, hv, hvp⟩
      · exact hp.ne_one h
      · have ht := b_inj (hvp.trans hb.symm)
        omega
    have ho : Odd (b s) := by
      by_contra h
      have hodd := even_succ_odd s (Nat.not_odd_iff_even.mp h)
      rw [he] at hodd
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_right _ _)) hodd
    obtain ⟨q, hq, hqs, hqn⟩ := gcd_prime s ho
    rw [he] at hqn
    have hq2 := prime_two_ne_of_odd ho hqs
    rcases hq.dvd_mul.mp hqn with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      have hu := odd_upper s p ho hp.pos hn hp (hqp ▸ hqs) dvd_rfl
      rw [he] at hu
      omega

private lemma a_one : a 1 = 1 := by
  simp [a, pre]

private lemma a_zero : a 0 = 0 := by
  simp [a]

/-- After an odd prime-power term `q^k` (`k ≥ 2`) the next term is even. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Odd (a n) → IsPrimePow (a n) → ¬ (a n).Prime →
    Even (a (n + 1))

/-- After an odd term with at least two distinct prime factors the next term is even. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd (a n) → ¬ IsPrimePow (a n) → Even (a (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a373545_R1.H2 := by
  intro h1 h2
  have alternation : ∀ t : ℕ, (Even t → Even (b t)) ∧ (Odd t → Odd (b t)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [b_zero]; decide
    | succ t ih =>
      rcases Nat.even_or_odd t with ht | ht
      · have hb := ih.1 ht
        refine ⟨fun h => absurd h (by rw [Nat.not_even_iff_odd]; exact ht.add_one), fun _ => ?_⟩
        exact even_succ_odd t hb
      · have hb := ih.2 ht
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [Nat.not_odd_iff_even]; exact ht.add_one)⟩
        have hA : a (t + 2) = b t := b_eq_a t
        have hA1 : a (t + 2 + 1) = b (t + 1) := by
          rw [show t + 2 + 1 = t + 1 + 2 by omega]; exact b_eq_a (t + 1)
        by_cases hp : (b t).Prime
        · have hs := after_prime t (b t) hp hb rfl (double_unused t (b t) hp rfl)
          rw [hs]; exact even_two_mul _
        · by_cases hpp : IsPrimePow (b t)
          · have := h1 (t + 2) (by omega) (hA ▸ hb) (hA ▸ hpp) (hA ▸ hp)
            rwa [hA1] at this
          · have := h2 (t + 2) (by omega) (hA ▸ hb) (hA ▸ hpp)
            rwa [hA1] at this
  intro n p hp hp2 _ hn
  match n, hn with
  | 0, hn => rw [a_zero] at hn; exact absurd (hn ▸ hp) Nat.not_prime_zero
  | 1, hn => rw [a_one] at hn; exact absurd (hn ▸ hp) Nat.not_prime_one
  | t + 2, hn =>
    rw [b_eq_a] at hn
    have hodd : Odd (b t) := hn ▸ hp.odd_of_ne_two hp2
    rcases Nat.even_or_odd t with ht | ht
    · have he := (alternation t).1 ht
      exact absurd hodd (Nat.not_odd_iff_even.mpr he)
    · exact ht.add_even even_two

end OMA.R_oeis_a373545_R1_H2_R1
