import OMAReductions.R_Erdos396_erdos_396_R33_H2_R1

/-! A square sieve by spacing and an integer telescoping sum. -/

open Finset OMA.R_Erdos396_erdos_396_R33_H2_R1

private lemma squareOffset (n p m : ℕ) (hp : p.Prime) (hm : m ≤ p) (hn : m ≤ n)
    (hd : p ^ 2 ∣ n.descFactorial m) : ∃ i < m, p ^ 2 ∣ n - i := by
  induction m with
  | zero => simp [hp.ne_one] at hd
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd
    by_cases h : p ∣ n - m
    · have hc : p.Coprime (n.descFactorial m) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro he
        obtain ⟨i, hi, hi'⟩ := window_offset n p m hp he
        have := Nat.le_of_dvd (show 0 < n - i - (n - m) by omega) (Nat.dvd_sub hi' h)
        omega
      rw [mul_comm] at hd
      exact ⟨m, by omega, (hc.pow_left 2).dvd_of_dvd_mul_left hd⟩
    obtain ⟨i, hi, hi'⟩ := ih (by omega) (by omega)
      (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd)
    exact ⟨i, by omega, hi'⟩

private lemma tailBound (T B r : ℕ) (hb : 0 < B) :
    (∑ j ∈ range r, (T / (B + j + 1) ^ 2 + 1)) + T / (B + r) ≤ T / B + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    let a := B + r
    have h : T / (a + 1) ^ 2 + T / (a + 1) ≤ T / a := by
      apply (Nat.le_div_iff_mul_le (show 0 < a by unfold a; omega)).mpr
      have hq : T / (a + 1) ^ 2 * (a + 1) ≤ T / (a + 1) := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        rw [mul_assoc, ← pow_two]
        exact Nat.div_mul_le_self _ _
      rw [add_mul]
      have hq' := (Nat.mul_le_mul_left (T / (a + 1) ^ 2) (Nat.le_succ a)).trans hq
      exact (Nat.add_le_add_right hq' _).trans (by rw [add_comm, ← Nat.mul_succ]; exact Nat.div_mul_le_self _ _)
    unfold a at h
    rw [← Nat.add_assoc B r 1]
    omega

private lemma spaced (s : Finset ℕ) (X d : ℕ) (hd : 0 < d)
    (hs : ∀ x ∈ s, x ≤ X) (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → d ∣ y - x) :
    s.card ≤ X / d + 1 := by
  rw [← card_range (X / d + 1)]
  have strict : ∀ x ∈ s, ∀ y ∈ s, x < y → x / d < y / d := by
    intro x hx y hy h
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.succ_mul]
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (hg x hx y hy h)
    have := Nat.div_mul_le_self x d
    omega
  apply card_le_card_of_injOn (fun x => x / d)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx)))
  · intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun h => (strict y hy x hx h).ne he.symm)
      (le_of_not_gt fun h => (strict x hx y hy h).ne he)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R33_H2_R1.H1 := by
  classical
  unfold H1
  intro progression repeated k B hb
  let S := (range (B + 1)).filter Nat.Prime
  let f := fun p : ℕ => p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1))
  let M := S.lcm f
  have hm : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h
    have hd := lcm_dvd_prod S f
    rw [show S.lcm f = 0 from h, zero_dvd_iff] at hd
    exact (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (mem_filter.mp hp).2.ne_zero) hd
  let L := (2 * B + 2) * M
  refine ⟨L * L, ?_⟩
  intro X hx
  let r := X.sqrt
  let T := X / M
  have hr : L ≤ r := Nat.le_sqrt.mpr hx
  have hT : B * r + 2 * (k + 1) ≤ T := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    have hr1 : 1 ≤ r := le_trans (show 1 ≤ L by unfold L; exact Nat.mul_pos (by omega) hm) hr
    calc
      _ ≤ ((2 * B + 2) * r) * M := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = L * r := by unfold L; ring
      _ ≤ r * r := Nat.mul_le_mul_right r hr
      _ ≤ X := Nat.sqrt_le X
  let P := progression k B X
  have low : T - (k + 1) ≤ P.card := by
    rw [← Nat.card_Ioc]
    have hj : ∀ j ∈ Ioc (k + 1) T, k + 1 < j * M := by
      intro j h
      exact lt_of_lt_of_le (mem_Ioc.mp h).1 (Nat.le_mul_of_pos_right j hm)
    apply card_le_card_of_injOn (fun j => j * M - 1)
    · intro j h
      have h1 := hj j h
      have h2 := (Nat.le_div_iff_mul_le hm).mp (show j ≤ X / M from (mem_Ioc.mp h).2)
      change j * M - 1 ∈ P
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro p hp hpb
      rw [Nat.sub_add_cancel (by omega)]
      exact dvd_trans (dvd_lcm (f := f) (show p ∈ S from
        mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)) (dvd_mul_left M j)
    · intro i hi j hj' he
      change i * M - 1 = j * M - 1 at he
      have := hj i hi
      have := hj j hj'
      exact Nat.eq_of_mul_eq_mul_right hm (by omega)
  have info : ∀ n ∈ P, k < n ∧ n ≤ X ∧ M ∣ n + 1 := by
    intro n hn
    obtain ⟨hi, hs⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    refine ⟨h1,h2,lcm_dvd ?_⟩
    intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    exact hs p hp (Nat.le_of_lt_succ (mem_range.mp ha))
  let A := fun i j : ℕ => P.filter fun n =>
    (B + j + 1).Prime ∧ (B + j + 1) ^ 2 ∣ n - i
  have cover : repeated k B X ⊆ (range (k + 1)).biUnion
      (fun i => (range r).biUnion (A i)) := by
    intro n hn
    obtain ⟨hn,p,hp,hb',hd⟩ := mem_filter.mp hn
    obtain ⟨h1,h2,_⟩ := info n hn
    obtain ⟨i,hi,hi'⟩ := squareOffset n p (k + 1) hp (by omega) h1 hd
    have hpr : p ≤ r := Nat.le_sqrt.mpr (by
      rw [← pow_two]
      exact (Nat.le_of_dvd (show 0 < n - i by omega) hi').trans (by omega))
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p - B - 1,mem_range.mpr (by omega),mem_filter.mpr ⟨hn,?_⟩⟩⟩
    rw [show B + (p - B - 1) + 1 = p by omega]
    exact ⟨hp,hi'⟩
  have upper : (repeated k B X).card ≤ (k + 1) * (T / B + r) := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    apply le_trans _ (show (∑ _i ∈ range (k + 1), (T / B + r)) ≤ (k + 1) * (T / B + r) by simp)
    apply sum_le_sum
    intro i hi
    have hik := mem_range.mp hi
    apply card_biUnion_le.trans
    apply le_trans _ ((Nat.le_add_right _ _).trans (tailBound T B r (by omega)))
    apply sum_le_sum
    intro j _
    let p := B + j + 1
    change (A i j).card ≤ X / M / p ^ 2 + 1
    rw [Nat.div_div_eq_div_mul]
    apply spaced _ X _ (by unfold p; positivity)
    · exact fun x hx => (info x (mem_filter.mp hx).1).2.1
    intro x hx y hy hxy
    obtain ⟨hx,hp,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,_,dy⟩ := mem_filter.mp hy
    obtain ⟨kx,_,mx⟩ := info x hx
    obtain ⟨ky,_,my⟩ := info y hy
    have hc : p.Coprime M := by
      apply Nat.Coprime.of_dvd_right (lcm_dvd_prod S f)
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨h,hq⟩ := mem_filter.mp hq
      have := mem_range.mp h
      exact ((Nat.coprime_primes hp hq).mpr (by omega)).pow_right _
    apply (hc.symm.pow_right 2).mul_dvd_of_dvd_of_dvd
    · simpa using Nat.dvd_sub my mx
    · rw [← show y - i - (x - i) = y - x by omega]
      exact Nat.dvd_sub dy dx
  change B * _ ≤ 2 * (k + 1) * P.card
  calc
    _ ≤ B * ((k + 1) * (T / B + r)) := Nat.mul_le_mul_left _ upper
    _ = (k + 1) * (T / B * B + B * r) := by ring
    _ ≤ (k + 1) * (2 * P.card) := Nat.mul_le_mul_left _ (by
      have := Nat.div_mul_le_self T B
      omega)
    _ = _ := by ring
