import OMAReductions.R_oeis_a263992_R1_H2_R2

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem finish {m r a b : ℤ} (hm : m ≠ 0) (hr : m ∣ r^2+2)
    (he : a^2+2*b^2=m) (hd : m ∣ a-b*r) : ∃ c d : ℤ, a*c+b*d=1 := by
  obtain ⟨s,hs⟩ := hr
  have hd' : m ∣ a-r*b := by simpa only [mul_comm b r] using hd
  obtain ⟨t,ht⟩ := hd'
  refine ⟨t,s*b+r*t,?_⟩
  apply (mul_left_cancel₀ hm)
  linear_combination he - (a+r*b)*ht - b^2*hs

private theorem no_four {m r : ℤ} (hr : m ∣ r^2+2) : ¬(4 : ℤ) ∣ m := by
  intro h
  have he : (r^2+2)%4 = 0 := Int.emod_eq_zero_of_dvd (h.trans hr)
  rw [pow_two, Int.add_emod, Int.mul_emod] at he
  have hc : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  rcases hc with h | h | h | h <;> simp [h] at he

private theorem cancel_two {m z : ℤ} (h : m ∣ 2*z)
    (hz : 2 ∣ m → 2 ∣ z) (hm : ¬(4 : ℤ) ∣ m) : m ∣ z := by
  obtain ⟨k,hk⟩ := h
  have hp : Prime (2 : ℤ) := by norm_num
  have hk2 : (2 : ℤ) ∣ k := by
    by_cases he : (2 : ℤ) ∣ m
    · obtain ⟨l,hl⟩ := he
      have hl' : ¬ (2 : ℤ) ∣ l := by
        rintro ⟨v,hv⟩
        apply hm
        exact ⟨v, by rw [hl,hv]; ring⟩
      obtain ⟨s,hs⟩ := hz ⟨l,hl⟩
      have eq : 2*s=l*k := by rw [hl,hs] at hk; nlinarith only [hk]
      exact (hp.dvd_mul.mp ⟨s,eq.symm⟩).resolve_left hl'
    · have : (2 : ℤ) ∣ m*k := hk ▸ dvd_mul_right _ _
      exact (hp.dvd_mul.mp this).resolve_left he
  obtain ⟨s,hs⟩ := hk2
  refine ⟨s,?_⟩
  apply (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0))
  calc 2*z = m*k := hk
       _ = 2*(m*s) := by rw [hs]; ring

private theorem small_rep {m N M : ℕ} (hm : 0 < m) (r : ℤ)
    (hr : (m : ℤ) ∣ r^2+2) (hc : m < (N+1)*(M+1))
    (hb : (N:ℤ)^2+2*(M:ℤ)^2 < 3*(m:ℤ)) :
    ∃ a b : ℤ, 0 < a^2+2*b^2 ∧ a^2+2*b^2 < 3*(m:ℤ) ∧
      (m:ℤ) ∣ a-r*b ∧ (m:ℤ) ∣ a^2+2*b^2 := by
  haveI : NeZero m := ⟨by omega⟩
  let f : Fin (N+1) × Fin (M+1) → ZMod m :=
    fun x => (x.1.val : ZMod m) - (r : ZMod m) * (x.2.val : ZMod m)
  have hc' : Fintype.card (ZMod m) < Fintype.card (Fin (N+1) × Fin (M+1)) := by
    simpa [Fintype.card_prod, ZMod.card] using hc
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc'
  let a : ℤ := (x.1.val : ℤ) - y.1.val
  let b : ℤ := (x.2.val : ℤ) - y.2.val
  have h1 : (m : ℤ) ∣ a - r*b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1
    dsimp [a,b]
    push_cast
    dsimp [f] at hf
    linear_combination hf
  have h2 : (m : ℤ) ∣ a^2 + 2*b^2 := by
    rw [show a^2+2*b^2 = (a-r*b)*(a+r*b)+(r^2+2)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hr _)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hxy
    apply Prod.ext
    · apply Fin.ext
      dsimp [a] at hh
      omega
    · apply Fin.ext
      dsimp [b] at hh
      omega
  have hp : 0 < a^2+2*b^2 := by
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have bound (v L : ℤ) (hv : -L ≤ v ∧ v ≤ L) : v^2 ≤ L^2 := by
    have := mul_nonneg (sub_nonneg.mpr hv.2) (by omega : 0 ≤ L+v)
    nlinarith only [this]
  have ha : a^2 ≤ (N:ℤ)^2 := by
    apply bound
    dsimp [a]
    have hx := x.1.isLt
    have hy := y.1.isLt
    omega
  have hb' : b^2 ≤ (M:ℤ)^2 := by
    apply bound
    dsimp [b]
    have hx := x.2.isLt
    have hy := y.2.isLt
    omega
  exact ⟨a,b,hp,by linarith,h1,h2⟩

private theorem norm_rep {m : ℕ} (hm : 0 < m) (r : ℤ)
    (hr : (m : ℤ) ∣ r^2+2) : ∃ a b : ℤ, a^2+2*b^2=m ∧ (m:ℤ) ∣ a-b*r ∧ ∃ c d : ℤ, a*c+b*d=1 := by
  let K := Nat.sqrt m
  have hK : K^2 ≤ m := Nat.sqrt_le' m
  have hK' : m < (K+1)^2 := Nat.lt_succ_sqrt' m
  obtain ⟨a,b,hp,hs,h1,h2⟩ : ∃ a b : ℤ, 0 < a^2+2*b^2 ∧ a^2+2*b^2 < 3*(m:ℤ) ∧
      (m:ℤ) ∣ a-r*b ∧ (m:ℤ) ∣ a^2+2*b^2 := by
    by_cases he : K^2 = m
    · have hK0 : 0 < K := by nlinarith
      have hsK : K-1+1=K := by omega
      apply small_rep (N := K-1) (M := K) hm r hr
      · rw [hsK,← he]
        nlinarith
      · have hsK' : ((K-1:ℕ):ℤ)+1=K := by exact_mod_cast hsK
        have he' : (K:ℤ)^2=m := by exact_mod_cast he
        nlinarith
    · apply small_rep (N := K) (M := K) hm r hr
      · simpa [pow_two] using hK'
      · have hl : K^2 < m := lt_of_le_of_ne hK he
        have hl' : (K:ℤ)^2 < m := by exact_mod_cast hl
        linarith
  obtain ⟨k,hk⟩ := h2
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hk1 : 1 ≤ k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmz) (by omega : k ≤ 0)
    linarith
  have hk2 : k ≤ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (by omega : (3 : ℤ) ≤ k) (le_of_lt hmz)
    linarith
  interval_cases k
  · have eq : a^2+2*b^2 = (m : ℤ) := by simpa using hk
    have hd : (m : ℤ) ∣ a-b*r := by simpa [mul_comm] using h1
    exact ⟨a,b,eq,hd,finish (ne_of_gt hmz) hr eq hd⟩
  · have ha2 : (2 : ℤ) ∣ a^2 := ⟨(m : ℤ)-b^2, by nlinarith only [hk]⟩
    have ha' : (2 : ℤ) ∣ a := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow ha2
    obtain ⟨c, hc⟩ := ha'
    have eq : b^2+2*c^2 = (m : ℤ) := by rw [hc] at hk; nlinarith only [hk]
    have hd : (m : ℤ) ∣ b+r*c := by
      have hd2 : (m : ℤ) ∣ 2*(b+r*c) := by
        rw [show 2*(b+r*c) = r*(2*c-r*b)+(r^2+2)*b by ring]
        rw [hc] at h1
        exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left hr _)
      apply cancel_two hd2 _ (no_four hr)
      intro hm2
      have hp2 : Prime (2 : ℤ) := by norm_num
      have hr2 : (2 : ℤ) ∣ r^2 := by
        have h := dvd_sub (hm2.trans hr) (show (2 : ℤ) ∣ 2 by decide)
        simpa using h
      have hr' : (2 : ℤ) ∣ r := hp2.dvd_of_dvd_pow hr2
      have hb2 : (2 : ℤ) ∣ b^2 := by
        have h : (2 : ℤ) ∣ b^2+2*c^2 := eq.symm ▸ hm2
        have := dvd_sub h (show (2 : ℤ) ∣ 2*c^2 from dvd_mul_right _ _)
        simpa using this
      exact dvd_add (hp2.dvd_of_dvd_pow hb2) (dvd_mul_of_dvd_left hr' _)
    have eq' : b^2+2*(-c)^2 = (m : ℤ) := by simpa using eq
    have hd' : (m : ℤ) ∣ b-(-c)*r := by
      simpa only [neg_mul, sub_neg_eq_add, mul_comm c r] using hd
    exact ⟨b,-c,eq',hd',finish (ne_of_gt hmz) hr eq' hd'⟩

theorem OMA.solution : OMA.R_oeis_a263992_R1_H2_R2.H1 := by
  intro m r hm hr
  exact norm_rep hm r hr

