import OMAReductions.R_oeis_a259084_R1

/-!
For a prime p, let q be the part of 10 coprime to p. A collision of suffixes forces a gap divisible by q^(4t-10) by LTE at 2 and 5. Count suffixes by extending each one by a block of four digits, omitting blocks with a leading zero.
-/

namespace A259084Cert2
open OMA.S_oeis_a259084 Finset

private def radix (p : ℕ) := if p = 2 then 5 else if p = 5 then 2 else 10

private theorem units {p : ℕ} (hp : p.Prime) (hb : p ≤ 373) :
    (p ≠ 2 → Nat.Coprime 2 p ∧ ¬2^11 ∣ (p+1)*(p-1)) ∧
    (p ≠ 5 → Nat.Coprime 5 p ∧ 5 ∣ p^4-1 ∧ ¬5^11 ∣ p^4-1) := by
  have hc : ∀ a : Fin 374, 1 < a.val →
      (a.val % 2 ≠ 0 → Nat.Coprime 2 a.val ∧ ¬2^11 ∣ (a.val+1)*(a.val-1)) ∧
      (a.val % 5 ≠ 0 → Nat.Coprime 5 a.val ∧ 5 ∣ a.val^4-1 ∧ ¬5^11 ∣ a.val^4-1) := by
    decide +kernel
  obtain ⟨h2,h5⟩ := hc ⟨p,by omega⟩ hp.one_lt
  constructor
  · intro hn
    exact h2 (fun h => hn ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)
  · intro hn
    exact h5 (fun h => hn ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)

private theorem expGap {p t i j : ℕ} (hp : p.Prime) (hb : p ≤ 373) (h : i < j)
    (he : p^i % 10000^t = p^j % 10000^t) : (radix p)^(4*t-10) ≤ j-i := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := j-i
  have hd : d ≠ 0 := by unfold d; omega
  have hm (r : ℕ) (hr : r^4 ∣ 10000) (hc : Nat.Coprime r p) :
      1 ≡ p^d [MOD r^(4*t)] := by
    have hc' : Nat.Coprime (r^(4*t)) (p^i) := (hc.pow_left _).pow_right _
    apply Nat.ModEq.cancel_left_of_coprime hc'
    rw [mul_one, ← pow_add, show i+d=j by unfold d; omega,pow_mul r]
    exact Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd hr _) (show p^i ≡ p^j [MOD 10000^t] from he)
  have ht : p^(2*d) > 1 := one_lt_pow₀ hp.one_lt (by omega)
  have h2 (hn : p ≠ 2) : 2^(4*t-10) ∣ d := by
    obtain ⟨hc,hu⟩ := (units hp hb).1 hn
    have hv := (hm 2 (by decide) hc).pow 2
    rw [one_pow, ← pow_mul, mul_comm d 2] at hv
    have hl := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ht)).mp hv.dvd'
    have hpp := hp.one_lt
    have hnd : ¬2 ∣ p := fun hv => hn ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hv).symm
    have ha := padicValNat.pow_two_sub_one hpp hnd
      (show 2*d ≠ 0 by omega) (even_two_mul d)
    have hpm : (p+1)*(p-1) ≠ 0 := mul_ne_zero (by omega) (by omega)
    rw [padicValNat_dvd_iff_le hpm, padicValNat.mul (by omega) (by omega)] at hu
    rw [padicValNat.mul (by decide) hd, padicValNat_self] at ha
    exact (padicValNat_dvd_iff_le hd).mpr (by omega)
  have h5 (hn : p ≠ 5) : 5^(4*t-10) ∣ d := by
    obtain ⟨hc,hu,hu'⟩ := (units hp hb).2 hn
    have hv := (hm 5 (by decide) hc).pow 4
    rw [one_pow, ← pow_mul, mul_comm d 4,pow_mul p 4] at hv
    have hl₀ : 1 < p^4 := one_lt_pow₀ hp.one_lt (by decide)
    have hlt : 1 < (p^4)^d := one_lt_pow₀ hl₀ hd
    have hl := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mp hv.dvd'
    have ha := padicValNat.pow_sub_pow (show Odd 5 by decide) hl₀ hu
      (fun hv => hn ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow hv)).symm) hd
    rw [one_pow] at ha
    rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hl₀)] at hu'
    exact (padicValNat_dvd_iff_le hd).mpr (by omega)
  apply Nat.le_of_dvd (show 0 < d by omega)
  unfold radix
  split
  · exact h5 (by omega)
  split
  · exact h2 (by omega)
  rw [show (10:ℕ) = 2*5 by decide,mul_pow]
  exact (((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    (h2 (by omega)) (h5 (by omega))


private def clean (t r : ℕ) := 0 ∉ Nat.digits 10 (r+10000^t)

private theorem separate {t r q : ℕ} (hr : r < 10000^t) (hq : 0 < q)
    (h : 0 ∉ Nat.digits 10 (r+10000^t*q)) :
    clean t r ∧ 0 ∉ Nat.digits 10 q := by
  let k := 4*t - (Nat.digits 10 r).length
  have hpow : 10000^t = (10:ℕ)^(4*t) := by rw [pow_mul]; rfl
  have hw := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr (hpow ▸ hr : r < 10^(4*t))
  have digits (v : ℕ) (hv : 0 < v) : Nat.digits 10 (r+10000^t*v) =
      Nat.digits 10 r ++ List.replicate k 0 ++ Nat.digits 10 v := by
    conv => lhs; rw [hpow,show 4*t = (Nat.digits 10 r).length+k by unfold k; omega]
    exact (Nat.digits_append_zeroes_append_digits (by decide) hv).symm
  have hd := digits 1 (by decide)
  rw [mul_one] at hd
  unfold clean
  rw [hd]
  rw [digits q hq] at h
  simp at h ⊢
  tauto

private def words (m t : ℕ) : Finset ℕ :=
  (range (10000^t)).filter fun r => m^t ∣ r ∧ 0 ∉ Nat.digits 10 (r+10000^t)

private theorem splitWord {m u t r : ℕ} (h : r ∈ words m (t+1)) (hmu : m*u = 10000) :
    1000 ≤ r / 10000^t ∧ r / 10000^t < 10000 ∧ r % 10000^t ∈ words m t := by
  simp only [words,mem_filter,mem_range] at h ⊢
  obtain ⟨hr,hd,hz⟩ := h
  have ht : 0 < (10000:ℕ)^t := by positivity
  have hq : r / 10000^t < 10000 := by
    rw [Nat.div_lt_iff_lt_mul ht, mul_comm, ← pow_succ]
    exact hr
  have hm := Nat.mod_lt r ht
  have hd' : m^t ∣ r % 10000^t := by
    have ha := dvd_trans (Nat.pow_dvd_pow m (show t ≤ t+1 by omega)) hd
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd r (pow_dvd_pow_of_dvd (show m ∣ 10000 from ⟨u,hmu.symm⟩) t)]
    exact Nat.mod_eq_zero_of_dvd ha
  have hh : 0 ∉ Nat.digits 10 (r % 10000^t + 10000^t * (r / 10000^t + 10000)) := by
    rw [mul_add, ← add_assoc, Nat.mod_add_div, ← pow_succ]
    exact hz
  obtain ⟨h1,h2⟩ := separate hm (by positivity) hh
  refine ⟨?_,hq,hm,hd',h1⟩
  by_contra! hlow
  have he : ∀ i : Fin 1000, 0 ∈ Nat.digits 10 (i.val+10000) := by decide +kernel
  exact h2 (he ⟨_,hlow⟩)

private theorem sameWord {m u t r s : ℕ} (hmu : m*u = 10000) (hc : Nat.Coprime m u)
    (hr : m^(t+1) ∣ r) (hs : m^(t+1) ∣ s)
    (he : r % 10000^t = s % 10000^t) (hq : r / 10000^t / m = s / 10000^t / m) :
    r = s := by
  wlog h : r ≤ s generalizing r s
  · exact (this hs hr he.symm hq.symm (by omega)).symm
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hmu)
  have h1 := Nat.mod_add_div r (10000^t)
  have h2 := Nat.mod_add_div s (10000^t)
  have h3 : s-r = 10000^t * (s / 10000^t - r / 10000^t) := by
    rw [Nat.mul_sub]
    omega
  have hd : m^(t+1) ∣ s-r := Nat.dvd_sub hs hr
  rw [h3, pow_succ] at hd
  conv at hd => rhs; lhs; rw [← hmu,mul_pow]
  rw [mul_assoc, mul_dvd_mul_iff_left (by positivity : m^t ≠ 0)] at hd
  have hv := (hc.pow_right _).dvd_of_dvd_mul_left hd
  have hl : r / 10000^t ≤ s / 10000^t := Nat.div_le_div_right h
  have hh : s / 10000^t = r / 10000^t := by
    have hu := (Nat.div_lt_iff_lt_mul hm).mp
      (show s / 10000^t / m < r / 10000^t / m + 1 by omega)
    rw [Nat.add_mul,one_mul] at hu
    have hb := Nat.mul_div_le (r / 10000^t) m
    rw [mul_comm] at hb
    by_contra hn
    have := Nat.le_of_dvd (by omega : 0 < s / 10000^t - r / 10000^t) hv
    omega
  rw [hh] at h2
  omega

private theorem bound {m u : ℕ} (hmu : m*u = 10000) (hc : Nat.Coprime m u) (t : ℕ) :
    (words m t).card ≤ (u-u/10)^t := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_range,pow_zero])
  | succ t ih =>
    let f (r : ℕ) := (r % 10000^t, r / 10000^t / m)
    have hm : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hmu)
    have hb : (words m (t+1)).card ≤ ((words m t) ×ˢ Ico (u/10) u).card := by
      apply card_le_card_of_injOn f
      · intro r hr
        obtain ⟨hl,hu,hw⟩ := splitWord hr hmu
        refine mem_product.mpr ⟨hw,mem_Ico.mpr ⟨?_,?_⟩⟩
        · change u/10 ≤ r / 10000^t / m
          rw [Nat.le_div_iff_mul_le hm]
          have := Nat.mul_le_mul_left m (Nat.mul_div_le u 10)
          nlinarith only [this,hmu,hl]
        · change r / 10000^t / m < u
          rw [Nat.div_lt_iff_lt_mul hm,mul_comm u,hmu]
          exact hu
      · intro r hr s hs he
        simp only [f,Prod.mk.injEq] at he
        exact sameWord hmu hc (mem_filter.mp hr).2.1 (mem_filter.mp hs).2.1 he.1 he.2
    rw [card_product,Nat.card_Ico] at hb
    rw [pow_succ]
    exact hb.trans (Nat.mul_le_mul_right _ ih)


private def cand (p t L : ℕ) :=
  (Ico L (L+radix p^(4*t-10))).filter fun k =>
    0 ∉ Nat.digits 10 (p^k % 10000^t + 10000^t)

private theorem sieveAux (p m t L : ℕ) (hp : p.Prime) (hb : p ≤ 373)
    (hl : 14*t ≤ L) (hm : m*radix p^4 = 10000) (hc : Nat.Coprime m (radix p^4))
    (hf : m ∣ p^4) :
    (cand p t L).card ≤ (radix p^4-radix p^4/10)^t := by
  refine le_trans ?_ (bound hm hc t)
  apply card_le_card_of_injOn (fun k => p^k % 10000^t)
  · intro k hk
    obtain ⟨hi,hlo⟩ := mem_filter.mp hk
    have hu := (mem_Ico.mp hi).1
    have hd : m^t ∣ p^k := by
      refine dvd_trans (pow_dvd_pow_of_dvd hf t) ?_
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,hlo⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd (show m ∣ 10000 from ⟨_,hm.symm⟩) t)]
    exact Nat.mod_eq_zero_of_dvd hd
  · intro i hi j hj he
    have h1 := mem_Ico.mp (mem_filter.mp hi).1
    have h2 := mem_Ico.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with hij | hij | hij
    · have := expGap hp hb hij he
      omega
    · exact hij
    · have := expGap hp hb hij he.symm
      omega

theorem sieve (p t L : ℕ) (hp : p.Prime) (hb : p ≤ 373) (hl : 14*t ≤ L) :
    (cand p t L).card ≤ (radix p^4-radix p^4/10)^t ∧
    ∀ k ∈ Ico L (L+radix p^(4*t-10)), 0 ∉ Nat.digits 10 (p^k) →
      k ∈ cand p t L ∧ 0 ∉ Nat.digits 10 (p^k / 10000^t) := by
  constructor
  · by_cases h : p = 2
    · subst p
      exact sieveAux _ 16 _ _ hp hb hl (by decide) (by decide) (by decide)
    by_cases h' : p = 5
    · subst p
      exact sieveAux _ 625 _ _ hp hb hl (by decide) (by decide) (by decide)
    exact sieveAux _ 1 _ _ hp hb hl (by simp [radix,h,h']) (by simp) (one_dvd _)
  · intro k hk he
    have hu := (mem_Ico.mp hk).1
    have hs : 10000^t ≤ p^k := calc
      _ ≤ ((2:ℕ)^14)^t := Nat.pow_le_pow_left (by decide) _
      _ = 2^(14*t) := (pow_mul _ _ _).symm
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hp.two_le _
    have ho := separate (Nat.mod_lt (p^k) (by positivity : 0 < (10000:ℕ)^t))
      (Nat.div_pos hs (by positivity)) (by rw [Nat.mod_add_div]; exact he)
    exact ⟨mem_filter.mpr ⟨hk,ho.1⟩,ho.2⟩

end A259084Cert2

theorem OMA.solution : OMA.R_oeis_a259084_R1.H2 := A259084Cert2.sieve
