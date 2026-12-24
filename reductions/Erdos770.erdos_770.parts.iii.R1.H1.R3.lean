import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1

-- Reduction Erdos770.erdos_770.parts.iii.R1.H1.R3 of step Erdos770.erdos_770.parts.iii.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R3


/- The least excluded residue argument in note #2379269 uses a ceiling.
Here a difference of squares first forces -1 into the subgroup. Rounding
to the nearest EVEN multiple then halves the required quotient bound. -/

lemma near_square {q B : ℕ} (hlo : 2^17 ≤ q) (hb : 500 ≤ B)
    (hhi : q ≤ 2*B*B) :
    ∃ a b r : ℕ, 0 < a ∧ a ≤ B ∧ 0 < b ∧ b ≤ B ∧ 0 < r ∧ r ≤ B ∧
      4*a*b + r = q := by
  let z := q/4
  let x := z.sqrt + 1
  have hz : 4*z ≤ q ∧ q < 4*z+4 := by unfold z; omega
  have hx : z < x*x := Nat.lt_succ_sqrt z
  have hx' : x*x + 1 ≤ z+2*x := by
    unfold x
    linarith only [Nat.sqrt_le z]
  have xb : 4*x ≤ 3*B := by
    by_contra! bad
    have he : 3*B ≤ 4*z.sqrt+4 := by unfold x at bad; omega
    by_cases hh : z.sqrt ≤ B
    · linarith only [hh, hz.1, hhi, hb, Nat.mul_le_mul he he, Nat.sqrt_le z, Nat.mul_le_mul_right B hb]
    · have he' : B ≤ z.sqrt := by omega
      linarith only [hb, hz.1, hhi, Nat.mul_le_mul_right B hb, Nat.mul_le_mul he' he', Nat.sqrt_le z]
  let w := x*x-z
  have hw : w+z=x*x := Nat.sub_add_cancel hx.le
  let t := w.sqrt+1
  have ht : w < t*t := Nat.lt_succ_sqrt w
  have ht' : t*t+1 ≤ w+2*t := by unfold t; linarith only [Nat.sqrt_le w]
  have tb : 8*t ≤ B := by
    by_contra! bad
    have h : B ≤ 8*w.sqrt + 8 := by unfold t at bad; omega
    have g := Nat.mul_le_mul h h
    have hh : w.sqrt ≤ 2*B := by have := Nat.sqrt_le_self w; omega
    linarith only [g, hh, xb, hw, hx', hb, Nat.sqrt_le w, Nat.mul_le_mul_right B hb]
  have tx : t < x := by
    by_contra! bad
    have h := Nat.mul_le_mul bad bad
    have sl := Nat.sqrt_le_self w
    have lo : 100 ≤ x := by
      by_contra! small
      linarith only [hx, show 32768 ≤ z by omega, Nat.mul_le_mul small.le small.le]
    have h' : t ≤ 2*x := by unfold t; omega
    linarith only [h, hx', hw, ht', h', lo, Nat.mul_le_mul_right x lo]
  have eq : (x-t)*(x+t)+t*t = x*x := by
    have h := Nat.sub_add_cancel tx.le
    linarith only [congrArg (fun y => y*(x+t)) h]
  have lt : 4*(x-t)*(x+t) < q := by linarith only [hz.1, hw, ht, eq]
  refine ⟨x-t, x+t, q-4*(x-t)*(x+t), by omega, by omega, by omega,
    by omega, by omega, ?_, by omega⟩
  have : q ≤ 4*(x-t)*(x+t)+8*t := by linarith only [hz.2, hw, ht', eq]
  omega

lemma nearest_even {q p B : ℕ} (hq : q.Prime) (hb : 500 ≤ B)
    (hhi : q ≤ 2*B*B) (hp : B < p) (hpq : p < q) :
    ∃ m r : ℕ, 0 < m ∧ m < p ∧ 0 < r ∧ r < p ∧
      (2*m*p + r = q ∨ q+r = 2*m*p) := by
  let m := (q+p)/(2*p)
  have low : 2*m*p ≤ q+p := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have high : q+p < 2*m*p + 2*p := by
    have := Nat.lt_mul_div_succ (q+p) (show 0 < 2*p by omega)
    rw [Nat.mul_add, mul_one, mul_right_comm] at this
    exact this
  have np : ¬ p ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd p h with h|h <;> omega
  have ml : 0 < m := Nat.div_pos (by omega : 2*p ≤ q+p) (by omega)
  have mu : m < p := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_right p bad, Nat.mul_le_mul (show B+1 ≤ p from hp) (show B+1 ≤ p from hp), show B+1 ≤ p from hp,
      Nat.mul_le_mul_right p (show B+1 ≤ p from hp), Nat.mul_le_mul_right B hp.le]
  have strict : 2*m*p < q+p := by
    apply lt_of_le_of_ne low
    intro e
    have dv : p ∣ q+p := by rw [← e]; exact dvd_mul_left _ _
    exact np ((Nat.dvd_add_iff_left (dvd_refl p)).mpr dv)
  rcases lt_trichotomy (2*m*p) q with h|h|h
  · exact ⟨m, q-2*m*p, ml, mu, by omega, by omega, Or.inl (by omega)⟩
  · exact (np (by rw [← h]; exact dvd_mul_left _ _)).elim
  · exact ⟨m, 2*m*p-q, ml, mu, by omega, by omega, Or.inr (by omega)⟩

lemma outsider {q B : ℕ} (hq : q.Prime) (hlo : 2^17 ≤ q) (hb : 500 ≤ B)
    (hhi : q ≤ 2*B*B) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ u : (ZMod q)ˣ, u ∉ H ∧ (u : ZMod q).val ≤ B ∧ (u : ZMod q).val.Prime := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let P (x : ZMod q) := ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = x
  have mul {x y : ZMod q} (hx : P x) (hy : P y) : P (x*y) := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', rfl⟩ := hy
    exact ⟨a*b, H.mul_mem ha hb', rfl⟩
  have cancel {x y : ZMod q} (hx : P x) (hxy : P (x*y)) : P y := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', he⟩ := hxy
    refine ⟨a⁻¹*b, H.mul_mem (H.inv_mem ha) hb', ?_⟩
    rw [Units.val_mul, he, ← mul_assoc, Units.inv_mul, one_mul]
  let bad (n : ℕ) := 0 < n ∧ n < q ∧ ¬ P n
  have ex : ∃ n, bad n := by
    by_contra! h
    apply hH
    apply top_unique
    intro u _
    have hv := ZMod.val_pos.mpr u.ne_zero
    have hlt := ZMod.val_lt (u : ZMod q)
    have hu : P ((u : ZMod q).val : ZMod q) :=
      Classical.byContradiction fun hn => h _ ⟨hv, hlt, hn⟩
    rw [ZMod.natCast_zmod_val] at hu
    obtain ⟨v, hv', eq⟩ := hu
    exact Units.ext eq ▸ hv'
  let p := Nat.find ex
  obtain ⟨pos, lt, out⟩ := Nat.find_spec ex
  change p < q at lt
  change ¬ P p at out
  have small (n : ℕ) (hn : 0 < n) (hn' : n < p) : P n := by
    by_contra h
    exact Nat.find_min ex hn' ⟨hn, hn'.trans lt, h⟩
  by_cases le : p ≤ B
  · have val := ZMod.val_natCast_of_lt lt
    have nz : (p : ZMod q) ≠ 0 := ZMod.val_pos.mp (by rw [val]; exact pos)
    have prime : p.Prime := by
      have two : 2 ≤ p := by
        by_contra! h
        have ep : p = 1 := by change 0 < p at pos; omega
        rw [ep, Nat.cast_one] at out
        exact out ⟨1, H.one_mem, rfl⟩
      by_contra h
      obtain ⟨a,b,ha,hb',e⟩ := (Nat.not_prime_iff_exists_mul_eq two).mp h
      have ab : 0 < a*b := by omega
      have pa : 0 < a := by by_contra! u; simp [show a = 0 by omega] at ab
      have pb : 0 < b := by by_contra! u; simp [show b = 0 by omega] at ab
      apply out
      rw [← e, Nat.cast_mul]
      exact mul (small a pa ha) (small b pb hb')
    exact ⟨Units.mk0 _ nz, fun h => out ⟨_, h, rfl⟩, val.le.trans le, show (p : ZMod q).val.Prime by rwa [val]⟩
  obtain ⟨a,b,r,ha,ha',hb₁,hb₂,hr,hr',eq⟩ := near_square hlo hb hhi
  have neg : P (-1) := by
    apply cancel (small r hr (by omega))
    have e : (4:ZMod q)*a*b + r = 0 := by
      have e := congrArg (Nat.cast : ℕ → ZMod q) eq
      simpa using e
    rw [mul_neg_one, ← eq_neg_of_add_eq_zero_left e]
    exact mul (mul (by simpa using small 4 (by omega) (by omega)) (small a ha (by omega)))
      (small b hb₁ (by omega))
  obtain ⟨m,s,hm,hm',hs,hs',he⟩ := nearest_even hq hb hhi (by omega : B < p) lt
  apply False.elim
  apply out
  have two : P 2 := by simpa using small 2 (by omega) (by omega)
  apply cancel (mul two (small m hm hm'))
  rcases he with he|he
  · have e : (2:ZMod q)*m*p + s = 0 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod q) he
    rw [eq_neg_of_add_eq_zero_left e, ← neg_one_mul]
    exact mul neg (small s hs hs')
  · have e : (s : ZMod q) = 2*m*p := by
      simpa using congrArg (Nat.cast : ℕ → ZMod q) he
    rw [← e]
    exact small s hs hs'

lemma log_lower {q L : ℕ} (a b B : ℕ) (hb : 0 < b) (hl : L ≤ q)
    (h : 2^a ≤ L^b) (cert : (B : ℝ) ≤ 21/5 * (a * 0.6931471803 / b)^2) :
    (B : ℝ) ≤ 21/5 * Real.log q ^ 2 := by
  have bound : 2^a ≤ q^b := h.trans (Nat.pow_le_pow_left hl _)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^a)
    (by exact_mod_cast bound : (2:ℝ)^a ≤ (q:ℝ)^b)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hle : (a:ℝ) * 0.6931471803 / b ≤ Real.log q := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
    rw [mul_comm (Real.log q)]
    exact le_trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity)) hlog
  exact cert.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2)
    (by norm_num))

lemma interval {q : ℕ} (hlo : 2^17 ≤ q) (hhi : q ≤ 1451808) :
    ∃ B : ℕ, 500 ≤ B ∧ B ≤ 852 ∧ q ≤ 2*B*B ∧ ((min B 839 : ℕ):ℝ) ≤ 21/5 * Real.log q ^ 2 := by
  by_cases h0 : q ≤ 679778
  · exact ⟨583, by norm_num, by norm_num, by omega, log_lower (L := 131072) 17 1 583
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩
  by_cases h1 : q ≤ 1059968
  · exact ⟨728, by norm_num, by norm_num, by omega, log_lower (L := 524288) 19 1 728
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩
  by_cases h2 : q ≤ 1302498
  · exact ⟨807, by norm_num, by norm_num, by omega, log_lower (L := 1048576) 20 1 807
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩
  by_cases h3 : q ≤ 1381122
  · exact ⟨831, by norm_num, by norm_num, by omega, log_lower (L := 1290949) 203 10 831
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩
  by_cases h4 : q ≤ 1391112
  · exact ⟨834, by norm_num, by norm_num, by omega, log_lower (L := 1321123) 61 3 834
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩
  exact ⟨852, by norm_num, by norm_num, by omega, log_lower (L := 1383605) 102 5 839
      (by norm_num) (by omega) (by norm_num) (by norm_num)⟩

lemma gap {p : ℕ} (hp : p.Prime) (le : p ≤ 852) : p ≤ 839 := by
  by_contra! h
  interval_cases p <;> norm_num at hp

/-- Quadratic nonresidue witness beyond the elementary range. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 1451808 < q →
    ∃ a : (ZMod q)ˣ, a^((q-1)/2) ≠ 1 ∧ ((a : ZMod q).val : ℝ) ≤ 21/5 * Real.log q ^ 2

/-- Odd prime divisor witness beyond the elementary range. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 1451808 < q →
    ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ q-1 →
    ∃ a : (ZMod q)ˣ, a^((q-1)/ℓ) ≠ 1 ∧ ((a : ZMod q).val : ℝ) ≤ 21/5 * Real.log q ^ 2

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R1.H1 := by
  intro quad odd q hq hlo H hH
  by_cases h : q ≤ 1451808
  · obtain ⟨B,hb,ub,hhi,logB⟩ := interval hlo h
    obtain ⟨a,ha,hval,hprime⟩ := outsider hq hlo hb hhi H hH
    have small := le_min hval (gap hprime (hval.trans ub))
    exact ⟨a, ha, (by exact_mod_cast small :
      ((a : ZMod q).val : ℝ) ≤ ((min B 839 : ℕ):ℝ)).trans logB⟩
  let : Fact q.Prime := ⟨hq⟩
  have hi := H.one_lt_index_of_ne_top hH
  obtain ⟨ℓ, prime, div⟩ := Nat.exists_prime_and_dvd (show H.index ≠ 1 by omega)
  obtain ⟨d, hd⟩ := div
  have prod := H.index_mul_card
  rw [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime hq, hd, mul_assoc] at prod
  have witness : ∃ a : (ZMod q)ˣ, a^((q-1)/ℓ) ≠ 1 ∧
      ((a : ZMod q).val : ℝ) ≤ 21/5 * Real.log q ^ 2 := by
    rcases eq_or_lt_of_le prime.two_le with e|e
    · subst ℓ; exact quad q hq (by omega)
    · exact odd q hq (by omega) ℓ prime e ⟨_, prod.symm⟩
  obtain ⟨a,ha,bound⟩ := witness
  refine ⟨a, fun mem => ha ?_, bound⟩
  have pow : a^Nat.card H = 1 := by
    exact congrArg (fun u : H => (u : (ZMod q)ˣ)) (pow_card_eq_one' (x := (⟨a,mem⟩ : H)))
  rw [← prod, Nat.mul_div_cancel_left _ prime.pos, mul_comm, pow_mul, pow, one_pow]

end OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R3
