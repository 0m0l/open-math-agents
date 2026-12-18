import OMAReductions.R_oeis_a038589_R2
import Mathlib

/-! Representations by x^2 + xy + y^2: the count of norm-n points is 6 times the sum over
divisors d of n of the character mod 3, proved by recursion over the prime factors of n
(3 ramified, p = 2 mod 3 inert, p = 1 mod 3 split, using a Dirichlet-approximation
argument for p = a^2 + ab + b^2), and summed to the floor-sum form. -/


namespace OMA.E3cnt

def Q (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

def Sset (n : ℤ) : Set (ℤ × ℤ) := {z | Q z = n}

noncomputable def R (n : ℤ) : ℕ := (Sset n).ncard

def mulz (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

theorem Q_mulz (u v : ℤ × ℤ) : Q (mulz u v) = Q u * Q v := by
  unfold Q mulz; ring

theorem Q_bound (z : ℤ × ℤ) (n : ℤ) (h : Q z ≤ n) : -n - 1 ≤ z.1 ∧ z.1 ≤ n + 1 ∧ -n - 1 ≤ z.2 ∧ z.2 ≤ n + 1 := by
  unfold Q at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg (2 * z.2 + z.1),
    sq_nonneg (z.1 + 1), sq_nonneg (z.1 - 1), sq_nonneg (z.2 + 1), sq_nonneg (z.2 - 1)]

theorem le_finite (n : ℤ) : {z : ℤ × ℤ | Q z ≤ n}.Finite := by
  apply (Set.finite_Icc (-n - 1) (n + 1) |>.prod (Set.finite_Icc (-n - 1) (n + 1))).subset
  intro z hz
  have := Q_bound z n hz
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

theorem S_finite (n : ℤ) : (Sset n).Finite :=
  (le_finite n).subset (fun z hz => le_of_eq hz)

theorem scale_image (p : ℤ) (hp : p ≠ 0) (m : ℤ) :
    {z | z ∈ Sset (p * (p * m)) ∧ p ∣ z.1 ∧ p ∣ z.2} = (fun w : ℤ × ℤ => (p * w.1, p * w.2)) '' Sset m := by
  ext z
  simp only [Sset, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hz, ⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨(u, v), ?_, ?_⟩
    · unfold Q at hz ⊢; rw [hu, hv] at hz; dsimp only
      have : p * p * (u ^ 2 + u * v + v ^ 2 - m) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (mul_self_eq_zero.mp h) hp
      · linarith
    · ext <;> simp [hu, hv]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, dvd_mul_right _ _, dvd_mul_right _ _⟩
    unfold Q at hw ⊢; dsimp only; rw [← hw]; ring

theorem scale_inj (p : ℤ) (hp : p ≠ 0) : Function.Injective (fun w : ℤ × ℤ => (p * w.1, p * w.2)) := by
  intro u v h
  simp only [Prod.mk.injEq] at h
  ext
  · exact mul_left_cancel₀ hp h.1
  · exact mul_left_cancel₀ hp h.2

theorem scale_count (p : ℤ) (hp : p ≠ 0) (m : ℤ) :
    {z | z ∈ Sset (p * (p * m)) ∧ p ∣ z.1 ∧ p ∣ z.2}.ncard = R m := by
  rw [scale_image p hp m, Set.ncard_image_of_injective _ (scale_inj p hp)]; rfl

theorem scale_empty (p : ℤ) (hp : p ≠ 0) (m : ℤ) (hm : ¬ p ∣ m) :
    {z | z ∈ Sset (p * m) ∧ p ∣ z.1 ∧ p ∣ z.2} = ∅ := by
  ext z
  simp only [Sset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hz, ⟨u, hu⟩, ⟨v, hv⟩⟩
  apply hm
  unfold Q at hz; rw [hu, hv] at hz
  refine ⟨u ^ 2 + u * v + v ^ 2, ?_⟩
  apply mul_left_cancel₀ hp; rw [← hz]; ring

/-! ### The prime 3 -/

theorem R_three (m : ℤ) : R (3 * m) = R m := by
  have : Sset (3 * m) = mulz (1, 1) '' Sset m := by
    ext z
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hz
      have h3 : (3 : ℤ) ∣ z.2 - z.1 := by
        unfold Q at hz
        have : (z.1 - z.2) ^ 2 = 3 * (m - z.1 * z.2) := by linear_combination hz
        have h : (3 : ℤ) ∣ (z.1 - z.2) ^ 2 := ⟨_, this⟩
        have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
        have := hp.dvd_of_dvd_pow h
        rw [← neg_sub]; exact (dvd_neg).mpr this
      obtain ⟨d, hd⟩ := h3
      refine ⟨(z.1 + d, d), ?_, ?_⟩
      · unfold Q at hz ⊢; dsimp only
        have : z.2 = z.1 + 3 * d := by linarith
        rw [this] at hz
        nlinarith
      · unfold mulz; ext <;> simp <;> linarith
    · rintro ⟨w, hw, rfl⟩
      rw [Q_mulz, hw]; unfold Q; norm_num
  rw [R, this, Set.ncard_image_of_injective]
  · rfl
  · intro u v h
    unfold mulz at h
    simp only [Prod.mk.injEq] at h
    ext <;> simp at h <;> omega


/-! ### Primes congruent to 2 mod 3 -/

theorem inert_dvd (p : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (z : ℤ × ℤ) (h : (p : ℤ) ∣ Q z) :
    (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hy : (p : ℤ) ∣ z.2
  · refine ⟨?_, hy⟩
    have : (p : ℤ) ∣ z.1 ^ 2 := by
      have e : z.1 ^ 2 = Q z - z.2 * (z.1 + z.2) := by unfold Q; ring
      rw [e]; exact dvd_sub h (dvd_mul_of_dvd_left hy _)
    exact hpZ.dvd_of_dvd_pow this
  · exfalso
    haveI := Fact.mk hp
    set y : ZMod p := (z.2 : ZMod p)
    set x : ZMod p := (z.1 : ZMod p)
    have hy0 : y ≠ 0 := by
      intro h0; apply hy; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hQ : x ^ 2 + x * y + y ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q z) p).mpr h
      unfold Q at this; push_cast at this; exact this
    set c := x / y
    have hc : c ^ 2 + c + 1 = 0 := by
      have : c ^ 2 + c + 1 = (x ^ 2 + x * y + y ^ 2) / y ^ 2 := by
        simp only [c]; field_simp
      rw [this, hQ, zero_div]
    have hc3 : c ^ 3 = 1 := by linear_combination (c - 1) * hc
    have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc3; norm_num at hc3
    have hc1 : c ≠ 1 := by
      intro h1; rw [h1] at hc; norm_num at hc
      have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast hc
      rw [ZMod.natCast_eq_zero_iff] at this
      have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this
      omega
    set u : (ZMod p)ˣ := Units.mk0 c hc0
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hu3 : u ^ 3 = 1 := by ext; simp [u, hc3]
    have hu1 : u ≠ 1 := by intro h; apply hc1; have := congrArg Units.val h; simpa [u] using this
    have ho : orderOf u = 3 := orderOf_eq_prime hu3 hu1
    have hd := orderOf_dvd_card (G := (ZMod p)ˣ) (x := u)
    rw [ho, ZMod.card_units] at hd
    omega

theorem R_inert_sq (p : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (m : ℤ) :
    R ((p : ℤ) * ((p : ℤ) * m)) = R m := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← scale_count (p : ℤ) hp0 m]
  unfold R; congr 1
  ext z; simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine ⟨hz, inert_dvd p hp h2 z ?_⟩
    rw [show Q z = _ from hz]; exact ⟨(p : ℤ) * m, rfl⟩
  · exact fun h => h.1

theorem R_inert_zero (p : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    R ((p : ℤ) * m) = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have := scale_empty (p : ℤ) hp0 m hm
  have e : Sset ((p : ℤ) * m) = {z | z ∈ Sset ((p : ℤ) * m) ∧ (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2} := by
    ext z; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨hz, inert_dvd p hp h2 z ?_⟩
      rw [show Q z = _ from hz]; exact ⟨m, rfl⟩
    · exact fun h => h.1
  unfold R; rw [e, this, Set.ncard_empty]

/-! ### Primes congruent to 1 mod 3 -/

theorem split_image (p a b : ℤ) (hQ : Q (a, b) = p) (hpr : Prime p) (m : ℤ) :
    {z | z ∈ Sset (p * m) ∧ p ∣ a * z.2 - b * z.1} = mulz (a, b) '' Sset m := by
  have hp0 : p ≠ 0 := hpr.ne_zero
  have hb : ¬ p ∣ b := by
    intro hb
    have ha : p ∣ a := by
      apply hpr.dvd_of_dvd_pow (n := 2)
      have e : a ^ 2 = p - b * (a + b) := by rw [← hQ]; unfold Q; ring
      rw [e]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hb _)
    obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
    have : p * (p * (a' ^ 2 + a' * b' + b' ^ 2)) = p * 1 := by
      unfold Q at hQ; linear_combination hQ
    have := mul_left_cancel₀ hp0 this
    exact hpr.not_unit (isUnit_of_dvd_one ⟨_, this.symm⟩)
  ext z
  simp only [Sset, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hz, ⟨t, ht⟩⟩
    set u := (a + b) * z.1 + b * z.2
    have hbu : p ∣ b * u := ⟨-(a + b) * t + z.2, by
      have : b * u = -(a + b) * (a * z.2 - b * z.1) + z.2 * Q (a, b) := by simp only [u]; unfold Q; ring
      rw [this, ht, hQ]; ring⟩
    obtain ⟨w1, hw1⟩ := (hpr.dvd_or_dvd hbu).resolve_left hb
    refine ⟨(w1, t), ?_, ?_⟩
    · have h1 : Q (mulz (a, b) (w1, t)) = p * Q (w1, t) := by rw [Q_mulz, hQ]
      have h2 : mulz (a, b) (w1, t) = z := by
        unfold mulz; ext
        · apply mul_left_cancel₀ hp0; dsimp only
          have : p * z.1 = a * u - b * (a * z.2 - b * z.1) := by
            simp only [u]; rw [← hQ]; unfold Q; ring
          rw [this, hw1, ht]; ring
        · apply mul_left_cancel₀ hp0; dsimp only
          have : p * z.2 = (a + b) * (a * z.2 - b * z.1) + b * u := by
            simp only [u]; rw [← hQ]; unfold Q; ring
          rw [this, hw1, ht]; ring
      rw [h2] at h1
      exact mul_left_cancel₀ hp0 (hz ▸ h1).symm
    · unfold mulz; ext
      · dsimp only
        apply mul_left_cancel₀ hp0
        have : p * z.1 = a * u - b * (a * z.2 - b * z.1) := by
          simp only [u]; rw [← hQ]; unfold Q; ring
        rw [this, hw1, ht]; ring
      · dsimp only
        apply mul_left_cancel₀ hp0
        have : p * z.2 = (a + b) * (a * z.2 - b * z.1) + b * u := by
          simp only [u]; rw [← hQ]; unfold Q; ring
        rw [this, hw1, ht]; ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨by rw [Q_mulz, hQ, hw], ⟨w.2, ?_⟩⟩
    unfold mulz; dsimp only; rw [← hQ]; unfold Q; ring

theorem mulz_inj (a b : ℤ) (h : Q (a, b) ≠ 0) : Function.Injective (mulz (a, b)) := by
  intro u v huv
  have key : ∀ w, mulz (a + b, -b) (mulz (a, b) w) = (Q (a, b) * w.1, Q (a, b) * w.2) := by
    intro w; unfold mulz Q; ext <;> dsimp only <;> ring
  have := key u; rw [huv, key v] at this
  simp only [Prod.mk.injEq] at this
  ext
  · exact (mul_left_cancel₀ h this.1).symm
  · exact (mul_left_cancel₀ h this.2).symm

theorem R_split (p a b : ℤ) (hQ : Q (a, b) = p) (hpr : Prime p) (h3 : ¬ p ∣ 3) (m : ℤ) :
    R (p * m) + {z | z ∈ Sset (p * m) ∧ p ∣ z.1 ∧ p ∣ z.2}.ncard = 2 * R m := by
  have hp0 : p ≠ 0 := hpr.ne_zero
  have hQ' : Q (a + b, -b) = p := by rw [← hQ]; unfold Q; ring
  have hb : ¬ p ∣ b := by
    intro hb
    have ha : p ∣ a := by
      apply hpr.dvd_of_dvd_pow (n := 2)
      have e : a ^ 2 = p - b * (a + b) := by rw [← hQ]; unfold Q; ring
      rw [e]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hb _)
    obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
    have : p * (p * (a' ^ 2 + a' * b' + b' ^ 2)) = p * 1 := by
      unfold Q at hQ; linear_combination hQ
    have := mul_left_cancel₀ hp0 this
    exact hpr.not_unit (isUnit_of_dvd_one ⟨_, this.symm⟩)
  have h2ab : ¬ p ∣ 2 * a + b := by
    intro h
    have : p ∣ 3 * b ^ 2 := by
      have e : 3 * b ^ 2 = 4 * p - (2 * a + b) ^ 2 := by rw [← hQ]; unfold Q; ring
      rw [e]; exact dvd_sub (dvd_mul_left _ _) (dvd_pow h (by norm_num))
    rcases hpr.dvd_or_dvd this with h' | h'
    · exact h3 h'
    · exact hb (hpr.dvd_of_dvd_pow h')
  set A := {z | z ∈ Sset (p * m) ∧ p ∣ a * z.2 - b * z.1}
  set B := {z | z ∈ Sset (p * m) ∧ p ∣ (a + b) * z.2 - (-b) * z.1}
  have hA : A.ncard = R m := by
    simp only [A]; rw [split_image p a b hQ hpr m, Set.ncard_image_of_injective _ (mulz_inj a b (hQ ▸ hp0))]; rfl
  have hB : B.ncard = R m := by
    simp only [B]; rw [split_image p (a + b) (-b) hQ' hpr m,
      Set.ncard_image_of_injective _ (mulz_inj _ _ (hQ' ▸ hp0))]; rfl
  have hU : A ∪ B = Sset (p * m) := by
    ext z; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      have e : (a * z.2 - b * z.1) * ((a + b) * z.2 - (-b) * z.1) = p * (z.2 ^ 2 - b ^ 2 * m) := by
        have hz' : Q z = p * m := hz
        rw [← hQ]; rw [← hQ] at hz'; unfold Q at hz' ⊢; linear_combination (-b ^ 2) * hz'
      rcases hpr.dvd_or_dvd ⟨_, e⟩ with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have hI : A ∩ B = {z | z ∈ Sset (p * m) ∧ p ∣ z.1 ∧ p ∣ z.2} := by
    ext z; simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
      have hy : p ∣ z.2 := by
        have : p ∣ (2 * a + b) * z.2 := by
          have e : (2 * a + b) * z.2 = (a * z.2 - b * z.1) + ((a + b) * z.2 - (-b) * z.1) := by ring
          rw [e]; exact dvd_add h1 h2
        exact (hpr.dvd_or_dvd this).resolve_left h2ab
      have hx : p ∣ z.1 := by
        have : p ∣ b * z.1 := by
          have e : b * z.1 = a * z.2 - (a * z.2 - b * z.1) := by ring
          rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hy _) h1
        exact (hpr.dvd_or_dvd this).resolve_left hb
      exact ⟨hz, hx, hy⟩
    · rintro ⟨hz, hx, hy⟩
      refine ⟨⟨hz, ?_⟩, ⟨hz, ?_⟩⟩
      · exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
      · exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  have hfA : A.Finite := (S_finite (p * m)).subset (fun z hz => hz.1)
  have hfB : B.Finite := (S_finite (p * m)).subset (fun z hz => hz.1)
  have := Set.ncard_union_add_ncard_inter A B hfA hfB
  rw [hU, hI, hA, hB] at this
  unfold R at this ⊢; omega

theorem cube_root (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1) : ∃ c : ℕ, p ∣ c ^ 2 + c + 1 := by
  haveI := Fact.mk hp
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; omega
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg; norm_num at hg
  set x : ZMod p := (g : ZMod p)
  have hx3 : x ^ 3 = 1 := by simp only [x]; rw [← Units.val_pow_eq_pow_val, hg3]; rfl
  have hx1 : x - 1 ≠ 0 := by
    intro h; apply hg1; ext; simp only [x] at h; simpa [sub_eq_zero] using h
  have hx : x ^ 2 + x + 1 = 0 := by
    have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx3
    exact (mul_eq_zero.mp this).resolve_left hx1
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hx

theorem Q_pos_of (x y : ℤ) (hy : y ≠ 0) : 0 < Q (x, y) := by
  unfold Q; dsimp only
  have : 0 < y ^ 2 := by positivity
  nlinarith [sq_nonneg (2 * x + y)]

theorem rep_prime (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1) : ∃ a b : ℤ, Q (a, b) = p := by
  obtain ⟨c, hc⟩ := cube_root p hp h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set N := Nat.sqrt p with hN
  have hNpos : 0 < N := Nat.sqrt_pos.mpr hp.pos
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((c : ℝ) / p) hNpos
  set x : ℤ := k * c - j * p
  -- |x| * (N + 1) ≤ p
  have hx : |(x : ℝ)| * (N + 1) ≤ p := by
    have e : (x : ℝ) = p * (k * ((c : ℝ) / p) - j) := by
      simp only [x]; push_cast; field_simp
    rw [e, abs_mul, abs_of_pos hp0]
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    calc (p : ℝ) * |k * ((c : ℝ) / p) - j| * (N + 1) ≤ p * (1 / (N + 1)) * (N + 1) := by gcongr
      _ = p := by field_simp
  have hxZ : |x| * ((N : ℤ) + 1) ≤ p := by
    have : ((|x| * ((N : ℤ) + 1) : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by push_cast; exact hx
    exact_mod_cast this
  have hsq1 : (p : ℤ) < ((N : ℤ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' p; rw [← hN] at this; exact_mod_cast this
  have hsq2 : ((N : ℤ)) ^ 2 ≤ p := by
    have := Nat.sqrt_le' p; rw [← hN] at this; exact_mod_cast this
  have hx2 : x ^ 2 < p := by
    have h0 : 0 ≤ |x| := abs_nonneg x
    have hN0 : (0 : ℤ) ≤ N := by positivity
    have : (|x| * ((N : ℤ) + 1)) ^ 2 ≤ (p : ℤ) ^ 2 := by
      have := mul_nonneg h0 (by positivity : (0:ℤ) ≤ N + 1)
      nlinarith
    have hxa : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hpp : (0 : ℤ) < p := by exact_mod_cast hp.pos
    nlinarith
  have hk2 : k ^ 2 ≤ p := by
    have : k ^ 2 ≤ (N : ℤ) ^ 2 := by nlinarith
    linarith
  have hQ : 0 < Q (x, k) := Q_pos_of x k hk0.ne'
  have hQlt : Q (x, k) < 3 * p := by
    unfold Q; dsimp only
    have : |x * k| < p := by
      rw [abs_mul]
      have h1 : |x| ^ 2 < p := by rw [sq_abs]; exact hx2
      have h2 : |k| ^ 2 ≤ p := by rw [sq_abs]; exact hk2
      nlinarith [abs_nonneg x, abs_nonneg k]
    have := le_abs_self (x * k)
    linarith
  have hdvd : (p : ℤ) ∣ Q (x, k) := by
    have : Q (x, k) = (k * c - j * p) ^ 2 + (k * c - j * p) * k + k ^ 2 := rfl
    have e : Q (x, k) = k ^ 2 * ((c ^ 2 + c + 1 : ℕ) : ℤ) + p * (j ^ 2 * p - 2 * j * k * c - j * k) := by
      rw [this]; push_cast; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hc) _) (dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := hdvd
  have hp2 : (2 : ℤ) < p := by
    have := hp.two_le; have : p ≠ 2 := by omega
    omega
  have ht1 : 0 < t := by
    by_contra h; push Not at h
    have : (p : ℤ) * t ≤ 0 := by nlinarith
    omega
  have ht3 : t < 3 := by
    by_contra h; push Not at h
    have : (p : ℤ) * 3 ≤ p * t := by nlinarith
    omega
  by_cases hteq : t = 1
  · exact ⟨x, k, by rw [ht, hteq, mul_one]⟩
  · exfalso
    have ht2 : t = 2 := by omega
    -- Q is even, so x and k are even, so 4 ∣ 2p
    have hev : Q (x, k) = 2 * p := by rw [ht, ht2]; ring
    unfold Q at hev; dsimp only at hev
    rcases Int.even_or_odd' x with ⟨x', hx' | hx'⟩ <;>
      rcases Int.even_or_odd' k with ⟨k', hk' | hk'⟩ <;> rw [hx', hk'] at hev
    · have : (p : ℤ) = 2 * (x' ^ 2 + x' * k' + k' ^ 2) := by linarith
      have : (2 : ℤ) ∣ p := ⟨_, this⟩
      have : 2 ∣ p := by exact_mod_cast this
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this
      omega
    · have : (2 * x') ^ 2 + 2 * x' * (2 * k' + 1) + (2 * k' + 1) ^ 2 =
          2 * (2 * x' ^ 2 + 2 * x' * k' + x' + 2 * k' ^ 2 + 2 * k') + 1 := by ring
      omega
    · have : (2 * x' + 1) ^ 2 + (2 * x' + 1) * (2 * k') + (2 * k') ^ 2 =
          2 * (2 * x' ^ 2 + 2 * x' + 2 * x' * k' + k' + 2 * k' ^ 2) + 1 := by ring
      omega
    · have : (2 * x' + 1) ^ 2 + (2 * x' + 1) * (2 * k' + 1) + (2 * k' + 1) ^ 2 =
          2 * (2 * x' ^ 2 + 2 * x' + 2 * x' * k' + x' + k' + 2 * k' ^ 2 + 2 * k' + 1) + 1 := by ring
      omega


/-! ### Base case -/

theorem R_one : R 1 = 6 := by
  have : Sset 1 = ↑({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Sset, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hb := Q_bound (x, y) 1 (le_of_eq h)
      dsimp only at hb
      unfold Q at h; dsimp only at h
      obtain ⟨h1, h2, h3, h4⟩ := hb
      interval_cases x <;> interval_cases y <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [Q]
  rw [R, this, Set.ncard_coe_finset]; rfl

/-! ### The divisor sum side -/

def chi : ArithmeticFunction ℤ :=
  ⟨fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0, by simp⟩

theorem chi_apply (d : ℕ) : chi d = if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0 := rfl

theorem chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp only [chi_apply]
  rw [Nat.mul_mod]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h <;> rcases hn with h' | h' | h' <;> simp [h, h']

theorem chi_mult : chi.IsMultiplicative := ⟨by simp [chi_apply], fun _ => chi_mul _ _⟩

def sig : ArithmeticFunction ℤ := chi * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

theorem sig_mult : sig.IsMultiplicative :=
  chi_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast

theorem sig_apply (n : ℕ) : sig n = ∑ d ∈ n.divisors, chi d := ArithmeticFunction.coe_mul_zeta_apply

theorem chi_pow (p i : ℕ) : chi (p ^ i) = chi p ^ i := by
  induction i with
  | zero => simp [chi_apply]
  | succ i ih => rw [pow_succ, chi_mul, ih, pow_succ]

theorem sig_pp (p k : ℕ) (hp : p.Prime) : sig (p ^ k) = ∑ i ∈ Finset.range (k + 1), chi p ^ i := by
  rw [sig_apply, Nat.sum_divisors_prime_pow hp]
  simp only [chi_pow]

theorem sig_shift (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : m ≠ 0) :
    ∃ e n' : ℕ, ∀ j : ℕ, sig (p ^ j * m) = sig (p ^ (j + e)) * sig n' := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  refine ⟨e, n', fun j => ?_⟩
  rw [← mul_assoc, ← pow_add]
  apply sig_mult.map_mul_of_coprime
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn')

theorem sig_three (m : ℕ) (hm : m ≠ 0) : sig (3 * m) = sig m := by
  obtain ⟨e, n', h⟩ := sig_shift 3 Nat.prime_three m hm
  have h1 := h 1; have h0 := h 0
  simp only [pow_one, pow_zero, one_mul, zero_add] at h1 h0
  rw [h1, h0, sig_pp _ _ Nat.prime_three, sig_pp _ _ Nat.prime_three]
  have : chi 3 = 0 := by simp [chi_apply]
  simp [this, Finset.sum_range_succ']

theorem sig_inert (p : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (m : ℕ) (hm : m ≠ 0) :
    sig (p * (p * m)) = sig m ∧ (¬ p ∣ m → sig (p * m) = 0) := by
  have hc : chi p = -1 := by simp [chi_apply, h2]
  obtain ⟨e, n', h⟩ := sig_shift p hp m hm
  have h2' := h 2; have h1 := h 1; have h0 := h 0
  simp only [pow_one, pow_zero, one_mul, zero_add] at h2' h1 h0
  rw [pow_two, mul_assoc] at h2'
  refine ⟨?_, fun hpm => ?_⟩
  · rw [h2', h0, sig_pp _ _ hp, sig_pp _ _ hp, hc, show 2 + e + 1 = (e + 1) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring_nf
  · have := sig_mult.map_mul_of_coprime (m := p) (n := m)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    rw [this]
    have hp1 := sig_pp p 1 hp
    rw [pow_one] at hp1
    rw [hp1, hc]; simp [Finset.sum_range_succ]

theorem sig_split (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1) (m : ℕ) (hm : m ≠ 0) :
    sig (p * (p * m)) + sig m = 2 * sig (p * m) ∧ (¬ p ∣ m → sig (p * m) = 2 * sig m) := by
  have hc : chi p = 1 := by simp [chi_apply, h1]
  refine ⟨?_, fun hpm => ?_⟩
  · obtain ⟨e, n', h⟩ := sig_shift p hp m hm
    have h2' := h 2; have h1 := h 1; have h0 := h 0
    simp only [pow_one, pow_zero, one_mul, zero_add] at h2' h1 h0
    rw [pow_two, mul_assoc] at h2'
    rw [h2', h1, h0, sig_pp _ _ hp, sig_pp _ _ hp, sig_pp _ _ hp, hc,
      show 2 + e + 1 = (e + 1) + 1 + 1 by ring, show 1 + e + 1 = (e + 1) + 1 by ring]
    simp only [one_pow, Finset.sum_range_succ]
    ring
  · have := sig_mult.map_mul_of_coprime (m := p) (n := m)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    rw [this]
    have hp1 := sig_pp p 1 hp
    rw [pow_one] at hp1
    rw [hp1, hc]; simp [Finset.sum_range_succ]


/-! ### Representation count -/

theorem core (n : ℕ) (hn : 0 < n) : (R n : ℤ) = 6 * sig n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases h1 : n = 1
  · subst h1; rw [Nat.cast_one, R_one, sig_mult.map_one]; norm_num
  have hp := Nat.minFac_prime h1
  set p := n.minFac
  obtain ⟨m, hm⟩ : p ∣ n := Nat.minFac_dvd n
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hp2 := hp.two_le
  have hmn : m < n := by rw [hm]; nlinarith [Nat.pos_of_ne_zero hm0]
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [hm]
  rcases hp3 with h3 | h3 | h3
  · have : p = 3 := by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega
    rw [this, sig_three m hm0]
    push_cast
    rw [R_three, ih m hmn (Nat.pos_of_ne_zero hm0)]
  · obtain ⟨a, b, hab⟩ := rep_prime p hp h3
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h3Z : ¬ (p : ℤ) ∣ 3 := by
      intro h
      have : p ∣ 3 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
      omega
    have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm0
      have hs1 := (sig_split p hp h3 m' hm'0).1
      have hsplit := R_split p a b hab hpZ h3Z (p * m')
      have hcount := scale_count (p : ℤ) hp0 m'
      rw [hcount] at hsplit
      have hm'n : m' < n := by nlinarith [Nat.pos_of_ne_zero hm'0]
      have e1 := ih (p * m') hmn (by positivity)
      have e2 := ih m' hm'n (Nat.pos_of_ne_zero hm'0)
      push_cast at e1 hsplit ⊢
      have hs : ((R ((p : ℤ) * ((p : ℤ) * m')) : ℕ) : ℤ) + R m' = 2 * R ((p : ℤ) * m') := by
        exact_mod_cast hsplit
      linarith
    · have hpmZ : ¬ (p : ℤ) ∣ m := fun h => hpm (by exact_mod_cast h)
      have hs2 := (sig_split p hp h3 m hm0).2 hpm
      have hsplit := R_split p a b hab hpZ h3Z m
      rw [scale_empty (p : ℤ) hp0 m hpmZ, Set.ncard_empty] at hsplit
      rw [hs2]
      push_cast
      have e2 := ih m hmn (Nat.pos_of_ne_zero hm0)
      have hs : ((R ((p : ℤ) * m) : ℕ) : ℤ) = 2 * R m := by exact_mod_cast hsplit
      linarith
  · by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm0
      have hm'n : m' < n := by nlinarith [Nat.pos_of_ne_zero hm'0]
      rw [(sig_inert p hp h3 m' hm'0).1]
      push_cast
      rw [R_inert_sq p hp h3]
      exact ih m' hm'n (Nat.pos_of_ne_zero hm'0)
    · have hpmZ : ¬ (p : ℤ) ∣ m := fun h => hpm (by exact_mod_cast h)
      rw [(sig_inert p hp h3 m hm0).2 hpm]
      push_cast
      rw [R_inert_zero p hp h3 m hpmZ]
      simp

/-! ### Summation -/

theorem a_zero : {z : ℤ × ℤ | Q z ≤ 0}.ncard = 1 := by
  have : {z : ℤ × ℤ | Q z ≤ 0} = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    unfold Q; dsimp only
    constructor
    · intro h
      have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
      subst hy
      constructor
      · nlinarith
      · rfl
    · rintro ⟨rfl, rfl⟩; norm_num
  rw [this, Set.ncard_singleton]

theorem a_succ (n : ℕ) : {z : ℤ × ℤ | Q z ≤ ((n + 1 : ℕ) : ℤ)}.ncard =
    {z : ℤ × ℤ | Q z ≤ (n : ℤ)}.ncard + R ((n + 1 : ℕ) : ℤ) := by
  have e : {z : ℤ × ℤ | Q z ≤ ((n + 1 : ℕ) : ℤ)} = {z | Q z ≤ (n : ℤ)} ∪ Sset ((n + 1 : ℕ) : ℤ) := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Sset]; push_cast; omega
  rw [e, R, Set.ncard_union_eq _ (le_finite _) (S_finite _)]
  rw [Set.disjoint_left]
  intro z h1 h2
  simp only [Set.mem_ofPred_eq, Sset] at h1 h2
  push_cast at h2
  omega

theorem sum_three (f : ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Finset.range (3 * N), f d = ∑ k ∈ Finset.range N, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem sig_count (N : ℕ) (hN : 0 < N) :
    sig N = ∑ k ∈ Finset.range N,
      ((if 3 * k + 1 ∣ N then (1 : ℤ) else 0) - (if 3 * k + 2 ∣ N then 1 else 0)) := by
  rw [sig_apply]
  have hdiv : N.divisors = (Finset.range (3 * N)).filter (fun d => d ∣ N ∧ 0 < d) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have := Nat.le_of_dvd hN h1
      exact ⟨by omega, h1, Nat.pos_of_dvd_of_pos h1 hN⟩
    · rintro ⟨_, h1, _⟩; exact ⟨h1, by omega⟩
  rw [hdiv, Finset.sum_filter, sum_three]
  apply Finset.sum_congr rfl
  intro k _
  have c0 : chi (3 * k) = 0 := by simp [chi_apply]
  have c1 : chi (3 * k + 1) = 1 := by simp [chi_apply]
  have c2 : chi (3 * k + 2) = -1 := by simp [chi_apply]
  rw [c0, c1, c2]
  by_cases h1 : 3 * k + 1 ∣ N <;> by_cases h2 : 3 * k + 2 ∣ N <;> simp [h1, h2]

noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1),
  (((n / (3 * k + 1) : ℕ) : ℝ) - ((n / (3 * k + 2) : ℕ) : ℝ))

theorem div_succ_real (n d : ℕ) :
    (((n + 1) / d : ℕ) : ℝ) = ((n / d : ℕ) : ℝ) + (if d ∣ n + 1 then 1 else 0) := by
  by_cases h : d ∣ n + 1
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    rw [Nat.succ_div_of_dvd h, if_pos h]; push_cast; ring
  · rw [Nat.succ_div_of_not_dvd h, if_neg h]; simp

theorem T_succ (n : ℕ) : T (n + 1) = T n + (sig (n + 1) : ℝ) := by
  unfold T
  rw [Finset.sum_range_succ (n := n + 1)]
  have last : (((n + 1) / (3 * (n + 1) + 1) : ℕ) : ℝ) - (((n + 1) / (3 * (n + 1) + 2) : ℕ) : ℝ) = 0 := by
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; simp
  rw [last, add_zero, sig_count (n + 1) (by omega)]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_succ_real, div_succ_real]
  split_ifs <;> ring

theorem main_count (n : ℕ) :
    ({z : ℤ × ℤ | Q z ≤ (n : ℤ)}.ncard : ℝ) = 1 + 6 * T n := by
  induction n with
  | zero =>
    have := a_zero
    simp only [Nat.cast_zero] at this ⊢
    rw [this]; simp [T]
  | succ n ih =>
    rw [a_succ, T_succ]
    have hc := core (n + 1) (by omega)
    push_cast
    rw [ih]
    have := congrArg (Int.cast : ℤ → ℝ) hc
    push_cast at this
    rw [this]; ring

end OMA.E3cnt

theorem OMA.solution : OMA.R_oeis_a038589_R2.H1 := by
  intro n
  have h := OMA.E3cnt.main_count n
  unfold OMA.E3cnt.T at h
  exact h
