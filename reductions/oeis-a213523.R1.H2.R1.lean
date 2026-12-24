import OMAReductions.R_oeis_a213523_R1

-- Reduction oeis-a213523.R1.H2.R1 of step oeis-a213523.R1.H2
-- Credit: @kumagi

/-!
Write the three indices as b+u, b, b-v and let s denote their sum.
Then 6n+9s = 5s²+10q for q = u²+uv+v². The congruence modulo 3
selects a simultaneous sign of u,v so that b is integral. The strict
cone condition puts all three indices above zero, even after the shift
by -3 in the square coordinates. This suffices for square lifting.
-/

namespace OMA.R_oeis_a213523_R1_H2_R1

-- Split prime argument from PR #3897, adapted there from PR #1308.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/251c61887e430b815be234ef645ddfc17b3095c9/reductions/OeisA218585.conjecture_3.R1.lean#L10-L26 (via LTS Wiki)
lemma cubicRoot (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ r : ZMod p, r ^ 2 + r + 1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 hd
  have hc : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one]
    rfl
  have hne : (u : ZMod p) ≠ 1 := by
    intro h
    have h' : u = 1 := Units.ext h
    simp [h'] at hu
  refine ⟨u, (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)⟩
  linear_combination hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/251c61887e430b815be234ef645ddfc17b3095c9/reductions/OeisA218585.conjecture_3.R1.lean#L27-L62 (via LTS Wiki)
/-- Pigeonholing a square modulo p gives a nonzero vector with small coordinates. -/
lemma smallVector (p : ℕ) (hp : p.Prime) (r : ZMod p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ p.sqrt ∧ |b| ≤ p.sqrt ∧
      (a : ZMod p) = r * (b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let B := Fin (p.sqrt + 1)
  let f (v : B × B) : ZMod p := (v.1.val : ZMod p) - r * v.2.val
  obtain ⟨v, w, hvw, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [B, ZMod.card] using Nat.lt_succ_sqrt p)
  let a : ℤ := (v.1.val : ℤ) - w.1.val
  let b : ℤ := (v.2.val : ℤ) - w.2.val
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hvw
    apply Prod.ext <;> apply Fin.ext
    · dsimp [a] at hz
      omega
    · dsimp [b] at hz
      omega
  · have hv := v.1.isLt
    have hw := w.1.isLt
    dsimp [B] at hv hw
    rw [abs_le]
    dsimp [a]
    omega
  · have hv := v.2.isLt
    have hw := w.2.isLt
    dsimp [B] at hv hw
    rw [abs_le]
    dsimp [b]
    omega
  · dsimp [a, b]
    push_cast
    dsimp [f] at heq
    linear_combination heq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/251c61887e430b815be234ef645ddfc17b3095c9/reductions/OeisA218585.conjecture_3.R1.lean#L63-L107 (via LTS Wiki)
/-- The small norm is a positive multiple of p strictly below 3p.
The residue 2 modulo 3 is impossible for the norm form. -/
lemma integralRepresentation (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p := by
  obtain ⟨r, hr⟩ := cubicRoot p hp hmod
  obtain ⟨a, b, hab, ha, hb, heq⟩ := smallVector p hp r
  let q := a ^ 2 + a * b + b ^ 2
  have hd : (p : ℤ) ∣ q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [q]
    push_cast
    rw [heq]
    linear_combination (b : ZMod p) ^ 2 * hr
  have hpos : 0 < q := by
    dsimp [q]
    rcases hab with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg b, sq_nonneg (a + b)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg (a + b)]
  have hs : p.sqrt * p.sqrt < p :=
    lt_of_le_of_ne (Nat.sqrt_le _) (fun h => hp.prime.not_isSquare ⟨_, h.symm⟩)
  have hbound : q < 3 * p := by
    have hs' : (p.sqrt : ℤ) * p.sqrt < p := by exact_mod_cast hs
    have ha' := mul_self_le_mul_self (abs_nonneg a) ha
    have hb' := mul_self_le_mul_self (abs_nonneg b) hb
    rw [abs_mul_abs_self] at ha' hb'
    dsimp [q]
    nlinarith [sq_nonneg (a - b)]
  obtain ⟨k, hk⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hkpos : 0 < k := pos_of_mul_pos_right (hk ▸ hpos) hp'.le
  have hksmall : k < 3 := by
    rw [hk, mul_comm (3 : ℤ)] at hbound
    exact (mul_lt_mul_iff_right₀ hp').mp hbound
  have hk1 : k = 1 := by
    by_contra h
    have hk2 : k = 2 := by omega
    have hq : a ^ 2 + a * b + b ^ 2 = (p : ℤ) * 2 := by simpa [q, hk2] using hk
    have h3 : (p : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod, hmod]
      rfl
    have hbad := congrArg (fun z : ℤ => (z : ZMod 3)) hq
    push_cast at hbad
    rw [h3, one_mul] at hbad
    exact (show ∀ x y : ZMod 3, x ^ 2 + x * y + y ^ 2 ≠ 2 by decide) _ _ hbad
  exact ⟨a, b, by simpa [q, hk1] using hk⟩

lemma norm_mul (m n : ℕ) (hm : ∃ a b : ℤ, a^2 + a*b + b^2 = m)
    (hn : ∃ a b : ℤ, a^2 + a*b + b^2 = n) :
    ∃ a b : ℤ, a^2 + a*b + b^2 = (↑(m*n : ℕ) : ℤ) := by
  obtain ⟨a,b,h⟩ := hm
  obtain ⟨c,d,k⟩ := hn
  refine ⟨a*c-b*d, a*d+b*c+b*d, ?_⟩
  rw [Nat.cast_mul, ← h, ← k]
  ring

lemma norm_pow (m : ℕ) (hm : ∃ a b : ℤ, a^2 + a*b + b^2 = m) (k : ℕ) :
    ∃ a b : ℤ, a^2 + a*b + b^2 = (↑(m^k : ℕ) : ℤ) := by
  induction k with
  | zero => exact ⟨1,0,by simp⟩
  | succ k ih => rw [pow_succ]; exact norm_mul _ _ ih hm

/-- Sufficient direction of the Eisenstein norm test, including zero. -/
lemma norm_test (q : ℕ)
    (h : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (q.factorization p)) :
    ∃ u v : ℤ, u^2 + u*v + v^2 = q := by
  by_cases hz : q = 0
  · exact ⟨0,0,by simp [hz]⟩
  rw [Nat.prod_primeFactors_pow_factorization hz]
  refine Finset.prod_induction _ (fun n : ℕ => ∃ u v : ℤ, u^2 + u*v + v^2 = n)
    norm_mul ⟨1,0,by simp⟩ ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_cases hi : p % 3 = 2
  · obtain ⟨k, hk⟩ := h p hprime hi
    refine ⟨(p : ℤ)^k, 0, ?_⟩
    rw [hk, pow_add]
    push_cast
    ring
  apply norm_pow
  by_cases hs : p % 3 = 1
  · exact integralRepresentation p hprime hs
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have he : p = 3 := by rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
  exact ⟨1,1,by norm_num [he]⟩

/-- A centered coordinate cannot reach the negative boundary. -/
lemma positive_coord (s q t : ℤ) (hs : 0 ≤ 10*s-9)
    (hq : 400*q < (10*s-9)^2) (ht : t^2 ≤ 4*q) :
    0 < 10*s-9 + 10*t := by
  by_contra! h
  nlinarith only [hq, ht, mul_self_le_mul_self hs (show 10*s-9 ≤ -(10*t) by omega)]

lemma oriented_slice (n s q u v : ℤ) (hs : 0 ≤ 10*s-9)
    (he : 6*n + 9*s = 5*s^2 + 10*q) (hq : 400*q < (10*s-9)^2)
    (hn : u^2 + u*v + v^2 = q) (hd : 3 ∣ s-u+v) :
    ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*n+27 = x^2+y^2+z^2 := by
  obtain ⟨b,hb⟩ := hd
  have hx := positive_coord s q (2*u+v) hs hq (by nlinarith only [hn, sq_nonneg v])
  have hy := positive_coord s q (-u+v) hs hq (by nlinarith only [hn, sq_nonneg (u+v)])
  have hz := positive_coord s q (-u-2*v) hs hq (by nlinarith only [hn, sq_nonneg u])
  refine ⟨10*(b+u)-3, 10*b-3, 10*(b-v)-3, ⟨by omega, b+u, by ring⟩,
    ⟨by omega, b, by ring⟩, ⟨by omega, b-v, by ring⟩, ?_⟩
  rw [show s = 3*b+u-v by omega, ← hn] at he
  linarith only [he]

lemma slice (n s q : ℕ) (he : 6*n + 9*s = 5*s^2 + 10*q)
    (hq : 400*q < (10*s-9)^2)
    (hp : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (q.factorization p)) :
    ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*(n:ℤ)+27 = x^2+y^2+z^2 := by
  obtain ⟨u,v,hu⟩ := norm_test q hp
  have hs : 9 ≤ 10*s := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hq
    simp at hq
  have he' : 6*(n:ℤ) + 9*s = 5*(s:ℤ)^2 + 10*q := by exact_mod_cast he
  have hq' : 400*(q:ℤ) < (10*(s:ℤ)-9)^2 := by
    zify [hs] at hq
    exact hq
  have hd : (3 : ℤ) ∣ ((s:ℤ)-u+v)*(s+u-v) := by
    refine ⟨2*(s:ℤ)^2 + 3*q - 2*n - 3*s + u*v, ?_⟩
    linear_combination he' - hu
  rcases Int.prime_three.dvd_mul.mp hd with h | h
  · exact oriented_slice n s q u v (by omega) he' hq' hu h
  · exact oriented_slice n s q (-u) (-v) (by omega) he' hq'
      (by linear_combination hu) (by simpa only [sub_eq_add_neg, neg_neg] using h)


/-- Nine small inputs outside the sufficient cone are covered directly. -/
lemma outside_cone (n : ℕ)
    (hn : n ∈ [276211, 277831, 313225, 322288, 327766, 364686, 388915, 592516, 692218]) :
    ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*(n:ℤ)+27 = x^2+y^2+z^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨137, 597, 3267, by decide⟩
  · exact ⟨177, 1407, 3017, by decide⟩
  · exact ⟨57, 1207, 3327, by decide⟩
  · exact ⟨27, 1467, 3277, by decide⟩
  · exact ⟨117, 1787, 3147, by decide⟩
  · exact ⟨107, 1387, 3557, by decide⟩
  · exact ⟨217, 297, 3927, by decide⟩
  · exact ⟨7, 2307, 4287, by decide⟩
  · exact ⟨807, 1077, 5087, by decide⟩

/-- Multiplying the radius by d preserves the prescribed residue.
Strict positivity makes this compatible with iteration. -/
lemma lift_square (m n d : ℕ) (hd : d % 10 = 1)
    (he : 40*n+27 = d^2*(40*m+27))
    (hm : ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*(m:ℤ)+27 = x^2+y^2+z^2) :
    ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*(n:ℤ)+27 = x^2+y^2+z^2 := by
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := hm
  have scale (u : ℤ) (hu : 0 < u ∧ 10 ∣ u+3) :
      0 < (d:ℤ)*u ∧ 10 ∣ (d:ℤ)*u+3 := by
    obtain ⟨hp,k,hk⟩ := hu
    refine ⟨mul_pos (by omega) hp, d*k-3*↑(d/10), ?_⟩
    have hr : (d:ℤ) = 10*↑(d/10)+1 := by omega
    linear_combination (d:ℤ)*hk - 3*hr
  refine ⟨d*x,d*y,d*z,scale x hx,scale y hy,scale z hz,?_⟩
  have he' : 40*(n:ℤ)+27 = (d:ℤ)^2*(40*(m:ℤ)+27) := by exact_mod_cast he
  rw [he', hs]
  ring

lemma descend (n d : ℕ) (hd : 1 < d) (hr : d % 10 = 1)
    (hdiv : d^2 ∣ 40*n+27) (hlt : d^2*(40*273118+27) < 40*n+27) :
    ∃ m : ℕ, 273118 < m ∧ m < n ∧ 40*n+27 = d^2*(40*m+27) := by
  obtain ⟨r,he⟩ := hdiv
  have hs : d^2 % 40 = 1 := by
    rw [Nat.pow_mod]
    have hc : d % 40 = 1 ∨ d % 40 = 11 ∨ d % 40 = 21 ∨ d % 40 = 31 := by omega
    rcases hc with h | h | h | h <;> rw [h]
  have hr' : r % 40 = 27 := by
    have hh := congrArg (fun a : ℕ => a % 40) he
    change (40*n+27) % 40 = d^2*r % 40 at hh
    rw [Nat.mul_mod (d^2), hs, one_mul, Nat.mod_mod] at hh
    omega
  have hm : 40*273118+27 < r := by
    rw [he] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hsmall : r < 40*n+27 := by
    rw [he]
    exact lt_mul_of_one_lt_left (by omega) (by nlinarith)
  exact ⟨r/40, by omega, by omega, he.trans (by rw [show 40*(r/40)+27 = r by omega])⟩


/-- Squarefree case. Only s needs to be searched, since it determines q.
The equation forces s ≡ n modulo 5. -/
def H1 : Prop := ∀ n : ℕ, 273118 < n → Squarefree (40*n+27) →
    n ∉ [276211, 277831, 313225, 322288, 327766, 364686, 388915, 592516, 692218] →
    ∃ s q : ℕ, 6*n + 9*s = 5*s^2 + 10*q ∧ 400*q < (10*s-9)^2 ∧
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (q.factorization p)

/-- The remaining nonsquarefree inputs have no removable square preserving
the residue class and leaving a quotient above the threshold. -/
def H2 : Prop := ∀ n : ℕ, 273118 < n → ¬ Squarefree (40*n+27) →
    (∀ d : ℕ, 1 < d → d % 10 = 1 → d^2 ∣ 40*n+27 →
      40*n+27 ≤ d^2*(40*273118+27)) →
    ∃ s q : ℕ, 6*n + 9*s = 5*s^2 + 10*q ∧ 400*q < (10*s-9)^2 ∧
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (q.factorization p)

lemma positive_tail (h1 : H1) (h2 : H2) (n : ℕ) (hn : 273118 < n) :
    ∃ x y z : ℤ, (0 < x ∧ 10 ∣ x+3) ∧ (0 < y ∧ 10 ∣ y+3) ∧
      (0 < z ∧ 10 ∣ z+3) ∧ 40*(n:ℤ)+27 = x^2+y^2+z^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : Squarefree (40*n+27)
    · by_cases hx : n ∈ [276211, 277831, 313225, 322288, 327766, 364686, 388915, 592516, 692218]
      · exact outside_cone n hx
      obtain ⟨s,q,he,hq,hp⟩ := h1 n hn hf hx
      exact slice n s q he hq hp
    by_cases hm : ∀ d : ℕ, 1 < d → d % 10 = 1 → d^2 ∣ 40*n+27 →
        40*n+27 ≤ d^2*(40*273118+27)
    · obtain ⟨s,q,he,hq,hp⟩ := h2 n hn hf hm
      exact slice n s q he hq hp
    push Not at hm
    obtain ⟨d,hd,hr,hdiv,hlt⟩ := hm
    obtain ⟨m,hm,hmn,he⟩ := descend n d hd hr hdiv hlt
    exact lift_square m n d hr he (ih m hmn hm)

theorem main : H1 → H2 → OMA.R_oeis_a213523_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := positive_tail h1 h2 n hn
  exact ⟨x,y,z,⟨by omega, hx.2⟩,⟨by omega, hy.2⟩,⟨by omega, hz.2⟩,he⟩

end OMA.R_oeis_a213523_R1_H2_R1
