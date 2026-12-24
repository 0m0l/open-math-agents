import OMAReductions.R_oeis_a233592_R2

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A233592
/-!
# Two necessary digit tests for an even constant Blazys tail

Use the terminal-field theorem of the parent reduction to write
q(q+4) = c²u and k = j²u with u squarefree. An integral jq/c already
gives the required square ratio. Otherwise put m = floor(sqrt k) and
w = j(q+2) - cm. We prove j < w ≤ c+1, and if 2j < w then w cannot
divide cm. In particular no nonintegral case remains for c < 8.

The two remaining hypotheses ask about hitting a quadratic fixed point
at a single iterate. Neither exclusion is assumed outside its stated
integer constraints. The unrestricted conjecture remains open.
-/

namespace OMA.R_oeis_a233592_R2_H2_R1

open OMA.S_oeis_a233592

-- Adapted from BlazysTerminal.candidates in the imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d7ca2e95f211ed4edb7a91df5054844f3e53138/reductions/oeis-a233592.R2.lean
private theorem scales {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hq : 2 ≤ q) (bound : k < (q+1)^2) (square : IsSquare (k*q*(q+4))) :
    ∃ u c j : ℕ, 2 ≤ u ∧ Squarefree u ∧ c^2*u = q*(q+4) ∧
      0 < j ∧ j < c ∧ c ≤ q+1 ∧ k = j^2*u := by
  obtain ⟨u,c,fac,sf⟩ := Nat.sq_mul_squarefree (q*(q+4))
  have hp : 0 < c^2*u := by rw [fac]; positivity
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  obtain ⟨w, hw⟩ := square
  have ew : k*u*c^2=w^2 := by rw [pow_two w, ←hw, mul_assoc k q, ←fac]; ring
  have cs : IsSquare (k*u) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(w : ℚ)/c, ?_⟩
    push_cast
    field_simp [show (c : ℚ) ≠ 0 by exact_mod_cast hc.ne']
    exact_mod_cast ew
  obtain ⟨s, es⟩ := cs
  have ud : u ∣ s := (sf.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    ⟨k, by rw [pow_two, ←es]; ring⟩
  obtain ⟨j, ej⟩ := ud
  rw [ej] at es
  have kj : k = j^2*u := Nat.eq_of_mul_eq_mul_right hu (by linear_combination es)
  have u2 : 2 ≤ u := by
    by_contra! small
    exact hs ⟨j, by rw [kj, show u = 1 by omega, mul_one, pow_two]⟩
  refine ⟨u,c,j,u2,sf,fac,?_,?_,?_,kj⟩
  · by_contra! hz
    simp [show j = 0 by omega] at kj
    omega
  · by_contra! h
    have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_left h 2)
    rw [fac, ←kj] at le
    nlinarith
  · by_contra! h
    have big := Nat.pow_le_pow_left (show q + 2 ≤ c by omega) 2
    nlinarith [Nat.mul_le_mul_left (c^2) (show 1 ≤ u by omega)]

/-- An upper bound for the next complete quotient pushes every integral
lower bound for the current one strictly below a scaled quotient. -/
private theorem margin {k i q d : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (cap : r k (i+1) < (q : ℝ) + 1) (lo : (d : ℝ) ≤ r k i) :
    (d : ℝ) * (q + 2) < r k i * (q + 1) := by
  let a := ⌊r k i⌋
  have h : (d : ℤ) ≤ a := Int.le_floor.mpr (by simpa using lo)
  have h' : (d : ℝ) ≤ a := by exact_mod_cast h
  have hpos : 0 < r k i - (a : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) ((Sykora.orbit hk hs i).1.ne_int a).symm)
  change (a : ℝ) / (r k i - a) < (q : ℝ) + 1 at cap
  have hq := (div_lt_iff₀ hpos).mp cap
  nlinarith only [hq, mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ q + 2)]

/-- The excess of q+2 over the discriminant's square root controls
both rounding errors, including when j is as large as q. -/
private theorem gap {q j : ℕ} (hq : 2 ≤ q) (hj : j ≤ q) :
    ∃ e : ℝ, 0 < e ∧ (j : ℝ) * e < 2 ∧
      (q + 2 : ℝ) * (j * e) < 2*j + 1 ∧
      Real.sqrt (q*(q+4) : ℕ) = q + 2 - e := by
  let x := Real.sqrt (q*(q+4) : ℕ)
  have x2 : x^2 = (q : ℝ)*(q+4) := by
    dsimp [x]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have jq : (j : ℝ) ≤ q := by exact_mod_cast hj
  have lo : (q : ℝ) + 1 < x := by
    by_contra! h
    nlinarith [sq_le_sq₀ hx (by positivity : 0 ≤ (q:ℝ)+1) |>.mpr h]
  have hi : x < (q : ℝ) + 2 := by
    by_contra! h
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (q:ℝ)+2) hx |>.mpr h]
  let e := (q : ℝ) + 2 - x
  have ep : 0 < e := by dsimp [e]; linarith
  have es : e < 1 := by dsimp [e]; linarith
  have eq : 2*((q:ℝ)+2)*e = 4+e^2 := by dsimp [e]; nlinarith
  have je : (j:ℝ)*e < 2 := by
    nlinarith only [eq, mul_pos ep (sub_pos.mpr es), ep,
      mul_le_mul_of_nonneg_right jq ep.le]
  refine ⟨e, ep, je, ?_, by change x = _; dsimp [e]; ring⟩
  nlinarith only [congrArg (fun z : ℝ => (j:ℝ)*z) eq,
    mul_lt_mul_of_pos_right je ep, es]

/-- Write w = j(q+2) - cm, where m is the first digit.
The very first update forces j < w. If the next integer candidate
cm/w is exact, the second update forces w ≤ 2j. -/
private theorem sieve {k q c u j : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hq : 2 ≤ q) (fac : c^2*u = q*(q+4)) (jp : 0 < j) (jc : j < c)
    (cq : c ≤ q+1) (kj : k = j^2*u) (cap : ∀ i, r k i < (q : ℝ) + 1) :
    ∃ m w : ℕ, m^2 < k ∧ k < (m+1)^2 ∧ c*m+w = j*(q+2) ∧
       j < w ∧ w ≤ c+1 ∧ (2*j < w → ¬ w ∣ c*m) := by
  obtain ⟨e,ep,je,jet,x⟩ := gap hq (show j ≤ q by omega)
  have cp : (0:ℝ) < c := by exact_mod_cast (show 0<c by omega)
  have jpos : (0:ℝ) < j := by exact_mod_cast jp
  have eq : (c:ℝ)*r k 0 = j*(q+2-e) := by
    rw [←x, ←fac, kj, r]
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    ring
  let m := (b k 0).toNat
  have fm : ⌊r k 0⌋ = (m:ℤ) := (Int.toNat_of_nonneg (Sykora.digit_pos hk hs 0).le).symm
  have mp : 0 < m := by
    have h := Sykora.digit_pos hk hs 0
    dsimp [m]; omega
  have le : (m:ℝ) ≤ r k 0 := by simpa only [fm, Int.cast_natCast] using Int.floor_le (r k 0)
  have lo : (m:ℝ) < r k 0 := lt_of_le_of_ne le ((Sykora.orbit hk hs 0).1.ne_nat m).symm
  have hi : r k 0 < (m:ℝ)+1 := by simpa only [fm, Int.cast_natCast] using Int.lt_floor_add_one (r k 0)
  have sq : (r k 0)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have hj : (c:ℝ)*m < j*(q+1) := by
    have h := mul_lt_mul_of_pos_left (margin hk hs (cap 1) le) cp
    have he := mul_pos (mul_pos jpos ep) (show (0:ℝ)<q+1 by positivity)
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ q+2 by positivity)
    nlinarith only [h, he, congrArg (fun z : ℝ => z*(q+1)) eq]
  have hjn : c*m < j*(q+1) := by exact_mod_cast hj
  obtain ⟨w, ew⟩ := Nat.exists_eq_add_of_le (show c*m ≤ j*(q+2) by nlinarith)
  have we : (c:ℝ)*m+w = j*(q+2) := by exact_mod_cast ew.symm
  have frac : (c:ℝ)*(r k 0 - m) = w - j*e := by linarith only [we, eq]
  refine ⟨m,w,?_,?_,ew.symm,by nlinarith,?_,?_⟩
  · have h := pow_lt_pow_left₀ lo (by positivity) (by decide : (2:ℕ)≠0)
    rw [sq] at h
    exact_mod_cast h
  · have h := pow_lt_pow_left₀ hi (le_trans (by positivity) le) (by decide : (2:ℕ)≠0)
    rw [sq] at h
    exact_mod_cast h
  · have bound : (w:ℝ)<c+2 := by
      nlinarith only [frac, je, mul_lt_mul_of_pos_left hi cp]
    have hn : w < c+2 := by exact_mod_cast bound
    omega
  · intro big hd
    obtain ⟨d,hd⟩ := hd
    have dp : 0 < d := Nat.pos_of_ne_zero (by
      intro hz; rw [hz, mul_zero] at hd; exact (Nat.mul_pos (by omega) mp).ne' hd)
    have dp' : (0:ℝ)<d := by exact_mod_cast dp
    have hd' : (c:ℝ)*m = w*d := by exact_mod_cast hd
    have hf : 0 < (w:ℝ)-j*e := by rw [←frac]; exact mul_pos cp (sub_pos.mpr lo)
    have first : r k 1 * ((w:ℝ)-j*e) = w*d := by
      change ((⌊r k 0⌋:ℝ)/(r k 0-⌊r k 0⌋)) * _ = _
      rw [fm, Int.cast_natCast, ←frac, ←hd']
      field_simp [(sub_pos.mpr lo).ne']
    have dl : (d:ℝ) ≤ r k 1 := by
      apply le_of_mul_le_mul_right _ hf
      rw [first]
      nlinarith only [mul_pos dp' (mul_pos jpos ep)]
    have h2 := mul_lt_mul_of_pos_right (margin hk hs (cap 2) dl) hf
    have large : (2:ℝ)*j+1 ≤ w := by exact_mod_cast (show 2*j+1 ≤ w by omega)
    have mm := mul_lt_mul_of_pos_left (jet.trans_le large) dp'
    nlinarith only [mm, h2, congrArg (fun z : ℝ => z*(q+1)) first]

/-- Squarefreeness of the remaining factor forces a factor 2 in c
for even q, and a second one if q is divisible by 4. -/
private theorem twos {q c u : ℕ} (ev : Even q) (sf : Squarefree u)
    (fac : c^2*u = q*(q+4)) : 2 ∣ c ∧ (4 ∣ q → 4 ∣ c) := by
  have force (x : ℕ) (hx : 4 ∣ x^2*u) : 2 ∣ x := by
    by_contra h
    have co : Nat.Coprime 4 (x^2) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 2).pow_right 2
    have h4 : 4 ∣ u := co.dvd_of_dvd_mul_left hx
    exact (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h4
  have hc : 2 ∣ c := by
    apply force
    rw [fac]
    obtain ⟨t, ht⟩ := ev
    exact ⟨t*(t+2), by rw [ht]; ring⟩
  refine ⟨hc, ?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨z, hz⟩ := hc
  rw [hv,hz] at fac
  have dz := force z ⟨v*(v+1), by linarith only [fac]⟩
  omega

/-- Below eight only c = 6 could leave a nonintegral ratio.
It forces q ≡ 14 modulo 36. The first filter leaves only j = 1
among the nonintegral possibilities, and then w = 4 divides cm. -/
private theorem scale_bound {q c u j m w : ℕ} (ev : Even q) (sf : Squarefree u)
    (fac : c^2*u = q*(q+4)) (jp : 0 < j) (jc : j < c)
    (ew : c*m+w = j*(q+2)) (jw : j < w) (wc : w ≤ c+1)
    (div : 2*j < w → ¬ w ∣ c*m) (irreg : ¬ c ∣ j*q) : 8 ≤ c := by
  obtain ⟨hc, h4⟩ := twos ev sf fac
  have nq : ¬ c ∣ q := fun h => irreg (dvd_mul_of_dvd_right h _)
  have eq : 2 ∣ q := even_iff_two_dvd.mp ev
  by_contra! small
  have c6 : c = 6 := by
    have cases : c=2 ∨ c=4 ∨ c=6 := by omega
    rcases cases with rfl|rfl|h
    · contradiction
    · obtain ⟨s,hs⟩ := eq
      have d2 : 2 ∣ s^2 := by
        rw [hs] at fac
        have he : 4*u = s^2 + 2*s := by linarith only [fac]
        omega
      have := Nat.prime_two.dvd_of_dvd_pow d2
      omega
    · exact h
  subst c
  have h3 : ¬ 3 ∣ q := by omega
  have co : Nat.Coprime 9 q := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
  have dn : 9 ∣ q+4 := co.dvd_of_dvd_mul_left (by rw [← fac]; exact ⟨4*u, by ring⟩)
  have residue : q%36=14 := by omega
  interval_cases j
  · have hw : w=4 := by omega
    exact div (by omega) (by rw [hw]; omega)
  · omega
  · exact irreg (by omega)
  · omega
  · omega

/-- The first integer gap lies strictly between j and 2j. -/
def H1 : Prop := ∀ q c u j m w : ℕ, Even q → 8 ≤ c → c ≤ q+1 →
    2 ∣ c → (4 ∣ q → 4 ∣ c) → 2 ≤ u → Squarefree u → c^2*u = q*(q+4) →
    0 < j → j < c → ¬ c ∣ j*q → m^2 < j^2*u → j^2*u < (m+1)^2 →
    c*m+w = j*(q+2) → j < w → w < 2*j → w ≤ c+1 →
    ∀ i : ℕ, r (j^2*u) i ^ 2 ≠ (q:ℝ) * (r (j^2*u) i + 1)

/-- For a larger gap the second digit rules out all exact quotients cm/w. -/
def H2 : Prop := ∀ q c u j m w : ℕ, Even q → 8 ≤ c → c ≤ q+1 →
    2 ∣ c → (4 ∣ q → 4 ∣ c) → 2 ≤ u → Squarefree u → c^2*u = q*(q+4) →
    0 < j → j < c → ¬ c ∣ j*q → m^2 < j^2*u → j^2*u < (m+1)^2 →
    c*m+w = j*(q+2) → 2*j < w → w ≤ c+1 → ¬ w ∣ c*m →
    ∀ i : ℕ, r (j^2*u) i ^ 2 ≠ (q:ℝ) * (r (j^2*u) i + 1)

theorem main : H1 → H2 → OMA.R_oeis_a233592_R2.H2 := by
  intro near far k q hk hs ev _ tail
  obtain ⟨N,hN⟩ := tail
  have digit := hN N le_rfl
  have period : ∃ p > 0, ∀ i ≥ N, b k (i+p) = b k i :=
    ⟨1, by decide, fun i hi => (hN _ (by omega)).trans (hN _ hi).symm⟩
  have qp : 0 < q := by
    have a := Sykora.digit_pos hk hs N
    rw [digit] at a
    exact_mod_cast a
  have hq : 2 ≤ q := by have : 2 ∣ q := even_iff_two_dvd.mp ev; omega
  have cap (i : ℕ) : r k i < (q : ℝ) + 1 := by
    have hm := Sykora.digit_mono hk hs (Nat.le_max_left i N)
    rw [hN _ (Nat.le_max_right i N)] at hm
    have hf : (⌊r k i⌋ : ℝ) ≤ q := by
      change ((b k i : ℤ) : ℝ) ≤ q
      exact_mod_cast hm
    linarith [Int.lt_floor_add_one (r k i)]
  obtain ⟨kb,sq⟩ := SykoraTerminal.terminal_field hk hs digit period
  obtain ⟨u,c,j,u2,sf,fac,jp,jc,cq,kj⟩ := scales hk hs hq kb sq
  by_cases regular : c ∣ j*q
  · obtain ⟨M,hM⟩ := regular
    refine ⟨M, Nat.eq_of_mul_eq_mul_left qp ?_⟩
    calc
      q*(k*q) = (j*q)^2*u := by rw [kj]; ring
      _ = M^2*(c^2*u) := by rw [hM]; ring
      _ = q*(M^2*(q+4)) := by rw [fac]; ring
  obtain ⟨m,w,lo,hi,ew,jw,wc,div⟩ := sieve hk hs hq fac jp jc cq kj cap
  have c8 := scale_bound ev sf fac jp jc ew jw wc div regular
  obtain ⟨hc,h4⟩ := twos ev sf fac
  have fixed : r k N ^ 2 = (q:ℝ) * (r k N + 1) := by
    have f := Sykora.fixed_quad hk hs period
    dsimp only at f
    rw [digit] at f
    push_cast at f
    linarith only [f]
  rw [kj] at lo hi fixed
  exfalso
  rcases lt_trichotomy w (2*j) with h|h|h
  · exact near q c u j m w ev c8 cq hc h4 u2 sf fac jp jc regular lo hi ew jw h wc N fixed
  · exact regular ⟨m, by nlinarith only [ew,h]⟩
  · exact far q c u j m w ev c8 cq hc h4 u2 sf fac jp jc regular lo hi ew h wc (div h) N fixed

end OMA.R_oeis_a233592_R2_H2_R1
