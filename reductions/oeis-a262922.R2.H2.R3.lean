import OMAReductions.R_oeis_a262922_R2

-- Reduction oeis-a262922.R2.H2.R3 of step oeis-a262922.R2.H2
-- Credit: @CleitinBala
/-!
# First reset in the signed recurrence

The early branch has finitely many initial states and asks for
unbounded denominators in their deterministic forward walks.
The late branch is entirely integral. For each of four initial
values, run the ordinary value recurrence forward to J. Starting
at W J = C J, undo the divisions by multiplication, and undo the
additions by subtraction of J. The necessary interval for W 2
and the initial potential bound do not involve the period.

The signed edge, growth, normalization and origin lemmas and parts of
the extraction in main are adapted from @ipt01titus, @teamwong111,
@Takagi-Masao and @Air-crypto.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/240336
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R2.lean (via LTS Wiki)
-/

namespace OMA.R_oeis_a262922_R2_H2_R3
open OMA.S_oeis_a262922 A262922

-- Growth estimates from the merged reductions R1 and R2.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega

private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

-- Signed edge adapted to modulus zero from @teamwong111, PR 221451.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221451
private theorem signed_affine_edge {a b c d m T K R : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < K*T+m) (hT : 0 < T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let A := (a : ℤ) - (K : ℤ)*b
    let C := (c : ℤ) - (K : ℤ)*d
    (A*T = (b : ℤ)*m ∧ d = 0 ∧ 0 < C ∧ C*(b.gcd T : ℤ) = b ∧ C ≤ b) ∨
    (A*T ≠ (b : ℤ)*m ∧ ∃ g : ℕ, 0 < g ∧
      (∀ i : ℤ, (A+i*b).gcd ((m : ℤ)+i*T) = g) ∧
      ((g = 1 ∧ d = b+T ∧ C = A+m+R) ∨
       (2 ≤ g ∧ d*g = b ∧ C*g = A))) := by
  dsimp only
  have det : ((a : ℤ) - (K : ℤ)*b)*T = (b : ℤ)*m ↔
      T*a = b*(K*T+m) := by
    constructor
    · intro he
      exact_mod_cast (show (T : ℤ)*a = (b : ℤ)*(K*T+m) by linear_combination he)
    · intro he
      zify at he
      linear_combination he
  have scaled (he : T*a = b*(K*T+m)) (k : ℕ) :
      T * (a+k*b).gcd (K*T+m+k*T) = b.gcd T * (K*T+m+k*T) := by
    have hx : T*(a+k*b) = b*(K*T+m+k*T) := by linear_combination he
    rw [← Nat.gcd_mul_left, hx, Nat.gcd_mul_right]
  rcases affine_lane_gcd_or_reset hc (by omega : 0 < K*T+m) h with ⟨g,hg⟩ | ⟨hb,hd,he⟩
  · right
    have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨?_, g, hpos, ?_, ?_⟩
    · intro hprop
      have s0 := scaled (det.mp hprop) 0
      have s1 := scaled (det.mp hprop) 1
      rw [hg 0] at s0
      rw [hg 1] at s1
      have hcop := Nat.gcd_pos_of_pos_right b hT
      have hgap := Nat.mul_pos hcop hT
      simp only [zero_mul, add_zero, one_mul, Nat.mul_add] at s0 s1
      omega
    · intro i
      have hi := fixed_gcd_int hpos hg (i-(K : ℤ))
      push_cast at hi
      convert hi using 2 <;> ring
    · by_cases hg1 : g = 1
      · have h0 := h 0
        have h1 := h 1
        rw [if_pos ((hg 0).trans hg1)] at h0
        rw [if_pos ((hg 1).trans hg1)] at h1
        simp at h0 h1
        have he : d = b + T := by omega
        refine Or.inl ⟨hg1, he, ?_⟩
        rw [he]
        push_cast
        have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
        linarith
      · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
          have he := h k
          rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
          have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
          rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
        have h0 : c * g = a := by simpa using mul 0
        have h1 : (c + d) * g = a + b := by simpa using mul 1
        have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
        refine Or.inr ⟨by omega, he, ?_⟩
        rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · left
    subst d
    let k := c+1
    let n := K*T+m+k*T
    let x := a+k*b
    let g := x.gcd n
    have hn : 0 < n := by dsimp [n]; omega
    have hk : c < x := by
      have hkb := Nat.le_mul_of_pos_right k hb
      dsimp [k,x] at *
      omega
    have hstep := h k
    change c+k*0 = (if g=1 then x+n+R else x/g) at hstep
    simp only [mul_zero, add_zero] at hstep
    have hg : g ≠ 1 := by intro hg; rw [if_pos hg] at hstep; omega
    rw [if_neg hg] at hstep
    have hx : c*g = x := by rw [hstep, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have hxT : T*x = b*n := by dsimp [x,n]; linear_combination he
    have hs : T*g = b.gcd T * n := scaled he k
    have hcn : (c*(b.gcd T))*n = b*n := by
      calc _ = c*(T*g) := by rw [hs, Nat.mul_assoc]
           _ = T*(c*g) := by ring
           _ = _ := by rw [hx,hxT]
    have hcb : c*(b.gcd T) = b := Nat.eq_of_mul_eq_mul_right hn hcn
    have hle : c ≤ b := (Nat.le_mul_of_pos_right c (Nat.gcd_pos_of_pos_right b hT)).trans_eq hcb
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨det.mpr he, trivial, by exact_mod_cast hc, by exact_mod_cast hcb, by exact_mod_cast hle⟩
private theorem normalized_walk {R T : ℕ} (hT : 0 < T) (C : ℕ → ℤ) (S : ℕ → ℕ)
    (edge : ∀ j : ℕ,
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) :
    let s (m : ℕ) := (S m : ℚ)/T
    ∀ m : ℕ, 0 < m →
      let g := (C m).gcd (m : ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g : ℤ) = C m ∧ s (m+1)*(g : ℚ) = s m := by
  dsimp only
  intro m _
  have nz : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have test : ((C m : ℚ) = (S m : ℚ)/T*m) ↔ C m*T = (S m : ℤ)*m := by
    rw [div_mul_eq_mul_div, eq_div_iff nz]
    exact_mod_cast Iff.rfl
  rcases edge m with ⟨eq,hz,_,prod,_⟩ | ⟨neq,g,_,hw,ops⟩
  · rw [if_pos (test.mpr eq),hz]
    refine ⟨?_,by simp⟩
    have form : (S m : ℚ)/T = mkRat (S m) T := by rw [Rat.mkRat_eq_div]; simp
    rw [form,Rat.num_mkRat,if_neg hT.ne',Int.natAbs_natCast,Nat.gcd_comm]
    have pos := Nat.gcd_pos_of_pos_right (S m) hT
    exact (Int.ediv_eq_of_eq_mul_left (by exact_mod_cast pos.ne') prod.symm).symm
  · have ge := hw 0
    simp only [zero_mul,add_zero] at ge
    rw [if_neg (fun e => neq (test.mp e)),ge]
    rcases ops with ⟨hg,hs,hc⟩ | ⟨hg,hs,hc⟩
    · rw [if_pos hg,hs]
      exact ⟨hc,by push_cast; field_simp⟩
    · rw [if_neg (by omega : g ≠ 1)]
      refine ⟨hc,?_⟩
      rw [div_mul_eq_mul_div, ←Nat.cast_mul,hs]

private theorem normalized_cap {T S : ℕ} (hT : 0 < T) : ((S:ℚ)/T).den ≤ T := by
  have dvd := Rat.den_dvd (S:ℤ) (T:ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  exact Nat.le_of_dvd hT (Int.natCast_dvd_natCast.mp dvd)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
/-- For the three small offsets the backward walk from signed value zero
exhausts all predecessor intervals for the normalized slope within 24 steps. -/
private theorem backward_zero {R : ℕ} (hR : 4 ≤ R) (small : R ≤ 6)
    (B : ℕ → ℤ) (X : ℕ → ℚ) (start : B 0 = 0)
    (rangeX : ∀ j ≤ 24, 0 ≤ X j ∧ X j ≤ 6)
    (energy : ∀ j ≤ 24, -(B j:ℚ)-6 ≤ ((j:ℚ)+6-R)*X j)
    (steps : ∀ j < 24,
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      (0 < B j ∧ X j=0) ∨
      (if g=1 then B m = B j + m - R ∧ X m = X j-1
       else B m = B j*(g:ℤ) ∧ X m = X j*(g:ℚ))) : False := by
  let check : ℕ → ℕ → ℕ → ℤ → ℚ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ _ => false) (fun _ prev R j v l h =>
      !(decide (0 < v ∧ l ≤ 0 ∧ 0 ≤ h)) &&
      (List.range (j+1)).all (fun i =>
        let m := j+1
        let g := i+1
        let w : ℤ := if g=1 then v+m-R else v*g
        let u := max (max 0 (if g=1 then l-1 else l*g))
          ((-(w:ℚ)-6)/((m:ℚ)+6-R))
        let z := min 6 (if g=1 then h-1 else h*g)
        if w.gcd (m:ℤ)=g ∧ u ≤ z then prev R m w u z else true))
  have sound (k j : ℕ) (jk : k+j ≤ 24) (l h : ℚ) (lx : l ≤ X j) (xh : X j ≤ h) :
      check k R j (B j) l h = false := by
    induction k generalizing j l h with
    | zero => rfl
    | succ k ih =>
      apply Bool.eq_false_iff.mpr
      intro hk
      change (_ && _) = true at hk
      simp only [Bool.and_eq_true] at hk
      obtain ⟨live,opts⟩ := hk
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      have mp : 0 < m := Nat.zero_lt_succ _
      have mg : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have gp : 0 < g := by
        change 0 < (B m).natAbs.gcd (m:ℤ).natAbs
        simpa using Nat.gcd_pos_of_pos_right (B m).natAbs mp
      have gm := Nat.le_of_dvd mp mg
      have dpos : 0 < (m:ℚ)+6-R := by exact_mod_cast (show (0:ℤ)<(m:ℤ)+6-R by omega)
      have en : (-(B m:ℚ)-6)/((m:ℚ)+6-R) ≤ X m :=
        (div_le_iff₀ dpos).mpr (by rw [mul_comm]; exact energy m (by dsimp [m]; omega))
      have rg := rangeX m (by dsimp [m]; omega)
      rcases steps j (by omega) with ⟨bv,hz⟩ | edge
      · rw [hz] at lx xh
        simp [bv,lx,xh] at live
      · change (if g=1 then B m = B j + m - R ∧ X m=X j-1 else
            B m=B j*(g:ℤ) ∧ X m=X j*(g:ℚ)) at edge
        let w : ℤ := if g=1 then B j+m-R else B j*g
        let u : ℚ := max (max 0 (if g=1 then l-1 else l*g)) ((-(w:ℚ)-6)/((m:ℚ)+6-R))
        let z : ℚ := min 6 (if g=1 then h-1 else h*g)
        have wb : w=B m := by dsimp [w]; split <;> rename_i hh <;> simp [hh] at edge <;> exact edge.1.symm
        have left : u ≤ X m := by
          apply max_le
          · apply max_le rg.1
            by_cases one : g=1
            · rw [if_pos one] at edge ⊢
              linarith [edge.2]
            · rw [if_neg one] at edge ⊢
              rw [edge.2]; exact mul_le_mul_of_nonneg_right lx (by positivity)
          · simpa only [wb] using en
        have right : X m ≤ z := by
          apply le_min rg.2
          by_cases one : g=1
          · rw [if_pos one] at edge ⊢
            linarith [edge.2]
          · rw [if_neg one] at edge ⊢
            rw [edge.2]; exact mul_le_mul_of_nonneg_right xh (by positivity)
        have chosen := List.all_eq_true.mp opts (g-1) (List.mem_range.mpr (by dsimp [m] at gm; omega))
        rw [show g-1+1=g by omega] at chosen
        change (if w.gcd (m:ℤ)=g ∧ u≤z then _ else true)=true at chosen
        rw [if_pos ⟨by rw [wb],left.trans right⟩] at chosen
        change check k R m w u z = true at chosen
        rw [wb] at chosen
        have bad := ih m (by dsimp [m]; omega) u z left right
        rw [bad] at chosen
        contradiction
  have table : (List.range 3).all (fun t => check 24 (4+t) 0 0 0 6) = true := by decide +kernel
  have val := List.all_eq_true.mp table (R-4) (List.mem_range.mpr (by omega))
  change check 24 (4+(R-4)) 0 0 0 6 = true at val
  rw [show 4+(R-4)=R by omega,←start] at val
  have bad := sound 24 0 (by decide) 0 6 (rangeX 0 (by decide)).1 (rangeX 0 (by decide)).2
  rw [bad] at val
  contradiction

/-- The strict potential bound is the cyclic form of the estimate in
@FelixDou's signed-walk note. Translating by 24 periods allows the preceding
24 signed states to be checked even when the candidate period is small. -/
private theorem origin_constraints {R T : ℕ} (hR : 4 ≤ R) (hT : 0 < T)
    (C : ℕ → ℤ) (S : ℕ → ℕ) (bound : ∀ j, S j ≤ 6*T)
    (per : ∀ j, S (j+T)=S j) (drift : ∀ j, C (j+T)=C j+S j)
    (flat : ∃ t, S t=0 ∧ 0 < C t)
    (edge : ∀ j : ℕ, (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) : (∀ j : ℕ, ((j:ℤ)+R-6)*S j-C j*T < 6*T) ∧
      C 0 ≠ 0 ∧ ((R:ℤ)-5)*S 1-C 1*T < 6*T ∧
      (12 ≤ R → 1 < C 0 ∧ T ≤ S 0 ∧ ((R:ℤ)-7)*S 0 < C 0*T) := by
  let E (j : ℕ) : ℤ := ((j:ℤ)+R-6)*S j-C j*T
  have tpos : (0:ℤ) < T := by exact_mod_cast hT
  have next (j : ℕ) (old : E j < 6*(T:ℤ)) : E (j+1) < 6*(T:ℤ) := by
    rcases edge j with ⟨_,hz,hp,_,_⟩ | ⟨_,g,_,_,ops⟩
    · simp [E,hz]
      nlinarith [mul_pos hp tpos]
    · rcases ops with ⟨_,hs,hc⟩ | ⟨hg,hs,hc⟩
      · have maxS := bound (j+1)
        rw [hs] at maxS
        have eq : E (j+1)=E j+(S j:ℤ)-5*T := by simp [E,hs,hc]; ring
        rw [eq]
        omega
      · have eq : E (j+1)*(g:ℤ)=E j+S j := by
          have hs' : (S (j+1):ℤ)*g=S j := by exact_mod_cast hs
          dsimp only [E]
          push_cast
          linear_combination ((j:ℤ)+R-5)*hs' - (T:ℤ)*hc
        have upper : (S j:ℤ) ≤ 6*T := by exact_mod_cast bound j
        have cmp : 6*(T:ℤ)*2 ≤ 6*T*g :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity)
        by_contra! h
        have bad := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ g by positivity)
        linarith
  have eper (j : ℕ) : E (j+T)=E j := by simp only [E,per,drift,Nat.cast_add]; ring
  obtain ⟨t,tz,tp⟩ := flat
  have et : E t < 6*(T:ℤ) := by simp [E,tz]; nlinarith [mul_pos tp tpos]
  have after (j : ℕ) (h : t ≤ j) : E j < 6*(T:ℤ) := by
    induction j, h using Nat.le_induction with
    | base => exact et
    | succ i _ ih => exact next i ih
  have ep (j k : ℕ) : E (j+k*T)=E j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,eper,ih]
  have every (j : ℕ) : E j < 6*(T:ℤ) := by
    rw [←ep j t]
    have := Nat.le_mul_of_pos_right t hT
    exact after _ (by omega)
  have high (big : 12 ≤ R) : 1 < C 0 ∧ T ≤ S 0 ∧ ((R:ℤ)-7)*S 0 < C 0*T := by
    let j := T-1
    have link : j+1=T := by dsimp [j]; omega
    have jz : (j:ℤ)=(T:ℤ)-1 := by exact_mod_cast (show (j:ℤ)=(T:ℤ)-1 by omega)
    have ps : S T=S 0 := by simpa using per 0
    have pc : C T=C 0+S 0 := by simpa using drift 0
    have e := every j
    dsimp only [E] at e
    rcases edge j with ⟨eq,_,cp,prod,_⟩ | ⟨_,g,_,hw,ops⟩
    · have gs : (0:ℤ) < (S j).gcd T := by exact_mod_cast Nat.gcd_pos_of_pos_right (S j) hT
      have spos : (0:ℤ) < S j := prod ▸ mul_pos cp gs
      have fac : (S j:ℤ)=((S j:ℤ)-C j)*T := by rw [jz] at eq; linear_combination eq
      have facpos : 0 < (S j:ℤ)-C j := by
        by_contra! h
        nlinarith only [fac,spos,mul_nonpos_of_nonpos_of_nonneg h tpos.le]
      have sge : (T:ℤ) ≤ S j := by
        have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (S j:ℤ)-C j by omega) tpos.le
        linarith
      have ge := mul_le_mul_of_nonneg_right (show (6:ℤ) ≤ (R:ℤ)-6 by omega) spos.le
      exfalso
      nlinarith only [eq,e,sge,ge]
    · have h := hw (-1)
      rw [show (j:ℤ)+(-1)*(T:ℤ) = -1 by linarith,Int.gcd_neg] at h
      have one : g=1 := by simpa using h.symm
      rcases ops with ⟨_,hs,hc⟩ | ⟨h,_,_⟩
      · rw [link,ps] at hs
        rw [link,pc] at hc
        have sz : (S j:ℤ) = (S 0:ℤ)-T := by omega
        have bz : C j = C 0 + S 0 - (j:ℤ)-R := by omega
        rw [sz,bz,jz] at e
        have sharp : ((R:ℤ)-7)*S 0 < C 0*T := by linarith only [e]
        refine ⟨?_,by omega,sharp⟩
        by_contra! small
        have le := mul_le_mul_of_nonneg_right small tpos.le
        have ge := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (R:ℤ)-7 by omega) (show (0:ℤ) ≤ S 0 by positivity)
        nlinarith only [le,ge,sharp,show (T:ℤ) ≤ S 0 by omega]
      · omega
  refine ⟨every, ?_, (by convert every 1 using 1; dsimp [E]; ring), high⟩
  intro zero
  have both (k : ℕ) : S (k*T)=S 0 ∧ C (k*T)=C 0+k*S 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,per,drift,ih.1,ih.2]
      push_cast
      exact ⟨rfl,by ring⟩
  let J (i : ℕ) := 24*T-i
  let B (i : ℕ) : ℤ := C (J i)-24*S (J i)
  let X (i : ℕ) : ℚ := (S (J i):ℚ)/T
  have room := Nat.le_mul_of_pos_right 24 hT
  have base : B 0 = 0 := by simp [B,J,(both 24).1,(both 24).2,zero]
  have jp (i : ℕ) (hi : i ≤ 24) : (J i:ℤ)+i=24*T := by
    exact_mod_cast (show J i+i=24*T by dsimp [J]; omega)
  have tpq : (0:ℚ)<T := by exact_mod_cast hT
  have ranges (i : ℕ) (_ : i ≤ 24) : 0 ≤ X i ∧ X i ≤ 6 := by
    refine ⟨by dsimp [X]; positivity,(div_le_iff₀ tpq).2 ?_⟩
    exact_mod_cast bound (J i)
  have en (i : ℕ) (hi : i ≤ 24) : -(B i:ℚ)-6 < ((i:ℚ)+6-R)*X i := by
    dsimp only [X]
    rw [mul_div_assoc',lt_div_iff₀ tpq]
    have raw := every (J i)
    dsimp only [E] at raw
    have goal : (-B i-6)*(T:ℤ) < ((i:ℤ)+6-R)*S (J i) := by
      dsimp only [B]
      nlinarith only [raw,show ((J i:ℤ)+i)*(S (J i):ℤ)=(24*T)*(S (J i):ℤ) by rw [jp i hi]]
    exact_mod_cast goal
  have rev (j : ℕ) (hj : j < 24) :
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      (0 < B j ∧ X j=0) ∨
      (if g=1 then B m = B j+m-R ∧ X m=X j-1 else B m=B j*(g:ℤ) ∧ X m=X j*(g:ℚ)) := by
    let m := j+1
    let n := J m
    have align : J j=n+1 := by dsimp [n,J,m]; omega
    have atM : (n:ℤ)-24*T = -(m:ℤ) := by have := jp m (by dsimp [m]; omega); dsimp [n]; omega
    rcases edge n with ⟨_,hz,hp,_,_⟩ | ⟨_,g,_,hw,ops⟩
    · left
      simpa [B,X,align,hz] using hp
    · right
      have actual := hw (-24)
      change (C n + (-24)*(S n:ℤ)).gcd ((n:ℤ)+(-24)*T) = g at actual
      rw [show (n:ℤ)+(-24)*T= -(m:ℤ) by linarith,Int.gcd_neg] at actual
      have eqg : (B m).gcd (m:ℤ)=g := by simpa [B,n,sub_eq_add_neg,neg_mul] using actual
      change (if (B m).gcd (m:ℤ)=1 then _ else _)
      rw [eqg]
      rcases ops with ⟨one,hs,hc⟩ | ⟨big,hs,hc⟩
      · rw [if_pos one]
        constructor
        · change C n-24*(S n:ℤ) = C (J j)-24*(S (J j):ℤ)+(m:ℤ)-R
          rw [align,hs,hc]
          push_cast
          linarith
        · change (S n:ℚ)/T=(S (J j):ℚ)/T-1
          rw [align,hs]
          push_cast
          field_simp; ring
      · rw [if_neg (by omega : g≠1)]
        have hsz : (S (n+1):ℤ)*g=S n := by exact_mod_cast hs
        constructor
        · change C n-24*(S n:ℤ) = (C (J j)-24*(S (J j):ℤ))*g
          rw [align]; linear_combination -hc+24*hsz
        · change (S n:ℚ)/T=(S (J j):ℚ)/T*g
          rw [align,div_mul_eq_mul_div,←Nat.cast_mul,hs]
  by_cases small : R ≤ 6
  · exact backward_zero hR small B X base ranges (fun j hj => (en j hj).le) rev
  have h := rev 0 (by decide)
  dsimp only at h
  rcases h with ⟨h,_⟩ | h
  · omega
  · simp only [show (B 1).gcd ((0+1:ℕ):ℤ)=1 by simp,if_true] at h
    obtain ⟨v,_⟩ := h
    have v' : B 1 = 1-(R:ℤ) := by simpa [base] using v
    have e := en 1 (by decide)
    rw [v'] at e
    push_cast at e
    have rg := (ranges 1 (by decide)).1
    have nr : (7:ℚ)-R ≤ 0 := by exact_mod_cast (show (7:ℤ)-R≤0 by omega)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg nr rg]
private theorem ordinary_seed {R : ℕ} {a v : ℤ} (hg : 0 < a.natAbs)
    (h : (a.natAbs = 1 ∧ v = a + R) ∨ (v * (a.natAbs : ℤ) = a)) :
    (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) := by
  rcases Int.natAbs_eq a with ha | ha <;> rcases h with ⟨_,_⟩ | he
  · omega
  · have eq : (v-1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega
  · omega
  · have eq : (v+1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega

/-- Early resets leave one of finitely many flat starts. -/
def H1 : Prop :=
  ∀ (R j : ℕ) (z : ℤ), 4 ≤ R → R ≤ 107 → 1 ≤ j → j < 18 →
    0 < z → z ≤ 6*(j:ℤ) →
    ∀ (C : ℕ → ℤ) (s : ℕ → ℚ),
    C (j+1) = ((z:ℚ)/j).num → s (j+1) = 0 →
    (∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m) →
    ∀ B : ℕ, ∃ m > j, B < (s m).den

/-- For a late candidate, only a finite integer calculation depends on R,
J and the choice of seed. All entries from 2 through J are forced. -/
def H2 : Prop :=
  ∀ (R J : ℕ), 4 ≤ R → 18 ≤ J → ∀ C W : ℕ → ℤ,
    (C 2 = R ∨ C 2 = (R:ℤ)+2 ∨ C 2 = 2*(R:ℤ) ∨ C 2 = 2*(R:ℤ)+2) →
    W J = C J →
    (∀ i : ℕ, 2 ≤ i → i < J →
      let g := (C i).gcd (i:ℤ)
      if g = 1 then C (i+1) = C i + i + R ∧ W (i+1) = W i + J
      else C (i+1) * (g:ℤ) = C i ∧ W (i+1) * (g:ℤ) = W i) →
    (J:ℤ) ≤ W 2 → W 2 ≤ 6*(J:ℤ) →
    (∀ i, 2 ≤ i → i ≤ J → 0 ≤ W i ∧ W i ≤ 6*(J:ℤ)) →
    ((R:ℤ)-4)*W 2 < (C 2+6)*J → False

/-- A certificate simultaneously rules out all endpoint indices up to U
when the prefix gives the congruence G ∣ u + J*A. -/
theorem short_vector {J u G A d w U : ℤ}
    (hj : 0 < J) (hU : J ≤ U) (lo : J ≤ u) (hi : u ≤ 6*J)
    (cong : G ∣ u + J*A) (dual : G ∣ w + d*A)
    (hd : 0 < d) (small : (6*d + |w|)*U < G)
    (outside : w < d ∨ 6*d < w) : False := by
  have dv : G ∣ d*u - J*w := by
    rw [show d*u - J*w = d*(u + J*A) - J*(w + d*A) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right cong _) (dvd_mul_of_dvd_right dual _)
  have lim := mul_le_mul_of_nonneg_left hU (show 0 ≤ 6*d + |w| by positivity)
  have less : |d*u - J*w| < G := by
    rw [abs_lt]
    constructor
    · nlinarith only [small,lim,mul_le_mul_of_nonneg_left (le_abs_self w) hj.le,
        mul_pos hd (lt_of_lt_of_le hj lo), mul_pos hd hj]
    · nlinarith only [small,lim,mul_le_mul_of_nonneg_left (neg_le_abs w) hj.le,
        mul_le_mul_of_nonneg_left hi hd.le]
  have nonzero : d*u - J*w ≠ 0 := by
    rcases outside with h|h
    · nlinarith only [mul_lt_mul_of_pos_left h hj,mul_le_mul_of_nonneg_left lo hd.le]
    · nlinarith only [mul_lt_mul_of_pos_left h hj,mul_le_mul_of_nonneg_left hi hd.le]
  have da : G ∣ |d*u - J*w| := by
    rcases le_total 0 (d*u - J*w) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr dv
  exact (not_le_of_gt less) (Int.le_of_dvd (abs_pos.mpr nonzero) da)

set_option maxHeartbeats 3500000 in

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2.H2 := by
  rintro h1 h2 R u T N hR hu hT hspace hexp htail ⟨x,hx,hzero⟩
  let a := sequence R u
  let K := N+3
  let base := K*T-2
  have large : N+3 ≤ K*T := Nat.le_mul_of_pos_right K hT
  have baseEq : base+2 = K*T := by dsimp [base]; omega
  have late (j : ℕ) : N ≤ base+j := by omega
  let S (j : ℕ) := a (base+j+T)-a (base+j)
  let C (j : ℕ) : ℤ := (a (base+j) : ℤ) - (K : ℤ)*S j
  have bound (j : ℕ) : S j ≤ 6*T := progression_slope_bound (late j) htail
  have lift (j k : ℕ) : a (base+j+k*T) = a (base+j)+k*S j :=
    A262922.affine_of_second_differences htail (late j) k
  have per (j : ℕ) : S (j+T) = S j := by
    have e := htail (base+j) (late j)
    change a (base+j+2*T)+a (base+j) = 2*a (base+j+T) at e
    dsimp only [S]
    rw [show base+(j+T)=base+j+T by omega, show base+j+T+T=base+j+2*T by omega]
    omega
  have flatpos (j : ℕ) (h : S j = 0) : 0 < C j := by
    simpa [C,h,a] using (show (0 : ℤ) < (a (base+j) : ℕ) by exact_mod_cast positive hu R (base+j))
  have edge (j : ℕ) :
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j))) := by
    apply signed_affine_edge (a:=a (base+j)) (c:=a (base+(j+1))) (K:=K)
      (positive hu R _) (positive hu R _) (by omega) hT
    intro k
    rw [← lift j k, ← lift (j+1) k]
    rw [show base+(j+1)+k*T=base+j+k*T+1 by omega,
      show K*T+j+k*T=base+j+k*T+2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  have zeroSeed : ∃ j : Fin T, S (j.val+1) = 0 := by
    have step := A262922.affine_of_second_differences htail hx
    have zlift (k : ℕ) : a (x+k*T) = a x := by simpa [a,hzero] using step k
    have zz : S (x+2) = 0 := by
      dsimp only [S]
      rw [show base+(x+2)=x+K*T by omega, show x+K*T+T=x+(K+1)*T by ring,
        zlift (K+1),zlift K,Nat.sub_self]
    have rp (i k : ℕ) : S (i+k*T)=S i := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]
    let r := (x+1)%T
    refine ⟨⟨r,Nat.mod_lt _ hT⟩,?_⟩
    change S (r+1) = 0
    have dec := Nat.mod_add_div (x+1) T
    have atx : r+1+((x+1)/T)*T=x+2 := by dsimp [r]; rw [Nat.mul_comm ((x+1)/T) T]; omega
    rw [← rp (r+1) ((x+1)/T),atx,zz]
  have drift (j : ℕ) : C (j+T)=C j+S j := by
    have e := lift j 1
    simp only [one_mul] at e
    dsimp only [C]
    rw [show base+(j+T)=base+j+T by omega,per,e]
    push_cast
    ring
  obtain ⟨jflat,hflat⟩ := zeroSeed
  obtain ⟨allEnergy,nz,energy,high⟩ := origin_constraints hR hT C S bound per drift
    ⟨jflat.val+1,hflat,flatpos _ hflat⟩ edge
  let v := C 1
  let n := S 1
  let o : ℕ := if v = -1 ∨ v = 1 then 0 else 1
  have seed : (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) ∧ o*T ≤ n := by
    rcases edge 0 with ⟨hz,_⟩ | ⟨_,g,hg,hw,ops⟩
    · simp only [Nat.cast_zero,mul_zero] at hz
      exact False.elim (nz ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hT.ne')))
    · have ge := hw 0
      simp only [zero_mul,add_zero,Nat.cast_zero,Int.gcd_zero_right] at ge
      subst g
      rcases ops with ⟨one,hs,hc⟩ | ⟨_,_,hc⟩
      · have vs := ordinary_seed (a:=C 0) (v:=v) hg (Or.inl ⟨one,by simpa [v] using hc⟩)
        refine ⟨vs,?_⟩
        dsimp only [o,n]
        split <;> simp [hs]
      · have vs := ordinary_seed (R:=0) (a:=C 0) (v:=v) hg (Or.inr hc)
        have ids : v = -1 ∨ v = 1 := by norm_num at vs; tauto
        exact ⟨ids.imp_right Or.inl,by simp [o,ids]⟩
  let P (i : ℕ) := 0 < i ∧ C i*T = (S i:ℤ)*i
  have existsP : ∃ i, P i := by
    by_contra h
    have pos (m : ℕ) (hm : 2 ≤ m) : 0 < S m := by
      induction m, hm using Nat.le_induction with
      | base =>
        rcases edge 1 with ⟨he,_⟩ | ⟨_,g,_,hw,ops⟩
        · exact (h ⟨1,by decide,he⟩).elim
        have one : g = 1 := by simpa using (hw 0).symm
        rcases ops with ⟨_,hs,_⟩ | ⟨hg,_⟩
        · change 0 < S (1+1)
          rw [hs]
          exact Nat.add_pos_right _ hT
        · omega
      | succ m hm ih =>
        rcases edge m with ⟨he,_⟩ | ⟨_,g,_,_,ops⟩
        · exact (h ⟨m,by omega,he⟩).elim
        rcases ops with ⟨_,hs,_⟩ | ⟨_,hs,_⟩
        · omega
        · exact Nat.pos_of_mul_pos_right (hs.symm ▸ ih : 0 < S (m+1)*g)
    have := pos (jflat.val+1+T) (by omega)
    rw [per,hflat] at this
    omega
  let J := Nat.find existsP
  obtain ⟨jp,hit⟩ := (show P J from Nat.find_spec existsP)
  have ordinary (i : ℕ) (ip : 0 < i) (lt : i < J) :
      let g := (C i).gcd (i:ℤ)
      if g=1 then C (i+1) = C i+i+R ∧ S (i+1) = S i+T
      else C (i+1)*(g:ℤ) = C i ∧ S (i+1)*g = S i := by
    rcases edge i with ⟨eq,_⟩ | ⟨_,g,_,hw,ops⟩
    · exact (Nat.find_min existsP lt ⟨ip,eq⟩).elim
    have eq := hw 0
    simp only [zero_mul,add_zero] at eq
    dsimp only
    rw [eq]
    rcases ops with ⟨hg,hs,hc⟩ | ⟨hg,hs,hc⟩
    · rw [if_pos hg]; exact ⟨hc,hs⟩
    · rw [if_neg (by omega : g ≠ 1)]; exact ⟨hc,hs⟩
  have tp : (0:ℤ) < T := by exact_mod_cast hT
  have jb : (0:ℤ) < J := by exact_mod_cast jp
  by_cases early : J < 18
  · have sp : 0 < S J := by
      by_contra! bad
      have z : S J = 0 := by omega
      have pos := flatpos J z
      rw [z,Nat.cast_zero,zero_mul] at hit
      exact (mul_pos pos tp).ne' hit
    have cp : 0 < C J := pos_of_mul_pos_left
      (hit.symm ▸ (mul_pos (by exact_mod_cast sp : (0:ℤ) < S J) jb) : 0 < C J*T) tp.le
    have upper : C J ≤ 6*(J:ℤ) := by
      apply le_of_mul_le_mul_right _ tp
      rw [hit]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (S J:ℤ) ≤ 6*T by exact_mod_cast bound J) jb.le]
    have small : R ≤ 107 := by
      have e := allEnergy J
      by_contra! big
      have prod := mul_le_mul_of_nonneg_left (show (6:ℤ)*J ≤ R-6 by omega)
        (show 0 ≤ (S J:ℤ) by positivity)
      have minC := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ C J by omega) tp.le
      nlinarith only [prod,minC,hit,e]
    let s (i : ℕ) := (S i:ℚ)/T
    have law := normalized_walk (R:=R) hT C S edge
    have eq : (C J:ℚ) = s J * J := by
      dsimp only [s]
      rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast hT.ne' : (T:ℚ) ≠ 0)]
      exact_mod_cast hit
    have eq' : (C J:ℚ)/J = s J :=
      (div_eq_iff (by exact_mod_cast jp.ne' : (J:ℚ) ≠ 0)).mpr eq
    have step := law J jp
    dsimp only at step
    rw [if_pos eq] at step
    obtain ⟨m,_,hm⟩ := h1 R J (C J) hR small jp early cp upper C s
      (by rw [eq']; exact step.1) step.2 (fun i hi => law i (by omega)) T
    exact (not_le_of_gt hm) (normalized_cap hT)
  have first := ordinary 1 (by decide) (by omega)
  simp at first
  have initial : C 2 = R ∨ C 2 = (R:ℤ)+2 ∨ C 2 = 2*(R:ℤ) ∨ C 2 = 2*(R:ℤ)+2 := by
    have h := seed.1
    dsimp only [v] at h
    omega
  let W (i : ℕ) := ((S i:ℤ)*J)/(T:ℤ)
  have scale (i : ℕ) (il : 2 ≤ i) (iu : i ≤ J) : W i*T = (S i:ℤ)*J := by
    induction iu using Nat.decreasingInduction with
    | self =>
      dsimp only [W]
      rw [← hit,Int.mul_ediv_cancel _ tp.ne']
    | of_succ i lt ih =>
      have next := ih (by omega)
      apply Int.ediv_mul_cancel
      have op := ordinary i (by omega) lt
      dsimp only at op
      split at op
      · refine ⟨W (i+1) - (J:ℤ), ?_⟩
        rw [op.2,Nat.cast_add] at next
        linear_combination -next
      · refine ⟨W (i+1) * ((C i).gcd (i:ℤ):ℤ), ?_⟩
        rw [← op.2, Nat.cast_mul]
        linear_combination -((C i).gcd (i:ℤ):ℤ) * next
  have init := scale 2 le_rfl (by omega)
  apply h2 R J hR (by omega) C W initial
  · exact mul_right_cancel₀ tp.ne' ((scale J (by omega) le_rfl).trans hit.symm)
  · intro i il lt
    have cur := scale i il (by omega)
    have next := scale (i+1) (by omega) lt
    have op := ordinary i (by omega) lt
    dsimp only at op ⊢
    split at op <;> rename_i cond
    · rw [if_pos cond]
      refine ⟨op.1, mul_right_cancel₀ tp.ne' ?_⟩
      rw [op.2,Nat.cast_add] at next
      linear_combination next - cur
    · rw [if_neg cond]
      refine ⟨op.1, mul_right_cancel₀ tp.ne' ?_⟩
      rw [← op.2,Nat.cast_mul] at cur
      linear_combination ((C i).gcd (i:ℤ):ℤ) * next - cur
  · apply le_of_mul_le_mul_right _ tp
    rw [init,mul_comm]
    exact mul_le_mul_of_nonneg_right (by omega) jb.le
  · apply le_of_mul_le_mul_right _ tp
    rw [init]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (S 2:ℤ) ≤ 6*T by exact_mod_cast bound 2) jb.le]
  · intro i il iu
    constructor
    · dsimp only [W]
      exact Int.ediv_nonneg (by positivity) tp.le
    · apply le_of_mul_le_mul_right _ tp
      rw [scale i il iu]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (S i:ℤ) ≤ 6*T by exact_mod_cast bound i) jb.le]
  · apply lt_of_mul_lt_mul_right _ tp.le
    rw [mul_assoc,init]
    have e := allEnergy 2
    push_cast at e
    nlinarith only [mul_lt_mul_of_pos_right e jb]

end OMA.R_oeis_a262922_R2_H2_R3
