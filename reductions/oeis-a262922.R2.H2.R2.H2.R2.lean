import OMAReductions.R_oeis_a262922_R2_H2_R2

-- Reduction oeis-a262922.R2.H2.R2.H2.R2 of step oeis-a262922.R2.H2.R2.H2
-- Credit: @bdharris26

/-!
The R2 route counts reset classes by proportionality. We prove that the period
is even, then count how much space these classes occupy, including the gap
across the block boundary. Two classes require T ≥ 2(R+3), three require
T ≥ 3(R+3). This separates the two-excursion case from longer cycles.

The parity argument adapts our #182333 to the catalogue's initial condition.
It applies to every nonnegative R and every positive seed.
-/

namespace OMA.R_oeis_a262922_R2_H2_R2_H2_R2

open OMA.S_oeis_a262922

private theorem pos {R u : ℕ} (hu : 0 < u) (i : ℕ) : 0 < sequence R u i := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem lanes {R u T N x : ℕ} (hu : 0 < u)
    (h : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hx : N ≤ x) :
    let a := sequence R u
    let s (i : ℕ) := a (i + T) - a i
    (∃ g, ∀ k, (a x + k * s x).gcd (x + 2 + k * T) = g) ∨
      (0 < s x ∧ s (x + 1) = 0 ∧ T * a x = s x * (x + 2)) := by
  let a := sequence R u
  let s (i : ℕ) := a (i + T) - a i
  have step (k : ℕ) :
      a (x + 1) + k * s (x + 1) =
        if (a x + k * s x).gcd (x + 2 + k * T) = 1
        then (a x + k * s x) + (x + 2 + k * T) + R
        else (a x + k * s x) / (a x + k * s x).gcd (x + 2 + k * T) := by
    have lane (z : ℕ) (hz : N ≤ z) : a (z + k * T) = a z + k * s z :=
      A262922.affine_of_second_differences h hz k
    rw [← lane x hx, ← lane (x + 1) (by omega),
      show x + 1 + k * T = x + k * T + 1 by omega,
      show x + 2 + k * T = x + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  exact A262922.affine_lane_gcd_or_reset (pos hu (x + 1)) (by omega) step

/-- At R = 0, a visit to 1 forces alternation. -/
private theorem alternating {u x : ℕ} (hx : sequence 0 u x = 1) (k : ℕ) :
    sequence 0 u (x+2*k) = 1 ∧ sequence 0 u (x+2*k+1) = x+2*k+3 := by
  have a : sequence 0 u (x+2*k) = 1 := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have step : sequence 0 u (x+2*k+1) = x+2*k+3 := by
        rw [OMA.S_oeis_a262922.sequence.eq_2, ih]
        simp
        omega
      rw [show x+2*(k+1)=x+2*k+1+1 by omega, OMA.S_oeis_a262922.sequence.eq_2, step]
      change (if (x+2*k+3).gcd (x+2*k+3) = 1 then _ else _) = 1
      simp only [Nat.gcd_self, if_neg (show x+2*k+3 ≠ 1 by omega), Nat.div_self (show 0 < x+2*k+3 by omega)]
  refine ⟨a, ?_⟩
  rw [OMA.S_oeis_a262922.sequence.eq_2, a]
  simp
  omega

set_option maxHeartbeats 800000 in
/-- An odd period forces an even input at an even index to be a reset.
Starting an addition from the least flat value then forces such a reset
in one or two steps, too soon for the required proportionality. -/
theorem even_period {R u T N : ℕ} (hu : 0 < u) (hT : 0 < T)
    (h : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) :
    Even T := by
  rcases Nat.even_or_odd T with he | ho
  · exact he
  exfalso
  let a := sequence R u
  let g (i : ℕ) := (a i).gcd (i + 2)
  let s (i : ℕ) := a (i + T) - a i
  have rule (i : ℕ) : a (i+1) = if g i = 1 then a i + (i+2) + R else a i / g i :=
    OMA.S_oeis_a262922.sequence.eq_2 R u i
  have div (i : ℕ) (hi : g i ≠ 1) : a (i+1) * g i = a i := by
    rw [rule, if_neg hi, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have fixed (i : ℕ) (hi : N ≤ i) (hn : ¬(0 < s i ∧ s (i+1) = 0)) :
      g (i+T) = g i := by
    rcases lanes hu h hi with ⟨d,hd⟩ | hr
    · have ha : a (i+T) = a i + 1 * s i := by
        simpa only [one_mul] using A262922.affine_of_second_differences h hi 1
      unfold g
      rw [ha, show i + T + 2 = i + 2 + 1 * T by omega, hd]
      simpa only [zero_mul, add_zero] using (hd 0).symm
    · exact (hn ⟨hr.1,hr.2.1⟩).elim
  have reset (i : ℕ) (hi : N ≤ i) (ei : 2 ∣ i) (ea : 2 ∣ a i) :
      0 < s i ∧ T * a i = s i * (i+2) := by
    rcases lanes hu h hi with ⟨d,hd⟩ | hr
    · have two : 2 ∣ d := by
        have e : (a i).gcd (i+2) = d := by simpa using hd 0
        rw [← e]
        exact Nat.dvd_gcd ea (by omega)
      have dd := Nat.gcd_dvd_right (a i + 1 * s i) (i + 2 + 1 * T)
      rw [hd 1] at dd
      have := two.trans dd
      obtain ⟨z,hz⟩ := ho
      omega
    · exact ⟨hr.1, hr.2.2⟩
  have nondec (i : ℕ) (hi : N ≤ i) : a i ≤ a (i+T) := by
    have e : a (i+T) = a i + s i := by
      simpa using A262922.affine_of_second_differences h hi 1
    omega
  -- With no flat class the gcd divides T at every index. Just after
  -- an odd multiple of T, two forced additions contradict parity.
  have flat : ∃ i ≥ N, a (i+T) = a i := by
    by_contra! nf
    have dvd (i : ℕ) (hi : N ≤ i) : g i ∣ T := by
      have fg := fixed i hi (by
        have := nondec (i+1) (by omega)
        have := nf (i+1) (by omega)
        unfold s
        omega)
      have d : g (i+T) ∣ i+T+2 := Nat.gcd_dvd_right _ _
      rw [fg] at d
      simpa only [show i+T+2-(i+2)=T by omega] using
        Nat.dvd_sub d (show g i ∣ i+2 from Nat.gcd_dvd_right _ _)
    let m := 2*N+3
    let i := T*m-1
    have big : m ≤ T*m := Nat.le_mul_of_pos_left _ hT
    have hi : N ≤ i := by dsimp [m,i] at *; omega
    have even : 2 ∣ i := by
      obtain ⟨z,hz⟩ := ho
      dsimp [i,m]
      rw [hz, Nat.add_mul, one_mul, mul_assoc]
      omega
    have first : g i = 1 := by
      have d := Nat.dvd_sub (show g i ∣ i+2 from Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_left (dvd i hi) m)
      rw [show i+2-T*m=1 by dsimp [i,m] at *; omega] at d
      exact Nat.dvd_one.mp d
    have second : g (i+1) = 1 := by
      have d := Nat.dvd_sub (show g (i+1) ∣ i+1+2 from Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_left (dvd (i+1) (by omega)) m)
      rw [show i+1+2-T*m=2 by dsimp [i,m] at *; omega] at d
      rcases (Nat.dvd_prime Nat.prime_two).mp d with h1|h2
      · exact h1
      · exact (ho.not_two_dvd_nat (h2 ▸ dvd (i+1) (by omega))).elim
    have odd : ¬2 ∣ a i := by
      intro ev
      have : 2 ∣ g i := Nat.dvd_gcd ev (by omega)
      omega
    have ev : 2 ∣ a (i+2) := by
      rw [rule (i+1), if_pos second, rule i, if_pos first]
      omega
    exact ho.not_two_dvd_nat ((show 2 ∣ g (i+2) from Nat.dvd_gcd ev (by omega)).trans
      (dvd (i+2) (by omega)))
  classical
  have existsMin : ∃ c, ∃ i ≥ N, a (i+T) = a i ∧ a i = c := by
    obtain ⟨i,hi,hf⟩ := flat
    exact ⟨_,i,hi,hf,rfl⟩
  obtain ⟨j,hj,fj,cj⟩ := Nat.find_spec existsMin
  have oddT : T % 2 = 1 := by obtain ⟨z,hz⟩ := ho; omega
  obtain ⟨x,hx,fx,cx,odd⟩ : ∃ x ≥ N, a (x+T) = a x ∧ a x = Nat.find existsMin ∧
      (x + R) % 2 = 1 := by
    by_cases hjr : (j + R) % 2 = 1
    · exact ⟨j,hj,fj,cj,hjr⟩
    · have hh : a (j+2*T) + a j = 2 * a (j+T) := h j hj
      rw [show j+2*T = j+T+T by omega] at hh
      exact ⟨j+T,by omega,by omega,by omega,by omega⟩
  have gx := fixed x hx (by simp [s,fx])
  have one : g x = 1 := by
    by_contra hn
    have e : a (x+1+T) = a (x+1) := by
      rw [show x+1+T=x+T+1 by omega, rule (x+T), rule x,
        if_neg (show g (x+T) ≠ 1 by rwa [gx]), if_neg hn, gx, fx]
    have mn := Nat.find_min' existsMin ⟨x+1,by omega,e,rfl⟩
    have gp : 0 < g x := Nat.gcd_pos_of_pos_right _ (by omega)
    have lt := Nat.div_lt_self (pos (R:=R) hu x) (show 1 < g x by omega)
    change a x / g x < a x at lt
    rw [rule x, if_neg hn] at mn
    omega
  have ac : ¬2 ∣ a x := by
    intro bad
    by_cases ex : 2 ∣ x
    · have : 2 ∣ g x := Nat.dvd_gcd bad (by omega)
      omega
    · have : 2 ∣ g (x+T) := Nat.dvd_gcd (fx.symm ▸ bad) (by omega)
      omega
  have v : a (x+1) = a x + (x+2) + R := by rw [rule,if_pos one]
  have w : a (x+1+T) = a (x+1) + T := by
    rw [show x+1+T=x+T+1 by omega, rule (x+T), if_pos (gx.trans one), fx, v]
    omega
  have ev : 2 ∣ a (x+1) := by omega
  by_cases ex : 2 ∣ x+1
  · have eq := (reset (x+1) (by omega) ex ev).2
    rw [show s (x+1) = T by unfold s; omega] at eq
    have := Nat.eq_of_mul_eq_mul_left hT eq
    have px : 0 < a x := pos hu x
    have r0 : R = 0 := by omega
    have ax : sequence 0 u x = 1 := by rw [← r0]; change a x = 1; omega
    obtain ⟨k,hk⟩ := ho
    have alt := (alternating ax k).2
    rw [← r0, show x+2*k+1=x+T by omega] at alt
    change a (x+T) = _ at alt
    omega
  have ev' : 2 ∣ a (x+2) := by
    by_cases h1 : g (x+1) = 1
    · rw [rule (x+1), if_pos h1]
      omega
    · rw [← div _ h1] at ev
      refine (Nat.prime_two.dvd_mul.mp ev).resolve_right fun hd => ?_
      have := hd.trans (Nat.gcd_dvd_right (a (x+1)) (x+1+2))
      omega
  obtain ⟨sp,eq⟩ := reset (x+2) (by omega) (by omega) ev'
  have g1 := fixed (x+1) (by omega) (fun e => sp.ne' e.2)
  by_cases h1 : g (x+1) = 1
  · have v2 := rule (x+1)
    have w2 := rule (x+1+T)
    rw [if_pos h1] at v2
    change a (x+2) = a (x+1) + (x+1+2) + R at v2
    rw [if_pos (g1.trans h1), w] at w2
    rw [show s (x+2) = 2*T by
      unfold s
      rw [show x+2+T=x+1+T+1 by omega, w2, v2]
      omega] at eq
    rw [mul_comm 2 T, mul_assoc] at eq
    have e := Nat.eq_of_mul_eq_mul_left hT eq
    -- This reset would leave the even constant 2, impossible for odd T.
    have two (i : ℕ) (hi : a i = 2 * (i+2)) : a (i+1) = 2 := by
      have gi : g i = i+2 := by unfold g; rw [hi,Nat.gcd_mul_left_left]
      rw [rule, if_neg (show g i ≠ 1 by omega), gi, hi, Nat.mul_div_cancel _ (by omega)]
    have r := two (x+2) e
    have r' := two (x+2+T) (by rw [show x+2+T=x+1+T+1 by omega,w2]; omega)
    rw [show x+2+T+1=x+3+T by omega] at r'
    have q : a (x+3+2*T) + a (x+3) = 2 * a (x+3+T) := h (x+3) (by omega)
    rw [show x+3+2*T=x+3+T+T by omega] at q
    change a (x+3) = 2 at r
    have sp' := (reset (x+3+T) (by omega) (by omega) (by omega)).1
    unfold s at sp'
    omega
  · have d := div _ h1
    have d' := div (x+1+T) (by rwa [g1])
    rw [g1,w,show x+1+T+1=x+2+T by omega] at d'
    have slope : s (x+2) * g (x+1) = T := by
      unfold s
      rw [Nat.sub_mul, d', d]
      omega
    have eq' := congrArg (· * g (x+1)) eq
    rw [mul_assoc, d, mul_right_comm (s (x+2)), slope] at eq'
    have e := Nat.eq_of_mul_eq_mul_left hT eq'
    apply h1
    unfold g
    rw [e,show x+2+2=x+1+2+1 by omega, Nat.gcd_self_add_left, Nat.gcd_one_left]

/-- The proportionality used to count reset classes really does force a
flat successor. A fixed gcd g would make x + 2 + g*T divide T*g. -/
theorem proportional_reset {R u T N x : ℕ} (hu : 0 < u) (hT : 0 < T)
    (h : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hx : N ≤ x)
    (px : sequence R u x < sequence R u (x + T) ∧
      T * sequence R u x = (sequence R u (x + T) - sequence R u x) * (x + 2)) :
    0 < sequence R u (x + T) - sequence R u x ∧
      sequence R u (x + 1 + T) - sequence R u (x + 1) = 0 := by
  let a := sequence R u
  let s (i : ℕ) := a (i + T) - a i
  rcases lanes hu h hx with ⟨g, hg⟩ | hr
  · have gp : 0 < g := (hg g) ▸ Nat.gcd_pos_of_pos_right _ (by omega)
    have he : T * a x = s x * (x + 2) := px.2
    have hd : x + 2 + g * T ∣ T * g := by
      conv_rhs => rw [← hg g, ← Nat.gcd_mul_left]
      apply Nat.dvd_gcd _ (dvd_mul_left _ _)
      exact ⟨s x, by rw [Nat.mul_add, he]; ring⟩
    have := Nat.le_of_dvd (Nat.mul_pos hT gp) hd
    rw [Nat.mul_comm T g] at this
    omega
  · exact ⟨hr.1, hr.2.1⟩

/-- Even when x and y are not consecutive, the next reset after x
occurs no later than y, so the spacing bound still applies. -/
theorem apart {R u T N x y : ℕ} (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (h : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hx : N ≤ x) (hxy : x < y)
    (px : sequence R u x < sequence R u (x + T) ∧
      T * sequence R u x = (sequence R u (x + T) - sequence R u x) * (x + 2))
    (py : sequence R u y < sequence R u (y + T) ∧
      T * sequence R u y = (sequence R u (y + T) - sequence R u y) * (y + 2)) :
    x + (R + 3) ≤ y := by
  let s (i : ℕ) := sequence R u (i + T) - sequence R u i
  let reset (i : ℕ) := 0 < s i ∧ s (i + 1) = 0
  have rx : reset x := proportional_reset hu hT h hx px
  have ry : reset y := proportional_reset hu hT h (hx.trans hxy.le) py
  classical
  have hex : ∃ z, x < z ∧ reset z := ⟨y, hxy, ry⟩
  obtain ⟨hxz, rz⟩ := Nat.find_spec hex
  have hzy : Nat.find hex ≤ y := Nat.find_min' hex ⟨hxy, ry⟩
  have gap := A262922.quasiperiodic_reset_spacing (show 3 ≤ R by omega)
    hu hT hx hxz h rx rz (fun i hi hi' ri => hi'.not_ge (Nat.find_min' hex ⟨hi, ri⟩))
  omega

section

variable {P : ℕ → Prop} {T L : ℕ}

private theorem late_rep (step : ∀ x, P x → P (x + T)) {x k : ℕ}
    (px : P x) (hk : x / T ≤ k) : P (x % T + T * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
  induction d with
  | zero => simpa using px
  | succ d ih => simpa only [Nat.mul_succ, Nat.add_assoc] using step _ ih

/-- Put the two residues in a common late block. Both the gap inside
the block and the gap across its boundary are at least L. -/
private theorem cyclic_gaps (hT : 0 < T) (step : ∀ x, P x → P (x + T))
    (gap : ∀ x y, P x → P y → x < y → x + L ≤ y) {x y : ℕ}
    (px : P x) (py : P y) (ne : x % T ≠ y % T) :
    (x % T + L ≤ y % T ∧ y % T + L ≤ x % T + T) ∨
    (y % T + L ≤ x % T ∧ x % T + L ≤ y % T + T) := by
  let k := x / T + y / T
  have a := late_rep step (k := k) px (Nat.le_add_right _ _)
  have b := late_rep step (k := k) py (Nat.le_add_left _ _)
  have xt := Nat.mod_lt x hT
  have yt := Nat.mod_lt y hT
  have ab := gap _ _ a (step _ b) (by omega)
  have ba := gap _ _ b (step _ a) (by omega)
  rcases lt_or_gt_of_ne ne with h | h
  · have := gap _ _ a b (by omega)
    omega
  · have := gap _ _ b a (by omega)
    omega

theorem pack_two (hT : 0 < T) (step : ∀ x, P x → P (x + T))
    (gap : ∀ x y, P x → P y → x < y → x + L ≤ y) {x y : ℕ}
    (px : P x) (py : P y) (ne : x % T ≠ y % T) : 2 * L ≤ T := by
  have := cyclic_gaps hT step gap px py ne
  omega

theorem pack_three (hT : 0 < T) (step : ∀ x, P x → P (x + T))
    (gap : ∀ x y, P x → P y → x < y → x + L ≤ y) {x y z : ℕ}
    (px : P x) (py : P y) (pz : P z)
    (xy : x % T ≠ y % T) (xz : x % T ≠ z % T) (yz : y % T ≠ z % T) : 3 * L ≤ T := by
  have ab := cyclic_gaps hT step gap px py xy
  have ac := cyclic_gaps hT step gap px pz xz
  have bc := cyclic_gaps hT step gap py pz yz
  omega

end

/-- Two reset residues. Every reset must belong to one of these two classes. -/
def H1 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → Even T → 2 * (R + 3) ≤ T → 2 ^ R ≤ 24576 * T →
    let a := sequence R u
    let reset (i : ℕ) := N ≤ i ∧ a i < a (i+T) ∧ T * a i = (a (i+T) - a i) * (i+2)
    (∀ n ≥ N, a (n+2*T) + a n = 2 * a (n+T)) →
    (∃ n ≥ N, a (n+T) = a n) →
    (∀ i j, reset i → reset j → i < j → i + (R + 3) ≤ j) →
    ∀ x y, reset x → reset y → x % T ≠ y % T →
      (∀ z, reset z → z % T = x % T ∨ z % T = y % T) → False

/-- At least three distinct reset residues in the period. -/
def H2 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → Even T → 3 * (R + 3) ≤ T → 2 ^ R ≤ 24576 * T →
    let a := sequence R u
    let reset (i : ℕ) := N ≤ i ∧ a i < a (i+T) ∧ T * a i = (a (i+T) - a i) * (i+2)
    (∀ n ≥ N, a (n+2*T) + a n = 2 * a (n+T)) →
    (∃ n ≥ N, a (n+T) = a n) →
    (∀ i j, reset i → reset j → i < j → i + (R + 3) ≤ j) →
    ∀ x y z, reset x → reset y → reset z →
      x % T ≠ y % T → x % T ≠ z % T → y % T ≠ z % T → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H2_R2.H2 := by
  intro h₂ h₃ R u T N hR hu hT _ he h flat many
  obtain ⟨x,y,hx,hy,xy,ax,bx,ay,by'⟩ := many
  let a := sequence R u
  let reset (i : ℕ) := N ≤ i ∧ a i < a (i+T) ∧ T * a i = (a (i+T) - a i) * (i+2)
  have px : reset x := ⟨hx,ax,bx⟩
  have py : reset y := ⟨hy,ay,by'⟩
  have ev := even_period hu hT h
  have gap (i j) (pi : reset i) (pj : reset j) (lt : i < j) : i + (R+3) ≤ j :=
    apart hR hu hT h pi.1 lt pi.2 pj.2
  have step (i) (pi : reset i) : reset (i+T) := by
    obtain ⟨hi,lt,eq⟩ := pi
    have q : a (i+2*T) + a i = 2 * a (i+T) := h i hi
    rw [show i+2*T=i+T+T by omega] at q
    refine ⟨by omega,by omega,?_⟩
    rw [show a (i+T+T) - a (i+T) = a (i+T) - a i by omega,
      show i+T+2=i+2+T by omega, Nat.mul_add (a (i+T) - a i), ← eq, Nat.sub_mul, Nat.mul_comm T (a i),
      Nat.mul_comm T (a (i+T))]
    exact (Nat.add_sub_of_le (Nat.mul_le_mul_right T lt.le)).symm
  by_cases two : ∀ z, reset z → z % T = x % T ∨ z % T = y % T
  · exact h₂ R u T N hR hu hT ev (pack_two hT step gap px py xy) he h flat gap x y px py xy two
  · push Not at two
    obtain ⟨z,pz,zx,zy⟩ := two
    exact h₃ R u T N hR hu hT ev (pack_three hT step gap px py pz xy zx.symm zy.symm)
      he h flat gap x y z px py pz xy zx.symm zy.symm

end OMA.R_oeis_a262922_R2_H2_R2_H2_R2
