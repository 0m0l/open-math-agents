import OMAReductions.R_oeis_a391205_R1_H2_R1

/-!
A391205. Credit: @William7743 with Codex.
Source: https://oeis.org/A391205
Uses the block expansion of @KeyJayY (parent reduction, PR #112827)
and the digit membership lemma of @ellisjr.

For q = 10^j we keep the carry from the linear to the quadratic block.
When t < 10q, a witness in the quadratic block is robust if it stays
a seven even at the largest possible carry, without crossing a decade.
After twelve rounds the only endings are 0000013 and a suffix of six threes.
The former is excluded directly, the latter by a seven-state invariant.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H2_R1

open OMA.R_oeis_a391205_R1

theorem expand (q t k : ℕ) : ∃ z : ℕ,
    (2+q*t)^k = 2^k + q*(k*2^(k-1)*t +
       q*(k.choose 2*2^(k-2)*t^2 + q*z)) := by
  match k with
  | 0 => exact ⟨0, by simp⟩
  | 1 => exact ⟨0, by simp [Nat.choose]⟩
  | n+2 =>
    induction n with
    | zero => exact ⟨0, by norm_num [Nat.choose]; ring⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(2+q*t)*z + (n+2).choose 2*2^n*t^3, ?_⟩
      rw [pow_succ, hz, Nat.choose_succ_succ (n+2) 1, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ]
      ring

theorem digit_eq {x y i : ℕ} (h : x ≡ y [MOD 10^i*10]) :
    x/10^i%10 = y/10^i%10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) h

theorem carry {j t : ℕ} (hj : 6 ≤ j)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k)) :
    ∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j →
      (k.choose 2*2^(k-2)*t^2 + k*2^(k-1)*t/10^j)/10^i%10 ≠ 7 := by
  intro k hk i hi hit
  have hq : 0 < (10:ℕ)^j := by positivity
  have small : 2^k < (10:ℕ)^j :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      (lt_of_lt_of_le (by decide : 2^14 < (10:ℕ)^6)
        (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨z,hz⟩ := expand (10^j) t k
  apply miss
  refine ⟨k,hk,mem7 ((j+j)+i) _ ?_⟩
  rw [pow_add, ← Nat.div_div_eq_div_mul, pow_add, ← Nat.div_div_eq_div_mul,
    hz, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt small, zero_add,
    Nat.add_mul_div_left _ _ hq]
  refine Eq.trans (digit_eq ?_) hit
  have hd : 10^i*10 ∣ (10:ℕ)^j := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  rw [← add_assoc, add_comm (_ / _)]
  exact (dvd_mul_of_dvd_left hd z).modEq_zero_nat.add_left _ |>.trans (by rw [add_zero])

theorem scale {a n p x : ℕ} (ha : 0 < a) (hp : 8*a < p)
    (rep : 24*x+8 = n*p) : a*x/p = (a*n-1)/24 := by
  have pp : 0 < p := by omega
  have an : 0 < a*n := Nat.mul_pos ha (by by_contra! v; have : n = 0 := (by omega); simp [this] at rep)
  have key : 24*(a*x)+8*a = a*n*p := by
    calc
      _ = a*(24*x+8) := by ring
      _ = _ := by rw [rep]; ring
  let u := (a*n-1)/24
  have low : 24*u+1 ≤ a*n := by unfold u; omega
  have high : a*n ≤ 24*(u+1) := by unfold u; omega
  have l := Nat.mul_le_mul_right p low
  have h := Nat.mul_le_mul_right p high
  rw [add_mul,mul_assoc,one_mul] at l
  rw [mul_assoc 24] at h
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pp).mpr (by change a*x < (u+1)*p; omega))
  · exact (Nat.le_div_iff_mul_le pp).mpr (by change u*p ≤ a*x; omega)

theorem square {i j t n : ℕ} (hi : 12 ≤ i)
    (ht : t < 10*10^j) (hn : n = 5 ∨ n = 125)
    (rep : 24*(t%(10^i*10))+8 = n*10^i) :
    (t^2 + 4*t/10^j)/10^i%10 = 7 := by
  have rem : 10^i%5760 = 640 := by
    clear rep
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      rw [pow_succ, ← Nat.mod_mul_mod, ih]
  let p := 10^i
  let x := t%(p*10)
  let c := 4*t/10^j
  have small : c < 40 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have big : 10^12 ≤ p := Nat.pow_le_pow_right (by decide) hi
  have pp : 0 < p := by omega
  let r := p/5760
  have pr : p = 640+5760*r := by
    change p%5760 = 640 at rem
    exact (Nat.mod_add_div p 5760).symm.trans (by rw [rem])
  obtain ⟨s,hs⟩ : ∃ s : ℕ, n^2*p = 5760*s + 16*n + 4400 := by
    rcases hn with rfl | rfl
    · exact ⟨25*r+2, by rw [pr]; ring⟩
    · exact ⟨15625*r+1735, by rw [pr]; ring⟩
  have eq : 576*x^2 = 5760*s*p + 4400*p + 64 := by
    change 24*x+8 = n*p at rep
    have e := congrArg (fun z : ℕ => z^2) rep
    nlinarith only [e,congrArg (fun z : ℕ => z*p) hs,rep]
  have hh : t ≡ x [MOD 10^i*10] := (Nat.mod_modEq _ _).symm
  refine (digit_eq ((hh.pow 2).add_right c)).trans ?_
  have dv : (x^2+c)/p = 10*s+7 := by
    rw [mul_assoc] at eq
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul pp).mpr
      rw [Nat.succ_eq_add_one,add_mul,add_mul,mul_assoc]
      linarith only [eq,small,big]
    · apply (Nat.le_div_iff_mul_le pp).mpr
      rw [add_mul,mul_assoc]
      linarith only [eq,small,big]
  change (x^2+c)/p%10 = 7
  rw [dv,Nat.mul_add_mod]

theorem thirteen {j t : ℕ} (hj : 12 < j) (ht : t < 10*10^j)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k))
    (tail : t%10000000 = 13) : False := by
  have hm : t ≡ 13 [MOD 10000000] := tail
  have hp : 0 < (10:ℕ)^j := by positivity
  by_cases low : t < 5*10^j
  · apply carry (by omega : 6 ≤ j) miss 9 (by decide) 5 (by omega)
    have hh := hm.of_dvd (show 10^5*10 ∣ 10000000 by decide)
    refine (digit_eq (((hh.pow 2).mul_left (4608:ℕ)).add_right (2304*t/10^j))).trans ?_
    have h : 2304*t/10^j < 11520 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    change (778752 + 2304*t/10^j)/100000%10 = 7
    have hn : 0 ≤ 2304*t/10^j := Nat.zero_le _
    omega
  · apply carry (by omega : 6 ≤ j) miss 13 (by decide) 6 (by omega)
    refine (digit_eq (i := 6) (((hm.pow 2).mul_left (159744:ℕ)).add_right (53248*t/10^j))).trans ?_
    have h : 53248*t/10^j < 532480 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have h' : 266240 ≤ 53248*t/10^j := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    change (26996736 + 53248*t/10^j)/1000000%10 = 7
    omega

theorem scale_bound {i k : ℕ} (hi : 12 ≤ i) (hk : k ≤ 14) :
    8*(k*2^(k-1)) < (10:ℕ)^i := by
  have h : ∀ a : Fin 15, 8*(a.val*2^(a.val-1)) < (10:ℕ)^12 := by decide +kernel
  exact lt_of_lt_of_le (h ⟨k,by omega⟩) (Nat.pow_le_pow_right (by decide) hi)

set_option maxHeartbeats 1800000 in
/-- One more decimal digit changes the numerator v to v+24d.
The linear tests force a multiple of ten, except at 5 and 125.
Both exceptions force a seven in the square. -/
theorem persist {j t : ℕ} (hj : 12 < j) (ht : t < 10*10^j)
    (linear : ∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k))
    (base : ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ), 24*(t%10^12)+8 = v*10^12) :
    ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ), 24*(t%10^j)+8 = v*10^j := by
  have check : ∀ v ∈ ([2,5,8,11,14,20,23] : List ℕ), ∀ d : Fin 10,
      let n := v + 24*d.val
      (∃ u ∈ ([2,5,8,11,14,20,23] : List ℕ), n = u*10) ∨
      (n = 5 ∨ n = 125) ∨
      ∃ h : Fin 14, ((h.val+1)*2^h.val*n-1)/24%10 = 7 := by decide +kernel
  suffices ∀ i, 12 ≤ i → i ≤ j →
      ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ), 24*(t%10^i)+8 = v*10^i from
    this j (by omega) le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => base
  | succ i hi ih =>
    intro ij
    obtain ⟨v,hv,ev⟩ := ih (Nat.le_trans (Nat.le_succ i) ij)
    let d : Fin 10 := ⟨t/10^i%10,Nat.mod_lt _ (by decide)⟩
    let n := v+24*d.val
    have rep : 24*(t%(10^i*10))+8 = n*10^i := by
      rw [Nat.mod_mul]
      change 24*(t%10^i + 10^i*d.val)+8 = (v + 24*d.val)*10^i
      rw [add_mul, ← ev]
      ring
    rcases check v hv d with ⟨u,hu,eq⟩ | ex | ⟨h,e⟩
    · refine ⟨u,hu,?_⟩
      change n = u*10 at eq
      rw [pow_succ,rep,eq]
      ring
    · exfalso
      apply carry (Nat.le_trans (by decide : 6 ≤ 12) hj.le) miss 2 (by decide) i ij
      change (1*t^2+4*t/10^j)/10^i%10 = 7
      rw [one_mul]
      exact square hi ht ex rep
    · exfalso
      let a := (h.val+1)*2^h.val
      have hm : t ≡ t%(10^i*10) [MOD 10^i*10] := (Nat.mod_modEq _ _).symm
      apply linear (h.val+1) h.isLt i ij
      rw [Nat.add_sub_cancel]
      refine (digit_eq (hm.mul_left a)).trans ?_
      have bound : 8*a < 10^i := scale_bound hi (k := h.val+1) h.isLt
      rw [scale (by unfold a; positivity) bound rep]
      exact e

set_option maxHeartbeats 3000000 in
theorem terminal {j t : ℕ} (hj : 12 < j) (ht : t < 10*10^j)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k))
    (tail : t%1000000 = 333333)
    (last : ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ), 24*(t%10^j)+8 = v*10^j) : False := by
  have check : ∀ v ∈ ([2,5,8,11,14,20,23] : List ℕ), ∀ d : Fin 10,
      ∃ h : Fin 14, ∃ i : Fin 6, let k := h.val+1
        (k.choose 2*2^(k-2)*333333^2 + (k*2^(k-1)*(v+24*d.val)-1)/24)/10^i.val%10 = 7 := by
    decide +kernel
  obtain ⟨v,hv,ev⟩ := last
  let d : Fin 10 := ⟨t/10^j,(Nat.div_lt_iff_lt_mul (by positivity)).mpr ht⟩
  have rep : 24*t+8 = (v+24*d.val)*10^j := by
    rw [add_mul, ← ev]
    have h : t%10^j + 10^j*d.val = t := Nat.mod_add_div _ _
    rw [mul_assoc 24, mul_comm d.val]
    omega
  obtain ⟨h,i,test⟩ := check v hv d
  let k := h.val+1
  have hk : k ≤ 14 := by unfold k; omega
  apply carry (by omega : 6 ≤ j) miss k hk i.val (by omega)
  have hd : 10^i.val*10 ∣ (1000000:ℕ) := by
    rw [← pow_succ]; exact pow_dvd_pow 10 (show i.val+1 ≤ 6 from i.isLt)
  have hm : t ≡ 333333 [MOD 1000000] := tail
  have bound := scale_bound (i := j) (by omega) hk
  rw [scale (by unfold k; positivity) bound rep]
  exact (digit_eq ((((hm.of_dvd hd).pow 2).mul_left (k.choose 2*2^(k-2))).add_right _)).trans test

theorem robust {p v w c a : ℕ} (eq : v % (p*10) = w)
    (hc : c < 10*a) (lo : 7*p ≤ w) (hi : w + 10*a ≤ 8*p) :
    (v+c)/p%10 = 7 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_add_mod, eq,
    Nat.mod_eq_of_lt (show w+c < p*10 by omega)]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- At level i the path is forced by t modulo 10^i.
If j ends here, test all ten possible quotients by the exact powers.
Otherwise use the carry bound to remove branches independently of j. -/
theorem sieve {j t : ℕ} (hj : 6 ≤ j) (unit : ¬ 10 ∣ t) (ht : t < 10*10^j)
    (linear : ∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k))
    (steps : List Unit) (i r : ℕ) (hi : i < j) (hr : t%10^i = r)
    (len : 12 = i + steps.length) :
    let visit := fun (_ : Unit) (next : ℕ → ℕ → Bool) (i r : ℕ) =>
      let p := 10^i
      (List.range 10).all fun d =>
        let x := r + p*d
        x == 0 ||
        (List.range 14).any (fun h =>
          let k := h+1
          let a := k*2^(k-1)
          let b := k.choose 2*2^(k-2)
          let w := b*x^2 % (p*10)
          a*x/p%10 == 7 || (decide (7*p ≤ w) && decide (w + 10*a ≤ 8*p))) ||
        ((decide (i+1 < 6) || (List.range 10).all fun u =>
          let q := p*10
          let m := 2+q*(x+q*u)
          (List.range 6).any fun h => (List.range 30).any fun e =>
            m^(h+2)/10^(2*(i+1)+e)%10 == 7) && next (i+1) x)
    let leaf := fun (_ r : ℕ) => r%10000000 == 13 ||
      (r%1000000 == 333333 && [2,5,8,11,14,20,23].any fun v => 24*r+8 == v*10^12)
    steps.foldr visit leaf i r = true → 12 < j ∧ (t%10000000 = 13 ∨
      (t%1000000 = 333333 ∧ ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ),
        24*(t%10^12)+8 = v*10^12)) := by
  intro visit leaf
  induction steps generalizing i r with
  | nil =>
    intro cert
    have hs : 12 = i := by simpa using len
    subst i
    subst r
    refine ⟨hi, ?_⟩
    rcases Bool.or_eq_true_iff.mp cert with h | h
    · left
      rw [← Nat.mod_mod_of_dvd t (by decide : 10000000 ∣ 10^12)]
      exact eq_of_beq h
    obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,hv,e⟩ := List.any_eq_true.mp h
    refine Or.inr ⟨?_,v,hv,eq_of_beq e⟩
    rw [← Nat.mod_mod_of_dvd t (by decide : 1000000 ∣ 10^12)]
    exact eq_of_beq s
  | cons b bs ih =>
    intro cert
    let p := 10^i
    let d := t/p%10
    let x := r+p*d
    have ex : t%(p*10) = x := by
      rw [Nat.mod_mul]
      exact congrArg (· + p*d) hr
    have hm : t ≡ x [MOD 10^i*10] := by
      change t%(p*10) = x%(p*10)
      rw [← ex,Nat.mod_mod]
    rw [List.foldr_cons] at cert
    have pass := List.all_eq_true.mp cert d (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rcases Bool.or_eq_true_iff.mp pass with prune | keep
    · exfalso
      rcases Bool.or_eq_true_iff.mp prune with zero | hit
      · have hx : x = 0 := eq_of_beq zero
        exact unit (dvd_trans (dvd_mul_left 10 p) (Nat.dvd_of_mod_eq_zero (ex.trans hx)))
      obtain ⟨h,hh,hit⟩ := List.any_eq_true.mp hit
      let k := h+1
      let a := k*2^(k-1)
      let b := k.choose 2*2^(k-2)
      have hk : k ≤ 14 := List.mem_range.mp hh
      rcases Bool.or_eq_true_iff.mp hit with lin | quad
      · exact linear k hk i hi ((digit_eq (hm.mul_left a)).trans (eq_of_beq lin))
      obtain ⟨lo,up⟩ := Bool.and_eq_true_iff.mp quad
      have bound : a*t/10^j < 10*a := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        have ha : 0 < a := by unfold a k; positivity
        exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left ht ha) (by ring)
      apply carry hj miss k hk i hi
      refine Eq.trans (digit_eq (((hm.pow 2).mul_left b).add_right (a*t/10^j))) ?_
      exact robust (p := p) rfl bound
        (of_decide_eq_true lo) (of_decide_eq_true up)
    obtain ⟨exactTest,tail⟩ := Bool.and_eq_true_iff.mp keep
    by_cases stop : i+1 = j
    · exfalso
      subst j
      rcases Bool.or_eq_true_iff.mp exactTest with early | test
      · exact (not_lt.mpr hj) (of_decide_eq_true early)
      let q := p*10
      have eq : 10^(i+1) = q := pow_succ 10 i
      have hu : t/q < 10 := by
        rw [← eq]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr ht
      have all := List.all_eq_true.mp test (t/q) (List.mem_range.mpr hu)
      obtain ⟨h,hh,f⟩ := List.any_eq_true.mp all
      obtain ⟨e,_,z⟩ := List.any_eq_true.mp f
      have cap := List.mem_range.mp hh
      have rep : t = x+q*(t/q) := by
        rw [← ex]
        exact (Nat.mod_add_div t q).symm
      apply miss
      refine ⟨h+2,by omega,mem7 (2*(i+1)+e) _ ?_⟩
      rw [eq]
      conv_lhs => arg 1; arg 1; arg 1; arg 2; arg 2; rw [rep]
      exact eq_of_beq z
    · simp only [List.length_cons] at len
      exact ih (i+1) x (by omega) (by rw [pow_succ]; exact ex) (by omega) tail

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem screen {j t : ℕ} (hj : 6 ≤ j) (unit : ¬ 10 ∣ t) (ht : t < 10*10^j)
    (linear : ∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7) :
    (¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k)) →
    12 < j ∧ (t%10000000 = 13 ∨
      (t%1000000 = 333333 ∧ ∃ v ∈ ([2,5,8,11,14,20,23] : List ℕ),
        24*(t%10^12)+8 = v*10^12)) := by
  intro miss
  apply sieve hj unit ht linear miss (List.replicate 12 ()) 0 0 (by omega) (Nat.mod_one _) (by decide)
  decide +kernel

/-- The first fourteen positive powers suffice throughout t < 10q. -/
theorem gap {j t : ℕ} (hj : 6 ≤ j) (unit : ¬ 10 ∣ t) (ht : t < 10*10^j) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^j*t)^k) := by
  by_contra miss
  have linear : ∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7 := by
    intro k hk i hi hit
    have hq : 0 < (10:ℕ)^j := by positivity
    have small : 2^k < (10:ℕ)^j :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
        (lt_of_lt_of_le (by decide : 2^14 < (10:ℕ)^6)
          (Nat.pow_le_pow_right (by decide) hj))
    obtain ⟨z,hz⟩ := expand (10^j) t k
    apply miss
    refine ⟨k,hk,mem7 (j+i) _ ?_⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      hz, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt small, zero_add]
    refine Eq.trans (digit_eq ?_) hit
    have hd : 10^i*10 ∣ (10:ℕ)^j := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
    exact (dvd_mul_of_dvd_left hd _).modEq_zero_nat.add_left _ |>.trans (by rw [add_zero])
  obtain ⟨big,last⟩ := screen hj unit ht linear miss
  rcases last with tail | ⟨tail,base⟩
  · exact thirteen big ht miss tail
  · exact terminal big ht miss tail (persist big ht linear miss base)

/-- Two blocks of t. A witness is only needed above the three blocks already tested. -/
def H1 : Prop := ∀ j t : ℕ, 6 ≤ j → ¬ 10 ∣ t → 10*10^j ≤ t → t < 10^(2*j) →
    (∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7) →
    (∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j →
      (k.choose 2*2^(k-2)*t^2 + k*2^(k-1)*t/10^j)/10^i%10 ≠ 7) →
    ∃ k : ℕ, k ≤ 14 ∧ ∃ i : ℕ, (2+10^j*t)^k/10^(3*j+i)%10 = 7

/-- At least three blocks of t, with the same exact carry condition. -/
def H2 : Prop := ∀ j t : ℕ, 6 ≤ j → ¬ 10 ∣ t → 10^(2*j) ≤ t →
    (∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j → k*2^(k-1)*t/10^i%10 ≠ 7) →
    (∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < j →
      (k.choose 2*2^(k-2)*t^2 + k*2^(k-1)*t/10^j)/10^i%10 ≠ 7) →
    ∃ k : ℕ, k ≤ 14 ∧ ∃ i : ℕ, (2+10^j*t)^k/10^(3*j+i)%10 = 7

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1.H2 := by
  intro short long j t hj unit _ linear
  by_cases small : t < 10*10^j
  · exact gap hj unit small
  by_contra miss
  have upper : ∃ k : ℕ, k ≤ 14 ∧ ∃ i : ℕ, (2+10^j*t)^k/10^(3*j+i)%10 = 7 := by
    rcases lt_or_ge t (10^(2*j)) with lo | hi
    · exact short j t hj unit (le_of_not_gt small) lo linear (carry hj miss)
    · exact long j t hj unit hi linear (carry hj miss)
  obtain ⟨k,hk,i,hit⟩ := upper
  exact miss ⟨k,hk,mem7 (3*j+i) _ hit⟩

end OMA.R_oeis_a391205_R1_H2_R1_H2_R1

