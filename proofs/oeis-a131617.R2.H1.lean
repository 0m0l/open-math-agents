import OMAReductions.R_oeis_a131617_R2

/-!
# A decimal five in powers of three at sparse exponents

For exponents of the form r + a · 10^j above 91, with 0 ≤ r ≤ 91 and
1 ≤ a ≤ 9, prove that the decimal expansion of the power of three contains 5.
For j < 67 the finite certificate inspects only the last 140 decimal places.

For j = 67 the residue of 3^(10^j) modulo 10^(j+66) is 1 + 10^j C.
Raising to the tenth power preserves C modulo 10^66 in the next normalized
quotient. Raising to the power a and multiplying by 3^r puts the residue of
a · 3^r · C in the 66 places starting at j, since 3^r < 10^j.
A kernel computation finds a five in that block for every pair (r,a).

This proves the first step of the leading-digit reduction for OEIS A131617. The binomial remainder and conversion
from a decimal place to digit membership follow the parent reduction.
-/

namespace FiveSmall

private def modulus : ℕ := 10^140

/-- The residue of a power at a single decimal place in the exponent. -/
private def placePower : ℕ → ℕ
  | 0 => 3
  | j+1 => placePower j ^ 10 % modulus

private theorem placePower_mod (j : ℕ) : placePower j ≡ 3^(10^j) [MOD modulus] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [placePower, pow_succ 10 j, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow 10)

private def hasFive : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => x % 10 == 5 || hasFive n (x/10)

private theorem hasFive_sound {n x : ℕ} (h : hasFive n x = true) :
    ∃ i < n, x/10^i%10=5 := by
  induction n generalizing x with
  | zero => simp [hasFive] at h
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i+1, by omega, by simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hd⟩

private def row (j : ℕ) : Bool :=
  let power := placePower j
  (List.range 9).all fun d =>
    let factor := power^(d+1) % modulus
    (List.range 92).all fun r =>
      decide (r + (d+1)*10^j ≤ 91) || hasFive 140 (3^r * factor % modulus)

theorem digit_mem (x j : ℕ) (h : x/10^j%10=5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem _ (ih _ ?_)
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h

private theorem row_sound {r a j : ℕ} (hrow : row j = true) (hr : r ≤ 91)
    (ha : 0 < a) (h9 : a < 10) (h : 91 < r+a*10^j) :
    5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain hrow := List.all_eq_true.mp hrow d (List.mem_range.mpr (by omega))
  obtain hcell := List.all_eq_true.mp hrow r (List.mem_range.mpr (by omega))
  have hfalse : ¬ r+(d+1)*10^j ≤ 91 := Nat.not_le_of_gt h
  simp only [decide_eq_false hfalse, Bool.false_or] at hcell
  obtain ⟨i, hi, hv⟩ := hasFive_sound hcell
  have he : (3^r * (placePower j ^ (d+1) % modulus)) % modulus =
      3^(r+(d+1)*10^j) % modulus := by
    rw [pow_add 3 r, Nat.mul_comm (d+1) (10^j), pow_mul]
    exact ((Nat.mod_modEq _ _).trans ((placePower_mod j).pow (d+1))).mul_left _
  have hpos : 5 = (3^(r+(d+1)*10^j) % modulus) / 10^i % 10 := by
    rw [← he]
    exact hv.symm
  obtain ⟨s,hs⟩ : ∃ s, 140=i+(s+1) := ⟨140-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  apply digit_mem _ i
  unfold modulus at hpos
  rw [hs,pow_add 10 i,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd] at hpos
  exact hpos.symm

/-- Each exponent position has its own certificate to bound the checker memory. -/
private theorem pos0 : row 0 = true := by decide +kernel
private theorem pos1 : row 1 = true := by decide +kernel
private theorem pos2 : row 2 = true := by decide +kernel
private theorem pos3 : row 3 = true := by decide +kernel
private theorem pos4 : row 4 = true := by decide +kernel
private theorem pos5 : row 5 = true := by decide +kernel
private theorem pos6 : row 6 = true := by decide +kernel
private theorem pos7 : row 7 = true := by decide +kernel
private theorem pos8 : row 8 = true := by decide +kernel
private theorem pos9 : row 9 = true := by decide +kernel
private theorem pos10 : row 10 = true := by decide +kernel
private theorem pos11 : row 11 = true := by decide +kernel
private theorem pos12 : row 12 = true := by decide +kernel
private theorem pos13 : row 13 = true := by decide +kernel
private theorem pos14 : row 14 = true := by decide +kernel
private theorem pos15 : row 15 = true := by decide +kernel
private theorem pos16 : row 16 = true := by decide +kernel
private theorem pos17 : row 17 = true := by decide +kernel
private theorem pos18 : row 18 = true := by decide +kernel
private theorem pos19 : row 19 = true := by decide +kernel
private theorem pos20 : row 20 = true := by decide +kernel
private theorem pos21 : row 21 = true := by decide +kernel
private theorem pos22 : row 22 = true := by decide +kernel
private theorem pos23 : row 23 = true := by decide +kernel
private theorem pos24 : row 24 = true := by decide +kernel
private theorem pos25 : row 25 = true := by decide +kernel
private theorem pos26 : row 26 = true := by decide +kernel
private theorem pos27 : row 27 = true := by decide +kernel
private theorem pos28 : row 28 = true := by decide +kernel
private theorem pos29 : row 29 = true := by decide +kernel
private theorem pos30 : row 30 = true := by decide +kernel
private theorem pos31 : row 31 = true := by decide +kernel
private theorem pos32 : row 32 = true := by decide +kernel
private theorem pos33 : row 33 = true := by decide +kernel
private theorem pos34 : row 34 = true := by decide +kernel
private theorem pos35 : row 35 = true := by decide +kernel
private theorem pos36 : row 36 = true := by decide +kernel
private theorem pos37 : row 37 = true := by decide +kernel
private theorem pos38 : row 38 = true := by decide +kernel
private theorem pos39 : row 39 = true := by decide +kernel
private theorem pos40 : row 40 = true := by decide +kernel
private theorem pos41 : row 41 = true := by decide +kernel
private theorem pos42 : row 42 = true := by decide +kernel
private theorem pos43 : row 43 = true := by decide +kernel
private theorem pos44 : row 44 = true := by decide +kernel
private theorem pos45 : row 45 = true := by decide +kernel
private theorem pos46 : row 46 = true := by decide +kernel
private theorem pos47 : row 47 = true := by decide +kernel
private theorem pos48 : row 48 = true := by decide +kernel
private theorem pos49 : row 49 = true := by decide +kernel
private theorem pos50 : row 50 = true := by decide +kernel
private theorem pos51 : row 51 = true := by decide +kernel
private theorem pos52 : row 52 = true := by decide +kernel
private theorem pos53 : row 53 = true := by decide +kernel
private theorem pos54 : row 54 = true := by decide +kernel
private theorem pos55 : row 55 = true := by decide +kernel
private theorem pos56 : row 56 = true := by decide +kernel
private theorem pos57 : row 57 = true := by decide +kernel
private theorem pos58 : row 58 = true := by decide +kernel
private theorem pos59 : row 59 = true := by decide +kernel
private theorem pos60 : row 60 = true := by decide +kernel
private theorem pos61 : row 61 = true := by decide +kernel
private theorem pos62 : row 62 = true := by decide +kernel
private theorem pos63 : row 63 = true := by decide +kernel
private theorem pos64 : row 64 = true := by decide +kernel
private theorem pos65 : row 65 = true := by decide +kernel
private theorem pos66 : row 66 = true := by decide +kernel

private theorem checked (j : ℕ) (hj : j < 67) : row j = true := by
  match j with
  | 0 => exact pos0
  | 1 => exact pos1
  | 2 => exact pos2
  | 3 => exact pos3
  | 4 => exact pos4
  | 5 => exact pos5
  | 6 => exact pos6
  | 7 => exact pos7
  | 8 => exact pos8
  | 9 => exact pos9
  | 10 => exact pos10
  | 11 => exact pos11
  | 12 => exact pos12
  | 13 => exact pos13
  | 14 => exact pos14
  | 15 => exact pos15
  | 16 => exact pos16
  | 17 => exact pos17
  | 18 => exact pos18
  | 19 => exact pos19
  | 20 => exact pos20
  | 21 => exact pos21
  | 22 => exact pos22
  | 23 => exact pos23
  | 24 => exact pos24
  | 25 => exact pos25
  | 26 => exact pos26
  | 27 => exact pos27
  | 28 => exact pos28
  | 29 => exact pos29
  | 30 => exact pos30
  | 31 => exact pos31
  | 32 => exact pos32
  | 33 => exact pos33
  | 34 => exact pos34
  | 35 => exact pos35
  | 36 => exact pos36
  | 37 => exact pos37
  | 38 => exact pos38
  | 39 => exact pos39
  | 40 => exact pos40
  | 41 => exact pos41
  | 42 => exact pos42
  | 43 => exact pos43
  | 44 => exact pos44
  | 45 => exact pos45
  | 46 => exact pos46
  | 47 => exact pos47
  | 48 => exact pos48
  | 49 => exact pos49
  | 50 => exact pos50
  | 51 => exact pos51
  | 52 => exact pos52
  | 53 => exact pos53
  | 54 => exact pos54
  | 55 => exact pos55
  | 56 => exact pos56
  | 57 => exact pos57
  | 58 => exact pos58
  | 59 => exact pos59
  | 60 => exact pos60
  | 61 => exact pos61
  | 62 => exact pos62
  | 63 => exact pos63
  | 64 => exact pos64
  | 65 => exact pos65
  | 66 => exact pos66
  | n+67 => omega

theorem small {r a j : ℕ} (hr : r ≤ 91) (ha : 0 < a) (h9 : a < 10) (hj : j < 67)
    (h : 91 < r+a*10^j) : 5 ∈ Nat.digits 10 (3^(r+a*10^j)) :=
  row_sound (checked j hj) hr ha h9 h

end FiveSmall

namespace FiveLarge

private def coeff : ℕ := 727166018267123490019823112848576493439314850693280080844278655220

private def powerResidue (m : ℕ) : ℕ → ℕ
  | 0 => 3 % m
  | j+1 => (powerResidue m j)^10 % m

private theorem powerResidue_eq (m j : ℕ) : powerResidue m j = 3^(10^j) % m := by
  induction j with
  | zero => simp [powerResidue]
  | succ j ih => rw [powerResidue, ih, pow_succ 10, pow_mul, Nat.pow_mod (3^(10^j))]

private theorem linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨n+z+z*x, by rw [pow_succ,hz]; ring⟩

private theorem split_residue (x m q c : ℕ) (h : x % (m*q) = 1+m*c) :
    ∃ z, x = 1+m*(c+q*z) := by
  refine ⟨x/(m*q), ?_⟩
  calc
    x = x%(m*q)+(m*q)*(x/(m*q)) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [h]; ring

private theorem seed : powerResidue (10^67 * 10^66) 67 = 1 + 10^67 * coeff := by
  decide +kernel

private theorem stable (J d : ℕ) (hJ : J = d+1)
    (hc : powerResidue (10^J * 10^d) J = 1 + 10^J * coeff) (t : ℕ) : ∃ z : ℕ,
    3^(10^(J+t)) = 1 + 10^(J+t)*(coeff + 10^d*z) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    exact split_residue (3^(10^J)) (10^J) (10^d) coeff
      ((powerResidue_eq _ J).symm.trans hc)
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    let w := coeff + 10^d*z
    obtain ⟨s,hs⟩ := linear (10^(J+t)*w) 10
    refine ⟨z+10^t*w^2*s, ?_⟩
    rw [show J+(t+1)=J+t+1 by omega, pow_succ 10 (J+t), pow_mul, hz]
    change (1+10^(J+t)*w)^10 = _
    rw [hs, hJ, pow_add 10 (d+1) t, pow_succ 10 d]
    dsimp [w]
    ring

private theorem shifted (r a t : ℕ) :
    ∃ z : ℕ, 3^(r+a*10^(67+t)) =
      3^r + 10^(67+t)*(a*3^r*coeff + 10^66*z) := by
  obtain ⟨z,hz⟩ := stable 67 66 rfl seed t
  let w := coeff + 10^66*z
  obtain ⟨s,hs⟩ := linear (10^(67+t)*w) a
  refine ⟨3^r*(a*z + 10^(1+t)*w^2*s), ?_⟩
  rw [pow_add, Nat.mul_comm a _, pow_mul, hz]
  change 3^r*(1+10^(67+t)*w)^a = _
  rw [hs, pow_add 10 67 t, pow_add 10 1 t]
  dsimp [w]
  ring

private theorem positions :
    ∀ r : Fin 92, ∀ a : Fin 9, ∃ i : Fin 66,
      ((a.val+1)*3^r.val*coeff)/10^i.val%10=5 := by decide +kernel

private theorem position_mod (x w i : ℕ) (hi : i < w) :
    (x % 10^w) / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨s,hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  rw [hs,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

theorem large {r a j : ℕ} (hr : r ≤ 91) (ha : 0 < a) (h9 : a < 10) (hj : 67 ≤ j) :
    5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=67+t := ⟨j-67,by omega⟩
  obtain ⟨z,hz⟩ := shifted r a t
  have hlow : 3^r < 10^(67+t) := calc
    3^r ≤ (3:ℕ)^91 := Nat.pow_le_pow_right (by decide) hr
    _ < (10:ℕ)^67 := by decide
    _ ≤ 10^(67+t) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨i,hi⟩ := positions ⟨r,by omega⟩ ⟨a-1,by omega⟩
  change ((a-1+1)*3^r*coeff)/10^i.val%10=5 at hi
  rw [show a-1+1=a by omega] at hi
  have hblock : (3^(r+a*10^(67+t))/10^(67+t)) % 10^66 = (a*3^r*coeff)%10^66 := by
    rw [hz, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left]
  apply FiveSmall.digit_mem _ (67+t+i.val)
  rw [pow_add 10 (67+t) i.val, ← Nat.div_div_eq_div_mul, ← position_mod _ 66 i.val i.isLt, hblock,
    position_mod _ 66 i.val i.isLt]
  exact hi

end FiveLarge

namespace SparseExponentFives

theorem contains_five {r a j : ℕ} (hr : r ≤ 91) (ha : 0 < a) (h9 : a < 10)
    (h : 91 < r + a * 10^j) : 5 ∈ Nat.digits 10 (3^(r + a * 10^j)) := by
  by_cases hj : j < 67
  · exact FiveSmall.small hr ha h9 hj h
  · exact FiveLarge.large hr ha h9 (by omega)

end SparseExponentFives

theorem OMA.solution : OMA.R_oeis_a131617_R2.H1 := by
  intro r a j hr ha h9 h
  exact SparseExponentFives.contains_five hr ha h9 h
