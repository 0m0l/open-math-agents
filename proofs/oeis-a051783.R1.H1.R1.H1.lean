import OMAReductions.R_oeis_a051783_R1_H1_R1

namespace A051783

-- The norm division and root extraction follow the descent in oeis-a309027.R1.H2.R1.
private abbrev Quad := Zsqrtd (-2)

/-- Round both coordinates of x·conj(y)/N(y) to the nearest integers. -/
private def quotient (x y : Quad) : Quad :=
  let u := x * star y
  let n := y.norm.natAbs
  ⟨u.re.bdiv n, u.im.bdiv n⟩

private lemma remainder_lt (x y : Quad) (hy : y ≠ 0) :
    (x-y*quotient x y).norm.natAbs < y.norm.natAbs := by
  let n := y.norm.natAbs
  have hny : (n : ℤ) = y.norm := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) y)
  have hpos : 0 < n := by
    have := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) y).not.mpr hy
    omega
  let u := x * star y
  let v : Quad := ⟨u.re.bmod n, u.im.bmod n⟩
  have hrem : (x-y*quotient x y) * star y = v := by
    calc
      _ = u - (y*star y)*quotient x y := by dsimp [u]; ring
      _ = v := by
        rw [← Zsqrtd.norm_eq_mul_conj, ← hny]
        ext <;> simp [v, quotient, u, n, Int.bmod_eq_self_sub_mul_bdiv]
  have hb (a : ℤ) : 4*(a.bmod n)^2 ≤ (n : ℤ)^2 := by
    have h1 := Int.le_bmod (x := a) hpos
    have h2 := Int.bmod_lt (x := a) hpos
    have hl : 0 ≤ (n:ℤ) + 2*a.bmod n := by omega
    have hr : 0 ≤ (n:ℤ) - 2*a.bmod n := by omega
    nlinarith [mul_nonneg hl hr]
  have hbound : v.norm < (n:ℤ)^2 := by
    dsimp [v, Zsqrtd.norm]
    have hn : (0:ℤ)<n := by exact_mod_cast hpos
    nlinarith [hb u.re, hb u.im, sq_pos_of_pos hn]
  rw [← hrem, Zsqrtd.norm_mul, Zsqrtd.norm_conj, ← hny, sq] at hbound
  have h := lt_of_mul_lt_mul_right (by exact hbound) (by positivity : 0 ≤ (n:ℤ))
  have hn0 := Zsqrtd.norm_nonneg (by decide : (-2:ℤ)≤0) (x-y*quotient x y)
  omega

private noncomputable local instance : EuclideanDomain Quad :=
  { Zsqrtd.commRing, (inferInstance : Nontrivial Quad) with
    quotient := quotient
    remainder := fun x y => x-y*quotient x y
    quotient_zero := by intro a; ext <;> simp [quotient, Int.bdiv]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun x : Quad => x.norm.natAbs)).wf
    remainder_lt := fun a b h => remainder_lt a b h
    mul_left_not_lt := fun a b hb => by
      change ¬ (a*b).norm.natAbs < a.norm.natAbs
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hnorm := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) b).not.mpr hb
      have hn : 1 ≤ b.norm.natAbs := by omega
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ hn) }

/-- A Bézout relation between the coordinates gives 4 in the ideal generated
by w and its conjugate. Their odd norm then gives 1 in the same ideal. -/
private lemma conjugate_coprime (w : Quad) (p k : ℕ) (hp : p % 4 = 3)
    (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    IsCoprime w (star w) := by
  obtain ⟨a,b,hab⟩ := hprim
  let u : Quad := ⟨2*a,-b⟩
  let v : Quad := ⟨2*a,b⟩
  have hfour : u*w + v*star w = 4 := by
    ext <;> simp [u,v,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> first | linear_combination 4*hab | ring
  have h4p : IsCoprime (4:ℤ) (p:ℤ) := ⟨((p:ℤ)+1)/4,-1,by omega⟩
  obtain ⟨s,t,hst⟩ := h4p.pow_right (n := k)
  refine ⟨(s:Quad)*u+(t:Quad)*star w, (s:Quad)*v, ?_⟩
  calc
    _ = (s:Quad)*(u*w+v*star w)+(t:Quad)*(w*star w) := by ring
    _ = 1 := by rw [hfour, ← Zsqrtd.norm_eq_mul_conj, hn]; exact_mod_cast hst

private lemma unit_sign (u : Quadˣ) : (u:Quad) = 1 ∨ (u:Quad) = -1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-2:ℤ)≤0) (u:Quad)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hn
  have hi : (u:Quad).im = 0 := by
    by_contra hh
    have hs : 0 < (u:Quad).im^2 := sq_pos_of_ne_zero hh
    nlinarith [sq_nonneg (u:Quad).re]
  rw [hi] at hn
  have hr : (u:Quad).re = 1 ∨ (u:Quad).re = -1 := sq_eq_one_iff.mp (by nlinarith)
  rcases hr with h | h
  · left; ext <;> simp [h,hi]
  · right; ext <;> simp [h,hi]

/-- Extract a k-th root of a primitive element of prime-power norm. -/
private theorem primitive_power (p k : ℕ) (w : Quad) (hp : p % 4 = 3)
    (hk : Odd k) (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    ∃ z : Quad, z.norm = (p:ℤ) ∧ z^k = w := by
  have hmul : w*star w = (p:Quad)^k := by rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' (conjugate_coprime w p k hp hprim hn) hmul
  have hroot : ∃ z : Quad, z^k = w := by
    rcases unit_sign u with hu' | hu'
    · exact ⟨d, by simpa [hu'] using hu⟩
    · exact ⟨-d, by rw [hk.neg_pow]; simpa [hu'] using hu⟩
  obtain ⟨z,hz⟩ := hroot
  refine ⟨z,?_,hz⟩
  apply (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide) z) (by positivity) (by obtain ⟨i,hi⟩ := hk; omega : k ≠ 0)).mp
  change (Zsqrtd.normMonoidHom z)^k = _
  rw [← map_pow, hz]; exact hn

/-- For an odd power, divide the real coordinate by the real coordinate
of the base. The resulting factor is the exponent modulo three. -/
private lemma odd_coordinates (z : Quad)
    (hu : (z.re : ZMod 3) = 0) (hv : (z.im : ZMod 3)^2 = 1) (n : ℕ) :
    ∃ c : ℤ, (z^(2*n+1)).re = z.re*c ∧ (c : ZMod 3) = 2*(n : ZMod 3)+1 ∧
      ((z^(2*n+1)).im : ZMod 3) = z.im := by
  induction n with
  | zero => exact ⟨1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hc3, hi3⟩ := ih
    let w := z^(2*n+1)
    let h := z.re^2 - 2*z.im^2
    have hh : (h : ZMod 3) = 1 := by
      dsimp [h]
      push_cast
      rw [hu, hv]
      decide
    have hpow : z^(2*(n+1)+1) = w * (z*z) := by
      dsimp [w]
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add, sq]
    change w.re = z.re*c at hc
    change (w.im : ZMod 3) = z.im at hi3
    rw [hpow]
    refine ⟨c*h - 4*w.im*z.im, ?_, ?_, ?_⟩
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hc, h]
      ring
    · push_cast
      rw [hh, hi3, hc3]
      linear_combination -4 * hv - 2 * (by decide : (3 : ZMod 3) = 0)
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hc]
      push_cast
      rw [hu, hi3]
      linear_combination -2 * (z.im : ZMod 3) * hv - (z.im : ZMod 3) * (by decide : (3 : ZMod 3) = 0)

private theorem impossible (j p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a)
    (he : p^a = 9^j+2) : False := by
  have hlt : p < p^a :=
    lt_of_lt_of_le (by simpa using (pow_lt_pow_right₀ hp.one_lt (show 1 < 2 by decide)))
      (Nat.pow_le_pow_right hp.pos ha)
  cases j with
  | zero =>
    norm_num at he
    have hsq := Nat.pow_le_pow_right hp.pos ha
    have := hp.two_le
    nlinarith [show 4 ≤ p^2 by nlinarith]
  | succ j =>
    have hfour : p^a % 4 = 3 := by
      rw [he, Nat.add_mod, Nat.pow_mod]
      norm_num
    have haodd : Odd a := by
      by_contra hn
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn
      rw [hk, ← two_mul, mul_comm 2 k, pow_mul, Nat.pow_mod] at hfour
      have hr := Nat.mod_lt (p^k) (by decide : 0 < 4)
      interval_cases (p^k % 4) <;> contradiction
    obtain ⟨n, han⟩ := haodd
    have hnpos : n ≠ 0 := by omega
    have hp4 : p % 4 = 3 := by
      rw [han, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hfour
      by_contra hn
      have hr := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases hres : p % 4 <;> simp_all [Nat.pow_mod p 2 4, zero_pow hnpos]
    have he9 : p^a % 9 = 2 := by rw [he, pow_succ]; omega
    have hnot3 : ¬ 3 ∣ a := by
      rintro ⟨k,hk⟩
      rw [hk, mul_comm 3 k, pow_mul, Nat.pow_mod] at he9
      have hr := Nat.mod_lt (p^k) (by decide : 0 < 9)
      interval_cases (p^k % 9) <;> contradiction
    have hp3 : (p : ZMod 3) = 2 := by
      have he3 := congrArg (fun t : ℕ => (t : ZMod 3)) he
      push_cast at he3
      have h9 : (9 : ZMod 3) = 0 := by decide
      rw [h9, zero_pow (by omega), zero_add] at he3
      have hh : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hh p with h | h | h
      · rw [h, zero_pow (by omega)] at he3
        exact False.elim ((by decide : (0 : ZMod 3) ≠ 2) he3)
      · rw [h, one_pow] at he3
        exact False.elim ((by decide : (1 : ZMod 3) ≠ 2) he3)
      · exact h
    let w : Quad := ⟨3^(j+1), 1⟩
    have hn : w.norm = (p : ℤ)^a := by
      rw [← Nat.cast_pow, he]
      push_cast
      dsimp [w, Zsqrtd.norm]
      rw [show (9:ℤ) = 3*3 by decide, mul_pow]
      ring
    obtain ⟨z, hz, hzpow⟩ := primitive_power p a w hp4 ⟨n, han⟩ (by exact ⟨0, 1, by simp [w]⟩) hn
    have hn3 := congrArg (fun t : ℤ => (t : ZMod 3)) hz
    simp only [Zsqrtd.norm_def] at hn3
    push_cast at hn3
    rw [hp3] at hn3
    have hcoords : ∀ x y : ZMod 3, x^2 - (-2)*y^2 = 2 → x = 0 ∧ y^2 = 1 := by decide
    obtain ⟨hu, hv⟩ := hcoords z.re z.im (by linear_combination hn3)
    obtain ⟨c, hc, hc3, _⟩ := odd_coordinates z hu hv n
    rw [← han, hzpow] at hc
    change (3:ℤ)^(j+1) = z.re*c at hc
    have hca : (c : ZMod 3) = a := by rw [hc3, han]; push_cast; rfl
    have hc0 : (c : ZMod 3) ≠ 0 := by
      intro he0
      exact hnot3 ((ZMod.natCast_eq_zero_iff a 3).mp (hca ▸ he0))
    have hd : c.natAbs ∣ 3^(j+1) := by
      have hd' : c ∣ (3:ℤ)^(j+1) := ⟨z.re, by rw [hc, mul_comm]⟩
      simpa using (Int.natAbs_dvd_natAbs.mpr hd')
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    have hunit : c.natAbs = 1 := by
      cases k with
      | zero => simpa using hk
      | succ k =>
        exfalso
        apply hc0
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
        apply Int.natAbs_dvd_natAbs.mp
        rw [hk, pow_succ]
        exact dvd_mul_left _ _
    have hcpm : c = 1 ∨ c = -1 := by omega
    have hs : ((3:ℤ)^(j+1)) ^ 2 = z.re ^ 2 := by
      rcases hcpm with h | h <;> rw [hc, h] <;> ring
    have him : z.im ≠ 0 := by
      intro he0
      rw [he0] at hv
      norm_num at hv
    have hib : 1 ≤ z.im ^ 2 := sq_pos_of_ne_zero him
    have hnorm : (p:ℤ) ^ a ≤ p := by
      rw [← hn, ← hz]
      dsimp [w, Zsqrtd.norm]
      nlinarith [hs]
    exact (not_le_of_gt hlt) (by exact_mod_cast hnorm)

end A051783

theorem OMA.solution : OMA.R_oeis_a051783_R1_H1_R1.H1 := by
  intro j p a hp ha he
  exact (A051783.impossible j p a hp ha he).elim
