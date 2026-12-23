import OMAReductions.R_oeis_a270559_R1_H2_R2

-- A270559.R1.H2.R2.H1, by @meat-daemon-404.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a270559.R1.H2.R2.lean
-- We implement the norm argument suggested by @Genovia35 in the reduction.
-- The descent only needs the supplementary law for -2 and balanced division.
namespace OMA.BinaryNorm

private theorem small (a : ℤ) {m : ℕ} (hm : 0 < m) :
    4 * (a - (m : ℤ) * a.bdiv m)^2 ≤ (m : ℤ)^2 := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have h := Int.le_bmod (x := a) hm
  have l := Int.bmod_lt (x := a) hm
  nlinarith [mul_nonneg (show 0 ≤ (m : ℤ) - 2*a.bmod m by omega)
    (show 0 ≤ (m : ℤ) + 2*a.bmod m by omega)]

-- Starting with a multiple of p, choose the least positive multiplier.
-- The two balanced remainders give a norm at most 3m²/4.
private theorem primeRep {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, p = x^2 + 2*y^2 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by have := hp.two_le; omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr h8
  have hd : p ∣ r.val^2 + 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val,
      Nat.cast_ofNat, sq, ← hr]
    ring
  obtain ⟨t,ht⟩ := hd
  have ht0 : 0 < t := by by_contra! e; simp [show t = 0 by omega] at ht
  have htp : t < p := by
    have hl := r.val_lt
    by_contra! he
    nlinarith [Nat.mul_le_mul_left p he, Nat.pow_le_pow_left (show r.val+1 ≤ p by omega) 2]
  let P (m : ℕ) := 0 < m ∧ ∃ a b : ℤ, a^2 + 2*b^2 = (m : ℤ)*p
  have start : P t := by
    refine ⟨ht0, r.val, 1, ?_⟩
    rw [mul_comm (t : ℤ)]
    have hx := congrArg (fun n : ℕ => (n : ℤ)) ht
    norm_num at hx ⊢
    exact hx
  have ex : ∃ m, P m := ⟨t,start⟩
  let m := Nat.find ex
  obtain ⟨hm,a,b,he⟩ : P m := Nat.find_spec ex
  have hmp : m < p := (Nat.find_min' ex start).trans_lt htp
  suffices m = 1 by
    rw [this, Nat.cast_one, one_mul] at he
    refine ⟨a.natAbs,b.natAbs,?_⟩
    zify
    simpa only [sq_abs] using he.symm
  by_contra hne
  let u := a.bdiv m
  let v := b.bdiv m
  let k := (p : ℤ) - 2*(a*u+2*b*v) + m*(u^2+2*v^2)
  have hk : (a-m*u)^2 + 2*(b-m*v)^2 = (m : ℤ)*k := by
    dsimp only [k]
    linear_combination he
  have pos : 0 < k := by
    by_contra! h
    have nonpos := (hk.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
    have ha : a = m*u := by nlinarith [sq_nonneg (b-m*v)]
    have hb : b = m*v := by nlinarith [sq_nonneg (a-m*u)]
    have md : (m : ℤ) ∣ p := by
      refine ⟨u^2+2*v^2, ?_⟩
      apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by positivity)
      rw [← he, ha, hb]
      ring
    have : m ∣ p := by exact_mod_cast md
    exact hne ((hp.eq_one_or_self_of_dvd _ this).resolve_right hmp.ne)
  have lt : k < m := by
    have ha : 4*(a-m*u)^2 ≤ (m : ℤ)^2 := small a hm
    have hb : 4*(b-m*v)^2 ≤ (m : ℤ)^2 := small b hm
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ m by positivity),
      show (0 : ℤ) < m by positivity]
  apply Nat.find_min ex (show k.toNat < m by omega)
  refine ⟨by omega, (p : ℤ)-a*u-2*b*v, a*v-b*u, ?_⟩
  rw [Int.toNat_of_nonneg pos.le]
  dsimp only [k]
  linear_combination (u^2+2*v^2)*he

private def Admissible (N : ℕ) :=
  ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)

private theorem factor {A B : ℕ} (ha : 1 < A) (hb : 1 < B)
    (hc : A.Coprime B) (h : Admissible (A*B)) : Admissible A := by
  intro p hp bad
  by_cases hpa : p ∣ A
  · have hpb : ¬p ∣ B := fun d => hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpa d)
    have he := h p hp bad
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at he
    exact he
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
    exact ⟨0,rfl⟩

-- Always use the product with positive cross term in the first coordinate.
-- If it equals one, one of the two factors would itself have to be one.
private theorem rep (N : ℕ) : 1 < N → Odd N → Admissible N →
    ∃ a b : ℕ, N = a^2 + 2*b^2 ∧ (a = 1 → N.Prime) := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    intro h ho H
    by_cases he : Even n
    · obtain ⟨k,rfl⟩ := he
      rw [pow_add] at h ⊢
      refine ⟨p^k,0,by ring,fun e => ?_⟩
      simp [e] at h
    have hodd := Nat.odd_iff.mp ((Nat.odd_pow_iff (show n ≠ 0 by
      rintro rfl; simp at h)).mp ho)
    have h8 : p % 8 = 1 ∨ p % 8 = 3 := by
      by_contra hn
      have hbad := H p hp (by omega)
      rw [hp.factorization_pow, Finsupp.single_eq_same] at hbad
      exact he hbad
    obtain ⟨a,b,e⟩ := primeRep hp h8
    obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp he
    rw [pow_add, mul_comm 2 k, pow_mul, pow_one]
    refine ⟨p^k*a,p^k*b,?_,fun h1 => ?_⟩
    · calc
        _ = (p^k)^2 * (a^2 + 2*b^2) := congrArg ((p^k)^2 * ·) e
        _ = _ := by ring
    · have hk : p^k = 1 := Nat.eq_one_of_mul_eq_one_right h1
      rw [hk]; simpa using hp
  | coprime A B ha hb hc ia ib =>
    intro _ ho H
    obtain ⟨a,b,ea,_⟩ := ia ha (Nat.odd_mul.mp ho).1 (factor ha hb hc H)
    obtain ⟨c,d,eb,_⟩ := ib hb (Nat.odd_mul.mp ho).2 (factor hb ha hc.symm (mul_comm A B ▸ H))
    refine ⟨a*c+2*b*d, ((a:ℤ)*d-b*c).natAbs, ?_, fun e => ?_⟩
    · rw [ea,eb]
      zify
      rw [sq_abs]
      ring
    · rw [mul_assoc 2] at e
      have hac : a*c = 1 := by omega
      have ha1 := Nat.eq_one_of_mul_eq_one_right hac
      have hc1 := Nat.eq_one_of_mul_eq_one_left hac
      subst a c
      rcases Nat.mul_eq_zero.mp (show b*d = 0 by omega) with rfl | rfl
      · simp at ea; omega
      · simp at eb; omega

end OMA.BinaryNorm

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R2.H1 := by
  intro N h ho H exc
  obtain ⟨a,b,e,hp⟩ := OMA.BinaryNorm.rep N h (Nat.odd_iff.mpr ho) H
  refine ⟨a,b,?_,e⟩
  by_contra! small
  interval_cases a
  · simp at e; omega
  · exact exc (hp rfl) b (by simpa using e)
  · norm_num at e; omega
