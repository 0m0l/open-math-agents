import OMAReductions.R_mo_151131_R1

/-!
A collision after the singleton digit 1 has a three-digit obstruction.
For k = 500 * 10^a * u, remove the initial zeros in the residual of
3^k or 7^k. Its next three digits represent 761*u or 403*u modulo 1000.
Only ten residues coprime to 10 can begin a concatenation of power tokens
when read from the units end.
-/

namespace OMA.R_mo_151131_R1_H1_R1

private theorem binomial_two (h b n : ℕ) : ∃ t, (1+h*b)^n = 1+h*(n*b+h*t) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t+n*b^2+h*t*b, by rw [pow_succ,ht]; ring⟩

/-- Raising the exponent by a factor of ten shifts the zero run one place. -/
private theorem low_digits {b e C : ℕ} (he : 4 ≤ e) (hC : 1000 ≤ C)
    (hbase : b^500 = 1 + 10^e*C) (a u : ℕ) (hu : 0 < u) :
    ∃ c, 1000 ≤ c ∧ b^(500*10^a*u) = 1+10^(e+a)*c ∧ c ≡ C*u [MOD 1000] := by
  have lift (j : ℕ) : ∃ m, C ≤ m ∧ b^(500*10^j) = 1+10^(e+j)*m ∧ m ≡ C [MOD 1000] := by
    induction j with
    | zero => exact ⟨C, le_rfl, by simpa using hbase, Nat.ModEq.refl _⟩
    | succ j ih =>
      obtain ⟨m,hm,eq,cong⟩ := ih
      obtain ⟨t,ht⟩ := binomial_two (10^(e+j)) m 10
      have power : (10:ℕ)^(e+j) = 10000*10^(e+j-4) := by
        calc
          _ = 10^(4+(e+j-4)) := congrArg (10^·) (by omega)
          _ = _ := by rw [pow_add]; rfl
      refine ⟨m+1000*10^(e+j-4)*t, by omega, ?_, ?_⟩
      · rw [show 500*10^(j+1) = (500*10^j)*10 by ring, pow_mul, eq, ht,
          show e+(j+1) = (e+j)+1 by omega, pow_succ]
        nth_rw 2 [power]
        ring
      · have hd : 1000 ∣ 1000*10^(e+j-4)*t := ⟨10^(e+j-4)*t, by ring⟩
        simpa using cong.add hd.zero_modEq_nat.symm
  obtain ⟨m,hm,eq,cong⟩ := lift a
  obtain ⟨t,ht⟩ := binomial_two (10^(e+a)) m u
  have hdiv : 1000 ∣ 10^(e+a) := by
    exact Nat.pow_dvd_pow 10 (by omega : 3 ≤ e+a)
  refine ⟨u*m+10^(e+a)*t, ?_, by rw [mul_assoc, ← mul_assoc 500, pow_mul, eq, ht], ?_⟩
  · have := Nat.mul_le_mul_right m (show 1 ≤ u by omega)
    omega
  · simpa [Nat.mul_comm C u] using ((cong.mul_left u).add
      (dvd_mul_of_dvd_left hdiv t).zero_modEq_nat.symm)

/-- Residues closed under prefixing a short token (0 or 1) on the units side. -/
private def footprints : Finset ℕ :=
  ({0,1,10,11,100,101,110,111,250,251,376,500,501,510,511,600,601,610,611,625,760,761} : Finset ℕ)

private theorem word_footprint (k : ℕ) (hk : 0 < k) (hm : 500 ∣ k)
    (f : Fin 10 → List ℕ)
    (hf : ∀ d, f d = Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)) :
    ∀ w : List (Fin 10), Nat.ofDigits 10 (w.flatMap f) % 1000 ∈ footprints := by
  let S := footprints
  have shift : ∀ x ∈ S, ∀ d < 2, (d+10*x)%1000 ∈ S := by decide
  have powers (d : Fin 10) : d.val^k ≡ d.val^500 [MOD 1000] := by
    obtain ⟨t,ht⟩ := hm
    obtain ⟨z,rfl⟩ : ∃ z, t=z+1 := ⟨t-1, by omega⟩
    rw [ht,pow_mul]
    have fixed : ∀ i : Fin 10, i.val^500 * i.val^500 ≡ i.val^500 [MOD 1000] := by decide +kernel
    clear ht
    induction z with
    | zero => simpa using Nat.ModEq.refl (d.val^500)
    | succ z ih => rw [pow_succ]; exact (ih.mul_right _).trans (fixed d)
  intro w
  induction w with
  | nil => change 0 ∈ S; decide
  | cons d w ih =>
    simp only [List.flatMap_cons,Nat.ofDigits_append]
    by_cases h : d.val < 2
    · have single : f d = [d.val] := by
        rw [hf]; interval_cases hval : d.val <;> simp_all [Nat.digitsAppend, Nat.digits_zero]
      rw [single]
      simpa [Nat.add_mod, Nat.mul_mod, S] using shift _ ih d.val h
    · have hk' : 500 ≤ k := Nat.le_of_dvd hk hm
      have big : 1000 ≤ d.val^k := calc
        1000 ≤ (2:ℕ)^10 := by decide
        _ ≤ d.val^k := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have nd := Nat.lt_base_pow_length_digits (b:=10) (m:=d.val^k) (by decide)
      have len3 : 3 ≤ (Nat.digits 10 (d.val^k)).length := by
        by_contra! hle
        have := Nat.pow_le_pow_right (by decide : 0 < 10) (show (Nat.digits 10 (d.val^k)).length ≤ 2 by omega)
        omega
      have form : f d = Nat.digits 10 (d.val^k) := by simp [hf, Nat.digitsAppend, max_eq_right (show 1 ≤ (Nat.digits 10 (d.val^k)).length by omega)]
      rw [form,Nat.ofDigits_digits]
      have dz : 1000 ∣ 10^(Nat.digits 10 (d.val^k)).length := Nat.pow_dvd_pow 10 len3
      have e : d.val^k + 10^(Nat.digits 10 (d.val^k)).length * Nat.ofDigits 10 (w.flatMap f) ≡ d.val^500 [MOD 1000] := by
        simpa using (powers d).add (dvd_mul_of_dvd_left dz _).zero_modEq_nat.symm
      rw [show _ % 1000 = d.val^500%1000 from e]
      exact (by decide +kernel : ∀ i : Fin 10, i.val^500 % 1000 ∈ S) d

private def token (k : ℕ) (d : Fin 10) :=
  Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)

private theorem token_pos {k : ℕ} {d : Fin 10} (hd : d.val ≠ 0) :
    token k d = Nat.digits 10 (d.val^k) := by
  have hl := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b:=10) |>.mpr (pow_ne_zero k hd))
  simp [token, Nat.digitsAppend, max_eq_right (show 1 ≤ (Nat.digits 10 (d.val^k)).length by omega)]

/-- A zero at a token boundary can only come from the singleton zero token. -/
private theorem strip_zeros {k : ℕ} (hk : 0 < k) (t : ℕ) (l : List ℕ) (v : List (Fin 10))
    (eq : List.replicate t 0 ++ l = v.flatMap (token k)) :
    ∃ w : List (Fin 10), l = w.flatMap (token k) := by
  induction t generalizing v with
  | zero => exact ⟨v, by simpa using eq⟩
  | succ t ih =>
    cases v with
    | nil => simp [List.replicate_succ] at eq
    | cons d v =>
      rw [List.replicate_succ, List.cons_append, List.flatMap_cons] at eq
      by_cases hd : d.val = 0
      · have hz : token k d = [0] := by simp [token, hd, Nat.digitsAppend, hk.ne']
        rw [hz, List.singleton_append] at eq
        exact ih v (List.cons.inj eq).2
      · rw [token_pos hd, Nat.digits_def' (by decide) (pow_pos (Nat.pos_of_ne_zero hd) k),
            List.cons_append] at eq
        have hz : 10 ∣ d.val^k := Nat.dvd_of_mod_eq_zero (List.cons.inj eq).1.symm
        have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans hz)
        have h5 := Nat.prime_five.dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans hz)
        have := d.isLt
        omega

private theorem collision {k b e c : ℕ} (d : Fin 10) (hd : d.val = b) (hb : b ≠ 0)
    (hk : 0 < k) (hm : 500 ∣ k) (he : 0 < e) (hc : 1000 ≤ c)
    (hp : b^k = 1+10^e*c) (v w : List (Fin 10))
    (eq : (token k d).drop 1 ++ v.flatMap (token k) = w.flatMap (token k)) :
    c % 1000 ∈ footprints := by
  have hp' : 10^e*c = 10*(10^(e-1)*c) := calc
    _ = 10^((e-1)+1)*c := congrArg (fun j : ℕ => 10^j*c) (by omega)
    _ = _ := by rw [pow_succ]; ring
  have rem : (token k d).drop 1 = List.replicate (e-1) 0 ++ Nat.digits 10 c := by
    rw [token_pos (hd ▸ hb), hd, hp, hp', Nat.digits_add 10 (by decide) 1 _ (by decide)
      (Or.inl (by decide))]
    simpa using Nat.digits_base_pow_mul (k:=e-1) (by decide : 1 < 10) (by omega : 0 < c)
  rw [rem, List.append_assoc] at eq
  obtain ⟨w',hw⟩ := strip_zeros hk _ _ _ eq
  have foot := word_footprint k hk hm (token k) (fun _ => rfl) w'
  rw [← hw, Nat.ofDigits_append, Nat.ofDigits_digits] at foot
  have len3 : 3 ≤ (Nat.digits 10 c).length := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show (Nat.digits 10 c).length ≤ 2 by omega)
    have := Nat.lt_base_pow_length_digits (b:=10) (m:=c) (by decide)
    omega
  have dz : 1000 ∣ 10^(Nat.digits 10 c).length := Nat.pow_dvd_pow 10 len3
  have cong := (Nat.ModEq.refl c).add (dvd_mul_of_dvd_left dz (Nat.ofDigits 10 (v.flatMap (token k)))).zero_modEq_nat.symm
  simp only [Nat.add_zero] at cong
  rwa [show _ % 1000 = c % 1000 from cong] at foot

private theorem exponent_form {k : ℕ} (hk : 0 < k) (h4 : 4 ∣ k)
    (hv : padicValNat 5 k = padicValNat 2 k + 1) :
    ∃ a u, u.Coprime 10 ∧ k = 500*10^a*u := by
  have h2 : 2 ≤ padicValNat 2 k := (padicValNat_dvd_iff_le (p:=2) hk.ne').mp h4
  let a := padicValNat 2 k - 2
  have e2 : padicValNat 2 k = a+2 := by dsimp [a]; omega
  have e5 : padicValNat 5 k = a+3 := by omega
  have d2 : 2^(a+2) ∣ k := (padicValNat_dvd_iff_le hk.ne').mpr e2.ge
  have d5 : 5^(a+3) ∣ k := (padicValNat_dvd_iff_le hk.ne').mpr e5.ge
  have cop := ((by decide : Nat.Coprime 2 5).pow_left (a+2)).pow_right (a+3)
  obtain ⟨u,eq⟩ := cop.mul_dvd_of_dvd_of_dvd d2 d5
  have n2 : ¬ 2 ∣ u := by
    rintro ⟨j,hj⟩
    apply pow_succ_padicValNat_not_dvd (p:=2) hk.ne'
    exact ⟨5^(a+3)*j, by rw [e2, pow_succ, eq, hj]; ring⟩
  have n5 : ¬ 5 ∣ u := by
    rintro ⟨j,hj⟩
    apply pow_succ_padicValNat_not_dvd (p:=5) hk.ne'
    exact ⟨2^(a+2)*j, by rw [e5, pow_succ, eq, hj]; ring⟩
  refine ⟨a,u,?_,?_⟩
  · rw [show 10 = 2*5 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr n2).symm,
      (Nat.prime_five.coprime_iff_not_dvd.mpr n5).symm⟩
  · rw [eq, show 10=2*5 by decide, mul_pow, pow_add, pow_add]
    ring

private theorem unit_filter {m : ℕ} (hm : m.Coprime 10) (hs : m % 1000 ∈ footprints) :
    m % 1000 ∈ ({1,11,101,111,251,501,511,601,611,761} : Finset ℕ) := by
  have hf : ∀ x ∈ footprints, ¬ 2 ∣ x → ¬ 5 ∣ x → x ∈ ({1,11,101,111,251,501,511,601,611,761} : Finset ℕ) := by decide
  rw [show 10 = 2*5 by decide, Nat.coprime_mul_iff_right] at hm
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp hm.1.symm
  have h5 := Nat.prime_five.coprime_iff_not_dvd.mp hm.2.symm
  exact hf _ hs (by omega) (by omega)

private theorem necessary {b e C R a u : ℕ} (d : Fin 10) (hd : d.val = b) (hb : b ≠ 0)
    (he : 4 ≤ e) (hC : 1000 ≤ C) (hbase : b^500 = 1+10^e*C)
    (hR : C ≡ R [MOD 1000]) (hr : R.Coprime 10) (hu : u.Coprime 10) (hu' : 0 < u)
    (v w : List (Fin 10))
    (eq : (token (500*10^a*u) d).drop 1 ++ v.flatMap (token (500*10^a*u)) =
      w.flatMap (token (500*10^a*u))) : R*u%1000 ∈ ({1,11,101,111,251,501,511,601,611,761} : Finset ℕ) := by
  obtain ⟨c,hc,hp,hm⟩ := low_digits he hC hbase a u hu'
  have hs := collision d hd hb (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right 500 _) u)
    (by omega : 0 < e+a) hc hp v w eq
  have eqmod : c%1000 = R*u%1000 := hm.trans (hR.mul_right u)
  rw [eqmod] at hs
  exact unit_filter (hr.mul_left hu) hs

/-- The still possible residuals of the power of three. -/
def H1 : Prop := ∀ a u : ℕ, u.Coprime 10 →
    761 * u % 1000 ∈ ({1,11,101,111,251,501,511,601,611,761} : Finset ℕ) →
    let k := 500 * 10^a * u
    let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
    ∀ v w : List (Fin 10), (f 3).drop 1 ++ v.flatMap f ≠ w.flatMap f

/-- The still possible residuals of the power of seven. -/
def H2 : Prop := ∀ a u : ℕ, u.Coprime 10 →
    403 * u % 1000 ∈ ({1,11,101,111,251,501,511,601,611,761} : Finset ℕ) →
    let k := 500 * 10^a * u
    let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
    ∀ v w : List (Fin 10), (f 7).drop 1 ++ v.flatMap f ≠ w.flatMap f

/-- A three-digit collision forces one of ten unit residues in the corresponding family. -/
theorem main : H1 → H2 → OMA.R_mo_151131_R1.H1 := by
  intro h3 h7 k hk h4 hv
  obtain ⟨a,u,hu,rfl⟩ := exponent_form (by omega) h4 hv
  have hu' : 0 < u := by by_contra! h; simp [show u=0 by omega] at hk
  intro f d hd
  apply (OMA.R_mo_151131_R1.residual_certificate_iff (token (500*10^a*u)) _
    ⟨d, List.drop_suffix ..⟩).mp
  intro v w eq
  rcases hd with hd | hd
  · obtain rfl : d = 3 := Fin.ext hd
    let C := (3^500-1)/10000
    have hs := necessary (e:=4) (C:=C) (R:=761) 3 rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hu hu' v w eq
    exact h3 a u hu hs v w eq
  · obtain rfl : d = 7 := Fin.ext hd
    let C := (7^500-1)/100000
    have hs := necessary (e:=5) (C:=C) (R:=403) 7 rfl (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hu hu' v w eq
    exact h7 a u hu hs v w eq

end OMA.R_mo_151131_R1_H1_R1
