import OMAReductions.R_mo_151131_R1

/-! For the balanced valuation class write `k = 250 * 10^a * u` with `u` coprime to 10.
After the initial singleton `1` the reversed digits of `9^k` have `a+3` forced zero tokens,
then the digit `u % 10`. Squares cannot start there if this digit is 3 or 7, and fourth
powers cannot start at 9. The surviving cases are the singleton ambiguity at 1 and the
possible square token at 9 when `a = 0`.
-/
namespace OMA.R_mo_151131_R1_H2_R1


private theorem expand (h b n : ℕ) : ∃ t : ℕ, (1+h*b)^n = 1+h*(n*b+h*t) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih => obtain ⟨t,ht⟩ := ih; exact ⟨t+n*b^2+h*t*b,by rw [pow_succ,ht]; ring⟩

private theorem lift (a : ℕ) : ∃ m : ℕ, 9^(250*10^a) = 1+10^(a+4)*(1+10*m) := by
  induction a with
  | zero => exact ⟨9^250/100000,by norm_num⟩
  | succ a ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨t,ht⟩ := expand (10^(a+4)) (1+10*m) 10
    refine ⟨m+10^(a+2)*t,?_⟩
    rw [show 250*10^(a+1) = (250*10^a)*10 by ring,pow_mul,hm,ht]
    ring

/-- For k=250·10^a·u, the low digits are 1, then a+3 zeroes, then u mod 10. -/
theorem low_digits (a u : ℕ) : ∃ c : ℕ,
    9^(250*10^a*u) = 1+10^(a+4)*c ∧ c%10 = u%10 := by
  obtain ⟨m,hm⟩ := lift a
  obtain ⟨t,ht⟩ := expand (10^(a+4)) (1+10*m) u
  refine ⟨u*(1+10*m)+10^(a+4)*t,by rw [pow_mul,hm,ht],?_⟩
  rw [pow_succ]; simp [Nat.add_mod,Nat.mul_mod]

section
variable (token : ℕ → Fin 10 → List ℕ)
variable (htoken : ∀ k (d : Fin 10), token k d = Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k))
include htoken

private theorem tok_pos {k : ℕ} {d : Fin 10} (hd : d.val ≠ 0) : token k d = Nat.digits 10 (d.val^k) := by
  have hn : Nat.digits 10 (d.val^k) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (pow_ne_zero k hd)
  have hl : 1 ≤ (Nat.digits 10 (d.val^k)).length := List.length_pos_iff.mpr hn
  simp [htoken,Nat.digitsAppend,max_eq_right hl]

private theorem headtok (k : ℕ) (hk : k ≠ 0) (d : Fin 10) : ∃ t, token k d = (d.val^k%10)::t := by
  by_cases hd : d.val = 0
  · exact ⟨[],by simp [htoken,Nat.digitsAppend,hd,zero_pow hk]⟩
  · rw [tok_pos token htoken hd,Nat.digits_def' (by decide : 1 < 10) (Nat.pow_pos (Nat.pos_of_ne_zero hd))]; exact ⟨_,rfl⟩

private theorem kill (k t e : ℕ) (hk : k ≠ 0) (bad : ∀ d : Fin 10, d.val^k%10 ≠ e)
    (w : List ℕ) (v : List (Fin 10)) : List.replicate t 0 ++ e::w ≠ v.flatMap (token k) := by
  induction t generalizing v with
  | zero =>
    cases v with
    | nil => simp
    | cons d v => obtain ⟨l,hl⟩ := headtok token htoken k hk d; simp [hl, Ne.symm (bad d)]
  | succ t ih =>
    cases v with
    | nil => simp [List.replicate_succ]
    | cons d v =>
      obtain ⟨l,hl⟩ := headtok token htoken k hk d
      intro h
      have hh := congrArg List.head? h
      simp [List.replicate_succ,hl] at hh
      have hdvd : 10 ∣ d.val^k := Nat.dvd_of_mod_eq_zero (by omega)
      have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans hdvd)
      have h5 := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans hdvd)
      have hd : d.val = 0 := by have := d.isLt; omega
      have h0 : token k d = [0] := by simp [htoken,Nat.digitsAppend,hd,zero_pow hk]
      apply ih v; simpa [List.replicate_succ,h0] using h

omit htoken in
private theorem square_digit (n : ℕ) : n^2%10 ≠ 3 ∧ n^2%10 ≠ 7 := by
  rw [Nat.pow_mod]; have h := Nat.mod_lt n (by decide : 0<10); interval_cases (n%10) <;> decide
omit htoken in
private theorem fourth_digit (n : ℕ) : n^4%10 ≠ 9 := by
  rw [Nat.pow_mod]; have h := Nat.mod_lt n (by decide : 0<10); interval_cases (n%10) <;> decide

theorem family (a u : ℕ) (hu : u%10 = 3 ∨ u%10 = 7 ∨ (0<a ∧ u%10 = 9)) :
    let f := token (250*10^a*u)
    ∀ v w : List (Fin 10), (f 9).drop 1 ++ v.flatMap f ≠ w.flatMap f := by
  let k := 250*10^a*u
  have hu0 : 0<u := by rcases hu with h|h|⟨_,h⟩ <;> omega
  have hk : k ≠ 0 := by dsimp [k]; positivity
  obtain ⟨c,hc,he⟩ := low_digits a u
  have hc0 : 0<c := by rcases hu with h|h|⟨_,h⟩ <;> omega
  have low : (token k 9).drop 1 = List.replicate (a+3) 0 ++ (u%10)::Nat.digits 10 (c/10) := by
    rw [tok_pos token htoken (by decide : (9:Fin 10).val ≠ 0)]
    change (Nat.digits 10 (9^(250*10^a*u))).drop 1 = _
    rw [hc,show 10^(a+4)*c = 10*(10^(a+3)*c) by ring,Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    simp only [List.drop_succ_cons,List.drop_zero]; rw [Nat.digits_base_pow_mul (by decide) hc0,Nat.digits_def' (by decide) hc0,he]
  dsimp only
  intro v w; rw [low,List.append_assoc,List.cons_append]; apply kill token htoken _ _ _ hk
  intro d
  rcases hu with h|h|⟨ha,h⟩
  · rw [h,show k = (125*10^a*u)*2 by dsimp [k]; ring,pow_mul]; exact (square_digit _).1
  · rw [h,show k = (125*10^a*u)*2 by dsimp [k]; ring,pow_mul]; exact (square_digit _).2
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [h,show k = (625*10^b*u)*4 by dsimp [k]; ring,pow_mul]; exact fourth_digit _
end

/-- The first nonzero residual digit is 1, which can be consumed by the singleton token. -/
def H1 : Prop := ∀ a n : ℕ,
  let k := 250*10^a*(10*n+1)
  let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
  ∀ v w : List (Fin 10), (f 9).drop 1 ++ v.flatMap f ≠ w.flatMap f

/-- With exactly one factor of 2 in the exponent, a square token can start at digit 9. -/
def H2 : Prop := ∀ n : ℕ,
  let k := 250*(10*n+9)
  let f (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^k)).length) (d.val^k)
  ∀ v w : List (Fin 10), (f 9).drop 1 ++ v.flatMap f ≠ w.flatMap f

theorem main : H1 → H2 → OMA.R_mo_151131_R1.H2 := by
  intro h1 h2 k hk hev hbalance
  let token (j : ℕ) (d : Fin 10) := Nat.digitsAppend 10 (max 1 (Nat.digits 10 (d.val^j)).length) (d.val^j)
  apply (OMA.R_mo_151131_R1.residual_certificate_iff (token k) _ ⟨9,List.drop_suffix 1 _⟩).mp
  have hk0 : k ≠ 0 := by omega
  have hv2 : 1 ≤ padicValNat 2 k := one_le_padicValNat_of_dvd hk0 (even_iff_two_dvd.mp hev)
  obtain ⟨a,ha⟩ : ∃ a, padicValNat 2 k = a+1 := ⟨padicValNat 2 k - 1,by omega⟩
  have hb : padicValNat 5 k = a+3 := by omega
  have d2 : 2^(a+1) ∣ k := (padicValNat_dvd_iff_le hk0).mpr ha.ge
  have d5 : 5^(a+3) ∣ k := (padicValNat_dvd_iff_le hk0).mpr hb.ge
  have cop : Nat.Coprime (2^(a+1)) (5^(a+3)) := ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  obtain ⟨u,hu⟩ := cop.mul_dvd_of_dvd_of_dvd d2 d5
  have no2 : ¬ 2 ∣ u := by
    rintro ⟨t,ht⟩; apply pow_succ_padicValNat_not_dvd (p:=2) hk0
    exact ⟨5^(a+3)*t,by rw [ha,hu,ht]; ring⟩
  have no5 : ¬ 5 ∣ u := by
    rintro ⟨t,ht⟩; apply pow_succ_padicValNat_not_dvd (p:=5) hk0
    exact ⟨2^(a+1)*t,by rw [hb,hu,ht]; ring⟩
  have hku : k = 250*10^a*u := by rw [hu,show 10 = 2*5 by decide,mul_pow]; ring
  rw [hku]
  by_cases h : u%10 = 1
  · simpa only [token,show 10*(u/10)+1 = u by omega] using h1 a (u/10)
  by_cases hn : a = 0 ∧ u%10 = 9
  · obtain ⟨rfl,hu9⟩ := hn
    simpa only [token,pow_zero,mul_one,show 10*(u/10)+9 = u by omega] using h2 (u/10)
  apply family token (fun _ _ => rfl); omega

end OMA.R_mo_151131_R1_H2_R1
