import OMAReductions.R_Erdos647_erdos_647_R3

-- Credit: @ordinarybob

/-!
For Erdős 647, sharp powers of the divisor count bound the offsets that require
inspection. For n above 24, its first two offsets pass exactly when n equals
2q+2 for a Sophie Germain prime q. Nine early offsets on the necessary 360360 progression have exact
primality tests. We characterize all six residues modulo 17 surviving finite
paired-divisor sieves, and prove simultaneous avoidance of any prescribed
finite set of primes above 13 in these sieves.
-/

namespace OMA.R_Erdos647_erdos_647_R3_H2_R1

open ArithmeticFunction.sigma

private def bonus (p m : ℕ) (c : ℚ) : ℚ := if p∣m then c else 1
private def correction (m : ℕ) := bonus 2 m 8 * bonus 3 m 3 * bonus 5 m (8/5) * bonus 7 m (8/7)

private theorem bonus_mul {p a b : ℕ} (hp : p.Prime) (cop : a.Coprime b) (c : ℚ) :
    bonus p (a*b) c = bonus p a c * bonus p b c := by
  have separated : ¬ (p∣a ∧ p∣b) := by
    rintro ⟨x,y⟩
    have bad := Nat.dvd_gcd x y
    rw [cop.gcd_eq_one] at bad
    exact hp.not_dvd_one bad
  by_cases ha : p∣a <;> by_cases hb : p∣b <;> simp_all [bonus,hp.dvd_mul]

private theorem correction_mul {a b : ℕ} (cop : a.Coprime b) :
    correction (a*b)=correction a*correction b := by
  unfold correction
  rw [bonus_mul (by decide : Nat.Prime 2) cop,bonus_mul (by decide : Nat.Prime 3) cop,
      bonus_mul (by decide : Nat.Prime 5) cop,bonus_mul (by decide : Nat.Prime 7) cop]
  ring

private theorem bonus_prime_power {p t a : ℕ} (ht : t.Prime) (hp : p.Prime) (ha : 0<a) (c : ℚ) :
    bonus t (p^a) c = if t=p then c else 1 := by
  unfold bonus
  have eq : t∣p^a ↔ t=p := by
    constructor
    · intro h
      exact (Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow h) |>.resolve_left ht.ne_one
    · rintro rfl
      exact dvd_pow_self _ ha.ne'
  simp only [eq]

private theorem extend_cube (p : ℕ) (c : ℚ) (hp : 2≤p)
    (first : ∀ a : Fin 4, ((a.val:ℚ)+1)^3 ≤ c*(p:ℚ)^a.val) :
    ∀ a : ℕ, ((a:ℚ)+1)^3 ≤ c*(p:ℚ)^a := by
  intro a
  by_cases small : a<3
  · exact first ⟨a,by omega⟩
  have lower : 3≤a := by omega
  induction a,lower using Nat.le_induction with
  | base => exact first ⟨3,by decide⟩
  | succ a ha ih =>
    have big : (3:ℚ)≤a := by exact_mod_cast ha
    have bound := ih (by omega)
    have cubic : ((a:ℚ)+2)^3 ≤ 2*((a:ℚ)+1)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ (a:ℚ)^2+3*a+3 by positivity)]
    have pp : (2:ℚ)≤p := by exact_mod_cast hp
    calc
      _ = ((a:ℚ)+2)^3 := by push_cast; ring
      _ ≤ ((a:ℚ)+1)^3*(p:ℚ) := cubic.trans (by nlinarith [mul_le_mul_of_nonneg_left pp (show 0 ≤ ((a:ℚ)+1)^3 by positivity)])
      _ ≤ (c*(p:ℚ)^a)*(p:ℚ) := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ (p:ℚ) a,mul_assoc]

private theorem cube_pp {p a : ℕ} (hp : p.Prime) (ha : 0<a) :
    ((a:ℚ)+1)^3 ≤ correction (p^a) * (p:ℚ)^a := by
  unfold correction
  rw [bonus_prime_power (by decide : Nat.Prime 2) hp ha,
      bonus_prime_power (by decide : Nat.Prime 3) hp ha,
      bonus_prime_power (by decide : Nat.Prime 5) hp ha,
      bonus_prime_power (by decide : Nat.Prime 7) hp ha]
  by_cases small : p<8
  · have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      have test : ∀ x : Fin 8, x.val.Prime → x.val=2 ∨ x.val=3 ∨ x.val=5 ∨ x.val=7 := by decide
      exact test ⟨p,small⟩ hp
    rcases cases with rfl|rfl|rfl|rfl <;> norm_num <;>
      apply extend_cube _ _ (by decide) <;> intro k <;> fin_cases k <;> norm_num
  · have large : 8≤p := by omega
    have h2 : 2≠p := by omega
    have h3 : 3≠p := by omega
    have h5 : 5≠p := by omega
    have h7 : 7≠p := by omega
    simp only [h2,h3,h5,h7,if_false,one_mul]
    have base := extend_cube 8 1 (by decide) (by intro k; fin_cases k <;> norm_num) a
    have le : (8:ℚ)≤p := by exact_mod_cast large
    exact (by simpa using base : ((a:ℚ)+1)^3 ≤ (8:ℚ)^a).trans (pow_le_pow_left₀ (by norm_num) le _)

private theorem correction_pos (m : ℕ) : 0<correction m := by
  unfold correction bonus
  repeat' split <;> norm_num

theorem divisor_cube_sharp (m : ℕ) : 35*m.divisors.card^3 ≤ 1536*m := by
  have bound (m : ℕ) : (m.divisors.card:ℚ)^3 ≤ correction m*(m:ℚ) := by
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => norm_num [correction,bonus]
    | prime_pow p a hp ha =>
      have card : (p^a).divisors.card = a+1 := by
        simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
      rw [card,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      exact cube_pp hp ha
    | coprime a b _ _ cop ia ib =>
      rw [cop.card_divisors_mul,correction_mul cop,Nat.cast_mul,Nat.cast_mul,mul_pow]
      calc
        _ ≤ (correction a*(a:ℚ))*(correction b*(b:ℚ)) := mul_le_mul ia ib (by positivity) (mul_pos (correction_pos _) (by positivity)).le
        _ = _ := by ring
  have cap : correction m ≤ (1536:ℚ)/35 := by
    unfold correction bonus
    repeat' split <;> norm_num
  have q := (bound m).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg m))
  exact_mod_cast (show (35:ℚ)*(m.divisors.card:ℚ)^3 ≤ 1536*(m:ℚ) by linarith only [q])


/-- The constant is attained at 2520. -/
theorem divisor_cube_attained : 35*(2520:ℕ).divisors.card^3=1536*2520 := by
  have h (p i : ℕ) (hp : p.Prime) : (p^i).divisors.card=i+1 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=i) hp
  have product : 2520=8*(9*(5*7)) := by decide
  rw [product,(show Nat.Coprime 8 (9*(5*7)) by decide).card_divisors_mul,
      (show Nat.Coprime 9 (5*7) by decide).card_divisors_mul,
      (show Nat.Coprime 5 7 by decide).card_divisors_mul]
  change 35*((2^3:ℕ).divisors.card*((3^2:ℕ).divisors.card*((5^1:ℕ).divisors.card*(7^1:ℕ).divisors.card)))^3=1536*2520
  rw [h 2 3 (by decide),h 3 2 (by decide),h 5 1 (by decide),h 7 1 (by decide)]
  decide

theorem cubic_tail {m k : ℕ} (cut : 1536*m≤35*(k+2)^3) : m.divisors.card≤k+2 := by
  by_contra! bigger
  have power := Nat.pow_lt_pow_left bigger (by decide : 3≠0)
  have v := divisor_cube_sharp m
  omega

private theorem power_increment (h x : ℕ) (hx : 1≤x) :
    ((x:ℚ)+1)^h*x ≤ (x:ℚ)^h * ((x:ℚ)+(2:ℚ)^h-1) := by
  have xone : (1:ℚ)≤x := by exact_mod_cast hx
  induction h with
  | zero => simp
  | succ h ih =>
    have b : (1:ℚ) ≤ 2^h := one_le_pow₀ (by norm_num)
    have order := mul_nonneg (sub_nonneg.mpr xone) (sub_nonneg.mpr b)
    calc
      _ = (((x:ℚ)+1)^h*x)*((x:ℚ)+1) := by rw [pow_succ]; ring
      _ ≤ ((x:ℚ)^h*((x:ℚ)+2^h-1))*((x:ℚ)+1) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (x:ℚ)^h * (((x:ℚ)+2^h-1)*((x:ℚ)+1)) := by ring
      _ ≤ (x:ℚ)^h * ((x:ℚ)*((x:ℚ)+2^(h+1)-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_succ]
        linarith only [order]
      _ = _ := by rw [pow_succ (x:ℚ)]; ring

private theorem increment_le_double (h x : ℕ) (large : 2^h ≤ x) : (x+1)^h ≤ 2*x^h := by
  have one : 1≤2^h := Nat.one_le_pow _ _ (by decide)
  have low : (2:ℚ)^h ≤ x := by exact_mod_cast large
  have p := power_increment h x (by omega)
  have xp : 0<(x:ℚ) := by exact_mod_cast (show 0<x by omega)
  have scaled : (((x:ℚ)+1)^h)*(x:ℚ) ≤ (2*(x:ℚ)^h)*(x:ℚ) := by
    calc
      _ ≤ _ := p
      _ ≤ (x:ℚ)^h*((x:ℚ)+(x:ℚ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right scaled xp)

private theorem exponent_cut (h p a B : ℕ) (base : B=2^h) (hp : 2≤p) (large : B≤a) :
    p^B*(a+1)^h ≤ p^a*(B+1)^h := by
  induction a,large using Nat.le_induction with
  | base => rfl
  | succ a l ih =>
    have next := increment_le_double h (a+1) (by omega)
    calc
      _ ≤ p^B*(2*(a+1)^h) := Nat.mul_le_mul_left _ next
      _ = 2*(p^B*(a+1)^h) := by ring
      _ ≤ p*(p^a*(B+1)^h) := Nat.mul_le_mul hp ih
      _ = _ := by rw [pow_succ p a]; ring

private def searchModulus (h : ℕ) := (2^h).factorial^(2^h)

theorem finite_divisor_extremum (h m : ℕ) (exponent : h≠0) :
    ∃ d : ℕ, 0<d ∧ d∣m ∧ d∣searchModulus h ∧ m.divisors.card^h*d ≤ d.divisors.card^h*m := by
  let B := 2^h
  have primeCount (p a : ℕ) (hp : p.Prime) : (p^a).divisors.card=a+1 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨1,by decide,one_dvd _,one_dvd _,by simp [exponent]⟩
  | one => exact ⟨1,by decide,dvd_rfl,one_dvd _,by simp⟩
  | prime_pow p a hp ha =>
    rw [primeCount _ _ hp]
    by_cases high : B≤p
    · refine ⟨1,by decide,one_dvd _,one_dvd _,?_⟩
      simp only [Nat.divisors_one,Finset.card_singleton,one_pow,one_mul,mul_one]
      have e : a+1 ≤ 2^a := a.lt_two_pow_self
      calc
        (a+1)^h ≤ (2^a)^h := Nat.pow_le_pow_left e _
        _ = B^a := by dsimp [B]; rw [←pow_mul,←pow_mul,mul_comm]
        _ ≤ p^a := Nat.pow_le_pow_left high _
    · let k := min a B
      refine ⟨p^k,pow_pos hp.pos _,pow_dvd_pow _ (min_le_left _ _),?_,?_⟩
      · apply dvd_trans (pow_dvd_pow p (min_le_right a B))
        exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (by omega : p≤B)) _
      · rw [primeCount _ _ hp]
        by_cases small : a≤B
        · simp [k,Nat.min_eq_left small,mul_comm]
        · have big : B≤a := by omega
          simpa [k,Nat.min_eq_right big,mul_comm] using exponent_cut h p a B rfl hp.two_le big
  | coprime a b _ _ cop ia ib =>
    obtain ⟨c,hc,ca,cm,cl⟩ := ia
    obtain ⟨d,hd,db,dm,dl⟩ := ib
    have cd : c.Coprime d := (cop.of_dvd_left ca).of_dvd_right db
    refine ⟨c*d,Nat.mul_pos hc hd,Nat.mul_dvd_mul ca db,cd.mul_dvd_of_dvd_of_dvd cm dm,?_⟩
    rw [cop.card_divisors_mul,cd.card_divisors_mul,mul_pow,mul_pow]
    calc
      _ = (a.divisors.card^h*c)*(b.divisors.card^h*d) := by ring
      _ ≤ (c.divisors.card^h*a)*(d.divisors.card^h*b) := Nat.mul_le_mul cl dl
      _ = _ := by ring


/-- A sharp global bound for every positive exponent has a finite extremizer. -/
theorem global_divisor_extremizer (h : ℕ) (positive : h≠0) :
    ∃ d ∈ (searchModulus h).divisors, ∀ m : ℕ, m.divisors.card^h*d ≤ d.divisors.card^h*m := by
  have mp : 0<searchModulus h := pow_pos (Nat.factorial_pos _) _
  let S := (searchModulus h).divisors
  let score (x : ℕ) : ℚ := ((x.divisors.card:ℚ)^h)/(x:ℚ)
  have nonempty : S.Nonempty := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,mp.ne'⟩⟩
  obtain ⟨d,hd,best⟩ := Finset.exists_max_image S score nonempty
  refine ⟨d,hd,?_⟩
  intro m
  obtain ⟨t,tp,_,tm,bound⟩ := finite_divisor_extremum h m positive
  have ht : t∈S := Nat.mem_divisors.mpr ⟨tm,mp.ne'⟩
  have ratio := best t ht
  have dp := Nat.pos_of_mem_divisors hd
  have tq : 0<(t:ℚ) := by exact_mod_cast tp
  have dq : 0<(d:ℚ) := by exact_mod_cast dp
  have cross := (div_le_div_iff₀ tq dq).mp ratio
  have cb : t.divisors.card^h*d ≤ d.divisors.card^h*t := by exact_mod_cast cross
  refine Nat.le_of_mul_le_mul_right (?_ : (m.divisors.card^h*d)*t ≤ (d.divisors.card^h*m)*t) tp
  calc
      _ = (m.divisors.card^h*t)*d := by ring
      _ ≤ (t.divisors.card^h*m)*d := Nat.mul_le_mul_right _ bound
      _ = (t.divisors.card^h*d)*m := by ring
      _ ≤ (d.divisors.card^h*t)*m := Nat.mul_le_mul_right _ cb
      _ = _ := by ring

private def finiteEnvelope (m k : ℕ) : Prop :=
  ∃ h : ℕ, 0<h ∧ ∀ d∈(searchModulus h).divisors, d.divisors.card^h*m≤(k+2)^h*d

theorem finite_envelope_sound {m k : ℕ} (cert : finiteEnvelope m k) : m.divisors.card ≤ k+2 := by
  obtain ⟨h,hp,cap⟩ := cert
  obtain ⟨t,tp,_,tm,bound⟩ := finite_divisor_extremum h m hp.ne'
  have mp : 0<searchModulus h := pow_pos (Nat.factorial_pos _) _
  have endpt := cap t (Nat.mem_divisors.mpr ⟨tm,mp.ne'⟩)
  have power : m.divisors.card^h ≤ (k+2)^h := Nat.le_of_mul_le_mul_right (bound.trans endpt) tp
  by_contra! bigger
  exact (Nat.not_lt_of_ge power) (Nat.pow_lt_pow_left bigger hp.ne')


private noncomputable def gain (h a : ℕ) : ℚ := (((a:ℚ)+2)/((a:ℚ)+1))^h
private noncomputable def score (p h a : ℕ) : ℚ := ((a:ℚ)+1)^h / (p:ℚ)^a

private theorem gain_antitone (h : ℕ) : Antitone (gain h) := by
  intro x y le
  dsimp [gain]
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [Nat.cast_le (α:=ℚ).mpr le]

private theorem score_step (h p a : ℕ) (hp : 0<p) : score p h (a+1)=score p h a*(gain h a/(p:ℚ)) := by
  have x : ((a:ℚ)+1)^h ≠ 0 := by positivity
  have y : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [score,gain,Nat.cast_add,Nat.cast_one,div_pow,pow_succ (p:ℚ) a]
  rw [show (a:ℚ)+1+1=a+2 by ring]
  field_simp

private theorem prime_power_max (h p e : ℕ) (hp : 0<p)
    (left : p*e^h≤(e+1)^h) (right : (e+2)^h≤p*(e+1)^h) (a : ℕ) :
    score p h a ≤ score p h e := by
  have pp : 0<(p:ℚ) := by exact_mod_cast hp
  have spos (i : ℕ) : 0 ≤ score p h i := by unfold score; positivity
  have down : gain h e≤p := by
    unfold gain
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast right
  have up (i : ℕ) (lo : i<e) : (p:ℚ)≤gain h i := by
    obtain ⟨j,rfl⟩ : ∃ j, e=j+1 := ⟨e-1,by omega⟩
    apply le_trans _ (gain_antitone h (show i≤j by omega))
    unfold gain
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    have hl : (p:ℚ)*((j:ℚ)+1)^h ≤ ((j:ℚ)+1+1)^h := by exact_mod_cast left
    simpa only [show (j:ℚ)+1+1=j+2 by ring] using hl
  by_cases small : a≤e
  · have chain (k : ℕ) : a+k≤e → score p h a ≤ score p h (a+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro bound
        apply (ih (by omega)).trans
        rw [show a+(k+1)=a+k+1 by omega,score_step h p (a+k) hp]
        exact le_mul_of_one_le_right (spos _) ((one_le_div pp).2 (up _ (by omega)))
    simpa [Nat.add_sub_of_le small] using chain (e-a) (by omega)
  · have chain (k : ℕ) : score p h (e+k) ≤ score p h e := by
      induction k with
      | zero => simp
      | succ k ih =>
        apply le_trans _ ih
        rw [show e+(k+1)=e+k+1 by omega,score_step h p (e+k) hp]
        exact mul_le_of_le_one_right (spos _) ((div_le_one pp).2 ((gain_antitone h (by omega : e≤e+k)).trans down))
    simpa [Nat.add_sub_of_le (by omega : e≤a)] using chain (a-e)

private def primeSupport (h : ℕ) := (Finset.range (2^h)).filter Nat.Prime
private noncomputable def boundFactor (h : ℕ) (E : ℕ→ℕ) (p m : ℕ) :=
  if p∣m then score p h (E p) else 1
private noncomputable def partialProduct (h : ℕ) (E : ℕ→ℕ) (m : ℕ) :=
  ∏ p ∈ primeSupport h, boundFactor h E p m

theorem primewise_divisor_bound (h : ℕ) (hz : 0<h) (E : ℕ→ℕ)
    (optimal : ∀ p∈primeSupport h, p*(E p)^h≤(E p+1)^h ∧ (E p+2)^h≤p*(E p+1)^h)
    (m : ℕ) : (m.divisors.card:ℚ)^h ≤ (m:ℚ) * ∏ p ∈ primeSupport h, score p h (E p) := by
  classical
  have localBound (p : ℕ) (inS : p∈primeSupport h) (a : ℕ) := prime_power_max h p (E p)
    (Finset.mem_filter.mp inS).2.pos (optimal p inS).1 (optimal p inS).2 a
  have good (p : ℕ) (inS : p∈primeSupport h) : (1:ℚ) ≤ score p h (E p) := by
    simpa [score] using localBound p inS 0
  have pos (p m : ℕ) (inS : p∈primeSupport h) : 0≤boundFactor h E p m := by
    unfold boundFactor
    split
    · exact zero_le_one.trans (good p inS)
    · norm_num
  have productBound (m : ℕ) : (m.divisors.card:ℚ)^h ≤ (m:ℚ)*partialProduct h E m := by
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => simp [hz.ne']
    | one =>
      have ones (p : ℕ) (inp : p∈primeSupport h) : boundFactor h E p 1=1 := by
        simp [boundFactor,(Finset.mem_filter.mp inp).2.not_dvd_one]
      simp [partialProduct,Finset.prod_eq_one ones]
    | prime_pow p a hp ha =>
      have val : (p^a).divisors.card=a+1 := by
        simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
      rw [val,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      have off (t : ℕ) (inp : t∈primeSupport h) (diff : t≠p) : boundFactor h E t (p^a)=1 := by
        have pt := (Finset.mem_filter.mp inp).2
        have nd : ¬ t∣p^a := by
          intro bad
          exact diff ((Nat.dvd_prime hp).mp (pt.dvd_of_dvd_pow bad) |>.resolve_left pt.ne_one)
        simp [boundFactor,nd]
      by_cases inp : p∈primeSupport h
      · have product : partialProduct h E (p^a)=score p h (E p) := by
          unfold partialProduct
          rw [Finset.prod_eq_single p (fun t ht ne => off t ht ne) (by simp [inp])]
          simp [boundFactor,dvd_pow_self p ha.ne']
        rw [product,mul_comm]
        exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) _)).mp (localBound _ inp a)
      · have high : 2^h≤p := by
          by_contra! less
          exact inp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr less,hp⟩)
        have product : partialProduct h E (p^a)=1 := Finset.prod_eq_one fun t ht => off _ ht (fun he => inp (he ▸ ht))
        rw [product,mul_one]
        have natBound : (a+1)^h≤p^a :=
          calc _ ≤ (2^a)^h := Nat.pow_le_pow_left a.lt_two_pow_self _
               _ = (2^h)^a := by rw [←pow_mul,←pow_mul,mul_comm]
               _ ≤ _ := Nat.pow_le_pow_left high _
        exact_mod_cast natBound
    | coprime a b _ _ cop ia ib =>
      have mult : partialProduct h E (a*b)=partialProduct h E a*partialProduct h E b := by
        unfold partialProduct
        rw [←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p inp
        have prime := (Finset.mem_filter.mp inp).2
        have apart : ¬(p∣a ∧ p∣b) := by
          rintro ⟨al,bl⟩
          have bad := Nat.dvd_gcd al bl
          rw [cop.gcd_eq_one] at bad
          exact prime.not_dvd_one bad
        by_cases x : p∣a <;> by_cases y : p∣b <;> simp_all [boundFactor,prime.dvd_mul]
      rw [cop.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,mul_pow,mult]
      have ap : 0≤partialProduct h E a := Finset.prod_nonneg fun p hp => pos p a hp
      calc
        _ ≤ ((a:ℚ)*partialProduct h E a)*((b:ℚ)*partialProduct h E b) :=
          mul_le_mul ia ib (by positivity) (mul_nonneg (Nat.cast_nonneg _) ap)
        _ = _ := by ring
  apply (productBound m).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.prod_le_prod (fun p hp => pos _ _ hp)
  intro p hp
  by_cases dvd : p∣m
  · simp [boundFactor,dvd]
  · simpa [boundFactor,dvd] using good p hp


private theorem certified_factor_count (L : List (ℕ×ℕ))
    (prime : L.all (fun t => decide t.1.Prime)=true)
    (cop : (L.map (fun t : ℕ×ℕ => t.1^t.2)).Pairwise Nat.Coprime) :
    (L.map (fun t : ℕ×ℕ => t.1^t.2)).prod.divisors.card=(L.map (fun t : ℕ×ℕ => t.2+1)).prod := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at prime
    simp only [List.map_cons,List.pairwise_cons] at cop
    have separated := Nat.coprime_list_prod_right_iff.mpr cop.1
    have head : (t.1^t.2).divisors.card=t.2+1 := by
      simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=t.2) prime.1
    simp only [List.map_cons,List.prod_cons,separated.card_divisors_mul,head,ih prime.2 cop.2]

private def quarticExponent : ℕ→ℕ
    | 2 => 5
    | 3 => 3
    | 5 => 2
    | _ => 1

theorem quartic_bound (m : ℕ) : 25025*m.divisors.card^4 ≤ 127401984*m := by
  have table : ∀ p : Fin 16, p.val.Prime →
      p.val*(quarticExponent p.val)^4≤(quarticExponent p.val+1)^4 ∧
      (quarticExponent p.val+2)^4≤p.val*(quarticExponent p.val+1)^4 := by decide
  have bound := primewise_divisor_bound 4 (by decide) quarticExponent
    (fun p hp => table ⟨p,Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩ (Finset.mem_filter.mp hp).2) m
  have constant : (∏ p ∈ primeSupport 4, score p 4 (quarticExponent p))=(127401984:ℚ)/25025 := by
    have primes : primeSupport 4=({2,3,5,7,11,13} : Finset ℕ) := by decide
    rw [primes]
    norm_num [score,quarticExponent,Finset.prod_insert]
  rw [constant] at bound
  exact_mod_cast (show (25025:ℚ)*(m.divisors.card:ℚ)^4≤127401984*(m:ℚ) by linarith only [bound])

theorem quartic_attained : 25025*(21621600:ℕ).divisors.card^4=127401984*21621600 := by
  let L : List (ℕ×ℕ) := [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]
  have count := certified_factor_count L (by decide) (by decide)
  have value : (L.map (fun t : ℕ×ℕ => t.1^t.2)).prod=21621600 := by decide
  have divisors : (L.map (fun t : ℕ×ℕ => t.2+1)).prod=576 := by decide
  rw [value,divisors] at count
  rw [count]
  decide

private def quinticExponent : ℕ→ℕ
    | 2 => 6
    | 3 => 4
    | 5 => 2
    | 7 => 2
    | _ => 1

theorem quintic_bound (m : ℕ) : 955049953*m.divisors.card^5 ≤ 16780370116608000*m := by
  have table : ∀ p : Fin 32, p.val.Prime →
      p.val*(quinticExponent p.val)^5≤(quinticExponent p.val+1)^5 ∧
      (quinticExponent p.val+2)^5≤p.val*(quinticExponent p.val+1)^5 := by decide
  have bound := primewise_divisor_bound 5 (by decide) quinticExponent
    (fun p hp => table ⟨p,Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩ (Finset.mem_filter.mp hp).2) m
  have constant : (∏ p ∈ primeSupport 5, score p 5 (quinticExponent p))=(16780370116608000:ℚ)/955049953 := by
    have primes : primeSupport 5=({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide
    rw [primes]
    norm_num [score,quinticExponent,Finset.prod_insert]
  rw [constant] at bound
  exact_mod_cast (show (955049953:ℚ)*(m.divisors.card:ℚ)^5≤16780370116608000*(m:ℚ) by linarith only [bound])

theorem quintic_attained : 955049953*(6064949221531200:ℕ).divisors.card^5=16780370116608000*6064949221531200 := by
  let L : List (ℕ×ℕ) := [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)]
  have count := certified_factor_count L (by decide) (by decide)
  have value : (L.map (fun t : ℕ×ℕ => t.1^t.2)).prod=6064949221531200 := by decide
  have divisors : (L.map (fun t : ℕ×ℕ => t.2+1)).prod=40320 := by decide
  rw [value,divisors] at count
  rw [count]
  decide


/-- A separable prime-power calculation certifies the earlier finite search
without enumerating all divisors of its modulus. -/
theorem envelope_of_primewise_bound {h m k : ℕ} (hp : 0<h) (E : ℕ→ℕ)
    (optimal : ∀ p∈primeSupport h, p*(E p)^h≤(E p+1)^h ∧ (E p+2)^h≤p*(E p+1)^h)
    (cut : (m:ℚ) * ∏ p ∈ primeSupport h, score p h (E p) ≤ ((k:ℚ)+2)^h) :
    finiteEnvelope m k := by
  refine ⟨h,hp,fun d _ => ?_⟩
  let C := ∏ p ∈ primeSupport h, score p h (E p)
  have tau := primewise_divisor_bound h hp E optimal d
  change (d.divisors.card:ℚ)^h ≤ (d:ℚ)*C at tau
  change (m:ℚ)*C≤((k:ℚ)+2)^h at cut
  have product : (d.divisors.card:ℚ)^h*(m:ℚ) ≤ ((k:ℚ)+2)^h*(d:ℚ) := by
    calc
      _ ≤ ((d:ℚ)*C)*(m:ℚ) := mul_le_mul_of_nonneg_right tau (Nat.cast_nonneg _)
      _ = ((m:ℚ)*C)*(d:ℚ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg _)
  exact_mod_cast product

private theorem numerical_envelope (h A B m k : ℕ) (positive : 0<h) (Bpos : 0<B)
    (universal : ∀ d : ℕ, B*d.divisors.card^h≤A*d)
    (cut : A*m≤B*(k+2)^h) : finiteEnvelope m k := by
  refine ⟨h,positive,fun d _ => ?_⟩
  refine Nat.le_of_mul_le_mul_right (?_ : (d.divisors.card^h*m)*B ≤ ((k+2)^h*d)*B) Bpos
  calc
    _ = (B*d.divisors.card^h)*m := by ring
    _ ≤ (A*d)*m := Nat.mul_le_mul_right _ (universal d)
    _ = (A*m)*d := by ring
    _ ≤ (B*(k+2)^h)*d := Nat.mul_le_mul_right _ cut
    _ = _ := by ring

theorem quartic_offset {m k : ℕ}
    (cut : 127401984*m≤25025*(k+2)^4) : finiteEnvelope m k :=
  numerical_envelope 4 127401984 25025 m k (by decide) (by decide) quartic_bound cut


theorem quintic_offset {m k : ℕ}
    (cut : 16780370116608000*m≤955049953*(k+2)^5) : finiteEnvelope m k :=
  numerical_envelope 5 16780370116608000 955049953 m k (by decide) (by decide) quintic_bound cut

private theorem prime_of_two_divisors {r : ℕ} (large : 1<r) (count : r.divisors.card ≤ 2) : r.Prime := by
  classical
  by_contra composite
  let p := r.minFac
  have lt : p<r := (Nat.not_prime_iff_minFac_lt (by omega)).mp composite
  have pp : 1<p := (Nat.minFac_prime (by omega : r≠1)).one_lt
  have S : ({1,p,r} : Finset ℕ) ⊆ r.divisors := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨Nat.minFac_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have size : ({1,p,r} : Finset ℕ).card=3 := by simp [pp.ne,lt.ne,large.ne]
  have bound := Finset.card_le_card S
  omega

private theorem nonsquare_prime_of_three {r : ℕ} (large : 1<r) (count : r.divisors.card≤3)
    (nonsquare : ∀ a : ℕ, r≠a*a) : r.Prime := by
  by_contra composite
  let p := r.minFac
  have lt : p<r := (Nat.not_prime_iff_minFac_lt (by omega)).mp composite
  have pp : p.Prime := Nat.minFac_prime (by omega : r≠1)
  obtain ⟨a,prod⟩ := Nat.minFac_dvd r
  change r=p*a at prod
  have big : 2≤a := by
    by_contra! bad
    have v := Nat.mul_le_mul_left p (show a≤1 by omega)
    rw [←prod,mul_one] at v; omega
  have pa : p≤a := Nat.minFac_le_of_dvd big ⟨p,by rw [prod,mul_comm]⟩
  have neq : a≠p := by intro same; exact nonsquare p (by simpa [same] using prod)
  have bound : p*p < r := by rw [prod]; exact Nat.mul_lt_mul_of_pos_left (by omega) pp.pos
  have lower := OMA.R_Erdos647_erdos_647_R3.divisor_pair_lower (Nat.minFac_dvd r) bound
  have two : p.divisors.card=2 := by simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) pp
  change 2*p.divisors.card ≤ r.divisors.card at lower
  omega

private theorem wheel_prime_at {n k : ℕ} (dvd : k∣n)
    (cop : k.Coprime (n/k-1)) (large : 1<n/k-1)
    (budget : k+2<3*k.divisors.card) (pass : (n-k).divisors.card≤k+2) : (n/k-1).Prime := by
  apply prime_of_two_divisors large
  have rep := Nat.div_mul_cancel dvd
  have shift : n-k=k*(n/k-1) := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm k (n/k),rep]
  rw [shift,cop.card_divisors_mul] at pass
  by_contra! bigger
  have bound := Nat.mul_le_mul_left k.divisors.card (show 3 ≤ (n/k-1).divisors.card by omega)
  rw [mul_comm k.divisors.card 3] at bound
  omega

private def nineOffsets : Finset ℕ := {1,2,3,4,5,6,8,10,12}

theorem six_prime_forms {n : ℕ} (large : 97368<n) (wheel : 360360∣n)
    (pass : ∀ k∈nineOffsets, (n-k).divisors.card≤k+2) :
    (n-1).Prime ∧ (n/2-1).Prime ∧ (n/3-1).Prime ∧ (n/4-1).Prime ∧ (n/6-1).Prime ∧ (n/12-1).Prime := by
  obtain ⟨t,rep⟩ := wheel
  have first : (n-1).Prime := by
    apply nonsquare_prime_of_three (by omega) (pass 1 (by decide))
    intro a eq
    have residue := congrArg (·%3) eq
    rw [Nat.mul_mod] at residue
    have cases := Nat.mod_lt a (by decide : 0<3)
    interval_cases a%3 <;> norm_num at residue <;> omega
  refine ⟨first,?_,?_,?_,?_,?_⟩
  all_goals
    apply wheel_prime_at (by omega) _ (by omega) (by decide) (pass _ (by decide))
  · rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]; omega
  · rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]; omega
  · change Nat.Coprime (2*2) _
    rw [Nat.coprime_mul_iff_left,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
    exact ⟨by omega,by omega⟩
  · change Nat.Coprime (2*3) _
    rw [Nat.coprime_mul_iff_left,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2),
      Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    exact ⟨by omega,by omega⟩
  · change Nat.Coprime ((2*2)*3) _
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2),
      Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    exact ⟨⟨by omega,by omega⟩,by omega⟩


private theorem eligible_prime {m d : ℕ} (_hd : 0<d) (dvd : d∣m)
    (large : 1 < m/d) (cop : d.Coprime (m/d)) (count : m.divisors.card<3*d.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ m=d*p := by
  have eq : m=d*(m/d) := by rw [mul_comm,Nat.div_mul_cancel dvd]
  have tau := congrArg (fun z : ℕ => z.divisors.card) eq
  rw [cop.card_divisors_mul] at tau
  refine ⟨m/d,prime_of_two_divisors large ?_,eq⟩
  by_contra! high
  have bd := Nat.mul_le_mul_left d.divisors.card (show 3≤(m/d).divisors.card by omega)
  rw [mul_comm d.divisors.card 3] at bd
  omega

private theorem eligible_nonsquare {m d : ℕ} (dvd : d∣m)
    (large : 1 < m/d) (cop : d.Coprime (m/d)) (count : m.divisors.card<4*d.divisors.card)
    (residue : (m/d)%3=2) : ∃ p : ℕ, p.Prime ∧ m=d*p := by
  have eq : m=d*(m/d) := by rw [mul_comm,Nat.div_mul_cancel dvd]
  have tau := congrArg (fun z : ℕ => z.divisors.card) eq
  rw [cop.card_divisors_mul] at tau
  refine ⟨m/d,nonsquare_prime_of_three large ?_ ?_,eq⟩
  · by_contra! high
    have bd := Nat.mul_le_mul_left d.divisors.card (show 4≤(m/d).divisors.card by omega)
    rw [mul_comm d.divisors.card 4] at bd
    omega
  · intro a square
    rw [square,Nat.mul_mod] at residue
    have cases := Nat.mod_lt a (by decide : 0<3)
    interval_cases a%3 <;> norm_num at residue

/-- Three further offsets have a prime cofactor with exactly two possible
small factors apiece. The divisibility tests determine which factor occurs. -/
theorem three_prime_cofactor_alternatives {n : ℕ} (large : 97368<n) (wheel : 360360∣n)
    (pass : ∀ k∈nineOffsets, (n-k).divisors.card≤k+2) :
    (∃ p : ℕ, p.Prime ∧ (n-5=5*p ∨ n-5=25*p)) ∧
    (∃ p : ℕ, p.Prime ∧ (n-8=8*p ∨ n-8=16*p)) ∧
    (∃ p : ℕ, p.Prime ∧ (n-10=10*p ∨ n-10=50*p)) := by
  obtain ⟨t,rep⟩ := wheel
  have reject (k d : ℕ) (mem : k∈nineOffsets) (size : d*d<n-k)
      (many : k+2<2*d.divisors.card) : ¬d∣n-k := by
    intro dvd
    exact (not_lt_of_ge ((OMA.R_Erdos647_erdos_647_R3.divisor_pair_lower dvd size).trans (pass _ mem))) many
  have counts (k d : ℕ) (mem : k∈nineOffsets) (budget : k+2<3*d.divisors.card) :
      (n-k).divisors.card<3*d.divisors.card := (pass _ mem).trans_lt budget
  refine ⟨?_,?_,?_⟩
  · have no := reject 5 125 (by decide) (by omega) (by decide)
    by_cases yes : 25∣n-5
    · obtain ⟨p,pp,eq⟩ := eligible_prime (by decide : 0<25) yes (by omega)
        (by change Nat.Coprime (5*5) _; rw [Nat.coprime_mul_iff_left,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]; exact ⟨by omega,by omega⟩)
        (counts 5 25 (by decide) (by decide))
      exact ⟨p,pp,Or.inr eq⟩
    · obtain ⟨p,pp,eq⟩ := eligible_nonsquare (d:=5) (m:=n-5) (by omega) (by omega)
        (by rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]; omega)
        ((pass 5 (by decide)).trans_lt (by decide)) (by omega)
      exact ⟨p,pp,Or.inl eq⟩
  · have no := reject 8 32 (by decide) (by omega) (by decide)
    by_cases yes : 16∣n-8
    · obtain ⟨p,pp,eq⟩ := eligible_prime (by decide : 0<16) yes (by omega)
        (by change Nat.Coprime (2^4) _; rw [Nat.coprime_pow_left_iff (by decide),Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]; omega)
        (counts 8 16 (by decide) (by decide))
      exact ⟨p,pp,Or.inr eq⟩
    · obtain ⟨p,pp,eq⟩ := eligible_prime (m:=n-8) (by decide : 0<8) (by omega) (by omega)
        (by change Nat.Coprime (2^3) _; rw [Nat.coprime_pow_left_iff (by decide),Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]; omega)
        (counts 8 8 (by decide) (by decide))
      exact ⟨p,pp,Or.inl eq⟩
  · have no := reject 10 250 (by decide) (by omega) (by decide)
    by_cases yes : 50∣n-10
    · obtain ⟨p,pp,eq⟩ := eligible_prime (by decide : 0<50) yes (by omega)
        (by change Nat.Coprime (2*(5*5)) _; rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,
              Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2),Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
            exact ⟨by omega,by omega,by omega⟩)
        (counts 10 50 (by decide) (by decide))
      exact ⟨p,pp,Or.inr eq⟩
    · obtain ⟨p,pp,eq⟩ := eligible_nonsquare (d:=10) (m:=n-10) (by omega) (by omega)
        (by change Nat.Coprime (2*5) _; rw [Nat.coprime_mul_iff_left,
              Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2),Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
            exact ⟨by omega,by omega⟩)
        ((pass 10 (by decide)).trans_lt (by decide)) (by omega)
      exact ⟨p,pp,Or.inl eq⟩


theorem divisors_submultiplicative (a b : ℕ) : (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  classical
  by_cases az : a=0
  · simp [az]
  by_cases bz : b=0
  · simp [bz]
  let P := a.divisors ×ˢ b.divisors
  let mul (v : ℕ×ℕ) := v.1*v.2
  have cover : (a*b).divisors ⊆ P.image mul := by
    intro d hd
    obtain ⟨x,y,hx,hy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,az⟩,
      Nat.mem_divisors.mpr ⟨hy,bz⟩⟩,eq.symm⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_image_le).trans_eq (Finset.card_product _ _))

private def primeSplit (m k : ℕ) : Prop :=
  ∃ d p : ℕ, p.Prime ∧ m=d*p ∧ 2*d.divisors.card≤k+2

theorem prime_split_sound {m k : ℕ} (cert : primeSplit m k) : m.divisors.card≤k+2 := by
  obtain ⟨d,p,hp,rfl,budget⟩ := cert
  have two : p.divisors.card=2 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) hp
  have bound := divisors_submultiplicative d p
  rw [two,Nat.mul_comm d.divisors.card 2] at bound
  exact bound.trans budget


/-- Above 24 the first two offset inequalities are exactly the Sophie Germain
condition on q=n/2-1. This applies before imposing any wheel. -/
theorem first_two_prime_test {n : ℕ} (large : 24<n) :
    ((n-1).divisors.card≤3 ∧ (n-2).divisors.card≤4) ↔
      ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ n=2*q+2 := by
  constructor
  · rintro ⟨first,second⟩
    have even : 2∣n := by
      by_contra bad
      have lower := OMA.R_Erdos647_erdos_647_R3.divisor_pair_lower
        (show 2∣n-1 by omega) (show 2*2<n-1 by omega)
      have size : (2:ℕ).divisors.card=2 := by decide
      omega
    have four : 4∣n := by
      by_contra bad
      have lower := OMA.R_Erdos647_erdos_647_R3.divisor_pair_lower
        (show 4∣n-2 by omega) (show 4*4<n-2 by omega)
      have size : (4:ℕ).divisors.card=3 := by decide
      omega
    let q := n/2-1
    have form : n=2*q+2 := by dsimp [q]; omega
    have qprime : q.Prime := by
      apply wheel_prime_at even _ (by omega : 1<n/2-1) (by decide) second
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
      omega
    have safe : (n-1).Prime := by
      apply nonsquare_prime_of_three (by omega) first
      intro a eq
      have residue := congrArg (·%4) eq
      rw [Nat.mul_mod] at residue
      have cases := Nat.mod_lt a (by decide : 0<4)
      interval_cases a%4 <;> norm_num at residue <;> omega
    exact ⟨q,qprime,(show n-1=2*q+1 by omega) ▸ safe,form⟩
  · rintro ⟨q,hq,hp,form⟩
    constructor
    · have eq : n-1=2*q+1 := by omega
      rw [eq]
      have val : (2*q+1).divisors.card=2 := by
        simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) hp
      omega
    · exact prime_split_sound (k:=2) ⟨2,q,hq,by omega,by decide⟩

/-- On the required wheel, primality of six fixed cofactors and three short
alternatives is exactly equivalent to passing the nine smallest selected offsets. -/
theorem nine_shift_prime_test {n : ℕ} (large : 97368<n) (wheel : 360360∣n) :
    (∀ k∈nineOffsets, (n-k).divisors.card≤k+2) ↔
    ((n-1).Prime ∧ (n/2-1).Prime ∧ (n/3-1).Prime ∧ (n/4-1).Prime ∧
      (n/6-1).Prime ∧ (n/12-1).Prime) ∧
    (∃ p : ℕ, p.Prime ∧ (n-5=5*p ∨ n-5=25*p)) ∧
    (∃ p : ℕ, p.Prime ∧ (n-8=8*p ∨ n-8=16*p)) ∧
    (∃ p : ℕ, p.Prime ∧ (n-10=10*p ∨ n-10=50*p)) := by
  constructor
  · exact fun pass => ⟨six_prime_forms large wheel pass,three_prime_cofactor_alternatives large wheel pass⟩
  rintro ⟨⟨c1,c2,c3,c4,c6,c12⟩,⟨p5,h5,t5⟩,⟨p8,h8,t8⟩,⟨p10,h10,t10⟩⟩ k hk
  have linear (j : ℕ) (pos : 0<j) (div : j∣n) (pr : (n/j-1).Prime) : (n-j).divisors.card≤j+2 := by
    apply prime_split_sound
    refine ⟨j,n/j-1,pr,?_,OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le pos⟩
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm j (n/j),Nat.div_mul_cancel div]
  simp only [nineOffsets,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_split_sound ⟨1,n-1,c1,by simp,by decide⟩
  · exact linear 2 (by decide) (dvd_trans (by decide : 2∣360360) wheel) c2
  · exact linear 3 (by decide) (dvd_trans (by decide : 3∣360360) wheel) c3
  · exact linear 4 (by decide) (dvd_trans (by decide : 4∣360360) wheel) c4
  · rcases t5 with a|b
    · exact prime_split_sound ⟨5,p5,h5,a,by decide⟩
    · exact prime_split_sound ⟨25,p5,h5,b,by decide⟩
  · exact linear 6 (by decide) (dvd_trans (by decide : 6∣360360) wheel) c6
  · rcases t8 with a|b
    · exact prime_split_sound ⟨8,p8,h8,a,by decide⟩
    · exact prime_split_sound ⟨16,p8,h8,b,by decide⟩
  · rcases t10 with a|b
    · exact prime_split_sound ⟨10,p10,h10,a,by decide⟩
    · exact prime_split_sound ⟨50,p10,h10,b,by decide⟩
  · exact linear 12 (by decide) (dvd_trans (by decide : 12∣360360) wheel) c12


theorem divisor_count_le_twice_sqrt (m : ℕ) : m.divisors.card ≤ 2 * m.sqrt := by
  classical
  let S := Finset.Icc 1 m.sqrt
  have cover : m.divisors ⊆ S ∪ S.image (m / ·) := by
    intro d hd
    have pos := Nat.pos_of_mem_divisors hd
    have dvd := Nat.dvd_of_mem_divisors hd
    have prod := Nat.div_mul_cancel dvd
    by_cases small : d ≤ m.sqrt
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨pos,small⟩)
    · have qpos : 0 < m/d := by
        by_contra! zero
        have eq : m/d=0 := Nat.eq_zero_of_le_zero zero
        rw [eq,zero_mul] at prod
        exact (Nat.mem_divisors.mp hd).2 prod.symm
      have qsmall : m/d ≤ m.sqrt := by
        by_contra! large
        have square := Nat.sqrt_lt.mp (show m.sqrt < m.sqrt+1 by omega)
        have lower := Nat.mul_le_mul (show m.sqrt+1 ≤ m/d by omega) (show m.sqrt+1 ≤ d by omega)
        omega
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨m/d,Finset.mem_Icc.mpr ⟨qpos,qsmall⟩,?_⟩
      exact Nat.div_eq_of_eq_mul_left qpos (by simpa [Nat.mul_comm] using prod.symm)
  have card : S.card=m.sqrt := by simp [S,Nat.card_Icc]
  calc
    _ ≤ (S ∪ S.image (m / ·)).card := Finset.card_le_card cover
    _ ≤ S.card + (S.image (m / ·)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left (Finset.card_image_le) _
    _ = _ := by rw [card]; omega

private theorem shifted_seventeen_bound {k s : ℕ} (hk : 0<k) (shift : s=2 ∨ s=3 ∨ s=4 ∨ s=6)
    (a : ℕ) (div : 17^a ∣ k+s) : 2*k.divisors.card*(a+1) ≤ k+2 := by
  have sl : 0<s ∧ s≤6 := by rcases shift with rfl|rfl|rfl|rfl <;> decide
  have big (a : ℕ) (ha : 2≤a) : (4*(a+1))^2+6≤17^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ 17 a]
      have inc := Nat.mul_le_mul_right 17 ih
      nlinarith only [inc,show 0≤a^2 by positivity,show 0≤a by omega]
  have tail (square : (4*(a+1))^2≤k) : 2*k.divisors.card*(a+1) ≤ k+2 := by
    have lower := Nat.le_sqrt'.2 square
    calc
      _ ≤ 2*(2*k.sqrt)*(a+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (divisor_count_le_twice_sqrt k))
      _ = k.sqrt*(4*(a+1)) := by ring
      _ ≤ k.sqrt*k.sqrt := Nat.mul_le_mul_left _ lower
      _ ≤ k := Nat.sqrt_le k
      _ ≤ _ := by omega
  match a with
  | 0 => simpa using OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk
  | 1 =>
    by_cases large : 64≤k
    · exact tail (by norm_num; omega)
    · have check : ∀ k : Fin 64, ∀ s : Fin 7, 0<k.val → (s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=6) →
          17∣k.val+s.val → 2*k.val.divisors.card*(1+1) ≤ k.val+2 := by decide
      exact check ⟨k,by omega⟩ ⟨s,by omega⟩ hk shift (by simpa using div)
  | a+2 =>
    have bound := big (a+2) (by omega)
    have size := Nat.le_of_dvd (show 0<k+s by omega) div
    exact tail (by omega)

/-- No sieve using finitely many paired small divisors can exclude any of
these four nonzero residue classes modulo 17. The witness can be arbitrarily
large for each prescribed modulus. -/
theorem four_residues_survive_paired_divisors (W T s : ℕ) (hw : 0<W)
    (shift : s=2 ∨ s=3 ∨ s=4 ∨ s=6) :
    ∃ n : ℕ, T<n ∧ 17∣n+s ∧ ¬17∣n ∧ (360360∣W → 360360∣n) ∧
      ∀ k d : ℕ, 0<k → k<n → d∣W → d∣n-k → 2*d.divisors.card ≤ k+2 := by
  let b := W.factorization 17
  let U := ordCompl[17] W
  let P := 17^(b+1)
  have hp : Nat.Prime 17 := by decide
  have posU : 0<U := Nat.ordCompl_pos 17 hw.ne'
  have posP : 0<P := pow_pos (by decide) _
  have base : 17∣P := dvd_pow_self _ (by omega)
  have sl : 0<s ∧ s≤6 := by rcases shift with rfl|rfl|rfl|rfl <;> decide
  have sizeP : s≤P := by have sz := Nat.le_of_dvd posP base; omega
  have cp : U.Coprime P := (Nat.coprime_ordCompl hp hw.ne').symm.pow_right _
  let x := Nat.chineseRemainder cp 0 (P-s)
  have ux : U∣x.val := Nat.modEq_zero_iff_dvd.mp x.property.1
  have px : P∣x.val+s := by
    have eq := x.property.2.add (Nat.ModEq.refl s)
    rw [Nat.sub_add_cancel sizeP] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  let n := x.val+(U*P)*(T+1)
  have step : 1≤U*P := Nat.mul_pos posU posP
  have large : T<n := by
    have ge := Nat.mul_le_mul_right (T+1) step
    dsimp only [n]; omega
  have un : U∣n := dvd_add ux ⟨P*(T+1),by ring⟩
  have pn : P∣n+s := by
    have add : n+s=(x.val+s)+P*(U*(T+1)) := by dsimp only [n]; ring
    rw [add]
    exact dvd_add px (dvd_mul_right _ _)
  have rs := base.trans pn
  have no : ¬17∣n := by intro bad; have z := Nat.dvd_sub rs bad; rw [Nat.add_sub_cancel_left] at z; have := Nat.le_of_dvd sl.1 z; omega
  have modulus : W∣U*P := by
    have sample : 17^b*U=W := Nat.ordProj_mul_ordCompl_eq_self W 17
    refine ⟨17,?_⟩
    dsimp only [P]
    rw [pow_succ,←sample]
    ring
  have force (w : 360360∣W) : 360360∣n :=
    ((((by decide : Nat.Coprime 360360 17).pow_right (b+1)).dvd_of_dvd_mul_right (w.trans modulus))).trans un
  refine ⟨n,large,rs,no,force,?_⟩
  intro k d hk before dw dn
  obtain ⟨u,v,uu,vp,decomp⟩ := exists_dvd_and_dvd_of_dvd_mul (dw.trans modulus)
  have ud : u∣d := ⟨v,decomp⟩
  have vd : v∣d := ⟨u,by rw [decomp,mul_comm]⟩
  have uk : u∣k := by
    have q := Nat.dvd_sub (uu.trans un) (ud.trans dn)
    simpa only [show n-(n-k)=k by omega] using q
  have vs : v∣k+s := by
    have q := Nat.dvd_sub (vp.trans pn) (vd.trans dn)
    simpa only [show n+s-(n-k)=k+s by omega] using q
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp vp
  have card : (17^a).divisors.card=a+1 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
  have small := Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' uk)
  calc
    2*d.divisors.card ≤ 2*(u.divisors.card*(17^a).divisors.card) := by
      rw [decomp]
      exact Nat.mul_le_mul_left _ (divisors_submultiplicative _ _)
    _ ≤ 2*(k.divisors.card*(a+1)) := by rw [card]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
    _ = 2*k.divisors.card*(a+1) := by ring
    _ ≤ _ := shifted_seventeen_bound hk shift a vs


private theorem log_product_bound (j : ℕ) (hj : 10≤j) :
    ((j+5)*(j+7))^2 ≤ 64*2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have ratio : 5*((j+1+5)*(j+1+7)) ≤ 7*((j+5)*(j+7)) := by
      nlinarith only [Nat.zero_le (j^2),hj]
    have sq := Nat.pow_le_pow_left ratio 2
    have bound := Nat.mul_le_mul_left 49 ih
    rw [pow_succ 2 j]
    nlinarith only [sq,bound,show 0≤2^j by omega]

private theorem dyadic_product_bound {t c b : ℕ} (large : 1024≤t)
    (twos : 2^c∣t+1) (seventeen : 17^b∣8*t+1) :
    ((c+4)*(b+1))^2 ≤ 4*t := by
  let j := Nat.log 2 t
  have lower : 2^j≤t := Nat.pow_log_le_self _ (by omega)
  have upper : t<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have jlarge : 10≤j := Nat.le_log_of_pow_le (by decide) (by simpa using large)
  have cpow := Nat.le_of_dvd (show 0<t+1 by omega) twos
  have bpow := Nat.le_of_dvd (show 0<8*t+1 by omega) seventeen
  have ce : c≤j+1 := by
    by_contra! bad
    have clash := Nat.pow_lt_pow_right (by decide : 1<2) bad
    omega
  have be : 4*b<j+4 := by
    have bp : 2^(4*b)≤17^b := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 2^4≤17) _
    have gap : 8*t+1<2^(j+4) := by rw [show j+4=(j+1)+3 by omega,pow_add]; norm_num; omega
    by_contra! bad
    have more := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  have co : 4*((c+4)*(b+1))≤(j+5)*(j+7) := by
    have mul := Nat.mul_le_mul (show c+4≤j+5 by omega) (show 4*(b+1)≤j+7 by omega)
    nlinarith only [mul]
  have sq := Nat.pow_le_pow_left co 2
  have bound := log_product_bound j jlarge
  nlinarith only [sq,bound,lower]

set_option maxRecDepth 8192 in
private theorem mixed_shift_tail {t c b : ℕ} (tp : 0<t) (odd : t%2=1)
    (twos : 2^c∣t+1) (seventeen : 17^b∣8*t+1) :
    2*t.divisors.card*(c+4)*(b+1)≤8*t+2 := by
  have square_case (bd : ((c+4)*(b+1))^2≤4*t) : 2*t.divisors.card*(c+4)*(b+1)≤8*t+2 := by
    have combined := Nat.mul_le_mul (Nat.sqrt_le t) bd
    have sq : (t.sqrt*((c+4)*(b+1)))^2 ≤ (2*t)^2 := by nlinarith only [combined]
    have cmp : t.sqrt*((c+4)*(b+1))≤2*t := by
      by_contra! high
      exact (not_lt_of_ge sq) (Nat.pow_lt_pow_left high (by decide : 2≠0))
    have reduce := Nat.mul_le_mul_right ((c+4)*(b+1)) (divisor_count_le_twice_sqrt t)
    nlinarith only [reduce,cmp]
  by_cases large : 1024≤t
  · exact square_case (dyadic_product_bound large twos seventeen)
  have cp := Nat.le_of_dvd (show 0<t+1 by omega) twos
  have bp := Nat.le_of_dvd (show 0<8*t+1 by omega) seventeen
  have ce : c<11 := by
    by_contra! bad
    have big := Nat.pow_le_pow_right (by decide : 0<2) bad
    norm_num at big; omega
  have be : b<4 := by
    by_contra! bad
    have big := Nat.pow_le_pow_right (by decide : 0<17) bad
    norm_num at big; omega
  let special (v : ℕ) : Prop := v=1 ∨ v=3 ∨ v=5 ∨ v=7 ∨ v=15 ∨ v=19
  by_cases tiny : special t
  · have test : ∀ t : Fin 20, ∀ c : Fin 11, ∀ b : Fin 4, special t.val →
        2^c.val∣t.val+1 → 17^b.val∣8*t.val+1 → 2*t.val.divisors.card*(c.val+4)*(b.val+1)≤8*t.val+2 := by
        dsimp [special]; decide
    have less : t<20 := by rcases tiny with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact test ⟨t,less⟩ ⟨c,ce⟩ ⟨b,be⟩ tiny twos seventeen
  · apply square_case
    have test : ∀ t : Fin 1024, t.val%2=1 → ¬special t.val → ∀ c : Fin 11, 2^c.val∣t.val+1 →
        ∀ b : Fin 4, 17^b.val∣8*t.val+1 → ((c.val+4)*(b.val+1))^2≤4*t.val := by
        dsimp [special]; decide
    exact test ⟨t,by omega⟩ odd tiny ⟨c,ce⟩ twos ⟨b,be⟩ seventeen


/-- The finite wheel test eliminates eleven residues modulo 17 once n exceeds
166488. The largest divisor used is 408, at offset 24. -/
theorem necessary_seventeen_residues {n : ℕ} (large : 166488<n)
    (pass : ∀ k : ℕ, 0<k → k<n → (n-k).divisors.card≤k+2) :
    n%17=0 ∨ n%17=11 ∨ n%17=13 ∨ n%17=14 ∨ n%17=15 ∨ n%17=16 := by
  have wheel := OMA.R_Erdos647_erdos_647_R3.necessary_wheel (by omega) pass
  have out (k s : ℕ) (hk : 0<k) (sw : s∣360360) (sk : s∣k) (primeShift : 17∣n-k)
      (cop : s.Coprime 17) (size : (s*17)^2+k≤166488) (many : k+2<2*(s*17).divisors.card) : False := by
    have small := Nat.dvd_sub (sw.trans wheel) sk
    have dvd := cop.mul_dvd_of_dvd_of_dvd small primeShift
    have sq : (s*17)*(s*17)<n-k := by rw [←pow_two]; omega
    have lower := OMA.R_Erdos647_erdos_647_R3.divisor_pair_lower dvd sq
    exact (not_lt_of_ge (lower.trans (pass _ hk (by omega)))) many
  have bound := Nat.mod_lt n (by decide : 0<17)
  interval_cases r : n%17
  · simp
  · exact (out 1 1 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 2 2 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 3 3 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 4 2 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 5 5 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 6 6 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 24 24 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 8 4 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 9 9 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · exact (out 10 10 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · simp
  · exact (out 12 6 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
  · simp
  · simp
  · simp
  · simp


private theorem one_shift_outside_sixteen {k b : ℕ} (hk : 0<k) (off : k≠16)
    (div : 17^b∣k+1) : 2*k.divisors.card*(b+1)≤k+2 := by
  have tail (sq : (4*(b+1))^2≤k) : 2*k.divisors.card*(b+1)≤k+2 := by
    have lower := Nat.le_sqrt'.2 sq
    have card := Nat.mul_le_mul_right (b+1) (divisor_count_le_twice_sqrt k)
    have prod := Nat.mul_le_mul_left k.sqrt lower
    have sr := Nat.sqrt_le k
    nlinarith only [card,prod,sr]
  match b with
  | 0 => simpa using OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk
  | 1 =>
    by_cases size : 64≤k
    · exact tail (by norm_num; omega)
    · have finite : ∀ a : Fin 64, a.val≠16 → 0<a.val → 17∣a.val+1 →
          2*a.val.divisors.card*(1+1)≤a.val+2 := by decide
      exact finite ⟨k,by omega⟩ off hk (by simpa using div)
  | b+2 =>
    have growth (j : ℕ) (hj : 2≤j) : (4*(j+1))^2+1≤17^j := by
      induction j,hj using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [pow_succ 17 j]
        have inc := Nat.mul_le_mul_right 17 ih
        nlinarith only [inc,show 0≤j^2 by positivity,show 0≤j by omega]
    have bound := growth (b+2) (by omega)
    have upper := Nat.le_of_dvd (show 0<k+1 by omega) div
    exact tail (by omega)

private theorem mixed_divisors_bound {k u a b : ℕ} (hk : 0<k) (uk : u∣k) (odd : u.Coprime 2)
    (twos : 2^a∣k+8) (seventeen : 17^b∣k+1) :
    2*u.divisors.card*(a+1)*(b+1)≤k+2 := by
  by_cases small : a≤3
  · have dl : 2^a∣8 := pow_dvd_pow 2 small
    have dk : 2^a∣k := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub twos dl
    have cop := odd.pow_right a
    have all := cop.mul_dvd_of_dvd_of_dvd uk dk
    have card := Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' all)
    have pc : (2^a).divisors.card=a+1 := by
      simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) (by decide : Nat.Prime 2)
    rw [cop.card_divisors_mul,pc] at card
    by_cases special : k=16
    · subst k
      obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2) (m:=4)).mp uk
      have ue : e=0 := by
        by_contra! nz
        have du : 2∣u := eq ▸ dvd_pow_self _ nz
        exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mp odd.symm du
      have one : u=1 := by simp [eq,ue]
      have bound := Nat.le_of_dvd (by decide : 0<16+1) seventeen
      have bsmall : b≤1 := by
        by_contra! bad
        have bigger := Nat.pow_le_pow_right (by decide : 0<17) (show 2≤b by omega)
        norm_num at bigger
        omega
      rw [one]
      norm_num
      nlinarith only [Nat.mul_le_mul (show a+1≤4 by omega) (show b+1≤2 by omega)]
    · have total := one_shift_outside_sixteen hk special seventeen
      have bd := Nat.mul_le_mul_right (b+1) card
      nlinarith only [total,bd]
  · obtain ⟨c,ac⟩ : ∃ c, a=c+3 := ⟨a-3,by omega⟩
    have sixteen : 16∣k+8 := dvd_trans (pow_dvd_pow 2 (show 4≤a by omega)) twos
    have eight : 8∣k := by omega
    obtain ⟨t,kt⟩ := eight
    have tp : 0<t := by omega
    have tOdd : t%2=1 := by omega
    have c8 : u.Coprime 8 := odd.pow_right 3
    have ut : u∣t := c8.dvd_of_dvd_mul_left (kt ▸ uk)
    have cp : 2^c∣t+1 := by
      obtain ⟨v,hv⟩ := twos
      rw [ac,pow_add] at hv
      refine ⟨v,?_⟩
      norm_num at hv
      nlinarith only [kt,hv]
    have bp : 17^b∣8*t+1 := by simpa [kt] using seventeen
    have tail := mixed_shift_tail tp tOdd cp bp
    have cnt := Finset.card_le_card (Nat.divisors_subset_of_dvd tp.ne' ut)
    have prod := Nat.mul_le_mul_right ((c+4)*(b+1)) cnt
    rw [kt,ac]
    nlinarith only [prod,tail]

private theorem crt_scaled (U M s T : ℕ) (cp : U.Coprime M) (uPos : 0<U) (mPos : 0<M) (sm : s≤M) :
    ∃ n : ℕ, T<n ∧ U∣n ∧ M∣n+s := by
  let x := Nat.chineseRemainder cp 0 (M-s)
  have ux := Nat.modEq_zero_iff_dvd.mp x.property.1
  have eq := x.property.2.add (Nat.ModEq.refl s)
  rw [Nat.sub_add_cancel sm] at eq
  have mx := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  let n := x.val+U*M*(T+1)
  have ge := Nat.mul_le_mul_right (T+1) (show 1≤U*M from Nat.mul_pos uPos mPos)
  refine ⟨n,by dsimp [n]; omega,dvd_add ux ⟨M*(T+1),by ring⟩,?_⟩
  have add : n+s=(x.val+s)+M*(U*(T+1)) := by dsimp [n]; ring
  rw [add]
  exact dvd_add mx (dvd_mul_right _ _)

theorem last_residue_survives_paired_divisors (W T : ℕ) (hw : 0<W) :
    ∃ n : ℕ, T<n ∧ n%17=16 ∧ (360360∣W → 360360∣n) ∧
      ∀ k d : ℕ, 0<k → k<n → d∣W → d∣n-k → 2*d.divisors.card≤k+2 := by
  let x := W.factorization 2
  let V := ordCompl[2] W
  let y := V.factorization 17
  let U := ordCompl[17] V
  let P := 2^(x+4)
  let Q := 17^(y+1)
  have vpos : 0<V := Nat.ordCompl_pos 2 hw.ne'
  have upos : 0<U := Nat.ordCompl_pos 17 vpos.ne'
  have ppos : 0<P := pow_pos (by decide) _
  have qpos : 0<Q := pow_pos (by decide) _
  have uV : U∣V := Nat.ordCompl_dvd V 17
  have u2 : U.Coprime 2 := (Nat.coprime_ordCompl (by decide : Nat.Prime 2) hw.ne').symm.of_dvd_left uV
  have u17 : U.Coprime 17 := (Nat.coprime_ordCompl (by decide : Nat.Prime 17) vpos.ne').symm
  have pQ : P.Coprime Q := (((by decide : Nat.Coprime 2 17).pow_left _).pow_right _)
  have Qbase : 17∣Q := dvd_pow_self _ (by omega)
  have pbig : 8≤P := (by decide : 8≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega : 4≤x+4))
  let r := Nat.chineseRemainder pQ (P-8) (Q-1)
  have Rpos : 0<P*Q := Nat.mul_pos ppos qpos
  have rl := Nat.chineseRemainder_lt_mul pQ (n:=P) (m:=Q) (a:=P-8) (b:=Q-1) ppos.ne' qpos.ne'
  change r.val<P*Q at rl
  have uR : U.Coprime (P*Q) := Nat.coprime_mul_iff_right.mpr ⟨u2.pow_right _,u17.pow_right _⟩
  obtain ⟨n,nt,un,dd⟩ := crt_scaled U (P*Q) (P*Q-r.val) T uR upos Rpos (Nat.sub_le _ _)
  have nr : n ≡ r.val [MOD P*Q] := by
    have mod := Nat.modEq_zero_iff_dvd.mpr dd
    have lift := mod.add (Nat.ModEq.refl r.val)
    have eq : n+(P*Q-r.val)+r.val=n+P*Q := by omega
    rw [eq,zero_add] at lift
    exact ((Nat.ModEq.refl n).add (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)).symm.trans (by simpa using lift)
  have pn : P∣n+8 := by
    have eq := ((nr.of_dvd (dvd_mul_right P Q)).trans r.property.1).add (Nat.ModEq.refl 8)
    rw [Nat.sub_add_cancel pbig] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have qn : Q∣n+1 := by
    have eq := ((nr.of_dvd (dvd_mul_left Q P)).trans r.property.2).add (Nat.ModEq.refl 1)
    rw [Nat.sub_add_cancel qpos] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have rem := Qbase.trans qn
  have wP : 2^x*V=W := Nat.ordProj_mul_ordCompl_eq_self W 2
  have vQ : 17^y*U=V := Nat.ordProj_mul_ordCompl_eq_self V 17
  have modW : W∣U*(P*Q) := by
    refine ⟨16*17,?_⟩
    dsimp only [P,Q]
    rw [pow_add,pow_succ 17 y,←wP,←vQ]
    ring
  have force (w : 360360∣W) : 360360∣n := by
    have od : 45045∣U*(P*Q) := (dvd_trans (by decide : 45045∣360360) w).trans modW
    have cpq : Nat.Coprime 45045 (P*Q) := Nat.coprime_mul_iff_right.mpr
      ⟨(by decide : Nat.Coprime 45045 2).pow_right _,(by decide : Nat.Coprime 45045 17).pow_right _⟩
    have oddPart := (cpq.dvd_of_dvd_mul_right od).trans un
    have eight : 8∣P := pow_dvd_pow 2 (by omega : 3≤x+4)
    have full : 8∣n+8 := eight.trans pn
    have en : 8∣n := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub full (dvd_refl 8)
    exact (by decide : Nat.Coprime 8 45045).mul_dvd_of_dvd_of_dvd en oddPart
  refine ⟨n,nt,by omega,force,?_⟩
  intro k d hk before dw dn
  obtain ⟨u,v,uu,vpq,uv⟩ := exists_dvd_and_dvd_of_dvd_mul (dw.trans modW)
  obtain ⟨p,q,pP,qQ,pq⟩ := exists_dvd_and_dvd_of_dvd_mul vpq
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp pP
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp qQ
  have ud : u∣d := ⟨v,uv⟩
  have vd : v∣d := ⟨u,by rw [uv,mul_comm]⟩
  have pk : 2^a∣n-k := dvd_trans (show 2^a∣v from ⟨17^b,pq⟩) (vd.trans dn)
  have qk : 17^b∣n-k := dvd_trans (show 17^b∣v from ⟨2^a,by rw [pq,mul_comm]⟩) (vd.trans dn)
  have uk : u∣k := by simpa only [show n-(n-k)=k by omega] using Nat.dvd_sub (uu.trans un) (ud.trans dn)
  have tw : 2^a∣k+8 := by simpa only [show n+8-(n-k)=k+8 by omega] using Nat.dvd_sub (pP.trans pn) pk
  have sv : 17^b∣k+1 := by simpa only [show n+1-(n-k)=k+1 by omega] using Nat.dvd_sub (qQ.trans qn) qk
  have count (p a : ℕ) (hp : p.Prime) : (p^a).divisors.card=a+1 := by
    simpa [ArithmeticFunction.sigma_zero_apply] using ArithmeticFunction.sigma_zero_apply_prime_pow (i:=a) hp
  have localBound := divisors_submultiplicative (2^a) (17^b)
  rw [count 2 a (by decide),count 17 b (by decide),←pq] at localBound
  have doubleBound := (divisors_submultiplicative u v).trans (Nat.mul_le_mul_left _ localBound)
  rw [←uv] at doubleBound
  have limit := mixed_divisors_bound hk uk (u2.of_dvd_left uu) tw sv
  nlinarith only [doubleBound,limit]


/-- Exactly six residue classes modulo 17 survive all finite paired-divisor
sieves on the required progression. The order of quantifiers allows the
integer tested to depend on the finite modulus and the lower bound. -/
theorem paired_sieve_classes (r : ℕ) :
    (∀ W T : ℕ, 0<W → ∃ n : ℕ, T<n ∧ 360360∣n ∧ n%17=r ∧
      ∀ k d : ℕ, 0<k → k<n → d∣W → d∣n-k → 2*d.divisors.card≤k+2) ↔
    (r=0 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16) := by
  constructor
  · intro survive
    obtain ⟨n,large,wheel,rem,pass⟩ := survive (360360*17) 166488 (by decide)
    have out (k s : ℕ) (hk : 0<k) (sw : s∣360360) (sk : s∣k) (primeShift : 17∣n-k)
        (cop : s.Coprime 17) (smallK : k≤166488) (many : k+2<2*(s*17).divisors.card) : False := by
      have small := Nat.dvd_sub (sw.trans wheel) sk
      have dvd := cop.mul_dvd_of_dvd_of_dvd small primeShift
      have upper := pass k (s*17) hk (by omega) (Nat.mul_dvd_mul sw dvd_rfl) dvd
      omega
    rw [←rem]
    have bound := Nat.mod_lt n (by decide : 0<17)
    interval_cases rr : n%17
    · simp
    · exact (out 1 1 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 2 2 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 3 3 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 4 2 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 5 5 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 6 6 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 24 24 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 8 4 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 9 9 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · exact (out 10 10 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · simp
    · exact (out 12 6 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)).elim
    · simp
    · simp
    · simp
    · simp
  · intro listed W T hw
    let M := W*360360
    have mp : 0<M := Nat.mul_pos hw (by decide)
    have wm : W∣M := dvd_mul_right _ _
    have bm : 360360∣M := dvd_mul_left _ _
    have other (s : ℕ) (hs : s=2 ∨ s=3 ∨ s=4 ∨ s=6) :
        ∃ n : ℕ, T<n ∧ 360360∣n ∧ n%17=17-s ∧
          ∀ k d : ℕ, 0<k → k<n → d∣W → d∣n-k → 2*d.divisors.card≤k+2 := by
      obtain ⟨n,nt,res,_,base,pass⟩ := four_residues_survive_paired_divisors M T s mp hs
      have rg : n%17=17-s := by rcases hs with rfl|rfl|rfl|rfl <;> omega
      exact ⟨n,nt,base bm,rg,fun k d hk lt dw dn => pass k d hk lt (dw.trans wm) dn⟩
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
    · let n := M*(17*(T+1))
      have mn : M∣n := dvd_mul_right _ _
      have ge := Nat.mul_le_mul_right (17*(T+1)) (show 1≤M from mp)
      have nt : T<n := by dsimp [n]; omega
      have z : 17∣n := ⟨M*(T+1),by dsimp [n]; ring⟩
      refine ⟨n,nt,bm.trans mn,Nat.dvd_iff_mod_eq_zero.mp z,?_⟩
      intro k d hk lt dw dn
      have dk : d∣k := by simpa only [show n-(n-k)=k by omega] using Nat.dvd_sub (dw.trans (wm.trans mn)) dn
      have le := Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' dk)
      exact (Nat.mul_le_mul_left 2 le).trans (OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk)
    · exact other 6 (by decide)
    · exact other 4 (by decide)
    · exact other 3 (by decide)
    · exact other 2 (by decide)
    · obtain ⟨n,nt,eq,base,pass⟩ := last_residue_survives_paired_divisors M T mp
      exact ⟨n,nt,base bm,eq,fun k d hk lt dw dn => pass k d hk lt (dw.trans wm) dn⟩


theorem divisor_count_le_binary (r : ℕ) (hr : 0<r) : r.divisors.card ≤ 2^r.primeFactorsList.length := by
  let products := r.primeFactorsList.sublists.map List.prod
  have cover : r.divisors ⊆ products.toFinset := by
    intro x hx
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨x.primeFactorsList,List.mem_sublists.mpr
      (Nat.primeFactorsList_sublist_of_dvd (Nat.dvd_of_mem_divisors hx) hr.ne'),
      Nat.prod_primeFactorsList (Nat.pos_of_mem_divisors hx).ne'⟩
  calc
    _ ≤ products.toFinset.card := Finset.card_le_card cover
    _ ≤ products.length := List.toFinset_card_le _
    _ = _ := by simp [products,List.length_sublists]

private theorem rough_power {v : ℕ} (vp : 0<v) (rough : ∀ p : ℕ, p.Prime → p∣v → 17≤p) :
    v.divisors.card^4 ≤ v ∧ 17^v.primeFactorsList.length ≤ v := by
  have lower (L : List ℕ) (all : ∀ p∈L, 17≤p) : 17^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p L ih =>
      have head := all p (by simp)
      have tail := ih (fun q h => all q (by simp [h]))
      simpa [pow_succ,mul_comm] using Nat.mul_le_mul head tail
  have bound := lower v.primeFactorsList (fun p ph => rough p (Nat.prime_of_mem_primeFactorsList ph)
    (Nat.dvd_of_mem_primeFactorsList ph))
  rw [Nat.prod_primeFactorsList vp.ne'] at bound
  refine ⟨?_,bound⟩
  calc
    _ ≤ (2^v.primeFactorsList.length)^4 := Nat.pow_le_pow_left (divisor_count_le_binary _ vp) _
    _ = (2^4)^v.primeFactorsList.length := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ _ := (Nat.pow_le_pow_left (by decide : 2^4 ≤ 17) _).trans bound

private theorem high_factor_budget {k v : ℕ} (hk : 0<k) (vk : v∣k+2) (vp : 0<v)
    (rough : ∀ p : ℕ, p.Prime → p∣v → 17≤p) : 2*k.divisors.card*v.divisors.card≤k+2 := by
  obtain ⟨power,factors⟩ := rough_power vp rough
  have size := Nat.le_of_dvd (show 0<k+2 by omega) vk
  have root := Nat.sqrt_le k
  have count := divisor_count_le_twice_sqrt k
  by_cases big : 256≤k+2
  · have square : k.divisors.card^2≤4*k := by
      have up := Nat.pow_le_pow_left count 2
      nlinarith only [up,root]
    have quartic := Nat.pow_le_pow_left square 2
    have vb := power.trans size
    have product := Nat.mul_le_mul quartic vb
    have scale := Nat.mul_le_mul_right ((k+2)^3) big
    have ku := Nat.mul_le_mul_right (k+2) (Nat.pow_le_pow_left (show k≤k+2 by omega) 2)
    have total : (2*k.divisors.card*v.divisors.card)^4 ≤ (k+2)^4 := by nlinarith only [product,scale,ku]
    by_contra! bad
    exact (not_lt_of_ge total) (Nat.pow_lt_pow_left bad (by decide : 4≠0))
  by_cases one : v=1
  · subst v
    simpa using OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk
  have len : v.primeFactorsList.length≤1 := by
    by_contra! higher
    have gap := Nat.pow_le_pow_right (by decide : 0<17) (show 2 ≤ v.primeFactorsList.length by omega)
    norm_num at gap
    omega
  have tau := (divisor_count_le_binary _ vp).trans (Nat.pow_le_pow_right (by decide : 0<2) len)
  have two : v.divisors.card≤2 := tau
  have budget : 4*k.divisors.card≤k+2 := by
    by_cases large : 64≤k
    · have lower : 8≤k.sqrt := Nat.le_sqrt'.mpr (by simpa using large)
      have sq := Nat.mul_le_mul_left k.sqrt lower
      nlinarith only [sq,root,count]
    · let p := v.minFac
      have pr : p.Prime := Nat.minFac_prime one
      have pd : p∣v := Nat.minFac_dvd v
      have high := rough _ pr pd
      have pk := pd.trans vk
      have pl := Nat.le_of_dvd (show 0<k+2 by omega) pk
      have table : ∀ k : Fin 64, 0<k.val → ∀ p : Fin 66, 17≤p.val → p.val.Prime → p.val∣k.val+2 →
          4*k.val.divisors.card≤k.val+2 := by decide
      exact table ⟨k,by omega⟩ hk ⟨p,by omega⟩ high pr pk
  have limit := Nat.mul_le_mul_left (2*k.divisors.card) two
  omega

private theorem prime_threshold_split (m : ℕ) (mp : 0 < m) :
    ∃ U V : ℕ, m=U*V ∧ U.Coprime V ∧
      (∀ p : ℕ, p.Prime → p∣U → p<17) ∧ (∀ p : ℕ, p.Prime → p∣V → 17≤p) := by
  let L := m.primeFactorsList
  let A := L.filter (fun p => p<17)
  let B := L.filter (fun p => !(p<17))
  have split (l : List ℕ) :
      l.prod=(l.filter (fun p => p<17)).prod*(l.filter (fun p => !(p<17))).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      by_cases low : p<17 <;> simp [low,ih] <;> ring
  have whole : m=A.prod*B.prod := (Nat.prod_primeFactorsList mp.ne').symm.trans (split L)
  have factor {p v : ℕ} (pp : p.Prime) (dvd : p∣v) (mem : v∈L) : p=v :=
    ((Nat.dvd_prime (Nat.prime_of_mem_primeFactorsList mem)).mp dvd).resolve_left pp.ne_one
  have lower (p : ℕ) (pp : p.Prime) (dv : p∣A.prod) : p<17 := by
    obtain ⟨v,mem,dvd⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pp)).mp dv
    have both := List.mem_filter.mp mem
    rw [factor pp dvd both.1]
    simpa using both.2
  have upper (p : ℕ) (pp : p.Prime) (dv : p∣B.prod) : 17≤p := by
    obtain ⟨v,mem,dvd⟩ := (_root_.Prime.dvd_prod_iff (Nat.prime_iff.mp pp)).mp dv
    have both := List.mem_filter.mp mem
    rw [factor pp dvd both.1]
    simpa using both.2
  have cop : A.prod.Coprime B.prod := by
    by_contra bad
    obtain ⟨p,pr,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (not_lt_of_ge (upper _ pr pb)) (lower _ pr pa)
  exact ⟨A.prod,B.prod,whole,cop,lower,upper⟩

/-- In any finite paired-divisor sieve one can simultaneously keep every
listed prime above 13 away from n, using the single residue n = -2 at all
their prime-power components and staying on the required 360360 progression. -/
theorem all_large_primes_survive (W T : ℕ) (hw : 0<W) (S : Finset ℕ)
    (primes : ∀ p∈S, p.Prime ∧ 17≤p) :
    ∃ n : ℕ, T<n ∧ 360360∣n ∧ (∀ p∈S, p∣n+2 ∧ ¬p∣n) ∧
      ∀ k d : ℕ, 0<k → k<n → d∣W → d∣n-k → 2*d.divisors.card≤k+2 := by
  let N := W*360360*17*(∏ p∈S,p)
  have prodPos : 0<∏ p∈S,p := Finset.prod_pos (fun p h => (primes p h).1.pos)
  have npos : 0<N := by dsimp only [N]; positivity
  have wN : W∣N := ⟨360360*17*(∏ p∈S,p),by dsimp [N]; ring⟩
  have baseN : 360360∣N := ⟨W*17*(∏ p∈S,p),by dsimp [N]; ring⟩
  have pN : 17∣N := ⟨W*360360*(∏ p∈S,p),by dsimp [N]; ring⟩
  obtain ⟨U,V,eq,cop,small,rough⟩ := prime_threshold_split N npos
  have both : 0 < U*V := eq ▸ npos
  have up : 0 < U := Nat.pos_of_dvd_of_pos (dvd_mul_right U V) both
  have vp : 0 < V := Nat.pos_of_dvd_of_pos (dvd_mul_left V U) both
  have force {p : ℕ} (pr : p.Prime) (high : 17≤p) (div : p∣N) : p∣V := by
    rw [eq] at div
    exact (pr.dvd_mul.mp div).resolve_left (fun h => (not_lt_of_ge high) (small p pr h))
  have seventeen := force (by decide : Nat.Prime 17) (by decide) pN
  have vlarge := Nat.le_of_dvd vp seventeen
  obtain ⟨n,nt,un,vn⟩ := crt_scaled U V 2 T cop up vp (by omega)
  have baseU : 360360∣U := by
    have copBase : Nat.Coprime 360360 V := by
      by_contra bad
      obtain ⟨p,pr,pb,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have high := rough p pr pv
      have div : p∣2*(2*(2*(3*(3*(5*(7*(11*13))))))) := pb
      simp only [pr.dvd_mul] at div
      rcases div with v|v|v|v|v|v|v|v|v
      all_goals exact (not_le_of_gt high) ((Nat.le_of_dvd (by decide) v).trans (by decide))
    rw [eq] at baseN
    exact copBase.dvd_of_dvd_mul_right baseN
  refine ⟨n,nt,baseU.trans un,?_,?_⟩
  · intro p member
    obtain ⟨pr,high⟩ := primes p member
    have dProd : p∣∏ q∈S,q := Finset.dvd_prod_of_mem id member
    have divN := dProd.trans (dvd_mul_left (∏ q∈S,q) (W*360360*17))
    have inV := force pr high divN
    refine ⟨inV.trans vn,?_⟩
    intro pn
    have d2 := Nat.dvd_sub (inV.trans vn) pn
    rw [Nat.add_sub_cancel_left] at d2
    have le := Nat.le_of_dvd (by decide : 0<2) d2
    omega
  · intro k d hk before dw dn
    rw [eq] at wN
    obtain ⟨u,v,uu,vv,parts⟩ := exists_dvd_and_dvd_of_dvd_mul (dw.trans wN)
    have ud : u∣d := ⟨v,parts⟩
    have vd : v∣d := ⟨u,by rw [parts,mul_comm]⟩
    have uk : u∣k := by simpa only [show n-(n-k)=k by omega] using Nat.dvd_sub (uu.trans un) (ud.trans dn)
    have vk : v∣k+2 := by simpa only [show n+2-(n-k)=k+2 by omega] using Nat.dvd_sub (vv.trans vn) (vd.trans dn)
    have vpos := Nat.pos_of_dvd_of_pos vv vp
    have budget := high_factor_budget hk vk vpos (fun p pp dv => rough p pp (dv.trans vv))
    have count := Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' uk)
    have bound := (divisors_submultiplicative u v).trans (Nat.mul_le_mul_right _ count)
    rw [←parts] at bound
    nlinarith only [budget,bound]


theorem rough_count_bound {r b a : ℕ} (hr : 0<r) (hb : 2≤b)
    (rough : ∀ p, p.Prime → p∣r → b≤p) (size : r<b^(a+1)) :
    r.divisors.card ≤ 2^a := by
  have len (L : List ℕ) (lower : ∀ p∈L, b≤p) : b^L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p t ih =>
      have hp := lower p (by simp)
      have ht := ih (fun x hx => lower x (by simp [hx]))
      simpa [pow_succ,mul_comm] using Nat.mul_le_mul hp ht
  have bound := len r.primeFactorsList (fun p h => rough p (Nat.prime_of_mem_primeFactorsList h)
    (Nat.dvd_of_mem_primeFactorsList h))
  rw [Nat.prod_primeFactorsList hr.ne'] at bound
  have length : r.primeFactorsList.length ≤ a := by
    by_contra! bigger
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0<b) bigger).trans bound)) size
  exact (divisor_count_le_binary _ hr).trans (Nat.pow_le_pow_right (by decide) length)

/-- For every positive k at most B, the cofactor n/k-1 has no prime divisor
at most B, and its divisor count multiplies that of k exactly. -/
theorem factorial_shift {B n k : ℕ} (multiple : B.factorial^2 ∣ n)
    (hk : 0<k) (small : k≤B) (before : k<n) :
    ∃ r, 0<r ∧ n-k=k*r ∧ k.Coprime r ∧
      (∀ p, p.Prime → p∣r → B<p) ∧ (n-k).divisors.card=k.divisors.card*r.divisors.card := by
  have kd := Nat.dvd_factorial hk small
  obtain ⟨c,hc⟩ := kd
  obtain ⟨z,hz⟩ := multiple
  let t := B.factorial*c*z
  have nrep : n=k*t := by
    calc n = B.factorial^2*z := hz
         _ = B.factorial*(k*c)*z := by rw [←hc,pow_two]
         _ = k*t := by dsimp [t]; ring
  have big : 1<t := by
    by_contra! h
    have le := Nat.mul_le_mul_left k h
    omega
  let r := t-1
  have succ : r+1=t := by dsimp [r]; omega
  have fact : B.factorial ∣ t := ⟨c*z,by dsimp [t]; ring⟩
  have rough (p : ℕ) (prime : p.Prime) (hpr : p∣r) : B<p := by
    by_contra! sm
    have hpt := (Nat.dvd_factorial prime.pos sm).trans fact
    rw [←succ] at hpt
    have divides : p ∣ 1 := (Nat.dvd_add_right hpr).mp hpt
    exact prime.not_dvd_one divides
  have cop : k.Coprime r := Nat.coprime_of_dvd fun p pp hpk hpr =>
    (not_lt_of_ge ((Nat.le_of_dvd hk hpk).trans small)) (rough p pp hpr)
  have prod : n-k=k*r := by rw [nrep,←succ,Nat.mul_add,Nat.mul_one]; omega
  exact ⟨r,by dsimp [r]; omega,prod,cop,rough,by rw [prod,cop.card_divisors_mul]⟩

/-- A rejection using finitely many small divisors and the paired-divisor
lower bound misses arbitrarily large multiples of B!. -/
theorem finite_sieve_survivors (B M : ℕ) :
    ∃ n>M, ∀ d k, 0<d → d≤B → 0<k → k<n → d∣n-k → 2*d.divisors.card ≤ k+2 := by
  let n := B.factorial*(M+1)
  have hn : M<n := by
    have h := Nat.mul_le_mul_right (M+1) (Nat.factorial_pos B)
    exact lt_of_lt_of_le (Nat.lt_succ_self M) (by simpa [n] using h)
  refine ⟨n,hn,?_⟩
  intro d k hd small hk before divisor
  have dn : d∣n := (Nat.dvd_factorial hd small).trans (dvd_mul_right _ _)
  have dk : d∣k := by
    have eq : n-k+k=n := Nat.sub_add_cancel before.le
    exact (Nat.dvd_add_right divisor).mp (by rw [eq]; exact dn)
  have sub : d.divisors ⊆ k.divisors := fun v hv =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hv).trans dk,hk.ne'⟩
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans
    (OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk)

/-- A coprime factor with an exactly counted divisor set and a residual
factor whose prime divisors and size bound its total number of prime factors. -/
private abbrev roughCertificate (m k : ℕ) : Prop :=
  ∃ s r b a : ℕ, s≤k ∧ 0<r ∧ m=s*r ∧ 2≤b ∧
    (∀ p, p.Prime → p∣r → b≤p) ∧ r<b^(a+1) ∧ s.divisors.card*2^a ≤ k+2


/-- The new test discharges the offset m=143, k=2. Neither the square-root
test nor the previous cofactor-and-prime-list test discharges this offset. -/
theorem strict_improvement :
    roughCertificate 143 2 ∧ 2+2 < 2*Nat.sqrt 143 ∧
    ¬∃ (u : ℕ) (L : List ℕ), 0<u ∧ (∀ p∈L, p.Prime) ∧
      143=u*L.prod ∧ 2^L.length*(u+2)≤2*(2+2) := by
  refine ⟨⟨1,143,11,2,by decide,by decide,by decide,by decide,?_,by decide,by decide⟩,?_,?_⟩
  · intro p hp dvd
    have div : p∣11*13 := dvd
    rcases hp.dvd_mul.mp div with h|h
    · have eq := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp h
      rcases eq with one|rfl
      · exact (hp.ne_one one).elim
      · rfl
    · have eq := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h
      rcases eq with one|rfl
      · exact (hp.ne_one one).elim
      · decide
  · have lower : 3 ≤ Nat.sqrt 143 := Nat.le_sqrt.mpr (by decide)
    omega
  · rintro ⟨u,L,pos,pr,product,cut⟩
    have powPos : 1≤2^L.length := Nat.one_le_pow _ _ (by decide)
    have bound := Nat.mul_le_mul_right (u+2) powPos
    have small : u≤6 := by omega
    have divides : u∣143 := ⟨L.prod,product⟩
    have uone : u=1 := by
      have check : ∀ i : Fin 7, i.val ∣ 143 → i.val = 1 := by decide
      exact check ⟨u,by omega⟩ divides
    subst u
    simp at product
    have length : L.length≤1 := by
      by_contra! large
      have more := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤L.length by omega)
      omega
    cases L with
    | nil => simp at product
    | cons p tail =>
      cases tail with
      | nil =>
        have prime := pr p (by simp)
        simp at product
        subst p
        exact (by decide : ¬ Nat.Prime 143) prime
      | cons a t => simp at length

/-- All small offsets pass on the factorial progression when the rough
cofactor is prime; the statement requires no estimate for the size of that prime. -/
theorem prime_cofactor_shift {B n k : ℕ} (multiple : B.factorial^2∣n)
    (hk : 0<k) (small : k≤B) (before : k<n) (prime : (n/k-1).Prime) :
    (n-k).divisors.card ≤ k+2 := by
  obtain ⟨r,hr,prod,_,_,count⟩ := factorial_shift multiple hk small before
  have np : n = k*(r+1) := by rw [Nat.mul_add,Nat.mul_one,←prod]; omega
  have div : n/k=r+1 := by rw [np,Nat.mul_div_cancel_left _ hk]
  have rp : r.Prime := by simpa [div] using prime
  have two : r.divisors.card=2 := by simpa [ArithmeticFunction.sigma_zero_apply] using (ArithmeticFunction.sigma_zero_apply_prime_pow (i:=1) rp)
  rw [count,two,mul_comm]
  exact OMA.R_Erdos647_erdos_647_R3.two_mul_divisor_count_le hk


def H1 : Prop := ∀ m k, roughCertificate m k → m.divisors.card ≤ k+2

def H2 : Prop :=
  ∃ n : ℕ, 24<n ∧ ∀ k, 0<k → k<n → k+2 < 2*(n-k).sqrt → 35*(k+2)^3 < 1536*(n-k) →
    (¬ ∃ (u : ℕ) (L : List ℕ), 0<u ∧ (∀ p∈L, p.Prime) ∧
      n-k=u*L.prod ∧ 2^L.length*(u+2)≤2*(k+2)) →
    ¬roughCertificate (n-k) k →
    ¬finiteEnvelope (n-k) k → ¬primeSplit (n-k) k → σ 0 (n-k)≤k+2

theorem rough_certificate_sound : H1 := by
  rintro m k ⟨s,r,b,a,_,hr,rfl,hb,rough,size,budget⟩
  exact (divisors_submultiplicative s r).trans ((Nat.mul_le_mul_left _ (rough_count_bound hr hb rough size)).trans budget)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R3.H2 := by
  intro h1
  rintro ⟨n,hn,rest⟩
  refine ⟨n,hn,?_⟩
  intro k hk lt noOld
  by_cases curve : 35*(k+2)^3 < 1536*(n-k)
  swap
  · rw [ArithmeticFunction.sigma_zero_apply]
    exact cubic_tail (Nat.le_of_not_gt curve)
  by_cases tail : k+2 < 2*(n-k).sqrt
  · by_cases easy : roughCertificate (n-k) k
    · rw [ArithmeticFunction.sigma_zero_apply]; exact h1 _ _ easy
    · by_cases envelope : finiteEnvelope (n-k) k
      · rw [ArithmeticFunction.sigma_zero_apply]
        exact finite_envelope_sound envelope
      · by_cases prime : primeSplit (n-k) k
        · rw [ArithmeticFunction.sigma_zero_apply]
          exact prime_split_sound prime
        · exact rest k hk lt tail curve noOld easy envelope prime
  · rw [ArithmeticFunction.sigma_zero_apply]
    exact (divisor_count_le_twice_sqrt _).trans (Nat.le_of_not_gt tail)

end OMA.R_Erdos647_erdos_647_R3_H2_R1
