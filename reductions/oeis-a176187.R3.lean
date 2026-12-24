import OMAStatements.S_oeis_a176187

-- Reduction oeis-a176187.R3 of A176187: Least period of sequence {f^(m)(n)},m=1,2,3,..., where f^(m) is the m-th iteration of A002326 (f^(1)=f), after possibly dropping s
-- Credit: @oskarfreye
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write u(n) for the odd part. Strict growth in both n and u(n) can only occur at
a primitive even prime power. Strict descent can increase u(n) only at a multiple
of four, and never at an odd-exponent prime power. It suffices to control the input
odd part in the first case and the output odd part in the second.

The three lemmas through strictIncrease_shape are from @ordinarybob's merged R1
(upstream blob cfa813a8f0778d161761d1b72a1036912831a9df). The supplementary
law for the Jacobi symbol and the odd geometric sum below bound the other steps.
-/

namespace OMA.R_oeis_a176187_R3

open OMA.S_oeis_a176187

private theorem generatorImage {Source Target : Type*} [Group Source] [Finite Source]
    [Group Target] (morphism : Source →* Target) (onto : Function.Surjective morphism)
    (generator : Source) (full : orderOf generator = Nat.card Source) :
    orderOf (morphism generator) = Nat.card Target := by
  have generates : Subgroup.zpowers generator = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans full)
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro target
  obtain ⟨source, rfl⟩ := onto target
  have member : source ∈ Subgroup.zpowers generator := by rw [generates]; trivial
  obtain ⟨exponent, power⟩ := Subgroup.mem_zpowers_iff.mp member
  exact Subgroup.mem_zpowers_iff.mpr ⟨exponent, by rw [← map_zpow, power]⟩

private theorem primeResidue {prime : ℕ} (primality : prime.Prime) (odd : Odd prime)
    (primitive : orderOf (2 : ZMod prime) = prime - 1) :
    prime % 8 = 3 ∨ prime % 8 = 5 := by
  let : Fact prime.Prime := ⟨primality⟩
  have modTwo := Nat.odd_iff.mp odd
  have lower := primality.two_le
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have := Nat.le_of_dvd (by omega : 0 < 2) divides
    omega
  by_contra excluded
  have square := (ZMod.exists_sq_eq_two_iff (by omega : prime ≠ 2)).mpr (by omega)
  obtain ⟨root, rootEq⟩ := square
  have rootNonzero : root ≠ 0 := by
    rintro rfl
    exact twoNonzero (by simpa using rootEq)
  have double : 2 * ((prime - 1) / 2) = prime - 1 := by omega
  have powered : (2 : ZMod prime) ^ ((prime - 1) / 2) = 1 := calc
    _ = (root ^ 2) ^ ((prime - 1) / 2) := by rw [pow_two, ← rootEq]
    _ = root ^ (prime - 1) := by rw [← pow_mul, double]
    _ = 1 := ZMod.pow_card_sub_one_eq_one rootNonzero
  have := Nat.le_of_dvd (by omega : 0 < (prime - 1) / 2) (orderOf_dvd_of_pow_eq_one powered)
  omega

theorem strictIncrease_shape {value : ℕ} (positive : 0 < value) (growth : value < f value) :
    f value = (2 * value + 1).totient ∧ ∃ prime exponent : ℕ,
      prime.Prime ∧ (prime % 8 = 3 ∨ prime % 8 = 5) ∧ 0 < exponent ∧
      2 * value + 1 = prime ^ exponent := by
  let modulus := 2 * value + 1
  have large : 1 < modulus := by dsimp [modulus]; omega
  let : NeZero modulus := ⟨by omega⟩
  have odd : Odd modulus := ⟨value, rfl⟩
  let generator := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have order : orderOf generator = f value := by
    rw [← orderOf_units]; simp [generator, f, modulus]
  have card : Nat.card (ZMod modulus)ˣ = modulus.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have divides := orderOf_dvd_natCard generator
  rw [order, card] at divides
  obtain ⟨copies, multiple⟩ := divides
  have upper := Nat.totient_lt modulus large
  have positivePhi := Nat.totient_pos.mpr (by omega : 0 < modulus)
  have one : copies = 1 := by
    by_cases zero : copies = 0
    · simp [zero] at multiple
    by_contra unequal
    have := Nat.mul_le_mul_left (f value) (by omega : 2 ≤ copies)
    dsimp [modulus] at upper multiple
    omega
  have exactOrder : f value = modulus.totient := by simpa [one] using multiple.symm
  have full : orderOf generator = Nat.card (ZMod modulus)ˣ := order.trans (exactOrder.trans card.symm)
  obtain ⟨prime, exponent, primality, primeOdd, power⟩ :=
    (ZMod.isCyclic_units_iff_of_odd odd).mp (isCyclic_of_orderOf_eq_card generator full)
  have nonzero : exponent ≠ 0 := by rintro rfl; simp at power; omega
  have divisor : prime ∣ modulus := power ▸ dvd_pow_self _ nonzero
  let : Fact prime.Prime := ⟨primality⟩
  have image : ((ZMod.unitsMap divisor generator : (ZMod prime)ˣ) : ZMod prime) = 2 := by
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast divisor]; norm_num
  have imageOrder := generatorImage (ZMod.unitsMap divisor) (ZMod.unitsMap_surjective divisor) generator full
  have primitive : orderOf (2 : ZMod prime) = prime - 1 := by
    rw [← image, orderOf_units, imageOrder, Nat.card_eq_fintype_card, ZMod.card_units]
  exact ⟨exactOrder, prime, exponent, primality, primeResidue primality primeOdd primitive, by omega, power⟩

theorem order_div_totient (n : ℕ) : f n ∣ (2*n+1).totient := by
  let m := 2*n+1
  have odd : Odd m := ⟨n,rfl⟩
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have hu : orderOf u = f n := by
    rw [← orderOf_units]; simp [u,f,m]
  have hc : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  simpa only [hu,hc] using (orderOf_dvd_natCard u)

theorem square_on_rise {n : ℕ} (h4 : 4 ∣ n) (hr : n < f n) (hn : 0 < n) :
    ∃ r : ℕ, 2*n+1 = r^2 := by
  obtain ⟨_,p,e,_,hp,_,h⟩ := strictIncrease_shape hn hr
  have hs : p^2 % 8 = 1 := by
    rw [pow_two,Nat.mul_mod]
    rcases hp with h|h <;> rw [h]
  rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨p^k, by rw [h,hk,pow_two,pow_add]⟩
  · exfalso
    have hex : e = 2*k+1 := by omega
    have hm : p^e % 8 = p%8 := by
      rw [hex,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,hs,one_pow]
      simp
    omega

theorem odd_dvd_bound {n a : ℕ} (hn : 0 < n) (ha : ¬ 2 ∣ a) (hd : a ∣ n) :
    a ≤ ordCompl[2] n :=
  Nat.le_of_dvd (Nat.ordCompl_pos 2 hn.ne') (Nat.dvd_ordCompl_of_dvd_not_dvd hd ha)

theorem square_bound {n r : ℕ} (hn : 0 < n) (h : 2*n+1 = r^2) :
    r ≤ 2*ordCompl[2] n+1 := by
  have orr : Odd r := (Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (h ▸ ⟨n,rfl⟩)
  obtain ⟨j,rfl⟩ := orr
  have hnform : n = 2*j*(j+1) := by nlinarith
  by_cases hj : 2 ∣ j
  · have hd : j+1 ∣ n := hnform ▸ dvd_mul_left _ _
    have := odd_dvd_bound hn (show ¬ 2 ∣ j+1 by omega) hd
    omega
  · have hd : j ∣ n := by rw [hnform]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have := odd_dvd_bound hn hj hd
    omega

theorem rise_bound {n : ℕ} (hn : 0 < n) (hr : n < f n) :
    f n < (2*ordCompl[2] n+1)^2 := by
  have hc := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < 2*n+1)) (order_div_totient n)
  have hlo := Nat.totient_lt (2*n+1) (by omega)
  by_cases h4 : 4 ∣ n
  · obtain ⟨r,h⟩ := square_on_rise h4 hr hn
    have := Nat.pow_le_pow_left (square_bound hn h) 2
    omega
  · have hh : n ≤ 2*ordCompl[2] n := by
      by_cases he : 2 ∣ n
      · obtain ⟨j,rfl⟩ := he
        have := odd_dvd_bound hn (show ¬ 2 ∣ j by omega) (show j ∣ 2*j from dvd_mul_left _ _)
        omega
      · have := odd_dvd_bound hn he (dvd_refl n)
        omega
    nlinarith [Nat.zero_le ((ordCompl[2] n)^2)]

theorem bounded_of_oddParts {s B : ℕ} (hb : ∀ i : ℕ, ordCompl[2] (f^[i] s) ≤ B) :
    ∀ i : ℕ, f^[i] s ≤ max s ((2*B+1)^2) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases hz : f^[i] s = 0
    · have h0 : f 0 = 1 := by simp [f, Subsingleton.elim (2 : ZMod 1) 1]
      rw [hz,h0]
      exact (by positivity : 0 < (2*B+1)^2).trans_le (le_max_right _ _)
    · by_cases hr : f^[i] s < f (f^[i] s)
      · have h := rise_bound (Nat.pos_of_ne_zero hz) hr
        have hc : 2*ordCompl[2] (f^[i] s)+1 ≤ 2*B+1 := by have := hb i; omega
        exact h.le.trans ((Nat.pow_le_pow_left hc 2).trans (le_max_right _ _))
      · omega

theorem periodic_iff_bounded_oddParts (s : ℕ) :
    (∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m+p] s = f^[m] s) ↔
      ∃ B : ℕ, ∀ i : ℕ, ordCompl[2] (f^[i] s) ≤ B := by
  constructor
  · rintro ⟨N,p,hp,h⟩
    let B := (Finset.range (N+p)).sup (fun i => ordCompl[2] (f^[i] s))
    refine ⟨B, fun i => ?_⟩
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < N+p
      · exact Finset.le_sup (f := fun j => ordCompl[2] (f^[j] s)) (Finset.mem_range.mpr hi)
      · have eq := h (i-p) (by omega)
        rw [show i-p+p=i by omega] at eq
        rw [eq]
        exact ih (i-p) (by omega)
  · rintro ⟨B,h⟩
    let bounded (i : ℕ) : Fin (max s ((2*B+1)^2) + 1) :=
      ⟨f^[i] s, Nat.lt_succ_of_le (bounded_of_oddParts h i)⟩
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite bounded
    have collide {a b : ℕ} (hab : a < b) (hs : f^[a] s = f^[b] s) :
        ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m+p] s = f^[m] s := by
      refine ⟨a,b-a,by omega,?_⟩
      intro m hm
      rw [show m+(b-a)=(m-a)+b by omega, Function.iterate_add_apply, ← hs,
        ← Function.iterate_add_apply, Nat.sub_add_cancel hm]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact collide hlt (congrArg Fin.val he)
    · exact collide hgt (congrArg Fin.val he.symm)


theorem odd_core {x : ℕ} (h : ¬ 2 ∣ x) : ordCompl[2] x = x :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr h)

theorem twice_core (x : ℕ) : ordCompl[2] (2*x) = ordCompl[2] x := by
  simpa using Nat.ordCompl_self_pow_mul x 1 Nat.prime_two

theorem core_mul (a b : ℕ) : ordCompl[2] (a*b) = ordCompl[2] a*ordCompl[2] b := Nat.ordCompl_mul a b 2

theorem core_le_half {x : ℕ} (h : 2 ∣ x) : 2*ordCompl[2] x ≤ x := by
  obtain ⟨y,rfl⟩ := h
  rw [twice_core]
  have : ordCompl[2] y ≤ y := Nat.ordCompl_le y 2
  omega

theorem even_order_at_five {n : ℕ} (hn : (2*n+1) % 8 = 5) : 2 ∣ f n := by
  have jo : jacobiSym 2 (2*n+1) = -1 := by
    rw [jacobiSym.at_two (⟨n,rfl⟩ : Odd (2*n+1)), ZMod.χ₈_nat_eq_if_mod_eight, hn]
    simp
  have hns : ¬ IsSquare (2 : ZMod (2*n+1)) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one jo
  by_contra h
  obtain ⟨j,hj⟩ := (show Odd (f n) by exact Nat.odd_iff.mpr (by omega))
  apply hns
  refine ⟨(2 : ZMod (2*n+1))^(j+1),?_⟩
  rw [← pow_add,show (j+1)+(j+1)=f n+1 by omega,pow_succ]
  simp [f]

theorem oddPower_data (p k : ℕ) (hp : Odd p) :
    ∃ t : ℕ, Odd t ∧ (p-1)*t+1 = p^(2*k+1) ∧ p^(2*k) ≤ t := by
  obtain ⟨j,rfl⟩ := hp
  induction k with
  | zero => exact ⟨1,by decide,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,he,hle⟩ := ih
    let x := (2*j+1)^(2*k+1)
    refine ⟨t+x*(2*j+2),ht.add_even ⟨x*(j+1),by ring⟩,?_,?_⟩
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add]
      change (2*j+1-1)*(t+x*(2*j+2))+1=x*(2*j+1)^2
      have hh : (2*j)*t+1=x := by simpa [x] using he
      simp only [Nat.add_sub_cancel]
      calc
        2*j*(t+x*(2*j+2))+1 = (2*j*t+1)+x*(2*j)*(2*j+2) := by ring
        _ = x*(2*j+1)^2 := by rw [hh]; ring
    · rw [show 2*(k+1)=(2*k+1)+1 by omega,pow_succ]
      change x*(2*j+1) ≤ t+x*(2*j+2)
      nlinarith

theorem odd_power_core {n p k : ℕ} (hp : p.Prime) (hpo : Odd p)
    (he : 2*n+1 = p^(2*k+1)) : ordCompl[2] (f n) ≤ ordCompl[2] n := by
  obtain ⟨t,ht,heq,hle⟩ := oddPower_data p k hpo
  obtain ⟨j,hj⟩ := hpo
  have hsub : p-1 = 2*j := by omega
  have hn : n=j*t := by rw [← he,hsub] at heq; nlinarith
  have oddt := odd_core (show ¬ 2 ∣ t by have := Nat.odd_iff.mp ht; omega)
  have hc := Nat.ordCompl_dvd_ordCompl_of_dvd (order_div_totient n) 2
  have hpos : 0 < (2*n+1).totient := Nat.totient_pos.mpr (by omega)
  have hb := Nat.le_of_dvd (Nat.ordCompl_pos 2 hpos.ne') hc
  change ordCompl[2] (f n) ≤ ordCompl[2] (2*n+1).totient at hb
  rw [he,Nat.totient_prime_pow_succ hp,core_mul,hsub,twice_core] at hb
  have rhs : ordCompl[2] n = t*ordCompl[2] j := by rw [hn,core_mul,oddt,Nat.mul_comm]
  rw [rhs]
  exact hb.trans (Nat.mul_le_mul_right _ ((Nat.ordCompl_le _ 2).trans hle))

theorem four_dvd_of_core_rise {n : ℕ} (hn : 0 < n) (rise : ordCompl[2] n < ordCompl[2] (f n)) :
    4 ∣ n := by
  by_contra hfour
  by_cases grow : n < f n
  · obtain ⟨_,p,e,pp,residue,_,he⟩ := strictIncrease_shape hn grow
    have oddp : Odd p := Nat.odd_iff.mpr (by rcases residue with h|h <;> omega)
    rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
    · have pm : p^2 % 8 = 1 := by
        rw [pow_two,Nat.mul_mod]; rcases residue with h|h <;> rw [h]
      have em : p^e % 8 = 1 := by
        rw [show e=2*k by omega,pow_mul,Nat.pow_mod,pm,one_pow]; decide
      omega
    · exact (Nat.not_lt_of_ge (odd_power_core pp oddp
        (he.trans (by rw [show e=2*k+1 by omega])))) rise
  · by_cases two : 2 ∣ n
    · obtain ⟨j,rfl⟩ := two
      have ej : ¬ 2 ∣ j := by omega
      rw [twice_core,odd_core ej] at rise
      have hc := core_le_half (even_order_at_five (n:=2*j) (by omega))
      omega
    · rw [odd_core two] at rise
      have : ordCompl[2] (f n) ≤ f n := Nat.ordCompl_le (f n) 2
      omega


/-- On simultaneous increases only the input odd part at primitive square prime powers is needed. -/
def H1 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time prime k : ℕ,
  let n := f^[time] start
  prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) → 0 < k →
  2*n+1 = prime^(2*k) → f n = (2*n+1).totient →
  ordCompl[2] n < ordCompl[2] (f n) → ordCompl[2] n ≤ bound

/-- During strict ordinary descent only steps that increase the odd part enter the bound. -/
def H2 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time : ℕ,
  let n := f^[time] start
  4 ∣ n → f n < n → ordCompl[2] n < ordCompl[2] (f n) →
  (∀ prime k : ℕ, prime.Prime → 2*n+1 ≠ prime^(2*k+1)) →
  ordCompl[2] (f n) ≤ bound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176187.main := by
  intro up down start
  obtain ⟨B,hB⟩ := up start
  obtain ⟨C,hC⟩ := down start
  let bound := max (max (ordCompl[2] start) 1) (max ((2*B+1)^2) C)
  apply (periodic_iff_bounded_oddParts start).mpr
  refine ⟨bound, ?_⟩
  intro time
  induction time with
  | zero => simp [bound]
  | succ time ih =>
    rw [Function.iterate_succ_apply']
    let n := f^[time] start
    change ordCompl[2] (f n) ≤ bound
    change ordCompl[2] n ≤ bound at ih
    by_cases zero : n = 0
    · have h0 : f 0 = 1 := by simp [f, Subsingleton.elim (2 : ZMod 1) 1]
      have one : ordCompl[2] 1 = 1 := odd_core (by decide)
      simp [zero,h0,one,bound]
    by_cases incr : ordCompl[2] n < ordCompl[2] (f n)
    · have positive := Nat.pos_of_ne_zero zero
      have excluded (p k : ℕ) (hp : p.Prime) : 2*n+1 ≠ p^(2*k+1) := by
        intro he
        have po : Odd p := (Nat.odd_pow_iff (by omega : 2*k+1 ≠ 0)).mp (he ▸ ⟨n,rfl⟩)
        exact (Nat.not_lt_of_ge (odd_power_core hp po he)) incr
      by_cases grow : n < f n
      · obtain ⟨full,p,e,pp,res,ep,he⟩ := strictIncrease_shape positive grow
        rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
        · have hb := hB time p k pp res (by omega) (he.trans (by rw [show e=2*k by omega])) full incr
          change ordCompl[2] n ≤ B at hb
          have hc := Nat.pow_le_pow_left (by omega : 2*ordCompl[2] n+1 ≤ 2*B+1) 2
          have hr := rise_bound positive grow
          have hd : ordCompl[2] (f n) ≤ f n := Nat.ordCompl_le _ 2
          dsimp [bound]
          omega
        · exact (excluded p k pp (he.trans (by rw [show e=2*k+1 by omega]))).elim
      · have strict : f n < n := by
          have different : f n ≠ n := fun he => (Nat.lt_irrefl _ (he ▸ incr))
          omega
        have hd := hC time (four_dvd_of_core_rise positive incr) strict incr excluded
        change ordCompl[2] (f n) ≤ C at hd
        dsimp [bound]
        omega
    · omega


end OMA.R_oeis_a176187_R3
