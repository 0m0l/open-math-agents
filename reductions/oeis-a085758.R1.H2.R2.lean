import OMAReductions.R_oeis_a085758_R1
import Mathlib

/-!
# An explicit divisibility restriction in Carmichael's totient problem

Ford's two prime-generation rules give different forced primes depending on whether
27 divides a candidate. The finite certificates in H3 use 73 distinct primes in
the first case and 64 in the second, including the initial prime 7. Both resulting
squared products exceed 10^1024. The remaining hypotheses concern only multiples
of the two corresponding explicit divisors.

The arithmetic switch follows Carmichael and Klee as presented by Kevin Ford in
The Distribution of Totients, Section 7.3.
-/

namespace OMA.R_oeis_a085758_R1_H2_R2

/-- Coinciding totients on the exceptional progression with exactly two factors of 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 3 ∣ n →
    let x := 36 * 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341 ^ 2 * n
    ∃ y : ℕ, 0 < y ∧ y.totient = x.totient ∧ y ≠ x

/-- Coinciding totients on the exceptional progression divisible by 27. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let x := 108 * 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697 ^ 2 * n
    ∃ y : ℕ, 0 < y ∧ y.totient = x.totient ∧ y ≠ x

/-- Each finite set closed under the applicable prime-generation rules contains a
fixed product of distinct primes as a divisor of its product. -/
def H3 : Prop :=
  ∀ c : ℕ, (c = 12 ∨ c = 18) → ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ 5 ≤ q) → 7 ∈ S →
    (∀ T : Finset ℕ, T ⊆ S → ∀ p : ℕ, p.Prime →
      (p = 6 * (∏ q ∈ T, q) + 1 ∨ p = c * (∏ q ∈ T, q) + 1) → p ∈ S) →
    (if c = 12 then 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341
      else 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697) ∣ ∏ q ∈ S, q

/-- Adding only prime factors already present multiplies the totient by the full multiplier. -/
lemma supported_totient {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (support : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v) :
    (u*v).totient = u*v.totient := by
  have hs : (u*v).primeFactors = v.primeFactors := by
    rw [Nat.primeFactors_mul hu.ne' hv.ne', Finset.union_eq_right]
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨h.1, support q h.1 h.2.1,hv.ne'⟩
  have h := Nat.totient_mul_prod_primeFactors (u*v)
  rw [hs] at h
  have hpos : 0 < ∏ q ∈ v.primeFactors, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h, mul_assoc u v, mul_assoc u v.totient, Nat.totient_mul_prod_primeFactors]

/-- If either prime substitution would give a second preimage, a unique preimage contains its square. -/
lemma forced_square {x d e h p : ℕ} (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hx : x = d*(e*h)) (hcop : d.Coprime (e*h))
    (hs : ∀ q : ℕ, q.Prime → q ∣ e → q ∣ h)
    (hp : p.Prime) (hcost : d.totient*e = p-1)
    (hr : ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∣ x)
    (hunique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p^2 ∣ x := by
  have hxpos : 0 < x := hx ▸ Nat.mul_pos hd (Nat.mul_pos he hh)
  have hpos : 0 < p-1 := by have := hp.one_lt; omega
  by_cases hpx : p ∣ x
  · obtain ⟨z,hz⟩ := hpx
    by_contra hn
    have hzpos : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hz; omega
    have hnz : ¬ p ∣ z := fun h => hn (hz ▸ by simpa [pow_two] using mul_dvd_mul_left p h)
    have hzs (q : ℕ) (hq : q.Prime) (hdiv : q ∣ p-1) : q ∣ z := by
      have hqx := hr q hq hdiv
      rw [hz] at hqx
      rcases hq.dvd_mul.mp hqx with hqp | hqz
      · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        subst q
        exact (Nat.not_dvd_of_pos_of_lt hpos (by omega) hdiv).elim
      · exact hqz
    have heq : ((p-1)*z).totient = x.totient := by
      rw [supported_totient hpos hzpos hzs, hz,
        Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hnz), Nat.totient_prime hp]
    have hwrong := hunique _ (Nat.mul_pos hpos hzpos) heq
    rw [hz] at hwrong
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right (show p-1<p by omega) hzpos)) hwrong
  · have hhx : h ∣ x := hx ▸ (dvd_mul_left h e).trans (dvd_mul_left (e*h) d)
    have hph : ¬ p ∣ h := fun h0 => hpx (h0.trans hhx)
    have heq : (p*h).totient = x.totient := by
      rw [hx, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hph), Nat.totient_prime hp,
        Nat.totient_mul hcop, supported_totient he hh hs, ← mul_assoc, hcost]
    have hy := hunique _ (Nat.mul_pos hp.pos hh) heq
    exact (hpx (hy ▸ dvd_mul_right p h)).elim

lemma pack_squares {C x : ℕ} (T : Finset ℕ) (hC : C ∣ x)
    (hT : ∀ p ∈ T, p.Prime ∧ p.Coprime C ∧ p^2 ∣ x) :
    C*(∏ p ∈ T, p)^2 ∣ x := by
  induction T using Finset.induction_on with
  | empty => simpa using hC
  | @insert p T hmiss ih =>
    have h := hT p (Finset.mem_insert_self _ _)
    have hrest := fun q (hq : q ∈ T) => hT q (Finset.mem_insert_of_mem hq)
    have hprod : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      h.1.coprime_iff_not_dvd.mpr fun hd =>
        hmiss ((Nat.prime_dvd_prime_iff_eq h.1 (hrest q hq).1).mp hd ▸ hq)
    have hpack := ((h.2.1.mul_right (hprod.pow_right 2)).pow_left 2).mul_dvd_of_dvd_of_dvd
      h.2.2 (ih hrest)
    rw [Finset.prod_insert hmiss]
    convert hpack using 1
    ring

lemma supported_switch {x e f : ℕ} (hx : 0 < x) (he : 0 < e) (hf : 0 < f)
    (hdiv : e*f ∣ x) (hs : ∀ q : ℕ, q.Prime → q ∣ e → q ∣ f)
    (hp : (e+1).Prime) (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) :
    (e+1)^2 ∣ x := by
  obtain ⟨z,hz⟩ := hdiv
  have hzpos : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hz; omega
  apply forced_square (d:=1) (e:=e) (h:=f*z) (by decide) he (Nat.mul_pos hf hzpos)
    (by simpa [mul_assoc] using hz) (by simp) _ hp (by simp) _ hu
  · exact fun q hq h => dvd_mul_of_dvd_left (hs q hq h) _
  · intro q _ h
    simp only [Nat.add_sub_cancel] at h
    exact h.trans (hz ▸ by exact (dvd_mul_right e f).trans (dvd_mul_right (e*f) z))

/-- In the case where 9 exactly divides x, use its totient 6 and the supported multiplier 2K. -/
lemma twelve_switch {x K : ℕ} (hx : 0 < x) (hK : 0 < K) (hdiv : 36*K^2 ∣ x)
    (h27 : ¬ 27 ∣ x) (hp : (12*K+1).Prime)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : (12*K+1)^2 ∣ x := by
  obtain ⟨z,hz⟩ := hdiv
  have hzpos : 0 < z := by by_contra! h; simp [show z = 0 by omega] at hz; omega
  have heq : x = 9*(2*K*(2*K*z)) := by rw [hz]; ring
  have hn : ¬ 3 ∣ 2*K*(2*K*z) := by
    intro h
    exact h27 (heq ▸ mul_dvd_mul_left 9 h)
  have hc : (9:ℕ).Coprime (2*K*(2*K*z)) := by
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hn).pow_left 2
  apply forced_square (d:=9) (e:=2*K) (h:=2*K*z) (by decide) (by positivity)
    (by positivity) heq hc (fun _ _ h => dvd_mul_of_dvd_left h z) hp _ _ hu
  · rw [show Nat.totient 9 = 6 by decide, Nat.add_sub_cancel]
    ring
  · intro q _ h
    simp only [Nat.add_sub_cancel] at h
    refine h.trans ⟨3*K*z, ?_⟩
    rw [hz]
    ring

lemma square_data {x : ℕ} (T : Finset ℕ) (h1764 : 1764 ∣ x)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ p^2 ∣ x) :
    0 < (∏ p ∈ T, p) ∧ 36*(∏ p ∈ T, p)^2 ∣ x ∧
      (27 ∣ x → 108*(∏ p ∈ T, p)^2 ∣ x) := by
  have cp (p : ℕ) (hp : p ∈ T) : p.Coprime 36 ∧ p.Coprime 108 := by
    obtain ⟨hprime,hfive,_⟩ := hT p hp
    have hc2 : p.Coprime 2 := hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hc3 : p.Coprime 3 := hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact ⟨(hc2.pow_right 2).mul_right (hc3.pow_right 2),
      (hc2.pow_right 2).mul_right (hc3.pow_right 3)⟩
  refine ⟨Finset.prod_pos (fun p h => (hT p h).1.pos), ?_, ?_⟩
  · exact pack_squares T ((by decide : 36 ∣ 1764).trans h1764) fun p h =>
      ⟨(hT p h).1,(cp p h).1,(hT p h).2.2⟩
  · intro h27
    have h108 := (show Nat.Coprime 4 27 by decide).mul_dvd_of_dvd_of_dvd
      ((by decide : 4 ∣ 1764).trans h1764) h27
    exact pack_squares T h108 fun p h => ⟨(hT p h).1,(cp p h).2,(hT p h).2.2⟩

/-- Each unique positive preimage in the core is divisible by the modulus for its case. -/
lemma forced_modulus (cert : H3) {x : ℕ} (hx : 0 < x) (h1764 : 1764 ∣ x)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) :
    (27 ∣ x ∧ 108 * 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697 ^ 2 ∣ x) ∨
    (¬ 27 ∣ x ∧ 36 * 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341 ^ 2 ∣ x) := by
  let S := x.primeFactors.filter (fun q => 5 ≤ q ∧ q^2 ∣ x)
  have spec (q : ℕ) : q ∈ S ↔ q.Prime ∧ 5 ≤ q ∧ q^2 ∣ x := by
    simp only [S,Finset.mem_filter,Nat.mem_primeFactors]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,(dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans h.2.2,hx.ne'⟩,h.2⟩
  have seven : 7 ∈ S := (spec 7).mpr ⟨by decide,by decide,(by decide : 7^2 ∣ 1764).trans h1764⟩
  have good := fun q (hq : q ∈ S) => And.intro ((spec q).mp hq).1 ((spec q).mp hq).2.1
  let coeff : ℕ := if 27 ∣ x then 18 else 12
  have closed (T : Finset ℕ) (ht : T ⊆ S) (p : ℕ) (hp : p.Prime)
      (hform : p = 6*(∏ q ∈ T, q)+1 ∨ p = coeff*(∏ q ∈ T, q)+1) : p ∈ S := by
    let K := ∏ q ∈ T, q
    obtain ⟨hK,h36,h108⟩ := square_data T h1764 (fun q hq => (spec q).mp (ht hq))
    change 0 < K at hK
    change 36*K^2 ∣ x at h36
    change 27 ∣ x → 108*K^2 ∣ x at h108
    change p = 6*K+1 ∨ p = coeff*K+1 at hform
    apply (spec p).mpr
    refine ⟨hp,?_⟩
    rcases hform with h | h
    · subst p
      have hd : (6*K)*(6*K) ∣ x := by
        convert h36 using 1
        ring
      exact ⟨by omega,supported_switch hx (by positivity) (by positivity) hd (fun _ _ h => h) hp unique⟩
    · by_cases h27 : 27 ∣ x
      · simp [coeff,h27] at h
        subst p
        have hd : (18*K)*(6*K) ∣ x := by
          convert h108 h27 using 1
          ring
        have hs (q : ℕ) (hq : q.Prime) (hqdiv : q ∣ 18*K) : q ∣ 6*K := by
          rw [show 18*K = 3*(6*K) by ring] at hqdiv
          rcases hq.dvd_mul.mp hqdiv with h3 | h6
          · exact h3.trans (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) K)
          · exact h6
        exact ⟨by omega,supported_switch hx (by positivity) (by positivity) hd hs hp unique⟩
      · simp [coeff,h27] at h
        subst p
        exact ⟨by omega,twelve_switch hx hK h36 h27 hp unique⟩

  have allowed : coeff = 12 ∨ coeff = 18 := by
    by_cases h : 27 ∣ x <;> simp [coeff,h]
  have hdiv := cert coeff allowed S good seven closed
  obtain ⟨_,h36,h108⟩ := square_data S h1764 (fun q hq => (spec q).mp hq)
  by_cases h27 : 27 ∣ x
  · simp [coeff,h27] at hdiv
    let M : ℕ := 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697
    change M ∣ ∏ q ∈ S, q at hdiv
    have D := (mul_dvd_mul_left 108 (pow_dvd_pow_of_dvd hdiv 2)).trans (h108 h27)
    exact Or.inl ⟨h27,D⟩
  · simp [coeff,h27] at hdiv
    let M : ℕ := 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341
    change M ∣ ∏ q ∈ S, q at hdiv
    have D := (mul_dvd_mul_left 36 (pow_dvd_pow_of_dvd hdiv 2)).trans h36
    exact Or.inr ⟨h27,D⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085758_R1.H2 := by
  intro small large cert
  unfold OMA.R_oeis_a085758_R1.H2
  intro m x hx hphi h1764
  by_contra hnone
  have unique (y : ℕ) (hy : 0 < y) (heq : y.totient = x.totient) : y=x :=
    by_contra fun hne => hnone ⟨y,hy,heq.trans hphi,hne⟩
  rcases forced_modulus cert hx h1764 unique with ⟨_,D⟩ | ⟨h27,D⟩
  · let M : ℕ := 43770353591405275089831296428412118812374682831117478768289629868452063805333880329263291188571742521999253081802926794047972690877306937631109813778452739230922362766058830658638195804628083695490243724276086985219257425543710050694061623345821766008085946800110198410704191171076824491645766803579375043418005656362751120999124849999930405504855712806810232993503438969895851191960758166154439639623955291305871703907510842983458385338070388679900202949859763059304085011817053245955846179185564100379462484212810109697
    change 108 * M^2 ∣ x at D
    obtain ⟨n,hn⟩ := D
    have hn0 : 0 < n := by by_contra! h; simp [show n = 0 by omega] at hn; omega
    obtain ⟨y,hy,he,hne⟩ := large n hn0
    change y.totient = (108*M^2*n).totient at he
    change y ≠ 108*M^2*n at hne
    rw [← hn] at he hne
    exact hne (unique y hy he)
  · let M : ℕ := 16711499084467769043451568965528355375116008397531459057518715254732010318892171856599616469184037717941431252235506793178699642540637022100142529142168907855773032432177238324494374335059132889033763080876021076708635086194236838609413593236344477954709280755751601942274060045824895950659421096653161024671873797232147332238252024385580744361815376912395845203193467426189323369061685371697124789321856117279607576221993718062241294474705474330559008105016132926350541616057014127188939105405794769557154762101678692341
    change 36 * M^2 ∣ x at D
    obtain ⟨n,hn⟩ := D
    have hn0 : 0 < n := by by_contra! h; simp [show n = 0 by omega] at hn; omega
    have h3n : ¬ 3 ∣ n := by
      rintro ⟨z,hz⟩
      apply h27
      refine ⟨4*M^2*z,?_⟩
      rw [hn,hz]
      ring
    obtain ⟨y,hy,he,hne⟩ := small n hn0 h3n
    change y.totient = (36*M^2*n).totient at he
    change y ≠ 36*M^2*n at hne
    rw [← hn] at he hne
    exact hne (unique y hy he)

end OMA.R_oeis_a085758_R1_H2_R2
