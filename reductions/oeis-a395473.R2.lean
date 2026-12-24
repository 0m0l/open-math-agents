import OMAStatements.S_oeis_a395473

/-!
Credit: @PythonProgrammer77. Source problem by Sudharsan Rajendiran.

Every positive multiple of four is realized infinitely often, using the established sieve
estimate of Heath-Brown as applied in Garcia et al., arXiv:1607.07951v1, Lemma 9.1.
For the remaining composite values the open input is an elementary existence question
about prime divisors of even integers. The prime-power conditions characterize the
image of the Carmichael function. The sieve accommodates both prime and semiprime predecessors.
-/
namespace OMA.R_oeis_a395473_R2

open ArithmeticFunction OMA.S_oeis_a395473

/-- A consequence of the quantitative sieve in the progression 2951 mod 70224.
The odd part of (p−1) has at most two prime factors counted with multiplicity. -/
def H1 : Prop := ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u : ℕ, p = 2*u+1 ∧ Odd u ∧
  (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r*s)

/-- The residual arithmetic problem on the exponent, after removing all multiples of four. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → ¬ k.Prime → ¬ 4 ∣ k → ∀ B : ℕ,
    ∃ e : ℕ, B < e ∧ Even e ∧ (e/2).divisors.card = k ∧
    (∀ q ∈ e.primeFactors, q ≠ 2 →
      q-1 ∣ e ∨ ∃ d ∈ e.divisors, q^(e.factorization q) ∣ d ∧ (d+1).Prime)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b3267d1173943de87b23075f3912a08088a4dbc/proofs/oeis-a395473.R1.H1.lean (via LTS Wiki)
-- The character-field argument is by uwe-schwarz. Its field and finite-dimensional instance are local.
theorem field_count (N : ℕ) (hN : 3 ≤ N) :
    a N = (carmichael N / 2).divisors.card := by
  let rootField (d : ℕ) : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ ((Units.val : ℂˣ → ℂ) '' (rootsOfUnity d ℂ : Set ℂˣ))

  have character_orders (n d : ℕ) [NeZero n] :
      (∃ χ : DirichletCharacter ℂ n, orderOf χ = d) ↔ d ∣ carmichael n := by
    rw [carmichael_eq_exponent' n]
    let e := (MulChar.mulEquiv_units (ZMod n) ℂ).some
    constructor
    · rintro ⟨χ,rfl⟩
      rw [← e.orderOf_eq χ]
      exact Monoid.order_dvd_exponent _
    · intro hd
      obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (G := (ZMod n)ˣ)
        Monoid.ExponentExists.of_finite
      rw [← hx] at hd
      refine ⟨e.symm (x ^ (orderOf x / d)), (e.symm.orderOf_eq _).trans ?_⟩
      exact orderOf_pow_orderOf_div (orderOf_pos x).ne' hd

  have character_range {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
      χ.toUnitHom.range = rootsOfUnity (orderOf χ) ℂ := by
    classical
    let f := χ.toUnitHom
    let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have hf : orderOf f = orderOf χ := MulChar.mulEquivToUnitHom.orderOf_eq χ
    have hfpos : orderOf f ≠ 0 := by
      rw [hf]
      let e := (MulChar.mulEquiv_units (ZMod n) ℂ).some
      rw [← e.orderOf_eq χ]
      exact (orderOf_pos _).ne'
    let : NeZero (orderOf f) := ⟨hfpos⟩
    change f.range = rootsOfUnity (orderOf χ) ℂ
    rw [← hf]
    apply Subgroup.eq_of_le_of_card_ge
    · rintro y ⟨x,rfl⟩
      apply (mem_rootsOfUnity _ _).mpr
      change f x ^ orderOf f = 1
      rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]
      rfl
    · rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity]
      apply Nat.le_of_dvd Nat.card_pos
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply MonoidHom.ext
      intro x
      rw [MonoidHom.pow_apply]
      change f x ^ Nat.card f.range = 1
      have hc := orderOf_dvd_natCard (f.rangeRestrict x)
      have he := orderOf_dvd_iff_pow_eq_one.mp hc
      exact congrArg Subtype.val he

  have character_field {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
      IntermediateField.adjoin ℚ (Set.range χ) = rootField (orderOf χ) := by
    classical
    unfold rootField
    rw [← character_range χ]
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
    · rintro _ ⟨x,rfl⟩
      by_cases h : IsUnit x
      · rw [DirichletCharacter.toUnitHom_eq_char' χ h]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_,⟨_,rfl⟩,rfl⟩
      · rw [MulChar.map_nonunit _ h]
        exact zero_mem _
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      rw [MulChar.coe_toUnitHom]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_,rfl⟩

  have registered_count (n : ℕ) [NeZero n] :
      OMA.S_oeis_a395473.a n =
      (rootField '' {d : ℕ | d ∣ carmichael n}).ncard := by
    unfold OMA.S_oeis_a395473.a
    congr 1
    ext K
    constructor
    · rintro ⟨χ,rfl⟩
      exact ⟨_, (character_orders n _).mp ⟨χ,rfl⟩, (character_field χ).symm⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨χ,rfl⟩ := (character_orders n d).mpr hd
      exact ⟨χ,(character_field χ).symm⟩

  have simple_rootField {d : ℕ} [NeZero d] {ζ : ℂ} (h : IsPrimitiveRoot ζ d) :
      rootField d = IntermediateField.adjoin ℚ {ζ} := by
    unfold rootField
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨i,_,hi⟩ := h.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' d u).mp hu)
      rw [← hi]
      exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)) i
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      let hunit := h.isUnit (NeZero.ne d)
      refine IntermediateField.subset_adjoin ℚ _ ⟨hunit.unit,?_,hunit.unit_spec⟩
      apply (mem_rootsOfUnity' d _).mpr
      simpa only [IsUnit.unit_spec] using h.pow_eq_one

  have rootField_degree (d : ℕ) [NeZero d] :
      Module.finrank ℚ (rootField d) = d.totient := by
    obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
    rw [simple_rootField h, IntermediateField.adjoin.finrank ((h.isIntegral (NeZero.pos d)).tower_top (A := ℚ)),
      ← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)),
      Polynomial.natDegree_cyclotomic]

  let rootFieldFinite (d : ℕ) [NeZero d] : FiniteDimensional ℚ (rootField d) := by
    obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
    rw [simple_rootField h]
    exact IntermediateField.adjoin.finiteDimensional ((h.isIntegral (NeZero.pos d)).tower_top (A := ℚ))

  have rootField_mono {a b : ℕ} (h : a ∣ b) : rootField a ≤ rootField b := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact (Set.image_mono (rootsOfUnity_le_of_dvd (M := ℂ) h)).trans (IntermediateField.subset_adjoin ℚ _)

  have odd_rootField {d : ℕ} [NeZero d] (h : Odd d) : rootField d = rootField (2*d) := by
    apply IntermediateField.eq_of_le_of_finrank_eq (rootField_mono (dvd_mul_left d 2))
    rw [rootField_degree,rootField_degree,Nat.totient_two_mul_of_odd h]

  have has_primitive (d : ℕ) [NeZero d] :
      ∃ x : rootField d, IsPrimitiveRoot x d := by
    obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
    have hm : ζ ∈ rootField d := by
      rw [simple_rootField h]
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
    refine ⟨⟨ζ,hm⟩,?_⟩
    exact IsPrimitiveRoot.of_map_of_injective (f := (rootField d).val) h (rootField d).val.injective

  have even_rootField_injective {a b : ℕ} [NeZero a] [NeZero b]
      (ha : Even a) (hb : Even b) (h : rootField a = rootField b) : a = b := by
    obtain ⟨x,hx⟩ := has_primitive a
    obtain ⟨y,hy⟩ : ∃ y : rootField a, IsPrimitiveRoot y b := h ▸ has_primitive b
    have hl := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hx hy
      (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos a) (NeZero.pos b)))
    rw [rootField_degree] at hl
    have hlpos : 0 < (Nat.lcm a b).totient := Nat.totient_pos.mpr (Nat.lcm_pos (NeZero.pos a) (NeZero.pos b))
    have hdeg : a.totient = b.totient := by rw [← rootField_degree a,← rootField_degree b,h]
    have hl' := Nat.le_of_dvd hlpos (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_left a b))
    have left := Even.eq_of_totient_eq_totient (Nat.dvd_lcm_left a b) ha (le_antisymm hl' hl)
    have right := Even.eq_of_totient_eq_totient (Nat.dvd_lcm_right a b) hb (hdeg.symm.trans (le_antisymm hl' hl))
    exact left.trans right.symm

  have count_even_spectrum {m : ℕ} (hm : 0 < m) :
      (rootField '' {d : ℕ | d ∣ 2*m}).ncard = m.divisors.card := by
    classical
    have hs : rootField '' {d : ℕ | d ∣ 2*m} =
        (fun i => rootField (2*i)) '' (↑m.divisors : Set ℕ) := by
      ext K
      constructor
      · rintro ⟨d,hd,rfl⟩
        change d ∣ 2*m at hd
        let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (by positivity) hd⟩
        rcases Nat.even_or_odd d with he | ho
        · obtain ⟨i,hi⟩ := he.two_dvd
          subst d
          exact ⟨i,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd,hm.ne'⟩,rfl⟩
        · refine ⟨d,Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩,(odd_rootField ho).symm⟩
          exact (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd
      · rintro ⟨i,hi,rfl⟩
        exact ⟨2*i,Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hi).1,rfl⟩
    have inj : Set.InjOn (fun i => rootField (2*i)) (↑m.divisors : Set ℕ) := by
      intro i hi j hj h
      let : NeZero i := ⟨ne_zero_of_dvd_ne_zero hm.ne' (Nat.mem_divisors.mp hi).1⟩
      let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hm.ne' (Nat.mem_divisors.mp hj).1⟩
      have eq := even_rootField_injective (even_two.mul_right i) (even_two.mul_right j) h
      omega
    rw [hs,inj.ncard_image]
    simp

  have field_count_of_three_le {n : ℕ} (hn : 3 ≤ n) :
      OMA.S_oeis_a395473.a n = (carmichael n / 2).divisors.card := by
    let : NeZero n := ⟨by omega⟩
    let : Fact (2 < n) := ⟨by omega⟩
    have hpos : carmichael n ≠ 0 := by
      rw [carmichael_eq_exponent']
      exact Monoid.exponent_ne_zero_of_finite
    have he : Even (carmichael n) := by
      rcases Nat.even_or_odd (carmichael n) with h | h
      · exact h
      · have hbad := pow_carmichael (-1 : (ZMod n)ˣ)
        rw [h.neg_one_pow] at hbad
        exact (ZMod.neg_one_ne_one (by exact congrArg Units.val hbad)).elim
    obtain ⟨m,hm⟩ := he.two_dvd
    rw [registered_count,hm,count_even_spectrum (by omega : 0 < m)]
    simp
  exact field_count_of_three_le hN

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b3267d1173943de87b23075f3912a08088a4dbc/reductions/oeis-a395473.R1.lean (via LTS Wiki)
/-- Attach a power of two to a prime whose predecessor has prescribed odd part. -/
theorem scaled_odd_prime {A j u r : ℕ} (hj : j ≤ A) (hu : Odd u)
    (hr : r.Prime) (he : r = 2^(j+1)*u+1) :
    OMA.S_oeis_a395473.a (2^(A+3)*r) = (A+1)*u.divisors.card := by
  have hu0 : 0 < u := by rcases hu with ⟨v,hv⟩; omega
  have htw : 2 ≤ 2^(j+1) := Nat.le_pow (by omega)
  have hr3 : 3 ≤ r := by nlinarith [Nat.mul_le_mul_right (2^(j+1)) hu0]
  have co := Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))
  have cu := Nat.coprime_two_left.mpr hu
  have hc : carmichael r = r-1 := by
    have h := carmichael_pow_of_prime_ne_two 1 hr (by omega)
    simpa [Nat.totient_prime hr] using h
  have he' : r-1 = 2^(j+1)*u := by omega
  have ha : 2^(A+1) = 2^(j+1)*2^(A-j) := by
    rw [← pow_add, show (j+1)+(A-j)=A+1 by omega]
  have hlcm : Nat.lcm (2^(A+1)) (2^(j+1)*u) = 2^(A+1)*u := by
    rw [ha,Nat.lcm_mul_left,(cu.pow_left _).lcm_eq_mul,mul_assoc]
  rw [field_count _ (hr3.trans (Nat.le_mul_of_pos_left _ (by positivity))),
    carmichael_mul (co.pow_left _),hc,he',carmichael_two_pow_of_ne_two (by omega : A+3 ≠ 2)]
  rw [show A+3-2=A+1 by omega,hlcm,pow_succ',mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0<2),(cu.pow_left _).card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two]
  simp

/-- A prime half-predecessor cannot have a repeated prime factor beyond the prime 19. -/
theorem half_nonsquare {p r : ℕ} (hp : p.Prime) (h : p = 2*(r*r)+1) (large : 19 < p)
    (hr : r.Prime) : False := by
  have ne : r ≠ 3 := by rintro rfl; omega
  have rem : r%3=1 ∨ r%3=2 := by
    have h3 : ¬ 3 ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp d).symm
    have := Nat.mod_lt r (by decide : 0<3)
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    omega
  have d : 3 ∣ p := by
    rw [Nat.dvd_iff_mod_eq_zero,h]
    rcases rem with rem|rem <;> simp [Nat.add_mod,Nat.mul_mod,rem]
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d
  omega

/-- The odd part has two or four divisors, independently of which sieve alternative occurs. -/
theorem divisor_choices {p u : ℕ} (hp : p.Prime) (large : 19 < p)
    (h : p=2*u+1) (hu : u.Prime ∨ ∃ r s, r.Prime ∧ s.Prime ∧ u=r*s) :
    u.divisors.card = 2 ∨ u.divisors.card = 4 := by
  rcases hu with hu|⟨r,s,hr,hs,rfl⟩
  · left
    simp [hu.divisors,hu.ne_one.symm]
  · right
    have diff : r ≠ s := fun eq => by subst s; exact half_nonsquare hp h large hr
    rw [(Nat.coprime_primes hr hs).mpr diff |>.card_divisors_mul]
    have primeCard (x : ℕ) (hx : x.Prime) : x.divisors.card=2 := by
      simp [hx.divisors,hx.ne_one.symm]
    rw [primeCard _ hr,primeCard _ hs]

/-- Every qualifying prime yields a modulus with the prescribed character-field count and with
that prime as its odd part. The bound depends only on the requested count. -/
theorem realize_four {p t : ℕ} (good : p.Prime ∧ ∃ u : ℕ, p = 2*u+1 ∧ Odd u ∧
  (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r*s)) (large : 19 < p) (ht : 0 < t) :
    ∃ m j : ℕ, m=2^j*p ∧ p ≤ m ∧ m ≤ 2^(2*t+2)*p ∧ a m = 4*t := by
  obtain ⟨hp,u,h,odd,hu⟩ := good
  have mk (v : ℕ) (hv : 0<v) : a (2^(v-1+3)*p) = v*u.divisors.card := by
    have sc := scaled_odd_prime (A := v-1) (j := 0) (Nat.zero_le _) odd hp
      (by simpa using h)
    simpa [Nat.sub_add_cancel (show 1≤v by omega)] using sc
  rcases divisor_choices hp large h hu with ch|ch
  · refine ⟨_,2*t-1+3,rfl,Nat.le_mul_of_pos_left _ (by positivity),?_,?_⟩
    · rw [show 2*t-1+3=2*t+2 by omega]
    · rw [mk _ (by omega),ch]; omega
  · refine ⟨_,t-1+3,rfl,Nat.le_mul_of_pos_left _ (by positivity),?_,?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    · rw [mk _ ht,ch]; omega

theorem infinitely_four (sieve : H1)
    (t : ℕ) (ht : 0 < t) : Set.Infinite {m : ℕ | 1 ≤ m ∧ a m = 4*t} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,good⟩ := sieve (max B 19)
  obtain ⟨m,_,_,lo,_,val⟩ := realize_four good (lt_of_le_of_lt (le_max_right _ _) hp) ht
  exact ⟨m,⟨by omega,val⟩,(lt_of_le_of_lt (le_max_left _ _) hp).trans_le lo⟩

private theorem lambda_prime {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) :
    carmichael p = p-1 := by
  simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp ne

theorem local_supplier {e q : ℕ} (nz : e ≠ 0) (mem : q ∈ e.primeFactors)
    (law : ∀ q ∈ e.primeFactors, q ≠ 2 →
      q-1 ∣ e ∨ ∃ d ∈ e.divisors, q^(e.factorization q) ∣ d ∧ (d+1).Prime) : ∃ n : ℕ, carmichael n ∣ e ∧ q^(e.factorization q) ∣ carmichael n := by
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  let k := e.factorization q
  have pos : 0<k := Nat.Prime.factorization_pos_of_dvd prime nz dvd
  have power : q^k ∣ e := Nat.ordProj_dvd e q
  by_cases two : q=2
  · subst q
    refine ⟨2^(k+2),?_,?_⟩ <;> rw [carmichael_two_pow_of_ne_two (by omega : k+2≠2)]
    · simpa using power
    · simp [k]
  rcases law q mem two with prev|⟨d,hd,hq,hr⟩
  · have cop : (q^k).Coprime (q-1) := by
      have h : q.Coprime (q-1) := by
        nth_rw 1 [show q = (q-1)+1 by have := prime.pos; omega]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      exact h.pow_left _
    refine ⟨q^(k+1),?_,?_⟩ <;> rw [carmichael_pow_of_prime_ne_two _ prime two,Nat.totient_prime_pow_succ prime]
    · exact cop.mul_dvd_of_dvd_of_dvd power prev
    · exact dvd_mul_right _ _
  · have qle : q ≤ q^k := Nat.le_pow pos
    have dpos := Nat.pos_of_mem_divisors hd
    have dle : q^k ≤ d := Nat.le_of_dvd dpos hq
    have lt := prime.two_le
    have dd : d+1 ≠ 2 := by omega
    refine ⟨d+1,?_,?_⟩ <;> rw [lambda_prime hr dd,Nat.add_sub_cancel]
    · exact Nat.dvd_of_mem_divisors hd
    · exact hq

private theorem combine {e : ℕ} (s : Finset ℕ)
    (each : ∀ q ∈ s, ∃ n : ℕ, carmichael n ∣ e ∧ q^(e.factorization q) ∣ carmichael n) :
    ∃ n : ℕ, carmichael n ∣ e ∧ ∀ q ∈ s, q^(e.factorization q) ∣ carmichael n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : carmichael 1=1 := by
      simpa using carmichael_two_pow_of_le_two (show 0≤2 by decide)
    exact ⟨1,by simp [h],by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,pu⟩ := each a (Finset.mem_insert_self _ _)
    obtain ⟨v,hv,pv⟩ := ih (fun q hq => each q (Finset.mem_insert_of_mem hq))
    refine ⟨Nat.lcm u v,?_,?_⟩ <;> rw [carmichael_lcm]
    · exact Nat.lcm_dvd hu hv
    · intro q h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact pu.trans (Nat.dvd_lcm_left _ _)
      · exact (pv _ h).trans (Nat.dvd_lcm_right _ _)

theorem realizes_exponent {e : ℕ} (nz : e ≠ 0) (law : ∀ q ∈ e.primeFactors, q ≠ 2 →
      q-1 ∣ e ∨ ∃ d ∈ e.divisors, q^(e.factorization q) ∣ d ∧ (d+1).Prime) :
    ∃ n : ℕ, carmichael n = e := by
  obtain ⟨n,hn,comp⟩ := combine e.primeFactors (fun _ hq => local_supplier nz hq law)
  refine ⟨n,Nat.dvd_antisymm hn ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp h
  by_cases hk : k=0
  · simp [hk]
  have pdvd := (dvd_pow_self p hk).trans h
  have leexp := (hp.pow_dvd_iff_le_factorization nz).mp h
  exact (pow_dvd_pow p leexp).trans (comp p (hp.mem_primeFactors pdvd nz))

theorem modulus_bound {e n : ℕ} (nz : e ≠ 0) (h : carmichael n = e) : e ≤ n := by
  have hn : n ≠ 0 := by rintro rfl; simp_all
  have pos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  exact h ▸ (Nat.le_of_dvd pos (carmichael_dvd_totient n)).trans (Nat.totient_le n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395473.main := by
  intro sieve residual k hk composite
  by_cases four : 4 ∣ k
  · obtain ⟨t,rfl⟩ := four
    exact infinitely_four sieve t (by omega)
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨e,large,_he,card,law⟩ := residual k hk composite four (max B 2)
  have ge : 2 < e := (le_max_right B 2).trans_lt large
  obtain ⟨n,hn⟩ := realizes_exponent (by omega : e ≠ 0) law
  have ne := modulus_bound (by omega : e ≠ 0) hn
  refine ⟨n,⟨by omega,?_⟩,((le_max_left B 2).trans_lt large).trans_le ne⟩
  rw [field_count n (by omega),hn,card]

end OMA.R_oeis_a395473_R2
