import OMAStatements.S_oeis_a352627

-- Reduction oeis-a352627.R2 of A352627: Number of ways to write n as a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2, where a,b,c,d are nonnegative integers.
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a352627_R2

/-- Residual progression 1 mod 4: n is larger than the checked prefix, has
no nontrivial fourth-power divisor, and every small quartic shift fails the
binary norm test. Only a pair c,d and a prime-factor test are required. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n % 4 = 1 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

/-- Residual progression 2 mod 4: n is larger than the checked prefix, has
no nontrivial fourth-power divisor, and every small quartic shift fails the
binary norm test. Only a pair c,d and a prime-factor test are required. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → n % 4 = 2 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

/-- Residual progression 3 mod 4: n is larger than the checked prefix, has
no nontrivial fourth-power divisor, and every small quartic shift fails the
binary norm test. Only a pair c,d and a prime-factor test are required. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000 < n → n % 4 = 3 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

open Nat

-- Exact representation criterion for the norm from Z[sqrt(-2)].
set_option maxHeartbeats 0 in
private theorem nat_rep_iff (n : ℕ) : (∃ a b : ℕ, a^2+2*b^2=n) ↔
    ∀ p∈n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n) := by
  let Rep (n : ℕ) : Prop := ∃ a b : ℤ, a^2+2*b^2=(n:ℤ)

  have rep_mul {m n : ℕ} (hm : Rep m) (hn : Rep n) : Rep (m*n) := by
    obtain ⟨a,b,ha⟩ := hm
    obtain ⟨c,d,hc⟩ := hn
    refine ⟨a*c-2*b*d,a*d+b*c,?_⟩
    calc
      (a*c-2*b*d)^2+2*(a*d+b*c)^2=(a^2+2*b^2)*(c^2+2*d^2) := by ring
      _ = (↑(m*n):ℤ) := by rw [ha,hc]; push_cast; rfl

  have rep_sq (n : ℕ) : Rep (n^2) := ⟨n,0,by push_cast; ring⟩

  have centered (a : ℤ) (m : ℕ) (hm : 0 < m) :
      ∃ r q : ℤ, a=r+(m:ℤ)*q ∧ -(m:ℤ) ≤ 2*r ∧ 2*r ≤ m := by
    let x := a%(m:ℤ)
    let q := a/(m:ℤ)
    have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
    have hx0 : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hxm : x < m := Int.emod_lt_of_pos _ hm'
    have he : x+(m:ℤ)*q=a := Int.emod_add_mul_ediv a m
    by_cases h : 2*x ≤ m
    · exact ⟨x,q,he.symm,by omega,h⟩
    · refine ⟨x-(m:ℤ),q+1,?_,by omega,by omega⟩
      linarith

  have prime_rep (p : ℕ) (hp : p.Prime)
      (hgood : p=2 ∨ p%8=1 ∨ p%8=3) : Rep p := by
    classical
    rcases hgood with rfl|hgood
    · exact ⟨0,1,by norm_num⟩
    have hp2 : p≠2 := by intro h; subst h; norm_num at hgood
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hgood
    let r := z.val
    have hrp : r < p := ZMod.val_lt z
    have hrz : (r:ZMod p)=z := ZMod.natCast_zmod_val z
    have hdiv : p∣r^2+2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hrz,pow_two,←hz]
      ring
    obtain ⟨v,hv⟩ := hdiv
    have hr0 : 0 < r := by
      by_contra! h
      have he : r=0 := by omega
      rw [he] at hv
      norm_num at hv
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (show p∣2 from ⟨v,hv⟩)
      omega
    have hlt : r^2+2 < p^2 := by
      have h1 := Nat.pow_le_pow_left (show r+1 ≤ p by omega) 2
      nlinarith
    have hvpos : 0 < v := by
      by_contra! hh
      have : v=0 := by omega
      simp [this] at hv
    have hvlt : v < p := by
      by_contra! hh
      have h := Nat.mul_le_mul_left p hh
      nlinarith
    have hex : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ a b : ℤ, a^2+2*b^2=(m:ℤ)*p := by
      refine ⟨v,hvpos,hvlt,r,1,?_⟩
      have hh : (r:ℤ)^2+2=(p:ℤ)*v := by exact_mod_cast hv
      nlinarith
    let m := Nat.find hex
    obtain ⟨hm,hm',a,b,hab⟩ := Nat.find_spec hex
    change 0 < m at hm
    change m < p at hm'
    change a^2+2*b^2=(m:ℤ)*p at hab
    by_cases hm1 : m=1
    · exact ⟨a,b,by simpa [hm1] using hab⟩
    have hmz : 0 < (m:ℤ) := by exact_mod_cast hm
    obtain ⟨r,u,har,hra,hrb⟩ := centered a m hm
    obtain ⟨s,v,hbs,hsa,hsb⟩ := centered b m hm
    have hdiff : a^2+2*b^2 = r^2+2*s^2+
        (m:ℤ)*(2*r*u+(m:ℤ)*u^2+4*s*v+2*(m:ℤ)*v^2) := by
      rw [har,hbs]
      ring
    obtain ⟨q,hq⟩ : (m:ℤ)∣r^2+2*s^2 := by
      refine ⟨(p:ℤ)-(2*r*u+(m:ℤ)*u^2+4*s*v+2*(m:ℤ)*v^2),?_⟩
      nlinarith [hdiff,hab]
    have hrs : r≠0 ∨ s≠0 := by
      by_contra! h
      have ha : a=(m:ℤ)*u := by rw [har,h.1]; ring
      have hb : b=(m:ℤ)*v := by rw [hbs,h.2]; ring
      have e : (m:ℤ)*((m:ℤ)*(u^2+2*v^2))=(m:ℤ)*p := by
        calc
          _ = a^2+2*b^2 := by rw [ha,hb]; ring
          _ = _ := hab
      have ee : (m:ℤ)*(u^2+2*v^2)=(p:ℤ) := mul_left_cancel₀ (ne_of_gt hmz) e
      have hd : m∣p := Int.natCast_dvd_natCast.mp ⟨_,ee.symm⟩
      rcases hp.eq_one_or_self_of_dvd m hd with h|h <;> omega
    have hnorm : 0 < r^2+2*s^2 := by
      rcases hrs with h|h
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg s]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg r]
    have hqpos : 0 < q := by
      by_contra! h
      have hmul := mul_nonpos_of_nonneg_of_nonpos hmz.le h
      omega
    have hrr : 0 ≤ ((m:ℤ)-2*r)*((m:ℤ)+2*r) :=
      mul_nonneg (by omega) (by omega)
    have hss : 0 ≤ ((m:ℤ)-2*s)*((m:ℤ)+2*s) :=
      mul_nonneg (by omega) (by omega)
    have hlt' : r^2+2*s^2 < (m:ℤ)^2 := by
      nlinarith [sq_pos_of_pos hmz]
    have hq_lt : q < (m:ℤ) := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_left h hmz.le
      nlinarith
    have hqz : (q.toNat:ℤ)=q := Int.toNat_of_nonneg hqpos.le
    have hr' : r=a-(m:ℤ)*u := by linarith
    have hs' : s=b-(m:ℤ)*v := by linarith
    let A := (p:ℤ)-a*u-2*b*v
    let B := b*u-a*v
    have hx : a*r+2*b*s=(m:ℤ)*A := by
      rw [hr',hs']
      dsimp [A]
      linear_combination hab
    have hy : a*s-b*r=(m:ℤ)*B := by
      rw [hr',hs']
      dsimp [B]
      ring
    have he : (m:ℤ)^2*(A^2+2*B^2)=(m:ℤ)^2*((p:ℤ)*q) := by
      calc
        _ = ((m:ℤ)*A)^2+2*((m:ℤ)*B)^2 := by ring
        _ = (a*r+2*b*s)^2+2*(a*s-b*r)^2 := by rw [←hx,←hy]
        _ = (a^2+2*b^2)*(r^2+2*s^2) := by ring
        _ = _ := by rw [hab,hq]; ring
    have hnew : A^2+2*B^2=(p:ℤ)*q := mul_left_cancel₀ (by positivity) he
    have he' : A^2+2*B^2=(q.toNat:ℤ)*p := by rw [hqz]; linarith
    have hqnat : 0 < q.toNat := by omega
    have hqnatlt : q.toNat < m := by omega
    have hfind := Nat.find_min' hex ⟨hqnat,lt_trans hqnatlt hm',A,B,he'⟩
    change m ≤ q.toNat at hfind
    omega

  have rep_good_factors (n : ℕ)
      (h : ∀ p ∈ n.primeFactors, p=2 ∨ p%8=1 ∨ p%8=3) : Rep n := by
    induction n using Nat.recOnMul with
    | zero => exact ⟨0,0,by norm_num⟩
    | one => exact ⟨1,0,by norm_num⟩
    | prime p hp =>
      exact prime_rep p hp (h p (by simp [hp.primeFactors]))
    | mul a b iha ihb =>
      by_cases hz : a*b=0
      · rw [hz]; exact ⟨0,0,by norm_num⟩
      exact rep_mul (iha fun p hp => h p (Nat.primeFactors_mono (dvd_mul_right a b) hz hp))
        (ihb fun p hp => h p (Nat.primeFactors_mono (dvd_mul_left b a) hz hp))

  have rep_of_even_bad (n : ℕ)
      (h : ∀ p ∈ n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n)) : Rep n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨0,0,by norm_num⟩
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
    rw [←he]
    apply rep_mul (rep_sq b)
    apply rep_good_factors a
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hmem : p∈n.primeFactors := Nat.primeFactors_mono ⟨b^2,by rw [←he,mul_comm]⟩ hn.ne' hp
    by_cases hp2 : p=2
    · exact Or.inl hp2
    have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hprime).mpr hp2
    by_contra! hg
    have hbad : p%8=5 ∨ p%8=7 := by omega
    have hv := h p hmem hbad
    haveI : Fact p.Prime := ⟨hprime⟩
    have hf : a.factorization p=1 := by
      have hle := hs.natFactorization_le_one p
      have hge := (hprime.dvd_iff_one_le_factorization ha.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      omega
    rw [Nat.factorization_def a hprime] at hf
    rw [←he,padicValNat.mul (by positivity) ha.ne',padicValNat.pow,hf] at hv
    obtain ⟨q,hq⟩ := hv
    omega

  have divisible_coords (p n : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (a b : ℤ) (he : a^2+2*b^2=(n:ℤ)) (hd : p∣n) :
      (p:ℤ)∣a ∧ (p:ℤ)∣b := by
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 : p≠2 := by intro h; subst h; norm_num at hbad
    have hcast : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have eqz := congrArg (fun x : ℤ => (x:ZMod p)) he
    push_cast at eqz
    rw [hcast] at eqz
    have hzB : (b:ZMod p)=0 := by
      by_contra hB
      have hf : ((a:ZMod p)/(b:ZMod p))^2 = -2 := by
        field_simp [hB]
        linear_combination eqz
      have hsq : IsSquare (-2:ZMod p) := ⟨(a:ZMod p)/(b:ZMod p),by simpa [pow_two] using hf.symm⟩
      have hg := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
      omega
    have hzA : (a:ZMod p)=0 := by simpa [hzB] using eqz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzA,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzB⟩

  have even_val_of_rep (p : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (n : ℕ) (hr : Rep n) : Even (padicValNat p n) := by
    haveI : Fact p.Prime := ⟨hp⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp
      by_cases hd : p∣n
      · obtain ⟨a,b,he⟩ := hr
        obtain ⟨hda,hdb⟩ := divisible_coords p n hp hbad a b he hd
        obtain ⟨u,hu⟩ := hda
        obtain ⟨v,hv⟩ := hdb
        let m := (u^2+2*v^2).toNat
        have hmc : (m:ℤ)=u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
        have eqn : (n:ℤ)=(p:ℤ)^2*(m:ℤ) := by
          rw [←he,hu,hv,hmc]
          ring
        have en : n=p^2*m := by exact_mod_cast eqn
        have hm : 0 < m := by
          by_contra! h
          have hz : m=0 := Nat.le_zero.mp h
          rw [hz,mul_zero] at en
          omega
        have hp2 : 2 ≤ p := hp.two_le
        have hpsq : 2 ≤ p^2 := by nlinarith
        have hmul := Nat.mul_le_mul_right m hpsq
        have hlt : m < n := by omega
        have hev := ih m hlt ⟨u,v,hmc.symm⟩
        rw [en,padicValNat.mul (by positivity) hm.ne',padicValNat.prime_pow]
        exact (by decide : Even 2).add hev
      · rw [padicValNat.eq_zero_of_not_dvd hd]; simp

  have norm_iff (n : ℕ) : Rep n ↔
      ∀ p∈n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n) := by
    constructor
    · intro h p hp hb
      exact even_val_of_rep p (Nat.prime_of_mem_primeFactors hp) hb n h
    · exact rep_of_even_bad n
  rw [←norm_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,by exact_mod_cast h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a.natAbs,b.natAbs,?_⟩
    have ha : (a.natAbs:ℤ)^2=a^2 := (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)
    have hb : (b.natAbs:ℤ)^2=b^2 := (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)
    have hh : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=(n:ℤ) := by rw [ha,hb,h]
    exact_mod_cast hh



private theorem mixed_iff (n : ℕ) :
    (∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n) ↔
      ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
        ∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
          p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))) := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    refine ⟨c,d,by omega,(nat_rep_iff _).mp ?_⟩
    exact ⟨a,b,by omega⟩
  · rintro ⟨c,d,hq,h⟩
    obtain ⟨a,b,h⟩ := (nat_rep_iff _).mpr h
    exact ⟨a,b,c,d,by omega⟩

-- A compact bitset convolution certificate, using kernel decide.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finitePrefix (n : ℕ) (hn : n≤1000000) :
    ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n := by
  let shifts (L : List ℕ) (w : ℕ) : ℕ :=
    L.foldr (fun i s => (w <<< i) ||| s) 0

  have shifts_test (L : List ℕ) (w n : ℕ) :
      (shifts L w).testBit n = true ↔ ∃ i∈L, i≤ n ∧ w.testBit (n-i)=true := by
    induction L with
    | nil => simp [shifts]
    | cons i L ih =>
      simp only [shifts, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at *
      aesop

  have verify_bits (A B C : List ℕ)
      (hA : ∀ a∈A, ∃ x : ℕ, x^2=a)
      (hB : ∀ b∈B, ∃ y : ℕ, 2*y^2=b)
      (hC : ∀ q∈C, ∃ c d : ℕ, c^4+4*d^4+c^2*d^2=q)
      (n : ℕ) (h : (shifts C (shifts A (shifts B 1))).testBit n=true) :
      ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n := by
    obtain ⟨q,hq,hqn,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨a,ha,han,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨b,hb,hbn,h⟩ := (shifts_test _ _ _).mp h
    have e : n-q-a-b=0 := by simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
    obtain ⟨x,hx⟩ := hA a ha
    obtain ⟨y,hy⟩ := hB b hb
    obtain ⟨c,d,hcd⟩ := hC q hq
    exact ⟨x,y,c,d,by omega⟩
  let A := (List.range 1001).map (fun a => a^2)
  let B := (List.range 708).map (fun b => 2*b^2)
  let C := ((List.range 33).flatMap (fun c => (List.range 33).map (fun d =>
        c^4+4*d^4+c^2*d^2))).filter (fun q => q≤1000000)
  let V := shifts C (shifts A (shifts B 1))
  have e : V % (1 <<< 1000001) = (1 <<< 1000001)-1 := by decide
  have ht := congrArg (fun x : ℕ => x.testBit n) e
  simp only [Nat.shiftLeft_eq,one_mul] at ht
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at ht
  simp [show n<1000001 by omega] at ht
  apply verify_bits A B C _ _ _ n ht
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,rfl⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨y,rfl⟩
  · intro q hq
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
    obtain ⟨d,_,hd⟩ := List.mem_map.mp hc
    exact ⟨c,d,hd⟩



-- The 4-scaling identity is from R1 by @PieLord757.
private theorem scale_four (n : ℕ)
    (h : ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n) :
    ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=4*n := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨2*a,2*b,2*d,c,by rw [←h]; ring⟩

private theorem scale_fourth (n t : ℕ)
    (h : ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n) :
    ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=t^4*n := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨t^2*a,t^2*b,t*c,t*d,by rw [←h]; ring⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352627.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n≤1000000
    · exact finitePrefix n hs
    have hn : 1000000 < n := by omega
    by_cases h0 : n%4=0
    · have hlt : n/4 < n := Nat.div_lt_self (by omega) (by decide)
      have he : n=4*(n/4) := by omega
      conv_rhs => rw [he]
      exact scale_four _ (ih _ hlt)
    by_cases hpow : ∃ t : ℕ, 1 < t ∧ t^4∣n
    · obtain ⟨t,ht,q,hq⟩ := hpow
      have hp : 1 < t^4 := one_lt_pow₀ ht (by decide)
      have hqpos : 0 < q := by
        by_contra! h
        have hz : q=0 := by omega
        rw [hz,mul_zero] at hq
        omega
      have hlt : q < n := by
        have hge : 2≤t^4 := by omega
        have hm := Nat.mul_le_mul_right q hge
        omega
      conv_rhs => rw [hq]
      exact scale_fourth q t (ih q hlt)
    have hfree : ∀ t : ℕ, 1 < t → ¬t^4∣n := fun t ht hd => hpow ⟨t,ht,hd⟩
    by_cases hsmall : ∃ c d : ℕ, c≤8 ∧ d≤8 ∧
        ∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
          p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))
    · obtain ⟨c,d,hc,hd,h⟩ := hsmall
      have hc4 := Nat.pow_le_pow_left hc 4
      have hd4 := Nat.pow_le_pow_left hd 4
      have hcd := Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left hd 2)
      have hq : c^4+4*d^4+c^2*d^2≤ n := by omega
      exact (mixed_iff n).mpr ⟨c,d,hq,h⟩
    have hbad : ∀ c d : ℕ, c≤8 → d≤8 →
        ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
          (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))) := by
      intro c d hc hd
      by_contra! h
      exact hsmall ⟨c,d,hc,hd,h⟩
    rcases (show n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h
    · exact (mixed_iff n).mpr (h1 n hn h hfree hbad)
    · exact (mixed_iff n).mpr (h2 n hn h hfree hbad)
    · exact (mixed_iff n).mpr (h3 n hn h hfree hbad)

end OMA.R_oeis_a352627_R2
