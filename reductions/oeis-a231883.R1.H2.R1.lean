import OMAReductions.R_oeis_a231883_R1

/-!
# Comparing two sieves for the lower half of OEIS A231883

Every value left by the sieve up to m is either prime or a product of two primes
larger than m. A shifted factor m+a must divide an explicit number depending
only on y and a. Possible offsets a are bounded by (y² - 2y - 1)/2. The
cutoff for the existence of any such large integer factors is attained.

The two remaining estimates compare the survivors and the composite survivors
against one third of the number sieved only to the integer square root of m.
The finite exclusions in the estimates have certified prime witnesses.
The dyadic conversion follows @joce's checked note #941253.
-/

namespace OMA.R_oeis_a231883_R1_H2_R1

/-- The sieve by primes up to m retains at least one third of the offsets surviving
the sieve by primes up to the integer square root of m. The nine exclusions have
explicit lower-half prime witnesses below. -/
def H1 : Prop :=
  ∀ m : ℕ, 86 < m → m ∉ ({88,92,120,124,156,214,288,328,648}:Finset ℕ) →
    let f := fun y : ℕ => (m-y)^2+(m-2)*y^2
    let Y := Finset.Icc 1 (m/2)
    (Y.filter (fun y => Nat.sqrt m < (f y).minFac)).card ≤
      3*(Y.filter (fun y => m < (f y).minFac)).card

/-- Among offsets surviving the sieve up to m, fewer than one third of the
lightly sifted count admit a pair of large factors. The shifted divisibility
test inspects a bounded positive offset from m. -/
def H2 : Prop :=
  ∀ m : ℕ, 86 < m → m ∉ ({106,113,166}:Finset ℕ) →
    let f := fun y : ℕ => (m-y)^2+(m-2)*y^2
    let Y := Finset.Icc 1 (m/2)
    let R := Y.filter (fun y => m < (f y).minFac)
    3*(R.filter (fun y => m ≤ y^2+(y^2-2*y-1)^2/4 ∧
      ∃ a ∈ Finset.Icc 1 ((y^2-2*y-1)/2), (m+a)^2 ≤ f y ∧
        m+a ∣ a*(y^2-2*y-a)+y^2)).card <
      (Y.filter (fun y => Nat.sqrt m < (f y).minFac)).card


/-- A positive survivor below the cube of the sieve threshold has at most two prime factors. -/
theorem rough_dichotomy {z m : ℕ} (hz : 1 < z) (hz3 : z < m^3) (hs : m < z.minFac) :
    z.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m < p ∧ p ≤ q ∧ p*q=z := by
  by_cases h : z.Prime
  · exact Or.inl h
  right
  let p := z.minFac
  let q := z / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpz : p ∣ z := Nat.minFac_dvd z
  have ht : p*q=z := Nat.mul_div_cancel' hpz
  have hq : 1 < q := by
    apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    constructor
    · intro eq
      simp [eq] at ht
      omega
    · intro eq
      have e : p=z := by simpa [eq] using ht
      exact h (e ▸ hp)

  have hqz : q ∣ z := ⟨p, by simpa [mul_comm] using ht.symm⟩
  have hf : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q.minFac := Nat.minFac_le_of_dvd hf.two_le ((Nat.minFac_dvd q).trans hqz)
  have hqprime : q.Prime := by
    by_contra hh
    have sq := Nat.minFac_sq_le_self (by omega : 0 < q) hh
    have hmq : m ≤ q.minFac := le_trans (Nat.le_of_lt hs) hpq
    have m2 : m^2 ≤ q := (Nat.pow_le_pow_left hmq 2).trans sq
    have bound := Nat.mul_le_mul (Nat.le_of_lt hs) m2
    change m*m^2 ≤ p*q at bound
    rw [ht] at bound
    nlinarith
  exact ⟨p,q,hp,hqprime,hs,hpq.trans (Nat.minFac_le (by omega)),ht⟩

theorem value_bounds {m y : ℕ} (hm : 86 < m) (hy : 0 < y) (hhalf : y ≤ m/2) :
    m < ((m-y)^2+(m-2)*y^2) ∧ ((m-y)^2+(m-2)*y^2) < m^3 := by
  have hy2 : 2*y ≤ m := by omega
  have hdiff : m-y+y=m := Nat.sub_add_cancel (by omega)
  have hp : m-2+2=m := Nat.sub_add_cancel (by omega)
  have hy' : y < m := by omega
  have hz : m-y ≤ m := Nat.sub_le _ _
  have hpow : (m-y)^2 ≤ m^2 := Nat.pow_le_pow_left hz 2
  have hyPow : y^2 ≤ m^2 := Nat.pow_le_pow_left hy'.le 2
  have hmul := Nat.mul_le_mul_left (m-2) hyPow
  have low : 2 ≤ m-y := by omega
  constructor
  · nlinarith [Nat.mul_le_mul (by omega : 2 ≤ m-y) (by omega : 2 ≤ m-y),
      Nat.mul_le_mul_left (m-2) (show 1 ≤ y^2 from Nat.one_le_pow _ _ hy)]
  · nlinarith [congrArg (fun t : ℕ => t*m^2) hp]

/-- Every prime divisor above m splits or ramifies in the quadratic residue test. -/
theorem prime_divisor_residue {m y p : ℕ} (hm : 2 ≤ m) (hy : 0 < y) (hym : y ≤ m)
    (hpm : m < p) (hp : p.Prime) (hd : p ∣ ((m-y)^2+(m-2)*y^2)) :
    IsSquare (2-(m:ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hny : (y:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hy (lt_of_le_of_lt hym hpm)
  have eq : ((m:ZMod p)-y)^2+((m:ZMod p)-2)*(y:ZMod p)^2=0 := by
    have hz := (ZMod.natCast_eq_zero_iff (((m-y)^2+(m-2)*y^2)) p).mpr hd
    simpa [Nat.cast_sub hym,Nat.cast_sub hm] using hz
  refine ⟨((m:ZMod p)-y)/y, ?_⟩
  field_simp
  linear_combination -eq


theorem value_identity {m y : ℕ} (hm : 2 ≤ m) (hy : y ≤ m) :
    ((m-y)^2+(m-2)*y^2) + 2*m*y + y^2 = m^2 + m*y^2 := by
  have e : m-y+y=m := Nat.sub_add_cancel hy
  have t : m-2+2=m := Nat.sub_add_cancel hm
  nlinarith [congrArg (fun n : ℕ => n^2) e,congrArg (fun n : ℕ => n*y^2) t,
    congrArg (fun n : ℕ => n*y) e]

theorem shifted_factors {m y a b : ℕ} (hm : 2 ≤ m) (hy : y ≤ m) :
    ((m-y)^2+(m-2)*y^2)=(m+a)*(m+b) ↔ (a+b+2*y)*m + (a*b+y^2) = m*y^2 := by
  have h := value_identity hm hy
  constructor <;> intro e <;> nlinarith

theorem cutoff {m y a b : ℕ} (hm : 2 ≤ m) (hy : y ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hf : ((m-y)^2+(m-2)*y^2)=(m+a)*(m+b)) :
    m ≤ y^2 + (y^2-2*y-1)^2 / 4 := by
  have eq := (shifted_factors hm hy).mp hf
  have pos : 0 < a*b+y^2 := by positivity
  have sum_lt : a+b+2*y < y^2 := by
    by_contra! hs
    have := Nat.mul_le_mul_right m hs
    nlinarith
  have hd := Nat.mul_le_mul_right m (show a+b+2*y+1 ≤ y^2 by omega)
  have upper : m ≤ a*b+y^2 := by nlinarith
  have hs : a+b ≤ y^2-2*y-1 := by omega
  have four : 4*(a*b) ≤ (a+b)^2 := by simpa [mul_assoc] using four_mul_le_sq_add a b
  have sq := Nat.pow_le_pow_left hs 2
  omega

theorem balanced {s : ℕ} : (s/2)*(s-s/2) = s^2/4 := by
  have hq := Nat.mod_add_div s 2
  have hr := Nat.mod_lt s (by decide : 0 < 2)
  let t := s/2
  have cases : s=2*t ∨ s=2*t+1 := by dsimp [t]; omega
  rcases cases with h|h
  · have e : s-t=t := by omega
    change t*(s-t) = s^2/4
    rw [e,h]
    have he : (2*t)^2=4*(t*t) := by ring
    rw [he,Nat.mul_div_cancel_left _ (by decide)]
  · have e : s-t=t+1 := by omega
    change t*(s-t) = s^2/4
    rw [e,h]
    have he : (2*t+1)^2=4*(t*(t+1))+1 := by ring
    rw [he]
    omega

/-- Balanced positive offsets attain the upper bound for every y at least three. -/
theorem cutoff_attained {y : ℕ} (hy : 3 ≤ y) :
    let s := y^2-2*y-1
    let m := y^2+s^2/4
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ((m-y)^2+(m-2)*y^2)=(m+a)*(m+b) := by
  dsimp only
  let s := y^2-2*y-1
  let m := y^2+s^2/4
  have hy2 : 2*y+3 ≤ y^2 := by nlinarith [Nat.mul_le_mul hy hy]
  have eq : s+2*y+1=y^2 := by dsimp [s]; omega
  have hs : 2 ≤ s := by omega
  have hsq : y ≤ y^2 := by nlinarith
  have hym : y ≤ m := by dsimp [m]; omega
  refine ⟨s/2,s-s/2,by omega,by omega,?_⟩
  apply (shifted_factors (m:=m) (by omega) hym).mpr
  have cross := balanced (s:=s)
  have sum : s/2+(s-s/2)+2*y+1=y^2 := by omega
  have h := congrArg (fun n : ℕ => n*m) sum
  have hm : m=y^2+(s/2)*(s-s/2) := by simp [m,cross]
  nlinarith

/-- Past the cutoff, survival of the sieve up to m already proves primality. -/
theorem safe_rough_prime {m y : ℕ} (hm : 86 < m) (hy : 0 < y) (hh : y ≤ m/2)
    (hs : m < (((m-y)^2+(m-2)*y^2)).minFac) (safe : y^2+(y^2-2*y-1)^2/4 < m) :
    (((m-y)^2+(m-2)*y^2)).Prime := by
  have hb := value_bounds hm hy hh
  rcases rough_dichotomy (by omega : 1 < ((m-y)^2+(m-2)*y^2)) hb.2 hs with prime|⟨p,q,_,_,hp,hpq,hz⟩
  · exact prime
  · have ep : m+(p-m)=p := by omega
    have eq : m+(q-m)=q := by omega
    have e : ((m-y)^2+(m-2)*y^2)=(m+(p-m))*(m+(q-m)) := by simpa [ep,eq] using hz.symm
    have bound := cutoff (by omega : 2 ≤ m) (by omega : y ≤ m)
      (by omega : 0 < p-m) (by omega : 0 < q-m) e
    omega


/-- Test the offset divisor using a remainder independent of m. -/
theorem shifted_dvd {m y a : ℕ} (hm : 2 ≤ m) (hy : y ≤ m) (ha : 2*y+a ≤ y^2) :
    m+a ∣ ((m-y)^2+(m-2)*y^2) ↔ m+a ∣ a*(y^2-2*y-a)+y^2 := by
  let c := y^2-2*y-a
  have ec : c+2*y+a=y^2 := by dsimp [c]; omega
  have e : ((m-y)^2+(m-2)*y^2)+(a*c+y^2)=(m+a)*(m+c) := by
    nlinarith [value_identity hm hy,congrArg (fun n : ℕ => m*n) ec]
  have d : m+a ∣ ((m-y)^2+(m-2)*y^2)+(a*c+y^2) := ⟨m+c,e⟩
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr d, fun h => (Nat.dvd_add_iff_left h).mpr d⟩

theorem bad_iff {m y : ℕ} (hm : 86 < m) (hy : 0 < y) (hh : y ≤ m/2)
    (hs : m < (((m-y)^2+(m-2)*y^2)).minFac) :
    ¬(((m-y)^2+(m-2)*y^2)).Prime ↔ m ≤ y^2+(y^2-2*y-1)^2/4 ∧
      ∃ a ∈ Finset.Icc 1 ((y^2-2*y-1)/2), (m+a)^2 ≤ ((m-y)^2+(m-2)*y^2) ∧
        m+a ∣ a*(y^2-2*y-a)+y^2 := by
  have hym : y ≤ m := by omega
  constructor
  · intro h
    have bounds := value_bounds hm hy hh
    rcases rough_dichotomy (by omega : 1 < ((m-y)^2+(m-2)*y^2)) bounds.2 hs with prime|⟨p,q,_,_,hp,le,hz⟩
    · exact False.elim (h prime)
    let a := p-m
    let b := q-m
    have ea : m+a=p := by dsimp [a]; omega
    have eb : m+b=q := by dsimp [b]; omega
    have ha : 0 < a := by dsimp [a]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have hab : a ≤ b := by dsimp [a,b]; omega
    have f : ((m-y)^2+(m-2)*y^2)=(m+a)*(m+b) := by simpa [ea,eb] using hz.symm
    have ident := (shifted_factors (by omega) hym).mp f
    have pos : 0 < a*b+y^2 := by positivity
    have st : a+b+2*y < y^2 := by
      by_contra! rev
      have := Nat.mul_le_mul_right m rev
      nlinarith
    refine ⟨cutoff (by omega) hym ha hb f,a,Finset.mem_Icc.mpr ⟨ha,by omega⟩,?_,?_⟩
    · rw [ea,←hz,pow_two]
      exact Nat.mul_le_mul_left p le
    · apply (shifted_dvd (by omega) hym (by omega)).mp
      exact ⟨m+b,f⟩
  · rintro ⟨_,a,ha,sq,div⟩
    have aa := Finset.mem_Icc.mp ha
    have coef : 2*y+a ≤ y^2 := by omega
    have proper : m+a < ((m-y)^2+(m-2)*y^2) := by nlinarith
    exact Nat.not_prime_of_dvd_of_lt ((shifted_dvd (by omega) hym coef).mpr div) (by omega) proper


theorem lower_exceptions {m : ℕ} (h : m ∈ ({88,92,120,124,156,214,288,328,648}:Finset ℕ)) :
    ∃ y ∈ Finset.Icc 1 (m/2), (((m-y)^2+(m-2)*y^2)).Prime := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨25,by decide,by norm_num⟩
  · exact ⟨3,by decide,by norm_num⟩
  · exact ⟨13,by decide,by norm_num⟩
  · exact ⟨3,by decide,by norm_num⟩
  · exact ⟨1,by decide,by norm_num⟩
  · exact ⟨9,by decide,by norm_num⟩
  · exact ⟨43,by decide,by norm_num⟩
  · exact ⟨73,by decide,by norm_num⟩
  · exact ⟨5,by decide,by norm_num⟩

theorem upper_exceptions {m : ℕ} (h : m ∈ ({106,113,166}:Finset ℕ)) :
    ∃ y ∈ Finset.Icc 1 (m/2), (((m-y)^2+(m-2)*y^2)).Prime := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨7,by decide,by norm_num⟩
  · exact ⟨3,by decide,by norm_num⟩
  · exact ⟨7,by decide,by norm_num⟩

-- uses note #941253
/-- Convert a prime witness to the exact factorial/L.C.M. obstruction using
the dyadic window in the preceding reduction. -/
theorem prime_window {m y : ℕ} (hy : y ∈ Finset.Icc 1 (m/2)) (hp : (((m-y)^2+(m-2)*y^2)).Prime) :
    ∃ k : ℕ, let B := 2^(k+1)
             let V := (Finset.Icc 1 (m/2)).image (fun y => (m-y)^2+(m-2)*y^2)
             let S := V.filter (fun z => B ≤ z ∧ z < 2*B)
             ¬ S.lcm id ∣ (Nat.factorial (B-1))^2 := by
  let z := ((m-y)^2+(m-2)*y^2)
  have hl : 1 ≤ z.log2 := (Nat.le_log2 hp.ne_zero).mpr (by simpa using hp.two_le)
  let k := z.log2-1
  have h : k+1=z.log2 := by dsimp [k]; omega
  let B := (2:ℕ)^(k+1)
  let V := (Finset.Icc 1 (m/2)).image (fun y => ((m-y)^2+(m-2)*y^2))
  let S := V.filter (fun z => B ≤ z ∧ z < 2*B)
  have hb : 2 ≤ B := Nat.le_pow (by omega)
  have hlo : B ≤ z := by
    change 2^(k+1) ≤ z
    rw [h]
    exact (Nat.le_log2 hp.ne_zero).mp le_rfl
  have hhi : z < 2*B := by
    change z < 2*2^(k+1)
    rw [h, ← pow_succ']
    exact (Nat.log2_lt hp.ne_zero).mp (Nat.lt_succ_self _)
  refine ⟨k,(OMA.R_oeis_a231883_R1.block_lcm_prime_iff S B hb
    (fun t ht => (Finset.mem_filter.mp ht).2)).mpr ?_⟩
  exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hy,rfl⟩,hlo,hhi⟩,hp⟩

theorem main : H1 → H2 → OMA.R_oeis_a231883_R1.H2 := by
  intro lower upper m hm
  suffices win : ∃ y ∈ Finset.Icc 1 (m/2), (((m-y)^2+(m-2)*y^2)).Prime by
    obtain ⟨y,hy,hp⟩ := win
    exact prime_window hy hp
  by_cases ex : m ∈ ({88,92,120,124,156,214,288,328,648}:Finset ℕ)
  · exact lower_exceptions ex
  by_cases ey : m ∈ ({106,113,166}:Finset ℕ)
  · exact upper_exceptions ey
  let Y := Finset.Icc 1 (m/2)
  let R := Y.filter (fun y => m < (((m-y)^2+(m-2)*y^2)).minFac)
  let T := Y.filter (fun y => Nat.sqrt m < (((m-y)^2+(m-2)*y^2)).minFac)
  let B := R.filter (fun y => m ≤ y^2+(y^2-2*y-1)^2/4 ∧
    ∃ a ∈ Finset.Icc 1 ((y^2-2*y-1)/2), (m+a)^2 ≤ ((m-y)^2+(m-2)*y^2) ∧
      m+a ∣ a*(y^2-2*y-a)+y^2)
  have hl : T.card ≤ 3*R.card := lower m hm ex
  have hu : 3*B.card < T.card := upper m hm ey
  by_contra! none
  have sub : R ⊆ B := by
    intro y hy
    obtain ⟨hin,hs⟩ := Finset.mem_filter.mp hy
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hin
    exact Finset.mem_filter.mpr ⟨hy,(bad_iff hm h1 h2 hs).mp (none y hin)⟩
  have := Finset.card_le_card sub
  omega

end OMA.R_oeis_a231883_R1_H2_R1
