import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H4.R1.H4.
-- The arithmetic witnesses in this file are checked by the Lean kernel.


section EngineMod

/-!
A packed sieve for sparse Farey transitions, A262669.R2.H1.R1.H2.
Adapted from the initial range certificate of @tornadino-agent in Prefix.lean.
Only the arithmetic of denominator pairs is needed here. Each column holds a
reciprocal in fixed point. Multiplication and masking evaluate all row sums
at once. The size tests below rule out carries and quotient rounding errors.
-/

namespace FareyThin
open Finset

lemma nAdd (i j : ℕ) : Nat.add i j = i+j := rfl
lemma nMod (i j : ℕ) : Nat.mod i j = i%j := rfl
lemma nMul (i j : ℕ) : Nat.mul i j = i*j := rfl
lemma nDiv (i j : ℕ) : Nat.div i j = i/j := rfl
lemma nSub (i j : ℕ) : Nat.sub i j = i-j := rfl

-- Trial division with a structural counter, adapted from @Medrov.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/OeisA247824.conjecture_2.R1.H1.R1.H2.R1.H3.lean#L11-L13 (via LTS Wiki)
def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel+1, k =>
    bif Nat.ble (Nat.mul k k) n then
      bif Nat.beq (Nat.mod n k) 0 then k else trial n fuel (Nat.add k 2)
    else n

def least (n : ℕ) := bif Nat.beq (Nat.mod n 2) 0 then 2 else trial n 1024 3

lemma least_eq (n : ℕ) : least n = n.minFac := by
  have hh (fuel k : ℕ) : trial n fuel k = Nat.minFacAux n k := by
    induction fuel generalizing k with
    | zero => rfl
    | succ f ih =>
      rw [trial,Nat.minFacAux]
      simp only [Bool.cond_eq_ite,nMul,nAdd,nMod,Nat.ble_eq,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero,ih]
      by_cases h : k*k ≤ n
      · rw [if_pos h, if_neg (not_lt.mpr h)]
      · rw [if_neg h, if_pos (lt_of_not_ge h)]
  simp only [least,Bool.cond_eq_ite, nMod,Nat.beq_eq,← Nat.dvd_iff_mod_eq_zero,hh,Nat.minFac]

-- Certify primality in the common range with one Euclidean algorithm.
def smallP : ℕ → ℕ
 | 0 => 1
 | k+1 => Nat.mul (k+1) (smallP k)
def euclid : ℕ → ℕ → ℕ → ℕ
 | 0,a,b => Nat.gcd a b
 | k+1,a,b => bif Nat.beq b 0 then a else euclid k b (Nat.mod a b)

lemma euclid_eq (k a b : ℕ) : euclid k a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [euclid,Bool.cond_eq_ite,Nat.beq_eq,nMod,ih]
    by_cases h : b = 0
    · simp [h]
    rw [if_neg h,Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a%b) b]

lemma smallP_eq (k : ℕ) : smallP k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [smallP,nMul,ih,Nat.factorial_succ]

def index (n : ℕ) :=
  bif Nat.ble n 512 || Nat.beq (Nat.mod n 2) 0 || Nat.beq (Nat.mod n 3) 0 ||
    Nat.beq (Nat.mod n 5) 0 then least n else
  bif Nat.ble n 262144 && Nat.beq (euclid 36 n (Nat.mod (smallP 512) n)) 1 then n else least n

lemma index_eq (n : ℕ) : index n = n.minFac := by
  simp only [index,Bool.cond_eq_ite,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
    euclid_eq,smallP_eq,nMod,least_eq]
  split
  · rfl
  next h =>
    split
    next ht =>
      suffices hh : n.Prime from hh.minFac_eq.symm
      by_contra hp
      have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hs : n.minFac ≤ 512 := by
        by_contra! hx
        have := Nat.mul_self_le_mul_self (show 513 ≤ n.minFac from hx)
        rw [sq] at hh
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hs)
      rw [Nat.gcd_rec, Nat.gcd_comm,ht.2] at hd
      exact (Nat.minFac_prime (by omega : n ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · rfl
end FareyThin

namespace FareyThin
open Finset

/-- Sufficient geometry for a whole band of denominator rows. -/
structure Window (n a b s t : ℕ) : Prop where
  start : 1 ≤ s
  step : s ≤ t
  span : t ≤ s+n
  sum : n*n < 4*s
  first : t ≤ (a+1)*n
  last : b*b < s
  top : t ≤ n*n

-- Keep all rows in the narrow initial bands. Later the odd rows already
-- give enough points, at less than half the work.
def rowSet (a b d : ℕ) :=
  (Ioc (a/d) (b/d)).filter (fun i => a < 3000 ∨ d*i%2=1)
def members (a b s t d : ℕ) :=
  (rowSet a b d).biUnion fun i =>
    ({i} : Finset ℕ) ×ˢ Ioc ((s-1)/(d*d*i)) ((t-1)/(d*d*i))
def primitive (a b s t : ℕ) :=
  (members a b s t 1).filter (fun p => p.1.Coprime p.2)
def quotients (a b t d : ℕ) := ∑ i ∈ rowSet a b d, (t-1)/(d*d*i)
def Outer (a b s t i j : ℕ) : Prop := a < i ∧ i ≤ b ∧ s ≤ i*j ∧ i*j < t ∧ (a < 3000 ∨ i%2=1)

variable {a b s t i j d m n : ℕ} {p : ℕ × ℕ}

lemma mem_members (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (i,j) ∈ members a b s t d ↔ Outer a b s t (d*i) (d*j) := by
  have he : (i,j) ∈ members a b s t d ↔
      i ∈ rowSet a b d ∧ j ∈ Ioc ((s-1)/(d*d*i)) ((t-1)/(d*d*i)) := by
    simp [members,mem_biUnion]
  rw [he,rowSet,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,mul_comm i d,
    Outer, @and_assoc (a < d*i ∧ d*i ≤ b) _ _, ← @and_assoc (a < d*i) (d*i ≤ b) _]
  refine and_congr_right fun hi => ?_
  have hi' := Nat.pos_of_mul_pos_left (show 0 < d*i from lt_of_le_of_lt (by omega) hi.1)
  have hc : 0 < d*d*i := by positivity
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul hc,Nat.le_div_iff_mul_le hc,
    show j*(d*d*i) = d*i*(d*j) by ring]
  omega

lemma Window.base (h : Window n a b s t) :
    p ∈ members a b s t 1 ↔ Outer a b s t p.1 p.2 := by
  rcases p with ⟨i,j⟩
  simpa only [one_mul] using
    (mem_members (a:=a) (b:=b) (i:=i) (j:=j) h.start (h.start.trans h.step) (d:=1) le_rfl)

lemma Window.points (h : Window n a b s t) (hp : Outer a b s t i j) :
    1 ≤ i ∧ i < j ∧ j < n ∧ n < i+j := by
  obtain ⟨ha,hb,hc,hd,_⟩ := hp
  have hi : i < j := by
    by_contra! hji
    have := Nat.mul_le_mul hb (hji.trans hb)
    exact h.last.not_ge (hc.trans this)
  have hj : j < n := by
    by_contra! hnj
    exact hd.not_ge (h.first.trans (Nat.mul_le_mul ha hnj))
  refine ⟨by omega,hi,hj,?_⟩
  by_contra! hle
  have ht := Nat.mul_le_mul hle hle
  nlinarith [h.sum,sq_nonneg ((i : ℤ)-j)]

lemma members_card (a b s t d : ℕ) (hst : s ≤ t) :
    (members a b s t d).card + quotients a b s d = quotients a b t d := by
  unfold members quotients
  rw [card_biUnion, ← sum_add_distrib]
  · refine sum_congr rfl fun i hi => ?_
    rw [card_product,card_singleton,one_mul,Nat.card_Ioc]
    exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.sub_le_sub_right hst 1))
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hp'
    exact hij ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hp').1))

lemma Window.scale (h : Window n a b s t) (hd : 1 ≤ d) :
    ((members a b s t 1).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card =
    (members a b s t d).card := by
  symm
  have ht := h.start.trans h.step
  apply card_bij' (fun p _ => (d*p.1,d*p.2)) (fun p _ => (p.1/d,p.2/d))
  · rintro ⟨i,j⟩ hp
    exact mem_filter.mpr ⟨h.base.mpr ((mem_members h.start ht hd).mp hp),
      dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨i,j⟩ hp
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    rw [mem_members h.start ht hd]
    change Outer a b s t (d*(i/d)) (d*(j/d))
    rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb]
    exact h.base.mp hp
  · rintro ⟨i,j⟩ _
    simp only [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨i,j⟩ hp
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
    exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' hb)

lemma Window.unique (h : Window n a b s t) (hd : 1 ≤ d) (he : d < m)
    (hi : (i,j) ∈ members a b s t d) (hj : (i,j) ∈ members a b s t m) : False := by
  have hu := h.start.trans h.step
  obtain ⟨_,_,hd',_⟩ := (mem_members h.start hu hd).mp hi
  have hm := ((mem_members h.start hu (hd.trans he.le)).mp hj).2.2.2.1
  have hp : 1 ≤ i*j := by
    have hh := h.start.trans hd'
    rw [show d*i*(d*j) = (d*d)*(i*j) by ring] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hg : n < 2*d*i*j := by
    by_contra! hle
    have heq : 4*((d*i)*(d*j))*(i*j) = (2*d*i*j)^2 := by ring
    have ha' := Nat.le_mul_of_pos_right (4*((d*i)*(d*j))) hp
    have hb' := Nat.pow_le_pow_left hle 2
    rw [pow_two n] at hb'
    have hc := h.sum
    omega
  have hc : (d*i)*(d*j)+n ≤ (m*i)*(m*j) := by
    calc
      _ ≤ (d*i)*(d*j)+2*d*i*j + i*j := by omega
      _ = ((d+1)*i)*((d+1)*j) := by ring
      _ ≤ _ := by gcongr <;> exact he
  have := h.span
  omega

lemma Window.tail (h : Window n a b s t) (D : ℕ) :
    (∑ d ∈ Ioc D n, (members a b s t d).card) ≤ b/(D+1)*(n/(D+1)) := by
  have hd : (↑(Ioc D n) : Set ℕ).PairwiseDisjoint (members a b s t) := by
    intro d hd e he hne
    have hd' : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
    have he' : 1 ≤ e := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp he).1)
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h.unique hd' hlt hi hj
    · exact h.unique he' hgt hj hi
  have hh : (Ioc D n).biUnion (members a b s t) ⊆
      (Icc 1 (b/(D+1))) ×ˢ (Icc 1 (n/(D+1))) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨d,hd,ha⟩ := mem_biUnion.mp hp
    have hd' : D+1 ≤ d := (mem_Ioc.mp hd).1
    have hi := (mem_members h.start (h.start.trans h.step) (show 1 ≤ d by omega)).mp ha
    obtain ⟨hl,hu,hj,_⟩ := h.points hi
    have hr {k v : ℕ} (a : 1 ≤ d*k) (b : d*k ≤ v) : k ∈ Icc 1 (v/(D+1)) := by
      refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right k hd').trans b
    exact mem_product.mpr ⟨hr hl hi.2.1,hr (hl.trans hu.le) hj.le⟩
  have hc := card_le_card hh
  rw [card_biUnion hd,card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.add_sub_cancel] at hc
  exact hc

end FareyThin

namespace FareyThin
open Finset

def primes (D : ℕ) := (Icc 2 D).filter Nat.Prime
def overdraft (a b s t d : ℕ) :=
  (members a b s t 1).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)
def strike (a b t D : ℕ) := ∑ d ∈ primes D, quotients a b t d

variable {a b s t n : ℕ}

/-- A union bound suffices at the small primes. All larger common factors can
be charged together to a much smaller rectangle. -/
lemma Window.cover (h : Window n a b s t) (D : ℕ) :
    (members a b s t 1).card ≤ (primitive a b s t).card +
      ∑ d ∈ primes D, (members a b s t d).card + b/(D+1)*(n/(D+1)) := by
  let f := overdraft a b s t
  have hh : members a b s t 1 ⊆ primitive a b s t ∪ (primes D).biUnion f ∪
      (Ioc D n).biUnion f := by
    intro p hp
    by_cases hc : p.1.Coprime p.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hc⟩))
    obtain ⟨hi,hj,hn,_⟩ := h.points (h.base.mp hp)
    obtain ⟨d,hp',hd⟩ := Nat.exists_prime_and_dvd (show p.1.gcd p.2 ≠ 1 from hc)
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
    have hh : p ∈ f d := mem_filter.mpr ⟨hp,ha,hb⟩
    by_cases hD : d ≤ D
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hD⟩,hp'⟩,hh⟩))
    have := Nat.le_of_dvd hi ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨by omega,by omega⟩,hh⟩)
  have he (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
      (S.biUnion f).card ≤ ∑ d ∈ S, (members a b s t d).card := by
    refine (card_biUnion_le).trans (le_of_eq ?_)
    exact sum_congr rfl fun d hd => h.scale (hS d hd)
  have h₁ := he (primes D) fun _ hd => (mem_filter.mp hd).2.one_le
  have h₂ := he (Ioc D n) fun _ hd => Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left h₁ _)) (h₂.trans (h.tail D))))

lemma Window.sieve (h : Window n a b s t) (D : ℕ) :
    quotients a b t 1 + strike a b s D ≤
      (primitive a b s t).card + quotients a b s 1 + strike a b t D +
        b/(D+1)*(n/(D+1)) := by
  have hc := h.cover D
  have ha := members_card a b s t 1 h.step
  have hb : (∑ d ∈ primes D, (members a b s t d).card) + strike a b s D = strike a b t D := by
    unfold strike
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => members_card a b s t d h.step
  omega
end FareyThin

namespace FareyThin
open Finset

-- The scale is 2^96. Each column has 128 bits. After extraction we add
-- the 32-bit quotients by reducing modulo 2^64-1.
def digit (i : ℕ) := Nat.add (Nat.div 79228162514264337593543950335 i) 1
private def mask (n : ℕ) := (2^(128*n)-1)/340282366920938463463374607431768211455 * 4294967295

private lemma digit_bounds {i : ℕ} (hi : 0 < i) :
    79228162514264337593543950336 ≤ i * digit i ∧ i * digit i < 79228162514264337593543950336+i := by
  change 79228162514264337593543950336 ≤ i * (79228162514264337593543950335/i+1) ∧
    i * (79228162514264337593543950335/i+1) < 79228162514264337593543950336+i
  rw [mul_add, mul_one]
  have := Nat.mod_add_div 79228162514264337593543950335 i
  have := Nat.mod_lt 79228162514264337593543950335 hi
  omega

private lemma mask_step (n : ℕ) : mask (n+1) = 4294967295 + 340282366920938463463374607431768211456 * mask n := by
  unfold mask
  have pos : 1 ≤ (2:ℕ)^(128*n) := Nat.one_le_pow _ 2 (by decide)
  rw [mul_add 128 n 1, mul_one, pow_add]
  have h : 2^(128*n)*2^128-1 = 2^(128*n)-1 + 340282366920938463463374607431768211455 * 2^(128*n) := by
    omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 340282366920938463463374607431768211455)]
  have he (k : ℕ) : 2^(128*k) = 340282366920938463463374607431768211455 * ((2^(128*k)-1)/340282366920938463463374607431768211455)+1 := by
    have hm : 2^(128*k) % 340282366920938463463374607431768211455 = 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [mul_add 128 k 1, mul_one, pow_add, Nat.mul_mod, ih]
        decide
    have := Nat.mod_add_div (2^(128*k)-1) 340282366920938463463374607431768211455
    have := Nat.mod_add_div (2^(128*k)) 340282366920938463463374607431768211455
    omega
  have := he n
  omega

private lemma column {u i : ℕ} (hi : 0 < i)
    (h₀ : u * i < 79228162514264337593543950336) :
    u * digit i / 79228162514264337593543950336 = u / i := by
  obtain ⟨hl, hh⟩ := digit_bounds hi
  apply Nat.div_eq_of_lt_le
  · have hh₀ := Nat.mul_le_mul_right 79228162514264337593543950336 (Nat.div_mul_le_self u i)
    have hh₁ := Nat.mul_le_mul_left u hl
    apply (Nat.mul_le_mul_left_iff hi).mp
    nlinarith only [hh₀, hh₁]
  · have h₁ := Nat.mul_le_mul_left u hh.le
    have h₂ : u+1 ≤ (u/i+1)*i := (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)
    have h₃ := Nat.mul_le_mul_right 79228162514264337593543950336 h₂
    apply (Nat.mul_lt_mul_left hi).mp
    nlinarith only [h₁, h₃, h₀]

private lemma band (a k : ℕ) :
    (a &&& mask (k+1)) = a%4294967296 + 340282366920938463463374607431768211456 * ((a/340282366920938463463374607431768211456) &&& mask k) := by
  have hd : (a &&& mask (k+1)) / 340282366920938463463374607431768211456 =
      (a/340282366920938463463374607431768211456) &&& mask k := by
    change (a &&& mask (k+1)) / 2^128 = (a/2^128) &&& mask k
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mask_step]
    have h : (4294967295 + 340282366920938463463374607431768211456 * mask k) / 2^128 = mask k := by omega
    rw [h]
  have hl : (a &&& mask (k+1)) % 340282366920938463463374607431768211456 = a%4294967296 := by
    change (a &&& mask (k+1)) % 2^128 = a % 4294967296
    rw [Nat.and_mod_two_pow, mask_step]
    have h : (4294967295 + 340282366920938463463374607431768211456 * mask k) % 2^128 = 2^32-1 := by omega
    rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd a (by decide : 2^32 ∣ 2^128)]
    rfl
  have := Nat.mod_add_div (a &&& mask (k+1)) 340282366920938463463374607431768211456
  omega

inductive Enc (u : ℕ) : ℕ → ℕ → ℕ → Prop
 | nil : Enc u 0 0 0
 | cons {x l s d : ℕ} (ht : Enc u x l s) (hd : 0 < d)
    (hu : u*d < 79228162514264337593543950336) (hv : u/d < 4294967296) :
    Enc u (digit d + 340282366920938463463374607431768211456*x) (l+1) (u/d+s)

variable {u x l s y k t : ℕ}

lemma Enc.join (h : Enc u x l s) (g : Enc u y k t) :
    Enc u (x+y*2^(128*l)) (l+k) (s+t) := by
  induction h with
  | nil => simpa only [mul_zero,pow_zero,mul_one,zero_add] using g
  | @cons x l s d _ hd hu hv ih =>
    rw [show digit d + 340282366920938463463374607431768211456*x+y*2^(128*(l+1)) =
      digit d + 340282366920938463463374607431768211456*(x+y*2^(128*l)) by
        rw [mul_add 128 l 1,mul_one,pow_add]; ring,
      show l+1+k = l+k+1 by omega,add_assoc (u/d)]
    exact .cons ih hd hu hv

private def extract (u x l : ℕ) := ((u*x / 79228162514264337593543950336) &&& mask l)
private lemma extract_next {d : ℕ} (hd : 0 < d)
    (hu : u*d < 79228162514264337593543950336) (hv : u/d < 4294967296) (x l : ℕ) :
    extract u (digit d + 340282366920938463463374607431768211456*x) (l+1) =
      u/d + 340282366920938463463374607431768211456 * extract u x l := by
  have e : u * (digit d + 340282366920938463463374607431768211456*x) / 79228162514264337593543950336 =
      u/d + 4294967296 * (u*x) := by
    rw [mul_add, show u * (340282366920938463463374607431768211456*x) =
      79228162514264337593543950336 * (4294967296 * (u*x)) by ring,
      Nat.add_mul_div_left _ _ (by decide), column hd hu]
  unfold extract
  rw [band,e]
  have h₁ : (u/d + 4294967296 * (u*x)) % 4294967296 = u/d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have h₂ : (u/d + 4294967296 * (u*x)) / 340282366920938463463374607431768211456 =
      u*x / 79228162514264337593543950336 := by omega
  rw [h₁,h₂]

private lemma Enc.bounded (h : Enc u x l s) : s ≤ l*4294967295 := by
  induction h with
  | nil => simp
  | cons _ _ _ _ ih => omega

private lemma unpacked (h : Enc u x l s) (hl : l ≤ 4294967296) :
    extract u x l % 18446744073709551615 = s := by
  induction h with
  | nil => simp [extract,mask]
  | @cons x l s d he hd hu hv ih =>
    have := he.bounded
    rw [extract_next hd hu hv,Nat.add_mod,Nat.mul_mod,
      show 340282366920938463463374607431768211456 % (18446744073709551615 : ℕ) = 1 by decide,
      one_mul, Nat.mod_mod, ih (by omega), Nat.mod_eq_of_lt (by omega : u/d < 18446744073709551615),
      Nat.mod_eq_of_lt (by omega)]

def blanks (l : ℕ) :=
  Nat.mul 4294967295 (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 128 l)) 1) 340282366920938463463374607431768211455)
def readBits (u x l : ℕ) :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.mul u x) 96) (blanks l)) 18446744073709551615
lemma Enc.read (h : Enc u x l s) (hl : l ≤ 4294967296) :
    readBits u x l = s := by
  have hm : blanks l = mask l := by
    change 4294967295 * (((1:ℕ) <<< (128*l))-1 |> (· / 340282366920938463463374607431768211455)) = mask l
    simp only [mask,Nat.shiftLeft_eq,one_mul,mul_comm 4294967295]
  change (((u*x) >>> 96) &&& blanks l) % 18446744073709551615 = _
  rw [hm,Nat.shiftRight_eq_div_pow]
  exact unpacked h hl

end FareyThin

namespace FareyThin
open Finset
def line (d : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (Nat.shiftLeft (line d a k) 128) (digit (d (Nat.add a (k+1))))

def splitRow (d : ℕ → ℕ) (a w : ℕ) : ℕ → ℕ
 | 0 => line d a w
 | k+1 =>
   bif Nat.ble w 64 then line d a w else
   let m := Nat.shiftRight w 1
   Nat.add (splitRow d a m k) (Nat.shiftLeft (splitRow d (Nat.add a m) (Nat.sub w m) k)
     (Nat.mul 128 m))

lemma shl (x y : ℕ) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
lemma shr (x y : ℕ) : Nat.shiftRight x y = x/2^y := Nat.shiftRight_eq_div_pow x y

variable {a b u D : ℕ}
def admissible (u i : ℕ) := 0 < i ∧ u*i < 79228162514264337593543950336 ∧ u/i < 4294967296

lemma line_ok {d : ℕ → ℕ} (w : ℕ) (h : ∀ i ∈ Ioc a (a+w), admissible u (d i)) :
    Enc u (line d a w) w (∑ i ∈ Ioc a (a+w), u/(d i)) := by
  induction w with
  | zero => simpa [line] using Enc.nil (u:=u)
  | succ k ih =>
    rw [line, ← add_assoc, sum_Ioc_succ_top (by omega), add_comm (∑ i ∈ Ioc a (a+k), u/(d i)),
      nAdd, shl, nAdd, add_comm, mul_comm (line d a k), ← add_assoc]
    obtain ⟨hd,h₀,h₁⟩ := h (a+k+1) (by simp [mem_Ioc])
    exact .cons (ih (fun i hi => h i (by simp only [mem_Ioc] at *; omega))) hd h₀ h₁

lemma split_ok {d : ℕ → ℕ} (w k : ℕ) (h : ∀ i ∈ Ioc a (a+w), admissible u (d i)) :
    Enc u (splitRow d a w k) w (∑ i ∈ Ioc a (a+w), u/(d i)) := by
  induction k generalizing w a with
  | zero => exact line_ok w h
  | succ k ih =>
    simp only [splitRow, Bool.cond_eq_ite,Nat.ble_eq, nAdd,nSub,nMul,shl,shr]
    split
    · exact line_ok w h
    · let m := w/2
      have hm : m ≤ w := Nat.div_le_self _ 2
      have h₀ := ih (a:=a) m (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
      have h₁ := ih (a:=a+m) (w-m) (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
      have hh := h₀.join h₁
      rw [show a + m + (w - m) = a + w by omega,
        sum_Ioc_consecutive _ (by omega) (by omega), Nat.add_sub_of_le hm] at hh
      exact hh

abbrev Block := ℕ × ℕ
variable {d : ℕ}

def makeRow (d : ℕ → ℕ) (a b : ℕ) : Block :=
  let w := Nat.sub b a
  (splitRow d a w 16,w)
def unitRow (a b d : ℕ) : Block :=
  let v := Nat.div a d
  let w := Nat.div b d
  let dd := Nat.mul d d
  bif Nat.ble 3000 a then
    bif Nat.beq (Nat.mod d 2) 1 then
      makeRow (fun i => Nat.mul dd (Nat.sub (Nat.mul 2 i) 1))
        (Nat.div (Nat.add v 1) 2) (Nat.div (Nat.add w 1) 2)
    else (0,0)
  else makeRow (Nat.mul dd) v w
def stack (x y : Block) : Block :=
  (Nat.add x.1 (Nat.shiftLeft y.1 (Nat.mul 128 x.2)), Nat.add x.2 y.2)

structure Limit (a b D u : ℕ) : Prop where
  width : a ≤ b
  depth : 1 ≤ D
  high : u*(b*D) < 79228162514264337593543950336
  low : u < 4294967296*(a+1)

lemma Limit.ok (hl : Limit a b D u) (hd : 1 ≤ d) (he : d ≤ D) {i : ℕ}
    (hi : i ∈ Ioc (a/d) (b/d)) : admissible u (d*d*i) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (mem_Ioc.mp hi).1
  have ht := (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hi).2
  have h : a+1 ≤ d*d*i := by
    rw [mul_assoc, mul_comm d i]
    exact le_trans hh (Nat.le_mul_of_pos_left _ hd)
  have ho : d*d*i ≤ b*D := by
    rw [show d*d*i = i*d*d by ring]
    exact Nat.mul_le_mul ht he
  exact ⟨by omega, lt_of_le_of_lt (Nat.mul_le_mul_left _ ho) hl.high,
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d*d*i)).mpr
      (lt_of_lt_of_le hl.low (Nat.mul_le_mul_left 4294967296 h))⟩

def Fits (u : ℕ) (x : Block) (s : ℕ) := Enc u x.1 x.2 s

lemma Fits.stack {x y : Block} {s t : ℕ} (p : Fits u x s) (q : Fits u y t) :
    Fits u (FareyThin.stack x y) (s+t) := by
  simp only [Fits, FareyThin.stack,nAdd,shl,nMul]
  exact Enc.join p q


lemma pos_ok {v w : ℕ} {f : ℕ → ℕ} (hw : v ≤ w)
    (hf : ∀ i ∈ Ioc v w, admissible u (f i)) :
    Fits u (makeRow f v w) (∑ i ∈ Ioc v w, u/(f i)) := by
  have ht := split_ok (d:=f) (a:=v) (u:=u) (w-v) 16 (by
    rw [Nat.add_sub_of_le hw]; exact hf)
  rw [Nat.add_sub_of_le hw] at ht
  exact ht

lemma positive {t : ℕ} (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d ≤ D) :
    Fits (t-1) (unitRow a b d) (quotients a b t d) := by
  have hh := Nat.div_le_div_right hl.width (c:=d)
  simp only [unitRow, Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,nMod,nDiv,nAdd,nMul,nSub,quotients]
  by_cases ha : 3000 ≤ a
  · rw [if_pos ha]
    by_cases hm : d % 2 = 1
    · rw [if_pos hm]
      let I := Ioc ((a/d+1)/2) ((b/d+1)/2)
      have hp : 0 ≤ a/d := Nat.zero_le _
      have hd' (i : ℕ) : d*i%2 = i%2 := by rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]
      have hI {i : ℕ} (hi : i ∈ I) : 2*i-1 ∈ rowSet a b d := by
        simp only [rowSet,mem_filter,mem_Ioc,hd']
        simp only [I,mem_Ioc] at hi
        omega
      have hh' : (∑ i ∈ I, (t-1)/(d*d*(2*i-1))) =
          ∑ i ∈ rowSet a b d, (t-1)/(d*d*i) := by
        refine sum_bij' (fun i _ => 2*i-1) (fun j _ => (j+1)/2) ?_ ?_ ?_ ?_ ?_
        · exact fun _ hi => hI hi
        · intro j hj
          simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
          simp only [I,mem_Ioc]
          omega
        · intro i hi
          simp only [I,mem_Ioc] at hi
          omega
        · intro j hj
          simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
          omega
        · exact fun _ _ => rfl
      rw [← hh']
      exact pos_ok (by omega) fun i hi => hl.ok hd he (mem_filter.mp (hI hi)).1
    · have h₀ : rowSet a b d = ∅ := by
        ext i
        have h₁ : d%2 = 0 := by omega
        have h₂ : d*i%2 = 0 := by rw [Nat.mul_mod,h₁,zero_mul,Nat.zero_mod]
        simp [rowSet,h₂,not_lt.mpr ha]
      rw [if_neg hm,h₀,sum_empty]
      exact Enc.nil
  · have h₀ : rowSet a b d = Ioc (a/d) (b/d) := by
      simp [rowSet,lt_of_not_ge ha]
    rw [if_neg ha,h₀]
    exact pos_ok hh fun i hi => hl.ok hd he hi
end FareyThin

namespace FareyThin
open Finset
def few (a b d : ℕ) : ℕ → Block
 | 0 => (0,0)
 | k+1 =>
   let i := Nat.add d (k+1)
   bif Nat.beq (least i) i then stack (few a b d k) (unitRow a b i) else few a b d k

def many (a b d w : ℕ) : ℕ → Block
 | 0 => few a b d w
 | k+1 =>
   bif Nat.ble w 16 then few a b d w else
   let m := Nat.shiftRight w 1
   stack (many a b d m k) (many a b (Nat.add d m) (Nat.sub w m) k)
def negative (a b D : ℕ) := many a b 1 (Nat.sub D 1) 16

variable {a b d w t D : ℕ}
def qprime (a b t i : ℕ) := if i.Prime then quotients a b t i else 0
lemma few_ok (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) :
    Fits (t-1) (few a b d w) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction w with
  | zero => simp only [few, add_zero, Ioc_self, sum_empty]; exact Enc.nil
  | succ k ih =>
    have hh := ih (by omega)
    simp only [few,nAdd,Bool.cond_eq_ite,Nat.beq_eq,least_eq,← add_assoc]
    rw [sum_Ioc_succ_top (by omega)]
    have hp : (d+k+1).Prime ↔ (d+k+1).minFac = d+k+1 :=
      Nat.prime_def_minFac.trans (and_iff_right (by omega))
    simp only [qprime, hp]
    split
    · exact hh.stack (positive hl (by omega) (by omega))
    · rwa [add_zero]

lemma many_ok (hl : Limit a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) (k : ℕ) :
    Fits (t-1) (many a b d w k) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction k generalizing w d with
  | zero => exact few_ok hl hd he
  | succ k ih =>
    simp only [many, Bool.cond_eq_ite, Nat.ble_eq, nAdd,nSub,shr]
    split
    · exact few_ok hl hd he
    · let m := w/2
      have hm : m ≤ w := Nat.div_le_self _ 2
      have h₀ := ih (d:=d) (w:=m) hd (by omega)
      have h₁ := ih (d:=d+m) (w:=w-m) (by omega) (by omega)
      have hh := h₀.stack h₁
      rw [show d+m+(w-m) = d+w by omega, sum_Ioc_consecutive _ (by omega) (by omega)] at hh
      exact hh

lemma negative_ok (hl : Limit a b D (t-1)) :
    Fits (t-1) (negative a b D) (strike a b t D) := by
  have hh := many_ok hl (d:=1) le_rfl (w:=D-1) (by rw [Nat.add_sub_of_le hl.depth]) 16
  rw [Nat.add_sub_of_le hl.depth] at hh
  have he : Icc 2 D = Ioc 1 D := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  rw [strike,primes,he,sum_filter]
  exact hh

def total (t : ℕ) (x : Block) := readBits (Nat.sub t 1) x.1 x.2
lemma read_ok {x : Block} {s : ℕ} (hx : Fits (t-1) x s) (h : x.2 ≤ 4294967296) :
    total t x = s := Enc.read hx h
end FareyThin

namespace FareyThin
open Finset

def allows (a b D t : ℕ) :=
  Nat.ble (Nat.mul (Nat.sub t 1) (Nat.mul b D)) 79228162514264337593543950335 &&
  Nat.ble t (Nat.mul 4294967296 (Nat.add a 1))

def usable (a b D t : ℕ) :=
  Nat.ble a b && Nat.ble 1 D && allows a b D t &&
  Nat.ble (unitRow a b 1).2 4294967296 && Nat.ble (negative a b D).2 4294967296

def win (n a b s t : ℕ) :=
  Nat.ble 1 s && Nat.ble s t && Nat.ble t (Nat.add s n) &&
  Nat.ble (Nat.add (Nat.mul n n) 1) (Nat.mul 4 s) &&
  Nat.ble t (Nat.mul (Nat.add a 1) n) &&
  Nat.ble (Nat.add (Nat.mul b b) 1) s && Nat.ble t (Nat.mul n n)

variable {n a b D s t : ℕ}

lemma allows_ok (h : allows a b D t = true) (hle : a ≤ b) (hd : 1 ≤ D) :
    Limit a b D (t-1) := by
  simp only [allows, Bool.and_eq_true,Nat.ble_eq,nMul,nSub,nAdd] at h
  exact ⟨hle,hd,by omega,by omega⟩

lemma win_ok (h : win n a b s t = true) : Window n a b s t := by
  simp only [win,Bool.and_eq_true,Nat.ble_eq,nMul,nAdd] at h
  constructor <;> omega

end FareyThin

end EngineMod

section CheckpointMod

/-!
Sublinear `O(n^(3/4))` kernel-verified summatory totient evaluator `T(n) = ∑ i ∈ Icc 1 n, i.totient`
using the Dirichlet hyperbola identity:
  `∑ k ∈ Icc 1 n, T (n / k) = n * (n + 1) / 2`.

The evaluation theorem below is mathematical. Direct kernel reduction of the
tree can exceed 10 GiB on this VM. For large inputs use the bounded checks
in `PackedCheckpoint.lean` and the verified values in `Anchors.lean`.
-/

open Finset

namespace FareyThinV2

def T (n : ℕ) : ℕ := ∑ i ∈ Icc 1 n, i.totient

lemma T_zero : T 0 = 0 := by simp [T]

lemma T_one : T 1 = 1 := by simp [T]

lemma T_succ (n : ℕ) : T (n + 1) = T n + (n + 1).totient := by
  unfold T
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

private lemma sum_Icc_id_two (n : ℕ) : 2 * ∑ m ∈ Icc 1 n, m = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

private lemma sum_Icc_id (n : ℕ) : ∑ m ∈ Icc 1 n, m = n * (n + 1) / 2 := by
  have h := sum_Icc_id_two n
  omega

/-- Fundamental Dirichlet hyperbola identity for the summatory totient function `T`. -/
theorem sum_T_div (n : ℕ) : ∑ k ∈ Icc 1 n, T (n / k) = n * (n + 1) / 2 := by
  rw [← sum_Icc_id]
  have hphi : ∑ m ∈ Icc 1 n, m = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, d.totient :=
    sum_congr rfl fun m _ => (Nat.sum_totient m).symm
  rw [hphi]
  unfold T
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 * p.2, p.2⟩) (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    have hk : 1 ≤ k := h.1.1
    have hd1 : 1 ≤ d := h.2.1
    have hdk : d * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp h.2.2
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), by linarith [mul_comm d k]⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left d k, by positivity⟩⟩
  · intro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
    have hm1 : 1 ≤ m := h.1.1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
    have hmd : m / d * d = m := Nat.div_mul_cancel h.2.1
    have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1) hd1
    have hqn : m / d ≤ n := (Nat.div_le_self m d).trans h.1.2
    refine ⟨⟨hq1, hqn⟩, hd1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
    rw [mul_comm, hmd]; exact h.1.2
  · intro ⟨k, d⟩ h
    simp only [mem_sigma, mem_Icc] at h
    exact Sigma.ext (Nat.mul_div_cancel k (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.1)) (by simp)
  · intro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
    exact Sigma.ext (Nat.div_mul_cancel h.2.1) (by simp)
  · intro ⟨k, d⟩ _; rfl

/-- Exact hyperbola split for any `m ≥ 2` and `qmax` with `qmax + 1 ≤ m`:
    letting `b = m / (qmax + 1)`, we have `1 ≤ b ≤ m` and
    `T m + ∑_{k=2}^b T(m/k) + ∑_{q=1}^{qmax} (m/q - m/(q+1)) * T q = m*(m+1)/2`. -/
theorem hyperbola_split {m qmax : ℕ} (_hm : 2 ≤ m) (hq : qmax + 1 ≤ m) :
    let b := m / (qmax + 1)
    T m + (∑ k ∈ Icc 2 b, T (m / k)) +
      (∑ q ∈ Icc 1 qmax, (m / q - m / (q + 1)) * T q) = m * (m + 1) / 2 := by
  set b := m / (qmax + 1)
  have hb1 : 1 ≤ b := Nat.div_pos hq (by omega)
  have hbm : b ≤ m := Nat.div_le_self m (qmax + 1)
  have hfull := sum_T_div m
  have h1 : Icc 1 m = insert 1 (Icc 2 b ∪ Ioc b m) := by
    ext k; simp only [mem_Icc, mem_insert, mem_union, mem_Ioc]; omega
  have hdisj1 : (1 : ℕ) ∉ Icc 2 b ∪ Ioc b m := by
    simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj2 : Disjoint (Icc 2 b) (Ioc b m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_Icc, mem_Ioc] at hk1 hk2; omega
  rw [h1, sum_insert hdisj1, sum_union hdisj2, Nat.div_one] at hfull
  have htail : ∑ k ∈ Ioc b m, T (m / k) = ∑ q ∈ Icc 1 qmax, (m / q - m / (q + 1)) * T q := by
    have hpart : Ioc b m = (Icc 1 qmax).biUnion (fun q => Ioc (m / (q + 1)) (m / q)) := by
      ext k
      simp only [mem_Ioc, mem_biUnion, mem_Icc]
      constructor
      · intro ⟨hbk, hkm⟩
        have hk0 : 0 < k := by omega
        have hq_ge1 : 1 ≤ m / k := Nat.div_pos hkm hk0
        have hq_le : m / k ≤ qmax := by
          by_contra! hgt
          have : qmax + 1 ≤ m / k := hgt
          have hmul : (qmax + 1) * k ≤ m := by
            have := (Nat.le_div_iff_mul_le hk0).mp this; linarith
          have hk_le_b : k ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < qmax + 1)).mpr (by linarith)
          omega
        refine ⟨m / k, ⟨hq_ge1, hq_le⟩, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m / k + 1)]
          have hdm := Nat.div_add_mod m k
          have hlt := Nat.mod_lt m hk0
          nlinarith
        · exact (Nat.le_div_iff_mul_le hq_ge1).mpr (by rw [mul_comm]; exact Nat.div_mul_le_self m k)
      · rintro ⟨q, ⟨hq1, hqm⟩, hlo, hhi⟩
        have hq0 : 0 < q := by omega
        have hkm : k ≤ m := hhi.trans (Nat.div_le_self m q)
        have hblt : b ≤ m / (q + 1) := Nat.div_le_div_left (by omega : q + 1 ≤ qmax + 1) (by omega)
        exact ⟨lt_of_le_of_lt hblt hlo, hkm⟩
    have hpw : (↑(Icc 1 qmax) : Set ℕ).PairwiseDisjoint (fun q => Ioc (m / (q + 1)) (m / q)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [mem_Ioc] at hk1 hk2
      have hdiv_eq : ∀ q, 1 ≤ q → m / (q + 1) < k → k ≤ m / q → m / k = q := by
        intro q hq1 hlo hhi
        have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
        have h1 : q * k ≤ m := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hhi; linarith
        have h2 : m < (q + 1) * k := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp hlo; linarith
        exact Nat.div_eq_of_lt_le h1 (by linarith)
      have e1 := hdiv_eq q₁ (mem_Icc.mp hq₁).1 hk1.1 hk1.2
      have e2 := hdiv_eq q₂ (mem_Icc.mp hq₂).1 hk2.1 hk2.2
      exact hne (e1.symm.trans e2)
    rw [hpart, sum_biUnion hpw]
    refine sum_congr rfl fun q hq => ?_
    have hconst : ∀ k ∈ Ioc (m / (q + 1)) (m / q), T (m / k) = T q := by
      intro k hk
      rw [mem_Ioc] at hk
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk.1
      have h1 : q * k ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hk.2; linarith
      have h2 : m < (q + 1) * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp hk.1; linarith
      rw [Nat.div_eq_of_lt_le h1 (by linarith)]
    rw [sum_congr rfl hconst, sum_const, Nat.card_Ioc, smul_eq_mul]
  rw [htail] at hfull
  linarith

/-! ## Compact binary-tree table for `O(n^(3/4))` kernel computation of `T n` -/

inductive BTree where
  | leaf : ℕ → BTree
  | node : BTree → BTree → BTree

def BTree.empty : ℕ → BTree
  | 0 => .leaf 0
  | d + 1 => let t := empty d; .node t t

def BTree.get : ℕ → BTree → ℕ → ℕ
  | _, .leaf v, _ => v
  | 0, .node l _, _ => match l with | .leaf v => v | _ => 0
  | d + 1, .node l r, idx =>
    bif Nat.beq (Nat.land idx 1) 0 then
      BTree.get d l (Nat.shiftRight idx 1)
    else
      BTree.get d r (Nat.shiftRight idx 1)

def BTree.set : ℕ → BTree → ℕ → ℕ → BTree
  | _, .leaf _, _, v => .leaf v
  | 0, .node l r, _, _ => .node l r
  | d + 1, .node l r, idx, v =>
    bif Nat.beq (Nat.land idx 1) 0 then
      .node (BTree.set d l (Nat.shiftRight idx 1) v) r
    else
      .node l (BTree.set d r (Nat.shiftRight idx 1) v)

/-- Well-formed binary tree of exact depth `d` covering indices `< 2^d`. -/
def BTree.wf : ℕ → BTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BTree.wf d l ∧ BTree.wf d r
  | _, _ => False

lemma BTree.empty_wf (d : ℕ) : BTree.wf d (BTree.empty d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma BTree.set_wf {d : ℕ} {t : BTree} (hwf : BTree.wf d t) (idx v : ℕ) :
    BTree.wf d (BTree.set d t idx v) := by
  induction d generalizing t idx with
  | zero => cases t with | leaf _ => trivial | node _ _ => exact hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact hwf
    | node l r =>
      unfold BTree.set
      rw [Bool.cond_eq_ite]
      split_ifs
      · exact ⟨ih hwf.1 _, hwf.2⟩
      · exact ⟨hwf.1, ih hwf.2 _⟩

lemma BTree.get_set {d : ℕ} {t : BTree} (hwf : BTree.wf d t) {i j v : ℕ}
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    BTree.get d (BTree.set d t i v) j = if i = j then v else BTree.get d t j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf w =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp [BTree.set, BTree.get]
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node l r =>
      have hli : Nat.shiftRight i 1 = i / 2 := Nat.shiftRight_eq_div_pow i 1
      have hlj : Nat.shiftRight j 1 = j / 2 := Nat.shiftRight_eq_div_pow j 1
      have hmi : Nat.land i 1 = i % 2 := Nat.and_one_is_mod i
      have hmj : Nat.land j 1 = j % 2 := Nat.and_one_is_mod j
      have hi2 : i / 2 < 2 ^ d := by rw [pow_succ'] at hi; omega
      have hj2 : j / 2 < 2 ^ d := by rw [pow_succ'] at hj; omega
      unfold BTree.set
      rw [Bool.cond_eq_ite]
      by_cases hbi : Nat.beq (Nat.land i 1) 0 = true
      · rw [if_pos hbi]
        unfold BTree.get
        rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
        by_cases hbj : Nat.beq (Nat.land j 1) 0 = true
        · rw [if_pos hbj, if_pos hbj, hli, hlj, ih hwf.1 hi2 hj2]
          have h1 : i % 2 = 0 := by rw [Nat.beq_eq, hmi] at hbi; exact hbi
          have h2 : j % 2 = 0 := by rw [Nat.beq_eq, hmj] at hbj; exact hbj
          have hiff : i / 2 = j / 2 ↔ i = j := by omega
          simp [hiff]
        · rw [if_neg hbj, if_neg hbj]
          have h1 : i % 2 = 0 := by rw [Nat.beq_eq, hmi] at hbi; exact hbi
          have h2 : j % 2 ≠ 0 := by rw [Nat.beq_eq, hmj] at hbj; exact hbj
          rw [if_neg (by omega)]
      · rw [if_neg hbi]
        unfold BTree.get
        rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
        by_cases hbj : Nat.beq (Nat.land j 1) 0 = true
        · rw [if_pos hbj, if_pos hbj]
          have h1 : i % 2 ≠ 0 := by rw [Nat.beq_eq, hmi] at hbi; exact hbi
          have h2 : j % 2 = 0 := by rw [Nat.beq_eq, hmj] at hbj; exact hbj
          rw [if_neg (by omega)]
        · rw [if_neg hbj, if_neg hbj, hli, hlj, ih hwf.2 hi2 hj2]
          have h1 : i % 2 ≠ 0 := by rw [Nat.beq_eq, hmi] at hbi; exact hbi
          have h2 : j % 2 ≠ 0 := by rw [Nat.beq_eq, hmj] at hbj; exact hbj
          have hiff : i / 2 = j / 2 ↔ i = j := by omega
          simp [hiff]

/-! ## Computing `T` via `hyperbola_split` using depth-13 binary trees (`2^13 = 8192`) -/

def sumRangeAux (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | cnt + 1, acc => sumRangeAux f (Nat.add start 1) cnt (Nat.add acc (f start))

lemma sumRangeAux_eq (f : ℕ → ℕ) (start cnt acc : ℕ) :
    sumRangeAux f start cnt acc = acc + ∑ i ∈ Ico start (start + cnt), f i := by
  induction cnt generalizing start acc with
  | zero => simp [sumRangeAux]
  | succ cnt ih =>
    rw [sumRangeAux, ih]
    change acc + f start + ∑ i ∈ Ico (start + 1) (start + 1 + cnt), f i = _
    have hsplit : Ico start (start + (cnt + 1)) = insert start (Ico (start + 1) (start + 1 + cnt)) := by
      ext i; simp only [mem_Ico, mem_insert]; omega
    have hnot : start ∉ Ico (start + 1) (start + 1 + cnt) := by simp
    rw [hsplit, sum_insert hnot]
    ring

def stepSmall (st : BTree) (m : ℕ) : ℕ :=
  let qmax := Nat.sqrt m
  let b := Nat.div m (Nat.add qmax 1)
  let s1 := sumRangeAux (fun k => BTree.get 13 st (Nat.div m k)) 2 (Nat.sub b 1) 0
  let s2 := sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
    (BTree.get 13 st q)) 1 qmax 0
  Nat.sub (Nat.shiftRight (Nat.mul m (Nat.add m 1)) 1) (Nat.add s1 s2)

def buildSmallAux (cur : ℕ) : ℕ → BTree → BTree
  | 0, st => st
  | rem + 1, st =>
    let v := stepSmall st cur
    buildSmallAux (Nat.add cur 1) rem (BTree.set 13 st cur v)

def buildSmall (L : ℕ) : BTree :=
  let t0 := BTree.set 13 (BTree.empty 13) 1 1
  buildSmallAux 2 (Nat.sub L 1) t0

def stepLarge (n L : ℕ) (st lt : BTree) (k : ℕ) : ℕ :=
  let m := Nat.div n k
  let qmax := Nat.sqrt m
  let b := Nat.div m (Nat.add qmax 1)
  let getT := fun j =>
    let x := Nat.div m j
    bif Nat.ble x L then BTree.get 13 st x else BTree.get 13 lt (Nat.mul k j)
  let s1 := sumRangeAux getT 2 (Nat.sub b 1) 0
  let s2 := sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
    (BTree.get 13 st q)) 1 qmax 0
  Nat.sub (Nat.shiftRight (Nat.mul m (Nat.add m 1)) 1) (Nat.add s1 s2)

def buildLargeAux (n L : ℕ) (st : BTree) : ℕ → BTree → BTree
  | 0, lt => lt
  | k + 1, lt =>
    let m := Nat.div n (k + 1)
    let v := bif Nat.ble m L then BTree.get 13 st m else stepLarge n L st lt (k + 1)
    buildLargeAux n L st k (BTree.set 13 lt (k + 1) v)

/-- Evaluate `T n` for any `n < 64000000` (with `L = Nat.sqrt n < 8192`). -/
def evalT (n : ℕ) : ℕ :=
  bif Nat.ble n 1 then n else
  let L := Nat.sqrt n
  let st := buildSmall L
  let lt := buildLargeAux n L st L (BTree.empty 13)
  BTree.get 13 lt 1

/-! ## Soundness of `evalT` -/

private lemma sqrt_succ_le {m : ℕ} (hm : 2 ≤ m) : Nat.sqrt m + 1 ≤ m := by
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  by_contra! hgt
  have hge : m ≤ Nat.sqrt m := by omega
  have : m * m ≤ m := (Nat.mul_le_mul hge hge).trans hsq
  nlinarith

private lemma stepSmall_eq {st : BTree} {m : ℕ}
    (hm : 2 ≤ m) (hL : m < 8192)
    (hinv : ∀ j < m, BTree.get 13 st j = T j) :
    stepSmall st m = T m := by
  have hq : Nat.sqrt m + 1 ≤ m := sqrt_succ_le hm
  have hsp := hyperbola_split hm hq
  dsimp only at hsp
  set qmax := Nat.sqrt m
  set b := m / (qmax + 1)
  have hb1 : 1 ≤ b := Nat.div_pos hq (by omega)
  have hs1 : sumRangeAux (fun k => BTree.get 13 st (Nat.div m k)) 2 (Nat.sub b 1) 0 =
      ∑ k ∈ Icc 2 b, T (m / k) := by
    rw [sumRangeAux_eq, zero_add]
    have hI : Ico 2 (2 + (b - 1)) = Icc 2 b := by ext k; simp only [mem_Ico, mem_Icc]; omega
    change ∑ k ∈ Ico 2 (2 + (b - 1)), BTree.get 13 st (m / k) = _
    rw [hI]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    exact hinv (m / k) (Nat.div_lt_self (by omega) (by omega))
  have hs2 : sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
      (BTree.get 13 st q)) 1 qmax 0 =
      ∑ q ∈ Icc 1 qmax, (m / q - m / (q + 1)) * T q := by
    rw [sumRangeAux_eq, zero_add]
    have hI : Ico 1 (1 + qmax) = Icc 1 qmax := by ext q; simp only [mem_Ico, mem_Icc]; omega
    rw [hI]
    refine sum_congr rfl fun q hq' => ?_
    have hqm : q < m := by have := (mem_Icc.mp hq').2; omega
    change (m / q - m / (q + 1)) * BTree.get 13 st q = _
    rw [hinv q hqm]
  unfold stepSmall
  dsimp only
  change (m * (m + 1)) >>> 1 - (sumRangeAux (fun k => BTree.get 13 st (Nat.div m k)) 2 (Nat.sub b 1) 0 +
    sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
      (BTree.get 13 st q)) 1 qmax 0) = T m
  rw [Nat.shiftRight_eq_div_pow, pow_one, hs1, hs2]
  omega

private lemma buildSmall_ok {L : ℕ} (hL1 : 1 ≤ L) (hL : L < 8192) :
    BTree.wf 13 (buildSmall L) ∧ ∀ j ≤ L, BTree.get 13 (buildSmall L) j = T j := by
  have hbase_wf : BTree.wf 13 (BTree.set 13 (BTree.empty 13) 1 1) :=
    BTree.set_wf (BTree.empty_wf 13) 1 1
  have hbase_inv : ∀ j < 2, BTree.get 13 (BTree.set 13 (BTree.empty 13) 1 1) j = T j := by
    intro j hj
    rw [BTree.get_set (BTree.empty_wf 13) (by decide) (by omega)]
    interval_cases j
    · simp [T_zero, BTree.empty, BTree.get]
    · simp [T_one]
  have hloop : ∀ rem cur st, 2 ≤ cur → cur + rem ≤ 8192 →
      BTree.wf 13 st → (∀ j < cur, BTree.get 13 st j = T j) →
      BTree.wf 13 (buildSmallAux cur rem st) ∧
      ∀ j < cur + rem, BTree.get 13 (buildSmallAux cur rem st) j = T j := by
    intro rem
    induction rem with
    | zero => intro cur st _ _ hwf hinv; simpa [buildSmallAux] using ⟨hwf, hinv⟩
    | succ rem ih =>
      intro cur st hcur hle hwf hinv
      unfold buildSmallAux
      have hstep : stepSmall st cur = T cur := stepSmall_eq hcur (by omega) hinv
      have hwf' := BTree.set_wf hwf cur (stepSmall st cur)
      have hinv' : ∀ j < cur + 1, BTree.get 13 (BTree.set 13 st cur (stepSmall st cur)) j = T j := by
        intro j hj
        rw [BTree.get_set hwf (by omega) (by omega)]
        by_cases he : cur = j
        · rw [if_pos he, ← he, hstep]
        · rw [if_neg he]; exact hinv j (by omega)
      have hres := ih (cur + 1) _ (by omega) (by omega) hwf' hinv'
      simpa only [show cur + 1 + rem = cur + (rem + 1) by omega] using hres
  have hres := hloop (L - 1) 2 _ le_rfl (by omega) hbase_wf hbase_inv
  refine ⟨hres.1, fun j hj => hres.2 j (by omega)⟩

private lemma stepLarge_eq {n L k : ℕ} {st lt : BTree}
    (hL : L = Nat.sqrt n) (hL_lt : L < 8192)
    (hk1 : 1 ≤ k) (hkm : L < n / k)
    (hst : ∀ j ≤ L, BTree.get 13 st j = T j)
    (hlt : ∀ j, k < j → j ≤ L → BTree.get 13 lt j = T (n / j)) :
    stepLarge n L st lt k = T (n / k) := by
  set m := n / k
  have hm2 : 2 ≤ m := by
    have : 1 ≤ L := by
      by_contra! h0; have hL0 : L = 0 := by omega
      rw [hL0] at hL; have hn0 : n = 0 := by
        have := Nat.lt_succ_sqrt n; rw [← hL] at this; nlinarith
      dsimp only [m] at hkm; subst hn0; simp at hkm
    omega
  have hq_le_L : Nat.sqrt m ≤ L := by
    rw [hL]; exact Nat.sqrt_le_sqrt (Nat.div_le_self n k)
  have hq : Nat.sqrt m + 1 ≤ m := sqrt_succ_le hm2
  have hsp := hyperbola_split hm2 hq
  dsimp only at hsp
  set qmax := Nat.sqrt m
  set b := m / (qmax + 1)
  have hb1 : 1 ≤ b := Nat.div_pos hq (by omega)
  have hs1 : sumRangeAux (fun j =>
      bif Nat.ble (Nat.div m j) L then BTree.get 13 st (Nat.div m j) else BTree.get 13 lt (Nat.mul k j))
      2 (Nat.sub b 1) 0 = ∑ j ∈ Icc 2 b, T (m / j) := by
    rw [sumRangeAux_eq, zero_add]
    have hI : Ico 2 (2 + (b - 1)) = Icc 2 b := by ext j; simp only [mem_Ico, mem_Icc]; omega
    change ∑ j ∈ Ico 2 (2 + (b - 1)), (bif Nat.ble (m / j) L then BTree.get 13 st (m / j) else BTree.get 13 lt (k * j)) = _
    rw [hI]
    refine sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    rw [Bool.cond_eq_ite]
    split_ifs with hle
    · rw [Nat.ble_eq] at hle
      exact hst (m / j) hle
    · rw [Nat.ble_eq] at hle
      have hgt : L < m / j := by omega
      have hkj_eq : m / j = n / (k * j) := Nat.div_div_eq_div_mul n k j
      have hkj_le : k * j ≤ L := by
        have h1 : (L + 1) * (k * j) ≤ n := by
          have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mp (by omega : L + 1 ≤ n / (k * j))
          linarith
        have h2 : n < (L + 1) * (L + 1) := by rw [hL]; exact Nat.lt_succ_sqrt n
        nlinarith
      have hkj_gt : k < k * j := by nlinarith
      change BTree.get 13 lt (k * j) = T (m / j)
      rw [hlt (k * j) hkj_gt hkj_le, hkj_eq]
  have hs2 : sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
      (BTree.get 13 st q)) 1 qmax 0 =
      ∑ q ∈ Icc 1 qmax, (m / q - m / (q + 1)) * T q := by
    rw [sumRangeAux_eq, zero_add]
    have hI : Ico 1 (1 + qmax) = Icc 1 qmax := by ext q; simp only [mem_Ico, mem_Icc]; omega
    rw [hI]
    refine sum_congr rfl fun q hq' => ?_
    have hqL : q ≤ L := (mem_Icc.mp hq').2.trans hq_le_L
    change (m / q - m / (q + 1)) * BTree.get 13 st q = _
    rw [hst q hqL]
  unfold stepLarge
  dsimp only
  change (m * (m + 1)) >>> 1 - (sumRangeAux (fun j =>
      bif Nat.ble (Nat.div m j) L then BTree.get 13 st (Nat.div m j) else BTree.get 13 lt (Nat.mul k j))
      2 (Nat.sub b 1) 0 +
    sumRangeAux (fun q => Nat.mul (Nat.sub (Nat.div m q) (Nat.div m (Nat.add q 1)))
      (BTree.get 13 st q)) 1 qmax 0) = T m
  rw [Nat.shiftRight_eq_div_pow, pow_one, hs1, hs2]
  omega

/-- Main soundness theorem: for any `n < 64000000`, `evalT n = T n`! -/
theorem evalT_eq {n : ℕ} (hn : n < 64000000) : evalT n = T n := by
  unfold evalT
  rw [Bool.cond_eq_ite]
  by_cases h1 : n ≤ 1
  · rw [if_pos (Nat.ble_eq.mpr h1)]
    interval_cases n
    · exact T_zero.symm
    · exact T_one.symm
  · rw [if_neg (by rw [Nat.ble_eq]; exact h1)]
    set L := Nat.sqrt n
    have hL1 : 1 ≤ L := by
      have : 1 * 1 ≤ n := by omega
      exact Nat.le_sqrt.mpr this
    have hL_lt : L < 8192 := by
      have hsq : L * L ≤ n := Nat.sqrt_le n
      by_contra! hge
      have : 8192 * 8192 ≤ L * L := Nat.mul_le_mul hge hge
      omega
    obtain ⟨_, hst⟩ := buildSmall_ok hL1 hL_lt
    have hloop : ∀ k lt, k ≤ L → BTree.wf 13 lt →
        (∀ j, k < j → j ≤ L → BTree.get 13 lt j = T (n / j)) →
        ∀ j, 1 ≤ j → j ≤ L → BTree.get 13 (buildLargeAux n L (buildSmall L) k lt) j = T (n / j) := by
      intro k
      induction k with
      | zero =>
        intro lt _ _ hinv j hj1 hjL
        simpa [buildLargeAux] using hinv j hj1 hjL
      | succ k ih =>
        intro lt hkL hwf hinv
        unfold buildLargeAux
        set v := bif Nat.ble (Nat.div n (k + 1)) L then BTree.get 13 (buildSmall L) (Nat.div n (k + 1))
          else stepLarge n L (buildSmall L) lt (k + 1)
        have hv : v = T (n / (k + 1)) := by
          dsimp only [v]
          rw [Bool.cond_eq_ite]
          split_ifs with hle
          · rw [Nat.ble_eq] at hle; exact hst (n / (k + 1)) hle
          · rw [Nat.ble_eq] at hle
            have hgt : L < n / (k + 1) := by change ¬ (n / (k + 1) ≤ L) at hle; omega
            exact stepLarge_eq rfl hL_lt (by omega) hgt hst hinv
        have hwf' := BTree.set_wf hwf (k + 1) v
        have hinv' : ∀ j, k < j → j ≤ L →
            BTree.get 13 (BTree.set 13 lt (k + 1) v) j = T (n / j) := by
          intro j hjk hjL
          rw [BTree.get_set hwf (by omega) (by omega)]
          by_cases he : k + 1 = j
          · rw [if_pos he, ← he, hv]
          · rw [if_neg he]; exact hinv j (by omega) hjL
        exact ih _ (by omega) hwf' hinv'
    have h1_res := hloop L (BTree.empty 13) le_rfl (BTree.empty_wf 13)
      (fun j h1 h2 => by omega) 1 le_rfl hL1
    simpa only [Nat.div_one] using h1_res

lemma T_eq_of_evalT {n v : ℕ} (hn : n < 64000000) (h : Nat.beq (evalT n) v = true) :
    T n = v := by
  rw [← evalT_eq hn]
  exact Nat.beq_eq.mp h

end FareyThinV2

end CheckpointMod

section PackedCheckpointMod

/-!
Certificate verification for summatory totients.

The small table gives T(i) for i ≤ L. For a requested n, a second table gives
T(n/k) for 1 ≤ k ≤ n/(L+1). Every row is checked against the hyperbola identity
using only strictly smaller arguments. Tables are untrusted, and packing only
affects the cost of lookup. Splitting a check into independent theorems bounds
the amount of state the kernel needs to retain at any one time.
-/

open Finset
namespace FareyThinV2.Packed

-- Matching on the index first shares the result of repeated shifts at that index.
def at32 (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.land (Nat.shiftRight p (Nat.mul 32 (Nat.succ j))) 4294967295

def at48 (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.land (Nat.shiftRight p (Nat.mul 48 (Nat.succ j))) 281474976710655

-- Any split below sqrt m works. A power of two is cheap to obtain.
def splitAt (m : ℕ) := Nat.shiftLeft 1 (Nat.shiftRight (Nat.log2 m) 1)

lemma splitAt_sq {m : ℕ} (hm : 0 < m) : splitAt m * splitAt m ≤ m := by
  unfold splitAt
  change (1 : ℕ) <<< (m.log2 >>> 1) * ((1 : ℕ) <<< (m.log2 >>> 1)) ≤ m
  rw [Nat.shiftLeft_eq, one_mul, ← pow_add, Nat.shiftRight_eq_div_pow]
  exact (Nat.le_log2 hm.ne').mp (by omega)

def sumPos (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.add (f (Nat.succ i)) (sumPos f i)

lemma sumPos_eq (f : ℕ → ℕ) (u : ℕ) :
    sumPos f u = ∑ i ∈ Icc 1 u, f i := by
  induction u with
  | zero => simp [sumPos]
  | succ u ih =>
    rw [sumPos, ih, sum_Icc_succ_top (by omega : 1 ≤ u + 1)]
    exact Nat.add_comm _ _

lemma sumPos_shift (f : ℕ → ℕ) (u : ℕ) :
    sumPos (fun i => f (Nat.add i 1)) u = ∑ i ∈ Icc 2 (u + 1), f i := by
  induction u with
  | zero => simp [sumPos]
  | succ u ih =>
    rw [sumPos, ih, sum_Icc_succ_top (by omega : 2 ≤ u + 1 + 1)]
    exact Nat.add_comm _ _

def row (s t : ℕ → ℕ) (m : ℕ) : ℕ :=
  let q := splitAt m
  let b := Nat.div m (Nat.add q 1)
  let a := sumPos (fun j => t (Nat.add j 1)) (Nat.sub b 1)
  let c := sumPos (fun j => Nat.mul (Nat.sub (Nat.div m j) (Nat.div m (Nat.add j 1))) (s j)) q
  Nat.sub (Nat.shiftRight (Nat.mul m (Nat.add m 1)) 1) (Nat.add a c)

lemma row_eq {s t : ℕ → ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hs : ∀ i ≤ splitAt m, s i = T i) (ht : ∀ j, 2 ≤ j → t j = T (m / j)) :
    row s t m = T m := by
  have hsq := splitAt_sq (show 0 < m by omega)
  have hq : splitAt m + 1 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul (show m ≤ splitAt m by omega) (show m ≤ splitAt m by omega)
    nlinarith
  have h := hyperbola_split hm hq
  dsimp only at h
  set q := splitAt m
  set b := m / (q + 1)
  have hb : 1 ≤ b := Nat.div_pos hq (by omega)
  have ha : sumPos (fun j => t (Nat.add j 1)) (b - 1) =
      ∑ j ∈ Icc 2 b, T (m / j) := by
    rw [sumPos_shift, Nat.sub_add_cancel hb]
    exact sum_congr rfl fun j hj => ht j (mem_Icc.mp hj).1
  have hc : sumPos (fun j => (m / j - m / (j + 1)) * s j) q =
      ∑ j ∈ Icc 1 q, (m / j - m / (j + 1)) * T j := by
    rw [sumPos_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [hs j (mem_Icc.mp hj).2]
  change ((m * (m + 1)) >>> 1) - (sumPos (fun j => t (Nat.add j 1)) (b - 1) +
    sumPos (fun j => (m / j - m / (j + 1)) * s j) q) = T m
  rw [Nat.shiftRight_eq_div_pow, pow_one, ha, hc]
  omega

def small (s : ℕ → ℕ) (m : ℕ) : Bool :=
  Nat.beq (s m) (row s (fun j => s (Nat.div m j)) m)

def large (n L : ℕ) (s t : ℕ → ℕ) (k : ℕ) : Bool :=
  let m := Nat.div n k
  Nat.beq (t k) (row s (fun j =>
    let x := Nat.div m j
    bif Nat.ble x L then s x else t (Nat.mul k j)) m)

def check (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => Bool.and (f (Nat.add start i)) (check f start i)

def Covers (f : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → f i = true

theorem covers_of_check {f : ℕ → Bool} {a b : ℕ} (h : check f a (b - a) = true) :
    Covers f a b := by
  have aux : ∀ l, check f a l = true → Covers f a (a + l) := by
    intro l
    induction l with
    | zero => intro _ i ha hb; omega
    | succ l ih =>
      rw [check, Bool.and_eq_true]
      rintro ⟨hl, hp⟩ i ha hb
      by_cases he : i = a + l
      · subst i; exact hl
      · exact ih hp i ha (by omega)
  exact fun i ha hb => aux _ h i ha (by omega)

theorem Covers.join {f : ℕ → Bool} {a b c : ℕ} (p : Covers f a b) (q : Covers f b c) :
    Covers f a c := by
  intro i hi hj
  by_cases hb : i < b
  · exact p i hi hb
  · exact q i (by omega) hj

theorem small_eq {L : ℕ} {s : ℕ → ℕ} (h0 : s 0 = 0) (h1 : s 1 = 1)
    (h : Covers (small s) 2 (L + 1)) : ∀ i ≤ L, s i = T i := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hL
    by_cases hm : m ≤ 1
    · interval_cases m
      · exact h0.trans T_zero.symm
      · exact h1.trans T_one.symm
    have hm2 : 2 ≤ m := by omega
    refine (Nat.beq_eq.mp (h m hm2 (by omega))).trans (row_eq hm2 ?_ ?_)
    · intro i hi
      have hq := splitAt_sq (show 0 < m by omega)
      have hlt : i < m := by
        by_contra! he
        have := Nat.mul_le_mul (he.trans hi) (he.trans hi)
        nlinarith
      exact ih i hlt (by omega)
    · intro j hj
      have hl := Nat.div_lt_self (show 0 < m by omega) (show 1 < j by omega)
      exact ih (m / j) hl (by omega)

theorem anchor {n L v : ℕ} {s t : ℕ → ℕ}
    (hs : ∀ i ≤ L, s i = T i) (h1 : 1 ≤ L) (hn : L < n) (hu : n < (L+1)*(L+1))
    (h : Covers (large n L s t) 1 (n / (L+1) + 1)) (hv : t 1 = v) : T n = v := by
  have aux : ∀ m k, 1 ≤ k → L < m → n / k = m → t k = T m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k hk hm he
      have hlim : k ≤ n / (L+1) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).mpr
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp (by omega)
      have hc := h k hk (by omega)
      unfold large at hc
      change Nat.beq (t k) (row s (fun j =>
        bif Nat.ble (n / k / j) L then s (n / k / j) else t (k * j)) (n / k)) = true at hc
      rw [he] at hc
      refine (Nat.beq_eq.mp hc).trans (row_eq (by omega : 2 ≤ m) ?_ ?_)
      · intro i hi
        apply hs
        have hsq := splitAt_sq (show 0 < m by omega)
        have hmn : m ≤ n := he ▸ Nat.div_le_self n k
        by_contra! hgt
        have he' : L + 1 ≤ splitAt m := by omega
        have := Nat.mul_le_mul he' he'
        omega
      · intro j hj
        simp only [Bool.cond_eq_ite, Nat.ble_eq]
        split
        · exact hs _ (by assumption)
        · have hl := Nat.div_lt_self (show 0 < m by omega) (show 1 < j by omega)
          apply ih (m / j) hl (k*j) (Nat.mul_pos hk (by omega)) (by omega)
          rw [← Nat.div_div_eq_div_mul, he]
  exact (aux n 1 le_rfl hn (Nat.div_one n)).symm.trans hv

end FareyThinV2.Packed

end PackedCheckpointMod

section FastPhiMod

/-!
Fast kernel-verified Euler totient `fastPhi` for `n ≤ 5,207,524` using a 64-bit small-prime
wheel (`2, 3, 5`, `7..23`, `29..47`) and precomputed balanced squarefree primorial trees
(`pTree509`, `pTree1021`, `pTree2281`) instead of factorials.
-/

open Finset

namespace FareyThinV2

/-- Balanced binary tree of squarefree primorials. -/
inductive PTree where
  | leaf : ℕ → PTree
  | node : ℕ → PTree → PTree → PTree

def PTree.prod : PTree → ℕ
  | .leaf p => p
  | .node P _ _ => P

def PTree.leaves : PTree → List ℕ
  | .leaf p => [p]
  | .node _ l r => l.leaves ++ r.leaves

def isPrimeTrialAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    bif Nat.ble (Nat.mul d d) p then
      bif Nat.beq (Nat.mod p d) 0 then false else isPrimeTrialAux p fuel (Nat.add d 1)
    else true

def isPrimeSmall (p : ℕ) : Bool :=
  Nat.ble 2 p && isPrimeTrialAux p 60 2

private lemma isPrimeTrialAux_sound {p fuel d : ℕ}
    (h : isPrimeTrialAux p fuel d = true) : ∀ k, d ≤ k → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => simp [isPrimeTrialAux] at h
  | succ fuel ih =>
    unfold isPrimeTrialAux at h
    rw [Bool.cond_eq_ite] at h
    by_cases hdd : Nat.ble (Nat.mul d d) p = true
    · rw [if_pos hdd, Bool.cond_eq_ite] at h
      by_cases hmod : Nat.beq (Nat.mod p d) 0 = true
      · rw [if_pos hmod] at h; exact absurd h (by decide)
      · rw [if_neg hmod] at h
        intro k hdk hk2 hdvd
        rw [Nat.beq_eq] at hmod
        by_cases hkeq : k = d
        · subst hkeq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih h k (by change d + 1 ≤ k; omega) hk2 hdvd
    · intro k hdk hk2 _
      rw [Nat.ble_eq] at hdd
      have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      change ¬ (d * d ≤ p) at hdd
      omega

lemma isPrimeSmall_prime {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  unfold isPrimeSmall at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hp2, htr⟩ := h
  by_contra hnp
  have hmf := Nat.minFac_prime (by omega : p ≠ 1)
  have hsq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact isPrimeTrialAux_sound htr p.minFac hmf.two_le hsq (Nat.minFac_dvd p)

def PTree.wf : PTree → Bool
  | .leaf p => isPrimeSmall p
  | .node P l r => Nat.beq P (Nat.mul l.prod r.prod) && l.wf && r.wf

private lemma PTree.mem_leaves_dvd {t : PTree} (hwf : t.wf = true) {q : ℕ}
    (hq : q ∈ t.leaves) : q ∣ t.prod := by
  induction t with
  | leaf p =>
    simp only [PTree.leaves, List.mem_singleton] at hq
    subst hq; exact dvd_refl _
  | node P l r ihl ihr =>
    simp only [PTree.wf, Bool.and_eq_true, Nat.beq_eq] at hwf
    simp only [PTree.leaves, List.mem_append] at hq
    change q ∣ P
    rw [hwf.1.1]
    rcases hq with hl | hr
    · exact dvd_mul_of_dvd_left (ihl hwf.1.2 hl) _
    · exact dvd_mul_of_dvd_right (ihr hwf.2 hr) _

def findFactor (n : ℕ) : PTree → ℕ
  | .leaf p => p
  | .node _ l r =>
    bif Nat.beq (Nat.gcd n l.prod) 1 then findFactor n r else findFactor n l

private lemma findFactor_spec {n : ℕ} {t : PTree} (hwf : t.wf = true)
    (hg : Nat.gcd n t.prod ≠ 1) : (findFactor n t).Prime ∧ findFactor n t ∣ n := by
  induction t with
  | leaf p =>
    simp only [PTree.wf] at hwf
    have hp : p.Prime := isPrimeSmall_prime hwf
    refine ⟨hp, ?_⟩
    by_contra hnd
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    exact hg hcop
  | node P l r ihl ihr =>
    simp only [PTree.wf, Bool.and_eq_true, Nat.beq_eq] at hwf
    obtain ⟨⟨hP, hwl⟩, hwr⟩ := hwf
    unfold findFactor
    rw [Bool.cond_eq_ite]
    split_ifs with hgl
    · rw [Nat.beq_eq] at hgl
      have hgr : Nat.gcd n r.prod ≠ 1 := by
        intro h1
        have hcop : n.Coprime (l.prod * r.prod) := Nat.Coprime.mul_right hgl h1
        change Nat.gcd n P ≠ 1 at hg
        rw [hP] at hg
        exact hg hcop
      exact ihr hwr hgr
    · rw [Nat.beq_eq] at hgl
      exact ihl hwl hgl

def pTree509 : PTree :=
  .node 51983432140697184780218933408674482547245591933079842586388683844137687458509872938807529908064474559756261946044505181881175889374320498655144003862661143300512007689526032149613858490664257783 (.node 7064397061187506004494978390670744124270299935594659069206824744233227486220812162667373 (.node 2426747676075643680887995176007778797901 (.node 3749562977351496827 (.node 907383479 (.node 3127 (.leaf 53) (.leaf 59)) (.node 290177 (.leaf 61) (.node 4757 (.leaf 67) (.leaf 71)))) (.node 4132280413 (.node 5767 (.leaf 73) (.leaf 79)) (.node 716539 (.leaf 83) (.node 8633 (.leaf 89) (.leaf 97))))) (.node 647208138850831221463 (.node 13710311357 (.node 10403 (.leaf 101) (.leaf 103)) (.node 1317919 (.leaf 107) (.node 12317 (.leaf 109) (.leaf 113)))) (.node 47205940259 (.node 16637 (.leaf 127) (.leaf 131)) (.node 2837407 (.leaf 137) (.node 20711 (.leaf 139) (.leaf 149)))))) (.node 2911055455345701567114038373767195220348359680673 (.node 26267291075042403552359 (.node 111641786731 (.node 23707 (.leaf 151) (.leaf 157)) (.node 4709233 (.leaf 163) (.node 28891 (.leaf 167) (.leaf 173)))) (.node 235281894389 (.node 32399 (.leaf 179) (.leaf 181)) (.node 7262011 (.leaf 191) (.node 38021 (.leaf 193) (.leaf 197))))) (.node 110824349836044226383672247 (.node 486745263701 (.node 41989 (.leaf 199) (.leaf 211)) (.node 11592209 (.leaf 223) (.node 51983 (.leaf 227) (.leaf 229)))) (.node 227684495568347 (.node 13420567 (.leaf 233) (.node 57599 (.leaf 239) (.leaf 241))) (.node 16965341 (.leaf 251) (.node 67591 (.leaf 257) (.leaf 263))))))) (.node 7358509394425079313167378003852454357510440921564672438073006116418286917749210626692369694156363737869171 (.node 151620844187059601389744347627368466295312909253741 (.node 4457220096663923845082249 (.node 1605809768029 (.node 72899 (.leaf 269) (.leaf 271)) (.node 22027871 (.leaf 277) (.node 79523 (.leaf 281) (.leaf 283)))) (.node 2775683761181 (.node 89951 (.leaf 293) (.leaf 307)) (.node 30857731 (.leaf 311) (.node 99221 (.leaf 313) (.leaf 317))))) (.node 34016907601341606554861509 (.node 4768562748373 (.node 111547 (.leaf 331) (.leaf 337)) (.node 42749359 (.leaf 347) (.node 123197 (.leaf 349) (.leaf 353)))) (.node 7133576592433 (.node 131753 (.leaf 359) (.leaf 367)) (.node 54143561 (.leaf 373) (.node 145157 (.leaf 379) (.leaf 383)))))) (.node 48532307242311916334510762859014429206072204803514555231 (.node 162157604668856339267685413 (.node 10612600394843 (.node 154433 (.leaf 389) (.leaf 397)) (.node 68719771 (.leaf 401) (.node 171371 (.leaf 409) (.leaf 419)))) (.node 15279723972991 (.node 181451 (.leaf 421) (.leaf 431)) (.node 84208541 (.leaf 433) (.node 194477 (.leaf 439) (.leaf 443))))) (.node 299290972763320133394249691187 (.node 20453203436033 (.node 205193 (.leaf 449) (.leaf 457)) (.node 99677881 (.leaf 461) (.node 216221 (.leaf 463) (.leaf 467)))) (.node 14632963178572339 (.node 114537043 (.leaf 479) (.node 239117 (.leaf 487) (.leaf 491))) (.node 127757473 (.leaf 499) (.node 256027 (.leaf 503) (.leaf 509)))))))

def pTree1021 : PTree :=
  .node 33880144103502998653105265463345845461325218352240612215502625220163085982478221650480676442485082822138685491137556493851338410864583858201476427886919991441386058948218328728874422976868543737810516738121568488813023054554092742087020181105089032632155795347234808395540382636929274207492078344018182102908974948767022549694403832386268501640063289333925193446381681537805696573149272764971871639693640062033 (.node 828699629581105563002134336144957939798401636126843585612653273050392309602283146397799798421508324467216454033121579089106129355130941525683317021956254450441624479966110742604203781 (.node 104516830068907191852391270889182644498088501954323194940255725529038296314906010603 (.node 16286897154870091818040236080589119449 (.node 38655288426304091 (.node 12780049 (.node 3127 (.leaf 53) (.leaf 59)) (.node 4087 (.leaf 61) (.leaf 67))) (.node 3024658859 (.node 5183 (.leaf 71) (.leaf 73)) (.node 583573 (.leaf 79) (.node 7387 (.leaf 83) (.leaf 89))))) (.node 421336842070675358939 (.node 11769028333 (.node 9797 (.leaf 97) (.leaf 101)) (.node 1201289 (.leaf 103) (.node 11663 (.leaf 107) (.leaf 109)))) (.node 35800478183 (.node 14351 (.leaf 113) (.leaf 127)) (.node 2494633 (.leaf 131) (.node 19043 (.leaf 137) (.leaf 139)))))) (.node 6417233993379437107011165949480139187641928547 (.node 19867138934930548879703 (.node 96153908803 (.node 22499 (.leaf 149) (.leaf 151)) (.node 4273697 (.leaf 157) (.node 27221 (.leaf 163) (.leaf 167)))) (.node 206618110301 (.node 30967 (.leaf 173) (.leaf 179)) (.node 6672203 (.leaf 181) (.node 36863 (.leaf 191) (.leaf 193))))) (.node 323007455396439061377749 (.node 418728458293 (.node 39203 (.leaf 197) (.leaf 199)) (.node 10681031 (.leaf 211) (.node 50621 (.leaf 223) (.leaf 227)))) (.node 771400770593 (.node 53357 (.leaf 229) (.leaf 233)) (.node 14457349 (.leaf 239) (.node 60491 (.leaf 241) (.leaf 251))))))) (.node 7928863026507308701031819666901306930244894356938758119292225224331025081831041924759149321244472527 (.node 189278360901447644301308704103918506678319419171 (.node 9763127546662820951189 (.node 4927316309 (.node 67591 (.leaf 257) (.leaf 263)) (.node 72899 (.leaf 269) (.leaf 271))) (.node 1981429024321 (.node 77837 (.leaf 277) (.leaf 281)) (.node 25456133 (.leaf 283) (.node 89951 (.leaf 293) (.leaf 307))))) (.node 19387062188503902323265239 (.node 3442087319857 (.node 97343 (.leaf 311) (.leaf 313)) (.node 35360399 (.leaf 317) (.node 111547 (.leaf 331) (.leaf 337)))) (.node 5632356296327 (.node 121103 (.leaf 347) (.leaf 349)) (.node 46508809 (.leaf 353) (.node 131753 (.leaf 359) (.leaf 367)))))) (.node 41889960314246713971310878145134921874412756510299237 (.node 104262466202829805653284273 (.node 8361552555913 (.node 141367 (.leaf 373) (.leaf 379)) (.node 59147839 (.leaf 383) (.node 154433 (.leaf 389) (.leaf 397)))) (.node 12469271167721 (.node 164009 (.leaf 401) (.leaf 409)) (.node 76027969 (.leaf 419) (.node 181451 (.leaf 421) (.leaf 431))))) (.node 401774117185708497111642869 (.node 17279003153413 (.node 190087 (.leaf 433) (.leaf 439)) (.node 90900499 (.leaf 443) (.node 205193 (.leaf 449) (.leaf 457)))) (.node 23252158334513 (.node 213443 (.leaf 461) (.leaf 463)) (.node 108938491 (.leaf 467) (.node 233273 (.leaf 479) (.leaf 487)))))))) (.node 40883503375799589511354282609669107453161572019224363515037538586635897364952663986150571461256574015281447056277497285291233749076450774740979866962185556715333746311428796453459803049052711841924312384125709725741157494358493 (.node 5698605817183678776798909137833740573431891893062924474625265542489140595003188520584581739538096911867059851 (.node 13865094730836762792225826162755247667573800463314021 (.node 2817390227890888221274091 (.node 62728919243 (.node 245009 (.leaf 491) (.leaf 499)) (.node 256027 (.leaf 503) (.leaf 509))) (.node 44913737744737 (.node 272483 (.leaf 521) (.leaf 523)) (.node 164831339 (.leaf 541) (.node 304679 (.leaf 547) (.leaf 557))))) (.node 4921254639694068549003989231 (.node 61954190083763 (.node 320347 (.leaf 563) (.leaf 569)) (.node 193397129 (.leaf 571) (.node 338699 (.leaf 577) (.leaf 587)))) (.node 79433766030037 (.node 355207 (.leaf 593) (.leaf 599)) (.node 223626691 (.leaf 601) (.node 372091 (.leaf 607) (.leaf 613)))))) (.node 411003741972974326591589046708434422763126539766977501231 (.node 12302505701822662447798033883 (.node 99328568082319 (.node 381923 (.leaf 617) (.leaf 619)) (.node 260074853 (.leaf 631) (.node 412163 (.leaf 641) (.leaf 643)))) (.node 123856670234357 (.node 422491 (.leaf 647) (.leaf 653)) (.node 293158127 (.leaf 659) (.node 444853 (.leaf 661) (.leaf 673))))) (.node 33408132614161892062744535357 (.node 158800429566629 (.node 462391 (.leaf 677) (.leaf 683)) (.node 343433219 (.leaf 691) (.node 497009 (.leaf 701) (.leaf 709)))) (.node 210378099765433 (.node 522713 (.leaf 719) (.leaf 727)) (.node 402473441 (.leaf 733) (.node 549077 (.leaf 739) (.leaf 743))))))) (.node 7174299238687248018650394717668903662438254915041500760334542245573983389354303518260436687050398284318102928807269943 (.node 17222771680419271143947681396485112283818991203094333899221 (.node 86890419445104031917619869719 (.node 257173554220399 (.node 568507 (.leaf 751) (.leaf 757)) (.node 452366557 (.leaf 761) (.node 594437 (.leaf 769) (.leaf 773)))) (.node 337866853022681 (.node 627239 (.leaf 787) (.leaf 797)) (.node 538657279 (.leaf 809) (.node 665831 (.leaf 811) (.leaf 821))))) (.node 198212550824436300569743318259 (.node 403804233052603 (.node 680621 (.leaf 823) (.leaf 827)) (.node 593287943 (.leaf 829) (.node 715667 (.leaf 839) (.leaf 853)))) (.node 490862984090153 (.node 736163 (.leaf 857) (.leaf 859)) (.node 666785731 (.leaf 863) (.node 772637 (.leaf 877) (.leaf 881)))))) (.node 416558923953208725465895375212622685501537211913947834462683 (.node 439656306146534499853891631449 (.node 594737740861423 (.node 783221 (.leaf 883) (.leaf 887)) (.node 759348563 (.leaf 907) (.node 837209 (.leaf 911) (.leaf 919)))) (.node 739243999396663 (.node 870473 (.leaf 929) (.leaf 937)) (.node 849244031 (.leaf 941) (.node 902491 (.leaf 947) (.leaf 953))))) (.node 947464913227862193512902224467 (.node 893649959517317 (.node 938957 (.leaf 967) (.leaf 971)) (.node 951747481 (.leaf 977) (.node 974153 (.leaf 983) (.leaf 991)))) (.node 1060219276168951 (.node 1005973 (.leaf 997) (.leaf 1009)) (.node 1053924187 (.leaf 1013) (.node 1040399 (.leaf 1019) (.leaf 1021))))))))

def pTree2281 : PTree :=
  .node 361349197759505882832528419957837032257448056935927936914033314889957731682813628193820911338178291238484913052589015816307864158823476549112218276635250725010089840004371031451113766942526885680802460740036429147702980109636378196356002384640347789909831491285582198911917634584236011347666750425446949855623954196088735249107028211864758927056968697521990174972628908269239988050142404747166498311562248864957351285751089676326782649135997862609377822286628258716218582513374924388965774022721657261267526903706424237617404009330208116252231370353348583247031192516842261657935897885625451880361334005362142176608094431328988486662386061763325067201357491165954343661839888737064452780590402033911114205865023540016414988040260261866140117829752101680147759298761011678839954471223778873798558875205877334895579058190026714505848472023793474017800325138480091604332671046932428920037453280304627444003610670785129181326403330482320875177140443 (.node 41333100825159209185082318841405244371073496763909052948770588877500157131791621772113075993104376338070736055977645159417445944750487620324481255764830560618207674659263952066176926222033070485327646005038667612636533541711819346952577659387947665654888408068508622846056916670964916391884280088841918020307319891210054742508791265034117333688388794041108534191318325195494024299296164542854167346289068135890703525257044899 (.node 102128550374650657721451735576963619935649492992298315493887394585732195399822933082136600998162032533902282801659145740434530234527152256689870341576937413164070742022644463948160822182051587 (.node 26860825327709148306064556618519939636008745002261061099645721460962842152930844724971 (.node 2426747676075643680887995176007778797901 (.node 3749562977351496827 (.node 907383479 (.node 3127 (.leaf 53) (.leaf 59)) (.node 290177 (.leaf 61) (.node 4757 (.leaf 67) (.leaf 71)))) (.node 4132280413 (.node 5767 (.leaf 73) (.leaf 79)) (.node 716539 (.leaf 83) (.node 8633 (.leaf 89) (.leaf 97))))) (.node 647208138850831221463 (.node 13710311357 (.node 10403 (.leaf 101) (.leaf 103)) (.node 1317919 (.leaf 107) (.node 12317 (.leaf 109) (.leaf 113)))) (.node 47205940259 (.node 16637 (.leaf 127) (.leaf 131)) (.node 2837407 (.leaf 137) (.node 20711 (.leaf 139) (.leaf 149)))))) (.node 11068651921466545882562883550445609202845474071 (.node 26267291075042403552359 (.node 111641786731 (.node 23707 (.leaf 151) (.leaf 157)) (.node 4709233 (.leaf 163) (.node 28891 (.leaf 167) (.leaf 173)))) (.node 235281894389 (.node 32399 (.leaf 179) (.leaf 181)) (.node 7262011 (.leaf 191) (.node 38021 (.leaf 193) (.leaf 197))))) (.node 421385360593324054690769 (.node 486745263701 (.node 41989 (.leaf 199) (.leaf 211)) (.node 11592209 (.leaf 223) (.node 51983 (.leaf 227) (.leaf 229)))) (.node 865720515469 (.node 55687 (.leaf 233) (.leaf 239)) (.node 15546187 (.leaf 241) (.node 64507 (.leaf 251) (.leaf 257))))))) (.node 3802137467060502670654264076646749501031917411338917192953242846007877130389081325776214596391205624871497 (.node 104115618854299412964759173436025865889470744474501 (.node 3697946010796883190084011 (.node 1492324978769 (.node 70747 (.leaf 263) (.leaf 269)) (.node 21093827 (.leaf 271) (.node 77837 (.leaf 277) (.leaf 281)))) (.node 2477976354619 (.node 82919 (.leaf 283) (.leaf 293)) (.node 29884301 (.leaf 307) (.node 97343 (.leaf 311) (.leaf 313))))) (.node 28154986187011199158984591 (.node 4282250400097 (.node 104927 (.leaf 317) (.leaf 331)) (.node 40811711 (.leaf 337) (.node 121103 (.leaf 347) (.leaf 349)))) (.node 6574810801903 (.node 126727 (.leaf 353) (.leaf 359)) (.node 51881689 (.leaf 367) (.node 141367 (.leaf 373) (.leaf 379)))))) (.node 36518415862093249422627941404720091131484586325630794997 (.node 140194949408966090156937953 (.node 9700777926551 (.node 148987 (.leaf 383) (.leaf 389)) (.node 65111573 (.leaf 397) (.node 164009 (.leaf 401) (.leaf 409)))) (.node 14451928543303 (.node 176399 (.leaf 419) (.leaf 421)) (.node 81927497 (.leaf 431) (.node 190087 (.leaf 433) (.leaf 439))))) (.node 260483105961003573857863680149 (.node 19402075208057 (.node 198907 (.leaf 443) (.leaf 449)) (.node 97543451 (.leaf 457) (.node 213443 (.leaf 461) (.leaf 463)))) (.node 13425528102933757 (.node 108938491 (.leaf 467) (.node 233273 (.leaf 479) (.leaf 487))) (.node 123239527 (.leaf 491) (.node 250997 (.leaf 499) (.leaf 503)))))))) (.node 404716415473752813852468291344123022535993887349222972858716104130077342415541226866823643910748824507997864340820241922918992603346004686484913397103033278244860490404085534697096314286606301231547260573755925989371257729349177022177 (.node 15383863130708689690691946414396012793143320807430082825860996158577911883721797627133285313617408292752750442519 (.node 17379449671065842917101697481249166728976204570676844959 (.node 2412845776857488857727230517 (.node 41043254061169 (.node 265189 (.leaf 509) (.leaf 521)) (.node 154769821 (.leaf 523) (.node 295927 (.leaf 541) (.leaf 547)))) (.node 58787877132293 (.node 313591 (.leaf 557) (.leaf 563)) (.node 187466723 (.leaf 569) (.node 329467 (.leaf 571) (.leaf 577))))) (.node 7202884592856567901599713027 (.node 76064634028763 (.node 348091 (.leaf 587) (.leaf 593)) (.node 218519393 (.leaf 599) (.node 364807 (.leaf 601) (.leaf 607)))) (.node 94694264750329 (.node 378221 (.leaf 613) (.leaf 617)) (.node 250367549 (.leaf 619) (.node 404471 (.leaf 631) (.leaf 641)))))) (.node 885175504510968306674638747444477588107504596590586248841 (.node 17837574947214350840526194431 (.node 118335570521087 (.node 416021 (.leaf 643) (.leaf 647)) (.node 284446147 (.leaf 653) (.node 435599 (.leaf 659) (.leaf 661)))) (.node 150737220166913 (.node 455621 (.leaf 673) (.leaf 677)) (.node 330839053 (.leaf 683) (.node 484391 (.leaf 691) (.leaf 701))))) (.node 49624206604900849265563157111 (.node 200751107313179 (.node 509771 (.leaf 709) (.leaf 719)) (.node 393806449 (.leaf 727) (.node 541687 (.leaf 733) (.leaf 739)))) (.node 247192691831509 (.node 557993 (.leaf 743) (.leaf 751)) (.node 443003213 (.leaf 757) (.node 585209 (.leaf 761) (.leaf 769))))))) (.node 26307853367849659839403279658377409197550051076086258952353965252652308999277475369245574590169400249837315448300084054983 (.node 33501651657284176834957672580176306814152430017395220251839 (.node 123636561078066527250724494163 (.node 318113370750953 (.node 608351 (.leaf 773) (.leaf 787)) (.node 522910903 (.leaf 797) (.node 656099 (.leaf 809) (.leaf 811)))) (.node 388655656900571 (.node 675683 (.leaf 821) (.leaf 823)) (.node 575204137 (.leaf 827) (.node 695531 (.leaf 829) (.leaf 839))))) (.node 270968808620700659513437892453 (.node 475262344414189 (.node 731021 (.leaf 853) (.leaf 857)) (.node 650135009 (.leaf 859) (.node 756851 (.leaf 863) (.leaf 877)))) (.node 570145755929177 (.node 777923 (.leaf 881) (.leaf 883)) (.node 732907699 (.leaf 887) (.node 826277 (.leaf 907) (.leaf 911)))))) (.node 785270339414134879641478493012117346841232746052556853278069497 (.node 612628370487763232191888770539 (.node 712870131632249 (.node 853751 (.leaf 919) (.leaf 929)) (.node 834985999 (.leaf 937) (.node 891127 (.leaf 941) (.leaf 947)))) (.node 859382857134211 (.node 921551 (.leaf 953) (.leaf 967)) (.node 932539661 (.leaf 971) (.node 960391 (.leaf 977) (.leaf 983))))) (.node 1281805377032926741376595924458923 (.node 1029066897829021 (.node 988027 (.leaf 991) (.leaf 997)) (.node 1041537223 (.leaf 1009) (.node 1032247 (.leaf 1013) (.leaf 1019)))) (.node 1245599659008658663 (.node 1087388483 (.leaf 1021) (.node 1065023 (.leaf 1031) (.leaf 1033))) (.node 1145496461 (.leaf 1039) (.node 1102499 (.leaf 1049) (.leaf 1051))))))))) (.node 8742368478184796760198725461628688509360307101497476123167050100945560740364603160627585552180694534940286381808809908638557786658432938117405336563830864343133083721397340460218154034278604960931180378380780343832855605021855164820152491854254234599147728596694527687763976347966282418057745998644808049989104347104690160720825977683871990052518517782147162183375018905069460657607598199697073373854588417895333282192468501388842012490820841671894113445739356253212969411878009135649650381572698823630841799163666538857 (.node 22478044495909967576827864713993634009324869907185367474999363218960307859456342775932069838784663404731526875025569868417999991200722987841754425275918996272099020062723737937305279312373331865019123549414202486715379011954969804967423367039075296273599 (.node 1327196983242126988913895408176343439078677787689822363958969091004768033292695724712328434183793034548427398525909528898447 (.node 10781189411335798746012921492862352879868642061710294740474443 (.node 2342435652662468503954443970721 (.node 1429817631936139 (.node 1127843 (.leaf 1061) (.leaf 1063)) (.node 1267745273 (.leaf 1069) (.node 1185917 (.leaf 1087) (.leaf 1091)))) (.node 1638275819476739 (.node 1199021 (.leaf 1093) (.leaf 1097)) (.node 1366344559 (.leaf 1103) (.node 1238753 (.leaf 1109) (.leaf 1117))))) (.node 4602555207474596140303917432683 (.node 1956852285487063 (.node 1267867 (.leaf 1123) (.leaf 1129)) (.node 1543420789 (.leaf 1151) (.node 1340939 (.leaf 1153) (.leaf 1163)))) (.node 2352019741913741 (.node 1382951 (.leaf 1171) (.leaf 1181)) (.node 1700725291 (.leaf 1187) (.node 1432793 (.leaf 1193) (.leaf 1201)))))) (.node 123103020697016594594493625576007563785091876510487097519057229 (.node 8677748952089659217599342330037 (.node 2731415514932417 (.node 1476221 (.leaf 1213) (.leaf 1217)) (.node 1850275477 (.leaf 1223) (.node 1512899 (.leaf 1229) (.leaf 1231)))) (.node 3177015325807861 (.node 1545013 (.leaf 1237) (.leaf 1249)) (.node 2056303297 (.leaf 1259) (.node 1633283 (.leaf 1277) (.leaf 1279))))) (.node 14186054629682802102290494741817 (.node 3602658432168749 (.node 1653787 (.leaf 1283) (.leaf 1289)) (.node 2178429527 (.leaf 1291) (.node 1687397 (.leaf 1297) (.leaf 1301)))) (.node 3937662949951933 (.node 1703021 (.leaf 1303) (.leaf 1307)) (.node 2312163473 (.leaf 1319) (.node 1752967 (.leaf 1321) (.leaf 1327))))))) (.node 16936479497564672201549607090334954870411362146823080996783905421960486041941529240871667942626908139396358941498604926757815000017 (.node 1324826625853232820267450285156851295419676734189144406434535223 (.node 28915243610190824229088739727337 (.node 4935243328256369 (.node 1860487 (.leaf 1361) (.leaf 1367)) (.node 2652662087 (.leaf 1373) (.node 1932019 (.leaf 1381) (.leaf 1399)))) (.node 5858929679239673 (.node 2005007 (.leaf 1409) (.leaf 1423)) (.node 2922149239 (.leaf 1427) (.node 2047757 (.leaf 1429) (.leaf 1433))))) (.node 45817584790685071975814484238879 (.node 6404978019593941 (.node 2082233 (.leaf 1439) (.leaf 1447)) (.node 3076014077 (.leaf 1451) (.node 2119927 (.leaf 1453) (.leaf 1459)))) (.node 7153433571594019 (.node 2178551 (.leaf 1471) (.leaf 1481)) (.node 3283574069 (.leaf 1483) (.node 2214143 (.leaf 1487) (.leaf 1489)))))) (.node 12783921433234338012336948402206363254867636650791519660821363693879 (.node 71499813691874388031207852644163 (.node 7884987314162401 (.node 2238007 (.leaf 1493) (.leaf 1499)) (.node 3523218343 (.leaf 1511) (.node 2331713 (.leaf 1523) (.leaf 1531)))) (.node 9067841309452963 (.node 2390107 (.leaf 1543) (.leaf 1549)) (.node 3793906009 (.leaf 1553) (.node 2442953 (.leaf 1559) (.leaf 1567))))) (.node 178796569852980883505621093663585533 (.node 10040040806957459 (.node 2480609 (.leaf 1571) (.leaf 1579)) (.node 4047409651 (.leaf 1583) (.node 2556797 (.leaf 1597) (.leaf 1601)))) (.node 17808350911191517487 (.node 4170674419 (.leaf 1607) (.node 2595317 (.leaf 1609) (.leaf 1613))) (.node 4269897173 (.leaf 1619) (.node 2637367 (.leaf 1621) (.leaf 1627)))))))) (.node 388929227352296144372741302269314925167799094231463441852363573225714498414186359489240726548482994222661133594855613953876616530813397212083357668248129016508671680857677107572164905392552250820094290345421008034815897845844752813386967576976637971478764092743465943 (.node 16190671505077919537343005176713322881893938169096273950904548648998817065307108039076706787386732647225110092463030406653776902561 (.node 51110181331197115109169240738287375273182780030522171961242554953 (.node 180181619415570460931200260495671 (.node 12550336594444141 (.node 2712509 (.leaf 1637) (.leaf 1657)) (.node 4626836849 (.leaf 1663) (.node 2782223 (.leaf 1667) (.leaf 1669)))) (.node 14356716097585331 (.node 2873021 (.leaf 1693) (.leaf 1697)) (.node 4997080111 (.leaf 1699) (.node 2941189 (.leaf 1709) (.leaf 1721))))) (.node 283659240587225014061739076694143 (.node 15920526733695929 (.node 2985959 (.leaf 1723) (.leaf 1733)) (.node 5331796831 (.leaf 1741) (.node 3062491 (.leaf 1747) (.leaf 1753)))) (.node 17817201989106167 (.node 3125743 (.leaf 1759) (.leaf 1777)) (.node 5700149369 (.leaf 1783) (.node 3196943 (.leaf 1787) (.leaf 1789)))))) (.node 316779770358500070067501017689071482194028180919588772917673258137 (.node 459558285060348604246928847840257 (.node 20108240530736021 (.node 3261611 (.leaf 1801) (.leaf 1811)) (.node 6165125311 (.leaf 1823) (.node 3381857 (.leaf 1831) (.leaf 1847)))) (.node 22854226572329917 (.node 3474487 (.leaf 1861) (.leaf 1867)) (.node 6577726891 (.leaf 1871) (.node 3515621 (.leaf 1873) (.leaf 1877))))) (.node 689313587974811415150046857586841 (.node 24615378491106121 (.node 3549431 (.leaf 1879) (.leaf 1889)) (.node 6935020991 (.leaf 1901) (.node 3648091 (.leaf 1907) (.leaf 1913)))) (.node 28003371478682321 (.node 3732623 (.leaf 1931) (.leaf 1933)) (.node 7502330527 (.leaf 1949) (.node 3849323 (.leaf 1951) (.leaf 1973))))))) (.node 24021809548190470564834334620517028770365937274061531034857387642420660494154414785800068486345949423850420788008527738068777021999788663 (.node 1564102959305534448245407187534375929627224781605742457612832379709 (.node 1045385646603592642876994290013221 (.node 31285407706348267 (.node 3932273 (.leaf 1979) (.leaf 1987)) (.node 7956061979 (.leaf 1993) (.node 3992003 (.leaf 1997) (.leaf 1999)))) (.node 33414480527657263 (.node 4028033 (.leaf 2003) (.leaf 2011)) (.node 8295483311 (.leaf 2017) (.node 4112783 (.leaf 2027) (.leaf 2029))))) (.node 1496197087062778451618728673430329 (.node 37182447550719169 (.node 4186067 (.leaf 2039) (.leaf 2053)) (.node 8882430107 (.leaf 2063) (.node 4305589 (.leaf 2069) (.leaf 2081)))) (.node 40239338333547641 (.node 4347221 (.leaf 2083) (.leaf 2087)) (.node 9256336021 (.leaf 2089) (.node 4430989 (.leaf 2099) (.leaf 2111)))))) (.node 15358202224012294527140110508271725252443375474216098283364762262202307 (.node 2099290269719029652937841826683337 (.node 43861128120750079 (.node 4498577 (.leaf 2113) (.leaf 2129)) (.node 9750000527 (.leaf 2131) (.node 4575317 (.leaf 2137) (.leaf 2141)))) (.node 47862204180878903 (.node 4613879 (.leaf 2143) (.leaf 2153)) (.node 10373528257 (.leaf 2161) (.node 4800337 (.leaf 2179) (.leaf 2203))))) (.node 7315902162528408278107491487642368811 (.node 54331586068897373 (.node 4884091 (.leaf 2207) (.leaf 2213)) (.node 11124196103 (.leaf 2221) (.node 5008643 (.leaf 2237) (.leaf 2239)))) (.node 134652836257185306407 (.node 11446067131 (.leaf 2243) (.node 5103017 (.leaf 2251) (.leaf 2267))) (.node 11764113797 (.leaf 2269) (.node 5184713 (.leaf 2273) (.leaf 2281)))))))))

private lemma pTree509_wf : pTree509.wf = true := by decide +kernel
private lemma pTree1021_wf : pTree1021.wf = true := by decide +kernel
private lemma pTree2281_wf : pTree2281.wf = true := by decide +kernel

private lemma pTree509_covers_aux :
    (List.range 512).all (fun q => decide (q < 53) || !isPrimeSmall q || decide (q ∈ pTree509.leaves)) = true := by
  decide +kernel

private lemma pTree1021_covers_aux :
    (List.range 1024).all (fun q => decide (q < 53) || !isPrimeSmall q || decide (q ∈ pTree1021.leaves)) = true := by
  decide +kernel

private lemma pTree2281_covers_aux :
    (List.range 2282).all (fun q => decide (q < 53) || !isPrimeSmall q || decide (q ∈ pTree2281.leaves)) = true := by
  decide +kernel

private lemma prime_isPrimeSmall {p : ℕ} (hp : p.Prime) (hbound : p < 3600) :
    isPrimeSmall p = true := by
  unfold isPrimeSmall
  rw [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le, ?_⟩
  have haux : ∀ fuel d, 2 ≤ d → p < (d + fuel) * (d + fuel) → isPrimeTrialAux p (fuel + 1) d = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro d _ hlt
      unfold isPrimeTrialAux
      rw [Bool.cond_eq_ite, if_neg]
      rw [Nat.ble_eq]
      change ¬ (d * d ≤ p)
      rw [add_zero] at hlt
      omega
    | succ fuel ih =>
      intro d hd hlt
      unfold isPrimeTrialAux
      rw [Bool.cond_eq_ite]
      by_cases hdd : Nat.ble (Nat.mul d d) p = true
      · rw [if_pos hdd, Bool.cond_eq_ite]
        rw [Nat.ble_eq] at hdd
        have hdd' : d * d ≤ p := hdd
        have hd_lt : d < p := by nlinarith
        have hndvd : ¬ (d ∣ p) := fun hdvd => by
          rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | heq <;> omega
        have hmod : p % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
        rw [if_neg (by rw [Nat.beq_eq]; exact hmod)]
        exact ih (d + 1) (by omega) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt)
      · rw [if_neg hdd]
  exact haux 59 2 le_rfl (by omega)

private lemma dvd_tree_of_covers {B : ℕ} {t : PTree} (hB : B ≤ 3600) (hwf : t.wf = true)
    (hcov : (List.range B).all (fun q => decide (q < 53) || !isPrimeSmall q || decide (q ∈ t.leaves)) = true)
    {q : ℕ} (hq : q.Prime) (h53 : 53 ≤ q) (hhi : q < B) : q ∣ t.prod := by
  have hall := List.all_eq_true.mp hcov q (List.mem_range.mpr hhi)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  have hps : isPrimeSmall q = true := prime_isPrimeSmall hq (by omega)
  rcases hall with (hlt | hfps) | hmem
  · omega
  · rw [hps] at hfps; exact absurd hfps (by decide)
  · exact PTree.mem_leaves_dvd hwf hmem

private lemma prime_of_coprime_tree {n B : ℕ} {t : PTree}
    (hn : 1 < n) (hB : B ≤ 3600) (hnB : n < B * B)
    (hwf : t.wf = true)
    (hcov : (List.range B).all (fun q => decide (q < 53) || !isPrimeSmall q || decide (q ∈ t.leaves)) = true)
    (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hg1 : Nat.gcd n 7436429 = 1) (hg2 : Nat.gcd n 2756205443 = 1)
    (hgt : Nat.gcd n t.prod = 1) : n.Prime := by
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hpB : p < B := by
    by_contra! hge
    have := Nat.mul_le_mul hge hge
    omega
  by_cases h53 : 53 ≤ p
  · have hdt := dvd_tree_of_covers hB hwf hcov hp h53 hpB
    have h1 := Nat.dvd_gcd hpdvd hdt
    rw [hgt] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  · have hlt53 : p < 53 := by omega
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∣ 7436429 ∨ p ∣ 2756205443 := by
      have hchk : ∀ q : Fin 53, isPrimeSmall q.val = true →
          q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val ∣ 7436429 ∨ q.val ∣ 2756205443 := by
        decide +kernel
      exact hchk ⟨p, hlt53⟩ (prime_isPrimeSmall hp (by omega))
    rcases hcases with hp2 | hp3 | hp5 | hd1 | hd2
    · rw [hp2] at hpdvd; exact h2 hpdvd
    · rw [hp3] at hpdvd; exact h3 hpdvd
    · rw [hp5] at hpdvd; exact h5 hpdvd
    · have h1 := Nat.dvd_gcd hpdvd hd1; rw [hg1] at h1; exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    · have h1 := Nat.dvd_gcd hpdvd hd2; rw [hg2] at h1; exact hp.ne_one (Nat.eq_one_of_dvd_one h1)

def fastFactor (n : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod n 2) 0 then 2 else
  bif Nat.beq (Nat.mod n 3) 0 then 3 else
  bif Nat.beq (Nat.mod n 5) 0 then 5 else
  bif Nat.beq (Nat.gcd n 7436429) 1 then
    bif Nat.beq (Nat.gcd n 2756205443) 1 then
      bif Nat.ble n 262143 then
        bif Nat.beq (Nat.gcd n pTree509.prod) 1 then n else findFactor n pTree509
      else bif Nat.ble n 1048575 then
        bif Nat.beq (Nat.gcd n pTree1021.prod) 1 then n else findFactor n pTree1021
      else bif Nat.ble n 5207523 then
        bif Nat.beq (Nat.gcd n pTree2281.prod) 1 then n else findFactor n pTree2281
      else n.minFac
    else
      bif Nat.beq (Nat.mod n 29) 0 then 29 else
      bif Nat.beq (Nat.mod n 31) 0 then 31 else
      bif Nat.beq (Nat.mod n 37) 0 then 37 else
      bif Nat.beq (Nat.mod n 41) 0 then 41 else
      bif Nat.beq (Nat.mod n 43) 0 then 43 else 47
  else
    bif Nat.beq (Nat.mod n 7) 0 then 7 else
    bif Nat.beq (Nat.mod n 11) 0 then 11 else
    bif Nat.beq (Nat.mod n 13) 0 then 13 else
    bif Nat.beq (Nat.mod n 17) 0 then 17 else
    bif Nat.beq (Nat.mod n 19) 0 then 19 else 23

private lemma eq_of_prime_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | heq
  · exact absurd h1 hp.ne_one
  · exact heq

private lemma dvd_wheel1 {n : ℕ} (hg : Nat.gcd n 7436429 ≠ 1)
    (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) (h17 : ¬ 17 ∣ n) (h19 : ¬ 19 ∣ n) :
    23 ∣ n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  obtain ⟨hpn, hpw⟩ := Nat.dvd_gcd_iff.mp hpd
  have hfac : (7436429 : ℕ) = 7 * (11 * (13 * (17 * (19 * 23)))) := by decide
  rw [hfac] at hpw
  rcases hp.dvd_mul.mp hpw with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 7) h] at hpn; exact absurd hpn h7
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 11) h] at hpn; exact absurd hpn h11
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 13) h] at hpn; exact absurd hpn h13
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 17) h] at hpn; exact absurd hpn h17
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 19) h] at hpn; exact absurd hpn h19
  rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 23) h] at hpn; exact hpn

private lemma dvd_wheel2 {n : ℕ} (hg : Nat.gcd n 2756205443 ≠ 1)
    (h29 : ¬ 29 ∣ n) (h31 : ¬ 31 ∣ n) (h37 : ¬ 37 ∣ n) (h41 : ¬ 41 ∣ n) (h43 : ¬ 43 ∣ n) :
    47 ∣ n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  obtain ⟨hpn, hpw⟩ := Nat.dvd_gcd_iff.mp hpd
  have hfac : (2756205443 : ℕ) = 29 * (31 * (37 * (41 * (43 * 47)))) := by decide
  rw [hfac] at hpw
  rcases hp.dvd_mul.mp hpw with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 29) h] at hpn; exact absurd hpn h29
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 31) h] at hpn; exact absurd hpn h31
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 37) h] at hpn; exact absurd hpn h37
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 41) h] at hpn; exact absurd hpn h41
  rcases hp.dvd_mul.mp h with h | h
  · rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 43) h] at hpn; exact absurd hpn h43
  rw [eq_of_prime_dvd_prime hp (by decide : Nat.Prime 47) h] at hpn; exact hpn

lemma fastFactor_spec {n : ℕ} (hn : 1 < n) : (fastFactor n).Prime ∧ fastFactor n ∣ n := by
  unfold fastFactor
  by_cases h2 : Nat.beq (Nat.mod n 2) 0 = true
  · rw [h2]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)⟩
  rw [Bool.eq_false_iff.mpr h2]; dsimp only [cond]
  have hn2 : ¬ 2 ∣ n := fun h => h2 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h))
  by_cases h3 : Nat.beq (Nat.mod n 3) 0 = true
  · rw [h3]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)⟩
  rw [Bool.eq_false_iff.mpr h3]; dsimp only [cond]
  have hn3 : ¬ 3 ∣ n := fun h => h3 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h))
  by_cases h5 : Nat.beq (Nat.mod n 5) 0 = true
  · rw [h5]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h5)⟩
  rw [Bool.eq_false_iff.mpr h5]; dsimp only [cond]
  have hn5 : ¬ 5 ∣ n := fun h => h5 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h))
  by_cases hg1 : Nat.beq (Nat.gcd n 7436429) 1 = true
  · rw [hg1]; dsimp only [cond]
    have hg1' : Nat.gcd n 7436429 = 1 := Nat.beq_eq.mp hg1
    by_cases hg2 : Nat.beq (Nat.gcd n 2756205443) 1 = true
    · rw [hg2]; dsimp only [cond]
      have hg2' : Nat.gcd n 2756205443 = 1 := Nat.beq_eq.mp hg2
      by_cases hb1 : Nat.ble n 262143 = true
      · rw [hb1]; dsimp only [cond]
        have hle1 : n ≤ 262143 := Nat.ble_eq.mp hb1
        by_cases ht1 : Nat.beq (Nat.gcd n pTree509.prod) 1 = true
        · rw [ht1]; dsimp only [cond]; exact ⟨prime_of_coprime_tree hn (by decide : 512 ≤ 3600) (by omega) pTree509_wf pTree509_covers_aux hn2 hn3 hn5 hg1' hg2' (Nat.beq_eq.mp ht1), dvd_refl n⟩
        · rw [Bool.eq_false_iff.mpr ht1]; dsimp only [cond]; exact findFactor_spec pTree509_wf (fun h => ht1 (Nat.beq_eq.mpr h))
      rw [Bool.eq_false_iff.mpr hb1]; dsimp only [cond]
      by_cases hb2 : Nat.ble n 1048575 = true
      · rw [hb2]; dsimp only [cond]
        have hle2 : n ≤ 1048575 := Nat.ble_eq.mp hb2
        by_cases ht2 : Nat.beq (Nat.gcd n pTree1021.prod) 1 = true
        · rw [ht2]; dsimp only [cond]; exact ⟨prime_of_coprime_tree hn (by decide : 1024 ≤ 3600) (by omega) pTree1021_wf pTree1021_covers_aux hn2 hn3 hn5 hg1' hg2' (Nat.beq_eq.mp ht2), dvd_refl n⟩
        · rw [Bool.eq_false_iff.mpr ht2]; dsimp only [cond]; exact findFactor_spec pTree1021_wf (fun h => ht2 (Nat.beq_eq.mpr h))
      rw [Bool.eq_false_iff.mpr hb2]; dsimp only [cond]
      by_cases hb3 : Nat.ble n 5207523 = true
      · rw [hb3]; dsimp only [cond]
        have hle3 : n ≤ 5207523 := Nat.ble_eq.mp hb3
        by_cases ht3 : Nat.beq (Nat.gcd n pTree2281.prod) 1 = true
        · rw [ht3]; dsimp only [cond]; exact ⟨prime_of_coprime_tree hn (by decide : 2282 ≤ 3600) (by omega) pTree2281_wf pTree2281_covers_aux hn2 hn3 hn5 hg1' hg2' (Nat.beq_eq.mp ht3), dvd_refl n⟩
        · rw [Bool.eq_false_iff.mpr ht3]; dsimp only [cond]; exact findFactor_spec pTree2281_wf (fun h => ht3 (Nat.beq_eq.mpr h))
      rw [Bool.eq_false_iff.mpr hb3]; dsimp only [cond]; exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
    · rw [Bool.eq_false_iff.mpr hg2]; dsimp only [cond]
      have hg2' : Nat.gcd n 2756205443 ≠ 1 := fun h => hg2 (Nat.beq_eq.mpr h)
      by_cases h29 : Nat.beq (Nat.mod n 29) 0 = true
      · rw [h29]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h29)⟩
      rw [Bool.eq_false_iff.mpr h29]; dsimp only [cond]
      by_cases h31 : Nat.beq (Nat.mod n 31) 0 = true
      · rw [h31]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h31)⟩
      rw [Bool.eq_false_iff.mpr h31]; dsimp only [cond]
      by_cases h37 : Nat.beq (Nat.mod n 37) 0 = true
      · rw [h37]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h37)⟩
      rw [Bool.eq_false_iff.mpr h37]; dsimp only [cond]
      by_cases h41 : Nat.beq (Nat.mod n 41) 0 = true
      · rw [h41]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h41)⟩
      rw [Bool.eq_false_iff.mpr h41]; dsimp only [cond]
      by_cases h43 : Nat.beq (Nat.mod n 43) 0 = true
      · rw [h43]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h43)⟩
      rw [Bool.eq_false_iff.mpr h43]; dsimp only [cond]
      exact ⟨by decide, dvd_wheel2 hg2'
        (fun h => h29 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
        (fun h => h31 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
        (fun h => h37 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
        (fun h => h41 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
        (fun h => h43 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))⟩
  · rw [Bool.eq_false_iff.mpr hg1]; dsimp only [cond]
    have hg1' : Nat.gcd n 7436429 ≠ 1 := fun h => hg1 (Nat.beq_eq.mpr h)
    by_cases h7 : Nat.beq (Nat.mod n 7) 0 = true
    · rw [h7]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h7)⟩
    rw [Bool.eq_false_iff.mpr h7]; dsimp only [cond]
    by_cases h11 : Nat.beq (Nat.mod n 11) 0 = true
    · rw [h11]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h11)⟩
    rw [Bool.eq_false_iff.mpr h11]; dsimp only [cond]
    by_cases h13 : Nat.beq (Nat.mod n 13) 0 = true
    · rw [h13]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h13)⟩
    rw [Bool.eq_false_iff.mpr h13]; dsimp only [cond]
    by_cases h17 : Nat.beq (Nat.mod n 17) 0 = true
    · rw [h17]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h17)⟩
    rw [Bool.eq_false_iff.mpr h17]; dsimp only [cond]
    by_cases h19 : Nat.beq (Nat.mod n 19) 0 = true
    · rw [h19]; dsimp only [cond]; exact ⟨by decide, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h19)⟩
    rw [Bool.eq_false_iff.mpr h19]; dsimp only [cond]
    exact ⟨by decide, dvd_wheel1 hg1'
      (fun h => h7 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
      (fun h => h11 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
      (fun h => h13 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
      (fun h => h17 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))
      (fun h => h19 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)))⟩

def fastPhiAux : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | j + 1, n =>
    bif Nat.ble n 1 then n else
    let p := fastFactor n
    let m := Nat.div n p
    bif Nat.beq p n then Nat.sub n 1 else
    Nat.mul (bif Nat.beq (Nat.mod m p) 0 then p else Nat.sub p 1) (fastPhiAux j m)

lemma fastPhiAux_eq (j n : ℕ) : fastPhiAux j n = n.totient := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [fastPhiAux]
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, ih]
    split_ifs with h1 hpn hmp
    · interval_cases n <;> simp
    · have ⟨hp, _⟩ := fastFactor_spec (show 1 < n by omega)
      rw [hpn] at hp
      exact (Nat.totient_prime hp).symm
    · have ⟨hp, hd⟩ := fastFactor_spec (show 1 < n by omega)
      have hdiv : fastFactor n ∣ n / fastFactor n := Nat.dvd_of_mod_eq_zero hmp
      have hm := Nat.mul_div_cancel' hd
      change fastFactor n * (n / fastFactor n).totient = n.totient
      rw [← Nat.totient_mul_of_prime_of_dvd hp hdiv, hm]
    · have ⟨hp, hd⟩ := fastFactor_spec (show 1 < n by omega)
      have hndiv : ¬ (fastFactor n ∣ n / fastFactor n) := fun h => hmp (Nat.mod_eq_zero_of_dvd h)
      have hm := Nat.mul_div_cancel' hd
      change (fastFactor n - 1) * (n / fastFactor n).totient = n.totient
      rw [← Nat.totient_mul_of_prime_of_not_dvd hp hndiv, hm]

def fastPhi (n : ℕ) : ℕ := fastPhiAux 25 n

lemma fastPhi_eq (n : ℕ) : fastPhi n = n.totient := fastPhiAux_eq 25 n

def advanceFastT (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (advanceFastT n k) (fastPhi (Nat.add n (k + 1)))

lemma advanceFastT_eq (n k : ℕ) : T n + advanceFastT n k = T (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [advanceFastT]
    change T n + (advanceFastT n k + fastPhi (n + (k + 1))) = T (n + (k + 1))
    rw [← add_assoc, ih, fastPhi_eq, show n + (k + 1) = (n + k) + 1 by omega, T_succ]

end FareyThinV2

end FastPhiMod

section FastStripMod

/-!
Hoisted direct strip verifier (`FastStrip`) for A262669 `R2.H1.R1.H2`.

Key improvements over legacy `Thin/Strip.lean`:
1. Pluggable band-level reciprocal oracle (`RecipOps` + `RecipSound`): `prep a b D` is
   evaluated ONCE per band and reused across all thin orders in the band.
   Includes `legacyRecipOps` (hoisted `FareyThin.Engine` for `≤ 400k`) and accepts any
   drop-in accelerated `RecipOps` implementation (e.g. for `> 400k`) without changing
   slabs or assembly.
2. Tight odd-row hyperbola tail (`tailDmin a b D nMax tMax`) exploiting `3000 ≤ a`
   (both `d` and `i` odd) and `d ≥ max(D + 1, a / i + 1)` (rounded up to odd), reducing
   the required sieve depth `D` by ~2.5x across the entire range, computed ONCE per band.
3. Directly targets `FareyThinV2.T` (matching `Checkpoint` and `Anchors`).
-/

open Finset

namespace FareyThinV2

/-! ## Section 1: Pluggable band-level reciprocal engine interface -/

/-- Computable operations for a band-level packed reciprocal engine.
    Kept Prop-free so `decide +kernel` never reduces through proof terms. -/
structure RecipOps where
  State : Type
  prep : ℕ → ℕ → ℕ → State
  okBound : State → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  evalPos : State → ℕ → ℕ
  evalNeg : State → ℕ → ℕ

/-- Soundness contract connecting any `RecipOps` to `FareyThin.quotients` and `FareyThin.strike`. -/
structure RecipSound (ops : RecipOps) : Prop where
  pos_s : ∀ {a b D s t : ℕ}, ops.okBound (ops.prep a b D) a b D s t = true →
    ops.evalPos (ops.prep a b D) s = FareyThin.quotients a b s 1
  pos_t : ∀ {a b D s t : ℕ}, ops.okBound (ops.prep a b D) a b D s t = true →
    ops.evalPos (ops.prep a b D) t = FareyThin.quotients a b t 1
  neg_s : ∀ {a b D s t : ℕ}, ops.okBound (ops.prep a b D) a b D s t = true →
    ops.evalNeg (ops.prep a b D) s = FareyThin.strike a b s D
  neg_t : ∀ {a b D s t : ℕ}, ops.okBound (ops.prep a b D) a b D s t = true →
    ops.evalNeg (ops.prep a b D) t = FareyThin.strike a b t D

/-! ## Section 2: Default hoisted wrapper around legacy `FareyThin.Engine` (for `≤ 400k`) -/

structure LegacyState where
  pos : FareyThin.Block
  neg : FareyThin.Block
  mPos : ℕ
  mNeg : ℕ
  lenOk : Bool

def legacyPrep (a b D : ℕ) : LegacyState :=
  let pos := FareyThin.unitRow a b 1
  let neg := FareyThin.negative a b D
  let lenOk := Nat.ble a b && Nat.ble 1 D &&
    Nat.ble pos.2 4294967296 && Nat.ble neg.2 4294967296
  ⟨pos, neg, FareyThin.blanks pos.2, FareyThin.blanks neg.2, lenOk⟩

def legacyOkBound (st : LegacyState) (a b D s t : ℕ) : Bool :=
  st.lenOk && FareyThin.allows a b D s && FareyThin.allows a b D t

def legacyEval (x : FareyThin.Block) (m t : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.mul (Nat.sub t 1) x.1) 96) m) 18446744073709551615

def legacyRecipOps : RecipOps where
  State := LegacyState
  prep := legacyPrep
  okBound := legacyOkBound
  evalPos := fun st t => legacyEval st.pos st.mPos t
  evalNeg := fun st t => legacyEval st.neg st.mNeg t

theorem legacyRecipSound : RecipSound legacyRecipOps := by
  have hunpack : ∀ {a b D s t : ℕ}, legacyOkBound (legacyPrep a b D) a b D s t = true →
      FareyThin.Limit a b D (s - 1) ∧ FareyThin.Limit a b D (t - 1) ∧
      (FareyThin.unitRow a b 1).2 ≤ 4294967296 ∧ (FareyThin.negative a b D).2 ≤ 4294967296 := by
    intro a b D s t h
    simp only [legacyOkBound, legacyPrep, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hab, hD⟩, hpl⟩, hnl⟩, has⟩, hat⟩ := h
    exact ⟨FareyThin.allows_ok has hab hD, FareyThin.allows_ok hat hab hD, hpl, hnl⟩
  constructor
  · intro a b D s t h
    obtain ⟨hs, _, hpl, _⟩ := hunpack h
    exact FareyThin.read_ok (FareyThin.positive hs le_rfl hs.depth) hpl
  · intro a b D s t h
    obtain ⟨_, ht, hpl, _⟩ := hunpack h
    exact FareyThin.read_ok (FareyThin.positive ht le_rfl ht.depth) hpl
  · intro a b D s t h
    obtain ⟨hs, _, _, hnl⟩ := hunpack h
    exact FareyThin.read_ok (FareyThin.negative_ok hs) hnl
  · intro a b D s t h
    obtain ⟨_, ht, _, hnl⟩ := hunpack h
    exact FareyThin.read_ok (FareyThin.negative_ok ht) hnl

/-! ## Section 3: Tight odd-row hyperbola tail `tailDmin` (~2.5x smaller `D`) -/

def oddCeil (x : ℕ) : ℕ :=
  bif Nat.beq (Nat.land x 1) 0 then Nat.add x 1 else x

def dMinRow (a D1 i : ℕ) : ℕ :=
  let raw := max D1 (Nat.add (Nat.div a i) 1)
  oddCeil raw

def tailRowHi (a D1 n1 t1 i : ℕ) : ℕ :=
  let dm := dMinRow a D1 i
  min (Nat.div n1 dm) (Nat.div t1 (Nat.mul (Nat.mul dm dm) i))

def tailDminAux (a D1 n1 t1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | cnt + 1, i, acc =>
    let hi := tailRowHi a D1 n1 t1 i
    tailDminAux a D1 n1 t1 cnt (Nat.add i 2) (Nat.add acc (Nat.sub hi i))

/-- Tight upper bound on `∑ d ∈ Ioc D n, (members a b s t d).card` valid whenever
    `3000 ≤ a`, `n ≤ nMax`, `t ≤ tMax`. Computed ONCE per band! -/
def tailDmin (a b D nMax tMax : ℕ) : ℕ :=
  let D1 := Nat.add D 1
  let bMax := Nat.div b D1
  let cnt := Nat.div (Nat.add bMax 1) 2
  tailDminAux a D1 (Nat.sub nMax 1) (Nat.sub tMax 1) cnt 1 0

private lemma oddCeil_le_of_odd {x d : ℕ} (hxd : x ≤ d) (hd : d % 2 = 1) :
    oddCeil x ≤ d := by
  unfold oddCeil
  rw [Bool.cond_eq_ite]
  split_ifs with h0
  · rw [Nat.beq_eq] at h0
    have hm : x % 2 = 0 := by change x &&& 1 = 0 at h0; rwa [Nat.and_one_is_mod] at h0
    change x + 1 ≤ d
    omega
  · exact hxd

private lemma oddCeil_ge (x : ℕ) : x ≤ oddCeil x := by
  unfold oddCeil
  rw [Bool.cond_eq_ite]
  split_ifs
  · change x ≤ x + 1; omega
  · exact le_rfl

private lemma tailDminAux_eq (a D1 n1 t1 cnt start acc : ℕ) :
    tailDminAux a D1 n1 t1 cnt start acc =
      acc + ∑ r ∈ range cnt, (tailRowHi a D1 n1 t1 (start + 2 * r) - (start + 2 * r)) := by
  induction cnt generalizing start acc with
  | zero => simp [tailDminAux]
  | succ cnt ih =>
    rw [tailDminAux, ih]
    change acc + (tailRowHi a D1 n1 t1 start - start) +
      ∑ r ∈ range cnt, (tailRowHi a D1 n1 t1 (start + 2 + 2 * r) - (start + 2 + 2 * r)) = _
    rw [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    have hcongr : ∑ r ∈ range cnt, (tailRowHi a D1 n1 t1 (start + 2 + 2 * r) - (start + 2 + 2 * r)) =
        ∑ r ∈ range cnt, (tailRowHi a D1 n1 t1 (start + 2 * (r + 1)) - (start + 2 * (r + 1))) := by
      refine sum_congr rfl fun r _ => ?_
      rw [show start + 2 + 2 * r = start + 2 * (r + 1) by omega]
    rw [hcongr]
    omega

/-- Tight hyperbola tail bound for odd-row windows (`3000 ≤ a`). -/
lemma window_tailDmin {n a b s t D nMax tMax : ℕ}
    (h : FareyThin.Window n a b s t) (ha : 3000 ≤ a)
    (hn : n ≤ nMax) (ht : t ≤ tMax) :
    (∑ d ∈ Ioc D n, (FareyThin.members a b s t d).card) ≤ tailDmin a b D nMax tMax := by
  have hd : (↑(Ioc D n) : Set ℕ).PairwiseDisjoint (FareyThin.members a b s t) := by
    intro d hd e he hne
    have hd' : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
    have he' : 1 ≤ e := Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp he).1)
    apply disjoint_left.mpr
    rintro ⟨i, j⟩ hi hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h.unique hd' hlt hi hj
    · exact h.unique he' hgt hj hi
  set D1 := D + 1
  set cnt := (b / D1 + 1) / 2
  let S : Finset (ℕ × ℕ) :=
    (range cnt).biUnion fun r =>
      let i := 1 + 2 * r
      ({i} : Finset ℕ) ×ˢ Ioc i (tailRowHi a D1 (nMax - 1) (tMax - 1) i)
  have hsub : (Ioc D n).biUnion (FareyThin.members a b s t) ⊆ S := by
    rintro ⟨i, j⟩ hp
    obtain ⟨d, hdm, ha_mem⟩ := mem_biUnion.mp hp
    have hD1_le_d : D1 ≤ d := (mem_Ioc.mp hdm).1
    have hd1 : 1 ≤ d := by omega
    have hout := (FareyThin.mem_members h.start (h.start.trans h.step) hd1).mp ha_mem
    obtain ⟨hdi1, hdij, hdj_lt, _⟩ := h.points hout
    have hodd : (d * i) % 2 = 1 := by
      rcases hout.2.2.2.2 with hlt | ho
      · omega
      · exact ho
    have hd_odd : d % 2 = 1 := by
      rw [Nat.mul_mod] at hodd
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · simp [h0] at hodd
      · exact h1
    have hi_odd : i % 2 = 1 := by
      rw [Nat.mul_mod] at hodd
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · simp [h0] at hodd
      · exact h1
    have hi1 : 1 ≤ i := Nat.pos_of_mul_pos_left hdi1
    have hij : i < j := by
      by_contra! hji
      have := Nat.mul_le_mul_left d hji
      omega
    have hi_le_b : i ≤ b / D1 := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < D1)).mpr ?_
      calc i * D1 = D1 * i := mul_comm i D1
        _ ≤ d * i := Nat.mul_le_mul_right i hD1_le_d
        _ ≤ b := hout.2.1
    have ha_div : a / i + 1 ≤ d := by
      have h1 : a / i * i ≤ a := Nat.div_mul_le_self a i
      have h2 : a / i * i < d * i := lt_of_le_of_lt h1 hout.1
      have h3 : a / i < d := (Nat.mul_lt_mul_right hi1).mp h2
      omega
    have hraw_le : max D1 (a / i + 1) ≤ d := max_le hD1_le_d ha_div
    have hdm_le : dMinRow a D1 i ≤ d := oddCeil_le_of_odd hraw_le hd_odd
    have hdm_pos : 0 < dMinRow a D1 i := by
      have h1 : D1 ≤ max D1 (a / i + 1) := le_max_left _ _
      have h2 : max D1 (a / i + 1) ≤ dMinRow a D1 i := oddCeil_ge _
      omega
    have hj_le_n : j ≤ (nMax - 1) / dMinRow a D1 i := by
      refine (Nat.le_div_iff_mul_le hdm_pos).mpr ?_
      calc j * dMinRow a D1 i = dMinRow a D1 i * j := mul_comm _ _
        _ ≤ d * j := Nat.mul_le_mul_right j hdm_le
        _ ≤ n - 1 := by omega
        _ ≤ nMax - 1 := by omega
    have hj_le_t : j ≤ (tMax - 1) / (dMinRow a D1 i * dMinRow a D1 i * i) := by
      have hden_pos : 0 < dMinRow a D1 i * dMinRow a D1 i * i :=
        Nat.mul_pos (Nat.mul_pos hdm_pos hdm_pos) hi1
      refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
      have hdm2 : dMinRow a D1 i * dMinRow a D1 i ≤ d * d := Nat.mul_le_mul hdm_le hdm_le
      calc j * (dMinRow a D1 i * dMinRow a D1 i * i)
          = (dMinRow a D1 i * dMinRow a D1 i) * (i * j) := by ring
        _ ≤ (d * d) * (i * j) := Nat.mul_le_mul_right (i * j) hdm2
        _ = (d * i) * (d * j) := by ring
        _ ≤ t - 1 := by have := hout.2.2.2.1; omega
        _ ≤ tMax - 1 := by omega
    refine mem_biUnion.mpr ⟨(i - 1) / 2, mem_range.mpr (by omega), ?_⟩
    have hi_eq : 1 + 2 * ((i - 1) / 2) = i := by omega
    rw [hi_eq]
    refine mem_product.mpr ⟨mem_singleton_self i, mem_Ioc.mpr ⟨hij, ?_⟩⟩
    exact le_min hj_le_n hj_le_t
  have hcard_le : (∑ d ∈ Ioc D n, (FareyThin.members a b s t d).card) ≤ S.card := by
    rw [← card_biUnion hd]
    exact card_le_card hsub
  have hS_le : S.card ≤ ∑ r ∈ range cnt, (tailRowHi a D1 (nMax - 1) (tMax - 1) (1 + 2 * r) - (1 + 2 * r)) := by
    refine card_biUnion_le.trans (le_of_eq ?_)
    refine sum_congr rfl fun r _ => ?_
    rw [card_product, card_singleton, one_mul, Nat.card_Ioc]
  have htail_eq : tailDmin a b D nMax tMax =
      ∑ r ∈ range cnt, (tailRowHi a D1 (nMax - 1) (tMax - 1) (1 + 2 * r) - (1 + 2 * r)) := by
    unfold tailDmin
    change tailDminAux a D1 (nMax - 1) (tMax - 1) cnt 1 0 = _
    rw [tailDminAux_eq, zero_add]
  rw [htail_eq]
  exact hcard_le.trans hS_le

lemma window_sieveTight {n a b s t D nMax tMax : ℕ}
    (h : FareyThin.Window n a b s t) (ha : 3000 ≤ a) (hn : n ≤ nMax) (ht : t ≤ tMax) :
    FareyThin.quotients a b t 1 + FareyThin.strike a b s D ≤
      (FareyThin.primitive a b s t).card + FareyThin.quotients a b s 1 +
        FareyThin.strike a b t D + tailDmin a b D nMax tMax := by
  let f := FareyThin.overdraft a b s t
  have hh : FareyThin.members a b s t 1 ⊆ FareyThin.primitive a b s t ∪
      (FareyThin.primes D).biUnion f ∪ (Ioc D n).biUnion f := by
    intro p hp
    by_cases hc : p.1.Coprime p.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, hc⟩))
    obtain ⟨hi, hj, hjn, _⟩ := h.points (h.base.mp hp)
    obtain ⟨d, hp', hd⟩ := Nat.exists_prime_and_dvd (show p.1.gcd p.2 ≠ 1 from hc)
    obtain ⟨h1, h2⟩ := Nat.dvd_gcd_iff.mp hd
    have hmem : p ∈ f d := mem_filter.mpr ⟨hp, h1, h2⟩
    by_cases hD : d ≤ D
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le, hD⟩, hp'⟩, hmem⟩))
    have := Nat.le_of_dvd hi h1
    exact mem_union_right _ (mem_biUnion.mpr ⟨d, mem_Ioc.mpr ⟨by omega, by omega⟩, hmem⟩)
  have he (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
      (S.biUnion f).card ≤ ∑ d ∈ S, (FareyThin.members a b s t d).card := by
    refine card_biUnion_le.trans (le_of_eq ?_)
    exact sum_congr rfl fun d hd => h.scale (hS d hd)
  have h1 := he (FareyThin.primes D) fun _ hd => (mem_filter.mp hd).2.one_le
  have h2 := he (Ioc D n) fun _ hd => Nat.succ_le_of_lt (lt_of_le_of_lt D.zero_le (mem_Ioc.mp hd).1)
  have hcov : (FareyThin.members a b s t 1).card ≤ (FareyThin.primitive a b s t).card +
      (∑ d ∈ FareyThin.primes D, (FareyThin.members a b s t d).card) + tailDmin a b D nMax tMax :=
    (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))
      (h2.trans (window_tailDmin h ha hn ht))))
  have ha1 := FareyThin.members_card a b s t 1 h.step
  have hb1 : (∑ d ∈ FareyThin.primes D, (FareyThin.members a b s t d).card) +
      FareyThin.strike a b s D = FareyThin.strike a b t D := by
    unfold FareyThin.strike
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => FareyThin.members_card a b s t d h.step
  omega

/-! ## Section 4: Hoisted band verifier and slab chaining -/

def stripV2 (n s w : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (n - 1) ×ˢ Icc 1 (n - 1)).filter fun p =>
    p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1 * p.2 ∧ p.1 * p.2 < s + w

def claimV2 (n : ℕ) : Prop :=
  99 * n.totient ≤ 500 * (stripV2 n (T (n - 1)) n.totient).card

private lemma include_rowsV2 {n a b s t w : ℕ} (h : FareyThin.Window n a b s t) (ht : t = s + w) :
    FareyThin.primitive a b s t ⊆ stripV2 n s w := by
  rintro ⟨i, j⟩ hp
  obtain ⟨hmem, hcop⟩ := mem_filter.mp hp
  have hh : FareyThin.Outer a b s t i j := h.base.mp hmem
  obtain ⟨hi, hij, hj, _⟩ := h.points hh
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi, by omega⟩,
    mem_Icc.mpr ⟨by omega, by omega⟩⟩, hcop, hij, hh.2.2.1, ht ▸ hh.2.2.2.1⟩

def lightV2 (c n w : ℕ) : Bool :=
  Nat.ble (Nat.mul c (Nat.mul n n)) (Nat.mul (Nat.mul w w) w)

lemma lightV2_ok {c n w : ℕ} : lightV2 c n w = true ↔ c * n ^ 2 ≤ w ^ 3 := by
  simp only [lightV2, Nat.ble_eq]
  change c * (n * n) ≤ w * w * w ↔ c * n ^ 2 ≤ w ^ 3
  rw [pow_succ w 2, sq, sq]

def paidHoisted (ops : RecipOps) (st : ops.State) (tailVal s t w : ℕ) : Bool :=
  let cost := Nat.add (Nat.add (ops.evalPos st s) (ops.evalNeg st t)) tailVal
  let earned := Nat.add (ops.evalPos st t) (ops.evalNeg st s)
  Nat.ble (Nat.add (Nat.mul 99 w) (Nat.mul 500 cost)) (Nat.mul 500 earned)

def acceptHoisted (ops : RecipOps) (st : ops.State) (c a b D tailVal n s w : ℕ) : Bool :=
  let t := Nat.add s w
  lightV2 c n w || (ops.okBound st a b D s t && FareyThin.win n a b s t &&
    paidHoisted ops st tailVal s t w)

/-- Advance `k` consecutive orders starting after `n`, reusing hoisted `st` and `tailVal`. -/
def loopBand (ops : RecipOps) (st : ops.State) (c a b D tailVal n s : ℕ) : ℕ → ℕ × Bool
  | 0 => (s, true)
  | k + 1 =>
    let z := loopBand ops st c a b D tailVal n s k
    let q := Nat.add n (k + 1)
    let r := fastPhi q
    (Nat.add z.1 r, z.2 && acceptHoisted ops st c a b D tailVal q z.1 r)

/-- Single band check: computes `ops.prep a b D` and `tailDmin` ONCE for the whole band! -/
def checkBand (ops : RecipOps) (c a b D n s k t : ℕ) : Bool :=
  let aOk := Nat.ble 3000 a
  let st := ops.prep a b D
  let tailVal := tailDmin a b D (Nat.add n k) t
  let v := loopBand ops st c a b D tailVal n s k
  aOk && v.2 && Nat.beq v.1 t

def coversV2 (c l u : ℕ) : Prop :=
  ∀ n : ℕ, l < n → n ≤ u → n.totient ^ 3 < c * n ^ 2 → claimV2 n

lemma coversV2.join {c l m u : ℕ} (h : coversV2 c l m) (g : coversV2 c m u) :
    coversV2 c l u := by
  intro n hn hu hc
  by_cases hm : n ≤ m
  · exact h n hn hm hc
  · exact g n (by omega) hu hc

lemma coversV2.mono {c d l u : ℕ} (h : coversV2 c l u) (hd : d ≤ c) : coversV2 d l u :=
  fun n hn hu hc => h n hn hu (hc.trans_le (Nat.mul_le_mul_right _ hd))

def reachedV2 (c l n t : ℕ) : Prop := T n = t ∧ coversV2 c l n

lemma initV2 {n s : ℕ} (c : ℕ) (h : T n = s) : reachedV2 c n n s :=
  ⟨h, fun _ hl hu => False.elim (hl.not_ge hu)⟩

private lemma loopBand_fst (ops : RecipOps) (st : ops.State) (c a b D tailVal n s k : ℕ) :
    (loopBand ops st c a b D tailVal n s k).1 = s + advanceFastT n k := by
  induction k with
  | zero => simp [loopBand, advanceFastT]
  | succ k ih =>
    simp only [loopBand, advanceFastT]
    change (loopBand ops st c a b D tailVal n s k).1 + fastPhi (n + (k + 1)) =
      s + (advanceFastT n k + fastPhi (n + (k + 1)))
    rw [ih, add_assoc]

private lemma loopBand_fst_mono (ops : RecipOps) (st : ops.State) (c a b D tailVal n s : ℕ)
    {j k : ℕ} (hjk : j ≤ k) :
    (loopBand ops st c a b D tailVal n s j).1 ≤ (loopBand ops st c a b D tailVal n s k).1 := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [loopBand]
    exact ih.trans (Nat.le_add_right _ _)

private lemma paidHoisted_ok {ops : RecipOps} (hsound : RecipSound ops)
    {a b D n s t w nMax tMax : ℕ}
    (ha : 3000 ≤ a) (hn : n ≤ nMax) (htmax : t ≤ tMax)
    (hok : ops.okBound (ops.prep a b D) a b D s t = true)
    (hw : FareyThin.win n a b s t = true) (he : t = s + w)
    (hp : paidHoisted ops (ops.prep a b D) (tailDmin a b D nMax tMax) s t w = true) :
    99 * w ≤ 500 * (stripV2 n s w).card := by
  simp only [paidHoisted, Nat.ble_eq] at hp
  change 99 * w + 500 * (ops.evalPos (ops.prep a b D) s + ops.evalNeg (ops.prep a b D) t +
    tailDmin a b D nMax tMax) ≤
    500 * (ops.evalPos (ops.prep a b D) t + ops.evalNeg (ops.prep a b D) s) at hp
  rw [hsound.pos_s hok, hsound.pos_t hok, hsound.neg_s hok, hsound.neg_t hok] at hp
  have hwin := FareyThin.win_ok hw
  have hcard := card_le_card (include_rowsV2 hwin he)
  have hsieve := window_sieveTight (D := D) hwin ha hn htmax
  omega

/-- Extend a verified `reachedV2` chain across `k` orders using any sound `RecipOps`! -/
theorem extendBand {ops : RecipOps} (hsound : RecipSound ops)
    {c l n s t : ℕ} (a b D k : ℕ)
    (h : reachedV2 c l n s)
    (hv : checkBand ops c a b D n s k t = true) :
    reachedV2 c l (n + k) t := by
  unfold checkBand at hv
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, FareyThin.nAdd] at hv
  obtain ⟨⟨ha, hloop⟩, hend⟩ := hv
  have hfst : ∀ j ≤ k, T (n + j) = (loopBand ops (ops.prep a b D) c a b D (tailDmin a b D (n + k) t) n s j).1 := by
    intro j _
    rw [loopBand_fst, ← h.1, advanceFastT_eq]
  have hstep : ∀ j ≤ k,
      (loopBand ops (ops.prep a b D) c a b D (tailDmin a b D (n + k) t) n s j).2 = true →
      coversV2 c l (n + j) := by
    intro j
    induction j with
    | zero => intro _ _; simpa using h.2
    | succ j ih =>
      intro hjk hok
      simp only [loopBand, Bool.and_eq_true] at hok
      have hprev := ih (by omega) hok.1
      intro q hl hq hcut
      by_cases hqeq : q = n + (j + 1)
      · subst hqeq
        have hacc := hok.2
        unfold acceptHoisted at hacc
        simp only [Bool.or_eq_true, lightV2_ok, Bool.and_eq_true] at hacc
        change _ ∨ _ at hacc
        rw [fastPhi_eq] at hacc
        have hnot : ¬ (c * (n + (j + 1)) ^ 2 ≤ (n + (j + 1)).totient ^ 3) := not_le.mpr hcut
        rcases hacc with hlt | ⟨⟨hbnd, hwin⟩, hpaid⟩
        · exact absurd hlt hnot
        · have hTprev : T (n + (j + 1) - 1) =
              (loopBand ops (ops.prep a b D) c a b D (tailDmin a b D (n + k) t) n s j).1 := by
            rw [show n + (j + 1) - 1 = n + j by omega]
            exact hfst j (by omega)
          have ht_le : (loopBand ops (ops.prep a b D) c a b D (tailDmin a b D (n + k) t) n s j).1 +
              (n + (j + 1)).totient ≤ t := by
            have hle := loopBand_fst_mono ops (ops.prep a b D) c a b D (tailDmin a b D (n + k) t) n s hjk
            simp only [loopBand, FareyThin.nAdd] at hle
            rw [fastPhi_eq] at hle
            exact hle.trans (le_of_eq hend)
          unfold claimV2
          rw [hTprev]
          exact paidHoisted_ok hsound ha (by omega) ht_le hbnd hwin rfl hpaid
      · exact hprev q hl (by omega) hcut
  refine ⟨?_, hstep k le_rfl hloop⟩
  rw [hfst k le_rfl, hend]

/-- Pure `T`-advancing step (no strip checks) when a band has no thin orders below cutoff. -/
def checkEmptyBand (c n s k t : ℕ) : Bool :=
  let rec go : ℕ → ℕ × Bool
    | 0 => (s, true)
    | j + 1 =>
      let z := go j
      let q := Nat.add n (j + 1)
      let r := fastPhi q
      (Nat.add z.1 r, z.2 && lightV2 c q r)
  let v := go k
  v.2 && Nat.beq v.1 t

theorem extendEmptyBand {c l n s t : ℕ} (k : ℕ)
    (h : reachedV2 c l n s) (hv : checkEmptyBand c n s k t = true) :
    reachedV2 c l (n + k) t := by
  unfold checkEmptyBand at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  obtain ⟨hloop, hend⟩ := hv
  have hrec : ∀ j,
      (checkEmptyBand.go c n s j).2 = true →
      T (n + j) = (checkEmptyBand.go c n s j).1 ∧ coversV2 c l (n + j) := by
    intro j
    induction j with
    | zero =>
      intro _; simp [checkEmptyBand.go, h.1, h.2]
    | succ j ih =>
      intro hok
      simp only [checkEmptyBand.go, Bool.and_eq_true, lightV2_ok] at hok ⊢
      obtain ⟨hT, hcov⟩ := ih hok.1
      refine ⟨?_, ?_⟩
      · change T (n + (j + 1)) = (checkEmptyBand.go c n s j).1 + fastPhi (n + (j + 1))
        rw [← hT, fastPhi_eq, show n + (j + 1) = (n + j) + 1 by omega, T_succ]
      · intro q hl hq hcut
        by_cases hqeq : q = n + (j + 1)
        · subst hqeq
          rw [fastPhi_eq] at hok
          exact absurd hok.2 (not_le.mpr hcut)
        · exact hcov q hl (by omega) hcut
  obtain ⟨hTk, hcovk⟩ := hrec k hloop
  exact ⟨hTk.trans hend, hcovk⟩

end FareyThinV2

end FastStripMod

section ReciprocalMod

/-!
For a positive denominator r and u < 2^45 we may replace division by r
with multiplication by any x satisfying 2^160 ≤ r*x ≤ 2^160+2^115,
then take the high bits. Two constructions below give such x.

* We can multiply two 80-bit reciprocal approximations for small factors.
* For many successive denominators d*(m-2*j), use the same polynomial
  in j. A check at the end of the block bounds the error for every j.
  Its coefficients and the error checks use natural numbers throughout.
-/

namespace FareyThin.Reciprocal

def Approx (r x : ℕ) : Prop := 2^160 ≤ r*x ∧ r*x ≤ 2^160 + 2^115

theorem quotient {u r x : ℕ} (hr : 0 < r) (hu : u < 2^45) (hx : Approx r x) :
    u*x / 2^160 = u/r := by
  apply Nat.div_eq_of_lt_le
  · have h₀ := Nat.mul_le_mul_right (2^160) (Nat.div_mul_le_self u r)
    have h₁ := Nat.mul_le_mul_left u hx.1
    apply (Nat.mul_le_mul_left_iff hr).mp
    nlinarith only [h₀, h₁]
  · have h₀ : u * 2^115 < 2^160 := by omega
    have h₁ := Nat.mul_le_mul_left u hx.2
    have h₂ : u+1 ≤ (u/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
    have h₃ := Nat.mul_le_mul_right (2^160) h₂
    apply (Nat.mul_lt_mul_left hr).mp
    nlinarith only [h₁, h₃, h₀]

def tiny (i : ℕ) := Nat.add (Nat.div 1208925819614629174706175 i) 1

lemma tiny_bounds {i : ℕ} (hi : 0 < i) (hi' : i ≤ 2^32) :
    2^80 ≤ i * tiny i ∧ i * tiny i ≤ 2^80 + 2^32 := by
  change 2^80 ≤ i * ((2^80-1)/i+1) ∧ i * ((2^80-1)/i+1) ≤ 2^80 + 2^32
  rw [mul_add, mul_one]
  have := Nat.mod_add_div (2^80-1) i
  have := Nat.mod_lt (2^80-1) hi
  omega

lemma tiny_lt {i : ℕ} (_hi : 0 < i) : tiny i < 2^192 := by
  change (2^80-1)/i+1 < 2^192
  have := Nat.div_le_self (2^80-1) i
  omega

theorem scaled_ok {d i : ℕ} (hd : 0 < d) (hd' : d ≤ 2^32) (hi : 0 < i) (hi' : i ≤ 2^32) :
    Approx (d*i) (tiny d * tiny i) := by
  obtain ⟨dl, du⟩ := tiny_bounds hd hd'
  obtain ⟨il, iu⟩ := tiny_bounds hi hi'
  unfold Approx
  rw [mul_mul_mul_comm d i]
  have hl := Nat.mul_le_mul dl il
  exact ⟨hl, (Nat.mul_le_mul du iu).trans (by decide)⟩

def scalar (M c : ℕ) : ℕ → ℕ
 | 0 => c
 | k+1 => Nat.add (Nat.div (Nat.mul 2 (scalar M c k)) M) 1

def firstTerm (dd M : ℕ) :=
  Nat.add (Nat.div (Nat.add (Nat.shiftLeft 1 160) (Nat.shiftLeft 1 113)) (Nat.mul dd M)) 1

def good (dd M w k : ℕ) :=
  let c := firstTerm dd M
  Nat.ble (Nat.mul (Nat.mul (Nat.mul 2 dd) (scalar M c (Nat.sub k 1))) (Nat.pow w k)) (Nat.shiftLeft 1 113) &&
  Nat.ble (Nat.mul (Nat.mul (Nat.mul dd M) k) (Nat.pow w (Nat.sub k 1))) (Nat.shiftLeft 1 114)

def poly (M c j : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => poly M c j k + scalar M c k * j^k

-- Adding the omitted term makes the difference of two partial sums simple.
def adjusted (M c j k : ℕ) :=
  (M - 2*j)*poly M c j (k+1) + 2*scalar M c k*j^(k+1)

lemma rounded {M : ℕ} (hM : 0 < M) (x : ℕ) :
    x ≤ M*(x/M+1) ∧ M*(x/M+1) ≤ x + M := by
  rw [mul_add, mul_one]
  have := Nat.mod_add_div x M
  have := Nat.mod_lt x hM
  omega

lemma adjusted_zero {M j : ℕ} (h : 2*j ≤ M) (c : ℕ) : adjusted M c j 0 = M*c := by
  simp only [adjusted, poly, pow_zero, pow_one, scalar, mul_one, zero_add]
  calc
    _ = (M - 2*j + 2*j)*c := by ring
    _ = M*c := by rw [Nat.sub_add_cancel h]

lemma adjusted_step {M j : ℕ} (h : 2*j < M) (k c : ℕ) :
    adjusted M c j k ≤ adjusted M c j (k+1) ∧
    adjusted M c j (k+1) ≤ adjusted M c j k + M*j^(k+1) := by
  have ht : adjusted M c j (k+1) + (2*scalar M c k)*j^(k+1) =
      adjusted M c j k + (M*scalar M c (k+1))*j^(k+1) := by
    unfold adjusted
    rw [poly, pow_succ j (k+1)]
    conv => rhs; arg 2; arg 1; arg 1; rw [← Nat.sub_add_cancel h.le]
    ring
  have hs : 2*scalar M c k ≤ M*scalar M c (k+1) ∧
      M*scalar M c (k+1) ≤ 2*scalar M c k + M :=
    rounded (by omega : 0 < M) (2*scalar M c k)
  have hl := Nat.mul_le_mul_right (j^(k+1)) hs.1
  have hu := Nat.mul_le_mul_right (j^(k+1)) hs.2
  rw [add_mul] at hu
  omega

lemma adjusted_bounds {M j : ℕ} (h : 2*j < M) (k c : ℕ) :
    M*c ≤ adjusted M c j k ∧ adjusted M c j k ≤ M*c + M*k*j^k := by
  induction k with
  | zero => simp [adjusted_zero h.le]
  | succ k ih =>
    obtain ⟨lo, hi⟩ := adjusted_step h k c
    refine ⟨ih.1.trans lo, ?_⟩
    have hx : M*k*j^k ≤ M*k*j^(k+1) := by
      by_cases hj : j = 0
      · subst j
        cases k <;> simp
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show M*(k+1)*j^(k+1) = M*k*j^(k+1)+M*j^(k+1) by ring]
    omega

theorem poly_ok {dd M w j p : ℕ} (hd : 0 < dd) (hm : 2*j < M)
    (hj : j < w) (hp : 0 < p) (hg : good dd M w p = true) :
    Approx (dd*(M-2*j)) (poly M (firstTerm dd M) j p) := by
  cases p with
  | zero => omega
  | succ k =>
    let c := firstTerm dd M
    simp only [good, Bool.and_eq_true, Nat.ble_eq] at hg
    have h₁ : 2*dd*scalar M c k*w^(k+1) ≤ 2^113 :=
      hg.1
    have h₂ : dd*M*(k+1)*w^k ≤ 2^114 :=
      hg.2
    have h₃ : 2*dd*scalar M c k*j^(k+1) ≤ 2^113 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj.le (k+1))).trans h₁
    have h₄ : 2^160+2^113 ≤ dd*M*c ∧ dd*M*c ≤ 2^160+2^113+dd*M :=
      rounded (Nat.mul_pos hd (by omega : 0 < M)) (2^160+2^113)
    obtain ⟨ha,hb⟩ := adjusted_bounds hm k c
    have ha' := h₄.1.trans (show dd*M*c ≤ dd*adjusted M c j k by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha)
    have hw : dd*M + dd*M*k*j^k ≤ dd*M*(k+1)*w^k := by
      have hw₁ : dd*M ≤ dd*M*w^k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      have hw₂ := Nat.mul_le_mul_left (dd*M*k) (Nat.pow_le_pow_left hj.le k)
      rw [show dd*M*(k+1)*w^k = dd*M*w^k + dd*M*k*w^k by ring]
      omega
    have hb' : dd*adjusted M c j k ≤ 2^160+2^113+2^114 := by
      have h := Nat.mul_le_mul_left dd hb
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc] at h
      omega
    have he : dd*adjusted M c j k =
        dd*(M-2*j)*poly M c j (k+1) + 2*dd*scalar M c k*j^(k+1) := by
      unfold adjusted
      ring
    change 2^160 ≤ dd*(M-2*j)*poly M c j (k+1) ∧
      dd*(M-2*j)*poly M c j (k+1) ≤ 2^160+2^115
    omega

end FareyThin.Reciprocal

end ReciprocalMod

section PackedRowsMod

/-! Algebra of 192-bit words. Our packing function is linear even before
imposing a bound on digits. Taking a slice requires that separate bound. -/

namespace FareyThin.Reciprocal

def pack (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => pack f k + f k * (2^192)^k

theorem pack_zero (n : ℕ) : pack (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [pack, ih]

theorem pack_add (f g : ℕ → ℕ) (n : ℕ) :
    pack f n + pack g n = pack (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pack, pack, pack, ← ih]; ring

theorem pack_scale (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * pack f n = pack (fun i => c * f i) n := by
  induction n with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, pack, ← ih]; ring

theorem pack_join (f : ℕ → ℕ) (a b : ℕ) :
    pack f (a + b) = pack f a + pack (fun i => f (a+i)) b * (2^192)^a := by
  induction b with
  | zero => simp [pack]
  | succ b ih =>
    rw [← add_assoc, pack, ih, pack, pow_add]
    ring

theorem pack_low (f : ℕ → ℕ) (k : ℕ) :
    pack f (k+1) = f 0 + 2^192 * pack (fun i => f (i+1)) k := by
  rw [add_comm, pack_join]
  simp [pack, Nat.add_comm 1, mul_comm]

lemma pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^192) :
    pack f n < (2^192)^n := by
  induction n with
  | zero => simp [pack]
  | succ k ih =>
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ := Nat.mul_le_mul_right ((2^192)^k) (show f k + 1 ≤ 2^192 from h k (by omega))
    rw [pack, pow_succ' (2^192 : ℕ) k]
    rw [add_mul, one_mul] at h₁
    omega

lemma pack_mod {f : ℕ → ℕ} {w n : ℕ} (hw : w ≤ n) (h : ∀ i < w, f i < 2^192) :
    pack f n % (2^192)^w = pack f w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [pack_join, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (pack_lt h)]

lemma nShift (a n : ℕ) : Nat.shiftLeft a (Nat.mul 192 n) = a * (2^192)^n := by
  change a <<< (192*n) = _
  rw [Nat.shiftLeft_eq, pow_mul]

def basis (p : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (basis p k) (Nat.shiftLeft (Nat.pow k p) (Nat.mul 192 k))

def monomial (w : ℕ) : ℕ → ℕ
 | 0 => Nat.mod (basis 0 512) (Nat.shiftLeft 1 (Nat.mul 192 w))
 | j+1 => Nat.mod (basis (Nat.succ j) 512) (Nat.shiftLeft 1 (Nat.mul 192 w))

def expansion (M w c : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (expansion M w c k) (Nat.mul (scalar M c k) (monomial w k))

lemma basis_eq (p n : ℕ) : basis p n = pack (fun j => j^p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [basis, nShift, ih, pack]
    rfl

lemma monomial_eq {p w : ℕ} (hp : p < 12) (hw : w ≤ 512) :
    monomial w p = pack (fun j => j^p) w := by
  have he : monomial w p = (basis p 512) % (1 <<< (192*w)) := by cases p <;> rfl
  rw [he, Nat.shiftLeft_eq, one_mul, pow_mul, basis_eq]
  refine pack_mod hw (fun i hi => ?_)
  exact (Nat.pow_le_pow_left (show i ≤ 512 by omega) p).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 512) (show p ≤ 12 by omega)).trans_lt (by decide))

theorem expansion_eq {p w : ℕ} (M c : ℕ) (hp : p ≤ 12) (hw : w ≤ 512) :
    expansion M w c p = pack (fun j => poly M c j p) w := by
  induction p with
  | zero => simp [expansion, poly, pack_zero]
  | succ p ih =>
    rw [expansion, ih (by omega), monomial_eq (by omega) hw]
    change _ + scalar M c p * pack (fun j => j^p) w = _
    rw [pack_scale, pack_add]
    rfl

def shortLine (a : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (shortLine a k)
   (Nat.shiftLeft (tiny (Nat.add (Nat.mul 2 (Nat.add a k)) 1)) (Nat.mul 192 k))

def shortSplit (a w : ℕ) : ℕ → ℕ
 | 0 => shortLine a w
 | k+1 =>
   bif Nat.ble w 32 then shortLine a w else
   let m := Nat.shiftRight w 1
   Nat.add (shortSplit a m k) (Nat.shiftLeft (shortSplit (Nat.add a m) (Nat.sub w m) k)
     (Nat.mul 192 m))

def shared (b : ℕ) := shortSplit 0 (Nat.div (Nat.add (Nat.div b 17) 1) 2) 20

def slice (x a b : ℕ) :=
   Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul 192 b)) 1)) (Nat.mul 192 a)

lemma shortLine_eq (a n : ℕ) :
    shortLine a n = pack (fun j => tiny (2*(a+j)+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shortLine, nShift, ih, pack]
    rfl

lemma shortSplit_eq (a w k : ℕ) :
    shortSplit a w k = pack (fun j => tiny (2*(a+j)+1)) w := by
  induction k generalizing a w with
  | zero => exact shortLine_eq a w
  | succ k ih =>
    rw [shortSplit, Bool.cond_eq_ite]
    split
    · exact shortLine_eq a w
    dsimp only
    rw [nShift, ih, ih]
    let m := w >>> 1
    have hm : m ≤ w := by
      unfold m
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    change pack (fun j => tiny (2*(a+j)+1)) m +
      pack (fun j => tiny (2*(a+m+j)+1)) (w-m) * (2^192)^m = _
    have ht := pack_join (fun j => tiny (2*(a+j)+1)) m (w-m)
    rw [Nat.add_sub_of_le hm] at ht
    simpa only [add_assoc] using ht.symm

lemma slice_eq {f : ℕ → ℕ} {a b n : ℕ} (hle : a ≤ b) (hbn : b ≤ n)
    (h : ∀ i, f i < 2^192) :
    slice (pack f n) a b = pack (fun j => f (a+j)) (b-a) := by
  change (pack f n &&& ((1 : ℕ) <<< (192*b) - 1)) >>> (192*a) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    pow_mul, pow_mul, pack_mod hbn (fun i _ => h i)]
  have he := pack_join f a (b-a)
  rw [Nat.add_sub_of_le hle] at he
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (pack_lt (fun i _ => h i)), zero_add]

theorem scaled_eq {b d a v : ℕ} (hd : 17 ≤ d) (hv : v = (b/d+1)/2) (ha : a ≤ v) :
    tiny (d*d) * slice (shared b) a v =
      pack (fun i => tiny (d*d) * tiny (2*(a+i)+1)) (v-a) := by
  have hvb : v ≤ (b/17+1)/2 :=
    hv ▸ Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_left hd (by decide)) _)
  change tiny (d*d) * slice (shortSplit 0 ((b/17+1)/2) 20) a v = _
  rw [shortSplit_eq, slice_eq ha hvb (fun i => tiny_lt (by omega)), pack_scale]
  simp only [zero_add]

end FareyThin.Reciprocal

end PackedRowsMod

section PackedQuotientsMod

/-!
Adapt the extraction proof of Thin/Engine.lean to 192-bit words. Each
multiplier y is accompanied by the equality u*y / 2^160 = v for its
intended quotient v < 2^32. Thus a single product computes all quotients.
Mask first so the only further arithmetic is on the reduced 64-bit sum.
-/

open Finset
namespace FareyThin.Reciprocal

private def mask (n : ℕ) := (2^(192*n)-1)/6277101735386680763835789423207666416102355444464034512895 * 4294967295

private lemma mask_step (n : ℕ) : mask (n+1) = 4294967295 + 6277101735386680763835789423207666416102355444464034512896 * mask n := by
  unfold mask
  have pos : 1 ≤ (2:ℕ)^(192*n) := Nat.one_le_pow _ 2 (by decide)
  rw [mul_add 192 n 1, mul_one, pow_add]
  have h : 2^(192*n)*2^192-1 = 2^(192*n)-1 + 6277101735386680763835789423207666416102355444464034512895 * 2^(192*n) := by
    omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 6277101735386680763835789423207666416102355444464034512895)]
  have he (k : ℕ) : 2^(192*k) = 6277101735386680763835789423207666416102355444464034512895 * ((2^(192*k)-1)/6277101735386680763835789423207666416102355444464034512895)+1 := by
    have hm : 2^(192*k) % 6277101735386680763835789423207666416102355444464034512895 = 1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [mul_add 192 k 1, mul_one, pow_add, Nat.mul_mod, ih]
        decide
    have := Nat.mod_add_div (2^(192*k)-1) 6277101735386680763835789423207666416102355444464034512895
    have := Nat.mod_add_div (2^(192*k)) 6277101735386680763835789423207666416102355444464034512895
    omega
  have := he n
  omega

private lemma band (a k : ℕ) :
    (a &&& mask (k+1)) = a%4294967296 + 6277101735386680763835789423207666416102355444464034512896 * ((a/6277101735386680763835789423207666416102355444464034512896) &&& mask k) := by
  have hd : (a &&& mask (k+1)) / 6277101735386680763835789423207666416102355444464034512896 =
      (a/6277101735386680763835789423207666416102355444464034512896) &&& mask k := by
    change (a &&& mask (k+1)) / 2^192 = (a/2^192) &&& mask k
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mask_step]
    have h : (4294967295 + 6277101735386680763835789423207666416102355444464034512896 * mask k) / 2^192 = mask k := by omega
    rw [h]
  have hl : (a &&& mask (k+1)) % 6277101735386680763835789423207666416102355444464034512896 = a%4294967296 := by
    change (a &&& mask (k+1)) % 2^192 = a % 4294967296
    rw [Nat.and_mod_two_pow, mask_step]
    have h : (4294967295 + 6277101735386680763835789423207666416102355444464034512896 * mask k) % 2^192 = 2^32-1 := by omega
    rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd a (by decide : 2^32 ∣ 2^192)]
    rfl
  have := Nat.mod_add_div (a &&& mask (k+1)) 6277101735386680763835789423207666416102355444464034512896
  omega


inductive Enc (u : ℕ) : ℕ → ℕ → ℕ → Prop
 | nil : Enc u 0 0 0
 | cons {x l s y v : ℕ} (ht : Enc u x l s) (he : u*y / 2^160 = v) (hv : v < 2^32) :
    Enc u (y + 2^192*x) (l+1) (v+s)

variable {u x l s y k t : ℕ}

lemma Enc.join (h : Enc u x l s) (g : Enc u y k t) :
    Enc u (x+y*(2^192)^l) (l+k) (s+t) := by
  induction h with
  | nil => simpa only [pow_zero,mul_one,zero_add] using g
  | @cons x l s z v _ he hv ih =>
    rw [show z+2^192*x+y*(2^192)^(l+1) = z+2^192*(x+y*(2^192)^l) by
        rw [pow_succ (2^192 : ℕ) l]; ring,
      show l+1+k = l+k+1 by omega,add_assoc v]
    exact .cons ih he hv

lemma enc_pack {f g : ℕ → ℕ} {n : ℕ} (he : ∀ i < n, u*f i / 2^160 = g i)
    (hv : ∀ i < n, g i < 2^32) : Enc u (pack f n) n (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [pack] using Enc.nil (u:=u)
  | succ n ih =>
    have h₀ := ih (fun i hi => he i (by omega)) (fun i hi => hv i (by omega))
    have h₁ : Enc u (f n) 1 (g n) := by
      simpa using Enc.cons (Enc.nil (u:=u)) (he n (by omega)) (hv n (by omega))
    rw [pack, sum_range_succ]
    exact h₀.join h₁

private def extract (u x l : ℕ) := ((u*x / 2^160) &&& mask l)
private lemma extract_next {y v : ℕ} (he : u*y / 2^160 = v) (hv : v < 2^32) (x l : ℕ) :
    extract u (y + 2^192*x) (l+1) = v + 2^192 * extract u x l := by
  have e : u * (y + 2^192*x) / 2^160 = v + 4294967296 * (u*x) := by
    rw [mul_add, show u * (2^192*x) = 2^160 * (4294967296 * (u*x)) by ring,
      Nat.add_mul_div_left _ _ (by decide), he]
  unfold extract
  rw [band,e]
  have h₁ : (v + 4294967296 * (u*x)) % 4294967296 = v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show v < 4294967296 from hv)]
  have h₂ : (v + 4294967296 * (u*x)) / 6277101735386680763835789423207666416102355444464034512896 =
      u*x / 2^160 := by omega
  rw [h₁,h₂]
  rfl

private lemma Enc.bounded (h : Enc u x l s) : s ≤ l*4294967295 := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => omega

private lemma unpacked (h : Enc u x l s) (hl : l ≤ 4294967296) :
    extract u x l % 18446744073709551615 = s := by
  induction h with
  | nil => simp [extract,mask]
  | @cons x l s y v ht he hv ih =>
    have := ht.bounded
    rw [extract_next he hv, Nat.add_mod, Nat.mul_mod,
      show 2^192 % (18446744073709551615 : ℕ) = 1 by decide, one_mul, Nat.mod_mod,
      ih (by omega), Nat.mod_eq_of_lt (by omega : v < 18446744073709551615),
      Nat.mod_eq_of_lt (by omega)]

def blanks (l : ℕ) :=
  Nat.mul 4294967295 (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 192 l)) 1)
    6277101735386680763835789423207666416102355444464034512895)

def highMask (l : ℕ) := Nat.shiftLeft (blanks l) 160

def readHigh (u x m : ℕ) :=
  Nat.mod (Nat.mul 4294967296 (Nat.mod (Nat.land (Nat.mul u x) m) 18446744073709551615))
    18446744073709551615

private lemma mask_high (x m : ℕ) :
    x &&& (m <<< 160) = ((x >>> 160) &&& m) <<< 160 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : 160 ≤ i
  · simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h, Nat.add_sub_of_le h]
  · simp [Nat.testBit_shiftLeft, h]

lemma Enc.read (h : Enc u x l s) (hl : l ≤ 4294967296) :
    readHigh u x (highMask l) = s := by
  have hm : blanks l = mask l := by
    change 4294967295 * (((1:ℕ) <<< (192*l))-1 |>
      (· / 6277101735386680763835789423207666416102355444464034512895)) = mask l
    simp only [mask,Nat.shiftLeft_eq,one_mul,mul_comm 4294967295]
  change (4294967296 * (((u*x) &&& (blanks l <<< 160)) % 18446744073709551615)) %
     18446744073709551615 = s
  rw [hm, mask_high, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_mod_mod]
  change (4294967296 * (extract u x l * 2^160)) % 18446744073709551615 = s
  rw [show 4294967296 * (extract u x l * 2^160) = 2^192 * extract u x l by ring,
    Nat.mul_mod, show 2^192 % (18446744073709551615 : ℕ) = 1 by decide,
    one_mul, Nat.mod_mod]
  exact unpacked h hl

end FareyThin.Reciprocal

end PackedQuotientsMod

section AcceleratedMod

/-!
Pack the odd rows of a strip. Large consecutive groups use the same
polynomial. For the shorter runs at primes d ≥ 17, extract a subinterval
of a common table and multiply the whole subinterval by a scalar.
-/

open Finset
namespace FareyThin.Reciprocal

structure Valid (u dd i : ℕ) : Prop where
  pos : 0 < 2*i - 1
  small : 2*i - 1 ≤ 2^32
  bound : u / (dd * (2*i - 1)) < 2^32

def directDigit (r : ℕ) := Nat.add (Nat.div (Nat.sub (Nat.shiftLeft 1 160) 1) r) 1

def straight (dd a : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (Nat.shiftLeft (straight dd a k) 192)
    (directDigit (Nat.mul dd (Nat.sub (Nat.mul 2 (Nat.add a (k+1))) 1)))

def accelerated (dd a w : ℕ) : ℕ → ℕ
 | 0 => straight dd a w
 | k+1 =>
   bif Nat.ble w 28 then straight dd a w else
   let M := Nat.sub (Nat.mul 2 (Nat.add a w)) 1
   let p := bif Nat.ble (Nat.mul 128 w) M then 8 else 12
   bif Nat.ble w 512 && Nat.ble (Nat.mul 32 w) M && good dd M w p then
      expansion M w (firstTerm dd M) p
   else
      let l := Nat.shiftRight w 1
      Nat.add (accelerated dd a l k) (Nat.shiftLeft (accelerated dd (Nat.add a l) (Nat.sub w l) k)
         (Nat.mul 192 l))

def scaled (b d dd i j : ℕ) : ℕ × ℕ :=
   bif Nat.ble 17 d then
     (Nat.mul (tiny dd) (slice (shared b) i j), Nat.sub j i)
   else (accelerated dd i (Nat.sub j i) 20, Nat.sub j i)

lemma directDigit_ok {r : ℕ} (hr : 0 < r) (hr' : r ≤ 2^115) : Approx r (directDigit r) := by
  change 2^160 ≤ r * ((2^160-1)/r+1) ∧ r * ((2^160-1)/r+1) ≤ 2^160 + 2^115
  rw [mul_add,mul_one]
  have := Nat.mod_add_div (2^160-1) r
  have := Nat.mod_lt (2^160-1) hr
  omega

variable {u dd a : ℕ}

lemma straight_ok (hd : 0 < dd) (hd' : dd ≤ 2^32) (hu : u < 2^45) (w : ℕ)
    (h : ∀ i ∈ Ioc a (a+w), Valid u dd i) :
    Enc u (straight dd a w) w (∑ i ∈ Ioc a (a+w), u/(dd*(2*i-1))) := by
  induction w with
  | zero => simpa [straight] using Enc.nil (u:=u)
  | succ k ih =>
    have hv := h (a+k+1) (by simp [mem_Ioc])
    have hr := Nat.mul_pos hd hv.pos
    have hr' := (Nat.mul_le_mul hd' hv.small).trans (show (2:ℕ)^32*2^32 ≤ 2^115 by decide)
    have ht := ih (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
    have hc := Enc.cons ht (quotient hr hu (directDigit_ok hr hr')) hv.bound
    rw [← add_assoc, sum_Ioc_succ_top (by omega), add_comm (∑ i ∈ Ioc a (a+k), _)]
    change Enc u ((straight dd a k <<< 192) + directDigit (dd*(2*(a+k+1)-1))) _ _
    rw [Nat.shiftLeft_eq, mul_comm, add_comm]
    exact hc

lemma expansion_ok {w p : ℕ} (hd : 0 < dd) (hu : u < 2^45) (hw : w ≤ 512)
    (hp : 0 < p) (hp' : p ≤ 12) (hg : good dd (2*(a+w)-1) w p = true)
    (h : ∀ i ∈ Ioc a (a+w), Valid u dd i) :
    let M := 2*(a+w)-1
    Enc u (expansion M w (firstTerm dd M) p) w (∑ i ∈ Ioc a (a+w), u/(dd*(2*i-1))) := by
  intro M
  have hv : ∀ j < w, Valid u dd (a+w-j) := fun j hj => h _ (by rw [mem_Ioc]; omega)
  have he : (∑ j ∈ range w, u/(dd*(2*(a+w-j)-1))) =
      ∑ i ∈ Ioc a (a+w), u/(dd*(2*i-1)) := by
    refine sum_bij' (fun j _ => a+w-j) (fun i _ => a+w-i) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ioc, mem_range] at *; omega
    · intro i hi; simp only [mem_Ioc, mem_range] at *; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro i hi; simp only [mem_Ioc] at hi; omega
    · intro j hj; rfl
  rw [← he, expansion_eq M (firstTerm dd M) hp' hw]
  refine enc_pack ?_ (fun j hj => (hv j hj).bound)
  intro j hj
  have hm : 2*j < M := by unfold M; omega
  have he' : 2*(a+w-j)-1 = M - 2*j := by unfold M; omega
  rw [he']
  exact quotient (Nat.mul_pos hd (by omega)) hu (poly_ok hd hm hj hp hg)

private lemma addN (i j : ℕ) : Nat.add i j = i+j := rfl
private lemma subN (i j : ℕ) : Nat.sub i j = i-j := rfl
private lemma mulN (i j : ℕ) : Nat.mul i j = i*j := rfl
private lemma shrN (i j : ℕ) : Nat.shiftRight i j = i >>> j := rfl

theorem accelerated_ok (hd : 0 < dd) (hd' : dd ≤ 2^32) (hu : u < 2^45) (w k : ℕ)
    (h : ∀ i ∈ Ioc a (a+w), Valid u dd i) :
    Enc u (accelerated dd a w k) w (∑ i ∈ Ioc a (a+w), u/(dd*(2*i-1))) := by
  induction k generalizing w a with
  | zero => exact straight_ok hd hd' hu w h
  | succ k ih =>
    rw [accelerated, Bool.cond_eq_ite]
    split
    · exact straight_ok hd hd' hu w h
    dsimp only
    rw [Bool.cond_eq_ite]
    split
    next ht =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at ht
      apply expansion_ok hd hu ht.1.1 _ _ ht.2 h
      · rw [Bool.cond_eq_ite]; split <;> decide
      · rw [Bool.cond_eq_ite]; split <;> decide
    simp only [nShift, addN, subN, shrN]
    let m := w >>> 1
    have hm : m ≤ w := by
      unfold m
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    have h₀ := ih (a:=a) m (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
    have h₁ := ih (a:=a+m) (w-m) (fun i hi => h i (by simp only [mem_Ioc] at *; omega))
    have hh := h₀.join h₁
    rw [show a + m + (w - m) = a + w by omega,
      sum_Ioc_consecutive _ (by omega) (by omega), Nat.add_sub_of_le hm] at hh
    exact hh

theorem scaled_ok_rows {b d i j : ℕ} (hd : 0 < d) (hd' : d*d ≤ 2^32)
    (hu : u < 2^45) (hj : j = (b/d+1)/2) (hi : i ≤ j)
    (h : ∀ k ∈ Ioc i j, Valid u (d*d) k) :
    Enc u (scaled b d (d*d) i j).1 (scaled b d (d*d) i j).2
      (∑ k ∈ Ioc i j, u/(d*d*(2*k-1))) := by
  have hp := Nat.mul_pos hd hd
  simp only [scaled, Bool.cond_eq_ite, Nat.ble_eq, mulN, subN]
  split
  next hd17 =>
    dsimp only
    rw [scaled_eq hd17 hj hi]
    have he : (∑ k ∈ range (j-i), u/(d*d*(2*(i+k)+1))) =
        ∑ k ∈ Ioc i j, u/(d*d*(2*k-1)) := by
      refine sum_bij' (fun k _ => i+k+1) (fun k _ => k-(i+1)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ioc, mem_range] at *; omega
      · intro k hk; simp only [mem_Ioc, mem_range] at *; omega
      · intro k hk; simp only [mem_range] at hk; omega
      · intro k hk; simp only [mem_Ioc] at hk; omega
      · intro k hk; rw [show 2*(i+k+1)-1 = 2*(i+k)+1 by omega]
    have hv (k : ℕ) (hk : k < j-i) : 2*(i+k)+1 ≤ 2^32 ∧ u/(d*d*(2*(i+k)+1)) < 2^32 := by
      have vv := h (i+k+1) (by rw [mem_Ioc]; omega)
      rw [← show 2*(i+k+1)-1 = 2*(i+k)+1 by omega]
      exact ⟨vv.small, vv.bound⟩
    rw [← he]
    refine enc_pack (fun k hk => ?_) (fun k hk => (hv k hk).2)
    exact quotient (Nat.mul_pos hp (by omega)) hu (scaled_ok hp hd' (by omega) (hv k hk).1)
  · have hh := accelerated_ok hp hd' hu (a:=i) (j-i) 20 (by rw [Nat.add_sub_of_le hi]; exact h)
    rw [Nat.add_sub_of_le hi] at hh
    exact hh

end FareyThin.Reciprocal

end AcceleratedMod

section ReciprocalSieveMod

/-! Fast reciprocal rows for the odd-row sieve of Thin/Engine.lean.
The geometry, the exact row sets and the strike count are unchanged. -/

open Finset
namespace FareyThin.Reciprocal

structure Bounds (a b D u : ℕ) extends Limit a b D u where
  oddOnly : 3000 ≤ a
  rowMax : b ≤ 2^32
  maxPrime : D ≤ 65536
  numMax : u < 2^45

def Fits (u : ℕ) (x : Block) (s : ℕ) := Enc u x.1 x.2 s

def unitRow (a b d : ℕ) : Block :=
  let v := Nat.div a d
  let w := Nat.div b d
  let dd := Nat.mul d d
  bif Nat.beq (Nat.mod d 2) 1 then
    scaled b d dd (Nat.div (Nat.add v 1) 2) (Nat.div (Nat.add w 1) 2)
  else (0,0)

def stack (x y : Block) : Block :=
  (Nat.add x.1 (Nat.shiftLeft y.1 (Nat.mul 192 x.2)), Nat.add x.2 y.2)

variable {a b d w t D u : ℕ}

lemma Fits.stack {x y : Block} {s t : ℕ} (p : Fits u x s) (q : Fits u y t) :
    Fits u (Reciprocal.stack x y) (s+t) := by
  simp only [Fits, Reciprocal.stack, nShift, nAdd]
  exact Enc.join p q

lemma positive (hl : Bounds a b D (t-1)) (hd : 1 ≤ d) (he : d ≤ D) :
    Fits (t-1) (unitRow a b d) (quotients a b t d) := by
  have hh := Nat.div_le_div_right hl.width (c:=d)
  have ha := hl.oddOnly
  simp only [unitRow, Bool.cond_eq_ite,Nat.beq_eq,nMod,nDiv,nAdd,nMul,quotients]
  by_cases hm : d % 2 = 1
  · rw [if_pos hm]
    let I := Ioc ((a/d+1)/2) ((b/d+1)/2)
    have hp : 0 ≤ a/d := Nat.zero_le _
    have hd' (i : ℕ) : d*i%2 = i%2 := by rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]
    have hI {i : ℕ} (hi : i ∈ I) : 2*i-1 ∈ rowSet a b d := by
      simp only [rowSet,mem_filter,mem_Ioc,hd']
      simp only [I,mem_Ioc] at hi
      omega
    have hh' : (∑ i ∈ I, (t-1)/(d*d*(2*i-1))) =
        ∑ i ∈ rowSet a b d, (t-1)/(d*d*i) := by
      refine sum_bij' (fun i _ => 2*i-1) (fun j _ => (j+1)/2) ?_ ?_ ?_ ?_ ?_
      · exact fun _ hi => hI hi
      · intro j hj
        simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
        simp only [I,mem_Ioc]
        omega
      · intro i hi
        simp only [I,mem_Ioc] at hi
        omega
      · intro j hj
        simp only [rowSet,mem_filter,mem_Ioc,hd'] at hj
        omega
      · exact fun _ _ => rfl
    rw [← hh']
    have hd' : d ≤ 65536 := he.trans hl.maxPrime
    have hdd : d*d ≤ 2^32 := (Nat.mul_le_mul hd' hd').trans (by decide)
    apply scaled_ok_rows hd hdd hl.numMax rfl (by omega)
    intro i hi
    have hii := (mem_filter.mp (hI hi)).1
    have hrow := hl.ok hd he hii
    obtain ⟨hlow, hhigh⟩ := mem_Ioc.mp hii
    exact ⟨by omega, hhigh.trans ((Nat.div_le_self _ _).trans hl.rowMax), hrow.2.2⟩
  · have h₀ : rowSet a b d = ∅ := by
      ext i
      have h₁ : d%2 = 0 := by omega
      have h₂ : d*i%2 = 0 := by rw [Nat.mul_mod,h₁,zero_mul,Nat.zero_mod]
      simp [rowSet,h₂,not_lt.mpr ha]
    rw [if_neg hm,h₀,sum_empty]
    exact Enc.nil

def fastPrime (i : ℕ) :=
  bif Nat.ble i 256 then Nat.beq (least i) i else
  Nat.beq (Nat.gcd i (smallP 256)) 1

lemma fastPrime_ok {i : ℕ} (h : 2 ≤ i) (hi : i ≤ 65536) :
    fastPrime i = true ↔ i.Prime := by
  simp only [fastPrime, Bool.cond_eq_ite, Nat.ble_eq]
  split
  · rw [Nat.beq_eq, least_eq, Nat.prime_def_minFac]
    simp only [h, true_and]
  next hlarge =>
    rw [Nat.beq_eq, smallP_eq]
    change i.Coprime (Nat.factorial 256) ↔ _
    rw [Nat.coprime_factorial_iff (by omega : i ≠ 1)]
    constructor
    · intro hf
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < i) hn
      have hh := Nat.pow_le_pow_left (show 257 ≤ i.minFac by omega) 2
      omega
    · intro hp; rw [hp.minFac_eq]; omega

def few (a b d : ℕ) : ℕ → Block
 | 0 => (0,0)
 | k+1 =>
   let i := Nat.add d (k+1)
   bif fastPrime i then stack (few a b d k) (unitRow a b i) else few a b d k

def many (a b d w : ℕ) : ℕ → Block
 | 0 => few a b d w
 | k+1 =>
   bif Nat.ble w 16 then few a b d w else
   let m := Nat.shiftRight w 1
   stack (many a b d m k) (many a b (Nat.add d m) (Nat.sub w m) k)
def negative (a b D : ℕ) := many a b 1 (Nat.sub D 1) 16

lemma few_ok (hl : Bounds a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) :
    Fits (t-1) (few a b d w) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction w with
  | zero => simp only [few, add_zero, Ioc_self, sum_empty]; exact Enc.nil
  | succ k ih =>
    have hh := ih (by omega)
    simp only [few,nAdd,Bool.cond_eq_ite,← add_assoc]
    rw [sum_Ioc_succ_top (by omega)]
    have hu := hl.maxPrime
    have hp := fastPrime_ok (by omega : 2 ≤ d+k+1) (by omega)
    simp only [qprime, hp]
    split
    · exact hh.stack (positive hl (by omega) (by omega))
    · rwa [add_zero]

lemma many_ok (hl : Bounds a b D (t-1)) (hd : 1 ≤ d) (he : d+w ≤ D) (k : ℕ) :
    Fits (t-1) (many a b d w k) (∑ i ∈ Ioc d (d+w), qprime a b t i) := by
  induction k generalizing w d with
  | zero => exact few_ok hl hd he
  | succ k ih =>
    simp only [many, Bool.cond_eq_ite, Nat.ble_eq, nAdd,nSub,shr]
    split
    · exact few_ok hl hd he
    · let m := w/2
      have hm : m ≤ w := Nat.div_le_self _ 2
      have h₀ := ih (d:=d) (w:=m) hd (by omega)
      have h₁ := ih (d:=d+m) (w:=w-m) (by omega) (by omega)
      have hh := h₀.stack h₁
      rw [show d+m+(w-m) = d+w by omega, sum_Ioc_consecutive _ (by omega) (by omega)] at hh
      exact hh

lemma negative_ok (hl : Bounds a b D (t-1)) :
    Fits (t-1) (negative a b D) (strike a b t D) := by
  have hh := many_ok hl (d:=1) le_rfl (w:=D-1) (by rw [Nat.add_sub_of_le hl.depth]) 16
  rw [Nat.add_sub_of_le hl.depth] at hh
  have he : Icc 2 D = Ioc 1 D := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  rw [strike,primes,he,sum_filter]
  exact hh

end FareyThin.Reciprocal

end ReciprocalSieveMod

section FastRecipMod

/-! Plug the accelerated quotient sums into the band checker. -/

namespace FareyThinV2
open FareyThin.Reciprocal

structure RowState where
  pos : FareyThin.Block
  neg : FareyThin.Block
  posMask : ℕ
  negMask : ℕ
  valid : Bool

def fastPrep (a b D : ℕ) : RowState :=
  let pos := unitRow a b 1
  let neg := negative a b D
  let valid := Nat.ble 3000 a && Nat.ble a b && Nat.ble b 4294967296 &&
    Nat.ble 1 D && Nat.ble D 65536 && Nat.ble pos.2 4294967296 && Nat.ble neg.2 4294967296
  ⟨pos, neg, highMask pos.2, highMask neg.2, valid⟩

def fastOkBound (st : RowState) (a b D s t : ℕ) : Bool :=
  st.valid && Nat.ble s 35184372088832 && Nat.ble t 35184372088832 &&
    FareyThin.allows a b D s && FareyThin.allows a b D t

def fastRecipOps : RecipOps where
  State := RowState
  prep := fastPrep
  okBound := fastOkBound
  evalPos := fun st t => readHigh (Nat.sub t 1) st.pos.1 st.posMask
  evalNeg := fun st t => readHigh (Nat.sub t 1) st.neg.1 st.negMask

theorem fastRecipSound : RecipSound fastRecipOps := by
  have limits : ∀ {a b D s t : ℕ}, fastOkBound (fastPrep a b D) a b D s t = true →
      Bounds a b D (s-1) ∧ Bounds a b D (t-1) ∧
        (unitRow a b 1).2 ≤ 4294967296 ∧ (negative a b D).2 ≤ 4294967296 := by
    intro a b D s t he
    simp only [fastOkBound, fastPrep, Bool.and_eq_true, Nat.ble_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hab⟩,hb⟩,hd⟩,he⟩,hp⟩,hn⟩,hs⟩,ht⟩,has⟩,hat⟩ := he
    exact ⟨⟨FareyThin.allows_ok has hab hd, ha, hb, he, by omega⟩,
      ⟨FareyThin.allows_ok hat hab hd, ha, hb, he, by omega⟩, hp, hn⟩
  constructor
  · intro a b D s t h
    obtain ⟨hs, _, hp, _⟩ := limits h
    exact Enc.read (positive hs le_rfl hs.depth) hp
  · intro a b D s t h
    obtain ⟨_, ht, hp, _⟩ := limits h
    exact Enc.read (positive ht le_rfl ht.depth) hp
  · intro a b D s t h
    obtain ⟨hs, _, _, hn⟩ := limits h
    exact Enc.read (negative_ok hs) hn
  · intro a b D s t h
    obtain ⟨_, ht, _, hn⟩ := limits h
    exact Enc.read (negative_ok ht) hn

end FareyThinV2

end FastRecipMod

section AnchorsMod

/- Generated by make_anchors.py. Every packed row is verified in Lean. -/
namespace FareyThinV2
open Packed


set_option maxRecDepth 16384 in
def prefixT : ℕ → ℕ := at32 0x004dd1f4004dc9f4004dc334004dbba4004daba8004da6f8004d96fe004d909e004d868e004d7fce004d7056004d6b0a004d5f3a004d5742004d4ca2004d4552004d3922004d3522004d2534004d1d3e004d12b2004d0abe004cfe16004cf996004ce9ae004ce1be004cd7c6004cd226004cc386004cbe46004cb0d2004ca95e004ca0ee004c990e004c8a2e004c84e6004c75aa004c706a004c670a004c5f1e004c4f46004c4a66004c3dbe004c35d4004c2cd4004c24ec004c151a004c10e2004c0112004bfa32004bf05a004be9fa004bdd5a004bd81a004bc992004bc206004bb786004bb146004ba3c6004b9e86004b903a004b885a004b7ffa004b781a004b68ea004b646a004b5552004b4fb2004b45f2004b3ea2004b2ee8004b2a38004b1fe8004b1810004b0da8004b05ce004af61a004af1fa004ae248004adbb8004ad228004aca58004abf18004ab9e4004aaa38004aa2f8004a9a10004a93d0004a850c004a7fdc004a7036004a6864004a6024004a5a84004a4ae2004a4612004a3672004a3032004a265a004a1e8c004a1130004a0c20004a00a00049f8d40049ef600049e7980049d9400049d5e00049c64c0049be840049b4280049ac6000499ff000499ad000498d800049867800497c1c004975ec00496724004962a4004953a400494d14004944f400493d3200492e520049292a00491bce0049159e00490cc2004905420048f5c40048f09c0048e55c0048dda00048d3500048ccb40048be340048ba740048ab8c0048a3d2004899860048924e004887ce004882aa004873b600486cf6004862b200485c9a00484e9e00484a4e00483ae40048333000482b00004824000048149a00480f8a0048025e0047fc3e0047f2de0047ebea0047dd260047d8260047cbde0047c54e0047bc060047b45a0047a5000047a0f000479198004789f00047827000477b6800476f3800476a2800475ad6004753860047495200474412004734c400472fac0047206000471980004711a000470a740046fea40046f9940046ea4e0046e4ce0046daa20046d3020046c3c00046bf880046b4980046ad180046a2f000469b5200468c96004688d600467bce0046743200466a120046627a0046573a004652b20046447200463dfa004633da00462dca00461e9a0046198a00460c22004604ea0045fe2a0045f6960045e8d60045e3ca0045d4a20045cea20045c48e0045be160045aef20045aa7200459eba004597ca00458db6004586d600457a0a0045761a0045677a00455fee004555de00454e520045424200453e2200452f0c0045278200451f120045191200450af2004505ee0044fa1e0044f29e0044ea9e0044e36e0044d4620044cf6a0044c0600044bbb00044b1ac0044aaec00449be6004496e600448ae6004483a200447b3200447432004465ee004461ee0044545600444d4e0044435200443cf20044321200442d2600441e2e004416b600440cbe004406c60043f9fa0043f59a0043e72a0043dfb20043d8320043d0c20043c1d40043bde40043aef80043a90800439fc0004398b400438b300043865000437c30004374be00436b5e004363ee00435596004351a6004343f600433df60043344200432d8a004321aa00431cba00430de0004306740042fe040042f8640042ea2c0042e5400042d66c0042cfac0042c8cc0042c2780042b3a80042aec80042a0e800429b0000429128004289c400427d1c0042783000426c60004265d000425cd0004255c8004247dc0042447c004235ba00422e5a0042248600421d460042118e00420d0e004201920041fab20041f0e60041eba60041dcee0041d80e0041c9580041c3100041bb400041b3e80041a5b00041a178004192c800418d08004184b000417d5a0041709a00416bba00416002004158ae00414efa004148ca00413be6004137fe00412a12004122c200411902004111b2004107c2004103420040f57a0040ee2c0040e4fc0040dffc0040d1620040cd420040bf320040b7ea0040b03a0040a8f000409a5c0040958400408a440040847400407bb400407474004065e600406142004055b200404fca004046ca00403f860040313a00402d7a00401ef4004018dc004010b400400974003ffddc003ff908003feb04003fe404003fda5c003fd57c003fc700003fc238003fb518003fae58003fa798003fa060003f9484003f8fb4003f8140003f7ba0003f7210003f6b02003f5c92003f58d2003f4d4a003f4614003f3c78003f35e8003f277e003f23be003f187e003f114e003f07b6003f00f6003ef6a6003ef1de003ee416003eddf2003ed462003ecee2003ec1aa003ebce2003eae86003ea75a003ea0ca003e9a4e003e8bf6003e8776003e7920003e7368003e69dc003e63c4003e5644003e51f4003e4684003e3f64003e36f4003e2fce003e2392003e1fd2003e1188003e0abc003e01cc003dfaac003df02c003dec3c003ddf1c003dd8b4003dcf34003dc994003dbbd4003db754003dab24003da406003d9c6e003d9552003d8718003d825c003d7578003d70f8003d6780003d60e0003d52ac003d4dfc003d42a4003d3bf0003d33e0003d2cd0003d1ea2003d1b32003d0dd6003d06c2003cfe52003cf86a003ced7a003ce8ca003cdaa4003cd392003ccad2003cc532003cba6a003cb5c6003ca7a6003ca0a6003c9926003c92ae003c8492003c80a2003c733a003c6de2003c6482003c5e42003c502c003c4b7c003c41ec003c3b6c003c320c003c2b04003c1e14003c1a54003c0cbc003c06bc003bfe4c003bf7bc003bec84003be7d8003bd9d0003bd2d0003bcb38003bc5a0003bb820003bb400003ba6e0003ba08c003b991c003b931c003b851e003b807a003b727e003b6cee003b639e003b5ca2003b50d2003b4c32003b42d2003b3bd8003b3290003b2c18003b1e26003b1b26003b0db2003b06c2003afe02003af70c003aecbc003ae884003adc9c003ad63c003accf8003ac778003ab992003ab4f2003aa70e003aa126003a99d6003a92e6003a87a6003a8326003a75be003a7046003a68f6003a620a003a5430003a4f98003a4488003a3da0003a3468003a2f40003a216c003a1dcc003a0ffa003a096a003a00460039fa460039f0e60039ecae0039dee20039d7fe0039cfb60039ca360039bc6e0039b87e0039aab80039a42800399cf80039961800398970003984dc003979180039741800396bd8003964fa0039573e003952ae0039488e003942b20039398e003932b600392500003921a00039159800390ec0003906f8003900200038f5300038f0b00038e3900038dd300038d4180038cf680038c1be0038bdae0038b11e0038aaee0038a3ae00389cdc0038913000388cb000387f0e0038799e0038708a003869ca00385d720038599a00384f9a0038496a0038408e003839c200382c64003828e400381d68003816f000380e80003808680037fda00037f9200037ec3c0037e69c0037de5c0037d8f40037cb680037c7280037b99e0037b2da0037ad3a0037a67a003798f400379474003786f00037819000377890003773800037660000376180003756b8003750a0003747a4003740e800373668003732f80037258000371ec8003715d400370f1a0037055a0037019a0036f56a0036eeb20036e6420036e1020036d45a0036cfe60036c46a0036bdb60036b6960036b0560036a2ee00369f2e0036923e00368da6003684ca00367e1a0036716200366cee0036624e00365bae0036541600364dbe003641a200363e42003631fa00362b4e0036230e00361d6e003612c600360e56003601020035fa5a0035f17e0035ecce0035e16a0035dd0a0035cfbc0035c9a40035c2940035bc640035af940035abc800359f4400359a440035924c00358baa00357ede00357a760035717600356ad6003562f600355c7600354f3800354bb800353e7c0035395400353084003529e800351f5800351b0800350ea800350878003501400034fc600034efb80034eb540034df600034d8d00034d1c80034cc280034befc0034ba9c0034ad720034a83200349f6e003498de00348ebe00348afe0034807e00347a26003471fe00346b9600345e7600345b7600344e580034482800343f70003438e400342f8400342b9400342060003419d80034112000340bf80033ffb80033fb800033ee6e0033e8da0033e1ea0033dc4a0033cf3c0033cae40033bee40033b9b40033b2640033abe000339f4c00339afc0033915c00338ada0033830a00337dca003370c800336d680033606800335a68003351c000334b42003342d200333e820033318800332bac0033233c00331e1c0033112600330d7e003301120032fa9a0032f49a0032ee220032e1320032dd120032d33a0032ce120032c5760032bf020032b2180032ae280032a3d800329e68003295d400328fec0032830800327fe80032730600326d06003265b600325f560032550e003250d60032447600323e0a0032357a0032312a003226da0032229a003216820032106a003209aa003203420031f86e0031f42a0031e82a0031e32a0031daa20031d4da0031c89a0031c53a0031bb120031b4ae0031ac2a0031a5ca00319904003195a400318ab8003184d000317d140031771000316ce0003168e000315d28003157b800314f3c00314a2c00313d720031393a00312c82003126e20031214200311ae800310e34003109fc0030fd4a0030f89a0030f0960030eb560030df760030db3e0030d22e0030cbda0030c3f20030bd9e0030b2ca0030af6a0030a33a00309ce80030953800308ee8003084d0003081880030755800306f18003066b4003062340030559800305168003046a000304054003039c400303424003028bc00302490003017fc003013dc00300bfc003005b4002ff924002ff504002feafc002fe4b6002fddf6002fd856002fcd5e002fca0e002fbd86002fb746002faeee002fa996002f9f96002f9b76002f8ef4002f88b4002f8134002f7c34002f7184002f6dc4002f61e8002f5c28002f5598002f4f5c002f4368002f4008002f3392002f2f32002f26e6002f20ae002f143c002f1028002f0848002f0218002ef9d0002ef3e8002ee77c002ee43c002ed99c002ed450002ecc10002ec5e0002ebc08002eb814002eac68002ea6c8002e9fc0002e9ad0002e8e70002e8ab0002e7e52002e7824002e7194002e6c54002e5ffa002e5c3a002e506a002e4b8a002e43f2002e3dc8002e3468002e3050002e2678002e20b4002e1880002e1260002e06b0002e03e0002df804002df1e0002de9b0002de488002ddb88002dd778002dccf8002dc6d6002dbeae002db9ce002dadfe002da9ea002d9daa002d986a002d92ca002d8cac002d816c002d7d7c002d71c4002d6ce4002d65f4002d6074002d54ac002d509c002d46d8002d4160002d3944002d3410002d27e0002d24e0002d18b2002d129c002d0a80002d04e0002cfca0002cf898002ced94002ce784002ce004002cdb2c002ccf08002ccba8002cc080002cba70002cb440002cae40002ca2a8002c9f10002c94b4002c9004002c87f4002c81e8002c7684002c7294002c68ec002c646c002c5c60002c5658002c4b68002c4838002c3c28002c3628002c2f44002c293e002c1f9e002c1b9e002c0f94002c09e8002c0298002bfed8002bf2d2002bef06002be3c6002bddc6002bd786002bd1d6002bc792002bc392002bb80a002bb342002bac3a002ba6ca002b9ad0002b9770002b8de0002b87e8002b7ff0002b79f6002b6e02002b6b02002b61ba002b5c56002b5462002b4e72002b45d2002b41da002b365e002b314e002b296e002b24be002b18d6002b14e6002b0a1e002b042c002afeec002af8fc002aeddc002aea34002ade54002ad9d4002ad1ec002acd00002ac124002abdb4002ab43c002aae9c002aa6bc002aa0d4002a96b4002a9394002a88b4002a82cc002a7aec002a756c002a6cd4002a6974002a5da6002a57c0002a5070002a4bc0002a3ff6002a3c0a002a31f6002a2cb6002a2686002a2136002a160a002a1222002a0660002a02700029fb300029f5700029ea300029e64c0029dcec0029d7100029d1700029cbf40029c03c0029bd1c0029b1660029ab8c0029a3f400299efc002995a4002991c00029868000298180002979b80029759800296bc0002967e800295cc0002956ec002950bc00294aec00293ff400293cac0029322000292d80002925c400291ff4002915440029118400290a04002904360028fc7a0028f6ae0028eb140028e8440028dcac0028d7cc0028d0940028caca0028c18a0028be2a0028b2980028acd00028a6580028a1d800289760002893e0002888540028829000287c700028778400286bfc0028683c00285da40028591c0028517000284c480028427000283e9c0028362c002830ac002829140028235600281896002815f600280a7c0028053c0027fe5c0027f8a40027ef7c0027ebb00027e1e40027dc2c0027d48c0027cffc0027c50c0027c14c0027b5de0027b1a60027ac060027a6c600279bce0027980200278d2e002788ae0027823600277c840027712000276d540027653400275fd00027583c002753bc002748cc002745cc00273a70002734c400272e0400272858002720a800271d38002711e200270c38002704ac0027004c0026f5e40026f2cc0026e77c0026e1dc0026dbdc0026d6360026cbfa0026c83a0026beb60026ba760026b3020026adaa0026a26400269f04002696040026913c002689f8002684e400267a100026771000266bd20026663400265fd400265a38002651a000264de40026442400263e8c002637fc0026343c002629b0002625f800261b300026159800260fa800260a18002600880025fce00025f1b40025edf40025e6840025e0f00025d5c80025d2c80025c9e00025c44e0025bce60025b7be0025ac9c0025a9cc0025a15c00259bdc0025951c00258f8e002586ae00258306002577ec0025735400256bf00025679000255d30002559e800254ed40025494c0025443c00253f2c0025341c0025307c00252614002521ac00251acc0025161c00250c1c002508740024ffb40024fa340024f2dc0024edbc0024e54c0024e26c0024d76a0024d1ea0024ca9a0024c59a0024bcd20024b9ba0024af3a0024aa2a0024a2da00249e7a002493b600249056002486f6002481ce00247cce0024775600246c64002468c000245dd000245a10002452cc00244d560024426a00243eca002436ea002431fe00242c16002426a600241bc0002418f000240e0c0024090c002401cc0023fd280023f4780023f0f80023e7840023e28c0023db600023d7100023cdc80023ca2c0023bf540023b9ec0023b44c0023af3c0023a4d00023a200002397e00023939000238d00002387a000237cd20023793a002371ea00236c860023655a00235ff60023563200235372002349220023448a00233d5e0023387e0023309e00232d3e0023227e00231d3e002317260023133e00230882002304f20022faa20022f5460022efa60022eb0e0022e1360022dda60022d2f20022ceb20022c84a0022c3160022bad60022b7760022aeee0022a9980022a27c00229d280022927e0022903e00228596002280e6002279de002274d600226c66002268de00225fc600225a760022536200224f62002244c400224140002238d00022345000222eb0002229b400221f1c00221b9c0022110600220cce002206e60022019e0021f70c0021f3ec0021eb7c0021e69c0021e01c0021db9c0021d17c0021ceac0021c4220021bf360021b8a60021b3660021acd60021a95600219ed2002199920021936200218f32002184b2002181b2002177340021725400216cc40021681400215d9a00215a220021512e00214d0e00214696002141ce0021375a002133e200212b9a00212726002120d200211ba20021113400210e74002104b40020ffe40020f9fc0020f5100020ed900020ea300020dfca0020db100020d4240020d0c40020c6620020c2ee0020b88e0020b36e0020adfe0020a8d000209ff400209cf40020939400208f84002088a000208378002079220020762e00206e460020691e0020623e00205d1600205362002050e200204902002043dc00203d04002037e00020306000202cf4002022ac00201e5c002017840020136c00200a20002006c0001ffce8001ff838001ff388001fee88001fe4b0001fe198001fd75c001fd34c001fcc8c001fc8cc001fbe94001fbb34001fb30c001fadf2001fa7c2001fa2aa001f99f2001f9752001f8d22001f8812001f81fa001f7ce4001f74c4001f71f4001f6864001f6350001f5cf0001f5930001f4f90001f4c30001f43a8001f3f20001f39c0001f34b0001f2a90001f2730001f1d12001f19b2001f12f6001f0dea001f04a2001f0146001efa16001ef596001eeff6001eeaec001ee14c001edeac001ed49a001ecf92001ec8de001ec4be001ebcc6001eb9f6001eb05a001eab56001ea4a6001ea0a6001e9812001e94c2001e8b62001e8660001e8150001e7c50001e7340001e7070001e6740001e6340001e5c98001e579a001e4d9e001e4a56001e4396001e3e9a001e386a001e340a001e2a14001e2794001e1da0001e19b0001e1314001e0e70001e0680001e0340001df952001df4a2001def7a001deb8a001de1a0001dde64001dd4e0001dcff0001dcb10001dc6d8001dbd98001dba50001db06e001dacfe001da66e001da18e001d998a001d9642001d8e72001d8986001d832e001d7eae001d74d6001d7296001d69ae001d64c4001d5e38001d59b8001d51e0001d4e9c001d4638001d4158001d3b04001d371c001d2e1c001d2b4c001d2204001d1dd8001d18a8001d13c8001d0a02001d06c6001cfd66001cf97e001cf43e001cef5e001ce68a001ce38a001cdbc2001cd72a001cd0b2001ccc92001cc33a001cc0aa001cb786001cb2ae001cac36001ca7d6001ca146001c9e2e001c9546001c90c6001c8a52001c8692001c7d4a001c7a92001c70e6001c6c12001c6762001c628e001c58e6001c55b6001c4d76001c4a16001c43aa001c3eda001c3538001c3208001c2b08001c2748001c20e0001c1c12001c12f6001c1076001c06dc001c0210001bfd00001bf838001bf090001bed60001be4b4001bdfec001bda04001bd6bc001bcd98001bca98001bc10a001bbc44001bb734001bb2e4001baabc001ba7ec001b9e64001b9aa4001b9450001b8fd8001b8654001b83b4001b7c1c001b775c001b7108001b6c88001b6508001b6280001b5a64001b55a8001b4f58001b4a9c001b431c001b3ffc001b3686001b327e001b2c36001b28c6001b1fb6001b1ce6001b1376001b0ec6001b0aa6001b0646001afd6a001afa52001af0e8001aed28001ae788001ae398001adaa0001ad780001ad0c0001acc10001ac5e0001ac130001ab926001ab6a6001aad48001aa910001aa350001a9ea4001a972c001a94a4001a8b4c001a872c001a80f4001a7d3c001a73e8001a70d0001a69c8001a6520001a6040001a5ba0001a5252001a4f3a001a45ee001a42ee001a3d4e001a38ee001a2fa6001a2cd6001a25ce001a212c001a1bec001a174c001a0e0a001a0b9a001a02d60019fe560019f8320019f48a0019edfa0019eaea0019e24a0019ddae0019d78a0019d3ea0019cc0a0019c8fe0019bfca0019bb920019b6b20019b28e0019aa1e0019a77e00199e5000199ab8001994d00019903c001987120019845200197e22001979920019741a00196f88001966640019642400195b020019571e0019517e00194cfe001945b6001942ae00193992001935820019307200192cd20019245200192152001918fa0019147000190fc000190be8001903500019005c0018f8280018f4a80018eea00018ea680018e2ac0018dfac0018d8740018d4540018ce540018ca140018c10e0018bf2e0018b62a0018b1aa0018abaa0018a72a00189ffa00189cfa0018956e001890f000188b80001888100018805400187d5800187460001870a000186c20001867e800185ef400185bfc0018537400184fe400184ad40018471400183e2600183b320018341200182f9e001829ae001825e200181cfa00181aba0018123200180e12001808ea0018047a0017feda0017fbe60017f3060017eea60017e8be0017e5360017dc5a0017d9d20017d0f80017ccfc0017c84c0017c3e40017bb740017b8d40017b2140017ae940017a8b80017a45000179be000179900001792c000178f2400178948001784e400177c1a001779c2001771b200176d520017685a001763f800175cf800175a78001751b600174da2001747de001744de00173c20001739380017307c00172c8c001727ec0017239000171d0000171a30001711f000170e78001708ac001704540016fc340016f9c40016f2e40016ee940016e9840016e59c0016dcf00016dab00016d3480016cef40016c9300016c4e00016bdf80016bb280016b2840016aedc0016a9b40016a6b400169e4200169b82001692e400168e9600168aa6001686b600167e1c00167b400016730c00166fec00166a340016668c00165ea000165bd0001654f8001650b000164b700016473000163fe000163da0001635e4001631a000162bee001627aa0016217a00161f3a00161712001612d000160d24001609c4001601420015feae0015f76a0015f36a0015ef0a0015eacc0015e2ac0015dfdc0015d8140015d5440015cfa40015cb6c0015c3c40015c1180015ba580015b6200015b1580015ad640015a4f40015a2b400159ad4001596fc0015916000158e18001587600015849400157c2c001577fc0015726800156f20001567f40015652c00155d4c0015595c0015559c0015517c0015491e001546de00153e8200153b320015360a001531de00152986001526c60015212600151d66001517ea0015142a00150bd8001509a8001501580014fdf80014f8700014f44a0014ee0a0014eb520014e3d20014dfae0014dafe0014d7be0014d0260014cd660014c5860014c1920014bd420014b9be0014b17e0014aefe0014a6c00014a37800149e6800149aa8001493c40014913c00148aac001486940014811c00147d0200147596001473b600146b840014676c001461fc00145dec00145764001454ac00144e7c00144a68001445680014429800143a70001437d000142faa00142c32001427e2001423d200141bb0001418fc001410dc00140ddc001409a4001405960013fdda0013fb2a0013f4c20013f1020013eb9e0013e83e0013e0a60013de960013d6820013d2ea0013ce0a0013ca020013c4920013c1f20013b9e40013b5de0013b0860013ad560013a5ae0013a36200139c8200139882001394420013909a001388960013860e00137f3600137c16001376c2001372c200136b32001368da0013627a00135f1a001359ce001355d200134e8200134c820013448c0013409200133c120013381a0013327a00132fda001328660013247600131f2e00131c8e001314a20013123200130a48001306540013021c0012feac0012f84c0012f5ac0012ee200012eb000012e5c00012e1d00012d9f00012d7b00012d2100012ce680012c9b80012c5cc0012bdf20012bbe20012b5520012b16a0012ac360012a8960012a25600129fbe001297ec0012951c0012904c00128d2c0012855e001282d600127b0a00127726001273c600126fe20012681a0012658a00125e8200125b6a001256ea001253a200124be00012494c0012431c00123f5c00123a340012365600122fba00122dda001226200012228400121d6000121a00001213e8001211c000120a0c0012068c0012017c0011fe6c0011f7780011f4f80011ee680011ea920011e6820011e2ae0011dba60011d91e0011d1ce0011cf2e0011ca160011c6a60011bf7a0011bcf20011b7720011b3a20011af6a0011abaa0011a40c0011a22c00119a90001196c40011923c00118f00001188f00011866800117f3000117b660011765a0011735a00116ce200116aa2001163b20011604200115c520011588c0011510000114ef0001147660011446600113f6200113ba200113472001131f600112d46001129e6001124e60011214400111a44001118440011113c00110e0c00110920001105640010ff6c0010fd3c0010f5c40010f20c0010ee1c0010eb240010e4180010e1a80010da360010d67e0010d28e0010cf8e0010c8d60010c65e0010bef20010bc220010b7360010b3d60010ad820010ab120010a52a0010a17800109c8c001099440010923c0010908c0010892c0010858c0010810c00107d9c0010785c001075ec00106fa400106bf8001067c0001064e000105d8a00105b1a001053c6001050ae00104cc60010491e001041ce00103f8e00103840001035c0001031a000102dfc001026b20010244600101e7600101ad6001016320010133e00100bfa00100a1a0010040200100062000ffb8e000ff80e000ff32e000ff0ca000fea0a000fe66e000fe19e000fdece000fd7c0000fd5e0000fceaa000fcb62000fc7a2000fc40a000fbd4a000fbae6000fb4c2000fb202000fad3a000fa9a4000fa328000fa0e8000f9b30000f9824000f93d4000f9044000f891e000f873e000f8072000f7ce2000f78f2000f75be000f701e000f6dde000f66c0000f6332000f5e76000f5c36000f5596000f533e000f4c8a000f4902000f4592000f4208000f3c20000f39c8000f32b6000f2fe6000f2b42000f27c2000f214a000f1f52000f19fa000f16da000f122a000f0eea000f07e2000f0602000f0002000efcba000ef80e000ef48e000eeef6000eece6000ee692000ee392000edeee000edc26000ed52a000ed2da000ecbe0000ec8a4000ec5a4000ec22c000ebb36000eb91a000eb2ba000eaffa000eab5a000ea866000ea176000e9f36000e99be000e9648000e91b0000e8e3c000e8914000e8744000e80b4000e7db4000e797c000e760a000e708a000e6e92000e6802000e6492000e5ffe000e5d7e000e56a0000e5458000e4e7c000e4b10000e47b0000e4444000e3d6c000e3b2c000e34cc000e3274000e2e64000e2b4c000e247a000e223a000e1cca000e196a000e1592000e127a000e0bae000e09ee000e0376000e006a000dfbea000df91a000df3b2000df192000deace000de76e000de2ee000de03e000ddb2e000dd8ee000dd2d6000dcf78000dcc08000dc8ac000dc1f2000dc012000db95a000db6ba000db246000daeec000da8ac000da6cc000da234000d9edc000d9a68000d9718000d90c0000d8f10000d8864000d8594000d8124000d7dd0000d7920000d76f0000d70d8000d6dc0000d69f4000d6774000d60d2000d5e9e000d57fe000d54be000d513e000d4eaa000d480e000d45e6000d3fb6000d3d46000d38e2000d359a000d2ffa000d2dca000d288a000d2542000d2182000d1e56000d17ee000d166e000d103e000d0cf8000d0908000d05c4000d009c000cfe80000cf8ec000cf61c000cf1c4000cef2c000ce8a8000ce680000cdffe000cdd5e000cd9fe000cd6fe000cd080000cce58000cc87c000cc5ec000cc244000cbf08000cb890000cb680000cb158000cae1e000caa2e000ca776000ca18e000c9ffe000c99fe000c96ce000c9296000c8f60000c8b10000c88f0000c82d8000c7fa4000c7b60000c78e0000c7318000c7168000c6b04000c67d4000c6474000c6180000c5b7c000c597c000c540c000c5184000c4d4c000c4a7c000c4422000c4206000c3d56000c3ab6000c367e000c3354000c2d00000c2b50000c24fe000c21d6000c1e8e000c1b6e000c16ee000c14d6000c0e8a000c0bba000c078e000c057e000bff36000bfd26000bf6e0000bf410000bf0c0000beda0000be848000be638000bdff8000bdd78000bd9b8000bd6d8000bd09c000bceec000bca8c000bc770000bc35c000bc044000bba5c000bb8bc000bb370000bb058000bac64000ba994000ba4a4000ba2c4000b9c96000b99f6000b9636000b93c6000b8d9c000b8b90000b85cc000b82bc000b7fec000b7cda000b77b2000b75aa000b6f88000b6d18000b6904000b6664000b6046000b5e4e000b596e000b56ae000b529e000b4fe2000b4aae000b492e000b4318000b4048000b3c40000b3938000b3460000b32b0000b2ca0000b29a0000b2608000b23b0000b1da4000b1bac000b172c000b1428000b10f8000b0df8000b07f2000b05f2000b0046000afe66000afa9a000af79a000af1ea000aefea000aeb22000ae86a000ae50a000ae20e000adc14000ada94000ad530000ad238000ace40000acbb8000ac708000ac510000abf1e000abc26000ab87e000ab63e000ab152000aaf9a000aa9fa000aa706000aa3e6000aa0f2000a9b72000a99c2000a93dc000a9184000a8d98000a8af8000a85a8000a83b4000a7fc4000a7ce4000a7900000a7612000a7096000a6f06000a692c000a66b0000a62cc000a604c000a5c2c000a5a40000a546c000a5184000a4e3c000a4bec000a461c000a443c000a3e6e000a3b88000a38b8000a3648000a307e000a2ece000a2906000a26c6000a2346000a2064000a1b78000a1998000a1510000a127c000a0ea8000a0be8000a062a000a04da0009ff9a0009fcbe0009f8f20009f6160009f1860009efa60009eb6e0009e8ce0009e5020009e2c20009dd100009db2a0009d5c60009d3860009d0860009cdb00009c8040009c64c0009c0a20009be720009bb5a0009b88a0009b2e40009b1040009acc40009aa180009a6b80009a45400099f4000099dc000099822000995540009919800098ecc00098b0c0009893000098398000980d000097d2800097b48000975b40009743400096ea200096c0e0009693e0009667e000960f000095f1c00095a84000958540009550c0009524800094d3800094b6800094700000944a80009410000093e4000093920000937b00009323000092fb000092c9800092a10000925b00009240000091ed800091c1c00091878000916980009112200090f5200090a66000907ae000904de0009025e0008fdba0008fbfa0008f7020008f4da0008f13e0008ee8a0008e97a0008e8120008e3c20008e1120008dd7a0008dac80008d5640008d4040008cf6c0008ccfc0008c99c0008c6fc0008c3140008c14c0008bbf00008b9a40008b6140008b3f40008aec00008ad100008a7ba0008a5100008a2d00008a07800089b70000899ac0008945c0008925c00088ed800088c980008879c000885dc000881a400087f0000087be000087970000874f00008738800086e9c00086bfc0008687c000865dc000861ac0008602c00085b4c000858f40008557c0008536c00084ea400084ce800084874000845dc0008431c000840b400083bc800083a180008355e000833ae0008303a00082daa0008287c000826fc000822ec0008205800081d6400081ad0000815a80008146800080f4200080cb0000809440008071c00080304000801540007fca40007fa240007f70c0007f5040007f1440007ef940007ea7a0007e7ee0007e54e0007e2c60007ddb00007dc480007d7340007d5540007d1f40007cfb00007caa00007c8f00007c5900007c30a0007bfae0007bd6e0007b8640007b7140007b20c0007affc0007ad2c0007aaaa0007a6aa0007a5020007a00000079d8000079ab0000798b0000793b20007920e00078d1200078ae2000788620007866a000781c60007802600077b760007797e00077642000773ca00076f9200076dee00076a7e0007680e000764c60007625000075dd000075cb0000757c6000755860007524200074fd200074bea00074a8200074656000743e6000740aa00073eb6000739d600073856000733be000731ae00072f1e00072cb200072852000726c6000722460007206600071dae00071b4400071670000714d80007117800070f1000070be000070a0000070532000703f20006ff260006fcc20006f9920006f72e0006f3e60006f2660006eda00006eb780006e8a80006e6c80006e2500006e1000006dc400006da000006d7780006d51a0006d05e0006cece0006cac60006c90e0006c63e0006c3e60006bf860006bdfa0006ba3a0006b8420006b5220006b2ca0006ae1a0006acda0006a8a20006a64c0006a3c40006a1b400069dfc00069c70000697c80006957800069260000690e000068c8000068b180006867600068426000681b600067f7600067bce00067a46000675aa000673da000670ce00066eb200066a8e0006693e000665a60006635c0006609c00065e54000659c2000658a2000654be0006527e00064f7600064d6e000649ce0006484e000643c4000641d800063ee400063d24000638ec0006376c0006334c0006312c00062f4c00062d0c0006288c0006270c0006228e000620d600061dda00061bfa000617c200061646000612b6000610d600060de200060ba8000607dc000606bc0006029c000600640005fd700005fb400005f7b80005f6740005f2780005f0440005eda40005ebe40005e77c0005e60c0005e2700005e03e0005dde60005dbb60005d7540005d6140005d2000005d0800005cd980005cba00005c7440005c5dc0005c2640005c0380005bdc80005bba00005b7b80005b6980005b2440005b01c0005ad4c0005ab780005a8780005a7180005a2ca0005a0d200059df600059c66000598be000597560005930e000590ee00058eae00058c8c0005884800058728000582e60005813600057ea200057ca200057864000576fc0005742c0005721000056f6400056d4800056954000568340005645c000562b800055fec00055dd400055a8c000559280005553800055328000550e800054f4000054b14000549b4000545f400054414000541e40005403400053c0e00053ab20005368e000534ee0005322e0005303400052cb000052b700005282800052648000523c0000521b400051d9a00051caa000518920005168a000513d2000511c800050ef800050da800050a300005082800050574000503f40004ffe60004fe8e0004face0004f91e0004f70e0004f5420004f13a0004efea0004ebe40004ea4c0004e8000004e6000004e2580004e1140004ddf40004dbf40004d99c0004d7ec0004d3f00004d2f00004cef60004ccfa0004ca5a0004c8620004c5c20004c48a0004c0960004bede0004bc3e0004baae0004b6be0004b59e0004b1f60004b0000004adf00004abfc0004a85c0004a7100004a4400004a2b00004a02800049e3600049a520004990a000495f20004944e000491ba00048fda00048bfc00048b0c00048770000485c000048398000481d800047ec800047d88000479b2000477c800047540000473f00004708000046f3c00046b6c0004698c000467ac000465c60004628a0004614600045d7c00045bfc000459bc000458040004543e000453360004503600044e5600044bda00044a2a0004468800044588000442580004407a00043e4a00043c6e000439760004383e00043486000433060004308e00042f2600042bc600042a8e000426dc0004253800042388000421b800041e4800041d1000041964000417f400041584000413f80004105000040f3000040cb000040ade00040872000406a2000403ae000402be0003ff1e0003fd5e0003fafa0003f92c0003f65c0003f56c0003f2240003f0580003edf40003ec940003e8fe0003e7de0003e4d20003e30a0003e12a0003df620003dc2e0003db0e0003d7800003d6600003d4080003d2440003ceba0003cd8e0003cabe0003c8fe0003c7060003c5760003c2360003c1460003bdfe0003bc3e0003ba2e0003b8ae0003b5e60003b4be0003b1820003afc60003adaa0003ac4a0003a9560003a8360003a4c00003a3060003a13600039fb600039c4400039b48000397d800039698000394500003929a00038f2e00038e0e00038bb600038a2a000387ea0003863a000383220003824200037f3600037dce00037bae000379fe0003774e0003762e000372d00003712200036f4200036df200036a98000369a800036650000364a8000362f80003619000035e3c00035d2400035a0c000358cc00035698000354f8000352640003515000034ee000034d3c00034b0c000349680003463c0003457c000342360003409400033e7800033d1000033a7800033964000336c4000335440003331c000331d400032e9800032d9000032a56000328fa0003276a000325d20003229c0003218c00031e5800031d1800031b68000319d0000316dc000315dc00031354000311ec00030fd000030e8000030b5600030a7e00030756000305c6000303ae00030246000300360002ff2e0002fc5e0002face0002f8be0002f77e0002f49e0002f3c60002f0aa0002ef1e0002ed7e0002ebf20002e9220002e8320002e5920002e45a0002e24e0002e0c60002ddb40002dcb00002da400002d8f00002d6f80002d5980002d2dc0002d21c0002cf4c0002cdc80002cc180002ca980002c8400002c7440002c4400002c2c00002c0c00002bfd00002bcd00002bbd00002b9180002b79a0002b61a0002b49e0002b2160002b11a0002ae220002ad020002ab4a0002a9d00002a6dc0002a6040002a3ac0002a25c0002a06800029ef800029c0a00029b42000298c6000297860002959a00029426000291d6000290e600028e0000028cc800028b18000289f800028716000286260002839200028232000280e200027f7400027c9800027ba800027908000277e800027602000274e20002720c0002713000026f0000026d9800026bb800026a62000267fe0002673e000264700002630a0002612e00025fca00025dea00025d2a00025a9600025936000257620002564a000253860002529e0002504600024ee600024d7600024c36000249ae000248d60002461a0002452a0002435a000241fe00023f7e00023e9e00023c7600023b1c000239b40002385c000235aa000234fa0002328a0002313a00022f7200022e4c00022c2c00022b54000228aa0002277e000225ba000224ba0002227a0002219a00021ef600021dbe00021c5600021b0600021866000217a60002154e000214460002128a0002113e00020ed600020dfe00020c4e00020b06000209860002083c000205a80002050800020276000201620001ffb20001fe720001fc6a0001fb920001f9060001f7c20001f65a0001f56a0001f3260001f24e0001efc80001eea80001ed580001ec500001e9ce0001e8fa0001e67a0001e57a0001e3d60001e2be0001e0c60001dff60001ddfe0001dcc20001db1e0001d9e60001d7700001d6e00001d4a00001d3680001d2000001d0c80001ced40001ce140001cc040001cace0001c9420001c8520001c5e80001c51c0001c2b40001c1c40001c0840001bf520001bcee0001bc2e0001ba060001b9160001b7c60001b6a60001b4480001b3800001b1c80001b09c0001af100001ae140001abbc0001ab1c0001a8c60001a7be0001a6320001a50a0001a38a0001a2d60001a08600019f6600019dde00019cf600019ada00019a32000197e8000196c4000195a4000194840001927c000191bc00018fd000018ef000018d7000018c6000018a2000018960000187a8000186b80001853c0001844c000182120001818200017f4a00017e3200017cee00017bd400017a140001795c0001772a00017612000174d2000174120001721a0001716600016f3a00016e2600016d0600016bf200016a1e0001696e00016776000166ae0001654600016436000162140001618400015fd400015ed400015d6c00015c5e00015a42000159b20001580e000157020001559e00015496000152ee0001523e0001505e00014f8600014e2a00014d5a00014b6000014ac0000148e0000147da000146ea000145e6000143dc000143340001412c0001406c00013f1400013e3c00013c7000013bc800013a3000013930000137ec000136ec0001353c000134bc000132c0000131c40001308c00012fb000012e2000012d9000012b9a00012aa0000129540001288c0001269a000125f60001245200012362000122720001219a00011fda00011f3a00011d5000011ca800011b6400011a740001188e000117ec0001166c000115900001148800011398000111e80001116800010f8a00010e9c00010d6400010ca400010b3c00010aa0000108fc00010814000106dc000106240001049800010408000102360001014e0001005e0000ff7e0000fdb00000fd380000fb6c0000fabc0000f99c0000f8b80000f6f00000f6600000f5400000f45e0000f3320000f2520000f0c20000f04a0000ee8a0000edca0000eca20000ebc40000ea640000e9d40000e81a0000e75a0000e65e0000e5be0000e4080000e3780000e1ec0000e1140000e0340000df800000ddd00000dd400000db920000daea0000d9fa0000d9260000d7be0000d7320000d5f20000d5220000d40e0000d33c0000d1980000d1380000cf960000cee20000cdce0000cd0e0000cbc60000cb420000c9e60000c91a0000c80a0000c76a0000c5d20000c5520000c3ea0000c3420000c26a0000c1a20000c03a0000bfb60000be260000bd860000bcae0000bbe80000ba5c0000b9e40000b8ac0000b7e80000b6e40000b63c0000b4dc0000b47c0000b2f80000b2380000b13c0000b07c0000af8c0000af0c0000ad8e0000acd00000abd40000ab440000a9ca0000a95e0000a80e0000a7560000a68e0000a5ee0000a47a0000a4020000a2ca0000a23a0000a14a0000a09a00009f2c00009eb400009d9400009d0400009c2800009b7400009a1e000099be00009858000097a6000096e6000096360000951e000094aa0000934a000092aa000091d20000915a00008ffe00008f8e00008e3400008d8800008cd800008c3000008b0a00008a9e00008972000088f2000088120000877600008626000085c6000084be00008418000083400000829c000081520000810200007fee00007f4e00007e7600007dd400007ce400007c7800007b5800007ad400007a00000079800000786800007800000076c40000762800007598000074fc000073c4000073640000722e000071b6000070ea0000707200006f4000006ee000006df000006d6000006c9800006c0200006b0600006ab6000069ae0000691a00006866000067d6000066ee0000669a00006576000064e600006426000063b6000062a60000624600006156000060de0000604e00005fc200005ea800005e4c00005d3400005cd400005c2000005b9600005a8200005a2a00005962000058da0000584a000057ca000056bc0000567400005568000054e400005434000053c8000052f8000052a8000051a200005120000050780000501800004f4000004eec00004dec00004d6c00004cec00004c6e00004b9200004b4a00004a50000049ec00004948000048d0000047f8000047a80000470000004688000045e60000457800004488000044480000435a000042fa0000425e000041ea00004132000040ea0000400200003f9200003f1a00003ec200003dde00003d9600003cb400003c4400003bcc00003b6c00003a8e00003a460000398600003936000038a60000383a000037860000373e000036960000362c000035a000003538000034660000343600003382000033220000329e000032380000319800003158000030b00000304c00002fc800002f7800002eb200002e7600002db200002d5e00002cfe00002c9e00002bde00002b9e00002ae000002a9800002a2c000029d000002930000028f4000028640000280c000027940000274c0000269800002668000025b60000255e000024ea0000249a00002422000023ea0000233e000022ea0000227e0000223e000021a200002172000020cc0000207a0000202a00001fda00001f3800001f0200001e7e00001e3e00001dd600001d8800001cec00001cbc00001c4400001c0800001ba800001b6000001aca00001aa200001a0e000019c6000019720000192a000018ba0000188a00001812000017cc0000177000001740000016b60000168a00001602000015c20000157a00001538000014cc000014a400001422000013f20000139e0000135e000012e0000012bc000012580000121c000011cc000011900000112200001102000010a2000010680000102000000fe800000f9000000f6c00000efc00000ecc00000e8400000e5c00000df000000dcc00000d6200000d2e00000cfe00000cce00000c6800000c4800000be400000bbc00000b8000000b5600000af600000ad600000a8e00000a6000000a24000009f8000009b0000009980000094000000918000008e0000008b6000008760000085e0000080c000007e4000007ae0000078e0000074000000728000006ec000006c8000006a00000067c000006340000061c000005d6000005be0000059200000572000005300000051c000004ec000004cc000004a80000048a0000044e0000043e00000404000003e8000003c4000003ac00000384000003720000033e0000032600000306000002f2000002c8000002b80000028a000002740000025c000002480000021e00000212000001ea000001da000001c2000001b00000018c0000018000000168000001580000014400000134000001160000010e000000f2000000e6000000d4000000c8000000b4000000ac000000960000008c000000800000007800000066000000600000005000000048000000400000003a0000002e0000002a000000200000001c00000016000000120000000c0000000a0000000600000004000000020000000100000000

set_option maxRecDepth 16384 in
private theorem smallT_2 : Covers (small prefixT) 2 1267 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem smallT_1267 : Covers (small prefixT) 1267 2081 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem smallT_2081 : Covers (small prefixT) 2081 2737 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem smallT_2737 : Covers (small prefixT) 2737 3301 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem smallT_3301 : Covers (small prefixT) 3301 3804 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem smallT_3804 : Covers (small prefixT) 3804 4097 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
theorem prefixT_eq : ∀ i ≤ 4096, prefixT i = T i :=
  small_eq (by decide +kernel) (by decide +kernel) (smallT_2 |>.join smallT_1267 |>.join smallT_2081 |>.join smallT_2737 |>.join smallT_3301 |>.join smallT_3804)

set_option maxRecDepth 16384 in
private def quot4100000 : ℕ → ℕ := at48 0x0000004dfc8a0000004e21a60000004e48320000004e723c0000004e953c0000004ebd480000004ee6240000004f0b600000004f43440000004f656c0000004f916a0000004fb77a0000004fdc46000000500de2000000503312000000505b9000000050831200000050a91a00000050ded80000005105d80000005130080000005156a800000051847400000051ad3000000051d18e000000520932000000522f3a000000525a380000005286e400000052af7400000052d8d400000053103600000053348e000000535c3a0000005390d400000053b68400000053ee00000000541080000000543e76000000546a4400000054922000000054c9c600000054f35e0000005522b8000000554bde00000055818e00000055ad2e00000055d96e00000056012e00000056392e0000005662b600000056907200000056bb2200000056f0d0000000572374000000574af400000057850200000057a83a00000057de1a00000058133e000000583c48000000586caa00000058a19a00000058cca000000058fd300000005935d4000000595ca400000059928200000059ca7e00000059f1d60000005a20480000005a59280000005a8c440000005ab42c0000005aeec60000005b1e820000005b53560000005b89c20000005bae020000005bebd60000005c1ad60000005c525e0000005c852c0000005cbf640000005ce7c00000005d176e0000005d509c0000005d85a40000005dbdb80000005deedc0000005e27720000005e580c0000005e8ff40000005ec8ea0000005eff440000005f301c0000005f6bba0000005f9c060000005fd262000000600a500000006042e000000060734000000060ad5800000060e10a000000611948000000615ac400000061904600000061ca6c00000061fb2800000062373c0000006268be00000062a28200000062e272000000631ba00000006353000000006384ec00000063c84c0000006404c000000064358800000064726600000064b35e00000064ebb00000006523c400000065648400000065986000000065d544000000661a46000000664be00000006684fc00000066c92400000066ffbc0000006742cc000000677f6200000067b18200000067f6020000006832ba0000006873a800000068a78800000068eb5e00000069277c000000696a9e00000069a4ca00000069e77e0000006a2c4c0000006a68da0000006aab5a0000006ae0260000006b25880000006b67b00000006ba8140000006bec120000006c308a0000006c66dc0000006ca8480000006ced920000006d325a0000006d6ffa0000006db6aa0000006dfb5e0000006e3f640000006e78340000006ebd780000006f07040000006f4aea0000006f91300000006fd598000000701c00000000705890000000709f8400000070e71a000000712e300000007171f600000071b9b400000072011c0000007245f0000000728f2600000072d4c2000000731bd60000007362a800000073a99400000073f94a000000743eb6000000748a2800000074d068000000751aae00000075609e00000075a54200000075fcca0000007641b600000076895000000076d1b2000000771b98000000776dc400000077b43200000077fb8000000078576600000078a0ec00000078e7e200000079385400000079800c00000079db320000007a24e60000007a6c6e0000007ac1fe0000007b09780000007b60900000007ba8fa0000007bfaa00000007c44860000007ca3ae0000007cec120000007d3afa0000007d97be0000007de3ee0000007e34920000007e80360000007ed6640000007f2ac20000007f783e0000007fd3ea0000008023aa00000080833600000080cd5a0000008120fe000000817c4800000081ce40000000822d7a000000827ef400000082ca080000008327b8000000837f4c00000083d71a000000842bee00000084891400000084df3c000000853df400000085926e00000085eba2000000863fe400000086a25600000086f7ca00000087556600000087abc4000000880f9200000088714200000088c30e000000892514000000897fb800000089e2f80000008a41e80000008a96c60000008af86c0000008b5bd60000008bb4d40000008c12fc0000008c7f1e0000008cd65c0000008d3c200000008d9c920000008e09520000008e60780000008ec73c0000008f26500000008f94ae0000008febca0000009052fe00000090b6d0000000911fca00000091877200000091e064000000924a6400000092ba0e0000009316c600000093868e00000093f0b40000009458fa00000094b624000000951f68000000958eb800000095f67c00000096656800000096d4b2000000973a7600000097ac180000009817d000000098821000000098eec0000000995fca00000099cb0c0000009a35480000009aa9f20000009b125c0000009b7ee20000009bfe740000009c71f80000009cdf4c0000009d4d840000009dc24a0000009e35fc0000009ea1120000009f28260000009f9092000000a00660000000a08268000000a0e934000000a17244000000a1dd7a000000a25522000000a2cdf0000000a34fa4000000a3cbfc000000a4368c000000a4be08000000a529b0000000a5a544000000a62754000000a6a886000000a71c74000000a7a1e8000000a81b28000000a8a1c6000000a91fbc000000a9a4c2000000aa20d2000000aaa46a000000ab25c0000000aba9fe000000ac2bdc000000acaed0000000ad2c94000000adb3d4000000ae324c000000aebb60000000af389a000000afc5ac000000b04f80000000b0d1ca000000b16376000000b1ede2000000b26b14000000b30394000000b38cc0000000b41b64000000b49a36000000b5321a000000b5bcda000000b653ec000000b6d7ce000000b768c4000000b7fba8000000b886fa000000b9211c000000b9b108000000ba332e000000bacd98000000bb659c000000bbf8be000000bc9302000000bd2cf6000000bdc042000000be59f4000000bef414000000bf86cc000000c021d2000000c0be96000000c155c4000000c1ed58000000c29b3c000000c33870000000c3d386000000c469c0000000c511e6000000c5a9ea000000c65c62000000c6f476000000c79e30000000c837b4000000c8eb52000000c98376000000ca3006000000cac8f4000000cb7f88000000cc2454000000ccd1ee000000cd747c000000ce1b6c000000ced2a8000000cf7830000000d02a5c000000d0dc16000000d18df6000000d235e2000000d2f014000000d39918000000d44a26000000d4f8d2000000d5bc76000000d67380000000d71d3e000000d7d4a8000000d89c54000000d94790000000da03f8000000dabd50000000db8346000000dc3552000000dcfb48000000ddb6a8000000de75a8000000df3bd0000000e0074a000000e0b03c000000e177e6000000e242ae000000e30394000000e3cc52000000e49658000000e55e6c000000e62a90000000e6ec72000000e7b93a000000e89d76000000e9658e000000ea2d3e000000eb0764000000ebd27e000000ec9df0000000ed792a000000ee45c2000000ef1eb6000000efeaec000000f0ce88000000f1a87e000000f28ee0000000f360d2000000f43c12000000f51c60000000f5f628000000f6dcd0000000f7b976000000f8a4cc000000f985ea000000fa62c8000000fb40da000000fc39ba000000fd21c4000000fe0130000000fef62e000000ffe2d600000100d8f800000101bdf000000102b2aa000001039f9800000104992e0000010590c200000106729e000001076922000001086c440000010967b00000010a612c0000010b5ff40000010c56700000010d532e0000010e66960000010f6ed8000001106ad40000011164840000011272580000011375dc000001148acc00000115880600000116959600000117b4e800000118b34000000119c7380000011adf400000011bf36a0000011d0e380000011e1ede0000011f3ade000001205472000001216e9a000001229d8000000123b11000000124cf7e0000012600ec00000127144e0000012843ba0000012964b80000012a9ca80000012bcd440000012cf8860000012e15440000012f4328000001307fec00000131af0600000132e3ec000001342eae000001356c1e00000136a17400000137e128000001391cdc0000013a523a0000013baa640000013ced080000013e2b9a0000013f844a00000140c38800000142211600000143644a00000144bbec0000014610f400000147660600000148aed60000014a182e0000014b79d40000014ce1100000014e2e460000014f95da00000150f8980000015260a400000153d08c000001553d1800000156aa98000001581e62000001598da60000015afe780000015c7fcc0000015df3f20000015f66b800000160f994000001627ba800000163ef9e0000016587e8000001670ec40000016897b80000016a20cc0000016bb7f80000016d474c0000016ee1fe000001707f0a000001720b3600000173add80000017555a600000176f8f80000017886bc0000017a36b00000017becce0000017d921e0000017f4026000001810f1800000182c3020000018476d600000186350800000187e6f400000189bc3a0000018b7f240000018d4f5e0000018f137a00000190ec2c00000192b770000001948e0e000001965e4a0000019848860000019a25d20000019c0faa0000019dfb080000019fcf60000001a1bad2000001a3b4fc000001a5a14e000001a7b268000001a9a430000001ab9bf0000001ada228000001afb4c8000001b1aa12000001b3bb80000001b5cc78000001b7d556000001b9f924000001bc23da000001be3112000001c06234000001c280c6000001c4b394000001c6ebd0000001c91a74000001cb54ac000001cd8944000001cfd42e000001d210d4000001d46ff8000001d6af22000001d8f8ea000001db5ef8000001ddb1fe000001e00f18000001e285b4000001e4dc26000001e756a0000001e9ba22000001ec38f4000001eeb322000001f12fea000001f3b970000001f647d8000001f8c716000001fb7452000001fdf186000002008ac600000203371400000205fb0e0000020892ae0000020b43800000020e09e400000210c7ca000002136e86000002163a720000021922080000021bfa240000021ec21a000002219e3e0000022493b60000022786ce0000022a78660000022d5e84000002305d6a000002336f0c0000023680620000023990be0000023ca9ae0000023fc23400000242df90000002460b7600000249265e0000024c737e0000024fac7a00000252e91a000002565060000002598a380000025cee1c00000260505200000263b7f00000026724c20000026ab7c60000026e25ce00000271a3e400000275401c00000278c4640000027c7bbe000002801b9600000283c4b60000028785dc0000028b44c80000028f12a800000292d9c400000296c0fe0000029a96f20000029e8cca000002a2649c000002a66eee000002aa75c6000002ae858e000002b2969a000002b6a954000002baea74000002bf198c000002c367bc000002c7970a000002cbfa2e000002d057b8000002d4c476000002d92342000002dd8f86000002e22918000002e6b7c0000002eb522e000002efe3de000002f49ef4000002f967a8000002fe21160000030318d400000307dc740000030cc5a800000311b75e00000316ce3c0000031bec8a0000032105d00000032629b20000032b4652000003308f7400000335da320000033b52ce0000034098a4000003461cb40000034b923800000351466000000356dcd00000035c9e0c0000036239ba00000368269a0000036df32c00000373d75800000379e4d80000037feb500000038609f80000038c3e5c0000039284de00000398cd700000039f098e000003a5723c000003abfec4000003b2900e000003b92c60000003bfcaec000003c69920000003cd7748000003d4818a000003db528e000003e27048000003e9a5e0000003f0dcf2000003f82ba0000003ff97120000040713300000040e8d0e0000041620520000041dda5200000425aba80000042d8dfc000004357b720000043d7cd200000445a3ee0000044df68400000456356a0000045eb3d0000004673b960000046fbd440000047872040000048172260000048a514c0000049351c40000049c7f8e000004a5b3d6000004af0586000004b881fa000004c21184000004cbaef6000004d58acc000004df8a16000004e97c1a000004f3baae000004fdfe7a000005084f0200000512d99a0000051da1180000052858f200000533544a0000053e6a1800000549a7e800000554dd5e0000056052f60000056c1e8800000577cc1400000583afd00000058ff4fe0000059c1220000005a89464000005b502e0000005c1db4c000005cebae0000005dbcd56000005e917ec000005f677780000060415c800000611e43a0000061fd58a0000062dfd240000063c5f900000064ad73400000659b22200000668a11000000677c4a60000068717e800000696ae48000006a6658c000006b66816000006c6d012000006d74ad0000006e7f1bc000006f8f6240000070a290c0000071b742a0000072d22ec0000073f527c000007517c7c00000764184c00000776e52200000789d8f40000079d3b5e000007b0f61a000007c4de76000007d901a8000007ed8e3400000802699e00000817adac0000082d1ec40000084308fe000008590f100000086fa8fc00000886bb2a0000089de244000008b5ae86000008cdca44000008e61b0a000008fed27800000918224200000931c55a0000094bd5da00000966654a000009816da80000099ccf06000009b89184000009d504b6000009f1ca1e00000a0f57e200000a2d1eb000000a4b8f0e00000a6a3a7800000a89c47c00000aa9e10800000aca60ea00000aeb6f2400000b0d582000000b2fd18c00000b52ddba00000b7699ee00000b9ac73a00000bbfd08a00000be5bbc600000c0bffe200000c333d0a00000c5b15f600000c83dfae00000cad3e8a00000cd795ee00000d02b19600000d2e93c800000d5b837a00000d894af000000db7b83400000de75b9e00000e182fd800000e49c7ca00000e7c1b2e00000eb00d0a00000ee4d7ee00000f1ac8c400000f51cd7600000f89dafc00000fc342f200000ffe0df20000103a3d86000010777aac000010b5fb30000010f6340a00001137d2480000117a8404000011bf331e000012055e6e0000124d063c00001296d1f6000012e1fa820000132f055c0000137de8d6000013cea2ae000014218f64000014762d00000014cd55760000152644a600001581bcd6000015df6c840000163f7ac4000016a2082c000017075cfc0000176f1bea000017da1cc600001847af72000018b7b7d80000192b53d6000019a22d5600001a1c134400001a99e85c00001b1b1b2e00001b9fe50a00001c28b04400001cb511c800001d460e0800001ddb2b5a00001e74d3a000001f132cce00001fb5f4de0000205e73c20000210be91e000021bee9ca00002277e272000023369074000023fbabb0000024c6ef860000259979e0000026732ce800002753b7620000283cc0f00000292db4d800002a27635400002b29d9f400002c35aef600002d4b862800002e6b839200002f9654da000030cc65fe0000320f22dc0000335df3e4000034ba945e000036246c420000379dfcf400003926a4fe00003abfe90c00003c6a7b1400003e27b95000003ff84bec000041dd739c000043d8866e000045eae374000048154be200004a5aae9000004cbbf83800004f3b055a000051d9971200005499c02c0000577de0cc00005a88bc1a00005dbd0a240000611e1206000064ae2a72000068714af600006c6bdb68000070a1d7dc00007517d388000079d2bdbe00007ed8bba20000842f3db6000089df414800008fee32b400009666a85600009d5003e00000a4b69b5a0000aca782440000b52d63c20000be59c6780000c83c65f20000d2e9663c0000de7736000000eaff13f80000f89db77200010775811a000117aaa6e60001296c260e00013ceb16ce0001526521dc00016a23c08e00018476ea620001a1c5beae0001c2873e780001e74b728e000210bf926200023fb8256a0002754024b20002b29ba0e80002f965303000034ba688200003abfdd65000041dd446ee0004a5ae71a20005499780f0000611de913e00070a1cc9e2000842fa946e0009d5027852000be59541ca000eaff860c2001296b6616000184775ba3400210bf079ba002f964f6ca0004a5add4d6e00842fb2d96401296b63315e04a5ad96344c000000000000

set_option maxRecDepth 16384 in
private theorem check4100000_1 : Covers (large 4100000 4096 prefixT quot4100000) 1 84 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem check4100000_84 : Covers (large 4100000 4096 prefixT quot4100000) 84 308 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem check4100000_308 : Covers (large 4100000 4096 prefixT quot4100000) 308 666 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem check4100000_666 : Covers (large 4100000 4096 prefixT quot4100000) 666 1001 :=
  covers_of_check (by decide +kernel)

set_option maxRecDepth 16384 in
theorem anchor4100000 : T 4100000 = 5109628417100 :=
  anchor (t := quot4100000) prefixT_eq (by decide) (by decide) (by decide)
    (check4100000_1 |>.join check4100000_84 |>.join check4100000_308 |>.join check4100000_666) (by decide +kernel)

end FareyThinV2

end AnchorsMod

section SeparateMod

namespace FareyThinV2
open FareyThin

/-- At the higher orders, evaluate the positive and negative quotient sums
    in separate kernel checks so that their packed rows need not coexist. -/
private theorem extendOne {c l n s t : ℕ} (a b D w P N : ℕ)
    (h : reachedV2 c l n s)
    (hp : let m := fastRecipOps.prep a b D
          fastRecipOps.evalPos m t = fastRecipOps.evalPos m s + P)
    (hm : let m := fastRecipOps.prep a b D
          fastRecipOps.evalNeg m t = fastRecipOps.evalNeg m s + N)
    (hz : 3000 ≤ a ∧ fastPhi (n+1) = w ∧ s+w=t ∧
          fastRecipOps.okBound (fastRecipOps.prep a b D) a b D s t = true ∧
          win (n+1) a b s t = true ∧
          99*w + 500*(N + tailDmin a b D (n+1) t) ≤ 500*P) :
    reachedV2 c l (n+1) t := by
  obtain ⟨ha, hf, he, hb, hw, hpay⟩ := hz
  refine extendBand fastRecipSound a b D 1 h ?_
  simp only [checkBand, loopBand, acceptHoisted, paidHoisted, nAdd, nMul,
    Nat.ble_eq, Nat.beq_eq, Bool.and_eq_true, Bool.or_eq_true, hf, he]
  refine ⟨⟨ha, trivial, Or.inr ⟨⟨hb, hw⟩, ?_⟩⟩, trivial⟩
  dsimp only at hp hm
  rw [hp, hm]
  omega

end FareyThinV2

end SeparateMod

namespace FareyThinV2

private theorem reach4100000 : reachedV2 32000 4100000 4100000 5109628417100 :=
  initV2 32000 anchor4100000

set_option maxRecDepth 16384 in
private theorem reach4114109 : reachedV2 32000 4100000 4114109 5144856647324 := by
  have h0 : reachedV2 32000 4100000 4103000 5117108962054 := extendEmptyBand 3000 reach4100000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4106000 5124594444240 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4109000 5132085361994 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4112000 5139582285506 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2109 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4114110 : reachedV2 32000 4100000 4114110 5144857430684 :=
  extendOne 1250539 2268227 7027 783360 233020 46956 reach4114109 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4123349 : reachedV2 32000 4100000 4123349 5167992657928 := by
  have h0 : reachedV2 32000 4100000 4115000 5147084464554 := extendEmptyBand 890 reach4114110 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4118000 5154592034202 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4121000 5162104926978 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 2349 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4123350 : reachedV2 32000 4100000 4123350 5167993464328 :=
  extendOne 1253348 2273321 6947 806400 240033 48431 reach4123349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4125659 : reachedV2 32000 4100000 4125659 5173784817374 := by
  have h0 : reachedV2 32000 4100000 4124000 5169623694336 := extendEmptyBand 650 reach4123350 (by decide +kernel)
  exact extendEmptyBand 1659 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4125660 : reachedV2 32000 4100000 4125660 5173785612254 :=
  extendOne 1254050 2274595 7039 794880 236180 47752 reach4125659 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4130489 : reachedV2 32000 4100000 4130489 5185905803716 := by
  have h0 : reachedV2 32000 4100000 4127000 5177147644796 := extendEmptyBand 1340 reach4125660 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4130000 5184676869182 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 489 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4130490 : reachedV2 32000 4100000 4130490 5185906614724 :=
  extendOne 1255518 2277258 6871 811008 242139 48902 reach4130489 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4144139 : reachedV2 32000 4100000 4144139 5220238223680 := by
  have h0 : reachedV2 32000 4100000 4133000 5192212021516 := extendEmptyBand 2510 reach4130490 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4136000 5199752207504 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4139000 5207298790974 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4142000 5214849744250 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2139 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4144140 : reachedV2 32000 4100000 4144140 5220238984000 :=
  extendOne 1259667 2284784 7247 760320 226156 46090 reach4144139 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4153379 : reachedV2 32000 4100000 4153379 5243542815316 := by
  have h0 : reachedV2 32000 4100000 4145000 5222406667512 := extendEmptyBand 860 reach4144140 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4148000 5229969031558 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4151000 5237536347774 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 2379 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4153380 : reachedV2 32000 4100000 4153380 5243543621716 :=
  extendOne 1262476 2289878 6983 806400 239923 48308 reach4153379 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4162619 : reachedV2 32000 4100000 4162619 5266899072932 := by
  have h0 : reachedV2 32000 4100000 4154000 5245110082528 := extendEmptyBand 620 reach4153380 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4157000 5252688031940 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4160000 5260272863660 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 2619 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4162620 : reachedV2 32000 4100000 4162620 5266899871652 :=
  extendOne 1265284 2294972 7103 798720 237461 48167 reach4162619 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4169549 : reachedV2 32000 4100000 4169549 5284450706070 := by
  have h0 : reachedV2 32000 4100000 4163000 5267862719948 := extendEmptyBand 380 reach4162620 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4166000 5275457539356 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4169000 5283058117912 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 549 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4169550 : reachedV2 32000 4100000 4169550 5284451526870 :=
  extendOne 1267391 2298793 6959 820800 244668 49679 reach4169549 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4174169 : reachedV2 32000 4100000 4174169 5296167740610 := by
  have h0 : reachedV2 32000 4100000 4172000 5290664235654 := extendEmptyBand 2450 reach4169550 (by decide +kernel)
  exact extendEmptyBand 2169 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4174170 : reachedV2 32000 4100000 4174170 5296168535490 :=
  extendOne 1268795 2301340 7039 794880 236758 47631 reach4174169 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4196000 : reachedV2 32000 4100000 4196000 5351710087952 := by
  have h0 : reachedV2 32000 4100000 4175000 5298276105456 := extendEmptyBand 830 reach4174170 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4178000 5305892897350 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4181000 5313515600202 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4184000 5321143342274 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4187000 5328776925314 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4190000 5336415500262 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4193000 5344059850152 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4197269 : reachedV2 32000 4100000 4197269 5354948665096 :=
  extendEmptyBand 1269 reach4196000 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4197270 : reachedV2 32000 4100000 4197270 5354949488776 :=
  extendOne 1275817 2314076 7027 823680 244783 49406 reach4197269 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4201889 : reachedV2 32000 4100000 4201889 5366743495056 := by
  have h0 : reachedV2 32000 4100000 4199000 5359364741252 := extendEmptyBand 1730 reach4197270 (by decide +kernel)
  exact extendEmptyBand 2889 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4201890 : reachedV2 32000 4100000 4201890 5366744309136 :=
  extendOne 1277221 2316623 6991 814080 242589 48797 reach4201889 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4204199 : reachedV2 32000 4100000 4204199 5372645662606 := by
  have h0 : reachedV2 32000 4100000 4202000 5367026345920 := extendEmptyBand 110 reach4201890 (by decide +kernel)
  exact extendEmptyBand 2199 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4204200 : reachedV2 32000 4100000 4204200 5372646469006 :=
  extendOne 1277923 2317896 7151 806400 239597 48604 reach4204199 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4226000 : reachedV2 32000 4100000 4226000 5428509134698 := by
  have h0 : reachedV2 32000 4100000 4205000 5374692414666 := extendEmptyBand 800 reach4204200 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4208000 5382364262196 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4211000 5390041278960 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4214000 5397723844674 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4217000 5405412257292 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4220000 5413105360148 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4223000 5420804663804 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4234229 : reachedV2 32000 4100000 4234229 5449672128712 := by
  have h0 : reachedV2 32000 4100000 4229000 5436219678202 := extendEmptyBand 3000 reach4226000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4232000 5443934707412 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2229 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4234230 : reachedV2 32000 4100000 4234230 5449672923592 :=
  extendOne 1287051 2334453 7127 794880 237019 47755 reach4234229 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4241159 : reachedV2 32000 4100000 4241159 5467525101342 := by
  have h0 : reachedV2 32000 4100000 4235000 5451655922102 := extendEmptyBand 770 reach4234230 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4238000 5459382591324 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4241000 5467114289274 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 159 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4241160 : reachedV2 32000 4100000 4241160 5467525930782 :=
  extendOne 1289158 2338273 6997 829440 247327 49889 reach4241159 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4253339 : reachedV2 32000 4100000 4253339 5498974257050 := by
  have h0 : reachedV2 32000 4100000 4244000 5474851836568 := extendEmptyBand 2840 reach4241160 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4247000 5482594405444 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4250000 5490342885188 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4253000 5498096584766 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 339 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4253340 : reachedV2 32000 4100000 4253340 5498975086490 :=
  extendOne 1292860 2344989 7079 829440 246825 49947 reach4253339 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4257329 : reachedV2 32000 4100000 4257329 5509295989012 := by
  have h0 : reachedV2 32000 4100000 4256000 5505855739564 := extendEmptyBand 2660 reach4253340 (by decide +kernel)
  exact extendEmptyBand 1329 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4257330 : reachedV2 32000 4100000 4257330 5509296818452 :=
  extendOne 1294073 2347188 7079 829440 247051 50127 reach4257329 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4264259 : reachedV2 32000 4100000 4264259 5527246775930 := by
  have h0 : reachedV2 32000 4100000 4259000 5513620801924 := extendEmptyBand 1670 reach4257330 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4262000 5521390787052 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2259 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4264260 : reachedV2 32000 4100000 4264260 5527247582330 :=
  extendOne 1296179 2351009 7151 806400 240386 48587 reach4264259 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4269719 : reachedV2 32000 4100000 4269719 5541409830106 := by
  have h0 : reachedV2 32000 4100000 4265000 5529166801280 := extendEmptyBand 740 reach4264260 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4268000 5536947833626 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 1719 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4269720 : reachedV2 32000 4100000 4269720 5541410641114 :=
  extendOne 1297839 2354019 7187 811008 241205 48726 reach4269719 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4280429 : reachedV2 32000 4100000 4280429 5569244482456 := by
  have h0 : reachedV2 32000 4100000 4271000 5544734763730 := extendEmptyBand 1280 reach4269720 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4274000 5552526229710 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4277000 5560323798380 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4280000 5568127627196 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 429 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4280430 : reachedV2 32000 4100000 4280430 5569245311896 :=
  extendOne 1301094 2359924 7121 829440 246989 50107 reach4280429 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4294289 : reachedV2 32000 4100000 4294289 5605369086006 := by
  have h0 : reachedV2 32000 4100000 4283000 5575935121484 := extendEmptyBand 2570 reach4280430 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4286000 5583749750196 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4289000 5591568974656 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4292000 5599394252218 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2289 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4294290 : reachedV2 32000 4100000 4294290 5605369909686 :=
  extendOne 1305307 2367566 7229 823680 245002 50003 reach4294289 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4316000 : reachedV2 32000 4100000 4316000 5662190401776 := by
  have h0 : reachedV2 32000 4100000 4295000 5607224384618 := extendEmptyBand 710 reach4294290 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4298000 5615059871826 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4301000 5622901808798 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4304000 5630748529848 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4307000 5638601032072 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4310000 5646458459392 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4313000 5654321872334 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4316129 : reachedV2 32000 4100000 4316129 5662529814024 :=
  extendEmptyBand 129 reach4316000 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4316130 : reachedV2 32000 4100000 4316130 5662530643464 :=
  extendOne 1311946 2379607 7127 829440 247041 49657 reach4316129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4324319 : reachedV2 32000 4100000 4324319 5684040018882 := by
  have h0 : reachedV2 32000 4100000 4319000 5670064773236 := extendEmptyBand 2870 reach4316130 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4322000 5677944135284 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2319 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4324320 : reachedV2 32000 4100000 4324320 5684040848322 :=
  extendOne 1314435 2384122 7187 829440 246929 49962 reach4324319 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4346000 : reachedV2 32000 4100000 4346000 5741178251638 := by
  have h0 : reachedV2 32000 4100000 4325000 5685829208278 := extendEmptyBand 680 reach4324320 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4328000 5693720121216 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4331000 5701616117020 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4334000 5709517840128 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4337000 5717424655968 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4340000 5725336884248 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4343000 5733255440374 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4354349 : reachedV2 32000 4100000 4354349 5763259108096 := by
  have h0 : reachedV2 32000 4100000 4349000 5749107522776 := extendEmptyBand 3000 reach4346000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4352000 5757041538260 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2349 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4354350 : reachedV2 32000 4100000 4354350 5763259914496 :=
  extendOne 1323563 2400678 7253 806400 240617 48393 reach4354349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4356659 : reachedV2 32000 4100000 4356659 5769375479208 := by
  have h0 : reachedV2 32000 4100000 4355000 5764981589242 := extendEmptyBand 650 reach4354350 (by decide +kernel)
  exact extendEmptyBand 1659 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4356660 : reachedV2 32000 4100000 4356660 5769376324008 :=
  extendOne 1324265 2401952 7193 844800 251324 50928 reach4356659 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4358969 : reachedV2 32000 4100000 4358969 5775495368198 := by
  have h0 : reachedV2 32000 4100000 4358000 5772927183514 := extendEmptyBand 1340 reach4356660 (by decide +kernel)
  exact extendEmptyBand 969 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4358970 : reachedV2 32000 4100000 4358970 5775496197638 :=
  extendOne 1324968 2403226 7243 829440 246627 49651 reach4358969 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4382000 : reachedV2 32000 4100000 4382000 5836686289362 := by
  have h0 : reachedV2 32000 4100000 4361000 5780877400670 := extendEmptyBand 2030 reach4358970 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4364000 5788833911348 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4367000 5796795227488 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4370000 5804763155256 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4373000 5812735454464 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4376000 5820713860644 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4379000 5828697007786 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4384379 : reachedV2 32000 4100000 4384379 5843026594762 :=
  extendEmptyBand 2379 reach4382000 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4384380 : reachedV2 32000 4100000 4384380 5843027424202 :=
  extendOne 1332691 2417235 7229 829440 247613 50139 reach4384379 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4406000 : reachedV2 32000 4100000 4406000 5900795698364 := by
  have h0 : reachedV2 32000 4100000 4385000 5844680799940 := extendEmptyBand 620 reach4384380 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4388000 5852680524718 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4391000 5860686107678 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4394000 5868697228668 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4397000 5876713861760 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4400000 5884735374114 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4403000 5892762999150 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4408949 : reachedV2 32000 4100000 4408949 5908698403558 :=
  extendEmptyBand 2949 reach4406000 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4408950 : reachedV2 32000 4100000 4408950 5908699232998 :=
  extendOne 1340160 2430781 7331 829440 246816 49885 reach4408949 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4414409 : reachedV2 32000 4100000 4414409 5923341957896 := by
  have h0 : reachedV2 32000 4100000 4409000 5908834222184 := extendEmptyBand 50 reach4408950 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4412000 5916878201450 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2409 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4414410 : reachedV2 32000 4100000 4414410 5923342804616 :=
  extendOne 1341819 2433791 7237 846720 252133 50826 reach4414409 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4436000 : reachedV2 32000 4100000 4436000 5981425512732 := by
  have h0 : reachedV2 32000 4100000 4415000 5924927210842 := extendEmptyBand 590 reach4414410 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4418000 5932982013282 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4421000 5941041949350 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4424000 5949107605492 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4427000 5957179101348 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4430000 5965255326292 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4433000 5973337557016 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4444439 : reachedV2 32000 4100000 4444439 6004205900390 := by
  have h0 : reachedV2 32000 4100000 4439000 5989518471332 := extendEmptyBand 3000 reach4436000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4442000 5997616511954 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2439 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4444440 : reachedV2 32000 4100000 4444440 6004206729830 :=
  extendOne 1350947 2450348 7417 829440 246568 49918 reach4444439 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4466000 : reachedV2 32000 4100000 4466000 6062601554362 := by
  have h0 : reachedV2 32000 4100000 4445000 6005720612828 := extendEmptyBand 560 reach4444440 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4448000 6013830163370 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4451000 6021944833132 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4454000 6030065273562 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4457000 6038191553420 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4460000 6046323145102 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4463000 6054459296626 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4474469 : reachedV2 32000 4100000 4474469 6085617703108 := by
  have h0 : reachedV2 32000 4100000 4469000 6070749515072 := extendEmptyBand 3000 reach4466000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4472000 6078902561760 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2469 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4474470 : reachedV2 32000 4100000 4474470 6085618555588 :=
  extendOne 1360075 2466904 7349 852480 254158 51788 reach4474469 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4476779 : reachedV2 32000 4100000 4476779 6091903009340 := by
  have h0 : reachedV2 32000 4100000 4475000 6087061646362 := extendEmptyBand 530 reach4474470 (by decide +kernel)
  exact extendEmptyBand 1779 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4476780 : reachedV2 32000 4100000 4476780 6091903838780 :=
  extendOne 1360778 2468178 7433 829440 247092 50091 reach4476779 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4499000 : reachedV2 32000 4100000 4499000 6152527699852 := by
  have h0 : reachedV2 32000 4100000 4478000 6095225685440 := extendEmptyBand 1220 reach4476780 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4481000 6103395142368 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4484000 6111569893278 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4487000 6119750569652 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4490000 6127937318164 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4493000 6136128043272 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4496000 6144325439850 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4504499 : reachedV2 32000 4100000 4504499 6167578269024 := by
  have h0 : reachedV2 32000 4100000 4502000 6160735853552 := extendEmptyBand 3000 reach4499000 (by decide +kernel)
  exact extendEmptyBand 2499 h0 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4504500 : reachedV2 32000 4100000 4504500 6167579133024 :=
  extendOne 1369203 2483460 7331 864000 257797 52586 reach4504499 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4516049 : reachedV2 32000 4100000 4516049 6199247129926 := by
  have h0 : reachedV2 32000 4100000 4505000 6168949057698 := extendEmptyBand 500 reach4504500 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4508000 6177167592372 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4511000 6185392475640 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4514000 6193622113592 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2049 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4516050 : reachedV2 32000 4100000 4516050 6199247974726 :=
  extendOne 1372714 2489828 7433 844800 251459 50819 reach4516049 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4534529 : reachedV2 32000 4100000 4534529 6250086495092 := by
  have h0 : reachedV2 32000 4100000 4517000 6201857814792 := extendEmptyBand 950 reach4516050 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4520000 6210098176370 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4523000 6218344320552 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4526000 6226596407476 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4529000 6234853037004 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4532000 6243116104320 := extendEmptyBand 3000 h4 (by decide +kernel)
  exact extendEmptyBand 2529 h5 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4534530 : reachedV2 32000 4100000 4534530 6250087359092 :=
  extendOne 1378331 2500017 7349 864000 257117 51585 reach4534529 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4555319 : reachedV2 32000 4100000 4555319 6307528992592 := by
  have h0 : reachedV2 32000 4100000 4535000 6251384005456 := extendEmptyBand 470 reach4534530 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4538000 6259657778628 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4541000 6267936653762 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4544000 6276221701882 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4547000 6284511080316 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4550000 6292806395356 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4553000 6301107755754 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 2319 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4555320 : reachedV2 32000 4100000 4555320 6307529852752 :=
  extendOne 1384651 2511479 7411 860160 256282 51796 reach4555319 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4564559 : reachedV2 32000 4100000 4564559 6333143443488 := by
  have h0 : reachedV2 32000 4100000 4556000 6309413777890 := extendEmptyBand 680 reach4555320 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4559000 6317726134818 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4562000 6326042953158 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 2559 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4564560 : reachedV2 32000 4100000 4564560 6333144272928 :=
  extendOne 1387459 2516573 7573 829440 246775 49689 reach4564559 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4586000 : reachedV2 32000 4100000 4586000 6392779083870 := by
  have h0 : reachedV2 32000 4100000 4565000 6334366233786 := extendEmptyBand 440 reach4564560 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4568000 6342694457024 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4571000 6351028143452 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4574000 6359367700448 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4577000 6367712331240 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4580000 6376062492436 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4583000 6384418231580 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4594589 : reachedV2 32000 4100000 4594589 6416748360868 := by
  have h0 : reachedV2 32000 4100000 4589000 6401145497966 := extendEmptyBand 3000 reach4586000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4592000 6409517702170 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 2589 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4594590 : reachedV2 32000 4100000 4594590 6416749190308 :=
  extendOne 1396587 2533130 7639 829440 246781 49773 reach4594589 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4616000 : reachedV2 32000 4100000 4616000 6476691527690 := by
  have h0 : reachedV2 32000 4100000 4595000 6417895295732 := extendEmptyBand 410 reach4594590 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4598000 6426278034994 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4601000 6434666806412 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4604000 6443061012430 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4607000 6451460395578 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4610000 6459865164522 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4613000 6468275481076 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4640000 : reachedV2 32000 4100000 4640000 6544214501708 := by
  have h0 : reachedV2 32000 4100000 4619000 6485112379504 := extendEmptyBand 3000 reach4616000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4622000 6493539689402 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4625000 6501971606304 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4628000 6510409213732 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4631000 6518852612312 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4634000 6527300963944 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4637000 6535755701190 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4654649 : reachedV2 32000 4100000 4654649 6585602849926 := by
  have h0 : reachedV2 32000 4100000 4643000 6552680465868 := extendEmptyBand 3000 reach4640000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4646000 6561150656572 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4649000 6569626824674 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4652000 6578107902572 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2649 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4654650 : reachedV2 32000 4100000 4654650 6585603713926 :=
  extendOne 1414844 2566242 7607 864000 256749 51878 reach4654649 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4676000 : reachedV2 32000 4100000 4676000 6646157142562 := by
  have h0 : reachedV2 32000 4100000 4655000 6586594884210 := extendEmptyBand 350 reach4654650 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4658000 6595087942040 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4661000 6603585177866 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4664000 6612088859636 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4667000 6620597600050 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4670000 6629112286564 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4673000 6637631719766 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4700000 : reachedV2 32000 4100000 4700000 6714556458616 := by
  have h0 : reachedV2 32000 4100000 4679000 6654687738292 := extendEmptyBand 3000 reach4676000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4682000 6663223779932 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4685000 6671765768978 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4688000 6680313098694 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4691000 6688865796878 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4694000 6697423765338 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4697000 6705987115968 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4724000 : reachedV2 32000 4100000 4724000 6783305269460 := by
  have h0 : reachedV2 32000 4100000 4703000 6723130169718 := extendEmptyBand 3000 reach4700000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4706000 6731710621542 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4709000 6740296238090 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4712000 6748886955266 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4715000 6757483369802 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4718000 6766084847002 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4721000 6774693095140 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4748000 : reachedV2 32000 4100000 4748000 6852405130838 := by
  have h0 : reachedV2 32000 4100000 4727000 6791924012608 := extendEmptyBand 3000 reach4724000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4730000 6800547291374 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4733000 6809177196772 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4736000 6817810944388 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4739000 6826451197542 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4742000 6835097346780 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4745000 6843748088342 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4772000 : reachedV2 32000 4100000 4772000 6921854746400 := by
  have h0 : reachedV2 32000 4100000 4751000 6861066644016 := extendEmptyBand 3000 reach4748000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4754000 6869734401420 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4757000 6878407064708 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4760000 6887085721392 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4763000 6895770217472 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4766000 6904459371098 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4769000 6913154281648 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4774769 : reachedV2 32000 4100000 4774769 6929891006348 :=
  extendEmptyBand 2769 reach4772000 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4774770 : reachedV2 32000 4100000 4774770 6929891904908 :=
  extendOne 1451356 2632468 7639 898560 267328 54018 reach4774769 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4796000 : reachedV2 32000 4100000 4796000 6991654170110 := by
  have h0 : reachedV2 32000 4100000 4775000 6930560669964 := extendEmptyBand 230 reach4774770 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4778000 6939271309070 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4781000 6947987904608 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4784000 6956710584850 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4787000 6965438170792 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4790000 6974171868148 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4793000 6982909956266 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4820000 : reachedV2 32000 4100000 4820000 7061804000524 := by
  have h0 : reachedV2 32000 4100000 4799000 7000404082886 := extendEmptyBand 3000 reach4796000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4802000 7009158977276 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4805000 7017919464332 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4808000 7026685392406 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4811000 7035457267752 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4814000 7044233945470 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4817000 7053016274570 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4834829 : reachedV2 32000 4100000 4834829 7105324222148 := by
  have h0 : reachedV2 32000 4100000 4823000 7070597416534 := extendEmptyBand 3000 reach4820000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4826000 7079396668040 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4829000 7088200497460 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4832000 7097010870180 := extendEmptyBand 3000 h2 (by decide +kernel)
  exact extendEmptyBand 2829 h3 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4834830 : reachedV2 32000 4100000 4834830 7105325109188 :=
  extendOne 1469612 2665581 7723 887040 264322 53327 reach4834829 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4856000 : reachedV2 32000 4100000 4856000 7167685450808 := by
  have h0 : reachedV2 32000 4100000 4835000 7105825491154 := extendEmptyBand 170 reach4834830 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4838000 7114646803782 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4841000 7123472604754 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4844000 7132303924582 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4847000 7141141514336 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4850000 7149983477264 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4853000 7158832223750 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4880000 : reachedV2 32000 4100000 4880000 7238711260052 := by
  have h0 : reachedV2 32000 4100000 4859000 7176544806904 := extendEmptyBand 3000 reach4856000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4862000 7185408982870 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4865000 7194279267830 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4868000 7203154742842 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4871000 7212035025416 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4874000 7220921856118 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4877000 7229813587390 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4904000 : reachedV2 32000 4100000 4904000 7310086557154 := by
  have h0 : reachedV2 32000 4100000 4883000 7247613379062 := extendEmptyBand 3000 reach4880000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4886000 7256522040612 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4889000 7265436042784 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4892000 7274354658706 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4895000 7283279627622 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4898000 7292209918818 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4901000 7301145571274 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4928000 : reachedV2 32000 4100000 4928000 7381811963574 := by
  have h0 : reachedV2 32000 4100000 4907000 7319032973362 := extendEmptyBand 3000 reach4904000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4910000 7327985046364 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4913000 7336942284542 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4916000 7345905657198 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4919000 7354874196312 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4922000 7363847967676 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4925000 7372827231504 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4952000 : reachedV2 32000 4100000 4952000 7453888221570 := by
  have h0 : reachedV2 32000 4100000 4931000 7390802939704 := extendEmptyBand 3000 reach4928000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4934000 7399798014012 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4937000 7408799660382 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4940000 7417806379518 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4943000 7426818717810 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4946000 7435835984420 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4949000 7444858964206 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach4976000 : reachedV2 32000 4100000 4976000 7526313924498 := by
  have h0 : reachedV2 32000 4100000 4955000 7462922055418 := extendEmptyBand 3000 reach4952000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4958000 7471961584780 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4961000 7481006679156 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4964000 7490057189700 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4967000 7499113340030 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4970000 7508174632498 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4973000 7517241907824 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5000000 : reachedV2 32000 4100000 5000000 7599090523120 := by
  have h0 : reachedV2 32000 4100000 4979000 7535392062042 := extendEmptyBand 3000 reach4976000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 4982000 7544475340408 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 4985000 7553564118318 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 4988000 7562658280518 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 4991000 7571757550012 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 4994000 7580863893772 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 4997000 7589973731294 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5024000 : reachedV2 32000 4100000 5024000 7672216224260 := by
  have h0 : reachedV2 32000 4100000 5003000 7608211781542 := extendEmptyBand 3000 reach5000000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5006000 7617339410016 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5009000 7626471249922 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5012000 7635609159622 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5015000 7644752635916 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5018000 7653901926948 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5021000 7663057005522 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5048000 : reachedV2 32000 4100000 5048000 7745692901480 := by
  have h0 : reachedV2 32000 4100000 5027000 7681382132052 := extendEmptyBand 3000 reach5024000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5030000 7690552852402 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5033000 7699729154402 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5036000 7708911278478 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5039000 7718098512070 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5042000 7727291197220 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5045000 7736489639172 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5072000 : reachedV2 32000 4100000 5072000 7819519989278 := by
  have h0 : reachedV2 32000 4100000 5051000 7754902203724 := extendEmptyBand 3000 reach5048000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5054000 7764116598432 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5057000 7773336850912 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5060000 7782562540022 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5063000 7791793886382 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5066000 7801030385102 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5069000 7810272035318 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5096000 : reachedV2 32000 4100000 5096000 7893696472322 := by
  have h0 : reachedV2 32000 4100000 5075000 7828772657258 := extendEmptyBand 3000 reach5072000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5078000 7838031254608 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5081000 7847294640338 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5084000 7856564714054 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5087000 7865839325944 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5090000 7875119547120 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5093000 7884405190476 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5105099 : reachedV2 32000 4100000 5105099 7921911656010 := by
  have h0 : reachedV2 32000 4100000 5099000 7902993631836 := extendEmptyBand 3000 reach5096000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5102000 7912295088514 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5105000 7921603603302 := extendEmptyBand 3000 h1 (by decide +kernel)
  exact extendEmptyBand 99 h2 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5105100 : reachedV2 32000 4100000 5105100 7921912577610 :=
  extendOne 1551764 2814589 8093 921600 274274 55831 reach5105099 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5129000 : reachedV2 32000 4100000 5129000 7996261486416 := by
  have h0 : reachedV2 32000 4100000 5108000 7930916126968 := extendEmptyBand 2900 reach5105100 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5111000 7940234955316 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5114000 7949559008428 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5117000 7958888372192 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5120000 7968223977428 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5123000 7977563774908 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5126000 7986910087454 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5135129 : reachedV2 32000 4100000 5135129 8015384515640 := by
  have h0 : reachedV2 32000 4100000 5132000 8005618442968 := extendEmptyBand 3000 reach5129000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5135000 8014980741934 := extendEmptyBand 3000 h0 (by decide +kernel)
  exact extendEmptyBand 129 h1 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5135130 : reachedV2 32000 4100000 5135130 8015385448760 :=
  extendOne 1560892 2831145 8009 933120 278237 56196 reach5135129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5159000 : reachedV2 32000 4100000 5159000 8090076702120 := by
  have h0 : reachedV2 32000 4100000 5138000 8024348571520 := extendEmptyBand 2870 reach5135130 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5141000 8033722372572 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5144000 8043100620706 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5147000 8052485187008 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5150000 8061874503924 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5153000 8071270362988 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5156000 8080670278318 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5183000 : reachedV2 32000 4100000 5183000 8165523144654 := by
  have h0 : reachedV2 32000 4100000 5162000 8099488864402 := extendEmptyBand 3000 reach5159000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5165000 8108905244534 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5168000 8118328222016 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5171000 8127756194982 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5174000 8137189778970 := extendEmptyBand 3000 h3 (by decide +kernel)
  have h5 : reachedV2 32000 4100000 5177000 8146628646752 := extendEmptyBand 3000 h4 (by decide +kernel)
  have h6 : reachedV2 32000 4100000 5180000 8156072735926 := extendEmptyBand 3000 h5 (by decide +kernel)
  exact extendEmptyBand 3000 h6 (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem reach5200000 : reachedV2 32000 4100000 5200000 8219174746324 := by
  have h0 : reachedV2 32000 4100000 5186000 8174978155788 := extendEmptyBand 3000 reach5183000 (by decide +kernel)
  have h1 : reachedV2 32000 4100000 5189000 8184439177836 := extendEmptyBand 3000 h0 (by decide +kernel)
  have h2 : reachedV2 32000 4100000 5192000 8193905311518 := extendEmptyBand 3000 h1 (by decide +kernel)
  have h3 : reachedV2 32000 4100000 5195000 8203377649892 := extendEmptyBand 3000 h2 (by decide +kernel)
  have h4 : reachedV2 32000 4100000 5198000 8212854533252 := extendEmptyBand 3000 h3 (by decide +kernel)
  exact extendEmptyBand 2000 h4 (by decide +kernel)

end FareyThinV2

theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1.H4 := FareyThinV2.reach5200000.2
