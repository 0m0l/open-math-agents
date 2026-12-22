import OMAReductions.R_oeis_a376118_R1_H4_R1

/-! The length-23 census restricted to one or two symbols. One pass over the
packet checks both completeness of the pattern list and the returned primes.
Adapted from the length-17 machinery by @qma951654-ctrl in #180803.
-/

namespace CryptPrime

/-- Repeated squaring with a fixed recursion depth. The separate exponent bound is verified. -/
def powerMod (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | t+1, a, e =>
    if e = 0 then 1 % n else
    let b := powerMod n t (a*a % n) (e/2)
    if e % 2 = 0 then b else (a*b)%n

theorem powerMod_spec (n t a e : Nat) (h : e < 2^t) :
    ((powerMod n t a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powerMod, he, ZMod.natCast_mod]
  | succ t ih =>
    by_cases he : e = 0
    · simp [powerMod, he, ZMod.natCast_mod]
    rw [powerMod, if_neg he]
    have hd : e/2 < 2^t := by rw [pow_succ] at h; omega
    have ih' := ih (a*a%n) (e/2) hd
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod n), ← pow_mul] at ih'
    split
    next even =>
      rw [ih', show 2*(e/2)=e by omega]
    next odd =>
      rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_succ',
        show 2*(e/2)+1=e by omega]

def residue (n a e : Nat) := powerMod n 80 a e % n

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  rw [← powerMod_spec n 80 a e he, ZMod.val_natCast]
  rfl

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun t => (List.range 10).map fun a => a :: t

theorem in_assignments (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : ds ∈ assignments ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons a t ih =>
    exact List.mem_flatMap.mpr ⟨t, ih (fun v hv => h v (by simp [hv])),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (h a (by simp)), rfl⟩⟩

def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

def choices (key : List Nat) (k : Nat) := ((assignments k).filter
    (fun ds => decide ds.Nodup)).map (value key)

def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem digit_lt (p i : Nat) (h : i < (Nat.digits 10 p).length) : digit p i < 10 := by
  rw [digit, getD_is_get _ _ h]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem h)

structure Models (p : Nat) (key reps : List Nat) : Prop where
  len : key.length = (Nat.digits 10 p).length
  reps_ok : ∀ j : Fin reps.length, reps[j.val] < key.length
  keys_ok : ∀ i : Fin key.length, key[i.val] < reps.length
  labels : ∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)
  distinct : (reps.map (digit p)).Nodup

instance (p : Nat) (key reps : List Nat) : Decidable (Models p key reps) :=
  decidable_of_iff' (key.length = (Nat.digits 10 p).length ∧
    (∀ j : Fin reps.length, reps[j.val] < key.length) ∧
    (∀ i : Fin key.length, key[i.val] < reps.length) ∧
    (∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)) ∧
    (reps.map (digit p)).Nodup) ⟨fun h => ⟨h.len, h.reps_ok, h.keys_ok, h.labels, h.distinct⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem covers {p q : Nat} {key reps : List Nat} (m : Models p key reps) (same : SamePattern p q) :
    q ∈ choices key reps.length := by
  let ds := reps.map (digit q)
  have lq := m.len.trans same.1
  have digit_eq (i j : Nat) (hi : i < key.length) (hj : j < key.length) :
      digit p i = digit p j ↔ digit q i = digit q j :=
    same.2 i j (m.len ▸ hi) (m.len ▸ hj)
  have distinct : ds.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < reps.length := by simpa [ds] using i.isLt
    have hj : j.val < reps.length := by simpa [ds] using j.isLt
    have eq' : digit q (reps[i.val]) = digit q (reps[j.val]) := by simpa [ds] using eq
    have eqp := (digit_eq _ _ (m.reps_ok ⟨_,hi⟩) (m.reps_ok ⟨_,hj⟩)).mpr eq'
    have c := m.distinct.getElem_inj_iff (i := i.val) (j := j.val)
        (hi := by simpa using hi) (hj := by simpa using hj)
    exact Fin.ext (c.mp (by simpa using eqp))
  have all_digits : ∀ d ∈ ds, d < 10 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact digit_lt _ _ (lq ▸ m.reps_ok ⟨i,hi⟩)
  have belongs : ds ∈ assignments reps.length := by simpa [ds] using in_assignments ds all_digits
  apply List.mem_map.mpr
  refine ⟨ds, List.mem_filter.mpr ⟨belongs, by simpa using distinct⟩, ?_⟩
  rw [value, ← Nat.ofDigits_digits 10 q]
  congr 1
  apply List.ext_getElem (by simpa using lq)
  intro i hi hq
  have hx : i < key.length := by simpa using hi
  have hk : key[i] < reps.length := m.keys_ok ⟨i,hx⟩
  have hr : reps[key[i]] < key.length := m.reps_ok ⟨_,hk⟩
  have z := m.labels ⟨i,hx⟩
  rw [getD_is_get reps _ hk] at z
  have w := (digit_eq _ _ hx hr).mp z
  rw [digit, getD_is_get _ _ hq] at w
  simp only [List.getElem_map]
  rw [getD_is_get ds _ (by simpa [ds] using hk)]
  simpa only [ds, List.getElem_map] using w.symm

/-- The threshold discards only numbers shorter than the original digit pattern. -/
def boundedChoices (key : List Nat) (k : Nat) :=
  (choices key k).filter (fun q => decide (10^key.length ≤ 10*q))

def exclusions (p : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, d::ds => (x == p || (1 < d && d < x && x%d == 0)) && exclusions p xs ds
  | _, _ => false

theorem exclusion_sound {p q : Nat} (xs factors : List Nat) (ok : exclusions p xs factors = true)
    (mem : q ∈ xs) (prime : q.Prime) : q = p := by
  induction xs generalizing factors with
  | nil => simp at mem
  | cons x xs ih =>
    cases factors with
    | nil => simp [exclusions] at ok
    | cons d ds =>
      simp only [exclusions, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with rfl | ht
      · rcases ok.1 with h | ⟨⟨h1,h2⟩,h3⟩
        · exact h
        · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      · exact ih ds ok.2 ht

theorem term_of_cert {p : Nat} (key reps factors : List Nat) (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (m : Models p key reps)
    (check : exclusions p (boundedChoices key reps.length) factors = true) : IsTerm p := by
  refine ⟨hp, pal, fun q hq same => ?_⟩
  apply exclusion_sound _ _ check _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def signature (w : List Nat) := w.map w.idxOf

def mirror (w : List Nat) := w ++ w.dropLast.reverse

theorem signature_append (w v : List Nat) (h : ∀ d ∈ v, d ∈ w) :
    signature (w++v) = signature w ++ v.map w.idxOf := by
  simp only [signature, List.map_append]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem (h x hx)

theorem sig_snoc (w : List Nat) (d : Nat) :
    signature (w++[d]) = signature w ++ [w.idxOf d] := by
  simp only [signature, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · by_cases h : d ∈ w
    · simp [List.idxOf_append,h]
    · simp [List.idxOf_append,h]

theorem sig_mirror (w : List Nat) : signature (mirror w) = mirror (signature w) := by
  unfold mirror
  rw [signature_append _ _ (fun _ h => List.dropLast_subset _ (List.mem_reverse.mp h))]
  simp [signature, List.map_reverse, List.dropLast_eq_take, List.map_take]

/-- The first position of a new symbol is the current length. A reused symbol
has the same first position as one of the preceding symbols. -/
def keysOf : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (keysOf k).flatMap fun t => (t.eraseDups ++ [k]).map fun j => t ++ [j]

theorem sig_covered (w : List Nat) : signature w ∈ keysOf w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [keysOf,signature]
  | append_singleton w d ih =>
    simp only [List.length_append, List.length_singleton, sig_snoc]
    apply List.mem_flatMap.mpr
    refine ⟨signature w,ih,List.mem_map.mpr ⟨w.idxOf d,?_,rfl⟩⟩
    by_cases h : d ∈ w
    · have m : w.idxOf d ∈ signature w := List.mem_map.mpr ⟨d,h,rfl⟩
      simp [m]
    · simp [List.idxOf_eq_length h]

/-- Palindromes are determined by the half-word through the middle digit.
The take/drop argument also appears in @mariebks's PR 172373. -/
theorem rebuild {w : List Nat} {h : Nat} (pal : w.reverse = w) (len : w.length = 2*h+1) :
    mirror (w.take (h+1)) = w := by
  have cut : (w.take (h+1)).dropLast = w.take h := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
    simp
  have rev : (w.take h).reverse = w.drop (h+1) := by
    rw [List.reverse_take,pal,len,show 2*h+1-h=h+1 by omega]
  rw [mirror,cut,rev,List.take_append_drop]

theorem odd_key {p h : Nat} (term : IsTerm p) (len : (Nat.digits 10 p).length = 2*h+1) :
    ∃ t ∈ keysOf (h+1), signature (Nat.digits 10 p) = mirror t := by
  let half := (Nat.digits 10 p).take (h+1)
  have size : half.length=h+1 := by simp [half,List.length_take,len]; omega
  refine ⟨signature half,size ▸ sig_covered half,?_⟩
  rw [← sig_mirror,rebuild term.2.1 len]

theorem same_of_sig {p q : Nat} (eq : signature (Nat.digits 10 p) = signature (Nat.digits 10 q)) :
    SamePattern p q := by
  let u := Nat.digits 10 p
  let v := Nat.digits 10 q
  have e : signature u = signature v := eq
  have l : u.length=v.length := by simpa [signature] using congrArg List.length e
  refine ⟨l,?_⟩
  intro i j hi hj
  have labels (k : Nat) (h : k < u.length) :
      u.idxOf (u.getD k 0) = v.idxOf (v.getD k 0) := by
    have vlt : k<v.length := l ▸ h
    have x := congrArg (fun xs : List Nat => xs.getD k 0) e
    change (signature u).getD k 0 = (signature v).getD k 0 at x
    rw [getD_is_get _ _ (show k < (signature u).length by simpa [signature] using h),
        getD_is_get _ _ (show k < (signature v).length by simpa [signature] using vlt)] at x
    simpa only [signature, List.getElem_map, getD_is_get _ _ h, getD_is_get _ _ vlt] using x
  have hu : u.getD i 0 ∈ u := by rw [getD_is_get _ _ hi]; exact List.getElem_mem hi
  have hv : v.getD i 0 ∈ v := by rw [getD_is_get _ _ (l ▸ hi)]; exact List.getElem_mem _
  change u.getD i 0 = u.getD j 0 ↔ v.getD i 0 = v.getD j 0
  rw [← List.idxOf_inj hu,← List.idxOf_inj hv,labels i hi,labels j hj]

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def children (k : Nat) (t : List Nat) := (t.eraseDups ++ [k]).map fun j => t++[j]

def extensions : Nat → Nat → List Nat → List (List Nat)
  | _, 0, t => [t]
  | k, d+1, t => (children k t).flatMap (extensions (k+1) d)

theorem extensions_end (k d : Nat) (t : List Nat) :
    (extensions k d t).flatMap (children (k+d)) = extensions k (d+1) t := by
  induction d generalizing k t with
  | zero => simp [extensions]
  | succ d ih =>
    change ((children k t).flatMap (extensions (k+1) d)).flatMap (children (k+(d+1))) =
      (children k t).flatMap (extensions (k+1) (d+1))
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    rw [show k+(d+1) = (k+1)+d by omega]
    exact ih (k+1) s

theorem decomposeKeys (k r : Nat) : keysOf (k+r) = (keysOf k).flatMap (extensions k r) := by
  induction r with
  | zero => simp [extensions]
  | succ r ih =>
    change (keysOf (k+r)).flatMap (children (k+r)) = _
    rw [ih,List.flatMap_assoc]
    apply List.flatMap_congr
    intro t _
    exact extensions_end k r t

def Captures (keys : List (List Nat)) (hits : List Nat) :=
  ∀ t ∈ keys, ∀ p : Nat, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits

theorem fullFromPrefixes {k r h : Nat} {hits : List Nat} (hcount : h+1 = k+r)
    (allKeys : ∀ pre ∈ keysOf k, Captures (extensions k r pre) hits)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*h+1) : p ∈ hits := by
  obtain ⟨t,ht,hs⟩ := odd_key hp hl
  rw [hcount,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  exact allKeys pre hm t he p hp hs

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  rw [residue,ZMod.natCast_mod,powerMod_spec _ _ _ _ h]

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- A generator is encoded as its predecessor with an Elias gamma code. -/
def gamma (bits : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1,bits)
  | fuel+1, z => if (bits / 2^z) % 2 = 1 then
      (2^z + (bits / 2^(z+1)) % 2^z, bits / 2^(2*z+1))
    else gamma bits fuel (z+1)

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

structure Verified (n : Nat) where
  rest : Nat
  prime : n.Prime

structure VerifiedFactors (fs : List Nat) where
  rest : Nat
  primes : ∀ q ∈ fs, Nat.Prime q

def collect (check : (n : Nat) → Nat → Option (Verified n)) :
    (fs : List Nat) → Nat → Option (VerifiedFactors fs)
  | [],b => some ⟨b,by simp⟩
  | x::xs,b => do
    let v ← check x b
    let vs ← collect check xs v.rest
    return ⟨vs.rest, fun q h => (List.mem_cons.mp h).elim (fun he => he ▸ v.prime) (vs.primes q)⟩

/-- Try exactly the potential divisors 2 through the integer square root. -/
def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)

def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else if bits%2=1 then do
      let (a,args) := gamma (bits/2) 16 0
      let (small,r) := groupedPeel trial (n-1) []
      let (large,rest) := peelBig 32 r args
      let q := (small++large).foldl max 0
      let m := (n-1)/q
      let qb ← verify trial base fuel q rest
      let b := residue n (a+1) m
      if ok : pockTest n q b = true then
        pure ⟨qb.rest,pock_sound qb.prime ok⟩
      else none
    else Id.run do
      let (v,b) := gamma (bits/2) 16 0
      let a := v+1
      let (small,r) := groupedPeel trial (n-1) []
      let (large,tail) := peelBig 32 r b
      let fs := small++large
      match collect (verify trial base fuel) fs.eraseDups tail with
      | none => return none
      | some vs =>
        if ok : fusedTest n a fs = true then
          return some ⟨vs.rest, fusedPrime n a fs (fun q hq =>
            vs.primes q (by simpa using hq)) ok⟩
        else return none

/-- Any successful witness is a proof of actual primality. -/
theorem witnessed {trial : Trial} {base fuel n bits : Nat}
    (ok : (verify trial base fuel n bits).isSome = true) : n.Prime :=
  ((verify trial base fuel n bits).get ok).prime

end CryptPrime.Stream


namespace CompactPainting

def profile (w : List Nat) := w.map w.idxOf

theorem index_map (x : Nat) (w : List Nat) (f : Nat → Nat)
    (inject : ∀ y ∈ w, f y = f x → y = x) : (w.map f).idxOf (f x) = w.idxOf x := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a=x
    · subst a; simp
    · have ne : f a ≠ f x := fun e => h (inject a (by simp) e)
      have rest := ih (fun y hy => inject y (by simp [hy]))
      simp [List.idxOf_cons,ne,h,rest]

theorem profile_map (w : List Nat) (f : Nat → Nat)
    (inj : ∀ x ∈ w, ∀ y ∈ w, f x=f y → x=y) : profile (w.map f) = profile w := by
  simp only [profile,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact index_map x w f (fun y hy => inj y hy x hx)

theorem renumber (w : List Nat) : profile (w.map w.eraseDups.idxOf) = profile w :=
  profile_map w _ fun x hx y _ h => (List.idxOf_inj (by simpa using hx : x ∈ w.eraseDups)).mp h

def painted (key ds : List Nat) := key.map (fun j => ds.getD j 0)

def check (key ds : List Nat) :=
  let w := painted key ds
  decide ds.Nodup && key.all (fun i => i < ds.length) && w.all (fun d => d < 10) && w.getLastD 0 != 0

theorem correct (key ds : List Nat) (ok : check key ds = true) :
    profile (Nat.digits 10 (Nat.ofDigits 10 (painted key ds))) = profile key := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨nd,indices⟩,bounds⟩,last⟩ := ok
  have digits := Nat.digits_ofDigits 10 (by decide) (painted key ds)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp bounds v hv)) (fun hn => by
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some] using last)
  rw [digits]
  apply profile_map
  intro x hx y hy e
  have ix : x < ds.length := of_decide_eq_true (List.all_eq_true.mp indices x hx)
  have iy : y < ds.length := of_decide_eq_true (List.all_eq_true.mp indices y hy)
  change ds.getD x 0 = ds.getD y 0 at e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy, Option.getD_some] at e
  exact nd.getElem_inj_iff.mp e

end CompactPainting

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def rice (b : Nat) : Nat → Nat → Nat × Nat
  | 0,q => let (v,tail) := gamma b 32 0; (q*16+v-1,tail)
  | fuel+1,q => if b%2=0 then (q*16+(b/2)%16,b/32) else rice (b/2) fuel (q+1)

def symbols (t : List Nat) := t.map t.eraseDups.idxOf
def scanKey (t : List Nat) := mirror (symbols t)
def positions (t : List Nat) := t.eraseDups.map t.idxOf

def assignment (k rank : Nat) := ((List.range k).foldl (fun state j =>
  let ds := state.1
  let r := state.2
  let b := (9-j).factorial / (10-k).factorial
  let pool := if j=0 then [1,3,7,9] else (List.range 10).filter (fun a => !(ds.contains a))
  (ds++[pool.getD (r/b) 0],r%b)) (([] : List Nat),rank)).1

def fromRank (t : List Nat) (r : Nat) := value (scanKey t) (assignment t.eraseDups.length r)
def seed (t : List Nat) := value (scanKey t) ((List.range t.eraseDups.length).map (·+1))

def forward : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range 10).flatMap (fun a => (forward k).map fun ds => a::ds)

theorem forward_mem {k : Nat} {ds : List Nat} (h : ds ∈ assignments k) : ds ∈ forward k := by
  induction k generalizing ds with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ih ht,rfl⟩⟩

def forwardChoices (key : List Nat) (k : Nat) :=
  (((forward k).filter (fun ds => decide ds.Nodup)).map (value key)).filter
    (fun n => decide (10^key.length ≤ 10*n))

theorem forward_covers {p q : Nat} {key reps : List Nat} (m : Models p key reps)
    (same : SamePattern p q) (hp : q.Prime) : q ∈ forwardChoices key reps.length := by
  obtain ⟨ds,hd,eval⟩ := List.mem_map.mp (covers m same)
  obtain ⟨hd,distinct⟩ := List.mem_filter.mp hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds,List.mem_filter.mpr ⟨forward_mem hd,distinct⟩,eval⟩,?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len,same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hp.ne_zero

def divisorOK (n d : Nat) := decide (1<d ∧ d<n ∧ n%d=0)

theorem divisor_composite {n d : Nat} (ok : divisorOK n d = true) : ¬n.Prime := by
  intro hp
  obtain ⟨a,b,c⟩ := of_decide_eq_true (p := 1<d ∧ d<n ∧ n%d=0) ok
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero c) with e | e <;> omega

def smallFactors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def scan (exception : Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | x::xs,b =>
    if x==exception || smallFactors.any (divisorOK x) then scan exception xs b else
      let g := gamma b 80 0
      if divisorOK x g.1 then scan exception xs g.2 else none

theorem scan_sound {p q b rest : Nat} (xs : List Nat) (ok : scan p xs b = some rest)
    (mem : q ∈ xs) (hp : q.Prime) : q=p := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons a as ih =>
    rw [scan] at ok
    split at ok
    next h =>
      rcases List.mem_cons.mp mem with rfl | ht
      · simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
        rcases h with he | ⟨d,_,hd⟩
        · exact he
        · exact (divisor_composite hd hp).elim
      · exact ih ok ht
    next =>
      dsimp only at ok
      split at ok
      next h =>
        rcases List.mem_cons.mp mem with rfl | ht
        · exact (divisor_composite h hp).elim
        · exact ih ok ht
      next => contradiction

def gcdOfWeights (t : List Nat) := (List.range t.eraseDups.length).foldl (fun g j =>
  Nat.gcd g (Nat.ofDigits 10 ((scanKey t).map fun v => if v=j then 1 else 0))) 0

structure RowProof (t : List Nat) where
  rest : Nat
  hits : List Nat
  upper : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def absent {t : List Nat} (rest : Nat)
    (no : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → False) : RowProof t :=
  ⟨rest,[],fun p h s => (no p h s).elim,by simp⟩

def one {t : List Nat} (n rest : Nat) (hn : IsTerm n) (sig : signature (Nat.digits 10 n) = mirror t) :
    RowProof t :=
  ⟨rest,[n],fun p hp hz => List.mem_singleton.mpr
    ((hp.2.2 n hn.1 (same_of_sig (hz.trans sig.symm))).symm),
    fun p h => List.mem_singleton.mp h ▸ hn⟩

def twice {t : List Nat} (a b rest : Nat) (ha : a.Prime) (hb : b.Prime)
    (sa : signature (Nat.digits 10 a)=mirror t) (sb : signature (Nat.digits 10 b)=mirror t)
    (ne : a ≠ b) : RowProof t :=
  absent rest (fun p hp h => ne ((hp.2.2 a ha (same_of_sig (h.trans sa.symm))).trans
    (hp.2.2 b hb (same_of_sig (h.trans sb.symm))).symm))

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def emptyRow (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let a := seed t
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t then
    let d := gcdOfWeights t
    if 1<d && d<10^(key.length-1) then
      if hok : xs.all (fun n => divisorOK n d) = true then
        some (absent bits (fun n hn hs => divisor_composite
          (List.all_eq_true.mp hok n (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1)) hn.1))
      else none
    else match run : scan 0 xs bits with
      | none => none
      | some next => some (absent next (fun n hn hs => hn.1.ne_zero (scan_sound xs run
          (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1) hn.1)))
  else none

def singleRow (t : List Nat) (a : Nat) (pr : Verified a) : Option (RowProof t) :=
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t ∧
      (Nat.digits 10 a).reverse = Nat.digits 10 a then
    match run : scan a xs pr.rest with
    | none => none
    | some next => some (one a next ⟨pr.prime,h.2.2,fun q hq same =>
        scan_sound xs run (forward_covers h.1 same hq) hq⟩ h.2.1)
  else none


def rankValid (t : List Nat) (r : Nat) := CompactPainting.check (scanKey t) (assignment t.eraseDups.length r)

theorem rankShape {t : List Nat} {r : Nat} (canonical : signature t=t) (valid : rankValid t r = true) :
    signature (Nat.digits 10 (fromRank t r)) = mirror t := by
  have z := CompactPainting.correct _ _ valid
  change signature (Nat.digits 10 (fromRank t r)) = signature (scanKey t) at z
  have renames := CompactPainting.renumber t
  change signature (symbols t) = signature t at renames
  rw [z,scanKey,sig_mirror,renames,canonical]

def row (trial : Trial) (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let tag := bits%4
  let tail := bits/4
  if tag=0 then emptyRow t tail else
  let r₁ := rice tail 7 0
  let a := fromRank t r₁.1
  match verify trial 100000 64 a r₁.2 with
  | none => none
  | some pr =>
    if tag=1 then singleRow t a pr else
    if tag=2 then
      let r₂ := rice pr.rest 7 0
      let b := fromRank t (r₁.1+1+r₂.1)
      match verify trial 100000 64 b r₂.2 with
      | none => none
      | some qr =>
        if h : a≠b ∧ signature t=t ∧ rankValid t r₁.1 = true ∧ rankValid t (r₁.1+1+r₂.1) = true
        then some (twice a b qr.rest pr.prime qr.prime (rankShape h.2.1 h.2.2.1)
          (rankShape h.2.1 h.2.2.2) h.1) else none
    else none

structure BlockProof (keys : List (List Nat)) where
  rest : Nat
  hits : List Nat
  upper : ∀ t ∈ keys, ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def addRow {t ts} (r : RowProof t) (tail : BlockProof ts) : BlockProof (t::ts) :=
  ⟨tail.rest,r.hits++tail.hits,
   fun s hs p hp sig => (List.mem_cons.mp hs).elim
     (fun e => List.mem_append_left _ (r.upper p hp (e ▸ sig)))
     (fun m => List.mem_append_right _ (tail.upper s m p hp sig)),
   fun p hm => (List.mem_append.mp hm).elim (r.lower p) (tail.lower p)⟩

def runRows (trial : Trial) : (ts : List (List Nat)) → Nat → Option (BlockProof ts)
  | [],b => some ⟨b,[],by simp,by simp⟩
  | t::ts,b => do
    let r ← row trial t b
    let rest ← runRows trial ts r.rest
    return addRow r rest

end CryptPrime.Stream


namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def boundedFrame (trial : Trial) (ts : List (List Nat)) (answers : List Nat) (bits : Nat) :=
  match runRows trial ts bits with
  | none => false
  | some r => r.hits.all (fun n => answers.contains n) && r.rest==0

theorem boundedFrame_sound {trial : Trial} {keys : List (List Nat)} {ans : List Nat} {b : Nat}
    (h : boundedFrame trial keys ans b = true) : Captures keys ans := by
  unfold boundedFrame at h
  cases z : runRows trial keys b with
  | none => simp [z] at h
  | some r =>
    rw [z] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro t ht p hp eq
    simpa using List.all_eq_true.mp h.1 p (r.upper t ht p hp eq)

def checkGroup (trial : Trial) (answers : List Nat) (width : Nat) : List Nat → List (List Nat) → Bool
  | [],ts => ts.isEmpty
  | b::bs,ts => boundedFrame trial (ts.take width) answers b &&
      checkGroup trial answers width bs (ts.drop width)

theorem checkGroup_sound {trial : Trial} {answers : List Nat} {width : Nat} (bs : List Nat) (ts : List (List Nat))
    (ok : checkGroup trial answers width bs ts = true) : Captures ts answers := by
  induction bs generalizing ts with
  | nil =>
    have empty : ts=[] := by simpa [checkGroup] using ok
    subst ts
    intro t impossible
    simp at impossible
  | cons b bs ih =>
    simp only [checkGroup,Bool.and_eq_true] at ok
    intro t ht p hp he
    have hmem : t ∈ ts.take width ++ ts.drop width := by simpa only [List.take_append_drop] using ht
    rcases List.mem_append.mp hmem with m | m
    · exact boundedFrame_sound ok.1 t m p hp he
    · exact ih (ts.drop width) ok.2 t m p hp he

def readPrefix : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,b => if b ≤ 1 then [] else b%8 :: readPrefix k (b/8)

abbrev Entry := Nat × List Nat

def goodEntry (trial : Trial) (answers : List Nat) (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2 (extensions cut depth (readPrefix 10 e.1))

theorem prefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, goodEntry trial answers cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1) : p ∈ answers := by
  apply fullFromPrefixes eqLen _ hp hl
  intro pre hpre
  rw [← complete] at hpre
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hpre
  exact checkGroup_sound _ _ (all e he)

theorem goodAppend {α : Type} {f : α → Bool} {xs ys : List α}
    (l : ∀ x ∈ xs, f x = true) (r : ∀ x ∈ ys, f x = true) :
    ∀ x ∈ xs++ys, f x = true := fun x h => (List.mem_append.mp h).elim (l x) (r x)

def lowerCheck (trial : Trial) (n bits : Nat) :=
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  match row trial key bits with
  | none => false
  | some r => r.hits.contains n

theorem lowerCheck_sound {trial : Trial} {n bits : Nat} (ok : lowerCheck trial n bits = true) :
    IsTerm n := by
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  change (match row trial key bits with | none => false | some r => r.hits.contains n) = true at ok
  cases z : row trial key bits with
  | none => simp [z] at ok
  | some r =>
    rw [z] at ok
    exact r.lower n (by simpa using ok)

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem signature_card (w : List Nat) : (signature w).toFinset.card = w.toFinset.card := by
  classical
  have setEq : (signature w).toFinset = w.toFinset.image w.idxOf := by
    ext v
    simp [signature]
  rw [setEq]
  apply Finset.card_image_of_injOn
  intro x hx y _ eq
  exact (List.idxOf_inj (by simpa using hx : x ∈ w)).mp eq

theorem mirror_set (w : List Nat) : (mirror w).toFinset = w.toFinset := by
  ext x
  simp only [mirror,List.mem_toFinset,List.mem_append,List.mem_reverse]
  exact ⟨fun h => h.elim id (fun m => List.dropLast_subset w m),Or.inl⟩

theorem symbolsCount {p : Nat} {t : List Nat} (h : signature (Nat.digits 10 p) = mirror t) :
    (Nat.digits 10 p).toFinset.card = t.toFinset.card := by
  rw [← signature_card,h,mirror_set]

def selectGroup (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2
    ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card))

theorem selectedPrefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat} {mode : Nat → Bool}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  rw [← complete] at hm
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hm
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

end CryptPrime.Stream


namespace CryptPrime
open OMA.S_oeis_a376118

theorem prefix_subset {k d : Nat} {pre t : List Nat} (h : t ∈ extensions k d pre) :
    pre ⊆ t := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    exact h.symm ▸ (fun _ hx => hx)
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact fun _ hx => ih he (List.mem_append_left _ hx)

theorem keys_length {k : Nat} {pre : List Nat} (hp : pre ∈ keysOf k) : pre.length = k := by
  induction k generalizing pre with
  | zero => simpa [keysOf] using hp
  | succ k ih =>
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    simp [ih ht]

theorem take_extension {k d : ℕ} {pre t : List ℕ} (h : t ∈ extensions k d pre)
    (hk : pre.length = k) : t.take k = pre := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    subst t
    simp [← hk]
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    have hlen : (pre++[a]).length = k+1 := by simp [hk]
    have z := congrArg (List.take k) (ih he hlen)
    simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k), ← hk] using z

theorem sig_take (w : List Nat) (k : ℕ) : signature (w.take k) = (signature w).take k := by
  change (w.take k).map (w.take k).idxOf = (w.map w.idxOf).take k
  rw [← List.map_take]
  apply List.map_congr_left
  intro a ha
  have he : w.idxOf a = (w.take k).idxOf a := by
    conv_lhs => rw [← List.take_append_drop k w]
    exact List.idxOf_append_of_mem ha
  exact he.symm

theorem half_prefix {p j k : ℕ} {pre t : List ℕ} (hkey : signature (Nat.digits 10 p) = mirror t)
    (ht : t ∈ extensions k j pre) (hk : pre.length = k) (hkt : k ≤ t.length) :
    signature ((Nat.digits 10 p).take k) = pre := by
  rw [sig_take, hkey, mirror, List.take_append_of_le_length hkt, take_extension ht hk]

end CryptPrime

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem prefixCoverageOn {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true)
    (usePrefix : ∀ pre ∈ keysOf cut, ∀ t ∈ extensions cut depth pre,
      signature (Nat.digits 10 p) = mirror t → prefMode pre = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have hmem : pre ∈ (keysOf cut).filter prefMode :=
    List.mem_filter.mpr ⟨hm,usePrefix pre hm t he sig⟩
  rw [← complete] at hmem
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hmem
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

theorem eleven : IsTerm 11 := by
  refine ⟨by decide, by decide, fun q hq same => ?_⟩
  have len : (Nat.digits 10 q).length = 2 := same.1.symm.trans (by decide)
  have eq := (same.2 0 1 (by decide) (by decide)).mp (by decide)
  have pal : (Nat.digits 10 q).reverse = Nat.digits 10 q := by
    obtain ⟨a,b,ab⟩ := List.length_eq_two.mp len
    rw [ab] at eq ⊢
    have hab : a = b := by simpa using eq
    subst b
    rfl
  obtain h | h := hq.eq_one_or_self_of_dvd _
    (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) (by rw [len]; decide))
  · omega
  · exact h.symm

end CryptPrime.Stream
namespace CryptPrime.Stream
open OMA.S_oeis_a376118

abbrev ExplicitFrame := Nat × Nat × Nat
abbrev ExplicitEntry := Nat × List ExplicitFrame

/-- Each suffix letter uses four bits, starting with the first letter. -/
def tailLetters (d b : Nat) : List Nat := (List.range d).map (fun j => (b/16^j)%16)

def frameKeys (pre : List Nat) (d : Nat) (row : ExplicitFrame) : List (List Nat) :=
  (List.range row.1).map (fun j => pre ++ tailLetters d (row.2.1 / 16^(d*j)))

/-- Compare the coverage once per prefix, rather than regenerate the list of
extensions at each primality subcheck. -/
def explicitValid (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth : Nat) (e : ExplicitEntry) : Bool :=
  let pre := readPrefix 10 e.1
  decide (e.2.flatMap (frameKeys pre depth) = (extensions cut depth pre).filter
      (fun t => mode t.toFinset.card)) &&
    e.2.all (fun f => boundedFrame trial (frameKeys pre depth f) answers f.2.2)

theorem explicitValid_sound {trial : Trial} {answers : List Nat} {mode : Nat → Bool}
    {cut depth : Nat} {e : ExplicitEntry} (valid : explicitValid trial answers mode cut depth e = true) :
    Captures ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card)) answers := by
  simp only [explicitValid,Bool.and_eq_true,decide_eq_true_eq] at valid
  intro t ht p hp sig
  rw [← valid.1] at ht
  obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp ht
  have ok := List.all_eq_true.mp valid.2 f hf
  exact boundedFrame_sound ok t ht p hp sig

theorem explicitCoverage {trial : Trial} {answers : List Nat} {cut depth j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List ExplicitEntry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, explicitValid trial answers mode cut depth e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true)
    (usePrefix : ∀ pre ∈ keysOf cut, ∀ t ∈ extensions cut depth pre,
      signature (Nat.digits 10 p) = mirror t → prefMode pre = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have hmem : pre ∈ (keysOf cut).filter prefMode :=
    List.mem_filter.mpr ⟨hm,usePrefix pre hm t he sig⟩
  rw [← complete] at hmem
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hmem
  exact explicitValid_sound (all e mem) t
    (List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩) p hp sig

end CryptPrime.Stream
namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def cappedFor (cap : Nat) : Nat → Nat → List Nat → List (List Nat)
  | _, 0, t => if t.toFinset.card ≤ cap then [t] else []
  | k, d+1, t => if t.toFinset.card ≤ cap then
      (children k t).flatMap (cappedFor cap (k+1) d) else []

theorem cappedFor_eq (cap k d : Nat) (t : List Nat) :
    cappedFor cap k d t = (extensions k d t).filter (fun x => decide (x.toFinset.card ≤ cap)) := by
  induction d generalizing k t with
  | zero =>
    by_cases h : t.toFinset.card ≤ cap <;> simp [cappedFor,extensions,h]
  | succ d ih =>
    by_cases h : t.toFinset.card ≤ cap
    · rw [cappedFor, if_pos h, extensions, List.filter_flatMap]
      apply List.flatMap_congr
      intro pre _
      exact ih (k+1) pre
    · rw [cappedFor, if_neg h, eq_comm, List.filter_eq_nil_iff]
      intro w hw
      intro ok
      have subset : t.toFinset ⊆ w.toFinset := by
        intro x hx
        exact List.mem_toFinset.mpr (prefix_subset hw (List.mem_toFinset.mp hx))
      exact h ((Finset.card_le_card subset).trans (of_decide_eq_true ok))

def capValid (trial : Trial) (answers : List Nat) (cap cut depth : Nat) (e : ExplicitEntry) : Bool :=
  let pre := readPrefix 10 e.1
  decide (e.2.flatMap (frameKeys pre depth) = cappedFor cap cut depth pre) &&
    e.2.all (fun f => boundedFrame trial (frameKeys pre depth f) answers f.2.2)

theorem capValid_sound {trial : Trial} {answers : List Nat} {cap cut depth : Nat}
    {e : ExplicitEntry} (h : capValid trial answers cap cut depth e = true) :
    explicitValid trial answers (fun k => decide (k ≤ cap)) cut depth e = true := by
  simpa only [capValid,explicitValid,cappedFor_eq] using h

end CryptPrime.Stream
namespace CryptPrime.Stream
open OMA.S_oeis_a376118

abbrev CensusFrame := ExplicitFrame × List Nat
abbrev CensusEntry := Nat × List CensusFrame

def censusFrameValid (trial : Trial) (pre : List Nat) (d : Nat) (row : CensusFrame) : Bool :=
  match runRows trial (frameKeys pre d row.1) row.1.2.2 with
  | none => false
  | some validated => decide (validated.hits = row.2) && validated.rest == 0

theorem censusFrameFacts {trial : Trial} {pre : List Nat} {d : Nat} {row : CensusFrame}
    (ok : censusFrameValid trial pre d row = true) :
    Captures (frameKeys pre d row.1) row.2 ∧ ∀ p ∈ row.2, IsTerm p := by
  unfold censusFrameValid at ok
  cases run : runRows trial (frameKeys pre d row.1) row.1.2.2 with
  | none => simp [run] at ok
  | some r =>
    rw [run] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    rw [← ok.1]
    exact ⟨r.upper,r.lower⟩

def censusEntryValid (trial : Trial) (cap cut depth : Nat) (e : CensusEntry) : Bool :=
  let pre := readPrefix 10 e.1
  decide (e.2.flatMap (fun f => frameKeys pre depth f.1) = cappedFor cap cut depth pre) &&
    e.2.all (censusFrameValid trial pre depth)

def entryHits (e : CensusEntry) : List Nat := e.2.flatMap Prod.snd

theorem censusEntryFacts {trial : Trial} {cap cut depth : Nat} {e : CensusEntry}
    (ok : censusEntryValid trial cap cut depth e = true) :
    Captures ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => decide (t.toFinset.card ≤ cap)))
      (entryHits e) ∧ ∀ p ∈ entryHits e, IsTerm p := by
  simp only [censusEntryValid, cappedFor_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  constructor
  · intro t ht p hp sig
    rw [← ok.1] at ht
    obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp ht
    have facts := censusFrameFacts (List.all_eq_true.mp ok.2 f hf)
    exact List.mem_flatMap.mpr ⟨f,hf,facts.1 t mem p hp sig⟩
  · intro p hp
    obtain ⟨f,hf,hp⟩ := List.mem_flatMap.mp hp
    exact (censusFrameFacts (List.all_eq_true.mp ok.2 f hf)).2 p hp

theorem censusUpper {trial : Trial} {cap cut depth j : Nat} (eqLen : j+1=cut+depth)
    (rows : List CensusEntry)
    (complete : rows.map (fun e => readPrefix 10 e.1) =
      (keysOf cut).filter (fun t => decide (t.toFinset.card ≤ cap)))
    (all : ∀ e ∈ rows, censusEntryValid trial cap cut depth e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : (Nat.digits 10 p).toFinset.card ≤ cap) : p ∈ rows.flatMap entryHits := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have less : pre.toFinset.card ≤ cap := by
    apply (Finset.card_le_card ?_).trans (symbolsCount sig ▸ selected)
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset he (List.mem_toFinset.mp hx))
  have hm' : pre ∈ (keysOf cut).filter (fun t => decide (t.toFinset.card ≤ cap)) :=
    List.mem_filter.mpr ⟨hm, decide_eq_true less⟩
  rw [← complete] at hm'
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hm'
  exact List.mem_flatMap.mpr ⟨e,mem,(censusEntryFacts (all e mem)).1 t
    (List.mem_filter.mpr ⟨he,decide_eq_true (symbolsCount sig ▸ selected)⟩) p hp sig⟩

theorem censusLower {trial : Trial} {cap cut depth : Nat} {rows : List CensusEntry}
    (all : ∀ e ∈ rows, censusEntryValid trial cap cut depth e = true)
    {p : Nat} (hp : p ∈ rows.flatMap entryHits) : IsTerm p := by
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
  exact (censusEntryFacts (all e he)).2 p hp

end CryptPrime.Stream
namespace CryptPrime.Stream

def increasing : List Nat → Bool
  | a::b::t => decide (a < b) && increasing (b::t)
  | _ => true

theorem increasingChain : (l : List Nat) → increasing l = true → List.IsChain (· < ·) l
  | [],_ => .nil
  | [_],_ => .singleton _
  | a::b::t,h => by
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .cons_cons h.1 (increasingChain (b::t) h.2)

def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::as,b::bs => if a ≤ b then a::mergeFuel n as (b::bs)
    else b::mergeFuel n (a::as) bs

theorem mergeFuelPerm : (n : Nat) → (l r : List Nat) → List.Perm (mergeFuel n l r) (l++r)
  | 0,l,r => .refl _
  | _+1,[],r => by simp [mergeFuel]
  | _+1,a::as,[] => by simp [mergeFuel]
  | n+1,a::as,b::bs => by
    by_cases h : a ≤ b
    · simpa only [mergeFuel,if_pos h,List.cons_append] using (mergeFuelPerm n as (b::bs)).cons a
    · simp only [mergeFuel,if_neg h]
      exact ((mergeFuelPerm n (a::as) bs).cons b).trans List.perm_middle.symm

def sortFuel : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,a::b::t =>
    let l := a::b::t
    let k := l.length / 2
    let x := sortFuel n (l.take k)
    let y := sortFuel n (l.drop k)
    mergeFuel l.length x y
  | _+1,l => l

theorem sortFuelPerm : (n : Nat) → (l : List Nat) → List.Perm (sortFuel n l) l
  | 0,l => .refl _
  | _+1,[] => .refl _
  | _+1,[a] => .refl _
  | n+1,a::b::t => by
    let l := a::b::t
    let k := l.length / 2
    change List.Perm (mergeFuel l.length (sortFuel n (l.take k)) (sortFuel n (l.drop k))) l
    exact (mergeFuelPerm _ _ _).trans (((sortFuelPerm n _).append (sortFuelPerm n _)).trans
      (by rw [List.take_append_drop]))

theorem nodupIfIncreasing (l : List Nat) (h : increasing (sortFuel 10 l) = true) : l.Nodup := by
  apply (sortFuelPerm 10 l).nodup_iff.mp
  exact (List.isChain_iff_pairwise.mp (increasingChain _ h)).nodup

end CryptPrime.Stream

namespace CryptPrime.Census23
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaa45e363633ab2c42083,[947,953,967,971,977,983,991,997])]
def valid := censusEntryValid trial 2 7 5
theorem checked (xs : List CensusEntry) (h : xs.all valid = true := by
  simp only [List.all_cons,List.all_nil,valid,censusEntryValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, valid e = true := List.all_eq_true.mp h
abbrev g0 : List CensusEntry := [(2097152,[((4,0xaa0000a000b000000000,0x30c9dfb12e9a33b000000dbf5022834c45b000072c2ffd512fc00024266b0000003d5209860000000a030005b18001fe011603180402f00001c580010f300013c00d84e67399e000004ebf220355b9000000785f7e9405491801125c0000ffda801),[11111111111111111111111]),((4,0x99900099009090000900,0x230002d5c57c12830000d523f6893636ae102b080536db048180210ebf65e6000000001fc028340085c2f000019d6e852d8004801ac000001923dd2300622876fba),[11111111161616111111111]),((4,0x88080080808008000080,0x585f9b00b39fbe0000029d74081320001a2d9879a9b6c0273d4e00001b47d0c6c8005387f800006d5d199833ce6d83360011f59800004b3be88a806503e181f30001549800004637ba),[]),((4,0x88880088808088000880,0x109b0000d23800065369e0000038570000b6024600eb00089d62f84c00000000150ee1c6a70000000003f60021e002af7e60000075ed16000006d8ca3dc3983c28d80b40b74798783e000212bb5e08579818f000000068b168058000000099ce0000bcdf80000858036c00000871f45b00ac17df88eff8015ea6000059fa42),[33333333113131133333333,33333333444444433333333]),((4,0x77007070077000700007,0x1936b45f00000001a3760000ce005a03f800000a300b5ac3000012c00530019f0019c0051c6ffb000395e000010839c8c862bf00022964354d078002780e66003d36c00057c006db5269ba),[]),((4,0x77707077077070700707,0x136006b75ec11a0b9aff61aa0ba8f4780000000b80f4e003476000af804bcc0023c008e4b780000046300013c00ec813300000030d0043f31c82946c009546c00007eb27000011860002e7de0cc00000003a3003d1be0000a2e002b80a4f80023eac00003539d7a600000000230b91b938000000012b801e3a6c000071800d30002e81a64e00000003dc059b000),[11111116166166161111111]),((4,0x77077070777007700077,0x100306f6dc1b01733e00133397d2bbc0080780038c1518000017e013d9096000001330006e0000e1f000014191048929cc000492ffe8723700fd7c85e0000002f60003186000042c0373f10600000033006e6309ea9dd912a50000527d042819000ebec1a2a),[77777778877877887777777,11111118818181881111111]),((4,0x77777077777077700777,0x28c0023b00590adc00002d80d8fc0003b01be01b60123a757b225e03e9d8000ab4902c000000d1b80035d800f2cb80004b580060980027808e700109180001c07a4aec00001b6c003986bfeea164fb6001e60e1ff583caef60119ff297cd78da998000001700e6569062e00000000091d180001cb8016e01c36001b6c0003d9237c1),[11111119991119991111111,77777775555755557777777,11111113333333331111111])]),(3670016,[((4,0x66000060006000000000,0x7e8c0015f802b80f9d4700000b5ee0001aec000ac04b00fc3460017e87b65511f3e0000039f96a8e7800000000420e0004ccbf000010326d40006dfd8fa950d8000013d9e26d800788dc00001d37436f3800b80c6000c01f1145e9f000000003d28fe0000032720780000065805b8030cc000),[11111161116161116111111,77777747774447774777777]),((4,0x66600066006060000600,0x17002f6001d1800097b000103800fee000826ac000005608478000000c701330025c018407ec004a37d80000b19c2062448314213f6000298600001f0f92301f9800005412ce50c00000000ac2bc0000435e0005140c00018c09eb6f3000000c13c0002eed8000087000518d998000000ff00611a1a0000007e97baa40174bf9800000709e46d8000935e0e),[77777757757575775777777,11111171177777117111111]),((4,0x66060060606006000060,0x6c12d6680003c4205ecb6c17a24f400000188fe686f31f000002b80b5efc00000003c1f00036001ed7800000483f82da03389f38000040f600000025ee8e1499c001df73fc19b14f5ce000bc430000075c3404206c0000c6167aa),[11111191919191919111111]),((4,0x66660066606066000660,0x9bc0130f6168b00000000adc015c09600ffeec0000eb807f023c01bf3c0001e560014f180011a73300000411800265c001237000356c000d3fa3a00f87beb3acbf214c000035b58000000afc77000000008cdaa5d0f00000000003005021f76ae000000002bb001610b7dac00000001940ec00000ec04f01eb0069803206000092fec16d140f1800454961012),[33333323222322232333333]),((4,0x66006060066000600006,0xcd800b80de27a286c00000001404e0003f6013cc0053aec00012c00cde000790ab3000003486000c3632237f000127ef221456012460003b004fc32b86c000000032601be02d897901c00000006c41db8002bcfd800000b7fd0cd94805c00000026b70000dd01f0000025813bef2c0000088e004e1ec0001bd98c31d8000cdada045c601acf8000096004f60017d60007460063e003e7000ac035430002b5e000e48c7f5700000000b020e000039130000),[77777722777277722777777,11111155115151155111111,77777766776667766777777]),((4,0x66606066066060600606,0x76ae30000176007b00c7c0085f0007f462e600000041ead1d80000002601d63db210032b26000098fa936028f000d4b8300000aa537d2db000b5eae00000149faa22f60414e8000011fff918da3028d87137a2),[]),((4,0x66066060666006600066,0x2b002e013d4e000065800bc00d5b9004eafbc000088af431af71e000008e00106fc000176fbf0000001eb00014e00afc001d80fe00227f000378bdf18da5700217f360d5c8f7000008eb800461b000056d0b00000450c5e00000cd70002d88b8980000000),[11111177717771777111111]),((4,0x66666066666066600666,0xc80004110bc9a204b57bbcde2230c023b6e8d0420003b6fc0000050bf8260f7a7db60001ca592f3580a21cd54db018bb2e88f7606a41c0066f8cc18a),[])]),(2260992,[((4,0x55000050005000000000,0x10602fa0cb0f58000000005e01605426bf000000004780fe00c7b000083abb800001fb00cb012ce00183d0dedb60af52e2d5f800000002be013ec9e00000086000bd5a3130000000c1e70001fc04ff00086700095c0115d8000af1c00011a063f8e8c000089ec6c1372aa3000042c01b38018c03b00fe03f811e013c011a0926616000035cc000002b2d40c9470014de2580000098e6300000d3e2c00018c0ffec00156580001630000dc00),[11111411111411111411111,99999799997979999799999,33333833338883333833333]),((4,0x55500055005050000500,0x1a6025b80056b000018079c025806390f9e5b000000000303ce000005f80041703e8d9152c6ebca9800000000544c000cf8001d8032729bf0000007db000660091bb674b0000000018844ec0041f9800008ada62503019e11893ec84f0e80004b425fba6004352c0000493a2a),[11111311133333111311111]),((4,0x55050050505005000050,0xc2c928f6db036c0d20bd47bc4db6d8a80311f6c28b26a1e000000edba3b2801498e0f6e4c5ba306300000323d111c64d1801b1e5f99280852e000487b4fe2),[]),((4,0x55550055505055000550,0x1416002d54a86000008ebe8030c008809e00003b9e6cd301dec7c06d7d59d0f136c00081ef070fb3800001805b1dfa7b4600000000091805f738000f700e38022c0202db624befc856d80008b0084c00c600f8e69ee000000028130000330067019b00da780045f000),[33333733773737733733333]),((4,0x55005050055000500005,0x21b6c4fec1dc0003fa4ce90c18031f8cf782027dc0001481dc0000d6ac001fc07b8059e2fd30000000ecfe601fd218000b426d257bfd8c61a700000000042c02ef004f02080c00028c029c07b8024e005b0146f8085990c000002417992b0050bb0000a9d0889f6000000000e18000700f2514be000000057b00060c0255ae000120e001b6c00119bb7e1),[33333434333333343433333,11111414111411141411111,77777878778787787877777]),((4,0x55505055055050500505,0x4f0070e0000e016c00c6c0008b801bcc004236e000027809603640213e1760000070ed0d71feee6da0436000226ebfdd103dea0d0bc7a0700000203d8646c02cc007dab18f800df01d896a7580000000ec0673bd98300000000),[77777171711111717177777]),((4,0x55055050555005500055,0x286746000535277811b7b24cb5b1800026dd0e92c801d1be0000ed0bf09b00018d7f837bb80025c016c09bc00a9c8f323800000002f78001e300036ac0011e0036af000028c36b7f000000018469ec00002ca78000003d6fe0d8d8012c01c750f560000001b8dc000e61d370000007f600028e001c600),[99999595599599559599999]),((4,0x55555055555055500555,0x4dd77797f000000003f46cf0000012a7f8ec0000000df82600001c41c000dc5800127001b6a1720282b3e7b00d465060000013f7e1b0005d1e00008907e131b5939000e24fc43fcdb600058fe00000179f9a26f700abba1b7846c034badbbdba),[99999595555555559599999])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g0ok : ∀ e ∈ g0, valid e = true := checked g0
abbrev g1 : List CensusEntry := [(3571712,[((4,0x55000050005000000000,0x80c016cab600002c7700035806df0018e000bbcc000011bc0006dadfaf7e0005867de80360014f700005f3edb04c26d360000226fb05b65716dd30819301105a000000ae0f730892e003ff6c42),[]),((4,0x55500055005050000500,0x37c1cf00000570325ff00004ab0033e012bf3246f800000002a39ab800000a23000230de2d804f5f6c9b8086f717326d858bedc00021c752e31b00008582fda0f00000000059c01740cb800002030016c0bc000012c38000a1b6062ead3c00000c323485),[77777667767776776677777]),((4,0x55050050505005000050,0x2e00f9f56000039f827b23800000000e82202dec000000002bc7b0000096010d8013126df2aeb003b4a37c0000004b008d802d98004f01aebc2f7e00000000f600c360167a258000042b1e845618016b800014c000b896eb5c00000007bb001a980147f4e00001616000fb7600011ff93b000000a5800f17d8004606a046397881030000000012fc0009d71c0b00000001780bbc00d600),[11111331311311313311111,77777227272727272277777,77777887878887878877777]),((4,0x55550055505055000550,0x4c09a2a3800008bda7b34fdb7e860037765d3cd7ee1ee92f000000002780469a8688700000000072dc00054c00fa547180000069c00c1dc0001cc008c0009d04ffd221b000413509fa483e6001c7f7c000035d17b277c0010f0004a15c60000022c580003818004160011cc001c6020c07b70014fc004c004e1e0000124bdd1),[33333113113331131133333,33333553555355535533333]),((4,0x55005050055000500005,0x23c320c0000035800203c00001d8004dc004180adda30000088c001b17272087a5e958e210c000cf4fba6d9ff017734319acf80001229ecd196fecb8000000cde000130005c012c0056000e0055b54ce600000000db301b56d58000a7d790000000281f95),[77777888777777788877777]),((4,0x55505055055050500505,0x2ddc000dd6c0014e01dde0018e477d800000180b2ac001be72000000807f62c19f96000002ad801383497e0000003f7f4d80000004eb80000560094ed84ef000000000bc0199760000e3011fd6ce000003da7adc000005f808d804f02b3004b002c28ac00000f2e0030b600005554c00000df00189a87000000ae00b800f4c000c3008b004c85170000007f80207c5f2c0000000),[11111777177777177711111]),((4,0x55055050555005500055,0x570b80005d803ef401030000000281b580000a83f800036558001fb8028e012c00430010fefd8bb601bd7c000008f07d9305387d0008ce49a2281f7d4f8000286c7d11a06430057ecde8408001e2fd8a),[]),((4,0x55555055555055500555,0x363849f001247f3912a7400530e6a89e53000062bb8000df01272d6000039993e58000000d07951ea8000008c0f530fe1ec24c000000006fe000bc2a5c0000024ac00013c92c0000011c05bef00036d801be0063f186007724d08c07adc0024160000655a12),[11111666666166666611111])]),(2113536,[((4,0x44000040004000000000,0xe1cdd1ce000121ebd100fee8009848b4f9660365e6000106e42136c000067df5637802ec01c700060c002580284620fbef20000090197b984b8e6de2),[]),((4,0x44400044004040000400,0x621b16000ec39b6e6c046c8326f9a494e033c6c30000127bff301737d802540f30000027dbdd360b88dd380000def23cc24b9c800034753e885fba30527bfe84e824844ba12),[]),((4,0x44040040404004000040,0x121780034e4ef6e0000001e8dc000f89ef0000045c00ed7000040a44df8000000030acf5187c000000001830026000625bd553c05dc009abb2cc3000000004839b3ed3800000000b242f000002e7ed85800000086780051c5e00005b007b00cb00970067012c023000323ef2d5c00a34c0011d8e00001c025c00bf005138003f6e0007b1f0000802d5f00138827b85),[77776777677777677767777,33337333733733733373333,77773777373337377737777]),((4,0x44440044404044000440,0xa81d026da62623c0002e8580000069dd028a0003c6f00011ce7a180234d000000859f69b6a3000003b3da678000000069fa16000000b62cc00000bd801c1e0004380196011ff5ac0000066aee0000d9f80000c030c6180000184367b00000039e018f6859b0e00000000172cc00071e004f010640ef604b13dea7f35),[77771777117771177717777]),((4,0x44004040044000400004,0x401c7fb60000003e7f136c001626685f6b7c07f01be0143a300006cbacbb9c00000001371c0000cac0012cf72aee0000000304c003301a67067800001cbb4956db80460b5dc0000280d39404351e0000d2df2c77800d7005a3800ee380034cbf38000001f7c000bd8027a7000106c000558007b009e0618f00014cb0005b00),[77778778778787787787777]),((4,0x44404044044040400404,0x286bc6000009e028b18001c6022ad8c000012e004427a34b800000000ad8003f70008a4ff000000bc00dd800d8173d36000000056ccd800000a7c000bb008c407000013c01517218078aa4c00002ce1a1b612f6c00000980ba3bb00001a7f0002b00e7801f75dc000051c03c62fe63000000042b9bd600000027801b33856000000308f0003ba38600000b600dae0000bf0004b0046c017a38000),[99998998988988989989999]),((4,0x44044040444004400044,0x111e5600000818004ec006c177f30001d576044a7ba0005c9e012a935cd7b82d9e41b6000002affd1a01d6ee451b600563e00015dec42db60001977c16d80b461f8000124df422),[11113113313331331131111]),((4,0x44444044444044400444,0x7e2600029c6b80001930066569c000019719c0000b18027f8003273700001067e30000096036d9087d11800072fb6c8b2760366c1be300000003a003d98f0000000032c005865e000008301be03dc01d00c78000007ce0017800bc04f02d812260022ad8001b1ec0002b01ce8020418000000014c9c00063007b8003805d2c00129800eb8015e955800001ce2d892c00000007a86000c6059b002b29a25c0000006b60009e001247cc03d7ef80003a43e86d),[99998998889998889989999,33332332222222223323333])]),(3162112,[((4,0x44000040004000000000,0xd9b9ffb0001a6bce14040ae0055da00005eafe961693a36000045967e6cd80063fcc00003b9fe086ec0001bac3000003c6e00067004c05dd2e00000007bdc0014808a7736000000000976600001c0695f8000b604b0060c00ae41cf78aacc74635800000003360100f732f0000000a40c0011e001c02ec008e9a60000011859800000),[99991919999199991919999]),((4,0x44400044004040000400,0xdb10461389e00001817580cdb0003e39fa2bd98002f9e600005b8046f8c0003e30002600985f800001630004d3c0017700bee003f800ec01b608600003fc380002d5b000060aef8000b9ffafa5c3e8600b979b21f2b805f836cfb46),[77779797797979779797777]),((4,0x44040040404004000040,0xbde006224360000052c01c6027815c460001183e2a380008bd8000019074116db000000b93fc61b6000000a23dd24da1b6c00003826000000ef3f58bf003dc03045e0000eebc00072d2d8000003c00),[11113131313331313131111]),((4,0x44440044404044000440,0x1ac00f34752d6000000008f017e011c051c0384cc0cec00000006f0ce00001a2f5b7780000000198b180000cb00aa1e1b80000003006abbc0011d1800002c7d0920db000059bef25db5f800035bc000ac0306019b00d05ea1980000004b00d1b8000d9b8000a94fb000018c0b0c600045803eb00038380011b6c349f56bdd1),[33331313113331131313333]),((4,0x44004040044000400004,0x216d800011e001c07ec012014c6000000430000141b7d15b61173ec000c33f207e50005a4decd7bc012780097001cc011bf0009605380644bc000071e001b105eda3d80006630cc214a4fc053df002c826f000000babcc3617400046c7d9a),[77776766777677766767777,77772722772227722727777]),((4,0x44404044044040400404,0x1b8b00005630000ff0057b0018e0167004f300025801fc088e0014425ac560000000089e300005b8e0004d2af000018e0e000023b27a3f0000000033801f5e5c000008e00ce013fc00c600518001b80326ff7004397e00000063df0a9b1c130e6fa2adb3c8ecbca0242380309800246e000211e3baf800000013c0398045f80069e000e970002b118001bece000141b665aeb8015b62600000253f51),[33331311313331311313333,77776766766766766767777]),((4,0x44044040444004400044,0x6c011c045ec9140db62b3fc1f800009ef5d0c941b07944b80000051bf8840a0000001087ec873007d980072be03000000083f800006c9f800016ff0007949180000021d8303a0a0f000093bc3c2706007e1ec000c01147d2),[]),((4,0x44444044444044400444,0x1ef006ae005bc013aee0001626f055e7000000000332b0000764b000048d300014b0025f8003580d816bb0013564000d056f5f237e02229b0000362398000090e79700000163000700c3ee04bfa74f6a4ac05f80325c000dfc0093180e0000009f800a6992d15c00000000871c000eb3000577b00911cc00002763bc1b4b008f004fb0007f01d5ae3a32f000000000d560055060009b600004faf60d),[99995955559995555959999,99995955559595555959999,11116166666166666161111,11113133333333333131111])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g1ok : ∀ e ∈ g1, valid e = true := checked g1
abbrev g2 : List CensusEntry := [(2244608,[((4,0x44000040004000000000,0x1301844e80000016afea843efbdbf440360003cf7800008e0036cf54af00000003ac004298000ce031c01431a40606257c05cdc80007c643cd3600a49e00000daaf90b3f4001fc9700000a7fa81a),[]),((4,0x44400044004040000400,0xd5bfa6e30000000114611dc000000456380003e70000f7cba6dc0000000018300117ea3780000001a9dafef0000000232d81cc60000000003005960003bc1bd580000000070103c0028c00708f00005b0067002188f0000033000b9f506c01fd393d02a418020b67ea069ac0043c19dc0000002ef0052c0378670000425fe00008bce6522b000000000d44a7403800000000),[]),((4,0x44040040404004000040,0x208300011e00558018e7000983c000cf0001bb36600000008e00e870012c01fd580002b00bf01ee0172cc700000456c000ce01a83fe698000000186e00036c0d7ec0b2f62b6c001c03bd9adf01e4c0004f00146c8c0f000000017018c01278002ef000),[]),((4,0x44440044404044000440,0x3e1700005ed6be0000050d3c00b800000008378003a300248c005185b0000196c00790f36000009600b805378000a0c0092ef80016df2bf544308b20498404ac6005a6ac0000c702997000000012548c96000000001b660000400d520f6e14406697ec003dc2f0000028bd159800ce3edea),[77776677667676677667777]),((4,0x44004040044000400004,0x186019b002b996ac000000526002971c000081a2f93e000000005b31660000012edc0001dcc0023980020013017db32d19d3cf8f0000008c9fc8806943800102644b36c05efe064df2b6d81553e000ccbd2112e004f01e700c7c007cd380000ae70007ee00a064c00011600),[11114414114441141441111]),((4,0x44404044044040400404,0x2eae634c1531f000000409e46d80041cfb74db6000b5bdb7141b6c16db59800009c67c00019fb80003600be8ede0000017cf0005de0019804d811fad7000011c3a0cc1458000c260035806660057027b007b7002db000c1b65),[77774474747774747447777,11114414141414141441111]),((4,0x44044040444004400044,0x980c6014458000ae036053b7f6000001a0fba8ff33000018619560000007ef4f000006780129c000d5b0007f00ec04ff0026e8013eb473d53b0095e0025e6e0001f5f000ae00380a69800365980002d81dfe00399bae3e4c0000000045809c5c258000003d6004b804f023c0048c00079bb800000455e0d),[99995595599999559559999,99992292292929229229999,77775575575557557557777]),((4,0x44444044444044400444,0x1ee00fce001be01760199f18000328673afce000000001029c000cb4d3000006daec0000042b99fbc0000000786f00020c00f341fa7b8000000000deb0000ac63c5700000006c0082ef50720018e000017601a47580002687db338f000000000093003f70033c02b808c004e7b47eab6c00000181f991814939e2),[99992292229292229229999,11118818888188881881111])]),(3293184,[((4,0x44000040004000000000,0xdb603589180007dffe80a600078cbda276380063758000b11c000cf6c000473001a49b8000052f2600001104c0004aef0000db600fa26f0000232bf0818cc029bfe000057bff41180e8a33a1b50c001aa9b800000927c53600001ed5f66),[11117771117171117771111]),((4,0x44400044004040000400,0x30df570001a50ac000009ea1fa506c9250ef7908d29802781be60019c00ce001560035803b01fc0f7600000398c05e6f800000000560143280b1d996bf816064ee00090ddd0f070d58c00b27e6aa6c00212aeb310a7f556fca30a50b5c81a),[33338883388388338883333]),((4,0x44040040404004000040,0xa1b000c2f9046db6c0000b1a9fa330c40d42763e00001cf964586dfe0084bc0003720bcd1cc037d5800034b0007cb2c0001ac1deb8000002749c0004b002d5f3b0000008e00a1c0031ec41b0000000bd80006fc0001e660007bc00),[]),((4,0x44440044404044000440,0x376f000032e003181230045980016060007f00db380002d4270000027804040d4ff6de90740b47800000012c03b01533c0000005b02ead4300000248600063e001c19d418026fd810f75d6c013c0259f4c0000076015ac00223001b6d8441237c8959b60003bc6f82c0f7406006ccffc00000a4ffe2),[77778887887878878887777,77775557555755575557777,33335553555555535553333]),((4,0x44004040044000400004,0x194f7000013002b00d4c001b00837f3698c00000000dd80318046fd1628b000000000b408703e000000041e2e6000e74241fb2b40002723da2d00004c1ec11898006218c00007603913e0001cf001fe0075c00231019d313a7b0d84497007fec0005cba22),[77774444774447744447777]),((4,0x44404044044040400404,0x1835a7b002b44b95f040103de8cd56e00ae029b600006e007295e00002af5c000137b4600003a3001c7800df00cac009062000007f43f0b9c9c00016af00002e009145aa18000000067000669f800000d98798a6000000006b0088c001dc1f53c00000037600fdc00d97e0001eb5b5d1be0000000000b80310fa1ed8000000196f000cb00837300006078003f8028300e0aa980000140e461),[33334444343334344443333,77776666766766766667777]),((4,0x44044040444004400044,0x3fc6650d800000014e005b0057b700037c051c01ebc072c06000000001fb007eb0beb780000000215ac0001981aad1c005f85c000013d74f5ca580060dbc00002fb1c00005fbc000ce0150e362478000000011b6e9512302cb9ecda19b600f936c000284e400000007ebfeb4c04f034e00788ae000005c04976f8000021686000007600f3802fbc000b64fe0000012c7b7306a106580000862fa11),[11113333311111333331111,77779999979797999997777,99994444494449444449999]),((4,0x44444044444044400444,0x20fef18b4be41e0f4180c65298ae180a8b1110bf0e0000000007b00e4bc000ce00af003d600afd61800005c600bf01fb006d8002c5ecf9550d800558c6bd946cba7fdcdaa078068c99fde00000007260069c03d9bac00002c2f0000),[77778888888788888887777])]),(2098688,[((4,0x33000030003000000000,0x1b0441f980a2a0a9c805180017e670000034a3d900f003a68378000016c075807f29c00004f42980000049f0f1f9e0000000027757b180000012f7680b8000000341b800064a7c00005460077fb00008b0146560000662c0006302b8012d4ac0000296006c1d80002fc03e180067495d75b0000000000300c1b37801bd9e00000dfbdd9),[33323333333333333332333]),((4,0x33300033003030000300,0x12477afde00000000b598006e70bb9016000000000a314e0000038013013b80145084c0000033fe0006493000036d0eb518001721e8c43feb90000fa99eccb602ba35e0000077380012b0c0003964c2cac00000002a5420318000000190300040c01ef0096013b40e5e870000000009dc015d6ea0c000000a687c7300000017e0079c0b2b80000001960289980010b00af380033c00),[]),((4,0x33030030303003000030,0xc32564300003b13de24aae428024d07f8000077a3a0d36902d4b530000892968aa8097efd804fdb019400b091670000003c0032b0001630019469a82c0000000588ce0000cb005f80373001a603876fdecf800000001a98001c0478091803f57160000018d8003cdc0027803772c0000d77894bc000000056ac000a380040c0224b8000ffdd829),[11161111611111611116111]),((4,0x33330033303033000330,0x6c0012e41f66d18f269b8004026b9ba1c1636000004f020b007130930de00000000800bf7000000b2fbc0000324c3385e00000000666f8000a87cf8000062be9070000003b1e000370011c00e7801b007953c0000953bcc180bba70caf58000000006b6de0000080dc3e5800000003ac180008de6f000016c0f74f5700000031c000e8f5ed5b800000000e528198000000d06b24fe000000018c1eee000000),[33373333777377733337333]),((4,0x33003030033000300003,0x51c03dc05fb37b4b6000000006a87b380000041c86017800000000e3c0001b3e0002ad80006dc00090600211ae30010e3a01adb019f4c3a05881f6430000d9217ea91b60f39af800027db21b520da69fff66c1868600001bfb755380000000b602be6edf8000001bf00f700f70067004f813ba5800000000),[99959995995559959995999]),((4,0x33303033033030300303,0x5e5f6c0001e2df66d8304d7fcc00002a08e7a24300005359df2632b7a0001f838affd84fb8001fb007d4980004b018ce000c3dc0009bc00db3eef48600009f9f2156dbd5b3ce6000000000f7600301d23800000d6b5f883800000000de01675ee670000000c7006ad8000),[77737773737373737773777]),((4,0x33033030333003300033,0x1170006600d3f0004701b373e9e0000002cdf7800008beb2182d1ee3700000142e8ca40b2cec300024bb7d4c8000cd49f7a9a0ee2fc006017c000014eb460a08000dbcd800001997bf489780022af5abe00000003b8034c7c00017806ec00db7b05d2596000036d7435),[77717771177777117771777,77747774474447447774777]),((4,0x33333033333033300333,0x1e110d170001c3ef481400644ac000a93b000001e8fd076179fedb220794f6d80699f8f914d1b008b003760032f00658067f000cc40d8000013370003f808f007732b34230000000020c013f03000029f0f0000221b00038ae0000300723b0000db6c006dbfc7b95),[77787778887778887778777])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g2ok : ∀ e ∈ g2, valid e = true := checked g2
abbrev g3 : List CensusEntry := [(2885120,[((4,0x33000030003000000000,0x10e0028c028a21eb78000000065801483c0001f060005170012c046e007bc00bb5e00001f7d800001a1700010bc006e5800029800fec004300a0ec3bcc9f9c001076fbf00000051508600000152cb30000013a9d9b9c78000000000a4cb800009e005ec004b012e658000026012d3000295f40001bfc6f455461b000364c53e0c046960013fb000017cf41a),[77727727777277772772777,11141141114141114114111]),((4,0x33300033003030000300,0x23000020bcde69b6c0031197f649b10cc999a3dc00000cbffd18605a8f0009521800001f0ffa826ed0418000000053f8003b5943cc00000019b2615600000034e01654f00006ba7c00000e014b0063022181c000010dba36d800de015dc00fcdfc00018c04be001c6bc01e8f00010479b95),[77787787787778778778777,33313313313131331331333]),((4,0x33030030303003000030,0x2803530000032c00980678003807cc0036db0b37277e61e610612cb9800047acd874950e01bef3451800409ecd2e6b84c0000038c04f01df0003c03fbb0001ff000),[]),((4,0x33330033303033000330,0x15463a063b00000000063801560049b001d7ca300000747c001fe00c5800ac002bfc0002580d9be5e49800015aa7a0ca8601c77123dfa3b9f6c00039a0ff820803b81f600677cb7c4db00c884cc000033a2c200493023f922c83166dd86c0007f4df06),[11141141444444414114111]),((4,0x33003030033000300003,0xafa64b36000000012070002d806031eb7800000019c012a2fc0000325c003cb80001dd70000026db6d44a19dfd8067a055c60013af93b800000033c01773b6931800000001827cc24c0000000d1b8001ff000970007c00bd8013e3a71700000007ad70000db00001d387ea4a0c1c8538001c38d38cea3c813ac6e780001c6dfc82a),[11161166111611166116111]),((4,0x33303033033030300303,0x2b8133004460009b800fd8073c02d380040250f30000085df4641b62a7cae0001b7e8d81b6e93106f21ae60000213b4d366b02e001c9f00000102ff54c36c0744725c00000527f19a0cb19830000229da3a),[33313311311111311331333]),((4,0x33033030333003300033,0x1040e42fe80000d326000000e13c4d80941cf6000000833e8ca0db6e4d80000d77d92477d80001c6ac00001675fc6c0005e70f6aa6c03fe33a1cb360458eb99a),[]),((4,0x33333033333033300333,0x6cc00afd94c000155e3d1eb6d801fdf401160f00026b002b582c0000266019b00b1801206bcab0001b17e42aa13000534b3c000002e8b8000df803cf00157006110e00006f8025c02d520c000018be0031d180006b8001fc5726cf800000000039e600001b80083bc00005c013c0b9b3e8c7800000003fc00),[77737733333733333773777])]),(2196992,[((4,0x33000030003000000000,0xc818001a03ec8481f1548b50048d8adbd70005043000008f1686840267ec0051b9000008b1fd5363fd3927800004d48e86a9aaba003c6979fea50030bf60369a9b501344f7216c00020be3982),[]),((4,0x33300033003030000300,0x18e03a1fb00000d3c000d1e866af000000005fb15e3ef800000000f018d800000b80c600db600002335e642000004407dba10d8002c237bb3640a84c8f21b3455760001b5434f000000760c000),[]),((4,0x33030030303003000030,0x8a09bf5033800001823425a6d10c0f800015880f898fe57800689c8000000392f83ae8f37000001a7e1d591c0000000027818c0a0c5ac000009ab000c7c0028b0004cc53800004da1752d9e000081eea2983592606e80a364319b80021f3d4000001df87a2),[33313133133133133131333]),((4,0x33330033303033000330,0x600160720c8db0007756d7dd63578000c7c00abc00f700f700b3230000c58015ef7ab80000002383600000b33d800119179abf5d8000696ed800001b302faa60000000041c0026029c00ad800258017e0200c4e000010b003ed800027ac47f00000003de005b601e1600000002b80d80d56530000214b465),[77747477447774477474777,77717177111711177171777]),((4,0x33003030033000300003,0x53574001ccac00026b3a6100210305f09b60b3fed8261800723b8000088c7629ef000d853596c0000000bbc00ce03d834c000004d60000c313e0000018ee000ceb41700000077d6bf8000001bb001ee00),[]),((4,0x33303033033030300303,0x6e600440c000e9560002d8009802b3004f0167fbf0000010325bc0000001df34e000000a0436e47d8005491d0c646003fc00eb802e0c000ec028c01df007cabd8000029ff44d9e233e31e418155c013c013df0001a602580d801168d0ff42d81e71ac000145e422867b0db8000743f4f46),[11151515151515151515111,11101010100100101010111,11171717177777171717111]),((4,0x33033030333003300033,0x6c029478000aaf989b4c000003adf8a9f375416000000071d5b000003d163c0000051a767c000003f8147800d26000030c00046c0084083094600022b2e000000815b18b1d803ec4170000002ae000e5ce0004ee233000000830036d80044d73ec4f1802580079c0010a30000e60039e16de380000000164e0005b800a3dec69d63bc000016674335),[77717171177777117171777,11121212211211221212111,99919191191919119191999]),((4,0x33333033333033300333,0x7ee00357484f75c000000002360106de15580000003626001558036e56d56e000000000f0082c01d7566000029c06000038980008d4c00009e01e9dd3780000014e022c07180627c8d00065423000008e73d0b62000007e83e4d807dba83a48c009735f7ec64803f3f3001f76f800001b17f9a),[11151515555155551515111])]),(2983424,[((4,0x33000030003000000000,0x43f2170000000f900160000014de1600000223d800038583b600000067c00514e00003802fc00c8136a09a000000b81f9ad701b38006f6c000927e00002e9d70000012b965800001cf78000be98001ac70001760013580019f007f0f8f000001c948ef60000001f2d7a560000002b80231c38000016c5bef800000085f600003e0017a1c0000d75800021e7860e00000000b6006883300000fdb3b000018ac180003de00db7c1f80235df000014d2e1001),[11101001111111110010111,77717117771117771171777]),((4,0x33300033003030000300,0x260017de3f6e921ac79ee6e828be400048378000016bbc02b3fb6dbc476002f0915cc00000000d16c55c0000002d81797c0005b80196d60000d9c012c00cb1f0025ee8603659c009fb4000022927fa),[]),((4,0x33030030303003000030,0x7fc00f700637b5800001d601d770c9300000006010c65380000000237000e3a64ac0000004b006168fd8035391d0d6115f18002bef000009ab7025dba4f3000000c43000ec7000fd8055b001bf801d2061eb6c0000000004a658000016c002b00127000a700ae3800376505b8000000c66058d8000000181125c001ffb00001447419),[11141441411111414414111]),((4,0x33330033303033000330,0x241b0006a88f7ecdb629d6322e00000427dc0d5f00c18079b00020c002dc00860ceeaac000487740111b7d5ee2c00000000017e002be0018f7c7e0c000000004cb8003e1c5700000322c416000000c58010700ec00384c000117779c2b3e8c000041dbe8c374303c2241c00000c939d2),[33373773773737737737333,11101001000100010010111]),((4,0x33003030033000300003,0xa6f0000b85600007cec001e0b0001f0f030000003430000dd80066d8003ff380002b0050009a337b630c02033800083361e2d9c007a2ef4f000000019803ac01fe0076032f002c8c001b600015857f75965b330c000000101918000115800fe5cc31e000000005c07b807f0060c0019c01a6e00066007600),[77757555777577755575777]),((4,0x33303033033030300303,0x18ef9b6c121d0cd10c5e0001085b1e9a18b18e00022707bff9436d3d2ea7c000099c39065d9bc000b57001c03c000b602b5f3f300000020b0076b002b56001ee6438000008d800cbfa92fa2a860125a6d6a0c21802ad9147aa),[77727222727272722272777]),((4,0x33033030333003300033,0x413b0000b6027730003e329c00000d5b000566007d41c00010b003c9f2fb800000132f80019dd980000d973e00000afeac5ef000000000c818002366000d601db80079d8002e3c0035e0055a81f60000001e69f00002401f7ee000db38168033cf002a4bf7e040a7fa80003833d92),[33383888833833888838333]),((4,0x33333033333033300333,0x19b00c7881ecc000000013c009606ed800165801fc0f701c960001c043f0026d19c00005412e00002266491c00544c0008f300043e326e000000305755f16000000000f44a106000000022e005828d8000063d8001002e8f6f4aec028e013d0bb4b80000003f600ff00585918000010db01895877455),[77737333337773333373777,33353555553535555535333,11141444444144444414111])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g3ok : ∀ e ∈ g3, valid e = true := checked g3
abbrev g4 : List CensusEntry := [(2110976,[((4,0x33000030003000000000,0x2380bb800994e28c000000280bc2b3000000067c00316e00012c04bbcad8000001337b60000040c01598600013111f668dd2a2f00396fc55380000000ce022c03587800027600086c000021c791858057004c01054c0002580e650600003d38019300cb00281b000035fdbcda6b60023c00ab002ee00c9f80013b98001eee996000000),[99988999999899999988999,11133111113131111133111,77799777779997777799777]),((4,0x33300033003030000300,0x36311dc76bdb44d949fff000815fd119b43f43e0002c495ecb6d7bb20a53614a762e7802ae00c1679780000000c004c006a2976000000e301fb802d7883000007f02ad7c20c0000000ac00a207000617f000042dd80000073dff547be000301c0003780190a470000015d800a26c1c000001ac98c00000fe01298001a2b5800002bb21c7380000000e7800),[99922999929292999922999]),((4,0x33030030303003000030,0x33e008f01381bc00006a6c000abc0037c043fc00173c0028c0011c000f9800ae0094d1cbd3000000000af00038031017bd80000000a18000002195e06a000001235fc667007600db1800045c007ce005db80009a61c15c000000005600),[]),((4,0x33330033303033000330,0xc5802e4c004838001b805ceec00002ec002ae00130123004d7a7cc000001fc09e047af9c000004f006a6e0ee0000002781ddf000b7802d80e97ab4c000000bb0016c000ef8001b8000c01db560001dfe002d804b2bc000083d97db65305c000db7000b78042c001e016be315db8000000017cff28600000014f3dc00006f70010b7ec000021b21bc3d000017cf1fd5),[99922999229992299922999,77744777447474477744777]),((4,0x33003030033000300003,0x1b16cc1f80005197d026e15d66f00009927ef25b21d738c197d66c012fde00001353c55bc0216005600a7c0039e0004c00edc004701618c000f0e00630186c9e25060000c0f28180000027efd284b46007bfd1e08c0007a800fc2),[33355335333533353355333]),((4,0x33303033033030300303,0xde00701c9800007d6fd3d68000b8dfb34430040a9b0c461b0070a7c000007ecfb543e00058747000000ac025ac000ab0020a177b60c27a853a42960c0011c01bc5f980000008bfd180000044c98000e30194dc000d4180045f003dc04c0218bf375),[77755775757775757755777,77766776767676767766777]),((4,0x33033030333003300033,0x19800dbc49c678000000018852bf000000532f924f000000029c05bfc0037ff7dd4b000000004f031801b002189b7ed0000004fa3d9486c00061df0000029ff89600028deb436f7104ea9800000002618003b01a600145b526c00000002130002ebec00001cc005470004d80d876e0001712e92a4001361cfc3d5b01125c000ffda832),[77788778877877887788777,77744774474447447744777]),((4,0x33333033333033300333,0x28600a7011e0397fc000713818000080e23800004b855c0000086c1004796dbc000030efacd9b00146015878e00002460153c0c38000001e4d3f000004bb800ae01ab60000dcea55c0000003919c0003f81994980002e70002bfeccac0000000191cb800002e0115801f6c008eb80060ea8e000001398006db1b0dae00054e722558d9ffa0038af70dfb726d82a443b4c8a6),[77788778887878887788777,33322332222222223322333])]),(2897408,[((4,0x33000030003000000000,0x3c02ae78000527d800016c0023800d8bb800069fc001808bbc0010fdedb65d2e000afc000ec02780db76c0000c3601ab3ac57d94708c000038bb00002e3001ae6000f40b800016fc008b01f23c00017012c0c128133e30000000000b64f00000bf0021af00000e21a30000ee647c0436cafed0de4346),[33322323332323332322333,77744747774447774744777]),((4,0x33300033003030000300,0x3c023b493e000000000f8c008e024473c0000039bd9ff000000008ae0012c04000235e7d9b60426c000ac0053e0000ec01a98005ec005ff800b1bc000c0e0007f4f460b98187000005bfd45b6cf4f935c0000207d4082000004b5c00000470f04103067b6d00006a661cff36c004980127e2),[33311313311311331311333,33322323322222332322333]),((4,0x33030030303003000030,0x589f09b000ab07906bb0d1c0062fadf80000337fa81a66fe58bef000000000f39793c000000ae0427edab00000030b8c0006301b46e776af300000a93b0800ac34dd60000005427291800000004b97000054bf180000311c600006700bb008300b3800f2580018300b007bbd0001600f7d1),[33311313133333131311333,11100101010101010100111]),((4,0x33330033303033000330,0x1b61556aba1b000002ed3eed1fec800c8564000000434f64db0225c4fc7f0341e015096ff1ee9ba18703b1f642198000024c33f46bcfb000047f380001c47800024c004a6004b97f5e0000006700802b2bf8000025daff5),[99944949449994494944999]),((4,0x33003030033000300003,0x25e678000087e003397c00011a360c000000eef0000380d6b3600002257b00002e9011165800000001cfc0014f6000938032c02a5700030fec0000e970000cb6001fd516000015cb58000060f80006c0036cf600007c643c4db06aadf00043c7c000003fdd088d060036e8db0a600823cd8a),[]),((4,0x33303033033030300303,0x80eabe80382ae87400869b02a12e5a2a1cc0091180036ad60ab0c000000005bc014aae00a63800085b5022aae003cac0002d91b4c0000000d700714ee00002b197800006580e0cbe73ab0000000000821a80bf3a58005ac7780000023fd3cdb0dfc0e8d9a),[11133133133133133133111]),((4,0x33033030333003300033,0x8d95c2b260000f837462401bb7c0353b7958f0705722db660000000095c003be002fbb9ad3000000013568ca070c580002400d8667c380093f8000f3febccc000000001974c00002b816f000780558300003e77000069808b00cd4700006d8004067beebbcc4b8000031f800016000e6cf323e00000001be01da9e0000016f1207800000000c9e0009b66312322f61),[33344344433333444344333,77755755577577555755777,11144144414141444144111]),((4,0x33333033333033300333,0x2af810ac000000689dc0000c17c0000b245d085800000000d0ac000b38005dd15c3800000016f01eb86e00000000241fc3c0000008470001b804743b9b659e01e158e00000378d6260000005380b7800cd60005b00bc5651d600000000cde0005f8009b0008d17dbd0f5380350e6c00000411f74940027151ec90c180005a82f9a),[77744744444444444744777])]),(2209280,[((4,0x33000030003000000000,0x36c8454b00027ed00d8015778000e1f3000001cf3f0cc1347c0059d300005f568028e7b07ec27bed9ad98ac0000b700306001e3ce8f000000212b0002ef00279dc000338052c00436000582fc000009b579965c898000053da8b800000537b55e0000003be008f13cf31c00000000d80056ffc00001c4fb85),[77766677777777777666777,11144411111411111444111]),((4,0x33300033003030000300,0x3834d800000bf3fc1b6d4001f535e00002a48d874d053ae1b0000785990fc80690df7479a3c53f00000aec009e003402f000000660058ab300000156f60000338081700077c125c0000009600db6da1b6dba),[]),((4,0x33030030303003000030,0x107554be0000001ba0b0000f7d2330000018e034c00db600027af888833076bf000003f1e802db003463e00000b27ff4db000efd300000953a1172db8000df01960176005600),[]),((4,0x33330033303033000330,0x11838b2600073860000117b205b6d800009ca3ee96eea01aa98000000002b00eac00033a3b1260000000028ba3f0000034377600001b4b9800026042de02292d21e45b6c1fff46fc00000403e8ab4000ff36000202990f55b78001c44b00001a7006bc011e032c07db9f7e58000000053457192e000000000c54300001315ef8000006d3000090626000000b8ee0000203f67e006859f7b65),[77744477447774477444777,11133311333133311333111]),((4,0x33003030033000300003,0x171863ae600000000ca8d800018c0be0bfccd6c000000000b3801ac01780ae014e888c000001a63c0000cc0136029477c00029e2b99b56e016f22a1c000000800c00111c0030340518000000358d80009b83ee00ac0638026b00003f0001a4798000052c00d4c005f806db46153f8c0026a434d2176c7e000039e8f8c000000df0102ee0003f80c58016c067d800c2fa0e000001d80d0c014e00b60c00040e70000),[77766676777677767666777,11199919119191191999111,99988898998889989888999]),((4,0x33303033033030300303,0xc0295c0031f0016c00380ce223dacc000000015b80031cc00022cc001360000c73e0d990000980b278b20db10e9a407be4b3ec0063011c00f5660000ffabb0bd6000000003f80e5c0162380031e29600000d360000149ff434124cfb002cfbd40fd02000ddb2fdb2),[11155515151515151555111,99955595955555959555999]),((4,0x33033030333003300033,0x1cc00720aa7b60000000253801c602581e70091e000bd8007fcc001dac0060f4cf817786ca0f5228acc0001fe1f816081f21d361a220000db36000013aff5364002eb35f521bfb40002cf5bda2c86b8c9739da),[11166616616661661666111]),((4,0x33333033333033300333,0x39c98e00000099316c000000030036eb818000004b022c007603ce0141c002787360000007b380004f006ad8002b30022fbf000011ec001a8530000ae06f802b01226cae0000036ea1c000056e00b17980003f807370019f001986000207f000000857fc36ade56c000434cc1ba),[])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g4ok : ∀ e ∈ g4, valid e = true := checked g4
abbrev g5 : List CensusEntry := [(2995712,[((4,0x33000030003000000000,0x4d8011bb3ef531357c00038843f3646418030dc3800013dd71118a7f22c00016ae45210db0236c040d0a707aa401d703c00025aa7f8b6113a17581b2),[]),((4,0x33300033003030000300,0x118000082f4f61aff90c00041158000017f5e6baf00295f300002f89e98000001c6f7800003e8020b80c000000002dc03a57800067c0020860351c8d06c043e1b2d60824142378002df5f606c0068dbdb220859c5d9cba23770236c317b1f9aa),[11199991199199119999111]),((4,0x33030030303003000030,0x2806475cf0000000002fd7c0001245f43c00000066c01867e93e0000001cf002f013c06b01b00118fb6f54a2cfd3cc000000060dccc00003ed800bb00ae00b80b360075c013c0091ff0000ad14c0000ce00830004b14fc9800000006f80085c4600000bca6004d6000000003c6567340000af13de152f0019411b00000f4f000598027813fc004f0174e00073bffe000000011e0001418031de313e4d),[99977779799999797777999,33344443433433434444333,99922229292229292222999]),((4,0x33330033303033000330,0x238004c0111c00e717000099145f9d800000000a51f00001a207f13a5d2d78000000ac0261e00017b00042ac000250c00045f800142c0078dc0032c01ec0100000647e8ac37a0065cefe0000143f4922ac8200badb5e00000ceb9189879f67ec458cf00026597faa),[77722227222722272222777,11122221222222212222111]),((4,0x33003030033000300003,0xc0e000ac057c01d760013b802d8148a6d9dec000000009600e600e301b605e000008008a5ce0b6db036000fcfbdcb45874ff6ccd809adc80000062ff7410029bc68c000080eb5f8a6c0070c61f92),[11199999119991199999111]),((4,0x33303033033030300303,0x40196f80018f11eab13059862fd2004db00223ae3fb6868468d8000020dff46203ebd800d92e86c8dbd5ac390a4ea93f0f9056dcd4caf58e00005ded742a00ae5e0000535600000201782),[]),((4,0x33033030333003300033,0xd601b2103600000092efa282458027e7219a602d1f8013ede000012cff68db05de445c876584005406d800007683c812801125c001ffbb531d1ae00449700003ff6a04204497003ff7402),[]),((4,0x33333033333033300333,0x301028c0118390d0460007f1ee00000140fba078016feaccb0000000120518000039802fa8b00002acf9c000001ce000bfd65c600000034c019c002fc00048c00067cf800079b15700000271357000004b0286055bbc0004c4f000000b8de674c01665c0001b1cc0007a7800527000f7000a46c88e000000021e001310f6cc180000000030ed1f80066c68da1),[11155555551115555555111,11144444441414444444111])]),(2097280,[((4,0x22000020002000000000,0x1a7001638007bc018600e4c0053f21b000000f7ec000960286302ed37b443d8216dcdc4a05a3000001fad34db000000af1eaab2c0661860000000018358002a3801e9205b0000004cf2e00007ee0096010d800062bbccb10f8462009615126c22),[11411111111411111111411,11511111115551111111511]),((4,0x22200022002020000200,0x4730a0ef5c2000000a757d1b6d9221364a0121ded8027005c00002089c29b6c00001eefb05881ce400000a9367de22bf0013fc0076e00516c0005c05c780077c01acec000334c00099e980001fc03580c89db000018bdfbec600000000),[]),((4,0x22020020202002000020,0x12a507800000bb0057a9800017e005b009e02cdcac0000360016f9ec000010ef793582b13f0083c7e3a0adb98540b3e55caa628f6eb036c6db00007b0c7ea460001f61f921070001dbe1f82),[99799999797779799999799]),((4,0x22220022202022000220,0x36b78001c603be6b80000b59f8c09800000001a78005e0258030f25edb4363f906c874ba588c00003e98007ff80017806f80038025148893c00000000409c0000bf30005d3c0029d80082760002781fa6000d5b0001b6eec00001bd91957417000002da7435),[77177777117771177777177]),((4,0x22002020022000200002,0x6c0b2dfc0001c7f3e32282ffe78010950d01aa7cdb8000017389b260000003ed8013cb46000012e0196f0008f01241b559933499f180011c96c0000007c9d61e8fa8000db27f749822f5398000033d8bd96dc0f26d37442),[77377773773737737777377]),((4,0x22202022022020200202,0xd802469bde880d62380016aeaf7098ae9680000a78fb91ed6103650b94032f9d2ffc69bdb60293c5ae0000011a6c4a03f1c278bd7e48f366d80702c54f037333a1838000207e41ba),[]),((4,0x22022020222002200022,0x1700302adb7c00000005b0108c009730015c08d0e00075c037c001b00724a84c00000164f80033601f27b00009d16600006e7e6000017005ab38000200b020b000000012ce002d80b6003600f76002b30037b027c4d8000000005d6ac0e3800000003760099c00019aefbd567bc0019b964d7000000000fe001ee02ee0043b0002001463c007c70daef45),[77277772277777227777277,77377773377377337777377]),((4,0x22222022222022200222,0x6a30001f0010eb58000027800b9b00002f117800000d700518780008ce6b8000017801809a0f00004eee0000049dec44200c7530346634c00436c00061ef9f7c00000011b5f0000c7000300112c00067c00089b3541f0dde813688d399f800005f4ff60e),[])]),(2621568,[((4,0x22000020002000000000,0x21b6c59181f639600002dfc86091b0001e44f6c0000007f7d0f667d43cc1929b6c00ed9637a9b01c6b36a7d26dcd8b6d40229c0283000004cb792),[]),((4,0x22200022002020000200,0x17980f000003dc02173000128b000061569b0010f3f00000569fc525ef04adcc00106730b4db00ec4350d1c42198baa9e4334200001881f3360000da78f36),[]),((4,0x22020020202002000020,0x7960c00032cc0047fe000960ae000035b00282e178000012c030c002777e00002fc5bf357f8033c022ebc0002d808bb700018c0cc1c001ee02c9eab5f80000001f459b3e00000006db600019c8f00000095ff658776e0000583fda2015a5c008197000003ce4f030147c78000781f2a),[77177717171117171777177]),((4,0x22220022202022000220,0x1b2937dabc0000000007db0003bcbcc00000fd11d2e8c0000000001e0c04e00000004cb00107000b9ad5800000228b0000d6006d181834f3800003fbc46c167fcc000016957f8846b4f0000043f00030b000796002bc003e269900f000000000d301b0eeaec000000960140a5a4c006d980002e4e882db60958fa7cc38a0c0186e732f8a),[11911191991919919111911]),((4,0x22002020022000200002,0x74530000eb006ae0003e78000c7c002a1fb6000001a4bf25b6000baef62930bd66683f724c000dd3f6cd66c03af002d80a570011308e3000000906000b7bb0000186062d58001096c09),[11211122111111122111211]),((4,0x22202022022020200202,0x83fcd80001b5e7e66c536ebd00000bce87e24701f06fc0000130630000180bc600002780ff98002de018aeb21bb8000000008db82f3e003170032b0015fe00058c000780304a9ec0000afd5ea462de600cb983a811831c3df80000142f9a),[11611166161616166111611,11911199199199199111911]),((4,0x22022020222002200022,0x19a6ef00000127f3000011e03dc03d5e0000c18003580a0f865a836001213a3f7ead00240d862506d8049c360000b52660e13e600dc5b0c3f000000016e4b10c000000d9cc0015c067000d2a0dfe000000017f00058c009bc01613b0000fa214b80000042c00b01ffdf800000003838000),[99499944494449444999499]),((4,0x22222022222022200222,0x1fbe002e9c0023b3b000005db00038060002c47c0001a7f000e9b00027c00880202b0000000693fc0000f7807e423000006e00d0327e074000000a61ecae65c349d8001ba8b7a0c8db60592d720f24635215be000000013c050196e000007f018c0a2f29c000000e03eb8003e6002478007e38002b8177dc00096036c405905fe9390d2c09abc00510dd89882d41ae66),[33533355553535555333533,77477744444444444777477])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g5ok : ∀ e ∈ g5, valid e = true := checked g5
abbrev g6 : List CensusEntry := [(2162816,[((4,0x22000020002000000000,0x12000573debffe4aae0048706c7a4046c00018c0c6ca9c000014e03ed60008000871a811580003926dfe68090669011d43f0f526f218ed80194dbccc38bf90058a4300006d9a832),[11311311113131111311311]),((4,0x22200022002020000200,0x1b636b24c00698478000004a6ec3055bbc01408bfdba60679e00440d49e421e81b7a3f80034c99a3a6db000139e9f43461869ff0004403f9802200121fc058300585570000400b61012),[]),((4,0x22020020202002000020,0x11c78003951f430000007b70000ae0012c00b8c00130f6000054b4e00007cce7d800000c06b00016c046e004f020c00a61d000fbe553d0a34f200059ff00003fbe408d7fc800056965ed9b12e002b00af600096005e03e6f00036d8015e969f95),[77877877877777877877877,11511511515151511511511]),((4,0x22220022202022000220,0xd72f78000018bb6cdcf0000000017e00e760027809606731ec0000317c000ce02e54c00016dbc00023417d4f80000000d600ec0038013f7c18d54cb422802cff23ecfe059e25000171bc0000e4be49b6ccd801401c000194f1a),[11311311333133311311311]),((4,0x22002020022000200002,0x8aecb27a6000000007f02d80ce010980028c7800028ec858000018c001800058006db6d8b8f28f0001df765ce5490e600867b6bbdcdb6dd33a6000e3bfe0000133d9f800000cd8033801cc00d601b2169b800831bd10541800d6734d2001d47800047f8fba),[11911919111911191911911,11811818118881181811811]),((4,0x22202022022020200202,0x18073000046c01bee681b6000000005780315f80004b006f801a600080707cf00176e172f8680f305b000011720fb33670019cfa3ed4e0000000002d8001358001dfb000998041b8d43800000042c8060000007682d38000000de764e8b0000000166c00610413c000673f800000dfbf72aff003b50700000f6fe78000037c079573cb0000000e601843bc00001b00560000008700189f46007b8e4345),[77277272727772727277277,77877878787878787877877]),((4,0x22022020222002200022,0xc052c980006fbcd845001f535e00005491a227560003804645c0001f54cc000018e0021c59800009661c1c000000e8fe409b800000001b600002aef746b80d6c00583800522b2fc000000bc0241433ad3ff80025ac8742a360db89320099019ac008e6980000284ec1fa),[77677676677677667677677,33133131131313113133133]),((4,0x22222022222022200222,0x131a1ce7000095300000469b0de9b60012e1b0fc20780670c0022cf00058c020d800e858002770033808751700001be03a00bcfc008dde000085de000000dfdeaa330089c00ce010871e7c9600000000008e001ac00380df006c0c000472f00006980f86003323e52dfc000000002ad8007eea70000041c01d6e001de8c6000015c09180207e05800b4fc800000027ef35),[77177171117771117177177,77377373333733337377377])]),(2687104,[((4,0x22000020002000000000,0x4a7d1bd36db2adc010be002ee005e9d70000055e0034b5c6000000a080cdaaf77408f31cc0026ef1ee18c180051801d600103c0008d7e00058c00),[]),((4,0x22200022002020000200,0x1b801f78008f018c03dbf80003e855adb5e00000000004b4a28ac000000012c05f2fce0000044f7c0002866577e4300000ba3c49b7b806959f00023cd9fd56d801fe6efdb7a85d8002e18002c873e700000038fb8c00003c9800543800253005b0043001b769e0000083e9eea227ff8c000000926005ce00f47001dfe000bf0048c0006015c0b606380198027e56c9f00000000),[77577557757575775577577,11211221122222112211211]),((4,0x22020020202002000020,0x3b9fe886d8000000013300ce6be00006ce5556000000b45c001b24e80f000000023fc0010602dd531c000000ee00d300db684f6bd80001b019300000ae01cc01db8003d59800030df0000380d9c00d802f07fbdb135c009354e797c0000000039f80036c0000554c000003cef3264a600001c019c031c04f02c60133007f015f800),[11411441411411414411411,11711771717171717711711,11511551515551515511511]),((4,0x22220022202022000220,0x34c076a7a4318000000077c0013c007438c00016c0c80c00030600040aafc8b09617d2770088d4a5d802000887fc966e078000015807b8e3f7b36000000000d6c0007b70000398003d7e9fc7600000000009e004b02b3007ee006029b9bc000023d2f457eb0005c7184f600000002b804ae000278b000057e5b000035cc0058c03f800d556000018240d86000002228ff5),[99499449449994494499499,77277227227272272277277,11311331333333313311311]),((4,0x22002020022000200002,0x28001996000275d19304610707b000000f1efc4c095b7a08d8011ed87b000000b33f528008ccf800028df342180122aa60000063af333f7000ae60018e022c058c01cf00238021d8001780d30003000abba000c6e3dd1),[33133111333333311133133]),((4,0x22202022022020200202,0xd000668e9800001430f14c190c2099fb7d2d3e6005b018c01efe00033806ec00ba980001701c6028e00f40de00002b805780336004f3000324cc1800099e73f4a4440c41c00000001777800135802c0c000e9800efc010600020d1e7580000000045f8000802feb9b05),[33833888383338388833833,33533555353535355533533]),((4,0x22022020222002200022,0x15f00e78063930002781c1bf300000dc5180006f80e4b0002b000cb002069568c00000021a29770000003c76420600000001fe87e000005de00df003838002601752c000bcfe60439042e800006401f1486c000041dbd106c0157800893600032c04e3c0011c06c4c000),[11511555515151555511511]),((4,0x22222022222022200222,0x1de6436c0d51c7580000200dee36d809f3f0b00000159bce99f8018e016c05ed4c0000060114f000b737dccec0000000067006c0ca7d8084a0d1dbcd660072cf000074885e630664153b0000414c00000427a422a5c0003038a6a6000000038c00d5df09b0000000376c0019c032c00877300002780181fb2829),[11611666661116666611611,77177111111711111177177])]),(2105472,[((4,0x22000020002000000000,0x4c07434f600000ce0df65b600035cf54a53000ecf000b700b66000e0e00066cd90d800005d71f42478906c5a7b1a00000267ef3480297ff00004d425e488d92),[11515111115151111151511]),((4,0x22200022002020000200,0x7cfc0003f805270012c0188143ac5800000000b04b038000002f46001625bffd1c000000001701dba1341e0000000060700045804f00c86836b79760001e7f3e98542c007b8059180000f32600000a99c000ccc0016c01eff8001be005a03158000000d8b9b04fdee5c00007045f42a836c52715658e136400805de0002f5bb446),[77676777767676777767677,33434333344344333343433]),((4,0x22020020202002000020,0xbac39800006580503000baf0000882138000002ce006d804a9c1dfb83fcd80032de001ccd16e000003dbf80008d678a0c0000000ae04e0700002845800005e0085802818009e05095b000001fc0046195a395d1d185f30039f9c0000d30c00015809e01007e47e000069c07c1),[11919111911111911191911,33434333433433433343433,11919111919991911191911]),((4,0x22220022202022000220,0x44deed41800020951fb9b3a1d170001597b8226db00000fd97bc486c04323b800021b4e348b4f06000003266b000062f800470125ddc00008be7e9f800000028b800b605f8096003fbcda1805b13c000352ed7da),[]),((4,0x22002020022000200002,0xa08153681b000009f3be2100419f602c859387cd12b5680002a1380000213be0d036da22852f83a936db640d7398054fd528fd3003368c000146300000103e1032368523c911e66),[]),((4,0x22202022022020200202,0x20e3590c18c1c7cd0902450bd4a3c03ac01af0042c0310c000b80e6a7c12c0000000878014180b2af4b3b891fa4f8000000005c052c013238001ee004f800575ec00008f000e00900681f600c8158e00000188f78892e00ffda832),[33232332322322323323233]),((4,0x22022020222002200022,0x906d800c9959c000005383e0d3ef8000917e000011abe284c05f80d86007a2f9b37000000031814e019cbe0000a4e000cde006dd606adc00000000d0700046c029c019dd979300000003129e0001bcf93cc000000288780013d56000099db8000033803bb8019f002f006bb0004db60000169df05),[33838338833333883383833]),((4,0x22222022222022200222,0x2fc00e9bf121c780000000024600b74b0000981b00002b007fe43800001630039e000f00002d5bcbdc000000000380d3013c0c93d80000bd800fd8002e00899fc000013db72833000000001570035e003d807c3001ac004b00d322be0000046c0021e0001d8001c0223001b0887000000c70015db019368c00002e5ff60d),[99595995559995559959599])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g6ok : ∀ e ∈ g6, valid e = true := checked g6
abbrev g7 : List CensusEntry := [(2629760,[((4,0x22000020002000000000,0x95c00398021f1c00012e008b00e1f000eb804b014de00053ab0054cc86d8d4364960000007e98006b9e60cc00000022889e3000000129fe8020c0000000011c0358071f300004d1c0030ec005e66ed3de000000003130014b00123bc0000fff000df3e00004b000bf00138c001b12ee4c000cf1cde16db666d81dc507fc000001f4f82),[33434343333433334343433,11717171117771117171711]),((4,0x22200022002020000200,0x1ba1a87a76f13218c145fb688cb001fcc003f808e021bf00046c7b52bd800000000b606db4300001b60000da73ece6c002ec001d80af801c0b30000258003c012f800a2f00027a88c00000f41666000003e09ec3c0000005a380019a347b8c0000000070c0034a4b00001aaf04afe00000000),[33232323322322332323233]),((4,0x22020020202002000020,0x61b21800005c0d8000fc5600015d9c6b0000002de008d8001c027d0271ddc000000002580a02a48c00fefe0000540c00000492e3326b80032c007600eb806302fbe001f07700005b015f801e2780008e01b014be8000013a9fa5fde00423002c5801a5c00104c000884e00026308f580000010e921f58000000191c1602556303736800002f96fba),[11919191911911919191911,77979797979797979797977,11414141414441414141411]),((4,0x22220022202022000220,0x7d2b80005d800e600e5c2600000dc00c2c0043fc003c6966b8c000000005b6c0003b24df6000000766ec00024c7c0005f807cd5659fb0000000013536af00000049ce0007a91c0003c38000b80ed600458038c89c000005cf8001683600018c04006f667b64db343b00000418025b8015c0b88e8c000015580133014f407700000222e4199),[11414141441114414141411,99797979779797797979799]),((4,0x22002020022000200002,0x303c5f30600000732bdba321dae80006eac000063dedd84c0438c00350cc000609800836002b42300003038c000418099380002001f008f0000057d1e46db0d4c0a7304d91d623a36eb6c00013e1dfda),[]),((4,0x22202022022020200202,0x86cb859e8c79ff3741cd7c600158be80d0172e580004c1c000041dfcf65811778000d8de697374600048be000096d81fc10973000d4e38000043f7dd36d245c3c600000ca8ec5b353ffa000142ae7d82),[]),((4,0x22022020222002200022,0x21b4cac43000c948b8000002afb88c246fc00269fc00008a35f4ce4eb0000a7016c0bb8064ef70000045800389bf6000000b7158000078e000beb98000035e001f5800147001db80165f0008b38007a7002580330041d9a6005efb0000351d108b574004c0e9fdf3436c87fe4ff8f9a),[11515155511511555151511]),((4,0x22222022222022200222,0x774f80002f007300216a700000a701c000025c007ae3d800002580db00007a351f8203009e0056380008138004cca963e0000000e20e000003a9b3df0000000013d4f9600000113980007ac0002f298c000001b14d3e78000023217f0eebc00217a8f00000269e000078000c00234d80001ce4b30000025804de0033dbd8000019bc0014872c00000c1a0680c18e6f174ef8b3000000135a60000b6071b000),[99191911119191111919199,33434344444344444343433,11919199999999999191911])]),(2171008,[((4,0x22000020002000000000,0x57005c025c038f000b0980007fa580004b01b6d8045ab60000644d420cd800141baef4221d000bc7780004056cc1da2c03580c70106019e0053e00029c7e00000cf6c0003ef0013c0ae0222160000f3600360cce778001a0a97a9040ce278cdea7e8fb88515c004edb21a2),[11616611111611111661611,11919911119991111991911]),((4,0x22200022002020000200,0x9a234ee00000001700037003f80717bbec0000000ec0152a3000046e000db0000c23ccdb6000002090f861c7180004e16c8fc000000383c003f44ab60000007b800cc00a0601826fabf6446ec00330667f0000001ac01078008f01826000ec851380000005e00),[11313311131313111331311]),((4,0x22020020202002000020,0x3300cb0093800f73760600000018f8006fac0006c01458b000038133005b01c23e00130a17ea306c05aaeafbf5473b000cb0003c00176004b006c34d27a1a9800cb5e0000fd078a),[33838833838883833883833]),((4,0x22220022202022000220,0x853ec239a5cc000001183e41000107b7efda3600b700fd805e300374b00007600e3b4f000007de001b6021292593d95b000168a7908d8006953f7ab4dc002e8e0009980051c00222c530000014576000061b80037c00),[77474477444744477447477]),((4,0x22002020022000200002,0x130014c1b234c29937d80005b4300000187fda0e5f998660000000033c00c469c00003af37326b8000000009155f2980000000cb552600000061801fd800356c0014860006818001965cc000006633d9c00000019b8005760021e9e0000a3806ed800d0c00ab800fdf980007f00f2b0000380b7cf18d80000007b3800ae021f800fa6300017d3f3a89800000000),[]),((4,0x22202022022020200202,0x30b0574c3600df46fafcd4f01d6001b000fd80068b0000f9956bc00000015aeb4f80000013cdd8000054c0011807dcf00026d580000309bb026da05ff98eeec12),[]),((4,0x22022020222002200022,0x123ba7b0000008f008e032780036e000ce007cee600000a380002e001b802cfe000f398007f006aee0001fb0041c00fccfcad4700000000011c0000b60001301bd549c7e00000002b80f3f0007ac0150c0048871800001eef49300000008c12b4fdbefb33cc78000250a57000007a38002b0087803dc078dd8000482c0007538000),[33232232233233223223233]),((4,0x22222022222022200222,0x2ce00e5c014e033600778010b8008d80140c002467cdb82400d87ec000019f5f936c0000052c3f49d01b774643000006fd3e268efd0dba4d900863878000ba5de4109400dcaa6000136370a),[11919919999999991991911])]),(2695296,[((4,0x22000020002000000000,0x683f80227f000106e187c13000087d78a62000adc427f10236ec0000cb7c000002e4fab3f801896000292c001ad8def2be0000000006f3e000258008e001700398662641800000000246b00028a9d980000084b00075ebc0000334c0017e00),[]),((4,0x22200022002020000200,0x5b013c119800001caee00008fbc00055edc0001df802b8021801201b00001f2b0000003edc88563e00655ec000043800eac00be00ee0000039f003c1eac00002500bc2e580000000026d91b00059417800000578f966c40bd69ab470ad802bc4e000048ba5a),[77676667766666776667677]),((4,0x22020020202002000020,0xec1b454c4f80024519c000000833461836000ba330c53629f4d0b00001b8df896db3454bd41400895470000f66b00000059d728846778153ec18968b80001796002d9980000e00f6919c3800000015ddd128bf000000000fe07b80a8a5800065809e6005b01820e2ca70008a5bcdc1),[11919991911111919991911]),((4,0x22220022202022000220,0x3622761c000554d4000000214bcc551c00265260000142e42b13f68c000a2efda6c021c9b0000767f0ac980326b0c000009c3d7000001ec00ac047ac001a78015cac000a91d96b00000019dfe000047016078000b1ec09c00000045f0003bb0005b001cfcc0000476007260012fc000),[]),((4,0x22002020022000200002,0x52ee0008301bf00a996605800000053f800618047eb000017784b5800000010b004f015a546000027200aeba1840f4887002bf0052358000b8234a60000001e27bd38000000df00300098c3a0000000b03f0ad900502230000311e8c36d8048df9fe000001031ff4c3cc7a80000cf11f250db6c0004ee45f9a),[77676666776767766667677,33535555335553355553533]),((4,0x22202022022020200202,0xc2688fdb64438ec00020cf000002527ea8401c0001e57e00007f01c6009783c3d800000011b00719c0002752b0000011c00de00840773941c0068e00283800cf8002b30000cc0128f30f18ce51e862d800892e00007fed8136c1125c003ff72a),[11717777171717177771711,11818888188188188881811]),((4,0x22022020222002200022,0xcdf78f8000005313ac000000600b70047017c333800000d4c003e276000066698c800125cbec46b18001e730002418006b6180006f4bfc780000004780d3011600084e00010602c6001337a80d15175e4696c00c4660002867a6103f36d800034993fe94080000c1bc14c00c9bdee7a2),[33535555535353555553533,11717777717771777771711]),((4,0x22222022222022200222,0x5f8013003fdb000051802ec02017380001b23efa516000000001300017d3d99e300a0d8de0000003e013e27fc0000050b800338034c016c068fa7ff800000063806d80a12531a119b60000117782c28364c3a730006740b610120518000e60049c016c03ef0004b803ae00b6003600db000b23e859),[33232222223332222223233,11313333333133333331311,11414444444444444441411])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g7ok : ∀ e ∈ g7, valid e = true := checked g7
abbrev g8 : List CensusEntry := [(2098304,[((4,0x22000020002000000000,0x1fd876000190f8f50f7fe0201de000130d90f5300aa9e0000383e781b076a4460ff9b41c32e6d5236c70fb49dcdd12473000e99fb6c6f4770b0012db68dbc6),[]),((4,0x22200022002020000200,0x441800a4f2b3e0000007f02a77f000042c02de006700758010300011c006f002e5700009e023bc0000eb580000fb60071ec002c4431e30000000444ac00038a7e4f3000000050d88d5decd1e19c04172ac0000793f4324c3600b31fac7cd5b0278003c007560072c105c000000ce012b7000bf00f2701d8002ca6400000266f65),[77447777747774777774477,33443333344344333334433]),((4,0x22020020202002000020,0x4b93c00022730006e5756000009155c00007d18003046700005b0001e005b01a45170000027bbb000034c037c0b800001c030000a870006c26367000331e8e8e580d418001789c5a978000000001980406002b0087800638010efb8c0000098008edbbd9ace3800906003d600d3647800001941c00032bc001ec00),[77117777177177177771177,33113333131313133331133]),((4,0x22220022202022000220,0x1a38290bd800000000199f918dc000000037c02c6005d7b80002781e9c0013002d5e00019f006300f7801ee6b901b0000000011a380000300d1b800775cf00002a152fc000002af000816e0001196e1d7c0000000cb01a5c0020908b4e00000001436e0055d91c00002d59f20a481de800000c77e49191b9828c539e2),[]),((4,0x22002020022000200002,0x1180393f0016d04600000c133e0b721809e64cc0000cacee4092e8a780000d87001509fa832380000000005601416c00095c00a40ed8000018b002c8c002d8026d800003aec7a103735690374809f600016688375e18000000002478000fd4e60000000dafd60000013c0bab000804816e0003052709),[11221112111111121112211]),((4,0x22202022022020200202,0x838c001b3802ee011603f80ad8ae60000036c00c2f4c0000681680d244300009f38003dc047a580002f01bad4e00002e523c000023802809a919830207c007f8052c01dcc00126e7800005f78001f780010920e393b0aba34257f3400000351fa2337200005b96fe2),[11551115151515151115511,11001110100100101110011,99559995955555959995599]),((4,0x22022020222002200022,0x71ae396b00000000b54dc00000f804ee00c667b3d800000030c027f80051160002be018cec600000ec0086c036aebb77a9180cfd56ed2836024457e00026c980000060da426040fe0093ceacf45181f2c5e0000010e3cd4db026f89380002564dd8560d3fe4d5ec5dd31f5f3a),[99449994494449449994499]),((4,0x22222022222022200222,0x7f803580e1b0002a5f94dc000000066660005b30037c03843e00002b81d9c780001fe002bbc000782c001be01360db3313d3f35b180297e0003f43badd80000000105270000378a4c00005703e30010b70002abbc0006f8008cf0005b007577d8000005582f5b9e000000003acc00478e700001415c00018f8007320f6000004c042eefb60d),[99559995559995559995599,77117771111711117771177])]),(2622592,[((4,0x22000020002000000000,0x19f80048eac0000cf803fc0180204f00041a0f6051b000483b6fba76005c436180000296360d31b8008300784c0003fb0002ca9caf00000004165700001e4c0047b0012c0dfc27c000001f007f00a1bc0006d83c8d1dc00002fd9e52600692f98ad4113e7e980000959a822),[11661161111611116116611,11001101110001110110011]),((4,0x22200022002020000200,0x9e001c06580debb6596000000005dc0004c031600670097009603741822e1dc00048bb9b8dab6012f80067c006f80367b000173c0025c00218545f00155721b96c1b6c1c860de17823089df6ace000048aebe610d85c808a5d1fa),[99889989988888998998899]),((4,0x22020020202002000020,0x481b000674a7c936000097180000113ffd36db0b576580010acdef36014537c00005411f088d80118bfc00004cc7e9c6d77320269744f00000a2e390656f0083016c07bf80007eb7000026eccfc0000005067300000295f0004bb80061b0037e8c88fc5),[99119919199999191991199]),((4,0x22220022202022000220,0xeab61b68228005e021ca91a5b00000bf800cb0048300084a7000095de000164ee600000c04a3f800c428d7d2dbd8006143b800002ff18600000a3804b38008d8037f00235e00051c009603c0d9992b70003d95e0000008f9e4d4077aa71e000000007d7000643800057802cd8017e283800002897180001b02849e001f000df99),[11441141441114414114411,99779979779797797997799,77997797999799979779977]),((4,0x22002020022000200002,0x506a00fa9af00015246e0410d4007d4d78000152470a46d2418a38000c197f95183000017a7de0b13800eac008c8c000f7008243c300000176d1f00000e30102099f000000236d053a87e58410502ad780002193ffc82a6fc00a13b0dba),[11991199111911199119911]),((4,0x22202022022020200202,0x7cc0081f8001fc6b80001b8dd5f000000f4300145ae0000d0c48f700000006538600003abb20001713c000001aabe8b32e00078ef000108621c0000068ec00151f7fe600000033f832a6f0000000063004dc003f80df0026119460000000d5b00036db627ce39057cf0000000004ab60001f8527000001d1802b8e00105dc000e78033330000f40c0006b3f6000090260001de1eda07d00edd2f7650096db009118e000052479b9827ed4182),[11221122121212122112211,11221122122122122112211,33113311311111311331133]),((4,0x22022020222002200022,0x2f018c00a007000007b00ff70000160004d320ee600000001c602485800178210fb00000004c3001be008b3d067e000000011e0040002176e0000153dfc2bb5222a66e00000000008f989c0000007ab000c25c001b5600083d60001e1c00ee6fae380000002888d1b331c2857c2497003dc012f800db580039e00727c000fb7003e0000001d934c000026600c578000c20edbb6180000807d0d52e018714f00000df8017800f2c0003b3ec0000327800638600010a380034ec600001945a59),[33223322233333222332233,77117711177177111771177,11221122212121222112211,77667766676667666776677]),((4,0x22222022222022200222,0x6380dcc0069ff0000a6e775553000000001cbf61bc38000000011b6000021775f0a98012fde0001418ed2021764300000078bec8dc49dd80000004b802798015c0885283e2fc0000000002c0455c000000c604b00906001fc03860036db000005a4f919e0009e0008f0026560003180030007e0fc5bc000000000b3e0000),[11331133331313333113311,77667766666666666776677])]),(2163840,[((4,0x22000020002000000000,0x6b00959bb9be000000013c01a59d8000014c1800050ca65d80000003ae001733218001a7e4f6c4df0e00010601460022180016c06b8580002cc0005e8e000012cb00030cc00061800bb0004c07a3570c4e00000000fe05f8069e0015e000fdfc00000f4c1d58000000f38026a27c00002003000515d8000bc58005f770002fd7ac00007b7000),[11771711117771111717711]),((4,0x22200022002020000200,0x40013bee67904300001befedd23006c23fc0000b4457e466f36c0163e6a0dab37c020c00a7ac00022a96600000e07c00032c0026e001b60001577b6647d9786f030000000004ce12cdc0000000d3c37d60000000370015b001fd3e2fe0000002e44b00007538007237000043d9e00000),[11441411141414111414411]),((4,0x22020020202002000020,0x2e37c0000980b8c01cc60039e01058022c04b01004493b13d9580250f800002bcfb60b66330b000ea1ea0d923d80570047f1800000980067004c780040c010685a300000011c19991930002ee6d019801f39ed9a),[77447477474447477474477]),((4,0x22220022202022000220,0x11b6c028ab284fc846003bb77dc20d801f58006de660000478064e00061600049f800303891bd80000b2cfc2ec3c0001cf5ce000000205ec0000a4300039803e4ab70000041809e77000155802392902e0000000074be00b4bc000317c86d8db048fbc0092f26cfc2),[77667677666766677676677]),((4,0x22002020022000200002,0x14092f3c00a92300000f9f8135000fa9af00002a48e864f6c97445c00197879b34a0c0000648f8481346000002d3f30862c2df5cd58807800087c3f0000030685c000011038a78000002b7001d801a178096b300014a74365),[77447474777777747474477]),((4,0x22202022022020200202,0xb18f8e0000011e02780c3000e7f560000074c346560000000a700c818000afc0003c029a6b000019601d3c06000008d58002798010fc00292a27807000000000e04ee00002d80db58002e459800041e974291dc003b4e00031805e00ac02ae00cd80153d600004bffe00001fc0315380005701ac05380d300c300c6920b8000005b01270036d80204160000b9be84d),[99779797979997979797799,11661616166166161616611]),((4,0x22022020222002200022,0xdb6c00ee46c000046ee34804d17a0044e10c00004fd9a5a20c000ff80013c053809ad26df00000007df6000199beb980000000e72a3c0000003d48fc2d80000000686007b8030c020b00022c000f73700000edee6c60000000d76000df00f2c015c04f0096be580000182466be0002ccf7000000604fb29bc680007b877b54c064c643dfa),[77447474477477447474477]),((4,0x22222022222022200222,0x8846000107d036bb000000006b600698016b8b0000150e4b2c000000c9c7800015809605417e186000000019e00b80b800015700439300010d58d9def0000000005703de00a300d3800ed0c0001df000200110c8dfb451b27dcc0009bf0f84b601be00567aa5c00000068f0002d801760063316000039f800db20d144c00010a30000009174a5),[77997979997779997979977])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g8ok : ∀ e ∈ g8, valid e = true := checked g8
abbrev g9 : List CensusEntry := [(2688128,[((4,0x22000020002000000000,0x34c00036450c0000000c299a9d70000000012971800008f0045f80037c07e9800af8057007ac0036d6000c67600860000000047bac0d38000000011bbe014f0000000003800694e00005de008b0094893000009a8b5ff00000014ec00605f4460001923a189e47800085cb80002dc034c014ecc000146018e01884e2fb2c000363ee8ea906c010ecb80bcc5004a296000e98f800002c2aef6),[77557557777577775575577,11771771117171117717711]),((4,0x22200022002020000200,0x3d51cb8000009ed8007476f800007f8041801cc388e3800000002230034c04a13f480fc00000000049fe000143070a7800516bb37f8ad460005c0380b000343003f4760000a01c09b000116993ee7f807602fc02bb002d808e01ae32e000004002eac0009ab46e8b600d43000455ce0db000393af9a),[33113113313131331131133,11881881188188118818811,99119119911111991191199]),((4,0x22020020202002000020,0x1b80bf85e74136c033a1fdfcd36d801b0adf800001e0d3e2200bfbe0005243db318023ecc5f706c0016c4c00006c9640306313d6000000d75c001c602d81e7004730012a5ce00000b0000963c00000689f65),[77447447477777474474477]),((4,0x22220022202022000220,0xbd31800039e0002f600044a4770000020c028e16e6e0000000c03b00015c0bfdd7000004f0863800000374346000004180afc013c09bd13ac6b8000000005ab747e00000054c1c00013cc002760009e00f1c0071866930000000670063e006570bc000005acc00096030c14e58cfafb3ea6d153e00000000c2c00552aff600000022256600000033ac00031c048c01174fb801125c0000ffd9819),[11441441441114414414411,33223223223232232232233]),((4,0x22002020022000200002,0xd6cedc000002be00c130003d316e938000000006811f000001d6005cdd9c000004f257800005ef001615ab0000040420e000000b67da983003380036001da5800009e0006c00a07343e7800000001c32dc00003394cfeb6000000000380d6c1c0000c0713e04d3d0020f9363c025c02d980105803a30063b5a18000000701cfebbbe000000266b00033804ebc000a300ae025ec000),[99779777999799977797799,11661666116661166616611]),((4,0x22202022022020200202,0x106e43000008ca7820009d67dba234f21800151ccfc0be7400068acf75b6c0085795800000a99fa9b0220727c0000052fd48883c24ee0000eb19803277de6c049e62e6c02),[]),((4,0x22022020222002200022,0x3a8465538000000003e003fc013c000ca8a58000000cb8bcb64e0000000012be00076700170000001793600012a64300019991ee16a6ec000235c0007c12e000016b1b800034c00ff002c7cbb45800000008e6000164c0e1b0000000007c002cee00021db00013c01e5600050c00b770002c0c0050f800170081aa4e0000004fc001fd800a9630001be03ce00b6b7dc000004d85c3218000a27ec39),[11881888811111888818811,77667666676667666676677]),((4,0x22222022222022200222,0x61022702830000151720914a180260e68949c38000556fe421b600a1b7e00005617e6a60053e3f800010fb6789b18e26700037c7e664a4bc0000eedac0000758069801fc7478000000ac01fc01df50600000a188066a9de25fc5),[99119111119991111191199])]),(2106496,[((4,0x22000020002000000000,0x2d87d90c794e1ac00031daee802000883ed9a6c6d89d60003766e40000000f9fc8f6d6bb8003e1f0000143b9803368182adc65d254d81029a5f6095b75c00006ec2c000045f800e7219800004f3f9758f00000000038a2c540c000000003601f9f6d4f85),[77666777777777777766677]),((4,0x22200022002020000200,0x9d16000015c001696e000093bac00004937f00001d7801fe01242c000ba878000084300062c01d18038c07227800045aac000094c008b0043004e2f80005e793ecbebac000d6594c00000d493800000600bbc009e03747000217c00003e000c1e0012c7b00005a4ac00015024a60000026da700004d8c000dc4bc00001630026d25f62b0000858b50c5),[99111999919991999911199,77444777744744777744477]),((4,0x22020020202002000020,0x1b60002a7fb50860018bdde2a6c01bf532ff8086c00ec9633d53e8501f0000000b75ddb0e00000001358016e780015c3800196c5800005e5b7c00000150ac0006e60049c00f4b00084b0011b0067805c6006c0054ff66d),[99888999899999899988899]),((4,0x22220022202022000220,0xac02aa8f0ec000000018e0003bc00878006d58000a6091800001ee01466fb00000e26cc0001f78c000dfb166c3c000000014b00044b80010a5a600001298014c9636000001eb004160055e006f800ec07e99580000427000a38c0002b01cf00cf80100f46f000012e359e4d6dcd80a430b70000043eb20136001c33edda),[99777999779797799977799]),((4,0x22002020022000200002,0x1d0f9bc0a639b00031603800000101e866db6c000002047fec500785119e000001aefc18221f00f84731ef11a75800050b00140e000818003760006018000357000470168f000830098000071a8f02db67fd3b43800008927d1d91b60bc52bf52),[11000110111011101100011]),((4,0x22202022022020200202,0xb601ae00d7d8001d802134c0001cc6003de012c08d802469c0002b80db0050e8b0000084f608f9b6f30000005c05151328ee000000006b004b8005341f000005380df006ad8000706a1b630abc737e8fec0043186000024325f90ac0000000013c0c9801780f4cd600005a8fe5c000001d5800540c000f58033000001a970002b010600),[11333113133333131133311]),((4,0x22022020222002200022,0x36e000e3c00325b37cc00000030aaec00006f8010e1418000002535e23e5800000000762d800022923c00003dc036260005b01edc00c35e79b056db61f6063780000149394c028c7b600010bccbc50f8c918000005b01fb002b0051cc000bb802235f00000cfc1c00006980d718004d6004be0008d802d79e54bf08003c9beaf66),[33888338838883883388833]),((4,0x22222022222022200222,0x30c00a13daa5036001ec7cdfd128662836c000ef227ba705e300001c6020de0002e010d5d67ef000000000ce0095a9960000000c6dbee00000004f001cdfe8a1b053359b3d2c4001125c0000ffda83a),[])]),(2630784,[((4,0x22000020002000000000,0x3bed8000e0b80042c00abe000210a460000013df7800018c09604c2422572c00000000136f4f0f0000000096c000ec0130015287db2287003fa9748429a65448700000000017b0006a6003e7d3800011601980b62fc000000011b6d0b640015b70643925a68035bc145f9a),[11555151111511115155511]),((4,0x22200022002020000200,0x7484300000f44f571b8000000034c04d9ce89e0000000eb8014787000015260004a738000396ed80000730021831715c87b228d812b422e0000047fa026067fbc001574f46cda46c0007063dc0000062ee7d1be00000000184f63e00000026014ff83748c0000000075c00bc00c30284e400000163f808d8000566fda),[11333131133333113133311]),((4,0x22020020202002000020,0x4700a300ab8600064c027808618000565b0c8c729d97be60000000008b00e4c00f6b000c266fa000009bb03f0ad902eff8008c3763dc208f6c010cef7de89700217000412c56000001ef005d800943000196c007036000170088c00b4e0077e00f32ec78f00000000db0038eea0000000925e4d),[99777979799999797977799,77666767676767676766677,11333131313331313133311]),((4,0x22220022202022000220,0x2098c0000549e9b000000d5380000580008958000056f51646e00000000037430001bef93e2e000000018b300074adf000006d80446b31fcaa080d62ed835064f20a6ce6e9ed68c02c7ff9df0982c9f989bc0d434c0016f39800000779d2022),[]),((4,0x22002020022000200002,0x3ae0081d5c000005c008e03f0ec00062e004d969f5800000006aea63300000000698016c050603c5f00000072cff517654f000000df0094c0006ed46000002b3000407187d000020892ff3340d5cb30002085e8c6a00b67d800598fbf950d80044cce00000629f92),[99444944994449944944499]),((4,0x22202022022020200202,0x18c00fd8001cc01e36b00004ae008b005fcf6000003600befda3000000606fbfc0006f0df89914c000a77300005b00a8051c00000f3fac0001fc033e0052c001c0056032f0003c001e2fc000063017b000a67a36ecd7d5989ce000000004c7000878029c01c7f8000ea4e0001fec206c000f83700000456f35),[77111711717771711711177,33222322323232322322233,11222122122222122122211]),((4,0x22022020222002200022,0x4c802bb60306d000647fadef669b0003922df014af46c000c325e281e001ff585c0000003d53c78000002ba53000012b00756c0010ee001321a7800001b03fbe05552717db1e0b80057022c07b80b7d980007f8a4052c00000000),[11777177711711777177711]),((4,0x22222022222022200222,0x4e1c001fa793800003cf8014700459800686005c23800056d1c000258018620fd7000000000700c179fb60025121d5f36b01becf0000e278000000893e982090e000ddba812607e3e179d32ac00005672f12db010da6267d916930000f60022b0005ec00f70013f000e8a600001e01fc05060047a59809),[11222122221112222122211,99888988888888888988899])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g9ok : ∀ e ∈ g9, valid e = true := checked g9
abbrev g10 : List CensusEntry := [(2172032,[((4,0x22000020002000000000,0x3c42e0026d7f7dcc1069c00cdbe52fddad99af800000dfc2cb8c0000000bba43a1e980000000053470002858015f003cd8014fc4bb77000000006b018f1bcc000001447000196002f83c0097088bea9b2316cbf422),[]),((4,0x22200022002020000200,0xf63e00018fac000198c6e0000011be00024b577f0f000000001030008b00042259c000000ee300020d8012c034b70000a6751f8732618000111c1c0000d9c000654f80000033ec0004d8b5386000bf9fa208e3adbc000001d6015c0324faf30000001226003191ff600000001e8eb2e0000000125d6eeac000000003c009f8c000a58016e0092180004fc0004dfe14c000000379700025c0133c002860064600000241fa9),[11666611161116111666611,11999911199199111999911,33444433344444333444433]),((4,0x22020020202002000020,0x6d7060000f9855800001bdc002b81dac00b6005ea1e8c0000001fc036db6347f6cf00000f36d015300c7d111f066c006219e9ecd3016517b6000001e53c0d83faab60000757c68c304a7e87bee48c04a0fed82),[33888833838883833888833]),((4,0x22220022202022000220,0x822c000608cf000002ac00febe0000dc020c00c7000bd801341800141b0009f3360000628dc8ac1741ec1000367eb80000b8e6682a36829a818e14c3f300002b30008bc009847e0000100ee960012bfce14cdc0005180062c00585c0009b5800038029ec0002e037c057c0250cb6050f74375),[77555577557775577555577,77666677667676677666677,77222277222222277222277]),((4,0x22002020022000200002,0x10c801899c60000e2c1ce4afc8000164599e0c6f00338015801b806e600f86000c30cf8005a04d8000038b07dadb98a45f455f850b806070017e0014c000ba57bb33c000000001fab3902560000000016c05068c03b7756c835),[77111171777777717111177]),((4,0x22202022022020200202,0x16a454b8000000cb007f02580f4eb800006db0482e807c011300221eb300003fcf4c4c58001700570296c002bb002b9800c0c00441bb5f56000000002d80618011800028099f07be700076c59a8c0000000a98011600ad5800032fa672e0000000369e16dc0000004d92c0000),[11999919191919191999911]),((4,0x22022020222002200022,0xa1b01074edb405a15e76f200003404c000001f8f44d801fb780026f33fb13bfe60003bc0f66bbc0075c008f0026e0025807c8d66000001d0373c79e00000000123004eab40002dc5f06b815e60022b8010a44c0000a95700003f13d800000558013c0351ac00000e0eb800000),[11999919911911991999911]),((4,0x22222022222022200222,0xc4338000538067e0010a9380000b600e1f0003b55d800013f7fce000001b106ab6f000d5a5c00001eccfa8b06e3c00b0340000208b17aa6093c5c0009e5b9b6cc5600770014600fe0738c000830008e002d24592c00000012c0230000ab2f6e0b1892340000047c3ec51004aefb00001c4ba22),[11999919991919991999911,33111131111111113111133])]),(2696320,[((4,0x22000020002000000000,0xd86ca2db002e769c00000101fc8402e000054cf6c9c8e00142c5e0000392f00002600e2f0011e02025bddf2e0000000008dc00601f001a083e00001e97be95860017f896be000000005c0088600044a362300000012300b800e000033c025804321291eca6000002e4d0d7eb800b70018ea78000012e00f8a4eec0000004ec009e05345091700000003de0170fe0000),[77111117777177771111177,77999997779797779999977]),((4,0x22200022002020000200,0xf4e00224f16f8000000170081c00bc7180007180983c000bb00dcc00d29fe00000d18300000436e936ed36d86c214813d0eb4076677c81b24a00e89e00259fcc943783f63b8001dd772a),[]),((4,0x22020020202002000020,0x1e700b5cf0000bb973600000025800b58c0001b37000021c004c003e50ff2b36c5824f8600016052ae8c2836210c6bf3f53c0b7b001b98019f4b98000007600001c0003de748f86c000000000830026c09e93ffbcc42c00254cc0618000000132c00fbd700003ff30000ca5800163000),[33777773733733737777733,77888887878887878888877]),((4,0x22220022202022000220,0x6d83edf2fb6bb75c000000e4f6008da9a192d3dec91873cf7dba21901bea5e00022b34b467c00fe042060af0000002bbd3f000005279800093b0003b8001488ab80000004efc0001360000338f000000438f23103c1abe40dba),[]),((4,0x22002020022000200002,0x1cf00d6be3a32f000000000ee42b0000000f80045808f0033006c000232fecd4337b800000516073d6000000000d2600173802ad7b54d600000001fbe003f7801e1c00c08b0000fe01b367f7306dd76d801063600022830b000001c0976f800000034ade00007b80602066000005de0050018c3e365fb29d70026f0003d6300003a3006f80ae011b60cb2604f421),[11555555111111155555511,77444444777477744444477,77555555775757755555577,77111111771117711111177]),((4,0x22202022022020200202,0x608ff46000001aeafc5002fabc0003d13a1930412000945c06402018fde0019947000003fbd2d076002bc00407380003de016c09600380086c2c3534f90840f9a1d3c000076fbe46),[]),((4,0x22022020222002200022,0x1a4b950f00000005f7000bc04180df8079c018f980004b801b00907380007803000000e6fa188ee006e2c0001f002b98001047b70000017093000004f111180000001980538002b000370050d800019c66000000e9cfd560084fc00002fdf60b6dc00136efd4091bc02780a531d8000018796e9c600000000d60336d833d800000010bcc0008be005d1ec0000),[99222222292929222222299,11777777717771777777711]),((4,0x22222022222022200222,0x1700a01ba980000027e1600010f4e0000fc70004f020a4c00024b8b800005b802d802ecc0001c216000007f80117000aed800070ed6fbe0000000873d6460000000b80602b0000ef80003b00015801a17007d3f7f00003f04f7eaa60168c000028f7d901125c003ff600005f3a802),[99222222229292222222299])]),(2097160,[((4,0x11000010001000000000,0x36003b2fe00001a57de2db6000282b1f65403cc7b0000f1bdb130d80008c070000012a7839a832b5c0f09e8228600db270000c17f454eef00006e0027806cb0018c067804d2f000253000b80116001ea4d2e000000af802ad730005fcf461),[34333333333333333333343]),((4,0x11100011001010000100,0x4db143ba0a5e4216380001f757d20c8a866eb8000000002c4fc0003f810600b300542f800077c00d80017ff8000071ac885f77001ba5c0000d803580669ce00001ab6000d152938000001e1ec3c0000038770a23c0000000422180001b6db33438af9e0000002d5fda),[76777777766766777777767]),((4,0x11010010101001000010,0x116014df0da47800000001e6a4af000000f9d8000298000f807ec02d80db07bcbfa38546d803f18d7c66c0cf47b80005056f1b238004c014c6ec000032f570000057e000de00a180034dd8000034c001b6d805db84cd2021800d441f9a),[76777777676667677777767]),((4,0x11110011101011000110,0x1418b4f0029270000009ffcc9b11e6f0b00002b4d3a11210f8000346376000003970017530004cb001818003b803472560000117c00bd18001580070132f0006d82d4f13900000030f8f954e060005b30003600035e000007e4e000018645b7e0000003f4c007b3c00176004a01acb344d3544cded80001afbea20616ae00001a57d8a),[92999999229292299999929,78777777888788877777787]),((4,0x11001010011000100001,0x11b00001ba01e2b8081538001e575e0cc880580824f21e1b6001536417dd256004f00bb00906008e1f00059a4ebe6adb23868287d841eb8c46d1817a9518e000000873e66),[71777771777177717777717]),((4,0x11101011011010100101,0x64f003626000f356000215742907e000000000d601c9800aa1b3083c000000002cc00db2b7dc300051fee32db609e8fb73d42c6f0021cfc0003169b00000037dfc4db60000296fdb204e07b00000285ff489b000bfb0007af8003b3c00747800fe02418c0000c9e0013c018810f80000025c011b6382c22a7441),[19111119191119191111191,14111114144444141111141]),((4,0x11011010111001100011,0x17013675a7e6000000019c00ef80065300096b1800001c0238002fc003fec0d460000000f2b0004b006ec004180171aebb80000014700ba7000e5c002b3800093c0019fc004c59a61ec000026fc7f54430150d297b8365038893e390000000b0af64f15894e60000000001f24c00000613000e7e00067c00096380001780ec060005cca4c00000),[92999992292929229999929]),((4,0x11111011111011100111,0x775c0019b00d16005b11800081e7bcc0000017e020c0158023000ae0f00000026b79aa86008f9c73f0801145e00076516000001607fa4389e2f9ca86e479b0007e00f84d9785d84e00000ddff41b0be7d59a00000038bfb2),[71777771111111117777717])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g10ok : ∀ e ∈ g10, valid e = true := checked g10
abbrev g11 : List CensusEntry := [(2359304,[((4,0x11000010001000000000,0x1b6ecdc000000dad24600000000c003122d8c00000012e780008f005601b000a81e0000a0461fb2980029ee0000833c490d04277a4e51acb348112606a36190d1402e9864000001abdf74c330001b804f300058cf37c0000004368106ccc000000000ec035eac9f80000006df9),[37333373333333337333373,32333323332223332333323]),((4,0x11100011001010000100,0x3001f8357a7e48dc980869a3000019574f658b802b8052ffb0000062c00eb0095c0034c0089c014ae00217801fc028300028d8fe0adb0000db96fc5837fe0094da836a9b200753a7800007fbbc436016c0307d9a),[38333383388388338333383]),((4,0x11010010101001000010,0x5b026ba1800010a4938000003e012c04002feac0000443c65b304d5cad70000077a2f60640070998bdd248304ae06c9de86256c60038e7000019068cd242af66003d28d3000011613a093606c63c0003c17d8a),[14111141414441414111141]),((4,0x11110011101011000110,0x7151d58000000483ec000060c03bc5c16d780000000055075c00000960370c0037c06ebd8fb3c00000000a0c00040db1f65411600000c03a30003805b8066c03466cce00000011800149dd781200258e6dd4d012ddaf50b3280091fe5d6f06),[74777747444444474777747]),((4,0x11001010011000100001,0xacf790d800016d04f60b6007804283dd59217800009ac006f2ac0000accc001462c4f8d8000000008d700023806ae001f8330000160b7f0000014600e7e0010c21ace0007f780000acb89a60008e0af8000003833fe98a13957098000089f814a0ce2828448e05b6035ab30000b24ec2a),[97999977997979977999979]),((4,0x11101011011010100101,0x20bdd6a000356c070000004ecf23641330bc00364fc00000604fbd650680f9454b00000eee3996db600024969fe136c0151c7e00004b0069a6d7394d000df4c89eeb206001a60283b8001891b000033803254ae00000a2660001240e80f8000000097fa580000029f7c00000),[]),((4,0x11011010111001100011,0x5b800b6001bbf00000552f80000389f585300000005b243000016c060e9e0000b1806eb300006278000df009600db0009652600007838e8736045b7600014df425380269f5b00000441f200d90f80fec800000043fe6cd8696abc000fd576000000b6fe26d9a4c3d8001c9c7376),[]),((4,0x11111011111011100111,0x25d7e0000c700526001d6004601f9d8600000000258080768c8f000001c77e0ec0944e000c0b80000be7466b20c852380008dcbc110c0003363dd5067f47f00152461802b68c0057004c02d806b0073009a5ad1b0000000dbe002d8043fcc06ee463435),[71777711117771111777717,19111199999999999111191])]),(2129928,[((4,0x11000010001000000000,0x2969fcb000000004b30000490af000009700b601b7ce0c000002c6012c0306007ee008b01190f800005c0307ed80294e0005b6a3000001871ecacfc58028eb680000055bcbe2ac0c00819600006fda0a95c00d7ec0009e02822600003b012c0078049ffc0001b6c020509e00029de0fec66db64b6002d1ea600000145792),[17111711111711111711171,74777477774447777477747]),((4,0x11100011001010000100,0x32b0006380f8f9bcb800000003808b0009f9cf300000006bc004d4d80099ccef7c490000244e3e0c350005f2c8600000350e969b9b6c06338760000b3297ccb6c00075203cd30d802d5d108e0e01bab6182),[12111211122222111211121]),((4,0x11010010101001000010,0x65801c98007300a5801460021b6da1d3011e02780b22300001345f4f0000001a60e0000f8fadab70000000051c01eb1070000036c00303f00000913783482360fc4bd9be85910180055e34fb647dba8074a6e77800000785f34a00057d7f000003a578a),[95999599595959599599959,15111511515551511511151]),((4,0x11110011101011000110,0xc175d800a61b0000000d5bed64bfbd000013a6f74a0c53ceb800000047ff48004705afc2709800338e00007009b9c0bf00000001efe00051c02d8101e1bc008b14c00004cb60000003edc8452634ff800000549c00144707af9b000000000323ac0001ac07f6001070016c0b66007f00),[72777277227272277277727]),((4,0x11001010011000100001,0x1b6d27617806bebdd578a600d8530000adb600000173e868fff80016c31bc000006b008c6001f38009b8a9ce0000003f601c593000065ae6d0c8302e4c68ebfc10c00189b80000871a812606241cc8db0be4af64bd9a),[15111515115151151511151]),((4,0x11101011011010100101,0x36da9518006162600001557db06abce03e4e606fd75e00a39b470000011b004e494a626000000004a600fec011e023989e000005660020c004ec0028c0169a7c00008d806f801a418011134087da61c08337af80000f07c80a),[]),((4,0x11011010111001100011,0xc394e0000183ab8000021f8006af1a86000000f7006f62e00003b48e40be00000000df9c000806b7b0004d3f469b1c98000093c00174700037e0e0000d988c00009a0c000cd800f0e04dbee000000000bf001b009e5c000a6ef0f8000001ee60006180000959fecd7467b8560000000fb5f00003d803b0ae00001403141b800000000238300c00000022c00496001f657800001b38001bae00004f30000a04522c0000018c001803dc00),[71777171171717117177717,35333535535553553533353]),((4,0x11111011111011100111,0x8d804a6a1c7c42180230db00000b7f4854360000005fbe66de17a2aae00007d9d742240c016c00180223002346000d4e3c000096030c004001f1bedd1572c0665a0001c61e00000cbbfab6daa),[31333131113131113133313])]),(2392072,[((4,0x11000010001000000000,0x2b8180007f600b5700169760000e334a9f6c00000000358064e6e00001bc018ce000cd82b1e230000000004cb80030064dec000021a7b7515807efe9800002b300182e3000039803970010630000b807a1b9b60f80000000033808300fe00a6c000b1f0000a46e601ee8c600008bafc6d9cc9f56cb0000000004ec00f20c0018e70008db00033009603c0c56e000000fe028c02de0043000e48e45280c03530019ee00077b380001ec023d800d7009cd80000000),[79777997777977779977797,98999889998989998899989,75777557775557775577757]),((4,0x11100011001010000100,0x26da30642f669d0861b0005a693fdd6576a6003a97a08d80050733f24db0387d4e0000dfc3900b643027c01f3e8a2fcd011456fd800000004f0108c002bf8000a2f9ed67000000002daac00003a780003fd4c00001a17ab3b800000000),[]),((4,0x11010010101001000010,0x305e00007017e03a6b761c00000030c70300000277002d0fc0000ac04b03db8018970001b64c60ffd06f736cd0068fa64232018770009f800acc002b00e301c0f0000f806f80171b02a673649b64d2091f3a),[]),((4,0x11110011101011000110,0x1305466968fe2618000ac76f05b6c0043bd800014eae436d800003ac7920d804f1c6ac796000000000e6ef94c4e0000000027806b007660038060005aabc000191c000e600043001e700006e000355be8600000075803b1eb60000065600623d6ef2c00000003f1700036030972fcbf65),[74777447447774474477747]),((4,0x11001010011000100001,0x1b6c029103cf0000005a4f8b36db60c6d930000dcd7f0566000000000698006098007b807f8003c015dc8b000006380596d3700000020033b5f8000120780000024a7fd617d29ede000000011b007cb8003ac03a1b0005b00805580001bae039ee00000002fc0119e000960060c002cc01a1e0005c041aea7000002dec007646000ae44f000008c00fde78000002e7f65),[74777444777777744477747,94999444994949944499949]),((4,0x11101011011010100101,0x48339e23900000bd2e0000037b3f126083b70002bd0d8058c0e7f56000025c00ac0323aaecb5c00000000136c000025cdeea7cdb00005830009e0203fc0002661b5c0c0000000013004b037c00d5a300002d808e005b00ce02425dc00005d1ab341800000003b01fe570000d124f18000000cc03dc0436d9ac0000022f800436c22b26e6461),[34333444343334344433343,75777555755755755577757]),((4,0x11011010111001100011,0xc00d3bd81b00124430000387cc8c47db00067018c013730000c58000600d807d3e0002b2f3320c80000f170000022ef6253e430001c5479a83360002af13000001338000734e600003ce015c0c98014600db5a5ddc00000018959600000),[14111444414141444411141]),((4,0x11111011111011100111,0x3faa62d86000000001eb000380427bb894b800000000721606f6000000050ce400072b4b000001837896c0021ff0000047c7d8db0007236f8d2a818000115c001fc02ec4c00012c065580003c01ac02804158f0009152f8000001727d2b0ceb17c003da43ef8a906d808c6632f8a),[79777999997979999977797,12111222222222222211121])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g11ok : ∀ e ∈ g11, valid e = true := checked g11
abbrev g12 : List CensusEntry := [(2101256,[((4,0x11000010001000000000,0x2bcec300161bd93f636d8004a6c0002496c3251cc86c00062bedb6498308119e0004793891180070587bfc9801172f00007474bf64d8000183bed0db0000214782),[]),((4,0x11100011001010000100,0x506c1764b1c388d8064dfc00024174226123180168f6000002321f618001849ec0000dc07d90380a9183e06e00000000447001fc01de009600dc01aa2b0000293800175e000fe027807b006b60062e0012fe0000357c0000c36c16e7541a29),[16116111161116111161161]),((4,0x11010010101001000010,0x1507802660000000052c032f004b006d4310cb9cc000df6a9b1662e07c80000cab7bb4970002b8001c10e000012600299d28ae00000005ba81c6c0000001ee017898000d9f000fe060c0063800a93c00037c07e17b00001f25600011a3000c7e002960010037827efb35),[71771777177777177717717]),((4,0x11110011101011000110,0x320f0f30c0005af600000596d25a0c8055c3780001e373333040293157c64606fbec00320c000249f42164c004dc004a7001345800193d8001fc00dc00078012d1b54e70000000030600000482f85602121c80000008047c1b16e9fc00422b732),[76776777667676677767767]),((4,0x11001010011000100001,0x4e9e6e66000000032abe51df00000000727542bfb00000000383f0c0000096c00096b00057300358e0003ddd0a374030f8f50e422c780130144e000bfd5b000005b0013b9800003300cd800a58009a278000664c0016e01b6c00e8f0001ff73000017bbdf644c03eaff00002de42c58000000146002da6d7180000001f008d8016dac0001fc01e14d0219f783c7996d800407e4f536d81457ef3712),[14114114111411141141141,32332332332323323323323,72772772772227727727727]),((4,0x11101011011010100101,0x12a92ee00000039d8003380369b5126c00000000ae5338000031c06658f2c0000005c01d8030003103efc826001e43fb8000003aec002aae00105802b800e02cf580017e00476c0002c68460000017004d60009bbe0000c1de7b74b326c0009422c0000330055a54f460000000349080a3000000005b0001fa858000002b003e24e000010700076100101d80000000033e01ab960002387000387e000148c000a8700064a31e006c13d4f65),[74774774747774747747747,79779779799799797797797,37337337377777373373373]),((4,0x11011010111001100011,0x1b6d9003d749bfce82036003b9e9ff69951e00000f00830116001c057028118001876003180df00cff7e0000423177322c1bdf400000bf7dfb8b7b80bf7400000aa3c12a6bb5800000b1803b70020e2c9bc0000005701162e0000678c00004ee000638011c0013c008d800101b016455cc805),[38338338833333883383383,13113113313131331131131]),((4,0x11111011111011100111,0x6a31b00003c9801be0007800126700008f00030096000e028f0065804930f00000b84e000066b00012e004ce2a3fe000000052d80013368c0015ff2b7a9b6cff83380044dae46afd6c0017700fe06f804ee96000052ce300002f4600087c580000f6011e02be00f4b0006c026f6da7d1),[31331331113331113313313])]),(2363400,[((4,0x11000010001000000000,0xdb10174dc566a0c2e4d418001509f6c574e2b71770000000005c00eb9b00000bc0611e1800005b0033004f6077dc9aad01a8813dcddda809b6da05dbb001dcf3f1ac604266164e0000000b60369ac000053f0003e7002b804a0075bb78000203ff31),[17117171111111117171171,95995959995959995959959]),((4,0x11100011001010000100,0x8e000bb001b0be55ec0000000ca58003f80ff360000c030000db86fb0c0000000418096027e0990600000004700727580000b19c846dece0374956d1a3fd00130f0199f289a3c110ecf7c3c931fa180000d1ee0002a5e000349a0cf66000000005b00f84c83000000080228c9f27d96096fde000260df6e6d8093bec979a),[74774747747474774747747,78778787788888778787787]),((4,0x11010010101001000010,0x1b02c92ae4333603aaf0008a3c0000ffb8000006f9e659a1b4b6d8000000004cf0005dc00130071b002781173800056c000cf1c16600000001700c537fc00660780000e7d90cdabb001dc013c010e0027809b0000128fb42906c0215b7fd781a324eb5b0000bcf9da),[15115151511511515151151,98998989898989898989989]),((4,0x11110011101011000110,0x6c024ed7b948c79d6ee00033d5ca054766003ba603800001bf00ae033eb62e000000e8c00db008d51879d5286001251c000f4beb800004266436000000b6007600f07c001b9803bf004b00626f6000005e005b000dadd866e000000a67f46c00a97e00001c29f56),[75775757555755575757757]),((4,0x11001010011000100001,0x1f30019600eab7678000007c7dee6000000a701897f600002580885167dc8fc6b3678001ac00a1e5c00002d80dec76000016e001b00417bc3790f60a97005b8043bbc20c0000000ef003417e0dc0000003f70021c58000601c4e8000004d6f6e56e01ef00f7007b007b8015980084f9800027807f00440228ceba19),[14114144111111144141141,18118188111811188181181,38338388338383388383383,71771711771117711717717]),((4,0x11101011011010100101,0x4f0219c6ed88e000000000658032780063c004f01bd83000067804b007619800d75e2f6a43e01265abe00000280c001cc027bbc0fcc000000036688cae605034bbe002fc8700000704f6446c0ef737fba354180ced67f000001610218000010370003e85c0002960097d780000ec0266c17b8000000403855c001525a3f5),[94994944949994944949949,10110100100100100101101,16116166166666166161161]),((4,0x11011010111001100011,0x160899953700008a3d1c9b44b27e60000645ce00003dc0711736000007f001060017cdfaf000000545e000604c1ec02a12fe356db0134c22fe804612c8015b47d4f76985c6f9800000349bc96dd18acaa6001e1f1800003efa6462),[71771711171717111717717]),((4,0x11111011111011100111,0x83000243bbdf800000001ee00ac2e0001a5e000aab255c000000b8c00f96e2d80000013c001b0003e00154cc0000bc0735138e000000c7002fe0000a69c00004ff0032cc003601927b60d21b6c004c0180000bb1e30b7f0164e400003db21ff503c005d802554c0002dc1800106fc00011bf5af8000000226b0002569b1826000000000b80006005e00),[95995955555955555959959])]),(2134024,[((4,0x11000010001000000000,0x64f0013c06ce006b004678000c17000400a23000003d0f00036db000446bdee5e80169747b046004ace000249686880024a7000055ac501c8c7b3020c3ec964c029c037e67186760000000008f01fa70002adcbd6580000000314a3f0127d71ec0000025ef95),[78778877777777777887787,18118811118881111881181]),((4,0x11100011001010000100,0xd87000aba600034c048c022c0570127003f8005c019d6000c34dc8b80760c001d3f8000821518c00000067d80085801ef8007f012300e78036d96972fd8000495d1a42b6d800a80db000012c5478221cccc77021f1a70bf1b70007793c000004ffd04124abcdea),[76776677766766777667767,18118811188888111881181]),((4,0x11010010101001000010,0xf7017018000de58d6d1800000000670050b80000003bf006f129f8000002d7000e78ff800000ac07f600986185a3000015b300000042fd01b861c0006bb00039801efa5800014700ebc01f0c009518005700d5b00036d8000b26c7d55812763e00068ccff14d1b0d9298e000099a71297c71fe0000002780c79491d578000000000338007f01f180326014b00e9580003c00),[73773377373737377337737,95995599595559599559959]),((4,0x11110011101011000110,0xfb6000249801be037e009e00ac0795e000ad8f0000b2c001cc000730000ab830000055b001867c0000f8e000cd803620341e0000ff68ccaab80080c0001600137c0022bde65bb800000000980265be7f60a193000bbc0159c1c0000af801d80f2b0003cd43a536000000002ee0022974c30e000000000eea7f80000081800bc07dac000),[38338833883838833883383,14114411444144411441141]),((4,0x11001010011000100001,0x36c237e2431bd99bc800499e30e759300fdd360000028c0034cbe98c00000007b1f00001caeb75a980000000188e9d1c000000fa3000c9d4700000763800001b800047003ac00ec075d8dd60000004c6f80007b58009601b6d873dedf00040e1b39104b7bc001806fdb2),[]),((4,0x11101011011010100101,0x64136c00204ded95f802c6000829ac37000000032c022701c00002de006ad800136d548c5db5dc00000002cdc000c18005c960000060051c004cf0004b0007d180004874e18000001900525f30001376f74014c03ae5e0000192600000146f9a),[73773373733733737337737]),((4,0x11011010111001100011,0x24ed60000f5803a3004f5700013c03380e4f2c00007780051e000a03960000185963f00154675e65fac000292b9380000009c7001e567b391800000002be001cae0001039071fb528c0e40a31d3f9b06010763a79aebc00049d7e6000000241800e39dc00005f33000159803b54f00003898000b30002b009af72461600000000360446b38000393d9851),[31331131133333113113313,16116616616161661661161,14114414414441441441141]),((4,0x11111011111011100111,0x3d8022a4c0000269ff8c000000570171be0091dc00000cbbe4480cf19000015f67800000133f9ace3298400004813ef10557840006f367ee8460f0000303fa5e70079e0030c0278046f000198033c009445c000000c00),[13113313333333331331131])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g12ok : ∀ e ∈ g12, valid e = true := checked g12
abbrev g13 : List CensusEntry := [(2396168,[((4,0x11000010001000000000,0xdc6f37c61de9f314e3ae000162ea600001160061fe000088c002cc0128de0002180c000007c001d77f80000635b8f8e0000000d5d800656e00026baae000000b4fc0000078002e00670138cc0002b1b7a61b8000000000d5747927000000000ac003c01d6006160009ce001dcce58000018ce000203eee000001b6d89),[12112221111111112221121]),((4,0x11100011001010000100,0x3300ac15f00000ac9eb800002fd8005e03b230005701f0c000b80813fb40000137afc299e002d8105e56460000001d18019602be01fc0306c059ccbc064019c7a3406d990001d79cc7ba52300c00700001c85800035780027e001b59c0001e437b000000),[10110001100100110001101,34334443344444334443343]),((4,0x11010010101001000010,0x5490ace0000006580dcc01378020c021248e0000009c9260000057c022c0652760000de6005a1a5c00003fda180000cf35f506dc1641aef41235f8fbc862a3600163fe3c910c1cd0300042bea0e9b6000073ef7a362f800e9a1ebbc000000045c007b3b75cb800000002c4812e000000470069fe00004b4b80000966d580000318b00063e0047185800004d80323167b65),[74774447477777474447747,19119991919991919991191]),((4,0x11110011101011000110,0x18361493d2fc290d91896ba7907454420e6db70140c01c8513000005d838d326ef600704300003c373344e8b6003b0380000b11918882c0052c0093800504f80000c7160000427cd99),[14114441441114414441141]),((4,0x11001010011000100001,0x60dcd90000013afb144047a96c0000852d19a906d80077f8fe000000768f5200b5bc000ade7000005573d1bf70053d800fe03380c7c00a931ef00000015aa30000043014446cb000000e134a2d3faa78dd4aa87cfd14c09dde14079a),[31331111333133311113313]),((4,0x11101011011010100101,0x36c14b9ff355b605f4b85e0580f249c0000008b00e8c00478e000785bb0000096005601eb3c00050a38000706d800000c487a2c719800017b000b16d6000016c02082e0000b033c6000006627c0003fb0041b4f4e7800000005a7c000ce00b57c00023e2547ff000000000aee2c000054904c5800000034c002d1ab000000),[72772222722722722227727]),((4,0x11011010111001100011,0xce016c012c03730075b80098ce73000001a86db8243000b159380000163f21301a595c000158fe081ac9801e0f1df72218066afb6a877a0600001470061802360067a960000450db270000000),[19119999919991999991191]),((4,0x11111011111011100111,0x138fd8a854ca7800000409c02300026397000000a9fec91b0c17f7c979cb1ae6824007a3f9ee917b000b9de00002e0268300033f6e60000005b9e0000e150b00000fe032b000a38011e7f138000000),[])]),(2097672,[((4,0x11000010001000000000,0x52c030c1c0003580ba778a72c000000001f005d80057c0026ddc000196000868263b1801167fd056c9b64c001f268cd342caec35800000000f700f7001b80174e6000016161800000b6f4e9a4c00000000220cbab8000000176000558012c04d9b827fc00064278000005958400d6c0dbdf43636d86d811c000d3427a1c2),[95959999999599999995959]),((4,0x11100011001010000100,0x286c1d0f66ac000003f6e31490e010fe60000bab8d0c1b1e90e780000002a8fe39890dce0034aff000004b1b9d02a7b00000b3d8170000000dc0119027e2d70000000000d30001730004b0044fc000878039a30000ca600054019e04ac0000000011207a29800000037c047ec000d5b0001001752f60000dbc77f35),[71717777717771777771717]),((4,0x11010010101001000010,0x12000f60ba01b0000cbbe88c001125c0001ffb9d93600046c36000000eaff5305aef6f0089a6e14b224449fa267312647fe648d3802e004a29600002c7ce85b6c0039a51df8a),[]),((4,0x11110011101011000110,0x600a03700007dd6600813fbd8001aa5f5ed9525f0000e33600010602780bbc00db6001bbb4bb80000008f010b006c05cb7c0000413f0323dcf000007c4ec00019300fecb00015c0e30076012f8012c035b007d6008b008d0c000044416aec000000000e031c02426d1c57000000000ac013a700009df80006ad8000),[10101111000100011110101]),((4,0x11001010011000100001,0x9bd7404cd82c00019486000000758e326000f4b3beac807790d80004103c000002ba5ee90c09217b00001527dd6303ae00e3600275c0065809600ac01af0050b30000527001daad80000170011df0000afc005a70013dc0015809b214bf3b00000f5dc845),[72727772777777727772727]),((4,0x11101011011010100101,0x4f03138006f008f0124c0078a3ab50380000000005dc00258046c0046fa57cd72c0357000a30003805d802f6004d7b5e000007285c000132ed1298000000003001dc00a1800e71a9fc00000039b1f15800000026a047a7152c0000035dec4836c46d025c000296837324c0bb86c000ca69b0ed4bb9038006ff7a22),[71717771711111717771717]),((4,0x11011010111001100011,0x42dee95980000000005dc0003b004f30010fb1b980000018c0c24d30000066c009041bcf338000000007b809899e0e00223bf0000055d760dada801b008c0005a1ec000001517913603db685ee9ad802b0073c01e058003c02e3000007298f80000ebc008ac006d93bf3b00043e3c0000064ee754bda8302132bee598e1b200007ddc00002edf8a),[75757775577577557775757,98989998898889889998989]),((4,0x11111011111011100111,0x7a2a1c00000451ed380000007603116c00077bd7c146000000009dc007300d75c0016c09b6d8d0a261d7322db6c585596f0000758e970ad8039cde000012f7ba0d8060c02de01eb6001c70035a7cd11c00000000258013c096034149600439f00000247dfe4436db4580cac38000ec6f02),[37373337773737773337373,13131113333333331113131])]),(2359816,[((4,0x11000010001000000000,0xb467f8000027806894b0d700000000502e7ad1c00000000d3004abb97000000c13800060811b562e600000188ed002db6f136c0001af3dc21800005513c936c72056f00018497ea0fdb0160640012a93367c2),[]),((4,0x11100011001010000100,0x55f6000d16006e6c5fc000003aee00076014b0072ed86d2b000000001b6000001427d161592e60dd1b6c0432e8a0fd2364f000063dfe980000031c02b3c0019e009e01544a99e0000000c30017e9b18000005312ac0000090680001a12e000004a9edc46de2),[31313313311111331331313]),((4,0x11010010101001000010,0x36db6c08c003a9ca4fc596038c00b60033e005fc1ef6000000102bc0007bc5efd91301c60246006b8005b0042730000a2f6d3580000000db6c00000093be576ef73ae0000000f778b70000002f010aacd8b80000000ec074f800f9c719c460000000045f0010f00281800773000076780000),[78787787877877878778787,32323323232323232332323]),((4,0x11110011101011000110,0x105aa380056590f4c2a1df00086c5ee12b66430000fad97c136000234ef36db20069bb4277180b27c000eaa7b00000590e79b2606d60526ed163d3c8da83dc9becf800095513a42),[]),((4,0x11001010011000100001,0x6002bbd60003aa79d6e013d52b0000089f4a4bd802770071b0029fc0012b8002fc180004250e60000052c017e0109af00002527000135c06000011cb16fe0000001236e3a074d309580b6045b800d46001d804460069fd0ae6c00000001fe00d16b9800d56c0000ccb88d0db0113feb00004fda69631f7c00325a78f46),[13131133111311133113131,34343344334343344334343]),((4,0x11101011011010100101,0x34759a61c00016910fa2c09377430000017f3f490f005701c98011e003e017700ffb2c2d6e0000000005583800006d86efcb60000ac7c868a500ae0000096000f002b015c0df0091b0003dae0000e12fb2b0361e8dc899e8008b772182),[74747744747474744774747,72727722722722722772727]),((4,0x11011010111001100011,0x30c50f63c000777c866b6001b17b25a6016c05380b9c001f004ac01d3f8002160014cf4690c000000006d80000e66fb75db8016689e252d78c00bdd68d1fa0800cb0aff6de9b0088970000971e812),[75757755575757555775757]),((4,0x11111011111011100111,0xdb128219700002ff8e9c400369fc0000008bbd92ec02b3000dbf0001dd0938000002cd44b2ab80000000027800e016c00dc01a06c04f676c000256247592010d33000110ea00000005c8fd28781beabf00001043470c35380011cc3000035700217800fe9f458000000),[32323322222322222332323])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g13ok : ∀ e ∈ g13, valid e = true := checked g13
abbrev g14 : List CensusEntry := [(2130440,[((4,0x11000010001000000000,0x1b80d998d80000ccbe1582c8f8007de43ea9300ac8c8c00000f15e24db0000f0d7b3570196626000005e022c00ee003d98004780acc00bf9800258050412e8ce00068b60000097b4d549e57d9f58000000006c3800bbe47000019800088419799),[14141411111111111414141,92929299999299999292929]),((4,0x11100011001010000100,0x485e82d64e8d49b6d9050475d9b800000000ed469800003380f4e6000458082c00960f64bc00000006f78000ce024fcb00000307b80000d31c0011b000c0430106f95300d8add2d6db19a09c0053bfb21a2),[]),((4,0x11010010101001000010,0x19f0075c02bdf0000e1c00159d1550c60000000018c09e05770037e01fc045600093678e9dc0072087e54d8d46d355dbe0c0f0079e0024b4c3b8c00000000bc05038001489c00017989c0000fde0019b1e9c000001b01d71ec0001c27b70b4368b6ce00e5d7d000016c169f824001eb6b80000976b496),[76767677677677677676767]),((4,0x11110011101011000110,0xdb0402db46c960db13420781e8498cadcffb7e9b000252780000575faa2f0112b62dc0000009e01cc00f601b980258016ea6ab00000004f001190000000ef9e250c45bf00d1d2),[]),((4,0x11001010011000100001,0x9b0075acc1fe1641946436cd23600a98754f7c000000011b00044c000fe00ae6001960130c002d806c8030b42f618285518000a19cf99cd8000000003d2bf756000000096050c01486e0002211d410c97980007d9c0008d8dc00001700ff5800015ef6d7f000000001748250a1800000000d2b00056014180119be000046df65),[74747474777777747474747,15151515111511151515151,38383838338383383838383]),((4,0x11101011011010100101,0x286000404ebd9980c2fd803d2f3180000040fa122e05800024a78600000e34e000107800e5c0007d1ed27e000000000e567003d8f8ca8604ace9d03ff20002409f7ab67a7e37dc853ad0006117f6daa),[14141414144144141414141]),((4,0x11011010111001100011,0x260b2bc01f0f7000058b362ccf2b9cd9b1b0d0ca2b000000000d6c000ff002b807e1f93a7800000003eb8006f006b016d801b6c058cf8b8000008aba5665fe0001a601eb00579c002d8e58000063c0072780001960009600c03ec38001a70c00001509e8212d262db6b4bde452),[78787878878787887878787]),((4,0x11111011111011100111,0x11b18002360144e000728c00033eb0000be9dc000071802009e8780005f3b82960498efbf202273a1b643e37c00009b580022043918000000a5700088c00cc98003626000bf01ae52211b8000000037e00abc2cd800000186d8480995c002c2bf8e70be03000342aae42f000000000ec211efe0000000045700013b6c00033ef3df3f800000000da8006388701),[10101010001110001010101,76767676667676667676767,16161616666666661616161])]),(2392584,[((4,0x11000010001000000000,0x7f00fff0d9ae000000033601f678000bbdd800012411c00005cf0003506e000020300106007f700030c8c0012fd8f936c005b96fcbd5a2c06e6003544e000061300258048c0170a70000754a600009c7800698055e001bc02780db4313f21e00004b2f00000053ae95),[78787887777777778878787]),((4,0x11100011001010000100,0x15b0e00002d9d8000058c00fe035803ae006ce0004c000e009ac0062735a836d56c41588c00000056ba4a6000000d9c0086f6bc000003d8010d1a643470947c68e56ef007da7000046f80017fa3c00003f98007b7002b812c067000d3000e300260043000390300000e4b80000011271b696006f00247001f91800326011e4d2c60000002f23300000ac00),[98989889989898998898989,78787887788788778878787,73737337733333773373737]),((4,0x11010010101001000010,0x11678f00026c81f2b74181c163e00001751e869142c044970001ffb8104497001ffb00007b5f40514380031e0012f800a700670067801580bff000f70039800d807b95e000167a688ed801be6e37c2),[]),((4,0x11110011101011000110,0xa4fc000084c008739f8000072e006d81107b000106643330512fdb0153f3de00001753de875b60014b7eda2506c00131a3f73601357ed800000deafea46e68f176fd7f445b6d82),[14141441444444414414141]),((4,0x11001010011000100001,0x692b2be000000f7007b83721800000008ba46378700000000057009600803a8a087b528040ae000bcf9f1b0f343f80011d7bdb26016e35418000000002bfb000397004f300208c00553c002839fc000033806a1c00098b8c000051c6000186cc0000c08c01bde7357fe5b8daeeb000ca73b129b6daa),[37373777333733377737373,16161666116661166616161]),((4,0x11101011011010100101,0x18947e000002d8034f3e57fc000000001e6260000587800b0dbb000007603b2a81f0000007f6006c22bbf60037ead800001ceb2114e60056006e01d3f800268f00041804a372dfd800000003fb61e43c00000001b6022f5ce8d3b3ae31693000000000b32e0004f309d37000000026d994b2c600000000193002c27348b3c000000000da03fc600000011358000560067004b00c31807c9cc000000317f369117183631dea7c00024f2bc01279d00012fc7b86),[98989888989898988898989,35353555355355355535353,72727222722222722272727]),((4,0x11011010111001100011,0x6c72270000000d800ce00d13c00019987430000413f624605f377800003c5fa4bce7500001a1fdc086d9e763633981a9541c000007c00c4f8001ff00127801d9e0020ce13a1e000000011600),[]),((4,0x11111011111011100111,0x9600b700d3807ee00180e0006c0e0009e03bae0006e800fc11e885ec4e9f26000000015f8029c0570194c0003300dcfc0010b00670037003e8c00164700011c013fbc00020126000170de06000002805a9cc00000041809e010b3b7800000a33f212f800000006fe2b800001c1c000214e4364d),[97979777779997777797979,15151555555555555515151])]),(2101768,[((4,0x11000010001000000000,0x306f600373fb00003705f88436d828ec005909589800000037c0720f000097700028c00bc00846c2592732ef2809a0f8041c7be000003edf6db2d9405210d3281da2f017dfc000f3bc000e36002ee00c3009ecb24f0000000fe00),[37377333337373333377373]),((4,0x11100011001010000100,0x572c025c6436d90c03ee190e92390032394b000062b4cea36000012f0f85ba01f230000000efc015c0456002ec02a8e7000026180060cea6000003fc005b000ca5b6000016a660001de1e00013ab80004703800034c00e600a3801d800701be60008c0000268fe0d),[95955999959995999955959]),((4,0x11010010101001000010,0x70460004964580000076007ee007b80ae00980de6000ae3e00009602c9f083906d9b686db02c568ee84cd80587d17ee917568c045feff468a34c800051dbdb689b6a01a88064000042a97d0681ba),[98988999898889899988989]),((4,0x11110011101011000110,0x2802c7e0000010ccfe8430001b59ea9b9a51405fc000004b9079bb61157bd9a1a85d47cc00002d61ef923004468fec5695800bb0c001ce9980000c8fc0001cd19c00000f7c0008003e7f600000f981ff5),[94944999449994499944949]),((4,0x11001010011000100001,0x4002d1f80000bb1cf350c1027b0000df57baaee0000c012e016630006b00e85e0002d0514eac00000000190c00029c010e59800000ec00cc9e0000dccbee4b30000000006a76e00002ee013c04c0041837800006ec03dd486b572020379a7a7987360f29337d1a2),[75755775777577757755757]),((4,0x11101011011010100101,0xa7b78000100fe9800000f58026222f000003f7000ac02d8001806e7000b68c0010fc003130002e3c00038600736b70000070700001328700000d682db00000196036ffb00004780a8e000ab002db001836c000a649ee5b16568c9f1fb8cc314360337233cf56),[18188118181818181188181]),((4,0x11011010111001100011,0x1346c408a84600013c163c028010156e14e322900c4332dc00000001fe006700df800ee0052a18000570110780006ad8000621e7f2000000c0ef6118000013af9a6db6c000021c788baec020a68d82),[]),((4,0x11111011111011100111,0x8000ca17c00000032afe0493c000bcaf77c23abe6c1c2534ec0000029d6966d80002b56fd579df00000260047600ee9147b800000001d0b00001298015c010ca9c000018c031c637c000000308957c00e2011bd984459000000238792),[])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g14ok : ∀ e ∈ g14, valid e = true := checked g14
abbrev g15 : List CensusEntry := [(2363912,[((4,0x11000010001000000000,0x1b6c00000189dee9b09a1a9c0001b68c00000309b231020807889370000023e719820e4b4e3000021c712bf012ad800197b4d8b000000018c38000377e3000006a600008a69b000000391c0000c0f60034bddfb62b6c007b4f36fda),[]),((4,0x11100011001010000100,0x2007ebc0031263f000000b50fd9b2d8e070003835e98864ce0000ad600304144c000000ac037c028c0080df5780001df3c000002d61fe4600100b4062bc017831800017b00178019800b801cc0027c00c980118001bdeeaff5),[94944949949994994944949]),((4,0x11010010101001000010,0xc73ec006123fdb95b00009d5fd9a21b60660e6f6eb36db00001598fee80e3b00003580ef230000e83d1f1c30000000007c30001f00741f9800001b323f8000009b57236f000000007a7800289c001580080203300000012c018800107f1bc000000b5be0c8c0000c47de2),[]),((4,0x11110011101011000110,0x372f72998000000083016e380005c00adfdf00000336018c071de0003048be039597d8f72d80007c93ed060067403c00000ceb7bd64c05298007f76000038a77c8db6c004d75e00000bb789186d99b6152f91c0000a6af1a),[18188181888888818188181]),((4,0x11001010011000100001,0x21a9ac00006f809a380020883800005b0090580000d12121600000000fe014ebb000036db6c70b9f19869ab1bf00003a763000000736600013c030373b00157dce51b6c005c1f77d4db005d9fbee91bc031817ec1a26c60000000022c027f4e2e000000a45c0017894e0000088e0004441930000009b73146608bb3055),[73733733777777733733737,18188188118181188188181,92922922992229922922929]),((4,0x11101011011010100101,0x9406c0007697c3d0db618c019b3fcd316000ff44e1b00000000b2846cc000000a81cc4b80000006302781abc0046032e000005ce0075801463460018763f7996c0268fb00029b06000002f3f80c001f01ccd3e96b3e3800000008d80403c0038c04ee002af8000c9d0ec000002c8e000001d80000),[14144144144144144144141]),((4,0x11011010111001100011,0x52c037e7e7b8000000897961f0000000553fe34e00000005b00c660fa69800000001588a4f000000160db6431b68e609349af602986d4571c8000010543e24000ea3db0470baad9160000000006e00299688c38000000032470007cd7fe4c000000106e239178000000005067a27109619f16e75),[75755755577777555755757]),((4,0x11111011111011100111,0x61b01125d6846ca36e3c000ff85b0e8a0c4673aeb8d3cc0b97b0001b4ec3d445c006b47000004c008a3b4e000000b12b0d800000096012f300038f000602f600002b98018c033804f019e00394c0002301a758e00002a6fa1f9),[37377377773337777377373])]),(2134536,[((4,0x11000010001000000000,0xc0c1b21800001f8f3283fc8002b11f0002cdbf7ed16600a2180058b0030048600000a7bc000ae07c6006398005dc01ae30003be00db2081630004ca5e00000318f4d2188e4000d097db6360747b8007441c6cab8029fc006f805cf0003e60013dfc0000ee00d9c00db000004f43f05),[38388833333333333888383,35355533335353333555353]),((4,0x11100011001010000100,0x1c1b01eb0cf7fd4c0591f0008b1f60104716f80000060d18d3000000076019f80193000d800e0e000a180e63fc0000001bc7b299a9a806645de857c4436002975a52acc00d6029586bc000003ebb000022af000010ad0030000003671edc00000019b80006e02b0bc95d8f5),[94944499949994999444949,74744477744744777444747]),((4,0x11010010101001000010,0x25f022427000000000ac01ff001270012c00ec04b009331a244e7ea50d800c45f00003f81c1e6000086d9d71ec000763fce48003055e00025833bf2cd0b5399000001dd2f3480f3f40000491f646c0988d98af06),[18188811818181811888181,79799977979997977999797]),((4,0x11110011101011000110,0x45061c1f242be33680ad6a95c0000043cf121234330000017700c029ddb80000005238cf0000001c0455c6e00000ef820d80000065d7c00016ee001a7002d700073006c00769f80006af0f9950c3730e8e0000007ebc56e801cc7d30000064de8526d80008d2f96604318bd82),[14144411444144411444141]),((4,0x11001010011000100001,0x4d8398737a4908c000068d7926033cf6d5b001d0f3211960d9647e6a539871b606233feda313580020c0149d8002d804dc244be00000002658018f801518008c033b98000d3b618000012bbfb1),[17177717111111171777171]),((4,0x11101011011010100101,0x21b0007503af2c0000000bc01e9300005600febf5e0000014301530160000f475a2afb80606000b600a9ba930000000e01c70057011e0e0001430eb2fdb601923dafa31540f0022b780005d1a3230078e2fb00000c61fec9e017600bb5ebc00000133311f800000077a3e70a30000000039e00c36265f1e00017270000047a9f55),[73733373737773737333737,91911191911911919111919,73733373733333737333737]),((4,0x11011010111001100011,0x6c30004dc0061300146005f80258036c003a2efd860094ee777b6d99b0fec16f6d9b30003c5f00001137dbb5e7ad8000253007a7001dc373dc0000002ec00c5580000000b605b8560980000003d94600007b8001ee7bc000000b375f800000),[]),((4,0x11111011111011100111,0x280184b20000d62bfb030570600331f4000009337da4655cf0000013c001d7180000255a60000816d90c00000016d8600000fd98000418000677000003f99ab0000001d6002135c83002762dd67e883f904048fc952e8a9f577000036b0b000013c044698c000023c004f780000670019238000730058c01ac02ac2e6d80010a99fe9),[35355535553335553555353])]),(2396680,[((4,0x11000010001000000000,0xc603dc007d600079d70000130100f825b6c000000002ab0001e58003addb598000000c61d9600000106aaa64df000000155fe29f36503720a2eaac0001595bb99339f4c000033ca8f25908cda00003097b236db000011f3fdaf78011b002b01e7c00f8c0106f60000584c0002ec02fde0013c03980048c000),[91911119991119991111919]),((4,0x11100011001010000100,0x3f803cc98000134ae48bb800000000087e600002bdb0003fe56f000002858002a512ecf80000000041498000020a700003526fb4070001093cf19b2767a89ad11e41faf5666606c000000007b06c00007ac0019eb800012db2b8000005a1bf06ac0000000030e53fe00000028183c00000bc0642eb000026d8009aa75e0d9e03b98000262d1980000007f7d6c00001fce000800c006c000121b7a29),[16166661161116116666161,95955559959595995555959]),((4,0x11010010101001000010,0x13d06c13cb07980000baf47200c54276000be3cafcd8251e9a08f8000000001da12dab0000000d6e60005043937e9e000000000f55b80007f0216006af0001a18006013c600000600672e6d8804bdc00001cb8000e037c01edcd00b00000002fc0021439417000000000ec071806c38004b00236008de8780203e4482cf10bd6712),[17177771717171717777171]),((4,0x11110011101011000110,0x26c0001ebaf836c02a4dcc000099e74469b000066d600000224f510e266e3800c2dbca0557e030600160106dc000000082eab8000010da20c193ede72833820168d800000813e4a40030d8bc000044e6100a),[18188881881818818888181]),((4,0x11001010011000100001,0x300c91dc00000013c08d8019b0000b180007600424650004f1ab34f328ba2851300000000381800409974deb80000000015805f80470155800b1380001c001a72c00000000a43f000132cd2ee00000006db0100f1800020170000000a2bc1483600000959e4abaf30000518e000a70049600353ca70000008c0b00002f66000bce0011b6ca56193e000045abc845),[72722222777777722222727,14144444114441144444141]),((4,0x11101011011010100101,0x638024e9473000000027e6bec0000001b8012e007f00e3600080fd600000dafe230000006d2ff7d64b7316d5be3fb00002a5e7e2b03c97e000c301980336f60110e4874005d5b8001568558f3413c00919a9960000007ad8005b800380726003d60094c003838000),[17177777177777177777171]),((4,0x11011010111001100011,0x119d8000d46007180bb804aa26000009427f800000658006e000dfec424c00000001980570179c0045b700035a28527800000010c8970000065395c0000101618000227405d6000000023806701c761800034c04b029cd98000086017d092a1c469bce75ac00000003b02693756000000000d38038e00760c001ece000ec033806180161f8000d80349fbc0000030bf05),[38388888833333888888383,13133333311311333333131]),((4,0x11111011111011100111,0xc1fc9f7cc000000010603f6000b8005c00108f8000047e19bdbf800000000074621cac00000000b0d8000ef800c70100f0003d802652380000f0e0051c0210fc78000018358002fef0005f801b283600002d22cfa2b87e45f300279d5b2700018943000041600ae02d8004c00d60126db800005800c0000df009b03a15661e879),[37377777773337777777373])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g15ok : ∀ e ∈ g15, valid e = true := checked g15
abbrev g16 : List CensusEntry := [(2097224,[((4,0x11000010001000000000,0x6b3980009d9c5e000000cc00a5244e0000005c8657c00000052a180001d8092d6131c00000003700f4700070ec0006e01616daf6047ce007c3c000549e0004f0a6b6a1800000000c6065805b7c0004a0242bb30000c6fc000004439026ca002d871800040872328600106eb800002177fa605ebbd802),[13311111113331111111331]),((4,0x11100011001010000100,0x68180034e4f91036e7f0068bd70000062bcec8a4bc000044f3600000aac5dd80000000d800cc0247800a6c600033e001fc00093800744cd5800000606000dc006c60e4b5b044590d823d795a8c98000000000dc0116600193005811e00002308fb7000000393e000db0134dfc000425ff09),[12211111121112111111221]),((4,0x11010010101001000010,0x1fac0041180028f6aac77c0000000004678000b9a60000926001b600440bc7f52d8d514e6d91b00241d7be0c30736623e4e43f418aaf280027623d924db0275a9fc00001c577eb4f3370000005957c2),[16611111616661611111661]),((4,0x11110011101011000110,0x4006a4f8000013fbf9300050d58000020df1536d8000a92c00001657f86100d062e743439b4c00007128e6000007054c00020c02ec02be006c50e00001fa6000da000000eeb3e95b6c000c917e00000051cf811800198efb2),[79977777997979977777997]),((4,0x11001010011000100001,0xc180003804717b76d6000000004fec0002a43193c000000042fe000df013600be1c000000887d0b680f328fa71362914b5002485643931c8ef000a3691f9a19ffb601ada43c000013865cc0e6fdb045f497800003b0e36),[15511115115551151111551]),((4,0x11101011011010100101,0xbb6d80000043000e4eb0000d1407552c0000000016c003d1f92c000000b83c0003cac00082b64732780000000037c05380c252d3f00000003f5d0047e6bd82898073c013c0998006c02a66700001403fa30000003180c05e9f60000061de432c3e4c0002b80aa8c0009260028600d46005de0095f60004b008678003ac0047000ce0002c15b0000012a3000b1805700),[74477774744744747777447,38833338388888383333883]),((4,0x11011010111001100011,0x4054cd1b950cc0b35f300000ed3f655ac6c000032d80069c0176ce97ae000000018fc003ef000bbc004f0163a4267ac000000001cc0020006bbfec8a818125af4b081446d9267e00007780005233b1e0000004f6007f804ee0050c00c7898f8000000ac0698025e6c9ce000000040ab2f6004bc2fc00000491f35),[71177771177777117777117,13311113313131331111331]),((4,0x11111011111011100111,0x4c0388f00013c04f00558019ae003de013b8021180069cc000eb8000e00c4c003ed5d8000073e0040bc10f0000b3fd0b6d157f1dde61201d18d3b460cdb6d80a29a55e61eb01314c000cb7a192),[15511115555155551111551])]),(2359368,[((4,0x11000010001000000000,0x73004b01ac1800028927e65b6ddb095cc8689a8c00658095ef80007f00ec04f000f6000818034cf00035c1c000056002bf0006d8607b21ab0000c9b2e76a962f9800000700c560039e0028780036f0fc1c0000006c03c37b6d89),[12211121111111112111221,92299929999299992999229,14411141114441114111441]),((4,0x11100011001010000100,0xdb0001f47db03620ce3a3f620de6d08046216fe000029c9fc4db60162287b5679b22d8005e7c00008c79bc241802b20353f744004b1ec0262ba637dca5cdf98001a3ff9a),[]),((4,0x11010010101001000010,0x1b4be00006600a7b115800000378cd4b838000000015a826000023c0023a4d5b80000000670003009b6000059b79acc08c4b600c1e8f800f7fa354db00001533d1608861f0019cd343c515801a60033806b60025770000289e1ac0000000b8016dc0006700180014ce6c7b9),[18811181811111818111881,71177717171117171777117]),((4,0x11110011101011000110,0x1196adec008a49c29f36400012c9f6cab80c5432f8000000bc047600ac980034bc7000011b001e4ac1e0000006b960000d600ac6bbc0000052a8c0002b8088c00441a83180000004b001e00842764ca7000000000406e00036c80056fbfb0db2e5e009360003c000fe0005f800d30008e006d9730000088c6000086160b797a19),[14411141441114414111441,74477747447474474777447]),((4,0x11001010011000100001,0x4d800035b69ec2300032af6ccdb0b8ca3c002ba368f9076b39b00ad2a63000001613d1ecebb000c70062bb80002c2917800001173000c30d80003380197c000a448935c00000006db6d0dbfc00110c0044da07e5e6000000000d4896c00000c15ccc00000c68e29e0000002053000038c002162947bf000000000c21ec00007bc024de1b800001d66000),[15511155111511155111551]),((4,0x11101011011010100101,0x9805bea5e600000030e498000024e004f019380098000002cdbe15961baf00000064f0012e006ad8001801871ecca1544cc0000002066c000005a980006e154d80000043e30003768600013540c0000e7e001ac8780001abffee61d5e00000e00fd801aa7732adc000000001f30010aac000589f800045809bc00ef2600023de3c580000005fae00b010e87c1),[19911199191119199111991,18811188181818188111881,14411144144144144111441,76677766766666766777667]),((4,0x11011010111001100011,0x1408e882e00003c89ce9313740001d21ee130488f2000150cbfe26d093020c00030e30000028f6433330d236930de90c8281f535e001df8600002a48d864d0000034ef766701faf2182),[]),((4,0x11111011111011100111,0x338fe986000000150c0016134f8000004937e0000cd8023982bcdf5600000494ea08648b7c000069803b0095e00107001ec027b003dd80019803476000b780038002b8001ab60001927bb002c7fc87a0b57d8009e594fc498000035df350d9a),[15511155555555555111551])]),(2129992,[((4,0x11000010001000000000,0x8ae00052d218b4e00000000538028cad8600000037b6d02ab800000000b47001930016a1c64f800000001001627319ee55004445e000001e379a480144f39800000342fb5ef81139f000000006e180024e0042dc00131d300009604688da3c000000016b8000b51780001b64099073b17abf88826002c09483c00000007136000014c00278083a180004180ae02447dc000021b84b800001fdbc3600000186c00016db700000041ff35),[71177177777777777177117,13311311111311111311331,78877877778887777877887]),((4,0x11100011001010000100,0x601665c0004be00478004c004d78003170035718570000001436c20014d510c00001393c2563918f727000000000358086780022dc7370000000638006db16000033ea7c00001166e00005d80271c0030601baef00000fe3b000028c036d800970073380073b1be00000c11f2eb00000006ad80008c0000221f5565004cc3b0a7c8c8524780025e27da2),[73377377737373777377337,12211211122222111211221]),((4,0x11010010101001000010,0x1bc800d98c30000da73a0a1b00001b6979a5060001716f21c0002a9c7bf6281b07b5e67e431262643100fd9e54ec700007a7742fc00000001bf11e00002f445e00000153e0003ed800db8c2706000000038ac338000001eeb5580000026b5af69c00000007ebaf4c0000025b8007600),[]),((4,0x11110011101011000110,0x264324da6c79902785fb70a873158132bb008382746d50b16e00001388f22e0c0000000018e03ae81e000015d65e700000067ac460000073c02e30000c00e360065802470002e5f0000170060c0018355380000028c01f30000c028e0043f5c8233b1b90e459),[32233233223332233233223]),((4,0x11001010011000100001,0x30bcfd000021060000079fea9800cb3e0000b2ce9496c00957e0000cbc001cd1800016e00c583c00007f01ee029c0447002c3ef3000000d8a821e00010e23c000000cebe66d5f98012aae68ad48b7a5b000000005960003ec0af9300000001ee00239800257003ed0560000088e002fbc000),[]),((4,0x11101011011010100101,0x3605a6c7315830be8dd250b000030056330000cad8000bc00e0e0006d956bcbcb8cd7000005a9321948273000063804f00041fe000038c02f1800df0016600112f000096db8815cc2bbc8423021b9be000055f7daa),[74477474744744747477447]),((4,0x11011010111001100011,0xd6e86000011706830000007ec031f007f01b469110b00000000061013de7bf360b6c0267486e885295bec00000064a810f00000001108a6f5600000002d8166b8002781737e0001460182eb999e000000006da2c67f000919bc8b3600038c1c00000a5bfd2),[]),((4,0x11111011111011100111,0x1d8036dc0004f0025e1d6000008c6000765a7c0000033c013c00c1b6d89a2f731584187db6287300059bb00000806c00042c010f5d80000e7800c0bc09ec1a967d55800c41e00002057b2601a00f8000038efb2),[73377373337373337377337,17711717777777771711771])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g16ok : ∀ e ∈ g16, valid e = true := checked g16
abbrev g17 : List CensusEntry := [(2392136,[((4,0x11000010001000000000,0x266e00009d1092f00000002aca2c00002f31df0000069e976300000025804614ddbbe8c56d8bc989e0000469d0f4430602caa8300002aa079149b61031630001a5f76093602767800162bc00002a57d14bb600094c00e798003eee91fc0000001528c00024da8c000011aaae300000020d8016c8e0000a0dc032ae00012b5e000002d1dff5),[94499449999999994499449,91199119991119991199119]),((4,0x11100011001010000100,0x30db72996b7428649b600224b80001ffba107fec0685b068d70022077458b6000000000b6c01e32600038c03c46000b78066729800002814660000056600132e0008d802780e7802b816f0012694cbac00000001983800204e0002e005ecf20001f06f61),[34433443343334334433443]),((4,0x11010010101001000010,0x26000ea30fd894188bd0e4dd0d0cb260000e8c015f00df01c6036a9c0af0000000049da3008a05980000e6bf52cd8511558001a04600000216c8b360b28be0014dca7e96059d9e0000008f0002bf963c0000000a49d2660000003d9c000c2c0006c0140c0069c00),[79977997979797979977997]),((4,0x11110011101011000110,0x136000208e52fa220fe4363ac66c40d834db00229c458000005be7f26c0a2aa4e8749b6c2dea2e6a294ec018d1d0c0000cd1ffa641b80032178cc000000bc63b0000075c003e001b0016980021c369e0000004f00a35e0000a2f906db1),[17711771771117717711771]),((4,0x11001010011000100001,0x4c106ddcc0000000cfbfa402ad7c03255257de227c17735180000000069801e78003b6abf59bc0000000037c00c27000021b400f08fb800010c4ba0a41b983f9b6fbf6b18358cf1d801d0af893fc9b62f9cf800143f9b36),[]),((4,0x11101011011010100101,0x545c39600000073cbe0000eff1800022acfb00000266031996000092c6e8821b00213700002e002e70003cfae925cc0000000006700307c000c0b000205fe004c7c00766bfbfeab6c000ff21ff6361d325e00055dcaaf9b28c0223801fc0670161b40ecc000000010e0036c008b4f00002d38e0000003daf65),[74477444747774744477447,92299222922922922299229,19911999199999199911991]),((4,0x11011010111001100011,0x13030000ce01e58418000017787800003b0071806b580030a27e003ae6c00000defbccb60291fb0001ac6e864b6000635e00001447e2a76001d80eabb2b000000d602781695e6000035fb800063c009600ed2e600000f6001660027c2688b600000000f98029fc00138c000),[14411444414441444411441]),((4,0x11111011111011100111,0x8123b9000000253ef236d8000002a93f1640c67eae0035c3cc0000001bd7fe10d834277e30000011c0210f80006b60070f180001dcd7bf800000017802c0f030000001f87600001c2d2d3d80007ecfd00a0e00c0660005dd30002ddb800075c00170128f1f000006d90b167a21),[15511555551115555511551,10011000001010000011001])]),(2101320,[((4,0x11000010001000000000,0x1f300188600357ac0006a4380009606159643645c980063e60001abb8b11af00000000048a18000060f18000058b800356c0004600003300bf8a1e1e9def0000000095c005603f600f862b30000007f804f60097a8c000171b700000f8019c032600db01fafc000abda19931c00130300006e006a3002b81263000c6046ff7122c00000000),[14414111111411111141441,91191999991919999919119,13313111113331111131331]),((4,0x11100011001010000100,0x8db0024d5f0000008b7f830d0569e0000e8bdb320711d7e000112c7e98f2d700028416f041abc00052370001cd52528f30000000006353b626000000028c00a380146bc00005c007b003c0180000d800a21380000d34e40dfb4600003a3ffa),[]),((4,0x11010010101001000010,0xb78015807687d04960000000022300188c006e85cc00000f4300055600047004780df0064003000006ddf0001f5fec3600000006c004ecc000213ca000000007ebf4db30146ef2600016f8ee652b803564fe08e00000000d7b000cbc011d9e00029a266a6600000000b2e1d3e00000035f9d7800001a6039e31f2cc00000000c7eb15c5c0000000010e7a002fad95bfbc5),[91191999199999199919119]),((4,0x11110011101011000110,0x186d308b6f6d82234aec00022243390cc61b01b052ad11743719dc004169746088600cf3d8000070cfba4870376eb5b8536c069e531c0000022ed01436c0002d8bfda),[]),((4,0x11001010011000100001,0x31a33090006bda600013919cc046c002908acf44278e4000103ed6788d6ae84058a2b9c000007acd2160a2c00005b002c67000130c002f6006d40ad10bc000191e805b6c000007ebfe9b6db2),[10010110111011101101001]),((4,0x11101011011010100101,0x20c0760c003180b38034e0013c0001e0d800007291b272600000000ae033c028c4780000adffb0002d02b51ef55cce00128f098000026601a6008c0eeef8e000000000c0c00ae0115c001be01ee00aa99410020c01e459ac0193002ae56f800000534e000124ec6000003ad1c6ce00000002bc002d80227598000105802fb9c0000d3dcc011f653a7ab98a24f703726db0099dec75f56),[94494994949494949949449,72272772722722727727227,92292992922222929929229]),((4,0x11011010111001100011,0x1b6c0013803000003aafc10c857ec4166c1aaf0b780000543000770028c01f916000026c00027977db11c18ad24ba8631026787000f5279b936f00f812f366),[]),((4,0x11111011111011100111,0x646ee9f80000000deffd42a3c000000001c60090fb00001fb6f0c0000024eb00058d800fe02d660c07000000000f17c0000260116600106006e009700a44ba75860000000051e007ac01b00595e0001002d800000248ffaff004c053dc000560105800f6015c049c9e65d6000000004b036c0000389f7e5998016c08d807c154d96ac000000000098015c78f78c0000000fd801ff000),[37737337773737773373773,94494994444944449949449])]),(2363464,[((4,0x11000010001000000000,0x36c000b5ec0000306f2100032268680600a9780032d6a1600000030729800002d64c0004f01a4e000930c0007f011600c6007c01c3300038e004ee60004b002b00a4e001582c0001efc37000000470180001bf0008665038000000026001d744ec000000aacf80000),[]),((4,0x11100011001010000100,0x11b2dde6f081e2c2057e001d72e64edebdbf9b0000000005ec017d5600006e0044fa0001e01e0000099bf22a1b00000572fc086c00000428f361643bbe00000075c0049800687c000733a5800002868d0d5c00000001430051f800670002ec0001fde03b9e0146238cbfe1),[34434343343334334343443,13313131133133113131331]),((4,0x11010010101001000010,0x10d800056157de11b6000000947f369b000d70eafe82006e039929dc0011dcc0000316f4c0000053d380000960070030000d860018418000c2fc000c34fb00465d00059a987ff550026617800022ef747c3d0c0000badf82),[94494949499499494949449]),((4,0x11110011101011000110,0x1892868001051ec4db0213e4c0003b0860000009c7c6ccf1cd85a6c953000001517b09a9a86c18c17300004fae9492d9845e000000021b800055801d9e0013c058641800001b803982e80f600000000eb7001bf001049132b00000000605762d1b14db62b6d800021dafb2),[17717171771717717171771]),((4,0x11001010011000100001,0xac038ce00095f95c00000f670005b00a54c00000b00062f70000da2f33800000159800c32c001f3b0006b56fe000000ab8026a60016f004ac01160383c0003c0064006680403ec500065ecedeea7400ea1979006d81e07dc567d2),[]),((4,0x11101011011010100101,0x534ad3206c0000000009ef0006300bf0018f8009ec01c5c00cf806120b0035dd1b729ab80020c05701c260016c01e634002bdb7de1d30106010be00051801d6ec000106f538000001b8033809606d80058783800003c66bd94e60190e42f8000000c375d8000001f18001d6300007c00d2d0e000016c026957c00001058018212f64f0e7b7dfb35),[71171711717771711717117,74474744747474744747447,34434344344344344343443,18818188188888188181881]),((4,0x11011010111001100011,0x9b0000a1727f8c83a1b0000213efd536c000cb5cde250012ea58000124b6054f922bb00000005c02530b580000073c01d180216013c08d8045205c000011c0138c0036d8eca230c00000e8b3026a6d9ac0a38300089fed022),[97797977799799777979779]),((4,0x11111011111011100111,0x13c00131d223000000004c06db002b81778033309bd6ae00000000068c66000020c016b8000700b70050db600000419cfe2a07001c65917f000000071809e06252c00013c069bb000318067c0060460e80000402c7b16e866d0c700026345ee36d800003ae1f0bac30c03000000067c01eb0041600eb3000c8883cc00000007003fc004b80039c001b6bdd6f800aaad79039),[18818188881118888181881,17717177777177777171771,91191911111111111919119])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g17ok : ∀ e ∈ g17, valid e = true := checked g17
abbrev g18 : List CensusEntry := [(2134088,[((4,0x11000010001000000000,0x6d8e725216701b0000b84c0000155fe6cd8657ad9c200001908a8f25836c000fc05df34128ea0c0001ae1f92db60100314dec88024bfdfda983f6b001c09a22),[]),((4,0x11100011001010000100,0x2203e1e5c0000002b3f828c79803aebedaa1b804d937f0000001e002b00c606f80140c0002b2f5213c001b6e378000000d62e1a60000000350f81a600000003ede97ec600000000efc0081801541a766e00000001a6005600237003f815c0ee27f00001bb70e140c00000000f3600437e000e7660001606000bfcb07000000c94c0c000006d868f0fe000062fa305),[38838833383338333883883,16616611166166111661661]),((4,0x11010010101001000010,0x4c0394b0003a6e43848dd261b600161d577a309898018ae8000004230f3642e7506dca126aedc005491800003f5a822c7c01962a54c000000df01c650ef600000000600d600),[]),((4,0x11110011101011000110,0x15f80003804b46d6000000bdf0003f1311d6f800000001fd5911cf0000000002b001ee00d5b0002836010afe00005897eca1ce7fc00000619800475f5278000000e1af80002380c60030b800005300190ee0001736f918000000ce01b02800600046ec000016b73ad6bc00069e70e00000155f380000bc052a9608c000000385dc00020483c84c009d9d88398365ad800104600176c002e7800bbee0007b807f00c20f73000008b87b9),[18818811881118811881881,95595599559595599559559,75575577555755577557557,74474477444444477447447]),((4,0x11001010011000100001,0xdbf0001526001fc0f0e0044a214b00000015070000a2c0030c3e00012c03d1c001bc0034fe9800000e0d90c343001688464322abc00e9b0c00011380167d1800008eef80000715d9c00000037000af0058b8000700475ec000395036fc00000019c028e005e0058e0019f007b8025c03f805f801b2378d700000281f55),[73373373777777737337337,13313313113131131331331]),((4,0x11101011011010100101,0x7803fc03aaee00009700e5ac000302a47e0000228ffd9b3628e8b39dfdda49e0008618000d300a86c0004bc8adc0000012c0ae5c6f0000007ef800066010d78000a0c000cf67dfc31ed8001cd8e97000000152360000a570018d715800003e9f8c00004bb38000163e00033804260036a00002480a7b9),[18818818181118181881881,34434434343434343443443]),((4,0x11011010111001100011,0x12e001d802704e000127b800361e000ce00ac0215dc00020780030000717c0000b2b84b051bfb007414a78f92db000182d907e2df01fc07d1b0001738035f6074e000000040600dab000fdc008f013c0d4c00c4aea47f00000000158024e001701d0360988ac000f14ec19),[14414414411111441441441,12212212212221221221221]),((4,0x11111011111011100111,0x39804580df00f95f80002057330d80000000c57a4333e000000001b000350f6000069b76f06a361644f23000015f6f9cac033533055b03575e00000009d800c30002bf000172e7000033c5f0000065b69c00002e4fccc000004c81c00022c077827bffc0000000103007b8024b0001b0008580031d8dd80001281bf05),[38838838883338883883883,95595595555555559559559])]),(2396232,[((4,0x11000010001000000000,0xc4360734a0afa49804c71f6cd5aa34c1c00000001c05d03c00037c0416007210298f86000352a79a2b602313bc0001a3fe00000116ff4601df3d800001f7be28e6004d6000067e0000a5800bc008fad9b0000001e8b0005bc01434088b3cf00000a379e9),[35535553333333335553553,72272227772727772227227]),((4,0x11100011001010000100,0x30800267bec5e81a02a141f000022d3954d661c00001264f00001ff0013783c00004a970003d0c0051c03ccdf15c00000036d80063912c00000168fe57dce66000008e8807000000bbde700001ad8029341ce000001fc03a4e533278000000002e00d800006d81e7a3c0003c95f2301517ec0005b2c0000461f018007dd6000589732),[13313331131313113331331,78878887788788778887887]),((4,0x11010010101001000010,0x3edd22f6000000021601e3380028f000e18003fe006da803d94f47292e4cc18f1372cdd0c374f366afe17346b03a4002e6f32086c000149ff60e637e000795db80000bfcb7000014138001b4b800103c00980120a7c000001c47fa5),[79979997977777979997997,16616661616661616661661]),((4,0x11110011101011000110,0xa4be00018c300034e017c199a9bc00000000170013170000ce37fe000002d9240160000000ec3ec070000000d800d10f6654fc69b000000125700031808e00a3e0005bab0000c0578fd80000006d75c0003fa0430000034ffc0001b6800464818000063779164827657800009ec90f223021f5c0008f9c8cc0220dfec00000336bee5030194c06f00002d7f6c22),[32232223222322232223223,14414441444444414441441]),((4,0x11001010011000100001,0x1a98006917ec000002a3209800000d2e00488227000001da2600014e00236d8000002fdf6e903ec86d110030001735c000160c000cbbdafdc00000000acc00281c007f0e57800000fe01c57d4c0000026b0018f67000003c00e000012c01b6db44d818775800069a70a),[]),((4,0x11101011011010100101,0x921e9bcc00000002e01cdf0004d6ccd9b700000000023ce538000001c6032c0507002580d6008c8e00000742ee6b3000000000140054df80023d5cf0d8105ce6c1b43c005c27800028f80031f003576000f370003818041bcc8f4f800e3019f152b498000000018dbe5e000000c9c0004c002e01503881046000000001c8ab0000406196720dd1),[31131111313331311113113,13313333131313133331331]),((4,0x11011010111001100011,0x1b60007c3e00003c27c0a40e940022531800007daef500238fed16208602e97056868678df77ae000000001cc2e00023c029bf2c3800000089c018936ab000000a6ee0004d6001b012abc0001a45e0000017a5e0906c0b1437a5a),[]),((4,0x11111011111011100111,0x2c5f00012300a70137803b3780008bb8002580778003d0b8c78000000036b80000c73c00006dcb8000005d8000d941800037c0158022c012e00131c0013c03bc0066b60002c58012c099a9f00000b60050db635633e28ec26d842e1bf0000122f32),[])]),(2097736,[((4,0x11000010001000000000,0x5cd800d313170000017dfc0008f01f84efe5c000000062c00d8172553000492c722b600100ef00000e963e4f410bb8008a12d6fb35b01ac01270018600173800098b300002b58000f802bd8007e8c0000f00bf0040017d9760d9580f8000def000c700f82b6e000000ce01530029919b800026599a821),[15551111111111111115551,74447777777477777774447,72227777772227777772227]),((4,0x11100011001010000100,0x28bbb00000ffb60005f80527001945fb00000258028c029c065e008c261fc0000004c2cd8c0000000701caf81700c94e40bc4958e0b80000001e005e3798be00000006458001a9800b60438dbe50c00000002ddc300004b9a0180000007004005cfe00d998358000000d43c142a3e0000566001cf1971eb00000000536b0000d70055c6000378036c10a5a0000034f7b9560aa2cf800005cce000000455f2a020ff7bdb2),[78887777787878777778887,38883333388388333338883,12221111122222111112221]),((4,0x11010010101001000010,0xe7801ec02d63700001cc01fa600053de4f878000000004c07f01ac035e00960360f142b506c9a786257d5e0000000019c04f038c035b001460198d807bf0000000086b0c0001cdf8002be003898006a5c28e0000005703109fc12f0000000029ec0021de0005c60037c00206c1c8f006bceb3c0ae07c600706380000ee0050b80019f00186643f7f000000001bc00),[75557777577577577775557,97779999797779799997779]),((4,0x11110011101011000110,0x1c5bc00062fa1600000afc016d57363578000000002622c80b0f00000000077e006701217800233300023802b00db100b8c430001945ee223300faa36d038000000079c00a3006d38a7b3000000014fb49be0000001be01fc011fe430031eab00002d92e7550db00005dfdf2397dd00023c3c0000deae86877c00636d889470000000032f00335ec0003ca71ddc00000036d3bc00001e7c005558006a115f00000080be39b9800000000),[75557777555755577775557,13331111333333311113331]),((4,0x11001010011000100001,0x1b197187b9d86b3e018e58000821800002d9d41d6af0004e04c000060c005c045f001807f00000130028f003dc01dad800097c009b010487c0000f80e234700c0aac0000a68c0000180183003faf800147800ae06f3766ec0000002ee0113187000004460048a18000aac01309cf00000c602fbef8e600000002000893db75),[75557775777777757775557,13331113113131131113331]),((4,0x11101011011010100101,0x283001f77c00163e42f751b0004460e0000027d7e936d800b0cfec0db60007ddc000062be087f7cc000106357a85e97401d32037ed93602b078024e0d1e82836c44c455c802),[]),((4,0x11011010111001100011,0x3f8020f00136306000037a1e0001d13958000006e01a980134580003600326431e060d91d00037c1dc000007ddfcd82eaa3d53600000000106c002bc019f003df901d600000002d8088ab000026def8000010f8fb0c0000000e013ef980ae4d1b00000bffcc8236d9113ef1b9c2),[]),((4,0x11111011111011100111,0x58c0037d580019602b30079315c000037300439d8000e301b0e002b177b278000000058049ac860002bba79286db7ab61c006ba0c000066013cc00592288278000000003c0189f483180000001808419b9800000000e71be000008db60d9b67f13e679000000087a79b403a5600b1ba00002049af92),[95559995559595559995559])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g18ok : ∀ e ∈ g18, valid e = true := checked g18
abbrev g19 : List CensusEntry := [(2359880,[((4,0x11000010001000000000,0x169f300018c7800005d77c101416fd800029b9dfd994c9c00027abd7d80000002b015c0286f9c000014a30001980630182fd6800009bccff56136790c00d40ac5fdd0def8002b7f700000216f24db0026f70000851a2001b08c1d800a55721b2),[94449949994949994994449]),((4,0x11100011001010000100,0x7b805b02f2c007675b800000b6006878007f00ab80079322b80000012c06c6b9ec570c07af9147730058c003e008e00d5b0004f011800477f000030874323cf0000f3ac0000b06002b8382db000000039f260000fc28760000008380025800b95fc00002ab0064c01ff104ab78000000009dc5f3b4e000000001b60801f58000293f00000103fc4d5e559cc0000001ec5c26000000266001839800011c02a0e0003c380001ddb7000002525c00021984e9eb000000000),[97779979979797997997779,14441141144144114114441,31113313311111331331113]),((4,0x11010010101001000010,0x54af300023ed9f8a0fe87001504660cd67c03181b6c004998004cc009868d201f441100dddb300002a16c3246c320c6c5e000bc080ba099bd0601c490f80000166762),[]),((4,0x11110011101011000110,0x1be02cd800e38013c0028c000bf00067e31fc00000020c0315bfe0038fe000049d3eca67690f0fb8000000000e0a792578000000011ec009e01d801e08c0001ddce00023e69e4c0000004de002003c2f800003107e19c1205ce4000000a2be136d8000001b41ecc338e012f7000021fa8fe0c0400007d47a2),[34443343444344434334443,74447747444444474774447]),((4,0x11001010011000100001,0x1488600013c94e00000938011d009d2c000000096075c02fc01a7c5bb370000000031f007173d9f5800000004d87a1ae4000008e2ff2db00015317d94043d3c0047dc5ec52380db21f0d80000001bc03e4a2d8600000016ae0014fc005a1d800070eb0001be03f069800015f002b806700d301bacc000cfd300001dd80021dac378000001b898001c70024a4b600000606002860344e7000208ff3a5),[79997799777777799779997,37773377337773377337773]),((4,0x11101011011010100101,0xdb6c00004c1bfe10d97e26d80048d15a2a5be32d4c0000000d6039e004dcd80000e601fcf000cb008e016a3e0c000005703f80058c001d7bf71df0000000056762e000001684c00010c6fbf000000c6069f001ee00f9b7c0000f7802200301b0000005a5f9345c9ec00003d6001d3f6000044ec0003e01ee00560067c00026002e0c000),[97779977979797977997779]),((4,0x11011010111001100011,0x598001dc00cdbee000032c033ac0017b00280f60000bc03030000002a3001bd90b80000185ba86000003491d8000141c0028c00cac0022e000dc02c1b6db128db6002b3983be460252d600010e343420faeb8a60000000006e0090ac000258058149e00000a8e004f034c0232123d47000000000),[12221122212121222112221]),((4,0x11111011111011100111,0x1a02f4fc00cccd000005ff3d56db668a0db00d4a56453d4c36ce84448b9a3a53504be5d2b0bca7b3520df0003bdae8081c029f06ef0000000aac00058c000566000b7005b000a385800000),[])]),(2130504,[((4,0x11000010001000000000,0x23605f43f00012377218db60000f996000002463d911b6c593f71da768c32fa0d9267018dc46d4c00000007d36bc0cc00000001e58001c000c00e19800027cc00037d60017e03b9293fe000000082cf0000bb80117a1800006e05f3e39f001afa809),[12221211111111111212221]),((4,0x11100011001010000100,0x6ca0c000547f1e8b687b1258f0000006e0fd26db0035718c0000129b98c692cd180028e983f3646d80000a75f922b77bb06eac918000584b0000b6013a6644e300000000163e0005e0097001dd1580000de6002a37c0000),[]),((4,0x11010010101001000010,0xdb604753d5da6c03c899000002f425f89b6c000011ebd136db14b5ba208ecdb7464242ce6dd26b0133003fb0010bc001cd0b38000003a233c00001fc07c8fb8000061b80039b8007580314f98000bf65ff9),[37773733733333733737773]),((4,0x11110011101011000110,0x630136c0000003b568e0000009e58670000005b60040663e000007de9c00011718000398007225b8000013c046c00db60181b5f44116c01ae030000d01efe0000035ac000b1ccd800000616c0007cc0049fb800025c39d580000009a440c0000039bfc0000401b17b001ade8fb46c166af80012afd8374bce0169fc08c000000684370000036b8001be0034c0047003838000),[19991911999999911919991]),((4,0x11001010011000100001,0x19093ff3000d97c000033cd1aad80224f600016e8ff52b3190d800005a01e62360cc227e00001c09a2b30db33780002c0f800000ed6fc44001137c0000049afe92320098128600002010c805811dfd1aa),[]),((4,0x11101011011010100101,0xbb8071803eb5f5c0000008370004af0008770009604830006d61f72837400695fdb34d516b6c0001e564fc1a7f800088e2465e000000000cd8018c066a580005fe4e00000ba70001ed780037c0327001b043c5bc00001847c2907c969800000096b1bc000000e24e000035e70007f54aac0000031dc00014e58000024780034da1),[15551515151115151515551,76667676767676767676667,18881818188888181818881]),((4,0x11011010111001100011,0x200861780001871e06d67f4bf9ba2204dd79a7000002f8970a326d11b0604e429640324ceaef00006c5e000001dcdf4506abbd1800001543fab8c03166000c4c12ef7f8000000003b886e6000000d30078af599cf0000000006b0080027ddfb95),[78887878877777887878887]),((4,0x11111011111011100111,0x80f71e6ccc320067c07800021c7645a15803f70003e00f1a9ff2b000000007496930000007660001e00ccf8000707000151ec000918008b30002a37051aec000000002111d80000403abf80266497312d89c57cf6000004d3fdc21a2),[12221212221212221212221])]),(2392648,[((4,0x11000010001000000000,0x483005bafb00000054cf95b6000f09897cd201913e0017d1ea025000b1b90d9229058980000060d8ac00001df00149800d0f00099e0020c00d80052affec531fd82478e3081e2),[]),((4,0x11100011001010000100,0x8d9018df2f533e14c0c3464334a00092d580000bcf61f1e4047da344b73c000f6ff26000002f60050c3c0001c12c000afc009a4ef0c0000002b004f1800b7e0048c00e8be4fcb000000004180553001be0336001738000),[]),((4,0x11010010101001000010,0x12ddf005fbb4608028fbf000002477ba6d8002aef00000427ec6d819c5f3cbf663b452e9800000063038c03fc0083005560073e0019df2bcc0000002b800a1eb4fb000000009604d9800d722d800036696e8f546cd67a3600008bd800000edb2044a047b3d298000011d3e46),[94449449499499494494449]),((4,0x11110011101011000110,0x21e00029653c00000143e003b7b83800001ee0236006c6c000b604dc0b000006f254310180000000077ffe000071b0003c6460000277001062117800000064852fbdc000000002edf7800000648a8988e00000000087e0037c0750113d4600000000a3460007db000d5b000224b807fec000d073052db0000a187b02868d0538e8e6a94133607c00000001ec011c02d800c6dca87f000000000f1eb80000),[16661661666166616616661]),((4,0x11001010011000100001,0xdf0030b00088c00cfaf00012c0360a17300001a5016f2086c04007ab9075300a7a3c00009c3a846002f2c97f089e4f9e51c000000004f026f0053807ef98000295c0006060d84c9f123a01),[10001000111111100010001]),((4,0x11101011011010100101,0x3a3ae70000002ec00d98e000073b8e000001c160005380b6c01ae600104bb80000c0758980025acc00000f930801a8d8004bf47f06181df014f224c7e29230003785e06000000066017c9800027801e2130000f70115c00a024a66b00001a45f2905960005c6002f000e70006aff8000288c00013005b032c049b4b4c000001ed9e000075c00c11678000028682c2fe2e00002b84f61),[34443444343334344434443,16661666161616166616661,95559555955555955595559]),((4,0x11011010111001100011,0x1a96fcbbce00000000082c01abc005b8041800700db6d8ff18c6b840e6c60074ac00081ce8555e0000000015e00a701a4033000009b216000031eeb78c00000017b5800169c0059293ac3000000008c008244f00000477fff39ef80027814780157001febef3c0000001290115c00000063025802843a1770000000048105c612dab2255e338600000cfe00103801b0380029fc0033c01fbfb426000000029eb29f80000000),[78887888877877888878887,37773777737373777737773,18881888818881888818881]),((4,0x11111011111011100111,0x3dc15f80000085ad800018f801aac007b806f8050bb01208106f0000005a3ff50186000644af00000470017bc600000f41c00000af5800037c04e1f30000201ec1b0000f29cd09de003818000cb7c0001ac04f600e8c0103f300004f30c00006ab980000cdabc00007f6002830611e1253f36c580df0151c00ec26e00000b600cf5c0001b00b6036d80000a42efc5),[91119111119991111191119,98889888889898888898889,15551555555155555515551,94449444444444444494449])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g19ok : ∀ e ∈ g19, valid e = true := checked g19
abbrev g20 : List CensusEntry := [(2101832,[((4,0x11000010001000000000,0x130635e4e00005a87082cc0cf3d89f973d387ddbc32c0006045800067015c099802d804b7800416007958001436d891b608591f606f3cf321ba6c004e8b7903a),[]),((4,0x11100011001010000100,0x5f800c8ae1c600000001d70014618000ad600258120c01bef8009f2fc57e151000004143da08c019d66f0000084abd9b3720238b0c0009f0600000b0de211b00f02c8e46ab16005dc00d58006b606000028e0068b000464207000000a8c002002cab0001426469),[35555333353335333355553,76666777766666777766667]),((4,0x11010010101001000010,0x2c13c013d3d0000052d6fd03aad86dd273b810a67c00000000144300007014e0067003f580050c002d7a3e000001877f652f002e0397bb0000561f30000177800260343c00648578e0000001907800024f3d94671c00048560005b8048c00d08ec5800000008e0031f00240971700000036de00193c0051590db65),[74444777477777477744447,74444777477477477744447,74444777474747477744447]),((4,0x11110011101011000110,0x1e57d3b5b000000005f80b62fc00009e03060145b682d700000000070189e618000026aa980000742c0006db600034addde45972e5cc00092a1f808d83e267ccc1b2bf570000616000862c00068b345751600000000092b000a8c0025800b8066fb6000011e2ec80225cb43000004c9f52f07e0008ae0025c005b00613003efcf66000000c210bdb0006792bdf45),[72222777227772277722227,79999777997979977799997,13333111333333311133331]),((4,0x11001010011000100001,0x7d30004798000bc06f8047019300bb801eb8002b160001580fe018b80355801e7c00f98c1f80000057003b00338031f4b149600000000cfe0016c00f416a9d0c00000000145c00630038c0001adce5d800000001a606780000002b00774cb00000967600010016600000b8c3e7600000016c01efd7a43c00000001f7b800029c7300000b600fe1800046010b3c002a9afd1),[31111331333333313311113]),((4,0x11101011011010100101,0xf717718b00000000a70100f0009603a960005000006f978f35c60257800ae0380e0003d32685800000003c006e0046cd80003de00683043d60000000266003400050baf15b600c690cd3575c025d300058c02edc002380522364ff800000001d809ec003838000),[71111771711111717711117]),((4,0x11011010111001100011,0x7a9f000004f000c7c006e70031819300ae008002084c0000351e818320795983b49800d122f64935b013ae4304d81a8ccb46640ecfe60075595a1a),[]),((4,0x11111011111011100111,0xa6e598000000b16001bc00582bc00006f8017016c04df00025c020a260000e1a18000265800eb00a083800019600e3d800556c0037c03210b254d98001a435fd0a46484ce0000002b60f000033c024600f55ae660000001430005098000267d157dc68b000006b600be70000e02460113fb60000171bec000007f0026c09b26001214c00003d3f79),[37777337773337773377773,73333773337373337733337,76666776666766667766667])]),(2363976,[((4,0x11000010001000000000,0x19ac00147009e0076007e9800613ab000028f001f80f00000de017456000275c8c2e0000001ca6000c1c0562e4b000019d46c2964e0015805570001760023c019eb80013ac00322c002478012dc0099ac00141c00aff8000206c1ad9ae6ac00192b981b706b7ddc00020ffa356),[95555959999599995955559,16666161116661116166661]),((4,0x11100011001010000100,0x46c00015138f12c1b6daadce006a62991180000000e78002c60005b008f9c78000038c052e1300001887c230000007a780022d8d184a2c0002536d3b0a360051804c17e000001f000a93600001e0177802580db0660cb50825e011c6000e2bf000022e00073c0005b003f808e63990d99),[14444141141114114144441,19999191191919119199991,34444343344344334344443]),((4,0x11010010101001000010,0x6c0629fec00002bc77c110cf0b5de000218fe50426c3b81c0000c7ef6a218ef1f9c000245321b22e670001a878000011b23ed6c434e0720080bbf800007b00b9972b000000166002e070000d2207000000cde001beab80000),[]),((4,0x11110011101011000110,0x120c0000ccd23d0db049e04de764836000c8cdf13d806639380000266f9b36d3aaa9c70000033ae4014c3200095df000020dd1ab3654221e80001d2dcff136008da4700000f4ce103a),[]),((4,0x11001010011000100001,0x601e2f7000004dd17e490000d307c94d824a43800344b7228c3233c00793fd03b5aab76cb3600000000203006300b30037e1e30000001e01e6c005760063e008cf69ca6000000010d30dae15700010a9b7e85146c000001b02f3481767b000eb1a2a),[31111311333133311311113]),((4,0x11101011011010100101,0x3051800033001ffdbc000000e02c601fce83086000000004e17c00004580d9c017e0108286cce60000361650393000251c862400d9b60002195a6a1fdf3c000012ad2c000031fe0005b01f7a46ff3c000000002c63d8000056463432e000000004b03e8c00240b90c01e4529c00000317e35a1b6c0003d8d6000000d69e66c098be37800000acf7da),[71111711717171711711117,18888188188888188188881]),((4,0x11011010111001100011,0x228048f17c0005197a42c8000aed1fd93611c44f8000181e80db6c030d1e03ec91a600b1c7100230000000008e0063af00000169fec000002ecc894700000001c66000a3f0010bf8001360000121de466d8000c9cbea2003c2b6c0a),[13333133311311333133331]),((4,0x11111011111011100111,0x38067dac3e00000074f800558b000113f1bb360000000017007a860000bd2c0c00000049c002b0070c0066db3f836cc746e4329bc0142e0016f00df013c0adb47800003680ebc0dd00be4c0038c048c031800eb5e0000204e0009e015180093800e2d61800002e8a4b00000312960001b1c93000009e06bec002fc01c37700002b81ee031c073b0004b7878000018c0306c0000309799),[14444144441114444144441,10000100000100000100001,74444744444444444744447])]),(2134600,[((4,0x11000010001000000000,0x264d1fe0000008f002e7360000216f75d5dc000000005b00c7801558012d260001265c885df0000000006f78005aee0001b0dc0e4368208c000ea0c00001f6f8adb600789692df800000008fcbd9c0000018c06b4ddf000001018028b18000ab980025580148360003fbe856c000000172cf25800000080b000102c5328c000000016c05eba060000033e0031255cc00000134c2f8000015f003d70000300756004db16e7eeaeed5),[92222299999999999222229]),((4,0x11100011001010000100,0x72e002fbc0016f00a1a11c0000095e00046c017ec15f0000001a180004142f8000007f00cf00a57000486c00007000ff30000a4ec000e5fd8000013fe0221e4000002d53c93600019923f1881357af2aa466000008f5640a1727800e71e0000a51fa2),[]),((4,0x11010010101001000010,0x182acfc01386a5781c785c39c7225986668c800007b5c3e8db629381d008240c9afe0568da0014a978000071fa12e898007b8087e001d80cd7000970083008d8bb800001b621a79c001a346c39),[18888811811111811888881]),((4,0x11110011101011000110,0x6dc1d873241e436c038bc36be936c0142feda9b60001c4f8000003637fa30c00006d1fc59b0004ef6b0000008ffcd39a27dd6000784e501136da2),[]),((4,0x11001010011000100001,0x40d8700000b700a878004b019c0210a5ffb26b98a4f002329ce0000123935d80000036de001b6fb89d800000028f003f80a7004bce00022e0218c0000005700604d4e80000b39d5f6a6db0800d178000070273a63b1f80006980a0300123c0047e4618000006300e1e0011973000086780028344d8c14d17455),[73333373777777737333337,17777717117771171777771]),((4,0x11101011011010100101,0x31d8e0000c97fbc00000154e0003bdc002e3000c70001c0278015805ce000be10f96000000059ba6000012e01a7a68380000008ae26f00000073b6c0001be007ddf00001c1c000400463ed91078047b000bc06884fe00000d75c0012c01b1a07cbe001409bf7f2918019e96df9a),[13333313133133131333331]),((4,0x11011010111001100011,0xc9f000f70092f4e67c00000002b9c001c6023a26f000001d8001804760058f80015e6c00e6f3068a4cd8001e8530000417804fb380000000010c380001fb0033818000370077f300019602b81c574700000a25b0000d80b704274f3508e5b4230000000049ec0002e1df80000265ab000005c00baa64abe00000000b1806ce009601da6beee00000000da3c0304640002c7a9fd957dec00002cffa2),[71111171171717117111117,72222272272227227222227]),((4,0x11111011111011100111,0x6797400096b47be43b0f606f62980001fa360d1d91e0007d91300000089fed9293f00c89cc9683047c3e0011718f6d520069ee00042ed41ea46c0000230be4edb0193ca980000362f62),[])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g20ok : ∀ e ∈ g20, valid e = true := checked g20
abbrev g21 : List CensusEntry := [(2396744,[((4,0x11000010001000000000,0x2c3c0046fc0007f801eb6001ba70006f1f2b60000008301562700005ab969c000000104045b42cc0000114fc8b2605c831ce93825f29c0002cb73ac3cee00cb8981ea9b04b55dc446d9a),[]),((4,0x11100011001010000100,0x8415cc116dd08a0037774bff75f0c007fcc0014b6003e3003e130000d10d7800000560279cec000067b93000002438000dee00060815ed80e0f4fb0000027668a4cfbea91a3c291b736816c299d2b60001dcf9a),[]),((4,0x11010010101001000010,0x3b001d802a8c482ac00000001660013012dc002cbc000fa08c00004f009b0008fe8f6e8a6c00003d81faa887e1b6f00011e664523fe003330024d2a7ade0000000115a458000003da600000125f3800000083c00494ffbefc00000000f600058fd00010b3f3f82830783d18a),[31111113131113131111113]),((4,0x11110011101011000110,0x380fe036338000fb2d6000017e00fd63c0000297e0000cd800260335c000f4b000356b8001427e0003de1c00018c09e038d5800034ce00063805afc6fd7000000002e038da980000c706b006c6b000076de8534001c91c0008dba229800051fec0000021c7d2233665330000000074c9cac00000041c01d36001934ec00002ac980001a2c0002b007587600007fb575a4600000000400bf33db35),[71111117117771171111117,76666667666766676666667]),((4,0x11001010011000100001,0x9a1c0477d00000017f5f06c0d9faf00007356f34a059bbc8708800b800b11800023e7123ed3e000025c00cb003c4e8eb00000026d8b5afde600000544bd4a0237cf6dbadb0ec10b80008dadc822),[16666666111611166666661]),((4,0x11101011011010100101,0x4d81589f2fee042e5ca000b4617daa6cb5a6f000299e432db05cb470000abb8911b6d560e803bbf44bc000000cab4966f807de39c000008cd7000058c034e01c602dd6c00023800d8046c00),[]),((4,0x11011010111001100011,0x1a180246007ec0014be3bc000000cfe458000029c04e3a766000000cd801a5300038c076ae00010c01bace4c13e60834187178ab00005b31e4661c0ba565a000001751fa9b4000084f7e887ebec00abb778000001027e118631f87b000048ba1a),[]),((4,0x11111011111011100111,0x3ce00088b9c000005ec00ecac0000530003ea2338000001b00ddaba8375b9c000e021f8018c0293579b0000000703b00005b800cc032c040600d2e002380df01fc7b0000e9b0008db471e1d734056cff6808f7419c24c00027afbd5a00015f3c0000098fe8622703001cdab000009a4e36),[38888888888388888888883,75555555555555555555557])])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g21ok : ∀ e ∈ g21, valid e = true := checked g21

set_option maxRecDepth 50000 in
def rows : List CensusEntry := ((((g0 ++ g1) ++ (g2 ++ (g3 ++ g4))) ++ ((g5 ++ (g6 ++ g7)) ++ (g8 ++ (g9 ++ g10)))) ++ (((g11 ++ g12) ++ (g13 ++ (g14 ++ g15))) ++ ((g16 ++ (g17 ++ g18)) ++ (g19 ++ (g20 ++ g21)))))
def values : List ℕ := [11111111111111111111111,11111111161616111111111,33333333113131133333333,33333333444444433333333,11111116166166161111111,77777778877877887777777,11111118818181881111111,11111119991119991111111,77777775555755557777777,11111113333333331111111,11111161116161116111111,77777747774447774777777,77777757757575775777777,11111171177777117111111,11111191919191919111111,33333323222322232333333,77777722777277722777777,11111155115151155111111,77777766776667766777777,11111177717771777111111,11111411111411111411111,99999799997979999799999,33333833338883333833333,11111311133333111311111,33333733773737733733333,33333434333333343433333,11111414111411141411111,77777878778787787877777,77777171711111717177777,99999595599599559599999,99999595555555559599999,77777667767776776677777,11111331311311313311111,77777227272727272277777,77777887878887878877777,33333113113331131133333,33333553555355535533333,77777888777777788877777,11111777177777177711111,11111666666166666611111,77776777677777677767777,33337333733733733373333,77773777373337377737777,77771777117771177717777,77778778778787787787777,99998998988988989989999,11113113313331331131111,99998998889998889989999,33332332222222223323333,99991919999199991919999,77779797797979779797777,11113131313331313131111,33331313113331131313333,77776766777677766767777,77772722772227722727777,33331311313331311313333,77776766766766766767777,99995955559995555959999,99995955559595555959999,11116166666166666161111,11113133333333333131111,77776677667676677667777,11114414114441141441111,77774474747774747447777,11114414141414141441111,99995595599999559559999,99992292292929229229999,77775575575557557557777,99992292229292229229999,11118818888188881881111,11117771117171117771111,33338883388388338883333,77778887887878878887777,77775557555755575557777,33335553555555535553333,77774444774447744447777,33334444343334344443333,77776666766766766667777,11113333311111333331111,77779999979797999997777,99994444494449444449999,77778888888788888887777,33323333333333333332333,11161111611111611116111,33373333777377733337333,99959995995559959995999,77737773737373737773777,77717771177777117771777,77747774474447447774777,77787778887778887778777,77727727777277772772777,11141141114141114114111,77787787787778778778777,33313313313131331331333,11141141444444414114111,11161166111611166116111,33313311311111311331333,77737733333733333773777,33313133133133133131333,77747477447774477474777,77717177111711177171777,11151515151515151515111,11101010100100101010111,11171717177777171717111,77717171177777117171777,11121212211211221212111,99919191191919119191999,11151515555155551515111,11101001111111110010111,77717117771117771171777,11141441411111414414111,33373773773737737737333,11101001000100010010111,77757555777577755575777,77727222727272722272777,33383888833833888838333,77737333337773333373777,33353555553535555535333,11141444444144444414111,99988999999899999988999,11133111113131111133111,77799777779997777799777,99922999929292999922999,99922999229992299922999,77744777447474477744777,33355335333533353355333,77755775757775757755777,77766776767676767766777,77788778877877887788777,77744774474447447744777,77788778887878887788777,33322332222222223322333,33322323332323332322333,77744747774447774744777,33311313311311331311333,33322323322222332322333,33311313133333131311333,11100101010101010100111,99944949449994494944999,11133133133133133133111,33344344433333444344333,77755755577577555755777,11144144414141444144111,77744744444444444744777,77766677777777777666777,11144411111411111444111,77744477447774477444777,11133311333133311333111,77766676777677767666777,11199919119191191999111,99988898998889989888999,11155515151515151555111,99955595955555959555999,11166616616661661666111,11199991199199119999111,99977779799999797777999,33344443433433434444333,99922229292229292222999,77722227222722272222777,11122221222222212222111,11199999119991199999111,11155555551115555555111,11144444441414444444111,11411111111411111111411,11511111115551111111511,99799999797779799999799,77177777117771177777177,77377773773737737777377,77277772277777227777277,77377773377377337777377,77177717171117171777177,11911191991919919111911,11211122111111122111211,11611166161616166111611,11911199199199199111911,99499944494449444999499,33533355553535555333533,77477744444444444777477,11311311113131111311311,77877877877777877877877,11511511515151511511511,11311311333133311311311,11911919111911191911911,11811818118881181811811,77277272727772727277277,77877878787878787877877,77677676677677667677677,33133131131313113133133,77177171117771117177177,77377373333733337377377,77577557757575775577577,11211221122222112211211,11411441411411414411411,11711771717171717711711,11511551515551515511511,99499449449994494499499,77277227227272272277277,11311331333333313311311,33133111333333311133133,33833888383338388833833,33533555353535355533533,11511555515151555511511,11611666661116666611611,77177111111711111177177,11515111115151111151511,77676777767676777767677,33434333344344333343433,11919111911111911191911,33434333433433433343433,11919111919991911191911,33232332322322323323233,33838338833333883383833,99595995559995559959599,33434343333433334343433,11717171117771117171711,33232323322322332323233,11919191911911919191911,77979797979797979797977,11414141414441414141411,11414141441114414141411,99797979779797797979799,11515155511511555151511,99191911119191111919199,33434344444344444343433,11919199999999999191911,11616611111611111661611,11919911119991111991911,11313311131313111331311,33838833838883833883833,77474477444744477447477,33232232233233223223233,11919919999999991991911,77676667766666776667677,11919991911111919991911,77676666776767766667677,33535555335553355553533,11717777171717177771711,11818888188188188881811,33535555535353555553533,11717777717771777771711,33232222223332222223233,11313333333133333331311,11414444444444444441411,77447777747774777774477,33443333344344333334433,77117777177177177771177,33113333131313133331133,11221112111111121112211,11551115151515151115511,11001110100100101110011,99559995955555959995599,99449994494449449994499,99559995559995559995599,77117771111711117771177,11661161111611116116611,11001101110001110110011,99889989988888998998899,99119919199999191991199,11441141441114414114411,99779979779797797997799,77997797999799979779977,11991199111911199119911,11221122121212122112211,11221122122122122112211,33113311311111311331133,33223322233333222332233,77117711177177111771177,11221122212121222112211,77667766676667666776677,11331133331313333113311,77667766666666666776677,11771711117771111717711,11441411141414111414411,77447477474447477474477,77667677666766677676677,77447474777777747474477,99779797979997979797799,11661616166166161616611,77447474477477447474477,77997979997779997979977,77557557777577775575577,11771771117171117717711,33113113313131331131133,11881881188188118818811,99119119911111991191199,77447447477777474474477,11441441441114414414411,33223223223232232232233,99779777999799977797799,11661666116661166616611,11881888811111888818811,77667666676667666676677,99119111119991111191199,77666777777777777766677,99111999919991999911199,77444777744744777744477,99888999899999899988899,99777999779797799977799,11000110111011101100011,11333113133333131133311,33888338838883883388833,11555151111511115155511,11333131133333113133311,99777979799999797977799,77666767676767676766677,11333131313331313133311,99444944994449944944499,77111711717771711711177,33222322323232322322233,11222122122222122122211,11777177711711777177711,11222122221112222122211,99888988888888888988899,11666611161116111666611,11999911199199111999911,33444433344444333444433,33888833838883833888833,77555577557775577555577,77666677667676677666677,77222277222222277222277,77111171777777717111177,11999919191919191999911,11999919911911991999911,11999919991919991999911,33111131111111113111133,77111117777177771111177,77999997779797779999977,33777773733733737777733,77888887878887878888877,11555555111111155555511,77444444777477744444477,77555555775757755555577,77111111771117711111177,99222222292929222222299,11777777717771777777711,99222222229292222222299,34333333333333333333343,76777777766766777777767,76777777676667677777767,92999999229292299999929,78777777888788877777787,71777771777177717777717,19111119191119191111191,14111114144444141111141,92999992292929229999929,71777771111111117777717,37333373333333337333373,32333323332223332333323,38333383388388338333383,14111141414441414111141,74777747444444474777747,97999977997979977999979,71777711117771111777717,19111199999999999111191,17111711111711111711171,74777477774447777477747,12111211122222111211121,95999599595959599599959,15111511515551511511151,72777277227272277277727,15111515115151151511151,71777171171717117177717,35333535535553553533353,31333131113131113133313,79777997777977779977797,98999889998989998899989,75777557775557775577757,74777447447774474477747,74777444777777744477747,94999444994949944499949,34333444343334344433343,75777555755755755577757,14111444414141444411141,79777999997979999977797,12111222222222222211121,16116111161116111161161,71771777177777177717717,76776777667676677767767,14114114111411141141141,32332332332323323323323,72772772772227727727727,74774774747774747747747,79779779799799797797797,37337337377777373373373,38338338833333883383383,13113113313131331131131,31331331113331113313313,17117171111111117171171,95995959995959995959959,74774747747474774747747,78778787788888778787787,15115151511511515151151,98998989898989898989989,75775757555755575757757,14114144111111144141141,18118188111811188181181,38338388338383388383383,71771711771117711717717,94994944949994944949949,10110100100100100101101,16116166166666166161161,71771711171717111717717,95995955555955555959959,78778877777777777887787,18118811118881111881181,76776677766766777667767,18118811188888111881181,73773377373737377337737,95995599595559599559959,38338833883838833883383,14114411444144411441141,73773373733733737337737,31331131133333113113313,16116616616161661661161,14114414414441441441141,13113313333333331331131,12112221111111112221121,10110001100100110001101,34334443344444334443343,74774447477777474447747,19119991919991919991191,14114441441114414441141,31331111333133311113313,72772222722722722227727,19119999919991999991191,95959999999599999995959,71717777717771777771717,10101111000100011110101,72727772777777727772727,71717771711111717771717,75757775577577557775757,98989998898889889998989,37373337773737773337373,13131113333333331113131,31313313311111331331313,78787787877877878778787,32323323232323232332323,13131133111311133113131,34343344334343344334343,74747744747474744774747,72727722722722722772727,75757755575757555775757,32323322222322222332323,14141411111111111414141,92929299999299999292929,76767677677677677676767,74747474777777747474747,15151515111511151515151,38383838338383383838383,14141414144144141414141,78787878878787887878787,10101010001110001010101,76767676667676667676767,16161616666666661616161,78787887777777778878787,98989889989898998898989,78787887788788778878787,73737337733333773373737,14141441444444414414141,37373777333733377737373,16161666116661166616161,98989888989898988898989,35353555355355355535353,72727222722222722272727,97979777779997777797979,15151555555555555515151,37377333337373333377373,95955999959995999955959,98988999898889899988989,94944999449994499944949,75755775777577757755757,18188118181818181188181,94944949949994994944949,18188181888888818188181,73733733777777733733737,18188188118181188188181,92922922992229922922929,14144144144144144144141,75755755577777555755757,37377377773337777377373,38388833333333333888383,35355533335353333555353,94944499949994999444949,74744477744744777444747,18188811818181811888181,79799977979997977999797,14144411444144411444141,17177717111111171777171,73733373737773737333737,91911191911911919111919,73733373733333737333737,35355535553335553555353,91911119991119991111919,16166661161116116666161,95955559959595995555959,17177771717171717777171,18188881881818818888181,72722222777777722222727,14144444114441144444141,17177777177777177777171,38388888833333888888383,13133333311311333333131,37377777773337777777373,13311111113331111111331,12211111121112111111221,16611111616661611111661,79977777997979977777997,15511115115551151111551,74477774744744747777447,38833338388888383333883,71177771177777117777117,13311113313131331111331,15511115555155551111551,12211121111111112111221,92299929999299992999229,14411141114441114111441,18811181811111818111881,71177717171117171777117,14411141441114414111441,74477747447474474777447,15511155111511155111551,19911199191119199111991,18811188181818188111881,14411144144144144111441,76677766766666766777667,15511155555555555111551,71177177777777777177117,13311311111311111311331,78877877778887777877887,73377377737373777377337,12211211122222111211221,32233233223332233233223,74477474744744747477447,73377373337373337377337,17711717777777771711771,94499449999999994499449,91199119991119991199119,34433443343334334433443,79977997979797979977997,17711771771117717711771,74477444747774744477447,92299222922922922299229,19911999199999199911991,14411444414441444411441,15511555551115555511551,10011000001010000011001,14414111111411111141441,91191999991919999919119,13313111113331111131331,91191999199999199919119,10010110111011101101001,94494994949494949949449,72272772722722727727227,92292992922222929929229,37737337773737773373773,94494994444944449949449,34434343343334334343443,13313131133133113131331,94494949499499494949449,17717171771717717171771,71171711717771711717117,74474744747474744747447,34434344344344344343443,18818188188888188181881,97797977799799777979779,18818188881118888181881,17717177777177777171771,91191911111111111919119,38838833383338333883883,16616611166166111661661,18818811881118811881881,95595599559595599559559,75575577555755577557557,74474477444444477447447,73373373777777737337337,13313313113131131331331,18818818181118181881881,34434434343434343443443,14414414411111441441441,12212212212221221221221,38838838883338883883883,95595595555555559559559,35535553333333335553553,72272227772727772227227,13313331131313113331331,78878887788788778887887,79979997977777979997997,16616661616661616661661,32232223222322232223223,14414441444444414441441,31131111313331311113113,13313333131313133331331,15551111111111111115551,74447777777477777774447,72227777772227777772227,78887777787878777778887,38883333388388333338883,12221111122222111112221,75557777577577577775557,97779999797779799997779,75557777555755577775557,13331111333333311113331,75557775777777757775557,13331113113131131113331,95559995559595559995559,94449949994949994994449,97779979979797997997779,14441141144144114114441,31113313311111331331113,34443343444344434334443,74447747444444474774447,79997799777777799779997,37773377337773377337773,97779977979797977997779,12221122212121222112221,12221211111111111212221,37773733733333733737773,19991911999999911919991,15551515151115151515551,76667676767676767676667,18881818188888181818881,78887878877777887878887,12221212221212221212221,94449449499499494494449,16661661666166616616661,10001000111111100010001,34443444343334344434443,16661666161616166616661,95559555955555955595559,78887888877877888878887,37773777737373777737773,18881888818881888818881,91119111119991111191119,98889888889898888898889,15551555555155555515551,94449444444444444494449,35555333353335333355553,76666777766666777766667,74444777477777477744447,74444777477477477744447,74444777474747477744447,72222777227772277722227,79999777997979977799997,13333111333333311133331,31111331333333313311113,71111771711111717711117,37777337773337773377773,73333773337373337733337,76666776666766667766667,95555959999599995955559,16666161116661116166661,14444141141114114144441,19999191191919119199991,34444343344344334344443,31111311333133311311113,71111711717171711711117,18888188188888188188881,13333133311311333133331,14444144441114444144441,10000100000100000100001,74444744444444444744447,92222299999999999222229,18888811811111811888881,73333373777777737333337,17777717117771171777771,13333313133133131333331,71111171171717117111117,72222272272227227222227,31111113131113131111113,71111117117771171111117,76666667666766676666667,16666666111611166666661,38888888888388888888883,75555555555555555555557]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem validRows : ∀ e ∈ rows, valid e = true := (goodAppend (goodAppend (goodAppend (goodAppend g0ok g1ok) (goodAppend g2ok (goodAppend g3ok g4ok))) (goodAppend (goodAppend g5ok (goodAppend g6ok g7ok)) (goodAppend g8ok (goodAppend g9ok g10ok)))) (goodAppend (goodAppend (goodAppend g11ok g12ok) (goodAppend g13ok (goodAppend g14ok g15ok))) (goodAppend (goodAppend g16ok (goodAppend g17ok g18ok)) (goodAppend g19ok (goodAppend g20ok g21ok)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem sameValues : rows.flatMap entryHits = values := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem valuesNodup : values.Nodup := nodupIfIncreasing values (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem covers23 (p : ℕ) (ht : IsTerm p) (len : (Nat.digits 10 p).length = 23)
    (hc : (Nat.digits 10 p).toFinset.card ≤ 2) : p ∈ values := by
  rw [← sameValues]
  exact censusUpper (j:=11) (cut:=7) (depth:=5) (by decide) rows (by decide +kernel)
    validRows ht len hc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem count23 : OMA.R_oeis_a376118_R1_H4_R1.H2 := by
  have attr : values.all (fun p => decide ((Nat.digits 10 p).length = 23 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2)) = true := by decide +kernel
  have he : {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧ (Nat.digits 10 p).toFinset.card ≤ 2}
      = (↑values.toFinset : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨ht,hl,hc⟩
      exact covers23 p ht hl hc
    · intro hm
      have member : p ∈ rows.flatMap entryHits := sameValues.symm ▸ hm
      exact ⟨censusLower validRows member,of_decide_eq_true (List.all_eq_true.mp attr p hm)⟩
  change Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2} = 674
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup valuesNodup]
  rfl
end CryptPrime.Census23

theorem OMA.solution : OMA.R_oeis_a376118_R1_H4_R1.H2 := CryptPrime.Census23.count23
