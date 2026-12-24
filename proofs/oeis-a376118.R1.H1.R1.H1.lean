import OMAReductions.R_oeis_a376118_R1_H1_R1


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
def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else Id.run do
      let (v,b) := gamma bits 16 0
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

namespace CryptPrime.Packet
open Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaddbdad4850eaac2ca264bf99ded3e1f07919ac9,[947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049]),(0x34bdb81c9a618e97c634cf3298c92e15d0dbd13cd,[1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163]),(0x11eadbd28c0aa64b30024b6d82889261887b60ee13,[1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283]),(0x4adc9d61b8759cd772d11059cf0d127e2f5bf610cd,[1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423]),(0x135c91b11dad8d198a4459034a89799f3186bfb6709,[1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511]),(0x3d4c5c7929fe1bc74c6b974c4392344a87fb3c33261,[1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619]),(0xb88f53cac99cd9c1b47d6de0ac73cbd74b3638412b1,[1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747]),(0x265d2889c353c2ea867cc34002855d849f568ed9485f,[1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877]),(0x7373a2aebc3d8f8a49459a17b83007350c4df6532dc9,[1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003])]
private theorem eleven : IsTerm 11 := term_of_cert [0,0] [0] [0,2,3,2,5,2,7,2,3] (by decide) (by decide) (by decide) rfl
def yes (x : Nat × Nat) := lowerCheck trial x.1 x.2
theorem L (xs : List (Nat × Nat)) (h : xs.all yes = true) : ∀ x ∈ xs, yes x = true := List.all_eq_true.mp h
def l0 : List (Nat × Nat) := [(11141414111,0x9d6000f7012c029b00070a19),(11999199911,0x8de0004b005e9fc0000b83000df001d803170015e00ae020ff0d1041),(13111311131,0x44506b0000027800b80291),(1110110110111,0x4c07bc01a9d338000001d803914ec00001dba4fe000000a88901)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l0p : ∀ x ∈ l0, yes x = true := L l0 (by decide +kernel)
def l4 : List (Nat × Nat) := [(1141411141411,0x250b8000c5980037e003b803c5300041e780007a4b6c000004d5ba19),(1611116111161,0x16e013c055e0057031f801d7004ca1b0000097002f0022429),(3113113113113,0x980f7008d7000b7e001bc004fc00438f0002951),(3222223222223,0x18c0b8c00d78019c060330002b878000a300a022bb3259)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l4p : ∀ x ∈ l4, yes x = true := L l4 (by decide +kernel)
def l8 : List (Nat × Nat) := [(3533355533353,0x8ae0042c00560155802679600012b7000ae00ee00b537f00000269),(7444477744447,0xd8040f001e755c0000570010c0003c0062e6160000000e02f10e0001772e0000cdc001d69805c8e465),(7767777777677,0x8b0097580001e010b00fdaf00003300e2b8001cc02d8003e8300000460c585),(7887787877887,0xf23700002980b80000ab8031af0007d3800c600b600888273e495)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l8p : ∀ x ∈ l8, yes x = true := L l8 (by decide +kernel)
def l12 : List (Nat × Nat) := [(7999979799997,0x37058000c238000bc05ce005d806300360111a5),(9494994994949,0x3181751b1800000ac06639e00006112c00012e60005c04a6002225bac7f5),(9779999999779,0xb800818002ac0089c01358016e01365e0003e2c1c00006f8600072f18000102fc00023b00124d),(118818181818811,0x582c000a20cde0000000b8003bcd600000eb3c0006780285800e52700002e00cdc001090fd39)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l12p : ∀ x ∈ l12, yes x = true := L l12 (by decide +kernel)
def l16 : List (Nat × Nat) := [(131133131331131,0xf7ce4c0000004c018cc0024b5930000033be0009602cce000dd394b00000083bf460000023600611),(944499494994449,0x200528600000031af0002960011df43000001ad8018660006b8014fc00231800a700d600cbae00013c047523800004de002091da282f5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l16p : ∀ x ∈ l16, yes x = true := L l16 (by decide +kernel)
def lowerRows := ((l0 ++ l4) ++ (l8 ++ (l12 ++ l16)))
theorem lowerGood : ∀ x ∈ lowerRows, yes x = true := (goodAppend (goodAppend l0p l4p) (goodAppend l8p (goodAppend l12p l16p)))
def answers : List Nat := 11 :: lowerRows.map Prod.fst
theorem realTerms : ∀ n ∈ answers, IsTerm n := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | m
  · exact eleven
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact lowerCheck_sound (lowerGood x hx)
def valid (k d : Nat) := goodEntry trial answers k d 8
theorem G (k d : Nat) (xs : List Entry) (h : xs.all (valid k d) = true := by
    simp only [List.all_cons,List.all_nil,valid,goodEntry,checkGroup,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel) : ∀ e ∈ xs, valid k d e = true := List.all_eq_true.mp h
abbrev g1_0 : List Entry := [(1,[0xa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g1_0p : ∀ e ∈ g1_0, valid 0 1 e = true := G 0 1 g1_0
def rows1 := g1_0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover1 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 1) : n ∈ answers :=
  prefixCoverage (j := 0) (cut := 0) (depth := 1) (width := 8) (by decide) rows1 (by decide +kernel) g1_0p hp hl
abbrev g2_0 : List Entry := [(1,[0x408])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g2_0p : ∀ e ∈ g2_0, valid 0 2 e = true := G 0 2 g2_0
def rows2 := g2_0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover2 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 3) : n ∈ answers :=
  prefixCoverage (j := 1) (cut := 0) (depth := 2) (width := 8) (by decide) rows2 (by decide +kernel) g2_0p hp hl
abbrev g3_0 : List Entry := [(8,[0x428448ce8048])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g3_0p : ∀ e ∈ g3_0, valid 1 2 e = true := G 1 2 g3_0
def rows3 := g3_0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover3 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 5) : n ∈ answers :=
  prefixCoverage (j := 2) (cut := 1) (depth := 2) (width := 8) (by decide) rows3 (by decide +kernel) g3_0p hp hl
abbrev g4_0 : List Entry := [(64,[0x180c244d2644016244235be00]),(72,[0x4232912b0a4210a4c0125424503012968206680a80892,0x3c0c9511102])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g4_0p : ∀ e ∈ g4_0, valid 2 2 e = true := G 2 2 g4_0
def rows4 := g4_0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover4 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 7) : n ∈ answers :=
  prefixCoverage (j := 3) (cut := 2) (depth := 2) (width := 8) (by decide) rows4 (by decide +kernel) g4_0p hp hl
abbrev g5_0 : List Entry := [(512,[0x14582280428620521200d0e8]),(640,[0x506250d10c92b0744658400817351934aa514a2030e22082,0x2824122e13a]),(520,[0x1420c89424922860a250d0484411b542490a010a,0x10222a8604462a]),(584,[0x508b04a84ca18fa5024289400607450844028822b4888902,0x28ea7b220132]),(648,[0x2c08b014280842224580115402c5a18a48b88c04991826812,0x5046d263aa401225061261862c00aaa28881601180e2,0x4c303002])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g5_0p : ∀ e ∈ g5_0, valid 3 2 e = true := G 3 2 g5_0
def rows5 := g5_0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover5 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 9) : n ∈ answers :=
  prefixCoverage (j := 4) (cut := 3) (depth := 2) (width := 8) (by decide) rows5 (by decide +kernel) g5_0p hp hl
abbrev g6_0 : List Entry := [(4096,[0x920d6145015204921930245232424329230000]),(5632,[0x55017dd72091d21840ca6822250046124448951910a2120815a80111b09d6000f7012c029b00070a19a1429122,0x2588102308952]),(4224,[0x971d83250acd8441020211284880a46d6261a18415528a9912869542c0c11b24a2a622,0xa016d50a09ca14c6]),(5248,[0x5154489544584612b2248d88de0004b005e9fc0000b83000df001d803170015e00ae020ff0d104162c612a4a493a2850a42,0x830eaa928514193ba22]),(5760,[0xa8828411326836314728a0b08a2aa1517c5500a102180120569899a46c5f20490a,0x2582202754129b9a414312a28a30c17911424494940a687a9e842161892682,0x23088c0a]),(4104,[0x2c8e9c492a30945108d2586a0822ba5c52460a2a228358000013c005c01488c269a,0xc128219089204a4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6_0p : ∀ e ∈ g6_0, valid 4 2 e = true := G 4 2 g6_0
abbrev g6_6 : List Entry := [(4616,[0x68794f46258684a283aa2a08e520a102049a4aca216442481424a8892,0xc22304cb27e082]),(5640,[0x4446d50624896512c0aa16062b5d11e4d024817262242245822,0xae251230c92488c14a22752292ac4428a54554c01452,0x88926]),(4168,[0x618b014618e20c304214450a232521204b89066b8240b7ba74618e079205c3fc29054a412a96a,0x243d40409922526]),(4680,[0x2312642bc240c91941a50284453c323328305301511280d4fc8a5a912612,0x272254a808102]),(5704,[0x240608680ba42235422244a048b246282446d1914143a2cc282ca,0x2908c945064088930532456ba0222444e11562028698a098a1a,0xc02a1a]),(4232,[0xc0542514c14c0180895010210109449002f558207089224731411422,0x220108128060326424ea477e448549342162a4a522183e88b12a8460802,0x28502c832])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6_6p : ∀ e ∈ g6_6, valid 4 2 e = true := G 4 2 g6_6
abbrev g6_12 : List Entry := [(4744,[0x1408ebdfa9858220498422642218452d51d18d4c112d328581401443291110a,0xa198548a5081223138f1806d0849044a808b52122f89988408205016,0x11b41243a]),(5256,[0x11263286eae444488958118cc40552512e92a5149ac828a0e2230202802,0x160ca024ca2485550960d0c2d8b02046c176453ffa92409a2d10a52105088d2,0x256a44a]),(5768,[0x8c0921118aa48919b550524119014328348914114311c1d43aa2e42142a,0x954e41035285521a0c91f35aa44d025345ad61b204a2243a1c4f80c113a,0x20858a110a002112aba0494d1889862828088103215648d262112,0x8804a5221712462])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6_12p : ∀ e ∈ g6_12, valid 4 2 e = true := G 4 2 g6_12
def rows6 := (g6_0 ++ (g6_6 ++ g6_12))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover6 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 11) : n ∈ answers :=
  prefixCoverage (j := 5) (cut := 4) (depth := 2) (width := 8) (by decide) rows6 (by decide +kernel) (goodAppend g6_0p (goodAppend g6_6p g6_12p)) hp hl
abbrev g7_0 : List Entry := [(32768,[0x3145132048c44149d20482e8a59024203056c9c427d4e8e8]),(49152,[0x1200eb9a8d04131211a90acc95902284c8c6900c95c855058029c05831980000b1960002780078017801701a1800183154c75fb00cde980001866580000960045a3d91a,0xa630942627b9ad1290e]),(34304,[0x550063d610448e0911234500b20900c8442116b11454462862500a68352d320c248242603de00d4e99c000000ec01c8a7600000edd27f000000544480a26ad84106fed402,0xdced8e20b28bd08919ecc5866]),(46592,[0x2a076192c461143864394c7d0950125524a3a13c7a67509c2920a1d8fd7a29c1fafd496c1c320b061a,0x90231b4c2544462602a8a4a]),(50688,[0x2128c10819340c56c9063290488a12b441cb7c802a9cd82d0b4768c824a0d910d67a1154447adfa2086832,0x42114022a2ecd52548861c010aae6a15273f21a1025014b8a14021084600fe9d63aa3c629d08aa02a540891c22,0x5528a738a7081a]),(32896,[0x1080298f4223437a6a804c54911de4786822184411446a0926fe79108d11a5051966c000046580007602770058c008b0097580001e010b00fdaf00003300e2b8001cc02d8003e8300000460c585,0x258a932042c44b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_0p : ∀ e ∈ g7_0, valid 5 2 e = true := G 5 2 g7_0
abbrev g7_6 : List Entry := [(41088,[0x842a20251f90ac208b9c2c90b3b798c52454dfd00448d610bc00019f00570003bc00036c2b0000171f80002e63ae00000090124ba128a910072379120a50b8000c5980037e003b803c5300041e780007a4b6c000004d5ba19,0xc100236ec252598c209e1e84c2]),(49280,[0x1428485002b07866cea10c713b39a08143e315a630995512408607a9ee895c9543f3362a902,0x62a43ca442552914108d046184913b7be0928301246e9fa8a942943fbec8f6bb1dc8aa,0x28e6c7c44aa]),(33920,[0x4489414c10a0441367b80405a50850f222129288948430a209112c25642204d5b90a39f35048c2115558af9a,0x8accf4a691a5452d2]),(42112,[0x8430fb3514ac8a14c2650b185276306041626c3a8848c688504954c04045654111044d5bea5882,0x28a488618a4e50ca122]),(50304,[0x86386ea0820885460514020d260944a1512821853121ab2fa1114481787587901172f6882301404447d281d3df580810a,0x3a7584746854109d425c69e504428373f1c308c51ddcfc9525d541600ac1f68ceba434188a,0x2488804a5f26]),(34432,[0x904c4a2ac92833910104faa498a9418d9e48029e9c122818926122498407d73502c9104d5bd21848a14a,0xffbcc4f2211ef299090d5d083d80e280a61cd1290a14611222224934580883b0cc31093a6534914308085a,0x8101b736a94a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_6p : ∀ e ∈ g7_6, valid 5 2 e = true := G 5 2 g7_6
abbrev g7_12 : List Entry := [(42624,[0x97483013406081f773089897115594410c37020b08a032a28a54e64c340368f34569356cc0a,0x114744b0754a184912e894049869443688cd7584c6ce44445cd50418137cec552c04dab9a82,0x4a85a8e92]),(46720,[0x4450d32d0c28287b16c1711535ffa1929229ba18e789209044c7e63321284835a6921ca02867da421c6b95a,0xd02834309d0821824ae845eea9182c90822079c7d48e8d9a88821e6382c24a08921c74243993a147c14f8a,0x160a1941146]),(50816,[0x1057366004ca8c1abb44752b4ac4fb250520895463d5081920256741a0e2185c43064e03b2,0x6f17f4a1a64f5ec20395ff5484543058a1221468a29142a160c5d1393df482308908a54861a,0x2a90500f8b23188c124c72ecb26828a41a5ba167142ed0c3448284520e2c764292c2a,0x828f7d54c6d93292]),(32776,[0x241420a0a2430c93323444da2b8010b0015805560099e580004adc002b803b802d4dfc000009a52104f1356ec22445294aa5b804f01578015c0c7e0075c013286c000025c00bc00890a4901eb392,0xa08c14720cdaf3088a]),(36872,[0x1851564046dd21e842305222908628432d44e21144484a6e80a2142210c5295149109484964f480962,0x10a5d41e2f580230fa6a348c86]),(49160,[0x2536ada30050a06c0fa6a62becf88bfb98054308a2882344634c2224c0545f4680ec3e4a17734baa0834b5d622020aa,0x11135053250c52fb5684ae98c21a0750469882ba512400861c7b3918d9a6521b93b4acb8d9842307285a,0x117152])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_12p : ∀ e ∈ g7_12, valid 5 2 e = true := G 5 2 g7_12
abbrev g7_18 : List Entry := [(33288,[0x5d8e849480496984ca218420af9fab450a2462a186b838300001147c00001e0041e00040cc0006f80128122758c0ba8d8c00000560331cf00003089600009730002e0253001112dd63fa91608fa,0x12855513498d346c7dd52]),(37384,[0x50c55642d2d146188c050c162e2e0062f5b80000a5804b0022709a8202d961097298fa80a02112,0x48129040ae814628b2]),(49672,[0x42d89c4611325062a09488c828c612950910a09c40ab2952850a3b8891340814a882,0x88302ca8a42a8bfbcc4e820a42651520b12f67ea510c0a4919762557d43eca122,0x5419ce]),(34312,[0x96128891680470ea12f1249ab74228822c303b42ea881ed3210217391110a14ae311316,0x44be9ecd4918a681a0c246145032d1c1c49123ce6a6f27ec0812492862be8eb084305142e57d66a4292,0x2450150b92]),(38408,[0x28255140a030496081474352888a190aa1b142b243596eaf28261452d106b0fc8025a880b06140ba5063014cf82,0x44319b6c898197360210a044f8c4c143118d24167fd4110e0a12462931d254f2c4e0c240c2442,0x18a6e47460a]),(46600,[0xb03f5eaa3042a04240e46ec888ac306f140842a48924110474218414048c0d696da46e92,0x18ac8a3112ca8452249a8a520ff5eea620d30d23fc7661099e9240ca1444482a2,0x45ca6061a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_18p : ∀ e ∈ g7_18, valid 5 2 e = true := G 5 2 g7_18
abbrev g7_24 : List Entry := [(50696,[0x44928d2aa626955546284460989068191bc84428242c061c442824020825446dec0a,0x110c154998a108c53eb255dd52d2486d3fd57422bb26289544a0d0984082091a,0x8411983284aa8a4a8c6182271f20d92f54204602eaa92844928a8a503463cd5a6,0xb87ec51248c2daba]),(32840,[0x29e8b002682f9404051a0248d098067007c8c000125c001fc0433800043e58000007dec00000f23700002980b80000ab8031af0007d3800c600b600888273e495510a241043e1e911319cbd42845240b800818002ac0089c01358016e01365e0003e2c1c00006f8600072f18000102fc00023b00124d,0x904a906c946140a52ff2]),(36936,[0x148a5801e2f52e27775c50ca30966054590757400218921301ee011ae0016fc00378009f800871e00052a34342460936482099f20290fdef1f58a65c0217e60130622,0x12328262116240a]),(49224,[0x8a0a942444c218c490414054952144a128a008440a308c2b202b3fe42927d0f138e,0x5872895a8460a94882840c977629185a34f7504882818c10b999031868a0a3842ec8935842e81a,0x114648487a]),(33352,[0x4580241325919491190865addbf000073007f015c09e005736017f7817a8d2fa1842682a1412849bde94bf780152de700000b602938009cc380006aa6000cbec0004e560000,0x62408811205d411432]),(37448,[0xc480110a48a8103504d87b28c854cd22aac605c6006bc00ce0301980015c3c000518050115d992ca400f53d44ab7058000c238000bc05ce005d806300360111a50d8040f001e755c0000570010c0003c0062e6160000000e02f10e0001772e0000cdc001d69805c8e465,0x408280a48e07d400976])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_24p : ∀ e ∈ g7_24, valid 5 2 e = true := G 5 2 g7_24
abbrev g7_30 : List Entry := [(49736,[0x2870a02c9108892885081029a0f0850d29b288540a9217284444707f391ec4305810504463a,0x2840d8da949860342b75400b11aa488910500802e8009d951020906b2204c012e2812,0x9690a]),(34376,[0x809209109e11dfa3a463741356d32250d295262a0040828ada7221932c900922450d2,0x50e4468450d21122824a290850054215538a224c819c460a18530c922,0x301048a58b6]),(38472,[0xa10250080a2222611a5800911356d960c31150a0811280e408907ede83240cc5281146,0x9d465258d350a195bc8b491692c5a491c50d5388851288c748489145a816e2d1388610b09fce,0x94108a02]),(46664,[0x4a408b00a44d471252a8b0ca04abea8211a4468202a91a5826d2a21116,0x628cca1190311140a4b1c938828d03201bb1461280c9842ee6850895882873184a908ca,0x108c242a]),(50760,[0x1247a948111a0bb20630a08a191244146b3a0ea10a2282871d031404a00a51d3748942a,0x60943a22214902822418ae48450881c8126281258f2a18a0a130a845012424942,0x28021429046c9392a492286e40860c24151100b103258010a93089989c912,0x2802b44d1691286]),(32904,[0x1318489851356f08fb3f4d09a2211b0f5ec422508c2421ea8f5069600c6108ddbfc5553375d82e,0x13094a192516b30125482504c4a194a44a47071ce8123188200855ecc1291975d972858e782e2,0x2832c21d02a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_30p : ∀ e ∈ g7_30, valid 5 2 e = true := G 5 2 g7_30
abbrev g7_36 : List Entry := [(37000,[0x964588d0221400bb0834066102480408ade9d284050608506a831e95a2829830a0cb511514672,0x42142416c255044489040cd00e27ac4a7940576d2218b6405512430548a8214aa089122,0x14243844c06]),(41096,[0x340522a66320e4d32442e64d5b81900450157dd522f63043c9e7b0910dcfd8cc8947499522412,0x1409204a9cc905d0acc55ad513110844a5889c90a1097611b282f4a8aa182d310a,0xa680a452]),(49288,[0x26ca32008a144258d6531222148a189260491404c140d020411b453fd6042166f4663cc04f5d4a,0x2a115052420d83954525978c5fa2240a4ca090830ea162d41a2ef748a813d9942d16af83912,0x523844804630d07590f280adb64052c0923092c2b5964817b90675e2f4c08c06,0x520c30020d4858255061a]),(33416,[0x144db09d88568c01402446ca1a4786e42824a788a1aa63b0b597486299f02d50d12415cf9024c46,0x12c147e6f468a1451c1c13a315b904d0c329547510c8482a17651224990728eb2081988c3a22500482806,0x8b0740dd3a06]),(37512,[0x40a88889a285132910c0b4fe8a486821824d89520a08118222302976fc95136586682719f4846,0x122811d0e4430884234c284292a21b8fba492a122281313088046dd410076dea8a0ba209efec324132,0xa0809f5c8e117a]),(41608,[0x12ca8063d6912906488a550b84f7f296283296fa6a624a9349410630fb56f24023d688491142650ab28296,0x56444e2222142874a48a1e501a44248c23c8860281d28f2064b03500ca9800cd622114a,0x2206602])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_36p : ∀ e ∈ g7_36, valid 5 2 e = true := G 5 2 g7_36
abbrev g7_42 : List Entry := [(49800,[0x15004089429efd489c8c6251460a0cc495b3012c094450691424a020888884047ad0a,0x81bd5e6d040a014cb5120924109a071405258436984212a9790846d441424a1d241609426,0x2916284448506131a14493211530858090bf5d114a8cba048485440849850a982c13506c956,0x121298ac11152]),(33928,[0x14536ada46060a209ab68126c912253c4090ed2220acd9c3fa64235011128906dac290a88a08a50c2,0x2a522383a265083d834261500a2844a3510451d6308892e560d50c7484574a81110c1442b0902,0x522242c1a]),(38024,[0x5cce67b095ceec6287a6bb048a04e3192501990f285160914037f7144611608b5481688740ac22d3f9976,0xc2c941a5043ac7424461d02867f5368c2e905d8f12942a30662a033029c79461194fe691094f2c2,0x545162]),(42120,[0x75cc89099114f42654d0850ae50889a5cdb10b89d0349190dabc814a2255423f75144a33ba,0x13102242851ed84ac2250d26d9112828eedd4a448c70868291c6017f74288c00c1225d08c802,0x20424212a]),(50312,[0x8860428422bfdd01444911110129f4696124a3a895cec113eb5ca84222889425d17bb42cc2112a,0xc83985214610545120412218b051210a05060242d9fb00230102198d4921140a2810a8890544c22672ac3b845fd432,0x214010a3fa61021a12910a8a9289845ff206892522112b125f08011124649d4410a1cb0e,0x206fef204c40429c444e5466]),(34440,[0x80c1356d9aa42505283610a05430fbc25264e945043199234a1252c385d244902,0x2b8925422c087acd7b1993d0110421660820298e86985e94422c321017c350623208947112,0xa0960d0204251d604bee30914a0865a224108925141f0da346ffea3089665244236,0x2862aa1525aba742007585a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_42p : ∀ e ∈ g7_42, valid 5 2 e = true := G 5 2 g7_42
abbrev g7_48 : List Entry := [(38536,[0x28e1020ec4b4ab8397241a7fa0925494528891242244c318a518026328889808211140a,0xa0897232ce8801a445678d72a448549d7f200429483803eb7d52152599140442889cd39163d846,0x10a3c88113e060b65451206892803110998c5611a081a54ac7a2020734421020414225416,0x1318a80884d772251c1f442]),(42632,[0x4aca8da2444c251cdb069ed8c90a62ac824bd2858c04045018920bca10b310a32,0x49e7122b51211183468ec224295841196ad20ce5ed22ac0da861184984e9138cd0b6,0x4149042da24a35e9842589842202084a188d2a00a0c54104810b0c62021e8b23d3fd152,0x442864698650996d40a]),(46728,[0x4402114542143042548a8612ee231590154a20a3a8891a3411941240d407a9c8c108080a,0x1440a0091f38141e18d9a624720205519491878bfa44a48c5d4c51787241699860a,0x98891a31a0c6095540208dda3450ac8512e808eb7a74a1485106253145130d92ee931431472,0x4c202868890083a]),(50824,[0x3fa6c42a0a48c61277f114b077cc206c450446a84855424895811415160a880977ab12034427cb202e,0x2ba9b8fc80b14b911a9389244422f086124504e93a20a04a15a2a2422340a08e842,0x98a0290b0898c414e8e950c8c04a1ab504900a08227a1d194a0c26d2a24129a0444e932490128a12,0x14a0865222c0044c8a1601545110850448ad1849c80a4a91622a0a4511a8511421828020682a,0x43f7431139d3a4500109111611501119464c812a0a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g7_48p : ∀ e ∈ g7_48, valid 5 2 e = true := G 5 2 g7_48
def rows7 := (((g7_0 ++ g7_6) ++ (g7_12 ++ g7_18)) ++ ((g7_24 ++ g7_30) ++ (g7_36 ++ (g7_42 ++ g7_48))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover7 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 13) : n ∈ answers :=
  prefixCoverage (j := 6) (cut := 5) (depth := 2) (width := 8) (by decide) rows7 (by decide +kernel) (goodAppend (goodAppend (goodAppend g7_0p g7_6p) (goodAppend g7_12p g7_18p)) (goodAppend (goodAppend g7_24p g7_30p) (goodAppend g7_36p (goodAppend g7_42p g7_48p)))) hp hl
abbrev g8_0 : List Entry := [(262144,[0x61206398d4190023e6e2110c327a10f17a505280d5c728212888]),(425984,[0x1184d6089d401147ad349efcb908910a206240902a0803d156c4240f4bbd42a50080b28c624a080870b04406,0x10453be88904a88921060051ed44a]),(278528,[0x28a222282e109191260dc876340454a4d066a1d82245094284fa4400702743114a114291a30401d38706,0x2c83a9424039202a2f61b49c32]),(409600,[0x84426260200ca8e51281d0ed34089304841406aad1b1229a8018e8108c4822400f07a824885084c244e1da62169efa02,0x280944f90550b057489280501995d140a]),(442368,[0x24a92200fc3588a883c3fd08b0490103fcc52a2ba426140084cf9468588a14a031b72884624129ff5d0d8a0014c79188a0171fd0a8b7d7a121837127226,0x91408499b008eb6a212059ff90a6920428f4c640480907a4398a94804a1441048486a525070504a48e3f7476280671e85450008e2f2188c251930304e81a,0x22539ea10a0456d1a]),(263680,[0xa8451e624020c88908908c24a08a86602e25a759602de009d89cf0000004b80029800b6051e001980038014097e3b0c0e91d88a850e504037a9ead8aa84a409bd60021cffa,0x1b27d402c2a520683bd08632])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_0p : ∀ e ∈ g8_0, valid 6 2 e = true := G 6 2 g8_0
abbrev g8_6 : List Entry := [(361984,[0x403ecf4414342ac7dd41b930e304219a922c28a0a4a14134962dee0c02044841fbea0982860a622,0x84328c443aaba4a84247210a240a]),(427520,[0x128a80b40a51224458525070a9202d143b6400c7ff230e82a1248403fe7d419857336c2642000f50ae4d5b489310a9696018413a8828080a,0x296bad02d2044a04208a7a98b21c10a150860912831d080cbce9655a3198514c27cdb68521f6e428048ad24ea0668f941a,0x22482a821846e]),(275968,[0x20a3db1d41723e8a610c3b5b1da01c84720920ffa55234849bf28010237745110414719851522a3ac19c28389bbb28a42,0x3164308130069235104002a7ee0841da300477e432]),(374272,[0x6094023055a1622842f254e510925119885085faad61180006b4f8a8800ddba71260052fbd9692a03a08015cf4e8,0x2051a981bfbeb028]),(439808,[0x10419d208ce4184ff6e80430a288f30a0820c8c7541c1cfa24610400c46698293fd8190881cf9d22842056b86c240830a0a412,0x224208170980157b2853ca888844e00acfb090816dbc8a53006c5c208c40609dc85221948943044940e017d218a08c88904a0a4ce9813f3c474192811c3c89aaa12,0x120487df3410a1462]),(280064,[0x11143a42a53888009f5d0d60ce480b57e42ac0973e00d3eca14908e51d147068bc808adea9112004fed2044c06405573902ad5f402ba6d13a232022080a73826,0x48d9f5454181207488a98e21b32e006aae8c8e60f2861b1ae82aa42aa12501dd8448450884514952d90a932d84202aa07a4220126b2110c00644e62a,0x4a094b089030287a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_6p : ∀ e ∈ g8_6, valid 6 2 e = true := G 6 2 g8_6
abbrev g8_12 : List Entry := [(378368,[0x2500d14aec66240d34e005c6e401280403a01f23711844aa0a212638a50d02d190d857a2229101a1f9042e473990c755866,0xc100313b42aa10833d8a924811a00d19292006c3d7240ada5a34c96f1751c2854142530c8b5ca1648458042242480865e8dc208680a21413c9456c4c3350d52,0x132921448c6]),(411136,[0x1121440276758265143010e4e001b0fd0c982d06c20a25011085d8924285a90302744448022e1a640811411356d46a30013f9d15a120bd7af4149003edb841845001083a52,0x4442b7f6e400c02c13fa0a920052c72109f427a1a416d3982b3200aa2e948441a06750454505211330a1520181750a4aa1a14508a2a,0x415cbc00fa3c8f552806]),(443904,[0x2188d807f83d2a19c744225ce4cc3050869ca92521142a2ac5152056b929842850861728812422c8d8bda8b51c4a,0x204fbb8410a0404ed75802214e9946423b57442c5890c901eb63904c3c2700400f4249003556a184308dcdf9aa7900b8ff200a128291478862a61002e4770043e886c86,0x4177634c5685482023b1fda0ca2240840fb7a233828319baec487461c2331d1409451426a086d3a5b112854968e90108c66,0x108fe6004acc20c9244a240497e9a4422856]),(262272,[0x56adc4587300a75f99300489bac30c450887d24f62a2492825015276305ffe008bda92c0a3e9e861c28509b2bcd101b8141013142350c9245a,0x514269bcaa22a672]),(327808,[0x424fbfe942de0190ae80d5440031df215a83070ae872139aec388530ea4910a27a4110802e0872520a0034d9ea884194f8682bad3baa2300ffda02a0c2a,0x212282013d9a826510882]),(426112,[0x122211149ab7d710bc600a81d192285188ed2da02d51449435228265162d4448866cd3ece4463100458e8909a0cda7351244ecd8001053a1888c01ec67406,0x128b044a2122153f20c6410197b288d108f33d283c35f84935314140463774e15d51d89054a57120630e994292,0x4c98010a38c1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_12p : ∀ e ∈ g8_12, valid 6 2 e = true := G 6 2 g8_12
abbrev g8_18 : List Entry := [(270464,[0x1251e4c5140a1cd3500c481fd3b2950119059804229e182187abdd22040d4e79290a4ac20308bf444c16c6be22306b0d7752380ddf0016f00cd8042c03f80fe034252f000003dc028e013c0258071a9e0000e78001d613000000,0x64ba8b98a7500edbf4a2eb3e4288ba]),(336000,[0x40aae64f580eacbe9e2629ccc254faa7a3a2260aa08900b867a884bade928822422768d02a0a06dbc988,0xc7431c8]),(434304,[0x9c43382200afcb229082144112050c94483e04da17619b9d3a5dbe8624c5ff321c3b8420040ae84c20413d4a48016edf5750c3290658bd8aa,0xa80c737f020082d7831045462d7774ab320e4f5d341005abe48c18b3143fa0268e45d244bad2c6255445a6c04a0a700a94f4104529ad3f2,0x83581f08066d7a6]),(278656,[0x540c54bf13e1ee61a4443c1e991814af1a411280c401461330242eef48225930d128840064cfc460a00910324930e,0x40129bf04440640ee1e895442c2443233634b9448908ac0bc87169fe8e91b0051af76410a09887a645c4204fa2e9528308e803cc7b1d1888a6322408bec6c56,0x2094e7ad44404e6bfa]),(344192,[0x2231ab02001823408150b669442046e5390ee9009ab748b1044e7c2a3042a23a622e11217d48721d90517b73682084318f1128e8c32,0x284f8890287e468c542a03205cde4910bf4c046ef820678f4861bf0069ee449250c82ac24561983086e6ad4250218a704006e9d52,0xa4b82020c4a]),(409728,[0xc403e97610833d949800919f574c54c504603f6d7a1108245bba610328081a6c621500d44be4c9661c2a50ee6ae44238940b9bbd05082a0aba7fe2,0x530e4d224d0833e548449a4099d7a488042fee68805dd783e406f2c2060aa0b7476104004e47b483d8dec62bb64590902005287229613a,0x613c355742b6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_18p : ∀ e ∈ g8_18, valid 6 2 e = true := G 6 2 g8_18
abbrev g8_24 : List Entry := [(442496,[0x138401d21c98a12600b8da420c48108d2a4e8285bf891214c013fb54514a988c61313555c47066290b48284c51ef92,0x48501c00797b484928220a06771d32886efdb117d080966d0c5aa1121a17434a136638aa4a0404ac40e28477d108a001356eac6060ea492,0xa56215e99d9142e530d10424162006dbee922230a0d092bc0120b8841095648c005307b1c4a4690801639cd5174a120829a,0x1225c318c6027a4fc526]),(263296,[0x800ddbad622a2140b40d9848c0d4fe12a08bee9c4a28ec65f3213820048a722105009cee2871230dc9c004277432108125d44e9472cd80385b252,0xa643d91801a3f62a90931042040d066]),(328832,[0x11449335361928141588824082dfdb4a92411209608411144515111560b00028833780000002e000ef35800003acf00019e00a16003949c0000b803370004243f4e4,0x2c12c08da47baa08]),(427136,[0x2870410452ace8c089142292cce9a9092fc8229a5088632d2b182243b2341fc89025792a621828006b33d2,0x2021e3a84fe747924a5452c02dd8350842fce0928ae5000eb1d0328a9b5044304ac3563218484f1c21c19ef0133792112c21402f37da,0x2487545fe4d400671f96]),(271488,[0x20fef20c335549c1290540f08898287004a9af42a09c08093ef101881814f50f17a8664229fc592428,0x5a2403d25f28]),(337024,[0x9448210e259e6a9094b554c880501bd1d0823d412a82fa5d185183a7345092e688a,0x890ab16b534120c51811c3a32])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_24p : ∀ e ∈ g8_24, valid 6 2 e = true := G 6 2 g8_24
abbrev g8_30 : List Entry := [(435328,[0xaa08704c8642a84904a140aeea082241b223a8f6284f21814a65298886697a2504d0754a84c38ffa816,0x51441200a94eea8a84babad2410a16c3826400b90f828a2260b80601a9ff290430e44017b66ca610a15d229f7fc98d228552b08a,0x8c40811c1d43e]),(279680,[0x1040ef30a203618d928284846a391c4f254243109a15795040ae8e5ae5914744808002ca71206ff1b114844403639d1248301812301f4dd9886,0xc08a10810a7a0a84512109595606054600500782113045ac4461612050e424128401f63f42810193500910c62a2c964922,0x2fa6141a]),(345216,[0x508a6d98449616483ef51305d78da45411a5424131a289703e00873f484e3ec687d0a0b08268750c226748750a00980382,0x22ca400d43e808c1be0f07699486041601104996576485283fca4a230005e5d8ca062ffba2038c5c8a8450a2a50cf54300c2c0038764296,0x60426944c5fc8a2]),(410752,[0xb20b0929febd24a64ba1773908a2d1020ac400baee9a8852c8026cfd060610494114f56124482483bac5542812412aea,0x82453808a0ce49712a210501864c525280045ef988109afc96173ffd086783f0a131f932820edc92b8a01427004a7e82524791143a972,0x4041128da]),(443520,[0xa82200c69f92303105018946605514421c1a301911501010ce44548f5d106816dfa9428a114a254500533e8cc452420b2,0x12108ba5050d122804b0801273d140428e0c924ac8424c4ca35c750a6b50946702050213a909ab6984d5b61a,0x4a021002b3198c4211943c888ac142308886051647982040340939513106c74929a041183462840ae080c02,0x4bee8101640857f412a2adaaad32]),(263808,[0x4114653069e71d528613ac247082004289ac09487524481313986ca0883556253d217e0214f5483263b854155804342112,0x44aad75502fd724940407ec34c0146a5010b2f3518051852c132886e343d0c00b29d01841104c8428411142,0x2446100373b8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_30p : ∀ e ∈ g8_30, valid 6 2 e = true := G 6 2 g8_30
abbrev g8_36 : List Entry := [(329344,[0x25a684049e3d4210248fd18cf65e306a46a14225648615406fee010c470a4df049092a28860a0a288763dee2,0x908a0d84228248c2a7027a07144005dce944451049007a7e4574e1120b70e88d24d52440869429a21242d80de8d0a,0x18a43e22652]),(362112,[0x28315004083cd5a1089508934d010430893098ac609d8a00e4bd712c0c34905abd032011fdfa22440219ff9888241db3c5a01a32ba42,0x851410054bf6ca431218265cbf808e97b9402aecf9a54b23c5140c42afee74526871104444b0ea0a0094d760910bb5066a,0x195ba1260ca]),(427648,[0xc219756681261124915095410544842961100db2792c287d040c2750a1c4318ab3119a42828a96097dda9a,0x14187526928663d544e0273d3942c1402abfb2610637306441149222319900a8ba655044a80df24413d43a142a40971e40800179faa,0x55e0edbd50bc3e41b285944030c761114d43c2e944a1203b03cc900822734847cd70452513852646f53449c5a,0x50814ec7d04a0c8683bed451e6]),(272000,[0x8c282573b22400492d4894c542ec790835bd8411184825940ca4fa89078089fca4a0c28a22248c5a5530ca2069fefce,0x1425050031187642a6dfcaa88990114bca200fc358207a1d40a25610c97a6aaaaa2b2b14861525001565d1a122,0x45844aa]),(337536,[0xa1822091188201871e533a10ae80980162ceea813299e430861fb023a9a088c4002386c440c290291a4802991e22840ee15f96,0x42871d2cb0b28800785ec25712282a0a848775151215164400113f600444f073860062039ba70281177dd941fb5dd11d1d4672e216a8ab2,0x2235b27d04526]),(370304,[0x22002a4b30ac86410086342960a3020058f9d92817ecfe2481941010141e407a3988504c0588d3088eb6c13042372c08052bd848c124a40370744a42463ae,0x4433c0135b88888c22189060ad252514410884d12a6a5249f10020c5a644a85bdee8c22224286a0c83cc0620a08a,0x8ba5ec50ab5d102])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_36p : ∀ e ∈ g8_36, valid 6 2 e = true := G 6 2 g8_36
abbrev g8_42 : List Entry := [(435840,[0x1d0282204457ba503897085094d24521155540f8d3d11492825bf814720ef2ec30c08a3c918eab16c4e3e40280374fc6,0x11a5073083107d472708886bc7b93803443a220570490132fb8318800f47d118490590943a44509249a697836c204413987e0a249595280340f86,0x12c9615480c484cc428082122a84c9087fb34424e34b38f6d72684a34e82a8b4b7a412181560384f004def724a9280722fd4a20e,0x80860e64f5c8d3a4184e4b2]),(276096,[0x48c7ee4aa2c12a42264325f5f0942d596b4b25422550ce2fc5249021f3c0234f9a9497d91ea1400a5a5e2a1727a8536a8a0271ffc08ea,0x5027dbd8a488379df509312b0230c8848a2ba41c53d88a010affd1245244a3a1868f2821e42d10d8efa18f2,0x91232ef34b0f792]),(341632,[0x14b0d047a08c18b5a10449f21825964105cd15911b47a1e88948c9ad0f4c806c3ea30058ce6118909b9cf6084518b581d2914120543439f436a192a0c0a,0x3110b002da53baa2a46186a88a88905f189c508a5aa488241087f55400687f088a96ad006b88d3a48274a5c88202bcea1d8c184881cc539a,0x4a0810368d3ba]),(374400,[0x30931fb6a840a6152508814852031b3c8d021844c203a79d31145548140d83d36890a00759b600866b5a56,0x4003a56999531792c80549dd10477faa580091f9cc9a410082c1829f4a1594928e284816197e6a41400165398450055b7a146080100dec4905f8d3ea05a4906aa72,0x1a002a93fa892]),(439936,[0x2400a5d71089085498747bc4443048fc0b908452e40944812d0da448a0c04608c244224226aa90e11b6e7f3287381c4a4e,0x101fa088501814a2c51828bcdcd184951410952b24884a58bd124a18a2050292a3e4e21108c4115f46a062912ca8f2,0x2509015443f22b8c4226e694a000959f5230e288764a8b042269102a89fb9007f7fc88c8c249132a020405119f6518242214b83e,0xa0178730851514361660125416]),(280192,[0x5b18046b3528805a8e4c8004d1f4e4624ff19dfcb11d8160301280fc2ec4810612c3460c2330808a77f128a31281059f6d9aa16bcf808612,0x5540e27fa89024884442f87cc01897597f4222119404271ea8804a6c00823f481051d071df980776ea109427fba524cb2bc8a00e72761a900143f82,0x255140a10630eb6004b5e4f282546b0402683a42217267b19e5eff01f56681401f43aa444c10a1849409408db28a0a911e19c7254140655bda,0x492520966240bf9f652880c08a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_42p : ∀ e ∈ g8_42, valid 6 2 e = true := G 6 2 g8_42
abbrev g8_48 : List Entry := [(345728,[0x152f90c379289eceb7b843192218041d75d828450c7577c8939afee4941102a34264512020ea4e89246120b28e08a022e5b1821083e782,0x28a38820308891260a98db9242ab3d162ab84901c3bce2884ae201944bba40443b9155012d8e49280d7d3330c51108aa84632,0xa161f4a174497e89133cb63291ed58f0444832cc2816481367a71800f31c5104255a088c0a2008b4e018516466aaa12,0x114ba001231e1254834f7508a9a]),(378496,[0x2209fc00f59dca9b214142c294c224a24456c58ffa3119610105d4824158cf74f646b114481c489c048801620d3a40048776140a0aa,0x101adee850024fbf29415d258bfa4bf4704803f66c77431d1203b5a392201c05e09468071877d47613d792a10c0467bb8241087f424862fa,0x1426c0e8904c94f42321163d14c39b8bc10278820201c78b488a1cab763aa53efb35426cd734a49ad28e8e32ee89a480968e6c942220de1bda,0x4a4f80a154207e61f540f71cc62]),(411264,[0x602bf2ed24a82209ec6d9a118423021832098f60513a4e294ad85ec22cc244622601a7bc94a3d0f051b41b474644b2,0xc051671813085a4a21527e428981228c027c1baad22f11ca889f7ca160ea06695914443cb602a22c0a426add84e2,0x18250b1284d118eb0edf9ca0aa8a2c48200623f24a0c4151511a4b951bce8889c22e2d9856203b9ef25b55021c31d04602c0ff9a,0x45d41080f4af68410c68a22c279a]),(444032,[0x860b0e33fda3009a002b9f104016a340833299237de0040acc6242ef450a693c2732c28652501924f510a3ab187c7b3b8029abf3184c248311fba,0x11144944430b125722688c45091520f8b7a492261b3a3a2321876ad5a4281864a88aa3a3ffe11964e93088db5db70651e6,0x820b13392928210c04a223c28250421538d21240f449511108094be62a50445c48a0b138642103dcef6006b4c20ca,0x244c11712403756ce31eb45ac1048600a0506551108135f5a8551886a831434e8a117910b45d9ba8cb49829a,0x2614b285347061204fbe8d231c08404327142113ae25cd9104423cb0ca]),(262152,[0x17f3d212514482b4216088ce41330bd82e4a4112a14c278a7be823485b89e4224d1b91d40f83ec74308a08d26d6a1411250582a,0x10434480abdb151126a02a7f16]),(294920,[0x90a82142a880c21feca2cfc3c9209b034979a04252d100a39c47511020c0201831400883a462841014c00540ec3288580a,0x12b1e6824bb080815b10282])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_48p : ∀ e ∈ g8_48, valid 6 2 e = true := G 6 2 g8_48
abbrev g8_54 : List Entry := [(425992,[0x244a4a202141607211124c7698008f9982450b822c290c9549441912fb250a6836c8540421b820a97e1a8918610c0a40f76,0x21d50ba1134900491eea8397a488b0f0c3d241c6d3310a8091820600a02241fc48530903749d035099288984c92a6,0x80fd7d88928241b24bda]),(266248,[0x243ba8ca4cd80853b4392400a81c844975067a289b44228012d7a3a46dc1801a3ff840099c7a884268b2490a09220a31a100a0e1ef452,0x1094208bb38922]),(299016,[0x8803f5be80b111a3219410511150d4e1b2ca04010ade4c206b4d4225b0f7460428a11043df393000000130063300092d64c00000cef8002580b33800374e52c0000020efd18000008d801844,0xc2f32d7e3a288]),(430088,[0x181be7ba36014c348c1246a40e2fd24a28730ba28c066e3d253830cf4102285248924441143365124952092e375589a,0x3a026cb24281f788b0acc143a28d7f88915032232b401aab904206022651594a1860c73444505696bf886d724964a6a,0xb8844ffa2a]),(278536,[0x4f5e2230f50925206089113332189293436af3bcb30945344aa2090cfec4b4a8a8850a8200ccae10f46111420879d45a,0x110600820075aa201481fe9143cc3186a82241433e9060c0084a39f4f648a04331254c710a186a18443074ae47478440cd7fd1249a,0x23002d5f2221cffa52]),(311304,[0x2b6643018a5b7ba285c46180880710e462a8924c942184889828722684ef60fa146aca9442,0x2810a5f127930c4f10c2304884311461d258118a292430a4895b504ae61cb00f80d28a14d2893116285048b85ce088a2,0xa1472612])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_54p : ∀ e ∈ g8_54, valid 6 2 e = true := G 6 2 g8_54
abbrev g8_60 : List Entry := [(409608,[0x219c7500e980e1c4bb202089a3b567483200671c206e1070a7e24954a140c534d203f33a888053de9c84223081c23ec8432490393382,0x28c3882c0f980688a22605d28c8413d43ea01d3fcd28007ebd092a2a910c71531f9e88896c422287a28680e894462a,0x90c460a]),(442376,[0x403c938949184659563fef83005bdcc0285fcf02da0820fa64cc0060b11a7f929a40a85e220145dfc914223363aa,0x1252890a2c1221186194c6d2a04499060442142e860cc18a24960a8248f228a350787094ee8c280259b6024602,0x4a2440883e11840226888e9af0b4141efe28c10dc6f3618f4369cee89e2a90038c048c3294280cb5c542011acd3a,0x8a524a1208e38741461a]),(262664,[0x1a9ef50a12b08bfa50cb8cc951fed1228a72c80bf8b8885de408490aca4fe4880e25d26a3a7b05054483231df32208ce83ba,0x8cc4828225902810801713b2]),(295432,[0x28506a114a6200c11aa4920d724806e2242903d8d69907f31d4205053a255421f97807dae45a4140d64b502453488,0x136202f7ee88]),(426504,[0x12907dee8a390905831a3fb1911a0e10810cfed4389ab6101640989f4054458c1081424e35a92569a,0x5845068943113034c9e09e44a842e81808470a01bbfe52a0603e81f455454227d8de452210912b1e888cb5cdc844492,0x62b2a13253e2]),(266760,[0xa62088d872dfe288c209e1cd502885094124aa057b5d1522000e4bd8a141823648b9766ce491018,0x100127dd86a07e8e88])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_60p : ∀ e ∈ g8_60, valid 6 2 e = true := G 6 2 g8_60
abbrev g8_66 : List Entry := [(299528,[0x890290ee6c50582420180bf154117c805e56ad11f30808461124166352100559e4b0840929e9b4808004fdf5a85003cf1aa290682a,0x686b833dd1223e1216f9d05228a]),(430600,[0x2ca40988c389300b2bdae422a61120d40ecac01163e0809c3d80c2103a8200c68f8891204a112c352529021cf8a,0x48020aa302242bf2037f75d5023c5f1a00130bab8a172fc3d3082220852a93b71d3be2881005aee092095116154a63a50029c7a5a,0x44bcbeb31213c7308e]),(279048,[0x5095107ed90c640aaba0030279b526644981e828118f72312226adad4884f41b0ba7a41fafa5280efff14ae83928aa,0x480612d1260aa8100b44b1400434e90e4620a1869232279c51815304a9fba208807d3651911412248c8b8b1141105d0f8a,0x12e2188e]),(311816,[0x120cc8351224879246200eefccd48010e3c90215f5188881ad71b115215159548b034220145dd0291e8a46a12409bc5c8718a422,0x1443154511408b1519282131200ac8d03e5314f320e753980232593ba6a120441471986442679b42d4a99211c2ba,0x1815d1e01004f8ba22]),(410120,[0x4880680f424403f8b9164500217f7463a62a8a5061084828d987213284940accf328537fe2c9280711b5d8488085e39a48362ab672,0xc02312d96267181339b99102f234849f2e9e4881369906255252d4181aa20e2200d55e96569893d41174511002a3f64251014cf9294a38782,0x10421f62040fa]),(442888,[0x284aac8950dd41120c39c7554a0cb5684df409ab68d12fdc09ab706111280317fd5950020218c8c08197d10bd5ff2,0x35a74d1fd2baa5169033aec04a250ca27cd007224e0a4117b4400829d25e10859b43d2a24107f9f2650e611b046144601cbdaa0cab6c628b2,0x4572f9766a481aabd08c5d1121c2a095120a806cc492a2a9c30a082501b27cc1921b54030fbb9286,0x1014eba505000c77a84a08209a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_66p : ∀ e ∈ g8_66, valid 6 2 e = true := G 6 2 g8_66
abbrev g8_72 : List Entry := [(263688,[0x9e3d522500f39814920ca242aa42400bb9840c42305c2222a50a092a11246a480b84c01a5b30690a11867a8a52f4090b7e23b3d88b8a11826,0xa6a2e2430aa8558bb312c8813ebcb10c1242aa88a9a543058b4b4e3fa641854218a5e3660300490aa46221044cb6,0x202886ca21b15766]),(296456,[0xb22414451241272b622a688a1444d299d622052b24094d91918a0ea9121c5c7ab0c12a,0x426d5b1e31549224dfdd1120191080f5e0935b2d8c143c10c3051161849428009c7d940be9c91808143112b10a638447c8872852,0xb7d7a8221bcc06]),(361992,[0xbb9637ec5481f6740a528474f3273d516418367b221f6d88945822458a0bdd20a41de5313e893a14f29a54301aa0120cd7a112208b5b208612,0x126688959608223c2185805e1d7a46749d2a36b0d453c4a8c00aabc528a614aa1065676c325a8443895e7c08aa,0x8c418460a]),(427528,[0xc478a3b908e8c025df94a611431d250096e9d09184d3bc988b982c4a09261b8a098c44a0a50a18488a020493b25716,0x121015cb92a6f908d1248894710222bd044ac1be32b790a988049f7249098a4833bafb02a40821402200362f1620dc7c4c558430cf761a,0x1547d44cc560950c455bbd05941142879194920b908483ec22a1003b6f826288026a70298e84241cac7bd5e4103116,0x92a533d5094a69a]),(267784,[0x214f21d28300d79a0b74e8d0596eaa8903460551251492077d73240336b9250222f48c2490402036e86201eb3942,0x102c8fe2aa639264210842309a8ba5c4c8ca40275fa42280895b912a080fcd20e5259824c259309870e4881e057aa,0x603486ce18d2]),(300552,[0x2006b335ed522d240ba5ad84248319118030933cb469482c4810544b3a724935a1f415cb98a4c97602a45cdea882,0x10022dfaa93ceccd0245a48049805061048028f6a08099674445159e8de89505f03fa11424621060c48482217a6a244504a2,0x87b6b988d067a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_72p : ∀ e ∈ g8_72, valid 6 2 e = true := G 6 2 g8_72
abbrev g8_78 : List Entry := [(366088,[0x80b08e94082a840a7bc52311280a0d6e6100a1bdf0ca10205b6b52a4abb9260488ccec21162a0bff8ecb50a0102d5102eef8281050d394fa46,0x120c145af6505290861a226961111235f2b06e224945844cb284848418261eb7a2285e39a2c488a1849a,0x4bc350a29132]),(431624,[0xa180b747ac20494c43755550ea9ec929a452ca2c11798a04d5b88c0de239030c242c24186144b00c25c13aaa22,0x14551228fab07e4dee8c0228104d2df4581229fd2656469ef8a460075d71442126500c11c9112a5550c0830d8456eca,0x10a08ca204109f9240eb438960cf5460144495e088c22a440a7d3304f8880130b51a203877f75042d1ec251444022ea,0x2a0c1863e928b50309a]),(275976,[0x4a006f6711161975534405dcff3101011442500248f66a0a08a070afa1b944304c6db1d183091b4891468fe017b398050182dd808ccbc022b6a24b04612,0x31d11249842e9855145440944c4eae576524818320082920c218ac615174310402443e0494142,0x6800de598d4c86]),(308744,[0x1a168a4918e26026506a3d2a23ade44940ff6b51a11201b30e0926698b6d48998edd54801fdf900e203011e98a9a940497ec112,0x12860a64240da7fb0b122d52f46661218419ee98c08984a4340cb8b901050401440fe9141608958262453f28462ac2a40639dc22,0x11121429a]),(374280,[0x30160be4a928ca806e9050fe0ca90c400b5dd09c9850a5101cd9ec9562ab9e9c48487319895501dc3fe2c28a62622,0x514508306522040c88f159f8b340d0428a12fae2888a4e14310708a5043030aab840943c8f490121fa5131472,0x491860c4a]),(439816,[0xa055927040366fa230a63430644802476a3c48a0b2d4a495b4ca1356e6882949f60093d7549410c754289410b80cbe85b7e8a,0x44990c807fde8a625d51192918a3221824a0c232138a924908022c7ba802b07c2aebc14c52514312190bca15245e,0x1802d5dd82aa0e5211488c866282564ab76036b3828451d5431489261c8c8c257518ba20f3b081854a7ac076a7a2,0xa2b1888318a885e5b6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_78p : ∀ e ∈ g8_78, valid 6 2 e = true := G 6 2 g8_78
abbrev g8_84 : List Entry := [(280072,[0xa9299670812a681128060fb9210c268251a3e9648ad288909b0159108423202128494558c21293aa,0x9114298a5082b01b73b1188a5a5aa758ad37a0cd79e2a4c4214b3121e4606641a6c40c08b112ea10187b093030b2,0x87bf6d0d0820c2218e1cfdd6b5503bada9450fe0e48c5f7f08948461a94245269049c601977d3950a8a,0xbf3f5d495ec9186aa02]),(312840,[0x60081ff471898206041220453beaa4bb258802f0f743059c9465328498911800e35b18d324d31027d2cc1a,0x132090a505200bcfc468229070bc02bc745688947084917b2084ccb094221124211943023a8d4a0c898282023688a1a,0x112c793484fcfc2863a2182103175e950a7591234c07b2f3312911124881003d194482fe315d2ec9114a68341011af39a,0x511180134fb35243a990c7289a]),(378376,[0x1b11b97764cca9e443401f2ca6451a02813cc8442385e1d42ec504891a5701973db08218a186d9080421fc8a520a25f10c107d3e612,0x1541c3042ea449860fd7a26c612eaab0860d2c2200cfbe444a94910a204623e11028b8d3119bd9298622a26950cf75cc634c2,0x58dc8b8311d321e6895118ba22012d8d4294080642ba02807f96102a4f490860a53ff292258bffec010bb8b2234407713ea620054fd70955221e,0xa1c1907674e0ac628b2]),(411144,[0x38a202270f15513542cd08282d69201a7bfd181356d8cca109efa11088c023971d8244652fa210a504620e,0x1300436beec47916a980641e84041fec4308aaa3ea512a159b3cdc8073acc28846108056db91140020cec0462310c1a5675a9036ab602845ce,0x4a1190861b31b530a0b82be94451494a24c14a18a2a982f908339e8a564960f7e02009c7b052231c480710d2a,0x1837e841b4bb9286b1f99108fa]),(443912,[0x49861352a49e936092a8d209c20e2fe128c0afa51204d5baa168f282259630962fa328929e82,0xc28ea6d20783d9854924717ac42fc102cdbe2530caa2c2289a225f423aac210952c03fc3925f10f898a12,0x240add115309c2214a03c5f8888a9bcb300d4a862da5b31d6fd54132a02c39cd43132d41f57ba92a942411204b2,0x113051307e90a002a83a290e16ee28e71ba8a089525039e76113248a8a113f27db2c817233ca223424a101fa3a2,0xa10883c8c61260905c9dd72208da83d3ecc485ba3d9c910f019f747e835890c6a]),(262216,[0x2c00815346ad96058128955528a101139b2d2830c5df7b512004097c4106060dcb17ba2244b661c088ef2d86ad44000bc6d7116a,0xa00918d42a14223088210a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_84p : ∀ e ∈ g8_84, valid 6 2 e = true := G 6 2 g8_84
abbrev g8_90 : List Entry := [(294984,[0x8904ac45945c20c92188aa33f2119084254414049e74e6104ecc82d08e5a334e90a0c745854a67b40d3144889808,0x50c3086f2e9c8]),(426056,[0x9812443b560299eb104524c4d00456117d4901407d46c2421868a08f93a68520693690002042903cbfe60044ca,0x104742491c8082d942484450d488837ea059343f414a110223a0282a22b095207344108d30256644442c706,0x1141242216]),(266312,[0xc4ad3b744a50449b42631107ce63110bbb10275f2812280758d22408942aba2521489fc08914e28,0x2296a68d24018]),(299080,[0xc5304916208b389a7f2d48212348a5451d08b41088c542415a911a090d0f591392,0x889120647fb2e65610a40a]),(430152,[0x52843040415512085b4fd3088c4251911b269106c92d2a84f7e41a2a7c0d9c1ea7e81a40ad373142140a,0x14f48773dd809490842748d0352352a68ec331296504c1128d62200bb9c54a68224924224a1e44011df61a92c02,0x4a2824c96]),(278600,[0x8931290c08d0a924e2700594e8181263884414781f0f218407c84b18044c90c2c194861127482832,0x1165d9405035160aa426268650618582b530c804923d1c3fd2030e3e800a10157da3422d3081486122655b5d004909113641795b20a22,0x2a4fd02424213a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_90p : ∀ e ∈ g8_90, valid 6 2 e = true := G 6 2 g8_90
abbrev g8_96 : List Entry := [(311368,[0x185858ef5689421699ea0110062ddb1d3081240aa9a8e11420c4082b22030c79084216022c0fa024241e41069b642,0x1109d1848145061414d6281683ba2484c99d3950c484228f4946b4c3941d41a11722281b647a30cd5d8866403ab78ec7a,0x161b901081287a7a]),(409672,[0x8297fd2a34b74a541090a82945006239ccc52216e6b9045137c07c2928a044602803f0ded50080d22118a4b1a821132806,0x122adb7a5214b7ae4584842571890452282442f23f49216066248f24a594006a676122341221cfa71162402144ec5030652,0x24904942]),(442440,[0x31b73ea3906a2246a89d0ea0d822c2118210b616c20a8140453187434451c84eee89a8b064284fd02550bcde284140a,0xa82a8ea1b8fa40e904c880d01c8262251688a18a09942be8e9044589011c5a95d8015421244308404a102,0x208605022483899d40117b9050fc85055fda864228430125fc8e62145a4081f40d42a54a72828a2ac9d430914d1969fa44423ece8c90900812,0xa1c9ff2148962d1099bf90321fdfec3a]),(262728,[0x6151425080055f7b72552510cc4e802007601482408014a18000000c6bc000a5800477d0c000006b6006198001ae0053f0008c60029c0358032eb80004f011d48e0000137800824768a0bd48b9309d11bc000544bef00000021b9bb0000018ce000c63afb000000df805f80c9b1a37000000134ba4c000009603a960000,0xa18080a4528]),(295496,[0x81a6ef2188a14da00a61f3500ab2f833005646a2d62a2251248a52822ba775198a3927504a8c0a,0x40414694ac52509d039ca18b80a89736]),(426568,[0xae6d4290a94125404191c43acd016c5f8b290b4274208a78c14422928420518da1cf1243b4102,0x8a6a210244500c96191a0b28a0a44271320481023228064cf11a3ae720c826a6a988b052dda,0x8cc8240a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_96p : ∀ e ∈ g8_96, valid 6 2 e = true := G 6 2 g8_96
abbrev g8_102 : List Entry := [(266824,[0x1902140aa289240ed9cc5a11026c774c28c7242294511281800407e88304040a9c95205289410059b773413a,0x5022f6a1081542812d2]),(299592,[0x11408a48c279242c9228328b0142a48a6a5484ab2111e34f47418431225710018216cb72eabdec228,0x202248744d11a]),(430664,[0x98a451896df61b424c233982905dc9a442325b4a31946af74e4468400278748e4f2462a4991001df5d1d58122,0x4045c4d0b92424c05241050169a08cc3401294c1014014a258311e04b521981a64854c9154ff8a2402,0x540284632]),(279112,[0x1168be9c60411350a815327f428445bbfe82aa2224431d408eb1c85590e45d02a403090203f5e30a191102057310a22c01973e2,0x547514108d2a69428f442c1042ea150a130544612a829814e4235201df3c39280551350c911280865f56924122,0x2452612]),(311880,[0x113046a15874ac86396892aa1024472152129f48640a80122550415961d003160d4e615a8720192b684324026a720d405517da,0x1104e4e95222f64514140811242046193fdaf79520a4a44098116014889108a05846829cea2a,0x9a0050cb6]),(410184,[0x44b99828349118ce4a002476e19af0974288ac4631201a43cbcc2490a18a12048d0a220c031006c31a0694a,0x231428a9431c5168c64a0106419888a042339254a412541a581a49804468,0x85050402615a16])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_102p : ∀ e ∈ g8_102, valid 6 2 e = true := G 6 2 g8_102
abbrev g8_108 : List Entry := [(442952,[0x2849407509842528a08a7a580134532897b2472c1011cbe500493801aa1a93a155751c9606210a,0x120928729068ed67486340a8c3002291032a13352118082b489a9470a04286310b0691a2182e,0xc48502094125028c210ada52d162568441d08ae5d098ddfe891130548283085fad6a51227020a95082144a,0x2114609d7d8a842418632]),(263752,[0x12a1940374f20d0748661c581ec2478f74481c38e64a6820340a0892221888894a6927951b241a,0xc05ad769b210c30461867a2f70a1048343fbf289140a354854c04080080fd4a881cc53651846c705292cc510e8c912,0xa8240bcfa56]),(296520,[0x1614838205789a644183305064a144c050bff4a50b4a020587b2494a5a1850442405ac366a2536d022c22,0xe8521443409410e3742288506a2bf3ec44883508e868860a10451d2140ad4867c87627140a88ee92011064800e3becc2,0x601475a01284a22]),(362056,[0x24a11848589529a4c88340004e2f5644ec25094ddf63b24449610179bb421228110fb720c2b0d28ef1153289a90a0a,0x8a709bb104285254451435385404184a86b66be040528645850a05688d582218251108811f7de9231f52642,0x4c4932]),(427592,[0x5250d2822491114108d0414ac9305182013afab3010762cefc802633e48cc0410683a9432850a12a41d9fc90a0a,0x11d7a724492444040990c89860210d0848ba9d299432108921a04884590b2822451a428d03889286,0xa4a9242aa8908274098a06ae342945a97860a05c331ec2558949b5684ae2d43a30ae40444640d220854a15a,0x219af48b4985a010b43f5ae]),(267848,[0xa1c50052c6a092200774f30c2c50f4fb89293245435a8208a4bc4041cb0360fdb50aa444a886492e2,0xa8a4062cec9688608b1140d040a1140bf9d4246d482211b57e9a8d81c8012468422c25b498a0ef9f922,0x428514a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_108p : ∀ e ∈ g8_108, valid 6 2 e = true := G 6 2 g8_108
abbrev g8_114 : List Entry := [(300616,[0x18233d3292c25c4f3ec2141329272bca681415b2810cc112a2251120492442a51a02e2fcfee5480c03b47e49582a72,0x128029c92282126108450c891020489002501795f4a4852a1210a048a030e5a32b00a54040165b08242a,0x7d3d298668fd6a]),(366152,[0x266f538941031606f47925453150b15044b07a0700428ead4821101ea0a488585ba349519291494191cf30894a,0xeb86c724020094450225c92986403bc38be214208508a891644481084a22612cc105030c9138,0x50542622652]),(431688,[0x480b70d3ba026f7a0a50860431db413d4346326244a51410a3844c4788a48571b286a542f20dffa8f442280331119c236,0x1a0a02842481488098b1a023a3ea8c30b941565a9641a293f9128822bfa224c0889060a08120e50942,0x42216280a2849060864d132a00d1fa308b088105582448e81858922cb00549e4423088b1d522290618652,0x1604340ca080429d8a90152f4cc23d8d32]),(276040,[0x82111d12a48cc4dd8a470409a0a00ef03b0906146b212215238082ab0a28a98e254018281b89b18a12,0xa11122d291b4a40a01a3046114040ad0a2c5480611252e8432919640660f487308a41050224344cd889220c4a,0x84a921207a02]),(308808,[0x44608140250585161061850024bbae6444445210ad0ddf23c1428364c5e4c411201420a6a0892a8338ea1792a713489011108210a,0x1080214ec3234fba2a2122820c5d2d282842a1ad0a18928520450a5312150c68e40ab2afca904a1418e8,0x140415407e61a]),(374344,[0x8d9d75144824647031ca8634f881bbce95a267a14102a7900ff85a8549a64390869c0907dfbaa420241b48104360a,0xb1ce4a91c022298490652c9f78110b77c7841434a147b2083a820b1291413a10dc7282217ba4430aac832,0xa9850c284e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_114p : ∀ e ∈ g8_114, valid 6 2 e = true := G 6 2 g8_114
abbrev g8_120 : List Entry := [(439880,[0x944652b042a121df40d0e70d22845c9641551321291288c80391419a21147224c44c586cc448c69861432,0xa1b2926e81215226a24238a691020449f4eda562103240d3058e6cb410220730c282a104d5b5498902c4468592a02,0x34355231141080acf920e49208a549311da1ca0a05ba76483b3398a4a7d7d092ae51bc20d88fcc5432912a06c6d62830a1a,0x12c111a2113ef4140b57a16]),(280136,[0x2432f3a1503d1e952108ad1081535a412910281f7601809241208a2802208450ae0404a541e885092a52a472,0xa084a8903a30a8410ad2816dbb0c605777a8c41a7fa008814806f2d2158a42e4f94198a516c42f29a02829308484afd22,0x97932d0850a226a40ea5298ea448428b22c36d4142484912a8af6b6849484450405011409d112846e,0x29efcc21061121408087cad0a]),(312904,[0x14222224084001973b3a0a57a1445024212068c2268129fb089404085608d1a901e396445106b95f9e10c243085a34b0058dd132242a,0x28092c44842683c876117000200820440869305112c50122223b6ee8d0983e90428e4218421343a,0x12751140324a4c37fae8693420c28421087e1d1d084a486143630dc075224bf63d112068210b108300d90422422,0x18402c63e98c082a17eb64a]),(378440,[0x1142c90a2a208927e8c09f7f1f9241a4450a1349a028041d114011280e588064ad4a184028c74192f282208984e,0x114102102521f13bcad4271192461250c42242108c8a5e225e4480dc91191a88a0a440e21a886,0x69fe424a099408b06108112469209535f1407fa54ca0192668a1510027ae8ca0e75a8649459282549408a6450a4be,0x50c521082085803a41a]),(411208,[0x1486561d1020a3983b61434111140250080311529aa4a3218a35c20ec42ccff518204b068520d1fec091dfd1b88941101f284a,0x3424161285542504820e7a84448228089204490e8885b6ea3588a1a440811841d7b860a70c24124b009508a412,0x4a2a6250c504914a28488043d2cab488842941789124c2d49091a8846d3a824a9414412021d42,0x4aa45a81c3da806230c0842]),(443976,[0x2a461281338763995a83ee808151037268bd501b0f5823288211b9248c450aa12a2c1460a30cc1393a548b8502b6,0x8844a84e844a920690a38c410f4a401244884a112928cc79045299356d90a90b0a020155151c76e1056,0x3406890a941328225210c2c160893224861101b145b4114d4c7df51e309225180fbad43144a0dc22824a0a,0x8c2189909114508ac725007d1d608ad49990a602924891110364202288889284891586856,0x8895091e2054301949007ea4305002dbe955510a10a2160329442])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_120p : ∀ e ∈ g8_120, valid 6 2 e = true := G 6 2 g8_120
abbrev g8_126 : List Entry := [(262280,[0xa0c100680f8950ca444520198fd0c204018424800821842c8ca2211b207a11eca5056922fbf4110c1bde11144b360d209406,0x856a908c8c8530dd111282f4babbe489032825d0f449010a72828100431281c70d20c48750188ac531406d0e82504685a86262a,0x4a24112a3a]),(295048,[0x235e750a90c8020900441d1250c880b23cda10c175411810a18903f8bc104158d4b095706761e9b4bc9284900306fe2,0x4ea8c0f61912c6261224e1450401108c821c94d182c5114310891892300644d4121517a453213893d2,0x1119109b6fae]),(327816,[0x6114087a9050aa098d0f88cb442c751619a08e15b1d104643893047a20212a280cb0305d01077d3a5114261c3d2,0x401094234a01831d28a312a4ae8409b58c410cd284062de9692600e15c8d314c02c17a,0x12c1053ae8080a]),(426120,[0x221f1b08a2703488419e88ce3a54426c9322265980c1088420d8f5e9443f2ad791efcd016a913092aeb4660a0984ea084912,0x31611234889100ae0cc84352e419480621230113798921630cd11024440ec945517a8c808390038bf57a9922216,0x914457d3990522111130a251141092111111a40dbfda1690ccd1a028942463246525028028a193a384194607e7b62963663ba,0xe80391d1b764a4a0d305812]),(266376,[0x4179d760d218622045032a03a941828a6446182889998f4a922beeba0420911288c8422e6228112,0x280a67a2222f44a46388433988b1a111217d285432898d9d32251160963da04a90986715c852a16228688c612220248a,0x51206120113f6812]),(299144,[0xcc14af4092842418294290411154881821dc728242284ce828321125140427be4255141090c822,0x2e39ce304e248582285d29e449410240c7a12963adbdd844ca2616a3591697d091bacfe98410c525822b00bc3d108e2,0x44505044a53e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_126p : ∀ e ∈ g8_126, valid 6 2 e = true := G 6 2 g8_126
abbrev g8_132 : List Entry := [(331912,[0x29eea315151520123df7534404903d604a8bb1428243e6a69110665e60d171ce8a95515212f6fc21e8fd082b17d808a04a28a172,0x29c20b03ca02e610a20200c44575094124400851ec28654515cd0ac241a15b3b089acfe9903facf04591d1b429eec00803a73a4a,0xa1184e2dc2b9a0a72]),(430216,[0x9228abc6289044950623aa1694553a846bc28025461006d5d131851158b06a61118ba,0xc142861423184a48c3d5d43a21230244b2aa0a50a40a7cc582747133b1c15cb5068c01428cc872efc08456fc2,0x2556b84b06841ee88982ba02240041094f44111232810950dc80681f89291c88c555019482242c0b1241388c2,0x830fbb1c218582250183fa7083a]),(270472,[0x2422dbd9101054717d0084c2504200ce6361a0b61d738c14bff201503d833028c2430e2e8c06cdf3221f19feecf903389d4349926812,0x220c003a1ec7501491f0e254a0a0688fdd5a8e3d081ee51a4a62bc9420507a6fd72682e5360c5d0c484d600d4fa26,0x18514412507e85a]),(303240,[0x21032bd11504c28378be22e65120419281874430ca8080244181210c6461f7360c08a28092018a8f9042630917161d3caa,0x1446ae0f82c082588fe924391f62198528450402e6ea15583124488809340124625491900635e80410670de50362308210a,0x898374ee81573bc802]),(336008,[0x42cb4ea08b0481a22514802c8e89142003e9e884460d960c98010fddd220d887e683b222828448032b731492458ab30a85b242402,0x421402945834960044216520152d665ac010c9598c130ca8514a950123090a948fd7a062643da6444ed13a,0x2a0172744a5fb6812]),(434312,[0x19c505051361d019205109c228194e6a09f48920808c250d1b6a12828253121050649eb9f65883040881280f20d149df60a,0x221438aa7230ac4942a2292169e49c60a910e0452399b091815b5b2882a7b900a49088c971860903173ea,0x3a09f8e1d88a908892744cd34aa8a581010e4507141223160844068c5b92002544305940400fb4849c8dbd0794eaab062a,0xa0828a282864a092240e5daa6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_132p : ∀ e ∈ g8_132, valid 6 2 e = true := G 6 2 g8_132
abbrev g8_138 : List Entry := [(278664,[0xa05d122996f2551d90e40842308466e85401a89a973173a271156417a4a04b3e228812ca,0x444a8991766df0880b7bc210444926211da79202c7b3ba8267214143ac2009140ca1d79108550a0884b5d10252a129f281a,0x244900a3ad8e9209c202418d90a93cd4cc501fe74014806d3f4a448a456895151414348e982012444492077603404631e,0x1088c41589c2048910b00111002]),(311432,[0x60428ea28420c01e83fa4382c1893d024c0444ac220140a01942401e5390b1d37082644ffd88a0eb1b20410e808a104404e4f66,0x408a23cc44c6ed2a4d04ea0560d60687bf74f22339260aa2ea80acfaf2714450c11239a405506a21861c6a352220180c85776,0x4212844404011400ff3737222243d22147924aa21a04aa40a225162282488906602b3e8812279928285b68401ba748a172,0x8834ffa1242413984e40852]),(344200,[0x2898899247e81b4182884b008bcf9420428323043828f20810228118280ab4df1210904620a18cc57c30a113a,0x33aeb012c02dac74445828a0a6262b26ad98c2da11f5b14b2941408926240cc2c0da08d2a28c861813feb48910c968b1d30e,0xac430d139d980528794033f1a30202c85123a1104cf60924a461a00cc508895807ca00fdb64286f11a509a914100bcfd2a,0xaa5207faecb408091462]),(409736,[0x90b0582984488ad57151b507277a8a2422942683a2109362245e88a2864202089140a84583112844e932,0x109c2bf597310cf26803920f1afa21138aa0820c062488b21e89111186240c4502a0f6be504445430b93d02,0x4203f452ca5e890d24ac1240f62d46aa91498940129632584480a486130d8603968f44266a845ffd089556,0xc23fa3d18a2402cbcc89797a6a]),(442504,[0x14876890094211329108856f2d70823aac82348a29d009805b19911085044493a4442d212892a,0x44ea500c8a08138026adc8b446129606a14708fa22903b2548850486b084e254a5023d690929ec4900922,0x20420d00421e8915cf51844cd3488a27f4d113a4425040191220e9225012432e8b11811547408880977d0d15b363124816,0x9138dbd688423012a902946a22280243f40942080889d65036914a681250292b3a6230a908a924a050a001f51f548c6,0x2a24416cfa8c44902582804a01e4ffd02621223010120552088d12404a5e98a112]),(262792,[0xcf0d82e8c8a2030e39089130ad4100811450ee107183188826c0fa5307a59c8b4a0c014448468d3775022c6a,0x60e7ef413216e636d8410085de520241b31a4a104084a9492444a03509a044cdfa4a9184cd11a1a0108902c951c81647a52,0x2010e8aa162])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_138p : ∀ e ∈ g8_138, valid 6 2 e = true := G 6 2 g8_138
abbrev g8_144 : List Entry := [(295560,[0x44014eaf0c4cdead18041064a28622b3b74e4c02c5691128737e87456839fbb0094343231b15e654c5eaebd12e463402,0xa2e13211851614217213d7ba24ae8a05f0a7ba2086242889040d4ee46592c0208541610454832b7bb506c6bcb1096ad4a,0x2842480a]),(328328,[0x50a8a4ab18111132144fe40960c70a04611849508805312f0101024866ac508d02461047ec268cd3e814af50a12129248408156,0x9238f1d1b24bd20830542814aad4ebab914688461238b3341f6426aded1055c7e2815cfbb22403e8a92e2224802482adf8e442,0x4581e10a2a1a]),(426632,[0x14c95963763d43e08790d5544422b04082c2857d1a1184a2a5818aa008a5a82501ecfbb902488da82802a108828d730822,0x233d3e1014912d122bf5e42230600984f04170418b61a57a2a900f9008f9e4ada504529e414b2145de418830602,0x55045142286aa8841a87c8769df56a20889288a0e44319483200f62d2a4a7a418094a113b48a8942c2a,0x41051ad7aa04616cb962507fa4a]),(266888,[0x823e403f3da6450432375060a401fd3f88a1192314d05217441170d70414010a124a59485711eb63811804883632,0xc18924094a0411a5248358694834fa34ea284a26adb08082d230a09514208908537f444989241aa12c6,0xa4a280a]),(299656,[0x1114e23824402faee45a843210b1b80a7fa65202757f492640db46c1611518e8106855e8494420ac8e2881ee8ba1e4ca686899c844685a,0x84cbddcb1a611a44094b7e44803247b79101b6b4816f7506a4da45d10017874494298c39d6c5045273b250960570b5b15a11412,0x94e115a]),(332424,[0x1183c81481884008f7d1a469408d3e8a41fbdf40542f50120bd24a3549191250e245020a213c28e0a12a2248a0b002,0x4624609c481ed2f60321848e655010d5113824896cbe842b4809ab724a05c22a8822c63c9708a4c8,0x4a8691a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_144p : ∀ e ∈ g8_144, valid 6 2 e = true := G 6 2 g8_144
abbrev g8_150 : List Entry := [(430728,[0x4b02c24224b2a0860a4c0368a285001653b8222508a287324819003b0f949849020830ba3d5b90411416,0x518240fa7d191824404fd9c855348e99584192508a8213a1e8c02011ae1320c8a349ab6010bb63210a20933089f9401080b61006,0x31b644b0288c028b0ca52238694e4c22c10a97fd225835800c83ac49609a4822a9e9e9464046cfe180808110c96,0x30c27501a36d3a549500ac1d42]),(270984,[0x431bee484787dd9301001ffbb1290c21069525a09563c456c8081a50c12b2b422ab0c95448812011b3fc128a,0x900d3dc857df221208f22c40a1dc8ba461d495034773ba1e78e88231b50de5dc3f6b4e8024090fd29428076bff220844ad86e0040690d03200456e6105367ea1a,0x8423289402]),(303752,[0x102e6f20260b008938b3c9cc05a9bc85a88a0c0080c34cc9440838ee10242186415d8601332b982a43a10c286110848c51aae9ee214122,0x220c3a3adf5092a41145461fb443138379d9cf218a2e222ca2886a35240d890c786ff8400fd730688d2f1c041e32c2050cf8,0x126101f80689d72]),(336520,[0x8980ba21c01d79d0b1562c0228f56560d1effc800c1575f4859484658f74f44a0a0a46eec9409404111119195db602,0x9a48108118ea41a484ac2226a748324182a86066727b1490fc0678eaf1356d1102fd0d0255b7b0c081020d3458d300400ea9301056,0x56db2809900899dd12]),(434824,[0x1401d69ca844eca03091b08229062a41022650ea180917e8d11184494261962461d24844902aa3a8d8ee625100853e49802,0x12c0598089a4141942010b32245a24149c50acc6c424ea11540502fcce8285047d507d69406488448062825110850240ba,0x4908ca09253010141988984e90885114412018ef44881d2b2c0c4a1184c320a04603a244095faf2493ad8e8910a121e4b14f6,0xd0b08364b01b23a0620369cd618a02]),(279176,[0x9866090f4458a0c2520480ac7c88a82308c4884a4a52008f7d8a8cf1cb014288b220f932ac286540b7c22708a22,0x1ce3281184325842c01000748889769e8544586465ad01923f500200f0da26492448ca89d4123aede5021100a6ad16a40808a064a2746297652,0xd04a720dabe40110268e47c4449bc2284450344222212509b1b15d431400f27d132c189711a0641229e11144102,0x286075876848206ca18a50e912])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_150p : ∀ e ∈ g8_150, valid 6 2 e = true := G 6 2 g8_150
abbrev g8_156 : List Entry := [(311944,[0x42c0c42044a4912be314186141aa5aa0360b908a039c720848980374e908558ba328995dcfb46041c794101055d5088126b082a,0x74fe465b1449d2426287672fa318beaf4c45088c68228a122b7798e98441877c208222343f20c962357444928a4b03c09a7a,0x8b00481121225488462091cdcb98cd01fe340c21557a10a18272802f2e913816a994012214803087610992850c9014f4ecfe,0x21a9f283069ed15aa8b8ef774c296]),(344712,[0x50409a98d112214253642256908e92844026d5a70907c8e5112115017a570a61840da1aa7b211727cb128910a01e,0x141512f52b0c210a1460bc380935c8b6809ab680704d1888b05466a8f084561091a2ebb70a61602389553202029600164fa856111061c9802,0xb20c4a3b309488864392284f9d5a94a133114021021428493154a908e40768e9a3edd1280f5be84224414044a122,0x54b102671ec94984250962]),(410248,[0x4a84d40807f409418542649d43a508510bd210c7489d21d7e4870c1413c2828021c688d05ccc742a4e483684311a4112,0x80805d1110a092312a00620d421256a8522413218e061d426add05918648500488915308881448105006258910a,0x1021a2643408104224428794b78435082186a1222489543c2fa808944974cadc85420890a2483480392f2d6,0x590e6a980331412944a]),(443016,[0xd0849b03212b0845820845288a2c10424b92900c1024a19bab91e888953392581ca5a401cf501140d0044dd02,0xd35c10121356e90956081d87902e3fe701da5a11290588921d101004450820f21721908ebd032329428aa6d0308a70092523b7d00612d2a,0x1450821686da1545d0110c1d0420fc34c9045059003d1f520307dc8e5424875339084e9850a921c6241a16c4a08eaa2ce1ae6,0x4a788481908220810809cee5e8c23040891ec2c1008417fcba8c4816f7f108440e316052550b528a084911d32a1c236a3084008d5d52,0x474d90450d104040c83eee85a442787b0c49169472c02915e851404c00507323a22]),(263304,[0x22494420958746a90e8fdf048a1805337db24cb0cb3f9c81d0aea40be9981421192581e9bfa32460144456bcc532900d13ac1d140c122001877a26,0x94d08ab18415038027d6c9440ab8f430c4518397c21041328f8a95624a09110b9614240854230030a72,0xd0529411432]),(296072,[0x2210a0a6a44340ca6404250a1071417b09e4952090a0321871c0c42da6481e4feb8894be91d84a7b3a29e9488a15a,0x140901835e1d42524693fc529d66b0a12a28a7a40206a8884c0c005def7662eac2ba905608250a22928f622684a,0xe3fea0c62c1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_156p : ∀ e ∈ g8_156, valid 6 2 e = true := G 6 2 g8_156
abbrev g8_162 : List Entry := [(328840,[0x6245a20a06880ae7a4c28ad1c948085d9b30ac480e47661c2bb689224520bdb3e4a9402c67f074ae90502c2a009078418209002,0xa8106b48105014c11812055a9b05254e873e3382308cbbad2639ec12100aaefb0510ad1028c8491090a1a0cca140141024f3d2,0x2ccba29280117f63a]),(427144,[0xac4a911a291b945082740776424b6d1214a01220dea79012a4250401d91f8b4f111688097791b65587286512612d2,0x332dfc1089a7a8848261410304e250b490a500a46c4a8281089b84120518036e3a122203a44a130850da,0x4a82ca91a1283d08e8286526846efad4425148484549421122a203447489418328e7c8f0c42d46b28252c3288a0639426d220f878e43098652,0x445290a86900ace3632]),(267400,[0x12c48a053121609c89461928286217e1d100497ea5112692a0b2e5ebd931359fd8e3406142620bc21d312400a39a56284822a52,0x8506bea422e8c5185301422418c0bd77cb88c30918188466e3a8a0890c9327a02694804d5f2201d21c80490c5bcc49a,0x1856434d2a0a]),(300168,[0x11692505c4a9488b98e15c202900a2f7748bb3a1a8aa8815e74225d47193a0c00a044ef69902058516099848a7082139df37ba,0x3a0529288909dd361b1e2dc20a888d1866135ba28a443392550b9bd561144307fe2c4934364b451280afbd8c8,0x884d0806096]),(332936,[0x2506dbc34a431ced0e4280821c71727c8517503bb7304802dbf8412e563d2c1894106114c3b6fe4430ff568a394040ad02,0x1a1168d24cd68b4a88137bcd22631204404fff04bbf184930725687ebd6592ead0b424d5038cae918a56c6c9642b8398241b03a14a,0x143ea2426832]),(431240,[0x5082091a2821450a4292805309275494c22254d0347fcf430949dd490b6c3881c203a235035577611108a32,0x11406c14a2012b9d0c6028e6891bbfa00aafd5a4845406b783ebb149b54c45d1faf30c80366f54c4889ab3ca,0x6b39a724286220b91ed4614468daad385086b78e852826185804014c4015e7543010548453048202ef6c8cd48fcf4c488444e2,0x12c2148d11441416a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_162p : ∀ e ∈ g8_162, valid 6 2 e = true := G 6 2 g8_162
abbrev g8_168 : List Entry := [(271496,[0x4f7e03ca7468038bf20d242a50a114b0600828e8684909cafc52644530b0a4502954222503eea8340440d3fda724c2,0x19290500a42986610b50a932d384f99aa16a34611751114959c8804585411d1b6501048c6480425761d8b812,0xcb7021c157d3a]),(304264,[0x20c95d5401f67ba53150ae1af52948216097a10214144c7fc8d4a8405605293a04011d6aaca84602,0x12450a7b4caa50bb08a1392504488a610a0c34a508d04ca252116a56501654041ca1023c5cd114131031b7760912b35c502112,0x462975e6112]),(337032,[0x4a29082346ed22c099828a1857428080828440f62d135088014434a03aaa8844301168fd4120690088950901eb323c8454b12f2,0x2a8f22c7cd03a7f4e92860450b5288403404ea3f284e60c9669026109428020a19c8a08c10a99d886ac710a975e910279d06a412,0x1c8d9163c90a]),(435336,[0x4824a49601c990509324b5d1258480a35745100c37eb130230f5508680d111092199ae42a25305643ab75c9410ad6221b803d40a,0x295b6810948d71de625f5142224508b034b043ecfca42c73504a36cc30da808731017f3eb840faabd0d282d181ee63a180e98505166,0x25395160148281001f6e89a4cc6802fd358112549430520501110402383a720ce8e4041189d880bd71d88498c1b37533157742890684942a,0xa08c73282117a27c1a82222442]),(279688,[0xb03089204430ea0871d09085e69dd0822803188a4492025dea0440338e10e474a3b1285be8e8e160354a312250a085026,0x10275f902408df7a1460b5cb4e44410249290288581a57222b049450088931b3021a74b44502023d6990c128456d8652,0x5d01953cd292f6207a69d014c244b104801bff94368d276a20950b950484ed289221241090401f24b544848148c88c80a,0xa1b9ee84b034502819142]),(312456,[0x10c2110956248c54e4a90261444844a390408c0101977613d50844541e81014566ec54ce3f42a62e2a02,0x1428d1044422696946afde844ca1101368c0742224c4a196141452087b10d4f750477b8d1a5c2802,0x158051476210b9480fa3d052a268109106e4d111831d12a1a90354c508400d8ba2444030a31cac08922,0xc38d442a0134754922017a6d80e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_168p : ∀ e ∈ g8_168, valid 6 2 e = true := G 6 2 g8_168
abbrev g8_174 : List Entry := [(345224,[0x46b35860fc79ad648a74c23429d990ff5509a3807dbd09298e20609492285a2081424da048b014b2083328e102421200b383f14cb79246596,0x129a5132d0c11150142a62117421821099380429e84a92f98920e421437020354104222629b704ab98102c777d22,0x4ac5920c505c924191121dd2d8e74e61589fd203fc94494221a05a040cf1d05324ba846450088904178ede9e,0x51d827a030a0518bb7505250284a]),(410760,[0x118d90b056a14192e48504100a5bd0a5222211a28111400644d33948eb18f164e91bb98e48a1512a4210b24aa02a32,0x98022049a06204d5b4a8b0e4852f42c062207d7348a4083025665081301c47d12682508a2a7030621f48744e,0x4074b9a814250a886392528d4d01bfbc3ac2ac8290c4502e5d12821a0ee461c45141ee3951089a4e224e0c88682a,0x20c041a821203a31a212422]),(443528,[0x2076cf2002130380bb42928a28c72c0124292501114288a1210b7d475c210a00c6edd96d2a0b62f86400b5dd0062468ad4a3a,0x24a4d5b4a978c4dc3ae8af4622548da725026867a54c252d6c929a591d5b110080266f407105390054856a24820890a90871e430883ebdad6,0x24cf0a060292c10201c4f904c81044eac5c6cb03a1121030451e8804a874a212a4a4c416bb91341720393bd929844362784050826ada410491a,0x42357a234014c34c8a089280661231eff21594748072ce44bbc85fb3c8c1d598d868abed110b0e76424b94202374249bcba046f78d40a,0x250830a05084b0b56565024a09d22146880a8bf5ac612c008c305c9205142085a]),(263816,[0x41304244a133d9ad2083a4852820445aebea494624456d61432a8901ce369649ecf42c8891421260fef1d822802,0x49018040101fae465dea029abd8aa8300d82800516695562488e090fe9aa508d880af3a514266be911451ea10a0920492518a8236,0x8bd45018a00bdbea04a0535da644c4e82c3a4a049140d8a27e458c08408c5272ca20428dc12912809a3b19ea42,0x1fdf40404b04a4fdf6030a091022a62]),(296584,[0x2290a8e8f67804a6c2149618802deec3491e110283db05229ab4466295735d0b101ad7ad1222c0a82c0ea2d50880908b06ac229c74a19436,0x1505265260128092299865200e2884844a223cfe855a5485002a9da75082c0a248918f2652,0x309a0c838850d50338f4c228744929123889851288484e78d2a9248449029261409140159f821fa34a52,0x18204128d4c02e67210a6832]),(329352,[0x1416121af3943247c17472514d42355213e083919afe50ad0c54501072e42f20717d98f2132538ab0cd8c24825640573f089547404b5d412,0x1499980c33e8320e106288a04c414282290b37d63b094a0851117888206a812b3a658a73efe9086130816db74283f6f0e642,0x8eb4ea4171383ca98340a2125822a828925a908e8121830a88612bb0c8b07265220b60344a41521712d128612,0x258027ab61a681a2c00d32fca2463daecc6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_174p : ∀ e ∈ g8_174, valid 6 2 e = true := G 6 2 g8_174
abbrev g8_180 : List Entry := [(362120,[0x111c36a40279bc8123876d8af947b0e3a5120314f902c94df4509911316004423e15a0523085f3bd0d014602f97a10a1d799b469091a,0x2a3942a4820c601073d0584305410102525134c880a0c38da00fe2510aec842f1013c763a428f75c6e8ba72,0xa452500c30972f1845695060c6be9012bfdf301fe285605251f4d1262c140a90525d4841d09518310a089011e97431321e,0x13081f39ae48975b5c49122]),(427656,[0x80e75b39a51589460888a80672d02b040560ea80d30410a732e2e2f024f32802204a4e4448112448839687630d1ad40a028a14725f48a4493a,0xa48a521120a67fd249d8c410d1008c6d021830c04904155023f565080c2642041491182a8688884a8109c735d00210a,0x2220222807347fb164811c0d82e614984a870af910a118a18ee8844981533908209f3294c073abb152d490c9432,0x7a5644874e100989a06240cde10240460a2d284a23a822179288b8145a2fce7422a0a50c012e04c914195f287205184da832727fa601a,0x50fd11b8890cc6b26ac8450120202888590a73d6045002feb4e9433850e6]),(267912,[0x862a8e928823a8401347d28c13897082044e61016acd51513c48a0ca450c9391d0d841841112484586,0x504048501444c00496a92081209f7b1948054cd32418763b0a0a13265fc88ca251d0098fa54a2454bba03c82e02933de498912a,0x250644584a9163e1e8d24a291042a08440409d4425044912910449d140102a479abd882abaa477b4f3750c141025c08ea,0x55095309230040ff905112]),(300680,[0x28393dd00200b57a054450429e88a05034a03ad351ca0c12a2327b18912501b9df02ab51b475a21023204a2a,0x2a9143a53c206d6084282a2a624012aec301c37cc3323bf17b48e1914568a02a08514644f835082027b35a81fe1eb0609a1eca,0x444fc19aa114a52284501c13085a85cb74c5163129428971e814422182503c2ea5ca09550592a2082280ca2fa715796,0x432d194109968c102c3749b11416]),(333448,[0x516a8a90492d86a8104080fd1220898c99d1d02484915211212438944220b9a748129b300a027df9444814156,0x8cf5170549062561112463432623447ff84255221101c8b84052c12a91a2e50244297434853ab500caa1222c02,0x902849ac208a99052748408a2415a14e7a828025c820208057cf623214489085ac7fcae4041d0c3a1bcf500a621132f48b0460a,0x25042cfeb110470a510e]),(366216,[0x45a308c463bdcc00dd5ed90225be3c573d417880fc43f128c2d4a8882348a092a32042180118744f8d34e283900cc9cc62,0x1120d495071ece202bc6a28a0920918504cc94de80a4220d84a44a46620849e92f104306a38419bfeab220858864ad42224483862a28082a,0x5521cc1c9de90e49458a00ebce952619ca80028b3e180ff10217ecc30cd6904eade82d5012232cbaa463bf321025040434e48501b40fe,0x20fbae438dd5d14345288484a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_180p : ∀ e ∈ g8_180, valid 6 2 e = true := G 6 2 g8_180
abbrev g8_186 : List Entry := [(431752,[0x21611bf2893da056a418512ab048f0bb04c64352218225861b25a5136a0d11f7d5085182683a11d0024c2911115a,0x84017275145864202057231828224e3c61282a41ef17a51c2f2534e9066832831100212954748d450f33160191f3a020a212bfa876,0x280821208521d21a142a5e140b522a64408c033db982214008cba0648d0b6f4c496308611528a13251c30a01228018a1a,0x12d13a168ec3a8a529c90b54d9050820892121151124258292800907a749600e8608282938341c96a444c90c172,0x6141b2140a410e2891ae9400c24631608c50a1338a92a]),(272008,[0x48073b3e45749ec7745048a891870a88b01112309a86d00fb763084448ac7348244460e8d9726242a,0x82e6a12127ad90c940040a87742c2824088c3d22a1147e514013b3452a1112a65147641051499a45112288204c17ca,0x462121110426b4448a91870a11113252944a988a428850448364850ba4464245afc446228c2,0x2891ea29888094ddc576db086a]),(304776,[0x12e406d66d02545010b42f92a104330662301112d848842ac24898233e51094a19d69250162086be1106081152,0x335281624a305040c392e60c2102963428a30a8c94c524a1b44402443e42225c91a1446320e1822a450b0251fe2,0x2cffd20851cd44250c9482501d1aac004027db52d45873e7fb1d114a4b05834a08992c977ef081b1110639faf2569308c81a,0x88502042163a04a12]),(337544,[0x10d0d104016bda24ce307fd3d22201c73c44a2b29030b40246c74a8b5df906885fb5e4790273fd3142261c12a6065de8e891d98b6,0x27f68a990a40a5642042274294c40c241356f6208cb2300d40070f784a86d04506a28390c1a445d2a1158e7452d12,0x4020420588d7228325294c4bef0489c58179111a600e7da1482542108851ea47064310827031c850463a,0x508ac497a428e474104210a]),(370312,[0xb8806f0df50a6fa6444920df28904d24e22da9c820450049436bbd29600ff33d222741b44404276a0d3000573d96f4b0652175796,0x557e8871dd102a8440490cdf7d19a0848498547691842c346266b0993e031081e5ca7a79252c23204c6341110321881d22c10183ee4ae,0xc6fd08a82910e6ce882102934213056632407fa9194089038c03fee8a00942a8c1618a0803f5c206855974327522114d69123e,0x1045358bf71a673194080a]),(435848,[0x1145221492060b5222bdd2061a00885041835c807128c5046cc1c07e10224aa85c9976e44a281020e4a412,0x14099bd108c254494ac51488e80140cbe689d56142350857e40a493a1a4900461d808468a582bebac152401107a3082152474ea20f67d12896,0x11a85f94212a885c0ce265a52928021e3a090405082145925a85026844ca3c81a6a114a0a0cb08283a,0x42c3421428087626a020850ac48232c6410560a95d88924a14b0220419128a212258ecf482d8cf48820a8c1301462a,0xa0631122c18a63118b082281640108342d285427db2861144a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_186p : ∀ e ∈ g8_186, valid 6 2 e = true := G 6 2 g8_186
abbrev g8_192 : List Entry := [(276104,[0x120479eb0108b0504894610708c42550620208c608a40238285450449a305050c8101148798ec91409214a84e201ad395a,0x1158014021e91472e95d44d0052510416dae84844928244d3900b0cd40a3090688a13b1113268ca0402a2828ccbd02,0x25e4a722c4e942882098ff88251fdf491622603252714288889309611541861b281d577a1894e5222102,0x1403796a561023b84110a0a1a8805c4d02]),(308872,[0x9283404460b0fb3b1060c3a488f6bf4294445159679149e490216041149508830a10a986284b989201422,0xc06f1fc1699567d2c51be8d12bb10a1998210140a2324922441016010c2408c810413d46b3144204d27a06,0x1850048d5086808448574c102496a212845c51454a065d3b0891b8a74d487fbfd4688023a6a112c596c20842911544484de,0x150851009d7ec4a820228e388b832]),(341640,[0x143282aaec969428e6951050c64841806cf608008adb0511226751091249a5049bba64831224aa0da0fa8eb9786,0x51ad114165420560581014c5012b24102e48010f0dd0c41a23d8248116ee88480420648809dd6083bb7a0d250443ecf612,0xa39a881414b1161008ea429038dd940c531d0a28120426032a50054554042a7d8c1634d92a852cc2708912a0812a32,0x528189da20465c5a4111422]),(374408,[0x23af90893087a3e845000a70fa7c8502d51434446224ec90086d7466acce8188a398454126de4d0508e872,0x10100509540842e9241df2812a028f7315a12b68d84280124906d60843826889f202f3e8d204e0a460f26d40245a9c3dfa62,0x2b8c848f5282220c18ca824d5e4495d501fe48941d63908522b681046820e9250890a72210a0b062b88c28a2441189e1e,0x24892e1881002838f0bce]),(439944,[0x1289c28453d20e27cb0d0d79d604c88ac2129423050b1c8be811094043f6c54a08d20b0cd5a4d1e72258b19ee,0x5e744a0cd350e90419fd80286b282bf8b4e340194baf89297681aa410915d4334c48a1120611508898ee9948ce450206,0x41567d1481ec7a744801bffb9102430727902a2364a409111a540c306a49524514c1023148a006526c4492b30118b74456896,0x181418aa12418e7c82a719f4a2a641c60a0892420c111b0e0cea28851a446801583081a4a8880941a5465203d13d42,0x144410148b846222801d9ce80218e901c4f65082290aa1172672]),(280200,[0xb002ccbd259a1ad242615a22484297312e30800c410044444a24897b087204090354f61aa24284259da2148921d31907436,0xa921bd7d319a1040b84a5e182d20540d2084c8b94f46629148c3ee63397228112154151268120818650634485041ff4f4c485876,0x1084e005c6d43a248a4c3112825019948c10a1442647aa5a11ed574052312904223a08910a602a5e84808d5d42,0x445113b23c8112d5ca08a0b29a84454c5254c6efa90100225b4ecb046558446dbc204682a1249441282a21461122,0x5681482ba5a84900985d38080a114509c7a446285161503500930ce83a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_192p : ∀ e ∈ g8_192, valid 6 2 e = true := G 6 2 g8_192
abbrev g8_198 : List Entry := [(312968,[0xa5c492828428721d676a293139b40910501408111343094249007e1a2217758f481028920e5dac44213105e7e80c22a0042cd1155fa56,0x202c87ad45527843988c1501e1765a4a8933948224511a0919c918a90408942c6223134cfb80b65b258a12131eb61442,0x140c1452c12230a3905cdd8a4890450a1b2a7bd1421474482941081116985aa81055d58c1322541586816,0x1088228ce140986405f274263c69c8608805866b5180dbfc2002b5428754a9280812448c550528241890210a481244482d51d02,0x40aeda84145aa085aa44968f4825805173fc20070a0a260f50086f9d422]),(345736,[0x428028864cc6855042c0229e720140533d3a112f1063bd3a184946444ca984441b26f404859abf634405e2ba2454a30ab409282c48027e764a,0x22173ab12c240258040882149200a1802616a9202264d84ce0959264217db2512479482512c9d7152d11456402,0x84a22462a4b8943512a1b181784d8620560fe429198aa32454e9c8b263208583af7fe8c80355b44c90672418c394222201127d02,0x1242265a10586ba69604509d9409e5b464c2804a26091000fd874900571b9164c2d882b11c8466140241347502a21021038c9b0c92a,0x230c70232149500213a180400a4698491e900a8bab440af3f2812]),(378504,[0x514c7249c301fe4406a87a4642429014d41241184402892c225420c2a015d1d7a3fbd470921421012587ec7096780ff2862a6842,0x24a4040c895d3920e5f6944248443048c8098598f101fe984b08912541284289205608a8e916615a54dbbba64a,0x54812866a0c011b74832f9a3740f341c21024cd0414043d9348c71c07f88924020651ab48a98c5574d41240b50f20430aac0a,0x9019d6c8b82023997a44b003fd144e9ac2823beb508214292120b1d7f22581010a34a2944228550c44ea9ca0900d2554366707255c701fe205e7d7a5006d7fa56,0x910506222dde9292ec1650a0a2522287641615924248204a5050283052]),(411272,[0x857e5a43190a42f7688d02896220898ec710307a40a20f50228648ebf7208ca40a115c5050e10a088440ca61922,0x9342c8b1b0c20c921405a0c86624868a077682a5622ca0420bceb4aa4211a44985cc0b5ad40a8a06001004c28014112a,0x1401393a0280842680092fd0920452342c4b04aa720de5a21431142439cc9a80489cfb2550214c27d1a928640c5641d83f80850ee,0x9e76501504d4ec0a490120d13a446170829cb5c714f68212405e5e462a096b945ebc3b092a2cb58ed5b0b0c107ba856,0x24a33d1160437f434a508890242141524067a762291111132228028256]),(444040,[0x20905e50f10ad680408880b03788c4a5a21522080534fa2a409f0b46c612aa3a02d20a1d4c949423908d044458942,0x10418c2b44149d5c822892a9408425f0e9d24a4496e85d0a7cf454a294a448454b18442882975a284084a90e84108b012f2fd086,0x2a2b0610c04c10991dd3d62488089615117a41356ca0aa403933e91c7411c955a7020454c2fad646ea856ac2083aa44e,0x143010611df902080900a50c8c1bb0f516040922d2929a9c32d3a500542e42125114081d489a11c7d2a6129082046f110b57350e,0x2c1092cfdf5692856865322836a8504a8916143dd3e2dec20288e62984a1d115350812a285f60a45ce,0x11041097a22a49208e72a6952b123088506ded10c20460a184f7c212e3fcdc9998900c5a913a7c5a84c2314142,0xa86a25a918108022632])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g8_198p : ∀ e ∈ g8_198, valid 6 2 e = true := G 6 2 g8_198
def rows8 := (((((g8_0 ++ g8_6) ++ (g8_12 ++ g8_18)) ++ ((g8_24 ++ g8_30) ++ (g8_36 ++ g8_42))) ++ (((g8_48 ++ g8_54) ++ (g8_60 ++ g8_66)) ++ ((g8_72 ++ g8_78) ++ (g8_84 ++ (g8_90 ++ g8_96))))) ++ ((((g8_102 ++ g8_108) ++ (g8_114 ++ g8_120)) ++ ((g8_126 ++ g8_132) ++ (g8_138 ++ g8_144))) ++ (((g8_150 ++ g8_156) ++ (g8_162 ++ g8_168)) ++ ((g8_174 ++ g8_180) ++ (g8_186 ++ (g8_192 ++ g8_198))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover8 (n : Nat) (hp : IsTerm n) (hl : (Nat.digits 10 n).length = 15) : n ∈ answers :=
  prefixCoverage (j := 7) (cut := 6) (depth := 2) (width := 8) (by decide) rows8 (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g8_0p g8_6p) (goodAppend g8_12p g8_18p)) (goodAppend (goodAppend g8_24p g8_30p) (goodAppend g8_36p g8_42p))) (goodAppend (goodAppend (goodAppend g8_48p g8_54p) (goodAppend g8_60p g8_66p)) (goodAppend (goodAppend g8_72p g8_78p) (goodAppend g8_84p (goodAppend g8_90p g8_96p))))) (goodAppend (goodAppend (goodAppend (goodAppend g8_102p g8_108p) (goodAppend g8_114p g8_120p)) (goodAppend (goodAppend g8_126p g8_132p) (goodAppend g8_138p g8_144p))) (goodAppend (goodAppend (goodAppend g8_150p g8_156p) (goodAppend g8_162p g8_168p)) (goodAppend (goodAppend g8_174p g8_180p) (goodAppend g8_186p (goodAppend g8_192p g8_198p)))))) hp hl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem exactCount : Set.ncard {p : Nat | IsTerm p ∧ p < 100^8} = 19 := by
  have bound : answers.all (fun n => n < 100^8) = true := by rfl
  have eq : {p : Nat | IsTerm p ∧ p < 100^8} = (↑answers.toFinset : Set Nat) := by
    ext p
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset]
    constructor
    · rintro ⟨hp,b⟩
      have hl : (Nat.digits 10 p).length ≤ 16 := (Nat.digits_length_le_iff (by decide : 1<10) p).mpr b
      rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | ⟨j,hj⟩
      · have d := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp.2.1) ev
        rcases hp.1.eq_one_or_self_of_dvd _ d with e | e
        · omega
        · exact List.mem_cons.mpr (Or.inl e.symm)
      · have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
        rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact cover1 p hp (by omega)
        · exact cover2 p hp (by omega)
        · exact cover3 p hp (by omega)
        · exact cover4 p hp (by omega)
        · exact cover5 p hp (by omega)
        · exact cover6 p hp (by omega)
        · exact cover7 p hp (by omega)
        · exact cover8 p hp (by omega)
    · exact fun h => ⟨realTerms p h,by simpa using List.all_eq_true.mp bound p h⟩
  have sorted : answers.IsChain (· < ·) := by decide
  have nd := (List.isChain_iff_pairwise.mp sorted).imp (fun h => Nat.ne_of_lt h)
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl
end CryptPrime.Packet
theorem OMA.solution : OMA.R_oeis_a376118_R1_H1_R1.H1 := CryptPrime.Packet.exactCount
