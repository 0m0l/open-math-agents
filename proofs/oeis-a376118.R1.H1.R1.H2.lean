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

namespace CryptPrime.Packet
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaddbdad4850eaac2ca264bf99ded3e1f07919ac9,[947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049]),(0x34bdb81c9a618e97c634cf3298c92e15d0dbd13cd,[1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163]),(0x11eadbd28c0aa64b30024b6d82889261887b60ee13,[1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283]),(0x4adc9d61b8759cd772d11059cf0d127e2f5bf610cd,[1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423]),(0x135c91b11dad8d198a4459034a89799f3186bfb6709,[1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511]),(0x3d4c5c7929fe1bc74c6b974c4392344a87fb3c33261,[1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619]),(0xb88f53cac99cd9c1b47d6de0ac73cbd74b3638412b1,[1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747]),(0x265d2889c353c2ea867cc34002855d849f568ed9485f,[1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877]),(0x7373a2aebc3d8f8a49459a17b83007350c4df6532dc9,[1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003])]
def mode : Nat → Bool := fun k : Nat => k ≤ 3
def yes (x : Nat × Nat) := lowerCheck trial x.1 x.2
def l0 : List (Nat × Nat) := [(10000010101000001,0x5db000f9fe0000d5801cf0055c004d5b000018e0003c0249eb00002a101),(10110010001001101,0x6a0c00047002ba29c000009f70002281),(10111000000011101,0x2f6005e52dac000001b9801d6012c0228901),(11010001010001011,0x7059c000016d2fdc0000006f8029160000b80b601140c390163b601)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l0p : ∀ x ∈ l0, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l4 : List (Nat × Nat) := [(11111141414111111,0x18b0062a75ac0000004580059f8530000009602681592b70819),(11114111411141111,0x84ba6980000038e00e9373600000110013c7a19),(11114144144141111,0x3d4d7e000002f780013c020fa4d80000025803f80b3d60004804d79e419),(11114444444441111,0x4e70005253700000a5e0008e0077000cc029de13f8000000800e85ba19)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l4p : ∀ x ∈ l4, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l8 : List (Nat × Nat) := [(11131333333313111,0x1833000c7012c04a580d8a11),(11141441414414111,0x33700114f00095c009b1ac0000018025c02f18005bf0008b009e0137050c000001412419),(11144144144144111,0x25708f3c0000001bf721c000000d8015ac001e5843000007180d3980028c00d58004aa19),(11171717171717111,0x8e16ffc0000007ef7360000003b0011128a31)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l8p : ∀ x ∈ l8, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l12 : List (Nat × Nat) := [(11551155555115511,0x2580217002b300189800eb8037f35e0000049c0147879721421),(11616611611661611,0x61801a4a23800000e43af0000178c00bff001307af800002580a2a903719dea9),(11818818881881811,0xabe436000000380967000008f9bc00000080c00566003180fe00947e5004f3bbb9),(11911199199111911,0x316f8000027800fe0223001794ddc000001c01cfb4980841)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l12p : ∀ x ∈ l12, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l16 : List (Nat × Nat) := [(13111133133111131,0x15e00e3600196003b0030980037c063004c70003580608e2c014ff91),(13113311311331131,0x1f7ae00007f000a8da4300000001700e3802580d2f13b000000347001fc05800810d11),(13331131313113331,0x2f01633c00088e0024e73b8000000b53cf30000000b85db000003b00211e4b7800a32f611),(14141411111414141,0x80c00469de0000024c180000a48c00052dddc799)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l16p : ∀ x ∈ l16, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l20 : List (Nat × Nat) := [(15155151515155151,0x6ce0023a499f00000010ace00029c06f00000025b7000032cc005a598000830039b1e00001008d3b21421),(15551511111515551,0x2b01cd972e0000037c01a67f8000072e001d801cc00480da0f421),(15555111511155551,0x7c00ef3b5d80000053c45a300000037c048c014b007f019c07acaa18000002403b5a6d421),(16116666166661161,0x69e0003b8012c44530000005ac87000027806f00b4f4e0000630188c0028498a29)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l20p : ∀ x ∈ l20, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l24 : List (Nat × Nat) := [(16661666666616661,0x24b0014e023bab800000f00157860000617dbb000001f6e22c00000238046c000b8002580003c0028d67800005ce006a3000adf5801883629),(16666661116666661,0x2b80598012f8013c013f0009a050a9),(16666661616666661,0x670f3fc0000030600cf005b8006c02e3001cc012ea5cc000001598007ac014e00b4daf5f000000029429),(16666666666666661,0x3f8053f0006700167d07c000001b3980037c00bc5eaf000000336f0b0000037c018600a2429)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l24p : ∀ x ∈ l24, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l28 : List (Nat × Nat) := [(19191191119119191,0x1bc01f4c0067a788c000000f60093800e7a0c00002a41),(19911119191111991,0x353003dc00c4987000001780410c0007b00495cd380000058ef0000c14182841),(19919191919191991,0x184c009ebb62c000001fc05b806f80b6f00077d9c000096012e9b00001584400051b32841),(31131133333113113,0x28600cf80447000cbb7c00001e17800052c014e00bc03f8003ec1b0000009700f93ca3000000670028c0094151)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l28p : ∀ x ∈ l28, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l32 : List (Nat × Nat) := [(31133111111133113,0x25c00c7052b3000000058d2ae0000096069b800fd805108002ea7d51),(31311131113111313,0x1e0057b700019c057eceb80000018060003580bf009e0258051803580a780000081adbd51),(31313331113331313,0x2ebc0003ecb0000316b0000b62700005701fe52c00002c8876000003b00850fe8251),(32232322322323223,0x3cf801c6d87800002858013c0a0f3800028c008a18001be00890259)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l32p : ∀ x ∈ l32, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l36 : List (Nat × Nat) := [(33113133133131133,0x119313c00000900f18000073b003af30004a15b0000194c0029380028bb9c8bd1),(33222223332222233,0x37300098051800df02700000026b0005ef000cb001ab60004269f259),(33338338883383333,0x1b580004c04f32df000003e3001d28330000028fc004b006e0135802000ad3e405),(33443444344434433,0x955e9c000000cbc0007c001a800c00000ec3640c000000e780704b180000c4e2570000002d801fa00c0000089700008261)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l36p : ∀ x ∈ l36, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l40 : List (Nat × Nat) := [(34443343334334443,0x7c8e00037ab700001c74f8000020ee9e0000069807ce0041600bf01fc076d7b000010920ee1),(34443434343434443,0x678027520bc000003664eb0000079c02d8059eb118000001f99800134dfdd8000000a970003dc011bf00067c011718001be02ae1),(37773377777337773,0x40600fe0155ee95800000081f3230000012c04b502f0000007b1c00090220314e5bf9),(71117177177171117,0x23e78000bb9f0001be001bec59800000153dc000338046c0258044c50153d9df35)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l40p : ∀ x ∈ l40, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l44 : List (Nat × Nat) := [(71117777777771117,0x3dc009f0001c030ac001d2ed9c0000051c0100257f35),(71771711111717717,0x5aee8b0000000d960011f780004f8d0b0000007c30015c946000026f30007aa32ec0000012470000803433735),(72277277777277227,0x7d2c0003c7600029c002e00c000014df80006f001260074af000087dad38000000a119f00000937c0002c8e60c545),(72772777277727727,0x110c001a2460000399f800069805d8b00012c016c006f00b1805ef00085f64245)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l44p : ∀ x ∈ l44, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l48 : List (Nat × Nat) := [(73737773737773737,0x8e000830004b005d8b00000e00430e00000ab3800004029bfa55),(74444747774744447,0x5600cd800e30e6f60000001f278001c304700000ec8c000e16acfc0000008f01a18013b3e0000a125499d0465),(77117171117171177,0x24560007c3cc00003360027801b960005f80995c0012c01dc00a2003c877235),(77474477777447477,0x248f00005de00394c003380f7e28f000000a6af800006600d004f7e465)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l48p : ∀ x ∈ l48, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l52 : List (Nat × Nat) := [(77711117771111777,0x15299e6000000971b000073c0019b0e00000fe015ea600011e022870006dc1600002235),(77722277777222777,0xc3008f00f24580003cec600006700078008500c91c3a45),(77727227772272777,0xf8f5c000140e7800027b3600013c047004058001e560008ff3b600000153219b800fe57a45),(77877887778877877,0x18fc007cf162c000000d600a1c00305781800000378011000368f95)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l52p : ∀ x ∈ l52, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l56 : List (Nat × Nat) := [(77878788888787877,0x18c0f8e466000006e600a760003c01ac03dbcf800005118004b02770021195),(78777777877777787,0x2b81be02cbb8c000048c0248f5c00004b0060400637dd95),(78788778787788787,0x4e97ae0000004c00b2149e00000050b000767aa918000000200631f95),(91199119991199119,0xa160c00005f80a701425c0008b00d602455ce00001bc3addc0000007d3029c000001f46001ee00014516000002864123b574c5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l56p : ∀ x ∈ l56, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l60 : List (Nat × Nat) := [(94999944444999949,0x6f629f000000028ef9ad80000002d80b601fa358000041e000129ec00005042000cdfff5),(95559559595595559,0x1cf00c6057019f800d771960000018770c600000022b000cb0188b907000147b40d),(98889999899998889,0x2df00030b0009e034c063411b800000c60143401d907346d),(98898988888989889,0x7f8039f002b805f8300001a580001e0be000007e18000806a83000483e86d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l60p : ∀ x ∈ l60, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l64 : List (Nat × Nat) := [(98898999899989889,0x12f8001300a3003b5c3000016931e000015e09318000000bfb0c0000265c5f8000000cc94d80000096028802acf46d),(98989888988898989,0xebb6000204db760000003b00ef803608c69b000000019c9600001323d80000184006e7fa6d),(99222929992922299,0xce013da42e000000877c000a59380004c78005b00cf803d9073000005ce0055e000892c0494e9d5),(99292222922229299,0xff33758000001ec019c004f003bc9d17c0000002380c606380044c0017ce000e600047f3800002902923800000088a85982adfd5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l64p : ∀ x ∈ l64, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l68 : List (Nat × Nat) := [(99449949494994499,0x307c000b811700000c70167ec00035c9c000168f000960158003130000fe0124042358ff5),(99599955555999599,0x7bc031c065802f002d8003b00671800af804b030601fb009ac00938013017dfee80d),(99799779797799799,0x310c003f801dad80001bc025804b00eb801120006a5b44d),(99988888888888999,0x6a41278000005f80399bfa8c000000129c007f804f034e01dda5800019c005f31800008846d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l68p : ∀ x ∈ l68, yes x = true := List.all_eq_true.mp (by decide +kernel)
def l72 : List (Nat × Nat) := [(99998899899889999,0x71b00026600b07000430c000773f80000ca7858000012c007db00012d0c000280041f6d86d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem l72p : ∀ x ∈ l72, yes x = true := List.all_eq_true.mp (by decide +kernel)
def lowerRows := ((((l0 ++ l4) ++ (l8 ++ l12)) ++ ((l16 ++ l20) ++ (l24 ++ (l28 ++ l32)))) ++ (((l36 ++ l40) ++ (l44 ++ (l48 ++ l52))) ++ ((l56 ++ l60) ++ (l64 ++ (l68 ++ l72)))))
theorem lowerGood : ∀ x ∈ lowerRows, yes x = true := (goodAppend (goodAppend (goodAppend (goodAppend l0p l4p) (goodAppend l8p l12p)) (goodAppend (goodAppend l16p l20p) (goodAppend l24p (goodAppend l28p l32p)))) (goodAppend (goodAppend (goodAppend l36p l40p) (goodAppend l44p (goodAppend l48p l52p))) (goodAppend (goodAppend l56p l60p) (goodAppend l64p (goodAppend l68p l72p)))))
def answers := lowerRows.map Prod.fst
theorem realTerms (p : Nat) (hp : p ∈ answers) : IsTerm p := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact lowerCheck_sound (lowerGood x hx)
def valid := selectGroup trial answers mode 7 2 8
theorem G (xs : List Entry) (h : xs.all valid = true := by
  simp only [List.all_cons,List.all_nil,valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, valid e = true := List.all_eq_true.mp h
abbrev g0 : List Entry := [(2097152,[0x42e83640002b66a284401b1f6e0113eb9589268b43400070ed43a46404ac0000005600730066f0023c006139600000830010074a320850282437ce55c00000]),(3670016,[0x970fc84e088586c1601343917084b0002a664747fa008efa82941395c9422201c8bf4f31402115feaa34087102250ae62c018a9d6b00000011600167e14c0000025809a0564adc20651010363ab48a7553001919fd2,0x48a71fc829ac82a0093baf662]),(2260992,[0x900b2bbf228409bbead24c41019d200920a3942200c1ac206ca144b48d033fd08c115997512a112284114132201b37d01011288427a99a8348921ddfa608e2,0x4850950858c7d128c6]),(3571712,[0x50100368ea8c3019024afd0000e66ff7402c73642a71ed2285650a0732760001817087a4450688941412796501490002c13a73c4001e0d72011403f5ea0800bb7cc1910b25bb840c0a0941a,0x44c011412]),(3833856,[0x480ec16c82808e6bc430818c102055fb34aa14143a11521481b066c462537501bf4bcd013190c450504a85088404d76453456df9214914bf301eac2098003487635c42186a3c8fd864403021ba02,0x2fd64114328400cf44e442]),(2113536,[0x12a29604066a97a044400663d58605b6784140011506a2144001039c8e2a2429120dac00026027996f800001f1800e941980000147e00258037009ac01000569f202a0001835d3c8888216a802e76dc4a94013b364511a12e9a6000000e3803a4dcd80000044004f1e8651000044435029208201b1d67d2,0x22139986e9af74a6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g0p : ∀ e ∈ g0, valid e = true := G g0
abbrev g6 : List Entry := [(3162112,[0x16374504310165ee8e01a40593f2924423b09089822535dc1180022bc780001c60156be3e0000005c60001ce00160170000f860005bb00019c01ea6bf0000017bc0009e0107d26c0000012c01fc059eb00024026bcf20cb80b04ec2148e4a02a332e824eef24428f0001dc00aec00035d660000031a26d9800000047b00168f00022e000d3000,0x82849709420126aff4e6]),(3686400,[0xc84eb16c8672a128a9202cd16001105d0945414305064044de820690820ee6dfb0021003fa6434012982023d78d47a45088d34122602716ae4014489643113c00555e84a02fdb9409a202165fa12a003293a02,0x2005afefa0c45b6790a]),(2244608,[0x4200650be832006f14d402302e02c00826b91498083a04121019b2b6a3c2281751c7a2a1529b409910951911b1c03a13a090295e101450448ae80b071b00026600b07000430c000773f80000ca7858000012c007db00012d0c000280041f6d86d20017ffb2445486,0x2d8066d5c3404210a]),(3293184,[0x267320ca232c0ec34b6b44013df50aa07a86c525a0c003c71a8142738002929b8000052f00047003b80066014ef09fc000000400742dd0cab4313114c0f6113a42400c4669da44ac480242afa8c881973a19240042cd422,0x567f9122004c7fa0a]),(3817472,[0x1440689d2860a00eebba2311469013b9c8904d4094f2ca0290a880026cba834100a93d4148030fb8204a82240162b44201127ca39c8a004610241b33f00045ed408864cbe087a2080cabfa263900178788a0a,0x140dabea0c60046d7583a]),(2277376,[0x55138001a7b51a44408b47a6b242cff0ca12a2866a0408c001ddf5ea62221432407b77e87543c10f214a6a9013d05224c5d0520ad24305e5a0d85e8d414b341860911dfd8a42,0x4fcf00bb990cd6490a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6p : ∀ e ∈ g6, valid e = true := G g6
abbrev g12 : List Entry := [(3325952,[0x2a000a3db04932208d1468dcb63f01136e181422801973a4a41e2fda1412850a2e000b29a8544098fe98e70d42228486246c62009fdd850c0e14ec66221007b947a852416a282620aa0d2a,0x4012521905e8550ad462]),(3588096,[0x8228929a20c9af10014d418411885f762ca38e5ea821ea390a234869a1370a8b60300a8e3a00938d540107f92086532019779049c021a5abbca02a4307ea6c51c99ca0904081589f5c424d5e82e,0x12069d9b6082000270fa22]),(3850240,[]),(2098688,[0x457e8da801369d35220bcedf53ca0206b185d0125da5c200f40c00b65ca25c8fde80038e5d411502008f16b03548801f6bc905054f16000ad990cc4a61423900fcc3a14332089ef800298e10218065db90a9242708463c98d0a,0x2200857e50b141c7a]),(2885120,[0x2bc60298e00092ba022808d751d012140dca06a2002064f50ce6200510d40082b57e912200482cf51d444c8422862411a2ea111298ea851286dbd8248943483af560020fa74258262,0x138c2a50105c863a]),(3671552,[0x468d8d19c308169027905450a0a915210424bca184890a7d3bd14a44741749108fc36215114c001890d206d24c84421c214042fbd02c50254a444448d6,0x118001003d289144a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g12p : ∀ e ∈ g12, valid e = true := G g12
abbrev g18 : List Entry := [(2196992,[0x11180ba88ba43501d676a9284843ba6350612a090f3660a13d61e84c84a7016b2e250451b51c2dff8000000fdee6c000000760022251462940a1e2180008e9f21dd463e8bda84cab6a8bfc74cb4010e3612,0xa12d08484b323632]),(2983424,[0x104584b2fc24a700659d451001615c5024a22800a806c65833000c7012c04a580d8a114458184624f014dfe48880aeda8552844b004aafc20ae33700114f00095c009b1ac0000018025c02f18005bf0008b009e0137050c000001412419f8f5c000140e7800027b3600013c047004058001e560008ff3b600000153219b800fe57a45,0x20f02be43528059ff2832]),(3769856,[0x8002c73a13101026422007926a01225404509010bbb00255318943511205485e3214232406e018d73480075bd02601671ec245330c18832a8cea00422084a8814bbb000e7ce8444b08eb2f3a22,0xc808468208b412]),(2262528,[0xc522f12a4508a128f5448749064800ae126d0962c37e44b552091f9ee548908ba0e908808242242015c93b2089805141d47b4208688a25106f0de8c71337a010a7bc0062de41a,0x2484804c3042816]),(3048960,[0x180364b000725d53228150879660854850d2c2590fd4d51400350ee1004400385b504488a829006a26802407936e505698632a298ac8910624b408591849128522894162,0x5222514001e2f662]),(3573248,[0x11239bb9ca063d2fc800088aca129181d06ba8518506161ac4884821010a5c84490d798fa80300ac7e6528152fa808856841401798287211e97a2280281fc9c8387b6431010f3c00136da2102,0x80214b51862625d22e43a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g18p : ∀ e ∈ g18, valid e = true := G g18
abbrev g24 : List Entry := [(3835392,[]),(2110976,[0x94179185012b0199997420205cc3002ba3ae5440121a8072a0d0ccb51c9073ed1022378000b3f69f8000000cf0f8000155800398065803d85a56000000094708152ad5a8c220ce6c7dc01440893d41a218800ab5d210b403a1a,0xc1280a061ec1444c66]),(2897408,[0x100a9c8d009059d87985a10448d08682baa18a4100238790144217928344ae11e7800000037ee438000001b002b58003cb08600000e301a7300051801ab00095432a4088a6b501c1eefb04200152748324a14120ecaec22,0x31287622c3a]),(3683840,[0xc141841120b5086284546440345bd0a18a254a0c6740548fd05290004edb5085101ba01d151eefa00d82991424925d3d9032c202a810e11217e4001789f4424a5a,0x14007faf427453283e3e422]),(2209280,[0xbc4500c4314da484535c8c023f26c112a828ce00eb002b69f000001f180000fe0000ec1c00011c04f0336005e009574b60000004b00d30020d3c6c70dcdd081906dae8c529444a57655b824c3008f00f24580003cec600006700078008500c91c3a45,0x494046923d0a7a]),(2995712,[0x100fd9cc228122d590ad9920f470860411511d54a8a8500096787427352093c000002fc01ccdfd46000000094e003fc02781a700eed2c0000ce002f98c000044236a060e3e0c42ca04942c094000c61d11221612501fe4afc8655299e6000000971b000073c0019b0e00000fe015ea600011e022870006dc1600002235,0x20f7e3610c28800c26d52])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g24p : ∀ e ∈ g24, valid e = true := G g24
abbrev g30 : List Entry := [(3782144,[0x30ef0102bf430928c89248ca5203eee852de4d25062220001bcb910c60888c013b508a2a05740c74551fbe79522184d86206a01c8a0c8414961004208008ff6d96a183973104002106e096172,0x884170bcc31565a8d6]),(2274816,[0x4a11035522d4162b4830101050c44505453148286960009fde5d253b1467088109df9a815441d064db059608c06887ad5aac23c87a61c00cb1f5144dc9c02654f30dca2506388d04f2c5fa0a,0x1201a5b8001daba7075ce8a0a]),(3061248,[0x5800aede8220717e9109216375040a8024c5e876311f4a4638a540795fd0020450085228f6028c73392305204a1af4609f5c00116fa854081130614017e9e8325a40d527a112833bb7e8a52,0x512e10434a12]),(3585536,[0x1041d9f5b15a3182858eb112217a913a22d1aa184a28aa874e5bac54cf9c124a000edc58410942493b201ff3841122109d3128e65e96882605ac002f0e015e3a72,0x22129308c26]),(3847680,[]),(2115072,[0x1282109025beb6d02421a04e200cc974b42480d8e59aa11414250a88948c04c61d0d2941928a68b032886f10a7283a24080eba4340f85f7dda946164003cddfd8f020103875fa6a1004796d103903d9241071fe730802,0x4000f87e8825104a92a3a42])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g30p : ∀ e ∈ g30, valid e = true := G g30
abbrev g36 : List Entry := [(2901504,[0x273b5c0175c74eac35e55b3544254e420225b0041fe86a8208e11c004b2fa18c52504092891002f3f444a0848202a47bea5b2588b8afc00d5c34241337c8474008840830b47d53d4401777aa24d10907a3a56,0x20945bf7ed52580a]),(3163648,[0x10c000bddb121942ef8aea2552814801539d039128a7360fd0fa875a00010bfa190190ad46b0ae6d13242336d3ab50dac9a866821b020248a19b1d340bb44074b681b05af62298900213b2802,0x12444450000470d52]),(3687936,[]),(2213376,[0x2072c2d429220b07da284545025a21ec12900e92d5a81655195200034af4044a08861250c0065cd39200733db19881443212413428fac0163bd2a224a0a8611236821c3f20f200d0a22,0x309c3150c96]),(2999808,[0x2515084501511004e4e48204622aa8c884516d48040a417c7a845546620844a22894aa4744450513cf223e40c33db4001607e411241e86e40b3010b4827d6428f240084ade96e,0xa110a0710481251b3e412]),(3261952,[0x2bbbd1112c96e006b57b894884440ef4da049408a4400d5e9a968488444ce42205eb3d2a4291affaf111140b8810934184a5241cb2f521a07f7ea1a,0x120434420df795ba1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g36p : ∀ e ∈ g36, valid e = true := G g36
abbrev g42 : List Entry := [(3786240,[]),(2246144,[0x384000883a8b5044864b9afa500a81034d0fea91000aebca16c900aee3a8e4460b0084254e48364d18831280484529548421108aec491409920da7cdf4926000efcd422,0x185025000dd76cf6]),(3032576,[0x182205d3da82500bfad525024b5a8511439619777d4055357a08aa2790c6ad0a2a4307c882290a89512721e350a9418a0a50628d082264b9451c52572858839d241a,0x81fb38a051a26886]),(3294720,[0x28a4a8090fed02ca0190af4298e90a7b943d30d0340ce5011f67502c430559081d2214430da500800c308d268130cf0ed241b244e88a00d6bd4a,0x2200a48ee83ca9172]),(3819008,[]),(2278912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g42p : ∀ e ∈ g42, valid e = true := G g42
abbrev g48 : List Entry := [(3065344,[]),(3327488,[]),(3589632,[]),(3851776,[]),(2097280,[0x10b9b0050cf4925003c4b90c8c1044564ac20a0082653caa89000059fd9830c00630660918604c90d39882683aa00458ea0862a91a8f4534a19aa04b24342a8aa2382096aa990c50208ba,0x316200a86174669097ddcbf2]),(2621568,[0x4a081704e52240070cb61aa660a130210462ea962634660c966a001287f318bde018e032c0178016c001d80338c0057c025818300fd804d60049c00980beff740698b7c000013c007f0111800bca6ee000000e00e7da4c0420d072abcc3a492145286e8ac9820797190ca0811b29411041012c36000a31a06,0xc580002007510a0853a76])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g48p : ∀ e ∈ g48, valid e = true := G g48
abbrev g54 : List Entry := [(3670144,[0x281d676971d87018c3309244488249421684352c0026b3e99607117763a600102c6b9982a17a4211c2a28455dcbc9cc50b1210411f48002309b350b8990cd682,0xa9042eb50890158c38a]),(2162816,[0xc11650ce3dd047120272bf3a004c58cc0a1042f522799e008d25ec0000048a518000054478c000003f660001cc9c000bb8071e000ff0f26845d54be2b7d0e21005e56a0a0d88212863144c34a44a4a18d2,0x40861212c3bac7a46]),(2687104,[0xa1474093b9d1d9400b8b6c512a618c82417d134a240ed8ba90052e9e292c02083541dd4426c0ec00cb6ae44591660002527a45016fc5d1a82eb3c0133f6b16218007f003b5b000037804b009601d700224000d4b689b8fc007cf162c000000d600a1c00305781800000378011000368f95,0x2405971f0220013df92]),(3735680,[0x610014af90918974385f800aeda840acce95282e31f71142b040a1c207b92fa880782ea198c1230460a612ed1fb40da11424b0e249242314800e3527406,0xd9dc0268e8c243f5e97a]),(2261120,[0x1492c10701766b684604a4a251abd42e915449549cb02655f00062ff6c868af081288a0aa258192862ca4395bc0a69e01525c912d023cedcc4920101f6343208e,0x514252060f010105fb8a]),(2785408,[0xa005c4bfa8223ddade42f622a1b54f46101ac8a7611103b03f00062de0a248d40db08a015bff45228308cbcad12ad3460926251451414161648dfc70003d4fb08d090a12,0x3088a16f40a08000628bf2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g54p : ∀ e ∈ g54, valid e = true := G g54
abbrev g60 : List Entry := [(3571840,[0x2187d40120a1e4410ed6748848892844440384190c54905a88f90e62240016e43d002112e53874364001f776094a0da02697ea289423880581f0209e914a9400e3d79a320a99c0227cd32,0x48c4a482]),(3833984,[]),(2105472,[0xeefb1892652185f8088c449100a3ecfc061222b60e892a242402222e68905c9101b54e0f81400545569da81f77e000407ea00a92b12a30f12c08240e940d63e88b412,0x2a2988040bf82]),(2629760,[0x142504c4514a824c397404810262299440d64f9ac607c7233000003730053b0001e00d601ede7c0000288c0025813b80108cad85492801883420308ac241e0be8a29e05ee619200367c7547601038a380000064cffc00000e6ec0000f00db6005b00,0x8aff306106993a622]),(3678336,[0x570a2a62295273484924400163756888a34b6dc800a3319874a044020762803d1990c1424874c7b59438496009c23bc8646100977b2153159415351da8523c3d19aca24eb731e48ae117d6be,0x40b9b900034f6c920086af8a]),(2171008,[0x81257f91ca128ec776e4558850aca42b320057d3cd55f21b0000001c04b38000047cde000000406002b30018c07f004a3f280279dddca00352af749337744716e3c81c29d6261801a4a23800000e43af0000178c00bff001307af800002580a2a903719dea9248f00005de00394c003380f7e28f000000a6af800006600d004f7e465,0x8c5582602])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g60p : ∀ e ∈ g60, valid e = true := G g60
abbrev g66 : List Entry := [(2695296,[0xa50e51d624051b7a415a56201ce4ee28e6cf591881f0bb98528001e87d2ff33758000001ec019c004f003bc9d17c0000002380c606380044c0017ce000e600047f3800002902923800000088a85982adfd5a414044a97059c000016d2fdc0000006f8029160000b80b601140c390163b601540facc868c860d74c6,0x18b9c72e908a44e]),(3743872,[0x11112c2574319d012000973e8c901f5db6032301b75147b57a4a271f00341cd5a682ba90fcbde05651840253da825082697dc91201391c8c951301112c0035a64542100e181d02,0x443c92278242a4292]),(2269312,[0x2138c51e55c00530e8ce22648d85a50de880aabd004b92360252b4e0097a5cd41cc8e643986f21b440379f843a03b4098a65d408e51e9284d4ea471283631564169dd12,0x93cc9a71d44fc27fa]),(2793600,[0x8451000062de8a2505f04142111d3a1848840014c342b0314f083044b15dec1252730598200a9feec8cb2e01085d104809bdddc982009f053f4565022be3821c1713b4134404a23d06200640ecc02,0xc089093c72115088af22fba72]),(3580032,[0x1115d22d3800fa4c204ae340133cb0831032ee00573e9ae4800383aca16820f7a1325040bd60014d5d08407f318004ebf244a73c369714068475843092865e64400110bcda02b76f257251b503c85a26,0x2a7026806ef226d066]),(3842176,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g66p : ∀ e ∈ g66, valid e = true := G g66
abbrev g72 : List Entry := [(2113664,[0x301250e88c4489a4449cdaf22132d80271f742480123b7383215d28a191862f51aa454d93b20a14944414fd664325284267ef28a1888200142ff1c610157001427c08a16f1079a,0x220064d754d1034047c2]),(2637952,[0x8800953e4a720c16a10241f2085092a309110c06e47754508a0a465cbca8a0723c5e486107e67a36aeb142b210003d0fa098847f12642805289286da022e3be3421e8dcf60a,0x2a0201db21982340026cf8a]),(3162240,[0x45001d6fa6329c00024afc0a2018e5d8625002beaf5621326bf9154400cb8ba7924a02218a2089d62506005d8f444217a412bca8a8927b444817d53a02,0x9129162ae0060abda]),(3686528,[]),(2179200,[0x865a3281851e884cc4611275d4053db2852421004d15ff110007a1dc118466b33bd3cb50c18931d66fcc810211188022d57603492500071dd5248023bfdd18a005fcd38a,0x9001640fdce00c15ba2]),(2703488,[0x54005293c86a13884aa46102488bd9611a00847ad2348095fe92444002ee7b652c5f0078bfaa284000b5ad3391400092333121801ed7a23c928002e6650b480042cee9224febde48961e5009d67b080c9de0021dda66,0x54bd19e4b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g72p : ∀ e ∈ g72, valid e = true := G g72
abbrev g78 : List Entry := [(3227776,[0x22220e28280f241524a013d3f8e940009c7c9ab6e22d8c74eb494c63359f50d289016d401c812d7a97b18024576439a001598d328024b5b09e410008b4eb51c40299792,0x257e947282c12a6]),(3752064,[]),(2244736,[0x40571fec9020801e7e38a0a110c961114f50fb611422444858451c6008da7b0988054ab42d09f53a18688c809731a390e4bacbc869125923ef89424fa52d882,0xa88a81199e8da]),(2769024,[0x218a519ac44026f5a0245195c84ad20c9c87149104ce00547ea5820a889b86300338f66208143a9b09eea93120a046d298a327cc2b9f04840044e7a266e8bda,0x14004cd7e44d978c42]),(3293312,[0x12891e185524c045085f982748101000a6fc822441e41c5a17200618c88314040001b17eb48ad114a19e504302207fae005f0e8845290c06f63a8125f62111f6,0x5144d1ebc5204262e300179cf86]),(3817600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g78p : ∀ e ∈ g78, valid e = true := G g78
abbrev g84 : List Entry := [(2277504,[]),(2801792,[]),(3326080,[]),(3588224,[]),(3850368,[]),(2098304,[0x460210fca147c8bd659037f8bc24a341308812b8cf01019674a58882e722982625281490244696016af3084082b5c120248580027ae49220a06cd45600ec00b8030b1c9e0000003aec000fac004aef8c00000da96e6300000007f00,0xbe4209fb6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g84p : ∀ e ∈ g84, valid e = true := G g84
abbrev g90 : List Entry := [(2622592,[0x225b77000e356a9a0259475ef4a0a1003478eca49e6f65b420a5fbd8202002f4461912c010b80159800c4c0075c01bf9af0000024e00a3c3cb90a10a0007e190cbf9d240324c53e4a488461183e0005c08b800006380b3f60001ae4e0000b478004b00ac0018980007f00920211ac7fa91806d31bac30d820e70842,0x798c82840a1687107cb92]),(3671168,[0x1607806d1d2aa94fec7d75a951ca0da162bce9948015cfb2a268ca02e067b3150986130c00c9c78971d0492d426d55440034a3465c9e81a8222548f752908a,0x1cd6e810c2888ba]),(2163840,[0x6ca2c011ab98c2a139406b6f4aa10b2f6d886d1f00566391214d48ac000f8798000066c004f00372c000bf0132b80025803b8014400790ee46aa3040040440680c8bed413dfa2a400a126605464c4f000002403c600001cec00ebcc0012856c0000653000a4e000a2ee722f452184815d41a221508986,0x8803ba7bda2035dec00620782]),(2688128,[0x16afd0000860e908803843f49409a7fc0011df5e640900ccbbe61128208a63488412982be0884824225a04aaf4e00000065e0003e000d400600000761b20600000073c038258c000062712b80000016c00fd0060000044b80004130b0c2000d457910486d12a00d572b502208066b768126401ef89e446803c27a32,0xa240403f5c8c2]),(3736704,[0x2822803d49f2ca140005f57354049e5a8507f7f004bb397a281244088003b8bd3c98920090f321c4b9202eb1a8e2c0901bc0021472963282fbb78282264a285f51806ba6d125651405360faa,0x230000a0fed016450902e]),(2262144,[0x24204d687b15487dba0208306a2806129f088c00013c790ca162b80069eeca62001319ebc615490800977d9515124c005eef4abac61a115b631e8423018618776630009f9d4a1b57cc42,0x400d9dee118a62])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g90p : ∀ e ∈ g90, valid e = true := G g90
abbrev g96 : List Entry := [(2786432,[0x100915c860c4040ae7d511020177a9311040029bfec0654224035c2ede551251130860e7fa69256223672f6c0622190d59a81082100b80b62243fee91989222015b7c202a902,0xa1280483d5298f2]),(3572864,[0x22231d1151408caa0880505252052fbd424a42d21011a5a0001a5791621800b2caea98906c47e8880c468c4430ea2309a56320922e37423a2b9085a03f4b68124f2,0x9422a4864dbaf2a6]),(3835008,[]),(2106496,[0x150b915118708088021ea5c87621000a3db8318466a4904cbc21d19a510da5d08ac0008799cb0000001d806f80416002cc0156a1438000000a121f31d3a20bc30efa10504009953e86108003cd5d9a8448a8a47ecf2248848000af3cd3a0971400b2970842,0xa22cbeec0120191382]),(2630784,[0x4216a44694e1e0112ff352a5522c95fe40227fcec2a2808400190af64d7f02b802b008c3000b600de013c6002fc011106b022baa4107e568122166eab7444ce013da42e000000877c000a59380004c78005b00cf803d9073000005ce0055e000892c0494e9d5,0x8a0026d3a4a62287a2d44a]),(3679360,[0x9680c8b0e425447cc5cd96cc29106251100659d44b258d803aa75690f47e004c2d194a0984580939965984114232933a29ea4437721d43322002961720d6adac00c2fdd281044943001274f4d688ea,0x14108a39240106aa46004383b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g96p : ∀ e ∈ g96, valid e = true := G g96
abbrev g102 : List Entry := [(2172032,[0xab2a0046f87209845965723d484341edd8688a640d4517f7a8b692040424545d1d4e000f78045b585e000000098f1442980000000030adb5c000003ae0076011b0004b0013c06a600da1dc0000ce0026243767504a12949411552a89f8a48ed2f33a28840001fdf4c6,0x2b0a4904e00e704ff6]),(2696320,[0x5172048c01517906c907c14f98c45587ac6791a080494f6112c0667fb514893801f951d51aada006f99e22f6730291884b286a430942ff7c7b4090c8698748b7300098051800df02700000026b0005ef000cb001ab60004269f259,0x24401d55ba2a858b38a]),(3744896,[0x2bce942092b1a5b4098a00e98f64802c2b40a8a0200da15d2810935c016a1d13101fd14c5d532822ac4228a683007a45f2a40024af55424cc4006c17124844d3b2,0x2606067c3a020112da836]),(2270336,[0x28a892016165e190823a2d5a02074079848c0800eb78001a3f659399f000cf7af487787a3aa29691000b93c894186b60efc4698205c7ce6aa8204e2f001093d84649074c57a41af482,0x28200224477283c5fe92]),(2794624,[0x120131dde846250c6016dbc84850a23af7e00b83b918295679a902f678a1b31e8105142dee949688e1dc867b901520f8a4da222826c3000a99c126205e5c0143fca,0xa0800042ef856043806]),(3581056,[0x508cb08005e19ec9251ffa695164a046e7b6391110658bbf892a10082ef52952061110a0da8988780088a7cb0400bfe73444a80924122433a20ba2124a2,0x202983d1441056])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g102p : ∀ e ∈ g102, valid e = true := G g102
abbrev g108 : List Entry := [(3843200,[]),(2114688,[0x1455005347b19953b3620944d2848bd18e90244494e8d4fe790c289912200843d5b1102aa48008e56c020b980567c20c308a4c25000b50f05208932511456,0x4d3a3ca78029ab492]),(2638976,[0x1a1702000c33bb0488c90253e455351850af11dc823c2b900f55c4100011b7aa442284a9864bc523144087cc7218892483118904e21434500453f612,0x92104a0a490fea]),(3163264,[0x487d2529901737720894444e15bd1ae50298ee80d3b53b486080227ff50048df8665b01bb0d2356cb38e8a528525094d03c01e17fd0816b0f26240808a030d2198549256917fc2,0x11404480e3285248635c69b8a6]),(3687552,[]),(2180224,[0x14221f19988710012f77cd32042695beaa80fafea52800ac4e8c201817a1ba44ec4d084984450001499f1106060298060535e121b0f2111007e5e8a53031f8745c681d286e,0x1408807339ea0a66a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g108p : ∀ e ∈ g108, valid e = true := G g108
abbrev g114 : List Entry := [(2704512,[0x1209fbf3a8b29108a428811d3a9449424af08a62041478093f2f8650cf0139dd048a686e3453e48421fdb4440011aa71482840b1d3723a8d01124080b87ecb685154d0b383e3504e,0x12683a1a5f0101a9f801230b82]),(3228800,[0x1010844ce04204498034c476c4205eb0d8084217485085040cb98daa768280c92c13a84096227ee880689c8b897cb42e11004d519a82110309f6bd90404580038ef20d100c2fe000af1a06,0xa2aea8800b7abfa]),(3753088,[]),(2245760,[0x8a00a0c6000537d9890605ca400c24c850c290093eec0250c402a53464ca12666ce4910b4900a1f940d9012f960007dae8a24a71ee001edafad34e9d850405a9ff41314304c285119846328200389fa6,0x7064955dc02a2e5036]),(2770048,[0x85fbb20c2104e774908912ca20c571bd80989019a13e4784450821343fe629183b442e4631535ea3945225104100808f3e2819a944a111548c3ad24fd45811ed750aa,0x28112a7b5744a2]),(3294336,[0x12440d7dedd4709100008c6d40b220636c800c7f9f150a0cb4630e541020434e248e004085ba31220c1123099c232524007169c080c2735694855825f4ff6301f415b819e8b00a597fa6,0x142bd5f6174401c677ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g114p : ∀ e ∈ g114, valid e = true := G g114
abbrev g120 : List Entry := [(3818624,[]),(2278528,[]),(2802816,[]),(3327104,[]),(3589248,[]),(3851392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g120p : ∀ e ∈ g120, valid e = true := G g120
abbrev g126 : List Entry := [(2098816,[0x25184f5d80e41052a52218a9c9411b116285828cba89065284401e45ddd244d88a5a97c89061f7f31ac88927c94adf60bf0d10a,0x17f7a6114c46]),(2623104,[0x111296a203237662948a1a80414f888462e25d2445b4839ea4924016f9a266995c008a3d1b31037367750e1828d721000256746fd4049b3be8c2454ffb838018b763a,0x23001b7b65283263c844fe]),(2885248,[0x142880ff40ea184da524a0501ce9890e0e988208ca28084007910f988a00188fe9221a7d19a4082a7ad421aad670251972e000957f8a4938a4001b1bfa48000929cc18b15d04f7e,0x8b0312d23aee3a000329fe5e]),(3671680,[]),(2164352,[0x102250e4094c6618109031525aa224c05418114544308c3623ec14c281280102ffcb20ecae43847db7005243a02489606a30eb0449a4f0096af948010bbb08a20248fc0f56ea8ce,0x144451cadd1c12]),(2688640,[0x22285440c5518000f31f1fca61c01a4b350e2401c901f516a1c01e8f88a0588c100244da024058b647d60400833c8a28a2900d945b04498e8b3a64000841a321f1c0127998e6441148f6a261bcecc1a,0x88f00230c16e52005d543ea])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g126p : ∀ e ∈ g126, valid e = true := G g126
abbrev g132 : List Entry := [(2950784,[0x2480101578ed224e2d22650910f01fa7769440275eba1524801c8abb252d205c5df9445850a5e811a5a894a85149850da448bde9ca6057aa,0x28213a821c772a6]),(3737216,[]),(2197120,[0x4c8eec93c4c161bc1550218ca290c75f4fdc21a69205e308405e6e90368343e005aec85610400662479488cf920caa87746289a001af38a846a758914d74002e82e,0x450af4dcd409a6]),(2721408,[0xa8bee86cf77f48848129b40c6045d44216426cf71ecc091bd4209428b29428eea038bf58912000b22d423366e71a24e1c5eb9ad06434437a1b9a,0x450002b839a81926fca]),(2983552,[0xbf5b824112d1c8989f24c184c6482f723a28e6c08573bba5321255731890024e7603a91152f8c022088042b1e9a27668d48a0c9e625274c01a3f2116a,0xea5d098d04531e]),(3769984,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g132p : ∀ e ∈ g132, valid e = true := G g132
abbrev g138 : List Entry := [(2262656,[]),(2786944,[]),(3049088,[]),(3573376,[]),(3835520,[]),(2107008,[0x407e66000905a3682319ec0004a6cc7b1249bd83632c39b5da2421189090c314a6ab4536f3503ae71187f34012b3f50e4093eea05b4cfed8002b07254410c23042003107c492a14000860d42,0x5031248428f97c20a2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g138p : ∀ e ∈ g138, valid e = true := G g138
abbrev g144 : List Entry := [(2631296,[0x110a1a1e912c109061a36e09089abc84aa408c9d7da713aaa7aa4dc9c372d4220e8000c6da83650411efc1003655f4169240001067630c10002777500880598ee9126673b14766182055b79a50c1b01102,0x60c708f2]),(2893440,[0xc00608c821c22c1a00d8aea8668d03d10850c64dc001bcf9020080d7b1c9120280034fe61527fd7211229459a826620866f00056cf4a231be0054dee0984445448fa24179cc3c9b275002828226,0x28524154e5399415c20a4189197d72]),(3679872,[]),(2172544,[0x12500889286c818db5aa22ba21848951221a0e101ac4a000252762511b4405be74364cfda4d11091619d081613d19c8acafd0948c20468c5fcc95cc80422b6a28a42c0c52,0x2b46e6e82]),(2696832,[0x488140ef612a10c224922446000a13ed507895f4501a98e92c447cf3c15a0f3afbd413a3d6738a501741b5ad284a000ec3a60c101833c000b15a85786118713410b8d05618402dcb000842d0a,0x7157524513f82]),(2958976,[0x840411d23ec14c0202d57f000419e88806fee4a22862c3ea2a9ce518496479c7041c6000a26fab41bbe47ae4600a93e60d30ca64138172c2d50284f40c2a32884dca6000be9e8f080ac1d3a,0x5212209030ca])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g144p : ∀ e ∈ g144, valid e = true := G g144
abbrev g150 : List Entry := [(3745408,[]),(2205312,[0x94417c962063cefb460930a0194049ef896024d93ecdc15844a266242186a414a0f1784116a830083b1038a8d82d100f617480644228a1019e38c42,0x801c81c4446f7e9a6]),(2729600,[0xa114020aa954f9666099fe7fa125f4b7001d6ae4a424803f3f3a9140d900c19b2819a0200673e863dca10c4848bda9da049017b002c16d012d248001a40ca1a480eacba55a043ad371a37400fb5b806,0x207283000a63cdc468f6]),(2991744,[0x68001cf9a414340bb8a8f500e4018b7a011314dd12081c99df43006f50e4a4e974be000680dc031010203d7e4d84d140022ebf954a880284f3484814e9a5c09001cf7f0c89520503264d122,0xa142040f864f748c06]),(3778176,[]),(2270848,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g150p : ∀ e ∈ g150, valid e = true := G g150
abbrev g156 : List Entry := [(2795136,[]),(3057280,[]),(3581568,[]),(3843712,[]),(2111104,[0x90228113211102d09de497d1161442a00adffa826617bb9ba110ec6f4162034656604498f35b0112e560de9000eb1908422c322251ca0ae92ec22,0x1001266d709e5681006]),(2635392,[0x1264a47188468a2019d66f700a801583a48a8505063678028d7aa2009a1e02801f52f304a82e51ecd1141231137127a222c1aa28204209cc39d9411d11dfc010f1db444ce200203ff2,0x501706e44cc1141c3c0054279a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g156p : ∀ e ∈ g156, valid e = true := G g156
abbrev g162 : List Entry := [(2897536,[0x4045b9f21249c0895b002d5e8c212e20414950597641409f946625cc04024797a718196ba34c480288bbb21550059f1ec30000b47c15326021492f61a3b598033df4040b8ddd72,0x58520c43100a1fd09e]),(3683968,[]),(2176640,[0x4a03fa7215102b2cf5e90461cd20c244ca85c8019649d0a303d3782488a9cc8798ce696141428908004523d242b1fb2a40b79262aea890811f9c7500c2002cc772089a,0x2520a0d2c2b95a]),(2700928,[0x502000ea77a12f0c8a229400220fd08014739a2610eb0bd212227316b6e0528540081d15f292a8693bdba03126100dba362ba60c5a54429cb4a20806d5d8a138833d21948a810478a,0x20885d2a11276]),(2963072,[0x113417bbb4032600048ecc18400ce4f65a246fa1831a62847576f495a64494124ac3f7b780063ff50410941d22bfe80d20264f4a19ec943abd74784a5be6144d02a1d3a30c800f5f9a11efcf638e,0x4100014b1b35492a02]),(3749504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g162p : ∀ e ∈ g162, valid e = true := G g162
abbrev g168 : List Entry := [(2209408,[0x12d4f00ab6f3142301a4c1cd300594d44aa0802df8cc4b548641054104f71f908efb34afa331f5d21751e46c928604130d888425142209b88f8e2820865ea083f95fc6,0x35895ba4300eb7c000e65707e]),(2733696,[0x105789d460209afdcb4e25b67402bef5e86661be4419350f9144801eb7f0c5848a045126208899392bc1240819267cb41d2a44100370744ed005cf370ad00c0d78a,0x1410062b6c84e0ce5ae]),(2995840,[0xc10e1fd9a08003c1f1449c155d18aea9ecafde085bc8044fe30a2450249d4cf782008c41d0982262308501ed4a759220113ef44a80e5ad3d1934a17c9dd488c021123004c2,0x210b5311efbe72866]),(3782272,[]),(2274944,[]),(2799232,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g168p : ∀ e ∈ g168, valid e = true := G g168
abbrev g174 : List Entry := [(3061376,[]),(3585664,[]),(3847808,[]),(2115200,[]),(2639488,[]),(2901632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g174p : ∀ e ∈ g174, valid e = true := G g174
abbrev g180 : List Entry := [(3163776,[]),(3688064,[]),(2180736,[]),(2705024,[]),(2967168,[]),(3229312,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g180p : ∀ e ∈ g180, valid e = true := G g180
abbrev g186 : List Entry := [(3753600,[]),(2213504,[]),(2737792,[]),(2999936,[]),(3262080,[]),(3786368,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g186p : ∀ e ∈ g186, valid e = true := G g186
abbrev g192 : List Entry := [(2246272,[]),(2770560,[]),(3032704,[]),(3294848,[]),(3819136,[]),(2279040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g192p : ∀ e ∈ g192, valid e = true := G g192
abbrev g198 : List Entry := [(2803328,[]),(3065472,[]),(3327616,[]),(3589760,[]),(3851904,[]),(2097160,[0x14a18eb780047cee0a5084140dd9003267a2804fbe2a8013241a51426b4dc0033c027808180280bd958000000520437c0000001b8058c018600797700000c0006127974280991c8536a91307fb0157037c059771800009180491eb800009600c0800c6fbb2b430093bf89240a,0xa0200f3660c3196])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g198p : ∀ e ∈ g198, valid e = true := G g198
abbrev g204 : List Entry := [(2359304,[0x1850928b1ba0011bb60b2202807ca1ca211225034d7b2212281bd8a7c0000000a3be6b60000000b602d807e8d6000010780004a7b00001410800337ffd4af0071b000cb001d80184c001be031802638001ac030471600a7fc8a882438fd8692087255c004a037800003f80eb004f0116b03000005b0156c00881c00173a53800000560c0004b00254ba846244833adc882,0x110000b5efec8462622]),(3670024,[0x639d42a8a924a941228672226bc5d3d10cc0a95722dd2dc4f12300039f38a42001631fe0943e1aafba4119ad70930c4929527741488003c2fb6200957d0ba858e,0x22805e3f7d00221ea86d4a]),(2129928,[0x1200c37e6152500876a79b2a0cffa9d842009aa344c498090c514201acf800c4efe9021c157e6b7b62d8000004e2af00000c980030304f3f6b40c6006b27d6a9003167cd4253074a003227559000960d6a,0x402987c44a0a]),(2392072,[0x250229821469346731c10355ea6a844005aefa24c6a6018a7d830776d5397b002f296d6000000dcc00eb0096011448088ae000cd7001ba99224c000000017008e020c06d3f00027805911600000ce01960021696e00a16ecf551141204200243f448452147c785e9a,0x221895f9080911096e26fa6]),(3702792,[0x400207cd1b31001aaba225010c6a80802e10f82a250402b7bd429482084322ad45200b15c8320eb1b2950695fa8e20204a3114282461051b2111d24a2,0x1829e73452d00524d5a]),(2261000,[0x291a86300046efc92866f6f428f6108219d87d8a252942210f22602f886fcb44244628a303cc61fb7a22401d0aca0ad57641000df9b9b2204ddfb1a8c12125391679182020c31bfa0a,0xb0c62dbcf62173e83846])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g204p : ∀ e ∈ g204, valid e = true := G g204
abbrev g210 : List Entry := [(2523144,[0xa1428e44e57e890373b5022888fb5e082d34d04b4a545210001529b88552d8b032920c552e54d52a285407a6ef04100d597b110885da05124639a02d3f90a354f92,0x1020a880050cf8a]),(3571720,[0xc106748e7b08a2568460f1e7fc70631d84351414000ca2d3288223007896ad14240004ae6c921b68d8ca425042bda7ae7404d6c82870c40011d39b1801f01b24a90bad423244082a2,0x52000226ff5114dbf61a]),(3833864,[]),(2101256,[0x40542ad942840fdba0c41019e2a5449084a8890400083faa430a00086735a905002efe94b5d0b383e3ba1054bfe8248200d6446a52218003448c0000733f0000d300bb1600025802d800de016300bde0010bec848b4928226542b2,0xb02286191eed89a]),(2363400,[0x2036f10c240412d3ecb1163c91554a14a52424256816bba2c00000036580047de00013e342c000001f0c0057251800009bcc001ea8cbb000000491c000200d0cdcd7aa2f00005b6b8000e301cf780018600908498000009e0ee0000015d300002b0059800a1118a92113f2fb425698005c00233dc00008300a34ecf000000398018f001030c00015e001605e403d881356e882,0xa0a10100560d02]),(3674120,[0x5030bd34022248a470eeb8c2400104fa2b184104541e0b628400ca9ec84c30148f530cf24951108940023a7d588509701727c15f1257e4054e,0x8aa32612])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g210p : ∀ e ∈ g210, valid e = true := G g210
abbrev g216 : List Entry := [(2134024,[0x254c66418492c0003a6f228200a8bc90ecac0120bb04e285a3506000238015d14e000004fb8001140d4c0043405c84740054559311bd5cc588a3dc7deb80001fc002a3690c00000005c038e0096034bc4ec000000d1c007f01600204344491240008d066405407320720000392f36,0x22821244d7efbba]),(2396168,[0x9401145002056b52b38e432a60b0639c0217721124895005ec73e8b33fcc4434f0001dc009622298000002d643800013c037805a7a700003180c46001424c514911008a0c65bcc004264e0000158023d5af8000003bdc0020c01b7600008116ee8049a,0x4a1980a052]),(3706888,[0x123b62044de1f2a429a2a4ea1a2114f45052145200830ff6446786448754850a2d2200a78ec324105e9cd4a08f4ba047f7fa11292404751e8a00baed52,0x42141a1ca632]),(2265096,[0x80197af500a401fbbdd203c97b3c9062cc304b14cf444c8284ac99b2de908f86f00488fa3830005865e4ca5bd00271f4022940894d11b014153ff020858144a,0x31214083021144a]),(2527240,[0x6e7fa32680850207325cd4a11141c462260361600663e9949a687716948251a526a2d950c03a007c37c14845172c280523b38b10099beac440081ede8c92922600925a816,0x147050809ceeaa]),(3575816,[0x4523011a6f00113ff0c9401f1ba8f3408a0120104f910480336ba249252c42800a2b1ec82048502023f48480263d7b7e48840c129284b92022e50d015c6e472,0x184013dcd33a0aa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g216p : ∀ e ∈ g216, valid e = true := G g216
abbrev g222 : List Entry := [(3837960,[]),(2113544,[0x4a23022015d7d564260f9458849434ca81b12de34240859c011ed9fdfa4042ed0c608906d00843364b400b89ac3d305b79a86232d79109a08077b3f4359719e08902607d92401c40763a,0x8b18fe8c28e796]),(2375688,[0x8e090491b82015e139180a759c118008ddaf1429283c83c113465a271ad432b11a10a15c80ddbc44208bacc4b9b250031873084082da70443090c202400fffef87e,0x52100179744c514005cdfa2]),(3162120,[0x142c14114720819092a28932c600288691218498dc992c00c8647214a280fcaa70833a979416e3be310a105a24c08a52900f72da1080369f40e3091d018a97fd6,0x132536]),(3686408,[]),(2146312,[0x80bfba5010946546cf9a51216102bc8d20150b92802839734596c94093f4dc54c040ad4309cd52422492240064dee85c42ce9ee1111619e7a415a0a04e003eef444c1f68018ba,0x881b7d269a289e7cad44a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g222p : ∀ e ∈ g222, valid e = true := G g222
abbrev g228 : List Entry := [(2408456,[0x84680b22bf918a0903062ed925f2230492a8b0141b9e67aa610b397b7a6b142f88c34901a43f688a28140c7d4a246b4d0eb92512142e46132521693744809efe092a,0x94002abcea9125ae]),(3194888,[0x51114a28a3e0692884a928dbdb0122003a27a2a6a3379e4c80356fc8a4f4c245249a8abbc4037dfcc2243eb488aaa4223c41405c4437626c4162,0x61421ae68b608a0482]),(3719176,[]),(2244616,[0x110a00ab7bbe6a800f5beb94805ddea5181110370e928921add7801ca57d5117be7442248aa9c52e45024b0529455844511d451a09a08edbd142ec75838850000dc8e82e,0x5001c33f91020273e]),(2506760,[0x4945184102c13686a2288302c09ae172488cc487384fb010890d227aec521a4b050cd4640a0b550018ff3b380256ba6210a0a2c608016a41d1a6230ca08685a,0x1456246162]),(3293192,[0x5548a44489751063951440038d7b24988175d5f4c65140cb9d7504037ccfa683f5fa484a1c5666c744218e108488882bef677258a5aa18010bb9094a075786,0x52305166980395f18f6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g228p : ∀ e ∈ g228, valid e = true := G g228
abbrev g234 : List Entry := [(3817480,[]),(2277384,[]),(2539528,[]),(3325960,[]),(3588104,[]),(3850248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g234p : ∀ e ∈ g234, valid e = true := G g234
abbrev g240 : List Entry := [(2097672,[0x22e44c00b898439112000253716503032410c0a444736292489f2ebc0003ecb0000316b0000b62700005701fe52c00002c8876000003b00850fe825111c001060009600bb1600001c00861c000015670000080537f4ab2099b4d7a428105c89e72c5404c360044572640910c6b7644032299115560e3ad6,0x150304eef1802]),(2359816,[0x458000fd72020e92cb127dc0246322ea5aa1aab44506a00696bd2181c041b002ee0056031f9fdc000005703518010be00096012c0128522122141444884400275fa721b65d4224309a884491bc01f4c0067a788c000000f60093800e7a0c00002a41,0x25081e827d2e2d4a]),(3670536,[0x108495cc735145414d021311545ad0ea112850c4510c21a11fa14981223014f7c800b5d3ea491868842641952d716e423582554850019d1e9aa13ffe98a2422,0xa5c308611e]),(2130440,[0x13fdac01194f090a8982b121678bd121085cc500034f68d3150575fbba9e019f0037c01444d80000da300145444b67000000006bd6b0000028006ba2c861080036772031285500274489220f445f8000bc03ce87800000123a5e000000587cb1e0000002cc01e5800ce00bf88b600000080c00469de0000024c180000a48c00052dddc799,0x128498a5815a]),(2392584,[0x24069a0772490ebf2166260f84b46904a0c2aa27a82228314123f56c0089f90c4a126dd76c000409b6ec0000007601df006c118d3600000003392c00002647b0000030800dcff4da884912a1a9f70001f00287000ec28358000000e6002d8070c87ac000001d99509f0000000c098002cf2712780000000fdc00272e1f8000001266000531800361c0000c00,0xc501bf0a7ad71186]),(3703304,[0x28800b09d9a8800a956a10a99a34354465252495ea113b94271900b208ca0cc982913b42d86ec425d51d2a308850741001d7d90b928045aef2508800491f505a,0x8a4033b37ea5a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g240p : ∀ e ∈ g240, valid e = true := G g240
abbrev g246 : List Entry := [(2261512,[0x5080394baa0461dd0b2c10a1124162ca3659104515284908442022cbf300fc20100041f51c922844461828b022820827a574c51618308a,0x91a0ae40c0c2a]),(2523656,[0x40146b98748092c7500e2217282914b0b0481884ca10918035c2e922828b7a57685ea2008245b14a9aa282260ab5c8682460ae793b8221043289ddab464b7404500a00939d9ae,0x1a3036d708240ac1245a]),(3572232,[0x42800117bd002315d429710951923141549280131f5c22054085bcd46108466e90e248487480b778d138910cb128901a17d55ad42,0x8410a040b6cd11a]),(3834376,[]),(2101768,[0x2049666a395339220879327dfd4aaee10a0801cf07f5620808302006acb632618a24e423523d014e97ae0000004c00b2149e00000050b000767aa918000000200631f95940052e5fcc3d057ba2a11400be5d68949a650000a5bf04c384d9900b92,0x31180cb222e8058b4766]),(2363912,[0x28114108a000a2074b461c143145134866d7b8a000d0a3a5613001173c0000c605aac0020c03238007c30000ce0004f8300e57c84910186012f8ea0c6dc783052d9c00474933e0000002159c0005380de0000004b6e0000659800b4b3000106007363c00002011a76428424028bbc8a0021e740e,0x212032d77ba85efb0036dfc6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g246p : ∀ e ∈ g246, valid e = true := G g246
abbrev g252 : List Entry := [(3674632,[0x9005646a182450131333f427458572854fdb7ad4494bb2e8c9007890d1b92407323b092114116b6001ac7f8214a50275f405002b3ad6a108c2b5128878973115281fb01a16,0x2027d2e41a41125416]),(2134536,[0x1a1251c40dfd3465b4264ba8254508c9ed6f51aca6e0b58900ebac00160767a01e0057b700019c057eceb80000018060003580bf009e0258051803580a780000081adbd51220277a43a13423820e30fba78354b00000034c000518002e6b800009003be6000491e8a922,0x211e10801589e45a]),(2396680,[0x804aad80a80617d123c8238fd0d3054425af20a18280856e882104e677c0999710043a0fc90848e4bfec02904218a908263480011c3bbcce3c01297f90046d08003e1f310310010a39a,0x408e1d8c50956]),(3707400,[0x48000869aa2025027247101f5b6d13749722e88867beea0345e20c888ca205499f8bc8095fc0951200b987ca4803fdffe5948d299d608109654300016bbf4d24b2,0xaa4a61510d1782]),(2265608,[0x10805a77fb082329a458c04158e7c00ab4daf1122867ca8e17f78290012bfa624021e7b0e53481cd11001cc8e42888154be852e6382251642e92cf4a58204462d6b1013dfa562414c011ca6766,0x4180df308c5218b6]),(2527752,[0x2b202eaa1f1488994cc224644de6885821eb54a1517d322000f56e2240092bb1b640dcec205a5080704ee8419913908ac7d74d04e5144b521723f061452,0xa0c0037bd68960b6d9746])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g252p : ∀ e ∈ g252, valid e = true := G g252
abbrev g258 : List Entry := [(3576328,[0x45232420c332488212a88efe0120ff984508e48410b232fa0c448900de09cdf3025790d9eb842883e1fa090c1c8880563ea5c9a012db7c4916092,0x222211408672c8216a]),(3838472,[]),(2114056,[0x4283eb6849200bbdd8091b6d7e810126425811c41108a09012b9a28e4903502ae284262033ebb0c343016711840d545d89f6cc70990220a448800150ed1904104113fba,0x12c089003dd7d44a]),(2376200,[0x291821600604120a7000893d4b0350f0008d5d52493042301cc0de2f00118d92dc925289712ef0104f6314108a1524185021422512282929004f2bba0c0a5a,0x314c264f600c24766]),(3162632,[0x1298cb2223086fd1d4350919ba38285073012a9a22aa11e2d7325844294a8031d0fb74518c04dcfd0b908800266f50845c93000695d084a00623eb5e,0x8e62e8c9667a]),(3686920,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g258p : ∀ e ∈ g258, valid e = true := G g258
abbrev g264 : List Entry := [(2146824,[0x498a04040a3505872285163d3008291f0c1040401b45fcc226a07c1f2184da106da86909688f6b45cd2481c426db1554c0ad11c732302942730498ac801026a632152,0xa800eb3bd0443000553b632]),(2408968,[0x20396b4240ca100f409c911bba2f110bed87b3242af41a56585da8a71020ae83ba8f452048e312a820716840917300171b4250224c16afcb08493159500926ec2261aea1b6,0x262000939c102080d79f5d6]),(3195400,[0x24142302a126c8118971280145dd9c840296fd0dcc50d49114aba964b08e1c886a947aede8544ad5013f39161c8400be1a2a44a1228e428201e71d14b0a284a,0x2014aee29402fc34652]),(3719688,[]),(2245128,[0x83f67511446a3a5a83f6e610898ab2d4403765bf942c2085aa05f317c8a00c99e9ca47b260011df56d282880e3ff14c294338944c150c22e49403477d1908a83942,0x90aa52801faf26]),(2507272,[0x45213b809ceae2aa001a48f91aa00067dd4a92918624534405b18ed041288994a05761aa1250a49a5f602604bbb941d23af0da405ca063337c83622881b3f8e2c38ef595000115ba4a,0x30d07281647a2422])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g264p : ∀ e ∈ g264, valid e = true := G g264
abbrev g270 : List Entry := [(3293704,[0x142350322ec00783e90e3318cc534d0050fd44aa05a30721d04f2beb080123fe82910cf5617d6a020a844dcd23a04920a2ba050c2f04594d0059016c351100c3946a3151c101863ba,0x118119503a27a36]),(3817992,[]),(2277896,[]),(2540040,[]),(3326472,[]),(3588616,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g270p : ∀ e ∈ g270, valid e = true := G g270
abbrev g276 : List Entry := [(3850760,[]),(2098696,[0x4d05005fdd6a488b11502e89127de4a0828b1ebd994824d06520451c6cc44202ecc3283dd8a23110c67800287fb228a56a3d51641af4966225ca67a,0x50800ba99e635aba6a]),(2360840,[0x86467d3b4148a003dbc362084411401fa34803407445848cdb8a48800b47d31428ad00126b8885453b01500c07d0dd1040cfff9a00ea5e024d124001f85d28cc7eab8a,0x60946d44850e00347f4842]),(2885128,[0x4021238000b6fd84086a3d29012400ffaf964a40002f372104129f503606a354c2b4448010493b1a9404040920045e3a70a0db1751eadd19ab78208900cf4f60848273fae417e,0x20a1192447f97cd0a]),(3671560,[]),(2131464,[0x6061462844a310cc245aa18b25e73a000618e6928daa569084c3308a8045ed3324016adfa012a0641b7612aa3a109084f93505e93d3c0539fc51a213fd706,0x13dcc02e4fa332001bfba22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g276p : ∀ e ∈ g276, valid e = true := G g276
abbrev g282 : List Entry := [(2393608,[0x20c5ff4e4c674c5482081f4c6924633514a5180002c6f2544140746e000dfda61828801f1a711181abe5885fda20a1fa2301918c92085a,0x8cf19ac00e6d5ae6a03458e86e]),(2917896,[0x14eb40132fb081040960d298a283b9868893a802dcb451688c25101a6b800ec3a944606a78b760810430450450b0016cfd14902b69c95480a494001143ee9114e34a88e,0xaca88612]),(3704328,[]),(2197000,[0x190500849800119fe60194269f6821522518a28e90ba32820eb76fa380650000d3ee0f68236858b4c4c7207925c58604c808908eb6800f43c59118a6,0x1a04464383ba]),(2459144,[0x29672ea101001aad925fc4ae9a09a4132dc849089169501040036e7ead2000413d9e2800413ea94a30a28922241b38fe0c9485988275f3c8a060e9c3a736,0x90fbf75a9849a]),(2983432,[0x54a5500047bf17898400475ec748258a7a28c2a0efce74772800362ea044bbd18b14844dbf8d6c228c0a4610437bd094093eec27491424114a08800418b80b5dd1c6,0x250b139deb924937e6d462])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g282p : ∀ e ∈ g282, valid e = true := G g282
abbrev g288 : List Entry := [(3769864,[]),(2262536,[]),(2524680,[]),(3048968,[]),(3573256,[]),(3835400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g288p : ∀ e ∈ g288, valid e = true := G g288
abbrev g294 : List Entry := [(2102792,[0xa160a9490804645c8670a080250ff0842142309c91420c26e09decbc80710389752322642835223870c54d0820840641744b7f4c750fb60116dd0a,0x122c1c4ba]),(2364936,[0xd03d88c2c44314a00b37e8c080338be000bc6f4d291898a0a1caa03b26aec5610c8222698a8576da200067bd412829c74a62211239540044c9921e4aa,0x49109403d5ba152]),(2889224,[0x125788a01b005d295204935202e4f01242aa2d80097bfab5443ed723542156b3ea2528c4a1188c003368d3a2202616d014011ab80047cca1492232b5afc9422856,0x2aba0ca411de0d4a]),(3675656,[]),(2135560,[0x20202965086a201061d84921000b6fc89180d70e81c40b71721609d86a94d25e81090cc126d61c94000b7bd870464a284f481804910c208e944981a21d55001202e61462a5a,0x2490a704e8a10103c861a]),(2397704,[0xbb7ca89180e482922006816c3470d0886a87b50a20da082d8a88095cf3501d0f000959a94302000ae7dc50590849103114bd3d0365f28724c868c112a498a4377d660a9e,0x8923dd76])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g294p : ∀ e ∈ g294, valid e = true := G g294
abbrev g300 : List Entry := [(2921992,[0x8a0ce1ce4a003afba1a48104f800114b82214f5c06ee920be2001b176115902087cbff28108616a155250612452410d219f4e28600064ed6b8c01069c444003ab7c117b3d49448a9ed7a2,0x5149c04080f03e90e]),(3708424,[]),(2201096,[0x109f7b8a2404067230c407f7c942519861418c089328224184d68024e363b401241c90800a88e082048a9001151d8c488630cb4220a10a94a,0x285022823f90548c27ec008b5f662]),(2463240,[0x603a6e42d0805c0314fe80c5a11d09a6e9049964893ada4c21a89b002979ce84a4a5d878620c091b3ea1148946bd20579e90b989886b90da293bde9b46f8c5443876,0x282b2300420c8a0894000603d6a]),(2987528,[0x5035037a3124d02062ac0171bec624ad53001333723d109f93d411005e13d111219945a3110a81e8de92184001043930a81a55180075530842d06013d8da864a0881545d99846,0x208e810a10e]),(3773960,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g300p : ∀ e ∈ g300, valid e = true := G g300
abbrev g306 : List Entry := [(2266632,[]),(2528776,[]),(3053064,[]),(3577352,[]),(3839496,[]),(2110984,[0x106c400b526990890ac027ddea2524a419b02201fff7d12f45ec18994a1e93c91d077c14c54a460e09d8044404a28a081b7d74026802b404e452,0x240dbef003f79a012981452])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g306p : ∀ e ∈ g306, valid e = true := G g306
abbrev g312 : List Entry := [(2373128,[0x2243ec25e812f312826c0b8003257f260a9207ffb48844a0d2ac1428a44001cc5e80ea44104e5beca62063f6614008568961400286ad5a210942102,0x807d0fa21084575e3d42]),(2897416,[0x1889400b99cd8802bbda97ca14143dc4e7f50c8320c12561ec86014eac00993e08819686bd9025a3e0852edea0d5800fad7d442202051a918e9842003070f41864ee84289ee2ad442,0x48a11a00540dd04a]),(3683848,[]),(2143752,[0x4431a9b940c400b6ced0a49430c20861210931d9811219c8030bfa020530f216860a0841f635414a01faeb5185045fcbd9114843093b000173cec909c0d18c95c005bbd1f844612,0x25d2b2978a221b7c71d42]),(2405896,[0x94c20c45d865bfeca4c8b27d416a489ca08508a10c2d58227bbeb1fb3802dbe000414f8504442e104d5461420007656ca48bacb002dc7a2100dc1f4d0c2c80183f5a5c95dfe,0x103ff1c820890c862]),(2930184,[0x4a4004f5712a8d31409bcce2f09ab744512041988ad981040a599e4c6057ccd908c98c01a5bc85b94285a08030a52890054ccc3131058d6379b2051d6851002359ac2d128a82,0x24006b57710324736])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g312p : ∀ e ∈ g312, valid e = true := G g312
abbrev g318 : List Entry := [(3716616,[]),(2209288,[0xa423374725900008f5d910802c0f20870e8c2c6ab04229c9030c7801b7fa8450a248887a204f4f68024773745037473a323003d816815038ee904a404822e1b54840d819129008d7f1e61db439bba4a,0x266b77c816f7685a]),(2471432,[0x2846da57ec127dbd385184a7e4001915c904a92ac2451ac80428f254a26249018d1cc7462003095c0a0041fd0a260329879a50845561148000684786528028210a12e,0x14442eafd9804843357cf82]),(2995720,[0x8a075a43d40920054cd194d6c97b882260c3128602309a84ce4a7436188cb79e6788a15d2b4405e175f84214526926cec7ce04d000c09d5b8ae9b6591302e504e,0x100a03fb104002c1fba]),(3782152,[]),(2274824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g318p : ∀ e ∈ g318, valid e = true := G g318
abbrev g324 : List Entry := [(2536968,[]),(3061256,[]),(3585544,[]),(3847688,[]),(2115080,[]),(2377224,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g324p : ∀ e ∈ g324, valid e = true := G g324
abbrev g330 : List Entry := [(2901512,[]),(3163656,[]),(3687944,[]),(2147848,[]),(2409992,[]),(2934280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g330p : ∀ e ∈ g330, valid e = true := G g330
abbrev g336 : List Entry := [(3196424,[]),(3720712,[]),(2213384,[]),(2475528,[]),(2999816,[]),(3261960,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g336p : ∀ e ∈ g336, valid e = true := G g336
abbrev g342 : List Entry := [(3786248,[]),(2246152,[]),(2508296,[]),(3032584,[]),(3294728,[]),(3819016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g342p : ∀ e ∈ g342, valid e = true := G g342
abbrev g348 : List Entry := [(2278920,[]),(2541064,[]),(3065352,[]),(3327496,[]),(3589640,[]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g348p : ∀ e ∈ g348, valid e = true := G g348
abbrev g354 : List Entry := [(2097224,[0x509888a2b89aec801729e50824a25019adfbf06704a3a81677e90c4012a26000107fa44a43447557d919b53003dc00c4987000001780410c0007b00495cd380000058ef0000c1418284182f87d0351088cb420252f200010f1924227e63508002681984288009d85f06,0x504817022a32]),(2359368,[0x8613680920e84e8443bf69d43a4126c91006351bd4624d6d40008c0d2b89602e459dc283165a13122f7a340339fd828c24144283b6de98c8cb719108c5502c51c20a20c12,0x108032cbd8200bf6750ee]),(3670088,[0x6100e2a26904510df8c2a82242192100e27841150b5124c80aca05fcd97c4218081281093009f25ec94ff2025dde86a360dd569a83430920a004b03fa16031140813756,0x1083b56ea18c4bf2122]),(2129992,[0x9546b003b4f40a428882865a14898184850a0dc9a09742394015b3cbe3217c00905e44424520e4f6812d020a016baa521042b7d888c500d1a8f6120c7ffa84712f10d36001af325a7d2c0003c7600029c002e00c000014df80006f001260074af000087dad38000000a119f00000937c0002c8e60c545,0x404dded8c98ca]),(2392136,[0x73cba0a146dc006dec216caa01234a00a5d3d82720949d0925c00c7052b3000000058d2ae0000096069b800fd805108002ea7d51a481908fcc829ba1f0013c3cd89041a21169ff784190848010bf424e12a5ff468a160c00005f80a701425c0008b00d602455ce00001bc3addc0000007d3029c000001f46001ee00014516000002864123b574c5,0x4e901dc33662]),(3702856,[0x10608e318442726993043431906c7da0748a130c6229a95200b004726ec24229841130d514e1085cc1eac9611103f18c784a420c72,0x140039afc5c09f6e8d2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g354p : ∀ e ∈ g354, valid e = true := G g354
abbrev g360 : List Entry := [(2261064,[0x1200b9cdeab4214a15eddae0c002687861c8454015100702880220ba0c401d79f66004fee4021cc7dd5914d521da9d18ac2059d34c2000629f063061109ddf234a804004cdef2,0x8696cc0ab16e]),(2523208,[0x9864445048738d8b0c32a93d125452425d759e5cd042b752a3899e86926cec50125ce8d182c68740248924450285424268ba389411436,0x2810259de8c228034fa02]),(3571784,[0x487a26ed79091809a9b2510c4b024277205202def51900d59740415c9902b2d7e468848fd98ecc7eb6fa083400d58d128523f694880d887c21ea1b80c009cef02aa7005fad949201977505045165fca,0x8211115001e4b61a]),(3833928,[]),(2101320,[0x109dad2041207842d9e911280001cebdb50a0a39ca856d3a8a80cf40dc104ae748a1864895d6bd8c88226e5022597cd0144be0004c028c00ed70c00005a4c78000057824c60000002fec30000099717e000000332536000002580a200ab3d1b4ccce00016c0f5a1f80000033001c1ddb0d80000000bf6e7e000000023000303c000,0xa0844e909bb2bd0a]),(2363464,[0x4090ee9ea19780461e8a860a174595601079c81480da57904484824ff0073e005700bf06000034b00003c17c00000fc3000100d506000907d0dbe7c00e36c3c0000142c009e05079c00014600450c000df0044812c90830a49b584c009ebb62c000001fc05b806f80b6f00077d9c000096012e9b00001584400051b32841488620e8a,0x153f982d03833800a39af6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g360p : ∀ e ∈ g360, valid e = true := G g360
abbrev g366 : List Entry := [(3674184,[0x524948f7c8906a2a4ba32c2a8294479055b0c50013e0d44a2810006ac744100499071d2ba44007b616c161823a5fff600c4c44497a21b3e003104e8c230aa2ad68824d5ee0160fd8b6,0x108e5772d2]),(2134088,[0x84463a40093f7b3911459445da0494ec62e3ad8fafd80358067c0056005d801ef00c6eb00019c5e000025ac0009c0fee000002d44188c0000005c0e7ec0000037d30c00001580695623000000f99c0001a3ee00002ebc0000600103022c4286569fd4a62228007b5abe228c0d6723328600cf80447000cbb7c00001e17800052c014e00bc03f8003ec1b0000009700f93ca3000000670028c0094151,0x182ae4e24152effae6]),(2396232,[0x201fe9d33c03edd8c9428c886242aa81f435909f8f769b7f71147c28e28102216f595d1528608f26e88918028a0004c7f08ce010adc0003601cc000010018001f300169fe38000003b830005fa70000a0f9b8000002e00bc02433758000009e029e2c0000,0x4466516c549431b5d43a]),(3706952,[0x2e6f805883612a001863f4901a03c9408118d028a148004b0da324306c94201f678f5442041ba74906122270ba149a04a1717bf93580a58c8ea5110004a89c1b0cc7221b3f581245008650e6,0x84482142680a]),(2265160,[0x20628d84284497a40ec7bd8a1242221571d614a9924c2021e7f211530a2460701af8318161c3000cc7c550c148bc304a8d161ce604e788d2,0x84e08d2422ba000d32726]),(2527304,[0x183000b69e694dfc01aa7dd8c10002ef762931d28808c89688c255843163ca4ec4483204a623888d05304000bcdf492e1519286ac68922440f1fd2,0xa281d5e03358f23876])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g366p : ∀ e ∈ g366, valid e = true := G g366
abbrev g372 : List Entry := [(3575880,[0x8e8d8031a0d28900299bc8d948c5061a5149488d10850a588006d96e1da8d00e4bffe228119f9401abed384958c67b3c8800a121fa22858071804ab1d8d2d2,0x4628a0b22eea]),(3838024,[]),(2113608,[0xa2d00007f7d7240426d4502448481181026f1663d943111960e6a23d08921404923252d890103fef651836e5b680a49c10acea42,0x155761094142a]),(2375752,[0x108ebd718346d8024199429951d032022684a280006e3e2a082089bc41cf0053de939129cda0076dd2be8037dfa046264d0e502746110419943eca0800ad2e85230f2808112,0x11162860301a]),(3162184,[0x2c16e26da1231b404d14b20eb8ea11aa890a0294505a0813fa1bf4ac0bbd3d28acc025bbe992057072844e7590080e7c85708888928565a3555ba60820058e7417128a4024b57426,0xa228bd1ea204a12]),(3686472,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g372p : ∀ e ∈ g372, valid e = true := G g372
abbrev g378 : List Entry := [(2146376,[0x8a03b611724d00018b74690034f7983b50bb08986d40ba35d3c949c218254418138521d01517a51d30a3ca8a0dfc1ff523d8d3440815fd3a44a3e8200065e7672,0x248809b873e45080027ffd2]),(2408520,[0x651424bbb890028e7a505286d09284803ff35c84208159d7f4eac16f39e956d090983e2f082240042824440663bcc01414308d0002fead626e9e80a894f536,0x1036aecd4579c82000fbdea62]),(3194952,[0x14c5b2152ffa3a18001febf235329d7422490c614934ae8d22838b55192904624903526922502df9e64c1a7c6f8e4c00c2c93c2ae2,0x225101400e00da3c8642]),(3719240,[]),(2244680,[0x26104b0601115e520fa3a020098081a444ca20d7dc80802408061d964104d20a86002146c018612200fe41d052810427d128eea0210c540cbb2101242a,0xa0941101e87c812]),(2506824,[0x208509004164fd013093024834a50452dc00461d84cb4a37e7d2ba00d998e6c41dbeb61942072d7c2628c4a02501c80473874301065ced21802e67c24250e29280bf4cc4a,0x2a000d01b112099ef56])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g378p : ∀ e ∈ g378, valid e = true := G g378
abbrev g384 : List Entry := [(3293256,[0x2b4ba2f6a24a2b34861164284aa69e7adc020fe73683a542802a24022053fba8499220c7a561112010003d838b1608691d443314688e8f48ed085d3efa581e4fb0b076,0x2340094b8b2802]),(3817544,[]),(2277448,[]),(2539592,[]),(3326024,[]),(3588168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g384p : ∀ e ∈ g384, valid e = true := G g384
abbrev g390 : List Entry := [(3850312,[]),(2097736,[0x492b89e84a682a608a810c541f2b44908fe608014580f7580066ee0005b0016c0039803784b800001420008d3d1b440051ef896a42413f5104012b15f4570b7c000c2c002780d3018d046e00000318050d007641cd1b7dc009f0001c030ac001d2ed9c0000051c0100257f35,0x566f4c216a]),(2359880,[0x2005b86a082200438346722400aa9fe45a90040efc25444b72f0034f6102740600fe0155ee95800000081f3230000012c04b502f0000007b1c00090220314e5bf915570818620c5a204c7e00aaeedc48942745e02c67800111c0049ce7700000016a79e6000000170bb6000007600423c96f001465ec227c8e00037ab700001c74f8000020ee9e0000069807ce0041600bf01fc076d7b000010920ee1,0x53b9c808cbb44e]),(3670600,[0x283edfd85e2285480665ba3043063a0e9509941017f9f18296218210c30c73a583462b00cb07cc3a62b00ca109214a824463ee4e15536,0x1a9f3c1476fea]),(2130504,[0x111242a20403e85864ae88e4029bfa52492114272133f68882274a3199e009d482f000000d993ac00001e700b60167ac460000007e660004d37f760000002a5c000f70046fc0019f0045c60006f80ab84427160489c69123e78000bb9f0001be001bec59800000153dc000338046c0258044c50153d9df352b01cd972e0000037c01a67f8000072e001d801cc00480da0f421,0x895000470d60420865371d25e]),(2392648,[0x4058dea36d23446220af1a824908a12cbc00929d453125800a7011dd5c000007800abc3000030bedd800000fb71160000011c02360005c0012c0001e00146b3c00002e70035180056fac00c41b1497e00df002e035e3f460000010601fe0001017800000208a0a412211ae7806302b80cfc006bb8cb000000c3b8630000001158006580c45c838000a3da06940f49adfe30900785d6a,0x42004ad8feb82000216716])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g390p : ∀ e ∈ g390, valid e = true := G g390
abbrev g396 : List Entry := [(3703368,[0x20b2dc80009aeec0a880a07ab4ff621213bfe854a842037877d24c858906a4005273d0640198f4a12cf50652565519a86625504a6069960ff8f81964d2422,0x122a0d73a628470761a]),(2261576,[0x101733509285452f9f0b72650611112400910e90a887f5bfab68140af902a4450b82d0b25928761024aad7a404b8e65495084aa6810a22006dbd0a6802,0xa1bee2ba302030281a]),(2523720,[0x110687ec28100596d3e8aedcd6401231a54549c33a2a625d4989eb3b000dabf467821fbd792854480593f4d5428407878007fff75096bcc5663410401aa0d02,0x340b04907ff20632]),(3572296,[0x1d0409be1e66aa6c6084ac11a811df99c10805633a84710819de6c724459cc7b0e9002fadecd74102552ee08d925852a4a9200c2ffb12c2a4a1417040000d019846,0x11c2688680a]),(3834440,[]),(2101832,[0x12000129bc920d247ed34118482afb91352a490f06d0b9300c984e0a1a72f46929265358000858ee5046884521d973bda0088bc80f801de76bb000000a788b460000006f80918029600fe03380f5954300000048076b4da84286eb4e8da91a,0x12100207b4afd800852d88e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g396p : ∀ e ∈ g396, valid e = true := G g396
abbrev g402 : List Entry := [(2363976,[0x92d87d0e30461a508f6d2d518a1693774c3e31d400aede544120d011436b9f3c912a14514087280133f7508464a0a876f645600cd800e30e6f60000001f278001c304700000ec8c000e16acfc0000008f01a18013b3e0000a125499d0465,0x40bfb84006d5cb022]),(3674696,[0x50278f5150c12bb01cc89d002d5e625924324824034ae0214727928050793a9e98a22504184031c9d4a113143a08f06557e91050462603244506a042ed861a,0x2a00438348c9001d75ad6]),(2134600,[0xd005411ca4a0c4b0964ad214b57a0026b6c07820449995e6bb04428246976c003e7f80003560073c0157001356c0000638000f00927ac0000a84052009037b8f20fe44002c738b2041cba9221199fe00dc30004ac01060370477000005bc00e7068c000000838002b000943000051806da2b00000,0x14002e6f5730520b9099ee]),(2396744,[0x108890a88830feb084104804c21c861800618cc1bb0a0d3f8053f0006700167d07c000001b3980037c00bc5eaf000000336f0b0000037c018600a2429462041067d384712b0e0810759c3cff000000c18033c016e001b00b8c0073004ba973000000566001eb0053802d36bd7c0000000a50a6b80598012f8013c013f0009a050a9,0x906014936]),(3707464,[0x3143cd5cd42f10aa4ef80d47b410e0351ac48070b8e88109523047489d489a1908601bc931c83728440107577518c5142521fe9b0010add6b2460179b0990a,0x31cea042511828edeaee91e]),(2265672,[0x284822229bba9c988a0a19544a19189182cd5f8b2914924da4282988c94218255200051cee29160ac4c005159d9c9204025d01e8800bb7e806,0xb038233de])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g402p : ∀ e ∈ g402, valid e = true := G g402
abbrev g408 : List Entry := [(2527816,[0x60854a4790060449f41176227c24e0061f7658748694f620264816dfaac8a284aa110462043133d8e64a1788a054c2187069403d3f20545c81d3a,0x181bab00549d412a2a]),(3576392,[0x98904c9c124c922c1905b450a995451dd5501a07fe442abcc4ac9422d454844e85b508a044f4faac4218e2cdfc6046a7da,0x90004a97a5ba6832]),(3838536,[]),(2114120,[0x24208daeaa4242bd9429923114c6fa071085823107663b2188420abe0e766204456c519cc4040a44fca20c2424077169d11120b050a7a460881b7bf2,0x130761387a1aa0495e80d1ae7d2]),(2376264,[0x105aa3800805d0444006dbf49407c67a84dd20a07434451c8d809101b25d5292793da3480eb974212805de7ce473200566b68843319430bc2208321b9b012bf444153f602,0x1080c5d7f812a0fd74d1a]),(3162696,[0xb07c924055bbcd6b184a20e29ec54104a042e728516208a3884483103d37800b3ae906042930027878b182002301fa9094b5528b10524160014c3b3512561e138059fd12,0x140215ef4768005f0cc7a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g408p : ∀ e ∈ g408, valid e = true := G g408
abbrev g414 : List Entry := [(3686984,[]),(2146888,[0x12a32a8294300a80863540fd750410047aa7eaf10299ebb18440671e6c802d1dd45a56eea0910499cf1e0222a10bdb25508a9068aaef32422,0x2424340a4bce]),(2409032,[0x142514450110016df5222612228a036e0d3245ed43a0623101f35feab68319a1b44425024fe3ad65054db911b2bfdc3f134174094426205ef1dd5a,0x28a24186feca]),(3195464,[0x4e1c80046f9b0192090807f86ad8102e3de985d19a742084370e07b28a632023f7a028168cf000419d7a4083fcc408a24c2280f6d68ca282fe872d6400ece9b301a002,0x201319f65a811c1ec3a]),(3719752,[]),(2245192,[0x523002195ff9628bb10089f7aa25e451e4418461007d46001eddd1142554af0857f351952282520d500b15d0439d6a08d5050106008f20fc83a,0x4a182aab6fd1121314fd43a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g414p : ∀ e ∈ g414, valid e = true := G g414
abbrev g420 : List Entry := [(2507336,[0xa8989022434860614e640e2800f12e623422c734bbf7802e01d2dd1846490015cf92a208128b08d801da2e9092017424e9488c3248a830c0029fec075416c10a,0x6154714084019a7af46]),(3293768,[0xa004b27b28401d7ef8720a0f6001517a8c444da7472011824410eaea116124494041a64500c1e6991055ff2c10a7420c6a4a80c208004c9f469e096004cdd09514862802b85c00204b4c37f68c76,0xa0003dd4f8a10c66]),(3818056,[]),(2277960,[]),(2540104,[]),(3326536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g420p : ∀ e ∈ g420, valid e = true := G g420
abbrev g426 : List Entry := [(3588680,[]),(3850824,[]),(2098760,[0x1509d228175802f675623058801bb7402479db7204448a24a12444963ca908a8f8c5154cc501193ec3a97c295e902251e,0x1880a17fa067090a]),(2360904,[0x3be700053ab6513194002b3e628b10e72cfa50eaa74c43168502484540604f6ce54330a28888404803d114028d748a20d3642c288682a10d00750044fe862a,0x1a196a18ecf681a]),(2885192,[0x29204f19f40908a0ba071de822100173cf080b584432d902cc0e6354dac9802340d338a0426a76fd9aa0800b3d6ec26525d13c556808768fa272900141fd6aca8267a32567408c734672,0x931c2282b2946615e]),(3671624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g426p : ∀ e ∈ g426, valid e = true := G g426
abbrev g432 : List Entry := [(2131528,[0x801083b0225105f29f664a9c441010658820f4b9f678902280810301d17a40eb4d0003bc3a040530c00935b150c25a597a708908a2c71850d2,0x21320e221e90dd36]),(2393672,[0x841904206d06622412bfe05028349410230583a0824f985d86ba654d02038337492a01b38e689923141200f66ed430801beae45a91248635fa22291a,0x54166db7a721021ad6]),(2917960,[0x440797f20001583465001583a561ce34838444894445c944aa289128ea2260a841313a652113531f00739efac227f91d440278e80c8da83fd1518984385b4fa,0x29103280a]),(3704392,[]),(2197064,[0x4a0d8e1f2aa15a3a7728124f6002d7b4610708d80184ad5b5400a3f068de883ea7502e48220c0411e91a2284940a61e92bba9e2013eb64a10440092bc1224f1be6ca41297a,0x400843c84587ac2]),(2459208,[0x10344f319a24be55e828c1822b8a1868890d02d1889422903c29ef65820bbc00883d09ed04187d9a068640118310be99622ff1156501ec1b439a04652622b5042,0x1a040369cf828112a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g432p : ∀ e ∈ g432, valid e = true := G g432
abbrev g438 : List Entry := [(2983496,[0x2041ffa08914980bddd054208ca63001c391e060024775844824a1800798c9ea2019d7800274dc9e5121a2842153be9d2b22f18e28846b046b99d213c9600c5bab658a0a471e4c1b03080a,0x400dd3d10a402]),(3769928,[]),(2262600,[]),(2524744,[]),(3049032,[]),(3573320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g438p : ∀ e ∈ g438, valid e = true := G g438
abbrev g444 : List Entry := [(3835464,[]),(2102856,[0x4c040dea600451f61086241d08095b75028fc8c03e73609325302b1f44688490058df7eba48e90abe022c250905e8b44901b0aea1d9020885ac43d6df954c26,0x11208430c5d402]),(2365000,[0x92b0a41010f262036cd982608800695f4ac122d5c68d491a3cbc8225847f7fb2fa4c94200a487c212ac31fbdd19d0638f0010d3678c33d3084587c9ce8632e7b01728a02cc15c4c01ecfc2,0x54208908e]),(2889288,[0x200c03d846a8116a1a854c313d412882b9d1a40762dd00843acd1699528440ae72d43b28586490377900920028f6858c0528f984c8017befa2026c4b40820b98e2,0x4a24a8a000ca4d43a]),(3675720,[]),(2135624,[0x304a4a4bdbfec7b302f0014dffb2e52f743c194089cf84042005c6d41a1010d100e04fa88a094939d0a4b091398a0104754c081120f693d2934a12ab88440b0cbf16,0x54a01490a6a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g444p : ∀ e ∈ g444, valid e = true := G g444
abbrev g450 : List Entry := [(2397768,[0x48914c1450a003461f98850942908244468890dcda8b64908a04a5251179069320a2040148540baeec0a48c3a6327d0a,0x27bf00aedd868246fc2]),(2922056,[0x9240404cda6c04c029c700162b2088899494079dea746fcc40d0f1d22437f6a0a522506421604401a5be863085fa1851293ac22442340465d0c0308224b6eabc501460d172,0x41086758d548a8e30d0a]),(3708488,[]),(2201160,[0x1483198ab5b12d6184a098c96008c72d21141df77d844b413cb7f12b0aa1120d30921142edb8a141228c55ce106722f2187fa06,0x4621036dbed2]),(2463304,[0x208f13d9ca04288020cfe81108430cc49268d97485609240afcbd7841088db4144ba01876b409291100148de5120bf026a1e4488263ea172af2,0x150289cde24195c746]),(2987592,[0x2a909bae32190910c2e6c1a822d9c84184e1471010bbc8864992182248015cf4022953303f5ef283588584772114407ea008480d580117fbaaa1a0da,0x1089214112])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g450p : ∀ e ∈ g450, valid e = true := G g450
abbrev g456 : List Entry := [(3774024,[]),(2266696,[]),(2528840,[]),(3053128,[]),(3577416,[]),(3839560,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g456p : ∀ e ∈ g456, valid e = true := G g456
abbrev g462 : List Entry := [(2111048,[0x1849086028007897b442811046076011021736a8a1fc27ed2310414a2cc8c291021435e4033adf2118c5b6c244420034870516e2d40b98681b12c3f4685a,0x441ea57d0844031c11e88e]),(2373192,[0x4831000a21d0116c3b4092802447409a5dc01ab9d2512a1c03b8bb045111818214d61ad1920a04005e7d6a0dc81a65e45828318e405ae360214a28219caa508da8930c1625b391892a612,0x8019cb50c9f75a206]),(2897480,[0x1420018db46d509461f7b9161dc86215246a1c467ba00011bba3b50474228ca9862092005762d0225308214531220840a01693b80704068086802,0x1040ac84512c936]),(3683912,[]),(2143816,[0x1830015a91d3520810448082c6800828807e9ba1521d24dec220a7e6722124459d0120cd16189217e710a5244442900120b0802312448049bb408c141840412886,0xc54221aa27fa]),(2405960,[0x5009a3c909a08c445080d5c7cc902f69289034f6f6210a7f088477bd1907b93b06941366b51e11463d0c000ebde45200e073e24d82cc3a3c740d5a29501a,0x8c40220023a736])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g462p : ∀ e ∈ g462, valid e = true := G g462
abbrev g468 : List Entry := [(2930248,[0x118000410d0128a0403884fd14610c512506e48801cb78404200100fd112848451126201fd3cb08862429698a0446118906460f201104000210f81918031706,0x2401028d9e2040007add42]),(3716680,[]),(2209352,[0x8c0332f972d0c9489928842628ea220244f69d4afed03422c244282094ed1fb488587860003aebe121043104216324190cfd0460c1422,0x14230090abae]),(2471496,[0x15090013eda748870e224a4b0c24a23209d11000f27d48c265a0b383e3abd01392f662436ff2004319f4f79122558508945811229cd25d32,0x912de4780860a]),(2995784,[0x84943a44a13a200b4dde8958084312053aea5a40b367a12a989a44685b101418eb103a20e41a114006ca7629151d4b08a0a220c43a6ecc12aa12,0x1005ef1f8180012bf642]),(3782216,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g468p : ∀ e ∈ g468, valid e = true := G g468
abbrev g474 : List Entry := [(2274888,[]),(2537032,[]),(3061320,[]),(3585608,[]),(3847752,[]),(2115144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g474p : ∀ e ∈ g474, valid e = true := G g474
abbrev g480 : List Entry := [(2377288,[]),(2901576,[]),(3163720,[]),(3688008,[]),(2147912,[]),(2410056,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g480p : ∀ e ∈ g480, valid e = true := G g480
abbrev g486 : List Entry := [(2934344,[]),(3196488,[]),(3720776,[]),(2213448,[]),(2475592,[]),(2999880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g486p : ∀ e ∈ g486, valid e = true := G g486
abbrev g492 : List Entry := [(3262024,[]),(3786312,[]),(2246216,[]),(2508360,[]),(3032648,[]),(3294792,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g492p : ∀ e ∈ g492, valid e = true := G g492
abbrev g498 : List Entry := [(3819080,[]),(2278984,[]),(2541128,[]),(3065416,[]),(3327560,[]),(3589704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g498p : ∀ e ∈ g498, valid e = true := G g498
abbrev g504 : List Entry := [(3851848,[]),(2097288,[0x14487bbfa2028500bb9ff618104002e13c841014f7489450246aaeb2425114768d2804e863306551ca441a0c2f040ca00c0a7d258aa1c92db0581470f316c62a5095fcc1876,0x218644ae2]),(2359432,[0x55504a07160fe9aa61f91eff4f5100950f4c840e16d292444502692801388fe8491e4509241054510800102ba5440819b05bf99840122784ea4e9062ed9044ef83000823d019201bc5f76,0xa001cd7a5398450ba]),(2621576,[0x22320484d22178a0430b4a4a523fef2f21444033db7e48a064034f7510da02b5d752d0504842a051541c828206241d6df642a044e72298d8364b5d0a021fb986a,0x2566a34df639a]),(3670152,[]),(2130056,[0x128b4425351106a3b800385eb94a0d6926812480495fd012a241ce754b8d26f2d44b3e5f274831a0590182321028d024404876a28213b2f003f99d928c252095a,0x205dfa715229e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g504p : ∀ e ∈ g504, valid e = true := G g504
abbrev g510 : List Entry := [(2392200,[0x1280041fe420c2fc884b640dc81640339f9420877af908894e0a6ec02801c9574946004603d8d6a0291a74342d0840818045e2ba041025460008dba846a012c0c8d896ba200ed47d5a5277a32,0x50004c15b1881a43a32]),(2654344,[0x18164e7911198875fb801991723b400eb2f316e220a5578d8ea80a92e8cc44950297bf2a202088d3f9062994400a49b318c1223040113f75124a00a93e924a5a902,0x46de62150007ddd02]),(3702920,[]),(2162824,[0x1099318008cba32800491d8482092418c40c635d612a4bb014016080142df84447aede4246121a0fcd10135b31636b9ea848a9af07ea100b8f83d2100839e902210103019129cc843d92e,0x281357d58a89a]),(2424968,[0x41ce3b6c80842a1206c6ca025050091124fe692a492002303fb9017a8e00034f736838b374282090f600c2109c55e8921814487ea8b98c32930776024ac72,0xca11e2ff11a]),(2687112,[0x920adb96856353339877cb8508ca4888436790902ca924465242403b195e450aac410d412108326f432ab1cf28800429d29084089430ce20341de47a,0x90c10820658c6a0de])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g510p : ∀ e ∈ g510, valid e = true := G g510
abbrev g516 : List Entry := [(3735688,[]),(2261128,[]),(2523272,[]),(2785416,[]),(3571848,[]),(3833992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g516p : ∀ e ∈ g516, valid e = true := G g516
abbrev g522 : List Entry := [(2101384,[0x24c006d53785821883e4004bf328398444c9509cf3391605904369800456ee980329cca1c48108a114a0914421b2ae892a493b6082af2fba500c9da850113758a2825c50008fde0e,0x44a460251378a]),(2363528,[0x432420e192bd74c586624cd5309100c03d9025120180483d2394750090249630008e8f49a04444694502bac9a8242100758e632404fe674a514000e4a749540c03d284e082840776fd12,0x111262a2ce]),(2625672,[0x80a1f6057ae62100451ff7570041b0f498a9054c5c009cd755920a2902256e6da284604b40d0141e8948655000bb5bba1138d058006bef9246001499a4444ab229a,0x7fed1a1245ed00b93c001527c2]),(3674248,[]),(2134152,[0x806e5bec61202922faa111164447d2e00d09bd31002f7f5c682a5a4441f55f7d03218369264a2c222819821e022449244f5b47d42abe220c6dc94c30584d12,0x1246a0318ed12]),(2396296,[0x640421340dae7000605d413080a6f9042551109277764a4ed5d00a4132924d82842c081b61e6815369a45d11848a3cdb6904bb01250270878a3bb6a08c85220c08210b4920c14bb8ad90a2dc78b8a,0x52876c2690a5060a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g522p : ∀ e ∈ g522, valid e = true := G g522
abbrev g528 : List Entry := [(2658440,[0x500e40720c310d04a1940387cc21c41d69e891422484bd30206731d11142849113d8001313d04980810ba03d67749451039d56a01258dd693244809e1ece401088f4c9032d6a,0x12549c11f612]),(3707016,[]),(2166920,[0x20dbc02429fd20ca0184352428d1c204b504858f6011972170811e01e49a2525238244464ba12222686a96dd6a3555103b56e9d89305182ed3a8833b616b8500119ffe45fd748030c2,0x889912214a]),(2429064,[0x885a902f1e0bd00340b48a61411f6de691077d284234a083b41000360784ba0222013d5a4444f8401e49d8e630a28a7f754a2404881f94f404064bb8a,0x50434104a22]),(2691208,[0x40e5aea2c8074df414331203c368d0c1183809c794091400c323624535816aa12810dd0fa2688a8e4803400b308504430ac2084003d2ba0084ac961cc0df550a0504a47a44ebb6005903ac7461a,0x141400302802]),(3739784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g528p : ∀ e ∈ g528, valid e = true := G g528
abbrev g534 : List Entry := [(2265224,[]),(2527368,[]),(2789512,[]),(3575944,[]),(3838088,[]),(2105480,[0x4063be842104404336b5e94304e05ffe686312892424cb480be4e283048018eac685889007386b891a4430003237c98902280d256d284a2d3bc1c6143a882802,0xc009ffea6103224d22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g534p : ∀ e ∈ g534, valid e = true := G g534
abbrev g540 : List Entry := [(2367624,[0x415658027e764846d9093017bd05b1164a9f29f8a243a257910613a0aac88a2c695e42acb04f9425218880b1ed18c44888404e19e04fb64216244100e363eb1c825098ee2,0x1092538a0124750a12]),(2629768,[0xfe9f2485a8200cfc712081039c844c5a1d4a807391f55504855c940248fbeda0a21d0843283623100025668ca122115bdddd2c084641229dd104005ca7a0260207107b6,0x12440872df304315a6]),(3678344,[]),(2138248,[0x1a1bbfd389c5023cf5ef9402191340071335042007b8ecb6147b524205b7cfa5a2166c6daaec44630cfae8a0a2a8a118cd2229102,0xc833ea036228834d862a]),(2400392,[0x802a16c2650141929a42116700274f7201902b0790043dd642641010e29225503d800263f763085240c6fa75a4528fbaa037f4bd28103bd222180c3c9da07a8c09000a10d2a,0x50a02905a5202acf63a]),(2662536,[0x1100acce884c127ed6a19149516baa1cbb4005cdd28e31099972689283093494309a554a72023cf000f43c1a277c06e9118ab4a211e16f891411c098893f4ca4084a01f148f56ca8c01500205bd422,0x2408249d6045f4c80129f6812])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g540p : ∀ e ∈ g540, valid e = true := G g540
abbrev g546 : List Entry := [(3711112,[]),(2171016,[0x147544412ee5f2e251e305016a056a47b11609225949691101d2de884acb0110f41aeecb1a6dd4bfa8709921536f091c12b5488c0c0224ff2,0x131012986a]),(2433160,[0x402d96a9888c3b289cf48ad444c10802800159bb311428a12428228d7570010836112001eff2228c947932410019806103788428001ecbe8218d312829c8dae6,0x460d324ec020812]),(2695304,[0x8c10c28a284a28404c2ec08802cdfd33401d839a81228455e580ed5c814501060c328f280545da0910a40164fc8504e402036ec5880f07d259124792028bcf2102,0xc894a5fd21a10003b3390ee]),(3743880,[]),(2269320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g546p : ∀ e ∈ g546, valid e = true := G g546
abbrev g552 : List Entry := [(2531464,[]),(2793608,[]),(3580040,[]),(3842184,[]),(2113672,[]),(2375816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g552p : ∀ e ∈ g552, valid e = true := G g552
abbrev g558 : List Entry := [(2637960,[]),(3162248,[]),(3686536,[]),(2146440,[]),(2408584,[]),(2670728,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g558p : ∀ e ∈ g558, valid e = true := G g558
abbrev g564 : List Entry := [(3195016,[]),(3719304,[]),(2179208,[]),(2441352,[]),(2703496,[]),(3227784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g564p : ∀ e ∈ g564, valid e = true := G g564
abbrev g570 : List Entry := [(3752072,[]),(2244744,[]),(2506888,[]),(2769032,[]),(3293320,[]),(3817608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g570p : ∀ e ∈ g570, valid e = true := G g570
abbrev g576 : List Entry := [(2277512,[]),(2539656,[]),(2801800,[]),(3326088,[]),(3588232,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g576p : ∀ e ∈ g576, valid e = true := G g576
abbrev g582 : List Entry := [(2097800,[0x15324a1a7c510de42544515fee5b61b18db28002463a193149e482aa692105002b8b21423108f7600413d443602106895446048ee451c208129f8005efecc6508047fe764441508b6a52445085446,0x124004248005febc2]),(2359944,[0x540276667208cbca7747d9209473061528f26918b00412f28e24a00ce874a4840480ba32a421120115ff84c125be0af33003d838a167f9116249001253a263088d06d1112,0x289828eebea8a44761da66]),(2622088,[0x81737a208407dffe4692106dfa38400c6ffa1ae2255091061464ac04200c371f58646f229503edb1d25003899a81223141798a00a1d3fa3b678d1968c08569a,0x30a1214492a2a]),(3670664,[]),(2130568,[0x2500174bd442aa890228b4b9422308831a0121ddc88004f2dac6100429d8a8e81acc34cf206b3e8c4031b7c508ba9cca118c90432800900b0ce299027c1046800dbc2fc85a,0x212128f2]),(2392712,[0x98bac8443b801697a76a285f3b4aa12086aa04362ba8b0850ca01a18ec54d9bd7a4424850c3c880263ea48ffa7d4f44bbfa4d944960085da12808c4fa22,0x86300c4f5fe45204206])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g582p : ∀ e ∈ g582, valid e = true := G g582
abbrev g588 : List Entry := [(2654856,[0x247fd90250c45114004f0bfa18900af1c848444adfadc4806d5f6d6c1022309da1268140111407a0e6f5755002448fdb1184050245cfc2449394cf6,0x288518912]),(3703432,[]),(2163336,[0x90a71491225080810e82aa1a494789b85edbd60892c042c04904d27b01c343e80085cf51d7dd05126c88995481108a8890545d8223ea2831727d4a,0x48e7cfd03c841dd6]),(2425480,[0x4017bec200a1429ee5518b4ad40037d58057d7e2a00d45eb5aa01733908880c2e7610214128296037c9b08b5002400ce93f1d40830117025a649084619400672d442,0x12aa133bc38a]),(2687624,[0xc1dd3d0b30a03bc6baf48090a689e8451c80e5f73248a9062422a28a81be97d140cb9a24d485e8ff6188aa96121d882085128a430cf68f498b42422,0x8483304100f0bec32]),(3736200,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g588p : ∀ e ∈ g588, valid e = true := G g588
abbrev g594 : List Entry := [(2261640,[]),(2523784,[]),(2785928,[]),(3572360,[]),(3834504,[]),(2101896,[0x4230644e9048531e4048c1520881d6881f851e84e041000b80f3091da8642820120f9141a6031210771b91c10c36a1000eedea01d5824542cba9cc5a450ae,0x22250aa61a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g594p : ∀ e ∈ g594, valid e = true := G g594
abbrev g600 : List Entry := [(2364040,[0x18240914056c8642541613e9d35425218808fcec2b241184d112e9fcc7a823c834110c2864aa93240e2a224035141a67282102c6e723822801d2a3d7a,0x5917458c21713914a]),(2626184,[0xa123a0da3484043d5e5044920063bb6f250042be9d2aa84911091a9850681242a09b381ea3d1846e2a7a4a28226a0e98c8800bf0ba312805cce8b5ca1728c132a4a22d888b822c9a06,0x50077af62291c12]),(3674760,[]),(2134664,[0x2cb90c01ddcd102231e4c3998e0061c68da046ae841011564a697006f5746c8032f3da788506542036647467a924986a9296e926b44790b1850b1a206,0x2411aab761c6bd02]),(2396808,[0x92059a23c021280a908c1312e00b69d3281bbfb0c11103593200016bb5692a443953a764445d204407b0091016cfad54310034ff50412a31b48ca01c20bd3890a138934213050aa,0x94303bb05fda8387b0021e3922]),(2658952,[0x16045148c79261a88284d6c84a989084936d2094422c55b30aeda8001df3eb6828e7434c8054fd4241968935963d15ca8e10410460149c16918928748a02,0x2440a8800591ba66])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g600p : ∀ e ∈ g600, valid e = true := G g600
abbrev g606 : List Entry := [(3707528,[]),(2167432,[0x128844033de8da450a80ac979a4a905225989101101dd2cc6250283504174228506a50003581d51c5f90016cfa027fed802f4584058c2c2c488662,0x117260a]),(2429576,[0x112068e21f11600071dd82ea002a2f7150c029f5731ca400eedea20c129891293a502101e9c7b1208a08e51c8b50f633a59119ae8ed612822c104eb5d1a443000340ec55459086,0x1510855f4480444492578c1a]),(2691720,[0x2412effe802a428a2213bfd20c092054824d6b2204cde00257f72901c3568a00a08680aa90a8627600620d43b60a128d0d350c544895451835180031c7dd14101bcf00153f4e4089d6002997ba,0x180173ffd861802f9396a]),(3740296,[]),(2265736,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g606p : ∀ e ∈ g606, valid e = true := G g606
abbrev g612 : List Entry := [(2527880,[]),(2790024,[]),(3576456,[]),(3838600,[]),(2105992,[0x12a47aa0852c3f5e5c2021e730a94282d2aa6c4001945c84444c4169500602964f085011113197044897431a9722066f3c000b47e18820a0ee,0x400a3dac141176a57e2e]),(2368136,[0xa202293f47130e228464c761974b142602419d17b58ba82044a001325e94942873284bcd02c8a5aac8284255683aa7501006bcea22,0x98aa4400a8ab8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g612p : ∀ e ∈ g612, valid e = true := G g612
abbrev g618 : List Entry := [(2630280,[0x149fd480397da64a801067ba0e6288b892828688586326142890a010049861105a7e994858a74580257fe24503004686a1414108a248413c8a32,0x41295ec4082e93a4846]),(3678856,[]),(2138760,[0x408b5f62a81f4f44ca002e672547440f09c00c5baf21175208b154800687d03100f71f850013fb8a403a6b9360b3e00388b23c949d8b3000758d4ac2405a529d84a81007297374c0100f98f6,0xb0a2818a4e0a835e]),(2400904,[0xc26e44fa7c282809af37a864a00d529facc50de4066cfd1001956f200cc01aa37e4974200a247083aa34c850031534a24386dbc020ce918804d9f480c240c0a,0x499247dcf32832]),(2663048,[0x4c32ca569406033d44073c00781ecb6a92117bdaa802a22bbc9545054808a2f3ab68019f7f3402eebd9c9308a0820576e988844a4d9422134101dd78a,0x4016505d0948a]),(3711624,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g618p : ∀ e ∈ g618, valid e = true := G g618
abbrev g624 : List Entry := [(2171528,[0x1c5fb0855896118398939143b0f01073d84e5140c24d0942130228cc228054ebdc44c64880072039030c8688f4272200020f7d95e42074e1a8820db17a836,0x4a2c6aa88524c2ff6]),(2433672,[0x13636103098884ca21a442185144a4cce6c8349b94112b4039f736401674d215400145ee82a422103504940f7e90e8f114b44ca38737b01a91a11da57a04a8097034b2baa2822217a,0x4a03f332f039a7c1066]),(2695816,[0x42c0f80085dd2d408e8d140250004a63a214181718044f6e8042201ac1e9516020d9bf2e864cb4407af35250a6a40a3b60094c6a081008d8ea04fee2e1ff3a65248b7a28a,0x211747a2430aa]),(3744392,[]),(2269832,[]),(2531976,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g624p : ∀ e ∈ g624, valid e = true := G g624
abbrev g630 : List Entry := [(2794120,[]),(3580552,[]),(3842696,[]),(2114184,[]),(2376328,[]),(2638472,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g630p : ∀ e ∈ g630, valid e = true := G g630
abbrev g636 : List Entry := [(3162760,[]),(3687048,[]),(2146952,[]),(2409096,[]),(2671240,[]),(3195528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g636p : ∀ e ∈ g636, valid e = true := G g636
abbrev g642 : List Entry := [(3719816,[]),(2179720,[]),(2441864,[]),(2704008,[]),(3228296,[]),(3752584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g642p : ∀ e ∈ g642, valid e = true := G g642
abbrev g648 : List Entry := [(2245256,[]),(2507400,[]),(2769544,[]),(3293832,[]),(3818120,[]),(2278024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g648p : ∀ e ∈ g648, valid e = true := G g648
abbrev g654 : List Entry := [(2540168,[]),(2802312,[]),(3326600,[]),(3588744,[]),(3850888,[]),(2098312,[0x209894244a9854728a8e4800b1de6310c2c0af5f1c05dbd84832400743e81271b2508a111229600fa53f5ad5800204b449498a57812abd2,0x188099968ca13a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g654p : ∀ e ∈ g654, valid e = true := G g654
abbrev g660 : List Entry := [(2360456,[0x1140711f6c00a16a6048a1cee060c864402000a4cd442483002405ed992055069979826490621844a961093e6e000355702243e800b51a328a9a9119ca102,0x4a8b6fa4600d1a6c26]),(2622600,[0x610014c1d0a6044db2241a84c251129137c4a258885394e6a05ffbd3d11108cb51041123064044029ae38a22823b04f2280309b48846c83017e672,0x50470a30052727f2]),(3671176,[]),(2131080,[0x50991a5198e5294b0640800b82bd9928ae1400bcb9c82542a643bcd2495c12e252000abfd2a500080fd2082828344e897190888b912611500465d17a,0x5f0d58d42a]),(2393224,[0x461881be8f78688a2ac620c8411416310022b3642724b67a212a6032149a18c4480563f615882246a34040414a470a68902aa9da152008357d312801604d42a32d0d144a,0x204dcaec0a901137aeca6]),(2655368,[0x501234fed0548c3290e95b405d4f44a0044570002723918f58728716c9fcb044ffd1e5ec248e8c95214743bf25044007d32744114015f9bf11103ad3d179498488f0fa8482b6642856,0x41e81da0825180472bf8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g660p : ∀ e ∈ g660, valid e = true := G g660
abbrev g666 : List Entry := [(3703944,[]),(2163848,[0x112c819d20a6e040400297ba408c8b4527605118682c46410ce521c64fe911742f58c201085b123890495084012f6fa03243d438002fc3d0444816182505048342a3f684a,0x608c21542807dc9cc52]),(2425992,[0x18628883520760a308003ea1a348508932df6c44ea4ab442c008165300162b8a22282d4400477ff22a5fc42150c020b8532846c2c011f9e8a525bf1f942528211844048c7296,0x4400c15be82129b09d7446]),(2688136,[0x288212bf2555100295dd86508c162188881b9b306c241e894401273a05a01044f8e8303c7b0fc840483d42a769ed90a00bc3de0821250c8a046801802ad6c06,0x5094254b6]),(3736712,[]),(2262152,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g666p : ∀ e ∈ g666, valid e = true := G g666
abbrev g672 : List Entry := [(2524296,[]),(2786440,[]),(3572872,[]),(3835016,[]),(2102408,[0x4c108a6e3fd7a000e59f05068321802d19ea3dc850351b1df2929718363c816583d0c5de1506993a43c28020002b523d0800923fa3f0905b0002923d202194a890e92602,0x1427c844c69e]),(2364552,[0x2401279d223921e80a99df3c086cb3908102021462a222921597be8e440d81b10702045afb41d2244c7ff80275fe1492d2615ce3d0650043de76092073a3d0188a,0x80b3ac0016a365a48a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g672p : ∀ e ∈ g672, valid e = true := G g672
abbrev g678 : List Entry := [(2626696,[0x143be008ddd14c8491e984464105606842284a04c7f0832945240aaa3002ed6e471313093091c88007ffb61313fb920100d7fbaa61042c2f7e8a935bac02,0x21003c7f6bc22a00ac1d3aa]),(3675272,[]),(2135176,[0x28104000643b500c8192092851091138045043c1e8a54828002e84760278258411248252160404192820e9f4a202e82e672210891e500c6fd32224a04885063a,0xca3c138421284a]),(2397320,[0x45002ede80424d2428b2145252a0886fb7dec228181441a6f79884405fac892b90564f22e60d539d13211715bbd8445049af73b9321f3bcc039741444501e,0xaf28058dd22]),(2659464,[0x9848c5a450ed08138aa244cf93fa218a2e53061201f356106421288944d8a0e3550a0803adf8483263801163c806890935eea85291412040a0894ef2221c112,0x50940b483fd44296]),(3708040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g678p : ∀ e ∈ g678, valid e = true := G g678
abbrev g684 : List Entry := [(2167944,[0x83f23fc903e63a41150046b390c9021d2ee982c466a0d21288a2294d209204a7d80251420071cfe82313191430a024bfa47003788ee10428226,0x807f04e86d21069b63a]),(2430088,[0x333522d2254e354f273d41ccde45a0c02020314963e688dac0d08a75e5f911352a5cc81297800b51d0db04201c1f4448900842cf2500a379a844523684522440050fd32,0x1005fa688c91b89decc0a]),(2692232,[0x300c72d842e04da00aa1845bc20c941458b42071c74048018aed5288924603fbc8011acd3ad005c0f44d012a2fd26812f12d43002877a22402f18750c1042481d429d7aa81842a0d3ef6812,0x24c1595bb902d076943fba]),(3740808,[]),(2266248,[]),(2528392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g684p : ∀ e ∈ g684, valid e = true := G g684
abbrev g690 : List Entry := [(2790536,[]),(3576968,[]),(3839112,[]),(2106504,[0x4202bce0020ce9123085885500afbe8288306ef4e98a1e0e3ec20460098fe47c92008350c140108066a68a1aa1716ee4c4114044a22240003f5d42413afa020f455a86,0x12072bc3a2a7a]),(2368648,[0x3000d7bf81169d765c2ae25c44a0014eba3b108867c892407563f8449134af22f6308895888c9edf950c219a77f6058c51006d2c3fe929403ca28661c1261a,0x9283400a860862a]),(2630792,[0x1207121a54a8dbedbba864ebba405f4fa00820157b88c2c512c11130c4156b1282f4923d00009c7d295103a6d8411841034bcbd7148f422611b224549f007e8d10636e2802,0x4022b32129029c79a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g690p : ∀ e ∈ g690, valid e = true := G g690
abbrev g696 : List Entry := [(3679368,[]),(2139272,[0x2108023971eca141bc9433ea301d63c512446204e5a2fd21828c101c53eeb081e6834620421443a06b2650b4858ac02566948a400ee0e747e32474d6a1a9cf9a,0x802021d12208005a8760a]),(2401416,[0x81143cc7aa6017fdc6912a13420a9fb0d12a4625140441087455dba693811d6af466308205577bf924143240341a6c410196b087a24008f4b62148869e074ec451e4c56,0x1357d08a8060c52f201e]),(2663560,[0x284971293aae8a0c2222401503a180942767e8c4c944d1ff74a62013fb64290090c9e9a44183488825f47e450fd06c74a1411140042e3f5e840003f6dc6084c2,0x61851a117f22412]),(3712136,[]),(2172040,[0xae0608b52f45fa6860a2d8569364000b1198362142c5896458e631825217644491cc0005ae3e08a46a32093a560002f87a579e44a2d6,0x58020b84aa0025f8d4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g696p : ∀ e ∈ g696, valid e = true := G g696
abbrev g702 : List Entry := [(2434184,[0x2042b7a09cf21846222b69d212419294302353dd4c2803fe79a210788a6600953935b6610641877a8b44402871d944926c4a40a4603903a13faa88a,0x12308860297cf8a]),(2696328,[0x849065430000696e40308030efc42557584b0020dee47884432dfd0918308920042ee2b42c5ba00e14f41648018db70501a386469241037488008b1f684a51d4457214295a,0x45046906000581e9446]),(3744904,[]),(2270344,[]),(2532488,[]),(2794632,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g702p : ∀ e ∈ g702, valid e = true := G g702
abbrev g708 : List Entry := [(3581064,[]),(3843208,[]),(2114696,[]),(2376840,[]),(2638984,[]),(3163272,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g708p : ∀ e ∈ g708, valid e = true := G g708
abbrev g714 : List Entry := [(3687560,[]),(2147464,[]),(2409608,[]),(2671752,[]),(3196040,[]),(3720328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g714p : ∀ e ∈ g714, valid e = true := G g714
abbrev g720 : List Entry := [(2180232,[]),(2442376,[]),(2704520,[]),(3228808,[]),(3753096,[]),(2245768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g720p : ∀ e ∈ g720, valid e = true := G g720
abbrev g726 : List Entry := [(2507912,[]),(2770056,[]),(3294344,[]),(3818632,[]),(2278536,[]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g726p : ∀ e ∈ g726, valid e = true := G g726
abbrev g732 : List Entry := [(2802824,[]),(3327112,[]),(3589256,[]),(3851400,[]),(2098824,[]),(2360968,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g732p : ∀ e ∈ g732, valid e = true := G g732
abbrev g738 : List Entry := [(2623112,[]),(2885256,[]),(3671688,[]),(2131592,[]),(2393736,[]),(2655880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g738p : ∀ e ∈ g738, valid e = true := G g738
abbrev g744 : List Entry := [(2918024,[]),(3704456,[]),(2164360,[]),(2426504,[]),(2688648,[]),(2950792,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g744p : ∀ e ∈ g744, valid e = true := G g744
abbrev g750 : List Entry := [(3737224,[]),(2197128,[]),(2459272,[]),(2721416,[]),(2983560,[]),(3769992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g750p : ∀ e ∈ g750, valid e = true := G g750
abbrev g756 : List Entry := [(2262664,[]),(2524808,[]),(2786952,[]),(3049096,[]),(3573384,[]),(3835528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g756p : ∀ e ∈ g756, valid e = true := G g756
abbrev g762 : List Entry := [(2102920,[]),(2365064,[]),(2627208,[]),(2889352,[]),(3675784,[]),(2135688,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g762p : ∀ e ∈ g762, valid e = true := G g762
abbrev g768 : List Entry := [(2397832,[]),(2659976,[]),(2922120,[]),(3708552,[]),(2168456,[]),(2430600,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g768p : ∀ e ∈ g768, valid e = true := G g768
abbrev g774 : List Entry := [(2692744,[]),(2954888,[]),(3741320,[]),(2201224,[]),(2463368,[]),(2725512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g774p : ∀ e ∈ g774, valid e = true := G g774
abbrev g780 : List Entry := [(2987656,[]),(3774088,[]),(2266760,[]),(2528904,[]),(2791048,[]),(3053192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g780p : ∀ e ∈ g780, valid e = true := G g780
abbrev g786 : List Entry := [(3577480,[]),(3839624,[]),(2107016,[]),(2369160,[]),(2631304,[]),(2893448,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g786p : ∀ e ∈ g786, valid e = true := G g786
abbrev g792 : List Entry := [(3679880,[]),(2139784,[]),(2401928,[]),(2664072,[]),(2926216,[]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g792p : ∀ e ∈ g792, valid e = true := G g792
abbrev g798 : List Entry := [(2172552,[]),(2434696,[]),(2696840,[]),(2958984,[]),(3745416,[]),(2205320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g798p : ∀ e ∈ g798, valid e = true := G g798
abbrev g804 : List Entry := [(2467464,[]),(2729608,[]),(2991752,[]),(3778184,[]),(2270856,[]),(2533000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g804p : ∀ e ∈ g804, valid e = true := G g804
abbrev g810 : List Entry := [(2795144,[]),(3057288,[]),(3581576,[]),(3843720,[]),(2111112,[]),(2373256,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g810p : ∀ e ∈ g810, valid e = true := G g810
abbrev g816 : List Entry := [(2635400,[]),(2897544,[]),(3683976,[]),(2143880,[]),(2406024,[]),(2668168,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g816p : ∀ e ∈ g816, valid e = true := G g816
abbrev g822 : List Entry := [(2930312,[]),(3716744,[]),(2176648,[]),(2438792,[]),(2700936,[]),(2963080,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g822p : ∀ e ∈ g822, valid e = true := G g822
abbrev g828 : List Entry := [(3749512,[]),(2209416,[]),(2471560,[]),(2733704,[]),(2995848,[]),(3782280,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g828p : ∀ e ∈ g828, valid e = true := G g828
abbrev g834 : List Entry := [(2274952,[]),(2537096,[]),(2799240,[]),(3061384,[]),(3585672,[]),(3847816,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g834p : ∀ e ∈ g834, valid e = true := G g834
abbrev g840 : List Entry := [(2115208,[]),(2377352,[]),(2639496,[]),(2901640,[]),(3163784,[]),(3688072,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g840p : ∀ e ∈ g840, valid e = true := G g840
abbrev g846 : List Entry := [(2147976,[]),(2410120,[]),(2672264,[]),(2934408,[]),(3196552,[]),(3720840,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g846p : ∀ e ∈ g846, valid e = true := G g846
abbrev g852 : List Entry := [(2180744,[]),(2442888,[]),(2705032,[]),(2967176,[]),(3229320,[]),(3753608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g852p : ∀ e ∈ g852, valid e = true := G g852
abbrev g858 : List Entry := [(2213512,[]),(2475656,[]),(2737800,[]),(2999944,[]),(3262088,[]),(3786376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g858p : ∀ e ∈ g858, valid e = true := G g858
abbrev g864 : List Entry := [(2246280,[]),(2508424,[]),(2770568,[]),(3032712,[]),(3294856,[]),(3819144,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g864p : ∀ e ∈ g864, valid e = true := G g864
abbrev g870 : List Entry := [(2279048,[]),(2541192,[]),(2803336,[]),(3065480,[]),(3327624,[]),(3589768,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g870p : ∀ e ∈ g870, valid e = true := G g870
abbrev g876 : List Entry := [(3851912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g876p : ∀ e ∈ g876, valid e = true := G g876
def rows := (((((((g0 ++ g6) ++ (g12 ++ g18)) ++ ((g24 ++ g30) ++ (g36 ++ (g42 ++ g48)))) ++ (((g54 ++ g60) ++ (g66 ++ g72)) ++ ((g78 ++ g84) ++ (g90 ++ (g96 ++ g102))))) ++ ((((g108 ++ g114) ++ (g120 ++ g126)) ++ ((g132 ++ g138) ++ (g144 ++ (g150 ++ g156)))) ++ (((g162 ++ g168) ++ (g174 ++ g180)) ++ ((g186 ++ g192) ++ (g198 ++ (g204 ++ g210)))))) ++ (((((g216 ++ g222) ++ (g228 ++ g234)) ++ ((g240 ++ g246) ++ (g252 ++ (g258 ++ g264)))) ++ (((g270 ++ g276) ++ (g282 ++ g288)) ++ ((g294 ++ g300) ++ (g306 ++ (g312 ++ g318))))) ++ ((((g324 ++ g330) ++ (g336 ++ g342)) ++ ((g348 ++ g354) ++ (g360 ++ (g366 ++ g372)))) ++ (((g378 ++ g384) ++ (g390 ++ (g396 ++ g402))) ++ ((g408 ++ g414) ++ (g420 ++ (g426 ++ g432))))))) ++ ((((((g438 ++ g444) ++ (g450 ++ g456)) ++ ((g462 ++ g468) ++ (g474 ++ (g480 ++ g486)))) ++ (((g492 ++ g498) ++ (g504 ++ g510)) ++ ((g516 ++ g522) ++ (g528 ++ (g534 ++ g540))))) ++ ((((g546 ++ g552) ++ (g558 ++ g564)) ++ ((g570 ++ g576) ++ (g582 ++ (g588 ++ g594)))) ++ (((g600 ++ g606) ++ (g612 ++ (g618 ++ g624))) ++ ((g630 ++ g636) ++ (g642 ++ (g648 ++ g654)))))) ++ (((((g660 ++ g666) ++ (g672 ++ g678)) ++ ((g684 ++ g690) ++ (g696 ++ (g702 ++ g708)))) ++ (((g714 ++ g720) ++ (g726 ++ g732)) ++ ((g738 ++ g744) ++ (g750 ++ (g756 ++ g762))))) ++ ((((g768 ++ g774) ++ (g780 ++ g786)) ++ ((g792 ++ g798) ++ (g804 ++ (g810 ++ g816)))) ++ (((g822 ++ g828) ++ (g834 ++ (g840 ++ g846))) ++ ((g852 ++ g858) ++ (g864 ++ (g870 ++ g876))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover (p : Nat) (hp : IsTerm p) (hl : (Nat.digits 10 p).length=17)
    (h : mode (Nat.digits 10 p).toFinset.card = true) : p ∈ answers :=
  selectedPrefixCoverage (j:=8) (cut:=7) (depth:=2) (width:=8) (by decide) rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g0p g6p) (goodAppend g12p g18p)) (goodAppend (goodAppend g24p g30p) (goodAppend g36p (goodAppend g42p g48p)))) (goodAppend (goodAppend (goodAppend g54p g60p) (goodAppend g66p g72p)) (goodAppend (goodAppend g78p g84p) (goodAppend g90p (goodAppend g96p g102p))))) (goodAppend (goodAppend (goodAppend (goodAppend g108p g114p) (goodAppend g120p g126p)) (goodAppend (goodAppend g132p g138p) (goodAppend g144p (goodAppend g150p g156p)))) (goodAppend (goodAppend (goodAppend g162p g168p) (goodAppend g174p g180p)) (goodAppend (goodAppend g186p g192p) (goodAppend g198p (goodAppend g204p g210p)))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g216p g222p) (goodAppend g228p g234p)) (goodAppend (goodAppend g240p g246p) (goodAppend g252p (goodAppend g258p g264p)))) (goodAppend (goodAppend (goodAppend g270p g276p) (goodAppend g282p g288p)) (goodAppend (goodAppend g294p g300p) (goodAppend g306p (goodAppend g312p g318p))))) (goodAppend (goodAppend (goodAppend (goodAppend g324p g330p) (goodAppend g336p g342p)) (goodAppend (goodAppend g348p g354p) (goodAppend g360p (goodAppend g366p g372p)))) (goodAppend (goodAppend (goodAppend g378p g384p) (goodAppend g390p (goodAppend g396p g402p))) (goodAppend (goodAppend g408p g414p) (goodAppend g420p (goodAppend g426p g432p))))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g438p g444p) (goodAppend g450p g456p)) (goodAppend (goodAppend g462p g468p) (goodAppend g474p (goodAppend g480p g486p)))) (goodAppend (goodAppend (goodAppend g492p g498p) (goodAppend g504p g510p)) (goodAppend (goodAppend g516p g522p) (goodAppend g528p (goodAppend g534p g540p))))) (goodAppend (goodAppend (goodAppend (goodAppend g546p g552p) (goodAppend g558p g564p)) (goodAppend (goodAppend g570p g576p) (goodAppend g582p (goodAppend g588p g594p)))) (goodAppend (goodAppend (goodAppend g600p g606p) (goodAppend g612p (goodAppend g618p g624p))) (goodAppend (goodAppend g630p g636p) (goodAppend g642p (goodAppend g648p g654p)))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g660p g666p) (goodAppend g672p g678p)) (goodAppend (goodAppend g684p g690p) (goodAppend g696p (goodAppend g702p g708p)))) (goodAppend (goodAppend (goodAppend g714p g720p) (goodAppend g726p g732p)) (goodAppend (goodAppend g738p g744p) (goodAppend g750p (goodAppend g756p g762p))))) (goodAppend (goodAppend (goodAppend (goodAppend g768p g774p) (goodAppend g780p g786p)) (goodAppend (goodAppend g792p g798p) (goodAppend g804p (goodAppend g810p g816p)))) (goodAppend (goodAppend (goodAppend g822p g828p) (goodAppend g834p (goodAppend g840p g846p))) (goodAppend (goodAppend g852p g858p) (goodAppend g864p (goodAppend g870p g876p)))))))) hp hl h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem exactCase : OMA.R_oeis_a376118_R1_H1_R1.H2 := by
  have attrib : answers.all (fun p => decide ((Nat.digits 10 p).length=17 ∧ (Nat.digits 10 p).toFinset.card≤3)) = true := by decide +kernel
  have eq : {p : Nat | IsTerm p ∧ (Nat.digits 10 p).length=17 ∧ (Nat.digits 10 p).toFinset.card≤3}
      = (↑answers.toFinset : Set Nat) := by
    ext p
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset]
    constructor
    · rintro ⟨hp,hl,hc⟩
      exact cover p hp hl (by simpa [mode] using hc)
    · intro hm
      exact ⟨realTerms p hm,of_decide_eq_true (List.all_eq_true.mp attrib p hm)⟩
  change Set.ncard {p : Nat | IsTerm p ∧ (Nat.digits 10 p).length=17 ∧ (Nat.digits 10 p).toFinset.card≤3}=73
  have sorted : answers.IsChain (· < ·) := by decide
  have nd := (List.isChain_iff_pairwise.mp sorted).imp (fun h => Nat.ne_of_lt h)
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl
end CryptPrime.Packet

theorem OMA.solution : OMA.R_oeis_a376118_R1_H1_R1.H2 := CryptPrime.Packet.exactCase
